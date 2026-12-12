import GFinal
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

namespace Shares
variable {n : ℕ} {S : Finset ℕ} {i : Fin n} {owner plan : ℕ → Fin n}
    {v : ℕ → ℝ} {β M : ℝ}

/-- Only items in S (the actually allocated set) enter these shares.
The owner and any comparison partition may have empty parts. -/
def part (S : Finset ℕ) (o : ℕ → Fin n) (j : Fin n) := S.filter (fun x => o x = j)

def mass (S : Finset ℕ) (o : ℕ → Fin n) (v : ℕ → ℝ) (j : Fin n) :=
  ∑ x ∈ part S o j, v x

theorem total (S : Finset ℕ) (o : ℕ → Fin n) (v : ℕ → ℝ) :
    (∑ j, mass S o v j) = ∑ x ∈ S, v x := sum_fiberwise S o v

theorem others (S : Finset ℕ) (o : ℕ → Fin n) (v : ℕ → ℝ) (i : Fin n) :
    mass S o v i + ∑ j ∈ univ.erase i, mass S o v j = ∑ x ∈ S, v x := by
  rw [add_sum_erase _ _ (mem_univ i),total]

theorem part_nonneg (h : ∀ x ∈ S, 0 ≤ v x) (o : ℕ → Fin n) (j : Fin n) :
    0 ≤ mass S o v j := sum_nonneg fun x hx => h x (mem_filter.mp hx).1

theorem part_le (h : ∀ x ∈ S, 0 ≤ v x) (o : ℕ → Fin n) (x : ℕ) (hx : x ∈ S) :
    v x ≤ mass S o v (o x) :=
  single_le_sum (s:=part S o (o x)) (f:=v) (fun y hy => h y (mem_filter.mp hy).1)
    (mem_filter.mpr ⟨hx,rfl⟩)

/-- For nonnegative goods satisfying the literal directed β-EF1
condition for observer i, take any n-way partition of S whose least part
has value at least M. In particular one may take a maximizing partition. -/
theorem goods (hb : 0 ≤ β) (ub : β ≤ 1) (h : ∀ x ∈ S, 0 ≤ v x)
    (fair : ∀ j, j ≠ i → mass S owner v j ≤ mass S owner v i ∨
      ∃ z ∈ part S owner j,
        β * (∑ x ∈ (part S owner j).erase z, v x) ≤ mass S owner v i)
    (share : ∀ j, M ≤ mass S plan v j) :
    β*M ≤ (β + (n-1 : ℕ)) * mass S owner v i := by
  have ex : ∀ j, ∃ E : Finset ℕ, E.card ≤ 1 ∧
      β * (∑ x ∈ part S owner j \ E, v x) ≤ mass S owner v i := by
    intro j
    by_cases same : j = i
    · subst j
      exact ⟨∅,by simp,by rw [sdiff_empty]; exact mul_le_of_le_one_left (part_nonneg h owner i) ub⟩
    rcases fair j same with good|⟨z,_,del⟩
    · exact ⟨∅,by simp,by rw [sdiff_empty]; exact
        (mul_le_of_le_one_left (part_nonneg h owner j) ub).trans good⟩
    · exact ⟨{z},by simp,by rwa [sdiff_singleton_eq_erase]⟩
  choose E card bound using ex
  let W := (univ.erase i).biUnion E
  have small : W.card ≤ n-1 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun j (_ : j ∈ univ.erase i) => card j)).trans ?_)
    simp [card_erase_of_mem]
  have miss : ∃ j : Fin n, j ∉ W.image plan := by
    by_contra! full
    have bad := card_le_card (show univ ⊆ W.image plan from fun j _ => full j)
    rw [card_univ,Fintype.card_fin] at bad
    have pos : 0 < n := Nat.zero_lt_of_lt i.isLt
    have := bad.trans (card_image_le.trans small)
    omega
  obtain ⟨j,hj⟩ := miss
  have m : M ≤ ∑ x ∈ S \ W, v x := by
    apply (share j).trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun x hx _ => h _ (mem_sdiff.mp hx).1)
    intro x hx
    obtain ⟨hs,e⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hs,fun hw => hj (mem_image.mpr ⟨x,hw,e⟩)⟩
  have own : mass (S \ W) owner v i ≤ mass S owner v i := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun x hx _ => h _ (mem_filter.mp hx).1)
    intro x hx
    obtain ⟨hs,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1,e⟩
  have rest : ∀ k ∈ univ.erase i, β * mass (S \ W) owner v k ≤ mass S owner v i := by
    intro k hk
    refine (mul_le_mul_of_nonneg_left ?_ hb).trans (bound k)
    apply sum_le_sum_of_subset_of_nonneg _
      (fun x hx _ => h _ (mem_filter.mp (mem_sdiff.mp hx).1).1)
    intro x hx
    obtain ⟨hs,e⟩ := mem_filter.mp hx
    obtain ⟨hs',hw⟩ := mem_sdiff.mp hs
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs',e⟩,fun he => hw (mem_biUnion.mpr ⟨k,hk,he⟩)⟩
  have s := sum_le_sum rest
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin] at s
  rw [← others _ owner v i] at m
  linarith only [mul_le_mul_of_nonneg_left m hb,mul_le_mul_of_nonneg_left own hb,s]

/-- For nonnegative chore costs satisfying literal directed β-EF1,
take any n-way partition of S of maximum cost at most M. This gives
the minimax-share guarantee by taking a minimizing partition. -/
theorem chores (hb : 0 ≤ β) (ub : β ≤ 1) (h : ∀ x ∈ S, 0 ≤ v x)
    (fair : ∀ j, j ≠ i → mass S owner v i ≤ mass S owner v j ∨
      ∃ z ∈ part S owner i,
        β * (∑ x ∈ (part S owner i).erase z, v x) ≤ mass S owner v j)
    (share : ∀ j, mass S plan v j ≤ M) :
    (1 + (n-1 : ℕ)*β) * mass S owner v i ≤ (n + (n-1 : ℕ)*β) * M := by
  have pos := (part_nonneg h plan i).trans (share i)
  have rest : ∀ j ∈ univ.erase i, β * (mass S owner v i-M) ≤ mass S owner v j := by
    intro j hj
    rcases fair j (mem_erase.mp hj).1 with good|⟨z,hz,del⟩
    · exact (mul_le_mul_of_nonneg_left (sub_le_self _ pos) hb).trans
        ((mul_le_of_le_one_left (part_nonneg h owner i) ub).trans good)
    · have single := (part_le h plan z (mem_filter.mp hz).1).trans (share _)
      rw [sum_erase_eq_sub hz] at del
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left single _) hb).trans del
  have a := sum_le_sum rest
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at a
  have b := sum_le_sum (s:=univ) (fun j _ => share j)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,total,← others _ owner v i] at b
  linarith only [a,b]
end Shares

end Guard.Account
end
