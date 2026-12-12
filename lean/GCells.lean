import GThin
import GHall

open Finset
open scoped Classical
noncomputable section
namespace Guard

variable {S : Finset ℕ} {m n p B l : ℕ} {r : ℝ}

def Cell (r : ℝ) (τ : ℝ) (v : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, v x ≤ τ) ∨ Flat r v S

theorem cell_sub {v : ℕ → ℝ} {τ : ℝ} {A : Finset ℕ} (h : Cell r τ v S)
    (a : A ⊆ S) : Cell r τ v A := by
  rcases h with h|h
  · exact .inl fun x hx => h x (a hx)
  · exact .inr fun x hx y hy => h x (a hx) y (a hy)

theorem cell_one {v : ℕ → ℝ} {τ : ℝ} (hr : 1 < r) (hl : 0 < l)
    (sz : (l+1)*p ≤ S.card) (bd : ∀ x ∈ S, v x ≤ r^l * τ) :
    ∃ A ⊆ S, p ≤ A.card ∧ Cell r τ v A := by
  let F := S.filter (fun x => v x ≤ τ)
  by_cases b : p ≤ F.card
  · exact ⟨F,filter_subset _ _,b,.inl fun x hx => (mem_filter.mp hx).2⟩
  let E := S.filter (fun x => ¬ v x ≤ τ)
  have h : F.card+E.card=S.card := card_filter_add_card_filter_not _
  have a : E ⊆ S := filter_subset _ _
  rw [Nat.succ_mul] at sz
  obtain ⟨A,y,t,f⟩ := bands (S:=E) (a:=τ) (f:=v) (p:=p) hr hl (by omega)
    (fun i v => (lt_of_not_ge (mem_filter.mp v).2).le) (fun i v => bd i (a v))
  exact ⟨A,y.trans a,t,.inr f⟩

theorem cells (I : Finset (Fin n)) (v : Fin n → ℕ → ℝ) (τ : Fin n → ℝ)
    (hr : 1 < r) (hl : 0 < l) (sz : (l+1)^I.card * p ≤ S.card)
    (bd : ∀ i ∈ I, ∀ x ∈ S, v i x ≤ r^l * τ i) :
    ∃ A ⊆ S, p ≤ A.card ∧ ∀ i ∈ I, Cell r (τ i) (v i) A := by
  induction I using Finset.induction_on generalizing S with
  | empty => exact ⟨S,Subset.rfl,by simpa using sz,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_comm _ (l+1),mul_assoc] at sz
    obtain ⟨A,a,y,t⟩ := cell_one hr hl sz (bd i (mem_insert_self _ _))
    obtain ⟨B,b,e,g⟩ := ih y (fun j hj x hx => bd j (mem_insert_of_mem hj) x (a hx))
    refine ⟨B,b.trans a,e,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|q
    · exact cell_sub t b
    · exact g j q

/-- Either search a set entirely above one observer's current reference,
or take a low packet flat or uniformly tiny in every row. -/
theorem high_or_low (v : Fin n → ℕ → ℝ) (τ U : Fin n → ℝ)
    (hr : 1 < r) (hl : 0 < l) (cover : ∀ i, U i ≤ r^l*τ i)
    (sz : n*B+(l+1)^n*n ≤ S.card) :
    (∃ i : Fin n, ∃ A ⊆ S, B ≤ A.card ∧ ∀ x ∈ A, U i < v i x) ∨
    (∃ A ⊆ S, A.card = n ∧ ∀ i : Fin n, Cell r (τ i) (v i) A) := by
  let high := fun i : Fin n => S.filter fun x => U i < v i x
  by_cases h : ∃ i, B ≤ (high i).card
  · obtain ⟨i,e⟩ := h
    exact .inl ⟨i,high i,filter_subset _ _,e,fun x hx => (mem_filter.mp hx).2⟩
  push Not at h
  let W := (univ : Finset (Fin n)).biUnion high
  have u : W.card ≤ n*B := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : Fin n, B := sum_le_sum fun i _ => (h i).le
      _ = n*B := by simp
  have a := card_le_card_sdiff_add_card (s:=S) (t:=W)
  have q : (l+1)^(univ : Finset (Fin n)).card * n ≤ (S \ W).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨A,b,z,c⟩ := cells univ v τ hr hl q (by
    intro i _ x hx
    obtain ⟨v',w⟩ := mem_sdiff.mp hx
    apply le_trans _ (cover i)
    by_contra! ne
    exact w (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨v',ne⟩⟩))
  obtain ⟨E,e,s⟩ := exists_subset_card_eq z
  exact .inr ⟨E,e.trans (b.trans sdiff_subset),s,fun i => cell_sub (c i (mem_univ _)) e⟩

end Guard
end
