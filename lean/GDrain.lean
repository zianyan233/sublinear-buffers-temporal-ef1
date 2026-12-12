import GReserve
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

/-- Number of positions t*n+i strictly below the released length L. -/
def picks (n L i : ℕ) := (L+n-1-i)/n

def turns (n L i : ℕ) : Finset ℕ := range (picks n L i)

def value (w : ℕ → ℝ) (n i t : ℕ) := w (t*n+i)

def Best (w : ℕ → ℝ) (n m i : ℕ) : Prop :=
  ∀ t s : ℕ, t*n+i ≤ s → s < m → w s ≤ w (t*n+i)

def Cheapest (w : ℕ → ℝ) (n m i : ℕ) : Prop :=
  ∀ t s : ℕ, t*n+i ≤ s → s < m → w (t*n+i) ≤ w s

variable {n m L i j t : ℕ} {w : ℕ → ℝ}

theorem picks_iff (hi : i<n) : t < picks n L i ↔ t*n+i<L := by
  unfold picks
  rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (by omega : n>0), Nat.add_mul, Nat.one_mul]
  omega

theorem turns_iff (hi : i<n) : t ∈ turns n L i ↔ t*n+i<L := by
  rw [turns, mem_range, picks_iff hi]

theorem complete_turns (hi : i<n) (h : ℕ) : turns n (h*n) i = range h := by
  ext t
  rw [turns_iff hi,mem_range]
  constructor
  · intro e
    by_contra! z
    have := Nat.mul_le_mul_right n z
    omega
  · intro e
    have a := Nat.mul_le_mul_right n (Nat.succ_le_of_lt e)
    rw [Nat.succ_mul] at a
    omega

theorem turn_before (hi : i<n) (hj : j<n) (ij : i<j) :
    turns n L j ⊆ turns n L i := by
  intro s hs
  rw [turns_iff hi]
  rw [turns_iff hj] at hs
  omega

theorem full_nrec (hi : i<n) (len : L ≤ m) (nw : ∀ s<m, 0 ≤ w s) :
    0 ≤ ∑ t ∈ turns n L i, value w n i t := by
  apply sum_nonneg
  intro t ht
  exact nw _ (lt_of_lt_of_le ((turns_iff hi).mp ht) len)

/-- If i's greedy turn is earlier than j's, each of j's goods is
covered by i in the same cycle. Otherwise omit just j's first good. -/
theorem best_prefix (hi : i<n) (hj : j<n) (ne : i ≠ j) (len : L ≤ m)
    (nw : ∀ s<m, 0 ≤ w s) (pick : Best w n m i) :
    ∃ D ⊆ turns n L j, D.card ≤ 1 ∧
      ∑ t ∈ turns n L j \ D, value w n j t ≤ ∑ t ∈ turns n L i, value w n i t := by
  rcases lt_or_gt_of_ne ne with ij|ji
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [sdiff_empty]
    refine (sum_le_sum (g:=value w n i) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (turn_before hi hj ij)
        (fun t ht _ => nw _ (((turns_iff hi).mp ht).trans_le len)))
    intro t ht
    exact pick t _ (by omega) (((turns_iff hj).mp ht).trans_le len)
  · cases e : picks n L j with
    | zero =>
      refine ⟨∅, empty_subset _, by simp, ?_⟩
      simpa [turns,e] using (full_nrec hi len nw)
    | succ a =>
      have eq : turns n L j = range (a+1) := by rw [turns,e]
      rw [eq]
      have z : 0 ∈ range (a+1) := mem_range.mpr (by omega)
      refine ⟨{0}, singleton_subset_iff.mpr z, by simp, ?_⟩
      rw [sdiff_singleton_eq_erase, sum_erase_eq_sub z, sum_range_succ', add_sub_cancel_right]
      have e' : ∀ t ∈ range a, (t+1)*n+j<L := by
        intro t ht
        apply (picks_iff hj).mp
        rw [e]
        exact Nat.succ_lt_succ (mem_range.mp ht)
      have sub : range a ⊆ turns n L i := by
        intro t ht
        rw [turns_iff hi]
        have hl := e' t ht
        rw [Nat.succ_mul] at hl
        omega
      refine (sum_le_sum (g:=value w n i) ?_).trans
        (sum_le_sum_of_subset_of_nonneg sub
          (fun t ht _ => nw _ (((turns_iff hi).mp ht).trans_le len)))
      intro t ht
      exact pick t _ (by rw [Nat.succ_mul]; omega) ((e' t ht).trans_le len)

/-- Earlier chooser needs no exemption at a full-cycle checkpoint. -/
theorem cheap_complete (ij : i<j) (hj : j<n) (h : ℕ)
    (len : h*n ≤ m) (pick : Cheapest w n m i) :
    ∑ t ∈ range h, value w n i t ≤ ∑ t ∈ range h, value w n j t := by
  apply sum_le_sum
  intro t ht
  have sub : t ∈ turns n (h*n) j := by rw [complete_turns hj]; exact ht
  exact pick t _ (by omega) (((turns_iff hj).mp sub).trans_le len)

/-- All but possibly i's last chore can be charged to j's next choice.
If i is earlier, use j's same-round choice instead. -/
theorem cheap_prefix (hi : i<n) (hj : j<n) (ne : i ≠ j) (len : L ≤ m)
    (nw : ∀ s<m, 0 ≤ w s) (pick : Cheapest w n m i) :
    ∃ D ⊆ turns n L i, D.card ≤ 1 ∧
      ∑ t ∈ turns n L i \ D, value w n i t ≤ ∑ t ∈ turns n L j, value w n j t := by
  cases e : picks n L i with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    simpa [turns,e] using (full_nrec hj len nw)
  | succ a =>
    have eq : turns n L i = range (a+1) := by rw [turns,e]
    rw [eq]
    have z : a ∈ range (a+1) := mem_range.mpr (by omega)
    refine ⟨{a}, singleton_subset_iff.mpr z, by simp, ?_⟩
    rw [sdiff_singleton_eq_erase, sum_erase_eq_sub z, sum_range_succ, add_sub_cancel_right]
    have e' : ∀ t ∈ range a, (t+1)*n+i<L := by
      intro t ht
      apply (picks_iff hi).mp
      rw [e]
      exact Nat.succ_lt_succ (mem_range.mp ht)
    rcases lt_or_gt_of_ne ne with ij|ji
    · have sub : range a ⊆ turns n L j := by
        intro t ht
        rw [turns_iff hj]
        have hl := e' t ht
        rw [Nat.succ_mul] at hl
        omega
      refine (sum_le_sum (g:=value w n j) ?_).trans
        (sum_le_sum_of_subset_of_nonneg sub
          (fun t ht _ => nw _ (((turns_iff hj).mp ht).trans_le len)))
      intro t ht
      exact pick t _ (by omega) (((turns_iff hj).mp (sub ht)).trans_le len)
    · have sub : range (a+1) ⊆ turns n L j := by
        rw [← eq]
        exact turn_before hj hi ji
      have cmp : ∑ t ∈ range a, value w n i t ≤ ∑ t ∈ range (a+1), value w n j t := by
        rw [sum_range_succ']
        refine le_add_of_le_of_nonneg (sum_le_sum ?_) ?_
        · intro t ht
          have hl := e' t ht
          exact pick t _ (by rw [Nat.succ_mul]; omega) (by omega)
        · exact nw _ (((turns_iff hj).mp (sub (mem_range.mpr (by omega : 0<a+1)))).trans_le len)
      exact cmp.trans (sum_le_sum_of_subset_of_nonneg sub
        (fun t ht _ => nw _ (((turns_iff hj).mp ht).trans_le len)))

/-- Among n reserved goods, at least one survives until i's first turn.
S indexes their eventual positions in the entire drain, not its prefix. -/
theorem banked_credit (hi : i<n) (started : i<L) (len : L ≤ m)
    (nw : ∀ s<m, 0 ≤ w s) (pick : Best w n m i)
    {S : Finset ℕ} {B : ℝ} (size : n ≤ S.card)
    (bank : ∀ s ∈ S, s < m ∧ B ≤ w s) :
    B ≤ ∑ t ∈ turns n L i, value w n i t := by
  have ex : ∃ s ∈ S, i ≤ s := by
    by_contra! h
    have small : S ⊆ range i := fun s hs => mem_range.mpr (h s hs)
    have := card_le_card small
    rw [card_range] at this
    omega
  obtain ⟨s,hs,b⟩ := ex
  have first : 0 ∈ turns n L i := by simpa [turns_iff hi] using started
  have bp : B ≤ value w n i 0 :=
    (bank s hs).2.trans (pick 0 s (by simpa using b) (bank s hs).1)
  exact bp.trans (single_le_sum (fun t ht => nw _ (((turns_iff hi).mp ht).trans_le len)) first)

end Guard.Account
end
