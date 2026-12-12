import GBase
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped Classical
noncomputable section
namespace Guard

/-- Number of levels crossed in the complete input palette, not
an estimate formed by filling in gaps. -/
def rankAt (S : Finset ℝ) (x : ℝ) := (S.filter (· ≤ x)).card

def Charge (S : Finset ℝ) (m : ℕ) (x y : ℝ) :=
  ∃ F : Finset ℝ, F ⊆ S ∧ m ≤ F.card ∧ ∀ z ∈ F, x < z ∧ z ≤ y

section
variable {S : Finset ℝ} {x y z : ℝ} {m : ℕ}

theorem rank_mono (S : Finset ℝ) (h : x ≤ y) : rankAt S x ≤ rankAt S y :=
  card_le_card fun _ b => mem_filter.mpr
    ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.trans h⟩

theorem rank_charge (h : x ≤ y) (a : Charge S m x y) :
    rankAt S x + m ≤ rankAt S y := by
  obtain ⟨F,u,v,e⟩ := a
  let A := S.filter (· ≤ x)
  have d : Disjoint A F := disjoint_left.mpr
    (fun z hz zf => not_lt_of_ge (mem_filter.mp hz).2 (e z zf).1)
  have g : A ∪ F ⊆ S.filter (· ≤ y) := by
    intro z hz
    rcases mem_union.mp hz with r|r
    · exact mem_filter.mpr ⟨(mem_filter.mp r).1,(mem_filter.mp r).2.trans h⟩
    · exact mem_filter.mpr ⟨u r,(e z r).2⟩
  have b := card_le_card g
  rw [card_union_of_disjoint d] at b
  exact (Nat.add_le_add_left v _).trans b

theorem high_packet {I : Type*} (W : Finset I) (f : I → ℝ) (ne : W.Nonempty)
    (inside : ∀ i ∈ W, f i ∈ S) (high : ∀ i ∈ W, x < f i)
    (rec : ∀ z, (∀ i ∈ W, z ≤ f i) → z ≤ y) : Charge S 1 x y := by
  obtain ⟨i,hi,mi⟩ := W.exists_min_image f ne
  refine ⟨{f i},singleton_subset_iff.mpr (inside _ hi),by simp,?_⟩
  intro a ha
  rw [mem_singleton.mp ha]
  exact ⟨high i hi,rec _ mi⟩

end

variable {n M H J N t d : ℕ} {S : Fin n → Finset ℝ} {U V : Fin n → ℝ}

def score (S : Fin n → Finset ℝ) (U : Fin n → ℝ) :=
  ∑ i, rankAt (S i) (U i)

theorem score_mono (S : Fin n → Finset ℝ) (u : ∀ i, U i ≤ V i) :
    score S U ≤ score S V :=
  sum_le_sum fun i _ => rank_mono _ (u i)

theorem score_step (u : ∀ i, U i ≤ V i) (i : Fin n)
    (a : Charge (S i) M (U i) (V i)) : score S U + M ≤ score S V := by
  unfold score
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => rankAt (S j) (V j)) (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, rankAt (S j) (U j)) ≤
      ∑ j ∈ univ.erase i, rankAt (S j) (V j) := sum_le_sum fun j _ => rank_mono _ (u j)
  have := rank_charge (u i) a
  omega

/-- High ordinary transactions and paid ladder transactions are
counted separately. A high transaction is charged only once. -/
inductive History {n : ℕ} (S : Fin n → Finset ℝ) (M : ℕ) :
    ℕ → ℕ → (Fin n → ℝ) → Prop
  | initial (U : Fin n → ℝ) : History S M 0 0 U
  | low {h j U V} : History S M h j U → (∀ i, U i ≤ V i) → History S M h j V
  | high {h j U V} (i : Fin n) : History S M h j U → (∀ b, U b ≤ V b) →
      Charge (S i) 1 (U i) (V i) → History S M (h+1) j V
  | paid {h j U V} (i : Fin n) : History S M h j U → (∀ b, U b ≤ V b) →
      Charge (S i) M (U i) (V i) → History S M h (j+1) V

theorem score_bound (ev : History S M H J U) :
    H+J*M ≤ score S U := by
  induction ev with
  | initial => simp
  | low _ v ih => exact ih.trans (score_mono S v)
  | high i _ v e ih =>
    have := score_step (S:=S) v i e
    omega
  | paid i _ v e ih =>
    have := score_step (S:=S) v i e
    rw [Nat.succ_mul]
    omega

theorem count (hn : 0 < n) (p : ∀ i, (S i).card ≤ N) (cost : N < t^(d+1))
    (ev : History S (t^d) H J U) :
    H ≤ n*N ∧ J < n*t := by
  have a : score S U ≤ n*N := by
    calc
      _ ≤ ∑ _i : Fin n, N := sum_le_sum fun i _ =>
        (card_le_card (filter_subset _ _)).trans (p i)
      _ = n*N := by simp
  have g := (score_bound ev).trans a
  refine ⟨by omega,?_⟩
  by_contra! x
  have y := Nat.mul_le_mul_right (t^d) x
  have q := Nat.mul_lt_mul_of_pos_left cost hn
  rw [pow_succ,← mul_assoc,mul_right_comm] at q
  omega

end Guard
end
