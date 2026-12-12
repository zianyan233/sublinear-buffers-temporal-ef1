import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
open scoped Classical
noncomputable section
namespace Guard

variable {I C : Type*} {s : Finset I} {t : Finset C} {p : ℕ}

/-- Weighted pigeonhole, with named fibers rather than mere cardinalities. -/
theorem fiber [DecidableEq C] (f : I → C) (h : ∀ i ∈ s, f i ∈ t)
    (nt : t.Nonempty) (sz : t.card * p ≤ s.card) :
    ∃ c ∈ t, p ≤ (s.filter fun i => f i = c).card := by
  by_contra! z
  have hh := Finset.sum_lt_sum_of_nonempty nt z
  rw [← card_eq_sum_card_fiberwise (f:=f) (s:=s) (t:=t) (fun {i} hi => h i hi)] at hh
  simp only [sum_const,smul_eq_mul] at hh
  exact (not_lt_of_ge sz) hh

section
variable {R : ℕ → ℕ → Prop} {S : Finset ℕ} {i j : ℕ}

def Path (R : ℕ → ℕ → Prop) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → R x y

def Ends (R : ℕ → ℕ → Prop) (A : Finset ℕ) (i : ℕ) : Prop :=
  i ∈ A ∧ (∀ x ∈ A, x ≤ i) ∧ Path R A

def height (S : Finset ℕ) (R : ℕ → ℕ → Prop) (i : ℕ) :=
  S.powerset.sup fun A => if Ends R A i then A.card else 0

theorem height_le {A : Finset ℕ} (h : A ⊆ S) (e : Ends R A i) :
    A.card ≤ height S R i := by
  unfold height
  refine le_trans ?_ (Finset.le_sup (mem_powerset.mpr h))
  simp [e]

theorem height_hit (hi : i ∈ S) (R : ℕ → ℕ → Prop) :
    ∃ A ⊆ S, Ends R A i ∧ A.card = height S R i := by
  have one : Ends R {i} i := by
    simp [Ends,Path]
  have pos : 1 ≤ height S R i := by
    simpa using (height_le (singleton_subset_iff.mpr hi) one)
  obtain ⟨A,h,e⟩ := S.powerset.exists_mem_eq_sup (powerset_nonempty _)
    (fun A => if Ends R A i then A.card else 0)
  change height S R i = if Ends R A i then A.card else 0 at e
  split at e
  · exact ⟨A,mem_powerset.mp h,by assumption,e.symm⟩
  · omega

theorem height_rise (hi : i ∈ S) (hj : j ∈ S) (ij : i < j) (r : R i j)
    (tr : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z) :
    height S R i < height S R j := by
  obtain ⟨A,sub,⟨e,m,p⟩,size⟩ := height_hit hi R
  have notin : j ∉ A := fun h => not_le_of_gt ij (m j h)
  have g : Ends R (insert j A) j := by
    refine ⟨mem_insert_self _ _,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|v
      · exact le_rfl
      · exact (m x v).trans ij.le
    · intro x hx y hy xy
      rcases mem_insert.mp hx with rfl|v
      · rcases mem_insert.mp hy with rfl|w
        · omega
        · exact False.elim (not_le_of_gt xy ((m y w).trans ij.le))
      rcases mem_insert.mp hy with rfl|w
      · rcases (m x v).lt_or_eq with e'|e'
        · exact tr x (sub v) i hi _ hj (p x v i e e') r
        · subst x; exact r
      · exact p x v y w xy
  have a := height_le (insert_subset hj sub) g
  rw [card_insert_of_notMem notin,size] at a
  exact a

end
end Guard
end
