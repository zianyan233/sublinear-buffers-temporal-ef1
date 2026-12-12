import GBase
import Mathlib.Order.Interval.Finset.Nat

open Finset
open scoped Classical
noncomputable section
namespace Guard.Index

variable {x y j n J D L : ℕ}

/-- Physical indices range from 0 to 2L; one may look from either end. -/
def band (L b x : ℕ) := L ≤ x+b ∧ x ≤ L+b

def view (L : ℕ) (forward : Bool) (x : ℕ) :=
  if forward then x else 2*L-x

theorem mirror (f : Bool) (h : x ≤ 2*L) : view L f (view L f x) = x := by
  cases f <;> simp [view]
  omega

theorem band_flip {b : ℕ} (f : Bool) (u : b ≤ L) (h : band L b x) :
    band L b (view L f x) := by
  unfold band at *
  cases f <;> simp only [view,Bool.false_eq_true,↓reduceIte] <;> omega

theorem cap (e : L = (J+1)*D+n+2) (v : j ≤ J) : j*D+D+n+1 < L := by
  rw [Nat.succ_mul] at e
  have := Nat.mul_le_mul_right D v
  omega

theorem fresh (z : y ∈ Ico 1 (D+1)) :
    band L D (L+y) := by
  obtain ⟨_,h⟩ := mem_Ico.mp z
  unfold band
  omega

theorem normal (e : L = (J+1)*D+n+2) (v : j < J)
    (b : band L (j*D) x) (hy : y ∈ Ico (x+1) (x+D+1)) :
    x < y ∧ band L ((j+1)*D) y ∧ y < 2*L := by
  have c := cap e v.le
  obtain ⟨a,d⟩ := mem_Ico.mp hy
  rw [Nat.succ_mul]
  unfold band at *
  omega

theorem normal_count (x D : ℕ) : (Ico (x+1) (x+D+1)).card = D := by
  rw [Nat.card_Ico]
  omega

/-- Along the row's increasing orientation, at most n+1 packet slots
are withheld. Even a partially overlapping set-aside still leaves D. -/
theorem terminal (e : L = (J+1)*D+n+2) (v : j ≤ J)
    (b : band L (j*D) x) (skip : Finset ℕ) (h : skip.card ≤ n+1) :
    ∃ W : Finset ℕ, W.card = D ∧
      ∀ y ∈ W, x < y ∧ y < 2*L ∧ y ∉ skip := by
  let E := Ico (x+1) (x+(D+n+1)+1)
  have s : E.card = D+n+1 := normal_count _ _
  have u := card_le_card_sdiff_add_card (s:=E) (t:=skip)
  obtain ⟨W,g,r⟩ := exists_subset_card_eq (show D ≤ (E \ skip).card by omega)
  refine ⟨W,r,?_⟩
  intro y hy
  obtain ⟨a,d⟩ := mem_sdiff.mp (g hy)
  obtain ⟨k,l⟩ := mem_Ico.mp a
  have c := cap e v
  unfold band at b
  exact ⟨by omega,by omega,d⟩

/-- In the receiving row of terminal leftovers, all reserved items
precede this row's own candidate packets. -/
theorem designated (e : L = (J+1)*D+n+2) (v : j ≤ J) (b : band L (j*D) x) :
    let first := Ico (x+1) (x+(n+1)+1)
    let rest := Ico (x+(n+1)+1) (x+(n+1)+D+1)
    first.card = n+1 ∧ rest.card = D ∧
    ∀ a ∈ first, ∀ c ∈ rest, x < a ∧ a < c ∧ c < 2*L := by
  refine ⟨normal_count _ _,normal_count _ _,?_⟩
  intro a ha c hc
  obtain ⟨u,y⟩ := mem_Ico.mp ha
  obtain ⟨q,w⟩ := mem_Ico.mp hc
  have g := cap e v
  unfold band at b
  omega

end Guard.Index
end
