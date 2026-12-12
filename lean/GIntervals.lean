import GBase
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped Classical
noncomputable section
namespace Guard

section
variable {I : Type*} [Fintype I] {D : ℕ}

def Determine (A : Finset (I → Fin D)) (j : I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (∀ k, k ≠ j → x k = y k) → x j = y j

/-- Each bad event determines one coordinate from all the others. -/
theorem omit_coordinate {A : Finset (I → Fin D)} {j : I} (d : Determine A j) :
    A.card * D ≤ Fintype.card (I → Fin D) := by
  let W := A ×ˢ (univ : Finset (Fin D))
  let f : ((I → Fin D) × Fin D) → I → Fin D :=
    fun p k => if k = j then p.2 else p.1 k
  have inj : Set.InjOn f (↑W : Set ((I → Fin D) × Fin D)) := by
    intro x hx y hy h
    have e : ∀ k, k ≠ j → x.1 k = y.1 k := fun k hk => by
      simpa [f,hk] using congrFun h k
    have q := d x.1 (mem_product.mp hx).1 y.1 (mem_product.mp hy).1 e
    apply Prod.ext
    · funext k
      by_cases g : k = j
      · subst k; exact q
      · exact e k g
    · simpa [f] using congrFun h j
  have b := card_le_univ (W.image f)
  rw [card_image_of_injOn inj] at b
  simpa [W] using b

theorem joint {J : Type*} [Fintype J] (A : J → Finset (I → Fin D))
    (d : ∀ j, ∃ i, Determine (A j) i) (size : Fintype.card J < D) :
    ∃ x, ∀ j, x ∉ A j := by
  let W := (univ : Finset J).biUnion A
  have b : W.card * D ≤ Fintype.card J * Fintype.card (I → Fin D) := by
    refine (Nat.mul_le_mul_right D card_biUnion_le).trans ?_
    rw [sum_mul]
    calc
      _ ≤ ∑ _j : J, Fintype.card (I → Fin D) := by
        apply sum_le_sum
        intro j _
        obtain ⟨i,t⟩ := d j
        exact omit_coordinate t
      _ = _ := by simp
  have ht : 0 < D := Nat.zero_lt_of_lt size
  have nonempty : Nonempty (I → Fin D) := ⟨fun _ => ⟨0,ht⟩⟩
  have c : 0 < Fintype.card (I → Fin D) := Fintype.card_pos_iff.mpr nonempty
  by_contra! bad
  have f : univ ⊆ W := by
    intro x _
    obtain ⟨j,hj⟩ := bad x
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  have k := card_le_card f
  rw [card_univ] at k
  have v := (Nat.mul_le_mul_right D k).trans b
  rw [Nat.mul_comm _ D] at v
  exact not_le_of_gt (Nat.mul_lt_mul_of_pos_right size c) v

end

variable {D n : ℕ} {K : ℝ}

/-- Simultaneously choose n+1 packets with disjoint expanded intervals
in every common active row. Candidate indices across slots need not be
distinct a priori, and the order may depend on the row. -/
theorem interval_choice
    (lo hi : Fin n → Fin (n+1) → Fin D → ℝ)
    (act : Fin n → Fin (n+1) → Prop)
    (sep : ∀ i j, act i j → ∀ a b, a ≠ b →
      K*hi i j a < lo i j b ∨ K*hi i j b < lo i j a)
    (width : n*(n+1)*(n+1) < D) :
    ∃ x : Fin (n+1) → Fin D,
      ∀ i j k, j ≠ k → act i j → act i k →
        K*hi i j (x j) < lo i k (x k) ∨ K*hi i k (x k) < lo i j (x j) := by
  let A : Fin n × Fin (n+1) × Fin (n+1) → Finset (Fin (n+1) → Fin D) :=
    fun t => univ.filter fun x =>
      let i := t.1
      let j := t.2.1
      let k := t.2.2
      j ≠ k ∧ act i j ∧ act i k ∧
        lo i j (x j) ≤ lo i k (x k) ∧ lo i k (x k) ≤ K*hi i j (x j)
  have d : ∀ t, ∃ j, Determine (A t) j := by
    rintro ⟨i,j,k⟩
    refine ⟨j,?_⟩
    intro x hx y hy eq
    obtain ⟨_,jk,a,_,u,v⟩ := mem_filter.mp hx
    obtain ⟨_,_,_,_,u',v'⟩ := mem_filter.mp hy
    change lo i j (x j) ≤ lo i k (x k) at u
    change lo i k (x k) ≤ K*hi i j (x j) at v
    change lo i j (y j) ≤ lo i k (y k) at u'
    change lo i k (y k) ≤ K*hi i j (y j) at v'
    have v₀ := eq k (Ne.symm jk)
    rw [v₀] at u v
    by_contra ne
    rcases sep i j a _ _ ne with c|c
    · exact not_lt_of_ge (u'.trans v) c
    · exact not_lt_of_ge (u.trans v') c
  obtain ⟨x,hx⟩ := joint A d (by simp [Fintype.card_prod,←Nat.mul_assoc,width])
  refine ⟨x,?_⟩
  intro i j k jk a b
  by_contra! u
  rcases le_total (lo i j (x j)) (lo i k (x k)) with c|c
  · exact hx (i,j,k) (mem_filter.mpr ⟨mem_univ _,jk,a,b,c,u.1⟩)
  · exact hx (i,k,j) (mem_filter.mpr ⟨mem_univ _,jk.symm,b,a,c,u.2⟩)

theorem width_room (n : ℕ) : n*(n+1)*(n+1) < 3*n*(n*(n+1))+1 := by
  nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) n, Nat.zero_le (n^3)]

end Guard
end
