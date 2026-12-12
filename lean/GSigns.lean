import GCells
import GCharge

open Finset
open scoped Classical
noncomputable section
namespace Guard

variable {n u L T p l i j : ℕ} {S : Finset ℕ}
  {r K τ U W : ℝ} {f : ℕ → ℝ}

structure Segment (r τ : ℝ) (L : ℕ) (f : ℕ → ℝ) : Prop where
  above : ∀ i < L, τ < f i
  falls : ∀ i j, i < j → j < L → r*f j < f i

/-- On goods the last witness may be at the threshold. -/
theorem goods_segment (hn : 0 < n) (v : Fin n → ℕ → ℝ) (a : Fin n → ℝ)
    (sz : n*(L+1)*n+n ≤ S.card) :
    (∃ A ⊆ S, Search.Match (Search.Tops r v a A)) ∨
    ∃ i : Fin n, ∃ g : ℕ → ℕ, (∀ b < L, g b ∈ S) ∧ Segment r (a i) L (v i ∘ g) := by
  rcases Search.chain hn (Search.tops_step hn r v a) sz with h|⟨i,g,h,u⟩
  · exact .inl h
  let z : ℕ → Fin (L+1) := fun b => ⟨min b L,by omega⟩
  refine .inr ⟨i,g ∘ z,fun b _ => h _,?_,?_⟩
  · intro b hb
    exact (u (z b) (z L) (by change min b L < min L L; omega)).2
  · intro b c e d
    exact (u (z b) (z c) (by change min b L < min c L; omega)).1

/-- On chores the first witness may be zero. Discard it and reverse. -/
theorem chore_segment (hn : 0 < n) (hr : 0 ≤ r) (v : Fin n → ℕ → ℝ)
    (a : Fin n → ℝ) (sz : n*(L+1)*n+n ≤ S.card) :
    (∃ A ⊆ S, Search.Match (Search.Bottoms r v a A)) ∨
    ∃ i : Fin n, ∃ g : ℕ → ℕ, (∀ b < L, g b ∈ S) ∧ Segment r (a i) L (v i ∘ g) := by
  rcases Search.chain hn (Search.bottoms_step hn hr v a) sz with h|⟨i,g,h,u⟩
  · exact .inl h
  let z : ℕ → Fin (L+1) := fun b => ⟨L-b,by omega⟩
  refine .inr ⟨i,g ∘ z,fun b _ => h _,?_,?_⟩
  · intro b hb
    exact (u (z L) (z b) (by change L-L < L-b; omega)).2
  · intro b c e d
    exact (u (z c) (z b) (by change L-c < L-b; omega)).1

namespace Segment
variable (g : Segment r τ L f)
include g

theorem jump (hr : 1 < r) (hl : 0 < l) (a : i+l < L) : r^l*f (i+l) < f i := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [pow_succ,mul_assoc,Nat.add_succ]
    have b := g.falls (i+l) (i+l+1) (by omega) (by omega)
    have e := mul_lt_mul_of_pos_left b (show 0 < r^l by positivity)
    rcases Nat.eq_zero_or_pos l with h|h
    · subst l; simpa using e
    · exact e.trans (ih h (by omega))

theorem desc (hr : 1 < r) (nt : 0 ≤ τ) (a : i < j) (b : j < L) : f j < f i :=
  (le_mul_of_one_le_left (nt.trans (g.above j b).le) hr.le).trans_lt (g.falls _ _ a b)

theorem exceed (hr : 1 < r) (hu : 0 < u) (bd : U ≤ r^u*τ) (h : i+u < L) :
    U < f i :=
  (bd.trans (mul_le_mul_of_nonneg_left (g.above _ h).le (by positivity))).trans_lt
    (g.jump hr hu h)

theorem stride (hr : 1 < r) (nt : 0 ≤ τ) (hl : 0 < l) (k : K ≤ r^l)
    (sz : l*p ≤ L) (hk : 0 ≤ K) :
    Path (Down K (fun a => f (l*a))) (range p) := by
  intro a ha b hb h
  have v := mem_range.mp hb
  have c : l*a+l ≤ l*b := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  have q := Nat.mul_lt_mul_of_pos_left v hl
  have e : f (l*b) ≤ f (l*a+l) := by
    rcases c.lt_or_eq with m|m
    · exact (g.desc hr nt m (by omega)).le
    · rw [m]
  exact ((mul_le_mul_of_nonneg_left e hk).trans
    (mul_le_mul_of_nonneg_right k (nt.trans (g.above _ (by omega)).le))).trans_lt
      (g.jump hr hl (by omega))

theorem pay (A : Finset ℝ) (inside : ∀ j < L, f j ∈ A)
    (hr : 1 < r) (nt : 0 ≤ τ) (hu : 0 < u) (bd : U ≤ r^u*τ)
    (h : i < j) (s : j+T+u ≤ L) (rec : f i ≤ W) :
    Charge A T U W := by
  let B := (range T).image fun x => f (j+x)
  refine ⟨B,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hx
    exact inside _ (by omega)
  · have inj : Set.InjOn (fun x => f (j+x)) ↑(range T) := by
      intro x hx y hy e
      have vx := mem_range.mp hx
      have vy := mem_range.mp hy
      rcases lt_trichotomy x y with d|d|d
      · exact False.elim ((g.desc (i:=j+x) (j:=j+y) hr nt (by omega) (by omega)).ne e.symm)
      · exact d
      · exact False.elim ((g.desc (i:=j+y) (j:=j+x) hr nt (by omega) (by omega)).ne e)
    simp [B,card_image_of_injOn inj]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hx
    exact ⟨g.exceed hr hu bd (by omega),
      (g.desc (i:=i) (j:=j+x) hr nt (by omega) (by omega)).le.trans rec⟩

end Segment
end Guard
end
