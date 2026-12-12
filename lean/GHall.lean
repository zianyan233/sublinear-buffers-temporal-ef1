import GBase
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sort

open Finset
open scoped Classical
noncomputable section
namespace Guard

namespace Search

variable {n k Z : ℕ} {S : Finset ℕ} {r : ℝ}
  {v : Fin n → ℕ → ℝ} {τ : Fin n → ℝ}

def Match (T : Fin n → Finset ℕ) := ∃ f : Fin n → ℕ, Function.Injective f ∧
  ∀ i, f i ∈ T i

theorem deficient {T : Fin n → Finset ℕ} (bad : ¬Match T) :
    ∃ i : Fin n, ∃ U : Finset ℕ, T i ⊆ U ∧ U.card < n := by
  have v : ¬ (∀ s : Finset (Fin n), s.card ≤ (s.biUnion T).card) := by
    exact mt (all_card_le_biUnion_card_iff_existsInjective' T).mp bad
  push Not at v
  obtain ⟨s,hs⟩ := v
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hs)
  refine ⟨i,s.biUnion T,fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩,hs.trans_le ?_⟩
  simpa using card_le_univ s

def Tops (r : ℝ) (v : Fin n → ℕ → ℝ) (τ : Fin n → ℝ) (S : Finset ℕ)
    (i : Fin n) :=
  S.filter fun x => ∀ y ∈ S, v i y ≤ max (r*v i x) (τ i)

def Bottoms (r : ℝ) (v : Fin n → ℕ → ℝ) (τ : Fin n → ℝ) (S : Finset ℕ)
    (i : Fin n) :=
  S.filter fun x => ∀ y ∈ S, v i x ≤ max (r*v i y) (τ i)

def Step (T : Finset ℕ → Fin n → Finset ℕ) (R : Fin n → ℕ → ℕ → Prop) :=
  ∀ A : Finset ℕ, n ≤ A.card → ¬Match (T A) →
    ∃ i : Fin n, ∃ x ∈ A, ∃ U : Finset ℕ, U.card < n ∧
      ∀ y ∈ A \ U, R i x y

theorem tops_step (hn : 0 < n) (r : ℝ) (v : Fin n → ℕ → ℝ) (τ : Fin n → ℝ) :
    Step (Tops r v τ) (fun i x y => r*v i y < v i x ∧ τ i < v i x) := by
  intro A enough bad
  obtain ⟨i,U,u,h⟩ := deficient bad
  obtain ⟨x,hx,m⟩ := A.exists_max_image (v i) (card_pos.mp (hn.trans_le enough))
  refine ⟨i,x,hx,U,h,?_⟩
  intro y hy
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  apply max_lt_iff.mp
  by_contra! z
  exact b (u (mem_filter.mpr ⟨a,fun t ht => (m t ht).trans z⟩))

theorem bottoms_step (hn : 0 < n) (hr : 0 ≤ r) (v : Fin n → ℕ → ℝ) (τ : Fin n → ℝ) :
    Step (Bottoms r v τ) (fun i x y => r*v i x < v i y ∧ τ i < v i y) := by
  intro A enough bad
  obtain ⟨i,U,u,h⟩ := deficient bad
  obtain ⟨x,hx,m⟩ := A.exists_min_image (v i) (card_pos.mp (hn.trans_le enough))
  refine ⟨i,x,hx,U,h,?_⟩
  intro y hy
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  by_contra! z
  have l : v i y ≤ max (r*v i x) (τ i) := le_of_not_gt fun c =>
    not_lt_of_ge (z (max_lt_iff.mp c).1) (max_lt_iff.mp c).2
  apply b
  apply u
  refine mem_filter.mpr ⟨a,?_⟩
  intro t ht
  apply l.trans
  apply max_le_max _ le_rfl
  exact mul_le_mul_of_nonneg_left (m t ht) hr

variable {T : Finset ℕ → Fin n → Finset ℕ} {R : Fin n → ℕ → ℕ → Prop}

/-- Successful matches may be found after hiding, not just in
the original top-choice graph. -/
theorem sweep (hn : 0 < n) (step : Step T R)
    (bad : ∀ A ⊆ S, ¬Match (T A)) (sz : k*n+n ≤ S.card) :
    ∃ f : ℕ → Fin n, ∃ g : ℕ → ℕ, (∀ a < k, g a ∈ S) ∧
    ∀ a < k, ∀ b < k, a < b → R (f a) (g a) (g b) := by
  induction k generalizing S with
  | zero => exact ⟨fun _ => ⟨0,hn⟩,fun _ => 0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨i,x,hx,U,u,e⟩ := step S (by omega) (bad S Subset.rfl)
    have sub : S \ U ⊆ S := sdiff_subset
    have bound := card_le_card_sdiff_add_card (s:=S) (t:=U)
    rw [Nat.succ_mul] at sz
    obtain ⟨f,g,a,b⟩ := ih (S:=S \ U) (fun A y => bad A (y.trans sub)) (by omega)
    refine ⟨fun j => Nat.casesOn j i f,fun j => Nat.casesOn j x g,?_,?_⟩
    · rintro (_|j) h
      · exact hx
      · exact sub (a j (by omega))
    · rintro (_|j) h (_|l) h' d
      · omega
      · exact e _ (a l (by omega))
      · omega
      · exact b j (by omega) l (by omega) (by omega)

theorem chain (hn : 0 < n) (step : Step T R)
    (sz : n*Z*n+n ≤ S.card) :
    (∃ A ⊆ S, Match (T A)) ∨
      ∃ i : Fin n, ∃ g : Fin Z → ℕ, (∀ a, g a ∈ S) ∧ ∀ a b, a < b → R i (g a) (g b) := by
  by_cases a : ∃ A ⊆ S, Match (T A)
  · exact .inl a
  push Not at a
  obtain ⟨f,g,x,v⟩ := sweep hn step a sz
  obtain ⟨i,_,h⟩ := fiber (t:=univ) (s:=range (n*Z)) (p:=Z) f
    (fun _ _ => mem_univ _) ⟨⟨0,hn⟩,mem_univ _⟩ (by simp)
  obtain ⟨A,y,card⟩ := exists_subset_card_eq h
  let l := A.orderEmbOfFin card
  have q : ∀ a : Fin Z, l a < n*Z ∧ f (l a) = i := by
    intro j
    have m := mem_filter.mp (y (A.orderEmbOfFin_mem card j))
    exact ⟨mem_range.mp m.1,m.2⟩
  refine .inr ⟨i,fun j => g (l j),fun j => x _ (q j).1,?_⟩
  intro j k jk
  have b := v _ (q j).1 _ (q k).1 (l.strictMono jk)
  rw [(q j).2] at b
  exact b

end Search
end Guard
end
