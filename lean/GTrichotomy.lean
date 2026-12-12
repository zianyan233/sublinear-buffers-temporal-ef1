import GSelect

open Finset
open scoped Classical
noncomputable section
namespace Guard

variable {n l p T u : ℕ} {r K : ℝ} {S A : Finset ℕ}
  {v : Fin n → ℕ → ℝ} {U τ : Fin n → ℝ}

def HighPacket (chores : Bool) (r : ℝ) (v : Fin n → ℕ → ℝ) (U τ : Fin n → ℝ)
    (S : Finset ℕ) : Prop :=
  ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    (∃ a, ∀ i, U a < v a (f i)) ∧
    ∀ i j, if chores then v i (f i) ≤ max (r*v i (f j)) (τ i)
             else v i (f j) ≤ max (r*v i (f i)) (τ i)

theorem Ladder.extend (b : A ⊆ S) (h : Ladder r K v U A p T) :
    Ladder r K v U S p T := by
  obtain ⟨i,f,F,c,inj,fin,g,t,d,w⟩ := h
  exact ⟨i,f,F,c,inj,fun x hx => b (fin x hx),g,t,d,
    fun x hx W v pal z => w x hx W v pal (fun y hy => z y (b hy))⟩

/-- The complete free-set alternative for arbitrary nonnegative rows:
a bijective low packet, a high charging matching, or a new active ladder.
No assumption of a common order is made. -/
theorem search (hn : 0 < n) (hr : 1 < r) (hk : 1 < K)
    (hl : 0 < l) (k : K ≤ r^l) (hu : 0 < u) (hp : 0 < p)
    (nt : ∀ j, 0 ≤ τ j) (bound : ∀ j, U j ≤ r^u * τ j)
    (nn : ∀ j, ∀ x ∈ S, 0 ≤ v j x)
    (sz : n*needHigh n l p T u + (u+1)^n*n ≤ S.card) (chores : Bool) :
    (∃ E ⊆ S, E.card = n ∧ ∀ i : Fin n, Cell r (τ i) (v i) E) ∨
    HighPacket chores r v U τ S ∨ Ladder r K v U S p T := by
  rcases high_or_low v τ U hr hu bound sz with ⟨a,A,b,c,d⟩|h
  · have n' := fun j x hx => nn j x (b hx)
    rcases high_search hn hr hk hl k hu hp nt bound n' c chores with
      ⟨E,e,f,inj,m⟩|g
    · right; left
      have q : ∀ i, f i ∈ E := by
        intro i
        have t := m i
        split at t <;> exact (mem_filter.mp t).1
      refine ⟨f,inj,fun i => b (e (q i)),⟨a,fun i => d _ (e (q i))⟩,?_⟩
      intro i j
      have t := m i
      split at t
      · rw [if_pos (by assumption)]
        exact (mem_filter.mp t).2 _ (q j)
      · rw [if_neg (by assumption)]
        exact (mem_filter.mp t).2 _ (q j)
    · exact .inr (.inr (g.extend b))
  · exact .inl h

end Guard
end
