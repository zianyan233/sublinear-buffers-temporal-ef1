import GEnvelope
import GTime
import GIndices
import GIntervals

open Finset
open scoped Classical
noncomputable section
namespace Guard.Size

def period (n : ℕ) := n*(n+1)
def choices (n : ℕ) := 3*n*period n+1
def payload (n t : ℕ) := n*(2*((n*t+1)*choices n+n+2)+1)
def levels (n t : ℕ) := t^(3^(n-1))
def allowance (n N : ℕ) : ℝ := (period n:ℝ)*N+n*2^n*(N:ℝ)^(n^2)

theorem cover {ε r U C : ℝ} {u : ℕ} (he : 0 < ε) (hc : 0 < C)
    (a : 0 ≤ U) (h : C/ε ≤ r^u) : U ≤ r^u * (ε*U/C) := by
  rw [←mul_div_assoc,le_div_iff₀ hc]
  have q := (div_le_iff₀ he).mp h
  linarith only [mul_le_mul_of_nonneg_right q a]

/-- Uniform availability of the next free-pool step. The constant
precedes the palette bound, the signs, the actual rows and all history.
The time-step invariant and order of releasing packets are separate. -/
theorem uniform_search {n l : ℕ} {r K ε : ℝ} (hn : 0 < n)
    (hr : 1 < r) (he : 0 < ε) (hk : 1 < K) (hl : 0 < l) (k : K ≤ r^l) :
    ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ t b : ℕ,
      0 < t ∧ (t-1)^(3^(n-1)+1) ≤ N ∧ N < t^(3^(n-1)+1) ∧
      period n ∣ b ∧ b < c*levels n t ∧
      ∀ (chores : Bool) (v : Fin n → ℕ → ℝ) (U : Fin n → ℝ) (S : Finset ℕ),
        (∀ i, 0 ≤ U i) → (∀ i, ∀ x ∈ S, 0 ≤ v i x) →
        b ≤ S.card+n*payload n t+period n →
        (let τ := fun i => ε*U i / allowance n N
         (∃ E ⊆ S, E.card = n ∧ ∀ i : Fin n, Cell r (τ i) (v i) E) ∨
          HighPacket chores r v U τ S ∨ Ladder r K v U S (payload n t) (levels n t)) := by
  let q := period n
  let d := 3^(n-1)
  let D := choices n
  let m := n*(2*((n+1)*D+n+2)+1)
  obtain ⟨s,sp,sg,ss⟩ := exists_scale (ε:=ε) hr n q d
  refine ⟨coefficient n q l m s,?_⟩
  intro N hN
  obtain ⟨t,ht,x,y⟩ := least N d
  let u := s*(t+1)
  have up : 0 < u := by unfold u; positivity
  have qp : 0 < q := by unfold q period; positivity
  have pp : 0 < payload n t := by unfold payload; positivity
  let base := required n q l (payload n t) (levels n t) u
  obtain ⟨b,dv,be,le⟩ := round_up q base qp
  have a : payload n t ≤ m*t := ladder_bound (D:=D) ht rfl
  have g : allowance n N / ε ≤ r^u :=
    log_bound (zero_lt_one.trans hr) he sg ss hn y.le
  have ac : 0 < allowance n N := by unfold allowance; positivity
  have bnd := polynomial hn ht q l a (show u ≤ s*(t+1) from le_rfl)
  refine ⟨t,b,ht,x,y,dv,le.trans_le bnd,?_⟩
  intro chores v U S nu nn enough
  have w : n*needHigh n l (payload n t) (levels n t) u+(u+1)^n*n ≤ S.card := by
    unfold base required at be
    unfold q at be
    omega
  exact search hn hr hk hl k up pp
    (fun i => div_nonneg (mul_nonneg he.le (nu i)) ac.le)
    (fun i => cover he ac (nu i) g) nn w chores

end Guard.Size
end
