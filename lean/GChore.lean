import GDrain
import GAccount
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

variable {P : Finset ℕ} {K M β r ε U a b x old extra bonus : ℝ}
    {n i j q h m L : ℕ} {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ}

/-- The guard and cyclic portions are disjoint. Dg and Dc record
actual deleted positions; the old history never needs a deletion. -/
theorem guarded_chore
    (guards : Packets P (range n) v K M)
    (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (size : P.card ≤ q) (scale : 2 * (q : ℝ) + 2 ≤ ε * K)
    (history : old ≤ 2 * M) (last : K * extra ≤ q * ∑ p ∈ P, v p j)
    (reverse_pick : ∀ p ∈ P, ∀ z < i, v p i ≤ v p z)
    (len : h*n ≤ m) (nw : ∀ s<m, 0 ≤ w s) (pick : Cheapest w n m i)
    (hb : 0 ≤ β) (hr : 1 ≤ r) (he : 0 ≤ ε) (slack : β * (r+2*ε) ≤ 1)
    (ha : 0 ≤ a) (priorCredit : 0 ≤ b) (nb : 0 ≤ bonus)
    (ref : U ≤ a + (b + ∑ p ∈ P, v p j) + ∑ t ∈ range h, value w n j t)
    (pass : x ≤ r*a+ε*U) :
    ∃ Dg ⊆ P, ∃ Dc ⊆ range h, Dg.card + Dc.card ≤ 1 ∧
      β * (x + (old + extra + ∑ p ∈ P \ Dg, v p i) +
        ∑ t ∈ range h \ Dc, value w n i t) ≤
      a + (b + ∑ p ∈ P, v p j) + (∑ t ∈ range h, value w n j t) + bonus := by
  have hri := mem_range.mpr hi
  have hrj := mem_range.mpr hj
  have nc := full_nrec hj len nw
  rw [complete_turns hj] at nc
  have comp (y z : ℝ) (active : y ≤ ε * ∑ p ∈ P, v p j)
      (cyclic : z ≤ ∑ t ∈ range h, value w n j t) :
      β * (x + y + z) ≤
        a + (b + ∑ p ∈ P, v p j) + (∑ t ∈ range h, value w n j t) + bonus := by
    apply le_add_of_le_of_nonneg _ nb
    apply fair hb hr he slack ha (add_nonneg priorCredit (guards.credit hrj)) nc ref pass _ cyclic
    exact active.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left priorCredit).trans
      (le_add_of_nonneg_right nc)) he)
  rcases lt_or_gt_of_ne ne with ij|ji
  · obtain ⟨p,hp,ag⟩ := guards.exempt hri hrj size scale history last
    refine ⟨{p},singleton_subset_iff.mpr hp,∅,empty_subset _,by simp,?_⟩
    rw [sdiff_singleton_eq_erase, sdiff_empty]
    exact comp _ _ ag (cheap_complete ij hj h len pick)
  · have ag := guards.priority hri hrj ne (fun p hp => reverse_pick p hp j ji)
      size scale history last
    obtain ⟨D,sd,cd,cy⟩ := cheap_prefix hi hj ne len nw pick
    rw [complete_turns hi] at sd cy
    rw [complete_turns hj] at cy
    refine ⟨∅,empty_subset _,D,sd,by simpa using cd,?_⟩
    rw [sdiff_empty]
    exact comp _ _ ag cy

/-- A row with no active guards has no past active receipts and cannot
be the designated recipient of the extras. Any cyclic prefix works. -/
theorem plain_chore
    (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (len : L ≤ m) (nw : ∀ s<m, 0 ≤ w s) (pick : Cheapest w n m i)
    (hb : 0 ≤ β) (hr : 1 ≤ r) (he : 0 ≤ ε) (slack : β * (r+2*ε) ≤ 1)
    (ha : 0 ≤ a) (nb : 0 ≤ bonus)
    (ref : U ≤ a + ∑ t ∈ turns n L j, value w n j t)
    (pass : x ≤ r*a+ε*U) :
    ∃ Dc ⊆ turns n L i, Dc.card ≤ 1 ∧
      β * (x + ∑ t ∈ turns n L i \ Dc, value w n i t) ≤
      a + (∑ t ∈ turns n L j, value w n j t) + bonus := by
  obtain ⟨D,sd,cd,cy⟩ := cheap_prefix hi hj ne len nw pick
  refine ⟨D,sd,cd,le_add_of_le_of_nonneg ?_ nb⟩
  have nc := full_nrec hj len nw
  have ok := fair hb hr he slack ha (le_refl 0) nc (by simpa using ref) pass
    (mul_nonneg he (add_nonneg (le_refl 0) nc)) cy
  simpa using ok

/-- n consecutive reversed choices on a packet are globally consistent
across observer rows: the item at z is still present when i chooses. -/
theorem reversed_guard_order
    (hi : i<n)
    (greedy : ∀ p ∈ P, ∀ t<n, n-1-i ≤ t → v p i ≤ v p (n-1-t)) :
    ∀ p ∈ P, ∀ z<i, v p i ≤ v p z := by
  intro p hp z hz
  have e := greedy p hp (n-1-z) (by omega) (by omega)
  rw [show n-1-(n-1-z)=z by omega] at e
  exact e

/-- The set-aside residue makes the cyclic portion divisible by n.
There are enough chores to use q guards and the disjoint residue. -/
theorem chore_residue (all : q ≤ L) (pos : 0 < q)
    (div : n ∣ q) :
    (L%q < q) ∧ q + (L%q) ≤ L ∧ q ∣ (L-q-L%q) ∧ n ∣ (L-q-L%q) := by
  have cut := Nat.mod_add_div L q
  have t : 1 ≤ L/q := (Nat.le_div_iff_mul_le pos).mpr (by simpa using all)
  have val := Nat.mul_le_mul_left q t
  have eq : L-q-L%q = q * (L/q-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  rw [eq]
  exact ⟨Nat.mod_lt _ pos,by omega,dvd_mul_right _ _,dvd_mul_of_dvd_left div _⟩

/-- No ordinary q-checkpoint enters the final residue; each has an
integral number of complete forward rounds after the reverse guards. -/
theorem chore_checkpoint {z : ℕ} (out : z ≤ L) (hit : q ∣ z) (div : n ∣ q) :
    z ≤ L-L%q ∧ n ∣ (z-q) := by
  have e : z + L%q ≤ L := by
    obtain ⟨k,rfl⟩ := hit
    by_cases hq : q = 0
    · simp [hq]
    have le : k ≤ L/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using out)
    have cmp := Nat.mul_le_mul_left q le
    have eq := Nat.mod_add_div L q
    omega
  exact ⟨by omega,dvd_trans div (Nat.dvd_sub hit (dvd_refl _))⟩

end Guard.Account
end
