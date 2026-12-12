import GBase

namespace Guard.Clock

variable {j m b C n q x : ℕ}

/-- Actual SAS releases after j ticks. -/
def out (b m j : ℕ) := min m (j-b)

theorem queue (b m j : ℕ) : out b m j ≤ min m j ∧
    min m j ≤ out b m j + b ∧ out b m j ≤ out b m (j+1) ∧
    out b m (j+1) ≤ out b m j + 1 ∧ out b m (m+b) = m := by
  unfold out
  omega

theorem safe (during : j < m → j ≤ C+b) (done : m ≤ j → C = m) :
    out b m j ≤ C := by unfold out; omega

theorem period (qb : q ∣ b) (qj : q ∣ j) :
    out b m j = m ∨ q ∣ out b m j := by
  unfold out
  rcases le_total m (j-b) with h|h
  · exact .inl (min_eq_left h)
  · rw [min_eq_right h]; exact .inr (Nat.dvd_sub qj qb)

theorem free (res temp w : ℕ) (reserve : res ≤ n*x) (prior : temp ≤ q)
    (width : n*x+q+w ≤ b) : w ≤ b+1-res-temp := by omega

theorem drain (q s t : ℕ) (hp : 0 < q) (r : s % q = t) (room : q ≤ s) :
    t < q ∧ q+t ≤ s ∧ q ∣ (s-q-t) := by
  subst t
  have h := Nat.mod_lt s hp
  have b : q ≤ s-s%q := by
    have c := Nat.mul_le_mul_left q (show 1 ≤ s/q from (Nat.le_div_iff_mul_le hp).mpr (by simpa))
    rw [Nat.mul_one] at c
    have := Nat.mod_add_div s q
    omega
  refine ⟨h,by omega,?_⟩
  rw [show s-q-s%q=s-s%q-q by omega]
  exact Nat.dvd_sub (Nat.dvd_sub_mod _) dvd_rfl

end Guard.Clock
