import GThin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset
open scoped Classical
noncomputable section
namespace Guard.Size

variable {N n q d t l m p s : ℕ} {r ε : ℝ}

theorem dimension (hn : 0 < n) : n ≤ 3^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one]
  exact (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=a))).trans
    (Nat.pow_le_pow_left (by decide) a)

theorem least (N d : ℕ) :
    ∃ t : ℕ, 0 < t ∧ (t-1)^(d+1) ≤ N ∧ N < t^(d+1) := by
  have e : ∃ x : ℕ, N < x^(d+1) :=
    ⟨N+1,(Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by omega) _)⟩
  let a := Nat.find e
  have g : N < a^(d+1) := Nat.find_spec e
  have p : 0 < a := by
    by_contra! q
    have v : a = 0 := by omega
    rw [v,zero_pow (by omega)] at g
    omega
  refine ⟨a,p,?_,g⟩
  by_contra! h
  have : a ≤ a-1 := Nat.find_min' e h
  omega

theorem ladder_scale (l m t a : ℕ) :
    cost l (m*t) a = cost l m a * t^(3^a) := by
  induction a with
  | zero => simp [cost]
  | succ a ih =>
    rw [cost,ih,cost,pow_succ 3 a,pow_mul]
    ring

theorem cost_mono (v : p ≤ m) (l a : ℕ) : cost l p a ≤ cost l m a := by
  induction a with
  | zero => exact v
  | succ a ih => rw [cost,cost]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih _)

theorem ladder_bound {J D : ℕ} (ht : 0 < t) (eq : J=n*t) :
    n*(2*((J+1)*D+n+2)+1) ≤ n*(2*((n+1)*D+n+2)+1)*t := by
  subst J
  have g := Nat.mul_le_mul_left (n*(2*D+2*n+5)) (show 1 ≤ t from ht)
  rw [mul_one] at g
  nlinarith only [g]

/-- A multiplier depending only on fixed parameters. Let u be the
least positive exponent with r^u ≥ C/ε; s(t+1) suffices. -/
theorem log_bound (hr : 0 < r) (e : 0 < ε)
    (c : ((q : ℝ)+n*2^n)/ε ≤ r^s)
    (w : (2:ℝ)^((d+1)*n^2) ≤ r^s) (hn : 0 < n)
    (h : N ≤ t^(d+1)) :
    ((q:ℝ)*N+n*2^n*(N:ℝ)^(n^2))/ε ≤ r^(s*(t+1)) := by
  have qn : (N:ℝ) ≤ (N:ℝ)^(n^2) := by
    exact_mod_cast Nat.le_self_pow (show n^2 ≠ 0 by positivity) N
  have x : (t:ℝ) ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le
  have y : (N:ℝ) ≤ (t:ℝ)^(d+1) := by exact_mod_cast h
  have z : (N:ℝ)^(n^2) ≤ (r^s)^t := by
    have f := pow_le_pow_left₀ (Nat.cast_nonneg t) x ((d+1)*n^2)
    have a := pow_le_pow_left₀ (Nat.cast_nonneg N) y (n^2)
    rw [←pow_mul] at a
    rw [←pow_mul (2:ℝ) t _,Nat.mul_comm t _,pow_mul (2:ℝ) _ t] at f
    exact a.trans (f.trans (pow_le_pow_left₀ (by positivity) w t))
  rw [pow_mul r s (t+1),pow_succ' (r^s) t]
  calc
    _ ≤ (((q:ℝ)+n*2^n)/ε) * (N:ℝ)^(n^2) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ e.le
      rw [add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left qn (Nat.cast_nonneg q)) _
    _ ≤ _ := mul_le_mul c z (by positivity) (by positivity)

theorem low_bound (ht : 0 < t) (dn : n ≤ d) (hu : l ≤ s*(t+1)) :
    (l+1)^n*n ≤ (2*s+1)^n*n*t^d := by
  have a : l+1 ≤ (2*s+1)*t := by
    have := Nat.mul_le_mul_left s (show 1 ≤ t from ht)
    nlinarith
  have a' := Nat.pow_le_pow_left a n
  rw [mul_pow] at a'
  have u := Nat.pow_le_pow_right ht dn
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (a'.trans (Nat.mul_le_mul_left _ u))

theorem exists_scale (hr : 1 < r) (n q d : ℕ) :
    ∃ s : ℕ, 0 < s ∧ ((q:ℝ)+n*2^n)/ε ≤ r^s ∧ (2:ℝ)^((d+1)*n^2) ≤ r^s := by
  obtain ⟨s,_,v⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ max (((q:ℝ)+n*2^n)/ε) (2^((d+1)*n^2)) from
      le_max_of_le_right (one_le_pow₀ (by norm_num))) hr
  obtain ⟨a,b⟩ := max_lt_iff.mp v
  exact ⟨s+1,Nat.succ_pos _,a.le,b.le⟩

end Guard.Size
end
