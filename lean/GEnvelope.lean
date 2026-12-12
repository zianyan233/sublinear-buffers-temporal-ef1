import GTrichotomy
import GWidth

open Finset
open scoped Classical
noncomputable section
namespace Guard.Size

def required (n q l P T u : ℕ) :=
  n*P+q+n*needHigh n l P T u+(u+1)^n*n

def coefficient (n q l m s : ℕ) :=
  n*m+2*q+n*(n*(l*cost l m (n-1)+1+2*s+1)*n+n)+(2*s+1)^n*n

/-- Absorb all constants, including the low-cell term, into a single
power t^d. The extra q permits rounding upward to a multiple of q. -/
theorem polynomial {t n m P u s : ℕ} (hn : 0 < n) (ht : 0 < t)
    (q l : ℕ) (hp : P ≤ m*t) (hu : u ≤ s*(t+1)) :
    required n q l P (t^(3^(n-1))) u + q ≤
      coefficient n q l m s * t^(3^(n-1)) := by
  let W := t^(3^(n-1))
  have tw : t ≤ W := Nat.le_self_pow (by positivity) t
  have one : 1 ≤ W := ht.trans_le tw
  have g := (cost_mono hp l (n-1))
  rw [ladder_scale] at g
  have a : n*P ≤ n*m*W := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hp.trans (Nat.mul_le_mul_left _ tw))
  have b : t+1 ≤ 2*W := by omega
  have h : u ≤ 2*s*W := by
    have := hu.trans (Nat.mul_le_mul_left _ b)
    rw [←mul_assoc,Nat.mul_comm s 2] at this
    exact this
  have c : l*cost l P (n-1) + W + u + 1 ≤ (l*cost l m (n-1)+1+2*s+1)*W := by
    have v : l*cost l P (n-1) ≤ l*cost l m (n-1)*W := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ g
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have d : needHigh n l P W u ≤ (n*(l*cost l m (n-1)+1+2*s+1)*n+n)*W := by
    unfold needHigh
    apply (Nat.add_le_add (Nat.mul_le_mul_right n (Nat.mul_le_mul_left n c))
      (show n ≤ n*W by simpa using Nat.mul_le_mul_left n one)).trans
    exact le_of_eq (by ring)
  have q' : q ≤ q*W := by simpa using Nat.mul_le_mul_left q one
  have f := low_bound ht (dimension hn) hu
  unfold required coefficient
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a q')
    (Nat.mul_le_mul_left n d)) f) q').trans
  exact le_of_eq (by unfold W; ring)

/-- A concrete bound for the smallest multiple q at or above a threshold. -/
theorem round_up (q a : ℕ) (hq : 0 < q) :
    ∃ b : ℕ, q ∣ b ∧ a ≤ b ∧ b < a+q := by
  have h := Nat.mod_lt a hq
  have e := Nat.mod_add_div a q
  by_cases v : a%q = 0
  · exact ⟨a,Nat.dvd_of_mod_eq_zero v, le_rfl,by omega⟩
  exact ⟨q*(a/q+1),dvd_mul_right _ _,by rw [Nat.mul_succ]; omega,
    by rw [Nat.mul_succ]; omega⟩

end Guard.Size
end
