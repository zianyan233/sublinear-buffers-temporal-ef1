import GReserve
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

/-- A global type records the exact ordered array, coded in each row's
palette, as well as the subset of tiny rows. -/
abbrev Kind (n N : ℕ) := (Fin n → Bool) × (Fin n × Fin n → Fin N)

theorem kind_count (n N : ℕ) :
    Fintype.card (Kind n N) = 2^n * N^(n^2) := by
  simp [Kind,pow_two]

variable {n N : ℕ} [NeZero n] {r τ : ℝ}

/-- At every occurrence the whole tuple is distributed bijectively. -/
theorem rotation_bijective (n : ℕ) [NeZero n] (k : ℕ) :
    Function.Bijective (fun i : Fin n => Fin.ofNat n k + i) :=
  (Equiv.addLeft (Fin.ofNat n k)).bijective

/-- Every complete block of n occurrences gives exactly the same row
credit to every recipient. The starting occurrence is n*l. -/
theorem rotation_block (i : Fin n) (w : Fin n → ℝ) (l : ℕ) :
    (∑ k ∈ range n, w (Fin.ofNat n (n*l+k)+i)) = ∑ j, w j := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => w (Fin.ofNat n (n*l+k)+i))]
  have eq : ∀ a : Fin n, Fin.ofNat n (n*l+a.val) = a := by
    intro a
    apply Fin.ext
    rw [Fin.val_ofNat, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  simp only [eq]
  exact Equiv.sum_comp (Equiv.addRight i) w

def received (w : Fin n → ℝ) (i : Fin n) (m : ℕ) :=
  ∑ k ∈ range m, w (Fin.ofNat n k + i)

theorem rotation_prefix (i j : Fin n) (w : Fin n → ℝ) (l : ℕ) :
    received w i (n*l) = received w j (n*l) := by
  unfold received
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,sum_range_add,sum_range_add,ih,
      rotation_block i w l,rotation_block j w l]

theorem rotation_error (i j : Fin n) (w : Fin n → ℝ) (m : ℕ)
    (hr : 1 ≤ r) (nt : 0 ≤ τ) (nw : ∀ a, 0 ≤ w a)
    (bound : (∀ a, w a ≤ τ) ∨ (∀ a b, w a ≤ r * w b)) :
    received w i m - r * received w j m ≤ n * τ := by
  rcases bound with tiny|flat
  · have eq := rotation_prefix i j w (m/n)
    have np : 0 < n := NeZero.pos _
    have split : n*(m/n)+m%n=m := by rw [Nat.add_comm,Nat.mod_add_div]
    unfold received at *
    rw [← split, sum_range_add, sum_range_add, eq]
    have cost : (∑ k ∈ range (m%n), w (Fin.ofNat n (n*(m/n)+k)+i)) ≤ n * τ := by
      apply (sum_le_card_nsmul _ _ τ (fun _ _ => tiny _)).trans
      rw [nsmul_eq_mul, card_range]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt m np).le) nt
    have p : 0 ≤ ∑ k ∈ range (n*(m/n)), w (Fin.ofNat n k+j) :=
      sum_nonneg (fun _ _ => nw _)
    have t : 0 ≤ ∑ k ∈ range (m%n), w (Fin.ofNat n (n*(m/n)+k)+j) :=
      sum_nonneg (fun _ _ => nw _)
    linarith only [cost,t,le_mul_of_one_le_left (add_nonneg p t) hr]
  · have eq : received w i m ≤ r * received w j m := by
      unfold received
      rw [mul_sum]
      exact sum_le_sum (fun _ _ => flat _ _)
    exact (sub_nonpos.mpr eq).trans (mul_nonneg (Nat.cast_nonneg n) nt)

theorem low_error (i j : Fin n) (w : Kind n N → Fin n → ℝ)
    (m : Kind n N → ℕ) (hr : 1 ≤ r) (nt : 0 ≤ τ)
    (nw : ∀ k a, 0 ≤ w k a)
    (bound : ∀ k, (∀ a, w k a ≤ τ) ∨ (∀ a b, w k a ≤ r * w k b)) :
    (∑ k, received (w k) i (m k)) - r * (∑ k, received (w k) j (m k)) ≤
      ((n * 2^n * N^(n^2) : ℕ) : ℝ) * τ := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ ((n:ℝ)*τ) (fun k _ =>
    rotation_error i j (w k) (m k) hr nt (nw k) (bound k))).trans ?_
  rw [nsmul_eq_mul,card_univ,kind_count]
  push_cast
  exact le_of_eq (by ring)

theorem high_error {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    (H : ℕ) (size : S.card ≤ H) (hr : 0 ≤ r) (nt : 0 ≤ τ)
    (ny : ∀ k ∈ S, 0 ≤ y k)
    (bound : ∀ k ∈ S, x k ≤ max (r*y k) τ) :
    (∑ k ∈ S, x k) - r * (∑ k ∈ S, y k) ≤ (H : ℝ) * τ := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ τ ?_).trans ?_
  · intro k hk
    have q := bound k hk
    rcases le_max_iff.mp q with rat|tiny
    · exact (sub_nonpos.mpr rat).trans nt
    · exact (sub_le_self _ (mul_nonneg hr (ny k hk))).trans tiny
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) nt

theorem flat_charge {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    (bound : ∀ k ∈ S, x k ≤ r * y k) :
    (∑ k ∈ S, x k) ≤ r * ∑ k ∈ S, y k := by
  rw [mul_sum]
  exact sum_le_sum bound

theorem threshold_mono {U V ε : ℝ} {C : ℕ} (h : U ≤ V) (he : 0 ≤ ε) :
    ε*U/C ≤ ε*V/C := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h he) (Nat.cast_nonneg _)

/-- High charges and tails of low rotations share a single error budget.
The flat paid packets contribute no error. -/
theorem passive {H L : ℕ} {a b c x y z U ε : ℝ}
    (pos : 0 < H + L)
    (high : x-r*a ≤ H * (ε*U / ((H+L:ℕ):ℝ)))
    (low : y-r*b ≤ L * (ε*U / ((H+L:ℕ):ℝ)))
    (flat : z ≤ r*c) :
    x+y+z ≤ r*(a+b+c) + ε*U := by
  have p : (0:ℝ) < ((H+L:ℕ):ℝ) := by exact_mod_cast pos
  have f : (H:ℝ)*(ε*U / ((H+L:ℕ):ℝ)) + L*(ε*U / ((H+L:ℕ):ℝ)) = ε*U := by
    rw [← add_mul, ← Nat.cast_add, mul_div_cancel₀ _ p.ne']
  linarith only [high,low,flat,f]

/-- Combine the stronger passive ledger with residual active burden and
a fresh cyclic allocation. beta*(r+2*epsilon) ≤ 1 allows an additional
epsilon times the fresh cyclic credit for the goods guard. -/
theorem fair {β ε U a b c x y z : ℝ} (hb : 0 ≤ β) (hr : 1 ≤ r)
    (he : 0 ≤ ε) (slack : β * (r+2*ε) ≤ 1)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hc : 0 ≤ c)
    (ref : U ≤ a+b+c)
    (pass : x ≤ r*a+ε*U) (active : y ≤ ε*(b+c)) (cyclic : z ≤ c) :
    β * (x+y+z) ≤ a+b+c := by
  have goal : x+y+z ≤ (r+2*ε)*(a+b+c) := by
    linarith only [pass,active,cyclic,mul_le_mul_of_nonneg_left ref he,
      mul_nonneg he ha,mul_nonneg (zero_le_one.trans hr) hb',le_mul_of_one_le_left hc hr]
  have left := mul_le_mul_of_nonneg_left goal hb
  have right := mul_le_mul_of_nonneg_right slack (add_nonneg (add_nonneg ha hb') hc)
  linarith only [left,right]

end Guard.Account
end
