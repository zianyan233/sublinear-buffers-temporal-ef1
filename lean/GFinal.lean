import GChore
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

variable {P R : Finset ℕ} {K M β r ε U a b x y old : ℝ}
    {n i j q m L : ℕ} {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ}

/-- Directed β-EF1 ledger at any ordinary checkpoint, with the exemption
carried by the active state. A row with no active state uses y=b=0. -/
theorem checkpoint
    (hb : 0 ≤ β) (hr : 1 ≤ r) (he : 0 ≤ ε) (slack : β * (r+2*ε) ≤ 1)
    (ha : 0 ≤ a) (nc : 0 ≤ b) (ref : U ≤ a+b)
    (pass : x ≤ r*a+ε*U) (active : y ≤ ε*b) :
    β * (x+y) ≤ a+b := by
  have h := fair hb hr he slack ha nc (le_refl 0) (by simpa using ref) pass
    (y:=y) (by simpa using active) (le_refl 0)
  simpa using h

/-- Here i,j index burden and credit recipients respectively. This is
the observer-opponent order on chores and its reverse on goods. -/
theorem paid_checkpoint
    (h : Packets P R v K M) (hi : i ∈ R) (hj : j ∈ R)
    (size : P.card ≤ q) (scale : 2 * (q : ℝ) + 2 ≤ ε * K)
    (history : old ≤ 2 * M)
    (hb : 0 ≤ β) (hr : 1 ≤ r) (he : 0 ≤ ε) (slack : β * (r+2*ε) ≤ 1)
    (ha : 0 ≤ a) (priorCredit : 0 ≤ b) (ref : U ≤ a + (b + ∑ p ∈ P, v p j))
    (pass : x ≤ r*a+ε*U) :
    ∃ p ∈ P, β * (x + (old + ∑ s ∈ P.erase p, v s i)) ≤
      a + (b + ∑ s ∈ P, v s j) := by
  obtain ⟨p,hp,bound⟩ := h.exempt hi hj size scale history (extra:=0)
    (by rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) (h.credit hj))
  rw [add_zero] at bound
  refine ⟨p,hp,checkpoint hb hr he slack ha (add_nonneg priorCredit (h.credit hj)) ref pass ?_⟩
  exact bound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left priorCredit) he)

/-- For goods, either there is no active history or a full packet
beyond the old maximum survives in the unissued pool. Checkpoints
include the end of a partial final cycle. -/
theorem terminal_goods
    (hi : i<n) (hj : j<n) (ne : i ≠ j)
    (len : L ≤ m) (hit : L = m ∨ n ≤ L)
    (nw : ∀ s<m, 0 ≤ w s) (pick : Best w n m i)
    (pos : 0 < K) (scale : 2 ≤ ε*K) (history : old ≤ 2*M)
    (bank : M = 0 ∨ ∃ S : Finset ℕ, n ≤ S.card ∧ ∀ s ∈ S, s < m ∧ K*M ≤ w s)
    (hb : 0 ≤ β) (hr : 1 ≤ r) (he : 0 ≤ ε) (slack : β * (r+2*ε) ≤ 1)
    (ha : 0 ≤ a) (nb : 0 ≤ b)
    (ref : U ≤ a+b + ∑ t ∈ turns n L i, value w n i t)
    (pass : x ≤ r*a+ε*U) :
    ∃ D ⊆ turns n L j, D.card ≤ 1 ∧
      β * (x + old + ∑ t ∈ turns n L j \ D, value w n j t) ≤
      a+b + ∑ t ∈ turns n L i, value w n i t := by
  obtain ⟨D,sd,cd,cy⟩ := best_prefix hi hj ne len nw pick
  have nc := full_nrec hi len nw
  refine ⟨D,sd,cd,fair hb hr he slack ha nb nc ref pass ?_ cy⟩
  have money : K * M ≤ ∑ t ∈ turns n L i, value w n i t := by
    rcases bank with z|⟨S,sz,g⟩
    · simpa [z] using nc
    have nm : n ≤ m := by
      have sub : S ⊆ range m := fun s hs => mem_range.mpr (g s hs).1
      simpa using sz.trans (card_le_card sub)
    exact banked_credit hi (by omega) len nw pick sz g
  apply le_of_mul_le_mul_left _ pos
  have eb := mul_nonneg he nb
  linarith only [money,mul_le_mul_of_nonneg_left history pos.le,
    mul_le_mul_of_nonneg_right scale nc,mul_nonneg pos.le eb]

/-- Translate deletion of at most one burden item into the literal
either-no-envy-or-delete-one convention, even when the burden is empty. -/
theorem literal_ef1 {ι : Type*} [DecidableEq ι] {T D : Finset ι}
    {f : ι → ℝ} (hb : 0 ≤ β) (nc : 0 ≤ b) (nf : ∀ x ∈ T, 0 ≤ f x)
    (sub : D ⊆ T) (card : D.card ≤ 1) (ok : β * (∑ x ∈ T \ D, f x) ≤ b) :
    (∑ x ∈ T, f x) ≤ b ∨ ∃ z ∈ T, β * (∑ x ∈ T.erase z, f x) ≤ b := by
  rcases eq_or_ne T ∅ with z|z
  · left; simpa [z] using nc
  have ex : ∃ a ∈ T, D ⊆ {a} := by
    by_cases e : D = ∅
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr z
      exact ⟨a,ha,by simp [e]⟩
    obtain ⟨a,eq⟩ := card_eq_one.mp (show D.card = 1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      omega)
    rw [eq] at sub ⊢
    exact ⟨a,singleton_subset_iff.mp sub,Subset.rfl⟩
  obtain ⟨a,ha,sg⟩ := ex
  right
  refine ⟨a,ha,le_trans (mul_le_mul_of_nonneg_left ?_ hb) ok⟩
  rw [erase_eq]
  exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff Subset.rfl sg)
    (fun x hx _ => nf x (mem_sdiff.mp hx).1)

/-- Cost convention ch(x) = -v(x) for chores. -/
theorem chore_sign : β*x ≤ y ↔ β*(-x) ≥ -y := by rw [mul_neg]; exact neg_le_neg_iff.symm

end Guard.Account
end
