import GBase
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

/-- A bounded collection of charges, each scaled below one receipt. -/
theorem scaled_sum {ι : Type*} {S : Finset ι} {w : ι → ℝ} {K b : ℝ}
    {q : ℕ} (size : S.card ≤ q) (nb : 0 ≤ b)
    (bd : ∀ x ∈ S, K * w x ≤ b) :
    K * ∑ x ∈ S, w x ≤ (q : ℝ) * b := by
  rw [Finset.mul_sum]
  refine (sum_le_sum bd).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) nb

variable {P R : Finset ℕ} {v : ℕ → ℕ → ℝ} {K M : ℝ} {i j : ℕ}

/-- The numbers are post-assignment magnitudes. P consists only of the
active packets in the observer's row; R indexes the recipients. -/
structure Packets (P R : Finset ℕ) (v : ℕ → ℕ → ℝ) (K M : ℝ) : Prop where
  agents : R.Nonempty
  scale : 1 ≤ K
  nonneg : ∀ p ∈ P, ∀ a ∈ R, 0 ≤ v p a
  cross : ∀ p ∈ P, ∀ s ∈ P, p ≠ s →
    (∀ a ∈ R, ∀ b ∈ R, K * v p a < v s b) ∨
    (∀ a ∈ R, ∀ b ∈ R, K * v s a < v p b)
  within : ∀ p ∈ P, ∀ a ∈ R, ∀ b ∈ R, a ≠ b →
    K * v p a < v p b ∨ K * v p b < v p a
  guard : ∃ g ∈ P, ∀ a ∈ R, K * M ≤ v g a

structure Peak (P R : Finset ℕ) (v : ℕ → ℕ → ℝ) (K M : ℝ) (p a : ℕ) : Prop where
  packet : p ∈ P
  agent : a ∈ R
  reserve : ∀ b ∈ R, K * M ≤ v p b
  lower : ∀ s ∈ P, s ≠ p → ∀ c ∈ R, ∀ b ∈ R, K * v s c ≤ v p b
  top : ∀ s ∈ P, ∀ c ∈ R, (s,c) ≠ (p,a) → K * v s c ≤ v p a

theorem Packets.peak (h : Packets P R v K M) : ∃ p a, Peak P R v K M p a := by
  obtain ⟨g,hg,base⟩ := h.guard
  obtain ⟨b,hb⟩ := h.agents
  obtain ⟨⟨p,a⟩,hpa,hm⟩ := (P ×ˢ R).exists_max_image (fun t => v t.1 t.2)
    ⟨(g,b), mem_product.mpr ⟨hg,hb⟩⟩
  obtain ⟨hp,ha⟩ := mem_product.mp hpa
  change p ∈ P at hp
  change a ∈ R at ha
  have mx : ∀ s ∈ P, ∀ c ∈ R, K * v p a ≥ v s c := by
    intro s hs c hc
    exact (hm (s,c) (mem_product.mpr ⟨hs,hc⟩)).trans
      (le_mul_of_one_le_left (h.nonneg p hp a ha) h.scale)
  have low : ∀ s ∈ P, s ≠ p → ∀ c ∈ R, ∀ z ∈ R, K * v s c ≤ v p z := by
    intro s hs sp c hc z hz
    rcases h.cross s hs p hp sp with good|bad
    · exact (good c hc z hz).le
    · exact False.elim (not_lt_of_ge (mx s hs c hc) (bad a ha c hc))
  refine ⟨p,a,hp,ha,?_,low,?_⟩
  · intro z hz
    by_cases e : g = p
    · subst g; exact base z hz
    · exact (base z hz).trans ((le_mul_of_one_le_left
        (h.nonneg g hg z hz) h.scale).trans (low g hg e z hz z hz))
  · intro s hs c hc d
    by_cases e : s = p
    · subst s
      have diff : c ≠ a := fun eq => d (by rw [eq])
      rcases h.within p hp c hc a ha diff with good|bad
      · exact good.le
      · exact False.elim (not_lt_of_ge (mx p hp c hc) bad)
    · exact low s hs e c hc a ha

/-- The new witness is in a newly assigned packet and pays for the whole
previous active history, including all other recipients. -/
theorem Packets.reset (h : Packets P R v K M) {q : ℕ} {old : ℝ}
    (size : P.card * R.card ≤ q) (slack : (q : ℝ) + 2 ≤ K)
    (history : old ≤ 2 * M) :
    ∃ p a, Peak P R v K M p a ∧ M ≤ v p a ∧
      old + ∑ t ∈ P ×ˢ R, v t.1 t.2 ≤ 2 * v p a := by
  obtain ⟨p,a,t⟩ := h.peak
  have pos : 0 < K := lt_of_lt_of_le zero_lt_one h.scale
  have nb := h.nonneg p t.packet a t.agent
  have base := t.reserve a t.agent
  have ma : M ≤ v p a :=
    le_of_mul_le_mul_left (base.trans (le_mul_of_one_le_left nb h.scale)) pos
  refine ⟨p,a,t,ma,?_⟩
  have sub : ((P ×ˢ R).erase (p,a)).card ≤ q := by
    refine card_erase_le.trans ?_
    rw [card_product]; exact size
  have bound := scaled_sum (w:=fun u : ℕ × ℕ => v u.1 u.2) (K:=K) sub nb
    (fun u hu => t.top u.1 (mem_product.mp (mem_erase.mp hu).2).1
      u.2 (mem_product.mp (mem_erase.mp hu).2).2 (mem_erase.mp hu).1)
  have key : (p,a) ∈ P ×ˢ R := mem_product.mpr ⟨t.packet,t.agent⟩
  rw [← sum_erase_add _ (fun u : ℕ × ℕ => v u.1 u.2) key]
  apply le_of_mul_le_mul_left _ pos
  dsimp only
  linarith only [bound,base,mul_le_mul_of_nonneg_left history pos.le,
    mul_le_mul_of_nonneg_right slack nb]

theorem Packets.credit (h : Packets P R v K M) (hj : j ∈ R) :
    0 ≤ ∑ p ∈ P, v p j := sum_nonneg (fun p hp => h.nonneg p hp j hj)

theorem Packets.reserve_le (h : Packets P R v K M) (hj : j ∈ R) :
    K * M ≤ ∑ p ∈ P, v p j := by
  obtain ⟨g,hg,b⟩ := h.guard
  exact (b j hj).trans (single_le_sum (fun p hp => h.nonneg p hp j hj) hg)

variable {old extra ε : ℝ} {q : ℕ}

/-- The same budget covers the discarded peak and the reverse-priority
case (where the one permitted deletion must be saved for the drain). -/
theorem Packets.pay (h : Packets P R v K M) (hj : j ∈ R)
    (slack : 2 * (q : ℝ) + 2 ≤ ε * K) (history : old ≤ 2 * M)
    (last : K * extra ≤ q * ∑ p ∈ P, v p j)
    {charge : ℝ} (fee : K * charge ≤ q * ∑ p ∈ P, v p j) :
    old + extra + charge ≤ ε * ∑ p ∈ P, v p j := by
  have pos : 0 < K := lt_of_lt_of_le zero_lt_one h.scale
  apply le_of_mul_le_mul_left _ pos
  linarith only [h.reserve_le hj, fee, last, mul_le_mul_of_nonneg_left history pos.le,
    mul_le_mul_of_nonneg_right slack (h.credit hj)]

theorem Packets.exempt (h : Packets P R v K M) (hi : i ∈ R) (hj : j ∈ R)
    (size : P.card ≤ q) (slack : 2 * (q : ℝ) + 2 ≤ ε * K)
    (history : old ≤ 2 * M) (last : K * extra ≤ q * ∑ p ∈ P, v p j) :
    ∃ p ∈ P, old + extra + ∑ s ∈ P.erase p, v s i ≤ ε * ∑ s ∈ P, v s j := by
  obtain ⟨p,a,t⟩ := h.peak
  refine ⟨p,t.packet,h.pay hj slack history last ?_⟩
  apply scaled_sum (card_erase_le.trans size) (h.credit hj)
  intro s hs
  exact (t.lower s (mem_erase.mp hs).2 (mem_erase.mp hs).1 i hi j hj).trans
    (single_le_sum (fun x hx => h.nonneg x hx j hj) t.packet)

theorem Packets.priority (h : Packets P R v K M) (hi : i ∈ R) (hj : j ∈ R)
    (ne : i ≠ j) (before : ∀ p ∈ P, v p i ≤ v p j)
    (size : P.card ≤ q) (slack : 2 * (q : ℝ) + 2 ≤ ε * K)
    (history : old ≤ 2 * M) (last : K * extra ≤ q * ∑ p ∈ P, v p j) :
    old + extra + ∑ p ∈ P, v p i ≤ ε * ∑ p ∈ P, v p j := by
  apply h.pay hj slack history last
  apply scaled_sum size (h.credit hj)
  intro s hs
  rcases h.within s hs i hi j hj ne with good|bad
  · exact good.le.trans (single_le_sum (fun x hx => h.nonneg x hx j hj) hs)
  · exact False.elim (not_lt_of_ge ((before s hs).trans
      (le_mul_of_one_le_left (h.nonneg s hs j hj) h.scale)) bad)

/-- Only the designated recipient incurs a positive set-aside burden.
It suffices to charge to any one guard receipt of the opponent. -/
theorem Packets.set_aside (h : Packets P R v K M) (hj : j ∈ R)
    {E : Finset ℕ} {w : ℕ → ℝ} (size : E.card ≤ q)
    {g : ℕ} (hg : g ∈ P) (small : ∀ e ∈ E, K * w e ≤ v g j) :
    K * ∑ e ∈ E, w e ≤ (q : ℝ) * ∑ p ∈ P, v p j := by
  apply scaled_sum size (h.credit hj)
  intro e he
  exact (small e he).trans (single_le_sum (fun x hx => h.nonneg x hx j hj) hg)

end Guard.Account
end
