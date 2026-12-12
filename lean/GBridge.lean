import GOrders
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

variable {n : ℕ} {K M : ℝ} {P : Finset ℕ} {lo hi v : ℕ → ℝ}
    {A : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}

/-- In a fixed observer row, the simultaneous interval choice and each
active packet's internal separation give the post-assignment Packets
predicate, for *any* distribution by bijections. -/
theorem assigned_packets
    (np : P.Nonempty) (hn : 0<n) (ks : 1 ≤ K)
    (sz : ∀ p ∈ P, (A p).card = n)
    (ord : ∀ p ∈ P, OrderOn (A p) (f p))
    (bounds : ∀ p ∈ P, ∀ x ∈ A p, 0 ≤ v x ∧ lo p ≤ v x ∧ v x ≤ hi p)
    (sep : ∀ p ∈ P, ∀ s ∈ P, p ≠ s → K*hi p < lo s ∨ K*hi s < lo p)
    (diff : ∀ p ∈ P, ∀ x ∈ A p, ∀ y ∈ A p, x ≠ y →
      K*v x < v y ∨ K*v y < v x)
    (base : M = 0 ∨ ∃ g ∈ P, K*M ≤ lo g) :
    Packets P (range n) (fun p i => v (f p i)) K M := by
  have inside : ∀ p ∈ P, ∀ i ∈ range n, f p i ∈ A p := by
    intro p hp i hi'
    exact (ord p hp).inside i (by rw [sz p hp]; exact mem_range.mp hi')
  have money : ∀ p ∈ P, ∀ s ∈ P, K*hi p < lo s →
      ∀ i ∈ range n, ∀ j ∈ range n, K*v (f p i) < v (f s j) := by
    intro p hp s hs h i hi' j hj
    exact (mul_le_mul_of_nonneg_left (bounds p hp _ (inside p hp i hi')).2.2
      (zero_le_one.trans ks)).trans_lt (h.trans_le (bounds s hs _ (inside s hs j hj)).2.1)
  refine ⟨⟨0,mem_range.mpr hn⟩,ks,fun p hp i hi' => (bounds p hp _ (inside p hp i hi')).1,
    ?_,?_,?_⟩
  · intro p hp s hs ne
    exact (sep p hp s hs ne).imp (money p hp s hs) (money s hs p hp)
  · intro p hp i hi' j hj ne
    apply diff p hp _ (inside p hp i hi') _ (inside p hp j hj)
    exact fun eq => ne ((ord p hp).unique i (by rw [sz p hp]; exact mem_range.mp hi')
      j (by rw [sz p hp]; exact mem_range.mp hj) eq)
  · rcases base with z|⟨g,hg,guard⟩
    · obtain ⟨g,hg⟩ := np
      refine ⟨g,hg,fun i hi' => ?_⟩
      rw [z,mul_zero]
      exact (bounds g hg _ (inside g hg i hi')).1
    · exact ⟨g,hg,fun i hi' => guard.trans (bounds g hg _ (inside g hg i hi')).2.1⟩

/-- Apply the reversed serial order to every selected packet,
simultaneously in all observer rows. -/
theorem reverse_packets
    (P : Finset ℕ) (A : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (sz : ∀ p ∈ P, (A p).card = n) :
    ∃ f : ℕ → ℕ → ℕ, (∀ p ∈ P, OrderOn (A p) (f p)) ∧
      ∀ i<n, ∀ p ∈ P, ∀ z<i, c i (f p i) ≤ c i (f p z) := by
  have pointwise : ∀ p, ∃ g, OrderOn (A p) g ∧
      (p ∈ P → ∀ i<n, ∀ z<i, c i (g i) ≤ c i (g z)) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨g,o,h⟩ := reverse_order _ _ (sz p hp) c
      exact ⟨g,o,fun _ => h⟩
    · obtain ⟨g,o,_⟩ := cheapest_order (A p) n c
      exact ⟨g,o,fun h => False.elim (hp h)⟩
  choose f ord low using pointwise
  exact ⟨f,fun p _ => ord p,fun i hi' p hp => low p hp i hi'⟩

/-- The first-turn hypothesis of the goods terminal theorem follows
from a packet remaining in the residual pool, in any final order. -/
theorem order_bank {S B : Finset ℕ} {g : ℕ → ℕ}
    (order : OrderOn S g) (reserved : B ⊆ S) (sz : n ≤ B.card)
    (above : ∀ x ∈ B, K*M ≤ v x) :
    ∃ T : Finset ℕ, n ≤ T.card ∧ ∀ t ∈ T, t < S.card ∧ K*M ≤ v (g t) := by
  obtain ⟨T,sub,size,h⟩ := order.reserve_positions reserved
  exact ⟨T,by rwa [size],fun t ht => ⟨mem_range.mp (sub ht),above _ (h t ht)⟩⟩

/-- An extra can be charged directly to an arbitrary opponent in
the designated guard packet, independently of the cyclic drain. -/
theorem residue_charge {S : Finset ℕ} {q j g : ℕ}
    (h : Packets P (range n) (fun p i => v (f p i)) K M)
    (hj : j<n) (small : S.card ≤ q) (hg : g ∈ P)
    (ord : OrderOn (A g) (f g)) (size : (A g).card = n)
    (below : ∀ x ∈ S, ∀ y ∈ A g, K * v x ≤ v y) :
    K * ∑ x ∈ S, v x ≤ q * ∑ p ∈ P, v (f p j) := by
  exact h.set_aside (mem_range.mpr hj) small hg
    (fun x hx => below x hx _ (ord.inside j (by rwa [size])))

/-- Because K>1, any newly dominant packet dominates all prior positive
active magnitudes strictly, so retaining its ladder really refreshes
the witness. A zero initial maximum requires a positive selected item. -/
theorem refresh {R : Finset ℕ} {val : ℕ → ℕ → ℝ} {p z : ℕ}
    (h : Peak P R val K M p z) (hk : 1<K) (nm : 0 ≤ M)
    (pos : 0 < val p z) : M < val p z := by
  rcases nm.eq_or_lt with e|m
  · exact e ▸ pos
  · exact (lt_mul_of_one_lt_left m hk).trans_le (h.reserve z h.agent)

end Guard.Account
end
