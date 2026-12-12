import GFinal
open Finset
open scoped Classical
noncomputable section
namespace Guard.Account

/-- Chronological positions are in bijection with the item set. -/
structure OrderOn (S : Finset ℕ) (f : ℕ → ℕ) : Prop where
  inside : ∀ t < S.card, f t ∈ S
  unique : ∀ t < S.card, ∀ s < S.card, f t = f s → t = s
  covers : ∀ a ∈ S, ∃ t < S.card, f t = a

theorem serial_order (S : Finset ℕ) (cost : ℕ → ℕ → ℝ) :
    ∃ f, OrderOn S f ∧
      ∀ t s : ℕ, t ≤ s → s < S.card → cost t (f t) ≤ cost t (f s) := by
  induction S using Finset.strongInductionOn generalizing cost with
  | _ S ih =>
    rcases eq_or_ne S ∅ with e|e
    · subst S
      exact ⟨fun _ => 0,⟨by simp,by simp,by simp⟩, by simp⟩
    have ns := nonempty_iff_ne_empty.mpr e
    obtain ⟨u,hu,minimal⟩ := S.exists_min_image (cost 0) ns
    obtain ⟨f,hf,best⟩ := ih _ (erase_ssubset hu) (fun t => cost (t+1))
    let g : ℕ → ℕ := fun t => match t with
      | 0 => u
      | k+1 => f k
    have ge : g 0 = u := rfl
    have gs : ∀ t, g (t+1) = f t := fun _ => rfl
    have size : (S.erase u).card+1 = S.card := by
      rw [card_erase_of_mem hu]
      have := card_pos.mpr ns
      omega
    have ok : ∀ t < S.card, g t ∈ S := by
      rintro (_|t) ht
      · exact hu
      · exact (mem_erase.mp (hf.inside t (by omega))).2
    refine ⟨g,⟨ok,?_,?_⟩,?_⟩
    · rintro (_|t) ht (_|s) hs eq
      · rfl
      · exact False.elim ((mem_erase.mp (hf.inside s (by omega))).1 eq.symm)
      · exact False.elim ((mem_erase.mp (hf.inside t (by omega))).1 eq)
      · exact congrArg Nat.succ (hf.unique t (by omega) s (by omega) eq)
    · intro a ha
      by_cases same : a = u
      · exact ⟨0,card_pos.mpr ns,ge.trans same.symm⟩
      obtain ⟨t,ht,eq⟩ := hf.covers a (mem_erase.mpr ⟨same,ha⟩)
      exact ⟨t+1,by omega,(gs t).trans eq⟩
    · rintro (_|t) s le hs
      · exact minimal _ (ok s hs)
      · cases s with
        | zero => omega
        | succ s =>
          exact best t s (by omega) (by omega)

variable {S A : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}

/-- Transport a known reserve through the chronological permutation.
Only its existence, not its future order, is used by the algorithm. -/
theorem OrderOn.reserve_positions (ord : OrderOn S f) (sub : A ⊆ S) :
    ∃ T ⊆ range S.card, T.card = A.card ∧ ∀ t ∈ T, f t ∈ A := by
  let T := (range S.card).filter (fun t => f t ∈ A)
  have pre : ∀ t ∈ T, f t ∈ A := fun _ ht => (mem_filter.mp ht).2
  have inside : T ⊆ range S.card := filter_subset _ _
  have inj : Set.InjOn f (↑T : Set ℕ) := by
    intro t ht s hs eq
    exact ord.unique t (mem_range.mp (inside ht)) s (mem_range.mp (inside hs)) eq
  have image : T.image f = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      exact pre t ht
    · intro ha
      obtain ⟨t,ht,eq⟩ := ord.covers a (sub ha)
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,by rwa [eq]⟩,eq⟩
  exact ⟨T,inside,by rw [← card_image_of_injOn inj, image],pre⟩

/-- One order works simultaneously for every row, even if different
agents disagree on all their rankings. -/
theorem favorite_order (S : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → ℝ) :
    ∃ f, OrderOn S f ∧ ∀ i < n, Best (fun t => v i (f t)) n S.card i := by
  obtain ⟨f,ord,best⟩ := serial_order S (fun t x => -v (t%n) x)
  refine ⟨f,ord,?_⟩
  intro i hi t s le hs
  have h := best (t*n+i) s le hs
  have eq : (t*n+i)%n=i := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  simpa only [eq,neg_le_neg_iff] using h

theorem cheapest_order (S : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → ℝ) :
    ∃ f, OrderOn S f ∧ ∀ i < n, Cheapest (fun t => v i (f t)) n S.card i := by
  obtain ⟨f,ord,best⟩ := serial_order S (fun t x => v (t%n) x)
  refine ⟨f,ord,?_⟩
  intro i hi t s le hs
  have h := best (t*n+i) s le hs
  have eq : (t*n+i)%n=i := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  simpa only [eq] using h

/-- For a guard packet, the allocation indexed by recipient is a
bijection and i receives no more than any later chooser z<i costs i. -/
theorem reverse_order (S : Finset ℕ) (n : ℕ) (size : S.card = n) (v : ℕ → ℕ → ℝ) :
    ∃ f, OrderOn S f ∧ ∀ i < n, ∀ z < i, v i (f i) ≤ v i (f z) := by
  obtain ⟨f,ord,best⟩ := serial_order S (fun t x => v (n-1-t) x)
  refine ⟨fun i => f (n-1-i),⟨?_,?_,?_⟩,?_⟩
  · intro t ht
    exact ord.inside _ (by omega)
  · intro t ht s hs eq
    have := ord.unique (n-1-t) (by omega) (n-1-s) (by omega) eq
    omega
  · intro a ha
    obtain ⟨t,ht,eq⟩ := ord.covers a ha
    exact ⟨n-1-t,by omega,by rwa [show n-1-(n-1-t)=t by omega]⟩
  · intro i hi z hz
    have b := best (n-1-i) (n-1-z) (by omega) (by omega)
    rw [show n-1-(n-1-i)=i by omega] at b
    exact b

end Guard.Account
end
