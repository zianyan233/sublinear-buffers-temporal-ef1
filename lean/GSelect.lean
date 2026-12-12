import GSigns

open Finset
open scoped Classical
noncomputable section
namespace Guard

variable {n l p T u : ℕ} {r K : ℝ} {S : Finset ℕ}
  {v : Fin n → ℕ → ℝ} {U τ : Fin n → ℝ}

def Ladder (r K : ℝ) (v : Fin n → ℕ → ℝ) (U : Fin n → ℝ)
    (S : Finset ℕ) (p T : ℕ) : Prop :=
  ∃ i : Fin n, ∃ f : ℕ → ℕ, ∃ A : Finset ℕ, A.card=p ∧
    Set.InjOn f (↑A : Set ℕ) ∧ (∀ a ∈ A, f a ∈ S) ∧
    (∀ j : Fin n, Nice r K (v j ∘ f) A) ∧
    (∀ a ∈ A, 0 < v i (f a)) ∧ Path (Down K (v i ∘ f)) A ∧
    ∀ a ∈ A, ∀ W : ℝ, v i (f a) ≤ W →
      ∀ palette : Finset ℝ, (∀ y ∈ S, v i y ∈ palette) → Charge palette T (U i) W

theorem make_ladder (hr : 1 < r) (hk : 1 < K) (hl : 0 < l)
    (k : K ≤ r^l) (hu : 0 < u) (hp : 0 < p)
    (nt : ∀ j, 0 ≤ τ j) (bound : ∀ j, U j ≤ r^u * τ j)
    (nn : ∀ j, ∀ x ∈ S, 0 ≤ v j x)
    (i : Fin n) (g : ℕ → ℕ)
    (inside : ∀ x < l*cost l p (n-1)+T+u, g x ∈ S)
    (seg : Segment r (τ i) (l*cost l p (n-1)+T+u) (v i ∘ g)) :
    Ladder r K v U S p T := by
  let f := fun x => g (l*x)
  let P := cost l p (n-1)
  let rows := (univ.erase i).toList.map fun j => v j ∘ f
  have z : rows.length = n-1 := by
    simp [rows,card_erase_of_mem]
  have early : ∀ a ∈ range P, l*a < l*cost l p (n-1) := by
    intro a ha
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hl
  have fin : ∀ a ∈ range P, f a ∈ S := by
    intro a ha
    exact inside _ (by have := early _ ha; omega)
  have down : Path (Down K (v i ∘ f)) (range P) :=
    seg.stride hr (nt i) hl k (show l*P ≤ l*cost l p (n-1)+T+u by unfold P; omega)
      (zero_le_one.trans hk.le)
  have positive : ∀ a ∈ range P, 0 < v i (f a) := by
    intro a ha
    exact (nt i).trans_lt (seg.above _ (by have := early a ha; omega))
  have nonneg : ∀ w ∈ rows, ∀ a ∈ range P, 0 ≤ w a := by
    intro w hw a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    exact nn _ _ (fin a ha)
  obtain ⟨B,b,e,d⟩ := thin_all rows hr hk k hp nonneg
    (by rw [z,card_range])
  obtain ⟨A,y,a⟩ := exists_subset_card_eq e
  have sub : A ⊆ range P := y.trans b
  have inj : Set.InjOn f (↑A : Set ℕ) := by
    have strict : ∀ x ∈ A, ∀ y ∈ A, x < y → f x ≠ f y := by
      intro x hx y hy h e
      have c : K*v i (f y) < v i (f x) := down x (sub hx) y (sub hy) h
      rw [e] at c
      exact not_lt_of_ge (le_mul_of_one_le_left (positive _ (sub hy)).le hk.le) c
    intro x hx y hy h
    rcases lt_trichotomy x y with w|w|w
    · exact False.elim (strict _ hx _ hy w h)
    · exact w
    · exact False.elim (strict _ hy _ hx w h.symm)
  refine ⟨i,f,A,a,inj,fun x hx => fin _ (sub hx),?_,
    fun x hx => positive _ (sub hx),fun x hx y hy => down x (sub hx) y (sub hy),?_⟩
  · intro j
    by_cases hi : j = i
    · subst j
      exact .inr ⟨fun x hx => positive _ (sub hx),
        .inr fun x hx y hy => down x (sub hx) y (sub hy)⟩
    · exact (d _ (List.mem_map.mpr ⟨j,by simp [hi],rfl⟩)).thin y
  · intro x hx W rec palette pal
    exact seg.pay palette (fun j h => pal _ (inside j h)) hr (nt i) hu (bound i)
      (early _ (sub hx)) le_rfl rec

def needHigh (n l p T u : ℕ) := n*(l*cost l p (n-1)+T+u+1)*n+n

theorem high_search (hn : 0 < n) (hr : 1 < r) (hk : 1 < K)
    (hl : 0 < l) (k : K ≤ r^l) (hu : 0 < u) (hp : 0 < p)
    (nt : ∀ j, 0 ≤ τ j) (bound : ∀ j, U j ≤ r^u * τ j)
    (nn : ∀ j, ∀ x ∈ S, 0 ≤ v j x)
    (sz : needHigh n l p T u ≤ S.card) (chores : Bool) :
    (∃ A ⊆ S, Search.Match (if chores then Search.Bottoms r v τ A else Search.Tops r v τ A))
      ∨ Ladder r K v U S p T := by
  cases chores with
  | false =>
    rcases goods_segment hn (r:=r) v τ sz with a|⟨i,g,b,c⟩
    · exact .inl a
    · exact .inr (make_ladder hr hk hl k hu hp nt bound nn i g b c)
  | true =>
    rcases chore_segment hn (zero_le_one.trans hr.le) v τ sz with a|⟨i,g,b,c⟩
    · exact .inl a
    · exact .inr (make_ladder hr hk hl k hu hp nt bound nn i g b c)

end Guard
end
