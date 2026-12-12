import GBase

open Finset
open scoped Classical
noncomputable section
namespace Guard

variable {S A : Finset ℕ} {f : ℕ → ℝ} {r K a : ℝ} {p l : ℕ}

def Flat (r : ℝ) (f : ℕ → ℝ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, f x ≤ r*f y

def Up (K : ℝ) (f : ℕ → ℝ) (x y : ℕ) : Prop := K*f x < f y

def Down (K : ℝ) (f : ℕ → ℝ) (x y : ℕ) : Prop := K*f y < f x

def Nice (r K : ℝ) (f : ℕ → ℝ) (A : Finset ℕ) : Prop :=
  Flat r f A ∨ ((∀ x ∈ A, 0 < f x) ∧ (Path (Up K f) A ∨ Path (Down K f) A))

theorem Nice.thin (h : Nice r K f S) (sub : A ⊆ S) : Nice r K f A := by
  rcases h with h|⟨n,h|h⟩
  · exact .inl fun x hx y hy => h x (sub hx) y (sub hy)
  · exact .inr ⟨fun x hx => n x (sub hx),.inl fun x hx y hy => h x (sub hx) y (sub hy)⟩
  · exact .inr ⟨fun x hx => n x (sub hx),.inr fun x hx y hy => h x (sub hx) y (sub hy)⟩

theorem bands (hr : 1 < r) (hl : 0 < l) (sz : l*p ≤ S.card)
    (mn : ∀ x ∈ S, a ≤ f x) (mx : ∀ x ∈ S, f x ≤ r^l*a) :
    ∃ A ⊆ S, p ≤ A.card ∧ Flat r f A := by
  induction l generalizing S a with
  | zero => omega
  | succ l ih =>
    let B := S.filter (fun i => f i ≤ r*a)
    by_cases b : p ≤ B.card
    · refine ⟨B,filter_subset _ _,b,?_⟩
      intro x hx y hy
      exact (mem_filter.mp hx).2.trans
        (mul_le_mul_of_nonneg_left (mn y (mem_filter.mp hy).1) (by positivity))
    let C := S.filter (fun i => ¬ f i ≤ r*a)
    have h : B.card+C.card=S.card := card_filter_add_card_filter_not _
    have hC : C ⊆ S := filter_subset _ _
    rw [Nat.succ_mul] at sz
    have hl : 0 < l := by
      by_contra! z
      have u : l = 0 := by omega
      subst l
      have gg : S ⊆ B := fun x hx => mem_filter.mpr ⟨hx,by simpa using mx x hx⟩
      have := card_le_card gg
      omega
    obtain ⟨A,v,d,hf⟩ := ih (S:=C) (a:=r*a) hl (by omega)
      (fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le)
      (fun x hx => by rw [←mul_assoc,←pow_succ]; exact mx x (hC hx))
    exact ⟨A,v.trans hC,d,hf⟩

theorem separated_or_flat (hr : 1 < r) (hk : 1 < K) (hl : K ≤ r^l) (hp : 0 < p)
    (nn : ∀ x ∈ S, 0 ≤ f x) (sz : (l+1)*p^3 ≤ S.card) :
    ∃ A ⊆ S, p ≤ A.card ∧ Nice r K f A := by
  let Z := S.filter (fun x => f x = 0)
  by_cases b : p ≤ Z.card
  · refine ⟨Z,filter_subset _ _,b,.inl ?_⟩
    intro x hx y hy
    simp [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  let C := S.filter (fun x => ¬ f x = 0)
  have sub : C ⊆ S := filter_subset _ _
  have pos : ∀ x ∈ C, 0 < f x := fun x h => lt_of_le_of_ne (nn x (sub h)) (Ne.symm (mem_filter.mp h).2)
  have h : Z.card+C.card=S.card := card_filter_add_card_filter_not _
  have p3 : p ≤ p^3 := Nat.le_self_pow (by decide) _
  have c : (p*p)*(l*p) ≤ C.card := by
    rw [show p*p*(l*p)=l*p^3 by ring]
    rw [Nat.add_mul,one_mul] at sz
    omega
  let colors := fun x => (height C (Up K f) x,height C (Down K f) x)
  let t := (range p) ×ˢ (range p)
  by_cases u : ∀ x ∈ C, colors x ∈ t
  · have nt : t.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hp,mem_range.mpr hp⟩⟩
    obtain ⟨e,_,v⟩ := fiber (t:=t) (s:=C) (p:=l*p) colors u nt (by simpa [t] using c)
    let E := C.filter fun i => colors i = e
    have ec : E ⊆ C := filter_subset _ _
    have lt : 0 < l := by
      by_contra! ne
      have e : l = 0 := by omega
      rw [e,pow_zero] at hl
      linarith
    have ne : E.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.mul_pos lt hp) v)
    obtain ⟨i,hi,mi⟩ := E.exists_min_image f ne
    have top : ∀ x ∈ E, f x ≤ r^l * f i := by
      intro x hx
      apply le_trans _ (mul_le_mul_of_nonneg_right hl (pos i (ec hi)).le)
      by_contra! hi'
      have eq : colors x = colors i := (mem_filter.mp hx).2.trans (mem_filter.mp hi).2.symm
      rcases lt_trichotomy i x with ax|ax|ax
      · have d := height_rise (R:=Up K f) (ec hi) (ec hx) ax hi' (by
          intro a ha b hb z hz u₁ u₂
          exact lt_trans u₁ ((le_mul_of_one_le_left (pos b hb).le hk.le).trans_lt u₂))
        exact d.ne (congrArg Prod.fst eq.symm)
      · subst x; exact (not_lt_of_ge (le_mul_of_one_le_left (pos i (ec hi)).le hk.le)) hi'
      · have d := height_rise (R:=Down K f) (ec hx) (ec hi) ax hi' (by
          intro a ha b hb z hz u₁ u₂
          exact lt_trans u₂ ((le_mul_of_one_le_left (pos b hb).le hk.le).trans_lt u₁))
        exact d.ne (congrArg Prod.snd eq)
    obtain ⟨A,a',p',f'⟩ := bands (l:=l) (p:=p) hr lt v mi top
    exact ⟨A,(a'.trans ec).trans sub,p',.inl f'⟩
  · push Not at u
    obtain ⟨x,hx,g⟩ := u
    simp only [t,colors,mem_product,mem_range,not_and,not_lt] at g
    by_cases q : height C (Up K f) x < p
    · obtain ⟨A,s,d,w⟩ := height_hit hx (Down K f)
      exact ⟨A,s.trans sub,(g q).trans w.ge,.inr ⟨fun y v => pos y (s v),.inr d.2.2⟩⟩
    · obtain ⟨A,s,d,w⟩ := height_hit hx (Up K f)
      exact ⟨A,s.trans sub,(le_of_not_gt q).trans w.ge,.inr ⟨fun y v => pos y (s v),.inl d.2.2⟩⟩


def cost (l p : ℕ) : ℕ → ℕ
  | 0 => p
  | j+1 => (l+1)*(cost l p j)^3

theorem cost_pos (hp : 0 < p) (l j : ℕ) : 0 < cost l p j := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [cost]; positivity

/-- Keep the initial charge row as a subsequence while making each
subsequent row either flat or uniformly oriented and separated. -/
theorem thin_all (rows : List (ℕ → ℝ)) (hr : 1 < r) (hk : 1 < K)
    (hl : K ≤ r^l) (hp : 0 < p)
    (nn : ∀ g ∈ rows, ∀ x ∈ S, 0 ≤ g x)
    (sz : cost l p rows.length ≤ S.card) :
    ∃ A ⊆ S, p ≤ A.card ∧ ∀ g ∈ rows, Nice r K g A := by
  induction rows generalizing S with
  | nil => exact ⟨S,Subset.rfl,sz,fun g h => by simp at h⟩
  | cons g rows ih =>
    rw [List.length_cons,cost] at sz
    obtain ⟨T,v,t,d⟩ := separated_or_flat hr hk hl (cost_pos hp _ _)
      (nn g (by simp)) sz
    obtain ⟨A,a,b,c⟩ := ih (S:=T)
      (fun e he x hx => nn e (List.mem_cons_of_mem g he) x (v hx)) t
    refine ⟨A,a.trans v,b,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|q
    · exact d.thin a
    · exact c e q

end Guard
end
