import PolygonHomology.Exchange
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Algebra behind the thin bands and the seven-fold strip. These are
implications from specified detector and translation identities. -/
noncomputable section
namespace Polygon.Band
open Motion
variable {A V : Type} [AddCommGroup A] [AddCommGroup V] [Module F₂ V]

def Height (x : A) : A →₀ F₂ := Finsupp.single x 1 + Finsupp.single (-x) 1

theorem self_reverse {x : A} (hx : x+x=0) : Height x = 0 := by
  have h : -x = x := neg_eq_of_add_eq_zero_left hx
  rw [Height,h,← xor_sub,sub_self]

/-- No identification of the two endpoints with *each other* is required. -/
theorem two_endpoints {a b : A} (ha : a+a=0) (hb : b+b=0) :
    Height a + Height b = 0 := by rw [self_reverse ha,self_reverse hb,add_zero]

section Specific
variable {G M : Type} [Group G] [AddCommGroup M] [Module F₂ M]
  {H : Subgroup G} {T : G} {ρ : Action F₂ G M} [Fintype H]
  (D : Problem H T ρ)

omit [Module F₂ V] in
/-- Problem 5.3.3 after supplying the geometric comparison and the two
readout formulas from §5.2. Joint detection only has to hold on classes. -/
theorem cross_self_orbits (R : D.Repair) (C : Cut H ρ) (x y : D.Sol)
    (tr : ExchangeH₁ H T ρ → V) (J : ExchangeH₁ H T ρ → F₂ × F₂)
    (detect : ∀ α, tr α = 0 → J α = 0 → α = 0)
    (a b : A) (ha : a+a = 0) (hb : b+b = 0)
    (height : tr (D.delta x y) = 0 ↔ Height a + Height b = 0)
    (mirror : J (D.delta x y) = 0) : D.reachable x y :=
  (R.finite_iff C x y).mpr (detect _ (height.mpr (two_endpoints ha hb)) mirror)

omit [Fintype H] in
/-- A detector on the homology of the larger coefficient module suffices
to obstruct a path when the transfer loses information. -/
theorem different_bits {B : Type} (x y : D.Sol) (read : D.Sol → B)
    (test : ∀ u v, D.delta u v = 0 → read u = read v)
    (ne : read x ≠ read y) : ¬ D.reachable x y := by
  intro h
  exact ne (test _ _ ((D.delta_zero _ _).mpr (D.invariant (D.reach_symm h))))
end Specific

def Interval (m : A → A → V) : Prop := ∀ x y z, m x y + m y z = m x z

omit [Module F₂ V] in
theorem constant_width (m : A → A → V) (add : Interval m) (a : A)
    (shift : ∀ x y, m (x+a) (y+a) = m x y) (x y : A) :
    m x (x+a) = m y (y+a) := by
  have h : m x (x+a) + m x y = m x y + m y (y+a) := by
    calc
      _ = m x (x+a) + m (x+a) (y+a) := by rw [shift]
      _ = _ := (add ..).trans (add ..).symm
  exact add_right_cancel (h.trans (add_comm _ _))

theorem strip_generator (z : A → A → V) (a b : A) (m : A → A → V)
    (add : Interval m) (shift : ∀ x y, m (x+a) (y+a) = m x y)
    (planes : ∀ x y, z x y = m x y + m (x+b) (y+b)) (x : A) :
    z x (x+a) = 0 := by
  rw [planes, add_right_comm x a b, constant_width m add a shift x (x+b),
      ← xor_sub,sub_self]

theorem strip_zero (z : A → A → V) (add : Interval z) (s : Set A)
    (planes : ∀ a ∈ s, ∃ (b : A) (m : A → A → V), Interval m ∧
      (∀ x y, m (x+a) (y+a) = m x y) ∧ (∀ x y, z x y = m x y + m (x+b) (y+b)))
    (x y : A) (h : y - x ∈ AddSubgroup.closure s) : z x y = 0 := by
  have h0 (u) : z u u = 0 := by
    have e := add u u u
    exact add_right_cancel (e.trans (zero_add _).symm)
  have he {a : A} (ha : a ∈ AddSubgroup.closure s) : ∀ u, z u (u+a) = 0 := by
    induction ha using AddSubgroup.closure_induction with
    | mem a h =>
      obtain ⟨b,m,hm,hs,hp⟩ := planes a h
      exact strip_generator z a b m hm hs hp
    | one => simpa using h0
    | mul a b _ _ ia ib =>
      intro u
      rw [← add_assoc,← add u (u+a) _,ia,ib,add_zero]
    | inv a _ ia =>
      intro u
      have hh := add u (u + -a) u
      have h' := ia (u + -a)
      rw [neg_add_cancel_right] at h'
      rwa [h',add_zero,h0] at hh
  simpa using he h x

/-- The detector takes the boundary on a single orbit of vertical lines. -/
theorem strip_iff (z : A → A → V) (add : Interval z) (s : Set A)
    (planes : ∀ a ∈ s, ∃ (b : A) (m : A → A → V), Interval m ∧
      (∀ x y, m (x+a) (y+a) = m x y) ∧ (∀ x y, z x y = m x y + m (x+b) (y+b)))
    (read : V → (A ⧸ AddSubgroup.closure s) →₀ F₂) (read0 : read 0 = 0)
    (detect : ∀ x y, read (z x y) = Finsupp.single (QuotientAddGroup.mk x) 1 -
      Finsupp.single (QuotientAddGroup.mk y) 1) (x y : A) :
    z x y = 0 ↔ y-x ∈ AddSubgroup.closure s := by
  refine ⟨fun h => ?_,strip_zero z add s planes x y⟩
  have e := detect x y
  rw [h,read0,eq_comm,sub_eq_zero] at e
  have hxy : (QuotientAddGroup.mk y : A ⧸ AddSubgroup.closure s) = QuotientAddGroup.mk x := by
    by_contra neq
    have t := congrArg (fun f : (A ⧸ AddSubgroup.closure s) →₀ F₂ =>
      f (QuotientAddGroup.mk y)) e
    simp only [Finsupp.single_eq_same,Finsupp.single_eq_of_ne (Ne.symm neq),
      zero_ne_one] at t
  exact QuotientAddGroup.eq_iff_sub_mem.mp hxy

/-- Transfers of the seven-fold example give a quadratic polynomial on F₂³.
Each monomial occurs an even number of times in the eight-point sum. -/
def triple (p q : F₂ → F₂ → F₂ → F₂) : F₂ :=
  p 0 0 0 * q 0 0 0 + p 0 0 1 * q 0 0 1 + p 0 1 0 * q 0 1 0 +
  p 0 1 1 * q 0 1 1 + p 1 0 0 * q 1 0 0 + p 1 0 1 * q 1 0 1 +
  p 1 1 0 * q 1 1 0 + p 1 1 1 * q 1 1 1

def form (a b c x y z : F₂) : F₂ := a*x+b*y+c*z

theorem quadratic_cancel (a b c u v w : F₂) :
    triple (form a b c) (form u v w) = 0 := by
  have hh (x : F₂) : x+x=0 := by rw [← xor_sub,sub_self]
  simp only [triple,form,mul_zero,mul_one,add_zero,zero_add,add_mul,mul_add]
  calc
    _ = ((a*u+a*u)+(a*u+a*u)) + ((b*v+b*v)+(b*v+b*v)) +
        ((c*w+c*w)+(c*w+c*w)) + (b*w+b*w)+(c*v+c*v)+(a*w+a*w)+
        (c*u+c*u)+(a*v+a*v)+(b*u+b*u) := by abel
    _ = 0 := by simp only [hh,add_zero]

end Polygon.Band
