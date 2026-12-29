import PolygonHomology.Comparison

/-! From local moves to the classification. The geometric input is kept explicit:
a retraction on a whole affine fibre and a way to realize one finite relation.
No global reachability or surjectivity of the class map is assumed. -/
noncomputable section
open LinearMap
namespace Polygon

abbrev F₂ := ZMod 2

theorem binary (r : F₂) : r = 0 ∨ r = 1 := by
  have h := ZMod.val_lt r
  have h' : r.val = 0 ∨ r.val = 1 := by omega
  rcases h' with hr | hr
  · left; simpa [hr] using (ZMod.natCast_zmod_val r).symm
  · right; simpa [hr] using (ZMod.natCast_zmod_val r).symm

theorem xor_neg {A : Type} [AddCommGroup A] [Module F₂ A] (x : A) : -x = x := by
  simpa only [neg_smul, one_smul] using congrArg (fun r : F₂ => r • x) (ZMod.neg_eq_self_mod_two 1)

theorem xor_sub {A : Type} [AddCommGroup A] [Module F₂ A] (x y : A) : x - y = x + y := by
  rw [sub_eq_add_neg, xor_neg y]

namespace Motion
variable {G M : Type} [Group G] [AddCommGroup M] [Module F₂ M]
  (H : Subgroup G) (T : G) (ρ : Action F₂ G M)

def atom (c : G →₀ F₂) (e : M) : M := evaluate ρ c e

/-- The affine fibre contains the mod-two states, including non-solutions. -/
def Fibre (target : M ⧸ diff H ρ) := {x : M // incidence H T ρ x = target}

structure Problem where
  target : M ⧸ diff H ρ
  genuine : M → Prop
  exact : ∀ x, genuine x → incidence H T ρ x = target
  step : M → M → Prop
  reversible : Symmetric step
  sound : ∀ x y, genuine x → genuine y → step x y → y - x ∈ B H T ρ

namespace Problem
variable {H T ρ} (D : Problem H T ρ)
abbrev Sol := {x : M // D.genuine x}
abbrev State := Fibre H T ρ D.target

def embed (x : D.Sol) : D.State := ⟨x, D.exact _ x.property⟩
def reachable (x y : D.Sol) : Prop :=
  Relation.ReflTransGen (fun a b : D.Sol => D.step a b) x y

theorem reach_refl (x : D.Sol) : D.reachable x x := .refl
theorem reach_symm {x y : D.Sol} (h : D.reachable x y) : D.reachable y x :=
  Relation.ReflTransGen.symmetric (r := fun a b : D.Sol => D.step a b)
    (fun _ _ hs => D.reversible hs) h
theorem reach_trans {x y z : D.Sol} (h : D.reachable x y) (e : D.reachable y z) :
    D.reachable x z := Relation.ReflTransGen.trans h e

def classes : Setoid D.Sol :=
  ⟨D.reachable, ⟨D.reach_refl, fun h => D.reach_symm h, fun h e => D.reach_trans h e⟩⟩

theorem invariant {x y : D.Sol} (h : D.reachable x y) : y.val - x.val ∈ B H T ρ := by
  induction h with
  | refl => simp
  | @tail b c _ step ih =>
    have hb := D.sound _ _ b.property c.property step
    simpa only [sub_add_sub_cancel] using (B H T ρ).add_mem hb ih

theorem cycle (x y : D.Sol) : x.val - y.val ∈ Z H T ρ := by
  rw [mem_ker, map_sub, D.exact _ x.property, D.exact _ y.property, sub_self]

def delta (x y : D.Sol) : ExchangeH₁ H T ρ :=
  Submodule.Quotient.mk ⟨x.val - y.val, D.cycle x y⟩

theorem delta_zero (x y : D.Sol) : D.delta x y = 0 ↔ x.val - y.val ∈ B H T ρ :=
  Submodule.Quotient.mk_eq_zero _

theorem delta_cocycle (x y z : D.Sol) :
    D.delta x y + D.delta y z = D.delta x z := by
  let f := ((B H T ρ).comap (Z H T ρ).subtype).mkQ
  change f ⟨_,D.cycle x y⟩ + f ⟨_,D.cycle y z⟩ = f ⟨_,D.cycle x z⟩
  rw [← map_add]
  apply congrArg f
  exact Subtype.ext (sub_add_sub_cancel _ _ _)

theorem delta_eq_iff (x y b : D.Sol) :
    D.delta x b = D.delta y b ↔ D.delta x y = 0 := by
  rw [← D.delta_cocycle x y b, add_eq_right]

theorem delta_invariant {x y : D.Sol} (b : D.Sol) (h : D.reachable x y) :
    D.delta y b = D.delta x b :=
  (D.delta_eq_iff y x b).mpr ((D.delta_zero y x).mpr (D.invariant h))

/-- The only single-flip condition required is at a *given* finite
motion cycle, with arbitrary root patch and arbitrary input in the fibre. -/
structure Repair where
  fix : D.State → D.Sol
  retract : ∀ x, fix (D.embed x) = x
  homologous : ∀ u, (fix u).val - u.val ∈ B H T ρ
  localFlip : ∀ (u v : D.State) (c : G →₀ F₂) (e : M), d H T F₂ c = 0 →
    v.val - u.val = evaluate ρ c e → D.reachable (fix u) (fix v)

variable {D} (R : D.Repair)
namespace Repair

theorem span_flips [Fintype H] (C : Cut H ρ) {z : M} (hz : z ∈ B H T ρ) :
    ∀ u v : D.State, v.val - u.val = z → D.reachable (R.fix u) (R.fix v) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,e,hc,rfl⟩ := hx
    exact fun u v huv => R.localFlip u v c e hc huv
  | zero =>
    intro u v h
    have hv : v = u := Subtype.ext (sub_eq_zero.mp h)
    rw [hv]
    exact D.reach_refl _
  | add x y hx _ ix iy =>
    intro u v h
    have hcy : incidence H T ρ x = 0 := C.B_le_Z T hx
    let w : D.State := ⟨u.val + x, by rw [map_add, u.property, hcy, add_zero]⟩
    apply D.reach_trans (ix u w (add_sub_cancel_left _ _))
    apply iy w v
    change v.val - (u.val + x) = y
    rw [← sub_sub, h, add_sub_cancel_left]
  | smul r x _ ih =>
    rcases binary r with rfl | rfl
    · intro u v h
      rw [zero_smul] at h
      rw [show v = u from Subtype.ext (sub_eq_zero.mp h)]
      exact D.reach_refl _
    · rwa [one_smul]

include R in
theorem finite_iff [Fintype H] (C : Cut H ρ) (x y : D.Sol) :
    D.reachable x y ↔ D.delta x y = 0 := by
  rw [D.delta_zero]
  refine ⟨fun h => D.invariant (D.reach_symm h), fun h => ?_⟩
  have he := R.span_flips C h (D.embed y) (D.embed x) rfl
  rw [R.retract, R.retract] at he
  exact D.reach_symm he

include R in
/-- Every class has a genuine representative. -/
theorem onto (b : D.Sol) : Function.Surjective (fun x => D.delta x b) := by
  intro q
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let u : D.State := ⟨b.val + z.val, by
    rw [map_add, D.exact _ b.property, show incidence H T ρ z.val = 0 from z.property, add_zero]⟩
  refine ⟨R.fix u, (Submodule.Quotient.eq _).mpr ?_⟩
  change (R.fix u).val - b.val - z.val ∈ B H T ρ
  rw [sub_sub]
  exact R.homologous u

def classMap (b : D.Sol) : Quotient D.classes → ExchangeH₁ H T ρ :=
  Quotient.lift (fun x => D.delta x b) (fun _ _ h => (D.delta_invariant b h).symm)

/-- A bijection of the quotient of genuine solutions with group homology. -/
def classification [Fintype H] (C : Cut H ρ) (gen : Generated H T) (b : D.Sol) :
    Quotient D.classes ≃ Bar.H₁ ρ := by
  refine Equiv.trans (Equiv.ofBijective (classMap b) ⟨?_, ?_⟩) (C.comparison T gen).toEquiv
  · intro a c
    induction a using Quotient.inductionOn with
    | _ x =>
      induction c using Quotient.inductionOn with
      | _ y =>
        intro h
        exact Quotient.sound ((R.finite_iff C x y).mpr ((D.delta_eq_iff x y b).mp h))
  · intro q
    obtain ⟨x,h⟩ := R.onto b q
    exact ⟨Quotient.mk _ x, h⟩

end Repair
end Problem
end Polygon.Motion
