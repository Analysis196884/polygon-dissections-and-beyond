import PolygonHomology.Moves

/-! Coefficient regions on ordinary points, after the invariant exceptional
locus has been discarded. Only two closure properties of the region space
are required. No basis of the coefficient module is supplied. -/
noncomputable section
open LinearMap
namespace Polygon.Regions
open Motion
open scoped Classical

variable {X G k : Type} [Group G] [MulAction G X] [CommRing k]

def pull (g : G) : (X → k) →ₗ[k] (X → k) :=
  { toFun := fun x p => x (g⁻¹ • p)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def restrict (W : Set X) : (X → k) →ₗ[k] (X → k) where
  toFun f p := if p ∈ W then f p else 0
  map_add' f g := by ext p; by_cases h : p ∈ W <;> simp [h]
  map_smul' r f := by ext p; by_cases h : p ∈ W <;> simp [h]

structure Family (k G X : Type) [CommRing k] [Group G] [MulAction G X] where
  carrier : Submodule k (X → k)
  stable : ∀ (g : G) f, f ∈ carrier → pull g f ∈ carrier

variable (H : Subgroup G) [Fintype H]

/-- A single, disjoint H-representative on the locus being used. -/
def Transversal (W : Set X) : Prop := ∀ p : X, ∃! h : H, h.val⁻¹ • p ∈ W

namespace Family
variable (S : Family k G X)

def action : Action k G S.carrier where
  toFun g := ((pull g).comp S.carrier.subtype).codRestrict _ (fun f => S.stable g _ f.property)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext p
    change f.val ((1:G)⁻¹ • p) = f.val p
    rw [inv_one,one_smul]
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext p
    change f.val ((a*b)⁻¹ • p) = f.val (b⁻¹ • a⁻¹ • p)
    rw [mul_inv_rev,mul_smul]

theorem action_apply (g : G) (f : S.carrier) (p : X) :
    (S.action g f).val p = f.val (g⁻¹ • p) := rfl

variable {H} {W : Set X}
def cut (rep : Transversal H W)
    (closed : ∀ f ∈ S.carrier, restrict W f ∈ S.carrier) : Cut H S.action where
  take := ((restrict W).comp S.carrier.subtype).codRestrict _ (fun f => closed _ f.property)
  partition := by
    intro f
    apply Subtype.ext
    funext p
    let read : S.carrier →ₗ[k] k := (LinearMap.proj p).comp S.carrier.subtype
    obtain ⟨a,ha,hu⟩ := rep p
    change read (∑ _h : H, _) = read f
    rw [map_sum,Fintype.sum_eq_single a]
    · change (if a.val⁻¹ • p ∈ W then f.val ((a.val⁻¹)⁻¹ • a.val⁻¹ • p) else 0) = f.val p
      rw [if_pos ha,inv_inv,smul_inv_smul]
    · intro b hb
      change (if b.val⁻¹ • p ∈ W then f.val ((b.val⁻¹)⁻¹ • b.val⁻¹ • p) else 0) = 0
      exact if_neg fun h => hb (hu b h)

def hOne (T : G) (gen : Generated H T) (rep : Transversal H W)
    (closed : ∀ f ∈ S.carrier, restrict W f ∈ S.carrier) :
    ExchangeH₁ H T S.action ≃ₗ[k] Bar.H₁ S.action :=
  (S.cut rep closed).comparison T gen

/-- The actual norm on the full H-orbit, for comparison with the folded test. -/
def unfoldH (H : Subgroup G) [Fintype H] : S.carrier →ₗ[k] S.carrier :=
  ∑ h : H, S.action h.val

theorem norm_apply (f : S.carrier) (p : X) :
    (S.unfoldH H f).val p = ∑ h : H, f.val (h.val⁻¹ • p) := by
  let read : S.carrier →ₗ[k] k := (LinearMap.proj p).comp S.carrier.subtype
  change read (S.unfoldH H f) = _
  rw [unfoldH,LinearMap.sum_apply,map_sum]
  rfl

theorem norm_inv (h : H) (f : S.carrier) : S.unfoldH H (S.action h.val f) = S.unfoldH H f := by
  simp only [unfoldH,LinearMap.sum_apply,← act_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)

theorem norm_ker (rep : Transversal H W)
    (closed : ∀ f ∈ S.carrier, restrict W f ∈ S.carrier) :
    LinearMap.ker (S.unfoldH H) = diff H S.action := by
  apply le_antisymm
  · intro x hx
    let C := S.cut rep closed
    rw [← C.fold_kernel, mem_ker,Cut.fold_sum]
    have h : ∑ h : H, S.action h.val⁻¹ x = 0 := by
      rw [← show S.unfoldH H x = ∑ h : H, S.action h.val⁻¹ x by
        rw [unfoldH,LinearMap.sum_apply]
        exact Fintype.sum_equiv (Equiv.inv H) _ _ (fun h => by simp)]
      exact hx
    rw [← map_sum,h,map_zero]
  · apply Submodule.span_le.mpr
    rintro _ ⟨h,x,rfl⟩
    rw [SetLike.mem_coe,mem_ker,map_sub,norm_inv,sub_self]

theorem cycle_iff (rep : Transversal H W)
    (closed : ∀ f ∈ S.carrier, restrict W f ∈ S.carrier)
    (T : G) (x : S.carrier) :
    x ∈ Z H T S.action ↔ S.unfoldH H (S.action T x) = S.unfoldH H x := by
  rw [mem_Z_iff,← S.norm_ker rep closed,mem_ker,map_sub,sub_eq_zero]

end Family

/-- The coordinatewise mod-2 reduction is exact on the *specified*
coefficient submodules provided they contain the binary lifts and halves. -/
def modTwo (A : Family ℤ G X) (S : Family F₂ G X)
    (binary : ∀ f ∈ A.carrier, (fun p => (f p : F₂)) ∈ S.carrier)
    (lift : ∀ f ∈ S.carrier, (fun p => ((f p).val : ℤ)) ∈ A.carrier)
    (half : ∀ f ∈ A.carrier, (fun p => f p / 2) ∈ A.carrier) :
    Integer.Reduction A.action S.action where
  proj := {
    toFun := fun f => ⟨fun p => f.val p, binary _ f.property⟩
    map_zero' := by apply Subtype.ext; funext p; exact Int.cast_zero
    map_add' := by intro x y; apply Subtype.ext; funext p; exact Int.cast_add _ _ }
  onto := by
    intro f
    refine ⟨⟨_,lift _ f.property⟩,Subtype.ext ?_⟩
    funext p
    change (((f.val p).val : ℤ) : F₂) = f.val p
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  even := by
    intro f h
    refine ⟨⟨_,half _ f.property⟩,Subtype.ext ?_⟩
    funext p
    have he : (f.val p : F₂) = 0 := congrArg (fun a : S.carrier => a.val p) h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he
    change f.val p = f.val p / 2 + f.val p / 2
    omega
  commute := fun _ _ => rfl

theorem no_two_torsion (A : Family ℤ G X) (f : A.carrier) (h : f+f = 0) : f = 0 := by
  apply Subtype.ext
  funext p
  have hp : f.val p + f.val p = 0 := congrArg (fun a : A.carrier => a.val p) h
  change f.val p = 0
  omega

end Polygon.Regions
