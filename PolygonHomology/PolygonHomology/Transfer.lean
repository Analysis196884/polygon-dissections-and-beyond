import PolygonHomology.Motion

/-! Transfer to an arbitrary finite-index subgroup. The permutations and
Schreier factors are constructed from actual right cosets. -/
noncomputable section
open LinearMap
namespace Polygon.Bar
variable {k G M N : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]
  {ρ : Action k G M} {σ : Action k G N}

structure Morphism (ρ : Action k G M) (σ : Action k G N) where
  hom : M →ₗ[k] N
  intertwines : ∀ g x, hom (ρ g x) = σ g (hom x)

namespace Morphism
variable (f : Morphism ρ σ)

def onLetters : Presented ρ →ₗ[k] Presented σ :=
  descend ρ (fun g => (letter σ g).comp f.hom) (by
    intro a b x
    simp only [comp_apply, letter_mul, f.intertwines])

@[simp] theorem on_letter (g : G) (x : M) :
    f.onLetters (letter ρ g x) = letter σ g (f.hom x) := by
  rw [onLetters, descend_letter]; rfl

theorem commutes (z : Presented ρ) :
    boundary σ (f.onLetters z) = f.hom (boundary ρ z) := by
  have e : (boundary σ).comp f.onLetters = f.hom.comp (boundary ρ) := by
    apply letter_ext
    intro g x
    simp only [comp_apply, on_letter, boundary_letter, map_sub, f.intertwines]
  exact LinearMap.congr_fun e z

def onClosed : Closed ρ →ₗ[k] Closed σ :=
  (f.onLetters.comp (Closed ρ).subtype).codRestrict _ (by
    intro z
    change boundary σ (f.onLetters z.val) = 0
    rw [commutes, show boundary ρ z.val = 0 from z.property, map_zero])

def onH₁ : H₁ ρ →ₗ[k] H₁ σ :=
  (toClosed σ).symm.toLinearMap.comp (f.onClosed.comp (toClosed ρ).toLinearMap)

end Morphism
end Polygon.Bar

namespace Polygon.Transfer
open Motion Bar
variable {k G M N : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]
  (L : Subgroup G) (ρ : Action k G M)

def perm (g : G) : Equiv.Perm (Vertex L) where
  toFun := right L g
  invFun := right L g⁻¹
  left_inv := by
    intro i
    induction i using Quotient.inductionOn with
    | _ a =>
      change v L (a*g*g⁻¹) = v L a
      rw [mul_inv_cancel_right]
  right_inv := by
    intro i
    induction i using Quotient.inductionOn with
    | _ a =>
      change v L (a*g⁻¹*g) = v L a
      rw [inv_mul_cancel_right]

theorem perm_mul (f g : G) (i : Vertex L) :
    perm L (f*g) i = perm L g (perm L f i) := by
  induction i using Quotient.inductionOn with
  | _ a =>
    change v L (a * (f*g)) = v L (a*f*g)
    rw [mul_assoc]

def rep (i : Vertex L) : G := Quotient.out i

theorem rep_spec (i : Vertex L) : v L (rep L i) = i := Quotient.out_eq i

def factor (g : G) (i : Vertex L) : L :=
  ⟨rep L i * g * (rep L (perm L g i))⁻¹,
    QuotientGroup.rightRel_apply.mp (Quotient.exact (by
      change v L (rep L (perm L g i)) = v L (rep L i*g)
      rw [rep_spec]
      exact (congrArg (perm L g) (rep_spec L i)).symm))⟩

theorem factor_rep (g : G) (i : Vertex L) :
    (factor L g i).val * rep L (perm L g i) = rep L i * g :=
  inv_mul_cancel_right _ _

theorem factor_mul (f g : G) (i : Vertex L) :
    factor L (f*g) i = factor L f i * factor L g (perm L f i) := by
  apply Subtype.ext
  apply mul_right_cancel (b := rep L (perm L (f*g) i))
  rw [factor_rep, perm_mul, Subgroup.coe_mul, mul_assoc, factor_rep, ← mul_assoc (factor L f i).val,
    factor_rep, mul_assoc]

abbrev restrict : Action k L M := ρ.comp L.subtype

variable [Fintype (Vertex L)]
def norm : M →ₗ[k] M := ∑ i : Vertex L, ρ (rep L i)
def liftLetter (g : G) : M →ₗ[k] Presented (restrict L ρ) :=
  ∑ i : Vertex L, (letter (restrict L ρ) (factor L g i)).comp (ρ (rep L (perm L g i)))

theorem lift_apply (g : G) (x : M) :
    liftLetter L ρ g x =
    ∑ i : Vertex L, letter (restrict L ρ) (factor L g i) (ρ (rep L (perm L g i)) x) := by
  simp only [liftLetter, LinearMap.sum_apply, comp_apply]

theorem reindex {A : Type} [AddCommMonoid A] (f : G) (φ : Vertex L → A) :
    ∑ i, φ (perm L f i) = ∑ i, φ i :=
  Fintype.sum_equiv (perm L f) _ _ (fun _ => rfl)

theorem lift_mul (f g : G) (x : M) :
    liftLetter L ρ (f*g) x = liftLetter L ρ g x + liftLetter L ρ f (ρ g x) := by
  have h (i : Vertex L) : restrict L ρ (factor L g i) (ρ (rep L (perm L g i)) x) =
      ρ (rep L i) (ρ g x) := by
    change ρ (factor L g i).val _ = _
    rw [← act_mul, factor_rep, act_mul]
  simp only [lift_apply, factor_mul, perm_mul, letter_mul, h, Finset.sum_add_distrib]
  congr 1
  exact reindex L f (fun i =>
    letter (restrict L ρ) (factor L g i) (ρ (rep L (perm L g i)) x))

def tr : Presented ρ →ₗ[k] Presented (restrict L ρ) :=
  descend ρ (liftLetter L ρ) (lift_mul L ρ)

@[simp] theorem tr_letter (g : G) (x : M) :
    tr L ρ (letter ρ g x) = liftLetter L ρ g x := by rw [tr, descend_letter]

theorem tr_boundary (q : Presented ρ) :
    boundary (restrict L ρ) (tr L ρ q) = norm L ρ (boundary ρ q) := by
  have hh : (boundary (restrict L ρ)).comp (tr L ρ) = (norm L ρ).comp (boundary ρ) := by
    apply letter_ext
    intro g x
    have h (i : Vertex L) : restrict L ρ (factor L g i) (ρ (rep L (perm L g i)) x) =
        ρ (rep L i) (ρ g x) := by
      change ρ (factor L g i).val _ = _
      rw [← act_mul, factor_rep, act_mul]
    simp only [comp_apply, tr_letter, lift_apply, map_sum, boundary_letter, h,
      Finset.sum_sub_distrib, norm, LinearMap.sum_apply, map_sub]
    rw [reindex L g (fun i => ρ (rep L i) x)]
  exact LinearMap.congr_fun hh q

def trClosed : Closed ρ →ₗ[k] Closed (restrict L ρ) :=
  ((tr L ρ).comp (Closed ρ).subtype).codRestrict _ (by
    intro z
    change boundary _ (tr L ρ z.val) = 0
    rw [tr_boundary, show boundary ρ z.val = 0 from z.property, map_zero])

def trH₁ : H₁ ρ →ₗ[k] H₁ (restrict L ρ) :=
  (toClosed _).symm.toLinearMap.comp ((trClosed L ρ).comp (toClosed ρ).toLinearMap)

def push : Presented (restrict L ρ) →ₗ[k] Presented ρ :=
  descend _ (fun h : L => letter ρ h.val) (fun a b x => letter_mul ρ a.val b.val x)

def prism : M →ₗ[k] Presented ρ := ∑ i : Vertex L, letter ρ (rep L i)

theorem push_tr (q : Presented ρ) :
    push L ρ (tr L ρ q) = Fintype.card (Vertex L) • q + prism L ρ (boundary ρ q) := by
  suffices e : (push L ρ).comp (tr L ρ) =
      Fintype.card (Vertex L) • LinearMap.id + (prism L ρ).comp (boundary ρ) from
    LinearMap.congr_fun e q
  apply letter_ext
  intro g x
  have h (i : Vertex L) :
      letter ρ (factor L g i).val (ρ (rep L (perm L g i)) x) =
      letter ρ g x + letter ρ (rep L i) (ρ g x) - letter ρ (rep L (perm L g i)) x := by
    rw [← letter_mul, eq_sub_iff_add_eq, add_comm, ← letter_mul, factor_rep]
  simp only [comp_apply, tr_letter, lift_apply, map_sum, push, descend_letter, h,
    LinearMap.add_apply, LinearMap.smul_apply, id_apply, boundary_letter, prism,
    LinearMap.sum_apply, map_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [reindex L g (fun i => letter ρ (rep L i) x), Finset.sum_const, Finset.card_univ]
  abel

theorem push_tr_closed (q : Closed ρ) :
    push L ρ (tr L ρ q) = Fintype.card (Vertex L) • q.val := by
  rw [push_tr, show boundary ρ q.val = 0 from q.property, map_zero, add_zero]

variable {ρ} {σ : Action k G N}
def restrictMap (f : Morphism ρ σ) : Morphism (restrict L ρ) (restrict L σ) :=
  ⟨f.hom, fun h x => f.intertwines h.val x⟩

theorem natural (f : Morphism ρ σ) (q : Presented ρ) :
    tr L σ (f.onLetters q) = (restrictMap L f).onLetters (tr L ρ q) := by
  suffices h : (tr L σ).comp f.onLetters = (restrictMap L f).onLetters.comp (tr L ρ) from
    LinearMap.congr_fun h q
  apply letter_ext
  intro g x
  simp only [comp_apply, Morphism.on_letter, tr_letter, lift_apply, map_sum,
    restrictMap, f.intertwines]

end Polygon.Transfer
