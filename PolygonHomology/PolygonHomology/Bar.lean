import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! The inhomogeneous bar complex in degrees 0, 1, 2 for a left representation.
We keep coefficients general here. In the application k = ZMod 2. -/

noncomputable section
open LinearMap
namespace Polygon

variable {k G M N : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

abbrev Action (k G M : Type) [CommRing k] [Group G] [AddCommGroup M] [Module k M] :=
  G →* Module.End k M

variable (ρ : Action k G M)
@[simp] theorem act_one (x : M) : ρ 1 x = x := by rw [map_one]; rfl
theorem act_mul (g h : G) (x : M) : ρ (g*h) x = ρ g (ρ h x) := by rw [map_mul]; rfl

namespace Bar

def d₁ : (G →₀ M) →ₗ[k] M :=
  Finsupp.lsum k fun g => ρ g - LinearMap.id

def d₂ : (G × G →₀ M) →ₗ[k] (G →₀ M) :=
  Finsupp.lsum k fun p =>
    Finsupp.lsingle (p.1 * p.2) - Finsupp.lsingle p.2 -
      (Finsupp.lsingle p.1).comp (ρ p.2)

@[simp] theorem d₁_single (g : G) (x : M) :
    d₁ ρ (Finsupp.single g x) = ρ g x - x := by
  simp [d₁]

@[simp] theorem d₂_single (f g : G) (x : M) :
    d₂ ρ (Finsupp.single (f,g) x) =
      Finsupp.single (f*g) x - Finsupp.single g x - Finsupp.single f (ρ g x) := by
  simp [d₂]

theorem complex : (d₁ ρ).comp (d₂ ρ) = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨f,g⟩ x
  simp only [comp_apply, d₂_single, map_sub, d₁_single, act_mul, zero_apply]
  abel

theorem range_le_ker : LinearMap.range (d₂ ρ) ≤ LinearMap.ker (d₁ ρ) := by
  rintro _ ⟨a,rfl⟩
  exact LinearMap.congr_fun (complex ρ) a

abbrev B₁ := LinearMap.range (d₂ ρ)
abbrev Z₁ := LinearMap.ker (d₁ ρ)
abbrev Presented := (G →₀ M) ⧸ B₁ ρ
def letter (g : G) : M →ₗ[k] Presented ρ := (B₁ ρ).mkQ.comp (Finsupp.lsingle g)
def boundary : Presented ρ →ₗ[k] M := (B₁ ρ).liftQ (d₁ ρ) (range_le_ker ρ)
abbrev Closed := LinearMap.ker (boundary ρ)

@[simp] theorem boundary_letter (g : G) (x : M) :
    boundary ρ (letter ρ g x) = ρ g x - x := d₁_single ρ g x

theorem letter_mul (f g : G) (x : M) :
    letter ρ (f*g) x = letter ρ g x + letter ρ f (ρ g x) := by
  have h : (B₁ ρ).mkQ (d₂ ρ (Finsupp.single (f,g) x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
  rw [d₂_single, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add',] at h
  exact h

@[simp] theorem letter_one (x : M) : letter ρ 1 x = 0 := by
  have h := letter_mul ρ 1 1 x
  rw [one_mul, act_one] at h
  exact (add_left_cancel (show letter ρ 1 x + letter ρ 1 x = letter ρ 1 x + 0 by
    rw [← h, add_zero]))

def descend (u : G → M →ₗ[k] N)
    (hu : ∀ f g x, u (f*g) x = u g x + u f (ρ g x)) : Presented ρ →ₗ[k] N :=
  (B₁ ρ).liftQ (Finsupp.lsum k u) (by
    have h : (Finsupp.lsum k u).comp (d₂ ρ) = 0 := by
      apply Finsupp.lhom_ext
      rintro ⟨f,g⟩ x
      simp only [comp_apply, d₂_single, map_sub, Finsupp.lsum_single, hu, zero_apply]
      abel
    rintro _ ⟨a,rfl⟩
    exact LinearMap.congr_fun h a)

@[simp] theorem descend_letter (u : G → M →ₗ[k] N) (hu) (g : G) (x : M) :
    descend ρ u hu (letter ρ g x) = u g x := Finsupp.lsum_single k u g x

theorem letter_ext {a b : Presented ρ →ₗ[k] N}
    (h : ∀ g x, a (letter ρ g x) = b (letter ρ g x)) : a = b := by
  apply Submodule.linearMap_qext
  exact Finsupp.lhom_ext h

/-- H₁ defined as the literal quotient ker d₁ / im d₂. -/
abbrev H₁ := Z₁ ρ ⧸ (B₁ ρ).comap (Z₁ ρ).subtype

def closedProjection : Z₁ ρ →ₗ[k] Closed ρ :=
  ((B₁ ρ).mkQ.comp (Z₁ ρ).subtype).codRestrict _ fun x => x.property

def toClosed : H₁ ρ ≃ₗ[k] Closed ρ := by
  have hker : LinearMap.ker (closedProjection ρ) = (B₁ ρ).comap (Z₁ ρ).subtype := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    exact Submodule.Quotient.mk_eq_zero _
  have hsur : Function.Surjective (closedProjection ρ) := by
    rintro ⟨q,hq⟩
    obtain ⟨x,rfl⟩ := (B₁ ρ).mkQ_surjective q
    exact ⟨⟨x,hq⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective (closedProjection ρ) hsur)

end Bar
end Polygon
