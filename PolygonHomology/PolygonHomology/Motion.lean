import PolygonHomology.Bar
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite chains of the motion graph with right cosets H g as vertices.
An edge g is directed from H g to H (T*g). Over F₂ the signs disappear. -/
noncomputable section
open LinearMap Finsupp
namespace Polygon.Motion

variable {k G M N : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]
variable (H : Subgroup G) (T : G)

abbrev Vertex := Quotient (QuotientGroup.rightRel H)
def v (g : G) : Vertex H := Quotient.mk _ g
def point (k : Type) [CommRing k] (g : G) : Vertex H →₀ k := Finsupp.single (v H g) 1
def d (k : Type) [CommRing k] : (G →₀ k) →ₗ[k] (Vertex H →₀ k) :=
  linearCombination k fun g => point H k (T*g) - point H k g

@[simp] theorem d_single (g : G) (b : k) :
    d H T k (Finsupp.single g b) = b • (point H k (T*g) - point H k g) :=
  linearCombination_single k b g

theorem v_hmul (h : H) (g : G) : v H (h.val * g) = v H g := by
  symm
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp))

def translate (g : G) : (G →₀ k) →ₗ[k] (G →₀ k) :=
  linearCombination k fun f => Finsupp.single (f * g) 1

def right (g : G) : Vertex H → Vertex H :=
  Quotient.map (· * g) (by
    intro a b h
    apply QuotientGroup.rightRel_apply.mpr
    simpa [mul_assoc] using (QuotientGroup.rightRel_apply.mp h))

def move (g : G) : (Vertex H →₀ k) →ₗ[k] (Vertex H →₀ k) :=
  linearCombination k fun u => Finsupp.single (right H g u) 1

@[simp] theorem move_point (f g : G) :
    move H g (point H k f) = point H k (f*g) := by
  simp only [move, point, linearCombination_single, one_smul]
  rfl

theorem d_translate (g : G) (c : G →₀ k) :
    d H T k (translate g c) = move H g (d H T k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a b =>
    simp only [translate, linearCombination_single, map_smul, d_single, one_smul,
      map_sub, move_point, mul_assoc]

def Generated : Prop := Subgroup.closure (insert T (H : Set G)) = ⊤

def IsPath (g : G) (c : G →₀ k) : Prop :=
  d H T k c = point H k g - point H k 1

theorem path_mul {f g : G} {a b : G →₀ k}
    (ha : IsPath H T f a) (hb : IsPath H T g b) :
    IsPath H T (f*g) (b + translate g a) := by
  unfold IsPath at *
  rw [map_add, d_translate, ha, hb, map_sub, move_point, move_point, one_mul]
  abel

theorem path_H (h : H) : IsPath H T h.val (0 : G →₀ k) := by
  have h1 := v_hmul H h 1
  rw [mul_one] at h1
  simp [IsPath, point, h1]

theorem path_T : IsPath H T T (Finsupp.single 1 (1 : k)) := by
  simp [IsPath]

theorem exists_path (gen : Generated H T) (g : G) : ∃ c : G →₀ k, IsPath H T g c := by
  have hg : g ∈ Subgroup.closure (insert T (H : Set G)) := by
    rw [show Subgroup.closure _ = ⊤ from gen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact ⟨_, path_T _ _⟩
    · exact ⟨0, path_H H T ⟨a,ha⟩⟩
  | one => exact ⟨0, by simp [IsPath]⟩
  | mul a b _ _ ia ib =>
    obtain ⟨x,hx⟩ := ia
    obtain ⟨y,hy⟩ := ib
    exact ⟨_,path_mul H T hx hy⟩
  | inv a _ ia =>
    obtain ⟨x,hx⟩ := ia
    refine ⟨-translate a⁻¹ x, ?_⟩
    unfold IsPath at *
    rw [map_neg, d_translate, hx, map_sub, move_point, move_point, mul_inv_cancel, one_mul,
        neg_sub]

variable (ρ : Action k G M)

def evaluate : (G →₀ k) →ₗ[k] (M →ₗ[k] M) := linearCombination k (fun g => ρ g)

@[simp] theorem evaluate_single (g : G) (b : k) (x : M) :
    evaluate ρ (Finsupp.single g b) x = b • ρ g x := by
  simp [evaluate]

theorem evaluate_translate (g : G) (c : G →₀ k) (x : M) :
    evaluate ρ (translate g c) x = evaluate ρ c (ρ g x) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single a b =>
    simp only [translate, linearCombination_single, map_smul, LinearMap.smul_apply,
      evaluate_single, one_smul, act_mul]

/-- Exactly the image of finite motion relations applied to coefficient patches. -/
def B : Submodule k M :=
  Submodule.span k {y | ∃ (c : G →₀ k) (x : M), d H T k c = 0 ∧ y = evaluate ρ c x}

theorem relation_mem (c : G →₀ k) (hc : d H T k c = 0) (x : M) :
    evaluate ρ c x ∈ B H T ρ :=
  Submodule.subset_span ⟨c,x,hc,rfl⟩

abbrev ModB := M ⧸ B H T ρ

def path (k : Type) [CommRing k] (gen : Generated H T) (g : G) : G →₀ k :=
  Classical.choose (exists_path (k := k) H T gen g)

theorem path_spec (gen : Generated H T) (g : G) :
    IsPath H T g (path H T k gen g) :=
  Classical.choose_spec (exists_path H T gen g)

def integrate (gen : Generated H T) (g : G) : M →ₗ[k] ModB H T ρ :=
  (B H T ρ).mkQ.comp (evaluate ρ (path H T k gen g))

theorem integrate_path (gen : Generated H T) {g : G} {c : G →₀ k}
    (hc : IsPath H T g c) (x : M) :
    integrate H T ρ gen g x = (B H T ρ).mkQ (evaluate ρ c x) := by
  apply (Submodule.Quotient.eq (B H T ρ)).mpr
  have h : d H T k (path H T k gen g - c) = 0 :=
    by rw [map_sub, sub_eq_zero]; exact (path_spec H T gen g).trans hc.symm
  simpa only [map_sub, LinearMap.sub_apply] using relation_mem H T ρ _ h x

theorem integrate_mul (gen : Generated H T) (f g : G) (x : M) :
    integrate H T ρ gen (f*g) x =
      integrate H T ρ gen g x + integrate H T ρ gen f (ρ g x) := by
  rw [integrate_path H T ρ gen (path_mul H T (path_spec H T gen f) (path_spec H T gen g)),
    map_add, LinearMap.add_apply, evaluate_translate, map_add]
  rfl

def backward (gen : Generated H T) : Bar.Presented ρ →ₗ[k] ModB H T ρ :=
  Bar.descend ρ (integrate H T ρ gen) (integrate_mul H T ρ gen)

@[simp] theorem backward_T (gen : Generated H T) (x : M) :
    backward H T ρ gen (Bar.letter ρ T x) = (B H T ρ).mkQ x := by
  rw [backward, Bar.descend_letter, integrate_path H T ρ gen (path_T H T)]
  simp

@[simp] theorem backward_H (gen : Generated H T) (h : H) (x : M) :
    backward H T ρ gen (Bar.letter ρ h.val x) = 0 := by
  rw [backward, Bar.descend_letter, integrate_path H T ρ gen (path_H H T h)]
  simp

end Polygon.Motion
