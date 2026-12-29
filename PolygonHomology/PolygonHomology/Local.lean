import PolygonHomology.Moves

/-! The local-to-global part of Lemma 7.2.1. A geometric chart supplies
separated images and occupancy, NOT the identity F A = F B. That identity
is deduced by applying a linear detector to the integer coverage equation. -/
noncomputable section
open LinearMap
open scoped Classical
namespace Polygon.Motion
variable {G N M : Type} [Group G] [AddCommGroup N] [AddCommGroup M] [Module F₂ M]
  (H : Subgroup G) (T : G) [Fintype H] (σ : Action ℤ G N)

def fullCover : N →ₗ[ℤ] N :=
  ∑ h : H, ((σ h.val).comp (σ T) + σ h.val)

theorem cover_single (x : N) (a : G) : fullCover H T σ (σ a x) =
    ∑ h : H, (σ (h.val * (T*a)) x + σ (h.val * a) x) := by
  simp only [fullCover, LinearMap.sum_apply, LinearMap.add_apply, comp_apply, act_mul]

variable {H T σ} {ρ : Action F₂ G M}

namespace Model
variable (D : Model H T σ ρ)

def Exact : Prop :=
  ∀ x y, D.genuine x → D.genuine y →
    fullCover H T σ (D.indicator x) = fullCover H T σ (D.indicator y)

/-- A detector for disjoint copies. In the function model, evaluate at
a point in g e when g is among the images, and use zero otherwise. -/
def Reads (e : N) (S : Finset G) (read : G → N →ₗ[ℤ] ℤ) : Prop :=
  ∀ g a, a ∈ S → ∀ h : H,
    read g (σ (h.val * (T*a)) e) = (if h.val * (T*a) = g then 1 else 0) ∧
    read g (σ (h.val * a) e) = (if h.val * a = g then 1 else 0)

theorem count_copies {e : N} {A S : Finset G} {read : G → N →ₗ[ℤ] ℤ}
    (h : Reads (H := H) (T := T) (σ := σ) e S read) (ha : A ⊆ S) (g : G) :
    read g (fullCover H T σ (copies σ A e)) = multiplicity H T A g := by
  rw [copies, map_sum, map_sum, multiplicity]
  apply Finset.sum_congr rfl
  intro a ma
  rw [cover_single, map_sum, times, times, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,(h g a (ha ma) i).1,(h g a (ha ma) i).2]

/-- The raw input data do not require any equality of motion tables. -/
def Chart (x y : M) : Prop :=
  ∃ (A B : Finset G) (e r : N), D.patch e ∧ D.patch r ∧ Disjoint A B ∧
    D.packed r e (A ∪ B) ∧ D.indicator x = r + copies σ A e ∧
    D.indicator y = r + copies σ B e ∧
    ∃ read, Reads (H := H) (T := T) (σ := σ) e (A ∪ B) read

theorem chart_step (cov : D.Exact) (x y : D.problem.Sol) (h : D.Chart x y) :
    D.step x y := by
  obtain ⟨A,B,e,r,he,hr,hd,hp,hx,hy,read,hw⟩ := h
  refine ⟨A,B,e,r,he,hr,hd,?_,hp,hx,hy⟩
  have c := cov _ _ x.property y.property
  rw [hx,hy,map_add,map_add] at c
  have hcov := add_left_cancel c
  intro g
  rw [← count_copies hw Finset.subset_union_left g,
      ← count_copies hw Finset.subset_union_right g, hcov]

/-- A finite subdivision of a flip. Each piece is certified only by
separation and occupancy. The intermediate values are *input* states. -/
inductive Split (R : D.problem.State → D.problem.Sol) (c : G →₀ F₂) :
    M → D.problem.State → D.problem.State → Prop where
  | empty (u) : Split R c 0 u u
  | cell {u v e} (change : v.val - u.val = evaluate ρ c e)
      (occupancy : D.Chart (R u) (R v)) : Split R c e u v
  | join {u w v e f} : Split R c e u w → Split R c f w v → Split R c (e+f) u v

theorem split_reaches (cov : D.Exact)
    {R : D.problem.State → D.problem.Sol} {c : G →₀ F₂} {u v e}
    (h : D.Split R c e u v) : D.problem.reachable (R u) (R v) := by
  induction h with
  | empty => exact D.problem.reach_refl _
  | cell _ hcell => exact Relation.ReflTransGen.single (D.chart_step cov _ _ hcell)
  | join _ _ l r => exact D.problem.reach_trans l r

structure GeometricInput where
  exactCover : D.Exact
  fix : D.problem.State → D.problem.Sol
  unchanged : ∀ x, fix (D.problem.embed x) = x
  correction : ∀ x, (fix x).val - x.val ∈ B H T ρ
  subdivision : ∀ (u v : D.problem.State) (c : G →₀ F₂) (e : M), d H T F₂ c = 0 →
    v.val - u.val = evaluate ρ c e → D.Split fix c e u v

def repair (A : D.GeometricInput) : D.problem.Repair where
  fix := A.fix
  retract := A.unchanged
  homologous := A.correction
  localFlip := fun u v c e hc hv =>
    D.split_reaches A.exactCover (A.subdivision u v c e hc hv)

def classify (A : D.GeometricInput) (C : Cut H ρ) (gen : Generated H T) (b : D.problem.Sol) :
    Quotient D.problem.classes ≃ Bar.H₁ ρ :=
  (D.repair A).classification C gen b

theorem criterion (A : D.GeometricInput) (C : Cut H ρ) (x y : D.problem.Sol) :
    (D.problem.reachable x y ↔ D.indicator x - D.indicator y ∈ formal H T σ) ∧
    (D.indicator x - D.indicator y ∈ formal H T σ ↔ D.problem.delta x y = 0) :=
  D.trichotomy (D.repair A) C x y

end Model
end Polygon.Motion
