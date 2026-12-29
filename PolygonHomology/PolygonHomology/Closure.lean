import PolygonHomology.Exchange
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-! The reduced homology and area consequences. The metric on coefficients
is a translation-invariant metric (area of the symmetric difference).
The theorems separate the two directions of the density argument. -/
noncomputable section
namespace Polygon.Motion.Problem

variable {G M : Type} [Group G] [AddCommGroup M] [Module F₂ M]
  {H : Subgroup G} {T : G} {ρ : Action F₂ G M}
  [MetricSpace M] (D : Problem H T ρ)

def denseClasses : Prop :=
  ∀ x b : D.Sol, ∀ ε : ℝ, 0 < ε → ∃ y, D.reachable x y ∧ dist y.val b.val < ε

theorem small_reps (R : D.Repair) (dense : D.denseClasses) (b : D.Sol)
    (α : ExchangeH₁ H T ρ) (ε : ℝ) (he : 0 < ε) :
    ∃ y, D.delta y b = α ∧ dist y.val b.val < ε := by
  obtain ⟨x,rfl⟩ := R.onto b α
  obtain ⟨y,hy,dy⟩ := dense x b ε he
  exact ⟨y,D.delta_invariant b hy,dy⟩

theorem nonattainment (x b : D.Sol) (ne : D.delta x b ≠ 0) :
    0 < dist x.val b.val := by
  apply dist_pos.mpr
  intro he
  apply ne
  rw [D.delta_zero, he, sub_self]
  exact Submodule.zero_mem _

variable [Fintype H]

/-- A fold which is continuous has a closed cycle space. -/
theorem cycles_closed (C : Cut H ρ) (hc : Continuous (fun z => C.fold (ρ T z - z))) :
    IsClosed (Z H T ρ : Set M) := by
  have e : (Z H T ρ : Set M) = {x : M | C.fold (ρ T x - x) = 0} := by
    ext x
    rw [SetLike.mem_coe, mem_Z_iff, ← C.fold_kernel, LinearMap.mem_ker]
    rfl
  rw [e]
  exact isClosed_eq hc continuous_const

theorem reduced_zero (C : Cut H ρ) (R : D.Repair) (b : D.Sol) (dense : D.denseClasses)
    (hc : Continuous (fun z => C.fold (ρ T z - z)))
    (shift : ∀ a u v : M, dist (a+u) (a+v) = dist u v) :
    closure (B H T ρ : Set M) = (Z H T ρ : Set M) := by
  refine Set.Subset.antisymm (closure_minimal (show (B H T ρ : Set M) ⊆ Z H T ρ from
    C.B_le_Z T) (cycles_closed C hc)) ?_
  intro z hz
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let α : ExchangeH₁ H T ρ := Submodule.Quotient.mk ⟨z,hz⟩
  obtain ⟨y,hy,dy⟩ := D.small_reps R dense b α ε he
  have hm : z - (y.val-b.val) ∈ B H T ρ := (Submodule.Quotient.eq
    ((B H T ρ).comap (Z H T ρ).subtype) (x := ⟨z,hz⟩) (y := ⟨_, D.cycle y b⟩)).mp hy.symm
  refine ⟨_,hm,?_⟩
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  have eq : dist z (z - y.val + b.val) = dist y.val b.val := by
    have hh := shift (z-y.val) y.val b.val
    rw [sub_add_cancel] at hh
    exact hh
  exact eq.trans_lt dy

/-- Conversely a continuous retraction and zero reduced homology imply
density of every class of genuine solutions. -/
theorem density_of_closure (C : Cut H ρ) (R : D.Repair)
    (hcl : closure (B H T ρ : Set M) = (Z H T ρ : Set M))
    (shift : ∀ a u v : M, dist (a+u) (a+v) = dist u v)
    (cont : ∀ b : D.Sol, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ u : D.State, dist u.val b.val < η → dist (R.fix u).val b.val < ε) :
    D.denseClasses := by
  intro x b ε he
  obtain ⟨η,hη,hfix⟩ := cont b ε he
  have h : b.val - x.val ∈ closure (B H T ρ : Set M) := by rw [hcl]; exact D.cycle b x
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp h η hη
  let u : D.State := ⟨x.val+w, by
    rw [map_add,D.exact _ x.property,show incidence H T ρ w = 0 from C.B_le_Z T hw,add_zero]⟩
  refine ⟨R.fix u, ?_,hfix u ?_⟩
  · have hreach := R.span_flips C hw (D.embed x) u (add_sub_cancel_left x.val w)
    rwa [R.retract] at hreach
  · rw [← shift x.val,add_sub_cancel] at hd
    exact (dist_comm _ _).trans_lt hd

end Polygon.Motion.Problem
