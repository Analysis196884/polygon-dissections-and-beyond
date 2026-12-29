import PolygonHomology.Transfer
import PolygonHomology.Exchange
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-! Coefficient change, the independence of the cut, and the summability
obstruction of §7.4 after normalization to finitely many motion tables. -/
noncomputable section
open LinearMap Filter Topology
namespace Polygon.Motion
open Bar

variable {k G M N : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {H : Subgroup G} {T : G}
  {ρ : Action k G M} {σ : Action k G N}
  (f : Morphism ρ σ)

theorem eval_change (z : G →₀ k) (x : M) :
    f.hom (evaluate ρ z x) = evaluate σ z (f.hom x) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | single a b => simp only [evaluate_single,map_smul,f.intertwines]

theorem B_change {x : M} (h : x ∈ B H T ρ) : f.hom x ∈ B H T σ := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,e,hc,rfl⟩ := hy
    rw [eval_change]
    exact relation_mem H T σ _ hc _
  | zero => simp
  | add x y _ _ ix iy => rw [map_add]; exact (B H T σ).add_mem ix iy
  | smul t x _ ix => rw [map_smul]; exact (B H T σ).smul_mem _ ix

variable [Fintype H] (C : Cut H ρ) (C' : Cut H σ)
theorem comparison_natural (gen : Generated H T) {x : M} (hx : x ∈ Z H T ρ) :
    f.onLetters (C.J T x) = C'.J T (f.hom x) := by
  have p (y : M) : backward H T σ gen (f.onLetters (C.P y)) = 0 := by
    simp only [Cut.P_apply,map_sum,Morphism.on_letter,backward_H,Finset.sum_const_zero]
  have h : backward H T σ gen (f.onLetters (C.J T x)) = (B H T σ).mkQ (f.hom x) := by
    rw [Cut.J_apply,map_add,map_sub,map_add,map_sub,p,p,Morphism.on_letter,
      backward_T,sub_zero,add_zero]
  have hb : boundary ρ (C.J T x) = 0 := (C.J_closed T x).mpr hx
  have hc := C'.forward_backward T gen (f.onLetters (C.J T x))
  rw [h,Cut.forward_mk,f.commutes,hb,map_zero,map_zero,sub_zero] at hc
  exact hc.symm

include C' in
/-- This criterion involves the actual induced map of bar-complex homology. -/
theorem change_zero (gen : Generated H T) (x : Z H T ρ) :
    f.onH₁ ((toClosed ρ).symm (C.onCycles T x)) = 0 ↔ f.hom x.val ∈ B H T σ := by
  change (toClosed σ).symm
    (f.onClosed ((toClosed ρ) ((toClosed ρ).symm _))) = 0 ↔ _
  rw [LinearEquiv.apply_symm_apply, _root_.map_eq_zero_iff _ (toClosed σ).symm.injective,
    ← Subtype.val_inj]
  change f.onLetters (C.J T x.val) = 0 ↔ _
  rw [comparison_natural f C C' gen x.property, ← C'.kernel_J T gen, LinearMap.mem_ker]

end Polygon.Motion

namespace Polygon.Motion
open Bar Filter Topology
variable {G M N : Type} [Group G] [AddCommGroup M] [Module F₂ M]
  [AddCommGroup N] [Module F₂ N] {H : Subgroup G} {T : G}
  {ρ : Action F₂ G M} {σ : Action F₂ G N}
  [MetricSpace M] [MetricSpace N] [IsTopologicalAddGroup N]

/-- The cumulative root patches for each table start at zero. The difference
formula is a step-by-step identity, not an assumption about the limit. -/
theorem summable_obstruction {I : Type} [Fintype I] (f : Morphism ρ σ)
    (X : ℕ → M) (y : M) (limit : Tendsto X atTop (𝓝 y)) (incl : Continuous f.hom)
    (c : I → G →₀ F₂) (closed : ∀ i, d H T F₂ (c i) = 0)
    (ct : ∀ i, Continuous (evaluate σ (c i)))
    (u : I → ℕ → N) (initial : ∀ i, u i 0 = 0)
    (box : Set N) (complete : IsComplete box) (bounded : ∀ i j, u i j ∈ box)
    (step : ∀ j, f.hom (X (j+1) - X j) =
      ∑ i, evaluate σ (c i) (u i (j+1) - u i j))
    (cost : ∀ i j, dist (u i j) (u i (j+1)) ≤ dist (X j) (X (j+1)))
    (total : Summable fun j => dist (X j) (X (j+1))) :
    f.hom (y - X 0) ∈ B H T σ := by
  have cauchy (i : I) : CauchySeq (u i) := by
    apply cauchySeq_of_summable_dist
    exact Summable.of_nonneg_of_le (fun j => dist_nonneg) (cost i) total
  choose v _ hv using fun i => cauchySeq_tendsto_of_isComplete complete (bounded i) (cauchy i)
  have telescopes (j : ℕ) : f.hom (X j - X 0) = ∑ i, evaluate σ (c i) (u i j) := by
    induction j with
    | zero => simp [initial]
    | succ n ih =>
      rw [show X (n+1) - X 0 = X (n+1) - X n + (X n - X 0) by abel,
        map_add, step, ih, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sub,sub_add_cancel]
  have hl : Tendsto (fun j => f.hom (X j - X 0)) atTop (𝓝 (f.hom (y - X 0))) := by
    simp only [map_sub]
    exact ((incl.tendsto _).comp limit).sub tendsto_const_nhds
  have hr : Tendsto (fun j => f.hom (X j - X 0)) atTop
      (𝓝 (∑ i, evaluate σ (c i) (v i))) := by
    simp only [telescopes]
    exact tendsto_finset_sum _ fun i _ => ((ct i).tendsto _).comp (hv i)
  rw [tendsto_nhds_unique hl hr]
  exact Submodule.sum_mem _ fun i _ => relation_mem H T σ _ (closed i) _

end Polygon.Motion
