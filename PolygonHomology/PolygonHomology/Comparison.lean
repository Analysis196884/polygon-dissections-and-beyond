import PolygonHomology.Motion

/-! Direct comparison. No Tor or exactness axioms are needed. A cut is the
linear operation of restricting coefficients to an H fundamental region. -/
noncomputable section
open LinearMap Finsupp
namespace Polygon.Motion
variable {k G M : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  (H : Subgroup G) (T : G) (ρ : Action k G M)

/-- The submodule killed when passing to H-coinvariants. -/
def diff : Submodule k M :=
  Submodule.span k {y | ∃ (h : H) (x : M), y = ρ h.val x - x}

def incidence : M →ₗ[k] (M ⧸ diff H ρ) :=
  (diff H ρ).mkQ.comp (ρ T - LinearMap.id)

abbrev Z := LinearMap.ker (incidence H T ρ)
abbrev ExchangeH₁ := Z H T ρ ⧸ (B H T ρ).comap (Z H T ρ).subtype

theorem mem_Z_iff (x : M) : x ∈ Z H T ρ ↔ ρ T x - x ∈ diff H ρ :=
  Submodule.Quotient.mk_eq_zero _

variable [Fintype H]

structure Cut where
  take : M →ₗ[k] M
  partition : ∀ x, ∑ h : H, ρ h.val (take (ρ h.val⁻¹ x)) = x

variable {H ρ} (C : Cut H ρ)
namespace Cut

/-- A contracting operator on H-letters. -/
def P : M →ₗ[k] Bar.Presented ρ :=
  ∑ h : H, (Bar.letter ρ h.val).comp (C.take.comp (ρ h.val⁻¹))

theorem P_apply (x : M) :
    C.P x = ∑ h : H, Bar.letter ρ h.val (C.take (ρ h.val⁻¹ x)) := by
  simp only [P, LinearMap.sum_apply, comp_apply]

theorem P_act (s : H) (x : M) :
    C.P (ρ s.val x) = C.P x + Bar.letter ρ s.val x := by
  rw [P_apply, P_apply]
  conv_rhs =>
    rhs
    rw [← C.partition x]
  rw [map_sum, ← Finset.sum_add_distrib]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun h => ?_)
  have he : ρ (s.val * h.val)⁻¹ (ρ s.val x) = ρ h.val⁻¹ x := by
    rw [← act_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  change _ = Bar.letter ρ (s.val * h.val) (C.take (ρ (s.val * h.val)⁻¹ (ρ s.val x)))
  rw [he, Bar.letter_mul]

theorem backward_P (gen : Generated H T) (x : M) :
    backward H T ρ gen (C.P x) = 0 := by
  simp only [P_apply, map_sum, backward_H, Finset.sum_const_zero]

/-- Replace an endpoint by its fundamental-domain representative. -/
def fold : M →ₗ[k] M := LinearMap.id - (Bar.boundary ρ).comp C.P

theorem fold_apply (x : M) : C.fold x = x - Bar.boundary ρ (C.P x) := rfl

theorem fold_sum (x : M) : C.fold x = ∑ h : H, C.take (ρ h.val⁻¹ x) := by
  rw [fold_apply, P_apply, map_sum]
  simp only [Bar.boundary_letter, Finset.sum_sub_distrib, C.partition]
  abel

theorem fold_act (h : H) (x : M) : C.fold (ρ h.val x) = C.fold x := by
  rw [fold_apply, P_act, map_add, Bar.boundary_letter, fold_apply]
  abel

theorem fold_kernel : LinearMap.ker C.fold = diff H ρ := by
  apply le_antisymm
  · intro x hx
    have e : x = Bar.boundary ρ (C.P x) := sub_eq_zero.mp hx
    rw [e, P_apply, map_sum]
    refine Submodule.sum_mem _ fun h _ => ?_
    rw [Bar.boundary_letter]
    exact Submodule.subset_span ⟨h,_,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨h,x,rfl⟩
    rw [SetLike.mem_coe, mem_ker, map_sub, fold_act, sub_self]

def J (g : G) : M →ₗ[k] Bar.Presented ρ :=
  Bar.letter ρ g - C.P.comp (ρ g) + C.P

theorem J_apply (g : G) (x : M) :
    C.J g x = Bar.letter ρ g x - C.P (ρ g x) + C.P x := rfl

theorem J_mul (f g : G) (x : M) :
    C.J (f*g) x = C.J g x + C.J f (ρ g x) := by
  simp only [J_apply, Bar.letter_mul, act_mul]
  abel

@[simp] theorem J_one (x : M) : C.J 1 x = 0 := by
  simp [J_apply]

@[simp] theorem J_H (h : H) (x : M) : C.J h.val x = 0 := by
  rw [J_apply, P_act]
  abel

theorem boundary_J (g : G) (x : M) :
    Bar.boundary ρ (C.J g x) = C.fold (ρ g x - x) := by
  rw [J_apply, map_add, map_sub, Bar.boundary_letter, fold_apply, map_sub, map_sub]
  abel

theorem J_closed (x : M) : C.J T x ∈ Bar.Closed ρ ↔ x ∈ Z H T ρ := by
  rw [mem_Z_iff, ← C.fold_kernel, mem_ker, boundary_J, mem_ker]

/-- J(g) depends only on the right coset H g. -/
def potential : Vertex H → (M →ₗ[k] Bar.Presented ρ) :=
  Quotient.lift C.J (by
    intro a b h
    let u : H := ⟨b*a⁻¹, QuotientGroup.rightRel_apply.mp h⟩
    have hu : u.val * a = b := by simp [u]
    apply LinearMap.ext
    intro x
    conv_rhs => rw [← hu, J_mul, J_H, add_zero])

theorem potential_apply (x : M) (g : G) : C.potential (v H g) x = C.J g x := rfl

/-- Discrete integration by parts for every finite edge chain, not just loops. -/
theorem telescoping (x : M) (c : G →₀ k) :
    C.J T (evaluate ρ c x) =
    linearCombination k (fun u => C.potential u x) (d H T k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single a b =>
    simp only [evaluate_single, d_single, map_smul, map_sub, point, linearCombination_single,
      one_smul, potential_apply, J_mul, add_sub_cancel_left]

theorem J_path (x : M) {c : G →₀ k} {g : G} (hc : IsPath H T g c) :
    C.J T (evaluate ρ c x) = C.J g x := by
  rw [telescoping, hc]
  simp only [point, map_sub, linearCombination_single, one_smul, potential_apply, J_one, sub_zero]

theorem B_le_kernel : B H T ρ ≤ LinearMap.ker (C.J T) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c,x,hc,rfl⟩
  rw [SetLike.mem_coe, mem_ker, telescoping, hc, map_zero]

include C in
theorem B_le_Z : B H T ρ ≤ Z H T ρ := by
  intro x hx
  apply (C.J_closed T x).mp
  rw [show C.J T x = 0 from C.B_le_kernel T hx]
  exact Submodule.zero_mem _

def forward : ModB H T ρ →ₗ[k] Bar.Presented ρ :=
  (B H T ρ).liftQ (C.J T) (C.B_le_kernel T)

theorem forward_mk (x : M) : C.forward T ((B H T ρ).mkQ x) = C.J T x := rfl

theorem backward_J (gen : Generated H T) (x : M) :
    backward H T ρ gen (C.J T x) = (B H T ρ).mkQ x := by
  rw [J_apply, map_add, map_sub, backward_T, backward_P, backward_P, sub_zero, add_zero]

theorem kernel_J (gen : Generated H T) : LinearMap.ker (C.J T) = B H T ρ := by
  refine le_antisymm ?_ (C.B_le_kernel T)
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← Submodule.mkQ_apply, ← C.backward_J T gen x, show C.J T x = 0 from hx, map_zero]

theorem forward_backward (gen : Generated H T) (q : Bar.Presented ρ) :
    C.forward T (backward H T ρ gen q) = q - C.P (Bar.boundary ρ q) := by
  suffices h : (C.forward T).comp (backward H T ρ gen) =
      LinearMap.id - C.P.comp (Bar.boundary ρ) from LinearMap.congr_fun h q
  apply Bar.letter_ext
  intro g x
  simp only [comp_apply, backward, Bar.descend_letter, integrate, forward_mk,
    LinearMap.sub_apply, id_apply, Bar.boundary_letter]
  rw [J_path T C x (path_spec H T gen g), J_apply, map_sub]
  abel

def onCycles : Z H T ρ →ₗ[k] Bar.Closed ρ :=
  ((C.J T).comp (Z H T ρ).subtype).codRestrict _ fun x => (C.J_closed T x).mpr x.property

theorem onCycles_surjective (gen : Generated H T) : Function.Surjective (C.onCycles T) := by
  rintro ⟨q,hq⟩
  obtain ⟨x,hx⟩ := (B H T ρ).mkQ_surjective (backward H T ρ gen q)
  have h : C.J T x = q := by
    rw [← forward_mk, hx, forward_backward, show Bar.boundary ρ q = 0 from hq, map_zero, sub_zero]
  refine ⟨⟨x, (C.J_closed T x).mp (h.symm ▸ hq)⟩, ?_⟩
  exact Subtype.ext h

/-- Theorem 4.1.4 as a linear equivalence of actual chain quotients. -/
def comparison (gen : Generated H T) : ExchangeH₁ H T ρ ≃ₗ[k] Bar.H₁ ρ := by
  have hker : LinearMap.ker (C.onCycles T) = (B H T ρ).comap (Z H T ρ).subtype := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    change C.J T x.val = 0 ↔ x.val ∈ B H T ρ
    rw [← C.kernel_J T gen, LinearMap.mem_ker]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((LinearMap.quotKerEquivOfSurjective (C.onCycles T) (C.onCycles_surjective T gen)).trans
    (Bar.toClosed ρ).symm)

end Cut
end Polygon.Motion
