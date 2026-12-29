import PolygonHomology.OddGraph
import PolygonHomology.Local
import PolygonHomology.Stable
import PolygonHomology.Regions

/-! Theorem 4.2.2 in one statement, with the integer coverage on the
original space and a concrete reversible rule for borrowing copies. -/
noncomputable section
open LinearMap
open scoped Classical
namespace Polygon.Motion
open Integer Graph
variable {G M N : Type} [Group G] [AddCommGroup N] [AddCommGroup M] [Module F₂ M]
  {H : Subgroup G} [Fintype H] {T : G} {σ : Action ℤ G N} {ρ : Action F₂ G M}

theorem Cut.fold_full (C : Cut H σ) (T : G) (x : N) :
    C.fold (σ T x + x) = C.take (fullCover H T σ x) := by
  rw [C.fold_sum,← map_sum]
  apply congrArg C.take
  simp only [fullCover,LinearMap.sum_apply,LinearMap.add_apply,comp_apply,map_add]
  exact Fintype.sum_equiv (Equiv.inv H) _ _ (fun h => by simp)

theorem Cut.equal_coverage (C : Cut H σ) {x y : N}
    (h : fullCover H T σ x = fullCover H T σ y) :
    coverage H T σ x = coverage H T σ y := by
  apply (Submodule.Quotient.eq (diff H σ)).mpr
  rw [← C.fold_kernel,mem_ker,map_sub]
  change C.fold (σ T x + x) - C.fold (σ T y + y) = 0
  rw [C.fold_full,C.fold_full,h,sub_self]

/-- Allowed root patches span the integer coefficient space. -/
structure Stock (σ : Action ℤ G N) where
  positive : AddSubmonoid N
  patches : Set N
  allowed : ∀ x ∈ patches, x ∈ positive
  images : ∀ g x, x ∈ positive → σ g x ∈ positive
  span : Submodule.span ℤ patches = ⊤

namespace Stock
variable (P : Stock σ)

theorem copies_pos (A : Finset G) {e : N} (he : e ∈ P.patches) :
    copies σ A e ∈ P.positive :=
  P.positive.sum_mem fun a _ => P.images a e (P.allowed e he)

def rules (H : Subgroup G) [Fintype H] (T : G) : Stable.Rules N where
  pos := P.positive
  move x y := ∃ (A D : Finset G) (e : N), e ∈ P.patches ∧ Disjoint A D ∧
    Balanced H T A D ∧ x = copies σ A e ∧ y = copies σ D e
  valid := by
    rintro _ _ ⟨A,D,e,he,_,_,rfl,rfl⟩
    exact ⟨P.copies_pos A he,P.copies_pos D he⟩
  rev := by
    rintro _ _ ⟨A,D,e,he,hd,hb,rfl,rfl⟩
    exact ⟨D,A,e,he,hd.symm,fun g => (hb g).symm,rfl,rfl⟩

theorem formal_eq (H : Subgroup G) [Fintype H] (T : G) :
    (P.rules H T).formal = formal H T σ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,_,⟨A,D,e,_,hd,hb,rfl,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨D,A,e,hd.symm,fun g => (hb g).symm,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨A,D,e,hd,hb,rfl⟩
    let L := evaluate σ (mask A - mask D)
    have hl (x : N) : L x = copies σ A x - copies σ D x := by
      simp only [L,map_sub,LinearMap.sub_apply,eval_mask]
    have hs : Submodule.span ℤ P.patches ≤ (P.rules H T).formal.comap L := by
      apply Submodule.span_le.mpr
      intro a ha
      rw [SetLike.mem_coe,Submodule.mem_comap,hl]
      exact Submodule.subset_span ⟨_,_,⟨D,A,a,ha,hd.symm,fun g => (hb g).symm,rfl,rfl⟩,rfl⟩
    rw [SetLike.mem_coe, ← hl]
    exact hs (show e ∈ Submodule.span ℤ P.patches by rw [P.span]; trivial)

theorem stable_table (H : Subgroup G) [Fintype H] (T : G) {x y : N}
    (hx : x ∈ P.positive) :
    (P.rules H T).stable x y ↔ x-y ∈ formal H T σ := by
  rw [(P.rules H T).stable_iff hx,P.formal_eq,← neg_sub x y,Submodule.neg_mem_iff]
end Stock

namespace Model
variable (D : Model H T σ ρ)

/-- The three implications in the original statement. No retraction or
geometric realizability of arbitrary cycles is required here. -/
theorem theorem_4_2_2 (cov : D.Exact) (gen : Generated H T) (odd : HasOdd H T)
    (C : Cut H σ) (tf : ∀ z : N, z + z = 0 → z = 0) (x y : D.problem.Sol) :
    (D.problem.reachable x y → D.indicator x - D.indicator y ∈ formal H T σ) ∧
    (D.indicator x - D.indicator y ∈ formal H T σ ↔ D.problem.delta x y = 0) := by
  refine ⟨fun h => D.reach_formal (D.problem.reach_symm h),?_⟩
  have h := C.equal_coverage (cov _ _ x.property y.property)
  rw [odd.formal_criterion gen D.modTwo C tf h,D.section_eq,D.section_eq,D.problem.delta_zero]

theorem stable_delta (cov : D.Exact) (gen : Generated H T) (odd : HasOdd H T)
    (C : Cut H σ) (tf : ∀ z : N, z + z = 0 → z = 0) (P : Stock σ)
    (x y : D.problem.Sol) (hx : D.indicator x ∈ P.positive) :
    (P.rules H T).stable (D.indicator x) (D.indicator y) ↔ D.problem.delta x y = 0 :=
  (P.stable_table H T hx).trans (D.theorem_4_2_2 cov gen odd C tf x y).2

end Model
end Polygon.Motion
