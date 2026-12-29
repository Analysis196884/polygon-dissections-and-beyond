import PolygonHomology.Criterion

/-! A pointwise model of the two layers. Here an admissible prototype is
defined *only* by its integer coverage. The parity fibre, nonnegativity
of borrowed material, and the generation by binary patches are derived. -/
noncomputable section
open LinearMap
open scoped Classical
namespace Polygon.Regions
open Motion Motion.Graph
variable {X G : Type} [Group G] [MulAction G X]
  {H : Subgroup G} [Fintype H] {T : G}

structure Pieces (A : Family ℤ G X) (S : Family F₂ G X) where
  reduce : ∀ f ∈ A.carrier, (fun p => (f p : F₂)) ∈ S.carrier
  binary : ∀ f ∈ S.carrier, (fun p => ((f p).val : ℤ)) ∈ A.carrier
  halves : ∀ f ∈ A.carrier, (fun p => f p / 2) ∈ A.carrier
  finiteValues : ∀ f ∈ A.carrier, ∃ L : Finset ℤ, ∀ p, f p ∈ L
  level : ∀ f ∈ A.carrier, ∀ n : ℤ, n ≠ 0 →
    (fun p => if f p = n then (1 : ℤ) else 0) ∈ A.carrier

namespace Pieces
variable {A : Family ℤ G X} {S : Family F₂ G X} (P : Pieces A S)
def indicator (u : S.carrier) : A.carrier := ⟨_,P.binary u.val u.property⟩
def reduction := modTwo A S P.reduce P.binary P.halves

theorem section_eq (u : S.carrier) : P.reduction.proj (P.indicator u) = u := by
  apply Subtype.ext
  funext p
  change (((u.val p).val : ℤ) : F₂) = u.val p
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

def Patch (a : A.carrier) : Prop := ∀ p, a.val p = 0 ∨ a.val p = 1

theorem binary_indicator (u : S.carrier) : Patch (P.indicator u) := by
  intro p
  change ((u.val p).val : ℤ) = 0 ∨ ((u.val p).val : ℤ) = 1
  have hf : (u.val p).val < 2 := ZMod.val_lt _
  omega

def stock : Stock A.action where
  positive := {
    carrier := {a | ∀ p, 0 ≤ a.val p}
    zero_mem' := fun _ => le_rfl
    add_mem' := by intro a b ha hb p; exact add_nonneg (ha p) (hb p) }
  patches := {a | Patch a}
  allowed := by
    intro a ha p
    rcases ha p with h|h <;> simp [h]
  images := fun g _ h p => h (g⁻¹ • p)
  span := by
    apply top_unique
    intro f _
    obtain ⟨L,hL⟩ := P.finiteValues f.val f.property
    let d (n : ℤ) : A.carrier :=
      if hn : n = 0 then 0 else ⟨_,P.level f.val f.property n hn⟩
    have hd (n : ℤ) : Patch (d n) := by
      intro p
      by_cases h : n = 0
      · simp [d,h]
      · simp only [d,dif_neg h]; split <;> simp
    have hsum : (∑ n ∈ L, n • d n) = f := by
      apply Subtype.ext
      funext p
      let read : A.carrier →ₗ[ℤ] ℤ := (LinearMap.proj p).comp A.carrier.subtype
      change read (∑ n ∈ L, n • d n) = f.val p
      rw [map_sum,Finset.sum_eq_single_of_mem (f.val p) (hL p)]
      · rw [map_zsmul]
        change f.val p • (d (f.val p)).val p = f.val p
        by_cases h : f.val p = 0 <;> simp [d,h]
      · intro n _ hn
        rw [map_zsmul]
        change n • (d n).val p = 0
        by_cases h : n = 0 <;> simp [d,h,Ne.symm hn]
    rw [← hsum]
    exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ n (Submodule.subset_span (hd n))

theorem red_cover (H : Subgroup G) [Fintype H] (T : G) (f : S.carrier) :
    P.reduction.proj (fullCover H T A.action (P.indicator f)) =
      S.unfoldH H (S.action T f - f) := by
  simp only [fullCover,Family.unfoldH,LinearMap.sum_apply,LinearMap.add_apply,
    comp_apply,map_sum,map_add,P.reduction.commute,P.section_eq,xor_sub,Finset.sum_add_distrib]

def model (T : G) {W : Set X} (rep : Transversal H W)
    (closed : ∀ f ∈ S.carrier, restrict W f ∈ S.carrier) (b : S.carrier) :
    Model H T A.action S.action where
  modTwo := P.reduction
  indicator := P.indicator
  section_eq := P.section_eq
  patch := Patch
  packed r e U := ∀ p, r.val p + (copies A.action U e).val p ≤ 1
  target := incidence H T S.action b
  genuine u := fullCover H T A.action (P.indicator u) =
    fullCover H T A.action (P.indicator b)
  parity := by
    intro u hu
    have h := congrArg P.reduction.proj hu
    rw [red_cover,red_cover] at h
    apply (Submodule.Quotient.eq (diff H S.action)).mpr
    rw [← S.norm_ker rep closed,mem_ker,map_sub]
    exact sub_eq_zero.mpr h

variable {W : Set X} (rep : Transversal H W)
    (closed : ∀ f ∈ S.carrier, restrict W f ∈ S.carrier)
    (b : S.carrier)

theorem exact (T : G) : (P.model T rep closed b).Exact := by
  intro x y hx hy
  exact Eq.trans hx (Eq.symm hy)

theorem main (closedInt : ∀ f ∈ A.carrier, restrict W f ∈ A.carrier)
    (gen : Generated H T) (odd : HasOdd H T)
    (x y : (P.model T rep closed b).problem.Sol) :
    let D := P.model T rep closed b
    let Δ := (S.hOne T gen rep closed) (D.problem.delta x y)
    (D.problem.reachable x y → P.indicator x - P.indicator y ∈ formal H T A.action) ∧
    (P.indicator x - P.indicator y ∈ formal H T A.action ↔ Δ = 0) ∧
    ((P.stock.rules H T).stable (P.indicator x) (P.indicator y) ↔ Δ = 0) := by
  let D := P.model T rep closed b
  have hcov : D.Exact := P.exact rep closed b T
  have t := D.theorem_4_2_2 hcov gen odd (A.cut rep closedInt) (no_two_torsion A) x y
  have v := D.stable_delta hcov gen odd (A.cut rep closedInt) (no_two_torsion A)
    P.stock x y (P.stock.allowed _ (P.binary_indicator x))
  have e : (S.hOne T gen rep closed) (D.problem.delta x y) = 0 ↔ D.problem.delta x y = 0 :=
    _root_.map_eq_zero_iff _ (S.hOne T gen rep closed).injective
  exact ⟨t.1,t.2.trans e.symm,v.trans e.symm⟩

end Pieces
end Polygon.Regions
