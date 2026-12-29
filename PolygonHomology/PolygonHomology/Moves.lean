import PolygonHomology.Integer

/-! A finite table is tested by expansion at each group element, with
multiplicities. This is stronger than comparing areas or unlabelled images. -/
noncomputable section
open LinearMap Finsupp
open scoped Classical
namespace Polygon.Motion
open Integer
variable {G M N : Type} [Group G] [AddCommGroup N] [AddCommGroup M] [Module F₂ M]
  (H : Subgroup G) (T : G)

def mask (A : Finset G) : G →₀ ℤ := ∑ a ∈ A, Finsupp.single a 1

variable [Fintype H]

def times (g a : G) : ℤ := ∑ h : H, if h.val * a = g then (1 : ℤ) else 0

theorem times_eq (g a : G) : times H g a = point H ℤ a (v H g) := by
  classical
  unfold times point
  by_cases he : v H a = v H g
  · let u : H := ⟨g*a⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact he)⟩
    have hu : u.val * a = g := by simp [u]
    rw [Fintype.sum_eq_single u, if_pos hu, he, Finsupp.single_eq_same]
    intro j hj
    exact if_neg (fun h => hj (Subtype.ext (mul_right_cancel (h.trans hu.symm))))
  · rw [Finsupp.single_eq_of_ne he]
    exact Finset.sum_eq_zero fun h _ => if_neg (by
      intro ha
      exact he ((v_hmul H h a).symm.trans (congrArg (v H) ha)))

/-- Number of ways to write g = h a or g = h T a. -/
def multiplicity (A : Finset G) (g : G) : ℤ :=
  ∑ a ∈ A, (times H g (T*a) + times H g a)

def Balanced (A D : Finset G) := ∀ g, multiplicity H T A g = multiplicity H T D g

theorem count_eq (A : Finset G) (g : G) :
    multiplicity H T A g = plus H T (mask A) (v H g) := by
  unfold multiplicity mask
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [times_eq, plus_single, one_smul, Finsupp.add_apply]

theorem balanced_iff (A D : Finset G) :
    Balanced H T A D ↔ plus H T (mask A - mask D) = 0 := by
  rw [map_sub, sub_eq_zero]
  constructor
  · intro h
    ext i
    induction i using Quotient.inductionOn with
    | _ g => simpa only [count_eq] using h g
  · intro h g
    rw [count_eq,count_eq,h]

variable (σ : Action ℤ G N)
def copies (A : Finset G) (e : N) := ∑ g ∈ A, σ g e

theorem eval_mask (A : Finset G) (e : N) : evaluate σ (mask A) e = copies σ A e := by
  simp only [mask,map_sum,LinearMap.sum_apply,evaluate_single,one_smul,copies]

def formal : Submodule ℤ N :=
  Submodule.span ℤ {z | ∃ (A D : Finset G) (e : N), Disjoint A D ∧ Balanced H T A D ∧
    z = copies σ A e - copies σ D e}

theorem formal_le : formal H T σ ≤ relations H T σ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,D,e,_,h,rfl⟩
  simpa only [map_sub,LinearMap.sub_apply,eval_mask] using
    rel H T σ ((balanced_iff H T _ _).mp h) e

/-- Graph-theoretic input for the general odd-circle theorem. -/
def UnitGeneration : Prop :=
  LinearMap.ker (plus H T) ≤
    Submodule.span ℤ {c | ∃ A D, Disjoint A D ∧ Balanced H T A D ∧ c = mask A - mask D}

theorem formal_eq (ug : UnitGeneration H T) : formal H T σ = relations H T σ := by
  refine le_antisymm (formal_le H T σ) (Submodule.span_le.mpr ?_)
  rintro _ ⟨c,e,hc,rfl⟩
  change evaluate σ c e ∈ formal H T σ
  have aux : ∀ z ∈ Submodule.span ℤ {z | ∃ A D, Disjoint A D ∧ Balanced H T A D ∧
      z = mask A - mask D}, evaluate σ z e ∈ formal H T σ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨A,D,hd,hb,rfl⟩ := ha
      rw [map_sub, LinearMap.sub_apply,eval_mask,eval_mask]
      exact Submodule.subset_span ⟨A,D,e,hd,hb,rfl⟩
    | zero => simp
    | add a b _ _ ia ib =>
      rw [map_add,LinearMap.add_apply]
      exact (formal H T σ).add_mem ia ib
    | smul z a _ ia =>
      rw [map_zsmul,LinearMap.smul_apply]
      exact (formal H T σ).smul_mem _ ia
  exact aux c (ug hc)

variable {σ} {ρ : Action F₂ G M}
theorem formal_iff (ug : UnitGeneration H T) (o : OddWitness H T) (r : Reduction σ ρ)
    (C : Cut H σ) (tf : ∀ z : N, z + z = 0 → z = 0)
    {x y : N} (h : coverage H T σ x = coverage H T σ y) :
    x-y ∈ formal H T σ ↔ r.proj x - r.proj y ∈ B H T ρ := by
  rw [formal_eq H T σ ug, ← map_sub]
  exact o.integral_iff r C tf (by rw [map_sub,h,sub_self])

/-- The model separates the integer indicator lift from its parity class.
The two predicates allow any stronger packing and regularity restrictions. -/
structure Model (σ : Action ℤ G N) (ρ : Action F₂ G M) where
  modTwo : Reduction σ ρ
  indicator : M → N
  section_eq : ∀ x, modTwo.proj (indicator x) = x
  patch : N → Prop
  packed : N → N → Finset G → Prop
  target : M ⧸ diff H ρ
  genuine : M → Prop
  parity : ∀ x, genuine x → incidence H T ρ x = target

namespace Model
variable {H T} (D : Model H T σ ρ)

/-- The background r is left untouched. 'packed r e S' means that its
support and all copies of e indexed by S are pairwise disjoint. -/
def step (x y : M) : Prop :=
  ∃ (A B : Finset G) (e r : N), D.patch e ∧ D.patch r ∧ Disjoint A B ∧
    Balanced H T A B ∧ D.packed r e (A ∪ B) ∧
    D.indicator x = r + copies σ A e ∧ D.indicator y = r + copies σ B e

theorem step_symm : Symmetric D.step := by
  rintro x y ⟨A,B,e,r,he,hr,hd,hb,hp,hx,hy⟩
  exact ⟨B,A,e,r,he,hr,hd.symm,fun g => (hb g).symm, by rwa [Finset.union_comm],hy,hx⟩

theorem step_formal {x y : M} (s : D.step x y) :
    D.indicator y - D.indicator x ∈ formal H T σ := by
  obtain ⟨A,B,e,r,_,_,hd,hb,_,hx,hy⟩ := s
  rw [hy,hx,add_sub_add_left_eq_sub]
  exact Submodule.subset_span ⟨B,A,e,hd.symm,fun g => (hb g).symm,rfl⟩

def problem : Problem H T ρ where
  target := D.target
  genuine := D.genuine
  exact := D.parity
  step := D.step
  reversible := D.step_symm
  sound := by
    intro x y _ _ h
    simpa only [map_sub, D.section_eq] using
      red_rel H T D.modTwo (formal_le H T σ (D.step_formal h))

theorem reach_formal {x y : D.problem.Sol} (h : D.problem.reachable x y) :
    D.indicator y - D.indicator x ∈ formal H T σ := by
  induction h with
  | refl => simp
  | tail _ hs ih =>
    simpa only [sub_add_sub_cancel] using (formal H T σ).add_mem (D.step_formal hs) ih

/-- Once the geometric repair is proved, square-free generation of the
*whole graph kernel* is not needed to classify genuine solutions. -/
theorem trichotomy (R : D.problem.Repair) (C : Cut H ρ) (x y : D.problem.Sol) :
    (D.problem.reachable x y ↔ D.indicator x - D.indicator y ∈ formal H T σ) ∧
    (D.indicator x - D.indicator y ∈ formal H T σ ↔ D.problem.delta x y = 0) := by
  have a : D.problem.reachable x y → D.indicator x - D.indicator y ∈ formal H T σ :=
    fun h => D.reach_formal (D.problem.reach_symm h)
  have b : D.indicator x - D.indicator y ∈ formal H T σ → D.problem.delta x y = 0 := by
    intro h
    apply (D.problem.delta_zero x y).mpr
    simpa only [map_sub,D.section_eq] using red_rel H T D.modTwo (formal_le H T σ h)
  have c := (R.finite_iff C x y).mpr
  exact ⟨⟨a,c ∘ b⟩,⟨b,a ∘ c⟩⟩

end Model
end Polygon.Motion
