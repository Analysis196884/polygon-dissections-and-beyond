import PolygonHomology.Dissection

/-! Two regression tests. One checks the graph hypothesis on an actual
three-cycle. The other proves non-vanishing on the two-cycle by exhibiting
a character that kills bar boundaries. -/
noncomputable section
open LinearMap
open scoped Classical
namespace Polygon.Examples
open Motion Motion.Graph

section Triangle
variable {G : Type} [Group G] {H : Subgroup G} {T : G}
  {x y z : Vertex H} {a b c : G}

theorem read_triangle (j : Joins T a x y) (k : Joins T b y z)
    (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y) (hb : b ≠ a) :
    Path T x z {b,a} {z,y,x} false := by
  have h : Path T x y {a} {y,x} true :=
    by simpa using (Path.step .start j (by simpa using hy) (by simp))
  exact .step h k (by simp [hz,hzy]) (by simpa using hb)

theorem triangle (j : Joins T a x y) (k : Joins T b y z) (l : Joins T c z x)
    (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y) (hb : b ≠ a) (hc : c ≠ a) (hcb : c ≠ b) :
    HasOdd H T := by
  refine ⟨{c,b,a},{z,y,x},⟨z,by simp⟩,?_⟩
  intro t ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with ht|ht|ht <;> subst t
  · refine ⟨_,b,{a,c},?_,k,by simp [hb,Ne.symm hcb],by ext; simp; tauto⟩
    have h := read_triangle l j (Ne.symm hz) (Ne.symm hzy) hy (Ne.symm hc)
    rwa [show ({z,y,x} : Set (Vertex H)) = {y,x,z} by ext; simp; tauto]
  · refine ⟨_,a,{c,b},?_,j,by simp [Ne.symm hb,Ne.symm hc],by ext; simp; tauto⟩
    have h := read_triangle k l hzy (Ne.symm hy) (Ne.symm hz) hcb
    rwa [show ({z,y,x} : Set (Vertex H)) = {x,z,y} by ext; simp; tauto]
  · exact ⟨_,c,_,read_triangle j k hy hz hzy hb,l,by simp [hc,hcb],rfl⟩

theorem trivial_v_injective : Function.Injective (v (⊥ : Subgroup G)) := by
  intro a b h
  have e : b*a⁻¹ = 1 := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  exact (mul_inv_eq_one.mp e).symm

end Triangle

abbrev C₃ := Multiplicative (ZMod 3)
def t : C₃ := Multiplicative.ofAdd 1

theorem three_odd : HasOdd (⊥ : Subgroup C₃) t := by
  let H : Subgroup C₃ := ⊥
  have j : Joins t 1 (v H 1) (v H t) := Or.inl ⟨rfl,by rw [mul_one]⟩
  have k : Joins t t (v H t) (v H (t*t)) := Or.inl ⟨rfl,rfl⟩
  have l : Joins t (t*t) (v H (t*t)) (v H 1) :=
    Or.inl ⟨rfl,congrArg (v H) (show t*(t*t) = 1 by decide)⟩
  apply triangle j k l
  all_goals first | exact fun h => (by decide : t ≠ 1) (trivial_v_injective h)
                  | exact fun h => (by decide : t*t ≠ 1) (trivial_v_injective h)
                  | exact fun h => (by decide : t*t ≠ t) (trivial_v_injective h)
                  | decide

theorem three_gen : Generated (⊥ : Subgroup C₃) t := by
  let L := Subgroup.closure (insert t ((⊥ : Subgroup C₃) : Set C₃))
  have ht : t ∈ L := Subgroup.subset_closure (Set.mem_insert ..)
  apply top_unique
  intro g _
  have cases3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 1+1 := by decide
  have casesG : g = 1 ∨ g = t ∨ g = t*t := cases3 g.toAdd
  rcases casesG with rfl|rfl|rfl
  · exact L.one_mem
  · exact ht
  · exact L.mul_mem ht ht

theorem three_generation : UnitGeneration (⊥ : Subgroup C₃) t :=
  three_odd.generation three_gen

abbrev C₂ := Multiplicative F₂
def trivial : Action F₂ C₂ F₂ := 1
def read : Bar.Presented trivial →ₗ[F₂] F₂ :=
  Bar.descend trivial (fun g => g.toAdd • LinearMap.id) (by
    intro f g x
    change (f.toAdd+g.toAdd) • x = g.toAdd • x + f.toAdd • x
    rw [add_smul,add_comm])

theorem two_nonzero : ∃ α : Bar.H₁ trivial, α ≠ 0 := by
  let g : C₂ := Multiplicative.ofAdd 1
  have h : Bar.letter trivial g 1 ∈ Bar.Closed trivial := by
    rw [Bar.Closed,mem_ker,Bar.boundary_letter]
    exact sub_self _
  let q : Bar.Closed trivial := ⟨_,h⟩
  refine ⟨(Bar.toClosed trivial).symm q,?_⟩
  intro hz
  rw [_root_.map_eq_zero_iff _ (Bar.toClosed trivial).symm.injective] at hz
  have r : read q.val = 0 := by rw [hz]; exact map_zero _
  change read (Bar.letter trivial g 1) = 0 at r
  rw [read,Bar.descend_letter] at r
  change (1 : F₂) • (1 : F₂) = 0 at r
  rw [one_smul] at r
  exact one_ne_zero r

end Polygon.Examples
