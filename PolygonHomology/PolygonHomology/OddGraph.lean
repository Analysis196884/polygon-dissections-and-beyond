import PolygonHomology.Elimination

/-! One simple odd circuit suffices. Right multiplication supplies a circuit
through each labelled edge. Subgroup closure gives the connectedness needed
to absorb any finite support by successively adjoining intersecting circuits. -/
noncomputable section
open LinearMap Finsupp
open scoped Classical
namespace Polygon.Motion.Graph
open Integer
variable {G : Type} [Group G] {H : Subgroup G} {T : G}
  {x y z : Vertex H} {E : Set G} {S : Set (Vertex H)} {e : G}

theorem right_inj (H : Subgroup G) (r : G) : Function.Injective (right H r) := by
  apply Function.LeftInverse.injective (g := right H r⁻¹)
  intro a
  induction a using Quotient.inductionOn with
  | _ g =>
    change v H (g*r*r⁻¹) = v H g
    rw [mul_inv_cancel_right]

theorem Joins.right_mul (h : Joins T e x y) (r : G) :
    Joins T (e*r) (right H r x) (right H r y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,by rw [← mul_assoc]; rfl⟩
  · exact Or.inr ⟨rfl,by rw [← mul_assoc]; rfl⟩

theorem Path.right_mul {b} (p : Path T x y E S b) (r : G) :
    Path T (right H r x) (right H r y) ((· * r) '' E) ((right H r) '' S) b := by
  induction p with
  | start => rw [Set.image_empty,Set.image_singleton]; exact .start
  | step _ j fv fe ih =>
    rw [Set.image_insert_eq, Set.image_insert_eq]
    refine .step ih (j.right_mul r) ?_ ?_
    · rintro ⟨u,hu,he⟩
      exact fv (right_inj H r he ▸ hu)
    · rintro ⟨u,hu,he⟩
      exact fe (mul_right_cancel he ▸ hu)

theorem Circuit.right_mul (p : Circuit T E S) (r : G) :
    Circuit T ((· * r) '' E) ((right H r) '' S) := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,f,A,q,j,fresh,rfl⟩ := p a ha
  refine ⟨_,_,_,q.right_mul r,j.right_mul r,?_,Set.image_insert_eq⟩
  rintro ⟨u,hu,he⟩
  exact fresh (mul_right_cancel he ▸ hu)

def HasOdd (H : Subgroup G) (T : G) : Prop :=
  ∃ (E : Set G) (S : Set (Vertex H)), S.Nonempty ∧ Circuit T E S

variable (odd : HasOdd H T)
include odd

theorem HasOdd.through (g : G) :
    ∃ (A : Set G) (V : Set (Vertex H)), Circuit T A V ∧ g ∈ A ∧ v H g ∈ V ∧ v H (T*g) ∈ V := by
  obtain ⟨E,S,⟨x,hx⟩,p⟩ := odd
  obtain ⟨_,e,A,_,_,_,he⟩ := p x hx
  let r := e⁻¹ * g
  have h : g ∈ (· * r) '' E :=
    ⟨e,by rw [he]; exact Set.mem_insert ..,by simp [r]⟩
  have q := p.right_mul r
  have good := q.good (Set.mem_image_of_mem _ hx)
  exact ⟨_,_,q,h,good.ends g h⟩

def HasOdd.witness : OddWitness H T := by
  let w := odd.through 1
  have ex : ∃ c, plus H T c = point H ℤ 1 + point H ℤ 1 := by
    obtain ⟨A,V,p,_,h,_⟩ := w
    obtain ⟨c,_,hc⟩ := p.double h
    exact ⟨c,hc⟩
  exact ⟨Classical.choose ex,Classical.choose_spec ex⟩

def Grow (T : G) (x y : Vertex H) :=
  ∀ ⦃E S⦄, Good T E S → x ∈ S →
    ∃ A V, Good T A V ∧ E ⊆ A ∧ S ⊆ V ∧ y ∈ V

omit odd in
theorem Grow.refl (T : G) (x : Vertex H) : Grow T x x :=
  fun _ _ h hx => ⟨_,_,h,Set.Subset.rfl,Set.Subset.rfl,hx⟩

omit odd in
theorem Grow.trans (h : Grow T x y) (k : Grow T y z) : Grow T x z := by
  intro E S good hx
  obtain ⟨A,V,ga,he,hs,hy⟩ := h good hx
  obtain ⟨B,W,gb,ha,hv,hz⟩ := k ga hy
  exact ⟨B,W,gb,he.trans ha,hs.trans hv,hz⟩

theorem HasOdd.crossing (r : G) :
    Grow T (v H r) (v H (T*r)) ∧ Grow T (v H (T*r)) (v H r) := by
  obtain ⟨A,V,p,_,hs,ht⟩ := odd.through r
  exact ⟨fun _ _ h hx => ⟨_,_,h.join p hx hs,Set.subset_union_left,Set.subset_union_left,Or.inr ht⟩,
         fun _ _ h hx => ⟨_,_,h.join p hx ht,Set.subset_union_left,Set.subset_union_left,Or.inr hs⟩⟩

theorem HasOdd.connected (gen : Generated H T) (g : G) :
    ∀ r : G, Grow T (v H r) (v H (g*r)) ∧ Grow T (v H (g*r)) (v H r) := by
  have hg : g ∈ Subgroup.closure (insert T (H : Set G)) := by
    rw [show Subgroup.closure _ = ⊤ from gen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact odd.crossing
    · intro r
      have h : v H (a*r) = v H r := v_hmul H ⟨a,ha⟩ r
      rw [h]
      exact ⟨Grow.refl T _, Grow.refl T _⟩
  | one =>
    intro r; rw [one_mul]; exact ⟨Grow.refl T _, Grow.refl T _⟩
  | mul a b _ _ ia ib =>
    intro r
    rw [mul_assoc]
    exact ⟨Grow.trans (ib r).1 (ia (b*r)).1,Grow.trans (ia (b*r)).2 (ib r).2⟩
  | inv a _ ia =>
    intro r
    have h := ia (a⁻¹*r)
    rw [mul_inv_cancel_left] at h
    exact h.symm

theorem HasOdd.absorb (gen : Generated H T) (F : Finset G) :
    ∃ E S, Good T E S ∧ v H 1 ∈ S ∧ (F : Set G) ⊆ E := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨A,V,p,_,h,_⟩ := odd.through 1
    exact ⟨A,V,p.good h,h,by simp⟩
  | @insert g F _ ih =>
    obtain ⟨E,S,h,hs,hf⟩ := ih
    have k := (odd.connected gen g 1).1
    rw [mul_one] at k
    obtain ⟨A,V,good,he,hv,ha⟩ := k h hs
    obtain ⟨B,W,q,hb,hw,_⟩ := odd.through g
    refine ⟨_,_,good.join q ha hw,Or.inl (hv hs),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hb
    · exact Or.inl (he (hf hi))

theorem HasOdd.generation [Fintype H] (gen : Generated H T) : UnitGeneration H T := by
  intro c hc
  obtain ⟨E,S,good,_,he⟩ := odd.absorb gen c.support
  have hh := good.safe c (fun g hg => by
    by_contra hn; exact hg (he (Finsupp.mem_support_iff.mpr hn))) hc
  have incl : units H T ≤ Submodule.span ℤ {c | ∃ A D, Disjoint A D ∧
      Balanced H T A D ∧ c = mask A - mask D} := by
    apply Submodule.span_le.mpr
    intro z hz
    exact Submodule.subset_span (sets hz.1 hz.2)
  exact incl hh

variable {N M : Type} [AddCommGroup N] [AddCommGroup M] [Module F₂ M]
  {σ : Action ℤ G N} {ρ : Action F₂ G M} [Fintype H]

/-- No separate graph generation hypothesis. -/
theorem HasOdd.formal_criterion (gen : Generated H T) (r : Reduction σ ρ)
    (C : Cut H σ) (tf : ∀ z : N, z + z = 0 → z = 0)
    {a b : N} (h : coverage H T σ a = coverage H T σ b) :
    a-b ∈ formal H T σ ↔ r.proj a - r.proj b ∈ B H T ρ :=
  formal_iff H T (odd.generation gen) odd.witness r C tf h

end Polygon.Motion.Graph
