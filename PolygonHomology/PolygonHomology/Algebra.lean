import PolygonHomology.Dissection

/-! Construct all coefficient data from a ring of sets. Sets need not
contain the whole space. In particular all regions can be bounded, and
the fundamental region itself need not belong to the ring. -/
noncomputable section
open LinearMap
open scoped Classical
namespace Polygon.Regions
open Motion
variable {X G k l : Type} [Group G] [MulAction G X] [CommRing k] [CommRing l]

structure RingOfSets (G X : Type) [Group G] [MulAction G X] where
  ok : Set X → Prop
  empty : ok ∅
  union : ∀ {U V}, ok U → ok V → ok (U ∪ V)
  diff : ∀ {U V}, ok U → ok V → ok (U \ V)
  move : ∀ (g : G) {U}, ok U → ok {p | g⁻¹ • p ∈ U}

namespace RingOfSets
variable (R : RingOfSets G X)

theorem finiteUnion {I : Type} (s : Finset I) (f : I → Set X)
    (h : ∀ i, R.ok (f i)) : R.ok {p | ∃ i ∈ s, p ∈ f i} := by
  induction s using Finset.induction_on with
  | empty => simpa using R.empty
  | @insert a s _ ih =>
    have e : {p | ∃ i ∈ insert a s, p ∈ f i} = f a ∪ {p | ∃ i ∈ s, p ∈ f i} := by
      ext p
      simp only [Set.mem_setOf_eq,Finset.mem_insert,Set.mem_union]
      constructor
      · rintro ⟨i,rfl|hi,hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨i,hi,hp⟩
      · rintro (hp|⟨i,hi,hp⟩)
        · exact ⟨a,Or.inl rfl,hp⟩
        · exact ⟨i,Or.inr hi,hp⟩
    rw [e]; exact R.union (h a) ih

structure Simple (f : X → k) : Prop where
  support : ∃ U, R.ok U ∧ ∀ p, p ∉ U → f p = 0
  finite : ∃ L : Finset k, ∀ p, f p ∈ L
  slice : ∀ U, R.ok U → ∀ a, R.ok {p | p ∈ U ∧ f p = a}

variable {R} {f g : X → k}

theorem Simple.map (hf : R.Simple f) (φ : k → l) (zero : φ 0 = 0) :
    R.Simple (fun p => φ (f p)) := by
  obtain ⟨U,hu,hf0⟩ := hf.support
  obtain ⟨L,hl⟩ := hf.finite
  refine ⟨⟨U,hu,fun p hp => by rw [hf0 p hp,zero]⟩,
    ⟨L.image φ,fun p => Finset.mem_image_of_mem φ (hl p)⟩,?_⟩
  intro V hv b
  have h := R.finiteUnion (L.filter (fun a => φ a = b))
    (fun a => {p | p ∈ V ∧ f p = a}) (hf.slice V hv)
  apply Eq.mp (congrArg R.ok ?_) h
  ext p
  simp only [Set.mem_setOf_eq,Finset.mem_filter]
  constructor
  · rintro ⟨a,⟨_,he⟩,hp,ha⟩; exact ⟨hp,ha ▸ he⟩
  · rintro ⟨hp,he⟩; exact ⟨_,⟨hl p,he⟩,hp,rfl⟩

theorem Simple.add (hf : R.Simple f) (hg : R.Simple g) : R.Simple (f+g) := by
  obtain ⟨U,hu,hf0⟩ := hf.support
  obtain ⟨V,hv,hg0⟩ := hg.support
  obtain ⟨L,hl⟩ := hf.finite
  obtain ⟨M,hm⟩ := hg.finite
  constructor
  · refine ⟨_,R.union hu hv,fun p hp => ?_⟩
    rw [Pi.add_apply,hf0 p (fun h => hp (Or.inl h)),hg0 p (fun h => hp (Or.inr h)),add_zero]
  · exact ⟨(L ×ˢ M).image (fun x => x.1+x.2), fun p =>
      Finset.mem_image.mpr ⟨(f p,g p),Finset.mem_product.mpr ⟨hl p,hm p⟩,rfl⟩⟩
  · intro W hw b
    have h := R.finiteUnion L (fun a => {p | (p ∈ W ∧ f p = a) ∧ g p = b-a})
      (fun a => hg.slice _ (hf.slice W hw a) (b-a))
    apply Eq.mp (congrArg R.ok ?_) h
    ext p
    simp only [Set.mem_setOf_eq,Pi.add_apply]
    constructor
    · rintro ⟨a,_,⟨hp,ha⟩,he⟩; exact ⟨hp,by rw [ha,he,add_sub_cancel]⟩
    · rintro ⟨hp,he⟩
      exact ⟨f p,hl p,⟨hp,rfl⟩,eq_sub_iff_add_eq.mpr ((add_comm ..).trans he)⟩

theorem Simple.moves (hf : R.Simple f) (g : G) : R.Simple (pull g f) := by
  obtain ⟨U,hu,hf0⟩ := hf.support
  obtain ⟨L,hl⟩ := hf.finite
  refine ⟨⟨_,R.move g hu,fun p hp => hf0 _ hp⟩,⟨L,fun _ => hl _⟩,?_⟩
  intro V hv b
  have h := R.move g (hf.slice _ (R.move g⁻¹ hv) b)
  simpa only [Set.mem_setOf_eq,inv_inv,smul_inv_smul] using h

theorem Simple.clip {W : Set X} (hf : R.Simple f)
    (hW : ∀ U, R.ok U → R.ok (U ∩ W)) : R.Simple (restrict W f) := by
  obtain ⟨U,hu,hf0⟩ := hf.support
  obtain ⟨L,hl⟩ := hf.finite
  constructor
  · exact ⟨U,hu,fun p hp => by simp [restrict,hf0 p hp]⟩
  · refine ⟨insert 0 L,fun p => ?_⟩
    by_cases hp : p ∈ W <;> simp [restrict,hp,hl p]
  · intro V hv b
    have h := hf.slice _ (hW V hv) b
    by_cases hb : b = 0
    · subst b
      have e : {p | p ∈ V ∧ restrict W f p = 0} =
          {p | p ∈ V ∩ W ∧ f p = 0} ∪ (V \ (V ∩ W)) := by
        ext p; by_cases hp : p ∈ W <;> simp [restrict,hp]
      rw [e]; exact R.union h (R.diff hv (hW V hv))
    · have e : {p | p ∈ V ∧ restrict W f p = b} = {p | p ∈ V ∩ W ∧ f p = b} := by
        ext p; by_cases hp : p ∈ W <;> simp [restrict,hp,Ne.symm hb]
      rwa [e]

variable (R)
def family (k : Type) [CommRing k] : Family k G X where
  carrier := {
    carrier := {f | R.Simple f}
    zero_mem' := by
      refine ⟨⟨∅,R.empty,fun _ _ => rfl⟩,⟨{0},fun p => by simp⟩,?_⟩
      intro U hu b
      by_cases h : b = 0
      · simpa [h] using hu
      · simpa [Ne.symm h] using R.empty
    add_mem' := fun ha hb => Simple.add ha hb
    smul_mem' := by intro a f hf; exact Simple.map hf (fun x => a*x) (mul_zero a) }
  stable := fun g _ hf => Simple.moves hf g

def pieces : Pieces (R.family ℤ) (R.family F₂) where
  reduce := fun _ h => Simple.map h (fun n : ℤ => (n : F₂)) Int.cast_zero
  binary := fun _ h => Simple.map h (fun n : F₂ => (n.val : ℤ)) (by simp)
  halves := fun _ h => Simple.map h (fun n : ℤ => n/2) (by decide)
  finiteValues := fun _ h => Simple.finite h
  level := fun _ h n hn => Simple.map h (fun a : ℤ => if a = n then (1 : ℤ) else 0)
    (if_neg (Ne.symm hn))

theorem closed {W : Set X} (hW : ∀ U, R.ok U → R.ok (U ∩ W))
    (k : Type) [CommRing k] :
    ∀ f ∈ (R.family k).carrier, restrict W f ∈ (R.family k).carrier :=
  fun _ hf => Simple.clip hf hW

variable {H : Subgroup G} [Fintype H] {T : G} {W : Set X}

def comparison (rep : Transversal H W) (hW : ∀ U, R.ok U → R.ok (U ∩ W))
    (gen : Generated H T) :
    ExchangeH₁ H T (R.family F₂).action ≃ₗ[F₂] Bar.H₁ (R.family F₂).action :=
  (R.family F₂).hOne T gen rep (R.closed hW F₂)

/-- The complete formal criterion for a ring of regions. Only the
fundamental region, graph generation and the odd circuit are extra inputs. -/
theorem main (rep : Transversal H W) (hW : ∀ U, R.ok U → R.ok (U ∩ W))
    (gen : Generated H T) (odd : Graph.HasOdd H T)
    (b : (R.family F₂).carrier)
    (x y : (R.pieces.model T rep (R.closed hW F₂) b).problem.Sol) :
    let D := R.pieces.model T rep (R.closed hW F₂) b
    let Δ := (R.comparison rep hW gen) (D.problem.delta x y)
    (D.problem.reachable x y → R.pieces.indicator x - R.pieces.indicator y ∈
      formal H T (R.family ℤ).action) ∧
    (R.pieces.indicator x - R.pieces.indicator y ∈ formal H T (R.family ℤ).action ↔ Δ = 0) ∧
    ((R.pieces.stock.rules H T).stable (R.pieces.indicator x) (R.pieces.indicator y) ↔ Δ = 0) :=
  R.pieces.main rep (R.closed hW F₂) b (R.closed hW ℤ) gen odd x y

end RingOfSets

/-- Separated images admit all the linear detectors required by a local
chart. Each detector is point evaluation, or zero off the motion table. -/
theorem readers {H : Subgroup G} {T : G} {A : Family ℤ G X} {e : A.carrier}
    {U : Finset G} (p : X) (inside : e.val p = 1)
    (sep : ∀ g a : G, (∃ u ∈ U, ∃ h : H, g = h.val * (T*u) ∨ g = h.val * u) →
      (∃ u ∈ U, ∃ h : H, a = h.val * (T*u) ∨ a = h.val * u) → g ≠ a →
      e.val (a⁻¹ • (g • p)) = 0) :
    ∃ read, Model.Reads (H := H) (T := T) (σ := A.action) e U read := by
  let active := fun g : G => ∃ u ∈ U, ∃ h : H, g = h.val * (T*u) ∨ g = h.val * u
  let read : G → A.carrier →ₗ[ℤ] ℤ := fun g => if active g then
    (LinearMap.proj (g • p)).comp A.carrier.subtype else 0
  have h (g a : G) (ha : active a) :
      read g (A.action a e) = if a = g then 1 else 0 := by
    by_cases he : a = g
    · subst a
      simp only [read,if_pos ha,if_pos rfl]
      change e.val (g⁻¹ • (g • p)) = 1
      rw [inv_smul_smul,inside]
    rw [if_neg he]
    by_cases hg : active g
    · simp only [read,if_pos hg]
      exact sep _ _ hg ha (Ne.symm he)
    · simp [read,hg]
  exact ⟨read,fun g a ha i => ⟨h g _ ⟨a,ha,i,Or.inl rfl⟩,h g _ ⟨a,ha,i,Or.inr rfl⟩⟩⟩

end Polygon.Regions
