import PolygonHomology.Mirror

/-! §5.4. Separate the topological comparison for a covering from the
linear algebra of the restriction kernel. All transfer maps below are the
ones constructed on the bar complex. -/
noncomputable section
namespace Polygon.Detection
open LinearMap Motion Mirror Transfer
variable {G M : Type} [Group G] [AddCommGroup M] [Module F₂ M]
  (L : Subgroup G) [Fintype (Vertex L)] (ρ : Action F₂ G M)
  {P U D : Type} [Group P] [Group U] [Group D]

/-- The topological inputs: fundamental groups of a regular cover,
an identification on the base and an injective comparison upstairs
under which transfer is pullback. -/
structure Cover (D P U : Type) [Group D] [Group P] [Group U] where
  proj : P →* D
  onto : Function.Surjective proj
  incl : U →* P
  exact : ∀ p, proj p = 1 ↔ ∃ u, incl u = p
  base : Bar.H₁ ρ ≃ₗ[F₂] characters P
  upstairs : Bar.H₁ (restrict L ρ) →ₗ[F₂] characters U
  faithful : Function.Injective upstairs
  square : ∀ a u, (upstairs (trH₁ L ρ a)).val u = (base a).val (incl u)

variable {L ρ}
namespace Cover
variable (c : Cover L ρ D P U)

def inflate : characters D →ₗ[F₂] characters P where
  toFun χ := ⟨fun g => χ.val (c.proj g), by
    intro g h; simp only [map_mul]; exact χ.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction (a : Bar.H₁ ρ) :
    a ∈ ker (trH₁ L ρ) ↔ ∀ p, c.proj p = 1 → (c.base a).val p = 0 := by
  rw [mem_ker]
  constructor
  · intro h p hp
    obtain ⟨u,rfl⟩ := (c.exact p).mp hp
    rw [← c.square,h,map_zero]
    rfl
  · intro h
    apply c.faithful
    rw [map_zero]
    apply Subtype.ext
    funext u
    rw [c.square]
    exact h _ ((c.exact _).mpr ⟨_,rfl⟩)

def lift : characters D →ₗ[F₂] ker (trH₁ L ρ) :=
  (c.base.symm.toLinearMap.comp c.inflate).codRestrict _ (by
    intro χ
    rw [c.restriction]
    intro p hp
    simp only [comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    change χ.val (c.proj p) = 0
    rw [hp,unit])

def kernelIso : ker (trH₁ L ρ) ≃ₗ[F₂] characters D :=
  (LinearEquiv.ofBijective c.lift (by
    constructor
    · intro a b h
      have k : c.base.symm (c.inflate a) = c.base.symm (c.inflate b) :=
        congrArg Subtype.val h
      have e := c.base.symm.injective k
      apply Subtype.ext
      funext d
      obtain ⟨g,rfl⟩ := c.onto d
      exact congrArg (fun χ : characters P => χ.val g) e
    · rintro ⟨a,ha⟩
      obtain ⟨χ,hχ,_⟩ := (descend_iff c.proj c.onto (c.base a)).mp ((c.restriction a).mp ha)
      refine ⟨χ,Subtype.ext ?_⟩
      change c.base.symm (c.inflate χ) = a
      exact c.base.symm_apply_eq.mpr (Subtype.ext (funext hχ)))).symm

def five (d : Cover L ρ (DihedralGroup 5) P U) :
    ker (trH₁ L ρ) ≃ₗ[F₂] F₂ := d.kernelIso.trans pentagon

def twelve (d : Cover L ρ (DihedralGroup 12) P U) :
    ker (trH₁ L ρ) ≃ₗ[F₂] F₂ × F₂ := d.kernelIso.trans dodecagon
end Cover

/-- Abstract version of the line-orbit argument. Specialize I to the reals
to get a continuum-sized independent family in the transfer kernel. -/
theorem line_family {I Q : Type} (z : I → Bar.H₁ ρ)
    (vanish : ∀ i, trH₁ L ρ (z i) = 0)
    (read : Bar.H₁ ρ →ₗ[F₂] (Q →₀ F₂))
    (left : Q) (right : I → Q) (inj : Function.Injective right)
    (sep : ∀ i, left ≠ right i)
    (mark : ∀ i, read (z i) = Finsupp.single left 1 - Finsupp.single (right i) 1) :
    ∃ f : (I →₀ F₂) →ₗ[F₂] ker (trH₁ L ρ), Function.Injective f := by
  let f := Finsupp.linearCombination F₂ (fun i => (⟨z i,vanish i⟩ : ker (trH₁ L ρ)))
  have h (a : I →₀ F₂) (i : I) : read (f a).val (right i) = -a i := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add,Submodule.coe_add,Finsupp.add_apply,ha,hb,neg_add]
    | single j r =>
      simp only [f,Finsupp.linearCombination_single,Submodule.coe_smul,map_smul,mark,
        Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.single_eq_of_ne (sep i)]
      by_cases he : j = i
      · subst j; simp
      · simp [Finsupp.single_eq_of_ne he,Finsupp.single_eq_of_ne (inj.ne he)]
  refine ⟨f,fun a b e => ?_⟩
  ext i
  apply neg_injective
  rw [← h,← h,e]

end Polygon.Detection
