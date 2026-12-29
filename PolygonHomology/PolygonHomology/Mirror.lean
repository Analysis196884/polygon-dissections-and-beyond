import PolygonHomology.Coefficients
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! §5.4 and §7.5. Dihedral characters, descent through a quotient,
and the obstruction to a symmetric filling of the square differential. -/
noncomputable section
namespace Polygon.Mirror
open DihedralGroup LinearMap

variable {G K : Type} [Group G] [Group K]
def characters (G : Type) [Group G] : Submodule F₂ (G → F₂) where
  carrier := {f | ∀ a b, f (a*b) = f a + f b}
  zero_mem' := by intro a b; simp
  add_mem' := by
    intro f g hf hg x y
    simp only [Pi.add_apply,hf x y,hg x y]
    abel
  smul_mem' := by
    intro r f hf x y
    simp only [Pi.smul_apply,hf x y,smul_add]

theorem unit (f : characters G) : f.val 1 = 0 := by
  have h := f.property 1 1
  rw [one_mul] at h
  exact (add_left_cancel (show f.val 1 + f.val 1 = f.val 1 + 0 by rw [← h,add_zero]))

/-- Algebraic kernel calculation once a covering has been identified. -/
theorem descend_iff (p : G →* K) (hp : Function.Surjective p) (f : characters G) :
    (∀ g, p g = 1 → f.val g = 0) ↔ ∃! χ : characters K, ∀ g, χ.val (p g) = f.val g := by
  constructor
  · intro h
    choose s hs using hp
    have lift (x y : G) (e : p x = p y) : f.val x = f.val y := by
      have hf := h (x*y⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
      have hx := f.property x y⁻¹
      have hy := f.property y y⁻¹
      rw [hf] at hx
      rw [mul_inv_cancel, unit] at hy
      exact add_right_cancel (hx.symm.trans hy)
    let χ : characters K := ⟨fun a => f.val (s a), by
      intro a b
      rw [← f.property]
      exact lift _ _ (by rw [hs,map_mul,hs,hs])⟩
    have hc (g) : χ.val (p g) = f.val g := lift _ _ (hs _)
    refine ⟨χ,hc,?_⟩
    intro y hy
    apply Subtype.ext
    funext a
    exact (hs a) ▸ ((hy (s a)).trans (hc (s a)).symm)
  · rintro ⟨χ,hχ,_⟩ g hg
    rw [← hχ,hg,unit]

theorem cancel2 (x : F₂) : x+x = 0 := by
  rw [← xor_sub,sub_self]

variable {n : ℕ} [NeZero n]

theorem pow_read (f : characters G) (x : G) (m : ℕ) : f.val (x^m) = m • f.val x := by
  induction m with
  | zero => simp [unit]
  | succ j hj => rw [pow_succ,f.property,hj,succ_nsmul]

theorem angle_read (f : characters (DihedralGroup n)) (i : ZMod n) :
    f.val (r i) = i.val • f.val (r 1) := by
  rw [← pow_read, r_one_pow, ZMod.natCast_zmod_val]

theorem character_ext (f g : characters (DihedralGroup n))
    (hr : f.val (r 1) = g.val (r 1)) (hs : f.val (sr 0) = g.val (sr 0)) : f = g := by
  have eq (i : ZMod n) : f.val (r i) = g.val (r i) := by
    rw [angle_read f, angle_read g,hr]
  apply Subtype.ext
  funext t
  cases t with
  | r i => exact eq i
  | sr i =>
    have hh : sr i = sr 0 * r i := by rw [sr_mul_r,zero_add]
    rw [hh,f.property,g.property,hs,eq]

def functionOf (t : ZMod n →+ F₂) (s : F₂) : DihedralGroup n → F₂
  | .r i => t i
  | .sr i => s + t i

def build (t : ZMod n →+ F₂) (s : F₂) : characters (DihedralGroup n) :=
  ⟨functionOf t s, by
    intro a b
    cases a <;> cases b <;>
      simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,functionOf,map_add,map_sub,xor_sub]
    · abel
    · abel
    · rw [add_add_add_comm,cancel2,zero_add,add_comm]⟩

def ev (a : G) : characters G →ₗ[F₂] F₂ :=
  (LinearMap.proj a).comp (characters G).subtype

def whenEven (hn : 2 ∣ n) : characters (DihedralGroup n) ≃ₗ[F₂] (F₂ × F₂) :=
  LinearEquiv.ofBijective ((ev (r 1)).prod (ev (sr 0))) (by
    constructor
    · intro f g h
      exact character_ext f g (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨u,v⟩
      let a : ZMod n →+ F₂ := (ZMod.castHom hn F₂).toAddMonoidHom
      let b : ZMod n →+ F₂ := u • a
      refine ⟨build b v, ?_⟩
      change (b 1, v+b 0) = (u,v)
      have h1 : a 1 = 1 := map_one (ZMod.castHom hn F₂)
      simp [b,h1])

def whenOdd (hn : Odd n) : characters (DihedralGroup n) ≃ₗ[F₂] F₂ :=
  LinearEquiv.ofBijective (ev (sr 0)) (by
    have hr (f : characters (DihedralGroup n)) : f.val (r 1) = 0 := by
      have e := pow_read f (r 1) n
      rw [r_one_pow_n, unit] at e
      obtain ⟨m,hm⟩ := hn
      have eh (a : F₂) : n • a = a := by
        rw [hm, add_smul, mul_smul, two_smul, one_smul, cancel2, zero_add]
      rw [eh] at e
      exact e.symm
    constructor
    · intro f g h
      exact character_ext f g ((hr f).trans (hr g).symm) h
    · intro v
      refine ⟨build 0 v,?_⟩
      change v+0 = v
      rw [add_zero])

def pentagon : characters (DihedralGroup 5) ≃ₗ[F₂] F₂ := whenOdd ⟨2,rfl⟩
def dodecagon : characters (DihedralGroup 12) ≃ₗ[F₂] F₂ × F₂ := whenEven (by decide)

/-- The two adjacent reflections detect every character, not just rotations. -/
theorem detected (χ : characters (DihedralGroup n)) (h : χ ≠ 0) :
    χ.val (sr 0) ≠ 0 ∨ χ.val (sr 1) ≠ 0 := by
  by_contra! e
  apply h
  have k := χ.property (sr 0) (sr 1)
  rw [sr_mul_sr,sub_zero,e.1,e.2,add_zero] at k
  exact character_ext χ 0 k e.1

section Square
variable {A : Type} [AddCommGroup A] [Module F₂ A]

def square (X Y : Module.End F₂ A) : A →ₗ[F₂] A × A :=
  (LinearMap.id + Y).prod (LinearMap.id + X)

def swap (s : Module.End F₂ A) : A × A →ₗ[F₂] A × A :=
  (s.comp (LinearMap.snd _ _ _)).prod (s.comp (LinearMap.fst _ _ _))

theorem square_invariant (X Y s : Module.End F₂ A)
    (sx : ∀ x, s (X x) = Y (s x)) (sy : ∀ x, s (Y x) = X (s x))
    {f e : A} (flip : s f = f+e) (ex : X e = e) (ey : Y e = e) :
    swap s (square X Y f) = square X Y f := by
  have h (a b : A) : a+e+(b+e) = a+b := by
    rw [add_add_add_comm,← xor_sub e,sub_self,add_zero]
  change (s (f + X f),s (f + Y f)) = (f+Y f,f+X f)
  rw [map_add,map_add,sx,sy,flip,map_add,map_add,ex,ey,h,h]

/-- It suffices that the common translation invariants are fixed by reflection.
Ergodicity is a sufficient geometric reason for this hypothesis. -/
theorem no_symmetric_filling (X Y s : Module.End F₂ A)
    (erg : ∀ x, X x = x → Y x = x → s x = x)
    {f e : A} (flip : s f = f+e) (ne : e ≠ 0) :
    ¬ ∃ g, square X Y g = square X Y f ∧ s g = g := by
  rintro ⟨g,hg,hs⟩
  have eq : square X Y (g-f) = 0 := by rw [map_sub,hg,sub_self]
  have a : (g-f) + X (g-f) = 0 := congrArg Prod.snd eq
  have b : (g-f) + Y (g-f) = 0 := congrArg Prod.fst eq
  rw [← xor_sub,sub_eq_zero] at a b
  have t := erg _ a.symm b.symm
  rw [map_sub,hs,flip] at t
  exact ne (add_eq_left.mp (sub_right_inj.mp t))

end Square
end Polygon.Mirror
