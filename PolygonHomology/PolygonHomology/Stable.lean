import PolygonHomology.Moves

/-! Proposition 4.2.1. Borrowing is expressed entirely in an ordered
material monoid inside an abelian group. A move may use a nonnegative
unchanged background. Negative coefficients are never spent. -/
namespace Polygon.Stable
variable {N : Type} [AddCommGroup N]

structure Rules (N : Type) [AddCommGroup N] where
  pos : AddSubmonoid N
  move : N → N → Prop
  valid : ∀ {x y}, move x y → x ∈ pos ∧ y ∈ pos
  rev : Symmetric move

namespace Rules
variable (R : Rules N)

def step (x y : N) : Prop :=
  ∃ a b t, R.move a b ∧ t ∈ R.pos ∧ x = a+t ∧ y = b+t

abbrev walk := Relation.ReflTransGen R.step

def formal : Submodule ℤ N :=
  Submodule.span ℤ {z | ∃ x y, R.move x y ∧ z = y-x}

def stable (x y : N) : Prop :=
  ∃ r ∈ R.pos, R.walk (x+r) (y+r)

theorem walk_rev {x y : N} (h : R.walk x y) : R.walk y x := by
  apply Relation.ReflTransGen.symmetric (r := R.step) _ h
  rintro x y ⟨a,b,t,m,p,rfl,rfl⟩
  exact ⟨b,a,t,R.rev m,p,rfl,rfl⟩

theorem shift {x y t : N} (ht : t ∈ R.pos) (h : R.walk x y) : R.walk (x+t) (y+t) := by
  refine Relation.ReflTransGen.lift (· + t) ?_ h
  rintro u v ⟨a,b,w,m,p,rfl,rfl⟩
  exact ⟨a,b,w+t,m,R.pos.add_mem p ht,add_assoc ..,add_assoc ..⟩

def differences : AddSubgroup N where
  carrier := {z | ∃ a ∈ R.pos, ∃ b ∈ R.pos, R.walk a b ∧ z = b-a}
  zero_mem' := ⟨0,R.pos.zero_mem,0,R.pos.zero_mem,.refl,(sub_self 0).symm⟩
  neg_mem' := by
    rintro _ ⟨a,ha,b,hb,h,rfl⟩
    exact ⟨b,hb,a,ha,R.walk_rev h,neg_sub _ _⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,h,rfl⟩ ⟨c,hc,d,hd,k,rfl⟩
    have left := R.shift hc h
    have right := R.shift hb k
    rw [add_comm c b, add_comm d b] at right
    exact ⟨_,R.pos.add_mem ha hc,_,R.pos.add_mem hb hd,left.trans right,by abel⟩

theorem le_differences : R.formal ≤ R.differences.toIntSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,h,rfl⟩
  exact ⟨x,(R.valid h).1,y,(R.valid h).2,
    Relation.ReflTransGen.single ⟨x,y,0,h,R.pos.zero_mem,(add_zero _).symm,
      (add_zero _).symm⟩,rfl⟩

theorem invariant {x y : N} (h : R.walk x y) : y-x ∈ R.formal := by
  induction h with
  | refl => simp
  | @tail u v _ hs ih =>
    obtain ⟨a,b,t,hm,_,rfl,rfl⟩ := hs
    have hbase : (b+t)-(a+t) ∈ R.formal := by
      rw [add_sub_add_right_eq_sub]
      exact Submodule.subset_span ⟨a,b,hm,rfl⟩
    simpa only [sub_add_sub_cancel] using R.formal.add_mem hbase ih

theorem stable_iff {x y : N} (hx : x ∈ R.pos) :
    R.stable x y ↔ y-x ∈ R.formal := by
  constructor
  · rintro ⟨_,_,h⟩
    simpa only [add_sub_add_right_eq_sub] using R.invariant h
  · intro h
    obtain ⟨a,ha,b,_,hw,he⟩ := R.le_differences h
    refine ⟨a,ha,?_⟩
    rw [add_comm x a, sub_eq_sub_iff_add_eq_add.mp he]
    exact R.shift hx hw

end Rules
end Polygon.Stable
