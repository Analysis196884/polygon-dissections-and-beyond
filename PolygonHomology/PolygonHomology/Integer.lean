import PolygonHomology.Exchange

/-! Integral relations. The two endpoints now have the SAME sign.
We prove the mod-two criterion by lifting each coefficient and correcting
twice a vertex with an odd walk, without a change-of-rings theorem. -/
noncomputable section
open LinearMap Finsupp
namespace Polygon.Motion.Integer

variable {G M N ι : Type} [Group G] [AddCommGroup N] [AddCommGroup M] [Module F₂ M]
  (H : Subgroup G) (T : G)

def red : (ι →₀ ℤ) →+ (ι →₀ F₂) :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom F₂).toAddMonoidHom

@[simp] theorem red_at (c : ι →₀ ℤ) (i : ι) : red c i = (c i : F₂) := rfl

@[simp] theorem red_single (i : ι) (a : ℤ) :
    red (Finsupp.single i a) = Finsupp.single i (a : F₂) :=
  Finsupp.mapRange_single (hf := map_zero (Int.castRingHom F₂).toAddMonoidHom)

theorem red_surj : Function.Surjective (red (ι := ι)) :=
  Finsupp.mapRange_surjective _ (map_zero (Int.castRingHom F₂).toAddMonoidHom) ZMod.intCast_surjective

theorem red_zero {c : ι →₀ ℤ} (h : red c = 0) : ∃ t : ι →₀ ℤ, c = t + t := by
  refine ⟨Finsupp.mapRange (fun x : ℤ => x / 2) (by simp) c, ?_⟩
  ext i
  have hi : (c i : F₂) = 0 := congrArg (fun f : ι →₀ F₂ => f i) h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 2).mp hi
  simp only [Finsupp.add_apply, Finsupp.mapRange_apply]
  omega

def plus : (G →₀ ℤ) →ₗ[ℤ] (Vertex H →₀ ℤ) :=
  linearCombination ℤ fun g => point H ℤ (T*g) + point H ℤ g

@[simp] theorem plus_single (g : G) (n : ℤ) :
    plus H T (Finsupp.single g n) = n • (point H ℤ (T*g) + point H ℤ g) :=
  linearCombination_single ℤ n g

theorem plus_translate (g : G) (c : G →₀ ℤ) :
    plus H T (translate g c) = move H g (plus H T c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a b =>
    simp only [translate, linearCombination_single, map_zsmul, plus_single, one_smul,
      map_add, move_point, mul_assoc]

theorem red_plus (c : G →₀ ℤ) : red (plus H T c) = d H T F₂ (red c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a b =>
    simp only [plus_single, map_zsmul, map_add, red_single, d_single,
      point, Int.cast_one, xor_sub, Int.cast_smul_eq_zsmul]

variable (σ : Action ℤ G N) (ρ : Action F₂ G M)

def relations : Submodule ℤ N :=
  Submodule.span ℤ {y | ∃ (c : G →₀ ℤ) (x : N), plus H T c = 0 ∧ y = evaluate σ c x}

theorem rel {c : G →₀ ℤ} (hc : plus H T c = 0) (x : N) :
    evaluate σ c x ∈ relations H T σ :=
  Submodule.subset_span ⟨c,x,hc,rfl⟩

def coverage : N →ₗ[ℤ] N ⧸ diff H σ :=
  (diff H σ).mkQ.comp (σ T + LinearMap.id)

def atVertex (x : N) : Vertex H → N ⧸ diff H σ :=
  Quotient.lift (fun g => (diff H σ).mkQ (σ g x)) (by
    intro a b h
    symm
    apply (Submodule.Quotient.eq _).mpr
    refine Submodule.subset_span ⟨⟨b*a⁻¹,QuotientGroup.rightRel_apply.mp h⟩, σ a x, ?_⟩
    change σ b x - σ a x = σ (b*a⁻¹) (σ a x) - σ a x
    rw [← act_mul, inv_mul_cancel_right])

theorem coverage_eval (c : G →₀ ℤ) (x : N) :
    coverage H T σ (evaluate σ c x) =
      linearCombination ℤ (atVertex H σ x) (plus H T c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single a b =>
    simp only [evaluate_single, plus_single, map_zsmul, map_add, point,
      linearCombination_single, one_smul, coverage, comp_apply, LinearMap.add_apply, id_apply]
    have eq (g : G) : atVertex H σ x (v H g) = (diff H σ).mkQ (σ g x) := rfl
    rw [eq,eq,act_mul]

theorem relations_balanced : relations H T σ ≤ LinearMap.ker (coverage H T σ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c,x,hc,rfl⟩
  rw [SetLike.mem_coe, mem_ker, coverage_eval, hc, map_zero]

/-- Concrete replacement for the fundamental-domain hypothesis on integer
and mod-two coefficients. The only facts needed about reduction are listed. -/
structure Reduction where
  proj : N →+ M
  onto : Function.Surjective proj
  even : ∀ x, proj x = 0 → ∃ y, x = y + y
  commute : ∀ g x, proj (σ g x) = ρ g (proj x)

variable {σ ρ} (r : Reduction σ ρ)
theorem red_eval (c : G →₀ ℤ) (x : N) :
    r.proj (evaluate σ c x) = evaluate ρ (red c) (r.proj x) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single a b =>
    simp only [evaluate_single, red_single, map_zsmul, r.commute, Int.cast_smul_eq_zsmul]

theorem red_rel {x : N} (hx : x ∈ relations H T σ) : r.proj x ∈ B H T ρ := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c,y,hc,rfl⟩ := hz
    rw [red_eval]
    exact relation_mem H T ρ _ (by rw [← red_plus, hc, map_zero]) _
  | zero => simp
  | add x y _ _ ix iy => rw [map_add]; exact (B H T ρ).add_mem ix iy
  | smul n x _ ix =>
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul F₂]
    exact (B H T ρ).smul_mem _ ix

/-- A signed odd closed walk based at H (alternating signs). -/
structure OddWitness where
  chain : G →₀ ℤ
  doubled : plus H T chain = point H ℤ 1 + point H ℤ 1

variable {H T} (o : OddWitness H T)
namespace OddWitness
variable (σ)

def O := evaluate σ o.chain

theorem shift (g : G) :
    plus H T (translate g o.chain) = point H ℤ g + point H ℤ g := by
  rw [plus_translate, o.doubled, map_add, move_point, one_mul]

theorem coverage_O (x : N) :
    coverage H T σ (o.O σ x) = (diff H σ).mkQ x + (diff H σ).mkQ x := by
  rw [O, coverage_eval, o.doubled, map_add]
  simp only [point, linearCombination_single, one_smul]
  change (diff H σ).mkQ (σ 1 x) + (diff H σ).mkQ (σ 1 x) = _
  rw [act_one]

theorem O_diff : diff H σ ≤ (relations H T σ).comap (o.O σ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,x,rfl⟩
  have e : plus H T (translate h.val o.chain - o.chain) = 0 := by
    have ev := v_hmul H h 1
    rw [mul_one] at ev
    rw [map_sub, o.shift, o.doubled]
    simp only [point, ev, sub_self]
  have hh := rel H T σ e x
  rw [map_sub, LinearMap.sub_apply, evaluate_translate] at hh
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
  exact hh

def W : Submodule ℤ N := relations H T σ ⊔ LinearMap.range (o.O σ)

theorem in_W {a b : G →₀ ℤ} (e : plus H T a = plus H T b)
    (x : N) (h : evaluate σ b x ∈ LinearMap.range (o.O σ)) :
    evaluate σ a x ∈ o.W σ := by
  have he := rel H T σ (show plus H T (a-b) = 0 by rw [map_sub,e,sub_self]) x
  rw [map_sub,LinearMap.sub_apply] at he
  exact Submodule.mem_sup.mpr ⟨_,he,_,h,sub_add_cancel _ _⟩

theorem twice (x : N) : x + x ∈ o.W σ := by
  have e : plus H T (Finsupp.single 1 1 + Finsupp.single 1 1) =
      plus H T (translate T o.chain + o.chain) := by
    rw [map_add, plus_single, one_smul, mul_one, map_add, o.shift, o.doubled]
    abel
  have hr : evaluate σ (translate T o.chain + o.chain) x ∈ LinearMap.range (o.O σ) := by
    refine ⟨σ T x + x, ?_⟩
    rw [map_add, map_add, LinearMap.add_apply, evaluate_translate]
    rfl
  simpa only [map_add, LinearMap.add_apply, evaluate_single, one_smul, act_one] using
    o.in_W σ e x hr

theorem twice_vertices (u : Vertex H →₀ ℤ) (x : N) :
    ∃ b, plus H T b = u + u ∧ evaluate σ b x ∈ LinearMap.range (o.O σ) := by
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add u v iu iv =>
    obtain ⟨a,ha,ea⟩ := iu
    obtain ⟨b,hb,eb⟩ := iv
    refine ⟨a+b, by rw [map_add,ha,hb]; abel, ?_⟩
    rw [map_add, LinearMap.add_apply]
    exact (LinearMap.range _).add_mem ea eb
  | single p n =>
    induction p using Quotient.inductionOn with
    | _ g =>
      refine ⟨n • translate g o.chain, ?_, ?_⟩
      · rw [map_zsmul, o.shift, smul_add, point, Finsupp.smul_single]
        simp [v]
      · refine ⟨n • σ g x, ?_⟩
        rw [map_zsmul, map_zsmul, LinearMap.smul_apply, evaluate_translate]
        rfl

variable {σ}
include o in
theorem lift_rel {y : M} (hy : y ∈ B H T ρ) :
    ∃ n ∈ o.W σ, r.proj n = y := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c,x,hc,rfl⟩ := hz
    obtain ⟨a,rfl⟩ := red_surj c
    obtain ⟨t,rfl⟩ := r.onto x
    obtain ⟨u,hu⟩ := red_zero (show red (plus H T a) = 0 by rw [red_plus,hc])
    obtain ⟨b,hb,eb⟩ := o.twice_vertices σ u t
    exact ⟨_,o.in_W σ (hu.trans hb.symm) t eb,red_eval r a t⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add a b _ _ ia ib =>
    obtain ⟨m,hm,rfl⟩ := ia
    obtain ⟨n,hn,rfl⟩ := ib
    exact ⟨_,(o.W σ).add_mem hm hn,map_add r.proj m n⟩
  | smul t x _ ih =>
    rcases binary t with rfl | rfl
    · exact ⟨0,Submodule.zero_mem _,by simp⟩
    · rwa [one_smul]

theorem balanced_in_W [Fintype H] (C : Cut H σ)
    (tf : ∀ z : N, z + z = 0 → z = 0)
    {x : N} (hx : coverage H T σ x = 0) (hw : x ∈ o.W σ) :
    x ∈ relations H T σ := by
  obtain ⟨a,ha,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  have ha' : coverage H T σ a = 0 := relations_balanced H T σ ha
  rw [map_add,ha',zero_add,o.coverage_O,← map_add] at hx
  have h2 : y + y ∈ diff H σ := (Submodule.Quotient.mk_eq_zero _).mp hx
  rw [← C.fold_kernel, mem_ker, map_add] at h2
  have hy : y ∈ diff H σ := by rw [← C.fold_kernel, mem_ker]; exact tf _ h2
  exact (relations H T σ).add_mem ha (o.O_diff σ hy)

include o in
/-- Integral relation criterion before the combinatorial square-free generation step. -/
theorem integral_iff [Fintype H] (C : Cut H σ)
    (tf : ∀ z : N, z + z = 0 → z = 0) {x : N} (hx : coverage H T σ x = 0) :
    x ∈ relations H T σ ↔ r.proj x ∈ B H T ρ := by
  refine ⟨red_rel H T r, fun h => ?_⟩
  obtain ⟨n,hn,he⟩ := o.lift_rel r h
  obtain ⟨y,hy⟩ := r.even (x-n) (by rw [map_sub,he,sub_self])
  apply o.balanced_in_W C tf hx
  simpa only [← hy, sub_add_cancel] using (o.W σ).add_mem (o.twice σ y) hn

end OddWitness
end Polygon.Motion.Integer
