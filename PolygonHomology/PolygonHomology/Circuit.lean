import PolygonHomology.Moves

/-! The graph argument of §4.2. A simple odd circuit is encoded by the
possibility of reading it from each of its vertices: an even simple path,
then one unused edge back to the start. No kernel or generation property
is part of this definition. Edges remain labelled, also for a multigraph. -/
noncomputable section
open LinearMap Finsupp
open scoped Classical
namespace Polygon.Motion.Graph
open Integer
variable {G : Type} [Group G] {H : Subgroup G} {T : G}

def pt (x : Vertex H) : Vertex H →₀ ℤ := Finsupp.single x 1
def edge (g : G) : G →₀ ℤ := Finsupp.single g 1
def Joins (T : G) (g : G) (x y : Vertex H) :=
  (v H g = x ∧ v H (T*g) = y) ∨ (v H g = y ∧ v H (T*g) = x)

theorem Joins.boundary {g : G} {x y : Vertex H} (h : Joins T g x y) :
    plus H T (edge g) = pt x + pt y := by
  rw [edge,plus_single,one_smul]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact add_comm .. 
  · rfl

def On (E : Set G) (c : G →₀ ℤ) := ∀ g, g ∉ E → c g = 0
def Full (E : Set G) (c : G →₀ ℤ) := On E c ∧ ∀ g ∈ E, c g = 1 ∨ c g = -1
def Small (c : G →₀ ℤ) := ∀ g, -1 ≤ c g ∧ c g ≤ 1

omit [Group G] in
theorem Full.step {E : Set G} {c : G →₀ ℤ} {e : G} (h : Full E c) (he : e ∉ E) :
    Full (insert e E) (edge e - c) := by
  constructor
  · intro g hg
    simp only [Set.mem_insert_iff,not_or] at hg
    simp [edge, Finsupp.single_eq_of_ne (Ne.symm hg.1),h.1 g hg.2]
  · intro g hg
    by_cases hg' : g = e
    · subst g; simp [edge,h.1 e he]
    · have hc := h.2 g ((Set.mem_insert_iff.mp hg).resolve_left hg')
      simp [edge,Finsupp.single_eq_of_ne (Ne.symm hg')]
      omega

omit [Group G] in
theorem erase_edge {E : Set G} {c : G →₀ ℤ} {e : G} (h : On (insert e E) c) :
    On E (c - c e • edge e) := by
  intro g hg
  by_cases hge : g = e
  · subst g; simp [edge]
  · simp [edge,Finsupp.single_eq_of_ne (Ne.symm hge),h g (by simp [hge,hg])]

def Ends (T : G) (E : Set G) (S : Set (Vertex H)) : Prop :=
  ∀ e ∈ E, v H e ∈ S ∧ v H (T*e) ∈ S

theorem Ends.outside {E : Set G} {S : Set (Vertex H)} {c : G →₀ ℤ}
    (h : Ends T E S) (hc : On E c) {z : Vertex H} (hz : z ∉ S) :
    (plus H T c) z = 0 := by
  rw [← Finsupp.sum_single c]
  unfold Finsupp.sum
  rw [map_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hm := h i (by by_contra no; exact Finsupp.mem_support_iff.mp hi (hc i no))
  have h1 : v H i ≠ z := by rintro rfl; exact hz hm.1
  have h2 : v H (T*i) ≠ z := by rintro rfl; exact hz hm.2
  simp [point,Finsupp.single_eq_of_ne h1,Finsupp.single_eq_of_ne h2]

theorem Ends.step {E : Set G} {S : Set (Vertex H)} {e : G} {y z : Vertex H}
    (h : Ends T E S) (hy : y ∈ S) (j : Joins T e y z) : Ends T (insert e E) (insert z S) := by
  intro i hi
  rcases Set.mem_insert_iff.mp hi with rfl | hi
  · rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hy]
  · exact ⟨Set.mem_insert_of_mem _ (h i hi).1,Set.mem_insert_of_mem _ (h i hi).2⟩

inductive Path (T : G) (x : Vertex H) :
    Vertex H → Set G → Set (Vertex H) → Bool → Prop where
  | start : Path T x x ∅ {x} false
  | step {y z E S b e} (prev : Path T x y E S b) (j : Joins T e y z)
      (fresh : z ∉ S) (newEdge : e ∉ E) : Path T x z (insert e E) (insert z S) (!b)

def Circuit (T : G) (E : Set G) (S : Set (Vertex H)) : Prop :=
  ∀ x ∈ S, ∃ y e A, Path T x y A S false ∧ Joins T e y x ∧ e ∉ A ∧ E = insert e A

variable {x y : Vertex H} {E : Set G} {S : Set (Vertex H)} {b : Bool}

theorem Path.ends (p : Path T x y E S b) : x ∈ S ∧ y ∈ S ∧ Ends T E S := by
  induction p with
  | start => simp [Ends]
  | step _ j _ _ ih => exact ⟨Set.mem_insert_of_mem _ ih.1,Set.mem_insert ..,
      ih.2.2.step ih.2.1 j⟩

def signPt (b : Bool) (x : Vertex H) := if b then -(pt x) else pt x

theorem Path.alt (p : Path T x y E S b) :
    ∃ c, Full E c ∧ plus H T c = pt y - signPt b x := by
  induction p with
  | start => exact ⟨0, by simp [Full,On],by simp [signPt]⟩
  | @step y z E S b e _ j _ he ih =>
    obtain ⟨c,hc,hd⟩ := ih
    refine ⟨_,hc.step he,?_⟩
    rw [map_sub,j.boundary,hd]
    cases b <;> simp only [signPt,Bool.not_false,Bool.not_true,if_true,
      Bool.false_eq_true,if_false] <;> abel

theorem Circuit.double (p : Circuit T E S) (hx : x ∈ S) :
    ∃ c, Full E c ∧ plus H T c = pt x + pt x := by
  obtain ⟨y,e,A,q,j,he,rfl⟩ := p x hx
  obtain ⟨c,hc,hd⟩ := q.alt
  refine ⟨_,hc.step he,?_⟩
  rw [map_sub,j.boundary,hd]
  simp only [signPt,Bool.false_eq_true,if_false]
  abel

/-- The path has one new vertex per edge. Strip the last edge by
evaluating the boundary at that vertex. -/
theorem Path.strip (p : Path T x y E S b) (c : G →₀ ℤ) (h : On E c)
    (a n : ℤ) (hd : plus H T c = a • pt x + n • pt y) :
    a = (if b then n else -n) ∧ (n = 0 → c = 0) := by
  induction p generalizing c n with
  | start =>
    have cz : c = 0 := by ext g; exact h g (by simp)
    have eq := congrArg (fun u : Vertex H →₀ ℤ => u x) hd
    simp [cz,pt] at eq
    simp [cz]; omega
  | @step y z E S b e q j fresh _ ih =>
    have eq := q.ends.2.2.outside (erase_edge h) fresh
    have hx : x ≠ z := fun ex => fresh (ex ▸ q.ends.1)
    have hy : y ≠ z := fun ey => fresh (ey ▸ q.ends.2.1)
    rw [map_sub,map_zsmul,j.boundary,hd] at eq
    simp [pt,Finsupp.single_eq_of_ne hx,Finsupp.single_eq_of_ne hy] at eq
    have he : c e = n := by omega
    have hp := ih _ (erase_edge h) (-n) (by
      rw [map_sub,map_zsmul,j.boundary,hd,he,smul_add,neg_smul]; abel)
    constructor
    · cases b <;> simpa using hp.1
    · intro hn
      simpa [he,hn] using hp.2 (by omega)

theorem Circuit.injective (p : Circuit T E S) (hx : x ∈ S) {c : G →₀ ℤ}
    (h : On E c) (hd : plus H T c = 0) : c = 0 := by
  obtain ⟨y,e,A,q,j,he,rfl⟩ := p x hx
  have hu := q.strip _ (erase_edge h) (-(c e)) (-(c e)) (by
    rw [map_sub,map_zsmul,j.boundary,hd,smul_add,neg_smul,neg_smul]; abel)
  have h0 : c e = 0 := by simp at hu; omega
  simpa [h0] using hu.2 (by omega)


def Lift (T : G) (E : Set G) (u : Vertex H →₀ ℤ) :=
  ∃ c, On E c ∧ Small c ∧ plus H T c = u

def Link (T : G) (E : Set G) (x y : Vertex H) :=
  Lift T E (pt x + pt y) ∧ Lift T E (pt x - pt y)

theorem half {c : G →₀ ℤ} {u : Vertex H →₀ ℤ} (hc : On E c)
    (he : ∀ g ∈ E, c g = -2 ∨ c g = 0 ∨ c g = 2) (h : plus H T c = u + u) :
    Lift T E u := by
  let a := Finsupp.mapRange (fun x : ℤ => x / 2) (by simp) c
  have e (g : G) : c g = -2 ∨ c g = 0 ∨ c g = 2 := by
    by_cases hg : g ∈ E
    · exact he g hg
    · exact .inr (.inl (hc g hg))
  have h2 : c = a + a := by
    ext g
    have := e g
    simp only [Finsupp.add_apply,a,Finsupp.mapRange_apply]
    omega
  refine ⟨a,fun g hg => by simp [a,hc g hg],fun g => ?_,?_⟩
  · have := e g
    simp only [a,Finsupp.mapRange_apply]
    omega
  · rw [h2,map_add] at h
    ext i
    have hh := congrArg (fun v : Vertex H →₀ ℤ => v i) h
    simp only [Finsupp.add_apply] at hh
    omega

theorem Circuit.link (p : Circuit T E S) (hx : x ∈ S) (hy : y ∈ S) : Link T E x y := by
  obtain ⟨a,ha,da⟩ := p.double hx
  obtain ⟨b,hb,db⟩ := p.double hy
  constructor
  · refine half (c := a+b) (fun g hg => by simp [ha.1 g hg,hb.1 g hg]) ?_ (by rw [map_add,da,db]; abel)
    intro g hg
    have := ha.2 g hg
    have := hb.2 g hg
    rw [Finsupp.add_apply]; omega
  · refine half (c := a-b) (fun g hg => by simp [ha.1 g hg,hb.1 g hg]) ?_ (by rw [map_sub,da,db]; abel)
    intro g hg
    have := ha.2 g hg
    have := hb.2 g hg
    rw [Finsupp.sub_apply]; omega

theorem Lift.mono {u : Vertex H →₀ ℤ} (h : Lift T E u) {A : Set G} (ha : E ⊆ A) :
    Lift T A u := by
  obtain ⟨c,hc,sc,dc⟩ := h
  exact ⟨c,fun g hg => hc g fun h => hg (ha h),sc,dc⟩

theorem Link.mono (h : Link T E x y) {A : Set G} (ha : E ⊆ A) : Link T A x y :=
  ⟨h.1.mono ha,h.2.mono ha⟩

theorem Link.symm (h : Link T E x y) : Link T E y x := by
  refine ⟨by rw [add_comm]; exact h.1,?_⟩
  obtain ⟨c,hc,sc,dc⟩ := h.2
  refine ⟨-c,fun g hg => by simp [hc g hg],fun g => ?_,by rw [map_neg,dc,neg_sub]⟩
  rw [Finsupp.neg_apply]
  have := sc g
  omega

theorem Link.step {e : G} {z : Vertex H} (h : Link T E y x) (he : e ∉ E)
    (j : Joins T e y z) : Link T (insert e E) z x := by
  have aux {u : Vertex H →₀ ℤ} (t : Lift T E u) :
      Lift T (insert e E) (pt y + pt z - u) := by
    obtain ⟨c,hc,sc,dc⟩ := t
    refine ⟨edge e-c,?_,?_,by rw [map_sub,j.boundary,dc]⟩
    · intro g hg
      simp only [Set.mem_insert_iff,not_or] at hg
      simp [edge,Finsupp.single_eq_of_ne (Ne.symm hg.1),hc g hg.2]
    · intro g
      by_cases hh : g = e
      · subst g; simp [edge,hc e he]
      · simp only [edge,Finsupp.sub_apply,Finsupp.single_eq_of_ne (Ne.symm hh)]
        have := sc g
        omega
  constructor
  · rw [show pt z + pt x = pt y + pt z - (pt y - pt x) by abel]; exact aux h.2
  · rw [show pt z - pt x = pt y + pt z - (pt y + pt x) by abel]; exact aux h.1

end Polygon.Motion.Graph
