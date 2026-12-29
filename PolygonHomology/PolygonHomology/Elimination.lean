import PolygonHomology.Circuit

/-! Adding a simple odd circuit meeting the old graph. When a new edge
reaches an old vertex, close it by a chain with coefficients 0,1,-1.
At a fresh vertex, an integral relation has zero coefficient on that edge.
The path invariant only needs links back to *old* vertices. -/
noncomputable section
open LinearMap Finsupp
open scoped Classical
namespace Polygon.Motion.Graph
open Integer
variable {G : Type} [Group G] {H : Subgroup G} {T : G}
  {x y z : Vertex H} {E A : Set G} {S V : Set (Vertex H)} {e : G}

def units (H : Subgroup G) (T : G) : Submodule ℤ (G →₀ ℤ) :=
  Submodule.span ℤ {c | Small c ∧ plus H T c = 0}

def Safe (H : Subgroup G) (T : G) (E : Set G) : Prop :=
  ∀ c, On E c → plus H T c = 0 → c ∈ units H T

structure Good (T : G) (E : Set G) (S : Set (Vertex H)) : Prop where
  ends : Ends T E S
  safe : Safe H T E
  link : ∀ x ∈ S, ∀ y ∈ S, Link T E x y

theorem Circuit.good (p : Circuit T E S) (hx : x ∈ S) : Good T E S where
  ends := by
    obtain ⟨y,e,A,q,j,_,rfl⟩ := p x hx
    have hh := q.ends.2.2.step q.ends.2.1 j
    rwa [Set.insert_eq_of_mem hx] at hh
  safe := by
    intro c hc hd
    rw [p.injective hx hc hd]
    exact Submodule.zero_mem _
  link := fun _ ha _ hb => p.link ha hb

theorem Safe.close (h : Safe H T E) (j : Joins T e y z)
    (l : Lift T E (pt y + pt z)) : Safe H T (insert e E) := by
  by_cases he : e ∈ E
  · rwa [Set.insert_eq_of_mem he]
  obtain ⟨a,ha,sa,da⟩ := l
  have rel : edge e - a ∈ units H T := by
    refine Submodule.subset_span ⟨?_,by rw [map_sub,j.boundary,da,sub_self]⟩
    intro g
    by_cases hg : g = e
    · subst g; simp [edge,ha e he]
    · simp only [Finsupp.sub_apply,edge,Finsupp.single_eq_of_ne (Ne.symm hg)]
      have := sa g
      omega
  intro c hc hd
  have hs : On E (c - c e • (edge e - a)) := by
    intro g hg
    rw [smul_sub,← sub_add, Finsupp.add_apply,erase_edge hc g hg]
    simp [ha g hg]
  have h0 := h _ hs (by rw [map_sub,map_zsmul,map_sub,j.boundary,da,sub_self,
    smul_zero,hd,sub_self])
  exact (Submodule.sub_mem_iff_left _ ((units H T).smul_mem (c e) rel)).mp h0

theorem Safe.leaf (h : Safe H T E) (ends : Ends T E V)
    (hy : y ∈ V) (j : Joins T e y z) (hz : z ∉ V) : Safe H T (insert e E) := by
  intro c hc hd
  have eq := ends.outside (erase_edge hc) hz
  have hn : y ≠ z := fun he => hz (he ▸ hy)
  rw [map_sub,map_zsmul,j.boundary,hd] at eq
  simp [pt,Finsupp.single_eq_of_ne hn] at eq
  apply h c _ hd
  simpa [eq] using erase_edge hc

structure Stage (T : G) (E : Set G) (S : Set (Vertex H))
    (A : Set G) (V : Set (Vertex H)) : Prop where
  ends : Ends T (E ∪ A) (S ∪ V)
  safe : Safe H T (E ∪ A)
  links : ∀ y ∈ V, ∀ x ∈ S, Link T (E ∪ A) y x

theorem Path.add {b} (p : Path T x y A V b) (old : Good T E S) (hx : x ∈ S) :
    Stage T E S A V := by
  induction p with
  | start =>
    constructor
    · simpa [Set.union_singleton,Set.insert_eq_of_mem hx] using old.ends
    · simpa using old.safe
    · intro w hw a ha
      rw [Set.mem_singleton_iff.mp hw, Set.union_empty]
      exact old.link _ hx _ ha
  | @step y z A V b e p j fresh newEdge ih =>
    have hy : y ∈ S ∪ V := Or.inr p.ends.2.1
    have heu : E ∪ insert e A = insert e (E ∪ A) := by ext; simp
    have hvu : S ∪ insert z V = insert z (S ∪ V) := by ext; simp
    constructor
    · rw [heu,hvu]; exact ih.ends.step hy j
    · rw [heu]
      by_cases hz : z ∈ S
      · exact ih.safe.close j (ih.links _ p.ends.2.1 _ hz).1
      · exact ih.safe.leaf ih.ends hy j (by simp [hz,fresh])
    · intro w hw a ha
      rw [heu]
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · by_cases he : e ∈ E
        · have hz : w ∈ S := by
            rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact (old.ends e he).2
            · exact (old.ends e he).1
          exact (old.link _ hz _ ha).mono (fun _ h => Or.inr (Or.inl h))
        · exact (ih.links _ p.ends.2.1 _ ha).step (by simp [he,newEdge]) j
      · exact (ih.links _ hw _ ha).mono (Set.subset_insert ..)

theorem Good.join (old : Good T E S) (p : Circuit T A V) (hx : x ∈ S) (hv : x ∈ V) :
    Good T (E ∪ A) (S ∪ V) := by
  have next := p.good hv
  obtain ⟨y,e,B,q,j,_,rfl⟩ := p x hv
  have st := q.add old hx
  have heu : E ∪ insert e B = insert e (E ∪ B) := by ext; simp
  constructor
  · intro g hg
    rcases hg with hg | hg
    · exact ⟨Or.inl (old.ends g hg).1, Or.inl (old.ends g hg).2⟩
    · exact ⟨Or.inr (next.ends g hg).1, Or.inr (next.ends g hg).2⟩
  · rw [heu]
    exact st.safe.close j (st.links _ q.ends.2.1 _ hx).1
  · intro u hu w hw
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · exact (old.link u hu w hw).mono Set.subset_union_left
    · rw [heu]; exact (st.links w hw u hu).symm.mono (Set.subset_insert ..)
    · rw [heu]; exact (st.links u hu w hw).mono (Set.subset_insert ..)
    · exact (next.link u hu w hw).mono Set.subset_union_right

omit [Group G] in
theorem mask_apply (A : Finset G) (g : G) : mask A g = if g ∈ A then 1 else 0 := by
  simp [mask,Finsupp.finset_sum_apply,Finsupp.single_apply]

theorem sets [Fintype H] {c : G →₀ ℤ} (hc : Small c) (hd : plus H T c = 0) :
    ∃ A D, Disjoint A D ∧ Balanced H T A D ∧ c = mask A - mask D := by
  let A := c.support.filter (fun g => c g = 1)
  let D := c.support.filter (fun g => c g = -1)
  have he : c = mask A - mask D := by
    ext g
    have := hc g
    simp only [Finsupp.sub_apply,mask_apply,A,D,Finset.mem_filter,Finsupp.mem_support_iff]
    split_ifs <;> omega
  refine ⟨A,D,Finset.disjoint_left.mpr ?_,(balanced_iff H T _ _).mpr (he ▸ hd),he⟩
  intro g ha hb
  have := (Finset.mem_filter.mp ha).2
  have := (Finset.mem_filter.mp hb).2
  omega

end Polygon.Motion.Graph
