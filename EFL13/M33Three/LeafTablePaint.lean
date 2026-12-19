module
public import EFL13.M33Three.LeafTableGeometry
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem Plan.point (s : Plan G F T B W) (u : tags v B U i) (m : p ∈ U) :
    ∃ a b, v a = p ∧ U = {v a,v b} ∧ B a b = some i := by
  obtain ⟨x,y,rfl,e⟩ := u
  rcases mem_insert.mp m with rfl|u
  · exact ⟨x,y,rfl,rfl,e⟩
  exact ⟨y,x,(mem_singleton.mp u).symm,pair_comm _ _,(s.symm _ _).trans e⟩

theorem Plan.sub (s : Plan (links Q v) F T B W) : edges v B ⊆ pairs Q := by
  intro U m
  obtain ⟨i,a,b,rfl,e⟩ := memEdges.mp m
  exact s.edge a b (by simp [e])

theorem Plan.paint (inj : Function.Injective v) (ok : Paint (tri Q) c)
    (s : Plan (links Q v) (bans Q c v) T B W) :
    ∃ f : Line → C, Valid (tri Q ∪ edges v B) f ∧ (∀ U ∈ tri Q, f U = c U) ∧
      ∀ U ∈ edges v B, tags v B U (f U) := by
  have old : Valid (tri Q) c := by
    intro x U u V r h
    obtain ⟨m,a⟩ := mem_filter.mp u
    obtain ⟨n,b⟩ := mem_filter.mp r
    exact by_contra (fun ne => ok U m V n ne ⟨x,mem_inter.mpr ⟨a,b⟩⟩ h)
  have dis : Disjoint (tri Q) (edges v B) := by
    apply disjoint_left.mpr
    intro U u r
    have := (mem_filter.mp (s.sub r)).2
    have := (mem_filter.mp u).2
    omega
  have has (U) (u : U ∈ edges v B) := memEdges.mp u
  choose! g hg using has
  let f := fun U => if U ∈ edges v B then g U else c U
  have keep (U) (t : U ∈ tri Q) : f U = c U :=
    ite_eq_right (fun k => disjoint_left.mp dis t k)
  have pick (U) (m : U ∈ edges v B) : tags v B U (f U) := by simpa [f,m] using hg U m
  have neq (U V) (x) (u : U ∈ edges v B) (r : V ∈ tri Q) (i : x ∈ U) (j : x ∈ V) :
      f U ≠ f V := by
    obtain ⟨a,b,rfl,_,e⟩ := s.point (pick U u) i
    intro bad
    exact (s.free a b _ e).1 (mem_image.mpr
      ⟨V,mem_filter.mpr ⟨r,j⟩,(keep _ r).symm.trans bad.symm⟩)
  refine ⟨f,?_,keep,pick⟩
  intro x U hu V hv e
  obtain ⟨m,i⟩ := mem_filter.mp hu
  obtain ⟨n,j⟩ := mem_filter.mp hv
  rcases mem_union.mp m with u|u <;> rcases mem_union.mp n with r|r
  · rw [keep U u,keep V r] at e
    exact old x (mem_filter.mpr ⟨u,i⟩) (mem_filter.mpr ⟨r,j⟩) e
  · exact (neq V U x r u j i e.symm).elim
  · exact (neq U V x u r i j e).elim
  obtain ⟨a,b,ax,h,ab⟩ := s.point (pick U u) i
  obtain ⟨d,k,dx,g,dk⟩ := s.point (pick V r) j
  have ad := inj (ax.trans dx.symm)
  subst d
  rw [← e] at dk
  rw [h,g,s.proper a b k _ ab dk]

end Table
end EFL13M33Three.Outside.Regular.Leaf
