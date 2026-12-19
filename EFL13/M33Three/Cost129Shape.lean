module
public import EFL13.M33Three.Cost129Lookup
public import EFL13.M33Three.Cost129Fork
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

variable {C D F G : Line}

structure Layout (Q : Family) (A B C D F G : Line) (x y : Fin 13) : Prop where
  data : Data Q
  ta : A ∈ tri Q
  tb : B ∈ tri Q
  first : atPt (tri Q) x = {C,D}
  second : atPt (tri Q) y = {F,G}

theorem free (tt : T ∈ tri Q) (eq : atPt (tri Q) x = {A,B}) (a : T ≠ A) (b : T ≠ B) :
    x ∉ T := by
  intro m
  have t : T ∈ atPt (tri Q) x := mem_filter.mpr ⟨tt,m⟩
  rw [eq,mem_insert,mem_singleton] at t
  tauto

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 900000 in
theorem layout_good (g : Layout Q A B C D F G x y) (tq : T ∈ Q) (size : T.card = 2 ∨ T.card = 3) :
    shape T.card (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ D).card (T ∩ F).card (T ∩ G).card
      (T ∩ normal Q).card (T ∩ low Q 4).card (T ∩ {x,y}).card = true := by
  have ha := g.ta
  have hb := g.tb
  have hc := (mem_filter.mp (show C ∈ atPt (tri Q) x by simp [g.first])).1
  have hd := (mem_filter.mp (show D ∈ atPt (tri Q) x by simp [g.first])).1
  have hf := (mem_filter.mp (show F ∈ atPt (tri Q) y by simp [g.second])).1
  have hg := (mem_filter.mp (show G ∈ atPt (tri Q) y by simp [g.second])).1
  by_cases known : T = A ∨ T = B ∨ T = C ∨ T = D ∨ T = F ∨ T = G
  · rcases known with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [shape,(mem_filter.mp hf).2,(mem_filter.mp ha).2,(mem_filter.mp hb).2,
        (mem_filter.mp hc).2,(mem_filter.mp hd).2,(mem_filter.mp hg).2]
  push Not at known
  obtain ⟨na,nb,nc,nd,nf,ng⟩ := known
  have small (W) (hw : W ∈ tri Q) (ne : T ≠ W) := g.data.lin T tq W (mem_filter.mp hw).1 ne
  have sa := small _ ha na
  have sb := small _ hb nb
  have sc := small _ hc nc
  have sd := small _ hd nd
  have sf := small _ hf nf
  have sg := small _ hg ng
  rcases size with two|three
  · simp [shape,two,sf,sa,sb,sc,sd,sg,no_pair g.data tq two]
  have tt : T ∈ tri Q := mem_filter.mpr ⟨tq,three⟩
  have xt := free tt g.first nc nd
  have yt := free tt g.second nf ng
  have zero : T ∩ {x,y} = ∅ := by ext; simp; grind
  have v := classify g.data T tt
  rw [inter_comm (normal Q),inter_comm (low Q 4)] at v
  rcases v with w|w <;> simp [shape,three,sf,sa,sb,sc,sd,sg,zero,w.1,w.2]
end EFL13M33Three.Outside.Regular.Cost129
