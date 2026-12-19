module
public import EFL13.M33Three.ZeroSkip
public import EFL13.M33Three.ZeroLookup
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}
variable {A B C D G : Line} {i j z : Fin 13}

structure Layout (Q : Family) (F A B C D G : Line) (h i j x y z : Fin 13) : Prop where
  frame : Frame Q F
  hx : Skip Q F h x
  iy : Skip Q F i y
  jz : Skip Q F j z
  highs : low Q 4 = {h,i,j}
  spokes : atPt (tri Q) h = {A,B,C,D}
  gt : G ∈ tri Q

theorem pair_good (g : Frame Q F) (a : Skip Q F h x) (tq : T ∈ Q) (two : T.card = 2)
    (one : (T ∩ normal Q).card = 1) :
    (T ∩ ({h} : Line)).card = 0 ∨ (T ∩ ({x} : Line)).card = 1 := by
  by_cases th : h ∈ T
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (T ∩ normal Q).card by omega)
    obtain ⟨pt,np⟩ := mem_inter.mp hp
    have eq := a.real g tq two th pt np
    right
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (eq ▸ pt)),card_singleton]
  left
  exact card_eq_zero.mpr (by ext; simp; grind)

theorem tri_good (g : Frame Q F) (a : Skip Q F h x) (tt : T ∈ tri Q) (th : h ∈ T) :
    (T ∩ normal Q).card = 2 ∧ (T ∩ ({h} : Line)).card = 1 ∧ (T ∩ ({x} : Line)).card = 0 := by
  have eq : T ∩ normal Q = T.erase h := by
    ext p
    rw [mem_inter,mem_erase]
    constructor
    · rintro ⟨pt,np⟩
      have := (mem_filter.mp np).2
      have := (mem_filter.mp a.high).2
      exact ⟨by grind,pt⟩
    rintro ⟨ne,pt⟩
    exact ⟨pt,unique_other g a.high tt th pt ne⟩
  rw [eq,card_erase_of_mem th,(mem_filter.mp tt).2,
    inter_eq_right.mpr (singleton_subset_iff.mpr th),card_singleton]
  have no := a.forbid g tt th
  exact ⟨rfl,rfl,card_eq_zero.mpr (by ext; simp; grind)⟩

def good (Q : Family) (F A B C D G : Line) (h i j x y z : Fin 13) (T : Line) :=
  shape T.card (T ∩ F).card (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ D).card
    (T ∩ G).card (T ∩ normal Q).card (T ∩ {h}).card (T ∩ {i}).card (T ∩ {j}).card
    (T ∩ {x}).card (T ∩ {y}).card (T ∩ {z}).card

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1300000 in
theorem layout_good (g : Layout Q F A B C D G h i j x y z)
    (tq : T ∈ Q) (size : T.card = 2 ∨ T.card = 3) : good Q F A B C D G h i j x y z T = true := by
  have core (W) (hw : W ∈ ({A,B,C,D} : Family)) : W ∈ tri Q :=
    (mem_filter.mp (show W ∈ atPt (tri Q) h by rwa [g.spokes])).1
  have ha := core A (by simp)
  have hb := core B (by simp)
  have hc := core C (by simp)
  have hd := core D (by simp)
  have hf := g.frame.ft
  have hg := g.gt
  unfold good
  by_cases known : T = F ∨ T = A ∨ T = B ∨ T = C ∨ T = D ∨ T = G
  · rcases known with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [shape,(mem_filter.mp hf).2,(mem_filter.mp ha).2,(mem_filter.mp hb).2,
        (mem_filter.mp hc).2,(mem_filter.mp hd).2,(mem_filter.mp hg).2]
  push Not at known
  obtain ⟨nf,na,nb,nc,nd,ng⟩ := known
  have small (W) (hw : W ∈ tri Q) (ne : T ≠ W) := g.frame.lin T tq W (mem_filter.mp hw).1 ne
  have sf := small _ hf nf
  have sa := small _ ha na
  have sb := small _ hb nb
  have sc := small _ hc nc
  have sd := small _ hd nd
  have sg := small _ hg ng
  rcases size with two|three
  · by_cases one : (T ∩ normal Q).card = 1
    · have ph := pair_good g.frame g.hx tq two one
      have pi := pair_good g.frame g.iy tq two one
      have pj := pair_good g.frame g.jz tq two one
      simp only [card_eq_zero] at ph pi pj
      simp [shape,two,sf,sa,sb,sc,sd,sg,one,ph,pi,pj]
    simp [shape,two,sf,sa,sb,sc,sd,sg,one]
  have tt : T ∈ tri Q := mem_filter.mpr ⟨tq,three⟩
  have hn : h ∉ T := by
    intro ht
    have m : T ∈ atPt (tri Q) h := mem_filter.mpr ⟨tt,ht⟩
    rw [g.spokes,mem_insert,mem_insert,mem_insert,mem_singleton] at m
    tauto
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (low Q 4 ∩ T).card by rw [g.frame.other T tt nf]; decide)
  obtain ⟨hi,pt⟩ := mem_inter.mp hp
  rw [g.highs,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · contradiction
  · obtain ⟨o,mt,no⟩ := tri_good g.frame g.iy tt pt
    simp [shape,three,sf,sa,sb,sc,sd,sg,o,mt,no]
  obtain ⟨o,mt,no⟩ := tri_good g.frame g.jz tt pt
  simp [shape,three,sf,sa,sb,sc,sd,sg,o,mt,no]
end EFL13M33Three.Outside.Regular.Zero
