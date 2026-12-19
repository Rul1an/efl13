module
public import EFL13.M33Three.QuadNineDuoSpace
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

/-- If all four rows miss x, no midpoint of a pair through x can occur on all four. -/
theorem oneRow (all : ∀ i, x ∈ B.gap i) (sub : e ⊆ outside L)
    (two : e.card = 2) (xe : x ∈ e) :
    ∃ i, ∀ f ∈ B.P.R i, middle B.p f ≠ middle B.p e := by
  by_contra! h
  choose f mf cf using h
  have inj : Function.Injective f := by
    intro i j eq
    by_contra d
    exact disjoint_left.mp (B.P.apart B.S d) (mf i) (eq.symm ▸ mf j)
  let A := univ.image f
  have no : e ∉ A := by
    intro p
    obtain ⟨i,_,rfl⟩ := mem_image.mp p
    exact (mem_sdiff.mp (all i)).2 (mem_biUnion.mpr ⟨_,mf i,xe⟩)
  let R := insert e A
  have size : R.card = 5 := by
    rw [show R = insert e A from rfl,card_insert_of_notMem no,
      show A = univ.image f from rfl,card_image_of_injective _ inj]
    decide
  have prop (w) (m : w ∈ R) :
      w ⊆ outside L ∧ w.card = 2 ∧ middle B.p w = middle B.p e := by
    rcases mem_insert.mp m with rfl|a
    · exact ⟨sub,two,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    have r := B.P.edge B.S i
    exact ⟨r.inside _ (mf i),r.size _ (mf i),cf i⟩
  have dis : (↑R : Set Line).PairwiseDisjoint id := by
    intro u m v n ne
    obtain ⟨s,a,b⟩ := prop u m
    obtain ⟨t,c,d⟩ := prop v n
    exact disjoint_left.mpr fun _ l r => ne (mid_separate B.lab s t a c l r (b.trans d.symm))
  have large : (R.biUnion id).card = 10 := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _w ∈ R, 2 := sum_congr rfl fun w m => (prop w m).2.1
      _ = 10 := by simp [size]
  have cap := card_le_card (show R.biUnion id ⊆ outside L by
    intro y m
    obtain ⟨w,n,g⟩ := mem_biUnion.mp m
    exact (prop w n).1 g)
  rw [large,B.S.nine] at cap
  contradiction

def neighbours (F : Finset Line) (L : Line) (x : Point) :=
  (thru (outer F L) x).biUnion (fun M => M.erase x)
include B in
theorem countNeighbours (x : Point) :
    (neighbours F L x).card = 2 * deg (outer F L) x := by
  have dis : (↑(thru (outer F L) x) : Set Line).PairwiseDisjoint (fun M => M.erase x) := by
    intro M m N n ne
    obtain ⟨g,t⟩ := mem_thru.mp m
    obtain ⟨h,u⟩ := mem_thru.mp n
    refine disjoint_left.mpr fun y w z => ?_
    exact ne (B.S.g.eq (mem_filter.mp (mem_filter.mp g).1).1
      (mem_filter.mp (mem_filter.mp h).1).1 (mem_erase.mp w).1 (mem_erase.mp w).2 t
      (mem_erase.mp z).2 u)
  rw [neighbours,card_biUnion dis]
  calc
    _ = ∑ _M ∈ thru (outer F L) x, 2 := by
      apply sum_congr rfl
      intro M m
      obtain ⟨g,t⟩ := mem_thru.mp m
      rw [card_erase_of_mem t,(mem_filter.mp g).2]
    _ = _ := by simp [deg,mul_comm]

theorem partner (m : y ∈ neighbours F L x) :
    ({x,y} : Line) ⊆ outside L ∧ ({x,y} : Line).card = 2 ∧ y ≠ x ∧
    low (middle B.p {x,y}) ∉ cols F L B.base x := by
  obtain ⟨M,n,h⟩ := mem_biUnion.mp m
  obtain ⟨g,t⟩ := mem_thru.mp n
  obtain ⟨ne,w⟩ := mem_erase.mp h
  have sub : ({x,y} : Line) ⊆ M := by
    intro i p
    simp only [mem_insert,mem_singleton] at p
    rcases p with rfl|rfl <;> assumption
  have two : ({x,y} : Line).card = 2 := by simp [ne.symm]
  exact ⟨sub.trans (exteriorSub g),two,ne,B.S.missing B.lab (by simp) two g sub⟩

def shades (x : Point) := (neighbours F L x).image (fun y => middle B.p {x,y})
theorem shadeCount (x : Point) : (B.shades x).card = 2 * deg (outer F L) x := by
  rw [shades,← B.countNeighbours]
  apply card_image_of_injOn
  intro i m j n eq
  obtain ⟨s,a,h,_⟩ := B.partner m
  obtain ⟨t,b,_,_⟩ := B.partner n
  have same := mid_separate B.lab s t a b (show x ∈ ({x,i} : Line) by simp) (by simp) eq
  have w : i ∈ ({x,j} : Line) := same ▸ (show i ∈ ({x,i} : Line) by simp)
  exact mem_singleton.mp ((mem_insert.mp w).resolve_left h)
end Setup
end EFL13M33Three.QuadNine.Duo
