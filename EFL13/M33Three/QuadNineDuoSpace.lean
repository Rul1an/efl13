module
public import EFL13.M33Three.QuadNineDuoRest
public import EFL13.M33Three.QuadNineFourteenSplit
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}

structure Setup (F : Finset Line) (L : Line) where
  S : Quad F L
  P : Order4 F L
  lengths : EvenEnd P
  p : Lab
  u : Shade
  lab : Set.InjOn p (↑(outside L) : Set Point)
  rain : ∀ i, Rainbow p u (P.R i)
  H : Line → Fin 4
  proper : OutsideProper F L H

namespace Setup
theorem make (S : Quad F L) (P : Order4 F L) (l : EvenEnd P)
    (H : Line → Fin 4) (good : OutsideProper F L H) : Nonempty (Setup F L) := by
  obtain ⟨p,u,ok⟩ := (nineBank S.nine).reduce S.nine P.R (P.edge S)
    (P.apart S (by decide)) (P.apart S (by decide))
  exact ⟨⟨S,P,l,p,u,ok.lab,ok.rain,H,good⟩⟩
variable (B : Setup F L)
def anchor (i : Fin 4) := (B.P.anchor i).val
def gap (i : Fin 4) := outside L \ support (B.P.R i)
def base := combined F L B.p B.u B.H
def opts (x : Point) (i : Fin 4) :=
  univ \ (cols F L B.base (B.anchor i) ∪ cols F L B.base x)
theorem gapCard (i : Fin 4) : (B.gap i).card = if i < 2 then 1 else 3 := by
  have g := B.P.edge B.S i
  rw [gap,card_sdiff_of_subset g.subset,B.S.nine,g.card,B.lengths]
  split_ifs <;> omega
def bad (x : Point) := (thru (outer F L) x).image B.H
def highs (x : Point) := (univ \ B.bad x).image high
def palette := univ.image high
theorem badSize (x : Point) : (B.bad x).card = deg (outer F L) x :=
  card_image_of_injOn (by
    intro M m N n eq
    obtain ⟨g,t⟩ := mem_thru.mp m
    obtain ⟨u,v⟩ := mem_thru.mp n
    by_contra ne
    exact B.proper M g N u ne (not_disjoint_iff.mpr ⟨x,t,v⟩) eq)
theorem highsSize (x : Point) : (B.highs x).card + deg (outer F L) x = 4 := by
  rw [highs,card_image_of_injective _ high_inj,← B.badSize x,
    card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
theorem highList (x : Point) (i : Fin 4) : B.highs x ⊆ B.opts x i := by
  intro c h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hit
  rcases mem_union.mp hit with left|right
  · obtain ⟨M,mem,eq⟩ := mem_image.mp left
    have off : M ∉ outer F L := fun o =>
      (mem_sdiff.mp (exteriorSub o (mem_thru.mp mem).2)).2 (B.P.anchor i).property
    rw [base,combined,ite_eq_right off] at eq
    exact away _ _ _ _ _ eq.symm
  obtain ⟨M,mem,eq⟩ := mem_image.mp right
  unfold base combined at eq
  split at eq
  · next o =>
      exact (mem_sdiff.mp m).2
        (mem_image.mpr ⟨M,mem_thru.mpr ⟨o,(mem_thru.mp mem).2⟩,high_inj eq⟩)
  exact away _ _ _ _ _ eq.symm

theorem anchorBound (i : Fin 4) :
    (cols F L B.base (B.anchor i)).card ≤ (if 2 ≤ i then 3 else 4) + 1 := by
  rw [← B.lengths, B.P.size B.S]
  exact cols_left B.base (B.P.anchor i).property

theorem listSize (hx : x ∈ outside L) (i) :
    deg (outer F L) x + (if 2 ≤ i then 1 else 0) ≤ (B.opts x i).card := by
  have n := B.S.degree x hx
  have cap := B.anchorBound i
  have right : (cols F L B.base x).card ≤ deg (Vacancy.core F L) x := by
    apply card_image_le.trans
    apply card_le_card
    intro N m
    obtain ⟨v,t⟩ := mem_thru.mp m
    apply mem_thru.mpr
    refine ⟨?_,t⟩
    rcases hp_cases v with eq|a|o
    · exact ((mem_sdiff.mp hx).2 (eq ▸ t)).elim
    · exact mem_union_left _ a
    · exact mem_union_right _ o
  have u := card_union_le (cols F L B.base (B.anchor i)) (cols F L B.base x)
  rw [opts,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  split_ifs at * <;> omega
theorem lowOff (c : Shade) : low c ∉ palette := by
  intro h
  obtain ⟨j,_,eq⟩ := mem_image.mp h
  exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq


theorem enough (i) (x) (m : x ∈ B.gap i) : budget i ≤ (B.opts x i).card := by
  have lo := B.listSize (mem_sdiff.mp m).1 i
  have hi := card_le_card (B.highList x i)
  have size := B.highsSize x
  unfold budget
  split_ifs at * <;> omega
def lists : Lists := ⟨B.gap,fun i x => B.opts x i,B.gapCard,B.enough⟩
end Setup
end EFL13M33Three.QuadNine.Duo
