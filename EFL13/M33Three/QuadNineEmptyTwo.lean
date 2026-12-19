module
public import EFL13.M33Three.QuadNineCrossEnd
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

variable {R : Point → Board} {c : Line → Fin 13}
theorem Quad.twoWith (S : Quad F L) (q : PartialRows F L c R) {z : Point}
    (few : (outer F L).card ≤ 2) (two : deg (outer F L) z = 2)
    (marks : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ marked R (a,z) ∧ marked R (b,z))
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N)
    (only : ∀ M ∈ Hp F L, ∀ i, c M = high i → M ∈ outer F L)
    (enough : ∀ a ∈ L, 6 ≤ 2*r F L a + (R a).card)
    (cut : ∀ x ∈ wants F L, x ≠ z → ∃ a, (a,x) ∈ E F L ∧ marked R (a,x)) :
    Colorable F := by
  have crossing := S.doubleOnly few two.ge
  apply q.one S.g S.hl proper (fun x => 4 - deg (outer F L) x) z
  · intro e he
    have hl := (mem_E.mp (show (e.1,e.2) ∈ E F L from (mem_filter.mp he).1)).1
    exact q.left3 S.g S.four e.1 hl (enough _ hl)
  case width =>
    intro e _
    rcases crossing e.2 with h|⟨eq,h⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨eq,by omega⟩
  case cap =>
    intro e he
    have lim : 4 ≤ (flexible F L c R e).card + deg (outer F L) e.2 :=
      flexHigh (filter_subset _ _) only e he
    omega
  intro e he
  have hx := (mem_E.mp (show (e.1,e.2) ∈ E F L from (mem_filter.mp he).1)).2.1
  have sub : (rest F L R).filter (fun d => d.2 = e.2) ⊆
      (E F L).filter (fun d => d.2 = e.2) := filter_subset_filter _ (filter_subset _ _)
  have right : BKW.degR (rest F L R) e.2 ≤ BKW.degR (E F L) e.2 := card_le_card sub
  have bd := right_budget S.g hx
  rw [S.four] at bd
  change BKW.degR (E F L) e.2 + deg (Anc F L) e.2 ≤ 4 at bd
  change BKW.degR (rest F L R) e.2 ≤ 4 - deg (outer F L) e.2
  have small := crossing e.2
  by_cases h : deg (outer F L) e.2 ≤ deg (Anc F L) e.2
  · omega
  by_cases ez : e.2 = z
  · rw [ez,two]
    rw [ez] at bd
    obtain ⟨a,ha,b,hb,ne,ma,mb⟩ := marks
    let A := (rest F L R).filter (fun d => d.2 = z)
    let B : Finset (Point × Point) := {(a,z),(b,z)}
    have size : B.card = 2 := by simp [B,ne]
    have off : Disjoint A B := by
      apply disjoint_left.mpr
      intro t ht k
      have m := (mem_filter.mp (mem_filter.mp ht).1).2
      rcases mem_insert.mp k with rfl|v
      · exact m ma
      rw [mem_singleton.mp v] at m
      exact m mb
    have incl : A ∪ B ⊆ (E F L).filter (fun d => d.2 = z) := by
      intro t ht
      rcases mem_union.mp ht with h|k
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      rcases mem_insert.mp k with rfl|v
      · obtain ⟨i,hi⟩ := ma
        exact mem_filter.mpr ⟨(q.valid a ha _ hi).1,rfl⟩
      rw [mem_singleton.mp v]
      obtain ⟨i,hi⟩ := mb
      exact mem_filter.mpr ⟨(q.valid b hb _ hi).1,rfl⟩
    have lim := card_le_card incl
    rw [card_union_of_disjoint off,size] at lim
    change BKW.degR (rest F L R) z + 2 ≤ BKW.degR (E F L) z at lim
    omega
  have le : deg (outer F L) e.2 ≤ 1 := small.resolve_right (fun k => ez k.1)
  have want : e.2 ∈ wants F L := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,by omega⟩,by omega⟩
  obtain ⟨a,ma,mk⟩ := cut _ want ez
  have strict : BKW.degR (rest F L R) e.2 < BKW.degR (E F L) e.2 := by
    apply card_lt_card
    refine ⟨sub,?_⟩
    intro inc
    have mem : (a,e.2) ∈ rest F L R := (mem_filter.mp (inc (mem_filter.mpr ⟨ma,rfl⟩))).1
    exact (mem_filter.mp mem).2 mk
  omega




end EFL13M33Three.QuadNine
