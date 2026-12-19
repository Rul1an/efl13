module
public import EFL13.M33Three.QuadNineRowSeparated
public import EFL13.M33Three.QuadNineSevenUp
public import EFL13.M33Three.QuadNineRowCensus
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 6000000

def junctions : List (ℕ × ℕ) :=
  (List.range 10).flatMap fun i =>
    (List.range 7).filterMap fun s =>
      if 2 ≤ s ∧ (s = 2 → i < 6) ∧ (s = 3 → i < 9) then some (8+i,s) else none

theorem junctions_exact : junctions.length = 45 ∧ junctions.Nodup ∧
    ([2,3,4,5,6].map fun s => (junctions.filter (fun v => v.2 == s)).length)
      = [6,9,10,10,10] ∧
    (junctions.all fun v => decide ((v.2,false) ∈ Census.rest v.1)) = true := by
  decide +kernel

def AtCross (t s : ℕ) := ∀ {F : Family} {L : Line}, Quad F L →
    count F 3 = t → (outer F L).card = s → ¬ Separated F L → Colorable F

theorem reduced_cross {F : Family} {L : Line} (S : Quad F L) (hi : count F 3 ≤ 17)
    (fail : ¬ Colorable F) : ¬ Separated F L ∧ (count F 3,(outer F L).card) ∈ junctions := by
  have meeting : ¬ Separated F L :=
    fun d => fail (NineRows.separatedClosed S.g.size S.g.linear S.hl S.four S.cap S.many d)
  have low : 2 ≤ (outer F L).card := by
    by_contra! h
    apply meeting
    intro M m cm dm N n cn dn ne
    exact (ne (card_le_one.mp (show (outer F L).card ≤ 1 by omega)
      M (mem_filter.mpr ⟨mem_filter.mpr ⟨m,dm⟩,cm⟩)
      N (mem_filter.mpr ⟨mem_filter.mpr ⟨n,dn⟩,cn⟩))).elim
  have high : (outer F L).card < 7 := lt_of_not_ge fun n => fail (S.sevenUp n)
  have m := S.many
  have two : (outer F L).card = 2 → count F 3 - 8 < 6 := by
    intro e
    by_contra! bad
    exact fail (S.atMostTwo (by omega) e.le)
  have three : (outer F L).card = 3 → count F 3 - 8 < 9 := by
    intro e
    by_contra! bad
    exact fail (seventeenAtMostThree S.g.size S.g.linear S.hl S.four S.cap (by omega) e.le)
  refine ⟨meeting, List.mem_flatMap.mpr ⟨count F 3 - 8,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_filterMap.mpr
  refine ⟨(outer F L).card,List.mem_range.mpr high,?_⟩
  rw [ite_eq_left ⟨low,two,three⟩,show 8+(count F 3-8) = count F 3 by omega]

theorem close_cross (h : ∀ v ∈ junctions, AtCross v.1 v.2)
    {F : Family} {L : Line} (S : Quad F L) (hi : count F 3 ≤ 17) : Colorable F := by
  by_contra fail
  obtain ⟨meet,mem⟩ := reduced_cross S hi fail
  exact fail (h _ mem S rfl rfl meet)

end EFL13M33Three.QuadNine
