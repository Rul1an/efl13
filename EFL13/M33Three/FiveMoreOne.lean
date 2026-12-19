module
public import EFL13.M33Three.FiveMoreSplit
public import EFL13.M33Three.FiveMoreRepair

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line}
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem coverLight (full : Full) (S : Sparse F L) (many : 8 ≤ EFL13Geometry.count F 3)
    (one : (outer F L).card = 1) (lo : 3 ≤ (light F L).card) : Colorable F := by
  obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
    (fun X h u => (S.cap X h u).trans (by decide))
  let k := q.symm.toEmbedding.trans j
  have eq : projected k F = sys r.2 := (reindex q j F).trans canon
  have H : SparseFrame F L k := ⟨S,fun x => out (q.symm x)⟩
  have key : ∀ t ∈ allSpaces, (∀ b ∈ sys t.2, b.card ≤ 3) → (trip (sys t.2)).card=1 →
      t.2 = F67.input := by decide +kernel
  have e := key r mem (by rw [← eq];exact H.limit) (by rw [← eq,H.tripCount,one])
  have data := F67.result
  have two := pairSupply full
  have single := singleSupply full
  have twin := twins
  rw [e] at eq
  rw [← eq] at data two single twin
  have w := exactBudget S
  have := splitLight F L
  by_cases three : (light F L).card = 3
  · by_cases few : (singleA F L).card ≤ 1
    · exact threeRepair H two three few
    exact data.repairOne H lo three.le (by omega)
  by_cases four : (singleA F L).card = 4
  · exact fourSingles H twin (by omega) four
  exact fourRepair H single (by omega) (by omega)

theorem coverOne (full : Full) (S : Sparse F L) (many : 8 ≤ EFL13Geometry.count F 3)
    (one : (outer F L).card = 1) : Colorable F := by
  by_cases lo : 3 ≤ (light F L).card
  · exact coverLight full S many one lo
  apply apartFew S.g.linear S.g.size S.hl S.five S.cap _ (by omega)
  rw [outEq]
  intro M m N n ne
  exact (ne (card_le_one.mp one.le _ m _ n)).elim


end EFL13M33Three.Vacancy.Flex.More
