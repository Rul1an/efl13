module
public import EFL13.M33Three.ReciprocalTwoBatchOddMax
public import EFL13.M33Three.ReciprocalTwoBatchCrossAudit
@[expose] public section
namespace EFL13M33Three.QuadNine
open EFL13Geometry (Family count)
open EFL13Completion Walk8 Mono39
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

def fewCross := junctions.filter fun v => decide (v.2 < 4)
def manyCross := junctions.filter fun v => decide (4 ≤ v.2)

theorem tabulate : fewCross.length = 15 ∧ manyCross.length = 30 ∧
    fewCross = (List.range 9).flatMap (fun i =>
      if i < 6 then [(8+i,2),(8+i,3)] else [(8+i,3)]) ∧
    (manyCross.all fun v => decide (v.1 ≤ 17 ∧ 4 ≤ v.2 ∧ v.2 ≤ 6)) = true ∧
    [lev4.length,lev5.length,lev6.length] = [11,19,34] ∧
    lev4.Nodup ∧ lev5.Nodup ∧ lev6.Nodup := by decide +kernel

structure SharedBanks : Prop where
  four : MaxBank 4 lev4
  five : MaxBank 5 lev5
  six : MaxBank 6 lev6

def ShortCross := ∀ v ∈ fewCross, AtCross v.1 v.2

theorem bankRoute (banks : SharedBanks) (short : ShortCross) :
    ∀ v ∈ junctions, AtCross v.1 v.2 := by
  intro v hv
  by_cases e : v.2 < 4
  · exact short v (List.mem_filter.mpr ⟨hv,decide_eq_true e⟩)
  have incl : v ∈ manyCross := List.mem_filter.mpr ⟨hv,decide_eq_true (by omega)⟩
  have p := of_decide_eq_true (List.all_eq_true.mp tabulate.2.2.2.1 v incl)
  intro S ht hs _
  exact S.odd456 (by rw [ht]; exact p.1) (by rw [hs]; exact p.2.1)
    (by rw [hs]; exact p.2.2) banks.four banks.five banks.six

theorem colliding {F : Family} {L : LL.Line} (h : ¬ Separated F L) : Crossing F L := by
  by_contra no
  apply h
  intro M m cm dm N n cn dn ne
  by_contra bad
  exact no ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,dm⟩,cm⟩,
    N, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨n,dn⟩,cn⟩,ne,bad⟩

theorem shortOfTwoThree
    (two : ∀ {F : Family} {L : LL.Line}, Quad F L → (outer F L).card = 2 →
      Crossing F L → count F 3 ≤ 13 → Colorable F)
    (three : ∀ {F : Family} {L : LL.Line}, Quad F L → (outer F L).card = 3 →
      Crossing F L → count F 3 ≤ 16 → Colorable F) : ShortCross := by
  have limits : (fewCross.all fun v => decide ((v.2 = 2 ∧ v.1 ≤ 13) ∨ (v.2 = 3 ∧ v.1 ≤ 16))) = true := by
    decide +kernel
  intro v hv F L S ht hs meet
  rcases of_decide_eq_true (List.all_eq_true.mp limits v hv) with ⟨k,le⟩|⟨k,le⟩
  · exact two S (hs.trans k) (colliding meet) (ht.le.trans le)
  exact three S (hs.trans k) (colliding meet) (ht.le.trans le)

end EFL13M33Three.QuadNine
