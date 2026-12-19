module
public import EFL13.M33Three.ReciprocalTwoBatchOnly39
public import EFL13.M33Three.ReciprocalTwoBatchRangeTwo
public import EFL13.M33Three.QuadNineLeanCoreFinishX05
@[expose] public section

namespace EFL13M33Three.QuadNine
open Walk8 Mono39 EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def dropSolved (rows known : Layer) := rows.filter fun t => decide (t ∉ known)

theorem restoreBank {rows known : Layer} {s : ℕ}
    (proof : ∀ t ∈ known, UniversalShort t)
    (tail : MaxBank s (dropSolved rows known)) : MaxBank s rows := by
  intro t h
  by_cases k : t ∈ known
  · intro T ls tri U valid _ _ _
    obtain ⟨c,W,work,fits,G,ready⟩ := proof t k T ls tri U valid.rows valid.sub valid.apart
    exact ofShort work fits G ready
  exact tail t (List.mem_filter.mpr ⟨h,decide_eq_true k⟩)

theorem restore39 {rows known : Layer}
    (proof : ∀ t ∈ known, UniversalShort t)
    (tail : ∀ t ∈ dropSolved rows known, Entry39 t) : ∀ t ∈ rows, Entry39 t := by
  intro t h
  by_cases k : t ∈ known
  · exact fromUniversal (proof t k)
  exact tail t (List.mem_filter.mpr ⟨h,decide_eq_true k⟩)

def fresh05 : Layer := [[14,176,193,276,296,322]]
theorem solved05 : ∀ t ∈ fresh05, UniversalShort t := by
  intro t h
  have eq : t = [14,176,193,276,296,322] := List.mem_singleton.mp h
  exact eq.symm ▸ ShortPack.C05.solved

def universal25 := readySix ++ fresh05
def left25 := dropSolved leftSix fresh05
def left39 := dropSolved nine39 fresh05

theorem exact25 : universal25.Nodup ∧ universal25.length = 25 ∧
    left25 = dropSolved lev6 universal25 ∧ left25.length = 9 ∧
    left39 = dropSolved left25 [extra39] ∧ left39.length = 8 ∧
    (universal25.all fun t => decide (t ∈ lev6)) = true ∧
    c2.length + c3.length + lev4.length + lev5.length + left25.length = 44 := by
  decide +kernel

theorem massEleven (tail : ∀ t ∈ left39, Entry39 t) : MaximalEleven :=
  pack39 (restore39 solved05 tail)

theorem remainingSix (tail : MaxBank 6 left25) : MaxBank 6 lev6 :=
  reuse24 (restoreBank solved05 tail)

theorem remainingOdd (first : OddTwo.Cover 6) (tail : TwoTail)
    (three : MaxBank 3 c3) (four : MaxBank 4 lev4) (five : MaxBank 5 lev5)
    (six : MaxBank 6 left25) : ∀ v ∈ junctions, AtCross v.1 v.2 :=
  bankRoute ⟨four,five,remainingSix six⟩ (directShort first tail three)

end EFL13M33Three.QuadNine
