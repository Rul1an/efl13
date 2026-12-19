module
public import EFL13.M33Three.TenLinkedFourRoute
public import EFL13.M33Three.TenPivotRoot04Physical13
public import EFL13.M33Three.TenPivotRoot05Physical16
public import EFL13.M33Three.TenPivotRoot06Physical04
public import EFL13.M33Three.TenPivotRoot01Physical25
public import EFL13.M33Three.TenPivotRoot02Physical17
public import EFL13.M33Three.TenPivotRoot03Physical13
public import EFL13.M33Three.TenPivotRoot00Physical10
public import EFL13.M33Three.TenQuartet43R04.Physical
public import EFL13.M33Three.TenQuartet43R05.Physical
public import EFL13.M33Three.TenQuartet43R06.Physical
public import EFL13.M33Three.TenQuartet43R07.Physical
public import EFL13.M33Three.TenQuartet43R08.Physical
public import EFL13.M33Three.TenQuartet43R01.Physical
public import EFL13.M33Three.TenQuartet43R02.Physical
public import EFL13.M33Three.TenQuartet43R03.Physical
public import EFL13.M33Three.TenQuartet43R00.Physical

@[expose] public section
namespace EFL13M33Three.TenQuartetTransferc365fee14d
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth Triangle
structure Books : Prop where

theorem reduce {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b)
    (mem : (degree Q a,degree Q b) ∈ ([(4,3),(3,3)] : List (Nat × Nat)))
    {s : State} (hs : s ∈ roots (degree Q a) (degree Q b)) (frame : Frame Q a b s)
    (_books : Books) : Colorable Q := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db⟩|⟨da,db⟩
  · rw [da,db] at hs
    change s ∈ layer4_2 at hs
    simp only [layer4_2,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenQuartet43R04.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R05.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R06.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R07.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R08.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R01.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R02.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R03.physical lin t sz cap h (by omega) frame
    · exact TenQuartet43R00.physical lin t sz cap h (by omega) frame
  · rw [da,db] at hs
    change s ∈ layer3_2 at hs
    simp only [layer3_2,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenPivotRoot04Physical13.physical lin t sz cap h (by omega) frame (by simp [TenPivotRoot04Physical13.Remaining,TenPivotRoot04Physical13.leftOver])
    · exact TenPivotRoot05Physical16.physical lin t sz cap h (by omega) frame (by simp [TenPivotRoot05Physical16.Remaining,TenPivotRoot05Physical16.leftOver])
    · exact TenPivotRoot06Physical04.physical lin t sz cap h (by omega) frame (by simp [TenPivotRoot06Physical04.Remaining,TenPivotRoot06Physical04.leftOver])
    · exact TenPivotRoot01Physical25.physical lin t sz cap h (by omega) frame (by simp [TenPivotRoot01Physical25.Remaining,TenPivotRoot01Physical25.leftOver])
    · exact TenPivotRoot02Physical17.physical lin t sz cap h (by omega) frame (by simp [TenPivotRoot02Physical17.Remaining,TenPivotRoot02Physical17.leftOver])
    · exact TenPivotRoot03Physical13.physical lin t sz cap h (by omega) frame (by simp [TenPivotRoot03Physical13.Remaining,TenPivotRoot03Physical13.leftOver])
    · exact TenPivotRoot00Physical10.physical lin t sz cap h (by omega) frame (by simp [TenPivotRoot00Physical10.Remaining,TenPivotRoot00Physical10.leftOver])
end EFL13M33Three.TenQuartetTransferc365fee14d
