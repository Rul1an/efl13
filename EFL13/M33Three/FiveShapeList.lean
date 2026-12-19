module
public import EFL13.M33Three.FiveShape

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW

def grid : List Shape :=
  (List.range 5).flatMap fun n =>
    (List.range 3).flatMap fun a =>
      (List.range 3).flatMap fun b =>
        (List.range 3).flatMap fun c =>
          (List.range 3).map fun d => ⟨n,a,b,c,d⟩

def frames := grid.filter fun p => decide (good p)

theorem covered (p : Shape) (h : good p) : p ∈ frames := by
  obtain ⟨n,a,b,c,d⟩ := p
  simp only [good] at h
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
  exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
      ⟨b,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
        ⟨c,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩⟩⟩⟩⟩

def rightCounts (p : Shape) := ∀ z, pop (code p) z = want p z
instance (p : Shape) : Decidable (rightCounts p) := by unfold rightCounts; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem correct : frames.all (fun p => decide (rightCounts p)) = true := by decide +kernel

theorem normalize {A B C : Line} (ha : A.card = 2) (hb : B.card = 4) (hc : C.card = 4) :
    ∃ p ∈ frames, good p ∧ ∃ e : Equiv.Perm Point, ∀ x, flags A B C (e x) = code p x := by
  obtain ⟨p,h,v⟩ := profile ha hb hc
  have hp := covered p h
  have u : rightCounts p := of_decide_eq_true (List.all_eq_true.mp correct _ hp)
  exact ⟨p,hp,h,same (fun z => (u z).trans (v z).symm)⟩
end EFL13M33Three.FiveBoard
