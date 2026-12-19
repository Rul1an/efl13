module
public import EFL13.M33Three.FourScan
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
abbrev Ticket := Nat × List Entry

def batch (ms : List Nat) (r : Ticket) : Batch := ⟨paint ms r.1,r.2⟩

def good (ms : List Nat) (r : Ticket) :=
  scan 0 (paint ms r.1) && r.2.all (fun e => decide (e.2.val < 11) && allowed (paint ms r.1) e.1 e.2)

theorem decode {ms core : List Nat} (eq : MaskCompletion.filled core = ms)
    (sizes : ms.all (fun t => decide (2 ≤ (line t).card)) = true)
    (rs : List Ticket) (ok : rs.all (good ms) = true) :
    (rs.map (batch ms)).all (validBook core) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  obtain ⟨check,extra⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  change scan 0 (paint ms r.1) = true at check
  change r.2.all _ = true at extra
  simp only [validBook,batchOK,batch,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨valid_scan check,by rw [masks,eq]⟩,?_⟩,?_⟩,limit _ _⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro e he
    have mem : e.1 ∈ ms := masks ms r.1 ▸ List.mem_map_of_mem (f:=Prod.fst) he
    exact List.all_eq_true.mp sizes _ mem
  · exact List.all_eq_true.mpr fun e he => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp extra e he)).2
  exact List.all_eq_true.mpr fun e he => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp extra e he)).1
end EFL13M33Three.FourSpare
