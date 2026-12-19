module
public import EFL13.M33Three.FourGuardStep
public import EFL13.M33Three.FourInk
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
def tint : List Nat → Nat → List Entry
  | [],_ => []
  | t::ts,k => (t,Fin.ofNat 13 (k%12)) :: tint ts (k/12)

theorem colours (ts : List Nat) (k : Nat) : (tint ts k).map Prod.fst = ts := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih => simp [tint,ih]

def painted (ms : List Nat) (r : Ticket) : Batch := ⟨tint ms r.1,r.2⟩

def goodGuard (z : Line) (ms : List Nat) (r : Ticket) :=
  (scan 0 (tint ms r.1) && (tint ms r.1).all (validEdge z)) && r.2.all (fun e => decide (e.2.val < 11) && allowed (tint ms r.1) e.1 e.2)

theorem decodeGuard (z : Line) {ms core : List Nat} (eq : MaskCompletion.filled core = ms)
    (sizes : ms.all (fun t => decide (2 ≤ (line t).card)) = true)
    (rs : List Ticket) (ok : rs.all (goodGuard z ms) = true) :
    (rs.map (painted ms)).all (tagged core z) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  obtain ⟨check,extra⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  obtain ⟨check0,small⟩ := Bool.and_eq_true_iff.mp check
  change r.2.all _ = true at extra
  simp only [tagged,batchOK,painted,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨valid_scan check0,by rw [colours,eq]⟩,?_⟩,?_⟩,small⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro e he
    have mem : e.1 ∈ ms := colours ms r.1 ▸ List.mem_map_of_mem (f:=Prod.fst) he
    exact List.all_eq_true.mp sizes _ mem
  · exact List.all_eq_true.mpr fun e he => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp extra e he)).2
  exact List.all_eq_true.mpr fun e he => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp extra e he)).1
end EFL13M33Three.FourSpare
