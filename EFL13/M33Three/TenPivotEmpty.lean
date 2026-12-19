module
public import EFL13.M33Three.TenLinkedResidual

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Finset

set_option maxRecDepth 8192
def conflicts (D : Family) (L : Line) := D.filter (fun M => L ≠ M ∧ 1 < (L ∩ M).card)
def collision (D : Family) : Bool := !((D.filter (fun L => (conflicts D L).Nonempty)) == ∅)
def emptyFour (xs : List Nat) : Bool :=
  ((decoded xs).powersetCard 4 |>.filter (fun D => collision D=false)) == ∅

theorem excluded {xs : List Nat} (ok : emptyFour xs=true) {D : Family} (size : D.card=4)
    (sub : D ⊆ decoded xs) (lin : Linear D) : False := by
  have no (L : Line) (hl : L ∈ D) : ¬ (conflicts D L).Nonempty := by
    rintro ⟨M,hm⟩
    obtain ⟨inside,ne,over⟩ := mem_filter.mp hm
    exact (Nat.not_lt_of_ge (lin L hl M inside ne)) over
  have emp : D.filter (fun L => (conflicts D L).Nonempty) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro L h
    obtain ⟨inside,w⟩ := mem_filter.mp h
    exact no L inside w
  have bad : collision D=false := by simp [collision,emp]
  simp [emptyFour] at ok
  exact Bool.noConfusion (bad.symm.trans (ok sub size))
def emptyJobs : List (Nat × Nat × List Nat) := [
(0,536,[2564, 3076, 4612, 5124]),
(0,2564,[28, 5124]),
(0,28,[]),
(1,2116,[56, 4228, 4356, 4612, 5124, 5184, 5248, 5376, 5632]),
(1,2308,[56, 4164, 4228, 4612, 5124, 5184, 5248, 5376, 5632]),
(1,4164,[56, 5248, 5376, 5632]),
(1,4356,[56, 5184, 5248, 5632]),
(1,5184,[56]),
(1,5376,[56]),
(1,56,[5124]),
(1,5124,[]),
(2,644,[1284, 2308, 4356, 5124, 5248, 5376, 5632]),
(2,1284,[1664, 2180, 2564, 2688, 4228, 4612, 4736, 5248, 5632]),
(2,1664,[2308, 2564, 4356, 4612, 5376]),
(2,2564,[1156, 4356, 4736, 5376, 5632]),
(2,4736,[1156, 2308]),
(2,1156,[2308, 4612]),
(2,2308,[4612]),
(2,4612,[]),
(3,2688,[4612, 4616, 4624, 4640, 4672, 4864, 5124, 5248, 5376]),
(3,4616,[2564, 5124]),
(3,2564,[4736, 4864, 5124]),
(3,4736,[]),
(3,4612,[]),
(4,2688,[4612, 4616, 4624, 4640, 4672, 4864, 5124, 5248, 5376]),
(4,4616,[2564, 5124]),
(4,2564,[4736, 4864, 5124]),
(4,4736,[]),
(4,4612,[]),
(5,4616,[1284, 2308, 2564, 4356, 5124, 5136, 5152, 5184, 5248, 5376]),
(5,5128,[1284, 2308, 2564, 4356, 4612]),
(5,1284,[2564, 4612]),
(5,2308,[4612, 5124, 5376]),
(5,2564,[4356, 5124, 5376]),
(5,4356,[]),
(5,4612,[5376]),
(5,5124,[]),
(5,5376,[]),
(6,2568,[5124, 5128, 5136, 5152, 5184, 5248, 5376]),
(6,2564,[5124])]
set_option maxHeartbeats 0 in
theorem checked : emptyJobs.all (fun r => emptyFour r.2.2)=true := by decide +kernel
theorem impossible {a b : Nat} {xs : List Nat} (mem : (a,b,xs) ∈ emptyJobs) :
    ∀ D : Family, D.card=4 → D ⊆ decoded xs → Linear D → False :=
  fun _ size sub lin => excluded (List.all_eq_true.mp checked _ mem) size sub lin
theorem live_control : emptyFour [28, 164, 200, 304]=false := by decide +kernel
end EFL13M33Three.TenPivot
