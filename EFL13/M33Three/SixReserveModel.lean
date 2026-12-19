module
public import EFL13.M33Three.FreeTransport
public import EFL13.M33Three.QuadSixABExact
@[expose] public section

namespace EFL13M33Three.SixAB.Reserve
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Finset

def modelOK (j : Nat) :=
  (anchors j).all (whole j).contains &&
  (whole j).all (fun m => (anchors j).contains m || decide ((line m).card ≤ 2)) &&
  (List.finRange 13).all (fun x => (List.finRange 13).all (fun y =>
    x == y || (whole j).any (fun m => m.testBit x.val && m.testBit y.val)))

theorem model {j : Nat} (ok : modelOK j = true) : Covers (decoded (whole j)) ∧
    ∀ L : Line, 3 ≤ L.card → (L ∈ decoded (anchors j) ↔ L ∈ decoded (whole j)) := by
  simp only [modelOK,Bool.and_eq_true] at ok
  have inside {L : Line} {ls : List Nat} : L ∈ decoded ls ↔ ∃ m ∈ ls, line m = L := by simp [decoded]
  constructor
  · intro x y ne
    have r := List.all_eq_true.mp (List.all_eq_true.mp ok.2 x (List.mem_finRange _)) y (List.mem_finRange _)
    rcases Bool.or_eq_true_iff.mp r with eq | hit
    · exact False.elim (ne (beq_iff_eq.mp eq))
    · obtain ⟨m,hm,both⟩ := List.any_eq_true.mp hit
      obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨line m,inside.mpr ⟨m,hm,rfl⟩,mem_line.mpr hx,mem_line.mpr hy⟩
  · intro L hl
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := inside.mp h
      exact inside.mpr ⟨m,List.contains_iff_mem.mp (List.all_eq_true.mp ok.1.1 m hm),rfl⟩
    · intro h
      obtain ⟨m,hm,rfl⟩ := inside.mp h
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok.1.2 m hm) with old | tiny
      · exact inside.mpr ⟨m,List.contains_iff_mem.mp old,rfl⟩
      · have := of_decide_eq_true tiny
        omega
end EFL13M33Three.SixAB.Reserve
