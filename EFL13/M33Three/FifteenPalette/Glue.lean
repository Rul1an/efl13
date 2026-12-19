module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
section
variable (covered : entries.map Prod.fst = pairings (List.range 10))
    (validated : parts.all (fun rs => rs.all (fun r => usable r && compatible r)) = true)
include covered validated
private theorem lookup {p : Pairing} (hp : p ∈ pairings (List.range 10)) :
    ∃ r ∈ entries, r.1 = p ∧ usable r = true ∧ compatible r = true := by
  rw [← covered] at hp
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,h⟩ := List.mem_flatten.mp hr
  exact ⟨r,hr,eq,Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp validated b hb) r h)⟩

theorem common_of_checks {p q : Pairing} (hp : p ∈ pairings (List.range 10))
    (hq : q ∈ pairings (List.range 10)) :
    ∃ l ∈ menu, legal l = true ∧ rainbow l p = true ∧ rainbow l q = true := by
  obtain ⟨r,_,rfl,u,c⟩ := lookup covered validated hp
  obtain ⟨s,hs,rfl,v,_⟩ := lookup covered validated hq
  have sm : s.2 ∈ masks := all_masks ▸ List.mem_map_of_mem (f := Prod.snd) hs
  have nz := of_decide_eq_true (show decide (r.2 &&& s.2 ≠ 0) = true from
    List.all_eq_true.mp c _ sm)
  obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero nz
  rw [Nat.testBit_and] at hj
  obtain ⟨bj,bk⟩ := Bool.and_eq_true_iff.mp hj
  obtain ⟨lt,ru⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨_,sv⟩ := Bool.and_eq_true_iff.mp v
  have jlt : j < menu.length := by
    by_contra! h
    have le : 2^menu.length ≤ 2^j := Nat.pow_le_pow_right (by decide) h
    have f := Nat.testBit_lt_two_pow ((of_decide_eq_true lt).trans_le le)
    rw [bj] at f
    cases f
  have jm : j ∈ List.range menu.length := List.mem_range.mpr jlt
  have lm : menu[j]! ∈ menu := by simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem jlt]
  refine ⟨_,lm,List.all_eq_true.mp menu_ok _ lm,?_,?_⟩
  · simpa [bj] using List.all_eq_true.mp ru _ jm
  · simpa [bk] using List.all_eq_true.mp sv _ jm
end
end EFL13M33Three.FifteenPalette
