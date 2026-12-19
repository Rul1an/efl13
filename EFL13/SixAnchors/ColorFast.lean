module
public import EFL13.SixAnchors.ColorKernel
@[expose] public section

namespace EFLSixAnchors
open EFLTree EFLTwoFivesTwoQuads

namespace EflAux0364
def singletonMasks : List Nat := (List.range 13).map (2 ^ ·)

end EflAux0364
open EflAux0364 (singletonMasks)
private theorem overlap_one_has_singleton {a b : Nat} (h : overlap 13 a b = 1) :
    (a &&& b) % 2^13 ∈ singletonMasks := by
  let L := (List.range 13).filter (fun i => a.testBit i && b.testBit i)
  have size : L.length = 1 := h
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp size
  have membership (j : Nat) :
      j ∈ L ↔ j < 13 ∧ a.testBit j = true ∧ b.testBit j = true := by
    simp [L]
  have mask_eq : (a &&& b) % 2^13 = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_two_pow]
    have eq := membership j
    rw [hi,List.mem_singleton] at eq
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact eq.symm.trans eq_comm
  rw [mask_eq]
  have hiL : i ∈ L := hi ▸ List.mem_singleton_self i
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr ((membership i).mp hiL).1,rfl⟩

namespace EflAux0364
def fastLeaf (active : List Nat) (classes : List (List Nat)) : Bool :=
  decide (classes.length ≤ 13) &&
  active.all (classes.flatten.contains ·) &&
  classes.all (fun group => group.all (fun a => group.all (fun b =>
    a == b || !(singletonMasks.contains ((a &&& b) % 2^13)))))

end EflAux0364
open EflAux0364 (fastLeaf)
private theorem leaf_imp {active : List Nat} {classes : List (List Nat)} (ok : fastLeaf active classes = true) :
    leafCheck active classes = true := by
  simp only [fastLeaf,Bool.and_eq_true] at ok
  obtain ⟨⟨size,covered⟩,conflicts⟩ := ok
  simp only [leafCheck,Bool.and_eq_true]
  refine ⟨⟨size,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩
  · intro a ha
    have am : a ∈ classes.flatten := List.contains_iff_mem.mp (List.all_eq_true.mp covered a ha)
    obtain ⟨g,gg,ag⟩ := List.mem_flatten.mp am
    exact List.any_eq_true.mpr ⟨g,gg,List.contains_iff_mem.mpr ag⟩
  · intro group hg
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    by_cases same : a = b
    · simp [same]
    by_cases one : overlap 13 a b = 1
    · have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp conflicts _ hg) _ ha) _ hb
      simp [same] at h
      exact (h (overlap_one_has_singleton one)).elim
    · simp [same,one]

/-- Fast leaf checking compares active masks with the flattened color classes,
and uses the one-bit intersection criterion. Splits are the original EFL splits. -/
def fastAccepted (active : List Nat) : Tree → Bool
  | .leaf p => fastLeaf active p
  | .split p y n =>
      fastAccepted (active.filter (keepWith 13 p)) y &&
      fastAccepted (active.filter (fun m => m != p)) n

theorem fastAccepted_imp (t : Tree) :
    ∀ active, fastAccepted active t = true → accepted active t = true := by
  induction t with
  | leaf c => exact fun _ h => leaf_imp h
  | split p y n iy ino =>
    intro active ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨iy _ l, ino _ r⟩

theorem fastAccepted_sound {F : Nat → Prop} (lin : EFLTree.Linear 13 F)
    (t : Tree) (active : List Nat) (cover : ∀ a, F a → a ∈ active)
    (ok : fastAccepted active t = true) : EFLTree.Colourable 13 13 F :=
  accepted_sound lin t active cover (fastAccepted_imp t active ok)

end EFLSixAnchors
