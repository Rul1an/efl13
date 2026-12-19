module
public import EFL13.M33Three.ReciprocalTwoBatchOddFastRows
public import EFL13.M33Three.ReciprocalTwoBatchLongFits18
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
open Finset LL NineRows OrbitRows OddFour.Tables
open EFL13Geometry (Family)
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option Elab.async false

/-- A list of extra edge candidates need only be sound. -/
def stalls (E t : Rep) : Bool :=
  E.all fun m => !(t.all fun n => m &&& n == 0)

def legalEdge (r : Rep) (m : ℕ) : Prop :=
  let e := EFLMask.decode 13 m
  e ⊆ firstNine ∧ e.card = 2 ∧ ∀ M ∈ base r, ¬ e ⊆ M

private theorem separately {m n : ℕ} (h : m &&& n == 0) :
    Disjoint (EFLMask.decode 13 m) (EFLMask.decode 13 n) := by
  apply disjoint_left.mpr
  intro i hi hj
  have good : (m &&& n).testBit i.val = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  rw [eq_of_beq h,Nat.zero_testBit] at good
  contradiction

theorem stalls_of_maximal {r E t : Rep} (sound : ∀ m ∈ E, legalEdge r m)
    (stuck : ¬ MayAdd (base r) (base t)) : stalls E t = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨inside,two,free⟩ := sound m hm
  have no : (t.all fun n => m &&& n == 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro fresh
    apply stuck
    refine ⟨EFLMask.decode 13 m,mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨inside,two⟩,free⟩)),inside,two,?_⟩
    intro e he
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact separately (List.all_eq_true.mp fresh n hn)
  change (!(t.all fun n => m &&& n == 0)) = true
  exact congrArg Bool.not no

theorem needLists {r E : Rep} {big small : Layer}
    (tr : ∀ M ∈ base r, M.card = 3)
    (sound : ∀ m ∈ E, legalEdge r m)
    (eq3 : fastRows r 3 = small)
    (eq4 : fastRows r 4 ++ small.filter (stalls E) = big) :
    (∀ A, Need (base r) 4 A → A ∈ big.map base) ∧
    (∀ A, Need (base r) 3 A → A ∈ small.map base) := by
  rw [fastRowsEq] at eq3 eq4
  constructor
  · rintro A ⟨row,sub,done⟩
    rw [← eq4]
    rcases done with full | ⟨three,stuck⟩
    · obtain ⟨t,mt,eq⟩ := OrbitRows.cover tr row sub full
      exact List.mem_map.mpr ⟨t,List.mem_append.mpr (.inl mt),eq.symm⟩
    obtain ⟨t,mt,rfl⟩ := OrbitRows.cover tr row sub three
    rw [eq3] at mt
    exact List.mem_map.mpr ⟨t,List.mem_append.mpr (.inr
      (List.mem_filter.mpr ⟨mt,stalls_of_maximal sound stuck⟩)),rfl⟩
  rintro A ⟨row,sub,done⟩
  have sz : A.card = 3 := done.elim id And.left
  obtain ⟨t,mt,eq⟩ := OrbitRows.cover tr row sub sz
  rw [eq3] at mt
  exact List.mem_map.mpr ⟨t,mt,eq.symm⟩


theorem edgeLegal : ∀ m ∈ edges, legalEdge Words.roots m := by
  have check : edges.all (fun m =>
    let e := EFLMask.decode 13 m
    decide (e ⊆ firstNine) && decide (e.card = 2) &&
    Words.roots.all (fun n => !(decide (e ⊆ EFLMask.decode 13 n)))) = true := by decide +kernel
  intro m hm
  have z := List.all_eq_true.mp check m hm
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not] at z
  refine ⟨z.1.1,z.1.2,?_⟩
  intro M hM
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hM)
  exact z.2 n hn

theorem concreteEdges : EFLOuter.gen Words.roots 9 2 511 = edges := by decide +kernel

theorem exactThirds : fastRows Words.roots 3 = thirds := by
  unfold fastRows
  rw [concreteEdges]
  decide +kernel

theorem exactWide : fastRows Words.roots 4 ++ thirds.filter (stalls edges) = wide := by
  unfold fastRows
  rw [concreteEdges]
  decide +kernel

theorem coverWide : ∀ A, Need (base Words.roots) 4 A → A ∈ wide.map base :=
  (needLists Words.tri edgeLegal exactThirds exactWide).1

theorem coverThirds : ∀ A, Need (base Words.roots) 3 A → A ∈ thirds.map base :=
  (needLists Words.tri edgeLegal exactThirds exactWide).2

theorem coverFull : ∀ A, Full (base Words.roots) A → A ∈ wide.map base :=
  fun A h => coverWide A ⟨h.1,h.2.1,Or.inl h.2.2⟩

theorem coverPrefix : ∀ A, Full (base Words.roots) A → A ∈ (wide.take 30).map base := by
  rintro A ⟨row,sub,sz⟩
  obtain ⟨t,mt,eq⟩ := OrbitRows.cover Words.tri row sub sz
  have count := congrArg List.length exactWide
  have tail : (thirds.filter (stalls edges)).length = 50 := by decide +kernel
  rw [List.length_append,tail,wideSize] at count
  have len : (fastRows Words.roots 4).length = 30 := Nat.add_right_cancel count
  rw [← exactWide,List.take_left' len,fastRowsEq]
  exact List.mem_map.mpr ⟨t,mt,eq.symm⟩


end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
