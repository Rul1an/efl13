module
public import EFL13.M33Three.ReciprocalTwoBatchLongNeededBridge
public import EFL13.M33Three.ReciprocalTwoBatchLongCombine11
public import EFL13.M33Three.ReciprocalTwoBatchLongCombineThree
public import EFL13.M33Three.ReciprocalTwoBatchLongCombine19
public import EFL13.M33Three.ReciprocalTwoBatchSixBands
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL NineRows OrbitRows Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer deg)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option Elab.async false

/-- Only legal original rows require a plan. At each root we may reuse
    the older all-tuples table or use the smaller bank of necessary pairs. -/
def Usable (layer : Layer) : Prop :=
  ∀ t ∈ layer, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
    Linear T ∧ (Table T ∨ NeededBank T)

theorem reuseTables {layer : Layer} (h : LongTables layer) : Usable layer := by
  intro t ht T ls tr
  obtain ⟨lin,tab⟩ := h t ht T ls tr
  exact ⟨lin,Or.inl tab⟩

theorem useRoots {layer : Layer} (clearAll : layer.all clear = true)
    (listed : layer.all OddFour.Cells.Pilot4.fastBase = true)
    (banks : ∀ t ∈ layer, Table (base t) ∨ NeededBank (base t)) :
    Usable layer := by
  intro t ht T ls _
  have ok := List.all_eq_true.mp clearAll _ ht
  have ref := OddFour.Cells.Pilot4.listedFast (List.all_eq_true.mp listed _ ht)
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from ref.1).symm)
  refine ⟨clear_sound ls ok,?_⟩
  rw [eq]
  exact banks t ht

theorem useFive (banks : ∀ t ∈ lev5, NeededBank (base t)) :
    Usable lev5 ∧ ThirdFull := by
  refine ⟨useRoots clearFive listedFive (fun t ht => Or.inr (banks t ht)),?_⟩
  intro t ht T ls _ R valid sz
  have ref := OddFour.Cells.Pilot4.listedFast (List.all_eq_true.mp listedFive _ ht)
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from ref.1).symm)
  have tab : NeededBank T := eq.symm ▸ banks t ht
  exact solveFullNeeded tab valid (by simpa using sz 0) (by simpa using sz 1)
    (by simpa using sz 2) (card_eq_zero.mp (by simpa using sz 3))

theorem combineNeeded19
    (h0 : NeededBank (base [7, 88, 168, 352, 400]))
    (h1 : NeededBank (base [11, 56, 196, 336, 416]))
    (h2 : NeededBank (base [14, 176, 196, 296, 336]))
    (h3 : NeededBank (base [25, 112, 162, 324, 392]))
    (h4 : NeededBank (base [28, 224, 304, 321, 386]))
    (h5 : NeededBank (base [49, 76, 138, 352, 400]))
    (h6 : NeededBank (base [56, 196, 266, 336, 416]))
    (h7 : NeededBank (base [56, 196, 268, 336, 416]))
    (h8 : NeededBank (base [84, 168, 304, 321, 386]))
    (h9 : NeededBank (base [100, 152, 259, 336, 416]))
    (h10 : NeededBank (base [131, 224, 296, 336, 388]))
    (h11 : NeededBank (base [148, 224, 296, 336, 386]))
    (h12 : NeededBank (base [152, 224, 296, 336, 388]))
    (h13 : NeededBank (base [162, 196, 296, 336, 385]))
    (h14 : NeededBank (base [176, 200, 259, 292, 336]))
    (h15 : NeededBank (base [176, 200, 262, 296, 336]))
    (h16 : NeededBank (base [176, 200, 274, 292, 321]))
    (h17 : NeededBank (base [176, 200, 280, 292, 322]))
    (h18 : NeededBank (base [224, 259, 292, 328, 400])) :
    Usable lev5 ∧ ThirdFull := by
  apply useFive
  intro t ht
  simp only [lev5,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18


theorem combineNeeded11
    (h0 : NeededBank (base [7, 200, 336, 416]))
    (h1 : NeededBank (base [38, 224, 328, 400]))
    (h2 : NeededBank (base [67, 140, 304, 448]))
    (h3 : NeededBank (base [76, 131, 352, 400]))
    (h4 : NeededBank (base [88, 168, 352, 400]))
    (h5 : NeededBank (base [98, 168, 336, 388]))
    (h6 : NeededBank (base [131, 304, 328, 388]))
    (h7 : NeededBank (base [176, 196, 296, 336]))
    (h8 : NeededBank (base [194, 268, 336, 416]))
    (h9 : NeededBank (base [224, 292, 328, 400]))
    (h10 : NeededBank (base [259, 268, 352, 400])) : Usable lev4 := by
  apply useRoots clearFour listedFour
  intro t ht
  simp only [lev4,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr h0
  · exact Or.inr h1
  · exact Or.inr h2
  · exact Or.inr h3
  · exact Or.inr h4
  · exact Or.inr h5
  · exact Or.inr h6
  · exact Or.inr h7
  · exact Or.inr h8
  · exact Or.inr h9
  · exact Or.inr h10


theorem combineNeededThree
    (h0 : Table (base [14, 352, 400]) ∨ NeededBank (base [14, 352, 400]))
    (h1 : Table (base [152, 352, 388]) ∨ NeededBank (base [152, 352, 388]))
    (h2 : Table (base [200, 336, 416]) ∨ NeededBank (base [200, 336, 416]))
    (h3 : Table (base [268, 352, 400]) ∨ NeededBank (base [268, 352, 400])) : Usable c3 := by
  apply useRoots clearThree listedThree
  intro t ht
  rw [smallLists.2.1] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem generalUsable {s t0 : ℕ} {layer : Layer}
    (few : s ≤ 5) (lo : 8 ≤ t0 - s) (hi : t0 - s ≤ 13)
    (last : s = 5 → t0 ≤ 17 ∧ (t0 = 17 → LastTriple)) (bank : Usable layer)
    {F : Family} {L : Line} (S : Quad F L) (total : count F 3 = t0)
    (n : (outer F L).card = s) (stage : Stage F L s layer) : Colorable F := by
  obtain ⟨t,g,σ,y,lab⟩ := stage _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have size (i : Fin 4) : (R i).card = r F L (P.anchor i).val := by
    unfold R
    rw [send_size,P.size S]
  have cnt : mass R = (Anc F L).card := by
    have eq : (∑ i, (R i).card) = ∑ x ∈ L, r F L x := by
      refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
        (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun i _ => size i)
      exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
    have tally : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    exact eq.trans tally
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  have tally := S.tally
  have sorted : Antitone (fun i => (R i).card) := by
    intro i j ij
    simp only [size]
    exact P.sorted ij

  have three : (send σ (outer F L)).card = s := by rw [send_size,n]
  have mm : mass R = t0 - s := by omega
  by_cases short : (R 2).card ≤ 3
  · by_contra fail
    have valid : ValidRows (send σ (outer F L)) R := ⟨rows,sub,dis⟩
    have lift : Nonempty (OddTwo.Plan ((outside L).map σ) (send σ (outer F L)) R) := by
      rw [y]
      obtain ⟨lin,tab⟩ := bank t g _ ls tr
      rcases tab with full|needed
      · exact solveFive tr (by omega) lin valid sorted (by omega) short full
      exact solveNeeded tr (by omega) lin valid sorted (by omega) short needed
    obtain ⟨D⟩ := lift
    obtain ⟨D'⟩ := OddTwo.Plan.pull (A := P.R) (σ := σ) D
    exact fail (D'.finish S)
  have u : (R 0).card ≤ 4 := by
    rw [size]
    exact (S.row _ (P.anchor 0).property).1
  have a : (R 1).card ≤ (R 0).card := sorted (by decide : (0 : Fin 4) ≤ 1)
  have b : (R 2).card ≤ (R 1).card := sorted (by decide : (1 : Fin 4) ≤ 2)
  unfold mass at mm
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at mm
  change (R 0).card + (R 1).card + (R 2).card + (R 3).card = t0 - s at mm
  by_cases five : s = 5
  · obtain ⟨upper,corner⟩ := last five
    apply corner (by omega) S (by omega) (by omega) P
    intro i
    have eq : (P.R i).card = (R i).card := by unfold R; rw [send_size]
    rw [eq]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
      split <;> omega
  have small : s ≤ 4 := by omega
  apply S.threeFull (by omega) P (R 3).card (by omega)
  intro i
  have eq : (P.R i).card = (R i).card := by unfold R; rw [send_size]
  rw [eq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    split <;> omega



theorem usableThree (bank : Usable c3) {t : ℕ} (a : 11 ≤ t) (b : t ≤ 16) :
    AtCross t 3 := by
  intro F L S total n meeting
  exact generalUsable (by decide : 3 ≤ 5) (by omega) (by omega) (by omega)
    bank S total n (retainCross (stage3 S) n (colliding meeting))

theorem usableFour (bank : Usable lev4) {t : ℕ} (a : 12 ≤ t) (b : t ≤ 17) :
    AtCross t 4 := by
  intro F L S total n _
  exact generalUsable (by decide : 4 ≤ 5) (by omega) (by omega) (by omega)
    bank S total n (stage4 S)

theorem usableFive (bank : Usable lev5) {t : ℕ} (a : 13 ≤ t) (b : t ≤ 17)
    (special : t = 17 → ThirdFull) : AtCross t 5 := by
  intro F L S total n _
  exact generalUsable (by decide : 5 ≤ 5) (by omega) (by omega)
    (fun _ => ⟨b,fun h => tripleLast (special h)⟩) bank S total n (stage5 S)

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint

namespace EFL13M33Three.QuadNine.Walk10.LastRows
open EFL13Completion OddThree.LongRows OddThree.LongRows.Joint Walk8 Mono39
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option Elab.async false

theorem needed39 (four : Usable Walk8.lev4)
    (five : Usable Walk8.lev5)
    (corner : ThirdFull)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 17 17) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · have bad := (junctionBounds _ m).2.2.1 rfl
    omega
  · have bad := (junctionBounds _ m).2.2.2 rfl
    omega
  · exact usableFour four (t:=t) (by omega) (by omega) S total n fail
  · obtain rfl : t = 17 := by omega
    exact usableFive five (t:=17) (by decide) (by decide) (fun _ => corner) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem needed414345 (three : Usable c3)
    (four : Usable Walk8.lev4)
    (five : Usable Walk8.lev5)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 14 16) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · have bad := (junctionBounds _ m).2.2.1 rfl
    omega
  · exact usableThree three (by omega) (by omega) S total n fail
  · exact usableFour four (t:=t) (by omega) (by omega) S total n fail
  · exact usableFive five (t:=t) (by omega) (by omega) (by intro h; omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem needed47 (two : ∀ t, t ≤ 13 → AtCross t 2)
    (three : Usable c3)
    (four : Usable Walk8.lev4)
    (five : Usable Walk8.lev5)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 13 13) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t (by omega) S total n fail
  · exact usableThree three (by omega) (by omega) S total n fail
  · exact usableFour four (t:=t) (by omega) (by omega) S total n fail
  · exact usableFive five (t:=t) (by omega) (by omega) (by intro h; omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem needed49 (two : ∀ t, t ≤ 13 → AtCross t 2)
    (three : Usable c3)
    (four : Usable Walk8.lev4)
    (five : OddFive.Input)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 12 12) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t (by omega) S total n fail
  · exact usableThree three (by omega) (by omega) S total n fail
  · exact usableFour four (t:=t) (by omega) (by omega) S total n fail
  · exact OddFive.atFiveFull (OddFive.palette five) (by omega) (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

theorem needed51 (two : ∀ t, t ≤ 13 → AtCross t 2)
    (three : Usable c3)
    (four : OddFour.Input)
    (five : OddFive.Input)
    (six : MaxBank 6 Walk8.lev6) : Solves (band 11 11) := by
  apply fromBand
  intro t s m lo hi F L S total n fail
  have lower : 2 ≤ s := (junctionBounds _ m).1
  have upper : s ≤ 6 := (junctionBounds _ m).2.1
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact two t (by omega) S total n fail
  · exact usableThree three (by omega) (by omega) S total n fail
  · exact OddFour.solve four (by omega) (by omega) S total n fail
  · exact OddFive.atFiveFull (OddFive.palette five) (by omega) (by omega) S total n fail
  exact sixAt (t:=t) (by omega) six S total n fail

end EFL13M33Three.QuadNine.Walk10.LastRows
