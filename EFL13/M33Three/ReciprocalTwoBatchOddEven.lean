module
public import EFL13.M33Three.ReciprocalTwoBatchOddGap
public import EFL13.M33Three.ReciprocalTwoBatchSixSwap
public import EFL13.M33Three.ReciprocalTwoBatchFourProfiles
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Finset EFL13Geometry EFL13Completion Outside
set_option maxHeartbeats 6000000

def evenTail : List Selective.Row := [(46,30,16,0,0),(48,33,15,0,0),(50,36,14,0,0)]
def oddTail := Selective.otherRows.tail.filter fun row =>
  decide (row ∉ Selective.fourthRow ∧ row ∉ evenTail)

theorem exactOddTail : oddTail.length = 10 ∧ oddTail.Nodup ∧
    oddTail = (List.range 10).map (fun i => (39+2*i,21+3*i,17-i,1,0)) ∧
    (oddTail.all fun v => decide (8 ≤ v.2.2.1 ∧ v.2.2.1 ≤ 17 ∧ v.2.2.2.1 = 1 ∧ v.2.2.2.2 = 0)) = true := by
  decide +kernel

variable {Q : Family}
theorem tailEven (panels : SixSwapPanels)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (m : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ evenTail) : Colorable Q := by
  have limits : 14 ≤ count Q 3 ∧ count Q 3 ≤ 16 ∧ count Q 4 = 0 ∧ count Q 5 = 0 := by
    simp only [evenTail,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    omega
  apply sixSwap panels lin sz _ limits.1 limits.2.1
  intro L l
  have := cap L l
  by_contra! big
  by_cases four : L.card = 4
  · have pos : 0 < count Q 4 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,four⟩⟩
    omega
  have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
  omega

theorem tailOdd (cross : ∀ v ∈ junctions, AtCross v.1 v.2)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5)
    (m : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ oddTail) : Colorable Q := by
  have key := of_decide_eq_true (List.all_eq_true.mp exactOddTail.2.2.2 _ m)
  change 8 ≤ count Q 3 ∧ count Q 3 ≤ 17 ∧ count Q 4 = 1 ∧ count Q 5 = 0 at key
  have one : (Q.filter (fun L => L.card = 4)).card = 1 := key.2.2.1
  obtain ⟨L,u⟩ := card_pos.mp (show 0 < (Q.filter (fun L => L.card = 4)).card by omega)
  obtain ⟨l,h⟩ := mem_filter.mp u
  have rest : ∀ M ∈ Q, M ≠ L → M.card ≤ 3 := by
    intro M j ne
    have := cap M j
    by_contra! big
    by_cases four : M.card = 4
    · exact ne (card_le_one.mp one.le M (mem_filter.mpr ⟨j,four⟩) L u)
    have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨j,by omega⟩⟩
    omega
  exact close_cross cross (L:=L) ⟨⟨sz,lin,cov⟩,l,h,rest,key.1⟩ key.2.1

def Last44 := ∀ {R : Family}, Linear R → (∀ M ∈ R, 2 ≤ M.card) →
    (∀ M ∈ R, M.card ≤ 3) → count R 3 = 17 → Colorable R

theorem after37 (fortyFour : Last44) (panels : SixSwapPanels)
    (cross : ∀ v ∈ junctions, AtCross v.1 v.2)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5)
    (m : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ Selective.otherRows.tail) :
    Colorable Q := by
  let r := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases t : r ∈ Selective.fourthRow
  · exact Selective.fourthClosed fortyFour lin sz cap t
  by_cases v : r ∈ evenTail
  · exact tailEven panels sz lin cap v
  exact tailOdd cross sz lin cov cap (List.mem_filter.mpr ⟨m,decide_eq_true ⟨t,v⟩⟩)

end EFL13M33Three.QuadNine.Walk10
