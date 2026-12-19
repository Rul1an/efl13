module
public import EFL13.M33Three.QuadNineResidual
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg doubleCount)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L : Line}
def LocalTest (F : Finset Line) (L : Line) :=
  ∀ e ∈ E F L, 5 + deg (outer F L) e.2 ≤ 2*r F L e.1 ∧
    deg (outer F L) e.2 ≤ deg (Anc F L) e.2

theorem Quad.exactLeft (S : Quad F L) {a : Point} (ha : a ∈ L) :
    BKW.degL (E F L) a + 2*r F L a = 9 := by
  have up := left_budget S.g ha
  change _ ≤ (outside L).card at up
  rw [S.nine] at up
  have sub : outside L \ support (pairsAt F L a) ⊆
      (outside L).filter (fun y => ({a,y} : Line) ∈ F) := by
    intro x h
    obtain ⟨hx,free⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨hx,(mem_E.mp (S.spoke ha hx free)).2.2⟩
  have low := (le_card_sdiff _ _).trans (card_le_card sub)
  rw [S.nine,(S.matching ha).card,S.pairCount] at low
  rw [degL_eq ha] at up ⊢
  unfold outside at low
  omega

theorem Quad.local_iff (S : Quad F L) : ExtCapacity F L ↔ LocalTest F L := by
  have per (e) (m : e ∈ E F L) :
      max (BKW.degL (E F L) e.1) (BKW.degR (E F L) e.2) + deg (outer F L) e.2 ≤ 4 ↔
      5 + deg (outer F L) e.2 ≤ 2*r F L e.1 ∧ deg (outer F L) e.2 ≤ deg (Anc F L) e.2 := by
    obtain ⟨ha,hx,_⟩ := mem_E.mp (show (e.1,e.2) ∈ E F L from m)
    have l := S.exactLeft ha
    have r := S.rightLower _ (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    have q := right_budget S.g hx
    rw [S.four] at q
    unfold deg at r ⊢
    omega
  exact ⟨fun h e m => (per e m).mp (h e m),fun h e m => (per e m).mpr (h e m)⟩

theorem Quad.test (S : Quad F L) (test : LocalTest F L) : Colorable F :=
  S.capacity (S.local_iff.mpr test)

theorem Quad.minimum (S : Quad F L) (test : LocalTest F L) :
    12 + (outer F L).card ≤ EFL13Geometry.count F 3 := by
  have per (a) (ha : a ∈ L) : 3 ≤ r F L a := by
    by_contra! h
    have size := S.exactLeft ha
    have pos : 0 < BKW.degL (E F L) a := by omega
    obtain ⟨e,he⟩ := card_pos.mp pos
    obtain ⟨m,eq⟩ := mem_filter.mp he
    have bound := (test e m).1
    rw [eq] at bound
    omega
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have total : (∑ _x ∈ L, 3) ≤ ∑ x ∈ L, r F L x := sum_le_sum per
  rw [rows,sum_const,S.four,smul_eq_mul] at total
  rw [S.tally]
  omega
end EFL13M33Three.QuadNine
