module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuo
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
open Finset LL NineRows
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask)
open OddTwo.Small (col colour)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def basic (w : ℕ) (u : Shade) (p : List Cell) : Bool :=
  (p.all fun z => decide (z.1 ∈ firstNine) && z.2 != u &&
    (Stripe3.edges X3.roots).all fun m => !m.testBit z.1.val || col w m != z.2) &&
  ((rows X3.roots 2).all fun t => (t.all fun m => decide (m < 8192)) &&
    decide (4 ≤ (p.filter (fun z => t.all fun m =>
      !m.testBit z.1.val && col w m != z.2)).length))

def Last (w : ℕ) (u : Shade) (p : List Cell) :=
  ∀ d q z, Peak d q z → ∀ S ⊆ singles T (colour w) u, S.card = q →
    ∀ Z : Finset (Fin 4), Z.card = z →
    CellTree.Tree (Assignment p.toFinset (colour w) S Z) d ∅

theorem finish {w : ℕ} {u : Shade} {p : List Cell}
    (b : basic w u p = true) (nd : p.Nodup) (sz : 4 ≤ p.length)
    (many : 3 ≤ (singles T (colour w) u).card) (tail : Last w u p) :
    ready T (colour w) u := by
  obtain ⟨fr,db⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨p.toFinset,?_,by rw [List.toFinset_card_of_nodup nd]; exact sz,many,?_,tail⟩
  · have listed : Stripe3.Listed T X3.roots := by unfold Stripe3.Listed; decide +kernel
    intro z m
    have h := List.all_eq_true.mp fr _ (List.mem_toFinset.mp m)
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at h
    refine ⟨h.1.1,h.1.2,?_⟩
    intro e n x
    exact (h.2 _ (Stripe3.listed_edges listed n)).resolve_left
      (by rw [(bit_mask e z.1).mpr x];decide)
  intro A r s _ two
  obtain ⟨t,mt,rfl⟩ := cover X3.tr r s two
  obtain ⟨small,count⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp db _ mt)
  let useful (z : Cell) := t.all fun m => !m.testBit z.1.val && col w m != z.2
  have n : 4 ≤ (p.filter useful).length := of_decide_eq_true count
  rw [← List.toFinset_card_of_nodup (nd.filter useful)] at n
  apply n.trans
  apply card_le_card
  intro z hz
  obtain ⟨m,hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  simp only [useful,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at hit
  have inside {e : Line} (me : e ∈ base t) : mask e ∈ t := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp me)
    have low : mask (EFLMask.decode 13 j) = j :=
      EFLMask.mask_decode (n:=13) (of_decide_eq_true (List.all_eq_true.mp small _ hj))
    rwa [low]
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr m,?_,?_⟩
  · intro x
    obtain ⟨e,he,a⟩ := mem_biUnion.mp x
    exact Bool.false_ne_true ((hit _ (inside he)).1.symm.trans ((bit_mask e z.1).mpr a))
  intro x
  obtain ⟨e,he,a⟩ := mem_image.mp x
  exact (hit _ (inside he)).2 a

def p5 : List Cell := [(0, 2), (1, 2), (2, 0), (2, 6), (3, 3), (3, 4), (4, 3), (5, 1), (5, 7), (6, 1), (6, 7), (7, 6), (8, 1), (8, 2), (8, 3), (8, 6)]
theorem basics5 : basic w5 8 p5 = true := by decide +kernel
theorem many5 : 3 ≤ (singles T (colour w5) 8).card := by
  let X := base [3, 5, 10]
  have a : 3 ≤ X.card := by decide +kernel
  have b : X ⊆ singles T (colour w5) 8 := by
    have test : ∀ e ∈ X, e ⊆ firstNine ∧ e.card = 2 ∧
        (∀ M ∈ T, ¬ e ⊆ M) ∧ colour w5 e ≠ 8 := by decide +kernel
    intro e he
    obtain ⟨sub,sz,avoid,ne⟩ := test e he
    exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub,sz⟩,avoid⟩),sz,ne⟩
  exact a.trans (card_le_card b)
def p9 : List Cell := [(0, 5), (1, 1), (2, 1), (2, 7), (3, 0), (3, 6), (4, 5), (5, 2), (5, 7), (6, 2), (6, 8), (7, 6), (7, 8), (8, 1), (8, 2), (8, 7), (8, 8)]
theorem basics9 : basic w9 3 p9 = true := by decide +kernel
theorem many9 : 3 ≤ (singles T (colour w9) 3).card := by
  let X := base [3, 5, 6]
  have a : 3 ≤ X.card := by decide +kernel
  have b : X ⊆ singles T (colour w9) 3 := by
    have test : ∀ e ∈ X, e ⊆ firstNine ∧ e.card = 2 ∧
        (∀ M ∈ T, ¬ e ⊆ M) ∧ colour w9 e ≠ 3 := by decide +kernel
    intro e he
    obtain ⟨sub,sz,avoid,ne⟩ := test e he
    exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub,sz⟩,avoid⟩),sz,ne⟩
  exact a.trans (card_le_card b)

theorem ofLast (a : Last w5 8 p5) (b : Last w9 3 p9) : CellsOK :=
  ⟨finish basics5 (by decide +kernel) (by decide +kernel) many5 a,
   finish basics9 (by decide +kernel) (by decide +kernel) many9 b⟩

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
