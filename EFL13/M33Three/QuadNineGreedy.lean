module
public import EFL13.M33Three.QuadNineDegrees
public import EFL13.M33Three.QuadNineResult
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L M : Line}

theorem triples4 (T : Finset Line) (three : ∀ M ∈ T, M.card = 3)
    (bound : ∀ x : Point, deg T x ≤ 2) :
    ∃ H : Line → Fin 4, ∀ M ∈ T, ∀ N ∈ T, M ≠ N → ¬ Disjoint M N → H M ≠ H N := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert M T notin ih =>
    have sub : T ⊆ insert M T := subset_insert _ _
    have le (x : Point) : deg T x ≤ 2 :=
      (card_le_card (filter_subset_filter _ sub)).trans (bound x)
    obtain ⟨H,d⟩ := ih (fun N m => three N (sub m)) le
    have low (x : Point) (hx : x ∈ M) : (thru T x).card ≤ 1 := by
      have b := bound x
      have absent : M ∉ thru T x := fun m => notin (mem_thru.mp m).1
      have add : thru (insert M T) x = insert M (thru T x) := by
        ext N
        by_cases e : N = M
        · simp [e,mem_thru,hx]
        · simp [mem_thru,e]
      rw [deg,add,card_insert_of_notMem absent] at b
      omega
    let B := M.biUnion (thru T)
    have small : (B.image H).card ≤ 3 := by
      apply card_image_le.trans
      calc
        _ ≤ ∑ x ∈ M, (thru T x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ M, 1 := sum_le_sum low
        _ = 3 := by simp [three M (mem_insert_self _ _)]
    have left : (univ \ B.image H).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨b,hb⟩ := left
    have fresh (N : Line) (m : N ∈ T) (touch : ¬ Disjoint M N) : b ≠ H N := by
      obtain ⟨x,hx,j⟩ := not_disjoint_iff.mp touch
      intro eq
      exact (mem_sdiff.mp hb).2 (mem_image.mpr
        ⟨N,mem_biUnion.mpr ⟨x,hx,mem_thru.mpr ⟨m,j⟩⟩,eq.symm⟩)
    refine ⟨fun N => if N = M then b else H N,?_⟩
    intro N m P n diff touch
    change (if N = M then b else H N) ≠ (if P = M then b else H P)
    split_ifs with e f f
    · exact False.elim (diff (e.trans f.symm))
    · subst N
      exact fresh P ((mem_insert.mp n).resolve_left f) touch
    · subst P
      exact (fresh N ((mem_insert.mp m).resolve_left e) (fun dis => touch dis.symm)).symm
    · exact d N ((mem_insert.mp m).resolve_left e) P ((mem_insert.mp n).resolve_left f) diff touch

theorem Quad.capacity (S : Quad F L) (bound : ExtCapacity F L) : Colorable F := by
  obtain ⟨H,proper⟩ := triples4 (outer F L) (fun _ m => (mem_filter.mp m).2) (S.outerTwo bound)
  exact S.highFinish (nineBank S.nine) H proper bound

end EFL13M33Three.QuadNine
