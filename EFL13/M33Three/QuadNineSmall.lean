module
public import EFL13.M33Three.QuadNineStamp
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def extraOK (k m s b u : ℕ) :=
  backOK s b && (if k = 1 then singlesOK (active k m s b u)
    else (k == 2 && stamp (active k m s b u) 0))
theorem extra_sound {k m s b : ℕ} {u : Shade} (ok : extraOK k m s b u.val = true)
    (C D : Family) (c : Row firstNine C) (d : Row firstNine D) (sc : C.card = k) (sd : D.card = k)
    (off : Disjoint C D) (i j : ℕ) (x : atRow k C i) (y : atRow k D j)
    (l : m.testBit i = true) (r : m.testBit j = true) :
    Extra firstNine (label s) u C D := by
  rw [extraOK,Bool.and_eq_true] at ok
  obtain ⟨inv,h⟩ := ok
  obtain ⟨a,ma,sa⟩ := active_row (u := u) inv c x l
  obtain ⟨v,mv,sv⟩ := active_row (u := u) inv d y r
  have join := card_le_card (union_subset_union sa sv)
  constructor
  · intro one _
    have eq : k = 1 := sc.symm.trans one
    rw [ite_eq_left eq] at h
    exact (singles_seven h ma mv (distinct_row off (by omega) x y)).trans join
  · intro two _
    rw [ite_eq_right (by omega : k ≠ 1),Bool.and_eq_true] at h
    refine ⟨?_,?_,(stamp_four h.2 ma mv (distinct_row off (by omega) x y)).trans join⟩
    · exact (stamp_min h.2 ma).1.trans ((point_room a).trans (card_le_card sa))
    · exact (stamp_min h.2 mv).1.trans ((point_room v).trans (card_le_card sv))

abbrev SmallJob := ℕ × Job
def smallGood (t : PairState) (T : Columns) (k : ℕ) (x : SmallJob) :=
  jobGood t T x.2 && extraOK k (jobMask x.2) x.2.1 x.1 (x.2.2.1 % 9)
theorem checkSmall {T : Columns} {t : PairState} {k : ℕ} {a : List SmallJob}
    (table : columnsOK k T = true) (check : a.all (smallGood t T k) = true) :
    Verified t k (a.map Prod.snd) := by
  intro m hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
  have h := List.all_eq_true.mp check _ hz
  rw [smallGood,Bool.and_eq_true] at h
  exact checkSquare (u := jobShade z.2) (s := z.2.1) table h.1 (extra_sound (b := z.1) h.2)
end EFL13M33Three.QuadNine
