module
public import EFL13.M33Three.QuadNineFixed
@[expose] public section
namespace EFL13M33Three.QuadNine
set_option maxHeartbeats 2600000
abbrev Job := ℕ × ℕ × ℕ
def jobMask (a : Job) := a.2.2
def jobShade (a : Job) : Shade := ⟨a.2.1 % 9,Nat.mod_lt _ (by decide)⟩
def jobGood (t : PairState) (T : Columns) (a : Job) :=
  paintOK t T a.1 (a.2.1 % 9) (jobMask a)
def Verified (t : PairState) (k : ℕ) (jobs : List Job) :=
  ∀ m ∈ jobs.map jobMask, Square t k m

theorem Verified.append {t : PairState} {k : ℕ} {a b : List Job}
    (va : Verified t k a) (vb : Verified t k b) : Verified t k (a ++ b) := by
  intro m hm
  rw [List.map_append,List.mem_append] at hm
  exact hm.elim (va _) (vb _)

theorem checkFull {T : Columns} {t : PairState} {a : List Job}
    (table : columnsOK 4 T = true) (check : a.all (jobGood t T) = true) :
    Verified t 4 a := by
  intro m hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact fullSquare (u := jobShade j) (s := j.1) table (List.all_eq_true.mp check _ hj)

theorem finishMasks {T : Columns} {t : PairState} {k : ℕ} {ms : List ℕ} {a : List Job}
    (table : columnsOK k T = true) (check : Verified t k a)
    (link : ms = T.map Prod.snd ++ a.map jobMask) :
    ∀ m ∈ ms, Square t k m := by
  intro m hm
  rw [link,List.mem_append] at hm
  exact hm.elim (col_excluded table t m) (check m)
end EFL13M33Three.QuadNine
