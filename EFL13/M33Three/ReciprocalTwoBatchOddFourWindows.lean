module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPending
public import EFL13.M33Three.ReciprocalTwoBatchOddFourBlocks
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables
open OddThree.OrbitRows

variable {α : Type} {i n m : ℕ} {xs : List α}

def win (s : List α) (start width : ℕ) := (s.drop start).take width

theorem winAdd (s : List α) (i n m : ℕ) :
    win s i (n + m) = win s i n ++ win s (i+n) m := by
  unfold win
  rw [List.take_add,List.drop_drop]

theorem winEnd (len : xs.length = n) : win xs 0 n = xs := by
  subst n
  simp [win]

theorem splitAll {f : α → Bool} (l : (win xs i n).all f = true)
    (r : (win xs (i+n) m).all f = true) : (win xs i (n+m)).all f = true := by
  rw [winAdd]
  exact joinAll l r

theorem endAll {f : α → Bool} (len : xs.length = n) (h : (win xs 0 n).all f = true) :
    xs.all f = true := by rwa [winEnd len] at h

theorem splitFact {f : ℕ → ℕ} {s : List ℕ}
    (l : Memo.valid f i (win s i n) = true)
    (r : Memo.valid f (i+n) (win s (i+n) m) = true) (len : i+n ≤ s.length) :
    Memo.valid f i (win s i (n+m)) = true := by
  have eq : (win s i n).length = n := by
    simp only [win,List.length_take,List.length_drop]
    omega
  rw [winAdd]
  apply Memo.valid_append l
  rwa [eq]

theorem endFact {f : ℕ → ℕ} {s : List ℕ} (len : s.length = n)
    (h : Memo.valid f 0 (win s 0 n) = true) : Memo.valid f 0 s = true := by
  rwa [winEnd len] at h

variable {r : Rep} {heads ts : Layer} {cs : List ℕ}

theorem splitNorm (l : jumps r heads (win ts i n) (win cs i n) = true)
    (h : jumps r heads (win ts (i+n) m) (win cs (i+n) m) = true) :
    jumps r heads (win ts i (n+m)) (win cs i (n+m)) = true := by
  rw [winAdd,winAdd]
  exact joinJumps l h

theorem endNorm (lt : ts.length = n) (lc : cs.length = n)
    (h : jumps r heads (win ts 0 n) (win cs 0 n) = true) :
    jumps r heads ts cs = true := by
  rwa [winEnd lt,winEnd lc] at h

variable {K : Slim.Kit r} {data : ℕ → List ℕ} {b c d : ℕ} {t : Rep}
    {gs : List (List ℕ)} {z p q : ℕ}

theorem splitPart (l : part K data b c d t (win gs i n) p = true)
    (h : part K data b c d t (win gs (i+n) m) q = true) (eq : p ||| q = z) :
    part K data b c d t (win gs i (n+m)) z = true := by
  rw [winAdd,←eq]
  exact joinPart l h

theorem endPart (len : gs.length = n) (h : part K data b c d t (win gs 0 n) z = true) :
    part K data b c d t gs z = true := by
  rwa [winEnd len] at h

end EFL13M33Three.QuadNine.OddFour.Tables
