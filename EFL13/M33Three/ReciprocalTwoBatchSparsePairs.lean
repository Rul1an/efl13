module
public import EFL13.M33Three.ReciprocalTwoBatchOddGame
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
open Finset LL
open Tri (Rows)
open Stripe3 (Listed)
open Stripe3.Two (act)
open Stripe3.Two.Next (permutes permutes_ok)
open EFL13Geometry (Family)
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def clear (bad : List (ℕ × ℕ)) (r : Word) : Bool :=
  bad.all fun p => !(r.contains p.1 && r.contains p.2)

def testRow (v : Chip) (bad : List (ℕ × ℕ)) (r : Word) (n : ℕ) :=
  permit v.w v.pool r 3 && (n != 2 || clear bad r)

def checkPairs (v : Chip) (bad : List (ℕ × ℕ)) :=
  (matching 2).all fun r => !(testRow v bad r 2) || permit v.w v.pool r 2

structure Fast where
  chip : Chip
  bad : List (ℕ × ℕ)
  check : checkPairs chip bad = true

theorem transfer {v : Chip} {bad : List (ℕ × ℕ)} {r q : Word} {n : ℕ}
    (sub : ∀ a ∈ q, a ∈ r) (h : testRow v bad r n = true) : testRow v bad q n = true := by
  simp only [testRow,permit,clear,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff] at h ⊢
  refine ⟨⟨fun a m => ⟨(h.1.1 a (sub a m)).1,fun b k =>
    (h.1.1 a (sub a m)).2 b (sub b k)⟩,Or.inl (by decide)⟩,h.2.imp_right ?_⟩
  intro b p m f
  apply b p m
  rw [Bool.and_eq_true] at f ⊢
  exact ⟨List.contains_iff_mem.mpr (sub _ (List.contains_iff_mem.mp f.1)),
    List.contains_iff_mem.mpr (sub _ (List.contains_iff_mem.mp f.2))⟩

theorem accepted {v : Fast} {R : Family} {r : Word}
    (row : Row firstNine R) (sub : R ⊆ net firstNine root)
    (rep : Listed R r) (ok : testRow v.chip v.bad r R.card = true) :
    (make v.chip.w v.chip.pool v.chip.pass).accepts 4 R := by
  by_cases size : R.card = 2
  · obtain ⟨q,m,l,_⟩ := located row sub size
    have eq : q.toFinset = r.toFinset := l.symm.trans rep
    rw [size] at ok
    have hit := transfer (q := q) (fun a h => List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr h)) ok
    have pass := List.all_eq_true.mp v.check q m
    simp only [hit,Bool.not_true,Bool.false_or] at pass
    exact permitOK v.chip.pass v.chip.nd l (by rw [size]; exact pass)
  apply permitOK v.chip.pass v.chip.nd rep
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1,Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr size))⟩

def bad0 : List (ℕ × ℕ) := [(20, 65), (18, 129), (18, 257), (10, 20)]
theorem clean0 : checkPairs chip0 bad0 = true := by decide +kernel
def fast0 : Fast := ⟨chip0,bad0,clean0⟩
def bad1 : List (ℕ × ℕ) := [(20, 65), (18, 129), (18, 257), (10, 20)]
theorem clean1 : checkPairs chip1 bad1 = true := by decide +kernel
def fast1 : Fast := ⟨chip1,bad1,clean1⟩
def bad3 : List (ℕ × ℕ) := [(33, 132), (20, 257), (192, 257), (132, 320)]
theorem clean3 : checkPairs chip3 bad3 = true := by decide +kernel
def fast3 : Fast := ⟨chip3,bad3,clean3⟩
def bad4 : List (ℕ × ℕ) := []
theorem clean4 : checkPairs chip4 bad4 = true := by decide +kernel
def fast4 : Fast := ⟨chip4,bad4,clean4⟩
def bad5 : List (ℕ × ℕ) := [(66, 272), (68, 136)]
theorem clean5 : checkPairs chip5 bad5 = true := by decide +kernel
def fast5 : Fast := ⟨chip5,bad5,clean5⟩
def bad6 : List (ℕ × ℕ) := [(34, 260), (66, 264)]
theorem clean6 : checkPairs chip6 bad6 = true := by decide +kernel
def fast6 : Fast := ⟨chip6,bad6,clean6⟩
def bad7 : List (ℕ × ℕ) := [(66, 264)]
theorem clean7 : checkPairs chip7 bad7 = true := by decide +kernel
def fast7 : Fast := ⟨chip7,bad7,clean7⟩
def bad8 : List (ℕ × ℕ) := [(66, 264)]
theorem clean8 : checkPairs chip8 bad8 = true := by decide +kernel
def fast8 : Fast := ⟨chip8,bad8,clean8⟩
def bad9 : List (ℕ × ℕ) := [(34, 65), (66, 257), (36, 257)]
theorem clean9 : checkPairs chip9 bad9 = true := by decide +kernel
def fast9 : Fast := ⟨chip9,bad9,clean9⟩
def bad10 : List (ℕ × ℕ) := [(34, 65), (66, 257), (36, 257)]
theorem clean10 : checkPairs chip10 bad10 = true := by decide +kernel
def fast10 : Fast := ⟨chip10,bad10,clean10⟩
def bad11 : List (ℕ × ℕ) := [(18, 65), (34, 65), (36, 257), (18, 68)]
theorem clean11 : checkPairs chip11 bad11 = true := by decide +kernel
def fast11 : Fast := ⟨chip11,bad11,clean11⟩

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
