module
public import EFL13.M33Three.QuadNineSizes
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def atRow (k : ℕ) (R : Family) (i : ℕ) :=
  ∃ t, (allRows k)[i]? = some t ∧ R.image mask = t.toFinset

theorem rowIndex (k : ℕ) (R : Family) (h : Row firstNine R) (size : R.card = k) :
    ∃ i < (allRows k).length, atRow k R i := by
  obtain ⟨t,mt,eq,_⟩ := allRows_cover k R h size
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mt
  exact ⟨i,hi,t,by rw [List.getElem?_eq_getElem hi,e],eq⟩

def colUnion (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::ms => (if m.testBit i then m else 0) ||| colUnion i ms

def sweep (ms : List ℕ) (width start len : ℕ) :=
  (List.range len).all fun j => colUnion (start+j) ms == (1 <<< width) - 1

theorem col_hit {i j : ℕ} (ms : List ℕ) (h : (colUnion i ms).testBit j = true) :
    ∃ m ∈ ms, m.testBit i = true ∧ m.testBit j = true := by
  induction ms with
  | nil => simp [colUnion] at h
  | cons m ms ih =>
    rw [colUnion,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with one|rest
    · split at one
      · exact ⟨m,List.mem_cons_self,by assumption,one⟩
      · simp at one
    · obtain ⟨n,k,t⟩ := ih rest
      exact ⟨n,List.mem_cons_of_mem _ k,t⟩

theorem sweep_hit {ms : List ℕ} {n start len i j : ℕ} (ok : sweep ms n start len = true)
    (lo : start ≤ i) (hi : i < start+len) (inside : j < n) :
    ∃ m ∈ ms, m.testBit i = true ∧ m.testBit j = true := by
  have h := List.all_eq_true.mp ok (i-start) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq,Nat.add_sub_of_le lo] at h
  apply col_hit
  rw [h,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true inside

def Can (t : PairState) (C D : Family) :=
  ∀ A B : Family, A.image mask = t.1.toFinset → B.image mask = t.2.toFinset →
    ∃ p u, Set.InjOn p (↑firstNine : Set Point) ∧ Rainbow p u A ∧ Rainbow p u B ∧
      Rainbow p u C ∧ Rainbow p u D ∧ Extra firstNine p u C D

def Square (t : PairState) (k m : ℕ) : Prop :=
  ∀ C D : Family, Row firstNine C → Row firstNine D → C.card = k → D.card = k →
    Disjoint C D → ∀ i j, atRow k C i → atRow k D j →
    m.testBit i = true → m.testBit j = true → Can t C D

def Cover (t : PairState) (k : ℕ) : Prop :=
  ∃ ms : List ℕ, (∀ m ∈ ms, Square t k m) ∧
    ∀ i < (allRows k).length, ∃ start len, start ≤ i ∧ i < start+len ∧
      sweep ms (allRows k).length start len = true

theorem Cover.apply {t : PairState} {k : ℕ} (cover : Cover t k) {C D : Family}
    (c : Row firstNine C) (d : Row firstNine D) (sc : C.card = k) (sd : D.card = k)
    (off : Disjoint C D) : Can t C D := by
  obtain ⟨ms,valid,ok⟩ := cover
  obtain ⟨i,hi,ci⟩ := rowIndex k C c sc
  obtain ⟨j,hj,dj⟩ := rowIndex k D d sd
  obtain ⟨a,b,l,h,s⟩ := ok i hi
  obtain ⟨m,v,x,y⟩ := sweep_hit s l h hj
  exact valid _ v C D c d sc sd off i j ci dj x y

theorem rootSquares {t : PairState} (one : Cover t 1) (two : Cover t 2) (four : Cover t 4) :
    RootBank t := by
  intro A B C D a b c d eq which off
  rcases which with h|h|h
  · exact one.apply c d h (eq.symm.trans h) off A B a b
  · exact two.apply c d h (eq.symm.trans h) off A B a b
  · exact four.apply c d h (eq.symm.trans h) off A B a b
end EFL13M33Three.QuadNine
