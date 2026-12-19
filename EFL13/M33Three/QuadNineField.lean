module
public import EFL13.M33Three.QuadNineSpace
@[expose] public section
namespace EFL13M33Three.QuadNine.Field
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
abbrev Pal := ℕ × ℕ
abbrev Sheet := List (List ℕ × ℕ)
def sound (p : Pal) := packedOK p.1 && backOK p.1 p.2 &&
  (gen [] 9 2 448).all fun e => tone p.1 e != 0

def allows (n : ℕ) (r : List ℕ) (p : Pal) :=
  rootCheck p.1 0 r && (n == 0 || decide (n ≤ nbits (holes p.1 p.2 0 r)))

def stamp (n : ℕ) (r : List ℕ) : List Pal → ℕ → Bool
  | [], m => m == 0
  | p :: ps, m => (!m.testBit 0 || allows n r p) && stamp n r ps (m >>> 1)
def approved (ps : List Pal) (n : ℕ) (a : Sheet) :=
  a.all (fun r => stamp n r.1 ps r.2)
def whole (k : ℕ) (a : Sheet) :=
  ((gen [] 9 (2*k) 63).flatMap (partitions k)).all (fun r => a.any (fun z => z.1 == r))
def cross (a c d : Sheet) :=
  a.all fun v => a.all fun w => c.all fun y => d.all fun z => v.2 &&& w.2 &&& y.2 &&& z.2 != 0

variable {ps : List Pal} {n i m : ℕ} {r : List ℕ} {a c d : Sheet}
theorem hit (ok : stamp n r ps m = true) (b : m.testBit i = true) :
    ∃ p, ps[i]? = some p ∧ allows n r p = true := by
  induction ps generalizing i m with
  | nil => simp [stamp] at ok; simp [ok] at b
  | cons p ps ih =>
    rw [stamp,Bool.and_eq_true] at ok
    cases i with
    | zero => exact ⟨p,rfl,by simpa [b] using ok.1⟩
    | succ i =>
      have u : (m >>> 1).testBit i = true := by rw [Nat.testBit_shiftRight,Nat.add_comm];exact b
      simpa using ih ok.2 u

theorem locate {R : Family} {k : ℕ} (h : Row firstNine R)
    (sub : support R ⊆ room 63) (count : R.card = k) (all : whole k a = true) :
    ∃ z ∈ a, R.image mask = z.1.toFinset := by
  obtain ⟨r,hr,eq,_⟩ := partitions_cover k R h count
  have g := genNine (k := 2*k) (h.card.trans (by rw [count])) sub (show room 63 ⊆ firstNine from filter_subset _ _)
  rw [show mask (room 63) = 63 by decide +kernel] at g
  obtain ⟨z,zmem,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp all r (List.mem_flatMap.mpr ⟨_,g,hr⟩))
  exact ⟨z,zmem,by rw [beq_iff_eq.mp e];exact eq⟩

theorem combine {v w y z : List ℕ × ℕ}
    (sa : approved ps 0 a = true) (sc : approved ps 4 c = true) (sd : approved ps 3 d = true)
    (all : cross a c d = true) (hv : v ∈ a) (hw : w ∈ a) (hy : y ∈ c) (hz : z ∈ d) :
    ∃ p ∈ ps, allows 0 v.1 p = true ∧ allows 0 w.1 p = true ∧
      allows 4 y.1 p = true ∧ allows 3 z.1 p = true := by
  have ne := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all v hv) w hw) y hy) z hz
  have yes : ∃ i, (v.2 &&& w.2 &&& y.2 &&& z.2).testBit i = true := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    simpa using no i
  simp only [Nat.testBit_and,Bool.and_eq_true] at yes
  obtain ⟨i,⟨⟨b,e⟩,f⟩,g⟩ := yes
  obtain ⟨p,pv,l⟩ := hit (List.all_eq_true.mp sa v hv) b
  obtain ⟨u,pu,j⟩ := hit (List.all_eq_true.mp sa w hw) e
  obtain ⟨t,pt,k⟩ := hit (List.all_eq_true.mp sc y hy) f
  obtain ⟨s,ps',q⟩ := hit (List.all_eq_true.mp sd z hz) g
  have := Option.some.inj (pu.symm.trans pv)
  subst u
  have := Option.some.inj (pt.symm.trans pv)
  subst t
  have := Option.some.inj (ps'.symm.trans pv)
  subst s
  exact ⟨p,List.mem_of_getElem? pv,l,j,k,q⟩
end EFL13M33Three.QuadNine.Field
