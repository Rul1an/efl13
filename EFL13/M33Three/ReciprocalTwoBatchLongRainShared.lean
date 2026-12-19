module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairSquare
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.RainShared
open Finset LL NineRows
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option autoImplicit false

structure Kit where
  E0 : Rep
  d : ℕ
  inc : ℕ → ℕ
  raw : ℕ → ℕ
  live : ℕ → Bool
  usable : ℕ → Bool
  paint : ℕ → ℕ → Shade

namespace Kit
variable (r : Kit)
def bits (k : ℕ) := if r.live k then r.raw k else 0
def quick (k : ℕ) (t : Rep) : Bool :=
  t.all fun m => decide (m < 8192) && r.paint k m != 0 &&
    t.all fun n => m == n || r.paint k m != r.paint k n

def entered (p : ℕ) (R : Layer) :=
  R.zipIdx.all fun a => a.1.all fun m => decide (m < 8192) &&
    r.E0.contains m && (r.inc m).testBit (p+a.2)

theorem locate {p i m : ℕ} {R : Layer} (listing : r.entered p R = true) (hi : i < R.length)
    (h : m ∈ R[i]) : m < 8192 ∧ m ∈ r.E0 ∧ (r.inc m).testBit (p+i) = true := by
  have mem : (R[i],i) ∈ R.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have f := List.all_eq_true.mp (List.all_eq_true.mp listing _ mem) _ h
  obtain ⟨a,t⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨of_decide_eq_true u,List.contains_iff_mem.mp v,t⟩

/-- Each pair contributes all its selected rows at once, offset by its shade. -/
def place (k m : ℕ) := r.d * (r.paint k m).val
def stamp (k m : ℕ) := ((r.raw k) &&& r.inc m) <<< r.place k m
def collect (k : ℕ) : Rep → ℕ → Bool
  | [],_ => true
  | m::ms,u =>
    let v := r.stamp k m
    (v &&& u == 0) && collect k ms (u ||| v)

def active (k i m : ℕ) := (r.raw k).testBit i = true ∧ (r.inc m).testBit i = true

theorem stamped {k i m : ℕ} (a : r.active k i m) :
    (r.stamp k m).testBit (r.place k m + i) = true := by
  rw [stamp,Nat.testBit_shiftLeft,decide_eq_true (by omega : r.place k m + i ≥ r.place k m),
      Bool.true_and,Nat.add_sub_cancel_left,Nat.testBit_and,a.1,a.2]
  rfl

theorem clear {k i m u : ℕ} {E : Rep} (test : r.collect k E u = true)
    (hm : m ∈ E) (a : r.active k i m) : u.testBit (r.place k m+i) = false := by
  induction E generalizing u with
  | nil => simp at hm
  | cons e es ih =>
    change ((r.stamp k e &&& u == 0) && r.collect k es (u ||| r.stamp k e)) = true at test
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp test
    rcases List.mem_cons.mp hm with eq|hs
    · subst e
      have h := congrArg (fun z : ℕ => z.testBit (r.place k m+i)) (eq_of_beq hit)
      simpa only [Nat.testBit_and,r.stamped a,Bool.true_and,Nat.zero_testBit] using h
    · have h := ih rest hs
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
      exact h.1

theorem apart {k i m n u : ℕ} {E : Rep} (test : r.collect k E u = true)
    (hm : m ∈ E) (hn : n ∈ E) (a : r.active k i m) (b' : r.active k i n)
    (eq : r.paint k m = r.paint k n) : m = n := by
  induction E generalizing u with
  | nil => simp at hm
  | cons e es ih =>
    have rest : r.collect k es (u ||| r.stamp k e) = true := (Bool.and_eq_true_iff.mp test).2
    have same : r.place k m = r.place k n := by rw [place,place,eq]
    rcases List.mem_cons.mp hm with em|em
    · subst e
      rcases List.mem_cons.mp hn with sn|sn
      · exact sn.symm
      have h := r.clear rest sn b'
      rw [← same,Nat.testBit_or,r.stamped a,Bool.or_true] at h
      contradiction
    rcases List.mem_cons.mp hn with en|en
    · subst e
      have h := r.clear rest em a
      rw [same,Nat.testBit_or,r.stamped b',Bool.or_true] at h
      contradiction
    exact ih rest em en

def block (k : ℕ) := r.collect k r.E0 (2^r.d-1)
def testKey (k : ℕ) := !r.live k || (r.usable k && r.block k)

theorem discharge {k i p : ℕ} {R : Layer} (listing : r.entered p R = true) (hi : i < R.length)
    (bound : p+i < r.d) (cert : r.testKey k = true) (hit : (r.bits k).testBit (p+i) = true) :
    r.quick k R[i] = true := by
  have a : r.live k = true := by
    by_contra no
    simp [bits,no] at hit
  have pass : r.block k = true := by
    simp only [testKey,a,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
    exact cert.2
  rw [bits,ite_eq_left a] at hit
  have keep (m : ℕ) (hm : m ∈ R[i]) : r.active k (p+i) m :=
    ⟨hit,(r.locate listing hi hm).2.2⟩
  simp only [quick,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq]
  intro m hm
  obtain ⟨smallM,mem,_⟩ := r.locate listing hi hm
  refine ⟨⟨smallM,?_⟩,?_⟩
  · intro eq
    have h := r.clear (k:=k) (E:=r.E0) (u:=2^r.d-1) pass mem (keep m hm)
    have z : r.place k m = 0 := by simp [place,eq]
    rw [z,Nat.zero_add,Nat.testBit_two_pow_sub_one,decide_eq_true bound] at h
    contradiction
  · intro n hn
    by_cases q : r.paint k m = r.paint k n
    · exact Or.inl (r.apart (k:=k) (E:=r.E0) (u:=2^r.d-1) pass mem (r.locate listing hi hn).2.1
        (keep m hm) (keep n hn) q)
    exact Or.inr q

def RangeOK (lo hi : ℕ) := ∀ k, lo ≤ k → k < hi → r.testKey k = true

theorem rangeOk {lo hi : ℕ}
    (h : (List.range' lo (hi-lo)).all r.testKey = true) : r.RangeOK lo hi := by
  intro k a z
  exact List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨a,by omega⟩)

theorem combine {lo mid hi : ℕ} (a : r.RangeOK lo mid) (z : r.RangeOK mid hi) :
    r.RangeOK lo hi := by
  intro k x y
  by_cases b' : k < mid
  · exact a k x b'
  exact z k (by omega) y


theorem allOK {N : ℕ} (h : r.RangeOK 0 N) (bound : ∀ k, r.live k = true → k < N)
    (k : ℕ) : r.testKey k = true := by
  by_cases on : r.live k = true
  · exact h k (Nat.zero_le _) (bound k on)
  simp [testKey,on]

theorem usableOf {k : ℕ} (on : r.live k = true) (cert : r.testKey k = true) :
    r.usable k = true := by
  simp only [testKey,on,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
  exact cert.1

end Kit

def makeAtlas {T : Family} {wide thirds : Layer} {m n : ℕ}
    (live : ℕ → Bool) (b : ℕ → ℕ) (s : ℕ → List Bool) (ok : ℕ → Family → Prop)
    (size : thirds.length = n)
    (shorter : ∀ A, Need T 3 A → A ∈ thirds.map base)
    (full : ∀ A, Full T A → A ∈ (wide.take m).map base)
    (len : ∀ k, (s k).length = n)
    (longOK : ∀ {k i : ℕ}, ∀ hi : i < wide.length, (b k).testBit i = true → ok k (base wide[i]))
    (shortOK : ∀ {k i : ℕ}, ∀ hi : i < thirds.length, (s k)[i]? = some true → ok k (base thirds[i]))
    (word : ∀ k, live k = true →
      ∃ (σ : Point ↪ Point) (f : Line → Shade) (v : Shade) (p : Board),
        firstNine.map σ = firstNine ∧ send σ T = T ∧ Works firstNine T f ∧
        LongBranches T f v p ∧ ∀ B, ok k B → Fits (fun e => f (e.map σ)) v B)
    (cache : ℕ → ℕ) (correct : ∀ k, live k = true → cache k = tail m n (b k) (s k)) :
    Squares.Atlas T wide := by
  refine ⟨m,n,live,b,s,cache,ok,fun k _ => (len k).ge,correct,?_,?_,?_,word⟩
  · exact fun _ hi _ => longOK hi
  · intro B h
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (shorter B h)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mt
    exact ⟨j,by rwa [size] at hj,fun _ => shortOK hj⟩
  intro B h
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (full B h)
  obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp mt
  exact ⟨j,(lt_min_iff.mp hj).1,fun _ => longOK (lt_min_iff.mp hj).2⟩
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.RainShared
