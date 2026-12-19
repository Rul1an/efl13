module
public import EFL13.M33Three.ReciprocalTwoBatchLongNormalize
public import EFL13.M33Three.ReciprocalTwoBatchLongSaved5
public import EFL13.M33Three.ReciprocalTwoBatchLongFits18
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
open Finset LL NineRows Bundles
open EFL13Geometry (Family)
open Pilot18.Bridge (wide thirds wideSize thirdsSize)
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 30000
set_option maxRecDepth 8192
set_option autoImplicit false

structure Input where
  live : ℕ → Bool
  b : ℕ → ℕ
  s : ℕ → List Bool

def Input.flag (f : Input) (h k : ℕ) := f.live k && (f.b k).testBit h
def Input.plane (f : Input) (k : ℕ) := tail 30 170 (f.b k) (f.s k)
def Input.grid (f : Input) (h : ℕ) (gs : Layer) : Grid :=
  ⟨30,80,170,f.flag h,f.b,f.s,gs⟩

/-- Each block exposes its own union of admissible second-row positions. -/
def piece (f : Input) (cache : ℕ → ℕ) (h : ℕ) (gs : Layer) (v : ℕ) : Bool :=
  (gs.all fun g => g.all (f.flag h) && unionBits cache g == 2^28930-1) &&
    unionBits (common f.b 80) gs == v

theorem union_append {α : Type} (p : α → ℕ) (a b : List α) :
    unionBits p (a ++ b) = unionBits p a ||| unionBits p b := by
  induction a with
  | nil => simp [unionBits]
  | cons i l ih => rw [List.cons_append,unionBits,ih,unionBits,Nat.or_assoc]

variable {f : Input} {cache : ℕ → ℕ} {h : ℕ} {a b : Layer} {u v : ℕ}

theorem merge (x : piece f cache h a u = true) (y : piece f cache h b v = true) :
    piece f cache h (a ++ b) (u ||| v) = true := by
  simp only [piece,Bool.and_eq_true,beq_iff_eq,List.all_append,union_append] at x y ⊢
  exact ⟨⟨x.1,y.1⟩,congrArg₂ (· ||| ·) x.2 y.2⟩

theorem setMask (p : piece f cache h a u = true) (mask : u = v) :
    piece f cache h a v = true := mask ▸ p

theorem complete (correct : ∀ k, f.live k = true → cache k = f.plane k)
    (p : piece f cache h a (2^80-1) = true) : (f.grid h a).check = true := by
  obtain ⟨ok,full⟩ := Bool.and_eq_true_iff.mp p
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,full⟩
  intro g hg
  obtain ⟨flags,cover⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hg)
  have eq : unionBits cache g = unionBits f.plane g :=
    unionEq fun k m => correct k (Bool.and_eq_true_iff.mp (List.all_eq_true.mp flags k m)).1
  rw [eq] at cover
  exact Bool.and_eq_true_iff.mpr ⟨flags,cover⟩


def Valid (d : Input) (c : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < hi → d.live k = true → c k = d.plane k

def testRange (d : Input) (c : ℕ → ℕ) (lo hi : ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun k => !d.live k || c k == d.plane k

def splitAt (i : ℕ) (x y : ℕ → ℕ) (k : ℕ) := if k < i then x k else y k

theorem rangeOK {lo hi : ℕ} (hit : testRange f cache lo hi = true) :
    Valid f cache lo hi := by
  intro k low high onbit
  have h : k ∈ List.range' lo (hi-lo) := List.mem_range'_1.mpr ⟨low,by omega⟩
  have x := List.all_eq_true.mp hit _ h
  simpa [onbit] using x

theorem groupRange {lo mid hi : ℕ} {x y : ℕ → ℕ}
    (l : Valid f x lo mid) (r : Valid f y mid hi) :
    Valid f (splitAt mid x y) lo hi := by
  intro k low high onbit
  unfold splitAt
  split
  · exact l _ low (by omega) onbit
  exact r _ (by omega) high onbit


abbrev source := base Pilot18.Words.roots

structure Semantics (d : Input) (ok : ℕ → Family → Prop) : Prop where
  size : ∀ k, (d.s k).length = 170
  second : ∀ A, Need source 4 A → A ∈ wide.map base
  shorter : ∀ A, Need source 3 A → A ∈ thirds.map base
  full : ∀ A, Full source A → A ∈ (wide.take 30).map base
  longOK : ∀ {k i : ℕ}, ∀ hi : i < wide.length, (d.b k).testBit i = true → ok k (base wide[i])
  shortOK : ∀ {k i : ℕ}, ∀ hi : i < thirds.length, (d.s k)[i]? = some true → ok k (base thirds[i])
  word : ∀ k, d.live k = true →
    ∃ (σ : Point ↪ Point) (g : Line → Shade) (z : Shade) (p : Board),
      firstNine.map σ = firstNine ∧ send σ source = source ∧ Works firstNine source g ∧
      LongBranches source g z p ∧ ∀ B, ok k B → Fits (fun e => g (e.map σ)) z B

theorem row {ok : ℕ → Family → Prop} (hyp : Semantics f ok)
    (correct : ∀ k, f.live k = true → cache k = f.plane k)
    (hlim : h < wide.length) (p : piece f cache h a (2^80-1) = true) :
    RowBank source (base wide[h]) := by
  refine ⟨f.grid h a,ok,?_,complete correct p⟩
  constructor
  · intro k _
    exact (hyp.size k).ge
  · intro B m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (hyp.second B m)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mt
    exact ⟨j,by rwa [wideSize] at hj,fun _ => hyp.longOK hj⟩
  · intro B m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (hyp.shorter B m)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mt
    exact ⟨j,by rwa [thirdsSize] at hj,fun _ => hyp.shortOK hj⟩
  · intro B m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (hyp.full B m)
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp mt
    exact ⟨j,(lt_min_iff.mp hj).1,fun _ => hyp.longOK (lt_min_iff.mp hj).2⟩
  intro k hk
  have yes : f.live k = true ∧ (f.b k).testBit h = true := Bool.and_eq_true_iff.mp hk
  obtain ⟨σ,g,z,P,y,t,works,ready,fit⟩ := hyp.word k yes.1
  exact ⟨σ,g,z,P,y,t,works,ready,fit _ (hyp.longOK hlim yes.2),fit⟩

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
