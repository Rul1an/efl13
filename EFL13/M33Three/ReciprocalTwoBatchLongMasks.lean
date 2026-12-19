module
public import EFL13.M33Three.ReciprocalTwoBatchLongTwin
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Masks
open Finset LL NineRows
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask)
open OddTwo.Small (col colour)
open OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

/-- Each consecutive pair of blocks gives both possible orientations. -/
structure Data where
  pool : List Cell
  width : ℕ
  pairs : ℕ
  pack : ℕ
  directions : List (ℕ × ℕ)
  live : List ℕ

def Data.slot (D : Data) (i : ℕ) : List Cell :=
  (D.pool.zipIdx.filter fun z => D.pack.testBit (D.width * i + z.2)).map Prod.fst

def Data.widthBits (D : Data) := 2 * D.pairs

def five (p a : List Cell) : Bool :=
  (decide (5 ≤ a.length) && decide (a.map Prod.fst).Nodup) &&
  (decide (a.map Prod.snd).Nodup && a.all fun z => p.contains z)

def boards (D : Data) : Bool :=
  (List.range D.widthBits).all fun i =>
    let a := D.slot i
    let b := D.slot (i ^^^ 1)
    (five D.pool a && five D.pool b) && a.all fun x => !(b.contains x)

def canUse (w m : ℕ) (z : Cell) :=
  !m.testBit z.1.val && col w m != z.2

def testSide (w m i : ℕ) (a : List Cell) (v : ℕ) :=
  !v.testBit i || decide (3 ≤ (a.filter (canUse w m)).length)

def sides (D : Data) (w m : ℕ) (v : ℕ × ℕ) : Bool :=
  (List.range D.widthBits).all fun i =>
    testSide w m i (D.slot i) v.1 &&
    testSide w m i (D.slot (i ^^^ 1)) v.2

def avoids (D : Data) (z : Cell) (v : ℕ) : Bool :=
  decide (v < 2 ^ D.widthBits) &&
    (List.range D.widthBits).all fun i => !v.testBit i ||
      (!(D.slot i).contains z && !(D.slot (i ^^^ 1)).contains z)

def intersects (D : Data) : Bool :=
  D.directions.all fun a => D.directions.all fun b =>
    D.live.all fun l => a.1 &&& b.2 &&& l != 0

def check (D : Data) (w : ℕ) (E : List ℕ) : Bool :=
  (boards D && (D.pool.all fun z => D.live.any (avoids D z))) &&
  ((E.all fun m => D.directions.any (sides D w m)) && intersects D)

variable {D : Data} {w : ℕ} {u : Shade} {T : Family} {E : List ℕ}

theorem five_sound {p a : List Cell} (ok : five p a = true) :
    FiveCells p.toFinset a.toFinset ∧ a.Nodup := by
  simp only [five,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨size,pts⟩,colors,sub⟩ := ok
  have nd : a.Nodup := List.Nodup.of_map _ pts
  refine ⟨⟨?_,?_,?_,?_⟩,nd⟩
  · intro z hz
    exact List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp hz))
  · rwa [List.toFinset_card_of_nodup nd]
  · intro x hx y hy
    exact List.inj_on_of_nodup_map pts (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  intro x hx y hy
  exact List.inj_on_of_nodup_map colors (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)

theorem side_sound {e : Line} {a : List Cell} {i v : ℕ} (nd : a.Nodup)
    (pass : testSide w (mask e) i a v = true) (hit : v.testBit i = true) :
    3 ≤ (options a.toFinset (colour w) {e}).card := by
  have h : 3 ≤ (a.filter (canUse w (mask e))).length := by simpa [testSide,hit] using pass
  rw [← List.toFinset_card_of_nodup (nd.filter (canUse w (mask e)))] at h
  apply h.trans
  apply card_le_card
  intro z hz
  obtain ⟨m,kept⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  simp only [canUse,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at kept
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr m,?_,?_⟩
  · intro inside
    have mem : z.1 ∈ e := by simpa [support] using inside
    exact Bool.false_ne_true (kept.1.symm.trans ((bit_mask e z.1).mpr mem))
  intro clash
  exact kept.2 (by simpa [colour,eq_comm] using clash)

theorem checked (cover : ∀ e ∈ singles T (colour w) u, mask e ∈ E)
    (ok : check D w E = true) : TwinTest T (colour w) u D.pool.toFinset := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨boardsOK,poolOK⟩,singleOK,allHit⟩ := ok
  have chooseSides : ∀ e ∈ singles T (colour w) u, ∃ a ∈ D.directions,
      sides D w (mask e) a = true := by
    intro e m
    exact List.any_eq_true.mp (List.all_eq_true.mp singleOK _ (cover e m))
  have chooseLive : ∀ x ∈ D.pool.toFinset, ∃ b ∈ D.live, avoids D x b = true := by
    intro x h
    exact List.any_eq_true.mp (List.all_eq_true.mp poolOK _ (List.mem_toFinset.mp h))
  choose! pair member fit using chooseSides
  choose! l inLive free using chooseLive
  have proof (i) (hi : i < D.widthBits) :
      (five D.pool (D.slot i) = true ∧ five D.pool (D.slot (i ^^^ 1)) = true) ∧
      ∀ x ∈ D.slot i, x ∉ D.slot (i ^^^ 1) := by
    have h := List.all_eq_true.mp boardsOK i (List.mem_range.mpr hi)
    simpa [List.contains_iff_mem] using h
  apply twinOfMasks D.widthBits (fun i => (D.slot i).toFinset)
    (fun i => (D.slot (i ^^^ 1)).toFinset) (fun e => (pair e).1) (fun e => (pair e).2) l
  · intro i hi
    obtain ⟨⟨a,b⟩,dis⟩ := proof i hi
    exact ⟨(five_sound a).1,(five_sound b).1,disjoint_left.mpr fun x h k =>
      dis x (List.mem_toFinset.mp h) (List.mem_toFinset.mp k)⟩
  · intro x m i bit
    obtain ⟨bound,ok⟩ := Bool.and_eq_true_iff.mp (free x m)
    have hi : i < D.widthBits := by
      by_contra! h
      have lim := (of_decide_eq_true bound).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      rw [Nat.testBit_lt_two_pow lim] at bit
      contradiction
    refine ⟨hi,?_⟩
    have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    simpa [bit] using h
  · intro e m i hi bit
    have p := List.all_eq_true.mp (fit e m) i (List.mem_range.mpr hi)
    exact side_sound (five_sound (proof i hi).1.1).2 (Bool.and_eq_true_iff.mp p).1 bit
  · intro e m i hi bit
    have p := List.all_eq_true.mp (fit e m) i (List.mem_range.mpr hi)
    exact side_sound (five_sound (proof i hi).1.2).2 (Bool.and_eq_true_iff.mp p).2 bit
  intro e m f k x h
  exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp allHit _ (member e m)) _ (member f k)) _ (inLive x h))

open OrbitRows.SlimCells (domain domain_ok basic)

theorem finish {R : Rep} (listed : Stripe3.Listed (base R) R)
    (tr : ∀ M ∈ base R, M.card = 3) {E : List ℕ} {w : ℕ} {u : Shade} {p : List Cell}
    (dom : domain R w u E = true) (avoid : p.all (fun z => z.2 != u) = true)
    (b : basic R w p = true) (nd : p.Nodup) (sz : 4 ≤ p.length)
    (many : 2 ≤ (singles (base R) (colour w) u).card) (valid : check D w E = true) (ep : D.pool = p) :
    LongBranches (base R) (colour w) u p.toFinset := by
  obtain ⟨fr,db⟩ := Bool.and_eq_true_iff.mp b
  have twin : TwinTest (base R) (colour w) u p.toFinset := by
    rw [← ep]
    exact checked (domain_ok listed tr dom) valid
  refine ofTwin ?_ (by rw [List.toFinset_card_of_nodup nd]; exact sz) many ?_ twin
  · intro z m
    have h := List.all_eq_true.mp fr _ (List.mem_toFinset.mp m)
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at h
    refine ⟨h.1,bne_iff_ne.mp (List.all_eq_true.mp avoid _ (List.mem_toFinset.mp m)),?_⟩
    intro e n x
    exact (h.2 _ (Stripe3.listed_edges listed n)).resolve_left
      (by rw [(bit_mask e z.1).mpr x];decide)
  intro A r s _ two
  obtain ⟨t,mt,rfl⟩ := cover tr r s two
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

end EFL13M33Three.QuadNine.OddThree.LongRows.Masks
