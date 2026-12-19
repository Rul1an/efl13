module
public import EFL13.M33Three.QuadNineColdRoute
public import EFL13.M33Three.QuadNineColdMatch
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def trim (a b : Ticket) (rows : List Ticket) := rows.filter fun v =>
  (a.1 &&& v.1) == 0 && (b.1 &&& v.1) == 0

def grid (short : List Ticket) (q : List ℕ × List ℕ) :=
  let a := record D q.1
  let b := record D q.2
  let live := a.2.2 &&& b.2.2
  let ys := trim a b short
  let ys0 := ys.filter fun v => v.2.1 == 0
  (trim a b rs).all fun x =>
    let z := live &&& x.2.2
    (if x.2.1 == 0 then ys else ys0).all fun y =>
      (x.1 &&& y.1) != 0 || (z &&& y.2.2) != 0

variable {A B C U : Family} {q : List ℕ × List ℕ} {a b x y : Ticket}
theorem trim_mem (p : Matches D A a) (s : Matches D B b) (t : Matches D C x)
    (ac : Disjoint A C) (bc : Disjoint B C) {us : List Ticket} (m : x ∈ us) :
    x ∈ trim a b us :=
  List.mem_filter.mpr ⟨m,(by rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr (p.apart t ac),
    beq_iff_eq.mpr (s.apart t bc)⟩)⟩

def Painted (A B C U : Family) :=
  ∃ c : Line → Shade, Works firstNine T c ∧ Fits c 8 A ∧ Fits c 8 B ∧ Fits c 8 C ∧ Fits c 8 U

theorem grid_ok (h : grid smaller q = true) (ra : Listed A q.1) (rb : Listed B q.2)
    (ga : Good A 4) (gb : Good B 4) (gc : Good C 4) (gu : Good U 3)
    (ac : Disjoint A C) (au : Disjoint A U) (bc : Disjoint B C) (bu : Disjoint B U)
    (cu : Disjoint C U) (gap : (0 : Point) ∉ support C ∨ (0 : Point) ∉ support U) :
    Painted A B C U := by
  obtain ⟨v,m,cv⟩ := fullMatch gc.row gc.size gc.sub
  obtain ⟨w,n,uw⟩ := shortMatch gu.row gu.size gu.sub
  have av := fixedMatch ra
  have bv := fixedMatch rb
  have p := List.all_eq_true.mp h v (trim_mem av bv cv ac bc m)
  let ys := trim (record D q.1) (record D q.2) smaller
  have mem : w ∈ ys := trim_mem av bv uw au bu n
  have pick : w ∈ (if v.2.1 == 0 then ys else ys.filter (fun y => y.2.1 == 0)) := by
    split
    · exact mem
    next t =>
      apply List.mem_filter.mpr
      refine ⟨mem,?_⟩
      rcases gap with d|d
      · exact False.elim (t (by simp [cv.cost,d]))
      · simp [uw.cost,d]
  have z := List.all_eq_true.mp p w pick
  simp [cv.apart uw cu] at z
  have bit : ∃ k, (record D q.1).2.2.testBit k = true ∧ (record D q.2).2.2.testBit k = true ∧
      v.2.2.testBit k = true ∧ w.2.2.testBit k = true := by
    by_contra! no
    apply z
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and,Bool.and_eq_true,Nat.zero_testBit,Bool.false_eq_true,iff_false]
    rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
    exact no k ha hb hc hd
  obtain ⟨k,aa,bb,cc,dd⟩ := bit
  obtain ⟨c,pc,lit⟩ := colors ls ok (cv.live k cc)
  exact ⟨c,pc,av.valid k c aa (fun M m => lit M (ga.sub m)),
    bv.valid k c bb (fun M m => lit M (gb.sub m)),
    cv.valid k c cc (fun M m => lit M (gc.sub m)),
    uw.valid k c dd (fun M m => lit M (gu.sub m))⟩
end EFL13M33Three.QuadNine.Stripe3.Two
