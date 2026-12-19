module
public import EFL13.M33Three.QuadNineTwinHalf
public import EFL13.M33Three.QuadNineTwinRoute
public import EFL13.M33Three.QuadNineNextRestore
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {H A B C U : Family} {es : List ℕ} {W : Board} {cap : ℕ} {blocks : Blocks}
def Checks (W : Board) (s : List Ticket) (cap : ℕ) (blocks : Blocks) :=
  ∀ t ∈ blocks, t.2.all (fun u => verify W s cap (t.1,u)) = true

theorem solve (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (ok : check es W = true) (tab : Checks W (pool es W) cap blocks) (f : Found blocks A B)
    (ga : Valid H A 4) (gb : Valid H B 4) (gc : Valid H C 3) (gu : Valid H U 3)
    (ac : Disjoint A C) (au : Disjoint A U)
    (bc : Disjoint B C) (bu : Disjoint B U) (cu : Disjoint C U)
    (budget : cost A + cost B + cost C + cost U ≤ cap) : Paintable H A B C U := by
  obtain ⟨t,m,y,n,ra,rb⟩ := f
  have aa := fixed W ra
  have bb := fixed W rb
  obtain ⟨v,p,cv⟩ := short ls tr gc W
  obtain ⟨u,q,uu⟩ := short ls tr gu W
  have vx : v ∈ trim (record W t.1) (record W y) (pool es W) :=
    List.mem_filter.mpr ⟨p,by rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr (aa.apart cv ac),
      beq_iff_eq.mpr (bb.apart cv bc)⟩⟩
  have uy : u ∈ trim (record W t.1) (record W y) (pool es W) :=
    List.mem_filter.mpr ⟨q,by rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr (aa.apart uu au),
      beq_iff_eq.mpr (bb.apart uu bu)⟩⟩
  have h := List.all_eq_true.mp (tab t m) y n
  have z := test_ok h vx uy (cv.apart uu cu) (by
    simp only [aa.cost,bb.cost,cv.cost,uu.cost]
    unfold cost at budget
    omega)
  have ex : ∃ k, (record W t.1).2.2.testBit k = true ∧ (record W y).2.2.testBit k = true ∧
        v.2.2.testBit k = true ∧ u.2.2.testBit k = true := by
    by_contra! no
    apply z
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and,Bool.and_eq_true,Nat.zero_testBit,Bool.false_eq_true,iff_false]
    rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
    exact no k ha hb hc hd
  obtain ⟨k,ak,bk,ck,uk⟩ := ex
  obtain ⟨c,pc,lit⟩ := colors ls ok (cv.live k ck)
  exact ⟨c,pc,aa.valid k c ak (fun M d => lit M (ga.sub d)),bb.valid k c bk (fun M d => lit M (gb.sub d)),
    cv.valid k c ck (fun M d => lit M (gc.sub d)),uu.valid k c uk (fun M d => lit M (gu.sub d))⟩

theorem flip (h : Paintable H B A C U) : Paintable H A B C U := by
  obtain ⟨c,w,b,a,d⟩ := h
  exact ⟨c,w,a,b,d⟩

theorem moveBack (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (ok : check es W = true) (tab : Checks W (pool es W) cap blocks) (r : Route H cap blocks)
    (ga : Valid H A 4) (gb : Valid H B 4) (gc : Valid H C 3) (gu : Valid H U 3)
    (ab : Disjoint A B) (ac : Disjoint A C) (au : Disjoint A U)
    (bc : Disjoint B C) (bu : Disjoint B U) (cu : Disjoint C U)
    (budget : cost A + cost B + cost C + cost U ≤ cap)
    (ca : 1 < cap ∨ (0 : Point) ∉ support A) : Paintable H A B C U := by
  obtain ⟨σ,p,found⟩ := r A B ga gb ca ab
  have bd (V : Family) : cost (send σ V) = cost V := by simp only [cost,p.hub]
  have paint : Paintable H (send σ A) (send σ B) (send σ C) (send σ U) := by
    rcases found with f|f
    · exact solve ls tr ok tab f (ga.move p) (gb.move p) (gc.move p) (gu.move p)
        (send_apart σ ac) (send_apart σ au) (send_apart σ bc) (send_apart σ bu)
        (send_apart σ cu) (by simpa only [bd] using budget)
    · exact flip (solve ls tr ok tab f (gb.move p) (ga.move p) (gc.move p) (gu.move p)
        (send_apart σ bc) (send_apart σ bu) (send_apart σ ac) (send_apart σ au)
        (send_apart σ cu) (by simp only [bd]; omega))
  obtain ⟨c,w,a,b,d,e⟩ := paint
  have ws : Works (firstNine.map σ) (send σ H) c := by rw [p.nine,p.triples];exact w
  exact ⟨_,pullWorks ws,pullFits a,pullFits b,pullFits d,pullFits e⟩
end EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin
