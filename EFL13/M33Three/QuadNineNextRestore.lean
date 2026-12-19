module
public import EFL13.M33Three.QuadNineNextRoute
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Next
open EFLOuter (bit_mask)
variable {H A B C U : Family} {es : List ℕ} {W : Board}
theorem fixed (W : Board) {R : Family} {r : List ℕ} (h : Listed R r) : Matches W R (record W r) := by
  have eq : R.image mask = r.toFinset := h
  constructor
  · intro i
    rw [record,eq,List.mem_toFinset]
    exact marks_bit r i
  · have iff0 : r.any (fun m => m.testBit 0) = true ↔ (0 : Point) ∈ support R := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ma,bit⟩
        have j := List.mem_toFinset.mpr ma
        rw [← eq] at j
        obtain ⟨M,n,rfl⟩ := mem_image.mp j
        exact mem_biUnion.mpr ⟨M,n,(bit_mask M 0).mp bit⟩
      · intro i
        obtain ⟨M,n,e⟩ := mem_biUnion.mp i
        exact ⟨mask M,List.mem_toFinset.mp (eq ▸ mem_image_of_mem mask n),(bit_mask M 0).mpr e⟩
    simp only [record,iff0]
  · exact fun _ _ z valid => rowOK eq z valid
  · exact fun _ z => (good (D := W) (r := r) z).1



theorem short (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3) (g : Valid H U 3) (W : Board) :
    ∃ v ∈ pool es W, Matches W U v := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover 3 U g.row g.size
  have allowedAll : r.all (allowed es) = true := by
    apply List.all_eq_true.mpr
    intro e he
    have j := List.mem_toFinset.mpr he
    rw [← eq] at j
    obtain ⟨M,n,rfl⟩ := mem_image.mp j
    rcases mem_union.mp (g.sub n) with t|t
    · have h3 := tr _ t
      have := g.row.size M n
      omega
    · exact avoids ls (mem_filter.mp t).2
  exact ⟨record W r,List.mem_reverse.mpr (List.mem_map.mpr
    ⟨r,List.mem_filter.mpr ⟨m,allowedAll⟩,rfl⟩),fixed W eq⟩

def cost (R : Family) : ℕ := if (0 : Point) ∈ support R then 1 else 0

def Paintable (H A B C U : Family) :=
  ∃ c : Line → Shade, Works firstNine H c ∧ Fits c 8 A ∧ Fits c 8 B ∧ Fits c 8 C ∧ Fits c 8 U

theorem restore {pairs : PairList} {cap : ℕ} (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (ok : check es W = true) (norm : Routes H cap pairs)
    (boards : ∀ q ∈ pairs, square W (tickets es W) (pool es W) cap q = true)
    (ga : Valid H A 4) (gb : Valid H B 4) (gc : Valid H C 4) (gu : Valid H U 3)
    (ca : (0 : Point) ∉ support A) (cb : 1 < cap ∨ (0 : Point) ∉ support B)
    (ab : Disjoint A B) (ac : Disjoint A C) (au : Disjoint A U)
    (bc : Disjoint B C) (bu : Disjoint B U) (cu : Disjoint C U)
    (budget : cost B + cost C + cost U ≤ cap) : Paintable H A B C U := by
  obtain ⟨σ,p,q,m,ra,rb⟩ := norm A B ga gb ca cb ab
  have aa := fixed W ra
  have bb := fixed W rb
  have cc := gc.move p
  obtain ⟨v,n,cv⟩ := match_ticket W ls tr cc.row cc.size cc.sub
  obtain ⟨u,t,uu⟩ := short ls tr (gu.move p) W
  obtain ⟨k,ak,bk,ck,uk⟩ := hit (boards q m) n t (aa.apart cv (send_apart σ ac))
    (bb.apart cv (send_apart σ bc)) (aa.apart uu (send_apart σ au))
    (bb.apart uu (send_apart σ bu)) (cv.apart uu (send_apart σ cu))
    (by simpa only [bb.cost,cv.cost,uu.cost,p.hub,cost] using budget)
  obtain ⟨c,pc,lit⟩ := colors ls ok (cv.live k ck)
  have ws : Works (firstNine.map σ) (send σ H) c := by rw [p.nine,p.triples];exact pc
  exact ⟨_,pullWorks ws,pullFits (aa.valid k c ak (fun M d => lit M ((ga.move p).sub d))),
    pullFits (bb.valid k c bk (fun M d => lit M ((gb.move p).sub d))),
    pullFits (cv.valid k c ck (fun M d => lit M (cc.sub d))),
    pullFits (uu.valid k c uk (fun M d => lit M ((gu.move p).sub d)))⟩
end Next
end EFL13M33Three.QuadNine.Stripe3.Two
