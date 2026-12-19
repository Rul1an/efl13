module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdChart
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Grids := ∀ q ∈ lastRows, grid smaller q = true
theorem recover (h : Grids) {A B C U : Family}
    (ga : Good A 4) (gb : Good B 4) (gc : Good C 4) (gu : Good U 3)
    (ca : (0 : Point) ∉ support A) (cb : (0 : Point) ∉ support B)
    (ab : Disjoint A B) (ac : Disjoint A C) (au : Disjoint A U)
    (bc : Disjoint B C) (bu : Disjoint B U) (cu : Disjoint C U)
    (gap : (0 : Point) ∉ support C ∨ (0 : Point) ∉ support U) :
    Painted A B C U := by
  obtain ⟨σ,p,q,m,ra,rb⟩ := ready A B ga gb ca cb ab
  obtain ⟨c,w,u,v,x,y⟩ := grid_ok (h q m) ra rb (ga.move p) (gb.move p) (gc.move p) (gu.move p)
    (send_apart σ ac) (send_apart σ au) (send_apart σ bc) (send_apart σ bu) (send_apart σ cu)
    (gap.imp p.cold p.cold)
  have ws : Works (firstNine.map σ) (send σ T) c := by rw [p.nine,p.triples];exact w
  exact ⟨_,pullWorks ws,pullFits u,pullFits v,pullFits x,pullFits y⟩

theorem order (R : Fin 4 → Family)
    (bound : (univ.filter (fun i => (0 : Point) ∈ support (R i))).card ≤ 1) :
    ∃ i j k : Fin 4, (0 : Point) ∉ support (R i) ∧ (0 : Point) ∉ support (R j) ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3 ∧
      (∀ a, a = i ∨ a = j ∨ a = k ∨ a = 3) := by
  have off (i j : Fin 4) (ne : i ≠ j) (h : (0 : Point) ∈ support (R i)) :
      (0 : Point) ∉ support (R j) := fun g =>
    ne (card_le_one.mp bound i (mem_filter.mpr ⟨mem_univ _,h⟩) j (mem_filter.mpr ⟨mem_univ _,g⟩))
  by_cases a : (0 : Point) ∈ support (R 0)
  · exact ⟨1,2,0,off 0 1 (by decide) a,off 0 2 (by decide) a,by decide +kernel⟩
  by_cases b : (0 : Point) ∈ support (R 1)
  · exact ⟨0,2,1,a,off 1 2 (by decide) b,by decide +kernel⟩
  exact ⟨0,1,2,a,b,by decide +kernel⟩

theorem setReady (h : Grids) (R : Fin 4 → Family)
    (g : ∀ i, Good (R i) (if i=3 then 3 else 4))
    (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (bound : (univ.filter (fun i => (0 : Point) ∈ support (R i))).card ≤ 1) :
    ∃ c : Line → Shade, Works firstNine T c ∧ ∀ i, Fits c 8 (R i) := by
  obtain ⟨i,j,k,a,b,ij,ik,jk,iu,ju,ku,all⟩ := order R bound
  have gap : (0 : Point) ∉ support (R k) ∨ (0 : Point) ∉ support (R 3) := by
    by_contra! no
    exact ku (card_le_one.mp bound k (mem_filter.mpr ⟨mem_univ _,no.1⟩) 3
      (mem_filter.mpr ⟨mem_univ _,no.2⟩))
  have big (x : Fin 4) (d : x ≠ 3) : Good (R x) 4 := by simpa only [ite_eq_right d] using g x
  have small : Good (R 3) 3 := by simpa using g 3
  obtain ⟨c,p,va,vb,vc,vd⟩ := recover h (big i iu) (big j ju) (big k ku) small a b
    (dis _ _ ij) (dis _ _ ik) (dis _ _ iu) (dis _ _ jk) (dis _ _ ju) (dis _ _ ku) gap
  refine ⟨c,p,?_⟩
  intro l
  rcases all l with rfl|rfl|rfl|rfl
  · exact va
  · exact vb
  · exact vc
  · exact vd
end EFL13M33Three.QuadNine.Stripe3.Two
