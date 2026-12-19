module
public import EFL13.M33Three.ReciprocalTwoBatchLink332
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit

theorem twoRel322 {α β : Type} (R : α → β → Prop)
    (pts : ∃ x i y j, R x i ∧ R y j ∧ x ≠ y)
    (cols : ∃ u p v q, R u p ∧ R v q ∧ p ≠ q) :
    ∃ x i y j, R x i ∧ R y j ∧ x ≠ y ∧ i ≠ j := by
  obtain ⟨x,i,y,j,a,b,xy⟩ := pts
  obtain ⟨u,p,v,q,c,d,pq⟩ := cols
  by_cases same : i = j
  · obtain ⟨w,r,h,ir⟩ : ∃ w r, R w r ∧ i ≠ r := by
      by_cases ip : i = p
      · exact ⟨v,q,d,fun iq => pq (ip.symm.trans iq)⟩
      exact ⟨u,p,c,ip⟩
    by_cases xw : x = w
    · exact ⟨y,j,w,r,b,h,fun yw => xy (xw.trans yw.symm),fun jr => ir (same.trans jr)⟩
    exact ⟨x,i,w,r,a,h,xw,ir⟩
  exact ⟨x,i,y,j,a,b,xy,same⟩

theorem twoCells322 {α β : Type} [DecidableEq α] [DecidableEq β] (L : Finset (α × β))
    (lx : 2 ≤ (L.image Prod.fst).card) (li : 2 ≤ (L.image Prod.snd).card) :
    ∃ a ∈ L, ∃ b ∈ L, a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  obtain ⟨_,u,_,v,uv⟩ := one_lt_card.mp lx
  obtain ⟨a,ma,rfl⟩ := mem_image.mp u
  obtain ⟨b,mb,rfl⟩ := mem_image.mp v
  obtain ⟨_,i,_,j,ij⟩ := one_lt_card.mp li
  obtain ⟨c,mc,rfl⟩ := mem_image.mp i
  obtain ⟨d,md,rfl⟩ := mem_image.mp j
  obtain ⟨x,p,y,q,m,n,h,k⟩ := twoRel322 (fun x i => (x,i) ∈ L)
    ⟨a.1,a.2,b.1,b.2,ma,mb,uv⟩ ⟨c.1,c.2,d.1,d.2,mc,md,ij⟩
  exact ⟨(x,p),m,(y,q),n,h,k⟩

theorem Ready322.ofSplit {Y : Line} {D A B C : Family}
    (g : Line → Shade) (good : Works Y D g)
    (ra : Rain60 g A) (rb : Rain60 g B) (rc : Rain60 g C)
    (k : Shade) (ka : k ∉ A.image g) (kb : k ∉ B.image g) (kc : k ∉ C.image g)
    (L R : Finset (Fin 13 × Shade)) (sep : Disjoint L R)
    (lb : ∀ t ∈ L, SlimAt Y D B g k t.1 t.2)
    (rcell : ∀ t ∈ R, SlimAt Y D C g k t.1 t.2)
    (lx : 2 ≤ (L.image Prod.fst).card) (li : 2 ≤ (L.image Prod.snd).card)
    (rx : 2 ≤ (R.image Prod.fst).card) (ri : 2 ≤ (R.image Prod.snd).card) :
    Ready322 Y D A B C := by
  obtain ⟨u,mu,v,mv,uv,rs⟩ := twoCells322 L lx li
  obtain ⟨x,mx,y,my,xy,ij⟩ := twoCells322 R rx ri
  refine ⟨g,good,ra,rb,rc,k,ka,kb,kc,x.1,y.1,x.2,y.2,u.1,v.1,u.2,v.2,xy,ij,
    rcell _ mx,rcell _ my,uv,rs,lb _ mu,lb _ mv,?_,?_,?_,?_⟩
  · exact fun h : x = u => disjoint_left.mp sep mu (h ▸ mx)
  · exact fun h : y = u => disjoint_left.mp sep mu (h ▸ my)
  · exact fun h : x = v => disjoint_left.mp sep mv (h ▸ mx)
  exact fun h : y = v => disjoint_left.mp sep mv (h ▸ my)

theorem Ready322.ofSplitShades {Y : Line} {D A B C : Family}
    (g : Line → Shade) (good : Works Y D g)
    (ra : Rain60 g A) (rb : Rain60 g B) (rc : Rain60 g C)
    (k : Shade) (ka : k ∉ A.image g) (kb : k ∉ B.image g) (kc : k ∉ C.image g)
    (L R : Finset (Fin 13 × Shade)) (sep : Disjoint (L.image Prod.snd) (R.image Prod.snd))
    (lb : ∀ t ∈ L, SlimAt Y D B g k t.1 t.2)
    (rcell : ∀ t ∈ R, SlimAt Y D C g k t.1 t.2)
    (lx : 2 ≤ (L.image Prod.fst).card) (li : 2 ≤ (L.image Prod.snd).card)
    (rx : 2 ≤ (R.image Prod.fst).card) (ri : 2 ≤ (R.image Prod.snd).card) :
    Ready322 Y D A B C := by
  apply Ready322.ofSplit g good ra rb rc k ka kb kc L R _ lb rcell lx li rx ri
  exact disjoint_left.mpr fun _ l r => disjoint_left.mp sep (mem_image_of_mem Prod.snd l)
    (mem_image_of_mem Prod.snd r)

end EFL13M33Three.QuadNine.Walk10
