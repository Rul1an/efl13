module
public import EFL13.M33Three.QuadNineMarkBank
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort.Mark
open Finset LL EFL13Completion Stripe3
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Y : Line} {A : Family} {x y : Point}

theorem labelSet (v : Fin 9 → Point) (size : Y.card = 9)
    (sub : Y ⊆ univ.image v) :
    ∃ σ : Point ↪ Point, Y.map σ = firstNine ∧ ∀ i, σ (v i) = nineEmb i := by
  have eq := eq_of_subset_of_card_le sub (by
    apply card_image_le.trans
    rw [size,card_univ,Fintype.card_fin])
  have inj : Function.Injective v := by
    have same : (univ.image v).card = (univ : Finset (Fin 9)).card := by
      rw [← eq,size,card_univ,Fintype.card_fin]
    exact Set.injOn_univ.mp (by simpa using card_image_iff.mp same)
  let f : Fin 9 ↪ Point := ⟨v,inj⟩
  let rel := f.toEquivRange.symm.trans nineEmb.toEquivRange
  let σ : Point ↪ Point := rel.extendSubtype.toEmbedding
  have lab (i : Fin 9) : σ (v i) = nineEmb i := by
    change rel.extendSubtype (f i) = nineEmb i
    rw [Equiv.extendSubtype_apply_of_mem rel (f i) ⟨i,rfl⟩]
    change nineEmb (f.toEquivRange.symm (f.toEquivRange i)) = _
    rw [Equiv.symm_apply_apply]
  have s : firstNine ⊆ Y.map σ := by
    intro w h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    rw [eq]
    exact mem_map.mpr ⟨v i,mem_image_of_mem v (mem_univ i),lab i⟩
  exact ⟨σ,(eq_of_subset_of_card_le s (by
    rw [firstNine,card_map,card_map,size,card_univ,Fintype.card_fin])).symm,lab⟩

theorem labelFour (size : Y.card = 9) (x y b r d e f g h : Point)
    (all : Y = insert x (support A))
    (shape : A = {{y,b},{r,d},{e,f},{g,h}}) :
    ∃ σ : Point ↪ Point, Y.map σ = firstNine ∧ σ x = 0 ∧ σ y = 1 ∧ σ r = 3 ∧
      send σ A = fullRow := by
  let v : Fin 9 → Point := ![x,y,b,r,d,e,f,g,h]
  have sub : Y ⊆ univ.image v := by
    intro z m
    rw [all,shape] at m
    simp only [support,biUnion_insert,singleton_biUnion,id_eq,mem_insert,mem_union,mem_singleton] at m
    rcases m with rfl|(rfl|rfl)|(rfl|rfl)|(rfl|rfl)|(rfl|rfl)
    all_goals first
      | exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨3,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨4,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨5,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨6,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨7,mem_univ _,rfl⟩
      | exact mem_image.mpr ⟨8,mem_univ _,rfl⟩
  obtain ⟨σ,w,p⟩ := labelSet v size sub
  refine ⟨σ,w,p 0,p 1,p 3,?_⟩
  have p1 : σ y = 1 := p 1
  have p2 : σ b = 2 := p 2
  have p3 : σ r = 3 := p 3
  have p4 : σ d = 4 := p 4
  have p5 : σ e = 5 := p 5
  have p6 : σ f = 6 := p 6
  have p7 : σ g = 7 := p 7
  have p8 : σ h = 8 := p 8
  simp only [shape,send,image_insert,image_singleton,map_insert,map_singleton,
    p1,p2,p3,p4,p5,p6,p7,p8,fullRow]

theorem normalize (h : Row Y A) (four : A.card = 4) (size : Y.card = 9)
    (xm : x ∈ Y \ support A) (ym : y ∈ Y) (ne : x ≠ y)
    (U : Line) (few : U.card ≤ 4) :
    ∃ r ∈ Y, r ≠ x ∧ r ∉ U ∧ ∃ σ : Point ↪ Point, Y.map σ = firstNine ∧
      σ x = 0 ∧ σ y = 1 ∧ σ r = 3 ∧ send σ A = fullRow := by
  obtain ⟨xY,off⟩ := mem_sdiff.mp xm
  have all : Y = insert x (support A) := (eq_of_subset_of_card_le
    (insert_subset xY h.subset) (by rw [size,card_insert_of_notMem off,h.card,four])).symm
  obtain ⟨e,m,i⟩ := mem_biUnion.mp ((mem_insert.mp (all ▸ ym)).resolve_left ne.symm :
      y ∈ support A)
  obtain ⟨b,_,_,eb⟩ := edge_at (h.size e m) i
  have six : (support (A.erase e)).card = 6 := by
    rw [(h.erase e).card,card_erase_of_mem m,four]
  obtain ⟨r,k,free⟩ : ∃ r ∈ support (A.erase e), r ∉ U := by
    by_contra! no
    have t := card_le_card (show support (A.erase e) ⊆ U from fun _ j => no _ j)
    omega
  obtain ⟨t,n,j⟩ := mem_biUnion.mp k
  have nx : r ≠ x := fun u => off (u ▸ mem_biUnion.mpr ⟨t,mem_of_mem_erase n,j⟩)
  obtain ⟨d,_,_,td⟩ := edge_at (h.size t (mem_of_mem_erase n)) j
  have two : ((A.erase e).erase t).card = 2 := by rw [card_erase_of_mem n,card_erase_of_mem m,four]
  obtain ⟨v,w,_,vw⟩ := card_eq_two.mp two
  obtain ⟨a,c,_,ac⟩ := card_eq_two.mp (h.size v (mem_of_mem_erase (mem_of_mem_erase
    (show v ∈ (A.erase e).erase t by rw [vw];simp))))
  obtain ⟨g,l,_,gl⟩ := card_eq_two.mp (h.size w (mem_of_mem_erase (mem_of_mem_erase
    (show w ∈ (A.erase e).erase t by rw [vw];simp))))
  have shape : A = {{y,b},{r,d},{a,c},{g,l}} := by
    rw [← ac,← gl,← eb,← td,← vw,insert_erase n,insert_erase m]
  exact ⟨r,(h.erase e).subset k,nx,free,labelFour size x y b r d a c g l all shape⟩
end EFL13M33Three.QuadNine.ThreeShort.Mark
