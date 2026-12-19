module
public import EFL13.M33Three.QuadNineMarkChoose
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort.Mark
open Finset LL EFL13Completion Stripe3
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open EFL13M33Three.Vacancy (outer deg)
variable {F : Family} {L : Line} {x y r : Point}

theorem pairAt (S : Quad F L) (P : Order4 F L)
    (hx : ∀ i, x ∈ outside L \ support (P.R i)) (hr : r ∈ outside L) (ne : r ≠ x)
    (free : r ∉ Setup.neighbours F L x) : ({x,r} : Line) ∈ Out F L := by
  obtain ⟨M,m,a,b⟩ := S.g.complete x r ne.symm
  have off : x ∉ L := (mem_sdiff.mp (mem_sdiff.mp (hx 0)).1).2
  have other : r ∉ L := (mem_sdiff.mp hr).2
  have nl : M ≠ L := fun e => off (e ▸ a)
  have both : ({x,r} : Line) ⊆ M \ L := by
    intro w h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_sdiff.mpr ⟨a,off⟩
    · exact mem_sdiff.mpr ⟨b,other⟩
  have hp : M ∈ Hp F L := mem_filter.mpr ⟨m,.inr
    (by simpa only [card_pair ne.symm] using card_le_card both)⟩
  have d : Disjoint M L := by
    by_contra v
    obtain ⟨u,i,j⟩ := not_disjoint_iff.mp v
    apply (mem_sdiff.mp (hx (P.index u))).2
    rw [Order4.R,P.back u j]
    exact mem_biUnion.mpr ⟨_,hitAnchor hp nl j i,mem_sdiff.mpr ⟨a,off⟩⟩
  have mo : M ∈ Out F L := mem_filter.mpr ⟨m,d⟩
  have size : M.card ≤ 2 := by
    by_contra! h
    have := S.cap M m nl
    have t : M ∈ outer F L := mem_filter.mpr ⟨mo,by omega⟩
    exact free (mem_biUnion.mpr ⟨M,mem_thru.mpr ⟨t,a⟩,mem_erase.mpr ⟨ne,b⟩⟩)
  have eq := eq_of_subset_of_card_le (both.trans sdiff_subset) (by rw [card_pair ne.symm];exact size)
  rw [eq]
  exact mo

theorem leafFree (B : Setup F L) (sp : Rainbow B.p (B.p x) (B.P.R 0)) (ne : B.u ≠ B.p x) :
    low (B.p x) ∉ cols F L B.base (B.anchor 0) := by
  intro hit
  obtain ⟨M,t,eq⟩ := mem_image.mp hit
  obtain ⟨hp,i⟩ := mem_thru.mp t
  unfold Setup.base combined at eq
  split at eq
  · exact (by decide +kernel : ∀ a b, high a ≠ low b) _ _ eq
  have same := low_inj eq
  by_cases q : M = L
  · simp only [q,↓reduceIte] at same
    exact ne same
  simp only [q,↓reduceIte] at same
  exact sp.spare _ (hitAnchor hp q (B.P.anchor 0).property i) same

theorem share (B : Setup F L) (pair : ({x,r} : Line) ∈ Out F L)
    (ne : r ≠ x) (lab : B.u = middle B.p {x,r}) (i : Fin 4) :
    (cols F L B.base (B.anchor i) ∩ cols F L B.base x).Nonempty := by
  have hp : L ∈ Hp F L := mem_filter.mpr ⟨B.S.hl,Or.inl rfl⟩
  have outL : L ∉ outer F L := by
    intro h
    have := (mem_filter.mp h).2
    have := B.S.four
    omega
  have nl : ({x,r} : Line) ≠ L := by
    intro eq
    have s := B.S.four
    rw [← eq,card_pair ne.symm] at s
    contradiction
  have np : ({x,r} : Line) ∉ outer F L := by
    intro h
    have s := (mem_filter.mp h).2
    rw [card_pair ne.symm] at s
    contradiction
  refine ⟨low B.u,mem_inter.mpr ⟨?_,?_⟩⟩
  · refine mem_image.mpr ⟨L,mem_thru.mpr ⟨hp,(B.P.anchor i).property⟩,?_⟩
    simp only [Setup.base,combined,cyclic,outL,↓reduceIte]
  · refine mem_image.mpr ⟨{x,r},mem_thru.mpr ⟨out_subset_hp B.S.g pair,by simp⟩,?_⟩
    simp only [Setup.base,combined,cyclic,np,nl,↓reduceIte,out_sdiff pair,lab]

theorem threeShort (S : Quad F L) (P : Order4 F L) (l : Shape P)
    (H : Line → Fin 4) (good : OutsideProper F L H) : Colorable F := by
  by_cases double : Setup.Double P
  · obtain ⟨x,y,ne,hx,hy⟩ := double
    let U := if deg (outer F L) x = 2 then Setup.neighbours F L x else ∅
    have few : U.card ≤ 4 := by
      obtain ⟨A⟩ := Setup.make S P l H good
      unfold U
      split
      next h => rw [A.countNeighbours,h]
      simp
    obtain ⟨r,m,n,d,p,u,lab,t,q,sp,rain⟩ := chooseMark S P l hx hy ne U few
    let B : Setup F L := ⟨S,P,l,p,u,lab,rain,H,good⟩
    refine B.paint (hx 0) (leafFree B sp q) ?_
    intro two i _
    have free : r ∉ Setup.neighbours F L x := by simpa only [U,ite_eq_left two] using d
    exact share B (pairAt S P hx m n free) n t i
  exact color S P l H good double

theorem atFive (S : Quad F L) (P : Order4 F L) (l : Shape P)
    (n : (outer F L).card = 5) {M N : Line}
    (m : M ∈ outer F L) (h : N ∈ outer F L) (ne : M ≠ N) (d : Disjoint M N) :
    Colorable F := by
  obtain ⟨H,z⟩ := Duo.splitFive n m h ne d
  exact threeShort S P l H z.good

end EFL13M33Three.QuadNine.ThreeShort.Mark
