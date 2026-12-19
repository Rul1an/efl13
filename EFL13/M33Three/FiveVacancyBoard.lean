module
public import EFL13.M33Three.FiveVacancyPatch
public import EFL13.M33Three.FiveVacancyCounts

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL
variable {F : Finset Line} {L U : Line} {C : Line → Fin 13} {G : Board}

structure Seven (F : Finset Line) (L U : Line) (C : Line → Fin 13) : Prop where
  paint : Paint F L C
  triple : U ∈ outer F L
  base : C L = 7
  reserve : C U = 7
  middle : ∀ M ∈ Anc F L, ∃ b, C M = low b
  hit : ∀ b, ∃ x ∈ U, low b ∈ cols F L C x

structure Trim (F : Finset Line) (L U : Line) (C : Line → Fin 13) (G : Board) : Prop where
  safe : ∀ z ∈ G, z.1 ∉ L ∧ low z.2 ∉ cols F L C z.1
  size : ∀ x ∈ ext L, (fibre G x).card = deg (outer F L) x + if x ∈ U then 1 else 0

theorem Seven.out (P : Seven F L U C) : U ⊆ ext L :=
  fun _ h => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (mem_filter.mp
    (mem_filter.mp P.triple).1).2 h⟩

theorem Seven.available (P : Seven F L U C) (S : Scene F L) (x : Point) (hx : x ∈ ext L) :
    deg (outer F L) x + (if x ∈ U then 1 else 0) ≤
      (univ.filter fun b => low b ∉ cols F L C x).card := by
  let T := thru (core F L) x
  let D := (univ : Finset Shade).filter fun b => low b ∈ cols F L C x
  have le : D.card ≤ (T.erase U).card := by
    refine countVia D (T.erase U) (fun b M => C M = low b) ?_ ?_
    · intro b h
      obtain ⟨M,hm,eq⟩ := mem_image.mp (mem_filter.mp h).2
      obtain ⟨hp,xm⟩ := mem_thru.mp hm
      have ne : M ≠ U := by
        intro e
        rw [e,P.reserve] at eq
        exact (by decide +kernel : ∀ b, (7 : Fin 13) ≠ low b) b eq
      have ml : M ≠ L := fun e => (mem_sdiff.mp hx).2 (e ▸ xm)
      exact ⟨M,mem_erase.mpr ⟨ne,mem_thru.mpr
        ⟨mem_union.mpr ((hp_cases hp).resolve_left ml),xm⟩⟩,eq⟩
    · intro a _ b _ M _ h k
      exact Fin.ext (congrArg (fun z : Fin 13 => z.val) (h.symm.trans k))
  have card : D.card + (univ.filter fun b => low b ∉ cols F L C x).card = 7 := by
    unfold D
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have bound : T.card + deg (outer F L) x ≤ 7 := S.degree x hx
  split
  · next h =>
      have u : U ∈ T := mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp P.triple).1,h⟩
      have := card_erase_add_one u
      omega
  · have := card_erase_le (a := U) (s := T)
    omega

/-- Only the guaranteed number of cells per point is needed. This avoids
an equality proof for the point budget and the occupied colours. -/
theorem Seven.trim (P : Seven F L U C) (S : Scene F L) : ∃ G, Trim F L U C G := by
  classical
  choose! A sub size using fun x hx => exists_subset_card_eq (P.available S x hx)
  let G : Board := univ.filter fun z => z.1 ∈ ext L ∧ z.2 ∈ A z.1
  refine ⟨G,?_,?_⟩
  · intro z hz
    obtain ⟨hx,ha⟩ := (mem_filter.mp hz).2
    exact ⟨(mem_sdiff.mp hx).2,(mem_filter.mp (sub z.1 hx ha)).2⟩
  · intro x hx
    have eq : fibre G x = A x := by ext b; simp [fibre,G,(mem_sdiff.mp hx).2]
    rw [eq,size x hx]

theorem Trim.sum (D : Trim F L U C G) (A : Line) :
    (G.filter (fun z => z.1 ∈ A)).card =
    (∑ x ∈ A ∩ ext L, deg (outer F L) x) + (A ∩ (ext L ∩ U)).card := by
  classical
  let V := A ∩ ext L
  let H (x : Point) := (fibre G x).image (Prod.mk x)
  have eq : G.filter (fun z => z.1 ∈ A) = V.biUnion H := by
    ext ⟨x,b⟩
    constructor
    · intro h
      obtain ⟨m,n⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨n,mem_sdiff.mpr ⟨mem_univ _,(D.safe _ m).1⟩⟩,
        mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩⟩
    · intro h
      obtain ⟨y,hy,z⟩ := mem_biUnion.mp h
      obtain ⟨d,hz,r⟩ := mem_image.mp z
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
      exact mem_filter.mpr ⟨(mem_filter.mp hz).2,(mem_inter.mp hy).1⟩
  have dis : (↑V : Set Point).PairwiseDisjoint H := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z zx zy
    obtain ⟨_,_,a⟩ := mem_image.mp zx
    obtain ⟨_,_,b⟩ := mem_image.mp zy
    exact ne (Prod.mk.inj (a.trans b.symm)).1
  have count (x) (hx : x ∈ V) :
      (H x).card = deg (outer F L) x + if x ∈ U then 1 else 0 := by
    unfold H
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),D.size x (mem_inter.mp hx).2]
  rw [eq,card_biUnion dis,sum_congr rfl count,sum_add_distrib]
  simp [V,inter_assoc]

theorem Trim.total (D : Trim F L U C G) (P : Seven F L U C) (S : Scene F L) :
    G.card = 3*(outer F L).card+3 := by
  have eq := D.sum univ
  simpa [inter_eq_right.mpr P.out,S.dsum.2.1,(mem_filter.mp P.triple).2] using eq

end EFL13M33Three.Vacancy
