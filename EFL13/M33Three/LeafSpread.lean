module
public import EFL13.M33Three.FlatCutSpare
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem spread {X P U : Palette} (x1 : X.card ≤ 1) (p3 : P.card ≤ 3) (u3 : U.card ≤ 3)
    (small : ((X ∪ P)ᶜ ∪ (X ∪ U)ᶜ).card < 3) : P = U := by
  have eq : ((X ∪ P)ᶜ ∪ (X ∪ U)ᶜ) = (X ∪ (P ∩ U))ᶜ := by
    ext; simp only [mem_union,mem_inter,mem_compl]; tauto
  rw [eq,card_compl,Fintype.card_fin] at small
  have := card_union_le X (P ∩ U)
  have size : 3 ≤ (P ∩ U).card := by omega
  exact (eq_of_subset_of_card_le inter_subset_left (p3.trans size)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (u3.trans size))

theorem paint_star {c : Line → Fin 6} (ok : Paint S c)
    (dc : (atPt S x).card ≤ 1) (dp : (atPt S p).card ≤ 3)
    (dq : (atPt S q).card ≤ 3) (du : (atPt S u).card ≤ 3)
    (diff : (atPt S p).image c = (atPt S u).image c →
      (atPt S q).image c ≠ (atPt S u).image c) :
    Six (insert {x,u} (insert {x,q} (insert {x,p} S))) := by
  let F (i) := (atPt S i).image c
  let opt (i) := (F x ∪ F i)ᶜ
  have one : (F x).card ≤ 1 := card_image_le.trans dc
  have sz {i} (di : (atPt S i).card ≤ 3) : (F i).card ≤ 3 := card_image_le.trans di
  have rich {i} (di : (atPt S i).card ≤ 3) : 2 ≤ (opt i).card := by
    unfold opt
    rw [card_compl,Fintype.card_fin]
    have := sz di
    have := card_union_le (F x) (F i)
    omega
  have large : 3 ≤ (opt p ∪ opt q ∪ opt u).card := by
    by_contra! h
    apply diff (spread one (sz dp) (sz du) (lt_of_le_of_lt (card_le_card
      (union_subset (subset_union_left.trans subset_union_left) subset_union_right)) h))
    exact spread one (sz dq) (sz du) (lt_of_le_of_lt (card_le_card
      (union_subset (subset_union_right.trans subset_union_left) subset_union_right)) h)
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ :=
    TripleLow.distinct (rich dp) (rich dq) (rich du) large
  have free {i r} (m : i ∈ opt r) : Available S c {x,r} i :=
    free_pair (by rw [image_union]; exact mem_compl.mp m)
  exact Single.three ok (free hi) (free hj) (free hk) ij ik jk
end EFL13M33Three.Outside.Regular.Leaf
