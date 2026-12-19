module
public import EFL13.M33Three.Tri345Pairs
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside
variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem sparse4 (lin : Linear Q) (eq4 : (away Q T).card = 4)
    {U D : Line} (six : U.card = 6) (four : D.card ≤ 4) :
    ∃ z ∈ U, z ∉ D ∧ (through (away Q T) z).card ≤ 2 := by
  have b : U.card ≤ (U \ D).card + D.card := card_le_card_sdiff_add_card
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (U \ D).card by omega)
  by_contra! h
  let X := through (away Q T) x
  let Y := through (away Q T) y
  have x3 : 2 < X.card := h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have y3 : 2 < Y.card := h y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
  have le : (X ∪ Y).card ≤ (away Q T).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have := card_union_add_card_inter X Y
  obtain ⟨L,l,M,m,d⟩ := one_lt_card.mp (show 1 < (X ∩ Y).card by omega)
  have both (K) (k : K ∈ X ∩ Y) : K ∈ Q ∧ ({x,y} : Line) ⊆ K := by
    obtain ⟨p,q⟩ := mem_inter.mp k
    exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp p).1).1).1,
      insert_subset (mem_filter.mp p).2 (singleton_subset_iff.mpr (mem_filter.mp q).2)⟩
  have low := (card_le_card (subset_inter (both L l).2 (both M m).2)).trans
    (lin _ (both L l).1 _ (both M m).1 d)
  rw [card_pair ne] at low
  omega

theorem two_repairs (U : Line) (A : Fin 13 → Line) (mate : Fin 13 → Fin 13 → Fin 13)
    (many : ∀ D : Line, D.card ≤ 4 → ∃ z ∈ U, z ∉ D ∧ 1 < (A z).card)
    (g : Line → Fin 13) (spec : ∀ x i, mate x i ≠ x → g {x,mate x i} = i) :
    ∃ x ∈ U, ∃ z ∈ U, ∃ i ∈ A x, ∃ j ∈ A z,
      i ≠ j ∧ Disjoint ({x,mate x i} : Line) ({z,mate z j} : Line) := by
  let P (x i) : Line := {x,mate x i}
  have small (x i) : (P x i).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have skip (z : Fin 13) (n : 1 < (A z).card) (x : Fin 13) (ne : z ≠ x) :
      ∃ j ∈ A z, x ∉ P z j := by
    obtain ⟨j,hj,bad⟩ := Tri345.fresh (A := A z) (D := {g {z,x}}) (by rwa [card_singleton])
    refine ⟨j,hj,?_⟩
    intro hit
    have e := mem_singleton.mp ((mem_insert.mp hit).resolve_left ne.symm)
    have val := spec z j (by rw [← e];exact ne.symm)
    rw [← e] at val
    exact bad (mem_singleton.mpr val.symm)
  obtain ⟨x,hx,_,n⟩ := many ∅ (by simp)
  obtain ⟨r,hr,t,ht,rt⟩ := one_lt_card.mp n
  obtain ⟨z,hz,nz,nz2⟩ := many (P x r ∪ P x t)
    ((card_union_le _ _).trans (Nat.add_le_add (small x r) (small x t)))
  have zx : z ≠ x := fun e => nz (mem_union_left _ (mem_insert.mpr (.inl e)))
  obtain ⟨j,hj,nx⟩ := skip z nz2 x zx
  obtain ⟨i,hi,dis⟩ : ∃ i ∈ A x, Disjoint (P x i) (P z j) := by
    by_cases h : Disjoint (P x r) (P z j)
    · exact ⟨r,hr,h⟩
    refine ⟨t,ht,?_⟩
    by_contra h2
    obtain ⟨u,ux,uz⟩ := not_disjoint_iff.mp h
    obtain ⟨v,vx,vz⟩ := not_disjoint_iff.mp h2
    simp only [P,mem_insert,mem_singleton,mem_union] at ux uz vx vz nx nz
    have rr := spec x r (by grind)
    have tt := spec x t (by grind)
    grind
  by_cases ij : i ≠ j
  · exact ⟨x,hx,z,hz,i,hi,j,hj,ij,dis⟩
  obtain ⟨w,hw,nw,nw2⟩ := many (P x i ∪ P z j)
    ((card_union_le _ _).trans (Nat.add_le_add (small x i) (small z j)))
  obtain ⟨k,hk,out⟩ := Tri345.fresh (A := A w) (D := {i}) (by rwa [card_singleton])
  have ik : i ≠ k := fun e => out (mem_singleton.mpr e.symm)
  by_cases d : Disjoint (P x i) (P w k)
  · exact ⟨x,hx,w,hw,i,hi,k,hk,ik,d⟩
  refine ⟨z,hz,w,hw,j,hj,k,hk,by grind,?_⟩
  obtain ⟨v,vx,vw⟩ := not_disjoint_iff.mp d
  have vn : v ≠ w := fun e => nw (mem_union_left _ (e ▸ vx))
  have ve := mem_singleton.mp ((mem_insert.mp vw).resolve_left vn)
  rw [disjoint_left]
  intro y yz yw
  rcases mem_insert.mp yw with e|e
  · exact nw (mem_union_right _ (e ▸ yz))
  have yv := (mem_singleton.mp e).trans ve.symm
  exact disjoint_left.mp dis vx (yv ▸ yz)
end EFL13M33Three.Tri344
