module
public import EFL13.M33Three.FiveExtraPalette
public import EFL13.M33Three.FiveExtraReserve

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL EFL13Completion
variable {F : Finset Line} {L U : Line} {C : Line → Fin 13}

def Fits (s e u : ℕ) : Prop :=
  (e ≤ 2 ∧ 4*e+3*u ≤ 6+s) ∨
  ((2 < e → 3*e+8 ≤ 3*s+3) ∧ (u=0 ∨ u+3*e+4 ≤ 2*s)) ∨
  (u+9 ≤ 2*s ∧ (2 < e → 3*e+u+5 ≤ 3*s))

theorem Sparse.lift (S : Sparse F L) (P : Seven F L U C)
    (two : 2 ≤ (outer F L).card)
    (ok : Fits (outer F L).card (emptyA F L).card (singleA F L).card) : Colorable F := by
  obtain ⟨G,D⟩ := P.trimSparse S
  obtain ⟨N,c,A⟩ := P.singles
  have B := A.poolSparse D P S
  have inside (z) (hz : z ∈ G) : z.1 ∈ ext L := mem_sdiff.mpr ⟨mem_univ _,(D.safe z hz).1⟩
  have small (x) (hx : x ∈ ext L) : (fibre G x).card ≤ 4 := by
    rw [D.size x hx]
    have := S.localBound x hx
    split <;> omega
  have ez : ∀ a ∈ emptyA F L, ∀ z ∈ G, usable F L C a z := by
    intro a ha z hz
    obtain ⟨al,zero⟩ := mem_filter.mp ha
    apply D.canSparse P S a al z hz
    intro M h
    exact ((card_pos.mpr ⟨M,h⟩ : 0 < (thru (Anc F L) a).card).ne' zero).elim
  have sz : ∀ j : Single F L, ∀ z ∈ allowed G (N j) (c j), usable F L C j.val z := by
    intro j z hz
    obtain ⟨safe,notOn,notSame⟩ := mem_filter.mp hz
    apply D.canSparse P S j.val (mem_filter.mp j.property).1 z safe
    intro M h
    rw [A.row,mem_singleton] at h
    subst M
    refine ⟨notOn,fun eq => ?_⟩
    rw [A.colour] at eq
    exact notSame (Fin.ext (congrArg (fun t : Fin 13 => t.val) eq.symm))

  rcases ok with ⟨few,lim⟩|⟨many,room⟩|⟨room,many⟩
  · exact solve S.g S.hl S.five P.paint B two lim few ez sz
  · have R := packRows (emptyA F L) S.eight B.three inside small B.wide B.thin
      (by rw [B.total]; exact many)
    obtain ⟨_,patch⟩ := joinRows B R room ez sz
    exact patch.complete S.g S.hl S.five P.paint
  · obtain ⟨_,patch⟩ := staged B S.eight inside small room many ez sz
    exact patch.complete S.g S.hl S.five P.paint

theorem Sparse.rowCount (S : Sparse F L) :
    (emptyA F L).card+(singleA F L).card ≤ 5 := by
  have dis : Disjoint (emptyA F L) (singleA F L) := by
    apply disjoint_left.mpr
    intro x h k
    exact Nat.zero_ne_one ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  rw [← card_union_of_disjoint dis]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans S.five.le

theorem manyOutside (s e u : ℕ) (rows : e+u ≤ 5) (many : 6 ≤ s)
    (used : s=6 → e ≤ 4) : Fits s e u := by
  unfold Fits
  omega

end EFL13M33Three.Vacancy
