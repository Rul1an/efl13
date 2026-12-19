module
public import EFL13.M33Three.FiveVacancyRows
public import EFL13.M33Three.FiveVacancyLimits

@[expose] public section

namespace EFL13M33Three.Vacancy
open Finset LL EFL13Completion
variable {F : Finset Line} {L U : Line} {C : Line → Fin 13} {G : Board}

theorem Trim.can (D : Trim F L U C G) (P : Seven F L U C) (S : Scene F L)
    (a) (ha : a ∈ L) (z) (hz : z ∈ G)
    (off : ∀ M ∈ thru (Anc F L) a, z.1 ∉ M ∧ C M ≠ low z.2) :
    usable F L C a z := by
  obtain ⟨outside,free⟩ := D.safe z hz
  have ne : a ≠ z.1 := fun e => outside (e ▸ ha)
  have miss (M) (hp : M ∈ Hp F L) (ma : a ∈ M) (ml : M ≠ L) :
      z.1 ∉ M ∧ C M ≠ low z.2 := by
    rcases (hp_cases hp).resolve_left ml with anc|out
    · exact off M (mem_thru.mpr ⟨anc,ma⟩)
    exact (disjoint_left.mp (mem_filter.mp out).2 ma ha).elim
  constructor
  · obtain ⟨M,hm,ma,mx⟩ := S.g.complete a z.1 ne
    have nl : M ≠ L := fun e => outside (e ▸ mx)
    have small : (M \ L).card < 2 := by
      by_contra! h
      exact (miss M (mem_filter.mpr ⟨hm,.inr h⟩) ma nl).1 mx
    have one := meet_le S.g S.hl hm nl
    have two := card_sdiff_add_card_inter M L
    have eq : ({a,z.1} : Line) = M := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ma,singleton_subset_iff.mpr mx⟩) (by rw [card_pair ne];omega)
    exact mem_E.mpr ⟨ha,outside,eq.symm ▸ hm⟩
  · intro h
    rcases mem_union.mp h with l|r
    · obtain ⟨M,hm,e⟩ := mem_image.mp l
      obtain ⟨hp,ma⟩ := mem_thru.mp hm
      by_cases eq : M = L
      · rw [eq,P.base] at e
        exact (by decide +kernel : ∀ t, (7 : Fin 13) ≠ low t) _ e
      exact (miss M hp ma eq).2 e
    exact free r

/-- The palette hypothesis refers only to the base and to the core.
The assignment and the colours on every crossing pair are derived. -/
theorem Seven.lift (P : Seven F L U C) (S : Scene F L)
    (two : 2 ≤ (outer F L).card) : Colorable F := by
  obtain ⟨G,D⟩ := P.trim S
  obtain ⟨N,c,A⟩ := P.singles
  obtain ⟨_,few,cap⟩ := S.limits
  apply solve S.g S.hl S.five P.paint (A.pool D P S) two cap few
  · intro a ha z hz
    obtain ⟨al,zero⟩ := mem_filter.mp ha
    apply D.can P S a al z hz
    intro M h
    exact ((card_pos.mpr ⟨M,h⟩ : 0 < (thru (Anc F L) a).card).ne' zero).elim
  · intro j z hz
    obtain ⟨safe,notOn,notSame⟩ := mem_filter.mp hz
    apply D.can P S j.val (mem_filter.mp j.property).1 z safe
    intro M h
    rw [A.row,mem_singleton] at h
    subst M
    refine ⟨notOn,fun eq => ?_⟩
    rw [A.colour] at eq
    exact notSame (Fin.ext (congrArg (fun t : Fin 13 => t.val) eq.symm))

theorem fromPalette (S : Scene F L) (two : 2 ≤ (outer F L).card)
    (palette : ∃ U C, Seven F L U C) : Colorable F := by
  obtain ⟨_,_,p⟩ := palette
  exact p.lift S two

end EFL13M33Three.Vacancy
