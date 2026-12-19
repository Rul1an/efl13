module
public import EFL13.Geometry
public import EFL13.Critical
public import EFL13.PairCompletion
@[expose] public section

namespace EFL13Geometry
open Finset

private theorem eq_of_two {Q : Family} (lin : Linear Q) {L M : Line}
    (hl : L ∈ Q) (hm : M ∈ Q) {x z : Fin 13} (ne : x ≠ z)
    (hx : x ∈ L) (hz : z ∈ L) (hy : x ∈ M) (hw : z ∈ M) : L = M := by
  by_contra hn
  have b := lin L hl M hm hn
  have s : ({x,z} : Line) ⊆ L ∩ M := insert_subset (mem_inter.mpr ⟨hx,hy⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz,hw⟩))
  have := card_le_card s
  rw [card_pair ne] at this
  omega

private def anchoredAt (Q : Family) (F : Line) : Family :=
  (Q.erase F).filter (fun L => ¬ Disjoint L F)

private theorem few_pair_neighbors {Q H : Family} {F : Line} (hf : F ∈ Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (sub : H ⊆ anchoredAt Q F)
    {x y : Fin 13} (hx : x ∈ F) (hy : y ∉ F) (pair : ({x,y} : Line) ∈ H) :
    (EFLCritical.neighbors H {x,y}).card ≤ 11 := by
  classical
  let S := EFLCritical.neighbors H {x,y}
  have xy : x ≠ y := fun e => hy (e ▸ hx)
  have details {L : Line} (hl : L ∈ S) :
      L ∈ Q ∧ L ≠ F ∧ L ≠ {x,y} ∧ (x ∈ L ∨ y ∈ L) ∧ ¬ Disjoint L F := by
    obtain ⟨h, p, hp⟩ := mem_filter.mp hl
    obtain ⟨hn, hm⟩ := mem_erase.mp h
    obtain ⟨inter, pl⟩ := mem_inter.mp hp
    obtain ⟨ha, hit⟩ := mem_filter.mp (sub hm)
    obtain ⟨nf, hq⟩ := mem_erase.mp ha
    simp only [mem_insert,mem_singleton] at inter
    refine ⟨hq,nf,hn,?_,hit⟩
    rcases inter with rfl | rfl <;> simp [pl]
  have witness : ∀ L ∈ S, ∃ z : Fin 13, z ∈ L ∧ z ≠ x ∧ z ≠ y ∧
      (if z ∈ F then y ∈ L else x ∈ L) := by
    intro L hl
    obtain ⟨hq,nf,np,hit,ha⟩ := details hl
    by_cases xl : x ∈ L
    · have hmany := size L hq
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (L.erase x).card by rw [card_erase_of_mem xl]; omega)
      obtain ⟨zx,zl⟩ := mem_erase.mp hz
      have zF : z ∉ F := fun bad => nf (eq_of_two lin hq hf zx zl xl bad hx)
      have zy : z ≠ y := by
        intro e
        have hp := mem_of_mem_erase (mem_filter.mp (sub pair)).1
        exact np (eq_of_two lin hq hp xy xl (e ▸ zl) (by simp) (by simp))
      exact ⟨z,zl,zx,zy,by simp [zF,xl]⟩
    · obtain ⟨z,zl,zF⟩ := not_disjoint_iff.mp ha
      exact ⟨z,zl,fun e => xl (e ▸ zl),fun e => hy (e ▸ zF),by simp [zF,hit.resolve_left xl]⟩
  choose! w hw using witness
  have b : S.card ≤ ((univ : Line) \ {x,y}).card := by
    apply card_le_card_of_injOn w
    · intro L hl
      obtain ⟨_,nx,ny,_⟩ := hw L hl
      simp [nx,ny]
    · intro L hl M hm same
      obtain ⟨zl,zx,zy,hs⟩ := hw L hl
      obtain ⟨zm,_,_,ht⟩ := hw M hm
      rw [← same] at zm ht
      by_cases inside : w L ∈ F
      · simp only [inside,ite_true] at hs ht
        exact eq_of_two lin (details hl).1 (details hm).1 zy zl hs zm ht
      · simp only [inside,ite_false] at hs ht
        exact eq_of_two lin (details hl).1 (details hm).1 zx zl hs zm ht
  simpa [card_sdiff_of_subset (subset_univ _),card_pair xy] using b

/-- Give the anchor and all exterior lines a common colour. The other
non-pair lines may be precoloured with twelve distinct colours. -/
theorem colour_of_exterior_matching {Q : Family} {F : Line} (hf : F ∈ Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (ext : ∀ L ∈ Q, ∀ M ∈ Q, Disjoint L F → Disjoint M F → L ≠ M → Disjoint L M)
    (long : ((Q.erase F).filter fun L => 3 ≤ L.card ∧ ¬ Disjoint L F).card ≤ 12) :
    EFL13Completion.Colorable Q := by
  classical
  let A := anchoredAt Q F
  have colours : EFLCritical.Colorable A 12 := by
    by_contra bad
    obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core A bad
    have cardH := EFLCritical.lt_card_of_bad H badH
    have allbig : H ⊆ (Q.erase F).filter (fun L => 3 ≤ L.card ∧ ¬ Disjoint L F) := by
      intro L hl
      obtain ⟨hq,hit⟩ := mem_filter.mp (sub hl)
      obtain ⟨nf, inQ⟩ := mem_erase.mp hq
      refine mem_filter.mpr ⟨hq, ?_,hit⟩
      by_contra small
      have c2 : L.card = 2 := by have := size L inQ; omega
      obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp c2
      have one := lin _ inQ F hf nf
      obtain ⟨z,mem,zF⟩ := not_disjoint_iff.mp hit
      simp only [mem_insert,mem_singleton] at mem
      have both : ¬ (x ∈ F ∧ y ∈ F) := by
        rintro ⟨hx,hy⟩
        have : ({x,y} : Line) ⊆ F := insert_subset hx (singleton_subset_iff.mpr hy)
        rw [inter_eq_left.mpr this,card_pair xy] at one
        omega
      have deg := critical _ hl
      rcases mem with rfl | rfl
      · have := few_pair_neighbors hf size lin sub zF (fun h => both ⟨zF,h⟩) hl
        omega
      · rw [Finset.pair_comm] at hl deg
        have := few_pair_neighbors hf size lin sub zF (fun h => both ⟨h,zF⟩) hl
        omega
    exact (Nat.not_lt_of_ge ((card_le_card allbig).trans long)) cardH
  obtain ⟨c,bound,proper⟩ := colours
  let f (L : ↥Q) : Fin 13 := if h : L.val ∈ A then ⟨c L.val, by have := bound L.val h; omega⟩ else 12
  refine ⟨f, ?_⟩
  intro L M ne meet
  obtain ⟨x,xl,xm⟩ := meet
  have different : L.val ≠ M.val := fun e => ne (Subtype.ext e)
  by_cases a : L.val ∈ A <;> by_cases b : M.val ∈ A
  · intro eq
    exact proper _ a _ b different ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩ (by simpa [f,a,b] using congrArg Fin.val eq)
  · intro eq
    have := bound _ a
    have e := congrArg Fin.val eq
    simp [f,a,b] at e
    omega
  · intro eq
    have := bound _ b
    have e := congrArg Fin.val eq
    simp [f,a,b] at e
    omega
  · have casesF (N : ↥Q) (hn : N.val ∉ A) : N.val = F ∨ Disjoint N.val F := by
      by_cases e : N.val = F
      · exact Or.inl e
      · exact Or.inr (by by_contra d; exact hn (mem_filter.mpr ⟨mem_erase.mpr ⟨e,N.property⟩,d⟩))
    obtain l | l := casesF L a <;> obtain m | m := casesF M b
    · exact (different (l.trans m.symm)).elim
    · exact (disjoint_left.mp m xm (l ▸ xl)).elim
    · exact (disjoint_left.mp l xl (m ▸ xm)).elim
    · exact (disjoint_left.mp (ext _ L.property _ M.property l m different) xl xm).elim

end EFL13Geometry
