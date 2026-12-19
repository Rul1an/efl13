module
public import EFL13.CyclicStep
@[expose] public section

namespace SixCyclic
open Finset Six

private theorem terminal_step {X : Line} {F Z H : Fam} {v : P} (geom : Geometry X F)
    (degree : ∀ x ∈ X, (star (ordinary X F \ Z) x).card = if x = v then 2 else 1)
    (sub : H ⊆ F \ Z) (non : H.Nonempty)
    (noCross : ∀ L ∈ H, L ∉ crossPairs X F) :
    ∃ L ∈ H, (neighbours H L).card ≤ 11 := by
  have subF : H ⊆ F := sub.trans sdiff_subset
  have only (L) (hL : L ∈ H) : L ∈ ordinary X H ∨ L ∈ triples X F := by
    by_cases ordinaryL : L ⊆ X
    · exact Or.inl (mem_filter.mpr ⟨hL,ordinaryL⟩)
    · have h : L ∈ anchored X F := mem_filter.mpr ⟨subF hL,ordinaryL⟩
      rw [← anchored_cases geom] at h
      exact Or.inr ((mem_union.mp h).resolve_left (noCross L hL))
  have triSub : anchored X H ⊆ triples X F := by
    intro L h
    rcases only L (mem_filter.mp h).1 with ord | tri
    · exact ((mem_filter.mp h).2 (mem_filter.mp ord).2).elim
    · exact tri
  have lowOrd (x) (hx : x ∈ X) : (star (ordinary X H) x).card ≤ 2 := by
    have incl : ordinary X H ⊆ ordinary X F \ Z := by
      have h := filter_subset_filter (fun L => L ⊆ X) sub
      rw [← SixCaps.ordinary_sdiff]
      exact h
    have le := card_le_card (star_mono incl x)
    have cap := degree x hx
    by_cases h : x = v
    · rw [ite_eq_left h] at cap
      omega
    · rw [ite_eq_right h] at cap
      omega
  by_cases hasOrd : (ordinary X H).Nonempty
  · obtain ⟨L,hL⟩ := hasOrd
    obtain ⟨hl,exterior⟩ := mem_filter.mp hL
    have size : L.card = 2 := geom.ordinary_pairs L (mem_filter.mpr ⟨subF hl,exterior⟩)
    have low (x) (hx : x ∈ L) : (star H x).card - 1 ≤ 5 := by
      have xX := exterior hx
      have ord := lowOrd x xX
      have ts := card_le_card (star_mono triSub x)
      have cap := triple_degree geom xX
      have split := star_split X H x
      omega
    have bound : ∑ x ∈ L, ((star H x).card - 1) ≤ L.card * 5 := by
      simpa using sum_le_sum low
    refine ⟨L,hl,(neighbour_sum hl).trans (bound.trans ?_)⟩
    rw [size]
    decide
  · have allTri : H ⊆ triples X F := by
      intro L hL
      exact (only L hL).resolve_left (fun h => hasOrd ⟨L,h⟩)
    obtain ⟨L,hL⟩ := non
    have hTri := allTri hL
    have size : L.card = 3 := by
      have wb := (mem_filter.mp hTri).2
      have ab := anchored_one geom.good (mem_filter.mp hTri).1
      have sum := card_sdiff_add_card_inter L X
      unfold width at wb
      omega
    have low (x) (_ : x ∈ L) : (star H x).card - 1 ≤ 3 := by
      have le := card_le_card (star_mono allTri x)
      by_cases hx : x ∈ X
      · have d := triple_degree geom hx
        omega
      · have d := row_triples_bound geom hx
        omega
    have bound : ∑ x ∈ L, ((star H x).card - 1) ≤ L.card * 3 := by
      simpa using sum_le_sum low
    refine ⟨L,hL,(neighbour_sum hL).trans (bound.trans ?_)⟩
    rw [size]
    decide

/-- All restrictions have a peeling step. If they contain cross pairs, restore
the ordinary and triple core for the count, then restrict the safe step back. -/
theorem step {X : Line} {F Z H : Fam} {v : P} (geom : Geometry X F) (vX : v ∈ X)
    (zsub : Z ⊆ ordinary X F)
    (degree : ∀ x ∈ X, (star (ordinary X F \ Z) x).card = if x = v then 2 else 1)
    (sub : H ⊆ F \ Z) (non : H.Nonempty) :
    ∃ L ∈ H, (neighbours H L).card ≤ 11 := by
  by_cases cross : ∃ L ∈ H, L ∈ crossPairs X F
  · let Q := H ∪ kept X F Z
    have coreSub : kept X F Z ⊆ F \ Z := by
      intro L h
      rcases mem_union.mp h with ordinaryL | tripleL
      · exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp ordinaryL).1).1,(mem_sdiff.mp ordinaryL).2⟩
      · have anch := (mem_filter.mp tripleL).1
        exact mem_sdiff.mpr ⟨(mem_filter.mp anch).1,
          fun hz => (mem_filter.mp anch).2 (mem_filter.mp (zsub hz)).2⟩
    have Qsub : Q ⊆ F \ Z := union_subset sub coreSub
    have Hsub : H ⊆ Q := subset_union_left
    have keepSub : kept X F Z ⊆ Q := subset_union_right
    obtain ⟨L,hL,hC⟩ := cross
    obtain ⟨M,hM,mCross,bound⟩ := cross_step geom vX degree Qsub keepSub ⟨L,Hsub hL,hC⟩
    have ph : M ∈ H := by
      rcases mem_union.mp hM with inH | inCore
      · exact inH
      rcases mem_union.mp inCore with inOrd | inTri
      · exact ((mem_filter.mp (mem_filter.mp mCross).1).2
          (mem_filter.mp (mem_sdiff.mp inOrd).1).2).elim
      · have a := (mem_filter.mp inTri).2
        have b := (mem_filter.mp mCross).2
        omega
    exact ⟨M,ph,(card_le_card (neighbours_mono Hsub M)).trans bound⟩
  · exact terminal_step geom degree sub non (fun L hL h => cross ⟨L,hL,h⟩)

/-- The standard greedy extension using a palette of twelve colours. -/
theorem color_of_steps (F : Fam)
    (step : ∀ H ⊆ F, H.Nonempty → ∃ L ∈ H, (neighbours H L).card ≤ 11) :
    ∃ c, Proper F c := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F smaller =>
    by_cases empty : F.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp empty]
      exact ⟨fun _ => 0,by simp [Proper]⟩
    obtain ⟨L,hl,small⟩ := step F (Subset.refl _) empty
    obtain ⟨c,hc⟩ := smaller _ (erase_ssubset hl) (fun H sub non => step H (sub.trans (erase_subset _ _)) non)
    have free : ∃ d : Fin 12, d ∉ (neighbours F L).image c := by
      by_contra! full
      have k := card_le_card (show univ ⊆ (neighbours F L).image c from fun i _ => full i)
      have t := card_image_le (f := c) (s := neighbours F L)
      rw [card_univ,Fintype.card_fin] at k
      omega
    obtain ⟨d,hd⟩ := free
    have apart (M : Line) (hm : M ∈ F) (ne : M ≠ L) (x : P) (xl : x ∈ L) (xm : x ∈ M) :
        c M ≠ d := by
      intro eq
      apply hd
      exact mem_image.mpr ⟨M,mem_biUnion.mpr ⟨x,xl,mem_erase.mpr
        ⟨ne,mem_filter.mpr ⟨hm,xm⟩⟩⟩,eq⟩
    refine ⟨fun M => if M = L then d else c M,?_⟩
    intro B hb C hC x xb xc eq
    by_cases u : B = L <;> by_cases v : C = L <;> simp only [u,v,ite_true,ite_false] at eq
    · exact u.trans v.symm
    · exact (apart C hC v x (u ▸ xb) xc eq.symm).elim
    · exact (apart B hb u x (v ▸ xc) xb eq).elim
    · exact hc _ (mem_erase.mpr ⟨u,hb⟩) _ (mem_erase.mpr ⟨v,hC⟩) _ xb xc eq

theorem color_tail {X : Line} {F Z : Fam} {v : P} (geom : Geometry X F) (vX : v ∈ X)
    (zsub : Z ⊆ ordinary X F)
    (degree : ∀ x ∈ X, (star (ordinary X F \ Z) x).card = if x = v then 2 else 1) :
    ∃ c, Proper (F \ Z) c :=
  color_of_steps _ (fun _ sub non => step geom vX zsub degree sub non)

end SixCyclic
