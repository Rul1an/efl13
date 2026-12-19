module
public import EFL13.M33Three.FanIndependent
public import EFL13.M33Three.AlmostColour
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q A S : Family} {x y : Fin 13}

def Six (A : Family) := ∃ c, Paint A c

theorem add_pair (ok : Six S) (small : (atPt S x).card + (atPt S y).card < 6) :
    Six (insert {x,y} S) := by
  obtain ⟨c,hc⟩ := ok
  let L : Line := {x,y}
  obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show ((atPt S x ∪ atPt S y).image c).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]; exact (card_image_le.trans (card_union_le _ _)).trans_lt small)
  have miss (T) (ht : T ∈ S) (hit : (L ∩ T).Nonempty) : z ≠ c T := by
    obtain ⟨p,hp⟩ := hit
    obtain ⟨pl,pt⟩ := mem_inter.mp hp
    intro e
    apply fresh
    refine mem_image.mpr ⟨T,mem_union.mpr ?_,e.symm⟩
    simp only [L,mem_insert,mem_singleton] at pl
    rcases pl with rfl|rfl
    · exact .inl (mem_filter.mpr ⟨ht,pt⟩)
    · exact .inr (mem_filter.mpr ⟨ht,pt⟩)
  refine ⟨fun T => if T = L then z else c T,?_⟩
  intro T ht U hu ne hit
  change T ∈ insert L S at ht
  change U ∈ insert L S at hu
  by_cases a : T = L
  · subst T
    simpa [ne.symm] using miss U ((mem_insert.mp hu).resolve_left ne.symm) hit
  by_cases b : U = L
  · subst U
    rw [inter_comm] at hit
    simpa [a] using (miss T ((mem_insert.mp ht).resolve_left a) hit).symm
  simpa [a,b] using hc T ((mem_insert.mp ht).resolve_left a) U ((mem_insert.mp hu).resolve_left b) ne hit

theorem finish_independent (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (dx : degree Q x = 2) (dy : degree Q y = 2)
    (rest : ∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p)
    (ok : Six A) (triA : tri Q ⊆ A)
    (ex : ∃ L ∈ pairs Q, L ∈ A ∧ x ∈ L) (ey : ∃ L ∈ pairs Q, L ∈ A ∧ y ∈ L)
    (sep : ({x,y} : Line) ∈ pairs Q → ({x,y} : Line) ∈ A) : Colorable Q := by
  let R := pairs Q \ A
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have small (p) (px : p ≠ x) (py : p ≠ y) : (atPt R p).card < 7 := by
    have low := rest p px py
    have incl : atPt R p ⊆ atPt (pairs Q) p := filter_subset_filter _ sdiff_subset
    have b := (card_le_card incl).trans (pairs_bound lin p (by omega))
    omega
  have reduce_one (p) (dp : degree Q p = 2) (loss : ∃ L ∈ pairs Q, L ∈ A ∧ p ∈ L) :
      (atPt R p).card ≤ 7 := by
    obtain ⟨T,ht,ta,pt⟩ := loss
    have incl : atPt R p ⊂ atPt (pairs Q) p :=
      ⟨filter_subset_filter _ sdiff_subset,fun rev =>
        (mem_sdiff.mp (mem_filter.mp (rev (mem_filter.mpr ⟨ht,pt⟩))).1).2 ta⟩
    have lt := card_lt_card incl
    have b := pairs_bound lin p (by omega)
    rw [dp] at b
    omega
  have room (p) : (atPt R p).card ≤ 7 := by
    by_cases px : p = x
    · subst p; exact reduce_one x dx ex
    by_cases py : p = y
    · subst p; exact reduce_one y dy ey
    exact (small p px py).le
  have top (p) (d : (atPt R p).card = 7) : p = x ∨ p = y := by
    by_contra! no
    have := small p no.1 no.2
    omega
  have apart (p q) (inR : ({p,q} : Line) ∈ R) (d : (atPt R p).card = 7) : (atPt R q).card < 7 := by
    by_contra! hi
    have ne : p ≠ q := by
      intro eq
      have := pair _ inR
      simp [eq] at this
    have no : ({x,y} : Line) ∉ R := fun hx => (mem_sdiff.mp hx).2 (sep (mem_sdiff.mp hx).1)
    rcases top p d with rfl|rfl <;> rcases top q (le_antisymm (room q) hi) with eq|eq <;> subst q
    · exact ne rfl
    · exact no inR
    · exact no (by rw [pair_comm]; exact inR)
    · exact ne rfl
  obtain ⟨d,hd⟩ := independent (C:=Fin 7) R pair (by simpa using room) (by simpa using apart)
  obtain ⟨f,hf⟩ := ok
  have paint (T) (ht : T ∈ Q) (nr : T ∉ R) : T ∈ A := by
    by_cases eq : T.card = 2
    · exact Classical.byContradiction fun no => nr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,eq⟩,no⟩)
    have := sz T ht
    have := cap T ht
    exact triA (mem_filter.mpr ⟨ht,by omega⟩)
  let u := fun T => (⟨(f T).val,by have := (f T).isLt; omega⟩ : Fin 13)
  let v := fun T => (⟨6+(d T).val,by have := (d T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => if T.val ∈ R then v T.val else u T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ eq
  have diff : A.val ≠ B.val := fun e => ne (Subtype.ext e)
  dsimp only at eq
  have he := congrArg Fin.val eq
  split at he <;> split at he <;> simp only [u,v] at he
  · rename_i hA hB
    have same : d A.val = d B.val := Fin.ext (Nat.add_left_cancel he)
    exact diff (hd p (mem_filter.mpr ⟨hA,hp⟩) (mem_filter.mpr ⟨hB,hq⟩) same)
  · have := (f B.val).isLt; omega
  · have := (f A.val).isLt; omega
  · rename_i hA hB
    exact hf _ (paint _ A.property hA) _ (paint _ B.property hB) diff ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩ (Fin.ext he)
end EFL13M33Three.Outside.Regular
