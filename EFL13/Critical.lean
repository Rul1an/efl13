module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
@[expose] public section

/-! A colour-critical family at any order. The colouring convention agrees with
EFLBrug.DuaalKleurbaar: colours are naturals, bounded on the given family. -/
namespace EFLCritical
open Finset

abbrev Line (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Line n)

def Colorable {n : ℕ} (F : Family n) (k : ℕ) : Prop :=
  ∃ c : Line n → ℕ, (∀ a ∈ F, c a < k) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def neighbors {n : ℕ} (F : Family n) (a : Line n) : Family n :=
  (F.erase a).filter (fun b => (a ∩ b).Nonempty)

theorem restrict {n k : ℕ} {F H : Family n} (sub : H ⊆ F) (col : Colorable F k) :
    Colorable H k := by
  obtain ⟨c, bound, good⟩ := col
  exact ⟨c, fun a ha => bound a (sub ha),
    fun a ha b hb => good a (sub ha) b (sub hb)⟩

/-- At most k−1 different neighbour colours are forbidden. This also covers empty
families and k=0 without imposing non-emptiness on the palette. -/
theorem extend_of_few_neighbors {n k : ℕ} {F : Family n} (a : Line n)
    (small : (neighbors F a).card < k) (rest : Colorable (F.erase a) k) :
    Colorable F k := by
  classical
  obtain ⟨c, bound, good⟩ := rest
  have fewer : ((neighbors F a).image c).card < (range k).card := by
    simpa using lt_of_le_of_lt (card_image_le (s := neighbors F a) (f := c)) small
  obtain ⟨fresh, inside, unused⟩ := exists_mem_notMem_of_card_lt_card fewer
  have free {b : Line n} (hb : b ∈ F) (hne : b ≠ a) (meet : (a ∩ b).Nonempty) :
      c b ≠ fresh := by
    intro he
    exact unused (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hb⟩, meet⟩, he⟩)
  refine ⟨fun b => if b = a then fresh else c b, ?_, ?_⟩
  · intro b hb
    by_cases h : b = a
    · simpa [h] using mem_range.mp inside
    · simpa [h] using bound b (mem_erase.mpr ⟨h,hb⟩)
  · intro b hb d hd hne meet
    by_cases hba : b = a
    · subst b
      have hda := Ne.symm hne
      simpa [hda] using Ne.symm (free hd hda meet)
    by_cases hda : d = a
    · subst d
      have rev : (a ∩ b).Nonempty := by simpa [inter_comm] using meet
      simpa [hba] using free hb hba rev
    simpa [hba,hda] using
      good b (mem_erase.mpr ⟨hba,hb⟩) d (mem_erase.mpr ⟨hda,hd⟩) hne meet

theorem minimal_subfamily {n k : ℕ} (F : Family n) (bad : ¬ Colorable F k) :
    ∃ H ⊆ F, ¬ Colorable H k ∧ ∀ J : Family n, J ⊂ H → Colorable J k := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases smaller : ∃ J : Family n, J ⊂ F ∧ ¬ Colorable J k
    · obtain ⟨J, proper, badJ⟩ := smaller
      obtain ⟨H, sub, badH, minimal⟩ := ih J proper badJ
      exact ⟨H, sub.trans (le_of_lt proper), badH, minimal⟩
    · exact ⟨F, Subset.rfl, bad, fun J sub => by
        by_contra fail
        exact smaller ⟨J,sub,fail⟩⟩

theorem critical_core {n k : ℕ} (F : Family n) (bad : ¬ Colorable F k) :
    ∃ H ⊆ F, ¬ Colorable H k ∧ (∀ J : Family n, J ⊂ H → Colorable J k) ∧
      ∀ a ∈ H, k ≤ (neighbors H a).card := by
  obtain ⟨H, sub, badH, minimal⟩ := minimal_subfamily F bad
  refine ⟨H, sub, badH, minimal, ?_⟩
  intro a ha
  by_contra! low
  exact badH (extend_of_few_neighbors a low (minimal _ (erase_ssubset ha)))

/-- A non-colourable family has more lines than colours. -/
theorem lt_card_of_bad {n k : ℕ} (F : Family n) (bad : ¬ Colorable F k) : k < F.card := by
  obtain ⟨H, sub, badH, _, critical⟩ := critical_core F bad
  by_cases hempty : H = ∅
  · subst H
    exact False.elim (badH ⟨fun _ => 0, by simp, by simp⟩)
  · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hempty
    have le := critical a ha
    have hsub : neighbors H a ⊆ H.erase a := filter_subset _ _
    have small := card_le_card hsub
    have strict := card_erase_lt_of_mem ha
    have hcard := card_le_card sub
    omega

end EFLCritical
