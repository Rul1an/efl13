module
public import EFL13.SevenPalette.Transport
public import EFL13.SevenPalette.Assemble
public import EFL13.Rainbow8.LightGeometry
@[expose] public section

namespace EFLSeven
open Finset EFLRainbow8 EFL13Completion EFLOuter8

theorem all_used (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (used : ∀ i, 1 ≤ (assigned k i).card) : Colorable (keyFamily edges k) := by
  classical
  by_cases few : (lightAnchors k).card ≤ 2
  · exact EFLK8Light.light k legal used few
  obtain ⟨S,sub,three⟩ := exists_subset_card_eq (show 3 ≤ (lightAnchors k).card by omega)
  let T := univ \ S
  have two : T.card = 2 := by simp [T,card_sdiff_of_subset (subset_univ S),three]
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp two
  let D := S.biUnion (assigned k)
  have size (a) (h : a ∈ S) : (assigned k a).card = 1 := (mem_filter.mp (sub h)).2
  have small : D.card ≤ 3 := calc
    _ ≤ ∑ a ∈ S, (assigned k a).card := card_biUnion_le
    _ = ∑ _a ∈ S, 1 := sum_congr rfl size
    _ = 3 := by simp [three]
  have own (a) (e) (h : e ∈ assigned k a) : e ∈ edges := List.mem_toFinset.mp (mem_filter.mp h).1
  have good (i) (a) (ha : a ∈ assigned k i) (b) (hb : b ∈ assigned k i) : EFLRainbow8.compatible a b = true := by
    obtain ⟨aa,ka⟩ := mem_filter.mp ha
    obtain ⟨bb,kb⟩ := mem_filter.mp hb
    by_cases eq : a=b
    · simp [eq,EFLRainbow8.compatible]
    · have hzero : k a ≠ 0 := ka ▸ (by decide +kernel : ∀ j, digit j ≠ 0) i
      simp [EFLRainbow8.compatible,incident,legal a (List.mem_toFinset.mp aa) b (List.mem_toFinset.mp bb) eq hzero (ka.trans kb.symm)]
  obtain ⟨f,pr,ra,rb,nz⟩ := two_matchings (assigned k i) (assigned k j) D small (own i) (own j) (by
    intro e he
    obtain ⟨a,_,h⟩ := mem_biUnion.mp he
    exact own a e h) (good i) (good j)
  have other {a : Fin 5} (h : a ∉ S) : a = i ∨ a = j := by
    have mem : a ∈ T := mem_sdiff.mpr ⟨mem_univ _,h⟩
    simpa [eq] using mem
  apply EFLK8Palette.palette7 k used f pr
  · intro a x hx y hy d
    by_cases h : a ∈ S
    · exact False.elim (d (card_le_one.mp (size a h).le _ hx _ hy))
    · rcases other h with rfl | rfl
      · exact ra _ hx _ hy d
      · exact rb _ hx _ hy d
  · intro m hm non
    obtain ⟨a,ha⟩ := (by decide +kernel : ∀ c : Fin 6, c ≠ 0 → ∃ a : Fin 5, c = digit a) _ non
    have am : m ∈ assigned k a := mem_filter.mpr ⟨List.mem_toFinset.mpr hm,ha⟩
    apply nz
    by_cases h : a ∈ S
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,h,am⟩)
    · apply mem_union_left
      rcases other h with rfl | rfl
      · exact mem_union_left _ am
      · exact mem_union_right _ am
end EFLSeven
