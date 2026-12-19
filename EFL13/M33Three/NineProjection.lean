module
public import EFL13.M33Three.NineFrame
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open Outside
def cutPair (b c : Fin 13) (L : Line) := L \ ({b,c} : Line)

theorem projection {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 4)
    (g : Line → Fin 13)
    (low : ∀ L ∈ core Q T, (g (cutPair b c L)).val < 9)
    (base : Proper ((core Q T).image (cutPair b c)) g)
    (one : ∀ i ∈ ({b,c} : Line), ∀ L ∈ through (core Q T) i, ∀ M ∈ through (core Q T) i,
      L ≠ M → g (cutPair b c L) ≠ g (cutPair b c M)) :
    Colorable Q := by
  let H := core Q T
  have incl (L) (hl : L ∈ H) : L ∈ Q := (mem_erase.mp (mem_filter.mp hl).1).2
  have reduce (L) (hl : L ∈ H) : 2 ≤ (cutPair b c L).card := by
    obtain ⟨l,h⟩ := mem_filter.mp hl
    have le : (L ∩ ({b,c} : Line)).card ≤ 1 := by
      have sub : ({b,c} : Line) ⊆ T := by rw [eq]; exact subset_insert _ _
      exact (card_le_card (inter_subset_inter_left sub)).trans
        (lin L (incl L hl) _ (mem_filter.mp ht).1 (mem_erase.mp l).1)
    rcases h with three|dis
    · have hsum : (cutPair b c L).card + (L ∩ ({b,c} : Line)).card = L.card :=
        card_sdiff_add_card_inter _ _
      omega
    have sub : L ⊆ cutPair b c L := by
      intro x hx
      exact mem_sdiff.mpr ⟨hx,fun v => disjoint_left.mp dis hx (by rw [eq]; exact mem_insert_of_mem v)⟩
    exact (sz L (incl L hl)).trans (card_le_card sub)
  apply join (physical_frame lin sz cap ab ac bc eq ht da db dc) (fun L => g (cutPair b c L)) low
  intro L l M m ne hit
  obtain ⟨x,hx⟩ := hit
  obtain ⟨xl,xm⟩ := mem_inter.mp hx
  by_cases hx : x ∈ ({b,c} : Line)
  · exact one x hx L (mem_filter.mpr ⟨l,xl⟩) M (mem_filter.mpr ⟨m,xm⟩) ne
  have diff : cutPair b c L ≠ cutPair b c M := by
    intro same
    have sub : cutPair b c L ⊆ L ∩ M := subset_inter sdiff_subset (by rw [same]; exact sdiff_subset)
    have h := (reduce L l).trans ((card_le_card sub).trans (lin L (incl _ l) M (incl _ m) ne))
    omega
  exact base _ (mem_image_of_mem _ l) _ (mem_image_of_mem _ m) diff
    ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨xl,hx⟩,mem_sdiff.mpr ⟨xm,hx⟩⟩⟩
end EFL13M33Three.NineSplit
