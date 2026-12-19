module
public import EFL13.M33Three.NineEnd
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW Outside EFL13RankSixCatalogue EFL13M33Stars
theorem lift_core {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card)
    {a b c : Fin 13} {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (g : Line → Fin 13)
    (base : Proper ((core Q T).image (cutPair b c)) g)
    (one : ∀ i ∈ ({b,c} : Line), ∀ L ∈ through (core Q T) i, ∀ M ∈ through (core Q T) i,
      L ≠ M → g (cutPair b c L) ≠ g (cutPair b c M)) :
    Proper (core Q T) (fun L => g (cutPair b c L)) := by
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

theorem colour_core {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (db : degree Q b = 4) (dc : degree Q c = 4)
    {s : List Nat} {σ : Equiv.Perm (Fin 13)} (fix : Fix σ a b c)
    (move : permFamily σ (fixed9 Q T a) = decoded s) (cat : Catalogue s) :
    ∃ f : Line → Fin 13, (∀ L ∈ core Q T, (f L).val < 9) ∧ Proper (core Q T) f := by
  obtain ⟨n,d,first,fill,both⟩ := cat
  have rep := all_rep lin sz cap ab ac eq ht fix move first fill
  have side := side_three lin sz cap ab ac eq ht fix move fill
  obtain ⟨r,t,u,h,bgood⟩ := side b (by simp) db
  obtain ⟨x,y,z,j,cgood⟩ := side c (by simp) dc
  obtain ⟨i,_,geo,rb,rc⟩ := both r t u x y z h j
  refine ⟨fun L => shade d i (project σ b c L),?_,?_⟩
  · intro L hl
    have e := rep L hl
    change (shade d i (project σ b c L)).val < 9
    rw [shade_val geo e]
    exact geo.1 _ (pick_spec e).1
  apply lift_core lin sz eq ht (fun L => shade d i (L.map σ.toEmbedding))
  · intro L l M m ne hit
    obtain ⟨P,p,rfl⟩ := mem_image.mp l
    obtain ⟨R,q,rfl⟩ := mem_image.mp m
    obtain ⟨w,hw⟩ := hit
    obtain ⟨wp,wr⟩ := mem_inter.mp hw
    exact shade_ne geo (rep P p) (rep R q) (fun e => ne (map_injective σ.toEmbedding e))
      ⟨σ w,mem_inter.mpr ⟨mem_map_of_mem _ wp,mem_map_of_mem _ wr⟩⟩
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact bgood i geo rb
  exact cgood i geo rc
end EFL13M33Three.NineSplit
