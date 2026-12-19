module
public import EFL13.M33Three.NineSource
public import EFL13.M33Three.NineThree
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

variable {Q : Family} {T : Line} {a b c : Fin 13} {σ : Equiv.Perm (Fin 13)}
    {s : List Nat} {d : Deck}

def project (σ : Equiv.Perm (Fin 13)) (b c : Fin 13) (L : Line) :=
  (cutPair b c L).map σ.toEmbedding

theorem all_rep (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (ab : a ≠ b) (ac : a ≠ c)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (first : (d.take 6).map Prod.fst = s) (fill : fillOK s d = true) :
    ∀ L ∈ core Q T, Rep d (project σ b c L) := by
  intro L hl
  by_cases h : L ∈ fixed9 Q T a
  · have avoid := (fixed_info lin eq ht h).2
    have same : cutPair b c L = L := by
      apply Subset.antisymm sdiff_subset
      intro x hx
      refine mem_sdiff.mpr ⟨hx,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact avoid _ (by simp [eq]) ab.symm hx
      exact avoid _ (by simp [eq]) ac.symm hx
    have present : L.map σ.toEmbedding ∈ decoded s := by
      rw [← move]; exact mem_image_of_mem _ h
    obtain ⟨m,hm,ex⟩ := mem_image.mp present
    have hs := List.mem_toFinset.mp hm
    rw [← first] at hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨r,List.mem_of_mem_take hr,by rw [project,same]; exact ex⟩
  obtain ⟨r,hr,ex,_⟩ := tail_covered lin sz cap eq ht fix move fill hl h
  exact ⟨r,List.mem_of_mem_drop hr,ex⟩

theorem side_three (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (ab : a ≠ b) (ac : a ≠ c)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (fill : fillOK s d = true) (x : Fin 13) (side : x ∈ ({b,c} : Line)) (dx : degree Q x = 4) :
    ∃ r t u, Three (d.drop 6) r t u ∧ ∀ i, Geometry d i → Rainbow i r t u →
      ∀ L ∈ through (core Q T) x, ∀ M ∈ through (core Q T) x, L ≠ M →
        shade d i (project σ b c L) ≠ shade d i (project σ b c M) := by
  have xt : x ∈ T := by rw [eq]; exact mem_insert_of_mem side
  have xa : x ≠ a := by
    simp only [mem_insert,mem_singleton] at side
    grind
  have same : through (core Q T) x = (fan Q x).erase T := by
    ext L
    constructor
    · intro h
      obtain ⟨l,xl⟩ := mem_filter.mp h
      obtain ⟨mem,how⟩ := mem_filter.mp l
      obtain ⟨ne,lq⟩ := mem_erase.mp mem
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr
        ⟨lq,how.resolve_right (fun dis => disjoint_left.mp dis xl xt)⟩,xl⟩⟩
    intro h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨l,xl⟩ := mem_filter.mp m
    obtain ⟨lq,card⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,lq⟩,Or.inl card⟩,xl⟩
  apply three_lines
  · change (fan Q x).card = 4 at dx
    rw [same,card_erase_of_mem (mem_filter.mpr ⟨ht,xt⟩),dx]
  · intro L hl
    obtain ⟨l,xl⟩ := mem_filter.mp hl
    have no : L ∉ fixed9 Q T a := fun h => (fixed_info lin eq ht h).2 x xt xa xl
    refine ⟨tail_covered lin sz cap eq ht fix move fill l no,card_pos.mp ?_⟩
    rw [project,card_map,(remainder_pair lin sz cap eq ht l no).1]
    decide
  intro L l M m ne
  obtain ⟨lc,xl⟩ := mem_filter.mp l
  obtain ⟨mc,xm⟩ := mem_filter.mp m
  have dis := punctured_disjoint lin x (mem_erase.mp (mem_filter.mp lc).1).2
    (mem_erase.mp (mem_filter.mp mc).1).2 xl xm ne
  have sub (K : Line) : cutPair b c K ⊆ K.erase x := by
    intro y hy
    obtain ⟨yk,ny⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun e => ny (e.symm ▸ side),yk⟩
  exact (disjoint_map σ.toEmbedding).mpr (dis.mono (sub L) (sub M))
end EFL13M33Three.NineSplit
