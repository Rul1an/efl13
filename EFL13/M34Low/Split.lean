module
public import EFL13.M34Low.Normalize
@[expose] public section

namespace EFLM34Low
open Finset

abbrev Graph (n : ℕ) := Finset (Finset (Fin n))
def inside {n : ℕ} (G : Graph n) (B : Finset (Fin n)) : Graph n := G.filter (· ⊆ B)
def otherSide {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) := univ \ B
def crossing {n : ℕ} (G : Graph n) (B : Finset (Fin n)) : Graph n :=
  G \ (inside G B ∪ inside G (otherSide B))
def links {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  B.filter (fun y => ({x,y} : Finset (Fin n)) ∈ G)
def incidentPairs {n : ℕ} (x : Fin n) (S : Finset (Fin n)) : Graph n := S.image (fun y => {x,y})

private theorem pair_flip_inj {n : ℕ} {x : Fin n} {B : Finset (Fin n)} (hx : x ∉ B) :
    Set.InjOn (fun (y : Fin n) => ({x,y} : Finset (Fin n))) (B : Set (Fin n)) := by
  intro y hy z hz eq
  change ({x,y} : Finset (Fin n)) = {x,z} at eq
  have h : y ∈ ({x,z} : Finset (Fin n)) := eq ▸ (by simp : y ∈ ({x,y} : Finset (Fin n)))
  exact (mem_insert.mp h).resolve_left (fun e => hx (e ▸ hy)) |> mem_singleton.mp

theorem at_card {n : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    (incidentPairs x S).card = S.card := card_image_of_injOn (pair_flip_inj hx)

private theorem side_subset {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) {L : Finset (Fin n)} (l : L ∈ G) :
    L.card = 2 := (mem_powersetCard.mp (sub l)).2

theorem inside_sub {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) (B : Finset (Fin n)) :
    inside G B ⊆ B.powersetCard 2 := by
  intro L l
  obtain ⟨hl,inc⟩ := mem_filter.mp l
  exact mem_powersetCard.mpr ⟨inc,side_subset sub hl⟩

private theorem crossed {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) {B : Finset (Fin n)}
    {L : Finset (Fin n)} (l : L ∈ crossing G B) :
    ∃ x ∉ B, ∃ y ∈ B, L = {x,y} := by
  obtain ⟨lG,skip⟩ := mem_sdiff.mp l
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (side_subset sub lG)
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
  · exact (skip (mem_union_left _ (mem_filter.mpr ⟨lG,insert_subset ha (singleton_subset_iff.mpr hb)⟩))).elim
  · exact ⟨b,hb,a,ha,pair_comm _ _⟩
  · exact ⟨a,ha,b,hb,rfl⟩
  · have sd (x : Fin n) (hx : x ∉ B) : x ∈ otherSide B := mem_sdiff.mpr ⟨mem_univ _,hx⟩
    exact (skip (mem_union_right _ (mem_filter.mpr
      ⟨lG,insert_subset (sd a ha) (singleton_subset_iff.mpr (sd b hb))⟩))).elim

theorem graph_split {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) (B : Finset (Fin n)) :
    G = ((inside G B ∪ (otherSide B).biUnion (fun x => incidentPairs x (links G B x))) ∪ inside G (otherSide B)) := by
  ext L
  constructor
  · intro l
    by_cases h : L ∈ inside G B ∪ inside G (otherSide B)
    · exact (mem_union.mp h).elim (fun ha => mem_union_left _ (mem_union_left _ ha)) (mem_union_right _)
    · obtain ⟨x,hx,y,hy,rfl⟩ := crossed sub (B := B) (mem_sdiff.mpr ⟨l,h⟩)
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,l⟩,rfl⟩⟩))
  · intro l
    rcases mem_union.mp l with h | h
    · rcases mem_union.mp h with h | h
      · exact (mem_filter.mp h).1
      · obtain ⟨x,_,e⟩ := mem_biUnion.mp h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp e
        exact (mem_filter.mp hy).2
    · exact (mem_filter.mp h).1

theorem low_incidence {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) (B : Finset (Fin n))
    {x : Fin n} (hx : x ∉ B) :
    incidentOn G x = incidentPairs x (links G B x) ∪ incidentOn (inside G (otherSide B)) x := by
  ext L
  constructor
  · rintro l
    obtain ⟨lg,xl⟩ := mem_filter.mp l
    by_cases h : L ∈ inside G (otherSide B)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,xl⟩)
    have h' : L ∉ inside G B := fun hi => hx ((mem_filter.mp hi).2 xl)
    obtain ⟨a,ha,b,hb,rfl⟩ := crossed sub (B := B)
      (mem_sdiff.mpr ⟨lg,fun hh => (mem_union.mp hh).elim h' h⟩)
    have ax : x = a := (mem_insert.mp xl).resolve_right (fun e => hx (mem_singleton.mp e ▸ hb))
    subst a
    exact mem_union_left _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,lg⟩,rfl⟩)
  · intro l
    rcases mem_union.mp l with h | h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by simp⟩
    · obtain ⟨e,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp e).1,hl⟩

theorem low_degree {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) (B : Finset (Fin n))
    {x : Fin n} (hx : x ∉ B) :
    (incidentOn G x).card = (links G B x).card + (incidentOn (inside G (otherSide B)) x).card := by
  have dis : Disjoint (incidentPairs x (links G B x)) (incidentOn (inside G (otherSide B)) x) := by
    apply disjoint_left.mpr
    intro L l k
    obtain ⟨y,hy,rfl⟩ := mem_image.mp l
    have low := (mem_filter.mp (mem_filter.mp k).1).2 (by simp : y ∈ ({x,y} : Finset (Fin n)))
    exact (mem_sdiff.mp low).2 (mem_filter.mp hy).1
  have no : x ∉ links G B x := fun h => hx (mem_filter.mp h).1
  rw [low_incidence sub B hx,card_union_of_disjoint dis,at_card no]

theorem low_budget {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) (B : Finset (Fin n)) :
    (∑ x ∈ otherSide B, (incidentOn G x).card) =
      2 * (inside G (otherSide B)).card + (crossing G B).card := by
  let A := otherSide B
  have indicators (x : Fin n) : (incidentOn G x).card = ∑ L ∈ G, (if x ∈ L then 1 else 0) := by
    rw [← sum_filter]
    simp [incidentOn]
  rw [sum_congr rfl (fun x _ => indicators x),sum_comm]
  have count (L : Finset (Fin n)) (_ : L ∈ G) :
      ∑ x ∈ A, (if x ∈ L then 1 else 0) = (A ∩ L).card := by
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  rw [sum_congr rfl count]
  have score (L : Finset (Fin n)) (l : L ∈ G) :
      (A ∩ L).card = (if L ∈ inside G A then 2 else 0) +
        (if L ∈ crossing G B then 1 else 0) := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (side_subset sub l)
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · simp [inside,crossing,l,hx,hy,A,otherSide,insert_subset_iff,singleton_subset_iff]
    · simp [inside,crossing,l,hx,hy,A,otherSide,insert_subset_iff,singleton_subset_iff]
      exact fun he => (mem_sdiff.mp ((mem_filter.mp he).2 (by simp))).2 hx
    · simp [inside,crossing,l,hx,hy,A,otherSide,insert_subset_iff,singleton_subset_iff]
      exact fun he => (mem_sdiff.mp ((mem_filter.mp he).2 (by simp))).2 hy
    · simp [card_pair ne,inside,crossing,l,hx,hy,A,otherSide,insert_subset_iff,singleton_subset_iff]
      exact mem_filter.mpr ⟨l,insert_subset (mem_sdiff.mpr ⟨mem_univ _,hx⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hy⟩))⟩
  rw [sum_congr rfl score,sum_add_distrib,← sum_filter,← sum_filter]
  -- Intersecting with the containing set has no effect.
  calc
    _ = (∑ _L ∈ inside G A, 2) + (∑ _L ∈ crossing G B, (1 : ℕ)) := by
      rw [show G.filter (· ∈ inside G A) = inside G A by
        ext L; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩,
          show G.filter (· ∈ crossing G B) = crossing G B by
        ext L; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_sdiff.mp h).1,h⟩⟩]
    _ = _ := by simp [mul_comm,A]

theorem internal_count {n : ℕ} {G : Graph n} (sub : G ⊆ allEdges n) (B : Finset (Fin n))
    (degLow : ∀ x ∈ otherSide B, (incidentOn G x).card = 2) :
    (inside G B).card + 2 * (otherSide B).card = G.card + (inside G (otherSide B)).card := by
  have count := low_budget sub B
  rw [sum_congr rfl degLow,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have dis : Disjoint (inside G B) (inside G (otherSide B)) := by
    apply disjoint_left.mpr
    intro L h1 h2
    have card := side_subset sub (mem_filter.mp h1).1
    obtain ⟨x,xl⟩ := card_pos.mp (by omega : 0 < L.card)
    exact (mem_sdiff.mp ((mem_filter.mp h2).2 xl)).2 ((mem_filter.mp h1).2 xl)
  have inc : inside G B ∪ inside G (otherSide B) ⊆ G :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have raw := card_le_card inc
  rw [card_union_of_disjoint dis] at raw
  have e := card_sdiff_of_subset inc
  rw [card_union_of_disjoint dis] at e
  change (crossing G B).card = _ at e
  omega

end EFLM34Low
