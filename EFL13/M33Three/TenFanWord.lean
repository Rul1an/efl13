module
public import EFL13.M33Three.PerfectPairWords
public import EFL13.M33Three.TenPhysicalSlots

@[expose] public section
namespace EFL13M33Three.TenSlots
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Three.Outside EFL13M33Three.NineMatch EFL13M33Stars Finset

def coord (σ : Equiv.Perm (Fin 13)) : Fin 13 ↪ Nat := σ.toEmbedding.trans Fin.valEmbedding

def fanSupport (Q : Family) (h : Fin 13) := (fan Q h).biUnion (fun L => L.erase h)
def wordMask (h : Nat) (e : Nat × Nat) := mask h ||| mask e.1 ||| mask e.2
def fanMasks (h : Nat) (p : Pairing) := p.map (wordMask h)
private def liftSet (A : Finset Nat) : Line := univ.filter (fun x => x.val ∈ A)
private theorem lift_coord (σ : Equiv.Perm (Fin 13)) (L : Line) :
    liftSet (L.map (coord σ)) = L.map σ.toEmbedding := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_map.mp (mem_filter.mp hx).2
    exact mem_map.mpr ⟨y,hy,Fin.ext eq⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _,mem_map_of_mem _ hy⟩
private theorem lift_edge (h : Nat) (e : Nat × Nat) :
    liftSet (insert h (PairWords.edge e)) = line (wordMask h e) := by
  ext x
  rw [mem_line]
  simp only [liftSet,mem_filter,mem_univ,true_and,PairWords.edge,mem_insert,mem_singleton,
    wordMask,mask,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  grind

/-- Every physical fan of triples is represented by a word on exactly its labelled support. -/
theorem fan_word {Q : Family} (lin : Linear Q) (h : Fin 13) (σ : Equiv.Perm (Fin 13))
    (xs : List Nat) (nd : xs.Nodup) (support : (fanSupport Q h).map (coord σ)=xs.toFinset) :
    ∃ p ∈ pairings xs, permFamily σ (fan Q h) = decoded (fanMasks (σ h).val p) := by
  classical
  let G := fan Q h
  let f (L : Line) := (L.erase h).map (coord σ)
  let F := G.image f
  have two (L : Line) (hl : L ∈ G) : (f L).card=2 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp hl
    change ((L.erase h).map _).card = 2
    rw [card_map,card_erase_of_mem pl,(mem_filter.mp lt).2]
  have fill : F.biUnion id = xs.toFinset := by
    rw [← support]
    ext n
    constructor
    · intro v
      obtain ⟨e,he,en⟩ := mem_biUnion.mp v
      obtain ⟨L,hl,rfl⟩ := mem_image.mp he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp en
      exact mem_map_of_mem _ (mem_biUnion.mpr ⟨L,hl,hx⟩)
    · intro v
      obtain ⟨x,hx,rfl⟩ := mem_map.mp v
      obtain ⟨L,hl,xl⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨f L,mem_image_of_mem _ hl,mem_map_of_mem _ xl⟩
  have sep (A) (ha : A ∈ F) (B) (hb : B ∈ F) (diff : A ≠ B) : Disjoint A B := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp ha
    obtain ⟨M,m,rfl⟩ := mem_image.mp hb
    have ne : L ≠ M := fun eq => diff (congrArg f eq)
    have dis := EFL13M33Three.punctured_disjoint lin h (mem_filter.mp (mem_filter.mp l).1).1
      (mem_filter.mp (mem_filter.mp m).1).1 (mem_filter.mp l).2 (mem_filter.mp m).2 ne
    exact (disjoint_map _).mpr dis
  obtain ⟨p,hp,all⟩ := PairWords.complete xs F nd (by
    intro A a
    obtain ⟨L,l,rfl⟩ := mem_image.mp a
    exact two L l) sep fill
  let g (s : Finset Nat) := liftSet (insert (σ h).val s)
  have extend (L) (hl : L ∈ G) : g (f L) = L.map σ.toEmbedding := by
    rw [← lift_coord σ L]
    apply congrArg liftSet
    change insert ((coord σ) h) ((L.erase h).map (coord σ)) = L.map _
    rw [← map_insert,insert_erase (mem_filter.mp hl).2]
  have mapped : F.image g = permFamily σ G := by
    change (G.image f).image g = G.image _
    rw [image_image]
    exact image_congr (fun L l => extend L l)
  refine ⟨p,hp,?_⟩
  change permFamily σ G = _
  rw [← mapped,← all]
  ext L
  simp [decoded,fanMasks,g,lift_edge]
end EFL13M33Three.TenSlots
