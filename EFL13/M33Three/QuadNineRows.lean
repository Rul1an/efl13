module
public import EFL13.M33Three.QuadNineLift
public import EFL13.M33Three.QuadNineExtend
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2400000
abbrev outside (L : Line) := univ \ L
def pairsAt (F : Finset Line) (L : Line) (a : Point) :=
  (thru (Anc F L) a).image (fun M => M \ L)
variable {F : Finset Line} {L M N : Line} {a b x : Point}

theorem Quad.nine (S : Quad F L) : (outside L).card = 9 := by
  rw [outside,card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin,S.four]

theorem Quad.project (S : Quad F L) (z : (outer F L).card = 0)
    (h : M ∈ Hp F L) (ne : M ≠ L) : (M \ L).card = 2 := by
  rcases hp_cases h with e|m|o
  · contradiction
  · exact (S.anc m).2.2
  rw [out_sdiff o]
  have fm := (mem_filter.mp o).1
  have cap := S.cap M fm ne
  have low := S.g.size M fm
  by_contra v
  have m : M ∈ outer F L := mem_filter.mpr ⟨o,by omega⟩
  exact notMem_empty M (card_eq_zero.mp z ▸ m)

theorem Quad.uniquePair (S : Quad F L) (m : M ∈ F) (n : N ∈ F)
    (two : (M \ L).card = 2) (eq : M \ L = N \ L) : M = N := by
  obtain ⟨x,y,h,d⟩ := card_eq_two.mp two
  have hx : x ∈ M \ L := by rw [d];simp
  have hy : y ∈ M \ L := by rw [d];simp
  exact S.g.eq m n h (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
    (mem_sdiff.mp (eq ▸ hx : x ∈ N \ L)).1 (mem_sdiff.mp (eq ▸ hy : y ∈ N \ L)).1

theorem Quad.pairCount (S : Quad F L) (a : Point) : (pairsAt F L a).card = r F L a := by
  apply card_image_of_injOn
  intro M m N n eq
  have u := (mem_thru.mp m).1
  exact S.uniquePair (mem_filter.mp u).1 (mem_filter.mp (mem_thru.mp n).1).1 (S.anc u).2.2 eq

theorem Quad.matching (S : Quad F L) (ha : a ∈ L) :
    Row (outside L) (pairsAt F L a) := by
  constructor
  · intro e he
    obtain ⟨M,_,rfl⟩ := mem_image.mp he
    exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  · intro e he
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    exact (S.anc (mem_thru.mp m).1).2.2
  · intro e he f hf ne
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    obtain ⟨N,n,rfl⟩ := mem_image.mp hf
    obtain ⟨u,i⟩ := mem_thru.mp m
    obtain ⟨v,j⟩ := mem_thru.mp n
    apply disjoint_left.mpr
    intro x h k
    have xa : x ≠ a := fun e => (mem_sdiff.mp h).2 (e.symm ▸ ha)
    have eq := S.g.eq (mem_filter.mp u).1 (mem_filter.mp v).1 xa
      (mem_sdiff.mp h).1 i (mem_sdiff.mp k).1 j
    exact ne (congrArg (fun T => T \ L) eq)

theorem Quad.different (S : Quad F L) (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) :
    Disjoint (pairsAt F L a) (pairsAt F L b) := by
  apply disjoint_left.mpr
  intro e h k
  obtain ⟨M,m,rfl⟩ := mem_image.mp h
  obtain ⟨N,n,d⟩ := mem_image.mp k
  obtain ⟨u,i⟩ := mem_thru.mp m
  obtain ⟨v,j⟩ := mem_thru.mp n
  have eq := S.uniquePair (mem_filter.mp v).1 (mem_filter.mp u).1 (S.anc v).2.2 d
  subst N
  exact (mem_filter.mp u).2.1 (S.g.eq (mem_filter.mp u).1 S.hl ne i j ha hb)

theorem hitAnchor (h : M ∈ Hp F L) (ne : M ≠ L) (ha : a ∈ L) (m : a ∈ M) :
    M \ L ∈ pairsAt F L a := by
  refine mem_image.mpr ⟨M,mem_thru.mpr ⟨?_,m⟩,rfl⟩
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,ne,fun d => disjoint_left.mp d m ha,
    (mem_filter.mp h).2.resolve_left ne⟩

theorem Quad.spoke (S : Quad F L) (ha : a ∈ L) (hx : x ∈ outside L)
    (free : x ∉ support (pairsAt F L a)) : (a,x) ∈ E F L := by
  have out := (mem_sdiff.mp hx).2
  have ne : a ≠ x := fun e => out (e ▸ ha)
  obtain ⟨M,m,i,j⟩ := S.g.complete a x ne
  by_cases h : M ∈ Hp F L
  · have diff : M ≠ L := fun e => out (e ▸ j)
    exact False.elim (free (mem_biUnion.mpr ⟨M \ L,hitAnchor h diff ha i,mem_sdiff.mpr ⟨j,out⟩⟩))
  have sub : ({a,x} : Line) ⊆ M := by
    intro y hy
    rcases mem_insert.mp hy with rfl|u
    · exact i
    · rw [mem_singleton.mp u];exact j
  have diff : M ≠ L := fun e => out (e ▸ j)
  have size : M.card ≤ 2 := by
    have := meet_le S.g S.hl m diff
    have := card_sdiff_add_card_inter M L
    have small : ¬2 ≤ (M \ L).card := fun v => h (mem_filter.mpr ⟨m,Or.inr v⟩)
    omega
  exact mem_E.mpr ⟨ha,out,(eq_of_subset_of_card_le sub (by rw [card_pair ne];exact size)).symm ▸ m⟩

end EFL13M33Three.QuadNine
