module
public import EFL13.M33Three.QuadNineCrossPick
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

variable {R : Point → Board} {c : Line → Fin 13}
theorem Quad.oneWith (S : Quad F L) (q : PartialRows F L c R) {z : Point}
    (crossing : ∀ x, deg (outer F L) x ≤ 1 ∨ (x = z ∧ deg (outer F L) x = 2))
    (one : deg (Anc F L) z = 1) (mark : ∃ a, (a,z) ∈ E F L ∧ marked R (a,z))
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N)
    (only : ∀ M ∈ Hp F L, ∀ i, c M = high i → M ∈ outer F L)
    (enough : ∀ a ∈ L, 6 ≤ 2*r F L a + (R a).card)
    (cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked R (a,x)) :
    Colorable F := by
  apply q.one S.g S.hl proper (fun x => 4 - deg (outer F L) x) z
  · intro e he
    have hl := (mem_E.mp (show (e.1,e.2) ∈ E F L from (mem_filter.mp he).1)).1
    exact q.left3 S.g S.four e.1 hl (enough _ hl)
  case width =>
    intro e _
    rcases crossing e.2 with h|⟨eq,h⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨eq,by omega⟩
  case cap =>
    intro e he
    have lim : 4 ≤ (flexible F L c R e).card + deg (outer F L) e.2 :=
      flexHigh (filter_subset _ _) only e he
    omega
  intro e he
  have hx := (mem_E.mp (show (e.1,e.2) ∈ E F L from (mem_filter.mp he).1)).2.1
  have sub : (rest F L R).filter (fun d => d.2 = e.2) ⊆
      (E F L).filter (fun d => d.2 = e.2) := filter_subset_filter _ (filter_subset _ _)
  have right : BKW.degR (rest F L R) e.2 ≤ BKW.degR (E F L) e.2 := card_le_card sub
  have bd := right_budget S.g hx
  rw [S.four] at bd
  change BKW.degR (E F L) e.2 + deg (Anc F L) e.2 ≤ 4 at bd
  change BKW.degR (rest F L R) e.2 ≤ 4 - deg (outer F L) e.2
  have small := crossing e.2
  by_cases h : deg (outer F L) e.2 ≤ deg (Anc F L) e.2
  · omega
  have good : deg (outer F L) e.2 ≤ deg (Anc F L) e.2 + 1 ∧
      ∃ a, (a,e.2) ∈ E F L ∧ marked R (a,e.2) := by
    rcases small with le|⟨eq,double⟩
    · have want : e.2 ∈ wants F L := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,by omega⟩,by omega⟩
      exact ⟨by omega,cut _ want⟩
    · rw [eq]
      rw [eq] at double
      exact ⟨by omega,mark⟩
  obtain ⟨ok,a,ma,mk⟩ := good
  have strict : BKW.degR (rest F L R) e.2 < BKW.degR (E F L) e.2 := by
    apply card_lt_card
    refine ⟨sub,?_⟩
    intro inc
    have mem : (a,e.2) ∈ rest F L R := (mem_filter.mp (inc (mem_filter.mpr ⟨ma,rfl⟩))).1
    exact (mem_filter.mp mem).2 mk
  omega




theorem Quad.secure (S : Quad F L) {p : Lab} {u : Shade} {H : Line → Fin 4}
    (q : PartialRows F L (combined F L p u H) R)
    {z : Point} (two : deg (outer F L) z = 2) (one : deg (Anc F L) z = 1)
    (many : 12 ≤ (Anc F L).card) (few : (saturated F L).card ≤ 2)
    (enough : ∀ a ∈ L, 6 ≤ 2*r F L a + (R a).card)
    (cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked R (a,x)) :
    ∃ B, PartialRows F L (combined F L p u H) B ∧
      (∃ a, (a,z) ∈ E F L ∧ marked B (a,z)) ∧
      (∀ a ∈ L, 6 ≤ 2*r F L a + (B a).card) ∧
      ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
  by_cases present : ∃ a, (a,z) ∈ E F L ∧ marked R (a,z)
  · exact ⟨R,q,present,enough,cut⟩
  have fresh : ∀ i ∈ L, ¬marked R (i,z) := by
    rintro i hi ⟨j,h⟩
    exact present ⟨i,(q.valid i hi _ h).1,j,h⟩
  obtain ⟨M,m⟩ := card_pos.mp (show 0 < (thru (outer F L) z).card from
    lt_of_lt_of_eq (by decide : 0 < 2) two.symm)
  obtain ⟨k,t⟩ := mem_thru.mp m
  choose! f hf using cut
  obtain ⟨a,ma,short,free⟩ := S.crossPick (exteriorSub k t) one many few f
  have lim := S.lowAtDouble p u H ma two
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (freeLow F L (combined F L p u H) a z).card by omega)
  obtain ⟨B,h,mark,inc,same⟩ := q.keepTrade ma (mem_filter.mp hb).2 fresh
  refine ⟨B,h,⟨a,ma,mark⟩,fun i hi => (enough i hi).trans (Nat.add_le_add_left (inc i hi) _),?_⟩
  intro x hx
  have ne : f x ≠ a := fun e => free (mem_image.mpr ⟨x,hx,e⟩)
  obtain ⟨pair,j,u'⟩ := hf x hx
  exact ⟨f x,pair,j,by change (x,j) ∈ B (f x);rw [same _ ne];exact u'⟩

end EFL13M33Three.QuadNine
