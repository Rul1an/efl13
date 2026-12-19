module
public import EFL13.M33Three.FiveFlexShare
public import EFL13.M33Three.FiveExtraLift
public import EFL13.M33Three.FiveVacancyScope

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {u : Block}
    {f : Block → Shade} {k : ℕ}

theorem TwinFinish (H : SparseFrame F L j) {B : Blocks}
    (big : ∀ b ∈ L \ light F L, part j F L b = B)
    (D : Twins (projected j F) k B) (count : (light F L).card ≤ k+2)
    (two : 2 ≤ (singleA F L).card) : Colorable F := by
  obtain ⟨u,f,K,⟨T,slots,tw⟩,rain⟩ := D
  obtain ⟨_,plan⟩ := slots.twinPlan H tw count two
  let a := (L.equivFinOfCardEq H.five).symm
  exact plan.colourable H a (bankOfHeavy a K (fun b h => by rw [big b h]; exact rain))

def Kit (B : Blocks) : Prop :=
  ((trip B).card = 2 ∧ Atlas B 3 ∧ ∀ R, ValidRow B R → Twins B 2 R) ∨
  ((trip B).card ≠ 2 ∧ Atlas B 4 ∧ Twins B 3 ∅)

theorem sparseCount (S : Sparse F L) (many : 8 ≤ EFL13Geometry.count F 3) :
    4*(emptyA F L).card + 3*(singleA F L).card ≤ 12+(outer F L).card := by
  have tot : 8 ≤ (Anc F L).card + (outer F L).card := by
    have d : Disjoint (Anc F L) (outer F L) :=
      anc_disjoint_out.mono_right (filter_subset _ _)
    rw [← card_union_of_disjoint d]
    apply many.trans
    apply card_le_card
    intro M hm
    obtain ⟨m,sz⟩ := mem_filter.mp hm
    by_cases dis : Disjoint M L
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,dis⟩,sz⟩)
    have ne : M ≠ L := by rintro rfl; have := S.five; omega
    have one := meet_le S.g S.hl m ne
    have c := card_sdiff_add_card_inter M L
    exact mem_union_left _ (mem_filter.mpr ⟨m,ne,dis,by omega⟩)
  
  have := S.budget
  omega


theorem Kit.use (H : SparseFrame F L j) (d : Kit (projected j F))
    (many : 8 ≤ EFL13Geometry.count F 3) (four : (outer F L).card ≤ 4)
    (lo : 3 ≤ (light F L).card) : Colorable F := by
  have sub : light F L ⊆ L := filter_subset _ _
  have bound : (light F L).card ≤ 5 := (card_le_card sub).trans H.five.le
  have rows := splitLight F L
  have lim := sparseCount H.toSparse many
  rcases d with ⟨t,A,extra⟩|⟨_,A,extra⟩
  · rw [H.tripCount] at t
    by_cases h : (light F L).card ≤ 3
    · exact A.repair H lo h
    have one : (L \ light F L).card = 1 := by rw [card_sdiff_of_subset sub,H.five];omega
    obtain ⟨b,eq⟩ := card_eq_one.mp one
    have mem : b ∈ L \ light F L := by rw [eq];simp
    apply TwinFinish H _ (extra _ (legitimate H b (mem_sdiff.mp mem).1)) (by omega) (by omega)
    intro a ha
    rw [eq,mem_singleton] at ha
    rw [ha]
  · by_cases h : (light F L).card ≤ 4
    · exact A.repair H lo h
    apply TwinFinish H _ extra (by omega) (by omega)
    intro a ha
    have none : (L \ light F L).card=0 := by rw [card_sdiff_of_subset sub,H.five];omega
    exact ((card_pos.mpr ⟨a,ha⟩).ne' none).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem shortIndex (S : Sparse F L) (four : (outer F L).card ≤ 4)
    (hit : ∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ ¬ Disjoint M N) :
    ∃ k, SparseFrame F L k ∧ ∃ r ∈ allSpaces, 55 ≤ r.1 ∧ r.1 ≤ 65 ∧ projected k F = sys r.2 := by
  classical
  obtain ⟨M,m,N,n,ne,touch⟩ := hit
  obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
    (fun X h u => (S.cap X h u).trans (by decide))
  let k := q.symm.toEmbedding.trans j
  have eq : projected k F = sys r.2 := (reindex q j F).trans canon
  have H : SparseFrame F L k := ⟨S,fun x => out (q.symm x)⟩
  have need : Need (sys r.2) := by
    rw [← eq]
    refine ⟨H.limit, H.tripCount.le.trans (by omega), ?_⟩
    rw [H.triples]
    obtain ⟨x,mx,nx⟩ := not_disjoint_iff.mp touch
    exact ⟨_,mem_image_of_mem _ m,_,mem_image_of_mem _ n,
      fun e => ne (H.inj (mem_union_right _ (mem_filter.mp m).1)
        (mem_union_right _ (mem_filter.mp n).1) e),
      H.meet (disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 mx) mx nx⟩
  obtain ⟨lo,hi⟩ := scope mem need
  have bound : ∀ t ∈ allSpaces, 38 ≤ t.1 → t.1 < 55 → 5 ≤ (trip (sys t.2)).card := by
    decide +kernel
  refine ⟨k,H,r,mem,?_,hi,eq⟩
  by_contra! h
  have large := bound r mem lo h
  rw [← eq,H.tripCount] at large
  omega

def Deck := ∀ n ∈ allSpaces, 55 ≤ n.1 → n.1 ≤ 65 → Kit (sys n.2)

theorem fewHeavy (D : Deck) (S : Sparse F L) (many : 8 ≤ EFL13Geometry.count F 3)
    (four : (outer F L).card ≤ 4)
    (hit : ∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ ¬ Disjoint M N)
    (lo : 3 ≤ (light F L).card) : Colorable F := by
  obtain ⟨k,H,r,mem,lb,ub,eq⟩ := shortIndex S four hit
  have data := D r mem lb ub
  rw [← eq] at data
  exact data.use H many four lo

end EFL13M33Three.Vacancy.Flex
