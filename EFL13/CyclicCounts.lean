module
public import EFL13.CyclicMatching
@[expose] public section

namespace SixCyclic
open Finset Six

def anchored (X : Line) (F : Fam) := F.filter fun L => ¬ L ⊆ X
def triples (X : Line) (F : Fam) := (anchored X F).filter fun L => width X L = 2
def crossPairs (X : Line) (F : Fam) := (anchored X F).filter fun L => width X L = 1

structure Geometry (X : Line) (F : Fam) : Prop where
  seven : X.card = 7
  good : Good X F
  width_bound : ∀ L ∈ anchored X F, width X L ≤ 2
  ordinary_pairs : ∀ L ∈ ordinary X F, L.card = 2
  ordinary_degree : ∀ x ∈ X, (star (ordinary X F) x).card = 2
  cross_cover : ∀ a ∉ X, ∀ x ∈ X, ∃ L ∈ F, a ∈ L ∧ x ∈ L
  outer_cover : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L

theorem star_mono {F H : Fam} (sub : H ⊆ F) (x : P) : star H x ⊆ star F x :=
  filter_subset_filter _ sub

theorem anchored_mono {X : Line} {F H : Fam} (sub : H ⊆ F) : anchored X H ⊆ anchored X F :=
  filter_subset_filter _ sub

theorem width_pos {X : Line} {F : Fam} (g : Good X F) {L : Line} (hL : L ∈ F) :
    1 ≤ width X L := by
  have count := card_sdiff_add_card_inter L X
  have size := g.length L hL
  have ineq := g.inside L hL
  unfold width
  omega

theorem anchored_one {X : Line} {F : Fam} (g : Good X F) {L : Line} (h : L ∈ anchored X F) :
    (L \ X).card = 1 :=
  le_antisymm (g.inside L (mem_filter.mp h).1)
    (card_pos.mpr (nonempty_iff_ne_empty.mpr (fun z =>
      (mem_filter.mp h).2 (sdiff_eq_empty_iff_subset.mp z))))

theorem split (X : Line) (F : Fam) :
    ordinary X F ∪ anchored X F = F := by
  ext L
  simp only [ordinary,anchored,mem_union,mem_filter]
  tauto

theorem ordinary_anchored_apart (X : Line) (F : Fam) :
    Disjoint (ordinary X F) (anchored X F) := by
  apply disjoint_left.mpr
  intro L h h'
  exact (mem_filter.mp h').2 (mem_filter.mp h).2

theorem star_union (F H : Fam) (x : P) :
    star (F ∪ H) x = star F x ∪ star H x := by rw [Six.star,filter_union]; rfl

theorem star_split (X : Line) (F : Fam) (x : P) :
    (star F x).card = (star (ordinary X F) x).card + (star (anchored X F) x).card := by
  have dis : Disjoint (star (ordinary X F) x) (star (anchored X F) x) := by
    refine disjoint_left.mpr ?_
    intro L hL hL'
    exact disjoint_left.mp (ordinary_anchored_apart X F) (mem_filter.mp hL).1
      (mem_filter.mp hL').1
  rw [← card_union_of_disjoint dis,← star_union,split]

theorem anchored_cases {X : Line} {F : Fam} (geom : Geometry X F) :
    crossPairs X F ∪ triples X F = anchored X F := by
  ext L
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;> exact (mem_filter.mp h).1
  · intro h
    have low := width_pos geom.good (mem_filter.mp h).1
    have cap := geom.width_bound L h
    rcases (show width X L = 1 ∨ width X L = 2 by omega) with w | w
    · exact mem_union_left _ (mem_filter.mpr ⟨h,w⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,w⟩)

theorem cross_label {X : Line} {F : Fam} (g : Good X F) {L : Line} (hL : L ∈ crossPairs X F) :
    ∃ a ∉ X, ∃ x ∈ X, L = {a,x} := by
  obtain ⟨anchored,w⟩ := mem_filter.mp hL
  obtain ⟨a,aeq⟩ := card_eq_one.mp (anchored_one g anchored)
  obtain ⟨x,xeq⟩ := card_eq_one.mp w
  have ina : a ∈ L \ X := by rw [aeq]; exact mem_singleton_self _
  have inx : x ∈ L ∩ X := by rw [xeq]; exact mem_singleton_self _
  refine ⟨a,(mem_sdiff.mp ina).2,x,(mem_inter.mp inx).2,?_⟩
  calc L = (L \ X) ∪ (L ∩ X) := by
         ext z; simp <;> tauto
       _ = {a,x} := by rw [aeq,xeq]; simp

theorem cross_mem {X : Line} {F : Fam} {a x : P} (ha : a ∉ X) (hx : x ∈ X)
    (hL : ({a,x} : Line) ∈ F) : ({a,x} : Line) ∈ crossPairs X F := by
  have sub : ¬ ({a,x} : Line) ⊆ X := fun h => ha (h (mem_insert_self _ _))
  have inter : ({a,x} : Line) ∩ X = {x} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,zX⟩ := mem_inter.mp hz
      rcases (show z = a ∨ z = x by simpa using hz) with rfl | rfl
      · exact (ha zX).elim
      · exact mem_singleton_self _
    · rintro h
      obtain rfl := mem_singleton.mp h
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),hx⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hL,sub⟩,by simp [width,inter]⟩

private theorem alloc_unique {X : Line} {F : Fam} (g : Good X F) (x : P)
    {S : Fam} (sub : S ⊆ star F x) (t : Line → Line)
    (fresh : ∀ L ∈ S, ∀ y ∈ t L, y ∈ L ∧ x ≠ y) :
    (S : Set Line).PairwiseDisjoint t := by
  intro L hL M hM ne
  apply disjoint_left.mpr
  intro y yL yM
  obtain ⟨hL',xL⟩ := mem_filter.mp (sub hL)
  obtain ⟨hM',xM⟩ := mem_filter.mp (sub hM)
  obtain ⟨l,xy⟩ := fresh L hL y yL
  have m := (fresh M hM y yM).1
  exact ne (g.pair _ hL' _ hM' _ xL _ l xM m xy)

theorem row_measure {X : Line} {F H : Fam} (geom : Geometry X F) (sub : H ⊆ F)
    {a : P} (ha : a ∉ X) : ∑ L ∈ star H a, width X L ≤ 7 := by
  let t (L : Line) := L ∩ X
  have dis := alloc_unique geom.good a (star_mono sub a) t (by
    intro L hL y hy
    exact ⟨(mem_inter.mp hy).1,fun e => ha (e.symm ▸ (mem_inter.mp hy).2)⟩)
  have incl : (star H a).biUnion t ⊆ X := by
    intro x hx
    obtain ⟨L,_,h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).2
  have le := card_le_card incl
  rw [card_biUnion dis,geom.seven] at le
  exact le

theorem row_bound {X : Line} {F H : Fam} (geom : Geometry X F) (sub : H ⊆ F)
    {a : P} (ha : a ∉ X) : (star H a).card ≤ 7 := by
  have pos (L) (hL : L ∈ star H a) : 1 ≤ width X L :=
    width_pos geom.good (sub (mem_filter.mp hL).1)
  have lb : (star H a).card ≤ ∑ L ∈ star H a, width X L := by simpa using sum_le_sum pos
  exact lb.trans (row_measure geom sub ha)

/-- A full row consists of all seven cross pairs. -/
theorem row_full {X : Line} {F H : Fam} (geom : Geometry X F) (sub : H ⊆ F)
    {a : P} (ha : a ∉ X) (num : (star H a).card = 7) :
    ∀ x ∈ X, ({a,x} : Line) ∈ H := by
  have same : star H a = star F a :=
    eq_of_subset_of_card_le (star_mono sub a) (by rw [num]; exact row_bound geom Subset.rfl ha)
  intro x hx
  obtain ⟨L,hL,al,xl⟩ := geom.cross_cover a ha x hx
  have hLH : L ∈ star H a := same.symm ▸ mem_filter.mpr ⟨hL,al⟩
  have small : width X L = 1 := by
    have pos (M) (hM : M ∈ star H a) : 1 ≤ width X M :=
      width_pos geom.good (sub (mem_filter.mp hM).1)
    by_contra ht
    have strict : (star H a).card < ∑ M ∈ star H a, width X M := by
      simpa using sum_lt_sum pos ⟨L,hLH,show 1 < width X L by have := pos L hLH; omega⟩
    have m := row_measure geom sub ha
    omega
  have card : L.card ≤ ({a,x} : Line).card := by
    have ne : a ≠ x := fun e => ha (e.symm ▸ hx)
    simp [ne]
    have sizes := card_sdiff_add_card_inter L X
    have one := geom.good.inside L hL
    unfold width at small
    omega
  have eq : ({a,x} : Line) = L := eq_of_subset_of_card_le
    (insert_subset al (singleton_subset_iff.mpr xl)) card
  exact eq.symm ▸ (mem_filter.mp hLH).1

theorem row_with_triple {X : Line} {F H : Fam} (geom : Geometry X F) (sub : H ⊆ F)
    {a : P} (ha : a ∉ X) {L : Line} (hL : L ∈ triples X F) (al : a ∈ L) (lh : L ∈ H) :
    (star H a).card ≤ 6 := by
  have pos (M) (hM : M ∈ star H a) : 1 ≤ width X M :=
    width_pos geom.good (sub (mem_filter.mp hM).1)
  have strict : (star H a).card < ∑ M ∈ star H a, width X M := by
    have w := (mem_filter.mp hL).2
    simpa using sum_lt_sum pos ⟨L,mem_filter.mpr ⟨lh,al⟩,show 1 < width X L by omega⟩
  have m := row_measure geom sub ha
  omega

theorem col_bound {X : Line} {F H : Fam} (geom : Geometry X F) (sub : H ⊆ F)
    {x : P} (hx : x ∈ X) : (star (anchored X H) x).card ≤ 6 := by
  let t (L : Line) := L \ X
  have starSub : star (anchored X H) x ⊆ star F x :=
    star_mono ((filter_subset _ _).trans sub) x
  have dis := alloc_unique geom.good x starSub t (by
    intro L hl y hy
    exact ⟨(mem_sdiff.mp hy).1,fun e => (mem_sdiff.mp hy).2 (e ▸ hx)⟩)
  have incl : (star (anchored X H) x).biUnion t ⊆ univ \ X := by
    intro a ha
    obtain ⟨L,_,h⟩ := mem_biUnion.mp ha
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  have cap : (univ \ X).card = 6 := by simp [card_sdiff_of_subset (subset_univ X),P,geom.seven]
  have le := card_le_card incl
  rw [card_biUnion dis,cap] at le
  have eq : ∑ L ∈ star (anchored X H) x, (t L).card = (star (anchored X H) x).card := by
    calc
      _ = ∑ _L ∈ star (anchored X H) x, (1 : ℕ) := sum_congr rfl (fun L hL => by
        have a := (mem_filter.mp hL).1
        exact anchored_one geom.good ((anchored_mono sub) a))
      _ = _ := by simp
  rwa [eq] at le

theorem column_loses {X : Line} {F H : Fam} (geom : Geometry X F) (sub : H ⊆ F)
    {x : P} (hx : x ∈ X) {L : Line} (hL : L ∈ anchored X F) (xl : x ∈ L) (miss : L ∉ H) :
    (star (anchored X H) x).card ≤ 5 := by
  have lost : L ∈ star (anchored X F) x := mem_filter.mpr ⟨hL,xl⟩
  have starSub : star (anchored X H) x ⊆ (star (anchored X F) x).erase L := by
    intro M hm
    have inside := (mem_filter.mp (mem_filter.mp hm).1).1
    exact mem_erase.mpr ⟨fun eq => miss (eq ▸ inside),star_mono (anchored_mono sub) x hm⟩
  have lt := (card_le_card starSub).trans_lt (card_erase_lt_of_mem lost)
  have cap := col_bound geom Subset.rfl hx
  omega

theorem triple_degree {X : Line} {F : Fam} (geom : Geometry X F)
    {x : P} (hx : x ∈ X) : (star (triples X F) x).card = 4 := by
  let S := star (ordinary X F) x ∪ star (triples X F) x
  let t (L : Line) := (L ∩ X).erase x
  have subOrd : ordinary X F ⊆ F := filter_subset _ _
  have subTri : triples X F ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have subS : S ⊆ star F x := union_subset (star_mono subOrd x) (star_mono subTri x)
  have dis := alloc_unique geom.good x subS t (by
    intro L hL y hy
    exact ⟨(mem_inter.mp (mem_erase.mp hy).2).1,(mem_erase.mp hy).1.symm⟩)
  have localSize (L) (hL : L ∈ S) : (L ∩ X).card = 2 := by
    rcases mem_union.mp hL with ord | tri
    · have h := (mem_filter.mp ord).1
      rw [inter_eq_left.mpr (mem_filter.mp h).2]
      exact geom.ordinary_pairs L h
    · exact (mem_filter.mp (mem_filter.mp tri).1).2
  have unionEq : S.biUnion t = X.erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨L,_,h⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_inter.mp (mem_erase.mp h).2).2⟩
    · intro hy
      obtain ⟨neq,hyX⟩ := mem_erase.mp hy
      obtain ⟨L,hL,xl,yl⟩ := geom.outer_cover x hx y hyX neq.symm
      have lx : x ∈ L ∩ X := mem_inter.mpr ⟨xl,hx⟩
      have ly : y ∈ L ∩ X := mem_inter.mpr ⟨yl,hyX⟩
      have two : 2 ≤ width X L := by
        exact one_lt_card.mpr ⟨x,lx,y,ly,neq.symm⟩
      have inS : L ∈ S := by
        by_cases ordinaryL : L ⊆ X
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hL,ordinaryL⟩,xl⟩)
        · have anch : L ∈ anchored X F := mem_filter.mpr ⟨hL,ordinaryL⟩
          exact mem_union_right _ (mem_filter.mpr
            ⟨mem_filter.mpr ⟨anch,le_antisymm (geom.width_bound L anch) two⟩,xl⟩)
      exact mem_biUnion.mpr ⟨L,inS,mem_erase.mpr ⟨neq,ly⟩⟩
  have eq : ∑ L ∈ S, (t L).card = S.card := by
    calc
      _ = ∑ _L ∈ S, (1 : ℕ) := sum_congr rfl (fun L hl => by
        apply Eq.trans (card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp (subS hl)).2,hx⟩))
        rw [localSize L hl])
      _ = _ := by simp
  have sCard : S.card = 6 := by
    rw [← eq,← card_biUnion dis,unionEq,card_erase_of_mem hx,geom.seven]
  have apart : Disjoint (star (ordinary X F) x) (star (triples X F) x) := by
    apply disjoint_left.mpr
    intro L hl hm
    exact disjoint_left.mp (ordinary_anchored_apart X F)
      (mem_filter.mp hl).1 (mem_filter.mp (mem_filter.mp hm).1).1
  have cardS := card_union_of_disjoint apart
  change S.card = _ at cardS
  have old := geom.ordinary_degree x hx
  omega

theorem neighbour_sum {F : Fam} {L : Line} (hL : L ∈ F) :
    (neighbours F L).card ≤ ∑ x ∈ L, ((star F x).card - 1) := by
  apply card_biUnion_le.trans
  apply le_of_eq
  exact sum_congr rfl fun x hx => card_erase_of_mem (mem_filter.mpr ⟨hL,hx⟩)

theorem neighbours_mono {F H : Fam} (sub : H ⊆ F) (L : Line) :
    neighbours H L ⊆ neighbours F L := by
  intro M hm
  obtain ⟨x,hx,meet⟩ := mem_biUnion.mp hm
  obtain ⟨ne,inStar⟩ := mem_erase.mp meet
  exact mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨ne,star_mono sub x inStar⟩⟩

end SixCyclic
