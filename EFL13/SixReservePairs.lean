module
public import EFL13.SixReserveMixed
@[expose] public section

namespace SixCaps
open Finset Six

private theorem after_two {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (budget : spend S ≤ 14)
    {B C : Line} (hB : B ∈ S) (hC : C ∈ S) (dis : Disjoint B C)
    (hole : HasHole X (S \ {B,C})) :
    Caps X (S \ {B,C}) ∨ FiveCase X (S \ {B,C}) := by
  have ne := distinct_of_disjoint (g.length B hB) dis
  have sub : ({B,C} : Fam) ⊆ S := insert_subset hB (singleton_subset_iff.mpr hC)
  have size : ({B,C} : Fam).card = 2 := by simp [ne]
  have lower := spend_ge g sub
  have split := spend_sdiff sub
  exact caps_or_five (restrict_good g sdiff_subset) seven
    (fun L hl => inside L (mem_sdiff.mp hl).1) hole (by omega)

private theorem add_to_five {X B : Line} {R : Fam} (five : FiveCase X R)
    (pair : B.card = 2) {x : P} (hx : x ∈ B) (missing : ∀ L ∈ R, x ∉ L) :
    ∃ C ∈ R, ∃ D ∈ R, Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
  have one : (B.erase x).card = 1 := by rw [card_erase_of_mem hx,pair]
  obtain ⟨y,eq⟩ := card_eq_one.mp one
  have bEq : B = {x,y} := by rw [← insert_erase hx,eq]
  obtain ⟨C,hC,D,hD,dis,cy,dy⟩ := five_avoid five y
  have avoids {L : Line} (hL : L ∈ R) (hy : y ∉ L) : Disjoint B L := by
    refine disjoint_left.mpr ?_
    intro z b l
    rw [bEq] at b
    rcases (show z = x ∨ z = y by simpa using b) with rfl | rfl
    · exact missing L hL l
    · exact hy l
  exact ⟨C,hC,D,hD,avoids hC cy,avoids hD dy,dis⟩

private theorem reserve_three_pairs {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (budget : spend S ≤ 14)
    {B C D : Line} (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (hole : HasHole X (S \ {B,C,D})) : Reservation X S := by
  have bcNe := distinct_of_disjoint (g.length B hB) bc
  have bdNe := distinct_of_disjoint (g.length B hB) bd
  have cdNe := distinct_of_disjoint (g.length C hC) cd
  have sub : ({B,C,D} : Fam) ⊆ S :=
    insert_subset hB (insert_subset hC (singleton_subset_iff.mpr hD))
  have apart : Apart ({B,C,D} : Fam) := by
    apply apart_insert (apart_pair cd)
    intro L hL
    rcases (show L = C ∨ L = D by simpa using hL) with rfl | rfl
    · exact bc
    · exact bd
  exact finish_three g seven inside budget sub apart (by simp [bcNe,bdNe,cdNe]) hole

private theorem reserve_pairs_leaf {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (budget : spend S ≤ 14) (pairs : ∀ L ∈ S, L.card = 2)
    {x : P} (hx : x ∈ X) {B : Line} (hB : B ∈ S) (hxB : x ∈ B)
    (chosen : ∀ L ∈ S, x ∈ L → L = B) : Reservation X S := by
  by_cases some : ∃ C ∈ S, Disjoint B C
  · obtain ⟨C,hC,dis⟩ := some
    let Z : Fam := {B,C}
    have hole : HasHole X (S \ Z) :=
      hole_of_removal hx (fun L hL hxL => (chosen L hL hxL).symm ▸ (show B ∈ Z by simp [Z]))
    rcases after_two g seven inside budget hB hC dis hole with cap | five
    · exact ⟨Z,insert_subset hB (singleton_subset_iff.mpr hC),apart_pair dis,cap⟩
    · have missing : ∀ L ∈ S \ Z, x ∉ L := by
        intro L hl hxL
        obtain ⟨hL,hZ⟩ := mem_sdiff.mp hl
        exact hZ ((chosen L hL hxL).symm ▸ (show B ∈ Z by simp [Z]))
      obtain ⟨U,hU,V,hV,bu,bv,uv⟩ := add_to_five five (pairs B hB) hxB missing
      have newHole : HasHole X (S \ {B,U,V}) :=
        hole_of_removal hx (fun L hL hxL => (chosen L hL hxL).symm ▸
          (show B ∈ ({B,U,V} : Fam) by simp))
      exact reserve_three_pairs g seven inside budget hB (mem_sdiff.mp hU).1
        (mem_sdiff.mp hV).1 bu bv uv newHole
  · exact reserve_leaf_star g seven hx hB (pairs B hB) hxB chosen
      (fun L hL dis => some ⟨L,hL,dis⟩)

private theorem reserve_pairs_isolated {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (full : spend S = 14) (pairs : ∀ L ∈ S, L.card = 2)
    {x : P} (hx : x ∈ X) (iso : ¬ (star S x).Nonempty) : Reservation X S := by
  have sCard : S.card = 7 := by have := spend_pairs pairs; omega
  have absent (L) (hL : L ∈ S) : x ∉ L :=
    fun hxL => iso ⟨L,mem_filter.mpr ⟨hL,hxL⟩⟩
  have hole (Z : Fam) : HasHole X (S \ Z) :=
    hole_of_removal hx (fun L hL hxL => (absent L hL hxL).elim)
  have six : (X.erase x).card = 6 := by rw [card_erase_of_mem hx,seven]
  have rest (L) (hL : L ∈ S) : L ⊆ X.erase x := by
    intro p hp
    exact mem_erase.mpr ⟨fun eq => absent L hL (eq ▸ hp),inside L hL hp⟩
  obtain ⟨B,hB,C,hC,dis⟩ := disjoint_on_six six sCard rest pairs
  let Z : Fam := {B,C}
  let R := S \ Z
  rcases after_two g seven inside full.le hB hC dis (hole Z) with cap | five
  · exact ⟨Z,insert_subset hB (singleton_subset_iff.mpr hC),apart_pair dis,cap⟩
  · obtain ⟨Y,ysub,yCard,rCard,within,degree⟩ := five
    have oldFive : FiveCase X R := ⟨Y,ysub,yCard,rCard,within,degree⟩
    by_cases protruding : ∃ E ∈ Z, ¬ E ⊆ Y
    · obtain ⟨E,hE,outer⟩ := protruding
      have eS : E ∈ S :=
        (insert_subset hB (singleton_subset_iff.mpr hC) : Z ⊆ S) hE
      obtain ⟨v,hv,notY⟩ : ∃ v ∈ E, v ∉ Y := by
        by_contra! h
        exact outer h
      have missing (L) (hL : L ∈ R) : v ∉ L := fun hvL => notY ((within L hL).1 hvL)
      obtain ⟨U,hU,V,hV,eu,ev,uv⟩ := add_to_five oldFive (pairs E eS) hv missing
      exact reserve_three_pairs g seven inside full.le eS (mem_sdiff.mp hU).1
        (mem_sdiff.mp hV).1 eu ev uv (hole _)
    · have all : ∀ E ∈ Z, E ⊆ Y := by
        intro E hE
        by_contra h
        exact protruding ⟨E,hE,h⟩
      have bZ : B ∈ Z := by simp [Z]
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card by have := pairs B hB; omega)
      have uy := all B bZ hu
      obtain ⟨U,hU,V,hV,uv,uU,uV⟩ := five_avoid oldFive u
      let T : Fam := {U,V}
      have uS := (mem_sdiff.mp hU).1
      have vS := (mem_sdiff.mp hV).1
      have tsub : T ⊆ S := insert_subset uS (singleton_subset_iff.mpr vS)
      have ne := distinct_of_disjoint (g.length U uS) uv
      have szT : T.card = 2 := by simp [T,ne]
      have tlow := spend_ge g tsub
      have split := spend_sdiff tsub
      have noTake (L : Line) (huL : u ∈ L) : L ∉ T := by
        intro h
        rcases (show L = U ∨ L = V by simpa [T] using h) with rfl | rfl
        · exact uU huL
        · exact uV huL
      have preserved : insert B (star R u) ⊆ star (S \ T) u := by
        intro L hL
        rcases mem_insert.mp hL with eq | start
        · subst L
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hB,noTake B hu⟩,hu⟩
        · obtain ⟨hR,huL⟩ := mem_filter.mp start
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hR).1,noTake L huL⟩,huL⟩
      have notOld : B ∉ star R u := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 bZ
      have high := card_le_card preserved
      rw [card_insert_of_notMem notOld,degree u uy] at high
      refine finish g seven inside tsub (apart_pair uv) (hole T) (by omega) ?_
      intro bad
      have low := five_degree_le bad u
      omega

/-- All sparse pair configurations of weight fourteen admit a valid reservation. -/
theorem reserve_pairs {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (full : spend S = 14) (pairs : ∀ L ∈ S, L.card = 2)
    (sparse : ∃ x ∈ X, (star S x).card ≤ 1) : Reservation X S := by
  obtain ⟨x,hx,deg⟩ := sparse
  by_cases leaf : (star S x).Nonempty
  · obtain ⟨B,hB⟩ := leaf
    obtain ⟨sub,meet⟩ := mem_filter.mp hB
    exact reserve_pairs_leaf g seven inside full.le pairs hx sub meet
      (fun L hL hxL => card_le_one.mp deg L (mem_filter.mpr ⟨hL,hxL⟩) B hB)
  · exact reserve_pairs_isolated g seven inside full pairs hx leaf

/-- The capped reservation for a sparse ordinary configuration, including weight fourteen. -/
theorem reserve_sparse {X : Line} {F : Fam} (g : Good X F) (seven : X.card = 7)
    (budget : spend (ordinary X F) ≤ 14)
    (sparse : ∃ x ∈ X, (star (ordinary X F) x).card ≤ 1) :
    Reservation X (ordinary X F) := by
  let S := ordinary X F
  by_cases low : spend S ≤ 13
  · obtain ⟨Z,sub,apart,lim⟩ := Six.reserve g seven low
    rw [ordinary_sdiff] at lim
    exact ⟨Z,sub,apart,lim⟩
  have full : spend S = 14 := by change spend S ≤ 14 at budget; omega
  have inside (L) (hL : L ∈ S) : L ⊆ X := (mem_filter.mp hL).2
  have gS : Good X S := restrict_good g (filter_subset _ _)
  by_cases long : ∃ L ∈ S, 3 ≤ L.card
  · exact reserve_mixed gS seven inside full.le sparse long
  have pairs (L) (hL : L ∈ S) : L.card = 2 := by
    have least := gS.length L hL
    by_contra h
    exact long ⟨L,hL,by omega⟩
  exact reserve_pairs gS seven inside full pairs sparse

/-- Every complete 36-line family with a six-point line and an outside point
on at most one ordinary line is thirteen-colourable. -/
theorem color36_sparse (F : Fam) (A : Line) (member : A ∈ F) (anchor : A.card = 6)
    (number : F.card = 36) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : P, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (sparse : ∃ x ∈ univ \ A, (star (ordinary (univ \ A) (F.erase A)) x).card ≤ 1) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨seven,good,weightBound,_⟩ := SixRepair.exact36_split F A member anchor number length linear complete
  exact color_with_reservation F A seven good (reserve_sparse good seven weightBound sparse)

#check @color36_sparse
end SixCaps
