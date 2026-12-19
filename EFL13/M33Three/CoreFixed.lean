module
public import EFL13.M33Three.CorePalette
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {S K R : Family} {L W A : Line} {c : Line → Fin 6}

theorem Fixed.many (f : Fixed R L) (ok : Paint R c) : 5 ≤ ((touch R L).image c).card := by
  have inc : (univ : Finset (Fin 6)).erase (c L) ⊆ (touch R L).image c :=
    fun z hz => f c ok z (mem_erase.mp hz).1
  have := card_le_card inc
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at this
  exact this

theorem Fixed.all (f : Fixed R L) (ok : Paint R c) (rl : L ∈ R) :
    (R.image c).card = 6 := by
  have eq : R.image c = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z = c L
    · exact mem_image.mpr ⟨L,rl,h.symm⟩
    obtain ⟨Y,y,w⟩ := mem_image.mp (f _ ok _ h)
    exact mem_image.mpr ⟨Y,(adjacent_data y).2,w⟩
  rw [eq,card_univ,Fintype.card_fin]

theorem Fixed.neighbour (f : Fixed R L) (ok : Paint R c) (rl : L ∈ R)
    (low : (touch R L).card ≤ 5) (w : W ∈ touch R L) : 5 ≤ (touch R W).card := by
  have eq := Nat.le_antisymm (card_image_le (s:=touch R L) (f:=c)) (low.trans (f.many ok))
  have inj := card_image_iff.mp eq
  by_contra! h
  obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (c W) ((touch R W).image c)).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]
      have := card_insert_le (c W) ((touch R W).image c)
      have := card_image_le (s:=touch R W) (f:=c)
      omega)
  have miss : c W ≠ z := fun e => fresh (mem_insert.mpr (.inl e.symm))
  have ok' := put_back (A:=W) (paint_sub (erase_subset _ _) ok) z (fun h => fresh (mem_insert_of_mem h))
  have wl := (adjacent_data w).1
  have ne : c W ≠ c L := (ok L rl W (adjacent_data w).2 wl.symm (mem_filter.mp w).2).symm
  obtain ⟨T,ht,same⟩ := mem_image.mp (f _ ok' (c W) (by simpa [changeAt,wl.symm] using ne))
  by_cases tw : T = W
  · subst T; exact miss (by simpa [changeAt] using same.symm)
  exact tw (inj ht w (by simpa [changeAt,tw] using same))

theorem Block.count (b : Block S K) (five : K.card = 5) (a : A ∈ K) :
    (extNbr S K A).card = 2 := by
  have inc : K.erase A ⊆ touch S A := fun X hx =>
    b.clique A a X (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  have eq : extNbr S K A = touch S A \ K.erase A := by
    ext L
    simp only [extNbr,mem_sdiff,mem_erase]
    have n : L ∈ touch S A → L ≠ A := fun h => (adjacent_data h).1
    tauto
  rw [eq,card_sdiff_of_subset inc,(b.low A a).2,card_erase_of_mem a,five]

theorem Block.remaining (b : Block S K) (a : A ∈ K) (l : L ∈ extNbr S K A) :
    L ∈ S \ K ∧ A ∈ touch S L := by
  obtain ⟨al,n⟩ := mem_sdiff.mp l
  exact ⟨mem_sdiff.mpr ⟨(adjacent_data al).2,n⟩,adjacent_sym (b.low A a).1 al⟩

theorem critical_shortage (crit : Critical S) (b : Block S K) (five : K.card = 5)
    (size : (S \ K).card = 8) (ok : Paint (S \ K) c)
    {B E : Line} (a : A ∈ K) (d : B ∈ K) (e : E ∈ K)
    (ab : Disjoint (extNbr S K A) (extNbr S K B))
    (ae : Disjoint (extNbr S K A) (extNbr S K E))
    (be : Disjoint (extNbr S K B) (extNbr S K E)) : False := by
  let U := extNbr S K A ∪ extNbr S K B ∪ extNbr S K E
  have sz : U.card = 6 := by
    rw [show U = _ from rfl,card_union_of_disjoint (disjoint_union_left.mpr ⟨ae,be⟩),card_union_of_disjoint ab,
      b.count five a,b.count five d,b.count five e]
  have sub : U ⊆ S \ K := union_subset
    (union_subset (fun _ h => (b.remaining a h).1) (fun _ h => (b.remaining d h).1))
    (fun _ h => (b.remaining e h).1)
  have cols : U.image c ⊆ (extNbr S K A).image c := by
    intro z hz
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with u|u
      · exact mem_image_of_mem _ u
      exact crit.palette b ok d a u
    exact crit.palette b ok e a h
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < (extNbr S K A).card by rw [b.count five a]; decide)
  have fix := crit.fix b a d hx (disjoint_left.mp ab hx)
  have full := fix.all ok (b.remaining a hx).1
  have le := (card_le_card cols).trans card_image_le
  rw [b.count five a] at le
  have up := card_union_le (((S \ K) \ U).image c) (U.image c)
  rw [← image_union,sdiff_union_of_subset sub,full] at up
  have bd := card_image_le (s:=(S \ K) \ U) (f:=c)
  rw [card_sdiff_of_subset sub,size,sz] at bd
  omega
end EFL13M33Three.Outside.Regular
