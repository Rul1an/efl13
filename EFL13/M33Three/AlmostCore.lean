module
public import EFL13.M33Three.RegularGreedy
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry Finset
variable {Q S : Family} {h x : Fin 13}
structure Almost (Q : Family) (x h : Fin 13) : Prop where
  low : degree Q x = 2
  high : degree Q h = 4
  rest : ∀ p, p ≠ x → p ≠ h → degree Q p = 3

theorem support_size (lin : Linear Q) (p : Fin 13) (pos : 0 < degree Q p) :
    (support Q p).card = 2 * degree Q p + 1 := by
  let S := (tri Q).filter (p ∈ ·)
  have sn : S.card = degree Q p := rfl
  have size (L) (h : L ∈ S) : (L.erase p).card = 2 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp h
    rw [card_erase_of_mem pl,(mem_filter.mp lt).2]
  have dis (L) (h : L ∈ S) (M) (j : M ∈ S) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have eq : (support Q p).erase p = S.biUnion (fun L => L.erase p) := by
    ext x; simp only [support,S,mem_erase,mem_biUnion,id_eq]; grind
  have pin : p ∈ support Q p := mem_biUnion.mpr ⟨Z,hz,(mem_filter.mp hz).2⟩
  have same := congrArg Finset.card eq
  rw [card_erase_of_mem pin,card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,sn] at same
  have := card_pos.mpr (show (support Q p).Nonempty from ⟨p,pin⟩)
  omega

theorem Almost.diff (a : Almost Q x h) : x ≠ h := by
  intro e
  have := a.low
  rw [e,a.high] at this
  contradiction

theorem Almost.cap (a : Almost Q x h) (p : Fin 13) (ne : p ≠ h) : degree Q p ≤ 3 := by
  by_cases e : p = x
  · rw [e,a.low]; decide
  exact (a.rest p e ne).le

theorem separated (lin : Linear Q) (a : Almost Q x h)
    (sub : S ⊆ tri Q) (non : S.Nonempty)
    (full : ∀ p ∈ S.biUnion id, p ≠ h → (S.filter (p ∈ ·)).card ≥ 3) : False := by
  let A := (S.biUnion id).erase h
  let B := Aᶜ
  have active {p} (hp : p ∈ A) :
      degree Q p = 3 ∧ ∀ T ∈ tri Q, p ∈ T → T ∈ S := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    have le := full p mem ne
    have incl : S.filter (p ∈ ·) ⊆ (tri Q).filter (p ∈ ·) := filter_subset_filter _ sub
    have eq := eq_of_subset_of_card_le incl ((a.cap p ne).trans le)
    rw [eq] at le
    exact ⟨le_antisymm (a.cap p ne) le,fun T ht pt =>
      (mem_filter.mp (show T ∈ S.filter (p ∈ ·) by rw [eq]; exact mem_filter.mpr ⟨ht,pt⟩)).1⟩
  have xb : x ∈ B := mem_compl.mpr (fun hx => by have := (active hx).1; rw [a.low] at this; contradiction)
  obtain ⟨T,ht⟩ := non
  have ct := (mem_filter.mp (sub ht)).2
  obtain ⟨p,pt,ph⟩ := exists_mem_notMem_of_card_lt_card
    (show ({h} : Line).card < T.card by simp [ct])
  have pa : p ∈ A := mem_erase.mpr ⟨by simpa using ph,mem_biUnion.mpr ⟨T,ht,pt⟩⟩
  obtain ⟨dp,cl⟩ := active pa
  have incl : support Q p ⊆ insert h A := by
    intro y hy
    obtain ⟨U,hu,yu⟩ := mem_biUnion.mp hy
    obtain ⟨uq,pu⟩ := mem_filter.mp hu
    by_cases ne : y = h
    · exact mem_insert.mpr (.inl ne)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨ne,mem_biUnion.mpr ⟨U,cl U uq pu,yu⟩⟩))
  have small : B.card ≤ 7 := by
    have le := (card_le_card incl).trans (card_insert_le _ _)
    rw [support_size lin p (by omega),dp] at le
    rw [show B = Aᶜ from rfl,card_compl,Fintype.card_fin]; omega
  have within (y) (yb : y ∈ B) (yh : y ≠ h) : support Q y ⊆ B := by
    intro z hz
    obtain ⟨U,hu,zu⟩ := mem_biUnion.mp hz
    obtain ⟨uq,yu⟩ := mem_filter.mp hu
    exact mem_compl.mpr fun za => mem_compl.mp yb (mem_erase.mpr
      ⟨yh,mem_biUnion.mpr ⟨U,(active za).2 U uq zu,yu⟩⟩)
  have incl' : B ⊆ insert h (support Q x) := by
    intro y yb
    by_cases yh : y = h
    · exact mem_insert.mpr (.inl yh)
    apply mem_insert.mpr
    right
    by_cases yx : y = x
    · subst y
      obtain ⟨U,hu⟩ := card_pos.mp (show 0 < ((tri Q).filter (x ∈ ·)).card from
        show 0 < degree Q x by rw [a.low]; decide)
      exact mem_biUnion.mpr ⟨U,hu,(mem_filter.mp hu).2⟩
    have dy := a.rest y yx yh
    have eq := eq_of_subset_of_card_le (within y yb yh)
      (by rw [support_size lin y (by omega),dy]; exact small)
    obtain ⟨U,hu,xu⟩ := mem_biUnion.mp (show x ∈ support Q y by rw [eq]; exact xb)
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨(mem_filter.mp hu).1,xu⟩,(mem_filter.mp hu).2⟩
  have upper := (card_le_card incl').trans (card_insert_le _ _)
  rw [support_size lin x (by rw [a.low]; decide),a.low] at upper
  have lower := card_le_card (within x xb a.diff)
  rw [support_size lin x (by rw [a.low]; decide),a.low] at lower
  obtain ⟨y,yb,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,h} : Line).card < B.card by have := card_insert_le x ({h} : Line); simp only [card_singleton] at this; omega)
  simp only [mem_insert,mem_singleton,not_or] at ne
  have dy := a.rest y ne.1 ne.2
  have big := card_le_card (within y yb ne.2)
  rw [support_size lin y (by omega),dy] at big
  omega
end EFL13M33Three.Outside.Regular
