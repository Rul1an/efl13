module
public import EFL13.M33Three.QuadNineDozen
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line} {R : Point → Board} {c : Line → Fin 13}
def flexible (F : Finset Line) (L : Line) (c : Line → Fin 13) (R : Point → Board) (e : Point × Point) :=
  univ.filter (fun v => v ∉ cols F L c e.1 ∪ cols F L c e.2 ∧
    ∀ d ∈ E F L, (d.1=e.1 ∨ d.2=e.2) → ∀ i : Shade, (d.2,i) ∈ R d.1 → low i ≠ v)

theorem PartialRows.flex (q : PartialRows F L c R) (g : Space F) (hL : L ∈ F)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N)
    (cap : ∀ e ∈ rest F L R, max (BKW.degL (rest F L R) e.1) (BKW.degR (rest F L R) e.2) ≤ (flexible F L c R e).card) : Colorable F := by
  classical
  obtain ⟨b,good,bip⟩ := BKW.list_edge_colouring (rest F L R) (flexible F L c R) cap
  let col (e : Point × Point) :=
    if h : marked R e then low h.choose else b e
  apply Vacancy.finish g hL c proper col
  · intro e he
    have ha := (mem_E.mp (show (e.1,e.2) ∈ E F L from he)).1
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    unfold col
    split
    · next h => exact (q.valid _ ha _ h.choose_spec).2
    · next hn =>
        exact (mem_filter.mp (good _ (mem_filter.mpr ⟨he,hn⟩))).2.1
  · intro e he d hd ne touch
    have ha := (mem_E.mp (show (e.1,e.2) ∈ E F L from he)).1
    have hb := (mem_E.mp (show (d.1,d.2) ∈ E F L from hd)).1
    unfold col
    split_ifs with h k k
    · intro eq
      have same : h.choose = k.choose := Fin.ext (congrArg (fun z : Fin 13 => z.val) eq)
      apply ne
      rcases touch with t | t
      · have m : (d.2,k.choose) ∈ R e.1 := by rw [t];exact k.choose_spec
        have p := q.shades _ ha h.choose_spec m same
        exact Prod.ext t (Prod.mk.inj p).1
      · have m : (e.2,h.choose) ∈ R d.1 := by rw [same,t];exact k.choose_spec
        exact Prod.ext (q.separate _ ha _ hb _ h.choose_spec m) t
    · intro same
      exact (mem_filter.mp (good d (mem_filter.mpr ⟨hd,k⟩))).2.2 _ he touch _ h.choose_spec same
    · intro same
      exact (mem_filter.mp (good e (mem_filter.mpr ⟨he,h⟩))).2.2 _ hd
        (touch.imp Eq.symm Eq.symm) _ k.choose_spec same.symm
    · exact bip _ (mem_filter.mpr ⟨he,h⟩) _ (mem_filter.mpr ⟨hd,k⟩) ne touch

theorem flexHigh {T : Finset Line} (sub : T ⊆ Out F L)
    (only : ∀ M ∈ Hp F L, ∀ i, c M = high i → M ∈ T)
    (e) (he : e ∈ rest F L R) :
    4 ≤ (flexible F L c R e).card + (thru T e.2).card := by
  have on := (mem_E.mp (show (e.1,e.2) ∈ E F L from (mem_filter.mp he).1)).1
  let B := (univ : Finset (Fin 4)) \ avail4 F L c e
  have size : B.card ≤ (thru T e.2).card := by
    apply countVia _ _ (fun i M => c M = high i)
    · intro i hi
      have hit : high i ∈ cols F L c e.1 ∪ cols F L c e.2 := by
        by_contra no
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
      rcases mem_union.mp hit with left|right
      · obtain ⟨M,mem,eq⟩ := mem_image.mp left
        obtain ⟨m,x⟩ := mem_thru.mp mem
        exact False.elim (disjoint_left.mp (mem_filter.mp (sub (only M m i eq))).2 x on)
      · obtain ⟨M,mem,eq⟩ := mem_image.mp right
        obtain ⟨m,x⟩ := mem_thru.mp mem
        exact ⟨M,mem_thru.mpr ⟨only M m i eq,x⟩,eq⟩
    · exact fun _ _ _ _ _ _ i j => high_inj (i.symm.trans j)
  have diff := card_sdiff_add_card_eq_card (subset_univ (avail4 F L c e))
  rw [card_univ,Fintype.card_fin] at diff
  have incl : (avail4 F L c e).image high ⊆ flexible F L c R e := by
    intro v h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2,fun _ _ _ j _ =>
      (by decide +kernel : ∀ b k, low b ≠ high k) j i⟩
  have le := card_le_card incl
  rw [card_image_of_injective _ high_inj] at le
  unfold B at size
  omega

theorem Quad.flexFull (S : Quad F L) (c : Line → Fin 13)
    (e) (m : e ∈ E F L)
    (free : ∀ d ∈ E F L, (d.1=e.1 ∨ d.2=e.2) → ¬marked R d) :
    4 + deg (outer F L) e.2 ≤ (flexible F L c R e).card + r F L e.1 := by
  obtain ⟨ha,hx,_⟩ := mem_E.mp (show (e.1,e.2) ∈ E F L from m)
  have incl : univ \ (cols F L c e.1 ∪ cols F L c e.2) ⊆ flexible F L c R e := by
    intro v h
    exact mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp h).2,
      fun d hd hit i v _ => free d hd hit ⟨i,v⟩⟩
  have low := card_le_card incl
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at low
  have le := card_union_le (cols F L c e.1) (cols F L c e.2)
  have l := cols_left (F:=F) c ha
  have j := S.degree e.2 (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  have right : (cols F L c e.2).card ≤ deg (Vacancy.core F L) e.2 := by
    apply card_image_le.trans
    apply card_le_card
    intro N n
    obtain ⟨v,x⟩ := mem_thru.mp n
    apply mem_thru.mpr
    refine ⟨?_,x⟩
    rcases hp_cases v with eq|a|o
    · exact (hx (eq ▸ x)).elim
    · exact mem_union_left _ a
    · exact mem_union_right _ o
  omega

end EFL13M33Three.QuadNine
