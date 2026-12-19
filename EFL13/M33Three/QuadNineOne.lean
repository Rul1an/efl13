module
public import EFL13.M33Three.QuadNineOneColumn
public import EFL13.M33Three.QuadNineFlex
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line} {R : Point → Board} {c : Line → Fin 13}
theorem PartialRows.one (q : PartialRows F L c R) (g : Space F) (hL : L ∈ F)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N)
    (w : Point → ℕ) (z : Point)
    (left : ∀ e ∈ rest F L R, BKW.degL (rest F L R) e.1 ≤ 3)
    (right : ∀ e ∈ rest F L R, BKW.degR (rest F L R) e.2 ≤ w e.2)
    (width : ∀ e ∈ rest F L R, 3 ≤ w e.2 ∨ (e.2 = z ∧ w e.2 = 2))
    (cap : ∀ e ∈ rest F L R, w e.2 ≤ (flexible F L c R e).card) : Colorable F := by
  classical
  obtain ⟨b,good,bip⟩ := BKW.oneColumn (rest F L R) (flexible F L c R) w z left right width cap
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


def SingleCross (F : Finset Line) (L : Line) (z : Point) :=
  ∀ x, deg (outer F L) x ≤ 1 ∨ (x = z ∧ deg (outer F L) x = 2 ∧ 2 ≤ deg (Anc F L) x)

theorem Quad.one (S : Quad F L) (q : PartialRows F L c R) {z : Point}
    (crossing : SingleCross F L z)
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
    rcases crossing e.2 with h|⟨eq,h,_⟩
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
  have want : e.2 ∈ wants F L := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,by rcases small with le|⟨_,_,le⟩ <;> omega⟩,by omega⟩
  obtain ⟨a,ma,mk⟩ := cut _ want
  have strict : BKW.degR (rest F L R) e.2 < BKW.degR (E F L) e.2 := by
    apply card_lt_card
    refine ⟨sub,?_⟩
    intro inc
    have mem : (a,e.2) ∈ rest F L R := (mem_filter.mp (inc (mem_filter.mpr ⟨ma,rfl⟩))).1
    exact (mem_filter.mp mem).2 mk
  omega



end EFL13M33Three.QuadNine
