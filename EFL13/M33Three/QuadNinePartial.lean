module
public import EFL13.M33Three.QuadNineCriterion
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L : Line} {c : Line → Fin 13} {R : Point → Board}
structure PartialRows (F : Finset Line) (L : Line) (c : Line → Fin 13) (R : Point → Board) : Prop where
  valid : ∀ a ∈ L, ∀ z ∈ R a, (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L c a ∪ cols F L c z.1
  points : ∀ a ∈ L, Set.InjOn Prod.fst (↑(R a) : Set Cell)
  shades : ∀ a ∈ L, Set.InjOn Prod.snd (↑(R a) : Set Cell)
  separate : ∀ a ∈ L, ∀ b ∈ L, ∀ z ∈ R a, z ∈ R b → a = b

def avail4 (F : Finset Line) (L : Line) (c : Line → Fin 13) (e : Point × Point) :=
  univ.filter (fun i : Fin 4 => high i ∉ cols F L c e.1 ∪ cols F L c e.2)

def Residual (F : Finset Line) (L : Line) (c : Line → Fin 13) (R : Point → Board) :=
  ∀ e ∈ rest F L R, max (BKW.degL (rest F L R) e.1) (BKW.degR (rest F L R) e.2) ≤
    (avail4 F L c e).card

theorem PartialRows.finish (q : PartialRows F L c R) (g : Space F) (hL : L ∈ F)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N)
    (cap : Residual F L c R) : Colorable F := by
  classical
  obtain ⟨b,hb,bip⟩ := BKW.list_edge_colouring (rest F L R) (avail4 F L c) cap
  let col (e : Point × Point) :=
    if h : marked R e then low h.choose else high (b e)
  apply Vacancy.finish g hL c proper col
  · intro e he
    have ha := (mem_E.mp (show (e.1,e.2) ∈ E F L from he)).1
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    unfold col
    split
    · next h => exact (q.valid _ ha _ h.choose_spec).2
    · next hn =>
        exact (mem_filter.mp (hb _ (mem_filter.mpr ⟨he,hn⟩))).2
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
    · exact (by decide +kernel : ∀ i j, low i ≠ high j) _ _
    · exact ((by decide +kernel : ∀ i j, low i ≠ high j) _ _).symm
    · intro eq
      exact bip _ (mem_filter.mpr ⟨he,h⟩) _ (mem_filter.mpr ⟨hd,k⟩) ne touch
        (Fin.ext (Nat.add_left_cancel (show 9+(b e).val = 9+(b d).val from congrArg (fun z : Fin 13 => z.val) eq)))


def Room (F : Finset Line) (L : Line) (T : Finset Line) (R : Point → Board) :=
  ∀ e ∈ rest F L R, max (BKW.degL (rest F L R) e.1) (BKW.degR (rest F L R) e.2)
    + (thru T e.2).card ≤ 4

theorem PartialRows.complete (q : PartialRows F L c R) (g : Space F) (hL : L ∈ F)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N)
    {T : Finset Line} (sub : T ⊆ Out F L)
    (only : ∀ M ∈ Hp F L, ∀ i, c M = high i → M ∈ T)
    (cap : Room F L T R) : Colorable F := by
  apply q.finish g hL proper
  intro e he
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
  have bound := cap e he
  unfold B at size
  omega

end EFL13M33Three.QuadNine
