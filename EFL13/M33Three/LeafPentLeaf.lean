module
public import EFL13.M33Three.LeafPentStock
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

theorem coveredSingle (lin : Linear Q) (cov : Covers Q) (sz : ∀ T ∈ Q, 2 ≤ T.card)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (w : 4 ≤ (weak Q).card) (h : 5 ≤ (high Q).card) (bal : balanced Q) : Colorable Q := by
  obtain ⟨b,ok,bound⟩ := bal
  obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (atPt (tri Q) p).card by change 0 < degree Q p; omega)
  obtain ⟨u,pu⟩ := mem_filter.mp hU
  obtain ⟨B,hB,g,wide⟩ := (stockSeven one w h u pu).pick one bound
  have sub : B ⊆ Uᶜ := fun _ v => mem_compl.mpr (mem_sdiff.mp (hB v)).2
  have edges := stockEdges lin cov cap one u pu sub
  obtain ⟨f,valid⟩ := paintTray g one wide ok edges
  exact relayTray lin cov sz cap one low (by omega) (fun m => mem_compl.mp (sub m) pu) g edges valid

theorem single (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (w : 4 ≤ (weak Q).card) (h : 5 ≤ (high Q).card) (bal : balanced Q) : Colorable Q := by
  have same : tri (completion Q) = tri Q := by
    ext L
    constructor
    · intro a
      obtain ⟨m,l⟩ := mem_filter.mp a
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro a
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp a).1,(mem_filter.mp a).2⟩
  have limit (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with a|a
    · exact cap _ a
    rw [(mem_missing.mp a).1]
    decide
  have deg (x) : degree (completion Q) x = degree Q x := by unfold degree; rw [same]
  apply of_completion
  apply coveredSingle (linear_completion lin) (covers_completion Q) (length_completion sz) limit
    ((deg p).trans one) (fun x n => (low x n).trans (deg x).ge)
  · simpa only [weak,deg] using w
  · simpa only [high,deg] using h
  simpa only [balanced,zoneOf,groupOf,same] using bal

theorem oneCentre (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (dx : degree Q x = 5) (low : ∀ p, p ≠ x → degree Q p ≤ 3) :
    Colorable Q := by
  by_contra no
  obtain ⟨⟨z,row⟩,bal⟩ := uniqueLeft lin sz cap t dx low no
  apply no
  rcases row with ⟨l,w,h⟩|⟨l,w,_⟩
  · obtain ⟨p,eq⟩ := card_eq_one.mp l
    have m : p ∈ univ.filter (fun x => degree Q x = 1) := by rw [eq]; simp
    apply single lin sz cap (mem_filter.mp m).2 _ ((show 4 ≤ 6 by decide).trans w.ge) h.ge bal
    intro y ne
    have n : degree Q y ≠ 1 := by
      intro e
      have q : y ∈ univ.filter (fun x => degree Q x = 1) := mem_filter.mpr ⟨mem_univ _,e⟩
      rw [eq] at q
      exact ne (mem_singleton.mp q)
    have := noneOfCount z y
    omega
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp l
  have ma : a ∈ univ.filter (fun x => degree Q x = 1) := by rw [eq]; simp
  have mb : b ∈ univ.filter (fun x => degree Q x = 1) := by rw [eq]; simp
  obtain ⟨c,ok,_⟩ := bal
  apply Duo.sixLow (J:=weak Q) lin sz cap ab (mem_filter.mp ma).2 (mem_filter.mp mb).2 w
    (fun _ m => (mem_filter.mp m).2) _ ⟨c,ok⟩
  intro y m
  simp only [mem_insert,not_or] at m
  have n : degree Q y ≠ 1 := by
    intro e
    have q : y ∈ univ.filter (fun x => degree Q x = 1) := mem_filter.mpr ⟨mem_univ _,e⟩
    rw [eq] at q
    exact m.2.1 (mem_singleton.mp ((mem_insert.mp q).resolve_left m.1))
  have n2 : degree Q y ≠ 2 := fun e => m.2.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have := noneOfCount z y
  omega

end Pent
end EFL13M33Three.Outside.Regular.Leaf
