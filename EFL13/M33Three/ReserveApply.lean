module
public import EFL13.M33Three.ReserveStart
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

def Demand (Q : Family) (T : Line) := T.filter (fun p => degree Q p = 3)
def Supply (Q : Family) (T : Line) (p : Fin 13) :=
    ∃ w, degree Q w = 3 ∧ w ∉ T ∧ ({p,w} : Line) ∈ pairs Q

structure Route (Q : Family) (T : Line) (f : Fin 13 → Fin 13) : Prop where
  good : ∀ p ∈ Demand Q T, degree Q (f p) = 3 ∧ f p ∉ T ∧ ({p,f p} : Line) ∈ pairs Q
  inj : Set.InjOn f ↑(Demand Q T)

theorem assign (t : T ∈ tri Q) (a : Base Q T A) {f} (r : Route Q T f)
    (D : Line) (sub : D ⊆ Demand Q T) :
    Six (A ∪ D.image (fun p => ({p,f p} : Line))) := by
  induction D using Finset.induction_on with
  | empty => simpa using a.ok
  | @insert p D pd ih =>
    have sp := sub (mem_insert_self _ _)
    obtain ⟨pt,d⟩ := mem_filter.mp sp
    have old : D ⊆ Demand Q T := (subset_insert _ _).trans sub
    have ok := ih old
    have hd := r.good p sp
    let B := A ∪ D.image (fun q => ({q,f q} : Line))
    have no (u : Fin 13) (out : u ∉ D) (notf : ∀ q ∈ D, u ≠ f q) :
        atPt B u ⊆ atPt A u := by
      intro L hl
      obtain ⟨lb,ul⟩ := mem_filter.mp hl
      refine mem_filter.mpr ⟨?_,ul⟩
      rcases mem_union.mp lb with ha|im
      · exact ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp im
      rw [mem_insert,mem_singleton] at ul
      exact False.elim (ul.elim (fun e => out (e.symm ▸ hq)) (notf q hq))
    have x := no p pd (fun q hq e => (r.good q (old hq)).2.1 (e ▸ pt))
    have y := no (f p) (fun h => hd.2.1 (mem_filter.mp (old h)).1)
      (fun q hq e => pd (r.inj sp (old hq) e ▸ hq))
    have left := (card_le_card x).trans (a.less t p pt d)
    have right := (card_le_card y).trans (a.bound (f p) hd.1.ge)
    rw [image_insert,union_insert]
    exact add_pair ok (by change (atPt B p).card + (atPt B (f p)).card < 6; rw [hd.1] at right; omega)

theorem restore (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (b : Balanced Q) (t : T ∈ tri Q) (clean : Clean Q T) (link : Linked Q)
    (ok : Six ((tri Q).erase T)) {f} (r : Route Q T f) : Colorable Q := by
  obtain ⟨A,a⟩ := start b clean link ok
  let B := A ∪ (Demand Q T).image (fun p => ({p,f p} : Line))
  have sub : A ⊆ B := subset_union_left
  apply finish sz cap (assign t a r _ Subset.rfl) (a.sub.trans sub)
  · intro p
    have l := b.lower p
    have bd := save (A:=B) lin b p
    by_cases ep : degree Q p = 2
    · have h := (a.spare _ (mem_filter.mpr ⟨mem_univ _,ep⟩)).trans
        (card_le_card (filter_subset_filter _ (inter_subset_inter (Subset.refl (pairs Q)) sub)))
      change 2 ≤ (atPt (pairs Q ∩ B) p).card at h
      change (atPt (pairs Q \ B) p).card ≤ 6
      omega
    change (atPt (pairs Q \ B) p).card ≤ 6
    omega
  intro p pt
  have l := clean p pt
  have bd := save (A:=B) lin b p
  change (atPt (pairs Q \ B) p).card ≤ 5
  by_cases ep : degree Q p = 3
  · have h : p ∈ Demand Q T := mem_filter.mpr ⟨pt,ep⟩
    have hb : ({p,f p} : Line) ∈ B := mem_union_right _ (mem_image_of_mem _ h)
    have ho := card_pos.mpr (show (atPt (pairs Q ∩ B) p).Nonempty from
      ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨(r.good _ h).2.2,hb⟩,by simp⟩⟩)
    omega
  omega
end EFL13M33Three.Outside.Regular.Reserve
