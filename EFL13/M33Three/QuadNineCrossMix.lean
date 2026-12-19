module
public import EFL13.M33Three.QuadNineCrossFix
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

theorem Order4.mixMark (T : Order4 F L) (S : Quad F L)
    {z : Point} (crossing : ∀ x, deg (outer F L) x ≤ 1 ∨ (x = z ∧ deg (outer F L) x = 2))
    (two : deg (outer F L) z = 2) (one : deg (Anc F L) z = 1)
    (many : 12 ≤ (Anc F L).card) (few : (saturated F L).card ≤ 2)
    (counted : LightRows F L) (bound3 : (hidden F L).card ≤ 3)
    (avoid : (hidden F L).card ≤ 2 ∨ 3 ≤ (T.R 2).card ∨ (T.R 3).card = 0) : Colorable F := by
  obtain ⟨p,u,h,protect⟩ := T.shield S bound3 avoid
  have rb (i : Point) (hi : i ∈ L) : Rainbow p u (pairsAt F L i) := by
    have v := h.rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  have low (x) : deg (outer F L) x ≤ 2 := by
    rcases crossing x with h|⟨_,h⟩ <;> omega
  obtain ⟨H,proper⟩ := triples4 (outer F L) (fun _ m => (mem_filter.mp m).2) low
  obtain ⟨s⟩ := T.spare S H h
  obtain ⟨R,q,enough⟩ := s.lightRows S.four counted
  obtain ⟨V,alt,offer⟩ := S.dispatch h.lab protect H
  obtain ⟨B,done,sizes,covered⟩ := q.superpose alt
  have quotaB : ∀ a ∈ L, 6 ≤ 2*r F L a + (B a).card :=
    fun a ha => (enough a ha).trans (Nat.add_le_add_left (sizes a ha) _)
  have cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
    intro x hx
    obtain ⟨a,m,v⟩ := offer x hx
    obtain ⟨i,hi,b,hb⟩ := covered x a (mem_E.mp m).1 v
    exact ⟨i,(done.valid i hi (x,b) hb).1,b,hb⟩
  obtain ⟨W,fixed,mark,full,guard⟩ := S.secure done two one many few quotaB cut
  refine S.oneWith fixed crossing one mark (fun _ m _ n ne touch => S.combine h.lab rb proper m n ne touch)
    ?_ full guard
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm


theorem Order4.byMark (T : Order4 F L) (S : Quad F L)
    {z : Point} (crossing : ∀ x, deg (outer F L) x ≤ 1 ∨ (x = z ∧ deg (outer F L) x = 2))
    (two : deg (outer F L) z = 2) (one : deg (Anc F L) z = 1)
    (many : 12 ≤ (Anc F L).card) (few : (saturated F L).card ≤ 2)
    (ok : MixFit (T.R 0).card (T.R 1).card (T.R 2).card (T.R 3).card) : Colorable F := by
  obtain ⟨le,lo,safe⟩ := ok
  have cap := S.vacant _ (T.anchor 0).property
  rw [← T.size S] at cap
  apply T.mixMark S crossing two one many few _ (by omega)
  · omega
  · have eq : load6 F L =
        quota (T.R 0).card + quota (T.R 1).card + quota (T.R 2).card + quota (T.R 3).card :=
      T.tally4 S quota
    unfold LightRows
    rw [eq]
    rcases le with left|⟨empty,h⟩
    · exact Or.inl left
    exact Or.inr ⟨⟨_,(T.anchor 3).property,(T.size S 3).symm.trans empty⟩,h⟩



theorem Quad.markedDouble (S : Quad F L)
    {z : Point} (crossing : ∀ x, deg (outer F L) x ≤ 1 ∨ (x = z ∧ deg (outer F L) x = 2))
    (two : deg (outer F L) z = 2) (one : deg (Anc F L) z = 1) (few : (saturated F L).card ≤ 2)
    (many : 12 ≤ (Anc F L).card) :
    Colorable F := by
  obtain ⟨T⟩ := S.order
  have hi : (T.R 0).card ≤ 4 := by
    rw [T.size S]
    exact (S.row _ (T.anchor 0).property).1
  have dec (i j : Fin 4) (le : i ≤ j) : (T.R j).card ≤ (T.R i).card := by
    rw [T.size S,T.size S]
    exact T.sorted le
  apply T.byMark S crossing two one many few
  rw [T.mass S] at many
  rcases shape11 _ _ _ _ hi (dec 0 1 (by decide)) (dec 1 2 (by decide))
      (dec 2 3 (by decide)) (by omega) with fit|ex
  · exact fit
  simp only [Prod.mk.injEq] at ex
  omega

end EFL13M33Three.QuadNine
