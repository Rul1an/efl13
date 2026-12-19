module
public import EFL13.M33Three.QuadNineEmptyOrder
public import EFL13.M33Three.QuadNineEmptyHidden
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

theorem Quad.emptyColour (S : Quad F L) {z : Point}
    (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    (n : (outer F L).card = 2) (many : 12 ≤ (Anc F L).card)
    (few : (saturated F L).card ≤ 2) : Colorable F := by
  obtain ⟨T⟩ := S.order
  by_cases other : ∃ x ∈ wants F L, x ≠ z
  · have all : ∀ t ∈ L, 3 ≤ r F L t := by
      obtain ⟨x,hx,ne⟩ := other
      have twice := one_lt_card.mpr ⟨x,(mem_filter.mp hx).1,z,hz,ne⟩
      have cap (i : Fin 4) : (T.R i).card ≤ 3 := by
        have v := S.vacant _ (T.anchor i).property
        rw [T.size S]
        omega
      have c0 := cap 0
      have c1 := cap 1
      have c2 := cap 2
      rw [T.mass S] at many
      have last : 3 ≤ (T.R 3).card := by omega
      rw [T.size S] at last
      intro t ht
      have v : 3 ≤ r F L (T.anchor (T.index t)).val :=
        last.trans (T.sorted (show T.index t ≤ 3 by omega))
      rwa [T.back _ ht] at v
    exact S.hiddenPair hz two n all other
  push Not at other
  obtain ⟨p,u,h⟩ := (nineBank S.nine).reduce S.nine T.R (T.edge S)
    (T.apart S (by decide)) (T.apart S (by decide))
  have rb (i : Point) (hi : i ∈ L) : Rainbow p u (pairsAt F L i) := by
    have v := h.rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  have low (x) : deg (outer F L) x ≤ 2 := by
    rcases S.doubleOnly n.le two.ge x with h|⟨_,h⟩ <;> omega
  obtain ⟨H,proper⟩ := triples4 (outer F L) (fun _ m => (mem_filter.mp m).2) low
  exact Empty.finish S hz two n other h.lab rb proper (Empty.ordered T S hz two many few h H)

theorem Quad.atMostTwo (S : Quad F L)
    (many : 14 ≤ count F 3) (few : (outer F L).card ≤ 2) : Colorable F := by
  by_contra fail
  obtain ⟨n,lim,z,hz,two,zero⟩ := S.emptyPivot fail many few
  rw [S.tally] at many
  exact fail (S.emptyColour (mem_filter.mpr ⟨hz,zero⟩) two n (by omega) lim)

end EFL13M33Three.QuadNine
