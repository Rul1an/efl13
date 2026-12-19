module
public import EFL13.M33Three.QuadNineCheck5
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family)
variable {Y : Line} {T R : Family} {c : Line → Shade} {W : Fin 4 → Board}
def ShortReady (c : Line → Shade) (W : Fin 4 → Board) (R : Family) :=
  SixReady c W R ∧ ∀ M ∈ R, ∀ i, 3 ≤ (keep7 c {M} (W i)).card

theorem Flex.enoughShort (G : Flex Y T c W) (i : Fin 4)
    (ok : ShortReady c W R) :
    5 ≤ 2*R.card + (keep7 c R (W i)).card := by
  by_cases zero : R.card = 0
  · rw [card_eq_zero.mp zero]
    simpa [keep7,support] using G.flex i
  by_cases one : R.card = 1
  · obtain ⟨M,rfl⟩ := card_eq_one.mp one
    have := ok.2 M (by simp) i
    omega
  by_cases two : R.card = 2
  · obtain ⟨M,N,d,rfl⟩ := card_eq_two.mp two
    obtain ⟨z,hz,m,n,x,y⟩ := ok.1 M (by simp) N (by simp) d i
    have mem : z ∈ keep7 c {M,N} (W i) := by
      simp [keep7,support,hz,m,n,x,y]
    have := card_pos.mpr ⟨z,mem⟩
    omega
  omega

theorem Quad.withShort (S : Quad F L)
    (works : Works (outside L) (outer F L) c)
    (fits : ∀ a ∈ L, Fits c 8 (pairsAt F L a))
    (G : Flex (outside L) (outer F L) c W)
    (ok : ∀ a ∈ L, ShortReady c W (pairsAt F L a)) : Colorable F := by
  obtain ⟨P⟩ := S.order
  let A (a : Point) := keep7 c (pairsAt F L a) (W (P.index a))
  have sub (a : Point) : A a ⊆ W (P.index a) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have patch : Patch F L (baseInk L c 8) A := by
    refine ⟨fun a ha _ mem => S.flexCell G (P.index a) ha mem,?_,?_,?_,?_⟩
    · exact fun a _ => (G.points _).mono (show (↑(A a) : Set Cell) ⊆ ↑(W (P.index a)) from sub a)
    · exact fun a _ => (G.shades _).mono (show (↑(A a) : Set Cell) ⊆ ↑(W (P.index a)) from sub a)
    · exact fun a ha b hb z za zb => P.unique ha hb (G.unique _ _ z (sub a za) (sub b zb))
    · intro a ha
      have h := G.enoughShort (P.index a) (ok a ha)
      rw [S.pairCount] at h
      exact h
  exact patch.complete S.g S.hl S.four (S.shelfPaint c 8 works fits)
end EFL13M33Three.QuadNine
