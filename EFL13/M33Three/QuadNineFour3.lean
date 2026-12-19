module
public import EFL13.M33Three.QuadNineRoute3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
open Cells
def Bank3 (G : Line) :=
  ∀ R : Fin 4 → Family,
    (∀ i, Row firstNine (R i)) → (∀ i, (R i).card = 4) →
    (∀ i, R i ⊆ net firstNine (model G)) → (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    (univ.filter (fun i => (0 : Point) ∈ support (R i))).card < deg (model G) 0 →
    ∃ c : Line → Shade, Works firstNine (model G) c ∧ ∀ i, Fits c 8 (R i)

theorem Quad.shelf3 (S : Quad F L) (total : count F 3 = 19) (n : (outer F L).card = 3)
    (banks : ∀ G ∈ types3, Bank3 G) (hub : Hub F L) : Shelf F L := by
  obtain ⟨x,_,two,_,gap,_⟩ := hub
  obtain ⟨G,g,σ,y,z,t⟩ := S.pivot3 n two
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sizes (i : Fin 4) : (R i).card = 4 := by
    unfold R
    rw [send_size,P.size S,S.fourRows total n _ (P.anchor i).property]
  have sub (i : Fin 4) : R i ⊆ net firstNine (model G) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y,← t]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have bound : (univ.filter (fun i => (0 : Point) ∈ support (R i))).card < deg (model G) 0 := by
    rw [← t,← z,deg_send]
    simp only [R,support_send]
    exact lt_of_le_of_lt (S.usedRows P x) gap
  obtain ⟨c,w,k⟩ := banks G g R rows sizes sub dis bound
  rw [← y,← t] at w
  refine ⟨_,8,pullWorks w,?_⟩
  intro a ha
  have f := pullFits (k (P.index a))
  simpa only [Order4.R,P.back a ha] using f

theorem Quad.byFour3 (S : Quad F L) (total : count F 3 = 19) (n : (outer F L).card = 3)
    (h056 : Bank3 {0,5,6}) (h135 : Bank3 {1,3,5})
    (h156 : Bank3 {1,5,6}) (h567 : Bank3 {5,6,7}) : Colorable F := by
  apply S.threeHub total n
  apply S.shelf3 total n
  intro G g
  simp only [types3,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact h056
  · exact h135
  · exact h156
  · exact h567
end EFL13M33Three.QuadNine
