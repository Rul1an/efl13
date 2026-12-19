module
public import EFL13.M33Three.QuadNineRoot
public import EFL13.M33Three.QuadNineTable
public import EFL13.M33Three.QuadNineExit
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFL13Geometry EFL13Completion
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem full : Ready plan [7680] := by
  apply route
  intro t h
  simp only [lvl8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact terminal safe0
  · exact terminal safe1
  · exact terminal safe2
  · exact terminal safe3
  · exact terminal safe4

def degree3 (Q : Family) (x : P) := (Q.filter (fun M => M.card = 3 ∧ x ∈ M)).card

theorem twoFull {Q : Family} {L : Line} {x y : P}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ N ∈ Q, N ≠ L → N.card ≤ 3)
    (few : count Q 3 ≤ 8) (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y)
    (dx : 4 ≤ degree3 Q x) (dy : 4 ≤ degree3 Q y) : Colorable Q := by
  obtain ⟨τ,h,px,py⟩ := start four hx hy ne
  apply full Q {L} x y τ sz lin (singleton_subset_iff.mpr hl) h px py
  constructor
  · have sub : ((Q \ {L}).filter (fun M => 3 ≤ M.card)) ⊆ Q.filter (fun M => M.card = 3) := by
      intro N n
      obtain ⟨z,le⟩ := mem_filter.mp n
      obtain ⟨m,d⟩ := mem_sdiff.mp z
      exact mem_filter.mpr ⟨m,le_antisymm (cap N m (fun e => d (mem_singleton.mpr e))) le⟩
    exact (card_le_card sub).trans few
  · intro i
    have low : plan.count i ≤ degree3 Q (pin x y i) := by
      cases i
      · exact dx
      · exact dy
    apply low.trans
    apply card_le_card
    intro N n
    obtain ⟨m,size,meet⟩ := mem_filter.mp n
    have d : N ≠ L := by rintro rfl;omega
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,fun eq => d (mem_singleton.mp eq)⟩,size,meet,?_⟩
    intro hit
    have small := card_le_one.mp (lin N m L hl d)
    cases i
    · exact ne (small _ (mem_inter.mpr ⟨meet,hx⟩) _ (mem_inter.mpr ⟨hit,hy⟩))
    · exact ne (small _ (mem_inter.mpr ⟨hit,hx⟩) _ (mem_inter.mpr ⟨meet,hy⟩))

end EFL13M33Three.QuadNine
