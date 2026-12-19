module
public import EFL13.M33Three.LeafCrossFrame
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Frame
open Finset EFL13Geometry EFL13Completion EFLMask
variable {Q : Family} {L M : Line} {p q : Pt} {h : Bool} {g : Frame} {a b base edges : List Nat}

structure Space (g : Frame) (Q : Family) : Prop where
  lin : Linear Q
  lo : ∀ L ∈ Q, 2 ≤ L.card
  hi : ∀ L ∈ Q, L.card ≤ 3
  center : g.pivot ∈ Q

inductive Label (g : Frame) : Line → Option Piece → Prop where
  | central : Label g g.pivot none
  | long {L : Line} (ne : L ≠ g.pivot) (many : 2 ≤ (g.out L).card) :
      Label g L (some (.outer (g.code L)))
  | single {L : Line} {h : Bool} {p : Pt} (ne : L ≠ g.pivot) (atH : g.hub h ∈ L)
      (atP : p ∈ g.out L) (size : L.card = 2) :
      Label g L (some (.short h (g.lab p).val))

theorem hubIn (g : Frame) (h : Bool) : g.hub h ∈ g.pivot := by
  cases h <;> simp [hub,pivot]

theorem notHub (m : p ∈ g.out L) (h : Bool) : p ≠ g.hub h := by
  cases h
  · exact (g.outside.mp m).2.1
  · exact (g.outside.mp m).2.2

theorem Space.noBoth (s : Space g Q) (m : L ∈ Q) (ne : L ≠ g.pivot)
    (x : g.x ∈ L) (y : g.y ∈ L) : False :=
  ne (same s.lin m s.center g.xy x y (by simp [pivot]) (by simp [pivot]))

theorem Space.deleteOne (s : Space g Q) (m : L ∈ Q) (ne : L ≠ g.pivot)
    (atH : g.hub h ∈ L) : (g.out L).card = L.card - 1 := by
  cases h with
  | false =>
    have hy : g.y ∉ L.erase g.x := fun e => s.noBoth m ne atH (mem_erase.mp e).2
    rw [out,erase_eq_of_notMem hy,card_erase_of_mem (show g.x ∈ L from atH)]
  | true =>
    have hx : g.x ∉ L := fun e => s.noBoth m ne e atH
    rw [out,erase_eq_of_notMem hx,card_erase_of_mem (show g.y ∈ L from atH)]

theorem Space.classify (s : Space g Q) (m : L ∈ Q) : ∃ t, Label g L t := by
  by_cases ne : L = g.pivot
  · subst L
    exact ⟨_,.central⟩
  by_cases many : 2 ≤ (g.out L).card
  · exact ⟨_,.long ne many⟩
  have lo := s.lo L m
  have hit : ∃ h, g.hub h ∈ L := by
    by_cases x : g.x ∈ L
    · exact ⟨false,x⟩
    by_cases y : g.y ∈ L
    · exact ⟨true,y⟩
    rw [out,erase_eq_of_notMem x,erase_eq_of_notMem y] at many
    exact (many lo).elim
  obtain ⟨d,k⟩ := hit
  have eq := s.deleteOne m ne k
  obtain ⟨u,v⟩ := card_pos.mp (show 0 < (g.out L).card by omega)
  exact ⟨_,.single ne k v (by omega)⟩

theorem Space.unique (s : Space g Q) (m : L ∈ Q) (n : M ∈ Q)
    {t : Option Piece} (i : Label g L t) (j : Label g M t) : L = M := by
  cases i with
  | central => cases j; rfl
  | long ne size =>
    generalize e : g.code L = k at j
    cases j with
    | long => exact g.bigEq s.lin m n size e
  | @single _ f u _ x y _ =>
    generalize e : (g.lab u).val = k at j
    cases j with
    | @single _ _ v _ z w _ =>
      have eq : u = v := g.lab.injective (Fin.ext e)
      subst v
      exact same s.lin m n (notHub y f) (g.outside.mp y).1 x (g.outside.mp w).1 z

end EFL13M33Three.Cross.Grid.Frame
