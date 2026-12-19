module
public import EFL13.M33Three.LeafCrossClassify
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Frame
open Finset EFL13Geometry EFL13Completion EFLMask
variable {Q : Family} {L M : Line} {p q : Pt} {h : Bool} {g : Frame} {a b base edges : List Nat}

def Lists (g : Frame) (Q : Family) (a b : List Nat) :=
  ∀ h e, e ∈ row a b h ↔ ∃ L ∈ Q, g.limb L h ∧ g.code L = e

def HasBase (g : Frame) (Q : Family) (base : List Nat) :=
  ∀ L ∈ Q, L ≠ g.pivot → 2 ≤ (g.out L).card → g.code L ∈ base

theorem Space.spare (s : Space g Q) (m : L ∈ Q) (ne : L ≠ g.pivot) (hit : g.hub h ∈ L)
    (pa : p ∈ g.out L) (size : L.card = 2) (lists : Lists g Q a b) :
    Ready base a b (.short h (g.lab p).val) := by
  have diff := notHub pa h
  obtain ⟨inL,x,y⟩ := g.outside.mp pa
  constructor
  · have small := g.small x y
    have exc : (g.lab p).val ≠ 10 := by
      intro eq
      have ep : p = g.z := g.lab.injective (by rw [g.lz];exact Fin.ext eq)
      exact ne (same s.lin m s.center diff inL hit (by simp [ep,pivot]) (g.hubIn h))
    omega
  · intro e he bit
    obtain ⟨N,n,⟨_,cnt,hr⟩,rfl⟩ := (lists h e).mp he
    have eq := same s.lin m n diff inL hit (g.outside.mp (g.bit.mp bit)).1 hr
    rw [eq,cnt] at size
    contradiction

theorem Space.allow (s : Space g Q) (m : L ∈ Q) (lists : Lists g Q a b)
    (bas : HasBase g Q base) {t : Option Piece} (i : Label g L t) : Use base a b t := by
  cases i with
  | central => trivial
  | long ne many =>
    obtain ⟨u,v⟩ := card_pos.mp (show 0 < (g.out L).card by omega)
    have info := g.outside.mp v
    exact ⟨bas L m ne many,g.bound L,_,g.small info.2.1 info.2.2,g.bit.mpr v⟩
  | single ne hit pa size => exact s.spare (base := base) m ne hit pa size lists

theorem Space.outer (s : Space g Q) (m : L ∈ Q) {t : Piece} (i : Label g L (some t))
    (pa : p ∈ g.out L) : AtOuter (g.lab p).val t := by
  cases i with
  | long => exact g.bit.mpr pa
  | @single _ f u ne hit atU size =>
    have eq := s.deleteOne m ne hit
    have pe := card_le_one.mp (show (g.out L).card ≤ 1 by omega) _ pa _ atU
    subst p
    rfl

theorem Space.inner (s : Space g Q) (m : L ∈ Q) (lists : Lists g Q a b)
    {t : Piece} (i : Label g L (some t)) (hit : g.hub h ∈ L) : AtHub a b h t := by
  cases i with
  | long ne many =>
    have eq := s.deleteOne m ne hit
    have hi := s.hi L m
    exact (lists h (g.code L)).mpr ⟨L,m,⟨ne,by omega,hit⟩,rfl⟩
  | @single _ f _ ne hit' _ _ =>
    change h = f
    cases h <;> cases f
    · rfl
    · exact (s.noBoth m ne hit hit').elim
    · exact (s.noBoth m ne hit' hit).elim
    · rfl

theorem Space.touch (s : Space g Q) (m : L ∈ Q) (n : M ∈ Q) (lists : Lists g Q a b)
    {t u : Option Piece} (i : Label g L t) (j : Label g M u) (l : p ∈ L) (r : p ∈ M) :
    Touch a b t u := by
  cases t with
  | none => cases u <;> trivial
  | some t =>
    cases u with
    | none => trivial
    | some u =>
      have atH (d : Bool) (eq : p = g.hub d) : Adjacent a b t u :=
        .inr ⟨d,s.inner m lists i (eq ▸ l),s.inner n lists j (eq ▸ r)⟩
      by_cases x : p = g.x
      · exact atH false x
      by_cases y : p = g.y
      · exact atH true y
      exact Or.inl ⟨_,g.small x y,s.outer m i (g.outside.mpr ⟨l,x,y⟩),
        s.outer n j (g.outside.mpr ⟨r,x,y⟩)⟩

theorem Space.colour (s : Space g Q) (v : Valid base edges) (bas : HasBase g Q base)
    (ma : Fits edges a) (mb : Fits edges b) (lists : Lists g Q a b) :
    EFL13Completion.Colorable Q := by
  have each (U : ↥Q) : ∃ t, Label g U.val t := s.classify U.property
  choose slot lab using each
  apply v.transport ma mb slot
  · intro U
    exact s.allow U.property lists bas (lab U)
  · intro U V eq
    exact Subtype.ext (s.unique U.property V.property (lab U) (eq.symm ▸ lab V))
  · rintro U V ⟨p,hp,kp⟩
    exact s.touch U.property V.property lists (lab U) (lab V) hp kp

end EFL13M33Three.Cross.Grid.Frame
