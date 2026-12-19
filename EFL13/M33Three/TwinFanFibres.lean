module
public import EFL13.M33Three.TwinFanBase
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TwinFan
open EFL13Geometry EFL13Completion Finset EFLMask
variable {F L M A B G T : Line} {Q : Family}

def side (F : Line) (b : Bool) := if b then F else Fᶜ

theorem side_count (F A : Line) (b : Bool) :
    (side F b ∩ A).card = if b then (F ∩ A).card else A.card - (F ∩ A).card := by
  cases b
  · have eq : Fᶜ ∩ A = A \ (F ∩ A) := by ext; simp; tauto
    simp only [side,Bool.false_eq_true,↓reduceIte,eq,card_sdiff_of_subset inter_subset_right]
  rfl

def signature (F L M : Line) :=
  (F.card,L.card,M.card,(F ∩ L).card,(F ∩ M).card,(L ∩ M).card,(F ∩ (L ∩ M)).card)

theorem part_count (F L M : Line) (f l m : Bool) :
    Fintype.card {p // labels F L M p = (f,l,m)} =
    (side M m ∩ (side L l ∩ side F f)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  cases f <;> cases l <;> cases m <;> simp [labels,side] <;> tauto

theorem agree (e : signature F L M = signature G A B) (t : Bool × Bool × Bool) :
    Fintype.card {p // labels F L M p = t} = Fintype.card {p // labels G A B p = t} := by
  simp only [signature,Prod.mk.injEq] at e
  obtain ⟨f,l,m⟩ := t
  have calcEach (X Y Z : Line) :
      (side Z m ∩ (side Y l ∩ side X f)).card =
      let c := if f then X.card else 13 - X.card
      let a := if f then (X ∩ Y).card else Y.card - (X ∩ Y).card
      let b := if f then (X ∩ Z).card else Z.card - (X ∩ Z).card
      let d := if f then (X ∩ (Y ∩ Z)).card else (Y ∩ Z).card - (X ∩ (Y ∩ Z)).card
      let l0 := if l then a else c - a
      let l1 := if l then d else b - d
      if m then l1 else l0 - l1 := by
    have eq : (side X f).card = if f then X.card else 13 - X.card := by
      cases f <;> simp [side,card_compl]
    rw [side_count,side_count,eq,inter_comm Y (side X f),side_count,
      inter_comm Z _,inter_assoc,side_count,inter_comm Y (side X f ∩ Z),
      inter_right_comm,inter_assoc,side_count,side_count]
  rw [part_count,part_count,calcEach,calcEach]
  simp only [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2]

end EFL13M33Three.Outside.Regular.TwinFan
