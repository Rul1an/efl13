module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourRoute
public import EFL13.M33Three.ReciprocalTwoBatchPlaneFilter
public import EFL13.M33Three.ReciprocalTwoBatchPlaneBox
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
open Finset LL
open Walk10.Batch (combine low high)
open EFLOuter (img)
set_option maxHeartbeats 820000
set_option maxRecDepth 2048
set_option autoImplicit false

open Stripe3.Two.Next (permutes)
open Stripe3 (Listed)
open Stripe3.Two (act)
open FourRoute (Table rows)

def fits (v : Bet) (r : Word) : Prop :=
  ∃ f : Fast, f.chip = v.1 ∧ testRow f.chip f.bad (r.map (img v.2)) r.length = true

theorem unsort {R : EFL13Geometry.Family} {s : ℕ} {r : Word}
    (ls : Listed R (act s r)) : Listed R (r.map (img s)) := by
  unfold Listed at ls ⊢
  exact ls.trans (List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ (r.map (img s))))

theorem sound : FourRoute.Sound fits := by
  rintro ⟨chip,s⟩ r ⟨f,e,hit⟩ R row sub ls size
  change f.chip = chip at e
  subst chip
  exact accepted (v:=f) (r:=r.map (img s)) row sub (unsort (s:=s) (r:=r) ls)
    (by rw [size]; exact hit)

def headOK (a : Word) (V : Deck) :=
  V.all fun v => sane v && permutes roots v.2 &&
    testRow v.1.chip v.1.bad (a.map (img v.2)) a.length

def Win (a b c d : Word) : Prop :=
  (∃ v : Bet, permutes roots v.2 = true ∧ fits v a ∧ fits v b ∧ fits v c ∧ fits v d) ∨
    FourRoute.holes a b c d = true

theorem usePlane {a b c d : Word} {V : Deck} (head : headOK a V = true)
    (win : ∃ k < V.length, (stamp V b).testBit k = true ∧
        (stamp V c).testBit k = true ∧ (stamp V d).testBit k = true) : Win a b c d := by
  obtain ⟨k,h,x,y,z⟩ := win
  unfold headOK at head
  have t := List.all_eq_true.mp head V[k] (List.getElem_mem h)
  simp only [Bool.and_eq_true] at t
  exact .inl ⟨(V[k].1.chip,V[k].2),t.1.2,⟨V[k].1,rfl,t.2⟩,
      ⟨V[k].1,rfl,passRow h t.1.1 x⟩,⟨V[k].1,rfl,passRow h t.1.1 y⟩,
      ⟨V[k].1,rfl,passRow h t.1.1 z⟩⟩

def slab (V : Deck) (X Y Z : List Word) :=
  box V.length (X.map (stamp V)) (Y.map (stamp V)) (Z.map (stamp V))

theorem slabOK {a : Word} {V : Deck} {X Y Z : List Word} (head : headOK a V = true)
    (win : slab V X Y Z = true) :
    ∀ b ∈ X, ∀ c ∈ Y, ∀ d ∈ Z, Win a b c d := by
  intro b x c y d z
  unfold slab at win
  have t := boxOK (x := stamp V b) (y := stamp V c) (z := stamp V d) 
    (X := X.map (stamp V)) (Y := Y.map (stamp V)) (Z := Z.map (stamp V))
    win (List.mem_map_of_mem x) (List.mem_map_of_mem y) (List.mem_map_of_mem z)
  exact usePlane (b := b) (c := c) (d := d) head t

theorem ordinary {a bs cs ds : Word} {V : Deck} (head : headOK a V = true)
    (win : slab V (rows a bs) (rows a cs) (rows a ds) = true) :
    Table fits a bs cs ds := by
  unfold FourRoute.Table
  intro b x c y d z
  have t : Win a b c d := slabOK (V:=V) (a:=a) (X:=rows a bs)
    (Y:=rows a cs) (Z:=rows a ds) head win b x c y d z
  unfold Win at t
  exact t

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
