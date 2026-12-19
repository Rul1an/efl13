module
public import EFL13.M33Three.ReciprocalTwoBatchOddGame
public import EFL13.M33Three.ReciprocalTwoBatchBundles
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
open Finset LL
open Walk10 Walk10.Batch Walk10.Few Bundles
open EFLOuter (img)
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def flags (Y : Word) (k : ℕ) := Y.map (fun v => v.testBit k)
def panel (Y Z : Word) (k : ℕ) :=
  scatter 1 (flags Z k) * scatter Z.length (flags Y k)

theorem compact (l : List Bool) : scatter 1 l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [scatter,List.length_cons,pow_one,pow_succ]
    split <;> omega

theorem panelOK {Y Z : Word} {k i j : ℕ} (a : j < Y.length) (b : i < Z.length)
    (win : (panel Y Z k).testBit (Z.length*j+i) = true) :
    Y[j].testBit k = true ∧ Z[i].testBit k = true := by
  have limit := compact (flags Z k)
  rw [show (flags Z k).length = Z.length from List.length_map _] at limit
  have ay : j < (flags Y k).length := by simpa [flags] using a
  have az : i < (flags Z k).length := by simpa [flags] using b
  rw [panel,rectangle limit b ay,Bool.and_eq_true] at win
  have e := rectangle (w:=1) (v:=1) (i:=0) (by decide) (by decide) az
  have bit : (1 : ℕ).testBit 0 = true := by decide
  simp only [one_mul,Nat.add_zero,bit,Bool.and_true,win.2] at e
  simpa only [flags,List.getElem_map] using And.intro win.1 e.symm

def box (n : ℕ) (X Y Z : Word) :=
  let layers := (List.range n).map (fun k => (k,panel Y Z k))
  X.all (fun r => combine333 r layers == 2^(Z.length*Y.length)-1)

theorem boxOK {n x y z : ℕ} {X Y Z : Word}
    (h : box n X Y Z = true) (a : x ∈ X) (b : y ∈ Y) (c : z ∈ Z) :
    ∃ k < n, x.testBit k = true ∧ y.testBit k = true ∧ z.testBit k = true := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem b
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem c
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h x a)
  have bound : Z.length*j+i < Z.length*Y.length := by
    have e := Nat.mul_le_mul_left Z.length hj
    rw [Nat.mul_succ] at e
    omega
  have hit : (2^(Z.length*Y.length)-1).testBit (Z.length*j+i) = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  rw [← eq] at hit
  obtain ⟨k,v,m,u,t⟩ := hit333 hit
  obtain ⟨p,hp,e⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨p,List.mem_range.mp hp,u,panelOK hj hi t⟩

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
