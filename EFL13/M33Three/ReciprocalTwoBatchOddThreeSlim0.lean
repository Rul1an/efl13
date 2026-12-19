module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeRoot0
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows
open Finset LL NineRows
open EFL13Geometry (Family)
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def w0 : ℕ := (recBits% 11 0x390ec0d808450820941182101140a214408410520840c5049112124044885906208308608a3114218428840c01482804a092120228440740e40b80d)
def w1 : ℕ := (recBits% 11 0xe43b0308610412808c0980220422829032052845049190a2124208290418428850090116218428840c4184300510a0120230440740e40b80d)
def w2 : ℕ := (recBits% 11 0xe43b0308610412808c0980220422829032052845049190a2124208290418428850090116218428840c4184300510a0120230440740e40b80d)
def w5 : ℕ := (recBits% 11 0x721641c81606c042282504604407600a0911220426819029422444849010b20a3045189011422443085108148280490901101c8250480580700c)
def palette : List (ℕ × Shade) := [(w0, 5), (w1, 1), (w2, 8), (w5, 7)]
def backs : List ℕ := [3582863703552528, 3582863687823888, 3582863450911248, 3582862898442768, 3582862882714128, 3582863182537488, 3582862898438928, 3582863687823648, 3582863450911008, 3582863182541088, 3582863403721008, 3582863703544608, 3582863687815968, 3582863450903328, 3582863135347488, 3582862898434848, 3582863703544368, 3582863450903088, 3582863182533168, 3582863403717168, 3582862898434608, 3582862882705968]
def firstRows (a : ℕ) : Layer :=
  if a = 2 then reps2 else if a = 3 then reps3 else reps4

theorem properAll : palette.all (fun z => Slim.proper roots z.1) = true := by decide +kernel
theorem stableAll : backs.all (Slim.stable roots) = true := by decide +kernel

def kit : Slim.Kit roots where
  palette := palette
  backs := backs
  heads := firstRows
  lab := by unfold Stripe3.Listed; decide +kernel
  tr := tr
  pos := by decide +kernel
  properAll := properAll
  stableAll := stableAll
  norm := normalizeField

theorem width : kit.size = 88 := by decide +kernel
def CellsOK : Prop := kit.CellsOK
def Checked : Prop := kit.Checked
def sheet (h : CellsOK) (p : Checked) : Sheets (base roots) := kit.sheet h p


end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows
