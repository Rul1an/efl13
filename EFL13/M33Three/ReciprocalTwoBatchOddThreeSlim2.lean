module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeRoot2
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows
open Finset LL NineRows
open EFL13Geometry (Family)
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def w0 : ℕ := (recBits% 11 0x1d05a0740542a8108610410815026033204829010921041460c8890620a3044908810a2103104b0880c81882904c0900c81802e0380680c)
def w5 : ℕ := (recBits% 11 0x741680a8550610c128230420332164084505a04300428831041842444808a112220438620c014c240450880c01502904c0941201a0300580a80d)
def w6 : ℕ := (recBits% 11 0x741680a8550610c128230420332164084505a04300428831041842444808a112220438620c014c240450880c01502904c0941201a0300580a80d)
def palette : List (ℕ × Shade) := [(w0, 1), (w5, 3), (w6, 5)]
def backs : List ℕ := [3582863450911008, 3582855397724448, 3582859171676448, 3582855145083168, 3582863450911233, 3582859171676673, 3582863703552258, 3582863450910978, 3582859676958978, 3582855397724418, 3582859171676418, 3582863703552033, 3582863450910753, 3582859676958753, 3582859171676193, 3582863703552018, 3582863450910738, 3582859676958738, 3582855397724178, 3582859171676178, 3582855145082898]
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

theorem width : kit.size = 63 := by decide +kernel
def CellsOK : Prop := kit.CellsOK
def Checked : Prop := kit.Checked
def sheet (h : CellsOK) (p : Checked) : Sheets (base roots) := kit.sheet h p


end EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows
