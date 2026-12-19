module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeRoot1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows
open Finset LL NineRows
open EFL13Geometry (Family)
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def w2 : ℕ := (recBits% 11 0x709611b03602204228430820540880cc0980b00504a0130a0428450491112220420838a31202284488610a2102904b08c1101482804c0940d0190300540a00d)
def w3 : ℕ := (recBits% 11 0x709611b03602204228430820540880cc0980b00504a0130a0428450491112220420838a31202284488610a2102904b08c1101482804c0940d0190300540a00d)
def w5 : ℕ := (recBits% 11 0x3842c144288108604c08602c01412804c4985031422825008890a21041c608a31142244408610a148258450880c41802a04c0941201a0320580a00c)
def w10 : ℕ := (recBits% 11 0x6c158088510610c2081301180b00504a05312614c082903922226420831051802444808a11222042851092120230300560981201a0300580a814)
def w12 : ℕ := (recBits% 11 0xe12c2160ac0d8088510610c20811015412814c482d03205408500911202264248410618430050092112214420510a011c1882a0520680c81802c0540700c)
def w13 : ℕ := (recBits% 11 0xe12c2160ac0d8088510610c20811015412814c482d03205408500911202264248410618430050092112214420510a011c1882a0520680c81802c0540700c)
def w15 : ℕ := (recBits% 11 0x709610b0360221441817015802834c48150212224244485109210418610c1180284450891081442804808e0cc1482804c0941201a02c0540700c)
def w16 : ℕ := (recBits% 11 0x709610b0360221441817015802834c48150212224244485109210418610c1180284450891081442804808e0cc1482804c0941201a02c0540700c)
def w17 : ℕ := (recBits% 11 0x709610b0360221441817015802834c48150212224244485109210418610c1180284450891081442804808e0cc1482804c0941201a02c0540700c)
def palette : List (ℕ × Shade) := [(w2, 6), (w3, 7), (w5, 4), (w10, 0), (w12, 3), (w13, 5), (w15, 3), (w16, 6), (w17, 8)]
def backs : List ℕ := [3582863703552528, 3582863687823888, 3582863703491088, 3582863687762448, 3582859641446928, 3582859625779728, 3582859625718288, 3582863703552513, 3582863703491073, 3582863687762433, 3582859641508353, 3582859641446913, 3582859625779713, 3582859625718273]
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

theorem width : kit.size = 126 := by decide +kernel
def CellsOK : Prop := kit.CellsOK
def Checked : Prop := kit.Checked
def sheet (h : CellsOK) (p : Checked) : Sheets (base roots) := kit.sheet h p


end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows
