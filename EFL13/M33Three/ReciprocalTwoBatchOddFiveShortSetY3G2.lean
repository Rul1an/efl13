module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_32_36 : Memo.valid (kit.bits 3) 32 (win data3 32 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_36_40 : Memo.valid (kit.bits 3) 36 (win data3 36 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_40_44 : Memo.valid (kit.bits 3) 40 (win data3 40 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_44_48 : Memo.valid (kit.bits 3) 44 (win data3 44 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_48_52 : Memo.valid (kit.bits 3) 48 (win data3 48 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_52_57 : Memo.valid (kit.bits 3) 52 (win data3 52 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_57_61 : Memo.valid (kit.bits 3) 57 (win data3 57 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_61_65 : Memo.valid (kit.bits 3) 61 (win data3 61 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_65_69 : Memo.valid (kit.bits 3) 65 (win data3 65 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_69_73 : Memo.valid (kit.bits 3) 69 (win data3 69 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_73_77 : Memo.valid (kit.bits 3) 73 (win data3 73 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_77_81 : Memo.valid (kit.bits 3) 77 (win data3 77 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_81_85 : Memo.valid (kit.bits 3) 81 (win data3 81 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_85_89 : Memo.valid (kit.bits 3) 85 (win data3 85 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_89_93 : Memo.valid (kit.bits 3) 89 (win data3 89 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_93_97 : Memo.valid (kit.bits 3) 93 (win data3 93 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_97_104 : Memo.valid (kit.bits 3) 97 (win data3 97 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_104_108 : Memo.valid (kit.bits 3) 104 (win data3 104 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 108 := by decide +kernel
theorem fact3Join_4_12 : Memo.valid (kit.bits 3) 4 (win data3 4 8) = true :=
  splitFact (i:=4) (n:=4) (m:=4) fact3_4_8 fact3_8_12 (by rw [fact3Length]; decide)
theorem fact3Join_0_12 : Memo.valid (kit.bits 3) 0 (win data3 0 12) = true :=
  splitFact (i:=0) (n:=4) (m:=8) fact3_0_4 fact3Join_4_12 (by rw [fact3Length]; decide)
theorem fact3Join_16_24 : Memo.valid (kit.bits 3) 16 (win data3 16 8) = true :=
  splitFact (i:=16) (n:=4) (m:=4) fact3_16_20 fact3_20_24 (by rw [fact3Length]; decide)
theorem fact3Join_12_24 : Memo.valid (kit.bits 3) 12 (win data3 12 12) = true :=
  splitFact (i:=12) (n:=4) (m:=8) fact3_12_16 fact3Join_16_24 (by rw [fact3Length]; decide)
theorem fact3Join_0_24 : Memo.valid (kit.bits 3) 0 (win data3 0 24) = true :=
  splitFact (i:=0) (n:=12) (m:=12) fact3Join_0_12 fact3Join_12_24 (by rw [fact3Length]; decide)
theorem fact3Join_28_36 : Memo.valid (kit.bits 3) 28 (win data3 28 8) = true :=
  splitFact (i:=28) (n:=4) (m:=4) fact3_28_32 fact3_32_36 (by rw [fact3Length]; decide)
theorem fact3Join_24_36 : Memo.valid (kit.bits 3) 24 (win data3 24 12) = true :=
  splitFact (i:=24) (n:=4) (m:=8) fact3_24_28 fact3Join_28_36 (by rw [fact3Length]; decide)
theorem fact3Join_36_44 : Memo.valid (kit.bits 3) 36 (win data3 36 8) = true :=
  splitFact (i:=36) (n:=4) (m:=4) fact3_36_40 fact3_40_44 (by rw [fact3Length]; decide)
theorem fact3Join_44_52 : Memo.valid (kit.bits 3) 44 (win data3 44 8) = true :=
  splitFact (i:=44) (n:=4) (m:=4) fact3_44_48 fact3_48_52 (by rw [fact3Length]; decide)
theorem fact3Join_36_52 : Memo.valid (kit.bits 3) 36 (win data3 36 16) = true :=
  splitFact (i:=36) (n:=8) (m:=8) fact3Join_36_44 fact3Join_44_52 (by rw [fact3Length]; decide)
theorem fact3Join_24_52 : Memo.valid (kit.bits 3) 24 (win data3 24 28) = true :=
  splitFact (i:=24) (n:=12) (m:=16) fact3Join_24_36 fact3Join_36_52 (by rw [fact3Length]; decide)
theorem fact3Join_0_52 : Memo.valid (kit.bits 3) 0 (win data3 0 52) = true :=
  splitFact (i:=0) (n:=24) (m:=28) fact3Join_0_24 fact3Join_24_52 (by rw [fact3Length]; decide)
theorem fact3Join_57_65 : Memo.valid (kit.bits 3) 57 (win data3 57 8) = true :=
  splitFact (i:=57) (n:=4) (m:=4) fact3_57_61 fact3_61_65 (by rw [fact3Length]; decide)
theorem fact3Join_52_65 : Memo.valid (kit.bits 3) 52 (win data3 52 13) = true :=
  splitFact (i:=52) (n:=5) (m:=8) fact3_52_57 fact3Join_57_65 (by rw [fact3Length]; decide)
theorem fact3Join_69_77 : Memo.valid (kit.bits 3) 69 (win data3 69 8) = true :=
  splitFact (i:=69) (n:=4) (m:=4) fact3_69_73 fact3_73_77 (by rw [fact3Length]; decide)
theorem fact3Join_65_77 : Memo.valid (kit.bits 3) 65 (win data3 65 12) = true :=
  splitFact (i:=65) (n:=4) (m:=8) fact3_65_69 fact3Join_69_77 (by rw [fact3Length]; decide)
theorem fact3Join_52_77 : Memo.valid (kit.bits 3) 52 (win data3 52 25) = true :=
  splitFact (i:=52) (n:=13) (m:=12) fact3Join_52_65 fact3Join_65_77 (by rw [fact3Length]; decide)
theorem fact3Join_81_89 : Memo.valid (kit.bits 3) 81 (win data3 81 8) = true :=
  splitFact (i:=81) (n:=4) (m:=4) fact3_81_85 fact3_85_89 (by rw [fact3Length]; decide)
theorem fact3Join_77_89 : Memo.valid (kit.bits 3) 77 (win data3 77 12) = true :=
  splitFact (i:=77) (n:=4) (m:=8) fact3_77_81 fact3Join_81_89 (by rw [fact3Length]; decide)
theorem fact3Join_89_97 : Memo.valid (kit.bits 3) 89 (win data3 89 8) = true :=
  splitFact (i:=89) (n:=4) (m:=4) fact3_89_93 fact3_93_97 (by rw [fact3Length]; decide)
theorem fact3Join_97_108 : Memo.valid (kit.bits 3) 97 (win data3 97 11) = true :=
  splitFact (i:=97) (n:=7) (m:=4) fact3_97_104 fact3_104_108 (by rw [fact3Length]; decide)
theorem fact3Join_89_108 : Memo.valid (kit.bits 3) 89 (win data3 89 19) = true :=
  splitFact (i:=89) (n:=8) (m:=11) fact3Join_89_97 fact3Join_97_108 (by rw [fact3Length]; decide)
theorem fact3Join_77_108 : Memo.valid (kit.bits 3) 77 (win data3 77 31) = true :=
  splitFact (i:=77) (n:=12) (m:=19) fact3Join_77_89 fact3Join_89_108 (by rw [fact3Length]; decide)
theorem fact3Join_52_108 : Memo.valid (kit.bits 3) 52 (win data3 52 56) = true :=
  splitFact (i:=52) (n:=25) (m:=31) fact3Join_52_77 fact3Join_77_108 (by rw [fact3Length]; decide)
theorem fact3Join_0_108 : Memo.valid (kit.bits 3) 0 (win data3 0 108) = true :=
  splitFact (i:=0) (n:=52) (m:=56) fact3Join_0_52 fact3Join_52_108 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_108

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allFacts : Facts kit data := facts kit fact0 fact1 fact2 fact3

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
