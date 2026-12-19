module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B32
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 280, 292, 322]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z32 : ℕ × Shade := ((recBits% 11 0x1c07426494908c4b056021141081902a04304604c0142280440838a311421842853094124228320620a8148280480580680c), 0)
def d32 : Data := ⟨![[(1, 8), (2, 3), (5, 2), (6, 6), (7, 5)], [(0, 5), (2, 7), (4, 1), (7, 4), (8, 3)], [(1, 5), (3, 2), (5, 1), (6, 3), (8, 6)], [(3, 3), (4, 7), (6, 4), (7, 6), (8, 1)]], ![[[132], [18, 132], [65, 132]], [[5], [129]], [], []]⟩
def k32 : Cache := ![(recBits% 11 0x7c1f82f0342684507a0d4154ba9451aa3145a8850ea19429e43c2780c9191320560ab15429251ca30cc196324570ad1562a4530a50d019c3305e0b816c2c8580ac1542003e0780d81a8340660c41802f05c0b4110210400740e01b03204c09011),(recBits% 11 0x3e0bc0f80a1141e8329852ca514728b514a25439e43c6788f0194326644ac1572a8524a414728c330658ca192320570ac1562a8548a814e298340670c81782e85b0b41642c0560800fc1f03c06c0d41a0320620c0170220420800f01d03604808810),(recBits% 11 0x3e0fc1781f0142283d06a0aa614ba96528a3946a8b512a2143a8650a790f09e0328648c89582aa550a494728c514660cb1902b8568ab150298528680ce198328640ba1702d8590b015c2a83f07c0f01b0350680c41802d0440841001f03a0700d81a03204c08810),(recBits% 11 0x3e0bc0f80a1141e83505530a594aa94518a2d4528950ea14f21e33c0650c99902ae554aa149290518a28cc196328648ae15a2ac550a914e298528680ce1983205e0b81682c8580ae1542003e07a0d81a8340600bc170220420800f81e03a0700d01902604808810)]
theorem table32 : correct roots z32.1 d32 k32 = true := by decide +kernel
theorem single32 : fast roots z32.1 z32.2 d32 k32 1 = true := by decide +kernel
def q32 := quick z32.1 z32.2 d32 k32 2
theorem step32_0 : (pairRows.take 40).all q32 = true := by decide +kernel
theorem step32_1 : ((pairRows.drop 40).take 40).all q32 = true := by decide +kernel
theorem step32_2 : ((pairRows.drop 40).drop 40).all q32 = true := by decide +kernel
theorem double32 : fast roots z32.1 z32.2 d32 k32 2 = true := by
  change pairRows.all q32 = true
  apply joinRows 40 step32_0
  apply joinRows 40 step32_1
  exact step32_2

theorem tray32 : OddFour.Cells.check roots z32.1 z32.2 d32 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32 single32 double32
theorem pass32 : certifyFull roots z32.1 z32.2 d32 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray32,by decide +kernel⟩
theorem ready32 : readyFull (base roots) (OddTwo.Small.colour z32.1) z32.2 := wordFull lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x38070049292118203405642b0d0921142082903204304604a111122041c508a01122102905109412424045056098128240300580680c), 1)
def d33 : Data := ⟨![[(2, 2), (3, 5), (4, 3), (5, 7), (8, 8)], [(1, 5), (2, 8), (3, 6), (5, 4), (8, 7)], [(4, 5), (5, 0), (6, 7), (7, 6), (8, 4)], [(0, 0), (1, 6), (3, 4), (6, 5), (8, 2)]], ![[[40]], [[10]], [[80], [96]], [[257], [80, 257]]]⟩
def k33 : Cache := ![(recBits% 11 0xf83f03e0284507a0d4154c29652aa3946a8c516a2944a8850ea14f21e23c2780ca193322640ac1572aa520a394628a330640ae1582ac548a714c294340670ca1782d85a0b21602b04007e0f81a8340640c41782d0440841001f03a0700d81a0260480800f),(recBits% 11 0x3e0fc1781f014228350552ea594a28e518a2d44a8850ea18f21e13c0650c9191320560ab9562a8524a414728a330648c815c2b0558a914e298528680ce1902e85c0b61642c0570ac1542003f0780d81a83005c0b4110210400740d81902604808810),(recBits% 11 0x1f05e07c0507a0d4154c295528a3145a8a512a1d431e43c064cc89582ae554aa149290518a28cc196328640ae15a2b0550a915029c528680cc1942f05d0b61642c0570ac1001f83e0780d81a8340660c81883005c0b41102104007c0f01c0360680c8130240440800f),(recBits% 11 0x3e0fc1781f0142283a9852ea594aa9451ca354528950ea18f21e23c0650c89902b0558aa95429251ca30cc196324640ad1582a8548a814e298340670cc1902f05d0b81682c0570ac1001f83d06c0d4190310600b8110210400780e81c03404c09011)]
theorem table33 : correct roots z33.1 d33 k33 = true := by decide +kernel
theorem single33 : fast roots z33.1 z33.2 d33 k33 1 = true := by decide +kernel
def q33 := quick z33.1 z33.2 d33 k33 2
theorem step33_0 : (pairRows.take 40).all q33 = true := by decide +kernel
theorem step33_1 : ((pairRows.drop 40).take 40).all q33 = true := by decide +kernel
theorem step33_2 : ((pairRows.drop 40).drop 40).all q33 = true := by decide +kernel
theorem double33 : fast roots z33.1 z33.2 d33 k33 2 = true := by
  change pairRows.all q33 = true
  apply joinRows 40 step33_0
  apply joinRows 40 step33_1
  exact step33_2

theorem tray33 : OddFour.Cells.check roots z33.1 z33.2 d33 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33 single33 double33
theorem pass33 : certifyFull roots z33.1 z33.2 d33 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray33,by decide +kernel⟩
theorem ready33 : readyFull (base roots) (OddTwo.Small.colour z33.1) z33.2 := wordFull lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0xe02c014224949192118e02c04642c81612c142082903205408608a09131122204204a090118190310540a4140250320580a00f), 4)
def d34 : Data := ⟨![[(1, 0), (4, 1), (5, 2), (6, 5), (8, 6)], [(1, 6), (3, 5), (4, 3), (7, 8), (8, 2)], [(3, 1), (4, 7), (5, 5), (6, 6), (7, 0)], [(0, 6), (5, 8), (6, 7), (7, 2), (8, 0)]], ![[[18], [80]], [[18], [384], [34, 384]], [[40], [40, 80]], [[65], [129], [40, 129]]]⟩
def k34 : Cache := ![(recBits% 11 0xf82f03e0284507a0d4154c29752ca514728d518a2d44a8850ea19429e43c2780ca1902b0558aa95429251ca30cc196324570ad1562a4540a50d019c3305e0b81642c0570aa0fc1f03d0780d81a8340660c41802e05a0881081f03a06c0d01902604808810),(recBits% 11 0x7c1780a1141a82a9852ca554a28e518a2d44a8750ca14f21e33c4784f0193322640ac1562aa550a494828e518a28cc196328640ae15a2ac548a814e298528680ce1943205e0ba1642c0560aa1001f83e06c0d41a03005e0b41082003e0740e01b03204c08810),(recBits% 11 0x7c1f81f0142684507a0d4154ba9652aa354628b514a2143a853c8784f0194324640ac1562aa550a394628a32c648ae15a2ac550a9150298338660c81782e85a0b21602b8550800f81e83606a0d01883005e0b81102104007c0f01d0380680c8130240440800f),(recBits% 11 0x1f05e07c0508a0f4194c29652aa514728c516a2944a863c878cf0194322640ac1572a8520a30cb194320570ad1582a8548a814e19c330650c81782e85c0b61682c8580ae1582003f07c0f41b0350660c81882f05c0881001f03c0740e01b03404c09011)]
theorem table34 : correct roots z34.1 d34 k34 = true := by decide +kernel
theorem single34 : fast roots z34.1 z34.2 d34 k34 1 = true := by decide +kernel
def q34 := quick z34.1 z34.2 d34 k34 2
theorem step34_0 : (pairRows.take 40).all q34 = true := by decide +kernel
theorem step34_1 : ((pairRows.drop 40).take 40).all q34 = true := by decide +kernel
theorem step34_2 : ((pairRows.drop 40).drop 40).all q34 = true := by decide +kernel
theorem double34 : fast roots z34.1 z34.2 d34 k34 2 = true := by
  change pairRows.all q34 = true
  apply joinRows 40 step34_0
  apply joinRows 40 step34_1
  exact step34_2

theorem tray34 : OddFour.Cells.check roots z34.1 z34.2 d34 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34 single34 double34
theorem pass34 : certifyFull roots z34.1 z34.2 d34 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray34,by decide +kernel⟩
theorem ready34 : readyFull (base roots) (OddTwo.Small.colour z34.1) z34.2 := wordFull lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x380b005088c518630405808c8d6121242282504205304604c014122244083105142228448870a4140258440600980c81602a0500700c), 0)
def d35 : Data := ⟨![[(2, 8), (3, 3), (5, 1), (6, 5), (8, 4)], [(2, 4), (4, 6), (5, 3), (7, 7), (8, 2)], [(1, 4), (3, 5), (4, 3), (7, 1), (8, 6)], [(1, 7), (3, 6), (5, 5), (6, 4), (8, 8)]], ![[[12], [68], [12, 384]], [[132], [40, 132], [132, 257]], [[130], [384], [18, 384]], [[34], [96]]]⟩
def k35 : Cache := ![(recBits% 11 0x7c1781f0142283d05530a5d4b29551ca354628a512a2143a8650a790f09e0328648c89902b0558a494728c514660cb1902b8568ab1542a4540a60d01983285e0ba1702d8590b01582a84007e0d81a8340640c01782d0440841001f03a0700d81a0260440800f),(recBits% 11 0x1f05e07c0508a0d4154c29651ca2d4528750ca14f21e13c064cc91902b055caa94929051ca28cb192320570ad1542a4540a614a1a0338660bc1742e05a0b21602b8550800fc1f03d06c0d41a0330640c41802f05c0841001f03a06c0d0130240440800f),(recBits% 11 0xf82f014228350552ca554a28e516a2543a8650a790f19e23c2780ca193322640ac1572aa550a414728c514660cb194320568ac1562a4540a714c294340670c81782e85b0b21582a84007c0f01b0350680c41802f0440841001f03a0700d81a03204c09011),(recBits% 11 0x7c1f81f0142283d06a0aa614ba96528a3946a8c516a254428750ca14f21e1328648c89902b0558aa95429251ca28cc196320570ad150298528680ce1943205d0b816c2c8580ae1582a84007e0f81e03606a0d01882f05a0881082003e0740e01b03404c09010)]
theorem table35 : correct roots z35.1 d35 k35 = true := by decide +kernel
theorem single35 : fast roots z35.1 z35.2 d35 k35 1 = true := by decide +kernel
def q35 := quick z35.1 z35.2 d35 k35 2
theorem step35_0 : (pairRows.take 40).all q35 = true := by decide +kernel
theorem step35_1 : ((pairRows.drop 40).take 40).all q35 = true := by decide +kernel
theorem step35_2 : ((pairRows.drop 40).drop 40).all q35 = true := by decide +kernel
theorem double35 : fast roots z35.1 z35.2 d35 k35 2 = true := by
  change pairRows.all q35 = true
  apply joinRows 40 step35_0
  apply joinRows 40 step35_1
  exact step35_2

theorem tray35 : OddFour.Cells.check roots z35.1 z35.2 d35 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35 single35 double35
theorem pass35 : certifyFull roots z35.1 z35.2 d35 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray35,by decide +kernel⟩
theorem ready35 : readyFull (base roots) (OddTwo.Small.colour z35.1) z35.2 := wordFull lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B32
