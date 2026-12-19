module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B32
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 259, 292, 336]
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

def z32 : ℕ × Shade := ((recBits% 11 0xe01a8550248422842c85902c242682904a0640a8108910920e2844588610a18c25049090114220320620c0140260480640c015), 1)
def d32 : Data := ⟨![[(2, 6), (3, 4), (4, 2), (5, 5), (8, 7)], [(1, 5), (4, 6), (5, 3), (7, 0), (8, 4)], [(0, 4), (2, 5), (5, 7), (6, 6), (8, 3)], [(1, 4), (3, 0), (6, 7), (7, 5), (8, 8)]], ![[[12], [40], [264]], [[130]], [[33], [68], [6, 33]], []]⟩
def k32 : Cache := ![(recBits% 11 0x3e0fc0f80a574a94c29752ca554728d518a2d4428750ca14f21e23c2780ac1572ac538a694b294524a414728c514660c815c2b0558aa15229c5307c0f61e0340670ca1742d85a0b21602b05507e0f81b0350680c81882f05a0881082003e0740e01a),(recBits% 11 0x1f05e07c052ba554a14c29652aa514728c512a1d432853c8784f01572ac554aa14e29a530a594929051ca314519832c648c815c2b4558a91502943e07b0f41e0340660c81782e85c0b21602a84007e0f81e83c06c0d41a0330620c01782e0440840f81d03806c0d019),(recBits% 11 0xf83f05e07c052aa534a14c29752ca514728c516a2944a8850c790f09e02b0558a714c296528a494728c330658c91902b8568ab1542a45307c0f61e83c8780d019c330640bc1742d85a0b015c2b04007e0f01b0350680cc190310600bc1082003c0740e01b),(recBits% 11 0x1f05e07c052ba554a14b295528a394628b512a19429e43c6780ac1572aa538a694b290518a28cc196328640ad1582ac548a814e2985287b0f41e0340670cc1902f05d0b61642c0570ac1542003f0780d81a8340620bc168220420800f81d03806c0d019)]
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
def z33 : ℕ × Shade := ((recBits% 11 0x1c0750aa0d4092524210c0e584b0508a10412810c1910214424829041422804408610a210300520960c8188300540a013815), 7)
def d33 : Data := ⟨![[(0, 5), (3, 6), (6, 2), (7, 4), (8, 3)], [(4, 2), (5, 0), (6, 4), (7, 5), (8, 6)], [(1, 3), (2, 6), (4, 5), (5, 4), (8, 1)], [(2, 8), (3, 4), (4, 3), (6, 5), (8, 0)]], ![[[65], [264], [129, 264]], [], [[20], [34], [20, 34]], [[20]]]⟩
def k33 : Cache := ![(recBits% 11 0x7c1781f014ae9429652aa514728b514a2543a863c878cf09e02b055caa95429c534a514828c32c650c815c2b4560ab1542a4540a714c1f03d87a0f01a0330650c81782e85c0b61682c8580ae1582003f07c0f01b0350680c41802f0440841001f03c0740e01a),(recBits% 11 0x3e0bc0f80a574aa94a9852ca554a28e518a2d44a8750ca14f21e33c0560ab9552a8534a594a292520a314519832c650c815c2b4560aa1522a0538a50f81ec3d0790d019c3285e0ba1702d8590b015c2003f07c0f41e0360680cc190310600bc1702d0440841001e03a0700d81a),(recBits% 11 0xf83f05e07c052ba554a69429852ea594728d518a2d4428750ca14f21e23c2780ab9562a8538a694c292520a3946198328648ac1562a4538a614a1ec3c8780d01902f05d0b61642c0560aa1001f83e0780d81a8330620c01782e05a0881082003a0700d819),(recBits% 11 0x1f07e0bc0d2ba554a14c29752aa3946a8c516a2944a8850ea19429e43c4784ac1562aa538a614b294524a314519832c640ae15a2b0558aa1522a0538a614a1f03d8780d019c2f05d0b61602b0550800fc1f0360680c81883005e0841001f03a0700d81a)]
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
def z34 : ℕ × Shade := ((recBits% 11 0x380ea0c9292324206322640b056021040c8148911121442484107140224430620c21482584608a110188300540940d018), 2)
def d34 : Data := ⟨![[(3, 7), (5, 5), (6, 1), (7, 4), (8, 6)], [(2, 8), (4, 5), (6, 3), (7, 7), (8, 4)], [(0, 5), (1, 6), (4, 0), (5, 8), (8, 3)], [(1, 3), (3, 8), (4, 1), (6, 4), (8, 5)]], ![[[40], [40, 129], [40, 384]], [[20], [384], [20, 66]], [[18]], [[10], [18]]]⟩
def k34 : Cache := ![(recBits% 11 0x7c1781f014ae95529530a554a28e518a2d4528750ca14f21e33c055caa95429c534a5949290518a28cc1962b8568ac1542a4538a50f61e83c8680cc1943205e0ba1702d85a0b21602b8560800fc1f03d06c0d0198310600bc170220420800f01d03806c0d019),(recBits% 11 0x3e0bc0d2ba554a69429852ca554728c516a2944a8750ca14f21e33c2780ac1572aa538a594a292520a30cc196328648c815c2b4560ab1542a0538a614a1f03d87a0f019c3305e0ba1702c8570aa1001f83d06a0d0198320620c01782e05a0881082003a0700d81a),(recBits% 11 0x3e0bc0f80a574a69429852ea594aa9451ca3545289510a1cf21e13c0560ab9562a8538a694c294524a3946198328648c815c2b0550a914e2983e07b0f01a0338650c81782d0590b01581f83e07a0f01b0350680c81883005e0b8110210400740e01a),(recBits% 11 0xf83f05e0295d2aa50a614ba95528a3946a8c516a254428750ca14f21e23c2780ac1562aa550a714c296524a394519832c640ae15a2b0558a914e2985287c0f61e0340650c81782e8590b01582a84007e0f81b0340620c01782d0420800f81d03806c0d019)]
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
def z35 : ℕ × Shade := ((recBits% 11 0x700e00a8324a48c22840c8990b205868490420640844c8510920c2884508810a21029050094124240440600a4140270320580a814), 0)
def d35 : Data := ⟨![[(0, 6), (1, 4), (5, 7), (7, 2), (8, 1)], [(0, 2), (4, 3), (6, 5), (7, 6), (8, 8)], [(3, 2), (4, 6), (5, 1), (6, 3), (8, 7)], [(2, 3), (3, 6), (4, 4), (5, 2), (6, 1)]], ![[[130], [5, 130], [33, 130]], [[129], [384], [65, 384]], [], [[12], [40], [40, 68]]]⟩
def k35 : Cache := ![(recBits% 11 0xf82f03e0295d2aa534a14c296528a314528950ea18f21e33c2780ac1572ac554aa14e29a530a494828e330658c815c2b4550a91502983e07b0f41e43c0680ce198328640bc1742d0580ae1581f83e07a0f01b0350680c81883005e0b81102003c0740e01a),(recBits% 11 0x7c1780a574a69429852ca554a28e518a2d4528950c790f19e13c055caa95429c52ca5149290518660cb194324640ae15a2ac550a915029c3e07b0f41e0340670c81782e85c0b41642c0570800fc1f03d0780d81a8340640c01782e0440841001f03a0700d81a),(recBits% 11 0x3e0bc0f80a574aa94a9852ea594aa9451ca3545a8a512a2143a8650a790f09e02b0558aa95429c530a514928e518a28cc196324570ad1562a8548a614a1f03d87a0d019c330640ba1702d0590b01542003f07a0d81a0330620c01782e0440841001f03806c0d019),(recBits% 11 0x7c2783f05e069652ba554a14c29752aa354628b514a254428750ca14f11e13c055cab15529a530a514828c514660c815c2b0558aa15229c5307c0f61e0340670ca1782e85b0b41602b05507e0f81b0350680c41802f05a0881001f03a0700d81a)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B32


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B36
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 259, 292, 336]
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

def z36 : ℕ × Shade := ((recBits% 11 0x3802a15419252421140d644c859021142082904a0630244c84908140228428840c21802884b0880a8140270300580a814), 0)
def d36 : Data := ⟨![[(0, 6), (3, 2), (4, 5), (5, 7), (8, 8)], [(4, 4), (5, 8), (6, 1), (7, 5), (8, 3)], [(2, 4), (3, 6), (4, 7), (6, 5), (7, 2)], [(0, 5), (5, 6), (6, 4), (7, 8), (8, 7)]], ![[[9]], [[384], [18, 384], [34, 384]], [[20], [10, 20]], [[129]]]⟩
def k36 : Cache := ![(recBits% 11 0x3e0fc1781f014ae95528530a5d4b295528a3946a8c516a254428750c790f11e02ae558aa95429c534a614b294524a414728c330650c815c2b0558aa15229c5307c0f61e0340670c81742d85a0b21602b04007e0f81e03606a0c81802f0440841001f03c0740d81a),(recBits% 11 0x1f03e0295d2aa52a594aa9451ca3145a8a512a1d431e43c6780ac1572a8534a594a292520a314519832c640ae15a2b0540a714a1ec3d0790d019c330650bc1742e0590b01582003f07c0f41e0360680cc190310600bc1682204207c0f01d03806c0d019),(recBits% 11 0xf83f05e07c052ca574a94ba9652aa354628a510a1d431e23c2780ac1562aa538a614b294524a394628a330658ca1902b8568ac1562a4540a714c2943e07b0f019c3285e0ba16c2d0590b01582a84007e0f81b0340640c41802f05a0881082003e0740e01a),(recBits% 11 0x1f05e07c052ba534a14c29652aa514728c514a25431e43c6780ac1552a8538a694b294524a414619832c650c815c2b4550a915029c3e07b0f41e43c0680ce198328640bc1702d85a0b21602b8560800fc1f03d0780d81a8340660c41782e0440841001f03c0700d81a)]
theorem table36 : correct roots z36.1 d36 k36 = true := by decide +kernel
theorem single36 : fast roots z36.1 z36.2 d36 k36 1 = true := by decide +kernel
def q36 := quick z36.1 z36.2 d36 k36 2
theorem step36_0 : (pairRows.take 40).all q36 = true := by decide +kernel
theorem step36_1 : ((pairRows.drop 40).take 40).all q36 = true := by decide +kernel
theorem step36_2 : ((pairRows.drop 40).drop 40).all q36 = true := by decide +kernel
theorem double36 : fast roots z36.1 z36.2 d36 k36 2 = true := by
  change pairRows.all q36 = true
  apply joinRows 40 step36_0
  apply joinRows 40 step36_1
  exact step36_2

theorem tray36 : OddFour.Cells.check roots z36.1 z36.2 d36 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36 single36 double36
theorem pass36 : certifyFull roots z36.1 z36.2 d36 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray36,by decide +kernel⟩
theorem ready36 : readyFull (base roots) (OddTwo.Small.colour z36.1) z36.2 := wordFull lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0x3802a1541a812464842381d03591211412821032043004488890b14428045089110218310610a4120228290480680c017), 5)
def d37 : Data := ⟨![[(2, 1), (4, 8), (5, 6), (6, 3), (7, 7)], [(0, 7), (3, 3), (5, 8), (7, 6), (8, 2)], [(1, 0), (3, 7), (4, 3), (6, 2), (8, 4)], [(0, 3), (1, 4), (2, 7), (7, 8), (8, 0)]], ![[[68], [96]], [[264]], [[10], [10, 20]], [[5], [130], [12, 130]]]⟩
def k37 : Cache := ![(recBits% 11 0x1f07e0bc0d2ca574aa9429752ca554628b514a2143a8650a790f09582aa538a614a29251ca314519832c648c815a2ac550a91502985287c0f61e0340670cc1782e85c0b21602b8550800fc1f03d06c0d41a0330640c41802f05c0881082003e0740e01b),(recBits% 11 0xf82f03e0295d2852ca554a28e518a2944a8750c790f19e13c0560ab1552a8538a694b294524a414728c330658c815c2b4558a91502983e07a0f01a0338660ca1902f05d0b816c2d0580ae1582003f07c0f01a8340640c41802f0440841001f03c0740e01a),(recBits% 11 0x7c1f82f03e0295d2aa50a614b295528a3946a8b512a2143a8650a790f11e13c0560ab1552a8538a614b29251ca30cc196328640ae15a2b0540a714c2943e07b0f019c328640bc1742d8590ac1542003f07c0d81a0310600bc168220420800f81d03806c0d019),(recBits% 11 0x1f05e07c052aa534a14c295528a394628950ea18f21e33c4784f01582ae554aa14e298528a414728c330658ca192320570ad1542a4540a70f81ec3d0790f01a0338640bc1742e05a0b21602b85607e0f41e03606a0d0190310600bc170220420780e81a)]
theorem table37 : correct roots z37.1 d37 k37 = true := by decide +kernel
theorem single37 : fast roots z37.1 z37.2 d37 k37 1 = true := by decide +kernel
def q37 := quick z37.1 z37.2 d37 k37 2
theorem step37_0 : (pairRows.take 40).all q37 = true := by decide +kernel
theorem step37_1 : ((pairRows.drop 40).take 40).all q37 = true := by decide +kernel
theorem step37_2 : ((pairRows.drop 40).drop 40).all q37 = true := by decide +kernel
theorem double37 : fast roots z37.1 z37.2 d37 k37 2 = true := by
  change pairRows.all q37 = true
  apply joinRows 40 step37_0
  apply joinRows 40 step37_1
  exact step37_2

theorem tray37 : OddFour.Cells.check roots z37.1 z37.2 d37 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37 single37 double37
theorem pass37 : certifyFull roots z37.1 z37.2 d37 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray37,by decide +kernel⟩
theorem ready37 : readyFull (base roots) (OddTwo.Small.colour z37.1) z37.2 := wordFull lab tri pass37
def batch : Palette := [z36, z37]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ready36
  · exact ready37
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B36
