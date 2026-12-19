module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x701d419250820740c644c85092104128210318130044c850a11142244308510818c28850094124240440640c4180250480600b015), 0)
def d16 : Data := ⟨![[(0, 8), (1, 2), (5, 1), (6, 5), (8, 3)], [(0, 2), (4, 4), (5, 5), (7, 7), (8, 6)], [(3, 4), (4, 6), (5, 8), (6, 7), (7, 1)], [(1, 8), (3, 5), (6, 1), (7, 2), (8, 7)]], ![[[96]], [[33], [129], [34, 129]], [[24]], [[264], [384], [130, 264]]]⟩
def k16 : Cache := ![(recBits% 11 0x3e0fc1781a574a69429852ca554a28d518a2944a8850ea18f09e02b0558aa94e298528a494728c330658c815c2b4550a91502983e07b0f41e4338660ca1902f05d0b81682c8580ac1001f83e07a0f01b0350680c81802f05c0881081e03a0700d81a),(recBits% 11 0x1f05e07c052ba554a69429852aa514728c516a2944a873c878cf09e02b055cab1552a8538a694c294524a414728c330658c915a2ac550a914c1f03d87a0f01a0338660c81782e05a0b21602b84007c0f41e03606a0d0198320620c01782e0440841001f03c0700d81a),(recBits% 11 0x7c1f81f014ae9552952ea594aa9451aa3145a8a510a1d431e43c2780ac1552a8538a614b29251ca314519832c648ae15a2a8548a614a1f03d8680ce1983205e0b81682c0570aa1001f03d06c0d41a0330620c01782e0420800f81e03a0700d819),(recBits% 11 0x1f05e0695d28530a594a28e518a2d44a8750ca14f21e33c2780ac1572aa538a694b292520a3145198328640ae15a2b0558a814e2985287c0f61e8340670cc1943205d0b816c2c8580ac1541f83e0780d81a8340620c01782d0440840f81d03806c0d019)]
theorem table16 : correct roots z16.1 d16 k16 = true := by decide +kernel
theorem single16 : fast roots z16.1 z16.2 d16 k16 1 = true := by decide +kernel
def q16 := quick z16.1 z16.2 d16 k16 2
theorem step16_0 : (pairRows.take 40).all q16 = true := by decide +kernel
theorem step16_1 : ((pairRows.drop 40).take 40).all q16 = true := by decide +kernel
theorem step16_2 : ((pairRows.drop 40).drop 40).all q16 = true := by decide +kernel
theorem double16 : fast roots z16.1 z16.2 d16 k16 2 = true := by
  change pairRows.all q16 = true
  apply joinRows 40 step16_0
  apply joinRows 40 step16_1
  exact step16_2

theorem tray16 : OddFour.Cells.check roots z16.1 z16.2 d16 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16 single16 double16
theorem pass16 : certifyFull roots z16.1 z16.2 d16 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray16,by decide +kernel⟩
theorem ready16 : readyFull (base roots) (OddTwo.Small.colour z16.1) z16.2 := wordFull lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x380b00e00a8324e0740c644c8561211420810c11802204248410620a410508a0114224310610c012c230450640c0140250340640c016), 0)
def d17 : Data := ⟨![[(2, 6), (3, 8), (4, 5), (7, 2), (8, 4)], [(1, 4), (2, 2), (4, 1), (7, 5), (8, 3)], [(0, 3), (3, 4), (5, 1), (6, 8), (8, 6)], [(1, 2), (5, 7), (6, 4), (7, 8), (8, 1)]], ![[[12], [12, 384]], [[132], [10, 132], [18, 132]], [[40]], [[384], [66, 384]]]⟩
def k17 : Cache := ![(recBits% 11 0x1f05e07c052ba554a14c29652aa394628b514a2543a8650a790f19e13c0560ab9562aa538a694c296528a494828e518a28cc196328640ae15a2b0558a915029c530a50f81ec3c0680ce1942f05d0b41642c0560800fc1b0350680c81882f05a0881082003e0700d81a),(recBits% 11 0xf82f03e0295d2aa534a14b29451ca3145a8950ca14f21e23c2780ac1572a8534a614b292520a394628a32c650c91902b8568ac1562a4540a714c2943e07b0f21e0340670c81782e85b0b21602b0550800f81e03606a0cc1883005e0b4110210400740e01b),(recBits% 11 0xf83f05e07c052ba554a14c29752ca554728d518a2d45289510a18f21e13c0560aa95429c530a594928e518660cb15a2ac550a91502983e07b0f41e0340670cc1943205e0b816c2d0580ae1582003f07c0f01b0350640c41802f0440841001f03c0740e01b),(recBits% 11 0x3e0bc052ba554a69429852ca554a28e518a2d43a8650a790f19e02ae554aa14e29a52ca494828a330658ca1902b8568ac1522a0538a50f81ec3d0780d019c330650c81782e05b0b21602b8560aa1001f83e07a0f01a8340660c41802f05c0881082003a0700d019)]
theorem table17 : correct roots z17.1 d17 k17 = true := by decide +kernel
theorem single17 : fast roots z17.1 z17.2 d17 k17 1 = true := by decide +kernel
def q17 := quick z17.1 z17.2 d17 k17 2
theorem step17_0 : (pairRows.take 40).all q17 = true := by decide +kernel
theorem step17_1 : ((pairRows.drop 40).take 40).all q17 = true := by decide +kernel
theorem step17_2 : ((pairRows.drop 40).drop 40).all q17 = true := by decide +kernel
theorem double17 : fast roots z17.1 z17.2 d17 k17 2 = true := by
  change pairRows.all q17 = true
  apply joinRows 40 step17_0
  apply joinRows 40 step17_1
  exact step17_2

theorem tray17 : OddFour.Cells.check roots z17.1 z17.2 d17 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17 single17 double17
theorem pass17 : certifyFull roots z17.1 z17.2 d17 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray17,by decide +kernel⟩
theorem ready17 : readyFull (base roots) (OddTwo.Small.colour z17.1) z17.2 := wordFull lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x6a149084303606322642c8161a12420829021813004488890a21041c510a1114224440850c41802884a092118228440620c015816), 2)
def d18 : Data := ⟨![[(0, 6), (2, 7), (3, 1), (4, 0), (8, 8)], [(1, 1), (3, 4), (5, 5), (6, 0), (8, 7)], [(0, 5), (4, 3), (5, 4), (6, 1), (8, 6)], [(2, 8), (4, 1), (5, 0), (7, 6), (8, 5)]], ![[[9], [17], [10, 17]], [[34], [66], [9, 34]], [[96]], [[132], [384]]]⟩
def k18 : Cache := ![(recBits% 11 0x7c1781f014ae94d28530a5d4b29451ca354628b514a25442863c878cf11e13c0560ab95629c534a614b294520a394619832c648ae15a2b0550a915029c5307c0f21e0340660c81782e05b0b215c2003f0780d4198320620b81102003c0740e01b),(recBits% 11 0x1f05e07c052ba554a14c29752aa514728d518a254428750c790f09e02b0558aa95429c52ca494728c514660cb1902b4558a91502985287c0f61e0340670cc1943205e0ba1702d8580ae1582a84007e0f81e03606a0d01882f05a0881001f03a0700d819),(recBits% 11 0x7c1f82f03e0295d2aa534a14c29752ca554728d516a2944a8750c790f01562aa550a714c296524a3946196324640ae15a2ac550a91502983e07b0f41a0338660c81742e05a0b21602b84007e0f81e03606a0d0198320620c01782e0440841001f03c0740e01a),(recBits% 11 0xf81f014ae95529a50a594aa8e518a2d4528950ea14f21e33c2780ac1562aa534a614b294524a414728c330648c815c2b4558aa1522a0530a50f61e83c0680ce1982f05c0b41642c0570aa1001f83e07a0d81a8340660c41802e05a0881081f03a0700d81a)]
theorem table18 : correct roots z18.1 d18 k18 = true := by decide +kernel
theorem single18 : fast roots z18.1 z18.2 d18 k18 1 = true := by decide +kernel
def q18 := quick z18.1 z18.2 d18 k18 2
theorem step18_0 : (pairRows.take 40).all q18 = true := by decide +kernel
theorem step18_1 : ((pairRows.drop 40).take 40).all q18 = true := by decide +kernel
theorem step18_2 : ((pairRows.drop 40).drop 40).all q18 = true := by decide +kernel
theorem double18 : fast roots z18.1 z18.2 d18 k18 2 = true := by
  change pairRows.all q18 = true
  apply joinRows 40 step18_0
  apply joinRows 40 step18_1
  exact step18_2

theorem tray18 : OddFour.Cells.check roots z18.1 z18.2 d18 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18 single18 double18
theorem pass18 : certifyFull roots z18.1 z18.2 d18 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray18,by decide +kernel⟩
theorem ready18 : readyFull (base roots) (OddTwo.Small.colour z18.1) z18.2 := wordFull lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0x3802a1c9292108a10c2081b03190ac258282d031823026008910a210418828a310818828850094124240460880c8188280320580a814), 7)
def d19 : Data := ⟨![[(2, 8), (3, 5), (4, 2), (6, 1), (7, 3)], [(0, 2), (1, 4), (4, 1), (6, 3), (8, 0)], [(0, 8), (3, 3), (4, 0), (5, 2), (8, 6)], [(1, 6), (5, 4), (6, 0), (7, 5), (8, 2)]], ![[[20], [10, 20], [20, 66]], [], [[9], [40]], [[34], [66], [34, 384]]]⟩
def k19 : Cache := ![(recBits% 11 0x1f05e07c052ca574aa9429752ca5546a8c516a2143a8650a790f11e13c0560ab15529c530a514928e518a28cc196328570ad1582ac550a914e2985287c0f61e0338650bc1742d85a0b21602a84007e0f81b0340640c41802f05a0881081f03a0700d81a),(recBits% 11 0x1f07e07c052ba554a69429752ca554a28e51aa3145289510a1cf21e23c2780ac1562a8538a614a29251ca30cc196328648c815a2b0550a91502983e07b0f01a0328640bc1742d0590b01582003f07c0f41e03606a0c81802f05c0881082003a0700d81a),(recBits% 11 0x7c1f82f03e0295d2aa50a614ba95528a3946a8c516a254428750c790f11e13c0560ab9562aa550a714d29852ca514828e518660ca15c2ac550a914e2983e07b0f01a0338640bc1742d85a0b21602b03f07c0f01b0350680c8188300440800f81e03a0700d81a),(recBits% 11 0x7c1781f014ae95529a50a614aa9451ca3145a8950ea14f21e33c0560ab95429c52ca494828c330658ca1902b8568a915029c5287c0f61e83c0680ce198328640bc1742e05b0b215c2b0550800fc1f03d06c0d41a0330620c01702d0420800f81d03806c0d019)]
theorem table19 : correct roots z19.1 d19 k19 = true := by decide +kernel
theorem single19 : fast roots z19.1 z19.2 d19 k19 1 = true := by decide +kernel
def q19 := quick z19.1 z19.2 d19 k19 2
theorem step19_0 : (pairRows.take 40).all q19 = true := by decide +kernel
theorem step19_1 : ((pairRows.drop 40).take 40).all q19 = true := by decide +kernel
theorem step19_2 : ((pairRows.drop 40).drop 40).all q19 = true := by decide +kernel
theorem double19 : fast roots z19.1 z19.2 d19 k19 2 = true := by
  change pairRows.all q19 = true
  apply joinRows 40 step19_0
  apply joinRows 40 step19_1
  exact step19_2

theorem tray19 : OddFour.Cells.check roots z19.1 z19.2 d19 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19 single19 double19
theorem pass19 : certifyFull roots z19.1 z19.2 d19 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray19,by decide +kernel⟩
theorem ready19 : readyFull (base roots) (OddTwo.Small.colour z19.1) z19.2 := wordFull lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0xe02c0150aa0c928470356021242284104a0840e604c011321041882904144284458620c0144250450880c0150290500980b014), 8)
def d20 : Data := ⟨![[(0, 6), (3, 2), (4, 7), (6, 5), (8, 3)], [(1, 6), (2, 3), (5, 7), (7, 4), (8, 1)], [(1, 5), (4, 0), (5, 2), (6, 4), (7, 6)], [(0, 1), (2, 6), (5, 5), (6, 2), (8, 0)]], ![[[17], [24], [65]], [[130], [132], [66, 132]], [[18], [18, 40]], [[5], [33], [20, 33]]]⟩
def k20 : Cache := ![(recBits% 11 0x1f05e07c052ba554a14c29752aa5146a8c516a2944a8850ea18f11e13c0560ab1552a8538a614b294524a30cc196328570ad1582ac550a915029c5307c0f01a0338640bc1742d85a0b01582003f07c0f01b0350640c41802f0440841001f03c0740d81a),(recBits% 11 0x1f05e07c052ba554a694298528a394628950ea19429e43c6780ac1572ac550a694c296524a414628a330658c915c2b4558a91502985287c0f61e83c8780d019c330640bc1702d8590b015c2a83f07c0f01b0350660c41782e05a0881082003a0700d819),(recBits% 11 0x7c1f82f034b295d2aa534a14ba9652aa5146a8c516a2143a8650a790f09e02b0558aa95429c530a594928e518a28cb192320570ad1562a4540a50f81ec3d0680ce1902f05c0b21602b8550800fc1f03d0780d81a8340660c41782e05a0881082003a0700d81a),(recBits% 11 0x7c1f81f014ae95529a50a614ba96528a3946a8c516a2944a8850ea18f21e13c0560ab15429c530a594928e518660cb1902b8568ab1542a05307c0f61e43c0680cc1902f05d0b816c2d0590b015c2b04007e0f81b0350680cc190310600bc170210400780e81c)]
theorem table20 : correct roots z20.1 d20 k20 = true := by decide +kernel
theorem single20 : fast roots z20.1 z20.2 d20 k20 1 = true := by decide +kernel
def q20 := quick z20.1 z20.2 d20 k20 2
theorem step20_0 : (pairRows.take 40).all q20 = true := by decide +kernel
theorem step20_1 : ((pairRows.drop 40).take 40).all q20 = true := by decide +kernel
theorem step20_2 : ((pairRows.drop 40).drop 40).all q20 = true := by decide +kernel
theorem double20 : fast roots z20.1 z20.2 d20 k20 2 = true := by
  change pairRows.all q20 = true
  apply joinRows 40 step20_0
  apply joinRows 40 step20_1
  exact step20_2

theorem tray20 : OddFour.Cells.check roots z20.1 z20.2 d20 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20 single20 double20
theorem pass20 : certifyFull roots z20.1 z20.2 d20 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray20,by decide +kernel⟩
theorem ready20 : readyFull (base roots) (OddTwo.Small.colour z20.1) z20.2 := wordFull lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0xe02c0350aa049084703a06c0c582b0108a0b40c608c098022442884904144228440850c2148288500900c81882905009812017), 1)
def d21 : Data := ⟨![[(0, 3), (1, 2), (4, 6), (6, 8), (8, 4)], [(0, 6), (2, 3), (3, 7), (6, 2), (8, 0)], [(4, 8), (5, 6), (6, 3), (7, 5), (8, 2)], [(1, 4), (2, 5), (5, 8), (7, 7), (8, 3)]], ![[[66], [66, 129]], [[12]], [[384]], [[34], [130], [34, 384]]]⟩
def k21 : Cache := ![(recBits% 11 0x7c1f81f014aa94d28530a5d4b29451ca314528850ea18f21e23c2780ab1552a8538a514928e518658ca192320570ad1582a8548a814e1f03d8780d019c328640bc1742d0590b01582003f07a0f01b0350680c41802f05c0881082003c0740d81a),(recBits% 11 0x7c1f82f034ae94d28530a594a28e51aa3145a8a512a2143a863c8784f01582ac550a714c296524a394619832c648c815c2b4560ab1542a4538a60f81e43c0680ce1902f05d0b816c2d0580ae1582003f06c0d4190310600b81082003c0740e01b),(recBits% 11 0x3e0bc052ba554a54b295528a394628b512a1d432853c878cf01582ae554aa14e29a528a494828c514660cb194320570ac1542a0538a50f61e83c8680ce1983285e0ba1702d8590b015c2b04007e0f81e03606a0cc1903105e0b8168220420800f81e03a0700d81a),(recBits% 11 0x1f05e07c052ba534a14c296528a3945a8950ea18f21e13c0560ab95629c534a614b292520a394628a330658c915c2b4548a814c2943e07b0f41e43c0680cc1902f05d0b816c2c8580ae1582a84007e0f81e0350680cc1883005e0b4110210400740e019)]
theorem table21 : correct roots z21.1 d21 k21 = true := by decide +kernel
theorem single21 : fast roots z21.1 z21.2 d21 k21 1 = true := by decide +kernel
def q21 := quick z21.1 z21.2 d21 k21 2
theorem step21_0 : (pairRows.take 40).all q21 = true := by decide +kernel
theorem step21_1 : ((pairRows.drop 40).take 40).all q21 = true := by decide +kernel
theorem step21_2 : ((pairRows.drop 40).drop 40).all q21 = true := by decide +kernel
theorem double21 : fast roots z21.1 z21.2 d21 k21 2 = true := by
  change pairRows.all q21 = true
  apply joinRows 40 step21_0
  apply joinRows 40 step21_1
  exact step21_2

theorem tray21 : OddFour.Cells.check roots z21.1 z21.2 d21 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21 single21 double21
theorem pass21 : certifyFull roots z21.1 z21.2 d21 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray21,by decide +kernel⟩
theorem ready21 : readyFull (base roots) (OddTwo.Small.colour z21.1) z21.2 := wordFull lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0x3506484228430820740d646b09092114128190218230044888910210414820a1140228448880c41842885008c1142202a0500940d017), 1)
def d22 : Data := ⟨![[(1, 3), (2, 2), (3, 4), (6, 6), (8, 8)], [(4, 5), (5, 8), (6, 4), (7, 7), (8, 3)], [(2, 5), (4, 8), (5, 2), (6, 0), (8, 4)], [(0, 4), (1, 8), (5, 6), (7, 3), (8, 5)]], ![[[6]], [[96], [96, 264], [96, 384]], [[96]], [[129], [34, 129]]]⟩
def k22 : Cache := ![(recBits% 11 0x1f07e0bc0f80a574a69429852ca514728d518a254428750ca14f21e23c2780ac1562a8538a614b29251ca30cc196324570ad1582ac548a814e2985287c0f21e0340670cc1782e85c0b61642c0570ac1542003f0780d81a8330620c0168220420700d819),(recBits% 11 0x3e0bc0f80a554a69429852ca554a28e518a2d4528950ea18f21e32b0554aa14e29a52ca514828c514658ca1902b8560aa1522a0538a50f81ec3d0790ce1983285e0ba1702d8590ae1582003f07c0f41e03606a0d0198310600bc1702d0440840f81e03a0700d819),(recBits% 11 0x7c1781f014ae95529a50a614ba9652aa3946a8b514a254428750c790f09582ac554a714c296528a494728c514660cb192320570ad1562a8548a614a1f03d87a0f01a0338660bc1702d0590b015c2a84007c0f41b0350680cc1883005c0b41082003e0740e01b),(recBits% 11 0xf82f03e0295d2aa534a14c295528a394628a50ea18f19e13c0560ab9562aa550a714d298528a494728c330648c815c2b4550a91502983e07b0f21e0340660ca1902f05d0b81682c8580ae1582003f07c0f41e0350680c81883005e0b8110210400740e01b)]
theorem table22 : correct roots z22.1 d22 k22 = true := by decide +kernel
theorem single22 : fast roots z22.1 z22.2 d22 k22 1 = true := by decide +kernel
def q22 := quick z22.1 z22.2 d22 k22 2
theorem step22_0 : (pairRows.take 40).all q22 = true := by decide +kernel
theorem step22_1 : ((pairRows.drop 40).take 40).all q22 = true := by decide +kernel
theorem step22_2 : ((pairRows.drop 40).drop 40).all q22 = true := by decide +kernel
theorem double22 : fast roots z22.1 z22.2 d22 k22 2 = true := by
  change pairRows.all q22 = true
  apply joinRows 40 step22_0
  apply joinRows 40 step22_1
  exact step22_2

theorem tray22 : OddFour.Cells.check roots z22.1 z22.2 d22 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22 single22 double22
theorem pass22 : certifyFull roots z22.1 z22.2 d22 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray22,by decide +kernel⟩
theorem ready22 : readyFull (base roots) (OddTwo.Small.colour z22.1) z22.2 := wordFull lab tri pass22
def z23 : ℕ × Shade := ((recBits% 11 0x1c0324a4842184103a06b22642c8161212422815021823024488510820a2804488810e18830053092110158260300580a814), 5)
def d23 : Data := ⟨![[(2, 2), (4, 3), (5, 7), (7, 8), (8, 4)], [(2, 3), (3, 6), (4, 7), (6, 8), (7, 1)], [(0, 0), (1, 7), (4, 6), (5, 2), (8, 1)], [(1, 4), (3, 2), (5, 0), (6, 1), (8, 7)]], ![[[20], [384], [34, 384]], [[20], [132], [20, 40]], [[17], [18], [17, 34]], [[40]]]⟩
def k23 : Cache := ![(recBits% 11 0xf82f034ae95528530a594aa8e518a2d4528950ea14f21e33c2780ab9562aa538a694c296528a494828e518660cb192320570ad1542a4530a50f81ec3d0780d01982f05d0b81642c0570aa1001f83e07a0d81a0330640c01782e05a0881082003e0740e01a),(recBits% 11 0xf83f05e07c052ca574a94ba9651aa3145a8a510a1d431e43c4780ac1562aa538a614b294524a394628a32c650c815c2b4560ab15229c530a50f81ec3c0680ca1782e85b0b41602b0550800fc1f0360680c81883005e0b41082003e0740e01a),(recBits% 11 0x1f05e07c052ba554a69429852ea554a28e51aa3144a8850ea18f21e13c0560ab9562aa550a714d298528a494728c328648c815c2b0550a914e2983e07b0f21e0340670ca1902f05a0b01582003f07c0f41b0350680c81883005e0b81082003c0740e01b),(recBits% 11 0x1f07e0bc052ba554a14c29752ca554a28e51aa2d44a8850ea19429e43c2780ac1562aa538a614b29251ca28cc1902b8568ab1522a0530a50f81ec3d0780d019c330650c81782e85c0b215c2b0550800fc1e03606a0d01883005e0881001f03806c0d019)]
theorem table23 : correct roots z23.1 d23 k23 = true := by decide +kernel
theorem single23 : fast roots z23.1 z23.2 d23 k23 1 = true := by decide +kernel
def q23 := quick z23.1 z23.2 d23 k23 2
theorem step23_0 : (pairRows.take 40).all q23 = true := by decide +kernel
theorem step23_1 : ((pairRows.drop 40).take 40).all q23 = true := by decide +kernel
theorem step23_2 : ((pairRows.drop 40).drop 40).all q23 = true := by decide +kernel
theorem double23 : fast roots z23.1 z23.2 d23 k23 2 = true := by
  change pairRows.all q23 = true
  apply joinRows 40 step23_0
  apply joinRows 40 step23_1
  exact step23_2

theorem tray23 : OddFour.Cells.check roots z23.1 z23.2 d23 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table23 single23 double23
theorem pass23 : certifyFull roots z23.1 z23.2 d23 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray23,by decide +kernel⟩
theorem ready23 : readyFull (base roots) (OddTwo.Small.colour z23.1) z23.2 := wordFull lab tri pass23
def batch : Palette := [z20, z21, z22, z23]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0xe02c03802a0491846c85902c24248450520840a608c09132144248410620822c420620c214828850092120238320600a0130250480680a814), 0)
def d24 : Data := ⟨![[(0, 6), (1, 2), (4, 5), (5, 7), (8, 4)], [(3, 2), (5, 5), (6, 4), (7, 8), (8, 3)], [(0, 4), (1, 6), (2, 1), (4, 2), (8, 5)], [(3, 4), (5, 3), (6, 2), (7, 1), (8, 6)]], ![[], [[264], [65, 264], [96, 264]], [[6]], [[96], [10, 96]]]⟩
def k24 : Cache := ![(recBits% 11 0x3e0bc0f80a574aa94d28530a5d4b29551ca3545289510a1cf21e23c2560ab9562aa550a714c294524a4146198328648c815c2b0550a914e2983e07b0f21a0328640bc1742d0590b01582003f07a0f01b0350680c81882f05c0841001e03a0700d81a),(recBits% 11 0x7c1781f014aa94a9852ca554a28e518a2944a8750c790f19e02b0554aa14e29a52ca5149290514660cb1942b8560aa1522a0538a50f81ec3d0790d019c330650c81742e05b0b41642b8560aa1001f83e06c0d41a0330620c01782e0440840f81e03806c0d019),(recBits% 11 0x3e0fc1781f014ae95529a50a614ba9451aa314528950ea18f21e33c4780ac1572aa550a714d298528a414728c330658ca192320570ad1582a8548a814c1f03d0780d01943205e0b81682c8570ac0fc1e83c06c0d4190310600bc170220420740e01a),(recBits% 11 0x1f05e07c052ba554a54b295528a394628b514a25432853c6780ac1572aa550a714d296528a494828c514660cb1942b8568ac1542a4538a50f61e83c8680ce198328640bc1742e05a0b21602b8560aa1001f83e07a0d81a0330620c01782e0440841001f03a0700d819)]
theorem table24 : correct roots z24.1 d24 k24 = true := by decide +kernel
theorem single24 : fast roots z24.1 z24.2 d24 k24 1 = true := by decide +kernel
def q24 := quick z24.1 z24.2 d24 k24 2
theorem step24_0 : (pairRows.take 40).all q24 = true := by decide +kernel
theorem step24_1 : ((pairRows.drop 40).take 40).all q24 = true := by decide +kernel
theorem step24_2 : ((pairRows.drop 40).drop 40).all q24 = true := by decide +kernel
theorem double24 : fast roots z24.1 z24.2 d24 k24 2 = true := by
  change pairRows.all q24 = true
  apply joinRows 40 step24_0
  apply joinRows 40 step24_1
  exact step24_2

theorem tray24 : OddFour.Cells.check roots z24.1 z24.2 d24 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24 single24 double24
theorem pass24 : certifyFull roots z24.1 z24.2 d24 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray24,by decide +kernel⟩
theorem ready24 : readyFull (base roots) (OddTwo.Small.colour z24.1) z24.2 := wordFull lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0xe00a8724606c0c644c85612c1580829042063004488810a212420508a0116218420620c0148248440640c41802a04e0600b015), 8)
def d25 : Data := ⟨![[(0, 2), (1, 0), (5, 6), (6, 3), (8, 4)], [(3, 1), (4, 3), (6, 4), (7, 2), (8, 6)], [(1, 6), (2, 3), (5, 4), (6, 2), (8, 7)], [(0, 7), (3, 2), (4, 6), (5, 0), (7, 3)]], ![[[65]], [[384], [20, 384]], [[66], [20, 66], [40, 66]], [[40], [5, 40], [17, 40]]]⟩
def k25 : Cache := ![(recBits% 11 0x7c1f82f03e0295d2aa50a614ba96528a3946a8c514a2143a863c8784f01582ac554aa14e298528a4947198324640ae15a2a8548a814c1f03d87a0f21e0338660ca1902f05d0b81642c0570ac1001f83e07a0f01a8340640c41802f05c0881082003c0740e01a),(recBits% 11 0x3e0bc0d2ba554a54c29652aa514728c516a2944a8650a790f19e12b055caa95429c534a594a292520a314519832c650ae15a2b0558aa1522a0538a614a1f03d87a0d019c3205e0b81682c8580ae1001f83e07a0d81a8330620c01782e0440841001f03806c0d019),(recBits% 11 0x3e0fc1781f014ae95529a50a614ba96528a3946a8c516a254428650a790f09e02b0558aa14c296524a394628a330658c815c2b4558a91502985287c0f61e83c8780d019c3205e0b816c2c8580ae1582a83f07c0f01b0350660c41802f05c0b4110210400740e01b),(recBits% 11 0xf83f05e07c052ca554a14b295528a354628b514a2143a863c8788f09e02b055cab1552a8538a694c296524a3946194320570ac1562a8548a714c1f03d8780d019c328640bc1742d0590b01582003f07c0d81a8340640c41802f0440841001f03c0740e01a)]
theorem table25 : correct roots z25.1 d25 k25 = true := by decide +kernel
theorem single25 : fast roots z25.1 z25.2 d25 k25 1 = true := by decide +kernel
def q25 := quick z25.1 z25.2 d25 k25 2
theorem step25_0 : (pairRows.take 40).all q25 = true := by decide +kernel
theorem step25_1 : ((pairRows.drop 40).take 40).all q25 = true := by decide +kernel
theorem step25_2 : ((pairRows.drop 40).drop 40).all q25 = true := by decide +kernel
theorem double25 : fast roots z25.1 z25.2 d25 k25 2 = true := by
  change pairRows.all q25 = true
  apply joinRows 40 step25_0
  apply joinRows 40 step25_1
  exact step25_2

theorem tray25 : OddFour.Cells.check roots z25.1 z25.2 d25 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25 single25 double25
theorem pass25 : certifyFull roots z25.1 z25.2 d25 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray25,by decide +kernel⟩
theorem ready25 : readyFull (base roots) (OddTwo.Small.colour z25.1) z25.2 := wordFull lab tri pass25
def z26 : ℕ × Shade := ((recBits% 11 0x700541a8124e1142184103a06b22584b0108a0a412820c1181300440849062082885088a10a2102905109011c190300520a012816), 6)
def d26 : Data := ⟨![[(0, 7), (1, 8), (5, 1), (6, 0), (8, 2)], [(1, 5), (4, 7), (5, 0), (6, 8), (8, 4)], [(2, 3), (3, 8), (4, 4), (5, 2), (8, 0)], [(0, 1), (2, 7), (4, 2), (7, 3), (8, 5)]], ![[[66], [96], [33, 66]], [[34], [96], [17, 34]], [[24], [24, 33], [24, 132]], [[132], [384], [65, 132]]]⟩
def k26 : Cache := ![(recBits% 11 0x7c1f81f014ae9552952ea594aa9451ca354628950ea18f21e12b0554aa14c294524a394619832c648c815c2b4550a91502983e07a0f21e0340670cc1943205e0ba1682c8580ae1001f83e07a0f01b0350680c81802f05c0881001e03a0700d81a),(recBits% 11 0x7c1f82f03e0295d2aa50a614ba9652aa514728d518a254428650a790f01582ac554aa14e29852ca494728c330658c91902b4558a91502985287c0f61e0340670cc1902f05d0b81642b8550800fc1f03d06c0d41a0330620c01782e05a0881081f03806c0d019),(recBits% 11 0x1f07e0bc0f80a574aa9429852ca554728d518a2d4528850ea19429e43c4784f01582ae558aa94e29852ca514929051ca3145198328640ae1562a8548a714c1ec3c0680ce1942f05d0b61682c8580aa1001f83e06c0d41a03105e0b41082003e0740e01a),(recBits% 11 0x7c1781a574aa94298528a394628a512a1d431e43c6788f01582ae558a714d296528a414728c330658ca192320570ad1582ac550a914e2983e07b0f21e0340670c81782e85b0b21602b03f07c0f01b0340660c81883005c0881082003c0740e01b)]
theorem table26 : correct roots z26.1 d26 k26 = true := by decide +kernel
theorem single26 : fast roots z26.1 z26.2 d26 k26 1 = true := by decide +kernel
def q26 := quick z26.1 z26.2 d26 k26 2
theorem step26_0 : (pairRows.take 40).all q26 = true := by decide +kernel
theorem step26_1 : ((pairRows.drop 40).take 40).all q26 = true := by decide +kernel
theorem step26_2 : ((pairRows.drop 40).drop 40).all q26 = true := by decide +kernel
theorem double26 : fast roots z26.1 z26.2 d26 k26 2 = true := by
  change pairRows.all q26 = true
  apply joinRows 40 step26_0
  apply joinRows 40 step26_1
  exact step26_2

theorem tray26 : OddFour.Cells.check roots z26.1 z26.2 d26 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26 single26 double26
theorem pass26 : certifyFull roots z26.1 z26.2 d26 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray26,by decide +kernel⟩
theorem ready26 : readyFull (base roots) (OddTwo.Small.colour z26.1) z26.2 := wordFull lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0x380b00e0092308207323584b0508a104148210218222444485109210414820a2140224440610c01482804808a0a4130250360580a814), 2)
def d27 : Data := ⟨![[(0, 5), (1, 6), (3, 7), (4, 4), (8, 8)], [(2, 4), (5, 8), (6, 1), (7, 0), (8, 5)], [(4, 8), (5, 1), (6, 5), (7, 4), (8, 3)], [(0, 8), (1, 0), (3, 4), (4, 7), (8, 6)]], ![[[9]], [[96], [96, 130], [96, 384]], [[96], [24, 96]], [[9], [9, 18], [9, 66]]]⟩
def k27 : Cache := ![(recBits% 11 0x3e0fc0f80a574a69429852ea594aa9451ca3546289510a1d431e43c4784f01582ae558aa14e29a528a494828e518660cb1922b8568ac1542a4540a714c1f03c8780d01983285e0b81682c8570ac1001f83d0780d81a8320620c01082003c0740e01a),(recBits% 11 0x3e0bc0f80a574a69429852ca554628b514a25432853c878cac1572aa538a694b294524a414628a32c650c815c2b4560aa15229c5287c0f61e83c8780ce1983285e0ba16c2d0590b015c2b0550800f81e83606a0d0198320620c01782e05a0881082003a0700d81a),(recBits% 11 0x3e0bc0f80a574aa9429652aa514728b514a2543a853c8780ac1572aa550a714d296528a414628a330658c815a2b0550a915029c5287b0f41e4340670ca1782e85c0b21602b8560800fc1f03d0780d81a8340660c81883005e0b8168220420800f81d03806c0d019),(recBits% 11 0x1f05e07c052ba534a14c29752ca554a28e51aa3145289510a1d431e43c6784f01572ac554aa14e298528a494828e518660cb192320570ad1582a8548a814e1f03c8780d0198328640bc1702d0590ae1582003f0780d81a8320600b8110210400740d81a)]
theorem table27 : correct roots z27.1 d27 k27 = true := by decide +kernel
theorem single27 : fast roots z27.1 z27.2 d27 k27 1 = true := by decide +kernel
def q27 := quick z27.1 z27.2 d27 k27 2
theorem step27_0 : (pairRows.take 40).all q27 = true := by decide +kernel
theorem step27_1 : ((pairRows.drop 40).take 40).all q27 = true := by decide +kernel
theorem step27_2 : ((pairRows.drop 40).drop 40).all q27 = true := by decide +kernel
theorem double27 : fast roots z27.1 z27.2 d27 k27 2 = true := by
  change pairRows.all q27 = true
  apply joinRows 40 step27_0
  apply joinRows 40 step27_1
  exact step27_2

theorem tray27 : OddFour.Cells.check roots z27.1 z27.2 d27 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27 single27 double27
theorem pass27 : certifyFull roots z27.1 z27.2 d27 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray27,by decide +kernel⟩
theorem ready27 : readyFull (base roots) (OddTwo.Small.colour z27.1) z27.2 := wordFull lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B24


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0xe02c03802a154092703990ac258284104a083026008910b20c414820a214021430860094124240440640c4140270340600a814), 8)
def d28 : Data := ⟨![[(0, 5), (2, 2), (5, 1), (6, 0), (8, 6)], [(1, 6), (5, 7), (6, 1), (7, 4), (8, 2)], [(0, 6), (1, 2), (2, 7), (4, 4), (8, 1)], [(3, 4), (4, 2), (6, 6), (7, 5), (8, 3)]], ![[[33], [33, 264]], [[384], [10, 384]], [[17], [18], [6, 17]], [[24]]]⟩
def k28 : Cache := ![(recBits% 11 0x1f07e0bc0f80a554a69429852ea514728d518a2d4528950ea18f21e13c0560ab15429c530a594a29251ca30cc196324570ab1542a45407c0f61e83c8780d01983205e0ba1702d85a0b21602b03f07c0f01b0350660c81883005e0b8110210400740e01b),(recBits% 11 0x1f05e0295d2aa534a14c295528a394628b512a1d432853c878cf01582aa550a714d296524a414519832c650c815c2b4560a814e2943e07b0f41e43c0680ce198328640bc1742e0590b01582a84007e0f81e83606a0cc1883005e0b8168220420800f81d03806c0d019),(recBits% 11 0x1f07e07c052ba554a69429752aa514728d518a2944a8850ea18f21e33c4784f01582aa550a714d298528a494828c330658ca192320570ad1582a8548a814e1f03d0790f01a0328640bc1682b8560800fc1e8350680c81883005e0b81102103c0740e01a),(recBits% 11 0x1f05e07c052ba554a54c29652aa514628b514a2543a8650a78cf09e02b055caa94e29a52ca5149290518a28cc194324570ad1582ac550a915029c5287b0f41a0338660c81782e85c0b41642c0570aa1001f83d06c0d41a0330620c01782e0440800f81e03806c0d019)]
theorem table28 : correct roots z28.1 d28 k28 = true := by decide +kernel
theorem single28 : fast roots z28.1 z28.2 d28 k28 1 = true := by decide +kernel
def q28 := quick z28.1 z28.2 d28 k28 2
theorem step28_0 : (pairRows.take 40).all q28 = true := by decide +kernel
theorem step28_1 : ((pairRows.drop 40).take 40).all q28 = true := by decide +kernel
theorem step28_2 : ((pairRows.drop 40).drop 40).all q28 = true := by decide +kernel
theorem double28 : fast roots z28.1 z28.2 d28 k28 2 = true := by
  change pairRows.all q28 = true
  apply joinRows 40 step28_0
  apply joinRows 40 step28_1
  exact step28_2

theorem tray28 : OddFour.Cells.check roots z28.1 z28.2 d28 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28 single28 double28
theorem pass28 : certifyFull roots z28.1 z28.2 d28 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray28,by decide +kernel⟩
theorem ready28 : readyFull (base roots) (OddTwo.Small.colour z28.1) z28.2 := wordFull lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0x701d42a8124206b21640b0908a0a410819029122224408510920c2844488810e1883084b08c114220320600a8148280480680a814), 4)
def d29 : Data := ⟨![[(4, 2), (5, 6), (6, 1), (7, 0), (8, 3)], [(2, 6), (3, 8), (4, 3), (5, 7), (7, 1)], [(1, 0), (4, 1), (6, 2), (7, 7), (8, 6)], [(0, 0), (1, 1), (2, 8), (5, 5), (8, 7)]], ![[[96]], [[24]], [[66], [17, 66]], [[33], [10, 33]]]⟩
def k29 : Cache := ![(recBits% 11 0x1f05e07c052aa534a14c29652aa394628b514a2543a853c8780ac1572aa550a714d294524a414628a330658ca15a2b0550a915029c5287c0f61e8340660ca1782e85c0b61642c0570ac1001f83e07a0f01b0350680cc190310600b8168220420800f81e03806c0d019),(recBits% 11 0xf83f05e029652ba554a14ba9652aa354628b514a2143a863c8788f09e02b0558aa94e29a530a594929051ca3145198328640ae1562a8548a714a1f03d8680ce1942f05d0b41642b0550800fc1f0360680c81802f05a0881082003e0740e01a),(recBits% 11 0xf82f03e0295d2aa52a614aa9451ca3145a8750ca14f21e33c2560aa95429a52ca494828c514660cb192320570ad1582ac548a814e2985287b0f41e0340670cc1782e85c0b215c2a84007e0f81e83c06c0d0198310600bc168220420800f81d03806c0d019),(recBits% 11 0xf83f03e0295d2aa52a614ba95528a394628a512a2143a863c8788f09572aa550a714d298528a494828e518660ca192320570ac1542a45307c0f61e83c8780d019c3285e0ba1682c0570ac1001e83c06a0d0190310600bc1102103c0740e01a)]
theorem table29 : correct roots z29.1 d29 k29 = true := by decide +kernel
theorem single29 : fast roots z29.1 z29.2 d29 k29 1 = true := by decide +kernel
def q29 := quick z29.1 z29.2 d29 k29 2
theorem step29_0 : (pairRows.take 40).all q29 = true := by decide +kernel
theorem step29_1 : ((pairRows.drop 40).take 40).all q29 = true := by decide +kernel
theorem step29_2 : ((pairRows.drop 40).drop 40).all q29 = true := by decide +kernel
theorem double29 : fast roots z29.1 z29.2 d29 k29 2 = true := by
  change pairRows.all q29 = true
  apply joinRows 40 step29_0
  apply joinRows 40 step29_1
  exact step29_2

theorem tray29 : OddFour.Cells.check roots z29.1 z29.2 d29 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29 single29 double29
theorem pass29 : certifyFull roots z29.1 z29.2 d29 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray29,by decide +kernel⟩
theorem ready29 : readyFull (base roots) (OddTwo.Small.colour z29.1) z29.2 := wordFull lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0x380aa154192524210c0c642c8161a1242284104982220418829041442845008a11221442051094124240460640a81402604a0640c017), 3)
def d30 : Data := ⟨![[(2, 6), (5, 2), (6, 8), (7, 1), (8, 0)], [(2, 0), (3, 8), (4, 1), (6, 5), (7, 6)], [(0, 2), (3, 1), (5, 0), (7, 5), (8, 8)], [(1, 8), (4, 5), (5, 1), (6, 2), (8, 7)]], ![[[68], [68, 264]], [[24], [68], [9, 68]], [[129], [264], [129, 264]], [[18], [18, 68], [18, 96]]]⟩
def k30 : Cache := ![(recBits% 11 0x3e0bc0f80a574aa9429852ca554728c514a1d432853c878cf01582aa534a594a292520a314519832c650c815c2b4560a915029c5287b0f41e43c0680ce1982f05d0b816c2d0590b015c2b0550800fc1f03d06c0d41a0330640c41802f05c0881082003e0740e01a),(recBits% 11 0xf83f05e07c052ca574aa9429752ca5546a8c516a294428750c790f11e13c0560aa94e29852ca494728c514660cb194320568ac1562a8548a814e2985287c0f61a0338650bc1742d85a0b21602b0550800fc1f0360680c81802f05a0881082003e0740e01b),(recBits% 11 0x7c1781f014ae9529852ca554a28e518a2d44a863c878cf09e02b055cab15429c534a594a292520a394619832c640ae15a2ac550a91502983e07b0f01a0338660ca1782e85c0b61682c8580ae1582003f07c0f01b0340640c41802f0440841001f03c0700d81a),(recBits% 11 0x3e0fc1781f014aa94d2852ea594aa9451ca3145a89510a1d432853c8784f01582aa550a714c29651ca3145196324640ae15a2ac548a814c2943e07b0f41e0340660c81742e0590b015c2a84007e0f81e83c06c0d41a0310600bc1702d0440841001f03a0700d81a)]
theorem table30 : correct roots z30.1 d30 k30 = true := by decide +kernel
theorem single30 : fast roots z30.1 z30.2 d30 k30 1 = true := by decide +kernel
def q30 := quick z30.1 z30.2 d30 k30 2
theorem step30_0 : (pairRows.take 40).all q30 = true := by decide +kernel
theorem step30_1 : ((pairRows.drop 40).take 40).all q30 = true := by decide +kernel
theorem step30_2 : ((pairRows.drop 40).drop 40).all q30 = true := by decide +kernel
theorem double30 : fast roots z30.1 z30.2 d30 k30 2 = true := by
  change pairRows.all q30 = true
  apply joinRows 40 step30_0
  apply joinRows 40 step30_1
  exact step30_2

theorem tray30 : OddFour.Cells.check roots z30.1 z30.2 d30 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30 single30 double30
theorem pass30 : certifyFull roots z30.1 z30.2 d30 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray30,by decide +kernel⟩
theorem ready30 : readyFull (base roots) (OddTwo.Small.colour z30.1) z30.2 := wordFull lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0x1c0150a48c2284308207ac258084908a104128210320530460488910212410508a011418429051094124240450880cc1502904c0900c016), 6)
def d31 : Data := ⟨![[(0, 2), (4, 0), (5, 7), (7, 8), (8, 5)], [(1, 5), (2, 0), (4, 8), (5, 1), (7, 2)], [(2, 5), (5, 8), (6, 7), (7, 4), (8, 0)], [(1, 0), (3, 4), (4, 1), (6, 8), (8, 3)]], ![[[33], [33, 384]], [[6], [6, 24]], [[132], [33, 132]], []]⟩
def k31 : Cache := ![(recBits% 11 0xf82f03e0295d29a50a614aa9451ca3145a8a512a1d431e43c6784f01582ae558aa95429c534a614b292520a394619832c648c815c2b4558aa1522a03e07b0f41a0338660c81782e85a0b21602b84007c0f41e03606a0d0198320600bc170220420800f81e03a0700d81a),(recBits% 11 0xf82f03e029652ba554a69429752ca5146a8c516a2143a8650a790f11e13c0560ab9562a8534a614b29251ca3145198328648c815c2b0558a914e2943d8790f01a0338640bc1742d8590b01582a84007e0f01b0350680cc1883005e0b81102003a0700d819),(recBits% 11 0xf82f03e0295d29a50a614aa8e518a2d4528950ea19429e43c6780ac1572aa538a694b294524a414628a330658ca1902b8560aa15029c5287c0f61e83c8780d019c330650bc1742d85a0b21602b8560aa1001f83e06c0d41a0330640c41802f05c0881082003e0740d81a),(recBits% 11 0x1f07e07c052ba554a14c29752ca554a28d518a2d44a8850ea19429e43c4784f01562aa550a714c296524a3145196328640ae15a2b0548a814e2983e07b0f01a0338650c81782e85b0b01582a84007c0f01b0350680c41802f05a0881081f03a0700d819)]
theorem table31 : correct roots z31.1 d31 k31 = true := by decide +kernel
theorem single31 : fast roots z31.1 z31.2 d31 k31 1 = true := by decide +kernel
def q31 := quick z31.1 z31.2 d31 k31 2
theorem step31_0 : (pairRows.take 40).all q31 = true := by decide +kernel
theorem step31_1 : ((pairRows.drop 40).take 40).all q31 = true := by decide +kernel
theorem step31_2 : ((pairRows.drop 40).drop 40).all q31 = true := by decide +kernel
theorem double31 : fast roots z31.1 z31.2 d31 k31 2 = true := by
  change pairRows.all q31 = true
  apply joinRows 40 step31_0
  apply joinRows 40 step31_1
  exact step31_2

theorem tray31 : OddFour.Cells.check roots z31.1 z31.2 d31 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31 single31 double31
theorem pass31 : certifyFull roots z31.1 z31.2 d31 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray31,by decide +kernel⟩
theorem ready31 : readyFull (base roots) (OddTwo.Small.colour z31.1) z31.2 := wordFull lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B28
