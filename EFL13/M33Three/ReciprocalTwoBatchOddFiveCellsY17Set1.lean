module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x38070050b8c518603404640b0960ac042282904206302600a0912220418828a2140228428510a011c1902904a0900d0190280380680c), 6)
def d16 : Data := ⟨![[(3, 8), (4, 1), (6, 7), (7, 0), (8, 2)], [(1, 1), (3, 0), (4, 4), (5, 8), (8, 7)], [(1, 3), (2, 7), (6, 0), (7, 8), (8, 1)], [(0, 0), (3, 7), (4, 5), (5, 1), (6, 4)]], ![[[80]], [[18], [34]], [[384], [68, 384]], [[40], [40, 129]]]⟩
def k16 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e8350552ca554a28e518a2d4528950ea19429e43c6784f0193320560ab9552a8524a414628a330658ca1922b8568ac1562a8540a714c294340670cc1902f05c0b41642c0570800fc1f03d06a0d0198310600bc170220420800f81e03a0700d8190260480800f),(recBits% 11 0x7c1f82f03e0284507a0d4154c29752ca554a28e51aa3145a89510a19429e43c4784f0194326644c81582ae558aa954292520a394628a330650c815c2ac548a714c294340670ca1902f05d0b21582a84007e0f01b0350680c41802f05a0881082003e0740e01b03404808810),(recBits% 11 0x3e0bc0d08a0f41a82a9852ca514728c516a2543a8650a790f19e132864cc89902b055caa149290518a28cc196328648c815c2b4560ab1522a0538a614a1a0338660bc1742d8590ae1582a84007e0f81e03606a0d0198310600bc170220420800e01b03204c09011),(recBits% 11 0x3e13c1f82f03e0284d08a0ca614ba9652aa514728d516a294428750c788f09e0326644c81572aa550a414728c330640ac1562a8548a714c1a0338650c81782e85b0b21602b03f07c0f01b0350680c81883005e0881082003e0780e81b03404c09011)]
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
def z17 : ℕ × Shade := ((recBits% 11 0x700d0aa112423146180d01602322582b0109210414824c0942282500899041442845008b10c1282283104e0680c81802c0540680c), 4)
def d17 : Data := ⟨![[(0, 5), (3, 3), (4, 1), (6, 6), (7, 8)], [(1, 2), (3, 5), (4, 8), (5, 0), (7, 1)], [(2, 3), (3, 1), (4, 5), (5, 6), (8, 0)], [(1, 1), (5, 5), (6, 3), (7, 7), (8, 8)]], ![[[9], [65], [9, 80]], [[10], [34], [34, 132]], [[20], [20, 40]], [[34], [34, 80]]]⟩
def k17 : Cache := ![(recBits% 11 0xf83f05e07c0509a1141e8329752ca554628b514a2143a863c8788f09e0328644c81562aa550a494619832c650c815a2b0558aa1522a0538a60d019c328640bc1742d85a0b21602b04007e0f81e03606a0d01903005e0881082003e0780e81b03404c09011),(recBits% 11 0x3e0fc1781a1342283d06a0aa5d4b29451aa3145a8750ca14f21e23c2650c9991320560ab9552a8520a394628a330650c815c2ac548a714c294340650c81782e85b0b21602b04007e0f81b0340620c0168220420800f81d03806c0d01902604808810),(recBits% 11 0xf83f05e07c0508a0f41a82a9852ea554728c516a294428750ca14f21e23c2780ca193322640ac1572ac554a494828e514660ca1902b8560ab1542a4538a614a19c3285e0ba16c2d0590b01582a84007e0f81a8340640c41802f05a0881082003e0740d81a02604808810),(recBits% 11 0x3e0bc0f80a0f41a82a9852ca514728c516a2543a8650a790f19e0328644c81572aa550a494828c330650c815a2b0548a814e294340670cc1943205e0ba1702d8590b015c2b0550800fc1f03d0780d81a8340660c01782e05a0881001f03a0700d81a03204c09010)]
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
def z18 : ℕ × Shade := ((recBits% 11 0x342e49461808c89902c2582b0108a10412818c0112222414820a11402284408610a1482804a08e0c01502902a0380680c), 2)
def d18 : Data := ⟨![[(3, 7), (4, 6), (5, 0), (6, 4), (7, 8)], [(1, 1), (3, 8), (4, 3), (7, 6), (8, 7)], [(2, 7), (3, 4), (4, 1), (5, 8), (8, 6)], [(1, 3), (2, 8), (6, 7), (7, 1), (8, 5)]], ![[[80]], [[10]], [[12], [12, 33]], [[132]]]⟩
def k18 : Cache := ![(recBits% 11 0x7c1f81f0142684507a0d4154ba9652aa5146a8c516a2943a8650a790f09e0328640ac1562a8524a394628a330658c915c2b4558aa1522a0528680ce1983205e0b81682c0570aa1001f83e07a0d81a8340620c01702204207c0f01d03806c0d01902604808810),(recBits% 11 0x7c1781f0142283d06530a554a28e518a2d44a8750ca14f21e33c4784ca193322640ac1562aa550a494828c514660cb1902b8568ac1562a4538a614a1a0338650c81782e85b0b21602a84007e0f81b0340620c01782d0440841001f03a0700d81a03204808810),(recBits% 11 0x3e0fc1781f0142283505530a5d4b29551ca354628b514a254428750a790f09e032864cc89902ae558aa94929051ca3145198328640ae1582ac550a714c294340670ca1782e85a0b21582a84007e0d41a0320620c01782d0440841001f03a0700d81a02604808810),(recBits% 11 0xf82f03e0283d06a0aa614b28e518a2d44a8750ca14f21e13c0650c9991320560ab954292520a30cc196328648ad1582ac548a814e298528670cc1902f05d0b816c2c8580ae1542003e0780d81a8340660c41802f05c0b4110210400740e01b03204c09010)]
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
def z19 : ℕ × Shade := ((recBits% 11 0x380700509925242314618c101161a1041482503182302600a0940226418820a111421842852094120228320620a01381602a0500680c), 5)
def d19 : Data := ⟨![[(2, 3), (4, 1), (5, 0), (6, 4), (8, 8)], [(1, 7), (4, 6), (5, 3), (7, 2), (8, 0)], [(0, 0), (3, 4), (6, 1), (7, 7), (8, 6)], [(1, 8), (4, 0), (5, 1), (6, 6), (8, 4)]], ![[[20], [68], [80]], [[130], [384]], [[129], [257]], [[34], [34, 80]]]⟩
def k19 : Cache := ![(recBits% 11 0xf83f05e0684507a0aa614ba9651ca354628b514a2543a8650a790f09e0328648ab15529251ca314519832c648c815c2ac550a9150298528680cc1782e85c0b41642c0570aa1001f83e07a0d81a8340640c01782e05a0881081f03a0700d81a02604808810),(recBits% 11 0x7c0f80a1141e83505530a594aa9451ca3144a8750ca14f21e33c2650c99902b055cab1552a8524a414728c514660c91902b8568ab1522a0528680ce1983205e0ba1702c8570aa1001f83e0780d81a8340660c41802f05c0b41082003e0740e01b03404c09010),(recBits% 11 0x3e0bc0f80a114194c295528a3145a8a512a1cf21e13c0650c9991320560ab9552a8524a414619832c650c815c2b4560aa15029c530680ce1983205e0ba1702d85a0b21602b85607e0f81e03606a0c81883005e0881082003e0740d81a02604808810),(recBits% 11 0xf83f05e07c0508a0d4154c29752aa514728c516a2143a8650a790f09e0328648c81582ac554a494728c514660cb192320568ab152298528670cc1902f05d0b81642c0570aa1001f03d0780d81a8330620c01782e0440841001d03806c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0xe01a1124a484628c318202c04642c81612c14248450820b40c608c098028244c831051122204204a08c1101902904e0680c815), 4)
def d20 : Data := ⟨![[(2, 1), (3, 6), (5, 2), (6, 5), (8, 0)], [(1, 5), (3, 1), (4, 3), (7, 0), (8, 8)], [(1, 7), (2, 3), (4, 1), (5, 8), (8, 6)], [(0, 7), (3, 5), (4, 8), (6, 0), (7, 1)]], ![[[40], [40, 68]], [[130]], [[6], [34], [6, 33]], [[9], [17]]]⟩
def k20 : Cache := ![(recBits% 11 0x7c1f81f0142283d06a0aa614ba9652aa3946a8c516a2944a8850ea19429e43c2780ca191320560ab15529251ca28cb1902b8568ab1542a4540a60ce1983285e0ba1702d85a0b215c2b0550800fc1f03606a0c81883005e0b4110210400740e01a0240440800f),(recBits% 11 0x3e0bc0f80a1141a82a9852ca554a28c516a2543a8650a790f19e23c2780ca193322640ab9562aa550a494828e518a28cc194320570ad1562a4540a714a1a0328640bc1742d8590b01582003f07c0f01b0350680c01782d0440841001f03a0700d81a03204c08810),(recBits% 11 0xf83f05e07c0508a0f4154c29752ca394628b512a2143a8650a790f11e132864cc89902b0558aa14828e518a28cc194324640ae1582a4530a50d019c3205e0ba16c2c8580ac1542003f07c0f01b0350680cc1882f05c0b41082003a0700d81902604808810),(recBits% 11 0x3e0fc1781f0142684507a0ca5d4b29551aa2d4528850ea18f21e23c2650c89902b0554aa14928e518660ca1902b8568ac1562a8540a714c1a0328640bc1742d85a0b21602003f07c0f01b0350680c8188300440841001f03c0740e01b03404c08810)]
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
def z21 : ℕ × Shade := ((recBits% 11 0xe00a15422494918c2c8909a0941081902181300508a0912222440828a3114224440840a214025047060098128240320580700d), 7)
def d21 : Data := ⟨![[(2, 5), (4, 1), (5, 4), (6, 8), (7, 2)], [(0, 3), (3, 5), (5, 2), (6, 1), (8, 4)], [(1, 1), (3, 3), (4, 5), (6, 0), (8, 8)], [(1, 8), (2, 0), (5, 5), (7, 6), (8, 3)]], ![[[132], [18, 132], [33, 132]], [[33], [65], [96]], [[10], [10, 17]], [[130], [132], [96, 132]]]⟩
def k21 : Cache := ![(recBits% 11 0x1f07e0bc0509a1141e8350552ca5546a8c516a294428750c790f09e0328648c81582ac554a394628a330648c815c2b4558aa1522a0528680ce1982f05d0b41642b8550800fc1f03606a0d0198320620c01782e05a0841001f03a0700d0130240440800f),(recBits% 11 0x1f05e07c0508a0f4194c29752ca554a28e51aa3145a89510a1cf21e1328648c89902b0558aa954292518660cb1902b8568ab1542a4530680ce1983285d0b816c2d0590b015c2b04007c0f01b0350680c81883005e0881081f03c0700d81a02604808810),(recBits% 11 0xf83f05e0683d06a0aa5d4b295528a3946a8c512a21432853c8788f0194322640ac1562aa550a494728c514658ca1902b8568ac1562a4540a714c1a0338640bc1742d8580ac1542003f07c0d81a0310600bc168220420800f81d03806c0d01902604808810),(recBits% 11 0x1f05e07c0508a0f4154c296518a2d44a8650a78cf09e0328648c89902b055cab154292520a394628a330658c915c2b4558a9150298528670cc1902f05d0b816c2c8580ae1582003f07c0f01b0350680c41802f05c0b4110210400740e01b03204c08810)]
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
def z22 : ℕ × Shade := ((recBits% 11 0x701d0aa1324230c6080ac8990b2042282904206304600a09071442244408610a1482804b0880c81882804c0900d0150280380680c), 6)
def d22 : Data := ⟨![[(0, 0), (5, 2), (6, 4), (7, 1), (8, 7)], [(2, 8), (3, 0), (4, 4), (6, 3), (8, 5)], [(3, 2), (4, 7), (5, 8), (7, 3), (8, 4)], [(1, 2), (3, 8), (5, 7), (6, 1), (8, 0)]], ![[[129], [257]], [[20], [68]], [[40], [384], [80, 384]], [[10]]]⟩
def k22 : Cache := ![(recBits% 11 0xf82f03e0284507530a594a28e518a2d4528950c790f19e032864cc81582ae554a494828c330658c815c2b4560aa1522a0538680ce198328640bc1742e05b0b41642b8560800fc1f03d0780d81a0330640c41802f05c0881081f03c0740e01b03404808810),(recBits% 11 0x1f07e0bc0d08a0f41a82a9852ea594aa8d518a2d45289510a19429e23c2780ca191320560ab14928e518660cb1902b8560ab1542a4540a714c294338650bc1742d8590b01582a84007e0f81b0350680c81802f05a0881081f03a06c0d0130240440800f),(recBits% 11 0x3e07c0508a0f4194c29652aa394628b514a1d432853c878cf09e032864cc91582ae558aa954292520a3145196324570ab1542a4540a614a1a0338660c81782e85a0b21602b8550800fc1f03d06c0d41a0330620c01782e0420800f81e03a06c0d0190260480880f),(recBits% 11 0x3e0fc1780a1141e8329852ea594aa8e51aa3145a89510a1d432853c8784f0194324644ab1552a8524a394519832c640ae15a2ac548a814c294340670cc1943205e0ba1702c8570ac1542003f07c0f01b0340620c01782d0440841001f03a0700d81a03204c09010)]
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
def z23 : ℕ × Shade := ((recBits% 11 0x380b00d0aa1118603b21640b0d0921041482504204304604a111320a280448861081442804608a110190310600a8130250300580680c), 5)
def d23 : Data := ⟨![[(3, 8), (4, 1), (6, 7), (7, 0), (8, 4)], [(3, 0), (4, 6), (5, 3), (7, 2), (8, 1)], [(1, 6), (2, 2), (5, 4), (6, 0), (8, 7)], [(1, 8), (5, 7), (6, 1), (7, 4), (8, 3)]], ![[[80]], [[40], [384], [40, 384]], [[34], [96], [12, 96]], [[130]]]⟩
def k23 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e8329852ca554a28e516a2944a8750a790f19e13c064cc81582ae554a494828c514660cb1942b8568ac1562a8548a814e298528680ce1983205e0b81682c8580aa1001f83d06a0d0198310600bc170220420800f01c0360680c8130240440800f),(recBits% 11 0x1f05e0284507a0d4154c29652aa514728c516a2943a8650a790f19e032864cc91902b055cab1552a8524a394628a32c648ae1562a8548a814c294340670c81782e85c0b21602b8550800fc1f03d06c0d41a0330620c01782104007c0f01d03806c0d0190260480800f),(recBits% 11 0x3e0fc1781a1141e83505530a5d4b29451aa3145a89510a1d432853c8784ca191320560ab15429251ca28cc196324640ae15a2a4540a614a1a0338660c81782e05b0b015c2b05507e0f81e03606a0cc1883005e0b8110210400740e01902604808810),(recBits% 11 0x1f05e07c0508a0f4194c29652aa514728c512a19429e43c6780ca191320560ab955292520a314519832c640ae15a2b0548a814e294338660ca1902f05d0b816c2c8580ae1542003f07c0f01b0340660c41802f05c0b41102103e0740d81a03204808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0x380b00e00a1324a4846280d015902c3424814c0980284504a0107142228420520a2124240330540a4130250480680c81802a0500700c), 2)
def d24 : Data := ⟨![[(1, 8), (3, 3), (6, 6), (7, 5), (8, 1)], [(1, 1), (5, 0), (6, 5), (7, 3), (8, 8)], [(3, 5), (4, 1), (5, 6), (6, 4), (8, 0)], [(0, 4), (3, 0), (4, 5), (7, 6), (8, 3)]], ![[[10], [10, 384]], [[96], [130], [65, 130]], [], [[17], [257], [17, 384]]]⟩
def k24 : Cache := ![(recBits% 11 0x3e0bc0f80a1141a82a9852ca554a28e518a2d44a8750ca14f21e33c0650c9991320560ab9552a8524a414619832c650c815c2b4560ab15029c530a50d019c328640bc1742e0590b015c2b0550800fc1f03606a0c41802f05a0881082003e0740e01b03204c08810),(recBits% 11 0x3e0bc0f80a1141e83505530a594aa9451ca3144a8750ca14f21e032864cc89902b055caa14828c514660cb194320570ad1582a4540a70d019c330650c81782e05b0b21602b85507e0f81e83c06c0d41a0330620c01782e05a0881082003e0740d81a03204c09010),(recBits% 11 0xf83f05e07c0508a0d4154c29652aa5146a8c516a2944a8850ea19429e43c2780ca192320558aa95429251ca314519832c648ae1562a8548a814a1a0338640bc1742e05a0b015c2a84007e0f81e83606a0cc1883005e0b81102104007c0f01d03806c0d01902604808810),(recBits% 11 0x3e0bc0f80a0f4194c29652aa394628a512a1d431e33c4784f0194326644c81582ae558aa14929051ca30cc196328640ae15a2b0558a915029c530680ca1902e85b0b41642c04007e0f81e0360680c81883005e0881082003e0780e01b03404c09010)]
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
def z25 : ℕ × Shade := ((recBits% 11 0x1c0524a48c628c318202c04640b0d08a09410819021823005048891020e2845008a10c21442050094124158250340600b00c), 0)
def d25 : Data := ⟨![[(1, 7), (3, 5), (4, 3), (6, 4), (8, 1)], [(2, 7), (3, 6), (4, 5), (5, 2), (8, 8)], [(2, 8), (5, 1), (6, 7), (7, 6), (8, 2)], [(1, 2), (3, 4), (6, 6), (7, 7), (8, 5)]], ![[], [], [[132], [33, 132], [96, 132]], [[384], [18, 384], [80, 384]]]⟩
def k25 : Cache := ![(recBits% 11 0x1f05e07c0508a0d4154c29752ca554a28e51aa2d44a8850ea14f21e23c0650c89902b0554aa14928e518a28cc196320570ac1562a4540a714c19c328640bc1742d8590b01582a84007e0f81e03606a0d01883005e0b4110210400740d81a03204808810),(recBits% 11 0x3e0fc1781f0142283d06a0aa614b29551ca354628b514a254428650a790f09e0328644c81582ae558aa94828e518a28cc194320570ac1562a8548a714c1a0338650bc1742d0590b01582a84007e0f81a8340640c41782d0440840f81d03806c0d0130240440800f),(recBits% 11 0x1f05e07c0508a0f41a82a9652aa394628b514a2543a8650a790f19e0326644c81582ae554a494828c330658ca1902b8568ac1542a4540a50d019c3305e0b816c2d0590b015c2b0550800fc1f03d06c0d41a0330600bc1702d0440841001f03a0700d81a0260480880f),(recBits% 11 0x7c1780a1141e83505530a594aa8e518a2d43a8650a78cf09e032864cc89582ae554aa149290518a28cc196328640ae15a2b0548a714c294340670cc1943205e0ba16c2c8580ae1582a84007e0f81e03606a0d01883005e0841001f03a0700d81902604808810)]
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
def z26 : ℕ × Shade := ((recBits% 11 0x380b0050992524630405808c85902c2582b0108207300508891101122204304b08c1101982a0500940d01602a0500700d), 1)
def d26 : Data := ⟨![[(1, 7), (3, 4), (4, 2), (6, 6), (8, 0)], [(2, 2), (3, 7), (5, 8), (7, 6), (8, 4)], [(3, 6), (4, 3), (5, 2), (7, 4), (8, 8)], [(2, 3), (4, 6), (5, 5), (6, 7), (7, 2)]], ![[[80], [80, 130]], [[12], [12, 384]], [], [[68]]]⟩
def k26 : Cache := ![(recBits% 11 0x3e0fc1781f0142283d06a0aa614ba9652aa5146a8c516a254428750ca14f21e23c2780ca1902b0558aa95428e518a28cb194320570ad1582ac548a814e294338650c81782e85b0b21602b0550800fc1f03c06c0d41a0310600b4110210400740e01b03404c08810),(recBits% 11 0x1f05e07c0508a0f41a82a9852ca554728c516a2944a8650a790f19e13c064cc9191320560ab9562aa524a414728c514660cb1902b8568ab1542a0530a50d019c330650bc1742d85a0b21602b8560aa1001f83606a0d0190310600bc1082003e0740e01b0260440800f),(recBits% 11 0xf82f03e0284507a0aa614b295528a394628b514a1d432853c878cf09e0328648c81582ae558aa954292520a394628a330658c915c2b4550a914c294340670cc1902e85c0b41642c0570aa0fc1f03d06c0d41a0330620c01702204007c0f01d03806c0d01902604808810),(recBits% 11 0x7c1f81f0142684507a0ca5d4b29551aa3145a8a510a1d432853c8784f0194324640ac15529251ca314519832c648c815c2b4558a9150298528680ce1982f05d0b81682c8580aa1001f83e07a0d81a8330640c01782e05a0881082003e0740d81a0260480880f)]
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
def z27 : ℕ × Shade := ((recBits% 11 0x1c05806854938c318202b2142284105209410818c0142280448888a21422804508910a2102804b08c114220320540a0130250320580a00c), 3)
def d27 : Data := ⟨![[(3, 0), (4, 4), (6, 7), (7, 8), (8, 1)], [(1, 0), (2, 7), (3, 8), (5, 4), (8, 5)], [(4, 6), (5, 2), (6, 8), (7, 1), (8, 0)], [(0, 8), (2, 0), (4, 2), (7, 5), (8, 7)]], ![[], [[10], [12], [40]], [[96], [384], [96, 384]], [[5], [17], [257]]]⟩
def k27 : Cache := ![(recBits% 11 0xf82f03e0284507a0d4154c29652aa514728b514a2543a853c6784f0194326640ac1572aa550a494828c330658c915c2b4560ab1542a4540a714c294338660c81782e05a0b21602a84007e0f81b0350680cc1883005e0b81102104007c0f01d03806c0d0190240440800f),(recBits% 11 0xf83f05e07c0508a0f41a82a9852ea594a28e51aa3144a8750ca14f21e23c2780c9992322640ac1572ac550a494828e518660c815c2b0558a914e298528680ce1983205e0ba16c2c8580ae1542003c06a0cc1883005c0b4110210400700d81902604808810),(recBits% 11 0x1f05e0684507a0aa614b295528a394628b514a2543a8650a790f0194326644ac1572aa520a314519832c650c815c2b4560a915029c528680cc1942f05d0b61642c0570ac1001f83e07a0f01b0350680cc190310600bc170220420800f01d03806c0d0190260440800f),(recBits% 11 0x3e0bc0f80a114194c296528a3145a8a512a1d431e43c6788f09e0328644c81582ae558aa14929051c658ca192320570ad1582ac550a915029c530680ce1902f05d0b61602b04007e0f81e0360680cc190310600bc170220420780e81b02604808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B24


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0x70050aa1124e31405644c8560ac042282904a08304604c011020c224420520a012c230450880c8188300520a01302402a0500700d), 3)
def d28 : Data := ⟨![[(1, 1), (2, 6), (5, 4), (7, 8), (8, 0)], [(2, 4), (4, 2), (5, 5), (6, 8), (8, 6)], [(0, 8), (3, 1), (4, 6), (6, 2), (7, 5)], [(3, 2), (4, 1), (5, 6), (7, 4), (8, 7)]], ![[[6], [384]], [[20]], [[9], [9, 80]], [[384], [34, 384], [40, 384]]]⟩
def k28 : Cache := ![(recBits% 11 0xf82f0342283d06a0aa614b29451ca3145a8750ca14f21e33c2780c9992322640ac1572ac524a414628a32c648c815c2b4558a9150298340670cc1902f05c0b61642c0570ac1542003f07c0f01b0350680cc1883005e0b8168210400740e01b03204c09011),(recBits% 11 0xf83f05e07c0508a0f4154c29752ca3946a8c516a2944a8850ea19429e43c2780ca192320560ab15529251ca30cc196324640ae15a2a8548a814c294340670bc1702d0590b015c2a84007e0f81e83606a0d0198320620c01702d0440841001f03a0700d81a0240440800f),(recBits% 11 0x3e0fc1780a1341e8329652aa5146a8c516a294428750c790f11e13c0650c89902b0558aa14928e518660cb194320570ac1562a8548a814e19c328640bc1742d8590b01582003f07c0f01b0350680c81802f0440841001f03c0740e01b03404c09010),(recBits% 11 0x3e0bc0508a0f4194c29652aa3145a8a512a1d432853c6784f0194326648c81582ae558aa14928e518a28cc196324570ad1562a4540a50d019c330640bc1742e05a0b015c2a83f07c0f41b0350680cc1883005e0b81102104007c0f01d03806c0d0190260480800f)]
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
def z29 : ℕ × Shade := ((recBits% 11 0xe02c038028446380cc8990ac242484104a04302600a1140224418829041422284488810c21028049090114190310600a81402504806c0b015), 1)
def d29 : Data := ⟨![[(2, 3), (4, 7), (6, 2), (7, 0), (8, 6)], [(0, 8), (1, 6), (6, 0), (7, 3), (8, 5)], [(1, 4), (2, 2), (3, 0), (4, 6), (5, 8)], [(3, 4), (4, 0), (5, 6), (6, 8), (8, 2)]], ![[[384], [68, 384], [96, 384]], [[3], [3, 132], [3, 384]], [[6], [40], [18, 40]], [[40], [40, 80]]]⟩
def k29 : Cache := ![(recBits% 11 0xf82f0142283d06a0aa614b29551ca2d4528950ea19429e43c6784ca193320560ab955292520a28cc196324640ae15a2b0550a915029c530a50d019c3305e0ba1702c8580aa1001f83e06c0d41a0330640c41802f05c0881082003e0700d81a0260440800f),(recBits% 11 0x3e0bc0f80a1141e8329652aa514728c514a2543a863c8784f0193322640ac1572aa550a494828c330658ca192320570ad1582a8540a714c1a0338660ca1902f05c0b41642c0570ac1001f83e07a0f01a8340640c41782e0440841001d03806c09812),(recBits% 11 0xf84f07e0bc0f80a1342283d06530a5d4b29451ca3546289510a1d432853c6788f09e0328648c89902b055cab14929051ca3145196320568ac1562a0538a614a1a0330640bc1702d8590ae1542003f0780d81a8330620c01702d0420800e81b03204c09010),(recBits% 11 0x3e0fc1781f0142283d06530a5d4b295528a354628b514a254428750ca14f21e13c0650c91902b0558aa94928e518a28cb1922b8568ab1542a4540a614a1a0338660c81782e85c0b41602b8550800fc1f03d06c0d41a0330620c01782e0440800f81e03a0700d0190260480880f)]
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
def z30 : ℕ × Shade := ((recBits% 11 0xe00a154268446380d01191321584b010920b40a6048891020c2804488810c214420520a21402504908a1101882a0340600b80c), 0)
def d30 : Data := ⟨![[(2, 1), (3, 7), (4, 2), (5, 8), (8, 4)], [(0, 6), (1, 2), (3, 5), (6, 1), (8, 3)], [(4, 4), (5, 6), (6, 5), (7, 3), (8, 2)], [(4, 1), (5, 4), (6, 8), (7, 7), (8, 6)]], ![[[12], [20], [40]], [[3], [257], [96, 257]], [[96], [17, 96], [96, 132]], [[384], [65, 384], [96, 384]]]⟩
def k30 : Cache := ![(recBits% 11 0x1f07e0bc0d08a0f41a82a9752ca554728c516a2944a8850ca14f21e13c0650c9991320560ab9562aa520a394628a330650ae1582ac550a914e294340670bc1742d85a0b21602b0550800fc1a8340640c41802f05a0881082003e0740d81a02604808810),(recBits% 11 0xf82f03e0284506530a5d4b295528a3946a8c514a25442873c8788f0194324644c81562aa550a494728c330648c815a2b0550a915029c530680ce198328640bc1742e0580ae1582003f0780d81a8320620c0170220420780e81c03606809811),(recBits% 11 0x3e0bc0f80a1141a82a9852ca554728c516a2943a8650a78cf0194326644ac1552a8524a414619832c650c815c2b0550a915029c528680ce1983285e0ba1702c8570ac0fc1f03d0780d81a8340660c41802f05c0b41102103e0780e81c0360680c8130240440800f),(recBits% 11 0x1f05e0684507a0d4154c296528a3945a8a512a1d432853c878cf0194326644ac1572aa550a494828a330658ca15c2b4560aa15229c528680cc1942e85c0b61642c0570ac1001f83e07a0f01b0350680c81883005e0b8168220420800f81e03a0700d01902604808810)]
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
def z31 : ℕ × Shade := ((recBits% 11 0xe03a1324202c04644c816121141482504204302600a114122628c4308510814828850092120238320620a01281a0300580700d), 2)
def d31 : Data := ⟨![[(0, 5), (3, 7), (4, 1), (5, 6), (6, 4)], [(1, 4), (4, 5), (6, 1), (7, 3), (8, 7)], [(2, 0), (3, 3), (6, 7), (7, 6), (8, 4)], [(2, 3), (3, 4), (5, 5), (7, 0), (8, 6)]], ![[[33], [80], [33, 80]], [[18], [130], [80, 130]], [[12]], [[12], [12, 34]]]⟩
def k31 : Cache := ![(recBits% 11 0x3e13c1f82f03e0284d08a0f4194c29752ca554a28e51aa3145289510a18f11e13c0644c81572ac554aa14828e518660ca1902b8560ab1542a4538680ce1902f05d0b61682c8580ac1001f03c06c0d4190310600bc1102104007c0e01b03404c08810),(recBits% 11 0x3e0bc0f80a0f41a82a9852ca554a28c516a25432853c8784f0194326640ac1572aa550a494828c514660cb194324640ae15a2b0558a814e298528670cc1902f05c0b21602b8550800fc1f03d0780d81a8330620c01782e05a0881082003a0700d81a02604808810),(recBits% 11 0xf82f03e0284507a0aa614b29551ca2d4528950ea19429e43c6780ca191320560ab955292520a30cc196328640ae15a2b0558a9150298528680ce1942f05d0b81682c8580ae1582a84007c0d81a8340640c41802f05a0881082003e0700d81a0260440800f),(recBits% 11 0x3e0bc0f80a1141e8329852ca554728c516a2944a8750ca14f21e33c264cc9191320560ab9562aa524a394628a330658c815c2ac550a9150298528680ce1983285e0ba1702d8590b015c2b05507e0f81b0350680c81883005e0b41102103e0740e01b0240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B28
