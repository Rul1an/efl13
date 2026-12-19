module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y2.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [14, 176, 196, 296, 336]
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

def z0 : ℕ × Shade := ((recBits% 11 0x1c05802a14a294302203405808c4988b1058088904a05408608c012321442482093112220430610a2140230450740e00a80f), 5)
def d0 : Data := ⟨![[(2, 6), (3, 3), (4, 7), (5, 0), (7, 8)], [(2, 1), (3, 7), (5, 2), (7, 6), (8, 8)], [(2, 4), (4, 8), (5, 7), (6, 3), (8, 2)], [(1, 4), (3, 1), (6, 2), (7, 0), (8, 3)]], ![[[20], [36], [24, 36]], [[36], [36, 136]], [[20], [36], [20, 257]], [[130], [136], [258]]]⟩
def k0 : Cache := ![(recBits% 11 0xf83f05e07c0518a2d4568750da1942e85509a1141a82aab554aa146a8c516a294428750a790f11e13c05acb516829c534a614b292520a394628a2d85a8ae1582a8548a714c2943e07b0f01a03385e0b61682c8580ac0c41782d03a0700d81a0240440800f),(recBits% 11 0x7c1781f0145e8b515a1b43285d08a0f415562aa550a3945a8a512a1d432853c878cf09e02d65a8b414e29852ca514929051ca30b716a2b8568ab1542a4540a614a1f03d8780d019c330650bc1742e05b0b41642b8560aa0c41802f05a0740e01a0240440800f),(recBits% 11 0xf83f05e07c0517a2d45686d0ca1742a84506a0aab155aaa552a354628b514a2543a8650a790f09e02d85a8b414e29852ca514928e518a28b816e2b8558aa1522a05307b0f41e0340660bc1742e05a0b21602b8550620c01782e05a0700d81a0260480880f),(recBits% 11 0x7c1781f0145a8ad14a1b43284507a0d415562aa51ca2d43a8650a790f19e13c05b0b596829c534a59492905145c0b716c2d45a0ad1582ac548a814e2983e07b0f019c330650c81782e05b0b21602b8560aa0c41782d03a0700d01902604808810)]
theorem table0 : correct roots z0.1 d0 k0 = true := by decide +kernel
theorem single0 : fast roots z0.1 z0.2 d0 k0 1 = true := by decide +kernel
def q0 := quick z0.1 z0.2 d0 k0 2
theorem step0_0 : (pairRows.take 40).all q0 = true := by decide +kernel
theorem step0_1 : ((pairRows.drop 40).take 40).all q0 = true := by decide +kernel
theorem step0_2 : ((pairRows.drop 40).drop 40).all q0 = true := by decide +kernel
theorem double0 : fast roots z0.1 z0.2 d0 k0 2 = true := by
  change pairRows.all q0 = true
  apply joinRows 40 step0_0
  apply joinRows 40 step0_1
  exact step0_2

theorem tray0 : OddFour.Cells.check roots z0.1 z0.2 d0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0 single0 double0
theorem pass0 : certifyFull roots z0.1 z0.2 d0 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray0,by decide +kernel⟩
theorem ready0 : readyFull (base roots) (OddTwo.Small.colour z0.1) z0.2 := wordFull lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0x701d429452820941182102a04ac15808810520640860c90920214424841051242444408610a2102984a0901182283904c0500680c), 1)
def d1 : Data := ⟨![[(1, 0), (3, 8), (5, 4), (7, 7), (8, 2)], [(0, 8), (2, 3), (3, 6), (4, 7), (7, 2)], [(2, 4), (4, 2), (5, 0), (6, 6), (8, 3)], [(1, 8), (3, 7), (5, 2), (6, 5), (7, 6)]], ![[[130], [384]], [[17], [20]], [[36]], [[66], [96], [36, 66]]]⟩
def k1 : Cache := ![(recBits% 11 0x1f05e028b515a294368650ba1141e832ac554aa14728b512a1d432853c878cf016c2d65a8b414e29852ca414728c5145c0b716a2d0570ad1562a4530a50f81ec3d0680ce1983205e0ba1702d8590b015c2b0550620c01681d03806c0d01902604808810),(recBits% 11 0xf83f05e068c516a2943a86d0ba1542684507a0caad54aa851aa3145a8a510a1d431e43c6788f096c2d65a0a714c296528a414728c2e05b8b415c2b4560ab1542a4538a60f81e43c0680cc1782e05b0b41642b0310600b80e81c03604c09011),(recBits% 11 0x3e0fc1781f0145e8b515a1942e85508a0d415562ab554aa55428e51aa3145a89510a1d432853c8784f016a2d25a0a714c296528a494728a2e05a8ae15a2ac550a91502985287c0f61e0340670cc1782e85c0b41642b8550620c01782e03a0700d81a0240440800f),(recBits% 11 0x3e0fc1781a3145e8b514a1b43285d09a1141e83505556aa95428d518a2d43a8650a790f096c2d45a0a714c292518a28b716a2d0570ad1562a4540a50f81ec3d0780d019c330650bc1702d8580ae1582a8310600bc1681d03806c0d01902604808810)]
theorem table1 : correct roots z1.1 d1 k1 = true := by decide +kernel
theorem single1 : fast roots z1.1 z1.2 d1 k1 1 = true := by decide +kernel
def q1 := quick z1.1 z1.2 d1 k1 2
theorem step1_0 : (pairRows.take 40).all q1 = true := by decide +kernel
theorem step1_1 : ((pairRows.drop 40).take 40).all q1 = true := by decide +kernel
theorem step1_2 : ((pairRows.drop 40).drop 40).all q1 = true := by decide +kernel
theorem double1 : fast roots z1.1 z1.2 d1 k1 2 = true := by
  change pairRows.all q1 = true
  apply joinRows 40 step1_0
  apply joinRows 40 step1_1
  exact step1_2

theorem tray1 : OddFour.Cells.check roots z1.1 z1.2 d1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1 single1 double1
theorem pass1 : certifyFull roots z1.1 z1.2 d1 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray1,by decide +kernel⟩
theorem ready1 : readyFull (base roots) (OddTwo.Small.colour z1.1) z1.2 := wordFull lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0x380aa154194104e0540880ac4988b1044488104a08408608909081222404508910c214420630a21282484808a1101d02604a0580a00f), 7)
def d2 : Data := ⟨![[(2, 0), (4, 1), (5, 2), (6, 5), (7, 8)], [(1, 0), (2, 6), (5, 5), (6, 8), (7, 2)], [(1, 2), (3, 3), (4, 4), (5, 8), (8, 0)], [(0, 4), (2, 1), (3, 0), (4, 5), (8, 3)]], ![[[20], [20, 136]], [[34], [34, 72]], [[24], [24, 257], [24, 258]], [[5], [17]]]⟩
def k2 : Cache := ![(recBits% 11 0xf83f05e07c0517a2d4568750ca1742a84d08a0d415552a9550a354628b514a2143a853c8784f016c2d25a0a714c294524a39461702dc5a8ae15a2ac550a91502985287b0f41e0340670bc1742e05a0b21602b8550620c01782e05a0740d81a0240440800f),(recBits% 11 0x3e0fc1781f014628b514a1d43685d08a0f41a82aab552aa146a8c516a2143a8650a790f09e02d45a4b414e29852ca494728c2e05b8b415c2b4548a814c2943e07a0f21e0338660c81782e85c0b61642c0570ac1541883005e0b40e81c03204c08810),(recBits% 11 0x3e0fc0f80a2d4568a50da1942e84507a0cab155aaa550a3946a8c512a2143a8650a790f09e02d85acb514e29a530a594828e518a28b816c2d0570ac1562a4538a614a1f03c0680ce1942f05d0b61642c0550620c01782d03a0700d81a03204c08810),(recBits% 11 0x7c1f82f0345e8b514a1942e85508a0f419562a9550a354628b514a25442873c878cf11e12d85acb496829c534a614a292520a30b716c2d0570ad1582ac550a915029c5307c0f21e0340660c81782e05b0b415c2b0310600b80e81b02604808810)]
theorem table2 : correct roots z2.1 d2 k2 = true := by decide +kernel
theorem single2 : fast roots z2.1 z2.2 d2 k2 1 = true := by decide +kernel
def q2 := quick z2.1 z2.2 d2 k2 2
theorem step2_0 : (pairRows.take 40).all q2 = true := by decide +kernel
theorem step2_1 : ((pairRows.drop 40).take 40).all q2 = true := by decide +kernel
theorem step2_2 : ((pairRows.drop 40).drop 40).all q2 = true := by decide +kernel
theorem double2 : fast roots z2.1 z2.2 d2 k2 2 = true := by
  change pairRows.all q2 = true
  apply joinRows 40 step2_0
  apply joinRows 40 step2_1
  exact step2_2

theorem tray2 : OddFour.Cells.check roots z2.1 z2.2 d2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2 single2 double2
theorem pass2 : certifyFull roots z2.1 z2.2 d2 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray2,by decide +kernel⟩
theorem ready2 : readyFull (base roots) (OddTwo.Small.colour z2.1) z2.2 := wordFull lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0xe02a85506a04a382504204b114428810520840e604c010a21241882092122220430620c01402584608a0e8120150280380680c), 1)
def d3 : Data := ⟨![[(0, 2), (2, 0), (3, 7), (4, 4), (7, 6)], [(1, 0), (2, 8), (3, 2), (4, 3), (5, 7)], [(2, 7), (4, 2), (5, 5), (6, 4), (8, 6)], [(3, 6), (5, 2), (6, 8), (7, 7), (8, 3)]], ![[[17], [17, 72]], [[18]], [[36], [260]], [[96], [136]]]⟩
def k3 : Cache := ![(recBits% 11 0x1f05e07c0518a2f45a8a50ea1b43285d09a1141d55aa9550a354628b514a2143a863c878cf11e13c05b0b596829a530a594a292520a394616e2d85a0ae15a2b0558aa15229c5307c0f21e0340660c81782e05b0b415c2b0310600b80e81c03604c09010),(recBits% 11 0x7c2783f05e07c0518a2f45a8a50ea1b42e84d08a0f419562a9550a3946a8c516a254428750a788f09e02d85acb494e29a530a594929051ca314516e2d85a0ad1582ac540a714c2943e0790f01a0330640bc1702c8570ac1541883005c0b40e81b03204808810),(recBits% 11 0x7c1781f0145e8ad0da1942a84507a0d415562ab554aa55428e51aa2d45289510a1d432853c8784f016c2d45a4b414c296528a494628a2dc5a8ae15a2ac550a914c2943e07b0f01a0338660bc1742e05a0b015c2a8310600bc1702d03a0700d81a02604808810),(recBits% 11 0x3e0bc0f80a2f45a8ad14a1b43285508a0f41a82aaa552a394628b514a25432853c6780b616b2d2538a694b292520a31451702dc5b0ae15a2b0550a915029c5287c0f61e83c8680ce198328640bc1742d85a0b21602b8560620c01782e03806c0d0190260440800f)]
theorem table3 : correct roots z3.1 d3 k3 = true := by decide +kernel
theorem single3 : fast roots z3.1 z3.2 d3 k3 1 = true := by decide +kernel
def q3 := quick z3.1 z3.2 d3 k3 2
theorem step3_0 : (pairRows.take 40).all q3 = true := by decide +kernel
theorem step3_1 : ((pairRows.drop 40).take 40).all q3 = true := by decide +kernel
theorem step3_2 : ((pairRows.drop 40).drop 40).all q3 = true := by decide +kernel
theorem double3 : fast roots z3.1 z3.2 d3 k3 2 = true := by
  change pairRows.all q3 = true
  apply joinRows 40 step3_0
  apply joinRows 40 step3_1
  exact step3_2

theorem tray3 : OddFour.Cells.check roots z3.1 z3.2 d3 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3 single3 double3
theorem pass3 : certifyFull roots z3.1 z3.2 d3 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray3,by decide +kernel⟩
theorem ready3 : readyFull (base roots) (OddTwo.Small.colour z3.1) z3.2 := wordFull lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFive.Cells.Y2.B0
