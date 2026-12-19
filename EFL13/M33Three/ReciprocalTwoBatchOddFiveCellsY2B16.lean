module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y2.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x1c03802a04a28250460540981101a02313584b0560220414608c092120a41048890112210308600961181d03804e0540700d), 2)
def d16 : Data := ⟨![[(2, 1), (3, 0), (4, 5), (6, 7), (8, 8)], [(1, 3), (3, 7), (5, 5), (6, 4), (8, 0)], [(1, 1), (2, 7), (4, 6), (5, 8), (6, 5)], [(0, 7), (2, 4), (3, 6), (5, 0), (7, 5)]], ![[[20], [20, 258]], [[66], [258], [96, 258]], [[18], [96], [96, 258]], [[129], [129, 260]]]⟩
def k16 : Cache := ![(recBits% 11 0x1f07e0bc0f80a2f45a8ad0ca1742a84506a0aab155aaa51ca354628b514a254428750a790f11e13c05b0b516829c530a514928e518a28b816e2d85a8ae15a2b0558aa1522a0538a60f81ec3c0680ce1742d85a0b21602b0550600bc1681d03806c0d0130240440800f),(recBits% 11 0x1f07e0bc0d17a2d4568a50da1942283505558aad552a851ca3145a8850ea19429e43c2780b616a2d0530a594928e5185c0b716a2b8568ab1522a0530a50f81ec3d0670cc1943205e0ba1702d8590ae1582a8310600bc1681d03806c0d01902604808810),(recBits% 11 0x7c2783f05e07c0518a2f4528750da1942283d06a0aab155aaa552a3946a8c516a254428750ca14f09e02d65a8b496829a530a594828e518a28b816c2d0570ac1562a4538a60f81ec3c8780d019c3205e0b61642c0560aa0c41782e05a0740e01b03204c09010),(recBits% 11 0x3e0fc1781f014628bd14a1d4368650ba1141e832ab552aa146a8c514a1d431e43c2780b616b2d25a0a714c296528a494828e5185c0b61682b8560ab1542a4538a60f81ec3c8780d01983205e0ba1702d85a0b21602b8310600b80e81c03604c09010)]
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
def z17 : ℕ × Shade := ((recBits% 11 0x1c03802a154194528208c0b80d016022c344488505204304604c0121240428841061202244408610a1802904908c1101d0390700940a814), 5)
def d17 : Data := ⟨![[(2, 8), (3, 0), (4, 7), (7, 2), (8, 1)], [(0, 8), (4, 3), (5, 4), (6, 2), (8, 0)], [(3, 8), (4, 0), (5, 2), (6, 1), (7, 7)], [(1, 1), (2, 6), (3, 4), (5, 0), (6, 8)]], ![[[24], [260], [24, 260]], [[65], [65, 384]], [[24], [96], [24, 96]], [[36], [36, 65], [36, 72]]]⟩
def k17 : Cache := ![(recBits% 11 0x3e0bc0f80a2d45686d0ca1742283505558aa95428e518a2d4528750ca14f21e33c2780b616b2d45a0a714d29852ca514929051ca314516e2d85a8ae15a2b0558aa1522a0538a614a1ec3c0680ce1942f05b0b41642c0560aa0c41782d03a0700d81a0260480880f),(recBits% 11 0xf83f05e028b515a294368650ba1141e832ac556aa954aa851ca3545a8a512a2143a863c8784f016c2d45a0a714c296528a49461702dc5a8b415c2b4550a91502983e07b0f41e0340670c81782e05a0b21602b83105e0b80e81c03604808810),(recBits% 11 0x3e0fc1781f014628bd15a2943a86d0ca1742283d06a0aaad552a951aa3145a8a50ea19429e13c05b0b516929c530a594a29251ca31451702d45a0ae15a2ac550a91502985287c0f41a0338660c81782e85a0b21602b8550620c01701d03806c0d0190260480880f),(recBits% 11 0xf84f07e0bc0f80a3145e8b514a1b43285d09a1141e83505558aad5428e51aa2d44a8850ea18f11e13c05acb496829a530a594828c5145c0b615c2b0558a914e2943e07b0f21a0338640bc1742e05b0b21602b8560aa0c41802e05a0740e01b03204c08810)]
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
def z18 : ℕ × Shade := ((recBits% 11 0xe02c03802a04a294104e0540980ab0560222442821031822444849010b20a4104888610a18c290510920e81201602a0500700c), 2)
def d18 : Data := ⟨![[(1, 3), (4, 5), (6, 6), (7, 8), (8, 4)], [(1, 7), (4, 4), (5, 8), (7, 5), (8, 3)], [(2, 3), (3, 0), (4, 7), (5, 1), (6, 5)], [(0, 8), (2, 5), (3, 3), (5, 7), (8, 0)]], ![[[66], [258], [24, 258]], [[384], [24, 384], [96, 384]], [[72]], [[5], [260], [72, 260]]]⟩
def k18 : Cache := ![(recBits% 11 0x1f05e07c0516a2b45286d0ba1141e83505558aa55428e518a2d43a8650a78cf09e02d85acb496829c52ca494828c2e05b8b616a2d0570ad1582ac548a814c2943e07a0f01a0338640bc1742e0590b015c2a8310600bc1702d03a0700d81a03204c09011),(recBits% 11 0xf82f0345e8ad14a1b43285d08a0f41a82aac554aa55428e518a2d44a8750a790f19e02d85acb516929c534a594828e518a28b816e2d45a0ae15a2ac548a814c2943e07b0f01a0338660c81782e85c0b21602b8550620c01782e05a0740e01b03404c08810),(recBits% 11 0x1f09e0fc0f80a3145e8b515a1d4368650ba1542684507a0d415562ab554aa14728c516a2944a8850ea19429e23c2780b596829a530a594a29051ca30b816c2d4570ac1542a4538a614a1f03d8780d019c3285e0ba16c2d0590b01541882f05a0740e01a0240440800f),(recBits% 11 0x3e0bc0f80a2f45a86d0ca1742a84507a0cab155aa9550a3946a8c516a2944a8850ea18f21e23c2780b61692d0538a694c296524a41461702d85a0ac1562a8548a714c1f03d8790d019c330640bc1742e05b0b41602b8560620c01701d03604c09011)]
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
def z19 : ℕ × Shade := ((recBits% 11 0xe02a8328e0941180d01602312622c4160ac04448850520824442884904124240448860a61282484808c1141c0260480540a00f), 2)
def d19 : Data := ⟨![[(3, 3), (4, 5), (5, 7), (7, 8), (8, 1)], [(1, 4), (3, 7), (5, 1), (6, 5), (8, 3)], [(1, 3), (2, 4), (4, 1), (5, 6), (6, 8)], [(2, 0), (4, 4), (6, 3), (7, 1), (8, 5)]], ![[], [[72]], [[20], [66], [20, 66]], [[384], [5, 384], [96, 384]]]⟩
def k19 : Cache := ![(recBits% 11 0x1f05e07c0517a2d4568a50da1942e85508a0d415562aa552a394628a512a1d432853c878cf09e02d85acb516929c534a614b294520a394628a2e05b8b415c2b4558aa1522a0530a50f81ec3d0680cc1902f05d0b41642c0570aa0c41802f03a0700d81a0260440800f),(recBits% 11 0xf83f05e068bd16a2b45286d0ca1742283d05558aad552a851ca3145a89510a1d432853c8784f016c2d4538a614b292518a28b816a2d0570ad1562a4540a60f81ec3d0780d019c330650c81782e85c0b21602b8560aa0c41782d03806c0d01902604808810),(recBits% 11 0x1f09e0fc1780a3145a8a50ea1b43285d09a1141e83505558aa954aa851ca354628b512a2143a8650a788f09e02d65a8b414c296520a31451702d85a0ae1582ac548a714a1f03d8790f019c3205e0ba16c2c8560aa0c41802f05c0b40e81c03604808810),(recBits% 11 0xf82f0145e8b515a1b43285d08a0f41a82aac554aa55428c516a2944a8750c790f19e12d85acb414e29a52ca514928c5145b8b616a2b8568ac1562a8548a814e2943e07b0f41a0338660bc1742e05a0b21602b8550600bc1702d03a0700d0130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y2.B16
