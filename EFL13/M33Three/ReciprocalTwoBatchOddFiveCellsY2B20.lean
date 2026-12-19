module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y2.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0x38070054382302a04404624c45882c244682103205304604911202144144808910c214420620c2180290500921201d03904c0540a00f), 3)
def d20 : Data := ⟨![[(3, 2), (4, 1), (6, 0), (7, 5), (8, 7)], [(1, 7), (2, 0), (3, 1), (5, 5), (8, 6)], [(1, 0), (2, 8), (4, 6), (6, 1), (7, 2)], [(0, 5), (4, 2), (5, 8), (7, 0), (8, 4)]], ![[[24], [72], [72, 257]], [[36], [258], [36, 258]], [[130], [20, 130]], [[17]]]⟩
def k20 : Cache := ![(recBits% 11 0xf82f03e028bd16a2b43285d0aa1141e82aac554aa54728c514a2543a8650a790f19e13c05b0b494e29a52ca51492905185c0b716c2d0570ad1582ac540a714c2943d87a0d01983205e0ba1702d0590b01541883005e0b80e81c0360680c8130240440800f),(recBits% 11 0x1f07e0bc0f80a2f45a8a50ca1742283505558aad54aa851ca3545a8850ea19429e23c2780b61692d0538a694c296524a414728c5145c0b415c2b0558a914e2983e07b0f21a0330640bc1742e05b0b21602b8550620c01702d03a0700d81902604808810),(recBits% 11 0x1f07e0bc0f80a2f45a8a50ea1b43285d09a0f41a82aab554aa14628b510a19429e43c2780b616a2d25a0a714c29651ca31451702d85a0ad1582ac548a814e2985287c0f61e43c0680ce1902f05d0b61642c0560620c01782e05a0740e01b03204c09011),(recBits% 11 0x7c1781f0145e8b514a1b43285d08a0f419562a9550a394628b514a2543a863c878cf09e02d85acb516929a530a594a292520a38b816e2d45a0ae15a2a8548a814c1f03d87a0f01a0338660bc1742e05a0b215c1802f05c0740e01b03404c09010)]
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
def z21 : ℕ × Shade := ((recBits% 11 0x701600a835020941181701a02c04622b011122144082904a073046009190a212420820921222404488810c188308530941202283a04a0900b014), 3)
def d21 : Data := ⟨![[(2, 1), (3, 2), (4, 0), (5, 8), (6, 4)], [(1, 2), (2, 0), (3, 1), (6, 6), (8, 4)], [(0, 6), (4, 7), (6, 0), (7, 4), (8, 2)], [(3, 5), (4, 4), (5, 2), (7, 0), (8, 1)]], ![[[20], [72]], [[260]], [[17], [257]], [[384], [17, 384], [33, 384]]]⟩
def k21 : Cache := ![(recBits% 11 0xf84f07e0bc0f80a3145e8b515a1d43285d0aa1342283d06a0aab155aaa550a3946a8c516a2944a8750ca14f11e13c05a8b414d29852ca514828e5185c0b616a2b8560ab15429c530a50f81ec3c0680ca1782e85b0b41642c0550620c01782d03a0700d81a0260480800f),(recBits% 11 0x1f07e0bc0f80a2d45286d0ca1742283d06a0aab155aa9550a394628b512a2143a8650a790f11e13c05b0b496829c530a594928c5145c0b716c2d0570ad1582ac540a714c2943e0790f01a0338660c81782e85c0b61642c0570ac0c41802e05a0740e01b03204c09011),(recBits% 11 0x3e0bc0f80a2f45a8ad0da1942e85508a0eab1552a851ca3145a8950ea18f21e33c2780b616b2d25a0a714d294524a41461702dc5b0b415c2b4560ab1542a4538a60f81ec3d0680ce1983205e0ba1702d0580ae0c41802f05c0740e01b03404c09010),(recBits% 11 0xf82f0345e8b515a294368650ba1542283d06a0aab1552a951ca3145a8a512a1d432853c878cf096c2d65a8b494e29a530a594a29051ca31451702dc5a8b415c2b4558aa1522a05287c0f61e8340670cc1902f05d0b81642c0550620c01782e03a0700d81a0260440800f)]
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
def batch : Palette := [z20, z21]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ready20
  · exact ready21
end EFL13M33Three.QuadNine.OddFive.Cells.Y2.B20
