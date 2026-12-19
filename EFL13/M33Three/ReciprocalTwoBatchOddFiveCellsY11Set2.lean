module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B32
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [148, 224, 296, 336, 386]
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

def z32 : ℕ × Shade := ((recBits% 11 0x6a1ca194104a08c1080ce09c0b804a494510a072444848910a210414820c2122220310600921101802a04c0941201b02c0500700d), 7)
def d32 : Data := ⟨![[(2, 0), (4, 3), (5, 6), (7, 5), (8, 2)], [(1, 3), (3, 8), (4, 0), (7, 4), (8, 1)], [(3, 0), (5, 8), (6, 2), (7, 1), (8, 5)], [(0, 2), (5, 5), (6, 0), (7, 3), (8, 6)]], ![[[36], [24, 36]], [[10], [10, 17]], [[136]], [[33], [65]]]⟩
def k32 : Cache := ![(recBits% 11 0xd17a2d45684507a0d415552a9550a2543a8650a5b0b59692d0560ab9562aa538a614b294524a414728a3d0798f016e2d4570ad1562a8548a814c1f03d0780ba1702d0590b015c2a84007e0f81e83606a0d0198320620c01782e05a0881082003e0740d81a0260480800f),(recBits% 11 0x68bd16a2b45283d06a0aab1552a8512a1d4296c2d65a8b41582ac554aa14e29a530a594929051ca30f41e23c05c0b716c2d45a0ad1582ac548a814c2943e07b0f01782e85b0b01582a83f07c0f01b0340620c01782d0440841001d03806c0d01902604808810),(recBits% 11 0x345e8b515a2942283d06a0aab154a8950ea14b616b2d2560ab9552a8534a594a292520a31451e83cc790f01702dc5a0ae1582a8548a814e1ec3d0790bc1742d85a0b215c2b0550800f81e83606a0d0198310600bc170220420800f01c0360680c8130240440800f),(recBits% 11 0x345e8b515a2942283d06558aa954a8950ea18b59692d0560ab9552a8538a694a2925187a0f31e43c05c0b716c2b8568ac1542a45407c0f61e83c05e0ba1702d8590b015c2b04007e0f81e83c06c0d41a0330640c41802f05c0881082003e0780e81c03604808810)]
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
def z33 : ℕ × Shade := ((recBits% 11 0x705609c1128a08405808e05c025144048c89110214424820c21802484888810a188308600921202382a0500981281b02c0540a00e), 6)
def d33 : Data := ⟨![[(2, 3), (4, 1), (5, 8), (7, 4), (8, 5)], [(1, 0), (3, 2), (4, 4), (5, 7), (7, 8)], [(0, 5), (3, 3), (5, 0), (6, 4), (8, 2)], [(1, 2), (2, 4), (6, 7), (7, 5), (8, 8)]], ![[[48], [260]], [[24], [6, 24], [24, 129]], [[33], [257], [33, 72]], [[6], [68]]]⟩
def k33 : Cache := ![(recBits% 11 0x68bd16a1141e832ac554aa144a8750ca14b616b2d25a0ab9562aa538a694c296528a494828e514798f01702dc5a8ae15a2a8548a814c2943e07b0f41e02f05d0b81642c0550800fc1f03d06a0d0198320620c01782e05a0881081f03a0700d81a0260440800f),(recBits% 11 0x68c517a2d4568a509a1141e83505556aa95428850ea18b596a2d0560ab9562aa550a714d29852ca494828e518a28f41e23c05c0b616a2d0570ac1562a4538a50f81e02f05d0b61602b0550800fc1f03606a0d01883005e0b41082003e0740d81a03204c09010),(recBits% 11 0x1a2f45a8ad14a1141d562ab554aa144a8850c5b0b51682b0558aa94e29852ca514928e5187a0f31e22e05b8b51682b8568ab1542a05307c0f61e83c05e0ba1702d0590b015c2b04007e0f01b0350680c41802f0440841001f03c0740e01b03404c08810),(recBits% 11 0x345e8b514a1141e83505558aa954aa8512a1d432852d65a4b41582a8538a694b292520a31451e83c8788f01702dc5b0b415c2b4560ab1522a0538a60f81ec3c8780bc1742e05b0b015c2b0550800fc1f03c06c0d0198310600bc1702d0420800e81c03204c09011)]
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
def z34 : ℕ × Shade := ((recBits% 11 0x1c13822514a194104e034057029411122040c48890912222440841071843044908b10a21030860094120228310540680c8160280380680c), 2)
def d34 : Data := ⟨![[(3, 8), (4, 4), (6, 3), (7, 0), (8, 5)], [(1, 0), (2, 3), (5, 1), (6, 4), (7, 6)], [(2, 0), (3, 1), (4, 7), (5, 5), (7, 8)], [(0, 1), (4, 8), (5, 0), (6, 5), (8, 4)]], ![[[24], [136]], [[6], [36], [66]], [[136], [68, 136]], [[65], [36, 65]]]⟩
def k34 : Cache := ![(recBits% 11 0x345e8b515a1141e83505554aa544a8750a5b0b59692b055caa95429c534a594a292520a30f41e63c8780b816e2d85a0ae15a2b0558a91502985287c0f61742e05a0b21602b8550800fc1f03d06c0d41a03105e0b81102104007c0f01c0360680c8130240440800f),(recBits% 11 0x1a3145e8b514a1141e83505556aa954aa850ea194296a2d25a0ac1562a8538a594928e518a28f31e23c05c0b415c2b4558a91502943e07b0f41e02f05d0b816c2c8580ae1582a84007e0f81e0360680cc1883005e0b81082003a0700d81902604808810),(recBits% 11 0xd17a2d45684d08a0f41a82aaa550a2143a8650a5b0b596a2d0560ab95529c534a614a29051ca31451e83c4780b816c2d4560ab1542a4538a614a1f03d8780bc16c2d0590b01582a84007e0f81b0350680c81883005e0881082003e0740d81a0260480800f),(recBits% 11 0x1a2f45a8a508a0f419562aa552aa14428750c5b0b51692d0560ab1552a8538a614b29251c7a0f31e02dc5a8b415c2b4550a91502983e07b0f41e02f05c0b41642c0570800fc1f03d0780d41a0330640c41802e0440841001f03c0740d81a02604808810)]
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
def batch : Palette := [z32, z33, z34]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ready32
  · exact ready33
  · exact ready34
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B32
