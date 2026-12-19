module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y7.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 268, 336, 416]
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

def z4 : ℕ × Shade := ((recBits% 11 0x7414328630c205c05622c4120a2244082904a0640a810c11812404288490820e38c4888a110214420520a2120230440520a00a00e), 3)
def d4 : Data := ⟨![[(2, 5), (3, 4), (4, 7), (5, 0), (6, 2)], [(1, 2), (2, 4), (6, 5), (7, 0), (8, 1)], [(2, 8), (3, 2), (6, 4), (7, 1), (8, 6)], [(3, 6), (4, 4), (5, 1), (7, 8), (8, 5)]], ![[[36]], [[6], [6, 72]], [[72], [20, 72], [72, 258]], [[136], [18, 136]]]⟩
def k4 : Cache := ![(recBits% 11 0x68750da1942e85508a0f41a82ad35a2b41562ab554a3946a8c516a2944a8850ca14f11e13c05acb516829a52ca514828e518a28b616a2b8560ab15229c530a50d019c3285e0ba16c2d0590b01581b0350680c81882f05a0881001f03a0700d81a0260480880f),(recBits% 11 0x34368650ba1141e832d45a4b45562a9550a394628b512a1d432853c878cf09e02d65a4b414e29a52ca494828c5145c0b716c2b8568ab1522a0538a614a1a0338660c81742e05b0b21602b05506c0d41a0330620bc1702d0440800e01b03204c09011),(recBits% 11 0x34368650ba1141e82ad45a4b41562aa550a3145a8a512a1d432853c6784f016c2d0538a694b294524a41461702dc5b0ae15a2b0558aa1522a0538a614a19c330650bc1702d85a0b21602b8560aa0d81a8340640c41802f05a0881082003e0740d81a0260480800f),(recBits% 11 0x343285d0aa1141e835055a8b49682aa552a394628b512a1d432853c878cf096c2d65a4a714d29852ca514928e518a28b816e2d45a0ad1562a8548a814c294340670cc1782e85a0b015c2a83606a0d0198310600bc170220420800f81e03a0700d0190260480880f)]
theorem table4 : correct roots z4.1 d4 k4 = true := by decide +kernel
theorem single4 : fast roots z4.1 z4.2 d4 k4 1 = true := by decide +kernel
def q4 := quick z4.1 z4.2 d4 k4 2
theorem step4_0 : (pairRows.take 40).all q4 = true := by decide +kernel
theorem step4_1 : ((pairRows.drop 40).take 40).all q4 = true := by decide +kernel
theorem step4_2 : ((pairRows.drop 40).drop 40).all q4 = true := by decide +kernel
theorem double4 : fast roots z4.1 z4.2 d4 k4 2 = true := by
  change pairRows.all q4 = true
  apply joinRows 40 step4_0
  apply joinRows 40 step4_1
  exact step4_2

theorem tray4 : OddFour.Cells.check roots z4.1 z4.2 d4 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4 single4 double4
theorem pass4 : certifyFull roots z4.1 z4.2 d4 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray4,by decide +kernel⟩
theorem ready4 : readyFull (base roots) (OddTwo.Small.colour z4.1) z4.2 := wordFull lab tri pass4
def batch : Palette := [z4]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact ready4
end EFL13M33Three.QuadNine.OddFive.Cells.Y7.B4
