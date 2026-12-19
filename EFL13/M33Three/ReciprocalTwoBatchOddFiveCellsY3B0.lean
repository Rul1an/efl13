module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y3.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [25, 112, 162, 324, 392]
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

def z0 : ℕ × Shade := ((recBits% 11 0x710d11a2120a40c4288310204407604c054528951090d032043844248310520828450091108198328520a0124240300540a00d816), 6)
def d0 : Data := ⟨![[(0, 3), (3, 4), (4, 2), (7, 1), (8, 0)], [(0, 2), (5, 0), (6, 1), (7, 4), (8, 5)], [(1, 4), (2, 7), (5, 5), (6, 8), (7, 3)], [(3, 7), (4, 1), (5, 8), (6, 5), (8, 4)]], ![[], [[33], [129], [72, 129]], [[6], [6, 40], [6, 129]], [[272]]]⟩
def k0 : Cache := ![(recBits% 11 0x1b4768ad0da0aa7546a850ca1742a84507a0cf11e13c1780b5168ad052ca554a28950ea18b596a2d0538a694b294524a414728c330658ca1702dc5a8b415229c530680ce1943205e0ba16c2003e0780d81a8340640881082003e0780e81c03604808810),(recBits% 11 0x368ed15a0aa754aa8d50a1b42e85508a0f419e23c1780b51692d15a0a614b29450ea18b616b2d0538a694b292520a30cc196328640b816e2d8548a80ce198328640bc1742e05b0b41001f83d0780d41a0330640881082003e0780e81b03404c09011),(recBits% 11 0x6d25a3b43682aa553aa55428750da1942e84d07a0d415e13c1780b4968ad052ea594a28850ca14b616a2d25a0a714c296524a3945196324640b816e2d0548a814c294340670c81742e05b0800fc1f03c06c0d4198220400740e01b02604808810),(recBits% 11 0xda3b43682a9d52a1b43285508a0d415e23c2782f016a2d35a0a614ba9652aa5144a8750ca14b616a2d2538a614b294524a394619832c648b816e2d45a0a9150294340660c81782e85c0b41001f83e06c0d01982204207c0f01c0360680c8130240440800f)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x1c4588689511a2120a4040880ec0921a11420810e0920216418820a21422804988610a194320520a0128248320540a00c80e), 6)
def d1 : Data := ⟨![[(1, 3), (4, 7), (5, 1), (6, 0), (8, 2)], [(0, 7), (2, 1), (3, 2), (4, 4), (5, 3)], [(0, 2), (3, 0), (5, 4), (7, 7), (8, 3)], [(3, 8), (4, 1), (6, 3), (7, 2), (8, 4)]], ![[[258], [272]], [[12], [40], [20, 40]], [[40], [40, 257]], [[72], [144], [192]]]⟩
def k1 : Cache := ![(recBits% 11 0x368ed0da0aa554286d0ba1141e83505788f09e0bc05a8b4d692d0530a5d4b295512a21432852d85a4b414e29852ca494728c514660cb1902e05b8b51682a4540a614a1a0338660c81782e85c0800fc1f03d0780d81a8340660841001f03a06c0d01902604808810),(recBits% 11 0x1b4768ad0da0aa954aa8d50a1d4368650aa1342283d06788f09e0bc05a8b4968ad052ea594a289510a1cb616b2d0538a694c296528a494828e518658c916e2d85a0a814e298340660c81782e05b0b41001e03606a0cc190220420780e81c03604c08810),(recBits% 11 0x368ed0da0aa754aa850da1942e85508a0f419e23c1780b51692d15a0a594aa94512a1d4316c2d65a8b414e29a530a594a292520a39461983205c0b716a2d0548a814c1a0338660ca1902f05d0b816c2d04007e0f01b0350680c81102104007c0e81c03604c09010),(recBits% 11 0xda3b45686d0553aa554286d0ca1542283d06782f016a2d2530a554a28950ea14b616b29c534a5949290518a28cc196328648b816e2d85a8a915029c530a50d019c330640bc1742e05a07e0f81e83606a0d01982204007c0f01d03806c0d0190240440800f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0xe20a2544240c808851062040a80d0158128a512845082064087048510921041c510a0126194320520960c81882902c0540a00c), 5)
def d2 : Data := ⟨![[(0, 2), (1, 3), (5, 7), (6, 6), (7, 8)], [(3, 7), (4, 6), (5, 4), (6, 1), (8, 2)], [(2, 1), (3, 8), (6, 3), (7, 2), (8, 0)], [(2, 2), (3, 4), (5, 1), (7, 7), (8, 8)]], ![[[65], [66], [65, 288]], [[272], [192, 272]], [[72], [132], [72, 132]], [[36], [36, 192]]]⟩
def k2 : Cache := ![(recBits% 11 0x6d25a3b41552a9d51aa143a86d0ca1542683d06784f05e02d35a4b456829752ca514428750c5b0b51692d0538a514728c330658c91902dc5a8b41522a0530680ce198328640ba1702d04007c0f41e03606a0d0110210400780e81c03404c09011),(recBits% 11 0x368ed0da0aa754a86d0ba1542283d05788f05e02d45a6b496829852ea594aa94512a2143a8650a5b0b516929c530a594928e518a28cc1963245c0b716a2d0548a814c294340670c81782e85c0b41001f83e06a0d0198220420800f81e03a0700d81a0260440800f),(recBits% 11 0x1b47686d0553aa5546a850da1942e85508a0f41a82bc4782f01692d15a0a614aa8950ea194296b2d0538a694b294524a414519832c650c81702dc5b0a814e298528680ce1983285e0ba1702d04007e0f81b0340640841001f03a0700d81a02604808810),(recBits% 11 0x1b47686d0552aa354286d0ca1542283d06a0af11e13c05a8b4968ad0530a594aa8950ea194296c2d65a8b414e29852ca514828e518a28cc1963205b8b51522a0530a50d019c3305d0b816c2d04007e0f81b0350680881082003e0740d81a0260480800f)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x71151390310a20c0981101a02c04600a2d08a1040c810e09c0244480851092104144808610a190290510a01241882a0520680c016), 6)
def d3 : Data := ⟨![[(0, 8), (4, 4), (5, 7), (6, 0), (8, 5)], [(2, 0), (3, 8), (6, 4), (7, 7), (8, 1)], [(1, 4), (3, 3), (4, 8), (5, 5), (8, 0)], [(1, 1), (3, 7), (4, 5), (5, 4), (7, 2)]], ![[[257], [144, 257]], [[192], [12, 192], [40, 192]], [[40], [258], [18, 40]], [[18], [18, 40]]]⟩
def k3 : Cache := ![(recBits% 11 0xda3b43682a9d52aa14368650ba15422833c4784f05e02d45a4b414c29752ca554a28850ea18b51692d0538a594a29251ca30cc1923205c0b716a2d0548a814c1a0338640bc1742e05a0800fc1f03d0780d81a8340660c81082003e0780e81c03604c08810),(recBits% 11 0x6d1da2b43682a9d52aa354286d0ca1742a83d06a0af05e02d45a4b454c29652aa2543a8650a5b0b596829c52ca5149290518a28cc1963285b8b616a2a4540a714c294340660ca1782e85c0b61682003f07c0d81a8340640881082003e0740e01a02604808810),(recBits% 11 0x6d15a1b4154ea8d50a1b43284507a0d415e23c3784f05e02d35a2b414c29752ca5144a8750ca14b616a2d0538a694c296524a414728c514650c81702d85a8b415229c530a50d019c328640bc1742d84007e0f81e03606a0d01102003e0740e01b03404808810),(recBits% 11 0x6d15a1b41552a9d51aa143a86d0ca1742684507a0af0de13c15a6b456829752ca554a28850ca14b616b2d0538a694c29051ca3145198328640b816c2d4548a714c294340670c81742d83f07c0f01b0350680881081f03a06c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y3.B0
