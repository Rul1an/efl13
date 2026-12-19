module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B48
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z48 : ℕ × Shade := ((recBits% 11 0x380ea14a082304203405808c45612c144288105206408608c09802444808510920a4104909011221c310610c014c248480560981281a0320600b00c), 3)
def d48_0 : Data := ⟨![[(4, 5), (6, 0), (8, 2), (7, 1), (2, 6)], [(5, 0), (3, 4), (4, 2), (6, 1), (8, 5)], [(0, 2), (5, 4), (6, 8), (7, 0), (4, 1)], [(3, 2), (2, 1), (1, 5), (8, 6), (7, 7)]], ![[], [[72], [17, 72], [34, 72]], [[17], [33], [17, 96]], [[6], [6, 9]]]⟩
def k48_0 : Cache := ![(recBits% 11 0x1f09e07c0517a2b4528750da1542684506a0aab1552a9550a394628b514a2543a863c878cf11e02d85acb514d298528a494828e5145b8b616a2b8568ab1542a4540a714c2943e07b0f41e4338660ca1782e85c0b61642c05707e0f81e03606a0d0198320600bc1702d0420800f81e03806c0d0190260440800f),(recBits% 11 0x1f07e0bc0f80a2f45a8ad14a1b43285d08a0f41a82aac556aa95428e51aa314528850ea19429e43c4784b516829c530a594a29251ca314516e2d85a8ae15a2ac548a814e2983e07b0f01a0338650c81782e85b0b41642c0560800fc1f03606a0d0190310600bc168220420800f81e03a0700d8190260440800f),(recBits% 11 0xf84f03e028c517a2d4568a50ea1942e85509a1141e832ac554aa55428e518a2944a8750c790f19e02d85acb496829c534a594a292520a30b816e2d85a0ae15a2b0548a80f61e83c8780ce1943205d0b816c2d0570ac1001f03d0780d81a8330640c41802f05c0881082003e0780e81c03604808810),(recBits% 11 0xf82f03e028c516a2943a85d0aa0f41a82aab554aa546a8b514a21432853c6788f09e02d85acb494e296528a494828e518a28b816e2d0570ad1562a4540a714c2943d87a0f21a0338660c81782e85b0b41642c0570ac1542003f07c0d81a8330620bc1702103c0740e01b03204c0900f)]
theorem table48_0 : correct roots z48.1 d48_0 k48_0 = true := by decide +kernel
theorem single48_0 : fast roots z48.1 z48.2 d48_0 k48_0 1 = true := by decide +kernel
def q48_0 := quick z48.1 z48.2 d48_0 k48_0 2
theorem step48_0_0 : (pairRows.take 40).all q48_0 = true := by decide +kernel
theorem step48_0_1 : ((pairRows.drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_2 : (((pairRows.drop 40).drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q48_0 = true := by decide +kernel
theorem double48_0 : fast roots z48.1 z48.2 d48_0 k48_0 2 = true := by
  change pairRows.all q48_0 = true
  apply joinRows 40 step48_0_0
  apply joinRows 40 step48_0_1
  apply joinRows 40 step48_0_2
  exact step48_0_3
theorem checked48_0 : check roots z48.1 z48.2 d48_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table48_0 single48_0 double48_0
theorem pass48 : certify roots z48.1 z48.2 d48_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked48_0,Bool.and_self]
  · decide +kernel
theorem ready48 : ready (base roots) (OddTwo.Small.colour z48.1) z48.2 := word lab tri pass48
def z49 : ℕ × Shade := ((recBits% 11 0x380aa0ca294102e02c04624c45882c158088d0520840c814c012124042884906208244450870c414c240320620900c81802c0380680c), 3)
def d49_0 : Data := ⟨![[(3, 2), (4, 6), (8, 1), (5, 7), (7, 0)], [(8, 7), (7, 2), (2, 5), (5, 6), (6, 8)], [(6, 0), (3, 7), (1, 2), (2, 1), (4, 5)], [(5, 0), (7, 1), (8, 6), (6, 4), (4, 7)]], ![[], [[36], [36, 258]], [[10], [18], [10, 20]], [[96], [384], [17, 384]]]⟩
def k49_0 : Cache := ![(recBits% 11 0x3e0fc0f80a2f4568a50ea1b42e85509a1141a82aab554aa546a8c516a294428750a790f09e02d85acb516929c534a614a292520a394628a2e05b0b515c2b0558aa15229c530a50f81ec3d0680ce1983205e0ba1682c0570aa1001f83e06a0d0198310600b81102104007c0f01d03806c0d0190260440800f),(recBits% 11 0x3e13c1f82a3145e8ad0da1942e84d08a0f41955aaa550a3946a8a512a1d429e23c2780b596a2d25a0a614b294520a31451702d0570ac1562a8538a614a1f03d87a0f21e0338650c81782e85c0b61682c8580ae1582a84007a0f01b0350680cc190310600bc1702d0440840f81e03a0700d01902604808810),(recBits% 11 0x7c2783f05e07c0518a2d4568750da1742a84d08a0f41a82aac556aa95428d516a2944a8850ea19429e43c4784b616b2d4538a694b29051ca30b816a2d0570ad1562a8548a814e2985287b0f41e0330650c816c2d0580ae1582003e0780d81a83105e0b41101f03c0740d81a03204c0900f),(recBits% 11 0x7c2780a3145e8ad0ea1b42e85509a1141a82aac556aa95428e51aa3145289510a14f21e22d85a8b496829c52ca514928e518a28b816e2d85a8ae1582ac548a814e2983d0790f019c330650c81742e05a0b015c2b04007e0f41e03606a0d0198310600bc168220420800f81e03a06c0d0190240440800f)]
theorem table49_0 : correct roots z49.1 d49_0 k49_0 = true := by decide +kernel
theorem single49_0 : fast roots z49.1 z49.2 d49_0 k49_0 1 = true := by decide +kernel
def q49_0 := quick z49.1 z49.2 d49_0 k49_0 2
theorem step49_0_0 : (pairRows.take 40).all q49_0 = true := by decide +kernel
theorem step49_0_1 : ((pairRows.drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_2 : (((pairRows.drop 40).drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q49_0 = true := by decide +kernel
theorem double49_0 : fast roots z49.1 z49.2 d49_0 k49_0 2 = true := by
  change pairRows.all q49_0 = true
  apply joinRows 40 step49_0_0
  apply joinRows 40 step49_0_1
  apply joinRows 40 step49_0_2
  exact step49_0_3
theorem checked49_0 : check roots z49.1 z49.2 d49_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table49_0 single49_0 double49_0
theorem pass49 : certify roots z49.1 z49.2 d49_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked49_0,Bool.and_self]
  · decide +kernel
theorem ready49 : ready (base roots) (OddTwo.Small.colour z49.1) z49.2 := word lab tri pass49
def z50 : ℕ × Shade := ((recBits% 11 0x700d42a8128a50ca082502d893115868891020941081902a042424288490820a4104888810c2102804908c0c41802a04805c0700d), 0)
def d50_0 : Data := ⟨![[(4, 6), (7, 1), (2, 5), (6, 8), (5, 4)], [(4, 7), (8, 3), (0, 2), (3, 6), (6, 1)], [(5, 6), (4, 3), (7, 4), (2, 7), (8, 1)], [(1, 5), (5, 3), (6, 4), (8, 6), (3, 8)]], ![[[20]], [[9], [65], [72]], [[20], [260]], [[10], [258], [65, 258]]]⟩
def k50_0 : Cache := ![(recBits% 11 0x3e13c1f82f0145e8ad14a1d43285d0aa1342283d06a0aab155aa851ca354628a512a2143a853c4784f016c2d45a4b414e29852ca514928e518a28b716a2d0568ac1542a0530a50f81ec3d0790d019c2f05d0b816c2c0570ac1001f83d0780d41a0330640c41802f05a0881081f03c0740d01902604808810),(recBits% 11 0xf84f07e028c517a2d4528750da1942a84d08a0aab1552a9550a3946a8c514a25442863c6788f09e02d25a0a694c296520a28b816e2d45a0ad1582ac550a91502985287c0f41e4338660ca1782e85b0b21602b04007c0f01b0340660c81702d0440841001f03c0740e01a03204c0800f),(recBits% 11 0x7c1f81f014568a50da1942e85508a0f41a82aac556aa55428e51aa2944a8650a790f19e23c25b0b596a2d25a0a714c296528a494828e5145c0b616a2b4560ab1522a0538a60f81ec3d0780cc1902f05d0b81682c8580aa1001f03c06c0d4198320600bc1702d0440800f81e03a06c0d01902604808810),(recBits% 11 0x3e13c1781f014628ad14a1942e84d07a0d41555aaa552a3946a8c512a2143a8650a790f19e02d65a4b414e29a52ca494828a2e05b8b61682b8568ac1522a05387b0f41e43c0680ce198328640bc1742e05b0b21602b05507e0f81e0350660c01782e05a0881082003e0700d81a03204c08810)]
theorem table50_0 : correct roots z50.1 d50_0 k50_0 = true := by decide +kernel
theorem single50_0 : fast roots z50.1 z50.2 d50_0 k50_0 1 = true := by decide +kernel
def q50_0 := quick z50.1 z50.2 d50_0 k50_0 2
theorem step50_0_0 : (pairRows.take 40).all q50_0 = true := by decide +kernel
theorem step50_0_1 : ((pairRows.drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_2 : (((pairRows.drop 40).drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q50_0 = true := by decide +kernel
theorem double50_0 : fast roots z50.1 z50.2 d50_0 k50_0 2 = true := by
  change pairRows.all q50_0 = true
  apply joinRows 40 step50_0_0
  apply joinRows 40 step50_0_1
  apply joinRows 40 step50_0_2
  exact step50_0_3
theorem checked50_0 : check roots z50.1 z50.2 d50_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table50_0 single50_0 double50_0
theorem pass50 : certify roots z50.1 z50.2 d50_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked50_0,Bool.and_self]
  · decide +kernel
theorem ready50 : ready (base roots) (OddTwo.Small.colour z50.1) z50.2 := word lab tri pass50
def z51 : ℕ × Shade := ((recBits% 11 0x3806a1541a8128a50c0a808c4960ac044082904a0840c810c118024642082904126224430610a012824032060098128240340640a80f), 1)
def d51_0 : Data := ⟨![[(1, 3), (3, 4), (8, 8), (7, 6), (5, 0)], [(0, 6), (2, 3), (6, 2), (4, 4), (7, 0)], [(4, 8), (8, 5), (2, 7), (6, 6), (3, 3)], [(7, 8), (8, 3), (4, 6), (5, 7), (6, 0)]], ![[[10], [258], [10, 384]], [[5], [17], [65]], [[12], [72], [72, 260]], []]⟩
def k51_0 : Cache := ![(recBits% 11 0x1f09e07c0517a2b4528750da1342283505558aa95428e518a2d44a8750ca14f19e23c2780b616b2d0538a694c296524a414728c2dc5a8b415a2b0558a814e2943e07b0f41e0340670cc1943205e0ba1702d8580ae1582a84007e0f81e0350680c41802f05a0881001f03a0700d81a03204c09010),(recBits% 11 0x3e0fc0f80a2f45a8a50ea1942e85509a1141e832ab554aa55428d518a2d4528850ea18f21e33c2780b616b2d25a0a714d296528a49481702dc5b0b415c2b4558aa15229c5307c0f21e0340660c81782e05b0b415c2b04007e0f81e0350680cc190310600bc170220420800e81c02604808810),(recBits% 11 0xf84f07e0bc0518a2f4528750da1942a84d08a0f41555aaa552aa14728d516a2944a8850ea14f21e23c05a8b494e29852ca514728c5145c0b716a2b8568ac1562a8548a814e2985287b0f41e4340670ca1782e85c0b21602b85607e0f01a8340660c81802e05a0880f81e03a0700d01902604808810),(recBits% 11 0x7c2783f0545e8b514a1d4368650aa1342283d05558aad552a951ca3145a89510a1d431e23c2780b596a2d2534a614b294520a39451702d85a8ae1582ac550a914e2985287c0f61e43c0680ce1943205e0ba16c2d0580ac1542003f07c0f41e0350680cc1903105e0b81682204207c0f01d03806c0d01902604808810)]
theorem table51_0 : correct roots z51.1 d51_0 k51_0 = true := by decide +kernel
theorem single51_0 : fast roots z51.1 z51.2 d51_0 k51_0 1 = true := by decide +kernel
def q51_0 := quick z51.1 z51.2 d51_0 k51_0 2
theorem step51_0_0 : (pairRows.take 40).all q51_0 = true := by decide +kernel
theorem step51_0_1 : ((pairRows.drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_2 : (((pairRows.drop 40).drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q51_0 = true := by decide +kernel
theorem double51_0 : fast roots z51.1 z51.2 d51_0 k51_0 2 = true := by
  change pairRows.all q51_0 = true
  apply joinRows 40 step51_0_0
  apply joinRows 40 step51_0_1
  apply joinRows 40 step51_0_2
  exact step51_0_3
theorem checked51_0 : check roots z51.1 z51.2 d51_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table51_0 single51_0 double51_0
theorem pass51 : certify roots z51.1 z51.2 d51_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked51_0,Bool.and_self]
  · decide +kernel
theorem ready51 : ready (base roots) (OddTwo.Small.colour z51.1) z51.2 := word lab tri pass51
def batch : Palette := [z48, z49, z50, z51]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B48

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B52
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z52 : ℕ × Shade := ((recBits% 11 0x700542a8328a09c0a81302202b12620b0960ac0442818c192124042882091120224300510921202382b04c0940c01602a0500700c), 1)
def d52_0 : Data := ⟨![[(6, 2), (5, 6), (3, 5), (4, 4), (8, 3)], [(2, 6), (4, 5), (7, 8), (6, 0), (0, 3)], [(2, 4), (8, 0), (7, 6), (5, 5), (6, 7)], [(4, 0), (8, 5), (1, 6), (3, 7), (7, 3)]], ![[[72]], [[17], [12, 17]], [], [[18], [130], [258]]]⟩
def k52_0 : Cache := ![(recBits% 11 0x3e0fc1781f0145e8b515a294368650ba1542283d06558aad54a8e51aa3145a8a512a1d432853c878cf116b2d2538a614b292520a394616e2d85a0ae15a2b0548a814e2943e0790f01a0330650b816c2d0590ae1582a84007e0f41e03606a0cc190310600b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x7c2783f03e028c517a2b43a86d0ca1742a84507a0d415562ab552aa14728b514a21432853c8784f016a2d25a0a714c296528a394628a2dc5b0b515c2b4560ab15429c530a50f81ec3d0780d019c3305d0b81682c0550800f81e83606a0cc1903005e0b81102104007c0e01b0340480880f),(recBits% 11 0xf84f07e028c517a2d4368650aa1342283d05558aad54aa851ca3545289510a18f11e13c05acb51692d0534a614b29051ca31451702d85a8ae1582ac550a914e2943e07b0f41e43c0680ce1983285e0ba1702d85a0b21602b8560aa1001f83e06c0d41a0330640c41802e05a0881082003e0700d81a0260440800f),(recBits% 11 0x1f07e0bc0518a2f45a8a50ea1542684507a0aaa954aa851aa2d4428750ca14f21e33c4784f016a2d25a0a714d296528a494828e518a28b716c2d45a0ae15a2ac550a915029c5307c0f41e4340670cc1942e85b0b21602b8560800f81e8360660c81882e05a0881081f03c0740d81a03204c0900f)]
theorem table52_0 : correct roots z52.1 d52_0 k52_0 = true := by decide +kernel
theorem single52_0 : fast roots z52.1 z52.2 d52_0 k52_0 1 = true := by decide +kernel
def q52_0 := quick z52.1 z52.2 d52_0 k52_0 2
theorem step52_0_0 : (pairRows.take 40).all q52_0 = true := by decide +kernel
theorem step52_0_1 : ((pairRows.drop 40).take 40).all q52_0 = true := by decide +kernel
theorem step52_0_2 : (((pairRows.drop 40).drop 40).take 40).all q52_0 = true := by decide +kernel
theorem step52_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q52_0 = true := by decide +kernel
theorem double52_0 : fast roots z52.1 z52.2 d52_0 k52_0 2 = true := by
  change pairRows.all q52_0 = true
  apply joinRows 40 step52_0_0
  apply joinRows 40 step52_0_1
  apply joinRows 40 step52_0_2
  exact step52_0_3
theorem checked52_0 : check roots z52.1 z52.2 d52_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table52_0 single52_0 double52_0
theorem pass52 : certify roots z52.1 z52.2 d52_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked52_0,Bool.and_self]
  · decide +kernel
theorem ready52 : ready (base roots) (OddTwo.Small.colour z52.1) z52.2 := word lab tri pass52
def z53 : ℕ × Shade := ((recBits% 11 0x1c0750aa0d409452860941080b01188ac04448290420640a4808590612622842852092120230440620c0148270300380680c), 0)
def d53_0 : Data := ⟨![[(1, 6), (8, 4), (4, 8), (6, 5), (5, 7)], [(4, 2), (3, 5), (6, 6), (5, 3), (2, 7)], [(7, 3), (2, 6), (3, 7), (8, 1), (5, 5)], [(0, 1), (7, 7), (4, 6), (6, 3), (8, 2)]], ![[[34], [66], [17, 34]], [[12]], [[12], [260], [136, 260]], [[129], [257]]]⟩
def k53_0 : Cache := ![(recBits% 11 0x3e13c1f80a3145a8a50ea1b43284d08a0f415562ab554aa14728c516a254428750c788f09e02d85a8b496829c52ca494728a2dc5a8b415a2b0540a714c2943e07b0f21e0340670c81782e85b0b21582a84007e0f81e83c06c0d41a0330620c01702d0440841001f03a0700d81a03204808810),(recBits% 11 0x7c2783f05e07c0517a2d4528750da1942e85509a0f41a82aac556aa95428e51aa3145289510a19429e43c2780b616b2d0538a694b294524a414628a2d85a8b415c2b0558aa15229c5307c0f61e8338660ca1782e05b0b21602b83e0780d81a8340620c01782d0420800f81e03806c0d0190240440800f),(recBits% 11 0x7c2782f0345a8a50ea1942e85509a0f419562ab552a354628b512a21439e33c4784f016c2d25a0a714d29852ca514929051ca314516e2d85a0ad1582ac550a814e2985287c0f61e43c0680ce1983205e0ba1702d8580ae1582a84007e0d81a8330640c41802e05a0881001e03a0700d8190260480800f),(recBits% 11 0x3e0fc1780a2f45a8ad14a1b43285d0aa0f419562ab554aa14728d518a2944a883c8788f09e02d85a8b494e29852ca514928e5185c0b716c2d45a0ae15a2b0558aa15029c5307c0f61e43c0680ce1943205e0b61682c8580ac1001f03d0780d41a0330640c41802f05c0881082003e0740e01b03404c09011)]
theorem table53_0 : correct roots z53.1 d53_0 k53_0 = true := by decide +kernel
theorem single53_0 : fast roots z53.1 z53.2 d53_0 k53_0 1 = true := by decide +kernel
def q53_0 := quick z53.1 z53.2 d53_0 k53_0 2
theorem step53_0_0 : (pairRows.take 40).all q53_0 = true := by decide +kernel
theorem step53_0_1 : ((pairRows.drop 40).take 40).all q53_0 = true := by decide +kernel
theorem step53_0_2 : (((pairRows.drop 40).drop 40).take 40).all q53_0 = true := by decide +kernel
theorem step53_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q53_0 = true := by decide +kernel
theorem double53_0 : fast roots z53.1 z53.2 d53_0 k53_0 2 = true := by
  change pairRows.all q53_0 = true
  apply joinRows 40 step53_0_0
  apply joinRows 40 step53_0_1
  apply joinRows 40 step53_0_2
  exact step53_0_3
theorem checked53_0 : check roots z53.1 z53.2 d53_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table53_0 single53_0 double53_0
theorem pass53 : certify roots z53.1 z53.2 d53_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked53_0,Bool.and_self]
  · decide +kernel
theorem ready53 : ready (base roots) (OddTwo.Small.colour z53.1) z53.2 := word lab tri pass53
def z54 : ℕ × Shade := ((recBits% 11 0x380b00d42a8128605c06624c45882c044682504205302600911212142484808a11221c3105308a1101802a050098128240320580a80c), 6)
def d54_0 : Data := ⟨![[(3, 0), (5, 7), (6, 8), (8, 3), (4, 2)], [(2, 3), (0, 5), (4, 7), (5, 4), (7, 0)], [(8, 1), (7, 4), (3, 3), (1, 7), (6, 2)], [(5, 0), (8, 7), (6, 1), (2, 4), (7, 5)]], ![[[96], [18, 96], [24, 96]], [[17], [36], [18, 36]], [[66], [130], [12, 66]], [[36], [260]]]⟩
def k54_0 : Cache := ![(recBits% 11 0xf84f05e07c0518a2d4568750ba1542683d06a0aab155aa951ca3145a8a510a1d432853c8780b616b2d2538a694b294524a41461702dc5b0b415c2b4560aa1522a05287b0f41e4338650c81742e05b0ae1582a84007e0f81e83606a0d0198310600bc1082003e0780e81c0360680c8130240440800f),(recBits% 11 0x7c1f82f03e028bd16a2b43a86d0ca1742a84d07a0aaad552a9550a354628b510a1d429e43c4784b616b2d45a4b414e29852ca514828e5145c0b615c2b0558aa15229c5287c0f21e0340670ca1742d85a0b21602003f07c0f41b0350680c81883005a0881082003e0740e01b0260480880f),(recBits% 11 0x3e13c1f82a3145e8b515a1d43285d09a1141d562ab550a394528850ea14f19e13c05acb4968298528a414728c5145c0b716c2d45a0ae1582ac550a915029c530a50f81ec3c0680ce198328640bc1702d85a0b21602b0550800fc1e8360660c81882e05a0800f81e03a0700d81a03204c08810),(recBits% 11 0x3e0fc1780a3145a8750da1942a84d07a0aaad552a9550a354628b514a2143a8650a790f19e12d85acb496829c52ca51492905185b0b515c2b4560ab1522a0538a60f81e83c8780d0198328640bc1742e05b0b21602b8560aa1001e83c06a0d0198320620c01782d0440800f81e03a06c0d0190260480800f)]
theorem table54_0 : correct roots z54.1 d54_0 k54_0 = true := by decide +kernel
theorem single54_0 : fast roots z54.1 z54.2 d54_0 k54_0 1 = true := by decide +kernel
def q54_0 := quick z54.1 z54.2 d54_0 k54_0 2
theorem step54_0_0 : (pairRows.take 40).all q54_0 = true := by decide +kernel
theorem step54_0_1 : ((pairRows.drop 40).take 40).all q54_0 = true := by decide +kernel
theorem step54_0_2 : (((pairRows.drop 40).drop 40).take 40).all q54_0 = true := by decide +kernel
theorem step54_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q54_0 = true := by decide +kernel
theorem double54_0 : fast roots z54.1 z54.2 d54_0 k54_0 2 = true := by
  change pairRows.all q54_0 = true
  apply joinRows 40 step54_0_0
  apply joinRows 40 step54_0_1
  apply joinRows 40 step54_0_2
  exact step54_0_3
theorem checked54_0 : check roots z54.1 z54.2 d54_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table54_0 single54_0 double54_0
theorem pass54 : certify roots z54.1 z54.2 d54_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked54_0,Bool.and_self]
  · decide +kernel
theorem ready54 : ready (base roots) (OddTwo.Small.colour z54.1) z54.2 := word lab tri pass54
def z55 : ℕ × Shade := ((recBits% 11 0x3806a154082102a04c0880ec49612c14448851020a410815021812424808590620a24c4408610a210318520a2140248440640c01502904a0640c00e), 2)
def d55_0 : Data := ⟨![[(8, 4), (7, 1), (1, 0), (5, 5), (6, 7)], [(3, 4), (8, 3), (6, 1), (7, 8), (4, 0)], [(0, 5), (2, 6), (6, 0), (4, 3), (5, 4)], [(5, 3), (3, 1), (4, 4), (7, 0), (8, 6)]], ![[[34], [130], [258]], [[24], [72], [24, 260]], [[5], [65]], []]⟩
def k55_0 : Cache := ![(recBits% 11 0xf84f07e0a8c517a2d43685d09a1141e832ab554aa14728a512a2143a853c4784f016b2d45a4b414d296528a414728c5145c0b616a2d0570aa14e2985287c0f61e83c8780ce198328640bc1742d85a0b21602b8550800f81e83c06c0d4198320620c01782e05a0881081f03c0740e01a03204c09010),(recBits% 11 0x7c2782f014628bd14a1d4368650aa1341e82aac554aa54728c516a2944a8750a790f19e13c05b0b594e296528a494828c5145c0b616a2d0570ad1562a8548a814e2985287a0f219c330650c81742e05b0b41602b0550800fc1f03d06c0d41a0330620c01782e0440841001e03806c0d01902604808810),(recBits% 11 0xf84f07e0bc0f80a3145e8b514a1d4368650ba1542684507a0cab155aaa552aa14728d518a2d44a8750c78cf09e02d85a4b414e29a52ca51492902dc5b0b415a2b0558aa15029c5307c0f41e43c0680cc1902f05c0b61682c8570ac1001f83e06c0d41a0320620c01782e0440800f01d03804808810),(recBits% 11 0x1f05e07c0517a2d45286d0ca1742a84507a0d415562aa550a394628b514a2543a863c878cf11e12d85acb514e29a530a594a29051ca31451702dc5b0b515c2b4560a915029c5307c0f61e0340670ca1902f05d0b61682c8580aa1001f83e0780d41a0320620c01782d0440841001f03a06c0d0190260480800f)]
theorem table55_0 : correct roots z55.1 d55_0 k55_0 = true := by decide +kernel
theorem single55_0 : fast roots z55.1 z55.2 d55_0 k55_0 1 = true := by decide +kernel
def q55_0 := quick z55.1 z55.2 d55_0 k55_0 2
theorem step55_0_0 : (pairRows.take 40).all q55_0 = true := by decide +kernel
theorem step55_0_1 : ((pairRows.drop 40).take 40).all q55_0 = true := by decide +kernel
theorem step55_0_2 : (((pairRows.drop 40).drop 40).take 40).all q55_0 = true := by decide +kernel
theorem step55_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q55_0 = true := by decide +kernel
theorem double55_0 : fast roots z55.1 z55.2 d55_0 k55_0 2 = true := by
  change pairRows.all q55_0 = true
  apply joinRows 40 step55_0_0
  apply joinRows 40 step55_0_1
  apply joinRows 40 step55_0_2
  exact step55_0_3
theorem checked55_0 : check roots z55.1 z55.2 d55_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table55_0 single55_0 double55_0
theorem pass55 : certify roots z55.1 z55.2 d55_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked55_0,Bool.and_self]
  · decide +kernel
theorem ready55 : ready (base roots) (OddTwo.Small.colour z55.1) z55.2 := word lab tri pass55
def batch : Palette := [z52, z53, z54, z55]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B52

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B56
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z56 : ℕ × Shade := ((recBits% 11 0x1c052820941181301a02c04622c41612c0442820c19222404288490820c4144908a112214310610a2128238320620c01301b02c0500680c), 2)
def d56_0 : Data := ⟨![[(7, 6), (3, 3), (1, 5), (4, 1), (8, 8)], [(2, 0), (4, 3), (5, 7), (6, 1), (7, 8)], [(5, 0), (2, 1), (8, 3), (6, 4), (7, 7)], [(4, 7), (8, 5), (0, 1), (3, 8), (5, 3)]], ![[[24], [130], [6, 24]], [[96]], [[36], [384], [36, 257]], [[17], [257], [96, 257]]]⟩
def k56_0 : Cache := ![(recBits% 11 0x3e0fc1781a2f45a8ad0da1742a84507a0d415562ab554a3945a89510a1d431e33c4784f016c2d65a0a714d296528a494828e5185c0b716c2d45a0ae15a2ac548a814e2985287c0f41a0330650c81782d85a0ae1582a84007e0f81e03606a0c81883005e0b41081f03c0740e01a03204c0900f),(recBits% 11 0x1f07e0bc0f80a3145e8b515a1d4368650ba1542684506a0aaad552a9550a3145a8a510a1d431e13c05b0b51692d0538a594a29251ca31451702dc5a8ae15a2ac550a91502985287c0f61e83c0680ce1982f05d0b81682c0570aa1001f83d06c0d41a0330620c01782e05a0841001f03a0700d81a0260480880f),(recBits% 11 0x3e07c0518a2f4528750da1742a84506a0aaad552a9550a354628a510a1d431e43c4784b616a2d25a0a614b294524a394628a2e05b0ae15a2b0558a915029c5307c0f61e83c8780d019c330640bc1702d85a0b21602b8560aa0fc1f03c06c0d41a0330620bc1702d0440841001e03a0700d8190260480800f),(recBits% 11 0x1f09e0fc1780a3145e8b514a1d4368650aa13421562aa552aa14728d516a2944a8850ca14f11e13c05b0b516829c534a614b292520a314516e2d85a8b415a2b0558aa1502985287c0f41e4340670cc1942f05d0b816c2c8560800f81e8360680cc1903105c0b41102003e0780e81c0320480800f)]
theorem table56_0 : correct roots z56.1 d56_0 k56_0 = true := by decide +kernel
theorem single56_0 : fast roots z56.1 z56.2 d56_0 k56_0 1 = true := by decide +kernel
def q56_0 := quick z56.1 z56.2 d56_0 k56_0 2
theorem step56_0_0 : (pairRows.take 40).all q56_0 = true := by decide +kernel
theorem step56_0_1 : ((pairRows.drop 40).take 40).all q56_0 = true := by decide +kernel
theorem step56_0_2 : (((pairRows.drop 40).drop 40).take 40).all q56_0 = true := by decide +kernel
theorem step56_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q56_0 = true := by decide +kernel
theorem double56_0 : fast roots z56.1 z56.2 d56_0 k56_0 2 = true := by
  change pairRows.all q56_0 = true
  apply joinRows 40 step56_0_0
  apply joinRows 40 step56_0_1
  apply joinRows 40 step56_0_2
  exact step56_0_3
theorem checked56_0 : check roots z56.1 z56.2 d56_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table56_0 single56_0 double56_0
theorem pass56 : certify roots z56.1 z56.2 d56_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked56_0,Bool.and_self]
  · decide +kernel
theorem ready56 : ready (base roots) (OddTwo.Small.colour z56.1) z56.2 := word lab tri pass56
def z57 : ℕ × Shade := ((recBits% 11 0xe02a85506a04a382102a04b11620b096022244281c9090a2104184908810c214310520a21242202a0520a0130240360540680c), 0)
def d57_0 : Data := ⟨![[(6, 8), (8, 3), (2, 7), (1, 4), (5, 2)], [(7, 1), (6, 6), (5, 3), (8, 5), (0, 7)], [(4, 3), (2, 5), (7, 7), (3, 1), (8, 2)], [(5, 7), (4, 8), (7, 2), (3, 3), (6, 1)]], ![[[6], [36]], [[33], [33, 260], [33, 384]], [[260]], [[72]]]⟩
def k57_0 : Cache := ![(recBits% 11 0x3e13c1780a3145e8a50ea1942a84d08a0f415562ab554aa55428e518a2d45289510a1d431e33c4784b596a2d2538a614b29251ca30b51682b0558aa15029c530a50f81e83c8780d019c328640b816c2d0590b015c2b0550800fc1e83c06c0cc190310600bc1702d04407c0e01a03204c0880f),(recBits% 11 0xf84f05e068c516a2b43a8650aa0f41a82aac556aa94728d518a2d4428750c790f19e02d85acb516829c530a514828e5145c0b716a2d0570ad1562a05287c0f61e83c8780d019c330640bc1742e05b0b41602b8560800fc1f03d0780d41a0330640bc1702d0440841001f03c0700d81a0320480800f),(recBits% 11 0x7c1f81f0145a8a50da1942e85508a0f41a82aac552aa14728d516a2944a8850ca14f21e33c4784f016a2d25a0a714d298528a494828e518a28b816e2d85a0ae1582ac550a915029c530a50f81e83c8680ce1982e85c0b61642b8560800f81e0360660c81882f05a0881082003c0700d81902604808810),(recBits% 11 0x1f09e0fc0f80a2f45a8ad14a1d4368650ba1542684507a0d415562a9550a3946a8b514a25442853c6788f09692d0534a614b294520a394628a2e05b8b616a2b4560ab1522a0538a60f81e83c0680ce1983205e0ba1682c0570aa1001f03d0780d81a0330620bc1702d0440841001e03a0700d0190260440800f)]
theorem table57_0 : correct roots z57.1 d57_0 k57_0 = true := by decide +kernel
theorem single57_0 : fast roots z57.1 z57.2 d57_0 k57_0 1 = true := by decide +kernel
def q57_0 := quick z57.1 z57.2 d57_0 k57_0 2
theorem step57_0_0 : (pairRows.take 40).all q57_0 = true := by decide +kernel
theorem step57_0_1 : ((pairRows.drop 40).take 40).all q57_0 = true := by decide +kernel
theorem step57_0_2 : (((pairRows.drop 40).drop 40).take 40).all q57_0 = true := by decide +kernel
theorem step57_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q57_0 = true := by decide +kernel
theorem double57_0 : fast roots z57.1 z57.2 d57_0 k57_0 2 = true := by
  change pairRows.all q57_0 = true
  apply joinRows 40 step57_0_0
  apply joinRows 40 step57_0_1
  apply joinRows 40 step57_0_2
  exact step57_0_3
theorem checked57_0 : check roots z57.1 z57.2 d57_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table57_0 single57_0 double57_0
theorem pass57 : certify roots z57.1 z57.2 d57_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked57_0,Bool.and_self]
  · decide +kernel
theorem ready57 : ready (base roots) (OddTwo.Small.colour z57.1) z57.2 := word lab tri pass57
def z58 : ℕ × Shade := ((recBits% 11 0x700541a8128e0940980d016022c25828851020a412821029823004889090820e24848890114188308600a0128240460620900d01902c0500680c), 1)
def d58_0 : Data := ⟨![[(3, 4), (7, 8), (0, 6), (8, 5), (4, 2)], [(2, 3), (1, 8), (6, 7), (7, 5), (4, 0)], [(8, 6), (7, 4), (6, 2), (5, 3), (2, 8)], [(3, 5), (5, 2), (8, 0), (6, 4), (4, 8)]], ![[[17], [129], [129, 260]], [[18], [130], [18, 36]], [[260], [96, 260]], [[96]]]⟩
def k58_0 : Cache := ![(recBits% 11 0x7c2782f014628b515a1942e85509a0d415562ab554a3946a8c514a21429e43c4784f016c2d65a4a714d29852ca51492905145c0b716c2d45a0ae15a2b0558a91502985287b0f41e4338660ca1902e05b0b41602b03f07c0f41b0350680cc1883005c0881081f03c0740d0190260480800f),(recBits% 11 0x7c2782f03e028c517a2d4568750da1942a84d08a0d415562aa552a394528950ea19429e43c2780b616b2d25a0a714d294524a41451702dc5a8ae15a2b0550a814e2985287b0f21e0338660ca1702d0580ae1582a84007e0f81e8350680c81883005e0b8168220420800e81b03404c09011),(recBits% 11 0x3e13c1f82a2f45a8750da1742684507a0cab1552a851ca354628a512a21429e43c2780b616b2d2538a694b294520a314516c2d45a0ae1582a8548a714c2943e07b0f41e43c0670cc1943205e0ba1702d85a0b21602b85507e0f41e03606a0d0198320620c01782e05a0841001f03806c0d0190260440800f),(recBits% 11 0x7c2783f03e028c515a2943a86d0aa1342283505558aad552a951ca354628b514a254428750a790f116c2d45a4a714c296528a394628a2e05b8b61682b8560aa1522a05287b0f41e4338660ca1902e85c0b615c2b0550800fc1f03606a0cc1883005e0b81102104007c0f01d03806c0d0130240440800f)]
theorem table58_0 : correct roots z58.1 d58_0 k58_0 = true := by decide +kernel
theorem single58_0 : fast roots z58.1 z58.2 d58_0 k58_0 1 = true := by decide +kernel
def q58_0 := quick z58.1 z58.2 d58_0 k58_0 2
theorem step58_0_0 : (pairRows.take 40).all q58_0 = true := by decide +kernel
theorem step58_0_1 : ((pairRows.drop 40).take 40).all q58_0 = true := by decide +kernel
theorem step58_0_2 : (((pairRows.drop 40).drop 40).take 40).all q58_0 = true := by decide +kernel
theorem step58_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q58_0 = true := by decide +kernel
theorem double58_0 : fast roots z58.1 z58.2 d58_0 k58_0 2 = true := by
  change pairRows.all q58_0 = true
  apply joinRows 40 step58_0_0
  apply joinRows 40 step58_0_1
  apply joinRows 40 step58_0_2
  exact step58_0_3
theorem checked58_0 : check roots z58.1 z58.2 d58_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table58_0 single58_0 double58_0
theorem pass58 : certify roots z58.1 z58.2 d58_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked58_0,Bool.and_self]
  · decide +kernel
theorem ready58 : ready (base roots) (OddTwo.Small.colour z58.1) z58.2 := word lab tri pass58
def z59 : ℕ × Shade := ((recBits% 11 0x3806a04a281502603404624c4161a2144082904a0840c814c118130042483892122228440850c4184290510a0128228440620ac130250480640c014), 2)
def d59_0 : Data := ⟨![[(3, 1), (5, 3), (8, 8), (2, 4), (6, 6)], [(0, 4), (7, 1), (5, 0), (8, 7), (3, 5)], [(4, 5), (6, 4), (8, 3), (5, 1), (7, 0)], [(7, 4), (2, 8), (6, 3), (1, 1), (4, 0)]], ![[[36], [10, 36]], [[9], [257]], [], [[6], [18], [18, 65]]]⟩
def k59_0 : Cache := ![(recBits% 11 0xf84f07e07c0518a2b45286d0ba1542684506a0aab155aaa51ca354628b514a2143a8650a78cf11e02d65a8b494d29852ca514828c5145b0b415c2b4560aa1522a0538a50f61e83c8680cc1943205e0b816c2d0590b015c2a84007c0f41b0350660c41802f05c0881001e03a06c0d0130240440800f),(recBits% 11 0x3e13c1780a314568a50ea1942e85507a0caad552a851ca3145289510a1cf21e13c05acb496829c534a614b294524a414728c2e05b8b51682b4558aa1522a05307b0f41e43c0680cc1943205e0ba1702d8590b015c2b03f07c0f41e0350680cc1902f05c0881082003e0780e81c03604c09010),(recBits% 11 0x7c1f81f0145e8ad14a1d43685d0aa13422832ab552aa146a8c516a294428750ca14f21e23c05acb516829c534a614a292520a39451702d85a8b415c2b0558a914e2985287c0f61e83c8680ce1983285e0ba1702c8580ac1001f83e07a0f01b0350680cc190310600bc1702d0440840f81e03a06c0d0190240440800f),(recBits% 11 0x1f09e0fc1781a2f45a8a50ea1942e85509a1141e83505558aad54a8e518a2d44a8850ea18f21e33c2780b59692d0538a594a292520a28b816e2d85a0ae1582ac550a915029c530a50f61e83c8780ce1983205c0b61602b0550800fc1f03c06c0d0190310600bc1702d0440780e81b0320440800f)]
theorem table59_0 : correct roots z59.1 d59_0 k59_0 = true := by decide +kernel
theorem single59_0 : fast roots z59.1 z59.2 d59_0 k59_0 1 = true := by decide +kernel
def q59_0 := quick z59.1 z59.2 d59_0 k59_0 2
theorem step59_0_0 : (pairRows.take 40).all q59_0 = true := by decide +kernel
theorem step59_0_1 : ((pairRows.drop 40).take 40).all q59_0 = true := by decide +kernel
theorem step59_0_2 : (((pairRows.drop 40).drop 40).take 40).all q59_0 = true := by decide +kernel
theorem step59_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q59_0 = true := by decide +kernel
theorem double59_0 : fast roots z59.1 z59.2 d59_0 k59_0 2 = true := by
  change pairRows.all q59_0 = true
  apply joinRows 40 step59_0_0
  apply joinRows 40 step59_0_1
  apply joinRows 40 step59_0_2
  exact step59_0_3
theorem checked59_0 : check roots z59.1 z59.2 d59_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table59_0 single59_0 double59_0
theorem pass59 : certify roots z59.1 z59.2 d59_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked59_0,Bool.and_self]
  · decide +kernel
theorem ready59 : ready (base roots) (OddTwo.Small.colour z59.1) z59.2 := word lab tri pass59
def batch : Palette := [z56, z57, z58, z59]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready56
  · exact ready57
  · exact ready58
  · exact ready59
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B56

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B60
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z60 : ℕ × Shade := ((recBits% 11 0x700542a8350208c0a80ec4d60ac044488504a0640860490920214420820921202284488810c1883005009412422832050098128240320600b015), 1)
def d60_0 : Data := ⟨![[(6, 4), (2, 0), (8, 6), (4, 8), (7, 7)], [(8, 5), (6, 6), (0, 3), (5, 8), (4, 0)], [(7, 0), (3, 2), (1, 8), (8, 3), (4, 4)], [(2, 7), (5, 6), (6, 0), (3, 8), (7, 4)]], ![[], [[257], [18, 257]], [[130], [258], [136, 258]], [[12], [136], [12, 96]]]⟩
def k60_0 : Cache := ![(recBits% 11 0x1f07e07c0518a2f4528750da1742683505556aa55428d518a2d4528850ea19429e43c6788f096c2d65a8b494e29a530a594929051ca30b816e2d85a0ad1582ac550a915029c5307c0f41e43c0680cc1902f05b0b41642b8560aa1001f83e06c0d41a0330640c01782e05a0881082003c0740e0190260480880f),(recBits% 11 0xf84f07e0bc0d18a2f45a8ad0ea1b43285d09a0cab155aaa550a3946a8c516a2944a8850c790f11e02d85acb414e29a530a494828a2e05b0b515c2b0558aa1522985287b0f41e4338660ca1902e85c0b41602b0550800fc1f03d0780d81a8340660c81883005c0b41102103e0780e81c0320480800f),(recBits% 11 0x3e13c1781a3145a8a50ba1542683505558aad5528e51aa254428750c790f19e23c05b0b516829c534a594a292520a394628a2e05b8b616a2d0570ad1562a8540a714c2943d87a0f019c330650c81742d85a0b015c2a83f07c0f01b0350640c41802f05a0880f81e03a0700d81a03204c09010),(recBits% 11 0x7c1f82f03e028c517a2d45686d0ca1742a84d07a0d415552a851aa3145a8a510a1d432853c878cf016c2d25a0a714d296528a494828c5145c0b716c2b8568ac15029c5287c0f41e43c0680ce1983285e0ba1702d0590b015c2b05507c0f41b0340660c81882f05c0881082003e0740e01b0260480800f)]
theorem table60_0 : correct roots z60.1 d60_0 k60_0 = true := by decide +kernel
theorem single60_0 : fast roots z60.1 z60.2 d60_0 k60_0 1 = true := by decide +kernel
def q60_0 := quick z60.1 z60.2 d60_0 k60_0 2
theorem step60_0_0 : (pairRows.take 40).all q60_0 = true := by decide +kernel
theorem step60_0_1 : ((pairRows.drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_2 : (((pairRows.drop 40).drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q60_0 = true := by decide +kernel
theorem double60_0 : fast roots z60.1 z60.2 d60_0 k60_0 2 = true := by
  change pairRows.all q60_0 = true
  apply joinRows 40 step60_0_0
  apply joinRows 40 step60_0_1
  apply joinRows 40 step60_0_2
  exact step60_0_3
theorem checked60_0 : check roots z60.1 z60.2 d60_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table60_0 single60_0 double60_0
theorem pass60 : certify roots z60.1 z60.2 d60_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked60_0,Bool.and_self]
  · decide +kernel
theorem ready60 : ready (base roots) (OddTwo.Small.colour z60.1) z60.2 := word lab tri pass60
def z61 : ℕ × Shade := ((recBits% 11 0x1c05802a041182102a04c0680b01188ac258288905a05408608c0122242480830921222404488810a184300520a01282484808e0cc1402604a0680700c), 3)
def d61_0 : Data := ⟨![[(2, 1), (6, 8), (8, 4), (7, 0), (3, 2)], [(3, 5), (4, 2), (8, 8), (6, 6), (5, 1)], [(5, 4), (7, 7), (0, 1), (8, 2), (4, 0)], [(7, 1), (2, 6), (4, 4), (1, 2), (5, 8)]], ![[[12], [136], [12, 384]], [[96], [17, 96]], [[33], [257], [18, 33]], [[6], [130], [20, 130]]]⟩
def k61_0 : Cache := ![(recBits% 11 0x7c2781f014628bd15a1d43685d0aa1342283505552aa14728c514a2543a8650a790f19e23c05acb516829c530a51492905145c0b716c2d4570ad1582ac550a814e2985287b0f41e43c0680ce1983285e0ba1702d85a0b21602b85507e0f81a8340660c01782e05a0881081f03a06c0d0130240440800f),(recBits% 11 0x3e13c1f81a3145e8ad14a1d42e85509a1141a82aac556aa954a8e51aa2d45289510a1d432853c4784b616a2d2538a614b294524a394628a2dc5b0b51682b4560ab1542a0538a50f81ec3d0680ce1982f05d0b81682c8580aa1001f83d06a0d01983105e0b81102104007c0f01d03806c0d01902604808810),(recBits% 11 0xf84f05e028c516a2b4528750ca1742a84d05558aad5528e51aa3145289510a14f21e33c4784b616b2d45a0a694c296528a494828c2e05b8b615c2b4560ab1522983d87a0f21e0338660ca1902e85c0b41602b0550800fc1f03d0780d81a8330640c41802e05a0881082003e0700d0190260480800f),(recBits% 11 0x1f09e0fc1781a3145e8b514a1d43285509a1141e83505558aad54a8c516a254428750c78cf11e13c05b0b596a2d25a0a714c296528a494828c5145b8b61682b0558aa14e2985287c0f61e43c0680ce1902f05b0b41602b05507e0f81e0360680cc1883005e0b41101e03a0700d8190260440800f)]
theorem table61_0 : correct roots z61.1 d61_0 k61_0 = true := by decide +kernel
theorem single61_0 : fast roots z61.1 z61.2 d61_0 k61_0 1 = true := by decide +kernel
def q61_0 := quick z61.1 z61.2 d61_0 k61_0 2
theorem step61_0_0 : (pairRows.take 40).all q61_0 = true := by decide +kernel
theorem step61_0_1 : ((pairRows.drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_2 : (((pairRows.drop 40).drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q61_0 = true := by decide +kernel
theorem double61_0 : fast roots z61.1 z61.2 d61_0 k61_0 2 = true := by
  change pairRows.all q61_0 = true
  apply joinRows 40 step61_0_0
  apply joinRows 40 step61_0_1
  apply joinRows 40 step61_0_2
  exact step61_0_3
theorem checked61_0 : check roots z61.1 z61.2 d61_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table61_0 single61_0 double61_0
theorem pass61 : certify roots z61.1 z61.2 d61_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked61_0,Bool.and_self]
  · decide +kernel
theorem ready61 : ready (base roots) (OddTwo.Small.colour z61.1) z61.2 := word lab tri pass61
def z62 : ℕ × Shade := ((recBits% 11 0xd4094304a0540981101d89310584b0560222442825042043026009110a2124144909110c184300530941182282b04c0941201802a0500700c), 3)
def d62_0 : Data := ⟨![[(7, 4), (5, 5), (0, 0), (6, 7), (2, 2)], [(5, 8), (8, 6), (7, 2), (6, 0), (4, 5)], [(6, 8), (3, 1), (4, 2), (8, 5), (2, 7)], [(1, 2), (3, 5), (5, 1), (7, 8), (4, 0)]], ![[[33], [65]], [[384], [20, 384]], [[20]], [[10], [34], [34, 136]]]⟩
def k62_0 : Cache := ![(recBits% 11 0x3e13c1f81a2f45a8ad0ea1942e85509a1141a82aac556aa954a8e51aa3145a89510a18f21e23c05b0b516929c530a594a28c5145b8b61682b8568aa1522a03e07b0f41e43c0670cc1943205e0ba1702d8590b01582a83f07a0f01b0350680cc1903105c0b41082003e0780e01a03204c0900f),(recBits% 11 0x1f09e028c517a2d4528750da1942a84d08a0eab155aa851ca3545a8a512a21432853c8788f096c2d45a4b414e298528a494628a2e05b8b615c2b0558a915029c5307b0f41e43c0670cc1942e85c0b61682c0570aa1001f03d0780d81a8340660c41802f05c0b41102104007c0f01d03806c0d0190240440800f),(recBits% 11 0x3e13c1781f0145a8ad14a1942e85509a0f419562ab554aa14728d518a2d45289510a1d429e43c6788f096c2d65a8a714d29852ca494828c2dc5b0b51682b8568ac1562a8548a814e2985287c0f61e0338650bc1742d85a0b21602b05507e0f81e03606a0d01802f05a0841001e03806c0d0190260440800f),(recBits% 11 0x1f05e07c0518a2f45a8ad14a1d4368650ba1341e83505558aa95428e518a2d44a8650a790f19e13c05b0b596a2d0538a694c296524a414728c2e05b8b51682b4558a91502985287b0f41e0330650c81742e05b0b015c2b05507e0f81e0360680c41802f05a0881081f03a0700d81a03204c09011)]
theorem table62_0 : correct roots z62.1 d62_0 k62_0 = true := by decide +kernel
theorem single62_0 : fast roots z62.1 z62.2 d62_0 k62_0 1 = true := by decide +kernel
def q62_0 := quick z62.1 z62.2 d62_0 k62_0 2
theorem step62_0_0 : (pairRows.take 40).all q62_0 = true := by decide +kernel
theorem step62_0_1 : ((pairRows.drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_2 : (((pairRows.drop 40).drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q62_0 = true := by decide +kernel
theorem double62_0 : fast roots z62.1 z62.2 d62_0 k62_0 2 = true := by
  change pairRows.all q62_0 = true
  apply joinRows 40 step62_0_0
  apply joinRows 40 step62_0_1
  apply joinRows 40 step62_0_2
  exact step62_0_3
theorem checked62_0 : check roots z62.1 z62.2 d62_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table62_0 single62_0 double62_0
theorem pass62 : certify roots z62.1 z62.2 d62_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked62_0,Bool.and_self]
  · decide +kernel
theorem ready62 : ready (base roots) (OddTwo.Small.colour z62.1) z62.2 := word lab tri pass62
def z63 : ℕ × Shade := ((recBits% 11 0x1c0550e514a182304205409811015882c258088505a0640a604c012221442483105208220430610c0144250320620c01201a03005c0680c), 3)
def d63_0 : Data := ⟨![[(7, 0), (6, 5), (5, 7), (1, 2), (8, 1)], [(0, 5), (4, 6), (3, 8), (5, 2), (8, 0)], [(2, 6), (3, 5), (6, 2), (4, 7), (5, 8)], [(4, 1), (7, 7), (2, 4), (8, 5), (6, 0)]], ![[[34], [258]], [[17], [257], [17, 136]], [[12], [20]], [[384], [17, 384]]]⟩
def k63_0 : Cache := ![(recBits% 11 0x1f07e0bc0d17a2d4568a50ba1541e83505558aa954a8e518a2d44a8850ea18f21e33c05b0b596a2d0538a614a292520a28b816e2d4558aa1522a0530a50f81ec3d0790f01a0330650c81782e05b0b41642c0570ac1001f83d0780d81a0330600bc1702d0440800f01d03806c0d0190260440800f),(recBits% 11 0x3e0fc1781f0145e8b515a294368650ba1541e832ac552aa14728d516a2944a8850e790f11e13c05b0b59692d0538a694c294524a414728c2d85a8b415c2b0558aa15229c5307c0f61e0340660c81782e85c0b41602b84007e0f41e0350660c81883005c0881082003e0740e01a02604808810),(recBits% 11 0xf84f07e0bc0f80a3145e8b515a1d43285d0aa1342283505558aad5428d518a2d45289510a1d431e33c2780b616b2d0538a694b292518a28b716c2d4568ac1562a8540a714c2943e07a0f01a03285e0b816c2d0590ae1582a84007c0d81a8340640c41802f05a0881082003806c0d0130240440800f),(recBits% 11 0xf84f014628ad14a1d43285509a0f41a82aac556aa95428e51aa3145289510a1d429e33c4784f016b2d25a0a694c296528a414728a2dc5a8b415c2b4560ab1522a0530a50f81ec3d0790d019c3285e0ba16c2c0570ac1001f83c06a0d0198320620c01782e04407c0f01d0380680c8130240440800f)]
theorem table63_0 : correct roots z63.1 d63_0 k63_0 = true := by decide +kernel
theorem single63_0 : fast roots z63.1 z63.2 d63_0 k63_0 1 = true := by decide +kernel
def q63_0 := quick z63.1 z63.2 d63_0 k63_0 2
theorem step63_0_0 : (pairRows.take 40).all q63_0 = true := by decide +kernel
theorem step63_0_1 : ((pairRows.drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_2 : (((pairRows.drop 40).drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q63_0 = true := by decide +kernel
theorem double63_0 : fast roots z63.1 z63.2 d63_0 k63_0 2 = true := by
  change pairRows.all q63_0 = true
  apply joinRows 40 step63_0_0
  apply joinRows 40 step63_0_1
  apply joinRows 40 step63_0_2
  exact step63_0_3
theorem checked63_0 : check roots z63.1 z63.2 d63_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table63_0 single63_0 double63_0
theorem pass63 : certify roots z63.1 z63.2 d63_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked63_0,Bool.and_self]
  · decide +kernel
theorem ready63 : ready (base roots) (OddTwo.Small.colour z63.1) z63.2 := word lab tri pass63
def batch : Palette := [z60, z61, z62, z63]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B60
