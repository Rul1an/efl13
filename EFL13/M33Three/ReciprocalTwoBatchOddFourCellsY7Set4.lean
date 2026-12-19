module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B64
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

def z64 : ℕ × Shade := ((recBits% 11 0xe0394104a08c0a81101602311584b01112214148250418230248884908208248438620c21802984a092118188300560981201802c0540a00d), 6)
def d64_0 : Data := ⟨![[(7, 3), (8, 4), (6, 8), (4, 1), (3, 2)], [(8, 7), (6, 5), (5, 2), (1, 4), (7, 1)], [(4, 2), (5, 3), (2, 0), (6, 7), (7, 4)], [(8, 2), (4, 3), (5, 7), (2, 5), (3, 0)]], ![[[72], [384], [24, 384]], [[130], [258]], [[36], [24, 36]], [[12], [24], [24, 258]]]⟩
def k64_0 : Cache := ![(recBits% 11 0xf84f074628bd16a2943a86d0ca1542684507556aa954a8e51aa3145a89510a1d431e43c6784f016b2d0538a694b292518a28b816e2d85a0ae15a2b0558aa1522a0530a50f41e43c0680ca1902f05c0b61682c8570aa0fc1f03d06a0cc1903005e0b81682204007c0f01d03806c0d0190240440800f),(recBits% 11 0xf83f05e068c517a2d4568750ca1342283d06556aa954aa8518a2d4428750ca14f21e33c05b0b516829c530a514828e5145c0b51682b8558aa1522a0530a50f81ec3d0790d019c330650c81782e05b0b41642b8560aa1001f83e07a0f01b0340660c81883005e0b41001f03c0740e01b03404c0800f),(recBits% 11 0x7c1f82f03e028c517a2b4528750da1942e85509a1141e82aab554aa55428c516a294428650a790f11e02d45a4b414e298528a494728c5145b8b415c2b4550a915029c5287c0f41e4340670ca1782e85c0b61602b8560800fc1e03606a0d0198320620c01782e05a0881081f03c0740d01902604808810),(recBits% 11 0xf84f07e0bc0d18a2d4568750ca1742684507556aa954aa851ca3545a8a510a1d432853c878cf09e02d65a8b496829c534a614a292520a394628a2e05a8b415a2ac550a91502985287b0f01a0330640bc1742e05a0b21602b85507c0f01a8340660c81782e05a0881001f03c0740d01902604808810)]
theorem table64_0 : correct roots z64.1 d64_0 k64_0 = true := by decide +kernel
theorem single64_0 : fast roots z64.1 z64.2 d64_0 k64_0 1 = true := by decide +kernel
def q64_0 := quick z64.1 z64.2 d64_0 k64_0 2
theorem step64_0_0 : (pairRows.take 40).all q64_0 = true := by decide +kernel
theorem step64_0_1 : ((pairRows.drop 40).take 40).all q64_0 = true := by decide +kernel
theorem step64_0_2 : (((pairRows.drop 40).drop 40).take 40).all q64_0 = true := by decide +kernel
theorem step64_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q64_0 = true := by decide +kernel
theorem double64_0 : fast roots z64.1 z64.2 d64_0 k64_0 2 = true := by
  change pairRows.all q64_0 = true
  apply joinRows 40 step64_0_0
  apply joinRows 40 step64_0_1
  apply joinRows 40 step64_0_2
  exact step64_0_3
theorem checked64_0 : check roots z64.1 z64.2 d64_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table64_0 single64_0 double64_0
theorem pass64 : certify roots z64.1 z64.2 d64_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked64_0,Bool.and_self]
  · decide +kernel
theorem ready64 : ready (base roots) (OddTwo.Small.colour z64.1) z64.2 := word lab tri pass64
def z65 : ℕ × Shade := ((recBits% 11 0x380ea0ca294302a04c08808c4160ac04448290420640a810c118130042c83104124224310610c0148280470660a01281a0320540a00e), 0)
def d65_0 : Data := ⟨![[(3, 3), (2, 7), (6, 6), (8, 4), (7, 2)], [(5, 5), (7, 6), (1, 3), (6, 4), (4, 1)], [(5, 8), (6, 3), (4, 4), (0, 6), (8, 5)], [(4, 6), (2, 2), (5, 1), (8, 3), (3, 5)]], ![[[136], [6, 136], [96, 136]], [[130]], [[17], [65], [36, 65]], [[20], [20, 257]]]⟩
def k65_0 : Cache := ![(recBits% 11 0xf82f03e028c516a2943a8650aa1341e83505554aa546a8c516a294428750a790f19e02d85acb494e29a52ca5149290518a28b816c2d0568ac1562a8548a814e2985287c0f61e8340670cc1902f05d0b816c2d0590b015c2b0550800fc1f03606a0d01983005e0b81102103c0740e01b0260440800f),(recBits% 11 0x7c2783f05e028c517a2d4568a50ea1b42e85508a0f41a82aac554aa14728d512a2143a853c8788f096c2d45a4b414e296528a494728c2e05b0b515c2b4558a915029c5307b0f41e43c0670cc1942e85b0b41602b8560aa1001f83e07a0f01a8330640c41802f05c0b41102103c0740e01a03204c0800f),(recBits% 11 0x1f07e0bc0d17a2d4568a50da1942e85507a0d415562ab552aa146a8c516a2944a8750ca14f21e33c45b0b596a2d0538a694c28e5145c0b716a2b8568ac1562a4538a60f81ec3c8780ce1943205e0ba16c2d0590ac1001f83e07a0d81a8340660c81882f05c0b41102003e0780e81b03204c0800f),(recBits% 11 0x3e13c1781f014628b514a1d43285d0aa1341a82aab554aa55428d518a2d45289510a1d432853c878cf09e02d65a8b496829c534a614b294520a394628a2e05b8b415c2b4550a91502985287b0f41e4338660bc1742e05b0b21602b85607e0f81e0350660c81802f05a0881082003a06c0c8130240440800f)]
theorem table65_0 : correct roots z65.1 d65_0 k65_0 = true := by decide +kernel
theorem single65_0 : fast roots z65.1 z65.2 d65_0 k65_0 1 = true := by decide +kernel
def q65_0 := quick z65.1 z65.2 d65_0 k65_0 2
theorem step65_0_0 : (pairRows.take 40).all q65_0 = true := by decide +kernel
theorem step65_0_1 : ((pairRows.drop 40).take 40).all q65_0 = true := by decide +kernel
theorem step65_0_2 : (((pairRows.drop 40).drop 40).take 40).all q65_0 = true := by decide +kernel
theorem step65_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q65_0 = true := by decide +kernel
theorem double65_0 : fast roots z65.1 z65.2 d65_0 k65_0 2 = true := by
  change pairRows.all q65_0 = true
  apply joinRows 40 step65_0_0
  apply joinRows 40 step65_0_1
  apply joinRows 40 step65_0_2
  exact step65_0_3
theorem checked65_0 : check roots z65.1 z65.2 d65_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table65_0 single65_0 double65_0
theorem pass65 : certify roots z65.1 z65.2 d65_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked65_0,Bool.and_self]
  · decide +kernel
theorem ready65 : ready (base roots) (OddTwo.Small.colour z65.1) z65.2 := word lab tri pass65
def z66 : ℕ × Shade := ((recBits% 11 0x700e00a85506514a082702203405808c4111a0a410819029813004888490620824848890116214310610c01442804a08e0c4148280480680c816), 3)
def d66_0 : Data := ⟨![[(7, 2), (6, 8), (2, 0), (4, 5), (1, 7)], [(5, 4), (8, 0), (3, 6), (6, 7), (4, 2)], [(3, 0), (7, 4), (5, 6), (4, 1), (8, 2)], [(2, 5), (8, 4), (5, 1), (6, 0), (7, 7)]], ![[[66], [130], [130, 260]], [[24], [72]], [], [[36], [36, 72]]]⟩
def k66_0 : Cache := ![(recBits% 11 0xf84f07e0bc0d18a2f45286d0ca1742a84507a0d415562ab554a3145a89510a1d431e43c6788f016c2d65a8b414d298524a394516e2d45a0ad1582a8548a814e2983d0790f01a0328640b816c2d0590ae1542003f07a0d41a0330640c41802f05c0b41081f03c0740e01a0320480800f),(recBits% 11 0x7c2783f05e028c517a2d4528750da1942a84d07a0aab155aa9550a3946a8c516a2944a8850ca14f21e23c25b0b494c296528a494728c5145c0b616a2b8568ac1562a0538a60f21e0338660ca1902e85c0b61602b8560aa0fc1e83c06c0d4198320620c01702d0440840f81e03a0700d81a0260480880f),(recBits% 11 0x3e0fc1780a2f45a8ad14a1942e85508a0f41a82aac556aa94728d518a2944a8850a790f19e13c05b0b596a29a530a594a292520a394628a2e05b8b51682b8568ab1542a0530a50f81e83c8680cc1943205e0b81682c8570ac1541f83e07a0d81a8340660c41782e0440840f81e03a0700d81902604808810),(recBits% 11 0x3e0fc1780a3145e8b50ea1b42a84507a0aaad552a9550a354628b510a1d432853c8784f016c2d45a0a714c296528a494728c2dc5a8ae15a2ac550a91502985287b0f41e43c0680ce1983285e0ba1702d0590b015c2b0550800fc1f03d06c0d41a0330640c41802e05a0881082003e0740e01b0260440800f)]
theorem table66_0 : correct roots z66.1 d66_0 k66_0 = true := by decide +kernel
theorem single66_0 : fast roots z66.1 z66.2 d66_0 k66_0 1 = true := by decide +kernel
def q66_0 := quick z66.1 z66.2 d66_0 k66_0 2
theorem step66_0_0 : (pairRows.take 40).all q66_0 = true := by decide +kernel
theorem step66_0_1 : ((pairRows.drop 40).take 40).all q66_0 = true := by decide +kernel
theorem step66_0_2 : (((pairRows.drop 40).drop 40).take 40).all q66_0 = true := by decide +kernel
theorem step66_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q66_0 = true := by decide +kernel
theorem double66_0 : fast roots z66.1 z66.2 d66_0 k66_0 2 = true := by
  change pairRows.all q66_0 = true
  apply joinRows 40 step66_0_0
  apply joinRows 40 step66_0_1
  apply joinRows 40 step66_0_2
  exact step66_0_3
theorem checked66_0 : check roots z66.1 z66.2 d66_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table66_0 single66_0 double66_0
theorem pass66 : certify roots z66.1 z66.2 d66_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked66_0,Bool.and_self]
  · decide +kernel
theorem ready66 : ready (base roots) (OddTwo.Small.colour z66.1) z66.2 := word lab tri pass66
def z67 : ℕ × Shade := ((recBits% 11 0x350a50ca082102a04c06808c4988ac344082904205304600849041222284488810c214308520a2140240320600a8130250480540a00f), 0)
def d67_0 : Data := ⟨![[(6, 3), (8, 7), (4, 5), (5, 4), (3, 8)], [(8, 8), (4, 6), (0, 4), (7, 3), (5, 1)], [(2, 8), (3, 6), (7, 4), (6, 7), (1, 3)], [(2, 4), (4, 3), (7, 7), (6, 8), (8, 2)]], ![[[96], [9, 96]], [[33]], [[10], [10, 20]], [[20], [20, 66]]]⟩
def k67_0 : Cache := ![(recBits% 11 0x1f09e0fc1780a3145e8b514a1d4368650aa1342282aab554aa55428e51aa2d45289510a1d432853c8784b596a2d2538a694c296524a414728c2e05b0b51682b8560aa15229c530a50f61e43c0680ce1902f05d0b61682c8580ac1541f83d0780d0198320600bc168220420800f81e03a0700d81a0240440800f),(recBits% 11 0x3e13c1781a2f45a8ad0ea1b43284d08a0caa954aa851ca3145a8a512a19429e33c4784f016c2d65a8b496829c534a614b294520a314516e2d85a8b415a2b0558aa1502943e07b0f41e0340670cc1902e85c0b41642c0550800fc1f03d0780d81a8330640c41802e05a0881082003e0780e81a03204c09010),(recBits% 11 0x1f09e0fc0f80a3145e8b515a1b43285509a1141e83505558aad5428d516a2944a8850ca14f21e23c2780b616a2d0530a594a29251ca31451702dc5b0b51582ac550a915029c5287c0f61e83c0680cc1942e85c0b61682c8580ae1582a84007e0f81a8320620bc1682104007c0e01b03404808810),(recBits% 11 0x1f07e07c0517a2d45686d0ca1742a84507a0d415562ab552aa14728d516a294428650a790f11e13c05b0b51692d0530a594a29251ca314516e2d85a8ae15a2ac550a915029c530a50f61e83c0680ce1782e85c0b41642c0570aa1001f83e07a0d81a8340660c41802e05a0881082003e0740e01b0260440800f)]
theorem table67_0 : correct roots z67.1 d67_0 k67_0 = true := by decide +kernel
theorem single67_0 : fast roots z67.1 z67.2 d67_0 k67_0 1 = true := by decide +kernel
def q67_0 := quick z67.1 z67.2 d67_0 k67_0 2
theorem step67_0_0 : (pairRows.take 40).all q67_0 = true := by decide +kernel
theorem step67_0_1 : ((pairRows.drop 40).take 40).all q67_0 = true := by decide +kernel
theorem step67_0_2 : (((pairRows.drop 40).drop 40).take 40).all q67_0 = true := by decide +kernel
theorem step67_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q67_0 = true := by decide +kernel
theorem double67_0 : fast roots z67.1 z67.2 d67_0 k67_0 2 = true := by
  change pairRows.all q67_0 = true
  apply joinRows 40 step67_0_0
  apply joinRows 40 step67_0_1
  apply joinRows 40 step67_0_2
  exact step67_0_3
theorem checked67_0 : check roots z67.1 z67.2 d67_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table67_0 single67_0 double67_0
theorem pass67 : certify roots z67.1 z67.2 d67_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked67_0,Bool.and_self]
  · decide +kernel
theorem ready67 : ready (base roots) (OddTwo.Small.colour z67.1) z67.2 := word lab tri pass67
def batch : Palette := [z64, z65, z66, z67]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready64
  · exact ready65
  · exact ready66
  · exact ready67
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B64

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B68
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

def z68 : ℕ × Shade := ((recBits% 11 0x380ea154194304a08c1081502202c0462088910a0a41282103183244424831052082444808a10c210310610c01482484808e0c8180280360540700d), 4)
def d68_0 : Data := ⟨![[(4, 2), (5, 1), (7, 5), (3, 3), (2, 0)], [(8, 0), (4, 1), (7, 3), (6, 5), (3, 8)], [(1, 0), (7, 2), (0, 1), (6, 3), (5, 6)], [(5, 7), (2, 6), (6, 0), (8, 1), (4, 5)]], ![[[12], [36]], [[384]], [[3], [66], [33, 66]], [[260]]]⟩
def k68_0 : Cache := ![(recBits% 11 0x7c2783f03e028bd16a2b4528750da1742a84d07a0d415562a9550a3946a8b514a254428650a790f19e23c05b0b51692d0538a694c296524a414728c5145b0b415c2b4560aa1522a05287c0f41e4338660ca1782e05b0b21602b85607a0f01b0340640bc1702d0420800f81e03806c0d0130240440800f),(recBits% 11 0x7c1f81a3145e8b515a1d43285d09a1141955aa9550a3946a8b514a254428650a788f09e02d45a4b414e29852ca514928e518a28b816e2d45a0ae15a2b0558aa15229c530a50f61e83c0680ce1983205e0ba1682c0570aa0f81e83c06a0d01903005e0b81082003e0780e81c0360680c8130240440800f),(recBits% 11 0x3e13c1f82f014628bd16a2b4528750da1942e84d06a0aaad552a851ca3546289510a14f11e13c05b0b51692d0538a614928c5145b0b51682b4560ab1502985287c0f61e83c8780d019c330650c81782e05b0b21602b0550800fc1f03d0780d81a8330620c0170220420800f81d03806409010),(recBits% 11 0x3e13c1781f014628b50ca1742a84d07a0d415562ab554aa14728d518a2d44a8850ea19429e43c6784b616b2d25a0a714d296528a494828c2e05b8b615c2b4560ab15029c5307b0f41e4338660c81742e05b0b41602b8560aa0fc1f03c06c0d0198320620c01702d0440841001e03a0700d8190260480880f)]
theorem table68_0 : correct roots z68.1 d68_0 k68_0 = true := by decide +kernel
theorem single68_0 : fast roots z68.1 z68.2 d68_0 k68_0 1 = true := by decide +kernel
def q68_0 := quick z68.1 z68.2 d68_0 k68_0 2
theorem step68_0_0 : (pairRows.take 40).all q68_0 = true := by decide +kernel
theorem step68_0_1 : ((pairRows.drop 40).take 40).all q68_0 = true := by decide +kernel
theorem step68_0_2 : (((pairRows.drop 40).drop 40).take 40).all q68_0 = true := by decide +kernel
theorem step68_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q68_0 = true := by decide +kernel
theorem double68_0 : fast roots z68.1 z68.2 d68_0 k68_0 2 = true := by
  change pairRows.all q68_0 = true
  apply joinRows 40 step68_0_0
  apply joinRows 40 step68_0_1
  apply joinRows 40 step68_0_2
  exact step68_0_3
theorem checked68_0 : check roots z68.1 z68.2 d68_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table68_0 single68_0 double68_0
theorem pass68 : certify roots z68.1 z68.2 d68_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked68_0,Bool.and_self]
  · decide +kernel
theorem ready68 : ready (base roots) (OddTwo.Small.colour z68.1) z68.2 := word lab tri pass68
def z69 : ℕ × Shade := ((recBits% 11 0x1c05806a1c1081302203404624c4160ac0446825032054086049010a21242082904124220438610a4144250440640c41802a0520980d815), 8)
def d69_0 : Data := ⟨![[(8, 2), (3, 3), (7, 1), (5, 5), (6, 0)], [(3, 5), (5, 7), (6, 4), (4, 0), (0, 6)], [(2, 3), (1, 5), (5, 6), (4, 7), (7, 0)], [(7, 4), (2, 0), (4, 5), (6, 6), (8, 7)]], ![[[72], [96], [72, 257]], [[9]], [[20], [3, 20], [20, 130]], [[20], [384], [20, 129]]]⟩
def k69_0 : Cache := ![(recBits% 11 0x7c2783f034628bd15a1d43686509a0f419562ab550a3946a8b512a21432853c4784b596829a530a594a29051ca28b816c2d45a0ae1562a8548a714c2943e07b0f41a0338660ca1902f05d0b816c2d0590b01582a84007e0f81e03606a0d0190310600bc168220420800f81e03a0700d81a0240440800f),(recBits% 11 0x3e0fc1781f014628bd16a2b4528750da1942e85508a0f419562ab554aa54728d518a2d4528850ea14f21e33c05b0b596929c534a514828c5145c0b71682b8568ac1542a0538a50f81e83c8660ca1902f05b0b415c2b0550800fc1f0350680cc1802e0440841001f03c0700d81a0320440800f),(recBits% 11 0x1f07e07c0518a2f45a8ad0ea1b43284d08a0f41555aaa552aa146a8c514a1d432853c878cf09e02d85acb51692d0538a614a292520a39461702dc5a8ae15a2a8548a814c2943e07a0f21e0340650bc1702d0590ae1582a84007c0f41b0350640c41802f05c0b4110210400740e01b0340480880f),(recBits% 11 0x3e0bc0d17a2d45286d0ca1742a84506a0aab155aaa552a3946a8c516a2143a863c8788f09e02d85a8b496829852ca514928e518a28b816e2d8570ad1582ac550a915029c530a50f81ec3c8780d01902f05d0b61642c0560aa0fc1f03c06c0d0198320620c01782e0440841001e03a0700d8190260480880f)]
theorem table69_0 : correct roots z69.1 d69_0 k69_0 = true := by decide +kernel
theorem single69_0 : fast roots z69.1 z69.2 d69_0 k69_0 1 = true := by decide +kernel
def q69_0 := quick z69.1 z69.2 d69_0 k69_0 2
theorem step69_0_0 : (pairRows.take 40).all q69_0 = true := by decide +kernel
theorem step69_0_1 : ((pairRows.drop 40).take 40).all q69_0 = true := by decide +kernel
theorem step69_0_2 : (((pairRows.drop 40).drop 40).take 40).all q69_0 = true := by decide +kernel
theorem step69_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q69_0 = true := by decide +kernel
theorem double69_0 : fast roots z69.1 z69.2 d69_0 k69_0 2 = true := by
  change pairRows.all q69_0 = true
  apply joinRows 40 step69_0_0
  apply joinRows 40 step69_0_1
  apply joinRows 40 step69_0_2
  exact step69_0_3
theorem checked69_0 : check roots z69.1 z69.2 d69_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table69_0 single69_0 double69_0
theorem pass69 : certify roots z69.1 z69.2 d69_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked69_0,Bool.and_self]
  · decide +kernel
theorem ready69 : ready (base roots) (OddTwo.Small.colour z69.1) z69.2 := word lab tri pass69
def z70 : ℕ × Shade := ((recBits% 11 0xe02c0150a0941181302203405808c4d60ac04448850218230048484090112218300520a21402504908a0c81802a0520a01381a02a0500700c), 1)
def d70_0 : Data := ⟨![[(6, 3), (5, 8), (0, 6), (7, 7), (2, 0)], [(4, 5), (3, 3), (2, 2), (7, 4), (1, 8)], [(4, 8), (5, 6), (3, 4), (6, 7), (8, 2)], [(5, 7), (6, 6), (4, 0), (8, 8), (7, 2)]], ![[[5], [65]], [[6], [12], [12, 130]], [[72], [18, 72]], []]⟩
def k70_0 : Cache := ![(recBits% 11 0x3e13c1781f0145e8ad14a1d4368650ba1341a82aac552aa14628b514a25432853c878cf116c2d65a8b494e29a530a594828c2dc5b0b415c2b4560aa1522a05287c0f61e83c8780cc1943205e0ba16c2d0590b01582a83f07c0f41e0360680cc190310600b41082003e0780e01a0260480800f),(recBits% 11 0x1f09e0bc0d18a2f4568a50da1942a84d08a0f41a82aac554aa14628b514a2543a8650a790f19e23c25b0b596829a530a594a292520a394628a2e05b8b51682b4558aa15229c530a50f81ec3d0680ce1942e85c0b61642c0560800fc1a8340640c01782d03e0780e81c03204808810),(recBits% 11 0x7c1f82f03e028bd16a294368650ba1541e83505558aad5428e51aa3145a8a512a2143a8650a790f11e02d25a0a714c296528a494728c5145c0b716c2d0568ac1542a4540a50f81ec3c8680cc1942f05d0b81602b8560800fc1e83c06c0cc190310600b81102103e0780e81c0360680c8130240440800f),(recBits% 11 0x1f05e07c0518a2d4528750ca1742a84d07a0caad552a851aa2d4528850ea19429e43c6788b596a2d0538a694c294524a41451702dc5b0b515a2b0558a915029c5307c0f61e43c0680ce1942f05d0b41602b0550800fc1f03d0780d81a8340660c41782e05a0881082003e0780e81c0360680c8130240440800f)]
theorem table70_0 : correct roots z70.1 d70_0 k70_0 = true := by decide +kernel
theorem single70_0 : fast roots z70.1 z70.2 d70_0 k70_0 1 = true := by decide +kernel
def q70_0 := quick z70.1 z70.2 d70_0 k70_0 2
theorem step70_0_0 : (pairRows.take 40).all q70_0 = true := by decide +kernel
theorem step70_0_1 : ((pairRows.drop 40).take 40).all q70_0 = true := by decide +kernel
theorem step70_0_2 : (((pairRows.drop 40).drop 40).take 40).all q70_0 = true := by decide +kernel
theorem step70_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q70_0 = true := by decide +kernel
theorem double70_0 : fast roots z70.1 z70.2 d70_0 k70_0 2 = true := by
  change pairRows.all q70_0 = true
  apply joinRows 40 step70_0_0
  apply joinRows 40 step70_0_1
  apply joinRows 40 step70_0_2
  exact step70_0_3
theorem checked70_0 : check roots z70.1 z70.2 d70_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table70_0 single70_0 double70_0
theorem pass70 : certify roots z70.1 z70.2 d70_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked70_0,Bool.and_self]
  · decide +kernel
theorem ready70 : ready (base roots) (OddTwo.Small.colour z70.1) z70.2 := word lab tri pass70
def z71 : ℕ × Shade := ((recBits% 11 0x1c05506514a081502603405808c4d6020941081902981300488909202144208209212222c310610a4144280450880c8140270320580a00e), 0)
def d71_0 : Data := ⟨![[(5, 2), (8, 3), (7, 7), (2, 1), (4, 5)], [(6, 4), (3, 2), (8, 1), (5, 7), (7, 5)], [(6, 6), (4, 4), (0, 2), (2, 3), (8, 8)], [(7, 2), (4, 8), (5, 4), (1, 7), (3, 3)]], ![[[20], [20, 96]], [[72], [384], [72, 384]], [[17], [17, 258]], [[34], [130]]]⟩
def k71_0 : Cache := ![(recBits% 11 0x3e13c1f80a3145a8a50ea1b43285509a11415562ab552aa14728d514a254428650a790f19e22d85acb496829a530a594a29251ca31451702d85a8ae15a2b0558a915029c5307b0f41e43c0650c81742e05b0b41602b8550800f81e83c06c0d0198320620c01782e05a0881001f0360680c8130240440800f),(recBits% 11 0x3e0fc0d18a2f4568a50ea1b42e85509a0d41555aaa550a354628b514a2143a8650a790f11e12d85a8a694c296524a41461702d85a8b415c2b0558aa15229c530a50f81ec3d0780d0198328640bc1742e05b0b41642c0570ac1542003f07c0d81a8320620c01782d0440841001e03806c0d01902604808810),(recBits% 11 0xf83f05e028b515a294368650ba1141a82aac556aa954aa851ca3145a8a512a21431e43c4784b616b2d45a4a714d29852ca494828c2e05b0b515a2b0558aa1522a0530a50f81ec3d0680cc1902f05d0b81682c8550800f81e03606a0d0198320600b81682203e0780e81a03204c0900f),(recBits% 11 0x7c2783f034628bd16a2b4528750ca1742a84d07a0d41555aaa552a3145a89510a1d431e33c2780b51692d0538a614b294524a414728c5145c0b716a2d0570aa1522a0530a50f61e83c0680cc1902f05c0b41602b85507e0f41e0340660c81802f05a0881001f03a0700d81a03204c0800f)]
theorem table71_0 : correct roots z71.1 d71_0 k71_0 = true := by decide +kernel
theorem single71_0 : fast roots z71.1 z71.2 d71_0 k71_0 1 = true := by decide +kernel
def q71_0 := quick z71.1 z71.2 d71_0 k71_0 2
theorem step71_0_0 : (pairRows.take 40).all q71_0 = true := by decide +kernel
theorem step71_0_1 : ((pairRows.drop 40).take 40).all q71_0 = true := by decide +kernel
theorem step71_0_2 : (((pairRows.drop 40).drop 40).take 40).all q71_0 = true := by decide +kernel
theorem step71_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q71_0 = true := by decide +kernel
theorem double71_0 : fast roots z71.1 z71.2 d71_0 k71_0 2 = true := by
  change pairRows.all q71_0 = true
  apply joinRows 40 step71_0_0
  apply joinRows 40 step71_0_1
  apply joinRows 40 step71_0_2
  exact step71_0_3
theorem checked71_0 : check roots z71.1 z71.2 d71_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table71_0 single71_0 double71_0
theorem pass71 : certify roots z71.1 z71.2 d71_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked71_0,Bool.and_self]
  · decide +kernel
theorem ready71 : ready (base roots) (OddTwo.Small.colour z71.1) z71.2 := word lab tri pass71
def batch : Palette := [z68, z69, z70, z71]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready68
  · exact ready69
  · exact ready70
  · exact ready71
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B68

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B72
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

def z72 : ℕ × Shade := ((recBits% 11 0x70054394302a03405808c4988b10584b011122140a810c01222144248310412224045089110218310610c01482484808c1141903005006c0a00d), 7)
def d72_0 : Data := ⟨![[(7, 2), (5, 6), (8, 3), (0, 8), (6, 0)], [(4, 0), (2, 2), (5, 8), (8, 6), (7, 4)], [(8, 5), (6, 2), (3, 3), (4, 1), (2, 6)], [(1, 5), (6, 3), (4, 2), (3, 8), (5, 0)]], ![[[129], [66, 129], [96, 129]], [[20], [260], [33, 260]], [[12], [12, 96]], [[18], [9, 18]]]⟩
def k72_0 : Cache := ![(recBits% 11 0xf84f07e068bd15a2943a86d0ba1542683505558aad5528d518a2d44a863c6788f016b2d45a4b414d298528a394628a2e05b8b415c2b4560aa15229c5287c0f61e83c8780d019c330650c81782e85b0b41642b8550800fc1f03d0780d81a8340660c81782e05a0881001f03c0740d81a03204c08810),(recBits% 11 0x7c1781f014628b50ca1742a84d07a0d415552a9550a354628b510a1d432853c878cf09e02d65a8b496829c530a594a292520a394628a2e05b8b415c2b4558aa1502985287c0f61e83c8670cc1782e85c0b61642b8560800fc1f03c06c0d41a0330640c41802f05c0881081e03a0700d8190260480880f),(recBits% 11 0x3e13c1781a2f45a8ad0ea1b43285d09a1141e832ab552aa14728d518a2d45289510a19429e43c4780b616b2d0534a614a292520a38b716a2d0570ad1582ac550a915029c530a50f81e43c0660ca1902f05b0b415c2b05507e0f41b0330640c41802e05a0841001f03c06c0d0190260480880f),(recBits% 11 0x1f09e0fc1781f0145e8b515a2943a86d0ca1742684507a0d415562aa552aa146a8c516a254428750a78cf11e02d85a8b414e29a530a494828e2dc5b0b415a2b0558a814e2985287c0f21e0340670ca1902f05d0b21602b0550800f81e8360680cc1782e05a0881001f03a0700d81a03204c09010)]
theorem table72_0 : correct roots z72.1 d72_0 k72_0 = true := by decide +kernel
theorem single72_0 : fast roots z72.1 z72.2 d72_0 k72_0 1 = true := by decide +kernel
def q72_0 := quick z72.1 z72.2 d72_0 k72_0 2
theorem step72_0_0 : (pairRows.take 40).all q72_0 = true := by decide +kernel
theorem step72_0_1 : ((pairRows.drop 40).take 40).all q72_0 = true := by decide +kernel
theorem step72_0_2 : (((pairRows.drop 40).drop 40).take 40).all q72_0 = true := by decide +kernel
theorem step72_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q72_0 = true := by decide +kernel
theorem double72_0 : fast roots z72.1 z72.2 d72_0 k72_0 2 = true := by
  change pairRows.all q72_0 = true
  apply joinRows 40 step72_0_0
  apply joinRows 40 step72_0_1
  apply joinRows 40 step72_0_2
  exact step72_0_3
theorem checked72_0 : check roots z72.1 z72.2 d72_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table72_0 single72_0 double72_0
theorem pass72 : certify roots z72.1 z72.2 d72_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked72_0,Bool.and_self]
  · decide +kernel
theorem ready72 : ready (base roots) (OddTwo.Small.colour z72.1) z72.2 := word lab tri pass72
def z73 : ℕ × Shade := ((recBits% 11 0x700542a8128a08c0981101a02c04624c4561a2144082902981300420830901121842904a092120220320620c01582604a05c0700c), 4)
def d73_0 : Data := ⟨![[(1, 6), (7, 7), (4, 0), (8, 8), (5, 5)], [(2, 5), (6, 2), (4, 6), (7, 0), (3, 1)], [(5, 6), (4, 3), (3, 5), (6, 7), (8, 0)], [(0, 3), (8, 6), (5, 7), (6, 8), (7, 5)]], ![[[18]], [[24], [72], [6, 24]], [[72], [96]], [[96], [257], [96, 384]]]⟩
def k73_0 : Cache := ![(recBits% 11 0x7c2782f014628b515a2943a8650ba1341e82aac556aa95428e51aa3144a8850ea14f19e23c2780b616b2d25a0a714d29852ca494828e518a28b716c2d45a0ad1582ac540a614a1f03d8790f01a0338650c81782e8590b01582a84007e0f81e0360680cc1883005e0b81102103e0740d81a03204808810),(recBits% 11 0x3e0bc0f80a3145e8b50ea1b43285d0aa1342283d06a0aaa954aa851ca3145a8a512a1d429e43c6788f016a2d0534a614a292520a394516e2d85a8ae15a2b0550a914e2985287b0f01a0338650bc1742d85a0b01582a83f07c0f41a8340660c81802e05a0881001f03a0700d81a02604808810),(recBits% 11 0x3e0fc1781f0145e8b515a294368650aa0f41a82aac556aa14728d518a2d45289510a1d432853c8788b496829c530a594a29251ca31451702dc5b0b515c2b4560ab15029c5307c0f61e0340670cc1902f05c0b41642c0570aa1001e83c06c0d4198320620c01702104007c0f01d03806c0d0190260480800f),(recBits% 11 0x7c1f82f014628bd16a2943a86d0ca1342155aaa552a354628b514a2143a863c8784b616a2d25a0a714c296528a494728c2e05b8b51682b8568ab1542a4540a60f81ec3d0790f01a0338660ca1902f05d0b61682c8580ae1582003f07a0f01b0340660c81883005e0881082003e0780e81b03404808810)]
theorem table73_0 : correct roots z73.1 d73_0 k73_0 = true := by decide +kernel
theorem single73_0 : fast roots z73.1 z73.2 d73_0 k73_0 1 = true := by decide +kernel
def q73_0 := quick z73.1 z73.2 d73_0 k73_0 2
theorem step73_0_0 : (pairRows.take 40).all q73_0 = true := by decide +kernel
theorem step73_0_1 : ((pairRows.drop 40).take 40).all q73_0 = true := by decide +kernel
theorem step73_0_2 : (((pairRows.drop 40).drop 40).take 40).all q73_0 = true := by decide +kernel
theorem step73_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q73_0 = true := by decide +kernel
theorem double73_0 : fast roots z73.1 z73.2 d73_0 k73_0 2 = true := by
  change pairRows.all q73_0 = true
  apply joinRows 40 step73_0_0
  apply joinRows 40 step73_0_1
  apply joinRows 40 step73_0_2
  exact step73_0_3
theorem checked73_0 : check roots z73.1 z73.2 d73_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table73_0 single73_0 double73_0
theorem pass73 : certify roots z73.1 z73.2 d73_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked73_0,Bool.and_self]
  · decide +kernel
theorem ready73 : ready (base roots) (OddTwo.Small.colour z73.1) z73.2 := word lab tri pass73
def z74 : ℕ × Shade := ((recBits% 11 0xe02a870460840a81101a02c04622b096022144082904a04304488901081202244408610a180290510a0128228440640c4150290500940b00f), 1)
def d74_0 : Data := ⟨![[(6, 7), (4, 6), (5, 2), (7, 0), (2, 8)], [(7, 7), (4, 2), (3, 4), (6, 3), (5, 8)], [(2, 5), (7, 8), (5, 7), (8, 2), (6, 6)], [(4, 0), (8, 6), (3, 8), (0, 5), (1, 2)]], ![[[20]], [[96], [136], [20, 96]], [], [[3], [9], [258]]]⟩
def k74_0 : Cache := ![(recBits% 11 0x1f09e0bc0f80a2f45a8ad14a1d4368650ba1542684507a0cab1552a9550a394628a512a1d432853c878cf096c2d65a8b494e29a530a594928e5185b8b51682b8568ab1542a4540a50f81ec3d0780ce1982f05d0b81682c8580ae1541f83e0780d81a8340660c41802e05a0800f81e03806c0d0190240440800f),(recBits% 11 0xf84f07e068c516a2b4528750da1942e85509a1141e832ac552a3946a8c516a254428750c784f016c2d25a0a714c296528a494728c5145b8b616a2d0560ab1542a0538a614a1f03d8780d019c3305e0ba1682c8570aa1001f83d0780d81a8330620c0168220420800f81e03a0700d0190240440800f),(recBits% 11 0x1f09e0bc0518a2d4568750ca1742683505558aad552a851aa3145289510a1d429e33c2780b596a2d2534a614b294520a394628a2e05b8b515c2b4558aa1502985287c0f61e83c8780d019c3285e0ba1702d85a0b21602b8560aa0fc1f03d06c0d4198320620bc1702d0440841001f03a0700d81a0260480880f),(recBits% 11 0xf84f07e0bc0518a2f45a8a50ca1542683d05558aad54aa851aa314528950ea19429e43c6788f09e02d85a4b414d29852ca514928e5185c0b716c2d45a0ad1582ac550a914e2943e07b0f21a0338660ca1742e05b0b215c2b04007e0f01a8330640b81682104007c0e81b0340640800f)]
theorem table74_0 : correct roots z74.1 d74_0 k74_0 = true := by decide +kernel
theorem single74_0 : fast roots z74.1 z74.2 d74_0 k74_0 1 = true := by decide +kernel
def q74_0 := quick z74.1 z74.2 d74_0 k74_0 2
theorem step74_0_0 : (pairRows.take 40).all q74_0 = true := by decide +kernel
theorem step74_0_1 : ((pairRows.drop 40).take 40).all q74_0 = true := by decide +kernel
theorem step74_0_2 : (((pairRows.drop 40).drop 40).take 40).all q74_0 = true := by decide +kernel
theorem step74_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q74_0 = true := by decide +kernel
theorem double74_0 : fast roots z74.1 z74.2 d74_0 k74_0 2 = true := by
  change pairRows.all q74_0 = true
  apply joinRows 40 step74_0_0
  apply joinRows 40 step74_0_1
  apply joinRows 40 step74_0_2
  exact step74_0_3
theorem checked74_0 : check roots z74.1 z74.2 d74_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table74_0 single74_0 double74_0
theorem pass74 : certify roots z74.1 z74.2 d74_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked74_0,Bool.and_self]
  · decide +kernel
theorem ready74 : ready (base roots) (OddTwo.Small.colour z74.1) z74.2 := word lab tri pass74
def z75 : ℕ × Shade := ((recBits% 11 0x380aa04a181302203b12622c4110a204168190298321241882091120228448840c418429050094114220330540a01301802a0380680c), 3)
def d75_0 : Data := ⟨![[(8, 7), (3, 1), (6, 6), (2, 4), (7, 5)], [(5, 5), (4, 7), (0, 0), (8, 6), (7, 2)], [(4, 8), (8, 5), (3, 7), (7, 1), (5, 4)], [(2, 6), (1, 0), (4, 2), (6, 4), (5, 7)]], ![[[384], [24, 384], [72, 384]], [[129], [20, 129]], [[384], [12, 384], [24, 384]], [[18], [34], [66]]]⟩
def k75_0 : Cache := ![(recBits% 11 0x1f05e068c516a2b43a86d0ca1742684507a0caad552a851aa3145a8a510a19429e43c6784f016c2d65a0a714d296528a414628a2e05b0b51682b8568ab1542a4540a714a1f03d8780cc1943205e0b816c2d0590b015c2b0550800f81e0350680c81882f05a0881001e03a06c0d01902604808810),(recBits% 11 0xf82f03e028c515a2943a8650ba1542683505556aa954aa851aa3145a8a50ca14f21e33c4784b616b2d25a0a694c296528a494828c2e05b8b616a2b8560ab1522a05307c0f41e0340670cc1782e85c0b41642c0550800fc1f03d0780d81a8340660c41802e05a0881082003e0780e01a03204c0900f),(recBits% 11 0xf82f014628bd16a2943a86d0ca1542684507558aa55428e518a2d44a8750ca14f19e23c25b0b59692d0538a694c296528a494828e5145b8b616a2d0568ac1562a8538a614a1f03d8790d019c3305d0b816c2c8580ae1582003f07a0d81a8320600b81682204007c0f01d03806c0d0190260480800f),(recBits% 11 0x3e13c1781f014628bd16a1d4368650aa1342283d06a0aab155aaa552aa14728d518a2944a8850ea18f11e13c05b0b516829c528a494728c5145b8b616a2b4560a814e2985287c0f61e4340670ca1782d0590b01582a84007e0f81e83606a0d01903105e0b8168220420800e81c0340480880f)]
theorem table75_0 : correct roots z75.1 d75_0 k75_0 = true := by decide +kernel
theorem single75_0 : fast roots z75.1 z75.2 d75_0 k75_0 1 = true := by decide +kernel
def q75_0 := quick z75.1 z75.2 d75_0 k75_0 2
theorem step75_0_0 : (pairRows.take 40).all q75_0 = true := by decide +kernel
theorem step75_0_1 : ((pairRows.drop 40).take 40).all q75_0 = true := by decide +kernel
theorem step75_0_2 : (((pairRows.drop 40).drop 40).take 40).all q75_0 = true := by decide +kernel
theorem step75_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q75_0 = true := by decide +kernel
theorem double75_0 : fast roots z75.1 z75.2 d75_0 k75_0 2 = true := by
  change pairRows.all q75_0 = true
  apply joinRows 40 step75_0_0
  apply joinRows 40 step75_0_1
  apply joinRows 40 step75_0_2
  exact step75_0_3
theorem checked75_0 : check roots z75.1 z75.2 d75_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table75_0 single75_0 double75_0
theorem pass75 : certify roots z75.1 z75.2 d75_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked75_0,Bool.and_self]
  · decide +kernel
theorem ready75 : ready (base roots) (OddTwo.Small.colour z75.1) z75.2 := word lab tri pass75
def batch : Palette := [z72, z73, z74, z75]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready72
  · exact ready73
  · exact ready74
  · exact ready75
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B72

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B76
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

def z76 : ℕ × Shade := ((recBits% 11 0x1c0580700542a810460540980b01189ac15808890520840c814c11812424808490612422043085108180290510a0128228320620a81482804e0640c014), 3)
def d76_0 : Data := ⟨![[(2, 0), (6, 7), (0, 5), (5, 8), (7, 1)], [(8, 8), (7, 0), (2, 5), (4, 6), (6, 1)], [(3, 5), (4, 0), (5, 2), (8, 1), (1, 8)], [(7, 2), (5, 5), (6, 0), (4, 8), (8, 4)]], ![[[5], [33], [5, 96]], [], [[24], [34], [24, 66]], []]⟩
def k76_0 : Cache := ![(recBits% 11 0x1f07e0bc0518a2f45a8ad0ea1b43285d0aa1342283505556aa954aa851aa2d4528850ca14f21e23c05b0b596a2d0538a694c294524a41451702d85a8ac1562a8548a50f61e83c8780d019c3305e0ba1702d85a0b21602b0550800fc1f03d06c0d41a0320620b8168220420800f81c03404c09010),(recBits% 11 0x1f09e0fc1518a2f4568750ca1742684507a0cab155aaa550a3946a8a512a1d429e23c2780b596a2d25a0a694c296528a414728c5145c0b716a2d0568ac1562a8548a814e2985287a0f21e0340650c81782e05b0b41642b8560aa1001e83c06c0d41a0330640c41802f05c0881081f03c0700d0190260480880f),(recBits% 11 0xf84f05e07c0518a2b4528650ba1542683d06a0aab155aaa552a354628b512a2143a8650a790f19e13c05b0b596a2d2534a594a292520a394628a2e05b8b51682ac550a91502985287c0f41a0338660c81742e05a0b21602a84007e0f81e8350680cc1802f05c0841001f03c0740d81a0320480880f),(recBits% 11 0x7c1f82f0345e8b515a1b43285d0aa1141e83505556aa954a8e51aa3144a8850ea18f21e33c05b0b59692d0538a694b290518a28b716c2d0570ad1582a8548a814e2943e07a0f21e0340660ca1902e05b0b41642b8560800fc1f03d0780d81a8340660c81882f05c0b41102104007c0f01d03806c0d0190260480800f)]
theorem table76_0 : correct roots z76.1 d76_0 k76_0 = true := by decide +kernel
theorem single76_0 : fast roots z76.1 z76.2 d76_0 k76_0 1 = true := by decide +kernel
def q76_0 := quick z76.1 z76.2 d76_0 k76_0 2
theorem step76_0_0 : (pairRows.take 40).all q76_0 = true := by decide +kernel
theorem step76_0_1 : ((pairRows.drop 40).take 40).all q76_0 = true := by decide +kernel
theorem step76_0_2 : (((pairRows.drop 40).drop 40).take 40).all q76_0 = true := by decide +kernel
theorem step76_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q76_0 = true := by decide +kernel
theorem double76_0 : fast roots z76.1 z76.2 d76_0 k76_0 2 = true := by
  change pairRows.all q76_0 = true
  apply joinRows 40 step76_0_0
  apply joinRows 40 step76_0_1
  apply joinRows 40 step76_0_2
  exact step76_0_3
theorem checked76_0 : check roots z76.1 z76.2 d76_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table76_0 single76_0 double76_0
theorem pass76 : certify roots z76.1 z76.2 d76_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked76_0,Bool.and_self]
  · decide +kernel
theorem ready76 : ready (base roots) (OddTwo.Small.colour z76.1) z76.2 := word lab tri pass76
def z77 : ℕ × Shade := ((recBits% 11 0xe02a85506a0413811016023115868851020a4128210218230048084908120228448860c41442804a090118228320620a41302402c0540a00f), 1)
def d77_0 : Data := ⟨![[(2, 4), (5, 3), (7, 6), (0, 2), (6, 8)], [(4, 2), (6, 4), (8, 6), (5, 7), (2, 5)], [(7, 0), (5, 2), (1, 4), (3, 8), (8, 5)], [(3, 7), (7, 5), (6, 6), (8, 2), (4, 0)]], ![[[33]], [[96], [17, 96]], [[10], [384], [10, 384]], []]⟩
def k77_0 : Cache := ![(recBits% 11 0xf84f07e068bd16a2b43a86d0ca1742a84d07a0aab155aa851ca3545a8a512a19429e33c4780b596a2d25a0a694c29451ca31451702dc5b0ae15a2a8548a70f81ec3d0790d019c3305e0ba1702d85a0b21582a84007e0f41b0340660c81882f05c0b41102104007c0e81b0340440800f),(recBits% 11 0x7c2783f0145e8ad14a1d43685d0aa1342283505558aad552a9550a394628b514a254428750ca14f11e02d85acb516829c534a614a292520a394516c2d45a0ae1562a8548a714a1f03d87a0ce1983285d0b816c2c8580ac0fc1e83c06c0d41a0330600bc1702d0420800f81e0360680c8130240440800f),(recBits% 11 0x3e0fc0d16a2b45286d0ba1542283d06a0aab1552a951ca3545a89510a1d431e33c4780b616a2d25a0a714d296528a494828e5185c0b716c2d0570ad1542a4540a50f81e43c0680ce198328640ba16c2d0590b015c2b0550800f81e83c06c0c81782e05a0881081f03a0700d81a03204c0800f),(recBits% 11 0x3e13c1780a3145a8ad14a1d43285d0aa1341e83505558aad5528e51aa3144a8850ea14f21e33c05b0b596929c534a594a290518a28b816e2d85a8b415c2b4558aa1522a0538a614a1ec3d0790ce198328640ba1702d0580ac1542003f07a0d81a0330620c01782104007c0f01d03806c0d0130240440800f)]
theorem table77_0 : correct roots z77.1 d77_0 k77_0 = true := by decide +kernel
theorem single77_0 : fast roots z77.1 z77.2 d77_0 k77_0 1 = true := by decide +kernel
def q77_0 := quick z77.1 z77.2 d77_0 k77_0 2
theorem step77_0_0 : (pairRows.take 40).all q77_0 = true := by decide +kernel
theorem step77_0_1 : ((pairRows.drop 40).take 40).all q77_0 = true := by decide +kernel
theorem step77_0_2 : (((pairRows.drop 40).drop 40).take 40).all q77_0 = true := by decide +kernel
theorem step77_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q77_0 = true := by decide +kernel
theorem double77_0 : fast roots z77.1 z77.2 d77_0 k77_0 2 = true := by
  change pairRows.all q77_0 = true
  apply joinRows 40 step77_0_0
  apply joinRows 40 step77_0_1
  apply joinRows 40 step77_0_2
  exact step77_0_3
theorem checked77_0 : check roots z77.1 z77.2 d77_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table77_0 single77_0 double77_0
theorem pass77 : certify roots z77.1 z77.2 d77_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked77_0,Bool.and_self]
  · decide +kernel
theorem ready77 : ready (base roots) (OddTwo.Small.colour z77.1) z77.2 := word lab tri pass77
def z78 : ℕ × Shade := ((recBits% 11 0x350aa04a18230420540980d01602312582b011122041281cc11813004889090820a4104988a110210310610c012c230450600a41401a0320600a80e), 3)
def d78_0 : Data := ⟨![[(4, 1), (3, 8), (5, 6), (8, 4), (7, 7)], [(6, 2), (8, 1), (1, 0), (2, 5), (4, 4)], [(7, 6), (3, 4), (8, 8), (4, 2), (5, 0)], [(5, 4), (0, 5), (6, 0), (2, 6), (7, 1)]], ![[[24], [24, 258]], [[20], [66], [20, 66]], [[384], [24, 384]], [[33], [20, 33], [33, 72]]]⟩
def k78_0 : Cache := ![(recBits% 11 0x1f05e07c0518a2d4568a50ea1742a83d06a0aaad552a851aa3145a8a510a1d429e33c2780b616b2d0538a694c296524a414728c5145c0b71682b8568ab1542a4540a60f61e8340670cc1942f05d0b81642c0560800fc1f03606a0d0190310600bc1682104007c0f01d03806c0d0190260440800f),(recBits% 11 0x3e13c1f80a3145a8a50ea1b42a84d08a0f415562aa552aa14728d516a254428750ca14f21e33c4784b616b2d45a4a714d292520a39461702d85a8b415c2ac550a915029c5287b0f41e43c0650c81742d85a0b015c2b0550800f81e03606a0cc190310600b81682203e0780e81b0340480800f),(recBits% 11 0x7c1f81a3145e8ad14a1d43685d09a1141a82aac556aa94728c516a25442863c6788f09e02d85acb514e29a530a594a292520a394628a2dc5a8b415a2b0558aa15029c530a50f81e83c0660ca1902f05b0b41642b8560800fc1f03c06c0d41a0320600bc168220420800f81e03a06c0d0190260480880f),(recBits% 11 0x7c1f81f014628b515a2943a8650ba1542684507a0aaad552a851aa3145a8a510a1d429e43c6784b61692d0534a594a292520a28b816c2d4570ad1582a05387c0f61e83c8780d01943205e0ba1702d85a0b215c2a83e07a0f01b0350680cc190310600b41102003e0780e81b03204c09011)]
theorem table78_0 : correct roots z78.1 d78_0 k78_0 = true := by decide +kernel
theorem single78_0 : fast roots z78.1 z78.2 d78_0 k78_0 1 = true := by decide +kernel
def q78_0 := quick z78.1 z78.2 d78_0 k78_0 2
theorem step78_0_0 : (pairRows.take 40).all q78_0 = true := by decide +kernel
theorem step78_0_1 : ((pairRows.drop 40).take 40).all q78_0 = true := by decide +kernel
theorem step78_0_2 : (((pairRows.drop 40).drop 40).take 40).all q78_0 = true := by decide +kernel
theorem step78_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q78_0 = true := by decide +kernel
theorem double78_0 : fast roots z78.1 z78.2 d78_0 k78_0 2 = true := by
  change pairRows.all q78_0 = true
  apply joinRows 40 step78_0_0
  apply joinRows 40 step78_0_1
  apply joinRows 40 step78_0_2
  exact step78_0_3
theorem checked78_0 : check roots z78.1 z78.2 d78_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table78_0 single78_0 double78_0
theorem pass78 : certify roots z78.1 z78.2 d78_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked78_0,Bool.and_self]
  · decide +kernel
theorem ready78 : ready (base roots) (OddTwo.Small.colour z78.1) z78.2 := word lab tri pass78
def z79 : ℕ × Shade := ((recBits% 11 0x3802a154194304a0840981101a02c0462488910a204128190298230048490108126228448851081802884b08c110190310540a01381a0320600a00e), 6)
def d79_0 : Data := ⟨![[(4, 4), (3, 0), (2, 3), (6, 7), (5, 1)], [(7, 8), (5, 7), (8, 4), (2, 0), (4, 3)], [(6, 2), (8, 8), (7, 5), (3, 4), (1, 0)], [(7, 3), (6, 8), (5, 4), (8, 0), (0, 2)]], ![[[24], [72], [6, 24]], [[36], [36, 258]], [[10], [130], [9, 130]], [[33], [65]]]⟩
def k79_0 : Cache := ![(recBits% 11 0x1f07e0bc0f80a3145e8ad14a1d43685d0aa1341e83505558aa95428e51aa3145a8a512a2143a8650a788f09e02d85a0a614b294524a394516e2d45a0ad1582ac550a814c2943d87a0d019c3285e0ba1702d8590b015c2b04007e0f01b0350680c81883005e0b41101f03c0700d01902604808810),(recBits% 11 0x3e13c1f81a314568a50da1742a84d08a0aab155aaa51ca354628b512a2143a863c878cf11e02d65a8b496829c534a614b294524a394628a2e05b0ae15a2b0550a814e2943d87a0f21e0330650c81742e05b0b015c2b0550800f81e83c06c0d41a0330640c41802f05c0881001e03a06c0d0190260480800f),(recBits% 11 0x3e13c1f80a3145e8a50da1942a84d08a0f415562a9550a3545a89510a19429e43c6784b616a2d2534a614b29051ca30b816e2d85a0ad1582ac550a915029c530a50f81e83c8780d019c330650ba1702d0590b01582a84007c0f41e0330640c41782d0420800f81e03a0700d81a0320440800f),(recBits% 11 0x7c2782f034628b515a2943a8650ba0f41a82aac556aa954a8d518a2d4428750c790f19e02d85acb514e29a530a514728a2e05b8b415c2b4558aa1502983e07b0f41e43c0670cc1943205e0ba1702d0580ae1582a84007e0f81e83c06c0d41a0330640c01782d0440841001f03c0700d81a0320480800f)]
theorem table79_0 : correct roots z79.1 d79_0 k79_0 = true := by decide +kernel
theorem single79_0 : fast roots z79.1 z79.2 d79_0 k79_0 1 = true := by decide +kernel
def q79_0 := quick z79.1 z79.2 d79_0 k79_0 2
theorem step79_0_0 : (pairRows.take 40).all q79_0 = true := by decide +kernel
theorem step79_0_1 : ((pairRows.drop 40).take 40).all q79_0 = true := by decide +kernel
theorem step79_0_2 : (((pairRows.drop 40).drop 40).take 40).all q79_0 = true := by decide +kernel
theorem step79_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q79_0 = true := by decide +kernel
theorem double79_0 : fast roots z79.1 z79.2 d79_0 k79_0 2 = true := by
  change pairRows.all q79_0 = true
  apply joinRows 40 step79_0_0
  apply joinRows 40 step79_0_1
  apply joinRows 40 step79_0_2
  exact step79_0_3
theorem checked79_0 : check roots z79.1 z79.2 d79_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table79_0 single79_0 double79_0
theorem pass79 : certify roots z79.1 z79.2 d79_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked79_0,Bool.and_self]
  · decide +kernel
theorem ready79 : ready (base roots) (OddTwo.Small.colour z79.1) z79.2 := word lab tri pass79
def batch : Palette := [z76, z77, z78, z79]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready76
  · exact ready77
  · exact ready78
  · exact ready79
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B76
