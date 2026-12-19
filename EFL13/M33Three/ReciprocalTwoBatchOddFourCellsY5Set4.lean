module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B64
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z64 : ℕ × Shade := ((recBits% 11 0x1c25846a1c828450861040a811011512a04849052020840a624c4120224418828c2182218428840a0124230440620a81381a0320600a814), 0)
def d64_0 : Data := ⟨![[(7, 4), (2, 5), (5, 8), (4, 3), (6, 7)], [(6, 2), (7, 8), (1, 6), (0, 4), (8, 3)], [(5, 1), (7, 3), (1, 8), (3, 6), (8, 2)], [(4, 4), (6, 5), (3, 3), (2, 8), (5, 2)]], ![[[68], [144], [48, 68]], [[65], [129], [129, 258]], [[130], [12, 130], [130, 264]], [[12], [68], [12, 17]]]⟩
def k64_0 : Cache := ![(recBits% 11 0xda4b4768695d2aa534a28750da1942a84d08a0f41a82bc3784f05692d151ca354628b512a2143a862d65a8b49682ae558a414728c5147a0f11e02e05b8b41502985287c0f41e43c0680cc1902f05c0b61682c8570aa1001f83e0780d81a8340660c41802e05a0841001e03a06c0c8130240440800f),(recBits% 11 0x1b45686d052ba554a69450da1742a83d06a0af11e1bc25a8b4d692d051ca354528950e5b0b596a2d2560ab1552925187a0f31e23c05c0b716c2d45a0a914e2985287c0f61e83c8780d019c330650c81782e85b0b215c2b0550800fc1f03d06c0cc1903105e0b41102103e0780d81a03204c0800f),(recBits% 11 0xda3b4568695529a5143685d0aa1141e833c4786f09e02d45a6b496828e51aa2143a852d85a8b49582ae558aa95429251ca31451e83c8788b816e2d85a8a915029c5307c0f41e43c0680ce1983285d0b61682c8580ae1582a83e07a0f01b0330640c41702d0440840f81e03a0700d8190260480800f),(recBits% 11 0x1b4768ad0d2ca574a69450ea1b43285509a1141e83505788f0de13c05a8b4d692d151ca354628b514a2143a8650a5b0b59682b0558a494828e514798f21e22d85a8b415029c530a50f81ec3c8680cc1942e85c0b61642c05707a0f01b0350660c41702d0440800f81e03a0680c8130240440800f)]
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
def z65 : ℕ × Shade := ((recBits% 11 0x1c23842a148184702a0440680aa8950aa04849010520940c620911212264188209212021c308600a41442584608a110188240340640c00d), 0)
def d65_0 : Data := ⟨![[(7, 2), (1, 3), (6, 7), (5, 4), (8, 1)], [(7, 8), (3, 4), (5, 3), (4, 1), (8, 7)], [(2, 1), (3, 5), (6, 3), (1, 4), (4, 2)], [(6, 2), (5, 6), (7, 1), (0, 3), (2, 4)]], ![[[288], [6, 288]], [[24], [264]], [[12], [24], [6, 24]], [[129], [72, 129], [129, 288]]]⟩
def k65_0 : Cache := ![(recBits% 11 0x6d15a1a574aa94d28a1b43285508a0f41a82bc4786f056a2d35a4b454728d518a2543a862d85acb49682b055caa954292520a31451e83c8788f01702d85a8b415229c530a50f81ec3d0780d019c330650c81782e85c0b41642c0560aa1001f83e07a0d81a8340640c01782e05a0881081e03a0700d81a03204c09011),(recBits% 11 0x368ed0da0a574aa86d0ca1742a84507a0d415e23c3784f056a2d25a2a3946a8c516a25442872d85acb51682b055cab155292520a394628a3d0788f01702dc5a8b41522a05307c0f01a0330650c81782e05b0ae1582a84007e0f81e03606a0d01903105e0b41082003e0780e81c0360680c8130240440800f),(recBits% 11 0x6d1da2b436829652ba554a28750ca1542684507a0d415e23c3782f0169ad25a0a394628b514a2543a8650a5b0b59682b055caa949290514798f21e23c05c0b716c2a4540a714c2943d8780ce1983285c0b61682c0570ac1541f83e06c0d0190310600bc1102003e0740e01b0340440800f),(recBits% 11 0x1b4968ed152ca574aa94d28a1d4368650ba1542683d05788f0de0ad45a6b456828e51aa29432852d85acb51572ac554a494728c3d0798f21e02dc5b0b415229c5287c0f41e43c0670cc1902f05d0b816c2d0590ae1582a83f07c0f41b0350680cc1903105c0b41082003e0780d81a03204c08810)]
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
def z66 : ℕ × Shade := ((recBits% 11 0x1c25846a048381502203302602c0150aa048482502122224440838c2180248430850c214c250490640c41802b04c0900c81802a0380680c), 4)
def d66_0 : Data := ⟨![[(4, 7), (8, 3), (7, 0), (5, 2), (1, 1)], [(6, 6), (2, 1), (4, 3), (8, 2), (7, 8)], [(8, 7), (3, 6), (6, 3), (7, 5), (5, 1)], [(6, 2), (5, 7), (3, 1), (2, 0), (0, 3)]], ![[[130]], [[20]], [[192], [33, 192]], [[5], [12], [12, 65]]]⟩
def k66_0 : Cache := ![(recBits% 11 0x6d25a2b414b295d28a1b43285509a1141e82bc4786f056a2d35a2a2d4528850ca14b616b2d45a4b41582ae558aa954292520a394628a3d0790f11702d85a8b415229c530a50f81e83c8680ce1983285d0b816c2c8580ac1001f83e07a0d41a0330640c41802f05c0b41082003c0740d81a03204808810),(recBits% 11 0xda2b436829652aa534a28750ca1742a84d07a0d415e1bc2782b4d68ad0518a2d4528850ea14b616b2d45a4ac1572ac520a39461e83cc788f01702dc5b0b41522a0538a60f81e43c0670c81782e85b0b21602b0550800fc1f03c06a0d0198320620c01782e05a0881081e03a06c0c8130240440800f),(recBits% 11 0x368ed15a1a594ae9550ea1942e84d08a0f419e23c15a8b4968ad051ca3145a8a50ea194296c2d65a0ac1552a8524a414628a3c8788f016e2d85a8b415029c5287c0f61e83c0680ce198328640bc1742e05a0b21602b8560aa1001f83e06c0d41a0320620bc1682204207c0f01d03806c0d01902604808810),(recBits% 11 0x6d25a3b4568296529a5143a86d0ca1742a84507a0d415e23c3784b5169ad25a2b414728d518a2d4428650a5b0b59692b0558aa94828e5187a0f31e43c05c0b61682a0538a50f81ec3c8680cc1943205e0ba1702d85a0ae1582a8400780d81a8330640c01702d04007c0f01b0340480880f)]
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
def z67 : ℕ × Shade := ((recBits% 11 0x384b08e10a855064148081501d50241416819021893104889011120c4148209310a184300520a01282484808c0c81482604a0680c814), 0)
def d67_0 : Data := ⟨![[(5, 6), (0, 3), (3, 8), (1, 5), (6, 1)], [(6, 4), (1, 1), (7, 3), (8, 2), (3, 7)], [(2, 3), (8, 1), (4, 8), (7, 6), (5, 4)], [(4, 1), (6, 8), (7, 4), (5, 7), (8, 3)]], ![[[9], [72], [33, 72]], [[10], [258], [24, 258]], [[36]], []]⟩
def k67_0 : Cache := ![(recBits% 11 0xda4b456869652ba534a28750ca1742a84d08a0af0de13c1780b5169ad25a2b414728b514a2543a852d25a0ab9562aa550a414728a3d0798f21e22e05b8b51522a05387c0f61e0340660ca1902f05c0b61682c8580ae1542003f07a0f01b0330640c41802204007c0e01b03204c0880f),(recBits% 11 0xda4b45686d052aa534a28750ca1341e83505788f0de0ad45a2b414728d514a254428650a5acb51692b0558aa94828e5187a0f31e43c4780b816e2d85a8b415229c530a50f61e43c0680ce198328640ba1702d0590b015c2b03f07c0f41a0320600bc1702d0440841001e03a0700d8190260480880f),(recBits% 11 0x6d1da2b414b295d2aa514368650aa1342282bc4784f05e02d45a2b414728b514a2543a8650a5b0b596a2d25a0ac1572ac554a494828e518a28f31e23c05b8b515029c530a50f81ec3c8680ce1942f05d0b61682c0560aa0fc1f03d06c0d41a0330640c41782e05a0881001f03a0700d8130240440800f),(recBits% 11 0x1b45686d052ba554a69450da1742a84507a0af11e1bc05a8b4d68a8e51aa2944a8850ca14b616b2d45a0ac1572ac550a494728a3d0790f11702d85a0a914e2985287b0f41e4340670cc1942f05c0b61642c0560800fc1e83c06c0d41a0330640c41802f05c0b41102104007c0f01d03806c0d0130240440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B64

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B68
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z68 : ℕ × Shade := ((recBits% 11 0x384b08c8290320210c0a80b01180b00546905052094108190218a3104889091120c300490850c414828850092120230450620c01402604a0900d814), 2)
def d68_0 : Data := ⟨![[(6, 7), (2, 0), (3, 5), (7, 1), (4, 8)], [(8, 5), (7, 4), (1, 6), (5, 0), (6, 8)], [(8, 8), (7, 0), (5, 6), (4, 5), (6, 1)], [(3, 0), (5, 3), (8, 1), (0, 8), (2, 5)]], ![[[20], [10, 20], [20, 129]], [[258]], [[48]], [[5], [12], [257]]]⟩
def k68_0 : Cache := ![(recBits% 11 0x1b4968ed15a1a594ae94d28a1d4368650ba1542684507a0d415e23c2782b4968ad051ca3145a8950ca14b616b2d2560ab956292520a39461e43c4780b816e2d85a0a915029c530a50f61e43c0670cc1742e05b0b41602b8560aa1001f83c06c0cc190310600b81082003c0740d8190260480880f),(recBits% 11 0xda4b456869652ba554a68750da1342283d06786f09e02d45a6b496828e51aa2944a8850e5acb49682ae558aa95429051ca28f41e43c4780b816c2d0548a714c2943e07b0f41e0340670cc1943205e0ba16c2d0590b01582a84007e0f81e83c06c0d4198320620c01782e05a0840f81e03a0700d81a03204c0800f),(recBits% 11 0x6d25a3b434b295d2aa5343a86d0ca1742684507a0cf0de13c05a8b496828e51aa314528950ea14b59692d055cab1552a8520a394628a3c4780b816e2d45a0a91502985287c0f41e43c0680cc1943205e0b816c2d0590ac1542003f07c0f41e0350680cc190310600bc1702d0440841001f03806c0d0190260480880f),(recBits% 11 0x6d25a3b414b295d29a1d43685d0aa13415e23c3784f016a2d35a4b456828e51aa3145a8a50ea194296c2d65a8b49572ac554aa14928e518a28f41e63c05b8b61682a4538a50f81ec3d0790ce198328640bc1742e05a0b215c2b05507e0f81b0350660c41782e04007c0f01a03204c08810)]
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
def z69 : ℕ × Shade := ((recBits% 11 0x1c2750aa0d4090320210c0a81301a023016009050520840862091120224444610921202143185008a110188300540981281902c0380680c), 2)
def d69_0 : Data := ⟨![[(2, 0), (7, 6), (8, 4), (1, 8), (5, 7)], [(0, 8), (7, 4), (3, 7), (8, 0), (4, 6)], [(8, 1), (6, 4), (4, 5), (2, 7), (5, 8)], [(1, 3), (6, 8), (3, 1), (7, 7), (5, 6)]], ![[[258], [36, 258]], [[9], [24]], [[20], [36], [48]], [[192], [9, 192]]]⟩
def k69_0 : Cache := ![(recBits% 11 0x6d1da1b414b295d29a5143a85509a1141a82bc4786f09e02d45a6b496828e518a2944a8850ea14b616b2d45a4b41582ae558a494828e518798f11e02dc5b0b515029c530a50f81e83c8780d019c330650bc1702d8590b015c2b0550800fc1f03d06c0cc190310600bc1682204007c0e81c0340440800f),(recBits% 11 0x6d25a2b4368296529a5143285d0aa1341e833c4786f09e02d35a4b414728d518a2944a8850e5b0b59692d055cab1552a8524a39461e63c8780b816e2d85a8b41522a0538a60f61e4338660ca1902e05b0b41602b8560800fc1e83c06c0d41903005c0881082003e0780e81c03604c09010),(recBits% 11 0xda3b456869652ba554a68750da1942e84d08a0cf11e1bc2780b5169ad15a0a3946a8b514a254428750c5b0b59682b0558aa14929051ca28f31e02d45a0a814e2985287b0f21e0340650bc1742d85a0b21602b0550800f81e83c06c0d41a0320620c01782e05a0881001f03c0740d8190260440800f),(recBits% 11 0xda3b456869652ba534a286d0ca1742684507a0d415e23c25a8b4968ad051ca3145a8950ca14b616b2d055cab154292520a39451e63c8788f016e2d85a8b415029c530a50f81ec3c0680ce1943205e0ba1702d8590b015c2b04007e0f41b0350660c01702d0440841001f03a0700d81a03204c08810)]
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
def z70 : ℕ × Shade := ((recBits% 11 0x708d439052061142081302180b0054490920a0840c810c51893104889091020c248480840c01442804a08c114220320620c0128240360580a80d), 1)
def d70_0 : Data := ⟨![[(6, 0), (4, 2), (7, 8), (8, 7), (1, 5)], [(4, 5), (1, 6), (5, 8), (6, 2), (7, 7)], [(8, 4), (6, 5), (5, 2), (2, 0), (3, 8)], [(0, 8), (5, 3), (2, 4), (3, 2), (7, 0)]], ![[], [[144]], [[36], [264], [48, 264]], [[9]]]⟩
def k70_0 : Cache := ![(recBits% 11 0x6d25a2b4368295529a5143285d0aa1341e833c4786f056a2d35a0a3545a8a510a194296c2d65a8b49582ae558aa94929051ca30f41e63c85b8b616a2d0548a814e2985287c0f61e83c0680ce1983205d0b81682c8570aa1001f03d0780d41a0330620c01782e05a0840f81e03a0700d81a0320480880f),(recBits% 11 0xda4b476829652ba554a68750da1942a84d08a0f41a82bc2782f0169ad251aa314528850ea18b616a2d0560ab1552a8524a394628a3d0798f11702dc5a8a91502985287c0f61e83c8680ce1983285e0ba1702c0570ac0fc1f03d0780d81a8340640c41802f05c0b41102103c0740e01b03204c0880f),(recBits% 11 0x6d25a3b434ae9550ea1b43285d09a0f419e23c3784f016a2d35a4b456828e51aa3145a8a512a2143a852d65a8b41582ac550a494828e3d0788f01702d0548a814c2943d87a0f21e0340660ca1902f05d0b816c2c8580ae1582a83e07a0f01a0330640c01782e05a0800f81e03a06c0d0190260480800f),(recBits% 11 0xda4b4768ad052ca554a69450ea1b43285508a0f419e1bc2780b4d692d15a0a354628b514a2143a862d85a8b49682b055caa954292520a30f31e43c05c0b71682a4540a70f81e83c8780d019c3205e0ba16c2d0590b015c2b04007a0f01a0330640c41782204207c0e81c03404c08810)]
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
def z71 : ℕ × Shade := ((recBits% 11 0x384aa0d4090108a1040680b011802a348282904a0640862491121240448880c218021842850094124240460640c4150250320600b80c), 0)
def d71_0 : Data := ⟨![[(8, 8), (5, 7), (1, 5), (6, 6), (3, 3)], [(7, 3), (6, 4), (4, 8), (8, 6), (2, 7)], [(2, 2), (3, 1), (7, 7), (5, 3), (1, 8)], [(0, 3), (4, 6), (8, 2), (5, 4), (6, 8)]], ![[[72], [264], [33, 264]], [], [[6], [6, 72], [6, 192]], [[17], [33]]]⟩
def k71_0 : Cache := ![(recBits% 11 0x1b4968ed152ba5343a86d0ba1342283bc4784f05e02d45a6b4968ad051ca2d45289510a194296a2d0560aa95429251ca31451e83cc780b816e2d85a0a914e2943d87a0f21e0340670cc1943205e0ba1682c8580ae1582a83e07a0f01a8330640c01782e05a0840f81e03a0700d81a0260480800f),(recBits% 11 0x6d25a2b436829652aa534a28750ca1742a83d06a0af11e1bc25a8b4d68a8e518a2d44a8850ea18b596a2d055cab154292520a39451e83cc788f016e2d85a8b415229c530a50f81ec3c8780ce1943205d0b61682c8580aa0f81e83c06c0d41a0320620c01782e05a0841001f0380680c8130240440800f),(recBits% 11 0x3692d15a0a594ae95528a1b43285d0aa1342283505788f0de02d45a6b4546a8b514a254428650a5b0b59682b055cab155292520a394628a3d0790f11e02e05b0b515229c530a50f81ec3d0780d019c3305d0b61682c8580ae1582a84007e0f81a8340640c41802f04007c0e01b0340480880f),(recBits% 11 0xda4b436829652ba534a28750da1742a84d08a0cf0de13c1780b5169ad051ca354628a512a2143a862d65a8b49682ae558aa95429051ca30f41e43c05c0b616a2d0548a70f81ec3d0780d019c330640bc1742e05a0b215c2003f07c0f01b0340660c81883005c0881082003e0700d81a02604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B68

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B72
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z72 : ℕ × Shade := ((recBits% 11 0xd42a8350240c8084702a04c04604c0150a414808210398a224444829041843004808610a180298460640a41402604a0900d0190300580a00d), 1)
def d72_0 : Data := ⟨![[(5, 0), (7, 6), (8, 2), (3, 5), (2, 3)], [(6, 8), (7, 7), (0, 0), (8, 4), (2, 2)], [(1, 5), (5, 8), (4, 2), (7, 4), (3, 6)], [(8, 5), (6, 2), (1, 8), (5, 7), (4, 6)]], ![[[288], [192, 288]], [[129], [12, 129]], [[48], [12, 48]], [[48], [258], [3, 48]]]⟩
def k72_0 : Cache := ![(recBits% 11 0x368ed0d2ca534a28750da1542684506a0af11e13c05a6b496828e51aa3145289510a1d4296c2d45a4ab9562a8520a394628a3d0790f116e2d85a8a915029c3e07a0f21e0338660ca1902f05d0b816c2c8580ae1582a83e07a0f01a0330640c41782e05a0841001f03c06c0d0190260480800f),(recBits% 11 0x1b4968ad0da0a594aa94d0ea1942e85509a0d415e23c3784b5169ad25a0a3946a8c514a254416c2d65a4ab9562aa524a41461e83cc790f11e02dc5b0b51682a4540a614a1f03d87a0f21e0338660ca1782e85b0b41642b05507c0f41e03606a0d0198320620c0168210400780e01a0320480800f),(recBits% 11 0x6d25a3b4568295d2aa514368650ba1342283d06a0af11e13c15a8b456828e518a2d44a8750a5acb51692d055cab1552a8524a414728c5147a0f31702dc5b0b415029c5287b0f21e0340670c81782e85b0b21582a83e07a0f01a8340660c01782e05a0881082003e0740e01b03404c09010),(recBits% 11 0x1b4968ad0d2ca574a686d0ba1342283d06788f0de12d35a4b456828e51aa2d45289510a194296c2d65a8b41572ac550a494828e514790f11702d85a8b414e2985287b0f41e43c0670ca1902e85b0b41602b8560aa1001f83e07a0f01b0350660c81882f05c0b41101f03c0740e01b03404c0900f)]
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
def z73 : ℕ × Shade := ((recBits% 11 0x709d42a8320a40c8084302203404604c01512404128190298931048c89111220414610c012014425049090114220310600a81402604a0900b00f), 2)
def d73_0 : Data := ⟨![[(7, 7), (1, 6), (3, 1), (8, 4), (4, 8)], [(6, 1), (2, 5), (1, 4), (7, 0), (5, 6)], [(8, 0), (6, 4), (7, 3), (0, 1), (3, 6)], [(2, 6), (6, 0), (4, 4), (5, 8), (8, 3)]], ![[[18], [144], [258]], [[6], [36], [192]], [[129]], []]⟩
def k73_0 : Cache := ![(recBits% 11 0x3692d15a1a594a69450ea1542683d06a0af11e1bc2782b4d68a8e51aa3144a8850e5acb49682b055cab155292520a394628a3cc790f11e02e05b8b51682a4540a714c2943d8790f019c330650c81742e0580ae1582a84007e0f41e03606a0c81883005c0881082003c0740d81a0320480880f),(recBits% 11 0x1b4768ad0da0a594ae95529a5143a86d0ba1342283d05788f096a2d25a2a3945a8a50ea194296c2d65a8b49582ae558a494828e518798f21e02dc5b0a714c2943e07a0f21e0340670cc1902f05d0b61682c8580ae1582a84007e0f81e03606a0c81883005e0b81682203c0740e0190260480800f),(recBits% 11 0x1b4968ed15a1a574aa94d0ea1942e84d07a0cf11e1bc05a8b456828e51aa2d4528650a5acb51682b055cab15429251ca28f41e63c8788f01702d85a8b415229c5307b0f41e4340670cc1943205e0ba1702d85a0b21582a83f07a0f01a8340660c81782e05a0881082003e0740d8190260440800f),(recBits% 11 0x368ad0da0a574aa94d28a1b43285d0aa1141e83505788f0de13c05a8b4d68ad051ca354628b514a254428750c5b0b51682b055cab14929051ca28f41e23c05c0b616a2a4538a50f81ec3c0680ce1942f05d0b61682c0560aa0fc1f03d06c0d41a0330640c41802f05c0b4110210400740e01a0260440800f)]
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
def z74 : ℕ × Shade := ((recBits% 11 0x1c258470848290108204c0880ac09802a154090505204316488909202204186109110c214310610a4140240450880c81481a03205c0700c), 1)
def d74_0 : Data := ⟨![[(3, 5), (7, 0), (0, 7), (4, 8), (8, 4)], [(2, 0), (8, 6), (5, 7), (6, 3), (3, 8)], [(6, 2), (4, 7), (1, 0), (7, 6), (8, 8)], [(1, 7), (7, 8), (5, 0), (6, 6), (2, 3)]], ![[[9], [9, 48]], [[72], [6, 72]], [[144], [144, 258]], [[6]]]⟩
def k74_0 : Cache := ![(recBits% 11 0xda3b4568695d2aa534368650ba1542283505788f0de12d45a4b4146a8c514a25442852d85acb49582ae558aa954290518a28f21e23c05c0b716c2d45a0a91502985287c0f41e4340660ca1782e05b0b41642b05507e0f81e83606a0d0198310600881082003e0780e81a03204c09010),(recBits% 11 0x1b4968ed052ba554a28750ca1542684507a0af11e13c1780b5169ad25a2b414728d518a2d45289510a1d432852d25a0ac1562aa524a394628a3d0798f11e02e05b8b51522a05287b0f41e0340670cc1942f05d0b816c2d0590ae1582a83f07c0f41a8340660c81802f05c0881082003806c0d0130240440800f),(recBits% 11 0x6d1da2b4368295d2aa534a286d0ba1542283d06788f09e0ad45a4a3945a8a512a1d432852d85acb51582ae558aa94929051ca30f41e63c8780b816e2d85a8a914e2985287c0f41e0340670cc1902f05d0b41642c0570aa1001f83e07a0f01b0350660c41802e05a0880f81e03806c0d0190260480800f),(recBits% 11 0x1b4968ed0da0a594ae95529a514368650ba1342283d06a0af11e13c05a8b4d692d051ca3546289510a1d4296c2d45a4ab1552a8524a394628a3d0798f11e02dc5a8b41522985287c0f41e43c0670cc1943205e0ba1702d8580ae1582a83f07c0f41e03606a0d0198310600b81682003e0700d81902604808810)]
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
def z75 : ℕ × Shade := ((recBits% 11 0x709d41a8120a4042284302603302600a810520940a48c8910620a4106109110c214308520a21282484808e0c8188300540981201a0300500680c), 2)
def d75_0 : Data := ⟨![[(6, 6), (0, 0), (8, 1), (7, 7), (5, 3)], [(1, 1), (2, 3), (3, 0), (5, 8), (4, 5)], [(8, 0), (6, 1), (3, 3), (5, 7), (7, 4)], [(8, 7), (7, 3), (1, 8), (2, 0), (4, 1)]], ![[[33], [65], [65, 288]], [[6], [6, 72]], [], [[18], [144]]]⟩
def k75_0 : Cache := ![(recBits% 11 0x6d1da1b414b295d29a1d43685d0aa1342282bc4784f056a2d25a0a394628b512a1d4296c2d65a8b49582ae558aa94928e3cc790f11e02dc5b0b51682a05387c0f61e83c8780d019c330650bc1702d85a0b21602b8550800f81e83c06c0d41a0330640c41802f05a0881082003e0780e81c0320480880f),(recBits% 11 0x368ad0da0a594ae94d28a1d4368650ba1342283d06a0af0de13c1780b4d68ad051ca354628b512a2143a8650a5b0b49682b055cab154292520a394628a3c8788f01702d85a0a914e2985287b0f21e0338660c81742e05b0ae1582a84007e0f01b0350660c01702d0420800e81c03604c09011),(recBits% 11 0x1b4968ad0d2ca574a68750da1942e84507a0cf0de13c05a6b4968a8d518a2d4528850ea194296c2d65a0ab9562a8524a39451e43c4780b816c2d45a0a914e2985287c0f61e43c0680ce198328640bc1702d85a0b21602b8560aa1001e83c06a0cc190310600b8168220420800f81e03a0700d8190260480800f),(recBits% 11 0x6d25a3b456869652ba554a68750da1742684507a0cf11e1bc2780b496828e51aa2944a8850ea14b616b2d25a0ac1562aa550a494828e518798f21e23c05c0b616a2d0548a814e2985287b0f41e43c0660ca1902e85b0b01582a84007c0f41b0350660c81883005e0b81682203e0780d81a03204c0900f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B72

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B76
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z76 : ℕ × Shade := ((recBits% 11 0x1c25846a048284302a04c0880b01181301600a8d2124041281090920224414608c0122218428620c2180250470640c01502904c0640c01602a0500700c), 2)
def d76_0 : Data := ⟨![[(3, 0), (8, 8), (6, 5), (1, 1), (4, 6)], [(6, 8), (5, 5), (7, 4), (8, 0), (2, 1)], [(6, 6), (5, 1), (7, 0), (8, 5), (1, 8)], [(0, 0), (2, 8), (3, 1), (7, 3), (5, 7)]], ![[[10]], [[68], [288]], [], [[5], [129], [5, 72]]]⟩
def k76_0 : Cache := ![(recBits% 11 0x6d25a3b456829652ba5543a8650aa1342283d05788f0de0bc05a6b456828e518a2d4528950ea194296c2d65a4ac1572aa550a494828c514798f21e23c05c0b716c2d45a0a814e2985287b0f41e4338660ca1702d85a0b015c2a84007e0f41a0330620c01782e0440800f81e03a0700d81a03204c0800f),(recBits% 11 0x1b496829652aa534a28750ca1742a84d07a0d415e23c3782b5169ad051ca3545a8a510a194296c2d65a8b49572aa524a414728c3d0798f21e02dc5b0b41522a0538a50f81ec3d0790f0198328640bc1742d85a0b21602b85607e0f81e03606a0d0198320620c01702d0420800f81e03806c0d0190260480880f),(recBits% 11 0x6d25a2b414b295529a5143285d0aa1341e83505788f0de0ad45a2b4146a8b514a25442852d85acb51692b055cab155292520a39461e83cc790f01702dc5b0b41522a05387c0f61e83c8780d019c328640ba1702d85a0b015c2b0550800f81e83c06a0d0198310600bc1702d0420800f81e03a0700d81a0320440800f),(recBits% 11 0xda3b45686d052ca574a69450da1942e85509a0f419e13c1780b51692d15a0a394628b514a254316c2d25a0ac1572ac550a494828e518790f11e02dc5b0b415029c5307b0f21e0340670cc1782e85c0b61682c8580ae1001f83c06c0d4198320620c0170220400780e01b02604808810)]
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
def z77 : ℕ × Shade := ((recBits% 11 0xe10a8320a4042284302604302602a855024248082904a0840c628919062082484888610a210310510a012c230450640c4180250340600b80c), 0)
def d77_0 : Data := ⟨![[(3, 1), (8, 4), (7, 2), (1, 6), (5, 8)], [(4, 1), (6, 3), (3, 5), (8, 7), (1, 2)], [(4, 7), (5, 2), (6, 1), (2, 4), (7, 8)], [(6, 7), (0, 3), (8, 8), (5, 1), (2, 2)]], ![[[264]], [[258], [24, 258], [144, 258]], [], [[5], [33]]]⟩
def k77_0 : Cache := ![(recBits% 11 0xda3b456829652aa1d43285509a1141e82bc4782f016a2d35a2b414728b514a25442852d65a8b49582ae558aa954292520a394628a3cc790f11e02d85a8b415029c530a50f81ec3d0680ce198328640b816c2d0590ae1582a84007e0f81e8360680cc1883005c0881001f03c0700d81a03204c08810),(recBits% 11 0x3692d0da0a594a69450ca1542683d06a0af11e1bc2780b5169ad1518a2d45289510a1d432852d85acb41582ae558aa1492905147a0f31e43c45c0b716c2d45a0a914e2985287c0f61e4340670cc1742e05b0b21602b8560800f41e0350660c81802e05a0840f81e03a0700d81a03204808810),(recBits% 11 0x6d25a3b456829652ba554a69450ea1b43285d0aa1342283d06a0af0de0bc05a6b4968a8d518a2d43a8650a5acb49682b0554aa149290518a28f41e63c85c0b61682a4540a70f81e83c8680cc1942e85c0b61642c0570ac1001f03d06c0d41a0330640c41802f05a0881001f03c06c0d0190260480800f),(recBits% 11 0x1b49686d052ca574a69450ea1b42a84d08a0af11e1bc2782b5169ad25a2b414728d518a2d44a8850ea14b616b2d255cab155292520a38f41e43c4780b616a2d0548a70f81ec3d0790f019c330640bc1742d85a0b21602b85507e0f81e83606a0d0198320600bc1682104007c0f01c03204c0880f)]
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
def z78 : ℕ × Shade := ((recBits% 11 0xe11c2150a414818450820440754690920a404148190218a3104889091020a410608921222404206009212023045062098128240340640b00d), 1)
def d78_0 : Data := ⟨![[(0, 0), (1, 7), (4, 5), (5, 4), (6, 8)], [(8, 2), (6, 7), (1, 8), (3, 3), (5, 0)], [(3, 4), (7, 2), (8, 0), (2, 8), (5, 3)], [(8, 7), (7, 6), (6, 2), (2, 5), (4, 8)]], ![[], [[10]], [[12], [12, 288]], [[144], [12, 144]]]⟩
def k78_0 : Cache := ![(recBits% 11 0xda4b45686d052ca574a69450ea1b43285508a0f419e1bc2782b5169ad051ca3145289510a18b596a2d25a0ab9562aa550a414728c3d0788f01702d85a0a914e2983e07b0f21e0340670ca1782e85a0b21602b04007e0f81e83c06c0d41a0310600bc110210400780e81b03404c09011),(recBits% 11 0x1b4768ad0d2ca554a68750da1742684506786f09e02d45a6b496828e51aa2d45289510a1d432852d85a8b41582ae558aa14928e514798f21e22dc5b0b415029c530a50f81e83c8780ce198328640bc16c2d0590b015c2b0550800f81e8330640c41782d0440840f81e03a0700d81a03204c09010),(recBits% 11 0xda3b436829652ba5343a86d0ba1542683505788f0de02d45a6b496828e51aa3144a8850ea14b616b2d45a4ac1562aa550a414728c514798f21e02d85a8b415029c530a50f81ec3d0790d01943205d0b816c2d0590b015c2b0550800f81b0350660c41802f05c0881001f03c0740d81a0260480880f),(recBits% 11 0x3692d1da2a594aa94d0ea1b43285d08a0f419e23c3780b4d6928e51aa314528950ea14b616b2d0560aa954292520a31451e63c4780b816c2d4548a814e2985287b0f41e43c0660ca1902e85c0b61682c0570aa1001e83c06c0d41a0330640c41802f05c0881001e03a06c0d0190260480800f)]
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
def z79 : ℕ × Shade := ((recBits% 11 0x384aa154084508605c05808c0151a4148082904a05314624c4121222440608921222102984808c1141802a050098128240320580a00e), 1)
def d79_0 : Data := ⟨![[(5, 5), (6, 4), (7, 7), (0, 8), (1, 3)], [(3, 4), (8, 2), (2, 7), (5, 3), (1, 0)], [(8, 7), (2, 0), (6, 6), (7, 5), (4, 4)], [(6, 8), (7, 0), (5, 4), (3, 3), (4, 7)]], ![[[3]], [[6], [288], [9, 288]], [], [[24], [144]]]⟩
def k79_0 : Cache := ![(recBits% 11 0xda4b4768ad0d2ca574aa94d28a1942e85507a0d415e23c3780b4d68ad051aa2d4528950ca14b616b2d45a0ab9562a8524a39451e83cc790f11702dc5b0b515229c5307c0f61e83c8780d0198328640ba1702d85a0b215c2b0550800fc1f03d0780d41a0330620b81682104007c0f01d0360680880f),(recBits% 11 0x6d15a0a594ae9550da1942a84d07a0af11e1bc2782f016a2d25a2b4146a8c516a2944a8850ea14b616b2d4560aa95429051ca31451e83c8780b816a2d0548a714c2943d87a0f21a0338650c81742e05b0b41642c0570ac1542003f07a0d41a0330620c01702103c0740e01a03204808810),(recBits% 11 0xda4b4768a9652ba5343a86d0ca1742684507a0cf11e0bc05a4b456828e516a2944a8750ca14b616b2d25a0ac1572a8524a41451e63c8788f01702dc5a0a915029c530a50f61e83c0670cc1902e85c0b61682c0560aa1001f83e0780d81a0330640c41802f05c0881082003c0740d8190240440800f),(recBits% 11 0x6d25a3b414b295529a5143a86d0ca1742683d06a0af11e1bc25a4b414728d518a2944a8850ea14b616a2d2560ab155292520a38f31e23c05c0b716a2d0548a814c2943d0780ce1983285d0b816c2d0580ae1582a84007c0f41e0360680cc1902f05c0b41102104007c0f01d03806c0d0190260480800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B76
