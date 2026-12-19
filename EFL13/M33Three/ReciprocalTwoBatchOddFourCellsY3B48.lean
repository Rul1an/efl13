module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B48
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [76, 131, 352, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z48 : ℕ × Shade := ((recBits% 11 0x1c8160e1141182102a04c0880ac05412804448851021241a830a114021442483105208308608a01242444808910c184300510940a81402604a06c0b014), 2)
def d48_0 : Data := ⟨![[(5, 3), (7, 6), (0, 1), (4, 8), (1, 0)], [(8, 0), (7, 8), (4, 7), (6, 3), (1, 1)], [(8, 6), (0, 8), (7, 0), (6, 4), (2, 1)], [(6, 1), (5, 0), (3, 8), (2, 6), (8, 5)]], ![[[17], [48], [17, 160]], [[258]], [[132], [9, 132]], [[40], [5, 40], [40, 260]]]⟩
def k48_0 : Cache := ![(recBits% 11 0x1a594ae95529a514628bd16a2b4368650ba1542684506a0af11e1bc2780c9191b22558aad552a8530a5d4b294328648c899029a530a5149290518a28f41e4330658c91702dc5b0b515a2b0558a91502983e07a0f21a0330650c81702d85a0ac1541a8340660c81883005a0800f81e03a0700d019),(recBits% 11 0x34b295d2aa534628b515a1b42e84d08a0f419e23c2780c9191b22640ab155aa8530a5d4b294328644c814c296528a494628a3d0798f11e032c650c91902e05b8b51682b4560ab1542a4540a714c2943e0790f01a0338650c81742d85a0b21602b0350680cc190310600bc1702d0420800f01d03806c0d019),(recBits% 11 0x69652aa5345e8b515a1d4368650ba1342283bc4782f0192323642c81562ab552aa14aa94328648c899029c530a594928e5147a0f31e43c4658ca1923205b8b616a2d0570ad1582ac550a914e2943e07b0f41e43c0670cc1943205e0b816c2d0590b01541b0350680cc190310600bc1082003c0700d819),(recBits% 11 0x1a574a694516a2b45286d0ca1742a84507a0d415e23c3784f0591b22640ab155aa9550a614b29552864cc919129c530a594929051ca30f41e43c0660cb1702d85a0ae15a2b0550a915029c5287c0f61e43c0680cc1943205e0ba1702d85a0b21602b85506a0cc1903105c0b41101f03c06c0d019)]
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
def z49 : ℕ × Shade := ((recBits% 11 0xe43b0360208c0a81301a02302602a0111221440848a0133212418608a21242444808a110218428620c21482804a08c1142202804a0640c014), 1)
def d49_0 : Data := ⟨![[(4, 3), (1, 7), (6, 0), (8, 4), (7, 2)], [(7, 5), (8, 7), (5, 8), (2, 0), (0, 3)], [(3, 5), (1, 8), (4, 0), (7, 3), (6, 7)], [(2, 6), (3, 3), (0, 8), (5, 0), (6, 5)]], ![[[18], [66], [18, 192]], [[36], [257], [36, 257]], [[136], [18, 136]], [[33]]]⟩
def k49_0 : Cache := ![(recBits% 11 0x34b294d28a2d4568a50ea1942a84d07a0d415e1bc1780c8d91321640aad552a852ca554a194326644a694a292518a28f31e43c4660ca1923205c0b716c2d0570ad1582a8548a814e2985287c0f61e83c8680ce1983285e0b81642c05706c0d41a0320600bc1702d0440841001d03806c0d019),(recBits% 11 0x69652aa514628b514a1d4368650aa1141de23c3784f0592323642ab155aaa530a594a994326648c899029c534a614b294520a394628a3d0798f11e0330658c91902e05a0ae15a2ac540a614a1f03d87a0f21e0340660ca1782e85c0b61682c0570aa0d81a8340660c81802f05c0b41001f03c06c0d019),(recBits% 11 0x69652ba534628bd16a2b4528750da1942a84d08a0f419e13c1780c9191321640aa954a9852ca554a193322640a694c294520a394628a3d0798f11e0330658ca1922dc5b0b51682b8568ac1522a0538a614a1f03d8790d019c3285e0ba1682c0560aa0d81a8340620c01782e0440800f01d03806c0d019),(recBits% 11 0x34b295528a3145e8b515a1d4368650ba1141a82bc3784f0592322642c81562ab554aa14c29752ca54c9992322640a694c296528a414628a3d0790f11e0330650c81702d85a8ac1562a8548a60f81ec3d0670cc1942f05d0b816c2d0590b01582a83606a0d0190310600b4110210400740e01a)]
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
def z50 : ℕ × Shade := ((recBits% 11 0x721641c8160ac042182504605c06604c0540a2242484106a0c2824cc851041842444808810c214310610a011c1502905009812019), 2)
def d50_0 : Data := ⟨![[(0, 7), (4, 3), (1, 6), (2, 4), (7, 1)], [(5, 8), (7, 0), (8, 3), (1, 5), (6, 7)], [(2, 7), (3, 1), (8, 0), (4, 5), (6, 3)], [(6, 0), (7, 8), (8, 1), (5, 7), (3, 3)]], ![[[20], [10, 20], [20, 33]], [[258], [192, 258]], [[20]], [[40], [40, 258]]]⟩
def k50_0 : Cache := ![(recBits% 11 0x34b295d2aa534a28c515a2943a86d0ba1542683d06786f05e0323644c85902aa552aa14b295528650c9992320538a594a29051ca30f41e43c0660cb194324640b816c2d0568ab1542a4540a60f81ec3c0660c81782e85a0b21602b83606a0cc1883005e0b81101f03c0740d81a),(recBits% 11 0x34b295d29a514628bd15a2943a85d09a1141a82bc3784f0192323644ab155aaa550a614b294326648c899029852ca514828e518a28f41e63c8788cc1963285c0b716a2b8560ab1522a0538a60f81ec3d0790f01a0338660ca1902f05c0b41642c0570ac0d0198320620bc1702d0440800f81e03a0700d819),(recBits% 11 0x1a594ae94518a2f4568750da1742a84d08a0d415e1bc2782f0192323644c85902ac556aa95429852ca54c9191320534a614b294520a39451e83c8788f019832c640b716c2d4570ad1582a8548a814e2985287c0f41e0340660bc16c2d0590ae1582a83606a0d01882f05a0881082003e0740e01a),(recBits% 11 0x695d29a514628bd15a2943a86d0aa1342283505788f0de1324644c8155aaa550a614ba96528650c9992322538a694c296524a41461e83c8788f01943245b0b51682b8558aa15229c530a50f61e83c8780d019c328640bc1742e05b0b21602b8550680cc1903005e0b8168220420800f81e03a0700d81a)]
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
def z51 : ℕ × Shade := ((recBits% 11 0x390720582b036021141282302e02b0344488508a0c2824c89810a20c414610c1140248448870c61282404604c0941201a0320600a814), 2)
def d51_0 : Data := ⟨![[(7, 7), (0, 5), (2, 1), (8, 0), (5, 3)], [(8, 1), (6, 0), (4, 7), (5, 5), (1, 3)], [(8, 5), (4, 1), (0, 0), (6, 3), (7, 4)], [(3, 3), (1, 6), (7, 5), (6, 1), (2, 8)]], ![[[5], [160], [5, 160]], [[18]], [[17]], [[136], [192], [10, 192]]]⟩
def k51_0 : Cache := ![(recBits% 11 0x69652aa534a28c515a2943a8650ba1542683d05788f0de13c1644c85562ab554aa54c29752a650c9992322640a714d29852ca514929051ca28f31e43c4780cb1923205b8b51682b4560ab1542a0538a50f81ec3d0790f01a0328640bc1742e05a0b21602b85506c0d0198320620c01782204207c0e019),(recBits% 11 0x69652ba554a68c517a2d45686d0ca1742684507a0cf11e1bc2780c9191320558aad552a9550a614ba9652aa50ca193320534a614a292520a39451e83c4780cc1943245c0b616a2d0560ab1542a4538a614a1f03d8790f01a0338640b61682c8580ac1541a8340640c41802e05a0840f81e03806c0d019),(recBits% 11 0x695d2aa534628bd16a2b43a86d0ca1742684506784f05e0323642c8155aaa552aa14ba9652aa50ca192320530a594a292518a28f41e63c8780cc196328640b716c2d45a0ae15a2b0558aa1522a0530a50f81ec3d0780d019c3205e0ba1702c05506c0d4198320620c01702d0440841001f03c0740d019),(recBits% 11 0x34b295d2aa5345e8b514a1b43285509a1141e83505782f0192323642c81562ab52ea554a194324644c814e298528a494728a3d0798f21e0330650c916e2d85a8b415c2b4560aa15029c530a50f61e83c8670cc1943205e0ba1682c8580ae1582a83606a0d01883005e0b81082003c0700d81a)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B48
