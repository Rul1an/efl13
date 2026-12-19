module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B80
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z80 : ℕ × Shade := ((recBits% 11 0x1c859072048282504605c05808e0d11211420821032042825008910a210410600a2140264430850c41842905008a0cc1482804c0941200e), 3)
def d80_0 : Data := ⟨![[(5, 7), (6, 2), (4, 8), (3, 1), (7, 6)], [(8, 5), (1, 7), (7, 2), (2, 1), (5, 0)], [(7, 0), (2, 7), (8, 2), (6, 6), (0, 8)], [(4, 4), (1, 6), (8, 1), (3, 2), (6, 7)]], ![[[24], [48]], [[130], [40, 130], [130, 288]], [[5], [260], [129, 260]], [[24], [24, 65]]]⟩
def k80_0 : Cache := ![(recBits% 11 0x6d25a3b456868bd16a2b4528750da1742a84d08a0f41a82aaa552aa14ba9652aa514628b514a2143a8650a650c99902b055cab15429c534a614a29251ca28f41e2330650c915029c530790f01a0338650c81782e85b0b41642c0550800f41e0360680cc1903105e0b80e81c0360680c8130240440800f),(recBits% 11 0xda3b456868c516a2b43a86d0ca1342283d06558aad54aa8530a554a28e514a254428632864cc9191320560ab1552a8538a694c29251ca31451e43c4780cb194324540a714c2943e07b0f41e43c0680cc1942e85c0b41642c0560aa1001f03d0780d81a8340640c41802f05a06c0d0190260480880f),(recBits% 11 0xda4b47686d0518a2943685d0aa1141a82aac556aa954a9852ea594728d518a2d4428750c650c9191320560ab15429c530a594a28e518a28f41e63c8788f019832c650c919029c530a50f81e83c8780d019c330640bc1742e05b0b01582a83f07c0f01b0350680cc1903005e0b40e01b0240440800f),(recBits% 11 0x6d25a3b434628bd14a1d43685509a1141a82aac554aa54c29752ca554a28e51aa2944a8850ea1942993324644ab9562aa534a614a290518a28f41e63c4660ca192320548a814e2943e07a0d019c330650bc1742e0590ae1582003e07a0f01b0340640bc1702d03a0700d81a03204c09011)]
theorem table80_0 : correct roots z80.1 d80_0 k80_0 = true := by decide +kernel
theorem single80_0 : fast roots z80.1 z80.2 d80_0 k80_0 1 = true := by decide +kernel
def q80_0 := quick z80.1 z80.2 d80_0 k80_0 2
theorem step80_0_0 : (pairRows.take 40).all q80_0 = true := by decide +kernel
theorem step80_0_1 : ((pairRows.drop 40).take 40).all q80_0 = true := by decide +kernel
theorem step80_0_2 : (((pairRows.drop 40).drop 40).take 40).all q80_0 = true := by decide +kernel
theorem step80_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q80_0 = true := by decide +kernel
theorem double80_0 : fast roots z80.1 z80.2 d80_0 k80_0 2 = true := by
  change pairRows.all q80_0 = true
  apply joinRows 40 step80_0_0
  apply joinRows 40 step80_0_1
  apply joinRows 40 step80_0_2
  exact step80_0_3
theorem checked80_0 : check roots z80.1 z80.2 d80_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table80_0 single80_0 double80_0
theorem pass80 : certify roots z80.1 z80.2 d80_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked80_0,Bool.and_self]
  · decide +kernel
theorem ready80 : ready (base roots) (OddTwo.Small.colour z80.1) z80.2 := word lab tri pass80
def z81 : ℕ × Shade := ((recBits% 11 0x72152090520208c0a81302203a2244084d04a0840c815021412804488810920c304510a11402684c88510818c290510a0118228310600a81280c), 2)
def d81_0 : Data := ⟨![[(4, 5), (8, 0), (5, 1), (6, 8), (3, 6)], [(7, 6), (1, 5), (4, 1), (5, 8), (6, 7)], [(2, 4), (7, 1), (8, 6), (0, 5), (3, 0)], [(6, 6), (1, 8), (8, 3), (2, 1), (5, 4)]], ![[[24], [288], [24, 288]], [], [[5], [136]], []]⟩
def k81_0 : Cache := ![(recBits% 11 0x6d25a3a3145e8b514a1d4368650aa1341e82aab554aa54c29652aa514728d518a2d45289510a1d43285328648c89582ac554a714c296528a494728c5147a0f31e232c648c81522a0530a50f41e4340670cc1942f05d0b81602b85607e0f81e83c06a0d0198320600bc1702d03a0700d8190260480800f),(recBits% 11 0x1b4968ad0518a2f45a8ad14a1b43285509a0f41a82aac556aa94c29652aa3946a8c510a1d43193322640ab9562a8534a614a29051ca31451e83c4780ca192320548a714c2943e0790f019c328640bc1742d0590b01582003f07c0f41e03606a0d0190310600bc1702d03a0700d81a03204c0900f),(recBits% 11 0x3692d0da0a3145e8ad0ea1b42e85509a0d415552a8530a5d4b28e51aa314528950ea14ca193324644c81582ac554a714d29852ca514928e5187a0f31e43c4780cb194324640a914e2985287b0f41e43c0680ce1983285d0b816c2d0590ac1541f83e07a0d41a03305e0b81681b03404c0880f),(recBits% 11 0xda3b436828c515a2943a86d0aa1342282aac556aa954aa8530a594a28e51aa2944a8850ea1942994326644ac1562aa538a694c29051ca30f31e43c4780cb194324640a814c2943e07b0f41e0340660ca1902f05d0b81682c8580ae1582003d0780d41a0320620c01782e05a0740d81a03204c0880f)]
theorem table81_0 : correct roots z81.1 d81_0 k81_0 = true := by decide +kernel
theorem single81_0 : fast roots z81.1 z81.2 d81_0 k81_0 1 = true := by decide +kernel
def q81_0 := quick z81.1 z81.2 d81_0 k81_0 2
theorem step81_0_0 : (pairRows.take 40).all q81_0 = true := by decide +kernel
theorem step81_0_1 : ((pairRows.drop 40).take 40).all q81_0 = true := by decide +kernel
theorem step81_0_2 : (((pairRows.drop 40).drop 40).take 40).all q81_0 = true := by decide +kernel
theorem step81_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q81_0 = true := by decide +kernel
theorem double81_0 : fast roots z81.1 z81.2 d81_0 k81_0 2 = true := by
  change pairRows.all q81_0 = true
  apply joinRows 40 step81_0_0
  apply joinRows 40 step81_0_1
  apply joinRows 40 step81_0_2
  exact step81_0_3
theorem checked81_0 : check roots z81.1 z81.2 d81_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table81_0 single81_0 double81_0
theorem pass81 : certify roots z81.1 z81.2 d81_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked81_0,Bool.and_self]
  · decide +kernel
theorem ready81 : ready (base roots) (OddTwo.Small.colour z81.1) z81.2 := word lab tri pass81
def z82 : ℕ × Shade := ((recBits% 11 0x721640a454864148190104205407702e0111221440845041422825008910920c410600a310a18429051096118190300520a01201602a0500700d), 1)
def d82_0 : Data := ⟨![[(6, 0), (1, 7), (7, 6), (2, 3), (5, 4)], [(3, 4), (8, 0), (0, 3), (5, 6), (2, 8)], [(1, 5), (6, 8), (8, 3), (7, 4), (4, 0)], [(5, 5), (4, 3), (3, 0), (8, 2), (7, 8)]], ![[[68], [3, 68], [68, 136]], [[40], [257], [40, 129]], [[18], [258], [80, 258]], [[24], [40]]]⟩
def k82_0 : Cache := ![(recBits% 11 0xda3b456828c516a2b45286d0ca1542684507a0d415562ab550a614aa9451ca3545289510a18ca193324558aa94e29a530a494828e518798f21e23c0658ca192320540a714c2943e07b0f41e43c0680ca1902f05d0b81682c0570ac1542003e07a0f01b0340640c41802f05c0b40e81b03204c0900f),(recBits% 11 0x6d25a2b4145e8b514a1d43686508a0aab155aaa552a5d4b295528a3946a8c516a2944a8850a650c9992322640ab9562aa538a694c296528a494828c5147a0f21e23c0650c91522985287c0f61e83c8660ca1902e85c0b61682c8580ac0fc1f03d06c0d4198310600b80e01a03204c0800f),(recBits% 11 0x6d25a3b436828c517a2b4528750ba1342282aac554aa55429852ca554a28e518a2d43a8650a64cc91902b0558aa14e29a530a494828e3cc790f11e0330658ca1902a4540a714c2943d87a0f21e0338660ca1902e85c0ae1582a84007e0f81e83606a0cc1883005e0b81681d03806c0d01902604808810),(recBits% 11 0xda4b456868c516a2b4528750ca1742a83d06a0aaad54aa852ca554a28d518a2d4528850ca14ca193324640ac1572ac554aa14e29852ca514929051ca30f41e63c8658c915229c5307c0f01a0338660c81742e05a0b21602b8550800fc1e83606a0c81883005c0b40e81c0360680c8130240440800f)]
theorem table82_0 : correct roots z82.1 d82_0 k82_0 = true := by decide +kernel
theorem single82_0 : fast roots z82.1 z82.2 d82_0 k82_0 1 = true := by decide +kernel
def q82_0 := quick z82.1 z82.2 d82_0 k82_0 2
theorem step82_0_0 : (pairRows.take 40).all q82_0 = true := by decide +kernel
theorem step82_0_1 : ((pairRows.drop 40).take 40).all q82_0 = true := by decide +kernel
theorem step82_0_2 : (((pairRows.drop 40).drop 40).take 40).all q82_0 = true := by decide +kernel
theorem step82_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q82_0 = true := by decide +kernel
theorem double82_0 : fast roots z82.1 z82.2 d82_0 k82_0 2 = true := by
  change pairRows.all q82_0 = true
  apply joinRows 40 step82_0_0
  apply joinRows 40 step82_0_1
  apply joinRows 40 step82_0_2
  exact step82_0_3
theorem checked82_0 : check roots z82.1 z82.2 d82_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table82_0 single82_0 double82_0
theorem pass82 : certify roots z82.1 z82.2 d82_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked82_0,Bool.and_self]
  · decide +kernel
theorem ready82 : ready (base roots) (OddTwo.Small.colour z82.1) z82.2 := word lab tri pass82
def z83 : ℕ × Shade := ((recBits% 11 0x1c8590720521a4104e0540980ce09c022242281502141214424841071862844d0840c4184288500900c0158260480580a80d), 0)
def d83_0 : Data := ⟨![[(2, 5), (7, 6), (5, 7), (1, 3), (8, 2)], [(7, 1), (8, 5), (0, 7), (6, 6), (4, 4)], [(8, 1), (4, 5), (5, 6), (3, 7), (6, 4)], [(2, 7), (1, 5), (5, 3), (7, 8), (6, 1)]], ![[[132], [258], [66, 132]], [[257]], [[24], [24, 257]], [[66], [48, 66], [66, 129]]]⟩
def k83_0 : Cache := ![(recBits% 11 0xda3b436828bd16a2b43285508a0f41a82aac556aa95429752ca394628a512a1d42993324644c81582ae558aa94e296528a494828e518a28f41e63c4780cb192320548a814c2943e07b0f41e0340660ca1782e05b0b41642c0570ac1542003f07c0f41b0340660c81883005e0b80e81c0360440800f),(recBits% 11 0x1b4968ed15a0a3145e8b514a1d43285508a0aaad552a9530a5d4b29551ca354628b512a2143192322640ac1562aa550a714b294524a31451e63c8788f019832c650c91902a4540a60f41e43c0670cc1943205d0b816c2c0560aa1001f83e07a0d81a8340660c81883005a0740d0190260480800f),(recBits% 11 0x6d25a3b434628bd16a2b43a86d0ba1141e832aa552aa14c29752ca554a28e51aa3145a8a512a2143a8650a64cc91902ae558aa95429852ca514828e518a28f41e63c0660c91902a4540a60f81e0340670cc1902f05d0b81642c0570aa1001f03d06c0d0198320620bc1681d0380680c8130240440800f),(recBits% 11 0xda4b47686d0518a2d4568750da1942a84d08a0f41a82aac554aa55429852ca554728c514a2543285326648c89902ae558aa94d29851ca31451e83c4780cc196324640a814c2943e07b0f41e43c0680ce1942e85c0b41642c0570ac1541f83e07a0d81a0320620c01782d03a0700d81a0260480880f)]
theorem table83_0 : correct roots z83.1 d83_0 k83_0 = true := by decide +kernel
theorem single83_0 : fast roots z83.1 z83.2 d83_0 k83_0 1 = true := by decide +kernel
def q83_0 := quick z83.1 z83.2 d83_0 k83_0 2
theorem step83_0_0 : (pairRows.take 40).all q83_0 = true := by decide +kernel
theorem step83_0_1 : ((pairRows.drop 40).take 40).all q83_0 = true := by decide +kernel
theorem step83_0_2 : (((pairRows.drop 40).drop 40).take 40).all q83_0 = true := by decide +kernel
theorem step83_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q83_0 = true := by decide +kernel
theorem double83_0 : fast roots z83.1 z83.2 d83_0 k83_0 2 = true := by
  change pairRows.all q83_0 = true
  apply joinRows 40 step83_0_0
  apply joinRows 40 step83_0_1
  apply joinRows 40 step83_0_2
  exact step83_0_3
theorem checked83_0 : check roots z83.1 z83.2 d83_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table83_0 single83_0 double83_0
theorem pass83 : certify roots z83.1 z83.2 d83_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked83_0,Bool.and_self]
  · decide +kernel
theorem ready83 : ready (base roots) (OddTwo.Small.colour z83.1) z83.2 := word lab tri pass83
def batch : Palette := [z80, z81, z82, z83]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready80
  · exact ready81
  · exact ready82
  · exact ready83
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B80

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B84
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z84 : ℕ × Shade := ((recBits% 11 0x721641c8148240c8082504204c07704e0510a20426829042042825008890a2124208310418228c430620c0148258320620a81281602a0500700d), 2)
def d84_0 : Data := ⟨![[(5, 5), (1, 1), (6, 0), (3, 7), (2, 3)], [(6, 8), (8, 4), (5, 7), (3, 0), (2, 1)], [(5, 1), (4, 6), (1, 3), (7, 4), (8, 0)], [(0, 3), (4, 1), (8, 6), (6, 4), (7, 0)]], ![[[66], [66, 260], [66, 288]], [[40], [20, 40], [40, 260]], [[288], [20, 288]], [[17], [80], [129]]]⟩
def k84_0 : Cache := ![(recBits% 11 0x368ed15a1a2f45a8ad0ea1b43285509a1141e83505554aa55429752ca554a28e51aa3144a8850ea14c999132055caa95429c528a494828c3d0798f21e2330650c91522a0538a60f81e83c8670cc1943205e0ba1702d0590b01582a83e07a0f01b0340640c41782e05a06c0d0190260480880f),(recBits% 11 0xda4b476828bd16a2943a86d0ca1542684507558aa954aa852ea594aa8e51aa3145a8a510a1d4328532864cc91912ae558aa94e29a52ca494828e5187a0f31e23c0660c91522a05287c0f41e43c0670cc1902f05d0b816c2c8570ac1541f03d0780d81a0320620bc1702d0380680c8130240440800f),(recBits% 11 0x6d1da1a2f45a8ad14a1b42e85508a0f41a82aac552aa14c29652aa514728b514a2543a8632864cc81582ae558aa95429c534a594a292520a394628a3d0798f219832c650c915229c5307c0f61e83c0680cc1902f05d0b41602b8550800fc1f03c06c0cc190310600bc1702d03a0700d81a03204c0900f),(recBits% 11 0x1b4968ed0d18a2f4568a50ea1b42e85509a1141955aaa552a5d4b295528a354628b514a2143994324560ab1552a8538a614b294524a39461e83cc790f019832c650c91902a4538a60f81ec3d0780d01983205e0ba1702d0580ae1001f83d0780d81a0330640c41802f05c0740e01b03404c09010)]
theorem table84_0 : correct roots z84.1 d84_0 k84_0 = true := by decide +kernel
theorem single84_0 : fast roots z84.1 z84.2 d84_0 k84_0 1 = true := by decide +kernel
def q84_0 := quick z84.1 z84.2 d84_0 k84_0 2
theorem step84_0_0 : (pairRows.take 40).all q84_0 = true := by decide +kernel
theorem step84_0_1 : ((pairRows.drop 40).take 40).all q84_0 = true := by decide +kernel
theorem step84_0_2 : (((pairRows.drop 40).drop 40).take 40).all q84_0 = true := by decide +kernel
theorem step84_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q84_0 = true := by decide +kernel
theorem double84_0 : fast roots z84.1 z84.2 d84_0 k84_0 2 = true := by
  change pairRows.all q84_0 = true
  apply joinRows 40 step84_0_0
  apply joinRows 40 step84_0_1
  apply joinRows 40 step84_0_2
  exact step84_0_3
theorem checked84_0 : check roots z84.1 z84.2 d84_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table84_0 single84_0 double84_0
theorem pass84 : certify roots z84.1 z84.2 d84_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked84_0,Bool.and_self]
  · decide +kernel
theorem ready84 : ready (base roots) (OddTwo.Small.colour z84.1) z84.2 := word lab tri pass84
def z85 : ℕ × Shade := ((recBits% 11 0x720d22a432064041282304205407704e0110a2042482d03205408504a011321442484105184288508a013018c250480880c81802602a0500700d), 3)
def d85_0 : Data := ⟨![[(7, 6), (6, 0), (2, 2), (4, 7), (3, 1)], [(0, 5), (2, 6), (8, 0), (7, 1), (5, 2)], [(6, 4), (8, 1), (5, 8), (3, 2), (4, 6)], [(7, 0), (5, 6), (8, 5), (6, 1), (1, 2)]], ![[[20]], [[33], [33, 132]], [[24], [48], [24, 258]], []]⟩
def k85_0 : Cache := ![(recBits% 11 0x1b4968ed15a1b414628ad14a1d4368650ba1542684507a0d41555aaa552a614ba9551ca354628b512a1d43194324640ac1572a8538a614a292520a28f41e43c4780ca192320548a814e2943d0790f01a03205e0b816c2d0570ac1541f83d0780d41a0320600bc1702d03a0700d01902604808810),(recBits% 11 0x6d1da1b414628bd14a1d43685d0aa13422832ac554aa55429852ca514728c516a2944a8750c650c9992322640ac1572ac550a714d29852ca514828e518798f21e23c0658ca192320540a60f81ec3d0790f01a0338640bc1742e05b0b215c2b04007e0f81b0350660c81883005e0b80e81c03604c09011),(recBits% 11 0xda4b476828c517a2d4528750da1942684505558aa954aa8530a5d4b29551ca3545a8a512a2143a8650a64cc91912b055caa94e29a530a594928e518798f1198324640a9150298528790f019c330650c81742e05b0b41602b8550800f81e83c06c0d0198320620bc1701d03806c0d0190240440800f),(recBits% 11 0x6d25a3b414628bd15a2943685d0aa1342283505558aad552a9530a5d4b29551aa3145a89510a1d43194324644c81582ac554aa14c296528a394628a3d0798f21e0330658ca1902a4540a70f81ec3d0790f01a0338660ca1742d85a0b215c2b0550800fc1e83c06a0d0198310600bc1702d03a0700d81a0320480880f)]
theorem table85_0 : correct roots z85.1 d85_0 k85_0 = true := by decide +kernel
theorem single85_0 : fast roots z85.1 z85.2 d85_0 k85_0 1 = true := by decide +kernel
def q85_0 := quick z85.1 z85.2 d85_0 k85_0 2
theorem step85_0_0 : (pairRows.take 40).all q85_0 = true := by decide +kernel
theorem step85_0_1 : ((pairRows.drop 40).take 40).all q85_0 = true := by decide +kernel
theorem step85_0_2 : (((pairRows.drop 40).drop 40).take 40).all q85_0 = true := by decide +kernel
theorem step85_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q85_0 = true := by decide +kernel
theorem double85_0 : fast roots z85.1 z85.2 d85_0 k85_0 2 = true := by
  change pairRows.all q85_0 = true
  apply joinRows 40 step85_0_0
  apply joinRows 40 step85_0_1
  apply joinRows 40 step85_0_2
  exact step85_0_3
theorem checked85_0 : check roots z85.1 z85.2 d85_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table85_0 single85_0 double85_0
theorem pass85 : certify roots z85.1 z85.2 d85_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked85_0,Bool.and_self]
  · decide +kernel
theorem ready85 : ready (base roots) (OddTwo.Small.colour z85.1) z85.2 := word lab tri pass85
def z86 : ℕ × Shade := ((recBits% 11 0xe41a454869048290104204c0880c88910a124228410520840850c8910820c410600a3134264428840c418025049090118228310600a812817), 1)
def d86_0 : Data := ⟨![[(6, 6), (7, 3), (5, 7), (1, 8), (2, 2)], [(8, 8), (5, 2), (4, 3), (2, 5), (7, 4)], [(6, 2), (8, 6), (3, 0), (4, 4), (0, 7)], [(1, 2), (6, 3), (5, 4), (7, 8), (8, 0)]], ![[[132], [80, 132]], [[288]], [[9], [17], [257]], [[258], [40, 258]]]⟩
def k86_0 : Cache := ![(recBits% 11 0xda4b47686d0517a2d4568a50ea1942a84d08a0f41a82aac556aa94ba9451ca3145289510a1d42994324644ab9562aa538a614b292520a39461e83cc788f0198324640a91502943e07b0f41e43c0670cc1943205e0b61682c8580ae1581f83e0780d81a0330640c01782e05a06c0d0190260440800f),(recBits% 11 0x6d25a2a3145a8ad0ea1b42e84507a0caad552a9550a594aa94518a2d4528850ea1942994326644ab1552a8538a694c296528a494728c5147a0f31e0330658ca1522a05287c0f21e0340650c81782e85b0b41642c0560aa1001e83c06a0d0198320620c01782d03a06c0d0130240440800f),(recBits% 11 0x6d25a3b456828c517a2d4528750da1942a83d05558aad5429752ca554a28e51aa3145a8a510a1d43285328648c89582ac554a714d29852ca414728c3d0790f11e0330658c91902a0538a614a1f03c8780d01943205c0b61682b8550800fc1e83c06c0cc1903005c0700d81a0320480800f),(recBits% 11 0x6d1da1b4145e8b515a2943686508a0d415562aa552aa14c29652aa514728c516a2543a8650a650c91902b055caa14e29a530a494828e5147a0f31e23c0660c91902a4540a50f81ec3d0790f019c330650c81782e85c0b61642c0570ac1542003f07c0f01b0350660c41802f05c0740d81a03204808810)]
theorem table86_0 : correct roots z86.1 d86_0 k86_0 = true := by decide +kernel
theorem single86_0 : fast roots z86.1 z86.2 d86_0 k86_0 1 = true := by decide +kernel
def q86_0 := quick z86.1 z86.2 d86_0 k86_0 2
theorem step86_0_0 : (pairRows.take 40).all q86_0 = true := by decide +kernel
theorem step86_0_1 : ((pairRows.drop 40).take 40).all q86_0 = true := by decide +kernel
theorem step86_0_2 : (((pairRows.drop 40).drop 40).take 40).all q86_0 = true := by decide +kernel
theorem step86_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q86_0 = true := by decide +kernel
theorem double86_0 : fast roots z86.1 z86.2 d86_0 k86_0 2 = true := by
  change pairRows.all q86_0 = true
  apply joinRows 40 step86_0_0
  apply joinRows 40 step86_0_1
  apply joinRows 40 step86_0_2
  exact step86_0_3
theorem checked86_0 : check roots z86.1 z86.2 d86_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table86_0 single86_0 double86_0
theorem pass86 : certify roots z86.1 z86.2 d86_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked86_0,Bool.and_self]
  · decide +kernel
theorem ready86 : ready (base roots) (OddTwo.Small.colour z86.1) z86.2 := word lab tri pass86
def z87 : ℕ × Shade := ((recBits% 11 0x390e9152090304a08c044448450520940c810a0113212414820c11802885089a132260430610a41402504608a0c01482804c0941200f), 2)
def d87_0 : Data := ⟨![[(6, 4), (3, 8), (7, 7), (8, 3), (5, 1)], [(6, 6), (8, 4), (1, 5), (7, 3), (4, 7)], [(1, 1), (6, 7), (3, 0), (5, 5), (2, 3)], [(7, 1), (5, 8), (2, 4), (8, 7), (4, 0)]], ![[[136], [48, 136], [136, 257]], [[18], [130], [18, 65]], [[10], [12]], []]⟩
def k87_0 : Cache := ![(recBits% 11 0x6d15a1b414628b515a2943a8650ba1541e83505558aad4c29752aa514728d516a2944a8850ca14c9992322560ab95629c534a614b29251ca30f21e23c0658ca1902a0538a60f81ec3d0780d019c330650c81782e85c0b61642c0570ac1541f83e0780d81a0320620c01681d03806c0d0190260480880f),(recBits% 11 0x3692d1da2b414628bd16a1d43685509a1141e82aac554aa14c29652aa514728b512a1942993324644ac1572ac554a714d296524a39461e43c4780cc196328648a915029c5287b0f41e43c0670ca1902e85a0b015c2b04007e0f81e83c06c0cc1903005e0b81681d03806c0d0190260480800f),(recBits% 11 0x3692d15a1b4145e8b515a2943a86d0ba1342283d06558aad54aa852ea594aa9451ca354628b512a1d4328532864cc91572ac550a714d298520a39451e43c4780cc192320548a714c2943e07b0f21e0330650c81782e85c0b61642c0570ac1541f83d06a0cc1883005a0700d01902604808810),(recBits% 11 0xda4b456828c515a2943285d0aa1341e832ac556aa54c29752aa3946a8c516a254428750c64cc91912b055caa14e29a530a594a292520a394628a3cc790f019832c650c81522a05287b0f41e43c0670ca1902e85b0b41602b8560aa1001f83d06c0d41a0330640c41782e05a0700d0190260480880f)]
theorem table87_0 : correct roots z87.1 d87_0 k87_0 = true := by decide +kernel
theorem single87_0 : fast roots z87.1 z87.2 d87_0 k87_0 1 = true := by decide +kernel
def q87_0 := quick z87.1 z87.2 d87_0 k87_0 2
theorem step87_0_0 : (pairRows.take 40).all q87_0 = true := by decide +kernel
theorem step87_0_1 : ((pairRows.drop 40).take 40).all q87_0 = true := by decide +kernel
theorem step87_0_2 : (((pairRows.drop 40).drop 40).take 40).all q87_0 = true := by decide +kernel
theorem step87_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q87_0 = true := by decide +kernel
theorem double87_0 : fast roots z87.1 z87.2 d87_0 k87_0 2 = true := by
  change pairRows.all q87_0 = true
  apply joinRows 40 step87_0_0
  apply joinRows 40 step87_0_1
  apply joinRows 40 step87_0_2
  exact step87_0_3
theorem checked87_0 : check roots z87.1 z87.2 d87_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table87_0 single87_0 double87_0
theorem pass87 : certify roots z87.1 z87.2 d87_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked87_0,Bool.and_self]
  · decide +kernel
theorem ready87 : ready (base roots) (OddTwo.Small.colour z87.1) z87.2 := word lab tri pass87
def batch : Palette := [z84, z85, z86, z87]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready84
  · exact ready85
  · exact ready86
  · exact ready87
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B84

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B88
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z88 : ℕ × Shade := ((recBits% 11 0xe40a4720a0941182102a0440680ae09c0b804248450520728444084906208304510a010a210310610a4140248480620c0150290500940b00c), 4)
def d88_0 : Data := ⟨![[(2, 2), (5, 6), (6, 0), (1, 8), (4, 7)], [(6, 6), (5, 1), (2, 8), (8, 3), (7, 2)], [(5, 8), (7, 5), (1, 6), (6, 3), (8, 0)], [(8, 2), (0, 7), (4, 8), (7, 3), (3, 1)]], ![[[48], [66], [24, 66]], [[68], [132], [33, 132]], [[258], [33, 258]], [[9], [129], [9, 18]]]⟩
def k88_0 : Cache := ![(recBits% 11 0x3692d1da2b4145e8b515a1d43285d0aa1342283d05558aad54aa8530a5d4b28e518a2d4528950ea1942993322640ac1572aa538a5949290518a28f31e4330658ca1902a4540a714a1ec3d0780ce1983285c0b61682c0560aa1001f83e07a0d0198320620c01782e03a0700d81a0260440800f),(recBits% 11 0x6d25a2b414628ad14a1d43285d0aa1341e832ab554aa55429752aa354628b514a214328532864cc91912b055ca694c296524a414728c3cc790f019832c650c815229c5287c0f61e83c8680ce1943205e0b816c2d0590b015c2b0550800f41e03606a0d0198320600bc1702d03a0700d0190260480880f),(recBits% 11 0xda3b456868bd16a2b45286d0aa1141a82aab554aa14c297528a3946a8a512a2143994324644c81582ac554aa14e296528a494728a3d0798f21e2330658ca15229c5307c0f61e43c0680ce1983205e0b61682c0570ac1542003e07a0f01b0350660c81883005e0b81681d03806c0d0190260480800f),(recBits% 11 0xda4b4768ad0d18a2f45a8750da1942e84d08a0eaa954aa8530a594aa9451ca3145a8a512a14ca193322640ab9562aa550a714d29852ca494828e5147a0f31e232c650c91902a4538a50f61e43c0680ce1943205e0b61682c8580aa0f81e83c06a0d01903005e0740e01b0320480880f)]
theorem table88_0 : correct roots z88.1 d88_0 k88_0 = true := by decide +kernel
theorem single88_0 : fast roots z88.1 z88.2 d88_0 k88_0 1 = true := by decide +kernel
def q88_0 := quick z88.1 z88.2 d88_0 k88_0 2
theorem step88_0_0 : (pairRows.take 40).all q88_0 = true := by decide +kernel
theorem step88_0_1 : ((pairRows.drop 40).take 40).all q88_0 = true := by decide +kernel
theorem step88_0_2 : (((pairRows.drop 40).drop 40).take 40).all q88_0 = true := by decide +kernel
theorem step88_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q88_0 = true := by decide +kernel
theorem double88_0 : fast roots z88.1 z88.2 d88_0 k88_0 2 = true := by
  change pairRows.all q88_0 = true
  apply joinRows 40 step88_0_0
  apply joinRows 40 step88_0_1
  apply joinRows 40 step88_0_2
  exact step88_0_3
theorem checked88_0 : check roots z88.1 z88.2 d88_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table88_0 single88_0 double88_0
theorem pass88 : certify roots z88.1 z88.2 d88_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked88_0,Bool.and_self]
  · decide +kernel
theorem ready88 : ready (base roots) (OddTwo.Small.colour z88.1) z88.2 := word lab tri pass88
def z89 : ℕ × Shade := ((recBits% 11 0xe42c8348a9041282304204405808e0909210412821032054085008990a212420608c0140264438620c2180250460880c41802b04a0500700d), 0)
def d89_0 : Data := ⟨![[(5, 5), (6, 2), (8, 4), (4, 8), (3, 6)], [(7, 1), (6, 6), (8, 8), (0, 4), (4, 2)], [(5, 7), (8, 2), (7, 8), (2, 6), (3, 4)], [(2, 4), (7, 2), (6, 3), (1, 5), (5, 6)]], ![[], [[80], [33, 80], [80, 257]], [[260], [10, 260]], [[130], [132], [48, 132]]]⟩
def k89_0 : Cache := ![(recBits% 11 0x1b4968ed0d18a2f4568a50ea1b42e85509a1141a82aab554aa55429852ea594aa8e51aa3145a8a512a2143a8650a650c91902b0558aa14e29a530a514929051ca28f41e43c4658ca1922a4538a60f41e43c0680cc1943205e0b61682c8570ac0fc1f03d0780d0198320600bc1681d03806c0d0190240440800f),(recBits% 11 0x1b4968ed0da0a3145e8ad14a1d43685d09a0d415562ab554aa54c29752ca554728d518a2d44a8750c64cc91582ae550a714d298528a494728a3cc790f11e0330658ca1922a4530a50f61e83c8780ce198328640b816c2d0570ac1542003f07c0f41e03606a0cc1902f05c0b40e81b03404c0880f),(recBits% 11 0x6d25a3b454628b50ea1b43285509a1141e82aab552aa14c295528a3946a8b514a254428632864cc9191320560aa95429c534a614b292520a394628a3d0798f21e232c650c91522a05307b0f41e4340660ca1902e85c0b61682c8580ae1582a83e07a0f01a8330640c01782d03a06c0d0190260440800f),(recBits% 11 0x368ed15a1b414628bd16a2b43a8650ba1542684506a0aab155aaa550a614b28e514a254428750a650c9991320560ab95529c52ca5149290518a28f31e23c0658ca192320540a714c2943e07b0f41e43c0680ce1983285e0b816c2c8570ac1542003f07a0d81a0330640c41802f05a0740e01b0340440800f)]
theorem table89_0 : correct roots z89.1 d89_0 k89_0 = true := by decide +kernel
theorem single89_0 : fast roots z89.1 z89.2 d89_0 k89_0 1 = true := by decide +kernel
def q89_0 := quick z89.1 z89.2 d89_0 k89_0 2
theorem step89_0_0 : (pairRows.take 40).all q89_0 = true := by decide +kernel
theorem step89_0_1 : ((pairRows.drop 40).take 40).all q89_0 = true := by decide +kernel
theorem step89_0_2 : (((pairRows.drop 40).drop 40).take 40).all q89_0 = true := by decide +kernel
theorem step89_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q89_0 = true := by decide +kernel
theorem double89_0 : fast roots z89.1 z89.2 d89_0 k89_0 2 = true := by
  change pairRows.all q89_0 = true
  apply joinRows 40 step89_0_0
  apply joinRows 40 step89_0_1
  apply joinRows 40 step89_0_2
  exact step89_0_3
theorem checked89_0 : check roots z89.1 z89.2 d89_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table89_0 single89_0 double89_0
theorem pass89 : certify roots z89.1 z89.2 d89_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked89_0,Bool.and_self]
  · decide +kernel
theorem ready89 : ready (base roots) (OddTwo.Small.colour z89.1) z89.2 := word lab tri pass89
def z90 : ℕ × Shade := ((recBits% 11 0xe41c8120a40412813011c138170088108a0a412818a1141220428838c214226c430850c4180290510a0120228320620a81482804a0900b014), 1)
def d90_0 : Data := ⟨![[(0, 7), (7, 8), (8, 6), (2, 3), (5, 0)], [(4, 8), (3, 4), (1, 5), (6, 3), (7, 0)], [(8, 8), (5, 3), (4, 0), (7, 5), (6, 2)], [(3, 8), (2, 0), (1, 3), (6, 5), (8, 7)]], ![[[33], [33, 132]], [[24], [66]], [[288], [17, 288], [80, 288]], [[10], [5, 10]]]⟩
def k90_0 : Cache := ![(recBits% 11 0xda3b436828c515a2943a86d0ba1542684506558aad552a8530a594a28e51aa2944a8850e650c9991320560ab1552a8538a694c296528a494828e3cc790f11e032c650c91902a05307c0f61e83c8780d01983285e0ba1702d85a0b21602b8560800f41e03606a0d01983105e0b80e81b03404808810),(recBits% 11 0x1b4968ed0da0a3145e8b514a1d43685d0aa1342283d06a0aaad552a852ea594aa9451aa2d4528850ea14ca192322560ab1552a8538a514928e5187a0f31e4330658ca1902a4540a714c2943e07b0d019c330650bc1742d8590b015c2b04007e0f81e03606a0c81882f05a0740e01a0320480800f),(recBits% 11 0x1b4968a8c517a2d45686d0ca1742684507a0cab1552a9550a594aa9451ca3145a8a512a1d43285326644c81572ac554aa14d29852ca514828e5187a0f31e032c650c81522a0538a50f81e43c0680ce1943205e0ba16c2d0580ac1542003f07c0f41e03606a0d0198320620c01782d03a06c0d0190260480800f),(recBits% 11 0x6d15a1b4145e8b514a1b42e85508a0f41a82aac556aa954a9852ea594a28e51aa2d45289510a1d43285328648c89902b0558aa14e296528a494728c3d0798f21e23c0660cb194324548a814e2985287c0f41e4338660c81782e85b0b41642c0570ac1542003f07c0d4198310600b80e81b03204c0900f)]
theorem table90_0 : correct roots z90.1 d90_0 k90_0 = true := by decide +kernel
theorem single90_0 : fast roots z90.1 z90.2 d90_0 k90_0 1 = true := by decide +kernel
def q90_0 := quick z90.1 z90.2 d90_0 k90_0 2
theorem step90_0_0 : (pairRows.take 40).all q90_0 = true := by decide +kernel
theorem step90_0_1 : ((pairRows.drop 40).take 40).all q90_0 = true := by decide +kernel
theorem step90_0_2 : (((pairRows.drop 40).drop 40).take 40).all q90_0 = true := by decide +kernel
theorem step90_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q90_0 = true := by decide +kernel
theorem double90_0 : fast roots z90.1 z90.2 d90_0 k90_0 2 = true := by
  change pairRows.all q90_0 = true
  apply joinRows 40 step90_0_0
  apply joinRows 40 step90_0_1
  apply joinRows 40 step90_0_2
  exact step90_0_3
theorem checked90_0 : check roots z90.1 z90.2 d90_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table90_0 single90_0 double90_0
theorem pass90 : certify roots z90.1 z90.2 d90_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked90_0,Bool.and_self]
  · decide +kernel
theorem ready90 : ready (base roots) (OddTwo.Small.colour z90.1) z90.2 := word lab tri pass90
def z91 : ℕ × Shade := ((recBits% 11 0x720521a4120a40c11816e0511a124148250420640a508a010a21241882904184304600a2134260438620c214c248460640c4180260480540a00c), 6)
def d91_0 : Data := ⟨![[(6, 4), (7, 5), (5, 3), (4, 0), (3, 1)], [(1, 4), (5, 0), (2, 1), (4, 3), (8, 7)], [(6, 1), (1, 3), (8, 4), (7, 0), (0, 2)], [(6, 8), (7, 3), (5, 1), (3, 2), (8, 5)]], ![[[40], [80], [40, 80]], [[48], [3, 48], [48, 132]], [[3], [257], [3, 132]], [[136]]]⟩
def k91_0 : Cache := ![(recBits% 11 0x6d25a3b436828c517a2d4568a50ea1b43285d0aa1341e83505556aa95429852ea594728d518a2944a8850ea14ca1922b0558aa94e29a530a594929051ca30f41e23c0658c91522a0530a50f41e43c0680cc1943205e0b816c2d0590ae1581f83e07a0f01a0330640c01782d03a0700d0190240440800f),(recBits% 11 0x6d1da2b4145e8ad14a1b43285d08a0f415562ab554aa55429852ea5546a8c516a254428750ca14ca192322640ac1572a8538a694c296520a394628a3c8780cc196328548a814e2943e07a0f21e0340650c81782e05b0b215c2b03f07a0f01b0350680c41802f05c0b40e81a03204c09010),(recBits% 11 0x1b4968ed0da0a2f4568a50ea1b42a83505558aa954aa8530a554a28e518a2943a8650a650c9992322560ab15529c534a614828e5187a0f31e43c4780cc196324640a814e2985287c0f61e83c8780d019c330650c81742e05a0b01582a84007e0f81e83c06c0d01903005e0b81681c03606409011),(recBits% 11 0x1b47686d0516a2b45286d0ca1742283d06a0aab15529852ea594a28e51aa3145289510a1d42993324644ac1572ac554a714d29852ca494828e5187a0f31e23c0660c91902a4540a60f81e83c8780d019c330650bc1702d85a0b21602b8560aa1001f03d0780d81a0330640bc1702d03a0700d8190260480800f)]
theorem table91_0 : correct roots z91.1 d91_0 k91_0 = true := by decide +kernel
theorem single91_0 : fast roots z91.1 z91.2 d91_0 k91_0 1 = true := by decide +kernel
def q91_0 := quick z91.1 z91.2 d91_0 k91_0 2
theorem step91_0_0 : (pairRows.take 40).all q91_0 = true := by decide +kernel
theorem step91_0_1 : ((pairRows.drop 40).take 40).all q91_0 = true := by decide +kernel
theorem step91_0_2 : (((pairRows.drop 40).drop 40).take 40).all q91_0 = true := by decide +kernel
theorem step91_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q91_0 = true := by decide +kernel
theorem double91_0 : fast roots z91.1 z91.2 d91_0 k91_0 2 = true := by
  change pairRows.all q91_0 = true
  apply joinRows 40 step91_0_0
  apply joinRows 40 step91_0_1
  apply joinRows 40 step91_0_2
  exact step91_0_3
theorem checked91_0 : check roots z91.1 z91.2 d91_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table91_0 single91_0 double91_0
theorem pass91 : certify roots z91.1 z91.2 d91_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked91_0,Bool.and_self]
  · decide +kernel
theorem ready91 : ready (base roots) (OddTwo.Small.colour z91.1) z91.2 := word lab tri pass91
def batch : Palette := [z88, z89, z90, z91]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready88
  · exact ready89
  · exact ready90
  · exact ready91
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B88

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B92
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z92 : ℕ × Shade := ((recBits% 11 0x72152090320204c0680ae0510a20424845052082825008911020c308608a214026c4308510814425049090118220320620c01502904e0500680c), 0)
def d92_0 : Data := ⟨![[(5, 4), (2, 3), (8, 7), (1, 1), (6, 8)], [(4, 8), (0, 2), (3, 4), (7, 7), (5, 1)], [(6, 6), (7, 1), (3, 2), (8, 8), (1, 4)], [(6, 7), (7, 8), (8, 5), (2, 4), (4, 1)]], ![[[288]], [[9], [33]], [[10], [258], [132, 258]], [[68]]]⟩
def k92_0 : Cache := ![(recBits% 11 0x6d25a3a3145e8a50ea1742a84d08a0d415562ab554aa14c29752ca514728c516a2944a8850ea1942993324640ab9562a8530a594a29051ca30f41e63c8788cc196328648a91502983e07b0f41e43c0680ce1983205e0b61682c8580ae1582a84007e0f01b0340660c81802f05c0b40e81b03204c0880f),(recBits% 11 0x1b4768ad0da0a3145e8b515a2943a86d0ca1542684507a0aab154aa8530a594aa9451ca3145a8a512a1d42994326648c89582ae558aa95429c534a614b294524a41451e63c8788cb192320538a50f81ec3c8680ce1982f05c0b61642c0570800f41e03606a0cc190310600700d8190260480880f),(recBits% 11 0x3692d15a1b414628b515a2942e85509a0f419562ab550a614ba9651aa3145289510a1d42994326648c89582ae558aa94d29852ca414728c3d0798f21e2330658c91902a4540a714c2943e07b0f21e0340670ca1902e85c0b61682c8580ae1582a84007e0f41e0350660c41702d03a0700d8190240440800f),(recBits% 11 0x6d25a3b436828c515a2943a86d0ba1542684506a0aab155aaa550a614b29451ca3545289510a1d42993324644ac15529c534a614b29251ca30f31e43c4780cc196324640a915029c5307b0f41e43c0660ca1902e85c0b61602b0550800f81e83606a0d0198320620c01782d0360680c8130240440800f)]
theorem table92_0 : correct roots z92.1 d92_0 k92_0 = true := by decide +kernel
theorem single92_0 : fast roots z92.1 z92.2 d92_0 k92_0 1 = true := by decide +kernel
def q92_0 := quick z92.1 z92.2 d92_0 k92_0 2
theorem step92_0_0 : (pairRows.take 40).all q92_0 = true := by decide +kernel
theorem step92_0_1 : ((pairRows.drop 40).take 40).all q92_0 = true := by decide +kernel
theorem step92_0_2 : (((pairRows.drop 40).drop 40).take 40).all q92_0 = true := by decide +kernel
theorem step92_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q92_0 = true := by decide +kernel
theorem double92_0 : fast roots z92.1 z92.2 d92_0 k92_0 2 = true := by
  change pairRows.all q92_0 = true
  apply joinRows 40 step92_0_0
  apply joinRows 40 step92_0_1
  apply joinRows 40 step92_0_2
  exact step92_0_3
theorem checked92_0 : check roots z92.1 z92.2 d92_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table92_0 single92_0 double92_0
theorem pass92 : certify roots z92.1 z92.2 d92_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked92_0,Bool.and_self]
  · decide +kernel
theorem ready92 : ready (base roots) (OddTwo.Small.colour z92.1) z92.2 := word lab tri pass92
def z93 : ℕ × Shade := ((recBits% 11 0x390b20e40a4320e08c10815025c122244284505a06408508a0112222418829041843045009a130214420630a0128228290500980b80c), 6)
def d93_0 : Data := ⟨![[(5, 2), (6, 8), (2, 7), (8, 4), (4, 0)], [(2, 4), (7, 3), (3, 5), (6, 1), (5, 7)], [(7, 0), (1, 2), (4, 3), (3, 7), (8, 1)], [(7, 1), (6, 3), (1, 7), (5, 0), (8, 5)]], ![[[288], [12, 288], [20, 288]], [[40], [40, 132], [40, 260]], [[10], [10, 257]], [[66], [66, 129]]]⟩
def k93_0 : Cache := ![(recBits% 11 0x1b4968a8c515a2943a8650ba1541e83505558aad552a9550a614ba9551ca354628a512a2143a8650a64cc91902b055caa14d298528a494828a3cc790f119832c650c91522a0538a60f61e83c0670ca1902e05b0b41602b85607e0f41e03606a0d0198320620bc1702d03a0700c8130240440800f),(recBits% 11 0xda3b45686d0518a2f45a8750da1942e85509a1141e83505558aad5429852ea594728d518a2944a8850a650c89902b0558aa94e29852ca514728c514798f21e23c0648c815029c5287c0f61e43c0680cc1942f05d0b816c2c8580ae1582a84007e0f41b0350640c41802e03a0700d81a0260440800f),(recBits% 11 0x6d1da2b436828bd15a294368650aa1141e832ac554aa54c29752ca3946a8c512a2143a8632864cc89902b055cab1552a8538a694c29251ca31451e83cc788f0194324640a91502985287c0f21e0338650c81782e85a0b21602a84007c0f41b0320620bc1702d03a0700d81a0320480880f),(recBits% 11 0x6d15a1b4145e8b514a1b42e85507a0d415562ab554aa54c29752ca554728d516a2143a86326648c81582ae558aa14e294524a41451e83c8788f0198328648a914e2943e07b0f41e43c0680ce1983285e0ba16c2d0590b015c2b0550800f81e83c06c0d4190310600bc1702d03a0700d81a03204c09010)]
theorem table93_0 : correct roots z93.1 d93_0 k93_0 = true := by decide +kernel
theorem single93_0 : fast roots z93.1 z93.2 d93_0 k93_0 1 = true := by decide +kernel
def q93_0 := quick z93.1 z93.2 d93_0 k93_0 2
theorem step93_0_0 : (pairRows.take 40).all q93_0 = true := by decide +kernel
theorem step93_0_1 : ((pairRows.drop 40).take 40).all q93_0 = true := by decide +kernel
theorem step93_0_2 : (((pairRows.drop 40).drop 40).take 40).all q93_0 = true := by decide +kernel
theorem step93_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q93_0 = true := by decide +kernel
theorem double93_0 : fast roots z93.1 z93.2 d93_0 k93_0 2 = true := by
  change pairRows.all q93_0 = true
  apply joinRows 40 step93_0_0
  apply joinRows 40 step93_0_1
  apply joinRows 40 step93_0_2
  exact step93_0_3
theorem checked93_0 : check roots z93.1 z93.2 d93_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table93_0 single93_0 double93_0
theorem pass93 : certify roots z93.1 z93.2 d93_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked93_0,Bool.and_self]
  · decide +kernel
theorem ready93 : ready (base roots) (OddTwo.Small.colour z93.1) z93.2 := word lab tri pass93
def z94 : ℕ × Shade := ((recBits% 11 0x72052290520209c0a81301510a204228290420628450089111212410610c118028c4c89810c21430852096114220300540a4140260480580a814), 2)
def d94_0 : Data := ⟨![[(6, 7), (2, 0), (8, 3), (1, 1), (7, 6)], [(7, 8), (1, 4), (6, 3), (8, 0), (5, 1)], [(3, 6), (5, 4), (8, 7), (6, 8), (4, 0)], [(4, 6), (0, 8), (3, 0), (2, 5), (7, 7)]], ![[[68], [258], [5, 258]], [], [[40], [48], [48, 68]], [[5], [9], [9, 48]]]⟩
def k94_0 : Cache := ![(recBits% 11 0xda4b47686d0518a2f45285d0aa1342283505556aa55429752ca514628b514a2143a8650a650c999232255cab14e29852ca494728c3d0798f21e2330658ca192320540a714c2943e07b0f41e43c0680ce1983205e0b816c2d0590b01582a84007c0f01b0340660c41802f05c0b40e81c03604c0880f),(recBits% 11 0x1b45686d0518a2d4568750ca1542683d06a0aab155aa9530a5d4b29551ca3546289510a1cca193322640ac1572aa550a714d294520a31451e63c8788f0196328648a814e2985287c0f61e83c8780d019c330640bc1742e0590b01582a83f07c0f41e03606a0d0190310600bc1702d03a0700d81a03204c0880f),(recBits% 11 0x1b4968ed0518a2b4528750da1742684506a0aab155aaa552a614ba9652aa514728d518a2d45289510a1d42992322640ac1562aa538a614b294524a394628a3cc780cc1942a4540a70f61e83c8670cc1902e05b0b41602b8560aa1001f83e07a0d81a8330620c01782e03a0700d0190240440800f),(recBits% 11 0x1b4968ad0da0a3145a8a50ea1b43285d09a1141e82aab552aa14b295528a3145a8a510a1d42994324644ac1562aa538a694c296528a494828e514798f21e2330658c81522a05387c0f61e4340660ca1782e85c0b21602b84007a0f01a8330640c41681b03204c0900f)]
theorem table94_0 : correct roots z94.1 d94_0 k94_0 = true := by decide +kernel
theorem single94_0 : fast roots z94.1 z94.2 d94_0 k94_0 1 = true := by decide +kernel
def q94_0 := quick z94.1 z94.2 d94_0 k94_0 2
theorem step94_0_0 : (pairRows.take 40).all q94_0 = true := by decide +kernel
theorem step94_0_1 : ((pairRows.drop 40).take 40).all q94_0 = true := by decide +kernel
theorem step94_0_2 : (((pairRows.drop 40).drop 40).take 40).all q94_0 = true := by decide +kernel
theorem step94_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q94_0 = true := by decide +kernel
theorem double94_0 : fast roots z94.1 z94.2 d94_0 k94_0 2 = true := by
  change pairRows.all q94_0 = true
  apply joinRows 40 step94_0_0
  apply joinRows 40 step94_0_1
  apply joinRows 40 step94_0_2
  exact step94_0_3
theorem checked94_0 : check roots z94.1 z94.2 d94_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table94_0 single94_0 double94_0
theorem pass94 : certify roots z94.1 z94.2 d94_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked94_0,Bool.and_self]
  · decide +kernel
theorem ready94 : ready (base roots) (OddTwo.Small.colour z94.1) z94.2 := word lab tri pass94
def z95 : ℕ × Shade := ((recBits% 11 0x721640a4120a40c808250260440770488910a20424845059422825008990a210418828c218228c42851094114220310600a41302402c0540a00c), 7)
def d95_0 : Data := ⟨![[(5, 3), (1, 6), (2, 1), (6, 0), (7, 2)], [(6, 2), (7, 3), (4, 1), (8, 6), (2, 5)], [(7, 1), (3, 4), (5, 5), (8, 0), (4, 8)], [(5, 1), (3, 6), (8, 2), (0, 4), (6, 3)]], ![[[132]], [[20], [132], [20, 258]], [[24], [40], [40, 129]], [[33], [65], [12, 33]]]⟩
def k95_0 : Cache := ![(recBits% 11 0x1b4968ed15a1a3145e8ad14a1d43686509a1141e83505556aa954aa852ea5146a8c514a1d43285328648c89902b0554aa14e298528a494728a3d0798f219832c650c915029c5307c0f41e43c0670ca1902f05d0b81682c8580ae1582003f07a0d41a0320620c01782e05a0740e01a03204c0900f),(recBits% 11 0x1b4968ad0da0a2d4568a50ea1942a84d07a0d415562ab554aa14b29451ca354628a512a2143a8532864cc89572ac554a694c296524a39461e83c4780cc196328648c81522a0538a60f81ec3c8780ce1942f05d0b61682c8580aa0fc1f03c06c0d41a0330600bc1702d03806c0d0190260480800f),(recBits% 11 0xda4b436828c516a2943a8650ba1541e83505558aad5529852ea594aa8d518a2d44a8750c64cc919132055cab1552a8538a694b294524a414728c514798f11e032c640a91502985287a0f019c330650c81742e05a0b015c2b0550800fc1f03c06c0d41a0320620c01681d03806c0d01902604808810),(recBits% 11 0x6d25a3b434628ad14a1b42e85509a0d415562ab554aa14c29752ca514728d518a2d4528950ea1942993324644c81572ac554aa14d29852ca514728a3d0798f219832c650a914c1f03d87a0f01a0338650c81782e05b0b415c2b05507e0f81e03606a0c81882f05a0740d81a03204c08810)]
theorem table95_0 : correct roots z95.1 d95_0 k95_0 = true := by decide +kernel
theorem single95_0 : fast roots z95.1 z95.2 d95_0 k95_0 1 = true := by decide +kernel
def q95_0 := quick z95.1 z95.2 d95_0 k95_0 2
theorem step95_0_0 : (pairRows.take 40).all q95_0 = true := by decide +kernel
theorem step95_0_1 : ((pairRows.drop 40).take 40).all q95_0 = true := by decide +kernel
theorem step95_0_2 : (((pairRows.drop 40).drop 40).take 40).all q95_0 = true := by decide +kernel
theorem step95_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q95_0 = true := by decide +kernel
theorem double95_0 : fast roots z95.1 z95.2 d95_0 k95_0 2 = true := by
  change pairRows.all q95_0 = true
  apply joinRows 40 step95_0_0
  apply joinRows 40 step95_0_1
  apply joinRows 40 step95_0_2
  exact step95_0_3
theorem checked95_0 : check roots z95.1 z95.2 d95_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table95_0 single95_0 double95_0
theorem pass95 : certify roots z95.1 z95.2 d95_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked95_0,Bool.and_self]
  · decide +kernel
theorem ready95 : ready (base roots) (OddTwo.Small.colour z95.1) z95.2 := word lab tri pass95
def batch : Palette := [z92, z93, z94, z95]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready92
  · exact ready93
  · exact ready94
  · exact ready95
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B92
