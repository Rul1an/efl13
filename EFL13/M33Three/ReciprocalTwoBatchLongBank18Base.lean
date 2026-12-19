module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongWords18Clean
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev roots := Pilot18.Words.roots
abbrev backs := Pilot18.Words.backs
abbrev code := Pilot18.Words.code
abbrev back := Pilot18.Words.back
abbrev Sound := Pilot18.Words.Sound

theorem lab : Stripe3.Listed (base roots) roots := Pilot18.Words.lab
theorem tri : ∀ M ∈ base roots, M.card = 3 := Pilot18.Words.tri
theorem code_ok (k : ℕ) : img (code k) 8191 = 8191 ∧ img (code k) 511 = 511 ∧
    moveEdgeOK roots roots (code k) = true := Pilot18.Words.code_ok k

def w0 : ℕ := (recBits% 11 0x1c83902915209252464822342482904a0640a810a0913214414820c31442844488810c210310610c01482884a090118188300500940c814)
def w1 : ℕ := (recBits% 11 0x390e9152192488910a204228410520840a5048911122042c831041843005088810c214420600a41442484808c0c81802a04a0900c814)
def w2 : ℕ := (recBits% 11 0x348a90d209252460738170088108a0b40c815021422264288410620a30c510a0114224440840c418429050092114220320520a012818)
def w3 : ℕ := (recBits% 11 0x348a90d2092703a0638270088508a10416818a0112222424841071823005008610a210318520a21402504908a0c81802a04a0900c814)
def w4 : ℕ := (recBits% 11 0x390691521a4124a48a2244284905a0640a810a1113212420828c11802844508911021c318520a21402404608a0c81802a04a0900c814)
def w5 : ℕ := (recBits% 11 0xe42a4548607b8270088509a0840c8150214022444488109210418618a01142244408610a188308600a21402504908a0c81802a04a0900c814)
def w6 : ℕ := (recBits% 11 0x1c854824949144488509a0a410814a091221442484106208304600a1116218318520a21402404608a0c81802a04a0900c814)
abbrev w7 := Pilot18.Words.w7
def w8 : ℕ := (recBits% 11 0x1c8590720520925245112214268250420640850c8910a210418829041843005188a112220428610a21402504908c0c81802a04a0900c814)
def w9 : ℕ := (recBits% 11 0xe41c8148649222442881092114148210314222244085109210418828c114022c4308510818c290510a0128248460880c81802a04a0900c814)
abbrev w10 := Pilot18.Words.w10
def w11 : ℕ := (recBits% 11 0x72052192703a06c0c44684908a104148250314228250089110216418828c214428450089110218420620c21442804a0901141902804a0900c814)
def w12 : ℕ := (recBits% 11 0x390e91521a4124a48a2042484508209410819029402244288410518428c4408610a210308510a0128248460880c81802a04a0900c814)
abbrev w13 := Pilot18.Words.w13
def w14 : ℕ := (recBits% 11 0x39072052181d035c138144084d031422244448810921041c608a311422043085108188308600a4144240460880c81802a04a0900c814)
def w15 : ℕ := (recBits% 11 0x390e9049192088910a1242284104206408508891102144248410718028c4508610a188308600a41442504808a110190290500940c814)
def w16 : ℕ := (recBits% 11 0x72152092324110a13410819021422804488890a212420838c01442845008b10c18c290510a01242404608a0c81802a04a0900c814)
abbrev w17 := Pilot18.Words.w17
def w18 : ℕ := (recBits% 11 0x1c8548648c9044488510212422829042052804488810a212420830c11442844508610a210318520a21402504908c1101902804a0900c814)
abbrev w19 := Pilot18.Words.w19
def w20 : ℕ := (recBits% 11 0x7215219232411021242284105a052864488490820c414608a311422043085108188308600a4144240460880c81802a04a0900c814)
abbrev w21 := Pilot18.Words.w21
def w22 : ℕ := (recBits% 11 0x39069049244488509a0a410818a11402244448590620a410618a111422444086108188308600a21402404608a0c81802a04a0900c814)
abbrev w23 := Pilot18.Words.w23
def w24 : ℕ := (recBits% 11 0x6915219232420740d818e051122144084d0520840c5008910921041c6108810c210318520a21402504908a0c81802a04a0900c814)
def w25 : ℕ := (recBits% 11 0x1c8590291c919208810921141681902a042825008910a212420828c01442845008a11021c308520a21402504908c0c81802a04a0900c814)
def w26 : ℕ := (recBits% 11 0x1c8548648c90704e05c0223410814a0113214420830c1140228448870c4184300520a2124240460880c81802a04a0900c814)
def w27 : ℕ := (recBits% 11 0x721522a4324d1122144084908a0840a50088910216418608a01142244408610818c290510a01242404608a0c81802a04a0900c814)
def w28 : ℕ := (recBits% 11 0x1a4124a0740d818e05c022244284d0520840a5048911122042c830c0142228448870c4184300520a2124240460880c81802a04a0900c814)
abbrev w29 := Pilot18.Words.w29
def w30 : ℕ := (recBits% 11 0x1c8148a90d20923241112204248450520941081ca0940226428841061822804588610a210318520a21402504908c110190290500940c814)
def w31 : ℕ := (recBits% 11 0x1c859072049292303dc0b8044488109a0a412818a09122224408410620a28c45089110218420620c21482804a08a110190290500940c814)
def w32 : ℕ := (recBits% 11 0x39069152192488910a2042284105a064085088990820c414820c11802804508910a18c290510a01282404608a0c81802a04a0900c814)
def w33 : ℕ := (recBits% 11 0x1c8148e4922244288109211412821031422224408510920a304600a21422284408610a210308530941242404608a0c81802a04a0900c814)
def w34 : ℕ := (recBits% 11 0x39072052092688d0921142082904a064085048911121641882904184304600a2140228430850c418429050090118190290500940c814)
def w35 : ℕ := (recBits% 11 0xe41a454869049292288910a114208290420640a810a1140224424841071823005188810c210300530941242404608a0c81802a04a0900c814)
def w36 : ℕ := (recBits% 11 0x390691521a4124a48a224428490420728444c8490820a304600a01142204308510818c290510a0128248460880c81802a04a0900c814)
abbrev w37 := Pilot18.Words.w37
def w38 : ℕ := (recBits% 11 0x39024949181d031c0b8044488510212416814a1140226420831051822804508911021c318520a21402504908c0c81802a04a0900c814)
def w39 : ℕ := (recBits% 11 0x39069152181d03606382446849082094108190294128044888910216418820c31442804508910a210310610c01482884a090118188300500940c814)
def w40 : ℕ := (recBits% 11 0x720d22a4348248c9044488509a0a41282103140224428841051842844408610a18c290510a0128248460880c81802a04a0900c814)
def w41 : ℕ := (recBits% 11 0x69049292324207b817008850920840c81502142226418820c01462284408610a188308600a41442484808a0c81802a04a0900c814)
def w42 : ℕ := (recBits% 11 0x721640a4324911a11420821031402244448810a21241c618a011422043085108188308600a41442484808a0c81802a04a0900c814)
abbrev w44 := Pilot18.Words.w44
def w45 : ℕ := (recBits% 11 0x1c8348207b8244684908a10412821032042825008990a212420831051862885088810a188308600a41442504808c0c81802a04a0900c814)
def w46 : ℕ := (recBits% 11 0x1c8524a48c0f70288109a0a41081902943222440851062082885008a112220430620c21482804808a110190290500940c814)
def w48 : ℕ := (recBits% 11 0x39072052192688d09211420821032042864448810a212420830c2182300510a1112220428600a41282404608a0c81802a04a0900c814)
def w50 : ℕ := (recBits% 11 0x721640a4548648c9044084908a10416818a01122144248410718428c4408610a188308600a41442484808a0c81802a04a0900c814)
def w52 : ℕ := (recBits% 11 0x1c8748a90c9192088109211420825042052825008910a21041c610a11142244408610a188308600a4144240460880c81802a04a0900c814)
def w53 : ℕ := (recBits% 11 0x721640a4124a48a21424821039412264288490820c410600a311422043085108188308600a21402504908c0c81802a04a0900c814)
def w54 : ℕ := (recBits% 11 0x39029152181ee051122042682904a0628644888910214418820c21462244408610a210310610c01482884a0901141902804a0900c814)
def w55 : ℕ := (recBits% 11 0x1a4548649c0e81b031c02224408490520940e50c89111220428829041822884488810c214310610c01482884a090118188300500940c814)
def w56 : ℕ := (recBits% 11 0x1c859072049292103dc022342484504a0840a5048990a2104188290418628445089110218428620c21442804a08c1101902804a0900c814)
def w57 : ℕ := (recBits% 11 0x1c8590291c9292324110a1142082904a072824488510820c414820c31442844488810c210310610c01482884808c0c81802a04a0900c814)
def w62 : ℕ := (recBits% 11 0x1c8590290c93444885102114208210394128044888910214424831041802885088a110214318520941242404608a0c81802a04a0900c814)
def w63 : ℕ := (recBits% 11 0xe42c839029152092524607a22426825042064085008910a21241882904182288508a0114220430620c21482804a08a110188300500940c814)
def w64 : ℕ := (recBits% 11 0x720522a4348207b8144488508a104148250420628250089110214418828c21442804408610a210318520a21402504908c110190290500940c814)
def w65 : ℕ := (recBits% 11 0x1c8348a90d2092503d112214248450820840c5008990a212418820c21802804488810a18c288500941242404608a0c81802a04a0900c814)
def entry (i : ℕ) : ℕ := if i < 66 then (if i < 33 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then w0 else w1) else (if i < 3 then w2 else w3)) else (if i < 6 then (if i < 5 then w4 else w5) else (if i < 7 then w6 else w7))) else (if i < 12 then (if i < 10 then (if i < 9 then w8 else w9) else (if i < 11 then w10 else w11)) else (if i < 14 then (if i < 13 then w12 else w13) else (if i < 15 then w14 else w15)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then w16 else w17) else (if i < 19 then w18 else w19)) else (if i < 22 then (if i < 21 then w20 else w21) else (if i < 23 then w22 else w23))) else (if i < 28 then (if i < 26 then (if i < 25 then w24 else w25) else (if i < 27 then w26 else w27)) else (if i < 30 then (if i < 29 then w28 else w29) else (if i < 31 then w30 else (if i < 32 then w31 else w32)))))) else (if i < 49 then (if i < 41 then (if i < 37 then (if i < 35 then (if i < 34 then w33 else w34) else (if i < 36 then w35 else w36)) else (if i < 39 then (if i < 38 then w37 else w38) else (if i < 40 then w39 else w40))) else (if i < 45 then (if i < 43 then (if i < 42 then w41 else w42) else (if i < 44 then 0 else w44)) else (if i < 47 then (if i < 46 then w45 else w46) else (if i < 48 then 0 else w48)))) else (if i < 57 then (if i < 53 then (if i < 51 then (if i < 50 then 0 else w50) else (if i < 52 then 0 else w52)) else (if i < 55 then (if i < 54 then w53 else w54) else (if i < 56 then w55 else w56))) else (if i < 61 then (if i < 59 then (if i < 58 then w57 else 0) else (if i < 60 then 0 else 0)) else (if i < 63 then (if i < 62 then 0 else w62) else (if i < 64 then w63 else (if i < 65 then w64 else w65))))))) else 0
def keys : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,289,292,293,294,295,297,299,300,302,303,305,306,307,308,309,311,312,313,314,315,317,318,322,323,325,326,327,328,329,330,331,333,334,335,336,338,339,341,343,344,345,346,347,349,350,351,352,353,354,355,356,359,360,361,363,364,366,367,368,369,370,371,372,376,377,381,384,386,387,388,389,390,391,392,393,394,395,396,397,399,401,403,404,406,407,408,409,416,417,426,427,431,432,433,435,436,438,439,441,444,445,449,451,452,454,455,456,458,459,464,466,467,468,469,472,473,474,480,481,484,485,489,491,492,503,507,510,511,513,530,533,535,538,539,545,555,556,576,578,582,600,611,626,634,638,639,644,648,649,660,666,672,674,689,744,745,752,754,759,764,765,771,773,783,789]
def wordMask : ℕ := 0x3c3f577ffffffffff
def saved : List ℕ := [7,10,13,17,19,21,23,29,37,44]
def part0 : List ℕ := [0,1,2,3,4,5,6,8]
def part1 : List ℕ := [9,11,12,14,15,16,18,20]
def part2 : List ℕ := [22,24,25,26,27,28,30,31]
def part3 : List ℕ := [32,33,34,35,36,38,39,40]
def part4 : List ℕ := [41,42,45,46,48,50,52,53]
def part5 : List ℕ := [54,55,56,57,62,63,64,65]
def ids : List ℕ := saved ++ part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5
def ink (k : ℕ) : ℕ := entry (k / backs.length)
def usable (k : ℕ) : Bool := wordMask.testBit (k / backs.length)
def Certified (ids : List ℕ) : Prop := ∀ i ∈ ids, Sound (entry i)

theorem join {a b : List ℕ} (u : Certified a) (v : Certified b) : Certified (a ++ b) := by
  intro i h
  exact (List.mem_append.mp h).elim (u _) (v _)

theorem hits : keys.all usable = true := by decide +kernel
theorem maskBound : wordMask < 2^66 := by decide +kernel
theorem coverage : (List.range 66).all
    (fun i => !wordMask.testBit i || ids.contains i) = true := by decide +kernel

theorem lookup {k : ℕ} (h : usable k = true) : k / backs.length ∈ ids := by
  let i := k / backs.length
  have bit : wordMask.testBit i = true := h
  have hi : i < 66 := by
    by_contra! high
    rw [Nat.testBit_lt_two_pow (maskBound.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) high))] at bit
    contradiction
  have hit := List.all_eq_true.mp coverage i (List.mem_range.mpr hi)
  change i ∈ ids
  simpa [bit,List.contains_iff_mem] using hit

theorem access (book : Certified ids) {k : ℕ} (hk : usable k = true) :
    firstNine.map (back k) = firstNine ∧ send (back k) (base roots) = base roots ∧
      Works firstNine (base roots) (colour (ink k)) ∧
      ∃ P, LongBranches (base roots) (colour (ink k)) 0 P := by
  obtain ⟨ok,P,ready⟩ := book _ (lookup hk)
  refine ⟨?_,moveEdgeOK_sound (code_ok k).1 (code_ok k).2.2,ok,P,ready⟩
  apply mask_injective
  rw [← img_mask (code k) _ (fun _ => rfl),firstMask,(code_ok k).2.1]

def paint (k m : ℕ) := col (ink k) (img (code k) m)
def quick (k : ℕ) (t : Rep) : Bool :=
  t.all fun m => decide (m < 8192) && paint k m != 0 &&
    t.all fun n => m == n || paint k m != paint k n

theorem quick_sound {k : ℕ} {t : Rep} (ok : quick k t = true) :
    Fits (fun e => colour (ink k) (e.map (back k))) 0 (base t) := by
  simp only [quick,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq] at ok
  have val (m : ℕ) (hm : m ∈ t) :
      colour (ink k) ((EFLMask.decode 13 m).map (back k)) = paint k m := by
    have low : mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n:=13) (ok m hm).1.1
    change col (ink k) (mask ((EFLMask.decode 13 m).map (back k))) =
      col (ink k) (img (code k) m)
    rw [← img_mask (code k) _ (fun _ => rfl),low]
  constructor
  · intro e he f hf eq
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    change colour (ink k) ((EFLMask.decode 13 m).map (back k)) =
      colour (ink k) ((EFLMask.decode 13 n).map (back k)) at eq
    rw [val m hm,val n hn] at eq
    exact congrArg (EFLMask.decode 13) (((ok m hm).2 n hn).resolve_right (fun ne => ne eq))
  intro e he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  change colour (ink k) ((EFLMask.decode 13 m).map (back k)) ≠ 0
  rw [val m hm]
  exact (ok m hm).1.2

theorem reused : Certified saved := by
  intro i hi
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Pilot18.Words.proof7
  · exact Pilot18.Words.proof10
  · exact Pilot18.Words.proof13
  · exact Pilot18.Words.proof17
  · exact Pilot18.Words.proof19
  · exact Pilot18.Words.proof21
  · exact Pilot18.Words.proof23
  · exact Pilot18.Words.proof29
  · exact Pilot18.Words.proof37
  · exact Pilot18.Words.proof44
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18.Words
