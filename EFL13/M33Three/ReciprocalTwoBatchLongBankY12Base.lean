module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongNeedY12
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY12.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev roots := BankY12.roots
theorem lab : Stripe3.Listed (base roots) roots := BankY12.lab
theorem tri : ∀ M ∈ base roots, M.card = 3 := BankY12.tri

def backs : List ℕ := [3582863703552528,3582859676037648,3582863687762448,3582859658281488,3582859644457488,3582863668040208,3582859626701328,3582863652250128,3582863703552513,3582859676037633,3582863687762433,3582859658281473,3582859644457473,3582863668040193,3582859626701313,3582863652250113]
theorem pos : 0 < backs.length := by decide
def code (k : ℕ) := backs.get ⟨k % backs.length,Nat.mod_lt _ pos⟩
theorem stableAll : backs.all (Slim.stable roots) = true := by decide +kernel
theorem code_ok (k : ℕ) : img (code k) 8191 = 8191 ∧ img (code k) 511 = 511 ∧
    moveEdgeOK roots roots (code k) = true := by
  have h : Slim.stable roots (code k) = true :=
    List.all_eq_true.mp stableAll _ (List.get_mem backs _)
  simp only [Slim.stable,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
def back (k : ℕ) : Point ↪ Point := emb (code k) (code_ok k).1

def Sound (w : ℕ) : Prop :=
  Works firstNine (base roots) (colour w) ∧ ∃ P, LongBranches (base roots) (colour w) 0 P
def w0 : ℕ := (recBits% 11 0x7095409432820540981101dc0a0b40c8109112124044c8510920a410618921222404508610a1482804908c114220320620a8140260320600a80c)
def w1 : ℕ := (recBits% 11 0x384b08d4281701a02c04700985052072444848990920a410618921142244408610a14828850094124230440600a8140260320600a80c)
def w2 : ℕ := (recBits% 11 0x384b08d429410260440680b011c0b80414821031222424488891021041c610c012422c428530941242404608a0c81802a04a0900c814)
def w3 : ℕ := (recBits% 11 0x384251c0a81101a02c04702e0130a0b40c81090112214424838c01242444808910c14c25049090118228320600a8128240320600a80c)
def w4 : ℕ := (recBits% 11 0xe13a835020540880ce09c02604128210320540848890920224424838c21202284488810c214290510a0128248460880c81802a04a0900a80c)
def w5 : ℕ := (recBits% 11 0xd4194702a04c06808e09c0260412815021212404408510921041c608c01242444808a10c2142904b08c114220320620a8140260320600a80c)
def w6 : ℕ := (recBits% 11 0xe11c2150aa04a1815026033827028290420640a810911212404408590518024848890112220438520941242404608a0c81802a04a0900c80c)
def w7 : ℕ := (recBits% 11 0x709d42a812865040a8130220340570082904a0640848489111220428829041843044909011221c2804b08c114220320620a8140260320600a80c)
def w8 : ℕ := (recBits% 11 0x6a0ca194102a04c0880d015c13814c0825039232244448810a20c4106109011614c2504908c114220320620a8140260320600a80c)
def w9 : ℕ := (recBits% 11 0x1a83502514a181301dc026141481902a0424448490112216418828c21242404508911014828850094124230440600a8140260320600a80c)
def w10 : ℕ := (recBits% 11 0x3842a154181701a023827009853020940c81491912222440829041802484508911021c2984a08c114220320620a8140260320600a80c)
def w11 : ℕ := (recBits% 11 0x6a0ca294302e03405808e05c02604128190212224248089111214420830c21802404508911021c290510a0128248320600a8128240320600a80c)
def w12 : ℕ := (recBits% 11 0xe12c23842a140a813016023827029853020a40c81090910214424841071802484588610a21029050092118228320620a8140260320600a80c)
def w13 : ℕ := (recBits% 11 0xe12c212865040a81301a02c04704e053020b40a81090912214424841071862404488610814828850094118228320620a8140260320600a80c)
def w14 : ℕ := (recBits% 11 0xe12c23842a140980d015c13814c29810520724244c85109210418820c112022c428840a41402504908c114220320620a8140260320600a80c)
def w15 : ℕ := (recBits% 11 0x384ea0ca294302a02c04702e010520940c8150212224248089111216418820c01242444808a11021c2904a092120230450640c0148260320600a80c)
def w16 : ℕ := (recBits% 11 0x1c21506a04a1815026044064c49853020940c810901122224408510920e3004988a110218428840a4118228320600a8128240320600a80c)
def w17 : ℕ := (recBits% 11 0x709610a8128a50c0b80ce090520940e488901132144248410520830448890114220430851081482884a08c110190290500940c814)
def w18 : ℕ := (recBits% 11 0x384b08ca29432820540880ee0130a6041681902a0424644885109210418820c218024c4508910a210290510a0128230450640c0148260320600a80c)
def w19 : ℕ := (recBits% 11 0xe12c212865040b80d015c13814c6825032054084848810a20e3084988a112220430840a41442804a092114220320620a8140260320600a80c)
def w20 : ℕ := (recBits% 11 0x1c25506a040a81101dc0a624c29810320524044c85109210418820c21802404508910c214420520a2124230320600a8128240320600a80c)
def w21 : ℕ := (recBits% 11 0x384ea0d4094102a04c0880d01130a0a4128150212224248089110214418828c21802484889011221c2804b08c114220320620a8140260320600a80c)
def w22 : ℕ := (recBits% 11 0x1c2584708541a81026033824c282904a072444848810b20c410600921222284408610a21025049090118228320600a8128240320600a80c)
def w23 : ℕ := (recBits% 11 0x384ea0ca08150260440680ae09c0a0a41081902a042424808810a20e30c4909112021842052094124228440640c0148260320600a80c)
def w24 : ℕ := (recBits% 11 0xe12a872860540880d016022604148250420724448490112222424830c212022c430850a41442804a092118220320600a8128240320600a80c)
def w25 : ℕ := (recBits% 11 0x1c27506a04a081501a02c0470482502a042424488810a21241c608921222404588610814025049090118228320620a8140260320600a80c)
def w26 : ℕ := (recBits% 11 0x384b08e10a8528a50c0b80d011c020a412818911212404448810a21041460892112220438500941242404608a0c81802a04a0900c80c)
def w27 : ℕ := (recBits% 11 0x384aa154081301dc0b804c682904a0824448490113214418828c21242444588610814828850094124228440600a8140260320600a80c)
def w28 : ℕ := (recBits% 11 0x709611a8528e04c0680b011c0a0a40e4849011222244085906208304600921142242984a092120230450600a8140260320600a80c)
def w29 : ℕ := (recBits% 11 0x709611a835025040a81101dc138041681891121220424831052083044908a112220430850a41442804a092118220320600a8128240320600a80c)
def w30 : ℕ := (recBits% 11 0x1c2584250ca081301a02c04704e05c02604148250392122042c8290418224c4508610814825049090118228320620a8140260320600a80c)
def w31 : ℕ := (recBits% 11 0xe11c2150250c0a81302203382416819021222424808911121241c610c01262284488610a210290510a01242404608a0c81802a04a0900a80c)
def w32 : ℕ := (recBits% 11 0x7094a29432820540980b011c0b804c682904a0840c81090912222440851071842404588610a1482804908c114220320620a8140260320600a80c)
def w33 : ℕ := (recBits% 11 0x3842a0d409452865040b80d01130a0a412821032052464488510820c414820c21802484888910e14828850094124230320600a8128240320600a80c)
def w35 : ℕ := (recBits% 11 0x384ea15409410260440670482904a0640848890910216414618921222284408610a210288500941242404608a0c81802a04a0900c80c)
def w37 : ℕ := (recBits% 11 0xe10a8550650ca081502604407704e05c020a4128190212122442c8290418024c4488610a1482804a08c114220320620a8140260320600a80c)
def w38 : ℕ := (recBits% 11 0x384b085409452865040b80d01530a0a40c81502123224428849052083084808910e14c25049090118220320620a8140260320600a80c)
def w39 : ℕ := (recBits% 11 0x709543941026034044c29810520941081c911212404408510920a410608921222404588610a1482804a08c114220320620a8140260320600a80c)
def w44 : ℕ := (recBits% 11 0xe109452865040b80d015c13804c6829032054084848910a212420838c0126224428840a41442804a092118220320620a8140260320600a80c)
def w45 : ℕ := (recBits% 11 0x3506a04a181502203b8270098105209410819029222424808911121241861090116218428840a41442804a092118220320600a8128240320600a80c)
def w47 : ℕ := (recBits% 11 0xe10a8350205c0680b011c138170098d0520840c4808990a212418820c21802484888910e14825049090118228320600a8128240320600a80c)
def w48 : ℕ := (recBits% 11 0xe12c2150a04c0680ae05c026141481c901122224408510920c410610c012022c4308510814c25049090114220320620a8140260320600a80c)
def w49 : ℕ := (recBits% 11 0xe12c23506a04a081501a02c044c49853020940e48890912222440859062083044988a112220428840a41282404608a0c8180260320600a80c)
def w50 : ℕ := (recBits% 11 0xe10a8328a50ca081502203263414825042064084808910a2124188290418430049091116214290510a01242404608a0c81802a04a0900c80c)
def w51 : ℕ := (recBits% 11 0x1c25506a04a29432820540980ee0105a0640848c891112144188290418424c448851081482804a092120230450600a8140260320600a80c)
def w52 : ℕ := (recBits% 11 0x709611a812865040980d01602261416815021222424808911021441c610931142244408610a14828850094124230440600a8140260320600a80c)
def w53 : ℕ := (recBits% 11 0x709611c2150650ca081701a0226041281c919102144248310520830c4908a112220430850a41442504808c0c81802a0320600a80c)
def entry (i : ℕ) : ℕ := if i < 54 then (if i < 27 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then w0 else (if i < 2 then w1 else w2)) else (if i < 4 then w3 else (if i < 5 then w4 else w5))) else (if i < 9 then (if i < 7 then w6 else (if i < 8 then w7 else w8)) else (if i < 11 then (if i < 10 then w9 else w10) else (if i < 12 then w11 else w12)))) else (if i < 20 then (if i < 16 then (if i < 14 then w13 else (if i < 15 then w14 else w15)) else (if i < 18 then (if i < 17 then w16 else w17) else (if i < 19 then w18 else w19))) else (if i < 23 then (if i < 21 then w20 else (if i < 22 then w21 else w22)) else (if i < 25 then (if i < 24 then w23 else w24) else (if i < 26 then w25 else w26))))) else (if i < 40 then (if i < 33 then (if i < 30 then (if i < 28 then w27 else (if i < 29 then w28 else w29)) else (if i < 31 then w30 else (if i < 32 then w31 else w32))) else (if i < 36 then (if i < 34 then w33 else (if i < 35 then 0 else w35)) else (if i < 38 then (if i < 37 then 0 else w37) else (if i < 39 then w38 else w39)))) else (if i < 47 then (if i < 43 then (if i < 41 then 0 else (if i < 42 then 0 else 0)) else (if i < 45 then (if i < 44 then 0 else w44) else (if i < 46 then w45 else 0))) else (if i < 50 then (if i < 48 then w47 else (if i < 49 then w48 else w49)) else (if i < 52 then (if i < 51 then w50 else w51) else (if i < 53 then w52 else w53)))))) else 0
def keys : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,153,154,155,156,157,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,181,182,183,185,186,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,225,226,227,228,229,231,233,234,237,239,240,241,242,243,245,246,247,248,249,252,253,255,256,258,260,262,263,268,272,275,276,278,279,280,282,285,287,291,292,295,298,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,323,324,325,326,328,333,334,335,336,344,345,346,361,368,369,371,372,374,375,376,377,382,383,385,387,388,390,399,401,402,404,405,407,409,414,416,417,418,419,420,421,422,423,424,425,430,435,438,443,449,455,464,489,494,502,509,512,515,520,528,530,533,535,536,541,560,594,598,600,601,602,616,631,639,713,714,718,721,723,726,730,752,753,755,760,761,762,763,764,765,768,784,789,795,811,817,819,824,826,832,838,846,848,851]
def keyMask : ℕ := 0x94041050a0800082100013f0b0000044a4600000000000000000080800100074400000001000021a501092040420000010082084843ff42b6805ac3db02000701e178ffff0498a5d910d5b3efa6befffffffff6e3ffffbeffffffffffffffffffffffffffffffffffffff
def wordMask : ℕ := 0x3fb0ebffffffff
def part0 : List ℕ := [0,1,2,3,4,5,6,7]
def part1 : List ℕ := [8,9,10,11,12,13,14,15]
def part2 : List ℕ := [16,17,18,19,20,21,22,23]
def part3 : List ℕ := [24,25,26,27,28,29,30,31]
def part4 : List ℕ := [32,33,35,37,38,39,44,45]
def part5 : List ℕ := [47,48,49,50,51,52,53]
def ids : List ℕ := ((part0 ++ (part1 ++ part2)) ++ (part3 ++ (part4 ++ part5)))
def ink (k : ℕ) : ℕ := entry (k / backs.length)
def usable (k : ℕ) : Bool := keyMask.testBit k && wordMask.testBit (k / backs.length)
def Certified (ids : List ℕ) : Prop := ∀ i ∈ ids, Sound (entry i)

theorem join {a b : List ℕ} (u : Certified a) (v : Certified b) : Certified (a ++ b) := by
  intro i h
  exact (List.mem_append.mp h).elim (u _) (v _)

theorem hits : keys.all usable = true := by decide +kernel
theorem keyCoverage : Bundles.unionBits (fun n : ℕ => 2^n) keys = keyMask := by decide +kernel
theorem coverage : Bundles.unionBits (fun n : ℕ => 2^n) ids = wordMask := by decide +kernel

theorem exactKey {k : ℕ} (h : usable k = true) : k ∈ keys := by
  have bit : keyMask.testBit k = true := (Bool.and_eq_true_iff.mp h).1
  rw [← keyCoverage] at bit
  obtain ⟨i,hi,ok⟩ := Bundles.useBit bit
  change (2^i : ℕ).testBit k = true at ok
  rw [Nat.testBit_two_pow] at ok
  exact (of_decide_eq_true ok : i = k) ▸ hi

theorem lookup {k : ℕ} (h : usable k = true) : k / backs.length ∈ ids := by
  have bit : wordMask.testBit (k / backs.length) = true := (Bool.and_eq_true_iff.mp h).2
  rw [← coverage] at bit
  obtain ⟨i,hi,ok⟩ := Bundles.useBit bit
  change (2^i : ℕ).testBit (k / backs.length) = true at ok
  rw [Nat.testBit_two_pow] at ok
  exact (of_decide_eq_true ok : i = k / backs.length) ▸ hi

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY12.Words
