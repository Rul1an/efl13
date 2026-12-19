module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongNeedY7
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY7.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev roots := BankY7.roots
theorem lab : Stripe3.Listed (base roots) roots := BankY7.lab
theorem tri : ∀ M ∈ base roots, M.card = 3 := BankY7.tri

def backs : List ℕ := [3582863703552528,3582863450911248,3582863135351568,3582862882710288,3582863118328848,3582862610097168,3582862848849168,3582862593258768,3582863636383248,3582862376125968,3582863366903568,3582862359287568,3582863703552513,3582863450911233,3582863135351553,3582862882710273,3582863118328833,3582862610097153,3582862848849153,3582862593258753,3582863636383233,3582862376125953,3582863366903553,3582862359287553]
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
def w0 : ℕ := (recBits% 11 0x7415408650c60540981101d2124148088105a0540860c9090a20c41482092120224430850a4128248460880a8140260320600a80c)
def w1 : ℕ := (recBits% 11 0x3a0aa0d408670260340448688505209410815021823004889092021442483890116218428840a41402504608a0a8140260320600a80c)
def w2 : ℕ := (recBits% 11 0x1d055020540980b01189311482885102073026009112124042c831041c62484808910c214420520941242404608a0a8140260320600a80c)
def w3 : ℕ := (recBits% 11 0x1d05a0740542a810c20540580890520221416819021822424808510920c41482092120224438530941242404608a0a8140260320600a80c)
def w4 : ℕ := (recBits% 11 0x740e80a8102e03405808c492124148088104a0640a60491121214424841071c624848890114224430840a41442504808c0a8128240320600a80c)
def w5 : ℕ := (recBits% 11 0xe80a835021943186102603a4248290111221416819021832404288490620a4104908a112220428840a41402504608a0a8140260320600a80c)
def w6 : ℕ := (recBits% 11 0x1a830ca18c3081502203b126209011122141282103205408604c0120216418718921142244408610a1442804a0921182202a04a0900a80c)
def w7 : ℕ := (recBits% 11 0x1d05a02a0d408650c61840b80c90920a40440825039822464288410620a4104988a112220430850a0128248460880a8128240320600a80c)
def w8 : ℕ := (recBits% 11 0xe82a835021943181701a02c0448490520221440825039802464288490820c4144909112022844885108140250460880a8140260320600a80c)
def w9 : ℕ := (recBits% 11 0x1d05502194318150260440580890520220414825039823024889092021641882093112218428840a41402504608a0a8140260320600a80c)
def w10 : ℕ := (recBits% 11 0x1d0750a19431815026044068089051020a40c814c11812444849010b20a410708e01242404488610a2102804a0920a8140260320600a80c)
def w11 : ℕ := (recBits% 11 0x741681a835021840980d011212404448851020b40a810c0121214424831052082484808a112220438520a21402504608a0a8140260320600a80c)
def w12 : ℕ := (recBits% 11 0x7405418650c61840a81301d212414808851020a40c810c09802444808510921041882892116218428840a41442504808a110148260320600a80c)
def w13 : ℕ := (recBits% 11 0xe81d0150aa04338150260440680a9011122141481cc11812424808590620a4104908910c210290510a0128248450880a8140260320600a80c)
def w14 : ℕ := (recBits% 11 0xe80a8302a02c046249052022244082904a0840e604c01222424808590620a38c49091114220430851081402504908c110148260320600a80c)
def w15 : ℕ := (recBits% 11 0x1d0350a1943181302203a42482901112204108190298130048890920216414700921222404508810c1442804a0921182202a04a0900c814)
def w16 : ℕ := (recBits% 11 0x3a074054186702203405624c452022244082904a0840e60c9010a210418829041242444808a112218290490901182202a04a0900c814)
def w17 : ℕ := (recBits% 11 0xe80a835021943181701a02c0448288d0520940c810c11802444849010920e24848890114214420520941242404608a0a8140260320600a80c)
def w18 : ℕ := (recBits% 11 0x1d03a02a0c3286102e032434448851020a410819029823004889090a212420838e0126224290510a0128248460880a8128240320600a80c)
def w19 : ℕ := (recBits% 11 0xe81a850ca18c0b80b0118824148088d0520640a810c11813004849010920e2484508910c210290500941242404608a0a8140260320600a80c)
def w20 : ℕ := (recBits% 11 0x1d05a06a1430815026044076269092022140a810c09222424808510920c4104908b10c214420520a21402484608a0a8140260320600a80c)
def w21 : ℕ := (recBits% 11 0xd418650c20540981101602312622c4121222442829042073046009010b20c414708e0126228430851081402504908c110148260320600a80c)
def w22 : ℕ := (recBits% 11 0x740d4286102e0340548088910a0a412821031802444849010a21041c4908a112218428840a4144248460880a8128240320600a80c)
def w23 : ℕ := (recBits% 11 0x3a0b4043286302a04c0880ec41212414808850520940a810c11222424808590620838470093112218428840a41402504608a0a8140260320600a80c)
def w24 : ℕ := (recBits% 11 0x3a0740542a810ca18c3081502603a42446825032054086009090b20a41049091114218420500941242404608a0a8140260320600a80c)
def w25 : ℕ := (recBits% 11 0x1a850c20540981101d89a414448810520640a60491121214420829041c23804908b10c214420520a21402504908c110148260320600a80c)
def w26 : ℕ := (recBits% 11 0x1d0350a1840b80b011202224428810520940e608c0923212418829041242444808a10c210290500941242404608a0a8140260320600a80c)
def w30 : ℕ := (recBits% 11 0x740e80a830ca18c0a81101d21a224428810520640a6089010a2124208290412022c430851081482504908c110148260320600a80c)
def w31 : ℕ := (recBits% 11 0x1d0150619c0a81301a022424808851020940e608c01222424288490820a4104908b10c214420520a21402504608a0a8140260320600a80c)
def w32 : ℕ := (recBits% 11 0x740e80a855021840b80d0158924144682904a0840c810c1181242480849071242404508610a210290510a0128248450880a8140260320600a80c)
def w33 : ℕ := (recBits% 11 0x3a02194318610260440562490d112204148250420640a608c0120214424838e11222404588610a210290510941202302a04a0900c80c)
def entry (i : ℕ) : ℕ := if i < 34 then (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then w0 else w1) else (if i < 3 then w2 else w3)) else (if i < 6 then (if i < 5 then w4 else w5) else (if i < 7 then w6 else w7))) else (if i < 12 then (if i < 10 then (if i < 9 then w8 else w9) else (if i < 11 then w10 else w11)) else (if i < 14 then (if i < 13 then w12 else w13) else (if i < 15 then w14 else (if i < 16 then w15 else w16))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then w17 else w18) else (if i < 20 then w19 else w20)) else (if i < 23 then (if i < 22 then w21 else w22) else (if i < 24 then w23 else w24))) else (if i < 29 then (if i < 27 then (if i < 26 then w25 else w26) else (if i < 28 then 0 else 0)) else (if i < 31 then (if i < 30 then 0 else w30) else (if i < 32 then w31 else (if i < 33 then w32 else w33)))))) else 0
def keys : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,177,178,180,181,182,184,185,186,187,188,189,190,191,192,193,195,197,198,199,200,201,204,205,206,207,208,209,210,211,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,231,232,233,234,235,236,237,238,239,242,243,245,247,249,251,252,253,260,263,264,266,267,268,269,270,274,275,276,277,279,281,287,288,289,290,292,293,294,296,297,298,299,300,302,303,304,305,306,308,310,311,312,313,318,319,326,327,331,333,336,337,338,339,340,341,342,343,344,346,347,348,349,350,351,352,354,356,357,358,359,360,368,374,376,377,386,392,393,395,397,399,401,405,407,408,411,412,413,415,420,423,427,433,434,443,444,445,449,451,454,456,460,475,478,482,484,485,488,489,492,494,496,504,505,506,508,513,518,519,529,530,531,532,560,576,582,583,600,601,602,604,605,606,607,608,609,610,611,612,614,615,616,617,619,622,624,626,627,720,721,724,729,744,748,751,752,755,768,769,770,771,772,806]
def keyMask : ℕ := 0x400000001f00099100021300000000000000000000000d4bdff70000c100010000001e00c2170153344800114a38060890b9a2ab04034101f5fdff28c0c3d7df7782bc7d903aacff9fffcff3ebff76ffffcfffffffffffffffffffffffffffffffffffffff
def wordMask : ℕ := 0x3c7ffffff
def part0 : List ℕ := [0,1,2,3,4,5,6,7]
def part1 : List ℕ := [8,9,10,11,12,13,14,15]
def part2 : List ℕ := [16,17,18,19,20,21,22,23]
def part3 : List ℕ := [24,25,26,30,31,32,33]
def ids : List ℕ := ((part0 ++ part1) ++ (part2 ++ part3))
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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY7.Words
