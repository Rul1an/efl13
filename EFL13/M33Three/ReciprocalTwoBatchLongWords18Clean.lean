module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalQuickLong
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
def roots : Rep := [224,259,292,328,400]
def keys : List ℕ := [88,95,122,158,165,207,212,231,256,263,282,349,354,444,533,538]
def backs : List ℕ := [0xcba9876543210,0xcba9867534210,0xcba9875642310,0xcba9857624310,0xcba9865732410,0xcba9856723410,0xcba9876543201,0xcba9867534201,0xcba9875642301,0xcba9857624301,0xcba9865732401,0xcba9856723401]
def first : Rep := [5,40,80,130]
def second : Rep := [6,48,65,136]
def w7 : ℕ := (recBits% 11 0x390691520923241112214268290420628644888910212420831051802844508911021c310610c01482884a08c1101902804a0900c814)
def w10 : ℕ := (recBits% 11 0x390a904934428450820b40c814a19122224408510920c300510a111422444086108188308600a41442504808a0c81802a04a0900c814)
def w13 : ℕ := (recBits% 11 0xe40a4324a4822244084908a1041481ca19122224248410620a410608a31142244408610a188308600a21402504908c1101902804a0900c814)
def w17 : ℕ := (recBits% 11 0x1c8548a90d2081ee05c0223424841052094108190294022642884106184304600a2140228428610a41442484808c1101902804a0900c814)
def w19 : ℕ := (recBits% 11 0x1c8148e4949192088910a1242082d03205408508a09402224408510820c308510a0114224428610a41442484808c1101902804a0900c814)
def w21 : ℕ := (recBits% 11 0x721640a454869049192088109211412821039432244208310418028c45089110214308520a21402504908c0c81802a04a0900c814)
def w23 : ℕ := (recBits% 11 0x390b20522a4348249a2244284904a0840e50889111216414608c01402284408610a210308520a21402404608a0c81802a04a0900c814)
def w29 : ℕ := (recBits% 11 0x1c8348a904934468450820840c5008911122042884905208304600a21422284408610a210310610c01482884a08c110190290500940c814)
def w37 : ℕ := (recBits% 11 0x1c8590291521a4124a48a2042284105209410814a1113212420831041823005188a110218308520a21402404608a0c81802a04a0900c814)
def w44 : ℕ := (recBits% 11 0xe4192703a063804448851021142082904a062844488890a212420838c2182300510a0114218428620c21482804808a110190290500940c814)
def palette : List (ℕ × ℕ) := [(7,w7),(10,w10),(13,w13),(17,w17),(19,w19),(21,w21),(23,w23),(29,w29),(37,w37),(44,w44)]
def ink (k : ℕ) : ℕ :=
  let i := k / backs.length
  if i == 7 then w7 else
  if i == 10 then w10 else
  if i == 13 then w13 else
  if i == 17 then w17 else
  if i == 19 then w19 else
  if i == 21 then w21 else
  if i == 23 then w23 else
  if i == 29 then w29 else
  if i == 37 then w37 else
  if i == 44 then w44 else
  0
theorem pos : 0 < backs.length := by decide
def code (k : ℕ) := backs.get ⟨k % backs.length,Nat.mod_lt _ pos⟩
def paint (k m : ℕ) := col (ink k) (img (code k) m)
def quick (k : ℕ) (t : Rep) : Bool :=
  t.all fun m => decide (m < 8192) && paint k m != 0 &&
    t.all fun n => m == n || paint k m != paint k n

theorem goodBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (OddFour.Cells.Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (OddFour.Cells.Pilot4.listedFast goodBase).2
theorem stableAll : backs.all (Slim.stable roots) = true := by decide +kernel
theorem code_ok (k : ℕ) : img (code k) 8191 = 8191 ∧ img (code k) 511 = 511 ∧
    moveEdgeOK roots roots (code k) = true := by
  have h : Slim.stable roots (code k) = true :=
    List.all_eq_true.mp stableAll _ (List.get_mem backs _)
  simp only [Slim.stable,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
def back (k : ℕ) : Point ↪ Point := emb (code k) (code_ok k).1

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

def Sound (w : ℕ) : Prop :=
  Works firstNine (base roots) (colour w) ∧ ∃ P, LongBranches (base roots) (colour w) 0 P

def e7 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d7 : Masks.Data := ⟨[(0,2),(0,7),(1,6),(1,8),(2,5),(3,8),(4,3),(5,4),(5,5),(5,6),(6,1),(6,2),(6,4),(7,1),(7,3),(7,7),(8,1),(8,4),(8,6),(8,7),(8,8)],24,6,0x1044900429020444a001885008320802016404312002840904300a084501024a10018045,[(2047,3071),(3063,2043),(3551,3823),(3839,3583),(3967,4031),(4031,3967),(4071,4059)],[195,240,771,3087,3132,3276,3852,4032]⟩
def v7 : Doubles.Fields := [(5,2022380),(6,2095074),(9,2080668),(10,2022355),(12,1961807),(17,2096812),(18,1961779),(20,1834411),(24,1539997),(33,1047636),(34,1539185),(40,2094174),(48,2021439),(65,1827320),(66,2073523),(68,1532909),(80,1041303),(129,1904508),(130,2039523),(132,991175),(136,1777115)]
theorem proof7 : Sound w7 := Quick.quick_sound (D := d7) (V := v7) (E := e7) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e10 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d10 : Masks.Data := ⟨[(0,7),(0,8),(1,1),(1,3),(2,4),(3,8),(4,3),(5,2),(5,3),(5,4),(6,2),(6,3),(6,5),(7,1),(7,5),(7,7),(8,2),(8,3),(8,5),(8,6),(8,7)],24,6,0x1811210460808450402308108053010300a1040d0028602080512104a040132080408a4,[(2015,3055),(3067,2039),(3583,3839),(3839,3583),(3967,4031),(4031,3967),(4071,4059)],[3,828,960,3132,3276,3312]⟩
def v10 : Doubles.Fields := [(5,2088936),(6,2030435),(9,1963668),(10,2096579),(12,1814479),(17,2030396),(18,1814451),(20,1572783),(24,1015710),(33,1813628),(34,1014898),(40,1571935),(48,2087995),(65,2089452),(66,1565683),(68,1008622),(80,2089885),(129,1515516),(130,2039761),(132,1906343),(136,1973087)]
theorem proof10 : Sound w10 := Quick.quick_sound (D := d10) (V := v10) (E := e10) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e13 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d13 : Masks.Data := ⟨[(0,2),(0,4),(1,5),(1,8),(2,8),(3,6),(4,4),(5,1),(5,3),(5,4),(6,1),(6,4),(6,5),(7,2),(7,3),(7,6),(8,3),(8,4),(8,6),(8,7),(8,8)],24,5,0x1908808003504421401306004108a102620045210082520100885088540,[(511,767),(767,511),(895,959),(959,895),(991,1007),(1007,991),(1015,1019)],[3,60,204,240,960]⟩
def v13 : Doubles.Fields := [(5,2095980),(6,2088930),(9,2014940),(10,2095955),(12,1963405),(17,2092984),(18,1802131),(20,2014895),(24,1572767),(33,1801308),(34,1571955),(40,1047623),(48,2087998),(65,1565692),(66,2007795),(68,1795023),(80,1041319),(129,991204),(130,1906097),(132,1515503),(136,2035675)]
theorem proof13 : Sound w13 := Quick.quick_sound (D := d13) (V := v13) (E := e13) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e17 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d17 : Masks.Data := ⟨[(0,7),(1,6),(2,3),(2,7),(3,6),(4,8),(5,1),(5,6),(5,8),(6,2),(6,6),(7,1),(7,2),(8,1),(8,2),(8,3),(8,5),(8,6)],24,8,0x9448004035011118004461009062010b1000904a004c21004066010d08009441010aa0004078003504008a88010107,[(49015,32699),(56319,59391),(57279,61311),(61167,56799),(61407,57327),(61431,57339),(63359,64447),(64895,65215),(65247,65007),(65467,65399)],[3,3120,3276,12492,49932,49968,61452]⟩
def v17 : Doubles.Fields := [(5,251826),(6,241137),(9,229354),(10,251821),(12,262115),(17,196574),(18,229337),(20,129857),(24,241103),(33,240702),(34,261693),(40,196143),(48,261654),(65,260606),(66,195069),(68,260307),(80,250271),(129,123756),(130,255988),(132,190451),(136,255695)]
theorem proof17 : Sound w17 := Quick.quick_sound (D := d17) (V := v17) (E := e17) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e19 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d19 : Masks.Data := ⟨[(0,6),(0,8),(1,4),(1,7),(2,8),(3,7),(4,8),(5,1),(5,3),(5,8),(6,1),(6,2),(6,6),(7,2),(7,3),(7,4),(8,2),(8,3),(8,4),(8,5),(8,6)],24,5,0x292200401190431400848880431100206210421180850820144410288a0,[(511,767),(767,511),(895,959),(959,895),(991,1007),(1007,991),(1015,1019)],[3,204,816]⟩
def v19 : Doubles.Fields := [(5,2095980),(6,2021347),(9,1949404),(10,2095955),(12,1802187),(17,1572796),(18,1949363),(20,1044398),(24,2021279),(33,2020476),(34,1043570),(40,1571935),(48,1801275),(65,1795064),(66,1565683),(68,1942255),(80,2089879),(129,2039764),(130,2039201),(132,1515503),(136,987102)]
theorem proof19 : Sound w19 := Quick.quick_sound (D := d19) (V := v19) (E := e19) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e21 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d21 : Masks.Data := ⟨[(0,6),(0,7),(1,5),(1,8),(2,8),(3,6),(4,3),(5,4),(5,5),(5,6),(6,2),(6,3),(6,6),(7,2),(7,4),(7,7),(8,1),(8,2),(8,4),(8,6),(8,8)],24,5,0x48409014214042a041045200146080800d4080096048540013042028920,[(511,767),(767,511),(895,959),(959,895),(991,1007),(1007,991),(1015,1019)],[3,204,240,816,960]⟩
def v21 : Doubles.Fields := [(5,2031596),(6,1956835),(9,2095004),(10,1818451),(12,2096843),(17,1818428),(18,1568146),(20,2064301),(24,1956767),(33,1955964),(34,2063473),(40,1047623),(48,2030655),(65,2089720),(66,2024435),(68,1811311),(80,1041319),(129,991204),(130,2037683),(132,1510862),(136,1974239)]
theorem proof21 : Sound w21 := Quick.quick_sound (D := d21) (V := v21) (E := e21) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e23 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d23 : Masks.Data := ⟨[(0,4),(0,5),(1,6),(1,7),(2,3),(3,8),(4,8),(5,2),(5,4),(5,6),(6,1),(6,3),(6,5),(7,1),(7,2),(7,7),(8,1),(8,2),(8,3),(8,4),(8,6)],24,5,0x190210820c80151040222480420850190300112111029020888a0104508,[(511,767),(703,383),(895,959),(991,1007),(1007,991),(1015,1019)],[3,60,204,816]⟩
def v23 : Doubles.Fields := [(5,2022380),(6,1949539),(9,1832908),(10,1572562),(12,2093005),(17,1047992),(18,2022323),(20,2064295),(24,1949471),(33,2063476),(34,2092145),(40,2021471),(48,1831983),(65,1942396),(66,2089875),(68,1040875),(80,1565374),(129,2039708),(130,1775587),(132,1515246),(136,990683)]
theorem proof23 : Sound w23 := Quick.quick_sound (D := d23) (V := v23) (E := e23) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e29 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d29 : Masks.Data := ⟨[(0,6),(0,8),(1,7),(1,8),(2,5),(3,1),(4,8),(5,1),(5,2),(5,4),(6,2),(6,4),(6,8),(7,5),(7,6),(7,7),(8,1),(8,3),(8,4),(8,6),(8,7)],24,7,0x103081048130012902020650103081024640080826048019088890042160082026104940041111104640,[(7679,12031),(12287,8191),(14271,15231),(15103,13823),(16255,16319),(16351,16367),(16359,16347)],[195,780,960,3132,3312,3843,12480,13059]⟩
def v29 : Doubles.Fields := [(5,2031436),(6,2095843),(9,2095836),(10,1966035),(12,1832399),(17,2088876),(18,1832371),(20,1556398),(24,1015707),(33,1014904),(34,2088035),(40,1555550),(48,1965119),(65,1958908),(66,1549298),(68,1008619),(80,2024223),(129,1775100),(130,1974099),(132,1908719),(136,2035605)]
theorem proof29 : Sound w29 := Quick.quick_sound (D := d29) (V := v29) (E := e29) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e37 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d37 : Masks.Data := ⟨[(0,7),(0,8),(1,6),(1,8),(2,4),(3,6),(4,8),(5,1),(5,2),(5,7),(6,1),(6,2),(6,6),(7,4),(7,6),(7,8),(8,1),(8,2),(8,3),(8,4),(8,8)],24,6,0x84540013208102421011218042144028610088421044890020628048881102884014150,[(2047,3071),(3071,2047),(3551,3823),(3775,3455),(3967,4031),(4079,4063),(4087,4091),(4091,4087)],[3,60,972,3084,4032]⟩
def v37 : Doubles.Fields := [(5,2030444),(6,1963747),(9,1834972),(10,1564611),(12,2097103),(17,2076568),(18,2030387),(20,2096558),(24,1963679),(33,1563756),(34,2096243),(40,1014805),(48,1834047),(65,2089980),(66,1827827),(68,1008549),(80,1557423),(129,1906428),(130,2039282),(132,1777647),(136,1973087)]
theorem proof37 : Sound w37 := Quick.quick_sound (D := d37) (V := v37) (E := e37) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)

def e44 : Rep := [5,6,9,10,12,17,18,20,24,33,34,40,48,65,66,68,80,129,130,132,136]
def d44 : Masks.Data := ⟨[(0,7),(1,8),(2,7),(3,1),(3,8),(4,8),(5,2),(5,3),(6,2),(6,3),(6,5),(7,5),(7,8),(8,1),(8,3),(8,4),(8,6),(8,7)],24,10,0x8186010a1102148800884300849101026401048900826400510c00289100288301022c01098202026800348101004e0114440089a0002a4100412c,[(458751,655359),(524271,786399),(652287,455679),(753631,507887),(875519,960511),(1028031,1007487),(1031927,1015291),(1044475,1040375),(1048447,1048511)],[3,204,61488,196800,199740,790272,835596,986160]⟩
def v44 : Doubles.Fields := [(5,253938),(6,261817),(9,261798),(10,245093),(12,229347),(17,245086),(18,253909),(20,259035),(24,196551),(33,196414),(34,229181),(40,258855),(48,130842),(65,256204),(66,129272),(68,194811),(80,227551),(129,223230),(130,190461),(132,238971),(136,124898)]
theorem proof44 : Sound w44 := Quick.quick_sound (D := d44) (V := v44) (E := e44) (m0 := 5) (n0 := 6) lab tri (by decide +kernel)
theorem allSound : ∀ z ∈ palette, Sound z.2 := by
  intro z hz
  simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proof7
  · exact proof10
  · exact proof13
  · exact proof17
  · exact proof19
  · exact proof21
  · exact proof23
  · exact proof29
  · exact proof37
  · exact proof44

theorem selected : ∀ k ∈ keys, (k / backs.length, ink k) ∈ palette := by decide +kernel
theorem both : keys.all (fun k => quick k first && quick k second) = true := by decide +kernel

theorem atKey {k : ℕ} (hk : k ∈ keys) :
    firstNine.map (back k) = firstNine ∧ send (back k) (base roots) = base roots ∧
      Works firstNine (base roots) (colour (ink k)) ∧
      ∃ P, LongBranches (base roots) (colour (ink k)) 0 P ∧
        Fits (fun e => colour (ink k) (e.map (back k))) 0 (base first) ∧
        Fits (fun e => colour (ink k) (e.map (back k))) 0 (base second) := by
  obtain ⟨ok,P,ready⟩ := allSound _ (selected k hk)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp both _ hk)
  refine ⟨?_,moveEdgeOK_sound (code_ok k).1 (code_ok k).2.2,ok,P,ready,
    quick_sound a,quick_sound b⟩
  apply mask_injective
  rw [← img_mask (code k) _ (fun _ => rfl),firstMask,(code_ok k).2.1]

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Words
