module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongPilot18
public import EFL13.M33Three.ReciprocalTwoBatchLongWords18Clean
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
open Finset LL NineRows
open OddTwo.Small (colour col)
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option Elab.async false

def rowOK (v : ℕ) (t : Rep) : Bool :=
  t.all fun m => col v m != 0 && t.all fun n => m == n || col v m != col v n

def scan (v b : ℕ) (R : Layer) : Bool :=
  R.zipIdx.all fun a => !b.testBit a.2 || rowOK v a.1

theorem atBit {v b i : ℕ} {R : Layer} (h : scan v b R = true)
    (hi : i < R.length) (hit : b.testBit i = true) : rowOK v R[i] = true := by
  have pair : (R[i],i) ∈ R.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have z := List.all_eq_true.mp h _ pair
  simpa [hit] using z

def agree (k v : ℕ) (E : Rep) : Bool :=
  E.all fun m => decide (m < 8192) && col v m == Words.paint k m

def domain (E : Rep) (R : Layer) : Bool := R.all fun t => t.all fun m => E.contains m

theorem readFit {k v b i : ℕ} {R : Layer} {E : Rep}
    (dom : domain E R = true) (cert : agree k v E = true) (h : scan v b R = true)
    (hi : i < R.length) (hit : b.testBit i = true) :
    Fits (fun e => colour (Words.ink k) (e.map (Words.back k))) 0 (base R[i]) := by
  have row := atBit h hi hit
  have subset : R[i].all (fun m => E.contains m) = true :=
    List.all_eq_true.mp dom _ (List.getElem_mem hi)
  have paint (m : ℕ) (hm : m ∈ R[i]) : m < 8192 ∧ col v m = Words.paint k m := by
    have mem : m ∈ E := List.contains_iff_mem.mp (List.all_eq_true.mp subset m hm)
    have z := List.all_eq_true.mp cert _ mem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp z).1,
      eq_of_beq (Bool.and_eq_true_iff.mp z).2⟩
  apply Words.quick_sound
  simp only [Words.quick,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq]
  simp only [rowOK,List.all_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at row
  intro m hm
  obtain ⟨lt,p⟩ := paint m hm
  rw [← p]
  refine ⟨⟨lt,(row m hm).1⟩,?_⟩
  intro n hn
  rw [← (paint n hn).2]
  exact (row m hm).2 n hn

def edges : Rep := [5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 40, 48, 65, 66, 68, 80, 129, 130, 132, 136]
def wide : Layer := [[5, 34, 80, 136], [5, 40, 80, 130], [5, 48, 66, 136], [6, 33, 80, 136], [6, 40, 80, 129], [6, 48, 65, 136], [9, 34, 80, 132], [9, 48, 66, 132], [9, 48, 68, 130], [10, 33, 80, 132], [10, 48, 65, 132], [10, 48, 68, 129], [12, 33, 80, 130], [12, 34, 80, 129], [12, 48, 65, 130], [12, 48, 66, 129], [17, 34, 68, 136], [17, 40, 66, 132], [17, 40, 68, 130], [18, 33, 68, 136], [18, 40, 65, 132], [18, 40, 68, 129], [20, 33, 66, 136], [20, 34, 65, 136], [20, 40, 65, 130], [20, 40, 66, 129], [24, 33, 66, 132], [24, 33, 68, 130], [24, 34, 65, 132], [24, 34, 68, 129], [5, 10, 48], [5, 10, 80], [5, 18, 40], [5, 18, 136], [5, 24, 34], [5, 24, 66], [5, 24, 130], [5, 40, 66], [5, 48, 130], [6, 9, 48], [6, 9, 80], [6, 17, 40], [6, 17, 136], [6, 24, 33], [6, 24, 65], [6, 24, 129], [6, 40, 65], [6, 48, 129], [9, 18, 68], [9, 18, 132], [9, 20, 34], [9, 20, 66], [9, 20, 130], [9, 34, 68], [9, 80, 130], [10, 17, 68], [10, 17, 132], [10, 20, 33], [10, 20, 65], [10, 20, 129], [10, 33, 68], [10, 80, 129], [12, 17, 34], [12, 17, 66], [12, 17, 130], [12, 18, 33], [12, 18, 65], [12, 18, 129], [12, 33, 66], [12, 34, 65], [17, 34, 132], [17, 66, 136], [18, 33, 132], [18, 65, 136], [20, 33, 130], [20, 34, 129], [24, 65, 130], [24, 66, 129], [40, 80, 132], [48, 68, 136]]
def thirds : Layer := [[5, 10, 48], [5, 10, 80], [5, 18, 40], [5, 18, 136], [5, 24, 34], [5, 24, 66], [5, 24, 130], [5, 34, 80], [5, 34, 136], [5, 40, 66], [5, 40, 80], [5, 40, 130], [5, 48, 66], [5, 48, 130], [5, 48, 136], [5, 66, 136], [5, 80, 130], [5, 80, 136], [6, 9, 48], [6, 9, 80], [6, 17, 40], [6, 17, 136], [6, 24, 33], [6, 24, 65], [6, 24, 129], [6, 33, 80], [6, 33, 136], [6, 40, 65], [6, 40, 80], [6, 40, 129], [6, 48, 65], [6, 48, 129], [6, 48, 136], [6, 65, 136], [6, 80, 129], [6, 80, 136], [9, 18, 68], [9, 18, 132], [9, 20, 34], [9, 20, 66], [9, 20, 130], [9, 34, 68], [9, 34, 80], [9, 34, 132], [9, 48, 66], [9, 48, 68], [9, 48, 130], [9, 48, 132], [9, 66, 132], [9, 68, 130], [9, 80, 130], [9, 80, 132], [10, 17, 68], [10, 17, 132], [10, 20, 33], [10, 20, 65], [10, 20, 129], [10, 33, 68], [10, 33, 80], [10, 33, 132], [10, 48, 65], [10, 48, 68], [10, 48, 129], [10, 48, 132], [10, 65, 132], [10, 68, 129], [10, 80, 129], [10, 80, 132], [12, 17, 34], [12, 17, 66], [12, 17, 130], [12, 18, 33], [12, 18, 65], [12, 18, 129], [12, 33, 66], [12, 33, 80], [12, 33, 130], [12, 34, 65], [12, 34, 80], [12, 34, 129], [12, 48, 65], [12, 48, 66], [12, 48, 129], [12, 48, 130], [12, 65, 130], [12, 66, 129], [12, 80, 129], [12, 80, 130], [17, 34, 68], [17, 34, 132], [17, 34, 136], [17, 40, 66], [17, 40, 68], [17, 40, 130], [17, 40, 132], [17, 66, 132], [17, 66, 136], [17, 68, 130], [17, 68, 136], [18, 33, 68], [18, 33, 132], [18, 33, 136], [18, 40, 65], [18, 40, 68], [18, 40, 129], [18, 40, 132], [18, 65, 132], [18, 65, 136], [18, 68, 129], [18, 68, 136], [20, 33, 66], [20, 33, 130], [20, 33, 136], [20, 34, 65], [20, 34, 129], [20, 34, 136], [20, 40, 65], [20, 40, 66], [20, 40, 129], [20, 40, 130], [20, 65, 130], [20, 65, 136], [20, 66, 129], [20, 66, 136], [24, 33, 66], [24, 33, 68], [24, 33, 130], [24, 33, 132], [24, 34, 65], [24, 34, 68], [24, 34, 129], [24, 34, 132], [24, 65, 130], [24, 65, 132], [24, 66, 129], [24, 66, 132], [24, 68, 129], [24, 68, 130], [33, 66, 132], [33, 66, 136], [33, 68, 130], [33, 68, 136], [33, 80, 130], [33, 80, 132], [33, 80, 136], [34, 65, 132], [34, 65, 136], [34, 68, 129], [34, 68, 136], [34, 80, 129], [34, 80, 132], [34, 80, 136], [40, 65, 130], [40, 65, 132], [40, 66, 129], [40, 66, 132], [40, 68, 129], [40, 68, 130], [40, 80, 129], [40, 80, 130], [40, 80, 132], [48, 65, 130], [48, 65, 132], [48, 65, 136], [48, 66, 129], [48, 66, 132], [48, 66, 136], [48, 68, 129], [48, 68, 130], [48, 68, 136]]
def fast (k : ℕ) : ℕ :=
  if k == 88 then (recBits% 10 0x188a21882138260881a05505104290942107308c128c8a22086188521445012045110320c4290901a05814) else
  if k == 95 then (recBits% 10 0x18861082e06816045094150113429094150430ca22848a218841885214448114320c4300a4280901a06016) else
  if k == 122 then (recBits% 10 0x1886208460b81a05501124450a425084190430ca2284a02288921862184521445012848114320c0290901a05414) else
  if k == 158 then (recBits% 10 0x6228862084a1082a07505134290942106414c3288a1224882188521061180521445012849118440c8290901805414) else
  if k == 165 then (recBits% 10 0x62184e0a826068160450941501124410b418c2304a322889220852106118052120450c8310c02a0a0260941906014) else
  if k == 207 then (recBits% 10 0x6228862084a1082a055094044d0a425084190530ca0228882186218452124440c4290a0260901805414) else
  if k == 212 then (recBits% 10 0x6228821382a0981a0581142505404491042506300a322886210621845112848114440c8280941906014) else
  if k == 231 then (recBits% 10 0x62284a1082a0981542501124450b41905410c1300a2284a0228882186218452124440c4290a0260901805414) else
  if k == 256 then (recBits% 10 0x62284e0881a0450d104290942105300a22848922087188601444a114440c8310c0290901a06416) else
  if k == 263 then (recBits% 10 0x6238420981a058114244d0a42104308c12808b21484188601485114048114310a4280981a05815) else
  if k == 282 then (recBits% 10 0x6228861282e05811424491142507304c02808a2248821884184521445012849110320c0290a02606015) else
  if k == 349 then (recBits% 10 0x1882128461082a098160450d1144108418c2304a12808a2208621484188611805212448114320c42a0982406414) else
  if k == 354 then (recBits% 10 0x188e118420a81140449114410942106414c1300a22848a224882188418861180521444a120460c8290942406015) else
  if k == 444 then (recBits% 10 0x6208461082a0982205509134250841904304c028c8a22086184521445012046114320c02a0942406414) else
  if k == 533 then (recBits% 10 0x188a2084a118420a81a05509414490a4250841cc1300a2284a0228892186214850124440c8310a4280941805414) else
  if k == 538 then (recBits% 10 0x188a2184a0b81a0581142501124451042909418c2304c0284a022886214621485112445110320c0280941906014) else
  0


def goodKey (k : ℕ) : Bool :=
  agree k (fast k) edges &&
    (scan (fast k) (longBits k) wide && scan (fast k) (shortBits k) thirds)

theorem wideSize : wide.length = 80 := by decide +kernel
theorem thirdsSize : thirds.length = 170 := by decide +kernel
theorem wideDom : domain edges wide = true := by decide +kernel
theorem thirdsDom : domain edges thirds = true := by decide +kernel

theorem good88 : goodKey 88 = true := by decide +kernel
theorem good95 : goodKey 95 = true := by decide +kernel
theorem good122 : goodKey 122 = true := by decide +kernel
theorem good158 : goodKey 158 = true := by decide +kernel
theorem good165 : goodKey 165 = true := by decide +kernel
theorem good207 : goodKey 207 = true := by decide +kernel
theorem good212 : goodKey 212 = true := by decide +kernel
theorem good231 : goodKey 231 = true := by decide +kernel
theorem good256 : goodKey 256 = true := by decide +kernel
theorem good263 : goodKey 263 = true := by decide +kernel
theorem good282 : goodKey 282 = true := by decide +kernel
theorem good349 : goodKey 349 = true := by decide +kernel
theorem good354 : goodKey 354 = true := by decide +kernel
theorem good444 : goodKey 444 = true := by decide +kernel
theorem good533 : goodKey 533 = true := by decide +kernel
theorem good538 : goodKey 538 = true := by decide +kernel

theorem certified : selected.all goodKey = true := by
  change [88,95,122,158,165,207,212,231,256,263,282,349,354,444,533,538].all goodKey = true
  simp only [List.all_cons,List.all_nil,Bool.and_true,good88,good95,good122,good158,good165,good207,good212,good231,good256,good263,good282,good349,good354,good444,good533,good538]

theorem negative : agree 88 0 edges = false := by decide +kernel


theorem fitLong {k i : ℕ} (hk : k ∈ selected) (hi : i < wide.length)
    (h : (longBits k).testBit i = true) :
    Fits (fun e => colour (Words.ink k) (e.map (Words.back k))) 0 (base wide[i]) := by
  have good := List.all_eq_true.mp certified k hk
  unfold goodKey at good
  obtain ⟨cert,scans⟩ := Bool.and_eq_true_iff.mp good
  exact readFit wideDom cert (Bool.and_eq_true_iff.mp scans).1 hi h

theorem fitShort {k i : ℕ} (hk : k ∈ selected) (hi : i < thirds.length)
    (h : (small k)[i]? = some true) :
    Fits (fun e => colour (Words.ink k) (e.map (Words.back k))) 0 (base thirds[i]) := by
  have good := List.all_eq_true.mp certified k hk
  unfold goodKey at good
  obtain ⟨cert,scans⟩ := Bool.and_eq_true_iff.mp good
  have lt : i < 170 := by rwa [thirdsSize] at hi
  have hit : (shortBits k).testBit i = true := by
    have lim : i < (small k).length := by simpa [small] using lt
    rw [List.getElem?_eq_getElem lim,Option.some.injEq] at h
    simpa only [small,List.getElem_map,List.getElem_range] using h
  exact readFit thirdsDom cert (Bool.and_eq_true_iff.mp scans).2 hi hit

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
