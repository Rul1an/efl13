module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeGrid
public import EFL13.M33Three.ReciprocalTwoBatchMini57Words
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
open Finset LL NineRows
open EFL13Geometry (Family)
open EFLOuter (mask img emb mask_injective img_mask bit_mask)
open OddTwo.Small (col colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

-- The two original indices are 5 and 9 in t8-10.json (zero-based).
def w5 : ℕ := (recBits% 11 0x721640b070ca18c3080cc0580281420829032054084848910a212418820c214428449090112220300510941242404608a0a8140270360540a00c)
def w9 : ℕ := (recBits% 11 0x721582b030ca18409810c014128044288108a0640a810a11412804888510820a41050091120228438630a4144248440540a4140250360580700d)
def backs : List ℕ := [3582863703552528, 3582863450911248, 3582863135355408, 3582862882714128, 3582863687820048, 3582863182537488, 3582863403721488, 3582862898438928, 3582862629696528, 3582862613956368, 3582862645421328, 3582862598231568, 3582863381722128, 3582863113340688, 3582863650088208, 3582862844974608, 3582863097623568, 3582863365981968, 3582863634355728, 3582862829249808, 3582862345597968, 3582862361315088, 3582862377047568, 3582862329865488, 3582863687823873, 3582863182541313, 3582863403725313, 3582862898442753, 3582863703548673, 3582863450907393, 3582863135351553, 3582862882710273, 3582862613967873, 3582862629684993, 3582862645417473, 3582862598235393, 3582863113352193, 3582863381710593, 3582863650084353, 3582862844978433, 3582863365993473, 3582863097612033, 3582863634359553, 3582862829245953, 3582862361326593, 3582862345586433, 3582862377051393, 3582862329861633]
def index (k : ℕ) : ℕ := if k < 48 then 0 else 1
def raw (i : ℕ) : ℕ := if i = 0 then w5 else w9
def center (i : ℕ) : Shade := if i = 0 then 8 else 3
def T : Family := base X3.roots

def proper (w : ℕ) : Bool :=
  (Stripe3.edges X3.roots).all fun m =>
    (Stripe3.edges X3.roots).all fun n =>
      m == n || (m &&& n) == 0 || col w m != col w n

theorem proper_sound {w : ℕ} (h : proper w = true) : Works firstNine T (colour w) := by
  have lab : Stripe3.Listed T X3.roots := by unfold Stripe3.Listed; decide +kernel
  intro e m f n ne meet same
  have r := List.all_eq_true.mp (List.all_eq_true.mp h _ (Stripe3.listed_edges lab m))
    _ (Stripe3.listed_edges lab n)
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at r
  rcases r with (r|r)|r
  · exact ne (mask_injective r)
  · obtain ⟨x,a,b⟩ := not_disjoint_iff.mp meet
    exact Stripe3.clash r ((bit_mask _ x).mpr a) ((bit_mask _ x).mpr b)
  exact r same

theorem works5 : Works firstNine T (colour w5) := proper_sound (w:=w5) (by decide +kernel)
theorem works9 : Works firstNine T (colour w9) := proper_sound (w:=w9) (by decide +kernel)

def stable (p : ℕ) : Bool :=
  img p 8191 == 8191 && img p 511 == 511 && moveEdgeOK X3.roots X3.roots p

theorem stable_all : backs.all stable = true := by decide +kernel
theorem len : backs.length = 48 := by decide +kernel
def pos (k : ℕ) : Fin backs.length :=
  ⟨k%48,by rw [len]; exact Nat.mod_lt _ (by decide)⟩
def code (k : ℕ) := backs.get (pos k)

theorem code_ok (k : ℕ) : img (code k) 8191 = 8191 ∧ img (code k) 511 = 511 ∧
    moveEdgeOK X3.roots X3.roots (code k) = true := by
  have h : stable (code k) = true :=
    List.all_eq_true.mp stable_all _ (List.get_mem backs (pos k))
  simp only [stable,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def back (k : ℕ) : Point ↪ Point := emb (code k) (code_ok k).1

def CellsOK : Prop := ready T (colour w5) 8 ∧ ready T (colour w9) 3

def words (h : CellsOK) : Words T where
  size := 2
  ink i := colour (raw i)
  center := center
  index := index
  back := back
  width := 96
  base i _ := by
    by_cases zero : i = 0
    · simpa only [raw,center,ite_eq_left zero] using And.intro works5 h.1
    simpa only [raw,center,ite_eq_right zero] using And.intro works9 h.2
  select k _ := by
    refine ⟨?_,?_,moveEdgeOK_sound (code_ok k).1 (code_ok k).2.2⟩
    · unfold index
      split <;> decide
    apply mask_injective
    rw [← img_mask (code k) _ (fun _ => rfl),firstMask,(code_ok k).2.1]

def paint (k m : ℕ) := col (raw (index k)) (img (code k) m)
def quick (k : ℕ) (t : Rep) : Bool :=
  t.all fun m => decide (m < 8192) && paint k m != center (index k) &&
    t.all fun n => m == n || paint k m != paint k n

theorem quick_sound (h : CellsOK) {k : ℕ} {t : Rep} (ok : quick k t = true) :
    (words h).accept k (base t) := by
  simp only [quick,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq] at ok
  have val (m : ℕ) (hm : m ∈ t) :
      (words h).color k (EFLMask.decode 13 m) = paint k m := by
    have low : mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n:=13) (ok m hm).1.1
    change col (raw (index k)) (mask ((EFLMask.decode 13 m).map (back k))) =
      col (raw (index k)) (img (code k) m)
    rw [← img_mask (code k) _ (fun _ => rfl),low]
  change Fits ((words h).color k) (center (index k)) (base t)
  constructor
  · intro e he f hf eq
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    rw [val m hm,val n hn] at eq
    exact congrArg (EFLMask.decode 13) (((ok m hm).2 n hn).resolve_right (fun ne => ne eq))
  intro e he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  rw [val m hm]
  exact (ok m hm).1.2

def board (h : CellsOK) : Grid (words h) :=
  grid X3.tr (words h) quick (fun _ _ _ _ _ _ ok => quick_sound h ok)

def firstRows (a : ℕ) : Layer :=
  if a = 2 then X3.reps2 else if a = 3 then X3.reps3 else X3.reps4
def flag (t : Rep) (k : ℕ) : Bool := decide (k < 96) && quick k t
def marks (n k : ℕ) := (rows X3.roots n).map (quick k)
def bits (n k : ℕ) := Bundles.scatter 1 (marks n k)
def width (n : ℕ) := (rows X3.roots n).length
def lastBits (c d k : ℕ) := bits d k * Bundles.scatter (width d) (marks c k)

def Piece (b c d : ℕ) (t : Rep) (groups : List (List ℕ)) :=
  Bundles.test (flag t) (bits b) (lastBits c d) (width b) (width d * width c) groups

def Checked : Prop :=
  ∀ a b c d, (a,b,c,d) ∈ shape7 → ∀ t ∈ firstRows a, ∃ groups, Piece b c d t groups = true

def sheet (h : CellsOK) (book : Checked) : Sheets T where
  words := words h
  grid := board h
  first := X3.first
  normalize := X3.normalizeField
  checked a b c d shape A m := by
    change A ∈ (firstRows a).map base at m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    obtain ⟨groups,cover⟩ := book a b c d shape t mt
    refine ⟨flag t,groups,?_,cover⟩
    intro k hit
    obtain ⟨hk,q⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨of_decide_eq_true hk,quick_sound h q⟩

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
