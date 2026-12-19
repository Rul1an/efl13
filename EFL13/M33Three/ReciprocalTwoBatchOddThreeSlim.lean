module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeGrid
public import EFL13.M33Three.ReciprocalTwoBatchMini57Words
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.Slim
open Finset LL NineRows
open EFL13Geometry (Family)
open EFLOuter (mask img emb mask_injective img_mask bit_mask)
open OddTwo.Small (col colour)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def proper (r : Rep) (w : ℕ) : Bool :=
  (Stripe3.edges r).all fun m =>
    (Stripe3.edges r).all fun n =>
      m == n || (m &&& n) == 0 || col w m != col w n

theorem proper_sound {r : Rep} (lab : Stripe3.Listed (base r) r)
    {w : ℕ} (h : proper r w = true) : Works firstNine (base r) (colour w) := by
  intro e m f n ne meet same
  have v := List.all_eq_true.mp (List.all_eq_true.mp h _ (Stripe3.listed_edges lab m))
    _ (Stripe3.listed_edges lab n)
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at v
  rcases v with (v|v)|v
  · exact ne (mask_injective v)
  · obtain ⟨x,a,b⟩ := not_disjoint_iff.mp meet
    exact Stripe3.clash v ((bit_mask _ x).mpr a) ((bit_mask _ x).mpr b)
  exact v same

def stable (r : Rep) (p : ℕ) : Bool :=
  img p 8191 == 8191 && img p 511 == 511 && moveEdgeOK r r p

/-- The first rows use full normalization, whereas the word test may use fewer inverses. -/
structure Kit (r : Rep) where
  palette : List (ℕ × Shade)
  backs : List ℕ
  heads : ℕ → Layer
  lab : Stripe3.Listed (base r) r
  tr : ∀ M ∈ base r, M.card = 3
  pos : 0 < backs.length
  properAll : palette.all (fun z => proper r z.1) = true
  stableAll : backs.all (stable r) = true
  norm : ∀ a, 2 ≤ a → a ≤ 4 → ∀ A, Eligible (base r) a A →
    ∃ σ : Point ↪ Point, firstNine.map σ = firstNine ∧ send σ (base r) = base r ∧
      send σ A ∈ (heads a).map base

namespace Kit
variable {r : Rep} (K : Kit r)

def entry (i : ℕ) : ℕ × Shade := K.palette[i]?.getD (0,0)
def index (k : ℕ) := k / K.backs.length
def code (k : ℕ) := K.backs.get ⟨k % K.backs.length,Nat.mod_lt _ K.pos⟩

theorem code_ok (k : ℕ) : img (K.code k) 8191 = 8191 ∧ img (K.code k) 511 = 511 ∧
    moveEdgeOK r r (K.code k) = true := by
  have h : stable r (K.code k) = true :=
    List.all_eq_true.mp K.stableAll _ (List.get_mem K.backs _)
  simp only [stable,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def back (k : ℕ) : Point ↪ Point := emb (K.code k) (K.code_ok k).1
def CellsOK : Prop := ∀ z ∈ K.palette, ready (base r) (colour z.1) z.2
def size := K.palette.length * K.backs.length

def words (h : K.CellsOK) : Words (base r) where
  size := K.palette.length
  ink i := colour (K.entry i).1
  center i := (K.entry i).2
  index := K.index
  back := K.back
  width := K.size
  base i hi := by
    have mem : K.entry i ∈ K.palette := by
      rw [entry,List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    exact ⟨proper_sound K.lab (List.all_eq_true.mp K.properAll _ mem),h _ mem⟩
  select k hk := by
    refine ⟨(Nat.div_lt_iff_lt_mul K.pos).mpr hk,?_,
      moveEdgeOK_sound (K.code_ok k).1 (K.code_ok k).2.2⟩
    apply mask_injective
    rw [← img_mask (K.code k) _ (fun _ => rfl),firstMask,(K.code_ok k).2.1]

def paint (k m : ℕ) := col (K.entry (K.index k)).1 (img (K.code k) m)
def quick (k : ℕ) (t : Rep) : Bool :=
  t.all fun m => decide (m < 8192) && K.paint k m != (K.entry (K.index k)).2 &&
    t.all fun n => m == n || K.paint k m != K.paint k n

theorem quick_sound (h : K.CellsOK) {k : ℕ} {t : Rep} (ok : K.quick k t = true) :
    (K.words h).accept k (base t) := by
  simp only [quick,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq] at ok
  have val (m : ℕ) (hm : m ∈ t) :
      (K.words h).color k (EFLMask.decode 13 m) = K.paint k m := by
    have low : mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n:=13) (ok m hm).1.1
    change col (K.entry (K.index k)).1 (mask ((EFLMask.decode 13 m).map (K.back k))) =
      col (K.entry (K.index k)).1 (img (K.code k) m)
    rw [← img_mask (K.code k) _ (fun _ => rfl),low]
  change Fits ((K.words h).color k) (K.entry (K.index k)).2 (base t)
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

def board (h : K.CellsOK) : Grid (K.words h) :=
  grid K.tr (K.words h) K.quick (fun _ _ _ _ _ _ ok => K.quick_sound h ok)

def flag (t : Rep) (k : ℕ) : Bool := decide (k < K.size) && K.quick k t
def marks (n k : ℕ) := (rows r n).map (K.quick k)
def bits (n k : ℕ) := Bundles.scatter 1 (K.marks n k)
def lastBits (c d k : ℕ) := K.bits d k * Bundles.scatter (rows r d).length (K.marks c k)
def Piece (b c d : ℕ) (t : Rep) (groups : List (List ℕ)) :=
  Bundles.test (K.flag t) (K.bits b) (K.lastBits c d) (rows r b).length
    ((rows r d).length * (rows r c).length) groups

def Checked : Prop :=
  ∀ a b c d, (a,b,c,d) ∈ shape7 → ∀ t ∈ K.heads a, ∃ groups, K.Piece b c d t groups = true

def sheet (h : K.CellsOK) (book : K.Checked) : Sheets (base r) where
  words := K.words h
  grid := K.board h
  first a := (K.heads a).map base
  normalize := K.norm
  checked a b c d shape A m := by
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    obtain ⟨groups,cover⟩ := book a b c d shape t mt
    refine ⟨K.flag t,groups,?_,cover⟩
    intro k hit
    obtain ⟨hk,q⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨of_decide_eq_true hk,K.quick_sound h q⟩

abbrev Bundle := ℕ → ℕ → List (List (List ℕ))
def lookup (pack : Bundle) (a b : ℕ) (t : Rep) :=
  ((pack a b)[(K.heads a).idxOf t]?).getD []
def Pending (pack : Bundle) : Prop :=
  ∀ a b c d, (a,b,c,d) ∈ shape7 → ∀ t ∈ K.heads a,
    K.Piece b c d t (K.lookup pack a b t) = true
def prepared (pack : Bundle) (h : K.CellsOK) (p : K.Pending pack) : Sheets (base r) :=
  K.sheet h (fun a b c d hs t mt => ⟨K.lookup pack a b t,p a b c d hs t mt⟩)

end Kit
end EFL13M33Three.QuadNine.OddThree.OrbitRows.Slim
