module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchMini57Bridge
public import EFL13.M33Three.QuadNineStripe3
@[expose] public section

namespace EFL13M33Three.QuadNine.OddTwo.Small
open Finset LL
open EFLOuter (mask mask_injective bit_mask)
open Stripe3 (Listed edges listed_edges clash)
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
abbrev CellList := List Cell
def roots : List ℕ := [7,25]
theorem listed : Listed root roots := by unfold Listed; decide +kernel

def col (w m : ℕ) : Shade :=
  ⟨((w >>> (4*m)) % 16) % 9, Nat.mod_lt _ (by decide)⟩
def colour (w : ℕ) (e : Line) := col w (mask e)
def safe (w : ℕ) (pool : CellList) : Bool :=
  ((edges roots).all fun m => (edges roots).all fun n =>
    m == n || (m &&& n) == 0 || col w m != col w n) &&
  pool.all fun z => decide (z.1 ∈ firstNine) && z.2 != 0 &&
    (edges roots).all fun m => !m.testBit z.1.val || col w m != z.2

def make (w : ℕ) (pool : CellList) (pass : safe w pool = true) : Template where
  ink := colour w
  u := 0
  pool := pool.toFinset
  works := by
    intro e m f n ne meet same
    have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1
      _ (listed_edges listed m)) _ (listed_edges listed n)
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
    rcases h with (h|h)|h
    · exact ne (mask_injective h)
    · obtain ⟨x,a,b⟩ := not_disjoint_iff.mp meet
      exact clash h ((bit_mask _ x).mpr a) ((bit_mask _ x).mpr b)
    exact h same
  free := by
    intro z m
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 _ (List.mem_toFinset.mp m)
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at h
    refine ⟨h.1.1,h.1.2,?_⟩
    intro e n x
    exact (h.2 _ (listed_edges listed n)).resolve_left
      (by rw [(bit_mask e z.1).mpr x];decide)
-- generated
def w3 : ℕ := (recBits% 11 0xe00a03402414818450861041181502203302602c014128048288910a12412820c11432244408410620a3005188a112220428660c81442804a0920c01481f)
def cells3 : CellList := [(0, 1), (0, 3), (0, 7), (1, 4), (2, 6), (2, 7), (3, 3), (3, 4), (4, 4), (4, 7), (5, 3), (6, 2), (7, 8), (8, 8)]
theorem safe3 : safe w3 cells3 = true := by decide +kernel
def H3 : Template := make w3 cells3 safe3
def w4 : ℕ := (recBits% 11 0x701601c014024148088510610c208230198124344488108a10414825021813005049112121442083105208308608c01402484888a10a148240320620c01481f)
def cells4 : CellList := [(0, 3), (0, 5), (0, 6), (1, 3), (1, 7), (2, 1), (2, 5), (3, 4), (3, 8), (4, 3), (4, 5), (5, 8), (6, 8), (7, 2), (8, 8)]
theorem safe4 : safe w4 cells4 = true := by decide +kernel
def H4 : Template := make w4 cells4 safe4
end EFL13M33Three.QuadNine.OddTwo.Small
