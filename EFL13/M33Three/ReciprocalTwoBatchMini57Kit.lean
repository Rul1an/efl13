module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Tags
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Finset LL
open EFLOuter (mask mask_injective bit_mask gen)
open Stripe3 (Listed edges listed_edges clash)
open EFL13Geometry (Family)
open Tri (Rows)
set_option maxHeartbeats 3200000
abbrev Kit := ℕ × Tags × Tags × Tags
def kitOK (pool : CellList) (a b c : ℕ) (D : Kit) : Bool :=
  let (w,p,q,r) := D
  validTags w a pool p && validTags w b pool q && validTags w c pool r &&
  apartTags p q && apartTags p r && apartTags q r &&
  decide ((a ≤ 1 ∨ p = []) ∧ (b ≤ 1 ∨ q = []) ∧ (c ≤ 1 ∨ r = []))

def dropList (pool : CellList) (D : Kit) : Tags :=
  let (w,p,q,r) := D
  (pool.filter (fun z => z != (0,1))).map fun z =>
    (z,avoid w (p++q++r) (fun u => z == u))

def cut : ℕ → ℕ → Tags → Bool
  | m,0,_ => m != 0
  | _,_+1, [] => true
  | m,d+1, t::ts => cut (m &&& t.2) d ts && cut m (d+1) ts

theorem cutOK {m d : ℕ} {ts : Tags} {U : Board}
    (pass : cut m d ts = true) (cover : ∀ z ∈ U, ∃ t ∈ ts, t.1 = z)
    (size : U.card = d) : ∃ k, m.testBit k = true ∧
      ∀ z ∈ U, ∃ t ∈ ts, t.1 = z ∧ t.2.testBit k = true := by
  induction d generalizing ts U m with
  | zero =>
    rw [cut,bne_iff_ne] at pass
    have ex : ∃ k, m.testBit k = true := by
      by_contra! h
      exact pass (Nat.eq_of_testBit_eq fun i => by simp [h i])
    obtain ⟨k,b⟩ := ex
    exact ⟨k,b,by simp [card_eq_zero.mp size]⟩
  | succ d ih =>
    induction ts generalizing U with
    | nil =>
      obtain ⟨z,h⟩ := card_pos.mp (show 0 < U.card by omega)
      obtain ⟨t,a,_⟩ := cover z h
      simp at a
    | cons t ts step =>
      rw [cut,Bool.and_eq_true] at pass
      by_cases mem : t.1 ∈ U
      · have rest : ∀ z ∈ U.erase t.1, ∃ s ∈ ts, s.1 = z := by
          intro z h
          obtain ⟨s,a,b⟩ := cover z (mem_of_mem_erase h)
          exact ⟨s,(List.mem_cons.mp a).resolve_left
            (fun e => (mem_erase.mp h).1 (e ▸ b.symm)),b⟩
        obtain ⟨k,b,ex⟩ := ih pass.1 rest (by rw [card_erase_of_mem mem,size];omega)
        rw [Nat.testBit_and,Bool.and_eq_true] at b
        refine ⟨k,b.1,?_⟩
        intro z h
        by_cases eq : z = t.1
        · exact ⟨t,List.mem_cons_self,eq.symm,b.2⟩
        obtain ⟨s,a,u,c⟩ := ex z (mem_erase.mpr ⟨eq,h⟩)
        exact ⟨s,List.mem_cons_of_mem _ a,u,c⟩
      have rest : ∀ z ∈ U, ∃ s ∈ ts, s.1 = z := by
        intro z h
        obtain ⟨s,a,b⟩ := cover z h
        exact ⟨s,(List.mem_cons.mp a).resolve_left
          (fun e => mem (e ▸ b.symm ▸ h)),b⟩
      obtain ⟨k,b,ex⟩ := step pass.2 rest size
      refine ⟨k,b,?_⟩
      intro z h
      obtain ⟨s,a,u,c⟩ := ex z h
      exact ⟨s,List.mem_cons_of_mem _ a,u,c⟩

def rowList (ink w n : ℕ) (p : Tags) : List (ℕ × ℕ) :=
  if n=1 then
    (((edges roots).filter (fun m => !roots.contains m && col ink m != 0))).map
      (fun m => (m,avoid w p fun z => m.testBit z.1.val || col ink m == z.2))
  else if n = 0 ∨ p = [] then [(0,w)] else []

def legal (a b m n : ℕ) := !(a == 1 && b == 1 && m == n)

def test (ink : ℕ) (pool : CellList) (a b c d : ℕ) (D : Kit) : Bool :=
  let (w,p,q,r) := D
  let holes := dropList pool D
  let x := rowList ink w a p
  let y := rowList ink w b q
  let z := rowList ink w c r
  kitOK pool a b c D &&
    x.all fun i => y.all fun j => !legal a b i.1 j.1 ||
      z.all fun l => !legal a c i.1 l.1 || !legal b c j.1 l.1 ||
        cut (w &&& i.2 &&& j.2 &&& l.2) d holes

end EFL13M33Three.QuadNine.OddTwo.Small
