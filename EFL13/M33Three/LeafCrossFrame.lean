module
public import EFL13.M33Three.LeafCrossRealize
public import EFL13.PairCompletion
public import EFL13.MaskBridge
@[expose] public section

namespace EFL13M33Three.Cross.Grid
open Finset EFL13Geometry EFL13Completion EFLMask

abbrev Pt := Fin 13

structure Frame where
  x : Pt
  y : Pt
  z : Pt
  lab : Pt ↪ Pt
  lx : lab x = 11
  ly : lab y = 12
  lz : lab z = 10

namespace Frame
variable {Q : Family} {L M : Line} {p q : Pt} {h : Bool}

def hub (g : Frame) (h : Bool) := if h then g.y else g.x
def pivot (g : Frame) : Line := {g.x,g.y,g.z}
def out (g : Frame) (L : Line) := (L.erase g.x).erase g.y
def code (g : Frame) (L : Line) := mask ((g.out L).map g.lab)
def limb (g : Frame) (L : Line) (h : Bool) := L ≠ g.pivot ∧ L.card = 3 ∧ g.hub h ∈ L

theorem same (lin : Linear Q) (l : L ∈ Q) (m : M ∈ Q) (ne : p ≠ q)
    (a : p ∈ L) (b : q ∈ L) (c : p ∈ M) (d : q ∈ M) : L = M := by
  by_contra no
  exact ne (card_le_one.mp (lin _ l _ m no) _ (mem_inter.mpr ⟨a,c⟩) _ (mem_inter.mpr ⟨b,d⟩))

variable (g : Frame)

theorem xy : g.x ≠ g.y := by
  intro e
  have t := congrArg g.lab e
  rw [g.lx,g.ly] at t
  contradiction

theorem outside : p ∈ g.out L ↔ p ∈ L ∧ p ≠ g.x ∧ p ≠ g.y := by
  simp only [out,mem_erase]
  exact ⟨fun ⟨i,j,k⟩ => ⟨k,j,i⟩,fun ⟨i,j,k⟩ => ⟨k,j,i⟩⟩

theorem small (a : p ≠ g.x) (b : p ≠ g.y) : (g.lab p).val < 11 := by
  have ha : (g.lab p).val ≠ 11 := fun e => a (g.lab.injective (by rw [g.lx];exact Fin.ext e))
  have hb : (g.lab p).val ≠ 12 := fun e => b (g.lab.injective (by rw [g.ly];exact Fin.ext e))
  omega

theorem bit : (g.code L).testBit (g.lab p).val = true ↔ p ∈ g.out L := by
  rw [code,testBit_mask]
  exact (mem_map' _).trans (mem_map' _)

theorem findBit {i : Nat} (h : (g.code L).testBit i = true) :
    ∃ p ∈ g.out L, (g.lab p).val = i := by
  obtain ⟨r,m,e⟩ := mem_map.mp ((testBit_mask _ _).mp h)
  obtain ⟨a,k,rfl⟩ := mem_map.mp m
  exact ⟨a,k,e⟩

theorem bound (L : Line) : g.code L < 2048 := by
  have eq : g.code L % 2^11 = g.code L := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases h : (g.code L).testBit i = true
    · obtain ⟨p,m,rfl⟩ := g.findBit h
      obtain ⟨_,x,y⟩ := g.outside.mp m
      simp [g.small x y]
    · simp [h]
  exact eq ▸ (Nat.mod_lt (g.code L) (Nat.two_pow_pos 11) : g.code L % 2^11 < 2048)

theorem uncode (eq : g.code L = g.code M) : g.out L = g.out M :=
  Finset.map_injective g.lab (mask_injective eq)

theorem bigEq (lin : Linear Q) (l : L ∈ Q) (m : M ∈ Q)
    (size : 2 ≤ (g.out L).card) (eq : g.code L = g.code M) : L = M := by
  by_contra ne
  have h : g.out L ⊆ L ∩ M := by
    intro p hp
    exact mem_inter.mpr ⟨(g.outside.mp hp).1,(g.outside.mp (g.uncode eq ▸ hp)).1⟩
  have := (card_le_card h).trans (lin L l M m ne)
  omega

end Frame
end EFL13M33Three.Cross.Grid
