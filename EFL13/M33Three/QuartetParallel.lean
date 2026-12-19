module
public import EFL13.M33Three.QuartetLanes
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Lanes

structure Row where
  active : Nat
  payload : Nat
deriving Inhabited

def agrees (w : Nat) (m : Matrix) (r : Row) (i j : Nat) : Bool :=
  match entry m i j with
  | none => true
  | some v => r.active.testBit (w*j) && ((r.payload >>> (w*j)) &&& (2^w-1) == v)

def parallel (h t cut base : Nat) (r s u : Row) : Bool :=
  let w := 2^h
  let active := (r.active &&& s.active &&& u.active) >>> (w*cut)
  let hits := tile w t base &&& r.payload &&& s.payload &&& u.payload
  decide (base<2^w) && ((spread h hits >>> (w*cut)) &&& active == active)

private theorem extract {w i d v k : Nat} {m : Matrix} {r : Row}
    (eq : entry m i d=some v) (ok : agrees w m r i d=true)
    (lt : k<w) (hit : r.payload.testBit (w*d+k)=true) : v.testBit k=true := by
  simp only [agrees,eq,Bool.and_eq_true,beq_iff_eq] at ok
  rw [← ok.2,Nat.testBit_and,Nat.testBit_shiftRight,hit,Nat.testBit_two_pow_sub_one]
  simp [lt]

private theorem alive {w i d v : Nat} {m : Matrix} {r : Row}
    (eq : entry m i d=some v) (ok : agrees w m r i d=true) :
    r.active.testBit (w*d)=true := by
  simp only [agrees,eq,Bool.and_eq_true] at ok
  exact ok.1

theorem parallel_at {m : Matrix} {h t cut a b c d base x y z : Nat} {r s u : Row}
    (ad : entry m a d=some x) (bd : entry m b d=some y) (cd : entry m c d=some z)
    (ra : agrees (2^h) m r a d=true) (rb : agrees (2^h) m s b d=true)
    (rc : agrees (2^h) m u c d=true) (after : cut≤d) (hd : d<2^t)
    (ok : parallel h t cut base r s u=true) : base &&& x &&& y &&& z ≠ 0 := by
  simp only [parallel,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have btest := congrArg (fun v : Nat => v.testBit (2^h*(d-cut))) ok.2
  have off : 2^h*cut+2^h*(d-cut)=2^h*d := by rw [← Nat.mul_add,Nat.add_sub_of_le after]
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,off,alive ad ra,alive bd rb,alive cd rc,
    Bool.and_true] at btest
  obtain ⟨k,lt,bits⟩ := source btest
  simp only [Nat.testBit_and,Bool.and_eq_true,tile_bit ok.1 lt t d hd] at bits
  have hit : (base &&& x &&& y &&& z).testBit k=true := by
    simp only [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨bits.1.1.1,extract ad ra lt bits.1.1.2⟩,extract bd rb lt bits.1.2⟩,extract cd rc lt bits.2⟩
  intro zero
  simp [zero] at hit
end EFL13M33Three.Triangle.Packed.Lanes
