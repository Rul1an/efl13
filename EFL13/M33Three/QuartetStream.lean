module
public import EFL13.M33Three.ExtraPaletteQuartet
public import EFL13.M33Three.TriangleStream
@[expose] public section
namespace EFL13M33Three.Triangle.Packed

/-- After fixing the first three indices, consume the three remaining matrix rows one field at a time. -/
def fourth (width mask base : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, a,b,c =>
    (match decodeField (a &&& mask), decodeField (b &&& mask), decodeField (c &&& mask) with
    | some x,some y,some z => base &&& x &&& y &&& z != 0
    | _,_,_ => true) && fourth width mask base n (a >>> width) (b >>> width) (c >>> width)

private theorem fourth_at {w mask base n a b c i : Nat} (hi : i<n)
    (ok : fourth w mask base n a b c=true) :
    (match decodeField ((a >>> (w*i)) &&& mask), decodeField ((b >>> (w*i)) &&& mask),
       decodeField ((c >>> (w*i)) &&& mask) with
    | some x,some y,some z => base &&& x &&& y &&& z != 0
    | _,_,_ => true)=true := by
  induction n generalizing i a b c with
  | zero => omega
  | succ n ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      cases ha : decodeField (a &&& mask) <;>
        cases hb : decodeField (b &&& mask) <;>
        cases hc : decodeField (c &&& mask) <;>
        simp_all only
    | succ i =>
      have h := ih (i:=i) (by omega) tail
      simpa only [Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm (w*i) w] using h

def quartetTail (n : Nat) (m : Matrix) (i j k : Nat) :=
  match entry m i j,entry m i k,entry m j k with
  | some ij,some ik,some jk =>
    let off := m.width*(k+1)
    fourth m.width (2^m.width-1) (ij &&& ik &&& jk) (n-(k+1))
      (m.rows[i]! >>> off) (m.rows[j]! >>> off) (m.rows[k]! >>> off)
  | _,_,_ => true

theorem quartetTail_at {n : Nat} {m : Matrix} {i j k l : Nat} (kl : k<l) (ln : l<n)
    (ok : quartetTail n m i j k=true) :
    quartetOK (entry m i j) (entry m i k) (entry m i l) (entry m j k) (entry m j l) (entry m k l)=true := by
  cases h₁ : entry m i j with
  | none => simp [quartetOK]
  | some x =>
    cases h₂ : entry m i k with
    | none => simp [quartetOK]
    | some y =>
      cases h₃ : entry m j k with
      | none => cases entry m i l <;> rfl
      | some z =>
        simp only [quartetTail,h₁,h₂,h₃] at ok
        have h := fourth_at (i:=l-(k+1)) (by omega : l-(k+1)<n-(k+1)) ok
        have off : m.width*(k+1) + m.width*(l-(k+1)) = m.width*l := by
          rw [← Nat.mul_add]; congr 1; omega
        simp only [← Nat.shiftRight_add,off] at h
        change (match entry m i l,entry m j l,entry m k l with
          | some a,some b,some c => x &&& y &&& z &&& a &&& b &&& c != 0
          | _,_,_ => true)=true at h
        have swap (a z : Nat) : x &&& y &&& a &&& z=x &&& y &&& z &&& a := by
          rw [Nat.and_assoc (x &&& y) a z,Nat.and_comm a z,← Nat.and_assoc]
        cases ea : entry m i l <;> cases eb : entry m j l <;> cases ec : entry m k l <;>
          first | rfl | (simp only [quartetOK]; rw [swap _ z]; simpa only [ea,eb,ec] using h)

def quartetBlock (n : Nat) (m : Matrix) (i j : Nat) :=
  (List.range' (j+1) (n-(j+1))).all (fun k => quartetTail n m i j k)

theorem quartetBlock_at {n : Nat} {m : Matrix} {i j k l : Nat} (jk : j<k) (kl : k<l) (ln : l<n)
    (ok : quartetBlock n m i j=true) :
    quartetOK (entry m i j) (entry m i k) (entry m i l) (entry m j k) (entry m j l) (entry m k l)=true := by
  exact quartetTail_at kl ln (List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
end EFL13M33Three.Triangle.Packed
