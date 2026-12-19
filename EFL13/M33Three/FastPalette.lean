module
public import EFL13.M33Three.PackedInk
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.FastPalette
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset

/-- Bits in each forbidden set refer to positions in the fixed base, not to colours. -/
def blocks (base : List Nat) (mask : Nat) (ok : Nat → Bool) :=
  base.zipIdx.all (fun r => ok r.1 || mask.testBit r.2)

def compatible (x y : Nat) := x == y || x &&& y == 0
def removable (x y : Nat) := y &&& x == 0 || y &&& x == y

structure Table where
  fixed : Array Nat
  extra : Array Nat

def cert (core base : List Nat) (xs : Array Nat) (t : Table) :=
  (base.toFinset == (MaskCompletion.filled core).toFinset) &&
  base.all (fun x => decide (2 ≤ (line x).card)) &&
  base.zipIdx.all (fun r => blocks base t.fixed[r.2]! (compatible r.1)) &&
  (List.range xs.size).all (fun i => blocks base t.extra[i]! (removable xs[i]!))

def col (w i : Nat) := Fin.ofNat 13 (nibble w i)
def fits (base : List Nat) (n : Nat) (t : Table) (w : Ink) (classes : Array Nat) :=
  base.zipIdx.all (fun r =>
    let group := classes[(col w.1 r.2).val]!
    group.testBit r.2 && t.fixed[r.2]! &&& group == 0) &&
  (List.range n).all (fun i =>
    let c := nibble w.2 i
    if c < 13 then t.extra[i]! &&& classes[c]! == 0 else true)

private theorem free {base : List Nat} {mask group : Nat} {ok : Nat → Bool}
    (h : blocks base mask ok=true) (zero : mask &&& group=0)
    {r : Nat × Nat} (hr : r ∈ base.zipIdx) (bit : group.testBit r.2=true) :
    ok r.1=true := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h r hr) with pass|bad
  · exact pass
  · have eq := congrArg (fun x : Nat => x.testBit r.2) zero
    simp [Nat.testBit_and,bit,bad] at eq

theorem validate {core base : List Nat} {xs : Array Nat} {t : Table}
    (table : cert core base xs t=true) {w : Ink} {classes : Array Nat}
    (pass : fits base xs.size t w classes=true) : valid core xs (draw base xs.size w)=true := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq] at table
  simp only [fits,Bool.and_eq_true] at pass
  have good (r : Nat × Nat) (hr : r ∈ base.zipIdx) :
      classes[(col w.1 r.2).val]!.testBit r.2=true ∧
      t.fixed[r.2]! &&& classes[(col w.1 r.2).val]! = 0 := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using List.all_eq_true.mp pass.1 r hr
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [batchOK,Bool.and_eq_true,beq_iff_eq,List.all_nil,and_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      apply List.all_eq_true.mpr
      intro y hy
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
      by_cases eq : col w.1 r.2=col w.1 s.2
      · have member := (good s hs).1
        rw [← eq] at member
        have result := free (List.all_eq_true.mp table.1.2 r hr) (good r hr).2 hs member
        exact (show (col w.1 r.2 != col w.1 s.2 || r.1 == s.1 || r.1 &&& s.1 == 0)=true by
          simpa only [eq,bne_self_eq_false,Bool.false_or,compatible] using result)
      · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr eq))))
    · simpa [draw,plan,List.map_map,Function.comp_def] using table.1.1.1
    · apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      have hh : x.1 ∈ base.zipIdx.map Prod.fst := List.mem_map.mpr ⟨x,hx,rfl⟩
      exact List.all_eq_true.mp table.1.1.2 x.1 (by simpa using hh)
  · apply List.all_eq_true.mpr
    intro i hi
    have eq := chosen_draw base (List.mem_range.mp hi) w
    simp only [eq]
    split
    next small =>
      apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      change (col w.1 r.2 != (⟨nibble w.2 i,small⟩ : Fin 13) || r.1 &&& xs[i]! == 0 || r.1 &&& xs[i]! == r.1)=true
      by_cases same : col w.1 r.2=⟨nibble w.2 i,small⟩
      · have member := (good r hr).1
        rw [same] at member
        have zero : t.extra[i]! &&& classes[nibble w.2 i]! = 0 := by
          simpa only [small,ite_true,beq_iff_eq] using List.all_eq_true.mp pass.2 i hi
        have result := free (List.all_eq_true.mp table.2 i hi) zero hr member
        simpa only [same,bne_self_eq_false,Bool.false_or,removable] using result
      · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr same))))
    next => rfl
theorem many {core base : List Nat} {xs : Array Nat} {t : Table}
    (table : cert core base xs t=true) (rs : List (Ink × Array Nat))
    (ok : rs.all (fun r => fits base xs.size t r.1 r.2)=true) :
    (rs.map (fun r => draw base xs.size r.1)).all (valid core xs)=true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact validate table (classes:=x.2) (List.all_eq_true.mp ok _ hx)
end EFL13M33Three.Triangle.Packed.FastPalette
