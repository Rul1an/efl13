module
public import EFL13.M30Two.Complement
public import EFL13.M30Two.Colour
@[expose] public section
namespace EFLM30Two
open Finset EFL13Geometry EFL13Completion EFLRestColours EFLK8ColourScan EFLMask EFLM22Eleven

def State (known possible : List Nat) : Prop :=
  ∀ Q : Family, EFLLeeg15.Lineair Q → rawFamily known ⊆ Q →
    Q ⊆ rawFamily (known ++ possible) → Colorable Q

theorem mem_raw {ms : List Nat} {L : Line} :
    L ∈ rawFamily ms ↔ ∃ m ∈ ms, decode 13 m = L := by simp [rawFamily]
theorem grow {xs ys : List Nat} (sub : ∀ n ∈ xs, n ∈ ys) : rawFamily xs ⊆ rawFamily ys := by
  intro L h
  obtain ⟨m,hm,rfl⟩ := mem_raw.mp h
  exact mem_raw.mpr ⟨m,sub m hm,rfl⟩

theorem leaf (known possible : List Nat) (c : Nat)
    (ok : rowsOK [(known++possible,c)] = true) : State known possible := by
  intro _ _ _ h
  exact restrict h (painted_of _ ok _ (List.mem_cons_self ..))

def fits (x y : Fin 13) (m : Nat) := m.testBit x.val && m.testBit y.val
def next (m : Nat) (possible : List Nat) := possible.filter (fun n =>
  decide (((decode 13 m) ∩ (decode 13 n)).card ≤ 1))

theorem split (x y : Fin 13) (xy : x ≠ y) (known possible : List Nat)
    (free : known.any (fits x y) = false)
    (kids : ∀ m ∈ possible.filter (fits x y), State (m::known) (next m possible)) :
    State known possible := by
  intro Q g fixed incl
  obtain ⟨L,hL,hx,hy⟩ := g.cover x y xy
  obtain ⟨m,hm,em⟩ := mem_raw.mp (incl hL)
  subst L
  have fit : fits x y m = true := Bool.and_eq_true_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  have hp : m ∈ possible := (List.mem_append.mp hm).resolve_left (fun h => by
    have := List.any_eq_true.mpr ⟨m,h,fit⟩
    rw [free] at this
    contradiction)
  apply kids m (List.mem_filter.mpr ⟨hp,fit⟩) Q g
  · intro N hN
    obtain ⟨j,hj,rfl⟩ := mem_raw.mp hN
    rcases List.mem_cons.mp hj with rfl | old
    · exact hL
    · exact fixed (mem_raw.mpr ⟨_,old,rfl⟩)
  · intro N hN
    obtain ⟨n,hn,rfl⟩ := mem_raw.mp (incl hN)
    by_cases same : decode 13 n = decode 13 m
    · exact mem_raw.mpr ⟨m,List.mem_append_left _ (List.mem_cons_self ..),same.symm⟩
    rcases List.mem_append.mp hn with old | avail
    · exact mem_raw.mpr ⟨n,List.mem_append_left _ (List.mem_cons_of_mem _ old),rfl⟩
    · have small := g.linear _ hL _ hN (Ne.symm same)
      exact mem_raw.mpr ⟨n,List.mem_append_right _ (List.mem_filter.mpr ⟨avail,decide_eq_true small⟩),rfl⟩

def candidates (K : List Nat) := ((pool.filter (fun t => !t.pair)).map Tile.mask).filter
    (fun n => K.all (fun m => decide (((decode 13 m) ∩ (decode 13 n)).card ≤ 1)))

theorem fixed_color {K : List Nat} (sol : State K (candidates K)) {Q : Family}
    (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk K) : Colorable Q := by
  have fixed (m) (hm : m ∈ K) : decode 13 m ∈ Q.filter (fun L => L.card ≠ 3) := by
    rw [sk]
    exact EFLLeeg15.mem_sk.mpr ⟨m,hm,rfl⟩
  apply sol Q g
  · intro L hl
    obtain ⟨m,hm,rfl⟩ := mem_raw.mp hl
    exact (mem_filter.mp (fixed m hm)).1
  · intro L hl
    by_cases tri : L.card = 3
    · have lineEq : decode 13 (encode L).mask = L := encode_line L
      refine mem_raw.mpr ⟨_,List.mem_append_right _ (List.mem_filter.mpr ⟨?_,?_⟩),lineEq⟩
      · apply List.mem_map.mpr
        exact ⟨encode L,List.mem_filter.mpr ⟨encode_mem_pool (Or.inr tri),by
          simp only [Bool.not_eq_true'];apply Bool.eq_false_of_not_eq_true;intro h
          have := (encode_pair L).mp h;omega⟩,rfl⟩
      · apply List.all_eq_true.mpr
        intro m hm
        rw [lineEq]
        have h := mem_filter.mp (fixed m hm)
        exact decide_eq_true (g.linear _ h.1 _ hl (fun eq => h.2 (eq ▸ tri)))
    · have hk : L ∈ EFLLeeg15.sk K := sk ▸ mem_filter.mpr ⟨hl,tri⟩
      obtain ⟨m,hm,rfl⟩ := EFLLeeg15.mem_sk.mp hk
      exact mem_raw.mpr ⟨m,List.mem_append_left _ hm,rfl⟩

end EFLM30Two
