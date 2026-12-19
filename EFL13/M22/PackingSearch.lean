module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
@[expose] public section

namespace EFLM22Eleven
open Finset

structure Tile where
  mask : Nat
  edges : Nat
  pair : Bool
  deriving DecidableEq

inductive Tree where
  | done
  | split (pivot : Nat) (branches : List (Nat × Tree))

def within (a b : Nat) : Bool := (a &&& b) == a

private theorem within_of_bits {a b : Nat}
    (h : ∀ e, a.testBit e = true → b.testBit e = true) : within a b = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro e
  rw [Nat.testBit_and]
  by_cases ha : a.testBit e = true
  · simp [ha,h e ha]
  · have hf := Bool.eq_false_of_not_eq_true ha
    simp [hf]

def Exact (C : Finset Tile) (left p : Nat) : Prop :=
  (C.filter (fun t => t.pair = true)).card = p ∧
  (∀ t ∈ C, t.edges ≠ 0) ∧
  (∀ t ∈ C, ∀ u ∈ C, t ≠ u → ∀ e, t.edges.testBit e = true → u.edges.testBit e ≠ true) ∧
  (∀ e, left.testBit e = true ↔ ∃ t ∈ C, t.edges.testBit e = true)

def rest (t : Tile) (left : Nat) := left ^^^ t.edges
def cost (t : Tile) : Nat := if t.pair then 1 else 0

private theorem exact_pop {C : Finset Tile} {t : Tile} {left p : Nat}
    (exactCover : Exact C left p) (ht : t ∈ C) :
    Exact (C.erase t) (rest t left) (p - cost t) := by
  obtain ⟨count,nonzero,disjoint,covers⟩ := exactCover
  refine ⟨?_,fun u hu => nonzero u (mem_erase.mp hu).2,
    fun u hu v hv => disjoint u (mem_erase.mp hu).2 v (mem_erase.mp hv).2,?_⟩
  · have remove : (C.erase t).filter (fun u => u.pair = true) =
        (C.filter (fun u => u.pair = true)).erase t := by
      ext u
      simp only [mem_filter, mem_erase, and_assoc]
    rw [remove]
    by_cases h : t.pair = true
    · rw [card_erase_of_mem (mem_filter.mpr ⟨ht,h⟩),count]
      simp [cost,h]
    · have hnot : t ∉ C.filter (fun t => t.pair = true) := fun he => h (mem_filter.mp he).2
      rw [erase_eq_of_notMem hnot,count]
      simp [cost,h]
  · intro e
    by_cases he : t.edges.testBit e = true
    · have hl := (covers e).mpr ⟨t,ht,he⟩
      simp only [rest,Nat.testBit_xor,hl,he,Bool.xor_self,Bool.false_eq_true,false_iff]
      rintro ⟨u,hu,hu'⟩
      obtain ⟨ne,mem⟩ := mem_erase.mp hu
      exact disjoint t ht u mem ne.symm e he hu'
    · have hf := Bool.eq_false_of_not_eq_true he
      simp only [rest,Nat.testBit_xor,hf,Bool.xor_false,covers]
      constructor
      · rintro ⟨u,mem,hu⟩
        exact ⟨u,mem_erase.mpr ⟨fun eq => he (eq ▸ hu),mem⟩,hu⟩
      · rintro ⟨u,mem,hu⟩
        exact ⟨u,(mem_erase.mp mem).2,hu⟩

private theorem exact_empty {C : Finset Tile} {p : Nat} (h : Exact C 0 p) : C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨e,bit⟩ := Nat.exists_testBit_of_ne_zero (h.2.1 t ht)
  have := (h.2.2.2 e).mpr ⟨t,ht,bit⟩
  simp at this

def live (pool : List Tile) (left : Nat) : List Tile :=
  pool.filter (fun t => within t.edges left)

def allowed (e p : Nat) (t : Tile) : Bool :=
  t.edges.testBit e && (! t.pair || decide (0 < p))

/-- The selected pivot must be open. Every live tile covering the pivot
must have a child. A terminal branch binds selected masks to a real witness. -/
def check (witnesses : List (List Nat)) : Nat → Tree → List Tile → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _, _ => false
  | _+1, .done, _, left, p, seen =>
    ((left == 0) && (p == 0)) && witnesses.any (fun w => seen.all (fun m => w.contains m))
  | n+1, .split e bs, pool, left, p, seen =>
    left.testBit e &&
      ((live pool left).filter (allowed e p)).all (fun t =>
        bs.any (fun b => (b.1 == t.mask) &&
          check witnesses n b.2 (live pool left) (rest t left) (p - cost t) (t.mask :: seen)))

theorem check_sound {witnesses : List (List Nat)} {fuel : Nat} {tree : Tree}
    {pool : List Tile} {left p : Nat} {seen : List Nat} {C : Finset Tile}
    (h : check witnesses fuel tree pool left p seen = true)
    (available : ∀ t ∈ C, t ∈ pool) (geometry : Exact C left p) :
    ∃ w ∈ witnesses, (∀ m ∈ seen, m ∈ w) ∧ ∀ t ∈ C, t.mask ∈ w := by
  induction fuel generalizing tree pool left p seen C with
  | zero => simp [check] at h
  | succ n ih =>
    cases tree with
    | done =>
      change (((left == 0) && (p == 0)) && witnesses.any _) = true at h
      obtain ⟨checks,ha⟩ := Bool.and_eq_true_iff.mp h
      have hl := (Bool.and_eq_true_iff.mp checks).1
      have zero : left = 0 := beq_iff_eq.mp hl
      subst left
      have emp := exact_empty geometry
      obtain ⟨w, hw, hw'⟩ := List.any_eq_true.mp ha
      exact ⟨w,hw,fun m hm => List.contains_iff_mem.mp (List.all_eq_true.mp hw' m hm),
        fun t ht => by simp [emp] at ht⟩
    | split e bs =>
      obtain ⟨he,hall⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨t,ht,hbit⟩ := (geometry.2.2.2 e).mp he
      have live_mem (u : Tile) (hu : u ∈ C) : u ∈ live pool left := by
        exact List.mem_filter.mpr ⟨available u hu, within_of_bits (fun j hj => (geometry.2.2.2 j).mpr ⟨u,hu,hj⟩)⟩
      have allow : allowed e p t = true := by
        change t.edges.testBit e && (!t.pair || decide (0 < p)) = true
        by_cases pair : t.pair = true
        · have pp : 0 < p := by
            rw [← geometry.1]
            exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,pair⟩⟩
          simp [hbit,pair,pp]
        · simp [hbit,Bool.eq_false_of_not_eq_true pair]
      have hopts : t ∈ (live pool left).filter (allowed e p) :=
        List.mem_filter.mpr ⟨live_mem t ht,allow⟩
      obtain ⟨b,_,hchild⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall t hopts)
      obtain ⟨_,checked⟩ := Bool.and_eq_true_iff.mp hchild
      obtain ⟨w,hw,hseen,hleft⟩ := ih checked
        (fun u hu => live_mem u (mem_erase.mp hu).2) (exact_pop geometry ht)
      refine ⟨w,hw,fun m hm => hseen m (List.mem_cons_of_mem _ hm),?_⟩
      intro u hu
      by_cases eq : u = t
      · subst u; exact hseen _ (List.mem_cons_self ..)
      · exact hleft u (mem_erase.mpr ⟨eq,hu⟩)

end EFLM22Eleven
