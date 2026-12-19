module
public import EFL13.Literal
public import EFL13.Quick.PopCount
/-!
# `EFLLiteral.Valid` met getallen

Elke lijn wordt een keer omgezet in een masker; daarna rekent de kern alleen nog met getallen.
-/
@[expose] public section
namespace EFLLiteral
open Finset EFLPairs EFLQuick EFLMask
namespace Quick

instance : Std.Commutative Nat.lor := ⟨Nat.or_comm⟩
instance : Std.Associative Nat.lor := ⟨Nat.or_assoc⟩
/-- masker van een verzameling -/
noncomputable def ms (L : Line 13) : Nat := Finset.fold Nat.lor 0 (fun i : Fin 13 => Nat.pow 2 i.val) L
noncomputable def pairOK (S : List Nat) (B p : Nat) : Bool :=
  Bool.rec (anyL (fun s => Nat.beq (Nat.land p s) p) S) true (has B p)
def points : List (Nat × List Nat) := [(1,[0]),(2,[0,1]),(3,[0,1,2]),(4,[0,1,2,3]),(5,[0,1,2,3,4]),(6,[0,1,2,3,4,5]),
  (7,[0,1,2,3,4,5,6]),(8,[0,1,2,3,4,5,6,7]),(9,[0,1,2,3,4,5,6,7,8]),(10,[0,1,2,3,4,5,6,7,8,9]),
  (11,[0,1,2,3,4,5,6,7,8,9,10]),(12,[0,1,2,3,4,5,6,7,8,9,10,11])]
noncomputable def table (S : List Nat) (R : List (Nat × Nat)) : Bool :=
  (fun B => Bool.rec false (Bool.rec false (allL (fun x => allL (fun y => pairOK S B (two x.1 y)) x.2) points) (allL (has B) S)) (lay R 0))
    (bag (R.map Prod.fst))

theorem bit_ms (L : Line 13) (j : Nat) : (ms L).testBit j = true ↔ ∃ x ∈ L, x.val = j := by
  induction L using Finset.induction_on with
  | empty => simp [ms]
  | insert a L ha ih =>
    rw [ms, Finset.fold_insert ha]
    change (2^a.val ||| ms L).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp
theorem ms_decode (L : Line 13) : decode 13 (ms L) = L := by
  ext x
  rw [mem_decode, bit_ms]
  exact ⟨fun ⟨y, hy, e⟩ => Fin.ext e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
theorem ms_lt (L : Line 13) : ms L < 2^13 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (ms L).testBit i with
  | false => rfl
  | true => obtain ⟨x, _, rfl⟩ := (bit_ms L i).mp h; omega
theorem ms_inj {L M : Line 13} (h : ms L = ms M) : L = M := by rw [← ms_decode L, h, ms_decode]

theorem pair_point : ∀ x y : Fin 13, y < x → ∃ v ∈ points, v.1 = x.val ∧ y.val ∈ v.2 := by decide +kernel
end Quick

noncomputable def quick {k : ℕ} (S : Fin k → Line 13) (rows : List (Line 13 × Fin 13)) : Bool :=
  Quick.table ((List.finRange k).map fun i => Quick.ms (S i)) (rows.map fun r => (Quick.ms r.1, r.2.val))

/-- Wie de toets op getallen doorstaat, is een geldige tabel. -/
theorem of_quick {k : ℕ} {S : Fin k → Line 13} {rows : List (Line 13 × Fin 13)} (h : quick S rows = true) : Valid S rows := by
  obtain ⟨h1, h⟩ := and_rec h
  obtain ⟨h2, h3⟩ := and_rec h
  rw [allL_iff] at h2 h3
  have inRows {m : Nat} (q : has (bag ((rows.map fun r => (Quick.ms r.1, r.2.val)).map Prod.fst)) m = true) :
      ∃ r ∈ rows, Quick.ms r.1 = m := by
    rw [bag_iff, List.map_map] at q
    obtain ⟨r, hr, e⟩ := List.mem_map.mp q
    exact ⟨r, hr, e⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain ⟨r, hr, e⟩ := inRows (h2 (Quick.ms (S i)) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    exact ⟨r, hr, Quick.ms_inj e⟩
  · have main : ∀ x y : Fin 13, y < x → (∀ i, ¬(x ∈ S i ∧ y ∈ S i)) → ∃ r ∈ rows, r.1 = {x,y} := by
      intro x y lt free
      obtain ⟨v, hv, e, hy⟩ := Quick.pair_point x y lt
      have t := (allL_iff _ _).mp (h3 v hv) y.val hy
      rw [e] at t
      rcases or_rec t with t | t
      · obtain ⟨r, hr, e⟩ := inRows t
        refine ⟨r, hr, ?_⟩
        rw [← Quick.ms_decode r.1, e, decode_two]
      · obtain ⟨s, hs, e⟩ := (anyL_iff _ _).mp t
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
        have e : two x.val y.val &&& Quick.ms (S i) = two x.val y.val := Nat.eq_of_beq_eq_true e
        have sub := subset_decode (n := 13) e
        rw [decode_two, Quick.ms_decode] at sub
        exact absurd ⟨sub (by simp), sub (by simp)⟩ (free i)
    intro x y ne free
    rcases lt_or_gt_of_ne ne with lt | lt
    · obtain ⟨r, hr, e⟩ := main y x lt fun i h => free i h.symm
      exact ⟨r, hr, by rw [e, pair_comm]⟩
    · exact main x y lt free
  · have pw := (lay_ok _ (by
      intro r hr
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      exact Quick.ms_lt a.1) 0 h1).2
    rw [List.pairwise_map] at pw
    intro r hr t ht e
    by_cases q : r = t
    · exact Or.inl (by rw [q])
    · right
      have := pw_mem (R := fun r t : Line 13 × Fin 13 => r.2.val = t.2.val → Quick.ms r.1 &&& Quick.ms t.1 = 0)
        (fun a b f g => by rw [Nat.and_comm]; exact f g.symm) pw r hr t ht q (congrArg Fin.val e)
      rw [← Quick.ms_decode r.1, ← Quick.ms_decode t.1]
      exact (disjoint_decode (Quick.ms_lt r.1)).mpr this
end EFLLiteral
