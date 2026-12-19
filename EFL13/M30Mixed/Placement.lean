module
public import EFL13.M30Mixed.Sites
public import EFL13.M30Mixed.Plan
public import EFL13.M30Two.Fast
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLMixedPairs EFLRestColours EFLMask

def fives := (List.range 8192).filter (fun k => k.bitIndices.length == 5)

theorem five_mem {F : Line} (five : F.card = 5) : mask F ∈ fives := by
  have eq : (mask F).bitIndices.toFinset = F.map Fin.valEmbedding := by
    simpa [mask] using (Finset.toFinset_bitIndices_sum_two_pow (F.map Fin.valEmbedding))
  have card := congrArg Finset.card eq
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup,card_map,five] at card
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (mask_lt F),beq_iff_eq.mpr card⟩

def choices (es : List Nat) (q : Nat) (sites : List Site) := fives.filter fun f =>
  EFLM30Two.Pivot.few (EFLM30Two.Pivot.common q f) &&
  es.all (fun e => e &&& f != e) && sites.all (fun s => s.passes q f)

def GraphSol (P : Family) := ∀ Q : Family, EFLLeeg15.Lineair Q → (∀ L ∈ Q, L.card ≤ 5) →
  count Q 4 = 1 → count Q 5 = 1 → count Q 3 ≤ 18 → pairs Q = P → EFL13Completion.Colorable Q

theorem graph_of_placements (es : List Nat) (q : Nat) (sites : List Site)
    (quad : decode 13 q = oddSites (rawFamily es))
    (ok : sites.all (fun s => decide (s.Valid (insert (decode 13 q) (rawFamily es)))) = true)
    (all : ∀ f ∈ choices es q sites, Sol (es ++ [q,f])) : GraphSol (rawFamily es) := by
  intro Q g cap q1 f1 few pairEq
  obtain ⟨U,uu⟩ := card_eq_one.mp q1
  obtain ⟨F,ff⟩ := card_eq_one.mp f1
  have ⟨uQ,sz4⟩ := mem_filter.mp (uu ▸ mem_singleton_self U : U ∈ Q.filter (·.card=4))
  have ⟨fQ,sz5⟩ := mem_filter.mp (ff ▸ mem_singleton_self F : F ∈ Q.filter (·.card=5))
  have qEq : decode 13 q = U := quad.trans (pairEq ▸ forced_quad g cap uu)
  have fne : F ≠ U := fun e => by rw [e,sz4] at sz5; contradiction
  have notP : F ∉ rawFamily es := by
    rw [← pairEq]
    exact fun m => by have h := (mem_filter.mp m).2; omega
  have sk : Q.filter (fun L => L.card ≠ 3) = insert F (insert U (rawFamily es)) := by
    rw [← pairEq]
    ext L
    simp only [mem_filter,mem_insert,pairs]
    constructor
    · rintro ⟨m,sz⟩
      have lo := g.size _ m
      have hi := cap _ m
      rcases (show L.card=2 ∨ L.card=4 ∨ L.card=5 by omega) with a|a|a
      · exact .inr (.inr ⟨m,a⟩)
      · exact .inr (.inl (mem_singleton.mp (uu ▸ mem_filter.mpr ⟨m,a⟩)))
      · exact .inl (mem_singleton.mp (ff ▸ mem_filter.mpr ⟨m,a⟩))
    · rintro (rfl|rfl|⟨m,h⟩)
      · exact ⟨fQ,by omega⟩
      · exact ⟨uQ,by omega⟩
      · exact ⟨m,by omega⟩
  have allowed : mask F ∈ choices es q sites := by
    apply List.mem_filter.mpr
    refine ⟨five_mem sz5,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩⟩
    · rw [EFLM30Two.Pivot.fast_valid,decide_eq_true_iff,decode_mask,qEq]
      exact g.linear U uQ F fQ fne.symm
    · apply List.all_eq_true.mpr
      intro e he
      have old : decode 13 e ∈ pairs Q := pairEq ▸ EFLM30Two.mem_raw.mpr ⟨e,he,rfl⟩
      obtain ⟨inQ,two⟩ := mem_filter.mp old
      apply bne_iff_ne.mpr
      intro subset
      have inc : decode 13 e ⊆ F := by
        intro x hx
        have h := congrArg (fun m : Nat => m.testBit x.val) subset
        have bit := (mem_filter.mp hx).2
        have b : (mask F).testBit x.val = true := by simpa [Nat.testBit_and,bit] using h
        exact (decode_mask F) ▸ mem_filter.mpr ⟨mem_univ _,b⟩
      have le := g.linear _ inQ F fQ (fun eq => by rw [eq,sz5] at two; contradiction)
      rw [inter_eq_left.mpr inc,two] at le
      omega
    · apply List.all_eq_true.mpr
      intro s hs
      apply passes_of_space g (qEq ▸ uQ) (qEq ▸ sz4)
        (by simpa using fQ) (by simpa using sz5)
        (by simpa [qEq,fne] using notP) (by simpa [qEq] using sk)
        (of_decide_eq_true (List.all_eq_true.mp ok s hs))
  apply all _ allowed Q g _ few
  simpa [rawFamily,List.toFinset_append,qEq,insert_comm,union_comm] using sk

end EFLM30Mixed
