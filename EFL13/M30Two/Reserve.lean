module
public import EFL13.M30Two.Degrees
public import EFL13.M30Two.GroupCover
@[expose] public section
namespace EFLM30Two.Reserve
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs EFLRestColours EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset

private theorem extra (A : Family) (S : Line) (k : Nat) (ok : EFLCritical.Colorable A k) :
    EFLCritical.Colorable (A ∪ {S}) (k+1) := by
  obtain ⟨c,bnd,proper⟩ := ok
  let d (L : Line) := if L = S then k else c L
  have rest (L : Line) (l : L ∈ A ∪ {S}) (n : L ≠ S) := (mem_union.mp l).resolve_right (fun hs => n (mem_singleton.mp hs))
  refine ⟨d,fun L l => ?_,fun L l M m ne hit => ?_⟩
  · by_cases s : L=S
    · simp [d,s]
    · simpa [d,s] using (bnd _ (rest _ l s)).trans (Nat.lt_succ_self _)
  · by_cases a : L=S <;> by_cases b : M=S
    · exact False.elim (ne (a.trans b.symm))
    · simpa [d,a,b] using (bnd _ (rest _ m b)).ne'
    · simpa [d,a,b] using (bnd _ (rest _ l a)).ne
    · simpa [d,a,b] using proper _ (rest _ l a) _ (rest _ m b) ne hit

structure Plan where
  quad : Nat
  support : Nat
  fixed : List Nat
  tail : List Edge

def baseDegree (K : List Nat) (x : Point) :=
  (12 - deg ((rawFamily K).filter (·.card=2)) x - 3*deg ((rawFamily K).filter (·.card=4)) x)/2

def Plan.ok (K : List Nat) (p : Plan) : Prop :=
  let v := decode 13 p.quad
  let s := decode 13 p.support
  let fixed := rawFamily p.fixed
  rawFamily K ⊆ {v} ∪ family p.tail ∪ fixed ∧
  (∀ L ∈ fixed, L ⊆ s) ∧ (∀ L ∈ fixed, ∀ M ∈ fixed, L ≠ M → Disjoint L M) ∧
  s.card ≥ 4 ∧ v ≠ s ∧ s ∉ family p.tail ∧ (∀ L ∈ rawFamily K, L.card ≤ 4) ∧
  peelOK (fun x => baseDegree K x + (decide (x∈v)).toNat) s p.tail = true
instance (K : List Nat) (p : Plan) : Decidable (p.ok K) := by unfold Plan.ok; infer_instance

theorem Plan.sound {Q : Family} (g : EFLLeeg15.Lineair Q) {K : List Nat}
    (sk : Q.filter (fun L => L.card ≠ 3) = rawFamily K) (few : count Q 3 ≤ 20)
    (p : Plan) (ok : p.ok K) : EFL13Completion.Colorable Q := by
  let T := EFLM30Two.threeLines Q
  let v := decode 13 p.quad
  let s := decode 13 p.support
  obtain ⟨cover,sub,ind,big,ne,notTail,capFixed,cert⟩ := ok
  have memK {L} (l : L ∈ Q) (h : L.card ≠ 3) : L ∈ rawFamily K := sk ▸ mem_filter.mpr ⟨l,h⟩
  have cap (L) (l : L ∈ Q) : L.card ≤ 4 := by
    by_cases h : L.card = 3
    · omega
    · exact capFixed _ (memK l h)
  have byRank (k : Nat) (h : k ≠ 3) : Q.filter (·.card=k) = (rawFamily K).filter (·.card=k) := by
    rw [← sk,filter_filter]
    ext L
    simp only [mem_filter]
    exact ⟨fun ⟨m,e⟩ => ⟨m,fun eq => h (e.symm.trans eq),e⟩,fun ⟨m,_,e⟩ => ⟨m,e⟩⟩
  have budget (x : Point) : deg T x ≤ baseDegree K x := by
    have raw := EFLM30Two.point_budget g cap x
    unfold EFLMixedPairs.pairs EFLM30Two.cuts at raw
    rw [byRank 2 (by decide),byRank 4 (by decide)] at raw
    let a := deg ((rawFamily K).filter (·.card=2)) x
    let b := deg ((rawFamily K).filter (·.card=4)) x
    change a + 2 * deg T x + 3*b = 12 at raw
    change deg T x ≤ (12 - a - 3*b)/2
    omega
  have dv (x : Point) : deg (T ∪ {v}) x ≤ baseDegree K x + (decide (x∈v)).toNat := by
    have b := budget x
    have hi := card_union_le (incident T x) (incident ({v} : Family) x)
    unfold deg incident at *
    rw [filter_union]
    by_cases h : x ∈ v <;> simpa [filter_singleton,h] using (hi.trans (Nat.add_le_add_right b _))
  have small : EFLCritical.Colorable T 10 := by
    obtain ⟨c,pr,_⟩ := EFL13TriplePalette.triples_paired 10 (by decide) T
      (fun L l M m => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1)
      (fun _ m => (mem_filter.mp m).2) few
    let d (L : Line) := if h : L ∈ T then (c ⟨L,h⟩).val else 0
    refine ⟨d,fun L l => by simp [d,l],fun L l M m diff hit eq => ?_⟩
    have same : c ⟨L,l⟩ = c ⟨M,m⟩ := Fin.ext (by simpa [d,l,m] using eq)
    exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (pr ⟨L,l⟩ ⟨M,m⟩ (fun e => diff (congrArg Subtype.val e)) same).2)
  obtain ⟨c,bd,pr⟩ := extra _ s 11 (extra _ v 10 small)
  have painted : EFLCritical.Colorable ((T ∪ {v}) ∪ {s}) 13 := ⟨c,fun L l => (bd L l).trans (by decide),pr⟩
  apply split_support Q (T ∪ {v}) (family p.tail) (rawFamily p.fixed) s _ sub ind _ (peel_color _ _ dv s painted p.tail cert)
  · intro L l
    by_cases h : L.card = 3
    · exact .inl (mem_union_left _ (mem_filter.mpr ⟨l,h⟩))
    · rcases mem_union.mp (cover (memK l h)) with a | b
      · rcases mem_union.mp a with a | a
        · exact .inl (mem_union_right _ a)
        · exact .inr (.inl a)
      · exact .inr (.inr b)
  · intro L l eq
    subst L
    rcases mem_union.mp l with a | b
    · rcases mem_union.mp a with t | v'
      · have : s.card = 3 := (mem_filter.mp t).2
        change 4 ≤ s.card at big;omega
      · exact ne (mem_singleton.mp v').symm
    · exact notTail b
def Sol (K : List Nat) := ∀ Q : Family, EFLLeeg15.Lineair Q →
  Q.filter (fun L => L.card ≠ 3) = rawFamily K → count Q 3 ≤ 20 → EFL13Completion.Colorable Q
end EFLM30Two.Reserve
