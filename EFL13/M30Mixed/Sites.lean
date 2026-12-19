module
public import EFL13.M30Mixed.Geometry
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLMixedPairs EFLRestColours EFLMask

/-- Fixed data at a point before adjoining the five-point line. -/
structure Site where
  x : Fin 13
  lines : List Nat
  room : Nat

def Site.Valid (B : Family) (s : Site) :=
  incident B s.x = rawFamily s.lines ∧
  s.room = 12 - ∑ L ∈ incident B s.x, (L.card - 1)
instance siteDecidable (B : Family) (s : Site) : Decidable (s.Valid B) := by unfold Site.Valid; infer_instance

def met (m n : Nat) := (m &&& n) != 0
def occupied (ls : List Nat) (m : Nat) := (ls.filter (met m)).length
def Site.passes (s : Site) (q f : Nat) :=
  let hasF := f.testBit s.x.val
  let t := (s.room - if hasF then 4 else 0)/2
  (hasF || decide (5 ≤ occupied s.lines f + t)) &&
  (q.testBit s.x.val || decide (4 ≤ occupied s.lines q + (hasF && met q f).toNat + t))

private theorem met_of {m n : Nat} (h : (decode 13 m ∩ decode 13 n).Nonempty) : met m n = true := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hx
  have hz : (m &&& n).testBit x.val = true := by
    rw [Nat.testBit_and,(mem_filter.mp a).2,(mem_filter.mp b).2]; rfl
  apply bne_iff_ne.mpr
  intro eq
  simp [eq] at hz

private theorem met_bound (ls : List Nat) (m : Nat) :
    (touches (rawFamily ls) (decode 13 m)).card ≤ occupied ls m := by
  have sub : touches (rawFamily ls) (decode 13 m) ⊆ rawFamily (ls.filter (met m)) := by
    intro N h
    obtain ⟨hn,hit⟩ := mem_filter.mp h
    obtain ⟨k,mem,rfl⟩ := EFLM30Two.mem_raw.mp hn
    exact EFLM30Two.mem_raw.mpr ⟨k,List.mem_filter.mpr ⟨mem,met_of hit⟩,rfl⟩
  apply (card_le_card sub).trans
  simpa only [rawFamily,List.length_map,occupied] using
    (List.toFinset_card_le ((ls.filter (met m)).map (decode 13)))

theorem passes_of_space {B Q : Family} (g : EFLLeeg15.Lineair Q) {q f : Nat}
    (quad : decode 13 q ∈ Q) (four : (decode 13 q).card = 4)
    (five : decode 13 f ∈ Q) (card5 : (decode 13 f).card = 5)
    (fresh : decode 13 f ∉ B) (sk : Q.filter (fun L => L.card ≠ 3) = insert (decode 13 f) B)
    {s : Site} (valid : s.Valid B) : s.passes q f = true := by
  let F := decode 13 f
  let D := decode 13 q
  let A := incident B s.x
  have no : F ∉ A := fun m => fresh (mem_filter.mp m).1
  have expansion : incident (insert F B) s.x = if s.x ∈ F then insert F A else A := by
    simp [A,incident,filter_insert]
  have atF : (s.x ∈ F) ↔ f.testBit s.x.val = true := by simp [F,decode]
  have atQ : (s.x ∈ D) ↔ q.testBit s.x.val = true := by simp [D,decode]
  have cap : budget (insert F B) s.x = (s.room - if f.testBit s.x.val then 4 else 0)/2 := by
    unfold budget
    rw [expansion,valid.2]
    by_cases h : s.x ∈ F
    · simp [h,atF.mp h,sum_insert no,show F.card = 5 from card5,A,Nat.sub_sub,Nat.add_comm]
    · simp [h,Bool.eq_false_iff.mpr (fun z => h (atF.mpr z)),A]
  have hitBound (m : Nat) : (touches A (decode 13 m)).card ≤ occupied s.lines m := by
    rw [show A = rawFamily s.lines from valid.1]
    exact met_bound _ _
  apply Bool.and_eq_true_iff.mpr
  constructor
  · by_cases h : s.x ∈ F
    · simp [atF.mp h]
    · have b := outside_need g sk five h
      rw [card5,cap,expansion,ite_eq_right h] at b
      apply Bool.or_eq_true_iff.mpr <| Or.inr <| decide_eq_true <| b.trans (Nat.add_le_add_right (hitBound f) _)
  · by_cases h : s.x ∈ D
    · exact Bool.or_eq_true_iff.mpr (.inl (atQ.mp h))
    · have b := outside_need g sk quad h
      rw [four,cap,expansion] at b
      apply Bool.or_eq_true_iff.mpr <| Or.inr <| decide_eq_true ?_
      have z : (touches A D).card ≤ occupied s.lines q := hitBound q
      by_cases a : s.x ∈ F
      · rw [ite_eq_left a] at b
        by_cases hit : (D ∩ F).Nonempty
        · have ins : touches (insert F A) D = insert F (touches A D) := by simp [touches,filter_insert,hit]
          rw [ins] at b
          have le := card_insert_le F (touches A D)
          simp [atF.mp a,met_of hit] at b ⊢
          omega
        · have ins : touches (insert F A) D = touches A D := by simp [touches,filter_insert,hit]
          rw [ins] at b
          omega
      · rw [ite_eq_right a] at b
        have := hitBound q
        omega
end EFLM30Mixed
