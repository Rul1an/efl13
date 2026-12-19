module
public import EFL13.M25Two.AnkerPlus
@[expose] public section

namespace EFL13M25TwoQuads
open Finset EFL13Geometry
variable {Q : Family} {F : Line}

private theorem choose_reserve (weight : ∑ L ∈ exterior Q F, (L.card-1) = 5) :
    let X := (exterior Q F).filter (fun L => 3 ≤ L.card)
    ∃ B C : Family, X = B ∪ C ∧ B.card ≤ 1 ∧ C.card ≤ 1 ∧
      ∀ L ∈ C, L.card = 3 := by
  let E := exterior Q F
  let X := E.filter (fun L => 3 ≤ L.card)
  have xc : X.card ≤ 2 := by
    have low : ∑ _L ∈ X, 2 ≤ ∑ L ∈ X, (L.card-1) := by
      apply sum_le_sum
      intro L hl
      have := (mem_filter.mp hl).2
      omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at low
    have b := sum_le_sum_of_subset_of_nonneg (filter_subset (fun L : Line => 3 ≤ L.card) E)
      (f := fun L : Line => L.card-1) (fun _ _ _ => Nat.zero_le _)
    change (∑ L ∈ X,(L.card-1)) ≤ ∑ L ∈ E,(L.card-1) at b
    change (∑ L ∈ E,(L.card-1)) = 5 at weight
    omega
  by_cases ne : X.Nonempty
  · obtain ⟨B,hB,large⟩ := exists_max_image X (fun L => L.card) ne
    refine ⟨{B},X.erase B,?_,by simp,?_,?_⟩
    · change X = {B} ∪ X.erase B
      simp [insert_erase hB]
    · rw [card_erase_of_mem hB]
      omega
    · intro L hl
      obtain ⟨ne,hl⟩ := mem_erase.mp hl
      obtain ⟨lE,l3⟩ := mem_filter.mp hl
      have be := (mem_filter.mp hB).1
      have sub : ({L,B} : Family) ⊆ E := insert_subset lE (singleton_subset_iff.mpr be)
      have cap := sum_le_sum_of_subset_of_nonneg sub
        (f := fun L : Line => L.card-1) (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert (by simpa using ne),sum_singleton] at cap
      have h := large L hl
      change (∑ L ∈ E,(L.card-1)) = 5 at weight
      omega
  · have empty : X = ∅ := eq_empty_of_forall_notMem (fun L hl => ne ⟨L,hl⟩)
    refine ⟨∅,∅,?_,by simp,by simp,by simp⟩
    change X = ∅ ∪ ∅
    rw [empty,empty_union]

private theorem reserve_colour {G R : Family} (col : EFLCritical.Colorable G 12)
    (apart : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M) :
    EFLCritical.Colorable (G ∪ R) 13 := by
  obtain ⟨a,bound,proper⟩ := col
  let c (L : Line) := if L ∈ R then 12 else a L
  have inside {L : Line} (h : L ∈ G ∪ R) (n : L ∉ R) : L ∈ G :=
    (mem_union.mp h).resolve_right n
  refine ⟨c, ?_, ?_⟩
  · intro L hl
    by_cases h : L ∈ R
    · simp [c,h]
    · have low := bound L (inside hl h)
      simp [c,h]; omega
  · intro L hl M hm ne meet
    by_cases r : L ∈ R <;> by_cases s : M ∈ R
    · obtain ⟨x,hx⟩ := meet
      exact False.elim (disjoint_left.mp (apart L r M s ne) (mem_inter.mp hx).1 (mem_inter.mp hx).2)
    · have low := bound M (inside hm s)
      simp [c,r,s]; omega
    · have low := bound L (inside hl r)
      simp [c,r,s]; omega
    · simpa [c,r,s] using proper L (inside hl r) M (inside hm s) ne meet

private theorem anchor_weight_five (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p5 : count Q 2 ≤ 5) (q2 : count Q 4 ≤ 2)
    (weight : ∑ L ∈ exterior Q F, (L.card-1) = 5) : EFL13Completion.Colorable Q := by
  let A := anchored Q F
  let E := exterior Q F
  let X := E.filter (fun L => 3 ≤ L.card)
  obtain ⟨B,C,part,b1,c1,trips⟩ := choose_reserve weight
  change X = B ∪ C at part
  have bE : B ⊆ E := by
    intro L hl
    have h : L ∈ X := part ▸ mem_union_left _ hl
    exact (mem_filter.mp h).1
  have cE : C ⊆ E := by
    intro L hl
    have h : L ∈ X := part ▸ mem_union_right _ hl
    exact (mem_filter.mp h).1
  have apart : ∀ L ∈ insert F B, ∀ M ∈ insert F B, L ≠ M → Disjoint L M := by
    intro L hl M hm ne
    rcases mem_insert.mp hl with rfl | l
    · rcases mem_insert.mp hm with rfl | m
      · exact (ne rfl).elim
      · exact ((mem_filter.mp (bE m)).2).symm
    · rcases mem_insert.mp hm with rfl | m
      · exact (mem_filter.mp (bE l)).2
      · have incl : ({L,M} : Family) ⊆ B := insert_subset l (singleton_subset_iff.mpr m)
        have h := card_le_card incl
        rw [card_pair ne] at h
        omega
  have colourG : EFLCritical.Colorable ((A ∪ C) ∪ insert F B) 13 :=
    reserve_colour (anchored_plus_twelve g hF f5 rk p5 q2 cE c1 trips) apart
  suffices color : EFLCritical.Colorable Q 13 by
    obtain ⟨c,bound,proper⟩ := color
    refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
    intro L M ne meet eq
    obtain ⟨x,hx,hy⟩ := meet
    exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
      ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  have incl : H ⊆ (A ∪ C) ∪ insert F B := by
    intro L hL
    by_cases eq : L = F
    · subst L
      exact mem_union_right _ (mem_insert_self _ _)
    have hP : L ∈ A ∪ E := by
      change L ∈ anchored Q F ∪ exterior Q F
      rw [(m24_split_around Q F).1]
      exact mem_erase.mpr ⟨eq,sub hL⟩
    rcases mem_union.mp hP with a | lE
    · exact mem_union_left _ (mem_union_left _ a)
    · have l3 : 3 ≤ L.card := by
        by_contra slow
        have := g.size L (sub hL)
        exact exterior_pairs_omitted g hF f5 rk p5 weight sub critical lE (by omega) hL
      have x : L ∈ X := mem_filter.mpr ⟨lE,l3⟩
      rw [part] at x
      rcases mem_union.mp x with b | c
      · exact mem_union_right _ (mem_insert_of_mem b)
      · exact mem_union_left _ (mem_union_right _ c)
  exact badH (EFLCritical.restrict incl colourG)

/-- The exact m=25 profile p=5, t=17, q=2, f=1 on thirteen points. -/
theorem m25_p5_t17_q2_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p5 : count Q 2 = 5) (t17 : count Q 3 = 17) (q2 : count Q 4 = 2) (f1 : count Q 5 = 1) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF⟩ := card_eq_one.mp f1
  obtain ⟨hQ,cF⟩ := mem_filter.mp (hF ▸ mem_singleton_self F)
  have rk (L : Line) (hL : L ∈ Q.erase F) : 2 ≤ L.card ∧ L.card ≤ 4 := by
    obtain ⟨ne,hQ⟩ := mem_erase.mp hL
    refine ⟨size L hQ, ?_⟩
    have := cap L hQ
    by_contra hn
    have hm : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ,by omega⟩
    rw [hF,mem_singleton] at hm
    exact ne hm
  have rem (k : Nat) (ne : k ≠ 5) : (m24_atRank (Q.erase F) k).card = count Q k := by
    change _ = (Q.filter (fun L => L.card = k)).card
    congr 1
    ext L
    by_cases eq : L = F
    · subst L
      simp [m24_atRank,cF,Ne.symm ne]
    · simp [m24_atRank,eq]
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  apply anchor_weight_five g hQ cF rk p5.le q2.le
  apply exterior_weight g hQ cF rk
  rw [m24_sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide)]
  omega

#check @m25_p5_t17_q2_f1_colorable
end EFL13M25TwoQuads
