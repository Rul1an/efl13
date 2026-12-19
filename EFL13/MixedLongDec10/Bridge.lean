module
public import EFL13.Outer.OuterCore
public import EFL13.PairCompletion
public import EFL13.MaskBridge
@[expose] public section

namespace EFLMixedLong
open EFLOuter Finset EFL13Geometry EFL13Completion

/-- A catalogue of only the lines of length at least four suffices when each terminal
colour certificate admits arbitrary compatible pairs and triples. -/
theorem from_rows {Q : Family} {lens : List ℕ}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (counts : ∀ l, 3 ≤ l → count (Q.filter (4 ≤ ·.card)) l = lens.count l)
    (lens_ge : ∀ l ∈ lens, 3 ≤ l) (T : ℕ → Tab) (root : Tab.Mem 0 (T 0))
    (levels : ∀ i (h : i < lens.length), (T i).all (parentOK (T (i+1)) lens[i]) = true)
    (rows : ∀ c, Tab.Mem c (T lens.length) → ∀ {R : Family},
      (∀ L ∈ R, 2 ≤ L.card) → Linear R →
      (R.filter (4 ≤ ·.card)).image EFLMask.mask = (unpack 16 c).toFinset → Colorable R) :
    Colorable Q := by
  classical
  let H := Q.filter (4 ≤ ·.card)
  have hl : Linear H := fun A ha B hb => lin A (mem_filter.mp ha).1 B (mem_filter.mp hb).1
  obtain ⟨c,hc,placed⟩ := reach T hl counts lens_ge root levels lens.length le_rfl
  obtain ⟨τ,D,sub,img,full,_⟩ := placed_all counts lens_ge placed
  have eq : D = H := Subset.antisymm sub (fun L hL => full L hL (by have := (mem_filter.mp hL).2; omega))
  subst D
  let R := Q.image (fun L => L.map τ)
  have rs : ∀ L ∈ R, 2 ≤ L.card := by
    rintro _ h
    obtain ⟨L,hL,rfl⟩ := mem_image.mp h
    simpa using size L hL
  have rl : Linear R := by
    intro A ha B hb ne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact lin L hL M hM (fun e => ne (congrArg _ e))
  have shape : (R.filter (4 ≤ ·.card)).image EFLMask.mask = (unpack 16 c).toFinset := by
    rw [← img]
    ext a
    constructor
    · intro ha
      obtain ⟨M,hM,rfl⟩ := mem_image.mp ha
      obtain ⟨inR,big⟩ := mem_filter.mp hM
      obtain ⟨L,hL,rfl⟩ := mem_image.mp inR
      exact mem_image.mpr ⟨L,mem_filter.mpr ⟨hL,by simpa using big⟩,rfl⟩
    · intro ha
      obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
      obtain ⟨inQ,big⟩ := mem_filter.mp hL
      exact mem_image.mpr ⟨L.map τ,mem_filter.mpr ⟨mem_image_of_mem _ inQ,by simpa using big⟩,rfl⟩
  obtain ⟨col,hcol⟩ := rows c hc rs rl shape
  let relabel (L : ↥Q) : ↥R := ⟨L.val.map τ, mem_image_of_mem _ L.property⟩
  refine ⟨fun L => col (relabel L), ?_⟩
  rintro A B ne ⟨x,xa,xb⟩
  apply hcol
  · intro e
    exact ne (Subtype.ext (map_injective τ (congrArg Subtype.val e)))
  · exact ⟨τ x,mem_map.mpr ⟨x,xa,rfl⟩,mem_map.mpr ⟨x,xb,rfl⟩⟩

theorem long_counts {Q : Family} {q : Nat}
    (cap : ∀ L ∈ Q, L.card ≤ 5) (five : count Q 5 = 1) (quads : count Q 4 = q) :
    ∀ l, 3 ≤ l → count (Q.filter (4 ≤ ·.card)) l = (5 :: List.replicate q 4).count l := by
  classical
  intro l _
  by_cases h4 : l = 4
  · subst l
    have e : (Q.filter (4 ≤ ·.card)).filter (·.card = 4) = Q.filter (·.card = 4) := by
      ext L
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
    simpa [count,e,List.count_replicate] using quads
  by_cases h5 : l = 5
  · subst l
    have e : (Q.filter (4 ≤ ·.card)).filter (·.card = 5) = Q.filter (·.card = 5) := by
      ext L
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
    simpa [count,e,List.count_replicate] using five
  have e : (Q.filter (4 ≤ ·.card)).filter (·.card = l) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro L h
    obtain ⟨ha,eq⟩ := mem_filter.mp h
    obtain ⟨hq,sz⟩ := mem_filter.mp ha
    have := cap L hq
    omega
  simp [count,e,Ne.symm h4,Ne.symm h5,List.count_replicate]

end EFLMixedLong
