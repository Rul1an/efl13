module
public import EFL13.M33Three.SparseEnvelope
public import EFL13.M33Three.AnyTripleFrames
public import EFL13.M33Three.SixFiveEnd
@[expose] public section
namespace EFL13M33Three.Padding
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular TenTwo DoubleSix Finset ExtraPalette
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem booksSixFive (s : State) (hs : s ∈ layer6_4) :
    ∃ ms : List Nat, decoded (s.1++s.2) = decoded ms ∧ Envelope ms 3 ∧
      reserve ⊆ decoded (potential ms) := by
  simp only [layer6_4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact ⟨SixFive.R0.core,by decide +kernel,SixFive.R0.colour,by decide +kernel⟩
  · exact ⟨SixFive.R1.core,by decide +kernel,SixFive.R1.colour,by decide +kernel⟩
  · exact ⟨SixFive.R2.core,by decide +kernel,SixFive.R2.colour,by decide +kernel⟩
  · exact ⟨SixFive.R3.core,by decide +kernel,SixFive.R3.colour,by decide +kernel⟩
  · exact ⟨SixFive.R4.core,by decide +kernel,SixFive.R4.colour,by decide +kernel⟩
theorem colourSixFive {Q : Family} (lin : Linear Q) (t : count Q 3 ≤ 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b : Fin 13} (ab : a ≠ b) (da : degree Q a = 6) (db : degree Q b = 5) : Colorable Q := by
  have full : support Q a = univ := eq_univ_of_card _ (by
    rw [support_size lin a (by omega),da,Fintype.card_fin])
  obtain ⟨T,ht,bt⟩ := mem_biUnion.mp (show b ∈ support Q a by rw [full];simp)
  have h : OrderedHubs Q a b := ⟨ab,⟨T,(mem_filter.mp ht).1,(mem_filter.mp ht).2,bt⟩,by omega,by omega⟩
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normAnyFive lin h da db
  obtain ⟨ms,eq,paint,fits⟩ := booksSixFive s hs
  apply residual_physical lin sz cap h ms σ sa sb (pin.trans eq)
  intro D num
  exact reduce (n := D.card) paint fits (by decide) (by omega) D rfl
theorem booksDoubleSix (s : State) (hs : s ∈ layer6_5) :
    ∃ ms : List Nat, decoded (s.1++s.2) = decoded ms ∧ Envelope ms 2 ∧
      reserve ⊆ decoded (potential ms) := by
  simp only [layer6_5,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact ⟨DoubleSix.R0.core,by decide +kernel,two DoubleSix.R0.colour,by decide +kernel⟩
  · exact ⟨DoubleSix.R1.core,by decide +kernel,two DoubleSix.R1.colour,by decide +kernel⟩
theorem colourDoubleSix {Q : Family} (lin : Linear Q) (t : count Q 3 ≤ 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b : Fin 13} (ab : a ≠ b) (da : degree Q a = 6) (db : degree Q b = 6) : Colorable Q := by
  have full : support Q a = univ := eq_univ_of_card _ (by
    rw [support_size lin a (by omega),da,Fintype.card_fin])
  obtain ⟨T,ht,bt⟩ := mem_biUnion.mp (show b ∈ support Q a by rw [full];simp)
  have h : OrderedHubs Q a b := ⟨ab,⟨T,(mem_filter.mp ht).1,(mem_filter.mp ht).2,bt⟩,by omega,by omega⟩
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normAny lin h da db
  obtain ⟨ms,eq,paint,fits⟩ := booksDoubleSix s hs
  apply residual_physical lin sz cap h ms σ sa sb (pin.trans eq)
  intro D num
  exact reduce (n := D.card) paint fits (by decide) (by omega) D rfl
theorem others {Q : Family} (lin : Linear Q) (t : count Q 3 ≤ 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (no : ¬ Colorable Q) {a b : Fin 13} (da : degree Q a = 6) (ab : a ≠ b) : degree Q b ≤ 4 := by
  have := degree_le_six lin b
  by_contra! h
  rcases (show degree Q b = 5 ∨ degree Q b = 6 by omega) with db|db
  · exact no (colourSixFive lin t sz cap ab da db)
  exact no (colourDoubleSix lin t sz cap ab da db)
end EFL13M33Three.Padding
