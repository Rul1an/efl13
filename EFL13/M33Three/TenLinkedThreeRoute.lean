module
public import EFL13.M33Three.TenLinkedThreeLast
public import EFL13.M33Three.TenLinked54Closed

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Triangle TenTwo

def ThreeBook (s : State) := ∃ core : List Nat, decoded (s.1++s.2)=decoded core ∧ ThreeSol core

theorem three_book_physical {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a + degree Q b=8)
    {s : State} (frame : Frame Q a b s) (book : ThreeBook s) : Colorable Q := by
  obtain ⟨σ,sa,sb,pin⟩ := frame
  obtain ⟨core,eq,paint⟩ := book
  exact LinkedStar.three_physical lin t sz cap h sum core paint σ sa sb (pin.trans eq)

/-- The three-extra-triple classes need only colour certificates on the normalized states. -/
theorem ten_from_three_books {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    (books : ∀ d e, (d,e) ∈ ([(5,3),(4,4)] : List (Nat × Nat)) → ∀ s ∈ roots d e, ThreeBook s)
    (others : ∀ a b, OrderedHubs Q a b →
      (degree Q a,degree Q b) ∈ ([(4,3),(3,3)] : List (Nat × Nat)) →
      ∀ s ∈ roots (degree Q a) (degree Q b), Frame Q a b s → Colorable Q) : Colorable Q := by
  apply ten_from_four_linked_classes lin t sz cap
  intro a b h mem s hs frame
  have split : (degree Q a,degree Q b) ∈ ([(5,3),(4,4)] : List (Nat × Nat)) ∨
      (degree Q a,degree Q b) ∈ ([(4,3),(3,3)] : List (Nat × Nat)) := by
    change (degree Q a,degree Q b) ∈ [(5,3),(4,4),(4,3),(3,3)] at mem
    simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] using mem
  rcases split with small|large
  · have sum : degree Q a + degree Q b=8 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at small
      omega
    exact three_book_physical lin t sz cap h sum frame (books _ _ small s hs)
  · exact others a b h large s hs frame
end EFL13M33Three.TenLinkedGrowth
