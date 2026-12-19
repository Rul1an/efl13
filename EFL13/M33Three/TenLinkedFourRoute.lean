module
public import EFL13.M33Three.TenLinkedThreeRoute
public import EFL13.M33Three.QuartetStream

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Triangle TenTwo

theorem four_book_physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a + degree Q b=7)
    {s : State} (frame : Frame Q a b s) {core : List Nat} (same : decoded (s.1++s.2)=decoded core)
    (book : FamilySol 4 core) : Colorable Q := by
  obtain ⟨σ,sa,sb,pin⟩ := frame
  apply LinkedStar.residual_physical lin t sz cap h core σ sa sb (pin.trans same)
  intro D num
  exact book D (by omega)
end EFL13M33Three.TenLinkedGrowth
