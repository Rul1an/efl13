module
public import EFL13.M33Three.TenLinkedFourRoute
public import EFL13.M33Three.TenPivotRoot04Physical03
public import EFL13.M33Three.TenPivotRoot05Physical02
public import EFL13.M33Three.TenPivotRoot06Physical02
public import EFL13.M33Three.TenPivotRoot01Physical05
public import EFL13.M33Three.TenPivotRoot02Physical04
public import EFL13.M33Three.TenPivotRoot03Physical03
public import EFL13.M33Three.TenPivotRoot00Physical02

@[expose] public section
namespace EFL13M33Three.TenQuartetTransfer32cc547ef7
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth Triangle
structure Books : Prop where
  four0 : FamilySol 4 [7, 97, 386, 1537, 3074, 6145]
  four1 : FamilySol 4 [7, 193, 386, 1537, 3074, 6145]
  four2 : FamilySol 4 [7, 193, 769, 1538, 3073, 6146]
  four3 : FamilySol 4 [7, 385, 770, 1537, 3074, 6145]
  four4 : FamilySol 4 [7, 385, 1537, 3074, 4610, 6145]
  four5 : FamilySol 4 [7, 49, 193, 770, 3073, 6146]
  four6 : FamilySol 4 [7, 97, 385, 770, 3073, 6146]
  four7 : FamilySol 4 [7, 97, 385, 1538, 3073, 6146]
  four8 : FamilySol 4 [7, 25, 97, 385, 1538, 6146]
  pivot0 : TenPivotRoot04Physical03.Remaining
  pivot1 : TenPivotRoot05Physical02.Remaining
  pivot2 : TenPivotRoot06Physical02.Remaining
  pivot3 : TenPivotRoot01Physical05.Remaining
  pivot4 : TenPivotRoot02Physical04.Remaining
  pivot5 : TenPivotRoot03Physical03.Remaining
  pivot6 : TenPivotRoot00Physical02.Remaining

theorem reduce {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b)
    (mem : (degree Q a,degree Q b) ∈ ([(4,3),(3,3)] : List (Nat × Nat)))
    {s : State} (hs : s ∈ roots (degree Q a) (degree Q b)) (frame : Frame Q a b s)
    (books : Books) : Colorable Q := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db⟩|⟨da,db⟩
  · rw [da,db] at hs
    change s ∈ layer4_2 at hs
    simp only [layer4_2,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 97, 386, 1537, 3074, 6145]) (by decide +kernel) books.four0
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 193, 386, 1537, 3074, 6145]) (by decide +kernel) books.four1
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 193, 769, 1538, 3073, 6146]) (by decide +kernel) books.four2
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 385, 770, 1537, 3074, 6145]) (by decide +kernel) books.four3
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 385, 1537, 3074, 4610, 6145]) (by decide +kernel) books.four4
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 49, 193, 770, 3073, 6146]) (by decide +kernel) books.four5
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 97, 385, 770, 3073, 6146]) (by decide +kernel) books.four6
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 97, 385, 1538, 3073, 6146]) (by decide +kernel) books.four7
    · exact four_book_physical lin t sz cap h (by omega) frame (core:=[7, 25, 97, 385, 1538, 6146]) (by decide +kernel) books.four8
  · rw [da,db] at hs
    change s ∈ layer3_2 at hs
    simp only [layer3_2,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact TenPivotRoot04Physical03.physical lin t sz cap h (by omega) frame books.pivot0
    · exact TenPivotRoot05Physical02.physical lin t sz cap h (by omega) frame books.pivot1
    · exact TenPivotRoot06Physical02.physical lin t sz cap h (by omega) frame books.pivot2
    · exact TenPivotRoot01Physical05.physical lin t sz cap h (by omega) frame books.pivot3
    · exact TenPivotRoot02Physical04.physical lin t sz cap h (by omega) frame books.pivot4
    · exact TenPivotRoot03Physical03.physical lin t sz cap h (by omega) frame books.pivot5
    · exact TenPivotRoot00Physical02.physical lin t sz cap h (by omega) frame books.pivot6
end EFL13M33Three.TenQuartetTransfer32cc547ef7
