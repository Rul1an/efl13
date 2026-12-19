module
public import EFL13.M33Three.TenLinked55Closed
public import EFL13.M33Three.TenLinkedTwoLast
public import EFL13.M33Three.TenLinked54.R00
public import EFL13.M33Three.TenLinked54.R01
public import EFL13.M33Three.TenLinked54.R02
public import EFL13.M33Three.TenLinked54.R03
public import EFL13.M33Three.TenLinked54.R04
public import EFL13.M33Three.TenLinked54.R05
public import EFL13.M33Three.TenLinked54.R06
public import EFL13.M33Three.TenLinked54.R07
public import EFL13.M33Three.TenLinked54.R08
public import EFL13.M33Three.TenLinked54.R09
public import EFL13.M33Three.TenLinked54.R10
public import EFL13.M33Three.TenLinked54.R11
public import EFL13.M33Three.TenLinked54.R12
public import EFL13.M33Three.TenLinked54.R13

@[expose] public section

namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo Finset

private theorem books (s : State) (hs : s ∈ roots 5 4) :
    ∃ ms : List Nat, decoded (s.1++s.2)=decoded ms ∧ ExtraPalette.TwoSol ms := by
  change s ∈ layer5_3 at hs
  simp only [layer5_3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TenLinked54.R06.core,by decide +kernel,TenLinked54.R06.colour⟩
  · exact ⟨TenLinked54.R05.core,by decide +kernel,TenLinked54.R05.colour⟩
  · exact ⟨TenLinked54.R04.core,by decide +kernel,TenLinked54.R04.colour⟩
  · exact ⟨TenLinked54.R00.core,by decide +kernel,TenLinked54.R00.colour⟩
  · exact ⟨TenLinked54.R01.core,by decide +kernel,TenLinked54.R01.colour⟩
  · exact ⟨TenLinked54.R02.core,by decide +kernel,TenLinked54.R02.colour⟩
  · exact ⟨TenLinked54.R07.core,by decide +kernel,TenLinked54.R07.colour⟩
  · exact ⟨TenLinked54.R08.core,by decide +kernel,TenLinked54.R08.colour⟩
  · exact ⟨TenLinked54.R09.core,by decide +kernel,TenLinked54.R09.colour⟩
  · exact ⟨TenLinked54.R10.core,by decide +kernel,TenLinked54.R10.colour⟩
  · exact ⟨TenLinked54.R03.core,by decide +kernel,TenLinked54.R03.colour⟩
  · exact ⟨TenLinked54.R12.core,by decide +kernel,TenLinked54.R12.colour⟩
  · exact ⟨TenLinked54.R11.core,by decide +kernel,TenLinked54.R11.colour⟩
  · exact ⟨TenLinked54.R13.core,by decide +kernel,TenLinked54.R13.colour⟩

theorem five_four_colourable {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=5) (db : degree Q b=4) : Colorable Q := by
  have mem : (degree Q a,degree Q b) ∈ linkedDegrees := by rw [da,db]; decide
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normalized lin t h mem
  rw [da,db] at hs
  obtain ⟨ms,eq,paint⟩ := books s hs
  exact LinkedStar.two_physical lin t sz cap h da db ms paint σ sa sb (pin.trans eq)

/-- Four linked degree classes remain after the two largest degree pairs. -/
theorem ten_from_four_linked_classes {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    (remaining : ∀ a b, OrderedHubs Q a b →
      (degree Q a,degree Q b) ∈ (linkedDegrees.erase (5,5)).erase (5,4) →
      ∀ s ∈ roots (degree Q a) (degree Q b), Frame Q a b s → Colorable Q) : Colorable Q := by
  apply ten_from_five_linked_classes lin t sz cap
  intro a b h mem s hs frame
  by_cases eq : (degree Q a,degree Q b)=(5,4)
  · exact five_four_colourable lin t sz cap h (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · exact remaining a b h ((List.mem_erase_of_ne eq).mpr mem) s hs frame
end EFL13M33Three.TenLinkedGrowth
