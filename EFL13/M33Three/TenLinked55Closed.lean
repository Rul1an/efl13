module
public import EFL13.M33Three.TenLinkedFrames
public import EFL13.M33Three.TenLinkedLast
public import EFL13.M33Three.TenLinked55.R00
public import EFL13.M33Three.TenLinked55.R01
public import EFL13.M33Three.TenLinked55.R02
public import EFL13.M33Three.TenLinked55.R03
public import EFL13.M33Three.TenLinked55.R04
public import EFL13.M33Three.TenLinked55.R05
public import EFL13.M33Three.TenLinked55.R06
public import EFL13.M33Three.TenLinked55.R07
public import EFL13.M33Three.TenLinked55.R08
public import EFL13.M33Three.TenLinked55.R09
public import EFL13.M33Three.TenLinked55.R10
public import EFL13.M33Three.TenLinked55.R11
public import EFL13.M33Three.TenLinked55.R12
public import EFL13.M33Three.TenLinked55.R13
public import EFL13.M33Three.TenLinked55.R14

@[expose] public section

namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo Finset

private theorem books (s : State) (hs : s ∈ roots 5 5) :
    ∃ ms : List Nat, decoded (s.1++s.2)=decoded ms ∧ LinkedStar.OneSol ms := by
  change s ∈ layer5_4 at hs
  simp only [layer5_4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TenLinked55.R08.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R08.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R09.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R09.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R05.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R05.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R12.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R12.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R11.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R11.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R10.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R10.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R13.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R13.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R06.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R06.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R14.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R14.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R07.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R07.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R03.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R03.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R04.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R04.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R02.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R02.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R00.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R00.colour ht lin sz inc long⟩
  · exact ⟨TenLinked55.R01.core,by decide +kernel,fun _ ht _ lin sz inc long => TenLinked55.R01.colour ht lin sz inc long⟩

theorem five_five_colourable {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=5) (db : degree Q b=5) : Colorable Q := by
  have mem : (degree Q a,degree Q b) ∈ linkedDegrees := by rw [da,db]; decide
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normalized lin t h mem
  rw [da,db] at hs
  obtain ⟨ms,eq,paint⟩ := books s hs
  exact LinkedStar.one_physical lin t sz cap h da db ms paint σ sa sb (pin.trans eq)

/-- Among the six linked degree classes, only the five displayed below still need colour proofs. -/
theorem ten_from_five_linked_classes {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    (remaining : ∀ a b, OrderedHubs Q a b →
      (degree Q a,degree Q b) ∈ linkedDegrees.erase (5,5) →
      ∀ s ∈ roots (degree Q a) (degree Q b), Frame Q a b s → Colorable Q) : Colorable Q := by
  apply ten_from_linked_degrees lin t sz cap
  intro a b h mem _
  by_cases eq : (degree Q a,degree Q b)=(5,5)
  · exact five_five_colourable lin t sz cap h (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · obtain ⟨s,hs,frame⟩ := normalized lin t h mem
    exact remaining a b h ((List.mem_erase_of_ne eq).mpr mem) s hs frame
end EFL13M33Three.TenLinkedGrowth
