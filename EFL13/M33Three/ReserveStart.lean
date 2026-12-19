module
public import EFL13.M33Three.ReserveFinish
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

def Clean (Q : Family) (T : Line) := ∀ p ∈ T, 3 ≤ degree Q p
def Linked (Q : Family) := ∀ x ∈ low Q 2, ∀ y ∈ low Q 2, x ≠ y → ({x,y} : Line) ∈ pairs Q

structure Base (Q : Family) (T : Line) (A : Family) : Prop where
  ok : Six A
  sub : (tri Q).erase T ⊆ A
  spare : ∀ p ∈ low Q 2, 2 ≤ (atPt (pairs Q ∩ A) p).card
  free : ∀ p, 3 ≤ degree Q p → atPt A p ⊆ atPt ((tri Q).erase T) p

theorem start (b : Balanced Q) (clean : Clean Q T) (link : Linked Q)
    (ok : Six ((tri Q).erase T)) : ∃ A, Base Q T A := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp b.twos
  have dx : x ∈ low Q 2 := by rw [eq]; simp
  have dy : y ∈ low Q 2 := by rw [eq]; simp
  have dz : z ∈ low Q 2 := by rw [eq]; simp
  let S := (tri Q).erase T
  have tt : tri S = S := tri_sub (show S ⊆ tri Q from erase_subset _ _)
  have same (p) (hp : p ∈ low Q 2) : degree S p = 2 := by
    have d := (mem_filter.mp hp).2
    have miss : p ∉ T := fun h => by have := clean p h; omega
    rw [degree,tt]
    have eqp : S.filter (p ∈ ·) = (tri Q).filter (p ∈ ·) := by
      ext L
      simp only [S,mem_filter,mem_erase]
      grind
    rw [eqp]
    exact d
  obtain ⟨f,w⟩ := ok
  have ww : Paint (tri S) f := by rwa [tt]
  have six := TripleLow.triangle ww (same x dx) (same y dy) (same z dz)
  rw [tt] at six
  let A := insert ({z,x} : Line) (insert ({y,z} : Line) (insert ({x,y} : Line) S))
  have inA (p) (hp : p ∈ low Q 2) (q) (hq : q ∈ low Q 2) (ne : p ≠ q) :
      ({p,q} : Line) ∈ atPt (pairs Q ∩ A) p := by
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨link p hp q hq ne,?_⟩,by simp⟩
    simp only [eq,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
      first | contradiction | simp [A,pair_comm]
  refine ⟨A,six,fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)),?_,?_⟩
  · intro p hp
    have sz : ((low Q 2).erase p).card = 2 := by rw [card_erase_of_mem hp,b.twos]
    obtain ⟨a,c,ne,he⟩ := card_eq_two.mp sz
    obtain ⟨ap,ha⟩ := mem_erase.mp (show a ∈ (low Q 2).erase p by rw [he]; simp)
    obtain ⟨cp,hc⟩ := mem_erase.mp (show c ∈ (low Q 2).erase p by rw [he]; simp)
    have diff : ({p,a} : Line) ≠ {p,c} := by
      intro e
      have ha' : a ∈ ({p,c} : Line) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp [ap,ne] at ha'
    have h := card_le_card (insert_subset (inA p hp a ha ap.symm)
      (singleton_subset_iff.mpr (inA p hp c hc cp.symm)))
    rwa [card_pair diff] at h
  intro p dp L hl
  obtain ⟨mem,pl⟩ := mem_filter.mp hl
  have out : p ∉ low Q 2 := fun h => by have := (mem_filter.mp h).2; omega
  rw [eq] at out
  simp only [A,mem_insert] at mem
  refine mem_filter.mpr ⟨?_,pl⟩
  rcases mem with rfl|rfl|rfl|h <;> simp only [mem_insert,mem_singleton] at * <;> tauto

theorem Base.bound (a : Base Q T A) (p) (d : 3 ≤ degree Q p) :
    (atPt A p).card ≤ degree Q p :=
  (card_le_card (a.free p d)).trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))

theorem Base.less (a : Base Q T A) (t : T ∈ tri Q) (p) (pt : p ∈ T)
    (d : degree Q p = 3) : (atPt A p).card ≤ 2 := by
  have sub : atPt A p ⊂ atPt (tri Q) p := by
    refine ⟨(a.free p d.ge).trans (filter_subset_filter _ (erase_subset _ _)),fun rev => ?_⟩
    exact notMem_erase _ _ (mem_filter.mp (a.free p d.ge (rev (mem_filter.mpr ⟨t,pt⟩)))).1
  have h := card_lt_card sub
  change (atPt (tri Q) p).card = 3 at d
  omega
end EFL13M33Three.Outside.Regular.Reserve
