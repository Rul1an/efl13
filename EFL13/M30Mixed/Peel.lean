module
public import EFL13.M30Two.Reserve
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs EFLRestColours EFLMask

/-- Count a reserved colour once even when both endpoints meet its support. -/
def peel (t : Point → Nat) (S : Family) : List Edge → Bool
  | [] => true
  | e :: es => decide (t e.1 + t e.2 + (touches S (line e)).card +
      (touches (family es) (line e)).card < 13) && peel t S es

private theorem pair_hits (T : Family) (e : Edge) :
    (touches T (line e)).card ≤ deg T e.1 + deg T e.2 := by
  apply (card_le_card (t := incident T e.1 ∪ incident T e.2) ?_).trans (card_union_le _ _)
  intro L l
  obtain ⟨l,x,h⟩ := mem_filter.mp l
  obtain ⟨hx,hL⟩ := mem_inter.mp h
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_union_left _ (mem_filter.mpr ⟨l,hL⟩)
  · obtain rfl := mem_singleton.mp hx
    exact mem_union_right _ (mem_filter.mpr ⟨l,hL⟩)

theorem peel_sound (T S : Family) (t : Point → Nat) (ub : ∀ x, deg T x ≤ t x)
    (base : EFLCritical.Colorable (T ∪ S) 13) (es : List Edge) (ok : peel t S es = true) :
    EFLCritical.Colorable ((T ∪ S) ∪ family es) 13 := by
  have join (A B : Family) (L : Line) :
      (touches (A ∪ B) L).card ≤ (touches A L).card + (touches B L).card := by
    simpa only [touches,filter_union] using card_union_le (touches A L) (touches B L)
  induction es with
  | nil => simpa [family] using base
  | cons e es ih =>
    obtain ⟨sz,tail⟩ := Bool.and_eq_true_iff.mp ok
    have grow : family (e::es) = insert (line e) (family es) := by simp [family]
    rw [grow,union_insert]
    apply EFLCritical.extend_of_few_neighbors (line e)
    · have h : EFLCritical.neighbors (insert (line e) ((T ∪ S) ∪ family es)) (line e) ⊆
          touches ((T ∪ S) ∪ family es) (line e) := by
        intro L l
        obtain ⟨m,hit⟩ := mem_filter.mp l
        obtain ⟨ne,m⟩ := mem_erase.mp m
        exact mem_filter.mpr ⟨(mem_insert.mp m).resolve_left ne,hit⟩
      have total := (card_le_card h).trans (join _ _ _)
      have := join T S (line e)
      have := pair_hits T e
      have := ub e.1
      have := ub e.2
      have := of_decide_eq_true sz
      omega
    · exact EFLCritical.restrict (fun L l => (mem_insert.mp (mem_erase.mp l).2).resolve_left
        (mem_erase.mp l).1) (ih tail)

def budget (K : Family) (x : Point) := (12 - ∑ L ∈ incident K x, (L.card - 1)) / 2

theorem triple_degree {Q K : Family} (g : EFLLeeg15.Lineair Q)
    (sk : Q.filter (fun L => L.card ≠ 3) = K) (x : Point) :
    deg (EFLM30Two.threeLines Q) x = budget K x := by
  let T := EFLM30Two.threeLines Q
  have union_eq : incident T x ∪ incident K x = incident Q x := by
    subst K
    ext L
    simp only [incident,T,EFLM30Two.threeLines,mem_union,mem_filter]
    tauto
  have dis : Disjoint (incident T x) (incident K x) := by
    subst K
    exact disjoint_left.mpr fun _ l k => (mem_filter.mp (mem_filter.mp k).1).2
      (mem_filter.mp (mem_filter.mp l).1).2
  have total := EFLLeeg15.graadL g x
  change (∑ L ∈ incident Q x, (L.card - 1)) = 12 at total
  rw [← union_eq, sum_union dis] at total
  have cnt : (∑ L ∈ incident T x, (L.card - 1)) = (incident T x).card * 2 := by
    calc
      _ = ∑ _L ∈ incident T x, 2 := sum_congr rfl fun L m => by
        have h : L.card = 3 := (mem_filter.mp (mem_filter.mp m).1).2
        rw [h]
      _ = _ := by simp
  rw [cnt] at total
  change (incident T x).card = (12 - ∑ L ∈ incident K x, (L.card - 1)) / 2
  omega

end EFLM30Mixed
