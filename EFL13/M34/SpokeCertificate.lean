module
public import EFL13.M34.Spokes
public import EFL13.PairCompletion
@[expose] public section

namespace EFLM34Overlap
open Finset EFL13Geometry LL EFL13M32Pairs

def tdeg (G : Family) (x : Fin 13) := (12 - (thru G x).card) / 2
def boost (a b e : Edge) := e == a || e == b
def certificate (es : List Edge) (a b : Edge) : Bool :=
  let t := tdeg (family es)
  decide (a.1 ≠ a.2 ∧ b.1 ≠ b.2 ∧ line a ∈ family es ∧ line b ∈ family es ∧
     0 < t a.1 ∧ 4 ≤ t a.2 ∧ 2 ≤ t b.1 ∧ 5 ≤ t b.2) && accepts t (boost a b) es

theorem certificate_sound {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    (few : (T Q).card ≤ 22) (es : List Edge) (a b : Edge) (pairs : P Q = family es)
    (cert : certificate es a b = true) : EFL13Completion.Colorable Q := by
  obtain ⟨sel,ok⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ab,xy,edge1,edge2,apos,bfour,xtwo,yfive⟩ := of_decide_eq_true sel
  have td (x : Fin 13) : (thru (T Q) x).card = tdeg (family es) x := by
    have d := split_degree g rk x
    change (thru (P Q) x).card + 2 * (thru (T Q) x).card = 12 at d
    rw [pairs] at d
    unfold tdeg
    omega
  have incl : T Q ⊆ Q := filter_subset _ _
  have subP : family es ⊆ Q := pairs ▸ filter_subset _ _
  have tri (L) (l : L ∈ T Q) : L.card = 3 := le_antisymm (rk _ (incl l)) (mem_filter.mp l).2
  obtain ⟨c₀,vt,s₁,s₂⟩ := two_overlaps (T := T Q) ⟨g.size,g.linear,g.cover⟩ incl tri few ab xy
    (subP edge1) (subP edge2) (by rwa [td]) (by rwa [td]) (by rwa [td]) (by rwa [td])
  have sh (e : Edge) (h : boost a b e = true) : Shared (T Q) c₀ e.1 e.2 := by
    simp only [boost,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact s₁
    · exact s₂
  obtain ⟨c,valid,_⟩ := extend_spokes vt (fun x => (td x).le) sh es ok
  have inclQ : Q ⊆ T Q ∪ family es := by
    intro L h
    by_cases small : L.card = 2
    · exact mem_union_right _ (pairs ▸ (mem_filter.mpr ⟨h,small⟩ : L ∈ P Q))
    · have lo := g.size L h
      exact mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩)
  refine ⟨fun L => ⟨c L.val,valid.1 _ (inclQ L.property)⟩,?_⟩
  intro L M ne meet eq
  obtain ⟨x,xl,xm⟩ := meet
  exact valid.2 _ (inclQ L.property) _ (inclQ M.property) (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩ (congrArg Fin.val eq)

end EFLM34Overlap
