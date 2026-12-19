module
public import EFL13.M33Three.LeafSharpPlace
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {X Y : Line} {x z : P}

theorem allocate (A : Family) (b : Line → Fin 7) (p : P)
    (bound : d A p ≤ 4) (size : H.card ≤ 7) (many : d H p ≤ 3) :
    ∃ c : Line → Fin 7, Set.InjOn c ↑H ∧ ∀ T ∈ H, p ∈ T → c T ∉ used A b p := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases non : H.Nonempty
    · have pick : ∃ T ∈ H, p ∈ T → ∀ V ∈ H, p ∈ V := by
        by_cases f : ∀ V ∈ H, p ∈ V
        · obtain ⟨T,t⟩ := non
          exact ⟨T,t,fun _ => f⟩
        push Not at f
        obtain ⟨T,t,n⟩ := f
        exact ⟨T,t,fun h => (n h).elim⟩
      obtain ⟨T,t,all⟩ := pick
      have sub : H.erase T ⊆ H := erase_subset _ _
      obtain ⟨c,inj,free⟩ := ih _ (erase_ssubset t) ((card_le_card sub).trans size)
        ((card_le_card (filter_subset_filter _ sub)).trans many)
      let D := if p ∈ T then used A b p else ∅
      have gap : ((H.erase T).image c ∪ D).card < (univ : Finset (Fin 7)).card := by
        rw [card_univ,Fintype.card_fin]
        apply lt_of_le_of_lt (card_union_le _ _)
        have le : ((H.erase T).image c).card ≤ H.card - 1 :=
          card_image_le.trans (card_erase_of_mem t).le
        by_cases h : p ∈ T
        · have eq : atPt H p = H := filter_true_of_mem (all h)
          have small : H.card ≤ 3 := by rw [← eq]; exact many
          have low : D.card ≤ 4 := by
            unfold D
            rw [ite_eq_left h]
            exact card_image_le.trans bound
          omega
        have : D.card = 0 := by simp [D,h]
        omega
      obtain ⟨k,_,v⟩ := exists_mem_notMem_of_card_lt_card gap
      have old (V) (m : V ∈ H) (ne : V ≠ T) : c V ≠ k :=
        fun e => v (mem_union_left _ (mem_image.mpr ⟨V,mem_erase.mpr ⟨ne,m⟩,e⟩))
      refine ⟨fun V => if V = T then k else c V,?_,?_⟩
      · intro V m W n e
        change V ∈ H at m
        change W ∈ H at n
        dsimp only at e
        split at e <;> split at e
        · grind
        · exact (old W n (by assumption) e.symm).elim
        · exact (old V m (by assumption) e).elim
        · exact inj (mem_erase.mpr ⟨by assumption,m⟩) (mem_erase.mpr ⟨by assumption,n⟩) e
      intro V m h
      dsimp only
      split
      · rename_i eq
        subst V
        exact fun r => v (mem_union_right _ (by simpa [D,h] using r))
      exact free V (mem_erase.mpr ⟨by assumption,m⟩) h
    rw [not_nonempty_iff_eq_empty.mp non]
    exact ⟨fun _ => 0,by simp,by simp⟩

theorem bank (A : Family) (p : P) (b : Line → Fin 7) (ok : Valid A b)
    (bound : d A p ≤ 4) (size : H.card ≤ 7) (many : d H p ≤ 3)
    (meet : ∀ U ∈ H, ∀ T ∈ A, ∀ y ∈ U, y ∈ T → y = p)
    (dis : Disjoint H A) :
    ∃ c : Line → Fin 7, Valid (H ∪ A) c ∧ Set.InjOn c ↑H := by
  obtain ⟨r,inj,free⟩ := allocate A b p bound size many
  let c (U) := if U ∈ H then r U else b U
  have inside (U) (u : U ∈ H) : c U = r U := ite_eq_left u
  have outside (U) (u : U ∈ A) : c U = b U := ite_eq_right (fun k => disjoint_left.mp dis k u)
  have diff (U T y) (m : U ∈ H) (n : T ∈ A) (a : y ∈ U) (t : y ∈ T) : c U ≠ c T := by
    have := meet U m T n y a t
    subst y
    rw [inside U m,outside T n]
    exact fun e => free U m a (mem_image.mpr ⟨T,mem_filter.mpr ⟨n,t⟩,e.symm⟩)
  have h : Set.InjOn c ↑H := by
    intro U u V v e
    rw [inside U u,inside V v] at e
    exact inj u v e
  refine ⟨c,?_,h⟩
  intro i U u V v eq
  obtain ⟨m,s⟩ := mem_filter.mp u
  obtain ⟨n,t⟩ := mem_filter.mp v
  rcases mem_union.mp m with a|a <;> rcases mem_union.mp n with j|j
  · exact h a j eq
  · exact (diff U V i a j s t eq).elim
  · exact (diff V U i j a t s eq.symm).elim
  rw [outside U a,outside V j] at eq
  exact ok i (mem_filter.mpr ⟨a,s⟩) (mem_filter.mpr ⟨j,t⟩) eq
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
