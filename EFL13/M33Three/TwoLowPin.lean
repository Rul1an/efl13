module
public import EFL13.M33Three.TwoLowEnergy
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {X Y : Line}

/-- Two disjoint precoloured lines count as one when both meet T. -/
def Cost (S : Family) (X Y T : Line) :=
  (touch S T).card - (if X ∈ touch S T ∧ Y ∈ touch S T then 1 else 0)

def Stuck (Q : Family) : Prop :=
  ∀ X ∈ tri Q, ∀ Y ∈ tri Q, (X ∩ Y).card = 0 →
    ∃ S ⊆ tri Q, X ∈ S ∧ Y ∈ S ∧ (∃ T ∈ S, T ≠ X ∧ T ≠ Y) ∧
      ∀ T ∈ S, T ≠ X → T ≠ Y → 6 ≤ Cost S X Y T

theorem cost_bound (ne : X ≠ Y) {T : Line} (can : Cost S X Y T < 6)
    (c : Line → Fin 6) (same : c X = c Y) : ((touch S T).image c).card < 6 := by
  unfold Cost at can
  split at can
  · next both =>
    have strict : ((touch S T).image c).card < (touch S T).card := by
      by_contra! h
      have equal := Nat.le_antisymm card_image_le h
      exact ne (card_image_iff.mp equal both.1 both.2 same)
    omega
  · exact card_image_le.trans_lt (by omega)

theorem unstuck (good : ¬ Stuck Q) : Six (tri Q) := by
  unfold Stuck at good
  push Not at good
  obtain ⟨X,hx,Y,hy,dis,peelable⟩ := good
  have ne : X ≠ Y := by
    intro e
    have sz := (mem_filter.mp hy).2
    rw [e,inter_self,sz] at dis
    contradiction
  suffices grow : ∀ S ⊆ tri Q, X ∈ S → Y ∈ S → ∃ c, Paint S c ∧ c X = c Y by
    obtain ⟨c,h,_⟩ := grow _ Subset.rfl hx hy
    exact ⟨c,h⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub sx sy
    by_cases more : ∃ T ∈ S, T ≠ X ∧ T ≠ Y
    · obtain ⟨T,st,tx,ty,can⟩ := peelable S sub sx sy more
      obtain ⟨c,ok,same⟩ := ih _ (erase_ssubset st) (erase_subset _ _ |>.trans sub)
        (mem_erase.mpr ⟨tx.symm,sx⟩) (mem_erase.mpr ⟨ty.symm,sy⟩)
      obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show ((touch S T).image c).card < (univ : Finset (Fin 6)).card from by
          rw [card_univ,Fintype.card_fin]; exact cost_bound ne can c same)
      have free (A) (sa : A ∈ S) (at' : A ≠ T) (hit : (T ∩ A).Nonempty) : z ≠ c A :=
        fun e => fresh (mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_erase.mpr ⟨at',sa⟩,hit⟩,e.symm⟩)
      refine ⟨fun A => if A = T then z else c A,?_,by simpa [tx.symm,ty.symm] using same⟩
      intro A sa B sb ab hit
      by_cases a : A = T
      · subst A
        simpa [ab.symm] using free B sb ab.symm hit
      by_cases b : B = T
      · subst B
        rw [inter_comm] at hit
        simpa [ab] using (free A sa ab hit).symm
      simpa [a,b] using ok A (mem_erase.mpr ⟨a,sa⟩) B (mem_erase.mpr ⟨b,sb⟩) ab hit
    · refine ⟨fun _ => 0,?_,rfl⟩
      intro A sa B sb ab hit
      have aa : A = X ∨ A = Y := by by_contra! h; exact more ⟨A,sa,h⟩
      have bb : B = X ∨ B = Y := by by_contra! h; exact more ⟨B,sb,h⟩
      rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> try contradiction
      all_goals
        have h := card_pos.mpr hit
        try rw [inter_comm] at h
        first | omega | rw [inter_comm] at h
        all_goals omega

def Residual (Q : Family) : Prop :=
  121 ≤ energy Q ∧ Pivot Q ∧ (energy Q ≤ 122 → ¬ Six (tri Q) ∧ Stuck Q)

theorem reduce_two (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Residual Q → Colorable Q) : Colorable Q := by
  apply reduce_pivot lin sz cov cap t
  intro hi piv
  by_cases col : Colorable Q
  · exact col
  apply solve
  refine ⟨hi,piv,fun lo => ?_⟩
  have no : ¬ Six (tri Q) := fun ok => col (six_to_full lin sz cov cap t lo ok)
  exact ⟨no,Classical.byContradiction fun good => no (unstuck good)⟩
end EFL13M33Three.Outside.Regular
