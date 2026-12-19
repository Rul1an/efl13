module
public import EFL13.M33Three.ReciprocalTwoBatchPeelNine
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry Finset EFLFan
set_option maxHeartbeats 4800000
variable {Q S : Family} {X Y : Line} {x : Fin 13}

theorem paintNine (lin : Linear Q) (low : ∀ p, degree Q p ≤ 4)
    (dx : degree Q x = 3) (px : x ∈ X) (dis : Disjoint X Y)
    (hx : X ∈ tri Q) (hy : Y ∈ tri Q) :
    ∃ c : Line → Fin 9, Valid (tri Q) c ∧ c X = c Y := by
  suffices grow : ∀ S ⊆ tri Q, X ∈ S → Y ∈ S →
      ∃ c : Line → Fin 9, Valid S c ∧ c X = c Y from grow _ Subset.rfl hx hy
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub sx sy
    by_cases more : ∃ T ∈ S, T ≠ X ∧ T ≠ Y
    · obtain ⟨T,st,tx,ty,can⟩ := peelNine lin low dx px dis sub sx sy more
      obtain ⟨c,ok,same⟩ := ih _ (erase_ssubset st) (erase_subset _ _ |>.trans sub)
        (mem_erase.mpr ⟨tx.symm,sx⟩) (mem_erase.mpr ⟨ty.symm,sy⟩)
      obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show ((touch S T).image c).card < (univ : Finset (Fin 9)).card by
          rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt can)
      have free (A) (sa : A ∈ S) (ne : A ≠ T) (p) (pt : p ∈ T) (pa : p ∈ A) : z ≠ c A :=
        fun e => fresh (mem_image.mpr ⟨A,mem_filter.mpr
          ⟨mem_erase.mpr ⟨ne,sa⟩,⟨p,mem_inter.mpr ⟨pt,pa⟩⟩⟩,e.symm⟩)
      refine ⟨fun A => if A = T then z else c A,?_,by simpa [tx.symm,ty.symm] using same⟩
      intro p A ha B hb eq
      obtain ⟨sa,pa⟩ := mem_filter.mp ha
      obtain ⟨sb,pb⟩ := mem_filter.mp hb
      by_cases a : A = T <;> by_cases b : B = T <;> simp [a,b] at eq
      · exact a.trans b.symm
      · exact (free B sb b p (a ▸ pa) pb eq).elim
      · exact (free A sa a p (b ▸ pb) pa eq.symm).elim
      exact ok p (mem_filter.mpr ⟨mem_erase.mpr ⟨a,sa⟩,pa⟩)
        (mem_filter.mpr ⟨mem_erase.mpr ⟨b,sb⟩,pb⟩) eq
    · refine ⟨fun _ => 0,?_,rfl⟩
      intro p A ha B hb _
      obtain ⟨sa,pa⟩ := mem_filter.mp ha
      obtain ⟨sb,pb⟩ := mem_filter.mp hb
      have aa : A = X ∨ A = Y := by by_contra! h; exact more ⟨A,sa,h⟩
      have bb : B = X ∨ B = Y := by by_contra! h; exact more ⟨B,sb,h⟩
      rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
      · rfl
      · exact (disjoint_left.mp dis pa pb).elim
      · exact (disjoint_left.mp dis pb pa).elim
      · rfl

end EFL13M33Three.Outside.Regular
