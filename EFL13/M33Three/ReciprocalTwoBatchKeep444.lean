module
import all EFL13.M33Three.ReciprocalTwoBatchLink332
public import EFL13.M33Three.ReciprocalTwoBatchLong333
public import Batteries.Tactic.OpenPrivate
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
open private wholeRow332 avoid332 from EFL13.M33Three.ReciprocalTwoBatchLink332
set_option maxHeartbeats 5500000
variable {Q : Family} {T : Line} {a b c : Fin 13}

/-- Reserve one triple and all the pairs of the third row. -/
theorem keep444 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 4)
    (bank : ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
      A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
      C ⊆ net Tᶜ (Outside.away Q T) → A.card = 3 → B.card = 3 → C.card = 2 →
      Ready332 Tᶜ (Outside.away Q T) A B C) :
    ∃ U ∈ fan60 Q T c, ∃ K : Family,
      K = retainedTwo Q T b c a (fan60 Q T b) (fan60 Q T c \ {U}) ∧
      K ⊆ Q ∧ (∀ L ∈ K, L.card = 2 → L ⊆ Tᶜ) ∧ (through K c).card ≤ 3 ∧
      ∃ f : Line → Fin 13, Proper K f ∧ ∀ L ∈ K, (f L).val < 9 := by
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have hc : c ∈ T := by simp [h.shape]
  obtain ⟨ra,na,ca⟩ := wholeRow332 q cap h.mem ha
  obtain ⟨rb,nb,cb⟩ := wholeRow332 q cap h.mem hb
  obtain ⟨rc,nc,_⟩ := wholeRow332 q cap h.mem hc
  have size : (fan60 Q T c).card = 3 := by have := fanCount h.mem hc; omega
  obtain ⟨U,mu⟩ := card_pos.mp (by omega : 0 < (fan60 Q T c).card)
  let R := fan60 Q T c \ {U}
  have sub : R ⊆ fan60 Q T c := sdiff_subset
  have len : R.card = 2 := by
    unfold R
    rw [sdiff_singleton_eq_erase, card_erase_of_mem mu, size]
  let C := R.image (fun L => L \ T)
  have sm : C ⊆ row60 Q T c := image_mono _ sub
  have r : Row Tᶜ C := ⟨fun _ m => rc.inside _ (sm m),fun _ m => rc.size _ (sm m),
    fun _ m _ n => rc.apart _ (sm m) _ (sm n)⟩
  have sz : C.card = 2 := (card_image_iff.mpr (projInj q h.mem hc sub)).trans len
  obtain ⟨g,w,x,y,z,k,ma,mb,mc,_⟩ := bank _ _ _ ra rb r na nb (sm.trans nc) (by omega) (by omega) sz
  have av : ∀ L ∈ fan60 Q T b ∪ R ∪ fan60 Q T a, g (L \ T) ≠ k := avoid332 mb mc ma
  have eq : T = {b,c,a} := by rw [h.shape]; ext; simp [or_comm, or_left_comm]
  let K := retainedTwo Q T b c a (fan60 Q T b) R
  refine ⟨U,mu,K,rfl,sdiff_subset,?_,?_,retainedTwoFree q h.mem eq cap (Subset.refl _) sub g w
    ⟨⟨k.val,by have := k.isLt; omega⟩,k.isLt,fun _ l e => av _ l (Fin.ext e)⟩
    (projectedRain q h.mem hb (Subset.refl _) g y) (projectedRain q h.mem hc sub g z) x⟩
  · intro L m two p l
    apply mem_compl.mpr
    intro pt
    obtain ⟨i,no⟩ := mem_sdiff.mp m
    have ne : L ≠ T := by intro e; have := (mem_filter.mp h.mem).2; subst L; omega
    have fresh {d : Fin 13} {X : Family} (dx : d ∈ L) (sx : X ⊆ fan60 Q T d) :
        L ∈ freshRow Q T d X := by
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨i,dx⟩⟩,?_⟩
      intro hx
      have := (mem_filter.mp (mem_filter.mp (mem_erase.mp (sx hx)).2).1).2
      omega
    simp only [h.shape,mem_insert,mem_singleton] at pt
    rcases pt with rfl|rfl|rfl
    · exact no (mem_union_right _ (fresh l (Subset.refl _)))
    · exact no (mem_union_left _ (mem_union_left _ (fresh l (Subset.refl _))))
    · exact no (mem_union_left _ (mem_union_right _ (fresh l sub)))
  · have le : through K c ⊆ insert T R := by
      intro L m
      obtain ⟨u,v⟩ := mem_filter.mp m
      obtain ⟨i,no⟩ := mem_sdiff.mp u
      rw [mem_insert]
      by_cases hL : L = T
      · exact Or.inl hL
      right
      by_contra miss
      exact no (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨hL,mem_filter.mpr ⟨i,v⟩⟩,miss⟩)))
    exact (card_le_card le).trans ((card_insert_le _ _).trans (by omega))
end EFL13M33Three.QuadNine.Walk10
