module
public import EFL13.M33Three.ReciprocalArms
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

abbrev I := Fin 6
def apart (i a b c d : I) := a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ c ≠ i ∧ d ≠ i ∧ c ≠ d ∧
  a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
def Hold (r : Arms Q) (i a b : I) :=
  ({r.l i, r.h a, r.h b} : Line) ∈ tri Q

theorem singleHand (lin : EFL13Geometry.Linear Q) (r : Arms Q) (size : (upper18 Q).card = 7)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2)
    (i : I) (T : Line) (ht : T ∈ tri Q) (hit : r.l i ∈ T)
    (diff : T ≠ {r.p,r.h i,r.l i}) :
    ∃ a b : I, a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ T = {r.l i,r.h a,r.h b} := by
  have dis := EFL13M33Three.punctured_disjoint lin (r.l i) (mem_filter.mp ht).1
    (mem_filter.mp (r.arm i)).1 hit (by simp) diff
  have free (x) (hx : x ∈ upper18 Q ∩ T) : x ≠ r.p ∧ x ≠ r.h i := by
    obtain ⟨u,v⟩ := mem_inter.mp hx
    have ne : x ≠ r.l i := fun e => r.lower i (e ▸ u)
    have no : x ∉ ({r.p,r.h i,r.l i} : Line) :=
      fun z => disjoint_left.mp dis (mem_erase.mpr ⟨ne,v⟩) (mem_erase.mpr ⟨ne,z⟩)
    simp at no
    exact ⟨no.1,no.2.1⟩
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (shape T ht)
  have mx : x ∈ upper18 Q ∩ T := by rw [eq];simp
  have my : y ∈ upper18 Q ∩ T := by rw [eq];simp
  obtain ⟨a,rfl⟩ := r.hitsH size (mem_inter.mp mx).1 (free x mx).1
  obtain ⟨b,rfl⟩ := r.hitsH size (mem_inter.mp my).1 (free y my).1
  refine ⟨a,b,fun e => (free _ mx).2 (congrArg r.h e),fun e => (free _ my).2 (congrArg r.h e),
    fun e => ne (congrArg r.h e),?_⟩
  have low (j) : r.l i ≠ r.h j := fun e => r.lower i (e.symm ▸ r.upper j)
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset hit (insert_subset (mem_inter.mp mx).2
    (singleton_subset_iff.mpr (mem_inter.mp my).2)))
  simp [(mem_filter.mp ht).2,low,ne]

theorem twoHands (lin : EFL13Geometry.Linear Q) (r : Arms Q) (size : (upper18 Q).card = 7)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2)
    (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3) (i : I) :
    ∃ a b c d, apart i a b c d ∧ Hold r i a b ∧ Hold r i c d := by
  let A : Line := {r.p,r.h i,r.l i}
  let S := (tri Q).filter (r.l i ∈ ·)
  have n : S.card = 3 := low _ (mem_compl.mpr (r.lower i))
  have m : A ∈ S := mem_filter.mpr ⟨r.arm i,by simp [A]⟩
  obtain ⟨T,U,ne,eq⟩ := card_eq_two.mp
    (show (S.erase A).card = 2 by rw [card_erase_of_mem m,n])
  obtain ⟨nt,mt⟩ := mem_erase.mp (show T ∈ S.erase A by rw [eq];simp)
  obtain ⟨nu,mu⟩ := mem_erase.mp (show U ∈ S.erase A by rw [eq];simp)
  obtain ⟨ht,lt⟩ := mem_filter.mp mt
  obtain ⟨hu,lu⟩ := mem_filter.mp mu
  obtain ⟨a,b,ai,bi,ab,et⟩ := singleHand lin r size shape i T ht lt nt
  obtain ⟨c,d,ci,di,cd,eu⟩ := singleHand lin r size shape i U hu lu nu
  have dis := EFL13M33Three.punctured_disjoint lin (r.l i) (mem_filter.mp ht).1
    (mem_filter.mp hu).1 lt lu ne
  have sep (j k) (t : r.h j ∈ T) (u : r.h k ∈ U) : j ≠ k := by
    rintro rfl
    have x : r.h j ≠ r.l i := fun e => r.lower i (e ▸ r.upper j)
    exact disjoint_left.mp dis (mem_erase.mpr ⟨x,t⟩) (mem_erase.mpr ⟨x,u⟩)
  have av : r.h a ∈ T := by simp [et]
  have bv : r.h b ∈ T := by simp [et]
  have cv : r.h c ∈ U := by simp [eu]
  have dv : r.h d ∈ U := by simp [eu]
  refine ⟨a,b,c,d,⟨ai,bi,ab,ci,di,cd,sep a c av cv,sep a d av dv,sep b c bv cv,sep b d bv dv⟩,
    ?_,?_⟩
  · unfold Hold; rwa [← et]
  · unfold Hold; rwa [← eu]

def Arms.relabel (r : Arms Q) (e : I ≃ I) : Arms Q :=
  ⟨r.p,r.h ∘ e,r.l ∘ e,r.high,fun i => r.upper (e i),fun i => r.lower (e i),
   fun i => r.hp (e i),r.injH.comp e.injective,r.injL.comp e.injective,fun i => r.arm (e i)⟩

def reorder (a b c d e : I) (i : I) : I :=
  match i.val with
  | 0 => 0
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => e

theorem straight (r : Arms Q) {a b c d : I} (sep : apart 0 a b c d)
    (one : Hold r 0 a b) (two : Hold r 0 c d) :
    ∃ s : Arms Q, Hold s 0 1 2 ∧ Hold s 0 3 4 := by
  have key : ∀ a b c d : I, apart 0 a b c d →
      ∃ e : I, ∀ i j : I, reorder a b c d e i = reorder a b c d e j → i = j := by
    unfold apart
    decide +kernel
  obtain ⟨e,good⟩ := key a b c d sep
  have inj : Function.Injective (reorder a b c d e) := fun _ _ h => good _ _ h
  let f := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  exact ⟨r.relabel f,one,two⟩
end EFL13M33Three.Outside.SmallBook.Seven
