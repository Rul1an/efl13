module
public import EFL13.M33Three.ReciprocalGrow
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

theorem finish (checked : Layers) (lin : EFL13Geometry.Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18)
    (pivot : ∃ p, degree Q p = 6) (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3)
    (size : (upper18 Q).card = 7) (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2) :
    Colorable Q := by
  obtain ⟨p,hp⟩ := pivot
  obtain ⟨r⟩ := makeArms lin p hp shape
  obtain ⟨a,b,c,d,sep,ab,cd⟩ := twoHands lin r size shape low 0
  obtain ⟨s,one,two⟩ := straight r sep ab cd
  obtain ⟨f,first,rows⟩ := select lin s size shape low one two
  obtain ⟨σ,v,m,u,n,inc⟩ := coverage lin s f first rows
  obtain ⟨len,nd,g,ok⟩ := checked v m u n
  apply paint lin sz cap (r := (u,g)) _ ok
  refine ⟨σ,Eq.symm ?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    exact inc x (List.mem_toFinset.mp hx)
  change _ ≤ u.toFinset.card
  rw [List.toFinset_card_of_nodup nd,len]
  exact le_trans card_image_le (le_of_eq t)
end EFL13M33Three.Outside.SmallBook.Seven
