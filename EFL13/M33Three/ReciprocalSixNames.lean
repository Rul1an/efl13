module
public import EFL13.M33Three.ReciprocalSixTypes
public import EFL13.M33Three.ZeroLabels
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

def Aligned (Q : Family) (σ : Equiv.Perm Pt) : Prop :=
  ∀ x, x ∈ upper18 Q ↔ (σ x).val < 6
def top : List Pt := [0,1,2,3,4,5]

theorem assignNames (r : Special Q) (size : (upper18 Q).card = 6)
    (i j k : Fin 3) (nd : [i,j,k].Nodup) (xs ys : List Pt)
    (nx : xs.Nodup) (low : ∀ x ∈ xs, x ∈ (upper18 Q)ᶜ)
    (target : (top ++ ys).Nodup) (len : xs.length = ys.length) :
    ∃ σ : Equiv.Perm Pt, Aligned Q σ ∧ σ (r.h i) = 0 ∧ σ (r.h j) = 1 ∧ σ (r.h k) = 2 ∧
      xs.map σ = ys := by
  let pre := [r.h i,r.h j,r.h k]
  have sub : pre.toFinset ⊆ upper18 Q := by
    intro x m
    simp [pre] at m
    rcases m with rfl|rfl|rfl <;> apply r.high
  have np : pre.Nodup := nd.map r.injH
  let hs := pre ++ (upper18 Q \ pre.toFinset).toList
  have hl : hs.length = 6 := by
    rw [show hs = pre ++ _ from rfl,List.length_append,Finset.length_toList,
        card_sdiff_of_subset sub,size,List.toFinset_card_of_nodup np]
    rfl
  have eq : hs.toFinset = upper18 Q := by
    unfold hs
    rw [List.toFinset_append,Finset.toList_toFinset,union_sdiff_of_subset sub]
  have nh : hs.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m:=(hs : Multiset Pt))).mp
      (by change hs.toFinset.card = hs.length;rw [eq,hl,size])
  have no : (hs ++ xs).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nh,nx,?_⟩
    rintro x xh y xl rfl
    exact mem_compl.mp (low x xl) (by rw [← eq];exact List.mem_toFinset.mpr xh)
  obtain ⟨σ,e⟩ := Regular.Zero.name_list _ _ no target (by simp [hl,len,top];omega)
  rw [List.map_append] at e
  have hlen : (hs.map σ).length = 6 := by simp [hl]
  have a := congrArg (List.take 6) e
  have b := congrArg (List.drop 6) e
  rw [← hlen,List.take_left,hlen] at a
  rw [← hlen,List.drop_left,hlen] at b
  change hs.map σ = top at a
  have aligned : Aligned Q σ := by
    intro x
    have test : ∀ x : Pt, x ∈ top ↔ x.val < 6 := by decide +kernel
    rw [← test,← a,← eq,List.mem_toFinset]
    simp
  simp only [hs,pre,List.cons_append,List.nil_append,List.map_cons,top,List.cons.injEq] at a
  exact ⟨σ,aligned,a.1,a.2.1,a.2.2.1,b⟩
end EFL13M33Three.Outside.SmallBook.Six
