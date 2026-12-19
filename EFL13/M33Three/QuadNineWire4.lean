module
public import EFL13.M33Three.QuadNineSeed4
public import EFL13.M33Three.QuadNineIndex3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Wire4
open EFLOuter (mask img digit gen sortL zipOK zipOK_mem emb img_mask mask_injective)
open Cells
def rep (G : Line) := [7,25,mask G]
def options (G : Line) := (gen (rep G) 13 3 8191).filter (fun m => m < 512)
def link (endpoints : Layer) (G : Line) (m s : ℕ) :=
  packedOK s && digit s 0 == 0 && endpoints.contains (sortL ((m :: rep G).map (img s)))
def Route (endpoints : Layer) :=
  ∀ G ∈ types3, ∃ links, zipOK (link endpoints G) (options G) links = true

theorem travel (S : Quad F L) (n : (outer F L).card = 4)
    {x : Point} (two : 2 ≤ deg (outer F L) x) {eps : Layer} (route : Route eps) :
    ∃ r ∈ eps, ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧ σ x = 0 ∧
      Stripe3.Listed (send σ (outer F L)) r := by
  obtain ⟨D,d,G,g,τ,y,z,t⟩ := S.seed4 n two
  obtain ⟨links,h⟩ := route G g
  let T := (outer F L).erase D
  have lab : reprOf T τ (rep G) := by
    have same : send τ T = model G := t
    have eq := congrArg (fun U : Finset Line => U.image mask) same
    have p : mask left3 = 7 := by decide +kernel
    have q : mask right3 = 25 := by decide +kernel
    simpa only [reprOf,send,image_image,Function.comp_def,model,image_insert,image_singleton,p,q,rep,
      List.toFinset_cons,List.toFinset_nil,insert_empty_eq] using eq
  have sub (U : Line) (u : U ∈ outer F L) := (mem_filter.mp (mem_filter.mp u).1).1
  have sz := (mem_filter.mp d).2
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < D.card)
  have gen1 := choices_complete S.g.linear (show T ⊆ F from fun U m => sub U (mem_of_mem_erase m))
    lab (sub D d) (notMem_erase D _) sz hv
  have nine : D.map τ ⊆ firstNine := by rw [← y];exact map_subset_map.mpr (exteriorSub d)
  have gen2 := genNine (show (D.map τ).card = 3 by rw [card_map,sz]) nine (Subset.rfl : firstNine ⊆ firstNine)
  rw [firstMask] at gen2
  have small : (gen [] 9 3 511).all (fun m => m < 512) = true := by decide +kernel
  have avail : mask (D.map τ) ∈ options G :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp gen1).1,List.all_eq_true.mp small _ gen2⟩
  obtain ⟨s,o⟩ := zipOK_mem h avail
  simp only [link,packedOK,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at o
  obtain ⟨⟨⟨surj,inside⟩,pin⟩,last⟩ := o
  let e := emb s surj
  refine ⟨_,last,τ.trans e,?_,?_,?_⟩
  · rw [← map_map,y]
    apply mask_injective
    rw [← img_mask s e (fun _ => rfl),firstMask,inside]
  · change e (τ x) = 0
    rw [z]
    exact Fin.ext pin
  · have each (U : Line) : mask (U.map (τ.trans e)) = img s (mask (U.map τ)) := by
      rw [img_mask s e (fun _ => rfl),map_map]
    unfold Stripe3.Listed send
    rw [image_image,sortL,List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)]
    simp only [Function.comp_def]
    have comp : (fun U : Line => mask (U.map (τ.trans e))) =
        img s ∘ fun U => mask (U.map τ) := funext each
    have whole : insert D T = outer F L := insert_erase d
    unfold reprOf at lab
    rw [comp,← image_image,← whole,image_insert,lab]
    ext i
    simp
end Wire4
end EFL13M33Three.QuadNine
