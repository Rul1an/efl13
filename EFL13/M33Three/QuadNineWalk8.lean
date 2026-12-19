module
public import EFL13.M33Three.QuadNineSelect
public import EFL13.M33Three.QuadNineIndex3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Walk8
open EFLOuter (mask img gen sortL zipOK zipOK_mem emb img_mask mask_injective gen_complete
  testBit_mask testBit_adj bit_mask)
open EFL13Geometry (Family Linear)
def hit (targets : Layer) (r0 : Rep) (m s : ℕ) :=
  packedOK s && targets.contains (sortL ((m :: r0).map (img s)))
def Route (source targets : Layer) :=
  ∀ r0 ∈ source, ∃ seqs, zipOK (hit targets r0) (gen r0 9 3 511) seqs = true
def Stage (F : Family) (L : Line) (k : ℕ) (source : Layer) :=
  ∀ D ⊆ outer F L, D.card = k → ∃ r0 ∈ source, ∃ σ : Point ↪ Point,
    (outside L).map σ = firstNine ∧ reprOf D σ r0

theorem start (S : Quad F L) : Stage F L 0 [[]] := by
  intro D _ size
  obtain ⟨τ,h⟩ := labelNine S.nine
  refine ⟨[],by simp,τ,mask_injective (h.trans firstMask.symm),?_⟩
  simp [reprOf,card_eq_zero.mp size]

theorem generate {Q D : Family} {τ : P ↪ P} {rep : Rep}
    (linear : Linear Q) (sub : D ⊆ Q) (himg : reprOf D τ rep)
    {L : EFL13Geometry.Line} (hL : L ∈ Q) (notD : L ∉ D) (hcard : L.card = 3)
    (nine : L.map τ ⊆ firstNine) :
    mask (L.map τ) ∈ gen rep 9 3 511 := by
  unfold reprOf at himg
  have rep_mem {r : ℕ} (hr : r ∈ rep) : ∃ M ∈ D, mask (M.map τ) = r := by
    have : r ∈ rep.toFinset := List.mem_toFinset.mpr hr
    rw [← himg] at this
    exact mem_image.mp this
  have generated : mask (L.map τ) ∈ gen rep 9 3 511 := by
    rw [← firstMask]
    have h := gen_complete rep 9 3 (mask firstNine) ((L.map τ).map Fin.valEmbedding) (by decide)
      (by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
        obtain ⟨i,_,rfl⟩ := mem_map.mp (nine hz)
        exact i.isLt)
      (by rw [card_map, card_map, hcard])
      (fun x hx => (testBit_mask _ x).mpr (map_subset_map.mpr nine hx))
      (by
        intro x hx y hy ne
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx'
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy'
        apply Bool.eq_false_iff.mpr
        intro hbit
        obtain ⟨r, hr, bx, b_y⟩ := (testBit_adj rep _ _).mp hbit
        obtain ⟨M, hM, rfl⟩ := rep_mem hr
        have aM : a ∈ M := (mem_map' τ).mp ((bit_mask _ _).mp bx)
        have bM : b ∈ M := (mem_map' τ).mp ((bit_mask _ _).mp b_y)
        have ab : a ≠ b := fun e => ne (by rw [e])
        have two : ({a, b} : EFL13Geometry.Line).card = 2 := card_pair ab
        have inside : ({a, b} : EFL13Geometry.Line) ⊆ L ∩ M := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨ha, aM⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hb, bM⟩
        have := linear L hL M (sub hM) (fun e => notD (e ▸ hM))
        have := card_le_card inside
        omega)
    simpa [mask, sum_map] using h
  exact generated

theorem step (S : Quad F L) {k : ℕ} {source targets : Layer}
    (prev : Stage F L k source) (links : Route source targets) :
    Stage F L (k+1) targets := by
  intro U subU size
  obtain ⟨D,d⟩ := card_pos.mp (by omega : 0 < U.card)
  let T := U.erase D
  obtain ⟨r0,hr,τ,y,lab⟩ := prev T ((erase_subset _ _).trans subU)
    (by rw [show T = U.erase D from rfl,card_erase_of_mem d,size,Nat.add_sub_cancel])
  obtain ⟨seqs,h⟩ := links r0 hr
  have sub (A : Line) (m : A ∈ U) := (mem_filter.mp (mem_filter.mp (subU m)).1).1
  have nine : D.map τ ⊆ firstNine := by rw [← y];exact map_subset_map.mpr (exteriorSub (subU d))
  have ok := generate S.g.linear (show T ⊆ F from fun A m => sub A (mem_of_mem_erase m))
    lab (sub D d) (notMem_erase D _) (mem_filter.mp (subU d)).2 nine
  obtain ⟨s,o⟩ := zipOK_mem h ok
  simp only [hit,packedOK,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at o
  obtain ⟨⟨surj,inside⟩,last⟩ := o
  let e := emb s surj
  refine ⟨_,last,τ.trans e,?_,?_⟩
  · rw [← map_map,y]
    apply mask_injective
    rw [← img_mask s e (fun _ => rfl),firstMask,inside]
  · have each (U : Line) : mask (U.map (τ.trans e)) = img s (mask (U.map τ)) := by
      rw [img_mask s e (fun _ => rfl),map_map]
    unfold reprOf
    rw [sortL,List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)]
    have comp : (fun U : Line => mask (U.map (τ.trans e))) =
        img s ∘ fun U => mask (U.map τ) := funext each
    have whole : insert D T = U := insert_erase d
    unfold reprOf at lab
    rw [comp,← image_image,← whole,image_insert,lab]
    ext i
    simp
end Walk8
end EFL13M33Three.QuadNine
