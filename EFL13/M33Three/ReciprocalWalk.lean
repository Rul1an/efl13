module
public import EFL13.M33Three.QuadNineWalk8
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Finset EFLOuter
open EFL13Geometry (Family Linear)
set_option maxHeartbeats 3200000
def tenEmb : Fin 10 ↪ P := ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun z : P => z.val) h)⟩
def firstTen := univ.map tenEmb
theorem firstMask : mask firstTen = 1023 := by decide +kernel

theorem labelTen {Y : Line} (size : Y.card = 10) :
    ∃ τ : P ↪ P, mask (Y.map τ) = 1023 := by
  classical
  let f : Fin 10 ↪ P := (Y.equivFinOfCardEq size).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ Y))
  let rel := f.toEquivRange.symm.trans tenEmb.toEquivRange
  let τ : P ↪ P := rel.extendSubtype.toEmbedding
  have lab (i : Fin 10) : τ (f i) = tenEmb i := by
    change rel.extendSubtype (f i) = tenEmb i
    rw [Equiv.extendSubtype_apply_of_mem rel (f i) ⟨i,rfl⟩]
    change tenEmb (f.toEquivRange.symm (f.toEquivRange i)) = _
    rw [Equiv.symm_apply_apply]
  have sub : firstTen ⊆ Y.map τ := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨f i,((Y.equivFinOfCardEq size).symm i).property,lab i⟩
  have eq : firstTen = Y.map τ := eq_of_subset_of_card_le sub (by
    rw [firstTen,card_map,card_map,size,card_univ,Fintype.card_fin])
  exact ⟨τ,by rw [← eq,firstMask]⟩

def packedOK (s : ℕ) := img s 8191 == 8191 && img s 1023 == 1023
variable {F : Family} {Y : Line}
def hit (targets : Layer) (r0 : Rep) (m s : ℕ) :=
  packedOK s && targets.contains (sortL ((m :: r0).map (img s)))
def Route (source targets : Layer) :=
  ∀ r0 ∈ source, ∃ seqs, zipOK (hit targets r0) (gen r0 10 3 1023) seqs = true
def Stage (k : ℕ) (source : Layer) :=
  ∀ (Y : Line) (U : Family), Y.card = 10 → Linear U → (∀ M ∈ U, M ⊆ Y ∧ M.card = 3) →
    U.card = k → ∃ r0 ∈ source, ∃ σ : P ↪ P, Y.map σ = firstTen ∧ reprOf U σ r0

theorem start : Stage 0 [[]] := by
  intro Y U size _ _ empty
  obtain ⟨τ,h⟩ := labelTen size
  refine ⟨[],by simp,τ,mask_injective (h.trans firstMask.symm),?_⟩
  simp [reprOf,card_eq_zero.mp empty]

theorem generate {Q D : Family} {τ : P ↪ P} {rep : Rep}
    (linear : Linear Q) (sub : D ⊆ Q) (himg : reprOf D τ rep)
    {L : EFL13Geometry.Line} (hL : L ∈ Q) (notD : L ∉ D) (hcard : L.card = 3)
    (nine : L.map τ ⊆ firstTen) :
    mask (L.map τ) ∈ gen rep 10 3 1023 := by
  unfold reprOf at himg
  have rep_mem {r : ℕ} (hr : r ∈ rep) : ∃ M ∈ D, mask (M.map τ) = r := by
    have : r ∈ rep.toFinset := List.mem_toFinset.mpr hr
    rw [← himg] at this
    exact mem_image.mp this
  have generated : mask (L.map τ) ∈ gen rep 10 3 1023 := by
    rw [← firstMask]
    have h := gen_complete rep 10 3 (mask firstTen) ((L.map τ).map Fin.valEmbedding) (by decide)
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

theorem step {k : ℕ} {source targets : Layer}
    (prev : Stage k source) (links : Route source targets) :
    Stage (k+1) targets := by
  intro Y U ten lin subU size
  obtain ⟨D,d⟩ := card_pos.mp (by omega : 0 < U.card)
  let T := U.erase D
  have sub : T ⊆ U := erase_subset _ _
  obtain ⟨r0,hr,τ,y,lab⟩ := prev Y T ten (fun M m N n => lin M (sub m) N (sub n))
    (fun M m => subU M (sub m))
    (by rw [show T = U.erase D from rfl,card_erase_of_mem d,size,Nat.add_sub_cancel])
  obtain ⟨seqs,h⟩ := links r0 hr
  have ten' : D.map τ ⊆ firstTen := by rw [← y];exact map_subset_map.mpr (subU D d).1
  have ok := generate lin sub lab d (notMem_erase D _) (subU D d).2 ten'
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
end EFL13M33Three.QuadNine.Walk10
