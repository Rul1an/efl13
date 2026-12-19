module
public import EFL13.M33Three.QuadNineFieldBook
public import EFL13.M33Three.QuadNineFieldMap
public import EFL13.M33Three.QuadNineEleven
@[expose] public section
namespace EFL13M33Three.QuadNine.Field
open Finset EFLOuter LL
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
variable {F : Family} {L : LL.Line}
theorem offer {R : Family} (row : Row firstNine R) {p : Pal}
    (inv : backOK p.1 p.2 = true) {n : ℕ} (pos : 0 < n) {r : List ℕ}
    (shape : R.image mask = r.toFinset) (g : allows n r p = true) :
    n ≤ (free firstNine (label p.1) 0 R).card := by
  simp only [allows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  apply (g.2.resolve_left (Nat.ne_of_gt pos)).trans
  exact nbits_le fun _ h b => hole_free (v := 0) inv row shape h b

theorem shieldSix (T : Order4 F L) (S : Quad F L)
    (form : T.form = (3,3,2,2)) (three : (hidden F L).card = 3) :
    ∃ p u, Good (outside L) p u T.R ∧
      (∀ e : LL.Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u) := by
  obtain ⟨σ,base,hid,rest⟩ := splitNine (filter_subset _ _) S.nine three
  let R (i : Fin 4) := send σ (T.R i)
  have row (i) : Row firstNine (R i) := base ▸ (T.edge S i).sendTo σ
  have sub (i) : support (R i) ⊆ room 63 := by
    intro x hx
    have mem := (row i).subset hx
    rw [← base] at mem
    obtain ⟨y,hy,rfl⟩ := mem_map.mp mem
    have r := (support_send σ (T.R i) y).mp hx
    exact rest (mem_map_of_mem σ (mem_sdiff.mpr ⟨hy,fun h => hidden_off h r⟩))
  simp only [Order4.form,Prod.mk.injEq] at form
  have size (i) : (R i).card = (T.R i).card := send_size σ _
  obtain ⟨v,hv,mv⟩ := locate (row 0) (sub 0) ((size 0).trans form.1) rowsA
  obtain ⟨w,hw,mw⟩ := locate (row 1) (sub 1) ((size 1).trans form.2.1) rowsA
  obtain ⟨y,hy,my⟩ := locate (row 2) (sub 2) ((size 2).trans form.2.2.1) rowsC
  obtain ⟨z,hz,mz⟩ := locate (row 3) (sub 3) ((size 3).trans form.2.2.2) rowsD
  obtain ⟨j,hj,b0,b1,b2,b3⟩ := combine checkA checkC checkD together hv hw hy hz
  have check := List.all_eq_true.mp labels _ hj
  simp only [sound,Bool.and_eq_true] at check
  let p := label j.1
  have lab := label_ok check.1.1
  have rain (i : Fin 4) : Rainbow p 0 (R i) := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact rootRain mv (Bool.and_eq_true _ _ |>.mp b0).1
    · exact rootRain mw (Bool.and_eq_true _ _ |>.mp b1).1
    · exact rootRain my (Bool.and_eq_true _ _ |>.mp b2).1
    · exact rootRain mz (Bool.and_eq_true _ _ |>.mp b3).1
  have slots (i : Fin 4) :
      (free firstNine p 0 (R i)).card = (free (outside L) (p ∘ σ) 0 (T.R i)).card := by
    rw [← base,show R i = send σ (T.R i) from rfl,free_send,card_map]
  have cy := (offer (row 2) check.1.2 (by decide : 0 < 4) my b2).trans_eq (slots 2)
  have dz := (offer (row 3) check.1.2 (by decide : 0 < 3) mz b3).trans_eq (slots 3)
  refine ⟨p ∘ σ,0,⟨?_,fun i => (rain i).pull,?_,?_⟩,?_⟩
  · rw [← base] at lab
    exact fun _ hx _ hy e => σ.injective (lab (mem_map_of_mem σ hx) (mem_map_of_mem σ hy) e)
  · intro l
    exact (by omega)
  · exact fun _ _ => ⟨(by omega),dz,cy.trans (card_le_card subset_union_left)⟩
  · intro e sub two hit
    have inside : e.map σ ⊆ room 448 := (map_subset_map.mpr sub).trans hid
    have g := genNine (show (e.map σ).card = 2 by rw [card_map,two]) inside
      (show room 448 ⊆ firstNine from filter_subset _ _)
    rw [show mask (room 448) = 448 by decide +kernel] at g
    have ne := bne_iff_ne.mp (List.all_eq_true.mp check.2 _ g)
    rw [tone_eq j.1 (inside.trans (filter_subset _ _)),middle_send] at ne
    exact ne (congrArg Fin.val hit)
end EFL13M33Three.QuadNine.Field
