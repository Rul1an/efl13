module
public import EFL13.M33Three.FourStep
public import EFL13.M33Three.FourGuard
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
theorem guarded_step {u v : Fin 13} {t : Nat} {xs core : List Nat}
    (pivot : Guard u v 3 (t::core) (later t xs)) (tail : Guard u v 4 core xs) : Guard u v 4 core (t::xs) := by
  intro D size sub lim ld P lin sz inc part long
  have cons (ls : List Nat) : decoded (t::ls) = insert (line t) (decoded ls) := by
    simp [decoded]
  rw [cons] at sub
  by_cases ht : line t ∈ D
  · have dom : D.erase (line t) ⊆ decoded (later t xs) := by
      intro L hl
      obtain ⟨neq,inD⟩ := mem_erase.mp hl
      obtain ⟨m,hm,eq⟩ := mem_image.mp ((mem_insert.mp (sub inD)).resolve_left neq)
      refine mem_image.mpr ⟨m,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hm,?_⟩),eq⟩
      rw [eq]
      exact decide_eq_true (ld L inD _ ht neq)
    have er := erase_subset (line t) D
    apply pivot (D.erase (line t)) (by rw [card_erase_of_mem ht,size]) dom
      ((card_le_card (filter_subset_filter _ er)).trans (show (D.filter (fun L => u ∈ L ∧ v ∉ L)).card ≤ 2 from lim))
      (fun A ha B hb => ld A (er ha) B (er hb)) P lin sz
      (by rw [cons];exact insert_subset (part ht) inc) (er.trans part)
    intro L hl big
    rw [cons]
    have := long L hl big
    simp only [mem_union,mem_insert,mem_erase] at *
    tauto
  apply tail D size _ lim ld P lin sz inc part long
  intro L hl
  exact (mem_insert.mp (sub hl)).resolve_left (fun e => ht (e ▸ hl))

theorem guarded_nil (u v : Fin 13) (core : List Nat) : Guard u v 4 core [] := by
  intro D size sub
  have le := card_le_card sub
  simp [decoded,size] at le

theorem guarded_reorder {u v : Fin 13} {core xs : List Nat} (eq : (potential core).toFinset = xs.toFinset)
    (h : Guard u v 4 core xs) : Guard u v 4 core (potential core) := by
  intro D size sub
  apply h D size
  simpa only [decoded,eq] using sub
end EFL13M33Three.FourSpare
