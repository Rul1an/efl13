module
public import EFL13.M33Three.FourThree
@[expose] public section
namespace EFL13M33Three.FourSpare
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset
def later (t : Nat) (xs : List Nat) := xs.filter (fun m => decide ((line m ∩ line t).card ≤ 1))

theorem step {t : Nat} {xs core : List Nat}
    (pivot : Solve 3 (t::core) (later t xs)) (tail : Solve 4 core xs) : Solve 4 core (t::xs) := by
  intro D size sub ld P lin sz inc part long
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
      (fun A ha B hb => ld A (er ha) B (er hb)) P lin sz
      (by rw [cons];exact insert_subset (part ht) inc) (er.trans part)
    intro L hl big
    rw [cons]
    have := long L hl big
    simp only [mem_union,mem_insert,mem_erase] at *
    tauto
  apply tail D size _ ld P lin sz inc part long
  intro L hl
  exact (mem_insert.mp (sub hl)).resolve_left (fun e => ht (e ▸ hl))

theorem nil (core : List Nat) : Solve 4 core [] := by
  intro D size sub
  have le := card_le_card sub
  simp [decoded,size] at le

theorem reorder {core xs : List Nat} (eq : (potential core).toFinset = xs.toFinset)
    (h : Solve 4 core xs) : Solve 4 core (potential core) := by
  intro D size sub
  apply h D size
  simpa only [decoded,eq] using sub
end EFL13M33Three.FourSpare
