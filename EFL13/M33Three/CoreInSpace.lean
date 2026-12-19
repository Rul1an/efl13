module
public import EFL13.M33Three.PivotPoints
public import EFL13.M33Three.PivotMap
@[expose] public section

namespace EFL13M33Stars
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Three Finset

/-- All lines inserted by the star construction really occur in the space.
Coverage by pairs is used only for the forced two-point lines. -/
theorem core_subset (as : List Nat) (p : Fin 13) (legal : legalComplete as p)
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (asQ : ∀ a ∈ as, line a ∈ Q ∧ (line a).card = 4)
    (long : ∀ L ∈ Q, 4 ≤ L.card → ∃ a ∈ as, line a = L) :
    decoded (core as p ((legalEdges as p).filter (chosen Q p))) ⊆ Q := by
  let es := (legalEdges as p).filter (chosen Q p)
  let fixed := as.filter (fun a => a.testBit p) ++ es.map (fun e => mask p ||| e)
  let used := fixed.foldl (· ||| ·) (mask p)
  intro L h
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  have hn' : n ∈ as ++ es.map (fun e => mask p ||| e) ++
      (points.filter (fun x => !used.testBit x)).map (fun x => mask p ||| mask x) := List.mem_toFinset.mp hn
  rcases List.mem_append.mp hn' with h|h
  · rcases List.mem_append.mp h with a|t
    · exact (asQ n a).1
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp t
      exact of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨rangeV,unused⟩ := List.mem_filter.mp hv
  have vlt : v < 13 := List.mem_range.mp rangeV
  let x : Fin 13 := ⟨v,vlt⟩
  have noBit : ¬used.testBit v = true := by simpa using unused
  have exclude (e : Nat) (he : e ∈ fixed) (ev : e.testBit v = true) : False :=
    noBit ((used_bit fixed (mask p) v).mpr (Or.inr ⟨e,he,ev⟩))
  have ne : p ≠ x := by
    intro eq
    exact noBit ((used_bit fixed (mask p) v).mpr (Or.inl (by rw [point_bit]; exact decide_eq_true (congrArg Fin.val eq))))
  change line (ptMask p x) ∈ Q
  rw [actual_pair]
  apply (forced_pair lin cover ne).mpr
  rintro ⟨T,hT,hp,hx,n3⟩
  by_cases big : 4 ≤ T.card
  · obtain ⟨a,ha,rfl⟩ := long T hT big
    exact exclude a (List.mem_append_left _ (List.mem_filter.mpr ⟨ha,mem_line.mp hp⟩)) (mem_line.mp hx)
  · obtain ⟨e,he,eq⟩ := triple_selected as p legal Q lin asQ hT (by omega) hp
    exact exclude _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))
      (mem_line.mp (eq.symm ▸ hx : x ∈ atPoint p e))

end EFL13M33Stars
