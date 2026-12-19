module
public import EFL13.Rainbow8.Balanced
public import EFL13.Rainbow8.Capacity
@[expose] public section
namespace EFLRainbow8
set_option maxRecDepth 8192
private theorem indices4 : perfects.map Prod.fst = col0 :: tail1 := by decide +kernel
private theorem enough : 3 ≤ tail1.toFinset.card := by decide +kernel
private theorem unique : tail1.Nodup := by decide +kernel

theorem select_three (req : List (Nat × List Nat))
    (small : req.length ≤ 3) (ok : ∀ v ∈ req, v ∈ perfects) :
    ∃ r, balanced.testBit r = true ∧ ∀ v ∈ req, Nat.testBit v.1 r = true := by
  let want := (req.map Prod.fst).toFinset.erase col0
  have inside : want ⊆ tail1.toFinset := by
    intro x hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have mem := List.mem_map_of_mem (f := Prod.fst) (ok v hv)
    rw [indices4] at mem
    exact List.mem_toFinset.mpr ((List.mem_cons.mp mem).resolve_left hne)
  have size : want.card ≤ 3 := calc
    _ ≤ (req.map Prod.fst).toFinset.card := Finset.card_le_card (Finset.erase_subset _ _)
    _ ≤ (req.map Prod.fst).length := List.toFinset_card_le _
    _ ≤ 3 := by simpa using small
  obtain ⟨extra,hsub,hin,hn⟩ := Finset.exists_subsuperset_card_eq inside size enough
  let picked := tail1.filter fun c => c ∈ extra
  have setEq : picked.toFinset = extra := by
    ext x
    simp only [picked,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (hin hx),hx⟩⟩
  have len : picked.length = 3 := by
    rw [← List.toFinset_card_of_nodup (unique.filter _),setEq,hn]
  obtain ⟨r,hr,all⟩ := cover_sound (List.filter_sublist .. : picked.Sublist tail1) balanced (len ▸ fourCoverage)
  refine ⟨r,hr,?_⟩
  intro v hv
  by_cases same : v.1 = col0
  · simpa [same] using live_of_balanced hr
  apply all
  apply List.mem_toFinset.mp
  rw [setEq]
  exact hsub (Finset.mem_erase.mpr ⟨same,List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.fst) hv)⟩)

theorem normalized_four (req : List (Nat × List Nat))
    (small : req.length ≤ 3) (valid : ∀ v ∈ req, v ∈ perfects) :
    ∃ f : Nat → Shade,
      (∀ s, 3 ≤ (classEdges f s).card) ∧
      (∀ a ∈ edges, ∀ b ∈ edges, a < b → incident a b = true → f a ≠ f b) ∧
      (∀ v ∈ (col0,[3,12,48,192]) :: req,
        ∀ a ∈ v.2, ∀ b ∈ v.2, a < b → f a ≠ f b) := by
  obtain ⟨r,hr,hv⟩ := select_three req small valid
  refine ⟨edgeColor r,?_,fun _ ha _ hb lt meet => proper (live_of_balanced hr) ha hb lt meet,?_⟩
  · intro s
    have nd : edges.Nodup := by decide +kernel
    have eq : classEdges (edgeColor r) s = (edges.filter (fun e => edgeColor r e = s)).toFinset := by
      ext e
      simp [classEdges]
    rw [eq,List.toFinset_card_of_nodup (nd.filter _)]
    exact three_each hr s
  · intro v mem a ha b hb lt
    rcases List.mem_cons.mp mem with rfl | m
    · apply rainbow (col:=col0) (m:=[3,12,48,192]) (by decide +kernel) (live_of_balanced hr) ha hb lt
    · exact rainbow (valid v m) (hv v m) ha hb lt
end EFLRainbow8
