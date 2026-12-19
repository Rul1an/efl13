module
public import EFL13.Rainbow8.Actions
public import EFL13.Rainbow8.FourNormal
@[expose] public section
namespace EFLRainbow8

theorem four_balanced (M : Fin 4 → Finset Nat)
    (bounds : ∀ i, ∀ e ∈ M i, e ∈ edges)
    (matchings : ∀ i, ∀ a ∈ M i, ∀ b ∈ M i, compatible a b = true) :
    ∃ color : Nat → Shade,
      (∀ s, 3 ≤ (classEdges color s).card) ∧
      (∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → color a ≠ color b) ∧
      (∀ i, ∀ a ∈ M i, ∀ b ∈ M i, a ≠ b → color a ≠ color b) := by
  classical
  obtain ⟨first,hfirst,cfirst⟩ := extend (M 0) (bounds 0) (matchings 0)
  obtain ⟨f,baseFirst,into,action⟩ := move hfirst
  have next (i : Fin 3) : ∃ row ∈ perfects, ∀ a ∈ M i.succ, f a ∈ row.2 := by
    obtain ⟨row,hr,sub⟩ := extend ((M i.succ).image f) (by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact into x (bounds _ _ hx)) (by
      intro v hv w hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
      have ⟨inj,inc⟩ := action a (bounds _ _ ha) b (bounds _ _ hb)
      have good := matchings i.succ a ha b hb
      by_cases eq : a=b
      · simp [eq,compatible]
      · simpa [compatible,inc,eq,show f a ≠ f b from fun h => eq (inj.mp h)] using good)
    exact ⟨row,hr,fun a ha => sub _ (Finset.mem_image_of_mem f ha)⟩
  choose row hr useRow using next
  let req := List.ofFn row
  have onlist (i) : row i ∈ req := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨g,balancedG,prop,rain⟩ := normalized_four req (by simp [req]) (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hr i)
  have bij : edges.toFinset.image f = edges.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_toFinset.mpr (into x (List.mem_toFinset.mp hx))
    · rw [Finset.card_image_of_injOn]
      intro x hx y hy eq
      exact (action x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)).1.mp eq
  refine ⟨g ∘ f,?_,?_,?_⟩
  · intro s
    apply (balancedG s).trans
    apply (Finset.card_le_card ?_).trans (Finset.card_image_le (s:=classEdges (g ∘ f) s) (f:=f))
    intro y hy
    obtain ⟨yh,shade⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,xh,rfl⟩ := Finset.mem_image.mp (bij.symm ▸ yh : y ∈ edges.toFinset.image f)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨xh,shade⟩,rfl⟩
  · intro a ha b hb ne meet
    have ⟨inj,inc⟩ := action a ha b hb
    rcases lt_or_gt_of_ne (fun eq => ne (inj.mp eq)) with lt | gt
    · exact prop _ (into _ ha) _ (into _ hb) lt (inc.trans meet)
    · apply Ne.symm (prop _ (into _ hb) _ (into _ ha) gt _)
      rwa [incident,Nat.land_comm,← incident,inc]
  · intro i
    induction i using Fin.cases with
    | zero =>
      intro a ha b hb ne
      have inj := (action a (bounds _ _ ha) b (bounds _ _ hb)).1
      have pr := rain (col0,base) (List.mem_cons_self ..)
      have aa := baseFirst a (cfirst a ha)
      have bb := baseFirst b (cfirst b hb)
      rcases lt_or_gt_of_ne (fun eq => ne (inj.mp eq)) with lt | gt
      · exact pr _ aa _ bb lt
      · exact (pr _ bb _ aa gt).symm
    | succ i =>
      intro a ha b hb ne
      have inj := (action a (bounds _ _ ha) b (bounds _ _ hb)).1
      have pr := rain (row i) (List.mem_cons_of_mem _ (onlist i))
      rcases lt_or_gt_of_ne (fun eq => ne (inj.mp eq)) with lt | gt
      · exact pr _ (useRow i _ ha) _ (useRow i _ hb) lt
      · exact (pr _ (useRow i _ hb) _ (useRow i _ ha) gt).symm
end EFLRainbow8
