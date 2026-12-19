module
public import EFL13.R6.OneColour
@[expose] public section

namespace EFL13OneColour
open LL Finset EFL13C9Census EFL13K0Census
variable {F : Finset Line} {L : Line}

/-- A matching of colour zero and one reserved line of colour one suffice.
The remaining conditions concern points, cardinality and membership. -/
theorem color_with_reserve (g : Space F) (hl : L ∈ F) (six : L.card = 6) (k0 : K F L = 0)
    (Z : Finset Line) (outside : Z ⊆ Out F L)
    (matching : ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B)
    (piCovered : ∀ x ∈ Pi F L, ∃ M ∈ Z, x ∈ M)
    (Y : Line) (yHp : Y ∈ Hp F L) (yL : Y ≠ L) (yNot : Y ∉ Z)
    (full : ∀ x ∉ L, (thru (Anc F L) x).card + o F L x = 6 → (∃ M ∈ Z, x ∈ M) ∨ x ∈ Y)
    (pm : P → P) (points : ∀ a ∈ Unused F L, pm a ∉ L ∧ pm a ∉ Y)
    (distinct : ∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b)
    (small : (ph1 F L (insert Y (insert L Z))).card ≤ 11) : EFL13Completion.Colorable F := by
  classical
  let fixed := insert Y (insert L Z)
  let f (M : Line) : Fin 13 := if M = Y then 1 else 0
  have lf : L ∈ fixed := mem_insert_of_mem (mem_insert_self _ _)
  have lh : L ∈ Hp F L := mem_filter.mpr ⟨hl,Or.inl rfl⟩
  have lf0 : f L = 0 := ite_eq_right yL.symm
  have zf (M : Line) (m : M ∈ Z) : f M = 0 := ite_eq_right (fun (e : M = Y) => yNot (e ▸ m))
  have red (M : Line) (hm : M ∈ Hp F L) (fixM : M ∈ fixed) (x : P) (hx : x ∈ M) :
      f M ∈ colsF F L fixed f x :=
    mem_image.mpr ⟨M,mem_filter.mpr ⟨mem_thru.mpr ⟨hm,hx⟩,fixM⟩,rfl⟩
  have zero {x : P} (h : ∃ M ∈ Z, x ∈ M) : (0 : Fin 13) ∈ colsF F L fixed f x := by
    obtain ⟨M,m,xm⟩ := h
    obtain ⟨mF,dis⟩ := mem_filter.mp (outside m)
    have mh : M ∈ Hp F L := mem_filter.mpr ⟨mF,Or.inr (by rw [sdiff_eq_self_of_disjoint dis]; exact g.size M mF)⟩
    rw [← zf M m]
    exact red M mh (mem_insert_of_mem (mem_insert_of_mem m)) x xm
  have apart (A) (ha : A ∈ insert L Z) (B) (hb : B ∈ insert L Z) (ne : A ≠ B) : Disjoint A B := by
    rcases mem_insert.mp ha with rfl|az <;> rcases mem_insert.mp hb with rfl|bz
    · exact (ne rfl).elim
    · exact (mem_filter.mp (outside bz)).2.symm
    · exact (mem_filter.mp (outside az)).2
    · exact matching _ az _ bz ne
  apply rule6h g hl (card_outside_seven six) fixed f lf lf0 _ 1 (by decide)
    pm (fun a h => (points a h).1) distinct _ _ _ _ (small_heavy F L fixed f pm 1 (by intro M _; by_cases eq : M = Y <;> simp [f,eq]) small)
  · intro A a B b hit
    by_cases ea : A = Y <;> by_cases eb : B = Y
    · exact (hit.1 (ea.trans eb.symm)).elim
    · simp [f,ea,eb]
    · simp [f,ea,eb]
    · exact (hit.2 (apart A ((mem_insert.mp a).resolve_left ea)
        B ((mem_insert.mp b).resolve_left eb) hit.1)).elim
  · intro a h M _ ma
    have ne : M ≠ Y := fun e => (points a h).2 (e ▸ ma)
    simp [f,ne]
  · intro a ha deg
    exact zero ((full _ (points a ha).1 deg).resolve_right (points a ha).2)
  · intro _ x hx deg
    rcases full x hx deg with z|y
    · exact Or.inl (zero z)
    · exact Or.inr (by simpa [f] using red Y yHp (mem_insert_self _ _) x y)
  · intro a ha hr x hx pair
    have dem : (a,x) ∈ demand F L := mem_filter.mpr
      ⟨mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩,hr,not_covered_of_pair g ha hx pair⟩
    have upper := need_le_one_of_K_eq_zero k0 dem
    by_cases low : r F L a + o F L x ≤ 6
    · omega
    · have hp : x ∈ Pi F L := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,
          a,ha,dem,by unfold need; omega⟩
      have za : (0 : Fin 13) ∈ colsF F L fixed f a := lf0 ▸ red L lh lf a ha
      have pos := card_pos.mpr ⟨0,mem_inter.mpr ⟨za,zero (piCovered x hp)⟩⟩
      unfold need at upper
      omega

end EFL13OneColour
