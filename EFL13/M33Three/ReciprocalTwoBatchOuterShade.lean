module
public import EFL13.M33Three.ReciprocalTwoBatchRetainedTwo
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q R S : Family} {T : Line} {a b c : Fin 13}

theorem netPairEmpty {M : Line} (m : M ∈ net Tᶜ (away Q T)) (two : M.card = 2) :
    M ∈ net Tᶜ ∅ := by
  rcases mem_union.mp m with h | h
  · have := (mem_filter.mp (mem_filter.mp h).1).2
    omega
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,by simp⟩)

theorem retainedEmptyFree (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a) (subS : S ⊆ fan60 Q T b)
    (g : Line → Shade) (good : Works Tᶜ ∅ g) (one : (away Q T).card = 1)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Set.InjOn (fun L : Line => g (L \ T)) (↑S : Set Line))
    (rc : Rain60 g (row60 Q T c)) :
    ∃ f : Line → Fin 13, Proper (retainedTwo Q T a b c R S) f ∧
      ∀ L ∈ retainedTwo Q T a b c R S, (f L).val < 10 := by
  let G := retainedTwo Q T a b c R S
  let F (L : Line) : Fin 13 := ⟨(g (L \ T)).val,by have := (g (L \ T)).isLt; omega⟩
  have inc (L) (m : L ∈ G) (ne : L ≠ T) :
      (a ∈ L → L ∈ R) ∧ (b ∈ L → L ∈ S) ∧ (c ∈ L → L ∈ fan60 Q T c) := by
    obtain ⟨l,h⟩ := mem_sdiff.mp m
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩ <;> by_contra v
    · exact h (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨l,i⟩⟩,v⟩)))
    · exact h (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨l,i⟩⟩,v⟩)))
    · exact h (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨l,i⟩⟩,v⟩))
  have touches (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) :
      L ∈ R ∪ S ∪ fan60 Q T c := by
    obtain ⟨i,hi⟩ := hit
    obtain ⟨il,it⟩ := mem_inter.mp hi
    simp only [eq,mem_insert,mem_singleton] at it
    obtain ⟨u,v,w⟩ := inc L m ne
    simp only [mem_union]
    rcases it with rfl|rfl|rfl
    · exact Or.inl (Or.inl (u il))
    · exact Or.inl (Or.inr (v il))
    · exact Or.inr (w il)
  have old (L) (m : L ∈ G) (ne : L ≠ T) : L ∈ core Q T := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(mem_sdiff.mp m).1⟩,?_⟩
    by_cases h : Disjoint L T
    · exact Or.inr h
    left
    have sz (z) (l : L ∈ fan60 Q T z) := (mem_filter.mp (mem_filter.mp (mem_erase.mp l).2).1).2
    rcases mem_union.mp (touches L m ne (not_disjoint_iff_nonempty_inter.mp h)) with l|l
    · rcases mem_union.mp l with l|l
      · exact sz a (sub l)
      · exact sz b (subS l)
    exact sz c l
  let f (L : Line) := if (L \ T).card = 2 then F L else (9 : Fin 13)
  have low (L) : (F L).val < 9 := (g (L \ T)).isLt
  have clear (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) : f L ≠ f T := by
    have := (projected60 q cap t (old L m ne)).2
    have := card_pos.mpr hit
    have := card_sdiff_add_card_inter L T
    have := cap _ (mem_sdiff.mp m).1
    have two : (L \ T).card = 2 := by omega
    have diff : F L ≠ 9 := by
      intro h
      have b := low L
      rw [h] at b
      exact (by decide : ¬ (9 : Fin 13).val < 9) b
    simpa [f,two] using diff
  refine ⟨f,?_,?_⟩
  · intro L m P n diff hit
    by_cases l : L = T
    · subst L
      exact (clear P n diff.symm (by rwa [inter_comm])).symm
    by_cases p : P = T
    · subst P
      exact clear L m diff hit
    intro clash
    obtain ⟨w,h⟩ := projected60 q cap t (old L m l)
    have v := (projected60 q cap t (old P n p)).1
    have d : L \ T ≠ P \ T := fun e => diff (same60 q (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 h e)
    have outside {M : Line} (hm : M ∈ net Tᶜ (away Q T)) (nn : M.card ≠ 2) :
        M ∈ away Q T := by
      rcases mem_union.mp hm with o|o
      · exact o
      exact (nn (mem_powersetCard.mp (mem_filter.mp o).1).2).elim
    have both : (L \ T).card = 2 ∧ (P \ T).card = 2 := by
      by_cases u : (L \ T).card = 2
      · refine ⟨u,?_⟩
        by_contra z
        have b := low L
        have j : F L = 9 := by simpa [f,u,z] using clash
        rw [j] at b
        exact (by decide : ¬ (9 : Fin 13).val < 9) b
      by_cases z : (P \ T).card = 2
      · have b := low P
        have j : F P = 9 := by simpa [f,u,z] using clash.symm
        rw [j] at b
        exact ((by decide : ¬ (9 : Fin 13).val < 9) b).elim
      obtain ⟨U,hU⟩ := card_eq_one.mp one
      have hL := outside w u
      have hP := outside v z
      rw [hU,mem_singleton] at hL hP
      exact (d (hL.trans hP.symm)).elim
    have same : F L = F P := by simpa [f,both.1,both.2] using clash
    have u : g (L \ T) = g (P \ T) := Fin.ext (congrArg (fun z : Fin 13 => z.val) same)
    obtain ⟨i,hi⟩ := hit
    obtain ⟨il,ip⟩ := mem_inter.mp hi
    by_cases it : i ∈ T
    · simp only [eq,mem_insert,mem_singleton] at it
      obtain ⟨la,lb,lc⟩ := inc _ m l
      obtain ⟨pa,pb,pc⟩ := inc _ n p
      rcases it with rfl|rfl|rfl
      · exact diff (ra (la il) (pa ip) u)
      · exact diff (rb (lb il) (pb ip) u)
      exact d (rc (mem_image_of_mem _ (lc il)) (mem_image_of_mem _ (pc ip)) u)
    exact good _ (netPairEmpty w both.1) _ (netPairEmpty v both.2) d
       (not_disjoint_iff.mpr ⟨i,mem_sdiff.mpr ⟨il,it⟩,mem_sdiff.mpr ⟨ip,it⟩⟩) u
  intro L _
  have := low L
  simp only [f]
  split
  · omega
  decide

end EFL13M33Three.NineSplit
