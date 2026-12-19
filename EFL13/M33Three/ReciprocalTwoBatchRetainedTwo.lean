module
public import EFL13.M33Three.ReciprocalReserveFree
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q R S : Family} {T : Line} {a b c : Fin 13}

def retainedTwo (Q : Family) (T : Line) (a b c : Fin 13) (R S : Family) :=
  Q \ (freshRow Q T a R ∪ freshRow Q T b S ∪ freshRow Q T c (fan60 Q T c))

theorem retainedTwoFree (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a) (subS : S ⊆ fan60 Q T b)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (available : ∃ k : Fin 13, k.val < 9 ∧ ∀ L ∈ R ∪ S ∪ fan60 Q T c,
      (g (L \ T)).val ≠ k.val)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Set.InjOn (fun L : Line => g (L \ T)) (↑S : Set Line))
    (rc : Rain60 g (row60 Q T c)) :
    ∃ f : Line → Fin 13, Proper (retainedTwo Q T a b c R S) f ∧
      ∀ L ∈ retainedTwo Q T a b c R S, (f L).val < 9 := by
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
  obtain ⟨k,small,free⟩ := available
  have avoid (L) (m : L ∈ R ∪ S ∪ fan60 Q T c) : F L ≠ k :=
    fun e => free L m (congrArg Fin.val e)
  let f (L : Line) := if L = T then k else F L
  have clear (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) : f L ≠ f T := by
    simpa [f,ne] using avoid _ (touches L m ne hit)
  refine ⟨f,?_,?_⟩
  · intro L m P n diff hit
    by_cases l : L = T
    · subst L
      exact (clear P n diff.symm (by rwa [inter_comm])).symm
    by_cases p : P = T
    · subst P
      exact clear L m diff hit
    intro clash
    have same : F L = F P := by simpa [f,l,p] using clash
    have u : g (L \ T) = g (P \ T) := Fin.ext (congrArg (fun z : Fin 13 => z.val) same)
    obtain ⟨w,h⟩ := projected60 q cap t (old L m l)
    have v := (projected60 q cap t (old P n p)).1
    have d : L \ T ≠ P \ T := fun e => diff (same60 q (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 h e)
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
    exact good _ w _ v d (not_disjoint_iff.mpr ⟨i,mem_sdiff.mpr ⟨il,it⟩,mem_sdiff.mpr ⟨ip,it⟩⟩) u
  intro L _
  have := (g (L \ T)).isLt
  simp only [f,F]
  split <;> omega

end EFL13M33Three.NineSplit
