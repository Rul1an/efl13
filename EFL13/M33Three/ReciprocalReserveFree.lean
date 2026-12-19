module
public import EFL13.M33Three.ReciprocalReserveSolve
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C R G : Family} {T M N : Line} {a b c x y : Fin 13}

theorem retainedFree (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (available : ∃ k : Fin 13, k.val < 9 ∧ ∀ L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c,
      (g (L \ T)).val ≠ k.val)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c)) :
    ∃ f : Line → Fin 13, Proper (retained Q T a b c R) f ∧
      ∀ L ∈ retained Q T a b c R, (f L).val < 9 := by
  let G := retained Q T a b c R
  let F (L : Line) : Fin 13 := ⟨(g (L \ T)).val,by have := (g (L \ T)).isLt; omega⟩
  have inc (L) (m : L ∈ G) (ne : L ≠ T) :
      (a ∈ L → L ∈ R) ∧ (b ∈ L → L ∈ fan60 Q T b) ∧ (c ∈ L → L ∈ fan60 Q T c) := by
    obtain ⟨l,h⟩ := mem_sdiff.mp m
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩ <;> by_contra v
    · exact h (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨l,i⟩⟩,v⟩)))
    · exact h (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨l,i⟩⟩,v⟩)))
    · exact h (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨l,i⟩⟩,v⟩))
  have touches (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) :
      L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c := by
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
      · exact sz b l
    exact sz c l
  obtain ⟨k,small,free⟩ := available
  have avoid (L) (m : L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c) : F L ≠ k :=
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
      · exact d (rb (mem_image_of_mem _ (lb il)) (mem_image_of_mem _ (pb ip)) u)
      exact d (rc (mem_image_of_mem _ (lc il)) (mem_image_of_mem _ (pc ip)) u)
    exact good _ w _ v d (not_disjoint_iff.mpr ⟨i,mem_sdiff.mpr ⟨il,it⟩,mem_sdiff.mpr ⟨ip,it⟩⟩) u
  intro L _
  have := (g (L \ T)).isLt
  simp only [f,F]
  split <;> omega
theorem reserveFree (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (da : 7 ≤ degree Q a + R.card) (db : 4 ≤ degree Q b) (dc : 4 ≤ degree Q c)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (available : ∃ k : Fin 13, k.val < 9 ∧ ∀ L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c,
      (g (L \ T)).val ≠ k.val)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c)) : Colorable Q := by
  obtain ⟨f,pf,lo⟩ := retainedFree q t eq cap sub g good available ra rb rc
  have at' : a ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  have sa := reserveBound q t cap at' sub da
  have sb := fullReserveBound q t cap bt db
  have sc := fullReserveBound q t cap ct dc
  obtain ⟨h,ph,hi⟩ := joinThree q.linear ab ac bc
    (fun _ m => (reserveInfo q t at' bt ab m).1)
    (fun _ m => (reserveInfo q t bt at' ab.symm m).1)
    (fun _ m => (reserveInfo q t ct at' ac.symm m).1)
    (fun L l => ⟨(reserveInfo q t at' bt ab l).2.1,(reserveInfo q t at' bt ab l).2.2,
      (reserveInfo q t at' ct ac l).2.2,cap L (reserveInfo q t at' bt ab l).1⟩)
    (fun _ l => ⟨(reserveInfo q t bt at' ab.symm l).2.1,(reserveInfo q t bt at' ab.symm l).2.2,
      (reserveInfo q t bt ct bc l).2.2,reservePair q cap l⟩)
    (fun _ l => ⟨(reserveInfo q t ct at' ac.symm l).2.1,(reserveInfo q t ct at' ac.symm l).2.2,
      (reserveInfo q t ct bt bc.symm l).2.2,reservePair q cap l⟩) sa sb sc
  exact layLowHigh pf lo ph hi (by
    intro L l
    apply mem_union.mpr
    exact or_iff_not_imp_left.mpr (fun z => by
      by_contra v
      exact z (mem_sdiff.mpr ⟨l,v⟩)))


end EFL13M33Three.NineSplit
