module
public import EFL13.M33Three.ReciprocalTwoBatchDualFree
public import EFL13.M33Three.ReciprocalTwoBatchSlimSolve
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

variable {Q R S : Family} {T : Line} {a b c : Fin 13}

private def low332Shade (i : Shade) : Fin 13 := ⟨i.val,by have := i.isLt; omega⟩

private theorem realPair332 (q : LL.Space Q)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (ct : c ∈ T)
    {g : Line → Shade} {k i : Shade} {x : Fin 13}
    (hx : SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k x i) :
    ({c,x} : Line) ∈ freshRow Q T c (fan60 Q T c) := by
  have xt := mem_compl.mp hx.1
  have ne : c ≠ x := fun e => xt (e ▸ ct)
  have no : ({c,x} : Line) ≠ T := by intro e; exact xt (by rw [← e]; simp)
  have pq : ({c,x} : Line) ∈ Q := by
    apply (forced_pair q.linear q.complete ne).mpr
    rintro ⟨M,m,cm,xm,ge⟩
    have mt : M ≠ T := fun e => xt (e ▸ xm)
    have fan : M ∈ fan60 Q T c := mem_erase.mpr ⟨mt,mem_filter.mpr
      ⟨mem_filter.mpr ⟨m,le_antisymm (cap _ m) ge⟩,cm⟩⟩
    exact hx.2.1 _ (mem_image_of_mem _ fan) (mem_sdiff.mpr ⟨xm,xt⟩)
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨no,mem_filter.mpr ⟨pq,by simp⟩⟩,?_⟩
  intro m
  have size := (mem_filter.mp (mem_filter.mp (mem_erase.mp m).2).1).2
  rw [card_pair ne] at size
  contradiction

private theorem base332 (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a) (subS : S ⊆ fan60 Q T b)
    (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (k : Shade) (avoid : ∀ L ∈ R ∪ S ∪ fan60 Q T c, g (L \ T) ≠ k)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Set.InjOn (fun L : Line => g (L \ T)) (↑S : Set Line))
    (rc : Rain60 g (row60 Q T c)) :
    ∃ f : Line → Fin 13,
      (∀ z ∈ T, ∀ x i, SlimAt Tᶜ (Outside.away Q T) (row60 Q T z) g k x i →
        ¬ Blocks (retainedTwo Q T a b c R S) f {z,x} (low332Shade i)) ∧
      Proper (retainedTwo Q T a b c R S) f ∧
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
  let f (L : Line) := if L = T then low332Shade k else F L
  have clear (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) : f L ≠ f T := by
    intro clash
    have e : F L = low332Shade k := by simpa [f,ne] using clash
    exact avoid L (touches L m ne hit) (Fin.ext (congrArg (fun u : Fin 13 => u.val) e))
  refine ⟨f,?_,?_,?_⟩
  · intro z zt x i hx
    obtain ⟨xin,_,diff,miss,free⟩ := hx
    rintro ⟨N,n,hit,clash⟩
    by_cases ne : N = T
    · subst N
      have e : low332Shade k = low332Shade i := by simpa [f] using clash
      exact diff (Fin.ext (congrArg (fun u : Fin 13 => u.val) e.symm))
    have same : F N = low332Shade i := by simpa [f,ne] using clash
    have col : g (N \ T) = i := Fin.ext (congrArg (fun u : Fin 13 => u.val) same)
    obtain ⟨p,hp⟩ := hit
    obtain ⟨pn,px⟩ := mem_inter.mp hp
    simp only [mem_insert,mem_singleton] at px
    rcases px with rfl|rfl
    · have sz : N.card = 3 := (mem_filter.mp (old N n ne)).2.resolve_right
        (fun dis => disjoint_left.mp dis pn zt)
      have fan : N ∈ fan60 Q T _ := mem_erase.mpr ⟨ne,mem_filter.mpr
        ⟨mem_filter.mpr ⟨(mem_sdiff.mp n).1,sz⟩,pn⟩⟩
      exact miss (mem_image.mpr ⟨_,mem_image_of_mem _ fan,col⟩)
    exact free _ (projected60 q cap t (old N n ne)).1
      (mem_sdiff.mpr ⟨pn,mem_compl.mp xin⟩) col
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
  simp only [f,F,low332Shade]
  have := k.isLt
  split <;> omega

private theorem add332 {G : Family} {f : Line → Fin 13} {x y : Fin 13} {i j : Shade}
    (pf : Proper G f) (lo : ∀ L ∈ G, (f L).val < 9)
    (different : ({c,x} : Line) ≠ {c,y}) (ij : i ≠ j)
    (left : ¬ Blocks G f {c,x} (low332Shade i)) (right : ¬ Blocks G f {c,y} (low332Shade j)) :
    ∃ u : Line → Fin 13,
      (∀ L, u L = if L ∈ G then f L else if L = {c,x} then low332Shade i else low332Shade j) ∧
      Proper (G ∪ {{c,x},{c,y}}) u ∧
      ∀ L ∈ G ∪ ({{c,x},{c,y}} : Family), (u L).val < 9 := by
  let v (L : Line) := if L = {c,x} then low332Shade i else low332Shade j
  have nei : low332Shade i ≠ low332Shade j := fun e => ij (Fin.ext (congrArg (fun u : Fin 13 => u.val) e))
  have ok : Proper ({{c,x},{c,y}} : Family) v := by
    apply injOK
    intro L l M m e
    change L ∈ ({{c,x},{c,y}} : Family) at l
    change M ∈ ({{c,x},{c,y}} : Family) at m
    simp only [mem_insert,mem_singleton] at l m
    rcases l with rfl|rfl <;> rcases m with rfl|rfl <;>
      simp [v,different.symm,nei,Ne.symm nei] at e ⊢
  refine ⟨_,fun _ => rfl,layOK pf ok ?_,?_⟩
  · intro M m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · simpa [v] using left
    simpa [v,different.symm] using right
  intro L _
  split
  · next l => exact lo _ l
  split
  · exact i.isLt
  exact j.isLt

private theorem twoReal332 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (ct : c ∈ T)
    {g : Line → Shade} {k i j : Shade} {x y : Fin 13} (xy : x ≠ y)
    (hx : SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k x i)
    (hy : SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k y j) :
    ({{c,x},{c,y}} : Family) ⊆ freshRow Q T c (fan60 Q T c) ∧
    ({{c,x},{c,y}} : Family).card = 2 ∧ ({c,x} : Line) ≠ {c,y} := by
  have left := realPair332 q cap ct hx
  have right := realPair332 q cap ct hy
  have diff : ({c,x} : Line) ≠ {c,y} := by
    intro e
    have mem : x ∈ ({c,y} : Line) := by rw [← e]; simp
    have xc : x ≠ c := fun z => mem_compl.mp hx.1 (z.symm ▸ ct)
    simp [xc,xy] at mem
  exact ⟨insert_subset left (singleton_subset_iff.mpr right),card_pair diff,diff⟩

theorem low332 (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a) (subS : S ⊆ fan60 Q T b)
    (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (k : Shade) (avoid : ∀ L ∈ R ∪ S ∪ fan60 Q T c, g (L \ T) ≠ k)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Set.InjOn (fun L : Line => g (L \ T)) (↑S : Set Line))
    (rc : Rain60 g (row60 Q T c))
    {x y : Fin 13} {i j : Shade} (xy : x ≠ y) (ij : i ≠ j)
    (hx : SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k x i)
    (hy : SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k y j) :
    ({{c,x},{c,y}} : Family) ⊆ freshRow Q T c (fan60 Q T c) ∧
    ({{c,x},{c,y}} : Family).card = 2 ∧
    ∃ f : Line → Fin 13, Proper (retainedTwo Q T a b c R S ∪ {{c,x},{c,y}}) f ∧
      ∀ L ∈ retainedTwo Q T a b c R S ∪ ({{c,x},{c,y}} : Family), (f L).val < 9 := by
  have ct : c ∈ T := by simp [eq]
  obtain ⟨u,v,w⟩ := twoReal332 q cap ct xy hx hy
  obtain ⟨f,clear,pf,lo⟩ := base332 q t eq cap sub subS g good k avoid ra rb rc
  obtain ⟨h,_,ok,low⟩ := add332 pf lo w ij (clear c ct x i hx) (clear c ct y j hy)
  exact ⟨u,v,h,ok,low⟩


private theorem keepClear322 {G : Family} {f h : Line → Fin 13}
    {x y u : Fin 13} {i j r : Shade} (bt : b ∈ T) (ct : c ∈ T) (bc : b ≠ c)
    (xn : x ∉ T) (yn : y ∉ T) (un : u ∉ T)
    (different : ({c,x} : Line) ≠ {c,y})
    (hx : (x,i) ≠ (u,r)) (hy : (y,j) ≠ (u,r))
    (rule : ∀ L, h L = if L ∈ G then f L else if L = {c,x} then low332Shade i else low332Shade j)
    (old : ¬ Blocks G f {b,u} (low332Shade r)) :
    ¬ Blocks (G ∪ {{c,x},{c,y}}) h {b,u} (low332Shade r) := by
  have same {z : Fin 13} (zn : z ∉ T) (hit : (({c,z} : Line) ∩ {b,u}).Nonempty) : z = u := by
    obtain ⟨p,hp⟩ := hit
    simp only [mem_inter,mem_insert,mem_singleton] at hp
    rcases hp.1 with h|h <;> rcases hp.2 with m|m
    · exact (bc (m.symm.trans h)).elim
    · exact (un ((h.symm.trans m) ▸ ct)).elim
    · exact (zn ((m.symm.trans h) ▸ bt)).elim
    exact h.symm.trans m
  rintro ⟨L,l,hit,color⟩
  rw [rule] at color
  by_cases mem : L ∈ G
  · exact old ⟨L,mem,hit,by simpa [mem] using color⟩
  rw [ite_eq_right mem] at color
  have two := (mem_union.mp l).resolve_left mem
  simp only [mem_insert,mem_singleton] at two
  rcases two with rfl|rfl
  · rw [ite_eq_left rfl] at color
    exact hx (Prod.ext (same xn hit) (Fin.ext (congrArg (fun v : Fin 13 => v.val) color)))
  rw [ite_eq_right different.symm] at color
  exact hy (Prod.ext (same yn hit) (Fin.ext (congrArg (fun v : Fin 13 => v.val) color)))

theorem low322 (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c}) (bc : b ≠ c)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (k : Shade) (avoid : ∀ L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c, g (L \ T) ≠ k)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c))
    {x y u v : Fin 13} {i j r s : Shade} (xy : x ≠ y) (ij : i ≠ j)
    (hx : SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k x i)
    (hy : SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k y j)
    (uv : u ≠ v) (rs : r ≠ s)
    (hu : SlimAt Tᶜ (Outside.away Q T) (row60 Q T b) g k u r)
    (hv : SlimAt Tᶜ (Outside.away Q T) (row60 Q T b) g k v s)
    (xu : (x,i) ≠ (u,r)) (yu : (y,j) ≠ (u,r)) (xv : (x,i) ≠ (v,s)) (yv : (y,j) ≠ (v,s)) :
    ({{c,x},{c,y}} : Family) ⊆ freshRow Q T c (fan60 Q T c) ∧
    ({{c,x},{c,y}} : Family).card = 2 ∧
    ({{b,u},{b,v}} : Family) ⊆ freshRow Q T b (fan60 Q T b) ∧
    ({{b,u},{b,v}} : Family).card = 2 ∧
    ∃ f : Line → Fin 13,
      Proper (retainedTwo Q T a b c R (fan60 Q T b) ∪ {{c,x},{c,y}} ∪ {{b,u},{b,v}}) f ∧
      ∀ L ∈ retainedTwo Q T a b c R (fan60 Q T b) ∪ ({{c,x},{c,y}} : Family) ∪
        ({{b,u},{b,v}} : Family), (f L).val < 9 := by
  have ct : c ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  obtain ⟨cu,cv,cw⟩ := twoReal332 q cap ct xy hx hy
  obtain ⟨bu,bv,bw⟩ := twoReal332 q cap bt uv hu hv
  have mq {M} (m : M ∈ fan60 Q T b) : M ∈ Q :=
    (mem_filter.mp (mem_filter.mp (mem_erase.mp m).2).1).1
  have ib : Set.InjOn (fun L : Line => g (L \ T)) (↑(fan60 Q T b) : Set Line) := by
    intro L l M m e
    exact same60 q (mq l) (mq m) (fanPair60 q.linear t bt l).ge
      (rb (mem_image_of_mem _ l) (mem_image_of_mem _ m) e)
  obtain ⟨f,clear,pf,lo⟩ := base332 q t eq cap sub (Subset.refl _) g good k avoid ra ib rc
  obtain ⟨h,rule,ok,low⟩ := add332 pf lo cw ij (clear c ct x i hx) (clear c ct y j hy)
  have left := keepClear322 bt ct bc (mem_compl.mp hx.1) (mem_compl.mp hy.1)
    (mem_compl.mp hu.1) cw xu yu rule (clear b bt u r hu)
  have right := keepClear322 bt ct bc (mem_compl.mp hx.1) (mem_compl.mp hy.1)
    (mem_compl.mp hv.1) cw xv yv rule (clear b bt v s hv)
  obtain ⟨p,_,proper,small⟩ := add332 ok low bw rs left right
  exact ⟨cu,cv,bu,bv,p,proper,small⟩


/-- W may be empty for the single short row case. V and W are the low pairs at c and b. -/
theorem closeLow332 {V W : Family} {f h : Line → Fin 13}
    (pf : Proper (retainedTwo Q T a b c R S ∪ V ∪ W) f)
    (lo : ∀ L ∈ retainedTwo Q T a b c R S ∪ V ∪ W, (f L).val < 9)
    (ph : Proper (freshRow Q T a R ∪ (freshRow Q T b S \ W) ∪
      (freshRow Q T c (fan60 Q T c) \ V)) h)
    (hi : ∀ L ∈ freshRow Q T a R ∪ (freshRow Q T b S \ W) ∪
      (freshRow Q T c (fan60 Q T c) \ V), 9 ≤ (h L).val) : Colorable Q := by
  apply layLowHigh pf lo ph hi
  intro L l
  by_cases w : L ∈ W
  · exact mem_union_left _ (mem_union_right _ w)
  by_cases v : L ∈ V
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ v))
  by_cases e : L ∈ freshRow Q T a R ∪ freshRow Q T b S ∪ freshRow Q T c (fan60 Q T c)
  · apply mem_union_right
    rcases mem_union.mp e with m|m
    · rcases mem_union.mp m with u|u
      · exact mem_union_left _ (mem_union_left _ u)
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨u,w⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,v⟩)
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨l,e⟩)))

end EFL13M33Three.QuadNine.Walk10
