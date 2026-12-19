module
public import EFL13.M33Three.ReciprocalTwoBatchTwinSolve
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

def SlimAt (Y : Line) (D C : Family) (g : Line → Shade) (t : Shade) (x : Fin 13)
    (i : Shade) : Prop :=
  x ∈ Y ∧ (∀ M ∈ C, x ∉ M) ∧ i ≠ t ∧ i ∉ C.image g ∧
  ∀ M ∈ net Y D, x ∈ M → g M ≠ i

def SlimFree (Y : Line) (D C : Family) (g : Line → Shade) : Prop :=
  ∀ t : Shade, t ∉ C.image g → ∃ x y i j, x ≠ y ∧ i ≠ j ∧
    SlimAt Y D C g t x i ∧ SlimAt Y D C g t y j

variable {Q R : Family} {T : Line} {a b c : Fin 13}

private def lowSlim (i : Shade) : Fin 13 := ⟨i.val,by have := i.isLt; omega⟩

private theorem slimPair (q : LL.Space Q)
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

private theorem slimCore (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (bound : R.card + degree Q b + degree Q c ≤ 10)
    (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c)) :
    ∃ (k : Shade) (f : Line → Fin 13), k ∉ (row60 Q T c).image g ∧
      (∀ x i, SlimAt Tᶜ (Outside.away Q T) (row60 Q T c) g k x i →
        ¬ Blocks (retained Q T a b c R) f {c,x} (lowSlim i)) ∧
      Proper (retained Q T a b c R) f ∧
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
  obtain ⟨k,small,avoid⟩ := avoid8 (R ∪ fan60 Q T b) (fan60 Q T c) F (by
    have := fanCount t (show b ∈ T by simp [eq])
    have := fanCount t (show c ∈ T by simp [eq])
    have := card_union_le R (fan60 Q T b)
    omega)
  let f (L : Line) := if L = T then k else F L
  have clear (L) (m : L ∈ G) (ne : L ≠ T) (hit : (L ∩ T).Nonempty) : f L ≠ f T := by
    simpa [f,ne] using avoid _ (touches L m ne hit)
  let z : Shade := ⟨k.val,small⟩
  have absent : z ∉ (row60 Q T c).image g := by
    intro m
    obtain ⟨N,n,e⟩ := mem_image.mp m
    obtain ⟨M,r,rfl⟩ := mem_image.mp n
    exact avoid M (mem_union_right _ r) (Fin.ext (congrArg (fun u : Shade => u.val) e))
  refine ⟨z,f,absent,?_,?_,?_⟩
  · intro x i hx
    obtain ⟨xin,_,diff,miss,free⟩ := hx
    rintro ⟨N,n,hit,clash⟩
    by_cases ne : N = T
    · subst N
      have e : k = lowSlim i := by simpa [f] using clash
      exact diff (Fin.ext (congrArg (fun u : Fin 13 => u.val) e.symm))
    have same : F N = lowSlim i := by simpa [f,ne] using clash
    have col : g (N \ T) = i := Fin.ext (congrArg (fun u : Fin 13 => u.val) same)
    obtain ⟨p,hp⟩ := hit
    obtain ⟨pn,px⟩ := mem_inter.mp hp
    simp only [mem_insert,mem_singleton] at px
    rcases px with rfl|rfl
    · exact miss (mem_image.mpr ⟨_,mem_image_of_mem _ ((inc N n ne).2.2 pn),col⟩)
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
      · exact d (rb (mem_image_of_mem _ (lb il)) (mem_image_of_mem _ (pb ip)) u)
      exact d (rc (mem_image_of_mem _ (lc il)) (mem_image_of_mem _ (pc ip)) u)
    exact good _ w _ v d (not_disjoint_iff.mpr ⟨i,mem_sdiff.mpr ⟨il,it⟩,mem_sdiff.mpr ⟨ip,it⟩⟩) u
  intro L _
  have := (g (L \ T)).isLt
  simp only [f,F]
  split <;> omega

private theorem slimTwo {G : Family} {f : Line → Fin 13} {x y : Fin 13} {i j : Shade}
    (pf : Proper G f) (lo : ∀ L ∈ G, (f L).val < 9)
    (different : ({c,x} : Line) ≠ {c,y}) (ij : i ≠ j)
    (left : ¬ Blocks G f {c,x} (lowSlim i)) (right : ¬ Blocks G f {c,y} (lowSlim j)) :
    ∃ u : Line → Fin 13, Proper (G ∪ {{c,x},{c,y}}) u ∧
      ∀ L ∈ G ∪ ({{c,x},{c,y}} : Family), (u L).val < 9 := by
  let v (L : Line) := if L = {c,x} then lowSlim i else lowSlim j
  have nei : lowSlim i ≠ lowSlim j := fun e => ij (Fin.ext (congrArg (fun u : Fin 13 => u.val) e))
  have ok : Proper ({{c,x},{c,y}} : Family) v := by
    apply injOK
    intro L l M m e
    change L ∈ ({{c,x},{c,y}} : Family) at l
    change M ∈ ({{c,x},{c,y}} : Family) at m
    simp only [mem_insert,mem_singleton] at l m
    rcases l with rfl|rfl <;> rcases m with rfl|rfl <;>
      simp [v,different.symm,nei,Ne.symm nei] at e ⊢
  refine ⟨_,layOK pf ok ?_,?_⟩
  · intro M m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · simpa [v] using left
    simpa [v,different.symm] using right
  intro L _
  unfold lay
  split
  · next l => exact lo _ l
  unfold v
  split
  · exact i.isLt
  exact j.isLt

theorem slimSolve (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 5 ∨ degree Q a = 6) (db : degree Q b = 5 ∨ degree Q b = 6)
    (dc : degree Q c = 3) (g : Line → Shade) (good : Works Tᶜ (Outside.away Q T) g)
    (ra : varied44 g (row60 Q T a)) (rb : Rain60 g (row60 Q T b))
    (rc : Rain60 g (row60 Q T c)) (extra : SlimFree Tᶜ (Outside.away Q T) (row60 Q T c) g) :
    Colorable Q := by
  have at' : a ∈ T := by simp [h.shape]
  have bt : b ∈ T := by simp [h.shape]
  have ct : c ∈ T := by simp [h.shape]
  obtain ⟨U,subU,u2,inj⟩ := retainPair44 ra
  obtain ⟨R,subR,sz⟩ := exists_subset_card_eq (show 7 - degree Q a ≤ U.card by omega)
  have sub := subR.trans subU
  have bound : R.card + degree Q b + degree Q c ≤ 10 := by
    have := h.sorted.2
    omega
  obtain ⟨t,f,miss,free,pf,lo⟩ := slimCore q h.mem h.shape cap sub bound g good
    (fun _ l _ m => inj (subR l) (subR m)) rb rc
  obtain ⟨x,y,i,j,xy,ij,hx,hy⟩ := extra t miss
  have left := slimPair q cap ct hx
  have right := slimPair q cap ct hy
  have diff : ({c,x} : Line) ≠ {c,y} := by
    intro e
    have mem : x ∈ ({c,y} : Line) := by rw [← e]; simp
    have xc : x ≠ c := fun z => mem_compl.mp hx.1 (z.symm ▸ ct)
    simp [xc,xy] at mem
  obtain ⟨u,pu,low⟩ := slimTwo pf lo diff ij (free x i hx) (free y j hy)
  let V : Family := {{c,x},{c,y}}
  let W := freshRow Q T c (fan60 Q T c)
  have incl : V ⊆ W := insert_subset left (singleton_subset_iff.mpr right)
  have sa := reserveBound q h.mem cap at' sub (by omega)
  have sb := fullReserveBound q h.mem cap bt (by omega)
  have sc : (W \ V).card ≤ 4 := by
    have wc : W.card ≤ 6 := leftCount q h.mem cap ct (Subset.refl _) (by
      have := fanCount h.mem ct
      omega)
    have vc : V.card = 2 := card_pair diff
    rw [card_sdiff_of_subset incl,vc]
    omega
  obtain ⟨z,pz,hi⟩ := joinThree q.linear h.ab h.ac h.bc
    (fun _ m => (reserveInfo q h.mem at' bt h.ab m).1)
    (fun _ m => (reserveInfo q h.mem bt at' h.ab.symm m).1)
    (fun _ m => (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp m).1).1)
    (fun L l => ⟨(reserveInfo q h.mem at' bt h.ab l).2.1,(reserveInfo q h.mem at' bt h.ab l).2.2,
      (reserveInfo q h.mem at' ct h.ac l).2.2,cap L (reserveInfo q h.mem at' bt h.ab l).1⟩)
    (fun _ l => ⟨(reserveInfo q h.mem bt at' h.ab.symm l).2.1,(reserveInfo q h.mem bt at' h.ab.symm l).2.2,
      (reserveInfo q h.mem bt ct h.bc l).2.2,reservePair q cap l⟩)
    (fun _ l => ⟨(reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.1,
      (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.2,
      (reserveInfo q h.mem ct bt h.bc.symm (mem_sdiff.mp l).1).2.2,
      reservePair q cap (mem_sdiff.mp l).1⟩) sa sb sc
  apply layLowHigh pu low pz hi
  intro L l
  apply mem_union.mpr
  by_cases v : L ∈ V
  · exact Or.inl (mem_union_right _ v)
  apply or_iff_not_imp_right.mpr
  intro ne
  refine mem_union_left _ (mem_sdiff.mpr ⟨l,?_⟩)
  intro m
  rcases mem_union.mp m with r | r
  · exact ne (mem_union_left _ r)
  exact ne (mem_union_right _ (mem_sdiff.mpr ⟨r,v⟩))

end EFL13M33Three.QuadNine.Walk10
