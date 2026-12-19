module
public import EFL13.M33Three.ReciprocalTwoBatchNeonHigh
@[expose] public section
namespace EFL13M33Three.NineSplit.Swap444
open EFL13Geometry Finset
set_option maxHeartbeats 4200000
abbrev Pt := Fin 13

private theorem allot (S : Line) (size : S.card = 4) (v : Pt) (R : Pt → Pt → Prop)
    (small : ∀ x, ∃ a b : Pt, ∀ i, R x i → i = a ∨ i = b ∨ (x=v ∧ i=10))
    (cap : ∀ V : Line, V ⊆ S → ∀ i, (∀ x ∈ V, R x i) →
      V.card ≤ 3 ∧ (2 < V.card → i = 9 ∨ i = 10))
    (both : ∀ V : Line, V ⊆ S → V.card = 3 →
      (∀ x ∈ V, R x 9) → (∀ x ∈ V, R x 10) → False) :
    ∃ f : Pt → Pt, Set.InjOn f ↑S ∧ ∀ x ∈ S, 9 ≤ (f x).val ∧ ¬ R x (f x) := by
  classical
  let H : Line := univ.filter (fun u => 9 ≤ u.val)
  have hH : H.card = 4 := by decide +kernel
  let avail := fun i : ↥S => H.filter (fun u => ¬ R i.val u)
  have hall (W : Finset ↥S) : W.card ≤ (W.biUnion avail).card := by
    by_contra! hlt
    let V := W.image Subtype.val
    have sz : V.card = W.card := card_image_of_injective _ Subtype.val_injective
    have sub : V ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    let D := H \ W.biUnion avail
    have hd : 4 < V.card + D.card := by
      have := card_sdiff_add_card_inter H (W.biUnion avail)
      have := card_le_card (inter_subset_right : H ∩ W.biUnion avail ⊆ W.biUnion avail)
      unfold D
      omega
    have stop (u) (hu : u ∈ D) (x) (hx : x ∈ V) : R x u := by
      obtain ⟨i,m,rfl⟩ := mem_image.mp hx
      obtain ⟨hl, hm⟩ := mem_sdiff.mp hu
      exact Classical.byContradiction fun n => hm (mem_biUnion.mpr ⟨i,m,mem_filter.mpr ⟨hl,n⟩⟩)
    have one : 0 < V.card := by omega
    have ds : D.card ≤ 3 := by
      obtain ⟨x,hx⟩ := card_pos.mp one
      obtain ⟨a,b,h⟩ := small x
      have incl : D ⊆ ({a,b,10} : Line) := by
        intro i m
        simp only [mem_insert,mem_singleton]
        have := h i (stop i m x hx)
        tauto
      have := card_le_card incl
      have := card_insert_le a ({b,10} : Line)
      have := card_insert_le b ({10} : Line)
      rw [card_singleton] at this
      omega
    obtain ⟨x,hx,nv⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v} : Line).card < V.card by rw [card_singleton]; omega)
    obtain ⟨a,b,h⟩ := small x
    have incl : D ⊆ ({a,b} : Line) := by
      intro i m
      simp only [mem_singleton] at nv
      simp only [mem_insert,mem_singleton]
      have := h i (stop i m x hx)
      tauto
    have := card_le_card incl
    have := card_insert_le a ({b} : Line)
    rw [card_singleton] at this
    have := card_le_card sub
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < D.card by omega)
    have := (cap V sub i (stop i m)).1
    have three : V.card = 3 := by omega
    have eq : D = ({9,10} : Line) := by
      apply eq_of_subset_of_card_le
      · intro u mu
        simpa only [mem_insert,mem_singleton] using
          (cap V sub u (stop u mu)).2 (by omega)
      · rw [card_pair (by decide : (9:Pt) ≠ 10)]
        omega
    exact both V sub three (stop 9 (by simp [eq])) (stop 10 (by simp [eq]))
  obtain ⟨g, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp hall
  refine ⟨fun i => if h : i ∈ S then g ⟨i,h⟩ else 0, ?_, ?_⟩
  · intro i hi j hj e
    simp only [dite_eq_left (show i ∈ S from hi),dite_eq_left (show j ∈ S from hj)] at e
    exact congrArg Subtype.val (inj e)
  intro i hi
  simp only [dite_eq_left hi]
  obtain ⟨hl,hk⟩ := mem_filter.mp (ok ⟨i,hi⟩)
  exact ⟨(mem_filter.mp hl).2,hk⟩


variable {A B U P : Line} {w v : Pt}

private theorem select (sa : A.card = 4) (sb : B.card = 4) (su : U.card = 2)
    (sp : P.card = 3) (dis : Disjoint U P) (wu : w ∉ U) (wp : w ∉ P) (wv : w ≠ v)
    (ok : w ∈ B → v ∈ P → ¬ P ⊆ B) :
    ∃ p ∈ P, p ≠ v ∧ (w ∈ B → v ∈ B → p ∉ B) ∧
      (v ∈ U → U ⊆ B → w ∈ A → U ⊆ A → p ∉ A) := by
  let D : Line := if w ∈ B ∧ v ∈ B then P ∩ B else P ∩ {v}
  let E : Line := if v ∈ U ∧ U ⊆ B ∧ w ∈ A ∧ U ⊆ A then P ∩ A else ∅
  have tight (S : Line) (cs : S.card = 4) (ws : w ∈ S) (us : U ⊆ S) :
      (P ∩ S).card ≤ 1 := by
    have incl : P ∩ S ⊆ S \ insert w U := by
      intro i hi
      obtain ⟨m,n⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨n,fun h => (mem_insert.mp h).elim
        (fun e => wp (e ▸ m)) (fun e => disjoint_left.mp dis e m)⟩
    have t := card_le_card incl
    rw [card_sdiff_of_subset (insert_subset ws us),card_insert_of_notMem wu,cs,su] at t
    exact t
  have first : D.card ≤ 2 := by
    unfold D
    split
    · next q =>
      have incl : P ∩ B ⊆ B.erase w := fun i m =>
        mem_erase.mpr ⟨fun e => wp (e ▸ (mem_inter.mp m).1),(mem_inter.mp m).2⟩
      by_cases vv : v ∈ P
      · have lt : (P ∩ B).card < P.card := card_lt_card
          ⟨inter_subset_left,fun s => ok q.1 vv (s.trans inter_subset_right)⟩
        omega
      have sub : P ∩ B ⊆ (B.erase w).erase v := fun i m =>
        mem_erase.mpr ⟨fun e => vv (e ▸ (mem_inter.mp m).1),incl m⟩
      have t := card_le_card sub
      rw [card_erase_of_mem (mem_erase.mpr ⟨wv.symm,q.2⟩),card_erase_of_mem q.1,sb] at t
      exact t
    · exact (card_le_card inter_subset_right).trans (by simp)
  have budget : D.card + E.card < P.card := by
    unfold E
    split
    · next q =>
      have t := tight A sa q.2.2.1 q.2.2.2
      have z : D.card ≤ 1 := by
        unfold D
        split
        · next h => exact tight B sb h.1 q.2.1
        exact (card_le_card inter_subset_right).trans (by simp)
      omega
    · rw [card_empty]
      omega
  obtain ⟨p,hp,l⟩ := exists_mem_notMem_of_card_lt_card ((card_union_le D E).trans_lt budget)
  simp only [mem_union,not_or] at l
  have pv : p ≠ v := by
    rintro rfl
    apply l.1
    unfold D
    split
    · next h => exact mem_inter.mpr ⟨hp,h.2⟩
    exact mem_inter.mpr ⟨hp,mem_singleton_self _⟩
  refine ⟨p,hp,pv,?_,?_⟩
  · intro j k y
    apply l.1
    unfold D
    rw [ite_eq_left ⟨j,k⟩]
    exact mem_inter.mpr ⟨hp,y⟩
  intro i j k l' y
  apply l.2
  unfold E
  rw [ite_eq_left ⟨i,j,k,l'⟩]
  exact mem_inter.mpr ⟨hp,y⟩

private def Ban (U M N : Line) (h : Pt → Pt) (x i : Pt) : Prop :=
  (x ∈ U ∧ i=9) ∨ (x ∈ N ∧ i=10) ∨ (x ∈ M ∧ i=h x)

private theorem duo {M N X : Line} (v : Pt) (sa : A.card = 4) (sb : B.card = 4)
    (su : U.card = 2) (dis : Disjoint U M) (h : Pt → Pt) (inj : Set.InjOn h ↑M)
    (hi : ∀ x ∈ M, 11 ≤ (h x).val)
    (extra : ∀ x ∈ N, x ≠ v → x ∉ U ∧ x ∉ M)
    (nx : N ⊆ X) (ax : (A ∩ X).card ≤ 3) (bn : (B ∩ N).card ≤ 2)
    (guard : v ∈ U → U ⊆ B → U ⊆ X) :
    ∃ f g : Pt → Pt, Set.InjOn f ↑A ∧ Set.InjOn g ↑B ∧
      (∀ x ∈ A, 9 ≤ (f x).val ∧ ¬ Ban U M N h x (f x)) ∧
      (∀ x ∈ B, 9 ≤ (g x).val ∧ ¬ Ban U M N h x (g x) ∧ (x ∈ A → g x ≠ f x)) := by
  classical
  have alt (x) : ∃ a : Pt, (x ∈ U → a=9) ∧ (x ∈ M → a=h x) := by
    by_cases u : x ∈ U
    · exact ⟨9,fun _ => rfl,fun m => False.elim (disjoint_left.mp dis u m)⟩
    exact ⟨h x,fun m => False.elim (u m),fun _ => rfl⟩
  have not9 (x) (m : x ∈ M) : (9:Pt) ≠ h x := by
    intro e
    have := hi x m
    rw [← e] at this
    exact (by decide : ¬ 11 ≤ (9:Pt).val) this
  have not10 (x) (m : x ∈ M) : (10:Pt) ≠ h x := by
    intro e
    have := hi x m
    rw [← e] at this
    exact (by decide : ¬ 11 ≤ (10:Pt).val) this
  have spec (Y : Line) (x : Pt) (i : Pt) (b : Ban U M Y h x i) :
      (i=9 → x ∈ U) ∧ (i=10 → x ∈ Y) ∧ (i≠9 → i≠10 → x ∈ M ∧ i=h x) := by
    rcases b with ⟨u,rfl⟩|⟨y,rfl⟩|⟨m,rfl⟩
    · exact ⟨fun _ => u,fun e => False.elim (by contradiction),fun n => False.elim (n rfl)⟩
    · exact ⟨fun e => False.elim (by contradiction),fun _ => y,
        fun _ n => False.elim (n rfl)⟩
    exact ⟨fun e => False.elim (not9 x m e.symm),fun e => False.elim (not10 x m e.symm),
      fun _ _ => ⟨m,rfl⟩⟩
  have other (Y V : Line) (i : Pt) (n : i≠9) (t : i≠10) (b : ∀ x ∈ V, Ban U M Y h x i) :
      V.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨m,e⟩ := (spec _ _ _ (b x hx)).2.2 n t
    obtain ⟨l,d⟩ := (spec _ _ _ (b y hy)).2.2 n t
    exact inj m l (e.symm.trans d)
  obtain ⟨f,fi,ff⟩ := allot A sa v (Ban U M X h) (by
    intro x
    obtain ⟨a,u,m⟩ := alt x
    refine ⟨a,10,?_⟩
    rintro _ (⟨z,rfl⟩|⟨_,rfl⟩|⟨z,rfl⟩)
    · exact .inl (u z).symm
    · exact .inr (.inl rfl)
    exact .inl (m z).symm) (by
    intro V sub i b
    by_cases n : i=9
    · have l := card_le_card (show V ⊆ U from fun x hx => (spec _ _ _ (b x hx)).1 n)
      exact ⟨by omega,fun _ => .inl n⟩
    by_cases t : i=10
    · have l : V ⊆ A ∩ X := fun x hx => mem_inter.mpr ⟨sub hx,(spec _ _ _ (b x hx)).2.1 t⟩
      exact ⟨(card_le_card l).trans ax,fun _ => .inr t⟩
    have := other X V i n t b
    exact ⟨by omega,by omega⟩) (by
    intro V _ s b _
    have := card_le_card (show V ⊆ U from fun x hx => (spec _ _ _ (b x hx)).1 rfl)
    omega)
  let R (x i : Pt) := Ban U M N h x i ∨ (x ∈ A ∧ i=f x)
  have cut (V : Line) (i : Pt) (b : ∀ x ∈ V, R x i) :
      V.card ≤ (V.filter (fun x => Ban U M N h x i)).card + 1 := by
    let W := V.filter (fun x => x ∈ A ∧ i=f x)
    have one : W.card ≤ 1 := card_le_one.mpr fun x m y n => by
      obtain ⟨j,e⟩ := (mem_filter.mp m).2
      obtain ⟨k,d⟩ := (mem_filter.mp n).2
      exact fi j k (e.symm.trans d)
    have sub : V ⊆ V.filter (fun x => Ban U M N h x i) ∪ W := by
      intro x m
      exact (b x m).elim (fun u => mem_union_left _ (mem_filter.mpr ⟨m,u⟩))
        (fun u => mem_union_right _ (mem_filter.mpr ⟨m,u⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) one))
  obtain ⟨g,gi,gg⟩ := allot B sb v R (by
    intro x
    by_cases pr : x ∈ U ∨ x ∈ M
    · obtain ⟨a,u,m⟩ := alt x
      refine ⟨a,f x,?_⟩
      rintro _ ((⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩)|⟨_,rfl⟩)
      · exact .inl (u z).symm
      · by_cases e : x=v
        · exact .inr (.inr ⟨e,rfl⟩)
        obtain ⟨r,s⟩ := extra x z e
        exact False.elim (pr.elim r s)
      · exact .inl (m z).symm
      exact .inr (.inl rfl)
    refine ⟨10,f x,?_⟩
    rintro _ ((⟨z,rfl⟩|⟨_,rfl⟩|⟨z,rfl⟩)|⟨_,rfl⟩)
    · exact False.elim (pr (.inl z))
    · exact .inl rfl
    · exact False.elim (pr (.inr z))
    exact .inr (.inl rfl)) (by
    intro V sub i b
    have := cut V i b
    let W := V.filter (fun x => Ban U M N h x i)
    have bw : ∀ x ∈ W, Ban U M N h x i := fun _ m => (mem_filter.mp m).2
    change V.card ≤ W.card + 1 at this
    by_cases n : i=9
    · have l := card_le_card (show W ⊆ U from fun x hx => (spec _ _ _ (bw x hx)).1 n)
      exact ⟨by omega,fun _ => .inl n⟩
    by_cases t : i=10
    · have l : W ⊆ B ∩ N := fun x hx =>
        mem_inter.mpr ⟨sub (mem_filter.mp hx).1,(spec _ _ _ (bw x hx)).2.1 t⟩
      have := (card_le_card l).trans bn
      exact ⟨by omega,fun _ => .inr t⟩
    have := other N W i n t bw
    exact ⟨by omega,by omega⟩) (by
    intro V sub s b c
    let W := V.filter (fun x => Ban U M N h x 9)
    have l : W ⊆ U := fun _ m => (spec _ _ _ (mem_filter.mp m).2).1 rfl
    have hcut : V.card ≤ W.card + 1 := cut V 9 b
    have eq := eq_of_subset_of_card_le l (by omega)
    have uv : U ⊆ V := eq ▸ (filter_subset _ V : W ⊆ V)
    have h (x) (m : x ∈ U) (n : x ≠ v) : x ∈ A ∧ (10:Pt)=f x :=
      (c x (uv m)).resolve_left fun z => (extra x ((spec _ _ _ z).2.1 rfl) n).1 m
    by_cases vu : v ∈ U
    · obtain ⟨x,m,n⟩ := exists_mem_notMem_of_card_lt_card
        (show ({v} : Line).card < U.card by rw [card_singleton,su]; decide)
      obtain ⟨j,e⟩ := h x m (by simpa using n)
      exact (ff x j).2 (.inr (.inl ⟨guard vu (uv.trans sub) m,e.symm⟩))
    have l1 : U.card ≤ 1 := card_le_one.mpr fun x m y n => by
      obtain ⟨j,e⟩ := h x m (fun r => vu (r ▸ m))
      obtain ⟨k,d⟩ := h y n (fun r => vu (r ▸ n))
      exact fi j k (e.symm.trans d)
    omega)
  refine ⟨f,g,fi,gi,?_,?_⟩
  · intro x m
    refine ⟨(ff x m).1,fun b => (ff x m).2 ?_⟩
    exact b.imp_right fun z => z.imp_left fun i => ⟨nx i.1,i.2⟩
  intro x m
  exact ⟨(gg x m).1,fun b => (gg x m).2 (.inl b),fun j e => (gg x m).2 (.inr ⟨j,e⟩)⟩

def Safe (U P : Line) (w v k : Pt) (h : Pt → Pt) (x i : Pt) :=
  9 ≤ i.val ∧ (x ∈ U → i ≠ 9) ∧ (x ∈ P → i ≠ h x) ∧ (x=w ∨ x=v → i≠k)

def Painted (A B U P : Line) (w v : Pt) :=
  ∃ (f g h : Pt → Pt) (k : Pt),
    Set.InjOn f ↑A ∧ Set.InjOn g ↑B ∧ Set.InjOn h ↑P ∧
    9 ≤ k.val ∧ (v ∈ U → k ≠ 9) ∧ (v ∈ P → k ≠ h v) ∧
    (∀ x ∈ P, 10 ≤ (h x).val) ∧
    (∀ x ∈ A, Safe U P w v k h x (f x)) ∧ (∀ x ∈ B, Safe U P w v k h x (g x)) ∧
    ∀ x ∈ A, x ∈ B → f x ≠ g x

private theorem turn (r : Painted B A U P w v) : Painted A B U P w v := by
  obtain ⟨g,f,h,k,ig,ia,ih,m,j,z,y,gb,fa,t⟩ := r
  exact ⟨f,g,h,k,ia,ig,ih,m,j,z,y,fa,gb,fun x a b => (t x b a).symm⟩

private theorem realize {S N X : Line} (p k : Pt) (sa : A.card = 4) (sb : B.card = 4)
    (ss : S.card = 2) (sp : P.card = 3) (hp : p ∈ P) (dis : Disjoint S (P.erase p))
    (extra : ∀ x ∈ N, x ≠ v → x ∉ S ∧ x ∉ P.erase p)
    (nx : N ⊆ X) (ax : (A ∩ X).card ≤ 3) (bn : (B ∩ N).card ≤ 2)
    (guard : v ∈ S → S ⊆ B → S ⊆ X) (pn : p ∈ N)
    (cover : ∀ x ∈ A ∪ B, x ∈ U → x ∈ S)
    (edge : ∀ x : Pt, x=w ∨ x=v → (k=9 ∧ x ∈ S) ∨ (k=10 ∧ x ∈ N))
    (high : 9 ≤ k.val) (ku : v ∈ U → k≠9) (kv : v ∈ P → k=9 ∨ (k=10 ∧ v≠p)) :
    Painted A B U P w v := by
  have two : (P.erase p).card = 2 := by rw [card_erase_of_mem hp,sp]
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp two
  let h (x : Pt) : Pt := if x=p then 10 else if x=a then 11 else 12
  have ep : h p = 10 := by simp [h]
  have alt (x) (hx : x ∈ P.erase p) : h x = if x=a then 11 else 12 := by
    simp [h,(mem_erase.mp hx).1]
  have hi (x) (hx : x ∈ P.erase p) : 11 ≤ (h x).val := by
    rw [alt x hx]
    split <;> decide
  have inj : Set.InjOn h ↑P := by
    intro x hx y hy e
    change x ∈ P at hx
    change y ∈ P at hy
    by_cases xp : x=p
    · by_cases yp : y=p
      · exact xp.trans yp.symm
      have := hi y (mem_erase.mpr ⟨yp,hy⟩)
      rw [xp,ep] at e
      rw [← e] at this
      exact False.elim ((by decide : ¬ 11 ≤ (10:Pt).val) this)
    by_cases yp : y=p
    · have := hi x (mem_erase.mpr ⟨xp,hx⟩)
      rw [yp,ep] at e
      rw [e] at this
      exact False.elim ((by decide : ¬ 11 ≤ (10:Pt).val) this)
    have X := mem_erase.mpr ⟨xp,hx⟩
    have Y := mem_erase.mpr ⟨yp,hy⟩
    rw [alt x X,alt y Y] at e
    simp only [eq,mem_insert,mem_singleton] at X Y
    by_cases xa : x=a
    · by_cases ya : y=a
      · exact xa.trans ya.symm
      rw [ite_eq_left xa,ite_eq_right ya] at e
      exact False.elim ((by decide : (11 : Pt) ≠ 12) e)
    by_cases ya : y=a
    · rw [ite_eq_right xa,ite_eq_left ya] at e
      exact False.elim ((by decide : (12 : Pt) ≠ 11) e)
    exact (X.resolve_left xa).trans (Y.resolve_left ya).symm
  have he (x) (hx : x ∈ P) : 10 ≤ (h x).val := by
    by_cases e : x=p
    · rw [e,ep]; decide
    have := hi x (mem_erase.mpr ⟨e,hx⟩)
    omega
  obtain ⟨f,g,fi,gi,fa,gb⟩ := duo v sa sb ss dis h (inj.mono (by
    intro x hx; exact (mem_erase.mp hx).2)) hi extra nx ax bn guard
  have safe (x) (m : x ∈ A ∪ B) (i : Pt) (l : 9 ≤ i.val) (n : ¬ Ban S (P.erase p) N h x i) :
      Safe U P w v k h x i := by
    refine ⟨l,fun z e => n (.inl ⟨cover x m z,e⟩),?_,?_⟩
    · intro z e
      by_cases xp : x=p
      · exact n (.inr (.inl ⟨by rw [xp]; exact pn,by rw [e,xp,ep]⟩))
      exact n (.inr (.inr ⟨mem_erase.mpr ⟨xp,z⟩,e⟩))
    intro z e
    rcases edge x z with ⟨j,r⟩|⟨j,r⟩
    · exact n (.inl ⟨r,e.trans j⟩)
    exact n (.inr (.inl ⟨r,e.trans j⟩))
  refine ⟨f,g,h,k,fi,gi,inj,high,ku,?_,he,?_,?_,?_⟩
  · intro m
    rcases kv m with l|⟨l,n⟩
    · have := he v m
      intro e
      rw [← e,l] at this
      exact (by decide : ¬ 10 ≤ (9:Pt).val) this
    have := hi v (mem_erase.mpr ⟨n,m⟩)
    intro e
    rw [← e,l] at this
    exact (by decide : ¬ 11 ≤ (10:Pt).val) this
  · exact fun x m => safe x (mem_union_left _ m) _ (fa x m).1 (fa x m).2
  · exact fun x m => safe x (mem_union_right _ m) _ (gb x m).1 (gb x m).2.1
  exact fun x j l => ((gb x l).2.2 j).symm

private theorem regular (sa : A.card = 4) (sb : B.card = 4) (su : U.card = 2)
    (sp : P.card = 3) (dis : Disjoint U P) (wu : w ∉ U) (wp : w ∉ P) (wv : w ≠ v)
    (ok : w ∈ B → v ∈ P → ¬ P ⊆ B) : Painted A B U P w v := by
  obtain ⟨p,hp,pv,bp,ap⟩ := select sa sb su sp dis wu wp wv ok
  let N : Line := {w,v,p}
  let X : Line := if v ∈ U ∧ U ⊆ B then insert w (insert p U) else N
  have pn : p ∈ N := by simp [N]
  have wn : w ∈ N := by simp [N]
  have vn : v ∈ N := by simp [N]
  have sn : N.card ≤ 3 := by
    have := card_insert_le w ({v,p} : Line)
    have := card_insert_le v ({p} : Line)
    rw [card_singleton] at this
    unfold N
    omega
  have bn : (B ∩ N).card ≤ 2 := by
    by_contra! h
    have sub : N ⊆ B := by
      have eq := eq_of_subset_of_card_le (inter_subset_right : B ∩ N ⊆ N) (by omega)
      exact eq ▸ (inter_subset_left : B ∩ N ⊆ B)
    exact bp (sub wn) (sub vn) (sub pn)
  have nx : N ⊆ X := by
    unfold X
    split
    · next q =>
      unfold N
      exact insert_subset (mem_insert_self _ _)
        (insert_subset (mem_insert_of_mem (mem_insert_of_mem q.1))
          (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _))))
    exact Subset.refl _
  have ax : (A ∩ X).card ≤ 3 := by
    unfold X
    split
    · next q =>
      let Z := insert w (insert p U)
      have cap : Z.card ≤ 4 := by
        have := card_insert_le w (insert p U)
        have := card_insert_le p U
        unfold Z
        omega
      change (A ∩ Z).card ≤ 3
      by_contra! n
      have eq := eq_of_subset_of_card_le (inter_subset_right : A ∩ Z ⊆ Z) (by omega)
      have sub : Z ⊆ A := eq ▸ (inter_subset_left : A ∩ Z ⊆ A)
      exact ap q.1 q.2 (sub (mem_insert_self _ _))
        (fun _ m => sub (mem_insert_of_mem (mem_insert_of_mem m)))
        (sub (mem_insert_of_mem (mem_insert_self _ _)))
    exact (card_le_card inter_subset_right).trans sn
  refine realize (S:=U) p 10 sa sb su sp hp (dis.mono_right (erase_subset _ _))
    ?_ nx ax bn ?_ pn (fun _ _ m => m) ?_ (by decide) (fun _ => by decide)
    (fun _ => .inr ⟨rfl,pv.symm⟩)
  · intro x m ne
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨wu,fun h => wp (mem_erase.mp h).2⟩
    · exact False.elim (ne rfl)
    exact ⟨disjoint_right.mp dis hp,notMem_erase _ _⟩
  · intro m n
    unfold X
    rw [ite_eq_left ⟨m,n⟩]
    exact fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  rintro _ (rfl|rfl)
  · exact .inr ⟨rfl,wn⟩
  exact .inr ⟨rfl,vn⟩

theorem high (sa : A.card = 4) (sb : B.card = 4) (su : U.card = 2)
    (sp : P.card = 3) (dis : Disjoint U P) (wu : w ∉ U) (wp : w ∉ P) (wv : w ≠ v) :
    Painted A B U P w v := by
  by_cases b : w ∈ B → v ∈ P → ¬ P ⊆ B
  · exact regular sa sb su sp dis wu wp wv b
  by_cases a : w ∈ A → v ∈ P → ¬ P ⊆ A
  · exact turn (regular sb sa su sp dis wu wp wv a)
  push Not at a b
  obtain ⟨wa,vp,pa⟩ := a
  obtain ⟨wb,_,pb⟩ := b
  have c : (insert w P).card = 4 := by rw [card_insert_of_notMem wp,sp]
  have ea := eq_of_subset_of_card_le (insert_subset wa pa) (by omega)
  have eb := eq_of_subset_of_card_le (insert_subset wb pb) (by omega)
  have mc : (A ∩ ({w,v} : Line)).card ≤ 3 := by
    have := card_le_card (inter_subset_right : A ∩ ({w,v} : Line) ⊆ _)
    rw [card_pair wv] at this
    omega
  refine realize (S:={w,v}) (N:={v}) v 9 sa sb (card_pair wv) sp vp ?_ ?_ ?_ mc ?_
    (fun _ _ => Subset.refl _) (mem_singleton_self _) ?_ ?_ (by decide)
    (fun m => False.elim (disjoint_left.mp dis m vp)) (fun _ => .inl rfl)
  · apply disjoint_left.mpr
    intro x h m
    rcases mem_insert.mp h with e|e
    · exact wp (e ▸ (mem_erase.mp m).2)
    exact (mem_erase.mp m).1 (mem_singleton.mp e)
  · exact fun _ m n => False.elim (n (mem_singleton.mp m))
  · exact singleton_subset_iff.mpr (by simp)
  · exact (card_le_card inter_subset_right).trans (by simp)
  · intro x m u
    rw [← ea,← eb,union_idempotent] at m
    rcases mem_insert.mp m with e|e
    · exact False.elim (wu (e ▸ u))
    exact False.elim (disjoint_left.mp dis u e)
  intro x r
  exact .inl ⟨rfl,by simpa using r⟩

end EFL13M33Three.NineSplit.Swap444
