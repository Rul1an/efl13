module
public import EFL13.Rainbow8.LightBridge
public import EFL13.Rainbow8.LightGeometry
public import EFL13.Rank5Local.K8RealGeometry

@[expose] public section
namespace EFL13M33Three.FiveFree
open Finset EFLOuter8 EFLRainbow8 EFL13Completion
def Spare (Q : EFL13Geometry.Family) (L : LL.Line) : Prop :=
  ∃ c : ↥Q → Fin 13, (∀ A, c A = 12 → A.val = L) ∧
    ∀ A B, A ≠ B → (∃ x, x ∈ A.val ∧ x ∈ B.val) → c A ≠ c B

private theorem apart12 : (∀ s j, encodeShade s ≠ band j) ∧ (∀ s, encodeShade s ≠ 12) ∧
    (∀ j, band j ≠ 12) ∧ Function.Injective encodeShade ∧ Function.Injective band := by decide +kernel

theorem mixFree (k : Nat → Fin 6) (f : Nat → Shade) (c : Fin 5 × Fin 8 → Fin 13)
    (core : CoreOK k f)
    (noBase : ∀ e ∈ crossings k, c e ≠ 12)
    (different : ∀ e ∈ crossings k, ∀ m ∈ edges,
      (∃ z, z ∈ lifted m (k m) ∧ z ∈ cross e.1 e.2) → encodeShade (f m) ≠ c e)
    (bip : ∀ e ∈ crossings k, ∀ d ∈ crossings k, e ≠ d → (e.1=d.1 ∨ e.2=d.2) → c e ≠ c d) :
    Spare (keyFamily edges k) EFLOuter8.base := by
  classical
  let code : Shape → Fin 13
    | .base => 12
    | .ext m => encodeShade (f m)
    | .link a x => c (a,x)
  have pick (M : ↥(keyFamily edges k)) : ∃ t, present k t ∧ line k t = M.val := by
    rcases (raw_cases edges (by decide +kernel) k M.val).mp M.property with h | ⟨m,hm,h⟩ | ⟨a,x,ok,h⟩
    · exact ⟨.base,True.intro,h.symm⟩
    · exact ⟨.ext m,hm,h.symm⟩
    · exact ⟨.link a x,mem_filter.mpr ⟨mem_univ _,ok⟩,h.symm⟩
  choose t member project using pick
  refine ⟨fun M => code (t M),?_,?_⟩
  · intro M eq
    have v := project M
    have ht := member M
    change code (t M) = 12 at eq
    generalize t M = r at v ht eq
    cases r with
    | base => exact v.symm
    | ext m => exact (apart12.2.1 (f m) eq).elim
    | link a x => exact (noBase _ ht eq).elim
  intro M N diff meets
  have ne : line k (t M) ≠ line k (t N) := fun h => diff (Subtype.ext ((project M).symm.trans (h.trans (project N))))
  rw [← project M,← project N] at meets
  have hm := member M
  have hn := member N
  change code (t M) ≠ code (t N)
  generalize t M = s at *
  generalize t N = v at *
  cases s <;> cases v
  · exact (ne rfl).elim
  · exact (apart12.2.1 _).symm
  · exact (noBase _ hn).symm
  · exact apart12.2.1 _
  · exact apart12.2.2.2.1.ne (core _ hm _ hn (fun h => ne (h ▸ rfl)) meets)
  · exact different _ hn _ hm meets
  · exact noBase _ hm
  · obtain ⟨z,za,zb⟩ := meets
    exact (different _ hm _ hn ⟨z,zb,za⟩).symm
  · rename_i a x b y
    have meet : ∀ a x b y, (∃ z, z ∈ cross a x ∧ z ∈ cross b y) → a=b ∨ x=y := by decide +kernel
    apply bip _ hm _ hn _ (meet a x b y meets)
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ne rfl

theorem heavyFree (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (heavy : ∀ i, 2 ≤ (assigned k i).card) : Spare (keyFamily edges k) EFLOuter8.base := by
  classical
  have good (i) (a) (ha : a ∈ assigned k i) (b) (hb : b ∈ assigned k i) : EFLRainbow8.compatible a b = true := by
    obtain ⟨aa,ka⟩ := mem_filter.mp ha
    obtain ⟨bb,kb⟩ := mem_filter.mp hb
    by_cases eq : a=b
    · simp [eq,EFLRainbow8.compatible]
    · have hzero : k a ≠ 0 := ka ▸ (by decide +kernel : ∀ j, digit j ≠ 0) i
      simp [EFLRainbow8.compatible,incident,legal a (List.mem_toFinset.mp aa) b (List.mem_toFinset.mp bb) eq hzero (ka.trans kb.symm)]
  obtain ⟨f,proper,rain⟩ := five (assigned k) (fun _ _ h => List.mem_toFinset.mp (mem_filter.mp h).1) good
  choose miss absent using miss_exists f
  obtain ⟨choice,free,inj⟩ := repair_points k f proper (uncovered k) (fewer_than_four k heavy) miss (fun x _ => absent x)
  obtain ⟨b,_,bip⟩ := BKW.list_edge_colouring (rest k choice) (fun _ => (univ : Finset (Fin 4)))
    (by simpa using fun e (_ : e ∈ rest k choice) => residual_degree k choice legal heavy e)
  let c (e : Fin 5 × Fin 8) := if repair k choice e then encodeShade (miss e.2) else band (b e)
  have noBase (e) : c e ≠ 12 := by
    unfold c
    split
    · exact (by decide +kernel : ∀ s, encodeShade s ≠ 12) _
    · exact (by decide +kernel : ∀ j, band j ≠ 12) _
  have bands : ∀ s j, encodeShade s ≠ band j := by decide +kernel
  have emb : Function.Injective encodeShade := by decide +kernel
  have embB : Function.Injective band := by decide +kernel
  apply mixFree k f c (core_ok k f proper rain) (fun e _ => noBase e)
  · intro e _ m hm
    rintro ⟨z,zm,zx⟩
    by_cases rep : repair k choice e
    · simp only [c,ite_eq_left rep]
      apply emb.ne
      intro same
      have coloured : m ∈ classEdges f (miss e.2) := mem_filter.mpr ⟨List.mem_toFinset.mpr hm,same⟩
      rcases mem_insert.mp zx with ea | eb
      · have key : k m = digit e.1 := Fin.ext ((hit_anchor ..).mp (ea ▸ zm))
        exact free _ rep.1 (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨m,coloured,key.trans (congrArg digit rep.2.symm)⟩⟩)
      · have atx : e.2 ∈ vertices m := mem_filter.mpr ⟨mem_univ _,(hit_ext ..).mp ((mem_singleton.mp eb) ▸ zm)⟩
        exact (mem_sdiff.mp (absent e.2)).2 (mem_biUnion.mpr ⟨m,coloured,atx⟩)
    · simpa only [c,ite_eq_right rep] using bands (f m) (b e)
  · intro e he d hd ne touch
    by_cases x : repair k choice e <;> by_cases y : repair k choice d
    · simp only [c,ite_eq_left x,ite_eq_left y]
      apply emb.ne
      intro h
      have eq : e.2=d.2 := touch.elim (fun a => inj e.2 x.1 d.2 y.1 h (x.2.trans (a.trans y.2.symm))) id
      exact ne (Prod.ext (x.2.symm.trans ((congrArg choice eq).trans y.2)) eq)
    · simpa only [c,ite_eq_left x,ite_eq_right y] using bands (miss e.2) (b d)
    · simpa only [c,ite_eq_right x,ite_eq_left y] using (bands (miss d.2) (b e)).symm
    · simp only [c,ite_eq_right x,ite_eq_right y]
      exact embB.ne (bip e (mem_filter.mpr ⟨he,x⟩) d (mem_filter.mpr ⟨hd,y⟩) ne touch)

open EFLK8Light
private theorem twoEnds : ∀ m ∈ edges, (vertices m).card = 2 := by decide +kernel
private theorem six : ∀ m ∈ edges, (univ.filter fun x : Fin 8 => x ∉ vertices m).card = 6 := by
  decide +kernel
private theorem four_allowed : ∀ a ∈ edges, ∀ b ∈ edges, a &&& b = 0 →
    ((univ : Finset (Fin 8)).filter (fun x => x ∉ vertices a ∧ x ∉ vertices b)).card ≤ 4 := by
  decide +kernel

private theorem free_of (k : Nat → Fin 6) {a x} (ok : (a,x) ∈ crossings k)
    {m} (hm : m ∈ edges) (key : k m = digit a) : x ∉ vertices m := by
  intro hx
  have n := (mem_filter.mp ok).2
  change (!edges.any fun n => (k n).val == a.val+1 && n.testBit x.val) = true at n
  have on : edges.any (fun n => (k n).val == a.val+1 && n.testBit x.val) = true :=
    List.any_eq_true.mpr ⟨m,hm,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (congrArg Fin.val key),(mem_filter.mp hx).2⟩⟩
  simp [on] at n

/-- Final step: once some anchor–point pairs `R` carry the missing outer colour of their
point, BKW with four bands colours the rest whenever its maximum degree is at most four. -/
theorem finishFree (k : Nat → Fin 6) (f : Nat → Shade)
    (proper : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b)
    (rain : ∀ i, ∀ a ∈ assigned k i, ∀ b ∈ assigned k i, a ≠ b → f a ≠ f b)
    (miss : Fin 8 → Shade) (absent : ∀ x, x ∈ missingAt f (miss x))
    (R : Finset (Fin 5 × Fin 8))
    (unblocked : ∀ e ∈ R, e.1 ∉ blockedAnchors k f (miss e.2))
    (sep : ∀ e ∈ R, ∀ d ∈ R, e ≠ d → (e.1 = d.1 ∨ e.2 = d.2) → miss e.2 ≠ miss d.2)
    (deg : ∀ e : Fin 5 × Fin 8, max (BKW.degL ((crossings k).filter (· ∉ R)) e.1)
      (BKW.degR ((crossings k).filter (· ∉ R)) e.2) ≤ 4) :
    Spare (keyFamily edges k) EFLOuter8.base := by
  classical
  obtain ⟨b,_,bip⟩ := BKW.list_edge_colouring ((crossings k).filter (· ∉ R))
    (fun _ => (univ : Finset (Fin 4))) (by simpa using fun e (_ : e ∈ (crossings k).filter (· ∉ R)) => deg e)
  let c (e : Fin 5 × Fin 8) := if e ∈ R then encodeShade (miss e.2) else band (b e)
  have noBase (e) : c e ≠ 12 := by
    unfold c
    split
    · exact (by decide +kernel : ∀ s, encodeShade s ≠ 12) _
    · exact (by decide +kernel : ∀ j, band j ≠ 12) _
  have bands : ∀ s j, encodeShade s ≠ band j := by decide +kernel
  have emb : Function.Injective encodeShade := by decide +kernel
  have embB : Function.Injective band := by decide +kernel
  apply mixFree k f c (core_ok k f proper rain) (fun e _ => noBase e)
  · intro e _ m hm
    rintro ⟨z,zm,zx⟩
    by_cases rep : e ∈ R
    · simp only [c,rep,↓reduceIte]
      apply emb.ne
      intro same
      have coloured : m ∈ classEdges f (miss e.2) := mem_filter.mpr ⟨List.mem_toFinset.mpr hm,same⟩
      rcases mem_insert.mp zx with ea | eb
      · have key : k m = digit e.1 := Fin.ext ((hit_anchor ..).mp (ea ▸ zm))
        exact unblocked e rep (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨m,coloured,key⟩⟩)
      · have atx : e.2 ∈ vertices m := mem_filter.mpr ⟨mem_univ _,(hit_ext ..).mp ((mem_singleton.mp eb) ▸ zm)⟩
        exact (mem_sdiff.mp (absent e.2)).2 (mem_biUnion.mpr ⟨m,coloured,atx⟩)
    · simpa only [c,rep,↓reduceIte] using bands (f m) (b e)
  · intro e he d hd ne touch
    by_cases x : e ∈ R <;> by_cases y : d ∈ R
    · simp only [c,x,y,↓reduceIte]
      exact emb.ne (sep e x d y ne touch)
    · simpa only [c,x,y,↓reduceIte] using bands (miss e.2) (b d)
    · simpa only [c,x,y,↓reduceIte] using (bands (miss d.2) (b e)).symm
    · simp only [c,x,y,↓reduceIte]
      exact embB.ne (bip e (mem_filter.mpr ⟨he,x⟩) d (mem_filter.mpr ⟨hd,y⟩) ne touch)


theorem completeFree (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (f : Nat → Shade)
    (proper : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b)
    (rain : ∀ i, ∀ a ∈ assigned k i, ∀ b ∈ assigned k i, a ≠ b → f a ≠ f b)
    (bal : ∀ s, 3 ≤ (classEdges f s).card)
    (miss : Fin 8 → Shade) (absent : ∀ x, x ∈ missingAt f (miss x))
    (P : Finset (Fin 5 × Fin 8))
    (pFree : ∀ e ∈ P, e.1 ∉ blockedAnchors k f (miss e.2))
    (pOff : ∀ e ∈ P, ∀ m ∈ assigned k e.1, e.2 ∉ vertices m)
    (pSep : ∀ e ∈ P, ∀ d ∈ P, e ≠ d → (e.1 = d.1 ∨ e.2 = d.2) → miss e.2 ≠ miss d.2)
    (shape : ∀ i, (2 ≤ (assigned k i).card ∨
      ∃ p, assigned k i = {p} ∧ ∃ a b, a ≠ b ∧ (i,a) ∈ P ∧ (i,b) ∈ P) ∨ (∃ S : Finset (Fin 8), S.card = 4 ∧ ∀ x ∈ S, (i,x) ∈ P)) :
    Spare (keyFamily edges k) EFLOuter8.base := by
  classical
  let served := P.image Prod.snd
  let U := uncovered k \ served
  let usedA (s : Shade) := (P.filter fun e => miss e.2 = s).image Prod.fst
  let free (s : Shade) := univ \ (blockedAnchors k f s ∪ usedA s)
  have pInj : ∀ e ∈ P, ∀ d ∈ P, e.2 = d.2 → e = d := fun e he d hd h => by
    by_contra ne
    exact pSep e he d hd ne (.inr h) (congrArg miss h)
  have room (s : Shade) : (U.filter fun x => miss x = s).card ≤ (free s).card := by
    let Ps := P.filter fun e => miss e.2 = s
    have injS : Set.InjOn Prod.snd (Ps : Set (Fin 5 × Fin 8)) := fun e he d hd h =>
      pInj e (mem_filter.mp he).1 d (mem_filter.mp hd).1 h
    have disj : Disjoint (U.filter fun x => miss x = s) (Ps.image Prod.snd) := by
      rw [disjoint_left]
      intro x hx hy
      have hU := (mem_sdiff.mp (mem_filter.mp hx).1).2
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      exact hU (mem_image.mpr ⟨e, (mem_filter.mp he).1, rfl⟩)
    have sub : (U.filter fun x => miss x = s) ∪ Ps.image Prod.snd ⊆ missingAt f s := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · rw [← (mem_filter.mp h).2]
        exact absent x
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h
        rw [← (mem_filter.mp he).2]
        exact absent e.2
    have c1 := card_le_card sub
    rw [card_union_of_disjoint disj, card_image_of_injOn injS] at c1
    have c2 := missing_count f proper s
    have c3 := bal s
    have c4 := blocked_le k f s
    have c5 : (usedA s).card ≤ Ps.card := card_image_le
    have c6 := card_union_le (blockedAnchors k f s) (usedA s)
    have c7 := card_sdiff_add_card_eq_card (subset_univ (blockedAnchors k f s ∪ usedA s))
    simp only [card_univ, Fintype.card_fin] at c7
    change _ ≤ (univ \ _).card
    omega
  obtain ⟨choice, can, inj⟩ := assign U miss free room
  let R := P ∪ U.image fun x => (choice x, x)
  have mixed : ∀ e ∈ P, ∀ y ∈ U, (e.1 = choice y ∨ e.2 = y) → miss e.2 ≠ miss y := by
    intro e he y hy touch eq
    rcases touch with t | t
    · apply (mem_sdiff.mp (can y hy)).2
      exact mem_union.mpr (.inr (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, eq⟩, t⟩))
    · exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨e, he, t⟩)
  apply finishFree k f proper rain miss absent R
  · intro e he
    rcases mem_union.mp he with h | h
    · exact pFree e h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      intro hb
      exact (mem_sdiff.mp (can x hx)).2 (mem_union.mpr (.inl hb))
  · intro e he d hd ne touch
    rcases mem_union.mp he with h1 | h1 <;> rcases mem_union.mp hd with h2 | h2
    · exact pSep e h1 d h2 ne touch
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
      exact mixed e h1 y hy touch
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
      exact fun eq => mixed d h2 x hx (touch.imp Eq.symm Eq.symm) eq.symm
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
      intro eq
      have xy : x ≠ y := fun h => ne (h ▸ rfl)
      rcases touch with t | t
      · exact xy (inj x hx y hy eq t)
      · exact xy t
  · rintro ⟨i0, x0⟩
    apply max_le
    · let Lset := ((crossings k).filter (· ∉ R)).filter fun g => g.1 = i0
      have injL : (↑Lset : Set (Fin 5 × Fin 8)).InjOn Prod.snd := by
        intro a ha b hb eq
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
      change Lset.card ≤ 4
      rw [← card_image_of_injOn injL]
      rcases shape i0 with (heavy | ⟨p, hp, a, b, ab, ha, hb⟩) | ⟨S, sz, all⟩
      · obtain ⟨m,hm,n,hn,ne⟩ := one_lt_card.mp heavy
        obtain ⟨me,mk⟩ := mem_filter.mp hm
        obtain ⟨en,nk⟩ := mem_filter.mp hn
        have nz : k m ≠ 0 := mk ▸ (by decide +kernel : ∀ i, digit i ≠ 0) i0
        have dis := legal m (List.mem_toFinset.mp me) n (List.mem_toFinset.mp en) ne nz (mk.trans nk.symm)
        refine (card_le_card ?_).trans (four_allowed m (List.mem_toFinset.mp me) n (List.mem_toFinset.mp en) dis)
        intro x hx
        obtain ⟨⟨i,y⟩,hg,rfl⟩ := mem_image.mp hx
        obtain ⟨h,al⟩ := mem_filter.mp hg
        change i = i0 at al
        subst al
        exact mem_filter.mpr ⟨mem_univ _,free_of k (mem_filter.mp h).1 (List.mem_toFinset.mp me) mk,
          free_of k (mem_filter.mp h).1 (List.mem_toFinset.mp en) nk⟩
      · have pin : p ∈ assigned k i0 := hp ▸ mem_singleton_self p
        have pe : p ∈ edges := List.mem_toFinset.mp (mem_filter.mp pin).1
        have pkey : k p = digit i0 := (mem_filter.mp pin).2
        have aoff : a ∉ vertices p := pOff _ ha p pin
        have boff : b ∉ vertices p := pOff _ hb p pin
        let base6 := univ.filter fun x : Fin 8 => x ∉ vertices p
        have sub : Lset.image Prod.snd ⊆ (base6.erase a).erase b := by
          intro x hx
          obtain ⟨⟨i,y⟩,hg,rfl⟩ := mem_image.mp hx
          obtain ⟨hr,al⟩ := mem_filter.mp hg
          change i = i0 at al
          subst al
          obtain ⟨hc,nR⟩ := mem_filter.mp hr
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, free_of k hc pe pkey⟩⟩⟩
          · rintro rfl
            exact nR (mem_union.mpr (.inl hb))
          · rintro rfl
            exact nR (mem_union.mpr (.inl ha))
        have c6 : base6.card = 6 := six p pe
        have four : ((base6.erase a).erase b).card = 4 := by
          rw [card_erase_of_mem
            (mem_erase.mpr ⟨fun h => ab h.symm, mem_filter.mpr ⟨mem_univ _, boff⟩⟩ : b ∈ base6.erase a),
            card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, aoff⟩ : a ∈ base6), c6]
        exact (card_le_card sub).trans four.le
      · have sub : Lset.image Prod.snd ⊆ univ \ S := by
          intro x hx
          obtain ⟨⟨i,y⟩,hg,rfl⟩ := mem_image.mp hx
          obtain ⟨hr,al⟩ := mem_filter.mp hg
          change i = i0 at al
          subst al
          exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
            (mem_filter.mp hr).2 (mem_union.mpr (.inl (all y h)))⟩
        exact (card_le_card sub).trans (by rw [card_sdiff_of_subset (subset_univ S), sz];decide)
    · have lost : ∃ a : Fin 5, (a,x0) ∉ (crossings k).filter (· ∉ R) := by
        by_cases hx : x0 ∈ uncovered k
        · by_cases hs : x0 ∈ served
          · obtain ⟨g, hg, gx⟩ := mem_image.mp hs
            refine ⟨g.1, fun hr => (mem_filter.mp hr).2 ?_⟩
            have : (g.1, x0) = g := Prod.ext rfl gx.symm
            rw [this]
            exact mem_union.mpr (.inl hg)
          · exact ⟨choice x0, fun hr => (mem_filter.mp hr).2
              (mem_union.mpr (.inr (mem_image.mpr ⟨x0, mem_sdiff.mpr ⟨hx, hs⟩, rfl⟩)))⟩
        · have someM : ∃ m ∈ edges, x0 ∈ vertices m ∧ k m ≠ 0 := by
            simpa [uncovered,not_forall] using hx
          obtain ⟨m,hm,xm,nz⟩ := someM
          have index : ∀ z : Fin 6, z ≠ 0 → ∃ a : Fin 5, z = digit a := by decide +kernel
          obtain ⟨a,ka⟩ := index _ nz
          exact ⟨a,fun hr => free_of k (mem_filter.mp hr).1 hm ka xm⟩
      obtain ⟨a,no⟩ := lost
      let Rs := ((crossings k).filter (· ∉ R)).filter fun g => g.2 = x0
      have injR : (↑Rs : Set (Fin 5 × Fin 8)).InjOn Prod.fst := by
        intro g hg h hh eq
        exact Prod.ext eq ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
      change Rs.card ≤ 4
      rw [← card_image_of_injOn injR]
      refine (card_le_card (s := Rs.image Prod.fst) (t := univ.erase a) ?_).trans (by simp)
      intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      obtain ⟨h,eq⟩ := mem_filter.mp hg
      exact mem_erase.mpr ⟨fun aa => no ((Prod.ext aa eq : g = (a,x0)) ▸ h), mem_univ _⟩

/-- **Light-anchor bridge.** Five used anchors, at most two of them carrying exactly one
outer pair: the whole thirteen-point family is 13-colourable. -/
theorem lightFree (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (used : ∀ i, 1 ≤ (assigned k i).card)
    (few : (univ.filter fun i => (assigned k i).card = 1).card ≤ 2) :
    Spare (keyFamily edges k) EFLOuter8.base := by
  classical
  by_cases allHeavy : ∀ i, 2 ≤ (assigned k i).card
  · exact heavyFree k legal allHeavy
  push Not at allHeavy
  obtain ⟨j, hj⟩ := allHeavy
  have jone : (assigned k j).card = 1 := by have := used j; omega
  have good (i) (a) (ha : a ∈ assigned k i) (b) (hb : b ∈ assigned k i) : EFLRainbow8.compatible a b = true := by
    obtain ⟨aa,ka⟩ := mem_filter.mp ha
    obtain ⟨bb,kb⟩ := mem_filter.mp hb
    by_cases eq : a=b
    · simp [eq,EFLRainbow8.compatible]
    · have hzero : k a ≠ 0 := ka ▸ (by decide +kernel : ∀ j, digit j ≠ 0) i
      simp [EFLRainbow8.compatible,incident,legal a (List.mem_toFinset.mp aa) b (List.mem_toFinset.mp bb) eq hzero (ka.trans kb.symm)]
  obtain ⟨f, bal, proper, rain4⟩ := four_balanced (fun i => assigned k (j.succAbove i))
    (fun _ _ h => List.mem_toFinset.mp (mem_filter.mp h).1) (fun i => good _)
  have rain : ∀ i, ∀ a ∈ assigned k i, ∀ b ∈ assigned k i, a ≠ b → f a ≠ f b := by
    intro i
    by_cases ij : i = j
    · subst ij
      intro a ha b hb ne
      obtain ⟨p, hp⟩ := card_eq_one.mp jone
      rw [hp, mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) ne
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq ij
      exact rain4 i'
  choose miss absent using miss_exists f
  have fib := fibre_le f proper bal miss absent
  have lightData (i) (h : (assigned k i).card = 1) : ∃ p, assigned k i = {p} ∧ p ∈ edges := by
    obtain ⟨p, hp⟩ := card_eq_one.mp h
    have pin : p ∈ assigned k i := hp ▸ mem_singleton_self p
    exact ⟨p, hp, List.mem_toFinset.mp (mem_filter.mp pin).1⟩
  obtain ⟨p, hp, pe⟩ := lightData j jone
  have offOf {i q x} (h : assigned k i = {q}) (hx : x ∈ cand miss f q) :
      ∀ m ∈ assigned k i, x ∉ vertices m := by
    intro m hm
    rw [h, mem_singleton] at hm
    subst hm
    exact (mem_filter.mp hx).2.1
  have freeOf {i q x} (h : assigned k i = {q}) (hx : x ∈ cand miss f q) :
      i ∉ blockedAnchors k f (miss x) := single_unblocked h (mem_filter.mp hx).2.2
  by_cases two : ∃ j', j' ≠ j ∧ (assigned k j').card = 1
  · obtain ⟨j', ne, hj'⟩ := two
    obtain ⟨p', hp', pe'⟩ := lightData j' hj'
    obtain ⟨a, ha, b, hb, c, hc, d, hd, ab, cd, ac, ad, bc, bd⟩ :=
      two_pairs miss fib (cand miss f p) (cand miss f p') (cand_big pe fib) (cand_big pe' fib)
    have only (i) (h : (assigned k i).card = 1) : i = j ∨ i = j' := by
      by_contra! hne
      have sub : ({i, j, j'} : Finset (Fin 5)) ⊆ univ.filter fun i => (assigned k i).card = 1 := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, h⟩
        · exact mem_filter.mpr ⟨mem_univ _, jone⟩
        · exact mem_filter.mpr ⟨mem_univ _, hj'⟩
      have := card_le_card sub
      rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair ne.symm] at this
      omega
    let P : Finset (Fin 5 × Fin 8) := {(j,a),(j,b),(j',c),(j',d)}
    apply completeFree k legal f proper rain bal miss absent P
    · intro e he
      simp only [P, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact freeOf hp ha
      · exact freeOf hp hb
      · exact freeOf hp' hc
      · exact freeOf hp' hd
    · intro e he
      simp only [P, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact offOf hp ha
      · exact offOf hp hb
      · exact offOf hp' hc
      · exact offOf hp' hd
    · have ab' : a ≠ b := fun h => ab (h ▸ rfl)
      have cd' : c ≠ d := fun h => cd (h ▸ rfl)
      have jj : j ≠ j' := ne.symm
      have ba : miss b ≠ miss a := Ne.symm ab
      have dc : miss d ≠ miss c := Ne.symm cd
      intro e he g hg neg touch
      simp only [P, mem_insert, mem_singleton] at he hg
      rcases he with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;>
        simp_all
    · intro i
      left
      by_cases h1 : (assigned k i).card = 1
      · right
        rcases only i h1 with rfl | rfl
        · exact ⟨p, hp, a, b, fun h => ab (h ▸ rfl), by simp [P], by simp [P]⟩
        · exact ⟨p', hp', c, d, fun h => cd (h ▸ rfl), by simp [P], by simp [P]⟩
      · left
        have := used i
        omega
  · push Not at two
    obtain ⟨a, ha, b, hb, -, -, -, -, ab, -, -, -, -, -⟩ :=
      two_pairs miss fib (cand miss f p) (cand miss f p) (cand_big pe fib) (cand_big pe fib)
    let P : Finset (Fin 5 × Fin 8) := {(j,a),(j,b)}
    apply completeFree k legal f proper rain bal miss absent P
    · intro e he
      simp only [P, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact freeOf hp ha
      · exact freeOf hp hb
    · intro e he
      simp only [P, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact offOf hp ha
      · exact offOf hp hb
    · intro e he g hg neg touch
      simp only [P, mem_insert, mem_singleton] at he hg
      rcases he with rfl | rfl <;> rcases hg with rfl | rfl
      · exact absurd rfl neg
      · exact ab
      · exact fun h => ab h.symm
      · exact absurd rfl neg
    · intro i
      left
      by_cases h1 : (assigned k i).card = 1
      · right
        by_cases ij : i = j
        · subst ij
          exact ⟨p, hp, a, b, fun h => ab (h ▸ rfl), by simp [P], by simp [P]⟩
        · exact absurd h1 (two i ij)
      · left
        have := used i
        omega


end EFL13M33Three.FiveFree
