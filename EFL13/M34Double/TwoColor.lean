module
public import EFL13.M34Double.HallRows
public import EFL13.M34Double.TwoGeometry
public import EFL13.M25Two.Exterior25
@[expose] public section

namespace EFL13M34Double
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs TutteLean

private theorem eq_spoke {a x y : Fin 13} (xa : x ≠ a) (e : ({a,x} : Line) = {a,y}) : x = y := by
  have b : x ∈ ({a,y} : Line) := e ▸ mem_insert_of_mem (mem_singleton_self x)
  rw [mem_insert,mem_singleton] at b
  exact b.resolve_left xa

private theorem spoke_inter {a b x y : Fin 13} (ab : a ≠ b) (xb : x ≠ b) (ya : y ≠ a)
    (h : (({a,x} : Line) ∩ {b,y}).Nonempty) : x = y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨zx,zy⟩ := mem_inter.mp hz
  simp only [mem_insert,mem_singleton] at zx zy
  rcases zx with rfl | rfl
  · exact (zy.elim ab ya.symm).elim
  · exact zy.resolve_left xb

set_option maxHeartbeats 500000 in
theorem two_six_hubs (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (twelve : (P Q).card = 12) (fewT : (T Q).card ≤ 23)
    {a b : Fin 13} (ab : a ≠ b) (da : deg (P Q) a = 6) (db : deg (P Q) b = 6) :
    EFL13Completion.Colorable Q := by
  classical
  let G := P Q
  let A := leaves G a b
  let B := leaves G b a
  let J : Line := {a,b}
  have gp : PairGraph G := fun _ h => (mem_filter.mp h).2
  have even (z : Fin 13) : deg G z % 2 = 0 := by
    have := split_degree g cap z
    change deg (P Q) z % 2 = 0
    omega
  obtain ⟨small,common⟩ := two_geometry gp twelve even ab da db
  obtain ⟨ac,bc,_⟩ := hub_counts gp twelve ab da db
  change A.card = 6 - (if J ∈ G then 1 else 0) at ac
  change B.card = 6 - (if J ∈ G then 1 else 0) at bc
  change J ∈ G → (A ∩ B).card ≤ 4 at common
  have tri (L : Line) (hl : L ∈ T Q) : L.card = 3 :=
    le_antisymm (cap L (mem_filter.mp hl).1) (mem_filter.mp hl).2
  have lin : Linear (T Q) := fun L hl M hm ne => g.linear L (mem_filter.mp hl).1 M (mem_filter.mp hm).1 ne
  obtain ⟨raw,bproper,bfew⟩ := triples_paired_twelve _ lin tri fewT
  let c (L : T Q) : Fin 13 := ⟨(raw L).val,(raw L).isLt.trans (by decide)⟩
  have c_eq {L M : T Q} (h : c L = c M) : raw L = raw M := Fin.ext (congrArg (fun z : Fin 13 => z.val) h)
  have proper (L M) (ne : L ≠ M) (eq : c L = c M) := bproper L M ne (c_eq eq)
  have two (L M K) (h : c L = c M) (j : c L = c K) := bfew L M K (c_eq h) (c_eq j)
  have usedA : (used c a).card = 3 := by
    rw [used_card c proper]
    have := split_degree g cap a
    omega
  have usedB : (used c b).card = 3 := by
    rw [used_card c proper]
    have := split_degree g cap b
    omega
  have leaf_bound (x : Fin 13) (xa : x ≠ a) (xb : x ≠ b)
      (hit : x ∈ A ∨ x ∈ B) : (used c x).card ≤ 5 := by
    have pos : 0 < deg G x := by
      rcases hit with h | h
      · exact card_pos.mpr ⟨{a,x},mem_filter.mpr ⟨(mem_leaves.mp h).2.2,by simp⟩⟩
      · exact card_pos.mpr ⟨{b,x},mem_filter.mpr ⟨(mem_leaves.mp h).2.2,by simp⟩⟩
    have s := split_degree g cap x
    have e := even x
    change 0 < deg (P Q) x at pos
    change deg (P Q) x % 2 = 0 at e
    rw [used_card c proper]
    omega
  let avail (x : Fin 13) := (univ : Finset (Fin 13)) \ used c x
  have free : 0 < ((univ : Finset (Fin 13)) \ (used c a ∪ used c b)).card := by
    have d := le_card_sdiff (used c a ∪ used c b) (univ : Finset (Fin 13))
    rw [card_univ,Fintype.card_fin] at d
    have f := card_union_le (used c a) (used c b)
    omega
  obtain ⟨v,vfree⟩ := card_pos.mp free
  let palette (x : Fin 13) := if J ∈ G then (avail x).erase v else avail x
  have spec (x : Fin 13) (u : Fin 13) (h : u ∈ palette x) :
      u ∉ used c x ∧ (J ∈ G → u ≠ v) := by
    by_cases e : J ∈ G
    · have h' : u ∈ (avail x).erase v := by simpa [palette,e] using h
      exact ⟨(mem_sdiff.mp (mem_erase.mp h').2).2,fun _ => (mem_erase.mp h').1⟩
    · have h' : u ∈ avail x := by simpa [palette,e] using h
      exact ⟨(mem_sdiff.mp h').2,fun hit => (e hit).elim⟩
  have bounds (x : Fin 13) (uc : (used c x).card = 3) :
      (J ∈ G → 9 ≤ (palette x).card) ∧ (J ∉ G → 10 ≤ (palette x).card) := by
    have cs : (avail x).card = 10 := by
      simp only [avail, card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,uc]
    constructor
    · intro e
      by_cases vv : v ∈ avail x
      · simp [palette,e,card_erase_of_mem vv,cs]
      · simp [palette,e,erase_eq_of_notMem vv,cs]
    · intro e
      simp [palette,e,cs]
  have ba : (A.card ≤ 5 ∧ (∅ : Line).card ≤ 4 ∧ 9 ≤ (palette a).card) ∨
      (A.card ≤ 6 ∧ 10 ≤ (palette a).card) := by
    by_cases edge : J ∈ G
    · exact Or.inl ⟨by simpa [edge] using ac.le,by simp,(bounds a usedA).1 edge⟩
    · exact Or.inr ⟨by simpa [edge] using ac.le,(bounds a usedA).2 edge⟩
  obtain ⟨ca,ia,ha⟩ := parallel_hall c tri lin proper two (palette a) (N := A) (M := ∅)
    (fun _ => v) (by simp [Set.InjOn])
    (fun y hy => leaf_bound y (mem_leaves.mp hy).1 (mem_leaves.mp hy).2.1 (Or.inl hy)) ba
  let M := A ∩ B
  let ban (x : Fin 13) := if h : x ∈ A then ca ⟨x,h⟩ else v
  have banA {x : Fin 13} (ax : x ∈ A) : ban x = ca ⟨x,ax⟩ := by unfold ban; rw [dite_eq_left ax]
  have inj : Set.InjOn ban (M : Set (Fin 13)) := by
    intro x hx y hy eq
    have xa := (mem_inter.mp hx).1
    have ya := (mem_inter.mp hy).1
    rw [banA xa,banA ya] at eq
    exact congrArg Subtype.val (ia eq)
  have bb : (B.card ≤ 5 ∧ M.card ≤ 4 ∧ 9 ≤ (palette b).card) ∨
      (B.card ≤ 6 ∧ 10 ≤ (palette b).card) := by
    by_cases edge : J ∈ G
    · exact Or.inl ⟨by simpa [edge] using bc.le,common edge,(bounds b usedB).1 edge⟩
    · exact Or.inr ⟨by simpa [edge] using bc.le,(bounds b usedB).2 edge⟩
  obtain ⟨cb,ib,hb⟩ := parallel_hall c tri lin proper two (palette b) (N := B) (M := M)
    ban inj (fun y hy => leaf_bound y (mem_leaves.mp hy).2.1 (mem_leaves.mp hy).1 (Or.inr hy)) bb
  let K := T Q ∪ (incident G a ∪ incident G b)
  have port (L : Line) (hl : L ∈ incident G a ∪ incident G b) :
      (L = J ∧ J ∈ G) ∨ (∃ x : A, L = {a,x.val}) ∨ ∃ y : B, L = {b,y.val} := by
    rcases mem_union.mp hl with al | bl
    · obtain ⟨lg,al⟩ := mem_filter.mp al
      obtain ⟨x,xa,eq⟩ := pair_places (gp L lg) al
      by_cases xb : x = b
      · subst x
        exact Or.inl ⟨eq,(show L = J from eq) ▸ lg⟩
      · exact Or.inr (Or.inl ⟨⟨x,mem_leaves.mpr ⟨xa,xb,eq ▸ lg⟩⟩,eq⟩)
    · obtain ⟨lg,bl⟩ := mem_filter.mp bl
      obtain ⟨y,yb,eq⟩ := pair_places (gp L lg) bl
      by_cases ya : y = a
      · subst y
        have h : L = J := by simpa [J,pair_comm] using eq
        exact Or.inl ⟨h,h ▸ lg⟩
      · exact Or.inr (Or.inr ⟨⟨y,mem_leaves.mpr ⟨yb,ya,eq ▸ lg⟩⟩,eq⟩)
  have coreCol : EFLCritical.Colorable K 13 := by
    let color (L : Line) : Fin 13 := if h : L ∈ T Q then c ⟨L,h⟩ else
      if L = J then v else
      if h : ∃ x : A, L = {a,x.val} then ca (Classical.choose h) else
      if h : ∃ x : B, L = {b,x.val} then cb (Classical.choose h) else 0
    have acol (x : A) : color {a,x.val} = ca x := by
      have ⟨xa,xb,lg⟩ := mem_leaves.mp x.property
      have nt : ({a,x.val} : Line) ∉ T Q := fun lt => by
        have := tri _ lt
        have := gp _ lg
        omega
      have nj : ({a,x.val} : Line) ≠ J := fun eq => xb (eq_spoke xa eq)
      have ex : ∃ y : A, ({a,x.val} : Line) = {a,y.val} := ⟨x,rfl⟩
      unfold color
      rw [dite_eq_right nt,ite_eq_right nj,dite_eq_left ex]
      congr 1
      exact Subtype.ext (eq_spoke xa (Classical.choose_spec ex)).symm
    have bcol (y : B) : color {b,y.val} = cb y := by
      have ⟨yb,ya,lg⟩ := mem_leaves.mp y.property
      have nt : ({b,y.val} : Line) ∉ T Q := fun lt => by
        have := tri _ lt
        have := gp _ lg
        omega
      have nj : ({b,y.val} : Line) ≠ J := fun eq => ya (eq_spoke yb (eq.trans (pair_comm a b)))
      have nx : ¬ ∃ x : A, ({b,y.val} : Line) = {a,x.val} := by
        rintro ⟨x,eq⟩
        have k : a ∈ ({b,y.val} : Line) := eq ▸ mem_insert_self _ _
        rw [mem_insert,mem_singleton] at k
        exact k.elim ab ya.symm
      have ex : ∃ z : B, ({b,y.val} : Line) = {b,z.val} := ⟨y,rfl⟩
      unfold color
      rw [dite_eq_right nt,ite_eq_right nj,dite_eq_right nx,dite_eq_left ex]
      congr 1
      exact Subtype.ext (eq_spoke yb (Classical.choose_spec ex)).symm
    have jcol (jg : J ∈ G) : color J = v := by
      have nt : J ∉ T Q := fun lt => by have := tri _ lt; have := gp _ jg; omega
      unfold color
      rw [dite_eq_right nt,ite_eq_left rfl]
    have tcol (L : Line) (lt : L ∈ T Q) : color L = c ⟨L,lt⟩ := by
      unfold color
      rw [dite_eq_left lt]
    have availA (x : A) := (mem_filter.mp (ha x)).2
    have availB (y : B) := (mem_filter.mp (hb y)).2
    have hitA (L : Line) (lt : L ∈ T Q) (x : A) (h : (L ∩ {a,x.val}).Nonempty) :
        color L ≠ color {a,x.val} := by
      rw [tcol L lt,acol x]
      intro e
      obtain ⟨z,hz⟩ := h
      obtain ⟨zl,zx⟩ := mem_inter.mp hz
      rw [mem_insert,mem_singleton] at zx
      rcases zx with e' | e' <;> rw [e'] at zl
      · exact (spec a _ (mem_filter.mp (ha x)).1).1 ((used_iff c _ _).mpr ⟨⟨L,lt⟩,zl,e⟩)
      · exact (availA x).1 ((used_iff c _ _).mpr ⟨⟨L,lt⟩,zl,e⟩)
    have hitB (L : Line) (lt : L ∈ T Q) (y : B) (h : (L ∩ {b,y.val}).Nonempty) :
        color L ≠ color {b,y.val} := by
      rw [tcol L lt,bcol y]
      intro e
      obtain ⟨z,hz⟩ := h
      obtain ⟨zl,zy⟩ := mem_inter.mp hz
      rw [mem_insert,mem_singleton] at zy
      rcases zy with e' | e' <;> rw [e'] at zl
      · exact (spec b _ (mem_filter.mp (hb y)).1).1 ((used_iff c _ _).mpr ⟨⟨L,lt⟩,zl,e⟩)
      · exact (availB y).1 ((used_iff c _ _).mpr ⟨⟨L,lt⟩,zl,e⟩)
    have hitJ (L : Line) (lt : L ∈ T Q) (jg : J ∈ G) (h : (L ∩ J).Nonempty) :
        color L ≠ color J := by
      rw [tcol L lt,jcol jg]
      intro e
      obtain ⟨z,hz⟩ := h
      obtain ⟨zl,zj⟩ := mem_inter.mp hz
      change z ∈ ({a,b} : Line) at zj
      rw [mem_insert,mem_singleton] at zj
      rcases zj with rfl | rfl
      · exact (mem_sdiff.mp vfree).2 (mem_union_left _ ((used_iff c _ _).mpr ⟨⟨L,lt⟩,zl,e⟩))
      · exact (mem_sdiff.mp vfree).2 (mem_union_right _ ((used_iff c _ _).mpr ⟨⟨L,lt⟩,zl,e⟩))
    refine ⟨fun L => (color L).val,fun L _ => (color L).isLt,?_⟩
    intro L hl R hr ne hit eq
    have ce : color L = color R := Fin.ext eq
    have swap : (R ∩ L).Nonempty := by simpa [inter_comm] using hit
    rcases mem_union.mp hl with lt | lp <;> rcases mem_union.mp hr with rt | rp
    · have e := (tcol L lt).symm.trans (ce.trans (tcol R rt))
      exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (proper _ _ (fun h => ne (congrArg Subtype.val h)) e).2)
    · rcases port R rp with ⟨rfl,jg⟩ | ⟨x,rfl⟩ | ⟨y,rfl⟩
      · exact hitJ L lt jg hit ce
      · exact hitA L lt x hit ce
      · exact hitB L lt y hit ce
    · rcases port L lp with ⟨rfl,jg⟩ | ⟨x,rfl⟩ | ⟨y,rfl⟩
      · exact hitJ R rt jg swap ce.symm
      · exact hitA R rt x swap ce.symm
      · exact hitB R rt y swap ce.symm
    · have cross (x : A) (y : B) (h : (({a,x.val} : Line) ∩ {b,y.val}).Nonempty) :
          color {a,x.val} ≠ color {b,y.val} := by
        have e := spoke_inter ab (mem_leaves.mp x.property).2.1 (mem_leaves.mp y.property).2.1 h
        have ym : y.val ∈ M := mem_inter.mpr ⟨e ▸ x.property,y.property⟩
        have xeq : ca x = ban y.val := by rw [banA (mem_inter.mp ym).1]; congr 1; exact Subtype.ext e
        rw [acol x,bcol y,xeq]
        exact (availB y).2 ym
      rcases port L lp with ⟨rfl,jg⟩ | ⟨x,rfl⟩ | ⟨y,rfl⟩ <;>
        rcases port R rp with ⟨rfl,jg'⟩ | ⟨u,rfl⟩ | ⟨w,rfl⟩
      · exact ne rfl
      · exact (spec a _ (mem_filter.mp (ha u)).1).2 jg ((acol u).symm.trans (ce.symm.trans (jcol jg)))
      · exact (spec b _ (mem_filter.mp (hb w)).1).2 jg ((bcol w).symm.trans (ce.symm.trans (jcol jg)))
      · exact (spec a _ (mem_filter.mp (ha x)).1).2 jg' ((acol x).symm.trans (ce.trans (jcol jg')))
      · exact ne (congrArg (fun z : A => ({a,z.val} : Line)) (ia ((acol x).symm.trans (ce.trans (acol u)))))
      · exact cross x w hit ce
      · exact (spec b _ (mem_filter.mp (hb y)).1).2 jg' ((bcol y).symm.trans (ce.trans (jcol jg')))
      · exact cross u y swap ce.symm
      · exact ne (congrArg (fun z : B => ({b,z.val} : Line)) (ib ((bcol y).symm.trans (ce.trans (bcol w)))))
  apply EFLM26OneQuad.to_completion
  by_contra bad
  obtain ⟨H,hs,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  apply badH (EFLCritical.restrict ?_ coreCol)
  intro L hL
  have lq := hs hL
  by_cases lt : L ∈ T Q
  · exact mem_union_left _ lt
  have sz := g.size L lq
  have lg : L ∈ G := mem_filter.mpr ⟨lq,by
    by_contra h
    exact lt (mem_filter.mpr ⟨lq,by omega⟩)⟩
  by_cases la : a ∈ L
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨lg,la⟩))
  by_cases lb : b ∈ L
  · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨lg,lb⟩))
  obtain ⟨u,w,_,rfl⟩ := card_eq_two.mp (gp L lg)
  have u2 := small u (fun e => la (e ▸ mem_insert_self _ _)) (fun e => lb (e ▸ mem_insert_self _ _))
  have w2 := small w (fun e => la (e ▸ mem_insert_of_mem (mem_singleton_self _)))
    (fun e => lb (e ▸ mem_insert_of_mem (mem_singleton_self _)))
  change deg (P Q) u ≤ 2 at u2
  change deg (P Q) w ≤ 2 at w2
  have tu := split_degree g cap u
  have tw := split_degree g cap w
  have qu := deg_add g u
  have qw := deg_add g w
  have bound := pair_neighbors (H := Q) lq
  have le := card_le_card (EFL13M25TwoQuads.neigh_mono hs ({u,w} : Line))
  have r := crit _ hL
  omega

end EFL13M34Double
