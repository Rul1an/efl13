module
public import EFL13.M32.TripleTwelve
public import EFL13.M32.HubGeometry
public import EFL13.M25Two.Exterior25
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

namespace EFL13M32Pairs
open Finset EFL13Geometry EFLThreeFivesM25 TutteLean
variable {Q : Family}

private theorem degree_colors (c : T Q → Fin 13)
    (proper : ∀ a b, a ≠ b → c a = c b → (disj (T Q)).Adj a b) (x : Fin 13) :
    ((univ.filter (fun L : T Q => x ∈ L.val)).image c).card = deg (T Q) x := by
  rw [card_image_of_injOn]
  · classical
    change (univ.filter (fun L : T Q => x ∈ L.val)).card = ((T Q).filter (x ∈ ·)).card
    exact card_bij' (fun L _ => L.val) (fun L h => (⟨L,(mem_filter.mp h).1⟩ : T Q))
      (fun L hl => mem_filter.mpr ⟨L.property,(mem_filter.mp hl).2⟩)
      (fun L hl => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  · intro a ha b hb eq
    by_contra ne
    have d := (proper a b ne eq).2
    exact disjoint_left.mp d (mem_filter.mp ha).2 (mem_filter.mp hb).2

private theorem color_support (c : T Q → Fin 13)
    (few : ∀ a b e, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e)
    (tri : ∀ L ∈ T Q, L.card = 3) (v : Fin 13) :
    (((univ : Finset (T Q)).filter (fun L => c L = v)).biUnion Subtype.val).card ≤ 6 := by
  classical
  let R := (univ : Finset (T Q)).filter (fun L => c L = v)
  have size : R.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ar⟩ := card_pos.mp (show 0 < R.card by omega)
    have card := card_erase_of_mem ar
    obtain ⟨b,br,e,er,be⟩ := one_lt_card.mp (show 1 < (R.erase a).card by omega)
    have ha := (mem_filter.mp ar).2
    have hb := (mem_filter.mp (mem_erase.mp br).2).2
    have he := (mem_filter.mp (mem_erase.mp er).2).2
    rcases few a b e (ha.trans hb.symm) (ha.trans he.symm) with h | h | h
    · exact (mem_erase.mp br).1 h.symm
    · exact (mem_erase.mp er).1 h.symm
    · exact be h
  have b := card_biUnion_le (s := R) (t := Subtype.val)
  rw [sum_congr rfl (fun L _ => tri L.val L.property),sum_const,nsmul_eq_mul,Nat.cast_id] at b
  change (R.biUnion Subtype.val).card ≤ 6
  omega

theorem six_hub_colorable (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (nine : (P Q).card = 9) (fewT : (T Q).card ≤ 23) {x : Fin 13} (six : deg (P Q) x = 6) :
    EFL13Completion.Colorable Q := by
  classical
  let N := around (P Q) x
  have gp : PairGraph (P Q) := fun _ h => (mem_filter.mp h).2
  have even (z : Fin 13) : deg (P Q) z % 2 = 0 := by
    have s := split_degree g cap z
    omega
  obtain ⟨ns,leaf,outside⟩ := six_geometry gp nine even six
  have ns' : N.card = 6 := ns
  have tri (L : Line) (hl : L ∈ T Q) : L.card = 3 :=
    le_antisymm (cap L (mem_filter.mp hl).1) (mem_filter.mp hl).2
  have lin : Linear (T Q) := fun L hl M hm ne => g.linear L (mem_filter.mp hl).1 M (mem_filter.mp hm).1 ne
  obtain ⟨raw,bproper,bfew⟩ := triples_paired_twelve _ lin tri fewT
  let c (L : T Q) : Fin 13 := ⟨(raw L).val,(raw L).isLt.trans (by decide)⟩
  have c_eq {L M : T Q} (h : c L = c M) : raw L = raw M := Fin.ext (congrArg (fun z : Fin 13 => z.val) h)
  have proper (L M) (ne : L ≠ M) (eq : c L = c M) := bproper L M ne (c_eq eq)
  have atMost (L M K) (h : c L = c M) (j : c L = c K) := bfew L M K (c_eq h) (c_eq j)
  let used (y : Fin 13) := (univ.filter (fun L : T Q => y ∈ L.val)).image c
  have spec (y : Fin 13) (v : Fin 13) : v ∈ used y ↔ ∃ L : T Q, y ∈ L.val ∧ c L = v := by simp [used]
  have hc : (used x).card = 3 := by
    have b := split_degree g cap x
    change (used x).card = 3
    rw [degree_colors c proper]
    omega
  have lc (y : N) : (used y.val).card = 5 := by
    have d := leaf y.val y.property
    have b := split_degree g cap y.val
    rw [degree_colors c proper]
    omega
  let allowed (y : N) := (univ : Finset (Fin 13)) \ (used x ∪ used y.val)
  have lower (y : N) : 5 ≤ (allowed y).card := by
    have b := card_union_le (used x) (used y.val)
    have d := le_card_sdiff (used x ∪ used y.val) (univ : Finset (Fin 13))
    rw [card_univ,Fintype.card_fin] at d
    change 13 - (used x ∪ used y.val).card ≤ (allowed y).card at d
    have u := lc y
    omega
  have larger : 6 ≤ ((univ : Finset N).biUnion allowed).card := by
    by_contra! bad
    let W := (univ : Finset N).biUnion allowed
    have bad' : W.card < 6 := bad
    have eq (y : N) : allowed y = W := by
      have inc : allowed y ⊆ W := fun v h => mem_biUnion.mpr ⟨y,mem_univ _,h⟩
      exact eq_of_subset_of_card_le inc (by have b := lower y; omega)
    have same (y : N) : used y.val = (univ : Finset (Fin 13)) \ (used x ∪ W) := by
      have inc : used y.val ⊆ (univ : Finset (Fin 13)) \ W := by
        intro v hv
        refine mem_sdiff.mpr ⟨mem_univ _,fun hw => ?_⟩
        rw [← eq y] at hw
        exact (mem_sdiff.mp hw).2 (mem_union_right _ hv)
      have union : used x ∪ used y.val = (univ : Finset (Fin 13)) \ W := by
        ext v
        rw [← eq y]
        simp [allowed]
      have size := card_union_add_card_inter (used x) (used y.val)
      have subW : W ⊆ (univ : Finset (Fin 13)) := subset_univ _
      rw [union,card_sdiff_of_subset subW,card_univ,Fintype.card_fin,hc,lc y] at size
      have dis : Disjoint (used x) (used y.val) := disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (by omega))
      ext v
      constructor
      · intro hv
        exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_union.mp hh).elim
          (fun hx => disjoint_left.mp dis hx hv) (fun hw => (mem_sdiff.mp (inc hv)).2 hw)⟩
      · intro hv
        have h := mem_sdiff.mp hv
        have hh : v ∈ used x ∪ used y.val := union ▸ mem_sdiff.mpr ⟨mem_univ _,fun w => h.2 (mem_union_right _ w)⟩
        exact (mem_union.mp hh).resolve_left (fun u => h.2 (mem_union_left _ u))
    have holds (L : T Q) (hit : ∃ y ∈ N, y ∈ L.val) : L.val ⊆ N := by
      obtain ⟨y,yn,yl⟩ := hit
      have hv := (spec y (c L)).mpr ⟨L,yl,rfl⟩
      rw [same ⟨y,yn⟩] at hv
      let S := (univ : Finset (T Q)).filter (fun M => c M = c L)
      have sub : N ⊆ S.biUnion Subtype.val := by
        intro z zn
        have h : c L ∈ used z := by rw [same ⟨z,zn⟩]; exact hv
        obtain ⟨M,zm,mc⟩ := (spec z (c L)).mp h
        exact mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mem_univ _,mc⟩,zm⟩
      have b := color_support c atMost tri (c L)
      have norm : S.biUnion Subtype.val = N := (eq_of_subset_of_card_le sub (by rw [ns']; exact b)).symm
      intro z zl
      rw [← norm]
      exact mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨mem_univ _,rfl⟩,zl⟩
    obtain ⟨y,yn⟩ := card_pos.mp (show 0 < N.card by omega)
    let A := incident (T Q) y
    have asz : A.card = 5 := by
      have b := split_degree g cap y
      have d := leaf y yn
      change deg (T Q) y = 5
      omega
    have dis : (A : Set Line).PairwiseDisjoint (fun L => L.erase y) := by
      intro L hl M hm ne
      apply disjoint_left.mpr
      intro z hzL hzM
      have ⟨lq,yl⟩ := mem_filter.mp hl
      have ⟨mq,ym⟩ := mem_filter.mp hm
      exact (mem_erase.mp hzL).1
        (linearOn_of_card_inter_le _ lin L lq M mq ne (mem_of_mem_erase hzL) (mem_of_mem_erase hzM) yl ym)
    have inc : A.biUnion (fun L => L.erase y) ⊆ N.erase y := by
      intro z hz
      obtain ⟨L,hl,zl⟩ := mem_biUnion.mp hz
      obtain ⟨lt,yl⟩ := mem_filter.mp hl
      exact mem_erase.mpr ⟨(mem_erase.mp zl).1,holds ⟨L,lt⟩ ⟨y,yn,yl⟩ (mem_of_mem_erase zl)⟩
    have b := card_le_card inc
    have row (L : Line) (hl : L ∈ A) : (L.erase y).card = 2 := by
      obtain ⟨lt,yl⟩ := mem_filter.mp hl
      rw [card_erase_of_mem yl,tri L lt]
    rw [card_biUnion dis,card_erase_of_mem yn,ns',sum_congr rfl row,sum_const,asz,nsmul_eq_mul,Nat.cast_id] at b
    omega
  have hall (s : Finset N) : s.card ≤ (s.biUnion allowed).card := by
    have su : s.card ≤ 6 := by simpa [ns'] using card_le_univ s
    by_cases small : s.card ≤ 5
    · rcases s.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
      · simp
      · exact small.trans ((lower y).trans (card_le_card fun _ h => mem_biUnion.mpr ⟨y,hy,h⟩))
    · have eq : s = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_coe,ns']; omega)
      rw [eq]
      simpa [ns'] using larger
  obtain ⟨d,di,dh⟩ := (all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  let K := T Q ∪ incident (P Q) x
  have coreCol : EFLCritical.Colorable K 13 := by
    let color (L : Line) : Fin 13 := if h : L ∈ T Q then c ⟨L,h⟩
      else if hy : ∃ y : N, L = {x,y.val} then d (Classical.choose hy) else 0
    have spoke (L : Line) (hl : L ∈ incident (P Q) x) :
        ∃ y : N, L = {x,y.val} ∧ color L = d y := by
      obtain ⟨lp,xl⟩ := mem_filter.mp hl
      have zc : (L.erase x).card = 1 := by rw [card_erase_of_mem xl,gp L lp]
      obtain ⟨y,e⟩ := card_eq_one.mp zc
      have ly : L = {x,y} := by rw [← insert_erase xl,e]
      have xy : y ≠ x := (mem_erase.mp (e ▸ mem_singleton_self y)).1
      have yn : y ∈ N := mem_filter.mpr ⟨mem_univ _,xy,ly ▸ lp⟩
      have nt : L ∉ T Q := fun lt => by have := tri L lt; have := gp L lp; omega
      refine ⟨⟨y,yn⟩,ly,?_⟩
      have yes : ∃ v : N, L = {x,v.val} := ⟨⟨y,yn⟩,ly⟩
      unfold color
      rw [dite_eq_right nt,dite_eq_left yes]
      congr 1
      apply Subtype.ext
      let y' : N := Classical.choose yes
      change y'.val = y
      have hh : L = {x,y'.val} := Classical.choose_spec yes
      have inL : y'.val ∈ L := (congrArg (fun W : Line => y'.val ∈ W) hh).mpr
        (mem_insert_of_mem (mem_singleton_self y'.val))
      have inPair : y'.val ∈ ({x,y} : Line) := (congrArg (fun W : Line => y'.val ∈ W) ly).mp inL
      rw [mem_insert,mem_singleton] at inPair
      exact inPair.resolve_left ((mem_filter.mp y'.property).2.1)
    have colorT (L : Line) (lt : L ∈ T Q) : color L = c ⟨L,lt⟩ := by
      unfold color
      rw [dite_eq_left lt]
    refine ⟨fun L => (color L).val,fun L _ => (color L).isLt,?_⟩
    intro L hl M hm ne hit eq
    have eq' : color L = color M := Fin.ext eq
    have cross (A B : Line) (a : A ∈ T Q) (b : B ∈ incident (P Q) x)
        (h : (A ∩ B).Nonempty) (ev : color A = color B) : False := by
      obtain ⟨y,by',cb⟩ := spoke B b
      have ea := colorT A a
      have free := (mem_sdiff.mp (dh y)).2
      obtain ⟨z,hz⟩ := h
      obtain ⟨za,zb⟩ := mem_inter.mp hz
      rw [by',mem_insert,mem_singleton] at zb
      rcases zb with rfl | rfl
      · exact free (mem_union_left _ ((spec _ _).mpr ⟨⟨A,a⟩,za,ea.symm.trans (ev.trans cb)⟩))
      · exact free (mem_union_right _ ((spec _ _).mpr ⟨⟨A,a⟩,za,ea.symm.trans (ev.trans cb)⟩))
    rcases mem_union.mp hl with lt | lp <;> rcases mem_union.mp hm with mt | mp
    · have q : c ⟨L,lt⟩ = c ⟨M,mt⟩ := (colorT L lt).symm.trans (eq'.trans (colorT M mt))
      exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (proper _ _ (fun h => ne (congrArg Subtype.val h)) q).2)
    · exact cross L M lt mp hit eq'
    · exact cross M L mt lp (by simpa [inter_comm] using hit) eq'.symm
    · obtain ⟨u,el,cl⟩ := spoke L lp
      obtain ⟨v,em,cm⟩ := spoke M mp
      have e := di (cl.symm.trans (eq'.trans cm))
      exact ne (el.trans (e ▸ em.symm))
  apply EFLM26OneQuad.to_completion
  by_contra bad
  obtain ⟨H,hs,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  apply badH (EFLCritical.restrict ?_ coreCol)
  intro L hL
  have lq := hs hL
  by_cases lt : L ∈ T Q
  · exact mem_union_left _ lt
  have sz := g.size L lq
  have lp : L ∈ P Q := mem_filter.mpr ⟨lq,by
    by_contra h
    exact lt (mem_filter.mpr ⟨lq,by omega⟩)⟩
  by_cases xl : x ∈ L
  · exact mem_union_right _ (mem_filter.mpr ⟨lp,xl⟩)
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp (gp L lp)
  have ux : u ≠ x := fun e => xl (e ▸ mem_insert_self _ _)
  have vx : v ≠ x := fun e => xl (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have pos (z : Fin 13) (zl : z ∈ ({u,v} : Line)) : 0 < deg (P Q) z :=
    card_pos.mpr ⟨{u,v},mem_filter.mpr ⟨lp,zl⟩⟩
  have un : u ∈ N := by by_contra hn; have := outside u ux hn; have := pos u (by simp); omega
  have vn : v ∈ N := by by_contra hn; have := outside v vx hn; have := pos v (by simp); omega
  have a := leaf u un
  have b := leaf v vn
  have tu := split_degree g cap u
  have tv := split_degree g cap v
  have qu := deg_add g u
  have qv := deg_add g v
  have bound := pair_neighbors (H := Q) lq
  have le := card_le_card (EFL13M25TwoQuads.neigh_mono hs ({u,v} : Line))
  have c := crit _ hL
  omega

end EFL13M32Pairs
