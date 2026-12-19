module
public import EFL13.M33Three.AlmostSix
public import EFL13.M33Three.FanCentre
public import EFL13.M33Three.RegularStructural
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset EFLFan
variable {Q : Family} {h x : Fin 13}

theorem pairs_bound (lin : Linear Q) (p : Fin 13) (pos : 0 < degree Q p) :
    (atPt (pairs Q) p).card ≤ 13 - (2 * degree Q p + 1) := by
  let F := atPt (pairs Q) p
  have size (L) (h : L ∈ F) : (L.erase p).card = 1 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp h
    rw [card_erase_of_mem pl, (mem_filter.mp lt).2]
  have dis (L) (h : L ∈ F) (M) (j : M ∈ F) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have incl : F.biUnion (fun L => L.erase p) ⊆ (support Q p)ᶜ := by
    intro x hx
    obtain ⟨L,hL,xl⟩ := mem_biUnion.mp hx
    obtain ⟨lp,pl⟩ := mem_filter.mp hL
    obtain ⟨lq,two⟩ := mem_filter.mp lp
    apply mem_compl.mpr
    intro hs
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hs
    obtain ⟨tt,pt⟩ := mem_filter.mp ht
    obtain ⟨tq,three⟩ := mem_filter.mp tt
    have ne : L ≠ T := by intro h; rw [h] at two; omega
    exact disjoint_left.mp (EFL13M33Three.punctured_disjoint lin p lq tq pl pt ne)
      xl (mem_erase.mpr ⟨(mem_erase.mp xl).1,xt⟩)
  have h := card_le_card incl
  rw [card_biUnion dis, sum_congr rfl size, sum_const, smul_eq_mul,mul_one,
    card_compl,Fintype.card_fin,support_size lin p pos] at h
  exact h

theorem almost_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (a : Almost Q x h) : Colorable Q := by
  obtain ⟨c,ok⟩ := six_almost lin a
  obtain ⟨y,_,outside⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert h (insert x (support Q x))).card < (univ : Line).card by
      have u := card_insert_le h (insert x (support Q x))
      have v := card_insert_le x (support Q x)
      rw [support_size lin x (by rw [a.low]; decide),a.low] at v
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert,not_or] at outside
  have dy := a.rest y outside.2.1 outside.1
  let L : Line := {x,y}
  have two : L.card = 2 := by simp [L,Ne.symm outside.2.1]
  have inQ : L ∈ Q := by
    apply (forced_pair lin cov (Ne.symm outside.2.1)).mpr
    rintro ⟨T,ht,xt,yt,ge⟩
    exact outside.2.2 (mem_biUnion.mpr ⟨T,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,xt⟩,yt⟩)
  let R := (pairs Q).erase L
  have pair : Pairs R := fun _ hm => (mem_filter.mp (mem_erase.mp hm).2).2
  have room : (atPt R x).card ≤ 7 := by
    have incl : atPt R x ⊂ atPt (pairs Q) x := by
      refine ⟨filter_subset_filter _ (erase_subset _ _),fun rev => ?_⟩
      have mem : L ∈ atPt (pairs Q) x := mem_filter.mpr ⟨mem_filter.mpr ⟨inQ,two⟩,by simp [L]⟩
      exact (mem_erase.mp (mem_filter.mp (rev mem)).1).1 rfl
    have lt := card_lt_card incl
    have b := pairs_bound lin x (by rw [a.low]; decide)
    rw [a.low] at b
    omega
  have bound (p) (ne : p ≠ x) : (atPt R p).card < 7 := by
    have ge : 3 ≤ degree Q p := by
      by_cases eq : p = h
      · rw [eq,a.high]; decide
      exact (a.rest p ne eq).ge
    have incl : atPt R p ⊆ atPt (pairs Q) p := filter_subset_filter _ (erase_subset _ _)
    have b := (card_le_card incl).trans (pairs_bound lin p (by omega))
    omega
  obtain ⟨d,hd⟩ := one_centre (C:=Fin 7) R pair x (by simpa using room)
    (fun p ne => by simpa using bound p ne)
  let U := ((tri Q).filter (x ∈ ·)) ∪ ((tri Q).filter (y ∈ ·))
  obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show (U.image c).card < (univ : Finset (Fin 6)).card by
      have b : (U.image c).card ≤ degree Q x + degree Q y := card_image_le.trans (card_union_le _ _)
      rw [a.low,dy] at b
      rw [card_univ,Fintype.card_fin]; omega)
  have miss (T) (ht : T ∈ tri Q) (hit : (L ∩ T).Nonempty) : z ≠ c T := by
    obtain ⟨p,hp⟩ := hit
    obtain ⟨pl,pt⟩ := mem_inter.mp hp
    intro e
    apply fresh
    refine mem_image.mpr ⟨T,mem_union.mpr ?_,e.symm⟩
    simp only [L,mem_insert,mem_singleton] at pl
    rcases pl with rfl|rfl
    · exact .inl (mem_filter.mpr ⟨ht,pt⟩)
    · exact .inr (mem_filter.mpr ⟨ht,pt⟩)
  let f := fun T => if T = L then z else c T
  have tri' (T) (ht : T ∈ Q) (nr : T ∉ R) (ne : T ≠ L) : T ∈ tri Q := by
    have neq : T.card ≠ 2 := fun e => nr (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ht,e⟩⟩)
    have := cap T ht
    have := sz T ht
    exact mem_filter.mpr ⟨ht,by omega⟩
  have paint (A) (ha : A ∈ Q) (na : A ∉ R) (B) (hb : B ∈ Q) (nb : B ∉ R)
      (ne : A ≠ B) (hit : (A ∩ B).Nonempty) : f A ≠ f B := by
    by_cases ea : A = L
    · subst A
      simpa only [f,ite_eq_left (rfl : L = L),ite_eq_right ne.symm] using miss B (tri' B hb nb ne.symm) hit
    by_cases eb : B = L
    · subst B
      rw [inter_comm] at hit
      simpa only [f,ite_eq_left (rfl : L = L),ite_eq_right ea] using (miss A (tri' A ha na ea) hit).symm
    simpa only [f,ite_eq_right ea,ite_eq_right eb] using ok A (tri' A ha na ea) B (tri' B hb nb eb) ne hit
  let u := fun T => (⟨(f T).val,by have := (f T).isLt; omega⟩ : Fin 13)
  let v := fun T => (⟨6+(d T).val,by have := (d T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => if T.val ∈ R then v T.val else u T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ eq
  have diff : A.val ≠ B.val := fun e => ne (Subtype.ext e)
  dsimp only at eq
  have he := congrArg Fin.val eq
  split at he <;> split at he <;> simp only [u,v] at he
  · rename_i hA hB
    have same : d A.val = d B.val := Fin.ext (Nat.add_left_cancel he)
    exact diff (hd p (mem_filter.mpr ⟨hA,hp⟩) (mem_filter.mpr ⟨hB,hq⟩) same)
  · have := (f B.val).isLt; omega
  · have := (f A.val).isLt; omega
  · rename_i hA hB
    exact paint _ A.property hA _ B.property hB diff ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩ (Fin.ext he)
end EFL13M33Three.Outside.Regular
