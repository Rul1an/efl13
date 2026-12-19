module
public import EFL13.M32Low.Hub
public import EFL13.BKWResult
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

namespace EFLM32Low
open Finset EFL13Geometry EFLThreeFivesM25

private def edge (p : Fin 13 × Fin 13) : Line := {p.1,p.2}

private def cross (G : Family) (B : Line) : Finset (Fin 13 × Fin 13) :=
  ((univ : Line).product univ).filter (fun p => p.1 ∈ B ∧ p.2 ∉ B ∧ edge p ∈ G)

private theorem cross_spec {G : Family} {B : Line} {p : Fin 13 × Fin 13} :
    p ∈ cross G B ↔ p.1 ∈ B ∧ p.2 ∉ B ∧ edge p ∈ G := by simp [cross]

private theorem edge_inj {G : Family} {B : Line} :
    Set.InjOn edge (cross G B : Set (Fin 13 × Fin 13)) := by
  intro p hp q hq same
  obtain ⟨ph,pl,_⟩ := cross_spec.mp hp
  obtain ⟨qh,ql,_⟩ := cross_spec.mp hq
  have one : p.1 ∈ edge q := same ▸ (by simp [edge] : p.1 ∈ edge p)
  have two : p.2 ∈ edge q := same ▸ (by simp [edge] : p.2 ∈ edge p)
  simp only [edge,mem_insert,mem_singleton] at one two
  exact Prod.ext (one.resolve_right (fun h => ql (h ▸ ph)))
    (two.resolve_left (fun h => pl (h.symm ▸ qh)))

private theorem cross_left (G : Family) (B : Line) (x : Fin 13) :
    BKW.degL (cross G B) x + deg (internal G B) x ≤ deg G x := by
  let C := (cross G B).filter (fun p => p.1 = x)
  let A := incident (internal G B) x
  have im : (C.image edge).card = C.card :=
    card_image_of_injOn (fun _ hp _ hq => edge_inj (mem_filter.mp hp).1 (mem_filter.mp hq).1)
  have left : C.image edge ⊆ incident G x := by
    intro L h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hc,px⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(cross_spec.mp hc).2.2,by rw [← px]; simp [edge]⟩
  have right : A ⊆ incident G x := filter_subset_filter _ (filter_subset _ _)
  have dis : Disjoint (C.image edge) A := by
    apply disjoint_left.mpr
    intro L h hA
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have pb := (cross_spec.mp (mem_filter.mp hp).1).2.1
    exact pb ((mem_filter.mp (mem_filter.mp hA).1).2 (by simp [edge]))
  have q := card_le_card (union_subset left right)
  rw [card_union_of_disjoint dis,im] at q
  exact q

private theorem cross_right (G : Family) (B : Line) (y : Fin 13) :
    BKW.degR (cross G B) y ≤ deg G y := by
  let C := (cross G B).filter (fun p => p.2 = y)
  have im : (C.image edge).card = C.card :=
    card_image_of_injOn (fun _ hp _ hq => edge_inj (mem_filter.mp hp).1 (mem_filter.mp hq).1)
  have inc : C.image edge ⊆ incident G y := by
    intro L h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hc,py⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(cross_spec.mp hc).2.2,by rw [← py]; simp [edge]⟩
  have q := card_le_card inc
  rwa [im] at q

private theorem internal_degree {G : Family} (gp : PairGraph G) (B : Line)
    (b3 : B.card ≤ 3) {x : Fin 13} (hx : x ∈ B) :
    deg (internal G B) x ≤ 2 := by
  have ap : PairGraph (internal G B) := fun L l => gp L (mem_filter.mp l).1
  have inc : around (internal G B) x ⊆ B.erase x := by
    intro y hy
    have h : y ≠ x ∧ ({x,y} : Line) ∈ internal G B := by simpa [around] using hy
    exact mem_erase.mpr ⟨h.1,(mem_filter.mp h.2).2 (by simp)⟩
  have b := card_le_card inc
  rw [card_around ap,card_erase_of_mem hx] at b
  omega

/-- Edges within the three hubs are colored first, then the crossing edges
are colored from the residual lists using the local bipartite degree bounds. -/
theorem color_pairs_from_lists {G : Family} (gp : PairGraph G) (B : Line)
    (b3 : B.card ≤ 3) (hit : ∀ L ∈ G, (L ∩ B).Nonempty)
    (high : ∀ x ∈ B, deg G x ≤ 4) (low : ∀ y, y ∉ B → deg G y ≤ 2)
    (Λ : Line → Finset (Fin 13))
    (hList : ∀ L ∈ internal G B, 3 ≤ (Λ L).card)
    (cList : ∀ x y, x ∈ B → y ∉ B → ({x,y} : Line) ∈ G → 4 ≤ (Λ {x,y}).card) :
    ∃ c : Line → Fin 13, (∀ L ∈ G, c L ∈ Λ L) ∧
      ∀ L ∈ G, ∀ M ∈ G, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M := by
  classical
  let A := internal G B
  let E := cross G B
  have a3 : A.card ≤ 3 := (internal_card gp B).trans ((Nat.choose_le_choose 2 b3).trans (by decide))
  have hall (S : Finset ↥A) :
      S.card ≤ (S.biUnion (fun L : ↥A => Λ L.val)).card := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨L,l⟩
    · simp
    have m : S.card ≤ A.card := by simpa using card_le_univ S
    have h := hList L.val L.property
    have b := card_le_card (show Λ L.val ⊆ S.biUnion (fun M : ↥A => Λ M.val) from
      fun _ h => mem_biUnion.mpr ⟨L,l,h⟩)
    omega
  obtain ⟨a,inj,aAllowed⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun L : ↥A => Λ L.val)).mp hall
  let seen (x : Fin 13) : Finset (Fin 13) :=
    (A.attach.filter (fun L : ↥A => x ∈ L.val)).image a
  let allowed (p : Fin 13 × Fin 13) := Λ (edge p) \ seen p.1
  have bound_seen (x : Fin 13) : (seen x).card ≤ deg A x := by
    apply card_image_le.trans
    exact card_le_card_of_injOn Subtype.val
      (fun L l => mem_filter.mpr ⟨L.property,(mem_filter.mp l).2⟩)
      (fun _ _ _ _ => Subtype.ext)
  have enough (p : Fin 13 × Fin 13) (hp : p ∈ E) :
      max (BKW.degL E p.1) (BKW.degR E p.2) ≤ (allowed p).card := by
    obtain ⟨ph,pl,hg⟩ := cross_spec.mp hp
    have bL := cross_left G B p.1
    have bR := cross_right G B p.2
    have mL := high _ ph
    have mR := low _ pl
    have bA := internal_degree gp B b3 ph
    change deg A p.1 ≤ 2 at bA
    have enough := le_card_sdiff (seen p.1) (Λ (edge p))
    have bs := bound_seen p.1
    have cl : 4 ≤ (Λ (edge p)).card := cList _ _ ph pl hg
    change BKW.degL E p.1 + deg A p.1 ≤ deg G p.1 at bL
    change BKW.degR E p.2 ≤ deg G p.2 at bR
    change (Λ (edge p)).card - (seen p.1).card ≤ (allowed p).card at enough
    exact max_le (by omega) (by omega)
  obtain ⟨d,dAllowed,dProper⟩ := BKW.list_edge_colouring E allowed enough
  have repr (L : Line) (l : L ∈ G) (out : L ∉ A) : ∃ p : ↥E, edge p.val = L := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L l)
    by_cases hx : x ∈ B
    · have hy : y ∉ B := fun hy => out (mem_filter.mpr ⟨l,insert_subset hx (singleton_subset_iff.mpr hy)⟩)
      exact ⟨⟨(x,y),cross_spec.mpr ⟨hx,hy,l⟩⟩,rfl⟩
    · have hy : y ∈ B := by
        obtain ⟨z,hz⟩ := hit {x,y} l
        obtain ⟨hzl,hzb⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzl with rfl | h
        · exact (hx hzb).elim
        · rwa [← mem_singleton.mp h]
      have eq : edge (y,x) = {x,y} := pair_comm _ _
      exact ⟨⟨(y,x),cross_spec.mpr ⟨hy,hx,eq.symm ▸ l⟩⟩,eq⟩
  let col (L : Line) : Fin 13 :=
    if h : L ∈ A then a ⟨L,h⟩
    else if l : L ∈ G then d (repr L l h).choose.val else 0
  have colA {L : Line} (l : L ∈ A) : col L = a ⟨L,l⟩ := by simp [col,l]
  have colB {L : Line} (l : L ∈ G) (out : L ∉ A) :
      col L = d (repr L l out).choose.val := by simp [col,l,out]
  have cross_touch (p q : ↥E) (h : (edge p.val ∩ edge q.val).Nonempty) :
      p.val.1 = q.val.1 ∨ p.val.2 = q.val.2 := by
    obtain ⟨z,hz⟩ := h
    obtain ⟨u,v⟩ := mem_inter.mp hz
    obtain ⟨ph,pl,_⟩ := cross_spec.mp p.property
    obtain ⟨qh,ql,_⟩ := cross_spec.mp q.property
    simp only [edge,mem_insert,mem_singleton] at u v
    rcases u with h | h <;> rcases v with j | j
    · exact Or.inl (h.symm.trans j)
    · exact (ql ((h.symm.trans j) ▸ ph)).elim
    · exact (pl ((h.symm.trans j).symm ▸ qh)).elim
    · exact Or.inr (h.symm.trans j)
  have mixed (L M : Line) (l : L ∈ A) (m : M ∈ G) (out : M ∉ A)
      (meet : (L ∩ M).Nonempty) : col L ≠ col M := by
    let p : ↥E := (repr M m out).choose
    have shape : edge p.val = M := (repr M m out).choose_spec
    obtain ⟨_,pl,_⟩ := cross_spec.mp p.property
    obtain ⟨z,hz⟩ := meet
    obtain ⟨zl,zm⟩ := mem_inter.mp hz
    have zb := (mem_filter.mp l).2 zl
    rw [← shape] at zm
    simp only [edge,mem_insert,mem_singleton] at zm
    have zh := zm.resolve_right (fun e => pl (e ▸ zb))
    have blocked : a ⟨L,l⟩ ∈ seen p.val.1 := mem_image.mpr
      ⟨⟨L,l⟩,mem_filter.mpr ⟨mem_attach _ _,zh ▸ zl⟩,rfl⟩
    rw [colA l,colB m out]
    intro eq
    exact (mem_sdiff.mp (dAllowed p.val p.property)).2 (eq ▸ blocked)
  refine ⟨col,?_,?_⟩
  · intro L l
    by_cases h : L ∈ A
    · rw [colA h]; exact aAllowed ⟨L,h⟩
    · rw [colB l h]
      let p : ↥E := (repr L l h).choose
      have m := (mem_sdiff.mp (dAllowed p.val p.property)).1
      rwa [(repr L l h).choose_spec] at m
  · intro L l M m ne hitM
    by_cases lA : L ∈ A <;> by_cases mA : M ∈ A
    · rw [colA lA,colA mA]
      exact fun e => ne (congrArg Subtype.val (inj e))
    · exact mixed L M lA m mA hitM
    · exact (mixed M L mA l lA (by simpa [inter_comm] using hitM)).symm
    · let p : ↥E := (repr L l lA).choose
      let q : ↥E := (repr M m mA).choose
      have pEq : edge p.val = L := (repr L l lA).choose_spec
      have qEq : edge q.val = M := (repr M m mA).choose_spec
      have ne' : p.val ≠ q.val := fun e => ne (pEq.symm.trans (e ▸ qEq))
      have both := cross_touch p q (by rwa [pEq,qEq])
      rw [colB l lA,colB m mA]
      exact dProper p.val p.property q.val q.property ne' both

end EFLM32Low
