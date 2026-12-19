module
public import EFL13.M26One.Result
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFLThreeFivesM25

theorem around_iff {G : Family} {x y : Fin 13} :
    y ∈ around G x ↔ y ≠ x ∧ ({x,y} : Line) ∈ G := by simp [around]

theorem flip_around {G : Family} {x y : Fin 13} (h : y ∈ around G x) :
    x ∈ around G y := by
  obtain ⟨ne,hp⟩ := around_iff.mp h
  exact around_iff.mpr ⟨ne.symm, by rwa [pair_comm]⟩

theorem edge_degree_pos {G : Family} {x y : Fin 13} (e : ({x,y} : Line) ∈ G) :
    0 < deg G x := card_pos.mpr ⟨_,mem_filter.mpr ⟨e,by simp⟩⟩

private theorem intersection_incident {G : Family} (gp : PairGraph G) {x y : Fin 13} (ne : x ≠ y) :
    (incident G x ∩ incident G y).card ≤ 1 := by
  calc
    _ ≤ ({({x,y} : Line)} : Family).card := card_le_card (by
      intro L hl
      obtain ⟨hx,hy⟩ := mem_inter.mp hl
      obtain ⟨lg,xl⟩ := mem_filter.mp hx
      have sub : ({x,y} : Line) ⊆ L := insert_subset xl (singleton_subset_iff.mpr (mem_filter.mp hy).2)
      have eq := eq_of_subset_of_card_le sub (by rw [gp L lg,card_pair ne])
      exact mem_singleton.mpr eq.symm)
    _ = 1 := card_singleton _

private theorem union_incident {G : Family} (gp : PairGraph G) {x y : Fin 13} (ne : x ≠ y) :
    deg G x + deg G y ≤ (incident G x ∪ incident G y).card + 1 := by
  have eq := card_union_add_card_inter (s := incident G x) (t := incident G y)
  have bd := intersection_incident gp ne
  unfold deg
  omega

private theorem two_hubs_bound {G : Family} (gp : PairGraph G) {x y : Fin 13} (ne : x ≠ y) :
    deg G x + deg G y ≤ G.card + 1 := by
  have h := union_incident gp ne
  have b := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
    incident G x ∪ incident G y ⊆ G)
  omega

private theorem three_hubs_bound {G : Family} (gp : PairGraph G) {x y z : Fin 13}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    deg G x + deg G y + deg G z ≤ G.card + 3 := by
  have xx := union_incident gp xy
  have eq := card_union_add_card_inter (s := incident G x ∪ incident G y) (t := incident G z)
  have over : ((incident G x ∪ incident G y) ∩ incident G z).card ≤ 2 := by
    rw [union_inter_distrib_right]
    have b := card_union_le (incident G x ∩ incident G z) (incident G y ∩ incident G z)
    have cx := intersection_incident gp xz
    have cy := intersection_incident gp yz
    omega
  have b := card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _) : (incident G x ∪ incident G y) ∪ incident G z ⊆ G)
  change _ + _ + (incident G z).card ≤ _
  omega

theorem incident_eq_singleton {G : Family} (gp : PairGraph G)
    {x y : Fin 13} (h : x ∈ around G y) (covered : ∀ L ∈ G, x ∈ L) :
    incident G y = {({x,y} : Line)} := by
  ext L
  constructor
  · intro l
    obtain ⟨lg,yl⟩ := mem_filter.mp l
    have sub : ({x,y} : Line) ⊆ L := insert_subset (covered L lg) (singleton_subset_iff.mpr yl)
    exact mem_singleton.mpr (eq_of_subset_of_card_le sub
      (by rw [gp L lg,card_pair (around_iff.mp h).1])).symm
  · intro l
    obtain rfl := mem_singleton.mp l
    exact mem_filter.mpr ⟨by rw [pair_comm]; exact (around_iff.mp h).2,by simp⟩

/-- With at most eight edges and no light edge, a pair graph is a star with at
least six spokes, or all degrees are even and it has at least seven edges. -/
theorem critical_pair_shape {G : Family} (gp : PairGraph G) (small : G.card ≤ 8)
    (pop : G.Nonempty)
    (crit : ∀ x y, x ≠ y → ({x,y} : Line) ∈ G → 3 ≤ deg G x / 2 + deg G y / 2) :
    (∃ x, 6 ≤ deg G x ∧ ∀ L ∈ G, x ∈ L) ∨
      (7 ≤ G.card ∧ ∀ x, deg G x % 2 = 0) := by
  classical
  have high {x y} (ne : x ≠ y) (e : ({x,y} : Line) ∈ G) :
      4 ≤ deg G x ∨ 4 ≤ deg G y := by
    have := crit x y ne e
    omega
  have hi {L : Line} (lg : L ∈ G) : ∃ x ∈ L, 4 ≤ deg G x := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L lg)
    rcases high ne lg with h | h
    · exact ⟨x,by simp,h⟩
    · exact ⟨y,by simp,h⟩
  by_cases large : ∃ x, 6 ≤ deg G x
  · obtain ⟨x,hx⟩ := large
    refine Or.inl ⟨x,hx,fun L lg => ?_⟩
    obtain ⟨y,yl,dy⟩ := hi lg
    have xy : x = y := by
      by_contra ne
      have b := two_hubs_bound gp ne
      omega
    exact xy ▸ yl
  have cap (x : Fin 13) : deg G x ≤ 5 := by
    by_contra! h
    exact large ⟨x,h⟩
  obtain ⟨L,lg⟩ := pop
  obtain ⟨x,_,dx⟩ := hi lg
  have ydegree {a b} (ne : a ≠ b) (e : ({a,b} : Line) ∈ G) : 2 ≤ deg G b := by
    have := crit a b ne e
    have := cap a
    omega
  have yexists : ∃ y, x ≠ y ∧ 4 ≤ deg G y := by
    by_contra! deny
    have all (M : Line) (mg : M ∈ G) : x ∈ M := by
      obtain ⟨w,wm,dw⟩ := hi mg
      by_cases h : x = w
      · exact h ▸ wm
      · have := deny w h
        omega
    obtain ⟨u,hu⟩ : (around G x).Nonempty :=
      card_pos.mp (by rw [card_around gp]; omega)
    have e := (around_iff.mp hu).2
    have pos := ydegree (around_iff.mp hu).1.symm e
    have le : deg G u = 1 := by
      unfold deg
      rw [incident_eq_singleton gp (flip_around hu) all,card_singleton]
    omega
  obtain ⟨y,xy,dy⟩ := yexists
  have both (M : Line) (mg : M ∈ G) : x ∈ M ∨ y ∈ M := by
    obtain ⟨z,zm,dz⟩ := hi mg
    by_cases ex : x = z
    · exact Or.inl (ex ▸ zm)
    by_cases ey : y = z
    · exact Or.inr (ey ▸ zm)
    have b := three_hubs_bound gp xy ex ey
    omega
  have same {z : Fin 13} (zx : z ≠ x) (zy : z ≠ y) :
      (z ∈ around G x ↔ z ∈ around G y) ∧ (deg G z = 0 ∨ deg G z = 2) := by
    let A := incident G z
    have sub : A ⊆ ({({x,z} : Line),{y,z}} : Family) := by
      intro M m
      obtain ⟨mg,zm⟩ := mem_filter.mp m
      rcases both M mg with xm | ym
      · have b : ({x,z} : Line) ⊆ M := insert_subset xm (singleton_subset_iff.mpr zm)
        have eq := eq_of_subset_of_card_le b (by rw [gp M mg,card_pair zx.symm])
        simp [← eq]
      · have b : ({y,z} : Line) ⊆ M := insert_subset ym (singleton_subset_iff.mpr zm)
        have eq := eq_of_subset_of_card_le b (by rw [gp M mg,card_pair zy.symm])
        simp [← eq]
    have two_bound : ({({x,z} : Line),{y,z}} : Family).card ≤ 2 :=
      (card_insert_le _ _).trans (by rw [card_singleton])
    have bound : deg G z ≤ 2 := (card_le_card sub).trans two_bound
    have complete (p : 2 ≤ deg G z) : A = ({({x,z} : Line),{y,z}} : Family) :=
      eq_of_subset_of_card_le sub (two_bound.trans p)
    have edgeX : z ∈ around G x → 2 ≤ deg G z :=
      fun h => ydegree zx.symm (around_iff.mp h).2
    have edgeY : z ∈ around G y → 2 ≤ deg G z :=
      fun h => ydegree zy.symm (around_iff.mp h).2
    have pos : 0 < deg G z → 2 ≤ deg G z := by
      intro p
      obtain ⟨M,hm⟩ := card_pos.mp p
      rcases mem_insert.mp (sub hm) with rfl | hz
      · exact edgeX (around_iff.mpr ⟨zx,(mem_filter.mp hm).1⟩)
      · obtain rfl := mem_singleton.mp hz
        exact edgeY (around_iff.mpr ⟨zy,(mem_filter.mp hm).1⟩)
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,by omega⟩
    · have h' : ({y,z} : Line) ∈ A := by rw [complete (edgeX h)]; simp
      exact around_iff.mpr ⟨zy,(mem_filter.mp h').1⟩
    · have h' : ({x,z} : Line) ∈ A := by rw [complete (edgeY h)]; simp
      exact around_iff.mpr ⟨zx,(mem_filter.mp h').1⟩
  have around_eq : (around G x).erase y = (around G y).erase x := by
    ext z
    by_cases ex : z = x
    · subst z
      simp [around]
    by_cases ey : z = y
    · subst z
      simp [around]
    rw [mem_erase,mem_erase]
    exact ⟨fun h => ⟨ex,(same ex ey).1.mp h.2⟩,fun h => ⟨ey,(same ex ey).1.mpr h.2⟩⟩
  have equal : deg G x = deg G y := by
    have sz := congrArg Finset.card around_eq
    by_cases h : y ∈ around G x
    · rw [card_erase_of_mem h,card_erase_of_mem (flip_around h),card_around gp,card_around gp] at sz
      omega
    · have h' : x ∉ around G y := fun v => h (flip_around v)
      rw [erase_eq_of_notMem h,erase_eq_of_notMem h',card_around gp,card_around gp] at sz
      exact sz
  have limit := two_hubs_bound gp xy
  have fx : deg G x = 4 := by omega
  have fy : deg G y = 4 := by omega
  exact Or.inr ⟨by omega,fun z => by
    by_cases ex : z = x
    · simp [ex,fx]
    by_cases ey : z = y
    · simp [ey,fy]
    rcases (same ex ey).2 with one | two
    · simp [one]
    · simp [two]⟩

end EFLNextDec10
