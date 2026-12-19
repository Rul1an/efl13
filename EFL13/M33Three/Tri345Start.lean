module
public import EFL13.M33Three.Tri345Supply
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit FourRepair Outside
variable {Q : Family} {T : Line} {a b c x y : Fin 13}
theorem sparse6 (lin : Linear Q) (away3 : (away Q T).card = 3)
    (size : (adj Q a).card = 6) :
    ∃ x ∈ adj Q a, (through (away Q T) x).card ≤ 1 := by
  obtain ⟨L,M,N,lm,ln,mn,eq⟩ := card_eq_three.mp away3
  have incl (K) (h : K ∈ away Q T) := (mem_filter.mp (mem_filter.mp h).1).1
  have l := incl L (by simp [eq])
  have m := incl M (by simp [eq])
  have n := incl N (by simp [eq])
  by_contra! h
  have sub : adj Q a ⊆ (L ∩ M) ∪ (L ∩ N) ∪ (M ∩ N) := by
    intro x hx
    have hi := h x hx
    obtain ⟨U,hu,V,hv,ne⟩ := one_lt_card.mp hi
    simp only [through,mem_filter,eq,mem_insert,mem_singleton] at hu hv
    simp only [mem_union,mem_inter]
    grind
  have := card_le_card sub
  have := card_union_le (L ∩ M) (L ∩ N)
  have := card_union_le ((L ∩ M) ∪ (L ∩ N)) (M ∩ N)
  have := lin L l M m lm
  have := lin L l N n ln
  have := lin M m N n mn
  omega

theorem sparse2 (lin : Linear Q) (away3 : (away Q T).card = 3)
    {U D : Line} (six : U.card = 6) (four : D.card ≤ 4) :
    ∃ z ∈ U, z ∉ D ∧ (through (away Q T) z).card ≤ 2 := by
  have b : U.card ≤ (U \ D).card + D.card := card_le_card_sdiff_add_card
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (U \ D).card by omega)
  by_contra! h
  have all (z) (hz : z ∈ U \ D) : through (away Q T) z = away Q T := by
    obtain ⟨u,n⟩ := mem_sdiff.mp hz
    have := h z u n
    exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  obtain ⟨L,l,M,m,d⟩ := one_lt_card.mp (show 1 < (away Q T).card by omega)
  have both (K) (k : K ∈ away Q T) : ({x,y} : Line) ⊆ K := by
    have mem (z) (hz : z ∈ U \ D) : z ∈ K :=
      (mem_filter.mp (show K ∈ through (away Q T) z by rw [all z hz];exact k)).2
    exact insert_subset (mem _ hx) (singleton_subset_iff.mpr (mem _ hy))
  have le := (card_le_card (subset_inter (both L l) (both M m))).trans
    (lin _ (mem_filter.mp (mem_filter.mp l).1).1 _ (mem_filter.mp (mem_filter.mp m).1).1 d)
  rw [card_pair ne] at le
  omega

theorem choose_start (lin : Linear Q) (away3 : (away Q T).card = 3)
    {V : Line} (six : (adj Q c).card = 6) (four : V.card = 4)
    (A : Fin 13 → Line) (mate : Fin 13 → Fin 13 → Fin 13)
    (size : ∀ x ∈ adj Q c, 4 + (if x ∈ V then 1 else 0) ≤
       (A x).card + (through (away Q T) x).card) :
    ∃ x ∈ adj Q c, ∃ z ∈ adj Q c, x ≠ z ∧ (x ∉ V ∨ z ∉ V) ∧
      2 ≤ (A z).card ∧ 3 ≤ (A x).card ∧
      ((A x).card = 3 → ∀ i ∈ A x, mate x i ≠ z) := by
  obtain ⟨x,hx,few⟩ := sparse6 lin away3 six
  have low := size _ hx
  by_cases xv : x ∈ V
  · rw [ite_eq_left xv] at low
    obtain ⟨z,hz,nz,bz⟩ := sparse2 lin away3 six four.le
    have := size _ hz
    exact ⟨x,hx,z,hz,fun e => nz (e ▸ xv),Or.inr nz,by omega,by omega,by omega⟩
  rw [ite_eq_right xv] at low
  let D := if (A x).card = 3 then insert x ((A x).image (mate x)) else ({x} : Line)
  have xd : x ∈ D := by unfold D; split <;> simp
  have bd : D.card ≤ 4 := by
    unfold D
    split
    · have h := (card_insert_le x ((A x).image (mate x))).trans (Nat.add_le_add_right card_image_le 1)
      omega
    simp
  obtain ⟨z,hz,nz,bz⟩ := sparse2 lin away3 six bd
  have := size _ hz
  refine ⟨x,hx,z,hz,fun e => nz (e ▸ xd),Or.inl xv,by omega,by omega,?_⟩
  intro small i hi e
  apply nz
  rw [show D = insert x ((A x).image (mate x)) by simp [D,small],← e]
  exact mem_insert_of_mem (mem_image_of_mem _ hi)
end EFL13M33Three.Tri345
