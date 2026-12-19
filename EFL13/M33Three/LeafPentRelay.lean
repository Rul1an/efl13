module
public import EFL13.M33Three.LeafPentTray
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

theorem transferTray (lin : Linear Q) (one : degree Q p = 1) (out : p ∉ L)
    (s : Tray Q L) (edges : spokes p L ⊆ pairs Q) :
    Transfer Q p L (tri Q ∪ spokes p L) (pairs Q \ spokes p L) := by
  have left (x : P) :
      d (pairs Q \ spokes p L) x + d (spokes p L) x = d (pairs Q) x := by
    have sub : atPt (spokes p L) x ⊆ atPt (pairs Q) x := filter_subset_filter _ edges
    have eq : atPt (pairs Q \ spokes p L) x = atPt (pairs Q) x \ atPt (spokes p L) x := by
      ext T
      simp only [atPt,mem_filter,mem_sdiff]
      tauto
    unfold d
    rw [eq,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  constructor
  · have eq : atPt (spokes p L) p = spokes p L := by
      apply filter_true_of_mem
      intro T h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      simp
    have n : d (spokes p L) p = 4 := by
      rw [d,eq,spokes,card_image_iff.mpr _,s.size]
      intro x hx y _ h
      change ({p,x} : Line) = {p,y} at h
      have m : x ∈ ({p,y} : Line) := h ▸ (show x ∈ ({p,x} : Line) by simp)
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left (fun e => out (e ▸ hx)))
    have := left p
    have bound : d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) := pairs_bound lin p (by omega)
    omega
  · intro x ne
    rw [← spokeDegree (L:=L) ne]
    exact left x
  intro x ne
  have dis : Disjoint (atPt (tri Q) x) (atPt (spokes p L) x) := by
    apply disjoint_left.mpr
    intro T ht hu
    have := (mem_filter.mp (mem_filter.mp ht).1).2
    have := (mem_filter.mp (edges (mem_filter.mp hu).1)).2
    omega
  rw [← spokeDegree (L:=L) ne]
  unfold d atPt
  rw [filter_union]
  exact card_union_of_disjoint dis

theorem Transfer.framedTray (r : Transfer Q p L H R) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (s : Tray Q L) : Framed R := by
  obtain ⟨a,b,u,v,eq,_,_,du,dv⟩ := s.shape
  refine ⟨∅,⟨by simp,by simp,by simp⟩,a,b,?_⟩
  intro x hx _
  have ne : x ≠ p := by rintro rfl; have := r.centre; omega
  have l := low x ne
  have bound : d (pairs Q) x ≤ 13 - (2 * degree Q x + 1) := pairs_bound lin x (by omega)
  have hits := r.left x ne
  have two : degree Q x = 2 := by split at hits <;> omega
  have := eight lin cov cap two
  have m : x ∈ L := by by_contra miss; rw [ite_eq_right miss] at hits; omega
  rw [eq] at m
  simp only [mem_insert,mem_singleton] at m
  grind

theorem Transfer.manyTray (r : Transfer Q p L H R) (one : degree Q p = 1)
    (s : Tray Q L) (num : 4 ≤ (high Q).card) : 5 ≤ (ready H).card := by
  obtain ⟨a,b,u,v,eq,da,db,du,dv⟩ := s.shape
  have ab : a ≠ b := by
    rintro rfl
    have h := s.size
    rw [eq,insert_idem] at h
    have := card_insert_le a ({u,v} : Line)
    have := card_insert_le u ({v} : Line)
    rw [card_singleton] at this
    omega
  have inside (x) (hx : x ∈ L) (dx : degree Q x = 2) : x ∈ ready H := by
    have e := r.right x (by grind)
    rw [ite_eq_left hx] at e
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have ma := inside a (by simp [eq]) da
  have mb := inside b (by simp [eq]) db
  let D := ((ready H).erase a).erase b
  have len : D.card = (ready H).card - 2 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab,mb⟩),card_erase_of_mem ma]
    omega
  have outside (x) (hx : x ∈ high Q) (out : x ∉ L) : x ∈ D := by
    have dx := (mem_filter.mp hx).2
    have e := r.right x (by grind)
    rw [ite_eq_right out] at e
    exact mem_erase.mpr ⟨by grind,mem_erase.mpr ⟨by grind,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩
  rcases dv with two|four
  · have sub : high Q ⊆ insert u (insert v D) := by
      intro x hx
      have dx := (mem_filter.mp hx).2
      by_cases m : x ∈ L
      · rw [eq] at m
        simp only [mem_insert,mem_singleton] at m ⊢
        grind
      exact mem_insert_of_mem (mem_insert_of_mem (outside x hx m))
    have := card_le_card sub
    have := card_insert_le u (insert v D)
    have := card_insert_le v D
    omega
  have sub : high Q ⊆ insert u D := by
    intro x hx
    have dx := (mem_filter.mp hx).2
    by_cases m : x ∈ L
    · rw [eq] at m
      simp only [mem_insert,mem_singleton] at m ⊢
      grind
    exact mem_insert_of_mem (outside x hx m)
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

theorem relayTray (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (num : 4 ≤ (high Q).card) (out : p ∉ L)
    (s : Tray Q L) (edges : spokes p L ⊆ pairs Q)
    (ok : Valid (tri Q ∪ spokes p L) c) : Colorable Q := by
  let R := pairs Q \ spokes p L
  let H := tri Q ∪ spokes p L
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint H R := by
    apply disjoint_left.mpr
    intro T ht hr
    have old := (mem_union.mp ht).resolve_right (mem_sdiff.mp hr).2
    have := (mem_filter.mp old).2
    have := pair T hr
    omega
  have tr := transferTray lin one out s edges
  obtain ⟨b,hb,_⟩ := walk pair dis (tr.room lin low) (tr.framedTray lin cov cap low s)
    (tr.manyTray one s num) c ok
  have sub : Q ⊆ H ∪ R := by
    intro T ht
    by_cases has : T ∈ spokes p L
    · exact mem_union_left _ (mem_union_right _ has)
    have := sz T ht
    have := cap T ht
    by_cases three : T.card = 3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,three⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,by omega⟩,has⟩)
  refine ⟨fun T => b T.val,?_⟩
  rintro A B ne ⟨x,hx,hy⟩ e
  exact ne (Subtype.ext (hb x (mem_filter.mpr ⟨sub A.property,hx⟩)
    (mem_filter.mpr ⟨sub B.property,hy⟩) e))

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
