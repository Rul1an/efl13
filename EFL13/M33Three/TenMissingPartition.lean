module
public import EFL13.M33Three.TenUnlinked
public import EFL13.M33Three.FifteenPhysicalFrame

@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

def missedAt (Q : Family) (p : Fin 13) : Line :=
  (highPoints Q 2)ᶜ \ (fan Q p).biUnion (fun L => L.erase p)

theorem missing_size {Q : Family} (lin : Linear Q) (apart : ¬ Linked Q 2)
    (three : (highPoints Q 2).card=3) {p : Fin 13} (hi : p ∈ highPoints Q 2) :
    (missedAt Q p).card = 10-2*degree Q p := by
  let H := highPoints Q 2
  have n (L) (hl : L ∈ fan Q p) : (L.erase p).card=2 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp hl
    rw [card_erase_of_mem pl,(mem_filter.mp lt).2]
  have sub : (fan Q p).biUnion (fun L => L.erase p) ⊆ Hᶜ := by
    intro x hx
    obtain ⟨L,hl,xl⟩ := mem_biUnion.mp hx
    obtain ⟨lt,pl⟩ := mem_filter.mp hl
    have high (y) (h : y ∈ H) : 2 < degree Q y := (mem_filter.mp h).2
    exact mem_compl.mpr (fun xh => apart ⟨L,lt,p,pl,x,(mem_erase.mp xl).2,
      (mem_erase.mp xl).1.symm,high p hi,high x xh⟩)
  have dis (L) (hl : L ∈ fan Q p) (M) (hm : M ∈ fan Q p) (ne : L ≠ M) :
      Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp hl).1).1
      (mem_filter.mp (mem_filter.mp hm).1).1 (mem_filter.mp hl).2 (mem_filter.mp hm).2 ne
  change (Hᶜ \ _).card = _
  rw [card_sdiff_of_subset sub,card_biUnion dis,sum_congr rfl n,sum_const,smul_eq_mul,card_compl]
  change 13-(highPoints Q 2).card-degree Q p*2=_
  rw [three,Nat.mul_comm]

theorem unique_missing_hub {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (apart : ¬ Linked Q 2) (three : (highPoints Q 2).card=3)
    {x : Fin 13} (low : x ∈ (highPoints Q 2)ᶜ) :
    ((highPoints Q 2).filter (fun h => x ∈ missedAt Q h)).card=1 := by
  classical
  let H := highPoints Q 2
  obtain ⟨degs,every,_⟩ := ten_three_hubs lin t apart three
  have d : (fan Q x).card=2 := degs x low
  obtain ⟨A,B,diff,eq⟩ := card_eq_two.mp d
  have a : A ∈ fan Q x := eq ▸ mem_insert_self _ _
  have b : B ∈ fan Q x := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨p,oneA⟩ := card_eq_one.mp (every A (mem_filter.mp a).1)
  obtain ⟨q,oneB⟩ := card_eq_one.mp (every B (mem_filter.mp b).1)
  have pa : p ∈ H ∩ A := oneA ▸ mem_singleton_self _
  have qb : q ∈ H ∩ B := oneB ▸ mem_singleton_self _
  have dis := EFL13M33Three.punctured_disjoint lin x (mem_filter.mp (mem_filter.mp a).1).1
    (mem_filter.mp (mem_filter.mp b).1).1 (mem_filter.mp a).2 (mem_filter.mp b).2 diff
  have nh : x ∉ H := mem_compl.mp low
  have pq : p ≠ q := by
    intro e
    subst q
    have px : p ≠ x := fun v => nh (v ▸ (mem_inter.mp pa).1)
    exact disjoint_left.mp dis (mem_erase.mpr ⟨px,(mem_inter.mp pa).2⟩)
      (mem_erase.mpr ⟨px,(mem_inter.mp qb).2⟩)
  have used {h : Fin 13} (hh : h ∈ H) :
      x ∈ (fan Q h).biUnion (fun L => L.erase h) ↔ h ∈ ({p,q} : Line) := by
    have xh : x ≠ h := fun v => nh (v ▸ hh)
    constructor
    · intro v
      obtain ⟨L,hl,xl⟩ := mem_biUnion.mp v
      obtain ⟨lt,hL⟩ := mem_filter.mp hl
      have m : L ∈ fan Q x := mem_filter.mpr ⟨lt,(mem_erase.mp xl).2⟩
      rw [eq] at m
      rcases mem_insert.mp m with e|e
      · subst L
        exact mem_insert.mpr (.inl (mem_singleton.mp (oneA ▸ mem_inter.mpr ⟨hh,hL⟩)))
      · have lb := mem_singleton.mp e
        subst L
        exact mem_insert_of_mem (oneB ▸ mem_inter.mpr ⟨hh,hL⟩)
    · intro v
      rcases mem_insert.mp v with e|e
      · subst h
        exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_inter.mp pa).2⟩,
          mem_erase.mpr ⟨xh,(mem_filter.mp a).2⟩⟩
      · have hq := mem_singleton.mp e
        subst h
        exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_inter.mp qb).2⟩,
          mem_erase.mpr ⟨xh,(mem_filter.mp b).2⟩⟩
  have sets : H.filter (fun h => x ∈ missedAt Q h) = H \ {p,q} := by
    ext h
    by_cases hh : h ∈ H
    · simp only [mem_filter,hh,true_and,missedAt,mem_sdiff,low,used hh]
    · simp [hh]
  change (H.filter _).card=1
  rw [sets,card_sdiff_of_subset (insert_subset (mem_inter.mp pa).1
    (singleton_subset_iff.mpr (mem_inter.mp qb).1))]
  change (highPoints Q 2).card - _=1
  simp [three,pq]
end EFL13M33Three.Outside
