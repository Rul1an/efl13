module
public import Mathlib.Data.Fintype.Prod
public import EFL13.M33Three.FiveVacancyHall

@[expose] public section

namespace EFL13M33Three.Vacancy
open Finset
abbrev Point := Fin 13
abbrev Shade := Fin 7
abbrev Cell := Point × Shade
abbrev Board := Finset Cell

def fibre (G : Board) (x : Point) := univ.filter (fun c => (x,c) ∈ G)
def missed (G : Board) (c : Shade) := G.filter (fun z => z.2 = c)
def allowed (G : Board) (M : Finset Point) (c : Shade) :=
  G.filter (fun z => z.1 ∉ M ∧ z.2 ≠ c)

variable {I J : Type} [Fintype I] [Fintype J]
variable {U : Finset Point} {G : Board} {s : ℕ} {M : J → Finset Point} {c : J → Shade}

/-- The actual vacancy information needed from a projected seven-colouring. -/
structure Pool (G : Board) (U : Finset Point) (s : ℕ)
    (M : J → Finset Point) (c : J → Shade) : Prop where
  three : U.card = 3
  total : G.card = 3*s+3
  wide : ∀ x ∈ U, 2 ≤ (fibre G x).card
  thin : ∀ b, ∃ x ∈ U, (x,b) ∉ G
  meet : ∀ j, (U ∩ M j).card ≤ 1
  ends : ∀ j, (G.filter fun z => z.1 ∈ M j).card ≤ s+(U ∩ M j).card
  shade : ∀ j, (missed G (c j)).card ≤ 6
  privateShade : ∀ j k, (missed G (c j)).card = 6 → c j = c k → j = k

omit [Fintype J] in
theorem Pool.basic (P : Pool G U s M c) (j : J) :
    2 ≤ ((allowed G (M j) (c j)).filter fun z => z.1 ∈ U).card := by
  classical
  have pick (x) (hx : x ∈ U \ M j) : ∃ b ∈ fibre G x, b ≠ c j := by
    have le := P.wide x (mem_sdiff.mp hx).1
    by_contra! h
    have sub : fibre G x ⊆ {c j} := fun b hb => mem_singleton.mpr (h b hb)
    have bound := card_le_card sub
    rw [card_singleton] at bound
    omega
  choose! f hf ne using pick
  have sub : (U \ M j).image (fun x => (x,f x)) ⊆
      (allowed G (M j) (c j)).filter fun z => z.1 ∈ U := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hf x hx)).2,
      (mem_sdiff.mp hx).2,ne x hx⟩,(mem_sdiff.mp hx).1⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)] at le
  apply le_trans _ le
  have sz := card_sdiff_add_card_inter U (M j)
  have lim := P.meet j
  rw [P.three] at sz
  omega

theorem Pool.privateBound (P : Pool G U s M c) :
    (∑ j, (missed G (c j)).card) ≤ 3*s+3 ∨ ∃ j, (missed G (c j)).card < 6 := by
  classical
  by_cases h : ∃ j, (missed G (c j)).card < 6
  · exact .inr h
  left
  let f (j : J) := missed G (c j)
  have dis : (↑(univ : Finset J) : Set J).PairwiseDisjoint f := by
    intro j _ k _ ne
    apply disjoint_left.mpr
    intro z hz hw
    have e := (mem_filter.mp hz).2
    exact ne (P.privateShade j k (le_antisymm (P.shade j) (Nat.le_of_not_gt (fun t => h ⟨j,t⟩)))
      (e.symm.trans (mem_filter.mp hw).2))
  have sub : univ.biUnion f ⊆ G := by
    intro z hz
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp a).1
  have le := card_le_card sub
  rw [card_biUnion dis,P.total] at le
  exact le

def taken (f : I → ↥U → Shade) : Board :=
  (univ : Finset (I × ↥U)).image fun y => (y.2.val, f y.1 y.2)

omit [Fintype J] in
theorem Pool.room (P : Pool G U s M c) (f : I → ↥U → Shade) (j : J) :
    3*s+3 ≤ (allowed (G \ taken f) (M j) (c j)).card+3*Fintype.card I+s+
      (if Fintype.card I=0 then 1 else 0)+(missed G (c j)).card := by
  classical
  let H := G.filter (fun z => z.1 ∈ M j)
  let V := (univ : Finset ↥U).filter fun x => x.val ∉ M j
  let T := ((univ : Finset I) ×ˢ V).image fun y => (y.2.val,f y.1 y.2)
  let A := allowed (G \ taken f) (M j) (c j)
  have sub : G ⊆ ((A ∪ T) ∪ H) ∪ missed G (c j) := by
    rintro ⟨x,b⟩ h
    by_cases q : b = c j
    · exact mem_union_right _ (mem_filter.mpr ⟨h,q⟩)
    apply mem_union_left
    by_cases r : x ∈ M j
    · exact mem_union_right _ (mem_filter.mpr ⟨h,r⟩)
    apply mem_union_left
    by_cases t : (x,b) ∈ taken f
    · obtain ⟨⟨i,y⟩,_,eq⟩ := mem_image.mp t
      have ex : y.val = x := (Prod.mk.inj eq).1
      exact mem_union_right _ (mem_image.mpr ⟨(i,y),mem_product.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_univ _,fun hy => r (ex ▸ hy)⟩⟩,eq⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,t⟩,r,q⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have l := card_union_le (A ∪ T) H
  have k := card_union_le A T
  have m : H.card ≤ s+(U ∩ M j).card := P.ends j
  have t : T.card ≤ Fintype.card I * V.card :=
    card_image_le.trans (by rw [card_product,card_univ])
  have v : V.card ≤ (U \ M j).card := by
    rw [← card_image_of_injective V Subtype.val_injective]
    apply card_le_card
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨y.property,(mem_filter.mp hy).2⟩
  have eq := card_sdiff_add_card_inter U (M j)
  rw [P.three] at eq
  have a := P.meet j
  rw [P.total] at le
  change 3*s+3 ≤ A.card+3*Fintype.card I+s+(if Fintype.card I=0 then 1 else 0)+(missed G (c j)).card
  have bound : T.card ≤ Fintype.card I * (U \ M j).card :=
    t.trans (Nat.mul_le_mul_left _ v)
  have one : (U \ M j).card = 2 ∨ (U \ M j).card = 3 := by omega
  rcases one with z|z <;> rw [z] at bound <;> split <;> omega

end EFL13M33Three.Vacancy
