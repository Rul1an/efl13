module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
@[expose] public section

namespace Six
open Finset
abbrev P := Fin 13
abbrev Line := Finset P
abbrev Fam := Finset Line

structure Good (X : Line) (F : Fam) : Prop where
  pair : ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ L, ∀ y ∈ L, x ∈ M → y ∈ M → x ≠ y → L = M
  inside : ∀ L ∈ F, (L \ X).card ≤ 1
  length : ∀ L ∈ F, 2 ≤ L.card

def ordinary (X : Line) (F : Fam) := F.filter (fun L => L ⊆ X)
def star (F : Fam) (x : P) := F.filter (fun L => x ∈ L)
def width (X L : Line) := (L ∩ X).card
def weight (L : Line) := 1 + L.card.choose 2

private theorem sizes {X F} (g : Good X F) {L} (hl : L ∈ F) :
    1 ≤ width X L ∧ L.card ≤ width X L + 1 := by
  have a := card_sdiff_add_card_inter L X
  have b := g.inside _ hl
  have c := g.length _ hl
  unfold width
  omega

private theorem restrict {X F G} (g : Good X F) (sub : G ⊆ F) : Good X G :=
  ⟨fun L l M m => g.pair L (sub l) M (sub m),
   fun L l => g.inside L (sub l), fun L l => g.length L (sub l)⟩

private theorem budget {α β : Type} [DecidableEq β] (S : Finset α)
    (t : α → Finset β) (U : Finset β) (sub : ∀ a ∈ S, t a ⊆ U)
    (unique : ∀ a ∈ S, ∀ b ∈ S, ∀ y ∈ t a, y ∈ t b → a = b) :
    ∑ a ∈ S, (t a).card ≤ U.card := by
  classical
  rw [← card_biUnion (fun a ha b hb ne =>
    disjoint_left.mpr (fun y ya yb => ne (unique a ha b hb y ya yb)))]
  apply card_le_card
  intro y hy
  obtain ⟨a,ha,ya⟩ := mem_biUnion.mp hy
  exact sub a ha ya

private theorem lower {α : Type} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ a ∈ S, k ≤ f a) : S.card * k ≤ ∑ a ∈ S, f a := by
  simpa using sum_le_sum h

private theorem pairBound {U F} (g : Good U F) (X : Line) :
    ∑ L ∈ F, (width X L).choose 2 ≤ X.card.choose 2 := by
  have b := budget F (fun L => (L ∩ X).powersetCard 2) (X.powersetCard 2)
    (by
      intro L _ t ht
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨fun _ hy => (mem_inter.mp (sub hy)).2, sz⟩)
    (by
      intro L hl M hm t lt mt
      obtain ⟨ls,sz⟩ := mem_powersetCard.mp lt
      have ms := (mem_powersetCard.mp mt).1
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < t.card by omega)
      exact g.pair _ hl _ hm _ (mem_inter.mp (ls hx)).1 _ (mem_inter.mp (ls hy)).1
        (mem_inter.mp (ms hx)).1 (mem_inter.mp (ms hy)).1 ne)
  simpa [card_powersetCard, width] using b

private theorem pairBudget {X F} (g : Good X F) (seven : X.card = 7) :
    ∑ L ∈ F, (width X L).choose 2 ≤ 21 := by
  simpa [seven, show Nat.choose 7 2 = 21 by decide] using pairBound g X

/-- Each ordinary line costs its own slot plus every outside pair on it. -/
theorem charge {X F} (g : Good X F) (seven : X.card = 7) (num : F.card ≤ 34)
    (cover : ∀ a ∉ X, ∀ x ∈ X, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    ∑ L ∈ ordinary X F, weight L ≤ 13 := by
  classical
  let pairs := fun L : Line => (L \ X) ×ˢ (L ∩ X)
  have sub : (univ \ X) ×ˢ X ⊆ F.biUnion pairs := by
    rintro ⟨a,x⟩ h
    obtain ⟨ha,hx⟩ := mem_product.mp h
    obtain ⟨L,hl,u,v⟩ := cover _ (mem_sdiff.mp ha).2 _ hx
    exact mem_biUnion.mpr ⟨L,hl,mem_product.mpr
      ⟨mem_sdiff.mpr ⟨u,(mem_sdiff.mp ha).2⟩,mem_inter.mpr ⟨v,hx⟩⟩⟩
  have room : 42 ≤ ∑ L ∈ F, (pairs L).card := by
    have h := (card_le_card sub).trans card_biUnion_le
    simpa [card_product, card_sdiff_of_subset (subset_univ X), P, seven] using h
  have each (L) (hl : L ∈ F) :
      (pairs L).card + (if L ⊆ X then weight L else 0) ≤ 1 + (width X L).choose 2 := by
    by_cases h : L ⊆ X
    · simp [pairs, h, sdiff_eq_empty_iff_subset.mpr h, inter_eq_left.mpr h, width, weight]
    · have w : width X L ≤ 7 := (card_le_card inter_subset_right).trans seven.le
      have cost : ∀ k : Fin 8, k.val ≤ 1 + k.val.choose 2 := by decide
      have n := cost ⟨width X L,by omega⟩
      have t := Nat.mul_le_mul_right (width X L) (g.inside _ hl)
      simp only [pairs,card_product,ite_eq_right h,add_zero]
      exact (show (L \ X).card * width X L ≤ width X L by simpa using t).trans n
  have total := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at total
  have one : (∑ _L ∈ F, 1) = F.card := by simp
  rw [one] at total
  have b := pairBudget g seven
  unfold ordinary
  omega

private theorem pencil {X F} (g : Good X F) (S : Fam) (sub : S ⊆ F)
    (a : P) (all : ∀ L ∈ S, a ∈ L) (Y : Line) (ha : a ∉ Y) :
    ∑ L ∈ S, width Y L ≤ Y.card := by
  apply budget S (fun L => L ∩ Y) Y (fun _ _ => inter_subset_right)
  intro L hl M hm y yl ym
  exact g.pair _ (sub hl) _ (sub hm) _ (all _ hl) _ (mem_inter.mp yl).1
    (all _ hm) (mem_inter.mp ym).1 (fun e => ha (e ▸ (mem_inter.mp yl).2))

private theorem columnDegree {X F} (g : Good X F) (seven : X.card = 7)
    {x} (hx : x ∈ X) :
    (star F x).card ≤ 6 + (star (ordinary X F) x).card := by
  let S := (star F x).filter (fun L => ¬L ⊆ X)
  let Y := univ \ X
  have a := pencil g S (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) x
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) Y (by simp [Y,hx])
  have b := lower S (width Y) 1 (by
    intro L hl
    obtain ⟨y,hy,hyX⟩ := not_subset.mp (mem_filter.mp hl).2
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨mem_univ _,hyX⟩⟩⟩)
  have eq : (star F x).filter (fun L => L ⊆ X) = star (ordinary X F) x := by
    ext L
    simp [star,ordinary,and_comm,and_left_comm]
  have c := card_filter_add_card_filter_not (s := star F x) (fun L => L ⊆ X)
  rw [eq] at c
  change (star (ordinary X F) x).card + S.card = _ at c
  have cy : Y.card = 6 := by simp [Y,card_sdiff_of_subset (subset_univ X),P,seven]
  omega

def singles (X : Line) (F : Fam) := F.filter (fun L => width X L = 1)

private theorem anchorDegree {X F} (g : Good X F) (seven : X.card = 7) {a} (ha : a ∉ X) :
    (star F a).card * 2 ≤ 7 + (singles X (star F a)).card := by
  have z := pencil g (star F a) (filter_subset _ _) a (fun _ h => (mem_filter.mp h).2) X ha
  have w := lower (star F a) (fun L => width X L + if width X L = 1 then 1 else 0) 2 (by
    intro L hl
    have n := (sizes g (mem_filter.mp hl).1).1
    split <;> omega)
  rw [sum_add_distrib, ← sum_filter] at w
  have one : (∑ _L ∈ singles X (star F a), 1) = (singles X (star F a)).card := by simp
  change _ ≤ (∑ L ∈ star F a, width X L) + (∑ _L ∈ singles X (star F a), 1) at w
  rw [one] at w
  omega

private theorem singlesCap {X F} (g : Good X F) {a} (ha : a ∉ X)
    (Y : Line) (sub : Y ⊆ X)
    (hits : ∀ L ∈ singles X (star F a), ∃ y ∈ L, y ∈ Y) :
    (singles X (star F a)).card ≤ Y.card := by
  let S := singles X (star F a)
  have h := pencil g S (fun _ l => (mem_filter.mp (mem_filter.mp l).1).1)
    a (fun _ l => (mem_filter.mp (mem_filter.mp l).1).2) Y (fun t => ha (sub t))
  have w := lower S (width Y) 1 (by
    intro L hl
    obtain ⟨y,hy,hyY⟩ := hits _ hl
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hyY⟩⟩)
  change S.card ≤ _
  omega

def neighbours (F : Fam) (L : Line) := L.biUnion (fun x => (star F x).erase L)

private theorem conflicts {X F} (g : Good X F) {L} (hl : L ∈ F) (p q : ℕ)
    (out : ∀ x ∈ L, x ∈ X → (star F x).card ≤ p + 1)
    (inn : ∀ a ∈ L, a ∉ X → (star F a).card ≤ q + 1) :
    (neighbours F L).card ≤ width X L * p + q := by
  let t := fun x => (star F x).erase L
  have cap (Y : Line) (sub : Y ⊆ L) (b : ℕ) (h : ∀ x ∈ Y, (star F x).card ≤ b+1) :
      (Y.biUnion t).card ≤ Y.card * b := by
    have small (x) (hx : x ∈ Y) : (t x).card ≤ b := by
      have j := card_erase_add_one (show L ∈ star F x from mem_filter.mpr ⟨hl,sub hx⟩)
      have k := h x hx
      unfold t
      omega
    have u := card_biUnion_le.trans (sum_le_sum small)
    simpa using u
  have h₁ := cap (L ∩ X) inter_subset_left p
    (fun _ h => out _ (mem_inter.mp h).1 (mem_inter.mp h).2)
  have h₂ := cap (L \ X) sdiff_subset q
    (fun _ h => inn _ (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
  have h₃ := Nat.mul_le_mul_right q (g.inside L hl)
  have sub : neighbours F L ⊆ (L ∩ X).biUnion t ∪ (L \ X).biUnion t := by
    intro M hm
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp hm
    by_cases h : x ∈ X
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨hx,h⟩,ht⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,h⟩,ht⟩)
  have h₄ := (card_le_card sub).trans (card_union_le _ _)
  unfold width
  omega

private theorem incidence (Y : Line) (S : Fam) :
    ∑ y ∈ Y, (star S y).card = ∑ L ∈ S, width Y L := by
  classical
  have eq (L : Line) : L ∩ Y = Y.filter (fun y => y ∈ L) := by ext; simp [and_comm]
  simp only [star,width,eq,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

private theorem costs {X S} (g : Good X S) (sub : ∀ L ∈ S, L ⊆ X) (seven : X.card = 7) :
    S.card * 2 ≤ ∑ L ∈ S, weight L ∧
    (∑ x ∈ X, (star S x).card) * 2 ≤ (∑ L ∈ S, weight L) + S.card * 2 := by
  have each (L) (hl : L ∈ S) : 2 ≤ weight L ∧ width X L * 2 ≤ weight L + 2 := by
    have a := card_le_card (sub L hl)
    have t : ∀ k : Fin 8, 2 ≤ k.val → 2 ≤ 1+k.val.choose 2 ∧
        k.val*2 ≤ 1+k.val.choose 2+2 := by decide
    simpa [width,weight,inter_eq_left.mpr (sub L hl)] using t ⟨L.card,by omega⟩ (g.length L hl)
  refine ⟨lower S weight 2 (fun L hl => (each L hl).1),?_⟩
  rw [incidence,sum_mul]
  simpa [sum_add_distrib] using sum_le_sum (fun L hl => (each L hl).2)

def high (X : Line) (S : Fam) (r : ℕ) := X.filter (fun x => r ≤ (star S x).card)
structure Caps (X : Line) (S : Fam) : Prop where
  one : (high X S 1).card ≤ 6
  two : (high X S 2).card ≤ 4
  three : (high X S 3).card ≤ 2
  four : (high X S 4).card ≤ 1

private theorem shrink {X S T} (h : Caps X S) (sub : T ⊆ S) : Caps X T := by
  have le (r) : (high X T r).card ≤ (high X S r).card := by
    apply card_le_card
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,b.trans (card_le_card (filter_subset_filter _ sub))⟩
  exact ⟨(le 1).trans h.one,(le 2).trans h.two,(le 3).trans h.three,(le 4).trans h.four⟩

private theorem caps {X S} (g : Good X S) (seven : X.card = 7) (sub : ∀ L ∈ S, L ⊆ X)
    (hole : ∃ x ∈ X, x ∉ high X S 1) (b : ∑ L ∈ S, weight L ≤ 11)
    (alt : (∑ L ∈ S, weight L) ≤ 9 ∨ ∃ B ⊆ X, B.card = 2 ∧ ∀ L ∈ S, ¬Disjoint L B) :
    Caps X S := by
  classical
  obtain ⟨lo,inc⟩ := costs g sub seven
  have few : S.card ≤ 5 := by omega
  have small (r k : ℕ) (h : k ≤ (high X S r).card) :
      k*r ≤ 5 + k.choose 2 := by
    obtain ⟨Y,ys,sz⟩ := exists_subset_card_eq h
    have lb := lower Y (fun y => (star S y).card) r (fun _ hy => (mem_filter.mp (ys hy)).2)
    rw [incidence,sz] at lb
    have each (L) (hl : L ∈ S) : width Y L ≤ 1+(width Y L).choose 2 := by
      have a := (card_le_card (inter_subset_left : L ∩ Y ⊆ L)).trans (card_le_card (sub _ hl))
      have t : ∀ v : Fin 8, v.val ≤ 1+v.val.choose 2 := by decide
      exact t ⟨width Y L,by unfold width; omega⟩
    have u := sum_le_sum each
    rw [sum_add_distrib,←card_eq_sum_ones] at u
    have v := pairBound g Y
    rw [sz] at v
    omega
  constructor
  · obtain ⟨x,hx,miss⟩ := hole
    have u := card_le_card (show high X S 1 ⊆ X.erase x from fun y hy =>
      mem_erase.mpr ⟨fun e => miss (e ▸ hy),(mem_filter.mp hy).1⟩)
    have v := card_erase_add_one hx
    omega
  · by_contra! many
    let f := fun y => if 2 ≤ (star S y).card then 2 else 0
    have eq : ∑ y ∈ X, f y = (high X S 2).card * 2 := by
      simp [f,high,←sum_filter]
    have le (y) (_ : y ∈ X) : f y ≤ (star S y).card := by unfold f; split <;> omega
    have u := sum_le_sum le
    have cap (y) (hy : y ∈ X) : (star S y).card ≤ 2 := by
      by_contra! bad
      have strict : f y < (star S y).card := by unfold f; split <;> omega
      have v := sum_lt_sum le ⟨y,hy,strict⟩
      omega
    rcases alt with cheap | ⟨B,bs,sz,hits⟩
    · omega
    have v := lower S (width B) 1 (by
      intro L hl
      exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hits L hl)))
    rw [←incidence] at v
    have z : ∑ y ∈ B, (star S y).card ≤ B.card * 2 := by
      simpa using sum_le_sum (s := B) (fun y hy => cap y (bs hy))
    omega
  · by_contra! bad
    exact (by decide : ¬3*3 ≤ 5 + Nat.choose 3 2) (small 3 3 bad)
  · by_contra! bad
    exact (by decide : ¬2*4 ≤ 5 + Nat.choose 2 2) (small 4 2 bad)

def Apart (Z : Fam) := ∀ L ∈ Z, ∀ M ∈ Z, ∀ x ∈ L, x ∈ M → L = M

theorem reserve {X F} (g : Good X F) (seven : X.card = 7)
    (b : ∑ L ∈ ordinary X F, weight L ≤ 13) :
    ∃ Z ⊆ ordinary X F, Apart Z ∧ Caps X (ordinary X (F \ Z)) := by
  classical
  let S := ordinary X F
  change ∑ L ∈ S, weight L ≤ 13 at b
  have sub : S ⊆ F := filter_subset _ _
  have out (L) (h : L ∈ S) := (mem_filter.mp h).2
  have eq (Z : Fam) : ordinary X (F \ Z) = S \ Z := by
    ext; simp only [ordinary,S,mem_filter,mem_sdiff]; tauto
  simp only [eq]
  change ∃ Z ⊆ S, Apart Z ∧ Caps X (S \ Z)
  by_cases non : S.Nonempty
  swap
  · refine ⟨∅,empty_subset _,by simp [Apart],?_⟩
    rw [not_nonempty_iff_eq_empty.mp non,sdiff_empty]
    constructor <;> simp [high,star]
  obtain ⟨lo,inc⟩ := costs (restrict g sub) out seven
  have sparse : ∃ x ∈ X, (star S x).card ≤ 1 := by
    by_contra! bad
    have t := lower X (fun x => (star S x).card) 2 bad
    omega
  obtain ⟨x,hx,sx⟩ := sparse
  have pick : ∃ B ∈ S, ∀ L ∈ S, x ∈ L → L = B := by
    by_cases h : (star S x).Nonempty
    · obtain ⟨B,hB⟩ := h
      exact ⟨B,(mem_filter.mp hB).1,fun L l u => card_le_one.mp sx L (mem_filter.mpr ⟨l,u⟩) B hB⟩
    · obtain ⟨B,hB⟩ := non
      exact ⟨B,hB,fun L l u => (h ⟨L,mem_filter.mpr ⟨l,u⟩⟩).elim⟩
  obtain ⟨B,hB,pickB⟩ := pick
  have low (L) (hl : L ∈ S) : 2 ≤ weight L := by
    have v := Nat.choose_le_choose 2 (g.length L (sub hl))
    change 1 ≤ L.card.choose 2 at v
    unfold weight
    omega
  have finish (Z : Fam) (zs : Z ⊆ S) (bz : B ∈ Z) (ok : Apart Z)
      (alt : 4 ≤ ∑ L ∈ Z, weight L ∨ B.card = 2 ∧ ∀ L ∈ S \ Z, ¬Disjoint L B) :
      ∃ T ⊆ S, Apart T ∧ Caps X (S \ T) := by
    have summ := sum_sdiff (f := weight) zs
    have z := lower Z weight 2 (fun L l => low L (zs l))
    have pos := card_pos.mpr ⟨B,bz⟩
    refine ⟨Z,zs,ok,caps (restrict g (sdiff_subset.trans sub)) seven
      (fun L l => out L (mem_sdiff.mp l).1) ⟨x,hx,?_⟩ (by omega) ?_⟩
    · intro h
      obtain ⟨L,l⟩ := card_pos.mp (mem_filter.mp h).2
      obtain ⟨ls,xl⟩ := mem_filter.mp l
      obtain ⟨u,v⟩ := mem_sdiff.mp ls
      exact v ((pickB L u xl).symm ▸ bz)
    · rcases alt with a | a
      · left; omega
      · exact Or.inr ⟨B,out _ hB,a⟩
  by_cases d : ∃ C ∈ S, Disjoint C B
  · obtain ⟨C,hC,dis⟩ := d
    have ne : C ≠ B := by
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < C.card by have t := g.length _ (sub hC); omega)
      exact fun e => disjoint_left.mp dis hp (e ▸ hp)
    apply finish {C,B} (by simp [insert_subset_iff,hC,hB]) (by simp)
    · intro L l M m y yl ym
      simp only [mem_insert,mem_singleton] at l m
      rcases l with rfl | rfl <;> rcases m with rfl | rfl
      · rfl
      · exact (disjoint_left.mp dis yl ym).elim
      · exact (disjoint_left.mp dis ym yl).elim
      · rfl
    · left
      rw [sum_pair ne]
      have a := low _ hB
      have t := low _ hC
      omega
  · apply finish {B} (by simp [hB]) (by simp) (by simp [Apart])
    by_cases sz : B.card = 2
    · exact Or.inr ⟨sz,fun L l v => d ⟨L,(mem_sdiff.mp l).1,v⟩⟩
    · left
      have a := g.length _ (sub hB)
      have v := Nat.choose_le_choose 2 (show 3 ≤ B.card by omega)
      change 3 ≤ B.card.choose 2 at v
      simp only [sum_singleton,weight]
      omega

/-- Peel a cross pair at a column of *minimum* ordinary degree. -/
private theorem peelPair {X F} (g : Good X F) (seven : X.card = 7)
    (lim : Caps X (ordinary X F))
    (hne : (singles X F).Nonempty) :
    (∃ L ∈ F, (neighbours F L).card ≤ 11) ∨
    ∃ x ∈ X, ∀ M ∈ singles X F, M ∩ X = {x} := by
  classical
  let O := ordinary X F
  let r := fun x => (star O x).card
  let cols := (singles X F).biUnion (fun L => L ∩ X)
  have non : cols.Nonempty := by
    obtain ⟨L,hl⟩ := hne
    have pos := (sizes g (mem_filter.mp hl).1).1
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,mem_biUnion.mpr ⟨L,hl,hx⟩⟩
  obtain ⟨x,hx,minx⟩ := exists_min_image cols r non
  obtain ⟨L,hls,xl⟩ := mem_biUnion.mp hx
  obtain ⟨hl,one⟩ := mem_filter.mp hls
  by_cases rx : r x ≤ 3
  swap
  · right
    have hi (y) (hy : y ∈ cols) (hyX : y ∈ X) : y ∈ high X O 4 := by
      have t := minx _ hy
      exact mem_filter.mpr ⟨hyX,show 4 ≤ r y by omega⟩
    refine ⟨x,(mem_inter.mp xl).2,?_⟩
    intro M hm
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_singleton.mpr (card_le_one.mp lim.four y
        (hi y (mem_biUnion.mpr ⟨M,hm,hy⟩) (mem_inter.mp hy).2) x (hi x hx (mem_inter.mp xl).2))
    · simpa [width] using (mem_filter.mp hm).2.ge
  left
  have inner (a : P) (ha : a ∉ X) : (star F a).card ≤ 7 - r x := by
    have z (Y : Line) (sub : Y ⊆ X) (big : ∀ y ∈ X, r x ≤ r y → y ∈ Y) :
        (singles X (star F a)).card ≤ Y.card := by
      apply singlesCap g ha Y sub
      intro M hm
      obtain ⟨ms,single⟩ := mem_filter.mp hm
      have mf := (mem_filter.mp ms).1
      obtain ⟨y,hy⟩ := card_pos.mp (sizes g mf).1
      have c : y ∈ cols := mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mf,single⟩,hy⟩
      exact ⟨y,(mem_inter.mp hy).1,big y (mem_inter.mp hy).2 (minx _ c)⟩
    have n := anchorDegree g seven ha
    by_cases zero : r x = 0
    · have b := z X (fun _ h => h) (fun _ h _ => h)
      omega
    have bound (k) (hk : k ≤ r x) := z (high X O k) (filter_subset _ _)
      (fun y hy ge => mem_filter.mpr ⟨hy,hk.trans ge⟩)
    change Caps X O at lim
    have u := (bound 1 (by omega)).trans lim.one
    by_cases first : r x = 1
    · omega
    have v := (bound 2 (by omega)).trans lim.two
    by_cases second : r x = 2
    · omega
    have w := (bound 3 (by omega)).trans lim.three
    omega
  refine ⟨L,hl,?_⟩
  have k := conflicts g hl (5+r x) (6-r x) (by
    intro y yl yo
    have eq : y = x := card_le_one.mp one.le y (mem_inter.mpr ⟨yl,yo⟩) x xl
    subst y
    have n := columnDegree g seven yo
    change (star F x).card ≤ 6 + r x at n
    omega) (by
    intro a _ ha
    have n := inner a ha
    omega)
  rw [one] at k
  omega

private theorem peelBig {X F} (g : Good X F) (seven : X.card = 7) (non : F.Nonempty)
    (big : ∀ L ∈ F, 2 ≤ width X L) :
    ∃ L ∈ F, (neighbours F L).card ≤ 11 := by
  classical
  by_cases h : ∃ L ∈ F, width X L = 2
  · by_contra! bad
    have inn (a) (ha : a ∉ X) : (star F a).card ≤ 3 := by
      have b := pencil g (star F a) (filter_subset _ _) a
        (fun _ l => (mem_filter.mp l).2) X ha
      have w := lower (star F a) (width X) 2 (fun _ l => big _ (mem_filter.mp l).1)
      omega
    have info (x) (hx : x ∈ X) : (star F x).card ≤ 6 ∧ ((star F x).card = 6 →
        (∀ L ∈ star F x, width X L = 2) ∧ (∀ y ∈ X, ∃ L ∈ star F x, y ∈ L)) := by
      let S := star F x
      let t := fun L : Line => L ∩ X.erase x
      let Y := S.biUnion t
      have sub : Y ⊆ X.erase x := by
        intro y hy
        obtain ⟨L,_,l⟩ := mem_biUnion.mp hy
        exact (mem_inter.mp l).2
      have v := card_le_card sub
      have sz := card_erase_add_one hx
      have b := budget S t Y (fun L hl _ hy => mem_biUnion.mpr ⟨L,hl,hy⟩) (by
        intro L hl M hm y yl ym
        exact g.pair _ (mem_filter.mp hl).1 _ (mem_filter.mp hm).1 _ (mem_filter.mp hl).2
          _ (mem_inter.mp yl).1 (mem_filter.mp hm).2 (mem_inter.mp ym).1
          (mem_erase.mp (mem_inter.mp yl).2).1.symm)
      have adj (L) (l : L ∈ S) : (t L).card + 1 = width X L := by
        have e : t L = (L ∩ X).erase x := by ext; simp [t,and_left_comm]
        rw [e]
        exact card_erase_add_one (mem_inter.mpr ⟨(mem_filter.mp l).2,hx⟩)
      have low (L) (l : L ∈ S) : 1 ≤ (t L).card := by
        have a := adj _ l
        have k := big _ (mem_filter.mp l).1
        omega
      have w := lower S (fun L => (t L).card) 1 low
      refine ⟨show S.card ≤ 6 by omega,?_⟩
      intro full
      change S.card = 6 at full
      constructor
      · intro L l
        have a := adj _ l
        have k := low _ l
        by_contra diff
        have u := sum_lt_sum low ⟨L,l,show 1 < (t L).card by omega⟩
        rw [←card_eq_sum_ones] at u
        omega
      · intro y hy
        by_cases eq : y = x
        · obtain ⟨L,l⟩ := card_pos.mp (show S.card > 0 by omega)
          exact ⟨L,l,eq.symm ▸ (mem_filter.mp l).2⟩
        have same := eq_of_subset_of_card_le sub (by omega)
        obtain ⟨L,l,yl⟩ := mem_biUnion.mp (show y ∈ Y from same.symm ▸ mem_erase.mpr ⟨eq,hy⟩)
        exact ⟨L,l,(mem_inter.mp yl).1⟩
    have sat (L) (hl : L ∈ F) (w : width X L = 2) :
        ¬ L ⊆ X ∧ ∀ x ∈ L ∩ X, (star F x).card = 6 := by
      have large := bad _ hl
      constructor
      · intro sub
        have t := conflicts g hl 5 0 (fun x _ hx => (info x hx).1)
          (fun _ ha n => (n (sub ha)).elim)
        omega
      · intro x hx
        let t := fun y => ((star F y).erase L).card
        let f := fun y => if y ∈ X then 5 else 2
        have a (y) (hy : y ∈ L) : t y + 1 = (star F y).card :=
          card_erase_add_one (mem_filter.mpr ⟨hl,hy⟩)
        have le (y) (hy : y ∈ L) : t y ≤ f y := by
          have u := a _ hy
          unfold f
          split
          · rename_i hY
            have v := (info _ hY).1
            omega
          · rename_i hY
            have v := inn _ hY
            omega
        have b : (neighbours F L).card ≤ ∑ y ∈ L, t y := card_biUnion_le
        have total : ∑ y ∈ L, f y ≤ 12 := by
          have e : L.filter (fun y => y ∈ X) = L ∩ X := by ext; simp
          have e' : L.filter (fun y => y ∉ X) = L \ X := by ext; simp
          have v := g.inside _ hl
          unfold width at w
          simp [f,sum_ite,e,e',w]
          omega
        have u := a _ (mem_inter.mp hx).1
        have v := (info _ (mem_inter.mp hx).2).1
        by_contra ne
        have strict : t x < f x := by simp [f,(mem_inter.mp hx).2]; omega
        have lt := sum_lt_sum le ⟨x,(mem_inter.mp hx).1,strict⟩
        omega
    obtain ⟨L,hl,w⟩ := h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < width X L by omega)
    obtain ⟨two,all⟩ := (info _ (mem_inter.mp hx).2).2 ((sat _ hl w).2 _ hx)
    have full (y) (hy : y ∈ X) : (star F y).card = 6 := by
      obtain ⟨M,hm,ym⟩ := all _ hy
      exact (sat _ (mem_filter.mp hm).1 (two _ hm)).2 _ (mem_inter.mpr ⟨ym,hy⟩)
    have allTwo (M) (hm : M ∈ F) : width X M = 2 := by
      obtain ⟨y,hy⟩ := card_pos.mp (sizes g hm).1
      have v := (mem_inter.mp hy).2
      exact ((info _ v).2 (full _ v)).1 _ (mem_filter.mpr ⟨hm,(mem_inter.mp hy).1⟩)
    have t := incidence X F
    rw [sum_const_nat full,sum_const_nat allTwo] at t
    let A := univ \ X
    have cap : ∑ y ∈ A, (star F y).card ≤ A.card * 3 := by
      simpa using sum_le_sum (s := A) (fun y hy => inn y (mem_sdiff.mp hy).2)
    rw [incidence] at cap
    have lo := lower F (width A) 1 (by
      intro M hm
      obtain ⟨y,hy,hyX⟩ := not_subset.mp (sat _ hm (allTwo _ hm)).1
      exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨mem_univ _,hyX⟩⟩⟩)
    have sz : A.card = 6 := by simp [A,card_sdiff_of_subset (subset_univ X),P,seven]
    omega
  · have b := pairBudget g seven
    have w := lower F (fun L => (width X L).choose 2) 3 (by
      intro L hl
      have n := big _ hl
      have ne : width X L ≠ 2 := fun e => h ⟨L,hl,e⟩
      exact Nat.choose_le_choose 2 (show 3 ≤ width X L by omega))
    obtain ⟨L,hl⟩ := non
    refine ⟨L,hl,?_⟩
    have sub : neighbours F L ⊆ F := by
      intro M hm
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hm
      exact (mem_filter.mp (mem_erase.mp hx).2).1
    have t := card_le_card sub
    omega

def Proper (F : Fam) (c : Line → Fin 12) : Prop :=
  ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ L, x ∈ M → c L = c M → L = M

abbrev Ink := Fin 12

/-- Distinct objects have disjoint sets of possible witnesses. -/
private theorem countVia {α β : Type} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    (has : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (uniq : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, R a b → R a' b → a = a') :
    s.card ≤ t.card := by
  classical
  have pick : ∀ a : ↥s, ∃ b : ↥t, R a.val b.val := by
    intro a
    obtain ⟨b,hb,h⟩ := has a.val a.property
    exact ⟨⟨b,hb⟩,h⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a a' e
    apply Subtype.ext
    exact uniq _ a.property _ a'.property _ (f a).property (hf a) (e ▸ hf a')
  simpa using Fintype.card_le_of_injective f inj

private theorem uniqueInner {X F} (g : Good X F) (L) (hl : L ∈ F)
    (x) (hx : x ∈ L) (y) (hy : y ∈ L) (u : x ∉ X) (v : y ∉ X) : x = y :=
  card_le_one.mp (g.inside _ hl) x (mem_sdiff.mpr ⟨hx,u⟩) y (mem_sdiff.mpr ⟨hy,v⟩)

def Column (X : Line) (x : P) (L : Line) : Prop :=
  x ∈ L ∧ ∀ y ∈ L, y ∈ X → y = x

private theorem exterior {X F} (g : Good X F) {L} (hL : L ∈ F) :
    ∃ y ∈ L, y ∈ X := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (g.length _ hL)
  by_cases h : a ∈ X
  · exact ⟨a,ha,h⟩
  by_cases j : b ∈ X
  · exact ⟨b,hb,j⟩
  exact (ne (uniqueInner g _ hL _ ha _ hb h j)).elim

private theorem other {X F} (g : Good X F) {L x} (hL : L ∈ F)
    (h : ¬Column X x L) : ∃ y ∈ X.erase x, y ∈ L := by
  classical
  by_contra! bad
  have onlyX : ∀ y ∈ L, y ∈ X → y = x := by
    intro y hy hyX
    by_contra ne
    exact bad y (mem_erase.mpr ⟨ne,hyX⟩) hy
  obtain ⟨y,hy,hyX⟩ := exterior g hL
  exact h ⟨(onlyX y hy hyX) ▸ hy, onlyX⟩

private theorem lists {α : Type} [Fintype α] (palette : Finset Ink) (bad : α → Finset Ink)
    (hp : 6 ≤ palette.card) (hn : Fintype.card α ≤ palette.card)
    (block : ∀ a, (bad a).card ≤ 3)
    (rev : ∀ d ∈ palette, ∀ s : Finset α, (∀ a ∈ s, d ∈ bad a) → s.card ≤ 3) :
    ∃ f : α → Ink, Function.Injective f ∧ ∀ a, f a ∈ palette \ bad a := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun a => palette \ bad a)).mp
  intro s
  by_cases small : s.card ≤ 3
  · by_cases h : s.Nonempty
    · obtain ⟨a,ha⟩ := h
      have sub : palette \ bad a ⊆ s.biUnion (fun b => palette \ bad b) :=
        fun _ hd => mem_biUnion.mpr ⟨a,ha,hd⟩
      have h₁ := card_le_card sub
      have h₂ := le_card_sdiff (bad a) palette
      have h₃ := block a
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  · have sub : palette ⊆ s.biUnion (fun a => palette \ bad a) := by
      intro d hd
      by_contra miss
      apply small
      apply rev d hd s
      intro a ha
      by_contra free
      exact miss (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hd,free⟩⟩)
    exact ((card_le_univ s).trans hn).trans (card_le_card sub)

private theorem extendColumn {X F} (g : Good X F) (hX : X.card = 7)
    (x : P) (hx : x ∈ X) (N : Fam) (hn : ∀ L, L ∈ N ↔ L ∈ F ∧ Column X x L)
    (big : ∀ L ∈ F \ N, 2 ≤ width X L)
    (c : Line → Ink) (hc : Proper (F \ N) c) : ∃ f, Proper F f := by
  classical
  let O := F \ N
  have old (L : Line) (h : L ∈ O) : L ∈ F := (mem_sdiff.mp h).1
  have outside (L : Line) (h : L ∈ O) : ∃ y ∈ X.erase x, y ∈ L :=
    other g (old _ h) (fun h' => (mem_sdiff.mp h).2 ((hn _).mpr ⟨old _ h,h'⟩))
  have newrow (L : ↥N) := (hn _).mp L.property
  have has (L : ↥N) : ∃ p ∈ L.val, p ∉ X := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (g.length _ (newrow L).1)
    by_contra! bad
    exact ne (((newrow L).2.2 _ ha (bad a ha)).trans
      ((newrow L).2.2 _ hb (bad b hb)).symm)
  choose pos hpos hoff using has
  have inj : Function.Injective pos := by
    intro L M eq
    apply Subtype.ext
    exact g.pair _ (newrow L).1 _ (newrow M).1 _ (newrow L).2.1 _ (hpos L)
      (newrow M).2.1 (eq ▸ hpos M) (fun e => hoff L (e ▸ hx))
  have cap : Fintype.card ↥N ≤ 13 - X.card := by
    have ct := countVia (univ : Finset ↥N) (univ \ X) (fun L p => pos L = p)
      (fun L _ => ⟨pos L,mem_sdiff.mpr ⟨mem_univ _,hoff L⟩,rfl⟩)
      (fun _ _ _ _ _ _ eq₁ eq₂ => inj (eq₁.trans eq₂.symm))
    simpa [card_sdiff_of_subset (subset_univ X), P] using ct
  let used (p : P) := (O.filter (fun L => p ∈ L)).image c
  have witness (p : P) (d : Ink) : d ∈ used p ↔ ∃ L ∈ O, p ∈ L ∧ c L = d := by
    simp only [used,mem_image,mem_filter,and_assoc]
  have mx := card_erase_add_one hx
  have bounded (p : P) (hp : p ∉ X.erase x) : (used p).card ≤ (X.erase x).card := by
    apply countVia (used p) (X.erase x) (fun d y => ∃ L ∈ O, p ∈ L ∧ y ∈ L ∧ c L = d)
    · intro d hd
      obtain ⟨L,hL,hpL,cd⟩ := (witness _ _).mp hd
      obtain ⟨y,hy,hyL⟩ := outside _ hL
      exact ⟨y,hy,L,hL,hpL,hyL,cd⟩
    · rintro d _ e _ y hy ⟨L,hL,pl,yl,cl⟩ ⟨M,hM,pm,ym,cm⟩
      have same := g.pair _ (old _ hL) _ (old _ hM) _ pl _ yl pm ym
        (fun h => hp (h ▸ hy))
      exact cl.symm.trans ((congrArg c same).trans cm)
  let palette := univ \ used x
  have room : 13 - X.card ≤ palette.card := by
    have n := bounded x (by simp)
    have enough : 12 - (used x).card ≤ palette.card := by
      simpa [palette, Ink] using le_card_sdiff (used x) (univ : Finset Ink)
    omega
  let bad (L : ↥N) := used (pos L)
  have block (L : ↥N) : (bad L).card ≤ 3 := by
    have u := pencil g (star O (pos L)) (fun _ h => old _ (mem_filter.mp h).1)
      (pos L) (fun _ h => (mem_filter.mp h).2) X (hoff L)
    have v := lower (star O (pos L)) (width X) 2 (fun _ h => big _ (mem_filter.mp h).1)
    have w : (bad L).card ≤ (star O (pos L)).card := card_image_le
    omega
  have rev (d : Ink) (_ : d ∈ palette) (s : Finset ↥N)
      (hs : ∀ L ∈ s, d ∈ bad L) : s.card ≤ 3 := by
    let T := O.filter (fun B => c B = d)
    have u : ∑ B ∈ T, width X B ≤ X.card := by
      apply budget T (fun B => B ∩ X) X (fun _ _ => inter_subset_right)
      intro B hb C hC y yb yc
      exact hc _ (mem_filter.mp hb).1 _ (mem_filter.mp hC).1 _ (mem_inter.mp yb).1
        (mem_inter.mp yc).1 ((mem_filter.mp hb).2.trans (mem_filter.mp hC).2.symm)
    have v := lower T (width X) 2 (fun _ h => big _ (mem_filter.mp h).1)
    have w : s.card ≤ T.card := by
      apply countVia s T (fun L B => pos L ∈ B)
      · intro L hL
        obtain ⟨B,hB,hp,cd⟩ := (witness _ _).mp (hs L hL)
        exact ⟨B,mem_filter.mpr ⟨hB,cd⟩,hp⟩
      · intro L _ M _ B hB pl pm
        exact inj (uniqueInner g _ (old _ (mem_filter.mp hB).1) _ pl _ pm (hoff L) (hoff M))
    omega
  obtain ⟨f,fi,hf⟩ := lists palette bad (by omega) (cap.trans room) block rev
  have separate (L : ↥N) (M : Line) (hM : M ∈ O) (p : P)
      (hl : p ∈ L.val) (hm : p ∈ M) : f L ≠ c M := by
    intro eq
    have taken : f L ∈ used p := (witness _ _).mpr ⟨M,hM,hm,eq.symm⟩
    obtain ⟨avail,free⟩ := mem_sdiff.mp (hf L)
    by_cases he : p ∈ X
    · exact (mem_sdiff.mp avail).2 ((newrow L).2.2 _ hl he ▸ taken)
    · have same := uniqueInner g _ (newrow L).1 _ hl _ (hpos L) he (hoff L)
      exact free (show f L ∈ used (pos L) from same ▸ taken)
  refine ⟨fun L => if h : L ∈ N then f ⟨L,h⟩ else c L, ?_⟩
  intro L hL M hM p pl pm eq
  by_cases a : L ∈ N <;> by_cases b : M ∈ N <;> simp only [a,b,dite_true,dite_false] at eq
  · exact congrArg Subtype.val (fi eq)
  · exact (separate ⟨L,a⟩ M (mem_sdiff.mpr ⟨hM,b⟩) p pl pm eq).elim
  · exact (separate ⟨M,b⟩ L (mem_sdiff.mpr ⟨hL,a⟩) p pm pl eq.symm).elim
  · exact hc _ (mem_sdiff.mpr ⟨hL,a⟩) _ (mem_sdiff.mpr ⟨hM,b⟩) p pl pm eq

/-- Greedy deletion, with a simultaneous Hall extension for a concentrated column. -/
theorem reduce (X : Line) (seven : X.card = 7) (F : Fam) :
    Good X F → Caps X (ordinary X F) → ∃ c, Proper F c := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    intro g lim
    by_cases non : F.Nonempty
    swap
    · exact ⟨fun _ => 0,by simp [Proper,not_nonempty_iff_eq_empty.mp non]⟩
    have smaller (G) (h : G ⊂ F) : ∃ c, Proper G c :=
      ih G h (restrict g h.subset) (shrink lim (filter_subset_filter _ h.subset))
    have step : (∃ L ∈ F, (neighbours F L).card ≤ 11) ∨
        (singles X F).Nonempty ∧ ∃ x ∈ X, ∀ M ∈ singles X F, M ∩ X = {x} := by
      by_cases h : (singles X F).Nonempty
      · rcases peelPair g seven lim h with p | p
        · exact Or.inl p
        · exact Or.inr ⟨h,p⟩
      · left
        apply peelBig g seven non
        intro L hl
        have pos := (sizes g hl).1
        have ne : width X L ≠ 1 := fun e => h ⟨L,mem_filter.mpr ⟨hl,e⟩⟩
        omega
    rcases step with ⟨L,hl,small⟩ | ⟨hne,x,hx,only⟩
    swap
    · let N := singles X F
      have hn (L) : L ∈ N ↔ L ∈ F ∧ Column X x L := by
        constructor
        · intro l
          have eq := only L l
          have v : x ∈ L ∩ X := by simp [eq]
          exact ⟨(mem_filter.mp l).1,(mem_inter.mp v).1,fun y yl hy =>
            mem_singleton.mp (eq ▸ mem_inter.mpr ⟨yl,hy⟩)⟩
        · rintro ⟨hl,xl,u⟩
          have eq : L ∩ X = {x} := by
            ext y
            simp only [mem_inter,mem_singleton]
            exact ⟨fun t => u _ t.1 t.2,fun e => e.symm ▸ And.intro xl hx⟩
          exact mem_filter.mpr ⟨hl,by simp [width,eq]⟩
      have big (L) (h : L ∈ F \ N) : 2 ≤ width X L := by
        obtain ⟨hl,miss⟩ := mem_sdiff.mp h
        have pos := (sizes g hl).1
        have ne : width X L ≠ 1 := fun e => miss (mem_filter.mpr ⟨hl,e⟩)
        omega
      have ss : F \ N ⊂ F := by
        apply ssubset_of_subset_of_ne sdiff_subset
        obtain ⟨M,m⟩ := hne
        intro eq
        have h : M ∈ F \ N := eq.symm ▸ (mem_filter.mp m).1
        exact (mem_sdiff.mp h).2 m
      obtain ⟨c,hc⟩ := smaller _ ss
      exact extendColumn g seven x hx N hn big c hc
    obtain ⟨c,hc⟩ := smaller _ (erase_ssubset hl)
    have free : ∃ d : Fin 12, d ∉ (neighbours F L).image c := by
      by_contra! full
      have k := card_le_card (show univ ⊆ (neighbours F L).image c from fun i _ => full i)
      have t := card_image_le (f := c) (s := neighbours F L)
      rw [card_univ,Fintype.card_fin] at k
      omega
    obtain ⟨d,hd⟩ := free
    have apart (M : Line) (hm : M ∈ F) (ne : M ≠ L) (x : P) (xl : x ∈ L) (xm : x ∈ M) :
        c M ≠ d := by
      intro eq
      apply hd
      exact mem_image.mpr ⟨M, mem_biUnion.mpr ⟨x,xl,mem_erase.mpr
        ⟨ne,mem_filter.mpr ⟨hm,xm⟩⟩⟩,eq⟩
    refine ⟨fun M => if M = L then d else c M, ?_⟩
    intro B hb C hC x xb xc eq
    by_cases u : B = L <;> by_cases v : C = L <;> simp only [u,v,ite_true,ite_false] at eq
    · exact u.trans v.symm
    · exact (apart C hC v x (u ▸ xb) xc eq.symm).elim
    · exact (apart B hb u x (v ▸ xc) xb eq).elim
    · exact hc _ (mem_erase.mpr ⟨u,hb⟩) _ (mem_erase.mpr ⟨v,hC⟩) _ xb xc eq

/-- No normal form, catalogue, or hypothesis about a symmetry breaker. -/
theorem coverage (F : Fam) (A : Line) (member : A ∈ F) (anchorSize : A.card = 6)
    (number : F.card ≤ 35) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cross : ∀ a ∈ A, ∀ x ∉ A, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    let X := univ \ A
    X.card = 7 ∧ ∃ Z ⊆ ordinary X (F.erase A), Apart Z ∧
      Good X (F.erase A \ Z) ∧ Caps X (ordinary X (F.erase A \ Z)) := by
  let X := univ \ A
  have seven : X.card = 7 := by simp [X,card_sdiff_of_subset (subset_univ A),P,anchorSize]
  have g : Good X (F.erase A) := by
    refine ⟨?_,?_,fun L hl => length L (mem_erase.mp hl).2⟩
    · intro L hl M hm x xl y yl xm ym ne
      by_contra diff
      exact ne (card_le_one.mp (linear L (mem_erase.mp hl).2 M (mem_erase.mp hm).2 diff)
        x (mem_inter.mpr ⟨xl,xm⟩) y (mem_inter.mpr ⟨yl,ym⟩))
    · intro L hl
      have eq : L \ X = L ∩ A := by ext p; simp [X]
      rw [eq]
      exact linear _ (mem_erase.mp hl).2 _ member (mem_erase.mp hl).1
  have num := card_erase_add_one member
  have b := charge g seven (by omega) (by
    intro a ha x hx
    obtain ⟨L,hl,al,xl⟩ := cross a (by simpa [X] using ha) x (mem_sdiff.mp hx).2
    exact ⟨L,mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ xl),hl⟩,al,xl⟩)
  obtain ⟨Z,sub,sz,lim⟩ := reserve g seven b
  exact ⟨seven,Z,sub,sz,restrict g sdiff_subset,lim⟩

theorem color (F : Fam) (A : Line) (member : A ∈ F) (anchorSize : A.card = 6)
    (number : F.card ≤ 35) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cross : ∀ a ∈ A, ∀ x ∉ A, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  obtain ⟨seven,Z,sub,sz,g,lim⟩ := coverage F A member anchorSize number length linear cross
  obtain ⟨c,hc⟩ := reduce _ seven _ g lim
  let R := F.erase A \ Z
  have alt (L : ↥F) (h : L.val ∉ R) : L.val = A ∨ L.val ∈ Z := by
    by_cases e : L.val = A
    · exact Or.inl e
    right
    by_contra n
    exact h (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,L.property⟩,n⟩)
  have avoids (L) (hl : L ∈ Z) (x) (hx : x ∈ L) : x ∉ A :=
    (mem_sdiff.mp ((mem_filter.mp (sub hl)).2 hx)).2
  refine ⟨fun L => if L.val ∈ R then (c L.val).castSucc else 12, ?_⟩
  rintro L M diff ⟨x,hx,hm⟩ eq
  by_cases a : L.val ∈ R <;> by_cases b : M.val ∈ R <;>
    simp only [a,b,ite_true,ite_false] at eq
  · exact diff (Subtype.ext (hc _ a _ b _ hx hm
      (Fin.ext (congrArg (fun z : Fin 13 => z.val) eq))))
  · have v := congrArg Fin.val eq
    have h := (c L.val).isLt
    change (c L.val).val = 12 at v
    omega
  · have v := congrArg Fin.val eq
    have h := (c M.val).isLt
    change 12 = (c M.val).val at v
    omega
  · rcases alt L a with u | u <;> rcases alt M b with v | v
    · exact diff (Subtype.ext (u.trans v.symm))
    · exact avoids _ v _ hm (u ▸ hx)
    · exact avoids _ u _ hx (v ▸ hm)
    · exact diff (Subtype.ext (sz _ u _ v _ hx hm))

/-- Public statement for the two historical complete linear-space buckets. -/
theorem exact34or35 (F : Finset (Finset (Fin 13)))
    (number : F.card = 34 ∨ F.card = 35)
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : Fin 13, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (anchor : ∃ A ∈ F, A.card = 6) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨A,ha,sz⟩ := anchor
  exact color F A ha sz (by omega) length linear
    (fun a h x n => complete a x (fun e => n (e ▸ h)))

end Six

namespace Seven
open Finset
abbrev P := Fin 13
abbrev Line := Finset P
abbrev Fam := Finset Line

structure Good (X : Line) (F : Fam) : Prop where
  pair : ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ L, ∀ y ∈ L, x ∈ M → y ∈ M → x ≠ y → L = M
  inside : ∀ L ∈ F, (L \ X).card ≤ 1
  length : ∀ L ∈ F, 2 ≤ L.card

def ordinary (X : Line) (F : Fam) := F.filter (fun L => L ⊆ X)
def star (F : Fam) (x : P) := F.filter (fun L => x ∈ L)
def width (X L : Line) := (L ∩ X).card
def weight (L : Line) := 1 + L.card.choose 2

private theorem sizes {X F} (g : Good X F) {L} (hl : L ∈ F) :
    1 ≤ width X L ∧ L.card ≤ width X L + 1 := by
  have a := card_sdiff_add_card_inter L X
  have b := g.inside _ hl
  have c := g.length _ hl
  unfold width
  omega

private theorem restrict {X F G} (g : Good X F) (sub : G ⊆ F) : Good X G :=
  ⟨fun L l M m => g.pair L (sub l) M (sub m),
   fun L l => g.inside L (sub l), fun L l => g.length L (sub l)⟩

private theorem budget {α β : Type} [DecidableEq β] (S : Finset α)
    (t : α → Finset β) (U : Finset β) (sub : ∀ a ∈ S, t a ⊆ U)
    (unique : ∀ a ∈ S, ∀ b ∈ S, ∀ y ∈ t a, y ∈ t b → a = b) :
    ∑ a ∈ S, (t a).card ≤ U.card := by
  classical
  rw [← card_biUnion (fun a ha b hb ne =>
    disjoint_left.mpr (fun y ya yb => ne (unique a ha b hb y ya yb)))]
  apply card_le_card
  intro y hy
  obtain ⟨a,ha,ya⟩ := mem_biUnion.mp hy
  exact sub a ha ya

private theorem lower {α : Type} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ a ∈ S, k ≤ f a) : S.card * k ≤ ∑ a ∈ S, f a := by
  simpa using sum_le_sum h

private theorem pairBudget {X F} (g : Good X F) (six : X.card = 6) :
    ∑ L ∈ F, (width X L).choose 2 ≤ 15 := by
  have b := budget F (fun L => (L ∩ X).powersetCard 2) (X.powersetCard 2)
    (by
      intro L _ t ht
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨fun _ hy => (mem_inter.mp (sub hy)).2, sz⟩)
    (by
      intro L hl M hm t lt mt
      obtain ⟨ls,sz⟩ := mem_powersetCard.mp lt
      have ms := (mem_powersetCard.mp mt).1
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < t.card by omega)
      exact g.pair _ hl _ hm _ (mem_inter.mp (ls hx)).1 _ (mem_inter.mp (ls hy)).1
        (mem_inter.mp (ms hx)).1 (mem_inter.mp (ms hy)).1 ne)
  simpa [card_powersetCard, width, six, show Nat.choose 6 2 = 15 by decide] using b

/-- Each ordinary line costs its own slot plus every outside pair on it. -/
theorem charge {X F} (g : Good X F) (six : X.card = 6) (num : F.card ≤ 34)
    (cover : ∀ a ∉ X, ∀ x ∈ X, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    ∑ L ∈ ordinary X F, weight L ≤ 7 := by
  classical
  let pairs := fun L : Line => (L \ X) ×ˢ (L ∩ X)
  have sub : (univ \ X) ×ˢ X ⊆ F.biUnion pairs := by
    rintro ⟨a,x⟩ h
    obtain ⟨ha,hx⟩ := mem_product.mp h
    obtain ⟨L,hl,u,v⟩ := cover _ (mem_sdiff.mp ha).2 _ hx
    exact mem_biUnion.mpr ⟨L,hl,mem_product.mpr
      ⟨mem_sdiff.mpr ⟨u,(mem_sdiff.mp ha).2⟩,mem_inter.mpr ⟨v,hx⟩⟩⟩
  have room : 42 ≤ ∑ L ∈ F, (pairs L).card := by
    have h := (card_le_card sub).trans card_biUnion_le
    simpa [card_product, card_sdiff_of_subset (subset_univ X), P, six] using h
  have each (L) (hl : L ∈ F) :
      (pairs L).card + (if L ⊆ X then weight L else 0) ≤ 1 + (width X L).choose 2 := by
    by_cases h : L ⊆ X
    · simp [pairs, h, sdiff_eq_empty_iff_subset.mpr h, inter_eq_left.mpr h, width, weight]
    · have w : width X L ≤ 6 := (card_le_card inter_subset_right).trans six.le
      have cost : ∀ k : Fin 7, k.val ≤ 1 + k.val.choose 2 := by decide
      have n := cost ⟨width X L,by omega⟩
      have t := Nat.mul_le_mul_right (width X L) (g.inside _ hl)
      simp only [pairs,card_product,ite_eq_right h,add_zero]
      exact (show (L \ X).card * width X L ≤ width X L by simpa using t).trans n
  have total := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at total
  have one : (∑ _L ∈ F, 1) = F.card := by simp
  rw [one] at total
  have b := pairBudget g six
  unfold ordinary
  omega

/-- Set aside at most one disjoint companion for the anchor. -/
theorem reserve {X F} (g : Good X F) (b : ∑ L ∈ ordinary X F, weight L ≤ 7) :
    ∃ Z ⊆ ordinary X F, Z.card ≤ 1 ∧ (ordinary X (F \ Z)).card ≤ 2 ∧
      ∀ L ∈ ordinary X (F \ Z), L.card = 2 := by
  classical
  let S := ordinary X F
  change ∑ L ∈ S, weight L ≤ 7 at b
  have minW (L) (h : L ∈ S) : 2 ≤ weight L := by
    have v := Nat.choose_le_choose 2 (g.length L (mem_filter.mp h).1)
    change 1 ≤ L.card.choose 2 at v
    unfold weight
    omega
  have lim := lower S weight 2 minW
  by_cases h : S.Nonempty
  · obtain ⟨B,hB,maxB⟩ := exists_max_image S weight h
    have eq : ordinary X (F \ {B}) = S.erase B := by
      ext M
      simp [ordinary,S,and_comm,and_left_comm]
    refine ⟨{B},singleton_subset_iff.mpr hB,by simp,?_,?_⟩
    · rw [eq]
      have n := card_erase_add_one hB
      omega
    · rw [eq]
      intro L hl
      obtain ⟨ne,ls⟩ := mem_erase.mp hl
      have sz := g.length _ (mem_filter.mp ls).1
      have hi := maxB _ ls
      have sum : weight L + weight B ≤ ∑ M ∈ S, weight M := by
        have sub : {L,B} ⊆ S := by simp [insert_subset_iff,ls,hB]
        simpa [ne] using sum_le_sum_of_subset_of_nonneg (f := weight) sub (by intros; omega)
      by_contra bad
      have v := Nat.choose_le_choose 2 (show 3 ≤ L.card by omega)
      change 3 ≤ L.card.choose 2 at v
      unfold weight at hi sum b
      omega
  · have eq : ordinary X F = ∅ := not_nonempty_iff_eq_empty.mp h
    exact ⟨∅,empty_subset _,by simp,by simp [eq],by simp [eq]⟩

private theorem pencil {X F} (g : Good X F) (S : Fam) (sub : S ⊆ F)
    (a : P) (all : ∀ L ∈ S, a ∈ L) (Y : Line) (ha : a ∉ Y) :
    ∑ L ∈ S, width Y L ≤ Y.card := by
  apply budget S (fun L => L ∩ Y) Y (fun _ _ => inter_subset_right)
  intro L hl M hm y yl ym
  exact g.pair _ (sub hl) _ (sub hm) _ (all _ hl) _ (mem_inter.mp yl).1
    (all _ hm) (mem_inter.mp ym).1 (fun e => ha (e ▸ (mem_inter.mp yl).2))

private theorem columnDegree {X F} (g : Good X F) (six : X.card = 6)
    {x} (hx : x ∈ X) :
    (star F x).card ≤ 7 + (star (ordinary X F) x).card := by
  let S := (star F x).filter (fun L => ¬L ⊆ X)
  let Y := univ \ X
  have a := pencil g S (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) x
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) Y (by simp [Y,hx])
  have b := lower S (width Y) 1 (by
    intro L hl
    obtain ⟨y,hy,hyX⟩ := not_subset.mp (mem_filter.mp hl).2
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨mem_univ _,hyX⟩⟩⟩)
  have eq : (star F x).filter (fun L => L ⊆ X) = star (ordinary X F) x := by
    ext L
    simp [star,ordinary,and_comm,and_left_comm]
  have c := card_filter_add_card_filter_not (s := star F x) (fun L => L ⊆ X)
  rw [eq] at c
  change (star (ordinary X F) x).card + S.card = _ at c
  have cy : Y.card = 7 := by simp [Y,card_sdiff_of_subset (subset_univ X),P,six]
  omega

def singles (X : Line) (F : Fam) := F.filter (fun L => width X L = 1)

private theorem anchorDegree {X F} (g : Good X F) (six : X.card = 6) {a} (ha : a ∉ X) :
    (star F a).card * 2 ≤ 6 + (singles X (star F a)).card := by
  have z := pencil g (star F a) (filter_subset _ _) a (fun _ h => (mem_filter.mp h).2) X ha
  have w := lower (star F a) (fun L => width X L + if width X L = 1 then 1 else 0) 2 (by
    intro L hl
    have n := (sizes g (mem_filter.mp hl).1).1
    split <;> omega)
  rw [sum_add_distrib, ← sum_filter] at w
  have one : (∑ _L ∈ singles X (star F a), 1) = (singles X (star F a)).card := by simp
  change _ ≤ (∑ L ∈ star F a, width X L) + (∑ _L ∈ singles X (star F a), 1) at w
  rw [one] at w
  omega

private theorem singlesCap {X F} (g : Good X F) {a} (ha : a ∉ X)
    (Y : Line) (sub : Y ⊆ X)
    (hits : ∀ L ∈ singles X (star F a), ∃ y ∈ L, y ∈ Y) :
    (singles X (star F a)).card ≤ Y.card := by
  let S := singles X (star F a)
  have h := pencil g S (fun _ l => (mem_filter.mp (mem_filter.mp l).1).1)
    a (fun _ l => (mem_filter.mp (mem_filter.mp l).1).2) Y (fun t => ha (sub t))
  have w := lower S (width Y) 1 (by
    intro L hl
    obtain ⟨y,hy,hyY⟩ := hits _ hl
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hyY⟩⟩)
  change S.card ≤ _
  omega

def neighbours (F : Fam) (L : Line) := L.biUnion (fun x => (star F x).erase L)

private theorem conflicts {X F} (g : Good X F) {L} (hl : L ∈ F) (p q : ℕ)
    (out : ∀ x ∈ L, x ∈ X → (star F x).card ≤ p + 1)
    (inn : ∀ a ∈ L, a ∉ X → (star F a).card ≤ q + 1) :
    (neighbours F L).card ≤ width X L * p + q := by
  let t := fun x => (star F x).erase L
  have cap (Y : Line) (sub : Y ⊆ L) (b : ℕ) (h : ∀ x ∈ Y, (star F x).card ≤ b+1) :
      (Y.biUnion t).card ≤ Y.card * b := by
    have small (x) (hx : x ∈ Y) : (t x).card ≤ b := by
      have j := card_erase_add_one (show L ∈ star F x from mem_filter.mpr ⟨hl,sub hx⟩)
      have k := h x hx
      unfold t
      omega
    have u := card_biUnion_le.trans (sum_le_sum small)
    simpa using u
  have h₁ := cap (L ∩ X) inter_subset_left p
    (fun _ h => out _ (mem_inter.mp h).1 (mem_inter.mp h).2)
  have h₂ := cap (L \ X) sdiff_subset q
    (fun _ h => inn _ (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
  have h₃ := Nat.mul_le_mul_right q (g.inside L hl)
  have sub : neighbours F L ⊆ (L ∩ X).biUnion t ∪ (L \ X).biUnion t := by
    intro M hm
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp hm
    by_cases h : x ∈ X
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨hx,h⟩,ht⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,h⟩,ht⟩)
  have h₄ := (card_le_card sub).trans (card_union_le _ _)
  unfold width
  omega

/-- Peel a cross pair at a column of *minimum* ordinary degree. -/
private theorem peelPair {X F} (g : Good X F) (six : X.card = 6)
    (few : (ordinary X F).card ≤ 2) (two : ∀ L ∈ ordinary X F, L.card = 2)
    (hne : (singles X F).Nonempty) :
    ∃ L ∈ F, (neighbours F L).card ≤ 11 := by
  classical
  let O := ordinary X F
  let r := fun x => (star O x).card
  let cols := (singles X F).biUnion (fun L => L ∩ X)
  have non : cols.Nonempty := by
    obtain ⟨L,hl⟩ := hne
    have pos := (sizes g (mem_filter.mp hl).1).1
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,mem_biUnion.mpr ⟨L,hl,hx⟩⟩
  obtain ⟨x,hx,minx⟩ := exists_min_image cols r non
  obtain ⟨L,hls,xl⟩ := mem_biUnion.mp hx
  obtain ⟨hl,one⟩ := mem_filter.mp hls
  have rx : r x ≤ 2 := (card_le_card (filter_subset _ _)).trans few
  have inner (a : P) (ha : a ∉ X) : (star F a).card ≤ 6 - r x := by
    have z (Y : Line) (sub : Y ⊆ X) (big : ∀ y ∈ X, r x ≤ r y → y ∈ Y) :
        (singles X (star F a)).card ≤ Y.card := by
      apply singlesCap g ha Y sub
      intro M hm
      obtain ⟨ms,single⟩ := mem_filter.mp hm
      have mf := (mem_filter.mp ms).1
      obtain ⟨y,hy⟩ := card_pos.mp (sizes g mf).1
      have c : y ∈ cols := mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mf,single⟩,hy⟩
      exact ⟨y,(mem_inter.mp hy).1,big y (mem_inter.mp hy).2 (minx _ c)⟩
    have n := anchorDegree g six ha
    by_cases zero : r x = 0
    · have b := z X (fun _ h => h) (fun _ h _ => h)
      omega
    by_cases first : r x = 1
    · let Y := O.biUnion id
      have sub : Y ⊆ X := by
        intro y hy
        obtain ⟨M,hm,ym⟩ := mem_biUnion.mp hy
        exact (mem_filter.mp hm).2 ym
      have b := z Y sub (by
        intro y _ ge
        obtain ⟨M,hm⟩ := card_pos.mp (show 0 < (star O y).card from show 0 < r y by omega)
        exact mem_biUnion.mpr ⟨M,(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩)
      have cy : Y.card ≤ O.card * 2 := card_biUnion_le.trans_eq (sum_const_nat two)
      change O.card ≤ 2 at few
      omega
    · have twoX : r x = 2 := by omega
      obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (star O x).card from show 0 < r x by omega)
      have bo := (mem_filter.mp hB).1
      have b := z B (mem_filter.mp bo).2 (by
        intro y _ ge
        have eq : star O y = O := eq_of_subset_of_card_le (filter_subset _ _) (by
          change O.card ≤ r y
          change O.card ≤ 2 at few
          omega)
        exact (mem_filter.mp (show B ∈ star O y from eq.symm ▸ bo)).2)
      have sz := two B bo
      omega
  refine ⟨L,hl,?_⟩
  have k := conflicts g hl (6+r x) (5-r x) (by
    intro y yl yo
    have eq : y = x := card_le_one.mp one.le y (mem_inter.mpr ⟨yl,yo⟩) x xl
    subst y
    have n := columnDegree g six yo
    change (star F x).card ≤ 7 + r x at n
    omega) (by
    intro a _ ha
    have n := inner a ha
    omega)
  rw [one] at k
  omega

private theorem peelBig {X F} (g : Good X F) (six : X.card = 6) (non : F.Nonempty)
    (big : ∀ L ∈ F, 2 ≤ width X L) :
    ∃ L ∈ F, (neighbours F L).card ≤ 11 := by
  classical
  by_cases h : ∃ L ∈ F, width X L = 2
  · obtain ⟨L,hl,eq⟩ := h
    refine ⟨L,hl,?_⟩
    have k := conflicts g hl 4 2 (by
      intro x _ hx
      have b := pencil g (star F x) (filter_subset _ _) x
        (fun _ l => (mem_filter.mp l).2) (X.erase x) (by simp)
      have w := lower (star F x) (width (X.erase x)) 1 (by
        intro M hm
        obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (big _ (mem_filter.mp hm).1)
        have usePoint (v : P) (hv : v ∈ M ∩ X) (diff : v ≠ x) :
            1 ≤ width (X.erase x) M :=
          card_pos.mpr ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_erase.mpr
            ⟨diff,(mem_inter.mp hv).2⟩⟩⟩
        by_cases e : y = x
        · exact usePoint z hz (by simpa [← e] using ne.symm)
        · exact usePoint y hy e)
      have sz := card_erase_add_one hx
      omega) (by
      intro a _ ha
      have b := pencil g (star F a) (filter_subset _ _) a
        (fun _ l => (mem_filter.mp l).2) X ha
      have w := lower (star F a) (width X) 2 (fun _ l => big _ (mem_filter.mp l).1)
      omega)
    rw [eq] at k
    omega
  · have b := pairBudget g six
    have w := lower F (fun L => (width X L).choose 2) 3 (by
      intro L hl
      have n := big _ hl
      have ne : width X L ≠ 2 := fun e => h ⟨L,hl,e⟩
      exact Nat.choose_le_choose 2 (show 3 ≤ width X L by omega))
    obtain ⟨L,hl⟩ := non
    refine ⟨L,hl,?_⟩
    have sub : neighbours F L ⊆ F := by
      intro M hm
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hm
      exact (mem_filter.mp (mem_erase.mp hx).2).1
    have t := card_le_card sub
    omega

def Proper (F : Fam) (c : Line → Fin 12) : Prop :=
  ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ L, x ∈ M → c L = c M → L = M

/-- Every nonempty restriction has a line with at most eleven neighbours. -/
theorem greedy (X : Line) (six : X.card = 6) (F : Fam) :
    Good X F → (ordinary X F).card ≤ 2 → (∀ L ∈ ordinary X F, L.card = 2) →
    ∃ c, Proper F c := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    intro g few two
    by_cases non : F.Nonempty
    swap
    · exact ⟨fun _ => 0,by simp [Proper,not_nonempty_iff_eq_empty.mp non]⟩
    have step : ∃ L ∈ F, (neighbours F L).card ≤ 11 := by
      by_cases h : (singles X F).Nonempty
      · exact peelPair g six few two h
      · apply peelBig g six non
        intro L hl
        have pos := (sizes g hl).1
        have ne : width X L ≠ 1 := fun e => h ⟨L,mem_filter.mpr ⟨hl,e⟩⟩
        omega
    obtain ⟨L,hl,small⟩ := step
    have sub : ordinary X (F.erase L) ⊆ ordinary X F := by
      intro M hm
      obtain ⟨m,v⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(mem_erase.mp m).2,v⟩
    obtain ⟨c,hc⟩ := ih _ (erase_ssubset hl) (restrict g (erase_subset _ _))
      ((card_le_card sub).trans few) (fun _ m => two _ (sub m))
    have free : ∃ d : Fin 12, d ∉ (neighbours F L).image c := by
      by_contra! full
      have k := card_le_card (show univ ⊆ (neighbours F L).image c from fun i _ => full i)
      have t := card_image_le (f := c) (s := neighbours F L)
      rw [card_univ,Fintype.card_fin] at k
      omega
    obtain ⟨d,hd⟩ := free
    have apart (M : Line) (hm : M ∈ F) (ne : M ≠ L) (x : P) (xl : x ∈ L) (xm : x ∈ M) :
        c M ≠ d := by
      intro eq
      apply hd
      exact mem_image.mpr ⟨M, mem_biUnion.mpr ⟨x,xl,mem_erase.mpr
        ⟨ne,mem_filter.mpr ⟨hm,xm⟩⟩⟩,eq⟩
    refine ⟨fun M => if M = L then d else c M, ?_⟩
    intro B hb C hC x xb xc eq
    by_cases u : B = L <;> by_cases v : C = L <;> simp only [u,v,ite_true,ite_false] at eq
    · exact u.trans v.symm
    · exact (apart C hC v x (u ▸ xb) xc eq.symm).elim
    · exact (apart B hb u x (v ▸ xc) xb eq).elim
    · exact hc _ (mem_erase.mpr ⟨u,hb⟩) _ (mem_erase.mpr ⟨v,hC⟩) _ xb xc eq

/-- No normal form, catalogue, or hypothesis about a symmetry breaker. -/
theorem coverage (F : Fam) (A : Line) (member : A ∈ F) (seven : A.card = 7)
    (number : F.card ≤ 35) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cross : ∀ a ∈ A, ∀ x ∉ A, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    let X := univ \ A
    X.card = 6 ∧ ∃ Z ⊆ ordinary X (F.erase A), Z.card ≤ 1 ∧
      Good X (F.erase A \ Z) ∧ (ordinary X (F.erase A \ Z)).card ≤ 2 ∧
      ∀ L ∈ ordinary X (F.erase A \ Z), L.card = 2 := by
  let X := univ \ A
  have six : X.card = 6 := by simp [X,card_sdiff_of_subset (subset_univ A),P,seven]
  have g : Good X (F.erase A) := by
    refine ⟨?_,?_,fun L hl => length L (mem_erase.mp hl).2⟩
    · intro L hl M hm x xl y yl xm ym ne
      by_contra diff
      exact ne (card_le_one.mp (linear L (mem_erase.mp hl).2 M (mem_erase.mp hm).2 diff)
        x (mem_inter.mpr ⟨xl,xm⟩) y (mem_inter.mpr ⟨yl,ym⟩))
    · intro L hl
      have eq : L \ X = L ∩ A := by ext p; simp [X]
      rw [eq]
      exact linear _ (mem_erase.mp hl).2 _ member (mem_erase.mp hl).1
  have num := card_erase_add_one member
  have b := charge g six (by omega) (by
    intro a ha x hx
    obtain ⟨L,hl,al,xl⟩ := cross a (by simpa [X] using ha) x (mem_sdiff.mp hx).2
    exact ⟨L,mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ xl),hl⟩,al,xl⟩)
  obtain ⟨Z,sub,sz,few,two⟩ := reserve g b
  exact ⟨six,Z,sub,sz,restrict g sdiff_subset,few,two⟩

theorem color (F : Fam) (A : Line) (member : A ∈ F) (seven : A.card = 7)
    (number : F.card ≤ 35) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cross : ∀ a ∈ A, ∀ x ∉ A, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  obtain ⟨six,Z,sub,sz,g,few,two⟩ := coverage F A member seven number length linear cross
  obtain ⟨c,hc⟩ := greedy _ six _ g few two
  let R := F.erase A \ Z
  have alt (L : ↥F) (h : L.val ∉ R) : L.val = A ∨ L.val ∈ Z := by
    by_cases e : L.val = A
    · exact Or.inl e
    right
    by_contra n
    exact h (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,L.property⟩,n⟩)
  have avoids (L) (hl : L ∈ Z) (x) (hx : x ∈ L) : x ∉ A :=
    (mem_sdiff.mp ((mem_filter.mp (sub hl)).2 hx)).2
  refine ⟨fun L => if L.val ∈ R then (c L.val).castSucc else 12, ?_⟩
  rintro L M diff ⟨x,hx,hm⟩ eq
  by_cases a : L.val ∈ R <;> by_cases b : M.val ∈ R <;>
    simp only [a,b,ite_true,ite_false] at eq
  · exact diff (Subtype.ext (hc _ a _ b _ hx hm
      (Fin.ext (congrArg (fun z : Fin 13 => z.val) eq))))
  · have v := congrArg Fin.val eq
    have h := (c L.val).isLt
    change (c L.val).val = 12 at v
    omega
  · have v := congrArg Fin.val eq
    have h := (c M.val).isLt
    change 12 = (c M.val).val at v
    omega
  · rcases alt L a with u | u <;> rcases alt M b with v | v
    · exact diff (Subtype.ext (u.trans v.symm))
    · exact avoids _ v _ hm (u ▸ hx)
    · exact avoids _ u _ hx (v ▸ hm)
    · exact diff (Subtype.ext (card_le_one.mp sz _ u _ v))

/-- Public statement for the two historical complete linear-space buckets. -/
theorem exact34or35 (F : Finset (Finset (Fin 13)))
    (number : F.card = 34 ∨ F.card = 35)
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : Fin 13, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (anchor : ∃ A ∈ F, A.card = 7) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨A,ha,sz⟩ := anchor
  exact color F A ha sz (by omega) length linear
    (fun a h x n => complete a x (fun e => n (e ▸ h)))

end Seven

namespace EFL13
open Finset
abbrev P := Fin 13
abbrev Row := Finset P
abbrev Family := Finset Row
abbrev Ink := Fin 12

/-- Distinct objects have disjoint sets of possible witnesses. -/
private theorem countVia {α β : Type} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    (has : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (uniq : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, R a b → R a' b → a = a') :
    s.card ≤ t.card := by
  classical
  have pick : ∀ a : ↥s, ∃ b : ↥t, R a.val b.val := by
    intro a
    obtain ⟨b,hb,h⟩ := has a.val a.property
    exact ⟨⟨b,hb⟩,h⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a a' e
    apply Subtype.ext
    exact uniq _ a.property _ a'.property _ (f a).property (hf a) (e ▸ hf a')
  simpa using Fintype.card_le_of_injective f inj

/-- X consists of points off the long line. -/
structure Good (X : Row) (F : Family) : Prop where
  pair : ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ L, ∀ y ∈ L, x ∈ M → y ∈ M → x ≠ y → L = M
  inside : ∀ L ∈ F, ∀ x ∈ L, ∀ y ∈ L, x ∉ X → y ∉ X → x = y
  length : ∀ L ∈ F, 2 ≤ L.card

def Proper (F : Family) (c : Row → Ink) : Prop :=
  ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ L, x ∈ M → c L = c M → L = M

def Column (X : Row) (x : P) (L : Row) : Prop :=
  x ∈ L ∧ ∀ y ∈ L, y ∈ X → y = x

private theorem exterior {X F} (g : Good X F) {L} (hL : L ∈ F) :
    ∃ y ∈ L, y ∈ X := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (g.length _ hL)
  by_cases h : a ∈ X
  · exact ⟨a,ha,h⟩
  by_cases j : b ∈ X
  · exact ⟨b,hb,j⟩
  exact (ne (g.inside _ hL _ ha _ hb h j)).elim

private theorem other {X F} (g : Good X F) {L x} (hL : L ∈ F)
    (h : ¬Column X x L) : ∃ y ∈ X.erase x, y ∈ L := by
  classical
  by_contra! bad
  have onlyX : ∀ y ∈ L, y ∈ X → y = x := by
    intro y hy hyX
    by_contra ne
    exact bad y (mem_erase.mpr ⟨ne,hyX⟩) hy
  obtain ⟨y,hy,hyX⟩ := exterior g hL
  exact h ⟨(onlyX y hy hyX) ▸ hy, onlyX⟩

private theorem initial {X F} (g : Good X F) (hX : X.card ≤ 5)
    (big : ∀ x ∈ X, ∀ L ∈ F, ¬ Column X x L) : ∃ c, Proper F c := by
  classical
  have bound : F.card ≤ (X.powersetCard 2).card := by
    apply countVia F (X.powersetCard 2) (fun L t => t ⊆ L)
    · intro L hL
      obtain ⟨x,hx,hxX⟩ := exterior g hL
      obtain ⟨y,hy,hyL⟩ := other g hL (big x hxX L hL)
      obtain ⟨ne,hyX⟩ := mem_erase.mp hy
      exact ⟨{y,x}, mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hyX,hxX],
        by simp [ne]⟩, by simp [insert_subset_iff, hyL,hx]⟩
    · intro L hL M hM t ht h₁ h₂
      have two := (mem_powersetCard.mp ht).2
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < t.card by omega)
      exact g.pair _ hL _ hM _ (h₁ hx) _ (h₁ hy) (h₂ hx) (h₂ hy) ne
  rw [card_powersetCard] at bound
  have n : F.card ≤ 12 := (bound.trans (Nat.choose_le_choose 2 hX)).trans (by decide)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥F ≤ Fintype.card Ink by simpa [Ink] using n)
  refine ⟨fun L => if h : L ∈ F then f ⟨L,h⟩ else 0, ?_⟩
  intro L hL M hM _ _ _ eq
  simp only [dite_eq_left hL, dite_eq_left hM] at eq
  exact congrArg Subtype.val (f.injective eq)

/-- At most four forbidden choices on each side of the list graph. -/
private theorem lists {α : Type} [Fintype α] (palette : Finset Ink) (bad : α → Finset Ink)
    (hp : 8 ≤ palette.card) (hn : Fintype.card α ≤ palette.card)
    (block : ∀ a, (bad a).card ≤ 4)
    (rev : ∀ d ∈ palette, ∀ s : Finset α, (∀ a ∈ s, d ∈ bad a) → s.card ≤ 4) :
    ∃ f : α → Ink, Function.Injective f ∧ ∀ a, f a ∈ palette \ bad a := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun a => palette \ bad a)).mp
  intro s
  by_cases small : s.card ≤ 4
  · by_cases h : s.Nonempty
    · obtain ⟨a,ha⟩ := h
      have sub : palette \ bad a ⊆ s.biUnion (fun b => palette \ bad b) :=
        fun _ hd => mem_biUnion.mpr ⟨a,ha,hd⟩
      have h₁ := card_le_card sub
      have h₂ := le_card_sdiff (bad a) palette
      have h₃ := block a
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  · have sub : palette ⊆ s.biUnion (fun a => palette \ bad a) := by
      intro d hd
      by_contra miss
      apply small
      apply rev d hd s
      intro a ha
      by_contra free
      exact miss (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hd,free⟩⟩)
    exact ((card_le_univ s).trans hn).trans (card_le_card sub)

private theorem extendColumn {X F} (g : Good X F) (hX : X.card ≤ 5)
    (x : P) (hx : x ∈ X) (N : Family) (hn : ∀ L, L ∈ N ↔ L ∈ F ∧ Column X x L)
    (c : Row → Ink) (hc : Proper (F \ N) c) : ∃ f, Proper F f := by
  classical
  let O := F \ N
  have old (L : Row) (h : L ∈ O) : L ∈ F := (mem_sdiff.mp h).1
  have outside (L : Row) (h : L ∈ O) : ∃ y ∈ X.erase x, y ∈ L :=
    other g (old _ h) (fun h' => (mem_sdiff.mp h).2 ((hn _).mpr ⟨old _ h,h'⟩))
  have newrow (L : ↥N) := (hn _).mp L.property
  have has (L : ↥N) : ∃ p ∈ L.val, p ∉ X := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (g.length _ (newrow L).1)
    by_contra! bad
    exact ne (((newrow L).2.2 _ ha (bad a ha)).trans
      ((newrow L).2.2 _ hb (bad b hb)).symm)
  choose pos hpos hoff using has
  have inj : Function.Injective pos := by
    intro L M eq
    apply Subtype.ext
    exact g.pair _ (newrow L).1 _ (newrow M).1 _ (newrow L).2.1 _ (hpos L)
      (newrow M).2.1 (eq ▸ hpos M) (fun e => hoff L (e ▸ hx))
  have cap : Fintype.card ↥N ≤ 13 - X.card := by
    have ct := countVia (univ : Finset ↥N) (univ \ X) (fun L p => pos L = p)
      (fun L _ => ⟨pos L,mem_sdiff.mpr ⟨mem_univ _,hoff L⟩,rfl⟩)
      (fun _ _ _ _ _ _ eq₁ eq₂ => inj (eq₁.trans eq₂.symm))
    simpa [card_sdiff_of_subset (subset_univ X), P] using ct
  let used (p : P) := (O.filter (fun L => p ∈ L)).image c
  have witness (p : P) (d : Ink) : d ∈ used p ↔ ∃ L ∈ O, p ∈ L ∧ c L = d := by
    simp only [used,mem_image,mem_filter,and_assoc]
  have mx := card_erase_add_one hx
  have bounded (p : P) (hp : p ∉ X.erase x) : (used p).card ≤ (X.erase x).card := by
    apply countVia (used p) (X.erase x) (fun d y => ∃ L ∈ O, p ∈ L ∧ y ∈ L ∧ c L = d)
    · intro d hd
      obtain ⟨L,hL,hpL,cd⟩ := (witness _ _).mp hd
      obtain ⟨y,hy,hyL⟩ := outside _ hL
      exact ⟨y,hy,L,hL,hpL,hyL,cd⟩
    · rintro d _ e _ y hy ⟨L,hL,pl,yl,cl⟩ ⟨M,hM,pm,ym,cm⟩
      have same := g.pair _ (old _ hL) _ (old _ hM) _ pl _ yl pm ym
        (fun h => hp (h ▸ hy))
      exact cl.symm.trans ((congrArg c same).trans cm)
  let palette := univ \ used x
  have room : 13 - X.card ≤ palette.card := by
    have n := bounded x (by simp)
    have enough : 12 - (used x).card ≤ palette.card := by
      simpa [palette, Ink] using le_card_sdiff (used x) (univ : Finset Ink)
    omega
  let bad (L : ↥N) := used (pos L)
  have block (L : ↥N) : (bad L).card ≤ 4 := by
    have small := bounded (pos L) (fun h => hoff L (mem_erase.mp h).2)
    change (used (pos L)).card ≤ 4
    omega
  have rev (d : Ink) (_ : d ∈ palette) (s : Finset ↥N)
      (hs : ∀ L ∈ s, d ∈ bad L) : s.card ≤ 4 := by
    have bound : s.card ≤ (X.erase x).card := by
      apply countVia s (X.erase x) (fun L y => ∃ B ∈ O, pos L ∈ B ∧ y ∈ B ∧ c B = d)
      · intro L hL
        obtain ⟨B,hB,hp,cd⟩ := (witness _ _).mp (hs L hL)
        obtain ⟨y,hy,hyB⟩ := outside _ hB
        exact ⟨y,hy,B,hB,hp,hyB,cd⟩
      · rintro L _ M _ y _ ⟨A,hA,pa,ya,ca⟩ ⟨B,hB,pb,yb,cb⟩
        have eq := hc _ hA _ hB _ ya yb (ca.trans cb.symm)
        exact inj (g.inside _ (old _ hA) _ pa _ (eq ▸ pb) (hoff L) (hoff M))
    omega
  obtain ⟨f,fi,hf⟩ := lists palette bad (by omega) (cap.trans room) block rev
  have separate (L : ↥N) (M : Row) (hM : M ∈ O) (p : P)
      (hl : p ∈ L.val) (hm : p ∈ M) : f L ≠ c M := by
    intro eq
    have taken : f L ∈ used p := (witness _ _).mpr ⟨M,hM,hm,eq.symm⟩
    obtain ⟨avail,free⟩ := mem_sdiff.mp (hf L)
    by_cases he : p ∈ X
    · exact (mem_sdiff.mp avail).2 ((newrow L).2.2 _ hl he ▸ taken)
    · have same := g.inside _ (newrow L).1 _ hl _ (hpos L) he (hoff L)
      exact free (show f L ∈ used (pos L) from same ▸ taken)
  refine ⟨fun L => if h : L ∈ N then f ⟨L,h⟩ else c L, ?_⟩
  intro L hL M hM p pl pm eq
  by_cases a : L ∈ N <;> by_cases b : M ∈ N <;> simp only [a,b,dite_true,dite_false] at eq
  · exact congrArg Subtype.val (fi eq)
  · exact (separate ⟨L,a⟩ M (mem_sdiff.mpr ⟨hM,b⟩) p pl pm eq).elim
  · exact (separate ⟨M,b⟩ L (mem_sdiff.mpr ⟨hL,a⟩) p pm pl eq.symm).elim
  · exact hc _ (mem_sdiff.mpr ⟨hL,a⟩) _ (mem_sdiff.mpr ⟨hM,b⟩) p pl pm eq

theorem offAnchor (X : Row) (hX : X.card ≤ 5) (F : Family) :
    Good X F → ∃ c, Proper F c := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    intro g
    by_cases big : ∀ x ∈ X, ∀ L ∈ F, ¬ Column X x L
    · exact initial g hX big
    push Not at big
    obtain ⟨x,hx,L,hL,col⟩ := big
    let N := F.filter (Column X x)
    have hn (M) : M ∈ N ↔ M ∈ F ∧ Column X x M := mem_filter
    have strict : F \ N ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
      intro eq
      have bad : L ∈ F \ N := eq.symm ▸ hL
      exact (mem_sdiff.mp bad).2 ((hn _).mpr ⟨hL,col⟩)
    have sub : F \ N ⊆ F := sdiff_subset
    have good : Good X (F \ N) :=
      ⟨fun A hA B hB => g.pair A (sub hA) B (sub hB),
       fun A hA => g.inside A (sub hA), fun A hA => g.length A (sub hA)⟩
    obtain ⟨c,hc⟩ := ih _ strict good
    exact extendColumn g hX x hx N hn c hc

/-- Coverage for arbitrary labels and any number of lines. -/
theorem coverage (F : Finset (Finset (Fin 13))) (A : Finset (Fin 13))
    (member : A ∈ F) (long : 8 ≤ A.card)
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1) :
    (univ \ A).card ≤ 5 ∧ Good (univ \ A) (F.erase A) := by
  have small : (univ \ A).card ≤ 5 := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    omega
  refine ⟨small, ?_, ?_, fun L hL => length L (mem_erase.mp hL).2⟩
  · intro L hL M hM x hx y hy xm ym ne
    by_contra diff
    exact ne (card_le_one.mp (linear L (mem_erase.mp hL).2 M (mem_erase.mp hM).2 diff)
      x (mem_inter.mpr ⟨hx,xm⟩) y (mem_inter.mpr ⟨hy,ym⟩))
  · intro L hL x hx y hy xa ya
    have h := linear _ (mem_erase.mp hL).2 _ member (mem_erase.mp hL).1
    exact card_le_one.mp h x (mem_inter.mpr ⟨hx,by simpa using xa⟩)
      y (mem_inter.mpr ⟨hy,by simpa using ya⟩)

/-- Fully stated line colouring, without catalogue or completeness hypotheses. -/
theorem color (F : Finset (Finset (Fin 13)))
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (anchor : ∃ A ∈ F, 8 ≤ A.card) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨A,hA,len⟩ := anchor
  obtain ⟨small,g⟩ := coverage F A hA len length linear
  obtain ⟨f,hf⟩ := offAnchor _ small _ g
  refine ⟨fun L => if L.val = A then 12 else (f L.val).castSucc, ?_⟩
  rintro L M diff ⟨x,hx,hm⟩ eq
  by_cases a : L.val = A <;> by_cases b : M.val = A <;>
    simp only [a,b,ite_true,ite_false] at eq
  · exact diff (Subtype.ext (a.trans b.symm))
  · have v := congrArg Fin.val eq
    have h := (f M.val).isLt
    change 12 = (f M.val).val at v
    omega
  · have v := congrArg Fin.val eq
    have h := (f L.val).isLt
    change (f L.val).val = 12 at v
    omega
  · apply diff
    apply Subtype.ext
    exact hf _ (mem_erase.mpr ⟨a,L.property⟩) _ (mem_erase.mpr ⟨b,M.property⟩) _ hx hm
      (Fin.ext (congrArg (fun z : Fin 13 => z.val) eq))

end EFL13

theorem longLine13 (F : Finset (Finset (Fin 13)))
    (number : F.card ≤ 35)
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : Fin 13, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (anchor : ∃ A ∈ F, 6 ≤ A.card) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨A,ha,sz⟩ := anchor
  have cross : ∀ a ∈ A, ∀ x ∉ A, ∃ L ∈ F, a ∈ L ∧ x ∈ L :=
    fun a h x n => complete a x (fun e => n (e ▸ h))
  by_cases six : A.card = 6
  · exact Six.color F A ha six number length linear cross
  by_cases seven : A.card = 7
  · exact Seven.color F A ha seven number length linear cross
  exact EFL13.color F length linear ⟨A,ha,by omega⟩

