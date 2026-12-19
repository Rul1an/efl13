module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
@[expose] public section

namespace Seven36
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
theorem charge {X F} (g : Good X F) (six : X.card = 6) (num : F.card ≤ 35)
    (cover : ∀ a ∉ X, ∀ x ∈ X, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    ∑ L ∈ ordinary X F, weight L ≤ 8 := by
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

/-- Bounds preserved when lines are deleted from the family to be coloured. -/
structure Light (X : Line) (S : Fam) : Prop where
  few : S.card ≤ 3
  total : ∑ L ∈ S, L.card ≤ 6
  support : (S.biUnion id).card ≤ 5

private theorem Light.mono {X S T} (h : Light X T) (sub : S ⊆ T) : Light X S := by
  refine ⟨(card_le_card sub).trans h.few, ?_, ?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg sub (by intros; omega)).trans h.total
  · apply (card_le_card ?_).trans h.support
    intro x hx
    obtain ⟨L,hl,xl⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨L,sub hl,xl⟩

private theorem Light.small {X S} (few : S.card ≤ 2)
    (two : ∀ L ∈ S, L.card = 2) : Light X S := by
  have total : ∑ L ∈ S, L.card = S.card * 2 := sum_const_nat two
  have support : (S.biUnion id).card ≤ ∑ L ∈ S, L.card := card_biUnion_le
  exact ⟨by omega,by omega,by omega⟩

/-- At charge eight one can still reserve a companion so that the residual
ordinary lines have at most six incidences, supported on at most five points. -/
theorem reserve {X F} (g : Good X F) (six : X.card = 6)
    (b : ∑ L ∈ ordinary X F, weight L ≤ 8) :
    ∃ Z ⊆ ordinary X F, Z.card ≤ 1 ∧ Light X (ordinary X (F \ Z)) := by
  classical
  let S := ordinary X F
  change ∑ L ∈ S, weight L ≤ 8 at b
  have bound (L) (h : L ∈ S) : 2 ≤ L.card ∧ L.card ≤ 6 :=
    ⟨g.length L (mem_filter.mp h).1,(card_le_card (mem_filter.mp h).2).trans six.le⟩
  have costs (L) (h : L ∈ S) : L.card ≤ weight L ∧ (3 ≤ L.card → 4 ≤ weight L) := by
    obtain ⟨lo,hi⟩ := bound L h
    have calcFin : ∀ k : Fin 7, k.val ≤ 1 + k.val.choose 2 ∧
        (3 ≤ k.val → 4 ≤ 1 + k.val.choose 2) := by decide
    exact calcFin ⟨L.card,by omega⟩
  have twoCost (L) (h : L ∈ S) : 2 ≤ weight L := (bound L h).1.trans (costs L h).1
  have count := lower S weight 2 twoCost
  have erased (B : Line) : ordinary X (F \ {B}) = S.erase B := by
    ext L
    simp [ordinary,S,and_comm,and_left_comm]
  by_cases large : ∃ B ∈ S, 3 ≤ B.card
  · obtain ⟨B,hB,large⟩ := large
    refine ⟨{B},singleton_subset_iff.mpr hB,by simp,?_⟩
    rw [erased]
    have wB := (costs B hB).2 large
    have split := sum_erase_add (f := weight) _ hB
    have c := lower (S.erase B) weight 2 (fun L hl => twoCost L (mem_erase.mp hl).2)
    have t : ∑ L ∈ S.erase B, L.card ≤ ∑ L ∈ S.erase B, weight L :=
      sum_le_sum (fun L hl => (costs L (mem_erase.mp hl).2).1)
    have u : ((S.erase B).biUnion id).card ≤ ∑ L ∈ S.erase B, L.card := card_biUnion_le
    exact ⟨by omega,by omega,by omega⟩
  · have allTwo (L) (h : L ∈ S) : L.card = 2 := by
      have lo := (bound L h).1
      by_contra n
      exact large ⟨L,h,by omega⟩
    by_cases small : S.card ≤ 2
    · exact ⟨∅,empty_subset _,by simp,by simpa using Light.small (X := X) small allTwo⟩
    have some : S.Nonempty := card_pos.mp (by omega)
    by_cases three : S.card ≤ 3
    · obtain ⟨B,hB⟩ := some
      refine ⟨{B},singleton_subset_iff.mpr hB,by simp,?_⟩
      rw [erased]
      have c := card_erase_add_one hB
      exact Light.small (by omega) (fun L hl => allTwo L (mem_erase.mp hl).2)
    have four : S.card = 4 := by omega
    have meeting : ∃ L ∈ S, ∃ M ∈ S, L ≠ M ∧ (L ∩ M).Nonempty := by
      by_contra! h
      have disj : (↑S : Set Line).PairwiseDisjoint id := by
        intro L hl M hm ne
        exact disjoint_iff_inter_eq_empty.mpr (h L hl M hm ne)
      have total : ∑ L ∈ S, L.card = S.card * 2 := sum_const_nat allTwo
      have cap : (S.biUnion id).card ≤ X.card := card_le_card (by
        intro x hx
        obtain ⟨L,hl,xl⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hl).2 xl)
      rw [card_biUnion disj,show (∑ L ∈ S, (id L).card) = _ from total] at cap
      omega
    obtain ⟨L,hL,M,hM,ne,meet⟩ := meeting
    have pairCard : ({L,M} : Fam).card = 2 := by simp [ne]
    have pairSub : ({L,M} : Fam) ⊆ S := by simp [insert_subset_iff,hL,hM]
    have more : (S \ {L,M}).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset pairSub,four,pairCard]
      decide
    obtain ⟨B,hB⟩ := more
    obtain ⟨bS,bSep⟩ := mem_sdiff.mp hB
    let T := S.erase B
    have tc : T.card = 3 := by
      have n := card_erase_add_one bS
      change (S.erase B).card = 3
      omega
    refine ⟨{B},singleton_subset_iff.mpr bS,by simp,?_⟩
    rw [erased]
    change Light X T
    let U := T \ {L,M}
    have pT : ({L,M} : Fam) ⊆ T := by
      intro N hn
      exact mem_erase.mpr ⟨fun e => bSep (e ▸ hn),pairSub hn⟩
    have uc : U.card = 1 := by rw [show U = T \ {L,M} from rfl,card_sdiff_of_subset pT,tc,pairCard]
    have sizesT (N) (hn : N ∈ T) : N.card = 2 := allTwo N (mem_erase.mp hn).2
    have totT : ∑ N ∈ T, N.card = T.card * 2 := sum_const_nat sizesT
    have totU : ∑ N ∈ U, N.card = U.card * 2 :=
      sum_const_nat (fun N hn => sizesT N (mem_sdiff.mp hn).1)
    have uCap : (U.biUnion id).card ≤ ∑ N ∈ U, N.card := card_biUnion_le
    have unionCap : (L ∪ M).card ≤ 3 := by
      have t := card_union_add_card_inter L M
      have a := allTwo L hL
      have b := allTwo M hM
      have c := card_pos.mpr meet
      omega
    have sub : T.biUnion id ⊆ (L ∪ M) ∪ U.biUnion id := by
      intro x hx
      obtain ⟨N,hn,xn⟩ := mem_biUnion.mp hx
      by_cases yes : N ∈ ({L,M} : Fam)
      · apply mem_union_left
        rcases mem_insert.mp yes with h | h
        · exact mem_union_left _ (h ▸ xn)
        · exact mem_union_right _ ((mem_singleton.mp h) ▸ xn)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨N,mem_sdiff.mpr ⟨hn,yes⟩,xn⟩)
    have capT := (card_le_card sub).trans (card_union_le _ _)
    exact ⟨tc.le,by omega,by omega⟩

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

private theorem incidence (Y : Line) (S : Fam) :
    ∑ y ∈ Y, (star S y).card = ∑ L ∈ S, width Y L := by
  classical
  have eq (L : Line) : L ∩ Y = Y.filter (fun y => y ∈ L) := by ext; simp [and_comm]
  simp only [star,width,eq,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

/-- Peel a cross pair at a column of minimum ordinary degree. -/
private theorem peelPair {X F} (g : Good X F) (six : X.card = 6)
    (light : Light X (ordinary X F)) (hne : (singles X F).Nonempty) :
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
  have few : O.card ≤ 3 := light.few
  have rx : r x ≤ O.card := card_le_card (filter_subset _ _)
  let Y := X.filter (fun y => r x ≤ r y)
  have ySub : Y ⊆ X := filter_subset _ _
  have inner (a : P) (ha : a ∉ X) : (star F a).card ≤ 6 - r x := by
    have singleBound : (singles X (star F a)).card ≤ Y.card := by
      apply singlesCap g ha Y ySub
      intro M hm
      obtain ⟨ms,single⟩ := mem_filter.mp hm
      have mf := (mem_filter.mp ms).1
      obtain ⟨y,hy⟩ := card_pos.mp (sizes g mf).1
      have col : y ∈ cols := mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mf,single⟩,hy⟩
      exact ⟨y,(mem_inter.mp hy).1,mem_filter.mpr ⟨(mem_inter.mp hy).2,minx _ col⟩⟩
    have n := anchorDegree g six ha
    by_cases zero : r x = 0
    · have b := card_le_card ySub
      omega
    by_cases first : r x = 1
    · have sub : Y ⊆ O.biUnion id := by
        intro y hy
        have deg := (mem_filter.mp hy).2
        obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (star O y).card from show 0 < r y by omega)
        exact mem_biUnion.mpr ⟨B,(mem_filter.mp hB).1,(mem_filter.mp hB).2⟩
      have b := (card_le_card sub).trans light.support
      omega
    by_cases second : r x = 2
    · have sum := lower Y r 2 (by
        intro y hy
        have h := (mem_filter.mp hy).2
        omega)
      have cap : ∑ y ∈ Y, r y ≤ 6 := by
        change ∑ y ∈ Y, (star O y).card ≤ 6
        rw [incidence]
        exact (sum_le_sum (fun L _ => card_le_card (show L ∩ Y ⊆ L from inter_subset_left))).trans
          light.total
      omega
    · have three : r x = 3 := by omega
      obtain ⟨B,hB,C,hC,ne⟩ := one_lt_card.mp (show 1 < O.card by omega)
      have full (y) (hy : y ∈ Y) : star O y = O := by
        have d := (mem_filter.mp hy).2
        exact eq_of_subset_of_card_le (filter_subset _ _) (show O.card ≤ r y by omega)
      have b : Y.card ≤ 1 := card_le_one.mpr (by
        intro y hy z hz
        have point (p) (hp : p ∈ Y) (Q) (hq : Q ∈ O) : p ∈ Q :=
          (mem_filter.mp (show Q ∈ star O p from (full p hp).symm ▸ hq)).2
        by_contra diff
        exact ne (g.pair _ (mem_filter.mp hB).1 _ (mem_filter.mp hC).1 _ (point y hy B hB)
          _ (point z hz B hB) (point y hy C hC) (point z hz C hC) diff))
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
    Good X F → Light X (ordinary X F) →
    ∃ c, Proper F c := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    intro g light
    by_cases non : F.Nonempty
    swap
    · exact ⟨fun _ => 0,by simp [Proper,not_nonempty_iff_eq_empty.mp non]⟩
    have step : ∃ L ∈ F, (neighbours F L).card ≤ 11 := by
      by_cases h : (singles X F).Nonempty
      · exact peelPair g six light h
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
      (light.mono sub)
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
    (number : F.card ≤ 36) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cross : ∀ a ∈ A, ∀ x ∉ A, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    let X := univ \ A
    X.card = 6 ∧ ∃ Z ⊆ ordinary X (F.erase A), Z.card ≤ 1 ∧
      Good X (F.erase A \ Z) ∧ Light X (ordinary X (F.erase A \ Z)) := by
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
  obtain ⟨Z,sub,sz,light⟩ := reserve g six b
  exact ⟨six,Z,sub,sz,restrict g sdiff_subset,light⟩

theorem color (F : Fam) (A : Line) (member : A ∈ F) (seven : A.card = 7)
    (number : F.card ≤ 36) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cross : ∀ a ∈ A, ∀ x ∉ A, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  classical
  obtain ⟨six,Z,sub,sz,g,light⟩ := coverage F A member seven number length linear cross
  obtain ⟨c,hc⟩ := greedy _ six _ g light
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

/-- Public statement for complete thirteen-point spaces with exactly 36 lines. -/
theorem exact36 (F : Finset (Finset (Fin 13)))
    (number : F.card = 36)
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : Fin 13, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (anchor : ∃ A ∈ F, A.card = 7) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨A,ha,sz⟩ := anchor
  exact color F A ha sz (by omega) length linear
    (fun a h x n => complete a x (fun e => n (e ▸ h)))

end Seven36
