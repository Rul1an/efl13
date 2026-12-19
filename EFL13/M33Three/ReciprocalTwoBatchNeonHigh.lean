module
public import EFL13.M33Three.ReciprocalReserveJoin
@[expose] public section

/-!
# High-Color Join for Two Possibly Mixed Rows and One Pure Row (NEON-HALL-4650)

Formalizes the common high-color argument (colors 9..12) for 46, 48, and 50 lines from
`outputs/subagent-46-333plus/RESULTAAT.md` ("Vier hoge kleuren"), generalizing `joinThree`
in `EFL13.M33Three.ReciprocalReserveJoin` to two possibly mixed rows `A, B` and a pure row `C`.

- `PureRow A`: exclusively pairs (`L.card = 2`), at most 4.
- `MixedRow A`: 1 triple and at most 2 pairs, or 2 triples and no pairs.
- `HighRow A`: `PureRow A ∨ MixedRow A` (proved equivalent in `highRow_iff_weight` to
  `(∀ L ∈ A, L.card = 2 ∨ L.card = 3) ∧ ∑ L ∈ A, (L.card - 1) ≤ 4`).
- `hallFourRare` & `extendPureThird`: colors the final pure row `C` via Hall once `A ∪ B`
  is properly high-colored with mutually distinct colors on all triples.
- `precolorMixedTwo`: constructs such a triple-distinct high precoloring on `A ∪ B`.
- `joinMixedThree` & `joinMixedThree_weight`: full high-color join on `A ∪ B ∪ C`.
-/

namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset

/-- A pure high row consists exclusively of pairs (size-2 lines), at most four. -/
def PureRow (A : Family) : Prop :=
  (∀ L ∈ A, L.card = 2) ∧ A.card ≤ 4

/-- A mixed high row has either one triple and at most two pairs, or two triples and no pairs. -/
def MixedRow (A : Family) : Prop :=
  (∀ L ∈ A, L.card = 2 ∨ L.card = 3) ∧
  (((A.filter (fun L => L.card = 3)).card = 1 ∧ (A.filter (fun L => L.card = 2)).card ≤ 2) ∨
   ((A.filter (fun L => L.card = 3)).card = 2 ∧ (A.filter (fun L => L.card = 2)).card = 0))

/-- A possibly mixed high row: either pure or mixed. -/
def HighRow (A : Family) : Prop :=
  PureRow A ∨ MixedRow A

theorem highRow_partition {A : Family} (hsz : ∀ L ∈ A, L.card = 2 ∨ L.card = 3) :
    A.card = (A.filter (fun L => L.card = 3)).card + (A.filter (fun L => L.card = 2)).card ∧
    ∑ L ∈ A, (L.card - 1) =
      2 * (A.filter (fun L => L.card = 3)).card + (A.filter (fun L => L.card = 2)).card := by
  let A3 := A.filter (fun L => L.card = 3)
  let A2 := A.filter (fun L => L.card = 2)
  have hdisj : Disjoint A3 A2 := by
    refine disjoint_left.mpr ?_
    intro L h3 h2
    have c3 := (mem_filter.mp h3).2
    have c2 := (mem_filter.mp h2).2
    omega
  have hunion : A = A3 ∪ A2 := by
    ext L
    simp only [A3, A2, mem_union, mem_filter]
    constructor
    · intro hL
      rcases hsz L hL with h2 | h3
      · exact Or.inr ⟨hL, h2⟩
      · exact Or.inl ⟨hL, h3⟩
    · rintro (⟨hL, _⟩ | ⟨hL, _⟩) <;> exact hL
  constructor
  · show A.card = A3.card + A2.card
    rw [hunion, card_union_of_disjoint hdisj]
  · show ∑ L ∈ A, (L.card - 1) = 2 * A3.card + A2.card
    rw [hunion, sum_union hdisj]
    have s3 : ∑ L ∈ A3, (L.card - 1) = 2 * A3.card := by
      have hcongr : ∑ L ∈ A3, (L.card - 1) = ∑ _L ∈ A3, 2 :=
        sum_congr rfl fun L hL => by have := (mem_filter.mp hL).2; omega
      rw [hcongr, sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ L ∈ A2, (L.card - 1) = A2.card := by
      have hcongr : ∑ L ∈ A2, (L.card - 1) = ∑ _L ∈ A2, 1 :=
        sum_congr rfl fun L hL => by have := (mem_filter.mp hL).2; omega
      rw [hcongr, sum_const, smul_eq_mul, mul_one]
    rw [s3, s2]

theorem highRow_iff_weight (A : Family) :
    HighRow A ↔ (∀ L ∈ A, L.card = 2 ∨ L.card = 3) ∧ ∑ L ∈ A, (L.card - 1) ≤ 4 := by
  constructor
  · rintro (⟨h2, hcard⟩ | ⟨hsz, hcases⟩)
    · have hsz : ∀ L ∈ A, L.card = 2 ∨ L.card = 3 := fun L hL => Or.inl (h2 L hL)
      refine ⟨hsz, ?_⟩
      have hsum : ∑ L ∈ A, (L.card - 1) = A.card := by
        have hcongr : ∑ L ∈ A, (L.card - 1) = ∑ _L ∈ A, 1 :=
          sum_congr rfl fun L hL => by have := h2 L hL; omega
        rw [hcongr, sum_const, smul_eq_mul, mul_one]
      omega
    · refine ⟨hsz, ?_⟩
      have hpart := (highRow_partition hsz).2
      rcases hcases with ⟨h3, h2⟩ | ⟨h3, h2⟩ <;> omega
  · rintro ⟨hsz, hwt⟩
    obtain ⟨hcard, hpart⟩ := highRow_partition hsz
    set t := (A.filter (fun L => L.card = 3)).card with ht
    set p := (A.filter (fun L => L.card = 2)).card with hp
    have ht_le : t ≤ 2 := by omega
    by_cases ht0 : t = 0
    · left
      refine ⟨?_, by omega⟩
      intro L hL
      rcases hsz L hL with h2 | h3
      · exact h2
      · exfalso
        have hpos : 0 < t := card_pos.mpr ⟨L, mem_filter.mpr ⟨hL, h3⟩⟩
        omega
    · right
      refine ⟨hsz, ?_⟩
      by_cases ht1 : t = 1
      · exact Or.inl ⟨ht1, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩

theorem highRow_card_le_four {A : Family} (hA : HighRow A) :
    A.card ≤ 4 ∧ ∀ L ∈ A, L.card ≤ 3 := by
  obtain ⟨hsz, hwt⟩ := (highRow_iff_weight A).mp hA
  obtain ⟨hcard, hpart⟩ := highRow_partition hsz
  refine ⟨by omega, fun L hL => ?_⟩
  rcases hsz L hL with h2 | h3 <;> omega

/-! ### Part 1: Pure third row via Hall -/

theorem hallFourRare {ι : Type} [DecidableEq ι] (S : Finset ι) (hs : S.card ≤ 4)
    (x y : ι → Fin 13 → Prop)
    (xp : ∀ i ∈ S, ∀ u v, x i u → x i v → u = v)
    (yp : ∀ i ∈ S, ∀ u v, y i u → y i v → u = v)
    (rare : ∀ u v, u ≠ v → ∀ i ∈ S, ∀ j ∈ S, x i u → y i v → x j u → y j v → i = j)
    (cap : ∀ u,
      ((∀ i ∈ S, ∀ j ∈ S, x i u → x j u → i = j) ∧
       (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, y i u → y j u → y k u → i = j ∨ i = k ∨ j = k)) ∨
      ((∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, x i u → x j u → x k u → i = j ∨ i = k ∨ j = k) ∧
       (∀ i ∈ S, ∀ j ∈ S, y i u → y j u → i = j))) :
    ∃ f : ι → Fin 13, Set.InjOn f (↑S : Set ι) ∧
      ∀ i ∈ S, 9 ≤ (f i).val ∧ ¬ x i (f i) ∧ ¬ y i (f i) := by
  classical
  let H : Line := univ.filter (fun u => 9 ≤ u.val)
  have hH : H.card = 4 := by decide +kernel
  let avail := fun i : ↥S => H.filter (fun u => ¬ x i.val u ∧ ¬ y i.val u)
  have hall (V : Finset ↥S) : V.card ≤ (V.biUnion avail).card := by
    by_contra! hlt
    let D := H \ V.biUnion avail
    have hd_sum : 4 ≤ D.card + (V.biUnion avail).card := by
      have h1 := card_sdiff_add_card_inter H (V.biUnion avail)
      have h2 := card_le_card (inter_subset_right : H ∩ V.biUnion avail ⊆ V.biUnion avail)
      unfold D
      omega
    have hV_le : V.card ≤ 4 := (card_le_univ V).trans (by simpa using hs)
    have hD_le4 : D.card ≤ 4 := (card_le_card sdiff_subset).trans (by omega)
    have blocked (i : ↥S) (hi : i ∈ V) (u : Fin 13) (hu : u ∈ D) : x i.val u ∨ y i.val u := by
      obtain ⟨hl, hmiss⟩ := mem_sdiff.mp hu
      by_contra! hno
      exact hmiss (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hl, hno⟩⟩)
    obtain ⟨i0, hi0⟩ := card_pos.mp (show 0 < V.card by omega)
    have hD_le2 : D.card ≤ 2 := by
      have hsub : D ⊆ D.filter (x i0.val) ∪ D.filter (y i0.val) := by
        intro u hu
        rcases blocked i0 hi0 u hu with hx | hy
        · exact mem_union_left _ (mem_filter.mpr ⟨hu, hx⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hu, hy⟩)
      have hx1 : (D.filter (x i0.val)).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
        xp _ i0.property u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
      have hy1 : (D.filter (y i0.val)).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
        yp _ i0.property u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hx1 hy1))
    by_cases hD_big : 1 < D.card
    · obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hD_big
      have hsub : V ⊆
          V.filter (fun j => x j.val u ∧ y j.val v) ∪
          V.filter (fun j => x j.val v ∧ y j.val u) := by
        intro j hj
        rcases blocked j hj u hu with hxu | hyu
        · have hyv : y j.val v :=
            (blocked j hj v hv).resolve_left (fun hxv => huv (xp _ j.property u v hxu hxv))
          exact mem_union_left _ (mem_filter.mpr ⟨hj, hxu, hyv⟩)
        · have hxv : x j.val v :=
            (blocked j hj v hv).resolve_right (fun hyv => huv (yp _ j.property u v hyu hyv))
          exact mem_union_right _ (mem_filter.mpr ⟨hj, hxv, hyu⟩)
      have h1 : (V.filter (fun j => x j.val u ∧ y j.val v)).card ≤ 1 :=
        card_le_one.mpr fun j hj k hk =>
          Subtype.ext (rare u v huv _ j.property _ k.property
            (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
            (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2)
      have h2 : (V.filter (fun j => x j.val v ∧ y j.val u)).card ≤ 1 :=
        card_le_one.mpr fun j hj k hk =>
          Subtype.ext (rare v u huv.symm _ j.property _ k.property
            (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
            (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2)
      have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
      omega
    · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < D.card by omega)
      have hsub : V ⊆ V.filter (fun j => x j.val u) ∪ V.filter (fun j => y j.val u) := by
        intro j hj
        rcases blocked j hj u hu with hx | hy
        · exact mem_union_left _ (mem_filter.mpr ⟨hj, hx⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hj, hy⟩)
      have card_le_two_of (r : ι → Prop)
          (hr : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, r i → r j → r k → i = j ∨ i = k ∨ j = k) :
          (V.filter (fun j => r j.val)).card ≤ 2 := by
        by_contra! hmany
        obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp hmany
        rcases hr _ i.property _ j.property _ k.property
          (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2 with e | e | e
        · exact hij (Subtype.ext e)
        · exact hik (Subtype.ext e)
        · exact hjk (Subtype.ext e)
      have hsum3 : (V.filter (fun j => x j.val u)).card + (V.filter (fun j => y j.val u)).card ≤ 3 := by
        rcases cap u with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
        · have c1 : (V.filter (fun j => x j.val u)).card ≤ 1 :=
            card_le_one.mpr fun i hi j hj =>
              Subtype.ext (hx1 _ i.property _ j.property (mem_filter.mp hi).2 (mem_filter.mp hj).2)
          have c2 := card_le_two_of (fun i => y i u) hy2
          omega
        · have c1 := card_le_two_of (fun i => x i u) hx2
          have c2 : (V.filter (fun j => y j.val u)).card ≤ 1 :=
            card_le_one.mpr fun i hi j hj =>
              Subtype.ext (hy1 _ i.property _ j.property (mem_filter.mp hi).2 (mem_filter.mp hj).2)
          omega
      have hle := (card_le_card hsub).trans ((card_union_le _ _).trans hsum3)
      omega
  obtain ⟨g, hinj, hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp hall
  refine ⟨fun i => if h : i ∈ S then g ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i hi j hj e
    simp only [dite_eq_left (show i ∈ S from hi), dite_eq_left (show j ∈ S from hj)] at e
    exact congrArg Subtype.val (hinj e)
  · intro i hi
    simp only [dite_eq_left hi]
    obtain ⟨hl, hok⟩ := mem_filter.mp (hg ⟨i, hi⟩)
    exact ⟨(mem_filter.mp hl).2, hok⟩

private theorem blocks_unique_of_card_le_two {Q A C : Family} {a c u : Fin 13}
    (lin : Linear Q) (cq : C ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ c ∉ L)
    (hc : ∀ M ∈ C, c ∈ M ∧ a ∉ M ∧ M.card = 2)
    (g : Line → Fin 13) (inj : Set.InjOn g (↑A : Set Line))
    (hsmall : ∀ L ∈ A, g L = u → L.card ≤ 2) :
    ∀ M ∈ C, ∀ N ∈ C, Blocks A g M u → Blocks A g N u → M = N := by
  rintro M m N n ⟨L, l, hm, rfl⟩ ⟨K, k, hn, e⟩
  have hKL : K = L := inj k l e
  subst K
  obtain ⟨p, hp⟩ := hm
  obtain ⟨q, hq⟩ := hn
  obtain ⟨pL, pM⟩ := mem_inter.mp hp
  obtain ⟨qL, qN⟩ := mem_inter.mp hq
  have hpL : p ∈ L.erase a := mem_erase.mpr ⟨fun h => (hc M m).2.1 (h ▸ pM), pL⟩
  have hqL : q ∈ L.erase a := mem_erase.mpr ⟨fun h => (hc N n).2.1 (h ▸ qN), qL⟩
  have hone : (L.erase a).card ≤ 1 := by
    rw [card_erase_of_mem (ha L l).1]
    have := hsmall L l rfl
    omega
  have hpq : p = q := card_le_one.mp hone p hpL q hqL
  subst q
  have hpM : p ∈ M.erase c := mem_erase.mpr ⟨fun h => (ha L l).2 (h ▸ pL), pM⟩
  have hpN : p ∈ N.erase c := mem_erase.mpr ⟨fun h => (ha L l).2 (h ▸ qL), qN⟩
  by_contra hne
  exact disjoint_left.mp (punctured_disjoint lin c (cq m) (cq n) (hc M m).1 (hc N n).1 hne) hpM hpN

/-- Pure third row via Hall: given a proper high coloring `g` on `A ∪ B` in which no
triple of `A` shares a color with a triple of `B`, extend `g` to a pure row `C` of at most 4 pairs
using the four high colors 9..12. -/
theorem extendPureThird {Q A B C : Family} {a b c : Fin 13}
    (lin : Linear Q)
    (ac : a ≠ c) (bc : b ≠ c)
    (aq : A ⊆ Q) (bq : B ⊆ Q) (cq : C ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ c ∉ L ∧ L.card ≤ 3)
    (hb : ∀ K ∈ B, b ∈ K ∧ a ∉ K ∧ c ∉ K ∧ K.card ≤ 3)
    (hc : ∀ M ∈ C, c ∈ M ∧ a ∉ M ∧ b ∉ M ∧ M.card = 2)
    (sc : C.card ≤ 4)
    (g : Line → Fin 13)
    (pg : Proper (A ∪ B) g)
    (hg : ∀ L ∈ A ∪ B, 9 ≤ (g L).val)
    (htri : ∀ L ∈ A, ∀ K ∈ B, L.card = 3 → K.card = 3 → g L ≠ g K) :
    ∃ f : Line → Fin 13, Proper (A ∪ B ∪ C) f ∧
      (∀ L ∈ A ∪ B ∪ C, 9 ≤ (f L).val) ∧
      (∀ L ∈ A ∪ B, f L = g L) := by
  have ia : Set.InjOn g (↑A : Set Line) := by
    intro L l K k e
    by_contra hne
    exact pg L (mem_union_left _ l) K (mem_union_left _ k) hne
      ⟨a, mem_inter.mpr ⟨(ha L l).1, (ha K k).1⟩⟩ e
  have ib : Set.InjOn g (↑B : Set Line) := by
    intro L l K k e
    by_contra hne
    exact pg L (mem_union_right _ l) K (mem_union_right _ k) hne
      ⟨b, mem_inter.mpr ⟨(hb L l).1, (hb K k).1⟩⟩ e
  have obsA := rowObstruction lin ac aq cq
    (fun L l => ⟨(ha L l).1, (ha L l).2.2.1, (ha L l).2.2.2⟩)
    (fun M m => ⟨(hc M m).1, (hc M m).2.1, (hc M m).2.2.2⟩) g ia
  have obsB := rowObstruction lin bc bq cq
    (fun K k => ⟨(hb K k).1, (hb K k).2.2.1, (hb K k).2.2.2⟩)
    (fun M m => ⟨(hc M m).1, (hc M m).2.2.1, (hc M m).2.2.2⟩) g ib
  have hrare : ∀ u v, u ≠ v → ∀ M ∈ C, ∀ N ∈ C,
      Blocks A g M u → Blocks B g M v → Blocks A g N u → Blocks B g N v → M = N := by
    rintro u v _ M m N n ⟨L, l, lm, rfl⟩ ⟨K, k, km, rfl⟩ ⟨L', l', ln, eL⟩ ⟨K', k', kn, eK⟩
    have hL : L' = L := ia l' l eL
    have hK : K' = K := ib k' k eK
    subst L' K'
    have hLK : L ≠ K := fun e => (hb K k).2.1 (e ▸ (ha L l).1)
    have common (P : Line) (hp : P ∈ C) (lp : (L ∩ P).Nonempty) (kp : (K ∩ P).Nonempty) :
        ∃ x ∈ L ∩ K, x ∈ P.erase c := by
      obtain ⟨x, hx⟩ := lp
      obtain ⟨y, hy⟩ := kp
      have xp : x ∈ P.erase c := mem_erase.mpr
        ⟨fun e => (ha L l).2.2.1 (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
      have yp : y ∈ P.erase c := mem_erase.mpr
        ⟨fun e => (hb K k).2.2.1 (e ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩
      have hone : (P.erase c).card ≤ 1 := by
        rw [card_erase_of_mem (hc P hp).1, (hc P hp).2.2.2]
      have hxy : x = y := card_le_one.mp hone x xp y yp
      subst y
      exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩, xp⟩
    obtain ⟨x, hx, xm⟩ := common M m lm km
    obtain ⟨y, hy, yn⟩ := common N n ln kn
    have hxy : x = y := card_le_one.mp (lin L (aq l) K (bq k) hLK) x hx y hy
    subst y
    by_contra hne
    exact disjoint_left.mp
      (punctured_disjoint lin c (cq m) (cq n) (hc M m).1 (hc N n).1 hne) xm yn
  have hcap : ∀ u,
      ((∀ M ∈ C, ∀ N ∈ C, Blocks A g M u → Blocks A g N u → M = N) ∧
       (∀ M ∈ C, ∀ N ∈ C, ∀ P ∈ C, Blocks B g M u → Blocks B g N u → Blocks B g P u →
         M = N ∨ M = P ∨ N = P)) ∨
      ((∀ M ∈ C, ∀ N ∈ C, ∀ P ∈ C, Blocks A g M u → Blocks A g N u → Blocks A g P u →
         M = N ∨ M = P ∨ N = P) ∧
       (∀ M ∈ C, ∀ N ∈ C, Blocks B g M u → Blocks B g N u → M = N)) := by
    intro u
    by_cases hA3 : ∃ L ∈ A, g L = u ∧ L.card = 3
    · right
      refine ⟨obsA.2.1 u, blocks_unique_of_card_le_two lin cq
        (fun K k => ⟨(hb K k).1, (hb K k).2.2.1⟩)
        (fun M m => ⟨(hc M m).1, (hc M m).2.2.1, (hc M m).2.2.2⟩) g ib ?_⟩
      intro K k hKu
      obtain ⟨L, l, hLu, hL3⟩ := hA3
      have hK3 := (hb K k).2.2.2
      by_contra hbig
      exact htri L l K k hL3 (by omega) (hLu.trans hKu.symm)
    · left
      refine ⟨blocks_unique_of_card_le_two lin cq
        (fun L l => ⟨(ha L l).1, (ha L l).2.2.1⟩)
        (fun M m => ⟨(hc M m).1, (hc M m).2.1, (hc M m).2.2.2⟩) g ia ?_, obsB.2.1 u⟩
      intro L l hLu
      have hL3 := (ha L l).2.2.2
      by_contra hbig
      exact hA3 ⟨L, l, hLu, by omega⟩
  obtain ⟨w, iw, hw⟩ := hallFourRare C sc (Blocks A g) (Blocks B g) obsA.1 obsB.1 hrare hcap
  refine ⟨lay (A ∪ B) g w, layOK pg (injOK iw) ?_, ?_, ?_⟩
  · rintro M m ⟨L, l, hhit, heq⟩
    rcases mem_union.mp l with hA | hB
    · exact (hw M m).2.1 ⟨L, hA, hhit, heq⟩
    · exact (hw M m).2.2 ⟨L, hB, hhit, heq⟩
  · intro L l
    unfold lay
    split
    · next h => exact hg L h
    · next h => exact (hw L ((mem_union.mp l).resolve_left h)).1
  · intro L l
    simp only [lay, l, ↓reduceIte]

/-! ### Part 2: Pre-coloring two possibly mixed rows A, B with triple-distinct colors -/

private theorem injectHigh (S : Family) (hs : S.card ≤ 4) :
    ∃ u : Line → Fin 13, Set.InjOn u (↑S : Set Line) ∧ ∀ L ∈ S, 9 ≤ (u L).val := by
  classical
  let H : Line := univ.filter (fun i => 9 ≤ i.val)
  have hH : H.card = 4 := by decide +kernel
  obtain ⟨emb⟩ : Nonempty (↥S ↪ ↥H) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe, Fintype.card_coe, hH]; exact hs)
  refine ⟨fun L => if h : L ∈ S then (emb ⟨L, h⟩).val else 9, ?_, ?_⟩
  · intro L l M m e
    simp only [dite_eq_left (show L ∈ S from l), dite_eq_left (show M ∈ S from m)] at e
    exact congrArg Subtype.val (emb.injective (Subtype.ext e))
  · intro L l
    simp only [dite_eq_left l]
    exact (mem_filter.mp (emb ⟨L, l⟩).property).2

private theorem choosePairsAvoid (P : Family) (hp : P.card ≤ 2) (c0 : Fin 13)
    (R : Line → Fin 13 → Prop)
    (hr : ∀ M ∈ P, ∀ u v, R M u → R M v → u = v) :
    ∃ h : Line → Fin 13, Set.InjOn h (↑P : Set Line) ∧
      ∀ M ∈ P, 9 ≤ (h M).val ∧ h M ≠ c0 ∧ ¬ R M (h M) := by
  classical
  let H : Line := univ.filter (fun i => 9 ≤ i.val)
  have hH : H.card = 4 := by decide +kernel
  let bad (M : Line) := insert c0 (H.filter (R M))
  let avail (M : Line) := H \ bad M
  have havail (M : Line) (m : M ∈ P) : 2 ≤ (avail M).card := by
    have hr1 : (H.filter (R M)).card ≤ 1 :=
      card_le_one.mpr fun u hu v hv => hr M m u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
    have hbad : (bad M).card ≤ 2 := (card_insert_le _ _).trans (by omega)
    have h1 := card_sdiff_add_card_inter H (bad M)
    have h2 := card_le_card (inter_subset_right : H ∩ bad M ⊆ bad M)
    change (avail M).card + (H ∩ bad M).card = H.card at h1
    omega
  have mem_ok {M : Line} {u : Fin 13} (hu : u ∈ avail M) :
      9 ≤ u.val ∧ u ≠ c0 ∧ ¬ R M u := by
    obtain ⟨hHu, hnot⟩ := mem_sdiff.mp hu
    refine ⟨(mem_filter.mp hHu).2, fun e => hnot (mem_insert.mpr (Or.inl e)), fun hR =>
      hnot (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hHu, hR⟩)))⟩
  by_cases h2 : P.card = 2
  · obtain ⟨M, N, hMN, rfl⟩ := card_eq_two.mp h2
    have hm : M ∈ ({M, N} : Family) := by simp
    have hn : N ∈ ({M, N} : Family) := by simp
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (avail M).card by have := havail M hm; omega)
    have hNpos : 0 < (avail N \ {u}).card := by
      have h1 := card_sdiff_add_card_inter (avail N) {u}
      have h2 := card_le_card (inter_subset_right : avail N ∩ {u} ⊆ {u})
      have h3 : ({u} : Line).card = 1 := card_singleton u
      have h4 := havail N hn
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hNpos
    obtain ⟨hvN, hvu_mem⟩ := mem_sdiff.mp hv
    have hvu : v ≠ u := fun e => hvu_mem (mem_singleton.mpr e)
    refine ⟨fun L => if L = M then u else v, ?_, ?_⟩
    · intro L l K k e
      change L ∈ ({M, N} : Family) at l
      change K ∈ ({M, N} : Family) at k
      simp only [mem_insert, mem_singleton] at l k
      rcases l with rfl | rfl <;> rcases k with rfl | rfl <;>
        simp [hMN.symm, hvu, hvu.symm] at e ⊢
    · intro L l
      simp only [mem_insert, mem_singleton] at l
      rcases l with rfl | rfl
      · simpa using mem_ok hu
      · simpa [hMN.symm] using mem_ok hvN
  · have h1 : P.card ≤ 1 := by omega
    have hex (M : Line) (m : M ∈ P) : ∃ u, u ∈ avail M :=
      card_pos.mp (show 0 < (avail M).card by have := havail M m; omega)
    choose! h hh using hex
    refine ⟨h, fun L l K k _ => card_le_one.mp h1 L l K k, fun M m => mem_ok (hh M m)⟩

private theorem hits_card_le_two {Q A : Family} {a b : Fin 13} {T : Line}
    (lin : Linear Q) (aq : A ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L)
    (hbT : b ∈ T) (haT : a ∉ T) (hT : T.card ≤ 3) :
    (A.filter (fun L => (L ∩ T).Nonempty)).card ≤ 2 := by
  classical
  let F := A.filter (fun L => (L ∩ T).Nonempty)
  let cut (L : Line) := L.erase a ∩ T.erase b
  have pos (L : Line) (l : L ∈ F) : 1 ≤ (cut L).card := by
    obtain ⟨la, p, hp⟩ := mem_filter.mp l
    obtain ⟨pL, pT⟩ := mem_inter.mp hp
    exact card_pos.mpr ⟨p, mem_inter.mpr
      ⟨mem_erase.mpr ⟨fun e => haT (e ▸ pT), pL⟩,
       mem_erase.mpr ⟨fun e => (ha L la).2 (e ▸ pL), pT⟩⟩⟩
  have dis (L : Line) (l : L ∈ F) (N : Line) (n : N ∈ F) (ne : L ≠ N) :
      Disjoint (cut L) (cut N) := by
    have la := (mem_filter.mp l).1
    have na := (mem_filter.mp n).1
    exact (punctured_disjoint lin a (aq la) (aq na) (ha L la).1 (ha N na).1 ne).mono
      inter_subset_left inter_subset_left
  have sub : F.biUnion cut ⊆ T.erase b := by
    intro p hp
    obtain ⟨_, _, hcut⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp hcut).2
  have hsum := card_le_card sub
  rw [card_biUnion dis, card_erase_of_mem hbT] at hsum
  have hle : F.card ≤ T.card - 1 := by
    simpa only [sum_const, smul_eq_mul, mul_one] using (sum_le_sum pos).trans hsum
  exact hle.trans (by omega)

private theorem precolorPureRight {Q A B : Family} {a b : Fin 13}
    (lin : Linear Q) (ab : a ≠ b) (aq : A ⊆ Q) (bq : B ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L)
    (hb : ∀ K ∈ B, b ∈ K ∧ a ∉ K)
    (ra : HighRow A) (rb : PureRow B) :
    ∃ g : Line → Fin 13, Proper (A ∪ B) g ∧ (∀ L ∈ A ∪ B, 9 ≤ (g L).val) ∧
      ∀ L ∈ A, ∀ K ∈ B, L.card = 3 → K.card = 3 → g L ≠ g K := by
  obtain ⟨sa, ha3⟩ := highRow_card_le_four ra
  obtain ⟨u, iu, hu⟩ := injectHigh A sa
  have obs := rowObstruction lin ab aq bq
    (fun L l => ⟨(ha L l).1, (ha L l).2, ha3 L l⟩)
    (fun K k => ⟨(hb K k).1, (hb K k).2, rb.1 K k⟩) u iu
  obtain ⟨v, iv, hv⟩ := fourSpokes B rb.2 (Blocks A u) (fun _ _ => False)
    obs.1 (by simp) obs.2.1 (by simp)
  refine ⟨lay A u v, layOK (injOK iu) (injOK iv) (fun K k => (hv K k).2.1), ?_, ?_⟩
  · intro L l
    unfold lay
    split
    · next h => exact hu L h
    · next h => exact (hv L ((mem_union.mp l).resolve_left h)).1
  · intro _ _ K k _ hK3
    have hK2 := rb.1 K k
    omega

private theorem precolorOneTripleRight {Q A B : Family} {a b : Fin 13}
    (lin : Linear Q) (ab : a ≠ b) (aq : A ⊆ Q) (bq : B ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L)
    (hb : ∀ K ∈ B, b ∈ K ∧ a ∉ K)
    (ra : HighRow A)
    (hszB : ∀ K ∈ B, K.card = 2 ∨ K.card = 3)
    (htB : (B.filter (fun K => K.card = 3)).card = 1)
    (hpB : (B.filter (fun K => K.card = 2)).card ≤ 2) :
    ∃ g : Line → Fin 13, Proper (A ∪ B) g ∧ (∀ L ∈ A ∪ B, 9 ≤ (g L).val) ∧
      ∀ L ∈ A, ∀ K ∈ B, L.card = 3 → K.card = 3 → g L ≠ g K := by
  classical
  obtain ⟨hszA, hwtA⟩ := (highRow_iff_weight A).mp ra
  have hpartA := (highRow_partition hszA).2
  obtain ⟨sa, ha3⟩ := highRow_card_le_four ra
  obtain ⟨u, iu, hu⟩ := injectHigh A sa
  obtain ⟨TB, hTB_eq⟩ := card_eq_one.mp htB
  have hTB_filt : TB ∈ B.filter (fun K => K.card = 3) := by rw [hTB_eq]; simp
  obtain ⟨hTB_mem, hTB_card⟩ := mem_filter.mp hTB_filt
  have hTB_uniq : ∀ K ∈ B, K.card = 3 → K = TB := by
    intro K k hK3
    have : K ∈ B.filter (fun K => K.card = 3) := mem_filter.mpr ⟨k, hK3⟩
    rw [hTB_eq] at this
    exact mem_singleton.mp this
  let A3 := A.filter (fun L => L.card = 3)
  let A2 := A.filter (fun L => L.card = 2)
  let F := A.filter (fun L => (L ∩ TB).Nonempty)
  have hF2 : F.card ≤ 2 :=
    hits_card_le_two lin aq ha (hb TB hTB_mem).1 (hb TB hTB_mem).2 (by omega)
  let Forb := A3 ∪ F
  have hForb_sub : Forb ⊆ A3 ∪ (A2 ∩ F) := by
    intro L hL
    rcases mem_union.mp hL with h3 | hF
    · exact mem_union_left _ h3
    · have hLA := (mem_filter.mp hF).1
      rcases hszA L hLA with h2 | h3
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hLA, h2⟩, hF⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hLA, h3⟩)
  have hForb_card : Forb.card ≤ 3 := by
    have h1 := (card_le_card hForb_sub).trans (card_union_le A3 (A2 ∩ F))
    have h2 : (A2 ∩ F).card ≤ A2.card := card_le_card inter_subset_left
    have h3 : (A2 ∩ F).card ≤ F.card := card_le_card inter_subset_right
    have hwt' : 2 * A3.card + A2.card ≤ 4 := by
      change 2 * (A.filter (fun L => L.card = 3)).card + (A.filter (fun L => L.card = 2)).card ≤ 4
      omega
    omega
  let H : Line := univ.filter (fun i => 9 ≤ i.val)
  have hH : H.card = 4 := by decide +kernel
  have hfew : (Forb.image u).card < H.card :=
    lt_of_le_of_lt (card_image_le.trans hForb_card) (by omega)
  obtain ⟨c0, hc0H, hc0_not⟩ := exists_mem_notMem_of_card_lt_card hfew
  have hc0_ge : 9 ≤ c0.val := (mem_filter.mp hc0H).2
  have hc0_tri : ∀ L ∈ A, L.card = 3 → u L ≠ c0 := by
    intro L l hL3 e
    exact hc0_not (mem_image.mpr ⟨L, mem_union_left _ (mem_filter.mpr ⟨l, hL3⟩), e⟩)
  have hc0_free : ¬ Blocks A u TB c0 := by
    rintro ⟨L, l, hhit, e⟩
    exact hc0_not (mem_image.mpr ⟨L, mem_union_right _ (mem_filter.mpr ⟨l, hhit⟩), e⟩)
  let PB := B.erase TB
  have hPB_pair : ∀ M ∈ PB, M.card = 2 := by
    intro M hm
    obtain ⟨hne, hMB⟩ := mem_erase.mp hm
    rcases hszB M hMB with h2 | h3
    · exact h2
    · exact False.elim (hne (hTB_uniq M hMB h3))
  have hPB_card : PB.card ≤ 2 := by
    have hsub : PB ⊆ B.filter (fun K => K.card = 2) := fun M hm =>
      mem_filter.mpr ⟨(mem_erase.mp hm).2, hPB_pair M hm⟩
    exact (card_le_card hsub).trans hpB
  have hPB_subQ : PB ⊆ Q := fun M hm => bq (mem_erase.mp hm).2
  have obs := rowObstruction lin ab aq hPB_subQ
    (fun L l => ⟨(ha L l).1, (ha L l).2, ha3 L l⟩)
    (fun M hm => ⟨(hb M (mem_erase.mp hm).2).1, (hb M (mem_erase.mp hm).2).2, hPB_pair M hm⟩)
    u iu
  obtain ⟨h, ih, hh⟩ := choosePairsAvoid PB hPB_card c0 (Blocks A u) obs.1
  let v (K : Line) : Fin 13 := if K = TB then c0 else h K
  have iv : Set.InjOn v (↑B : Set Line) := by
    intro K k N n e
    change K ∈ B at k
    change N ∈ B at n
    by_cases hK : K = TB <;> by_cases hN : N = TB
    · exact hK.trans hN.symm
    · exfalso
      simp only [v, hK, hN, ↓reduceIte] at e
      exact (hh N (mem_erase.mpr ⟨hN, n⟩)).2.1 e.symm
    · exfalso
      simp only [v, hK, hN, ↓reduceIte] at e
      exact (hh K (mem_erase.mpr ⟨hK, k⟩)).2.1 e
    · simp only [v, hK, hN, ↓reduceIte] at e
      exact ih (mem_erase.mpr ⟨hK, k⟩) (mem_erase.mpr ⟨hN, n⟩) e
  have hv_free : ∀ K ∈ B, ¬ Blocks A u K (v K) := by
    intro K k
    by_cases hK : K = TB
    · subst K
      simpa [v] using hc0_free
    · simp only [v, hK, ↓reduceIte]
      exact (hh K (mem_erase.mpr ⟨hK, k⟩)).2.2
  have hv_ge : ∀ K ∈ B, 9 ≤ (v K).val := by
    intro K k
    by_cases hK : K = TB
    · simpa [v, hK] using hc0_ge
    · simp only [v, hK, ↓reduceIte]
      exact (hh K (mem_erase.mpr ⟨hK, k⟩)).1
  refine ⟨lay A u v, layOK (injOK iu) (injOK iv) hv_free, ?_, ?_⟩
  · intro L l
    unfold lay
    split
    · next hA => exact hu L hA
    · next hA => exact hv_ge L ((mem_union.mp l).resolve_left hA)
  · intro L l K k hL3 hK3
    have hK_eq : K = TB := hTB_uniq K k hK3
    subst K
    have hTB_notA : TB ∉ A := fun hTA => (hb TB k).2 (ha TB hTA).1
    simp only [lay, l, hTB_notA, ↓reduceIte, v]
    exact hc0_tri L l hL3

private theorem precolorTwoTriplesBoth {A B : Family} {a b : Fin 13}
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L)
    (hb : ∀ K ∈ B, b ∈ K ∧ a ∉ K)
    (hA2 : A.card ≤ 2) (hB2 : B.card ≤ 2) :
    ∃ g : Line → Fin 13, Proper (A ∪ B) g ∧ (∀ L ∈ A ∪ B, 9 ≤ (g L).val) ∧
      ∀ L ∈ A, ∀ K ∈ B, L.card = 3 → K.card = 3 → g L ≠ g K := by
  have hAB : (A ∪ B).card ≤ 4 := (card_union_le A B).trans (by omega)
  obtain ⟨g, ig, hg⟩ := injectHigh (A ∪ B) hAB
  refine ⟨g, injOK ig, hg, ?_⟩
  intro L l K k _ _ e
  have hne : L ≠ K := fun h => (hb K k).2 (h ▸ (ha L l).1)
  exact hne (ig (mem_union_left _ l) (mem_union_right _ k) e)

/-- Pre-coloring two possibly mixed high rows `A, B` using the four colors 9..12 so that the
coloring is proper on `A ∪ B` and no triple of `A` shares a color with a triple of `B`. -/
theorem precolorMixedTwo {Q A B : Family} {a b : Fin 13}
    (lin : Linear Q) (ab : a ≠ b) (aq : A ⊆ Q) (bq : B ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L)
    (hb : ∀ K ∈ B, b ∈ K ∧ a ∉ K)
    (ra : HighRow A) (rb : HighRow B) :
    ∃ g : Line → Fin 13, Proper (A ∪ B) g ∧ (∀ L ∈ A ∪ B, 9 ≤ (g L).val) ∧
      ∀ L ∈ A, ∀ K ∈ B, L.card = 3 → K.card = 3 → g L ≠ g K := by
  rcases rb with rb_pure | ⟨hszB, ⟨htB1, hpB2⟩ | ⟨htB2, hpB0⟩⟩
  · exact precolorPureRight lin ab aq bq ha hb ra rb_pure
  · exact precolorOneTripleRight lin ab aq bq ha hb ra hszB htB1 hpB2
  · rcases ra with ra_pure | ⟨hszA, ⟨htA1, hpA2⟩ | ⟨htA2, hpA0⟩⟩
    · obtain ⟨g, pg, hg, htri⟩ := precolorPureRight lin ab.symm bq aq hb ha
        (Or.inr ⟨hszB, Or.inr ⟨htB2, hpB0⟩⟩) ra_pure
      rw [union_comm] at pg hg
      exact ⟨g, pg, hg, fun L l K k hL3 hK3 => (htri K k L l hK3 hL3).symm⟩
    · obtain ⟨g, pg, hg, htri⟩ := precolorOneTripleRight lin ab.symm bq aq hb ha
        (Or.inr ⟨hszB, Or.inr ⟨htB2, hpB0⟩⟩) hszA htA1 hpA2
      rw [union_comm] at pg hg
      exact ⟨g, pg, hg, fun L l K k hL3 hK3 => (htri K k L l hK3 hL3).symm⟩
    · have hA2 : A.card ≤ 2 := by have := (highRow_partition hszA).1; omega
      have hB2 : B.card ≤ 2 := by have := (highRow_partition hszB).1; omega
      exact precolorTwoTriplesBoth ha hb hA2 hB2

/-! ### Main Theorem: Joining two possibly mixed rows A, B and a pure row C -/

/-- Final theorem (analogous to `joinThree`): two possibly mixed high rows `A, B` and a pure
high row `C` at distinct anchors `a, b, c` in a linear family `Q` have a proper coloring on
`A ∪ B ∪ C` using only the four high colors 9..12. -/
theorem joinMixedThree {Q A B C : Family} {a b c : Fin 13}
    (lin : Linear Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aq : A ⊆ Q) (bq : B ⊆ Q) (cq : C ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ c ∉ L)
    (hb : ∀ K ∈ B, b ∈ K ∧ a ∉ K ∧ c ∉ K)
    (hc : ∀ M ∈ C, c ∈ M ∧ a ∉ M ∧ b ∉ M)
    (ra : HighRow A) (rb : HighRow B) (rc : PureRow C) :
    ∃ f : Line → Fin 13, Proper (A ∪ B ∪ C) f ∧ ∀ L ∈ A ∪ B ∪ C, 9 ≤ (f L).val := by
  obtain ⟨g, pg, hg, htri⟩ := precolorMixedTwo lin ab aq bq
    (fun L l => ⟨(ha L l).1, (ha L l).2.1⟩)
    (fun K k => ⟨(hb K k).1, (hb K k).2.1⟩) ra rb
  have ha3 := (highRow_card_le_four ra).2
  have hb3 := (highRow_card_le_four rb).2
  obtain ⟨f, pf, hf, _⟩ := extendPureThird lin ac bc aq bq cq
    (fun L l => ⟨(ha L l).1, (ha L l).2.1, (ha L l).2.2, ha3 L l⟩)
    (fun K k => ⟨(hb K k).1, (hb K k).2.1, (hb K k).2.2, hb3 K k⟩)
    (fun M m => ⟨(hc M m).1, (hc M m).2.1, (hc M m).2.2, rc.1 M m⟩)
    rc.2 g pg hg htri
  exact ⟨f, pf, hf⟩

/-- Equivalent weight-formulation of `joinMixedThree`: each of `A, B` has lines of size 2 or 3
with `∑ L, (L.card - 1) ≤ 4`, and `C` has at most 4 pairs. -/
theorem joinMixedThree_weight {Q A B C : Family} {a b c : Fin 13}
    (lin : Linear Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aq : A ⊆ Q) (bq : B ⊆ Q) (cq : C ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ c ∉ L ∧ (L.card = 2 ∨ L.card = 3))
    (hb : ∀ K ∈ B, b ∈ K ∧ a ∉ K ∧ c ∉ K ∧ (K.card = 2 ∨ K.card = 3))
    (hc : ∀ M ∈ C, c ∈ M ∧ a ∉ M ∧ b ∉ M ∧ M.card = 2)
    (wa : ∑ L ∈ A, (L.card - 1) ≤ 4)
    (wb : ∑ K ∈ B, (K.card - 1) ≤ 4)
    (sc : C.card ≤ 4) :
    ∃ f : Line → Fin 13, Proper (A ∪ B ∪ C) f ∧ ∀ L ∈ A ∪ B ∪ C, 9 ≤ (f L).val :=
  joinMixedThree lin ab ac bc aq bq cq
    (fun L l => ⟨(ha L l).1, (ha L l).2.1, (ha L l).2.2.1⟩)
    (fun K k => ⟨(hb K k).1, (hb K k).2.1, (hb K k).2.2.1⟩)
    (fun M m => ⟨(hc M m).1, (hc M m).2.1, (hc M m).2.2.1⟩)
    ((highRow_iff_weight A).mpr ⟨fun L l => (ha L l).2.2.2, wa⟩)
    ((highRow_iff_weight B).mpr ⟨fun K k => (hb K k).2.2.2, wb⟩)
    ⟨fun M m => (hc M m).2.2.2, sc⟩

end EFL13M33Three.NineSplit
