module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
@[expose] public section

/-! A rank-three crossing obstruction for finite linear families. -/
namespace EFLResearch

open Finset
variable {V : Type*} [DecidableEq V]

/-- Two distinct blocks have at most one common point. -/
def LinearOn (F : Finset (Finset V)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ {x y : V}, x ∈ a → x ∈ b → y ∈ a → y ∈ b → x = y

def deg (F : Finset (Finset V)) (x : V) : ℕ := (F.filter (x ∈ ·)).card

private theorem deg_le_of_transversal {F S : Finset (Finset V)} {a : Finset V} {x : V}
    (lin : LinearOn F) (sub : S ⊆ F) (miss : x ∉ a)
    (met : ∀ b ∈ S, ∃ y ∈ a, y ∈ b) : deg S x ≤ a.card := by
  classical
  let f (b : Finset V) : V := if h : ∃ y ∈ a, y ∈ b then h.choose else x
  have prop (b : Finset V) (hb : b ∈ S) : f b ∈ a ∧ f b ∈ b := by
    have H := met b hb
    simpa [f, dite_eq_left H] using H.choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro b hb
    exact (prop b (Finset.mem_filter.mp hb).1).1
  · intro b hb c hc eqv
    obtain ⟨hbS,hxb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcS,hxc⟩ := Finset.mem_filter.mp hc
    by_contra ne
    have yb := prop b hbS
    have yc := prop c hcS
    have same := lin b (sub hbS) c (sub hcS) ne hxb hxc yb.2 (eqv ▸ yc.2)
    exact miss (same ▸ yb.1)

private theorem sum_deg (S : Finset (Finset V)) (U : Finset V) :
    ∑ x ∈ U, deg S x = ∑ b ∈ S, (U.filter (· ∈ b)).card := by
  simp only [deg, Finset.card_filter]
  exact Finset.sum_comm

private theorem sum_deg_mul (S T : Finset (Finset V)) (U : Finset V) :
    ∑ x ∈ U, deg S x * deg T x = ∑ b ∈ S, ∑ x ∈ U.filter (· ∈ b), deg T x := by
  classical
  simp only [deg, Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]
  exact Finset.sum_comm

private theorem degree_on_block {F S : Finset (Finset V)} {a : Finset V}
    (lin : LinearOn F) (ha : a ∈ F) (sub : S ⊆ F) (outside : a ∉ S)
    (met : ∀ b ∈ S, ∃ y ∈ a, y ∈ b) : ∑ x ∈ a, deg S x = S.card := by
  rw [sum_deg]
  calc
    _ = ∑ _b ∈ S, 1 := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨y,hya,hyb⟩ := met b hb
      apply Finset.card_eq_one.mpr
      refine ⟨y, ?_⟩
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hza,hzb⟩
        exact lin a ha b (sub hb) (fun h => outside (h ▸ hb)) hza hzb hya hyb
      · rintro rfl
        exact ⟨hya,hyb⟩
    _ = S.card := by simp

private theorem punctured_star {F : Finset (Finset V)} (lin : LinearOn F) (U : Finset V)
    (covers : ∀ b ∈ F, b ⊆ U) (uniform : ∀ b ∈ F, b.card = 3) {x : V} (hx : x ∈ U) :
    2 * deg F x + 1 ≤ U.card := by
  classical
  let S := F.filter (x ∈ ·)
  have pd : (S : Set (Finset V)).PairwiseDisjoint (fun b => b.erase x) := by
    intro b hb c hc ne
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨hyx,hyb⟩ := Finset.mem_erase.mp hy
    obtain ⟨_,hyc⟩ := Finset.mem_erase.mp hz
    obtain ⟨hbF,hxb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcF,hxc⟩ := Finset.mem_filter.mp hc
    exact hyx (lin b hbF c hcF ne hyb hyc hxb hxc)
  have inc : S.biUnion (fun b => b.erase x) ⊆ U.erase x := by
    intro y hy
    obtain ⟨b,hb,hy⟩ := Finset.mem_biUnion.mp hy
    have h := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨h.1,covers b (Finset.mem_filter.mp hb).1 h.2⟩
  have eqsize : ∑ b ∈ S, (b.erase x).card = 2 * deg F x := by
    calc
      _ = ∑ _b ∈ S, 2 := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨hbF,hx'⟩ := Finset.mem_filter.mp hb
        rw [Finset.card_erase_of_mem hx',uniform b hbF]
      _ = _ := by simp [S,deg,Nat.mul_comm]
  have h := Finset.card_le_card inc
  rw [Finset.card_biUnion pd, eqsize, Finset.card_erase_of_mem hx] at h
  have := Finset.card_pos.mpr ⟨x,hx⟩
  omega

private theorem block_shape {S : Finset (Finset V)} {a : Finset V}
    (rank : a.card ≤ 3) (upper : ∀ x, deg S x ≤ 3)
    (many : 7 ≤ ∑ x ∈ a, deg S x) :
    a.card = 3 ∧ ∀ x ∈ a, 0 < deg S x := by
  have bound (T : Finset V) : ∑ x ∈ T, deg S x ≤ 3*T.card := by
    calc
      _ ≤ ∑ _x ∈ T, 3 := Finset.sum_le_sum fun x _ => upper x
      _ = _ := by simp [Nat.mul_comm]
  have h := bound a
  refine ⟨by omega, ?_⟩
  intro x hx
  have h' := bound (a.erase x)
  rw [Finset.card_erase_of_mem hx] at h'
  have := Finset.sum_erase_add a (deg S) hx
  omega

/-- Two families of seven and eight lines cannot cross completely if both have empty
intersection and the combined family is linear of rank at most three. -/
theorem no_seven_cross_eight (A B : Finset (Finset V)) (sep : Disjoint A B)
    (lin : LinearOn (A ∪ B)) (rank : ∀ b ∈ A ∪ B, b.card ≤ 3)
    (ha : A.card = 7) (hb : B.card = 8)
    (missA : ∀ x, ∃ a ∈ A, x ∉ a) (missB : ∀ x, ∃ b ∈ B, x ∉ b)
    (crossing : ∀ a ∈ A, ∀ b ∈ B, ∃ x ∈ a, x ∈ b) : False := by
  classical
  have sa : A ⊆ A ∪ B := Finset.subset_union_left
  have sb : B ⊆ A ∪ B := Finset.subset_union_right
  have rev (b) (h : b ∈ B) (a) (g : a ∈ A) : ∃ x ∈ b, x ∈ a := by
    obtain ⟨x,xa,xb⟩ := crossing a g b h
    exact ⟨x,xb,xa⟩
  have da (x) : deg A x ≤ 3 := by
    obtain ⟨b,hb',xm⟩ := missB x
    exact (deg_le_of_transversal lin sa xm (rev b hb')).trans (rank b (sb hb'))
  have db (x) : deg B x ≤ 3 := by
    obtain ⟨a,ha',xm⟩ := missA x
    exact (deg_le_of_transversal lin sb xm (crossing a ha')).trans (rank a (sa ha'))
  have onA (a) (h : a ∈ A) : ∑ x ∈ a, deg B x = 8 :=
    (degree_on_block lin (sa h) sb (Finset.disjoint_left.mp sep h) (crossing a h)).trans hb
  have onB (b) (h : b ∈ B) : ∑ x ∈ b, deg A x = 7 :=
    (degree_on_block lin (sb h) sa (Finset.disjoint_left.mp sep.symm h) (rev b h)).trans ha
  have shapeA (a) (h : a ∈ A) := block_shape (rank a (sa h)) db (by rw [onA a h]; decide)
  have shapeB (b) (h : b ∈ B) := block_shape (rank b (sb h)) da (by rw [onB b h])
  let U := (A ∪ B).biUnion id
  have covered (b) (h : b ∈ A ∪ B) : b ⊆ U := fun _ hx => Finset.mem_biUnion.mpr ⟨b,h,hx⟩
  have uni (b) (h : b ∈ A ∪ B) : b.card = 3 := by
    rcases Finset.mem_union.mp h with h | h
    · exact (shapeA b h).1
    · exact (shapeB b h).1
  have posA (x) (hx : x ∈ U) : 1 ≤ deg A x := by
    obtain ⟨b,h,xb⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨h,xb⟩⟩
    · exact (shapeB b h).2 x xb
  have full (b) (h : b ∈ A ∪ B) : U.filter (· ∈ b) = b := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hx => ⟨covered b h hx,hx⟩⟩
  have volume (S : Finset (Finset V)) (sub : S ⊆ A ∪ B) :
      ∑ x ∈ U, deg S x = S.card * 3 := by
    rw [sum_deg]
    calc
      _ = ∑ _b ∈ S, 3 := Finset.sum_congr rfl fun b h => by rw [full b (sub h),uni b (sub h)]
      _ = _ := by simp
  have va := volume A sa
  have vb := volume B sb
  rw [ha] at va
  rw [hb] at vb
  have prod : ∑ x ∈ U, deg A x * deg B x = 56 := by
    rw [sum_deg_mul]
    calc
      _ = ∑ _a ∈ A, 8 := Finset.sum_congr rfl fun a h => by rw [full a (sa h),onA a h]
      _ = _ := by simp [ha]
  have inequality : ∑ x ∈ U, (3 + deg A x * deg B x) ≤ ∑ x ∈ U, (3 * deg A x + deg B x) := by
    apply Finset.sum_le_sum
    intro x hx
    have hpos := posA x hx
    have h := db x
    have i := da x
    -- All local degrees range from zero to three.
    interval_cases z : deg A x <;> interval_cases w : deg B x <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at inequality
  simp only [Nat.cast_id] at inequality
  have small : U.card ≤ 10 := by omega
  have total (x) : deg (A ∪ B) x = deg A x + deg B x := by
    unfold deg
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact sep.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have low (x) (hx : x ∈ U) : deg A x + deg B x ≤ 4 := by
    have h := punctured_star lin U covered uni hx
    rw [total] at h
    omega
  have bound : ∑ x ∈ U, deg A x * deg B x ≤ ∑ x ∈ U, (deg A x + deg B x) := by
    apply Finset.sum_le_sum
    intro x hx
    have := low x hx
    have := da x
    have := db x
    interval_cases z : deg A x <;> interval_cases w : deg B x <;> omega
  rw [Finset.sum_add_distrib, va, vb, prod] at bound
  omega


/-- If two crossing lines meet in x, every opposite line avoiding x is determined
by one point on each punctured line. -/
private theorem avoiding_le_grid {F S : Finset (Finset V)} {a c : Finset V} {x : V}
    (lin : LinearOn F) (sub : S ⊆ F) (ha : a ∈ F) (hc : c ∈ F) (ne : a ≠ c)
    (xa : x ∈ a) (xc : x ∈ c)
    (hitA : ∀ b ∈ S, ∃ y ∈ a, y ∈ b) (hitC : ∀ b ∈ S, ∃ y ∈ c, y ∈ b) :
    (S.filter (x ∉ ·)).card ≤ (a.card-1)*(c.card-1) := by
  classical
  let pick (u b : Finset V) := if h : ∃ y ∈ u, y ∈ b then h.choose else x
  have hp (u b : Finset V) (h : ∃ y ∈ u, y ∈ b) : pick u b ∈ u ∧ pick u b ∈ b := by
    simpa [pick,dite_eq_left h] using h.choose_spec
  let f (b : Finset V) := (pick a b,pick c b)
  rw [← Finset.card_erase_of_mem xa, ← Finset.card_erase_of_mem xc, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro b h
    obtain ⟨hb,miss⟩ := Finset.mem_filter.mp h
    obtain ⟨pa,pb⟩ := hp a b (hitA b hb)
    obtain ⟨qc,qb⟩ := hp c b (hitC b hb)
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_erase.mpr ⟨fun e => miss (e ▸ pb),pa⟩, Finset.mem_erase.mpr ⟨fun e => miss (e ▸ qb),qc⟩⟩
  · intro b h d g eqv
    obtain ⟨hb,miss⟩ := Finset.mem_filter.mp h
    have hd := (Finset.mem_filter.mp g).1
    have ea : pick a b = pick a d := congrArg Prod.fst eqv
    have ec : pick c b = pick c d := congrArg Prod.snd eqv
    obtain ⟨pa,pb⟩ := hp a b (hitA b hb)
    obtain ⟨qc,qb⟩ := hp c b (hitC b hb)
    by_contra bd
    have same := lin b (sub hb) d (sub hd) bd pb (ea ▸ (hp a d (hitA d hd)).2) qb (ec ▸ (hp c d (hitC d hd)).2)
    have px := lin a ha c hc ne pa (same ▸ qc) xa xc
    exact miss (px ▸ pb)

/-- Any non-concurrent family with more than r lines bounds every completely crossing
opposite family by r + (r-1)^2, on an arbitrary number of points. -/
theorem crossing_rank_bound (A B : Finset (Finset V)) (r : ℕ) (sep : Disjoint A B)
    (lin : LinearOn (A ∪ B)) (rank : ∀ b ∈ A ∪ B, b.card ≤ r)
    (many : r < A.card) (noPole : ∀ x, ∃ a ∈ A, x ∉ a)
    (meet : ∀ a ∈ A, ∀ b ∈ B, ∃ x ∈ a, x ∈ b) :
    B.card ≤ r+(r-1)*(r-1) := by
  classical
  have sa : A ⊆ A ∪ B := Finset.subset_union_left
  have sb : B ⊆ A ∪ B := Finset.subset_union_right
  by_cases hh : ∃ a ∈ A, ∃ c ∈ A, a ≠ c ∧ ∃ x, x ∈ a ∧ x ∈ c
  · obtain ⟨a,ha,c,hc,ne,x,xa,xc⟩ := hh
    have h := avoiding_le_grid lin sb (sa ha) (sa hc) ne xa xc (meet a ha) (meet c hc)
    obtain ⟨u,hu,xu⟩ := noPole x
    have hstar := (deg_le_of_transversal lin sb xu (meet u hu)).trans (rank u (sa hu))
    have cap := Nat.mul_le_mul (Nat.sub_le_sub_right (rank a (sa ha)) 1) (Nat.sub_le_sub_right (rank c (sa hc)) 1)
    have eq := Finset.card_filter_add_card_filter_not (s:=B) (x ∈ ·)
    unfold deg at hstar
    omega
  · by_cases emp : B = ∅
    · simp [emp]
    obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    have small (x) : deg A x ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha c hc
      obtain ⟨ha,xa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hc,xc⟩ := Finset.mem_filter.mp hc
      by_contra ne
      exact hh ⟨a,ha,c,hc,ne,x,xa,xc⟩
    have sums := degree_on_block lin (sb hb) sa (Finset.disjoint_left.mp sep.symm hb) (by
      intro a ha
      obtain ⟨x,xa,xb⟩ := meet a ha b hb
      exact ⟨x,xb,xa⟩)
    have bound := Finset.sum_le_sum (s:=b) (g:=fun _ => 1) (fun x _ => small x)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at bound
    have cap := rank b (sb hb)
    omega


/-- If the opposite family is at its rank bound, any point on two lines of A
must lie on r opposite lines. The parameter r is written as t+1. -/
private theorem saturated_degree {F A B : Finset (Finset V)} (t : ℕ)
    (lin : LinearOn F) (sa : A ⊆ F) (sb : B ⊆ F)
    (rank : ∀ b ∈ F, b.card ≤ t+1) (cardB : B.card = (t+1)*t+1)
    (meet : ∀ a ∈ A, ∀ b ∈ B, ∃ x ∈ a, x ∈ b)
    {x : V} (high : 1 < deg A x) (upper : deg B x ≤ t+1) : deg B x = t+1 := by
  obtain ⟨a,ma,c,mc,ne⟩ := Finset.one_lt_card.mp high
  obtain ⟨ha,xa⟩ := Finset.mem_filter.mp ma
  obtain ⟨hc,xc⟩ := Finset.mem_filter.mp mc
  have h := avoiding_le_grid lin sb (sa ha) (sa hc) ne xa xc (meet a ha) (meet c hc)
  have sizeA := rank a (sa ha)
  have sizeC := rank c (sa hc)
  have grid := Nat.mul_le_mul (show a.card-1 ≤ t by omega) (show c.card-1 ≤ t by omega)
  have eq := Finset.card_filter_add_card_filter_not (s:=B) (x ∈ ·)
  rw [cardB, Nat.add_mul, one_mul] at eq
  unfold deg at upper ⊢
  omega

private theorem full_block {S : Finset (Finset V)} {a : Finset V} (t : ℕ)
    (rank : a.card ≤ t+1) (upper : ∀ x, deg S x ≤ t+1)
    (count : ∑ x ∈ a, deg S x = (t+1)*t+1) :
    a.card = t+1 ∧ ∀ x ∈ a, 0 < deg S x := by
  have bound (T : Finset V) : ∑ x ∈ T, deg S x ≤ (t+1)*T.card := by
    calc
      _ ≤ ∑ _x ∈ T, (t+1) := Finset.sum_le_sum fun x _ => upper x
      _ = _ := by simp [Nat.mul_comm]
  have eq : a.card = t+1 := by
    by_contra diff
    have := Nat.mul_le_mul_left (t+1) (show a.card ≤ t by omega)
    have := bound a
    omega
  refine ⟨eq, ?_⟩
  intro x hx
  have h := bound (a.erase x)
  rw [Finset.card_erase_of_mem hx,eq] at h
  simp at h
  have := Finset.sum_erase_add a (deg S) hx
  omega

/-- Two non-concurrent families cannot both attain r(r-1)+1 lines if all cross
pairs intersect and the union is linear of rank at most r, for every r ≥ 2. -/
theorem no_equal_crossing_extremes (A B : Finset (Finset V)) (t : ℕ) (ht : 0 < t)
    (sep : Disjoint A B) (lin : LinearOn (A ∪ B))
    (rank : ∀ b ∈ A ∪ B, b.card ≤ t+1)
    (ha : A.card = (t+1)*t+1) (hb : B.card = (t+1)*t+1)
    (missA : ∀ x, ∃ a ∈ A, x ∉ a) (missB : ∀ x, ∃ b ∈ B, x ∉ b)
    (crossing : ∀ a ∈ A, ∀ b ∈ B, ∃ x ∈ a, x ∈ b) : False := by
  classical
  let r := t+1
  let q := (t+1)*t+1
  have sa : A ⊆ A ∪ B := Finset.subset_union_left
  have sb : B ⊆ A ∪ B := Finset.subset_union_right
  have rev (b) (h : b ∈ B) (a) (g : a ∈ A) : ∃ x ∈ b, x ∈ a := by
    obtain ⟨x,xa,xb⟩ := crossing a g b h
    exact ⟨x,xb,xa⟩
  have da (x) : deg A x ≤ r := by
    obtain ⟨b,hb',xm⟩ := missB x
    exact (deg_le_of_transversal lin sa xm (rev b hb')).trans (rank b (sb hb'))
  have db (x) : deg B x ≤ r := by
    obtain ⟨a,ha',xm⟩ := missA x
    exact (deg_le_of_transversal lin sb xm (crossing a ha')).trans (rank a (sa ha'))
  have onA (a) (h : a ∈ A) : ∑ x ∈ a, deg B x = q :=
    (degree_on_block lin (sa h) sb (Finset.disjoint_left.mp sep h) (crossing a h)).trans hb
  have shape (a) (h : a ∈ A) := full_block t (rank a (sa h)) db (onA a h)
  let U := A.biUnion id
  have full (a) (h : a ∈ A) : U.filter (· ∈ a) = a := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hx => ⟨Finset.mem_biUnion.mpr ⟨a,h,hx⟩,hx⟩⟩
  have vol : ∑ x ∈ U, deg A x = q*r := by
    rw [sum_deg]
    calc
      _ = ∑ _a ∈ A, r := Finset.sum_congr rfl fun a h => by rw [full a h, (shape a h).1]
      _ = _ := by simp [ha,q,r]
  have prod : ∑ x ∈ U, deg A x * deg B x = q*q := by
    rw [sum_deg_mul]
    calc
      _ = ∑ _a ∈ A, q := Finset.sum_congr rfl fun a h => by rw [full a h, onA a h]
      _ = _ := by simp [ha,q]
  let extra (x : V) := if 1 < deg A x then t else 0
  have local_eq (x) (hx : x ∈ U) : deg A x * deg B x = deg A x + r * extra x := by
    obtain ⟨a,ha',xa⟩ := Finset.mem_biUnion.mp hx
    have posA : 0 < deg A x := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha',xa⟩⟩
    have posB := (shape a ha').2 x xa
    by_cases h : 1 < deg A x
    · have hB := saturated_degree t lin sa sb rank hb crossing h (db x)
      have hA := saturated_degree t lin sb sa rank ha rev (by omega : 1 < deg B x) (da x)
      simp only [extra,ite_eq_left h,hA,hB,r]
      ring
    · have hA : deg A x = 1 := by omega
      have hB : deg B x = 1 := by
        by_contra hn
        have := saturated_degree t lin sb sa rank ha rev (by omega : 1 < deg B x) (da x)
        omega
      simp [extra,hA,hB]
  have final := Finset.sum_congr (s₁:=U) rfl local_eq
  rw [prod,Finset.sum_add_distrib,vol,← Finset.mul_sum] at final
  have dvd : r ∣ q*q := ⟨q+∑ x ∈ U, extra x, by simpa [Nat.mul_add,Nat.mul_comm] using final⟩
  have hz := Nat.mod_eq_zero_of_dvd dvd
  have one : 1 % r = 1 := Nat.mod_eq_of_lt (by dsimp [r];omega)
  have modulus : q % r = 1 := by
    change (r*t+1)%r=1
    rw [Nat.add_mod]
    simp [one]
  rw [Nat.mul_mod,modulus,one_mul,one] at hz
  contradiction


end EFLResearch
