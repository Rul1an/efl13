module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Tails
@[expose] public section

namespace EFL13M33Three.QuadNine.OddTwo.Small.Range
open Finset LL
open EFL13Geometry (Family)
open Tri (Rows)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {w ink k n : ℕ} {p q r : Tags} {pool : CellList}
  {pass : safe ink pool = true} {A : Rows}

/-- A single banned cell may depend on the last row's key. -/
def without (pool : CellList) (D : Kit) (b : Cell) : Tags :=
  let (w,p,q,r) := D
  (pool.filter (fun z => z != b)).map fun z =>
    (z,avoid w (p++q++r) (fun u => z == u))

def exam (ink : ℕ) (pool : CellList) (a b c d : ℕ) (D : Kit) (skip : ℕ → Cell) : Bool :=
  let (w,p,q,r) := D
  let x := rowList ink w a p
  let y := rowList ink w b q
  let z := rowList ink w c r
  kitOK pool a b c D &&
    x.all fun i => y.all fun j => !legal a b i.1 j.1 ||
      z.all fun l => !legal a c i.1 l.1 || !legal b c j.1 l.1 ||
        cut (w &&& i.2 &&& j.2 &&& l.2) d (without pool D (skip l.1))

def Pattern (ink : ℕ) (pool : CellList) (a b c d : ℕ) : Prop :=
  ∃ D skip, exam ink pool a b c d D skip = true

theorem ofChecked {a b c d : ℕ} (h : Checked ink pool a b c d) :
    Pattern ink pool a b c d := by
  obtain ⟨D,t⟩ := h
  exact ⟨D,fun _ => (0,1),t⟩

theorem exam_clip {a b c d : ℕ} {D : Kit} {skip : ℕ → Cell}
    (h : exam ink pool (min 2 a) (min 2 b) (min 2 c) d D skip = true) :
    exam ink pool a b c d D skip = true := by
  have one (j : ℕ) : min 2 j = 1 ↔ j = 1 := by omega
  have zero (j : ℕ) : min 2 j = 0 ↔ j = 0 := by omega
  have low (j : ℕ) : min 2 j ≤ 1 ↔ j ≤ 1 := by omega
  have eq (j : ℕ) : (min 2 j == 1) = (j == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,one]
  have needEq (j : ℕ) : need (min 2 j) = need j := by
    by_cases h : j ≤ 2
    · rw [min_eq_right h]
    rw [min_eq_left (by omega : 2 ≤ j),need,need,ite_eq_right (by decide),ite_eq_right (by omega)]
  have valid (j : ℕ) (t : Tags) : validTags D.1 (min 2 j) pool t = validTags D.1 j pool t := by
    rw [validTags,validTags,needEq]
  simp only [exam,kitOK,valid,rowList,one,zero,low,legal,eq] at h
  exact h

def Need (H : Template) (A : Rows) : Prop :=
    ∃ B : Board, B.card + (doubles A).card ≤ 4 ∧
      ∀ U ⊆ H.pool \ B, U.card = (doubles A).card → ∃ V, Tail H A U V
theorem clearCell {b : Cell} {U : Board} (k : ℕ)
    (holes : ∀ z ∈ U, ∃ t ∈ without pool (w,p,q,r) b, t.1 = z ∧ t.2.testBit k = true) :
    ∀ z ∈ U, z ∉ picked p k ∧ z ∉ picked q k ∧ z ∉ picked r k := by
  intro z h
  obtain ⟨t,mt,eq,bit⟩ := holes z h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mt
  change u = z at eq
  subst u
  have off : z ∉ picked (p++q++r) k := by
    intro m
    have := avoidOK (w:=w) (bad:=fun y => z == y) bit z m
    simp at this
  simp only [picked,List.filter_append,List.map_append,List.toFinset_append,
    mem_union,not_or] at off ⊢
  exact ⟨off.1.1,off.1.2,off.2⟩

theorem solvePattern {d : ℕ} (s : Standard n A)
    (fits : ∀ i, (A i).card = 1 → Fits (colour ink) 0 (A i))
    (large : 2 ≤ (A 0).card) (room : 4 ≤ pool.toFinset.card)
    (le : (doubles A).card ≤ d) (cap : d ≤ 3)
    (h : Pattern ink pool (min 2 (A 1).card) (min 2 (A 2).card) (min 2 (A 3).card) d) :
    Need (make ink pool pass) A := by
  obtain ⟨⟨w,p,q,r⟩,skip,t⟩ := h
  have ok := exam_clip t
  simp only [exam,kitOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨vp,vq⟩,vr⟩,pq⟩,pr⟩,qr⟩,lp,lq,lr⟩,check⟩ := ok
  obtain ⟨x,hx,kx,sx⟩ := rowOK ink w p (s.matchings 1) (s.across 1) lp (fits 1)
  obtain ⟨y,hy,ky,sy⟩ := rowOK ink w q (s.matchings 2) (s.across 2) lq (fits 2)
  obtain ⟨z,hz,kz,sz⟩ := rowOK ink w r (s.matchings 3) (s.across 3) lr (fits 3)
  have pick := check x hx y hy
  rw [keyOK kx ky (s.apart 1 2 (by decide)),Bool.not_true,Bool.false_or,List.all_eq_true] at pick
  have result := pick z hz
  rw [keyOK kx kz (s.apart 1 3 (by decide)),keyOK ky kz (s.apart 2 3 (by decide)),
    Bool.not_true,Bool.false_or,Bool.false_or] at result
  let b := skip z.1
  refine ⟨{b},by rw [card_singleton]; omega,?_⟩
  intro V sub countV
  change V ⊆ pool.toFinset \ {b} at sub
  have space : d ≤ (pool.toFinset \ {b}).card := by
    have lim := card_le_card_sdiff_add_card (s:=pool.toFinset) (t:={b})
    rw [card_singleton] at lim
    omega
  obtain ⟨U,vu,us,size⟩ := exists_subsuperset_card_eq sub (countV.trans_le le) space
  have cover : ∀ u ∈ U, ∃ t ∈ without pool (w,p,q,r) b, t.1 = u := by
    intro u m
    obtain ⟨i,j⟩ := mem_sdiff.mp (us m)
    have h : u ∈ pool.filter (fun v => v != b) :=
      List.mem_filter.mpr ⟨List.mem_toFinset.mp i,bne_iff_ne.mpr (fun e => j (mem_singleton.mpr e))⟩
    exact ⟨_,List.mem_map_of_mem (f:=fun a => (a,avoid w (p++q++r) (fun b => a == b))) h,rfl⟩
  obtain ⟨k,bits,holes⟩ := cutOK result cover size
  simp only [Nat.testBit_and,Bool.and_eq_true] at bits
  obtain ⟨⟨⟨bit,bx⟩,by'⟩,bz⟩ := bits
  obtain ⟨mp,ip,jp,cp⟩ := validTagsOK vp bit
  obtain ⟨mq,iq,jq,cq⟩ := validTagsOK vq bit
  obtain ⟨mr,ir,jr,cr⟩ := validTagsOK vr bit
  have spare := clearCell k holes
  have dpq := disjoint_left.mp (apartTagsOK (k:=k) pq)
  have dpr := disjoint_left.mp (apartTagsOK (k:=k) pr)
  have dqr := disjoint_left.mp (apartTagsOK (k:=k) qr)
  refine ⟨![∅,picked p k,picked q k,picked r k],?_,?_,?_,?_,?_⟩
  · intro i
    rcases fourIdx i with rfl|rfl|rfl|rfl
    · exact empty_subset _
    · exact fun u h => mem_sdiff.mpr ⟨mem_filter.mpr ⟨mp h,sx k bx u h⟩,fun e => (spare u (vu e)).1 h⟩
    · exact fun u h => mem_sdiff.mpr ⟨mem_filter.mpr ⟨mq h,sy k by' u h⟩,fun e => (spare u (vu e)).2.1 h⟩
    · exact fun u h => mem_sdiff.mpr ⟨mem_filter.mpr ⟨mr h,sz k bz u h⟩,fun e => (spare u (vu e)).2.2 h⟩
  · intro i
    rcases fourIdx i with rfl|rfl|rfl|rfl
    · exact fun _ h => (notMem_empty _ h).elim
    · exact ip
    · exact iq
    · exact ir
  · intro i
    rcases fourIdx i with rfl|rfl|rfl|rfl
    · exact fun _ h => (notMem_empty _ h).elim
    · exact jp
    · exact jq
    · exact jr
  · intro i j u h l
    rcases fourIdx i with rfl|rfl|rfl|rfl <;> rcases fourIdx j with rfl|rfl|rfl|rfl <;>
      first
      | rfl
      | exact (notMem_empty _ h).elim
      | exact (notMem_empty _ l).elim
      | exact (dpq h l).elim
      | exact (dpq l h).elim
      | exact (dpr h l).elim
      | exact (dpr l h).elim
      | exact (dqr h l).elim
      | exact (dqr l h).elim
  · intro i
    have aux (n m : ℕ) (h : need n ≤ m) (small : n ≤ 1) : 5 ≤ 2*n+m := by
      rw [need,ite_eq_left small] at h
      omega
    rcases fourIdx i with rfl|rfl|rfl|rfl
    · exact fun h => False.elim (Nat.not_le.mpr (show 1 < (A 0).card from large) h)
    · exact aux _ _ cp
    · exact aux _ _ cq
    · exact aux _ _ cr

/-- The first coordinate counts holes, the others specify the clipped sizes of
    rows 1, 2 and 3. If all rows have at least two edges no tail is necessary. -/
abbrev Cases (k b c d : ℕ) :=
  (b = 2 ∧ c = 0 ∧ d = 0 ∧ k ≤ 0) ∨
  (b = 1 ∧ c = 1 ∧ d = 1 ∧ k ≤ 0) ∨
  (b = 2 ∧ c = 1 ∧ d = 0 ∧ k ≤ 1) ∨
  (b = 2 ∧ c = 1 ∧ d = 1 ∧ k ≤ 1) ∨
  (b = 2 ∧ c = 2 ∧ d = 0 ∧ k ≤ 2) ∨
  (b = 2 ∧ c = 2 ∧ d = 1 ∧ k ≤ 3)

theorem casesOK : ∀ a b c d : Fin 5,
    d.val < 2 → d ≤ c → c ≤ b → b ≤ a → 7 ≤ a.val+b.val+c.val+d.val →
    Cases ((if a.val = 2 then 1 else 0) + (if b.val = 2 then 1 else 0) +
      (if c.val = 2 then 1 else 0) + (if d.val = 2 then 1 else 0))
      (min 2 b.val) (min 2 c.val) (min 2 d.val) := by decide +kernel

structure Suite (ink : ℕ) (pool : CellList) (e : ℕ) : Prop where
  room : 4 ≤ pool.toFinset.card
  low : 2 ≤ e
  high : e ≤ 3
  emptyPair : Pattern ink pool 2 0 0 0
  threeSingles : Pattern ink pool 1 1 1 0
  mixed : Pattern ink pool 2 1 0 1
  twoSingles : Pattern ink pool 2 1 1 1
  empty : Pattern ink pool 2 2 0 2
  single : Pattern ink pool 2 2 1 e

theorem suiteCover {e : ℕ} (a : Suite ink pool e)
    (lo : 7 ≤ n) (extra : n = 7 → 3 ≤ e) : TailCover n 4 (make ink pool pass) := by
  intro A s fit
  have ab : (A 1).card ≤ (A 0).card := s.sorted (by decide : (0 : Fin 4) ≤ 1)
  have bc : (A 2).card ≤ (A 1).card := s.sorted (by decide : (1 : Fin 4) ≤ 2)
  have cd : (A 3).card ≤ (A 2).card := s.sorted (by decide : (2 : Fin 4) ≤ 3)
  have mass := s.mass
  unfold Tri.total at mass
  have top : (A 0).card < 5 := by
    have sub : support (A 0) ⊆ firstNine := by
      intro x h
      obtain ⟨v,m,l⟩ := mem_biUnion.mp h
      exact (s.matchings 0).inside _ m l
    have bound := card_le_card sub
    rw [(s.matchings 0).card,show firstNine.card = 9 by decide +kernel] at bound
    omega
  have large : 2 ≤ (A 0).card := by omega
  by_cases all : 2 ≤ (A 3).card
  · have ge (i : Fin 4) : 2 ≤ (A i).card :=
      all.trans (s.sorted (show i ≤ (3 : Fin 4) by omega))
    refine ⟨∅,?_,fun U _ _ => ⟨fun _ => ∅,fun _ => empty_subset _,?_,?_,?_,?_⟩⟩
    · simp only [card_empty,zero_add]
      exact (card_le_univ _).trans (by simp)
    · exact fun _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ h => (notMem_empty _ h).elim
    exact fun i h => False.elim (Nat.not_le.mpr (show 1 < (A i).card from ge i) h)
  have num : (doubles A).card =
      (if (A 0).card = 2 then 1 else 0) + (if (A 1).card = 2 then 1 else 0) +
      (if (A 2).card = 2 then 1 else 0) + (if (A 3).card = 2 then 1 else 0) := by
    rw [doubles,card_filter,show (univ : Finset (Fin 4)) = {0,1,2,3} by decide,
      sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
    simp only [Nat.add_assoc]
  have forms : Cases (doubles A).card (min 2 (A 1).card) (min 2 (A 2).card)
      (min 2 (A 3).card) := by
    rw [num]
    exact casesOK ⟨_,top⟩ ⟨(A 1).card,by omega⟩ ⟨(A 2).card,by omega⟩
      ⟨(A 3).card,by omega⟩ (Nat.lt_of_not_ge all) cd bc ab (lo.trans mass.ge)
  have use {d : ℕ} := solvePattern (pass:=pass) (d:=d) s fit large a.room
  rcases forms with ⟨i,j,k,p⟩|⟨i,j,k,p⟩|⟨i,j,k,p⟩|⟨i,j,k,p⟩|⟨i,j,k,p⟩|⟨i,j,k,p⟩
  · exact use p (by decide) (by rw [i,j,k];exact a.emptyPair)
  · exact use p (by decide) (by rw [i,j,k];exact a.threeSingles)
  · exact use p (by decide) (by rw [i,j,k];exact a.mixed)
  · exact use p (by decide) (by rw [i,j,k];exact a.twoSingles)
  · exact use p (by decide) (by rw [i,j,k];exact a.empty)
  have low := a.low
  have bound : (doubles A).card ≤ e := by
    by_cases h : n = 7
    · exact p.trans (extra h)
    have above : (A 0).card ≠ 2 := by omega
    rw [num,ite_eq_right above,ite_eq_right (by omega : (A 3).card ≠ 2)]
    split <;> split <;> omega
  exact use bound a.high (by rw [i,j,k];exact a.single)

theorem suiteRobust {e : ℕ} (cert : Suite ink pool e)
    (lo : 7 ≤ n) (extra : n = 7 → 3 ≤ e) : Robust n 4 (make ink pool pass) :=
  robust_of_tail (suiteCover cert lo extra)


end EFL13M33Three.QuadNine.OddTwo.Small.Range
