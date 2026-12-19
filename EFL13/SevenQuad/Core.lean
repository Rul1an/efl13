module
public import EFL13.SkStar
public import EFL13.MaskBridge
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Bitwise
@[expose] public section

namespace EFLSevenQuads
open Finset EFLSK EFLMask

namespace EflAux0362
def pop (n : Nat) : Nat := n.bitIndices.length
def hit (a b : Nat) : Bool := decide (EFLTree.overlap 13 a b ≤ 1)
def acceptable (n : Nat) : Bool :=
  decide (pop n = 4) && hit n 31 && hit n 225 && hit n 1793

def candSpec : List Nat := (List.range 8192).filter acceptable

def expand (recur : List Nat → List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | a :: as => ((recur (as.filter (hit a))).map (a :: ·)) ++ expand recur as

end EflAux0362
open EflAux0362 (pop hit acceptable candSpec expand)
def cand : List Nat := [2338, 2340, 2344, 2352, 2370, 2372, 2376, 2384, 2434, 2436, 2440, 2448, 2594, 2596, 2600, 2608, 2626, 2628, 2632, 2640, 2690, 2692, 2696, 2704, 3106, 3108, 3112, 3120, 3138, 3140, 3144, 3152, 3202, 3204, 3208, 3216, 4386, 4388, 4392, 4400, 4418, 4420, 4424, 4432, 4482, 4484, 4488, 4496, 4642, 4644, 4648, 4656, 4674, 4676, 4680, 4688, 4738, 4740, 4744, 4752, 5154, 5156, 5160, 5168, 5186, 5188, 5192, 5200, 5250, 5252, 5256, 5264, 6178, 6180, 6184, 6192, 6210, 6212, 6216, 6224, 6274, 6276, 6280, 6288, 6402, 6404, 6408, 6416, 6432, 6464, 6528, 6658, 6660, 6664, 6672, 6688, 6720, 6784, 7170, 7172, 7176, 7184, 7200, 7232, 7296]

namespace EflAux0362
/-- Enumerate increasing subsequences of length k with pairwise compatible masks. -/
def generate : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, as => expand (generate k) as

end EflAux0362
open EflAux0362 (generate)
private theorem expand_complete {l : List Nat} {xs : List Nat} {k : Nat}
    (hrec : ∀ {s t : List Nat}, t.length = k → t.Sublist s →
      t.Pairwise (fun a b => hit a b = true) → t ∈ generate k s)
    (hlen : xs.length = k+1) (hs : xs.Sublist l)
    (hpair : xs.Pairwise (fun a b => hit a b = true)) :
    xs ∈ expand (generate k) l := by
  induction l with
  | nil =>
    have : xs = [] := List.sublist_nil.mp hs
    simp [this] at hlen
  | cons a l ih =>
    rcases List.sublist_cons_iff.mp hs with drop | ⟨ys,he,keep⟩
    · simp only [expand,List.mem_append]
      exact .inr (ih drop)
    · subst xs
      rw [List.pairwise_cons] at hpair
      have hsub : ys.Sublist (l.filter (hit a)) := by
        have hh : ys.filter (hit a) = ys := List.filter_eq_self.mpr hpair.1
        rw [← hh]
        exact keep.filter _
      rw [expand,List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨ys,hrec (by simpa using hlen) hsub hpair.2,rfl⟩)

private theorem generate_complete {l : List Nat} {xs : List Nat} {k : Nat}
    (hlen : xs.length = k) (hs : xs.Sublist l)
    (hpair : xs.Pairwise (fun a b => hit a b = true)) :
    xs ∈ generate k l := by
  induction k generalizing xs l with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp hlen
    subst xs
    simp [generate]
  | succ k ih => exact expand_complete ih hlen hs hpair

private theorem expand_sound {l xs : List Nat} {k : Nat}
    (hrec : ∀ {s t : List Nat}, t ∈ generate k s →
      t.length = k ∧ t.Sublist s ∧ t.Pairwise (fun a b => hit a b = true))
    (h : xs ∈ expand (generate k) l) :
    xs.length = k+1 ∧ xs.Sublist l ∧ xs.Pairwise (fun a b => hit a b = true) := by
  induction l with
  | nil => simp [expand] at h
  | cons a l ih =>
    rw [expand,List.mem_append] at h
    rcases h with left | right
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp left
      obtain ⟨ln,hs,hp⟩ := hrec hy
      refine ⟨by simp [ln], (hs.trans List.filter_sublist).cons_cons _, List.pairwise_cons.mpr ⟨?_,hp⟩⟩
      intro z hz
      exact (List.mem_filter.mp (hs.subset hz)).2
    · obtain ⟨ln,hs,hp⟩ := ih right
      exact ⟨ln,hs.cons _,hp⟩

private theorem generate_sound {l xs : List Nat} {k : Nat} (h : xs ∈ generate k l) :
    xs.length = k ∧ xs.Sublist l ∧ xs.Pairwise (fun a b => hit a b = true) := by
  induction k generalizing l xs with
  | zero =>
    simp [generate] at h
    subst xs
    exact ⟨rfl,List.nil_sublist _,List.Pairwise.nil⟩
  | succ k ih => exact expand_sound ih h

namespace EflAux0362
def permutations : List (Fin 13) → List (Equiv.Perm (Fin 13))
  | [] => [Equiv.refl _]
  | x :: xs => (x :: xs).flatMap fun y =>
      (permutations xs).map fun e => e.trans (Equiv.swap x y)

def stabilisers : List (Equiv.Perm (Fin 13)) := do
  let a ← permutations [1,2,3,4]
  let b ← permutations [5,6,7]
  let c ← permutations [8,9,10]
  let d ← permutations [11,12]
  let e ← [Equiv.refl _, (Equiv.swap 5 8).trans ((Equiv.swap 6 9).trans (Equiv.swap 7 10))]
  pure (((a.trans b).trans c).trans (d.trans e))

def key (l : List Nat) : List Nat := l.insertionSort (· ≤ ·)
def relabel (e : Fin 13 ≃ Fin 13) (m : Nat) : Nat :=
  (m.bitIndices.map (fun i => 2 ^ (e (Fin.ofNat 13 i)).val)).sum

def seeds : List (List Nat) :=
  [[2338,2628,3208,4424,4656],
   [2338,2628,3208,4424,4738],
   [2338,2628,3208,4424,4752],
   [2338,2628,4424,4656,7296],
   [2338,2628,4424,4738,7184]]

def orbits : List (List Nat) :=
  seeds.flatMap fun s => stabilisers.map fun e => key (([31,225,1793] ++ s).map (relabel e))

def direct : List (List Nat) := (generate 5 cand).map (fun xs => key ([31,225,1793] ++ xs))
def leKey (a b : List Nat) : Prop := compare a b ≠ .gt
instance : DecidableRel leKey := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

def scan (recur : List (List Nat) → Bool) (a : List Nat) : List (List Nat) → Bool
  | [] => false
  | b::bs => if a == b then recur (b::bs) else if leKey a b then false else scan recur a bs

/-- Verify coverage of a sorted input list in a sorted register using a one-way scan. -/
def coversSorted : List (List Nat) → List (List Nat) → Bool
  | [], _ => true
  | a::as, bs => scan (coversSorted as) a bs

end EflAux0362
open EflAux0362 (permutations stabilisers key relabel seeds orbits direct leKey scan coversSorted)
def replay : Bool := coversSorted (direct.insertionSort leKey) (orbits.insertionSort leKey)

private theorem scan_sound {a : List Nat} {bs : List (List Nat)}
    {r : List (List Nat) → Bool} (hr : ∀ l, r l = true → ∀ x, x ∈ as → x ∈ l)
    (ok : scan r a bs = true) : ∀ x, x ∈ a :: as → x ∈ bs := by
  induction bs with
  | nil => simp [scan] at ok
  | cons b bs ih =>
    rw [scan] at ok
    split at ok
    · rename_i h
      have e : a = b := beq_iff_eq.mp h
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · exact List.mem_cons.mpr (.inl (hx.trans e))
      · exact hr _ ok _ hx
    · split at ok
      · contradiction
      · exact fun x hx => List.mem_cons_of_mem _ (ih ok x hx)

private theorem covers_sound {as bs : List (List Nat)} (ok : coversSorted as bs = true) :
    ∀ x, x ∈ as → x ∈ bs := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih => exact scan_sound (fun _ h => ih h) ok

private theorem direct_covered (closed : replay = true) {xs} (h : xs ∈ generate 5 cand) :
    key ([31,225,1793] ++ xs) ∈ orbits := by
  have h₁ : key ([31,225,1793] ++ xs) ∈ direct := List.mem_map.mpr ⟨xs,h,rfl⟩
  have h₂ : key ([31,225,1793] ++ xs) ∈ direct.insertionSort leKey := (List.perm_insertionSort leKey _).mem_iff.mpr h₁
  exact (List.perm_insertionSort leKey _).mem_iff.mp (covers_sound closed _ h₂)

private theorem maskSet_mask (L : Finset (Fin 13)) : maskSet (mask L) = L := by
  ext x
  simp only [maskSet,mem_filter,mem_univ,true_and,testBit_mask]
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := mem_map.mp hx
    exact (Fin.val_injective hxy) ▸ hy
  · intro hx
    exact mem_map.mpr ⟨x,hx,rfl⟩

private theorem mask_bound (L : Finset (Fin 13)) : mask L < 8192 := by
  have b : mask L ≤ mask (univ : Finset (Fin 13)) :=
    sum_le_sum_of_subset (subset_univ L)
  have e : mask (univ : Finset (Fin 13)) = 8191 := by decide
  omega

private theorem relabel_sound (e : Fin 13 ≃ Fin 13) {m : Nat} (hm : m < 8192) :
    relabel e m = mask ((maskSet m).image e) := by
  let f (i : ℕ) := Fin.ofNat 13 i
  have bound (i : ℕ) (hi : i ∈ m.bitIndices.toFinset) : i < 13 := by
    by_contra! h
    have e₁ : m < 2 ^ i := hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have e₂ := Nat.testBit_eq_false_of_lt e₁
    have e₃ := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
    simp_all
  have inj : Set.InjOn f (m.bitIndices.toFinset : Set ℕ) := by
    intro a ha b hb eq
    have av := bound a ha
    have bv := bound b hb
    simpa [f,Fin.val_ofNat,Nat.mod_eq_of_lt av,Nat.mod_eq_of_lt bv] using congrArg Fin.val eq
  have eq : m.bitIndices.toFinset.image f = maskSet m := by
    ext x
    simp only [mem_image,maskSet,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hh := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      simpa [f,Fin.val_ofNat,Nat.mod_eq_of_lt (bound i hi)] using hh
    · intro hx
      exact ⟨x.val,List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr hx),by simp [f]⟩
  rw [relabel, mask, ← eq, sum_image e.injective.injOn, sum_image inj]
  exact (List.sum_toFinset _ Nat.bitIndices_nodup).symm

namespace EflAux0362
def decodePerm : List (Fin 13) → Nat → Equiv.Perm (Fin 13)
  | [], _ => Equiv.refl _
  | x :: xs, code =>
      (decodePerm xs (code / (x::xs).length)).trans (Equiv.swap x ((x::xs)[code % (x::xs).length]?.getD x))

def decodeStab (code : Nat) : Equiv.Perm (Fin 13) :=
  let a := decodePerm [1,2,3,4] (code % 24)
  let b := decodePerm [5,6,7] ((code / 24) % 6)
  let c := decodePerm [8,9,10] ((code / 144) % 6)
  let d := decodePerm [11,12] ((code / 864) % 2)
  let e := if code / 1728 = 0 then Equiv.refl _ else
    (Equiv.swap 5 8).trans ((Equiv.swap 6 9).trans (Equiv.swap 7 10))
  (((a.trans b).trans c).trans (d.trans e))

def shardDirect (a b : Nat) : List (List Nat) :=
  let tail := cand.filter (fun m => decide (b < m) && hit a m && hit b m)
  (generate 3 tail).map (fun xs => key ([31,225,1793,a,b] ++ xs))

def shardOrbits (rows : List (Nat × Nat)) : List (List Nat) :=
  rows.map fun (i,c) => key (([31,225,1793] ++ seeds[i]?.getD []).map (relabel (decodeStab c)))

end EflAux0362
open EflAux0362 (decodePerm decodeStab shardDirect shardOrbits)
def shardOK (a b : Nat) (rows : List (Nat × Nat)) : Bool :=
  coversSorted ((shardDirect a b).insertionSort leKey) ((shardOrbits rows).insertionSort leKey)

private theorem cand_mem (complete : ∀ m ∈ candSpec, m ∈ cand)
    (L : Finset (Fin 13)) (len : L.card = 4)
    (one : ∀ a ∈ ([31,225,1793] : List Nat), (L ∩ maskSet a).card ≤ 1) :
    mask L ∈ cand := by
  apply complete
  rw [candSpec,List.mem_filter,List.mem_range]
  refine ⟨mask_bound L,?_⟩
  have E (a : Nat) (ha : a ∈ ([31,225,1793] : List Nat)) : hit (mask L) a = true := by
    have e : mask (maskSet a) = a := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    rw [hit,decide_eq_true_eq,← e,overlap_mask]
    exact one a ha
  have p : pop (mask L) = 4 := by
    have e : (mask L).bitIndices.toFinset = L.map Fin.valEmbedding := by
      ext i
      simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_mask]
    rw [pop,← List.toFinset_card_of_nodup Nat.bitIndices_nodup,e,card_map,len]
  simp [acceptable,p,E]

private theorem toFinset_map {α β} [DecidableEq α] [DecidableEq β] (l : List α) (f : α → β) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp only [List.mem_toFinset,mem_image,List.mem_map]

/-- The finite coverage input needed by the geometric theorem. -/
def CoverReady : Prop :=
  ∀ xs ∈ generate 5 cand, ∃ seed ∈ seeds, ∃ e : Fin 13 ≃ Fin 13,
    key (([31,225,1793] ++ seed).map (relabel e)) = key ([31,225,1793] ++ xs)

theorem ready_of_replay (checked : replay = true) : CoverReady := by
  intro xs h
  obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp (direct_covered checked h)
  obtain ⟨e,_,he⟩ := List.mem_map.mp hh
  exact ⟨s,hs,e,he⟩

theorem register_reaches {P : Finset (Finset (Fin 13))}
    (complete : ∀ m ∈ candSpec, m ∈ cand) (checked : CoverReady)
    (card : P.card = 5)
    (len : ∀ L ∈ P, L.card = 4)
    (lin : ∀ L ∈ P, ∀ M ∈ P, L ≠ M → (L ∩ M).card ≤ 1)
    (one : ∀ L ∈ P, ∀ a ∈ ([31,225,1793] : List Nat), (L ∩ maskSet a).card ≤ 1) :
    ∃ seed ∈ seeds, ∃ e : Fin 13 ≃ Fin 13,
      ([31,225,1793].map maskSet).toFinset ∪ P =
        ((([31,225,1793] ++ seed).map maskSet).toFinset.image (fun L : Finset (Fin 13) => L.image e)) := by
  classical
  let s := cand.filter (fun m => decide (m ∈ P.image mask))
  have sub : s.Sublist cand := List.filter_sublist
  have snodup : s.Nodup := (by decide : cand.Nodup).sublist sub
  have eq : s.toFinset = P.image mask := by
    ext m
    simp only [s, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hm => ⟨by
      obtain ⟨L,hL,rfl⟩ := mem_image.mp hm
      exact cand_mem complete L (len L hL) (one L hL), hm⟩⟩
  have ht : s.length = 5 := by
    rw [← List.toFinset_card_of_nodup snodup,eq,card_image_of_injective _ mask_injective,card]
  have hpair : s.Pairwise (fun a b => hit a b = true) := by
    apply List.Pairwise.imp_of_mem ?_ snodup
    intro a b ha hb ne
    obtain ⟨A,hA,rfl⟩ := mem_image.mp (eq ▸ List.mem_toFinset.mpr ha)
    obtain ⟨B,hB,rfl⟩ := mem_image.mp (eq ▸ List.mem_toFinset.mpr hb)
    rw [hit,decide_eq_true_eq,overlap_mask]
    exact lin A hA B hB (fun e => ne (congrArg mask e))
  obtain ⟨seed,hs,e,hKey⟩ := checked s (generate_complete ht sub hpair)
  have hk (l : List Nat) : ((key l).map maskSet).toFinset = (l.map maskSet).toFinset := by
    ext L
    simp only [List.mem_toFinset]
    exact ((List.perm_insertionSort (· ≤ ·) l).map maskSet).mem_iff
  have heq := congrArg (fun l : List Nat => (l.map maskSet).toFinset) hKey
  rw [hk,hk] at heq
  have mask_bounds : ∀ st ∈ seeds, ∀ m ∈ ([31,225,1793] ++ st), m < 8192 := by decide
  have rw_relabel : (([31,225,1793] ++ seed).map (relabel e)).map maskSet =
      (([31,225,1793] ++ seed).map maskSet).map (fun L : Finset (Fin 13) => L.image e) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro m hm
    simp [relabel_sound e (mask_bounds _ hs m hm),maskSet_mask]
  rw [rw_relabel,toFinset_map] at heq
  have rhs : (s.map maskSet).toFinset = P := by
    rw [toFinset_map,eq,image_image]
    simp [Function.comp_def,maskSet_mask]
  simp only [List.map_append,List.toFinset_append,rhs] at heq
  exact ⟨seed,hs,e,by simpa only [List.map_append,List.toFinset_append] using heq.symm⟩

def candidateBucketOK (k : Nat) : Bool :=
  ((List.range' (256*k) 256).filter acceptable).all (fun n => cand.contains n)

theorem candidates_of_buckets (check : ∀ k < 32, candidateBucketOK k = true) :
    ∀ m ∈ candSpec, m ∈ cand := by
  intro m hm
  obtain ⟨hl,ha⟩ := List.mem_filter.mp hm
  have b := List.mem_range.mp hl
  have klt : m / 256 < 32 := by omega
  have hc := List.all_eq_true.mp (check (m / 256) klt) m
  have h : m ∈ List.range' (256*(m/256)) 256 := List.mem_range'.mpr ⟨m % 256,by omega,by omega⟩
  simpa using hc (List.mem_filter.mpr ⟨h,ha⟩)

/-- Checking all valid first two masks, with an empty register for zero completions,
is sufficient to prove finite coverage. -/
theorem ready_of_shards
    (table : ∀ a ∈ cand, ∀ b ∈ cand, a < b → hit a b = true →
      ∃ rows, (∀ w ∈ rows, w.1 < 5) ∧ shardOK a b rows = true) : CoverReady := by
  intro xs hx
  obtain ⟨len,sub,linear⟩ := generate_sound hx
  obtain ⟨a, b, tail, rfl⟩ : ∃ a b tail, xs = a :: b :: tail := by
    cases xs with
    | nil => simp at len
    | cons a xs =>
      cases xs with
      | nil => simp at len
      | cons b tail => exact ⟨a,b,tail,rfl⟩
  have ha := sub.subset (List.mem_cons_self (a := a) (l := b :: tail))
  have hb := sub.subset (List.mem_cons_of_mem _ (List.mem_cons_self (a := b) (l := tail)))
  have inc : (a :: b :: tail).Pairwise (· < ·) := (List.isChain_iff_pairwise.mp (by decide : cand.IsChain (· < ·))).sublist sub
  obtain ⟨ac,inc⟩ := List.pairwise_cons.mp inc
  obtain ⟨bc,_⟩ := List.pairwise_cons.mp inc
  obtain ⟨ah,linear⟩ := List.pairwise_cons.mp linear
  obtain ⟨bh,tlin⟩ := List.pairwise_cons.mp linear
  obtain ⟨rows,idx,ok⟩ := table a ha b hb (ac _ (List.mem_cons_self ..)) (ah _ (List.mem_cons_self ..))
  let p := fun m => decide (b < m) && hit a m && hit b m
  have htl : tail.Sublist (cand.filter p) := by
    have hh : tail.filter p = tail := by
      apply List.filter_eq_self.mpr
      intro t ht
      simp only [p,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨bc _ ht,ah _ (List.mem_cons_of_mem _ ht)⟩,bh _ ht⟩
    rw [← hh]
    exact ((List.sublist_cons_self _ _).trans ((List.sublist_cons_self _ _).trans sub)).filter _
  have lt : tail.length = 3 := by simp at len; omega
  have branch : key ([31,225,1793,a,b] ++ tail) ∈ shardDirect a b :=
    List.mem_map.mpr ⟨tail,generate_complete lt htl tlin,rfl⟩
  have h := covers_sound ok _ ((List.perm_insertionSort leKey _).mem_iff.mpr branch)
  have hr : key ([31,225,1793,a,b] ++ tail) ∈ shardOrbits rows :=
    (List.perm_insertionSort leKey _).mem_iff.mp h
  obtain ⟨⟨i,c⟩,hm,hk⟩ := List.mem_map.mp hr
  have ilt : i < seeds.length := idx _ hm
  let seed := seeds[i]
  have hs : seed ∈ seeds := List.getElem_mem ilt
  have eq : seeds[i]?.getD [] = seed := by simp [seed, List.getElem?_eq_getElem ilt]
  have ke : key (([31,225,1793] ++ seed).map (relabel (decodeStab c))) =
      key ([31,225,1793] ++ a :: b :: tail) := by
    simpa only [eq,List.cons_append,List.nil_append] using hk
  exact ⟨seed,hs,decodeStab c,ke⟩

/-- Candidate second masks for a numeric prefix. -/
def validSeconds (a : Nat) : List Nat :=
  cand.filter (fun b => decide (a < b) && hit a b)

def emptySecondsOK (a : Nat) (nonempty : List Nat) : Bool :=
  ((validSeconds a).filter (fun b => !(nonempty.contains b))).all (fun b => shardOK a b [])

/-- A row of checks covers all second masks, including zero-completion branches. -/
def FirmFirst (a : Nat) : Prop :=
  ∃ nonempty : List Nat, emptySecondsOK a nonempty = true ∧
    ∀ b ∈ nonempty, ∃ rows, (∀ w ∈ rows, w.1 < 5) ∧ shardOK a b rows = true

theorem ready_of_first_rows (groups : ∀ a ∈ cand, FirmFirst a) : CoverReady := by
  apply ready_of_shards
  intro a ha b hb ab hbHit
  obtain ⟨nonempty,emptyCheck,positive⟩ := groups a ha
  by_cases on : b ∈ nonempty
  · exact positive b on
  · have hb' : b ∈ validSeconds a := List.mem_filter.mpr ⟨hb,by simp [ab,hbHit]⟩
    have hh : b ∈ (validSeconds a).filter (fun b => !(nonempty.contains b)) :=
      List.mem_filter.mpr ⟨hb',by simp [on]⟩
    exact ⟨[],by simp,List.all_eq_true.mp emptyCheck b hh⟩


end EFLSevenQuads
