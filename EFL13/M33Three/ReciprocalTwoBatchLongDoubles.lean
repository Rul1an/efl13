module
public import EFL13.M33Three.ReciprocalTwoBatchLongMasks
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Doubles
open Finset LL NineRows
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
open OddTwo.Small (col colour)
open OrbitRows.SlimCells (domain domain_ok)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

abbrev Fields := List (ℕ × ℕ)

def four (p : ℕ) : Bool :=
  let q := p &&& (p-1)
  let r := q &&& (q-1)
  r &&& (r-1) != 0

def screen (V : Fields) : Bool :=
  V.all fun a => V.all fun b => a.1 &&& b.1 != 0 || four (a.2 &&& b.2)

def marks (p : List Cell) (w m v : ℕ) : Bool :=
  decide (v < 2 ^ p.length) && p.zipIdx.all fun a =>
    !v.testBit a.2 || Masks.canUse w m a.1

def basic (R : Rep) (w : ℕ) (p : List Cell) (V : Fields) : Bool :=
  ((Stripe3.edges R).all fun m => R.contains m || (V.map Prod.fst).contains m) &&
  ((p.all fun z => decide (z.1 ∈ firstNine) &&
    (R ++ V.map Prod.fst).all fun m => !m.testBit z.1.val || col w m != z.2) &&
    ((V.all fun a => marks p w a.1 a.2) && screen V))

theorem lowerBit {p k : ℕ} (hit : (p &&& (p-1)).testBit k = true) :
    p.testBit k = true ∧ ∃ i < k, p.testBit i = true := by
  induction k generalizing p with
  | zero =>
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_zero,Nat.testBit_zero,decide_eq_true_eq,decide_eq_true_eq] at hit
    omega
  | succ k ih =>
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    refine ⟨hit.1,?_⟩
    by_cases odd : p % 2 = 1
    · exact ⟨0,Nat.succ_pos _,Nat.mod_two_eq_one_iff_testBit_zero.mp odd⟩
    have div : (p-1) / 2 = p / 2 - 1 := by omega
    rw [Nat.testBit_succ,Nat.testBit_succ,div] at hit
    obtain ⟨_,i,lt,h⟩ := ih (p:=p/2) (by rwa [Nat.testBit_and,Bool.and_eq_true])
    exact ⟨i+1,Nat.succ_lt_succ lt,by rwa [Nat.testBit_succ]⟩

theorem four_sound {p : ℕ} (yes : four p = true) :
    ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧
      p.testBit i = true ∧ p.testBit j = true ∧ p.testBit k = true ∧ p.testBit l = true := by
  let q := p &&& (p-1)
  let r := q &&& (q-1)
  have nz : r &&& (r-1) ≠ 0 := bne_iff_ne.mp yes
  obtain ⟨l,h⟩ := Nat.exists_testBit_of_ne_zero nz
  obtain ⟨rl,k,kl,rk⟩ := lowerBit h
  obtain ⟨qk,j,jk,qj⟩ := lowerBit rk
  obtain ⟨pj,i,ij,pi⟩ := lowerBit qj
  exact ⟨i,j,k,l,ij,jk,kl,pi,pj,(lowerBit qk).1,(lowerBit (lowerBit rl).1).1⟩

variable {p : List Cell} {w m v : ℕ} {V : Fields} {R : Rep} {e f : Line}

theorem bitLimit (h : marks p w m v = true) {i : ℕ} (hit : v.testBit i = true) :
    i < p.length := by
  by_contra! high
  have lim : v < 2^p.length := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have bound := lim.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) high)
  rw [Nat.testBit_lt_two_pow bound] at hit
  contradiction

theorem bitOK (h : marks p w (mask e) v = true) {i : ℕ} (hi : i < p.length)
    (hit : v.testBit i = true) :
    p[i].1 ∉ e ∧ colour w e ≠ p[i].2 := by
  have zipped : (p[i],i) ∈ p.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ zipped
  have keep : Masks.canUse w (mask e) p[i] = true := by simpa [hit] using ok
  simp only [Masks.canUse,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at keep
  exact ⟨fun m => Bool.false_ne_true (keep.1.symm.trans ((bit_mask e p[i].1).mpr m)),keep.2⟩

theorem count {a b : ℕ} (ha : marks p w (mask e) a = true)
    (hb : marks p w (mask f) b = true) (nd : p.Nodup)
    (ok : four (a &&& b) = true) :
    4 ≤ (options p.toFinset (colour w) {e,f}).card := by
  have valid (x : ℕ) (hit : (a &&& b).testBit x = true) :
      ∃ h : x < p.length, p[x] ∈ options p.toFinset (colour w) {e,f} := by
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    have h := bitLimit ha hit.1
    have s := bitOK ha h hit.1
    have t := bitOK hb h hit.2
    refine ⟨h,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem h),?_,?_⟩⟩
    · intro u
      obtain ⟨M,hm,xm⟩ := mem_biUnion.mp u
      rcases mem_insert.mp hm with he|hf
      · exact s.1 (he ▸ xm)
      exact t.1 (mem_singleton.mp hf ▸ xm)
    intro u
    obtain ⟨M,hm,m⟩ := mem_image.mp u
    rcases mem_insert.mp hm with he|hf
    · exact s.2 (he ▸ m)
    exact t.2 (mem_singleton.mp hf ▸ m)
  obtain ⟨i,j,k,l,ij,jk,kl,ai,aj,ak,al⟩ := four_sound ok
  obtain ⟨hi,mi⟩ := valid i ai
  obtain ⟨hj,mj⟩ := valid j aj
  obtain ⟨hk,mk⟩ := valid k ak
  obtain ⟨hl,ml⟩ := valid l al
  apply three_lt_card_iff.mpr
  refine ⟨p[i],p[j],p[k],p[l],mi,mj,mk,ml,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [Ne,nd.getElem_inj] <;> omega

theorem finish {u : Shade} {E : List ℕ} {D : Masks.Data}
    (listed : Stripe3.Listed (base R) R) (tr : ∀ M ∈ base R, M.card = 3)
    (dom : domain R w u E = true) (avoid : p.all (fun z => z.2 != u) = true)
    (test : basic R w p V = true) (nd : p.Nodup) (sz : 4 ≤ p.length)
    (many : 2 ≤ (singles (base R) (colour w) u).card)
    (valid : Masks.check D w E = true) (ep : D.pool = p) :
    LongBranches (base R) (colour w) u p.toFinset := by
  have twin : TwinTest (base R) (colour w) u p.toFinset := by
    rw [← ep]
    exact Masks.checked (domain_ok listed tr dom) valid
  simp only [basic,Bool.and_eq_true] at test
  obtain ⟨cover,fr,vals,pair⟩ := test
  have allEdges (e) (m : e ∈ net firstNine (base R)) :
      mask e ∈ R ∨ mask e ∈ V.map Prod.fst := by
    have h := List.all_eq_true.mp cover _ (Stripe3.listed_edges listed m)
    simpa only [Bool.or_eq_true,List.contains_iff_mem] using h
  refine ofTwin ?_ (by rw [List.toFinset_card_of_nodup nd]; exact sz) many ?_ twin
  · intro z m
    have h := List.all_eq_true.mp fr _ (List.mem_toFinset.mp m)
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at h
    refine ⟨h.1,bne_iff_ne.mp (List.all_eq_true.mp avoid _ (List.mem_toFinset.mp m)),?_⟩
    intro e n x
    exact (h.2 _ (List.mem_append.mpr (allEdges e n))).resolve_left
      (by rw [(bit_mask e z.1).mpr x];decide)
  intro A row sub _ two
  have fetch (e) (m : e ∈ A) : ∃ v, (mask e,v) ∈ V := by
    rcases allEdges e (sub m) with old|here
    · have h := List.mem_toFinset.mpr old
      rw [← listed] at h
      obtain ⟨M,mM,eq⟩ := mem_image.mp h
      obtain rfl := mask_injective eq
      exact False.elim (by have := tr M mM; have := row.size M m; omega)
    obtain ⟨⟨j,v⟩,hm,eq⟩ := List.mem_map.mp here
    change j = mask e at eq
    exact ⟨v,eq ▸ hm⟩
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp two
  have he : e ∈ ({e,f} : Family) := by simp
  have hf : f ∈ ({e,f} : Family) := by simp
  obtain ⟨a,ma⟩ := fetch e he
  obtain ⟨b,mb⟩ := fetch f hf
  have hit := List.all_eq_true.mp (List.all_eq_true.mp pair _ ma) _ mb
  have gap := mask_disjoint (row.apart e he f hf ne)
  have joint : four (a &&& b) = true := by simpa [gap] using hit
  exact count (e:=e) (f:=f) (w:=w) (a:=a) (b:=b) (List.all_eq_true.mp vals _ ma)
    (List.all_eq_true.mp vals _ mb) nd joint

end EFL13M33Three.QuadNine.OddThree.LongRows.Doubles
