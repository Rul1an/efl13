module
public import EFL13.M33Three.QuadNineStageDef
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
open EFLOuter (mask gen)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line} {T : Order4 F L} {n k : ℕ} {qs ts : List Four}

def Stage (T : Order4 F L) (n : ℕ) (qs : List Four) : Prop :=
  ∃ q ∈ qs, ∃ (σ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4)),
    (outside L).map σ = firstNine ∧ (∀ i : Fin 4, n ≤ i.val → ρ i = i) ∧
    ∀ i : Fin 4, i.val < n → send σ (T.R i) = named q (ρ i)

namespace Stage
private def clean (r : Rep) : Rep := (r.map (EFLMask.decode 13)).map mask

/-- A decoded family forgets bits above the thirteenth point. These bits do
not affect any adjacency queried by the generator on nine points. -/
private theorem adjClean (r : Rep) (x y : ℕ) (hx : x < 13) (hy : y < 13) :
    (EFLOuter.adj (clean r) x).testBit y = (EFLOuter.adj r x).testBit y := by
  apply Bool.eq_iff_iff.mpr
  rw [EFLOuter.testBit_adj,EFLOuter.testBit_adj]
  have atBit (m z : ℕ) (hz : z < 13) :
      (mask (EFLMask.decode 13 m)).testBit z = true ↔ m.testBit z = true := by
    rw [EFLOuter.bit_mask _ (⟨z,hz⟩ : Fin 13)]
    simp [EFLMask.decode]
  constructor
  · rintro ⟨m,hm,a,b⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact ⟨d,hd,(atBit d x hx).mp a,(atBit d y hy).mp b⟩
  · rintro ⟨m,hm,a,b⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨m,hm,rfl⟩,rfl⟩,
      (atBit m x hx).mpr a,(atBit m y hy).mpr b⟩

private theorem genClean (r : Rep) (n : ℕ) (hn : n ≤ 13) (k a b : ℕ)
    (same : ∀ i < n, a.testBit i = b.testBit i) :
    gen (clean r) n k a = gen r n k b := by
  induction n generalizing k a b with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have rec1 := ih (by omega) (k+1) a b (fun i hi => same i (by omega))
      have rec2 := ih (by omega) k (a &&& (8191 ^^^ EFLOuter.adj (clean r) n))
          (b &&& (8191 ^^^ EFLOuter.adj r n)) (by
        intro i hi
        rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,
          same i (by omega),adjClean r n i (by omega) (by omega)])
      rw [gen,gen,rec1,rec2,same n (by omega)]

private theorem uses (q : Four) (n : ℕ) (e : Line) :
    e ∈ base (stageUsed n q) ↔ ∃ i : Fin 4, i.val < n ∧ e ∈ named q i := by
  have add (a b : Rep) : base (a ++ b) = base a ∪ base b := by
    simp only [base,List.map_append,List.toFinset_append]
  have hit (j : ℕ) (r : Rep) :
      e ∈ base (if j < n then r else []) ↔ j < n ∧ e ∈ base r := by
    by_cases h : j < n
    · simp [h]
    · simp [h,base]
  rw [stageUsed,add,add,add]
  simp only [mem_union,hit]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,h⟩
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

private theorem fill (q : Four) (n : ℕ) (r : Rep) (i : Fin 4) :
    named (stageFill n q r) i = if n = i.val then base r else named q i := by
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
  all_goals split <;> simp_all [named,stageFill]

private def prev (T : Order4 F L) (n : ℕ) : Family :=
  (univ.filter (fun i : Fin 4 => i.val < n)).biUnion T.R

private theorem prevMem (e : Line) : e ∈ prev T n ↔ ∃ i : Fin 4, i.val < n ∧ e ∈ T.R i := by
  simp [prev]

private theorem earlier (ρ : Equiv.Perm (Fin 4)) (fix : ∀ i : Fin 4, n ≤ i.val → ρ i = i)
    (i : Fin 4) : (ρ i).val < n ↔ i.val < n := by
  constructor
  · intro h
    by_contra! no
    rw [fix i no] at h
    omega
  · intro h
    by_contra! no
    have eq := ρ.injective (fix (ρ i) no)
    rw [eq] at no
    omega

private theorem prevRep {q : Four} {σ : Point ↪ Point} {ρ : Equiv.Perm (Fin 4)}
    (fix : ∀ i : Fin 4, n ≤ i.val → ρ i = i)
    (onRows : ∀ i : Fin 4, i.val < n → send σ (T.R i) = named q (ρ i)) :
    reprOf (prev T n) σ (clean (stageUsed n q)) := by
  have eq : send σ (prev T n) = base (stageUsed n q) := by
    ext e
    rw [uses]
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      obtain ⟨i,hi,m⟩ := (prevMem f).mp hf
      refine ⟨ρ i,(earlier ρ fix i).mpr hi,?_⟩
      rw [← onRows i hi]
      exact mem_image_of_mem (fun f : Line => f.map σ) m
    · rintro ⟨j,hj,m⟩
      obtain ⟨i,rfl⟩ := ρ.surjective j
      have hi := (earlier ρ fix i).mp hj
      rw [← onRows i hi] at m
      obtain ⟨f,hf,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨f,(prevMem f).mpr ⟨i,hi,hf⟩,rfl⟩
  have h := congrArg (Finset.image mask) eq
  rw [send,image_image] at h
  unfold reprOf
  refine h.trans ?_
  unfold clean base
  ext m
  simp only [mem_image,List.mem_toFinset,List.mem_map]

theorem start (T : Order4 F L) (S : Quad F L) :
    Stage T 0 [([],[],[],[])] := by
  obtain ⟨σ,out⟩ := labelNine S.nine
  exact ⟨_,List.mem_singleton_self _,σ,Equiv.refl _,EFLOuter.mask_injective
    (out.trans firstMask.symm),fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem step (h : Stage T n qs) (S : Quad F L) (lt : n < 4)
    (size : (T.R ⟨n,lt⟩).card = k)
    (links : ∀ q ∈ qs, StageParent n k q ts) : Stage T (n+1) ts := by
  obtain ⟨q,mq,σ,ρ,out,fix,onRows⟩ := h
  have two (e) (m : e ∈ prev T n) : e.card = 2 := by
    obtain ⟨i,_,me⟩ := (prevMem e).mp m
    exact (T.edge S i).size e me
  have off : Disjoint (T.R ⟨n,lt⟩) (prev T n) := by
    apply disjoint_left.mpr
    intro e he m
    obtain ⟨i,hi,me⟩ := (prevMem e).mp m
    exact disjoint_left.mp (T.apart S (show (⟨n,lt⟩ : Fin 4) ≠ i from
      fun eq => (ne_of_gt hi) (congrArg Fin.val eq))) he me
  obtain ⟨r,mr,repr⟩ := nextRow out (T.edge S ⟨n,lt⟩) size (prevRep fix onRows) two off
  rw [genClean _ 9 (by decide) 2 511 511 (fun _ _ => rfl)] at mr
  obtain ⟨t,mt,γ,τ,stay,fixed,align⟩ := links q mq r mr
  refine ⟨t,mt,σ.trans γ,ρ.trans τ,by rw [← map_map,out,stay],?_,?_⟩
  · intro i hi
    change τ (ρ i) = i
    rw [fix i (by omega),fixed i (by omega)]
  intro i hi
  change send (σ.trans γ) (T.R i) = named t (τ (ρ i))
  have before : (ρ i).val ≤ n := by
    by_cases h : i.val < n
    · exact Nat.le_of_lt ((earlier ρ fix i).mpr h)
    rw [fix i (by omega)]
    omega
  rw [Clique.compose,← align (ρ i) before,fill]
  by_cases old : i.val < n
  · rw [ite_eq_right (ne_of_gt ((earlier ρ fix i).mpr old)),onRows i old]
  have eq : i = ⟨n,lt⟩ := Fin.ext (by simp; omega)
  rw [fix i (by omega),eq,ite_eq_left rfl,Clique.readRows repr]

theorem finish (h : Stage T 4 qs) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (colors : ∀ q ∈ qs, Direct q) : Colorable F := by
  obtain ⟨q,mq,σ,ρ,out,_,onRows⟩ := h
  exact aligned T S dis σ out ρ (named q) (fun i => onRows i i.isLt) (.inr (colors q mq))

end Stage
end EFL13M33Three.QuadNine.NineRows
