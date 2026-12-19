module
public import EFL13.M33Three.ReciprocalTwoBatchMasked322
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few.Mersenne
open EFL13Geometry Finset Outside Batch
open EFLOuter (mask)
set_option maxHeartbeats 5400000

/- A candidate dense vector must reproduce the input on every diagonal position.
The residue alone cannot distinguish the empty and the full vector. -/
def crossed (B : List Card10) (p q : ℕ) :=
  let n := B.length
  let step := pack n (fun _ => 1) B
  let v := (if q == oneGrid B then 2^n-1 else q % (2^n-1)) % (2^n)
  if ((v * step) &&& oneGrid B) == q then v * (p &&& oneGrid B) else 0
theorem crossHit {B : List Card10} {j l p q : ℕ} (hj : j < B.length) (hl : l < B.length)
    (h : (crossed B p q).testBit ((B.length+1)*j+l) = true) :
    p.testBit ((B.length+1)*j) = true ∧ q.testBit ((B.length+1)*l) = true := by
  let n := B.length
  let step := pack n (fun _ => 1) B
  let v := (if q == oneGrid B then 2^n-1 else q % (2^n-1)) % (2^n)
  have lim : v < 2^B.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ok : (v * step) &&& oneGrid B = q := by
    by_contra no
    change (if ((v*step) &&& oneGrid B) == q then v*(p &&& oneGrid B) else 0).testBit _ = true at h
    simp [no] at h
  have sm : (p &&& oneGrid B) &&& oneGrid B = p &&& oneGrid B := by rw [Nat.and_assoc,Nat.and_self]
  have hit : (v*(p &&& oneGrid B)).testBit ((B.length+1)*j+l) = true := by
    change (if ((v*step) &&& oneGrid B) == q then v*(p &&& oneGrid B) else 0).testBit _ = true at h
    simpa only [ok,BEq.rfl,ite_true] using h
  have b : v < 2^(B.length+1) := by rw [pow_succ]; omega
  obtain ⟨i,u⟩ := gridBit hj (by omega : l < B.length+1) b sm hit
  rw [Nat.testBit_and,Bool.and_eq_true] at i
  refine ⟨i.1,?_⟩
  rw [← ok,Nat.testBit_and]
  have flag : (oneGrid B).testBit ((B.length+1)*l) = true := by
    have e := gridDiag hl (show 0 < B.length+1 by omega)
      (Nat.one_lt_two_pow (by omega : B.length+1 ≠ 0))
    simpa [oneGrid] using e
  have diag : (v*step).testBit ((B.length+1)*l) = true := by
    rw [Nat.add_mul,Nat.one_mul]
    exact (gridDiag hl hl lim).trans u
  rw [diag,flag]
  rfl

def productCheck (w : ℕ) (left right short : Rep → ℕ) (R X : List Rep) :=
  let B : List Card10 := R.map (fun v => (left v,right v))
  let other := pack (B.length+1) Prod.fst B
  let lanes := pack (B.length+1) Prod.snd B
  let planes := (List.range w).map (fun k => (k,crossed B ((other >>> k) &&& oneGrid B) ((lanes >>> k) &&& oneGrid B)))
  let target := pack (B.length+1) (fun _ => 2^B.length - 1) B
  decide (w ≤ B.length) && X.all (fun r => combine333 (short r) planes == target)

theorem productCheckOK {w : ℕ} {left right short : Rep → ℕ} {R X : List Rep}
    (test : productCheck w left right short R X = true)
    {r s t : Rep} (mr : r ∈ X) (ms : s ∈ R) (mt : t ∈ R) :
    ∃ k, (short r).testBit k = true ∧ (left s).testBit k = true ∧
        (right t).testBit k = true := by
  let B : List Card10 := R.map (fun v => (left v,right v))
  obtain ⟨j,hj,b⟩ := position (show (left s,right s) ∈ B from List.mem_map.mpr ⟨_,ms,rfl⟩) (B.length+1)
  obtain ⟨l,hl,c⟩ := position (show (left t,right t) ∈ B from List.mem_map.mpr ⟨_,mt,rfl⟩) (B.length+1)
  unfold productCheck at test
  obtain ⟨sz,all⟩ := Bool.and_eq_true_iff.mp test
  have size : w ≤ B.length := of_decide_eq_true sz
  have eq := beq_iff_eq.mp (List.all_eq_true.mp all r mr)
  have f : (pack (B.length+1) (fun _ => 2^B.length-1) B).testBit ((B.length+1)*j+l) = true := by
    rw [b _ _ (by omega),Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hl
  unfold B at f
  rw [← eq] at f
  obtain ⟨k,v,mem,a,lit⟩ := hit333 f
  obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have lim : p < w := List.mem_range.mp hp
  obtain ⟨y,z⟩ := crossHit hj hl lit
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at y z
  have y' := y.1
  have z' := z.1
  rw [Nat.add_comm p,b _ _ (by omega)] at y'
  rw [Nat.add_comm p,c _ _ (by omega)] at z'
  exact ⟨p,a,y',z'⟩


def divided (D : Stripe3.Board) (roots : Rep) (cut : ℕ → ℕ) :=
  productCheck D.w (selectedSide D roots cut false) (selectedSide D roots cut true)
    (reserved D) (rowMasks roots 2) (rowMasks roots 3)

theorem entry322 {D : Stripe3.Board} {roots : Rep} {cut : ℕ → ℕ}
    (ok : check roots D = true) (test : divided D roots cut = true) : Entry322 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i,j⟩ := productCheckOK test m n o
  obtain ⟨g,w,l⟩ := colors ls ok (reservedLive b)
  obtain ⟨aa,ka⟩ := reservedOK d (fun _ q => l _ (sa q)) b
  obtain ⟨bb,kb,U,V,P,Q,uv,pq,u,v,fu,fv⟩ := halfHits ls e sb l i
  obtain ⟨cc,kc,X,Y,I,J,xy,ij,hx,hy,tx,ty⟩ := halfHits ls f sc l j
  refine ⟨g,w,aa,bb,cc,8,ka,kb,kc,X,Y,I,J,U,V,P,Q,xy,ij,hx,hy,uv,pq,u,v,?_,?_,?_,?_⟩
  · intro a
    rw [a,fu] at tx
    contradiction
  · intro a
    rw [a,fu] at ty
    contradiction
  · intro a
    rw [a,fv] at tx
    contradiction
  · intro a
    rw [a,fv] at ty
    contradiction

def oneShort (D : Stripe3.Board) (roots : Rep) :=
  productCheck D.w (possible D) (possible D) (chosen D roots) (rowMasks roots 3) (rowMasks roots 2)

theorem entry332 {D : Stripe3.Board} {roots : Rep}
    (ok : check roots D = true) (test : oneShort D roots = true) : Entry332 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i,j⟩ := productCheckOK test o m n
  obtain ⟨g,w,l,v,u,h⟩ := extractSlim ls ok e f sb sc j b
  exact Ready332.ofSlimFree (by omega) g w (rowOK d i (fun _ q => l _ (sa q))) v u h
end EFL13M33Three.QuadNine.Walk10.Few.Mersenne
