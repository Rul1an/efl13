module
public import EFL13.M33Three.ReciprocalTwoBatchMono39
@[expose] public section

namespace EFL13M33Three.QuadNine.Mono39
open Finset LL Stripe3
open EFL13Geometry (Family)
open EFLOuter (mask)
set_option maxHeartbeats 3200000
set_option maxSynthPendingDepth 64

/-- Each slot describes a pair and the mask of the pairs touching it. -/
abbrev Slot := ℕ × ℕ
abbrev Star := Slot × Slot × Slot
def Pairs39 (T : Family) := (net firstNine T).filter (fun e => e.card = 2 ∧ e ⊆ firstNine)

def HasTip (E : Family) (s : Slot) (x : Point) :=
  ∃ e ∈ E, x ∈ e ∧ mask e = s.1 ∧
    ∀ d ∈ E, ¬Disjoint e d → s.2.testBit (mask d) = true
def StarOK (E : Family) (z : Star) :=
  z.1.1 ≠ z.2.1.1 ∧ z.1.1 ≠ z.2.2.1 ∧ z.2.1.1 ≠ z.2.2.1 ∧
    ∃ x ∈ firstNine, HasTip E z.1 x ∧ HasTip E z.2.1 x ∧ HasTip E z.2.2 x
instance (E : Family) (s : Slot) (x : Point) : Decidable (HasTip E s x) := by
  unfold HasTip
  infer_instance
instance (E : Family) (z : Star) : Decidable (StarOK E z) := by
  unfold StarOK
  infer_instance

abbrev Flags := ℕ × ℕ × ℕ × ℕ
def absent (m : ℕ) (s : Slot) := !(m.testBit s.1)
def off (m : ℕ) (s : Slot) := (m &&& s.2) == 0
def pushFlag (b : Bool) (n : ℕ) := (if b then 1 else 0) ||| (n <<< 1)
def flags (m : ℕ) : List Star → Flags
  | [] => (0,0,0,0)
  | z::zs =>
    let v := flags m zs
    (pushFlag (absent m z.1 && absent m z.2.1 && absent m z.2.2) v.1,
     pushFlag (off m z.1) v.2.1, pushFlag (off m z.2.1) v.2.2.1,
     pushFlag (off m z.2.2) v.2.2.2)

def conflict (a b : Flags) : ℕ :=
  (a.1 &&& b.1) &&& (a.2.1 ||| b.2.1) &&& (a.2.2.1 ||| b.2.2.1) &&&
    (a.2.2.2 ||| b.2.2.2)

variable {T : Family} {R : Rows4} {D : Stripe3.Board}
  {a b : Fin 4} {v u : Stripe3.Ticket} {z : Star}

private theorem forceOne (h : ValidRows T R) (blocked : MaximalRows T R)
    (va : Matches D (R a) v) (ub : Matches D (R b) u)
    {s : Slot} {x : Point} (edge : HasTip (Pairs39 T) s x)
    (nv : absent v.1 s = true) (nu : absent u.1 s = true)
    (miss : off v.1 s = true ∨ off u.1 s = true) :
    ∃ i : Fin 4, i ≠ a ∧ i ≠ b ∧ ∃ e ∈ R i, x ∈ e ∧ mask e = s.1 := by
  obtain ⟨e,he,hx,eq,near⟩ := edge
  obtain ⟨netE,two,inside⟩ := mem_filter.mp he
  have far {j : Fin 4} {w : Stripe3.Ticket} (tag : Matches D (R j) w) (o : off w.1 s = true)
      (d) (m : d ∈ R j) : Disjoint e d := by
    by_contra clash'
    have bit := near d (mem_filter.mpr ⟨h.sub j m,(h.rows j).size d m,(h.rows j).inside d m⟩) clash'
    exact clash (beq_iff_eq.mp o) ((tag.mem _).mpr (mem_image_of_mem mask m)) bit
  have existsRow : ∃ i, e ∈ R i := by
    by_contra! no
    rcases miss with g|g
    · obtain ⟨d,m,t⟩ := blocked e netE inside two no a
      exact t (far va g d m)
    obtain ⟨d,m,t⟩ := blocked e netE inside two no b
    exact t (far ub g d m)
  obtain ⟨i,m⟩ := existsRow
  refine ⟨i,?_,?_,e,m,hx,eq⟩
  · intro ea
    subst i
    have := (va.mem _).mpr (mem_image_of_mem mask m)
    simp [absent,← eq,this] at nv
  intro eb
  subst i
  have := (ub.mem _).mpr (mem_image_of_mem mask m)
  simp [absent,← eq,this] at nu

private theorem zeroAt (q : Bool) (m : ℕ) : (pushFlag q m).testBit 0 = q := by
  cases q <;> simp [pushFlag]
private theorem succAt (q : Bool) (m i : ℕ) : (pushFlag q m).testBit (i+1) = m.testBit i := by
  have one : (1 : ℕ).testBit (i+1) = false := by rw [show (1 : ℕ) = 2^0 by rfl,Nat.testBit_two_pow]; simp
  cases q <;> simp [pushFlag,Nat.testBit_or,Nat.testBit_shiftLeft,one]

theorem conflictFree (h : ValidRows T R) (blocked : MaximalRows T R) (ab : a ≠ b)
    (va : Matches D (R a) v) (ub : Matches D (R b) u)
    (Z : List Star) (good : ∀ t ∈ Z, StarOK (Pairs39 T) t) :
    conflict (flags v.1 Z) (flags u.1 Z) = 0 := by
  induction Z with
  | nil => simp [flags,conflict]
  | cons t ts ih =>
    have tail := ih (fun q m => good q (List.mem_cons_of_mem _ m))
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | succ i =>
      have old := congrArg (fun m : ℕ => m.testBit i) tail
      simpa only [conflict,flags,Nat.testBit_and,Nat.testBit_or,succAt,Nat.zero_testBit] using old
    | zero =>
      rw [Nat.zero_testBit,Bool.eq_false_iff]
      intro hit
      simp only [conflict,flags,Nat.testBit_and,Nat.testBit_or,zeroAt,
        Bool.and_eq_true,Bool.or_eq_true] at hit
      obtain ⟨pq,pr,qr,x,_,p,q,r⟩ := good t (by simp)
      obtain ⟨⟨⟨⟨⟨⟨v1,v2⟩,v3⟩,⟨⟨u1,u2⟩,u3⟩⟩,one⟩,two⟩,three⟩ := hit
      obtain ⟨i,ia,ib,e,em,ex,ep⟩ := forceOne h blocked va ub p v1 u1 one
      obtain ⟨j,ja,jb,f,fm,fx,fq⟩ := forceOne h blocked va ub q v2 u2 two
      obtain ⟨l,la,lb,g,gm,gx,gr⟩ := forceOne h blocked va ub r v3 u3 three
      have diff {i j : Fin 4} {e f : Line} (me : e ∈ R i) (mf : f ∈ R j)
          (xe : x ∈ e) (xf : x ∈ f) (ne : mask e ≠ mask f) : i ≠ j := by
        rintro rfl
        exact disjoint_left.mp ((h.rows i).apart _ me _ mf (fun d => ne (congrArg mask d))) xe xf
      have ij := diff em fm ex fx (by rwa [ep,fq])
      have il := diff em gm ex gx (by rwa [ep,gr])
      have jl := diff fm gm fx gx (by rwa [fq,gr])
      have bound := card_le_univ ({a,b,i,j,l} : Finset (Fin 4))
      have ai : a ≠ i := Ne.symm ia
      have aj : a ≠ j := Ne.symm ja
      have al : a ≠ l := Ne.symm la
      have bi : b ≠ i := Ne.symm ib
      have bj : b ≠ j := Ne.symm jb
      have bl : b ≠ l := Ne.symm lb
      simp [ab,ai,aj,al,bi,bj,bl,ij,il,jl] at bound

end EFL13M33Three.QuadNine.Mono39
