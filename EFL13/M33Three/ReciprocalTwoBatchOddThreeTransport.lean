module
public import EFL13.M33Three.ReciprocalTwoBatchTreeSupply
public import EFL13.M33Three.ReciprocalTwoBatchBundles
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree
open Finset LL Mono39 Walk8
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
variable {T A : Family} {R : Rows4} {g : Line → Shade} {u : Shade}

/-- The automorphism is oriented from the actual row to the base word. -/
def Orbit : Extra7 := fun T g u =>
  ∃ (σ : Point ↪ Point) (f : Line → Shade),
    firstNine.map σ = firstNine ∧ send σ T = T ∧
    Works firstNine T f ∧ ready T f u ∧ g = fun e => f (e.map σ)

theorem moveValid (v : ValidRows T R) {σ : Point ↪ Point}
    (sy : firstNine.map σ = firstNine) (st : send σ T = T) :
    ValidRows T (fun i => send σ (R i)) := by
  refine ⟨fun i => sy ▸ (v.rows i).sendTo σ,?_,fun i j ne => send_apart σ (v.apart i j ne)⟩
  intro i e h
  obtain ⟨M,m,rfl⟩ := mem_image.mp h
  have t := inNet_send σ (v.sub i m)
  rwa [sy,st] at t

theorem pushFits {σ : Point ↪ Point} (h : Fits (fun e => g (e.map σ)) u A) :
    Fits g u (send σ A) := by
  constructor
  · intro M m N n eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp n
    exact congrArg (fun z : Line => z.map σ) (h.1 hx hy eq)
  intro M m
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  exact h.2 x hx

theorem orbitSupply : Supply7 c3 Orbit 5 := by
  intro t ht T ls tri R valid lo hi g u _ cert fits
  obtain ⟨σ,f,sy,st,works,base,rfl⟩ := cert
  have moved : mass (fun i => send σ (R i)) = mass R := by simp only [mass,send_size]
  have ret : Nonempty (OddTwo.Plan (firstNine.map σ) (send σ T) (fun i => send σ (R i))) := by
    rw [sy,st]
    exact cells t ht T ls tri _ (moveValid valid sy st)
      (by rw [moved]; exact lo) (by rw [moved]; exact hi) f u works base
      (fun i => pushFits (fits i))
  obtain ⟨D⟩ := ret
  exact D.pull

theorem Orbit.pull {σ : Point ↪ Point} (h : Orbit T g u)
    (sy : firstNine.map σ = firstNine) (st : send σ T = T) :
    Orbit T (fun e => g (e.map σ)) u := by
  obtain ⟨p,f,py,pt,w,b,rfl⟩ := h
  refine ⟨σ.trans p,f,?_,?_,w,b,?_⟩
  · rw [← map_map,sy,py]
  · have eq : send (σ.trans p) T = send p (send σ T) := by
      simp only [send,image_image,Function.comp_def,map_map]
    rw [eq,st,pt]
  funext e
  change f ((e.map σ).map p) = f (e.map (σ.trans p))
  rw [map_map]

/-- Row data and the direction of the inverse word permutation. -/
structure Words (T : Family) where
  size : ℕ
  ink : ℕ → Line → Shade
  center : ℕ → Shade
  index : ℕ → ℕ
  back : ℕ → (Point ↪ Point)
  base : ∀ i, i < size → Works firstNine T (ink i) ∧ ready T (ink i) (center i)
  width : ℕ
  select : ∀ k, k < width → index k < size ∧ firstNine.map (back k) = firstNine ∧
    send (back k) T = T

def Words.color (P : Words T) (k : ℕ) (e : Line) := P.ink (P.index k) (e.map (P.back k))
def Words.accept (P : Words T) (k : ℕ) (A : Family) :=
  Fits (P.color k) (P.center (P.index k)) A

theorem Words.use (P : Words T) {k : ℕ} (h : k < P.width) :
    Works firstNine T (P.color k) ∧ Orbit T (P.color k) (P.center (P.index k)) := by
  obtain ⟨i,sy,st⟩ := P.select k h
  obtain ⟨w,b⟩ := P.base _ i
  exact ⟨pullWorks (σ:=P.back k) (by rw [sy,st]; exact w),
    P.back k,P.ink (P.index k),sy,st,w,b,rfl⟩

/-- All rows of a fixed length occur in the bit grid. Unset bits need no proof. -/
def Eligible (T : Family) (n : ℕ) (A : Family) :=
  Row firstNine A ∧ A ⊆ net firstNine T ∧ A.card = n

structure Grid {T : Family} (P : Words T) where
  width : ℕ → ℕ
  mask : ℕ → ℕ → ℕ
  flags : ℕ → ℕ → List Bool
  bounded : ∀ n k, n ≤ 3 → k < P.width → mask n k < 2^(width n)
  length : ∀ n k, n ≤ 3 → k < P.width → (flags n k).length = width n
  found : ∀ n, n ≤ 3 → ∀ A, Eligible T n A → ∃ i, i < width n ∧
    ∀ k, k < P.width → ((mask n k).testBit i = true ∨ (flags n k)[i]? = some true) → P.accept k A

variable {P : Words T}
def Grid.tail (G : Grid P) (c d k : ℕ) :=
  G.mask d k * Bundles.scatter (G.width d) (G.flags c k)

theorem Grid.hit (G : Grid P) {b c d : ℕ} {B C D : Family}
    (hb : b ≤ 3) (hc : c ≤ 3) (hd : d ≤ 3)
    (v : Eligible T b B) (w : Eligible T c C) (x : Eligible T d D)
    {a : ℕ → Bool} (one : ∀ k, a k = true → k < P.width ∧ P.accept k A)
    {groups : List (List ℕ)}
    (cover : Bundles.test a (G.mask b) (G.tail c d) (G.width b)
      (G.width d * G.width c) groups = true) :
    ∃ k, k < P.width ∧ P.accept k A ∧ P.accept k B ∧ P.accept k C ∧ P.accept k D := by
  obtain ⟨i,hi,bi⟩ := G.found b hb B v
  obtain ⟨j,hj,cj⟩ := G.found c hc C w
  obtain ⟨l,hl,dl⟩ := G.found d hd D x
  have lt : G.width d * j + l < G.width d * G.width c := by
    have := Nat.mul_le_mul_left (G.width d) hj
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨_,_,k,_,m,t,y⟩ := Bundles.sound cover hi lt
  obtain ⟨hk,f⟩ := one k m
  have inside : j < (G.flags c k).length := by rw [G.length _ _ hc hk]; exact hj
  rw [Grid.tail,Bundles.rectangle (G.bounded _ _ hd hk) hl inside,Bool.and_eq_true] at y
  refine ⟨k,hk,f,bi k hk (.inl t),cj k hk (.inr ?_),dl k hk (.inl y.2)⟩
  rw [List.getElem?_eq_getElem inside,y.1]

/-- The list of first rows is needed only for a=2,3,4.
    A group file may be reused at 3220 and 3211, testing each rectangle separately. -/
structure Sheets (T : Family) where
  words : Words T
  grid : Grid words
  first : ℕ → List Family
  normalize : ∀ a, 2 ≤ a → a ≤ 4 → ∀ A, Eligible T a A →
    ∃ σ : Point ↪ Point, firstNine.map σ = firstNine ∧ send σ T = T ∧ send σ A ∈ first a
  checked : ∀ a b c d, (a,b,c,d) ∈ shape7 → ∀ A ∈ first a,
    ∃ (flag : ℕ → Bool) (groups : List (List ℕ)),
      (∀ k, flag k = true → k < words.width ∧ words.accept k A) ∧
      Bundles.test flag (grid.mask b) (grid.tail c d) (grid.width b)
        (grid.width d * grid.width c) groups = true

private theorem limits {a b c d : ℕ} (h : (a,b,c,d) ∈ shape7) :
    2 ≤ a ∧ a ≤ 4 ∧ b ≤ 3 ∧ c ≤ 3 ∧ d ≤ 3 := by
  simp only [shape7,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem Sheets.use (S : Sheets T) (v : ValidRows T R) (h : sizes4 R ∈ shape7) :
    ∃ f u, Works firstNine T f ∧ Orbit T f u ∧ ∀ i, Fits f u (R i) := by
  unfold sizes4 at h
  obtain ⟨lo,hi,hb,hc,hd⟩ := limits h
  obtain ⟨σ,sy,st,can⟩ := S.normalize _ lo hi _ ⟨v.rows 0,v.sub 0,rfl⟩
  have move := moveValid v sy st
  have el (i : Fin 4) : Eligible T (R i).card (send σ (R i)) :=
    ⟨move.rows i,move.sub i,send_size _ _⟩
  obtain ⟨flag,groups,one,cover⟩ := S.checked _ _ _ _ h _ can
  obtain ⟨k,lim,A,B,C,D⟩ := S.grid.hit hb hc hd (el 1) (el 2) (el 3) one cover
  obtain ⟨work,orb⟩ := S.words.use lim
  refine ⟨fun e => S.words.color k (e.map σ),S.words.center (S.words.index k),
    pullWorks (σ:=σ) (by rw [sy,st]; exact work),orb.pull sy st,?_⟩
  intro i
  apply pullFits
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact D

def Input : Prop := ∀ t ∈ c3, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
  Nonempty (Sheets T)

theorem palette (bank : Input) : SevenPalette c3 Orbit := by
  intro t ht T ls tri U v h
  obtain ⟨S⟩ := bank t ht T ls tri
  exact S.use v h

theorem lowOfInput (bank : Input) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 10) :
    DirectBank (t-3) c3 := directThree (palette bank) orbitSupply (by omega) (by omega)

theorem inputOfRoots (r0 : Sheets (base [14,352,400]))
    (r1 : Sheets (base [152,352,388])) (r2 : Sheets (base [200,336,416]))
    (r3 : Sheets (base [268,352,400])) : Input := by
  intro t ht T ls _
  have lab : T.image EFLOuter.mask = t.toFinset := ls
  have inv (e : Line) : EFLMask.decode 13 (EFLOuter.mask e) = e := by
    ext x
    simp only [EFLMask.decode,mem_filter,mem_univ,true_and,EFLOuter.bit_mask]
  have eq : T = base t := by
    ext e
    constructor
    · intro m
      have u := mem_image_of_mem EFLOuter.mask m
      rw [lab] at u
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_toFinset.mp u,inv _⟩)
    intro m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    have u := List.mem_toFinset.mpr h
    rw [← lab] at u
    obtain ⟨e,he,rfl⟩ := mem_image.mp u
    rwa [inv]
  rw [eq]
  rw [smallLists.2.1] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨r0⟩
  · exact ⟨r1⟩
  · exact ⟨r2⟩
  exact ⟨r3⟩

end EFL13M33Three.QuadNine.OddThree
