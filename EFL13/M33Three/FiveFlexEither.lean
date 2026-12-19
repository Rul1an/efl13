module
public import EFL13.M33Three.FiveFlexCheck

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFLOuter8 EFLMask

def EitherSlot (B : Blocks) (f : Block → Shade) {n : ℕ} (T : Fin n → Finset Entry) : Prop :=
  ∀ x ∈ B, x.card=2 → ∀ y ∈ B, y.card=2 → x ≠ y →
  ∃ i, ∃ z ∈ T i, ∃ w ∈ T i, z ≠ w ∧
    z.1 ∉ x ∧ f x ≠ z.2 ∧ w.1 ∉ y ∧ f y ≠ w.2

def eitherCheck (s : List Nat) (c : Nat) {n : ℕ} (T : Fin n → Finset Entry) : Prop :=
  ∀ x ∈ s, (decode 8 x).card=2 → ∀ y ∈ s, (decode 8 y).card=2 → x ≠ y →
  ∃ i, ∃ z ∈ T i, ∃ w ∈ T i, z ≠ w ∧
    ¬ x.testBit z.1.val ∧ shade c x ≠ z.2 ∧ ¬ y.testBit w.1.val ∧ shade c y ≠ w.2

def EitherChoice (B : Blocks) (n : ℕ) (R Q : Blocks) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧ (∃ T : Fin n → Finset Entry, Slots B u f T ∧ EitherSlot B f T) ∧
    Rain f R ∧ Rain f Q
def EitherAtlas (B : Blocks) (n : ℕ) := ∀ R Q, ValidRow B R → ValidRow B Q → EitherChoice B n R Q

def EitherPage (B : Blocks) (n : ℕ) (v : Pages) (k : ℕ) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧ (∃ T : Fin n → Finset Entry, Slots B u f T ∧ EitherSlot B f T) ∧
    ∀ a ∈ v, a.2.testBit k → ∀ R, ValidRow B R → accepts a R → Rain f R

theorem assembleEither {s : List Nat} {n : ℕ} (v : Pages)
    (dom : ∀ a ∈ s, a < 256)
    (edges : ∀ a ∈ s, (decode 8 a).card = 2 → a ∈ EFLRainbow8.edges)
    (data : indexOK v)
    (pages : ∀ k, (∃ i ∈ v, i.2.testBit k) → EitherPage (sys s) n v k) :
    EitherAtlas (sys s) n := by
  intro R Q r q
  obtain ⟨i,hi,ri⟩ := indexed dom edges r data
  obtain ⟨j,hj,qj⟩ := indexed dom edges q data
  obtain ⟨k,hk⟩ : ∃ k, (i.2 &&& j.2).testBit k = true := by
    by_contra! h
    apply data.2 i hi j hj
    exact Nat.eq_of_testBit_eq (fun k => by simpa using h k)
  simp only [Nat.testBit_and,Bool.and_eq_true] at hk
  obtain ⟨u,f,K,T,p⟩ := pages k ⟨i,hi,hk.1⟩
  exact ⟨u,f,K,T,p _ hi hk.1 _ r ri,p _ hj hk.2 _ q qj⟩


variable {s : List Nat} {n u c k : ℕ} {v : Pages} {T : Fin n → Finset Entry}
theorem eitherPage (u c : ℕ) (T : Fin n → Finset Entry)
    (b : testBook s (fun _ => []) u c) (h : slotOK s u c T) (double : eitherCheck s c T) (r : rowOK s c k v) :
    EitherPage (sys s) n v k := by
  have empty : sys [] = ∅ := by simp [sys]
  have ok := b.sound
  simp only [empty] at ok
  refine ⟨decode 8 u,colour c,ok,⟨T,h.sound b,?_⟩,?_⟩
  · intro x hx sz y hy sy ne
    obtain ⟨a,ma,rfl⟩ := inSystem hx
    obtain ⟨d,md,rfl⟩ := inSystem hy
    obtain ⟨i,z,hz,w,hw,d,p,q,r,t⟩ := double a ma sz d md sy (fun e => ne (congrArg (decode 8) e))
    unfold colour
    rw [mask_decode (n:=8) (b.1 _ ma),mask_decode (n:=8) (b.1 _ md)]
    exact ⟨i,z,hz,w,hw,d,fun h => p (mem_filter.mp h).2,q,fun h => r (mem_filter.mp h).2,t⟩
  intro a ha bit R valid acc x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := inSystem (valid.1 _ hx).1
  obtain ⟨j,hj,rfl⟩ := inSystem (valid.1 _ hy).1
  have m := acc _ hx
  have q := acc _ hy
  unfold colour
  rw [mask_decode (n:=8) (b.1 _ hi)] at m ⊢
  rw [mask_decode (n:=8) (b.1 _ hj)] at q ⊢
  exact r _ ha bit _ m hi _ q hj (fun e => ne (congrArg (decode 8) e))


end EFL13M33Three.Vacancy.Flex
