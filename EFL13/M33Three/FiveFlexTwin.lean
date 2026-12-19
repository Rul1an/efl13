module
public import EFL13.M33Three.FiveFlexCheck

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFLOuter8 EFLMask

def Twin (B : Blocks) (f : Block → Shade) (W : Finset Entry) : Prop :=
  ∀ x ∈ B, x.card=2 → ∀ y ∈ B, y.card=2 → x ≠ y →
    ∃ z ∈ W, ∃ d ∈ W, z ≠ d ∧ z.1 ∉ x ∧ f x ≠ z.2 ∧ d.1 ∉ y ∧ f y ≠ d.2

def twinCheck (s : List Nat) (c : Nat) (W : Finset Entry) : Prop :=
  ∀ x ∈ s, (decode 8 x).card=2 → ∀ y ∈ s, (decode 8 y).card=2 → x ≠ y →
    ∃ z ∈ W, ∃ d ∈ W, z ≠ d ∧ ¬ x.testBit z.1.val ∧ shade c x ≠ z.2 ∧
      ¬ y.testBit d.1.val ∧ shade c y ≠ d.2

def Twins (B : Blocks) (m : ℕ) (R : Blocks) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧
    (∃ T : Fin (m+1) → Finset Entry, Slots B u f T ∧ Twin B f (T 0)) ∧ Rain f R

def TwinPage (B : Blocks) (m : ℕ) (v : Pages) (k : ℕ) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧
    (∃ T : Fin (m+1) → Finset Entry, Slots B u f T ∧ Twin B f (T 0)) ∧
    ∀ a ∈ v, a.2.testBit k → ∀ R, ValidRow B R → accepts a R → Rain f R

variable {s : List Nat} {m k : ℕ} {v : Pages}
theorem twinPage (u c : ℕ) (T : Fin (m+1) → Finset Entry)
    (b : testBook s (fun _ => []) u c) (h : slotOK s u c T)
    (tw : twinCheck s c (T 0)) (r : rowOK s c k v) :
    TwinPage (sys s) m v k := by
  have empty : sys [] = ∅ := by simp [sys]
  have ok := b.sound
  simp only [empty] at ok
  refine ⟨decode 8 u,colour c,ok,⟨T,h.sound b,?_⟩,?_⟩
  · intro x hx cx y hy cy ne
    obtain ⟨i,hi,rfl⟩ := inSystem hx
    obtain ⟨j,hj,rfl⟩ := inSystem hy
    obtain ⟨z,hz,d,hd,neq,a,t,g,l⟩ := tw i hi cx j hj cy (fun e => ne (congrArg (decode 8) e))
    unfold colour
    rw [mask_decode (n:=8) (b.1 _ hi),mask_decode (n:=8) (b.1 _ hj)]
    exact ⟨z,hz,d,hd,neq,fun q => a (mem_filter.mp q).2,t,fun q => g (mem_filter.mp q).2,l⟩
  intro a ha bit R valid acc x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := inSystem (valid.1 _ hx).1
  obtain ⟨j,hj,rfl⟩ := inSystem (valid.1 _ hy).1
  have h1 := acc _ hx
  have h2 := acc _ hy
  unfold colour
  rw [mask_decode (n:=8) (b.1 _ hi)] at h1 ⊢
  rw [mask_decode (n:=8) (b.1 _ hj)] at h2 ⊢
  exact r _ ha bit _ h1 hi _ h2 hj (fun e => ne (congrArg (decode 8) e))

theorem noHeavy (p : TwinPage (sys s) m [] 0) : Twins (sys s) m ∅ := by
  obtain ⟨u,f,K,t,_⟩ := p
  exact ⟨u,f,K,t,by simp [Rain]⟩

theorem oneHeavy (v : Pages)
    (dom : ∀ a ∈ s, a < 256)
    (edges : ∀ a ∈ s, (decode 8 a).card = 2 → a ∈ EFLRainbow8.edges)
    (data : v.map Prod.fst = EFLRainbow8.perfects.map Prod.snd)
    (nz : ∀ i ∈ v, i.2 ≠ 0)
    (pages : ∀ k, (∃ i ∈ v, i.2.testBit k) → TwinPage (sys s) m v k) :
    ∀ R, ValidRow (sys s) R → Twins (sys s) m R := by
  intro R r
  let w : Pages := v.map fun i => (i.1,1)
  have dummy : indexOK w := by
    constructor
    · simpa [w,Function.comp_def] using data
    intro i hi j hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    exact (by decide : (1:ℕ) &&& 1 ≠ 0)
  obtain ⟨a,ha,ri⟩ := indexed dom edges r dummy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨k,hk⟩ : ∃ k, i.2.testBit k = true := by
    by_contra! h
    apply nz i hi
    exact Nat.eq_of_testBit_eq (fun k => by simpa using h k)
  obtain ⟨u,f,K,T,p⟩ := pages k ⟨i,hi,hk⟩
  exact ⟨u,f,K,T,p _ hi hk _ r ri⟩

end EFL13M33Three.Vacancy.Flex
