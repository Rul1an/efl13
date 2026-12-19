module
public import EFL13.M33Three.FiveVacancyMask
public import EFL13.Rainbow8.Extend

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFLMask EFLOuter8
abbrev Entry := Pt × Shade
abbrev Pages := List (List Nat × Nat)
def ValidRow (B R : Blocks) : Prop :=
  (∀ b ∈ R, b ∈ B ∧ b.card = 2) ∧ (∀ b ∈ R, ∀ d ∈ R, b ≠ d → Disjoint b d)

def indexOK (v : Pages) : Prop :=
  v.map Prod.fst = EFLRainbow8.perfects.map Prod.snd ∧
  ∀ i ∈ v, ∀ j ∈ v, i.2 &&& j.2 ≠ 0

def accepts (w : List Nat × Nat) (R : Blocks) := ∀ b ∈ R, mask b ∈ w.1

theorem indexed {s : List Nat} (dom : ∀ a ∈ s, a < 256)
    (edges : ∀ a ∈ s, (decode 8 a).card = 2 → a ∈ EFLRainbow8.edges)
    {R : Blocks} (ok : ValidRow (sys s) R) {v : Pages} (data : indexOK v) :
    ∃ i ∈ v, accepts i R := by
  let m := R.image mask
  have item (a) (ha : a ∈ m) : a ∈ s ∧ decode 8 a ∈ R ∧ (decode 8 a).card=2 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨t,mt,rfl⟩ := inSystem (ok.1 b hb).1
    rw [mask_decode (n:=8) (dom t mt)]
    exact ⟨mt,hb,(ok.1 _ hb).2⟩
  have compat (a) (ha : a ∈ m) (b) (hb : b ∈ m) : EFLRainbow8.compatible a b = true := by
    by_cases h : a=b
    · simp [EFLRainbow8.compatible,h]
    have x := item a ha
    have y := item b hb
    have ne : decode 8 a ≠ decode 8 b := by
      intro q
      apply h
      rw [← mask_decode (n:=8) (dom _ x.1),q,mask_decode (n:=8) (dom _ y.1)]
    have z := ok.2 _ x.2.1 _ y.2.1 ne
    have eq : a &&& b = 0 := by
      by_contra hn
      exact ((meetDigits (dom _ x.1) (dom _ y.1)).mpr hn) z
    simp [EFLRainbow8.compatible,EFLRainbow8.incident,eq]
  obtain ⟨a,ma,sub⟩ := EFLRainbow8.extend m
    (fun x hx => edges _ (item x hx).1 (item x hx).2.2) compat
  have mem : a.2 ∈ v.map Prod.fst := data.1.symm ▸ List.mem_map_of_mem ma
  obtain ⟨i,hi,e⟩ := List.mem_map.mp mem
  exact ⟨i,hi,fun b hb => e.symm ▸ sub _ (mem_image_of_mem mask hb)⟩

def Free (B : Blocks) (u : Block) (f : Block → Shade) (z : Entry) : Prop :=
  ∀ b ∈ B, b ≠ u → z.1 ∈ b → f b ≠ z.2

structure Slots (B : Blocks) (u : Block) (f : Block → Shade) {n : ℕ}
    (T : Fin n → Finset Entry) : Prop where
  free : ∀ i, ∀ z ∈ T i, Free B u f z
  size : ∀ i, (T i).card = 3
  pts : ∀ i, ∀ z ∈ T i, ∀ w ∈ T i, z.1 = w.1 → z = w
  sh : ∀ i, ∀ z ∈ T i, ∀ w ∈ T i, z.2 = w.2 → z = w
  sep : ∀ i j, ∀ z ∈ T i, z ∈ T j → i=j
  serves : ∀ i, ∀ b ∈ B, b.card = 2 → ∃ z ∈ T i, z.1 ∉ b ∧ f b ≠ z.2

def Rain (f : Block → Shade) (R : Blocks) := ∀ b ∈ R, ∀ d ∈ R, b ≠ d → f b ≠ f d
def Choice (B : Blocks) (n : ℕ) (R Q : Blocks) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧ (∃ T : Fin n → Finset Entry, Slots B u f T) ∧
    Rain f R ∧ Rain f Q
def Atlas (B : Blocks) (n : ℕ) := ∀ R Q, ValidRow B R → ValidRow B Q → Choice B n R Q

def Page (B : Blocks) (n : ℕ) (v : Pages) (k : ℕ) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧ (∃ T : Fin n → Finset Entry, Slots B u f T) ∧
    ∀ a ∈ v, a.2.testBit k → ∀ R, ValidRow B R → accepts a R → Rain f R

theorem assemble {s : List Nat} {n : ℕ} (v : Pages)
    (dom : ∀ a ∈ s, a < 256)
    (edges : ∀ a ∈ s, (decode 8 a).card = 2 → a ∈ EFLRainbow8.edges)
    (data : indexOK v)
    (pages : ∀ k, (∃ i ∈ v, i.2.testBit k) → Page (sys s) n v k) :
    Atlas (sys s) n := by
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

end EFL13M33Three.Vacancy.Flex
