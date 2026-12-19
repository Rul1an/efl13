module
public import EFL13.Rainbow8.Degrees
public import EFL13.Rainbow8.Result
@[expose] public section
namespace EFLRainbow8
open Finset EFLOuter8 EFL13Completion
private theorem sep : (∀ s j, encodeShade s ≠ band j) ∧ (∀ s, encodeShade s ≠ 12) ∧
    (∀ j, band j ≠ 12) ∧ Function.Injective encodeShade ∧ Function.Injective band := by decide +kernel

abbrev CoreOK (k : Nat → Fin 6) (f : Nat → Shade) :=
  ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → (∃ z, z ∈ lifted m (k m) ∧ z ∈ lifted n (k n)) → f m ≠ f n

theorem core_ok (k : Nat → Fin 6) (f : Nat → Shade)
    (proper : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b)
    (rain : ∀ i, ∀ a ∈ assigned k i, ∀ b ∈ assigned k i, a ≠ b → f a ≠ f b) : CoreOK k f := by
  intro m hm n hn ne
  rintro ⟨z,zm,zn⟩
  by_cases zb : z ∈ EFLOuter8.base
  · obtain ⟨i,_,rfl⟩ := mem_image.mp (anchors ▸ zb)
    exact rain i m (mem_filter.mpr ⟨List.mem_toFinset.mpr hm,Fin.ext ((hit_anchor ..).mp zm)⟩)
      n (mem_filter.mpr ⟨List.mem_toFinset.mpr hn,Fin.ext ((hit_anchor ..).mp zn)⟩) ne
  · obtain ⟨x,rfl⟩ : ∃ x, outPoint x = z := by simpa [partition] using zb
    apply proper m hm n hn ne
    have h := (hit_ext ..).mp zm
    have j := (hit_ext ..).mp zn
    apply bne_iff_ne.mpr
    intro hz
    have bad := congrArg (fun v : Nat => v.testBit x.val) hz
    simp [h,j] at bad

theorem mix (k : Nat → Fin 6) (f : Nat → Shade) (c : Fin 5 × Fin 8 → Fin 13)
    (core : CoreOK k f)
    (noBase : ∀ e ∈ crossings k, c e ≠ 12)
    (different : ∀ e ∈ crossings k, ∀ m ∈ edges,
      (∃ z, z ∈ lifted m (k m) ∧ z ∈ cross e.1 e.2) → encodeShade (f m) ≠ c e)
    (bip : ∀ e ∈ crossings k, ∀ d ∈ crossings k, e ≠ d → (e.1=d.1 ∨ e.2=d.2) → c e ≠ c d) :
    Colorable (keyFamily edges k) := by
  classical
  let code : Shape → Fin 13
    | .base => 12
    | .ext m => encodeShade (f m)
    | .link a x => c (a,x)
  have pick (M : ↥(keyFamily edges k)) : ∃ t, present k t ∧ line k t = M.val := by
    rcases (raw_cases edges (by decide +kernel) k M.val).mp M.property with h | ⟨m,hm,h⟩ | ⟨a,x,ok,h⟩
    · exact ⟨.base,True.intro,h.symm⟩
    · exact ⟨.ext m,hm,h.symm⟩
    · exact ⟨.link a x,mem_filter.mpr ⟨mem_univ _,ok⟩,h.symm⟩
  choose t member project using pick
  refine ⟨fun M => code (t M),?_⟩
  intro M N diff meets
  have ne : line k (t M) ≠ line k (t N) := fun h => diff (Subtype.ext ((project M).symm.trans (h.trans (project N))))
  rw [← project M,← project N] at meets
  have hm := member M
  have hn := member N
  change code (t M) ≠ code (t N)
  generalize t M = s at *
  generalize t N = v at *
  cases s <;> cases v
  · exact (ne rfl).elim
  · exact (sep.2.1 _).symm
  · exact (noBase _ hn).symm
  · exact sep.2.1 _
  · exact sep.2.2.2.1.ne (core _ hm _ hn (fun h => ne (h ▸ rfl)) meets)
  · exact different _ hn _ hm meets
  · exact noBase _ hm
  · obtain ⟨z,za,zb⟩ := meets
    exact (different _ hm _ hn ⟨z,zb,za⟩).symm
  · rename_i a x b y
    have meet : ∀ a x b y, (∃ z, z ∈ cross a x ∧ z ∈ cross b y) → a=b ∨ x=y := by decide +kernel
    apply bip _ hm _ hn _ (meet a x b y meets)
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ne rfl
end EFLRainbow8
