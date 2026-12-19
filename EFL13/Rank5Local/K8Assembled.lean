module
public import EFL13.Rainbow8.Assemble
@[expose] public section
namespace EFLK8Assembled
open Finset EFLOuter8 EFL13Completion EFLRainbow8

/-- Algemene sluitstap: buitenkleuring f, kruiskleuring h, met kleur 0 alleen op L en op
ongedragen buitenparen. -/
theorem assembled (k : Nat → Fin 6) (f : Nat → Fin 13) (h : Fin 5 × Fin 8 → Fin 13)
    (proper : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b)
    (rain : ∀ i, ∀ a ∈ assigned k i, ∀ b ∈ assigned k i, a ≠ b → f a ≠ f b)
    (carried : ∀ m ∈ edges, k m ≠ 0 → f m ≠ 0)
    (crossNZ : ∀ e ∈ crossings k, h e ≠ 0)
    (atPoint : ∀ e ∈ crossings k, ∀ m ∈ edges, e.2 ∈ vertices m → h e ≠ f m)
    (atAnchor : ∀ e ∈ crossings k, ∀ m ∈ assigned k e.1, h e ≠ f m)
    (bip : ∀ e ∈ crossings k, ∀ d ∈ crossings k, e ≠ d → (e.1 = d.1 ∨ e.2 = d.2) → h e ≠ h d) :
    Colorable (keyFamily edges k) := by
  classical
  have core : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n →
      (∃ z, z ∈ lifted m (k m) ∧ z ∈ lifted n (k n)) → f m ≠ f n := by
    intro m hm n hn ne
    rintro ⟨z,zm,zn⟩
    by_cases zb : z ∈ EFLOuter8.base
    · obtain ⟨i,_,rfl⟩ := mem_image.mp (anchors ▸ zb)
      exact rain i m (mem_filter.mpr ⟨List.mem_toFinset.mpr hm,Fin.ext ((hit_anchor ..).mp zm)⟩)
        n (mem_filter.mpr ⟨List.mem_toFinset.mpr hn,Fin.ext ((hit_anchor ..).mp zn)⟩) ne
    · obtain ⟨x,rfl⟩ : ∃ x, outPoint x = z := by simpa [partition] using zb
      apply proper m hm n hn ne
      have h1 := (hit_ext ..).mp zm
      have h2 := (hit_ext ..).mp zn
      apply bne_iff_ne.mpr
      intro hz
      have bad := congrArg (fun v : Nat => v.testBit x.val) hz
      simp [h1,h2] at bad
  have baseHit : ∀ m (c : Fin 6), (∃ z, z ∈ EFLOuter8.base ∧ z ∈ lifted m c) → c ≠ 0 := by
    rintro m c ⟨z,zb,zm⟩ rfl
    obtain ⟨i,_,rfl⟩ := mem_image.mp (anchors ▸ zb)
    have e := (hit_anchor m 0 i).mp zm
    change 0 = i.val + 1 at e
    omega
  have extLink : ∀ m ∈ edges, ∀ a x, (a,x) ∈ crossings k →
      (∃ z, z ∈ lifted m (k m) ∧ z ∈ cross a x) → f m ≠ h (a,x) := by
    intro m hm a x hc ⟨z,zm,zx⟩
    rcases mem_insert.mp zx with ea | eb
    · have key : k m = digit a := Fin.ext ((hit_anchor ..).mp (ea ▸ zm))
      exact (atAnchor _ hc m (mem_filter.mpr ⟨List.mem_toFinset.mpr hm,key⟩)).symm
    · have atx : x ∈ vertices m :=
        mem_filter.mpr ⟨mem_univ _,(hit_ext ..).mp ((mem_singleton.mp eb) ▸ zm)⟩
      exact (atPoint _ hc m hm atx).symm
  let code : Shape → Fin 13
    | .base => 0
    | .ext m => f m
    | .link a x => h (a,x)
  have pick (M : ↥(keyFamily edges k)) : ∃ t, present k t ∧ line k t = M.val := by
    rcases (raw_cases edges (by decide +kernel) k M.val).mp M.property with e | ⟨m,hm,e⟩ | ⟨a,x,ok,e⟩
    · exact ⟨.base,True.intro,e.symm⟩
    · exact ⟨.ext m,hm,e.symm⟩
    · exact ⟨.link a x,mem_filter.mpr ⟨mem_univ _,ok⟩,e.symm⟩
  choose t member project using pick
  refine ⟨fun M => code (t M),?_⟩
  intro M N diff meets
  have ne : line k (t M) ≠ line k (t N) :=
    fun e => diff (Subtype.ext ((project M).symm.trans (e.trans (project N))))
  rw [← project M,← project N] at meets
  have hm := member M
  have hn := member N
  change code (t M) ≠ code (t N)
  generalize t M = s at *
  generalize t N = v at *
  cases s <;> cases v
  · exact (ne rfl).elim
  · rename_i n
    exact (carried n hn (baseHit n (k n) meets)).symm
  · exact (crossNZ _ hn).symm
  · rename_i m
    obtain ⟨z,za,zb⟩ := meets
    exact carried m hm (baseHit m (k m) ⟨z,zb,za⟩)
  · exact core _ hm _ hn (fun e => ne (e ▸ rfl)) meets
  · rename_i m a x
    exact extLink m hm a x hn meets
  · exact crossNZ _ hm
  · rename_i a x m
    obtain ⟨z,za,zb⟩ := meets
    exact (extLink m hn a x hm ⟨z,zb,za⟩).symm
  · rename_i a x b y
    have meet : ∀ a x b y, (∃ z, z ∈ cross a x ∧ z ∈ cross b y) → a=b ∨ x=y := by decide +kernel
    apply bip _ hm _ hn _ (meet a x b y meets)
    rintro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ne rfl

end EFLK8Assembled
