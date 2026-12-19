module
public import EFL13.Rainbow8.Assemble
@[expose] public section
/-! # Stap 3 met een zevenkleurig buitenpalet

Kleur 0 ligt op de vijfpuntslijn en op de 2-lijnen van de vrije factor (palet 0).
Gedragen paren hebben paletkleur 1…6 en krijgen 7…12. De kruisparen krijgen 1…6 via
BKW. Met alle vijf ankers gebruikt heeft een anker hoogstens zes kruisparen en een
buitenpunt hoogstens vijf. -/
namespace EFLK8Palette
open Finset EFLOuter8 EFL13Completion EFLRainbow8

def code7 (c : Fin 7) : Fin 13 := if c = 0 then 0 else ⟨c.val + 6, by have := c.isLt; omega⟩
def linkC (j : Fin 6) : Fin 13 := ⟨j.val + 1, by have := j.isLt; omega⟩

private theorem sep7 : (∀ c j, code7 c ≠ linkC j) ∧ (∀ j, linkC j ≠ 0) ∧
    Function.Injective code7 ∧ Function.Injective linkC ∧ (∀ c, code7 c = 0 → c = 0) := by
  decide +kernel

private theorem six : ∀ m ∈ edges, (univ.filter fun x : Fin 8 => x ∉ vertices m).card = 6 := by
  decide +kernel

private theorem free_of (k : Nat → Fin 6) {a x} (ok : (a,x) ∈ crossings k)
    {m} (hm : m ∈ edges) (key : k m = digit a) : x ∉ vertices m := by
  intro hx
  have n := (mem_filter.mp ok).2
  change (!edges.any fun n => (k n).val == a.val+1 && n.testBit x.val) = true at n
  have on : edges.any (fun n => (k n).val == a.val+1 && n.testBit x.val) = true :=
    List.any_eq_true.mpr ⟨m,hm,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (congrArg Fin.val key),(mem_filter.mp hx).2⟩⟩
  simp [on] at n

/-- Kruisgraad: een gebruikt anker heeft hoogstens zes kruisparen, een buitenpunt hoogstens vijf. -/
theorem cross_deg (k : Nat → Fin 6) (used : ∀ i, 1 ≤ (assigned k i).card) (e : Fin 5 × Fin 8) :
    max (BKW.degL (crossings k) e.1) (BKW.degR (crossings k) e.2) ≤ 6 := by
  classical
  apply max_le
  · obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (assigned k e.1).card by have := used e.1; omega)
    obtain ⟨me,mk⟩ := mem_filter.mp hm
    let S := (crossings k).filter fun g => g.1 = e.1
    have inj : (↑S : Set (Fin 5 × Fin 8)).InjOn Prod.snd := by
      intro a ha b hb eq
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
    change S.card ≤ 6
    rw [← card_image_of_injOn inj, ← six m (List.mem_toFinset.mp me)]
    apply card_le_card
    intro x hx
    obtain ⟨⟨i,y⟩,hg,rfl⟩ := mem_image.mp hx
    obtain ⟨h,al⟩ := mem_filter.mp hg
    change i = e.1 at al
    subst al
    exact mem_filter.mpr ⟨mem_univ _, free_of k h (List.mem_toFinset.mp me) mk⟩
  · let S := (crossings k).filter fun g => g.2 = e.2
    have inj : (↑S : Set (Fin 5 × Fin 8)).InjOn Prod.fst := by
      intro a ha b hb eq
      exact Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    change S.card ≤ 6
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp)

/-- **Stap 3, semantisch.** Een juiste zevenkleurige paletkleuring van K₈ die regenboog is
per anker en kleur 0 alleen op ongedragen paren legt, geeft een 13-kleuring van de familie. -/
theorem palette7 (k : Nat → Fin 6)
    (used : ∀ i, 1 ≤ (assigned k i).card)
    (f : Nat → Fin 7)
    (proper : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b)
    (rain : ∀ i, ∀ a ∈ assigned k i, ∀ b ∈ assigned k i, a ≠ b → f a ≠ f b)
    (carried : ∀ m ∈ edges, k m ≠ 0 → f m ≠ 0) :
    Colorable (keyFamily edges k) := by
  classical
  have sep := sep7
  obtain ⟨bc,_,bip⟩ := BKW.list_edge_colouring (crossings k) (fun _ => (univ : Finset (Fin 6)))
    (by simpa using fun e (_ : e ∈ crossings k) => cross_deg k used e)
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
      have h := (hit_ext ..).mp zm
      have j := (hit_ext ..).mp zn
      apply bne_iff_ne.mpr
      intro hz
      have bad := congrArg (fun v : Nat => v.testBit x.val) hz
      simp [h,j] at bad
  have baseHit : ∀ m (c : Fin 6), (∃ z, z ∈ EFLOuter8.base ∧ z ∈ lifted m c) → c ≠ 0 := by
    rintro m c ⟨z,zb,zm⟩ rfl
    obtain ⟨i,_,rfl⟩ := mem_image.mp (anchors ▸ zb)
    have h := (hit_anchor m 0 i).mp zm
    change 0 = i.val + 1 at h
    omega
  let code : Shape → Fin 13
    | .base => 0
    | .ext m => code7 (f m)
    | .link a x => linkC (bc (a,x))
  have pick (M : ↥(keyFamily edges k)) : ∃ t, present k t ∧ line k t = M.val := by
    rcases (raw_cases edges (by decide +kernel) k M.val).mp M.property with h | ⟨m,hm,h⟩ | ⟨a,x,ok,h⟩
    · exact ⟨.base,True.intro,h.symm⟩
    · exact ⟨.ext m,hm,h.symm⟩
    · exact ⟨.link a x,mem_filter.mpr ⟨mem_univ _,ok⟩,h.symm⟩
  choose t member project using pick
  refine ⟨fun M => code (t M),?_⟩
  intro M N diff meets
  have ne : line k (t M) ≠ line k (t N) :=
    fun h => diff (Subtype.ext ((project M).symm.trans (h.trans (project N))))
  rw [← project M,← project N] at meets
  have hm := member M
  have hn := member N
  change code (t M) ≠ code (t N)
  generalize t M = s at *
  generalize t N = v at *
  cases s <;> cases v
  · exact (ne rfl).elim
  · rename_i n
    have fn : f n ≠ 0 := carried n hn (baseHit n (k n) meets)
    exact fun h => fn (sep.2.2.2.2 _ h.symm)
  · exact (sep.2.1 _).symm
  · rename_i m
    obtain ⟨z,za,zb⟩ := meets
    have fm : f m ≠ 0 := carried m hm (baseHit m (k m) ⟨z,zb,za⟩)
    exact fun h => fm (sep.2.2.2.2 _ h)
  · exact sep.2.2.1.ne (core _ hm _ hn (fun h => ne (h ▸ rfl)) meets)
  · exact sep.1 _ _
  · exact sep.2.1 _
  · exact (sep.1 _ _).symm
  · rename_i a x b y
    have meet : ∀ a x b y, (∃ z, z ∈ cross a x ∧ z ∈ cross b y) → a=b ∨ x=y := by decide +kernel
    apply sep.2.2.2.1.ne
    apply bip _ hm _ hn _ (meet a x b y meets)
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ne rfl

end EFLK8Palette
