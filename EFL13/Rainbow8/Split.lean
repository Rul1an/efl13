module
public import EFL13.Rainbow8.Five
public import EFL13.Outer8.KeyOrbit
public import EFL13.BKWResult
@[expose] public section
namespace EFLRainbow8
open Finset EFLOuter8 EFL13Completion
def digit (i : Fin 5) : Fin 6 := ⟨i.val+1,by omega⟩
def assigned (k : Nat → Fin 6) (i : Fin 5) := edges.toFinset.filter fun m => k m = digit i
def crossings (k : Nat → Fin 6) := (univ : Finset (Fin 5 × Fin 8)).filter fun e =>
  available edges k e.1 e.2
def encodeShade (s : Shade) : Fin 13 :=
  ⟨(if s.1 then 4 else 0)+(if s.2.1 then 2 else 0)+(if s.2.2 then 1 else 0),by split <;> split <;> split <;> decide⟩
private theorem injectShade : Function.Injective encodeShade := by decide +kernel
private theorem below : ∀ s, (encodeShade s).val < 8 := by decide +kernel
def band (k : Fin 4) : Fin 13 := ⟨8+k.val,by omega⟩
private theorem band_inj : Function.Injective band := by decide +kernel
private theorem sepBands : ∀ s j, encodeShade s ≠ band j := by decide +kernel
private theorem sepBase : (∀ s, encodeShade s ≠ 12) ∧ (∀ j, band j ≠ 12) := by decide +kernel

private theorem finite_edges : ∀ m ∈ edges, m < 256 := by decide +kernel
set_option maxHeartbeats 0 in
private theorem meetLift : ∀ m ∈ edges, ∀ n ∈ edges, ∀ c d : Fin 6,
    (∃ x, x ∈ lifted m c ∧ x ∈ lifted n d) → incident m n = true ∨ (c = d ∧ c ≠ 0) := by
  intro m _ n _ c d
  rintro ⟨z,zm,zn⟩
  by_cases zb : z ∈ EFLOuter8.base
  · obtain ⟨a,_,rfl⟩ := mem_image.mp (anchors ▸ zb)
    have h := (hit_anchor m c a).mp zm
    have j := (hit_anchor n d a).mp zn
    exact .inr ⟨Fin.ext (h.trans j.symm),by intro eq; rw [eq] at h; change 0 = a.val+1 at h; omega⟩
  · obtain ⟨x,rfl⟩ : ∃ x, outPoint x = z := by simpa [partition] using zb
    have h := (hit_ext m c x).mp zm
    have j := (hit_ext n d x).mp zn
    apply Or.inl
    apply bne_iff_ne.mpr
    intro hz
    have bad := congrArg (fun v : Nat => v.testBit x.val) hz
    simp [h,j] at bad
private theorem meetCross : ∀ a x b y, (∃ z, z ∈ cross a x ∧ z ∈ cross b y) → a=b ∨ x=y := by decide +kernel

inductive Shape where
  | base
  | ext (m : Nat)
  | link (a : Fin 5) (x : Fin 8)
def line (k : Nat → Fin 6) : Shape → LL.Line
  | .base => EFLOuter8.base
  | .ext m => lifted m (k m)
  | .link a x => cross a x
def present (k : Nat → Fin 6) : Shape → Prop
  | .base => True
  | .ext m => m ∈ edges
  | .link a x => (a,x) ∈ crossings k
def hue (f : Nat → Shade) (c : Fin 5 × Fin 8 → Fin 4) : Shape → Fin 13
  | .base => 12
  | .ext m => encodeShade (f m)
  | .link a x => band (c (a,x))

theorem split (cert : Selected) (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (deg : ∀ e ∈ crossings k, max (BKW.degL (crossings k) e.1) (BKW.degR (crossings k) e.2) ≤ 4) :
    Colorable (keyFamily edges k) := by
  classical
  have good (i) (a) (ha : a ∈ assigned k i) (b) (hb : b ∈ assigned k i) : compatible a b = true := by
    obtain ⟨aa,ka⟩ := mem_filter.mp ha
    obtain ⟨bb,kb⟩ := mem_filter.mp hb
    by_cases eq : a = b
    · simp [eq,compatible]
    · have hzero : k a ≠ 0 := by
        rw [ka]; intro no
        have imp := congrArg Fin.val no
        change i.val+1=0 at imp
        omega
      have h := legal a (List.mem_toFinset.mp aa) b (List.mem_toFinset.mp bb) eq hzero (ka.trans kb.symm)
      simp [compatible,incident,h]
  obtain ⟨f,proper,rain⟩ := five_of_selected cert (assigned k)
    (fun _ _ h => List.mem_toFinset.mp (mem_filter.mp h).1) good
  obtain ⟨c,_,bip⟩ := BKW.list_edge_colouring (crossings k) (fun _ => (univ : Finset (Fin 4)))
    (by simpa using deg)
  have pick (M : ↥(keyFamily edges k)) : ∃ t, present k t ∧ line k t = M.val := by
    rcases (raw_cases edges finite_edges k M.val).mp M.property with h | ⟨m,hm,h⟩ | ⟨a,x,ok,h⟩
    · exact ⟨.base,True.intro,h.symm⟩
    · exact ⟨.ext m,hm,h.symm⟩
    · exact ⟨.link a x,mem_filter.mpr ⟨mem_univ _,ok⟩,h.symm⟩
  choose t member project using pick
  refine ⟨fun M => hue f c (t M),?_⟩
  intro M N diff meets
  have ne : line k (t M) ≠ line k (t N) := fun h => diff (Subtype.ext ((project M).symm.trans (h.trans (project N))))
  rw [← project M,← project N] at meets
  have hm := member M
  have hn := member N
  change hue f c (t M) ≠ hue f c (t N)
  generalize t M = s at *
  generalize t N = v at *
  cases s <;> cases v
  · exact (ne rfl).elim
  · exact (sepBase.1 _).symm
  · exact (sepBase.2 _).symm
  · exact sepBase.1 _
  · rename_i m n
    have neq : m ≠ n := fun h => ne (h ▸ rfl)
    apply injectShade.ne
    obtain adj | ⟨keyEq, nz⟩ := meetLift m hm n hn (k m) (k n) meets
    · exact proper m hm n hn neq adj
    · have pos : 0 < (k m).val := by simpa [Fin.ext_iff] using (Fin.pos_iff_ne_zero.mpr nz)
      let i : Fin 5 := ⟨(k m).val-1,by have := (k m).isLt; omega⟩
      have kd : k m = digit i := Fin.ext (by change _ = (k m).val-1+1;omega)
      exact rain i m (mem_filter.mpr ⟨List.mem_toFinset.mpr hm,kd⟩)
        n (mem_filter.mpr ⟨List.mem_toFinset.mpr hn,keyEq.symm.trans kd⟩) neq
  · exact sepBands _ _
  · exact sepBase.2 _
  · exact (sepBands _ _).symm
  · rename_i a x b y
    apply band_inj.ne
    apply bip _ hm _ hn _ (meetCross a x b y meets)
    rintro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ne rfl
end EFLRainbow8
