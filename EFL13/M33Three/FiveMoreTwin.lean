module
public import EFL13.M33Three.FiveMorePaint

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def Duplex (B : Blocks) (m : ℕ) (R : Blocks) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧
    (∃ T : Fin (m+1) → Finset Entry, Slots B u f T ∧ ∀ i, Twin B f (T i)) ∧ Rain f R

def DPage (B : Blocks) (m : ℕ) (v : Pages) (k : ℕ) : Prop :=
  ∃ u f, Bank B (fun _ => ∅) u f ∧
    (∃ T : Fin (m+1) → Finset Entry, Slots B u f T ∧ ∀ i, Twin B f (T i)) ∧
    ∀ a ∈ v, a.2.testBit k → ∀ R, ValidRow B R → accepts a R → Rain f R

variable {s : List Nat} {m k : ℕ} {v : Pages}
theorem dPage (u c : ℕ) (T : Fin (m+1) → Finset Entry)
    (b : testBook s (fun _ => []) u c) (h : slotOK s u c T)
    (tw : ∀ i, twinCheck s c (T i)) (r : rowOK s c k v) :
    DPage (sys s) m v k := by
  have empty : sys [] = ∅ := by simp [sys]
  have ok := b.sound
  simp only [empty] at ok
  refine ⟨decode 8 u,colour c,ok,⟨T,h.sound b,?_⟩,?_⟩
  · intro p x hx cx y hy cy ne
    obtain ⟨i,hi,rfl⟩ := inSystem hx
    obtain ⟨j,hj,rfl⟩ := inSystem hy
    obtain ⟨z,hz,d,hd,neq,a,t,g,l⟩ := tw p i hi cx j hj cy (fun e => ne (congrArg (decode 8) e))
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

theorem p0 : DPage (sys F67.input) 1 F67.tags 0 := by
  apply dPage 7 3121748550316014412741134024280821480859242797357176713083052935848297360554284549731326944158448476958350477618040467535243427219494823543177216 (fun i => if i.val = 0 then {(0,4), (2,5), (1,6)} else {(1,4), (0,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p1 : DPage (sys F67.input) 1 F67.tags 1 := by
  apply dPage 7 989321605892418136242010084078588760140525462948923324003032527818807827130437877356365124055199947672410652482411791219873089315679063330023618541905482690060929509770657792 (fun i => if i.val = 0 then {(0,4), (1,5), (2,6)} else {(1,4), (2,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p2 : DPage (sys F67.input) 1 F67.tags 2 := by
  apply dPage 7 12486994201264024378924237838662320605155534617943512303828171873382328048174758256465393600153007917450495407311537609433269112502455187074449408 (fun i => if i.val = 0 then {(0,4), (1,5), (2,6)} else {(2,4), (0,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p3 : DPage (sys F67.input) 1 F67.tags 3 := by
  apply dPage 7 247330401473104534060502521025890687135763333563977018364900080930050314757568729717757143558434552261943887670849678317751629993428223970022286564353406204141367088308551680 (fun i => if i.val = 0 then {(1,4), (0,5), (2,6)} else {(2,4), (1,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel


theorem twins (R : Blocks) (ok : ValidRow (sys F67.input) R) :
    Duplex (sys F67.input) 1 R := by
  obtain ⟨i,hi,ri⟩ := indexed (by decide +kernel) (by decide +kernel) ok F67.checked
  have covers : ∀ a ∈ F67.tags, a.2.testBit 0 ∨ a.2.testBit 1 ∨ a.2.testBit 2 ∨ a.2.testBit 3 := by
    decide +kernel
  have usePage (k : ℕ) (p : DPage (sys F67.input) 1 F67.tags k)
      (bit : i.2.testBit k) : Duplex (sys F67.input) 1 R := by
    obtain ⟨u,f,K,T,v⟩ := p
    exact ⟨u,f,K,T,v i hi bit R ok ri⟩
  rcases covers i hi with a|a|a|a
  · exact usePage 0 p0 a
  · exact usePage 1 p1 a
  · exact usePage 2 p2 a
  · exact usePage 3 p3 a

end EFL13M33Three.Vacancy.Flex.More
