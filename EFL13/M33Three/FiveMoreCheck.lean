module
public import EFL13.M33Three.FiveMorePaint

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
variable {s d : List Nat} {n u c k : ℕ} {v w : Pages} {T : Fin n → Finset Entry}
theorem slotOK_more (bound : ∀ a ∈ s, a < 256) (three : (decode 8 u).card = 3) (h : slotOK s u c T) :
    Slots (sys s) (decode 8 u) (colour c) T := by
  obtain ⟨free,size,pts,sh,sep,serves⟩ := h
  refine ⟨?_,size,pts,sh,sep,?_⟩
  · intro i z hz x hx ne m
    obtain ⟨a,ma,rfl⟩ := inSystem hx
    unfold colour
    rw [mask_decode (n:=8) (bound a ma)]
    exact free i z hz a ma (fun e => ne (congrArg (decode 8) e)) (mem_filter.mp m).2
  · intro i x hx two
    obtain ⟨a,ma,rfl⟩ := inSystem hx
    have ne : a ≠ u := by
      intro e
      rw [e,three] at two
      contradiction
    obtain ⟨z,hz,miss,diff⟩ := serves i a ma ne two
    unfold colour
    rw [mask_decode (n:=8) (bound a ma)]
    exact ⟨z,hz,fun h => miss (mem_filter.mp h).2,diff⟩


def Equipped (B : Blocks) (v w : Pages) (k : ℕ) : Prop :=
  ∃ D u f, Stock B D u f ∧ (∃ T : Fin 3 → Finset Entry, Slots B u f T ∧ Bonus B f T) ∧
    (∀ a ∈ v, a.2.testBit k → ∀ R, ValidRow B R → accepts a R → Allowed D f R) ∧
    (∀ a ∈ w, a.2.testBit k → ∀ R, ValidRow B R → accepts a R → R.card ≤ 1 → Allowed D f R)

def avoids (d : List Nat) (k : Nat) (v : Pages) :=
  ∀ a ∈ v, a.2.testBit k → ∀ x ∈ a.1, x ∉ d

def tested (s d : List Nat) (u c : Nat) :=
  u ∈ d ∧ (∀ x ∈ d, x < 256) ∧
  (∀ x ∈ d, ∀ y ∈ d, x ≠ y → x &&& y = 0) ∧
  (∀ x ∈ s, ∀ y ∈ s, x ∉ d → y ∉ d → x ≠ y → x &&& y ≠ 0 → shade c x ≠ shade c y)

theorem avoids.off (bd : ∀ x ∈ d, x < 256) (ok : avoids d k v) {a} (ha : a ∈ v)
    (bit : a.2.testBit k) {R} (acc : accepts a R) : Disjoint R (sys d) := by
  apply disjoint_left.mpr
  intro b hb hd
  obtain ⟨x,hx,rfl⟩ := inSystem hd
  have t := acc _ hb
  rw [mask_decode (n:=8) (bd _ hx)] at t
  exact ok a ha bit x t hx

theorem equipped (u c : Nat) (d : List Nat) (T : Fin 3 → Finset Entry)
    (bound : ∀ x ∈ s, x < 256) (three : (decode 8 u).card = 3)
    (proof : tested s d u c) (h : slotOK s u c T) (double : bonusCheck s c T)
    (r : rowOK s c k v) (off : avoids d k v) (gate : avoids d k w) :
    Equipped (sys s) v w k := by
  obtain ⟨mem,bd,mt,proper⟩ := proof
  have inc (x) (hx : x ∈ d) : decode 8 x ∈ sys d :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  refine ⟨sys d,decode 8 u,colour c,⟨inc u mem,?_,?_⟩,⟨T,slotOK_more bound three h,?_⟩,?_,?_⟩
  · intro b hb e he ne
    obtain ⟨x,hx,rfl⟩ := inSystem hb
    obtain ⟨y,hy,rfl⟩ := inSystem he
    by_contra hit
    exact (meetDigits (bd x hx) (bd y hy)).mp hit (mt x hx y hy (fun eq => ne (congrArg (decode 8) eq)))
  · intro b hb e he bu eu ne meet
    obtain ⟨x,hx,rfl⟩ := inSystem hb
    obtain ⟨y,hy,rfl⟩ := inSystem he
    unfold colour
    rw [mask_decode (n:=8) (bound x hx),mask_decode (n:=8) (bound y hy)]
    exact proper x hx y hy (fun t => bu (inc x t)) (fun t => eu (inc y t))
      (fun e => ne (congrArg (decode 8) e)) ((meetDigits (bound x hx) (bound y hy)).mp meet)
  · intro x hx sz
    obtain ⟨a,ma,rfl⟩ := inSystem hx
    obtain ⟨i,z,hz,w,hw,d,p,q,r,t⟩ := double a ma sz
    unfold colour
    rw [mask_decode (n:=8) (bound _ ma)]
    exact ⟨i,z,hz,w,hw,d,fun h => p (mem_filter.mp h).2,q,fun h => r (mem_filter.mp h).2,t⟩
  · intro a ha bit R valid acc
    refine ⟨off.off bd ha bit acc,?_⟩
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := inSystem (valid.1 _ hx).1
    obtain ⟨j,hj,rfl⟩ := inSystem (valid.1 _ hy).1
    have m := acc _ hx
    have q := acc _ hy
    unfold colour
    rw [mask_decode (n:=8) (bound _ hi)] at m ⊢
    rw [mask_decode (n:=8) (bound _ hj)] at q ⊢
    exact r _ ha bit _ m hi _ q hj (fun e => ne (congrArg (decode 8) e))
  · intro a ha bit R _ acc le
    exact ⟨gate.off bd ha bit acc,fun x hx y hy ne => (ne (card_le_one.mp le x hx y hy)).elim⟩

end EFL13M33Three.Vacancy.Flex.More
