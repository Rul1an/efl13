module
public import EFL13.M33Three.LeafPentBase
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}
variable {x y p q z : P} {U V : Line} {d : P → ℕ} {M N : Finset ℕ}

variable {c : ℕ} {R : Line}

theorem RowUse.unique (h : Rainbow O a d M) (g : Function.Involutive a)
    (u : RowUse O x a d U c) (v : RowUse O x a d V c) : U = V := by
  obtain ⟨p,m,rfl,e⟩ := u
  obtain ⟨q,n,rfl,f⟩ := v
  rcases h.sep p m q n (e.symm.trans f) with rfl|rfl
  · rfl
  rw [g]
  ext; simp; tauto

theorem RowUse.inPalette (h : Rainbow O a d M) (u : RowUse O x a d U c) : c ∈ M := by
  obtain ⟨p,m,_,rfl⟩ := u
  exact h.use p m

theorem Numbered.cancel (h : Numbered O a b d M N) (z : P) (m : p ∈ O) (n : q ∈ O)
    (eq : ink d z p = ink d z q) : p = q :=
  h.inj m n (shift (d z) _ _ (h.small _ m) (h.small _ n) eq)

def Handles (O : Line) (x y : P) (a b : P → P) (R : Line) :=
  ∀ p ∈ O, a p = p → b p = p → R = {x,p} ∨ R = {y,p}

theorem stable (lin : Linear Q) (ga : Star Q x (field x y) a) (gb : Star Q y (field x y) b)
    (h : Numbered (field x y) a b d M N) (handle : Handles (field x y) x y a b R)
    (u : U ∈ Q) (v : V ∈ Q) (ur : U ≠ R) (vr : V ≠ R)
    (m : Old x y a b d U c) (n : Old x y a b d V c)
    (pu : p ∈ U) (pv : p ∈ V) : U = V := by
  by_cases px : p = x
  · subst p; exact RowUse.unique h.first ga.inv (m.atX pu) (n.atX pv)
  by_cases py : p = y
  · subst p; exact RowUse.unique h.secondRow gb.inv (m.atY pu) (n.atY pv)
  have f := (inField (p:=p) (x:=x) (y:=y)).mpr ⟨px,py⟩
  obtain ⟨q,l,s,e,g⟩ := m.atP _ f pu
  obtain ⟨z,k,t,j,w⟩ := n.atP _ f pv
  have eq := h.cancel p l k (e.symm.trans j)
  subst z
  by_cases pq : p = q
  · rcases g pq with ⟨ex,ax⟩|⟨ex,by'⟩ <;> rcases w pq with ⟨ey,ay⟩|⟨ey,bz⟩
    · exact ex.trans ey.symm
    · rcases handle _ f ax bz with r|r
      · exact (ur (ex.trans r.symm)).elim
      exact (vr (ey.trans r.symm)).elim
    · rcases handle _ f ay by' with r|r
      · exact (vr (ey.trans r.symm)).elim
      exact (ur (ex.trans r.symm)).elim
    exact ex.trans ey.symm
  exact Five.same lin u v pq pu s pv t

theorem vacated (lin : Linear Q) (h : Numbered (field x y) a b d M N)
    (m : z ∈ field x y) (n : p ∈ field x y) (diff : z ≠ p)
    (w : ∃ T ∈ extra Q x y, z ∈ T ∧ p ∈ T)
    (u : U ∈ Q) (out : U ∉ extra Q x y) (ok : Old x y a b d U (ink d z p)) : z ∉ U := by
  intro j
  obtain ⟨q,k,s,e,_⟩ := ok.atP _ m j
  have eq := h.cancel z n k e
  subst q
  obtain ⟨T,t,v,r⟩ := w
  have same := Five.same lin u (mem_filter.mp (memExtra.mp t).1).1 diff j s v r
  exact out (same.symm ▸ t)

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
