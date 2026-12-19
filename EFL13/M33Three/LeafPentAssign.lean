module
public import EFL13.M33Three.LeafPentPatch
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}
variable {x y p q z : P} {U V : Line} {d : P → ℕ} {M N : Finset ℕ}

variable {f : Line → ℕ} {R : Line} {c k l : ℕ}

def Grant (Q : Family) (x y : P) (a b : P → P) (d : P → ℕ) (f : Line → ℕ)
    (R : Line) (c k : ℕ) (U : Line) (l : ℕ) :=
  (U = R ∧ l = c) ∨ (U = {x,y} ∧ l = k) ∨ (U ∈ extra Q x y ∧ f U = l) ∨
    (U ∉ extra Q x y ∧ U ≠ R ∧ Old x y a b d U l)

theorem Patch.allocate (pat : Patch Q x y a b d f R c) (paint : ExtraPaint (extra Q x y) f)
    (fresh : k = 11 ∨ k = 12)
    (lin : Linear Q) (ne : x ≠ y) (ga : Star Q x (field x y) a) (gb : Star Q y (field x y) b)
    (free : Free Q x y) (m : U ∈ Q) (lo : 2 ≤ U.card) (hi : U.card ≤ 3) :
    ∃ l : Fin 13, Grant Q x y a b d f R c k U l.val := by
  by_cases r : U = R
  · exact ⟨⟨c,pat.cap⟩,.inl ⟨r,rfl⟩⟩
  by_cases j : U = {x,y}
  · exact ⟨⟨k,by omega⟩,.inr (.inl ⟨j,rfl⟩)⟩
  by_cases t : U ∈ extra Q x y
  · exact ⟨⟨f U,by have := paint.high U t; omega⟩,.inr (.inr (.inl ⟨t,rfl⟩))⟩
  obtain ⟨i,h⟩ := base lin ne ga gb d m lo hi free t j
  exact ⟨⟨i,h.low.trans (by decide)⟩,.inr (.inr (.inr ⟨t,r,h⟩))⟩

theorem Grant.atPatch (m : Grant Q x y a b d f R c k U c) (pat : Patch Q x y a b d f R c)
    (diff : c ≠ k) (u : U ∈ Q) (pR : p ∈ R) (pu : p ∈ U) : U = R := by
  rcases m with ⟨eq,_⟩|⟨_,e⟩|⟨t,e⟩|⟨out,_,old⟩
  · exact eq
  · exact (diff e).elim
  · exact (disjoint_left.mp (pat.outside U t e) pR pu).elim
  exact (disjoint_left.mp (pat.original U u out old) pR pu).elim

theorem Grant.atBridge (m : Grant Q x y a b d f R c k U k)
    (diff : c ≠ k) (fresh : k = 11 ∨ k = 12) (j : p ∈ ({x,y} : Line)) (pu : p ∈ U) :
    U = {x,y} := by
  rcases m with ⟨_,e⟩|⟨eq,_⟩|⟨t,_⟩|⟨_,_,old⟩
  · exact (diff e.symm).elim
  · exact eq
  · have := inField.mp (extraOutside t p pu)
    simp only [mem_insert,mem_singleton] at j
    tauto
  have := old.low
  omega

theorem compatible (lin : Linear Q) (ga : Star Q x (field x y) a) (gb : Star Q y (field x y) b)
    (h : Numbered (field x y) a b d M N) (pat : Patch Q x y a b d f R c)
    (paint : ExtraPaint (extra Q x y) f) (diff : c ≠ k) (fresh : k = 11 ∨ k = 12)
    (u : U ∈ Q) (v : V ∈ Q) (m : Grant Q x y a b d f R c k U l)
    (n : Grant Q x y a b d f R c k V l) (pu : p ∈ U) (pv : p ∈ V) : U = V := by
  by_cases er : U = R ∧ l = c
  · obtain ⟨r,rfl⟩ := er; exact r.trans (n.atPatch pat diff v (r ▸ pu) pv).symm
  by_cases es : V = R ∧ l = c
  · obtain ⟨s,rfl⟩ := es; exact (m.atPatch pat diff u (s ▸ pv) pu).trans s.symm
  by_cases ex : U = {x,y} ∧ l = k
  · obtain ⟨r,rfl⟩ := ex; exact r.trans (n.atBridge diff fresh (r ▸ pu) pv).symm
  by_cases ey : V = {x,y} ∧ l = k
  · obtain ⟨s,rfl⟩ := ey; exact (m.atBridge diff fresh (s ▸ pv) pu).trans s.symm
  rcases (m.resolve_left er).resolve_left ex with ⟨i,r⟩|⟨_,j,o⟩ <;>
    rcases (n.resolve_left es).resolve_left ey with ⟨i',r'⟩|⟨_,j',o'⟩
  · exact paint.inj i i' (r.trans r'.symm)
  · have := paint.high _ i; have := o'.low; omega
  · have := paint.high _ i'; have := o.low; omega
  exact stable lin ga gb h pat.cover u v j j' o o' pu pv

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
