module
public import EFL13.M33Three.LastPaint
public import EFL13.M33Three.LastSelect
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem Route.finish (r : Route Q T x y a b u v w) (d : Data Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (ord : (p = y ∧ q = w) ∨ (p = w ∧ q = y))
    (xp : ({x,p} : Line) ∈ pairs Q) (bq : ({b,q} : Line) ∈ pairs Q) : Colorable Q := by
  let R := more ((tri Q).erase T) x y a b u v p q
  have dx := r.dx
  have dy := r.dy
  have da := r.da
  have db := r.db
  have du := r.du
  have dv := r.dv
  have dw := r.dw
  have wa := r.wa
  have uw := r.uw
  have sa : 0 < (atPt (pairs Q ∩ R) a).card := card_pos.mpr
    ⟨{x,a},mem_filter.mpr ⟨mem_inter.mpr ⟨r.xa,by simp [R,more]⟩,by simp⟩⟩
  have sb : 0 < (atPt (pairs Q ∩ R) b).card := card_pos.mpr
    ⟨{b,q},mem_filter.mpr ⟨mem_inter.mpr ⟨bq,by simp [R,more]⟩,by simp⟩⟩
  have sx : 3 ≤ (atPt (pairs Q ∩ R) x).card := by
    apply three_saved x a u p (by grind) (by grind) r.ua.symm (by grind) (by grind)
      r.xa r.xu xp <;> simp [R,more]
  have sy : 2 ≤ (atPt (pairs Q ∩ R) y).card := by
    rcases ord with ⟨e,_⟩|⟨_,e⟩
    · subst p
      apply two_saved y v x (by grind) (by grind) r.yv (by rw [pair_comm]; exact xp) <;>
        simp [R,more,pair_comm]
    subst q
    apply two_saved y v b (by grind) r.vb r.yv (by rw [pair_comm]; exact bq) <;>
      simp [R,more,pair_comm]
  apply finish7 d r.ht r.out sz (r.paint ord)
  · intro L hl; simp [more,hl]
  intro i
  change 6 + (if i ∈ T then 1 else 0) ≤
    2 * degree Q i + (atPt (pairs Q ∩ R) i).card + (if i = x then 1 else 0)
  by_cases ix : i = x
  · subst i; rw [ite_eq_right r.out,ite_eq_left rfl]; omega
  by_cases iy : i = y
  · subst i; rw [ite_eq_right r.away]; omega
  by_cases it : i ∈ T
  · rw [ite_eq_left it]
    by_cases ia : i = a
    · subst i; omega
    by_cases ib : i = b
    · subst i; omega
    have := r.top i it ia ib
    omega
  rw [ite_eq_right it]
  have := r.rest i ix iy
  omega

theorem colour (d : Data Q) (f : Level Q) (cov : Covers Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) : Colorable Q := by
  have cap (L) (hl : L ∈ Q) : L.card ≤ 3 := by have := sz L hl; omega
  obtain ⟨T,x,y,a,b,s⟩ := select d f cov cap
  obtain ⟨u,v,w,r⟩ := s.route d f cov cap
  rcases r.fork with ⟨xy,bw⟩|⟨yb,xw⟩
  · exact r.finish d sz (.inl ⟨rfl,rfl⟩) (by rw [pair_comm]; exact xy) bw
  exact r.finish d sz (.inr ⟨rfl,rfl⟩) xw (by rw [pair_comm]; exact yb)
end EFL13M33Three.Outside.Regular.Last
