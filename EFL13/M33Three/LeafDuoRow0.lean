module
public import EFL13.M33Three.LeafDuoCaps
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.Duo
open EFL13Geometry EFL13Completion EFLFan Finset Walk Five
variable {Q : Family} {x y a b c d : P}

set_option maxHeartbeats 850000 in
theorem row0
    (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (diff : distinct x y a b c d)
    (dx : degree Q x = 1) (dy : degree Q y = 1)
    (da : degree Q a = 2) (db : degree Q b = 2)
    (dc : degree Q c = 2) (dd : degree Q d = 2)
    (rest : ∀ p ∉ ({x,y,a,b,c,d} : Line), 3 ≤ degree Q p)
    (six : Six (tri Q))
    (hab : link Q a b) (hyc : link Q y c) (hya : link Q y a) (hxa : link Q x a) (hxy : link Q x y) (hxd : link Q x d)
    (nbc : ¬ link Q b c) (nbd : ¬ link Q b d) (nxb : ¬ link Q x b) : Colorable Q := by
  obtain ⟨xy,xa,xb,xc,xd,ya,yb,yc,yd,ab,ac,ad,bc,bd,cd⟩ := diff
  let H := pack x y a b c a d
  have good : Can (H ∪ tri Q) := growSix six dx dy da db dc da dd xy ac ad.symm bd.symm cd.symm ad.symm
  have sub : H ⊆ pairs Q := by
    intro T ht
    simp only [H,pack,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hxd
    · exact hxy
    · exact hxa
    · exact hya
    · exact hyc
    · exact hab
  have mxd : ({x,d} : Line) ∈ H := by simp [H,pack]
  have mdx : ({d,x} : Line) ∈ H := by rw [pair_comm]; exact mxd
  have mxy : ({x,y} : Line) ∈ H := by simp [H,pack]
  have myx : ({y,x} : Line) ∈ H := by rw [pair_comm]; exact mxy
  have mxa : ({x,a} : Line) ∈ H := by simp [H,pack]
  have max : ({a,x} : Line) ∈ H := by rw [pair_comm]; exact mxa
  have mya : ({y,a} : Line) ∈ H := by simp [H,pack]
  have may : ({a,y} : Line) ∈ H := by rw [pair_comm]; exact mya
  have myc : ({y,c} : Line) ∈ H := by simp [H,pack]
  have mcy : ({c,y} : Line) ∈ H := by rw [pair_comm]; exact myc
  have mab : ({a,b} : Line) ∈ H := by simp [H,pack]
  have mba : ({b,a} : Line) ∈ H := by rw [pair_comm]; exact mab
  have lx := tripleCap lin sub dx yd.symm ad.symm ya mxd mxy mxa
  have ly := tripleCap lin sub dy xa xc ac myx mya myc
  have la := doubleCap lin sub da xy max may
  have lb := singleCap lin sub db  mba
  have lc := singleCap lin sub dc  mcy
  have ld := singleCap lin sub dd  mdx
  have limit (p : P) : Walk.d (pairs Q \ H) p ≤ 7 ∧ (Walk.d (pairs Q \ H) p = 7 → p = x ∨ p = y ∨ p = b ∨ p = c ∨ p = d) := by
    by_cases h : p ∉ ({x,y,a,b,c,d} : Line)
    · have := otherCap lin sub (rest p h)
      omega
    simp only [not_not,mem_insert,mem_singleton] at h
    rcases h with j|j|j|j|j|j <;> subst p <;> grind only
  refine conclude sz cap good (fun p => (limit p).1) (x:=x) (u:=c) (w:=d) (y:=y) (v:=b) ⟨xc,xd,xy,xb,cd,yc.symm,bc.symm,yd.symm,bd.symm,yb⟩ ?_
  intro p q edge dp dq
  have mp := (limit p).2 dp
  have mq := (limit q).2 dq
  have pn : p ≠ q := by rintro rfl; exact loop _ (mem_sdiff.mp edge).1
  have := removed edge mab
  have := removed edge myc
  have := removed edge mya
  have := removed edge mxa
  have := removed edge mxy
  have := removed edge mxd
  have := absent edge nbc
  have := absent edge nbd
  have := absent edge nxb
  grind only [path,adj]
end EFL13M33Three.Outside.Regular.Leaf.Duo
