module
public import EFL13.M33Three.LeafOneRow0
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.One
open EFL13Geometry EFL13Completion EFLFan Finset Walk Five Duo
variable {Q : Family} {x y a b c : P}

set_option maxHeartbeats 1200000 in
theorem schedule2
    (lin : Linear Q) (cov : Covers Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (many : 6 ≤ (high Q).card) (six : Six (tri Q))
    (dx : degree Q x = 1) (dy : degree Q y = 1)
    (da : degree Q a = 2) (db : degree Q b = 2) (dc : degree Q c = 2)
    (diff : distinctFive x y a b c)
    (rest : ∀ p ∉ ({x,y,a,b,c} : Line), 3 ≤ degree Q p)
    (hyb : link Q y b) (hya : link Q y a) (hxb : link Q x b) (hxa : link Q x a) (hxc : link Q x c) : Colorable Q := by
  obtain ⟨xy,xa,xb,xc,ya,yb,yc,ab,ac,bc⟩ := diff
  obtain ⟨i,di,hyi,oi⟩ := helper (p:=y) lin cov cap many (by omega) (by omega) ∅ (by rw [dy]; simp)
  have xi : x ≠ i := by grind only
  have yi : y ≠ i := by grind only
  have ai : a ≠ i := by grind only
  have bi : b ≠ i := by grind only
  have ci : c ≠ i := by grind only
  have g0 := Duo.start six
  have g1 := build g0 y i
    (initial dy)
    (initial di) (by decide)
  have g2 := build g1 y b
    (bump (initial dy) y i)
    (stay (initial db) y i yb.symm bi) (by decide)
  have g3 := build g2 y a
    (bump (bump (initial dy) y i) y b)
    (stay (stay (initial da) y i ya.symm ai) y b ya.symm ab) (by decide)
  have g4 := build g3 x b
    (stay (stay (stay (initial dx) y i xy xi) y b xy xb) y a xy xa)
    (stay (bump (stay (initial db) y i yb.symm bi) y b) y a yb.symm ab.symm) (by decide)
  have g5 := build g4 x a
    (bump (stay (stay (stay (initial dx) y i xy xi) y b xy xb) y a xy xa) x b)
    (stay (bump (stay (stay (initial da) y i ya.symm ai) y b ya.symm ab) y a) x b xa.symm ab) (by decide)
  have g6 := build g5 x c
    (bump (bump (stay (stay (stay (initial dx) y i xy xi) y b xy xb) y a xy xa) x b) x a)
    (stay (stay (stay (stay (stay (initial dc) y i yc.symm ci) y b yc.symm bc.symm) y a yc.symm ac.symm) x b xc.symm bc.symm) x a xc.symm ac.symm) (by decide)
  let H : Family := {{x,c},{x,a},{x,b},{y,a},{y,b},{y,i}}
  have good : Can (H ∪ tri Q) := by simpa only [H,insert_union,singleton_union] using g6
  have sub : H ⊆ pairs Q := by
    intro T ht
    simp only [H,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hxc
    · exact hxa
    · exact hxb
    · exact hya
    · exact hyb
    · exact hyi
  have mxc : ({x,c} : Line) ∈ H := by simp [H]
  have mcx : ({c,x} : Line) ∈ H := by rw [pair_comm]; exact mxc
  have mxa : ({x,a} : Line) ∈ H := by simp [H]
  have max : ({a,x} : Line) ∈ H := by rw [pair_comm]; exact mxa
  have mxb : ({x,b} : Line) ∈ H := by simp [H]
  have mbx : ({b,x} : Line) ∈ H := by rw [pair_comm]; exact mxb
  have mya : ({y,a} : Line) ∈ H := by simp [H]
  have may : ({a,y} : Line) ∈ H := by rw [pair_comm]; exact mya
  have myb : ({y,b} : Line) ∈ H := by simp [H]
  have mby : ({b,y} : Line) ∈ H := by rw [pair_comm]; exact myb
  have myi : ({y,i} : Line) ∈ H := by simp [H]
  have lx := tripleCap lin sub dx ac.symm bc.symm ab mxc mxa mxb
  have ly := tripleCap lin sub dy ab ai bi mya myb myi
  have la := doubleCap lin sub da xy max may
  have lb := doubleCap lin sub db xy mbx mby
  have lc := singleCap lin sub dc  mcx
  have limit (p : P) : Walk.d (pairs Q \ H) p ≤ 7 ∧ (Walk.d (pairs Q \ H) p = 7 → p = x ∨ p = y ∨ p = c) := by
    by_cases h : p ∉ ({x,y,a,b,c} : Line)
    · have := otherCap lin sub (rest p h)
      omega
    simp only [not_not,mem_insert,mem_singleton] at h
    rcases h with j|j|j|j|j <;> subst p <;> grind only
  refine conclude sz cap good (fun p => (limit p).1) (x:=x) (u:=y) (w:=c) (y:=a) (v:=b) ⟨xy,xc,xa,xb,yc,ya,yb,ac.symm,bc.symm,ab⟩ ?_
  intro p q edge dp dq
  have mp := (limit p).2 dp
  have mq := (limit q).2 dq
  have pn : p ≠ q := by rintro rfl; exact loop _ (mem_sdiff.mp edge).1
  have := removed edge myb
  have := removed edge mya
  have := removed edge mxb
  have := removed edge mxa
  have := removed edge mxc
  grind only [path,adj]
end EFL13M33Three.Outside.Regular.Leaf.One
