module
public import EFL13.M33Three.LeafOneRow0
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.One
open EFL13Geometry EFL13Completion EFLFan Finset Walk Five Duo
variable {Q : Family} {x y a b c : P}

set_option maxHeartbeats 1200000 in
theorem schedule1
    (lin : Linear Q) (cov : Covers Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (many : 6 ≤ (high Q).card) (six : Six (tri Q))
    (dx : degree Q x = 1) (dy : degree Q y = 1)
    (da : degree Q a = 2) (db : degree Q b = 2) (dc : degree Q c = 2)
    (diff : distinctFive x y a b c)
    (rest : ∀ p ∉ ({x,y,a,b,c} : Line), 3 ≤ degree Q p)
    (hxb : link Q x b) (hyb : link Q y b) (hya : link Q y a) (hac : link Q a c)
    (nxc : ¬ link Q x c) : Colorable Q := by
  obtain ⟨xy,xa,xb,xc,ya,yb,yc,ab,ac,bc⟩ := diff
  obtain ⟨i,di,hyi,oi⟩ := helper (p:=y) lin cov cap many (by omega) (by omega) ∅ (by rw [dy]; simp)
  have xi : x ≠ i := by grind only
  have yi : y ≠ i := by grind only
  have ai : a ≠ i := by grind only
  have bi : b ≠ i := by grind only
  have ci : c ≠ i := by grind only
  obtain ⟨j,dj,hxj,oj⟩ := helper (p:=x) lin cov cap many (by omega) (by omega) {i} (by rw [dx]; simp)
  simp only [mem_singleton] at oj
  have xj : x ≠ j := by grind only
  have yj : y ≠ j := by grind only
  have aj : a ≠ j := by grind only
  have bj : b ≠ j := by grind only
  have cj : c ≠ j := by grind only
  have ij : i ≠ j := by grind only
  obtain ⟨k,dk,hxk,ok⟩ := helper (p:=x) lin cov cap many (by omega) (by omega) {i,j} (by rw [dx]; simp [ij])
  simp only [mem_insert,not_or,mem_singleton] at ok
  have xk : x ≠ k := by grind only
  have yk : y ≠ k := by grind only
  have ak : a ≠ k := by grind only
  have bk : b ≠ k := by grind only
  have ck : c ≠ k := by grind only
  have ik : i ≠ k := by grind only
  have jk : j ≠ k := by grind only
  have g0 := Duo.start six
  have g1 := build g0 y i
    (initial dy)
    (initial di) (by decide)
  have g2 := build g1 x j
    (stay (initial dx) y i xy xi)
    (stay (initial dj) y i yj.symm ij.symm) (by decide)
  have g3 := build g2 x k
    (bump (stay (initial dx) y i xy xi) x j)
    (stay (stay (initial dk) y i yk.symm ik.symm) x j xk.symm jk.symm) (by decide)
  have g4 := build g3 x b
    (bump (bump (stay (initial dx) y i xy xi) x j) x k)
    (stay (stay (stay (initial db) y i yb.symm bi) x j xb.symm bj) x k xb.symm bk) (by decide)
  have g5 := build g4 y b
    (stay (stay (stay (bump (initial dy) y i) x j xy.symm yj) x k xy.symm yk) x b xy.symm yb)
    (bump (stay (stay (stay (initial db) y i yb.symm bi) x j xb.symm bj) x k xb.symm bk) x b) (by decide)
  have g6 := build g5 y a
    (bump (stay (stay (stay (bump (initial dy) y i) x j xy.symm yj) x k xy.symm yk) x b xy.symm yb) y b)
    (stay (stay (stay (stay (stay (initial da) y i ya.symm ai) x j xa.symm aj) x k xa.symm ak) x b xa.symm ab) y b ya.symm ab) (by decide)
  have g7 := build g6 a c
    (bump (stay (stay (stay (stay (stay (initial da) y i ya.symm ai) x j xa.symm aj) x k xa.symm ak) x b xa.symm ab) y b ya.symm ab) y a)
    (stay (stay (stay (stay (stay (stay (initial dc) y i yc.symm ci) x j xc.symm cj) x k xc.symm ck) x b xc.symm bc.symm) y b yc.symm bc.symm) y a yc.symm ac.symm) (by decide)
  let H : Family := {{a,c},{y,a},{y,b},{x,b},{x,k},{x,j},{y,i}}
  have good : Can (H ∪ tri Q) := by simpa only [H,insert_union,singleton_union] using g7
  have sub : H ⊆ pairs Q := by
    intro T ht
    simp only [H,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hac
    · exact hya
    · exact hyb
    · exact hxb
    · exact hxk
    · exact hxj
    · exact hyi
  have mac : ({a,c} : Line) ∈ H := by simp [H]
  have mca : ({c,a} : Line) ∈ H := by rw [pair_comm]; exact mac
  have mya : ({y,a} : Line) ∈ H := by simp [H]
  have may : ({a,y} : Line) ∈ H := by rw [pair_comm]; exact mya
  have myb : ({y,b} : Line) ∈ H := by simp [H]
  have mby : ({b,y} : Line) ∈ H := by rw [pair_comm]; exact myb
  have mxb : ({x,b} : Line) ∈ H := by simp [H]
  have mbx : ({b,x} : Line) ∈ H := by rw [pair_comm]; exact mxb
  have mxk : ({x,k} : Line) ∈ H := by simp [H]
  have mxj : ({x,j} : Line) ∈ H := by simp [H]
  have myi : ({y,i} : Line) ∈ H := by simp [H]
  have lx := tripleCap lin sub dx bk bj jk.symm mxb mxk mxj
  have ly := tripleCap lin sub dy ab ai bi mya myb myi
  have la := doubleCap lin sub da yc.symm mac may
  have lb := doubleCap lin sub db xy.symm mby mbx
  have lc := singleCap lin sub dc  mca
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
  have := removed edge mxb
  have := removed edge myb
  have := removed edge mya
  have := removed edge mac
  have := absent edge nxc
  grind only [path,adj]
end EFL13M33Three.Outside.Regular.Leaf.One
