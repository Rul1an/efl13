module
public import EFL13.M33Three.LeafOneTools
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.One
open EFL13Geometry EFL13Completion EFLFan Finset Walk Five Duo
variable {Q : Family} {x y a b c : P}

def distinctFive (x y a b c : P) :=
  x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

set_option maxHeartbeats 1200000 in
theorem schedule0
    (lin : Linear Q) (cov : Covers Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (many : 6 ≤ (high Q).card) (six : Six (tri Q))
    (dx : degree Q x = 1) (dy : degree Q y = 1)
    (da : degree Q a = 2) (db : degree Q b = 2) (dc : degree Q c = 2)
    (diff : distinctFive x y a b c)
    (rest : ∀ p ∉ ({x,y,a,b,c} : Line), 3 ≤ degree Q p)
    (hya : link Q y a) (hxa : link Q x a) (hxc : link Q x c)
    (nyb : ¬ link Q y b) (nbc : ¬ link Q b c) : Colorable Q := by
  obtain ⟨xy,xa,xb,xc,ya,yb,yc,ab,ac,bc⟩ := diff
  obtain ⟨i,di,hbi,oi⟩ := helper (p:=b) lin cov cap many (by omega) (by omega) ∅ (by rw [db]; simp)
  have xi : x ≠ i := by grind only
  have yi : y ≠ i := by grind only
  have ai : a ≠ i := by grind only
  have bi : b ≠ i := by grind only
  have ci : c ≠ i := by grind only
  obtain ⟨j,dj,hyj,oj⟩ := helper (p:=y) lin cov cap many (by omega) (by omega) {i} (by rw [dy]; simp)
  simp only [mem_singleton] at oj
  have xj : x ≠ j := by grind only
  have yj : y ≠ j := by grind only
  have aj : a ≠ j := by grind only
  have bj : b ≠ j := by grind only
  have cj : c ≠ j := by grind only
  have ij : i ≠ j := by grind only
  obtain ⟨k,dk,hyk,ok⟩ := helper (p:=y) lin cov cap many (by omega) (by omega) {i,j} (by rw [dy]; simp [ij])
  simp only [mem_insert,not_or,mem_singleton] at ok
  have xk : x ≠ k := by grind only
  have yk : y ≠ k := by grind only
  have ak : a ≠ k := by grind only
  have bk : b ≠ k := by grind only
  have ck : c ≠ k := by grind only
  have ik : i ≠ k := by grind only
  have jk : j ≠ k := by grind only
  obtain ⟨l,dl,hxl,ol⟩ := helper (p:=x) lin cov cap many (by omega) (by omega) {i,j,k} (by rw [dx]; simp [ij,ik,jk])
  simp only [mem_insert,not_or,mem_singleton] at ol
  have xl : x ≠ l := by grind only
  have yl : y ≠ l := by grind only
  have al : a ≠ l := by grind only
  have bl : b ≠ l := by grind only
  have cl : c ≠ l := by grind only
  have il : i ≠ l := by grind only
  have jl : j ≠ l := by grind only
  have kl : k ≠ l := by grind only
  have g0 := Duo.start six
  have g1 := build g0 b i
    (initial db)
    (initial di) (by decide)
  have g2 := build g1 y j
    (stay (initial dy) b i yb yi)
    (stay (initial dj) b i bj.symm ij.symm) (by decide)
  have g3 := build g2 y k
    (bump (stay (initial dy) b i yb yi) y j)
    (stay (stay (initial dk) b i bk.symm ik.symm) y j yk.symm jk.symm) (by decide)
  have g4 := build g3 y a
    (bump (bump (stay (initial dy) b i yb yi) y j) y k)
    (stay (stay (stay (initial da) b i ab ai) y j ya.symm aj) y k ya.symm ak) (by decide)
  have g5 := build g4 x l
    (stay (stay (stay (stay (initial dx) b i xb xi) y j xy xj) y k xy xk) y a xy xa)
    (stay (stay (stay (stay (initial dl) b i bl.symm il.symm) y j yl.symm jl.symm) y k yl.symm kl.symm) y a yl.symm al.symm) (by decide)
  have g6 := build g5 x a
    (bump (stay (stay (stay (stay (initial dx) b i xb xi) y j xy xj) y k xy xk) y a xy xa) x l)
    (stay (bump (stay (stay (stay (initial da) b i ab ai) y j ya.symm aj) y k ya.symm ak) y a) x l xa.symm al) (by decide)
  have g7 := build g6 x c
    (bump (bump (stay (stay (stay (stay (initial dx) b i xb xi) y j xy xj) y k xy xk) y a xy xa) x l) x a)
    (stay (stay (stay (stay (stay (stay (initial dc) b i bc.symm ci) y j yc.symm cj) y k yc.symm ck) y a yc.symm ac.symm) x l xc.symm cl) x a xc.symm ac.symm) (by decide)
  let H : Family := {{x,c},{x,a},{x,l},{y,a},{y,k},{y,j},{b,i}}
  have good : Can (H ∪ tri Q) := by simpa only [H,insert_union,singleton_union] using g7
  have sub : H ⊆ pairs Q := by
    intro T ht
    simp only [H,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hxc
    · exact hxa
    · exact hxl
    · exact hya
    · exact hyk
    · exact hyj
    · exact hbi
  have mxc : ({x,c} : Line) ∈ H := by simp [H]
  have mcx : ({c,x} : Line) ∈ H := by rw [pair_comm]; exact mxc
  have mxa : ({x,a} : Line) ∈ H := by simp [H]
  have max : ({a,x} : Line) ∈ H := by rw [pair_comm]; exact mxa
  have mxl : ({x,l} : Line) ∈ H := by simp [H]
  have mya : ({y,a} : Line) ∈ H := by simp [H]
  have may : ({a,y} : Line) ∈ H := by rw [pair_comm]; exact mya
  have myk : ({y,k} : Line) ∈ H := by simp [H]
  have myj : ({y,j} : Line) ∈ H := by simp [H]
  have mbi : ({b,i} : Line) ∈ H := by simp [H]
  have lx := tripleCap lin sub dx ac.symm cl al mxc mxa mxl
  have ly := tripleCap lin sub dy ak aj jk.symm mya myk myj
  have la := doubleCap lin sub da xy max may
  have lb := singleCap lin sub db  mbi
  have lc := singleCap lin sub dc  mcx
  have limit (p : P) : Walk.d (pairs Q \ H) p ≤ 7 ∧ (Walk.d (pairs Q \ H) p = 7 → p = x ∨ p = y ∨ p = b ∨ p = c) := by
    by_cases h : p ∉ ({x,y,a,b,c} : Line)
    · have := otherCap lin sub (rest p h)
      omega
    simp only [not_not,mem_insert,mem_singleton] at h
    rcases h with j|j|j|j|j <;> subst p <;> grind only
  refine conclude sz cap good (fun p => (limit p).1) (x:=a) (u:=b) (w:=x) (y:=y) (v:=c) ⟨ab,xa.symm,ya.symm,ac,xb.symm,yb.symm,bc,xy,xc,yc⟩ ?_
  intro p q edge dp dq
  have mp := (limit p).2 dp
  have mq := (limit q).2 dq
  have pn : p ≠ q := by rintro rfl; exact loop _ (mem_sdiff.mp edge).1
  have := removed edge mya
  have := removed edge mxa
  have := removed edge mxc
  have := absent edge nyb
  have := absent edge nbc
  grind only [path,adj]
end EFL13M33Three.Outside.Regular.Leaf.One
