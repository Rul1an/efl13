module
public import EFL13.M33Three.LeafOneRow0
public import EFL13.M33Three.LeafOneRow1
public import EFL13.M33Three.LeafOneRow2
public import EFL13.M33Three.LeafOneRow3
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.One
open EFL13Geometry EFL13Completion EFLFan Finset Walk Five Duo
variable {Q : Family} {x y a b c : P}

set_option maxHeartbeats 2600000 in
theorem covered
    (lin : Linear Q) (cov : Covers Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (many : 6 ≤ (high Q).card) (six : Six (tri Q))
    (dx : degree Q x = 1) (dy : degree Q y = 1)
    (da : degree Q a = 2) (db : degree Q b = 2) (dc : degree Q c = 2)
    (diff : distinctFive x y a b c)
    (rest : ∀ p ∉ ({x,y,a,b,c} : Line), 3 ≤ degree Q p) : Colorable Q := by
  by_contra no
  obtain ⟨xy,xa,xb,xc,ya,yb,yc,ab,ac,bc⟩ := diff
  have diffxyabc : distinctFive x y a b c := ⟨xy,xa,xb,xc,ya,yb,yc,ab,ac,bc⟩
  have restxyabc (p : P) (h : p ∉ ({x,y,a,b,c} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffxyacb : distinctFive x y a c b := ⟨xy,xa,xc,xb,ya,yc,yb,ac,ab,bc.symm⟩
  have restxyacb (p : P) (h : p ∉ ({x,y,a,c,b} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffxybac : distinctFive x y b a c := ⟨xy,xb,xa,xc,yb,ya,yc,ab.symm,bc,ac⟩
  have restxybac (p : P) (h : p ∉ ({x,y,b,a,c} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffxybca : distinctFive x y b c a := ⟨xy,xb,xc,xa,yb,yc,ya,bc,ab.symm,ac.symm⟩
  have restxybca (p : P) (h : p ∉ ({x,y,b,c,a} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffxycab : distinctFive x y c a b := ⟨xy,xc,xa,xb,yc,ya,yb,ac.symm,bc.symm,ab⟩
  have restxycab (p : P) (h : p ∉ ({x,y,c,a,b} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffxycba : distinctFive x y c b a := ⟨xy,xc,xb,xa,yc,yb,ya,bc.symm,ac.symm,ab.symm⟩
  have restxycba (p : P) (h : p ∉ ({x,y,c,b,a} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffyxacb : distinctFive y x a c b := ⟨xy.symm,ya,yc,yb,xa,xc,xb,ac,ab,bc.symm⟩
  have restyxacb (p : P) (h : p ∉ ({y,x,a,c,b} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffyxbac : distinctFive y x b a c := ⟨xy.symm,yb,ya,yc,xb,xa,xc,ab.symm,bc,ac⟩
  have restyxbac (p : P) (h : p ∉ ({y,x,b,a,c} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  have diffyxcba : distinctFive y x c b a := ⟨xy.symm,yc,yb,ya,xc,xb,xa,bc.symm,ac.symm,ab.symm⟩
  have restyxcba (p : P) (h : p ∉ ({y,x,c,b,a} : Line)) : 3 ≤ degree Q p := by
    apply rest
    simp only [mem_insert,mem_singleton] at h ⊢
    grind only
  exact (Classical.byCases (p := link Q x y) (fun vxy => (Classical.byCases (p := link Q x a) (fun vxa => (Classical.byCases (p := link Q y b) (fun vyb => (Classical.byCases (p := link Q x c) (fun vxc => (Classical.byCases (p := link Q y a) (fun vya => (Classical.byCases (p := link Q x b) (fun vxb => (no (schedule2 lin cov sz cap many six dx dy da db dc diffxyabc restxyabc vyb vya vxb vxa vxc)))
           (fun vxb => (no (schedule3 lin cov sz cap many six dy dx dc db da diffyxcba restyxcba vxc (Five.flip vxy) vya vxb)))))
          (fun vya => (no (schedule3 lin cov sz cap many six dx dy db da dc diffxybac restxybac vyb vxy vxc vya)))))
         (fun vxc => (no (schedule3 lin cov sz cap many six dy dx da dc db diffyxacb restyxacb vxa (Five.flip vxy) vyb vxc)))))
        (fun vyb => (Classical.byCases (p := link Q y c) (fun vyc => (no (schedule3 lin cov sz cap many six dx dy dc db da diffxycba restxycba vyc vxy vxa vyb)))
         (fun vyc => (Classical.byCases (p := link Q y a) (fun vya => (Classical.byCases (p := link Q x b) (fun vxb => (no (schedule3 lin cov sz cap many six dx dy da dc db diffxyacb restxyacb vya vxy vxb vyc)))
           (fun vxb => (Classical.byCases (p := link Q x c) (fun vxc => (no (schedule3 lin cov sz cap many six dx dy da db dc diffxyabc restxyabc vya vxy vxc vyb)))
            (fun vxc => (Duo.noTwin lin cov cap dx dy db dc xy bc vxb vxc vyb vyc))))))
          (fun vya => (Duo.three lin cov cap dy ya yb yc ab ac bc vya vyb vyc))))))))
       (fun vxa => (Classical.byCases (p := link Q x b) (fun vxb => (Classical.byCases (p := link Q y c) (fun vyc => (no (schedule3 lin cov sz cap many six dy dx db da dc diffyxbac restyxbac vxb (Five.flip vxy) vyc vxa)))
         (fun vyc => (Classical.byCases (p := link Q y a) (fun vya => (no (schedule3 lin cov sz cap many six dx dy da dc db diffxyacb restxyacb vya vxy vxb vyc)))
          (fun vya => (Classical.byCases (p := link Q y b) (fun vyb => (Classical.byCases (p := link Q x c) (fun vxc => (no (schedule3 lin cov sz cap many six dx dy db da dc diffxybac restxybac vyb vxy vxc vya)))
            (fun vxc => (Duo.noTwin lin cov cap dx dy da dc xy ac vxa vxc vya vyc))))
           (fun vyb => (Duo.three lin cov cap dy ya yb yc ab ac bc vya vyb vyc))))))))
        (fun vxb => (Classical.byCases (p := link Q x c) (fun vxc => (Classical.byCases (p := link Q y a) (fun vya => (no (schedule3 lin cov sz cap many six dy dx dc db da diffyxcba restyxcba vxc (Five.flip vxy) vya vxb)))
          (fun vya => (Classical.byCases (p := link Q y b) (fun vyb => (no (schedule3 lin cov sz cap many six dx dy db da dc diffxybac restxybac vyb vxy vxc vya)))
           (fun vyb => (Duo.noTwin lin cov cap dx dy da db xy ab vxa vxb vya vyb))))))
         (fun vxc => (Duo.three lin cov cap dx xa xb xc ab ac bc vxa vxb vxc))))))))
      (fun vxy => (Classical.byCases (p := link Q x a) (fun vxa => (Classical.byCases (p := link Q y a) (fun vya => (Classical.byCases (p := link Q x b) (fun vxb => (Classical.byCases (p := link Q y b) (fun vyb => (Classical.byCases (p := link Q x c) (fun vxc => (no (schedule2 lin cov sz cap many six dx dy da db dc diffxyabc restxyabc vyb vya vxb vxa vxc)))
           (fun vxc => (Classical.byCases (p := link Q y c) (fun vyc => (closes lin cov cap dx xy xc yc vxy vxc vyc))
            (fun vyc => (Classical.byCases (p := link Q a c) (fun vac => (no (schedule1 lin cov sz cap many six dx dy da db dc diffxyabc restxyabc vxb vyb vya vac vxc)))
             (fun vac => (no (schedule0 lin cov sz cap many six dx dy db dc da diffxybca restxybca vyb vxb vxa vyc (Duo.rev vac))))))))))
          (fun vyb => (closes lin cov cap dy xy.symm yb xb (Duo.rev vxy) vyb vxb))))
         (fun vxb => (Classical.byCases (p := link Q x c) (fun vxc => (Classical.byCases (p := link Q y c) (fun vyc => (Classical.byCases (p := link Q y b) (fun vyb => (closes lin cov cap dx xy xb yb vxy vxb vyb))
            (fun vyb => (Classical.byCases (p := link Q a b) (fun vab => (no (schedule1 lin cov sz cap many six dx dy da dc db diffxyacb restxyacb vxc vyc vya vab vxb)))
             (fun vab => (no (schedule0 lin cov sz cap many six dx dy dc db da diffxycba restxycba vyc vxc vxa vyb (Duo.rev vab))))))))
           (fun vyc => (closes lin cov cap dy xy.symm yc xc (Duo.rev vxy) vyc vxc))))
          (fun vxc => (Duo.three lin cov cap dx xy xb xc yb yc bc vxy vxb vxc))))))
        (fun vya => (closes lin cov cap dy xy.symm ya xa (Duo.rev vxy) vya vxa))))
       (fun vxa => (Classical.byCases (p := link Q x b) (fun vxb => (Classical.byCases (p := link Q x c) (fun vxc => (Classical.byCases (p := link Q y b) (fun vyb => (Classical.byCases (p := link Q y c) (fun vyc => (Classical.byCases (p := link Q y a) (fun vya => (closes lin cov cap dx xy xa ya vxy vxa vya))
            (fun vya => (Classical.byCases (p := link Q a b) (fun vab => (no (schedule1 lin cov sz cap many six dx dy db dc da diffxybca restxybca vxc vyc vyb (Five.flip vab) vxa)))
             (fun vab => (no (schedule0 lin cov sz cap many six dx dy dc da db diffxycab restxycab vyc vxc vxb vya vab)))))))
           (fun vyc => (closes lin cov cap dy xy.symm yc xc (Duo.rev vxy) vyc vxc))))
          (fun vyb => (closes lin cov cap dy xy.symm yb xb (Duo.rev vxy) vyb vxb))))
         (fun vxc => (Duo.three lin cov cap dx xy xa xc ya yc ac vxy vxa vxc))))
        (fun vxb => (Duo.three lin cov cap dx xy xa xb ya yb ab vxy vxa vxb)))))))
end EFL13M33Three.Outside.Regular.Leaf.One
