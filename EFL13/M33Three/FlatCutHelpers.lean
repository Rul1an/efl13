module
public import EFL13.M33Three.FlatCutReady
public import EFL13.M33Three.FlatCutAux
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {z a u v w : Fin 13}

theorem Setup.helpers3 (s : Setup Q x y z a T) (d : Data Q) (f : FourLow Q)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (m : ({x,y,z} : Line) ∈ tri Q) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ degree Q u = 3 ∧ degree Q v = 3 ∧ degree Q w = 3 ∧
      ({x,u} : Line) ∈ pairs Q ∧ ({y,v} : Line) ∈ pairs Q ∧ ({z,w} : Line) ∈ pairs Q := by
  have within {p q r} (dp : degree Q p = 2) (dq : degree Q q = 2) (dr : degree Q r = 2)
      (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
      (pm : p ∈ ({x,y,z} : Line)) (qm : q ∈ ({x,y,z} : Line)) (rm : r ∈ ({x,y,z} : Line)) :
      3 ≤ (helpers Q p).card :=
    three_helpers d f dp dq dr pq pr qr (in_support m pm qm) (in_support m pm rm) (in_support m pm pm)
  have nx := within s.dx s.dy s.dz s.xy s.xz s.yz (by simp) (by simp) (by simp)
  have ny := within s.dy s.dx s.dz s.xy.symm s.yz s.xz (by simp) (by simp) (by simp)
  have nz := within s.dz s.dx s.dy s.xz.symm s.yz.symm s.xy (by simp) (by simp) (by simp)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (helpers Q x).card by omega)
  obtain ⟨v,hv,vu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u} : Line).card < (helpers Q y).card by rw [card_singleton]; omega)
  have uv : u ≠ v := by simpa [eq_comm] using vu
  obtain ⟨w,hw,wo⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Line).card < (helpers Q z).card by rw [card_pair uv]; omega)
  obtain ⟨du,_,pu⟩ := give d.lin cov cap m (by simp) hu
  obtain ⟨dv,_,pv⟩ := give d.lin cov cap m (by simp) hv
  obtain ⟨dw,_,pw⟩ := give d.lin cov cap m (by simp) hw
  simp only [mem_insert,mem_singleton,not_or] at wo
  exact ⟨u,v,w,uv,Ne.symm wo.1,Ne.symm wo.2,du,dv,dw,pu,pv,pw⟩

end EFL13M33Three.Outside.Regular.FlatCut
