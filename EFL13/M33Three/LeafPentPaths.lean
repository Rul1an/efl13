module
public import EFL13.M33Three.LeafPentExtract
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

theorem Board.evenPath (g : Board O a b) (one : (still O a).card = 1) :
    ∃ r v, Trail O a b (2*r) v ∧ a (v (2*r)) = v (2*r) ∧ b (v 0) = v 0 ∧
      (still (track v (2*r)) a).card = 1 ∧ (still (track v (2*r)) b).card = 1 := by
  obtain ⟨p,hp⟩ := card_eq_one.mp one
  have pm : p ∈ still O a := by rw [hp]; simp
  obtain ⟨m,e⟩ := memStill.mp pm
  have z : Trail O a b 0 (fun _ => p) :=
    ⟨fun _ _ => m, fun _ _ i j _ => by omega,fun _ n => by omega,fun _ n => by omega⟩
  have unique (q) (qm : q ∈ O) (f : a q = q) : q = p :=
    mem_singleton.mp (hp ▸ (show q ∈ still O a from memStill.mpr ⟨qm,f⟩))
  obtain ⟨n,v,t,par,d,cl⟩ := z.longest g (fun _ => e) unique
  change v n = p at d
  have ae : a (v n) = v n := by rw [d,e]
  have be : b (v 0) = v 0 := cl.resolve_right (fun k => by omega)
  obtain ⟨r,rfl⟩ : ∃ r, n = 2*r := ⟨n/2,by omega⟩
  refine ⟨r,v,t,ae,be,card_eq_one.mpr ⟨v (2*r),?_⟩,card_eq_one.mpr ⟨v 0,?_⟩⟩
  · ext x
    rw [mem_singleton]
    exact ⟨fun m => (t.onlyLast g m).2,by rintro rfl; exact memStill.mpr ⟨memTrack.mpr ⟨2*r,le_rfl,rfl⟩,ae⟩⟩
  ext x
  rw [mem_singleton]
  refine ⟨fun m => (t.onlyEnds g m).resolve_right (fun k => by omega),?_⟩
  rintro rfl
  exact memStill.mpr ⟨memTrack.mpr ⟨0,Nat.zero_le _,rfl⟩,be⟩

theorem absent {p : P} (n : (still O a).card = 0) (m : p ∈ O) : a p ≠ p := by
  intro e
  have pos := card_pos.mpr (show (still O a).Nonempty from ⟨p,memStill.mpr ⟨m,e⟩⟩)
  omega

theorem Board.startPair (g : Board O a b) (no : (still O a).card = 0) {p : P} (m : p ∈ O) :
    ∃ n v, Trail O a b n v ∧ n % 2 = 1 ∧ v n = p ∧ (b (v 0) = v 0 ∨ b (v 0) = v n) := by
  have ne := absent no m
  let f : ℕ → P := fun i => if i = 0 then a p else p
  have first : Trail O a b 1 f := by
    refine ⟨?_,?_,?_,fun _ k => by omega⟩
    · intro i _
      unfold f
      split
      · exact g.ac _ m
      exact m
    · intro i j mi mj e
      unfold f at e
      split_ifs at e <;> first | omega | exact (ne e).elim | exact (ne e.symm).elim
    intro k s
    have : k = 0 := by omega
    subst k; exact g.aInv _
  obtain ⟨n,v,t,par,eq,e⟩ := first.longest g (fun k => by omega)
    (fun _ r h => (absent no r h).elim)
  exact ⟨n,v,t,par,eq,e.imp_right And.right⟩

theorem Board.oddPath (g : Board O a b) (no : (still O a).card = 0)
    (yes : 0 < (still O b).card) :
    ∃ s v, 0 < s ∧ Trail O a b (2*s-1) v ∧ b (v 0) = v 0 ∧ b (v (2*s-1)) = v (2*s-1) ∧
      (still (track v (2*s-1)) b).card = 2 := by
  obtain ⟨p,hp⟩ := card_pos.mp yes
  obtain ⟨m,e⟩ := memStill.mp hp
  obtain ⟨n,v,t,par,eq,cl⟩ := g.startPair no m
  have end' : b (v n) = v n := by rw [eq,e]
  have ne : v 0 ≠ v n := fun h => (by have := t.uniq 0 n (Nat.zero_le _) le_rfl h; omega)
  have st := cl.resolve_right (fun k => ne (g.bInv.injective (k.trans end'.symm)))
  obtain ⟨s,rfl⟩ : ∃ s, n = 2*s-1 := ⟨n/2+1,by omega⟩
  refine ⟨s,v,by omega,t,st,end',card_eq_two.mpr ⟨v 0,v (2*s-1),ne,?_⟩⟩
  ext z
  rw [mem_insert,mem_singleton]
  refine ⟨fun h => (t.onlyEnds g h).imp_right And.right,?_⟩
  rintro (rfl|rfl)
  · exact memStill.mpr ⟨memTrack.mpr ⟨0,Nat.zero_le _,rfl⟩,st⟩
  exact memStill.mpr ⟨memTrack.mpr ⟨2*s-1,le_rfl,rfl⟩,end'⟩

theorem Board.ring (g : Board O a b) (no : (still O a).card = 0) (nb : (still O b).card = 0)
    (live : O.Nonempty) :
    ∃ k v, 2 ≤ k ∧ Trail O a b (2*k-1) v ∧ b (v 0) = v (2*k-1) := by
  obtain ⟨p,m⟩ := live
  obtain ⟨n,v,t,par,_,cl⟩ := g.startPair no m
  have r := t.inside 0 (Nat.zero_le _)
  have e := cl.resolve_left (absent nb r)
  have ne : n ≠ 1 := by
    rintro rfl
    exact absent no r (g.apart _ r ((t.aa 0 le_rfl).trans e.symm))
  exact ⟨n/2+1,v,by omega,by rw [show 2*(n/2+1)-1=n by omega]; exact t,
    by rw [show 2*(n/2+1)-1=n by omega]; exact e⟩

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
