module
public import EFL13.M33Three.LeafCrossOption
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry Grid
variable {Q : Family} {g : Frame} {t : List Nat} {a b : Nat}

structure Move where
  id : Nat
  key : Nat
  inv : Nat
  into : List Nat

def digit (k i : Nat) := (k >>> (4*i)) % 16

def Move.perm (w : Move) := (List.range 13).all (fun i =>
    decide (digit w.key i < 13) && digit w.inv (digit w.key i) == i) &&
    digit w.key 10 == 10 && digit w.key 11 == 11 && digit w.key 12 == 12

def Move.agree (w : Move) (p : Nat × Nat) :=
  decide (p.2 < 2048) && (List.range 13).all fun i =>
    p.1.testBit i == p.2.testBit (digit w.key i)

def Move.check (w : Move) (src : List Nat) :=
  let ps := src.zip w.into
  w.perm && ps.map Prod.fst == src && ps.all w.agree &&
    (ps.map Prod.snd).all (fun u => (cores[w.id]?.getD []).contains u) &&
    (cores[w.id]?.getD []).all (fun u => (ps.map Prod.snd).contains u)

theorem Move.action {w : Move} (ok : w.perm) :
    ∃ e : P ↪ P, (∀ p, (e p).val = digit w.key p.val) ∧ e 10 = 10 ∧ e 11 = 11 ∧ e 12 = 12 := by
  simp only [perm,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨each,x⟩,y⟩,z⟩ := ok
  let f (i : P) : P := ⟨digit w.key i.val,(each _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : digit w.key i.val = digit w.key j.val := congrArg Fin.val h
    exact Fin.ext ((each _ i.isLt).2.symm.trans ((congrArg (digit w.inv) e).trans (each _ j.isLt).2))
  exact ⟨⟨f,inj⟩,fun i => rfl,Fin.ext x,Fin.ext y,Fin.ext z⟩

theorem Move.transfer {w : Move} (ok : w.check t) (modl : g.Models Q t)
    (live : t ≠ []) :
    ∃ k : Frame, k.x = g.x ∧ k.y = g.y ∧ k.z = g.z ∧ ∃ c ∈ cores, k.Models Q c := by
  let ps := t.zip w.into
  simp only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨pr,src⟩,good⟩,fwd⟩,back⟩ := ok
  obtain ⟨e,how,z,x,y⟩ := action pr
  let k : Frame := ⟨g.x,g.y,g.z,g.lab.trans e,by simp [g.lx,x],by simp [g.ly,y],by simp [g.lz,z]⟩
  have pair (U : Line) (i : g.x ∉ U) (j : g.y ∉ U) (b : Nat) (m : (g.code U,b) ∈ ps) :
      k.code U = b := by
    have pass := good _ m
    simp only [agree,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at pass
    apply readMask k U i j _ pass.1
    intro p
    change b.testBit (e (g.lab p)).val = _
    rw [how,← pass.2 _ (g.lab p).isLt]
    apply Bool.eq_iff_iff.mpr
    rw [g.bit,Frame.out,erase_eq_of_notMem i,erase_eq_of_notMem j,decide_eq_true_eq]
  cases h : cores[w.id]? with
  | none =>
    have empty : ps = [] := by
      by_contra n
      obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ n
      have := fwd v.2 (List.mem_map.mpr ⟨v,m,rfl⟩)
      simp [h] at this
    exact (live (src.symm.trans (by change ps.map Prod.fst = [];rw [empty];rfl))).elim
  | some c =>
    simp only [h,Option.getD_some] at fwd back
    refine ⟨k,rfl,rfl,rfl,c,List.mem_of_getElem? h,?_⟩
    intro b
    constructor
    · intro m
      obtain ⟨⟨a,u⟩,v,rfl⟩ := List.mem_map.mp (back b m)
      have mt : a ∈ t := by rw [← src];exact List.mem_map.mpr ⟨(a,u),v,rfl⟩
      obtain ⟨U,l,r,i,j,rfl⟩ := (modl a).mp mt
      exact ⟨U,l,r,i,j,pair U i j u v⟩
    · rintro ⟨U,l,r,i,j,rfl⟩
      have mt := (modl _).mpr ⟨U,l,r,i,j,rfl⟩
      rw [← src] at mt
      obtain ⟨⟨a,u⟩,v,d⟩ := List.mem_map.mp mt
      change a = g.code U at d
      subst a
      rw [pair U i j u v]
      exact fwd _ (List.mem_map.mpr ⟨_,v,rfl⟩)

end EFL13M33Three.Cross.Norm
