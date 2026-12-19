module
public import EFL13.M33Three.FifteenCoordinates
public import EFL13.M33Three.FifteenPalette.Glue
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.List.Nodup
@[expose] public section

namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch EFL13M33Three.Outside
abbrev Perm10 := Equiv.Perm (Fin 10)
def Presents (p : Pairing) (g : Perm10) : Prop :=
  ∀ i : Fin 5, let x := (g (slot i 0)).val; let y := (g (slot i 1)).val
    (x,y) ∈ p ∨ (y,x) ∈ p
private def flip (x : Fin 10) : Fin 10 := ⟨(x.val ^^^ 1)%10, Nat.mod_lt _ (by decide)⟩

theorem presents_some (g : Perm10) : ∃ p ∈ pairings (List.range 10), Presents p g := by
  let f (x : Fin 10) := g (flip (g.symm x))
  have inv (x : Fin 10) : f (f x) = x := by
    simp [f,(by decide +kernel : ∀ i : Fin 10, flip (flip i)=i)]
  have free (x : Fin 10) : f x ≠ x := by
    intro eq
    have := g.injective (eq.trans (g.apply_symm_apply x).symm)
    exact (by decide +kernel : ∀ i : Fin 10, flip i ≠ i) _ this
  let fn (x : ℕ) := if h : x<10 then (f ⟨x,h⟩).val else x
  have act (i : Fin 10) : fn i.val = (f i).val := by simp [fn,i.isLt]
  obtain ⟨p,hp,legal,cover⟩ := pairings_complete (List.range 10) fn List.nodup_range
    (fun x hx => by
      let i : Fin 10 := ⟨x,List.mem_range.mp hx⟩
      exact List.mem_range.mpr ((act i) ▸ (f i).isLt))
    (fun x hx => by
      let i : Fin 10 := ⟨x,List.mem_range.mp hx⟩
      change fn (fn i.val) = i.val
      rw [act,act,inv])
    (fun x hx eq => by
      let i : Fin 10 := ⟨x,List.mem_range.mp hx⟩
      exact free i (Fin.ext ((act i).symm.trans eq)))
  refine ⟨p,hp,fun i => ?_⟩
  let a := g (slot i 0)
  let b := g (slot i 1)
  have fab : f a = b := by simp [f,a,b,(by decide +kernel : ∀ i : Fin 5, flip (slot i 0) = slot i 1)]
  obtain ⟨⟨x,y⟩,xy,located⟩ := cover a.val (List.mem_range.mpr a.isLt)
  obtain ⟨xr,ey⟩ := legal (x,y) xy
  change y = fn x at ey
  change x = a.val ∨ y = a.val at located
  rcases located with e|e
  · subst x
    have v : y = b.val := by rw [ey,act,fab]
    exact Or.inl (v ▸ xy)
  · let z : Fin 10 := ⟨x,List.mem_range.mp xr⟩
    have ea : f z = a := Fin.ext ((act z).symm.trans (ey.symm.trans e))
    have zx : z = b := (inv z).symm.trans ((congrArg f ea).trans fab)
    have v : x = b.val := congrArg Fin.val zx
    exact Or.inr (v ▸ e ▸ xy)

def edgeSum (l : List Nat) (a : Nat × Nat) := (l[a.1]!+l[a.2]!)%13

def lab (l : List Nat) (x : Fin 10) : Fin 13 := ⟨l[x.val]!%13,Nat.mod_lt _ (by decide)⟩

theorem lab_inj {l : List Nat} (ok : legal l = true) : Function.Injective (lab l) := by
  obtain ⟨u,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,bound⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨len,nd⟩ := Bool.and_eq_true_iff.mp v
  have le : l.length=10 := beq_iff_eq.mp len
  have d : l.Nodup := of_decide_eq_true nd
  intro x y eq
  have ix : x.val < l.length := by rw [le]; exact x.isLt
  have iy : y.val < l.length := by rw [le]; exact y.isLt
  have val (i : Fin 10) (h : i.val < l.length) : (lab l i).val = l[i.val] := by
    have b := of_decide_eq_true (List.all_eq_true.mp bound _ (List.getElem_mem h))
    simp [lab,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem h,Nat.mod_eq_of_lt b]
  exact Fin.ext (d.getElem_inj_iff.mp ((val x ix).symm.trans ((congrArg Fin.val eq).trans (val y iy))))

def FanRainbow (v : Fin 10 → Fin 13) (g : Perm10) : Prop :=
  Function.Injective (fun i : Fin 5 => v (g (slot i 0)) + v (g (slot i 1)))

theorem rainbow_lift {p : Pairing} {l : List Nat} {g : Perm10}
    (pr : Presents p g) (ok : rainbow l p = true) : FanRainbow (lab l) g := by
  have nd : (p.map (edgeSum l)).Nodup := of_decide_eq_true ok
  have represented (i : Fin 5) : ∃ e ∈ p,
      edgeSum l e = ((lab l (g (slot i 0)) + lab l (g (slot i 1))).val) ∧
      ∃ j : Fin 2, e.1 = (g (slot i j)).val := by
    rcases pr i with left|right
    · refine ⟨_,left,?_,0,rfl⟩
      simp [edgeSum,lab,Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod]
    · refine ⟨_,right,?_,1,rfl⟩
      simp [edgeSum,lab,Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_comm]
  intro i j eq
  obtain ⟨u,hu,cu,a,ua⟩ := represented i
  obtain ⟨v,hv,cv,b,vb⟩ := represented j
  have uv := List.inj_on_of_nodup_map nd hu hv (cu.trans ((congrArg Fin.val eq).trans cv.symm))
  have same := g.injective (Fin.ext (ua.symm.trans ((congrArg Prod.fst uv).trans vb)))
  exact congrArg Prod.fst (finProdFinEquiv.injective same)

theorem palette_perms (book : ∀ {p q : Pairing}, p ∈ pairings (List.range 10) →
    q ∈ pairings (List.range 10) → ∃ l ∈ menu, legal l = true ∧ rainbow l p = true ∧ rainbow l q = true)
    (g h : Perm10) : ∃ v : Fin 10 → Fin 13, Function.Injective v ∧
      FanRainbow v (Equiv.refl _) ∧ FanRainbow v g ∧ FanRainbow v h := by
  obtain ⟨p,hp,pg⟩ := presents_some g
  obtain ⟨q,hq,qh⟩ := presents_some h
  obtain ⟨l,_,hl,rp,rq⟩ := book hp hq
  have redOk : rainbow l red = true := (Bool.and_eq_true_iff.mp hl).2
  have first : Presents red (Equiv.refl _) := by
    unfold Presents
    decide +kernel
  exact ⟨_,lab_inj hl,rainbow_lift first redOk,rainbow_lift pg rp,rainbow_lift qh rq⟩
end EFL13M33Three.FifteenPalette
