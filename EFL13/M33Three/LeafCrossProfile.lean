module
public import EFL13.M33Three.LeafCrossNorm
public import EFL13.Geometry
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry
abbrev P := Fin 13
def flags (A B C D : Line) (x : P) : Kind :=
  (decide (x ∈ A),decide (x ∈ B),decide (x ∈ C),decide (x ∈ D))
def pop (f : P → Kind) (z : Kind) := (univ.filter fun p => f p = z).card
def signature (f : P → Kind) : Sig :=
  ⟨pop f (true,true,false,false),
   pop f (true,false,true,false),
   pop f (false,true,true,false),
   pop f (true,true,true,false),
   pop f (true,false,false,true),
   pop f (false,true,false,true),
   pop f (true,true,false,true),
   pop f (false,false,true,true),
   pop f (true,false,true,true),
   pop f (false,true,true,true),
   pop f (true,true,true,true)⟩

variable {A B C D : Line}

structure Four (A B C D : Line) : Prop where
  a : A.card = 3
  b : B.card = 3
  c : C.card = 3
  d : D.card = 3
  ab : (A ∩ B).card ≤ 1
  ac : (A ∩ C).card ≤ 1
  bc : (B ∩ C).card ≤ 1
  ad : (A ∩ D).card ≤ 1
  bd : (B ∩ D).card ≤ 1
  cd : (C ∩ D).card ≤ 1

theorem totals (f : P → Kind) (d : Kind → Bool) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ e : Bool,
      if d (a,b,c,e) then pop f (a,b,c,e) else 0) =
        (univ.filter (fun x => d (f x))).card := by
  have v := sum_card_fiberwise_eq_card_filter (univ : Finset P)
    (univ.filter (fun z => d z)) f
  rw [sum_filter,Fintype.sum_prod_type] at v
  simpa [pop,Fintype.sum_prod_type] using v

set_option maxHeartbeats 1500000 in
theorem profile (h : Four A B C D) (empty : 2 ≤ pop (flags A B C D) (false,false,false,false)) :
    (signature (flags A B C D)).ok ∧
    ∀ z, pop (flags A B C D) z = (signature (flags A B C D)).want z := by
  let f := flags A B C D
  have w := totals f (fun _ => true)
  have ha := totals f (fun z => z.1)
  have ea : (univ.filter fun x => (fun z : Kind => z.1) (f x)) = A := by
    ext x; simp [f,flags]
  rw [ea,h.a] at ha
  have hb := totals f (fun z => z.2.1)
  have eb : (univ.filter fun x => (fun z : Kind => z.2.1) (f x)) = B := by
    ext x; simp [f,flags]
  rw [eb,h.b] at hb
  have hc := totals f (fun z => z.2.2.1)
  have ec : (univ.filter fun x => (fun z : Kind => z.2.2.1) (f x)) = C := by
    ext x; simp [f,flags]
  rw [ec,h.c] at hc
  have hd := totals f (fun z => z.2.2.2)
  have ed : (univ.filter fun x => (fun z : Kind => z.2.2.2) (f x)) = D := by
    ext x; simp [f,flags]
  rw [ed,h.d] at hd
  have hab := totals f (fun z => z.1 && z.2.1)
  have eab : (univ.filter fun x => (fun z : Kind => z.1 && z.2.1) (f x)) = A ∩ B := by
    ext x; simp [f,flags]
  rw [eab] at hab
  have tab := h.ab
  have hac := totals f (fun z => z.1 && z.2.2.1)
  have eac : (univ.filter fun x => (fun z : Kind => z.1 && z.2.2.1) (f x)) = A ∩ C := by
    ext x; simp [f,flags]
  rw [eac] at hac
  have tac := h.ac
  have hbc := totals f (fun z => z.2.1 && z.2.2.1)
  have ebc : (univ.filter fun x => (fun z : Kind => z.2.1 && z.2.2.1) (f x)) = B ∩ C := by
    ext x; simp [f,flags]
  rw [ebc] at hbc
  have tbc := h.bc
  have had := totals f (fun z => z.1 && z.2.2.2)
  have ead : (univ.filter fun x => (fun z : Kind => z.1 && z.2.2.2) (f x)) = A ∩ D := by
    ext x; simp [f,flags]
  rw [ead] at had
  have tad := h.ad
  have hbd := totals f (fun z => z.2.1 && z.2.2.2)
  have ebd : (univ.filter fun x => (fun z : Kind => z.2.1 && z.2.2.2) (f x)) = B ∩ D := by
    ext x; simp [f,flags]
  rw [ebd] at hbd
  have tbd := h.bd
  have hcd := totals f (fun z => z.2.2.1 && z.2.2.2)
  have ecd : (univ.filter fun x => (fun z : Kind => z.2.2.1 && z.2.2.2) (f x)) = C ∩ D := by
    ext x; simp [f,flags]
  rw [ecd] at hcd
  have tcd := h.cd
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Bool.and_true, Bool.and_false, Nat.add_zero] at w ha hb hc hd hab hac hbc had hbd hcd

  simp only [filter_true,card_univ,Fintype.card_fin] at w
  change 2 ≤ pop f _ at empty
  change (signature f).ok ∧ ∀ z, pop f z = (signature f).want z
  have ssa : 3 - (pop f (true,true,false,false) + pop f (true,false,true,false) + pop f (true,true,true,false) + pop f (true,false,false,true) + pop f (true,true,false,true) + pop f (true,false,true,true) + pop f (true,true,true,true)) = pop f (true,false,false,false) := by
    apply Nat.sub_eq_of_eq_add
    exact (ha.symm.trans (by ac_rfl))
  have ssb : 3 - (pop f (true,true,false,false) + pop f (false,true,true,false) + pop f (true,true,true,false) + pop f (false,true,false,true) + pop f (true,true,false,true) + pop f (false,true,true,true) + pop f (true,true,true,true)) = pop f (false,true,false,false) := by
    apply Nat.sub_eq_of_eq_add
    exact (hb.symm.trans (by ac_rfl))
  have ssc : 3 - (pop f (true,false,true,false) + pop f (false,true,true,false) + pop f (true,true,true,false) + pop f (false,false,true,true) + pop f (true,false,true,true) + pop f (false,true,true,true) + pop f (true,true,true,true)) = pop f (false,false,true,false) := by
    apply Nat.sub_eq_of_eq_add
    exact (hc.symm.trans (by ac_rfl))
  have ssd : 3 - (pop f (true,false,false,true) + pop f (false,true,false,true) + pop f (true,true,false,true) + pop f (false,false,true,true) + pop f (true,false,true,true) + pop f (false,true,true,true) + pop f (true,true,true,true)) = pop f (false,false,false,true) := by
    apply Nat.sub_eq_of_eq_add
    exact (hd.symm.trans (by ac_rfl))
  have tot : (signature f).total + pop f (false,false,false,false) = 13 := by
    simp only [Sig.total,signature,ssa,ssb,ssc,ssd]
    exact Eq.trans (by ac_rfl) w
  have eleven : (signature f).total ≤ 11 := by
    clear * - tot empty
    omega
  have non : 13 - (signature f).total = pop f (false,false,false,false) := by
    exact Nat.sub_eq_of_eq_add (tot.symm.trans (Nat.add_comm _ _))
  constructor
  · simp only [Sig.ok,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,eleven⟩
    · apply Nat.le_trans _ tab
      rw [← hab]
      simp only [signature]
      exact le_of_eq (by ac_rfl)
    · apply Nat.le_trans _ tac
      rw [← hac]
      simp only [signature]
      exact le_of_eq (by ac_rfl)
    · apply Nat.le_trans _ tbc
      rw [← hbc]
      simp only [signature]
      exact le_of_eq (by ac_rfl)
    · apply Nat.le_trans _ tad
      rw [← had]
      simp only [signature]
      exact le_of_eq (by ac_rfl)
    · apply Nat.le_trans _ tbd
      rw [← hbd]
      simp only [signature]
      exact le_of_eq (by ac_rfl)
    · apply Nat.le_trans _ tcd
      rw [← hcd]
      simp only [signature]
      exact le_of_eq (by ac_rfl)
    · simp only [signature]
      have add : (pop f (true,true,false,false) + pop f (true,false,true,false) + pop f (true,true,true,false) + pop f (true,false,false,true) + pop f (true,true,false,true) + pop f (true,false,true,true) + pop f (true,true,true,true)) + pop f (true,false,false,false) = 3 := Eq.trans (by ac_rfl) ha
      exact Nat.le.intro add
    · simp only [signature]
      have add : (pop f (true,true,false,false) + pop f (false,true,true,false) + pop f (true,true,true,false) + pop f (false,true,false,true) + pop f (true,true,false,true) + pop f (false,true,true,true) + pop f (true,true,true,true)) + pop f (false,true,false,false) = 3 := Eq.trans (by ac_rfl) hb
      exact Nat.le.intro add
    · simp only [signature]
      have add : (pop f (true,false,true,false) + pop f (false,true,true,false) + pop f (true,true,true,false) + pop f (false,false,true,true) + pop f (true,false,true,true) + pop f (false,true,true,true) + pop f (true,true,true,true)) + pop f (false,false,true,false) = 3 := Eq.trans (by ac_rfl) hc
      exact Nat.le.intro add
    · simp only [signature]
      have add : (pop f (true,false,false,true) + pop f (false,true,false,true) + pop f (true,true,false,true) + pop f (false,false,true,true) + pop f (true,false,true,true) + pop f (false,true,true,true) + pop f (true,true,true,true)) + pop f (false,false,false,true) = 3 := Eq.trans (by ac_rfl) hd
      exact Nat.le.intro add
  · rintro ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact non.symm | exact ssa.symm | exact ssb.symm | exact ssc.symm | exact ssd.symm
end EFL13M33Three.Cross.Norm
