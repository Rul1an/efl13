module
public import EFL13.FisherGram
@[expose] public section

namespace EFLFisherExtra
open Finset
variable {α : Type*} [DecidableEq α]

def TwoEdges (F : Finset α) (edge : α → α → Prop) : Prop :=
  ∃ a b c d, [a,b,c,d].Nodup ∧ ({a,b,c,d} : Finset α) ⊆ F ∧ edge a b ∧ edge c d

def ThreeEdges (F : Finset α) (edge : α → α → Prop) : Prop :=
  ∃ a b c d u v, [a,b,c,d,u,v].Nodup ∧ ({a,b,c,d,u,v} : Finset α) ⊆ F ∧
    edge a b ∧ edge c d ∧ edge u v

def TriangleEdge (F : Finset α) (edge : α → α → Prop) : Prop :=
  ∃ a b u c d, [a,b,u,c,d].Nodup ∧ ({a,b,u,c,d} : Finset α) ⊆ F ∧
    edge a b ∧ edge a u ∧ edge b u ∧ edge c d

def DegreeTwo (F : Finset α) (edge : α → α → Prop) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, edge a b → edge a c → edge a d →
    b = c ∨ b = d ∨ c = d

private theorem keep_quiet {F : Finset α} {edge : α → α → Prop}
    (sym : ∀ ⦃a b⦄, edge a b → edge b a) (irr : ∀ a, ¬ edge a a) (degree : DegreeTwo F edge)
    {a b c d : α} (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (cd : edge c d)
    (outside : ∀ x ∈ F \ {a,b,c,d}, ∀ y ∈ F \ {a,b,c,d}, ¬ edge x y)
    (quiet : ∀ x ∈ F \ {a,b,c,d}, ¬ edge a x) :
    ∃ D ⊆ F, D.card ≤ 2 ∧ AtMostOneEdge (F \ D) edge := by
  let G := F \ {b,d}
  have gone {x} (hx : x ∈ G) : x ≠ b ∧ x ≠ d := by
    have := (mem_sdiff.mp hx).2
    simpa [not_or] using this
  have rest {x} (hx : x ∈ G) (xc : x ≠ c) : x = a ∨ x ∈ F \ {a,b,c,d} := by
    by_cases xa : x = a
    · exact Or.inl xa
    · refine Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,?_⟩)
      simp [xa,xc,(gone hx).1,(gone hx).2]
  have touch {x y} (hx : x ∈ G) (hy : y ∈ G) (exy : edge x y) : x = c ∨ y = c := by
    by_contra! h
    rcases rest hx h.1 with rfl | xout <;> rcases rest hy h.2 with rfl | yout
    · exact irr _ exy
    · exact quiet _ yout exy
    · exact quiet _ xout (sym exy)
    · exact outside _ xout _ yout exy
  have neighbor {x y} (hx : x ∈ G) (hy : y ∈ G) (ex : edge c x) (ey : edge c y) : x = y := by
    rcases degree c hc d hd x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 cd ex ey with h | h | h
    · exact ((gone hx).2 h.symm).elim
    · exact ((gone hy).2 h.symm).elim
    · exact h
  refine ⟨{b,d},insert_subset hb (singleton_subset_iff.mpr hd),?_,?_⟩
  · have := card_insert_le b ({d} : Finset α)
    simpa using this
  · intro x hx y hy ex u hu v hv eu
    rcases touch hx hy ex with rfl | rfl <;> rcases touch hu hv eu with rfl | rfl
    · exact Or.inl ⟨rfl,neighbor hy hv ex eu⟩
    · exact Or.inr ⟨rfl,neighbor hy hu ex (sym eu)⟩
    · exact Or.inr ⟨neighbor hx hv (sym ex) eu,rfl⟩
    · exact Or.inl ⟨neighbor hx hu (sym ex) (sym eu),rfl⟩

/-- Two deletions leave at most one edge in this bounded-matching graph. -/
theorem small_core {F : Finset α} {edge : α → α → Prop}
    (sym : ∀ ⦃a b⦄, edge a b → edge b a) (irr : ∀ a, ¬ edge a a) (degree : DegreeTwo F edge)
    (noThree : ¬ ThreeEdges F edge) (noTriangle : ¬ TriangleEdge F edge) :
    ∃ D ⊆ F, D.card ≤ 2 ∧ AtMostOneEdge (F \ D) edge := by
  classical
  by_cases two : TwoEdges F edge
  · obtain ⟨a,b,c,d,nd,sub,abEdge,cdEdge⟩ := two
    have ⟨ab,ac,ad,bc,bd,cd⟩ :
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      simpa [List.nodup_cons,List.mem_cons,not_or,and_assoc] using nd
    have ha := sub (show a ∈ ({a,b,c,d} : Finset α) by simp)
    have hb := sub (show b ∈ ({a,b,c,d} : Finset α) by simp)
    have hc := sub (show c ∈ ({a,b,c,d} : Finset α) by simp)
    have hd := sub (show d ∈ ({a,b,c,d} : Finset α) by simp)
    have outNe {x} (h : x ∈ F \ {a,b,c,d}) :
        x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
      simpa [not_or] using (mem_sdiff.mp h).2
    have outside : ∀ x ∈ F \ {a,b,c,d}, ∀ y ∈ F \ {a,b,c,d}, ¬ edge x y := by
      intro x hx y hy ex
      obtain ⟨xa,xb,xc,xd⟩ := outNe hx
      obtain ⟨ya,yb,yc,yd⟩ := outNe hy
      have xy : x ≠ y := by rintro rfl; exact irr x ex
      refine noThree ⟨a,b,c,d,x,y,?_,?_,abEdge,cdEdge,ex⟩
      · simp [List.nodup_cons,List.mem_cons,ab,ac,ad,bc,bd,cd,
          xa.symm,xb.symm,xc.symm,xd.symm,ya.symm,yb.symm,yc.symm,yd.symm,xy]
      · exact insert_subset ha (insert_subset hb (insert_subset hc (insert_subset hd
          (insert_subset (mem_sdiff.mp hx).1 (singleton_subset_iff.mpr (mem_sdiff.mp hy).1)))))
    by_cases quietA : ∀ x ∈ F \ {a,b,c,d}, ¬ edge a x
    · exact keep_quiet sym irr degree hb hc hd cdEdge outside quietA
    push Not at quietA
    obtain ⟨x,hx,ax⟩ := quietA
    have quietB : ∀ y ∈ F \ {a,b,c,d}, ¬ edge b y := by
      intro y hy by'
      obtain ⟨xa,xb,xc,xd⟩ := outNe hx
      obtain ⟨ya,yb,yc,yd⟩ := outNe hy
      by_cases xy : x = y
      · subst y
        refine noTriangle ⟨a,b,x,c,d,?_,?_,abEdge,ax,by',cdEdge⟩
        · simp [List.nodup_cons,List.mem_cons,ab,ac,ad,bc,bd,cd,xa.symm,xb.symm,xc,xd]
        · exact insert_subset ha (insert_subset hb (insert_subset (mem_sdiff.mp hx).1
            (insert_subset hc (singleton_subset_iff.mpr hd))))
      · refine noThree ⟨a,x,b,y,c,d,?_,?_,ax,by',cdEdge⟩
        · simp [List.nodup_cons,List.mem_cons,ab,ac,ad,bc,bd,cd,
            xa.symm,xb,xc,xd,ya.symm,yb.symm,yc,yd,xy]
        · exact insert_subset ha (insert_subset (mem_sdiff.mp hx).1 (insert_subset hb
            (insert_subset (mem_sdiff.mp hy).1 (insert_subset hc (singleton_subset_iff.mpr hd)))))
    have swap : ({b,a,c,d} : Finset α) = {a,b,c,d} := by
      ext z
      simp [or_left_comm]
    exact keep_quiet (a := b) (b := a) sym irr degree ha hc hd cdEdge
      (by rw [swap]; exact outside) (by rw [swap]; exact quietB)
  · by_cases any : ∃ a ∈ F, ∃ b ∈ F, edge a b
    · obtain ⟨a,ha,b,hb,eab⟩ := any
      have ab : a ≠ b := by rintro rfl; exact irr a eab
      let S : Finset α := {a,b}
      refine ⟨S,insert_subset ha (singleton_subset_iff.mpr hb),by simp [S,ab],?_⟩
      intro x hx y hy ex _ _ _ _ _
      obtain ⟨hxf,xa,xb⟩ : x ∈ F ∧ x ≠ a ∧ x ≠ b := by simpa [S,not_or] using hx
      obtain ⟨hyf,ya,yb⟩ : y ∈ F ∧ y ≠ a ∧ y ≠ b := by simpa [S,not_or] using hy
      have xy : x ≠ y := by rintro rfl; exact irr x ex
      apply (two ⟨a,b,x,y,?_,?_,eab,ex⟩).elim
      · simp [List.nodup_cons,List.mem_cons,ab,xa.symm,xb.symm,ya.symm,yb.symm,xy]
      · exact insert_subset ha (insert_subset hb (insert_subset hxf (singleton_subset_iff.mpr hyf)))
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      intro x hx y hy ex _ _ _ _ _
      exact (any ⟨x,(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).1,ex⟩).elim

end EFLFisherExtra
