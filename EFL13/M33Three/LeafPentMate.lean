module
public import EFL13.M33Three.LeafPentLabel
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

variable {x y p q : P} {U V : Line}

def field (x y : P) : Line := univ \ {x,y}
theorem inField : p ∈ field x y ↔ p ≠ x ∧ p ≠ y := by simp [field]
theorem fieldSize (ne : x ≠ y) : (field x y).card = 11 := by
  rw [field,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair ne]
theorem flipField (x y : P) : field x y = field y x := by rw [field,pair_comm]; rfl

def Free (Q : Family) (x y : P) := ∀ T ∈ tri Q, x ∈ T → y ∉ T

theorem Free.flip (e : Free Q x y) : Free Q y x := fun T m i j => e T m j i

theorem otherEnd (h : U.card = 3) (xx : x ∈ U) (pp : p ∈ U) (ne : p ≠ x) :
    ∃ q, q ≠ x ∧ q ≠ p ∧ U = {x,p,q} := by
  have pm : p ∈ U.erase x := mem_erase.mpr ⟨ne,pp⟩
  have c : ((U.erase x).erase p).card = 1 := by rw [card_erase_of_mem pm,card_erase_of_mem xx,h]
  obtain ⟨q,e⟩ := card_eq_one.mp c
  have j : q ∈ (U.erase x).erase p := by rw [e]; simp
  obtain ⟨qp,m⟩ := mem_erase.mp j
  refine ⟨q,(mem_erase.mp m).1,qp,?_⟩
  rw [← e,insert_erase pm,insert_erase xx]

structure Star (Q : Family) (x : P) (O : Line) (a : P → P) : Prop where
  inv : Function.Involutive a
  closed : ∀ p ∈ O, a p ∈ O
  fixed : ∀ p ∈ O, a p = p ↔ p ∉ support Q x
  arm : ∀ p ∈ O, a p ≠ p → ({x,p,a p} : Line) ∈ tri Q

theorem star (lin : Linear Q) (e : Free Q x y) : ∃ a, Star Q x (field x y) a := by
  have chooseMate (p : P) : ∃ q, (q = p ∧ ¬ (p ∈ field x y ∧ p ∈ support Q x)) ∨
      (p ∈ field x y ∧ q ∈ field x y ∧ q ≠ p ∧ ({x,p,q} : Line) ∈ tri Q) := by
    by_cases h : p ∈ field x y ∧ p ∈ support Q x
    · obtain ⟨T,m,j⟩ := mem_biUnion.mp h.2
      obtain ⟨t,i⟩ := mem_filter.mp m
      obtain ⟨q,n,d,rfl⟩ := otherEnd (mem_filter.mp t).2 i j (inField.mp h.1).1
      have qy : q ≠ y := by rintro rfl; exact e _ t i (by simp)
      exact ⟨q,.inr ⟨h.1,inField.mpr ⟨n,qy⟩,d,t⟩⟩
    exact ⟨p,.inl ⟨rfl,h⟩⟩
  choose a pick using chooseMate
  have back (p q : P) (m : p ∈ field x y) (n : q ∈ field x y) 
      (u : ({x,p,q} : Line) ∈ tri Q) : a p = q := by
    rcases pick p with ⟨_,bad⟩|⟨_,am,ap,t⟩
    · exact (bad ⟨m,mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨u,by simp⟩,by simp⟩⟩).elim
    have eq := Five.same lin (mem_filter.mp t).1 (mem_filter.mp u).1 (inField.mp m).1
      (by simp) (by simp) (by simp) (by simp)
    have w : a p ∈ ({x,p,q} : Line) := eq ▸ (by simp : a p ∈ ({x,p,a p} : Line))
    simpa [(inField.mp am).1,ap] using w
  refine ⟨a,?_,?_,?_,?_⟩
  · intro p
    rcases pick p with ⟨eq,_⟩|⟨m,n,_,t⟩
    · rw [eq,eq]
    exact back _ _ n m (by rwa [show ({x,a p,p} : Line) = {x,p,a p} by ext; simp; tauto])
  · intro p m
    rcases pick p with ⟨eq,_⟩|⟨_,n,_⟩
    · rwa [eq]
    exact n
  · intro p m
    rcases pick p with ⟨eq,f⟩|⟨_,_,ne,t⟩
    · exact iff_of_true eq (fun v => f ⟨m,v⟩)
    exact iff_of_false ne (fun np => np (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨t,by simp⟩,by simp⟩))
  exact fun p _ ne => ((pick p).resolve_left (fun h => ne h.1)).2.2.2

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
