module
public import EFL13.M33Three.QuadNineDuoSlots
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
structure Lists where
  G : Fin 4 → Line
  C : Fin 4 → Point → Finset (Fin 13)
  sizes : ∀ i, (G i).card = if i < 2 then 1 else 3
  room : ∀ i, ∀ x ∈ G i, budget i ≤ (C i x).card

namespace Lists
variable (B : Lists)
def solved : Prop := ∃ f : Fin 4 → Point → Fin 13,
  (∀ i, ∀ x ∈ B.G i, f i x ∈ B.C i x) ∧
  (∀ i, Set.InjOn (f i) (↑(B.G i) : Set Point)) ∧
  ∀ x i j, x ∈ B.G i → x ∈ B.G j → f i x = f j x → i = j

theorem single {i : Fin 4} (h : i < 2) {x y : Point} (m : x ∈ B.G i) (n : y ∈ B.G i) :
    x = y := card_le_one.mp (show (B.G i).card ≤ 1 by rw [B.sizes,ite_eq_left h]) x m y n

theorem different {u v : Point} (gu : u ∈ B.G 0) (gv : v ∈ B.G 1) (ne : u ≠ v) :
    B.solved := by
  classical
  obtain ⟨g,g2,g3,hu,hv⟩ := slots (B.G 2) (B.G 3)
    (by rw [B.sizes];decide) (by rw [B.sizes];decide) u v ne
  have inj (i) : Set.InjOn g (↑(B.G i) : Set Point) := by
    by_cases q : i < 2
    · exact fun _ a _ b _ => B.single q a b
    rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
    · exact g2
    exact g3
  have recover (i) (t : Fin 3) : ∃ x ∈ B.G i, ∀ y ∈ B.G i, g y = t → y = x := by
    by_cases h : ∃ x ∈ B.G i, g x = t
    · obtain ⟨x,m,e⟩ := h
      exact ⟨x,m,fun _ n l => inj i n m (l.trans e.symm)⟩
    obtain ⟨x,m⟩ := card_pos.mp (show 0 < (B.G i).card by rw [B.sizes];split <;> decide)
    exact ⟨x,m,fun y n l => (h ⟨y,n,l⟩).elim⟩
  choose p hp bp using recover
  obtain ⟨c,ok,diff⟩ := paint (fun e => B.C e.1 (p e.1 e.2))
    (fun e _ => B.room _ _ (hp _ _))
  have leaf (i) (x) (m : x ∈ B.G i) :
      ∃ z ∈ B.C i x, z ≠ c (3,g x) := by
    have bd := B.room _ _ m
    unfold budget at bd
    obtain ⟨z,h⟩ := card_pos.mp (show 0 < ((B.C i x).erase (c (3,g x))).card by
      have := pred_card_le_card_erase (s := B.C i x) (a := c (3,g x))
      split at bd <;> omega)
    exact ⟨z,(mem_erase.mp h).2,(mem_erase.mp h).1⟩
  choose! w hw dw using leaf
  let f (i) (x) := if (i,g x) ∈ board then c (i,g x) else w i x
  have long (i) (x) (m : x ∈ B.G i) (out : (i,g x) ∉ board) : i < 2 ∧ x ∉ B.G 2 := by
    have z : i < 2 := (by decide +kernel : ∀ i j, (i,j) ∉ board → i < 2) i (g x) out
    refine ⟨z,fun a => out ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · have eq := B.single (by decide) m gu
      subst x
      rw [hu a]; decide
    have eq := B.single (by decide) m gv
    subst x
    rw [hv a]; decide
  have sep (i j) (x) (m : x ∈ B.G i) (n : x ∈ B.G j) (out : (i,g x) ∉ board)
      (e : f i x = f j x) : i = j := by
    obtain ⟨z,y⟩ := long i x m out
    have d : j ≠ 2 := fun q => y (q ▸ n)
    by_cases t : j = 3
    · subst j
      have yes : ((3,g x) : Index) ∈ board := (by decide : ∀ b, ((3,b) : Index) ∈ board) _
      simp only [f,ite_eq_left yes,ite_eq_right out] at e
      exact (dw i x m e).elim
    by_contra v0
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ne ((B.single (by decide) gu m).trans (B.single (by decide) n gv))
    exact ne ((B.single (by decide) gu n).trans (B.single (by decide) m gv))
  refine ⟨f,?_,?_,?_⟩
  · intro i x m
    by_cases a : (i,g x) ∈ board
    · have y : c (i,g x) ∈ B.C i (p i (g x)) := ok _ a
      rw [← bp i (g x) x m rfl] at y
      simpa only [f,ite_eq_left a] using y
    simpa only [f,ite_eq_right a] using hw _ _ m
  · intro i x m y n eq
    by_cases a : (i,g x) ∈ board
    · by_cases b : (i,g y) ∈ board
      · simp only [f,ite_eq_left a,ite_eq_left b] at eq
        by_contra v0
        exact diff _ a _ b (fun e => v0 (inj i m n (congrArg Prod.snd e))) (.inl rfl) eq
      exact B.single (long i y n b).1 m n
    exact B.single (long i x m a).1 m n
  intro x i j m n eq
  by_cases a : (i,g x) ∈ board
  · by_cases b : (j,g x) ∈ board
    · simp only [f,ite_eq_left a,ite_eq_left b] at eq
      by_contra v0
      exact diff _ a _ b (fun e => v0 (congrArg Prod.fst e)) (.inr rfl) eq
    exact (sep j i x n m b eq.symm).symm
  exact sep i j x m n a eq
end Lists
end EFL13M33Three.QuadNine.Duo
