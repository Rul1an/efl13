module
public import EFL13.M33Three.QuadNineCheck6
public import EFL13.M33Three.FiveRup
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Pack6
open Fork7
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
open EFL13M33Three.FiveRup
abbrev Link := ℕ × ℕ
abbrev Rule := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
variable {R : Fin 4 → Family} {V : ℕ → Link}

def joins (p : Link) (a b : ℕ) := (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
theorem flipJoin {a b : ℕ} {p : Link} (h : joins p a b = true) :
    sameRow R p ↔ sameRow R (a,b) := by
  obtain ⟨x,y⟩ := p
  simp only [joins,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Iff.rfl
  · constructor <;> rintro ⟨i,u,v⟩ <;> exact ⟨i,v,u⟩

theorem trans {a b c : ℕ} (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (p : sameRow R (a,b)) (q : sameRow R (a,c)) : sameRow R (b,c) := by
  obtain ⟨i,ia,ib⟩ := p
  obtain ⟨j,ja,jc⟩ := q
  obtain ⟨x,hx,eq⟩ := mem_image.mp ia
  obtain ⟨y,hy,ey⟩ := mem_image.mp ja
  have ij : i = j := by
    by_contra ne
    have e : y = x := mask_injective (ey.trans eq.symm)
    exact disjoint_left.mp (dis i j ne) hx (e ▸ hy)
  subst j
  exact ⟨i,ib,jc⟩

def good (V : ℕ → Link) : Rule → Bool
  | (i,j,k,a,b,c) => joins (V i) a b && joins (V j) a c &&
       (goodFork (a,b,c) || joins (V k) b c)
def wire : Rule → Clause
  | (i,j,k,a,b,c) => (if goodFork (a,b,c) then 0 else 2^k, 2^i ||| 2^j)
def hits : List ℕ → ℕ
  | [] => 0
  | i::ps => 2^i ||| hits ps
def positive (ps : List ℕ) : Clause := (hits ps,0)
theorem marked {i : ℕ} {ps : List ℕ} (m : i ∈ ps) : (hits ps).testBit i = true := by
  induction ps with
  | nil => simp at m
  | cons j ps ih =>
    rw [hits,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp m with rfl|e
    · exact .inl (by simp)
    exact .inr (ih e)
noncomputable def model (R : Fin 4 → Family) (V : ℕ → Link) : Model :=
  by classical exact fun i => decide (sameRow R (V i))
theorem ruleHolds (rows : ∀ i, Row firstNine (R i))
    (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j)) {t : Rule}
    (ok : good V t = true) : holds (model R V) (wire t) := by
  classical
  obtain ⟨i,j,k,a,b,c⟩ := t
  simp only [good,Bool.and_eq_true,Bool.or_eq_true] at ok
  by_cases p : sameRow R (V i)
  · by_cases q : sameRow R (V j)
    · have h := (flipJoin ok.1.1).mp p
      have g := (flipJoin ok.1.2).mp q
      have no : goodFork (a,b,c) ≠ true := fun r => atMostOne rows dis r ⟨h,g⟩
      have f := (flipJoin (ok.2.resolve_left no)).mpr (trans dis h g)
      exact .inl ⟨k,by simp [wire,no],by simp [model,f]⟩
    exact .inr ⟨j,by simp [wire,Nat.testBit_or,Nat.testBit_two_pow],by simp [model,q]⟩
  exact .inr ⟨i,by simp [wire,Nat.testBit_or,Nat.testBit_two_pow],by simp [model,p]⟩

theorem coversFrom {ps : List (List ℕ)} {rules : List Rule}
    (ok : rules.all (good V) = true)
    (unsat : ∀ v : Model, (∀ c ∈ ps.map positive ++ rules.map wire, holds v c) → False) :
    Covers (ps.map (List.map V)) := by
  classical
  intro R rows dis
  by_contra none
  apply unsat (model R V)
  intro c hc
  rcases List.mem_append.mp hc with p|r
  · obtain ⟨js,m,rfl⟩ := List.mem_map.mp p
    have bad : ∃ e ∈ js.map V, sameRow R e := by
      by_contra h
      exact none ⟨_,List.mem_map_of_mem m,fun e a b => h ⟨e,a,b⟩⟩
    obtain ⟨e,g,h⟩ := bad
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp g
    exact .inl ⟨_,marked t,by simp [model,h]⟩
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp r
  exact ruleHolds rows dis (List.all_eq_true.mp ok _ m)
end Pack6
end EFL13M33Three.QuadNine
