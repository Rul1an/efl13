module
public import EFL13.ThreeColours
@[expose] public section

namespace EFLThree.Catalog
structure Key where
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  k5 : ℕ
  k6 : ℕ
  k7 : ℕ
  deriving DecidableEq

def key (A B C : Line) : Key :=
  let s := signature A B C
  ⟨s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7⟩

def wanted (ab ac bc abc : ℕ) : List Key :=
  (List.range 14).flatMap fun u =>
    (List.range 14).flatMap fun v =>
      (List.range 14).filterMap fun w =>
        if u+v+w+ab+ac+bc+abc ≤ 13 ∧ 3 ≤ u+ab+ac+abc ∧ 3 ≤ v+ab+bc+abc ∧ 3 ≤ w+ac+bc+abc
        then some ⟨13-(u+v+w+ab+ac+bc+abc),u,v,ab,w,ac,bc,abc⟩ else none

def allWanted := wanted 0 0 0 0 ++ wanted 1 0 0 0 ++ wanted 0 1 0 0 ++ wanted 1 1 0 0 ++
  wanted 0 0 1 0 ++ wanted 1 0 1 0 ++ wanted 0 1 1 0 ++ wanted 1 1 1 0 ++ wanted 0 0 0 1

structure Model where
  A : Line
  B : Line
  C : Line
  third : Fin 13
  deriving DecidableEq

def Model.key (m : Model) : Key := Catalog.key m.A m.B m.C
def Model.good (m : Model) : Prop := ValidCentres m.A m.B m.C 0 1 m.third
instance (m : Model) : Decidable m.good := inferInstanceAs (Decidable (ValidCentres ..))
def Realized (k : Key) := ∃ m : Model, m.key = k ∧ m.good

theorem realized_of_table (rows : List Model) (keys : List Key)
    (covers : rows.map Model.key = keys) (good : ∀ m ∈ rows, m.good) :
    ∀ k ∈ keys, Realized k := by
  intro k hk
  rw [← covers] at hk
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp hk
  exact ⟨m,eq,good m hm⟩

end EFLThree.Catalog
