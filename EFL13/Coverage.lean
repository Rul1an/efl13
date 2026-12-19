module
public import Std
@[expose] public section

/-! Arithmetic part of the proof for thirteen points. The indices are the numbers of
triples, four-point lines and five-point lines. The constructors denote coverage
obligations. They do not assert that a family is colourable. -/

namespace EFL13Arithmetic

inductive ShortRoute : Nat → Nat → Nat → Prop where
  | twoFives (t q f) (h : 2 ≤ f) : ShortRoute t q f
  | fourQuads (t q f) (h : 4 ≤ q) : ShortRoute t q f
  | fiveTwoQuads (t q) (h : 2 ≤ q) : ShortRoute t q 1
  | triplesInterval (t) (lo : 12 ≤ t) (hi : t ≤ 20) : ShortRoute t 0 0
  | triples21 : ShortRoute 21 0 0
  | triples22 : ShortRoute 22 0 0
  | oneQuadInterval (t) (lo : 10 ≤ t) (hi : t ≤ 17) : ShortRoute t 1 0
  | oneQuad18 : ShortRoute 18 1 0
  | oneQuad19 : ShortRoute 19 1 0
  | oneQuad20 : ShortRoute 20 1 0
  | twoQuadsInterval (t) (hi : t ≤ 16) : ShortRoute t 2 0
  | twoQuads17 : ShortRoute 17 2 0
  | threeQuadsInterval (t) (hi : t ≤ 13) : ShortRoute t 3 0
  | threeQuads14 : ShortRoute 14 3 0
  | threeQuads15 : ShortRoute 15 3 0
  | fiveInterval (t) (hi : t ≤ 16) : ShortRoute t 0 1
  | five17 : ShortRoute 17 0 1
  | five18 : ShortRoute 18 0 1
  | fiveQuadInterval (t) (hi : t ≤ 14) : ShortRoute t 1 1
  | fiveQuad15 : ShortRoute 15 1 1

theorem shortRoutes (t q f : Nat)
    (lo : 24 ≤ 2*t+5*q+9*f) (hi : 2*t+5*q+9*f ≤ 45) : ShortRoute t q f := by
  by_cases manyFives : 2 ≤ f
  · exact .twoFives _ _ _ manyFives
  by_cases manyQuads : 4 ≤ q
  · exact .fourQuads _ _ _ manyQuads
  have fCases : f = 0 ∨ f = 1 := by omega
  rcases fCases with rfl | rfl
  · have qCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases qCases with rfl | rfl | rfl | rfl
    · by_cases ht : t ≤ 20
      · exact .triplesInterval t (by omega) ht
      · have cases : t = 21 ∨ t = 22 := by omega
        rcases cases with rfl | rfl
        · exact .triples21
        · exact .triples22
    · by_cases ht : t ≤ 17
      · exact .oneQuadInterval t (by omega) ht
      · have cases : t = 18 ∨ t = 19 ∨ t = 20 := by omega
        rcases cases with rfl | rfl | rfl
        · exact .oneQuad18
        · exact .oneQuad19
        · exact .oneQuad20
    · by_cases ht : t ≤ 16
      · exact .twoQuadsInterval t ht
      · have ht' : t = 17 := by omega
        subst t
        exact .twoQuads17
    · by_cases ht : t ≤ 13
      · exact .threeQuadsInterval t ht
      · have cases : t = 14 ∨ t = 15 := by omega
        rcases cases with rfl | rfl
        · exact .threeQuads14
        · exact .threeQuads15
  · by_cases h : 2 ≤ q
    · exact .fiveTwoQuads _ _ h
    · have qCases : q = 0 ∨ q = 1 := by omega
      rcases qCases with rfl | rfl
      · by_cases ht : t ≤ 16
        · exact .fiveInterval t ht
        · have cases : t = 17 ∨ t = 18 := by omega
          rcases cases with rfl | rfl
          · exact .five17
          · exact .five18
      · by_cases ht : t ≤ 14
        · exact .fiveQuadInterval t ht
        · have ht' : t = 15 := by omega
          subst t
          exact .fiveQuad15

/-- Every arithmetic profile in the middle interval either has a line of size six
through twelve or falls in one of the short-line proof families. A thirteen-point
line is arithmetically excluded by the lower bound on the number of lines. -/
theorem middleRoutesOfDeficit (m a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat)
    (deficit : 2*a3+5*a4+9*a5+14*a6+20*a7+27*a8+35*a9+44*a10+
      54*a11+65*a12+77*a13+m = 78)
    (lo : 33 ≤ m) (hi : m ≤ 54) :
    a13 = 0 ∧ (0 < a6+a7+a8+a9+a10+a11+a12 ∨
      (a6+a7+a8+a9+a10+a11+a12 = 0 ∧ ShortRoute a3 a4 a5)) := by
  have no13 : a13 = 0 := by omega
  refine ⟨no13, ?_⟩
  by_cases h : 0 < a6+a7+a8+a9+a10+a11+a12
  · exact Or.inl h
  · exact Or.inr ⟨by omega, shortRoutes _ _ _ (by omega) (by omega)⟩

theorem middleRoutes (m a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat)
    (lines : a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13 = m)
    (pairs : a2+3*a3+6*a4+10*a5+15*a6+21*a7+28*a8+36*a9+45*a10+
      55*a11+66*a12+78*a13 = 78)
    (lo : 33 ≤ m) (hi : m ≤ 54) :
    a13 = 0 ∧ (0 < a6+a7+a8+a9+a10+a11+a12 ∨
      (a6+a7+a8+a9+a10+a11+a12 = 0 ∧ ShortRoute a3 a4 a5)) := by
  exact middleRoutesOfDeficit m a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 (by omega) lo hi

/-- A profile at m=32 just outside this classification. Realizability is not asserted. -/
example : 9+23 = 32 ∧ 9+3*23 = 78 ∧ ¬ ShortRoute 23 0 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h <;> omega

/-- At the other endpoint, m=55 would introduce a one-quad case with nine triples. -/
example : 45+9+1 = 55 ∧ 45+3*9+6 = 78 ∧ ¬ ShortRoute 9 1 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h <;> omega


end EFL13Arithmetic
