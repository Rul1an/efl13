module
public import EFL13.M33Three.ReciprocalStar
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
abbrev Shape60 := ℕ × ℕ × ℕ × ℕ
def allowed60 : ℕ → List Shape60
  | 14 => [(6, 4, 2, 4), (5, 5, 2, 4), (6, 5, 2, 3), (6, 6, 2, 2), (4, 3, 3, 6), (5, 3, 3, 5), (6, 3, 3, 4), (4, 4, 3, 5), (5, 4, 3, 4), (6, 4, 3, 3), (5, 5, 3, 3), (6, 5, 3, 2), (6, 6, 3, 1), (4, 4, 4, 4), (5, 4, 4, 3), (6, 4, 4, 2), (5, 5, 4, 2), (6, 5, 4, 1), (6, 6, 4, 0), (5, 5, 5, 1), (6, 5, 5, 0)]
  | 15 => [(6, 5, 2, 4), (6, 6, 2, 3), (5, 3, 3, 6), (6, 3, 3, 5), (4, 4, 3, 6), (5, 4, 3, 5), (6, 4, 3, 4), (5, 5, 3, 4), (6, 5, 3, 3), (6, 6, 3, 2), (4, 4, 4, 5), (5, 4, 4, 4), (6, 4, 4, 3), (5, 5, 4, 3), (6, 5, 4, 2), (6, 6, 4, 1), (5, 5, 5, 2), (6, 5, 5, 1), (6, 6, 5, 0)]
  | 16 => [(5, 4, 3, 6), (6, 4, 3, 5), (5, 5, 3, 5), (6, 5, 3, 4), (6, 6, 3, 3), (4, 4, 4, 6), (5, 4, 4, 5), (6, 4, 4, 4), (5, 5, 4, 4), (6, 5, 4, 3), (6, 6, 4, 2), (5, 5, 5, 3), (6, 5, 5, 2), (6, 6, 5, 1), (6, 6, 6, 0)]
  | 17 => [(6, 4, 3, 6), (5, 5, 3, 6), (6, 5, 3, 5), (6, 6, 3, 4), (4, 4, 4, 7), (5, 4, 4, 6), (6, 4, 4, 5), (5, 5, 4, 5), (6, 5, 4, 4), (6, 6, 4, 3), (5, 5, 5, 4), (6, 5, 5, 3), (6, 6, 5, 2), (6, 6, 6, 1)]
  | 18 => [(6, 5, 3, 6), (6, 6, 3, 5), (5, 4, 4, 7), (6, 4, 4, 6), (5, 5, 4, 6), (6, 5, 4, 5), (6, 6, 4, 4), (5, 5, 5, 5), (6, 5, 5, 4), (6, 6, 5, 3), (6, 6, 6, 2)]
  | 19 => [(6, 6, 3, 6), (6, 4, 4, 7), (5, 5, 4, 7), (6, 5, 4, 6), (6, 6, 4, 5), (5, 5, 5, 6), (6, 5, 5, 5), (6, 6, 5, 4), (6, 6, 6, 3)]
  | 20 => [(5, 5, 4, 8), (6, 5, 4, 7), (6, 6, 4, 6), (5, 5, 5, 7), (6, 5, 5, 6), (6, 6, 5, 5), (6, 6, 6, 4)]
  | _ => []

set_option synthInstance.maxSize 4096 in
theorem test60 :
    ∀ a b c : Fin 7, 1 ≤ c.val → c.val ≤ b.val → b.val ≤ a.val →
    ∀ n : Fin 7, (14+n.val) * (60/a.val+60/b.val+60/c.val) ≤ 780 →
      a.val+b.val+c.val ≤ 14+n.val+2 →
      (a.val,b.val,c.val,14+n.val+2-(a.val+b.val+c.val)) ∈ allowed60 (14+n.val) := by
  decide +kernel

theorem Centre60.classified {Q : Family} {T : Line} {a b c : Fin 13}
    (h : Centre60 Q T a b c) (lo : 14 ≤ count Q 3) (hi : count Q 3 ≤ 20) :
    (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ allowed60 (count Q 3) := by
  obtain ⟨cb,ba⟩ := h.sorted
  have cap := h.cap
  have eq := h.tally
  let i : Fin 7 := ⟨count Q 3 - 14,by omega⟩
  have e : 14 + i.val = count Q 3 := by change 14 + (count Q 3 - 14) = count Q 3; omega
  have key := test60 ⟨degree Q a,by omega⟩ ⟨degree Q b,by omega⟩ ⟨degree Q c,by omega⟩
    h.positive cb ba i
  simp only [e] at key
  simpa only [show count Q 3 + 2 - (degree Q a+degree Q b+degree Q c) =
    (away Q T).card by omega] using key h.weight (by omega)

theorem Centre60.twenty {Q : Family} {T : Line} {a b c : Fin 13}
    (h : Centre60 Q T a b c) (t : count Q 3 = 20) :
    5 ≤ degree Q b ∧ 4 ≤ degree Q c ∧ 4 ≤ (away Q T).card ∧ (away Q T).card ≤ 8 := by
  have m := h.classified (by omega) (by omega)
  rw [t] at m
  simp only [allowed60,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  omega
end EFL13M33Three.Outside
