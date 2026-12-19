module
public import EFL13.M33Three.RidgeTwo
public import EFL13.M33Three.TriFiveCore
@[expose] public section
namespace EFL13M33Three.TriFive
open EFL13Geometry EFL13Completion Outside NineSplit Finset

def Extension := ∀ {Q : Family}, Linear Q → count Q 3 = 13 → Covers Q →
    (∀ L ∈ Q, 2 ≤ L.card) → (∀ L ∈ Q, L.card ≤ 3) →
    ∀ {a b c : Fin 13}, a ≠ b → a ≠ c → b ≠ c →
    ∀ {T : Line}, T = {a,b,c} → T ∈ tri Q → degree Q a = 5 →
    degree Q b + degree Q c = 6 → 3 ≤ degree Q b → 2 ≤ degree Q c →
    ∀ g : Line → Fin 13, (∀ L ∈ core Q T, (g L).val < 9) → Proper (core Q T) g → Colorable Q

theorem finish13 {layer : Seven.Layer} (nf : NF 4 4 layer) (cat : ∀ s ∈ layer, Catalogue8 s)
    (ext : Extension) {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (cov : Covers Q) : Colorable Q := by
  apply Tri344.suffice lin t sz cap cov
  rintro ⟨_,_,_,T,h,c,b,a,cb,ca,ba,e,types,_,_⟩
  rw [Tri344.exact_two] at types
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at types
  have eq : T = {a,b,c} := by rw [e,pair_comm b a,insert_comm c a,pair_comm c b]
  have da : degree Q a = 5 := by omega
  have sm : degree Q b + degree Q c = 6 := by omega
  have db : 3 ≤ degree Q b := by omega
  have dc : 2 ≤ degree Q c := by omega
  obtain ⟨g,low,ok⟩ := coreFive nf cat lin t sz cap ba.symm ca.symm cb.symm eq h da sm db dc
  exact ext lin t cov sz cap ba.symm ca.symm cb.symm eq h da sm db dc g low ok
end EFL13M33Three.TriFive
