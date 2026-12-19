module
public import EFL13.M20.Leeg15
@[expose] public section

/-!
# De 28 vertegenwoordigers van type (1,5) en transport

`reps` zijn de 28 isomorfieklassen van skeletten met één vijf en vijf quads (bitmaskers, punt i =
bit i), uit `../normaalvorm` (pynauty; gelijk aan de tabel f = 1 van `claude-skeletdekking`).
Klassen met een Lemma A-certificaat: [0, 1, 3, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25];
zonder: [2, 4, 10, 11, 13, 22, 23, 26, 27] (de negen). Het tweekantenargument geldt voor alle 28.
-/

namespace EFLLeeg15
open Finset

def reps : List (List Nat) := [
  [31, 480, 3616, 4673, 5250, 6404],
  [31, 225, 3840, 4386, 4676, 5256],
  [31, 225, 1824, 6401, 2626, 5250],
  [31, 225, 1824, 6401, 2626, 5188],
  [31, 225, 1824, 6401, 2626, 4740],
  [31, 225, 1824, 6401, 2626, 5252],
  [31, 225, 1824, 6178, 2372, 4680],
  [31, 225, 1824, 6178, 2372, 4488],
  [31, 225, 1824, 6178, 2372, 4744],
  [31, 225, 1824, 2370, 4676, 3208],
  [31, 225, 1824, 2370, 4740, 7176],
  [31, 225, 1794, 6401, 2596, 5188],
  [31, 225, 1794, 6401, 2596, 5160],
  [31, 225, 1794, 6401, 2596, 4680],
  [31, 225, 1794, 6401, 2596, 3144],
  [31, 225, 1794, 6401, 2596, 5192],
  [31, 225, 1794, 2340, 4676, 5160],
  [31, 225, 1794, 2340, 4676, 6280],
  [31, 225, 1794, 2340, 4648, 4432],
  [31, 225, 1794, 2340, 4648, 3152],
  [31, 225, 1794, 2340, 4648, 6224],
  [31, 225, 1794, 2340, 4648, 7184],
  [31, 225, 1794, 2340, 2632, 3216],
  [31, 225, 1794, 2340, 2632, 5264],
  [31, 225, 802, 3329, 5186, 6180],
  [31, 225, 802, 3329, 5156, 4424],
  [31, 225, 802, 3329, 1604, 2696],
  [31, 225, 802, 3108, 1352, 2640]]

private def residual28 (K : List Nat) : List (Nat × Nat) :=
  (List.range 13).flatMap fun a =>
    (((List.range 13).filter fun b => decide (a < b) && Rb K a b).map fun b => (a,b))

private def quick28 (K : List Nat) : Bool :=
  let es := residual28 K
  es.all fun e => es.all fun f =>
    (e.1 == f.1 && e.2 == f.2) || caseFails K e.1 e.2 f.1 f.2

private theorem quick28_sound {K : List Nat} (h : quick28 K = true) : obstr K = true := by
  have pairmem : ∀ a ∈ List.range 13, ∀ b ∈ List.range 13,
      Rb K a b = true → decide (a < b) = true → (a,b) ∈ residual28 K := by
    intro a ha b hb r s
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr
      ⟨b, List.mem_filter.mpr ⟨hb, by rw [s,r]; rfl⟩, rfl⟩⟩
  simp only [quick28, List.all_eq_true] at h
  simp only [obstr, List.all_eq_true]
  intro a ha b hb c hc d hd
  rw [Bool.or_eq_true]
  by_cases good : (Rb K a b && Rb K c d && decide (a < b) && decide (c < d) && !(a == c && b == d)) = true
  · simp only [Bool.and_eq_true] at good
    obtain ⟨⟨⟨⟨r,s⟩,u⟩,v⟩,diff⟩ := good
    have hh := h _ (pairmem a ha b hb r u) _ (pairmem c hc d hd s v)
    simp only [Bool.or_eq_true] at hh
    exact Or.inr (hh.resolve_left (by simp at diff ⊢; grind))
  · left
    simp at good ⊢; grind

private def quickCheck28 (K : List Nat) : Bool :=
  quick28 K && K.all (fun m => decide ((ofMask m).card = popc m)) && decide ((K.map ofMask).Nodup)

private theorem fastReps28 (h : reps.all quickCheck28 = true) :
    reps.all (fun K => obstr K &&
    K.all (fun m => decide ((ofMask m).card = popc m)) && decide ((K.map ofMask).Nodup)) = true := by
  simp only [List.all_eq_true, quickCheck28, Bool.and_eq_true] at h ⊢
  intro k hk
  obtain ⟨⟨ho,hm⟩,hn⟩ := h k hk
  exact ⟨⟨quick28_sound ho,hm⟩,hn⟩
private theorem join28 {a b : List (List Nat)} (l : a.all quickCheck28 = true) (r : b.all quickCheck28 = true) :
    (a ++ b).all quickCheck28 = true := by rw [List.all_append, l, r]; rfl
set_option maxHeartbeats 0 in
private theorem reps28_0 : ([[31, 480, 3616, 4673, 5250, 6404]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_1 : ([[31, 225, 3840, 4386, 4676, 5256]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_2 : ([[31, 225, 1824, 6401, 2626, 5250]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_3 : ([[31, 225, 1824, 6401, 2626, 5188]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_4 : ([[31, 225, 1824, 6401, 2626, 4740]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_5 : ([[31, 225, 1824, 6401, 2626, 5252]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_6 : ([[31, 225, 1824, 6178, 2372, 4680]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_7 : ([[31, 225, 1824, 6178, 2372, 4488]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_8 : ([[31, 225, 1824, 6178, 2372, 4744]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_9 : ([[31, 225, 1824, 2370, 4676, 3208]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_10 : ([[31, 225, 1824, 2370, 4740, 7176]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_11 : ([[31, 225, 1794, 6401, 2596, 5188]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_12 : ([[31, 225, 1794, 6401, 2596, 5160]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_13 : ([[31, 225, 1794, 6401, 2596, 4680]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_14 : ([[31, 225, 1794, 6401, 2596, 3144]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_15 : ([[31, 225, 1794, 6401, 2596, 5192]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_16 : ([[31, 225, 1794, 2340, 4676, 5160]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_17 : ([[31, 225, 1794, 2340, 4676, 6280]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_18 : ([[31, 225, 1794, 2340, 4648, 4432]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_19 : ([[31, 225, 1794, 2340, 4648, 3152]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_20 : ([[31, 225, 1794, 2340, 4648, 6224]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_21 : ([[31, 225, 1794, 2340, 4648, 7184]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_22 : ([[31, 225, 1794, 2340, 2632, 3216]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_23 : ([[31, 225, 1794, 2340, 2632, 5264]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_24 : ([[31, 225, 802, 3329, 5186, 6180]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_25 : ([[31, 225, 802, 3329, 5156, 4424]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_26 : ([[31, 225, 802, 3329, 1604, 2696]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reps28_27 : ([[31, 225, 802, 3108, 1352, 2640]] : List (List Nat)).all quickCheck28 = true := by decide +kernel
set_option maxHeartbeats 0 in
/-- Voor elke vertegenwoordiger: de tweekantentoets slaagt, de maskers hebben de juiste
kardinaliteit, en er zijn geen dubbele lijnen. Nagegaan door de kernel. -/
theorem reps_ok : reps.all (fun K => obstr K &&
    K.all (fun m => decide ((ofMask m).card = popc m)) && decide ((K.map ofMask).Nodup)) = true :=
  fastReps28 (join28 (join28 (join28 (join28 reps28_0 (join28 reps28_1 reps28_2)) (join28 (join28 reps28_3 reps28_4) (join28 reps28_5 reps28_6))) (join28 (join28 reps28_7 (join28 reps28_8 reps28_9)) (join28 (join28 reps28_10 reps28_11) (join28 reps28_12 reps28_13)))) (join28 (join28 (join28 reps28_14 (join28 reps28_15 reps28_16)) (join28 (join28 reps28_17 reps28_18) (join28 reps28_19 reps28_20))) (join28 (join28 reps28_21 (join28 reps28_22 reps28_23)) (join28 (join28 reps28_24 reps28_25) (join28 reps28_26 reps28_27)))))

/-! ## Transport onder een puntpermutatie -/

/-- Een puntpermutatie werkt op lijnen. -/
def lineEmb (σ : Equiv.Perm P) : Line ↪ Line :=
  ⟨fun L => L.map σ.toEmbedding, map_injective σ.toEmbedding⟩

@[simp] theorem lineEmb_apply (σ : Equiv.Perm P) (L : Line) :
    lineEmb σ L = L.map σ.toEmbedding := rfl

theorem card_lineEmb (σ : Equiv.Perm P) (L : Line) : (lineEmb σ L).card = L.card := card_map _

theorem lineEmb_symm (σ : Equiv.Perm P) (L : Line) : lineEmb σ.symm (lineEmb σ L) = L := by
  ext x; simp [mem_map_equiv]

theorem filter_map_lineEmb (σ : Equiv.Perm P) (Q : Finset Line) (p : Nat → Prop) [DecidablePred p] :
    (Q.map (lineEmb σ)).filter (fun L => p L.card) = (Q.filter (fun L => p L.card)).map (lineEmb σ) := by
  rw [filter_map]
  congr 1
  exact filter_congr (fun L _ => by simp only [Function.comp, card_lineEmb])

theorem ruimte_map (σ : Equiv.Perm P) {Q : Finset Line} (h : Ruimte Q) : Ruimte (Q.map (lineEmb σ)) where
  size := by
    intro L hL
    obtain ⟨M, hM, rfl⟩ := mem_map.mp hL
    rw [card_lineEmb]; exact h.size M hM
  linear := by
    intro L hL M hM hne
    obtain ⟨L', hL', rfl⟩ := mem_map.mp hL
    obtain ⟨M', hM', rfl⟩ := mem_map.mp hM
    have hne' : L' ≠ M' := fun e => hne (by rw [e])
    rw [lineEmb_apply, lineEmb_apply, ← map_inter, card_map]
    exact h.linear L' hL' M' hM' hne'
  cover := by
    intro x y hxy
    obtain ⟨L, hL, hx, hy⟩ := h.cover (σ.symm x) (σ.symm y) (fun e => hxy (σ.symm.injective e))
    exact ⟨lineEmb σ L, mem_map_of_mem _ hL, by simp [mem_map_equiv, hx], by simp [mem_map_equiv, hy]⟩
  twee := by
    rw [filter_map_lineEmb σ Q (fun n => n = 2), card_map]; exact h.twee

theorem map_lineEmb_symm (σ : Equiv.Perm P) (S : Finset Line) :
    (S.map (lineEmb σ)).map (lineEmb σ.symm) = S := by
  rw [map_map]
  conv_rhs => rw [← map_refl (s := S)]
  congr 1
  ext L : 1
  exact lineEmb_symm σ L

/-- Een ruimte waarvan het skelet het beeld is van een vertegenwoordiger onder een puntpermutatie,
met lijnen van hoogstens vijf punten en precies twee paarlijnen, bestaat niet. -/
theorem geen_ruimte_rep {Q : Finset Line} (h : Ruimte Q) (le5 : ∀ L ∈ Q, L.card ≤ 5)
    (σ : Equiv.Perm P) {K : List Nat} (hK : K ∈ reps)
    (hsk : Q.filter (fun L => 4 ≤ L.card) = (sk K).map (lineEmb σ)) : False := by
  have hok := List.all_eq_true.mp reps_ok K hK
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hob, hpop⟩, hnd⟩ := hok
  refine geen_ruimte (Q := Q.map (lineEmb σ.symm)) K hob hpop hnd (ruimte_map σ.symm h) ?_ ?_
  · intro L hL
    obtain ⟨M, hM, rfl⟩ := mem_map.mp hL
    rw [card_lineEmb]; exact le5 M hM
  · rw [filter_map_lineEmb σ.symm Q (fun n => 4 ≤ n), hsk, map_lineEmb_symm]

/-! ## Het profiel -/

/-- Skelettype (1,5): lineair, alle lijnen vier of vijf punten, één vijf en vijf quads. -/
def Skelet15 (S : Finset Line) : Prop :=
  (∀ L ∈ S, L.card = 4 ∨ L.card = 5) ∧ (∀ L ∈ S, ∀ M ∈ S, L ≠ M → (L ∩ M).card ≤ 1) ∧
    (S.filter (fun L => L.card = 5)).card = 1 ∧ (S.filter (fun L => L.card = 4)).card = 5

/-- De normaalvormuitspraak: elk skelet van type (1,5) is een puntpermutatie van een van de 28
vertegenwoordigers. Gecontroleerd op rekenniveau (zie RESULTAAT.md §8); hier een aanname. -/
def NF15 : Prop :=
  ∀ S : Finset Line, Skelet15 S → ∃ σ : Equiv.Perm P, ∃ K ∈ reps, S = (sk K).map (lineEmb σ)

/-- **Het profiel m = 20, t = 12, q = 5, f = 1 is leeg** (onder de normaalvormuitspraak): geen
lineaire ruimte op 13 punten met lijnen van twee tot vijf punten, precies één vijf, vijf quads en
precies twee paarlijnen. (Twee paarlijnen is bij één vijf en vijf quads gelijkwaardig met twaalf
triples, dus met m = 20.) -/
theorem profiel_leeg (nf : NF15) {Q : Finset Line} (h : Ruimte Q) (le5 : ∀ L ∈ Q, L.card ≤ 5)
    (h5 : (Q.filter (fun L => L.card = 5)).card = 1)
    (h4 : (Q.filter (fun L => L.card = 4)).card = 5) : False := by
  set S := Q.filter (fun L => 4 ≤ L.card)
  have hS : Skelet15 S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro L hL
      rw [mem_filter] at hL
      have := le5 L hL.1
      omega
    · intro L hL M hM hne
      exact h.linear L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 hne
    · have e : (Q.filter (fun L => 4 ≤ L.card)).filter (fun L => L.card = 5) =
          Q.filter (fun L => L.card = 5) := by
        rw [filter_filter]; exact filter_congr (fun L _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩)
      rw [e]; exact h5
    · have e : (Q.filter (fun L => 4 ≤ L.card)).filter (fun L => L.card = 4) =
          Q.filter (fun L => L.card = 4) := by
        rw [filter_filter]; exact filter_congr (fun L _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩)
      rw [e]; exact h4
  obtain ⟨σ, K, hK, hSK⟩ := nf S hS
  exact geen_ruimte_rep h le5 σ hK hSK

end EFLLeeg15

