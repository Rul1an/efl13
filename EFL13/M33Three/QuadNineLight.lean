module
public import EFL13.M33Three.QuadNineQuota
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def light (a b c d : ℕ) :=
  let v := quota a + quota b + quota c + quota d
  v ≤ 4 ∨ (d = 0 ∧ v ≤ 8)

instance (a b c d : ℕ) : Decidable (light a b c d) := by unfold light; dsimp; infer_instance

theorem hallLight : ∀ a b c d : Fin 5, b ≤ a → c ≤ b → d ≤ c →
    light a b c d →
    ∀ x y z w : Bool,
    ask x (quota a) + ask y (quota b) + ask z (quota c) + ask w (quota d) ≤
      max (max (ask x (lo a)) (ask y (lo b)))
        (max (max (ask z (boost c d)) (ask w (boost d c))) (ask (z && w) (bonus c d))) := by
  decide +kernel
variable {X : Type} [DecidableEq X]

theorem chooseLight (r : Fin 4 → Fin 5) (O : Fin 4 → Finset X)
    (ab : r 1 ≤ r 0) (bc : r 2 ≤ r 1) (cd : r 3 ≤ r 2)
    (many : light (r 0) (r 1) (r 2) (r 3))
    (ha : lo (r 0) ≤ (O 0).card) (hb : lo (r 1) ≤ (O 1).card)
    (hc : boost (r 2) (r 3) ≤ (O 2).card) (hd : boost (r 3) (r 2) ≤ (O 3).card)
    (joint : bonus (r 2) (r 3) ≤ (O 2 ∪ O 3).card) :
    ∃ f : Card6 r → X, Function.Injective f ∧ ∀ t, f t ∈ O t.1 := by
  classical
  let opts : Card6 r → Finset X := fun t => O t.1
  apply (all_card_le_biUnion_card_iff_existsInjective' opts).mp
  intro S
  let seen (i : Fin 4) := decide (i ∈ S.image Sigma.fst)
  let W := S.biUnion opts
  have sub (i : Fin 4) (h : seen i = true) : O i ⊆ W := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (of_decide_eq_true h)
    exact subset_biUnion_of_mem opts ht
  have one (i : Fin 4) {n : ℕ} (h : n ≤ (O i).card) : ask (seen i) n ≤ W.card := by
    unfold ask
    split
    · exact h.trans (card_le_card (sub i ‹_›))
    · exact Nat.zero_le _
  have both : ask (seen 2 && seen 3) (bonus (r 2) (r 3)) ≤ W.card := by
    unfold ask
    split
    · rename_i h
      obtain ⟨h2,h3⟩ := Bool.and_eq_true _ _ |>.mp h
      exact joint.trans (card_le_card (union_subset (sub 2 h2) (sub 3 h3)))
    · exact Nat.zero_le _
  have upper := quotaBound r S
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at upper
  exact upper.trans ((hallLight _ _ _ _ ab bc cd many (seen 0) (seen 1) (seen 2) (seen 3)).trans
    (max_le (max_le (one 0 ha) (one 1 hb)) (max_le (max_le (one 2 hc) (one 3 hd)) both)))
variable {F : Finset Line} {L : Line} {c : Line → Fin 13}
theorem Supply.loadLight (s : Supply F L c)
    (many : light (s.sizes 0) (s.sizes 1) (s.sizes 2) (s.sizes 3)) :
    ∃ R, PartialRows F L c R ∧ ∀ a ∈ L, 6 ≤ 2*r F L a + (R a).card := by
  obtain ⟨f,inj,mem⟩ := chooseLight s.sizes s.O s.order1 s.order2 s.order3 many
    s.first s.second s.third s.fourth s.joint
  let g (i : Fin 4) (j : Fin (quota (s.sizes i))) := f ⟨i,j⟩
  let R (a : Point) := univ.image (g (s.row a))
  have sub (a : Point) : R a ⊆ s.O (s.row a) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem ⟨s.row a,j⟩
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun a ha z hz => s.valid a ha z (sub a hz)
  · exact fun a _ => (s.points _).mono (show (↑(R a) : Set Cell) ⊆ ↑(s.O (s.row a)) from sub a)
  · exact fun a _ => (s.shades _).mono (show (↑(R a) : Set Cell) ⊆ ↑(s.O (s.row a)) from sub a)
  · intro a ha b hb z za zb
    obtain ⟨i,_,rfl⟩ := mem_image.mp za
    obtain ⟨j,_,eq⟩ := mem_image.mp zb
    exact s.inj ha hb (congrArg Sigma.fst (inj (show f ⟨s.row a,i⟩ = f ⟨s.row b,j⟩ from eq.symm)))
  · intro a ha
    have e : Function.Injective (g (s.row a)) := by
      intro i j h
      have u := inj (show f ⟨s.row a,i⟩ = f ⟨s.row a,j⟩ from h)
      simpa using u
    unfold R
    rw [card_image_of_injective _ e,card_univ,Fintype.card_fin,s.same a ha]
    unfold quota
    omega
def load6 (F : Finset Line) (L : Line) := ∑ a ∈ L, quota (r F L a)
def LightRows (F : Finset Line) (L : Line) :=
  load6 F L ≤ 4 ∨ ((∃ a ∈ L, r F L a = 0) ∧ load6 F L ≤ 8)

theorem Supply.lightRows (s : Supply F L c) (four : L.card = 4) (h : LightRows F L) :
    ∃ R, PartialRows F L c R ∧ ∀ a ∈ L, 6 ≤ 2*r F L a + (R a).card := by
  apply s.loadLight
  unfold light
  have eq := s.sum4 four quota
  rcases h with low|⟨⟨a,ha,empty⟩,le⟩
  · exact Or.inl (eq ▸ (show (∑ a ∈ L, quota (r F L a)) ≤ 4 from low))
  · have last (i : Fin 4) : s.sizes 3 ≤ s.sizes i := by
      rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
      · exact le_trans s.order3 (le_trans s.order2 s.order1)
      · exact le_trans s.order3 s.order2
      · exact s.order3
      · exact le_rfl
    have bd : (s.sizes 3).val ≤ (s.sizes (s.row a)).val := last _
    rw [s.same a ha,empty] at bd
    exact Or.inr ⟨Nat.eq_zero_of_le_zero bd,eq ▸ (show (∑ a ∈ L, quota (r F L a)) ≤ 8 from le)⟩
end EFL13M33Three.QuadNine
