module
public import EFL13.M33Three.ReciprocalTwoBatchLongJoint5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option autoImplicit false
variable {T A : Family} {σ : Point ↪ Point}

private theorem subMap (y : firstNine.map σ = firstNine) (t : send σ T = T)
    (a : A ⊆ net firstNine T) : send σ A ⊆ net firstNine T := by
  intro M hm
  obtain ⟨N,hn,rfl⟩ := mem_image.mp hm
  have v := inNet_send σ (a hn)
  rwa [y,t] at v

theorem needMap {d : ℕ} (y : firstNine.map σ = firstNine) (t : send σ T = T)
    (a : Need T d A) : Need T d (send σ A) := by
  refine ⟨y ▸ a.1.sendTo σ,subMap y t a.2.1,?_⟩
  rcases a.2.2 with m|⟨m,stuck⟩
  · exact Or.inl ((send_size σ A).trans m)
  refine Or.inr ⟨(send_size σ A).trans m,?_⟩
  rintro ⟨e,he,sub,sz,apart⟩
  let f := Equiv.ofBijective σ ⟨σ.injective,Finite.surjective_of_injective σ.injective⟩
  let τ := f.symm.toEmbedding
  have inv (x : Point) : τ (σ x) = x := f.symm_apply_apply x
  have left (M : Line) : (M.map σ).map τ = M := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      rwa [inv]
    exact fun h => mem_map.mpr ⟨σ x,mem_map_of_mem σ h,inv x⟩
  have backY : firstNine.map τ = firstNine := by
    have eq := left firstNine
    rwa [y] at eq
  have backT : send τ T = T := by
    have eq : send τ (send σ T) = T := by
      ext M
      constructor
      · intro h
        obtain ⟨N,n,rfl⟩ := mem_image.mp h
        obtain ⟨P,p,rfl⟩ := mem_image.mp n
        rwa [left]
      exact fun m => mem_image.mpr ⟨M.map σ,mem_image_of_mem (fun z : Line => z.map σ) m,left M⟩
    rwa [t] at eq
  have net' := inNet_send τ he
  rw [backY,backT] at net'
  have sub' : e.map τ ⊆ firstNine.map τ := map_subset_map.mpr sub
  rw [backY] at sub'
  apply stuck
  refine ⟨e.map τ,net',sub',by rw [card_map,sz],?_⟩
  intro M m
  refine disjoint_left.mpr ?_
  intro x hx hM
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
  have eq : σ (τ p) = p := f.apply_symm_apply p
  exact disjoint_left.mp (apart (M.map σ) (mem_image_of_mem (fun z : Line => z.map σ) m))
    hp (mem_map.mpr ⟨τ p,hM,eq⟩)

def RowBank (T A : Family) : Prop :=
  ∃ g ok, Link T A g ok ∧ g.check = true

theorem pullBank (y : firstNine.map σ = firstNine) (t : send σ T = T)
    (h : RowBank T (send σ A)) : RowBank T A := by
  obtain ⟨g,ok,p,valid⟩ := h
  refine ⟨g,fun k B => ok k (send σ B),?_,valid⟩
  refine ⟨p.width,?_,?_,?_,?_⟩
  · exact fun B hB => p.second _ (needMap y t hB)
  · exact fun C hC => p.short _ (needMap y t hC)
  · intro C hC
    exact p.full (send σ C) ⟨y ▸ hC.1.sendTo σ,subMap y t hC.2.1,
      (send_size σ C).trans hC.2.2⟩
  intro k hk
  obtain ⟨τ,f,u,b,py,pt,w,l,head,other⟩ := p.word k hk
  have transfer {X : Family} (hx : Fits (fun e => f (e.map τ)) u (send σ X)) :
      Fits (fun e => f (e.map (σ.trans τ))) u X := by
    simpa only [map_map] using pullFits hx
  refine ⟨σ.trans τ,f,u,b,?_,?_,w,l,transfer head,fun B hb => transfer (other _ hb)⟩
  · rw [← map_map,y,py]
  have eq : send (σ.trans τ) T = send τ (send σ T) := by
    simp only [send,image_image,Function.comp_def,map_map]
  rw [eq,t,pt]

theorem normalizedBank {heads : List Family}
    (normalize : ∀ A, Need T 4 A → ∃ σ : Point ↪ Point,
      firstNine.map σ = firstNine ∧ send σ T = T ∧ send σ A ∈ heads)
    (checked : ∀ H ∈ heads, RowBank T H) : Bank T := by
  intro A h
  obtain ⟨σ,y,t,m⟩ := normalize A h
  exact pullBank y t (checked _ m)

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
