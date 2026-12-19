module
public import EFL13.M33Three.QuadNinePool5
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family)
open Walk8 Fork7
theorem pullFlex {Y : Line} {T : Family} {σ : Point ↪ Point} {c : Line → Shade}
    {W : Fin 4 → Board} (G : Flex (Y.map σ) (send σ T) c W) :
    ∃ V, Flex Y T (fun e => c (e.map σ)) V ∧
      ∀ R, FlexReady c W (send σ R) → FlexReady (fun e => c (e.map σ)) V R := by
  classical
  let f := Equiv.ofBijective σ ⟨σ.injective,Finite.surjective_of_injective σ.injective⟩
  let g (z : Cell) : Cell := (f.symm z.1,z.2)
  have ginj : Function.Injective g := fun _ _ e =>
    Prod.ext (f.symm.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have inv (x : Point) : f.symm (σ x) = x := f.symm_apply_apply x
  refine ⟨fun i => (W i).image g,?_,?_⟩
  swap
  ·
    intro R ok
    constructor
    · intro M m N n ne i
      obtain ⟨z,h,hM,hN,cM,cN⟩ := ok.1 _ (mem_image_of_mem (fun e : Line => e.map σ) m)
        _ (mem_image_of_mem (fun e : Line => e.map σ) n) (fun e => ne (map_injective σ e)) i
      have eq : σ (g z).1 = z.1 := f.apply_symm_apply _
      exact ⟨_,mem_image_of_mem g h,fun t => hM (mem_map.mpr ⟨_,t,eq⟩),
        fun t => hN (mem_map.mpr ⟨_,t,eq⟩),cM,cN⟩
    intro M m i
    rcases ok.2 _ (mem_image_of_mem (fun e : Line => e.map σ) m) i with b|b
    · left
      rwa [card_image_of_injective _ ginj]
    right
    intro x h y k j r
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp k
    exact congrArg g (b z hz t ht (mem_map.mpr ⟨_,j,f.apply_symm_apply _⟩)
       (mem_map.mpr ⟨_,r,f.apply_symm_apply _⟩))
  constructor
  · intro i z m
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨e,b,u⟩ := G.free i v h
    obtain ⟨x,hx,eq⟩ := mem_map.mp e
    have fst : (g v).1 = x := by change f.symm v.1 = x; rw [← eq,inv]
    rw [fst]
    refine ⟨hx,b,?_⟩
    intro M n i
    exact u _ (inNet_send σ n) (mem_map.mpr ⟨_,i,eq⟩)
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (G.points i h t (f.symm.injective eq))
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (G.shades i h t eq)
  · intro i j z m n
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,eq⟩ := mem_image.mp n
    exact G.unique i j v h (ginj eq ▸ t)
  · intro i
    rw [card_image_of_injective _ ginj]
    exact G.flex i

def UniversalFlex (roots : Rep) :=
  ∀ T, Stripe3.Listed T roots → (∀ M ∈ T, M.card = 3) → ∀ R : Fin 4 → Family,
    (∀ i, Row firstNine (R i)) → (∀ i, R i ⊆ net firstNine T) →
    (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    ∃ (c : Line → Shade) (W : Fin 4 → Board), Works firstNine T c ∧
       (∀ i, Fits c 8 (R i)) ∧ Flex firstNine T c W ∧ (∀ i, FlexReady c W (R i))

theorem UniversalSix.toFlex {t : Rep} (h : UniversalSix t) : UniversalFlex t := by
  intro T ls tr R rows sub dis
  obtain ⟨c,W,w,k,g,rdy⟩ := h T ls tr R rows sub dis
  exact ⟨c,W,w,k,⟨g.free,g.points,g.shades,g.unique,fun i => Nat.le_trans (by decide : 5 ≤ 6) (g.six i)⟩,
    fun j => ⟨rdy j,fun _ _ i => .inl (g.six i)⟩⟩

theorem Quad.viaFlex (S : Quad F L) {s : ℕ} {eps : Layer}
    (n : (outer F L).card = s) (stage : Stage F L s eps)
    (banks : ∀ t ∈ eps, UniversalFlex t) : Colorable F := by
  obtain ⟨t,g,σ,y,lab⟩ := stage _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  obtain ⟨c,W,w,k,v,rdy⟩ := banks t g _ ls tr R rows sub dis
  rw [← y] at w v
  obtain ⟨V,vac,back⟩ := pullFlex v
  refine S.withFlex (pullWorks w) ?_ vac ?_
  · intro a ha
    have f := pullFits (k (P.index a))
    simpa only [Order4.R,P.back a ha] using f
  intro a ha
  have f := back (P.R (P.index a)) (rdy (P.index a))
  simpa only [Order4.R,P.back a ha] using f
end EFL13M33Three.QuadNine
