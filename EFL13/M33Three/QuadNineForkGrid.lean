module
public import EFL13.M33Three.QuadNineForkChart
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

def tri (x : Point) (j : Fin 3) := B.grid x j.castSucc
theorem gridTwo (x : Point) (i) (t) (m : t ∈ B.grid x i) : t.card = 2 := by
  obtain ⟨e,g,rfl⟩ := mem_image.mp m
  exact B.edgeTwo x ((B.P.edge B.S i).inside e g) ((B.P.edge B.S i).size e g)
theorem gridOff (m : x ∈ B.gap i) (t) (n : t ∈ B.grid x i) : (0 : Shade) ∉ t := by
  obtain ⟨hx,v⟩ := mem_sdiff.mp m
  obtain ⟨e,g,rfl⟩ := mem_image.mp n
  intro eq
  obtain ⟨y,h,hy⟩ := mem_image.mp eq
  have t := B.tagInj x ((B.P.edge B.S i).inside e g h) hx (hy.trans (B.tagZero x).symm)
  exact v (mem_biUnion.mpr ⟨e,g,show x ∈ e from t ▸ h⟩)
theorem gridApart (x : Point) (d : i ≠ j) : Disjoint (B.grid x i) (B.grid x j) := by
  refine disjoint_left.mpr fun t m n => ?_
  obtain ⟨e,g,rfl⟩ := mem_image.mp m
  obtain ⟨f,h,eq⟩ := mem_image.mp n
  have u := B.edgeInj x ((B.P.edge B.S j).inside f h) ((B.P.edge B.S i).inside e g) eq
  exact disjoint_left.mp (B.P.apart B.S d) g (u ▸ h)
theorem gridMatching (x : Point) (i) : (↑(B.grid x i) : Set Edge).PairwiseDisjoint id := by
  intro s hs t ht ne
  obtain ⟨e,g,rfl⟩ := mem_image.mp hs
  obtain ⟨f,h,rfl⟩ := mem_image.mp ht
  refine disjoint_left.mpr fun z u v => ?_
  obtain ⟨a,m,rfl⟩ := mem_image.mp u
  obtain ⟨b,n,eq⟩ := mem_image.mp v
  have r := B.P.edge B.S i
  have same := B.tagInj x (r.inside _ h n) (r.inside _ g m) eq
  exact disjoint_left.mp (r.apart _ g _ h (fun t => ne (congrArg (B.edge x) t))) m (same ▸ n)
theorem fullGrid (x : Point) (holes : ∀ j : Fin 3, x ∈ B.gap j.castSucc) :
    Full (B.tri x) := by
  have sz (j : Fin 3) : (B.grid x j.castSucc).card = 4 := by
    have r := B.P.edge B.S j.castSucc
    rw [grid,card_image_of_injOn (fun e g f h => B.edgeInj x (r.inside e g) (r.inside f h)),
      B.lengths,ite_eq_right ((by decide : ∀ i : Fin 3, i.castSucc ≠ 3) j)]
  refine ⟨fun j => B.gridTwo x j.castSucc,fun i j ne =>
    B.gridApart x (fun eq => ne (Fin.castSucc_inj.mp eq)),sz,?_,fun i => B.gridMatching x i.castSucc,?_⟩
  · intro j
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t,m,h⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨fun eq => B.gridOff (holes j) _ m (eq ▸ h),mem_univ _⟩
    · change _ ≤ ((B.grid x j.castSucc).biUnion id).card
      rw [card_biUnion (B.gridMatching x j.castSucc)]
      simp only [id_eq]
      rw [sum_congr (s₂ := B.grid x j.castSucc) (g := fun _ => 2) rfl (B.gridTwo x j.castSucc),
        sum_const,sz]
      decide +kernel
  · intro j s hs t ht eq
    obtain ⟨e,g,rfl⟩ := mem_image.mp hs
    obtain ⟨f,h,rfl⟩ := mem_image.mp ht
    have r := B.P.edge B.S j.castSucc
    rw [B.edgeInk x (r.inside _ g) (r.size _ g),B.edgeInk x (r.inside _ h) (r.size _ h)] at eq
    exact congrArg (B.edge x) ((B.rain j.castSucc).separate g h (B.scaleInj x eq))

end Setup
end EFL13M33Three.QuadNine.Fork
