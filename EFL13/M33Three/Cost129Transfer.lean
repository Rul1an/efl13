module
public import EFL13.M33Three.Cost129Shape
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

open EFLTree EFLMask
variable {C D F G : Line}

def Kind (p q : Nat) : Prop :=
  (p = 19 ∧ q = 28) ∨ (p = 35 ∧ q = 44) ∨ (p = 67 ∧ q = 76) ∨
  (p = 131 ∧ q = 140) ∨ (p = 259 ∧ q = 268)

theorem transfer (g : Layout Q A B C D F G x y) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    {p q r : Nat} (kind : Kind p q) (last : r = 1184 ∨ r = 1312)
    (ma : mask (A.map σ.toEmbedding) = p)
    (mb : mask (B.map σ.toEmbedding) = q)
    (mc : mask (C.map σ.toEmbedding) = 560)
    (md : mask (D.map σ.toEmbedding) = 704)
    (mf : mask (F.map σ.toEmbedding) = 1104)
    (mg : mask (G.map σ.toEmbedding) = r)
    (mn : mask ((normal Q).map σ.toEmbedding) = 15)
    (mh : mask ((low Q 4).map σ.toEmbedding) = 496)
    (ml : mask (({x,y} : Line).map σ.toEmbedding) = 1536) :
    Colorable Q := by
  have yes (T) (ht : T ∈ Q) : fits p q r (mask (T.map σ.toEmbedding)) = true := by
    unfold fits
    rw [← ma,← mb,← mc,← md,← mf,← mg,← mn,← mh,← ml]
    simp only [overlap_mask,inter_self,← map_inter,card_map]
    exact layout_good g ht (sizes T ht)
  rcases last with rfl|rfl <;>
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Case0.solve g.data.lin σ sizes yes
  · exact Case1.solve g.data.lin σ sizes yes
  · exact Case2.solve g.data.lin σ sizes yes
  · exact Case3.solve g.data.lin σ sizes yes
  · exact Case4.solve g.data.lin σ sizes yes
  · exact Case5.solve g.data.lin σ sizes yes
  · exact Case6.solve g.data.lin σ sizes yes
  · exact Case7.solve g.data.lin σ sizes yes
  · exact Case8.solve g.data.lin σ sizes yes
  · exact Case9.solve g.data.lin σ sizes yes
end EFL13M33Three.Outside.Regular.Cost129
