module
public import EFL13.M33Three.ZeroShape
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}
variable {A B C D G : Line} {i j z : Fin 13}
open EFLTree EFLMask

def accepts (ext a : ℕ) := shape (overlap 13 a a)
  (overlap 13 a 7)
  (overlap 13 a 522)
  (overlap 13 a 532)
  (overlap 13 a 608)
  (overlap 13 a 896)
  (overlap 13 a ext)
  (overlap 13 a 511)
  (overlap 13 a 512)
  (overlap 13 a 1024)
  (overlap 13 a 2048)
  (overlap 13 a 1)
  (overlap 13 a 2)
  (overlap 13 a 4)

theorem transfer (g : Layout Q F A B C D G h i j x y z) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    {ext : ℕ} (kind : ext = 1033 ∨ ext = 1041 ∨ ext = 1057)
    (m0 : mask (F.map σ.toEmbedding) = 7)
    (m1 : mask (A.map σ.toEmbedding) = 522)
    (m2 : mask (B.map σ.toEmbedding) = 532)
    (m3 : mask (C.map σ.toEmbedding) = 608)
    (m4 : mask (D.map σ.toEmbedding) = 896)
    (m5 : mask (G.map σ.toEmbedding) = ext)
    (m6 : mask ((normal Q).map σ.toEmbedding) = 511)
    (m7 : mask (({h} : Line).map σ.toEmbedding) = 512)
    (m8 : mask (({i} : Line).map σ.toEmbedding) = 1024)
    (m9 : mask (({j} : Line).map σ.toEmbedding) = 2048)
    (m10 : mask (({x} : Line).map σ.toEmbedding) = 1)
    (m11 : mask (({y} : Line).map σ.toEmbedding) = 2)
    (m12 : mask (({z} : Line).map σ.toEmbedding) = 4) :
    Colorable Q := by
  have yes (T) (ht : T ∈ Q) : accepts ext (mask (T.map σ.toEmbedding)) = true := by
    unfold accepts
    rw [← m0,← m1,← m2,← m3,← m4,← m5,← m6,← m7,← m8,← m9,← m10,← m11,← m12]
    simp only [overlap_mask,inter_self,← map_inter,card_map]
    exact layout_good g ht (sizes T ht)
  rcases kind with rfl|rfl|rfl
  · exact Z3.solve g.frame.lin σ sizes yes
  · exact Z4.solve g.frame.lin σ sizes yes
  exact Z5.solve g.frame.lin σ sizes yes
end EFL13M33Three.Outside.Regular.Zero
