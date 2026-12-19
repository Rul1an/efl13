module
public import EFL13.M33Three.FiveResolution

@[expose] public section
namespace EFL13M33Three.Vacancy.Res
open Finset EFLOuter8 EFLMask

abbrev Rows := Fin 5 → Blocks
structure Bad (B : Blocks) (R : Rows) : Prop where
  legal : Legal B R
  fail : ¬ ∃ u f, Bank B R u f

def push (e : Pt ↪ Pt) (D : Blocks) := D.image (fun x => x.map e)
def shift (e : Pt ↪ Pt) (R : Rows) : Rows := fun i => push e (R i)

theorem mapped {e : Pt ↪ Pt} {x y : Block} :
    Disjoint (x.map e) (y.map e) ↔ Disjoint x y := by
  rw [disjoint_iff_inter_eq_empty,← map_inter,disjoint_iff_inter_eq_empty]
  simp

theorem Bad.shifted {B : Blocks} {R : Rows} (h : Bad B R)
    (e : Pt ↪ Pt) (stable : ∀ b ∈ B, b.map e ∈ B) : Bad B (shift e R) := by
  have inv : Function.Injective (fun b : Block => b.map e) := map_injective e
  have sur : push e B = B :=
    eq_of_subset_of_card_le (by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact stable _ hx) (by unfold push; rw [card_image_of_injective _ inv])
  constructor
  · constructor
    · intro i b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact ⟨stable x (h.legal.eligible i x hx).1,by rw [card_map,(h.legal.eligible i x hx).2]⟩
    · intro i b hb d hd ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
      exact mapped.mpr (h.legal.matching i x hx y hy (fun eq => ne (congrArg (fun z : Block => z.map e) eq)))
    · intro i j b hb hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      obtain ⟨y,hy,eq⟩ := mem_image.mp hd
      have := inv eq
      subst y
      exact h.legal.unique i j x hx hy
  · rintro ⟨u,f,K⟩
    obtain ⟨bu,sz⟩ := mem_filter.mp K.reserve
    obtain ⟨v,hv,eq⟩ := mem_image.mp (show u ∈ push e B by rw [sur]; exact bu)
    subst u
    rw [card_map] at sz
    apply h.fail
    refine ⟨v,fun x => f (x.map e),mem_filter.mpr ⟨hv,sz⟩,?_,?_,?_⟩
    · intro x hx y hy xv yv ne hit
      exact K.proper _ (stable _ hx) _ (stable _ hy) (inv.ne xv) (inv.ne yv) (inv.ne ne)
        (fun m => hit (mapped.mp m))
    · intro i x hx y hy ne
      exact K.rainbow i _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (inv.ne ne)
    · intro c
      obtain ⟨b,hb,ne,col,hit⟩ := K.hits c
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (show b ∈ push e B by rw [sur];exact hb)
      exact ⟨x,hx,fun q => ne (congrArg (fun z : Block => z.map e) q),col,fun m => hit (mapped.mpr m)⟩

theorem moved {R : Rows} {b d : Block} (m : together R b d) (e : Pt ↪ Pt) :
    together (shift e R) (b.map e) (d.map e) := by
  obtain ⟨i,h,k⟩ := m
  exact ⟨i,mem_image_of_mem _ h,mem_image_of_mem _ k⟩

theorem Bad.sym {B R} (_h : Bad B R) : ∀ ⦃x y⦄, together R x y → together R y x := by
  rintro x y ⟨i,a,b⟩
  exact ⟨i,b,a⟩

theorem Bad.rule {B R} (h : Bad B R) : Reject (together R) :=
  fun _ _ _ ne meet => h.legal.forbid ne meet

theorem Bad.blocked {B R} (h : Bad B R) : BlocksAll B (together R) :=
  h.legal.blocked h.fail

end EFL13M33Three.Vacancy.Res
