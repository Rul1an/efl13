module
public import EFL13.M33Three.QuadNineNineRoute
public import EFL13.M33Three.QuadNineShortBase
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
def Shows (U : Fin 4 → Family) :=
  ∃ (γ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4)) (V : Fin 4 → Family),
    firstNine.map γ = firstNine ∧ (∀ i, send γ (U i) = V (ρ i)) ∧
    (SpaceFor firstNine V ∨ ∃ q ∈ book, V = named q)

def Need (d : ℕ) :=
  ∀ t ∈ ShortBase.ends, ∀ s ∈ EFLSlots.matches d (EFLOuter.gen (t.1 ++ t.2) 9 2 511),
    ∀ A : Family, Row firstNine A → A.card = 5 - d →
      Disjoint A (base t.1 ∪ base t.2 ∪ base s) →
      (d = 1 ∨ support (base t.1) ≠ support (base t.2) ∨ support (base t.1) ≠ support (base s)) →
      Shows ![A,base t.1,base t.2,base s]

theorem reduce (T : Order4 F L) (S : Quad F L) {d : ℕ} (h : Need d)
    (form : T.form = (5-d,2,2,d)) (diff : d = 1 ∨ support (T.R 1) ≠ support (T.R 2) ∨
      support (T.R 1) ≠ support (T.R 3)) : Reaches T := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨t,m,σ,out,a,b,s,hs,c⟩ := T.shortBase S form.2.1 form.2.2.1 form.2.2.2
  have ha := Clique.readRows a
  have hb := Clique.readRows b
  have hc := Clique.readRows c
  let A := send σ (T.R 0)
  have row : Row firstNine A := by rw [← out];exact (T.edge S 0).sendTo σ
  have size : A.card = 5-d := (send_size σ _).trans form.1
  have off : Disjoint A (base t.1 ∪ base t.2 ∪ base s) := by
    rw [← ha,← hb,← hc]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨send_apart σ (T.apart S (by decide)),send_apart σ (T.apart S (by decide))⟩,
      send_apart σ (T.apart S (by decide))⟩
  have avoid : d = 1 ∨ support (base t.1) ≠ support (base t.2) ∨
      support (base t.1) ≠ support (base s) := by
    rw [← ha,← hb,← hc,← Clique.supp,← Clique.supp,← Clique.supp]
    exact diff.imp_right (fun k => k.imp (fun ne eq => ne (map_injective σ eq))
      (fun ne eq => ne (map_injective σ eq)))
  obtain ⟨γ,ρ,V,stay,align,plan⟩ := h t m s hs A row size off avoid
  refine ⟨σ.trans γ,ρ,V,by rw [← map_map,out,stay],?_,plan⟩
  intro i
  rw [Clique.compose,← align]
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
  · rfl
  · rw [ha];rfl
  · rw [hb];rfl
  · rw [hc];rfl

theorem shortCover (one : Need 1) (two : Need 2) : ShortCover := by
  intro Q K T S choice
  rcases choice with h|⟨h,ne⟩
  · exact reduce T S one h (.inl rfl)
  exact reduce T S two h (.inr ne)

theorem nine (one : Need 1) (two : Need 2)
    {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 9 + (outer Q L).card ≤ count Q 3) (dis : Separated Q L) : Colorable Q :=
  viaShort (shortCover one two) sz lin hl four cap many dis

end NineRows
end EFL13M33Three.QuadNine
