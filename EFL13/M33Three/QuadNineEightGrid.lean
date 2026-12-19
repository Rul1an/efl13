module
public import EFL13.M33Three.QuadNineNineAlign
public import EFL13.M33Three.QuadNineNineDirect
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
open EFLOuter (gen)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}

namespace NineRows
/-- The order of the last two rows is retained, also for the 4211 case. -/
def Grid (ts : List PairState) (c d : ℕ) : Prop :=
  ∀ t ∈ ts, ∀ r ∈ EFLSlots.matches c (gen (t.1 ++ t.2) 9 2 511),
    ∀ s ∈ EFLSlots.matches d (gen (t.1 ++ t.2 ++ r) 9 2 511), Direct (t.1,t.2,r,s)

def eightBases (b : ℕ) : List PairState :=
  if b = 4 then duo8 else if b = 3 then duo7 else duo6

private theorem joinRepr {A B : Family} {σ : Point ↪ Point} {r s : Rep}
    (a : reprOf A σ r) (b : reprOf B σ s) : reprOf (A ∪ B) σ (r ++ s) := by
  unfold reprOf at *
  rw [image_union,a,b,List.toFinset_append]
end NineRows

open NineRows

/-- Normalize the first two matchings, then choose the last two matchings in
sequence. The second choice excludes all three previously represented rows. -/
theorem Order4.normalEightRows {b c d : ℕ} (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,b,c,d)) (ok : b = 4 ∨ b = 3 ∨ b = 2) :
    ∃ t ∈ eightBases b, ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧
      reprOf (T.R 0) σ t.1 ∧ reprOf (T.R 1) σ t.2 ∧
      ∃ r ∈ EFLSlots.matches c (gen (t.1 ++ t.2) 9 2 511), reprOf (T.R 2) σ r ∧
      ∃ s ∈ EFLSlots.matches d (gen (t.1 ++ t.2 ++ r) 9 2 511), reprOf (T.R 3) σ s := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨a,hb,hc,hd⟩ := form
  have first : ∃ t ∈ eightBases b, ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧
      reprOf (T.R 0) σ t.1 ∧ reprOf (T.R 1) σ t.2 := by
    rcases ok with rfl|low
    · exact normalPair S.nine (T.edge S 0) (T.edge S 1) a hb (T.apart S (by decide))
    rw [show eightBases b = bases 4 b by rcases low with rfl|rfl <;> rfl]
    exact NineRows.pair S.nine (T.edge S 0) (T.edge S 1) a hb (T.apart S (by decide))
      ⟨.inl rfl,low⟩
  obtain ⟨t,mt,σ,lab,p,q⟩ := first
  have two (e) (he : e ∈ T.R 0 ∪ T.R 1) : e.card = 2 :=
    (mem_union.mp he).elim ((T.edge S 0).size e) ((T.edge S 1).size e)
  have both := joinRepr p q
  obtain ⟨r,mr,rr⟩ := nextRow lab (T.edge S 2) hc both two
    (disjoint_union_right.mpr ⟨T.apart S (by decide),T.apart S (by decide)⟩)
  refine ⟨t,mt,σ,lab,p,q,r,mr,rr,nextRow lab (T.edge S 3) hd
    (joinRepr both rr) (fun e he => (mem_union.mp he).elim (two e) ((T.edge S 2).size e)) ?_⟩
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨T.apart S (by decide),T.apart S (by decide)⟩,T.apart S (by decide)⟩

theorem Order4.eightGrid {b c d : ℕ} (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (4,b,c,d)) (ok : b = 4 ∨ b = 3 ∨ b = 2)
    (grid : Grid (eightBases b) c d) : Colorable F := by
  obtain ⟨t,mt,σ,out,h0,h1,r,mr,h2,s,ms,h3⟩ := T.normalEightRows S form ok
  refine aligned T S dis σ out (Equiv.refl _) (named (t.1,t.2,r,s)) ?_
    (.inr (grid t mt r mr s ms))
  intro i
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
  · exact Clique.readRows h0
  · exact Clique.readRows h1
  · exact Clique.readRows h2
  exact Clique.readRows h3

theorem Order4.eightGrids (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (eight : (Anc F L).card = 8) (four : (T.R 0).card = 4)
    (g4400 : Grid duo8 0 0) (g4310 : Grid duo7 1 0)
    (g4220 : Grid duo6 2 0) (g4211 : Grid duo6 1 1) : Colorable F := by
  have dec (i j : Fin 4) (le : i ≤ j) : (T.R j).card ≤ (T.R i).card := by
    rw [T.size S,T.size S]
    exact T.sorted le
  have shape : T.form = (4,4,0,0) ∨ T.form = (4,3,1,0) ∨
      T.form = (4,2,2,0) ∨ T.form = (4,2,1,1) := by
    have := dec 0 1 (by decide)
    have := dec 1 2 (by decide)
    have := dec 2 3 (by decide)
    rw [T.mass S] at eight
    simp only [Order4.form,Prod.mk.injEq]
    omega
  rcases shape with h|h|h|h
  · exact T.eightGrid S dis h (by decide) g4400
  · exact T.eightGrid S dis h (by decide) g4310
  · exact T.eightGrid S dis h (by decide) g4220
  exact T.eightGrid S dis h (by decide) g4211

end EFL13M33Three.QuadNine
