module
public import EFL13.M33Three.TenTwoGrowth.Data
public import EFL13.M33Three.TenTwoPhysicalEnd
public import EFL13.M33Three.TenThreeClosed

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo Finset
set_option maxHeartbeats 1000000
structure Tables : Prop where
  stepD4N0 : ∀ s ∈ layer4_0, Step s layer4_1
  stepD4N1 : ∀ s ∈ layer4_1, Step s layer4_2
  stepD4N2 : ∀ s ∈ layer4_2, Step s layer4_3
  stepD4N3 : ∀ s ∈ layer4_3, Step s layer4_4
  stepD5N0 : ∀ s ∈ layer5_0, Step s layer5_1
  stepD5N1 : ∀ s ∈ layer5_1, Step s layer5_2
  stepD5N2 : ∀ s ∈ layer5_2, Step s layer5_3
  stepD5N3 : ∀ s ∈ layer5_3, Step s layer5_4
  stepD5N4 : ∀ s ∈ layer5_4, Step s layer5_5
  coversEnd5_5 : ∀ s ∈ layer5_5, terminal s 0=true
  coversEnd5_4 : ∀ s ∈ layer5_4, terminal s 1=true
  coversEnd5_3 : ∀ s ∈ layer5_3, terminal s 2=true
  coversEnd4_4 : ∀ s ∈ layer4_4, terminal s 2=true
private theorem red4 : redFamily (d:=4) (by decide) = decoded s4_0_0.1 := by decide +kernel
private theorem red5 : redFamily (d:=5) (by decide) = decoded s5_0_0.1 := by decide +kernel

private theorem row55 (book : Tables) {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2)
    {a b : Fin 13} (ne : a ≠ b) (hs : highPoints Q 2={a,b})
    (da : degree Q a=5) (db : degree Q b=5) : Colorable Q := by
  have ha : 2 < degree Q a := by omega
  have hb : 2 < degree Q b := by omega
  obtain ⟨σ,sa,sb,red⟩ := first_fan lin apart ne ha hb da (by decide)
  have p0 : placed Q a b 0 s5_0_0 := ⟨σ,sa,sb,red.trans red5,∅,empty_subset _,rfl,by simp [permFamily,decoded,s5_0_0]⟩
  have h0 : s5_0_0 ∈ layer5_0 := by simp [layer5_0]
  obtain ⟨z1,h1,p1⟩ := advance lin apart ne ha hb (n:=0) (by omega) p0 (book.stepD5N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := advance lin apart ne ha hb (n:=1) (by omega) p1 (book.stepD5N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := advance lin apart ne ha hb (n:=2) (by omega) p2 (book.stepD5N2 _ h2)
  obtain ⟨z4,h4,p4⟩ := advance lin apart ne ha hb (n:=3) (by omega) p3 (book.stepD5N3 _ h3)
  obtain ⟨z5,h5,p5⟩ := advance lin apart ne ha hb (n:=4) (by omega) p4 (book.stepD5N4 _ h4)
  apply finish lin t sz cap apart ne hs (by rw [db]; exact p5)
  rw [da,db]
  exact book.coversEnd5_5 _ h5

private theorem row54 (book : Tables) {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2)
    {a b : Fin 13} (ne : a ≠ b) (hs : highPoints Q 2={a,b})
    (da : degree Q a=5) (db : degree Q b=4) : Colorable Q := by
  have ha : 2 < degree Q a := by omega
  have hb : 2 < degree Q b := by omega
  obtain ⟨σ,sa,sb,red⟩ := first_fan lin apart ne ha hb da (by decide)
  have p0 : placed Q a b 0 s5_0_0 := ⟨σ,sa,sb,red.trans red5,∅,empty_subset _,rfl,by simp [permFamily,decoded,s5_0_0]⟩
  have h0 : s5_0_0 ∈ layer5_0 := by simp [layer5_0]
  obtain ⟨z1,h1,p1⟩ := advance lin apart ne ha hb (n:=0) (by omega) p0 (book.stepD5N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := advance lin apart ne ha hb (n:=1) (by omega) p1 (book.stepD5N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := advance lin apart ne ha hb (n:=2) (by omega) p2 (book.stepD5N2 _ h2)
  obtain ⟨z4,h4,p4⟩ := advance lin apart ne ha hb (n:=3) (by omega) p3 (book.stepD5N3 _ h3)
  apply finish lin t sz cap apart ne hs (by rw [db]; exact p4)
  rw [da,db]
  exact book.coversEnd5_4 _ h4

private theorem row53 (book : Tables) {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2)
    {a b : Fin 13} (ne : a ≠ b) (hs : highPoints Q 2={a,b})
    (da : degree Q a=5) (db : degree Q b=3) : Colorable Q := by
  have ha : 2 < degree Q a := by omega
  have hb : 2 < degree Q b := by omega
  obtain ⟨σ,sa,sb,red⟩ := first_fan lin apart ne ha hb da (by decide)
  have p0 : placed Q a b 0 s5_0_0 := ⟨σ,sa,sb,red.trans red5,∅,empty_subset _,rfl,by simp [permFamily,decoded,s5_0_0]⟩
  have h0 : s5_0_0 ∈ layer5_0 := by simp [layer5_0]
  obtain ⟨z1,h1,p1⟩ := advance lin apart ne ha hb (n:=0) (by omega) p0 (book.stepD5N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := advance lin apart ne ha hb (n:=1) (by omega) p1 (book.stepD5N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := advance lin apart ne ha hb (n:=2) (by omega) p2 (book.stepD5N2 _ h2)
  apply finish lin t sz cap apart ne hs (by rw [db]; exact p3)
  rw [da,db]
  exact book.coversEnd5_3 _ h3

private theorem row44 (book : Tables) {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2)
    {a b : Fin 13} (ne : a ≠ b) (hs : highPoints Q 2={a,b})
    (da : degree Q a=4) (db : degree Q b=4) : Colorable Q := by
  have ha : 2 < degree Q a := by omega
  have hb : 2 < degree Q b := by omega
  obtain ⟨σ,sa,sb,red⟩ := first_fan lin apart ne ha hb da (by decide)
  have p0 : placed Q a b 0 s4_0_0 := ⟨σ,sa,sb,red.trans red4,∅,empty_subset _,rfl,by simp [permFamily,decoded,s4_0_0]⟩
  have h0 : s4_0_0 ∈ layer4_0 := by simp [layer4_0]
  obtain ⟨z1,h1,p1⟩ := advance lin apart ne ha hb (n:=0) (by omega) p0 (book.stepD4N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := advance lin apart ne ha hb (n:=1) (by omega) p1 (book.stepD4N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := advance lin apart ne ha hb (n:=2) (by omega) p2 (book.stepD4N2 _ h2)
  obtain ⟨z4,h4,p4⟩ := advance lin apart ne ha hb (n:=3) (by omega) p3 (book.stepD4N3 _ h3)
  apply finish lin t sz cap apart ne hs (by rw [db]; exact p4)
  rw [da,db]
  exact book.coversEnd4_4 _ h4

theorem two_colourable (book : Tables) {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2)
    (low : ∀ p, degree Q p ≤ 5) (two : (highPoints Q 2).card=2) : Colorable Q := by
  obtain ⟨a,b,ab,hs⟩ := card_eq_two.mp two
  have sort : ∃ a b : Fin 13, a ≠ b ∧ highPoints Q 2={a,b} ∧ degree Q b ≤ degree Q a := by
    rcases le_total (degree Q b) (degree Q a) with h|h
    · exact ⟨a,b,ab,hs,h⟩
    · exact ⟨b,a,ab.symm,hs.trans (pair_comm _ _),h⟩
  obtain ⟨u,v,ne,H,order⟩ := sort
  have bound := (ten_two_hubs lin t apart ne H).1
  have lu := low u
  have lv := low v
  have vh : v ∈ highPoints Q 2 := H ▸ mem_insert_of_mem (mem_singleton_self _)
  have hv : 2 < degree Q v := (mem_filter.mp vh).2
  by_cases four : degree Q u=4
  · exact row44 book lin t sz cap apart ne H four (by omega)
  have five : degree Q u=5 := by omega
  by_cases three : degree Q v=3
  · exact row53 book lin t sz cap apart ne H five three
  by_cases next : degree Q v=4
  · exact row54 book lin t sz cap apart ne H five next
  exact row55 book lin t sz cap apart ne H five (by omega)

end EFL13M33Three.TenTwoGrowth
