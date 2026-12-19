module
public import EFL13.M33Three.FiveRes65Six0000

@[expose] public section
namespace EFL13M33Three.Vacancy.R65
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {R : Rows} (h : Case R)
include h
omit h in
private def e1804 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1804 : ∀ x ∈ sys blocks, x.map e1804 ∈ sys blocks :=
  stableOf e1804 (by decide +kernel)
theorem c1804 : Clause (A R) 4 8 :=
  Best.first h e1804 stable1804 3 4 8 (by unfold carries; decide +kernel)
omit h in
private def e1805 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1805 : ∀ x ∈ sys blocks, x.map e1805 ∈ sys blocks :=
  stableOf e1805 (by decide +kernel)
theorem c1805 : Clause (A R) 4 32 :=
  Best.first h e1805 stable1805 5 4 32 (by unfold carries; decide +kernel)
omit h in
private def e1806 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1806 : ∀ x ∈ sys blocks, x.map e1806 ∈ sys blocks :=
  stableOf e1806 (by decide +kernel)
theorem c1806 : Clause (A R) 4 64 :=
  Best.first h e1806 stable1806 6 4 64 (by unfold carries; decide +kernel)
omit h in
private def e1807 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1807 : ∀ x ∈ sys blocks, x.map e1807 ∈ sys blocks :=
  stableOf e1807 (by decide +kernel)
theorem c1807 : Clause (A R) 4 512 :=
  Best.first h e1807 stable1807 9 4 512 (by unfold carries; decide +kernel)
omit h in
private def e1808 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1808 : ∀ x ∈ sys blocks, x.map e1808 ∈ sys blocks :=
  stableOf e1808 (by decide +kernel)
theorem c1808 : Clause (A R) 4 1024 :=
  Best.first h e1808 stable1808 10 4 1024 (by unfold carries; decide +kernel)
omit h in
private def e1809 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1809 : ∀ x ∈ sys blocks, x.map e1809 ∈ sys blocks :=
  stableOf e1809 (by decide +kernel)
theorem c1809 : Clause (A R) 4 32768 :=
  Best.first h e1809 stable1809 15 4 32768 (by unfold carries; decide +kernel)
omit h in
private def e1810 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1810 : ∀ x ∈ sys blocks, x.map e1810 ∈ sys blocks :=
  stableOf e1810 (by decide +kernel)
theorem c1810 : Clause (A R) 4 65536 :=
  Best.first h e1810 stable1810 16 4 65536 (by unfold carries; decide +kernel)
omit h in
private def e1811 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1811 : ∀ x ∈ sys blocks, x.map e1811 ∈ sys blocks :=
  stableOf e1811 (by decide +kernel)
theorem c1811 : Clause (A R) 4 262144 :=
  Best.first h e1811 stable1811 18 4 262144 (by unfold carries; decide +kernel)
end EFL13M33Three.Vacancy.R65
