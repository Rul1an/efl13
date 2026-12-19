module
public import EFL13.M33Three.FiveRes65Leader0001

@[expose] public section
namespace EFL13M33Three.Vacancy.R65
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {R : Rows} (h : Case R)
include h
omit h in
private def e1820 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1820 : ∀ x ∈ sys blocks, x.map e1820 ∈ sys blocks :=
  stableOf e1820 (by decide +kernel)
theorem c1820 : Clause (A R) 4 34359738368 :=
  Best.first h e1820 stable1820 35 4 34359738368 (by unfold carries; decide +kernel)
omit h in
private def e1821 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1821 : ∀ x ∈ sys blocks, x.map e1821 ∈ sys blocks :=
  stableOf e1821 (by decide +kernel)
theorem c1821 : Clause (A R) 4 549755813888 :=
  Best.first h e1821 stable1821 39 4 549755813888 (by unfold carries; decide +kernel)
omit h in
private def e1822 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1822 : ∀ x ∈ sys blocks, x.map e1822 ∈ sys blocks :=
  stableOf e1822 (by decide +kernel)
theorem c1822 : Clause (A R) 4 1099511627776 :=
  Best.first h e1822 stable1822 40 4 1099511627776 (by unfold carries; decide +kernel)
omit h in
private def e1823 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1823 : ∀ x ∈ sys blocks, x.map e1823 ∈ sys blocks :=
  stableOf e1823 (by decide +kernel)
theorem c1823 : Clause (A R) 4 4398046511104 :=
  Best.first h e1823 stable1823 42 4 4398046511104 (by unfold carries; decide +kernel)
omit h in
private def e1824 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1824 : ∀ x ∈ sys blocks, x.map e1824 ∈ sys blocks :=
  stableOf e1824 (by decide +kernel)
theorem c1824 : Clause (A R) 4 8796093022208 :=
  Best.first h e1824 stable1824 43 4 8796093022208 (by unfold carries; decide +kernel)
omit h in
private def e1825 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1825 : ∀ x ∈ sys blocks, x.map e1825 ∈ sys blocks :=
  stableOf e1825 (by decide +kernel)
theorem c1825 : Clause (A R) 4 70368744177664 :=
  Best.first h e1825 stable1825 46 4 70368744177664 (by unfold carries; decide +kernel)
omit h in
private def e1826 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1826 : ∀ x ∈ sys blocks, x.map e1826 ∈ sys blocks :=
  stableOf e1826 (by decide +kernel)
theorem c1826 : Clause (A R) 4 140737488355328 :=
  Best.first h e1826 stable1826 47 4 140737488355328 (by unfold carries; decide +kernel)
omit h in
private def e1827 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1827 : ∀ x ∈ sys blocks, x.map e1827 ∈ sys blocks :=
  stableOf e1827 (by decide +kernel)
theorem c1827 : Clause (A R) 2305843009213693956 4611686018427387904 :=
  Best.second h e1827 stable1827 62 2305843009213693956 4611686018427387904 (by unfold carries; decide +kernel)
end EFL13M33Three.Vacancy.R65
