module
public import EFL13.M33Three.FiveRes65Leader0000

@[expose] public section
namespace EFL13M33Three.Vacancy.R65
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {R : Rows} (h : Case R)
include h
omit h in
private def e1812 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1812 : ∀ x ∈ sys blocks, x.map e1812 ∈ sys blocks :=
  stableOf e1812 (by decide +kernel)
theorem c1812 : Clause (A R) 4 524288 :=
  Best.first h e1812 stable1812 19 4 524288 (by unfold carries; decide +kernel)
omit h in
private def e1813 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1813 : ∀ x ∈ sys blocks, x.map e1813 ∈ sys blocks :=
  stableOf e1813 (by decide +kernel)
theorem c1813 : Clause (A R) 4 4194304 :=
  Best.first h e1813 stable1813 22 4 4194304 (by unfold carries; decide +kernel)
omit h in
private def e1814 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1814 : ∀ x ∈ sys blocks, x.map e1814 ∈ sys blocks :=
  stableOf e1814 (by decide +kernel)
theorem c1814 : Clause (A R) 4 8388608 :=
  Best.first h e1814 stable1814 23 4 8388608 (by unfold carries; decide +kernel)
omit h in
private def e1815 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1815 : ∀ x ∈ sys blocks, x.map e1815 ∈ sys blocks :=
  stableOf e1815 (by decide +kernel)
theorem c1815 : Clause (A R) 4 134217728 :=
  Best.first h e1815 stable1815 27 4 134217728 (by unfold carries; decide +kernel)
omit h in
private def e1816 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1816 : ∀ x ∈ sys blocks, x.map e1816 ∈ sys blocks :=
  stableOf e1816 (by decide +kernel)
theorem c1816 : Clause (A R) 4 268435456 :=
  Best.first h e1816 stable1816 28 4 268435456 (by unfold carries; decide +kernel)
omit h in
private def e1817 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1817 : ∀ x ∈ sys blocks, x.map e1817 ∈ sys blocks :=
  stableOf e1817 (by decide +kernel)
theorem c1817 : Clause (A R) 4 1073741824 :=
  Best.first h e1817 stable1817 30 4 1073741824 (by unfold carries; decide +kernel)
omit h in
private def e1818 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1818 : ∀ x ∈ sys blocks, x.map e1818 ∈ sys blocks :=
  stableOf e1818 (by decide +kernel)
theorem c1818 : Clause (A R) 4 2147483648 :=
  Best.first h e1818 stable1818 31 4 2147483648 (by unfold carries; decide +kernel)
omit h in
private def e1819 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 7 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1819 : ∀ x ∈ sys blocks, x.map e1819 ∈ sys blocks :=
  stableOf e1819 (by decide +kernel)
theorem c1819 : Clause (A R) 4 17179869184 :=
  Best.first h e1819 stable1819 34 4 17179869184 (by unfold carries; decide +kernel)
end EFL13M33Three.Vacancy.R65
