module
public import EFL13.M33Three.FiveRes65Leader0002

@[expose] public section
namespace EFL13M33Three.Vacancy.R65
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {R : Rows} (h : Case R)
include h
omit h in
private def e1828 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 7 | _ => 6,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1828 : ∀ x ∈ sys blocks, x.map e1828 ∈ sys blocks :=
  stableOf e1828 (by decide +kernel)
theorem c1828 : Clause (A R) 2305843009213693952 36893488147419103232 :=
  Best.second h e1828 stable1828 65 2305843009213693952 36893488147419103232 (by unfold carries; decide +kernel)
omit h in
private def e1829 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 7 | _ => 6,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1829 : ∀ x ∈ sys blocks, x.map e1829 ∈ sys blocks :=
  stableOf e1829 (by decide +kernel)
theorem c1829 : Clause (A R) 2305843009213693956 73786976294838206464 :=
  Best.second h e1829 stable1829 66 2305843009213693956 73786976294838206464 (by unfold carries; decide +kernel)
omit h in
private def e1830 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1830 : ∀ x ∈ sys blocks, x.map e1830 ∈ sys blocks :=
  stableOf e1830 (by decide +kernel)
theorem c1830 : Clause (A R) 2305843009213693956 1180591620717411303424 :=
  Best.second h e1830 stable1830 70 2305843009213693956 1180591620717411303424 (by unfold carries; decide +kernel)
omit h in
private def e1831 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1831 : ∀ x ∈ sys blocks, x.map e1831 ∈ sys blocks :=
  stableOf e1831 (by decide +kernel)
theorem c1831 : Clause (A R) 2305843009213693956 2361183241434822606848 :=
  Best.second h e1831 stable1831 71 2305843009213693956 2361183241434822606848 (by unfold carries; decide +kernel)
omit h in
private def e1832 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 7 | _ => 6,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1832 : ∀ x ∈ sys blocks, x.map e1832 ∈ sys blocks :=
  stableOf e1832 (by decide +kernel)
theorem c1832 : Clause (A R) 2305843009213693956 18889465931478580854784 :=
  Best.second h e1832 stable1832 74 2305843009213693956 18889465931478580854784 (by unfold carries; decide +kernel)
omit h in
private def e1833 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 7 | _ => 6,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1833 : ∀ x ∈ sys blocks, x.map e1833 ∈ sys blocks :=
  stableOf e1833 (by decide +kernel)
theorem c1833 : Clause (A R) 2305843009213693956 37778931862957161709568 :=
  Best.second h e1833 stable1833 75 2305843009213693956 37778931862957161709568 (by unfold carries; decide +kernel)
omit h in
private def e1834 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1834 : ∀ x ∈ sys blocks, x.map e1834 ∈ sys blocks :=
  stableOf e1834 (by decide +kernel)
theorem c1834 : Clause (A R) 2305843009213693956 302231454903657293676544 :=
  Best.second h e1834 stable1834 78 2305843009213693956 302231454903657293676544 (by unfold carries; decide +kernel)
omit h in
private def e1835 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1835 : ∀ x ∈ sys blocks, x.map e1835 ∈ sys blocks :=
  stableOf e1835 (by decide +kernel)
theorem c1835 : Clause (A R) 2305843009213693956 604462909807314587353088 :=
  Best.second h e1835 stable1835 79 2305843009213693956 604462909807314587353088 (by unfold carries; decide +kernel)
end EFL13M33Three.Vacancy.R65
