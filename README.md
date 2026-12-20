# The Erdős–Faber–Lovász conjecture for thirteen cliques of order thirteen

This Lean 4 development proves the case n = 13 of [Erdős problem 19](https://www.erdosproblems.com/19). It makes no claim for other orders.

## Statement

Take thirteen sets of thirteen vertices covering a vertex type. Two different sets share at most one vertex. Join two distinct vertices whenever a set contains both. The resulting graph has chromatic number exactly thirteen.

```lean
theorem Erdos19.erdos_19.variants.thirteen :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13
```

[Challenge.lean](Challenge.lean) gives the definitions and the open statement. [Solution.lean](Solution.lean) proves it. The comparison target in [comparator.json](comparator.json) is this single theorem, with only `propext`, `Quot.sound` and `Classical.choice` permitted. The vertex type is in universe zero as in the source statement. The configuration supplies all the hypotheses. There is no assumption about the results of a search, a catalogue or an external solver.

## How to read the proof

1. Each clique gives the lower bound. For the upper bound [the configuration lemmas](EFL13/Configuration.lean) reduce the problem to colouring shared vertices. Once those are coloured, each remaining vertex belongs to just one clique. In each clique the unused colours suffice for all its remaining vertices.
2. Associate each shared vertex with the set of indices of cliques containing it. These sets are lines on thirteen points. A pair of indices occurs together at most once because two cliques share at most one vertex. Intersecting lines must receive different colours. Adding a two-point line for every uncovered pair gives a linear space. A colouring restricts to the original lines.
3. Structural reductions split the linear spaces by their line counts and line sizes. Finite tables and certificate trees encode case splits and colouring data inside Lean. The imported proofs establish coverage as well as the validity of the certificates. The certificate generators are unnecessary for checking the proof.
4. [The final reduction](EFL13/M33Three/ReciprocalTwoBatchAfterEven.lean) lists ten remaining profiles in `exactTen`. They have one four-point line and odd line counts from 39 through 57. Its `graphTen` takes their solution as a premise. [The companion proof](EFL13/M33Three/ReciprocalTwoBatchLongOddViaMixed.lean) supplies `checkedOddMixed` using verified tables and mixed cases. [Solution.lean](Solution.lean) applies the former to the latter, discharging that premise.

## Sources and scope

The statement specialises `erdos_19` in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/19.lean). The challenge copies the configuration and graph definitions. The solution also uses shared-vertex lemmas from that file. Imports differ and category annotations are omitted. The original copyright notices are retained.

The proof of the fixed-order result was developed here. To the author's knowledge this is the first proof for n = 13. The search dates, sources and limitations are recorded in [formalization.yaml](formalization.yaml). Prior results include n ≤ 12 (Romero and Alonso-Pecina, 2014) and all sufficiently large n ([Kang et al.](https://arxiv.org/abs/2101.04698)). For n = 13, Theorem 14 of [Kirchweger, Peitl and Szeider](https://doi.org/10.4230/LIPIcs.SAT.2023.13) addresses the reduced cases with 13–32 or 55–78 lines. The present proof covers the full range in Lean. It does not import the earlier computations or the related formalisation for n ≤ 10 ([PALOMAR-2026-11-28-000067](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000067)).

## Production and review

Under Roel Schuurkes's direction, Codex, Claude Code Desktop, Antigravity and Cursor contributed reductions, Lean code, certificate generation and cross-checks. Most files contain generated certificates. The named author takes responsibility for the content. The recorded agent review does not imply independent human review.

## Reproduction

Use Lean 4.37.1 and the dependency revisions in [lake-manifest.json](lake-manifest.json). From the repository root run

```sh
lake exe cache get
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
```

The challenge intentionally has a placeholder. The final command reports the axioms of the proved theorem. The 39,718 Lean files include the challenge. This revision changes only local elaboration limits in six proofs and the build environment. The challenge, theorem and allowed axioms are unchanged.

For orientation, a clean server build of the preceding revision on Lean 4.38.0-rc1 took 2 h 16 min with 24 logical CPUs available to the build. Export and kernel replay are additional steps. The solution export was about 14.26 GB and its exporter peaked at 35.2 GiB RSS. The separate con-ron run with 16 workers accepted 5,427,317 declarations in verified mode. These measurements concern the earlier revision only. The 4.37.1 build completed on a private server and the final theorem reported the three allowed axioms. Palomar runs its own workflow.

## Licence

[Apache-2.0](LICENSE), including the material adapted from Formal Conjectures.
