# Partial results on the Černý conjecture

The full conjecture remains open. A strongly connected synchronizing automaton on $n \ge 3$ states has a reset word of length at most $3n-5$ whenever it admits an invariant, separating family of pairwise compatible splits.

A split partitions the state set into two nonempty sides. Two splits are compatible when one of the four intersections of their sides is empty. The family separates states when some split distinguishes each pair. Invariance means that pulling a side back under a letter gives a side in the family, the empty set, or the full state set.

To prove the bound, orient the splits away from a fixed state. Their oriented sides form a laminar family. A minimal member must be a singleton, since otherwise a cut separating two of its points would yield a strictly smaller member. A shortest backward path from the singleton sides to the full set uses each intermediate side at most once. At most $3n-6$ nonsingleton sides can occur.

| Lean file | Results | Audited declarations |
| --- | --- | ---: |
| [CernyStoppingImages.lean](CernyStoppingImages.lean) | The compatible-split bound, two circular-interval criteria for the Černý bound, and a bound combining forward images with backward preimages. Search for `reset_with_compatible_cuts` and `reset_from_stopping_images`. | 15 |
| [CernyProgress.lean](CernyProgress.lean) | Earlier reductions, family-specific reset bounds and obstructions to candidate arguments. | 823 |
| [CernyHistogramInterpolation.lean](CernyHistogramInterpolation.lean) | Finite-difference lemmas for polynomial tests of state occupancies. | 5 |

The 843 named declarations were checked locally with Lean 4.33.1 and [the project’s pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Each file ends with the corresponding `#print axioms` queries. Each query reported only standard Lean axioms drawn from `propext`, `Classical.choice` and `Quot.sound`.

To reproduce a check, run the following from a built checkout of that formal-conjectures revision, replacing the file path with the path to the downloaded proof.

```sh
lake env lean /path/to/CernyStoppingImages.lean
```

The forward and backward bounds still depend on the automaton's split structure. An unconditional bound of $(n-1)^2$ for arbitrary synchronizing automata remains to be proved.
