# Lean proof

Lean 4 and Mathlib v4.37.0-rc2. This proves Theorems 1.1, 1.2 and 1.3 of the [paper](../paper/sharp.pdf), both the upper and the lower bounds.

## What is trusted

The definitions in [Statement.lean](ErdosHajnal/Statement.lean), the Lean kernel and Mathlib. For Theorem 1.3 also the definitions of `Labelling`,
`IsTriangleFree`, `IsFull` and `HasHomogeneous`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry`, no added axiom and no `native_decide`. No published theorem is assumed.

Theorem 1.3 is stated for templates with at least two points and at least one kind of label.

## Files

| File | Contents | Paper |
|---|---|---|
| `Statement` | Theorems 1.1 and 1.2, definitions only | Section 1 |
| `ConstructionStatement` | The random part, definitions only | Section 2 |
| `Host` | The labelling, and why cliques have homogeneous subsets | Section 2, Lemma 2.1 |
| `Construction/Dependency`, `Construction/Comparison` | A correlation inequality, and the choice of the symbols | Section 3 |
| `Construction/Counting`, `Construction/Words` | The choice of the words | Section 4 |
| `Construction/Spread`, `Construction/Extraction` | Many spread sets | Section 5 |
| `Construction/Roles`, `ConstructionProof` | The roles, the parameters and the end of the proof | Section 6 |
| `Cut` | Lower bounds: a sparse pair and halving | Section 7 |
| `Rates` | From n to N | Sections 1 and 7 |
| `Directed`, `Multicolour`, `Main` | The theorems | Section 1 |
| `Audit` | Prints the statements and the axioms | |

The formal proof has the same steps as the paper. It proves its own correlation inequality instead of citing Suen's, counts predicted
positions of a word instead of hits with disjoint supports, takes the words distinct, and uses other parameters.

## Check

With a prebuilt Mathlib, `check.sh` makes a clean build with warnings as errors and compares the statements and axioms with
[audit.txt](audit.txt). `recheck.sh` then replays every declaration in a fresh kernel, one module at a time.

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./recheck.sh
```

Without a prebuilt Mathlib, `lake exe cache get && lake build`.
