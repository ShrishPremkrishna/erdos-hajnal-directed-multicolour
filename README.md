# The directed and multicolour Erdős–Hajnal problems

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 7 pages)](paper/sharp.pdf) · [LaTeX source](paper/sharp.tex) · [Lean proof](lean/README.md)

**What was known.** Sepehr Hajebi [disproved](https://arxiv.org/abs/2612.06264) both conjectures in December 2026: for every tournament that is not transitive, and for exactly which patterns with four or more colours; those examples
have N vertices and only allow sets of size exp((log N)^a) for a power a < 1 (3/4 for the cyclic triangle, 9/10 for the rainbow triangle), while the classical argument of Erdős and Hajnal always gives sets of size exp(c √(log N)).

**What this adds.** A different, shorter construction for the same patterns brings the upper bound down to exp(C √(log N log log N)), so the right power of log N is 1/2. The remaining factor √(log log N) in the exponent is open.

| Result | Paper | Lean theorem | Lean statement |
|---|---|---|---|
| Tournaments in digraphs, both bounds | Theorem 1.1 | `directedTheorem` | `DirectedTheorem` in [Statement.lean](lean/ErdosHajnal/Statement.lean) |
| Edge colourings, both bounds | Theorem 1.2 | `multicolourTheorem` | `MulticolourTheorem`, same file |
| The construction | Theorem 1.3 | `hostTheorem` | in [Main.lean](lean/ErdosHajnal/Main.lean) |
| Its random part | Sections 3 to 6 | `constructionTheorem` | `ConstructionTheorem` in [ConstructionStatement.lean](lean/ErdosHajnal/ConstructionStatement.lean) |

The two statement files have definitions only.
More on the proof and how to check it: [lean/README.md](lean/README.md).

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote
the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` is under the [MIT license](lean/LICENSE).
