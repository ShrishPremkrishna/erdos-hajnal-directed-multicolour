# The directed and multicolour Erdős–Hajnal problems

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 8 pages)](paper/sharp.pdf) · [LaTeX source](paper/sharp.tex) · [Lean proof](lean/README.md)

**What was known.** In December 2026 Sepehr Hajebi [disproved](https://arxiv.org/abs/2612.06264) the directed and the multicolour versions of the Erdős–Hajnal conjecture.
The directed version fails for every tournament that is not transitive. For four or more colours Hajebi determined exactly which coloured patterns violate the
multicolour version: those that contain a rainbow triangle or a double path. In these examples on N vertices, the sets in question (acyclic sets, or sets that miss a colour)
have size at most exp(O((log N)^a)) for a power a < 1, which one can read off from the theorems there: for instance 3/4 for the cyclic triangle and 9/10 for the rainbow triangle. The bound for the cyclic triangle is also stated in a [note of December 6](https://github.com/Dugongue/MathProofs/blob/3b266bb0ac9f5de60b8683f2052ce3d954635e60/DecemberOverallProofs/ConvexShatteringAndDirectedGirth.md) by Dugongue, which extends it to oriented graphs of larger directed girth. For three colours and the double path, lefttosolve2 posted a [Lean disproof](https://github.com/lefttosolve2/open-math-agents/blob/23ea7590e1/proofs/opg-multicolour-erdos-hajnal-conjecture.lean) of the multicolour version on December 9, following Hajebi's method. The classical argument of Erdős and Hajnal always gives sets of size exp(c √(log N)).

**What this adds.** A different construction, built on the same templates, brings the upper bound down to exp(C √(log N log log N)). So the right power of log N is 1/2.
The remaining factor √(log log N) in the exponent is open.

**What is formal.** Lean proves the three theorems below as they are stated in the paper, Theorem 1.3 for templates with at least two points and at least one kind of label.
Theorem 1.2 is about patterns that contain a rainbow triangle or a double path. That no other pattern violates the multicolour conjecture for four or more colours is quoted from Hajebi and is not part of the formal proof.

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
