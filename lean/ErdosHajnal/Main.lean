import ErdosHajnal.ConstructionProof
import ErdosHajnal.Directed
import ErdosHajnal.Multicolour

/-!
# The theorems of the paper
-/

namespace ErdosHajnal

/-- **Theorem 1.3**, for templates with at least two points and at least one kind of label. -/
theorem hostTheorem {s q : ℕ} {bar : Fin s → Fin s} (hbar : Function.Involutive bar)
    (Q : Labelling bar (Fin q)) (hQ : Q.IsTriangleFree) (hs : 1 ≤ s) (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ (N : ℕ) (G : Labelling bar (Fin N)),
      Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N ∧ G.IsFull Q n ∧
        G.HasHomogeneous :=
  exists_labelling constructionTheorem hbar Q hQ hs hq

/-- **Theorem 1.1.** -/
theorem directedTheorem : DirectedTheorem := directed_theorem constructionTheorem

/-- **Theorem 1.2.** -/
theorem multicolourTheorem : MulticolourTheorem := multicolour_theorem constructionTheorem

end ErdosHajnal
