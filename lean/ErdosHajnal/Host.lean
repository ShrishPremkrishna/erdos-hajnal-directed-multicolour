import ErdosHajnal.ConstructionStatement
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
# The labelling given by words, roles and symbols (Section 2 of the paper)
-/

open Finset

namespace ErdosHajnal

namespace Labelling

variable {s : ℕ} {bar : Fin s → Fin s} {V V' : Type*}

theorem label_ne {G : Labelling bar V} {x y : V} (h : G.label x y ≠ none) : x ≠ y := by
  rintro rfl; exact h (G.loopless x)

theorem ne_none_symm {G : Labelling bar V} {x y : V} (h : G.label x y ≠ none) :
    G.label y x ≠ none := by
  rw [G.symm]
  simpa using h

/-- Restriction to a subset of the points. -/
def restrict (G : Labelling bar V) (f : V' ↪ V) : Labelling bar V' where
  label x y := G.label (f x) (f y)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

/-- No three different points have labels on all three pairs. -/
def IsTriangleFree (G : Labelling bar V) : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    ¬ (G.label x y ≠ none ∧ G.label y z ≠ none ∧ G.label x z ≠ none)

/-- For every clique with at least three points, given as an injective family, there is a proper subset
with at least two points that looks the same from every point outside. -/
def HasHomogeneous (G : Labelling bar V) : Prop :=
  ∀ (k : ℕ) (x : Fin k → V), 3 ≤ k → (∀ a b, a ≠ b → G.label (x a) (x b) ≠ none) →
    ∃ U : Finset (Fin k), 1 < #U ∧ U ≠ univ ∧
      ∀ z ∉ U, ∀ a ∈ U, ∀ b ∈ U, G.label (x a) (x z) = G.label (x b) (x z)

/-- Every set of at least `n` points contains an induced copy of `Q`: some injective map of the points
of `Q` into the set preserves labels and missing labels. -/
def IsFull {q : ℕ} (G : Labelling bar V) (Q : Labelling bar (Fin q)) (n : ℕ) : Prop :=
  ∀ A : Finset V, n ≤ #A → ∃ x : Fin q → V, Function.Injective x ∧ (∀ a, x a ∈ A) ∧
    ∀ a b, G.label (x a) (x b) = Q.label a b

theorem HasHomogeneous.restrict {G : Labelling bar V} (h : G.HasHomogeneous) (f : V' ↪ V) :
    (G.restrict f).HasHomogeneous := fun k x hk hx => h k (fun a => f (x a)) hk hx

theorem IsFull.restrict {q n : ℕ} {G : Labelling bar V} {Q : Labelling bar (Fin q)}
    (h : G.IsFull Q n) (f : V' ↪ V) : (G.restrict f).IsFull Q n := fun A hA => by
  obtain ⟨x, h0, h1, h2⟩ := h (A.map f) (by rwa [card_map])
  choose y hy hyx using fun a => mem_map.1 (h1 a)
  refine ⟨y, fun a b hab => h0 (by rw [← hyx, ← hyx, hab]), hy, fun a b => ?_⟩
  change G.label (f (y a)) (f (y b)) = _
  rw [hyx, hyx, h2]

end Labelling

section
variable {s q L : ℕ} {bar : Fin s → Fin s} {V X : Type*} [DecidableEq X]

/-- The positions in which two words agree. -/
def agree (b : V → Fin L → X) (x y : V) : Finset (Fin L) := {i | b x i = b y i}

theorem mem_agree {b : V → Fin L → X} {x y : V} {i : Fin L} : i ∈ agree b x y ↔ b x i = b y i := by
  simp [agree]

theorem agree_comm (b : V → Fin L → X) (x y : V) : agree b x y = agree b y x := by
  ext i; rw [mem_agree, mem_agree, eq_comm]

open Classical in
/-- The labelling (1) of the paper. -/
noncomputable def hostLabel (hbar : Function.Involutive bar) (Q : Labelling bar (Fin q))
    (b : V → Fin L → X) (ρ : Finset (Fin L) → V → Fin q) (ξ : Fin L → X → V → Fin s) :
    Labelling bar V where
  label x y := (Q.label (ρ (agree b x y) x) (ρ (agree b x y) y)).filter fun σ =>
    ∀ i ∉ agree b x y, ξ i (b x i) y = σ ∧ ξ i (b y i) x = bar σ
  symm x y := by
    rw [agree_comm b y x, Q.symm (ρ (agree b x y) x)]
    rcases Q.label (ρ (agree b x y) x) (ρ (agree b x y) y) with _ | σ
    · rfl
    · by_cases h : ∀ i ∉ agree b x y, ξ i (b x i) y = σ ∧ ξ i (b y i) x = bar σ
      · have h' : ∀ i ∉ agree b x y, ξ i (b y i) x = bar σ ∧ ξ i (b x i) y = bar (bar σ) :=
          fun i hi => ⟨(h i hi).2, by rw [hbar σ]; exact (h i hi).1⟩
        rw [Option.map_some, Option.filter_some, Option.filter_some, ite_eq_left (by simpa using h'),
          ite_eq_left (by simpa using h), Option.map_some]
      · have h' : ¬ ∀ i ∉ agree b x y, ξ i (b y i) x = bar σ ∧ ξ i (b x i) y = bar (bar σ) :=
          fun h' => h fun i hi => ⟨by rw [(h' i hi).2, hbar σ], (h' i hi).1⟩
        rw [Option.map_some, Option.filter_some, Option.filter_some,
          ite_eq_right (by simpa using h'), ite_eq_right (by simpa using h), Option.map_none]
  loopless x := by rw [Q.loopless]; rfl

variable {hbar : Function.Involutive bar} {Q : Labelling bar (Fin q)} {b : V → Fin L → X}
  {ρ : Finset (Fin L) → V → Fin q} {ξ : Fin L → X → V → Fin s}

theorem hostLabel_eq_some {x y : V} {σ : Fin s} :
    (hostLabel hbar Q b ρ ξ).label x y = some σ ↔
      Q.label (ρ (agree b x y) x) (ρ (agree b x y) y) = some σ ∧
        ∀ i ∉ agree b x y, ξ i (b x i) y = σ ∧ ξ i (b y i) x = bar σ := by
  classical
  simp only [hostLabel, Option.filter_eq_some_iff, decide_eq_true_eq]

/-- Lemma 2.1: cliques have homogeneous subsets. -/
theorem hostLabel_homogeneous (hQ : Q.IsTriangleFree) :
    (hostLabel hbar Q b ρ ξ).HasHomogeneous := by
  intro k x hk hx
  by_contra hno
  push Not at hno
  have lab : ∀ a c, a ≠ c → ∃ σ, (hostLabel hbar Q b ρ ξ).label (x a) (x c) = some σ :=
    fun a c hac => Option.ne_none_iff_exists'.1 (hx a c hac)
  -- the points with one letter in one position look the same from outside
  have same : ∀ i v z, b (x z) i ≠ v → ∀ a, b (x a) i = v →
      (hostLabel hbar Q b ρ ξ).label (x a) (x z) = some (ξ i v (x z)) := by
    intro i v z hz a ha
    have hne : a ≠ z := by rintro rfl; exact hz ha
    obtain ⟨σ, hσ⟩ := lab a z hne
    have h := (hostLabel_eq_some.1 hσ).2 i (fun h => hz ((mem_agree.1 h).symm.trans ha))
    rw [hσ, ← h.1, ha]
  -- so in every position the letters are all equal or pairwise different
  have dich : ∀ i a c, a ≠ c → b (x a) i = b (x c) i → ∀ d, b (x d) i = b (x a) i := by
    intro i a c hac hb d
    by_contra hd
    obtain ⟨z, hz, u, hu, u', hu', hne⟩ := hno {e | b (x e) i = b (x a) i}
      (one_lt_card.2 ⟨a, by simp, c, by simp [hb], hac⟩)
      (fun h => hd (by have := mem_univ d; rw [← h] at this; simpa using this))
    simp only [mem_filter, mem_univ, true_and] at hz hu hu'
    exact hne ((same i _ z hz u hu).trans (same i _ z hz u' hu').symm)
  -- hence all pairs agree in the same set of positions
  let e : Fin 3 → Fin k := fun j => ⟨j, by omega⟩
  have he : ∀ j j', j ≠ j' → e j ≠ e j' := fun j j' h h' => h (by simpa [e, Fin.ext_iff] using h')
  set S := agree b (x (e 0)) (x (e 1)) with hS
  have hSall : ∀ a c, a ≠ c → agree b (x a) (x c) = S := by
    intro a c hac
    ext i
    rw [hS, mem_agree, mem_agree]
    constructor
    · intro h
      have := dich i a c hac h
      exact (this _).trans (this _).symm
    · intro h
      have := dich i _ _ (he 0 1 (by decide)) h
      exact (this _).trans (this _).symm
  have role : ∀ a c, a ≠ c → Q.label (ρ S (x a)) (ρ S (x c)) ≠ none := by
    intro a c hac
    obtain ⟨σ, hσ⟩ := lab a c hac
    have := (hostLabel_eq_some.1 hσ).1
    rw [hSall a c hac] at this
    rw [this]; simp
  have r01 := role _ _ (he 0 1 (by decide))
  have r12 := role _ _ (he 1 2 (by decide))
  have r02 := role _ _ (he 0 2 (by decide))
  exact hQ _ _ _ (Labelling.label_ne r01) (Labelling.label_ne r12) (Labelling.label_ne r02)
    ⟨r01, r12, r02⟩

/-- A family as in `ConstructionTheorem` is an induced copy of the template. -/
theorem hostLabel_copy {S : Finset (Fin L)} {x : Fin q → V} (h1 : ∀ a, ρ S (x a) = a)
    (h2 : ∀ a a', a ≠ a' → ∀ i, b (x a) i = b (x a') i ↔ i ∈ S)
    (h3 : ∀ a a' σ, Q.label a a' = some σ → ∀ i ∉ S, ξ i (b (x a) i) (x a') = σ) (a a' : Fin q) :
    (hostLabel hbar Q b ρ ξ).label (x a) (x a') = Q.label a a' := by
  rcases eq_or_ne a a' with rfl | hne
  · rw [Labelling.loopless, Labelling.loopless]
  have hS : agree b (x a) (x a') = S := by
    ext i; rw [mem_agree]; exact h2 a a' hne i
  rcases hl : Q.label a a' with _ | σ
  · by_contra hc
    obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 hc
    have := (hostLabel_eq_some.1 hσ).1
    rw [hS, h1, h1, hl] at this
    exact absurd this (by simp)
  · rw [hostLabel_eq_some, hS, h1, h1]
    refine ⟨hl, fun i hi => ⟨h3 a a' σ hl i hi, h3 a' a (bar σ) ?_ i hi⟩⟩
    rw [Q.symm a a', hl]; rfl

end

/-- **Theorem 1.3**, for templates with at least two points and at least one kind of label. -/
theorem exists_labelling (hcon : ConstructionTheorem) {s q : ℕ} {bar : Fin s → Fin s}
    (hbar : Function.Involutive bar) (Q : Labelling bar (Fin q)) (hQ : Q.IsTriangleFree)
    (hs : 1 ≤ s) (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ (N : ℕ) (G : Labelling bar (Fin N)),
      Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N ∧ G.IsFull Q n ∧
        G.HasHomogeneous := by
  obtain ⟨c, hc, hev⟩ := hcon s q bar Q hs hq
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n ⟨N, L, m, b, ρ, ξ, hN, h⟩
  refine ⟨N, hostLabel hbar Q b ρ ξ, hN, fun A hA => ?_, hostLabel_homogeneous hQ⟩
  obtain ⟨B, hB, hBn⟩ := exists_subset_card_eq hA
  obtain ⟨S, x, h1, h2, h3⟩ := h B hBn
  exact ⟨x, fun a a' haa => by rw [← (h1 a).2, ← (h1 a').2, haa], fun a => hB (h1 a).1,
    hostLabel_copy (fun a => (h1 a).2) h2 h3⟩

end ErdosHajnal
