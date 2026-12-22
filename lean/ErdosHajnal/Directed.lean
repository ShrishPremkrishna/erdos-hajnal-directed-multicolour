import ErdosHajnal.Statement
import ErdosHajnal.Rates
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# The directed theorem
-/

open Finset Filter Real

namespace ErdosHajnal

namespace DiGraph

variable {V W : Type*}

theorem IsAcyclicOn.mono {D : DiGraph V} {S T : Finset V} (hS : D.IsAcyclicOn S)
    (h : T ⊆ S) : D.IsAcyclicOn T := fun x hx => by
  have hle : (fun u v => u ∈ T ∧ v ∈ T ∧ D.Arc u v) ≤ fun u v => u ∈ S ∧ v ∈ S ∧ D.Arc u v :=
    fun _ _ h' => ⟨h h'.1, h h'.2.1, h'.2.2⟩
  exact hS x (Relation.TransGen.mono hle _ _ hx)

theorem isAcyclicOn_empty (D : DiGraph V) : D.IsAcyclicOn ∅ := fun x hx => by
  obtain ⟨y, h, -⟩ := Relation.TransGen.head'_iff.1 hx
  exact absurd h.1 (notMem_empty x)

theorem isAcyclicOn_singleton (D : DiGraph V) (a : V) : D.IsAcyclicOn {a} := fun x hx => by
  obtain ⟨y, h, -⟩ := Relation.TransGen.head'_iff.1 hx
  obtain ⟨h1, h2, h3⟩ := h
  rw [mem_singleton] at h1 h2
  subst h1; subst h2
  exact D.irrefl _ h3

/-- Two acyclic sets with no arc from the first to the second. -/
theorem IsAcyclicOn.union [DecidableEq V] {D : DiGraph V} {S T : Finset V}
    (hS : D.IsAcyclicOn S) (hT : D.IsAcyclicOn T) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ D.Arc x y) :
    D.IsAcyclicOn (S ∪ T) := by
  -- a walk that starts in `S` stays in `S`
  have stay : ∀ {x y}, Relation.TransGen (fun u v => u ∈ S ∪ T ∧ v ∈ S ∪ T ∧ D.Arc u v) x y →
      x ∈ S → y ∈ S ∧ Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ D.Arc u v) x y := by
    intro x y hxy hx
    induction hxy with
    | single h1 =>
      have hy := (mem_union.1 h1.2.1).resolve_right fun hy => h _ hx _ hy h1.2.2
      exact ⟨hy, .single ⟨hx, hy, h1.2.2⟩⟩
    | tail _ h1 ih =>
      obtain ⟨hb, ih⟩ := ih
      have hy := (mem_union.1 h1.2.1).resolve_right fun hy => h _ hb _ hy h1.2.2
      exact ⟨hy, ih.tail ⟨hb, hy, h1.2.2⟩⟩
  intro x hx
  by_cases hxS : x ∈ S
  · exact hS x (stay hx hxS).2
  · -- otherwise the walk never meets `S`
    have avoid : ∀ {y z}, Relation.TransGen (fun u v => u ∈ S ∪ T ∧ v ∈ S ∪ T ∧ D.Arc u v) y z →
        z ∉ S → Relation.TransGen (fun u v => u ∈ T ∧ v ∈ T ∧ D.Arc u v) y z := by
      intro y z hyz hz
      induction hyz using Relation.TransGen.head_induction_on with
      | single h1 =>
        have hy : _ ∉ S := fun hy => hz (stay (.single h1) hy).1
        exact .single ⟨(mem_union.1 h1.1).resolve_left hy, (mem_union.1 h1.2.1).resolve_left hz,
          h1.2.2⟩
      | head h1 h2 ih =>
        have hb : _ ∉ S := fun hb => hz (stay h2 hb).1
        have ha : _ ∉ S := fun ha => hz (stay (.head h1 h2) ha).1
        exact .head ⟨(mem_union.1 h1.1).resolve_left ha, (mem_union.1 h1.2.1).resolve_left hb,
          h1.2.2⟩ ih
    exact hT x (avoid hx hxS)

/-- The lower bound, for every finite oriented graph `H` with a point. -/
theorem exists_acyclic (W : Type) [Finite W] [Nonempty W] (H : DiGraph W) (hH : H.IsOriented) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ D : DiGraph (Fin N), ¬ D.Contains H →
      ∃ A : Finset (Fin N), D.IsAcyclicOn A ∧ exp (c * √(log N)) ≤ #A := by
  classical
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  obtain ⟨c, hc, hev⟩ := exists_large_good (L := Bool) 1 (Nat.card W) Nat.card_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with N hN D hD
  obtain ⟨-, S, hS, hcard⟩ := hN
    (fun l x y => (l = true ∧ D.Arc x y) ∨ (l = false ∧ D.Arc y x))
    (fun _ A => D.IsAcyclicOn A) (fun _ => 0) (fun i j => decide (H.Arc (e.symm i) (e.symm j)))
    (fun _ => D.isAcyclicOn_empty) (fun _ x => D.isAcyclicOn_singleton x)
    (fun l S T hS hT h => by
      cases l with
      | true => exact hS.union hT fun x hx y hy hxy => h x hx y hy (Or.inl ⟨rfl, hxy⟩)
      | false =>
        rw [union_comm]
        exact hT.union hS fun x hx y hy hxy => h y hy x hx (Or.inr ⟨rfl, hxy⟩))
    (fun ⟨x, hx⟩ => hD (by
      have hne : ∀ i j, i < j → x i ≠ x j := fun i j hij h => by
        rcases hx i j hij with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h] at h1 <;> exact D.irrefl _ h1
      refine ⟨⟨fun w => x (e w), fun u v huv => ?_⟩, fun u v huv => ?_⟩
      · rcases lt_trichotomy (e u) (e v) with h | h | h
        · exact absurd huv (hne _ _ h)
        · exact e.injective h
        · exact absurd huv.symm (hne _ _ h)
      · change D.Arc (x (e u)) (x (e v))
        rcases lt_trichotomy (e u) (e v) with h | h | h
        · rcases hx _ _ h with ⟨-, h1⟩ | ⟨h2, -⟩
          · exact h1
          · simp [huv] at h2
        · exact absurd (e.injective h ▸ huv) (H.irrefl _)
        · rcases hx _ _ h with ⟨h2, -⟩ | ⟨-, h1⟩
          · simp [hH _ _ huv] at h2
          · exact h1))
  exact ⟨S, hS, hcard⟩

end DiGraph

/-- The labelling of the directed four-cycle: `0` for an arc from `x` to `y`, `1` for an arc from `y` to
`x`. -/
def fourCycle : Labelling (fun a : Fin 2 => a + 1) (Fin 4) where
  label x y := if y = x + 1 then some 0 else if x = y + 1 then some 1 else none
  symm := by decide
  loopless := by decide

theorem fourCycle_triangleFree : fourCycle.IsTriangleFree := by
  unfold Labelling.IsTriangleFree fourCycle
  decide

/-- The digraph of a labelling with two labels. -/
def Labelling.toDiGraph {V : Type*} (G : Labelling (fun a : Fin 2 => a + 1) V) : DiGraph V where
  Arc x y := G.label x y = some 0
  irrefl x h := by rw [G.loopless] at h; cases h

section
variable {V : Type*} {G : Labelling (fun a : Fin 2 => a + 1) V}

theorem Labelling.label_of_arc {x y : V} (h : G.toDiGraph.Arc x y) : G.label y x = some 1 := by
  have h' : G.label x y = some 0 := h
  rw [G.symm x y, h']; rfl

theorem Labelling.toDiGraph_isOriented : G.toDiGraph.IsOriented := fun x y h h' => by
  have h1 : G.label y x = some 0 := h'
  rw [Labelling.label_of_arc h] at h1
  exact absurd h1 (by decide)

/-- There is no cyclic triangle. -/
theorem Labelling.no_triangle (hG : G.HasHomogeneous) (x : Fin 3 → V)
    (h : ∀ a, G.toDiGraph.Arc (x a) (x (a + 1))) : False := by
  obtain ⟨U, h1, h2, h3⟩ := hG 3 x le_rfl (by
    intro a b hab
    have : b = a + 1 ∨ a = b + 1 := by revert a b; decide
    rcases this with rfl | rfl
    · have h' : G.label (x a) (x (a + 1)) = some 0 := h a
      rw [h']; simp
    · rw [Labelling.label_of_arc (h b)]; simp)
  have key : ∀ U : Finset (Fin 3), 1 < #U → U ≠ univ →
      ∃ z, z ∉ U ∧ ∃ a ∈ U, ∃ b ∈ U, z = a + 1 ∧ b = z + 1 := by decide
  obtain ⟨z, hz, a, ha, b, hb, rfl, rfl⟩ := key U h1 h2
  have h4 := h3 _ hz a ha _ hb
  have h5 : G.label (x a) (x (a + 1)) = some 0 := h a
  rw [h5, Labelling.label_of_arc (h (a + 1))] at h4
  exact absurd h4 (by decide)

/-- Acyclic sets have fewer than `n` points. -/
theorem Labelling.acyclic_lt {n : ℕ} (hG : G.IsFull fourCycle n) {A : Finset V}
    (hA : G.toDiGraph.IsAcyclicOn A) : #A < n := by
  by_contra hc
  obtain ⟨x, -, h1, h2⟩ := hG A (not_lt.1 hc)
  have arc : ∀ a : Fin 4, x a ∈ A ∧ x (a + 1) ∈ A ∧ G.toDiGraph.Arc (x a) (x (a + 1)) := fun a =>
    ⟨h1 a, h1 _, by
      change G.label _ _ = _
      rw [h2]; revert a; decide⟩
  have a0 := arc 0
  have a1 := arc 1
  have a2 := arc 2
  have a3 := arc 3
  exact hA (x 0) (.tail (.tail (.tail (.single a0) a1) a2) a3)

end

/-- A tournament that is not transitive contains a cyclic triangle. -/
theorem DiGraph.exists_triangle {W : Type*} {H : DiGraph W} (hT : H.IsTournament)
    (hn : ¬ H.IsTransitive) : ∃ x y z, H.Arc x y ∧ H.Arc y z ∧ H.Arc z x := by
  unfold IsTransitive at hn
  push Not at hn
  obtain ⟨x, y, z, h1, h2, h3⟩ := hn
  have hne : z ≠ x := by rintro rfl; exact hT.1 _ _ h1 h2
  exact ⟨x, y, z, h1, h2, (hT.2 z x hne).resolve_right h3⟩

/-- **Theorem 1.1.** -/
theorem directed_theorem (hcon : ConstructionTheorem) : DirectedTheorem := by
  obtain ⟨C, hC⟩ := labelling_on_all hcon (by intro a; revert a; decide) fourCycle
    fourCycle_triangleFree (by norm_num) (by norm_num)
  refine ⟨C, fun W _ H hT hn => ?_⟩
  obtain ⟨u, v, w, huv, hvw, hwu⟩ := DiGraph.exists_triangle hT hn
  have : Nonempty W := ⟨u⟩
  obtain ⟨c, hc, hlow⟩ := H.exists_acyclic W hT.1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hC, hlow] with N ⟨G, n, hn, hfull, hhom⟩ hN
  refine ⟨hN, G.toDiGraph, Labelling.toDiGraph_isOriented, fun ⟨φ, hφ⟩ => ?_, fun A hA => ?_⟩
  · refine Labelling.no_triangle hhom ![φ u, φ v, φ w] fun a => ?_
    fin_cases a
    · exact hφ _ _ huv
    · exact hφ _ _ hvw
    · exact hφ _ _ hwu
  · exact (Nat.cast_le.2 (Labelling.acyclic_lt hfull hA).le).trans hn

end ErdosHajnal
