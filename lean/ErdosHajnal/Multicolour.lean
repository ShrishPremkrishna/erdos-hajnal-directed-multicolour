import ErdosHajnal.Statement
import ErdosHajnal.Rates
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# The multicolour theorem
-/

open Finset Filter Real

namespace ErdosHajnal

namespace EdgeColouring

variable {k : ℕ}

/-- The colour `i` does not occur on `A`. -/
def Avoids {V : Type*} (G : EdgeColouring k V) (i : Fin k) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.colour x y ≠ i

/-- The lower bound, for every finite pattern with a point and every number of colours. -/
theorem exists_missing (W : Type) [Finite W] [Nonempty W] (H : EdgeColouring k W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ G : EdgeColouring k (Fin N), ¬ G.Contains H →
      ∃ A : Finset (Fin N), G.MissesColour A ∧ exp (c * √(log N)) ≤ #A := by
  classical
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  obtain ⟨c, hc, hev⟩ := exists_large_good (L := Fin k) k (Nat.card W) Nat.card_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with N hN G hG
  obtain ⟨i, S, hS, hcard⟩ := hN (fun l x y => x ≠ y ∧ G.colour x y = l)
    (fun i A => G.Avoids i A) id (fun i j => H.colour (e.symm i) (e.symm j))
    (fun _ x hx => absurd hx (notMem_empty x))
    (fun _ a x hx y hy hxy => by
      rw [mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy)
    (fun l S T hS hT h x hx y hy hxy => by
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hS x hx y hy hxy
      · exact fun hc => h x hx y hy ⟨hxy, hc⟩
      · exact fun hc => h y hy x hx ⟨hxy.symm, by rw [G.symm]; exact hc⟩
      · exact hT x hx y hy hxy)
    (fun ⟨x, hx⟩ => hG (by
      refine ⟨⟨fun w => x (e w), fun u v huv => ?_⟩, fun u v huv => ?_⟩
      · rcases lt_trichotomy (e u) (e v) with h | h | h
        · exact absurd huv (hx _ _ h).1
        · exact e.injective h
        · exact absurd huv.symm (hx _ _ h).1
      · change G.colour (x (e u)) (x (e v)) = _
        rcases lt_trichotomy (e u) (e v) with h | h | h
        · simpa using (hx _ _ h).2
        · exact absurd (e.injective h) huv
        · rw [G.symm, H.symm]; simpa using (hx _ _ h).2))
  exact ⟨S, ⟨i, hS⟩, hcard⟩

end EdgeColouring

/-- The matching with one edge of each colour: the points are the pairs `(i, 0)` and `(i, 1)`. -/
def matching (k : ℕ) : Labelling (id : Fin k → Fin k) (Fin (k * 2)) where
  label x y := if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 ∧ x ≠ y then
    some (finProdFinEquiv.symm x).1 else none
  symm x y := by
    by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 ∧ x ≠ y
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩, h.1]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2.symm⟩]; rfl
  loopless x := by simp

theorem matching_triangleFree (k : ℕ) : (matching k).IsTriangleFree := by
  rintro x y z hxy hyz hxz ⟨h1, h2, -⟩
  have e : ∀ {u v : Fin (k * 2)}, (matching k).label u v ≠ none →
      (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 := fun {u v} h => by
    by_contra hc
    exact h (ite_eq_right fun h' => hc h'.1)
  have hne : ∀ {u v : Fin (k * 2)}, u ≠ v → (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 →
      (finProdFinEquiv.symm u).2 ≠ (finProdFinEquiv.symm v).2 := fun h h1 h2 =>
    h (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
  have a1 := hne hxy (e h1)
  have a2 := hne hyz (e h2)
  have a3 := hne hxz ((e h1).trans (e h2))
  generalize (finProdFinEquiv.symm x).2 = a at a1 a3
  generalize (finProdFinEquiv.symm y).2 = b at a1 a2
  generalize (finProdFinEquiv.symm z).2 = c at a2 a3
  revert a b c; decide

/-- The colouring of a labelling: pairs without a label receive the default colour `d`. -/
def Labelling.colouring {k : ℕ} {V : Type*} (G : Labelling (id : Fin k → Fin k) V) (d : Fin k) :
    EdgeColouring k V where
  colour x y := (G.label x y).getD d
  symm x y := by rw [G.symm x y]; simp

section
variable {k : ℕ} {V : Type*} {G : Labelling (id : Fin k → Fin k) V} {d : Fin k}

theorem Labelling.label_of_colour {x y : V} (h : (G.colouring d).colour x y ≠ d) :
    G.label x y = some ((G.colouring d).colour x y) := by
  change (G.label x y).getD d ≠ d at h
  change G.label x y = some ((G.label x y).getD d)
  rcases hl : G.label x y with _ | i
  · rw [hl] at h; exact absurd rfl h
  · rfl

/-- Sets that miss a colour have fewer than `n` points. -/
theorem Labelling.missing_lt {n : ℕ} (hG : G.IsFull (matching k) n) {A : Finset V}
    (hA : (G.colouring d).MissesColour A) : #A < n := by
  by_contra hc
  obtain ⟨i, hi⟩ := hA
  obtain ⟨x, -, h1, h2⟩ := hG A (not_lt.1 hc)
  have hne : finProdFinEquiv (i, (0 : Fin 2)) ≠ finProdFinEquiv (i, (1 : Fin 2)) := fun h => by
    have := finProdFinEquiv.injective h
    simp at this
  have hl : G.label (x (finProdFinEquiv (i, 0))) (x (finProdFinEquiv (i, 1))) = some i := by
    rw [h2]
    change (if _ then _ else _) = _
    rw [ite_eq_left ⟨by simp, hne⟩]; simp
  refine hi _ (h1 _) _ (h1 _) (Labelling.label_ne (G := G) (by rw [hl]; simp)) ?_
  change (G.label _ _).getD d = i
  rw [hl]; rfl

/-- There is no rainbow triangle avoiding the default colour. -/
theorem Labelling.no_rainbow (hG : G.HasHomogeneous) (x : Fin 3 ↪ V)
    (hd : ∀ i j, i ≠ j → (G.colouring d).colour (x i) (x j) ≠ d)
    (h1 : (G.colouring d).colour (x 0) (x 1) ≠ (G.colouring d).colour (x 1) (x 2))
    (h2 : (G.colouring d).colour (x 1) (x 2) ≠ (G.colouring d).colour (x 0) (x 2))
    (h3 : (G.colouring d).colour (x 0) (x 1) ≠ (G.colouring d).colour (x 0) (x 2)) : False := by
  obtain ⟨U, u1, u2, u3⟩ := hG 3 x le_rfl fun a b hab => by
    rw [Labelling.label_of_colour (hd a b hab)]; simp
  have key : ∀ U : Finset (Fin 3), 1 < #U → U ≠ univ →
      ∃ z, z ∉ U ∧ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ a ≠ z ∧ b ≠ z := by decide
  obtain ⟨z, hz, a, ha, b, hb, hab, haz, hbz⟩ := key U u1 u2
  have e : (G.colouring d).colour (x a) (x z) = (G.colouring d).colour (x b) (x z) :=
    congrArg (fun o => Option.getD o d) (u3 z hz a ha b hb)
  have sy := (G.colouring d).symm
  fin_cases z <;> fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact absurd rfl haz
    | exact absurd rfl hbz
    | exact h3 ((sy _ _).trans (e.trans (sy _ _)))
    | exact h3 ((sy _ _).trans (e.symm.trans (sy _ _)))
    | exact h1 (e.trans (sy _ _))
    | exact h1 (e.symm.trans (sy _ _))
    | exact h2 e
    | exact h2 e.symm

/-- There is no double path avoiding the default colour. -/
theorem Labelling.no_doublePath {a b : Fin k} (hG : G.HasHomogeneous)
    (x : Fin 4 ↪ V) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (h01 : (G.colouring d).colour (x 0) (x 1) = a) (h12 : (G.colouring d).colour (x 1) (x 2) = a)
    (h23 : (G.colouring d).colour (x 2) (x 3) = a) (h20 : (G.colouring d).colour (x 2) (x 0) = b)
    (h03 : (G.colouring d).colour (x 0) (x 3) = b)
    (h31 : (G.colouring d).colour (x 3) (x 1) = b) : False := by
  have sy := (G.colouring d).symm
  -- the colour of a pair depends on whether the indices are consecutive
  have hcol : ∀ i j : Fin 4, i ≠ j → (G.colouring d).colour (x i) (x j) =
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then a else b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact h01
      | exact h12
      | exact h23
      | exact h20
      | exact h03
      | exact h31
      | exact (sy _ _).trans h01
      | exact (sy _ _).trans h12
      | exact (sy _ _).trans h23
      | exact (sy _ _).trans h20
      | exact (sy _ _).trans h03
      | exact (sy _ _).trans h31
  obtain ⟨U, u1, u2, u3⟩ := hG 4 x (by norm_num) fun i j hij => by
    rw [Labelling.label_of_colour (d := d) (by rw [hcol i j hij]; split_ifs <;> assumption)]; simp
  have key : ∀ U : Finset (Fin 4), 1 < #U → U ≠ univ → ∃ z, z ∉ U ∧ ∃ i ∈ U, ∃ j ∈ U,
      i ≠ z ∧ j ≠ z ∧ ((i : ℕ) + 1 = z ∨ (z : ℕ) + 1 = i) ∧ ¬ ((j : ℕ) + 1 = z ∨ (z : ℕ) + 1 = j) := by
    decide
  obtain ⟨z, hz, i, hi, j, hj, hiz, hjz, c1, c2⟩ := key U u1 u2
  have e : (G.colouring d).colour (x i) (x z) = (G.colouring d).colour (x j) (x z) :=
    congrArg (fun o => Option.getD o d) (u3 z hz i hi j hj)
  rw [hcol i z hiz, hcol j z hjz, ite_eq_left c1, ite_eq_right c2] at e
  exact hab e

end

/-- For one of the two patterns there is a default colour for which the colouring of a labelling
with homogeneous subsets does not contain `H`. -/
theorem exists_default {k : ℕ} {W : Type} {H : EdgeColouring k W}
    (h : (4 ≤ k ∧ H.HasRainbowTriangle) ∨ (3 ≤ k ∧ H.HasDoublePath)) :
    ∃ d : Fin k, ∀ (V : Type) (G : Labelling (id : Fin k → Fin k) V), G.HasHomogeneous →
      ¬ (G.colouring d).Contains H := by
  rcases h with ⟨hk, x, y, z, hxy, hyz, hxz, h1, h2, h3⟩ |
    ⟨hk, w, x, y, z, i, j, hwx, hwy, hwz, hxy, hxz, hyz, hij, c1, c2, c3, c4, c5, c6⟩
  · obtain ⟨d, hd⟩ : ∃ d, d ∉ ({H.colour x y, H.colour y z, H.colour x z} : Finset (Fin k)) := by
      by_contra hc
      push Not at hc
      have h4 : (univ : Finset (Fin k)) ⊆ {H.colour x y, H.colour y z, H.colour x z} :=
        fun a _ => hc a
      have h5 := (card_le_card h4).trans card_le_three
      rw [card_univ, Fintype.card_fin] at h5
      omega
    simp only [mem_insert, mem_singleton, not_or] at hd
    obtain ⟨d1, d2, d3⟩ := hd
    refine ⟨d, fun V G hG ⟨φ, hφ⟩ => ?_⟩
    have hinj : Function.Injective ![x, y, z] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd hab hxy
        | exact absurd hab hxy.symm
        | exact absurd hab hyz
        | exact absurd hab hyz.symm
        | exact absurd hab hxz
        | exact absurd hab hxz.symm
    let e : Fin 3 ↪ W := ⟨![x, y, z], hinj⟩
    have he : ∀ a b, a ≠ b → (G.colouring d).colour ((e.trans φ) a) ((e.trans φ) b) =
        H.colour (e a) (e b) := fun a b hab => hφ _ _ (hinj.ne hab)
    refine Labelling.no_rainbow (d := d) hG (e.trans φ) (fun a b hab => ?_) ?_ ?_ ?_
    · rw [he a b hab]
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact fun h => d1 h.symm
        | exact fun h => d2 h.symm
        | exact fun h => d3 h.symm
        | exact fun h => d1 ((H.symm _ _).trans h).symm
        | exact fun h => d2 ((H.symm _ _).trans h).symm
        | exact fun h => d3 ((H.symm _ _).trans h).symm
    · rw [he 0 1 (by decide), he 1 2 (by decide)]; exact h1
    · rw [he 1 2 (by decide), he 0 2 (by decide)]; exact h2
    · rw [he 0 1 (by decide), he 0 2 (by decide)]; exact h3
  · obtain ⟨d, hd⟩ : ∃ d, d ∉ ({i, j} : Finset (Fin k)) := by
      by_contra hc
      push Not at hc
      have h4 : (univ : Finset (Fin k)) ⊆ {i, j} := fun a _ => hc a
      have h5 := (card_le_card h4).trans card_le_two
      rw [card_univ, Fintype.card_fin] at h5
      omega
    simp only [mem_insert, mem_singleton, not_or] at hd
    refine ⟨d, fun V G hG ⟨φ, hφ⟩ => ?_⟩
    have hinj : Function.Injective ![w, x, y, z] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd hab hwx
        | exact absurd hab hwx.symm
        | exact absurd hab hwy
        | exact absurd hab hwy.symm
        | exact absurd hab hwz
        | exact absurd hab hwz.symm
        | exact absurd hab hxy
        | exact absurd hab hxy.symm
        | exact absurd hab hxz
        | exact absurd hab hxz.symm
        | exact absurd hab hyz
        | exact absurd hab hyz.symm
    let e : Fin 4 ↪ W := ⟨![w, x, y, z], hinj⟩
    exact Labelling.no_doublePath (d := d) hG (e.trans φ) hij (fun h => hd.1 h.symm) (fun h => hd.2 h.symm)
      ((hφ _ _ hwx).trans c1) ((hφ _ _ hxy).trans c2) ((hφ _ _ hyz).trans c3)
      ((hφ _ _ hwy.symm).trans c4) ((hφ _ _ hwz).trans c5) ((hφ _ _ hxz.symm).trans c6)

/-- **Theorem 1.2.** -/
theorem multicolour_theorem (hcon : ConstructionTheorem) : MulticolourTheorem := by
  intro k
  by_cases hk : 3 ≤ k
  swap
  · exact ⟨0, fun W _ H h => absurd (h.elim (fun h => by omega) fun h => h.1) hk⟩
  obtain ⟨C, hC⟩ := labelling_on_all hcon (bar := id) (fun _ => rfl) (matching k)
    (matching_triangleFree k) (by omega) (by omega)
  refine ⟨C, fun W _ H h => ?_⟩
  have : Nonempty W := by
    rcases h with ⟨-, x, -⟩ | ⟨-, x, -⟩ <;> exact ⟨x⟩
  obtain ⟨d, hd⟩ := exists_default h
  obtain ⟨c, hc, hlow⟩ := H.exists_missing W
  refine ⟨c, hc, ?_⟩
  filter_upwards [hC, hlow] with N ⟨G, n, hn, hfull, hhom⟩ hN
  exact ⟨hN, G.colouring d, hd _ G hhom, fun A hA =>
    (Nat.cast_le.2 (Labelling.missing_lt hfull hA).le).trans hn⟩

end ErdosHajnal
