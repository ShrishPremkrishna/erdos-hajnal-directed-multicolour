import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse cuts and the halving step

`R l` for `l : L` are relations on a finite set of points. A pattern `lab : Fin h → Fin h → L`
asks for points `x 0, …, x (h-1)` with `R (lab i j) (x i) (x j)` for `i < j`.
-/

open Finset

namespace ErdosHajnal

variable {V L ι : Type*} [DecidableEq V]

open Classical in
/-- The points of `B` related to `x`. -/
noncomputable def nb (R : V → V → Prop) (x : V) (B : Finset V) : Finset V := {y ∈ B | R x y}

omit [DecidableEq V] in
theorem mem_nb {R : V → V → Prop} {x y : V} {B : Finset V} : y ∈ nb R x B ↔ y ∈ B ∧ R x y := by
  classical
  simp [nb]

omit [DecidableEq V] in
theorem nb_subset (R : V → V → Prop) (x : V) (B : Finset V) : nb R x B ⊆ B := fun _ h =>
  (mem_nb.1 h).1

/-- If all large pairs of disjoint sets are dense in every relation, every pattern occurs. -/
theorem embed (R : L → V → V → Prop) {δ a : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (X : Finset V)
    (hd : ∀ l, ∀ A ⊆ X, ∀ B ⊆ X, Disjoint A B → a ≤ #A → a ≤ #B →
      δ * #A * #B ≤ ∑ x ∈ A, (#(nb (R l) x B) : ℝ)) (k : ℕ) :
    ∀ (lab : Fin k → Fin k → L) (U : Fin k → Finset V), (∀ i, U i ⊆ X) →
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) → (∀ i, a * k / δ ^ k ≤ #(U i)) →
      ∃ x : Fin k → V, (∀ i, x i ∈ U i) ∧ ∀ i j, i < j → R (lab i j) (x i) (x j) := by
  classical
  induction k with
  | zero => exact fun _ _ _ _ _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro lab U hU hdis hcard
    have hpow : 0 < δ ^ (k + 1) := pow_pos hδ _
    have hbig : ∀ i, a * (k + 1) ≤ #(U i) := fun i => by
      refine le_trans ?_ (hcard i)
      push_cast
      rw [le_div_iff₀ hpow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ.le hδ1)
    have hka : a ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    let bad : Fin k → Finset V := fun j =>
      {x ∈ U 0 | (#(nb (R (lab 0 j.succ)) x (U j.succ)) : ℝ) < δ * #(U j.succ)}
    have hbad : ∀ j, (#(bad j) : ℝ) < a := by
      intro j
      by_contra hc
      push Not at hc
      have hne : (bad j).Nonempty := by
        rw [← card_pos]; exact_mod_cast ha.trans_le hc
      have h1 := hd (lab 0 j.succ) (bad j) ((filter_subset _ _).trans (hU 0)) (U j.succ) (hU _)
        ((hdis 0 j.succ (Fin.succ_ne_zero j).symm).mono_left (filter_subset _ _)) hc
        (hka.trans (hbig _))
      have h2 : ∑ x ∈ bad j, (#(nb (R (lab 0 j.succ)) x (U j.succ)) : ℝ) <
          ∑ _x ∈ bad j, δ * #(U j.succ) :=
        sum_lt_sum_of_nonempty hne fun x hx => (mem_filter.1 hx).2
      rw [sum_const, nsmul_eq_mul] at h2
      linarith
    obtain ⟨x₀, hx₀, hgood⟩ : ∃ x₀ ∈ U 0, ∀ j, x₀ ∉ bad j := by
      by_contra hc
      push Not at hc
      have h1 : U 0 ⊆ univ.biUnion bad := fun x hx => by
        obtain ⟨j, hj⟩ := hc x hx
        exact mem_biUnion.2 ⟨j, mem_univ j, hj⟩
      have h2 : (#(U 0) : ℝ) ≤ ∑ j : Fin k, (#(bad j) : ℝ) := by
        exact_mod_cast (card_le_card h1).trans card_biUnion_le
      have h3 : ∑ j : Fin k, (#(bad j) : ℝ) ≤ ∑ _j : Fin k, a :=
        sum_le_sum fun j _ => (hbad j).le
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have := hbig 0
      nlinarith
    obtain ⟨x, hx, hR⟩ := ih (fun i j => lab i.succ j.succ)
      (fun j => nb (R (lab 0 j.succ)) x₀ (U j.succ))
      (fun j => (nb_subset _ _ _).trans (hU _))
      (fun i j hij => (hdis i.succ j.succ fun h => hij (Fin.succ_injective _ h)).mono
        (nb_subset _ _ _) (nb_subset _ _ _)) (fun j => by
        have h1 : δ * #(U j.succ) ≤ #(nb (R (lab 0 j.succ)) x₀ (U j.succ)) := by
          by_contra hc
          exact hgood j (mem_filter.2 ⟨hx₀, not_le.1 hc⟩)
        refine le_trans ?_ h1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcard j.succ) hδ.le)
        have hk : 0 < δ ^ k := pow_pos hδ _
        rw [pow_succ, div_le_iff₀ hk]
        have : δ * (a * ((k + 1 : ℕ) : ℝ) / (δ ^ k * δ)) * δ ^ k = a * ((k + 1 : ℕ) : ℝ) := by
          field_simp
        rw [this]
        push_cast
        nlinarith)
    refine ⟨Fin.cons x₀ x, fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hx₀
      · simpa using nb_subset _ _ _ (hx i)
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd h (lt_irrefl _)
      · intro _; simpa using (mem_nb.1 (hx j)).2
      · intro h; exact absurd h (Fin.not_lt_zero _)
      · intro h; simpa using hR i j (Fin.succ_lt_succ_iff.1 h)

theorem exists_disjoint_family (s : ℕ) (h : ℕ) : ∀ X : Finset V, h * s ≤ #X →
    ∃ U : Fin h → Finset V, (∀ i, U i ⊆ X) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      ∀ i, #(U i) = s := by
  induction h with
  | zero => exact fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ h ih =>
    intro X hX
    obtain ⟨A, hA, hAs⟩ := exists_subset_card_eq (show s ≤ #X by nlinarith)
    obtain ⟨U, h1, h2, h3⟩ := ih (X \ A) (by
      rw [card_sdiff_of_subset hA, hAs]
      have : (h + 1) * s = h * s + s := by ring
      omega)
    have hdA : ∀ i, Disjoint A (U i) := fun i =>
      (disjoint_sdiff.mono_right (h1 i))
    refine ⟨Fin.cons A U, fun i => ?_, fun i j => ?_, fun i => ?_⟩
    · refine Fin.cases (by simpa using hA) (fun i => ?_) i
      simpa using (h1 i).trans sdiff_subset
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using hdA j
      · intro _; simpa using (hdA i).symm
      · intro hij; simpa using h2 i j fun h => hij (by rw [h])
    · refine Fin.cases (by simpa using hAs) (fun i => ?_) i
      simpa using h3 i

/-- A set without the pattern has a sparse pair. -/
theorem exists_sparse (R : L → V → V → Prop) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {h : ℕ}
    (hh : 0 < h) (lab : Fin h → Fin h → L) (X : Finset V) (hX : h ≤ #X)
    (hno : ¬ ∃ x : Fin h → V, ∀ i j, i < j → R (lab i j) (x i) (x j)) :
    ∃ l, ∃ A ⊆ X, ∃ B ⊆ X, Disjoint A B ∧ δ ^ h * #X / (2 * h ^ 2) ≤ #A ∧
      δ ^ h * #X / (2 * h ^ 2) ≤ #B ∧ ∑ x ∈ A, (#(nb (R l) x B) : ℝ) < δ * #A * #B := by
  by_contra hc
  push Not at hc
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hX' : (0 : ℝ) < #X := by exact_mod_cast hh.trans_le hX
  have hp : 0 < δ ^ h := pow_pos hδ h
  obtain ⟨U, h1, h2, h3⟩ := exists_disjoint_family (#X / h) h X (Nat.mul_div_le _ _)
  obtain ⟨x, -, hx⟩ := embed R (a := δ ^ h * #X / (2 * h ^ 2)) (by positivity) hδ hδ1 X
    (fun l A hA B hB hAB ha hb => hc l A hA B hB hAB ha hb) h lab U h1 h2 fun i => by
      rw [h3 i]
      have e : δ ^ h * (#X : ℝ) / (2 * h ^ 2) * h / δ ^ h = #X / (2 * h) := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have h4 : #X < h * (#X / h) + h := by
        have := Nat.div_add_mod (#X) h
        have := Nat.mod_lt (#X) hh
        omega
      have h5 : 1 ≤ #X / h := (Nat.one_le_div_iff hh).2 hX
      have h6 : #X ≤ (#X / h) * (2 * h) := by nlinarith
      exact_mod_cast h6
  exact hno ⟨x, hx⟩

/-! ### Potentials -/

open Classical in
/-- The largest size of a good subset. -/
noncomputable def alpha (Good : Finset V → Prop) (X : Finset V) : ℕ :=
  ({S ∈ X.powerset | Good S}).sup card

omit [DecidableEq V] in
theorem le_alpha {Good : Finset V → Prop} {X S : Finset V} (hS : S ⊆ X) (h : Good S) :
    #S ≤ alpha Good X := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hS, h⟩)

omit [DecidableEq V] in
theorem exists_alpha {Good : Finset V → Prop} (h0 : Good ∅) (X : Finset V) :
    ∃ S ⊆ X, Good S ∧ #S = alpha Good X := by
  classical
  have hne : ({S ∈ X.powerset | Good S}).Nonempty := ⟨∅, by simp [h0]⟩
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup _ hne card
  obtain ⟨h1, h2⟩ := mem_filter.1 hS
  refine ⟨S, mem_powerset.1 h1, h2, ?_⟩
  rw [alpha]
  convert h.symm

omit [DecidableEq V] in
theorem alpha_mono {Good : Finset V → Prop} (h0 : Good ∅) {X Y : Finset V} (h : X ⊆ Y) :
    alpha Good X ≤ alpha Good Y := by
  obtain ⟨S, hS, hG, hc⟩ := exists_alpha h0 X
  exact hc ▸ le_alpha (hS.trans h) hG

/-- The product of the potentials. -/
noncomputable def Phi [Fintype ι] (Good : ι → Finset V → Prop) (X : Finset V) : ℕ :=
  ∏ i, alpha (Good i) X

/-- The halving step. -/
theorem halve [Fintype ι] (R : L → V → V → Prop) (Good : ι → Finset V → Prop) (π : L → ι)
    (h0 : ∀ i, Good i ∅)
    (hunion : ∀ l S T, Good (π l) S → Good (π l) T → (∀ x ∈ S, ∀ y ∈ T, ¬ R l x y) →
      Good (π l) (S ∪ T))
    {n : ℕ} (hn : 0 < n) (hsmall : ∀ i S, Good i S → #S < n) {h : ℕ} (hh : 0 < h)
    (lab : Fin h → Fin h → L)
    (hno : ¬ ∃ x : Fin h → V, ∀ i j, i < j → R (lab i j) (x i) (x j))
    (X : Finset V) (hX : h ≤ #X) :
    ∃ Y ⊆ X, (1 / (8 * n : ℝ)) ^ h * #X / (4 * h ^ 2) ≤ #Y ∧
      2 * Phi Good Y ≤ Phi Good X := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hX' : (0 : ℝ) < #X := by exact_mod_cast hh.trans_le hX
  set δ : ℝ := 1 / (8 * n) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨l, A, hA, B, hB, hAB, hAc, hBc, hsp⟩ := exists_sparse R hδ hδ1 hh lab X hX hno
  have hlow : 0 < δ ^ h * #X / (2 * h ^ 2) := by positivity
  have hA0 : (0 : ℝ) < #A := hlow.trans_le hAc
  have hB0 : (0 : ℝ) < #B := hlow.trans_le hBc
  -- points of small degree
  set A' : Finset V := {x ∈ A | (#(nb (R l) x B) : ℝ) ≤ 2 * δ * #B} with hA'
  have hA'A : A' ⊆ A := filter_subset _ _
  have hA'c : (#A : ℝ) / 2 ≤ #A' := by
    have h1 : ∑ _x ∈ A \ A', 2 * δ * (#B : ℝ) ≤ ∑ x ∈ A \ A', (#(nb (R l) x B) : ℝ) :=
      sum_le_sum fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
        by_contra hc
        exact h2 (mem_filter.2 ⟨h1, (not_le.1 hc).le⟩)
    have h2 : ∑ x ∈ A \ A', (#(nb (R l) x B) : ℝ) ≤ ∑ x ∈ A, (#(nb (R l) x B) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hA'A,
      Nat.cast_sub (card_le_card hA'A)] at h1
    have h3 : (((#A : ℝ) - #A') * 2) * (δ * #B) < #A * (δ * #B) := by nlinarith
    have := lt_of_mul_lt_mul_right h3 (by positivity)
    linarith
  obtain ⟨S, hSA, hSG, hSc⟩ := exists_alpha (h0 (π l)) A'
  set B' : Finset V := {y ∈ B | ∀ x ∈ S, ¬ R l x y} with hB'
  have hB'B : B' ⊆ B := filter_subset _ _
  have hB'c : (#B : ℝ) / 2 ≤ #B' := by
    have h1 : B \ B' ⊆ S.biUnion fun x => nb (R l) x B := fun y hy => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
      have : ∃ x ∈ S, R l x y := by
        by_contra hc
        push Not at hc
        exact h2 (mem_filter.2 ⟨h1, hc⟩)
      obtain ⟨x, hx, hxy⟩ := this
      exact mem_biUnion.2 ⟨x, hx, mem_nb.2 ⟨h1, hxy⟩⟩
    have h2 : (#(B \ B') : ℝ) ≤ ∑ x ∈ S, (#(nb (R l) x B) : ℝ) := by
      exact_mod_cast (card_le_card h1).trans card_biUnion_le
    have h3 : ∑ x ∈ S, (#(nb (R l) x B) : ℝ) ≤ ∑ _x ∈ S, 2 * δ * (#B : ℝ) :=
      sum_le_sum fun x hx => (mem_filter.1 (hSA hx)).2
    rw [sum_const, nsmul_eq_mul] at h3
    rw [card_sdiff_of_subset hB'B, Nat.cast_sub (card_le_card hB'B)] at h2
    have h4 : (#S : ℝ) ≤ n := by exact_mod_cast (hsmall _ _ hSG).le
    have h5 : (#S : ℝ) * (2 * δ * #B) ≤ n * (2 * δ * #B) := by gcongr
    have h6 : (n : ℝ) * (2 * δ * #B) = #B / 4 := by rw [hδdef]; field_simp; norm_num
    linarith
  -- one potential adds up, the others are monotone
  obtain ⟨T, hTB, hTG, hTc⟩ := exists_alpha (h0 (π l)) B'
  have hadd : alpha (Good (π l)) A' + alpha (Good (π l)) B' ≤ alpha (Good (π l)) X := by
    have hd : Disjoint S T :=
      hAB.mono (hSA.trans hA'A) (hTB.trans hB'B)
    rw [← hSc, ← hTc, ← card_union_of_disjoint hd]
    refine le_alpha (union_subset ((hSA.trans hA'A).trans hA) ((hTB.trans hB'B).trans hB))
      (hunion l S T hSG hTG fun x hx y hy => (mem_filter.1 (hTB hy)).2 x hx)
  have hPhi : Phi Good A' + Phi Good B' ≤ Phi Good X := by
    have hm : ∀ Y ⊆ X, ∏ i ∈ univ.erase (π l), alpha (Good i) Y ≤
        ∏ i ∈ univ.erase (π l), alpha (Good i) X := fun Y hY =>
      prod_le_prod fun i _ => alpha_mono (h0 i) hY
    simp only [Phi, ← mul_prod_erase univ _ (mem_univ (π l))]
    calc _ ≤ alpha (Good (π l)) A' * ∏ i ∈ univ.erase (π l), alpha (Good i) X +
          alpha (Good (π l)) B' * ∏ i ∈ univ.erase (π l), alpha (Good i) X :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (hm _ (hA'A.trans hA)))
            (Nat.mul_le_mul_left _ (hm _ (hB'B.trans hB)))
      _ = (alpha (Good (π l)) A' + alpha (Good (π l)) B') *
          ∏ i ∈ univ.erase (π l), alpha (Good i) X := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hadd
  have hhalf : δ ^ h * (#X : ℝ) / (4 * h ^ 2) = δ ^ h * #X / (2 * h ^ 2) / 2 := by
    field_simp; norm_num
  rcases Nat.le_total (Phi Good A') (Phi Good B') with hle | hle
  · exact ⟨A', hA'A.trans hA, by rw [hhalf]; linarith, by omega⟩
  · exact ⟨B', hB'B.trans hB, by rw [hhalf]; linarith, by omega⟩

/-- If every good set has fewer than `n` points, then the whole set is small. -/
theorem card_bound [Fintype V] [Fintype ι] (R : L → V → V → Prop) (Good : ι → Finset V → Prop)
    (π : L → ι) (h0 : ∀ i, Good i ∅) (h1 : ∀ i x, Good i {x})
    (hunion : ∀ l S T, Good (π l) S → Good (π l) T → (∀ x ∈ S, ∀ y ∈ T, ¬ R l x y) →
      Good (π l) (S ∪ T))
    {n : ℕ} (hn : 0 < n) (hsmall : ∀ i S, Good i S → #S < n) {h : ℕ} (hh : 0 < h)
    (lab : Fin h → Fin h → L)
    (hno : ¬ ∃ x : Fin h → V, ∀ i j, i < j → R (lab i j) (x i) (x j))
    {k : ℕ} (hk : n ^ Fintype.card ι < 2 ^ k) :
    ((1 / (8 * n : ℝ)) ^ h / (4 * h ^ 2)) ^ k * Fintype.card V < h := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set η : ℝ := (1 / (8 * n : ℝ)) ^ h / (4 * h ^ 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    calc (1 / (8 * n : ℝ)) ^ h ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one (by positivity)]; linarith
      _ ≤ 4 * h ^ 2 := by nlinarith
  by_contra hc
  push Not at hc
  have key : ∀ j ≤ k, ∃ X : Finset V, η ^ j * Fintype.card V ≤ #X ∧
      2 ^ j * Phi Good X ≤ Phi Good univ := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨univ, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨X, hX1, hX2⟩ := ih (by omega)
      have hXh : h ≤ #X := by
        have : η ^ k ≤ η ^ j := pow_le_pow_of_le_one hη0.le hη1 (by omega)
        have h2 : (h : ℝ) ≤ #X :=
          hc.trans ((mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)).trans hX1)
        exact_mod_cast h2
      obtain ⟨Y, -, hY1, hY2⟩ := halve R Good π h0 hunion hn hsmall hh lab hno X hXh
      refine ⟨Y, le_trans ?_ hY1, ?_⟩
      · calc η ^ (j + 1) * Fintype.card V = η * (η ^ j * Fintype.card V) := by ring
          _ ≤ η * #X := by gcongr
          _ = _ := by rw [hη]; ring
      · calc 2 ^ (j + 1) * Phi Good Y = 2 ^ j * (2 * Phi Good Y) := by ring
          _ ≤ 2 ^ j * Phi Good X := Nat.mul_le_mul_left _ hY2
          _ ≤ _ := hX2
  obtain ⟨X, hX1, hX2⟩ := key k le_rfl
  have hXne : X.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #X := lt_of_lt_of_le (by linarith) (hc.trans hX1)
    exact_mod_cast this
  obtain ⟨x, hx⟩ := hXne
  have h2 : 1 ≤ Phi Good X := Nat.succ_le_of_lt (prod_pos fun i _ => by
    have := le_alpha (singleton_subset_iff.2 hx) (h1 i x)
    rw [card_singleton] at this
    omega)
  have h3 : Phi Good (univ : Finset V) ≤ n ^ Fintype.card ι := by
    rw [Phi]
    refine (prod_le_pow_card _ _ n fun i _ => ?_).trans (by rw [card_univ])
    obtain ⟨S, -, hS, hSc⟩ := exists_alpha (h0 i) (univ : Finset V)
    exact hSc ▸ (hsmall i S hS).le
  have : 2 ^ k ≤ n ^ Fintype.card ι :=
    (Nat.le_mul_of_pos_right _ h2).trans (hX2.trans h3)
  omega

end ErdosHajnal
