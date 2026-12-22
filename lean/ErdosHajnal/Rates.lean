import ErdosHajnal.Host
import ErdosHajnal.Cut
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The two asymptotic calculations
-/

open Finset Filter Topology Real

namespace ErdosHajnal

theorem tendsto_sqrt_log : Tendsto (fun N : ℕ => √(log N)) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem exp_sq_sqrt_log {N : ℕ} (hN : 1 ≤ N) : √(log N) ^ 2 = log N :=
  sq_sqrt (log_nonneg (by exact_mod_cast hN))

/-- **Upper rate.** For every `N` there is a labelling of exactly `N` points as in Theorem 1.3, with
`n ≤ exp (C √(log N log log N))`. -/
theorem labelling_on_all (hcon : ConstructionTheorem) {s q : ℕ} {bar : Fin s → Fin s}
    (hbar : Function.Involutive bar) (Q : Labelling bar (Fin q)) (hQ : Q.IsTriangleFree)
    (hs : 1 ≤ s) (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∃ (G : Labelling bar (Fin N)) (n : ℕ),
      (n : ℝ) ≤ exp (C * √(log N * log (log N))) ∧ G.IsFull Q n ∧ G.HasHomogeneous := by
  obtain ⟨c, hc, hev⟩ := exists_labelling hcon hbar Q hQ hs hq
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  set B : ℝ := 1 / √c with hB
  have hsc : 0 < √c := sqrt_pos.2 hc
  have hB0 : 0 < B := by positivity
  have hBc : c * B ^ 2 = 1 := by
    rw [hB, div_pow, one_pow, sq_sqrt hc.le]; field_simp
  refine ⟨2 * B, ?_⟩
  have hX : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ X : ℝ in atTop, log X ≤ X / (4 * B ^ 2) := by
    have h1 : Tendsto (fun X : ℝ => log X / X) atTop (𝓝 0) := by
      simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero)
    have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * B ^ 2) by positivity))
    filter_upwards [h2, eventually_gt_atTop 0] with X hX hX0
    rw [div_lt_div_iff₀ hX0 (by positivity)] at hX
    rw [le_div_iff₀ (by positivity)]
    linarith
  set T : ℝ := log (max n₀ 3) + 2 with hT
  have hT2 : 2 ≤ T := by
    have : (0 : ℝ) ≤ log (max (n₀ : ℝ) 3) := log_nonneg (le_max_of_le_right (by norm_num))
    linarith
  filter_upwards [hX.eventually hlog, hX.eventually_ge_atTop (max (exp 1) ((T / B) ^ 2)),
    hX.eventually_ge_atTop 2, eventually_ge_atTop 1] with N h1 h2 h3 hN
  set X := log (N : ℝ) with hXdef
  set l := log X with hl
  have hX0 : 0 < X := by linarith
  have hl1 : 1 ≤ l := by
    rw [hl, ← log_exp 1]
    exact log_le_log (exp_pos 1) ((le_max_left _ _).trans h2)
  have hXl : 0 ≤ X * l := by positivity
  -- the size to be hit
  set E : ℝ := B * √(X * l) with hE
  have hE2 : E ^ 2 = B ^ 2 * (X * l) := by rw [hE, mul_pow, sq_sqrt hXl]
  have hET : T ≤ E := by
    have h4 : T / B ≤ √(X * l) := by
      refine le_sqrt_of_sq_le ?_
      calc (T / B) ^ 2 ≤ X := (le_max_right _ _).trans h2
        _ ≤ X * l := le_mul_of_one_le_right hX0.le hl1
    rwa [div_le_iff₀' hB0] at h4
  have hE0 : 0 < E := by linarith
  have hEX : E ≤ X / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [hE2]
    have h5 : l * (4 * B ^ 2) ≤ X := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set n : ℕ := ⌈exp E⌉₊ with hn
  have hnlow : exp E ≤ n := Nat.le_ceil _
  have hnup : (n : ℝ) ≤ exp (E + 1) := by
    have h4 : (n : ℝ) < exp E + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    have h5 : exp (E + 1) = exp E * exp 1 := exp_add _ _
    have h6 : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
    have h7 : 1 ≤ exp E := one_le_exp hE0.le
    nlinarith
  have hnpos : (0 : ℝ) < n := (exp_pos _).trans_le hnlow
  have hn0 : n₀ ≤ n := by
    have h4 : (0 : ℝ) < max (n₀ : ℝ) 3 := lt_max_of_lt_right (by norm_num)
    have h5 : max (n₀ : ℝ) 3 ≤ n := by
      calc max (n₀ : ℝ) 3 = exp (log (max (n₀ : ℝ) 3)) := (exp_log h4).symm
        _ ≤ exp E := exp_le_exp.2 (by linarith)
        _ ≤ n := hnlow
    exact_mod_cast (le_max_left _ _).trans h5
  have hlogn1 : E ≤ log n := by
    rw [← log_exp E]; exact log_le_log (exp_pos _) hnlow
  have hlogn2 : log n ≤ E + 1 := by
    rw [← log_exp (E + 1)]; exact log_le_log hnpos hnup
  have hlln : log (log n) ≤ l := log_le_log (by linarith) (by linarith)
  have hllpos : 0 < log (log n) := log_pos (by linarith)
  obtain ⟨M, G, hM, hfull, hhom⟩ := hn₀ n hn0
  have hNM : N ≤ M := by
    have h5 : X ≤ c * log n ^ 2 / log (log n) := by
      rw [le_div_iff₀ hllpos]
      calc X * log (log n) ≤ X * l := by gcongr
        _ = c * E ^ 2 := by rw [hE2, ← mul_assoc, hBc, one_mul]
        _ ≤ c * log n ^ 2 := by gcongr
    have h6 : (N : ℝ) ≤ M := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      calc (N : ℝ) = exp X := (exp_log this).symm
        _ ≤ _ := exp_le_exp.2 h5
        _ ≤ M := hM
    exact_mod_cast h6
  refine ⟨G.restrict (Fin.castLEEmb hNM), n, hnup.trans (exp_le_exp.2 ?_), hfull.restrict _,
    hhom.restrict _⟩
  calc E + 1 ≤ 2 * E := by linarith
    _ = 2 * B * √(X * l) := by rw [hE]; ring

/-- **Lower rate.** For a fixed pattern and `s` kinds of good sets there is always a good set with
at least `exp (c √(log N))` points. -/
theorem exists_large_good {L : Type*} (s h : ℕ) (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (R : L → Fin N → Fin N → Prop)
      (Good : Fin s → Finset (Fin N) → Prop) (κ : L → Fin s) (lab : Fin h → Fin h → L),
      (∀ i, Good i ∅) → (∀ i x, Good i {x}) →
      (∀ l S T, Good (κ l) S → Good (κ l) T → (∀ x ∈ S, ∀ y ∈ T, ¬ R l x y) →
        Good (κ l) (S ∪ T)) →
      (¬ ∃ x : Fin h → Fin N, ∀ i j, i < j → R (lab i j) (x i) (x j)) →
      ∃ i S, Good i S ∧ exp (c * √(log N)) ≤ #S := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set K : ℝ := (2 * s + 1) * (h + 1) with hK
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  set c : ℝ := 1 / (4 * K) with hc
  have hc0 : 0 < c := by positivity
  have hcK : K * (2 * c) ^ 2 ≤ 1 / 4 := by
    have : K * (2 * c) ^ 2 = 1 / (4 * K) := by rw [hc]; field_simp; norm_num
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨c, hc0, ?_⟩
  set T₀ : ℝ := log (8 ^ h * (4 * h ^ 2)) + log h + 1 with hT₀
  have hl1 : 0 ≤ log (8 ^ h * (4 * h ^ 2) : ℝ) := log_nonneg (by
    have h1 : (1 : ℝ) ≤ 8 ^ h := one_le_pow₀ (by norm_num)
    nlinarith)
  have hl2 : 0 ≤ log (h : ℝ) := log_nonneg hh1
  filter_upwards [tendsto_sqrt_log.eventually_ge_atTop (T₀ / c + 8 * c + 1 / c),
    eventually_ge_atTop 1] with N hy hN R Good κ lab h0 h1 hunion hno
  by_contra hcon
  push Not at hcon
  set y := √(log N) with hydef
  have hy2 : y ^ 2 = log N := exp_sq_sqrt_log hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hT0 : 1 ≤ T₀ := by linarith
  have hyT : T₀ ≤ c * y := by
    have h2 : T₀ / c ≤ y := le_trans (by have : 0 < 1 / c := by positivity
                                         linarith) hy
    rwa [div_le_iff₀' hc0] at h2
  have hy8 : 8 * c ≤ y := le_trans (by
    have : 0 < 1 / c := by positivity
    have : 0 < T₀ / c := by positivity
    linarith) hy
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy8
  set n : ℕ := ⌈exp (c * y)⌉₊ with hn
  have hnlow : exp (c * y) ≤ n := Nat.le_ceil _
  have hn0 : 0 < n := Nat.ceil_pos.2 (exp_pos _)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsmall : ∀ i S, Good i S → #S < n := fun i S hS => by
    exact_mod_cast (hcon i S hS).trans_le hnlow
  set t := log (n : ℝ) with ht
  have ht1 : c * y ≤ t := by
    rw [← log_exp (c * y)]; exact log_le_log (exp_pos _) hnlow
  have ht2 : t ≤ 2 * c * y := by
    have h2 : (n : ℝ) < exp (c * y) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    have h3 : 1 ≤ exp (c * y) := one_le_exp (by positivity)
    have h4 : (2 : ℝ) ≤ exp (c * y) := by
      have := add_one_le_exp (c * y); linarith
    have h5 : (n : ℝ) ≤ exp (2 * c * y) := by
      have : exp (2 * c * y) = exp (c * y) * exp (c * y) := by rw [← exp_add]; congr 1; ring
      nlinarith
    rw [← log_exp (2 * c * y)]
    exact log_le_log hnR h5
  have hTt : T₀ ≤ t := hyT.trans ht1
  -- the number of steps
  set k : ℕ := ⌊2 * s * t⌋₊ + 1 with hk
  have hkup : (k : ℝ) ≤ (2 * s + 1) * t := by
    have h2 : ((⌊2 * s * t⌋₊ : ℕ) : ℝ) ≤ 2 * s * t :=
      Nat.floor_le (by have : 0 ≤ t := by linarith
                       positivity)
    rw [hk]; push_cast; nlinarith
  have hkpow : n ^ Fintype.card (Fin s) < 2 ^ k := by
    rw [Fintype.card_fin]
    have h2 : 2 * s * t < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
    have h3 : (n : ℝ) ^ s < 2 ^ k := by
      rw [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow]
      have h4 : (1 : ℝ) / 2 ≤ log 2 := by
        have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at this ⊢; linarith
      have h5 : (0 : ℝ) < k := by rw [hk]; positivity
      nlinarith
    exact_mod_cast h3
  have hb := card_bound R Good κ h0 h1 hunion hn0 hsmall hh lab hno hkpow
  rw [Fintype.card_fin] at hb
  -- take logarithms
  have hh0 : (0 : ℝ) < h := by linarith
  have hlog := log_lt_log (by positivity) hb
  have hη : log ((1 / (8 * n : ℝ)) ^ h / (4 * h ^ 2)) = -(log (8 ^ h * (4 * h ^ 2)) + h * t) := by
    rw [one_div, inv_pow, mul_pow, div_eq_mul_inv, ← mul_inv, log_inv]
    congr 1
    rw [show (8 : ℝ) ^ h * (n : ℝ) ^ h * (4 * h ^ 2) = (8 ^ h * (4 * h ^ 2)) * (n : ℝ) ^ h by ring,
      log_mul (by positivity) (by positivity), log_pow]
  rw [log_mul (by positivity) hNpos.ne', log_pow, hη] at hlog
  have h2 : log (8 ^ h * (4 * h ^ 2) : ℝ) + h * t ≤ (h + 1) * t := by linarith
  have h3 : (k : ℝ) * (log (8 ^ h * (4 * h ^ 2) : ℝ) + h * t) ≤ (2 * s + 1) * t * ((h + 1) * t) := by
    have h4 : 0 ≤ t := by linarith
    refine mul_le_mul hkup h2 (by positivity) (by positivity)
  have h4 : (2 * s + 1) * t * ((h + 1) * t) ≤ y ^ 2 / 4 := by
    have h5 : 0 ≤ t := by linarith
    calc (2 * s + 1) * t * ((h + 1) * t) = K * t ^ 2 := by rw [hK]; ring
      _ ≤ K * (2 * c * y) ^ 2 := by gcongr
      _ = K * (2 * c) ^ 2 * y ^ 2 := by ring
      _ ≤ 1 / 4 * y ^ 2 := by gcongr
      _ = _ := by ring
  have h5 : log (h : ℝ) ≤ y ^ 2 / 4 := by
    have : log (h : ℝ) ≤ t := by linarith
    nlinarith
  nlinarith [pow_pos hy0 2]

end ErdosHajnal
