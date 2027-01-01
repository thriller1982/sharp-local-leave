module
public import NibbleStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Nibble
noncomputable section

/-- Elementary log-vs-power bound: for `x > 0` and `δ > 0`, `log x ≤ x^δ / δ`. -/
private theorem log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- For `100 ≤ x`, `1 ≤ Real.log x`. -/
private theorem one_le_log_of_hundred_le {x : ℝ} (hx : 100 ≤ x) :
    1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ 3 := by
    have hb := exp_le_one_add_add_sq (x := (1 : ℝ)) (by norm_num)
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (he.trans (by linarith))

/-- Closed-form relative degree error envelope `eps(n, L, γ, α)`. -/
private def epsFun (n_r L γ α : ℝ) : ℝ :=
  (n_r ^ 2)⁻¹ + 3000 * L ^ 2 * (γ / α) + 400 * (γ / α) ^ 2

/-- Pure-arithmetic step for star survival recursion. -/
private theorem step_surv_arith {s_old s_new α q L n_r k_r : ℝ}
    (hn1 : 1 ≤ n_r) (hk0 : 0 ≤ k_r)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hs_le_n : s_old ≤ n_r)
    (hsurv : s_old ≤ α * n_r + k_r * (60 * L ^ 2 * Real.sqrt n_r))
    (hstep : s_new ≤ q * s_old + 30 * L ^ 2 * Real.sqrt (s_old + 1)) :
    s_new ≤ (q * α) * n_r + (k_r + 1) * (60 * L ^ 2 * Real.sqrt n_r) := by
  have hsqrt_le : Real.sqrt (s_old + 1) ≤ 2 * Real.sqrt n_r := by
    have hsq : s_old + 1 ≤ 4 * n_r := by linarith
    calc Real.sqrt (s_old + 1)
        ≤ Real.sqrt (4 * n_r) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 4 * Real.sqrt n_r := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt n_r := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmul := mul_le_mul_of_nonneg_left hsurv hq0
  have hnn_k : 0 ≤ k_r * (60 * L ^ 2 * Real.sqrt n_r) := by positivity
  have hq_k : q * (k_r * (60 * L ^ 2 * Real.sqrt n_r)) ≤ k_r * (60 * L ^ 2 * Real.sqrt n_r) := by
    nlinarith
  have h3 : 30 * L ^ 2 * Real.sqrt (s_old + 1) ≤ 60 * L ^ 2 * Real.sqrt n_r := by
    have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 30 * L ^ 2)
    linarith
  linarith

/-- Pure-arithmetic step for star waste bound in one round. -/
private theorem step_waste_arith {s_old w_new α L γ n_r n23 D₀ : ℝ}
    (hn1 : 1 ≤ n_r) (hL1 : 1 ≤ L) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hγ0 : 0 < γ) (hD₀ : 0 < D₀)
    (hnγ : n_r * γ = n23) (hn23 : 1 ≤ n23)
    (hγα1 : γ / α ≤ 1)
    (hs_le : s_old ≤ 2 * α * n_r)
    (hw_step : w_new ≤ s_old * (epsFun n_r L γ α + (3 * D₀ * γ ^ 2) / (α ^ 2 * D₀)) +
        2 * L * Real.sqrt (s_old * (epsFun n_r L γ α + (3 * D₀ * γ ^ 2) / (α ^ 2 * D₀)) + 1)) :
    w_new ≤ 7200 * L ^ 2 * n23 := by
  have hnpos : 0 < n_r := by linarith
  have hrate_nn : 0 ≤ epsFun n_r L γ α + (3 * D₀ * γ ^ 2) / (α ^ 2 * D₀) := by
    unfold epsFun; positivity
  have hD2_div : (3 * D₀ * γ ^ 2) / (α ^ 2 * D₀) = 3 * (γ / α) ^ 2 := by
    field_simp
  have hexp_w : s_old * (epsFun n_r L γ α + (3 * D₀ * γ ^ 2) / (α ^ 2 * D₀)) ≤
      7000 * L ^ 2 * n23 := by
    have h1 := mul_le_mul_of_nonneg_right hs_le hrate_nn
    rw [hD2_div] at h1
    have h2 : 2 * α * n_r * (epsFun n_r L γ α + 3 * (γ / α) ^ 2) =
        2 * α / n_r + 6000 * L ^ 2 * (n_r * γ) + 806 * (n_r * γ) * (γ / α) := by
      unfold epsFun; field_simp; ring
    rw [h2, hnγ] at h1
    have htermA : 2 * α / n_r ≤ 2 * n23 := by
      have hlt2 : 2 * α / n_r ≤ 2 := by
        rw [div_le_iff₀ hnpos]; nlinarith
      linarith
    have htermC : 806 * n23 * (γ / α) ≤ 806 * n23 := by
      have hnn : 0 ≤ 806 * n23 := by linarith
      nlinarith
    have hL2_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    rw [hD2_div]
    nlinarith
  have hfluc_w : 2 * L * Real.sqrt
      (s_old * (epsFun n_r L γ α + (3 * D₀ * γ ^ 2) / (α ^ 2 * D₀)) + 1) ≤
      200 * L ^ 2 * n23 := by
    have hge1 : 1 ≤ L ^ 2 * n23 := by
      have ha : 1 ≤ L ^ 2 := one_le_pow₀ hL1
      nlinarith
    have hsq : s_old * (epsFun n_r L γ α + (3 * D₀ * γ ^ 2) / (α ^ 2 * D₀)) + 1 ≤
        (100 * L * n23) ^ 2 := by
      have hge2 : n23 ≤ n23 ^ 2 := by nlinarith
      have h1 : (100 * L * n23) ^ 2 = 10000 * L ^ 2 * n23 ^ 2 := by ring
      rw [h1]
      have hnn : 0 ≤ L ^ 2 := sq_nonneg L
      nlinarith
    have hsqrt := (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (by positivity : 0 ≤ 100 * L * n23))
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * L)
    linarith
  linarith

/-- Pure-arithmetic step for degree concentration recursion. -/
private theorem step_deg_arith {d_old d_new α q L γ n_r D₀ : ℝ}
    (hα0 : 0 < α) (hq_lo : 4 / 5 ≤ q) (hq_hi : q ≤ 97 / 100)
    (hγ0 : 0 < γ) (hD₀ : 0 < D₀)
    (hd_old : |d_old - α ^ 2 * D₀| ≤ epsFun n_r L γ α * (α ^ 2 * D₀))
    (hd_new : |d_new - d_old * q ^ 2| ≤
      6 * (3 * D₀ * γ ^ 2) + 30 * L ^ 2 * Real.sqrt ((α ^ 2 * D₀) * (3 * D₀ * γ ^ 2))) :
    |d_new - (q * α) ^ 2 * D₀| ≤ epsFun n_r L γ (q * α) * ((q * α) ^ 2 * D₀) := by
  have hq0 : 0 < q := by linarith
  have hα'0 : 0 < q * α := mul_pos hq0 hα0
  have htri : |d_new - (q * α) ^ 2 * D₀| ≤
      |d_new - d_old * q ^ 2| + |d_old - α ^ 2 * D₀| * q ^ 2 := by
    have hid : d_new - (q * α) ^ 2 * D₀ =
        (d_new - d_old * q ^ 2) + (d_old - α ^ 2 * D₀) * q ^ 2 := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
  have hsqrt_DD : Real.sqrt ((α ^ 2 * D₀) * (3 * D₀ * γ ^ 2)) ≤ 2 * (α * γ * D₀) := by
    have hsq : (α ^ 2 * D₀) * (3 * D₀ * γ ^ 2) ≤ (2 * (α * γ * D₀)) ^ 2 := by
      have hnn : 0 ≤ α ^ 2 * γ ^ 2 * D₀ ^ 2 := by positivity
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (by positivity : 0 ≤ 2 * (α * γ * D₀)))
  have hD2_id : 6 * (3 * D₀ * γ ^ 2) = 18 * (γ / (q * α)) ^ 2 * ((q * α) ^ 2 * D₀) := by
    field_simp; ring
  have hsqrt_id : 30 * L ^ 2 * (2 * (α * γ * D₀)) =
      (60 / q) * L ^ 2 * (γ / (q * α)) * ((q * α) ^ 2 * D₀) := by
    field_simp; ring
  have h60q : 60 / q ≤ 75 := by
    rw [div_le_iff₀ hq0]; linarith
  have hterm1 : (60 / q) * L ^ 2 * (γ / (q * α)) ≤ 75 * L ^ 2 * (γ / (q * α)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h60q (sq_nonneg L)) (by positivity)
  have hrec : epsFun n_r L γ α + 75 * L ^ 2 * (γ / (q * α)) + 18 * (γ / (q * α)) ^ 2 ≤
      epsFun n_r L γ (q * α) := by
    have hγα : γ / α = q * (γ / (q * α)) := by field_simp
    unfold epsFun
    rw [hγα]
    have hq2_hi : q ^ 2 ≤ 95 / 100 := by nlinarith
    have ha : 3000 * L ^ 2 * (q * (γ / (q * α))) + 75 * L ^ 2 * (γ / (q * α)) ≤
        3000 * L ^ 2 * (γ / (q * α)) := by
      have hnn : 0 ≤ L ^ 2 * (γ / (q * α)) := by positivity
      nlinarith
    have hb : 400 * (q * (γ / (q * α))) ^ 2 + 18 * (γ / (q * α)) ^ 2 ≤
        400 * (γ / (q * α)) ^ 2 := by
      have hnn : 0 ≤ (γ / (q * α)) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  have hmul := mul_le_mul_of_nonneg_right hrec (by positivity : 0 ≤ (q * α) ^ 2 * D₀)
  have hmul1 := mul_le_mul_of_nonneg_right hterm1 (by positivity : 0 ≤ (q * α) ^ 2 * D₀)
  have h2q : |d_old - α ^ 2 * D₀| * q ^ 2 ≤ epsFun n_r L γ α * ((q * α) ^ 2 * D₀) := by
    have hm := mul_le_mul_of_nonneg_right hd_old (sq_nonneg q)
    have heq : epsFun n_r L γ α * (α ^ 2 * D₀) * q ^ 2 =
        epsFun n_r L γ α * ((q * α) ^ 2 * D₀) := by ring
    linarith
  have h3 := mul_le_mul_of_nonneg_left hsqrt_DD (by positivity : 0 ≤ 30 * L ^ 2)
  linarith

/-- Multi-round Rödl nibble matching theorem for 3-uniform multihypergraphs in our
`StarBound` parameter regime (`|X| ≤ 3 n^2`, `|V| ≤ n`, `D₀ = n^7`, `D₂ ≤ 3 n^7 / n^(2/3)`). -/
public theorem nibble_matching_exists (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ (X V : Type) [Fintype X] [Fintype V] (H : Hypergraph3 X) (S : V → Finset X)
      (n : ℕ),
      N₀ ≤ n →
      Fintype.card X ≤ 3 * n ^ 2 →
      Fintype.card V ≤ n →
      (∀ v, (S v).card ≤ n) →
      (∀ x : X, (n : ℝ) ^ 7 - (n : ℝ) ^ 5 ≤ (H.degOn univ x : ℝ) ∧
        (H.degOn univ x : ℝ) ≤ (n : ℝ) ^ 7) →
      (∀ x y : X, x ≠ y →
        (H.codegOn univ x y : ℝ) ≤ 3 * (n : ℝ) ^ 7 / (n : ℝ) ^ ((2 : ℝ) / 3)) →
      ∃ M : Finset H.E,
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → H.disj e₁ e₂) ∧
        ∀ v : V, (((S v).filter fun x => ¬ ∃ e ∈ M, H.mem e x).card : ℝ) ≤
          (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) := by
  let ξ₀ : ℝ := min ξ (1 / 6)
  have hξ₀_pos : 0 < ξ₀ := lt_min hξ (by norm_num)
  have hξ₀_le_ξ : ξ₀ ≤ ξ := min_le_left _ _
  have hξ₀_le_sixth : ξ₀ ≤ 1 / 6 := min_le_right _ _
  let δ : ℝ := ξ₀ / 20
  have hδ_pos : 0 < δ := by positivity
  let R₀ : ℝ := max 100 (1000 / δ)
  have hR₀_100 : 100 ≤ R₀ := le_max_left _ _
  have hR₀_δ : 1000 / δ ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := by linarith
  let N₀ : ℕ := max 100 ⌈R₀ ^ (1 / δ)⌉₊
  refine ⟨N₀, ?_⟩
  intro X V _ _ H S n hnN hXcard hVcard hScard hdeg0 hcodeg0
  have hn100_nat : 100 ≤ n := (le_max_left 100 _).trans hnN
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100_nat
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  let r : ℝ := (n : ℝ) ^ δ
  have hr_ge_R₀ : R₀ ≤ r := by
    have hceil : R₀ ^ (1 / δ) ≤ (n : ℝ) := by
      have h1 : ⌈R₀ ^ (1 / δ)⌉₊ ≤ n := (le_max_right 100 _).trans hnN
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hR₀_pos.le _) hceil hδ_pos.le
    rw [← Real.rpow_mul hR₀_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hr100 : 100 ≤ r := hR₀_100.trans hr_ge_R₀
  have hr_δ : 1000 / δ ≤ r := hR₀_δ.trans hr_ge_R₀
  have hr_pos : 0 < r := by linarith
  let L : ℝ := 10 * Real.log (n : ℝ)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_hundred_le hn100
  have hL10 : 10 ≤ L := by dsimp only [L]; linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_le : L ≤ r ^ 2 / 100 := by
    have h1 : Real.log (n : ℝ) ≤ r / δ := log_le_rpow_div hnpos hδ_pos
    have h2 : 1 / δ ≤ r / 1000 := by
      rw [div_le_div_iff₀ hδ_pos (by norm_num : (0 : ℝ) < 1000)]
      have h3 := (div_le_iff₀ hδ_pos).mp hr_δ
      linarith
    have h3 : r / δ ≤ r ^ 2 / 1000 := by
      calc r / δ = r * (1 / δ) := by ring
        _ ≤ r * (r / 1000) := mul_le_mul_of_nonneg_left h2 hr_pos.le
        _ = r ^ 2 / 1000 := by ring
    dsimp only [L]
    linarith
  have hL2_le : L ^ 2 ≤ r ^ 4 / 10000 := by
    have h := mul_le_mul hL_le hL_le (by linarith) (by positivity)
    linarith
  have hL3_le : L ^ 3 ≤ r ^ 6 / 1000000 := by
    have h := mul_le_mul hL2_le hL_le (by linarith) (by positivity)
    linarith
  let D₀ : ℝ := (n : ℝ) ^ 7
  let γ : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3)
  let D₂ : ℝ := 3 * D₀ * γ ^ 2
  let α_stop : ℝ := γ * r ^ 10
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hnpos _
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  have hD₂_pos : 0 < D₂ := by dsimp only [D₂]; positivity
  have hαs_pos : 0 < α_stop := by dsimp only [α_stop]; positivity
  have hγ2_eq : γ ^ 2 = ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
    dsimp only [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, ← Real.rpow_neg hnpos.le]
    congr 1; norm_num
  have hD₂_eq : D₂ = 3 * (n : ℝ) ^ 7 / (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [D₂, D₀]
    rw [hγ2_eq, ← div_eq_mul_inv]
  have hn_mul_γ : (n : ℝ) * γ = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [γ]
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hnpos]
    congr 1; norm_num
  have hγ_cube : γ ^ 3 = (n : ℝ)⁻¹ := by
    dsimp only [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, ← Real.rpow_neg_one]
    congr 1; norm_num
  have hr20_eq : r ^ 20 = (n : ℝ) ^ ξ₀ := by
    dsimp only [r, δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    congr 1; push_cast; ring
  have hr20_le_sixth : r ^ 20 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [hr20_eq]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hξ₀_le_sixth
  have hsqrt_eq : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
    congr 1; norm_num
  have hn23_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
  have heps_nn (α : ℝ) (hα : 0 < α) : 0 ≤ epsFun (n : ℝ) L γ α := by
    unfold epsFun; positivity
  have hγ_div_α_le {α : ℝ} (hα : α_stop ≤ α) : γ / α ≤ (r ^ 10)⁻¹ := by
    have hα_pos : 0 < α := lt_of_lt_of_le hαs_pos hα
    rw [div_le_iff₀ hα_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp only [α_stop] at hα
    exact hα
  have heps_le_tenth {α : ℝ} (hα : α_stop ≤ α) : epsFun (n : ℝ) L γ α ≤ 1 / 10 := by
    have hq := hγ_div_α_le hα
    have hq_nn : 0 ≤ γ / α := div_nonneg hγ_pos.le (lt_of_lt_of_le hαs_pos hα).le
    have h1 : ((n : ℝ) ^ 2)⁻¹ ≤ 1 / 10000 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith only [hn100]
    have hr6 : 1000000 ≤ r ^ 6 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hr100 6
      norm_num at h; linarith only [h]
    have h2 : 3000 * L ^ 2 * (γ / α) ≤ 3 / 100 := by
      have ha : L ^ 2 * (γ / α) ≤ (r ^ 4 / 10000) * (r ^ 10)⁻¹ :=
        mul_le_mul hL2_le hq hq_nn (by positivity)
      have hb : (r ^ 4 / 10000) * (r ^ 10)⁻¹ = (10000 * r ^ 6)⁻¹ := by field_simp
      have hc : (10000 * r ^ 6)⁻¹ ≤ 1 / 10000000000 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [hr6]
      linarith only [ha, hb, hc]
    have h3 : 400 * (γ / α) ^ 2 ≤ 1 / 100 := by
      have ha : (γ / α) ^ 2 ≤ ((r ^ 10)⁻¹) ^ 2 := pow_le_pow_left₀ hq_nn hq 2
      have hb : ((r ^ 10)⁻¹) ^ 2 = (r ^ 20)⁻¹ := by field_simp
      have hr20 : (100 : ℝ) ^ 20 ≤ r ^ 20 := pow_le_pow_left₀ (by norm_num) hr100 20
      have hc : (r ^ 20)⁻¹ ≤ 1 / 100000 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (100000 : ℝ) ≤ (100 : ℝ) ^ 20 := by norm_num
        linarith only [hr20, this]
      linarith only [ha, hb, hc]
    unfold epsFun
    linarith only [h1, h2, h3]
  have hD2_le_D {α : ℝ} (hα : α_stop ≤ α) : D₂ ≤ (α ^ 2 * D₀) / 100 := by
    have hα_pos : 0 < α := lt_of_lt_of_le hαs_pos hα
    have hq := hγ_div_α_le hα
    have hq_nn : 0 ≤ γ / α := div_nonneg hγ_pos.le hα_pos.le
    have hq2 : (γ / α) ^ 2 ≤ 1 / 300 := by
      have ha : (γ / α) ^ 2 ≤ ((r ^ 10)⁻¹) ^ 2 := pow_le_pow_left₀ hq_nn hq 2
      have hb : ((r ^ 10)⁻¹) ^ 2 = (r ^ 20)⁻¹ := by field_simp
      have hr20 : (100 : ℝ) ^ 20 ≤ r ^ 20 := pow_le_pow_left₀ (by norm_num) hr100 20
      have hc : (r ^ 20)⁻¹ ≤ 1 / 300 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (300 : ℝ) ≤ (100 : ℝ) ^ 20 := by norm_num
        linarith only [hr20, this]
      linarith only [ha, hb, hc]
    have h1 : D₂ = 3 * (γ / α) ^ 2 * (α ^ 2 * D₀) := by
      dsimp only [D₂]; field_simp
    rw [h1]
    have h2 : 3 * (γ / α) ^ 2 ≤ 1 / 100 := by linarith only [hq2]
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ α ^ 2 * D₀)
    linarith only [hmul]
  have hD_ge_one {α : ℝ} (hα : α_stop ≤ α) : 1 ≤ α ^ 2 * D₀ := by
    have hr1 : 1 ≤ r ^ 10 := one_le_pow₀ (by linarith only [hr100])
    have hγ_le_α : γ ≤ α := by
      calc γ = γ * 1 := (mul_one _).symm
        _ ≤ γ * r ^ 10 := mul_le_mul_of_nonneg_left hr1 hγ_pos.le
        _ = α_stop := rfl
        _ ≤ α := hα
    have h1 : γ ^ 2 * D₀ ≤ α ^ 2 * D₀ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_pos.le hγ_le_α 2) hD₀_pos.le
    have h2 : (1 : ℝ) ≤ γ ^ 2 * D₀ := by
      rw [hγ2_eq]
      dsimp only [D₀]
      rw [inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hnpos _)]
      have hp : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (7 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      simpa using hp
    linarith only [h1, h2]
  have hprob_lt (U : Finset X) :
      (U.card : ℝ) * Real.exp (1 - 2 * L) +
        2 * ((U.card : ℝ) + (Fintype.card V : ℝ)) * Real.exp (-L) < 1 := by
    have hU_le : (U.card : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
      have h1 : U.card ≤ Fintype.card X := card_le_univ U
      exact_mod_cast h1.trans hXcard
    have hV_le : (Fintype.card V : ℝ) ≤ (n : ℝ) := by exact_mod_cast hVcard
    have hexpL : Real.exp (-L) = ((n : ℝ) ^ 10)⁻¹ := by
      dsimp only [L]
      rw [Real.exp_neg,
        show (10 : ℝ) * Real.log (n : ℝ) = ((10 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hnpos]
    have hexp2L : Real.exp (1 - 2 * L) ≤ 3 * ((n : ℝ) ^ 20)⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      have he1 : Real.exp 1 ≤ 3 := by
        have hb := exp_le_one_add_add_sq (x := (1 : ℝ)) (by norm_num)
        linarith only [hb]
      have h2L : Real.exp (2 * L) = (n : ℝ) ^ 20 := by
        dsimp only [L]
        rw [show 2 * (10 * Real.log (n : ℝ)) = ((20 : ℕ) : ℝ) * Real.log (n : ℝ) by ring,
          Real.exp_natCast_mul, Real.exp_log hnpos]
      rw [h2L]
      exact mul_le_mul_of_nonneg_right he1 (by positivity)
    have hT1 : (U.card : ℝ) * Real.exp (1 - 2 * L) ≤ 1 / 4 := by
      calc (U.card : ℝ) * Real.exp (1 - 2 * L)
          ≤ (3 * (n : ℝ) ^ 2) * (3 * ((n : ℝ) ^ 20)⁻¹) :=
            mul_le_mul hU_le hexp2L (Real.exp_pos _).le (by positivity)
        _ = 9 / (n : ℝ) ^ 18 := by field_simp; ring
        _ ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h18 : (100 : ℝ) ^ 18 ≤ (n : ℝ) ^ 18 := pow_le_pow_left₀ (by norm_num) hn100 18
            have h36 : (36 : ℝ) ≤ (100 : ℝ) ^ 18 := by norm_num
            linarith only [h18, h36]
    have hT2 : 2 * ((U.card : ℝ) + (Fintype.card V : ℝ)) * Real.exp (-L) ≤ 1 / 4 := by
      rw [hexpL]
      have hsum_le : (U.card : ℝ) + (Fintype.card V : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        nlinarith only [hU_le, hV_le, hn100]
      calc 2 * ((U.card : ℝ) + (Fintype.card V : ℝ)) * ((n : ℝ) ^ 10)⁻¹
          ≤ 2 * (4 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 10)⁻¹ := by
            have := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = 8 / (n : ℝ) ^ 8 := by field_simp; ring
        _ ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h8 : (100 : ℝ) ^ 8 ≤ (n : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hn100 8
            have h32 : (32 : ℝ) ≤ (100 : ℝ) ^ 8 := by norm_num
            linarith only [h8, h32]
    linarith only [hT1, hT2]
  let K : ℕ := ⌈40 * Real.log (n : ℝ)⌉₊
  have hK_le : (K : ℝ) ≤ 5 * L := by
    have h1 : (K : ℝ) < 40 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [L]
    linarith only [h1, hlog1]
  have hnoise_le : (K : ℝ) * (60 * L ^ 2 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : (K : ℝ) * (60 * L ^ 2 * Real.sqrt (n : ℝ)) ≤ 300 * L ^ 3 * Real.sqrt (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 60 * L ^ 2 * Real.sqrt (n : ℝ))
      linarith only [hm]
    have h2 : 300 * L ^ 3 ≤ r ^ 20 := by
      have hr6_nn : 0 ≤ r ^ 6 := by positivity
      have hr14 : 1 ≤ r ^ 14 := one_le_pow₀ (by linarith only [hr100])
      have hmul : r ^ 6 ≤ r ^ 20 := by
        calc r ^ 6 = r ^ 6 * 1 := (mul_one _).symm
          _ ≤ r ^ 6 * r ^ 14 := mul_le_mul_of_nonneg_left hr14 hr6_nn
          _ = r ^ 20 := by ring
      linarith only [hL3_le, hr6_nn, hmul]
    have h3 : 300 * L ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := h2.trans hr20_le_sixth
    calc (K : ℝ) * (60 * L ^ 2 * Real.sqrt (n : ℝ))
        ≤ 300 * L ^ 3 * Real.sqrt (n : ℝ) := h1
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_comm, hsqrt_eq]
  -- Inductive multi-round execution for k ≤ K
  have hiter : ∀ k : ℕ, k ≤ K →
      ∃ (U : Finset X) (M : Finset H.E) (α : ℝ),
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → H.disj e₁ e₂) ∧
        (∀ e ∈ M, ∀ x, H.mem e x → x ∉ U) ∧
        0 < α ∧
        (∀ v : V, ((S v ∩ U).card : ℝ) ≤
          α * (n : ℝ) + (k : ℝ) * (60 * L ^ 2 * Real.sqrt (n : ℝ))) ∧
        (∀ v : V, (((S v \ U).filter fun x => ¬ ∃ e ∈ M, H.mem e x).card : ℝ) ≤
          (k : ℝ) * (7200 * L ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3))) ∧
        (α ≤ α_stop ∨
          (α ≤ (97 / 100 : ℝ) ^ k ∧
           ∀ x ∈ U, |(H.degOn U x : ℝ) - α ^ 2 * D₀| ≤ epsFun (n : ℝ) L γ α * (α ^ 2 * D₀))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨univ, ∅, 1, fun _ h => absurd h (notMem_empty _),
        fun _ h => absurd h (notMem_empty _), zero_lt_one, ?_, ?_, Or.inr ⟨by norm_num, ?_⟩⟩
      · intro v
        simp only [inter_univ, one_mul, Nat.cast_zero, zero_mul, add_zero]
        exact_mod_cast hScard v
      · intro v; simp
      · intro x _
        have hd := hdeg0 x
        have h1 : |(H.degOn univ x : ℝ) - 1 ^ 2 * D₀| ≤ (n : ℝ) ^ 5 := by
          dsimp only [D₀]
          rw [abs_le]; constructor <;> linarith only [hd.1, hd.2]
        have h2 : ((n : ℝ) ^ 2)⁻¹ * (1 ^ 2 * D₀) = (n : ℝ) ^ 5 := by
          dsimp only [D₀]; field_simp
        have h3 : ((n : ℝ) ^ 2)⁻¹ ≤ epsFun (n : ℝ) L γ 1 := by
          unfold epsFun
          have ha : 0 ≤ 3000 * L ^ 2 * (γ / 1) := by positivity
          have hb : 0 ≤ 400 * (γ / 1) ^ 2 := by positivity
          linarith only [ha, hb]
        have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 ^ 2 * D₀)
        linarith only [h1, h2, h4]
    | succ k ih =>
      intro hk1
      obtain ⟨U, M, α, hMdisj, hMU, hα_pos, hsurv, hwaste, hstate⟩ := ih (Nat.le_of_succ_le hk1)
      rcases hstate with hstop | ⟨hα_pow, hdegU⟩
      · refine ⟨U, M, α, hMdisj, hMU, hα_pos, ?_, ?_, Or.inl hstop⟩
        · intro v
          have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          have hm := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 60 * L ^ 2 * Real.sqrt (n : ℝ))
          linarith only [hsurv v, hm]
        · intro v
          have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          have hm := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 7200 * L ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3))
          linarith only [hwaste v, hm]
      · by_cases hstop : α ≤ α_stop
        · refine ⟨U, M, α, hMdisj, hMU, hα_pos, ?_, ?_, Or.inl hstop⟩
          · intro v
            have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            have hm := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 60 * L ^ 2 * Real.sqrt (n : ℝ))
            linarith only [hsurv v, hm]
          · intro v
            have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            have hm := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 7200 * L ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3))
            linarith only [hwaste v, hm]
        · have hα_ge : α_stop ≤ α := le_of_not_ge hstop
          let Dk : ℝ := α ^ 2 * D₀
          have hdeg_step : ∀ x ∈ U, (1 - epsFun (n : ℝ) L γ α) * Dk ≤ (H.degOn U x : ℝ) ∧
              (H.degOn U x : ℝ) ≤ (1 + epsFun (n : ℝ) L γ α) * Dk := by
            intro x hx
            have ha := abs_le.mp (hdegU x hx)
            dsimp only [Dk]
            constructor <;> linarith only [ha.1, ha.2]
          have hcodeg_step : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (H.codegOn U x y : ℝ) ≤ D₂ := by
            intro x _ y _ hne
            have hsub : H.codegOn U x y ≤ H.codegOn univ x y := by
              unfold Hypergraph3.codegOn Hypergraph3.edgesOn
              apply card_le_card; intro e he
              simp only [mem_filter, mem_univ, true_and] at he ⊢
              exact he.2
            have hcast : (H.codegOn U x y : ℝ) ≤ (H.codegOn univ x y : ℝ) := by exact_mod_cast hsub
            rw [hD₂_eq]; exact hcast.trans (hcodeg0 x y hne)
          obtain ⟨q, Mnew, Wnew, U', ⟨hq_lo, hq_hi⟩, hMnew_sub, hMnew_disj, _, hU'sub,
              hMnewU', hcov_or_W, hdeg_new, hstar_new, hwaste_new⟩ :=
            nibble_step H U S Dk D₂ (epsFun (n : ℝ) L γ α) L
              (hD_ge_one hα_ge) hD₂_pos (heps_nn α hα_pos) (heps_le_tenth hα_ge)
              (hD2_le_D hα_ge) hL1 hdeg_step hcodeg_step (hprob_lt U)
          let M' : Finset H.E := M ∪ Mnew
          let α' : ℝ := q * α
          have hα'_pos : 0 < α' := by dsimp only [α']; positivity
          have hM'_disj : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → H.disj e₁ e₂ := by
            intro e₁ he₁ e₂ he₂ hne
            rcases mem_union.mp he₁ with h1 | h1 <;> rcases mem_union.mp he₂ with h2 | h2
            · exact hMdisj e₁ h1 e₂ h2 hne
            · intro x ⟨hx1, hx2⟩
              exact hMU e₁ h1 x hx1 (H.mem_of_mem_edgesOn (hMnew_sub h2) hx2)
            · intro x ⟨hx1, hx2⟩
              exact hMU e₂ h2 x hx2 (H.mem_of_mem_edgesOn (hMnew_sub h1) hx1)
            · exact hMnew_disj e₁ h1 e₂ h2 hne
          have hM'U' : ∀ e ∈ M', ∀ x, H.mem e x → x ∉ U' := by
            intro e he x hmx hxU'
            rcases mem_union.mp he with h1 | h1
            · exact hMU e h1 x hmx (hU'sub hxU')
            · exact hMnewU' e h1 x hmx hxU'
          have hsurv' : ∀ v : V, ((S v ∩ U').card : ℝ) ≤
              α' * (n : ℝ) + ((k + 1 : ℕ) : ℝ) * (60 * L ^ 2 * Real.sqrt (n : ℝ)) := by
            intro v
            have hs_le_n : ((S v ∩ U).card : ℝ) ≤ (n : ℝ) := by
              have hsub : (S v ∩ U).card ≤ (S v).card := card_le_card inter_subset_left
              exact_mod_cast hsub.trans (hScard v)
            push_cast
            exact step_surv_arith hn1 (Nat.cast_nonneg k)
              (by linarith only [hq_lo]) (by linarith only [hq_hi]) hs_le_n (hsurv v) (hstar_new v)
          have hwaste' : ∀ v : V, (((S v \ U').filter fun x => ¬ ∃ e ∈ M', H.mem e x).card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * (7200 * L ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
            intro v
            have hsub_w : (S v \ U').filter (fun x => ¬ ∃ e ∈ M', H.mem e x) ⊆
                ((S v \ U).filter fun x => ¬ ∃ e ∈ M, H.mem e x) ∪ (S v ∩ Wnew) := by
              intro x hx
              have ⟨hxSU', hncov⟩ := mem_filter.mp hx
              have ⟨hxS, hxnotU'⟩ := mem_sdiff.mp hxSU'
              rw [mem_union]
              by_cases hxU : x ∈ U
              · right
                refine mem_inter.mpr ⟨hxS, ?_⟩
                rcases hcov_or_W x hxU hxnotU' with ⟨e, heMnew, hmx⟩ | hxW
                · exact False.elim (hncov ⟨e, mem_union_right M heMnew, hmx⟩)
                · exact hxW
              · left
                exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxS, hxU⟩,
                  fun ⟨e, heM, hmx⟩ => hncov ⟨e, mem_union_left Mnew heM, hmx⟩⟩
            have hcard_add : (((S v \ U').filter fun x => ¬ ∃ e ∈ M', H.mem e x).card : ℝ) ≤
                (((S v \ U).filter fun x => ¬ ∃ e ∈ M, H.mem e x).card : ℝ) +
                ((S v ∩ Wnew).card : ℝ) := by
              exact_mod_cast (card_le_card hsub_w).trans (card_union_le _ _)
            have hs_le_2αn : ((S v ∩ U).card : ℝ) ≤ 2 * α * (n : ℝ) := by
              have hk_le_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk1
              have hnoise_k : (k : ℝ) * (60 * L ^ 2 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
                (mul_le_mul_of_nonneg_right hk_le_K (by positivity)).trans hnoise_le
              have hαn_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ α * (n : ℝ) := by
                have hr1 : 1 ≤ r ^ 10 := one_le_pow₀ (by linarith only [hr100])
                have hγ_le : γ ≤ α := by
                  calc γ = γ * 1 := (mul_one _).symm
                    _ ≤ γ * r ^ 10 := mul_le_mul_of_nonneg_left hr1 hγ_pos.le
                    _ ≤ α := hα_ge
                calc (n : ℝ) ^ ((2 : ℝ) / 3) = γ * (n : ℝ) := by rw [mul_comm, hn_mul_γ]
                  _ ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_right hγ_le hnpos.le
              linarith only [hsurv v, hnoise_k, hαn_ge]
            have hα_le_1 : α ≤ 1 :=
              hα_pow.trans (pow_le_one₀ (by norm_num) (by norm_num))
            have hγ_div_le1 : γ / α ≤ 1 :=
              (hγ_div_α_le hα_ge).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hr100])))
            have hw_one : ((S v ∩ Wnew).card : ℝ) ≤ 7200 * L ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
              step_waste_arith hn1 hL1 hα_pos hα_le_1 hγ_pos hD₀_pos hn_mul_γ hn23_ge1
                hγ_div_le1 hs_le_2αn (hwaste_new v)
            push_cast
            linarith only [hcard_add, hwaste v, hw_one]
          have hdeg' : ∀ x ∈ U', |(H.degOn U' x : ℝ) - α' ^ 2 * D₀| ≤
              epsFun (n : ℝ) L γ α' * (α' ^ 2 * D₀) := fun x hxU' =>
            step_deg_arith hα_pos hq_lo hq_hi hγ_pos hD₀_pos
              (hdegU x (hU'sub hxU')) (hdeg_new x hxU')
          have hα'_pow : α' ≤ (97 / 100 : ℝ) ^ (k + 1) := by
            rw [pow_succ']
            dsimp only [α']
            exact mul_le_mul hq_hi hα_pow hα_pos.le (by norm_num)
          exact ⟨U', M', α', hM'_disj, hM'U', hα'_pos, hsurv', hwaste', Or.inr ⟨hα'_pow, hdeg'⟩⟩
  -- Apply hiter at k = K
  obtain ⟨U, M, α, hMdisj, _, _, hsurvK, hwasteK, hstateK⟩ := hiter K le_rfl
  have hα_stop : α ≤ α_stop := by
    rcases hstateK with hstop | ⟨hpow, _⟩
    · exact hstop
    · have h1 : (97 / 100 : ℝ) ^ K ≤ Real.exp (-(3 / 100 : ℝ) * (K : ℝ)) := by
        have h := one_sub_pow_le_exp (x := (3 / 100 : ℝ)) (by norm_num) K
        norm_num at h
        exact h.trans_eq (by congr 1; ring)
      have hK_ge : 40 * Real.log (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      have h2 : Real.exp (-(3 / 100 : ℝ) * (K : ℝ)) ≤ (n : ℝ)⁻¹ := by
        rw [← Real.exp_log hnpos, ← Real.exp_neg]
        apply Real.exp_le_exp.mpr
        linarith only [hK_ge, hlog1]
      have h3 : (n : ℝ)⁻¹ ≤ α_stop := by
        rw [← hγ_cube]
        dsimp only [α_stop]
        have hγ_le1 : γ ≤ 1 := by
          dsimp only [γ]
          exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
        have hγ2_le1 : γ ^ 2 ≤ 1 := by nlinarith only [hγ_pos, hγ_le1]
        have hr1 : 1 ≤ r ^ 10 := one_le_pow₀ (by linarith only [hr100])
        have hγ3 : γ ^ 3 ≤ γ := by
          calc γ ^ 3 = γ * γ ^ 2 := by ring
            _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hγ2_le1 hγ_pos.le
            _ = γ := mul_one _
        calc γ ^ 3 ≤ γ := hγ3
          _ = γ * 1 := (mul_one _).symm
          _ ≤ γ * r ^ 10 := mul_le_mul_of_nonneg_left hr1 hγ_pos.le
      linarith only [hpow, h1, h2, h3]
  refine ⟨M, hMdisj, fun v => ?_⟩
  have hsub : (S v).filter (fun x => ¬ ∃ e ∈ M, H.mem e x) ⊆
      (S v ∩ U) ∪ ((S v \ U).filter fun x => ¬ ∃ e ∈ M, H.mem e x) := by
    intro x hx
    have ⟨hxS, hnc⟩ := mem_filter.mp hx
    rw [mem_union]
    by_cases hxU : x ∈ U
    · exact Or.inl (mem_inter.mpr ⟨hxS, hxU⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxS, hxU⟩, hnc⟩)
  have hcard_le : (((S v).filter fun x => ¬ ∃ e ∈ M, H.mem e x).card : ℝ) ≤
      ((S v ∩ U).card : ℝ) + (((S v \ U).filter fun x => ¬ ∃ e ∈ M, H.mem e x).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h1 : α * (n : ℝ) ≤ r ^ 10 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hm := mul_le_mul_of_nonneg_right hα_stop hnpos.le
    calc α * (n : ℝ) ≤ α_stop * (n : ℝ) := hm
      _ = r ^ 10 * ((n : ℝ) * γ) := by dsimp only [α_stop]; ring
      _ = r ^ 10 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hn_mul_γ]
  have h2 : (K : ℝ) * (7200 * L ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
      36000 * L ^ 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hm := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 7200 * L ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3))
    linarith only [hm]
  have h3 : r ^ 10 + 1 + 36000 * L ^ 3 ≤ r ^ 20 := by
    have hr10_ge : 10000 ≤ r ^ 10 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hr100 10
      have h0 : (10000 : ℝ) ≤ (100 : ℝ) ^ 10 := by norm_num
      linarith only [h, h0]
    have ha : 2 * r ^ 10 ≤ r ^ 20 := by
      have : r ^ 20 = r ^ 10 * r ^ 10 := by ring
      nlinarith only [hr10_ge, this]
    have hb : 36000 * L ^ 3 ≤ r ^ 6 := by
      have hr6_nn : 0 ≤ r ^ 6 := by positivity
      linarith only [hL3_le, hr6_nn]
    have hc : r ^ 6 + 1 ≤ r ^ 10 := by
      have hr4 : 100 ≤ r ^ 4 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hr100 4
        have h0 : (100 : ℝ) ≤ (100 : ℝ) ^ 4 := by norm_num
        linarith only [h, h0]
      have h10 : r ^ 10 = r ^ 6 * r ^ 4 := by ring
      have hr6_ge1 : 1 ≤ r ^ 6 := one_le_pow₀ (by linarith only [hr100])
      nlinarith only [hr4, h10, hr6_ge1]
    linarith only [ha, hb, hc]
  have hcomb : (((S v).filter fun x => ¬ ∃ e ∈ M, H.mem e x).card : ℝ) ≤
      r ^ 20 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3))
    linarith only [hcard_le, hsurvK v, hwasteK v, hnoise_le, h1, h2, h4]
  calc (((S v).filter fun x => ¬ ∃ e ∈ M, H.mem e x).card : ℝ)
      ≤ r ^ 20 * (n : ℝ) ^ ((2 : ℝ) / 3) := hcomb
    _ = (n : ℝ) ^ ξ₀ * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hr20_eq]
    _ = (n : ℝ) ^ ((2 : ℝ) / 3 + ξ₀) := by rw [← Real.rpow_add hnpos, add_comm]
    _ ≤ (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hξ₀_le_ξ])

end
end LocalLeave.Nibble
