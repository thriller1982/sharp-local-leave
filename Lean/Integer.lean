module
public import Bridge
import Mathlib.Tactic
open Finset Classical FractionalTripartite
namespace LocalLeave.Auxiliary
noncomputable section

/-- Asymptotic form of the 3-uniform matching hypothesis (Gould–Kelly Theorem 1.4
applied at t = ⌈n^(2/3)⌉, D = n^7, D₂ ≤ 3D/t). No axiom is postulated. -/
@[expose] public def AsymptoticStarBound (ξ : ℝ) : Prop :=
  ∃ (N₀ : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] (n : ℕ), N₀ ≤ n → Fintype.card V ≤ n →
      StarBound V n ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ (C * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ))

private theorem empty_matching {X : Type} : Matching (fun _ _ _ : X => False) where
  flip h := False.elim h
  swap h := False.elim h
  unique h := False.elim h

private theorem ceil_two_thirds_bounds (n : ℕ) (h5 : 5 ≤ n) :
    3 ≤ ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ ∧ ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ ≤ n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast h5
  have h2 : (2 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    have hpow : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num
    rw [hpow]
    nlinarith
  have h3 : 2 < ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by
    exact_mod_cast h2.trans_le (Nat.le_ceil _)
  refine ⟨by omega, Nat.ceil_le.mpr ?_⟩
  simpa [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n) (by norm_num : (2 : ℝ) / 3 ≤ 1)

/-- Asymptotic integral deficit bound in the directed-triangle model, conditional
solely on the explicit `AsymptoticStarBound ξ` matching hypothesis. -/
public theorem asymptotic_integer_bound (ξ : ℝ) (hξ : 0 < ξ)
    (input : AsymptoticStarBound ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V E T : Type} [Fintype V] [Fintype E] [Fintype T]
        (G : DirectedTriangles V (E × Bool) T) (R : G.Reversal),
        (∀ e, R.arc (e, false) = (e, true)) →
        (∀ a, Function.Injective (fun i => (G.edge a i).1)) →
        (∀ i j, i ≠ j → (univ.filter (fun a => i ∈ edges G a ∧ j ∈ edges G a)).card ≤ 2) →
        ∀ (l r : E → V),
        (∀ e, G.tail (e, false) = l e) →
        (∀ e, G.tail (e, true) = r e) →
        (∀ e, l e ≠ r e) →
        ∀ (n : ℕ), Fintype.card V ≤ n → Fintype.card E ≤ n ^ 2 →
        (∀ v, (star l r v).card ≤ n) →
        ∀ (p : ℝ), 1 ≤ p → p ≤ 7 →
        ∃ K : E → E → E → Prop, Matching K ∧
          (∀ i j k, K i j k → ∃ a, i ∈ edges G a ∧ j ∈ edges G a ∧ k ∈ edges G a ∧
            i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
          (∑ v, ((leave l r K v).card : ℝ) ^ p) ^ (1 / p) ≤
            3 / 2 * DirectedTriangles.lp p (G.deficit 1) +
              C * (n : ℝ) ^ (1 / p + 2 / 3 + ξ) := by
  obtain ⟨N₀, C₀, hC₀, hstarB⟩ := input
  let N₁ := max 5 N₀
  let C : ℝ := max (C₀ + 9 / 2) (N₁ : ℝ)
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro V E T _ _ _ G R rev inj simple l r hl hr hne n hv he hstar p hp hu
  have hp0 : 0 < p := by linarith
  have hdef_nn : 0 ≤ DirectedTriangles.lp p (G.deficit 1) := by
    unfold DirectedTriangles.lp
    exact Real.rpow_nonneg (sum_nonneg fun v _ =>
      Real.rpow_nonneg (le_max' _ _ (mem_insert_self _ _)) _) _
  by_cases hn0 : n = 0
  · subst hn0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)
    refine ⟨fun _ _ _ => False, empty_matching, fun _ _ _ h => False.elim h, ?_⟩
    have h0 : (∑ v : V, ((leave l r (fun _ _ _ => False) v).card : ℝ) ^ p) ^ (1 / p) = 0 := by
      simp
      exact Real.zero_rpow (by positivity)
    rw [h0]
    have hrhs : 0 ≤ C * ((0 : ℕ) : ℝ) ^ (1 / p + 2 / 3 + ξ) := by
      exact mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
    linarith
  by_cases hbig : N₁ ≤ n
  · have h5 : 5 ≤ n := (le_max_left 5 N₀).trans hbig
    have hN₀ : N₀ ≤ n := (le_max_right 5 N₀).trans hbig
    let t := ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
    obtain ⟨ht3, htn⟩ := ceil_two_thirds_bounds n h5
    let B : ℝ := C₀ * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ)
    have hB : 0 ≤ B := mul_nonneg hC₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    obtain ⟨K, hK, hsupp, hbd⟩ := integer_of_starBound G R rev inj simple l r hl hr hne n t
      h5 ht3 hv he htn hstar B hB (hstarB V n hN₀ hv) p hp hu
    refine ⟨K, hK, hsupp, hbd.trans ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnpos : (0 : ℝ) < n := by linarith
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) :=
      Real.one_le_rpow hn1 (by linarith)
    have hpow2 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have ht_le : (t : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)).le
    have herr : B + 7 / 4 * (t : ℝ) + 1 ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) := by
      have hC_ge : C₀ + 9 / 2 ≤ C := le_max_left _ _
      have h1 : B + 7 / 4 * (t : ℝ) + 1 ≤ (C₀ + 9 / 2) * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) := by
        dsimp only [B]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
    have hV : (Fintype.card V : ℝ) ^ (1 / p) ≤ (n : ℝ) ^ (1 / p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hv) (by positivity)
    have hcomb : (Fintype.card V : ℝ) ^ (1 / p) * (B + 7 / 4 * (t : ℝ) + 1) ≤
        C * (n : ℝ) ^ (1 / p + 2 / 3 + ξ) := by
      calc (Fintype.card V : ℝ) ^ (1 / p) * (B + 7 / 4 * (t : ℝ) + 1)
          ≤ (n : ℝ) ^ (1 / p) * (C * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ)) :=
            mul_le_mul hV herr (by positivity) (by positivity)
        _ = C * ((n : ℝ) ^ (1 / p) * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ)) := by ring
        _ = C * (n : ℝ) ^ (1 / p + 2 / 3 + ξ) := by
            rw [← Real.rpow_add hnpos, add_assoc]
    linarith
  · refine ⟨fun _ _ _ => False, empty_matching, fun _ _ _ h => False.elim h, ?_⟩
    have hn_le : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (show n ≤ N₁ by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnpos : (0 : ℝ) < n := by linarith
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) :=
      Real.one_le_rpow hn1 (by linarith)
    have hcard (v : V) : ((leave l r (fun _ _ _ => False) v).card : ℝ) ≤ n := by
      have hsub : leave l r (fun _ _ _ => False) v ⊆ star l r v := by
        intro e he
        simp only [leave, star, mem_filter, mem_univ, true_and] at he ⊢
        exact he.1
      exact_mod_cast (card_le_card hsub).trans (hstar v)
    have hsum : (∑ v : V, ((leave l r (fun _ _ _ => False) v).card : ℝ) ^ p) ^ (1 / p) ≤
        (n : ℝ) ^ (1 / p) * (n : ℝ) := by
      have h1 : (∑ v : V, ((leave l r (fun _ _ _ => False) v).card : ℝ) ^ p) ≤
          (Fintype.card V : ℝ) * (n : ℝ) ^ p := by
        calc (∑ v : V, ((leave l r (fun _ _ _ => False) v).card : ℝ) ^ p)
            ≤ ∑ _v : V, (n : ℝ) ^ p :=
              sum_le_sum fun v _ => Real.rpow_le_rpow (Nat.cast_nonneg _) (hcard v) hp0.le
          _ = (Fintype.card V : ℝ) * (n : ℝ) ^ p := by
              rw [sum_const, card_univ, nsmul_eq_mul]
      have h2 := Real.rpow_le_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        h1 (by positivity : 0 ≤ 1 / p)
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
      have hV : (Fintype.card V : ℝ) ^ (1 / p) ≤ (n : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hv) (by positivity)
      exact h2.trans (mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg n))
    have hcomb : (n : ℝ) ^ (1 / p) * (n : ℝ) ≤ C * (n : ℝ) ^ (1 / p + 2 / 3 + ξ) := by
      have hC_ge : (N₁ : ℝ) ≤ C := le_max_right _ _
      have hstep : (n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) := by
        calc (n : ℝ) ≤ (N₁ : ℝ) := hn_le
          _ ≤ C := hC_ge
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ) := mul_le_mul_of_nonneg_left hpow1 hC
      calc (n : ℝ) ^ (1 / p) * (n : ℝ)
          ≤ (n : ℝ) ^ (1 / p) * (C * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = C * ((n : ℝ) ^ (1 / p) * (n : ℝ) ^ ((2 : ℝ) / 3 + ξ)) := by ring
        _ = C * (n : ℝ) ^ (1 / p + 2 / 3 + ξ) := by
            rw [← Real.rpow_add hnpos, add_assoc]
    linarith

end
end LocalLeave.Auxiliary
