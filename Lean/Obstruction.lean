module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

open Set Filter Topology
namespace LocalLeave
noncomputable section

@[expose] public def gap (p x : ℝ) : ℝ :=
  (2-x)^p * (x^p+x) - ((3-x)/2)^p * (1+x)

private def slopeGap (p x : ℝ) : ℝ :=
  (-1*p*(2-x)^(p-1))*(x^p+x) + (2-x)^p*(1*p*x^(p-1)+1) -
    ((-1/2*p*((3-x)/2)^(p-1))*(1+x) + ((3-x)/2)^p*1)

private theorem gap_deriv (p : ℝ) (hp : 7 < p) (x : ℝ) :
    HasDerivAt (gap p) (slopeGap p x) x := by
  have X : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have A := (X.const_sub 2).rpow_const (p := p) (Or.inr (by linarith))
  have B := X.rpow_const (p := p) (Or.inr (by linarith))
  have C := ((X.const_sub 3).div_const 2).rpow_const (p := p) (Or.inr (by linarith))
  exact (A.mul (B.add X)).sub (C.mul (X.const_add 1))

private theorem curvature (p : ℝ) (hp : 7 < p) :
    HasDerivAt (slopeGap p) (p*(p-7)/2) 1 := by
  have X : HasDerivAt (fun y : ℝ => y) 1 1 := hasDerivAt_id' 1
  have A (r : ℝ) (hr : 1 ≤ r) := (X.const_sub 2).rpow_const (p := r) (Or.inr hr)
  have B (r : ℝ) (hr : 1 ≤ r) := X.rpow_const (p := r) (Or.inr hr)
  have C (r : ℝ) (hr : 1 ≤ r) := ((X.const_sub 3).div_const 2).rpow_const (p := r) (Or.inr hr)
  have h : 1 ≤ p := by linarith
  have h' : 1 ≤ p-1 := by linarith
  have d := ((((A _ h').const_mul (-1*p)).mul ((B _ h).add X)).add
    ((A _ h).mul (((B _ h').const_mul (1*p)).add_const 1))).sub
    ((((C _ h').const_mul (-1/2*p)).mul (X.const_add 1)).add ((C _ h).mul_const 1))
  convert d using 1
  · rfl
  · norm_num [Pi.add_apply]
    ring

public theorem obstruction (p : ℝ) (hp : 7 < p) :
    ∃ x : ℚ, 1 < (x : ℝ) ∧ (x : ℝ) < 3/2 ∧ 0 < gap p x := by
  have hd := curvature p hp
  have hp0 : 0 < p*(p-7)/2 := by have := sub_pos.mpr hp; positivity
  have h : ∀ᶠ y in 𝓝[>] (1:ℝ), 0 < slopeGap p y := by
    have he := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (show Ioi (1:ℝ) ⊆ {1}ᶜ by intro x hx; exact ne_of_gt hx))
    filter_upwards [he.eventually (lt_mem_nhds hp0),self_mem_nhdsWithin] with y hy hy1
    change 0 < slope (slopeGap p) 1 y at hy
    have hz : slopeGap p 1 = 0 := by norm_num [slopeGap]; ring
    rw [slope_def_field,hz,sub_zero] at hy
    simpa using (lt_div_iff₀ (sub_pos.mpr (show 1 < y from hy1))).mp hy
  obtain ⟨b,hb,hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp h)
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (lt_min hb (show (1:ℝ) < 3/2 by norm_num))
  refine ⟨x,hx,(lt_min_iff.mp hx').2,?_⟩
  obtain ⟨c,hh,he⟩ := exists_hasDerivAt_eq_slope _ _ hx
    (fun y _ => (gap_deriv p hp y).continuousAt.continuousWithinAt) (fun y _ => gap_deriv p hp y)
  have hpos : 0 < slopeGap p c := hs ⟨hh.1,hh.2.trans (lt_min_iff.mp hx').1⟩
  rw [he, show gap p 1 = 0 by norm_num [gap],sub_zero] at hpos
  simpa using (lt_div_iff₀ (sub_pos.mpr hx)).mp hpos
/-- The two forced mean residuals exceed the proposed p-th power budget. -/
public theorem mean_obstruction (p : ℝ) (hp : 7 < p) :
    ∃ x : ℚ, 1 < (x : ℝ) ∧ (x : ℝ) < 3/2 ∧
      (1 + (x : ℝ)) * ((3/2) * (1-(x : ℝ)/3)) ^ p <
        ((x : ℝ)*(2-(x : ℝ))) ^ p + (x : ℝ)*(2-(x : ℝ)) ^ p := by
  obtain ⟨x,h1,h2,h⟩ := obstruction p hp
  refine ⟨x,h1,h2,?_⟩
  rw [show (3/2:ℝ)*(1-(x:ℝ)/3) = (3-(x:ℝ))/2 by ring,
      Real.mul_rpow (show 0 ≤ (x:ℝ) by linarith) (show 0 ≤ 2-(x:ℝ) by linarith)]
  unfold gap at h
  linarith

end
end LocalLeave
