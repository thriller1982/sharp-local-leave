module
public import Endpoint
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace LocalLeave

/-- Each endpoint receives a fraction of the common dual price. -/
public theorem interpolate (a b t p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : t * (a^3+b^3) = a^2+b^2) (hp : 1 ≤ p) (hu : p ≤ 7) :
    b * (t*a)^p + a * (t*b)^p ≤ a+b := by
  have hd : 0 < a^3+b^3 := by positivity
  have hpos : 0 < t := by by_contra! h; have := mul_nonpos_of_nonpos_of_nonneg h hd.le; nlinarith
  have h1 : b * (t*a) + a * (t*b) ≤ a+b := by
    apply le_of_mul_le_mul_right _ hd
    calc
      _ = a*b*(t*(a^3+b^3))*2 := by ring
      _ ≤ _ := by rw [ht]; exact endpoint_one a b ha.le hb.le
  have h7 : b * (t*a)^7 + a * (t*b)^7 ≤ a+b := by
    apply le_of_mul_le_mul_right _ (pow_pos hd 7)
    calc
      _ = a*b*(t*(a^3+b^3))^7*(a^6+b^6) := by ring
      _ ≤ _ := by rw [ht]; exact endpoint_seven a b ha.le hb.le
  let u := (7-p)/6
  let v := (p-1)/6
  have hu0 : 0 ≤ u := by unfold u; linarith
  have hv0 : 0 ≤ v := by unfold v; linarith
  have huv : u+v=1 := by unfold u v; ring
  have bound (x : ℝ) (hx : 0 < x) : x^p ≤ u*x+v*x^7 := by
    have H := (convexOn_rpow_left hx).2 (Set.mem_univ (1 : ℝ))
      (Set.mem_univ (7 : ℝ)) hu0 hv0 huv
    simp only [smul_eq_mul, show u*1+v*7=p by unfold u v; ring,
      Real.rpow_one, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at H
    exact H
  calc
    _ ≤ b * (u*(t*a)+v*(t*a)^7) + a * (u*(t*b)+v*(t*b)^7) :=
      add_le_add (mul_le_mul_of_nonneg_left (bound _ (by positivity)) hb.le)
        (mul_le_mul_of_nonneg_left (bound _ (by positivity)) ha.le)
    _ = u * (b*(t*a)+a*(t*b)) + v * (b*(t*a)^7+a*(t*b)^7) := by ring
    _ ≤ u*(a+b)+v*(a+b) := add_le_add (mul_le_mul_of_nonneg_left h1 hu0)
      (mul_le_mul_of_nonneg_left h7 hv0)
    _ = _ := by rw [← add_mul, huv, one_mul]

end LocalLeave
