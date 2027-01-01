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
    simp only [smul_eq_mul,
      Real.rpow_one, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at H
    rw [show u*1+v*((7 : ℕ) : ℝ)=p by unfold u v; push_cast; ring] at H
    exact H
  calc
    _ ≤ b * (u*(t*a)+v*(t*a)^7) + a * (u*(t*b)+v*(t*b)^7) :=
      add_le_add (mul_le_mul_of_nonneg_left (bound _ (by positivity)) hb.le)
        (mul_le_mul_of_nonneg_left (bound _ (by positivity)) ha.le)
    _ = u * (b*(t*a)+a*(t*b)) + v * (b*(t*a)^7+a*(t*b)^7) := by ring
    _ ≤ u*(a+b)+v*(a+b) := add_le_add (mul_le_mul_of_nonneg_left h1 hu0)
      (mul_le_mul_of_nonneg_left h7 hv0)
    _ = _ := by rw [← add_mul, huv, one_mul]

/-- Young's inequality charges both ends of an active edge. -/
public theorem edge_price {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp : 1 ≤ p) (hu : p ≤ 7) (a b s z w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hz : 0 ≤ z) (hw : 0 ≤ w)
    :
    s*((a^2+b^2)/(a^3+b^3))*(z+w) ≤ (s^p/p + z^q/q)/a + (s^p/p + w^q/q)/b := by
  let t := (a^2+b^2)/(a^3+b^3)
  have ht : 0 < t := by unfold t; positivity
  have h : t*(a^3+b^3) = a^2+b^2 := div_mul_cancel₀ _ (by positivity)
  have hi := interpolate a b t p ha hb h hp hu
  have hy (x y : ℝ) (hx : 0 < x) (hY : 0 ≤ y) :
      s*(t*x)*y ≤ (s^p/p)*(t*x)^p + y^q/q := by
    have hy' := Real.young_inequality_of_nonneg
      (show 0 ≤ s*(t*x) by positivity) hY hpq
    rw [Real.mul_rpow hs (by positivity)] at hy'
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hy'
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  calc
    _ = (a*b*s*t)*(z+w) := by unfold t; ring
    _ = b*(s*(t*a)*z)+a*(s*(t*b)*w) := by ring
    _ ≤ b*((s^p/p)*(t*a)^p+z^q/q)+a*((s^p/p)*(t*b)^p+w^q/q) :=
      add_le_add (mul_le_mul_of_nonneg_left (hy a z ha hz) hb.le)
        (mul_le_mul_of_nonneg_left (hy b w hb hw) ha.le)
    _ = (s^p/p)*(b*(t*a)^p+a*(t*b)^p)+b*(z^q/q)+a*(w^q/q) := by ring
    _ ≤ (s^p/p)*(a+b)+b*(z^q/q)+a*(w^q/q) := by
      have hp0 : 0 < p := by linarith
      linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ s^p/p by positivity)]
    _ = _ := by field_simp; ring

public theorem edge_bound {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp : 1 ≤ p) (hu : p ≤ 7) (a b s z w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hc : a^3+b^3 ≤ z+w) :
    s*(a^2+b^2) ≤ (s^p/p + z^q/q)/a + (s^p/p + w^q/q)/b := by
  let t := (a^2+b^2)/(a^3+b^3)
  have ht : 0 < t := by unfold t; positivity
  have h : t*(a^3+b^3) = a^2+b^2 := div_mul_cancel₀ _ (by positivity)
  calc
    _ = s*t*(a^3+b^3) := by rw [mul_assoc, h]
    _ ≤ s*t*(z+w) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := edge_price hpq hp hu a b s z w ha hb hs hz hw

public theorem edge_bound_one (a b s z w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hz : z ≤ 1) (hw : w ≤ 1)
    (hc : a^3+b^3 ≤ z+w) :
    s*(a^2+b^2) ≤ s/a+s/b := by
  have h := endpoint_one a b ha.le hb.le
  have hh := mul_le_mul_of_nonneg_left (show a^3+b^3 ≤ 2 by linarith)
    (show 0 ≤ a+b by positivity)
  have h' : a*b*(a^2+b^2) ≤ a+b := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h' hs]

end LocalLeave
