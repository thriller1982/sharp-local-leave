module
public import Mathlib.Tactic

namespace LocalLeave

public theorem endpoint_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b*(a^2+b^2)*2 ≤ (a+b)*(a^3+b^3) := by
  apply sub_nonneg.mp
  rw [show (a+b)*(a^3+b^3) - a*b*(a^2+b^2)*2 =
    (a-b)^2*(a^2+a*b+b^2) by ring]
  positivity

set_option maxHeartbeats 1200000 in
public theorem endpoint_seven (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b*(a^2+b^2)^7*(a^6+b^6) ≤ (a+b)*(a^3+b^3)^7 := by
  apply sub_nonneg.mp
  rw [show (a+b)*(a^3+b^3)^7 - a*b*(a^2+b^2)^7*(a^6+b^6) =
    (a-b)^4 * (
      1 * a^0 * b^18 +
      4 * a^1 * b^17 +
      10 * a^2 * b^16 +
      20 * a^3 * b^15 +
      42 * a^4 * b^14 +
      63 * a^5 * b^13 +
      91 * a^6 * b^12 +
      119 * a^7 * b^11 +
      140 * a^8 * b^10 +
      140 * a^9 * b^9 +
      140 * a^10 * b^8 +
      119 * a^11 * b^7 +
      91 * a^12 * b^6 +
      63 * a^13 * b^5 +
      42 * a^14 * b^4 +
      20 * a^15 * b^3 +
      10 * a^16 * b^2 +
      4 * a^17 * b^1 +
      1 * a^18 * b^0) by ring]
  positivity

end LocalLeave
