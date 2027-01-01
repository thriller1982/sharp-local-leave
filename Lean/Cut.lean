module
public import Obstruction
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Finset
namespace LocalLeave

private theorem moment {n : ℕ} (hn : 0 < (n : ℝ)) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t)
    (h : n*t ≤ ∑ i, r i) : n*t^p ≤ ∑ i, (r i)^p := by
  have H := (convexOn_rpow hp).map_sum_le (t := univ) (w := fun _ : Fin n => (n:ℝ)⁻¹)
    (p := r) (fun _ _ => by positivity) (by simp [hn.ne']) (fun i _ => hr i)
  simp only [smul_eq_mul, ← mul_sum] at H
  have h1 : t ≤ (n:ℝ)⁻¹ * ∑ i, r i := (le_inv_mul_iff₀ hn).mpr h
  exact (le_inv_mul_iff₀ hn).mp ((Real.rpow_le_rpow ht h1 (by linarith)).trans H)

/-- The cross-edge residuals alone force a strict violation. Cross capacities
are 1/a. Each internal edge can consume at most twice its capacity across
the cut, so a valid packing satisfies the stated total-load bound. -/
public theorem finite_cut (p : ℝ) (hp : 7 < p) :
    ∃ a b : ℕ, 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      ∀ L : Fin a → Fin b → ℝ, (∀ i j, L i j ≤ 1/(a:ℝ)) →
        (∑ i, ∑ j, L i j) ≤ (b:ℝ)*(b/a-1) →
        ((a:ℝ)+b)*((3/2)*(1-(b:ℝ)/a/3))^p <
        (∑ i, (∑ j, (1/(a:ℝ) - L i j))^p) +
        ∑ j, (∑ i, (1/(a:ℝ) - L i j))^p := by
  obtain ⟨x,hx,hx',gap⟩ := mean_obstruction p hp
  let a := x.den
  let b := x.num.natAbs
  have ha : 0 < (a:ℝ) := by exact_mod_cast x.den_pos
  have rat : (x:ℝ) = (b:ℝ)/a := by
    have hn : 0 ≤ x.num := Rat.num_nonneg.mpr (by exact_mod_cast (show 0 ≤ (x:ℝ) by linarith))
    unfold b a
    rw [Rat.cast_def, ← Int.cast_natCast x.num.natAbs, Int.natCast_natAbs, abs_of_nonneg hn]
  have eq : (x:ℝ)*a = b := (eq_div_iff ha.ne').mp rat
  have h1 : (a:ℝ) < b := by nlinarith
  have hb : 0 < (b:ℝ) := ha.trans h1
  refine ⟨a,b,ha,h1,by nlinarith,?_⟩
  intro L cap cost
  rw [← rat] at cost ⊢
  let R (i : Fin a) (j : Fin b) := 1/(a:ℝ) - L i j
  have r0 (i j) : 0 ≤ R i j := sub_nonneg.mpr (cap i j)
  have tot : (b:ℝ)*(2-x) ≤ ∑ i, ∑ j, R i j := by
    simp only [R,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show (a:ℝ)*(b*(1/(a:ℝ))) = b by field_simp]
    linarith
  have h2 : 0 ≤ 2-(x:ℝ) := by linarith
  have m1 := moment ha (fun i => ∑ j, R i j) (fun i => sum_nonneg fun j _ => r0 i j)
    (show 1 ≤ p by linarith) (mul_nonneg (show 0 ≤ (x:ℝ) by linarith) h2)
    (by rw [← mul_assoc,mul_comm (a:ℝ),eq]; exact tot)
  have m2 := moment hb (fun j => ∑ i, R i j) (fun j => sum_nonneg fun i _ => r0 i j)
    (show 1 ≤ p by linarith) h2 (by rw [sum_comm]; exact tot)
  refine lt_of_lt_of_le ?_ (add_le_add m1 m2)
  have h := mul_lt_mul_of_pos_left gap ha
  rw [← mul_assoc,mul_add (a:ℝ) 1, mul_one, mul_comm (a:ℝ) (x:ℝ),eq] at h
  nlinarith only [h,congrArg (fun t : ℝ => t * (2-(x:ℝ))^p) eq]

/-- Two-block model with independent left side and all triangles of type ABB.
The value w i j k is the triangle weight at i and the unordered pair {j,k}.
The bound even holds without requiring symmetry, so it applies to every
symmetric packing. The right-hand residual ignores all unused internal mass. -/
public theorem block_obstruction (p : ℝ) (hp : 7 < p) :
    ∃ a b : ℕ, 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ 1/(a:ℝ) ∧ ((b:ℝ)-1)*d = (b:ℝ)/a-1 ∧
      ∀ w : Fin a → Fin b → Fin b → ℝ,
      (∀ i j, ∑ k, w i j k ≤ 1/(a:ℝ)) →
      (∀ j k, ∑ i, w i j k ≤ if j=k then 0 else d) →
        ((a:ℝ)+b)*((3/2)*(1-(b:ℝ)/a/3))^p <
        (∑ i, (∑ j, (1/(a:ℝ) - ∑ k, w i j k))^p) +
        ∑ j, (∑ i, (1/(a:ℝ) - ∑ k, w i j k))^p := by
  obtain ⟨a,b,ha,hb,hx,hcut⟩ := finite_cut p hp
  have ha1 : 1 ≤ (a:ℝ) := by
    have h : 0 < a := by exact_mod_cast ha
    exact_mod_cast h
  have hb1 : 0 < (b:ℝ)-1 := by linarith
  let d := ((b:ℝ)/a-1)/(b-1:ℝ)
  have hd : 0 < d := div_pos (sub_pos.mpr ((one_lt_div ha).mpr hb)) hb1
  have hde : ((b:ℝ)-1)*d = (b:ℝ)/a-1 := by unfold d; field_simp
  have hle : d ≤ 1/(a:ℝ) := by
    unfold d
    rw [div_le_iff₀ hb1]
    field_simp
    linarith
  refine ⟨a,b,ha,hb,hx,d,hd,hle,hde,?_⟩
  intro w cap internal
  apply hcut (fun i j => ∑ k, w i j k) cap
  rw [sum_comm]
  have hrow (j : Fin b) : (∑ i, ∑ k, w i j k) ≤ (b:ℝ)/a-1 := by
    rw [sum_comm]
    refine (sum_le_sum (fun k _ => internal j k)).trans ?_
    have eq (k : Fin b) : (if j=k then 0 else d) = d - (if j=k then d else 0) := by
      split <;> simp
    simp_rw [eq,sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
    linarith
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ => hrow j)

/-- The cross and internal completion credits and the two degrees in the
weighted block construction give a uniform deficit. -/
public theorem block_deficit (a b d : ℝ) (ha : 0 < a)
    (h : b < 3/2*a) (hd : d ≤ 1/a) (eq : (b-1)*d = b/a-1) :
    let D := max (b*(1/a)) (a*(1/a)+(b-1)*d)
    let cross := max 0 (2/3*D-(b-1)*min d (1/a))
    let inside := max 0 (2/3*D-a*(1/a))
    cross = 1-b/a/3 ∧ inside = 0 := by
  have hx : b/a < 3/2 := (div_lt_iff₀ ha).mpr h
  have h1 : a*(1/a) = 1 := by field_simp
  have h2 : b*(1/a) = b/a := by ring
  dsimp only
  rw [min_eq_left hd, h1,h2,eq,show 1+(b/a-1)=b/a by ring,max_self]
  constructor
  · rw [max_eq_right (by linarith : 0 ≤ 2/3*(b/a)-(b/a-1))]
    ring
  · exact max_eq_left (by linarith)

end LocalLeave
