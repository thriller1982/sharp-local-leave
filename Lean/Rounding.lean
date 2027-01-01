module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Finset
namespace LocalLeave.Rounding
variable {V E T : Type} [Fintype V]

/-- Stop assigning weight after the running total reaches two. -/
public theorem retirement (w : ℕ → ℝ) (cap : ∀ i, w i ≤ 1)
    (stop : ∀ i, 2 ≤ ∑ j ∈ range i, w j → w i = 0)
    (t : ℕ) (ht : 0 < t) : (∑ j ∈ range t, w j) / t ≤ 3 / (t:ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  clear ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    by_cases h : 2 ≤ ∑ j ∈ range t, w j
    · simpa [stop t h] using ih
    linarith [cap t]

/-- For one fixed edge, count the retired triangles containing it. -/
public theorem retired_count (s : Finset T) (w : ℕ → T → ℝ)
    (hn : ∀ i a, 0 ≤ w i a) (cap : ∀ i, ∑ a ∈ s, w i a ≤ 1) (t : ℕ) :
    2*((s.filter fun a => 2 ≤ ∑ i ∈ range t, w i a).card:ℝ) ≤ t := by
  let F := s.filter fun a => 2 ≤ ∑ i ∈ range t, w i a
  calc
    _ = ∑ _a ∈ F, (2:ℝ) := by simp [F,mul_comm]
    _ ≤ ∑ a ∈ F, ∑ i ∈ range t, w i a := sum_le_sum fun a h => (mem_filter.mp h).2
    _ ≤ ∑ a ∈ s, ∑ i ∈ range t, w i a :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg fun i _ => hn i _)
    _ ≤ t := by
      rw [sum_comm]
      simpa using sum_le_sum (s := range t) (fun i _ => cap i)

/-- Jensen applied before summing over vertices, without a common leave support. -/
public theorem average (t : ℕ) (ht : 0 < t) (p B : ℝ) (hp : 1 ≤ p)
    (r : Fin t → V → ℝ) (hn : ∀ i v, 0 ≤ r i v)
    (h : ∀ i, ∑ v, r i v ^ p ≤ B) :
    (∑ v, ((∑ i, r i v) / t) ^ p) ≤ B := by
  have pos : 0 < (t:ℝ) := by exact_mod_cast ht
  have hv (v) : ((∑ i, r i v) / t)^p ≤ (∑ i, r i v ^ p) / t := by
    have H := (convexOn_rpow hp).map_sum_le (t := univ) (w := fun _ : Fin t => (t:ℝ)⁻¹)
      (p := fun i => r i v) (fun _ _ => by positivity) (by simp [pos.ne']) (fun i _ => hn i v)
    simpa only [smul_eq_mul,← mul_sum,div_eq_inv_mul] using H
  refine (sum_le_sum fun v _ => hv v).trans ?_
  rw [← sum_div,sum_comm,div_le_iff₀ pos]
  simpa [mul_comm] using sum_le_sum (s := univ) fun i _ => h i

/-- Loads and codegrees for the three types of auxiliary incidences.
Here r is the residual at a vertex, u the uncovered fraction at one edge. -/
public theorem pool (m n t r u : ℝ) (ht : 3 ≤ t) (hm : t ≤ m) (hn : t ≤ n)
    (hr : 0 ≤ r) (hrm : r ≤ m) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    let c := (m-1)*(m-2)/2
    let w := (1-r/m)/c
    let f := u/(m*n)
    0 ≤ w ∧ 0 ≤ f ∧ m*n*f = u ∧ r/m+c*w = 1 ∧
    n*f ≤ 1/t ∧ f ≤ 1/t^2 ∧ (m-2)*w ≤ 2/(m-1) := by
  have t0 : 0 < t := by linarith
  have m0 : 0 < m := by linarith
  have n0 : 0 < n := by linarith
  have ma : 0 < m-1 := by linarith
  have mb : 0 < m-2 := by linarith
  have h : 0 ≤ 1-r/m := sub_nonneg.mpr ((div_le_one m0).mpr hrm)
  dsimp only
  refine ⟨by positivity,by positivity,by field_simp,by field_simp; ring,?_,?_,?_⟩
  · rw [show n*(u/(m*n)) = u/m by field_simp]
    gcongr
  · rw [sq]; gcongr
  · rw [show (m-2)*((1-r/m)/((m-1)*(m-2)/2)) = 2*(1-r/m)/(m-1) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [div_nonneg hr m0.le]) ma.le

/-- Rounding down all multiplicities loses at most one per incident triple. -/
public theorem floor_loss (s : Finset T) (w : T → ℝ) (D : ℕ)
    (hn : ∀ i, 0 ≤ w i) (h : ∑ i ∈ s, w i = 1) :
    (D:ℝ)-s.card ≤ ∑ i ∈ s, (⌊D*w i⌋₊:ℝ) ∧ (∑ i ∈ s, (⌊D*w i⌋₊:ℝ)) ≤ D := by
  have e : (∑ i ∈ s, (D:ℝ)*w i) = D := by rw [← mul_sum,h,mul_one]
  constructor
  · have lo := sum_le_sum (s := s) fun i _ => (Nat.lt_floor_add_one ((D:ℝ)*w i)).le
    rw [e,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at lo
    linarith
  · exact (sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (hn i))).trans_eq e

/-- After deleting auxiliary triples, previously matched edges at v inject into its pool. -/
public theorem deletion [DecidableEq E] (L U : V → Finset E)
    (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) (t : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (miss : ∀ v, ((U v).card:ℝ) ≤ M)
    (assign : ∀ v, E → Fin (t+⌈r v⌉₊))
    (inj : ∀ v, Set.InjOn (assign v) ↑(L v \ U v))
    (p : ℝ) (hp : 1 ≤ p) :
    (∑ v, ((L v).card:ℝ)^p)^(1/p) ≤
    (∑ v, r v ^ p)^(1/p) + (Fintype.card V:ℝ)^(1/p)*(M+t+1) := by
  have hm : 0 ≤ M+t+1 := by positivity
  have point (v) : ((L v).card:ℝ) ≤ r v + (M+t+1) := by
    have ha := card_le_univ ((L v \ U v).image (assign v))
    rw [card_image_of_injOn (inj v),Fintype.card_fin] at ha
    have hb : (L v).card ≤ (U v).card + (t+⌈r v⌉₊) := by
      have h := card_le_card (show L v ⊆ U v ∪ (L v \ U v) by intro a; simp; tauto)
      exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left ha _))
    have hc : ((L v).card:ℝ) ≤ (U v).card + ((t:ℝ)+⌈r v⌉₊) := by exact_mod_cast hb
    linarith [miss v,Nat.ceil_lt_add_one (hr v)]
  have hp0 : 0 < p := by linarith
  refine (Real.rpow_le_rpow (by positivity) (sum_le_sum (fun v _ =>
    Real.rpow_le_rpow (by positivity) (point v) hp0.le)) (by positivity : 0 ≤ 1/p)).trans ?_
  refine (Real.Lp_add_le_of_nonneg univ (f := r) (g := fun _ => M+(t:ℝ)+1) hp (fun v _ => hr v) (fun _ _ => hm)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hm,mul_one_div_cancel hp0.ne',Real.rpow_one]

end LocalLeave.Rounding
