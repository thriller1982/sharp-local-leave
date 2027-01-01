module

import Mathlib.Tactic
public import Deficit
public import Tripartite.Optimization

open scoped BigOperators Topology
open Set Filter

namespace FractionalTripartite

noncomputable section
open Classical

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

variable (b : E → ℝ)
private def loss (w : T → ℝ) : ℝ := ∑ e, (b e - G.edgeLoad w e)^2

public theorem edgeLoad_nonneg {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (e : E) :
    0 ≤ G.edgeLoad w e := by
  rw [G.edgeLoad_occ]
  exact Finset.sum_nonneg fun _ _ => hw _

private theorem loss_min :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ z : T → ℝ, (∀ t, 0 ≤ z t) →
      G.loss b w ≤ G.loss b z := by
  let R : ℝ := (∑ i, |b i|) + (∑ i, b i ^ 2) + 2
  have hR : 0 ≤ R := by positivity
  let B : Set (T → ℝ) := Icc 0 (fun _ => R)
  have hB : IsCompact B := isCompact_Icc
  have hb : (0 : T → ℝ) ∈ B := ⟨le_rfl, fun _ => hR⟩
  have hc : Continuous (G.loss b) := by
    unfold loss edgeLoad
    apply continuous_finsetSum
    intro e _
    apply Continuous.pow
    apply continuous_const.sub
    refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun i _ => ?_
    split <;> fun_prop
  obtain ⟨w, hw, hmin⟩ := hB.exists_isMinOn ⟨0,hb⟩ hc.continuousOn
  refine ⟨w,hw.1,?_⟩
  intro z hz
  by_cases h : z ≤ (fun _ => R)
  · exact hmin ⟨hz,h⟩
  · obtain ⟨t,ht⟩ : ∃ t, R < z t := by
      by_contra! hn
      exact h hn
    let e := G.edge t 0
    have hlarge : z t ≤ G.edgeLoad z e := by
      rw [G.edgeLoad_occ]
      exact Finset.single_le_sum (f := fun p : G.Occ e => z p.val.1)
        (fun _ _ => hz _) (Finset.mem_univ ⟨(t,0),rfl⟩)
    have h₁ : b e ≤ ∑ i, |b i| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
    have h₂ : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcard : (∑ i, b i ^ 2) ≤ (b e-G.edgeLoad z e)^2 := by
      unfold R at ht
      nlinarith [sq_nonneg (G.edgeLoad z e - b e - 1)]
    have hl : (b e-G.edgeLoad z e)^2 ≤ G.loss b z :=
      Finset.single_le_sum (f := fun f => (b f-G.edgeLoad z f)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
    have h0 : G.loss b 0 = ∑ i, b i ^ 2 := by simp [loss, edgeLoad]
    exact (hmin hb).trans (h0.le.trans (hcard.trans hl))
public theorem load_step (w z : T → ℝ) (s : ℝ) (e : E) :
    G.edgeLoad (fun t => w t + s*z t) e = G.edgeLoad w e + s*G.edgeLoad z e := by
  simp only [G.edgeLoad_occ, Finset.mul_sum, Finset.sum_add_distrib]

private theorem neg_loss_derivative (w z : T → ℝ) :
    HasDerivAt (fun s : ℝ => - G.loss b (fun t => w t+s*z t))
      (∑ e, 2*(b e-G.edgeLoad w e)*G.edgeLoad z e) 0 := by
  have hc (e : E) :
      HasDerivAt (fun s : ℝ => b e-(G.edgeLoad w e+s*G.edgeLoad z e)) (-G.edgeLoad z e) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (G.edgeLoad z e)).const_add
      (G.edgeLoad w e)).const_sub (b e)
  simp only [loss, G.load_step, ← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro e _
  convert ((hc e).pow 2).neg using 1; norm_num

public theorem weighted_decomposition
    (hdual : ∀ c : E → ℝ, (∀ t, ∑ i, c (G.edge t i) ≤ 0) → ∑ e, c e * b e ≤ 0) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, G.edgeLoad w e = b e := by
  obtain ⟨w,hw,hmin⟩ := G.loss_min b
  let c : E → ℝ := fun e => b e-G.edgeLoad w e
  have hdir (z : T → ℝ) (hz : ∀ t, w t = 0 → 0 ≤ z t) :
      (∑ t, z t * ∑ i, c (G.edge t i)) ≤ 0 := by
    have hf := G.neg_loss_derivative b w z
    have hh := derivative_nonpos_of_eventually hf (by
      filter_upwards [eventually_nonneg_step hw hz] with s hs
      simpa only [zero_mul, add_zero] using neg_le_neg (hmin _ hs))
    change (∑ e, 2*c e*G.edgeLoad z e) ≤ 0 at hh
    simp_rw [mul_assoc, ← Finset.mul_sum, G.finish_edgeLoad] at hh
    linarith
  have ht (t : T) : (∑ i, c (G.edge t i)) ≤ 0 := by
    simpa using hdir (fun u => if u=t then 1 else 0) (fun u _ => by split <;> norm_num)
  have hsum := hdual c ht
  have hn := hdir (fun t => -w t) (fun t ht => by simp [ht])
  have hp := hdir w (fun t _ => hw t)
  have hzero : (∑ e, c e * G.edgeLoad w e) = 0 := by
    rw [G.finish_edgeLoad]
    simp_rw [neg_mul, Finset.sum_neg_distrib] at hn
    linarith
  have hsq : (∑ e, (c e)^2) = ∑ e, c e * b e := by
    calc
      _ = ∑ e, (c e * b e - c e * G.edgeLoad w e) := by
        apply Finset.sum_congr rfl
        intro e _
        dsimp [c]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, hzero, sub_zero]
  refine ⟨w,hw,fun e => ?_⟩
  have hterm : (c e)^2 ≤ ∑ f, (c f)^2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
  rw [hsq] at hterm
  have hz : c e = 0 := by nlinarith [hterm.trans hsum]
  dsimp [c] at hz
  linarith

public theorem exact_packing (hb : ∀ e, 0 ≤ b e) (bal : G.Circulation b)
    (ht : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * G.localMass (G.credit b) e)
    (hh : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * G.localMass (G.credit b) e) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, G.edgeLoad w e = b e :=
  G.weighted_decomposition b (G.credit_dual b hb bal ht hh)

end DirectedTriangles

end

end FractionalTripartite
