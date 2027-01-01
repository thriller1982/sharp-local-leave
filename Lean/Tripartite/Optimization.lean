module

import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Defs.Filter
public import Tripartite.Incidence

open scoped BigOperators Topology
open Set Filter

namespace FractionalTripartite

noncomputable section
open Classical

/-- A direction pointing inward on zero coordinates is feasible on a right
neighborhood of zero in a finite nonnegative orthant. -/
public theorem eventually_nonneg_step {I : Type*} [Fintype I]
    {x r : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, x i = 0 → 0 ≤ r i) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ x i + s * r i := by
  apply Filter.eventually_all.2
  intro i
  by_cases hi : x i = 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact add_nonneg (hx i) (mul_nonneg (le_of_lt (show 0 < s from hs)) (hr i hi))
  · have hp : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
    have hcont : Continuous (fun s : ℝ => x i + s * r i) := by fun_prop
    have hev : ∀ᶠ s : ℝ in 𝓝 0, 0 < x i + s*r i :=
      hcont.continuousAt.eventually (show Ioi (0 : ℝ) ∈ 𝓝 (x i + 0*r i) by simpa using Ioi_mem_nhds hp)
    exact (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

public theorem derivative_nonpos_of_eventually {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h : ∀ᶠ s in 𝓝[>] 0, f s ≤ f 0) : d ≤ 0 := by
  have hm : IsLocalMaxOn f (Ioi 0) 0 := h
  have ht : (1 : ℝ) ∈ posTangentConeAt (Ioi 0) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    exact Filter.Eventually.frequently (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
  simpa using hm.hasFDerivWithinAt_nonpos
    (hasDerivAt_iff_hasFDerivAt.1 hf).hasFDerivWithinAt ht

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

@[expose] public def potential (c x : E → ℝ) : ℝ :=
    (∑ e, c e * x e) - (∑ v, (G.tailSum x v)^4) / 4

public theorem potential_max (c : E → ℝ) :
    ∃ x : E → ℝ, (∀ e, 0 ≤ x e) ∧ G.Circulation x ∧
      ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → G.Circulation y → G.potential c y ≤ G.potential c x := by
  let K : ℝ := ∑ e, |c e|
  let R : ℝ := 4*K + 1
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 < R := by dsimp [R]; linarith
  let C : Set (E → ℝ) := {y | G.Circulation y}
  let B : Set (E → ℝ) := Set.Icc 0 (fun _ => R) ∩ C
  have htail (v : V) : Continuous (G.tailSum · v) := by
    unfold tailSum
    apply continuous_finsetSum
    intro e _
    split <;> fun_prop
  have hhead (v : V) : Continuous (G.headSum · v) := by
    unfold headSum
    apply continuous_finsetSum
    intro e _
    split <;> fun_prop
  have hC : IsClosed C := by
    change IsClosed {y : E → ℝ | ∀ v, G.tailSum y v = G.headSum y v}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (htail v) (hhead v)
  have hB : IsCompact B := isCompact_Icc.inter_right hC
  have h0 : (0 : E → ℝ) ∈ B := by
    refine ⟨⟨le_rfl, fun _ => hR.le⟩, ?_⟩
    intro v
    simp [tailSum, headSum]
  have hF : Continuous (G.potential c) := by
    unfold potential
    have h₁ : Continuous (fun x : E → ℝ => ∑ e, c e * x e) :=
      continuous_finsetSum _ (fun e _ => continuous_const.mul (continuous_apply e))
    have h₂ : Continuous (fun x : E → ℝ => ∑ v, (G.tailSum x v)^4) :=
      continuous_finsetSum _ (fun v _ => (htail v).pow 4)
    exact h₁.sub (h₂.div_const 4)
  obtain ⟨x,hx,hmax⟩ := hB.exists_isMaxOn ⟨0,h0⟩ hF.continuousOn
  have hp0 : 0 ≤ G.potential c x := by
    simpa [potential, tailSum] using hmax h0
  refine ⟨x,hx.1.1,hx.2,?_⟩
  intro y hy hcy
  by_cases h : y ≤ (fun _ => R)
  · exact hmax ⟨⟨hy,h⟩,hcy⟩
  · obtain ⟨e,he⟩ : ∃ e, R < y e := by
      by_contra! hn
      exact h hn
    obtain ⟨e₀,_,hemax⟩ := Finset.exists_max_image Finset.univ y ⟨e,Finset.mem_univ e⟩
    let M := y e₀
    have hM : R < M := he.trans_le (hemax e (Finset.mem_univ e))
    have hM0 : 0 ≤ M := hy e₀
    have hM1 : 1 ≤ M := by dsimp [R] at hM; linarith
    have hlin : (∑ e, c e * y e) ≤ K*M := by
      unfold K
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun e he' =>
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hy e)).trans
          (mul_le_mul_of_nonneg_left (hemax e he') (abs_nonneg _))
    have hquart : M^4 ≤ ∑ v, (G.tailSum y v)^4 :=
      (pow_le_pow_left₀ hM0 (G.tailSum_ge hy e₀) 4).trans
        (Finset.single_le_sum (f := fun v => (G.tailSum y v)^4) (fun v _ => pow_nonneg (G.tailSum_nonneg hy v) _) (Finset.mem_univ (G.tail e₀)))
    have hneg : K*M ≤ M^4/4 := by
      have ha : 4*K ≤ M := by dsimp [R] at hM; linarith
      have hb : M^2 ≤ M^4 := by
        have h' : 1 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM1) hM0]
        nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg M)]
      nlinarith [mul_le_mul_of_nonneg_right ha hM0]
    exact (show G.potential c y ≤ 0 by unfold potential; linarith).trans hp0

public theorem potential_derivative (c x r : E → ℝ) :
    HasDerivAt (fun s : ℝ => G.potential c (fun e => x e + s*r e))
      ((∑ e, c e*r e) - ∑ v, (G.tailSum x v)^3 * G.tailSum r v) 0 := by
  have affine (a b : ℝ) : HasDerivAt (fun s : ℝ => a+s*b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h₁ : HasDerivAt (fun s : ℝ => ∑ e, c e*(x e+s*r e)) (∑ e,c e*r e) 0 :=
    HasDerivAt.fun_sum fun e _ => (affine (x e) (r e)).const_mul (c e)
  have h₂ : HasDerivAt
      (fun s : ℝ => ∑ v, (G.tailSum x v+s*G.tailSum r v)^4)
      (∑ v, 4*((G.tailSum x v)^3*G.tailSum r v)) 0 := by
    apply HasDerivAt.fun_sum
    intro v _
    convert (affine (G.tailSum x v) (G.tailSum r v)).pow 4 using 1; norm_num; ring
  simp only [potential, G.tail_add_smul]
  have hs : ((∑ v, 4*((G.tailSum x v)^3*G.tailSum r v)) / 4) =
      ∑ v, (G.tailSum x v)^3*G.tailSum r v := by rw [← Finset.mul_sum]; ring
  rw [← hs]
  exact h₁.sub (h₂.div_const 4)

end DirectedTriangles

end

end FractionalTripartite
