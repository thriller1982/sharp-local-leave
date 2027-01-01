module
public import Exact
import Mathlib.Tactic
open Finset Filter
open scoped Topology
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- A compact convex family of allowed residuals can be tested price by price. -/
public theorem packing_of_prices (b : E → ℝ) (K : Set (E → ℝ))
    (hk : IsCompact K) (hc : Convex ℝ K) (h0 : (0 : E → ℝ) ∈ K)
    (hn : ∀ r ∈ K, ∀ e, 0 ≤ r e)
    (dual : ∀ c : E → ℝ, (∀ t, ∑ i, c (G.edge t i) ≤ 0) →
      ∃ r ∈ K, (∑ e, c e * b e) ≤ ∑ e, c e * r e) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (fun e => b e - G.edgeLoad w e) ∈ K := by
  classical
  let R := (∑ e, |b e|) + (∑ e, b e ^ 2) + 2
  let B := Set.Icc (0 : T → ℝ) (fun _ => R)
  have hB : IsCompact B := isCompact_Icc
  have hb : (0 : T → ℝ) ∈ B := ⟨le_rfl, fun _ => by unfold R; positivity⟩
  let F (y : (T → ℝ) × (E → ℝ)) := ∑ e, (b e - G.edgeLoad y.1 e - y.2 e)^2
  have cont : Continuous F := by
    unfold F edgeLoad
    apply continuous_finsetSum
    intro e _
    apply Continuous.pow
    apply Continuous.sub
    · apply continuous_const.sub
      refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun i _ => ?_
      split <;> fun_prop
    · fun_prop
  obtain ⟨⟨w,r⟩,⟨hw,hr⟩,hmin⟩ := (hB.prod hk).exists_isMinOn
    ⟨(0,0),hb,h0⟩ cont.continuousOn
  change w ∈ B at hw
  change r ∈ K at hr
  have hglobal (z : T → ℝ) (hz : ∀ t, 0 ≤ z t) (u : E → ℝ) (hu : u ∈ K) :
      F (w,r) ≤ F (z,u) := by
    by_cases h : z ≤ (fun _ => R)
    · exact hmin (show (z,u) ∈ B ×ˢ K from ⟨⟨hz,h⟩,hu⟩)
    obtain ⟨t,ht⟩ : ∃ t, R < z t := by by_contra! h'; exact h h'
    let e := G.edge t 0
    have hl : z t ≤ G.edgeLoad z e := by
      rw [G.edgeLoad_occ]
      exact single_le_sum (f := fun p : G.Occ e => z p.val.1)
        (fun _ _ => hz _) (mem_univ ⟨(t,0),rfl⟩)
    have h₁ : b e ≤ ∑ i, |b i| := (le_abs_self _).trans
      (single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (mem_univ e))
    have h₂ : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hcard : (∑ i, b i ^ 2) ≤ (b e-G.edgeLoad z e-u e)^2 := by
      unfold R at ht
      nlinarith [hn u hu e,sq_nonneg (G.edgeLoad z e + u e - b e - 1)]
    have hbase : F (0,0) = ∑ i, b i ^ 2 := by simp [F,edgeLoad]
    exact (hmin (show ((0 : T → ℝ),(0 : E → ℝ)) ∈ B ×ˢ K from ⟨hb,h0⟩)).trans
      (hbase.le.trans (hcard.trans (single_le_sum
        (f := fun i => (b i-G.edgeLoad z i-u i)^2) (fun _ _ => sq_nonneg _) (mem_univ e))))
  let c (e : E) := b e - G.edgeLoad w e - r e
  have dir (z : T → ℝ) (hz : ∀ t, w t = 0 → 0 ≤ z t) (u : E → ℝ) (hu : u ∈ K) :
      (∑ e, c e * G.edgeLoad z e) + (∑ e, c e * u e) ≤ ∑ e, c e * r e := by
    let d (e : E) := G.edgeLoad z e + u e - r e
    have hf : HasDerivAt (fun s : ℝ => -∑ e, (c e-s*d e)^2)
        (∑ e, 2*(c e*d e)) 0 := by
      simp only [← Finset.sum_neg_distrib]
      apply HasDerivAt.fun_sum
      intro e _
      have hh : HasDerivAt (fun s : ℝ => c e - s*d e) (-d e) 0 := by
        simpa using (((hasDerivAt_id (0:ℝ)).mul_const (d e)).const_sub (c e))
      convert (hh.pow 2).neg using 1; norm_num; ring
    have hd := derivative_nonpos_of_eventually hf (by
      filter_upwards [eventually_nonneg_step (show ∀ t, 0 ≤ w t from hw.1) hz, self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with s hs hpos hlt
      have hi := hglobal _ hs _ (hc hr hu (sub_nonneg.mpr hlt.le)
        (show 0 < s from hpos).le (by ring))
      simp only [zero_mul,sub_zero,neg_le_neg_iff]
      refine hi.trans (le_of_eq ?_)
      apply sum_congr rfl
      intro i _
      simp only [G.load_step, Pi.add_apply,Pi.smul_apply,smul_eq_mul,c,d]
      ring)
    rw [← Finset.mul_sum] at hd
    simp only [d,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at hd
    linarith
  have ht (t : T) : (∑ i, c (G.edge t i)) ≤ 0 := by
    have h := dir (fun j => if j=t then 1 else 0) (fun _ _ => by split <;> norm_num) r hr
    rw [G.finish_edgeLoad] at h
    simpa using h
  obtain ⟨u,hu,hc'⟩ := dual c ht
  have hm := dir (fun t => -w t) (fun _ h => by simp [h]) u hu
  rw [G.finish_edgeLoad] at hm
  simp only [neg_mul,sum_neg_distrib] at hm
  rw [← G.finish_edgeLoad] at hm
  have hsq : (∑ e, (c e)^2) ≤ 0 := by
    have he : (∑ e, (c e)^2) = (∑ e, c e * b e) - (∑ e, c e * G.edgeLoad w e) -
        (∑ e, c e * r e) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      unfold c
      ring
    linarith
  have heq : (fun e => b e - G.edgeLoad w e) = r := by
    funext e
    have h := (single_le_sum (f := fun i => (c i)^2) (fun _ _ => sq_nonneg _) (mem_univ e)).trans hsq
    change b e - G.edgeLoad w e = r e
    unfold c at h
    nlinarith
  exact ⟨w,hw.1,heq.symm ▸ hr⟩
end FractionalTripartite.DirectedTriangles
