module
public import Interpolation
public import Tripartite.Incidence

namespace FractionalTripartite.DirectedTriangles
open Finset LocalLeave
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

public theorem share (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (bal : G.Circulation x)
    (cost : E → ℝ) (u : V → ℝ) (hu : ∀ v, 0 ≤ u v)
    (hedge : ∀ e, 0 < x e → cost e ≤
      u (G.tail e) / G.tailSum x (G.tail e) + u (G.head e) / G.tailSum x (G.head e)) :
    (∑ e, x e * cost e) ≤ 2 * ∑ v, u v := by
  let g (v : V) := u v / G.tailSum x v
  have bound : (∑ v, G.tailSum x v * g v) ≤ ∑ v, u v := by
    apply sum_le_sum
    intro v _
    by_cases h : G.tailSum x v = 0
    · rw [h, zero_mul]; exact hu v
    · unfold g
      field_simp
      exact le_rfl
  calc
    _ ≤ ∑ e, x e * (g (G.tail e) + g (G.head e)) := by
      apply sum_le_sum
      intro e _
      rcases (hx e).eq_or_lt with h|h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hedge e h) (hx e)
    _ = (∑ v, G.tailSum x v * g v) + ∑ v, G.headSum x v * g v := by
      simp only [mul_add, sum_add_distrib, G.sum_tail, G.sum_head]
    _ ≤ _ := by
      simp_rw [← show ∀ v, G.tailSum x v = G.headSum x v from bal]
      linarith

public theorem local_cost (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (bal : G.Circulation x)
    (s : E → ℝ) (S z : V → ℝ) (hs : ∀ e, 0 ≤ s e)
    (ht : ∀ e, s e ≤ S (G.tail e)) (hh : ∀ e, s e ≤ S (G.head e))
    (hS : ∀ v, 0 ≤ S v) (hz : ∀ v, 0 ≤ z v)
    (hc : ∀ e, 0 < x e → G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 ≤
        z (G.tail e) + z (G.head e))
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp : 1 ≤ p) (h7 : p ≤ 7)
    (hsp : (∑ v, S v ^ p) ≤ 1) (hzq : (∑ v, z v ^ q) ≤ 1) :
    (∑ e, x e * (s e * (G.tailSum x (G.tail e)^2 + G.tailSum x (G.head e)^2))) ≤ 2 := by
  have hp0 : 0 < p := by linarith
  have hq0 := hpq.symm.pos
  let u (v : V) := S v ^ p / p + z v ^ q / q
  have hU : (∑ v, u v) ≤ 1 := by
    simp only [u, sum_add_distrib, ← sum_div]
    exact (add_le_add (div_le_div_of_nonneg_right hsp hp0.le)
      (div_le_div_of_nonneg_right hzq hq0.le)).trans_eq (by simpa only [one_div] using hpq.inv_add_inv_eq_one)
  refine le_trans (G.share x hx bal _ u (fun v => by
    unfold u; have := hz v; have := hS v; positivity) ?_) (by linarith)
  intro e he
  have ha := he.trans_le (G.tailSum_ge hx e)
  have hb := he.trans_le (G.headSum_ge hx e)
  rw [← bal (G.head e)] at hb
  refine (edge_bound hpq hp h7 _ _ _ _ _ ha hb (hs e) (hz _) (hz _) (hc e he)).trans ?_
  unfold u
  exact add_le_add
    (div_le_div_of_nonneg_right (add_le_add_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (hs e) (ht e) hp0.le) hp0.le) _) ha.le)
    (div_le_div_of_nonneg_right (add_le_add_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (hs e) (hh e) hp0.le) hp0.le) _) hb.le)

public theorem local_cost_one (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (bal : G.Circulation x)
    (s : E → ℝ) (S : V → ℝ) (hs : ∀ e, 0 ≤ s e)
    (ht : ∀ e, s e ≤ S (G.tail e)) (hh : ∀ e, s e ≤ S (G.head e))
    (hS : ∀ v, 0 ≤ S v)
    (hc : ∀ e, 0 < x e → G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 ≤ 2) :
    (∑ e, x e * (s e * (G.tailSum x (G.tail e)^2 + G.tailSum x (G.head e)^2))) ≤
      2 * ∑ v, S v := by
  apply G.share x hx bal _ S hS
  intro e he
  have ha := he.trans_le (G.tailSum_ge hx e)
  have hb := he.trans_le (G.headSum_ge hx e)
  rw [← bal (G.head e)] at hb
  exact (edge_bound_one _ _ _ 1 1 ha hb (hs e) le_rfl le_rfl
    (by linarith [hc e he])).trans (add_le_add
      (div_le_div_of_nonneg_right (ht e) ha.le)
      (div_le_div_of_nonneg_right (hh e) hb.le))

end FractionalTripartite.DirectedTriangles
