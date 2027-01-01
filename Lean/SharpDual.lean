module
public import Pair
import Mathlib.Tactic
open Finset
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- Normalized residual dual bound for symmetric prices and paired arcs. -/
public theorem sharp_dual (rev : E ≃ E)
    (rt : ∀ e, G.tail (rev e) = G.head e) (rh : ∀ e, G.head (rev e) = G.tail e)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (bal : G.Circulation b)
    (c : E → ℝ) (cs : ∀ e, c (rev e) = c e)
    (htri : ∀ t, (∑ i, c (G.edge t i)) ≤ 0)
    (s : E → ℝ) (S z : V → ℝ) (hs : ∀ e, 0 ≤ s e)
    (ht : ∀ e, s e ≤ S (G.tail e)) (hh : ∀ e, s e ≤ S (G.head e))
    (hS : ∀ v, 0 ≤ S v) (hz : ∀ v, 0 ≤ z v)
    (dt : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * (G.localMass (G.credit b) e + s e))
    (dh : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * (G.localMass (G.credit b) e + s e))
    (cz : ∀ e, 2*c e ≤ z (G.tail e) + z (G.head e))
    (norm : ((∑ v, S v) ≤ 1 ∧ ∀ v, z v ≤ 1) ∨
      ∃ p q : ℝ, p.HolderConjugate q ∧ 1 ≤ p ∧ p ≤ 7 ∧
        (∑ v, S v ^ p) ≤ 1 ∧ (∑ v, z v ^ q) ≤ 1) :
    (∑ e, c e * b e) ≤ 3/2 := by
  obtain ⟨x,hx,hcirc,hmax,h⟩ := G.deficit_dual b hb bal (G.credit b)
    (fun t i => (G.credit_iff b t i 0).mpr (fun j _ => hb _)) (fun t i j hij =>
      (G.credit_iff b t i _).mp le_rfl j hij) c htri
  have act (e : E) (he : 0 < x e) :=
    (G.active_pair rev rt rh c x cs hx hcirc hmax e he).trans (cz e)
  have hc : (∑ e, x e * (s e * (G.tailSum x (G.tail e)^2 +
        G.tailSum x (G.head e)^2))) ≤ 2 := by
    rcases norm with ⟨h1,h2⟩ | ⟨p,q,hpq,hp,h7,hsp,hzq⟩
    · exact (G.local_cost_one x hx hcirc s S hs ht hh hS
        (fun e he => by linarith [act e he,h2 (G.tail e),h2 (G.head e)])).trans (by linarith)
    · exact G.local_cost x hx hcirc s S z hs ht hh hS hz act hpq hp h7 hsp hzq
  suffices 2 * (∑ e, c e * b e) ≤ 3/2 * 2 by linarith
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3/2)))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro e _
  rw [mul_left_comm (3/2 : ℝ) (x e)]
  apply mul_le_mul_of_nonneg_left _ (hx e)
  linarith only [mul_le_mul_of_nonneg_right (dt e) (sq_nonneg (G.tailSum x (G.tail e))),
    mul_le_mul_of_nonneg_right (dh e) (sq_nonneg (G.tailSum x (G.head e)))]

end FractionalTripartite.DirectedTriangles
