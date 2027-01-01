module
public import Sharing
public import Deficit
import Mathlib.Tactic

open Finset Filter
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

public theorem active_pair (rev : E ≃ E)
    (rt : ∀ e, G.tail (rev e) = G.head e) (rh : ∀ e, G.head (rev e) = G.tail e)
    (c x : E → ℝ) (cs : ∀ e, c (rev e) = c e)
    (hx : ∀ e, 0 ≤ x e) (bal : G.Circulation x)
    (opt : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → G.Circulation y → G.potential c y ≤ G.potential c x)
    (e : E) (he : 0 < x e) :
    G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 ≤ 2 * c e := by
  classical
  let y (i : E) := x i + (x (rev.symm i) - x i)/2
  have hy (i : E) : 0 ≤ y i := by unfold y; linarith [hx i,hx (rev.symm i)]
  have yt (v : V) : G.tailSum y v = G.tailSum x v := by
    have h : G.tailSum (fun i => x (rev.symm i)) v = G.headSum x v := by
      unfold tailSum headSum
      rw [← Equiv.sum_comp rev]
      simp [rt]
    change G.tailSum (fun i => x i + (x (rev.symm i) - x i)/2) v = _
    simp_rw [div_eq_inv_mul]
    rw [G.tail_add_smul, G.tail_sub, h, ← bal v, sub_self, mul_zero, add_zero]
  have yh (v : V) : G.headSum y v = G.headSum x v := by
    have h : G.headSum (fun i => x (rev.symm i)) v = G.tailSum x v := by
      unfold tailSum headSum
      rw [← Equiv.sum_comp rev]
      simp [rh]
    unfold y
    simp_rw [div_eq_inv_mul]
    rw [G.head_add_smul, G.head_sub, h, bal v, sub_self, mul_zero, add_zero]
  have cy : G.Circulation y := fun v => by rw [yt,yh,bal v]
  have py : G.potential c y = G.potential c x := by
    have h : (∑ i, c i * x (rev.symm i)) = ∑ i, c i * x i := by
      rw [← Equiv.sum_comp rev]
      simp [cs]
    simp only [potential,yt]
    congr 1
    have heq : 2 * (∑ i, c i * y i) =
        (∑ i, c i * x i) + ∑ i, c i * x (rev.symm i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold y
      ring
    linarith
  let r (i : E) : ℝ := (if i=e then -1 else 0) + (if i=rev e then -1 else 0)
  have dot (f : E → ℝ) : (∑ i, r i * f i) = -f e - f (rev e) := by
    simp [r,add_mul,ite_mul,sum_add_distrib,sub_eq_add_neg]
  have cr : G.Circulation r := by
    intro v
    have h (f : E → V) : (∑ i, if f i = v then r i else 0) =
        -(if f e = v then (1:ℝ) else 0) - (if f (rev e) = v then 1 else 0) := by
      simpa only [mul_ite,mul_one,mul_zero] using dot (fun i => if f i = v then 1 else 0)
    unfold tailSum headSum
    rw [h,h,rt,rh]
    ring
  have hr (i : E) (hi : y i = 0) : 0 ≤ r i := by
    unfold y at hi
    have h1 : i ≠ e := by rintro rfl; linarith [hx (rev.symm i)]
    have h2 : i ≠ rev e := by
      intro eq
      rw [eq, Equiv.symm_apply_apply] at hi
      linarith [hx (rev e)]
    simp [r,h1,h2]
  have hopt := derivative_nonpos_of_eventually (G.potential_derivative c y r) (by
    filter_upwards [eventually_nonneg_step hy hr] with s hs
    simp only [zero_mul,add_zero,py]
    apply opt _ hs
    intro v
    rw [G.tail_add_smul, G.head_add_smul, cy v, cr v])
  simp only [yt] at hopt
  have hcost := G.sum_tail r (fun v => G.tailSum x v ^ 3)
  rw [dot,rt] at hcost
  have hlin := dot c
  rw [cs] at hlin
  simp_rw [mul_comm (r _)] at hlin
  simp_rw [mul_comm (G.tailSum r _)] at hcost
  linarith
end FractionalTripartite.DirectedTriangles
