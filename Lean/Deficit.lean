module
public import Tripartite.Weights
public import Tripartite.Optimization
import Mathlib.Tactic

/- Adapted from Juan Pablo Traverso Gianini, Paper D, WeightedCheck.lean,
   commit d13f4f97601ddeab55bb7f149927f05251c8fd2f. See notices/.
   Changes: port to Lean 4.37 and retain the signed deficit before
   applying the two endpoint hypotheses. -/
open Finset Classical FractionalTripartite Filter
open scoped Topology
public section
noncomputable section
/- Quantitative adaptation of Qingyong Liu's circulation argument, CC BY 4.0.
   See README.md for provenance and scope. -/
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- A separate budget for each occurrence of an arc in a permitted cycle. -/
@[expose] def localMass (h : T → Fin 3 → ℝ) (e : E) : ℝ :=
  ∑ t, ∑ i, if G.edge t i = e then h t i else 0


theorem deficit_dual (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (bal : G.Circulation b)
    (h : T → Fin 3 → ℝ) (hn : ∀ t i, 0 ≤ h t i)
    (cap : ∀ t i j, i ≠ j → h t i ≤ b (G.edge t j))
    (c : E → ℝ) (htri : ∀ t, (∑ i, c (G.edge t i)) ≤ 0) :
    ∃ x : E → ℝ, (∀ e, 0 ≤ x e) ∧ G.Circulation x ∧
      (∀ y : E → ℝ, (∀ e, 0 ≤ y e) → G.Circulation y → G.potential c y ≤ G.potential c x) ∧
      2 * (∑ e, c e * b e) ≤
        ∑ e, x e * ((G.tailSum b (G.tail e) - 3/2 * G.localMass h e) * G.tailSum x (G.tail e)^2 +
                    (G.tailSum b (G.head e) - 3/2 * G.localMass h e) * G.tailSum x (G.head e)^2) := by
  obtain ⟨x,hx,hcirc,hmax⟩ := G.potential_max c
  let d := G.tailSum x
  let D := G.tailSum b
  let a := G.arcCost x d
  let H := G.cubeSum d
  let A (t : T) := (3/2 : ℝ) * ∑ i, h t i * a (G.edge t i)
  let w (t : T) := A t / H t
  have ha (e : E) : 0 ≤ a e :=
    mul_nonneg (hx e) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hH (t : T) : 0 ≤ H t :=
    sum_nonneg fun i _ => pow_nonneg (G.tailSum_nonneg hx _) _
  have hw (t : T) : 0 ≤ w t :=
    div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2)
      (sum_nonneg fun i _ => mul_nonneg (hn t i) (ha _))) (hH t)
  have cancel (t : T) : w t * H t = A t := by
    by_cases hz : H t = 0
    · have hc := G.cost_cancel hx t
      change _ * H t = (3/2 : ℝ) * ∑ i, a (G.edge t i) at hc
      rw [hz,mul_zero] at hc
      have hsum : ∑ i, a (G.edge t i) = 0 := by linarith
      have hi (i : Fin 3) : a (G.edge t i) = 0 := le_antisymm
        ((single_le_sum (f := fun j => a (G.edge t j)) (fun j _ => ha _) (mem_univ i)).trans
          hsum.le) (ha _)
      simp [A,hz,hi]
    · exact div_mul_cancel₀ _ hz
  have hzload (e : E) (he : x e = 0) : G.edgeLoad w e ≤ 2*b e := by
    have hz := G.zero_edge_bound hx hcirc e he
    rw [G.edgeLoad_occ] at hz ⊢
    calc
      _ ≤ ∑ p : G.Occ e, b e * G.triangleWeight x d p.val.1 := by
        apply sum_le_sum
        rintro ⟨⟨t,j⟩,hj⟩ _
        change G.edge t j = e at hj
        change A t / H t ≤ b e * (G.triangleCost x d t / H t)
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (hH t)
        change (3/2 : ℝ) * _ ≤ b e * (3/2 * ∑ i, a (G.edge t i))
        rw [mul_left_comm (b e), Finset.mul_sum (a := b e)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro i _
        by_cases hij : i = j
        · subst i
          simp [hj,a,arcCost,he]
        · exact mul_le_mul_of_nonneg_right ((cap t i j hij).trans_eq (congrArg b hj)) (ha _)
      _ ≤ 2*b e := by
        rw [← Finset.mul_sum, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hz (hb e)
  let r : E → ℝ := fun e => 2*b e - G.edgeLoad w e
  have hr1 (v : V) : G.tailSum r v = 2 * D v - G.vertexLoad w v := by
    simp only [r, G.tail_sub, G.tail_edgeLoad]
    congr 1
    simp only [D, tailSum, Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    split <;> simp
  have hr2 (v : V) : G.headSum r v = 2 * D v - G.vertexLoad w v := by
    simp only [r, G.head_sub, G.head_edgeLoad]
    congr 1
    rw [show D v = G.headSum b v from bal v]
    simp only [headSum, Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    split <;> simp
  have hr0 (e : E) (he : x e = 0) : 0 ≤ r e := sub_nonneg.mpr (hzload e he)
  have hopt := derivative_nonpos_of_eventually (G.potential_derivative c x r) (by
    filter_upwards [eventually_nonneg_step hx hr0] with s hs
    simp only [zero_mul, add_zero]
    apply hmax _ hs
    intro v
    rw [G.tail_add_smul, G.head_add_smul, hcirc v, hr1 v, hr2 v])
  have hlin : 2*(∑ e, c e * b e) ≤ ∑ e, c e * r e := by
    have hh := sum_nonpos fun t (_ : t ∈ Finset.univ) =>
      mul_nonpos_of_nonneg_of_nonpos (hw t) (htri t)
    simp only [r, mul_sub, Finset.sum_sub_distrib, G.finish_edgeLoad]
    simp_rw [mul_left_comm (c _) (2:ℝ), ← Finset.mul_sum]
    linarith
  have hcost : (∑ v, d v^3 * G.vertexLoad w v) =
      ∑ e, (3/2 : ℝ)*G.localMass h e * a e := by
    rw [G.finish_vertexLoad]
    change (∑ t, w t * H t) = _
    simp_rw [cancel]
    simp only [A,localMass,Finset.mul_sum,Finset.sum_mul]
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [mul_ite, ite_mul, mul_assoc]
  have hst : (∑ v, d v^3 * (2*D v)) =
      ∑ e, x e * (D (G.tail e) * d (G.tail e)^2 + D (G.head e) * d (G.head e)^2) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← G.sum_tail x (fun v => D v*d v^2), ← G.sum_head x (fun v => D v*d v^2),
        ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [← hcirc v]
    change d v^3*(2*D v) = d v*(D v*d v^2)+d v*(D v*d v^2)
    ring

  refine ⟨x,hx,hcirc,hmax,?_⟩
  change (∑ e, c e*r e) - (∑ v, d v^3*G.tailSum r v) ≤ 0 at hopt
  refine hlin.trans ((sub_nonpos.mp hopt).trans ?_)
  simp only [hr1, mul_sub, Finset.sum_sub_distrib]
  rw [hst, hcost, ← Finset.sum_sub_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  unfold a arcCost D d
  ring

theorem weighted_dual (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (bal : G.Circulation b)
    (h : T → Fin 3 → ℝ) (hn : ∀ t i, 0 ≤ h t i)
    (cap : ∀ t i j, i ≠ j → h t i ≤ b (G.edge t j))
    (htail : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * G.localMass h e)
    (hhead : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * G.localMass h e)
    (c : E → ℝ) (htri : ∀ t, (∑ i, c (G.edge t i)) ≤ 0) :
    (∑ e, c e * b e) ≤ 0 := by

  obtain ⟨x,hx,_,_,hs⟩ := G.deficit_dual b hb bal h hn cap c htri
  have hz := hs.trans (Finset.sum_nonpos (fun e _ =>
    mul_nonpos_of_nonneg_of_nonpos (hx e) (add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [htail e]) (sq_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hhead e]) (sq_nonneg _)))))
  linarith

/-- Maximal admissible credit for an occurrence, even with zero capacities. -/
@[expose] def credit (b : E → ℝ) (t : T) (i : Fin 3) : ℝ :=
  min (b (G.edge t (i+1))) (b (G.edge t (i+2)))

theorem credit_iff (b : E → ℝ) (t : T) (i : Fin 3) (u : ℝ) :
    u ≤ G.credit b t i ↔ ∀ j, i ≠ j → u ≤ b (G.edge t j) := by
  unfold credit
  rw [le_min_iff]
  constructor
  · intro h j hij
    have alt : j = i+1 ∨ j = i+2 := by
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact Or.inl rfl | exact Or.inr rfl
    rcases alt with rfl | rfl
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h _ (by fin_cases i <;> decide), h _ (by fin_cases i <;> decide)⟩

theorem credit_dual (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (bal : G.Circulation b)
    (htail : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * G.localMass (G.credit b) e)
    (hhead : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * G.localMass (G.credit b) e)
    (c : E → ℝ) (htri : ∀ t, (∑ i, c (G.edge t i)) ≤ 0) :
    (∑ e, c e * b e) ≤ 0 :=
  G.weighted_dual b hb bal (G.credit b) (fun _ _ => le_min (hb _) (hb _))
    (fun t i j hij => (G.credit_iff b t i _).mp le_rfl j hij) htail hhead c htri

end FractionalTripartite.DirectedTriangles
end
end
