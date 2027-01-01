module
public import Symmetric
import Mathlib.Tactic
open Finset
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

noncomputable section
open Classical


private theorem fourth_price (a b s t u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((s*a^2+t*b^2)/(a^3+b^3))*(u^3+v^3) ≤
    ((s^4+3*u^4)/4)/a + ((t^4+3*v^4)/4)/b := by
  have young (x y : ℝ) : 4*x*y^3 ≤ x^4+3*y^4 := by
    nlinarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ (x+y)^2+2*y^2 by positivity)]
  have cross (c d x y : ℝ) (hc : 0 < c) (hd : 0 < d) :
      4*c^2*x*y^3 ≤ d^3*x^4/c + 3*c^3*y^4/d := by
    have h := young (d*x/c) y
    field_simp at h ⊢
    nlinarith only [h]
  have h := show 0 < a^3+b^3 by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  have h1 := cross a b s v ha hb
  have h2 := cross b a t u hb ha
  have h3 := cross a a s u ha ha
  have h4 := cross b b t v hb hb
  simp only [div_eq_mul_inv] at *
  linarith only [h1,h2,h3,h4]

@[expose] public def directionalDeficit (b : E → ℝ) (v : V) : ℝ :=
  (insert 0 (univ.image (fun e => if G.tail e = v ∨ G.head e = v then
    2/3 * G.tailSum b v - G.localMass (G.credit b) e else 0))).max' (insert_nonempty _ _)

private def charge (S z : V → ℝ) (v : V) := (S v ^ 4 + 3*z v ^ 4)/4

private def body4 (S : V → ℝ) : Set (E → ℝ) :=
  {r | (∀ e, 0 ≤ r e) ∧ ∀ z : V → ℝ,
    (∑ e, r e * (z (G.tail e)^3 + z (G.head e)^3)) ≤ 3 * ∑ v, charge S z v}

private theorem compact4 (S : V → ℝ) : IsCompact (G.body4 S) := by
  have closed : IsClosed (G.body4 S) := by
    unfold body4
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e))
      (isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0:E → ℝ)) (b := fun _ => 3 * ∑ v, charge S 1 v)).of_isClosed_subset closed
  intro r hr
  refine ⟨hr.1, fun e => ?_⟩
  have h := hr.2 1
  simp only [Pi.one_apply,one_pow] at h
  exact le_trans (by linarith [hr.1 e] : r e ≤ r e*(1+1))
    ((single_le_sum (f := fun i => r i*(1+1)) (fun i _ => by have := hr.1 i; positivity) (mem_univ e)).trans h)

private theorem convex4 (S : V → ℝ) : Convex ℝ (G.body4 S) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro e
    exact add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e))
  intro z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith [congrArg (fun c : ℝ => c * (3 * ∑ v, charge S z v)) hab, mul_le_mul_of_nonneg_left (hx.2 z) ha,mul_le_mul_of_nonneg_left (hy.2 z) hb]


/-- Directional fourth moment, using a supporting plane for every real test vector. -/
public theorem directional_packing (R : G.Reversal) (b : E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (bs : ∀ e, b (R.arc e) = b e) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, w (R.face t) = w t) ∧
      (∀ e, G.edgeLoad w e ≤ b e) ∧
      (∑ v, (G.tailSum (fun e => b e - G.edgeLoad w e) v / (3/2)) ^ 4)
        ≤ ∑ v, G.directionalDeficit b v ^ 4 := by
  let S := G.directionalDeficit b
  have hS (v) : 0 ≤ S v := le_max' _ _ (mem_insert_self _ _)
  have dom (e v) (h : G.tail e = v ∨ G.head e = v) :
      2 * G.tailSum b v ≤ 3 * (G.localMass (G.credit b) e + S v) := by
    have he : 2/3 * G.tailSum b v - G.localMass (G.credit b) e ≤ S v := by
      apply le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_univ _,by simp [h]⟩)
    linarith
  have inv := R.invol
  have rt := R.tail
  have flip (t) := R.incidence t
  have rh (e) : G.head (R.arc e) = G.tail e := by rw [← R.tail, R.invol]
  have bal : G.Circulation b := fun v => by simp only [G.rev_sum R b v,bs]

  have cn (z : V → ℝ) (v : V) : 0 ≤ charge S z v := by unfold charge; positivity
  have h0 : (0 : E → ℝ) ∈ G.body4 S := by
    refine ⟨fun _ => le_rfl,fun z => ?_⟩
    simp only [Pi.zero_apply,zero_mul,sum_const_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun v _ => cn z v)
  obtain ⟨w,hw,h1,H⟩ : ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧
      (fun e => b e - G.edgeLoad w e) ∈ G.body4 S := by
    apply G.packing_of_prices b _ (G.compact4 S) (G.convex4 S) h0 (fun _ h => h.1)
    intro f hf
    let avg (g : E → ℝ) (e : E) := (g e + g (R.arc e))/2
    have swap (g h : E → ℝ) : (∑ e, avg g e * h e) = ∑ e, g e * avg h e := by
      have eq : (∑ e, g (R.arc e) * h e) = ∑ e, g e * h (R.arc e) := by
        rw [← Equiv.sum_comp R.arc (fun e => g e * h (R.arc e))]
        simp [inv]
      simp only [avg,div_mul_eq_mul_div,← mul_div_assoc,add_mul,mul_add,← sum_div,sum_add_distrib,eq]
    have cs (e) : avg f (R.arc e) = avg f e := by simp [avg,inv,add_comm]
    have tri (t) : (∑ i, avg f (G.edge t i)) ≤ 0 := by
      have hu := flip t
      simp only [avg,← sum_div,sum_add_distrib,hu f]
      linarith [hf t,hf (R.face t)]
    obtain ⟨x,hx,hcirc,hmax,h⟩ := G.deficit_dual b hb bal (G.credit b)
      (fun t i => (G.credit_iff b t i 0).mpr (fun j _ => hb _))
      (fun t i j hij => (G.credit_iff b t i _).mp le_rfl j hij) (avg f) tri

    let d := G.tailSum x
    let rate4 (e : E) := (S (G.tail e)*d (G.tail e)^2 + S (G.head e)*d (G.head e)^2) /
      (d (G.tail e)^3+d (G.head e)^3)
    let r (e : E) := 3/2*x e*rate4 e
    have nn (e) : 0 ≤ rate4 e := by
      have dn (v) : 0 ≤ d v := G.tailSum_nonneg hx v
      have := dn (G.tail e)
      have := dn (G.head e)
      have := hS (G.tail e)
      have := hS (G.head e)
      unfold rate4
      positivity
    have rn (e) : 0 ≤ r e := mul_nonneg (mul_nonneg (by norm_num) (hx e)) (nn e)
    refine ⟨avg r, ⟨fun e => div_nonneg (add_nonneg (rn _) (rn _)) (by norm_num),?_⟩,?_⟩
    · intro z
      rw [swap]
      have hE (e) : avg (fun i => z (G.tail i)^3 + z (G.head i)^3) e =
          z (G.tail e)^3 + z (G.head e)^3 := by simp only [avg,rt,rh]; ring
      simp_rw [hE]
      have hh := G.share x hx hcirc (fun e => rate4 e * (z (G.tail e)^3+z (G.head e)^3))
        (charge S z) (cn z) (by
          intro e he
          have hb' := he.trans_le (G.headSum_ge hx e)
          rw [← hcirc (G.head e)] at hb'
          exact fourth_price _ _ _ _ _ _ (he.trans_le (G.tailSum_ge hx e)) hb')
      refine le_trans ?_ (show 3/2 * (∑ e, x e * (rate4 e *
        (z (G.tail e)^3+z (G.head e)^3))) ≤ 3 * ∑ v, charge S z v by linarith)
      rw [Finset.mul_sum]
      exact le_of_eq (sum_congr rfl (fun e _ => by unfold r; ring))
    · have ab (e) : avg b e = b e := by unfold avg; rw [bs]; ring
      rw [swap] at h
      simp_rw [ab] at h
      rw [← swap]
      suffices 2 * (∑ e, f e * b e) ≤ 2 * ∑ e, avg f e * r e by linarith
      refine h.trans ?_
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro e _
      rcases (hx e).eq_or_lt with hzero | he
      · simp [r,← hzero]
      have ha := he.trans_le (G.tailSum_ge hx e)
      have hb' := he.trans_le (G.headSum_ge hx e)
      rw [← hcirc (G.head e)] at hb'
      have act := G.active_pair R.arc rt rh (avg f) x cs hx hcirc hmax e he

      have key : S (G.tail e)*G.tailSum x (G.tail e)^2 + S (G.head e)*G.tailSum x (G.head e)^2 ≤
          rate4 e * (2*avg f e) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left act (nn e))
        exact (div_mul_cancel₀ _ (by positivity)).symm
      unfold r
      rw [show 2*(avg f e*(3/2*x e*rate4 e)) =
        x e*(3/2*(rate4 e*(2*avg f e))) by ring]
      apply mul_le_mul_of_nonneg_left _ he.le
      linarith only [mul_le_mul_of_nonneg_right (dom e _ (Or.inl rfl)) (sq_nonneg (G.tailSum x (G.tail e))),
        mul_le_mul_of_nonneg_right (dom e _ (Or.inr rfl)) (sq_nonneg (G.tailSum x (G.head e))),key]
  have he (e) := sub_nonneg.mp (h1 e)
  let W (t : T) := (w t + w (R.face t))/2
  have eq (e) : G.edgeLoad W e = (G.edgeLoad w e + G.edgeLoad w (R.arc e))/2 := by
    rw [← G.rev_load R w e]
    simp only [G.edgeLoad_occ,W,← sum_div,sum_add_distrib]
  refine ⟨W,fun t => div_nonneg (add_nonneg (hw _) (hw _)) (by norm_num),
    fun t => by simp [W,R.involT,add_comm],fun e => ?_,?_⟩
  · rw [eq]
    linarith [he e,he (R.arc e),bs e]
  have er (v) : G.tailSum (fun e => b e - G.edgeLoad W e) v = G.residual b w v := by
    unfold residual
    rw [G.rev_sum R]
    unfold tailSum
    rw [← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro e _
    simp only [eq,bs]
    split <;> ring
  simp_rw [er]
  let A (v) := G.residual b w v / (3/2)
  have h := H A
  have eq4 : (∑ e, (b e - G.edgeLoad w e) * (A (G.tail e)^3 + A (G.head e)^3)) =
      3 * ∑ v, A v ^ 4 := by
    let r (e) := b e - G.edgeLoad w e
    simp only [mul_add,sum_add_distrib]
    rw [← G.sum_tail r (fun v => A v^3),← G.sum_head r (fun v => A v^3)]
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold A residual r
    ring
  rw [eq4] at h
  simp only [charge,← sum_div,sum_add_distrib,← mul_sum] at h
  change (∑ v, A v ^ 4) ≤ ∑ v, S v ^ 4
  linarith

end
end FractionalTripartite.DirectedTriangles
