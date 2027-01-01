module
public import Reduction
public import Rounds
import Mathlib.Tactic
open Finset Classical FractionalTripartite
namespace LocalLeave.Auxiliary
noncomputable section
variable {V E T : Type} [Fintype V] [Fintype E] [Fintype T]

/-- Forget orientations, splitting the contribution equally between the
two directed faces of each undirected triangle. -/
@[expose] public def tensor (H : T → Finset E) (w : T → ℝ) (i j k : E) :=
  ∑ a, if i ∈ H a ∧ j ∈ H a ∧ k ∈ H a ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then w a / 2 else 0

private theorem pair_sum (H : T → Finset E) (h3 : ∀ a, (H a).card = 3)
    (w : T → ℝ) (i j : E) :
    (∑ k, tensor H w i j k) = ∑ a, if i ∈ H a ∧ j ∈ H a ∧ i ≠ j then w a/2 else 0 := by
  unfold tensor
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  split
  next h =>
    let s := ((H a).erase i).erase j
    have c : s.card = 1 := by
      unfold s
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h.2.2,h.2.1⟩),card_erase_of_mem h.1,h3]
    have eq (k) : (i ∈ H a ∧ j ∈ H a ∧ k ∈ H a ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) ↔ k ∈ s := by
      simp only [s,mem_erase]
      grind
    simp_rw [eq]
    rw [← sum_filter]
    simp [c]
  next h =>
    apply sum_eq_zero
    intro k _
    split <;> tauto

private theorem one_degree (H : T → Finset E) (h3 : ∀ a, (H a).card = 3)
    (w : T → ℝ) (i : E) :
    degree (tensor H w) i = (∑ a, if i ∈ H a then w a else 0) / 2 := by
  unfold degree
  simp_rw [pair_sum H h3]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases hi : i ∈ H a
  · have eq (j) : (i ∈ H a ∧ j ∈ H a ∧ i ≠ j) ↔ j ∈ (H a).erase i := by
      simp only [mem_erase]
      grind
    simp_rw [eq]
    rw [← sum_filter]
    rw [show univ.filter (fun j => j ∈ (H a).erase i) = (H a).erase i by ext; simp,
      sum_const,card_erase_of_mem hi,h3]
    simp [hi]
    ring
  · simp [hi]

public theorem tensor_pair (H : T → Finset E) (h3 : ∀ a, (H a).card = 3)
    (simple : ∀ i j, i ≠ j → (univ.filter (fun a => i ∈ H a ∧ j ∈ H a)).card ≤ 2)
    (w : T → ℝ) (t : ℕ) (bound : ∀ a, w a ≤ 3/(t:ℝ)) (i j : E) :
    (∑ k, tensor H w i j k) ≤ 3/(t:ℝ) := by
  rw [pair_sum H h3]
  by_cases ne : i = j
  · simp [ne]; positivity
  simp only [iff_true_intro (show i ≠ j from ne),and_true]
  rw [← sum_filter]
  refine (sum_le_sum (fun a _ => div_le_div_of_nonneg_right (bound a) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h : ((univ.filter (fun a => i ∈ H a ∧ j ∈ H a)).card:ℝ) ≤ 2 := by exact_mod_cast simple i j ne
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

variable (G : DirectedTriangles V (E × Bool) T)

@[expose] public def edges (a : T) := univ.image fun i => (G.edge a i).1

public theorem tensor_degree (R : G.Reversal) (rev : ∀ e, R.arc (e,false) = (e,true))
    (inj : ∀ a, Function.Injective (fun i => (G.edge a i).1))
    (w : T → ℝ) (hw : ∀ a, w (R.face a) = w a) (e : E) :
    degree (tensor (edges G) w) e = G.edgeLoad w (e,false) := by
  have h3 (a) : (edges G a).card = 3 := by
    unfold edges
    rw [card_image_of_injective _ (inj a),card_univ,Fintype.card_fin]
  have sym : G.edgeLoad w (e,false) = G.edgeLoad w (e,true) := by
    simpa only [hw,rev] using G.rev_load R w (e,false)
  have eq (a) : (if e ∈ edges G a then w a else 0) =
      (∑ i, if G.edge a i = (e,false) then w a else 0) +
      ∑ i, if G.edge a i = (e,true) then w a else 0 := by
    have lhs : (∑ b ∈ edges G a, if b=e then w a else 0) = if e ∈ edges G a then w a else 0 := by simp
    rw [← lhs]
    unfold edges
    rw [sum_image (inj a).injOn,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases h : G.edge a i with ⟨b,bit⟩
    cases bit <;> simp
  rw [one_degree _ h3]
  simp_rw [eq,sum_add_distrib]
  have id (b : Bool) : (∑ a, ∑ i, if G.edge a i = (e,b) then w a else 0) = G.edgeLoad w (e,b) := by
    unfold DirectedTriangles.edgeLoad
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [id,id]
  linarith

/-- Finite form of the integer bound conditional on the matching estimate.
Endpoint labels encode the two orientations of each graph edge. -/
public theorem integer_of_starBound (R : G.Reversal) (rev : ∀ e, R.arc (e,false) = (e,true))
    (inj : ∀ a, Function.Injective (fun i => (G.edge a i).1))
    (simple : ∀ i j, i ≠ j → (univ.filter (fun a => i ∈ edges G a ∧ j ∈ edges G a)).card ≤ 2)
    (l r : E → V) (hl : ∀ e, G.tail (e,false) = l e) (hr : ∀ e, G.tail (e,true) = r e)
    (hne : ∀ e, l e ≠ r e)
    (n t : ℕ) (h5 : 5 ≤ n) (ht : 3 ≤ t) (hv : Fintype.card V ≤ n)
    (he : Fintype.card E ≤ n^2) (htn : t ≤ n) (hstar : ∀ v, (star l r v).card ≤ n)
    (B : ℝ) (hB : 0 ≤ B) (input : StarBound V n t B)
    (p : ℝ) (hp : 1 ≤ p) (hu : p ≤ 7) :
    ∃ K : E → E → E → Prop, Matching K ∧
      (∀ i j k, K i j k → ∃ a, i ∈ edges G a ∧ j ∈ edges G a ∧ k ∈ edges G a ∧
        i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
      (∑ v, ((leave l r K v).card:ℝ)^p)^(1/p) ≤
        3/2 * DirectedTriangles.lp p (G.deficit 1) +
          (Fintype.card V:ℝ)^(1/p)*(B+7/4*t+1) := by
  obtain ⟨w,hn,hs,cap,lim,bd⟩ := G.capped_packing R p hp hu t (by omega)
  let f := tensor (edges G) w
  have hd := tensor_degree G R rev inj w hs
  have h3 (a) : (edges G a).card = 3 := by
    unfold edges
    rw [card_image_of_injective _ (inj a),card_univ,Fintype.card_fin]
  have nn (i j k) : 0 ≤ f i j k := by
    apply sum_nonneg
    intro a _
    split
    · exact div_nonneg (hn a) (by norm_num)
    · exact le_rfl
  have flip (i j k) : f i j k = f j i k := by
    apply sum_congr rfl
    intro a _
    split_ifs <;> grind
  have swap (i j k) : f i j k = f i k j := by
    apply sum_congr rfl
    intro a _
    split_ifs <;> grind
  have diag (i j) : f i i j = 0 := by simp [f,tensor]
  have fc (e) : degree f e ≤ 1 := (hd e).trans_le (cap _)
  obtain ⟨K,hk,pos,round⟩ := round_of_starBound l r hne t ht f nn flip swap diag fc
    (tensor_pair _ h3 simple w t lim) n h5 hv he htn hstar B hB input p hp
  refine ⟨K,hk,?_,?_⟩
  · intro i j k h
    by_contra! no
    have z : f i j k = 0 := by
      apply sum_eq_zero
      intro a _
      split
      · grind
      · rfl
    exact (pos i j k h).ne' z
  let u (v) := G.tailSum (fun e => 1-G.edgeLoad w e) v / (3/2)
  have eq (v) : residual l r f v = u v * (3/2) := by
    unfold u
    rw [div_mul_cancel₀ _ (by norm_num)]
    unfold residual DirectedTriangles.tailSum
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro e _
    have sym : G.edgeLoad w (e,false) = G.edgeLoad w (e,true) := by
      simpa only [hs,rev] using G.rev_load R w (e,false)
    have := hne e
    simp only [Fintype.sum_bool,hl,hr,← sym,show degree f e = G.edgeLoad w (e,false) from hd e]
    unfold incident
    split_ifs <;> grind
  have un (v) : 0 ≤ u v :=
    div_nonneg (G.tailSum_nonneg (fun e => sub_nonneg.mpr (cap e)) _) (by norm_num)
  have p0 : 0 < p := by linarith
  have sc : (∑ v, residual l r f v ^ p)^(1/p) = DirectedTriangles.lp p u * (3/2) := by
    have point (v) : residual l r f v ^ p = u v ^ p * (3/2:ℝ)^p := by
      rw [eq,Real.mul_rpow (un v) (by norm_num)]
    simp_rw [point,← sum_mul]
    rw [Real.mul_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (un v) _) (by positivity),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3/2),mul_one_div_cancel p0.ne',Real.rpow_one]
    rfl
  rw [sc] at round
  change DirectedTriangles.lp p u ≤ _ at bd
  linarith only [bd,round]

end
end LocalLeave.Auxiliary
