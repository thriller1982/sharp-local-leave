module
public import Symmetric
public import Rounding
import Mathlib.Tactic
open Finset Classical
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)
noncomputable section

private def restrictTo (P : T → Prop) [DecidablePred P] : DirectedTriangles V E {t // P t} where
  tail := G.tail
  head := G.head
  vertex t := G.vertex t.val
  vertex_injective t := G.vertex_injective _
  edge t := G.edge t.val
  edge_injective t := G.edge_injective _
  tail_edge t := G.tail_edge _
  head_edge t := G.head_edge _
  completionUnique := by
    intro e a ha b hb h
    have inj := G.completionUnique e
    have eq := @inj (a.1.val,a.2) ha (b.1.val,b.2) hb h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun x : T × Fin 3 => x.2) eq)

private def reverseOn (R : G.Reversal) (P : T → Prop) [DecidablePred P]
    (h : ∀ t, P t → P (R.face t)) : (G.restrictTo P).Reversal where
  arc := R.arc
  face := {
    toFun := fun t => ⟨R.face t.val,h _ t.property⟩
    invFun := fun t => ⟨R.face t.val,h _ t.property⟩
    left_inv := fun t => Subtype.ext (R.involT t.val)
    right_inv := fun t => Subtype.ext (R.involT t.val) }
  invol := R.invol
  involT := fun t => Subtype.ext (R.involT t.val)
  tail := R.tail
  incidence t := R.incidence t.val

private theorem growth (W : T → ℝ) (hn : ∀ t, 0 ≤ W t) (j : ℝ) (hj : 0 ≤ j)
    (hw : ∀ e, G.edgeLoad W e ≤ j) (v : V) :
    (G.restrictTo (fun t => W t < 2)).deficit 1 v ≤ G.deficit 1 v + j/2 := by
  let P := fun t => W t < 2
  let H := G.restrictTo P
  have mass (e) : G.localMass (G.credit 1) e ≤ H.localMass (H.credit 1) e + j/2 := by
    have lost : 2 * G.localMass (G.credit 1) e ≤
        2 * H.localMass (H.credit 1) e + G.edgeLoad W e := by
      unfold localMass
      rw [← Fintype.sum_subtype_add_sum_subtype P (fun t => ∑ i, if G.edge t i = e then G.credit 1 t i else 0)]
      have eq : (∑ t : Subtype P, ∑ i, if G.edge t.val i = e then G.credit 1 t.val i else 0) =
          ∑ t, ∑ i, if H.edge t i = e then H.credit 1 t i else 0 := rfl
      rw [eq,mul_add]
      apply add_le_add le_rfl
      unfold edgeLoad
      rw [← Fintype.sum_subtype_add_sum_subtype P (fun t => ∑ i, if G.edge t i = e then W t else 0)]
      refine le_add_of_nonneg_of_le (sum_nonneg fun t _ => sum_nonneg fun i _ => ?_) ?_
      · split <;> simp [hn]
      rw [mul_sum]
      apply sum_le_sum
      intro t _
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have h : 2 ≤ W t.val := le_of_not_gt t.property
      split <;> simp [credit,h]
    linarith [hw e]
  have dn : 0 ≤ G.deficit 1 v := le_max' _ _ (mem_insert_self _ _)
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · positivity
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  change (if G.tail e = v ∨ G.head e = v then H.shortfall 1 e else 0) ≤ _
  split
  next h =>
    have hd : G.shortfall 1 e ≤ G.deficit 1 v := by
      apply le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_univ _,by simp [h]⟩)
    have h1 := (max_le_iff.mp hd).2
    apply max_le (by positivity)
    change 2/3 * max (G.tailSum 1 (G.tail e)) (G.tailSum 1 (G.head e)) -
      H.localMass (H.credit 1) e ≤ _
    linarith [mass e]
  next => positivity

@[expose] public def lp (p : ℝ) (r : V → ℝ) := (∑ v, r v ^ p) ^ (1/p)

private theorem monoLp (p : ℝ) (hp : 1 ≤ p) {r s : V → ℝ} (hn : ∀ v, 0 ≤ r v)
    (h : ∀ v, r v ≤ s v) : lp p r ≤ lp p s := by
  have h0 : 0 < p := by linarith
  exact Real.rpow_le_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (hn v) _)
    (sum_le_sum fun v _ => Real.rpow_le_rpow (hn v) (h v) h0.le) (by positivity)

private theorem next_round (R : G.Reversal) (p : ℝ) (hp : 1 ≤ p) (hu : p ≤ 7)
    (W : T → ℝ) (hn : ∀ t, 0 ≤ W t) (hs : ∀ t, W (R.face t) = W t)
    (j : ℝ) (hj : 0 ≤ j) (hw : ∀ e, G.edgeLoad W e ≤ j) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, w (R.face t) = w t) ∧
      (∀ e, G.edgeLoad w e ≤ 1) ∧ (∀ t, 2 ≤ W t → w t = 0) ∧
      lp p (fun v => G.tailSum (fun e => 1-G.edgeLoad w e) v / (3/2)) ≤
        lp p (fun v => G.deficit 1 v + j/2) := by
  let P := fun t => W t < 2
  let H := G.restrictTo P
  let R' := G.reverseOn R P (fun t ht => by change W (R.face t) < 2; rw [hs]; exact ht)
  obtain ⟨u,hnn,sym,cap,bound⟩ := H.sharp_packing R' 1 (fun _ => zero_le_one) (fun _ => rfl) p hp hu
  let w (t : T) := if h : P t then u ⟨t,h⟩ else 0
  have load (e) : G.edgeLoad w e = H.edgeLoad u e := by
    unfold edgeLoad
    rw [← Fintype.sum_subtype_add_sum_subtype P (fun t => ∑ i, if G.edge t i = e then w t else 0)]
    have onP (t : Subtype P) : w t.val = u t := by simp [w,t.property]
    have off (t : {t // ¬P t}) : w t.val = 0 := by simp [w,t.property]
    simp only [onP,off,ite_self,sum_const_zero,add_zero]
    rfl
  refine ⟨w,fun t => by unfold w; split; exact hnn _; exact le_rfl,?_,fun e => by rw [load]; exact cap e,?_,?_⟩
  · intro t
    by_cases h : P t
    · have h' : P (R.face t) := by simpa [P,hs] using h
      rw [show w (R.face t) = u ⟨_,h'⟩ by simp [w,h'],show w t = u ⟨_,h⟩ by simp [w,h]]
      exact sym ⟨t,h⟩
    · have h' : ¬P (R.face t) := by simpa [P,hs] using h
      simp [w,h,h']
  · intro t h
    simp [w,P,not_lt.mpr h]
  simp_rw [load]
  have h0 : 0 < p := by linarith
  have hnn' (v) : 0 ≤ H.tailSum (fun e => (1:E → ℝ) e-H.edgeLoad u e) v / (3/2) :=
    div_nonneg (H.tailSum_nonneg (fun e => sub_nonneg.mpr (cap e)) _) (by norm_num)
  have bd := Real.rpow_le_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (hnn' v) p)
    bound (show 0 ≤ 1/p by positivity)
  exact bd.trans (monoLp p hp (r := H.deficit 1) (fun _ => le_max' _ _ (mem_insert_self _ _))
    (G.growth W hn j hj hw))

/-- Average t rounds on the successively restricted triangle families.
The residual norm here is divided by 3/2, as in sharp_packing. -/
public theorem capped_packing (R : G.Reversal) (p : ℝ) (hp : 1 ≤ p) (hu : p ≤ 7)
    (t : ℕ) (ht : 0 < t) :
    ∃ w : T → ℝ, (∀ a, 0 ≤ w a) ∧ (∀ a, w (R.face a) = w a) ∧
      (∀ e, G.edgeLoad w e ≤ 1) ∧ (∀ a, w a ≤ 3/(t:ℝ)) ∧
      lp p (fun v => G.tailSum (fun e => 1-G.edgeLoad w e) v / (3/2)) ≤
        lp p (G.deficit 1) + (Fintype.card V:ℝ)^(1/p)*(t/2:ℝ) := by
  have p0 : 0 < p := by linarith
  have t0 : 0 < (t:ℝ) := by exact_mod_cast ht
  let B := lp p (fun v => G.deficit 1 v + (t:ℝ)/2)
  let r (j : ℝ) (W : T → ℝ) (v : V) := G.tailSum (fun e => j-G.edgeLoad W e) v / (3/2)
  have rn (j : ℝ) (W : T → ℝ) (h : ∀ e, G.edgeLoad W e ≤ j) (v : V) :
      0 ≤ r j W v := div_nonneg (G.tailSum_nonneg (fun e => sub_nonneg.mpr (h e)) _) (by norm_num)
  have dn (v) : 0 ≤ G.deficit 1 v := le_max' _ _ (mem_insert_self _ _)
  have build (j : ℕ) (hj : j ≤ t) :
      ∃ W : T → ℝ, (∀ a, 0 ≤ W a) ∧ (∀ a, W (R.face a) = W a) ∧
        (∀ e, G.edgeLoad W e ≤ j) ∧ (∀ a, W a ≤ 3) ∧ lp p (r j W) ≤ j*B := by
    induction j with
    | zero =>
      refine ⟨0,fun _ => le_rfl,fun _ => rfl,?_,by simp,?_⟩
      · simp [edgeLoad]
      simp [lp,r,edgeLoad,tailSum,Real.zero_rpow p0.ne',Real.zero_rpow (by positivity : p⁻¹ ≠ 0)]
    | succ j ih =>
      obtain ⟨W,hn,hs,cap,lim,bound⟩ := ih (by omega)
      obtain ⟨w,hwn,hws,wcap,stop,H⟩ := G.next_round R p hp hu W hn hs j (by positivity) cap
      have load (e) : G.edgeLoad (W+w) e = G.edgeLoad W e + G.edgeLoad w e := by
        simp only [G.edgeLoad_occ,Pi.add_apply,sum_add_distrib]
      refine ⟨W+w,fun a => add_nonneg (hn a) (hwn a),fun a => by simp [hs,hws],
        fun e => by rw [load,Nat.cast_succ]; exact add_le_add (cap e) (wcap e),?_,?_⟩
      · intro a
        rw [Pi.add_apply]
        by_cases ha : 2 ≤ W a
        · simpa [stop a ha] using lim a
        have h1 : w a ≤ G.edgeLoad w (G.edge a 0) := by
          unfold edgeLoad
          refine le_trans ?_ (single_le_sum (f := fun b => ∑ i, if G.edge b i = G.edge a 0 then w b else 0)
            (fun b _ => sum_nonneg fun i _ => by split <;> simp [hwn]) (mem_univ a))
          simpa using single_le_sum (f := fun i => if G.edge a i = G.edge a 0 then w a else 0)
            (fun i _ => by split <;> simp [hwn]) (mem_univ (0 : Fin 3))
        linarith [wcap (G.edge a 0)]
      have eq : r (↑(j+1:ℕ)) (W+w) = fun v => r j W v + r 1 w v := by
        funext v
        simp only [r,tailSum,load,Nat.cast_succ,← add_div,← sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intro e _
        split <;> ring
      have hb : lp p (r 1 w) ≤ B := by
        refine H.trans (monoLp p hp (fun v => add_nonneg (dn v) (by positivity)) ?_)
        intro v
        have h : (j:ℝ) ≤ t := by exact_mod_cast (show j ≤ t by omega)
        linarith
      rw [eq,Nat.cast_succ]
      have m := Real.Lp_add_le_of_nonneg univ (f := r j W) (g := r 1 w) hp
        (fun v _ => rn j W cap v) (fun v _ => rn 1 w wcap v)
      exact m.trans ((add_le_add bound hb).trans_eq (by ring))
  obtain ⟨W,hn,hs,cap,lim,bound⟩ := build t le_rfl
  let w (a) := W a / (t:ℝ)
  have load (e) : G.edgeLoad w e = G.edgeLoad W e / t := by
    simp [edgeLoad,w,sum_div,ite_div]
  refine ⟨w,fun a => div_nonneg (hn a) t0.le,fun a => by simp [w,hs],
    fun e => by rw [load]; exact (div_le_one t0).mpr (cap e),
    fun a => div_le_div_of_nonneg_right (lim a) t0.le,?_⟩
  have er (v) : r 1 w v = r t W v / t := by
    have eq (e) : 1-G.edgeLoad w e = ((t:ℝ)-G.edgeLoad W e)/t := by rw [load,sub_div,div_self t0.ne']
    simp only [r,tailSum,eq,div_right_comm _ (3/2:ℝ) (t:ℝ),sum_div,ite_div,zero_div]
  change lp p (r 1 w) ≤ _
  have sc : lp p (r 1 w) = lp p (r t W) / t := by
    unfold lp
    simp_rw [er,fun v => Real.div_rpow (rn t W cap v) t0.le,← sum_div]
    rw [Real.div_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (rn t W cap v) _) (by positivity),
      ← Real.rpow_mul t0.le,mul_one_div_cancel p0.ne',Real.rpow_one]
  rw [sc]
  refine ((div_le_iff₀ t0).mpr (bound.trans_eq (mul_comm _ _))).trans ?_
  have m := Real.Lp_add_le_of_nonneg univ (f := G.deficit 1) (g := fun _ => (t:ℝ)/2) hp
    (fun v _ => dn v) (fun _ _ => by positivity)
  refine m.trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ (t:ℝ)/2),mul_one_div_cancel p0.ne',Real.rpow_one]
  rfl

end
end FractionalTripartite.DirectedTriangles
