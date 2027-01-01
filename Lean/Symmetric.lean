module
public import Packing
import Mathlib.Tactic
open Finset
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

noncomputable section
open Classical

/-- Each undirected edge and allowed triangle is represented by its two orientations. -/
public structure Reversal where
  arc : E ≃ E
  face : T ≃ T
  invol : ∀ e, arc (arc e) = e
  involT : ∀ t, face (face t) = t
  tail : ∀ e, G.tail (arc e) = G.head e
  incidence : ∀ t, ∀ f : E → ℝ,
    (∑ i, f (arc (G.edge t i))) = ∑ i, f (G.edge (face t) i)

@[expose] public def shortfall (b : E → ℝ) (e : E) : ℝ :=
  max 0 ((2/3) * max (G.tailSum b (G.tail e)) (G.tailSum b (G.head e)) -
    G.localMass (G.credit b) e)

@[expose] public def deficit (b : E → ℝ) (v : V) : ℝ :=
  (insert 0 (univ.image (fun e => if G.tail e = v ∨ G.head e = v then G.shortfall b e else 0))).max'
    (insert_nonempty _ _)

private theorem rev_sum (R : G.Reversal) (f : E → ℝ) (v : V) :
    G.headSum f v = G.tailSum (fun e => f (R.arc e)) v := by
  unfold headSum tailSum
  rw [← Equiv.sum_comp R.arc (fun e => if G.tail e = v then f (R.arc e) else 0)]
  simp only [R.tail,R.invol]

private theorem rev_load (R : G.Reversal) (w : T → ℝ) (e : E) :
    G.edgeLoad (fun t => w (R.face t)) e = G.edgeLoad w (R.arc e) := by
  let f (i : E) : ℝ := if i=e then 1 else 0
  have hf (i) : f (R.arc i) = if i=R.arc e then 1 else 0 := by
    have h : R.arc i = e ↔ i = R.arc e := by
      rw [← R.arc.injective.eq_iff (a := i) (b := R.arc e),R.invol]
    simp only [f,h]
  have eq := G.finish_edgeLoad (fun t => w (R.face t)) f
  rw [← Equiv.sum_comp R.face (fun t => w (R.face t) * ∑ i, f (G.edge t i))] at eq
  simp_rw [R.involT,← R.incidence _ f,hf] at eq
  have h2 := G.finish_edgeLoad w (fun i => if i=R.arc e then 1 else 0)
  exact (by simpa [f] using eq.trans h2.symm)

/-- The power-sum form avoids any division by the norm of a zero deficit vector. -/
public theorem sharp_packing (R : G.Reversal) (b : E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (bs : ∀ e, b (R.arc e) = b e)
    (p : ℝ) (hp : 1 ≤ p) (hu : p ≤ 7) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, w (R.face t) = w t) ∧
      (∀ e, G.edgeLoad w e ≤ b e) ∧
      (∑ v, (G.tailSum (fun e => b e - G.edgeLoad w e) v / (3/2)) ^ p)
        ≤ ∑ v, G.deficit b v ^ p := by
  have rh (e) : G.head (R.arc e) = G.tail e := by rw [← R.tail, R.invol]
  have bal : G.Circulation b := fun v => by simp only [G.rev_sum R b v,bs]
  have dom (e v) (h : G.tail e = v ∨ G.head e = v) : G.shortfall b e ≤ G.deficit b v := by
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_univ _,by simp [h]⟩)
  have dn (v) : 0 ≤ G.deficit b v := le_max' _ _ (mem_insert_self _ _)
  have cap (e v) (h : G.tailSum b v ≤ max (G.tailSum b (G.tail e)) (G.tailSum b (G.head e))) :
      2 * G.tailSum b v ≤ 3 * (G.localMass (G.credit b) e + G.shortfall b e) := by
    unfold shortfall
    linarith [le_max_right (0:ℝ) ((2/3) * max (G.tailSum b (G.tail e)) (G.tailSum b (G.head e)) -
      G.localMass (G.credit b) e)]
  obtain ⟨w,hw,he,H⟩ := G.fractional_packing R.arc R.invol R.tail rh
    (fun t => ⟨R.face t,R.incidence t⟩) b hb bal bs (G.shortfall b) (G.deficit b)
    (fun _ => le_max_left _ _) (fun e => dom e _ (Or.inl rfl)) (fun e => dom e _ (Or.inr rfl))
    dn p hp hu (fun e => cap e _ (le_max_left _ _)) (fun e => cap e _ (le_max_right _ _))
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
  exact H

end
end FractionalTripartite.DirectedTriangles
