module

import Mathlib.Tactic
public import Tripartite.Incidence
public import Tripartite.Scalar

open scoped BigOperators

namespace FractionalTripartite

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

noncomputable section
open Classical

public abbrev Occ (e : E) := {p : T × Fin 3 // G.edge p.1 p.2 = e}

public theorem edgeLoad_occ (w : T → ℝ) (e : E) :
    G.edgeLoad w e = ∑ p : G.Occ e, w p.val.1 := by
  unfold edgeLoad
  rw [← Fintype.sum_prod_type (fun p : T × Fin 3 => if G.edge p.1 p.2 = e then w p.1 else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

private theorem ite_sum_zero {I : Type*} [Fintype I] (p : Prop) [Decidable p] (f : I → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases h : p <;> simp [h]

public theorem tail_edgeLoad (w : T → ℝ) (v : V) :
    G.tailSum (G.edgeLoad w) v = G.vertexLoad w v := by
  unfold tailSum vertexLoad edgeLoad
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← G.tail_edge t i]
  calc
    _ = ∑ e : E, if G.edge t i = e then (if G.tail e = v then w t else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : G.edge t i = e <;> simp [h]
    _ = _ := by simp

public theorem head_edgeLoad (w : T → ℝ) (v : V) :
    G.headSum (G.edgeLoad w) v = G.vertexLoad w v := by
  unfold headSum vertexLoad edgeLoad
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin 3, if G.vertex t (i+1) = v then w t else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← G.head_edge t i]
      calc
        _ = ∑ e : E, if G.edge t i = e then (if G.head e = v then w t else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases h : G.edge t i = e <;> simp [h]
        _ = _ := by simp
    _ = _ := by
      exact Fintype.sum_equiv (Equiv.addRight (1 : Fin 3)) _ _ fun _ => rfl

@[expose] public def arcCost (x : E → ℝ) (d : V → ℝ) (e : E) : ℝ :=
    x e * (d (G.tail e)^2 + d (G.head e)^2)

@[expose] public def triangleCost (x : E → ℝ) (d : V → ℝ) (t : T) : ℝ :=
    (3/2 : ℝ) * (∑ i, G.arcCost x d (G.edge t i))

@[expose] public def cubeSum (d : V → ℝ) (t : T) : ℝ :=
    ∑ i, (d (G.vertex t i))^3

@[expose] public def triangleWeight (x : E → ℝ) (d : V → ℝ) (t : T) : ℝ :=
    G.triangleCost x d t / G.cubeSum d t

public theorem triangleWeight_nonneg {x : E → ℝ} {d : V → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) (t : T) :
    0 ≤ G.triangleWeight x d t := by
  unfold triangleWeight triangleCost cubeSum arcCost
  apply div_nonneg
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx _) (by positivity))
  · exact Finset.sum_nonneg (fun i _ => pow_nonneg (hd _) _)

public theorem rotate_three {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) (i : Fin 3) :
    (∑ j, f j) = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    abel
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    abel

public theorem next_head (t : T) (i : Fin 3) :
    G.head (G.edge t (i+2)) = G.tail (G.edge t i) := by
  rw [G.head_edge, G.tail_edge]
  congr 1
  decide +revert

public theorem cost_cancel {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (t : T) :
    G.triangleWeight x (G.tailSum x) t * G.cubeSum (G.tailSum x) t =
      G.triangleCost x (G.tailSum x) t := by
  unfold triangleWeight
  by_cases h : G.cubeSum (G.tailSum x) t = 0
  · have hd (i : Fin 3) : G.tailSum x (G.vertex t i) = 0 := by
      have h₁ : (G.tailSum x (G.vertex t i))^3 ≤ G.cubeSum (G.tailSum x) t :=
        Finset.single_le_sum (fun j _ => pow_nonneg (G.tailSum_nonneg hx _) _) (Finset.mem_univ i)
      rw [h] at h₁
      by_contra hne
      nlinarith [pow_pos (show 0 < G.tailSum x (G.vertex t i) from
        lt_of_le_of_ne (G.tailSum_nonneg hx _) (Ne.symm hne)) 3] 
    have hz (i : Fin 3) : x (G.edge t i) = 0 := by
      apply le_antisymm _ (hx _)
      simpa [G.tail_edge, hd] using G.tailSum_ge hx (G.edge t i)
    simp [h, triangleCost, arcCost, hz]
  · exact div_mul_cancel₀ _ h

private theorem sum_injected_le {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (hf : Function.Injective f) (g : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) :
    (∑ i, g (f i)) ≤ ∑ j, g j := by
  rw [← Finset.sum_image (f := g) (g := f) (fun a _ b _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hg j)

public theorem zero_edge_bound {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hc : G.Circulation x) (e : E) (he : x e = 0) :
    G.edgeLoad (G.triangleWeight x (G.tailSum x)) e ≤ 2 := by
  let d := G.tailSum x
  let a := d (G.head e)
  let b := d (G.tail e)
  have hd (v : V) : 0 ≤ d v := G.tailSum_nonneg hx v
  let next (p : G.Occ e) := G.edge p.val.1 (p.val.2+1)
  let last (p : G.Occ e) := G.edge p.val.1 (p.val.2+2)
  have hnT (p : G.Occ e) : G.tail (next p) = G.head e := by
    dsimp [next]
    rw [G.tail_edge, ← G.head_edge, p.property]
  have hlH (p : G.Occ e) : G.head (last p) = G.tail e := by
    dsimp [last]
    rw [G.next_head, p.property]
  have hnH (p : G.Occ e) : G.head (next p) = G.vertex p.val.1 (p.val.2+2) := by
    dsimp [next]
    rw [G.head_edge]
    have hadd : ∀ j : Fin 3, j+1+1=j+2 := by decide
    rw [hadd]
  have hlT (p : G.Occ e) : G.tail (last p) = G.vertex p.val.1 (p.val.2+2) := G.tail_edge _ _
  have hnext : Function.Injective next := by
    intro p q h
    apply Subtype.ext
    apply G.completionUnique e p.property q.property
    simpa only [hnH] using congrArg G.head h
  have hlast : Function.Injective last := by
    intro p q h
    apply Subtype.ext
    apply G.completionUnique e p.property q.property
    simpa only [hlT] using congrArg G.tail h
  have hA : (∑ p : G.Occ e, x (next p)) ≤ a := by
    have h := sum_injected_le next hnext (fun j => if G.tail j = G.head e then x j else 0)
      (fun j => by split <;> simp_all)
    simpa [hnT, a, d, tailSum] using h
  have hB : (∑ p : G.Occ e, x (last p)) ≤ b := by
    have h := sum_injected_le last hlast (fun j => if G.head j = G.tail e then x j else 0)
      (fun j => by split <;> simp_all)
    simpa [hlH, b, d, hc (G.tail e), headSum] using h
  have hformula (p : G.Occ e) :
      G.triangleWeight x d p.val.1 =
        ((3/2 : ℝ) * (x (next p)*(a^2+(d (G.vertex p.val.1 (p.val.2+2)))^2) +
                      x (last p)*((d (G.vertex p.val.1 (p.val.2+2)))^2+b^2))) /
        (b^3+a^3+(d (G.vertex p.val.1 (p.val.2+2)))^3) := by
    unfold triangleWeight triangleCost cubeSum
    rw [rotate_three _ p.val.2, rotate_three _ p.val.2]
    simp only [arcCost]
    change (3/2 : ℝ) * _ / _ = _
    rw [p.property, he, zero_mul, zero_add, G.tail_edge, ← G.head_edge, p.property]
    rw [show G.edge p.val.1 (p.val.2+1) = next p from rfl,
        show G.edge p.val.1 (p.val.2+2) = last p from rfl]
    have hv : G.vertex p.val.1 p.val.2 = G.tail e := by
      rw [← G.tail_edge p.val.1 p.val.2, p.property]
    rw [hnH, hlT, hlH, hv]
  rw [G.edgeLoad_occ]
  by_cases hab : 0 < a+b
  · obtain ⟨α,β,hα,hβ,hbound,ht⟩ := scalar_bound (hd _) (hd _) hab
    calc
      _ ≤ ∑ p : G.Occ e, (x (next p)/α + x (last p)/β) := by
        apply Finset.sum_le_sum
        intro p _
        rw [hformula]
        let t := d (G.vertex p.val.1 (p.val.2+2))
        change (3/2 : ℝ)*(x (next p)*(a^2+t^2)+x (last p)*(t^2+b^2)) /
          (b^3+a^3+t^3) ≤ _
        have ht0 : 0 ≤ t := hd _
        have ha0 : 0 ≤ a := hd _
        have hb0 : 0 ≤ b := hd _
        have hden : 0 < b^3+a^3+t^3 := by
          rcases (hd (G.head e)).eq_or_lt with h | h
          · have hb' : 0 < b := by change 0 = a at h; linarith
            positivity
          · change 0 < a at h
            positivity
        obtain ⟨ha,hb⟩ := ht t ht0
        have h₁ : (3/2 : ℝ)*(a^2+t^2)/(b^3+a^3+t^3) ≤ 1/α := by
          apply (div_le_div_iff₀ hden hα).2
          linarith only [ha, show (3/2 : ℝ)*(a^2+t^2)*α = (3*α*(a^2+t^2))/2 by ring]
        have h₂ : (3/2 : ℝ)*(t^2+b^2)/(b^3+a^3+t^3) ≤ 1/β := by
          apply (div_le_div_iff₀ hden hβ).2
          linarith only [hb, show (3/2 : ℝ)*(t^2+b^2)*β = (3*β*(b^2+t^2))/2 by ring]
        calc
          _ = x (next p)*((3/2 : ℝ)*(a^2+t^2)/(b^3+a^3+t^3)) +
                x (last p)*((3/2 : ℝ)*(t^2+b^2)/(b^3+a^3+t^3)) := by ring
          _ ≤ x (next p)*(1/α)+x (last p)*(1/β) := by gcongr <;> apply hx
          _ = _ := by ring
      _ = (∑ p : G.Occ e, x (next p))/α + (∑ p : G.Occ e, x (last p))/β := by
        simp [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ a/α+b/β := add_le_add (div_le_div_of_nonneg_right hA hα.le)
          (div_le_div_of_nonneg_right hB hβ.le)
      _ ≤ 2 := hbound
  · have hzeroA : a = 0 := by have := hd (G.head e); have := hd (G.tail e); change 0 ≤ b at this; have ha' : 0 ≤ a := hd _; linarith
    have hzeroB : b = 0 := by have hb' : 0 ≤ b := hd _; linarith
    have hnext0 (p : G.Occ e) : x (next p) = 0 := by
      have h := G.tailSum_ge hx (next p)
      rw [hnT] at h
      change x (next p) ≤ a at h
      linarith [hx (next p)]
    have hlast0 (p : G.Occ e) : x (last p) = 0 := by
      have h := G.headSum_ge hx (last p)
      rw [hlH, ← hc] at h
      change x (last p) ≤ b at h
      linarith [hx (last p)]
    change (∑ p : G.Occ e, G.triangleWeight x d p.val.1) ≤ 2
    simp [hformula, hnext0, hlast0]

end

end DirectedTriangles

end FractionalTripartite
