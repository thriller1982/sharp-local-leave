module

import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace FractionalTripartite

private theorem cubicRoot (a K : ℝ) (hK : 0 < K) :
    ∃ x : ℝ, 0 < x ∧ x^3 + 3*a^2*x = K := by
  let f : ℝ → ℝ := fun x => x^3 + 3*a^2*x
  have hR : 0 ≤ K + 1 := by linarith
  have hf : Continuous f := by unfold f; fun_prop
  have hend : K ∈ Set.Icc (f 0) (f (K+1)) := by
    change 0^3 + 3*a^2*0 ≤ K ∧ K ≤ (K+1)^3 + 3*a^2*(K+1)
    constructor
    · nlinarith
    · have h₁ : 0 ≤ 3*a^2*(K+1) := by positivity
      nlinarith [pow_nonneg hK.le 3, sq_nonneg K]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hR hf.continuousOn hend
  have hxp : 0 < x := by
    by_contra! hn
    have hx0 : x = 0 := le_antisymm hn hx.1
    subst x
    simp [f] at hfx
    linarith
  exact ⟨x, hxp, hfx⟩

private noncomputable def ratio (s : ℝ) : ℝ := 2*s^3/(1+3*s^2)

private theorem ratio_monotone {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    ratio p < ratio q := by
  have hq : 0 ≤ q := hp.trans hpq.le
  unfold ratio
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hf : 0 < 2 * (q-p) * (q^2+q*p+p^2+3*p^2*q^2) := by
    apply mul_pos (mul_pos (by norm_num) (sub_pos.mpr hpq))
    have hq2 : 0 < q^2 := pow_pos (hp.trans_lt hpq) _
    have h₁ : 0 ≤ q*p := mul_nonneg hq hp
    have h₂ : 0 ≤ 3*p^2*q^2 := by positivity
    linarith [sq_nonneg p]
  nlinarith only [hf]

private theorem ratio_two (p : ℝ) : 1 ≤ ratio p + ratio (2-p) := by
  have hd : 0 < (1+3*p^2)*(1+3*(2-p)^2) := by positivity
  have he : ratio p + ratio (2-p) - 1 =
      3*(p-1)^4/((1+3*p^2)*(1+3*(2-p)^2)) := by
    unfold ratio
    field_simp; ring
  have hn : 0 ≤ 3*(p-1)^4/((1+3*p^2)*(1+3*(2-p)^2)) :=
    div_nonneg (by positivity) hd.le
  linarith

public theorem scalar_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ a/α+b/β ≤ 2 ∧
    ∀ t : ℝ, 0 ≤ t →
      3*α*(a^2+t^2) ≤ 2*(a^3+b^3+t^3) ∧
      3*β*(b^2+t^2) ≤ 2*(a^3+b^3+t^3) := by
  have hs : 0 < a^3+b^3 := by
    rcases ha.eq_or_lt with h | h
    · have hb' : 0 < b := by linarith
      positivity
    · positivity
  obtain ⟨α,hα,hαe⟩ := cubicRoot a (2*(a^3+b^3)) (by positivity)
  obtain ⟨β,hβ,hβe⟩ := cubicRoot b (2*(a^3+b^3)) (by positivity)
  let p := a/α
  let q := b/β
  have hp : 0 ≤ p := div_nonneg ha hα.le
  have hq : 0 ≤ q := div_nonneg hb hβ.le
  have he (u v x : ℝ) (hx : 0 < x) (hs' : 0 < u^3+v^3)
      (heq : x^3+3*u^2*x = 2*(u^3+v^3)) :
      ratio (u/x) = u^3/(u^3+v^3) := by
    unfold ratio
    apply (div_eq_div_iff (by positivity) hs'.ne').mpr
    field_simp [hx.ne']
    linear_combination -u^3 * heq
  have hp' : ratio p = a^3/(a^3+b^3) := he a b α hα hs hαe
  have hq' : ratio q = b^3/(a^3+b^3) := by
    rw [show a^3+b^3=b^3+a^3 by ring]
    exact he b a β hβ (by linarith) (by linarith)
  have hsum : ratio p + ratio q = 1 := by
    rw [hp', hq', ← add_div, div_self hs.ne']
  have hp1 : ratio p ≤ 1 := by
    have : 0 ≤ ratio q := by unfold ratio; positivity
    linarith
  have hp2 : p < 2 := by
    by_contra! h
    have hh : ratio 2 ≤ ratio p := by
      rcases h.eq_or_lt with h | h
      · rw [h]
      · exact (ratio_monotone (by norm_num) h).le
    have h2 : (1 : ℝ) < ratio 2 := by norm_num [ratio]
    exact (not_lt_of_ge hp1) (h2.trans_le hh)
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · change p+q ≤ 2
    by_contra! h
    have hh := ratio_monotone (sub_nonneg.mpr hp2.le) (show 2-p < q by linarith)
    linarith [ratio_two p]
  · intro t ht
    constructor
    · have h : 0 ≤ (t-α)^2*(2*t+α) := by positivity
      nlinarith only [h, hαe]
    · have h : 0 ≤ (t-β)^2*(2*t+β) := by positivity
      nlinarith only [h, hβe]

end FractionalTripartite
