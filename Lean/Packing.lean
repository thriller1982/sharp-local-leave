module
public import SharpDual
public import Separation
import Mathlib.Tactic
open Finset LocalLeave
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

noncomputable def rate (x : E → ℝ) (e : E) : ℝ :=
  (G.tailSum x (G.tail e)^2 + G.tailSum x (G.head e)^2) /
  (G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3)

public def test (S z : V → ℝ) : Prop :=
  (∀ v, 0 ≤ z v) ∧ (((∑ v, S v) ≤ 1 ∧ ∀ v, z v ≤ 1) ∨
      ∃ p q : ℝ, p.HolderConjugate q ∧ 1 ≤ p ∧ p ≤ 7 ∧
        (∑ v, S v ^ p) ≤ 1 ∧ (∑ v, z v ^ q) ≤ 1)

private theorem bill (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (bal : G.Circulation x)
    (s : E → ℝ) (S z : V → ℝ) (hs : ∀ e, 0 ≤ s e)
    (ht : ∀ e, s e ≤ S (G.tail e)) (hh : ∀ e, s e ≤ S (G.head e))
    (hS : ∀ v, 0 ≤ S v) (hz' : test S z) :
    (∑ e, x e * (s e * G.rate x e * (z (G.tail e)+z (G.head e)))) ≤ 2 := by
  obtain ⟨hz,h⟩ := hz'
  rcases h with ⟨h1,h2⟩ | ⟨p,q,hpq,hp,h7,hsp,hzq⟩
  · refine le_trans (G.share x hx bal _ S hS ?_) (by linarith)
    intro e he
    have ha := he.trans_le (G.tailSum_ge hx e)
    have hb := he.trans_le (G.headSum_ge hx e)
    rw [← bal (G.head e)] at hb
    have one (a b y u v : ℝ) (a0 : 0 < a) (b0 : 0 < b) (y0 : 0 ≤ y)
        (hu : u ≤ 1) (hv : v ≤ 1) :
        y*((a^2+b^2)/(a^3+b^3))*(u+v) ≤ y/a+y/b := by
      have h := endpoint_one a b a0.le b0.le
      calc
        _ ≤ y*((a^2+b^2)/(a^3+b^3))*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by
          have : 0 < a^3+b^3 := by positivity
          field_simp
          nlinarith only [mul_le_mul_of_nonneg_left h y0]
    exact (one _ _ _ _ _ ha hb (hs e) (h2 _) (h2 _)).trans
      (add_le_add (div_le_div_of_nonneg_right (ht e) ha.le) (div_le_div_of_nonneg_right (hh e) hb.le))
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
  refine (edge_price hpq hp h7 _ _ _ _ _ ha hb (hs e) (hz _) (hz _)).trans ?_
  unfold u
  exact add_le_add
    (div_le_div_of_nonneg_right (add_le_add_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (hs e) (ht e) hp0.le) hp0.le) _) ha.le)
    (div_le_div_of_nonneg_right (add_le_add_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (hs e) (hh e) hp0.le) hp0.le) _) hb.le)


private noncomputable def box (S : V → ℝ) : Set (E → ℝ) :=
  {r | (∀ e, 0 ≤ r e) ∧ ∀ z, test S z →
    (∑ e, r e * (z (G.tail e)+z (G.head e))) ≤ 3}

private theorem compact_box (S : V → ℝ) (hs : test S 0) : IsCompact (G.box S) := by
  classical
  have closed : IsClosed (G.box S) := by
    unfold box
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e))
      (isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0:E → ℝ)) (b := fun _ => (3:ℝ))).of_isClosed_subset closed
  intro r hr
  refine ⟨hr.1,fun e => ?_⟩
  let z : V → ℝ := fun v => if v = G.tail e then 1 else 0
  have hn (v) : 0 ≤ z v := by unfold z; split <;> norm_num
  have hz : test S z := by
    refine ⟨hn,?_⟩
    rcases hs.2 with ⟨h,_⟩|⟨p,q,hpq,hp,h7,hsp,_⟩
    · exact Or.inl ⟨h,fun v => by unfold z; split <;> norm_num⟩
    · refine Or.inr ⟨p,q,hpq,hp,h7,hsp,?_⟩
      simp [z,Real.zero_rpow hpq.symm.ne_zero]
  have h := (single_le_sum (f := fun i => r i * (z (G.tail i)+z (G.head i)))
    (fun i _ => mul_nonneg (hr.1 i) (add_nonneg (hn _) (hn _))) (mem_univ e)).trans (hr.2 z hz)
  change r e ≤ 3
  rw [show z (G.tail e) = 1 by simp [z]] at h
  nlinarith [mul_nonneg (hr.1 e) (hn (G.head e))]

private theorem convex_box (S : V → ℝ) : Convex ℝ (G.box S) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro e
    exact add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e))
  intro z hz
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (hx.2 z hz) ha,mul_le_mul_of_nonneg_left (hy.2 z hz) hb]

/-- The same packing works against every admissible nonnegative price. -/
public theorem normalized_packing (rev : E ≃ E) (inv : ∀ e, rev (rev e) = e)
    (rt : ∀ e, G.tail (rev e) = G.head e) (rh : ∀ e, G.head (rev e) = G.tail e)
    (flip : ∀ t, ∃ u, ∀ f : E → ℝ, (∑ i, f (rev (G.edge t i))) = ∑ i, f (G.edge u i))
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (bal : G.Circulation b) (bs : ∀ e, b (rev e) = b e)
    (s : E → ℝ) (S : V → ℝ) (hs : ∀ e, 0 ≤ s e)
    (ht : ∀ e, s e ≤ S (G.tail e)) (hh : ∀ e, s e ≤ S (G.head e))
    (hS : ∀ v, 0 ≤ S v) (unit : test S 0)
    (dt : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * (G.localMass (G.credit b) e + s e))
    (dh : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * (G.localMass (G.credit b) e + s e)) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ e, G.edgeLoad w e ≤ b e) ∧
      ∀ z, test S z → (∑ e, (b e - G.edgeLoad w e) * (z (G.tail e)+z (G.head e))) ≤ 3 := by
  have h0 : (0 : E → ℝ) ∈ G.box S := by
    exact ⟨fun _ => le_rfl,fun _ _ => by simp⟩
  suffices ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (fun e => b e - G.edgeLoad w e) ∈ G.box S by
    obtain ⟨w,hw,h1,h2⟩ := this
    exact ⟨w,hw,fun e => sub_nonneg.mp (h1 e),h2⟩
  apply G.packing_of_prices b _ (G.compact_box S unit) (G.convex_box S) h0 (fun _ h => h.1)
  intro f hf
  let avg (g : E → ℝ) (e : E) := (g e + g (rev e))/2
  have swap (g h : E → ℝ) : (∑ e, avg g e * h e) = ∑ e, g e * avg h e := by
    have eq : (∑ e, g (rev e) * h e) = ∑ e, g e * h (rev e) := by
      rw [← Equiv.sum_comp rev (fun e => g e * h (rev e))]
      simp [inv]
    simp only [avg,div_mul_eq_mul_div,← mul_div_assoc,add_mul,mul_add,← sum_div,sum_add_distrib,eq]
  have cs (e) : avg f (rev e) = avg f e := by simp [avg,inv,add_comm]
  have tri (t) : (∑ i, avg f (G.edge t i)) ≤ 0 := by
    obtain ⟨u,hu⟩ := flip t
    simp only [avg,← sum_div,sum_add_distrib,hu f]
    linarith [hf t,hf u]
  obtain ⟨x,hx,hcirc,hmax,h⟩ := G.deficit_dual b hb bal (G.credit b)
    (fun t i => (G.credit_iff b t i 0).mpr (fun j _ => hb _))
    (fun t i j hij => (G.credit_iff b t i _).mp le_rfl j hij) (avg f) tri
  let r (e : E) := 3/2 * x e * s e * G.rate x e
  have nn (e : E) : 0 ≤ G.rate x e := by
    unfold rate
    have := G.tailSum_nonneg hx (G.tail e)
    have := G.tailSum_nonneg hx (G.head e)
    positivity
  have rn (e) : 0 ≤ r e := by
    unfold r
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hx e)) (hs e)) (nn e)
  refine ⟨avg r, ⟨fun e => div_nonneg (add_nonneg (rn _) (rn _)) (by norm_num),?_⟩,?_⟩
  · intro z hz
    rw [swap]
    have H := G.bill x hx hcirc s S z hs ht hh hS hz
    have hE (e) : avg (fun i => z (G.tail i) + z (G.head i)) e =
        z (G.tail e) + z (G.head e) := by simp only [avg,rt,rh]; ring
    simp_rw [hE]
    refine le_trans ?_ (show 3/2 * (∑ e, x e * (s e * G.rate x e *
      (z (G.tail e)+z (G.head e)))) ≤ 3 by linarith)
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
    have act := G.active_pair rev rt rh (avg f) x cs hx hcirc hmax e he
    have key : G.tailSum x (G.tail e)^2 + G.tailSum x (G.head e)^2 ≤
        G.rate x e * (2*avg f e) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left act (nn e))
      exact (div_mul_cancel₀ _ (by positivity)).symm
    unfold r
    rw [show 2*(avg f e*(3/2*x e*s e*G.rate x e)) =
      x e*(3/2*s e*(G.rate x e*(2*avg f e))) by ring]
    apply mul_le_mul_of_nonneg_left _ he.le
    linarith only [mul_le_mul_of_nonneg_right (dt e) (sq_nonneg (G.tailSum x (G.tail e))),
      mul_le_mul_of_nonneg_right (dh e) (sq_nonneg (G.tailSum x (G.head e))),
      mul_le_mul_of_nonneg_left key (hs e)]
private theorem recover {p q : ℝ} (hpq : p.HolderConjugate q) (hp : 1 ≤ p)
    (A : V → ℝ) (hn : ∀ v, 0 ≤ A v)
    (h : ∀ z : V → ℝ, (∀ v, 0 ≤ z v) → (∑ v, z v ^ q) ≤ 1 → (∑ v, A v * z v) ≤ 1) :
    (∑ v, A v ^ p) ≤ 1 := by
  let N := ∑ v, A v ^ p
  change N ≤ 1
  by_contra! hn'
  have hN : 0 < N := by linarith
  let D := N ^ (1/q)
  have hD : 0 < D := by unfold D; positivity
  have hq := hpq.symm.pos
  have dq : D ^ q = N := by
    unfold D
    rw [← Real.rpow_mul hN.le, one_div, inv_mul_cancel₀ hq.ne',Real.rpow_one]
  let z (v : V) := A v ^ (p-1) / D
  have zq (v : V) : z v ^ q = A v ^ p / N := by
    unfold z
    rw [Real.div_rpow (Real.rpow_nonneg (hn v) _) hD.le,← Real.rpow_mul (hn v),
      show (p-1)*q = p by linarith [hpq.mul_eq_add],dq]
  have hz := h z (fun i => div_nonneg (Real.rpow_nonneg (hn i) _) hD.le) (by
    simp_rw [zq,← Finset.sum_div]
    exact (div_self hN.ne').le)
  have az (v : V) : A v * z v = A v ^ p / D := by
    unfold z
    rw [← mul_div_assoc, mul_comm (A v),← Real.rpow_add_one' (hn v) (by linarith),sub_add_cancel]
  simp_rw [az,← Finset.sum_div] at hz
  have le : N ≤ D := (div_le_one hD).mp hz
  have hq1 : 1 < q := by nlinarith [hpq.mul_eq_add]
  exact (Real.rpow_lt_rpow_of_exponent_lt hn' (show 1 / q < 1 by
    rw [div_lt_one hq]; exact hq1)).not_ge (by rw [Real.rpow_one]; exact le)
/-- Vertex residuals count half the incident directed mass. -/
@[expose] public noncomputable def residual (b : E → ℝ) (w : T → ℝ) (v : V) : ℝ :=
  (G.tailSum (fun e => b e - G.edgeLoad w e) v +
   G.headSum (fun e => b e - G.edgeLoad w e) v) / 2

public theorem unit_norm_bound (rev : E ≃ E) (inv : ∀ e, rev (rev e) = e)
    (rt : ∀ e, G.tail (rev e) = G.head e) (rh : ∀ e, G.head (rev e) = G.tail e)
    (flip : ∀ t, ∃ u, ∀ f : E → ℝ, (∑ i, f (rev (G.edge t i))) = ∑ i, f (G.edge u i))
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (bal : G.Circulation b) (bs : ∀ e, b (rev e) = b e)
    (s : E → ℝ) (S : V → ℝ) (hs : ∀ e, 0 ≤ s e)
    (ht : ∀ e, s e ≤ S (G.tail e)) (hh : ∀ e, s e ≤ S (G.head e))
    (hS : ∀ v, 0 ≤ S v) (p : ℝ) (hp : 1 ≤ p) (h7 : p ≤ 7)
    (hsp : (∑ v, S v ^ p) ≤ 1)
    (dt : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * (G.localMass (G.credit b) e + s e))
    (dh : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * (G.localMass (G.credit b) e + s e)) :

    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ e, G.edgeLoad w e ≤ b e) ∧
      (∑ v, (G.residual b w v / (3/2)) ^ p) ≤ 1 := by
  have hpq : p = 1 ∨ ∃ q : ℝ, p.HolderConjugate q := by
    rcases hp.eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr ⟨_, Real.HolderConjugate.conjExponent h⟩
  have hzero : test S 0 := by
    refine ⟨fun _ => le_rfl,?_⟩
    rcases hpq with h|⟨q,h⟩
    · exact Or.inl ⟨by simpa [h] using hsp,fun _ => zero_le_one⟩
    · exact Or.inr ⟨p,q,h,hp,h7,hsp,by simp [Real.zero_rpow h.symm.ne_zero]⟩
  obtain ⟨w,hw,cap,H⟩ := G.normalized_packing rev inv rt rh flip b hb bal bs s S hs ht hh hS hzero dt dh
  refine ⟨w,hw,cap,?_⟩
  let r (e) := b e - G.edgeLoad w e
  let A (v) := G.residual b w v / (3/2)
  have nn (v) : 0 ≤ A v := by
    have h1 := G.tailSum_nonneg (x := r) (fun i => sub_nonneg.mpr (cap i)) v
    have h2 : 0 ≤ G.headSum r v := by
      unfold headSum
      exact sum_nonneg fun i _ => by split; exact sub_nonneg.mpr (cap i); exact le_rfl
    change 0 ≤ (G.tailSum r v + G.headSum r v)/2/(3/2)
    positivity
  have bound (z : V → ℝ) (hz : test S z) : (∑ v, A v * z v) ≤ 1 := by
    have h := H z hz
    have eq : 3 * ∑ v, A v * z v = ∑ e, r e * (z (G.tail e) + z (G.head e)) := by
      simp only [mul_add,sum_add_distrib,← G.sum_tail r z,← G.sum_head r z]
      rw [Finset.mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      change 3 * ((G.tailSum r v + G.headSum r v)/2/(3/2) * z v) = _
      ring
    change (∑ e, r e * (z (G.tail e) + z (G.head e))) ≤ 3 at h
    linarith
  rcases hpq with h|⟨q,h⟩
  · have H1 := bound (fun _ => 1) ⟨fun _ => zero_le_one,Or.inl
      ⟨by simpa [h] using hsp,fun _ => le_rfl⟩⟩
    simpa [h,A] using H1
  · exact recover h hp A nn (fun z hn hq => bound z ⟨hn,Or.inr ⟨p,q,h,hp,h7,hsp,hq⟩⟩)
public theorem fractional_packing (rev : E ≃ E) (inv : ∀ e, rev (rev e) = e)
    (rt : ∀ e, G.tail (rev e) = G.head e) (rh : ∀ e, G.head (rev e) = G.tail e)
    (flip : ∀ t, ∃ u, ∀ f : E → ℝ, (∑ i, f (rev (G.edge t i))) = ∑ i, f (G.edge u i))
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (bal : G.Circulation b) (bs : ∀ e, b (rev e) = b e)
    (s : E → ℝ) (S : V → ℝ) (hs : ∀ e, 0 ≤ s e)
    (ht : ∀ e, s e ≤ S (G.tail e)) (hh : ∀ e, s e ≤ S (G.head e))
    (hS : ∀ v, 0 ≤ S v) (p : ℝ) (hp : 1 ≤ p) (h7 : p ≤ 7)

    (dt : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * (G.localMass (G.credit b) e + s e))
    (dh : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * (G.localMass (G.credit b) e + s e)) :


    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ e, G.edgeLoad w e ≤ b e) ∧
      (∑ v, (G.residual b w v / (3/2)) ^ p) ≤ ∑ v, S v ^ p := by
  let B := ∑ v, S v ^ p
  have hp0 : 0 < p := by linarith
  have bn : 0 ≤ B := sum_nonneg fun v _ => Real.rpow_nonneg (hS v) p
  rcases bn.eq_or_lt with h0|hpos
  · have zero (v : V) : S v = 0 := by
      have h : S v ^ p ≤ B := single_le_sum (f := fun i => S i ^ p)
        (fun i _ => Real.rpow_nonneg (hS i) p) (mem_univ v)
      by_contra hn
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hS v) (Ne.symm hn)) p).not_ge (h.trans h0.ge)
    obtain ⟨w,hw,eq⟩ := G.exact_packing b hb bal
      (fun e => by linarith [dt e,ht e,zero (G.tail e)])
      (fun e => by linarith [dh e,hh e,zero (G.head e)])
    refine ⟨w,hw,fun e => (eq e).le,?_⟩
    change _ ≤ B
    simpa [residual,eq,tailSum,headSum,Real.zero_rpow hp0.ne'] using bn
  let M := B ^ (1/p)
  have hm : 0 < M := by unfold M; positivity
  have mp : M ^ p = B := by
    unfold M
    rw [← Real.rpow_mul bn,one_div,inv_mul_cancel₀ hp0.ne',Real.rpow_one]
  let b' (e : E) := b e / M
  have bt (v : V) : G.tailSum b' v = G.tailSum b v / M := by
    simp [tailSum,b',sum_div,ite_div]
  have bh (v : V) : G.headSum b' v = G.headSum b v / M := by
    simp [headSum,b',sum_div,ite_div]
  have mass (e : E) : G.localMass (G.credit b') e = G.localMass (G.credit b) e / M := by
    have cr (t : T) (i : Fin 3) : G.credit b' t i = G.credit b t i / M := by
      unfold credit b'
      simp only [min_def,div_le_div_iff_of_pos_right hm,ite_div]
    simp [localMass,cr,sum_div,ite_div]
  have step (v : V) (e : E) (h : 2 * G.tailSum b v ≤ 3 * (G.localMass (G.credit b) e + s e)) :
      2 * G.tailSum b' v ≤ 3 * (G.localMass (G.credit b') e + s e / M) := by
    rw [bt,mass,← add_div,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hm.le
  have norm : (∑ v, (S v/M)^p) ≤ 1 := by
    simp_rw [fun v => Real.div_rpow (hS v) hm.le,← sum_div,mp]
    exact (div_self hpos.ne').le
  obtain ⟨w,hw,cap,H⟩ := G.unit_norm_bound rev inv rt rh flip b'
    (fun e => div_nonneg (hb e) hm.le) (fun v => by rw [bt,bh,bal v])
    (fun e => by simp [b',bs]) (fun e => s e/M) (fun v => S v/M)
    (fun e => div_nonneg (hs e) hm.le)
    (fun e => div_le_div_of_nonneg_right (ht e) hm.le)
    (fun e => div_le_div_of_nonneg_right (hh e) hm.le)
    (fun v => div_nonneg (hS v) hm.le) p hp h7 norm
    (fun e => step _ _ (dt e)) (fun e => step _ _ (dh e))
  let W (t : T) := w t * M
  have load (e) : G.edgeLoad W e = G.edgeLoad w e * M := by
    simp [edgeLoad,W,sum_mul,ite_mul]
  refine ⟨W,fun t => mul_nonneg (hw t) hm.le,fun e => by
    rw [load]; exact (le_div_iff₀ hm).mp (cap e),?_⟩
  have rr (e) : b e - G.edgeLoad W e = (b' e - G.edgeLoad w e)*M := by
    rw [load,sub_mul,show b' e*M=b e from div_mul_cancel₀ _ hm.ne']
  have eq (v) : G.residual b W v / (3/2) = G.residual b' w v / (3/2) * M := by
    have h (P : Prop) [Decidable P] (a : ℝ) : (if P then a*M else 0) = (if P then a else 0)*M := by split <;> simp
    simp only [residual,tailSum,headSum,rr,h,← sum_mul]
    ring
  have nn (v) : 0 ≤ G.residual b' w v / (3/2) := by
    have h1 := G.tailSum_nonneg (x := fun e => b' e - G.edgeLoad w e) (fun e => sub_nonneg.mpr (cap e)) v
    have h2 : 0 ≤ G.headSum (fun e => b' e - G.edgeLoad w e) v := by
      unfold headSum
      exact sum_nonneg fun i _ => by split; exact sub_nonneg.mpr (cap i); exact le_rfl
    unfold residual
    positivity
  have eqp (v : V) : (G.residual b W v / (3/2)) ^ p = (G.residual b' w v / (3/2)) ^ p * B := by
    rw [eq,Real.mul_rpow (nn v) hm.le,mp]
  simp_rw [eqp,← sum_mul]
  exact (mul_le_mul_of_nonneg_right H bn).trans (one_mul B).le

end FractionalTripartite.DirectedTriangles
