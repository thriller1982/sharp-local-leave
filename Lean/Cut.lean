module
public import Obstruction
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Finset
namespace LocalLeave

private theorem moment {n : ℕ} (hn : 0 < (n : ℝ)) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t)
    (h : n*t ≤ ∑ i, r i) : n*t^p ≤ ∑ i, (r i)^p := by
  have H := (convexOn_rpow hp).map_sum_le (t := univ) (w := fun _ : Fin n => (n:ℝ)⁻¹)
    (p := r) (fun _ _ => by positivity) (by simp [hn.ne']) (fun i _ => hr i)
  simp only [smul_eq_mul, ← mul_sum] at H
  have h1 : t ≤ (n:ℝ)⁻¹ * ∑ i, r i := (le_inv_mul_iff₀ hn).mpr h
  exact (le_inv_mul_iff₀ hn).mp ((Real.rpow_le_rpow ht h1 (by linarith)).trans H)

private theorem sizes (x : ℚ) (hx : 1 < (x:ℝ)) (hx' : (x:ℝ) < 3/2) (k : ℕ) :
    ∃ a b : ℕ, k ≤ a ∧ Even b ∧ 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      (x:ℝ)*a = b := by
  let m := 2*(k+1)
  let a := x.den*m
  let b := x.num.natAbs*m
  have ha : 0 < (a:ℝ) := by have := x.den_pos; unfold a m; positivity
  have rat : (x:ℝ) = (b:ℝ)/a := by
    have hn : 0 ≤ x.num := Rat.num_nonneg.mpr (by exact_mod_cast (show 0 ≤ (x:ℝ) by linarith))
    unfold b a
    rw [Nat.cast_mul _ m,Nat.cast_mul x.den m,mul_div_mul_right _ _ (by unfold m; positivity : (m:ℝ) ≠ 0)]
    rw [Rat.cast_def, ← Int.cast_natCast x.num.natAbs, Int.natCast_natAbs, abs_of_nonneg hn]
  have eq : (x:ℝ)*a = b := (eq_div_iff ha.ne').mp rat
  have h1 : (a:ℝ) < b := by nlinarith
  have hb : 0 < (b:ℝ) := ha.trans h1
  refine ⟨a,b,by have := Nat.le_mul_of_pos_left m x.den_pos; exact (show k ≤ m by unfold m; omega).trans this,by unfold b m; exact ⟨x.num.natAbs*(k+1),by ring⟩,ha,h1,by nlinarith,eq⟩

/-- The cross-edge residuals alone force a strict violation. Cross capacities
are 1/a. Each internal edge can consume at most twice its capacity across
the cut, so a valid packing satisfies the stated total-load bound. -/
private theorem scaled_cut (p : ℝ) (hp : 7 < p) (k : ℕ) :
    ∃ a b : ℕ, k ≤ a ∧ Even b ∧ 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      ∀ L : Fin a → Fin b → ℝ, (∀ i j, L i j ≤ 1/(a:ℝ)) →
        (∑ i, ∑ j, L i j) ≤ (b:ℝ)*(b/a-1) →
        ((a:ℝ)+b)*((3/2)*(1-(b:ℝ)/a/3))^p <
        (∑ i, (∑ j, (1/(a:ℝ) - L i j))^p) +
        ∑ j, (∑ i, (1/(a:ℝ) - L i j))^p := by
  obtain ⟨x,hx,hx',gap⟩ := mean_obstruction p hp
  obtain ⟨a,b,hk,ev,ha,h1,h2',eq⟩ := sizes x hx hx' k
  have rat := (eq_div_iff ha.ne').mpr eq
  have hb : 0 < (b:ℝ) := ha.trans h1
  refine ⟨a,b,hk,ev,ha,h1,h2',?_⟩
  intro L cap cost
  rw [← rat] at cost ⊢
  let R (i : Fin a) (j : Fin b) := 1/(a:ℝ) - L i j
  have r0 (i j) : 0 ≤ R i j := sub_nonneg.mpr (cap i j)
  have tot : (b:ℝ)*(2-x) ≤ ∑ i, ∑ j, R i j := by
    simp only [R,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show (a:ℝ)*(b*(1/(a:ℝ))) = b by field_simp]
    linarith
  have h2 : 0 ≤ 2-(x:ℝ) := by linarith
  have m1 := moment ha (fun i => ∑ j, R i j) (fun i => sum_nonneg fun j _ => r0 i j)
    (show 1 ≤ p by linarith) (mul_nonneg (show 0 ≤ (x:ℝ) by linarith) h2)
    (by rw [← mul_assoc,mul_comm (a:ℝ),eq]; exact tot)
  have m2 := moment hb (fun j => ∑ i, R i j) (fun j => sum_nonneg fun i _ => r0 i j)
    (show 1 ≤ p by linarith) h2 (by rw [sum_comm]; exact tot)
  refine lt_of_lt_of_le ?_ (add_le_add m1 m2)
  have h := mul_lt_mul_of_pos_left gap ha
  rw [← mul_assoc,mul_add (a:ℝ) 1, mul_one, mul_comm (a:ℝ) (x:ℝ),eq] at h
  nlinarith only [h,congrArg (fun t : ℝ => t * (2-(x:ℝ))^p) eq]

/-- The cross-edge residuals alone force a strict violation. Cross capacities
are 1/a. Each internal edge can consume at most twice its capacity across
the cut, so a valid packing satisfies the stated total-load bound. -/
public theorem finite_cut (p : ℝ) (hp : 7 < p) :
    ∃ a b : ℕ, 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      ∀ L : Fin a → Fin b → ℝ, (∀ i j, L i j ≤ 1/(a:ℝ)) →
        (∑ i, ∑ j, L i j) ≤ (b:ℝ)*(b/a-1) →
        ((a:ℝ)+b)*((3/2)*(1-(b:ℝ)/a/3))^p <
        (∑ i, (∑ j, (1/(a:ℝ) - L i j))^p) +
        ∑ j, (∑ i, (1/(a:ℝ) - L i j))^p := by
  obtain ⟨a,b,_,_,ha,hb,hc,H⟩ := scaled_cut p hp 0
  exact ⟨a,b,ha,hb,hc,H⟩

/-- Two-block model with independent left side and all triangles of type ABB.
The value w i j k is the triangle weight at i and the unordered pair {j,k}.
The bound even holds without requiring symmetry, so it applies to every
symmetric packing. The right-hand residual ignores all unused internal mass. -/
public theorem block_obstruction (p : ℝ) (hp : 7 < p) :
    ∃ a b : ℕ, 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ 1/(a:ℝ) ∧ ((b:ℝ)-1)*d = (b:ℝ)/a-1 ∧
      ∀ w : Fin a → Fin b → Fin b → ℝ,
      (∀ i j, ∑ k, w i j k ≤ 1/(a:ℝ)) →
      (∀ j k, ∑ i, w i j k ≤ if j=k then 0 else d) →
        ((a:ℝ)+b)*((3/2)*(1-(b:ℝ)/a/3))^p <
        (∑ i, (∑ j, (1/(a:ℝ) - ∑ k, w i j k))^p) +
        ∑ j, (∑ i, (1/(a:ℝ) - ∑ k, w i j k))^p := by
  obtain ⟨a,b,ha,hb,hx,hcut⟩ := finite_cut p hp
  have ha1 : 1 ≤ (a:ℝ) := by
    have h : 0 < a := by exact_mod_cast ha
    exact_mod_cast h
  have hb1 : 0 < (b:ℝ)-1 := by linarith
  let d := ((b:ℝ)/a-1)/(b-1:ℝ)
  have hd : 0 < d := div_pos (sub_pos.mpr ((one_lt_div ha).mpr hb)) hb1
  have hde : ((b:ℝ)-1)*d = (b:ℝ)/a-1 := by unfold d; field_simp
  have hle : d ≤ 1/(a:ℝ) := by
    unfold d
    rw [div_le_iff₀ hb1]
    field_simp
    linarith
  refine ⟨a,b,ha,hb,hx,d,hd,hle,hde,?_⟩
  intro w cap internal
  apply hcut (fun i j => ∑ k, w i j k) cap
  rw [sum_comm]
  have hrow (j : Fin b) : (∑ i, ∑ k, w i j k) ≤ (b:ℝ)/a-1 := by
    rw [sum_comm]
    refine (sum_le_sum (fun k _ => internal j k)).trans ?_
    have eq (k : Fin b) : (if j=k then 0 else d) = d - (if j=k then d else 0) := by
      split <;> simp
    simp_rw [eq,sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
    linarith
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ => hrow j)

/-- The cross and internal completion credits and the two degrees in the
weighted block construction give a uniform deficit. -/
public theorem block_deficit (a b d : ℝ) (ha : 0 < a)
    (h : b < 3/2*a) (hd : d ≤ 1/a) (eq : (b-1)*d = b/a-1) :
    let D := max (b*(1/a)) (a*(1/a)+(b-1)*d)
    let cross := max 0 (2/3*D-(b-1)*min d (1/a))
    let inside := max 0 (2/3*D-a*(1/a))
    cross = 1-b/a/3 ∧ inside = 0 := by
  have hx : b/a < 3/2 := (div_lt_iff₀ ha).mpr h
  have h1 : a*(1/a) = 1 := by field_simp
  have h2 : b*(1/a) = b/a := by ring
  dsimp only
  rw [min_eq_left hd, h1,h2,eq,show 1+(b/a-1)=b/a by ring,max_self]
  constructor
  · rw [max_eq_right (by linarith : 0 ≤ 2/3*(b/a)-(b/a-1))]
    ring
  · exact max_eq_left (by linarith)


/-- A simple regular bipartite graph, encoded by its zero-one matrix.
Each shift pairs (colour, i) with (!colour, shift - i). -/
private theorem regular {b d : ℕ} (hb : 0 < b) (even : Even b) (hd : 2*d ≤ b) :
    ∃ A : Fin b → Fin b → ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = d) := by
  obtain ⟨m, rfl⟩ := even
  have : NeZero m := ⟨by omega⟩
  let e : Fin (m+m) ≃ Bool × Fin m := Fintype.equivOfCardEq (by simp; omega)
  let shift : Fin d → Fin m := Fin.castLE (by omega)
  let N (i : Fin (m+m)) := univ.image (fun k => e.symm (!(e i).1, shift k - (e i).2))
  have adj (i j) : j ∈ N i ↔ (e j).1 = (!(e i).1) ∧ ∃ k, shift k = (e j).2 + (e i).2 := by
    simp only [N,mem_image,mem_univ,true_and,Equiv.symm_apply_eq,Prod.ext_iff,sub_eq_iff_eq_add]
    constructor
    · rintro ⟨k,h,hk⟩
      exact ⟨h.symm,k,hk⟩
    · rintro ⟨h,k,hk⟩
      exact ⟨k,h.symm,hk⟩
  refine ⟨fun i j => if j ∈ N i then 1 else 0,fun i j => by dsimp; split <;> simp,?_,?_,?_⟩
  · intro i
    simp [adj]
  · intro i j
    have h : j ∈ N i ↔ i ∈ N j := by
      rw [adj,adj,add_comm (e j).2]
      cases (e i).1 <;> cases (e j).1 <;> simp
    simp only [h]
  · intro i
    have inj : Function.Injective (fun k => e.symm (!(e i).1, shift k - (e i).2)) := by
      intro k l h
      have he : shift k = shift l := sub_left_inj.mp (congrArg Prod.snd (e.symm.injective h))
      exact Fin.ext (congrArg (fun z : Fin m => z.val) he)
    have h : (N i).card = d := by unfold N; rw [ Finset.card_image_of_injective _ inj]; simp
    simp [h]

/-- Arbitrarily large unit-capacity counterexamples. A records the internal
edges. The cross loads of triangles i,j,k are summed over k. -/
public theorem unit_obstruction (p : ℝ) (hp : 7 < p) (k : ℕ) :
    ∃ a b : ℕ, k ≤ a ∧ 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      ∃ A : Fin b → Fin b → ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = (b:ℝ)-a) ∧
      (∀ j, max 0 (2/3*(b:ℝ) - ∑ l, A j l) = a - (b:ℝ)/3) ∧
      max 0 (2/3*(b:ℝ) - a) = 0 ∧
      ∀ w : Fin a → Fin b → Fin b → ℝ,
      (∀ i j, ∑ l, w i j l ≤ 1) → (∀ j l, ∑ i, w i j l ≤ A j l) →
        ((a:ℝ)+b)*((3/2)*(a-(b:ℝ)/3))^p <
        (∑ i, (∑ j, (1 - ∑ l, w i j l))^p) +
        ∑ j, (∑ i, (1 - ∑ l, w i j l))^p := by
  obtain ⟨a,b,hk,ev,ha,hb,hc,H⟩ := scaled_cut p hp k
  have ab : a < b := by exact_mod_cast hb
  have ba : 2*b < 3*a := by exact_mod_cast (show 2*(b:ℝ)<3*a by linarith)
  obtain ⟨A,bit,diag,sym,deg⟩ := regular (b := b) (d := b-a) (by omega) ev (by omega)
  simp only [Nat.cast_sub ab.le] at deg
  refine ⟨a,b,hk,ha,hb,hc,A,bit,diag,sym,deg,fun j => ?_,max_eq_left (by linarith),?_⟩
  · rw [deg,max_eq_right (by linarith : 0 ≤ 2/3*(b:ℝ)-(b-a))]
    ring
  intro w cap pairs
  let L (i j) := ∑ l, w i j l
  have tot : (∑ i, ∑ j, L i j) ≤ (b:ℝ)*(b-a) := by
    rw [sum_comm]
    have row (j) : ∑ i, L i j ≤ (b:ℝ)-a := by
      unfold L
      rw [sum_comm,← deg j]
      exact sum_le_sum fun l _ => pairs j l
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ => row j)
  have bound := H (fun i j => L i j/a)
    (fun i j => div_le_div_of_nonneg_right (cap i j) ha.le) (by
      simp only [← sum_div]
      exact (div_le_div_of_nonneg_right tot ha.le).trans_eq (by field_simp))
  have scale : 1-(b:ℝ)/a/3 = (a-(b:ℝ)/3)/a := by field_simp
  rw [scale,← mul_div_assoc] at bound
  simp only [← sub_div,← sum_div] at bound
  have row0 (i) : 0 ≤ ∑ j, (1-L i j) := sum_nonneg fun j _ => sub_nonneg.mpr (cap i j)
  have col0 (j) : 0 ≤ ∑ i, (1-L i j) := sum_nonneg fun i _ => sub_nonneg.mpr (cap i j)
  simp_rw [Real.div_rpow (by linarith : 0 ≤ 3/2*((a:ℝ)-b/3)) ha.le,
    fun i => Real.div_rpow (row0 i) ha.le,fun j => Real.div_rpow (col0 j) ha.le,
    ← sum_div,← add_div,← mul_div_assoc] at bound
  exact (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos ha p)).mp bound


/-- The optimum forced by the left mean in the maximum-degree problem.
Every smaller constant fails on arbitrarily large unit examples. -/
public theorem maximum_obstruction (C : ℝ) (hC : C < 12-6*Real.sqrt 3) (k : ℕ) :
    ∃ a b : ℕ, k ≤ a ∧ 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 3/2*a ∧
      ∃ A : Fin b → Fin b → ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = (b:ℝ)-a) ∧
      (∀ j, max 0 (2/3*(b:ℝ) - ∑ l, A j l) = a - (b:ℝ)/3) ∧
      max 0 (2/3*(b:ℝ) - a) = 0 ∧
      ∀ w : Fin a → Fin b → Fin b → ℝ,
      (∀ j l, ∑ i, w i j l ≤ A j l) →
        ∃ i, C*(a-(b:ℝ)/3) < ∑ j, (1 - ∑ l, w i j l) := by
  let x₀ := 3-Real.sqrt 3
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have nn := Real.sqrt_nonneg 3
  have lo : 1 < x₀ := by unfold x₀; nlinarith
  have hi : x₀ < 3/2 := by unfold x₀; nlinarith
  have h : C*(1-x₀/3) < x₀*(2-x₀) := by
    refine (mul_lt_mul_of_pos_right hC (by linarith : 0 < 1-x₀/3)).trans_eq ?_
    unfold x₀
    nlinarith
  have op : IsOpen {x : ℝ | C*(1-x/3) < x*(2-x)} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp op x₀ h
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (lt_min hi (show x₀ < x₀+ε by linarith))
  have ok : C*(1-(x:ℝ)/3) < (x:ℝ)*(2-x) := hε (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hx)]
    linarith [(lt_min_iff.mp hx').2])
  obtain ⟨a,b,hk,ev,ha,hb,hc,eq⟩ := sizes x (lo.trans hx) (lt_min_iff.mp hx').1 k
  have ab : a < b := by exact_mod_cast hb
  have ba : 2*b < 3*a := by exact_mod_cast (show 2*(b:ℝ)<3*a by linarith)
  obtain ⟨A,bit,diag,sym,deg⟩ := regular (b := b) (d := b-a) (by omega) ev (by omega)
  simp only [Nat.cast_sub ab.le] at deg
  refine ⟨a,b,hk,ha,hb,hc,A,bit,diag,sym,deg,fun j => ?_,max_eq_left (by linarith),?_⟩
  · rw [deg,max_eq_right (by linarith : 0 ≤ 2/3*(b:ℝ)-(b-a))]
    ring
  intro w pairs
  let L (i j) := ∑ l, w i j l
  have tot : (∑ i, ∑ j, L i j) ≤ (b:ℝ)*(b-a) := by
    rw [sum_comm]
    have row (j) : ∑ i, L i j ≤ (b:ℝ)-a := by
      unfold L
      rw [sum_comm,← deg j]
      exact sum_le_sum fun l _ => pairs j l
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ => row j)
  by_contra! no
  have up := sum_le_sum (s := univ) (fun i _ => no i)
  change (∑ i, ∑ j, (1-L i j)) ≤ ∑ _i : Fin a, C*(a-(b:ℝ)/3) at up
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at up
  have gap : C*((a:ℝ)-b/3) < (b:ℝ)*(2-x) := by
    rw [← eq]
    nlinarith only [mul_lt_mul_of_pos_right ok ha]
  have hgap := mul_lt_mul_of_pos_left gap ha
  nlinarith only [up,tot,hgap,congrArg (fun z : ℝ => (b:ℝ)*z) eq]

end LocalLeave
