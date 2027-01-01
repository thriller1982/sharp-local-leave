module
public import Cut
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Finset
namespace LocalLeave.Complete

/- Four classes, each a copy of Q. The indices i,x,y,j,z encode the
unordered pair x,y in class i and apex z in a different class j.
Symmetry in x,y allows us to count both orientations at the apex. -/
public abbrev Array4 (Q : Type) := Fin 4 → Q → Q → Fin 4 → Q → ℝ
variable {Q : Type} [Fintype Q] [DecidableEq Q]
noncomputable section
@[expose] public def inside (w : Array4 Q) (i : Fin 4) (x y : Q) := ∑ j, ∑ z, w i x y j z
@[expose] public def side (w : Array4 Q) (i : Fin 4) (x : Q) (j : Fin 4) (z : Q) := ∑ y, w i x y j z
@[expose] public def apex (w : Array4 Q) (j : Fin 4) (z : Q) := ∑ i, ∑ x, side w i x j z
@[expose] public def leave (w : Array4 Q) (i : Fin 4) (x : Q) :=
  4*(Fintype.card Q:ℝ)-1 - (2 * (∑ y, inside w i x y) + apex w i x)

@[expose] public def Feasible (w : Array4 Q) : Prop :=
  (∀ i x y j z, 0 ≤ w i x y j z) ∧
  (∀ i x y j z, w i x y j z = w i y x j z) ∧
  (∀ i x y z, w i x y i z = 0) ∧
  (∀ i x y, inside w i x y ≤ if x = y then 0 else 1) ∧
  (∀ i x j z, side w i x j z + side w j z i x ≤ 1)

private theorem count [Nonempty Q] (x : Q) :
    (∑ y : Q, if x = y then (0:ℝ) else 1) = (Fintype.card Q:ℝ)-1 := by
  have eq (y : Q) : (if x = y then (0:ℝ) else 1) = 1 - (if x = y then 1 else 0) := by split <;> simp
  simp [eq,sum_sub_distrib]

public theorem lower [Nonempty Q] (w : Array4 Q) (hw : Feasible w) :
    (4:ℝ)*Fintype.card Q*(Fintype.card Q+2:ℝ) ≤ ∑ i, ∑ x, leave w i x := by
  have bound (i x) : (∑ y, inside w i x y) ≤ (Fintype.card Q:ℝ)-1 :=
    (sum_le_sum (fun y _ => hw.2.2.2.1 i x y)).trans_eq (count x)
  have cost : (∑ i, ∑ x, ∑ y, inside w i x y) ≤ 4*(Fintype.card Q:ℝ)*(Fintype.card Q-1:ℝ) := by
    have h := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun x _ => bound i x))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using h
  have eq : (∑ j, ∑ z, apex w j z) = ∑ i, ∑ x, ∑ y, inside w i x y := by
    unfold apex side inside
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
  simp only [leave,sum_sub_distrib,sum_add_distrib,← mul_sum,eq,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [cost]


/-- In every finite p-norm the same uniform leave is minimal. -/
public theorem moment_lower [Nonempty Q] (w : Array4 Q) (hw : Feasible w)
    (p : ℝ) (hp : 1 ≤ p) :
    4*(Fintype.card Q:ℝ)*((Fintype.card Q:ℝ)+2)^p ≤ ∑ i, ∑ x, |leave w i x|^p := by
  let n := 4*(Fintype.card Q:ℝ)
  have hn : 0 < n := by unfold n; positivity
  let r (a : Fin 4 × Q) := |leave w a.1 a.2|
  have h : n*((Fintype.card Q:ℝ)+2) ≤ ∑ a, r a := by
    rw [Fintype.sum_prod_type]
    exact (lower w hw).trans (sum_le_sum fun i _ => sum_le_sum fun x _ => le_abs_self _)
  have j := (convexOn_rpow hp).map_sum_le (t := univ) (w := fun _ : Fin 4 × Q => n⁻¹)
    (p := r) (fun _ _ => by positivity) (by
      rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_inv_cancel₀ hn.ne') (fun a _ => abs_nonneg _)
  simp only [smul_eq_mul,← mul_sum] at j
  have m := (le_inv_mul_iff₀ hn).mp
    ((Real.rpow_le_rpow (by positivity) ((le_inv_mul_iff₀ hn).mpr h) (by linarith : 0 ≤ p)).trans j)
  rw [Fintype.sum_prod_type] at m
  exact m

variable [AddCommGroup Q]
private def choice4 (i : Fin 4) (x y : Q) (j : Fin 4) (z : Q) : ℝ :=
  if j = i+1 then if x = y then 0 else if z = -(x+y) then 1 else 0 else 0

private theorem row (i : Fin 4) (x : Q) (j : Fin 4) (z : Q) :
    side choice4 i x j z = if j = i+1 then (if x+x = -z then 0 else 1) else 0 := by
  by_cases h : j = i+1
  · have eq (y : Q) : choice4 i x y j z =
        if -z-x = y then (if x+x = -z then 0 else 1) else 0 := by
      have a : z = -(x+y) ↔ -z-x = y := by rw [sub_eq_iff_eq_add,add_comm y,neg_eq_iff_eq_neg]
      by_cases b : -z-x = y
      · have c : x = y ↔ x+x = -z := by rw [← b,eq_sub_iff_add_eq]
        simp only [choice4,h,a,b,c,ite_true]
      · simp only [choice4,h,a,b,ite_false,ite_self]
    unfold side
    simp_rw [eq]
    simp [h]
  · simp [side,choice4,h]

private theorem realization (double : ∀ x : Q, x+x = -x) :
    Feasible (choice4 (Q := Q)) ∧
    (∀ i (x y : Q) j z, choice4 i x y j z = 0 ∨ choice4 i x y j z = 1) ∧
    (∀ i (x : Q), leave choice4 i x = (Fintype.card Q:ℝ)+2) := by
  have inner (i : Fin 4) (x y : Q) :
      inside choice4 i x y = if x=y then 0 else 1 := by
    by_cases h : x=y <;> simp [inside,choice4,h]
  refine ⟨⟨?_,?_,?_,fun i x y => (inner i x y).le,?_⟩,?_,?_⟩
  · intros; unfold choice4; split_ifs <;> norm_num
  · intro i x y j z
    simp only [choice4,eq_comm (a := x) (b := y),add_comm x y]
  · intro i x y z
    have h : i ≠ i+1 := by revert i; decide
    simp [choice4,h]
  · intro i x j z
    have h : ¬(j=i+1 ∧ i=j+1) := by revert i j; decide
    rw [row,row]
    split_ifs <;> norm_num1
    tauto
  · intros; unfold choice4; split_ifs <;> simp
  intro i x
  have ae : apex choice4 i x = (Fintype.card Q:ℝ)-1 := by
    have ee (j : Fin 4) (y : Q) : side choice4 j y i x =
        if i-1 = j then (if x=y then 0 else 1) else 0 := by
      simp only [row,double,neg_inj,eq_comm (a := y) (b := x),sub_eq_iff_eq_add]
    simp [apex,ee,count]
  rw [leave,ae]
  simp_rw [inner,count]
  ring

/-- Complete graphs on 4·3^k vertices, with an integral optimizer.
The midpoint in the elementary abelian 3-group is -(x+y). -/
public theorem attained_complete (k : ℕ) (hk : 0 < k) :
    let q := (3:ℝ)^k
    let s := 2/3*(q+2)
    0 < 2*(q-1) ∧ max 0 (2/3*(4*q-1)-2*(q-1)) = s ∧
    max 0 (2/3*(4*q-1)-3*q) = 0 ∧
    ∃ w : Array4 (Fin k → ZMod 3), Feasible w ∧
      (∀ i x y j z, w i x y j z = 0 ∨ w i x y j z = 1) ∧
      ∀ i x, leave w i x = 3/2*s := by
  have h : 1 < (3:ℝ)^k := one_lt_pow₀ (by norm_num) hk.ne'
  dsimp only
  refine ⟨by linarith,max_eq_right (by linarith) |>.trans (by ring),max_eq_left (by linarith),?_⟩
  have d (x : Fin k → ZMod 3) : x+x = -x := by
    funext i
    exact (by decide : ∀ a : ZMod 3, a+a = -a) (x i)
  obtain ⟨hw,hi,hl⟩ := realization d
  refine ⟨_,hw,hi,fun i x => ?_⟩
  rw [hl]
  simp [ZMod.card]
  ring

end
end LocalLeave.Complete
