module
public import Rounding
import Mathlib.Tactic

open Finset Classical
namespace LocalLeave.Auxiliary
noncomputable section
variable {V E A : Type} [Fintype E] [Fintype A]

/-- Ordered tensor coordinates. The sum over the two free coordinates
counts each incident unordered triple twice. -/
@[expose] public def degree {X : Type} [Fintype X] (w : X → X → X → ℝ) (x : X) :=
  (∑ y, ∑ z, w x y z) / 2

@[expose] public def size (c : A → V) (v : V) : ℝ :=
  ∑ a, if c a = v then 1 else 0

@[expose] public def incident (l r : E → V) (e : E) (v : V) :=
  l e = v ∨ r e = v

@[expose] public def residual (l r : E → V) (f : E → E → E → ℝ) (v : V) :=
  ∑ e, if incident l r e v then 1-degree f e else 0

public structure Data (V E A : Type) [Fintype E] [Fintype A] where
  l : E → V
  r : E → V
  distinct : ∀ e, l e ≠ r e
  c : A → V
  t : ℝ
  big : 3 ≤ t
  many : ∀ v, t ≤ size c v
  f : E → E → E → ℝ
  nn : ∀ e i j, 0 ≤ f e i j
  flip : ∀ e i j, f e i j = f i e j
  swap : ∀ e i j, f e i j = f e j i
  diag : ∀ e i, f e e i = 0
  cap : ∀ e, degree f e ≤ 1
  pair : ∀ e i, ∑ j, f e i j ≤ 3/t
  room : ∀ v, residual l r f v ≤ size c v

namespace Data
variable (D : Data V E A)

private theorem tp : 0 < D.t := by linarith [D.big]
private theorem mp (v) : 0 < size D.c v := D.tp.trans_le (D.many v)
private theorem dn (e) : 0 ≤ degree D.f e :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => D.nn _ _ _) (by norm_num)
private theorem rn (v) : 0 ≤ residual D.l D.r D.f v := by
  apply sum_nonneg
  intro e _
  split
  · exact sub_nonneg.mpr (D.cap e)
  · exact le_rfl

@[expose] public def mix (e : E) (a b : A) : ℝ :=
  if (D.c a = D.l e ∧ D.c b = D.r e) ∨ (D.c a = D.r e ∧ D.c b = D.l e)
  then (1-degree D.f e)/(size D.c (D.l e)*size D.c (D.r e)) else 0

@[expose] public def fill (v : V) :=
  (1-residual D.l D.r D.f v / size D.c v) / ((size D.c v-1)*(size D.c v-2)/2)

@[expose] public def inner (a b d : A) :=
  if D.c a = D.c b ∧ D.c a = D.c d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d
  then D.fill (D.c a) else 0

@[expose] public def weight : E ⊕ A → E ⊕ A → E ⊕ A → ℝ
  | .inl i, .inl j, .inl k => D.f i j k
  | .inl e, .inr a, .inr b | .inr a, .inl e, .inr b | .inr a, .inr b, .inl e => D.mix e a b
  | .inr a, .inr b, .inr d => D.inner a b d
  | _, _, _ => 0

private theorem mix_sym (e a b) : D.mix e a b = D.mix e b a := by
  unfold mix
  split_ifs <;> tauto

public theorem symmetric (x y z) :
    D.weight x y z = D.weight y x z ∧ D.weight x y z = D.weight x z y := by
  cases x <;> cases y <;> cases z <;> simp only [weight]
  all_goals try exact ⟨D.flip _ _ _,D.swap _ _ _⟩
  all_goals try exact ⟨trivial,trivial⟩
  all_goals try exact ⟨D.mix_sym _ _ _,trivial⟩
  all_goals try exact ⟨trivial,D.mix_sym _ _ _⟩
  unfold inner
  constructor <;> split_ifs <;> grind

public theorem diagonal (x z) : D.weight x x z = 0 := by
  cases x <;> cases z <;> simp [weight,D.diag,inner,mix]
  grind [distinct]

private theorem fill_bounds (v) : 0 ≤ D.fill v ∧
    residual D.l D.r D.f v / size D.c v +
      ((size D.c v-1)*(size D.c v-2)/2)*D.fill v = 1 ∧
    (size D.c v-2)*D.fill v ≤ 2/(size D.c v-1) := by
  obtain ⟨a,_,_,b,_,_,c⟩ := Rounding.pool _ _ _ _ 0 D.big (D.many v) (D.many v)
    (D.rn v) (D.room v) le_rfl zero_le_one
  exact ⟨a,b,c⟩

private theorem mix_nn (e a b) : 0 ≤ D.mix e a b := by
  unfold mix
  split
  · exact div_nonneg (sub_nonneg.mpr (D.cap e)) (mul_nonneg (D.mp _).le (D.mp _).le)
  · exact le_rfl

public theorem nonnegative (x y z) : 0 ≤ D.weight x y z := by
  cases x <;> cases y <;> cases z <;> simp only [weight]
  all_goals try exact le_rfl
  all_goals try exact D.nn _ _ _
  all_goals try exact D.mix_nn _ _ _
  unfold inner
  split
  · exact (D.fill_bounds _).1
  · exact le_rfl

private theorem count (v : V) (x : ℝ) :
    (∑ b, if D.c b = v then x else 0) = size D.c v * x := by
  simp only [size,sum_mul,ite_mul,one_mul,zero_mul]

private theorem mix_row (e a) :
    (∑ b, D.mix e a b) =
      (if incident D.l D.r e (D.c a) then 1-degree D.f e else 0) / size D.c (D.c a) := by
  have hl := D.mp (D.l e)
  have hr := D.mp (D.r e)
  by_cases h : D.c a = D.l e
  · simp only [mix,incident,h,D.distinct e,Ne.symm (D.distinct e),true_and,false_and,
      or_false,ite_true]
    rw [D.count]
    field_simp
  by_cases g : D.c a = D.r e
  · simp only [mix,incident,g,D.distinct e,Ne.symm (D.distinct e),true_and,false_and,
      false_or,or_true,ite_true]
    rw [D.count]
    field_simp
  simp [mix,incident,h,g,Ne.symm h,Ne.symm g]

private theorem mix_total (e) : (∑ a, ∑ b, D.mix e a b) = 2*(1-degree D.f e) := by
  let u := 1-degree D.f e
  have eq (a) : (∑ b, D.mix e a b) =
      (if D.c a = D.l e then u / size D.c (D.l e) else 0) +
      (if D.c a = D.r e then u / size D.c (D.r e) else 0) := by
    rw [D.mix_row]
    unfold incident u
    have := D.distinct e
    split_ifs <;> grind
  simp_rw [eq,sum_add_distrib,D.count]
  have hl := D.mp (D.l e)
  have hr := D.mp (D.r e)
  unfold u
  field_simp
  ring

private theorem inner_row (a b) : (∑ d, D.inner a b d) =
    if D.c b = D.c a ∧ b ≠ a then (size D.c (D.c a)-2)*D.fill (D.c a) else 0 := by
  split
  next h =>
    let x := D.fill (D.c a)
    have eq (d) : D.inner a b d = (if D.c d = D.c a then x else 0) -
        (if d = a then x else 0) - (if d = b then x else 0) := by
      unfold inner x
      split_ifs <;> grind
    simp_rw [eq,sum_sub_distrib,D.count]
    simp [x]
    ring
  next h =>
    apply sum_eq_zero
    intro d _
    unfold inner
    split <;> grind

private theorem inner_total (a) :
    (∑ b, ∑ d, D.inner a b d) =
      (size D.c (D.c a)-1)*(size D.c (D.c a)-2)*D.fill (D.c a) := by
  let x := (size D.c (D.c a)-2)*D.fill (D.c a)
  have eq (b) : (∑ d, D.inner a b d) =
      (if D.c b = D.c a then x else 0) - (if b = a then x else 0) := by
    rw [D.inner_row]
    unfold x
    split_ifs <;> grind
  simp_rw [eq,sum_sub_distrib,D.count]
  simp [x]
  ring

public theorem regular (x) : degree D.weight x = 1 := by
  cases x with
  | inl e =>
    simp only [degree,Fintype.sum_sum_type,weight,sum_const_zero,zero_add,add_zero]
    rw [D.mix_total]
    unfold degree
    ring
  | inr a =>
    have eq : (∑ e, ∑ b, D.mix e a b) = residual D.l D.r D.f (D.c a)/size D.c (D.c a) := by
      simp_rw [D.mix_row,← sum_div]
      rfl
    have rev : (∑ b, ∑ e, D.mix e a b) = residual D.l D.r D.f (D.c a)/size D.c (D.c a) :=
      sum_comm.trans eq
    simp only [degree,Fintype.sum_sum_type,weight,sum_const_zero,zero_add,sum_add_distrib,eq,rev,D.inner_total]
    linarith only [(D.fill_bounds (D.c a)).2.1]

private theorem mix_small (e a) : ∑ b, D.mix e a b ≤ 1/D.t := by
  rw [D.mix_row]
  have h : (if incident D.l D.r e (D.c a) then 1-degree D.f e else 0) ≤ 1 := by
    split <;> linarith [D.dn e]
  have := D.tp
  have := D.many (D.c a)
  gcongr

private theorem mix_column (a b) : ∑ e, D.mix e a b ≤ 1/D.t := by
  let v := D.c a
  let u := D.c b
  have h (e) : D.mix e a b ≤
      (if incident D.l D.r e v then 1-degree D.f e else 0)/(size D.c v*size D.c u) := by
    unfold mix v u
    split
    next h =>
      rcases h with ⟨h,g⟩ | ⟨h,g⟩
      · simp [h,g,incident]
      · simp [h,g,incident,mul_comm]
    next =>
      apply div_nonneg _ (mul_nonneg (D.mp _).le (D.mp _).le)
      split
      · exact sub_nonneg.mpr (D.cap e)
      · exact le_rfl
  refine (sum_le_sum (fun e _ => h e)).trans ?_
  rw [← sum_div]
  change residual D.l D.r D.f v / _ ≤ _
  rw [div_le_div_iff₀ (mul_pos (D.mp v) (D.mp u)) D.tp, one_mul]
  exact mul_le_mul (D.room v) (D.many u) D.tp.le (D.mp v).le

public theorem codegree (x y) : ∑ z, D.weight x y z ≤ 3/D.t := by
  have t0 := D.tp
  have h1 : 1/D.t ≤ 3/D.t := by gcongr; norm_num
  cases x with
  | inl e =>
    cases y with
    | inl i => simpa [Fintype.sum_sum_type,weight] using D.pair e i
    | inr b => simpa [Fintype.sum_sum_type,weight] using (D.mix_small e b).trans h1
  | inr a =>
    cases y with
    | inl e => simpa [Fintype.sum_sum_type,weight] using (D.mix_small e a).trans h1
    | inr b =>
      simp only [Fintype.sum_sum_type,weight,D.inner_row]
      split
      next h =>
        have z (e) : D.mix e a b = 0 := by
          have := D.distinct e
          unfold mix
          split <;> grind
        simp only [z,sum_const_zero,zero_add]
        refine (D.fill_bounds (D.c a)).2.2.trans ?_
        have := D.many (D.c a)
        rw [div_le_div_iff₀ (by linarith [D.big]) t0]
        linarith [D.big]
      next => simpa using (D.mix_column a b).trans h1

/-- Multiplicity of an unordered triple. Each permutation has the same value. -/
@[expose] public def copies (N : ℕ) (x y z) := ⌊(N:ℝ)*D.weight x y z⌋₊

public theorem copies_symmetric (N x y z) :
    D.copies N x y z = D.copies N y x z ∧ D.copies N x y z = D.copies N x z y := by
  unfold copies
  constructor
  · rw [(D.symmetric x y z).1]
  · rw [(D.symmetric x y z).2]

public theorem copies_diagonal (N x z) : D.copies N x x z = 0 := by simp [copies,D.diagonal]

public theorem copies_pair (N x y) :
    (∑ z, (D.copies N x y z : ℝ)) ≤ 3*N/D.t := by
  refine (sum_le_sum (fun z _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg N)
    (D.nonnegative x y z)))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (D.codegree x y) (Nat.cast_nonneg N)).trans_eq (by ring)

public theorem copies_degree (N : ℕ) (x) :
    let d := degree (fun a b c => (D.copies N a b c:ℝ)) x
    (N:ℝ) - (Fintype.card (E ⊕ A):ℝ)^2/2 ≤ d ∧ d ≤ N := by
  have eq : (∑ y, ∑ z, (N:ℝ)*D.weight x y z) = 2*N := by
    simp only [← mul_sum]
    have h := D.regular x
    unfold degree at h
    rw [show (∑ y, ∑ z, D.weight x y z) = 2 by linarith]
    ring
  have hi := sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun z _ =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (D.nonnegative x y z))
  have lo := sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun z _ =>
    (Nat.lt_floor_add_one ((N:ℝ)*D.weight x y z)).le
  rw [eq] at hi lo
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at lo
  dsimp only [degree,copies]
  constructor <;> linarith

end Data
end
end LocalLeave.Auxiliary
