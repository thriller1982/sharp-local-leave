module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Nibble
noncomputable section

/-- Product Bernoulli probability weight on `Fin m → Bool`. -/
@[expose] public def prob {m : ℕ} (p : Fin m → ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if ω i then p i else 1 - p i

/-- Expectation of a real-valued function on `Fin m → Bool`. -/
@[expose] public def expect {m : ℕ} (p : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin m → Bool, prob p ω * f ω

/-- Probability of an event on `Fin m → Bool`. -/
@[expose] public def probOf {m : ℕ} (p : Fin m → ℝ) (E : (Fin m → Bool) → Prop) : ℝ :=
  expect p (fun ω => if E ω then 1 else 0)

public theorem prob_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → Bool) : 0 ≤ prob p ω := by
  unfold prob
  apply prod_nonneg
  intro i _
  cases ω i <;> simp [(hp i).1, sub_nonneg.mpr (hp i).2]

public theorem expect_zero {m : ℕ} (p : Fin m → ℝ) :
    expect p (fun _ => 0) = 0 := by
  simp [expect]

public theorem expect_add {m : ℕ} (p : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
    expect p (fun ω => f ω + g ω) = expect p f + expect p g := by
  unfold expect
  simp_rw [mul_add, sum_add_distrib]

public theorem expect_sub {m : ℕ} (p : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
    expect p (fun ω => f ω - g ω) = expect p f - expect p g := by
  unfold expect
  simp_rw [mul_sub, sum_sub_distrib]

public theorem expect_mul_const {m : ℕ} (p : Fin m → ℝ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
    expect p (fun ω => c * f ω) = c * expect p f := by
  unfold expect
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  ring

public theorem expect_mono {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f g : (Fin m → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    expect p f ≤ expect p g := by
  unfold expect
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (prob_nonneg hp ω)

public theorem expect_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f : (Fin m → Bool) → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ expect p f := by
  rw [← expect_zero p]
  exact expect_mono hp h

public theorem expect_succ {m : ℕ} (p : Fin (m + 1) → ℝ) (f : (Fin (m + 1) → Bool) → ℝ) :
    expect p f =
      p 0 * expect (p ∘ Fin.succ) (fun ω' => f (Fin.cons true ω')) +
      (1 - p 0) * expect (p ∘ Fin.succ) (fun ω' => f (Fin.cons false ω')) := by
  unfold expect
  let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) := {
    toFun := fun ω => (ω 0, ω ∘ Fin.succ)
    invFun := fun q => Fin.cons q.1 q.2
    left_inv := fun ω => by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    right_inv := fun ⟨b, ω'⟩ => by
      ext
      · rfl
      · rfl }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_symm_mk, prob, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ↓reduceIte, Bool.false_eq_true, Function.comp_apply]
  simp only [mul_assoc, ← mul_sum]

public theorem expect_const {m : ℕ} (p : Fin m → ℝ) (c : ℝ) :
    expect p (fun _ => c) = c := by
  induction m with
  | zero =>
    unfold expect prob
    simp
  | succ m ih =>
    rw [expect_succ, ih]
    ring

public theorem sum_prob {m : ℕ} (p : Fin m → ℝ) :
    (∑ ω : Fin m → Bool, prob p ω) = 1 := by
  simpa [expect] using expect_const p 1

public theorem probOf_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (E : (Fin m → Bool) → Prop) : 0 ≤ probOf p E :=
  expect_nonneg hp fun _ => by split_ifs <;> norm_num

public theorem probOf_mono {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {E₁ E₂ : (Fin m → Bool) → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    probOf p E₁ ≤ probOf p E₂ := by
  apply expect_mono hp
  intro ω
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (h ω h1))
  · norm_num
  · exact le_rfl

public theorem probOf_or_le {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (E₁ E₂ : (Fin m → Bool) → Prop) :
    probOf p (fun ω => E₁ ω ∨ E₂ ω) ≤ probOf p E₁ + probOf p E₂ := by
  rw [probOf, probOf, probOf, ← expect_add]
  apply expect_mono hp
  intro ω
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2]

public theorem probOf_exists_le_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (E : ι → (Fin m → Bool) → Prop) :
    probOf p (fun ω => ∃ a ∈ s, E a ω) ≤ ∑ a ∈ s, probOf p (E a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [probOf, expect_zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    have hsub : ∀ ω, (∃ b ∈ insert a s, E b ω) → E a ω ∨ (∃ b ∈ s, E b ω) := by
      intro ω ⟨b, hb, hE⟩
      rcases mem_insert.mp hb with rfl | hb
      · exact Or.inl hE
      · exact Or.inr ⟨b, hb, hE⟩
    exact (probOf_mono hp hsub).trans ((probOf_or_le hp _ _).trans (add_le_add le_rfl ih))

public theorem exists_not_of_probOf_lt_one {m : ℕ} {p : Fin m → ℝ}
    {E : (Fin m → Bool) → Prop}
    (hlt : probOf p E < 1) : ∃ ω, ¬ E ω := by
  by_contra hall
  push Not at hall
  have h1 : probOf p E = 1 := by
    unfold probOf
    have : (fun ω => if E ω then (1 : ℝ) else 0) = fun _ => 1 := by
      funext ω; simp [hall ω]
    rw [this, expect_const]
  linarith

public theorem markov_probOf {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f : (Fin m → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    probOf p (fun ω => a ≤ f ω) ≤ expect p f / a := by
  rw [le_div_iff₀ ha, probOf, mul_comm, ← expect_mul_const]
  apply expect_mono hp
  intro ω
  split_ifs with h
  · simpa using h
  · simpa using hf ω

public theorem expect_coord {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    expect p (fun ω => if ω i then (1 : ℝ) else 0) = p i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [expect_succ]
    refine Fin.cases ?_ ?_ i
    · simp [expect_const]
    · intro j
      simp only [Fin.cons_succ]
      rw [ih (p ∘ Fin.succ) j]
      dsimp only [Function.comp_apply]
      ring

/-- Expectation of a product of indicators on a subset of coordinates. -/
public theorem expect_prod_indicator {m : ℕ} (p : Fin m → ℝ) (S T : Finset (Fin m))
    (hdisj : Disjoint S T) :
    expect p (fun ω => if (∀ i ∈ S, ω i = true) ∧ (∀ j ∈ T, ω j = false) then (1 : ℝ) else 0) =
      (∏ i ∈ S, p i) * (∏ j ∈ T, (1 - p j)) := by
  have hprod (ω : Fin m → Bool) :
      (if (∀ i ∈ S, ω i = true) ∧ (∀ j ∈ T, ω j = false) then (1 : ℝ) else 0) =
        ∏ i : Fin m, if i ∈ S then (if ω i then 1 else 0)
          else if i ∈ T then (if ω i then 0 else 1) else 1 := by
    by_cases h : (∀ i ∈ S, ω i = true) ∧ (∀ j ∈ T, ω j = false)
    · simp only [eq_true h, ↓reduceIte]
      symm
      apply prod_eq_one
      intro i _
      by_cases hiS : i ∈ S
      · simp [hiS, h.1 i hiS]
      · by_cases hiT : i ∈ T
        · simp [hiS, hiT, h.2 i hiT]
        · simp [hiS, hiT]
    · simp only [eq_false h, ↓reduceIte]
      symm
      apply prod_eq_zero_iff.mpr
      by_cases hS : ∀ i ∈ S, ω i = true
      · have hT : ¬ ∀ j ∈ T, ω j = false := fun hT => h ⟨hS, hT⟩
        push Not at hT
        obtain ⟨j, hjT, hjne⟩ := hT
        have hjnotS : j ∉ S := disjoint_right.mp hdisj hjT
        refine ⟨j, mem_univ j, ?_⟩
        simp [hjnotS, hjT, Bool.eq_true_of_not_eq_false hjne]
      · push Not at hS
        obtain ⟨i, hiS, hine⟩ := hS
        refine ⟨i, mem_univ i, ?_⟩
        simp [hiS, Bool.eq_false_of_not_eq_true hine]
  simp_rw [hprod]
  clear hprod
  have hfact : ∀ (m : ℕ) (p : Fin m → ℝ) (g : Fin m → Bool → ℝ),
      expect p (fun ω => ∏ i : Fin m, g i (ω i)) =
        ∏ i : Fin m, (p i * g i true + (1 - p i) * g i false) := by
    intro m
    induction m with
    | zero =>
      intro p g
      unfold expect prob
      simp
    | succ m ih =>
      intro p g
      rw [expect_succ, Fin.prod_univ_succ]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [expect_mul_const, expect_mul_const, ih (p ∘ Fin.succ) (fun j b => g j.succ b)]
      simp only [Function.comp_apply]
      ring
  rw [hfact m p (fun i b => if i ∈ S then (if b then 1 else 0)
      else if i ∈ T then (if b then 0 else 1) else 1)]
  have hterm (i : Fin m) :
      p i * (if i ∈ S then (1 : ℝ) else if i ∈ T then 0 else 1) +
      (1 - p i) * (if i ∈ S then 0 else if i ∈ T then 1 else 1) =
        if i ∈ S then p i else if i ∈ T then (1 - p i) else 1 := by
    split_ifs <;> ring
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [hterm]
  have hsplit : (∏ i : Fin m, if i ∈ S then p i else if i ∈ T then 1 - p i else 1) =
      (∏ i ∈ S, p i) * (∏ i ∈ T, (1 - p i)) := by
    have h1 : (∏ i : Fin m, if i ∈ S then p i else if i ∈ T then 1 - p i else 1) =
        (∏ i ∈ S, if i ∈ S then p i else if i ∈ T then 1 - p i else 1) *
        (∏ i ∈ univ \ S, if i ∈ S then p i else if i ∈ T then 1 - p i else 1) := by
      rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
    rw [h1]
    congr 1
    · apply prod_congr rfl; intro i hi; simp [hi]
    · have hTsub : T ⊆ univ \ S := by
        intro j hj
        exact mem_sdiff.mpr ⟨mem_univ j, disjoint_right.mp hdisj hj⟩
      rw [← prod_sdiff hTsub]
      have hrest : (∏ i ∈ (univ \ S) \ T,
          if i ∈ S then p i else if i ∈ T then 1 - p i else 1) = 1 := by
        apply prod_eq_one
        intro i hi
        simp only [mem_sdiff, mem_univ, true_and] at hi
        simp [hi.1, hi.2]
      rw [hrest, one_mul]
      apply prod_congr rfl
      intro j hj
      have hjnotS : j ∉ S := disjoint_right.mp hdisj hj
      simp [hjnotS, hj]
  exact hsplit

/-- Elementary upper bound e^x ≤ 1 + x + x^2 for all x ∈ [-1, 1]. -/
public theorem exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 2) hx (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have hle := (abs_le.mp h).2
  rw [sq_abs] at hle
  norm_num at hle
  nlinarith [sq_nonneg x]

/-- Single-step MGF bound for a centered Bernoulli variable with |u| ≤ 1. -/
private theorem bernoulli_mgf_le {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : |u| ≤ 1) :
    p * Real.exp (u * (1 - p)) + (1 - p) * Real.exp (-u * p) ≤
      Real.exp (p * (1 - p) * u ^ 2) := by
  have h1 : |u * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
    nlinarith [abs_nonneg u]
  have h2 : |-u * p| ≤ 1 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hp0]
    nlinarith [abs_nonneg u]
  have he1 := exp_le_one_add_add_sq h1
  have he2 := exp_le_one_add_add_sq h2
  have hlin : p * (1 + u * (1 - p) + (u * (1 - p)) ^ 2) +
      (1 - p) * (1 + -u * p + (-u * p) ^ 2) = 1 + p * (1 - p) * u ^ 2 := by ring
  have hcomb : p * Real.exp (u * (1 - p)) + (1 - p) * Real.exp (-u * p) ≤
      1 + p * (1 - p) * u ^ 2 := by
    rw [← hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left he1 hp0)
      (mul_le_mul_of_nonneg_left he2 (sub_nonneg.mpr hp1))
  exact hcomb.trans (by linarith [Real.add_one_le_exp (p * (1 - p) * u ^ 2)])

/-- Conditional expectation of `f` given coordinates `< k` fixed to `ω`. -/
@[expose] public def condExpect {m : ℕ} (p : Fin m → ℝ) (f : (Fin m → Bool) → ℝ)
    (k : Fin m) (ω : Fin m → Bool) : ℝ :=
  expect p (fun ω' => f (fun j => if j < k then ω j else ω' j))

/-- Conditional martingale difference coefficient g_k(ω) = E[f|ω_{<k}, k↦true] - E[f|ω_{<k}, k↦false]. -/
@[expose] public def condDiff {m : ℕ} (p : Fin m → ℝ) (f : (Fin m → Bool) → ℝ)
    (k : Fin m) (ω : Fin m → Bool) : ℝ :=
  expect p (fun ω' =>
    f (Function.update (fun j => if j < k then ω j else ω' j) k true) -
    f (Function.update (fun j => if j < k then ω j else ω' j) k false))

private theorem expect_ignore_zero {m : ℕ} (p : Fin (m + 1) → ℝ)
    (g : (Fin m → Bool) → ℝ) :
    expect p (fun ω' => g (ω' ∘ Fin.succ)) = expect (p ∘ Fin.succ) g := by
  rw [expect_succ]
  simp only [Function.comp_def, Fin.cons_succ]
  ring

private theorem condDiff_zero {m : ℕ} (p : Fin (m + 1) → ℝ) (f : (Fin (m + 1) → Bool) → ℝ)
    (ω : Fin (m + 1) → Bool) :
    condDiff p f 0 ω =
      expect (p ∘ Fin.succ) (fun ω' => f (Fin.cons true ω')) -
      expect (p ∘ Fin.succ) (fun ω' => f (Fin.cons false ω')) := by
  unfold condDiff
  rw [expect_sub]
  have h1 : (fun ω' : Fin (m + 1) → Bool =>
      f (Function.update (fun j => if j < (0 : Fin (m + 1)) then ω j else ω' j) 0 true)) =
      fun ω' => f (Fin.cons true (ω' ∘ Fin.succ)) := by
    funext ω'; congr 1; funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i; simp [Function.update]
  have h2 : (fun ω' : Fin (m + 1) → Bool =>
      f (Function.update (fun j => if j < (0 : Fin (m + 1)) then ω j else ω' j) 0 false)) =
      fun ω' => f (Fin.cons false (ω' ∘ Fin.succ)) := by
    funext ω'; congr 1; funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i; simp [Function.update]
  rw [h1, h2,
    expect_ignore_zero p (fun ω' => f (Fin.cons true ω')),
    expect_ignore_zero p (fun ω' => f (Fin.cons false ω'))]

private theorem condDiff_succ {m : ℕ} (p : Fin (m + 1) → ℝ) (f : (Fin (m + 1) → Bool) → ℝ)
    (k : Fin m) (ω : Fin (m + 1) → Bool) :
    condDiff p f k.succ ω =
      condDiff (p ∘ Fin.succ) (fun ω' => f (Fin.cons (ω 0) ω')) k (ω ∘ Fin.succ) := by
  unfold condDiff
  have h1 (b : Bool) : (fun ω' : Fin (m + 1) → Bool =>
      f (Function.update (fun j => if j < k.succ then ω j else ω' j) k.succ b)) =
      fun ω' => f (Fin.cons (ω 0)
        (Function.update (fun i => if i < k then (ω ∘ Fin.succ) i else (ω' ∘ Fin.succ) i) k b)) := by
    funext ω'; congr 1; funext j
    refine Fin.cases ?_ ?_ j
    · simp [Function.update, (Fin.succ_ne_zero k).symm, Fin.succ_pos]
    · intro i
      by_cases hik : i = k
      · subst hik; simp [Function.update]
      · simp only [Fin.cons_succ, Function.update, Fin.succ_inj, hik, ↓reduceDIte,
          Fin.succ_lt_succ_iff, Function.comp_apply]
  rw [expect_sub, expect_sub, h1 true, h1 false,
    expect_ignore_zero p (fun ω' => f (Fin.cons (ω 0)
      (Function.update (fun i => if i < k then (ω ∘ Fin.succ) i else ω' i) k true))),
    expect_ignore_zero p (fun ω' => f (Fin.cons (ω 0)
      (Function.update (fun i => if i < k then (ω ∘ Fin.succ) i else ω' i) k false)))]

/-- Pointwise bound on `|condDiff|` from a pointwise bound on single-coordinate flips. -/
public theorem abs_condDiff_le {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (k : Fin m) (ω : Fin m → Bool)
    (h : (Fin m → Bool) → ℝ)
    (hle : ∀ ω', (∀ j, j < k → ω' j = ω j) →
      |f (Function.update ω' k true) - f (Function.update ω' k false)| ≤ h ω') :
    |condDiff p f k ω| ≤ condExpect p h k ω := by
  unfold condDiff condExpect expect
  calc |∑ ω' : Fin m → Bool, prob p ω' *
        (f (Function.update (fun j => if j < k then ω j else ω' j) k true) -
         f (Function.update (fun j => if j < k then ω j else ω' j) k false))|
      ≤ ∑ ω' : Fin m → Bool, |prob p ω' *
        (f (Function.update (fun j => if j < k then ω j else ω' j) k true) -
         f (Function.update (fun j => if j < k then ω j else ω' j) k false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω' : Fin m → Bool, prob p ω' * h (fun j => if j < k then ω j else ω' j) := by
        apply sum_le_sum
        intro ω' _
        rw [abs_mul, abs_of_nonneg (prob_nonneg hp ω')]
        apply mul_le_mul_of_nonneg_left _ (prob_nonneg hp ω')
        exact hle (fun j => if j < k then ω j else ω' j) (fun j hj => by simp [hj])

/-- Core inductive exponential supermartingale bound for Stopped Freedman. -/
private theorem freeman_mgf_core : ∀ (m : ℕ) (p : Fin m → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    ∀ (f : (Fin m → Bool) → ℝ) (M V lam : ℝ),
      0 ≤ lam → lam * M ≤ 1 →
      expect p (fun ω =>
        if (∀ k : Fin m, |condDiff p f k ω| ≤ M) ∧
           (∑ k : Fin m, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V
        then Real.exp (lam * (f ω - expect p f) - lam ^ 2 * V) else 0) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro p hp f M V lam hlam _
    have hf0 (ω : Fin 0 → Bool) : f ω = expect p f := by
      unfold expect prob
      have huniq : ∀ ω' : Fin 0 → Bool, ω' = ω := fun ω' => funext fun i => Fin.elim0 i
      have hu : (univ : Finset (Fin 0 → Bool)) = {ω} := by
        ext ω'; simp only [mem_univ, mem_singleton, true_iff]; exact huniq ω'
      rw [hu]; simp
    have hle (ω : Fin 0 → Bool) :
        (if (∀ k : Fin 0, |condDiff p f k ω| ≤ M) ∧
            (∑ k : Fin 0, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V
         then Real.exp (lam * (f ω - expect p f) - lam ^ 2 * V) else 0) ≤ 1 := by
      split_ifs with h
      · have hV : 0 ≤ V := by simpa using h.2
        rw [hf0 ω, sub_self, mul_zero, zero_sub]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam])
      · norm_num
    exact (expect_mono hp hle).trans_eq (expect_const p 1)
  | succ m ih =>
    intro p hp f M V lam hlam hlamM
    let p' := p ∘ Fin.succ
    have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := fun i => hp i.succ
    let fT := fun ω' => f (Fin.cons true ω')
    let fF := fun ω' => f (Fin.cons false ω')
    let g₀ := expect p' fT - expect p' fF
    let v₀ := p 0 * (1 - p 0) * g₀ ^ 2
    have hv₀ : 0 ≤ v₀ := mul_nonneg (mul_nonneg (hp 0).1 (sub_nonneg.mpr (hp 0).2)) (sq_nonneg _)
    by_cases h0 : |g₀| ≤ M ∧ v₀ ≤ V
    · rw [expect_succ]
      have hbranch (b : Bool) :
          expect p' (fun ω' =>
            if (∀ k : Fin (m + 1), |condDiff p f k (Fin.cons b ω')| ≤ M) ∧
               (∑ k : Fin (m + 1), p k * (1 - p k) * condDiff p f k (Fin.cons b ω') ^ 2) ≤ V
            then Real.exp (lam * (f (Fin.cons b ω') - expect p f) - lam ^ 2 * V) else 0) ≤
          Real.exp (lam * ((if b then 1 - p 0 else -p 0) * g₀) - lam ^ 2 * v₀) := by
        let fb := fun ω' => f (Fin.cons b ω')
        have hdiff : expect p' fb - expect p f = (if b then 1 - p 0 else -p 0) * g₀ := by
          rw [expect_succ]
          cases b <;> dsimp only [fb, fT, fF, g₀, p'] <;> simp <;> ring
        have hstep (ω' : Fin m → Bool) :
            (if (∀ k : Fin (m + 1), |condDiff p f k (Fin.cons b ω')| ≤ M) ∧
                (∑ k : Fin (m + 1), p k * (1 - p k) * condDiff p f k (Fin.cons b ω') ^ 2) ≤ V
             then Real.exp (lam * (f (Fin.cons b ω') - expect p f) - lam ^ 2 * V) else 0) =
            Real.exp (lam * ((if b then 1 - p 0 else -p 0) * g₀) - lam ^ 2 * v₀) *
              (if (∀ k : Fin m, |condDiff p' fb k ω'| ≤ M) ∧
                  (∑ k : Fin m, p' k * (1 - p' k) * condDiff p' fb k ω' ^ 2) ≤ V - v₀
               then Real.exp (lam * (fb ω' - expect p' fb) - lam ^ 2 * (V - v₀)) else 0) := by
          have hcond :
              ((∀ k : Fin (m + 1), |condDiff p f k (Fin.cons b ω')| ≤ M) ∧
               (∑ k : Fin (m + 1), p k * (1 - p k) * condDiff p f k (Fin.cons b ω') ^ 2) ≤ V) ↔
              ((∀ k : Fin m, |condDiff p' fb k ω'| ≤ M) ∧
               (∑ k : Fin m, p' k * (1 - p' k) * condDiff p' fb k ω' ^ 2) ≤ V - v₀) := by
            rw [Fin.forall_fin_succ, Fin.sum_univ_succ]
            have hz : condDiff p f 0 (Fin.cons b ω') = g₀ := condDiff_zero p f _
            have hs (k : Fin m) : condDiff p f k.succ (Fin.cons b ω') = condDiff p' fb k ω' := by
              rw [condDiff_succ]
              rfl
            simp only [hz, hs]
            constructor
            · rintro ⟨⟨_, htail⟩, hsum⟩
              exact ⟨htail, by dsimp only [p', Function.comp_apply, v₀] at hsum ⊢; linarith⟩
            · rintro ⟨htail, hsum⟩
              exact ⟨⟨h0.1, htail⟩, by dsimp only [p', Function.comp_apply, v₀] at hsum ⊢; linarith⟩
          simp only [hcond]
          by_cases hc : (∀ k : Fin m, |condDiff p' fb k ω'| ≤ M) ∧
              (∑ k : Fin m, p' k * (1 - p' k) * condDiff p' fb k ω' ^ 2) ≤ V - v₀
          · simp only [eq_true hc, ↓reduceIte]
            rw [← Real.exp_add]
            congr 1
            dsimp only [fb] at hdiff ⊢
            nlinarith [hdiff]
          · simp only [eq_false hc, ↓reduceIte, mul_zero]
        simp_rw [hstep]
        rw [expect_mul_const]
        have hih := ih p' hp' fb M (V - v₀) lam hlam hlamM
        exact (mul_le_mul_of_nonneg_left hih (Real.exp_nonneg _)).trans_eq (mul_one _)
      have hT := hbranch true
      have hF := hbranch false
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      calc p 0 * _ + (1 - p 0) * _
          ≤ p 0 * Real.exp (lam * ((1 - p 0) * g₀) - lam ^ 2 * v₀) +
            (1 - p 0) * Real.exp (lam * (-p 0 * g₀) - lam ^ 2 * v₀) :=
            add_le_add (mul_le_mul_of_nonneg_left hT (hp 0).1)
              (mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr (hp 0).2))
        _ = Real.exp (-lam ^ 2 * v₀) *
              (p 0 * Real.exp ((lam * g₀) * (1 - p 0)) +
               (1 - p 0) * Real.exp (-(lam * g₀) * p 0)) := by
            rw [show lam * ((1 - p 0) * g₀) - lam ^ 2 * v₀ =
                  -lam ^ 2 * v₀ + (lam * g₀) * (1 - p 0) by ring,
                show lam * (-p 0 * g₀) - lam ^ 2 * v₀ =
                  -lam ^ 2 * v₀ + -(lam * g₀) * p 0 by ring,
                Real.exp_add, Real.exp_add]
            ring
        _ ≤ Real.exp (-lam ^ 2 * v₀) * Real.exp (p 0 * (1 - p 0) * (lam * g₀) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            apply bernoulli_mgf_le (hp 0).1 (hp 0).2
            rw [abs_mul, abs_of_nonneg hlam]
            exact (mul_le_mul_of_nonneg_left h0.1 hlam).trans hlamM
        _ = 1 := by
            rw [← Real.exp_add]
            have : -lam ^ 2 * v₀ + p 0 * (1 - p 0) * (lam * g₀) ^ 2 = 0 := by
              dsimp only [v₀]; ring
            rw [this, Real.exp_zero]
    · have hz (ω : Fin (m + 1) → Bool) :
          ¬ ((∀ k : Fin (m + 1), |condDiff p f k ω| ≤ M) ∧
             (∑ k : Fin (m + 1), p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V) := by
        rintro ⟨hall, hsum⟩
        apply h0
        refine ⟨?_, ?_⟩
        · simpa [condDiff_zero] using hall 0
        · have hge : v₀ ≤ ∑ k : Fin (m + 1), p k * (1 - p k) * condDiff p f k ω ^ 2 := by
            rw [Fin.sum_univ_succ, condDiff_zero]
            have hrest : 0 ≤ ∑ j : Fin m, p j.succ * (1 - p j.succ) *
                condDiff p f j.succ ω ^ 2 :=
              sum_nonneg fun j _ => mul_nonneg
                (mul_nonneg (hp j.succ).1 (sub_nonneg.mpr (hp j.succ).2)) (sq_nonneg _)
            dsimp only [v₀]; linarith
          exact hge.trans hsum
      have heq : (fun ω =>
          if (∀ k : Fin (m + 1), |condDiff p f k ω| ≤ M) ∧
             (∑ k : Fin (m + 1), p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V
          then Real.exp (lam * (f ω - expect p f) - lam ^ 2 * V) else 0) = fun _ => 0 := by
        funext ω; simp [hz ω]
      rw [heq, expect_zero]
      norm_num

/-- One-sided Stopped Freedman tail bound on a finite heterogeneous Bernoulli product space. -/
public theorem freedman_upper {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (M V t : ℝ) (hM : 0 < M) (hV : 0 < V) (ht : 0 ≤ t)
    (Good : (Fin m → Bool) → Prop)
    (hbound : ∀ ω, Good ω → ∀ k, |condDiff p f k ω| ≤ M)
    (hvar : ∀ ω, Good ω → (∑ k, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V) :
    probOf p (fun ω => Good ω ∧ t ≤ f ω - expect p f) ≤
      Real.exp (- min (t ^ 2 / (4 * V)) (t / (2 * M))) := by
  let lam : ℝ := min (t / (2 * V)) (1 / M)
  have hlam : 0 ≤ lam := le_min (by positivity) (by positivity)
  have hlamM : lam * M ≤ 1 := by
    have : lam ≤ 1 / M := min_le_right _ _
    calc lam * M ≤ (1 / M) * M := mul_le_mul_of_nonneg_right this hM.le
      _ = 1 := one_div_mul_cancel hM.ne'
  have hmgf := freeman_mgf_core m p hp f M V lam hlam hlamM
  have hexp_ge : min (t ^ 2 / (4 * V)) (t / (2 * M)) ≤ lam * t - lam ^ 2 * V := by
    by_cases hcase : t / (2 * V) ≤ 1 / M
    · have hlam_eq : lam = t / (2 * V) := min_eq_left hcase
      rw [hlam_eq]
      have heq : t / (2 * V) * t - (t / (2 * V)) ^ 2 * V = t ^ 2 / (4 * V) := by
        field_simp; ring
      rw [heq]
      exact min_le_left _ _
    · have hlam_eq : lam = 1 / M := min_eq_right (le_of_not_ge hcase)
      rw [hlam_eq]
      have hgt : 1 / M < t / (2 * V) := not_le.mp hcase
      have hV_le : (1 / M) * V ≤ t / 2 := by
        have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * V)).mp hgt
        nlinarith
      have hsub : t / (2 * M) ≤ (1 / M) * t - (1 / M) ^ 2 * V := by
        have h2 := mul_le_mul_of_nonneg_left hV_le (by positivity : 0 ≤ 1 / M)
        have h3 : (1 / M) * ((1 / M) * V) = (1 / M) ^ 2 * V := by ring
        have h4 : (1 / M) * t - (1 / M) * (t / 2) = t / (2 * M) := by field_simp; ring
        linarith
      exact (min_le_right _ _).trans hsub
  have hmarkov : probOf p (fun ω => Good ω ∧ t ≤ f ω - expect p f) ≤
      Real.exp (-(lam * t - lam ^ 2 * V)) := by
    rw [← div_one (Real.exp _)]
    have hpos : 0 < Real.exp (lam * t - lam ^ 2 * V) := Real.exp_pos _
    have hle : probOf p (fun ω => Good ω ∧ t ≤ f ω - expect p f) ≤
        expect p (fun ω =>
          if (∀ k : Fin m, |condDiff p f k ω| ≤ M) ∧
             (∑ k : Fin m, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V
          then Real.exp (lam * (f ω - expect p f) - lam ^ 2 * V) else 0) /
        Real.exp (lam * t - lam ^ 2 * V) := by
      have hsub : ∀ ω, (Good ω ∧ t ≤ f ω - expect p f) →
          Real.exp (lam * t - lam ^ 2 * V) ≤
            if (∀ k : Fin m, |condDiff p f k ω| ≤ M) ∧
               (∑ k : Fin m, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V
            then Real.exp (lam * (f ω - expect p f) - lam ^ 2 * V) else 0 := by
        intro ω ⟨hG, hft⟩
        have hok : (∀ k : Fin m, |condDiff p f k ω| ≤ M) ∧
            (∑ k : Fin m, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V :=
          ⟨hbound ω hG, hvar ω hG⟩
        simp only [eq_true hok, ↓reduceIte]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact (probOf_mono hp hsub).trans (markov_probOf hp
        (fun ω => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl) hpos)
    calc probOf p (fun ω => Good ω ∧ t ≤ f ω - expect p f)
        ≤ _ / Real.exp (lam * t - lam ^ 2 * V) := hle
      _ ≤ 1 / Real.exp (lam * t - lam ^ 2 * V) := div_le_div_of_nonneg_right hmgf hpos.le
      _ = Real.exp (-(lam * t - lam ^ 2 * V)) / 1 := by rw [div_one, one_div, Real.exp_neg]
  exact hmarkov.trans (Real.exp_le_exp.mpr (neg_le_neg hexp_ge))

/-- Two-sided Stopped Freedman tail bound with exceptional event `¬ Good`. -/
public theorem freedman_tail {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (M V t : ℝ) (hM : 0 < M) (hV : 0 < V) (ht : 0 ≤ t)
    (Good : (Fin m → Bool) → Prop)
    (hbound : ∀ ω, Good ω → ∀ k, |condDiff p f k ω| ≤ M)
    (hvar : ∀ ω, Good ω → (∑ k, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V) :
    probOf p (fun ω => t ≤ |f ω - expect p f|) ≤
      probOf p (fun ω => ¬ Good ω) + 2 * Real.exp (- min (t ^ 2 / (4 * V)) (t / (2 * M))) := by
  have h1 := freedman_upper hp f M V t hM hV ht Good hbound hvar
  have hneg_diff (k : Fin m) (ω : Fin m → Bool) :
      condDiff p (fun ω' => -f ω') k ω = -condDiff p f k ω := by
    unfold condDiff
    have : (fun ω' : Fin m → Bool =>
        -f (Function.update (fun j => if j < k then ω j else ω' j) k true) -
        -f (Function.update (fun j => if j < k then ω j else ω' j) k false)) =
        fun ω' : Fin m → Bool => (-1 : ℝ) *
          (f (Function.update (fun j => if j < k then ω j else ω' j) k true) -
           f (Function.update (fun j => if j < k then ω j else ω' j) k false)) := by
      funext ω'; ring
    rw [this, expect_mul_const]; ring
  have h2 := freedman_upper hp (fun ω => -f ω) M V t hM hV ht Good
    (fun ω hG k => by rw [hneg_diff, abs_neg]; exact hbound ω hG k)
    (fun ω hG => by simp_rw [hneg_diff, neg_sq]; exact hvar ω hG)
  have hneg_exp : expect p (fun ω => -f ω) = -expect p f := by
    have : (fun ω => -f ω) = fun ω => (-1 : ℝ) * f ω := by funext ω; ring
    rw [this, expect_mul_const]; ring
  have hsub : ∀ ω, t ≤ |f ω - expect p f| →
      (¬ Good ω) ∨ ((Good ω ∧ t ≤ f ω - expect p f) ∨
        (Good ω ∧ t ≤ -f ω - expect p (fun ω => -f ω))) := by
    intro ω habs
    by_cases hG : Good ω
    · right
      rw [hneg_exp]
      rcases le_abs.mp habs with hpos | hneg
      · exact Or.inl ⟨hG, hpos⟩
      · exact Or.inr ⟨hG, by linarith⟩
    · exact Or.inl hG
  calc probOf p (fun ω => t ≤ |f ω - expect p f|)
      ≤ probOf p (fun ω => ¬ Good ω) +
          (probOf p (fun ω => Good ω ∧ t ≤ f ω - expect p f) +
           probOf p (fun ω => Good ω ∧ t ≤ -f ω - expect p (fun ω => -f ω))) :=
        (probOf_mono hp hsub).trans ((probOf_or_le hp _ _).trans
          (add_le_add le_rfl (probOf_or_le hp _ _)))
    _ ≤ probOf p (fun ω => ¬ Good ω) +
          2 * Real.exp (- min (t ^ 2 / (4 * V)) (t / (2 * M))) := by linarith

/-- Simple exponential upper tail (Chernoff bound) for a sum of independent Bernoullis:
using λ = 2 and e^2 - 1 ≤ 7, P(∑_{i ∈ S} X_i ≥ L) ≤ exp(7 μ - 2 L). -/
public theorem chernoff_sum_bool {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (S : Finset (Fin m)) (μ L : ℝ) (hμ : (∑ i ∈ S, p i) ≤ μ) :
    probOf p (fun ω => L ≤ ∑ i ∈ S, if ω i then (1 : ℝ) else 0) ≤
      Real.exp (7 * μ - 2 * L) := by
  have he2 : Real.exp 2 - 1 ≤ 7 := by
    have h1 : Real.exp 1 ≤ 2.72 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hb
      have hle := (abs_le.mp hb).2
      norm_num [Nat.factorial] at hle
      linarith
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hmgf : expect p (fun ω => Real.exp (2 * ∑ i ∈ S, if ω i then (1 : ℝ) else 0)) ≤
      Real.exp (7 * μ) := by
    have hprod (ω : Fin m → Bool) :
        Real.exp (2 * ∑ i ∈ S, if ω i then (1 : ℝ) else 0) =
          ∏ i : Fin m, if i ∈ S then (if ω i then Real.exp 2 else 1) else 1 := by
      rw [mul_sum, Real.exp_sum]
      have h1 : (∏ i ∈ S, Real.exp (2 * if ω i then (1 : ℝ) else 0)) =
          ∏ i ∈ S, if ω i then Real.exp 2 else 1 := by
        apply prod_congr rfl
        intro i _
        cases ω i <;> simp
      rw [h1]
      symm
      rw [← prod_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp]
    simp_rw [hprod]
    have hfact : ∀ (m : ℕ) (p : Fin m → ℝ) (g : Fin m → Bool → ℝ),
        expect p (fun ω => ∏ i : Fin m, g i (ω i)) =
          ∏ i : Fin m, (p i * g i true + (1 - p i) * g i false) := by
      intro m
      induction m with
      | zero => intro p g; unfold expect prob; simp
      | succ m ih =>
        intro p g
        rw [expect_succ, Fin.prod_univ_succ]
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [expect_mul_const, expect_mul_const, ih (p ∘ Fin.succ) (fun j b => g j.succ b)]
        simp only [Function.comp_apply]
        ring
    rw [hfact m p (fun i b => if i ∈ S then (if b then Real.exp 2 else 1) else 1)]
    have hle_prod : (∏ i : Fin m,
        (p i * (if i ∈ S then Real.exp 2 else 1) + (1 - p i) * (if i ∈ S then 1 else 1))) ≤
        ∏ i : Fin m, Real.exp (if i ∈ S then 7 * p i else 0) := by
      have hterm_le (i : Fin m) :
          0 ≤ p i * (if i ∈ S then Real.exp 2 else 1) + (1 - p i) * (if i ∈ S then 1 else 1) ∧
          p i * (if i ∈ S then Real.exp 2 else 1) + (1 - p i) * (if i ∈ S then 1 else 1) ≤
            Real.exp (if i ∈ S then 7 * p i else 0) := by
        split_ifs
        · refine ⟨add_nonneg (mul_nonneg (hp i).1 (Real.exp_pos _).le)
            (mul_nonneg (sub_nonneg.mpr (hp i).2) zero_le_one), ?_⟩
          have h1 : p i * Real.exp 2 + (1 - p i) * 1 = p i * (Real.exp 2 - 1) + 1 := by ring
          rw [h1]
          exact (Real.add_one_le_exp (p i * (Real.exp 2 - 1))).trans
            (Real.exp_le_exp.mpr (by nlinarith [(hp i).1]))
        · exact ⟨by linarith, by simp⟩
      have hind : ∀ t : Finset (Fin m),
          (∏ i ∈ t, (p i * (if i ∈ S then Real.exp 2 else 1) + (1 - p i) * (if i ∈ S then 1 else 1))) ≤
            ∏ i ∈ t, Real.exp (if i ∈ S then 7 * p i else 0) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [prod_insert ha, prod_insert ha]
          exact mul_le_mul (hterm_le a).2 ih
            (prod_nonneg fun i _ => (hterm_le i).1) (Real.exp_pos _).le
      exact hind univ
    refine hle_prod.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp, ← mul_sum]
    linarith
  have hsub : ∀ ω : Fin m → Bool, L ≤ (∑ i ∈ S, if ω i then (1 : ℝ) else 0) →
      Real.exp (2 * L) ≤ Real.exp (2 * ∑ i ∈ S, if ω i then (1 : ℝ) else 0) :=
    fun _ h => Real.exp_le_exp.mpr (by linarith)
  have hmark := (probOf_mono hp hsub).trans (markov_probOf hp
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (2 * L)))
  calc probOf p (fun ω => L ≤ ∑ i ∈ S, if ω i then (1 : ℝ) else 0)
      ≤ Real.exp (7 * μ) / Real.exp (2 * L) :=
        hmark.trans (div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le)
    _ = Real.exp (7 * μ - 2 * L) := (Real.exp_sub _ _).symm

public theorem condExpect_const {m : ℕ} (p : Fin m → ℝ) (c : ℝ) (k : Fin m)
    (ω : Fin m → Bool) : condExpect p (fun _ => c) k ω = c :=
  expect_const p c

public theorem condExpect_add {m : ℕ} (p : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ)
    (k : Fin m) (ω : Fin m → Bool) :
    condExpect p (fun ω' => f ω' + g ω') k ω = condExpect p f k ω + condExpect p g k ω :=
  expect_add p _ _

public theorem condExpect_mul_const {m : ℕ} (p : Fin m → ℝ) (c : ℝ) (f : (Fin m → Bool) → ℝ)
    (k : Fin m) (ω : Fin m → Bool) :
    condExpect p (fun ω' => c * f ω') k ω = c * condExpect p f k ω :=
  expect_mul_const p c _

public theorem condExpect_sum {m : ℕ} {ι : Type*} (s : Finset ι) (p : Fin m → ℝ)
    (f : ι → (Fin m → Bool) → ℝ) (k : Fin m) (ω : Fin m → Bool) :
    condExpect p (fun ω' => ∑ a ∈ s, f a ω') k ω = ∑ a ∈ s, condExpect p (f a) k ω := by
  induction s using Finset.induction_on with
  | empty => simp [condExpect, expect_zero]
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    rw [condExpect_add, ih]

public theorem condExpect_coord {m : ℕ} (p : Fin m → ℝ) (j k : Fin m) (ω : Fin m → Bool) :
    condExpect p (fun ω' => if ω' j then (1 : ℝ) else 0) k ω =
      if j < k then (if ω j then 1 else 0) else p j := by
  unfold condExpect
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte, expect_const]
  · simp only [hjk, ↓reduceIte, expect_coord]

public theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have habs : |-2 * x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h := exp_le_one_add_add_sq habs
  nlinarith

public theorem one_sub_pow_ge_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) (k : ℕ) :
    Real.exp (-2 * (k : ℝ) * x) ≤ (1 - x) ^ k := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hx0 hx1) k
  rw [← Real.exp_natCast_mul] at h
  exact h.trans_eq' (by congr 1; ring)

public theorem one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (-(k : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hx1) h1 k
  rw [← Real.exp_natCast_mul] at h
  exact h.trans_eq (by congr 1; ring)

public theorem one_sub_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) (k : ℕ) :
    1 - (1 - x) ^ k ≤ 2 * (k : ℝ) * x := by
  have h1 := one_sub_pow_ge_exp hx0 hx1 k
  have h2 := Real.add_one_le_exp (-2 * (k : ℝ) * x)
  linarith

public theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
  have h := exp_le_one_add_add_sq habs
  nlinarith

end
end LocalLeave.Nibble
