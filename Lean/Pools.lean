module
public import Auxiliary
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Auxiliary
noncomputable section
variable {V E A : Type} [Fintype V] [Fintype E] [Fintype A]

/-- Disjoint pools, with exactly the local allowance at each vertex. -/
public abbrev Pools (t : ℕ) (r : V → ℝ) := Σ v, Fin (t + ⌈r v⌉₊)

public theorem pool_size (t : ℕ) (r : V → ℝ) (v : V) :
    size (fun a : Pools t r => a.1) v = (t:ℝ) + ⌈r v⌉₊ := by
  unfold size Pools
  rw [Fintype.sum_sigma]
  have eq (u : V) : (∑ _a : Fin (t+⌈r u⌉₊), if u=v then (1:ℝ) else 0) =
      if u=v then (t:ℝ)+⌈r u⌉₊ else 0 := by
    split <;> simp_all
  simp_rw [eq]
  simp

public theorem vertex_count (t : ℕ) (r : V → ℝ) (n : ℕ)
    (hv : Fintype.card V ≤ n) (he : Fintype.card E ≤ n^2) (ht : t ≤ n)
    (hr : ∀ v, r v ≤ n) :
    Fintype.card (E ⊕ Pools t r) ≤ 3*n^2 := by
  rw [Fintype.card_sum]
  have h : Fintype.card (Pools t r) ≤ n*(n+n) := by
    unfold Pools
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun _ => n+n) fun v _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.add_le_add ht (Nat.ceil_le.mpr (hr v))
    · rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hv
  exact (Nat.add_le_add he h).trans_eq (by ring)

/-- Build the weighted 3-graph from the triangle tensor and graph endpoints.
The caller supplies upper bounds on the two-point marginals and loads. -/
public theorem construct (l r : E → V) (hne : ∀ e, l e ≠ r e)
    (t : ℕ) (ht : 3 ≤ t) (f : E → E → E → ℝ)
    (hn : ∀ e i j, 0 ≤ f e i j)
    (hf : ∀ e i j, f e i j = f i e j)
    (hs : ∀ e i j, f e i j = f e j i)
    (hd : ∀ e i, f e e i = 0)
    (hc : ∀ e, degree f e ≤ 1)
    (hp : ∀ e i, ∑ j, f e i j ≤ 3/(t:ℝ)) :
    ∃ D : Data V E (Pools t (residual l r f)), D.l = l ∧ D.r = r ∧
      D.f = f ∧ D.t = t ∧ (∀ a, D.c a = a.1) ∧
      ∀ v, size D.c v ≤ residual D.l D.r D.f v + D.t + 1 := by
  let R := residual l r f
  let c := fun a : Pools t R => a.1
  have rn (v) : 0 ≤ R v := by
    apply sum_nonneg
    intro e _
    split
    · exact sub_nonneg.mpr (hc e)
    · exact le_rfl
  have eq (v) : size c v = (t:ℝ)+⌈R v⌉₊ := pool_size t R v
  have many (v) : (t:ℝ) ≤ size c v := by rw [eq]; exact le_add_of_nonneg_right (by positivity)
  have room (v) : R v ≤ size c v := by
    rw [eq]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨⟨l,r,hne,c,t,by exact_mod_cast ht,many,f,hn,hf,hs,hd,hc,hp,room⟩,
    rfl,rfl,rfl,rfl,fun _ => rfl,fun v => ?_⟩
  change size c v ≤ R v + t + 1
  rw [eq]
  linarith [Nat.ceil_lt_add_one (rn v)]

omit [Fintype V] in
/-- For D = n^7, the loss in degree is at most D/n^2 = n^5. -/
public theorem Data.degree_window (D : Data V E A) (n : ℕ) (hn : 5 ≤ n)
    (h : Fintype.card (E ⊕ A) ≤ 3*n^2) (x) :
    let d := degree (fun a b c => (D.copies (n^7) a b c:ℝ)) x
    (n:ℝ)^7 - (n:ℝ)^5 ≤ d ∧ d ≤ (n:ℝ)^7 := by
  have h0 : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : (Fintype.card (E ⊕ A):ℝ) ≤ 3*(n:ℝ)^2 := by exact_mod_cast h
  have loss : (Fintype.card (E ⊕ A):ℝ)^2/2 ≤ (n:ℝ)^5 := by
    calc
      _ ≤ (3*(n:ℝ)^2)^2/2 := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h0 (show 0 ≤ (n:ℝ)^4 by positivity),
        show 0 ≤ (n:ℝ)^4 by positivity]
  have H := D.copies_degree (n^7) x
  simp only [Nat.cast_pow] at H
  exact ⟨(sub_le_sub_left loss _).trans H.1,H.2⟩

end
end LocalLeave.Auxiliary
