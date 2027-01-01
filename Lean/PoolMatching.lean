module
public import Auxiliary
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Auxiliary
noncomputable section
variable {V E A X : Type} [Fintype E] [Fintype A]

/-- A matching written in all six orders. If the first vertex is fixed,
the remaining pair is unique up to order. -/
public structure Matching (M : X → X → X → Prop) : Prop where
  flip : ∀ {x y z}, M x y z → M y x z
  swap : ∀ {x y z}, M x y z → M x z y
  unique : ∀ {x y z b c}, M x y z → M x b c → y = b ∨ y = c

namespace Data
variable (D : Data V E A)
variable (M : E ⊕ A → E ⊕ A → E ⊕ A → Prop)

@[expose] public def kept (e i j : E) := M (.inl e) (.inl i) (.inl j)

@[expose] public def missed (v : V) : Finset E :=
  univ.filter fun e => incident D.l D.r e v ∧ ¬∃ y z, M (.inl e) y z

@[expose] public def leftOver (v : V) : Finset E :=
  univ.filter fun e => incident D.l D.r e v ∧ ¬∃ i j, kept M e i j

public theorem restrict_matching (h : Matching M)
    (hs : ∀ x y z, M x y z → 0 < D.weight x y z) :
    Matching (kept M) ∧ ∀ e i j, kept M e i j → 0 < D.f e i j := by
  refine ⟨⟨fun hx => h.flip hx,fun hx => h.swap hx,?_⟩,fun _ _ _ he => hs _ _ _ he⟩
  intro x y z b c hx hy
  exact (h.unique hx hy).imp Sum.inl.inj Sum.inl.inj

private theorem pool_witness (h : Matching M)
    (hs : ∀ x y z, M x y z → 0 < D.weight x y z)
    (v e) (he : e ∈ D.leftOver M v \ D.missed M v) :
    ∃ a b : A, D.c a = v ∧ M (.inr a) (.inl e) (.inr b) := by
  simp only [leftOver,missed,mem_sdiff,mem_filter,mem_univ,true_and] at he
  obtain ⟨⟨hv,hk⟩,hn⟩ := he
  obtain ⟨y,z,hm⟩ := not_not.mp (fun hz => hn ⟨hv,hz⟩)
  have pos := hs _ _ _ hm
  cases y with
  | inl i =>
    cases z with
    | inl j => exact (hk ⟨i,j,hm⟩).elim
    | inr b => simp [weight] at pos
  | inr a =>
    cases z with
    | inl j => simp [weight] at pos
    | inr b =>
      change 0 < D.mix e a b at pos
      have alt : D.c a = v ∨ D.c b = v := by
        unfold mix at pos
        unfold incident at hv
        split at pos <;> grind
      rcases alt with ha|hb
      · exact ⟨a,b,ha,h.flip hm⟩
      · exact ⟨b,a,hb,h.flip (h.swap hm)⟩

public theorem deletion_count (h : Matching M)
    (hs : ∀ x y z, M x y z → 0 < D.weight x y z) (v : V) :
    ((D.leftOver M v).card:ℝ) ≤ (D.missed M v).card + size D.c v := by
  let S := D.leftOver M v \ D.missed M v
  let P := univ.filter fun a => D.c a = v
  have wit (e : S) : ∃ a b : A, D.c a = v ∧ M (.inr a) (.inl e.val) (.inr b) :=
    D.pool_witness M h hs v _ e.property
  choose a b hc hm using wit
  let φ : S → P := fun e => ⟨a e,mem_filter.mpr ⟨mem_univ _,hc e⟩⟩
  have inj : Function.Injective φ := by
    intro i j eq
    have e : a i = a j := congrArg Subtype.val eq
    have hi := hm i
    rw [e] at hi
    rcases h.unique hi (hm j) with he|he
    · exact Subtype.ext (Sum.inl.inj he)
    · cases he
  have k : S.card ≤ P.card := by simpa using Fintype.card_le_of_injective φ inj
  have le : (D.leftOver M v).card ≤ (D.missed M v).card + P.card := by
    have sub : D.leftOver M v ⊆ D.missed M v ∪ S := by
      intro e
      simp [S]
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left k _))
  have eq : size D.c v = (P.card:ℝ) := by
    unfold size P
    rw [← sum_filter]
    simp
  rw [eq]
  exact_mod_cast le

/-- A matching in the multihypergraph yields an integral packing supported
on the original weighted triangles, with the stated finite leave bound. -/
public theorem transfer [Fintype V] (N : ℕ) (h : Matching M)
    (hs : ∀ x y z, M x y z → 0 < D.copies N x y z)
    (allowance : ∀ v, size D.c v ≤ residual D.l D.r D.f v + D.t + 1)
    (B : ℝ) (hB : 0 ≤ B) (miss : ∀ v, ((D.missed M v).card:ℝ) ≤ B)
    (p : ℝ) (hp : 1 ≤ p) :
    Matching (kept M) ∧ (∀ e i j, kept M e i j → 0 < D.f e i j) ∧
    (∑ v, ((D.leftOver M v).card:ℝ)^p)^(1/p) ≤
      (∑ v, residual D.l D.r D.f v ^ p)^(1/p) +
        (Fintype.card V:ℝ)^(1/p)*(B+D.t+1) := by
  have pos (x y z) (m : M x y z) : 0 < D.weight x y z := by
    by_contra! hz
    have ez := le_antisymm hz (D.nonnegative x y z)
    have := hs x y z m
    simp [copies,ez] at this
  obtain ⟨hk,supp⟩ := D.restrict_matching M h pos
  refine ⟨hk,supp,?_⟩
  have ht := D.big
  have ht0 : 0 < D.t := by linarith
  have c : 0 ≤ B+D.t+1 := by positivity
  have point (v) : ((D.leftOver M v).card:ℝ) ≤ residual D.l D.r D.f v + (B+D.t+1) := by
    linarith [D.deletion_count M h pos v,miss v,allowance v]
  have hp0 : 0 < p := by linarith
  refine (Real.rpow_le_rpow (by positivity) (sum_le_sum (fun v _ =>
    Real.rpow_le_rpow (by positivity) (point v) hp0.le)) (by positivity : 0 ≤ 1/p)).trans ?_
  refine (Real.Lp_add_le_of_nonneg univ (f := residual D.l D.r D.f)
    (g := fun _ => B+D.t+1) hp (fun v _ => by
      apply sum_nonneg
      intro e _
      split
      · exact sub_nonneg.mpr (D.cap e)
      · exact le_rfl) (fun _ _ => c)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul c,mul_one_div_cancel hp0.ne',Real.rpow_one]

end Data
end
end LocalLeave.Auxiliary
