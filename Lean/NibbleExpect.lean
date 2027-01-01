module
public import Freedman
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Nibble
noncomputable section

/-- A finite 3-uniform multihypergraph on vertex set `X`, represented by a finite
type `E` of edge copies, each carrying three pairwise distinct vertices. -/
public structure Hypergraph3 (X : Type) [Fintype X] where
  E : Type
  [instFintypeE : Fintype E]
  v0 : E → X
  v1 : E → X
  v2 : E → X
  ne01 : ∀ e, v0 e ≠ v1 e
  ne02 : ∀ e, v0 e ≠ v2 e
  ne12 : ∀ e, v1 e ≠ v2 e

attribute [instance] Hypergraph3.instFintypeE

namespace Hypergraph3
variable {X : Type} [Fintype X] (H : Hypergraph3 X)

@[expose] public def mem (e : H.E) (x : X) : Prop :=
  x = H.v0 e ∨ x = H.v1 e ∨ x = H.v2 e

@[expose] public def disj (e₁ e₂ : H.E) : Prop :=
  ∀ x, ¬ (H.mem e₁ x ∧ H.mem e₂ x)

@[expose] public def edgesOn (U : Finset X) : Finset H.E :=
  univ.filter fun e => H.v0 e ∈ U ∧ H.v1 e ∈ U ∧ H.v2 e ∈ U

@[expose] public def degOn (U : Finset X) (x : X) : ℕ :=
  ((H.edgesOn U).filter fun e => H.mem e x).card

@[expose] public def codegOn (U : Finset X) (x y : X) : ℕ :=
  ((H.edgesOn U).filter fun e => H.mem e x ∧ H.mem e y).card

@[expose] public def nbrEdges (U : Finset X) (e : H.E) : Finset H.E :=
  (H.edgesOn U).filter fun f => f ≠ e ∧ ¬ H.disj f e

public theorem mem_of_mem_edgesOn {U : Finset X} {e : H.E} {x : X}
    (he : e ∈ H.edgesOn U) (hx : H.mem e x) : x ∈ U := by
  have h := (mem_filter.mp he).2
  rcases hx with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

public theorem disj_symm {e₁ e₂ : H.E} (h : H.disj e₁ e₂) : H.disj e₂ e₁ :=
  fun x ⟨h2, h1⟩ => h x ⟨h1, h2⟩

public theorem sum_codegOn_eq_two_degOn (U : Finset X) (x : X) :
    (∑ y ∈ U.erase x, H.codegOn U x y) = 2 * H.degOn U x := by
  unfold codegOn degOn
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have h1 (e : H.E) (he : e ∈ H.edgesOn U) :
      (∑ y ∈ U.erase x, if H.mem e x ∧ H.mem e y then 1 else 0) =
        if H.mem e x then 2 else 0 := by
    by_cases hx : H.mem e x
    · simp only [hx, true_and, ↓reduceIte]
      have hset : (U.erase x).filter (fun y => H.mem e y) =
          ({H.v0 e, H.v1 e, H.v2 e} : Finset X).erase x := by
        ext y
        rw [mem_filter, mem_erase, mem_erase]
        simp only [mem_insert, mem_singleton, mem]
        constructor
        · rintro ⟨⟨hne, _⟩, hy⟩; exact ⟨hne, hy⟩
        · rintro ⟨hne, hy⟩; exact ⟨⟨hne, H.mem_of_mem_edgesOn he hy⟩, hy⟩
      rw [← sum_filter, hset, sum_const, smul_eq_mul, mul_one]
      have hc3 : ({H.v0 e, H.v1 e, H.v2 e} : Finset X).card = 3 := by
        rw [card_insert_of_notMem (by simp [H.ne01 e, H.ne02 e]),
          card_insert_of_notMem (by simp [H.ne12 e]), card_singleton]
      have hxmem : x ∈ ({H.v0 e, H.v1 e, H.v2 e} : Finset X) := by
        simpa [mem] using hx
      rw [card_erase_of_mem hxmem, hc3]
    · simp [hx]
  rw [sum_congr rfl h1]
  have h2 : (∑ e ∈ H.edgesOn U, if H.mem e x then 2 else 0) =
      2 * (∑ e ∈ H.edgesOn U, if H.mem e x then 1 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e _; split_ifs <;> ring
  exact h2

public theorem nbrEdges_card_upper (U : Finset X) (e : H.E) :
    (H.nbrEdges U e).card ≤
      H.degOn U (H.v0 e) + H.degOn U (H.v1 e) + H.degOn U (H.v2 e) := by
  let S0 := (H.edgesOn U).filter fun f => H.mem f (H.v0 e)
  let S1 := (H.edgesOn U).filter fun f => H.mem f (H.v1 e)
  let S2 := (H.edgesOn U).filter fun f => H.mem f (H.v2 e)
  have hsub : H.nbrEdges U e ⊆ S0 ∪ (S1 ∪ S2) := by
    intro f hf
    simp only [nbrEdges, mem_filter] at hf
    have hnd : ∃ x, H.mem f x ∧ H.mem e x := by
      by_contra hall; push Not at hall; exact hf.2.2 (fun x ⟨h1, h2⟩ => hall x h1 h2)
    obtain ⟨x, hfx, hex⟩ := hnd
    simp only [S0, S1, S2, mem_union, mem_filter]
    rcases hex with rfl | rfl | rfl
    · exact Or.inl ⟨hf.1, hfx⟩
    · exact Or.inr (Or.inl ⟨hf.1, hfx⟩)
    · exact Or.inr (Or.inr ⟨hf.1, hfx⟩)
  calc (H.nbrEdges U e).card
      ≤ (S0 ∪ (S1 ∪ S2)).card := card_le_card hsub
    _ ≤ S0.card + (S1 ∪ S2).card := card_union_le _ _
    _ ≤ S0.card + (S1.card + S2.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ = H.degOn U (H.v0 e) + H.degOn U (H.v1 e) + H.degOn U (H.v2 e) := by
        dsimp only [S0, S1, S2]; unfold degOn; omega

public theorem nbrEdges_card_lower (U : Finset X) (e : H.E) :
    H.degOn U (H.v0 e) + H.degOn U (H.v1 e) + H.degOn U (H.v2 e) ≤
      (H.nbrEdges U e).card + H.codegOn U (H.v0 e) (H.v1 e) +
        H.codegOn U (H.v1 e) (H.v2 e) + H.codegOn U (H.v2 e) (H.v0 e) := by
  unfold degOn codegOn nbrEdges
  simp_rw [card_eq_sum_ones, sum_filter]
  have hpt (f : H.E) (_ : f ∈ H.edgesOn U) :
      (if H.mem f (H.v0 e) then 1 else 0) +
      (if H.mem f (H.v1 e) then 1 else 0) +
      (if H.mem f (H.v2 e) then 1 else 0) ≤
      (if f ≠ e ∧ ¬ H.disj f e then 1 else 0) +
      (if H.mem f (H.v0 e) ∧ H.mem f (H.v1 e) then 1 else 0) +
      (if H.mem f (H.v1 e) ∧ H.mem f (H.v2 e) then 1 else 0) +
      (if H.mem f (H.v2 e) ∧ H.mem f (H.v0 e) then 1 else 0) := by
    by_cases h0 : H.mem f (H.v0 e) <;>
      by_cases h1 : H.mem f (H.v1 e) <;>
      by_cases h2 : H.mem f (H.v2 e)
    · simp only [h0, h1, h2, and_self, ↓reduceIte]; omega
    · simp only [h0, h1, h2, and_self, and_false, false_and, ↓reduceIte]
      have hne : f ≠ e := by rintro rfl; exact h2 (Or.inr (Or.inr rfl))
      have hnd : ¬ H.disj f e := fun hd => hd (H.v0 e) ⟨h0, Or.inl rfl⟩
      simp [hne, hnd]
    · simp only [h0, h1, h2, and_self, and_false, false_and, ↓reduceIte]
      have hne : f ≠ e := by rintro rfl; exact h1 (Or.inr (Or.inl rfl))
      have hnd : ¬ H.disj f e := fun hd => hd (H.v0 e) ⟨h0, Or.inl rfl⟩
      simp [hne, hnd]
    · simp only [h0, h1, h2, and_false, false_and, ↓reduceIte]
      have hne : f ≠ e := by rintro rfl; exact h1 (Or.inr (Or.inl rfl))
      have hnd : ¬ H.disj f e := fun hd => hd (H.v0 e) ⟨h0, Or.inl rfl⟩
      simp [hne, hnd]
    · simp only [h0, h1, h2, and_self, and_false, false_and, ↓reduceIte]
      have hne : f ≠ e := by rintro rfl; exact h0 (Or.inl rfl)
      have hnd : ¬ H.disj f e := fun hd => hd (H.v1 e) ⟨h1, Or.inr (Or.inl rfl)⟩
      simp [hne, hnd]
    · simp only [h0, h1, h2, and_false, false_and, ↓reduceIte]
      have hne : f ≠ e := by rintro rfl; exact h0 (Or.inl rfl)
      have hnd : ¬ H.disj f e := fun hd => hd (H.v1 e) ⟨h1, Or.inr (Or.inl rfl)⟩
      simp [hne, hnd]
    · simp only [h0, h1, h2, and_false, false_and, ↓reduceIte]
      have hne : f ≠ e := by rintro rfl; exact h0 (Or.inl rfl)
      have hnd : ¬ H.disj f e := fun hd => hd (H.v2 e) ⟨h2, Or.inr (Or.inr rfl)⟩
      simp [hne, hnd]
    · simp [h0, h1, h2]
  have hsum := sum_le_sum hpt
  simp only [sum_add_distrib] at hsum
  exact hsum

public theorem nbrEdges_inter_card_le (U : Finset X) {D2 : ℝ}
    (hcodeg : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (H.codegOn U x y : ℝ) ≤ D2)
    {e₁ e₂ : H.E} (he₁ : e₁ ∈ H.edgesOn U) (he₂ : e₂ ∈ H.edgesOn U) (hd : H.disj e₁ e₂) :
    ((H.nbrEdges U e₁ ∩ H.nbrEdges U e₂).card : ℝ) ≤ 9 * D2 := by
  let A : Finset X := {H.v0 e₁, H.v1 e₁, H.v2 e₁}
  let B : Finset X := {H.v0 e₂, H.v1 e₂, H.v2 e₂}
  have hsub : H.nbrEdges U e₁ ∩ H.nbrEdges U e₂ ⊆
      (A ×ˢ B).biUnion (fun p => (H.edgesOn U).filter fun f => H.mem f p.1 ∧ H.mem f p.2) := by
    intro f hf
    simp only [mem_inter, nbrEdges, mem_filter] at hf
    have hex1 : ∃ a, H.mem f a ∧ H.mem e₁ a := by
      by_contra h; push Not at h; exact hf.1.2.2 (fun a ⟨h1, h2⟩ => h a h1 h2)
    have hex2 : ∃ b, H.mem f b ∧ H.mem e₂ b := by
      by_contra h; push Not at h; exact hf.2.2.2 (fun b ⟨h1, h2⟩ => h b h1 h2)
    obtain ⟨a, hfa, hea⟩ := hex1
    obtain ⟨b, hfb, heb⟩ := hex2
    exact mem_biUnion.mpr ⟨(a, b), mem_product.mpr ⟨by simpa [A, mem] using hea,
      by simpa [B, mem] using heb⟩, mem_filter.mpr ⟨hf.1.1, hfa, hfb⟩⟩
  have hnat : (H.nbrEdges U e₁ ∩ H.nbrEdges U e₂).card ≤
      ∑ p ∈ A ×ˢ B, H.codegOn U p.1 p.2 :=
    (card_le_card hsub).trans card_biUnion_le
  have hcast : ((H.nbrEdges U e₁ ∩ H.nbrEdges U e₂).card : ℝ) ≤
      ∑ p ∈ A ×ˢ B, (H.codegOn U p.1 p.2 : ℝ) := by exact_mod_cast hnat
  have hterm (p : X × X) (hp : p ∈ A ×ˢ B) : (H.codegOn U p.1 p.2 : ℝ) ≤ D2 := by
    have ⟨hp1, hp2⟩ := mem_product.mp hp
    have hm1 : H.mem e₁ p.1 := by simpa [A, mem] using hp1
    have hm2 : H.mem e₂ p.2 := by simpa [B, mem] using hp2
    have hne : p.1 ≠ p.2 := fun heq => hd p.1 ⟨hm1, heq ▸ hm2⟩
    exact hcodeg p.1 (H.mem_of_mem_edgesOn he₁ hm1) p.2 (H.mem_of_mem_edgesOn he₂ hm2) hne
  have hcardAB : ((A ×ˢ B).card : ℝ) ≤ 9 := by
    have hA : A.card ≤ 3 := by
      calc A.card ≤ ({H.v1 e₁, H.v2 e₁} : Finset X).card + 1 := card_insert_le _ _
        _ ≤ ({H.v2 e₁} : Finset X).card + 1 + 1 := by linarith [card_insert_le (H.v1 e₁) {H.v2 e₁}]
        _ = 3 := by simp
    have hB : B.card ≤ 3 := by
      calc B.card ≤ ({H.v1 e₂, H.v2 e₂} : Finset X).card + 1 := card_insert_le _ _
        _ ≤ ({H.v2 e₂} : Finset X).card + 1 + 1 := by linarith [card_insert_le (H.v1 e₂) {H.v2 e₂}]
        _ = 3 := by simp
    have hprod : (A ×ˢ B).card ≤ 9 := by rw [card_product]; nlinarith
    exact_mod_cast hprod
  have hD2_nn : 0 ≤ D2 := by
    have hne : H.v0 e₁ ≠ H.v0 e₂ := fun heq => hd (H.v0 e₁) ⟨Or.inl rfl, heq ▸ Or.inl rfl⟩
    exact (Nat.cast_nonneg _).trans
      (hcodeg _ (H.mem_of_mem_edgesOn he₁ (Or.inl rfl)) _ (H.mem_of_mem_edgesOn he₂ (Or.inl rfl)) hne)
  calc ((H.nbrEdges U e₁ ∩ H.nbrEdges U e₂).card : ℝ)
      ≤ ∑ p ∈ A ×ˢ B, (H.codegOn U p.1 p.2 : ℝ) := hcast
    _ ≤ ∑ _p ∈ A ×ˢ B, D2 := sum_le_sum hterm
    _ = ((A ×ˢ B).card : ℝ) * D2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 9 * D2 := mul_le_mul_of_nonneg_right hcardAB hD2_nn

end Hypergraph3

/-- Parameters and enumerations for one non-wasteful nibble round on surviving set `U`. -/
public structure RoundCtx {X : Type} [Fintype X] (H : Hypergraph3 X) (U : Finset X) where
  D : ℝ
  D2 : ℝ
  ε : ℝ
  hD : 1 ≤ D
  hD2_nn : 0 ≤ D2
  hε0 : 0 ≤ ε
  hε : ε ≤ 1 / 10
  hD2 : D2 ≤ D / 100
  hdeg : ∀ x ∈ U, (1 - ε) * D ≤ (H.degOn U x : ℝ) ∧ (H.degOn U x : ℝ) ≤ (1 + ε) * D
  hcodeg : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (H.codegOn U x y : ℝ) ≤ D2
  eEnum : Fin (H.edgesOn U).card ≃ { e : H.E // e ∈ H.edgesOn U }
  uEnum : Fin U.card ≃ { x : X // x ∈ U }

namespace RoundCtx
variable {X : Type} [Fintype X] {H : Hypergraph3 X} {U : Finset X} (C : RoundCtx H U)

public abbrev mE (_C : RoundCtx H U) : ℕ := (H.edgesOn U).card
public abbrev mU (_C : RoundCtx H U) : ℕ := U.card
public abbrev mTot (C : RoundCtx H U) : ℕ := C.mE + C.mU

@[expose] public def θ (_C : RoundCtx H U) : ℝ := 1 / 10
@[expose] public def pE (C : RoundCtx H U) : ℝ := C.θ / C.D

public theorem pE_bounds : 0 ≤ C.pE ∧ C.pE ≤ 1 / 10 := by
  have hDpos : 0 < C.D := by linarith [C.hD]
  unfold pE θ
  exact ⟨by positivity, div_le_self (by norm_num) C.hD⟩

@[expose] public def edge (j : Fin C.mE) : H.E := (C.eEnum j).1
@[expose] public def vert (i : Fin C.mU) : X := (C.uEnum i).1

public theorem edge_mem (j : Fin C.mE) : C.edge j ∈ H.edgesOn U := (C.eEnum j).2
public theorem vert_mem (i : Fin C.mU) : C.vert i ∈ U := (C.uEnum i).2

@[expose] public def pEdge (j : Fin C.mE) : ℝ :=
  C.pE * (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card

@[expose] public def pCov (x : X) : ℝ :=
  ∑ j : Fin C.mE, if H.mem (C.edge j) x then C.pEdge j else 0

@[expose] public def pMax : ℝ :=
  if h : U.Nonempty then (U.image C.pCov).max' (h.image _) else 0

@[expose] public def qMin : ℝ := 1 - C.pMax

@[expose] public def wProb (i : Fin C.mU) : ℝ :=
  (C.pMax - C.pCov (C.vert i)) / (1 - C.pCov (C.vert i))

@[expose] public def probVec : Fin C.mTot → ℝ :=
  Fin.addCases (fun _ => C.pE) C.wProb

@[expose] public def inR (ω : Fin C.mTot → Bool) (j : Fin C.mE) : Prop :=
  ω (Fin.castAdd C.mU j) = true

@[expose] public def inW (ω : Fin C.mTot → Bool) (i : Fin C.mU) : Prop :=
  ω (Fin.natAdd C.mE i) = true

@[expose] public def inM (ω : Fin C.mTot → Bool) (j : Fin C.mE) : Prop :=
  C.inR ω j ∧ ∀ j' : Fin C.mE, j' ≠ j → ¬ H.disj (C.edge j') (C.edge j) → ¬ C.inR ω j'

@[expose] public def coveredM (ω : Fin C.mTot → Bool) (x : X) : Prop :=
  ∃ j : Fin C.mE, C.inM ω j ∧ H.mem (C.edge j) x

@[expose] public def survives (ω : Fin C.mTot → Bool) (i : Fin C.mU) : Prop :=
  ¬ C.coveredM ω (C.vert i) ∧ ¬ C.inW ω i

/-- Indicator of survival for an arbitrary vertex `x ∈ U` (0 if `x ∉ U`). -/
@[expose] public def survInd (ω : Fin C.mTot → Bool) (x : X) : ℝ :=
  if hx : x ∈ U then (if C.survives ω (C.uEnum.symm ⟨x, hx⟩) then 1 else 0) else 0

/-- New surviving degree of `x` in `H[U'(ω)]` (counting edges `{x,y,z}` with `y, z ∈ U'(ω)`). -/
@[expose] public def newDeg (x : X) (ω : Fin C.mTot → Bool) : ℝ :=
  ∑ j : Fin C.mE,
    if H.mem (C.edge j) x then
      (if (∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1) then 1 else 0)
    else 0

/-- Number of surviving vertices of star `S ⊆ X` in `U'(ω)`. -/
@[expose] public def starSurv (S : Finset X) (ω : Fin C.mTot → Bool) : ℝ :=
  ∑ i : Fin C.mU, if C.vert i ∈ S ∧ C.survives ω i then 1 else 0

/-- Number of vertices of star `S` placed in the waste set `W(ω)`. -/
@[expose] public def starWaste (S : Finset X) (ω : Fin C.mTot → Bool) : ℝ :=
  ∑ i : Fin C.mU, if C.vert i ∈ S ∧ C.inW ω i then 1 else 0

public theorem inM_disj {ω : Fin C.mTot → Bool} {j₁ j₂ : Fin C.mE}
    (h1 : C.inM ω j₁) (h2 : C.inM ω j₂) (hne : j₁ ≠ j₂) :
    H.disj (C.edge j₁) (C.edge j₂) := by
  by_contra hnd
  exact h2.2 j₁ hne hnd h1.1

public theorem pEdge_nonneg (j : Fin C.mE) : 0 ≤ C.pEdge j := by
  unfold pEdge
  exact mul_nonneg C.pE_bounds.1 (pow_nonneg (by linarith [C.pE_bounds.2]) _)

public theorem pEdge_le_pE (j : Fin C.mE) : C.pEdge j ≤ C.pE := by
  unfold pEdge
  have h1 : (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card ≤ 1 :=
    pow_le_one₀ (by linarith [C.pE_bounds.2]) (by linarith [C.pE_bounds.1])
  exact (mul_le_mul_of_nonneg_left h1 C.pE_bounds.1).trans_eq (mul_one _)

private theorem sum_edges_mem (x : X) :
    (∑ j : Fin C.mE, if H.mem (C.edge j) x then (1 : ℝ) else 0) = (H.degOn U x : ℝ) := by
  unfold Hypergraph3.degOn
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply Finset.card_bij (fun j _ => C.edge j)
  · intro j hj
    exact mem_filter.mpr ⟨C.edge_mem j, (mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ heq
    exact C.eEnum.injective (Subtype.ext heq)
  · intro e he
    have ⟨heU, hmem⟩ := mem_filter.mp he
    refine ⟨C.eEnum.symm ⟨e, heU⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [edge, Equiv.apply_symm_apply]; exact hmem
    · simp only [edge, Equiv.apply_symm_apply]

public theorem pCov_nonneg (x : X) : 0 ≤ C.pCov x :=
  sum_nonneg fun j _ => by split_ifs; exact C.pEdge_nonneg j; exact le_rfl

public theorem pCov_le_eleven_hundredths {x : X} (hx : x ∈ U) :
    C.pCov x ≤ 11 / 100 := by
  have h1 : C.pCov x ≤ (H.degOn U x : ℝ) * C.pE := by
    unfold pCov
    calc (∑ j : Fin C.mE, if H.mem (C.edge j) x then C.pEdge j else 0)
        ≤ ∑ j : Fin C.mE, if H.mem (C.edge j) x then C.pE else 0 :=
          sum_le_sum fun j _ => by split_ifs; exact C.pEdge_le_pE j; exact le_rfl
      _ = (∑ j : Fin C.mE, if H.mem (C.edge j) x then (1 : ℝ) else 0) * C.pE := by
          rw [sum_mul]; apply sum_congr rfl; intro j _; split_ifs <;> ring
      _ = (H.degOn U x : ℝ) * C.pE := by rw [C.sum_edges_mem]
  have hdeg := (C.hdeg x hx).2
  have hDpos : 0 < C.D := by linarith [C.hD]
  have h2 : (H.degOn U x : ℝ) * C.pE ≤ (1 + C.ε) * C.θ := by
    unfold pE
    have := mul_le_mul_of_nonneg_right hdeg (show 0 ≤ C.θ / C.D by unfold θ; positivity)
    calc (H.degOn U x : ℝ) * (C.θ / C.D)
        ≤ (1 + C.ε) * C.D * (C.θ / C.D) := this
      _ = (1 + C.ε) * C.θ := by field_simp
  have h3 : (1 + C.ε) * C.θ ≤ 11 / 100 := by unfold θ; linarith [C.hε]
  exact h1.trans (h2.trans h3)

public theorem pCov_ge_three_hundredths {x : X} (hx : x ∈ U) :
    3 / 100 ≤ C.pCov x := by
  have hDpos : 0 < C.D := by linarith [C.hD]
  have hpow (j : Fin C.mE) : (34 / 100 : ℝ) ≤ (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card := by
    have hcard : ((H.nbrEdges U (C.edge j)).card : ℝ) ≤ 3 * (1 + C.ε) * C.D := by
      have hu : ((H.nbrEdges U (C.edge j)).card : ℝ) ≤
          (H.degOn U (H.v0 (C.edge j)) : ℝ) + (H.degOn U (H.v1 (C.edge j)) : ℝ) +
            (H.degOn U (H.v2 (C.edge j)) : ℝ) := by exact_mod_cast H.nbrEdges_card_upper U (C.edge j)
      have h0 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl))).2
      have h1 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl)))).2
      have h2 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl)))).2
      linarith
    have hge := one_sub_pow_ge_exp C.pE_bounds.1 (by linarith [C.pE_bounds.2])
      (H.nbrEdges U (C.edge j)).card
    have hexp_ge : (-66 / 100 : ℝ) ≤ -2 * ((H.nbrEdges U (C.edge j)).card : ℝ) * C.pE := by
      have hp : 0 ≤ C.pE := C.pE_bounds.1
      have hmul : 2 * ((H.nbrEdges U (C.edge j)).card : ℝ) * C.pE ≤ 6 * (1 + C.ε) * C.θ := by
        unfold pE
        have h1 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * (C.θ / C.D) by unfold θ; positivity)
        have h2 : 3 * (1 + C.ε) * C.D * (2 * (C.θ / C.D)) = 6 * (1 + C.ε) * C.θ := by field_simp; ring
        linarith
      unfold θ at hmul
      linarith [C.hε]
    have h1 := Real.add_one_le_exp (-66 / 100 : ℝ)
    have h2 : Real.exp (-66 / 100) ≤ Real.exp (-2 * ((H.nbrEdges U (C.edge j)).card : ℝ) * C.pE) :=
      Real.exp_le_exp.mpr hexp_ge
    linarith
  have h1 : (H.degOn U x : ℝ) * (C.pE * (34 / 100)) ≤ C.pCov x := by
    unfold pCov pEdge
    calc (H.degOn U x : ℝ) * (C.pE * (34 / 100))
        = (∑ j : Fin C.mE, if H.mem (C.edge j) x then (1 : ℝ) else 0) * (C.pE * (34 / 100)) := by
            rw [C.sum_edges_mem]
      _ = ∑ j : Fin C.mE, if H.mem (C.edge j) x then C.pE * (34 / 100) else 0 := by
            rw [sum_mul]; apply sum_congr rfl; intro j _; split_ifs <;> ring
      _ ≤ ∑ j : Fin C.mE, if H.mem (C.edge j) x then
            C.pE * (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card else 0 :=
            sum_le_sum fun j _ => by
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hpow j) C.pE_bounds.1
              · exact le_rfl
  have hdeg := (C.hdeg x hx).1
  have h2 : (1 - C.ε) * C.θ * (34 / 100) ≤ (H.degOn U x : ℝ) * (C.pE * (34 / 100)) := by
    unfold pE
    have hmul := mul_le_mul_of_nonneg_right hdeg (show 0 ≤ C.θ / C.D * (34 / 100) by unfold θ; positivity)
    have heq : (1 - C.ε) * C.D * (C.θ / C.D * (34 / 100)) = (1 - C.ε) * C.θ * (34 / 100) := by
      field_simp
    linarith
  have h3 : (3 / 100 : ℝ) ≤ (1 - C.ε) * C.θ * (34 / 100) := by unfold θ; linarith [C.hε]
  linarith

public theorem pCov_le_pMax {x : X} (hx : x ∈ U) : C.pCov x ≤ C.pMax := by
  have hne : U.Nonempty := ⟨x, hx⟩
  unfold pMax
  simp only [hne, ↓reduceDIte]
  exact le_max' _ _ (mem_image_of_mem C.pCov hx)

public theorem qMin_bounds (hne : U.Nonempty) :
    4 / 5 ≤ C.qMin ∧ C.qMin ≤ 97 / 100 := by
  have hne_im : (U.image C.pCov).Nonempty := hne.image C.pCov
  have hpMax_eq : C.pMax = (U.image C.pCov).max' hne_im := by
    unfold pMax; simp only [hne, ↓reduceDIte]
  unfold qMin
  rw [hpMax_eq]
  obtain ⟨x₀, hx₀⟩ := hne
  have hmax_le : (U.image C.pCov).max' hne_im ≤ 11 / 100 := by
    apply max'_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact C.pCov_le_eleven_hundredths hx
  have hmax_ge : 3 / 100 ≤ (U.image C.pCov).max' hne_im :=
    (C.pCov_ge_three_hundredths hx₀).trans (le_max' _ _ (mem_image_of_mem _ hx₀))
  constructor <;> linarith

public theorem pCov_diff_le {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    C.pCov y - C.pCov x ≤ 4 / 10 * C.ε + 1 / 10 * (C.D2 / C.D) := by
  have hDpos : 0 < C.D := by linarith [C.hD]
  have hlo (j : Fin C.mE) :
      3 * (1 - C.ε) * C.D - 3 * C.D2 ≤ ((H.nbrEdges U (C.edge j)).card : ℝ) := by
    have hlow : (H.degOn U (H.v0 (C.edge j)) : ℝ) + (H.degOn U (H.v1 (C.edge j)) : ℝ) +
        (H.degOn U (H.v2 (C.edge j)) : ℝ) ≤
        ((H.nbrEdges U (C.edge j)).card : ℝ) + (H.codegOn U (H.v0 (C.edge j)) (H.v1 (C.edge j)) : ℝ) +
          (H.codegOn U (H.v1 (C.edge j)) (H.v2 (C.edge j)) : ℝ) +
          (H.codegOn U (H.v2 (C.edge j)) (H.v0 (C.edge j)) : ℝ) := by
      exact_mod_cast H.nbrEdges_card_lower U (C.edge j)
    have hd0 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl))).1
    have hd1 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl)))).1
    have hd2 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl)))).1
    have hc01 := C.hcodeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl))
      _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl))) (H.ne01 _)
    have hc12 := C.hcodeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl)))
      _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl))) (H.ne12 _)
    have hc20 := C.hcodeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl)))
      _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl)) (H.ne02 _).symm
    linarith
  have hhi (j : Fin C.mE) : ((H.nbrEdges U (C.edge j)).card : ℝ) ≤ 3 * (1 + C.ε) * C.D := by
    have hup : ((H.nbrEdges U (C.edge j)).card : ℝ) ≤
        (H.degOn U (H.v0 (C.edge j)) : ℝ) + (H.degOn U (H.v1 (C.edge j)) : ℝ) +
          (H.degOn U (H.v2 (C.edge j)) : ℝ) := by
      exact_mod_cast H.nbrEdges_card_upper U (C.edge j)
    have hd0 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl))).2
    have hd1 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl)))).2
    have hd2 := (C.hdeg _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl)))).2
    linarith
  by_cases hE : (univ : Finset (Fin C.mE)).Nonempty
  · let Fpow : Finset ℝ := univ.image fun j : Fin C.mE => (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card
    have hFne : Fpow.Nonempty := hE.image _
    let M := Fpow.max' hFne
    let m := Fpow.min' hFne
    obtain ⟨jM, _, hjM⟩ := mem_image.mp (max'_mem Fpow hFne)
    obtain ⟨jm, _, hjm⟩ := mem_image.mp (min'_mem Fpow hFne)
    have hM1 : M ≤ 1 := by
      dsimp only [M]; rw [← hjM]
      exact pow_le_one₀ (by linarith [C.pE_bounds.2]) (by linarith [C.pE_bounds.1])
    have hm0 : 0 ≤ m := by
      dsimp only [m]; rw [← hjm]
      exact pow_nonneg (by linarith [C.pE_bounds.2]) _
    have hmM : m ≤ M := min'_le Fpow _ (max'_mem Fpow hFne)
    have hgap : M - m ≤ 12 * C.θ * C.ε + 6 * C.θ * (C.D2 / C.D) := by
      dsimp only [M, m]; rw [← hjM, ← hjm]
      let nM := (H.nbrEdges U (C.edge jM)).card
      let nm := (H.nbrEdges U (C.edge jm)).card
      by_cases hle : nM ≤ nm
      · have hfac : (1 - C.pE) ^ nM - (1 - C.pE) ^ nm =
            (1 - C.pE) ^ nM * (1 - (1 - C.pE) ^ (nm - nM)) := by
          rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hle]
        rw [hfac]
        have h1 : (1 - C.pE) ^ nM ≤ 1 :=
          pow_le_one₀ (by linarith [C.pE_bounds.2]) (by linarith [C.pE_bounds.1])
        have h2 : 0 ≤ 1 - (1 - C.pE) ^ (nm - nM) :=
          sub_nonneg.mpr (pow_le_one₀ (by linarith [C.pE_bounds.2]) (by linarith [C.pE_bounds.1]))
        have h3 := one_sub_one_sub_pow_le C.pE_bounds.1 (by linarith [C.pE_bounds.2]) (nm - nM)
        have hdiff_n : ((nm - nM : ℕ) : ℝ) ≤ 6 * C.ε * C.D + 3 * C.D2 := by
          rw [Nat.cast_sub hle]
          linarith [hhi jm, hlo jM]
        have hmul : 2 * ((nm - nM : ℕ) : ℝ) * C.pE ≤ 12 * C.θ * C.ε + 6 * C.θ * (C.D2 / C.D) := by
          unfold pE
          have hm1 := mul_le_mul_of_nonneg_right hdiff_n (show 0 ≤ 2 * (C.θ / C.D) by unfold θ; positivity)
          have heq : (6 * C.ε * C.D + 3 * C.D2) * (2 * (C.θ / C.D)) =
              12 * C.θ * C.ε + 6 * C.θ * (C.D2 / C.D) := by field_simp; ring
          linarith
        nlinarith
      · have hge : nm ≤ nM := by omega
        have hpow_le : (1 - C.pE) ^ nM ≤ (1 - C.pE) ^ nm :=
          pow_le_pow_of_le_one (by linarith [C.pE_bounds.2]) (by linarith [C.pE_bounds.1]) hge
        have hnn : 0 ≤ 12 * C.θ * C.ε + 6 * C.θ * (C.D2 / C.D) := by
          unfold θ; have := C.hε0; have := C.hD2_nn; positivity
        linarith
    have hy_le : C.pCov y ≤ C.θ * (1 + C.ε) * M := by
      have h1 : C.pCov y ≤ (H.degOn U y : ℝ) * (C.pE * M) := by
        unfold pCov pEdge
        calc (∑ j : Fin C.mE, if H.mem (C.edge j) y then
              C.pE * (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card else 0)
            ≤ ∑ j : Fin C.mE, if H.mem (C.edge j) y then C.pE * M else 0 :=
              sum_le_sum fun j _ => by
                split_ifs
                · exact mul_le_mul_of_nonneg_left (le_max' Fpow _ (mem_image_of_mem _ (mem_univ j))) C.pE_bounds.1
                · exact le_rfl
          _ = (H.degOn U y : ℝ) * (C.pE * M) := by
              rw [← C.sum_edges_mem y, sum_mul]
              apply sum_congr rfl; intro j _; split_ifs <;> ring
      have h2 := mul_le_mul_of_nonneg_right (C.hdeg y hy).2
        (mul_nonneg C.pE_bounds.1 (hm0.trans hmM))
      have heq : (1 + C.ε) * C.D * (C.pE * M) = C.θ * (1 + C.ε) * M := by
        unfold pE; field_simp
      linarith
    have hx_ge : C.θ * (1 - C.ε) * m ≤ C.pCov x := by
      have h1 : (H.degOn U x : ℝ) * (C.pE * m) ≤ C.pCov x := by
        unfold pCov pEdge
        calc (H.degOn U x : ℝ) * (C.pE * m)
            = ∑ j : Fin C.mE, if H.mem (C.edge j) x then C.pE * m else 0 := by
              rw [← C.sum_edges_mem x, sum_mul]
              apply sum_congr rfl; intro j _; split_ifs <;> ring
          _ ≤ ∑ j : Fin C.mE, if H.mem (C.edge j) x then
              C.pE * (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card else 0 :=
              sum_le_sum fun j _ => by
                split_ifs
                · exact mul_le_mul_of_nonneg_left (min'_le Fpow _ (mem_image_of_mem _ (mem_univ j))) C.pE_bounds.1
                · exact le_rfl
      have h2 := mul_le_mul_of_nonneg_right (C.hdeg x hx).1 (mul_nonneg C.pE_bounds.1 hm0)
      have heq : (1 - C.ε) * C.D * (C.pE * m) = C.θ * (1 - C.ε) * m := by
        unfold pE; field_simp
      linarith
    have hdiff_id : C.θ * (1 + C.ε) * M - C.θ * (1 - C.ε) * m =
        C.θ * (1 + C.ε) * (M - m) + 2 * C.θ * C.ε * m := by ring
    have hθ : C.θ = 1 / 10 := rfl
    have hε0 := C.hε0
    have hε1 := C.hε
    have hD2nn := C.hD2_nn
    have h1 : C.θ * (1 + C.ε) * (M - m) ≤
        (11 / 100 : ℝ) * (12 * (1 / 10) * C.ε + 6 * (1 / 10) * (C.D2 / C.D)) := by
      rw [hθ] at hgap ⊢
      have hnn : 0 ≤ M - m := sub_nonneg.mpr hmM
      have ha : (1 / 10 : ℝ) * (1 + C.ε) ≤ 11 / 100 := by linarith
      nlinarith
    have h2 : 2 * C.θ * C.ε * m ≤ 2 / 10 * C.ε := by
      rw [hθ]; nlinarith
    nlinarith
  · have hemp : (univ : Finset (Fin C.mE)) = ∅ := not_nonempty_iff_eq_empty.mp hE
    have h0 : ∀ z, C.pCov z = 0 := fun z => by unfold pCov; rw [hemp, sum_empty]
    rw [h0 y, h0 x, sub_self]
    have := C.hε0; have := C.hD2_nn; positivity

public theorem wProb_bounds (i : Fin C.mU) :
    0 ≤ C.wProb i ∧ C.wProb i ≤ C.ε + C.D2 / C.D := by
  have hx := C.vert_mem i
  have hne : U.Nonempty := ⟨C.vert i, hx⟩
  have hden : 4 / 5 ≤ 1 - C.pCov (C.vert i) := by
    linarith [C.pCov_le_eleven_hundredths hx]
  have hnum_nn : 0 ≤ C.pMax - C.pCov (C.vert i) := sub_nonneg.mpr (C.pCov_le_pMax hx)
  refine ⟨div_nonneg hnum_nn (by linarith), ?_⟩
  obtain ⟨y, hy, hyEq⟩ := mem_image.mp (max'_mem (U.image C.pCov) (hne.image _))
  have hpMax_eq : C.pMax = C.pCov y := by
    unfold pMax
    simp only [hne, ↓reduceDIte, hyEq]
  have hnum_le : C.pMax - C.pCov (C.vert i) ≤ 4 / 10 * C.ε + 1 / 10 * (C.D2 / C.D) := by
    rw [hpMax_eq]
    exact C.pCov_diff_le hx hy
  unfold wProb
  rw [div_le_iff₀ (by linarith)]
  have hε0 := C.hε0; have hD2nn := C.hD2_nn; have hDpos : 0 < C.D := by linarith [C.hD]
  have hD2q : 0 ≤ C.D2 / C.D := div_nonneg hD2nn hDpos.le
  nlinarith

public theorem wProb_le_one (i : Fin C.mU) : C.wProb i ≤ 1 := by
  have h := (C.wProb_bounds i).2
  have hDpos : 0 < C.D := by linarith [C.hD]
  have hD2q : C.D2 / C.D ≤ 1 / 100 := by
    rw [div_le_iff₀ hDpos]; linarith [C.hD2]
  linarith [C.hε]

public theorem probVec_bounds (k : Fin C.mTot) :
    0 ≤ C.probVec k ∧ C.probVec k ≤ 1 := by
  unfold probVec
  refine Fin.addCases ?_ ?_ k
  · intro j
    simp only [Fin.addCases_left]
    exact ⟨C.pE_bounds.1, by linarith [C.pE_bounds.2]⟩
  · intro i
    simp only [Fin.addCases_right]
    exact ⟨(C.wProb_bounds i).1, C.wProb_le_one i⟩

public theorem one_sub_wProb_mul (i : Fin C.mU) :
    (1 - C.wProb i) * (1 - C.pCov (C.vert i)) = C.qMin := by
  have hden : (1 - C.pCov (C.vert i)) ≠ 0 := by
    linarith [C.pCov_le_eleven_hundredths (C.vert_mem i)]
  unfold wProb qMin
  field_simp
  ring

private def nbrFin (j : Fin C.mE) : Finset (Fin C.mTot) :=
  (univ.filter fun j' : Fin C.mE => j' ≠ j ∧ ¬ H.disj (C.edge j') (C.edge j)).image
    (Fin.castAdd C.mU)

private theorem nbrFin_card (j : Fin C.mE) :
    (C.nbrFin j).card = (H.nbrEdges U (C.edge j)).card := by
  unfold nbrFin Hypergraph3.nbrEdges
  rw [card_image_of_injective _ (Fin.castAdd_injective C.mE C.mU)]
  apply Finset.card_bij (fun j' _ => C.edge j')
  · intro j' hj'
    have ⟨hne, hnd⟩ := (mem_filter.mp hj').2
    exact mem_filter.mpr ⟨C.edge_mem j', fun heq => hne (C.eEnum.injective (Subtype.ext heq)), hnd⟩
  · intro j₁ _ j₂ _ heq
    exact C.eEnum.injective (Subtype.ext heq)
  · intro f hf
    have ⟨hfU, hne, hnd⟩ := mem_filter.mp hf
    refine ⟨C.eEnum.symm ⟨f, hfU⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro heq; apply hne
      have := congrArg (fun a => (C.eEnum a).1) heq
      simpa [edge] using this
    · simpa [edge] using hnd
    · simp [edge]

public theorem probOf_inM (j : Fin C.mE) :
    probOf C.probVec (fun ω => C.inM ω j) = C.pEdge j := by
  unfold probOf
  let S : Finset (Fin C.mTot) := {Fin.castAdd C.mU j}
  let T : Finset (Fin C.mTot) := C.nbrFin j
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro k hkS hkT
    simp only [S, mem_singleton] at hkS
    subst hkS
    simp only [T, nbrFin, mem_image, mem_filter, mem_univ, true_and] at hkT
    obtain ⟨j', ⟨hne, _⟩, heq⟩ := hkT
    exact hne (Fin.castAdd_injective C.mE C.mU heq)
  have hiff (ω : Fin C.mTot → Bool) :
      C.inM ω j ↔ (∀ k ∈ S, ω k = true) ∧ (∀ k ∈ T, ω k = false) := by
    simp only [inM, inR, S, T, nbrFin, mem_singleton, forall_eq, mem_image, mem_filter, mem_univ,
      true_and, forall_exists_index, and_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun k j' hne hnd heq => heq ▸ Bool.eq_false_of_not_eq_true (h2 j' hne hnd)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j' hne hnd ht => by rw [h2 _ j' hne hnd rfl] at ht; cases ht⟩
  simp_rw [hiff]
  rw [expect_prod_indicator C.probVec S T hdisj]
  have hS : (∏ k ∈ S, C.probVec k) = C.pE := by
    simp [S, probVec]
  have hT : (∏ k ∈ T, (1 - C.probVec k)) = (1 - C.pE) ^ (H.nbrEdges U (C.edge j)).card := by
    have hconst : ∀ k ∈ T, 1 - C.probVec k = 1 - C.pE := by
      intro k hk
      simp only [T, nbrFin, mem_image] at hk
      obtain ⟨j', _, rfl⟩ := hk
      simp [probVec]
    rw [prod_congr rfl hconst, prod_const, C.nbrFin_card]
  rw [hS, hT]
  rfl

public theorem probOf_coveredM (x : X) :
    probOf C.probVec (fun ω => C.coveredM ω x) = C.pCov x := by
  unfold probOf pCov
  have hsum (ω : Fin C.mTot → Bool) :
      (if C.coveredM ω x then (1 : ℝ) else 0) =
        ∑ j : Fin C.mE, if H.mem (C.edge j) x then (if C.inM ω j then 1 else 0) else 0 := by
    by_cases hc : C.coveredM ω x
    · simp only [hc, ↓reduceIte]
      obtain ⟨j₀, hj₀M, hj₀x⟩ := hc
      symm
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀x, hj₀M]
      · intro j _ hne
        by_cases hmx : H.mem (C.edge j) x
        · have hnotM : ¬ C.inM ω j := fun hM => C.inM_disj hM hj₀M hne x ⟨hmx, hj₀x⟩
          simp [hmx, hnotM]
        · simp [hmx]
      · intro h; exact False.elim (h (mem_univ j₀))
    · simp only [hc, ↓reduceIte]
      symm
      apply sum_eq_zero
      intro j _
      by_cases hmx : H.mem (C.edge j) x
      · have hnotM : ¬ C.inM ω j := fun hM => hc ⟨j, hM, hmx⟩
        simp [hmx, hnotM]
      · simp [hmx]
  simp_rw [hsum]
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hmx : H.mem (C.edge j) x
  · simp only [hmx, ↓reduceIte]
    exact C.probOf_inM j
  · simp [hmx]

/-- Helper: event `E` depending only on the first `mE` coordinates is independent of
waste coordinates `W` on `Fin mU`. -/
private theorem probOf_edgeEvent_and_waste (E : (Fin C.mTot → Bool) → Prop)
    (hE : ∀ ω₁ ω₂, (∀ j : Fin C.mE, ω₁ (Fin.castAdd C.mU j) = ω₂ (Fin.castAdd C.mU j)) →
      (E ω₁ ↔ E ω₂))
    (Wset : Finset (Fin C.mU)) :
    probOf C.probVec (fun ω => E ω ∧ ∀ i ∈ Wset, ¬ C.inW ω i) =
      probOf C.probVec E * ∏ i ∈ Wset, (1 - C.wProb i) := by
  let eSplit : (Fin C.mTot → Bool) ≃ (Fin C.mE → Bool) × (Fin C.mU → Bool) := {
    toFun := fun ω => (fun j => ω (Fin.castAdd C.mU j), fun i => ω (Fin.natAdd C.mE i))
    invFun := fun q => Fin.addCases q.1 q.2
    left_inv := fun ω => by
      funext k
      refine Fin.addCases ?_ ?_ k
      · intro j; simp
      · intro i; simp
    right_inv := fun ⟨a, b⟩ => by
      ext j <;> simp }
  have hprob (a : Fin C.mE → Bool) (b : Fin C.mU → Bool) :
      prob C.probVec (Fin.addCases a b) =
        prob (fun _ : Fin C.mE => C.pE) a * prob C.wProb b := by
    unfold prob
    rw [Fin.prod_univ_add]
    congr 1
    · apply prod_congr rfl; intro j _; simp [probVec]
    · apply prod_congr rfl; intro i _; simp [probVec]
  let E0 (a : Fin C.mE → Bool) : Prop := E (Fin.addCases a (fun _ => false))
  have hEeq (a : Fin C.mE → Bool) (b : Fin C.mU → Bool) :
      E (Fin.addCases a b) ↔ E0 a :=
    hE _ _ (fun j => by simp)
  have hW_exp :
      expect C.wProb (fun b => if (∀ i ∈ Wset, b i = false) then (1 : ℝ) else 0) =
        ∏ i ∈ Wset, (1 - C.wProb i) := by
    have := expect_prod_indicator C.wProb ∅ Wset (disjoint_empty_left Wset)
    simpa using this
  have hLHS : probOf C.probVec (fun ω => E ω ∧ ∀ i ∈ Wset, ¬ C.inW ω i) =
      probOf (fun _ : Fin C.mE => C.pE) E0 * ∏ i ∈ Wset, (1 - C.wProb i) := by
    unfold probOf expect
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    simp only [eSplit, Equiv.coe_fn_symm_mk]
    have hpt (a : Fin C.mE → Bool) (b : Fin C.mU → Bool) :
        prob C.probVec (Fin.addCases a b) *
          (if E (Fin.addCases a b) ∧ ∀ i ∈ Wset, ¬ C.inW (Fin.addCases a b) i then 1 else 0) =
        (prob (fun _ : Fin C.mE => C.pE) a * (if E0 a then 1 else 0)) *
          (prob C.wProb b * (if ∀ i ∈ Wset, b i = false then 1 else 0)) := by
      rw [hprob]
      have hw : (∀ i ∈ Wset, ¬ C.inW (Fin.addCases a b) i) ↔ (∀ i ∈ Wset, b i = false) := by
        simp [inW]
      simp only [hEeq, hw]
      split_ifs <;> first | (exfalso; tauto) | ring
    refine Eq.trans (b := ∑ a : Fin C.mE → Bool, ∑ b : Fin C.mU → Bool,
          (prob (fun _ : Fin C.mE => C.pE) a * (if E0 a then 1 else 0)) *
            (prob C.wProb b * (if ∀ i ∈ Wset, b i = false then 1 else 0))) ?_ ?_
    · apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      rw [← hpt a b]
      split_ifs <;> rfl
    simp_rw [← mul_sum, ← sum_mul]
    rw [show (∑ b : Fin C.mU → Bool, prob C.wProb b * if ∀ i ∈ Wset, b i = false then (1 : ℝ) else 0) =
        ∏ i ∈ Wset, (1 - C.wProb i) from hW_exp]
  have hRHS : probOf C.probVec E = probOf (fun _ : Fin C.mE => C.pE) E0 := by
    unfold probOf expect
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    simp only [eSplit, Equiv.coe_fn_symm_mk]
    have hpt (a : Fin C.mE → Bool) (b : Fin C.mU → Bool) :
        prob C.probVec (Fin.addCases a b) * (if E (Fin.addCases a b) then 1 else 0) =
        (prob (fun _ : Fin C.mE => C.pE) a * (if E0 a then 1 else 0)) * prob C.wProb b := by
      rw [hprob, hEeq]; ring
    simp_rw [hpt, ← mul_sum, sum_prob, mul_one]
  rw [hLHS, hRHS]

public theorem probOf_survives (i : Fin C.mU) :
    probOf C.probVec (fun ω => C.survives ω i) = C.qMin := by
  have h1 : probOf C.probVec (fun ω => C.survives ω i) =
      probOf C.probVec (fun ω => ¬ C.coveredM ω (C.vert i)) * (1 - C.wProb i) := by
    have h := C.probOf_edgeEvent_and_waste (fun ω => ¬ C.coveredM ω (C.vert i))
      (fun ω₁ ω₂ heq => by
        simp only [coveredM, inM, inR]
        constructor <;> intro h ⟨j, ⟨h1, h2⟩, hm⟩ <;> apply h <;> exact ⟨j, ⟨by simpa [heq] using h1,
          fun j' hne hnd h3 => h2 j' hne hnd (by simpa [heq] using h3)⟩, hm⟩)
      {i}
    simpa [survives] using h
  have hcomp : probOf C.probVec (fun ω => ¬ C.coveredM ω (C.vert i)) =
      1 - C.pCov (C.vert i) := by
    rw [← C.probOf_coveredM (C.vert i)]
    have hadd : probOf C.probVec (fun ω => ¬ C.coveredM ω (C.vert i)) +
        probOf C.probVec (fun ω => C.coveredM ω (C.vert i)) = 1 := by
      unfold probOf
      rw [← expect_add]
      refine Eq.trans ?_ (expect_const C.probVec 1)
      unfold expect; apply sum_congr rfl; intro ω _
      dsimp only
      by_cases hc : C.coveredM ω (C.vert i)
      · simp only [eq_true hc, not_true_eq_false, ↓reduceIte, zero_add]
      · simp only [eq_false hc, not_false_eq_true, ↓reduceIte, add_zero]
    linarith
  rw [h1, hcomp, mul_comm, C.one_sub_wProb_mul]

public theorem probOf_inM_pair {j₁ j₂ : Fin C.mE} (hd : H.disj (C.edge j₁) (C.edge j₂)) :
    probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) =
      C.pE ^ 2 * (1 - C.pE) ^ (H.nbrEdges U (C.edge j₁) ∪ H.nbrEdges U (C.edge j₂)).card := by
  have hne : j₁ ≠ j₂ := fun h => by
    subst h; exact hd (H.v0 (C.edge j₁)) ⟨Or.inl rfl, Or.inl rfl⟩
  unfold probOf
  let S : Finset (Fin C.mTot) := {Fin.castAdd C.mU j₁, Fin.castAdd C.mU j₂}
  let T : Finset (Fin C.mTot) := C.nbrFin j₁ ∪ C.nbrFin j₂
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro k hkS hkT
    simp only [S, mem_insert, mem_singleton] at hkS
    simp only [T, mem_union, nbrFin, mem_image, mem_filter, mem_univ, true_and] at hkT
    rcases hkS with rfl | rfl <;> rcases hkT with ⟨j', ⟨hnej, hnd⟩, heq⟩ | ⟨j', ⟨hnej, hnd⟩, heq⟩
    · exact hnej (Fin.castAdd_injective C.mE C.mU heq)
    · have := Fin.castAdd_injective C.mE C.mU heq; subst this; exact hnd hd
    · have := Fin.castAdd_injective C.mE C.mU heq; subst this; exact hnd (H.disj_symm hd)
    · exact hnej (Fin.castAdd_injective C.mE C.mU heq)
  have hiff (ω : Fin C.mTot → Bool) :
      (C.inM ω j₁ ∧ C.inM ω j₂) ↔ (∀ k ∈ S, ω k = true) ∧ (∀ k ∈ T, ω k = false) := by
    simp only [inM, inR, S, T, mem_insert, mem_singleton, mem_union, nbrFin, mem_image, mem_filter,
      mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      refine ⟨?_, ?_⟩
      · rintro k (rfl | rfl) <;> assumption
      · rintro k (⟨j', ⟨hnej, hnd⟩, rfl⟩ | ⟨j', ⟨hnej, hnd⟩, rfl⟩)
        · exact Bool.eq_false_of_not_eq_true (h1b j' hnej hnd)
        · exact Bool.eq_false_of_not_eq_true (h2b j' hnej hnd)
    · rintro ⟨hS, hT⟩
      refine ⟨⟨hS _ (Or.inl rfl), fun j' hnej hnd ht => ?_⟩,
        ⟨hS _ (Or.inr rfl), fun j' hnej hnd ht => ?_⟩⟩
      · have hf := hT _ (Or.inl ⟨j', ⟨hnej, hnd⟩, rfl⟩); rw [hf] at ht; cases ht
      · have hf := hT _ (Or.inr ⟨j', ⟨hnej, hnd⟩, rfl⟩); rw [hf] at ht; cases ht
  simp_rw [hiff]
  rw [expect_prod_indicator C.probVec S T hdisj]
  have hS : (∏ k ∈ S, C.probVec k) = C.pE ^ 2 := by
    have hne' : Fin.castAdd C.mU j₁ ≠ Fin.castAdd C.mU j₂ :=
      fun h => hne (Fin.castAdd_injective C.mE C.mU h)
    rw [prod_pair hne']
    simp [probVec, sq]
  have hTcard : T.card = (H.nbrEdges U (C.edge j₁) ∪ H.nbrEdges U (C.edge j₂)).card := by
    let F := (univ.filter fun j' : Fin C.mE =>
        (j' ≠ j₁ ∧ ¬ H.disj (C.edge j') (C.edge j₁)) ∨
        (j' ≠ j₂ ∧ ¬ H.disj (C.edge j') (C.edge j₂)))
    have hTeq : T = F.image (Fin.castAdd C.mU) := by
      ext k
      simp only [T, F, nbrFin, mem_union, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
        · exact ⟨a, Or.inl h, rfl⟩
        · exact ⟨a, Or.inr h, rfl⟩
      · rintro ⟨a, h | h, rfl⟩
        · exact Or.inl ⟨a, h, rfl⟩
        · exact Or.inr ⟨a, h, rfl⟩
    rw [hTeq, card_image_of_injective _ (Fin.castAdd_injective C.mE C.mU)]
    apply Finset.card_bij (fun j' _ => C.edge j')
    · intro j' hj'
      simp only [F, mem_filter, mem_univ, true_and] at hj'
      simp only [mem_union, Hypergraph3.nbrEdges, mem_filter]
      rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨C.edge_mem j', fun heq => h1 (C.eEnum.injective (Subtype.ext heq)), h2⟩
      · exact Or.inr ⟨C.edge_mem j', fun heq => h1 (C.eEnum.injective (Subtype.ext heq)), h2⟩
    · intro a _ b _ heq; exact C.eEnum.injective (Subtype.ext heq)
    · intro f hf
      simp only [mem_union, Hypergraph3.nbrEdges, mem_filter] at hf
      have hfU : f ∈ H.edgesOn U := by rcases hf with h | h <;> exact h.1
      refine ⟨C.eEnum.symm ⟨f, hfU⟩, ?_, by simp [edge]⟩
      simp only [F, mem_filter, mem_univ, true_and]
      rcases hf with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · left; exact ⟨fun heq => h1 (by have := congrArg (fun a => (C.eEnum a).1) heq; simpa [edge] using this),
          by simpa [edge] using h2⟩
      · right; exact ⟨fun heq => h1 (by have := congrArg (fun a => (C.eEnum a).1) heq; simpa [edge] using this),
          by simpa [edge] using h2⟩
  have hT : (∏ k ∈ T, (1 - C.probVec k)) =
      (1 - C.pE) ^ (H.nbrEdges U (C.edge j₁) ∪ H.nbrEdges U (C.edge j₂)).card := by
    have hconst : ∀ k ∈ T, 1 - C.probVec k = 1 - C.pE := by
      intro k hk
      simp only [T, mem_union, nbrFin, mem_image] at hk
      rcases hk with ⟨j', _, rfl⟩ | ⟨j', _, rfl⟩ <;> simp [probVec]
    rw [prod_congr rfl hconst, prod_const, hTcard]
  rw [hS, hT]

public theorem probOf_survives_pair {i₁ i₂ : Fin C.mU} (hne : i₁ ≠ i₂) :
    |probOf C.probVec (fun ω => C.survives ω i₁ ∧ C.survives ω i₂) - C.qMin ^ 2| ≤
      3 * (C.D2 / C.D) := by
  let y := C.vert i₁
  let z := C.vert i₂
  have hyz : y ≠ z := fun h => hne (C.uEnum.injective (Subtype.ext h))
  have hyU : y ∈ U := C.vert_mem i₁
  have hzU : z ∈ U := C.vert_mem i₂
  have hDpos : 0 < C.D := by linarith [C.hD]
  have hD2nn := C.hD2_nn
  have hcov_pair :
      probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) =
        (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then C.pEdge j else 0) +
        (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
          if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
          then probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) else 0) := by
    unfold probOf
    have hpt (ω : Fin C.mTot → Bool) :
        (if C.coveredM ω y ∧ C.coveredM ω z then (1 : ℝ) else 0) =
          (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then
            (if C.inM ω j then 1 else 0) else 0) +
          (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
            then (if C.inM ω j₁ ∧ C.inM ω j₂ then 1 else 0) else 0) := by
      by_cases hc : C.coveredM ω y ∧ C.coveredM ω z
      · simp only [eq_true hc, ↓reduceIte]
        obtain ⟨⟨j₁, hj₁M, hj₁y⟩, ⟨j₂, hj₂M, hj₂z⟩⟩ := hc
        by_cases heq : j₁ = j₂
        · subst heq
          have hs1 : (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then
              (if C.inM ω j then (1 : ℝ) else 0) else 0) = 1 := by
            rw [Finset.sum_eq_single j₁]
            · simp [hj₁y, hj₂z, hj₁M]
            · intro j _ hnej
              by_cases hmy : H.mem (C.edge j) y
              · have hnot : ¬ C.inM ω j := fun hm => C.inM_disj hm hj₁M hnej y ⟨hmy, hj₁y⟩
                simp [hnot]
              · simp [hmy]
            · intro h; exact False.elim (h (mem_univ j₁))
          have hs2 : (∑ a : Fin C.mE, ∑ b : Fin C.mE,
              if H.mem (C.edge a) y ∧ H.mem (C.edge b) z ∧ H.disj (C.edge a) (C.edge b)
              then (if C.inM ω a ∧ C.inM ω b then (1 : ℝ) else 0) else 0) = 0 := by
            apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
            split_ifs with h1 h2
            · have ha : a = j₁ := by
                by_contra hnea; exact C.inM_disj h2.1 hj₁M hnea y ⟨h1.1, hj₁y⟩
              have hb : b = j₁ := by
                by_contra hneb; exact C.inM_disj h2.2 hj₁M hneb z ⟨h1.2.1, hj₂z⟩
              subst ha; subst hb
              exact False.elim (h1.2.2 y ⟨h1.1, h1.1⟩)
            · rfl
            · rfl
          rw [hs1, hs2, add_zero]
        · have hd12 : H.disj (C.edge j₁) (C.edge j₂) := C.inM_disj hj₁M hj₂M heq
          have hs1 : (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then
              (if C.inM ω j then (1 : ℝ) else 0) else 0) = 0 := by
            apply sum_eq_zero; intro j _
            split_ifs with h1 h2
            · have ha : j = j₁ := by
                by_contra hnej; exact C.inM_disj h2 hj₁M hnej y ⟨h1.1, hj₁y⟩
              have hb : j = j₂ := by
                by_contra hnej; exact C.inM_disj h2 hj₂M hnej z ⟨h1.2, hj₂z⟩
              exact False.elim (heq (ha.symm.trans hb))
            · rfl
            · rfl
          have hs2 : (∑ a : Fin C.mE, ∑ b : Fin C.mE,
              if H.mem (C.edge a) y ∧ H.mem (C.edge b) z ∧ H.disj (C.edge a) (C.edge b)
              then (if C.inM ω a ∧ C.inM ω b then (1 : ℝ) else 0) else 0) = 1 := by
            rw [Finset.sum_eq_single j₁]
            · rw [Finset.sum_eq_single j₂]
              · simp [hj₁y, hj₂z, hd12, hj₁M, hj₂M]
              · intro b _ hneb
                split_ifs with h1 h2
                · exact False.elim (C.inM_disj h2.2 hj₂M hneb z ⟨h1.2.1, hj₂z⟩)
                · rfl
                · rfl
              · intro h; exact False.elim (h (mem_univ j₂))
            · intro a _ hnea
              apply sum_eq_zero; intro b _
              split_ifs with h1 h2
              · exact False.elim (C.inM_disj h2.1 hj₁M hnea y ⟨h1.1, hj₁y⟩)
              · rfl
              · rfl
            · intro h; exact False.elim (h (mem_univ j₁))
          rw [hs1, hs2, zero_add]
      · simp only [eq_false hc, ↓reduceIte]
        symm
        have hs1 : (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then
            (if C.inM ω j then (1 : ℝ) else 0) else 0) = 0 := by
          apply sum_eq_zero; intro j _
          split_ifs with h1 h2
          · exact False.elim (hc ⟨⟨j, h2, h1.1⟩, ⟨j, h2, h1.2⟩⟩)
          · rfl
          · rfl
        have hs2 : (∑ a : Fin C.mE, ∑ b : Fin C.mE,
            if H.mem (C.edge a) y ∧ H.mem (C.edge b) z ∧ H.disj (C.edge a) (C.edge b)
            then (if C.inM ω a ∧ C.inM ω b then (1 : ℝ) else 0) else 0) = 0 := by
          apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
          split_ifs with h1 h2
          · exact False.elim (hc ⟨⟨a, h2.1, h1.1⟩, ⟨b, h2.2, h1.2.1⟩⟩)
          · rfl
          · rfl
        rw [hs1, hs2, add_zero]
    refine Eq.trans (b := expect C.probVec (fun ω =>
      (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then
        (if C.inM ω j then (1 : ℝ) else 0) else 0) +
      (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
        if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
        then (if C.inM ω j₁ ∧ C.inM ω j₂ then (1 : ℝ) else 0) else 0))) ?_ ?_
    · unfold expect; apply sum_congr rfl; intro ω _
      dsimp only; rw [← hpt ω]; split_ifs <;> rfl
    rw [expect_add]
    congr 1
    · unfold expect; simp_rw [mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro j _
      by_cases h : H.mem (C.edge j) y ∧ H.mem (C.edge j) z
      · simp only [eq_true h, ↓reduceIte]; exact C.probOf_inM j
      · simp only [eq_false h, ↓reduceIte, mul_zero, sum_const_zero]
    · unfold expect; simp_rw [mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro j₁ _
      rw [sum_comm]
      apply sum_congr rfl; intro j₂ _
      by_cases h : H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
      · simp only [eq_true h, ↓reduceIte]
        apply sum_congr rfl; intro ω _; split_ifs <;> rfl
      · simp only [eq_false h, ↓reduceIte, mul_zero, sum_const_zero]
  -- Compare with pCov y * pCov z
  have hprod_split :
      C.pCov y * C.pCov z =
        (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
          if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
          then C.pEdge j₁ * C.pEdge j₂ else 0) +
        (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
          if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)
          then C.pEdge j₁ * C.pEdge j₂ else 0) := by
    unfold pCov
    rw [sum_mul]
    simp_rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j₁ _
    apply sum_congr rfl; intro j₂ _
    by_cases h1 : H.mem (C.edge j₁) y <;> by_cases h2 : H.mem (C.edge j₂) z <;>
      by_cases hd : H.disj (C.edge j₁) (C.edge j₂) <;> simp [h1, h2, hd]
  -- Bound the three error pieces:
  -- (1) Same-edge sum ≤ θ * D2 / D
  have hsame : (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then C.pEdge j else 0) ≤
      C.θ * (C.D2 / C.D) := by
    have h1 : (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then C.pEdge j else 0) ≤
        ((univ.filter fun j : Fin C.mE => H.mem (C.edge j) y ∧ H.mem (C.edge j) z).card : ℝ) * C.pE := by
      rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun j _ => C.pEdge_le_pE j
    have hcard : ((univ.filter fun j : Fin C.mE => H.mem (C.edge j) y ∧ H.mem (C.edge j) z).card : ℝ) ≤
        C.D2 := by
      have heq : (univ.filter fun j : Fin C.mE => H.mem (C.edge j) y ∧ H.mem (C.edge j) z).card =
          H.codegOn U y z := by
        unfold Hypergraph3.codegOn
        apply Finset.card_bij (fun j _ => C.edge j)
        · intro j hj; exact mem_filter.mpr ⟨C.edge_mem j, (mem_filter.mp hj).2⟩
        · intro a _ b _ h; exact C.eEnum.injective (Subtype.ext h)
        · intro e he
          have ⟨heU, hm⟩ := mem_filter.mp he
          exact ⟨C.eEnum.symm ⟨e, heU⟩, mem_filter.mpr ⟨mem_univ _, by simpa [edge] using hm⟩,
            by simp [edge]⟩
      rw [heq]; exact C.hcodeg y hyU z hzU hyz
    have h2 := mul_le_mul_of_nonneg_right hcard C.pE_bounds.1
    unfold pE at h2
    calc _ ≤ _ := h1
      _ ≤ C.D2 * (C.θ / C.D) := h2
      _ = C.θ * (C.D2 / C.D) := by ring
  have hsame_nn : 0 ≤ ∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then C.pEdge j else 0 :=
    sum_nonneg fun j _ => by split_ifs; exact C.pEdge_nonneg j; exact le_rfl
  -- (2) Non-disjoint pair sum ≤ D2 / D
  have hnd_sum : (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
      if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)
      then C.pEdge j₁ * C.pEdge j₂ else 0) ≤ C.D2 / C.D := by
    have hinner (j₁ : Fin C.mE) :
        (∑ j₂ : Fin C.mE,
          if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)
          then C.pEdge j₁ * C.pEdge j₂ else 0) ≤
        if H.mem (C.edge j₁) y then
          (if H.mem (C.edge j₁) z then (2 * C.D) * C.pE ^ 2 else (3 * C.D2) * C.pE ^ 2)
        else 0 := by
      by_cases hy1 : H.mem (C.edge j₁) y
      · simp only [hy1, true_and, ↓reduceIte]
        have hle_p : (∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)
            then C.pEdge j₁ * C.pEdge j₂ else 0) ≤
          ((univ.filter fun j₂ : Fin C.mE =>
            H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)).card : ℝ) * C.pE ^ 2 := by
          rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun j₂ _ => by
            rw [sq]
            exact mul_le_mul (C.pEdge_le_pE j₁) (C.pEdge_le_pE j₂) (C.pEdge_nonneg j₂) C.pE_bounds.1
        apply hle_p.trans
        by_cases hz1 : H.mem (C.edge j₁) z
        · simp only [hz1, ↓reduceIte]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hc : (univ.filter fun j₂ : Fin C.mE =>
              H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)).card ≤ H.degOn U z := by
            have hsub : (univ.filter fun j₂ : Fin C.mE =>
                H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)) ⊆
                univ.filter fun j₂ : Fin C.mE => H.mem (C.edge j₂) z :=
              fun j₂ hj₂ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj₂).2.1⟩
            refine (card_le_card hsub).trans_eq ?_
            have := C.sum_edges_mem z
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at this
            exact_mod_cast this
          have hc_r : ((univ.filter fun j₂ : Fin C.mE =>
              H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)).card : ℝ) ≤ (H.degOn U z : ℝ) := by
            exact_mod_cast hc
          nlinarith [(C.hdeg z hzU).2, C.hε, C.hD]
        · simp only [hz1, ↓reduceIte]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          let e₁ := C.edge j₁
          have hsub : (univ.filter fun j₂ : Fin C.mE =>
              H.mem (C.edge j₂) z ∧ ¬ H.disj e₁ (C.edge j₂)) ⊆
              (univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v0 e₁)) ∪
              ((univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v1 e₁)) ∪
               (univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v2 e₁))) := by
            intro j₂ hj₂
            have ⟨hz2, hnd⟩ := (mem_filter.mp hj₂).2
            have hex : ∃ w, H.mem e₁ w ∧ H.mem (C.edge j₂) w := by
              by_contra h; push Not at h; exact hnd (fun w ⟨h1, h2⟩ => h w h1 h2)
            obtain ⟨w, hw1, hw2⟩ := hex
            simp only [mem_union, mem_filter, mem_univ, true_and]
            rcases hw1 with rfl | rfl | rfl
            · exact Or.inl ⟨hz2, hw2⟩
            · exact Or.inr (Or.inl ⟨hz2, hw2⟩)
            · exact Or.inr (Or.inr ⟨hz2, hw2⟩)
          have hcodeg_fin (w : X) (hwU : w ∈ U) (hzw : z ≠ w) :
              ((univ.filter fun j₂ : Fin C.mE => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) w).card : ℝ) ≤
                C.D2 := by
            have heq : (univ.filter fun j₂ : Fin C.mE =>
                H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) w).card = H.codegOn U z w := by
              unfold Hypergraph3.codegOn
              apply Finset.card_bij (fun j _ => C.edge j)
              · intro j hj; exact mem_filter.mpr ⟨C.edge_mem j, (mem_filter.mp hj).2⟩
              · intro a _ b _ h; exact C.eEnum.injective (Subtype.ext h)
              · intro e he
                have ⟨heU, hm⟩ := mem_filter.mp he
                exact ⟨C.eEnum.symm ⟨e, heU⟩, mem_filter.mpr ⟨mem_univ _, by simpa [edge] using hm⟩,
                  by simp [edge]⟩
            rw [heq]; exact C.hcodeg z hzU w hwU hzw
          have hne0 : z ≠ H.v0 e₁ := fun h => hz1 (Or.inl h)
          have hne1 : z ≠ H.v1 e₁ := fun h => hz1 (Or.inr (Or.inl h))
          have hne2 : z ≠ H.v2 e₁ := fun h => hz1 (Or.inr (Or.inr h))
          have hc_le : (univ.filter fun j₂ : Fin C.mE =>
              H.mem (C.edge j₂) z ∧ ¬ H.disj e₁ (C.edge j₂)).card ≤
              (univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v0 e₁)).card +
              (univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v1 e₁)).card +
              (univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v2 e₁)).card := by
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h2 := card_union_le (univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v1 e₁))
              (univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v2 e₁))
            omega
          have hc_r : ((univ.filter fun j₂ : Fin C.mE =>
              H.mem (C.edge j₂) z ∧ ¬ H.disj e₁ (C.edge j₂)).card : ℝ) ≤
              ((univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v0 e₁)).card : ℝ) +
              ((univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v1 e₁)).card : ℝ) +
              ((univ.filter fun j₂ => H.mem (C.edge j₂) z ∧ H.mem (C.edge j₂) (H.v2 e₁)).card : ℝ) := by
            exact_mod_cast hc_le
          linarith [hcodeg_fin (H.v0 e₁) (H.mem_of_mem_edgesOn (C.edge_mem j₁) (Or.inl rfl)) hne0,
            hcodeg_fin (H.v1 e₁) (H.mem_of_mem_edgesOn (C.edge_mem j₁) (Or.inr (Or.inl rfl))) hne1,
            hcodeg_fin (H.v2 e₁) (H.mem_of_mem_edgesOn (C.edge_mem j₁) (Or.inr (Or.inr rfl))) hne2]
      · simp [hy1]
    calc (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)
            then C.pEdge j₁ * C.pEdge j₂ else 0)
        ≤ ∑ j₁ : Fin C.mE,
            if H.mem (C.edge j₁) y then
              (if H.mem (C.edge j₁) z then (2 * C.D) * C.pE ^ 2 else (3 * C.D2) * C.pE ^ 2)
            else 0 := sum_le_sum fun j₁ _ => hinner j₁
      _ ≤ (∑ j₁ : Fin C.mE, if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₁) z then (2 * C.D) * C.pE ^ 2 else 0) +
          (∑ j₁ : Fin C.mE, if H.mem (C.edge j₁) y then (3 * C.D2) * C.pE ^ 2 else 0) := by
          rw [← sum_add_distrib]
          apply sum_le_sum; intro j₁ _
          by_cases h1 : H.mem (C.edge j₁) y
          · by_cases h2 : H.mem (C.edge j₁) z
            · simp only [eq_true h1, eq_true h2, and_self, ↓reduceIte, le_add_iff_nonneg_right]
              have := C.hD2_nn; positivity
            · simp only [eq_true h1, eq_false h2, and_false, ↓reduceIte, zero_add, le_refl]
          · simp only [eq_false h1, false_and, ↓reduceIte, add_zero, le_refl]
      _ ≤ C.D2 * ((2 * C.D) * C.pE ^ 2) + (2 * C.D) * ((3 * C.D2) * C.pE ^ 2) := by
          apply add_le_add
          · have hcard : ((univ.filter fun j : Fin C.mE => H.mem (C.edge j) y ∧ H.mem (C.edge j) z).card : ℝ) ≤
                C.D2 := by
              have heq : (univ.filter fun j : Fin C.mE => H.mem (C.edge j) y ∧ H.mem (C.edge j) z).card =
                  H.codegOn U y z := by
                unfold Hypergraph3.codegOn
                apply Finset.card_bij (fun j _ => C.edge j)
                · intro j hj; exact mem_filter.mpr ⟨C.edge_mem j, (mem_filter.mp hj).2⟩
                · intro a _ b _ h; exact C.eEnum.injective (Subtype.ext h)
                · intro e he
                  have ⟨heU, hm⟩ := mem_filter.mp he
                  exact ⟨C.eEnum.symm ⟨e, heU⟩, mem_filter.mpr ⟨mem_univ _, by simpa [edge] using hm⟩,
                    by simp [edge]⟩
              rw [heq]; exact C.hcodeg y hyU z hzU hyz
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
          · have h1 : (∑ j₁ : Fin C.mE, if H.mem (C.edge j₁) y then (3 * C.D2) * C.pE ^ 2 else 0) =
                (H.degOn U y : ℝ) * ((3 * C.D2) * C.pE ^ 2) := by
              rw [← C.sum_edges_mem y, sum_mul]
              apply sum_congr rfl; intro j _; split_ifs <;> ring
            rw [h1]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [(C.hdeg y hyU).2, C.hε, C.hD]
      _ ≤ C.D2 / C.D := by
          unfold pE θ
          have heq : C.D2 * (2 * C.D * (1 / 10 / C.D) ^ 2) + 2 * C.D * (3 * C.D2 * (1 / 10 / C.D) ^ 2) =
              (8 / 100 : ℝ) * (C.D2 / C.D) := by field_simp; ring
          rw [heq]
          have : 0 ≤ C.D2 / C.D := div_nonneg hD2nn hDpos.le
          linarith
  have hnd_nn : 0 ≤ ∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
      if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)
      then C.pEdge j₁ * C.pEdge j₂ else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split_ifs; exact mul_nonneg (C.pEdge_nonneg _) (C.pEdge_nonneg _); exact le_rfl
  -- (3) Disjoint pair difference: 0 ≤ P(inM j₁ ∧ inM j₂) - pEdge j₁ * pEdge j₂ ≤ 18 θ (D2/D) pE^2
  have hdisj_diff :
      0 ≤ (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
            then probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) - C.pEdge j₁ * C.pEdge j₂
            else 0) ∧
      (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
            then probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) - C.pEdge j₁ * C.pEdge j₂
            else 0) ≤ C.D2 / C.D := by
    have hterm (j₁ j₂ : Fin C.mE) (hd : H.disj (C.edge j₁) (C.edge j₂)) :
        0 ≤ probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) - C.pEdge j₁ * C.pEdge j₂ ∧
        probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) - C.pEdge j₁ * C.pEdge j₂ ≤
          C.pE ^ 2 * (18 * C.θ * (C.D2 / C.D)) := by
      rw [C.probOf_inM_pair hd]
      unfold pEdge
      let N1 := H.nbrEdges U (C.edge j₁)
      let N2 := H.nbrEdges U (C.edge j₂)
      have hcard_eq : (N1 ∪ N2).card + (N1 ∩ N2).card = N1.card + N2.card :=
        card_union_add_card_inter N1 N2
      have hfac : C.pE ^ 2 * (1 - C.pE) ^ (N1 ∪ N2).card -
          (C.pE * (1 - C.pE) ^ N1.card) * (C.pE * (1 - C.pE) ^ N2.card) =
          C.pE ^ 2 * (1 - C.pE) ^ (N1 ∪ N2).card * (1 - (1 - C.pE) ^ (N1 ∩ N2).card) := by
        have hp : (1 - C.pE) ^ (N1 ∪ N2).card * (1 - C.pE) ^ (N1 ∩ N2).card =
            (1 - C.pE) ^ N1.card * (1 - C.pE) ^ N2.card := by
          rw [← pow_add, ← pow_add, hcard_eq]
        nlinarith
      rw [hfac]
      have h1 : 0 ≤ (1 - C.pE) ^ (N1 ∪ N2).card := pow_nonneg (by linarith [C.pE_bounds.2]) _
      have h2 : (1 - C.pE) ^ (N1 ∪ N2).card ≤ 1 :=
        pow_le_one₀ (by linarith [C.pE_bounds.2]) (by linarith [C.pE_bounds.1])
      have h3 : 0 ≤ 1 - (1 - C.pE) ^ (N1 ∩ N2).card :=
        sub_nonneg.mpr (pow_le_one₀ (by linarith [C.pE_bounds.2]) (by linarith [C.pE_bounds.1]))
      refine ⟨by positivity, ?_⟩
      have h4 := one_sub_one_sub_pow_le C.pE_bounds.1 (by linarith [C.pE_bounds.2]) (N1 ∩ N2).card
      have h5 := H.nbrEdges_inter_card_le U C.hcodeg (C.edge_mem j₁) (C.edge_mem j₂) hd
      have h6 : 2 * ((N1 ∩ N2).card : ℝ) * C.pE ≤ 18 * C.θ * (C.D2 / C.D) := by
        unfold pE
        have hm := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2 * (C.θ / C.D) by unfold θ; positivity)
        have heq : 9 * C.D2 * (2 * (C.θ / C.D)) = 18 * C.θ * (C.D2 / C.D) := by ring
        linarith
      have h7 : (1 - C.pE) ^ (N1 ∪ N2).card * (1 - (1 - C.pE) ^ (N1 ∩ N2).card) ≤
          18 * C.θ * (C.D2 / C.D) := by nlinarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
    constructor
    · exact sum_nonneg fun j₁ _ => sum_nonneg fun j₂ _ => by
        split_ifs with h; exact (hterm j₁ j₂ h.2.2).1; exact le_rfl
    · calc (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
              if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
              then probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) - C.pEdge j₁ * C.pEdge j₂
              else 0)
          ≤ ∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
              if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z
              then C.pE ^ 2 * (18 * C.θ * (C.D2 / C.D)) else 0 := by
            apply sum_le_sum; intro j₁ _
            apply sum_le_sum; intro j₂ _
            by_cases h1 : H.mem (C.edge j₁) y <;> by_cases h2 : H.mem (C.edge j₂) z <;>
              by_cases hd : H.disj (C.edge j₁) (C.edge j₂) <;>
              simp [h1, h2, hd]
            · linarith [(hterm j₁ j₂ hd).2]
            · unfold θ; positivity
        _ = (H.degOn U y : ℝ) * (H.degOn U z : ℝ) * (C.pE ^ 2 * (18 * C.θ * (C.D2 / C.D))) := by
            rw [← C.sum_edges_mem y, ← C.sum_edges_mem z, sum_mul]
            simp_rw [mul_sum, sum_mul]
            apply sum_congr rfl; intro j₁ _
            apply sum_congr rfl; intro j₂ _
            by_cases h1 : H.mem (C.edge j₁) y <;> by_cases h2 : H.mem (C.edge j₂) z <;>
              simp [h1, h2]
        _ ≤ (2 * C.D) * (2 * C.D) * (C.pE ^ 2 * (18 * C.θ * (C.D2 / C.D))) := by
            apply mul_le_mul_of_nonneg_right _ (by unfold θ; positivity)
            apply mul_le_mul
            · nlinarith [(C.hdeg y hyU).2, C.hε, C.hD]
            · nlinarith [(C.hdeg z hzU).2, C.hε, C.hD]
            · exact Nat.cast_nonneg _
            · linarith [C.hD]
        _ ≤ C.D2 / C.D := by
            unfold pE θ
            have heq : 2 * C.D * (2 * C.D) * ((1 / 10 / C.D) ^ 2 * (18 * (1 / 10) * (C.D2 / C.D))) =
                (72 / 1000 : ℝ) * (C.D2 / C.D) := by field_simp; ring
            rw [heq]
            have : 0 ≤ C.D2 / C.D := div_nonneg hD2nn hDpos.le
            linarith
  -- Combine (1), (2), (3) for |P(cov y ∧ cov z) - pCov y * pCov z| ≤ 3 * (D2/D)
  have hcov_diff :
      |probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) - C.pCov y * C.pCov z| ≤
        3 * (C.D2 / C.D) := by
    have heq : probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) - C.pCov y * C.pCov z =
        (∑ j : Fin C.mE, if H.mem (C.edge j) y ∧ H.mem (C.edge j) z then C.pEdge j else 0) +
        (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
          if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
          then probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) - C.pEdge j₁ * C.pEdge j₂
          else 0) -
        (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
          if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ ¬ H.disj (C.edge j₁) (C.edge j₂)
          then C.pEdge j₁ * C.pEdge j₂ else 0) := by
      rw [hcov_pair, hprod_split]
      have hsub :
          (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
            then probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) else 0) -
          (∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
            then C.pEdge j₁ * C.pEdge j₂ else 0) =
          ∑ j₁ : Fin C.mE, ∑ j₂ : Fin C.mE,
            if H.mem (C.edge j₁) y ∧ H.mem (C.edge j₂) z ∧ H.disj (C.edge j₁) (C.edge j₂)
            then probOf C.probVec (fun ω => C.inM ω j₁ ∧ C.inM ω j₂) - C.pEdge j₁ * C.pEdge j₂
            else 0 := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl; intro j₁ _
        rw [← sum_sub_distrib]
        apply sum_congr rfl; intro j₂ _
        split_ifs <;> ring
      linarith
    rw [heq, abs_le]
    have hθ : C.θ = 1 / 10 := rfl
    have hD2q : 0 ≤ C.D2 / C.D := div_nonneg hD2nn hDpos.le
    rw [hθ] at hsame
    constructor <;> linarith [hdisj_diff.1, hdisj_diff.2]
  -- Inclusion-exclusion for ¬ coveredM y ∧ ¬ coveredM z
  have hncov :
      probOf C.probVec (fun ω => ¬ C.coveredM ω y ∧ ¬ C.coveredM ω z) =
        1 - C.pCov y - C.pCov z +
          probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) := by
    rw [← C.probOf_coveredM y, ← C.probOf_coveredM z]
    have hlin : probOf C.probVec (fun ω => ¬ C.coveredM ω y ∧ ¬ C.coveredM ω z) +
        probOf C.probVec (fun ω => C.coveredM ω y) +
        probOf C.probVec (fun ω => C.coveredM ω z) -
        probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) = 1 := by
      unfold probOf
      rw [← expect_add, ← expect_add, ← expect_sub]
      refine Eq.trans ?_ (expect_const C.probVec 1)
      unfold expect; apply sum_congr rfl; intro ω _
      dsimp only
      by_cases h1 : C.coveredM ω y <;> by_cases h2 : C.coveredM ω z <;> simp [h1, h2]
    linarith
  -- Multiply by independent waste survival (1 - wProb i₁) * (1 - wProb i₂)
  have hsurv_pair :
      probOf C.probVec (fun ω => C.survives ω i₁ ∧ C.survives ω i₂) =
        probOf C.probVec (fun ω => ¬ C.coveredM ω y ∧ ¬ C.coveredM ω z) *
          ((1 - C.wProb i₁) * (1 - C.wProb i₂)) := by
    have h := C.probOf_edgeEvent_and_waste (fun ω => ¬ C.coveredM ω y ∧ ¬ C.coveredM ω z)
      (fun ω₁ ω₂ heq => by
        simp only [coveredM, inM, inR]
        have hcov (v : X) : (∃ j, (ω₁ (Fin.castAdd C.mU j) = true ∧
            ∀ j', j' ≠ j → ¬ H.disj (C.edge j') (C.edge j) → ¬ ω₁ (Fin.castAdd C.mU j') = true) ∧
            H.mem (C.edge j) v) ↔
            (∃ j, (ω₂ (Fin.castAdd C.mU j) = true ∧
            ∀ j', j' ≠ j → ¬ H.disj (C.edge j') (C.edge j) → ¬ ω₂ (Fin.castAdd C.mU j') = true) ∧
            H.mem (C.edge j) v) := by
          constructor <;> rintro ⟨j, ⟨h1, h2⟩, hm⟩ <;> exact ⟨j, ⟨by simpa [heq] using h1,
            fun j' hne' hnd h3 => h2 j' hne' hnd (by simpa [heq] using h3)⟩, hm⟩
        rw [hcov y, hcov z])
      {i₁, i₂}
    rw [prod_pair hne] at h
    convert h using 2
    funext ω
    simp [survives, y, z]
    tauto
  rw [hsurv_pair, hncov]
  have hq2 : C.qMin ^ 2 = ((1 - C.pCov y) * (1 - C.pCov z)) *
      ((1 - C.wProb i₁) * (1 - C.wProb i₂)) := by
    have h1 := C.one_sub_wProb_mul i₁
    have h2 := C.one_sub_wProb_mul i₂
    dsimp only [y, z]
    calc C.qMin ^ 2 = C.qMin * C.qMin := sq _
      _ = ((1 - C.wProb i₁) * (1 - C.pCov (C.vert i₁))) *
          ((1 - C.wProb i₂) * (1 - C.pCov (C.vert i₂))) := by rw [h1, h2]
      _ = (1 - C.pCov (C.vert i₁)) * (1 - C.pCov (C.vert i₂)) *
          ((1 - C.wProb i₁) * (1 - C.wProb i₂)) := by ring
  rw [hq2]
  have hfac : (1 - C.pCov y - C.pCov z +
        probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z)) *
        ((1 - C.wProb i₁) * (1 - C.wProb i₂)) -
      (1 - C.pCov y) * (1 - C.pCov z) * ((1 - C.wProb i₁) * (1 - C.wProb i₂)) =
      (probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) - C.pCov y * C.pCov z) *
        ((1 - C.wProb i₁) * (1 - C.wProb i₂)) := by ring
  rw [hfac, abs_mul]
  have hw0 : 0 ≤ (1 - C.wProb i₁) * (1 - C.wProb i₂) :=
    mul_nonneg (sub_nonneg.mpr (C.wProb_le_one i₁)) (sub_nonneg.mpr (C.wProb_le_one i₂))
  have hw1 : (1 - C.wProb i₁) * (1 - C.wProb i₂) ≤ 1 := by
    have ha : 1 - C.wProb i₁ ≤ 1 := by linarith [(C.wProb_bounds i₁).1]
    have hb : 1 - C.wProb i₂ ≤ 1 := by linarith [(C.wProb_bounds i₂).1]
    nlinarith [sub_nonneg.mpr (C.wProb_le_one i₁), sub_nonneg.mpr (C.wProb_le_one i₂)]
  rw [abs_of_nonneg hw0]
  calc |probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) - C.pCov y * C.pCov z| *
        ((1 - C.wProb i₁) * (1 - C.wProb i₂))
      ≤ |probOf C.probVec (fun ω => C.coveredM ω y ∧ C.coveredM ω z) - C.pCov y * C.pCov z| * 1 :=
        mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
    _ ≤ 3 * (C.D2 / C.D) := by linarith

public theorem expect_newDeg {x : X} (hx : x ∈ U) :
    |expect C.probVec (C.newDeg x) - (H.degOn U x : ℝ) * C.qMin ^ 2| ≤ 6 * C.D2 := by
  have hDpos : 0 < C.D := by linarith [C.hD]
  have hsum_exp : expect C.probVec (C.newDeg x) =
      ∑ j : Fin C.mE, if H.mem (C.edge j) x then
        probOf C.probVec (fun ω => ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1)
      else 0 := by
    unfold newDeg expect probOf
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    by_cases hmx : H.mem (C.edge j) x
    · simp only [eq_true hmx, ↓reduceIte]
      apply sum_congr rfl; intro ω _; dsimp only; split_ifs <;> rfl
    · simp only [eq_false hmx, ↓reduceIte, mul_zero, sum_const_zero]
  have hterm (j : Fin C.mE) (hmx : H.mem (C.edge j) x) :
      |probOf C.probVec (fun ω => ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1) - C.qMin ^ 2| ≤
        3 * (C.D2 / C.D) := by
    let e := C.edge j
    have heU := C.edge_mem j
    have hpair : ∃ y z : X, y ∈ U ∧ z ∈ U ∧ y ≠ z ∧
        (∀ ω, (∀ w, H.mem e w → w ≠ x → C.survInd ω w = 1) ↔
          (C.survInd ω y = 1 ∧ C.survInd ω z = 1)) := by
      rcases hmx with rfl | rfl | rfl
      · refine ⟨H.v1 e, H.v2 e, H.mem_of_mem_edgesOn heU (Or.inr (Or.inl rfl)),
          H.mem_of_mem_edgesOn heU (Or.inr (Or.inr rfl)), H.ne12 e, fun ω => ?_⟩
        constructor
        · intro h
          exact ⟨h _ (Or.inr (Or.inl rfl)) (H.ne01 e).symm,
            h _ (Or.inr (Or.inr rfl)) (H.ne02 e).symm⟩
        · rintro ⟨h1, h2⟩ w (rfl | rfl | rfl) hne
          · exact False.elim (hne rfl)
          · exact h1
          · exact h2
      · refine ⟨H.v0 e, H.v2 e, H.mem_of_mem_edgesOn heU (Or.inl rfl),
          H.mem_of_mem_edgesOn heU (Or.inr (Or.inr rfl)), H.ne02 e, fun ω => ?_⟩
        constructor
        · intro h
          exact ⟨h _ (Or.inl rfl) (H.ne01 e), h _ (Or.inr (Or.inr rfl)) (H.ne12 e).symm⟩
        · rintro ⟨h1, h2⟩ w (rfl | rfl | rfl) hne
          · exact h1
          · exact False.elim (hne rfl)
          · exact h2
      · refine ⟨H.v0 e, H.v1 e, H.mem_of_mem_edgesOn heU (Or.inl rfl),
          H.mem_of_mem_edgesOn heU (Or.inr (Or.inl rfl)), H.ne01 e, fun ω => ?_⟩
        constructor
        · intro h
          exact ⟨h _ (Or.inl rfl) (H.ne02 e), h _ (Or.inr (Or.inl rfl)) (H.ne12 e)⟩
        · rintro ⟨h1, h2⟩ w (rfl | rfl | rfl) hne
          · exact h1
          · exact h2
          · exact False.elim (hne rfl)
    obtain ⟨y, z, hyU, hzU, hyz, hiff⟩ := hpair
    let iy := C.uEnum.symm ⟨y, hyU⟩
    let iz := C.uEnum.symm ⟨z, hzU⟩
    have hne : iy ≠ iz := fun h => hyz (congrArg Subtype.val (C.uEnum.symm.injective h))
    have heq_ev : (fun ω => ∀ w, H.mem e w → w ≠ x → C.survInd ω w = 1) =
        (fun ω => C.survives ω iy ∧ C.survives ω iz) := by
      funext ω
      rw [hiff ω]
      unfold survInd
      simp only [hyU, hzU, ↓reduceDIte]
      dsimp only [iy, iz]
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra h; simp only [eq_false h, ↓reduceIte] at h1; norm_num at h1
        · by_contra h; simp only [eq_false h, ↓reduceIte] at h2; norm_num at h2
      · rintro ⟨h1, h2⟩
        simp only [eq_true h1, eq_true h2, ↓reduceIte, and_self]
    rw [heq_ev]
    exact C.probOf_survives_pair hne
  rw [hsum_exp, ← C.sum_edges_mem x, sum_mul]
  have hsub : (∑ j : Fin C.mE, if H.mem (C.edge j) x then
        probOf C.probVec (fun ω => ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1) else 0) -
      (∑ j : Fin C.mE, (if H.mem (C.edge j) x then (1 : ℝ) else 0) * C.qMin ^ 2) =
      ∑ j : Fin C.mE, if H.mem (C.edge j) x then
        (probOf C.probVec (fun ω => ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1) - C.qMin ^ 2)
      else 0 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro j _; split_ifs <;> ring
  rw [hsub]
  calc |∑ j : Fin C.mE, if H.mem (C.edge j) x then _ else 0|
      ≤ ∑ j : Fin C.mE, |if H.mem (C.edge j) x then
          (probOf C.probVec (fun ω => ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1) - C.qMin ^ 2)
        else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin C.mE, if H.mem (C.edge j) x then 3 * (C.D2 / C.D) else 0 := by
        apply sum_le_sum; intro j _
        split_ifs with h
        · exact hterm j h
        · simp
    _ = (H.degOn U x : ℝ) * (3 * (C.D2 / C.D)) := by
        rw [← C.sum_edges_mem x, sum_mul]
        apply sum_congr rfl; intro j _; split_ifs <;> ring
    _ ≤ (2 * C.D) * (3 * (C.D2 / C.D)) := by
        apply mul_le_mul_of_nonneg_right _ (by have := C.hD2_nn; positivity)
        nlinarith [(C.hdeg x hx).2, C.hε, C.hD]
    _ = 6 * C.D2 := by field_simp; ring

public theorem expect_starSurv (S : Finset X) :
    expect C.probVec (C.starSurv S) = C.qMin * ((S ∩ U).card : ℝ) := by
  unfold starSurv expect
  simp_rw [mul_sum]
  rw [sum_comm]
  have h1 (i : Fin C.mU) :
      (∑ ω : Fin C.mTot → Bool, prob C.probVec ω *
        (if C.vert i ∈ S ∧ C.survives ω i then (1 : ℝ) else 0)) =
      if C.vert i ∈ S then C.qMin else 0 := by
    by_cases hS : C.vert i ∈ S
    · simp only [hS, true_and, ↓reduceIte]
      exact C.probOf_survives i
    · simp [hS]
  simp_rw [h1]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  apply Finset.card_bij (fun i _ => C.vert i)
  · intro i hi; exact mem_inter.mpr ⟨(mem_filter.mp hi).2, C.vert_mem i⟩
  · intro a _ b _ h; exact C.uEnum.injective (Subtype.ext h)
  · intro x hx
    have ⟨hxS, hxU⟩ := mem_inter.mp hx
    exact ⟨C.uEnum.symm ⟨x, hxU⟩, mem_filter.mpr ⟨mem_univ _, by simpa [vert] using hxS⟩,
      by simp [vert]⟩

public theorem expect_starWaste (S : Finset X) :
    expect C.probVec (C.starWaste S) ≤ ((S ∩ U).card : ℝ) * (C.ε + C.D2 / C.D) := by
  unfold starWaste expect
  simp_rw [mul_sum]
  rw [sum_comm]
  have h1 (i : Fin C.mU) :
      (∑ ω : Fin C.mTot → Bool, prob C.probVec ω *
        (if C.vert i ∈ S ∧ C.inW ω i then (1 : ℝ) else 0)) =
      if C.vert i ∈ S then C.wProb i else 0 := by
    by_cases hS : C.vert i ∈ S
    · simp only [eq_true hS, true_and, ↓reduceIte]
      have hc := expect_coord C.probVec (Fin.natAdd C.mE i)
      unfold expect at hc
      simp only [probVec, Fin.addCases_right] at hc
      rw [← hc]
      apply sum_congr rfl; intro ω _
      unfold inW; split_ifs <;> rfl
    · simp only [eq_false hS, false_and, ↓reduceIte, mul_zero, sum_const_zero]
  simp_rw [h1]
  calc (∑ i : Fin C.mU, if C.vert i ∈ S then C.wProb i else 0)
      ≤ ∑ i : Fin C.mU, if C.vert i ∈ S then C.ε + C.D2 / C.D else 0 := by
        apply sum_le_sum; intro i _
        split_ifs
        · exact (C.wProb_bounds i).2
        · exact le_rfl
    _ = ((S ∩ U).card : ℝ) * (C.ε + C.D2 / C.D) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 2
        apply Finset.card_bij (fun i _ => C.vert i)
        · intro i hi; exact mem_inter.mpr ⟨(mem_filter.mp hi).2, C.vert_mem i⟩
        · intro a _ b _ h; exact C.uEnum.injective (Subtype.ext h)
        · intro x hx
          have ⟨hxS, hxU⟩ := mem_inter.mp hx
          exact ⟨C.uEnum.symm ⟨x, hxU⟩, mem_filter.mpr ⟨mem_univ _, by simpa [vert] using hxS⟩,
            by simp [vert]⟩

end RoundCtx
end
end LocalLeave.Nibble
