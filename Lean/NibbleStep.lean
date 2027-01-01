module
public import NibbleExpect
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Nibble
noncomputable section

/-- Two-sided Stopped Freedman bound restricted to the event `Good`. -/
private theorem freedman_good_abs {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (M V t : ℝ) (hM : 0 < M) (hV : 0 < V) (ht : 0 ≤ t)
    (Good : (Fin m → Bool) → Prop)
    (hbound : ∀ ω, Good ω → ∀ k, |condDiff p f k ω| ≤ M)
    (hvar : ∀ ω, Good ω → (∑ k, p k * (1 - p k) * condDiff p f k ω ^ 2) ≤ V) :
    probOf p (fun ω => Good ω ∧ t ≤ |f ω - expect p f|) ≤
      2 * Real.exp (- min (t ^ 2 / (4 * V)) (t / (2 * M))) := by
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
  have hsub : ∀ ω, (Good ω ∧ t ≤ |f ω - expect p f|) →
      (Good ω ∧ t ≤ f ω - expect p f) ∨
      (Good ω ∧ t ≤ -f ω - expect p (fun ω => -f ω)) := by
    intro ω ⟨hG, habs⟩
    rw [hneg_exp]
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl ⟨hG, hpos⟩
    · exact Or.inr ⟨hG, by linarith⟩
  exact (probOf_mono hp hsub).trans ((probOf_or_le hp _ _).trans (by linarith))

namespace RoundCtx
variable {X : Type} [Fintype X] {H : Hypergraph3 X} {U : Finset X} (C : RoundCtx H U)

/-- Number of active edges in `R(ω)` incident to `x`. -/
@[expose] public def degR (ω : Fin C.mTot → Bool) (x : X) : ℝ :=
  ∑ j : Fin C.mE, if H.mem (C.edge j) x ∧ C.inR ω j then 1 else 0

/-- Good event: every vertex in `U` has `R`-degree at most `L`. -/
@[expose] public def Good (L : ℝ) (ω : Fin C.mTot → Bool) : Prop :=
  ∀ x ∈ U, C.degR ω x ≤ L

/-- Sum of vertex weights across the 3 vertices of edge `j`. -/
private def edgeW (w : X → ℝ) (j : Fin C.mE) : ℝ :=
  w (H.v0 (C.edge j)) + w (H.v1 (C.edge j)) + w (H.v2 (C.edge j))

private theorem sum_edges_mem_eq (x : X) :
    (∑ j : Fin C.mE, if H.mem (C.edge j) x then (1 : ℝ) else 0) = (H.degOn U x : ℝ) := by
  unfold Hypergraph3.degOn
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply Finset.card_bij (fun j _ => C.edge j)
  · intro j hj; exact mem_filter.mpr ⟨C.edge_mem j, (mem_filter.mp hj).2⟩
  · intro a _ b _ h; exact C.eEnum.injective (Subtype.ext h)
  · intro e he
    have ⟨heU, hm⟩ := mem_filter.mp he
    exact ⟨C.eEnum.symm ⟨e, heU⟩, mem_filter.mpr ⟨mem_univ _, by simpa [edge] using hm⟩,
      by simp [edge]⟩

private theorem degOn_le_two_D {x : X} (hx : x ∈ U) :
    (H.degOn U x : ℝ) ≤ 2 * C.D := by
  nlinarith [(C.hdeg x hx).2, C.hε, C.hD]

/-- Chernoff bound on the complement of `Good L`. -/
public theorem probOf_not_good (L : ℝ) :
    probOf C.probVec (fun ω => ¬ C.Good L ω) ≤ (U.card : ℝ) * Real.exp (1 - 2 * L) := by
  have hsub : ∀ ω, ¬ C.Good L ω → ∃ x ∈ U, L ≤ C.degR ω x := by
    intro ω hng
    unfold Good at hng
    push Not at hng
    obtain ⟨x, hxU, hlt⟩ := hng
    exact ⟨x, hxU, hlt.le⟩
  have hsingle (x : X) (hxU : x ∈ U) :
      probOf C.probVec (fun ω => L ≤ C.degR ω x) ≤ Real.exp (1 - 2 * L) := by
    let Sx : Finset (Fin C.mTot) :=
      (univ.filter fun j : Fin C.mE => H.mem (C.edge j) x).image (Fin.castAdd C.mU)
    have hdeg_eq (ω : Fin C.mTot → Bool) :
        C.degR ω x = ∑ k ∈ Sx, if ω k then (1 : ℝ) else 0 := by
      unfold degR
      dsimp only [Sx]
      rw [sum_image (fun _ _ _ _ h => Fin.castAdd_injective C.mE C.mU h), sum_filter]
      apply sum_congr rfl; intro j _
      unfold inR
      by_cases hm : H.mem (C.edge j) x <;> by_cases hω : ω (Fin.castAdd C.mU j) = true <;>
        simp [hm, hω]
    have hmu : (∑ k ∈ Sx, C.probVec k) ≤ 11 / 100 := by
      dsimp only [Sx]
      rw [sum_image (fun _ _ _ _ h => Fin.castAdd_injective C.mE C.mU h)]
      have hconst : ∀ j ∈ univ.filter (fun j : Fin C.mE => H.mem (C.edge j) x),
          C.probVec (Fin.castAdd C.mU j) = C.pE := fun j _ => by simp [probVec]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      have hcard : ((univ.filter fun j : Fin C.mE => H.mem (C.edge j) x).card : ℝ) =
          (H.degOn U x : ℝ) := by
        rw [← C.sum_edges_mem_eq x, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rw [hcard]
      have hDpos : 0 < C.D := by linarith [C.hD]
      have h1 : (H.degOn U x : ℝ) * C.pE ≤ (1 + C.ε) * C.D * (C.θ / C.D) := by
        unfold pE
        exact mul_le_mul_of_nonneg_right (C.hdeg x hxU).2 (by unfold θ; positivity)
      have h2 : (1 + C.ε) * C.D * (C.θ / C.D) = (1 + C.ε) * C.θ := by field_simp
      unfold θ at h1 h2
      linarith [C.hε]
    have hch := chernoff_sum_bool C.probVec_bounds Sx (11 / 100) L hmu
    have heq_prob : probOf C.probVec (fun ω => L ≤ C.degR ω x) =
        probOf C.probVec (fun ω => L ≤ ∑ k ∈ Sx, if ω k then (1 : ℝ) else 0) := by
      unfold probOf expect; apply sum_congr rfl; intro ω _; dsimp only; simp only [hdeg_eq ω]
    rw [heq_prob]
    exact hch.trans (Real.exp_le_exp.mpr (by linarith))
  calc probOf C.probVec (fun ω => ¬ C.Good L ω)
      ≤ probOf C.probVec (fun ω => ∃ x ∈ U, L ≤ C.degR ω x) :=
        probOf_mono C.probVec_bounds hsub
    _ ≤ ∑ x ∈ U, probOf C.probVec (fun ω => L ≤ C.degR ω x) :=
        probOf_exists_le_sum U C.probVec_bounds _
    _ ≤ ∑ _x ∈ U, Real.exp (1 - 2 * L) := sum_le_sum fun x hx => hsingle x hx
    _ = (U.card : ℝ) * Real.exp (1 - 2 * L) := by rw [sum_const, nsmul_eq_mul]

/-- Key structural lemma: flipping edge coordinate `f` can only change `inM` for `f` itself
or for active neighbors `j ≠ f` intersecting `f`. -/
private theorem inM_flip_edge_diff {ω : Fin C.mTot → Bool} (f j : Fin C.mE)
    (hdiff : (C.inM (Function.update ω (Fin.castAdd C.mU f) true) j) ↔
             ¬ (C.inM (Function.update ω (Fin.castAdd C.mU f) false) j)) :
    j = f ∨ (j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j) := by
  by_cases hjf : j = f
  · exact Or.inl hjf
  · right
    refine ⟨hjf, ?_, ?_⟩
    · by_contra hdisj
      have hsame : C.inM (Function.update ω (Fin.castAdd C.mU f) true) j ↔
          C.inM (Function.update ω (Fin.castAdd C.mU f) false) j := by
        have hne_fin : Fin.castAdd C.mU j ≠ Fin.castAdd C.mU f :=
          fun h => hjf (Fin.castAdd_injective C.mE C.mU h)
        unfold inM inR
        simp only [Function.update_of_ne hne_fin]
        constructor
        · rintro ⟨hjR, hnbr⟩
          refine ⟨hjR, fun j' hnej' hnd' hR' => ?_⟩
          have hj'f : j' ≠ f := by
            rintro rfl; exact hnd' (H.disj_symm hdisj)
          have hne_fin' : Fin.castAdd C.mU j' ≠ Fin.castAdd C.mU f :=
            fun h => hj'f (Fin.castAdd_injective C.mE C.mU h)
          rw [Function.update_of_ne hne_fin'] at hR'
          exact hnbr j' hnej' hnd' (by rw [Function.update_of_ne hne_fin']; exact hR')
        · rintro ⟨hjR, hnbr⟩
          refine ⟨hjR, fun j' hnej' hnd' hR' => ?_⟩
          have hj'f : j' ≠ f := by
            rintro rfl; exact hnd' (H.disj_symm hdisj)
          have hne_fin' : Fin.castAdd C.mU j' ≠ Fin.castAdd C.mU f :=
            fun h => hj'f (Fin.castAdd_injective C.mE C.mU h)
          rw [Function.update_of_ne hne_fin'] at hR'
          exact hnbr j' hnej' hnd' (by rw [Function.update_of_ne hne_fin']; exact hR')
      tauto
    · by_contra hnR
      have hne_fin : Fin.castAdd C.mU j ≠ Fin.castAdd C.mU f :=
        fun h => hjf (Fin.castAdd_injective C.mE C.mU h)
      have h1 : ¬ C.inM (Function.update ω (Fin.castAdd C.mU f) true) j := fun h =>
        hnR (by simpa [inR, Function.update_of_ne hne_fin] using h.1)
      have h2 : ¬ C.inM (Function.update ω (Fin.castAdd C.mU f) false) j := fun h =>
        hnR (by simpa [inR, Function.update_of_ne hne_fin] using h.1)
      tauto

/-- Flipping edge coordinate `f` can only change `survives` for vertices covered by `f`
or by an active neighbor `j ≠ f` of `f`. -/
private theorem survives_flip_edge_diff {ω : Fin C.mTot → Bool} (f : Fin C.mE) (i : Fin C.mU)
    (hdiff : (C.survives (Function.update ω (Fin.castAdd C.mU f) true) i) ↔
             ¬ (C.survives (Function.update ω (Fin.castAdd C.mU f) false) i)) :
    H.mem (C.edge f) (C.vert i) ∨
      ∃ j : Fin C.mE, j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j ∧
        H.mem (C.edge j) (C.vert i) := by
  have hW : C.inW (Function.update ω (Fin.castAdd C.mU f) true) i ↔
      C.inW (Function.update ω (Fin.castAdd C.mU f) false) i := by
    have hne : Fin.natAdd C.mE i ≠ Fin.castAdd C.mU f := by
      intro h
      have h1 := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    simp [inW, Function.update_of_ne hne]
  have hcov : C.coveredM (Function.update ω (Fin.castAdd C.mU f) true) (C.vert i) ↔
      ¬ C.coveredM (Function.update ω (Fin.castAdd C.mU f) false) (C.vert i) := by
    unfold survives at hdiff; tauto
  have hex : ∃ j : Fin C.mE, H.mem (C.edge j) (C.vert i) ∧
      (C.inM (Function.update ω (Fin.castAdd C.mU f) true) j ↔
       ¬ C.inM (Function.update ω (Fin.castAdd C.mU f) false) j) := by
    by_cases h1 : C.coveredM (Function.update ω (Fin.castAdd C.mU f) true) (C.vert i)
    · have h2 : ¬ C.coveredM (Function.update ω (Fin.castAdd C.mU f) false) (C.vert i) :=
        hcov.mp h1
      obtain ⟨j, hjM, hjm⟩ := h1
      have hj2 : ¬ C.inM (Function.update ω (Fin.castAdd C.mU f) false) j :=
        fun h => h2 ⟨j, h, hjm⟩
      exact ⟨j, hjm, by tauto⟩
    · have h2 : C.coveredM (Function.update ω (Fin.castAdd C.mU f) false) (C.vert i) := by
        tauto
      obtain ⟨j, hjM, hjm⟩ := h2
      have hj1 : ¬ C.inM (Function.update ω (Fin.castAdd C.mU f) true) j :=
        fun h => h1 ⟨j, h, hjm⟩
      exact ⟨j, hjm, by tauto⟩
  obtain ⟨j, hjm, hjdiff⟩ := hex
  rcases C.inM_flip_edge_diff f j hjdiff with rfl | ⟨hne, hnd, hR⟩
  · exact Or.inl hjm
  · exact Or.inr ⟨j, hne, hnd, hR, hjm⟩

/-- Flipping waste coordinate `i₀` leaves `survives ω i` unchanged for all `i ≠ i₀`. -/
private theorem survives_flip_waste_other {ω : Fin C.mTot → Bool} {i₀ i : Fin C.mU}
    (hne : i ≠ i₀) :
    C.survives (Function.update ω (Fin.natAdd C.mE i₀) true) i ↔
      C.survives (Function.update ω (Fin.natAdd C.mE i₀) false) i := by
  have hcov (b : Bool) : C.coveredM (Function.update ω (Fin.natAdd C.mE i₀) b) (C.vert i) ↔
      C.coveredM ω (C.vert i) := by
    have hR (j : Fin C.mE) :
        C.inR (Function.update ω (Fin.natAdd C.mE i₀) b) j ↔ C.inR ω j := by
      have hne' : Fin.castAdd C.mU j ≠ Fin.natAdd C.mE i₀ := by
        intro h; have h1 := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h1; omega
      simp [inR, Function.update_of_ne hne']
    simp only [coveredM, inM, hR]
  have hW (b : Bool) : C.inW (Function.update ω (Fin.natAdd C.mE i₀) b) i ↔ C.inW ω i := by
    have hne' : Fin.natAdd C.mE i ≠ Fin.natAdd C.mE i₀ :=
      fun h => hne (Fin.natAdd_injective C.mU C.mE h)
    simp [inW, Function.update_of_ne hne']
  unfold survives
  rw [hcov true, hcov false, hW true, hW false]

/-- Helper: summing a vertex weight `w` over vertices covered by an edge `j` equals `edgeW w j`. -/
private theorem sum_mem_edge_eq_edgeW (w : X → ℝ) (j : Fin C.mE) :
    (∑ u ∈ U, if H.mem (C.edge j) u then w u else 0) = C.edgeW w j := by
  let e := C.edge j
  have h0 : H.v0 e ∈ U := H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl)
  have h1 : H.v1 e ∈ U := H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl))
  have h2 : H.v2 e ∈ U := H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl))
  have hset : U.filter (fun u => H.mem e u) = {H.v0 e, H.v1 e, H.v2 e} := by
    ext u
    rw [Finset.mem_filter]
    simp only [mem_insert, mem_singleton, Hypergraph3.mem]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨h0, Or.inl rfl⟩
      · exact ⟨h1, Or.inr (Or.inl rfl)⟩
      · exact ⟨h2, Or.inr (Or.inr rfl)⟩
  rw [← sum_filter, hset]
  rw [sum_insert (by simp [H.ne01 e, H.ne02 e]),
      sum_insert (by simp [H.ne12 e]), sum_singleton]
  unfold edgeW; ring

/-- Helper: `∑ f, edgeW w f = ∑ u ∈ U, (H.degOn U u : ℝ) * w u`. -/
private theorem sum_edgeW_eq (w : X → ℝ) :
    (∑ j : Fin C.mE, C.edgeW w j) = ∑ u ∈ U, (H.degOn U u : ℝ) * w u := by
  simp_rw [← C.sum_mem_edge_eq_edgeW w]
  rw [sum_comm]
  apply sum_congr rfl; intro u _
  rw [← C.sum_edges_mem_eq u, sum_mul]
  apply sum_congr rfl; intro j _; split_ifs <;> ring

/-- Helper: `∑ j, (if C.inR ω j then edgeW w j else 0) = ∑ u ∈ U, C.degR ω u * w u`. -/
private theorem sum_inR_edgeW_eq (w : X → ℝ) (ω : Fin C.mTot → Bool) :
    (∑ j : Fin C.mE, if C.inR ω j then C.edgeW w j else 0) =
      ∑ u ∈ U, C.degR ω u * w u := by
  have hpt (j : Fin C.mE) :
      (if C.inR ω j then C.edgeW w j else 0) =
        ∑ u ∈ U, if H.mem (C.edge j) u ∧ C.inR ω j then w u else 0 := by
    by_cases hR : C.inR ω j
    · simp only [eq_true hR, and_true, ↓reduceIte]
      exact (C.sum_mem_edge_eq_edgeW w j).symm
    · simp only [eq_false hR, and_false, ↓reduceIte, sum_const_zero]
  simp_rw [hpt]
  rw [sum_comm]
  apply sum_congr rfl; intro u _
  unfold degR
  rw [sum_mul]
  apply sum_congr rfl; intro j _; split_ifs <;> ring

/-- Helper: count of edges in `edgesOn U` intersecting `edge j` is at most `6 * D`. -/
private theorem count_not_disj_le (j : Fin C.mE) :
    (∑ f : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then (1 : ℝ) else 0) ≤ 6 * C.D := by
  have hpt (f : Fin C.mE) :
      (if ¬ H.disj (C.edge j) (C.edge f) then (1 : ℝ) else 0) ≤
        (if H.mem (C.edge f) (H.v0 (C.edge j)) then 1 else 0) +
        (if H.mem (C.edge f) (H.v1 (C.edge j)) then 1 else 0) +
        (if H.mem (C.edge f) (H.v2 (C.edge j)) then 1 else 0) := by
    by_cases hnd : ¬ H.disj (C.edge j) (C.edge f)
    · simp only [eq_true hnd, ↓reduceIte]
      have hex : ∃ u, H.mem (C.edge j) u ∧ H.mem (C.edge f) u := by
        by_contra h; push Not at h; exact hnd (fun u ⟨h1, h2⟩ => h u h1 h2)
      obtain ⟨u, hj, hf⟩ := hex
      rcases hj with rfl | rfl | rfl
      · simp only [eq_true hf, ↓reduceIte]; split_ifs <;> linarith
      · simp only [eq_true hf, ↓reduceIte]; split_ifs <;> linarith
      · simp only [eq_true hf, ↓reduceIte]; split_ifs <;> linarith
    · simp only [eq_false hnd, ↓reduceIte]; split_ifs <;> linarith
  calc (∑ f : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then (1 : ℝ) else 0)
      ≤ ∑ f : Fin C.mE, ((if H.mem (C.edge f) (H.v0 (C.edge j)) then (1 : ℝ) else 0) +
          (if H.mem (C.edge f) (H.v1 (C.edge j)) then 1 else 0) +
          (if H.mem (C.edge f) (H.v2 (C.edge j)) then 1 else 0)) :=
        sum_le_sum fun f _ => hpt f
    _ = (H.degOn U (H.v0 (C.edge j)) : ℝ) + (H.degOn U (H.v1 (C.edge j)) : ℝ) +
          (H.degOn U (H.v2 (C.edge j)) : ℝ) := by
        simp only [sum_add_distrib, C.sum_edges_mem_eq]
    _ ≤ 2 * C.D + 2 * C.D + 2 * C.D := by
        have h0 := C.degOn_le_two_D (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl))
        have h1 := C.degOn_le_two_D (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl)))
        have h2 := C.degOn_le_two_D (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl)))
        linarith
    _ = 6 * C.D := by ring

/-- Unified Stopped Freedman bounds (`M` and `V`) for any function `F` controlled by
nonnegative vertex weights `w : X → ℝ` with `w u ≤ B` on `U` and `∑ u ∈ U, w u ≤ Wsum`. -/
private theorem weighted_condDiff_bounds (F : (Fin C.mTot → Bool) → ℝ)
    (w : X → ℝ) (B Wsum L : ℝ)
    (hw0 : ∀ u, 0 ≤ w u) (hB : 0 ≤ B) (hW : 0 ≤ Wsum) (hL : 1 ≤ L)
    (hwMax : ∀ u ∈ U, w u ≤ B)
    (hwSum : (∑ u ∈ U, w u) ≤ Wsum)
    (hEdge : ∀ (ω : Fin C.mTot → Bool) (f : Fin C.mE),
      |F (Function.update ω (Fin.castAdd C.mU f) true) -
       F (Function.update ω (Fin.castAdd C.mU f) false)| ≤
        C.edgeW w f + ∑ j : Fin C.mE,
          if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0)
    (hWaste : ∀ (ω : Fin C.mTot → Bool) (i : Fin C.mU),
      |F (Function.update ω (Fin.natAdd C.mE i) true) -
       F (Function.update ω (Fin.natAdd C.mE i) false)| ≤ w (C.vert i)) :
    (∀ ω, C.Good L ω → ∀ k : Fin C.mTot, |condDiff C.probVec F k ω| ≤ 14 * L * B) ∧
    (∀ ω, C.Good L ω →
      (∑ k : Fin C.mTot, C.probVec k * (1 - C.probVec k) * condDiff C.probVec F k ω ^ 2) ≤
        56 * L ^ 2 * B * Wsum) := by
  have hDpos : 0 < C.D := by linarith [C.hD]
  have hedgeW_nn (j : Fin C.mE) : 0 ≤ C.edgeW w j := by
    unfold edgeW; linarith [hw0 (H.v0 (C.edge j)), hw0 (H.v1 (C.edge j)), hw0 (H.v2 (C.edge j))]
  have hedgeW_le (j : Fin C.mE) : C.edgeW w j ≤ 3 * B := by
    unfold edgeW
    have h0 := hwMax _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inl rfl))
    have h1 := hwMax _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inl rfl)))
    have h2 := hwMax _ (H.mem_of_mem_edgesOn (C.edge_mem j) (Or.inr (Or.inr rfl)))
    linarith
  -- Step 1: pointwise bound on |condDiff| for edge coordinates and waste coordinates
  have hdiff_edge (ω : Fin C.mTot → Bool) (f : Fin C.mE) :
      |condDiff C.probVec F (Fin.castAdd C.mU f) ω| ≤
        C.edgeW w f +
        (∑ j : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0) +
        C.pE * (∑ j : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0) := by
    let hfun : (Fin C.mTot → Bool) → ℝ := fun ω' =>
      C.edgeW w f + ∑ j : Fin C.mE,
        if ¬ H.disj (C.edge j) (C.edge f) then
          C.edgeW w j * (if ω' (Fin.castAdd C.mU j) then (1 : ℝ) else 0)
        else 0
    have hle : ∀ ω', (∀ j, j < Fin.castAdd C.mU f → ω' j = ω j) →
        |F (Function.update ω' (Fin.castAdd C.mU f) true) -
         F (Function.update ω' (Fin.castAdd C.mU f) false)| ≤ hfun ω' := by
      intro ω' _
      refine (hEdge ω' f).trans ?_
      dsimp only [hfun]
      apply add_le_add le_rfl
      apply sum_le_sum; intro j _
      unfold inR
      by_cases hnd : ¬ H.disj (C.edge j) (C.edge f)
      · by_cases hR : ω' (Fin.castAdd C.mU j) = true
        · by_cases hne : j ≠ f
          · simp [hne, hnd, hR]
          · simp [hne, hnd, hR, hedgeW_nn j]
        · simp [hnd, hR]
      · simp [hnd]
    have habs := abs_condDiff_le C.probVec_bounds F (Fin.castAdd C.mU f) ω hfun hle
    refine habs.trans ?_
    dsimp only [hfun]
    rw [condExpect_add, condExpect_const, condExpect_sum]
    have hterm (j : Fin C.mE) :
        condExpect C.probVec (fun ω' =>
          if ¬ H.disj (C.edge j) (C.edge f) then
            C.edgeW w j * (if ω' (Fin.castAdd C.mU j) then (1 : ℝ) else 0)
          else 0) (Fin.castAdd C.mU f) ω ≤
        (if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0) +
        C.pE * (if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0) := by
      by_cases hnd : ¬ H.disj (C.edge j) (C.edge f)
      · simp only [eq_true hnd, true_and, ↓reduceIte]
        rw [condExpect_mul_const, condExpect_coord]
        simp only [probVec, Fin.addCases_left]
        by_cases hlt : Fin.castAdd C.mU j < Fin.castAdd C.mU f
        · simp only [eq_true hlt, ↓reduceIte]
          unfold inR
          by_cases hR : ω (Fin.castAdd C.mU j) = true
          · simp only [eq_true hR, ↓reduceIte, mul_one, le_add_iff_nonneg_right]
            exact mul_nonneg C.pE_bounds.1 (hedgeW_nn j)
          · simp only [eq_false hR, ↓reduceIte, mul_zero, zero_add]
            exact mul_nonneg C.pE_bounds.1 (hedgeW_nn j)
        · simp only [eq_false hlt, ↓reduceIte]
          have hnn : 0 ≤ (if C.inR ω j then C.edgeW w j else 0) := by
            split_ifs; exact hedgeW_nn j; exact le_rfl
          linarith [mul_comm (C.edgeW w j) C.pE]
      · simp only [eq_false hnd, false_and, ↓reduceIte, mul_zero, add_zero, condExpect_const, le_refl]
    calc C.edgeW w f + ∑ j : Fin C.mE, _
        ≤ C.edgeW w f + ∑ j : Fin C.mE,
            ((if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0) +
             C.pE * (if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0)) :=
          add_le_add le_rfl (sum_le_sum fun j _ => hterm j)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, add_assoc]
  have hdiff_waste (ω : Fin C.mTot → Bool) (i : Fin C.mU) :
      |condDiff C.probVec F (Fin.natAdd C.mE i) ω| ≤ w (C.vert i) := by
    have habs := abs_condDiff_le C.probVec_bounds F (Fin.natAdd C.mE i) ω
      (fun _ => w (C.vert i)) (fun ω' _ => hWaste ω' i)
    rwa [condExpect_const] at habs
  -- Step 2: uniform bound M = 14 * L * B on Good L ω
  have hM_bound (ω : Fin C.mTot → Bool) (hG : C.Good L ω) (k : Fin C.mTot) :
      |condDiff C.probVec F k ω| ≤ 14 * L * B := by
    refine Fin.addCases ?_ ?_ k
    · intro f
      refine (hdiff_edge ω f).trans ?_
      have h1 : C.edgeW w f ≤ 3 * B := hedgeW_le f
      have h2 : (∑ j : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
            C.edgeW w j else 0) ≤ 9 * L * B := by
        have hpt (j : Fin C.mE) :
            (if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0) ≤
              (3 * B) * ((if H.mem (C.edge j) (H.v0 (C.edge f)) ∧ C.inR ω j then (1 : ℝ) else 0) +
                         (if H.mem (C.edge j) (H.v1 (C.edge f)) ∧ C.inR ω j then 1 else 0) +
                         (if H.mem (C.edge j) (H.v2 (C.edge f)) ∧ C.inR ω j then 1 else 0)) := by
          by_cases hc : ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j
          · simp only [eq_true hc, ↓reduceIte]
            have hex : ∃ u, H.mem (C.edge j) u ∧ H.mem (C.edge f) u := by
              by_contra h; push Not at h; exact hc.1 (fun u ⟨h1, h2⟩ => h u h1 h2)
            obtain ⟨u, hj, hf⟩ := hex
            have hge1 : (1 : ℝ) ≤
                (if H.mem (C.edge j) (H.v0 (C.edge f)) ∧ C.inR ω j then (1 : ℝ) else 0) +
                (if H.mem (C.edge j) (H.v1 (C.edge f)) ∧ C.inR ω j then 1 else 0) +
                (if H.mem (C.edge j) (H.v2 (C.edge f)) ∧ C.inR ω j then 1 else 0) := by
              rcases hf with rfl | rfl | rfl
              · simp only [eq_true hj, eq_true hc.2, and_self, ↓reduceIte]; split_ifs <;> linarith
              · simp only [eq_true hj, eq_true hc.2, and_self, ↓reduceIte]; split_ifs <;> linarith
              · simp only [eq_true hj, eq_true hc.2, and_self, ↓reduceIte]; split_ifs <;> linarith
            calc C.edgeW w j ≤ 3 * B := hedgeW_le j
              _ = (3 * B) * 1 := (mul_one _).symm
              _ ≤ (3 * B) * _ := mul_le_mul_of_nonneg_left hge1 (by linarith)
          · simp only [eq_false hc, ↓reduceIte]
            have hnn : 0 ≤ (if H.mem (C.edge j) (H.v0 (C.edge f)) ∧ C.inR ω j then (1 : ℝ) else 0) +
                (if H.mem (C.edge j) (H.v1 (C.edge f)) ∧ C.inR ω j then 1 else 0) +
                (if H.mem (C.edge j) (H.v2 (C.edge f)) ∧ C.inR ω j then 1 else 0) := by
              split_ifs <;> linarith
            exact mul_nonneg (by linarith) hnn
        calc (∑ j : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
                C.edgeW w j else 0)
            ≤ ∑ j : Fin C.mE, (3 * B) *
                ((if H.mem (C.edge j) (H.v0 (C.edge f)) ∧ C.inR ω j then (1 : ℝ) else 0) +
                 (if H.mem (C.edge j) (H.v1 (C.edge f)) ∧ C.inR ω j then 1 else 0) +
                 (if H.mem (C.edge j) (H.v2 (C.edge f)) ∧ C.inR ω j then 1 else 0)) :=
              sum_le_sum fun j _ => hpt j
          _ = (3 * B) * (C.degR ω (H.v0 (C.edge f)) + C.degR ω (H.v1 (C.edge f)) +
                C.degR ω (H.v2 (C.edge f))) := by
              rw [← mul_sum]; simp only [sum_add_distrib]; rfl
          _ ≤ (3 * B) * (L + L + L) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              have g0 := hG _ (H.mem_of_mem_edgesOn (C.edge_mem f) (Or.inl rfl))
              have g1 := hG _ (H.mem_of_mem_edgesOn (C.edge_mem f) (Or.inr (Or.inl rfl)))
              have g2 := hG _ (H.mem_of_mem_edgesOn (C.edge_mem f) (Or.inr (Or.inr rfl)))
              linarith
          _ = 9 * L * B := by ring
      have h3 : C.pE * (∑ j : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then
            C.edgeW w j else 0) ≤ 2 * B := by
        have hsum : (∑ j : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0) ≤
            (3 * B) * (6 * C.D) := by
          calc (∑ j : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0)
              ≤ ∑ j : Fin C.mE, (3 * B) * (if ¬ H.disj (C.edge f) (C.edge j) then (1 : ℝ) else 0) :=
                sum_le_sum fun j _ => by
                  by_cases hnd : ¬ H.disj (C.edge j) (C.edge f)
                  · have hnd' : ¬ H.disj (C.edge f) (C.edge j) := fun hd => hnd (H.disj_symm hd)
                    simp only [eq_true hnd, eq_true hnd', ↓reduceIte, mul_one]; exact hedgeW_le j
                  · have hnd' : ¬ ¬ H.disj (C.edge f) (C.edge j) :=
                      not_not.mpr (H.disj_symm (not_not.mp hnd))
                    simp only [eq_false hnd, eq_false hnd', ↓reduceIte, mul_zero, le_refl]
            _ = (3 * B) * (∑ j : Fin C.mE, if ¬ H.disj (C.edge f) (C.edge j) then (1 : ℝ) else 0) :=
                (mul_sum _ _ _).symm
            _ ≤ (3 * B) * (6 * C.D) := mul_le_mul_of_nonneg_left (C.count_not_disj_le f) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hsum C.pE_bounds.1
        have heq : C.pE * ((3 * B) * (6 * C.D)) = 18 / 10 * B := by
          unfold pE θ; field_simp; ring
        linarith
      nlinarith
    · intro i
      exact (hdiff_waste ω i).trans ((hwMax _ (C.vert_mem i)).trans (by nlinarith))
  -- Step 3: variance bound V = 56 * L^2 * B * Wsum on Good L ω
  refine ⟨hM_bound, fun ω hG => ?_⟩
  have hlin_sum : (∑ k : Fin C.mTot, C.probVec k * |condDiff C.probVec F k ω|) ≤ 4 * L * Wsum := by
    rw [Fin.sum_univ_add]
    have hwaste_sum : (∑ i : Fin C.mU, C.probVec (Fin.natAdd C.mE i) *
        |condDiff C.probVec F (Fin.natAdd C.mE i) ω|) ≤ Wsum := by
      calc (∑ i : Fin C.mU, C.probVec (Fin.natAdd C.mE i) *
              |condDiff C.probVec F (Fin.natAdd C.mE i) ω|)
          ≤ ∑ i : Fin C.mU, 1 * w (C.vert i) := sum_le_sum fun i _ => by
            simp only [probVec, Fin.addCases_right]
            exact mul_le_mul (C.wProb_le_one i) (hdiff_waste ω i) (abs_nonneg _) zero_le_one
        _ = ∑ i : Fin C.mU, w (C.vert i) := by simp
        _ = ∑ u ∈ U, w u := by
            symm
            refine Finset.sum_bij (fun u hu => C.uEnum.symm ⟨u, hu⟩) ?_ ?_ ?_ ?_
            · intro u _; exact mem_univ _
            · intro a ha b hb h
              have := congrArg (fun k => (C.uEnum k).1) h
              simpa using this
            · intro i _; exact ⟨C.vert i, C.vert_mem i, by simp [vert]⟩
            · intro u hu; simp [vert]
        _ ≤ Wsum := hwSum
    have hedge_sum : (∑ f : Fin C.mE, C.probVec (Fin.castAdd C.mU f) *
        |condDiff C.probVec F (Fin.castAdd C.mU f) ω|) ≤ (2 + L) * Wsum := by
      have hsum_edgeW_le : (∑ j : Fin C.mE, C.edgeW w j) ≤ 2 * C.D * Wsum := by
        rw [C.sum_edgeW_eq w]
        calc (∑ u ∈ U, (H.degOn U u : ℝ) * w u)
            ≤ ∑ u ∈ U, (2 * C.D) * w u :=
              sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (C.degOn_le_two_D hu) (hw0 u)
          _ = 2 * C.D * ∑ u ∈ U, w u := (mul_sum _ _ _).symm
          _ ≤ 2 * C.D * Wsum := mul_le_mul_of_nonneg_left hwSum (by linarith)
      -- Split into three sums: direct + past + future
      have hsplit : (∑ f : Fin C.mE, C.probVec (Fin.castAdd C.mU f) *
            |condDiff C.probVec F (Fin.castAdd C.mU f) ω|) ≤
          C.pE * (∑ f : Fin C.mE, C.edgeW w f) +
          C.pE * (∑ f : Fin C.mE, ∑ j : Fin C.mE,
            if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0) +
          C.pE ^ 2 * (∑ f : Fin C.mE, ∑ j : Fin C.mE,
            if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0) := by
        have hstep := sum_le_sum fun f (_ : f ∈ univ) =>
          mul_le_mul_of_nonneg_left (hdiff_edge ω f) C.pE_bounds.1
        simp only [probVec, Fin.addCases_left]
        refine hstep.trans_eq ?_
        simp_rw [mul_add, sum_add_distrib, ← mul_sum, sq, mul_assoc]
      have hT1 : C.pE * (∑ f : Fin C.mE, C.edgeW w f) ≤ Wsum := by
        have h1 := mul_le_mul_of_nonneg_left hsum_edgeW_le C.pE_bounds.1
        have heq : C.pE * (2 * C.D * Wsum) = 2 / 10 * Wsum := by
          unfold pE θ; field_simp
        linarith
      have hT2 : C.pE * (∑ f : Fin C.mE, ∑ j : Fin C.mE,
            if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0) ≤
          L * Wsum := by
        rw [sum_comm]
        have hinner (j : Fin C.mE) :
            (∑ f : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
              C.edgeW w j else 0) ≤
            (if C.inR ω j then C.edgeW w j else 0) * (6 * C.D) := by
          by_cases hR : C.inR ω j
          · simp only [eq_true hR, and_true, ↓reduceIte]
            calc (∑ f : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0)
                = C.edgeW w j * ∑ f : Fin C.mE,
                    if ¬ H.disj (C.edge j) (C.edge f) then (1 : ℝ) else 0 := by
                  rw [mul_sum]; apply sum_congr rfl; intro f _; split_ifs <;> ring
              _ ≤ C.edgeW w j * (6 * C.D) :=
                  mul_le_mul_of_nonneg_left (C.count_not_disj_le j) (hedgeW_nn j)
          · simp only [eq_false hR, and_false, ↓reduceIte, sum_const_zero, zero_mul, le_refl]
        have hsum2 : (∑ j : Fin C.mE, ∑ f : Fin C.mE,
              if ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0) ≤
            (6 * C.D) * (L * Wsum) := by
          calc (∑ j : Fin C.mE, _)
              ≤ ∑ j : Fin C.mE, (if C.inR ω j then C.edgeW w j else 0) * (6 * C.D) :=
                sum_le_sum fun j _ => hinner j
            _ = (6 * C.D) * ∑ j : Fin C.mE, if C.inR ω j then C.edgeW w j else 0 := by
                rw [← sum_mul, mul_comm]
            _ = (6 * C.D) * ∑ u ∈ U, C.degR ω u * w u := by rw [C.sum_inR_edgeW_eq w ω]
            _ ≤ (6 * C.D) * ∑ u ∈ U, L * w u :=
                mul_le_mul_of_nonneg_left
                  (sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hG u hu) (hw0 u))
                  (by linarith)
            _ = (6 * C.D) * (L * ∑ u ∈ U, w u) := by rw [← mul_sum]
            _ ≤ (6 * C.D) * (L * Wsum) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwSum (by linarith)) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hsum2 C.pE_bounds.1
        have heq : C.pE * ((6 * C.D) * (L * Wsum)) = 6 / 10 * (L * Wsum) := by
          unfold pE θ; field_simp
        have hnn : 0 ≤ L * Wsum := mul_nonneg (by linarith) hW
        linarith
      have hT3 : C.pE ^ 2 * (∑ f : Fin C.mE, ∑ j : Fin C.mE,
            if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0) ≤ Wsum := by
        rw [sum_comm]
        have hinner (j : Fin C.mE) :
            (∑ f : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0) ≤
            C.edgeW w j * (6 * C.D) := by
          calc (∑ f : Fin C.mE, if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0)
              = C.edgeW w j * ∑ f : Fin C.mE,
                  if ¬ H.disj (C.edge j) (C.edge f) then (1 : ℝ) else 0 := by
                rw [mul_sum]; apply sum_congr rfl; intro f _; split_ifs <;> ring
            _ ≤ C.edgeW w j * (6 * C.D) :=
                mul_le_mul_of_nonneg_left (C.count_not_disj_le j) (hedgeW_nn j)
        have hsum3 : (∑ j : Fin C.mE, ∑ f : Fin C.mE,
              if ¬ H.disj (C.edge j) (C.edge f) then C.edgeW w j else 0) ≤
            (6 * C.D) * (2 * C.D * Wsum) := by
          calc (∑ j : Fin C.mE, _)
              ≤ ∑ j : Fin C.mE, C.edgeW w j * (6 * C.D) := sum_le_sum fun j _ => hinner j
            _ = (6 * C.D) * ∑ j : Fin C.mE, C.edgeW w j := by rw [← sum_mul, mul_comm]
            _ ≤ (6 * C.D) * (2 * C.D * Wsum) :=
                mul_le_mul_of_nonneg_left hsum_edgeW_le (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hsum3 (sq_nonneg C.pE)
        have heq : C.pE ^ 2 * ((6 * C.D) * (2 * C.D * Wsum)) = 12 / 100 * Wsum := by
          unfold pE θ; field_simp; ring
        linarith
      linarith
    nlinarith
  calc (∑ k : Fin C.mTot, C.probVec k * (1 - C.probVec k) * condDiff C.probVec F k ω ^ 2)
      ≤ ∑ k : Fin C.mTot, (14 * L * B) * (C.probVec k * |condDiff C.probVec F k ω|) := by
        apply sum_le_sum; intro k _
        have hp := C.probVec_bounds k
        have h1 : 1 - C.probVec k ≤ 1 := by linarith
        have h2 : condDiff C.probVec F k ω ^ 2 =
            |condDiff C.probVec F k ω| * |condDiff C.probVec F k ω| := by
          rw [← sq, sq_abs]
        have h3 : |condDiff C.probVec F k ω| ≤ 14 * L * B := hM_bound ω hG k
        rw [h2]
        have h4 : C.probVec k * (1 - C.probVec k) ≤ C.probVec k := by nlinarith
        have h5 : |condDiff C.probVec F k ω| * |condDiff C.probVec F k ω| ≤
            (14 * L * B) * |condDiff C.probVec F k ω| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        have h6 := mul_le_mul h4 h5 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hp.1
        linarith
    _ = (14 * L * B) * ∑ k : Fin C.mTot, C.probVec k * |condDiff C.probVec F k ω| :=
        (mul_sum _ _ _).symm
    _ ≤ (14 * L * B) * (4 * L * Wsum) :=
        mul_le_mul_of_nonneg_left hlin_sum (by nlinarith)
    _ = 56 * L ^ 2 * B * Wsum := by ring

/-- Tail bound for `newDeg x` on `Good L`. -/
public theorem probOf_good_newDeg {x : X} (hxU : x ∈ U) {L : ℝ} (hL : 1 ≤ L) (hD2 : 0 < C.D2) :
    probOf C.probVec (fun ω => C.Good L ω ∧
        30 * L ^ 2 * Real.sqrt (C.D * C.D2) ≤ |C.newDeg x ω - expect C.probVec (C.newDeg x)|) ≤
      2 * Real.exp (-L) := by
  let w : X → ℝ := fun u => if u = x then 0 else (H.codegOn U x u : ℝ)
  have hw0 : ∀ u, 0 ≤ w u := fun u => by dsimp only [w]; split_ifs <;> positivity
  have hwMax : ∀ u ∈ U, w u ≤ C.D2 := fun u hu => by
    dsimp only [w]; split_ifs with hux
    · exact C.hD2_nn
    · exact C.hcodeg x hxU u hu (Ne.symm hux)
  have hwSum : (∑ u ∈ U, w u) ≤ 3 * C.D := by
    have heq : (∑ u ∈ U, w u) = ∑ u ∈ U.erase x, (H.codegOn U x u : ℝ) := by
      rw [← sum_erase_add U w hxU]
      have hwx : w x = 0 := by simp [w]
      rw [hwx, add_zero]
      apply sum_congr rfl; intro u hu
      have hne : u ≠ x := (mem_erase.mp hu).1
      simp [w, hne]
    rw [heq]
    have hnat : (∑ u ∈ U.erase x, H.codegOn U x u) = 2 * H.degOn U x :=
      H.sum_codegOn_eq_two_degOn U x
    have hcast : (∑ u ∈ U.erase x, (H.codegOn U x u : ℝ)) = 2 * (H.degOn U x : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    nlinarith [(C.hdeg x hxU).2, C.hε, C.hD]
  -- Pointwise flip helper: difference of `newDeg x` between any two configurations
  have hflip_gen (ω₁ ω₂ : Fin C.mTot → Bool) :
      |C.newDeg x ω₁ - C.newDeg x ω₂| ≤
        ∑ u ∈ U, if C.survInd ω₁ u ≠ C.survInd ω₂ u then w u else 0 := by
    unfold newDeg
    rw [← sum_sub_distrib]
    have hpt (j : Fin C.mE) :
        |(if H.mem (C.edge j) x then
            (if ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω₁ y = 1 then (1 : ℝ) else 0) else 0) -
         (if H.mem (C.edge j) x then
            (if ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω₂ y = 1 then 1 else 0) else 0)| ≤
        ∑ u ∈ U, if H.mem (C.edge j) x ∧ H.mem (C.edge j) u ∧ u ≠ x ∧
            C.survInd ω₁ u ≠ C.survInd ω₂ u then (1 : ℝ) else 0 := by
      by_cases hmx : H.mem (C.edge j) x
      · simp only [eq_true hmx, true_and, ↓reduceIte]
        by_cases h1 : ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω₁ y = 1 <;>
        by_cases h2 : ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω₂ y = 1
        · simp only [eq_true h1, eq_true h2, ↓reduceIte, sub_self, abs_zero]
          exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · simp only [eq_true h1, eq_false h2, ↓reduceIte, sub_zero, abs_one]
          push Not at h2
          obtain ⟨u, hmu, hux, hu2⟩ := h2
          have huU : u ∈ U := H.mem_of_mem_edgesOn (C.edge_mem j) hmu
          have hu1 : C.survInd ω₁ u = 1 := h1 u hmu hux
          have hne : C.survInd ω₁ u ≠ C.survInd ω₂ u := by rw [hu1]; exact Ne.symm hu2
          calc (1 : ℝ) = if H.mem (C.edge j) u ∧ u ≠ x ∧ C.survInd ω₁ u ≠ C.survInd ω₂ u then 1 else 0 := by
                simp [hmu, hux, hne]
            _ ≤ ∑ v ∈ U, if H.mem (C.edge j) v ∧ v ≠ x ∧ C.survInd ω₁ v ≠ C.survInd ω₂ v then 1 else 0 :=
                single_le_sum (f := fun v => if H.mem (C.edge j) v ∧ v ≠ x ∧ C.survInd ω₁ v ≠ C.survInd ω₂ v then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) huU
        · simp only [eq_false h1, eq_true h2, ↓reduceIte, zero_sub, abs_neg, abs_one]
          push Not at h1
          obtain ⟨u, hmu, hux, hu1⟩ := h1
          have huU : u ∈ U := H.mem_of_mem_edgesOn (C.edge_mem j) hmu
          have hu2 : C.survInd ω₂ u = 1 := h2 u hmu hux
          have hne : C.survInd ω₁ u ≠ C.survInd ω₂ u := by rw [hu2]; exact hu1
          calc (1 : ℝ) = if H.mem (C.edge j) u ∧ u ≠ x ∧ C.survInd ω₁ u ≠ C.survInd ω₂ u then 1 else 0 := by
                simp [hmu, hux, hne]
            _ ≤ ∑ v ∈ U, if H.mem (C.edge j) v ∧ v ≠ x ∧ C.survInd ω₁ v ≠ C.survInd ω₂ v then 1 else 0 :=
                single_le_sum (f := fun v => if H.mem (C.edge j) v ∧ v ≠ x ∧ C.survInd ω₁ v ≠ C.survInd ω₂ v then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) huU
        · simp only [eq_false h1, eq_false h2, ↓reduceIte, sub_self, abs_zero]
          exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · simp only [eq_false hmx, false_and, ↓reduceIte, sub_self, abs_zero, sum_const_zero, le_refl]
    calc |∑ j : Fin C.mE, _|
        ≤ ∑ j : Fin C.mE, |_| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin C.mE, ∑ u ∈ U, if H.mem (C.edge j) x ∧ H.mem (C.edge j) u ∧ u ≠ x ∧
            C.survInd ω₁ u ≠ C.survInd ω₂ u then (1 : ℝ) else 0 := sum_le_sum fun j _ => hpt j
      _ = ∑ u ∈ U, ∑ j : Fin C.mE, if H.mem (C.edge j) x ∧ H.mem (C.edge j) u ∧ u ≠ x ∧
            C.survInd ω₁ u ≠ C.survInd ω₂ u then (1 : ℝ) else 0 := sum_comm
      _ = ∑ u ∈ U, if C.survInd ω₁ u ≠ C.survInd ω₂ u then w u else 0 := by
          apply sum_congr rfl; intro u _
          by_cases hne : C.survInd ω₁ u ≠ C.survInd ω₂ u
          · simp only [eq_true hne, ↓reduceIte]
            by_cases hux : u = x
            · simp [w, hux]
            · simp only [w, eq_false hux, ↓reduceIte]
              have hcard : (univ.filter fun j : Fin C.mE =>
                  H.mem (C.edge j) x ∧ H.mem (C.edge j) u).card = H.codegOn U x u := by
                unfold Hypergraph3.codegOn
                apply Finset.card_bij (fun j _ => C.edge j)
                · intro j hj; exact mem_filter.mpr ⟨C.edge_mem j, (mem_filter.mp hj).2⟩
                · intro a _ b _ h; exact C.eEnum.injective (Subtype.ext h)
                · intro e he
                  have ⟨heU, hm⟩ := mem_filter.mp he
                  exact ⟨C.eEnum.symm ⟨e, heU⟩,
                    mem_filter.mpr ⟨mem_univ _, by simpa [edge] using hm⟩, by simp [edge]⟩
              rw [← hcard, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
              apply sum_congr rfl; intro j _
              simp [hux]
          · simp only [eq_false hne, and_false, ↓reduceIte, sum_const_zero]
  have hEdge (ω : Fin C.mTot → Bool) (f : Fin C.mE) :
      |C.newDeg x (Function.update ω (Fin.castAdd C.mU f) true) -
       C.newDeg x (Function.update ω (Fin.castAdd C.mU f) false)| ≤
      C.edgeW w f + ∑ j : Fin C.mE,
        if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0 := by
    refine (hflip_gen _ _).trans ?_
    have hpt (u : X) (huU : u ∈ U) :
        (if C.survInd (Function.update ω (Fin.castAdd C.mU f) true) u ≠
            C.survInd (Function.update ω (Fin.castAdd C.mU f) false) u then w u else 0) ≤
        (if H.mem (C.edge f) u then w u else 0) +
        ∑ j : Fin C.mE, if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
          (if H.mem (C.edge j) u then w u else 0) else 0 := by
      by_cases hsd : C.survInd (Function.update ω (Fin.castAdd C.mU f) true) u ≠
          C.survInd (Function.update ω (Fin.castAdd C.mU f) false) u
      · simp only [eq_true hsd, ↓reduceIte]
        let i := C.uEnum.symm ⟨u, huU⟩
        have hi_diff : C.survives (Function.update ω (Fin.castAdd C.mU f) true) i ↔
            ¬ C.survives (Function.update ω (Fin.castAdd C.mU f) false) i := by
          unfold survInd at hsd
          simp only [huU, ↓reduceDIte] at hsd
          by_cases h1 : C.survives (Function.update ω (Fin.castAdd C.mU f) true) i <;>
          by_cases h2 : C.survives (Function.update ω (Fin.castAdd C.mU f) false) i <;>
          simp [i, h1, h2] at hsd ⊢
        have huv : C.vert i = u := by simp [vert, i]
        rcases C.survives_flip_edge_diff f i hi_diff with hf | ⟨j, hne, hnd, hR, hj⟩
        · rw [huv] at hf
          simp only [eq_true hf, ↓reduceIte, le_add_iff_nonneg_right]
          exact sum_nonneg fun _ _ => by split_ifs; exact hw0 u; exact le_rfl; exact le_rfl
        · rw [huv] at hj
          have hle_sum : w u ≤ ∑ j' : Fin C.mE,
              if j' ≠ f ∧ ¬ H.disj (C.edge j') (C.edge f) ∧ C.inR ω j' then
                (if H.mem (C.edge j') u then w u else 0) else 0 := by
            calc w u = if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
                    (if H.mem (C.edge j) u then w u else 0) else 0 := by
                  simp [hne, hnd, hR, hj]
              _ ≤ _ := single_le_sum
                  (f := fun j' => if j' ≠ f ∧ ¬ H.disj (C.edge j') (C.edge f) ∧ C.inR ω j' then
                    (if H.mem (C.edge j') u then w u else 0) else 0)
                  (fun _ _ => by split_ifs; exact hw0 u; exact le_rfl; exact le_rfl)
                  (mem_univ j)
          have hnn0 : 0 ≤ if H.mem (C.edge f) u then w u else 0 := by
            split_ifs; exact hw0 u; exact le_rfl
          linarith
      · simp only [eq_false hsd, ↓reduceIte]
        exact add_nonneg (by split_ifs; exact hw0 u; exact le_rfl)
          (sum_nonneg fun _ _ => by split_ifs; exact hw0 u; exact le_rfl; exact le_rfl)
    calc (∑ u ∈ U, _)
        ≤ ∑ u ∈ U, ((if H.mem (C.edge f) u then w u else 0) +
            ∑ j : Fin C.mE, if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
              (if H.mem (C.edge j) u then w u else 0) else 0) :=
          sum_le_sum fun u hu => hpt u hu
      _ = (∑ u ∈ U, if H.mem (C.edge f) u then w u else 0) +
          ∑ j : Fin C.mE, ∑ u ∈ U, if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
            (if H.mem (C.edge j) u then w u else 0) else 0 := by
          rw [sum_add_distrib, sum_comm]
      _ = C.edgeW w f + ∑ j : Fin C.mE,
            if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0 := by
          rw [C.sum_mem_edge_eq_edgeW w f]
          congr 1; apply sum_congr rfl; intro j _
          by_cases hc : j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j
          · simp only [eq_true hc, ↓reduceIte]; exact C.sum_mem_edge_eq_edgeW w j
          · simp only [eq_false hc, ↓reduceIte, sum_const_zero]
  have hWaste (ω : Fin C.mTot → Bool) (i : Fin C.mU) :
      |C.newDeg x (Function.update ω (Fin.natAdd C.mE i) true) -
       C.newDeg x (Function.update ω (Fin.natAdd C.mE i) false)| ≤ w (C.vert i) := by
    refine (hflip_gen _ _).trans ?_
    calc (∑ u ∈ U, if C.survInd (Function.update ω (Fin.natAdd C.mE i) true) u ≠
              C.survInd (Function.update ω (Fin.natAdd C.mE i) false) u then w u else 0)
        ≤ ∑ u ∈ U, if u = C.vert i then w u else 0 := sum_le_sum fun u hu => by
          by_cases hui : u = C.vert i
          · simp only [eq_true hui, ↓reduceIte]; split_ifs; exact le_rfl; exact hw0 u
          · have hne : C.uEnum.symm ⟨u, hu⟩ ≠ i := fun h => hui (by
              have := congrArg (fun k => (C.uEnum k).1) h; simpa [vert] using this)
            have heq : C.survInd (Function.update ω (Fin.natAdd C.mE i) true) u =
                C.survInd (Function.update ω (Fin.natAdd C.mE i) false) u := by
              unfold survInd
              simp only [hu, ↓reduceDIte]
              have hs := C.survives_flip_waste_other (ω := ω) hne
              by_cases h1 : C.survives (Function.update ω (Fin.natAdd C.mE i) true)
                  (C.uEnum.symm ⟨u, hu⟩)
              · simp [h1, hs.mp h1]
              · simp [h1, (not_iff_not.mpr hs).mp h1]
            simp [hui, heq]
      _ = w (C.vert i) := by
          rw [sum_ite_eq' U (C.vert i)]; simp [C.vert_mem i]
  have hDpos : 0 < C.D := by linarith [C.hD]
  have ⟨hM, hV⟩ := C.weighted_condDiff_bounds (C.newDeg x) w C.D2 (3 * C.D) L
    hw0 C.hD2_nn (by linarith) hL hwMax hwSum hEdge hWaste
  have hMpos : 0 < 14 * L * C.D2 := by positivity
  have hVpos : 0 < 56 * L ^ 2 * C.D2 * (3 * C.D) := by positivity
  let t := 30 * L ^ 2 * Real.sqrt (C.D * C.D2)
  have ht0 : 0 ≤ t := by positivity
  have htail := freedman_good_abs C.probVec_bounds (C.newDeg x)
    (14 * L * C.D2) (56 * L ^ 2 * C.D2 * (3 * C.D)) t hMpos hVpos ht0 (C.Good L) hM hV
  refine htail.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply le_min
  · rw [le_div_iff₀ (by positivity)]
    have hsq : t ^ 2 = 900 * L ^ 4 * (C.D * C.D2) := by
      dsimp only [t]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    have hL2 : L ^ 3 ≤ L ^ 4 := by
      have : L ^ 3 * 1 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL (by positivity)
      linarith
    have hDD2 : 0 ≤ C.D * C.D2 := by positivity
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    dsimp only [t]
    have hsqrt : 10 * C.D2 ≤ Real.sqrt (C.D * C.D2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 10 * C.D2)]
      apply Real.sqrt_le_sqrt
      nlinarith [C.hD2]
    have h1 : 30 * L ^ 2 * (10 * C.D2) ≤ 30 * L ^ 2 * Real.sqrt (C.D * C.D2) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    nlinarith

/-- Upper tail bound for `starSurv S` on `Good L`. -/
public theorem probOf_good_starSurv (S : Finset X) {L : ℝ} (hL : 1 ≤ L) :
    probOf C.probVec (fun ω => C.Good L ω ∧
        30 * L ^ 2 * Real.sqrt (((S ∩ U).card : ℝ) + 1) ≤
          C.starSurv S ω - expect C.probVec (C.starSurv S)) ≤
      Real.exp (-L) := by
  let w : X → ℝ := fun u => if u ∈ S then 1 else 0
  have hw0 : ∀ u, 0 ≤ w u := fun u => by dsimp only [w]; split_ifs <;> norm_num
  have hwMax : ∀ u ∈ U, w u ≤ 1 := fun u _ => by dsimp only [w]; split_ifs <;> norm_num
  have hwSum : (∑ u ∈ U, w u) ≤ ((S ∩ U).card : ℝ) + 1 := by
    have heq : (∑ u ∈ U, w u) = ((S ∩ U).card : ℝ) := by
      dsimp only [w]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext u; simp [and_comm]
    linarith
  have hflip_gen (ω₁ ω₂ : Fin C.mTot → Bool) :
      |C.starSurv S ω₁ - C.starSurv S ω₂| ≤
        ∑ u ∈ U, if C.survInd ω₁ u ≠ C.survInd ω₂ u then w u else 0 := by
    unfold starSurv
    rw [← sum_sub_distrib]
    have hbij : (∑ i : Fin C.mU,
          ((if C.vert i ∈ S ∧ C.survives ω₁ i then (1 : ℝ) else 0) -
           (if C.vert i ∈ S ∧ C.survives ω₂ i then 1 else 0))) =
        ∑ u ∈ U,
          ((if u ∈ S ∧ C.survInd ω₁ u = 1 then (1 : ℝ) else 0) -
           (if u ∈ S ∧ C.survInd ω₂ u = 1 then 1 else 0)) := by
      refine Finset.sum_bij (fun i _ => C.vert i) ?_ ?_ ?_ ?_
      · intro i _; exact C.vert_mem i
      · intro a _ b _ h; exact C.uEnum.injective (Subtype.ext h)
      · intro u hu; exact ⟨C.uEnum.symm ⟨u, hu⟩, mem_univ _, by simp [vert]⟩
      · intro i _
        have hs (ω : Fin C.mTot → Bool) :
            (C.survInd ω (C.vert i) = 1) ↔ C.survives ω i := by
          unfold survInd
          simp only [C.vert_mem i, ↓reduceDIte]
          have heq : C.uEnum.symm ⟨C.vert i, C.vert_mem i⟩ = i := by simp [vert]
          rw [heq]
          by_cases h : C.survives ω i <;> simp [h]
        simp only [hs]
    rw [hbij]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    dsimp only [w]
    by_cases huS : u ∈ S
    · simp only [eq_true huS, true_and, ↓reduceIte]
      by_cases h1 : C.survInd ω₁ u = 1 <;> by_cases h2 : C.survInd ω₂ u = 1
      · simp [h1, h2]
      · have hne : C.survInd ω₁ u ≠ C.survInd ω₂ u := by rw [h1]; exact Ne.symm h2
        simp only [eq_true h1, eq_false h2, eq_true hne, ↓reduceIte, sub_zero, abs_one, le_refl]
      · have hne : C.survInd ω₁ u ≠ C.survInd ω₂ u := by rw [h2]; exact h1
        simp only [eq_false h1, eq_true h2, eq_true hne, ↓reduceIte, zero_sub, abs_neg, abs_one, le_refl]
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, sub_self, abs_zero]
        split_ifs <;> norm_num
    · simp [huS]
  have hEdge (ω : Fin C.mTot → Bool) (f : Fin C.mE) :
      |C.starSurv S (Function.update ω (Fin.castAdd C.mU f) true) -
       C.starSurv S (Function.update ω (Fin.castAdd C.mU f) false)| ≤
      C.edgeW w f + ∑ j : Fin C.mE,
        if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0 := by
    refine (hflip_gen _ _).trans ?_
    have hpt (u : X) (huU : u ∈ U) :
        (if C.survInd (Function.update ω (Fin.castAdd C.mU f) true) u ≠
            C.survInd (Function.update ω (Fin.castAdd C.mU f) false) u then w u else 0) ≤
        (if H.mem (C.edge f) u then w u else 0) +
        ∑ j : Fin C.mE, if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
          (if H.mem (C.edge j) u then w u else 0) else 0 := by
      by_cases hsd : C.survInd (Function.update ω (Fin.castAdd C.mU f) true) u ≠
          C.survInd (Function.update ω (Fin.castAdd C.mU f) false) u
      · simp only [eq_true hsd, ↓reduceIte]
        let i := C.uEnum.symm ⟨u, huU⟩
        have hi_diff : C.survives (Function.update ω (Fin.castAdd C.mU f) true) i ↔
            ¬ C.survives (Function.update ω (Fin.castAdd C.mU f) false) i := by
          unfold survInd at hsd
          simp only [huU, ↓reduceDIte] at hsd
          by_cases h1 : C.survives (Function.update ω (Fin.castAdd C.mU f) true) i <;>
          by_cases h2 : C.survives (Function.update ω (Fin.castAdd C.mU f) false) i <;>
          simp [i, h1, h2] at hsd ⊢
        have huv : C.vert i = u := by simp [vert, i]
        rcases C.survives_flip_edge_diff f i hi_diff with hf | ⟨j, hne, hnd, hR, hj⟩
        · rw [huv] at hf
          simp only [eq_true hf, ↓reduceIte, le_add_iff_nonneg_right]
          exact sum_nonneg fun _ _ => by split_ifs; exact hw0 u; exact le_rfl; exact le_rfl
        · rw [huv] at hj
          have hle_sum : w u ≤ ∑ j' : Fin C.mE,
              if j' ≠ f ∧ ¬ H.disj (C.edge j') (C.edge f) ∧ C.inR ω j' then
                (if H.mem (C.edge j') u then w u else 0) else 0 := by
            calc w u = if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
                    (if H.mem (C.edge j) u then w u else 0) else 0 := by
                  simp [hne, hnd, hR, hj]
              _ ≤ _ := single_le_sum
                  (f := fun j' => if j' ≠ f ∧ ¬ H.disj (C.edge j') (C.edge f) ∧ C.inR ω j' then
                    (if H.mem (C.edge j') u then w u else 0) else 0)
                  (fun _ _ => by split_ifs; exact hw0 u; exact le_rfl; exact le_rfl)
                  (mem_univ j)
          have hnn0 : 0 ≤ if H.mem (C.edge f) u then w u else 0 := by
            split_ifs; exact hw0 u; exact le_rfl
          linarith
      · simp only [eq_false hsd, ↓reduceIte]
        exact add_nonneg (by split_ifs; exact hw0 u; exact le_rfl)
          (sum_nonneg fun _ _ => by split_ifs; exact hw0 u; exact le_rfl; exact le_rfl)
    calc (∑ u ∈ U, _)
        ≤ ∑ u ∈ U, ((if H.mem (C.edge f) u then w u else 0) +
            ∑ j : Fin C.mE, if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
              (if H.mem (C.edge j) u then w u else 0) else 0) :=
          sum_le_sum fun u hu => hpt u hu
      _ = (∑ u ∈ U, if H.mem (C.edge f) u then w u else 0) +
          ∑ j : Fin C.mE, ∑ u ∈ U, if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then
            (if H.mem (C.edge j) u then w u else 0) else 0 := by
          rw [sum_add_distrib, sum_comm]
      _ = C.edgeW w f + ∑ j : Fin C.mE,
            if j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j then C.edgeW w j else 0 := by
          rw [C.sum_mem_edge_eq_edgeW w f]
          congr 1; apply sum_congr rfl; intro j _
          by_cases hc : j ≠ f ∧ ¬ H.disj (C.edge j) (C.edge f) ∧ C.inR ω j
          · simp only [eq_true hc, ↓reduceIte]; exact C.sum_mem_edge_eq_edgeW w j
          · simp only [eq_false hc, ↓reduceIte, sum_const_zero]
  have hWaste (ω : Fin C.mTot → Bool) (i : Fin C.mU) :
      |C.starSurv S (Function.update ω (Fin.natAdd C.mE i) true) -
       C.starSurv S (Function.update ω (Fin.natAdd C.mE i) false)| ≤ w (C.vert i) := by
    refine (hflip_gen _ _).trans ?_
    calc (∑ u ∈ U, if C.survInd (Function.update ω (Fin.natAdd C.mE i) true) u ≠
              C.survInd (Function.update ω (Fin.natAdd C.mE i) false) u then w u else 0)
        ≤ ∑ u ∈ U, if u = C.vert i then w u else 0 := sum_le_sum fun u hu => by
          by_cases hui : u = C.vert i
          · simp only [eq_true hui, ↓reduceIte]; split_ifs; exact le_rfl; exact hw0 u
          · have hne : C.uEnum.symm ⟨u, hu⟩ ≠ i := fun h => hui (by
              have := congrArg (fun k => (C.uEnum k).1) h; simpa [vert] using this)
            have heq : C.survInd (Function.update ω (Fin.natAdd C.mE i) true) u =
                C.survInd (Function.update ω (Fin.natAdd C.mE i) false) u := by
              unfold survInd
              simp only [hu, ↓reduceDIte]
              have hs := C.survives_flip_waste_other (ω := ω) hne
              by_cases h1 : C.survives (Function.update ω (Fin.natAdd C.mE i) true)
                  (C.uEnum.symm ⟨u, hu⟩)
              · simp [h1, hs.mp h1]
              · simp [h1, (not_iff_not.mpr hs).mp h1]
            simp [hui, heq]
      _ = w (C.vert i) := by
          rw [sum_ite_eq' U (C.vert i)]; simp [C.vert_mem i]
  let Wsum : ℝ := ((S ∩ U).card : ℝ) + 1
  have hWpos : 1 ≤ Wsum := by dsimp only [Wsum]; linarith [Nat.cast_nonneg (α := ℝ) (S ∩ U).card]
  have ⟨hM, hV⟩ := C.weighted_condDiff_bounds (C.starSurv S) w 1 Wsum L
    hw0 zero_le_one (by linarith) hL hwMax hwSum hEdge hWaste
  have hMpos : 0 < 14 * L * 1 := by positivity
  have hVpos : 0 < 56 * L ^ 2 * 1 * Wsum := by positivity
  let t := 30 * L ^ 2 * Real.sqrt Wsum
  have ht0 : 0 ≤ t := by positivity
  have htail := freedman_upper C.probVec_bounds (C.starSurv S)
    (14 * L * 1) (56 * L ^ 2 * 1 * Wsum) t hMpos hVpos ht0 (C.Good L) hM hV
  refine htail.trans ?_
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply le_min
  · rw [le_div_iff₀ (by positivity)]
    have hsq : t ^ 2 = 900 * L ^ 4 * Wsum := by
      dsimp only [t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hsq]
    have hL3 : L ^ 3 ≤ L ^ 4 := by
      have : L ^ 3 * 1 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL (by positivity)
      linarith
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    dsimp only [t]
    have hsqrt : 1 ≤ Real.sqrt Wsum := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hWpos
    have h1 : 30 * L ^ 2 * 1 ≤ 30 * L ^ 2 * Real.sqrt Wsum :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    nlinarith

/-- Upper tail bound for `starWaste S` (does not even require `Good L`). -/
public theorem probOf_good_starWaste (S : Finset X) {L : ℝ} (hL : 1 ≤ L) :
    probOf C.probVec (fun ω => C.Good L ω ∧
        2 * L * Real.sqrt (((S ∩ U).card : ℝ) * (C.ε + C.D2 / C.D) + 1) ≤
          C.starWaste S ω - expect C.probVec (C.starWaste S)) ≤
      Real.exp (-L) := by
  have hDpos : 0 < C.D := by linarith [C.hD]
  have hrate_nn : 0 ≤ C.ε + C.D2 / C.D := add_nonneg C.hε0 (div_nonneg C.hD2_nn hDpos.le)
  let Vw : ℝ := ((S ∩ U).card : ℝ) * (C.ε + C.D2 / C.D) + 1
  have hVw1 : 1 ≤ Vw := by
    dsimp only [Vw]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S ∩ U).card) hrate_nn]
  have hdiff_edge (ω : Fin C.mTot → Bool) (f : Fin C.mE) :
      |condDiff C.probVec (C.starWaste S) (Fin.castAdd C.mU f) ω| ≤ 0 := by
    have hle : ∀ ω', (∀ j, j < Fin.castAdd C.mU f → ω' j = ω j) →
        |C.starWaste S (Function.update ω' (Fin.castAdd C.mU f) true) -
         C.starWaste S (Function.update ω' (Fin.castAdd C.mU f) false)| ≤ 0 := by
      intro ω' _
      have heq : C.starWaste S (Function.update ω' (Fin.castAdd C.mU f) true) =
          C.starWaste S (Function.update ω' (Fin.castAdd C.mU f) false) := by
        unfold starWaste
        apply sum_congr rfl; intro i _
        have hne : Fin.natAdd C.mE i ≠ Fin.castAdd C.mU f := by
          intro h; have h1 := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
        simp [inW, Function.update_of_ne hne]
      rw [heq, sub_self, abs_zero]
    have habs := abs_condDiff_le C.probVec_bounds (C.starWaste S) (Fin.castAdd C.mU f) ω
      (fun _ => 0) hle
    rwa [condExpect_const] at habs
  have hdiff_waste (ω : Fin C.mTot → Bool) (i : Fin C.mU) :
      |condDiff C.probVec (C.starWaste S) (Fin.natAdd C.mE i) ω| ≤
        if C.vert i ∈ S then 1 else 0 := by
    have hle : ∀ ω', (∀ j, j < Fin.natAdd C.mE i → ω' j = ω j) →
        |C.starWaste S (Function.update ω' (Fin.natAdd C.mE i) true) -
         C.starWaste S (Function.update ω' (Fin.natAdd C.mE i) false)| ≤
        if C.vert i ∈ S then 1 else 0 := by
      intro ω' _
      unfold starWaste
      rw [← sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · by_cases hiS : C.vert i ∈ S
        · simp [hiS, inW]
        · simp [hiS]
      · intro i' _ hne
        have hne' : Fin.natAdd C.mE i' ≠ Fin.natAdd C.mE i :=
          fun h => hne (Fin.natAdd_injective C.mU C.mE h)
        simp [inW, Function.update_of_ne hne']
      · intro h; exact False.elim (h (mem_univ i))
    have habs := abs_condDiff_le C.probVec_bounds (C.starWaste S) (Fin.natAdd C.mE i) ω
      (fun _ => if C.vert i ∈ S then 1 else 0) hle
    rwa [condExpect_const] at habs
  have hM (ω : Fin C.mTot → Bool) (_ : C.Good L ω) (k : Fin C.mTot) :
      |condDiff C.probVec (C.starWaste S) k ω| ≤ 1 := by
    refine Fin.addCases ?_ ?_ k
    · intro f; exact (hdiff_edge ω f).trans zero_le_one
    · intro i; exact (hdiff_waste ω i).trans (by split_ifs <;> norm_num)
  have hV (ω : Fin C.mTot → Bool) (_ : C.Good L ω) :
      (∑ k : Fin C.mTot, C.probVec k * (1 - C.probVec k) *
        condDiff C.probVec (C.starWaste S) k ω ^ 2) ≤ Vw := by
    rw [Fin.sum_univ_add]
    have h0 : (∑ f : Fin C.mE, C.probVec (Fin.castAdd C.mU f) *
        (1 - C.probVec (Fin.castAdd C.mU f)) *
        condDiff C.probVec (C.starWaste S) (Fin.castAdd C.mU f) ω ^ 2) = 0 := by
      apply sum_eq_zero; intro f _
      have hz : condDiff C.probVec (C.starWaste S) (Fin.castAdd C.mU f) ω = 0 :=
        abs_nonpos_iff.mp (hdiff_edge ω f)
      simp [hz]
    rw [h0, zero_add]
    calc (∑ i : Fin C.mU, C.probVec (Fin.natAdd C.mE i) *
            (1 - C.probVec (Fin.natAdd C.mE i)) *
            condDiff C.probVec (C.starWaste S) (Fin.natAdd C.mE i) ω ^ 2)
        ≤ ∑ i : Fin C.mU, if C.vert i ∈ S then C.ε + C.D2 / C.D else 0 := by
          apply sum_le_sum; intro i _
          simp only [probVec, Fin.addCases_right]
          have hw := C.wProb_bounds i
          have h1 : 1 - C.wProb i ≤ 1 := by linarith
          have h2 := hdiff_waste ω i
          by_cases hiS : C.vert i ∈ S
          · simp only [eq_true hiS, ↓reduceIte] at h2 ⊢
            have hsq : condDiff C.probVec (C.starWaste S) (Fin.natAdd C.mE i) ω ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (condDiff C.probVec (C.starWaste S) (Fin.natAdd C.mE i) ω)]
            have h1w : 0 ≤ 1 - C.wProb i := sub_nonneg.mpr (C.wProb_le_one i)
            have hcw : C.wProb i * (1 - C.wProb i) ≤ C.wProb i := by nlinarith
            have hmul : C.wProb i * (1 - C.wProb i) *
                condDiff C.probVec (C.starWaste S) (Fin.natAdd C.mE i) ω ^ 2 ≤
                C.wProb i * (1 - C.wProb i) * 1 :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg hw.1 h1w)
            linarith [hw.2]
          · simp only [eq_false hiS, ↓reduceIte] at h2 ⊢
            have hz : condDiff C.probVec (C.starWaste S) (Fin.natAdd C.mE i) ω = 0 :=
              abs_nonpos_iff.mp h2
            simp [hz]
      _ = ((S ∩ U).card : ℝ) * (C.ε + C.D2 / C.D) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          congr 2
          apply Finset.card_bij (fun i _ => C.vert i)
          · intro i hi; exact mem_inter.mpr ⟨(mem_filter.mp hi).2, C.vert_mem i⟩
          · intro a _ b _ h; exact C.uEnum.injective (Subtype.ext h)
          · intro x hx
            have ⟨hxS, hxU⟩ := mem_inter.mp hx
            exact ⟨C.uEnum.symm ⟨x, hxU⟩,
              mem_filter.mpr ⟨mem_univ _, by simpa [vert] using hxS⟩, by simp [vert]⟩
      _ ≤ Vw := by dsimp only [Vw]; linarith
  let t := 2 * L * Real.sqrt Vw
  have ht0 : 0 ≤ t := by positivity
  have htail := freedman_upper C.probVec_bounds (C.starWaste S) 1 Vw t
    zero_lt_one (by linarith) ht0 (C.Good L) hM hV
  refine htail.trans ?_
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply le_min
  · rw [le_div_iff₀ (by positivity)]
    have hsq : t ^ 2 = 4 * L ^ 2 * Vw := by
      dsimp only [t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hsq]; nlinarith
  · rw [le_div_iff₀ (by norm_num)]
    dsimp only [t]
    have hsqrt : 1 ≤ Real.sqrt Vw := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hVw1
    nlinarith

end RoundCtx

/-- Deterministic one-round Rödl nibble existence theorem:
given a roughly regular 3-uniform hypergraph `H` on `U` with small codegree `D2`,
and a family of vertex subsets (stars) `S : V → Finset X`, whenever the union-bound
condition holds, there exist a matching `M ⊆ H.edgesOn U`, waste set `W ⊆ U`,
surviving set `U' ⊆ U`, and uniform survival ratio `q ∈ [4/5, 97/100]` with
concentrated residual degrees, star survivals, and star wastes. -/
public theorem nibble_step {X V : Type} [Fintype X] [Fintype V]
    (H : Hypergraph3 X) (U : Finset X) (S : V → Finset X)
    (D D2 ε L : ℝ)
    (hD : 1 ≤ D) (hD2_pos : 0 < D2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10)
    (hD2 : D2 ≤ D / 100) (hL : 1 ≤ L)
    (hdeg : ∀ x ∈ U, (1 - ε) * D ≤ (H.degOn U x : ℝ) ∧ (H.degOn U x : ℝ) ≤ (1 + ε) * D)
    (hcodeg : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (H.codegOn U x y : ℝ) ≤ D2)
    (hprob : (U.card : ℝ) * Real.exp (1 - 2 * L) +
      2 * ((U.card : ℝ) + (Fintype.card V : ℝ)) * Real.exp (-L) < 1) :
    ∃ (q : ℝ) (M : Finset H.E) (W U' : Finset X),
      (4 / 5 ≤ q ∧ q ≤ 97 / 100) ∧
      M ⊆ H.edgesOn U ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → H.disj e₁ e₂) ∧
      W ⊆ U ∧ U' ⊆ U ∧
      (∀ e ∈ M, ∀ x, H.mem e x → x ∉ U') ∧
      (∀ x ∈ U, x ∉ U' → (∃ e ∈ M, H.mem e x) ∨ x ∈ W) ∧
      (∀ x ∈ U', |(H.degOn U' x : ℝ) - (H.degOn U x : ℝ) * q ^ 2| ≤
        6 * D2 + 30 * L ^ 2 * Real.sqrt (D * D2)) ∧
      (∀ v : V, ((S v ∩ U').card : ℝ) ≤
        q * ((S v ∩ U).card : ℝ) + 30 * L ^ 2 * Real.sqrt (((S v ∩ U).card : ℝ) + 1)) ∧
      (∀ v : V, ((S v ∩ W).card : ℝ) ≤
        ((S v ∩ U).card : ℝ) * (ε + D2 / D) +
          2 * L * Real.sqrt (((S v ∩ U).card : ℝ) * (ε + D2 / D) + 1)) := by
  by_cases hU : U.Nonempty
  · let eEnum : Fin (H.edgesOn U).card ≃ { e : H.E // e ∈ H.edgesOn U } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (H.edgesOn U))).symm
    let uEnum : Fin U.card ≃ { x : X // x ∈ U } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let C : RoundCtx H U := {
      D := D, D2 := D2, ε := ε,
      hD := hD, hD2_nn := hD2_pos.le, hε0 := hε0, hε := hε, hD2 := hD2,
      hdeg := hdeg, hcodeg := hcodeg, eEnum := eEnum, uEnum := uEnum }
    let E1 : (Fin C.mTot → Bool) → Prop := fun ω => ¬ C.Good L ω
    let E2 : (Fin C.mTot → Bool) → Prop := fun ω =>
      ∃ x ∈ U, C.Good L ω ∧
        30 * L ^ 2 * Real.sqrt (D * D2) ≤ |C.newDeg x ω - expect C.probVec (C.newDeg x)|
    let E3 : (Fin C.mTot → Bool) → Prop := fun ω =>
      ∃ v ∈ (univ : Finset V), C.Good L ω ∧
        30 * L ^ 2 * Real.sqrt (((S v ∩ U).card : ℝ) + 1) ≤
          C.starSurv (S v) ω - expect C.probVec (C.starSurv (S v))
    let E4 : (Fin C.mTot → Bool) → Prop := fun ω =>
      ∃ v ∈ (univ : Finset V), C.Good L ω ∧
        2 * L * Real.sqrt (((S v ∩ U).card : ℝ) * (ε + D2 / D) + 1) ≤
          C.starWaste (S v) ω - expect C.probVec (C.starWaste (S v))
    let Ebad : (Fin C.mTot → Bool) → Prop := fun ω => E1 ω ∨ E2 ω ∨ E3 ω ∨ E4 ω
    have hp_bad : probOf C.probVec Ebad < 1 := by
      have hp1 : probOf C.probVec E1 ≤ (U.card : ℝ) * Real.exp (1 - 2 * L) :=
        C.probOf_not_good L
      have hp2 : probOf C.probVec E2 ≤ (U.card : ℝ) * (2 * Real.exp (-L)) := by
        calc _ ≤ ∑ x ∈ U, probOf C.probVec (fun ω => C.Good L ω ∧
                30 * L ^ 2 * Real.sqrt (D * D2) ≤ |C.newDeg x ω - expect C.probVec (C.newDeg x)|) :=
              probOf_exists_le_sum U C.probVec_bounds _
          _ ≤ ∑ _x ∈ U, 2 * Real.exp (-L) := sum_le_sum fun x hx => C.probOf_good_newDeg hx hL hD2_pos
          _ = (U.card : ℝ) * (2 * Real.exp (-L)) := by rw [sum_const, nsmul_eq_mul]
      have hp3 : probOf C.probVec E3 ≤ (Fintype.card V : ℝ) * Real.exp (-L) := by
        calc _ ≤ ∑ v ∈ (univ : Finset V), probOf C.probVec (fun ω => C.Good L ω ∧
                30 * L ^ 2 * Real.sqrt (((S v ∩ U).card : ℝ) + 1) ≤
                  C.starSurv (S v) ω - expect C.probVec (C.starSurv (S v))) :=
              probOf_exists_le_sum univ C.probVec_bounds _
          _ ≤ ∑ _v ∈ (univ : Finset V), Real.exp (-L) :=
              sum_le_sum fun v _ => C.probOf_good_starSurv (S v) hL
          _ = (Fintype.card V : ℝ) * Real.exp (-L) := by rw [sum_const, nsmul_eq_mul, card_univ]
      have hp4 : probOf C.probVec E4 ≤ (Fintype.card V : ℝ) * Real.exp (-L) := by
        calc _ ≤ ∑ v ∈ (univ : Finset V), probOf C.probVec (fun ω => C.Good L ω ∧
                2 * L * Real.sqrt (((S v ∩ U).card : ℝ) * (ε + D2 / D) + 1) ≤
                  C.starWaste (S v) ω - expect C.probVec (C.starWaste (S v))) :=
              probOf_exists_le_sum univ C.probVec_bounds _
          _ ≤ ∑ _v ∈ (univ : Finset V), Real.exp (-L) :=
              sum_le_sum fun v _ => C.probOf_good_starWaste (S v) hL
          _ = (Fintype.card V : ℝ) * Real.exp (-L) := by rw [sum_const, nsmul_eq_mul, card_univ]
      have htot : probOf C.probVec Ebad ≤
          probOf C.probVec E1 + probOf C.probVec E2 + probOf C.probVec E3 + probOf C.probVec E4 := by
        have h1 := probOf_or_le C.probVec_bounds E1 (fun ω => E2 ω ∨ E3 ω ∨ E4 ω)
        have h2 := probOf_or_le C.probVec_bounds E2 (fun ω => E3 ω ∨ E4 ω)
        have h3 := probOf_or_le C.probVec_bounds E3 E4
        linarith
      linarith
    obtain ⟨ω, hω⟩ := exists_not_of_probOf_lt_one hp_bad
    have hGood : C.Good L ω := by
      by_contra hng; exact hω (Or.inl hng)
    let M : Finset H.E := (univ.filter fun j : Fin C.mE => C.inM ω j).image C.edge
    let W : Finset X := (univ.filter fun i : Fin C.mU => C.inW ω i).image C.vert
    let U' : Finset X := (univ.filter fun i : Fin C.mU => C.survives ω i).image C.vert
    have hU'sub : U' ⊆ U := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact C.vert_mem i
    have hmemU' (x : X) : x ∈ U' ↔ ∃ hx : x ∈ U, C.survives ω (C.uEnum.symm ⟨x, hx⟩) := by
      simp only [U', mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨C.vert_mem i, ?_⟩
        have heq : C.uEnum.symm ⟨C.vert i, C.vert_mem i⟩ = i := by simp [RoundCtx.vert]
        rwa [heq]
      · rintro ⟨hx, hs⟩
        exact ⟨C.uEnum.symm ⟨x, hx⟩, hs, by simp [RoundCtx.vert]⟩
    have hsurvInd_iff (x : X) : C.survInd ω x = 1 ↔ x ∈ U' := by
      rw [hmemU']
      unfold RoundCtx.survInd
      by_cases hx : x ∈ U
      · simp only [hx, ↓reduceDIte]
        by_cases hs : C.survives ω (C.uEnum.symm ⟨x, hx⟩) <;> simp [hs]
      · simp [hx]
    refine ⟨C.qMin, M, W, U', C.qMin_bounds hU, ?_, ?_, ?_, hU'sub, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨j, _, rfl⟩ := mem_image.mp he
      exact C.edge_mem j
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨j₁, hj₁, rfl⟩ := mem_image.mp he₁
      obtain ⟨j₂, hj₂, rfl⟩ := mem_image.mp he₂
      exact C.inM_disj (mem_filter.mp hj₁).2 (mem_filter.mp hj₂).2 (fun h => hne (by rw [h]))
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact C.vert_mem i
    · intro e he x hmx hxU'
      obtain ⟨j, hj, rfl⟩ := mem_image.mp he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hxU'
      exact (mem_filter.mp hi).2.1 ⟨j, (mem_filter.mp hj).2, hmx⟩
    · intro x hxU hnotU'
      let i := C.uEnum.symm ⟨x, hxU⟩
      have hns : ¬ C.survives ω i := fun hs => hnotU' ((hmemU' x).mpr ⟨hxU, hs⟩)
      unfold RoundCtx.survives at hns
      have hvi : C.vert i = x := by simp [RoundCtx.vert, i]
      by_cases hc : C.coveredM ω (C.vert i)
      · left
        obtain ⟨j, hjM, hjm⟩ := hc
        exact ⟨C.edge j, mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hjM⟩, rfl⟩, hvi ▸ hjm⟩
      · right
        have hw : C.inW ω i := by tauto
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, hvi⟩
    · intro x hxU'
      have hxU : x ∈ U := hU'sub hxU'
      have hdeg_eq : (H.degOn U' x : ℝ) = C.newDeg x ω := by
        unfold RoundCtx.newDeg Hypergraph3.degOn
        have hcard : ((H.edgesOn U').filter fun e => H.mem e x).card =
            (univ.filter fun j : Fin C.mE =>
              H.mem (C.edge j) x ∧ ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1).card := by
          apply Finset.card_bij (fun e he => C.eEnum.symm ⟨e,
            let h := (mem_filter.mp (mem_filter.mp he).1).2
            mem_filter.mpr ⟨mem_univ _, hU'sub h.1, hU'sub h.2.1, hU'sub h.2.2⟩⟩)
          · intro e he
            have ⟨heU', hmx⟩ := mem_filter.mp he
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
            · simpa [RoundCtx.edge] using hmx
            · intro y hmy _
              have hmy' : H.mem e y := by simpa [RoundCtx.edge] using hmy
              exact (hsurvInd_iff y).mpr (H.mem_of_mem_edgesOn heU' hmy')
          · intro a ha b hb heq
            have := congrArg (fun j => (C.eEnum j).1) heq
            simpa using this
          · intro j hj
            have ⟨hmx, hall⟩ := (mem_filter.mp hj).2
            have heU' : C.edge j ∈ H.edgesOn U' := by
              refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
              · by_cases h0 : H.v0 (C.edge j) = x
                · exact h0 ▸ hxU'
                · exact (hsurvInd_iff _).mp (hall _ (Or.inl rfl) h0)
              · by_cases h1 : H.v1 (C.edge j) = x
                · exact h1 ▸ hxU'
                · exact (hsurvInd_iff _).mp (hall _ (Or.inr (Or.inl rfl)) h1)
              · by_cases h2 : H.v2 (C.edge j) = x
                · exact h2 ▸ hxU'
                · exact (hsurvInd_iff _).mp (hall _ (Or.inr (Or.inr rfl)) h2)
            refine ⟨C.edge j, mem_filter.mpr ⟨heU', hmx⟩, ?_⟩
            simp [RoundCtx.edge]
        rw [hcard, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
        apply sum_congr rfl; intro j _
        by_cases h1 : H.mem (C.edge j) x <;>
          by_cases h2 : ∀ y, H.mem (C.edge j) y → y ≠ x → C.survInd ω y = 1 <;>
          simp [h1, h2]
      rw [hdeg_eq]
      have hdev : |C.newDeg x ω - expect C.probVec (C.newDeg x)| ≤
          30 * L ^ 2 * Real.sqrt (D * D2) := by
        by_contra hlt; push Not at hlt
        exact hω (Or.inr (Or.inl ⟨x, hxU, hGood, hlt.le⟩))
      have hexp := C.expect_newDeg hxU
      calc |C.newDeg x ω - (H.degOn U x : ℝ) * C.qMin ^ 2|
          = |(C.newDeg x ω - expect C.probVec (C.newDeg x)) +
             (expect C.probVec (C.newDeg x) - (H.degOn U x : ℝ) * C.qMin ^ 2)| := by ring_nf
        _ ≤ |C.newDeg x ω - expect C.probVec (C.newDeg x)| +
            |expect C.probVec (C.newDeg x) - (H.degOn U x : ℝ) * C.qMin ^ 2| := abs_add_le _ _
        _ ≤ 30 * L ^ 2 * Real.sqrt (D * D2) + 6 * D2 := add_le_add hdev hexp
        _ = 6 * D2 + 30 * L ^ 2 * Real.sqrt (D * D2) := add_comm _ _
    · intro v
      have hcard_eq : ((S v ∩ U').card : ℝ) = C.starSurv (S v) ω := by
        unfold RoundCtx.starSurv
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 1
        apply Finset.card_bij (fun x hx => C.uEnum.symm ⟨x, hU'sub (mem_inter.mp hx).2⟩)
        · intro x hx
          have ⟨hxS, hxU'⟩ := mem_inter.mp hx
          have hs := ((hmemU' x).mp hxU').2
          refine mem_filter.mpr ⟨mem_univ _, ?_, hs⟩
          simpa [RoundCtx.vert] using hxS
        · intro a ha b hb heq
          have := congrArg (fun i => (C.uEnum i).1) heq
          simpa using this
        · intro i hi
          have ⟨hiS, his⟩ := (mem_filter.mp hi).2
          refine ⟨C.vert i, mem_inter.mpr ⟨hiS, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, his⟩, rfl⟩⟩, ?_⟩
          simp [RoundCtx.vert]
      rw [hcard_eq]
      have hdev : C.starSurv (S v) ω - expect C.probVec (C.starSurv (S v)) ≤
          30 * L ^ 2 * Real.sqrt (((S v ∩ U).card : ℝ) + 1) := by
        by_contra hlt; push Not at hlt
        exact hω (Or.inr (Or.inr (Or.inl ⟨v, mem_univ v, hGood, hlt.le⟩)))
      have hexp := C.expect_starSurv (S v)
      linarith
    · intro v
      have hcard_eq : ((S v ∩ W).card : ℝ) = C.starWaste (S v) ω := by
        unfold RoundCtx.starWaste
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hWsub : W ⊆ U := fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact C.vert_mem i
        apply Finset.card_bij (fun x hx => C.uEnum.symm ⟨x, hWsub (mem_inter.mp hx).2⟩)
        · intro x hx
          have ⟨hxS, hxW⟩ := mem_inter.mp hx
          obtain ⟨i, hi, hix⟩ := mem_image.mp hxW
          have heq : C.uEnum.symm ⟨x, hWsub hxW⟩ = i := by
            apply C.uEnum.injective; apply Subtype.ext; simp [← hix, RoundCtx.vert]
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · simpa [RoundCtx.vert] using hxS
          · rw [heq]; exact (mem_filter.mp hi).2
        · intro a ha b hb heq
          have := congrArg (fun i => (C.uEnum i).1) heq
          simpa using this
        · intro i hi
          have ⟨hiS, hiw⟩ := (mem_filter.mp hi).2
          refine ⟨C.vert i, mem_inter.mpr ⟨hiS, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hiw⟩, rfl⟩⟩, ?_⟩
          simp [RoundCtx.vert]
      rw [hcard_eq]
      have hdev : C.starWaste (S v) ω - expect C.probVec (C.starWaste (S v)) ≤
          2 * L * Real.sqrt (((S v ∩ U).card : ℝ) * (ε + D2 / D) + 1) := by
        by_contra hlt; push Not at hlt
        exact hω (Or.inr (Or.inr (Or.inr ⟨v, mem_univ v, hGood, hlt.le⟩)))
      have hexp := C.expect_starWaste (S v)
      linarith
  · have hUe : U = ∅ := not_nonempty_iff_eq_empty.mp hU
    subst hUe
    refine ⟨4 / 5, ∅, ∅, ∅, ⟨le_rfl, by norm_num⟩, empty_subset _,
      fun _ h => absurd h (notMem_empty _), subset_refl _, subset_refl _,
      fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _), ?_, ?_⟩
    · intro v; simp; positivity
    · intro v; simp; positivity

end
end LocalLeave.Nibble
