module
public import NibbleIter
public import GraphTheorem
import Mathlib.Tactic
open Finset Classical LocalLeave.Nibble LocalLeave.Auxiliary
namespace LocalLeave.Unconditional
noncomputable section

section TensorLift
variable {X : Type} [Fintype X]
variable (g : X → X → X → ℕ)
variable (hsym : ∀ x y z, g x y z = g y x z ∧ g x y z = g x z y)
variable (hdiag : ∀ x z, g x x z = 0)

omit [Fintype X] in
private theorem g_sym_perm {a b c x y z : X}
    (hsym : ∀ u v w, g u v w = g v u w ∧ g u v w = g u w v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = a ∨ x = b ∨ x = c)
    (hy : y = a ∨ y = b ∨ y = c)
    (hz : z = a ∨ z = b ∨ z = c) :
    g x y z = g a b c := by
  have h12 (u v w : X) : g u v w = g v u w := (hsym u v w).1
  have h23 (u v w : X) : g u v w = g u w v := (hsym u v w).2
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | rfl
    | exact h23 _ _ _
    | exact h12 _ _ _
    | exact (h12 _ _ _).trans (h23 _ _ _)
    | exact (h23 _ _ _).trans (h12 _ _ _)
    | exact ((h12 _ _ _).trans (h23 _ _ _)).trans (h12 _ _ _)

omit [Fintype X] in
private theorem g_zero_of_eq {x y z : X}
    (hsym : ∀ u v w, g u v w = g v u w ∧ g u v w = g u w v)
    (hdiag : ∀ u w, g u u w = 0)
    (heq : x = y ∨ x = z ∨ y = z) : g x y z = 0 := by
  rcases heq with rfl | rfl | rfl
  · exact hdiag x z
  · rw [(hsym x y x).2]; exact hdiag x y
  · rw [(hsym x y y).1, (hsym y x y).2]; exact hdiag y x

private abbrev OrdTriple (idx : X ≃ Fin (Fintype.card X)) :=
  { q : X × X × X // idx q.1 < idx q.2.1 ∧ idx q.2.1 < idx q.2.2 }

private def mkHypergraph (idx : X ≃ Fin (Fintype.card X)) : Hypergraph3 X where
  E := Σ q : OrdTriple idx, Fin (g q.1.1 q.1.2.1 q.1.2.2)
  v0 e := e.1.1.1
  v1 e := e.1.1.2.1
  v2 e := e.1.1.2.2
  ne01 e h := lt_irrefl _ (h ▸ e.1.2.1)
  ne02 e h := lt_irrefl _ (h ▸ (e.1.2.1.trans e.1.2.2))
  ne12 e h := lt_irrefl _ (h ▸ e.1.2.2)

/-- Given three pairwise distinct vertices `a, b, c : X`, sort them by `idx` into `OrdTriple idx`. -/
private def sortTriple (idx : X ≃ Fin (Fintype.card X)) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : OrdTriple idx :=
  if h1 : idx a < idx b then
    if h2 : idx b < idx c then ⟨(a, b, c), h1, h2⟩
    else if h3 : idx a < idx c then
      ⟨(a, c, b), h3, lt_of_le_of_ne (not_lt.mp h2) (fun he => hbc (idx.injective he.symm))⟩
    else
      ⟨(c, a, b), lt_of_le_of_ne (not_lt.mp h3) (fun he => hac (idx.injective he.symm)), h1⟩
  else
    have hba : idx b < idx a :=
      lt_of_le_of_ne (not_lt.mp h1) (fun he => hab (idx.injective he.symm))
    if h2 : idx a < idx c then ⟨(b, a, c), hba, h2⟩
    else if h3 : idx b < idx c then
      ⟨(b, c, a), h3, lt_of_le_of_ne (not_lt.mp h2) (fun he => hac (idx.injective he.symm))⟩
    else
      ⟨(c, b, a), lt_of_le_of_ne (not_lt.mp h3) (fun he => hbc (idx.injective he.symm)), hba⟩

private theorem sortTriple_set (idx : X ≃ Fin (Fintype.card X)) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let q := sortTriple idx hab hac hbc
    ({q.1.1, q.1.2.1, q.1.2.2} : Finset X) = {a, b, c} := by
  unfold sortTriple
  split_ifs
  · rfl
  all_goals (ext u; simp only [mem_insert, mem_singleton]; grind)

private theorem ordTriple_ext_set (idx : X ≃ Fin (Fintype.card X))
    {q₁ q₂ : OrdTriple idx}
    (hset : ({q₁.1.1, q₁.1.2.1, q₁.1.2.2} : Finset X) = {q₂.1.1, q₂.1.2.1, q₂.1.2.2}) :
    q₁ = q₂ := by
  have h1 : ∀ u, (u = q₁.1.1 ∨ u = q₁.1.2.1 ∨ u = q₁.1.2.2) ↔
      (u = q₂.1.1 ∨ u = q₂.1.2.1 ∨ u = q₂.1.2.2) := fun u => by
    have := Finset.ext_iff.mp hset u
    simpa only [mem_insert, mem_singleton] using this
  have hq1_01 := q₁.2.1; have hq1_12 := q₁.2.2; have hq1_02 := hq1_01.trans hq1_12
  have hq2_01 := q₂.2.1; have hq2_12 := q₂.2.2; have hq2_02 := hq2_01.trans hq2_12
  have ha := (h1 q₁.1.1).mp (Or.inl rfl)
  have hb := (h1 q₁.1.2.1).mp (Or.inr (Or.inl rfl))
  have hc := (h1 q₁.1.2.2).mp (Or.inr (Or.inr rfl))
  have heq1 : q₁.1.1 = q₂.1.1 ∧ q₁.1.2.1 = q₂.1.2.1 ∧ q₁.1.2.2 = q₂.1.2.2 := by
    rcases ha with h0 | h0 | h0 <;> rcases hb with h1' | h1' | h1' <;> rcases hc with h2 | h2 | h2
    all_goals try exact ⟨h0, h1', h2⟩
    all_goals exfalso
    all_goals rw [h0] at hq1_01 hq1_02
    all_goals rw [h1'] at hq1_01 hq1_12
    all_goals rw [h2] at hq1_12 hq1_02
    all_goals omega
  apply Subtype.ext
  exact Prod.ext heq1.1 (Prod.ext heq1.2.1 heq1.2.2)

private theorem mkHypergraph_edgesOn_univ (idx : X ≃ Fin (Fintype.card X)) :
    (mkHypergraph g idx).edgesOn univ = univ := by
  ext e; simp [Hypergraph3.edgesOn]

private theorem mkHypergraph_codegOn_univ (idx : X ≃ Fin (Fintype.card X))
    (hsym : ∀ u v w, g u v w = g v u w ∧ g u v w = g u w v)
    (hdiag : ∀ u w, g u u w = 0)
    {x y : X} (hxy : x ≠ y) :
    ((mkHypergraph g idx).codegOn univ x y : ℝ) = ∑ z : X, (g x y z : ℝ) := by
  let H := mkHypergraph g idx
  have hnat : H.codegOn univ x y = ∑ z : X, g x y z := by
    unfold Hypergraph3.codegOn
    rw [mkHypergraph_edgesOn_univ]
    have hcard_sigma : (univ.filter fun e : H.E => H.mem e x ∧ H.mem e y).card =
        ∑ q : OrdTriple idx,
          if (x = q.1.1 ∨ x = q.1.2.1 ∨ x = q.1.2.2) ∧ (y = q.1.1 ∨ y = q.1.2.1 ∨ y = q.1.2.2)
          then g q.1.1 q.1.2.1 q.1.2.2 else 0 := by
      rw [card_eq_sum_ones, sum_filter]
      change (∑ e : (q : OrdTriple idx) × Fin (g q.1.1 q.1.2.1 q.1.2.2),
          if H.mem e x ∧ H.mem e y then 1 else 0) = _
      rw [Fintype.sum_sigma]
      apply sum_congr rfl; intro q _
      by_cases hc : (x = q.1.1 ∨ x = q.1.2.1 ∨ x = q.1.2.2) ∧
          (y = q.1.1 ∨ y = q.1.2.1 ∨ y = q.1.2.2)
      · have hmem (c : Fin (g q.1.1 q.1.2.1 q.1.2.2)) :
            H.mem ⟨q, c⟩ x ∧ H.mem ⟨q, c⟩ y := hc
        simp [hc, hmem]
      · have hnmem (c : Fin (g q.1.1 q.1.2.1 q.1.2.2)) :
            ¬ (H.mem ⟨q, c⟩ x ∧ H.mem ⟨q, c⟩ y) := hc
        simp [hc, hnmem]
    rw [hcard_sigma, ← sum_filter]
    have hsum_z : (∑ z : X, g x y z) =
        ∑ z ∈ univ.filter (fun z : X => z ≠ x ∧ z ≠ y), g x y z := by
      rw [sum_filter]
      apply sum_congr rfl; intro z _
      by_cases hz : z ≠ x ∧ z ≠ y
      · simp [hz]
      · simp only [eq_false hz, ↓reduceIte]
        have heq : x = z ∨ y = z := by by_contra h; push Not at h; exact hz ⟨h.1.symm, h.2.symm⟩
        rcases heq with rfl | rfl
        · exact g_zero_of_eq g hsym hdiag (Or.inr (Or.inl rfl))
        · exact g_zero_of_eq g hsym hdiag (Or.inr (Or.inr rfl))
    rw [hsum_z]
    symm
    refine Finset.sum_bij
      (fun z hz => sortTriple idx hxy (mem_filter.mp hz).2.1.symm (mem_filter.mp hz).2.2.symm)
      ?_ ?_ ?_ ?_
    · intro z hz
      have ⟨hzx, hzy⟩ := (mem_filter.mp hz).2
      have hset := sortTriple_set idx hxy hzx.symm hzy.symm
      have hx : x ∈ ({(sortTriple idx hxy hzx.symm hzy.symm).1.1,
          (sortTriple idx hxy hzx.symm hzy.symm).1.2.1,
          (sortTriple idx hxy hzx.symm hzy.symm).1.2.2} : Finset X) := by
        rw [hset]; simp
      have hy : y ∈ ({(sortTriple idx hxy hzx.symm hzy.symm).1.1,
          (sortTriple idx hxy hzx.symm hzy.symm).1.2.1,
          (sortTriple idx hxy hzx.symm hzy.symm).1.2.2} : Finset X) := by
        rw [hset]; simp
      simp only [mem_filter, mem_univ, true_and]
      simp only [mem_insert, mem_singleton] at hx hy
      exact ⟨hx, hy⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have ⟨hz₁x, hz₁y⟩ := (mem_filter.mp hz₁).2
      have ⟨hz₂x, hz₂y⟩ := (mem_filter.mp hz₂).2
      have hset1 := sortTriple_set idx hxy hz₁x.symm hz₁y.symm
      have hset2 := sortTriple_set idx hxy hz₂x.symm hz₂y.symm
      have hsets : ({x, y, z₁} : Finset X) = {x, y, z₂} := by
        rw [← hset1, heq, hset2]
      have hz₁_mem : z₁ ∈ ({x, y, z₂} : Finset X) := by rw [← hsets]; simp
      simp only [mem_insert, mem_singleton] at hz₁_mem
      rcases hz₁_mem with rfl | rfl | rfl
      · exact absurd rfl hz₁x
      · exact absurd rfl hz₁y
      · rfl
    · intro q hq
      have ⟨hx, hy⟩ := (mem_filter.mp hq).2
      have hq01 : q.1.1 ≠ q.1.2.1 := fun h => lt_irrefl _ (h ▸ q.2.1)
      have hq02 : q.1.1 ≠ q.1.2.2 := fun h => lt_irrefl _ (h ▸ (q.2.1.trans q.2.2))
      have hq12 : q.1.2.1 ≠ q.1.2.2 := fun h => lt_irrefl _ (h ▸ q.2.2)
      have hex_z : ∃ z : X, z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset X) = {q.1.1, q.1.2.1, q.1.2.2} := by
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact ⟨q.1.2.2, hq02.symm, hq12.symm, rfl⟩
        · exact ⟨q.1.2.1, hq01.symm, hq12, by ext u; simp; grind⟩
        · exact ⟨q.1.2.2, hq12.symm, hq02.symm, by ext u; simp; grind⟩
        · exact absurd rfl hxy
        · exact ⟨q.1.1, hq01, hq02, by ext u; simp; grind⟩
        · exact ⟨q.1.2.1, hq12, hq01.symm, by ext u; simp; grind⟩
        · exact ⟨q.1.1, hq02, hq01, by ext u; simp; grind⟩
        · exact absurd rfl hxy
      obtain ⟨z, hzx, hzy, hset_eq⟩ := hex_z
      refine ⟨z, mem_filter.mpr ⟨mem_univ _, hzx, hzy⟩, ?_⟩
      apply ordTriple_ext_set idx
      rw [sortTriple_set, hset_eq]
    · intro z hz
      have ⟨hzx, hzy⟩ := (mem_filter.mp hz).2
      let q := sortTriple idx hxy hzx.symm hzy.symm
      have hset : ({q.1.1, q.1.2.1, q.1.2.2} : Finset X) = {x, y, z} :=
        sortTriple_set idx hxy hzx.symm hzy.symm
      have hq01 : q.1.1 ≠ q.1.2.1 := fun h => lt_irrefl _ (h ▸ q.2.1)
      have hq02 : q.1.1 ≠ q.1.2.2 := fun h => lt_irrefl _ (h ▸ (q.2.1.trans q.2.2))
      have hq12 : q.1.2.1 ≠ q.1.2.2 := fun h => lt_irrefl _ (h ▸ q.2.2)
      have hx : x ∈ ({q.1.1, q.1.2.1, q.1.2.2} : Finset X) := by rw [hset]; simp
      have hy : y ∈ ({q.1.1, q.1.2.1, q.1.2.2} : Finset X) := by rw [hset]; simp
      have hz' : z ∈ ({q.1.1, q.1.2.1, q.1.2.2} : Finset X) := by rw [hset]; simp
      simp only [mem_insert, mem_singleton] at hx hy hz'
      exact g_sym_perm g hsym hxy hzx.symm hzy.symm hx hy hz'
  exact_mod_cast hnat

private theorem mkHypergraph_degOn_univ (idx : X ≃ Fin (Fintype.card X))
    (hsym : ∀ u v w, g u v w = g v u w ∧ g u v w = g u w v)
    (hdiag : ∀ u w, g u u w = 0)
    (x : X) :
    ((mkHypergraph g idx).degOn univ x : ℝ) =
      degree (fun a b c => (g a b c : ℝ)) x := by
  let H := mkHypergraph g idx
  have hsum_codeg : (∑ y ∈ (univ : Finset X).erase x, (H.codegOn univ x y : ℝ)) =
      2 * (H.degOn univ x : ℝ) := by
    exact_mod_cast H.sum_codegOn_eq_two_degOn univ x
  have hsum_eq : (∑ y : X, ∑ z : X, (g x y z : ℝ)) =
      ∑ y ∈ (univ : Finset X).erase x, (H.codegOn univ x y : ℝ) := by
    rw [← sum_erase_add univ (fun y => ∑ z : X, (g x y z : ℝ)) (mem_univ x)]
    have hzx : (∑ z : X, (g x x z : ℝ)) = 0 := by
      apply sum_eq_zero; intro z _; simp [hdiag x z]
    rw [hzx, add_zero]
    apply sum_congr rfl; intro y hy
    have hne : x ≠ y := (mem_erase.mp hy).1.symm
    exact (mkHypergraph_codegOn_univ g idx hsym hdiag hne).symm
  unfold degree
  rw [hsum_eq, hsum_codeg]
  ring

end TensorLift

private def edgeMatch {X : Type} [Fintype X] (H : Hypergraph3 X) (M : Finset H.E)
    (x y z : X) : Prop :=
  ∃ e ∈ M, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H.mem e x ∧ H.mem e y ∧ H.mem e z

/-- Unconditional proof of `AsymptoticStarBound ξ` via the multi-round Rödl nibble
in `NibbleIter.lean`. Zero axioms, zero sorry. -/
public theorem asymptotic_star_bound (ξ : ℝ) (hξ : 0 < ξ) :
    AsymptoticStarBound ξ := by
  obtain ⟨N₀_iter, hiter⟩ := nibble_matching_exists ξ hξ
  let N₀ : ℕ := max 1 N₀_iter
  refine ⟨N₀, 1, zero_le_one, ?_⟩
  intro V _ n hnN hVcard X _ hXcard g hsym hdiag hdeg hcodeg S hScard _
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnN
  have hnN_iter : N₀_iter ≤ n := (le_max_right 1 _).trans hnN
  let idx : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let H := mkHypergraph g idx
  have hdeg_H (x : X) :
      (n : ℝ) ^ 7 - (n : ℝ) ^ 5 ≤ (H.degOn univ x : ℝ) ∧ (H.degOn univ x : ℝ) ≤ (n : ℝ) ^ 7 := by
    rw [mkHypergraph_degOn_univ g idx hsym hdiag x]
    exact hdeg x
  have hcodeg_H (x y : X) (hne : x ≠ y) :
      (H.codegOn univ x y : ℝ) ≤ 3 * (n : ℝ) ^ 7 / (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [mkHypergraph_codegOn_univ g idx hsym hdiag hne]
    let t := ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
    have ht_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ) := Nat.le_ceil _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpow_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    exact (hcodeg x y).trans (div_le_div_of_nonneg_left (by positivity) hpow_pos ht_ge)
  obtain ⟨M, hMdisj, hMstar⟩ :=
    hiter X V H S n hnN_iter hXcard hVcard hScard hdeg_H hcodeg_H
  have hMatch : Matching (edgeMatch H M) := {
    flip := by
      rintro x y z ⟨e, heM, hxy, hxz, hyz, hx, hy, hz⟩
      exact ⟨e, heM, hxy.symm, hyz, hxz, hy, hx, hz⟩
    swap := by
      rintro x y z ⟨e, heM, hxy, hxz, hyz, hx, hy, hz⟩
      exact ⟨e, heM, hxz, hxy, hyz.symm, hx, hz, hy⟩
    unique := by
      rintro x y z b c ⟨e₁, he₁, hxy, hxz, hyz, hx₁, hy₁, _⟩
        ⟨e₂, he₂, hxb, hxc, hbc, hx₂, hb₂, hc₂⟩
      have heeq : e₁ = e₂ := by
        by_contra hne
        exact hMdisj e₁ he₁ e₂ he₂ hne x ⟨hx₁, hx₂⟩
      subst heeq
      have hset : ({H.v0 e₁, H.v1 e₁, H.v2 e₁} : Finset X) = {x, b, c} := by
        have hsub : ({x, b, c} : Finset X) ⊆ {H.v0 e₁, H.v1 e₁, H.v2 e₁} := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu ⊢
          rcases hu with rfl | rfl | rfl
          · exact hx₁
          · exact hb₂
          · exact hc₂
        have hc1 : ({x, b, c} : Finset X).card = 3 := by
          rw [card_insert_of_notMem (by simp [hxb, hxc]),
              card_insert_of_notMem (by simp [hbc]), card_singleton]
        have hc2 : ({H.v0 e₁, H.v1 e₁, H.v2 e₁} : Finset X).card = 3 := by
          rw [card_insert_of_notMem (by simp [H.ne01 e₁, H.ne02 e₁]),
              card_insert_of_notMem (by simp [H.ne12 e₁]), card_singleton]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hy_mem : y ∈ ({x, b, c} : Finset X) := by
        rw [← hset]
        simpa only [mem_insert, mem_singleton, Hypergraph3.mem] using hy₁
      simp only [mem_insert, mem_singleton] at hy_mem
      rcases hy_mem with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr rfl }
  have hsupp : ∀ x y z, edgeMatch H M x y z → 0 < g x y z := by
    rintro x y z ⟨e, _, hxy, hxz, hyz, hx, hy, hz⟩
    have hge : 0 < g (H.v0 e) (H.v1 e) (H.v2 e) :=
      Nat.pos_of_ne_zero (Fin.pos e.2).ne'
    have hpe := g_sym_perm g hsym hxy hxz hyz hx hy hz
    omega
  have hcov_iff (x : X) : (∃ y z, edgeMatch H M x y z) ↔ (∃ e ∈ M, H.mem e x) := by
    constructor
    · rintro ⟨y, z, e, heM, _, _, _, hx, _, _⟩
      exact ⟨e, heM, hx⟩
    · rintro ⟨e, heM, hx⟩
      rcases hx with rfl | rfl | rfl
      · exact ⟨H.v1 e, H.v2 e, e, heM, H.ne01 e, H.ne02 e, H.ne12 e,
          Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨H.v0 e, H.v2 e, e, heM, (H.ne01 e).symm, H.ne12 e, H.ne02 e,
          Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨H.v0 e, H.v1 e, e, heM, (H.ne02 e).symm, (H.ne12 e).symm, H.ne01 e,
          Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩
  refine ⟨edgeMatch H M, hMatch, hsupp, fun v => ?_⟩
  rw [one_mul]
  refine (Nat.cast_le.mpr ?_).trans (hMstar v)
  apply le_of_eq
  apply Finset.card_bij (fun x _ => x)
  · intro x hx
    have ⟨hxS, hnc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxS, fun hc => hnc ((hcov_iff x).mpr hc)⟩
  · intro _ _ _ _ h; exact h
  · intro x hx
    have ⟨hxS, hnc⟩ := mem_filter.mp hx
    exact ⟨x, mem_filter.mpr ⟨hxS, fun hc => hnc ((hcov_iff x).mp hc)⟩, rfl⟩

/-- Unconditional Theorem 2 (integral local deficit bound on any finite simple graph
with allowed triangles): zero extra hypotheses, zero axioms, zero sorry. -/
public theorem unconditional_integral_deficit_bound (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V : Type} [Fintype V] (A : AllowedGraph V) (p : ℝ),
        1 ≤ p → p ≤ 7 →
        ∃ P : V → V → V → Prop,
          (∀ {u v w}, P u v w → P v u w) ∧
          (∀ {u v w}, P u v w → P u w v) ∧
          (∀ {u v w}, P u v w → A.tri u v w) ∧
          (∀ {u v w w'}, P u v w → P u v w' → w = w') ∧
          (∑ v, A.leaveDeg P v ^ p) ^ (1 / p) ≤
            3 / 2 * (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) +
              C * (Fintype.card V : ℝ) ^ (1 / p + 2 / 3 + ξ) :=
  AllowedGraph.integral_deficit_bound ξ hξ (asymptotic_star_bound ξ hξ)

end
end LocalLeave.Unconditional
