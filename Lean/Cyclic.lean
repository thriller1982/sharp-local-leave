module
public import GraphTheorem
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Cyclic
noncomputable section

open LocalLeave.Auxiliary

/-- Cyclic distance set {±1, …, ±h} inside ZMod q. -/
@[expose] public def distSet (q h : ℕ) : Finset (ZMod q) :=
  (Icc 1 h).image (fun d : ℕ => (d : ZMod q)) ∪
  (Icc 1 h).image (fun d : ℕ => -(d : ZMod q))

private theorem natCast_ne_zero {q d : ℕ} (hd1 : 1 ≤ d) (hdq : d < q) :
    (d : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have hdvd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp h
  have hle : q ≤ d := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem natCast_inj_on_Icc {q h : ℕ} (hh : h < q) :
    Set.InjOn (fun d : ℕ => (d : ZMod q)) ↑(Icc 1 h) := by
  have : NeZero q := ⟨by omega⟩
  intro a ha b hb hab
  simp only [mem_coe, mem_Icc] at ha hb
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact hval

private theorem zero_notMem_distSet {q h : ℕ} (hh2 : 2 * h < q) :
    (0 : ZMod q) ∉ distSet q h := by
  unfold distSet
  simp only [mem_union, mem_image, mem_Icc, not_or, not_exists, not_and]
  refine ⟨fun d hd heq => natCast_ne_zero hd.1 (by omega) heq,
    fun d hd heq => natCast_ne_zero hd.1 (by omega) (neg_eq_zero.mp heq)⟩

private theorem neg_mem_distSet {q h : ℕ} {z : ZMod q} :
    -z ∈ distSet q h ↔ z ∈ distSet q h := by
  unfold distSet
  simp only [mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨d, hd, h1⟩ | ⟨d, hd, h1⟩)
    · right; exact ⟨d, hd, by rw [← neg_neg z, ← h1]⟩
    · left; exact ⟨d, hd, neg_inj.mp h1⟩
  · rintro (⟨d, hd, h1⟩ | ⟨d, hd, h1⟩)
    · right; exact ⟨d, hd, by rw [h1]⟩
    · left; exact ⟨d, hd, by rw [← neg_neg (d : ZMod q), h1]⟩

private theorem distSet_card {q h : ℕ} (hh2 : 2 * h < q) :
    (distSet q h).card = 2 * h := by
  have : NeZero q := ⟨by omega⟩
  have hdisj : Disjoint ((Icc 1 h).image (fun d : ℕ => (d : ZMod q)))
      ((Icc 1 h).image (fun d : ℕ => -(d : ZMod q))) := by
    rw [disjoint_left]
    intro z h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
    obtain ⟨b, hb, hb_eq⟩ := mem_image.mp h2
    simp only [mem_Icc] at ha hb
    have hsum : ((a + b : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [eq_neg_iff_add_eq_zero.mp hb_eq.symm]
    have hdvd : q ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) q).mp hsum
    have hle : q ≤ a + b := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold distSet
  rw [card_union_of_disjoint hdisj,
    card_image_of_injOn (natCast_inj_on_Icc (by omega)),
    card_image_of_injOn (fun a ha b hb hab => natCast_inj_on_Icc (by omega) ha hb (neg_inj.mp hab)),
    Nat.card_Icc]
  omega

private theorem distSet_eq_erase_zero {q h : ℕ} [NeZero q] (hq : 2 * h + 1 = q) :
    distSet q h = univ.erase 0 := by
  apply eq_of_subset_of_card_le
  · intro z hz
    refine mem_erase.mpr ⟨?_, mem_univ z⟩
    rintro rfl
    exact zero_notMem_distSet (by omega) hz
  · rw [distSet_card (by omega), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega

/-- General cyclic graph on m classes of size q with internal cyclic distances 1..h,
all cross edges, and precisely the triangles meeting two classes permitted. -/
@[expose] public def cyclicGraph (m q h : ℕ) (hh2 : 2 * h < q) :
    AllowedGraph (Fin m × ZMod q) where
  adj u v := u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ (v.2 - u.2) ∈ distSet q h)
  symm := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (hne | ⟨rfl, hd⟩)
    · exact Or.inl hne.symm
    · right
      refine ⟨rfl, ?_⟩
      rw [show x - y = -(y - x) by ring]
      exact neg_mem_distSet.mpr hd
  loopless := by
    rintro ⟨i, x⟩ (hne | ⟨_, hd⟩)
    · exact hne rfl
    · rw [sub_self] at hd
      exact zero_notMem_distSet hh2 hd
  tri u v w :=
    (u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ (v.2 - u.2) ∈ distSet q h)) ∧
    (v.1 ≠ w.1 ∨ (v.1 = w.1 ∧ (w.2 - v.2) ∈ distSet q h)) ∧
    (w.1 ≠ u.1 ∨ (w.1 = u.1 ∧ (u.2 - w.2) ∈ distSet q h)) ∧
    (u.1 = v.1 ∨ v.1 = w.1 ∨ w.1 = u.1) ∧
    ¬ (u.1 = v.1 ∧ v.1 = w.1)
  tri_flip := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨h1, h2, h3, h4, h5⟩
    have sym (a b : Fin m × ZMod q)
        (hab : a.1 ≠ b.1 ∨ (a.1 = b.1 ∧ (b.2 - a.2) ∈ distSet q h)) :
        b.1 ≠ a.1 ∨ (b.1 = a.1 ∧ (a.2 - b.2) ∈ distSet q h) := by
      rcases hab with hne | ⟨he, hd⟩
      · exact Or.inl hne.symm
      · right; refine ⟨he.symm, ?_⟩
        rw [show a.2 - b.2 = -(b.2 - a.2) by ring]
        exact neg_mem_distSet.mpr hd
    refine ⟨sym _ _ h1, sym _ _ h3, sym _ _ h2, ?_, fun ⟨ha, hb⟩ => h5 ⟨ha.symm, ha.trans hb⟩⟩
    rcases h4 with h4 | h4 | h4
    · exact Or.inl h4.symm
    · exact Or.inr (Or.inr h4.symm)
    · exact Or.inr (Or.inl h4.symm)
  tri_swap := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨h1, h2, h3, h4, h5⟩
    have sym (a b : Fin m × ZMod q)
        (hab : a.1 ≠ b.1 ∨ (a.1 = b.1 ∧ (b.2 - a.2) ∈ distSet q h)) :
        b.1 ≠ a.1 ∨ (b.1 = a.1 ∧ (a.2 - b.2) ∈ distSet q h) := by
      rcases hab with hne | ⟨he, hd⟩
      · exact Or.inl hne.symm
      · right; refine ⟨he.symm, ?_⟩
        rw [show a.2 - b.2 = -(b.2 - a.2) by ring]
        exact neg_mem_distSet.mpr hd
    refine ⟨sym _ _ h3, sym _ _ h2, sym _ _ h1, ?_, fun ⟨ha, hb⟩ => h5 ⟨ha.trans hb, hb.symm⟩⟩
    rcases h4 with h4 | h4 | h4
    · exact Or.inr (Or.inr h4.symm)
    · exact Or.inr (Or.inl h4.symm)
    · exact Or.inl h4.symm
  tri_adj := fun h => h.1

/-- When 2h + 1 = q, the cyclic graph is a complete graph. -/
public theorem cyclicGraph_complete {m q h : ℕ} [NeZero q] (hq : 2 * h + 1 = q)
    {u v : Fin m × ZMod q} (hne : u ≠ v) :
    (cyclicGraph m q h (by omega)).adj u v := by
  by_cases h1 : u.1 = v.1
  · right
    refine ⟨h1, ?_⟩
    rw [distSet_eq_erase_zero hq]
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro hsub
    apply hne
    exact Prod.ext h1 (sub_eq_zero.mp hsub).symm
  · exact Or.inl h1

private theorem deg_cyclic {m q h : ℕ} [NeZero q] (hh2 : 2 * h < q)
    (v : Fin m × ZMod q) :
    (cyclicGraph m q h hh2).deg v = ((m - 1 : ℕ) * q : ℝ) + 2 * (h : ℝ) := by
  unfold AllowedGraph.deg
  have hsplit : (univ.filter fun u : Fin m × ZMod q => (cyclicGraph m q h hh2).adj v u) =
      (univ.filter fun u : Fin m × ZMod q => v.1 ≠ u.1) ∪
      (univ.filter fun u : Fin m × ZMod q => v.1 = u.1 ∧ (u.2 - v.2) ∈ distSet q h) := by
    ext u
    simp [cyclicGraph]
  have hdisj : Disjoint (univ.filter fun u : Fin m × ZMod q => v.1 ≠ u.1)
      (univ.filter fun u : Fin m × ZMod q => v.1 = u.1 ∧ (u.2 - v.2) ∈ distSet q h) := by
    rw [disjoint_left]
    intro u h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h1 h2.1
  have hc1 : (univ.filter fun u : Fin m × ZMod q => v.1 ≠ u.1).card = (m - 1) * q := by
    have heq : (univ.filter fun u : Fin m × ZMod q => v.1 ≠ u.1) =
        (univ.erase v.1) ×ˢ (univ : Finset (ZMod q)) := by
      ext ⟨j, y⟩
      simp [eq_comm]
    rw [heq, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ,
      Fintype.card_fin, ZMod.card]
  have hc2 : (univ.filter fun u : Fin m × ZMod q =>
      v.1 = u.1 ∧ (u.2 - v.2) ∈ distSet q h).card = 2 * h := by
    rw [← distSet_card hh2]
    apply Finset.card_bij (fun u _ => u.2 - v.2)
    · intro u hu; exact (mem_filter.mp hu).2.2
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (mem_filter.mp hu₁).2.1
      have h2 := (mem_filter.mp hu₂).2.1
      exact Prod.ext (h1.symm.trans h2) (sub_left_inj.mp heq)
    · intro d hd
      exact ⟨(v.1, d + v.2), mem_filter.mpr ⟨mem_univ _, rfl, by simpa using hd⟩, by ring⟩
  rw [hsplit, card_union_of_disjoint hdisj, hc1, hc2]
  push_cast
  ring

private theorem completions_internal {m q h : ℕ} [NeZero q] (hh2 : 2 * h < q)
    {u v : Fin m × ZMod q} (heq : u.1 = v.1) (hd : (v.2 - u.2) ∈ distSet q h) :
    (cyclicGraph m q h hh2).completions u v = ((m - 1 : ℕ) * q : ℝ) := by
  unfold AllowedGraph.completions
  have hset : (univ.filter fun w : Fin m × ZMod q => (cyclicGraph m q h hh2).tri u v w) =
      (univ.erase u.1) ×ˢ (univ : Finset (ZMod q)) := by
    ext ⟨k, z⟩
    rw [mem_filter, mem_product, mem_erase]
    simp only [mem_univ, true_and, and_true]
    constructor
    · intro htri hk
      exact htri.2.2.2.2 ⟨heq, heq.symm.trans hk.symm⟩
    · intro hk
      have hvk : v.1 ≠ k := heq ▸ hk.symm
      exact ⟨Or.inr ⟨heq, hd⟩, Or.inl hvk, Or.inl hk, Or.inl heq, fun h => hk (h.1.trans h.2).symm⟩
  rw [hset, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ,
    Fintype.card_fin, ZMod.card]
  push_cast
  rfl

private theorem completions_cross {m q h : ℕ} [NeZero q] (hh2 : 2 * h < q)
    {u v : Fin m × ZMod q} (hne : u.1 ≠ v.1) :
    (cyclicGraph m q h hh2).completions u v = 4 * (h : ℝ) := by
  unfold AllowedGraph.completions
  have hset : (univ.filter fun w : Fin m × ZMod q => (cyclicGraph m q h hh2).tri u v w) =
      (univ.filter fun w : Fin m × ZMod q => w.1 = u.1 ∧ (u.2 - w.2) ∈ distSet q h) ∪
      (univ.filter fun w : Fin m × ZMod q => w.1 = v.1 ∧ (w.2 - v.2) ∈ distSet q h) := by
    ext ⟨k, z⟩
    rw [mem_union, mem_filter, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · intro htri
      rcases htri.2.2.2.1 with h1 | h1 | h1
      · exact False.elim (hne h1)
      · right
        refine ⟨h1.symm, ?_⟩
        rcases htri.2.1 with hne2 | ⟨_, hd2⟩
        · exact False.elim (hne2 h1)
        · exact hd2
      · left
        refine ⟨h1, ?_⟩
        rcases htri.2.2.1 with hne3 | ⟨_, hd3⟩
        · exact False.elim (hne3 h1)
        · exact hd3
    · rintro (⟨rfl, hd⟩ | ⟨rfl, hd⟩)
      · exact ⟨Or.inl hne, Or.inl hne.symm, Or.inr ⟨rfl, hd⟩, Or.inr (Or.inr rfl), fun h => hne h.1⟩
      · exact ⟨Or.inl hne, Or.inr ⟨rfl, hd⟩, Or.inl hne.symm, Or.inr (Or.inl rfl), fun h => hne h.1⟩
  have hdisj : Disjoint
      (univ.filter fun w : Fin m × ZMod q => w.1 = u.1 ∧ (u.2 - w.2) ∈ distSet q h)
      (univ.filter fun w : Fin m × ZMod q => w.1 = v.1 ∧ (w.2 - v.2) ∈ distSet q h) := by
    rw [disjoint_left]
    intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hc1 : (univ.filter fun w : Fin m × ZMod q =>
      w.1 = u.1 ∧ (u.2 - w.2) ∈ distSet q h).card = 2 * h := by
    rw [← distSet_card hh2]
    apply Finset.card_bij (fun w _ => u.2 - w.2)
    · intro w hw; exact (mem_filter.mp hw).2.2
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (mem_filter.mp hw₁).2.1
      have h2 := (mem_filter.mp hw₂).2.1
      exact Prod.ext (h1.trans h2.symm) (sub_right_inj.mp heq)
    · intro d hd
      exact ⟨(u.1, u.2 - d), mem_filter.mpr ⟨mem_univ _, rfl, by simpa using hd⟩, by ring⟩
  have hc2 : (univ.filter fun w : Fin m × ZMod q =>
      w.1 = v.1 ∧ (w.2 - v.2) ∈ distSet q h).card = 2 * h := by
    rw [← distSet_card hh2]
    apply Finset.card_bij (fun w _ => w.2 - v.2)
    · intro w hw; exact (mem_filter.mp hw).2.2
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (mem_filter.mp hw₁).2.1
      have h2 := (mem_filter.mp hw₂).2.1
      exact Prod.ext (h1.trans h2.symm) (sub_left_inj.mp heq)
    · intro d hd
      exact ⟨(v.1, d + v.2), mem_filter.mpr ⟨mem_univ _, rfl, by simpa using hd⟩, by ring⟩
  rw [hset, card_union_of_disjoint hdisj, hc1, hc2]
  push_cast
  ring

/-- Every vertex in the cyclic graph has the exact common deficit 2/3 ((m-1)q - 4h). -/
public theorem vertexDeficit_cyclic {m q h : ℕ} [NeZero q] (hm : 3 ≤ m) (hh2 : 2 * h < q)
    (v : Fin m × ZMod q) :
    (cyclicGraph m q h hh2).vertexDeficit v =
      (2 / 3 : ℝ) * (((m - 1 : ℕ) * q : ℝ) - 4 * (h : ℝ)) := by
  have hm1 : 2 ≤ m - 1 := by omega
  have h4h : 4 * h ≤ (m - 1) * q := by nlinarith
  have h4h_r : 4 * (h : ℝ) ≤ ((m - 1 : ℕ) * q : ℝ) := by exact_mod_cast h4h
  have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) * (((m - 1 : ℕ) * q : ℝ) - 4 * (h : ℝ)) := by linarith
  unfold AllowedGraph.vertexDeficit
  apply le_antisymm
  · apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hpos
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    split
    next hadj =>
      unfold AllowedGraph.edgeDeficit
      rw [deg_cyclic hh2 v, deg_cyclic hh2 u, max_self]
      rcases hadj with hne | ⟨heq, hd⟩
      · rw [completions_cross hh2 hne]
        apply max_le hpos
        linarith
      · rw [completions_internal hh2 heq hd]
        apply max_le hpos
        linarith
    next => exact hpos
  · let j : Fin m := ⟨(v.1.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hne : v.1 ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [j] at hv
      have hlt := v.1.isLt
      by_cases hlast : v.1.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have h1 : v.1.val + 1 = m := by omega
        rw [h1, Nat.mod_self] at hv; omega
    let u : Fin m × ZMod q := (j, v.2)
    have hadj : (cyclicGraph m q h hh2).adj v u := Or.inl hne
    have hed : (cyclicGraph m q h hh2).edgeDeficit v u =
        (2 / 3 : ℝ) * (((m - 1 : ℕ) * q : ℝ) - 4 * (h : ℝ)) := by
      unfold AllowedGraph.edgeDeficit
      rw [deg_cyclic hh2 v, deg_cyclic hh2 u, max_self,
        completions_cross hh2 hne]
      have heq2 : (2 / 3 : ℝ) * (((m - 1 : ℕ) * q : ℝ) + 2 * (h : ℝ)) - 4 * (h : ℝ) =
          (2 / 3 : ℝ) * (((m - 1 : ℕ) * q : ℝ) - 4 * (h : ℝ)) := by ring
      rw [heq2, max_eq_right hpos]
    rw [← hed]
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨u, mem_univ _, by simp [hadj]⟩)

/-- Every edge of the cyclic graph has strictly positive completion count when h ≥ 1. -/
public theorem cyclic_completions_pos {m q h : ℕ} [NeZero q] (hm : 3 ≤ m) (hh1 : 1 ≤ h)
    (hh2 : 2 * h < q) {u v : Fin m × ZMod q} (hadj : (cyclicGraph m q h hh2).adj u v) :
    0 < (cyclicGraph m q h hh2).completions u v := by
  rcases hadj with hne | ⟨heq, hd⟩
  · rw [completions_cross hh2 hne]
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    linarith
  · rw [completions_internal hh2 heq hd]
    have hm1 : 2 ≤ m - 1 := by omega
    have hq1 : 1 ≤ q := by omega
    have : 0 < (m - 1) * q := by nlinarith
    exact_mod_cast this

/-- Universal leave lower bound for any edge-disjoint allowed triangle packing P
on the cyclic graph, in every finite p-norm (p ≥ 1). -/
public theorem cyclic_moment_lower {m q h : ℕ} [NeZero q] (hm : 3 ≤ m) (hh2 : 2 * h < q)
    (P : (Fin m × ZMod q) → (Fin m × ZMod q) → (Fin m × ZMod q) → Prop)
    (hflip : ∀ {u v w}, P u v w → P v u w)
    (hswap : ∀ {u v w}, P u v w → P u w v)
    (hall : ∀ {u v w}, P u v w → (cyclicGraph m q h hh2).tri u v w)
    (hdisj : ∀ {u v w w'}, P u v w → P u v w' → w = w')
    (p : ℝ) (hp : 1 ≤ p) :
    (3 / 2 : ℝ) * (∑ v, (cyclicGraph m q h hh2).vertexDeficit v ^ p) ^ (1 / p) ≤
      (∑ v, (cyclicGraph m q h hh2).leaveDeg P v ^ p) ^ (1 / p) := by
  let G := cyclicGraph m q h hh2
  let V := Fin m × ZMod q
  let I : Finset (V × V) := univ.filter fun e => e.1.1 = e.2.1 ∧ (e.2.2 - e.1.2) ∈ distSet q h
  let CovInt : Finset (V × V) := univ.filter fun e =>
    e.1.1 = e.2.1 ∧ (e.2.2 - e.1.2) ∈ distSet q h ∧ ∃ w, P e.1 e.2 w
  let CovCross : Finset (V × V) := univ.filter fun e =>
    e.1.1 ≠ e.2.1 ∧ ∃ w, P e.1 e.2 w
  let CovAll : Finset (V × V) := univ.filter fun e => G.adj e.1 e.2 ∧ ∃ w, P e.1 e.2 w
  have hI_card : I.card = m * q * (2 * h) := by
    have hbij : I.card = (univ ×ˢ distSet q h : Finset (V × ZMod q)).card := by
      apply Finset.card_bij (fun e _ => (e.1, e.2.2 - e.1.2))
      · intro e he
        exact mem_product.mpr ⟨mem_univ _, (mem_filter.mp he).2.2⟩
      · intro e₁ he₁ e₂ he₂ heq
        have h1 := (mem_filter.mp he₁).2.1
        have h2 := (mem_filter.mp he₂).2.1
        have ⟨hf, hs⟩ := Prod.mk.inj heq
        have h22 : e₁.2.2 = e₂.2.2 := by rw [hf] at hs; exact sub_left_inj.mp hs
        exact Prod.ext hf (Prod.ext (h1.symm.trans (congrArg Prod.fst hf |>.trans h2)) h22)
      · intro ⟨v, d⟩ hvd
        have hd : d ∈ distSet q h := (mem_product.mp hvd).2
        refine ⟨(v, (v.1, d + v.2)), mem_filter.mpr ⟨mem_univ _, rfl, by simpa using hd⟩, ?_⟩
        exact Prod.ext rfl (by ring)
    rw [hbij, card_product, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      distSet_card hh2]
  have hCovInt_le : CovInt.card ≤ I.card := by
    apply card_le_card
    intro e he
    simp only [CovInt, I, mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.1⟩
  have hCovCross_le : CovCross.card ≤ 2 * I.card := by
    have hsub : CovCross.card ≤ (univ ×ˢ I : Finset (Bool × (V × V))).card := by
      have wit (e : V × V) (he : e ∈ CovCross) :
          ∃ b : Bool, ∃ p ∈ I,
            (b = false → p.1 = e.1 ∧ P p.1 p.2 e.2) ∧
            (b = true → p.1 = e.2 ∧ P p.1 p.2 e.1) := by
        simp only [CovCross, mem_filter, mem_univ, true_and] at he
        obtain ⟨hne, w, hP⟩ := he
        have htri := hall hP
        rcases htri.2.2.2.1 with h1 | h1 | h1
        · exact False.elim (hne h1)
        · have hd : (w.2 - e.2.2) ∈ distSet q h := by
            rcases htri.2.1 with hne2 | ⟨_, hd2⟩
            · exact False.elim (hne2 h1)
            · exact hd2
          refine ⟨true, (e.2, w), mem_filter.mpr ⟨mem_univ _, h1, hd⟩,
            (fun h => Bool.noConfusion h), (fun _ => ⟨rfl, hswap (hflip hP)⟩)⟩
        · have hd : (w.2 - e.1.2) ∈ distSet q h := by
            rcases htri.2.2.1 with hne3 | ⟨_, hd3⟩
            · exact False.elim (hne3 h1)
            · rw [show w.2 - e.1.2 = -(e.1.2 - w.2) by ring]
              exact neg_mem_distSet.mpr hd3
          refine ⟨false, (e.1, w), mem_filter.mpr ⟨mem_univ _, h1.symm, hd⟩,
            (fun _ => ⟨rfl, hswap hP⟩), (fun h => Bool.noConfusion h)⟩
      let φ : ∀ e, e ∈ CovCross → Bool × (V × V) := fun e he =>
        (choose (wit e he), choose (choose_spec (wit e he)))
      apply Finset.card_le_card_of_injOn (fun e => if h : e ∈ CovCross then φ e h else (false, e))
      · intro e he
        have he' : e ∈ CovCross := mem_coe.mp he
        have hφ : (if h : e ∈ CovCross then φ e h else (false, e)) = φ e he' := by simp [he']
        dsimp only
        rw [hφ]
        exact mem_product.mpr ⟨mem_univ _, (choose_spec (choose_spec (wit e he'))).1⟩
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' : e₁ ∈ CovCross := mem_coe.mp he₁
        have he₂' : e₂ ∈ CovCross := mem_coe.mp he₂
        have hφ1 : (if h : e₁ ∈ CovCross then φ e₁ h else (false, e₁)) = φ e₁ he₁' := by simp [he₁']
        have hφ2 : (if h : e₂ ∈ CovCross then φ e₂ h else (false, e₂)) = φ e₂ he₂' := by simp [he₂']
        dsimp only at heq
        rw [hφ1, hφ2] at heq
        have ⟨hb, hp⟩ := Prod.mk.inj heq
        have hs1 := (choose_spec (choose_spec (wit e₁ he₁'))).2
        have hs2 := (choose_spec (choose_spec (wit e₂ he₂'))).2
        cases hcb : choose (wit e₁ he₁')
        · have h1 := hs1.1 hcb
          have h2 := hs2.1 (hb.symm.trans hcb)
          have hfst : e₁.1 = e₂.1 := h1.1.symm.trans (congrArg Prod.fst hp |>.trans h2.1)
          have hP1 := h1.2
          rw [hp] at hP1
          have hsnd : e₁.2 = e₂.2 := hdisj hP1 h2.2
          exact Prod.ext hfst hsnd
        · have h1 := hs1.2 hcb
          have h2 := hs2.2 (hb.symm.trans hcb)
          have hsnd : e₁.2 = e₂.2 := h1.1.symm.trans (congrArg Prod.fst hp |>.trans h2.1)
          have hP1 := h1.2
          rw [hp] at hP1
          have hfst : e₁.1 = e₂.1 := hdisj hP1 h2.2
          exact Prod.ext hfst hsnd
    simpa [card_product] using hsub
  have hCovAll_eq : CovAll = CovInt ∪ CovCross := by
    ext e
    simp only [CovAll, CovInt, CovCross, mem_union, mem_filter, mem_univ, true_and, G, cyclicGraph]
    tauto
  have hCovAll_le : CovAll.card ≤ 3 * (m * q * (2 * h)) := by
    rw [hCovAll_eq]
    calc (CovInt ∪ CovCross).card
        ≤ CovInt.card + CovCross.card := card_union_le _ _
      _ ≤ I.card + 2 * I.card := Nat.add_le_add hCovInt_le hCovCross_le
      _ = 3 * (m * q * (2 * h)) := by rw [hI_card]; ring
  have hsum_cov : (∑ v : V, ((univ.filter fun u : V => G.adj v u ∧ ∃ w, P v u w).card : ℝ)) =
      (CovAll.card : ℝ) := by
    have hnat : (∑ v : V, (univ.filter fun u : V => G.adj v u ∧ ∃ w, P v u w).card) =
        CovAll.card := by
      have h1 : CovAll = univ.biUnion (fun v : V =>
          (univ.filter fun u : V => G.adj v u ∧ ∃ w, P v u w).image (fun u => (v, u))) := by
        ext ⟨v, u⟩
        simp [CovAll]
      rw [h1, card_biUnion]
      · apply sum_congr rfl
        intro v _
        rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro ⟨v, u⟩ h1 h2
        simp only [mem_image] at h1 h2
        obtain ⟨_, _, he1⟩ := h1
        obtain ⟨_, _, he2⟩ := h2
        exact hne ((congrArg Prod.fst he1).trans (congrArg Prod.fst he2).symm)
    exact_mod_cast hnat
  have hleave_add (v : V) : G.leaveDeg P v +
      ((univ.filter fun u : V => G.adj v u ∧ ∃ w, P v u w).card : ℝ) = G.deg v := by
    unfold AllowedGraph.leaveDeg AllowedGraph.deg
    have hnat : (univ.filter fun u : V => G.adj v u ∧ ¬ ∃ w, P v u w).card +
        (univ.filter fun u : V => G.adj v u ∧ ∃ w, P v u w).card =
        (univ.filter fun u : V => G.adj v u).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext u
        simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases hex : ∃ w, P v u w <;> simp [hex]
      · rw [disjoint_left]
        intro u h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact h1.2 h2.2
    exact_mod_cast hnat
  have hmass : (m * q : ℝ) * (((m - 1 : ℕ) * q : ℝ) - 4 * (h : ℝ)) ≤
      ∑ v : V, G.leaveDeg P v := by
    have hdeg_sum : (∑ v : V, G.deg v) =
        (m * q : ℝ) * (((m - 1 : ℕ) * q : ℝ) + 2 * (h : ℝ)) := by
      simp_rw [show ∀ v : V, G.deg v = ((m - 1 : ℕ) * q : ℝ) + 2 * (h : ℝ) from
        deg_cyclic hh2]
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
      push_cast
      ring
    have htot : (∑ v : V, G.leaveDeg P v) + (CovAll.card : ℝ) =
        (m * q : ℝ) * (((m - 1 : ℕ) * q : ℝ) + 2 * (h : ℝ)) := by
      rw [← hsum_cov, ← sum_add_distrib]
      simp_rw [hleave_add]
      exact hdeg_sum
    have hcov_r : (CovAll.card : ℝ) ≤ 3 * ((m * q : ℝ) * (2 * (h : ℝ))) := by
      have : (CovAll.card : ℝ) ≤ ((3 * (m * q * (2 * h)) : ℕ) : ℝ) := by
        exact_mod_cast hCovAll_le
      push_cast at this
      linarith
    linarith
  let n : ℝ := (m * q : ℝ)
  have hn : 0 < n := by
    dsimp only [n]
    have hq1 : 1 ≤ q := by omega
    have hmq : 0 < m * q := by nlinarith
    have : (0 : ℝ) < ((m * q : ℕ) : ℝ) := by exact_mod_cast hmq
    push_cast at this
    exact this
  have hcardV : (Fintype.card V : ℝ) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    push_cast; rfl
  let L : ℝ := ((m - 1 : ℕ) * q : ℝ) - 4 * (h : ℝ)
  have hL : 0 ≤ L := by
    have hm1 : 2 ≤ m - 1 := by omega
    have h1 : (4 * h : ℕ) ≤ (m - 1) * q := by nlinarith
    have h2 : 4 * (h : ℝ) ≤ ((m - 1 : ℕ) * q : ℝ) := by exact_mod_cast h1
    linarith
  have hp0 : 0 < p := by linarith
  have hJ := (convexOn_rpow hp).map_sum_le (t := univ) (w := fun _ : V => n⁻¹)
    (p := fun v => G.leaveDeg P v) (fun _ _ => by positivity) (by
      rw [sum_const, card_univ, nsmul_eq_mul, hcardV, mul_inv_cancel₀ hn.ne'])
    (fun v _ => Nat.cast_nonneg _)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hpow_le : n * L ^ p ≤ ∑ v : V, G.leaveDeg P v ^ p := by
    have havg : L ≤ n⁻¹ * ∑ v : V, G.leaveDeg P v := (le_inv_mul_iff₀ hn).mpr hmass
    exact (le_inv_mul_iff₀ hn).mp ((Real.rpow_le_rpow hL havg hp0.le).trans hJ)
  have hnorm_ge : n ^ (1 / p) * L ≤ (∑ v : V, G.leaveDeg P v ^ p) ^ (1 / p) := by
    have hr := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow hn.le (Real.rpow_nonneg hL _), ← Real.rpow_mul hL,
      mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    exact hr
  have hdef_norm : (∑ v : V, G.vertexDeficit v ^ p) ^ (1 / p) =
      n ^ (1 / p) * ((2 / 3 : ℝ) * L) := by
    simp_rw [show ∀ v : V, G.vertexDeficit v = (2 / 3 : ℝ) * L from
      vertexDeficit_cyclic hm hh2]
    rw [sum_const, card_univ, nsmul_eq_mul, hcardV,
      Real.mul_rpow hn.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / 3 * L),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hdef_norm]
  linarith

section Attaining

private def inv2 (q : ℕ) : ZMod q := (((q + 1) / 2 : ℕ) : ZMod q)

private theorem two_mul_inv2 {q : ℕ} (hodd : Odd q) : (2 : ZMod q) * inv2 q = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  unfold inv2
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have hnat : (2 * (k + 1) : ℕ) = (2 * k + 1) + 1 := by omega
  have hcast : ((2 * (k + 1) : ℕ) : ZMod (2 * k + 1)) = 1 := by
    rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  simpa using hcast

private def nextClass {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

private def prevClass {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

private theorem next_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    nextClass hm i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [nextClass] at hv
  have hlt := i.isLt
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · have h1 : i.val + 1 = m := by omega
    rw [h1, Nat.mod_self] at hv; omega

private theorem next_ne_prev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    nextClass hm i ≠ prevClass hm i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [nextClass, prevClass] at hv
  have hlt := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
    omega
  · by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self] at hv
      have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv
      have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hv; omega

private theorem prev_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    prevClass hm i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [prevClass] at hv
  have hlt := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    simp only [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
    omega
  · have h1 : (i.val + m - 1) % m = i.val - 1 := by
      rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hv; omega

private theorem next_eq_iff_prev {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    nextClass hm i = j ↔ i = prevClass hm j := by
  constructor
  · intro heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    dsimp only [nextClass, prevClass] at hv ⊢
    have hi := i.isLt; have hj := j.isLt
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h] at hv
      rw [← hv, show i.val + 1 + m - 1 = i.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · have h1 : i.val + 1 = m := by omega
      rw [h1, Nat.mod_self] at hv
      rw [← hv, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      omega
  · intro heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    dsimp only [nextClass, prevClass] at hv ⊢
    have hi := i.isLt; have hj := j.isLt
    by_cases h0 : j.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
      rw [hv, show m - 1 + 1 = m by omega, Nat.mod_self, h0]
    · have h1 : (j.val + m - 1) % m = j.val - 1 := by
        rw [show j.val + m - 1 = (j.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hv
      rw [hv, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

private def canonTri {m q h : ℕ} (hm : 3 ≤ m) (u v w : Fin m × ZMod q) : Prop :=
  u.1 = v.1 ∧ (v.2 - u.2) ∈ distSet q h ∧ w.1 = nextClass hm u.1 ∧ w.2 = inv2 q * (u.2 + v.2)

private theorem canonTri_sym {m q h : ℕ} (hm : 3 ≤ m) {u v w : Fin m × ZMod q}
    (hc : canonTri (h := h) hm u v w) : canonTri (h := h) hm v u w := by
  refine ⟨hc.1.symm, ?_, hc.1 ▸ hc.2.2.1, by rw [hc.2.2.2, add_comm]⟩
  rw [show u.2 - v.2 = -(v.2 - u.2) by ring]
  exact neg_mem_distSet.mpr hc.2.1

/-- Canonical integral midpoint packing on the cyclic graph: each internal edge
{x, y} in class i is paired with (x + y)/2 in class i + 1. -/
public def cyclicPacking {m q h : ℕ} (hm : 3 ≤ m)
    (u v w : Fin m × ZMod q) : Prop :=
  canonTri (h := h) hm u v w ∨ canonTri (h := h) hm v w u ∨ canonTri (h := h) hm w u v

/-- The midpoint packing is a valid edge-disjoint allowed triangle packing attaining
exact equality ‖deg_L‖_p = (3/2) ‖s‖_p for every p ≥ 1. -/
public theorem cyclic_attained {m q h : ℕ} [NeZero q] (hm : 3 ≤ m) (hodd : Odd q)
    (hh2 : 2 * h < q) :
    let G := cyclicGraph m q h hh2
    let P := cyclicPacking (q := q) (h := h) hm
    (∀ {u v w}, P u v w → P v u w) ∧
    (∀ {u v w}, P u v w → P u w v) ∧
    (∀ {u v w}, P u v w → G.tri u v w) ∧
    (∀ {u v w w'}, P u v w → P u v w' → w = w') ∧
    (∀ v, G.leaveDeg P v = (3 / 2 : ℝ) * G.vertexDeficit v) := by
  have h2inv : (2 : ZMod q) * inv2 q = 1 := two_mul_inv2 hodd
  have hmul2 (a b : ZMod q) : 2 * (inv2 q * (a + b)) = a + b := by
    rw [← mul_assoc, h2inv, one_mul]
  let G := cyclicGraph m q h hh2
  let P := cyclicPacking (q := q) (h := h) hm
  have hflip : ∀ {u v w}, P u v w → P v u w := by
    rintro u v w (hc | hc | hc)
    · exact Or.inl (canonTri_sym hm hc)
    · exact Or.inr (Or.inr (canonTri_sym hm hc))
    · exact Or.inr (Or.inl (canonTri_sym hm hc))
  have hswap : ∀ {u v w}, P u v w → P u w v := by
    rintro u v w (hc | hc | hc)
    · exact Or.inr (Or.inr (canonTri_sym hm hc))
    · exact Or.inr (Or.inl (canonTri_sym hm hc))
    · exact Or.inl (canonTri_sym hm hc)
  have hall_c : ∀ {u v w}, canonTri (h := h) hm u v w → G.tri u v w := by
    rintro u v w ⟨heq, hd, hnext, _⟩
    have hne : u.1 ≠ w.1 := hnext.symm ▸ (next_ne_self hm u.1).symm
    exact ⟨Or.inr ⟨heq, hd⟩, Or.inl (heq ▸ hne), Or.inl hne.symm, Or.inl heq,
      fun h => hne (h.1.trans h.2)⟩
  have hall : ∀ {u v w}, P u v w → G.tri u v w := by
    rintro u v w (hc | hc | hc)
    · exact hall_c hc
    · exact G.tri_flip (G.tri_swap (hall_c hc))
    · exact G.tri_swap (G.tri_flip (hall_c hc))
  have hdisj : ∀ {u v w w'}, P u v w → P u v w' → w = w' := by
    intro u v w w' h1 h2
    by_cases huv : u.1 = v.1
    · have hc1 : canonTri (h := h) hm u v w := by
        rcases h1 with hc | hc | hc
        · exact hc
        · exact False.elim (next_ne_self hm v.1 (hc.2.2.1.symm.trans huv))
        · exact False.elim (next_ne_self hm u.1 ((hc.1 ▸ hc.2.2.1).symm.trans huv.symm))
      have hc2 : canonTri (h := h) hm u v w' := by
        rcases h2 with hc | hc | hc
        · exact hc
        · exact False.elim (next_ne_self hm v.1 (hc.2.2.1.symm.trans huv))
        · exact False.elim (next_ne_self hm u.1 ((hc.1 ▸ hc.2.2.1).symm.trans huv.symm))
      exact Prod.ext (hc1.2.2.1.trans hc2.2.2.1.symm) (hc1.2.2.2.trans hc2.2.2.2.symm)
    · have hno1 : ¬ canonTri (h := h) hm u v w := fun hc => huv hc.1
      have hno2 : ¬ canonTri (h := h) hm u v w' := fun hc => huv hc.1
      rcases h1 with hc1 | hc1 | hc1
      · exact False.elim (hno1 hc1)
      · rcases h2 with hc2 | hc2 | hc2
        · exact False.elim (hno2 hc2)
        · have hcls : w.1 = w'.1 := hc1.1.symm.trans hc2.1
          have hsum : v.2 + w.2 = v.2 + w'.2 := by
            rw [← hmul2 v.2 w.2, ← hmul2 v.2 w'.2, ← hc1.2.2.2, ← hc2.2.2.2]
          exact Prod.ext hcls (add_left_cancel hsum)
        · have h1u : u.1 = nextClass hm v.1 := hc1.2.2.1
          have h2v : v.1 = nextClass hm u.1 := hc2.1 ▸ hc2.2.2.1
          have hprev : u.1 = prevClass hm v.1 := (next_eq_iff_prev hm u.1 v.1).mp h2v.symm
          exact False.elim (next_ne_prev hm v.1 (h1u.symm.trans hprev))
      · rcases h2 with hc2 | hc2 | hc2
        · exact False.elim (hno2 hc2)
        · have h1v : v.1 = nextClass hm u.1 := hc1.1 ▸ hc1.2.2.1
          have h2u : u.1 = nextClass hm v.1 := hc2.2.2.1
          have hprev : u.1 = prevClass hm v.1 := (next_eq_iff_prev hm u.1 v.1).mp h1v.symm
          exact False.elim (next_ne_prev hm v.1 (h2u.symm.trans hprev))
        · have hcls : w.1 = w'.1 := hc1.1.trans hc2.1.symm
          have hsum : w.2 + u.2 = w'.2 + u.2 := by
            rw [← hmul2 w.2 u.2, ← hmul2 w'.2 u.2, ← hc1.2.2.2, ← hc2.2.2.2]
          exact Prod.ext hcls (add_right_cancel hsum)
  refine ⟨hflip, hswap, hall, hdisj, ?_⟩
  intro v
  have hcov : (univ.filter fun u : Fin m × ZMod q => G.adj v u ∧ ∃ w, P v u w).card =
      6 * h := by
    let S0 := univ.filter fun u : Fin m × ZMod q => u.1 = v.1 ∧ (u.2 - v.2) ∈ distSet q h
    let S1 := univ.filter fun u : Fin m × ZMod q =>
      u.1 = nextClass hm v.1 ∧ (2 * (u.2 - v.2)) ∈ distSet q h
    let S2 := univ.filter fun u : Fin m × ZMod q =>
      u.1 = prevClass hm v.1 ∧ (2 * (v.2 - u.2)) ∈ distSet q h
    have heqSet : (univ.filter fun u : Fin m × ZMod q => G.adj v u ∧ ∃ w, P v u w) =
        S0 ∪ (S1 ∪ S2) := by
      ext u
      simp only [S0, S1, S2, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, w, (hc | hc | hc)⟩
        · left; exact ⟨hc.1.symm, hc.2.1⟩
        · right; right
          have hprev : u.1 = prevClass hm v.1 := (next_eq_iff_prev hm u.1 v.1).mp hc.2.2.1.symm
          have h2 : 2 * (v.2 - u.2) = w.2 - u.2 := by
            rw [hc.2.2.2, mul_sub, hmul2]; ring
          exact ⟨hprev, h2 ▸ hc.2.1⟩
        · right; left
          have hnext : u.1 = nextClass hm v.1 := hc.1 ▸ hc.2.2.1
          have h2 : 2 * (u.2 - v.2) = w.2 - v.2 := by
            rw [hc.2.2.2, mul_sub, hmul2]; ring
          have hd' : (w.2 - v.2) ∈ distSet q h := by
            rw [show w.2 - v.2 = -(v.2 - w.2) by ring]
            exact neg_mem_distSet.mpr hc.2.1
          exact ⟨hnext, h2 ▸ hd'⟩
      · rintro (⟨h1, hd⟩ | ⟨h1, hd⟩ | ⟨h1, hd⟩)
        · refine ⟨Or.inr ⟨h1.symm, hd⟩, (nextClass hm v.1, inv2 q * (v.2 + u.2)),
            Or.inl ⟨h1.symm, hd, rfl, rfl⟩⟩
        · have hne : v.1 ≠ u.1 := h1.symm ▸ (next_ne_self hm v.1).symm
          refine ⟨Or.inl hne, (v.1, 2 * u.2 - v.2), Or.inr (Or.inr ?_)⟩
          refine ⟨rfl, ?_, h1, ?_⟩
          · have hsub : v.2 - (2 * u.2 - v.2) = -(2 * (u.2 - v.2)) := by ring
            rw [hsub]; exact neg_mem_distSet.mpr hd
          · rw [show 2 * u.2 - v.2 + v.2 = 2 * u.2 by ring, ← mul_assoc, mul_comm (inv2 q) 2,
              h2inv, one_mul]
        · have hne : v.1 ≠ u.1 := h1.symm ▸ (prev_ne_self hm v.1).symm
          refine ⟨Or.inl hne, (u.1, 2 * v.2 - u.2), Or.inr (Or.inl ?_)⟩
          refine ⟨rfl, ?_, ((next_eq_iff_prev hm u.1 v.1).mpr h1).symm, ?_⟩
          · have hsub : 2 * v.2 - u.2 - u.2 = 2 * (v.2 - u.2) := by ring
            rw [hsub]; exact hd
          · rw [show u.2 + (2 * v.2 - u.2) = 2 * v.2 by ring, ← mul_assoc, mul_comm (inv2 q) 2,
              h2inv, one_mul]
    have hd12 : Disjoint S1 S2 := by
      rw [disjoint_left]
      intro u h1 h2
      simp only [S1, S2, mem_filter, mem_univ, true_and] at h1 h2
      exact next_ne_prev hm v.1 (h1.1.symm.trans h2.1)
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [disjoint_left]
      intro u h0 h12
      simp only [S0, S1, S2, mem_union, mem_filter, mem_univ, true_and] at h0 h12
      rcases h12 with h1 | h2
      · exact next_ne_self hm v.1 (h1.1.symm.trans h0.1)
      · exact prev_ne_self hm v.1 (h2.1.symm.trans h0.1)
    have hc0 : S0.card = 2 * h := by
      rw [← distSet_card hh2]
      apply Finset.card_bij (fun u _ => u.2 - v.2)
      · intro u hu; exact (mem_filter.mp hu).2.2
      · intro u₁ hu₁ u₂ hu₂ heq
        exact Prod.ext ((mem_filter.mp hu₁).2.1.trans (mem_filter.mp hu₂).2.1.symm)
          (sub_left_inj.mp heq)
      · intro d hd
        exact ⟨(v.1, d + v.2), mem_filter.mpr ⟨mem_univ _, rfl, by simpa using hd⟩, by ring⟩
    have hc1 : S1.card = 2 * h := by
      rw [← distSet_card hh2]
      apply Finset.card_bij (fun u _ => 2 * (u.2 - v.2))
      · intro u hu; exact (mem_filter.mp hu).2.2
      · intro u₁ hu₁ u₂ hu₂ heq
        have hsub : u₁.2 - v.2 = u₂.2 - v.2 := by
          have := congrArg (fun x => inv2 q * x) heq
          simp only [← mul_assoc, mul_comm (inv2 q) 2, h2inv, one_mul] at this
          exact this
        exact Prod.ext ((mem_filter.mp hu₁).2.1.trans (mem_filter.mp hu₂).2.1.symm)
          (sub_left_inj.mp hsub)
      · intro d hd
        refine ⟨(nextClass hm v.1, v.2 + inv2 q * d), mem_filter.mpr ⟨mem_univ _, rfl, ?_⟩, ?_⟩
        · have : 2 * (v.2 + inv2 q * d - v.2) = d := by
            rw [add_sub_cancel_left, ← mul_assoc, h2inv, one_mul]
          rwa [this]
        · rw [add_sub_cancel_left, ← mul_assoc, h2inv, one_mul]
    have hc2 : S2.card = 2 * h := by
      rw [← distSet_card hh2]
      apply Finset.card_bij (fun u _ => 2 * (v.2 - u.2))
      · intro u hu; exact (mem_filter.mp hu).2.2
      · intro u₁ hu₁ u₂ hu₂ heq
        have hsub : v.2 - u₁.2 = v.2 - u₂.2 := by
          have := congrArg (fun x => inv2 q * x) heq
          simp only [← mul_assoc, mul_comm (inv2 q) 2, h2inv, one_mul] at this
          exact this
        exact Prod.ext ((mem_filter.mp hu₁).2.1.trans (mem_filter.mp hu₂).2.1.symm)
          (sub_right_inj.mp hsub)
      · intro d hd
        refine ⟨(prevClass hm v.1, v.2 - inv2 q * d), mem_filter.mpr ⟨mem_univ _, rfl, ?_⟩, ?_⟩
        · have : 2 * (v.2 - (v.2 - inv2 q * d)) = d := by
            rw [sub_sub_cancel, ← mul_assoc, h2inv, one_mul]
          rwa [this]
        · rw [sub_sub_cancel, ← mul_assoc, h2inv, one_mul]
    rw [heqSet, card_union_of_disjoint hd0, card_union_of_disjoint hd12, hc0, hc1, hc2]
    ring
  have hadd : G.leaveDeg P v +
      ((univ.filter fun u : Fin m × ZMod q => G.adj v u ∧ ∃ w, P v u w).card : ℝ) = G.deg v := by
    unfold AllowedGraph.leaveDeg AllowedGraph.deg
    have hnat : (univ.filter fun u : Fin m × ZMod q => G.adj v u ∧ ¬ ∃ w, P v u w).card +
        (univ.filter fun u : Fin m × ZMod q => G.adj v u ∧ ∃ w, P v u w).card =
        (univ.filter fun u : Fin m × ZMod q => G.adj v u).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases hex : ∃ w, P v u w <;> simp [hex]
      · rw [disjoint_left]; intro u h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h1.2 h2.2
    exact_mod_cast hnat
  have hcov_r : ((univ.filter fun u : Fin m × ZMod q => G.adj v u ∧ ∃ w, P v u w).card : ℝ) =
      6 * (h : ℝ) := by
    rw [hcov]; push_cast; ring
  have hdeg_r : G.deg v = ((m - 1 : ℕ) * q : ℝ) + 2 * (h : ℝ) := deg_cyclic hh2 v
  have hdef_r : G.vertexDeficit v = (2 / 3 : ℝ) * (((m - 1 : ℕ) * q : ℝ) - 4 * (h : ℝ)) :=
    vertexDeficit_cyclic hm hh2 v
  rw [hdef_r]
  linarith

end Attaining

private theorem exists_nat_rpow_gt {δ M : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ M < (N : ℝ) ^ δ := by
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by positivity
  let N : ℕ := ⌈B ^ (1 / δ)⌉₊ + 1
  refine ⟨N, by omega, ?_⟩
  have hN : B ^ (1 / δ) < (N : ℝ) := by
    have h1 : B ^ (1 / δ) ≤ (⌈B ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈B ^ (1 / δ)⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast (show ⌈B ^ (1 / δ)⌉₊ < N by omega)
    linarith
  have hpow : (B ^ (1 / δ)) ^ δ < (N : ℝ) ^ δ :=
    Real.rpow_lt_rpow (by positivity) hN hδ
  rw [← Real.rpow_mul hB.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have hMB : M < B := by
    dsimp only [B]
    linarith [le_max_left M 0]
  exact hMB.trans hpow

/-- Optimality of the integral leading coefficient 3/2 in Theorem 2:
for every p ≥ 1, 0 < ξ < 1/3, every factor α < 3/2 and every constant C,
there is a complete graph with strictly positive completion counts on every edge
where every edge-disjoint allowed triangle packing violates the bound with factor α. -/
public theorem integral_leading_optimal (p ξ α C : ℝ)
    (hp : 1 ≤ p) (hξ : ξ < 1 / 3) (hα : α < 3 / 2) :
    ∃ (V : Type) (_ : Fintype V) (A : AllowedGraph V),
      (∀ u v, u ≠ v → A.adj u v) ∧
      (∀ u v, A.adj u v → 0 < A.completions u v) ∧
      ∀ P : V → V → V → Prop,
        (∀ {u v w}, P u v w → P v u w) →
        (∀ {u v w}, P u v w → P u w v) →
        (∀ {u v w}, P u v w → A.tri u v w) →
        (∀ {u v w w'}, P u v w → P u v w' → w = w') →
        α * (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) +
          C * (Fintype.card V : ℝ) ^ (1 / p + 2 / 3 + ξ) <
          (∑ v, A.leaveDeg P v ^ p) ^ (1 / p) := by
  have hδ : 0 < 1 / 3 - ξ := by linarith
  have hgap : 0 < 3 / 2 - α := by linarith
  let M : ℝ := 6 * max C 1 / (3 / 2 - α)
  obtain ⟨N, hN1, hNpow⟩ := exists_nat_rpow_gt (M := M) hδ
  let k : ℕ := N
  let q : ℕ := 2 * k + 1
  have : NeZero q := ⟨by omega⟩
  have hh2 : 2 * k < q := by omega
  let A := cyclicGraph 4 q k hh2
  refine ⟨Fin 4 × ZMod q, inferInstance, A,
    fun _ _ hne => cyclicGraph_complete (by omega) hne,
    fun _ _ hadj => cyclic_completions_pos (by omega) (by omega) hh2 hadj, ?_⟩
  intro P hflip hswap hall hdisj
  have hlow := cyclic_moment_lower (m := 4) (q := q) (h := k) (by omega) hh2
    P hflip hswap hall hdisj p hp
  let n : ℝ := (Fintype.card (Fin 4 × ZMod q) : ℝ)
  have hn_eq : n = 4 * (q : ℝ) := by
    dsimp only [n]
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    push_cast; ring
  have hnpos : 0 < n := by rw [hn_eq]; positivity
  have hp0 : 0 < p := by linarith
  have hdef_val (v : Fin 4 × ZMod q) : A.vertexDeficit v = (2 / 3 : ℝ) * ((q : ℝ) + 2) := by
    rw [vertexDeficit_cyclic (by omega) hh2]
    have hq_cast : (q : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : q = 2 * k + 1)
    norm_num
    linarith
  have hdef_norm : (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) =
      n ^ (1 / p) * ((2 / 3 : ℝ) * ((q : ℝ) + 2)) := by
    simp_rw [hdef_val]
    rw [sum_const, card_univ, nsmul_eq_mul,
      Real.mul_rpow hnpos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 / 3) * ((q : ℝ) + 2)),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hn_ge : (N : ℝ) ≤ n := by
    rw [hn_eq]
    have : N ≤ 4 * q := by omega
    exact_mod_cast this
  have hnpow : M < n ^ (1 / 3 - ξ) :=
    hNpow.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg N) hn_ge hδ.le)
  have hC_lt : C * n ^ (2 / 3 + ξ) < (3 / 2 - α) * ((2 / 3 : ℝ) * ((q : ℝ) + 2)) := by
    have hsplit : n ^ (2 / 3 + ξ) * n ^ (1 / 3 - ξ) = n := by
      rw [← Real.rpow_add hnpos]
      have he : (2 / 3 + ξ) + (1 / 3 - ξ) = (1 : ℝ) := by ring
      rw [he, Real.rpow_one]
    have h1 : 6 * max C 1 < (3 / 2 - α) * n ^ (1 / 3 - ξ) := (div_lt_iff₀ hgap).mp hnpow |>.trans_eq (mul_comm _ _)
    have h2 : 6 * max C 1 * n ^ (2 / 3 + ξ) < (3 / 2 - α) * n := by
      have hm := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hnpos (2 / 3 + ξ))
      rw [mul_assoc (3 / 2 - α), mul_comm (n ^ (1 / 3 - ξ)), hsplit] at hm
      exact hm
    have h3 : 6 * C * n ^ (2 / 3 + ξ) ≤ 6 * max C 1 * n ^ (2 / 3 + ξ) := by
      have hC_le : C ≤ max C 1 := le_max_left _ _
      have hpos_p : 0 ≤ n ^ (2 / 3 + ξ) := Real.rpow_nonneg hnpos.le _
      nlinarith
    have h4 : (3 / 2 - α) * n < 6 * ((3 / 2 - α) * ((2 / 3 : ℝ) * ((q : ℝ) + 2))) := by
      rw [hn_eq]
      nlinarith
    linarith
  have hstep : C * n ^ (1 / p + 2 / 3 + ξ) <
      (3 / 2 - α) * (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) := by
    rw [hdef_norm]
    have hexp : n ^ (1 / p + 2 / 3 + ξ) = n ^ (1 / p) * n ^ (2 / 3 + ξ) := by
      rw [add_assoc, Real.rpow_add hnpos]
    rw [hexp]
    have hm := mul_lt_mul_of_pos_left hC_lt (Real.rpow_pos_of_pos hnpos (1 / p))
    linarith
  linarith

/-- Sublinear deficit regime (Section 4, m = 3, q - r of order q^(9/10)):
for every p ≥ 1, ξ < 7/30, ε > 0, α < 3/2 and C, there is a 3-class cyclic graph
with sublinear vertex deficits (s_v ≤ ε n) where every integral packing still violates
the bound with leading coefficient α and error C n^(1/p + 2/3 + ξ). -/
public theorem sublinear_cyclic_optimal (p ξ ε α C : ℝ)
    (hp : 1 ≤ p) (hξ : ξ < 7 / 30) (hε : 0 < ε) (hα : α < 3 / 2) :
    ∃ (V : Type) (_ : Fintype V) (A : AllowedGraph V),
      (∀ v, A.vertexDeficit v ≤ ε * (Fintype.card V : ℝ)) ∧
      (∀ u v, A.adj u v → 0 < A.completions u v) ∧
      ∀ P : V → V → V → Prop,
        (∀ {u v w}, P u v w → P v u w) →
        (∀ {u v w}, P u v w → P u w v) →
        (∀ {u v w}, P u v w → A.tri u v w) →
        (∀ {u v w w'}, P u v w → P u v w' → w = w') →
        α * (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) +
          C * (Fintype.card V : ℝ) ^ (1 / p + 2 / 3 + ξ) <
          (∑ v, A.leaveDeg P v ^ p) ^ (1 / p) := by
  have hδ₁ : 0 < (1 / 10 : ℝ) := by norm_num
  have hδ₂ : 0 < (7 / 30 : ℝ) - ξ := by linarith
  have hgap : 0 < 3 / 2 - α := by linarith
  obtain ⟨N₁, hN₁, hpow₁⟩ := exists_nat_rpow_gt (M := 2 / ε) hδ₁
  obtain ⟨N₂, hN₂, hpow₂⟩ := exists_nat_rpow_gt (M := 3 * max C 1 / (3 / 2 - α)) hδ₂
  obtain ⟨N₃, hN₃, hpow₃⟩ := exists_nat_rpow_gt (M := (6 : ℝ)) hδ₁
  let k : ℕ := max (max N₁ N₂) (max N₃ 20)
  let q : ℕ := 2 * k + 1
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < q := by positivity
  let a : ℕ := ⌊(q : ℝ) ^ ((9 : ℝ) / 10) / 2⌋₊
  let d : ℕ := 2 * a + 1
  have hq_ge1 : (N₁ : ℝ) ≤ q := by exact_mod_cast (show N₁ ≤ q by omega)
  have hq_ge2 : (N₂ : ℝ) ≤ q := by exact_mod_cast (show N₂ ≤ q by omega)
  have hq_ge3 : (N₃ : ℝ) ≤ q := by exact_mod_cast (show N₃ ≤ q by omega)
  have hq10_3 : (6 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / 10) :=
    hpow₃.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg N₃) hq_ge3 hδ₁.le)
  have hq_split : (q : ℝ) ^ ((9 : ℝ) / 10) * (q : ℝ) ^ ((1 : ℝ) / 10) = (q : ℝ) := by
    rw [← Real.rpow_add hqpos]
    norm_num
  have hq9_lt : 6 * (q : ℝ) ^ ((9 : ℝ) / 10) < (q : ℝ) := by
    have hm := mul_lt_mul_of_pos_left hq10_3 (Real.rpow_pos_of_pos hqpos ((9 : ℝ) / 10))
    linarith
  have hd_le_r : (d : ℝ) ≤ (q : ℝ) ^ ((9 : ℝ) / 10) + 1 := by
    have ha : (a : ℝ) ≤ (q : ℝ) ^ ((9 : ℝ) / 10) / 2 := Nat.floor_le (by positivity)
    have : (d : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast (rfl : d = 2 * a + 1)
    linarith
  have hd_ge_r : (q : ℝ) ^ ((9 : ℝ) / 10) - 1 ≤ (d : ℝ) := by
    have ha : (q : ℝ) ^ ((9 : ℝ) / 10) / 2 - 1 < (a : ℝ) := by
      linarith [Nat.lt_floor_add_one ((q : ℝ) ^ ((9 : ℝ) / 10) / 2)]
    have : (d : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast (rfl : d = 2 * a + 1)
    linarith
  have hq9_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ ((9 : ℝ) / 10) := by
    have hq41 : (41 : ℝ) ≤ q := by exact_mod_cast (show 41 ≤ q by omega)
    have h1 : (4 : ℝ) ^ (10 : ℕ) ≤ ((q : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ((9 : ℝ) / 10)), ← Real.rpow_mul hqpos.le]
      norm_num
      have h2 : (1048576 : ℝ) ≤ (41 : ℝ) ^ (9 : ℕ) := by norm_num
      exact h2.trans (pow_le_pow_left₀ (by norm_num) hq41 9)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hd_lt_q : d + 2 ≤ q := by
    have : (d : ℝ) + 2 < (q : ℝ) := by linarith
    exact_mod_cast this.le
  let h : ℕ := (q - d) / 2
  have h2h : 2 * h = q - d := by omega
  have hh1 : 1 ≤ h := by omega
  have hh2 : 2 * h < q := by omega
  let A := cyclicGraph 3 q h hh2
  let n : ℝ := (Fintype.card (Fin 3 × ZMod q) : ℝ)
  have hn_eq : n = 3 * (q : ℝ) := by
    dsimp only [n]
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    push_cast; ring
  have hnpos : 0 < n := by rw [hn_eq]; positivity
  have hdef_val (v : Fin 3 × ZMod q) : A.vertexDeficit v = (4 / 3 : ℝ) * (d : ℝ) := by
    rw [vertexDeficit_cyclic (by omega) hh2]
    have hhd : (q : ℝ) - 2 * (h : ℝ) = (d : ℝ) := by
      have : 2 * h + d = q := by omega
      have hcast : (2 * h + d : ℝ) = (q : ℝ) := by exact_mod_cast this
      linarith
    norm_num
    linarith
  refine ⟨Fin 3 × ZMod q, inferInstance, A, ?_,
    fun _ _ hadj => cyclic_completions_pos (by omega) hh1 hh2 hadj, ?_⟩
  · intro v
    rw [hdef_val]
    change (4 / 3 : ℝ) * (d : ℝ) ≤ ε * n
    rw [hn_eq]
    have hq10_1 : 2 / ε < (q : ℝ) ^ ((1 : ℝ) / 10) :=
      hpow₁.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg N₁) hq_ge1 hδ₁.le)
    have hmul : 2 * (q : ℝ) ^ ((9 : ℝ) / 10) < ε * (q : ℝ) := by
      have h1 : 2 < ε * (q : ℝ) ^ ((1 : ℝ) / 10) := (div_lt_iff₀ hε).mp hq10_1 |>.trans_eq (mul_comm _ _)
      have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hqpos ((9 : ℝ) / 10))
      rw [mul_assoc, mul_comm ((q : ℝ) ^ ((1 : ℝ) / 10)), hq_split] at h2
      linarith
    linarith
  · intro P hflip hswap hall hdisj
    have hlow := cyclic_moment_lower (m := 3) (q := q) (h := h) (by omega) hh2
      P hflip hswap hall hdisj p hp
    have hp0 : 0 < p := by linarith
    have hdef_norm : (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) =
        n ^ (1 / p) * ((4 / 3 : ℝ) * (d : ℝ)) := by
      simp_rw [hdef_val]
      rw [sum_const, card_univ, nsmul_eq_mul,
        Real.mul_rpow hnpos.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (4 / 3) * (d : ℝ)),
        mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hq_d2 : 3 * max C 1 / (3 / 2 - α) < (q : ℝ) ^ ((7 / 30 : ℝ) - ξ) :=
      hpow₂.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg N₂) hq_ge2 hδ₂.le)
    have h3pow : (3 : ℝ) ^ (2 / 3 + ξ) ≤ (3 : ℝ) := by
      have hle1 : (2 / 3 : ℝ) + ξ ≤ 1 := by linarith
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hle1
    have hC_lt : C * n ^ (2 / 3 + ξ) < (3 / 2 - α) * ((4 / 3 : ℝ) * (d : ℝ)) := by
      have h1 : 3 * max C 1 < (3 / 2 - α) * (q : ℝ) ^ ((7 / 30 : ℝ) - ξ) :=
        (div_lt_iff₀ hgap).mp hq_d2 |>.trans_eq (mul_comm _ _)
      have hsplit2 : (q : ℝ) ^ (2 / 3 + ξ) * (q : ℝ) ^ ((7 / 30 : ℝ) - ξ) = (q : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [← Real.rpow_add hqpos]
        congr 1; ring
      have h2 : 3 * max C 1 * (q : ℝ) ^ (2 / 3 + ξ) < (3 / 2 - α) * (q : ℝ) ^ ((9 : ℝ) / 10) := by
        have hm := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hqpos (2 / 3 + ξ))
        rw [mul_assoc (3 / 2 - α), mul_comm ((q : ℝ) ^ ((7 / 30 : ℝ) - ξ)), hsplit2] at hm
        exact hm
      have h3 : n ^ (2 / 3 + ξ) ≤ 3 * (q : ℝ) ^ (2 / 3 + ξ) := by
        rw [hn_eq, Real.mul_rpow (by norm_num) hqpos.le]
        exact mul_le_mul_of_nonneg_right h3pow (by positivity)
      have h4 : C * n ^ (2 / 3 + ξ) ≤ max C 1 * (3 * (q : ℝ) ^ (2 / 3 + ξ)) := by
        have hC_le : C ≤ max C 1 := le_max_left _ _
        have hmax_pos : 0 ≤ max C 1 := by positivity
        calc C * n ^ (2 / 3 + ξ)
            ≤ max C 1 * n ^ (2 / 3 + ξ) :=
              mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hnpos.le _)
          _ ≤ max C 1 * (3 * (q : ℝ) ^ (2 / 3 + ξ)) := mul_le_mul_of_nonneg_left h3 hmax_pos
      have h5 : (q : ℝ) ^ ((9 : ℝ) / 10) ≤ (4 / 3 : ℝ) * (d : ℝ) := by linarith
      have h6 : (3 / 2 - α) * (q : ℝ) ^ ((9 : ℝ) / 10) ≤ (3 / 2 - α) * ((4 / 3 : ℝ) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h5 hgap.le
      linarith
    have hstep : C * n ^ (1 / p + 2 / 3 + ξ) <
        (3 / 2 - α) * (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) := by
      rw [hdef_norm]
      have hexp : n ^ (1 / p + 2 / 3 + ξ) = n ^ (1 / p) * n ^ (2 / 3 + ξ) := by
        rw [add_assoc, Real.rpow_add hnpos]
      rw [hexp]
      have hm := mul_lt_mul_of_pos_left hC_lt (Real.rpow_pos_of_pos hnpos (1 / p))
      linarith
    linarith

end
end LocalLeave.Cyclic
