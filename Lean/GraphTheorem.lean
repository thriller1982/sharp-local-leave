module
public import Integer
import Mathlib.Tactic
open Finset Classical FractionalTripartite
namespace LocalLeave.Auxiliary
noncomputable section

/-- A simple graph together with a prescribed symmetric family of allowed triangles. -/
public structure AllowedGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v
  tri : V → V → V → Prop
  tri_flip : ∀ {u v w}, tri u v w → tri v u w
  tri_swap : ∀ {u v w}, tri u v w → tri u w v
  tri_adj : ∀ {u v w}, tri u v w → adj u v

namespace AllowedGraph
variable {V : Type} (A : AllowedGraph V)

private theorem adj_ne {u v : V} (h : A.adj u v) : u ≠ v :=
  fun he => A.loopless u (he ▸ h)

private theorem tri_adj₂₃ {u v w : V} (h : A.tri u v w) : A.adj v w :=
  A.tri_adj (A.tri_swap (A.tri_flip h))

private theorem tri_adj₃₁ {u v w : V} (h : A.tri u v w) : A.adj w u :=
  A.tri_adj (A.tri_flip (A.tri_swap h))

private theorem tri_rot {u v w : V} (h : A.tri u v w) : A.tri v w u :=
  A.tri_swap (A.tri_flip h)

variable [Fintype V]

/-- Vertex degree D_v in the simple graph. -/
@[expose] public def deg (v : V) : ℝ :=
  ((univ.filter fun u => A.adj v u).card : ℝ)

/-- Number of allowed triangle completions K_{uv} of an edge uv. -/
@[expose] public def completions (u v : V) : ℝ :=
  ((univ.filter fun w => A.tri u v w).card : ℝ)

/-- Edgewise local deficit s_{uv} = (2/3 max(D_u, D_v) - K_{uv})_+. -/
@[expose] public def edgeDeficit (u v : V) : ℝ :=
  max 0 ((2 / 3) * max (A.deg u) (A.deg v) - A.completions u v)

/-- Vertex local deficit s_v = max({0} ∪ {s_{vu} : uv ∈ E}). -/
@[expose] public def vertexDeficit (v : V) : ℝ :=
  (insert 0 (univ.image fun u => if A.adj v u then A.edgeDeficit v u else 0)).max'
    (insert_nonempty _ _)

/-- Leave degree deg_L(v) for a triangle packing P on V. -/
@[expose] public def leaveDeg (P : V → V → V → Prop) (v : V) : ℝ :=
  ((univ.filter fun u => A.adj v u ∧ ¬ ∃ w, P v u w).card : ℝ)

private theorem completions_comm (u v : V) : A.completions u v = A.completions v u := by
  unfold completions
  congr 2
  ext w
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨A.tri_flip, A.tri_flip⟩

private theorem edgeDeficit_comm (u v : V) : A.edgeDeficit u v = A.edgeDeficit v u := by
  unfold edgeDeficit
  rw [max_comm (A.deg u), A.completions_comm]

section Lift

private abbrev Idx (V : Type) [Fintype V] := V ≃ Fin (Fintype.card V)

private abbrev Edge (idx : Idx V) :=
  { p : V × V // A.adj p.1 p.2 ∧ idx p.1 < idx p.2 }

private abbrev Tri (idx : Idx V) :=
  { q : V × V × V // idx q.1 < idx q.2.1 ∧ idx q.1 < idx q.2.2 ∧ A.tri q.1 q.2.1 q.2.2 }

private def el {idx : Idx V} (e : A.Edge idx) : V := e.1.1
private def er {idx : Idx V} (e : A.Edge idx) : V := e.1.2

private theorem e_ne {idx : Idx V} (e : A.Edge idx) : A.el e ≠ A.er e :=
  A.adj_ne e.2.1

private def arcTail {idx : Idx V} (a : A.Edge idx × Bool) : V :=
  if a.2 then A.er a.1 else A.el a.1

private def arcHead {idx : Idx V} (a : A.Edge idx × Bool) : V :=
  if a.2 then A.el a.1 else A.er a.1

private theorem arc_adj {idx : Idx V} (a : A.Edge idx × Bool) :
    A.adj (A.arcTail a) (A.arcHead a) := by
  rcases a with ⟨e, b⟩
  cases b
  · exact e.2.1
  · exact A.symm e.2.1

private theorem arc_ext {idx : Idx V} {a b : A.Edge idx × Bool}
    (ht : A.arcTail a = A.arcTail b) (hh : A.arcHead a = A.arcHead b) : a = b := by
  rcases a with ⟨⟨⟨u₁, v₁⟩, ha₁, hlt₁⟩, ba⟩
  rcases b with ⟨⟨⟨u₂, v₂⟩, ha₂, hlt₂⟩, bb⟩
  cases ba <;> cases bb
  · simp only [arcTail, arcHead, el, er, Bool.false_eq_true, ↓reduceIte] at ht hh
    subst ht; subst hh; rfl
  · simp only [arcTail, arcHead, el, er, Bool.false_eq_true, ↓reduceIte] at ht hh
    subst ht; subst hh
    exact False.elim (lt_asymm hlt₁ hlt₂)
  · simp only [arcTail, arcHead, el, er, Bool.false_eq_true, ↓reduceIte] at ht hh
    subst ht; subst hh
    exact False.elim (lt_asymm hlt₁ hlt₂)
  · simp only [arcTail, arcHead, el, er, ↓reduceIte] at ht hh
    subst ht; subst hh; rfl

private theorem edge_ext_pair {idx : Idx V} {e₁ e₂ : A.Edge idx}
    (h : ({A.el e₁, A.er e₁} : Finset V) = {A.el e₂, A.er e₂}) : e₁ = e₂ := by
  have h1 : A.el e₁ ∈ ({A.el e₂, A.er e₂} : Finset V) := h ▸ mem_insert_self _ _
  have h2 : A.er e₁ ∈ ({A.el e₂, A.er e₂} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases e₁ with ⟨⟨u₁, v₁⟩, ha₁, hlt₁⟩
  rcases e₂ with ⟨⟨u₂, v₂⟩, ha₂, hlt₂⟩
  simp only [el, er] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact False.elim (lt_irrefl _ hlt₁)
  · rfl
  · exact False.elim (lt_asymm hlt₁ hlt₂)
  · exact False.elim (lt_irrefl _ hlt₁)

private def mkArc {idx : Idx V} (u v : V) (h : A.adj u v) : A.Edge idx × Bool :=
  if hlt : idx u < idx v then (⟨(u, v), h, hlt⟩, false)
  else (⟨(v, u), A.symm h, lt_of_le_of_ne (not_lt.mp hlt) fun he =>
    A.adj_ne h (idx.injective he.symm)⟩, true)

private theorem tail_mkArc {idx : Idx V} (u v : V) (h : A.adj u v) :
    A.arcTail (A.mkArc (idx := idx) u v h) = u := by
  unfold mkArc
  split_ifs <;> rfl

private theorem head_mkArc {idx : Idx V} (u v : V) (h : A.adj u v) :
    A.arcHead (A.mkArc (idx := idx) u v h) = v := by
  unfold mkArc
  split_ifs <;> rfl

private def triVertex {idx : Idx V} (t : A.Tri idx) : Fin 3 → V
  | 0 => t.1.1
  | 1 => t.1.2.1
  | 2 => t.1.2.2

private def triEdge {idx : Idx V} (t : A.Tri idx) : Fin 3 → A.Edge idx × Bool
  | 0 => A.mkArc t.1.1 t.1.2.1 (A.tri_adj t.2.2.2)
  | 1 => A.mkArc t.1.2.1 t.1.2.2 (A.tri_adj₂₃ t.2.2.2)
  | 2 => A.mkArc t.1.2.2 t.1.1 (A.tri_adj₃₁ t.2.2.2)

private theorem triVertex_inj {idx : Idx V} (t : A.Tri idx) :
    Function.Injective (A.triVertex t) := by
  intro i j h
  have h12 : t.1.1 ≠ t.1.2.1 := A.adj_ne (A.tri_adj t.2.2.2)
  have h23 : t.1.2.1 ≠ t.1.2.2 := A.adj_ne (A.tri_adj₂₃ t.2.2.2)
  have h31 : t.1.2.2 ≠ t.1.1 := A.adj_ne (A.tri_adj₃₁ t.2.2.2)
  fin_cases i <;> fin_cases j <;> simp [triVertex] at h ⊢ <;> grind

private theorem tri_tail_edge {idx : Idx V} (t : A.Tri idx) (i : Fin 3) :
    A.arcTail (A.triEdge t i) = A.triVertex t i := by
  fin_cases i <;> simp [triEdge, triVertex, tail_mkArc]

private theorem tri_head_edge {idx : Idx V} (t : A.Tri idx) (i : Fin 3) :
    A.arcHead (A.triEdge t i) = A.triVertex t (i + 1) := by
  fin_cases i <;> simp [triEdge, triVertex, head_mkArc]

private def toDirected (idx : Idx V) :
    DirectedTriangles V (A.Edge idx × Bool) (A.Tri idx) where
  tail := A.arcTail
  head := A.arcHead
  vertex := A.triVertex
  vertex_injective := A.triVertex_inj
  edge := A.triEdge
  edge_injective t i j h := A.triVertex_inj t (by
    rw [← A.tri_tail_edge t i, ← A.tri_tail_edge t j, h])
  tail_edge := A.tri_tail_edge
  head_edge := A.tri_head_edge
  completionUnique := by
    intro e ⟨t₁, i₁⟩ h₁ ⟨t₂, i₂⟩ h₂ hv
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    have ht : A.triVertex t₁ i₁ = A.triVertex t₂ i₂ := by
      rw [← A.tri_tail_edge, ← A.tri_tail_edge, h₁, h₂]
    have hh : A.triVertex t₁ (i₁ + 1) = A.triVertex t₂ (i₂ + 1) := by
      rw [← A.tri_head_edge, ← A.tri_head_edge, h₁, h₂]
    have h1a := t₁.2.1; have h1b := t₁.2.2.1
    have h2a := t₂.2.1; have h2b := t₂.2.2.1
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [triVertex, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd] at ht hh hv
    · exact Prod.ext (Subtype.ext (Prod.ext ht (Prod.ext hh hv))) rfl
    · rw [ht, hv] at h1b; exact False.elim (lt_asymm h1b h2a)
    · rw [ht, hh] at h1a; exact False.elim (lt_asymm h1a h2b)
    · rw [hv, ht] at h1a; exact False.elim (lt_asymm h1a h2b)
    · exact Prod.ext (Subtype.ext (Prod.ext hv (Prod.ext ht hh))) rfl
    · rw [hv, hh] at h1b; exact False.elim (lt_asymm h1b h2a)
    · rw [ht, hh] at h1b; exact False.elim (lt_asymm h1b h2a)
    · rw [hh, hv] at h1a; exact False.elim (lt_asymm h1a h2b)
    · exact Prod.ext (Subtype.ext (Prod.ext hh (Prod.ext hv ht))) rfl

private def toReversal (idx : Idx V) : (A.toDirected idx).Reversal where
  arc := {
    toFun := fun p => (p.1, !p.2)
    invFun := fun p => (p.1, !p.2)
    left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
    right_inv := fun ⟨_, b⟩ => by cases b <;> rfl }
  face := {
    toFun := fun t => ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩
    invFun := fun t => ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩
    left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
    right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  invol := fun ⟨_, b⟩ => by cases b <;> rfl
  involT := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  tail := fun ⟨_, b⟩ => by cases b <;> rfl
  incidence := by
    intro t f
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hrev (a : A.Edge idx × Bool) :
        A.arcTail (a.1, !a.2) = A.arcHead a ∧ A.arcHead (a.1, !a.2) = A.arcTail a := by
      rcases a with ⟨_, b⟩; cases b <;> exact ⟨rfl, rfl⟩
    have e0 : ((A.triEdge t 0).1, !(A.triEdge t 0).2) =
        A.triEdge ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩ 2 := by
      apply A.arc_ext
      · rw [(hrev _).1, A.tri_head_edge, A.tri_tail_edge]; rfl
      · rw [(hrev _).2, A.tri_tail_edge, A.tri_head_edge]; rfl
    have e1 : ((A.triEdge t 1).1, !(A.triEdge t 1).2) =
        A.triEdge ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩ 1 := by
      apply A.arc_ext
      · rw [(hrev _).1, A.tri_head_edge, A.tri_tail_edge]; rfl
      · rw [(hrev _).2, A.tri_tail_edge, A.tri_head_edge]; rfl
    have e2 : ((A.triEdge t 2).1, !(A.triEdge t 2).2) =
        A.triEdge ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩ 0 := by
      apply A.arc_ext
      · rw [(hrev _).1, A.tri_head_edge, A.tri_tail_edge]; rfl
      · rw [(hrev _).2, A.tri_tail_edge, A.tri_head_edge]; rfl
    change f ((A.triEdge t 0).1, !(A.triEdge t 0).2) +
        f ((A.triEdge t 1).1, !(A.triEdge t 1).2) +
        f ((A.triEdge t 2).1, !(A.triEdge t 2).2) =
      f (A.triEdge ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩ 0) +
      f (A.triEdge ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩ 1) +
      f (A.triEdge ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.2.1, t.2.1, A.tri_swap t.2.2.2⟩ 2)
    rw [e0, e1, e2]
    ring

private theorem edge_pair_eq {idx : Idx V} (a : A.Edge idx × Bool) :
    ({A.el a.1, A.er a.1} : Finset V) = {A.arcTail a, A.arcHead a} := by
  rcases a with ⟨e, b⟩
  cases b
  · rfl
  · simp [arcTail, arcHead, pair_comm]

omit [Fintype V] in
private theorem tri_of_mem {a b c u v w : V} (ht : A.tri a b c)
    (hu : u = a ∨ u = b ∨ u = c) (hv : v = a ∨ v = b ∨ v = c) (hw : w = a ∨ w = b ∨ w = c)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) : A.tri u v w := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals first
    | exact (huv rfl).elim | exact (hvw rfl).elim | exact (hwu rfl).elim
    | exact ht | exact A.tri_swap ht | exact A.tri_flip ht
    | exact A.tri_rot ht | exact A.tri_rot (A.tri_rot ht) | exact A.tri_flip (A.tri_rot ht)

private theorem directed_inj (idx : Idx V) (t : A.Tri idx) :
    Function.Injective (fun i => ((A.toDirected idx).edge t i).1) := by
  intro i j h
  change (A.triEdge t i).1 = (A.triEdge t j).1 at h
  have hp : ({A.triVertex t i, A.triVertex t (i + 1)} : Finset V) =
      {A.triVertex t j, A.triVertex t (j + 1)} := by
    rw [← A.tri_tail_edge t i, ← A.tri_head_edge t i, ← A.tri_tail_edge t j,
      ← A.tri_head_edge t j, ← A.edge_pair_eq, ← A.edge_pair_eq, h]
  by_contra hne
  have hmem : A.triVertex t (j + 2) ∈ ({A.triVertex t i, A.triVertex t (i + 1)} : Finset V) := by
    have hcase : j + 2 = i ∨ j + 2 = i + 1 := by
      fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
    rcases hcase with hc | hc
    · rw [hc]; exact mem_insert_self _ _
    · rw [hc]; exact mem_insert_of_mem (mem_singleton_self _)
  rw [hp] at hmem
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h1
  · have := A.triVertex_inj t h1; fin_cases j <;> simp at this
  · have := A.triVertex_inj t h1; fin_cases j <;> simp at this

private theorem mem_edges_subset {idx : Idx V} (t : A.Tri idx) (e : A.Edge idx)
    (he : e ∈ edges (A.toDirected idx) t) :
    ({A.el e, A.er e} : Finset V) ⊆ {t.1.1, t.1.2.1, t.1.2.2} := by
  have hi : ∃ i : Fin 3, (A.triEdge t i).1 = e := by
    simpa [edges, toDirected] using he
  obtain ⟨i, hi⟩ := hi
  rw [← hi, A.edge_pair_eq, A.tri_tail_edge, A.tri_head_edge]
  fin_cases i <;> simp [triVertex, subset_iff]

private theorem directed_simple (idx : Idx V) (e₁ e₂ : A.Edge idx) (hne : e₁ ≠ e₂) :
    (univ.filter fun t => e₁ ∈ edges (A.toDirected idx) t ∧
      e₂ ∈ edges (A.toDirected idx) t).card ≤ 2 := by
  let F := univ.filter fun t => e₁ ∈ edges (A.toDirected idx) t ∧ e₂ ∈ edges (A.toDirected idx) t
  by_cases hneF : F.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hneF
    have hset (t : A.Tri idx) (ht : t ∈ F) :
        ({t.1.1, t.1.2.1, t.1.2.2} : Finset V) = {A.el e₁, A.er e₁, A.el e₂, A.er e₂} := by
      simp only [F, mem_filter, mem_univ, true_and] at ht
      have h1 := A.mem_edges_subset t e₁ ht.1
      have h2 := A.mem_edges_subset t e₂ ht.2
      have hsub : ({A.el e₁, A.er e₁, A.el e₂, A.er e₂} : Finset V) ⊆ {t.1.1, t.1.2.1, t.1.2.2} := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h1 (mem_insert_self _ _)
        · exact h1 (mem_insert_of_mem (mem_singleton_self _))
        · exact h2 (mem_insert_self _ _)
        · exact h2 (mem_insert_of_mem (mem_singleton_self _))
      have hcardS : ({t.1.1, t.1.2.1, t.1.2.2} : Finset V).card = 3 := by
        have h12 : t.1.1 ≠ t.1.2.1 := A.adj_ne (A.tri_adj t.2.2.2)
        have h23 : t.1.2.1 ≠ t.1.2.2 := A.adj_ne (A.tri_adj₂₃ t.2.2.2)
        have h31 : t.1.2.2 ≠ t.1.1 := A.adj_ne (A.tri_adj₃₁ t.2.2.2)
        rw [card_insert_of_notMem (by simp [h12, Ne.symm h31]),
          card_insert_of_notMem (by simp [h23]), card_singleton]
      have hcardU : 3 ≤ ({A.el e₁, A.er e₁, A.el e₂, A.er e₂} : Finset V).card := by
        have hnot : ¬ (A.el e₂ ∈ ({A.el e₁, A.er e₁} : Finset V) ∧
            A.er e₂ ∈ ({A.el e₁, A.er e₁} : Finset V)) := by
          intro ⟨ha, hb⟩
          apply hne
          symm
          apply A.edge_ext_pair
          apply eq_of_subset_of_card_le
          · intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ha
            · exact hb
          · rw [card_pair (A.e_ne e₁), card_pair (A.e_ne e₂)]
        have hex : ∃ z ∈ ({A.el e₂, A.er e₂} : Finset V),
            z ∉ ({A.el e₁, A.er e₁} : Finset V) := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hall _ (mem_insert_self _ _), hall _ (mem_insert_of_mem (mem_singleton_self _))⟩
        obtain ⟨z, hz, hznot⟩ := hex
        have hsub3 : insert z ({A.el e₁, A.er e₁} : Finset V) ⊆
            {A.el e₁, A.er e₁, A.el e₂, A.er e₂} := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx hz ⊢
          rcases hx with rfl | rfl | rfl <;> tauto
        have hc3 : (insert z ({A.el e₁, A.er e₁} : Finset V)).card = 3 := by
          rw [card_insert_of_notMem hznot, card_pair (A.e_ne e₁)]
        exact hc3 ▸ card_le_card hsub3
      exact (eq_of_subset_of_card_le hsub (hcardS.le.trans hcardU)).symm
    have hsubF : F ⊆ {t₀, (A.toReversal idx).face t₀} := by
      intro t ht
      have heq : ({t.1.1, t.1.2.1, t.1.2.2} : Finset V) = {t₀.1.1, t₀.1.2.1, t₀.1.2.2} :=
        (hset t ht).trans (hset t₀ ht₀).symm
      have h0 : t.1.1 = t₀.1.1 := by
        have h1 : t.1.1 ∈ ({t₀.1.1, t₀.1.2.1, t₀.1.2.2} : Finset V) :=
          heq ▸ mem_insert_self _ _
        have h2 : t₀.1.1 ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset V) :=
          heq.symm ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1 | h1 | h1
        · exact h1
        · rcases h2 with h2 | h2 | h2
          · exact h2.symm
          · exact False.elim (lt_asymm (h1 ▸ t₀.2.1) (h2 ▸ t.2.1))
          · exact False.elim (lt_asymm (h1 ▸ t₀.2.1) (h2 ▸ t.2.2.1))
        · rcases h2 with h2 | h2 | h2
          · exact h2.symm
          · exact False.elim (lt_asymm (h1 ▸ t₀.2.2.1) (h2 ▸ t.2.1))
          · exact False.elim (lt_asymm (h1 ▸ t₀.2.2.1) (h2 ▸ t.2.2.1))
      have h1mem : t.1.2.1 ∈ ({t₀.1.1, t₀.1.2.1, t₀.1.2.2} : Finset V) :=
        heq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have h2mem : t.1.2.2 ∈ ({t₀.1.1, t₀.1.2.1, t₀.1.2.2} : Finset V) :=
        heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hne1 : t.1.2.1 ≠ t₀.1.1 := h0 ▸ (A.adj_ne (A.tri_adj t.2.2.2)).symm
      have hne2 : t.1.2.2 ≠ t₀.1.1 := h0 ▸ A.adj_ne (A.tri_adj₃₁ t.2.2.2)
      have hne12 : t.1.2.1 ≠ t.1.2.2 := A.adj_ne (A.tri_adj₂₃ t.2.2.2)
      simp only [mem_insert, mem_singleton] at h1mem h2mem ⊢
      rcases h1mem with h1 | h1 | h1
      · exact False.elim (hne1 h1)
      · rcases h2mem with h2 | h2 | h2
        · exact False.elim (hne2 h2)
        · exact False.elim (hne12 (h1.trans h2.symm))
        · left; exact Subtype.ext (Prod.ext h0 (Prod.ext h1 h2))
      · rcases h2mem with h2 | h2 | h2
        · exact False.elim (hne2 h2)
        · right; exact Subtype.ext (Prod.ext h0 (Prod.ext h1 h2))
        · exact False.elim (hne12 (h1.trans h2.symm))
    exact (card_le_card hsubF).trans card_le_two
  · change F.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp hneF, card_empty]
    omega

private theorem card_edge_le (idx : Idx V) :
    Fintype.card (A.Edge idx) ≤ Fintype.card V ^ 2 := by
  calc Fintype.card (A.Edge idx)
      ≤ Fintype.card (V × V) := Fintype.card_subtype_le _
    _ = Fintype.card V ^ 2 := by rw [Fintype.card_prod, sq]

private theorem card_star_le (idx : Idx V) (v : V) :
    (star (A.el (idx := idx)) (A.er (idx := idx)) v).card ≤ Fintype.card V := by
  have hcard : (star (A.el (idx := idx)) (A.er (idx := idx)) v).card =
      (univ.filter fun u => A.adj v u).card := by
    apply Finset.card_bij (fun e _ => if A.el e = v then A.er e else A.el e)
    · intro e he
      have he' : A.el e = v ∨ A.er e = v := (mem_filter.mp he).2
      simp only [mem_filter, mem_univ, true_and]
      rcases he' with h | h
      · simp only [h, ↓reduceIte]; exact h ▸ e.2.1
      · have hne : A.el e ≠ v := h ▸ A.e_ne e
        simp only [hne, ↓reduceIte]; exact h ▸ A.symm e.2.1
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : A.el e₁ = v ∨ A.er e₁ = v := (mem_filter.mp he₁).2
      have he₂' : A.el e₂ = v ∨ A.er e₂ = v := (mem_filter.mp he₂).2
      apply A.edge_ext_pair
      rcases he₁' with h1 | h1 <;> rcases he₂' with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        rw [h1, h2, heq]
      · have hne2 : A.el e₂ ≠ v := h2 ▸ A.e_ne e₂
        simp only [h1, hne2, ↓reduceIte] at heq
        rw [h1, h2, heq, pair_comm]
      · have hne1 : A.el e₁ ≠ v := h1 ▸ A.e_ne e₁
        simp only [hne1, h2, ↓reduceIte] at heq
        rw [h1, h2, heq, pair_comm]
      · have hne1 : A.el e₁ ≠ v := h1 ▸ A.e_ne e₁
        have hne2 : A.el e₂ ≠ v := h2 ▸ A.e_ne e₂
        simp only [hne1, hne2, ↓reduceIte] at heq
        rw [h1, h2, heq]
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      let a := A.mkArc (idx := idx) v u hu
      refine ⟨a.1, ?_, ?_⟩
      · have ht : A.arcTail a = v := A.tail_mkArc v u hu
        have hm : v ∈ ({A.el a.1, A.er a.1} : Finset V) := by
          rw [A.edge_pair_eq, ht]; exact mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hm
        have hinc : A.el a.1 = v ∨ A.er a.1 = v := hm.imp Eq.symm Eq.symm
        exact mem_filter.mpr ⟨mem_univ _, hinc⟩
      · have hp := A.edge_pair_eq a
        rw [A.tail_mkArc v u hu, A.head_mkArc v u hu] at hp
        have hne : v ≠ u := A.adj_ne hu
        have h1 : A.el a.1 ∈ ({v, u} : Finset V) := hp ▸ mem_insert_self _ _
        have h2 : A.er a.1 ∈ ({v, u} : Finset V) := hp ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact False.elim (A.e_ne a.1 (h1.trans h2.symm))
        · simp [h1, h2]
        · simp [h1, hne.symm]
        · exact False.elim (A.e_ne a.1 (h1.trans h2.symm))
  rw [hcard]
  exact card_filter_le _ _

private theorem tailSum_one_eq_deg (idx : Idx V) (v : V) :
    (A.toDirected idx).tailSum 1 v = A.deg v := by
  unfold DirectedTriangles.tailSum deg
  simp only [Pi.one_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply Finset.card_bij (fun a _ => A.arcHead a)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ha ▸ A.arc_adj a
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [mem_filter, mem_univ, true_and] at ha₁ ha₂
    exact A.arc_ext (ha₁.trans ha₂.symm) heq
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨A.mkArc v u hu, mem_filter.mpr ⟨mem_univ _, A.tail_mkArc v u hu⟩, A.head_mkArc v u hu⟩

private theorem localMass_credit_eq (idx : Idx V) (a : A.Edge idx × Bool) :
    (A.toDirected idx).localMass ((A.toDirected idx).credit 1) a =
      A.completions (A.arcTail a) (A.arcHead a) := by
  unfold DirectedTriangles.localMass DirectedTriangles.credit completions
  simp only [Pi.one_apply, min_self]
  have h1 : (∑ t : A.Tri idx, ∑ i : Fin 3,
      if (A.toDirected idx).edge t i = a then (1 : ℝ) else 0) =
      ((univ.filter fun p : A.Tri idx × Fin 3 => (A.toDirected idx).edge p.1 p.2 = a).card : ℝ) := by
    rw [← Fintype.sum_prod_type', ← sum_filter]
    simp
  rw [h1]
  congr 1
  apply Finset.card_bij (fun p _ => (A.toDirected idx).vertex p.1 (p.2 + 2))
  · intro ⟨t, i⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    have ht : (A.toDirected idx).vertex t i = A.arcTail a := by
      rw [← (A.toDirected idx).tail_edge, hp]; rfl
    have hh : (A.toDirected idx).vertex t (i + 1) = A.arcHead a := by
      rw [← (A.toDirected idx).head_edge, hp]; rfl
    rw [← ht, ← hh]
    fin_cases i
    · exact t.2.2.2
    · exact A.tri_rot t.2.2.2
    · exact A.tri_rot (A.tri_rot t.2.2.2)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    exact (A.toDirected idx).completionUnique a hp₁ hp₂ heq
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    let u := A.arcTail a
    let v := A.arcHead a
    have huv : idx u ≠ idx v := fun h => A.adj_ne (A.arc_adj a) (idx.injective h)
    have hvw : idx v ≠ idx w := fun h => A.adj_ne (A.tri_adj₂₃ hw) (idx.injective h)
    have hwu : idx w ≠ idx u := fun h => A.adj_ne (A.tri_adj₃₁ hw) (idx.injective h)
    by_cases h1 : idx u < idx v ∧ idx u < idx w
    · let t : A.Tri idx := ⟨(u, v, w), h1.1, h1.2, hw⟩
      refine ⟨(t, 0), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      apply A.arc_ext
      · change A.arcTail (A.triEdge t 0) = _; rw [A.tri_tail_edge]; rfl
      · change A.arcHead (A.triEdge t 0) = _; rw [A.tri_head_edge]; rfl
    · by_cases h2 : idx v < idx u ∧ idx v < idx w
      · let t : A.Tri idx := ⟨(v, w, u), h2.2, h2.1, A.tri_rot hw⟩
        refine ⟨(t, 2), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        apply A.arc_ext
        · change A.arcTail (A.triEdge t 2) = _; rw [A.tri_tail_edge]; rfl
        · change A.arcHead (A.triEdge t 2) = _; rw [A.tri_head_edge]; rfl
      · have h3 : idx w < idx u ∧ idx w < idx v := by
          rcases lt_or_gt_of_ne huv with huv1 | huv2 <;>
            rcases lt_or_gt_of_ne hvw with hvw1 | hvw2 <;>
            rcases lt_or_gt_of_ne hwu with hwu1 | hwu2
          · exact False.elim (lt_asymm (huv1.trans hvw1) hwu1)
          · exact False.elim (h1 ⟨huv1, hwu2⟩)
          · exact ⟨hwu1, hvw2⟩
          · exact False.elim (h1 ⟨huv1, hwu2⟩)
          · exact False.elim (h2 ⟨huv2, hvw1⟩)
          · exact False.elim (h2 ⟨huv2, hvw1⟩)
          · exact ⟨hwu1, hvw2⟩
          · exact False.elim (lt_asymm (hwu2.trans hvw2) huv2)
        let t : A.Tri idx := ⟨(w, u, v), h3.1, h3.2, A.tri_rot (A.tri_rot hw)⟩
        refine ⟨(t, 1), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        apply A.arc_ext
        · change A.arcTail (A.triEdge t 1) = _; rw [A.tri_tail_edge]; rfl
        · change A.arcHead (A.triEdge t 1) = _; rw [A.tri_head_edge]; rfl

private theorem shortfall_eq (idx : Idx V) (a : A.Edge idx × Bool) :
    (A.toDirected idx).shortfall 1 a = A.edgeDeficit (A.arcTail a) (A.arcHead a) := by
  unfold DirectedTriangles.shortfall edgeDeficit
  rw [A.tailSum_one_eq_deg, A.tailSum_one_eq_deg, A.localMass_credit_eq]
  rfl

private theorem deficit_eq (idx : Idx V) (v : V) :
    (A.toDirected idx).deficit 1 v = A.vertexDeficit v := by
  apply le_antisymm
  · apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact le_max' _ _ (mem_insert_self _ _)
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    split
    next h =>
      rcases h with ht | hh
      · change A.arcTail a = v at ht
        have hadj : A.adj v (A.arcHead a) := ht ▸ A.arc_adj a
        have hs : (A.toDirected idx).shortfall 1 a = A.edgeDeficit v (A.arcHead a) := by
          rw [A.shortfall_eq, ht]
        rw [hs]
        apply le_max'
        exact mem_insert_of_mem (mem_image.mpr ⟨A.arcHead a, mem_univ _, by simp [hadj]⟩)
      · change A.arcHead a = v at hh
        have hadj : A.adj v (A.arcTail a) := A.symm (hh ▸ A.arc_adj a)
        have hs : (A.toDirected idx).shortfall 1 a = A.edgeDeficit v (A.arcTail a) := by
          rw [A.shortfall_eq, hh, A.edgeDeficit_comm]
        rw [hs]
        apply le_max'
        exact mem_insert_of_mem (mem_image.mpr ⟨A.arcTail a, mem_univ _, by simp [hadj]⟩)
    next => exact le_max' _ _ (mem_insert_self _ _)
  · apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact le_max' _ _ (mem_insert_self _ _)
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    split
    next h =>
      let a := A.mkArc (idx := idx) v u h
      have ht : (A.toDirected idx).tail a = v := A.tail_mkArc v u h
      have hh : (A.toDirected idx).head a = u := A.head_mkArc v u h
      have hs : A.edgeDeficit v u = (A.toDirected idx).shortfall 1 a := by
        rw [A.shortfall_eq]; exact congrArg₂ A.edgeDeficit ht.symm hh.symm
      rw [hs]
      apply le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨a, mem_univ _, by simp [ht]⟩)
    next => exact le_max' _ _ (mem_insert_self _ _)

private def toVertexPacking {idx : Idx V}
    (K : A.Edge idx → A.Edge idx → A.Edge idx → Prop) (u v w : V) : Prop :=
  ∃ e₁ e₂ e₃ : A.Edge idx, K e₁ e₂ e₃ ∧
    ({A.el e₁, A.er e₁} : Finset V) = {u, v} ∧
    ({A.el e₂, A.er e₂} : Finset V) = {v, w} ∧
    ({A.el e₃, A.er e₃} : Finset V) = {w, u}

/-- End-to-end asymptotic integral deficit bound stated directly on a finite simple
graph with a prescribed family of allowed triangles, conditional solely on the
explicit `AsymptoticStarBound ξ` matching hypothesis (no axioms). -/
public theorem integral_deficit_bound (ξ : ℝ) (hξ : 0 < ξ)
    (input : AsymptoticStarBound ξ) :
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
              C * (Fintype.card V : ℝ) ^ (1 / p + 2 / 3 + ξ) := by
  obtain ⟨C, hC, hmain⟩ := asymptotic_integer_bound ξ hξ input
  refine ⟨C, hC, ?_⟩
  intro V _ A p hp hu
  let idx : Idx V := Fintype.equivFin V
  let G := A.toDirected idx
  let R := A.toReversal idx
  obtain ⟨K, hK, hsupp, hbd⟩ := hmain G R (fun _ => rfl) (A.directed_inj idx)
    (fun i j hij => by
      refine le_trans (card_le_card ?_) (A.directed_simple idx i j hij)
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact ht)
    (A.el (idx := idx)) (A.er (idx := idx))
    (fun _ => rfl) (fun _ => rfl) (fun e => A.e_ne e)
    (Fintype.card V) le_rfl (A.card_edge_le idx) (A.card_star_le idx) p hp hu
  let P := A.toVertexPacking (idx := idx) K
  have hflip : ∀ {u v w}, P u v w → P v u w := by
    rintro u v w ⟨e₁, e₂, e₃, hk, h1, h2, h3⟩
    exact ⟨e₁, e₃, e₂, hK.swap hk, by rw [h1, pair_comm], by rw [h3, pair_comm], by rw [h2, pair_comm]⟩
  have hswap : ∀ {u v w}, P u v w → P u w v := by
    rintro u v w ⟨e₁, e₂, e₃, hk, h1, h2, h3⟩
    exact ⟨e₃, e₂, e₁, hK.flip (hK.swap (hK.flip hk)),
      by rw [h3, pair_comm], by rw [h2, pair_comm], by rw [h1, pair_comm]⟩
  have hall : ∀ {u v w}, P u v w → A.tri u v w := by
    rintro u v w ⟨e₁, e₂, e₃, hk, h1, h2, h3⟩
    obtain ⟨t, ht1, ht2, ht3, hne12, hne13, hne23⟩ := hsupp e₁ e₂ e₃ hk
    have hs1 := A.mem_edges_subset t e₁ ht1
    have hs2 := A.mem_edges_subset t e₂ ht2
    have hs3 := A.mem_edges_subset t e₃ ht3
    rw [h1] at hs1; rw [h2] at hs2; rw [h3] at hs3
    have huv : u ≠ v := by
      intro he; subst he
      have hc := congrArg Finset.card h1
      rw [card_pair (A.e_ne e₁), pair_eq_singleton, card_singleton] at hc
      omega
    have hvw : v ≠ w := by
      intro he; subst he
      have hc := congrArg Finset.card h2
      rw [card_pair (A.e_ne e₂), pair_eq_singleton, card_singleton] at hc
      omega
    have hwu : w ≠ u := by
      intro he; subst he
      have hc := congrArg Finset.card h3
      rw [card_pair (A.e_ne e₃), pair_eq_singleton, card_singleton] at hc
      omega
    have hu : u ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset V) := hs1 (mem_insert_self _ _)
    have hv : v ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset V) := hs1 (mem_insert_of_mem (mem_singleton_self _))
    have hw : w ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset V) := hs2 (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert, mem_singleton] at hu hv hw
    exact A.tri_of_mem t.2.2.2 hu hv hw huv hvw hwu
  have hdisj : ∀ {u v w w'}, P u v w → P u v w' → w = w' := by
    intro u v w w' hP hP'
    have htw := hall hP
    have htw' := hall hP'
    rcases hP with ⟨e₁, e₂, e₃, hk, h1, h2, h3⟩
    rcases hP' with ⟨e₁', e₂', e₃', hk', h1', h2', h3'⟩
    have he1 : e₁ = e₁' := A.edge_ext_pair (h1.trans h1'.symm)
    subst he1
    have huv : u ≠ v := A.adj_ne (A.tri_adj htw)
    have hvw : v ≠ w := A.adj_ne (A.tri_adj₂₃ htw)
    have hvw' : v ≠ w' := A.adj_ne (A.tri_adj₂₃ htw')
    have hwu' : w' ≠ u := A.adj_ne (A.tri_adj₃₁ htw')
    rcases hK.unique hk hk' with rfl | rfl
    · have hp : ({v, w} : Finset V) = {v, w'} := h2.symm.trans h2'
      have hm : w ∈ ({v, w'} : Finset V) := hp ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm
      exact hm.resolve_left hvw.symm
    · have hp : ({v, w} : Finset V) = {w', u} := h2.symm.trans h3'
      have hm : v ∈ ({w', u} : Finset V) := hp ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact False.elim (hvw' h)
      · exact False.elim (huv h.symm)
  have hleave (v : V) : A.leaveDeg P v = ((leave (A.el (idx := idx)) (A.er (idx := idx)) K v).card : ℝ) := by
    unfold leaveDeg
    congr 1
    apply Finset.card_bij (fun u hu => (A.mkArc (idx := idx) v u (mem_filter.mp hu).2.1).1)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      rcases hu with ⟨hadj, hno⟩
      let a := A.mkArc (idx := idx) v u hadj
      have hp : ({A.el a.1, A.er a.1} : Finset V) = {v, u} := by
        rw [A.edge_pair_eq, A.tail_mkArc, A.head_mkArc]
      have hgoal : (A.el a.1 = v ∨ A.er a.1 = v) ∧ ¬ ∃ i j, K a.1 i j := by
        refine ⟨?_, ?_⟩
        · have hm : v ∈ ({A.el a.1, A.er a.1} : Finset V) := hp ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at hm
          exact hm.imp Eq.symm Eq.symm
        · rintro ⟨e₂, e₃, hk⟩
          obtain ⟨t, ht1, ht2, ht3, hne12, hne13, hne23⟩ := hsupp a.1 e₂ e₃ hk
          have hs1 := A.mem_edges_subset t a.1 ht1
          have hs2 := A.mem_edges_subset t e₂ ht2
          have hs3 := A.mem_edges_subset t e₃ ht3
          rw [hp] at hs1
          have hcardT : ({t.1.1, t.1.2.1, t.1.2.2} : Finset V).card = 3 := by
            have h12 : t.1.1 ≠ t.1.2.1 := A.adj_ne (A.tri_adj t.2.2.2)
            have h23 : t.1.2.1 ≠ t.1.2.2 := A.adj_ne (A.tri_adj₂₃ t.2.2.2)
            have h31 : t.1.2.2 ≠ t.1.1 := A.adj_ne (A.tri_adj₃₁ t.2.2.2)
            rw [card_insert_of_notMem (by simp [h12, Ne.symm h31]),
              card_insert_of_notMem (by simp [h23]), card_singleton]
          have hnevu : v ≠ u := A.adj_ne hadj
          have hsub : ({v, u} : Finset V) ⊂ {t.1.1, t.1.2.1, t.1.2.2} := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨hs1, fun he => ?_⟩
            have hc := congrArg Finset.card he
            rw [card_pair hnevu, hcardT] at hc; omega
          obtain ⟨w, hwT, hwnot⟩ := exists_of_ssubset hsub
          have hT : ({t.1.1, t.1.2.1, t.1.2.2} : Finset V) = {v, u, w} := by
            apply eq_of_subset_of_card_le
            · intro x hx
              by_contra hxnot
              have h4 : insert x (insert w ({v, u} : Finset V)) ⊆ {t.1.1, t.1.2.1, t.1.2.2} := by
                intro y hy
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl | rfl | rfl
                · exact hx
                · exact hwT
                · exact hs1 (mem_insert_self _ _)
                · exact hs1 (mem_insert_of_mem (mem_singleton_self _))
              have hwn : w ∉ ({v, u} : Finset V) := hwnot
              have hxn : x ∉ insert w ({v, u} : Finset V) := by
                intro hm; apply hxnot
                simp only [mem_insert, mem_singleton] at hm ⊢; tauto
              have hc4 := card_le_card h4
              rw [card_insert_of_notMem hxn, card_insert_of_notMem hwn, card_pair hnevu, hcardT] at hc4
              omega
            · rw [hcardT]
              have hwn : w ∉ ({v, u} : Finset V) := hwnot
              have h1 : ({v, u, w} : Finset V) = insert w {v, u} := by ext; simp; tauto
              rw [h1, card_insert_of_notMem hwn, card_pair hnevu]
          rw [hT] at hs2 hs3
          have hpair_cases (e : A.Edge idx) (hse : ({A.el e, A.er e} : Finset V) ⊆ {v, u, w})
              (hnea : e ≠ a.1) :
              ({A.el e, A.er e} : Finset V) = {u, w} ∨ ({A.el e, A.er e} : Finset V) = {w, v} := by
            have ha1 := hse (mem_insert_self _ _)
            have ha2 := hse (mem_insert_of_mem (mem_singleton_self _))
            have hne_e := A.e_ne e
            simp only [mem_insert, mem_singleton] at ha1 ha2
            rcases ha1 with h1 | h1 | h1 <;> rcases ha2 with h2 | h2 | h2
            · exact False.elim (hne_e (h1.trans h2.symm))
            · exact False.elim (hnea (A.edge_ext_pair (by rw [h1, h2, hp])))
            · right; rw [h1, h2, pair_comm]
            · exact False.elim (hnea (A.edge_ext_pair (by rw [h1, h2, hp, pair_comm])))
            · exact False.elim (hne_e (h1.trans h2.symm))
            · left; rw [h1, h2]
            · right; rw [h1, h2]
            · left; rw [h1, h2, pair_comm]
            · exact False.elim (hne_e (h1.trans h2.symm))
          rcases hpair_cases e₂ hs2 hne12.symm with h2 | h2 <;>
            rcases hpair_cases e₃ hs3 hne13.symm with h3 | h3
          · exact hne23 (A.edge_ext_pair (h2.trans h3.symm))
          · exact hno ⟨w, a.1, e₂, e₃, hk, hp, h2, h3⟩
          · exact hno ⟨w, a.1, e₃, e₂, hK.swap hk, hp, h3, h2⟩
          · exact hne23 (A.edge_ext_pair (h2.trans h3.symm))
      simpa [leave, incident] using hgoal
    · intro u₁ hu₁ u₂ hu₂ heq
      have hp1 : ({v, u₁} : Finset V) = {v, u₂} := by
        have h1 := A.edge_pair_eq (A.mkArc (idx := idx) v u₁ (mem_filter.mp hu₁).2.1)
        have h2 := A.edge_pair_eq (A.mkArc (idx := idx) v u₂ (mem_filter.mp hu₂).2.1)
        rw [A.tail_mkArc, A.head_mkArc] at h1 h2
        rw [← h1, heq, h2]
      have hm : u₁ ∈ ({v, u₂} : Finset V) := hp1 ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm
      exact hm.resolve_left (A.adj_ne (mem_filter.mp hu₁).2.1).symm
    · intro e he
      have he' : (A.el e = v ∨ A.er e = v) ∧ ¬ ∃ i j, K e i j := by
        simpa [leave, incident] using he
      rcases he' with ⟨hinc, hno⟩
      let u := if A.el e = v then A.er e else A.el e
      have hadj : A.adj v u := by
        rcases hinc with h | h
        · simp only [u, h, ↓reduceIte]; exact h ▸ e.2.1
        · have hne : A.el e ≠ v := h ▸ A.e_ne e
          simp only [u, hne, ↓reduceIte]; exact h ▸ A.symm e.2.1
      have hpe : ({A.el e, A.er e} : Finset V) = {v, u} := by
        rcases hinc with h | h
        · simp [u, h]
        · have hne : A.el e ≠ v := h ▸ A.e_ne e
          simp [u, h, hne, pair_comm]
      have heq : (A.mkArc (idx := idx) v u hadj).1 = e := by
        apply A.edge_ext_pair
        rw [A.edge_pair_eq, A.tail_mkArc, A.head_mkArc, hpe]
      refine ⟨u, ?_, heq⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hadj, ?_⟩
      rintro ⟨w, e₁, e₂, e₃, hk, h1, _, _⟩
      have he1 : e₁ = e := A.edge_ext_pair (h1.trans hpe.symm)
      exact hno ⟨e₂, e₃, he1 ▸ hk⟩
  refine ⟨P, hflip, hswap, hall, hdisj, ?_⟩
  simp_rw [hleave]
  have hdef : DirectedTriangles.lp p (G.deficit 1) = (∑ v, A.vertexDeficit v ^ p) ^ (1 / p) := by
    unfold DirectedTriangles.lp
    dsimp only [G]
    simp_rw [A.deficit_eq idx]
  rw [← hdef]
  exact hbd

end Lift
end AllowedGraph
end
end LocalLeave.Auxiliary
