module
public import Pools
public import PoolMatching
import Mathlib.Tactic
open Finset Classical
namespace LocalLeave.Auxiliary
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]

/-- Explicit finite matching hypothesis. No existence theorem is postulated.
Here B is the permitted number missed per monitored star. -/
@[expose] public def StarBound (V : Type) [Fintype V] (n t : ℕ) (B : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ 3*n^2 →
    ∀ g : X → X → X → ℕ,
    (∀ x y z, g x y z = g y x z ∧ g x y z = g x z y) →
    (∀ x z, g x x z = 0) →
    (∀ x, let d := degree (fun a b c => (g a b c:ℝ)) x
          (n:ℝ)^7 - (n:ℝ)^5 ≤ d ∧ d ≤ (n:ℝ)^7) →
    (∀ x y, (∑ z, (g x y z:ℝ)) ≤ 3*(n:ℝ)^7/t) →
    ∀ S : V → Finset X, (∀ v, (S v).card ≤ n) →
    (∀ x, (univ.filter (fun v => x ∈ S v)).card ≤ 2) →
    ∃ M : X → X → X → Prop, Matching M ∧ (∀ x y z, M x y z → 0 < g x y z) ∧
      ∀ v, (((S v).filter (fun x => ¬∃ y z, M x y z)).card:ℝ) ≤ B

@[expose] public def star (l r : E → V) (v : V) : Finset E :=
  univ.filter (fun e => incident l r e v)

@[expose] public def leave (l r : E → V) (K : E → E → E → Prop) (v : V) : Finset E :=
  univ.filter (fun e => incident l r e v ∧ ¬∃ i j, K e i j)

omit [Fintype V] in
private theorem res_le (l r : E → V) (f : E → E → E → ℝ)
    (hn : ∀ e i j, 0 ≤ f e i j) (v : V) :
    residual l r f v ≤ (star l r v).card := by
  unfold residual star
  rw [← sum_filter]
  have dn (e) : 0 ≤ degree f e :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _ _) (by norm_num)
  simpa using (sum_le_sum (s := univ.filter (fun e => incident l r e v))
    fun e _ => show 1-degree f e ≤ 1 by linarith [dn e])

/-- All finite steps between a capped fractional packing and integral
rounding, conditional solely on the 3-uniform matching estimate. -/
public theorem round_of_starBound (l r : E → V) (hne : ∀ e, l e ≠ r e)
    (t : ℕ) (ht : 3 ≤ t) (f : E → E → E → ℝ)
    (hn : ∀ e i j, 0 ≤ f e i j)
    (hf : ∀ e i j, f e i j = f i e j)
    (hs : ∀ e i j, f e i j = f e j i)
    (hd : ∀ e i, f e e i = 0)
    (hc : ∀ e, degree f e ≤ 1)
    (hp : ∀ e i, ∑ j, f e i j ≤ 3/(t:ℝ))
    (n : ℕ) (h5 : 5 ≤ n) (hv : Fintype.card V ≤ n) (he : Fintype.card E ≤ n^2)
    (htn : t ≤ n) (hstar : ∀ v, (star l r v).card ≤ n)
    (B : ℝ) (hB : 0 ≤ B) (input : StarBound V n t B) (p : ℝ) (hp1 : 1 ≤ p) :
    ∃ K : E → E → E → Prop, Matching K ∧ (∀ e i j, K e i j → 0 < f e i j) ∧
      (∑ v, ((leave l r K v).card:ℝ)^p)^(1/p) ≤
        (∑ v, residual l r f v ^ p)^(1/p) + (Fintype.card V:ℝ)^(1/p)*(B+t+1) := by
  let A := Pools t (residual l r f)
  obtain ⟨D,hl,hr,ef,et,_,allow⟩ := construct l r hne t ht f hn hf hs hd hc hp
  have vert : Fintype.card (E ⊕ A) ≤ 3*n^2 :=
    vertex_count t _ n hv he htn (fun v => (res_le l r f hn v).trans (by exact_mod_cast hstar v))
  let emb : E ↪ E ⊕ A := ⟨Sum.inl,Sum.inl_injective⟩
  let S (v) := (star l r v).map emb
  have small (v) : (S v).card ≤ n := by simpa [S] using hstar v
  have sparse (x : E ⊕ A) : (univ.filter (fun v => x ∈ S v)).card ≤ 2 := by
    cases x with
    | inr a => simp [S,emb]
    | inl e =>
      have sub : univ.filter (fun v => Sum.inl e ∈ S v) ⊆ ({l e,r e} : Finset V) := by
        intro v
        simp [S,emb,star,incident,eq_comm]
      exact (card_le_card sub).trans (by rw [card_insert_of_notMem (by simp [hne e]),card_singleton])
  have pairs (x y) : (∑ z, (D.copies (n^7) x y z:ℝ)) ≤ 3*(n:ℝ)^7/t := by
    have H := D.copies_pair (n^7) x y
    rw [et] at H
    convert H using 1
    norm_cast
  obtain ⟨M,hm,supp,miss⟩ := input _ vert _ (D.copies_symmetric (n^7)) (D.copies_diagonal (n^7))
    (D.degree_window n h5 vert) pairs S small (by
      intro x
      refine le_trans ?_ (sparse x)
      apply card_le_card
      intro v hv
      simpa using hv)
  have lost (v) : ((D.missed M v).card:ℝ) ≤ B := by
    have eq : (S v).filter (fun x => ¬∃ y z, M x y z) = (D.missed M v).map emb := by
      unfold S
      rw [filter_map]
      simp only [Data.missed,hl,hr,star,filter_filter,emb,Function.Embedding.coeFn_mk,Function.comp_apply]
      congr 1
    simpa only [eq,card_map] using miss v
  obtain ⟨keep,pos,bd⟩ := D.transfer M (n^7) hm supp allow B hB lost p hp1
  refine ⟨Data.kept M,keep,by simpa only [ef] using pos,?_⟩
  have eq (v) : D.leftOver M v = leave l r (Data.kept M) v := by
    ext e
    simp [Data.leftOver,leave,hl,hr,Data.kept]
  simp_rw [eq,hl,hr,ef,et] at bd
  exact bd

end
end LocalLeave.Auxiliary
