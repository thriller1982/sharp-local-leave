module
public import Symmetric
import Mathlib.Tactic

namespace FractionalTripartite.DirectedTriangles
noncomputable section

/-- The two orientations of the unique edge of K₂. -/
@[expose] public def singleEdge : DirectedTriangles Bool Bool Empty where
  tail := id
  head := Bool.not
  vertex := fun t => nomatch t
  vertex_injective := fun t => nomatch t
  edge := fun t => nomatch t
  edge_injective := fun t => nomatch t
  tail_edge := fun t => nomatch t
  head_edge := fun t => nomatch t
  completionUnique := fun _ p => nomatch p.1

public def singleReversal : singleEdge.Reversal where
  arc := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  face := Equiv.refl _
  invol := Bool.not_not
  involT := fun _ => rfl
  tail := fun _ => rfl
  incidence := fun t => nomatch t

private theorem deg (v : Bool) : singleEdge.tailSum (fun _ => 1) v = 1 := by
  cases v <;> simp [tailSum,singleEdge]

public theorem attained (v : Bool) (w : Empty → ℝ) :
    singleEdge.tailSum (fun e => 1 - singleEdge.edgeLoad w e) v = 1 ∧
    singleEdge.deficit (fun _ => 1) v = 2/3 := by
  have h (e : Bool) : singleEdge.shortfall (fun _ => 1) e = 2/3 := by
    unfold shortfall
    rw [deg,deg]
    norm_num [localMass]
  constructor
  · simpa [edgeLoad] using deg v
  · unfold deficit
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · norm_num
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hy
      rw [h]
      split <;> norm_num
    · apply Finset.le_max'
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by simp [h,show singleEdge.tail v = v from rfl]⟩

/-- No smaller factor works uniformly, even if the packing can depend on p. -/
public theorem factor_optimal (p C : ℝ) (hp : 0 < p) (hn : 0 ≤ C) (hc : C < 3/2)
    (w : Empty → ℝ) :
    (∑ v, (C * singleEdge.deficit (fun _ => 1) v)^p) <
      ∑ v, (singleEdge.tailSum (fun e => 1 - singleEdge.edgeLoad w e) v)^p := by
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro v _
  rw [(attained v w).1,(attained v w).2]
  exact Real.rpow_lt_rpow (by positivity) (by linarith) hp

end
end FractionalTripartite.DirectedTriangles
