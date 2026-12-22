module

public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Basic
public import PaperLib.Combinatorics.Quiver.InfinitePath

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Unconditional Reduction Theorem for Leavitt Path Algebras of Arbitrary Quivers

This module proves the unconditional Reduction Theorem for unweighted Leavitt path algebras
`Quiver.RowFiniteLeavittPathAlgebra K V` over an arbitrary field `K` and an arbitrary quiver `V`
(allowing both infinitely many vertices and infinite-emitter vertices), under standard Lean axioms,
together with homomorphic injectivity criteria and concrete infinite-emitter witnesses:

1. **Unconditional Reduction Theorem (`namespace Quiver.RowFiniteLeavittPathAlgebra`)**:
   `reduction_theorem_arbitrary` — for every nonzero `x : RowFiniteLeavittPathAlgebra K V`, there
   exist `a, b : RowFiniteLeavittPathAlgebra K V` such that `a * x * b` is either a vertex
   idempotent `vertex v` or a polynomial with nonzero constant term in a cycle without exits based
   at `v`. At an infinite emitter `u`, right multiplication by an outgoing arrow outside the finite
   first-arrow ghost support reduces ghost degree, while vanishing against such an arrow forces the
   ghost-free component to vanish and exposes a ghost-cancelling arrow inside the finite support.
2. **Injectivity criteria for non-unital algebra homomorphisms**:
   `injective_of_vertex_and_noExitCycle_ne_zero` and `injective_of_everyCycleHasExit`, establishing
   injectivity of `φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] A` from nonvanishing on vertices and
   no-exit cycle polynomials (and unconditionally from vertex nonvanishing when every cycle has an
   exit).
3. **Infinite-emitter witnesses (`Quiver.InfiniteEmitterTwoQuiver`)**:
   `not_isRowFinite_infiniteEmitterTwoQuiver`, `everyCycleHasExit_infiniteEmitterTwoQuiver`,
   `infiniteEmitterTwoQuiver_defect_reduction`, `infiniteEmitterTwoQuiver_defect_ne_zero`, and
   `exists_vertex_reduction_infiniteEmitterTwo`, exhibiting the nonzero projection defect
   `vertex false - arrow 0 * ghost 0` at an infinite emitter and its explicit reduction to the sink
   idempotent `vertex true`.

## Main declarations

* `Quiver.RowFiniteLeavittPathAlgebra.reduction_theorem_arbitrary`.
* `Quiver.RowFiniteLeavittPathAlgebra.injective_of_vertex_and_noExitCycle_ne_zero`,
  `Quiver.RowFiniteLeavittPathAlgebra.injective_of_everyCycleHasExit`.
* `Quiver.RowFiniteLeavittPathAlgebra.not_isRowFinite_infiniteEmitterTwoQuiver`,
  `Quiver.RowFiniteLeavittPathAlgebra.everyCycleHasExit_infiniteEmitterTwoQuiver`,
  `Quiver.RowFiniteLeavittPathAlgebra.infiniteEmitterTwoQuiver_defect_reduction`,
  `Quiver.RowFiniteLeavittPathAlgebra.infiniteEmitterTwoQuiver_defect_ne_zero`,
  `Quiver.RowFiniteLeavittPathAlgebra.exists_vertex_reduction_infiniteEmitterTwo`.

## References

* Shigeru Kuroda, Tran Giang Nam, *Anick type automorphisms and new irreducible representations
  of Leavitt path algebras*, arXiv:2103.00698 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w w'

namespace Quiver

namespace RowFiniteLeavittPathAlgebra

/-! ### 1. Ghost-degree filtration and infinite-emitter decomposition -/

section ReductionTheorem

variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]

variable (K V) in
private noncomputable def ghostDegSpan (d : ℕ) :
    Submodule K (RowFiniteLeavittPathAlgebra K V) :=
  Submodule.span K
    {y | ∃ (u v z : V) (p : Path u z) (q : Path v z), q.length ≤ d ∧ y = realPath p * ghostPath q}

private theorem ghostDegSpan_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ghostDegSpan K V d₁ ≤ ghostDegSpan K V d₂ :=
  Submodule.span_mono fun _ ⟨u, v, z, p, q, hlen, hy⟩ ↦ ⟨u, v, z, p, q, hlen.trans h, hy⟩

private theorem exists_mem_ghostDegSpan (x : RowFiniteLeavittPathAlgebra K V) :
    ∃ d : ℕ, x ∈ ghostDegSpan K V d := by
  have hx : x ∈ Submodule.span K (realGhostMonomialSet K V) := by
    rw [span_realGhostMonomialSet_eq_top]; trivial
  refine Submodule.span_induction (p := fun y _ ↦ ∃ d, y ∈ ghostDegSpan K V d)
    (fun y hy ↦ ?_) ⟨0, Submodule.zero_mem _⟩
    (fun _ _ _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ ↦
      ⟨max d₁ d₂, Submodule.add_mem _ (ghostDegSpan_mono (le_max_left _ _) h₁)
        (ghostDegSpan_mono (le_max_right _ _) h₂)⟩)
    (fun c _ _ ⟨d, hd⟩ ↦ ⟨d, Submodule.smul_mem _ c hd⟩) hx
  rcases hy with ⟨u, v, z, p, q, rfl⟩
  exact ⟨q.length, Submodule.subset_span ⟨u, v, z, p, q, le_rfl, rfl⟩⟩

private theorem mul_vertex_mem_ghostDegSpan {d : ℕ} {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ∈ ghostDegSpan K V d) (u : V) : x * vertex u ∈ ghostDegSpan K V d := by
  refine Submodule.span_induction (p := fun y _ ↦ y * vertex u ∈ ghostDegSpan K V d)
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
  rcases hy with ⟨a, b, c, p, q, hlen, rfl⟩
  by_cases hbu : b = u
  · subst hbu
    rw [mul_assoc, ghostPath_mul_vertex]
    exact Submodule.subset_span ⟨a, b, c, p, q, hlen, rfl⟩
  · rw [mul_assoc, ← ghostPath_mul_vertex q, mul_assoc, vertex_mul_vertex_of_ne hbu, mul_zero,
      mul_zero]
    exact Submodule.zero_mem _

private theorem mul_vertex_mem_ghostDegSpan_zero_of_isSink {d : ℕ}
    {x : RowFiniteLeavittPathAlgebra K V} (hx : x ∈ ghostDegSpan K V d)
    {u : V} (hu : TauCeti.Quiver.IsSink u) : x * vertex u ∈ ghostDegSpan K V 0 := by
  refine Submodule.span_induction (p := fun y _ ↦ y * vertex u ∈ ghostDegSpan K V 0)
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
  rcases hy with ⟨a, b, c, p, q, _, rfl⟩
  by_cases hbu : b = u
  · subst hbu
    have hbc : b = c := hu.eq_of_path q
    subst hbc
    obtain rfl := hu.path_self_eq_nil q
    rw [mul_assoc, ghostPath_mul_vertex]
    exact Submodule.subset_span ⟨a, b, b, p, Path.nil, le_rfl, rfl⟩
  · rw [mul_assoc, ← ghostPath_mul_vertex q, mul_assoc, vertex_mul_vertex_of_ne hbu, mul_zero,
      mul_zero]
    exact Submodule.zero_mem _

private theorem mul_arrow_mem_ghostDegSpan {d : ℕ} {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ∈ ghostDegSpan K V (d + 1)) {u z : V} (e : u ⟶ z) :
    x * arrow e ∈ ghostDegSpan K V d := by
  refine Submodule.span_induction (p := fun y _ ↦ y * arrow e ∈ ghostDegSpan K V d)
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
  rcases hy with ⟨a, b, c, p, q, hlen, rfl⟩
  by_cases hbu : b = u
  · subst hbu
    by_cases hq0 : q.length = 0
    · have hbc : b = c := Path.eq_of_length_zero q hq0
      subst hbc
      obtain rfl := Path.eq_nil_of_length_zero q hq0
      rw [ghostPath_nil, realPath_mul_vertex, ← realPath_cons, ← realPath_mul_vertex (p.cons e),
        ← ghostPath_nil z]
      exact Submodule.subset_span ⟨a, z, z, p.cons e, Path.nil, Nat.zero_le d, rfl⟩
    · obtain ⟨w', f, q', rfl⟩ := Path.exists_toPath_comp_of_length_pos (Nat.pos_of_ne_zero hq0)
      rw [Path.length_comp, Path.length_toPath] at hlen
      rw [ghostPath_comp, ghostPath_toPath, mul_assoc, mul_assoc]
      by_cases hstar : (⟨w', f⟩ : Star b) = ⟨z, e⟩
      · obtain ⟨rfl, hf⟩ := Sigma.mk.inj hstar
        obtain rfl := eq_of_heq hf
        rw [ghost_mul_arrow_self, ghostPath_mul_vertex]
        exact Submodule.subset_span ⟨a, w', c, p, q', by omega, rfl⟩
      · rw [ghost_mul_arrow_of_ne (x := ⟨w', f⟩) (y := ⟨z, e⟩) hstar, mul_zero, mul_zero]
        exact Submodule.zero_mem _
  · rw [mul_assoc, ← ghostPath_mul_vertex q, ← vertex_mul_arrow e, mul_assoc,
      ← mul_assoc (vertex b), vertex_mul_vertex_of_ne hbu, zero_mul, mul_zero, mul_zero]
    exact Submodule.zero_mem _

private theorem vertex_mul_mul_vertex_mem_span_realPath {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ∈ ghostDegSpan K V 0) (u v : V) :
    vertex (k := K) u * x * vertex v ∈
      Submodule.span K (Set.range (realPath (k := K) (u := u) (v := v))) := by
  refine Submodule.span_induction
    (p := fun y _ ↦ vertex u * y * vertex v ∈ Submodule.span K (Set.range _))
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add, add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
  rcases hy with ⟨a, b, z, p, q, hlen, rfl⟩
  have hbz : b = z := Path.eq_of_length_zero q (Nat.eq_zero_of_le_zero hlen)
  subst hbz
  obtain rfl := Path.eq_nil_of_length_zero q (Nat.eq_zero_of_le_zero hlen)
  rw [ghostPath_nil, realPath_mul_vertex]
  by_cases hau : u = a
  · subst hau
    by_cases hbv : b = v
    · subst hbv
      rw [vertex_mul_realPath, realPath_mul_vertex]
      exact Submodule.subset_span ⟨p, rfl⟩
    · rw [vertex_mul_realPath, ← realPath_mul_vertex p, mul_assoc,
        vertex_mul_vertex_of_ne hbv, mul_zero]
      exact Submodule.zero_mem _
  · rw [← vertex_mul_realPath p, ← mul_assoc, vertex_mul_vertex_of_ne hau, zero_mul, zero_mul]
    exact Submodule.zero_mem _

private theorem graded_zero_add_sum_ne_zero {ι : Type*} {z : V} {c₀ : K} (hc₀ : c₀ ≠ 0)
    (S : Finset ι) (f : ι → RowFiniteLeavittPathAlgebra K V)
    (hpos : ∀ i ∈ S, f i = 0 ∨ ∃ (u w : V) (r : Path u w) (d : K),
      0 < r.length ∧ f i = d • realPath r) :
    c₀ • vertex (k := K) z + ∑ i ∈ S, f i ≠ 0 := by
  intro h0
  let π₀ : RowFiniteLeavittPathAlgebra K V →+ RowFiniteLeavittPathAlgebra K V :=
    { toFun := fun a ↦ (DirectSum.decompose (unweightedGrading K V) a 0 :
        RowFiniteLeavittPathAlgebra K V)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  have hdec : π₀ (c₀ • vertex z) + ∑ i ∈ S, π₀ (f i) = 0 := by
    rw [← map_sum, ← map_add, h0, map_zero]
  have hfirst : π₀ (c₀ • vertex z) = c₀ • vertex z := by
    change (DirectSum.decompose (unweightedGrading K V) (c₀ • vertex z) 0 :
      RowFiniteLeavittPathAlgebra K V) = c₀ • vertex z
    have hmem : c₀ • vertex (k := K) z ∈ unweightedGrading K V 0 :=
      Submodule.smul_mem _ c₀ (vertex_mem_unweightedGrading z)
    rw [DirectSum.decompose_of_mem (unweightedGrading K V) hmem, DirectSum.of_eq_same]
  have hsum : (∑ i ∈ S, π₀ (f i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases hpos i hi with hzero | ⟨u, w, r, d, hr_pos, hfi⟩
    · rw [hzero, map_zero]
    · rw [hfi]
      change (DirectSum.decompose (unweightedGrading K V) (d • realPath r) 0 :
        RowFiniteLeavittPathAlgebra K V) = 0
      have hmem : d • realPath (k := K) r ∈ unweightedGrading K V (r.length : ℤ) :=
        Submodule.smul_mem _ d (realPath_mem_unweightedGrading r)
      have hne : (r.length : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hr_pos)
      rw [DirectSum.decompose_of_mem (unweightedGrading K V) hmem,
        DirectSum.of_eq_of_ne (r.length : ℤ) 0 _ hne.symm, ZeroMemClass.coe_zero]
  rw [hfirst, hsum, add_zero] at hdec
  have hv : vertex (k := K) z = 0 := by
    rw [← one_smul K (vertex z), ← inv_mul_cancel₀ hc₀, mul_smul, hdec, smul_zero]
  exact vertex_ne_zero z hv

private theorem exists_ghost_first_arrow_decomp {d : ℕ} {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ∈ ghostDegSpan K V (d + 1)) (u : V) :
    ∃ (y₀ : RowFiniteLeavittPathAlgebra K V) (F : Finset (Star u))
      (g : Star u → RowFiniteLeavittPathAlgebra K V),
      y₀ ∈ ghostDegSpan K V 0 ∧ y₀ * vertex u = y₀ ∧
      (∀ s ∈ F, g s ∈ ghostDegSpan K V d ∧ g s * vertex s.1 = g s) ∧
      x * vertex u = y₀ + ∑ s ∈ F, g s * ghost s.2 := by
  classical
  refine Submodule.span_induction
    (p := fun z _ ↦ ∃ (y₀ : RowFiniteLeavittPathAlgebra K V) (F : Finset (Star u))
      (g : Star u → RowFiniteLeavittPathAlgebra K V),
      y₀ ∈ ghostDegSpan K V 0 ∧ y₀ * vertex u = y₀ ∧
      (∀ s ∈ F, g s ∈ ghostDegSpan K V d ∧ g s * vertex s.1 = g s) ∧
      z * vertex u = y₀ + ∑ s ∈ F, g s * ghost s.2)
    (fun z hz ↦ ?_)
    ⟨0, ∅, 0, Submodule.zero_mem _, zero_mul _, by simp, by simp⟩
    (fun z₁ z₂ _ _ ⟨y₁, F₁, g₁, hy₁_mem, hy₁_v, hg₁, hz₁⟩
      ⟨y₂, F₂, g₂, hy₂_mem, hy₂_v, hg₂, hz₂⟩ ↦ ?_)
    (fun c z _ ⟨y₀, F, g, hy₀_mem, hy₀_v, hg, hz⟩ ↦ ?_) hx
  · rcases hz with ⟨a, b, c, p, q, hlen, rfl⟩
    by_cases hbu : b = u
    · subst hbu
      by_cases hq0 : q.length = 0
      · have hbc : b = c := Path.eq_of_length_zero q hq0
        subst hbc
        obtain rfl := Path.eq_nil_of_length_zero q hq0
        refine ⟨realPath p * ghostPath (Path.nil : Path b b), ∅, 0,
          Submodule.subset_span ⟨a, b, b, p, Path.nil, le_rfl, rfl⟩,
          by rw [mul_assoc, ghostPath_mul_vertex], by simp, ?_⟩
        rw [Finset.sum_empty, add_zero, mul_assoc, ghostPath_mul_vertex]
      · obtain ⟨w', f, q', rfl⟩ := Path.exists_toPath_comp_of_length_pos (Nat.pos_of_ne_zero hq0)
        rw [Path.length_comp, Path.length_toPath] at hlen
        let s₀ : Star b := ⟨w', f⟩
        refine ⟨0, {s₀}, fun _ ↦ realPath p * ghostPath q', Submodule.zero_mem _, zero_mul _,
          fun s hs ↦ ?_, ?_⟩
        · obtain rfl := Finset.mem_singleton.mp hs
          exact ⟨Submodule.subset_span ⟨a, w', c, p, q', by omega, rfl⟩,
            by rw [mul_assoc, ghostPath_mul_vertex]⟩
        · rw [zero_add, Finset.sum_singleton, mul_assoc, ghostPath_mul_vertex,
            ghostPath_comp, ghostPath_toPath, ← mul_assoc]
    · refine ⟨0, ∅, 0, Submodule.zero_mem _, zero_mul _, by simp, ?_⟩
      rw [Finset.sum_empty, add_zero, mul_assoc, ← ghostPath_mul_vertex q, mul_assoc,
        vertex_mul_vertex_of_ne hbu, mul_zero, mul_zero]
  · let g₁' : Star u → RowFiniteLeavittPathAlgebra K V := fun s ↦ if s ∈ F₁ then g₁ s else 0
    let g₂' : Star u → RowFiniteLeavittPathAlgebra K V := fun s ↦ if s ∈ F₂ then g₂ s else 0
    refine ⟨y₁ + y₂, F₁ ∪ F₂, fun s ↦ g₁' s + g₂' s,
      Submodule.add_mem _ hy₁_mem hy₂_mem,
      by rw [add_mul, hy₁_v, hy₂_v],
      fun s _ ↦ ⟨Submodule.add_mem _
        (by dsimp only [g₁']; split_ifs with h₁
            · exact (hg₁ s h₁).1
            · exact Submodule.zero_mem _)
        (by dsimp only [g₂']; split_ifs with h₂
            · exact (hg₂ s h₂).1
            · exact Submodule.zero_mem _),
        by rw [add_mul]; congr 1
           · dsimp only [g₁']; split_ifs with h₁
             · exact (hg₁ s h₁).2
             · exact zero_mul _
           · dsimp only [g₂']; split_ifs with h₂
             · exact (hg₂ s h₂).2
             · exact zero_mul _⟩, ?_⟩
    have hsum₁ : ∑ s ∈ F₁ ∪ F₂, g₁' s * ghost s.2 = ∑ s ∈ F₁, g₁ s * ghost s.2 := by
      rw [← Finset.sum_subset Finset.subset_union_left
        (fun s _ hs ↦ by simp only [g₁', hs, ↓reduceIte, zero_mul])]
      exact Finset.sum_congr rfl fun s hs ↦ by simp only [g₁', hs, ↓reduceIte]
    have hsum₂ : ∑ s ∈ F₁ ∪ F₂, g₂' s * ghost s.2 = ∑ s ∈ F₂, g₂ s * ghost s.2 := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun s _ hs ↦ by simp only [g₂', hs, ↓reduceIte, zero_mul])]
      exact Finset.sum_congr rfl fun s hs ↦ by simp only [g₂', hs, ↓reduceIte]
    rw [add_mul, hz₁, hz₂]
    simp only [add_mul, Finset.sum_add_distrib, hsum₁, hsum₂, add_add_add_comm]
  · refine ⟨c • y₀, F, fun s ↦ c • g s,
      Submodule.smul_mem _ c hy₀_mem,
      by rw [smul_mul_assoc, hy₀_v],
      fun s hs ↦ ⟨Submodule.smul_mem _ c (hg s hs).1,
        by rw [smul_mul_assoc, (hg s hs).2]⟩, ?_⟩
    rw [smul_mul_assoc, hz, smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ (smul_mul_assoc c (g s) (ghost s.2)).symm

private theorem eq_zero_of_mem_ghostDegSpan_zero_of_mul_arrow_eq_zero
    {y₀ : RowFiniteLeavittPathAlgebra K V} (hy₀_mem : y₀ ∈ ghostDegSpan K V 0)
    {u z : V} (hy₀_v : y₀ * vertex u = y₀) (e : u ⟶ z) (hy₀e : y₀ * arrow e = 0) :
    y₀ = 0 := by
  classical
  by_contra hy₀_ne
  obtain ⟨A, hL, -⟩ := exists_finsetVertexSum_mul_eq K V y₀
  have ha_ex : ∃ a ∈ A, vertex (k := K) a * y₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hy₀_ne
    rw [← hL, finsetVertexSum_def, Finset.sum_mul]
    exact Finset.sum_eq_zero fun a ha ↦ hall a ha
  obtain ⟨a, _, ha_ne⟩ := ha_ex
  have hay_mem : vertex (k := K) a * y₀ ∈
      Submodule.span K (Set.range (realPath (k := K) (u := a) (v := u))) := by
    have hay_eq : vertex (k := K) a * y₀ = vertex a * y₀ * vertex u := by
      rw [mul_assoc, hy₀_v]
    rw [hay_eq]
    exact vertex_mul_mul_vertex_mem_span_realPath hy₀_mem a u
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hay_mem
  rw [Finsupp.sum] at hc
  have hc_ne : c.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hc
    exact ha_ne hc.symm
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image c.support Path.length hc_ne
  have hcp₀ : c p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
  have hsum_cons : ∑ p ∈ c.support, c p • realPath (k := K) (p.cons e) = 0 := by
    have hmul : (∑ p ∈ c.support, c p • realPath (k := K) p) * arrow e = 0 := by
      rw [hc, mul_assoc, hy₀e, mul_zero]
    rw [Finset.sum_mul] at hmul
    simpa only [smul_mul_assoc, realPath_cons] using hmul
  have hleft : ghostPath (k := K) (p₀.cons e) *
      (∑ p ∈ c.support, c p • realPath (p.cons e)) = 0 := by
    rw [hsum_cons, mul_zero]
  rw [← Finset.add_sum_erase c.support _ hp₀, mul_add, mul_smul_comm,
    ghostPath_mul_realPath_self, Finset.mul_sum] at hleft
  refine graded_zero_add_sum_ne_zero hcp₀ (c.support.erase p₀)
    (fun p ↦ ghostPath (k := K) (p₀.cons e) * (c p • realPath (p.cons e)))
    (fun p hp ↦ ?_) hleft
  rw [mul_smul_comm]
  rcases ghostPath_mul_realPath_trichotomy (k := K) (p₀.cons e) (p.cons e) with
      ⟨r, hr⟩ | ⟨r, hr⟩ | h0
  · right
    have hr_pos : 0 < r.length := by
      by_contra hle
      have hr0 : r.length = 0 := Nat.eq_zero_of_not_pos hle
      obtain rfl := Path.eq_nil_of_length_zero r hr0
      rw [Path.comp_nil] at hr
      exact Finset.ne_of_mem_erase hp (eq_of_heq (Path.cons.inj hr).2.1)
    exact ⟨z, z, r, c p, hr_pos, by rw [hr, ghostPath_mul_realPath_comp]⟩
  · exfalso
    have hle : p₀.length ≤ p.length := hp₀_min p (Finset.mem_of_mem_erase hp)
    have hlen := congrArg Path.length hr
    rw [Path.length_comp, Path.length_cons, Path.length_cons] at hlen
    have hr0 : r.length = 0 := by omega
    obtain rfl := Path.eq_nil_of_length_zero r hr0
    rw [Path.comp_nil] at hr
    exact Finset.ne_of_mem_erase hp (eq_of_heq (Path.cons.inj hr).2.1).symm
  · exact Or.inl (by rw [h0, smul_zero])

/-! ### 2. Base case and unconditional Reduction Theorem -/

private theorem real_combo_reduction_aux :
    ∀ (n : ℕ) {u v : V} (S : Finset (Path u v)) (c : Path u v → K),
      S.card = n → (∑ p ∈ S, c p • realPath (k := K) p) ≠ 0 →
      ∃ a b : RowFiniteLeavittPathAlgebra K V,
        (∃ w : V, a * (∑ p ∈ S, c p • realPath p) * b = vertex w) ∨
        (∃ (w : V) (cyc : Path w w) (s : Finset ℕ) (coeff : ℕ → K),
          cyc.IsNoExitCycle ∧ 0 ∈ s ∧ coeff 0 ≠ 0 ∧
          a * (∑ p ∈ S, c p • realPath p) * b =
            ∑ m ∈ s, coeff m • realPath (cyc.cyclePowNat m)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v S c hcard hx
    by_cases hS0 : S = ∅
    · subst hS0; simp at hx
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS0
      by_cases hzero : ∃ p ∈ S, c p = 0
      · obtain ⟨p, hpS, hcp⟩ := hzero
        have heq : ∑ q ∈ S, c q • realPath (k := K) q =
            ∑ q ∈ S.erase p, c q • realPath q := by
          rw [← Finset.add_sum_erase S _ hpS, hcp, zero_smul, zero_add]
        rw [heq] at hx ⊢
        exact ih (S.erase p).card (hcard ▸ Finset.card_erase_lt_of_mem hpS) (S.erase p) c rfl hx
      · push Not at hzero
        obtain ⟨p₀, hp₀S, hp₀_min⟩ := Finset.exists_min_image S Path.length hSne
        have hcp₀ : c p₀ ≠ 0 := hzero p₀ hp₀S
        let x : RowFiniteLeavittPathAlgebra K V := ∑ p ∈ S, c p • realPath p
        let y : RowFiniteLeavittPathAlgebra K V := ghostPath p₀ * x
        have hy_expand : y = c p₀ • vertex v +
            ∑ p ∈ S.erase p₀, c p • (ghostPath p₀ * realPath p) := by
          simp only [y, x, ← Finset.add_sum_erase S _ hp₀S, mul_smul_comm,
            ghostPath_mul_realPath_self, Finset.mul_sum]
        let isExt (p : Path u v) : Prop := ∃ r : Path v v, p = p₀.comp r
        let T_src : Finset (Path u v) := (S.erase p₀).filter isExt
        have hy_filt : y = c p₀ • vertex v +
            ∑ p ∈ T_src, c p • (ghostPath p₀ * realPath p) := by
          rw [hy_expand]; congr 1; symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          have hnotExt : ¬ ∃ r : Path v v, p = p₀.comp r := fun h ↦
            hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
          rcases ghostPath_mul_realPath_trichotomy (k := K) p₀ p with ⟨r, hr⟩ | ⟨r, hr⟩ | h0
          · exact False.elim (hnotExt ⟨r, hr⟩)
          · have hle : p₀.length ≤ p.length := hp₀_min p (Finset.mem_of_mem_erase hp)
            have hlen := congrArg Path.length hr
            rw [Path.length_comp] at hlen
            have hr0 : r.length = 0 := by omega
            obtain rfl := Path.eq_nil_of_length_zero r hr0
            rw [Path.comp_nil] at hr
            exact False.elim ((Finset.ne_of_mem_erase hp) hr.symm)
          · rw [h0, smul_zero]
        by_cases hT0 : T_src = ∅
        · rw [hT0, Finset.sum_empty, add_zero] at hy_filt
          refine ⟨(c p₀)⁻¹ • ghostPath p₀, vertex v, Or.inl ⟨v, ?_⟩⟩
          change ((c p₀)⁻¹ • ghostPath p₀) * x * vertex v = vertex v
          rw [smul_mul_assoc, show ghostPath p₀ * x = y from rfl, hy_filt, smul_smul,
            inv_mul_cancel₀ hcp₀, one_smul, vertex_mul_self]
        · have hTne : T_src.Nonempty := Finset.ne_empty_iff_nonempty.mp hT0
          let toTail (p : Path u v) : Path v v :=
            if h : isExt p then h.choose else Path.nil
          have htoTail_eq : ∀ p ∈ T_src, p = p₀.comp (toTail p) := fun p hp ↦ by
            have h : isExt p := (Finset.mem_filter.mp hp).2
            simp only [toTail, h, ↓reduceDIte]; exact h.choose_spec
          have htoTail_pos : ∀ p ∈ T_src, 0 < (toTail p).length := fun p hp ↦ by
            have hpeq := htoTail_eq p hp
            by_contra hle
            have h0 : (toTail p).length = 0 := Nat.eq_zero_of_not_pos hle
            have hnil : toTail p = Path.nil := Path.eq_nil_of_length_zero _ h0
            rw [hnil, Path.comp_nil] at hpeq
            exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_filter _ hp)) hpeq
          have hy_tails : y = c p₀ • vertex v +
              ∑ p ∈ T_src, c p • realPath (toTail p) := by
            rw [hy_filt]; congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            congr 1
            conv_lhs => rw [htoTail_eq p hp]
            rw [ghostPath_mul_realPath_comp]
          by_cases hv : v ∈ noExitCycleVertices V
          · obtain ⟨cyc, hcyc⟩ := mem_noExitCycleVertices_iff_exists_based.mp hv
            have hpow : ∀ p ∈ T_src, ∃ m : ℕ, 0 < m ∧ toTail p = cyc.cyclePowNat m := fun p hp ↦ by
              obtain ⟨m, hm⟩ := hcyc.exists_eq_cyclePowNat (toTail p)
              have hmpos : 0 < m := by
                by_contra h0
                obtain rfl : m = 0 := Nat.eq_zero_of_not_pos h0
                have hlen := htoTail_pos p hp
                rw [hm, Path.cyclePowNat_zero, Path.length_nil] at hlen
                exact Nat.lt_irrefl 0 hlen
              exact ⟨m, hmpos, hm⟩
            let expOf (p : Path u v) : ℕ := if h : p ∈ T_src then (hpow p h).choose else 0
            have hexp_pos : ∀ p ∈ T_src, 0 < expOf p := fun p hp ↦ by
              simp only [expOf, hp, ↓reduceDIte]; exact (hpow p hp).choose_spec.1
            have hexp_eq : ∀ p ∈ T_src, toTail p = cyc.cyclePowNat (expOf p) := fun p hp ↦ by
              simp only [expOf, hp, ↓reduceDIte]; exact (hpow p hp).choose_spec.2
            let s : Finset ℕ := insert 0 (T_src.image expOf)
            let coeff : ℕ → K := fun m ↦
              if m = 0 then c p₀ else ∑ p ∈ T_src.filter (fun p ↦ expOf p = m), c p
            refine ⟨ghostPath p₀, vertex v, Or.inr ⟨v, cyc, s, coeff, hcyc,
              Finset.mem_insert_self 0 _, by simp [coeff, hcp₀], ?_⟩⟩
            change y * vertex v = _
            have hy_v : y * vertex v = y := by
              rw [hy_tails, add_mul, Finset.sum_mul]
              simp only [smul_mul_assoc, vertex_mul_self, realPath_mul_vertex]
            rw [hy_v, hy_tails]
            have h0_notMem : 0 ∉ T_src.image expOf := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro p hp h0; exact Nat.ne_of_gt (hexp_pos p hp) h0
            rw [Finset.sum_insert h0_notMem]
            simp only [coeff, ↓reduceIte, Path.cyclePowNat_zero, realPath_nil]
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (t := T_src.image expOf) (g := expOf)
              (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm0 : m ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hm)
            simp only [hm0, ↓reduceIte, Finset.sum_smul]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [hexp_eq q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2]
          · obtain ⟨p₁, hp₁T⟩ := hTne
            have hr₁_exit : (toTail p₁).HasExit := by
              by_contra hno
              obtain ⟨cyc, hcyc⟩ :=
                Path.exists_isNoExitCycle_of_closed_noExit (htoTail_pos p₁ hp₁T) hno
              exact hv (mem_noExitCycleVertices_iff_exists_based.mpr ⟨cyc, hcyc⟩)
            obtain ⟨a', b', z, r₁, e, r₂, f, hr₁_eq, hfe⟩ := Path.hasExit_iff.mp hr₁_exit
            let β : Path v z := r₁.cons f
            let y' : RowFiniteLeavittPathAlgebra K V := ghostPath β * y * realPath β
            have hkill : ghostPath (k := K) β * realPath (toTail p₁) * realPath β = 0 := by
              rw [hr₁_eq, realPath_comp, realPath_cons, ghostPath_cons]
              simp only [mul_assoc]
              rw [← mul_assoc (ghostPath r₁), ghostPath_mul_realPath_self,
                ← mul_assoc (vertex a'), vertex_mul_arrow, ← mul_assoc (ghost f),
                ghost_mul_arrow_of_ne (x := ⟨z, f⟩) (y := ⟨b', e⟩) hfe, zero_mul]
            have hconj : ∀ p ∈ T_src.erase p₁,
                ghostPath (k := K) β * realPath (toTail p) * realPath β = 0 ∨
                ∃ t : Path z z, 0 < t.length ∧
                  ghostPath (k := K) β * realPath (toTail p) * realPath β = realPath t := by
              intro p hp
              have hpT := Finset.mem_of_mem_erase hp
              have hpos := htoTail_pos p hpT
              rcases ghostPath_mul_realPath_trichotomy (k := K) β (toTail p) with
                  ⟨s', hs'⟩ | ⟨s', hs'⟩ | h0
              · right; refine ⟨s'.comp β, ?_, ?_⟩
                · rw [Path.length_comp]
                  have hβ : 0 < β.length := by simp [β]
                  omega
                · rw [hs', ghostPath_mul_realPath_comp, realPath_comp]
              · rw [hs', ghostPath_comp_mul_realPath]
                rcases ghostPath_mul_realPath_trichotomy (k := K) s' ((toTail p).comp s') with
                    ⟨t, ht⟩ | ⟨t, ht⟩ | h0
                · right; refine ⟨t, ?_, ?_⟩
                  · have hlen := congrArg Path.length ht
                    rw [Path.length_comp, Path.length_comp] at hlen; omega
                  · rw [ht, ghostPath_mul_realPath_comp]
                · exfalso
                  have hlen := congrArg Path.length ht
                  rw [Path.length_comp, Path.length_comp] at hlen; omega
                · exact Or.inl h0
              · exact Or.inl (by rw [h0, zero_mul])
            let surviving := (T_src.erase p₁).filter
              (fun p ↦ ∃ t : Path z z, 0 < t.length ∧
                ghostPath (k := K) β * realPath (toTail p) * realPath β = realPath t)
            let mapPath (p : Path u v) : Path z z :=
              if h : ∃ t : Path z z, 0 < t.length ∧
                ghostPath (k := K) β * realPath (toTail p) * realPath β = realPath t then
                h.choose else Path.nil
            let T_pos : Finset (Path z z) := surviving.image mapPath
            let d_pos : Path z z → K := fun t ↦
              ∑ p ∈ surviving.filter (fun p ↦ mapPath p = t), c p
            have hT_pos_len : ∀ t ∈ T_pos, 0 < t.length := by
              intro t ht
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
              have hex := (Finset.mem_filter.mp hp).2
              simp only [mapPath, hex, ↓reduceDIte]; exact hex.choose_spec.1
            have hy'_eq : y' = c p₀ • vertex z + ∑ t ∈ T_pos, d_pos t • realPath t := by
              simp only [y', hy_tails, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
                ghostPath_mul_vertex, ghostPath_mul_realPath_self, Finset.mul_sum, Finset.sum_mul]
              congr 1
              rw [← Finset.add_sum_erase T_src _ hp₁T, hkill, smul_zero, zero_add]
              have hfilt : ∑ p ∈ T_src.erase p₁,
                    c p • (ghostPath (k := K) β * realPath (toTail p) * realPath β) =
                  ∑ p ∈ surviving,
                    c p • (ghostPath (k := K) β * realPath (toTail p) * realPath β) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
                rcases hconj p hp with h0 | hex
                · rw [h0, smul_zero]
                · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hp, hex⟩))
              rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := T_pos) (g := mapPath)
                (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hqS := (Finset.mem_filter.mp hq).1
              have hqeq := (Finset.mem_filter.mp hq).2
              have hex := (Finset.mem_filter.mp hqS).2
              rw [← hqeq]; simp only [mapPath, hex, ↓reduceDIte]
              congr 1; exact hex.choose_spec.2
            have hnil_notMem : (Path.nil : Path z z) ∉ T_pos := fun h ↦
              Nat.lt_irrefl 0 (hT_pos_len Path.nil h)
            let T_all : Finset (Path z z) := insert Path.nil T_pos
            let d_all : Path z z → K := fun t ↦ if t = Path.nil then c p₀ else d_pos t
            have hy'_sum : y' = ∑ t ∈ T_all, d_all t • realPath t := by
              rw [hy'_eq, Finset.sum_insert hnil_notMem]
              simp only [d_all, ↓reduceIte, realPath_nil]
              congr 1
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have hne : t ≠ Path.nil := fun h ↦ hnil_notMem (h ▸ ht)
              simp only [hne, ↓reduceIte]
            have hy'_ne : y' ≠ 0 := hy'_eq ▸
              graded_zero_add_sum_ne_zero hcp₀ T_pos (fun t ↦ d_pos t • realPath t)
                (fun t ht ↦ Or.inr ⟨z, z, t, d_pos t, hT_pos_len t ht, rfl⟩)
            have hT_all_card : T_all.card < n := by
              have h1 : T_all.card = T_pos.card + 1 := Finset.card_insert_of_notMem hnil_notMem
              have h2 : T_pos.card ≤ surviving.card := Finset.card_image_le
              have h3 : surviving.card ≤ (T_src.erase p₁).card := Finset.card_filter_le _ _
              have h4 : (T_src.erase p₁).card < T_src.card := Finset.card_erase_lt_of_mem hp₁T
              have h5 : T_src.card ≤ (S.erase p₀).card := Finset.card_filter_le _ _
              have h6 : (S.erase p₀).card < S.card := Finset.card_erase_lt_of_mem hp₀S
              omega
            obtain ⟨a₁, b₁, hres⟩ :=
              ih T_all.card hT_all_card T_all d_all rfl (hy'_sum ▸ hy'_ne)
            rw [← hy'_sum] at hres
            refine ⟨a₁ * ghostPath β * ghostPath p₀, realPath β * b₁, ?_⟩
            have hassoc : (a₁ * ghostPath β * ghostPath p₀) * x * (realPath β * b₁) =
                a₁ * y' * b₁ := by
              simp only [y', y, mul_assoc]
            rw [hassoc]
            exact hres

/-- Unconditional Reduction Theorem for Leavitt path algebras of arbitrary quivers: for any field
`K`, any quiver `V`, and any nonzero `x : RowFiniteLeavittPathAlgebra K V`, there exist
`a, b : RowFiniteLeavittPathAlgebra K V` such that either `a * x * b = vertex v` for some `v : V`,
or `a * x * b` is a polynomial with nonzero constant term in a cycle without exits
`c : Path v v`. -/
theorem reduction_theorem_arbitrary
    {x : RowFiniteLeavittPathAlgebra K V} (hx : x ≠ 0) :
    ∃ a b : RowFiniteLeavittPathAlgebra K V,
      (∃ v : V, a * x * b = vertex v) ∨
      (∃ (v : V) (c : Path v v) (s : Finset ℕ) (coeff : ℕ → K),
        c.IsNoExitCycle ∧ 0 ∈ s ∧ coeff 0 ≠ 0 ∧
        a * x * b = ∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)) := by
  classical
  obtain ⟨d, hd⟩ := exists_mem_ghostDegSpan x
  suffices ∀ d : ℕ, ∀ x : RowFiniteLeavittPathAlgebra K V, x ≠ 0 → x ∈ ghostDegSpan K V d →
      ∃ a b : RowFiniteLeavittPathAlgebra K V,
        (∃ v : V, a * x * b = vertex v) ∨
        (∃ (v : V) (c : Path v v) (s : Finset ℕ) (coeff : ℕ → K),
          c.IsNoExitCycle ∧ 0 ∈ s ∧ coeff 0 ≠ 0 ∧
          a * x * b = ∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)) from this d x hx hd
  intro d
  induction d with
  | zero =>
    intro x hx hmem
    obtain ⟨F, hL, hR⟩ := exists_finsetVertexSum_mul_eq K V x
    have huv : ∃ u ∈ F, ∃ v ∈ F, vertex (k := K) u * x * vertex v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      have hLR : (finsetVertexSum F * x) * finsetVertexSum F = x := by rw [hL, hR]
      rw [← hLR, finsetVertexSum_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun v hv ↦ hall u hu v hv
    obtain ⟨u, _, v, _, huv_ne⟩ := huv
    have hspan_uv := vertex_mul_mul_vertex_mem_span_realPath hmem u v
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan_uv
    rw [Finsupp.sum] at hf
    obtain ⟨a, b, hres⟩ :=
      real_combo_reduction_aux f.support.card f.support f rfl (hf.symm ▸ huv_ne)
    rw [hf] at hres
    refine ⟨a * vertex u, vertex v * b, ?_⟩
    have hassoc : (a * vertex u) * x * (vertex v * b) = a * (vertex u * x * vertex v) * b := by
      simp only [mul_assoc]
    rw [hassoc]; exact hres
  | succ d ih =>
    intro x hx hmem
    obtain ⟨F, -, hR⟩ := exists_finsetVertexSum_mul_eq K V x
    have hu_ex : ∃ u ∈ F, x * vertex (k := K) u ≠ 0 := by
      by_contra hall; push Not at hall
      apply hx; rw [← hR, finsetVertexSum_def, Finset.mul_sum]
      exact Finset.sum_eq_zero fun u hu ↦ hall u hu
    obtain ⟨u, _, hu_ne⟩ := hu_ex
    by_cases hdrop : x * vertex u ∈ ghostDegSpan K V d
    · obtain ⟨a, b, hres⟩ := ih (x * vertex u) hu_ne hdrop
      refine ⟨a, vertex u * b, ?_⟩
      have hassoc : a * x * (vertex u * b) = a * (x * vertex u) * b := by simp only [mul_assoc]
      rw [hassoc]; exact hres
    · rcases sink_or_regular_or_infiniteEmitter u with hsink | hreg | hinf
      · exact False.elim (hdrop (ghostDegSpan_mono (Nat.zero_le d)
          (mul_vertex_mem_ghostDegSpan_zero_of_isSink hmem hsink)))
      · have he_ex : ∃ s : Star u, (x * vertex u) * arrow s.2 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hu_ne
          have hxu : x * vertex (k := K) u = (x * vertex u) * vertex u := by
            rw [mul_assoc, vertex_mul_self]
          rw [hxu]
          nth_rw 2 [← sum_arrow_mul_ghost hreg]
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [← mul_assoc, hall s, zero_mul]
        obtain ⟨s, hs_ne⟩ := he_ex
        have hs_mem : (x * vertex u) * arrow s.2 ∈ ghostDegSpan K V d :=
          mul_arrow_mem_ghostDegSpan (mul_vertex_mem_ghostDegSpan hmem u) s.2
        obtain ⟨a, b, hres⟩ := ih ((x * vertex u) * arrow s.2) hs_ne hs_mem
        refine ⟨a, vertex u * arrow s.2 * b, ?_⟩
        have hassoc : a * x * (vertex u * arrow s.2 * b) =
            a * (x * vertex u * arrow s.2) * b := by simp only [mul_assoc]
        rw [hassoc]; exact hres
      · obtain ⟨y₀, G, g, hy₀_mem, hy₀_v, hg, hy_eq⟩ := exists_ghost_first_arrow_decomp hmem u
        obtain ⟨e, heG⟩ := @Infinite.exists_notMem_finset (Star u) (isInfiniteEmitter_iff.mp hinf) G
        have hy_mul_e : (x * vertex u) * arrow e.2 = y₀ * arrow e.2 := by
          rw [hy_eq, add_mul, Finset.sum_mul]
          have hkill_sum : ∑ s ∈ G, (g s * ghost s.2) * arrow e.2 = 0 :=
            Finset.sum_eq_zero fun s hs ↦ by
              have hne : s ≠ e := fun hse ↦ heG (hse ▸ hs)
              rw [mul_assoc, ghost_mul_arrow_of_ne hne, mul_zero]
          rw [hkill_sum, add_zero]
        by_cases hy₀e : y₀ * arrow e.2 = 0
        · have hy₀_zero : y₀ = 0 :=
            eq_zero_of_mem_ghostDegSpan_zero_of_mul_arrow_eq_zero hy₀_mem hy₀_v e.2 hy₀e
          rw [hy₀_zero, zero_add] at hy_eq
          have hf_ex : ∃ f ∈ G, g f * ghost f.2 ≠ 0 := by
            by_contra hall; push Not at hall
            exact hu_ne (hy_eq.trans (Finset.sum_eq_zero fun f hf ↦ hall f hf))
          obtain ⟨f, hfG, hgf_ghost_ne⟩ := hf_ex
          have hgf_ne : g f ≠ 0 := fun h0 ↦ hgf_ghost_ne (by rw [h0, zero_mul])
          have hy_mul_f : (x * vertex u) * arrow f.2 = g f := by
            rw [hy_eq, Finset.sum_mul, ← Finset.add_sum_erase G _ hfG, mul_assoc,
              ghost_mul_arrow_self, (hg f hfG).2]
            have hrest : ∑ s ∈ G.erase f, (g s * ghost s.2) * arrow f.2 = 0 :=
              Finset.sum_eq_zero fun s hs ↦ by
                rw [mul_assoc, ghost_mul_arrow_of_ne (Finset.ne_of_mem_erase hs), mul_zero]
            rw [hrest, add_zero]
          obtain ⟨a, b, hres⟩ :=
            ih ((x * vertex u) * arrow f.2) (hy_mul_f.symm ▸ hgf_ne)
              (hy_mul_f.symm ▸ (hg f hfG).1)
          refine ⟨a, vertex u * arrow f.2 * b, ?_⟩
          have hassoc : a * x * (vertex u * arrow f.2 * b) =
              a * (x * vertex u * arrow f.2) * b := by simp only [mul_assoc]
          rw [hassoc]; exact hres
        · have he_mem : (x * vertex u) * arrow e.2 ∈ ghostDegSpan K V d :=
            mul_arrow_mem_ghostDegSpan (mul_vertex_mem_ghostDegSpan hmem u) e.2
          obtain ⟨a, b, hres⟩ := ih ((x * vertex u) * arrow e.2) (hy_mul_e.symm ▸ hy₀e) he_mem
          refine ⟨a, vertex u * arrow e.2 * b, ?_⟩
          have hassoc : a * x * (vertex u * arrow e.2 * b) =
              a * (x * vertex u * arrow e.2) * b := by simp only [mul_assoc]
          rw [hassoc]; exact hres

end ReductionTheorem

/-! ### 3. Injectivity criteria for non-unital algebra homomorphisms -/

section Injectivity

/-- Any non-unital `K`-algebra homomorphism `φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] A` over a
field `K` and arbitrary quiver `V` that vanishes neither on any vertex idempotent `vertex u` nor on
any polynomial with nonzero constant term in a cycle without exits is injective. -/
theorem injective_of_vertex_and_noExitCycle_ne_zero
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]
    {A : Type w'} [NonUnitalRing A] [Module K A]
    {φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] A}
    (hvertex : ∀ u : V, φ (vertex u) ≠ 0)
    (hcycle : ∀ (v : V) (c : Path v v) (s : Finset ℕ) (coeff : ℕ → K),
      c.IsNoExitCycle → 0 ∈ s → coeff 0 ≠ 0 →
      φ (∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)) ≠ 0) :
    Function.Injective φ := by
  intro x₁ x₂ hφ
  by_contra hne
  have hx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hφ_sub : φ (x₁ - x₂) = 0 := by
    have hadd : φ (x₁ - x₂) + φ x₂ = 0 + φ x₂ := by
      rw [← map_add, sub_add_cancel, zero_add, hφ]
    exact add_right_cancel hadd
  obtain ⟨a, b, hred⟩ := reduction_theorem_arbitrary hx
  have hφ_axb : φ (a * (x₁ - x₂) * b) = 0 := by
    rw [map_mul, map_mul, hφ_sub, mul_zero, zero_mul]
  rcases hred with ⟨v, hv⟩ | ⟨v, c, s, coeff, hc, h0s, hc0, hsum⟩
  · exact hvertex v (hv ▸ hφ_axb)
  · exact hcycle v c s coeff hc h0s hc0 (hsum ▸ hφ_axb)

/-- Uniqueness criterion under Condition (L): over an arbitrary quiver `V` in which every directed
cycle has an exit, any non-unital `K`-algebra homomorphism
`φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] A` over a field `K` satisfying `φ (vertex u) ≠ 0` for
all `u : V` is injective. -/
theorem injective_of_everyCycleHasExit
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]
    {A : Type w'} [NonUnitalRing A] [Module K A]
    (hexit : EveryCycleHasExit V)
    {φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] A}
    (hvertex : ∀ u : V, φ (vertex u) ≠ 0) :
    Function.Injective φ :=
  injective_of_vertex_and_noExitCycle_ne_zero hvertex fun v c _ _ hc _ _ ↦
    False.elim (hc.not_hasExit (everyCycleHasExit_iff.mp hexit v c hc.isCycle))

end Injectivity

/-! ### 4. Concrete infinite-emitter reduction witnesses on `InfiniteEmitterTwoQuiver` -/

section InfiniteEmitterWitnesses

/-- `InfiniteEmitterTwoQuiver` is not row-finite because vertex `false` is an infinite emitter. -/
theorem not_isRowFinite_infiniteEmitterTwoQuiver : ¬ IsRowFinite InfiniteEmitterTwoQuiver := by
  intro hrow
  let u : InfiniteEmitterTwoQuiver := false
  have _ : Finite (Star u) := isRowFinite_iff.mp hrow u
  have _ : Infinite (Star u) :=
    isInfiniteEmitter_iff.mp isInfiniteEmitter_infiniteEmitterTwoQuiver_false
  exact not_finite (Star u)

/-- `InfiniteEmitterTwoQuiver` satisfies Condition (L) vacuously because every directed path of
positive length starts at `false` and terminates at the sink `true`. -/
theorem everyCycleHasExit_infiniteEmitterTwoQuiver :
    EveryCycleHasExit InfiniteEmitterTwoQuiver := by
  rw [everyCycleHasExit_iff]
  intro v c hc
  exfalso
  obtain ⟨z, e, q, _⟩ := Path.exists_toPath_comp_of_length_pos hc.1
  change Bool at v z
  cases v <;> cases z
  · exact PEmpty.elim e
  · exact Bool.noConfusion (isSink_infiniteEmitterTwoQuiver_true.eq_of_path q)
  · exact PEmpty.elim e
  · exact PEmpty.elim e

/-- Explicit infinite-emitter reduction identity in
`RowFiniteLeavittPathAlgebra k InfiniteEmitterTwoQuiver`: right multiplication of the projection
defect `vertex false - arrow 0 * ghost 0` by `arrow 1` yields `arrow 1`, and subsequent left
multiplication by `ghost 1` yields the sink idempotent `vertex true`. -/
theorem infiniteEmitterTwoQuiver_defect_reduction {k : Type w} [CommRing k] :
    let u : InfiniteEmitterTwoQuiver := false
    let w : InfiniteEmitterTwoQuiver := true
    let e₀ : u ⟶ w := (0 : ℕ)
    let e₁ : u ⟶ w := (1 : ℕ)
    (vertex (k := k) u - arrow e₀ * ghost e₀) * arrow e₁ = arrow e₁ ∧
    ghost (k := k) e₁ * (vertex u - arrow e₀ * ghost e₀) * arrow e₁ = vertex w := by
  intro u w e₀ e₁
  have hne : (⟨w, e₀⟩ : Star u) ≠ ⟨w, e₁⟩ := by
    intro h
    have h01 : (0 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj h).2
    exact Nat.zero_ne_one h01
  have hright : (vertex (k := k) u - arrow e₀ * ghost e₀) * arrow e₁ = arrow e₁ := by
    rw [sub_mul, vertex_mul_arrow, mul_assoc, ghost_mul_arrow_of_ne hne, mul_zero, sub_zero]
  refine ⟨hright, ?_⟩
  rw [mul_assoc, hright, ghost_mul_arrow_self]

/-- At the infinite emitter `false : InfiniteEmitterTwoQuiver`, the projection defect
`vertex false - arrow 0 * ghost 0` is nonzero over any nontrivial commutative ring `k`. -/
theorem infiniteEmitterTwoQuiver_defect_ne_zero {k : Type w} [CommRing k] [Nontrivial k] :
    let u : InfiniteEmitterTwoQuiver := false
    let w : InfiniteEmitterTwoQuiver := true
    let e₀ : u ⟶ w := (0 : ℕ)
    vertex (k := k) u - arrow e₀ * ghost e₀ ≠ 0 := by
  intro u w e₀ hzero
  have hred := (infiniteEmitterTwoQuiver_defect_reduction (k := k)).2
  rw [hzero, mul_zero, zero_mul] at hred
  exact vertex_ne_zero (k := k) w hred.symm

/-- Every nonzero element of `RowFiniteLeavittPathAlgebra K InfiniteEmitterTwoQuiver` over a field
`K` reduces by two-sided multiplication to a vertex idempotent `vertex v`. -/
theorem exists_vertex_reduction_infiniteEmitterTwo {K : Type w} [Field K]
    {x : RowFiniteLeavittPathAlgebra K InfiniteEmitterTwoQuiver} (hx : x ≠ 0) :
    ∃ (a b : RowFiniteLeavittPathAlgebra K InfiniteEmitterTwoQuiver)
      (v : InfiniteEmitterTwoQuiver), a * x * b = vertex v := by
  rcases reduction_theorem_arbitrary hx with ⟨a, b, ⟨v, hv⟩ | ⟨v, c, _, _, hc, _, _, _⟩⟩
  · exact ⟨a, b, v, hv⟩
  · exact False.elim (hc.not_hasExit
      (everyCycleHasExit_iff.mp everyCycleHasExit_infiniteEmitterTwoQuiver v c hc.isCycle))

end InfiniteEmitterWitnesses

end RowFiniteLeavittPathAlgebra

end Quiver
