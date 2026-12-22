module

public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteProjection
public import PaperLib.Dynamics.IteratedFunctionSystem.Infinite
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
import PaperLib.Topology.FixedPoint.Ostrowski
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Orbital Infinite Iterated Function Systems and Mixed Orbital Attractors

This module develops orbital infinite iterated function systems (IIFS) and mixed orbital IIFS on
pseudometric and complete metric spaces, extending `InfiniteProjection`, `Infinite`, and
`LipschitzSeminorm`:

1. **Equi-uniform continuity and orbital IIFS**: bounded families equicontinuous on bounded sets,
   orbital contractions on point orbits, closure upgrade of Lipschitz bounds, word-map contraction
   along closed point orbits, and the Mihail--Savu orbit boundedness theorem.
2. **Mixed orbital IIFS and the sandwich IFS**: disjoint-sum systems `I ⊕ J` with globally
   contractive left branches and orbitally contractive nonexpansive right branches, optimal
   Lipschitz-seminorm characterizations, left/right decompositions, and bounded hyperbolicity of
   the sandwich system `Dynamics.mixedSandwichMap`.
3. **Uniform orbit radius and Weakly Picard convergence**: pointwise and uniform orbit radii,
   pigeonhole word splitting, quadratic-step Cauchy bounds for closed-bounded Hutchinson iterates,
   uniform convergence to pointwise attractors on bounded sets, set-attractor fixed points, and
   concrete infinite-index non-hyperbolic witnesses on $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `Dynamics.IsEquiUniformlyContinuousOnBounded`, `Dynamics.IsOrbitalIIFSWith`,
  `Dynamics.IsOrbitalIIFS`, `Dynamics.lipschitzOnWith_closure_ifsPointOrbit`,
  `Dynamics.wordMap_lipschitzOnWith_closure_ifsPointOrbit`,
  `Dynamics.isBounded_ifsOrbit_of_isOrbitalIIFSWith`,
  `Dynamics.isBounded_ifsPointOrbit_of_isOrbitalIIFSWith`: equi-uniformly continuous bounded
  families, orbital IIFS, and orbit boundedness.
- `Dynamics.IsMixedIIFSWith`, `Dynamics.IsMixedIIFS`,
  `Dynamics.isMixedIIFSWith_iff_lipschitzSeminorm`, `Dynamics.isBoundedIFS_left`,
  `Dynamics.isHyperbolicIFSWith_left`, `Dynamics.isOrbitalIIFSWith_right`,
  `Dynamics.mixedSandwichMap`, `Dynamics.isHyperbolicIFSWith_mixedSandwichMap`,
  `Dynamics.isBoundedIFS_mixedSandwichMap`, `Dynamics.isBounded_ifsPointOrbit_mixedSandwichMap`:
  mixed orbital IIFS, Lipschitz-seminorm equivalence, and sandwich reduction.
- `Dynamics.mixedPointRadius`, `Dynamics.mixedSetRadius`,
  `Dynamics.bddAbove_mixedPointRadius_image`, `Dynamics.mixedPointRadius_le_mixedSetRadius`,
  `Dynamics.wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl`,
  `Dynamics.dist_wordMap_cons_le_two_mul_mixedPointRadius`,
  `Dynamics.dist_wordMap_cons_le_mixedPointRadius_of_inr`,
  `Dynamics.dist_iterate_singleton_succ_le`, `Dynamics.mixedPointAttractor`,
  `Dynamics.tendstoUniformlyOn_iterate_singleton_mixedPointAttractor`, `Dynamics.mixedAttractor`,
  `Dynamics.mixedAttractor_eq_closure_iUnion`,
  `Dynamics.tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor`,
  `Dynamics.closedBoundedHutchinsonOp_mixedAttractor`: uniform orbit radii, Weakly Picard
  convergence, and concrete non-hyperbolic witnesses on $\mathbb{R} \times \mathbb{R}$.

## Source correspondence

- `sec:mixed-infinite-ifs`: module overview.
- `def:equi-uniform-orbital-iifs`: `Dynamics.IsEquiUniformlyContinuousOnBounded`,
  `Dynamics.IsOrbitalIIFSWith`, `Dynamics.IsOrbitalIIFS`.
- `lem:orbital-iifs-closure-word`: `Dynamics.lipschitzOnWith_closure_ifsPointOrbit`,
  `Dynamics.wordMap_lipschitzOnWith_closure_ifsPointOrbit`.
- `lem:orbital-iifs-bounded-orbit`: `Dynamics.isBounded_ifsOrbit_of_isOrbitalIIFSWith`,
  `Dynamics.isBounded_ifsPointOrbit_of_isOrbitalIIFSWith`.
- `def:mixed-iifs`: `Dynamics.IsMixedIIFSWith`, `Dynamics.IsMixedIIFS`,
  `Dynamics.isMixedIIFSWith_iff_lipschitzSeminorm`.
- `prop:mixed-iifs-decomposition`: `Dynamics.isBoundedIFS_left`,
  `Dynamics.isHyperbolicIFSWith_left`, `Dynamics.isOrbitalIIFSWith_right`.
- `lem:mixed-sandwich-hyperbolic`: `Dynamics.mixedSandwichMap`,
  `Dynamics.isHyperbolicIFSWith_mixedSandwichMap`, `Dynamics.isBoundedIFS_mixedSandwichMap`,
  `Dynamics.isBounded_ifsPointOrbit_mixedSandwichMap`.
- `def:mixed-orbit-radius`: `Dynamics.mixedPointRadius`, `Dynamics.mixedSetRadius`,
  `Dynamics.bddAbove_mixedPointRadius_image`, `Dynamics.mixedPointRadius_le_mixedSetRadius`.
- `lem:mixed-word-step-pigeonhole`:
  `Dynamics.wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl`,
  `Dynamics.dist_wordMap_cons_le_two_mul_mixedPointRadius`,
  `Dynamics.dist_wordMap_cons_le_mixedPointRadius_of_inr`,
  `Dynamics.exists_word_eq_append_map_inr_of_countP_left_lt`,
  `Dynamics.dist_iterate_singleton_succ_le`.
- `thm:mixed-iifs-uniform-pointwise`: `Dynamics.mixedPointAttractor`,
  `Dynamics.tendstoUniformlyOn_iterate_singleton_mixedPointAttractor`,
  `Dynamics.tendsto_iSup_dist_iterate_singleton_mixedPointAttractor`.
- `thm:mixed-iifs-weakly-picard`: `Dynamics.mixedAttractor`,
  `Dynamics.mixedAttractor_eq_closure_iUnion`,
  `Dynamics.tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor`,
  `Dynamics.closedBoundedHutchinsonOp_mixedAttractor`.
- `ex:mixed-iifs-witness`: `Dynamics.mixedShiftSplitIFS`,
  `Dynamics.isMixedIIFSWith_mixedShiftSplitIFS`, `Dynamics.not_isHyperbolicIFS_mixedShiftSplitIFS`,
  `Dynamics.mixedPointAttractor_mixedShiftSplitIFS_ne`.

## References

* Bogdan-Cristian Anghelina, Radu Miculescu, Alexandru Mihail, *The canonical projection
  associated with a mixed possibly infinite iterated function system*, arXiv:2505.10688 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section OrbitalIIFS

open Set Filter Metric
open scoped NNReal Topology

variable {Θ X : Type*} [PseudoMetricSpace X]

/-- A map family `f : Θ → X → X` on a pseudometric space is *equi-uniformly continuous on
bounded sets* if on every bounded set `B ⊆ X` and for every `ε > 0`, a single `δ > 0` works
simultaneously for all branches `f θ` and all `x, y ∈ B`. -/
def IsEquiUniformlyContinuousOnBounded (f : Θ → X → X) : Prop :=
  ∀ B : Set X, Bornology.IsBounded B →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ θ : Θ, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ → dist (f θ x) (f θ y) < ε

lemma isEquiUniformlyContinuousOnBounded_def (f : Θ → X → X) :
    IsEquiUniformlyContinuousOnBounded f =
      (∀ B : Set X, Bornology.IsBounded B →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ θ : Θ, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ → dist (f θ x) (f θ y) < ε) := rfl

@[simp, grind =]
lemma isEquiUniformlyContinuousOnBounded_iff {f : Θ → X → X} :
    IsEquiUniformlyContinuousOnBounded f ↔
      ∀ B : Set X, Bornology.IsBounded B →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ θ : Θ, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ → dist (f θ x) (f θ y) < ε := Iff.rfl

/-- Every branch of an equi-uniformly continuous family on bounded sets is uniformly continuous on
each bounded subset `B ⊆ X`. -/
theorem IsEquiUniformlyContinuousOnBounded.uniformContinuousOn {f : Θ → X → X}
    (hf : IsEquiUniformlyContinuousOnBounded f) {B : Set X} (hB : Bornology.IsBounded B)
    (θ : Θ) : UniformContinuousOn (f θ) B := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε; obtain ⟨δ, hδ, h⟩ := hf B hB ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ h θ x hx y hy hxy⟩

/-- Every branch of an equi-uniformly continuous family on bounded sets is continuous on `X`. -/
theorem IsEquiUniformlyContinuousOnBounded.continuous {f : Θ → X → X}
    (hf : IsEquiUniformlyContinuousOnBounded f) (θ : Θ) : Continuous (f θ) := by
  rw [Metric.continuous_iff]
  intro x ε hε; obtain ⟨δ, hδ, h⟩ := hf (closedBall x 1) isBounded_closedBall ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun y hy ↦ ?_⟩
  exact h θ y (by rw [mem_closedBall]; exact (hy.trans_le (min_le_left _ _)).le) x
    (mem_closedBall_self zero_le_one) (hy.trans_le (min_le_right _ _))

/-- A family of maps sharing a global Lipschitz constant `K : ℝ≥0` is equi-uniformly continuous
on bounded sets. -/
theorem isEquiUniformlyContinuousOnBounded_of_lipschitzWith {K : ℝ≥0} {f : Θ → X → X}
    (hf : ∀ θ : Θ, LipschitzWith K (f θ)) : IsEquiUniformlyContinuousOnBounded f := by
  intro B _ ε hε
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine ⟨ε / ((K : ℝ) + 1), div_pos hε hK1, fun θ x _ y _ hxy ↦ ?_⟩
  calc dist (f θ x) (f θ y)
      ≤ (K : ℝ) * dist x y := (hf θ).dist_le_mul x y
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hxy.le K.coe_nonneg
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by gcongr; exact lt_add_one (K : ℝ)
    _ = ε := mul_div_cancel₀ ε hK1.ne'

/-- A family `f : Θ → X → X` is an *orbital infinite iterated function system with contraction
factor `r`* (`r < 1`) if it is a bounded IFS, is equi-uniformly continuous on bounded sets, and
every branch `f θ` is `r`-Lipschitz on every point orbit `ifsPointOrbit f x`. -/
def IsOrbitalIIFSWith (r : ℝ≥0) (f : Θ → X → X) : Prop :=
  IsBoundedIFS f ∧ IsEquiUniformlyContinuousOnBounded f ∧ r < 1 ∧
    ∀ x : X, ∀ θ : Θ, LipschitzOnWith r (f θ) (ifsPointOrbit f x)

lemma isOrbitalIIFSWith_def (r : ℝ≥0) (f : Θ → X → X) :
    IsOrbitalIIFSWith r f = (IsBoundedIFS f ∧ IsEquiUniformlyContinuousOnBounded f ∧ r < 1 ∧
      ∀ x : X, ∀ θ : Θ, LipschitzOnWith r (f θ) (ifsPointOrbit f x)) := rfl
@[simp, grind =] lemma isOrbitalIIFSWith_iff {r : ℝ≥0} {f : Θ → X → X} :
    IsOrbitalIIFSWith r f ↔ IsBoundedIFS f ∧ IsEquiUniformlyContinuousOnBounded f ∧ r < 1 ∧
      ∀ x : X, ∀ θ : Θ, LipschitzOnWith r (f θ) (ifsPointOrbit f x) := Iff.rfl

section
variable {r : ℝ≥0} {f : Θ → X → X}
lemma IsOrbitalIIFSWith.isBoundedIFS (hf : IsOrbitalIIFSWith r f) : IsBoundedIFS f := hf.1
lemma IsOrbitalIIFSWith.isEquiUniformlyContinuousOnBounded (hf : IsOrbitalIIFSWith r f) :
    IsEquiUniformlyContinuousOnBounded f := hf.2.1
lemma IsOrbitalIIFSWith.lt_one (hf : IsOrbitalIIFSWith r f) : r < 1 := hf.2.2.1
lemma IsOrbitalIIFSWith.lipschitzOnWith (hf : IsOrbitalIIFSWith r f) (x : X) (θ : Θ) :
    LipschitzOnWith r (f θ) (ifsPointOrbit f x) := hf.2.2.2 x θ
lemma IsOrbitalIIFSWith.continuous (hf : IsOrbitalIIFSWith r f) (θ : Θ) : Continuous (f θ) :=
  hf.1.continuous θ
end

/-- Factor-independent orbital IIFS predicate: `f` satisfies `Dynamics.IsOrbitalIIFSWith r f`
for some `r < 1`. -/
def IsOrbitalIIFS (f : Θ → X → X) : Prop := ∃ r : ℝ≥0, IsOrbitalIIFSWith r f
lemma isOrbitalIIFS_def (f : Θ → X → X) : IsOrbitalIIFS f = ∃ r : ℝ≥0, IsOrbitalIIFSWith r f := rfl
@[simp, grind =] lemma isOrbitalIIFS_iff {f : Θ → X → X} :
    IsOrbitalIIFS f ↔ ∃ r : ℝ≥0, IsOrbitalIIFSWith r f := Iff.rfl
lemma IsOrbitalIIFSWith.isOrbitalIIFS {r : ℝ≥0} {f : Θ → X → X}
    (hf : IsOrbitalIIFSWith r f) : IsOrbitalIIFS f := ⟨r, hf⟩

/-- Every bounded hyperbolic IIFS is an orbital IIFS with the same contraction factor. -/
theorem IsHyperbolicIFSWith.isOrbitalIIFSWith {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : IsHyperbolicIFSWith r ψ) : IsOrbitalIIFSWith r ψ :=
  ⟨hψ, isEquiUniformlyContinuousOnBounded_of_lipschitzWith hr.lipschitzWith, hr.lt_one,
    fun _ θ ↦ (hr.lipschitzWith θ).lipschitzOnWith⟩

/-- Passing a `LipschitzOnWith` bound from a subset `s` to `closure s` for any continuous map
on a pseudometric space. -/
theorem lipschitzOnWith_closure_of_continuous {g : X → X} {K : ℝ≥0} {s : Set X}
    (hg : Continuous g) (hLip : LipschitzOnWith K g s) : LipschitzOnWith K g (closure s) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hcl : IsClosed {p : X × X | dist (g p.1) (g p.2) ≤ (K : ℝ) * dist p.1 p.2} :=
    isClosed_le ((hg.comp continuous_fst).dist (hg.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  have hcl_sub : closure s ×ˢ closure s ⊆
      {p : X × X | dist (g p.1) (g p.2) ≤ (K : ℝ) * dist p.1 p.2} := by
    rw [← closure_prod_eq]
    exact closure_minimal (fun p hp ↦ hLip.dist_le_mul p.1 hp.1 p.2 hp.2) hcl
  exact fun x hx y hy ↦ hcl_sub (mk_mem_prod hx hy)

/-- Continuity of `f θ` upgrades `LipschitzOnWith r (f θ) (ifsPointOrbit f x)` to the closure
`closure (ifsPointOrbit f x)`. -/
theorem lipschitzOnWith_closure_ifsPointOrbit {r : ℝ≥0} {f : Θ → X → X} {x : X} {θ : Θ}
    (hfθ : Continuous (f θ)) (horb : LipschitzOnWith r (f θ) (ifsPointOrbit f x)) :
    LipschitzOnWith r (f θ) (closure (ifsPointOrbit f x)) :=
  lipschitzOnWith_closure_of_continuous hfθ horb

lemma IsOrbitalIIFSWith.lipschitzOnWith_closure_ifsPointOrbit {r : ℝ≥0} {f : Θ → X → X}
    (hf : IsOrbitalIIFSWith r f) (x : X) (θ : Θ) :
    LipschitzOnWith r (f θ) (closure (ifsPointOrbit f x)) :=
  Dynamics.lipschitzOnWith_closure_ifsPointOrbit (hf.continuous θ) (hf.lipschitzOnWith x θ)

/-- Every finite word composition maps `closure (ifsPointOrbit f x)` into itself when every
branch is continuous. -/
theorem wordMap_mapsTo_closure_ifsPointOrbit {f : Θ → X → X}
    (hcont : ∀ θ : Θ, Continuous (f θ)) (x : X) (w : Word Θ) :
    MapsTo (wordMap f w) (closure (ifsPointOrbit f x)) (closure (ifsPointOrbit f x)) := by
  induction w with
  | nil => exact fun _ hy ↦ hy
  | cons θ u ih =>
    intro y hy; rw [wordMap_cons, Function.comp_apply]
    exact image_closure_ifsPointOrbit_subset (hcont θ) x ⟨wordMap f u y, ih hy, rfl⟩

/-- Every finite word map `wordMap f w` is `(r ^ w.length)`-Lipschitz on
`closure (ifsPointOrbit f x)` whenever each `f θ` is continuous and `r`-Lipschitz on
`ifsPointOrbit f x`. -/
theorem wordMap_lipschitzOnWith_closure_ifsPointOrbit {r : ℝ≥0} {f : Θ → X → X}
    (hcont : ∀ θ : Θ, Continuous (f θ)) {x : X}
    (horb : ∀ θ : Θ, LipschitzOnWith r (f θ) (ifsPointOrbit f x)) (w : Word Θ) :
    LipschitzOnWith (r ^ w.length) (wordMap f w) (closure (ifsPointOrbit f x)) := by
  induction w with
  | nil =>
    simpa [wordMap_nil] using LipschitzWith.id.lipschitzOnWith (s := closure (ifsPointOrbit f x))
  | cons θ u ih =>
    rw [List.length_cons, pow_succ', wordMap_cons]
    exact (lipschitzOnWith_closure_ifsPointOrbit (hcont θ) (horb θ)).comp ih
      (wordMap_mapsTo_closure_ifsPointOrbit hcont x u)

lemma IsOrbitalIIFSWith.wordMap_lipschitzOnWith_closure_ifsPointOrbit {r : ℝ≥0}
    {f : Θ → X → X} (hf : IsOrbitalIIFSWith r f) (x : X) (w : Word Θ) :
    LipschitzOnWith (r ^ w.length) (wordMap f w) (closure (ifsPointOrbit f x)) :=
  Dynamics.wordMap_lipschitzOnWith_closure_ifsPointOrbit hf.continuous (hf.lipschitzOnWith x) w

/-- Orbit boundedness for orbital contractions: for any bounded IFS `ψ` with `r < 1` such that
every `ψ θ` is `r`-Lipschitz on every point orbit `ifsPointOrbit ψ x`, the IFS orbit
`ifsOrbit ψ B` of any bounded set `B ⊆ X` is bounded in `X`. -/
theorem isBounded_ifsOrbit_of_isOrbitalIIFSWith {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : r < 1)
    (horb : ∀ x : X, ∀ θ : Θ, LipschitzOnWith r (ψ θ) (ifsPointOrbit ψ x))
    {B : Set X} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (ifsOrbit ψ B) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have h0 : ifsOrbit ψ (∅ : Set X) = ∅ := by ext y; simp [ifsOrbit_def]
    rw [h0]; exact Bornology.isBounded_empty
  have hUB := hB.union (hψ.isBounded_iUnion_image hB)
  set M : ℝ := Metric.diam (B ∪ ⋃ θ : Θ, ψ θ '' B)
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr
  have h1r : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
  have hstep : ∀ x ∈ B, ∀ w : Word Θ,
      dist x (wordMap ψ w x) ≤ ∑ k ∈ Finset.range w.length, (r : ℝ) ^ k * M := by
    intro x hx w
    induction w with
    | nil => simp
    | cons θ u ih =>
      rw [List.length_cons, Finset.sum_range_succ', pow_zero, one_mul, wordMap_cons,
        Function.comp_apply]
      have hdx := Metric.dist_le_diam_of_mem hUB (subset_union_left hx)
        (subset_union_right (mem_iUnion.mpr ⟨θ, x, hx, rfl⟩))
      have hdorb := (horb x θ).dist_le_mul x (wordMap_mem_ifsPointOrbit ψ x [])
        (wordMap ψ u x) (wordMap_mem_ifsPointOrbit ψ x u)
      have hmul : (r : ℝ) * dist x (wordMap ψ u x) ≤
          ∑ k ∈ Finset.range u.length, (r : ℝ) ^ (k + 1) * M := by
        calc (r : ℝ) * dist x (wordMap ψ u x)
            ≤ (r : ℝ) * ∑ k ∈ Finset.range u.length, (r : ℝ) ^ k * M :=
              mul_le_mul_of_nonneg_left ih r.coe_nonneg
          _ = ∑ k ∈ Finset.range u.length, (r : ℝ) ^ (k + 1) * M := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', mul_assoc]
      calc dist x (ψ θ (wordMap ψ u x))
          ≤ dist x (ψ θ x) + dist (ψ θ x) (ψ θ (wordMap ψ u x)) := dist_triangle _ _ _
        _ ≤ M + (r : ℝ) * dist x (wordMap ψ u x) := add_le_add hdx hdorb
        _ ≤ (∑ k ∈ Finset.range u.length, (r : ℝ) ^ (k + 1) * M) + M := by linarith
  have hbound : ∀ x ∈ B, ∀ w : Word Θ, dist x (wordMap ψ w x) ≤ M / (1 - (r : ℝ)) := by
    intro x hx w; refine (hstep x hx w).trans ?_; rw [← Finset.sum_mul]
    have hgeom : ∑ k ∈ Finset.range w.length, (r : ℝ) ^ k ≤ 1 / (1 - (r : ℝ)) := by
      rw [geom_sum_eq hr1.ne, show ((r : ℝ) ^ w.length - 1) / ((r : ℝ) - 1) =
        (1 - (r : ℝ) ^ w.length) / (1 - (r : ℝ)) by
          field_simp [sub_ne_zero.mpr hr1.ne, h1r.ne']; ring]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg r.coe_nonneg _)) h1r.le
    calc (∑ k ∈ Finset.range w.length, (r : ℝ) ^ k) * M
        ≤ (1 / (1 - (r : ℝ))) * M := mul_le_mul_of_nonneg_right hgeom Metric.diam_nonneg
      _ = M / (1 - (r : ℝ)) := one_div_mul_eq_div _ _
  refine (isBounded_closedBall (x := x₀) (r := M / (1 - (r : ℝ)) + Metric.diam B)).subset ?_
  intro y hy; rcases mem_ifsOrbit_iff.mp hy with ⟨n, hyn⟩
  refine closure_minimal (iUnion₂_subset fun w _ ↦ ?_) isClosed_closedBall hyn
  rintro _ ⟨x, hx, rfl⟩; rw [mem_closedBall]
  calc dist (wordMap ψ w x) x₀
      ≤ dist x (wordMap ψ w x) + dist x x₀ := by rw [dist_comm x]; exact dist_triangle _ x _
    _ ≤ M / (1 - (r : ℝ)) + Metric.diam B :=
        add_le_add (hbound x hx w) (Metric.dist_le_diam_of_mem hB hx hx₀)

theorem IsOrbitalIIFSWith.isBounded_ifsOrbit {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsOrbitalIIFSWith r ψ) {B : Set X} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (ifsOrbit ψ B) :=
  isBounded_ifsOrbit_of_isOrbitalIIFSWith hψ.isBoundedIFS hψ.lt_one hψ.lipschitzOnWith hB
theorem isBounded_ifsPointOrbit_of_isOrbitalIIFSWith {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsBoundedIFS ψ) (hr : r < 1)
    (horb : ∀ x : X, ∀ θ : Θ, LipschitzOnWith r (ψ θ) (ifsPointOrbit ψ x)) (x : X) :
    Bornology.IsBounded (ifsPointOrbit ψ x) := by
  rw [ifsPointOrbit_eq]
  exact isBounded_ifsOrbit_of_isOrbitalIIFSWith hψ hr horb Bornology.isBounded_singleton
theorem IsOrbitalIIFSWith.isBounded_ifsPointOrbit {r : ℝ≥0} {ψ : Θ → X → X}
    (hψ : IsOrbitalIIFSWith r ψ) (x : X) : Bornology.IsBounded (ifsPointOrbit ψ x) :=
  isBounded_ifsPointOrbit_of_isOrbitalIIFSWith hψ.isBoundedIFS hψ.lt_one hψ.lipschitzOnWith x
theorem IsOrbitalIIFS.isBounded_ifsOrbit {ψ : Θ → X → X} (hψ : IsOrbitalIIFS ψ)
    {B : Set X} (hB : Bornology.IsBounded B) : Bornology.IsBounded (ifsOrbit ψ B) :=
  hψ.choose_spec.isBounded_ifsOrbit hB
theorem IsOrbitalIIFS.isBounded_ifsPointOrbit {ψ : Θ → X → X} (hψ : IsOrbitalIIFS ψ)
    (x : X) : Bornology.IsBounded (ifsPointOrbit ψ x) :=
  hψ.choose_spec.isBounded_ifsPointOrbit x

end OrbitalIIFS

section MixedWordsAndSandwich

variable {I J X : Type*}

@[simp] lemma wordMap_map_inr (f : I ⊕ J → X → X) (ω : Word J) :
    wordMap f (ω.map Sum.inr) = wordMap (f ∘ Sum.inr) ω := by
  induction ω with | nil => rfl | cons _ _ ih => simp [ih]

@[simp] lemma wordMap_map_inl (f : I ⊕ J → X → X) (w : Word I) :
    wordMap f (w.map Sum.inl) = wordMap (f ∘ Sum.inl) w := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

/-- The sandwich IFS associated with a mixed system `f : I ⊕ J → X → X`, indexed by
`Word J × I × Word J`, mapping `(ω, i, θ)` to the composition
`wordMap f (ω.map .inr ++ [.inl i] ++ θ.map .inr)`. -/
def mixedSandwichMap (f : I ⊕ J → X → X) : Word J × I × Word J → X → X
  | (ω, i, θ) => wordMap f (ω.map Sum.inr ++ [.inl i] ++ θ.map Sum.inr)

lemma mixedSandwichMap_def (f : I ⊕ J → X → X) :
    mixedSandwichMap f = fun p ↦ wordMap f (p.1.map Sum.inr ++ [.inl p.2.1] ++ p.2.2.map Sum.inr) :=
  rfl

@[simp, grind =]
lemma mixedSandwichMap_apply (f : I ⊕ J → X → X) (ω : Word J) (i : I) (θ : Word J) :
    mixedSandwichMap f (ω, i, θ) = wordMap f (ω.map Sum.inr ++ [.inl i] ++ θ.map Sum.inr) := rfl

lemma mixedSandwichMap_eq_comp (f : I ⊕ J → X → X) (ω : Word J) (i : I) (θ : Word J) :
    mixedSandwichMap f (ω, i, θ) =
      wordMap (f ∘ Sum.inr) ω ∘ f (.inl i) ∘ wordMap (f ∘ Sum.inr) θ := by
  simp [mixedSandwichMap_apply, wordMap_append]

/-- If a word `w : Word (I ⊕ J)` contains no left symbol `.inl i`, then it lifts to `θ.map .inr`
for some `θ : Word J`. -/
theorem exists_word_map_inr_of_forall_not_inl {w : Word (I ⊕ J)}
    (hw : ∀ i : I, Sum.inl i ∉ w) : ∃ θ : Word J, w = θ.map Sum.inr := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a u ih =>
    cases a with
    | inl i => exact (hw i (by simp)).elim
    | inr j => obtain ⟨θ, rfl⟩ := ih fun i hi ↦ hw i (by simp [hi]); exact ⟨j :: θ, rfl⟩

/-- Every word `w : Word (I ⊕ J)` containing at least one left symbol `.inl i` realizes
`wordMap f w` as a nonempty word map of `Dynamics.mixedSandwichMap f`. -/
theorem exists_wordMap_mixedSandwichMap_of_exists_inl (f : I ⊕ J → X → X)
    {w : Word (I ⊕ J)} (hw : ∃ i : I, Sum.inl i ∈ w) :
    ∃ (p : Word J × I × Word J) (W : Word (Word J × I × Word J)),
      wordMap f w = wordMap (mixedSandwichMap f) (p :: W) := by
  induction w with
  | nil => simp at hw
  | cons a u ih =>
    cases a with
    | inl i =>
      by_cases hu : ∃ i' : I, Sum.inl i' ∈ u
      · obtain ⟨p, W, hW⟩ := ih hu
        refine ⟨([], i, []), p :: W, ?_⟩
        rw [wordMap_cons, wordMap_cons, mixedSandwichMap_apply, ← hW]; simp
      · push Not at hu
        obtain ⟨θ, rfl⟩ := exists_word_map_inr_of_forall_not_inl hu
        refine ⟨([], i, θ), [], ?_⟩; simp [mixedSandwichMap_apply]
    | inr j =>
      have hu : ∃ i' : I, Sum.inl i' ∈ u := by
        rcases hw with ⟨i', hi'⟩
        rcases List.mem_cons.mp hi' with h | h
        · cases h
        · exact ⟨i', h⟩
      obtain ⟨⟨ω, i₀, θ⟩, W, hW⟩ := ih hu
      refine ⟨(j :: ω, i₀, θ), W, ?_⟩
      rw [wordMap_cons, hW, wordMap_cons, wordMap_cons, mixedSandwichMap_eq_comp,
        mixedSandwichMap_eq_comp]
      ext y; simp [Function.comp_apply]

/-- Every word `w : Word (I ⊕ J)` containing at least one left symbol `.inl i` sends `x` into
`ifsPointOrbit (mixedSandwichMap f) x`. -/
theorem wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl [TopologicalSpace X]
    (f : I ⊕ J → X → X) (x : X) {w : Word (I ⊕ J)} (hw : ∃ i : I, Sum.inl i ∈ w) :
    wordMap f w x ∈ ifsPointOrbit (mixedSandwichMap f) x := by
  obtain ⟨p, W, hW⟩ := exists_wordMap_mixedSandwichMap_of_exists_inl f hw
  rw [hW]
  exact wordMap_mem_ifsPointOrbit (mixedSandwichMap f) x (p :: W)

private lemma word_split_first_inl (w : Word (I ⊕ J)) :
    (∃ θ : Word J, w = θ.map Sum.inr) ∨
      ∃ (θ : Word J) (i : I) (v : Word (I ⊕ J)), w = θ.map Sum.inr ++ .inl i :: v := by
  induction w with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons a u ih =>
    cases a with
    | inl i => exact Or.inr ⟨[], i, u, rfl⟩
    | inr j =>
      rcases ih with ⟨θ, rfl⟩ | ⟨θ, i, v, rfl⟩
      · exact Or.inl ⟨j :: θ, rfl⟩
      · exact Or.inr ⟨j :: θ, i, v, rfl⟩

private lemma countP_isLeft_map_inr (θ : Word J) :
    (θ.map (Sum.inr : J → I ⊕ J)).countP Sum.isLeft = 0 := by
  induction θ with | nil => simp | cons _ _ h => simp [h]

private lemma word_length_le_of_pureRight_le :
    ∀ (c : ℕ) (w : Word (I ⊕ J)), w.countP Sum.isLeft = c → ∀ K : ℕ,
      (∀ (u v : Word (I ⊕ J)) (θ : Word J), w = u ++ θ.map Sum.inr ++ v → θ.length ≤ K) →
      w.length ≤ (c + 1) * K + c := by
  intro c
  induction c with
  | zero =>
    intro w hw K hK
    rcases word_split_first_inl w with ⟨θ, rfl⟩ | ⟨θ, i, v, rfl⟩
    · have hθ := hK [] [] θ (by simp); simp only [List.length_map] at *; omega
    · exfalso
      rw [List.countP_append, countP_isLeft_map_inr, zero_add,
        List.countP_cons_of_pos (by simp)] at hw
      omega
  | succ c ih =>
    intro w hw K hK
    rcases word_split_first_inl w with ⟨θ, rfl⟩ | ⟨θ, i, v, rfl⟩
    · exfalso; rw [countP_isLeft_map_inr] at hw; omega
    · have hθ : θ.length ≤ K := hK [] (.inl i :: v) θ (by simp)
      have hv_count : v.countP Sum.isLeft = c := by
        rw [List.countP_append, countP_isLeft_map_inr, zero_add,
          List.countP_cons_of_pos (by simp)] at hw
        omega
      have hv_len : v.length ≤ (c + 1) * K + c := ih v hv_count K fun u₂ v₂ θ₂ hv ↦
        hK (θ.map Sum.inr ++ [.inl i] ++ u₂) v₂ θ₂ (by rw [hv]; simp [List.append_assoc])
      simp only [List.length_append, List.length_map, List.length_cons]
      nlinarith

/-- Pigeonhole word-splitting lemma: every word `w : Word (I ⊕ J)` of length at least
`(m + 1) ^ 2` with fewer than `m + 1` left symbols contains a contiguous pure-right subword
`θ.map Sum.inr` of length at least `m + 1`. -/
theorem exists_word_eq_append_map_inr_of_countP_left_lt {m : ℕ} {w : Word (I ⊕ J)}
    (hlen : (m + 1) ^ 2 ≤ w.length) (hleft : w.countP Sum.isLeft < m + 1) :
    ∃ (u v : Word (I ⊕ J)) (θ : Word J),
      w = u ++ θ.map Sum.inr ++ v ∧ m + 1 ≤ θ.length := by
  by_contra! hno
  have hle : w.length ≤ (w.countP Sum.isLeft + 1) * m + w.countP Sum.isLeft :=
    word_length_le_of_pureRight_le (w.countP Sum.isLeft) w rfl m fun u v θ hw ↦
      Nat.lt_succ_iff.mp (hno u v θ hw)
  have h1 : (w.countP Sum.isLeft + 1) * m + w.countP Sum.isLeft ≤ (m + 1) * m + m := by
    have hc : w.countP Sum.isLeft ≤ m := Nat.lt_succ_iff.mp hleft
    nlinarith
  nlinarith

end MixedWordsAndSandwich

section MixedIIFS

open Set Filter Metric
open scoped NNReal Topology

variable {I J X : Type*} [PseudoMetricSpace X]

/-- A family `f : I ⊕ J → X → X` on a pseudometric space is a *mixed orbital infinite iterated
function system with contraction factor `r`* (`r < 1`) if `f` is a bounded IFS, every branch
`f k` is globally `1`-Lipschitz, every left branch `f (.inl i)` is globally `r`-Lipschitz, and
every right branch `f (.inr j)` is `r`-Lipschitz on every closed right-orbit
`closure (ifsPointOrbit (f ∘ Sum.inr) x)`. -/
def IsMixedIIFSWith (r : ℝ≥0) (f : I ⊕ J → X → X) : Prop :=
  IsBoundedIFS f ∧
    r < 1 ∧
    (∀ k : I ⊕ J, LipschitzWith 1 (f k)) ∧
    (∀ i : I, LipschitzWith r (f (.inl i))) ∧
    (∀ x : X, ∀ j : J,
      LipschitzOnWith r (f (.inr j)) (closure (ifsPointOrbit (f ∘ Sum.inr) x)))

lemma isMixedIIFSWith_def (r : ℝ≥0) (f : I ⊕ J → X → X) :
    IsMixedIIFSWith r f = (IsBoundedIFS f ∧ r < 1 ∧ (∀ k : I ⊕ J, LipschitzWith 1 (f k)) ∧
      (∀ i : I, LipschitzWith r (f (.inl i))) ∧
      (∀ x : X, ∀ j : J,
        LipschitzOnWith r (f (.inr j)) (closure (ifsPointOrbit (f ∘ Sum.inr) x)))) := rfl
@[simp, grind =] lemma isMixedIIFSWith_iff {r : ℝ≥0} {f : I ⊕ J → X → X} :
    IsMixedIIFSWith r f ↔ IsBoundedIFS f ∧ r < 1 ∧ (∀ k : I ⊕ J, LipschitzWith 1 (f k)) ∧
      (∀ i : I, LipschitzWith r (f (.inl i))) ∧
      (∀ x : X, ∀ j : J,
        LipschitzOnWith r (f (.inr j)) (closure (ifsPointOrbit (f ∘ Sum.inr) x))) := Iff.rfl

section
variable {r : ℝ≥0} {f : I ⊕ J → X → X}
lemma IsMixedIIFSWith.isBoundedIFS (hf : IsMixedIIFSWith r f) : IsBoundedIFS f := hf.1
lemma IsMixedIIFSWith.lt_one (hf : IsMixedIIFSWith r f) : r < 1 := hf.2.1
lemma IsMixedIIFSWith.lipschitzWith_one (hf : IsMixedIIFSWith r f) (k : I ⊕ J) :
    LipschitzWith 1 (f k) := hf.2.2.1 k
lemma IsMixedIIFSWith.continuous (hf : IsMixedIIFSWith r f) (k : I ⊕ J) : Continuous (f k) :=
  hf.1.continuous k
lemma IsMixedIIFSWith.lipschitzWith_inl (hf : IsMixedIIFSWith r f) (i : I) :
    LipschitzWith r (f (.inl i)) := hf.2.2.2.1 i
lemma IsMixedIIFSWith.lipschitzOnWith_inr (hf : IsMixedIIFSWith r f) (x : X) (j : J) :
    LipschitzOnWith r (f (.inr j)) (closure (ifsPointOrbit (f ∘ Sum.inr) x)) :=
  hf.2.2.2.2 x j
end

/-- Factor-independent mixed orbital IIFS predicate. -/
def IsMixedIIFS (f : I ⊕ J → X → X) : Prop := ∃ r : ℝ≥0, IsMixedIIFSWith r f
lemma isMixedIIFS_def (f : I ⊕ J → X → X) : IsMixedIIFS f = ∃ r : ℝ≥0, IsMixedIIFSWith r f := rfl
@[simp, grind =] lemma isMixedIIFS_iff {f : I ⊕ J → X → X} :
    IsMixedIIFS f ↔ ∃ r : ℝ≥0, IsMixedIIFSWith r f := Iff.rfl
lemma IsMixedIIFSWith.isMixedIIFS {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) : IsMixedIIFS f := ⟨r, hf⟩

/-- Equivalence between `Dynamics.IsMixedIIFSWith r f` and optimal Lipschitz-seminorm conditions
on the global branches `f k` and orbit-restricted right branches. -/
theorem isMixedIIFSWith_iff_lipschitzSeminorm {r : ℝ≥0} {f : I ⊕ J → X → X} :
    IsMixedIIFSWith r f ↔
      IsBoundedIFS f ∧ r < 1 ∧ (∀ k : I ⊕ J, IsLipschitz (f k) ∧ lipschitzSeminorm (f k) ≤ 1) ∧
        (∀ i : I, lipschitzSeminorm (f (.inl i)) ≤ r) ∧
        (∀ x : X, ∀ j : J,
          lipschitzSeminorm (fun y : closure (ifsPointOrbit (f ∘ Sum.inr) x) ↦
            f (.inr j) y) ≤ r) := by
  constructor
  · intro hf
    refine ⟨hf.isBoundedIFS, hf.lt_one, fun k ↦ ⟨(hf.lipschitzWith_one k).isLipschitz,
      lipschitzSeminorm_le_coe (hf.lipschitzWith_one k)⟩,
      fun i ↦ lipschitzSeminorm_le_coe (hf.lipschitzWith_inl i), fun x j ↦ ?_⟩
    exact lipschitzSeminorm_le_coe <| LipschitzWith.of_dist_le_mul fun a b ↦
      (hf.lipschitzOnWith_inr x j).dist_le_mul a.val a.property b.val b.property
  · rintro ⟨hbdd, hr, h1, hinl, hinr⟩
    refine ⟨hbdd, hr,
      fun k ↦ (h1 k).1.lipschitzWith_lipschitzSeminorm.weaken (NNReal.coe_le_coe.mp (h1 k).2),
      fun i ↦ (h1 (.inl i)).1.lipschitzWith_lipschitzSeminorm.weaken
        (NNReal.coe_le_coe.mp (hinl i)),
      fun x j ↦ ?_⟩
    have hlip := ((h1 (.inr j)).1.restrict _).lipschitzWith_lipschitzSeminorm.weaken
      (NNReal.coe_le_coe.mp (hinr x j))
    exact LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ hlip.dist_le_mul ⟨a, ha⟩ ⟨b, hb⟩

/-- Optimal Lipschitz-seminorm characterization of `Dynamics.IsMixedIIFS`. -/
theorem isMixedIIFS_iff_lipschitzSeminorm {f : I ⊕ J → X → X} :
    IsMixedIIFS f ↔
      ∃ r : ℝ≥0, IsBoundedIFS f ∧ r < 1 ∧
        (∀ k : I ⊕ J, IsLipschitz (f k) ∧ lipschitzSeminorm (f k) ≤ 1) ∧
        (∀ i : I, lipschitzSeminorm (f (.inl i)) ≤ r) ∧
        (∀ x : X, ∀ j : J,
          lipschitzSeminorm (fun y : closure (ifsPointOrbit (f ∘ Sum.inr) x) ↦
            f (.inr j) y) ≤ r) :=
  exists_congr fun _ ↦ isMixedIIFSWith_iff_lipschitzSeminorm

/-- Projecting a bounded IFS on `I ⊕ J` to its left family `f ∘ Sum.inl` yields a bounded IFS. -/
theorem isBoundedIFS_left {f : I ⊕ J → X → X} (hf : IsBoundedIFS f) :
    IsBoundedIFS (f ∘ Sum.inl) :=
  ⟨fun i ↦ hf.continuous (.inl i), fun A hA ↦ (hf.isBounded_iUnion_image hA).subset <|
    iUnion_subset fun i ↦ subset_iUnion (fun k ↦ f k '' A) (.inl i)⟩

/-- Projecting a bounded IFS on `I ⊕ J` to its right family `f ∘ Sum.inr` yields a bounded IFS. -/
theorem isBoundedIFS_right {f : I ⊕ J → X → X} (hf : IsBoundedIFS f) :
    IsBoundedIFS (f ∘ Sum.inr) :=
  ⟨fun j ↦ hf.continuous (.inr j), fun A hA ↦ (hf.isBounded_iUnion_image hA).subset <|
    iUnion_subset fun j ↦ subset_iUnion (fun k ↦ f k '' A) (.inr j)⟩

/-- The left sub-family `f ∘ Sum.inl` of a mixed IIFS is a bounded hyperbolic IIFS. -/
theorem isHyperbolicIFSWith_left {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMixedIIFSWith r f) :
    IsHyperbolicIFSWith r (f ∘ Sum.inl) :=
  ⟨hf.lt_one, hf.lipschitzWith_inl⟩

/-- The right sub-family `f ∘ Sum.inr` of a mixed IIFS is an orbital IIFS with the same
contraction factor `r`. -/
theorem isOrbitalIIFSWith_right {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMixedIIFSWith r f) :
    IsOrbitalIIFSWith r (f ∘ Sum.inr) :=
  ⟨isBoundedIFS_right hf.isBoundedIFS,
    isEquiUniformlyContinuousOnBounded_of_lipschitzWith fun j ↦ hf.lipschitzWith_one (.inr j),
    hf.lt_one, fun x j ↦ (hf.lipschitzOnWith_inr x j).mono subset_closure⟩

/-- Every branch of `Dynamics.mixedSandwichMap f` is globally `r`-Lipschitz. -/
theorem lipschitzWith_mixedSandwichMap {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (p : Word J × I × Word J) :
    LipschitzWith r (mixedSandwichMap f p) := by
  rcases p with ⟨ω, i, θ⟩
  rw [mixedSandwichMap_eq_comp]
  have h1 : LipschitzWith 1 (wordMap (f ∘ Sum.inr) ω) := by
    simpa [Function.comp_def] using
      lipschitzWith_wordMap (fun j ↦ hf.lipschitzWith_one (.inr j)) ω
  have h2 : LipschitzWith 1 (wordMap (f ∘ Sum.inr) θ) := by
    simpa [Function.comp_def] using
      lipschitzWith_wordMap (fun j ↦ hf.lipschitzWith_one (.inr j)) θ
  simpa using h1.comp ((hf.lipschitzWith_inl i).comp h2)

/-- The sandwich IFS `Dynamics.mixedSandwichMap f` is hyperbolic with contraction factor `r`. -/
theorem isHyperbolicIFSWith_mixedSandwichMap {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) : IsHyperbolicIFSWith r (mixedSandwichMap f) :=
  ⟨hf.lt_one, lipschitzWith_mixedSandwichMap hf⟩

/-- The sandwich IFS `Dynamics.mixedSandwichMap f` is a bounded IFS. -/
theorem isBoundedIFS_mixedSandwichMap {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) : IsBoundedIFS (mixedSandwichMap f) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨(isHyperbolicIFSWith_mixedSandwichMap hf).continuous, fun A _ ↦ ?_⟩
    have hA : A = ∅ := Set.eq_empty_of_isEmpty A; subst hA; simp [Bornology.isBounded_empty]
  obtain ⟨x₀⟩ := hX
  rw [isBoundedIFS_iff_isBounded_range_eval ⟨r, lipschitzWith_mixedSandwichMap hf⟩ x₀]
  have horbR := isOrbitalIIFSWith_right hf
  have hB2 : Bornology.IsBounded (⋃ i : I, f (.inl i) '' ifsPointOrbit (f ∘ Sum.inr) x₀) :=
    (hf.isBoundedIFS.isBounded_iUnion_image (horbR.isBounded_ifsPointOrbit x₀)).subset
      (iUnion_subset fun i ↦ subset_iUnion (fun k ↦ f k '' ifsPointOrbit (f ∘ Sum.inr) x₀) (.inl i))
  refine (horbR.isBounded_ifsOrbit hB2).subset ?_
  rintro _ ⟨⟨ω, i, θ⟩, rfl⟩; dsimp only
  rw [mixedSandwichMap_eq_comp, Function.comp_apply, Function.comp_apply]
  refine wordMap_mem_ifsOrbit (f ∘ Sum.inr) ?_ ω
  exact mem_iUnion.mpr ⟨i, wordMap (f ∘ Sum.inr) θ x₀,
    wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x₀ θ, rfl⟩

/-- Every IFS orbit of `Dynamics.mixedSandwichMap f` from a bounded seed is bounded. -/
theorem isBounded_ifsOrbit_mixedSandwichMap {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) {B : Set X} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (ifsOrbit (mixedSandwichMap f) B) :=
  isBounded_ifsOrbit_of_isOrbitalIIFSWith (isBoundedIFS_mixedSandwichMap hf) hf.lt_one
    (fun _ p ↦ (lipschitzWith_mixedSandwichMap hf p).lipschitzOnWith) hB

/-- Every point orbit `ifsPointOrbit (mixedSandwichMap f) x` is bounded. -/
theorem isBounded_ifsPointOrbit_mixedSandwichMap {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    Bornology.IsBounded (ifsPointOrbit (mixedSandwichMap f) x) := by
  rw [ifsPointOrbit_eq]
  exact isBounded_ifsOrbit_mixedSandwichMap hf Bornology.isBounded_singleton

end MixedIIFS

section OrbitRadiusAndStepBounds

open Set Filter Metric
open scoped NNReal Topology

variable {I J X : Type*} [PseudoMetricSpace X]

/-- Pointwise orbit radius $N_x$ of a mixed system `f` at `x : X`, bounding the 1-step spread
`{x} ∪ closure (⋃ k, f k '' {x})`, the sandwich point orbit, and the right-branch point orbit. -/
noncomputable def mixedPointRadius (f : I ⊕ J → X → X) (x : X) : ℝ :=
  max (Metric.diam ({x} ∪ closure (⋃ k : I ⊕ J, f k '' {x})))
    (max (Metric.diam (ifsPointOrbit (mixedSandwichMap f) x))
      (Metric.diam (ifsPointOrbit (f ∘ Sum.inr) x)))

lemma mixedPointRadius_def (f : I ⊕ J → X → X) (x : X) :
    mixedPointRadius f x =
      max (Metric.diam ({x} ∪ closure (⋃ k : I ⊕ J, f k '' {x})))
        (max (Metric.diam (ifsPointOrbit (mixedSandwichMap f) x))
          (Metric.diam (ifsPointOrbit (f ∘ Sum.inr) x))) := rfl
lemma mixedPointRadius_nonneg (f : I ⊕ J → X → X) (x : X) : 0 ≤ mixedPointRadius f x :=
  le_max_of_le_left Metric.diam_nonneg
lemma diam_singleton_union_closure_le_mixedPointRadius (f : I ⊕ J → X → X) (x : X) :
    Metric.diam ({x} ∪ closure (⋃ k : I ⊕ J, f k '' {x})) ≤ mixedPointRadius f x := le_max_left _ _
lemma diam_ifsPointOrbit_mixedSandwichMap_le_mixedPointRadius (f : I ⊕ J → X → X) (x : X) :
    Metric.diam (ifsPointOrbit (mixedSandwichMap f) x) ≤ mixedPointRadius f x :=
  le_max_of_le_right (le_max_left _ _)
lemma diam_ifsPointOrbit_right_le_mixedPointRadius (f : I ⊕ J → X → X) (x : X) :
    Metric.diam (ifsPointOrbit (f ∘ Sum.inr) x) ≤ mixedPointRadius f x :=
  le_max_of_le_right (le_max_right _ _)

/-- Uniform orbit radius $N_B = \sup_{x \in B} N_x$ of a mixed system `f` on a set `B ⊆ X`. -/
noncomputable def mixedSetRadius (f : I ⊕ J → X → X) (B : Set X) : ℝ :=
  sSup (mixedPointRadius f '' B)
lemma mixedSetRadius_def (f : I ⊕ J → X → X) (B : Set X) :
    mixedSetRadius f B = sSup (mixedPointRadius f '' B) := rfl
lemma mixedSetRadius_nonneg (f : I ⊕ J → X → X) (B : Set X) : 0 ≤ mixedSetRadius f B :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ mixedPointRadius_nonneg f _

/-- For any bounded set `B ⊆ X` and mixed IIFS `f`, the image `mixedPointRadius f '' B` is
bounded above in `ℝ`. -/
theorem bddAbove_mixedPointRadius_image {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) {B : Set X} (hB : Bornology.IsBounded B) :
    BddAbove (mixedPointRadius f '' B) := by
  have hB1 := hB.union (hf.isBoundedIFS.isBounded_iUnion_image hB)
  have hB2 := isBounded_ifsOrbit_mixedSandwichMap hf hB
  have hB3 := (isOrbitalIIFSWith_right hf).isBounded_ifsOrbit hB
  refine ⟨max (Metric.diam (B ∪ ⋃ k : I ⊕ J, f k '' B))
    (max (Metric.diam (ifsOrbit (mixedSandwichMap f) B))
      (Metric.diam (ifsOrbit (f ∘ Sum.inr) B))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_sub : ({x} : Set X) ⊆ B := singleton_subset_iff.mpr hx
  have h1 : Metric.diam ({x} ∪ closure (⋃ k : I ⊕ J, f k '' {x})) ≤
      Metric.diam (B ∪ ⋃ k : I ⊕ J, f k '' B) := by
    rw [← Metric.diam_closure (B ∪ ⋃ k : I ⊕ J, f k '' B)]
    refine Metric.diam_mono
      (union_subset ((hx_sub.trans subset_union_left).trans subset_closure) ?_) hB1.closure
    exact closure_mono (iUnion_subset fun k ↦ (image_mono hx_sub).trans
      ((subset_iUnion (fun η ↦ f η '' B) k).trans subset_union_right))
  exact max_le (le_max_of_le_left h1) (max_le
    (le_max_of_le_right (le_max_of_le_left
      (Metric.diam_mono (ifsOrbit_mono (mixedSandwichMap f) hx_sub) hB2)))
    (le_max_of_le_right (le_max_of_le_right
      (Metric.diam_mono (ifsOrbit_mono (f ∘ Sum.inr) hx_sub) hB3))))

/-- For any bounded set `B`, `mixedPointRadius f x ≤ mixedSetRadius f B` for all `x ∈ B`. -/
theorem mixedPointRadius_le_mixedSetRadius {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) {B : Set X} (hB : Bornology.IsBounded B) {x : X} (hx : x ∈ B) :
    mixedPointRadius f x ≤ mixedSetRadius f B :=
  le_csSup (bddAbove_mixedPointRadius_image hf hB) (mem_image_of_mem _ hx)

/-- One-step distance bound for any branch `f k` from `x` against `mixedPointRadius f x`. -/
theorem dist_apply_self_le_mixedPointRadius {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (k : I ⊕ J) (x : X) :
    dist x (f k x) ≤ mixedPointRadius f x := by
  have hbdd : Bornology.IsBounded ({x} ∪ closure (⋃ η : I ⊕ J, f η '' {x})) :=
    Bornology.isBounded_singleton.union (hf.isBoundedIFS.isBounded_iUnion_image
      Bornology.isBounded_singleton).closure
  exact (Metric.dist_le_diam_of_mem hbdd (Or.inl rfl)
    (Or.inr (subset_closure (mem_iUnion.mpr ⟨k, x, mem_singleton x, rfl⟩)))).trans
    (diam_singleton_union_closure_le_mixedPointRadius f x)

/-- Sharp 1-step orbit bound for right branches: for any `j : J`, `u : Word (I ⊕ J)`, and `x : X`,
`dist (wordMap f u x) (f (.inr j) (wordMap f u x)) ≤ mixedPointRadius f x`. -/
theorem dist_wordMap_cons_le_mixedPointRadius_of_inr {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (j : J) (u : Word (I ⊕ J)) (x : X) :
    dist (wordMap f u x) (f (.inr j) (wordMap f u x)) ≤ mixedPointRadius f x := by
  by_cases hu : ∃ i : I, Sum.inl i ∈ u
  · have h1 := wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x hu
    have h2 : f (.inr j) (wordMap f u x) ∈ ifsPointOrbit (mixedSandwichMap f) x := by
      rcases hu with ⟨i, hi⟩
      change wordMap f (.inr j :: u) x ∈ ifsPointOrbit (mixedSandwichMap f) x
      exact wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x
        ⟨i, List.mem_cons_of_mem _ hi⟩
    exact (Metric.dist_le_diam_of_mem (isBounded_ifsPointOrbit_mixedSandwichMap hf x) h1 h2).trans
      (diam_ifsPointOrbit_mixedSandwichMap_le_mixedPointRadius f x)
  · push Not at hu
    obtain ⟨θ, rfl⟩ := exists_word_map_inr_of_forall_not_inl hu
    have h1 : wordMap f (θ.map Sum.inr) x ∈ ifsPointOrbit (f ∘ Sum.inr) x := by
      rw [wordMap_map_inr]; exact wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x θ
    have h2 : f (.inr j) (wordMap f (θ.map Sum.inr) x) ∈ ifsPointOrbit (f ∘ Sum.inr) x := by
      rw [wordMap_map_inr]; exact wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x (j :: θ)
    exact (Metric.dist_le_diam_of_mem ((isOrbitalIIFSWith_right hf).isBounded_ifsPointOrbit x)
      h1 h2).trans (diam_ifsPointOrbit_right_le_mixedPointRadius f x)

/-- General 1-step orbit bound for any branch `k : I ⊕ J`, `u : Word (I ⊕ J)`, and `x : X`:
`dist (wordMap f u x) (f k (wordMap f u x)) ≤ 2 * mixedPointRadius f x`. -/
theorem dist_wordMap_cons_le_two_mul_mixedPointRadius {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (k : I ⊕ J) (u : Word (I ⊕ J)) (x : X) :
    dist (wordMap f u x) (f k (wordMap f u x)) ≤ 2 * mixedPointRadius f x := by
  cases k with
  | inr j =>
    exact (dist_wordMap_cons_le_mixedPointRadius_of_inr hf j u x).trans
      (by linarith [mixedPointRadius_nonneg f x])
  | inl i =>
    by_cases hu : ∃ i' : I, Sum.inl i' ∈ u
    · have h1 := wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x hu
      have h2 : f (.inl i) (wordMap f u x) ∈ ifsPointOrbit (mixedSandwichMap f) x := by
        change wordMap f (.inl i :: u) x ∈ ifsPointOrbit (mixedSandwichMap f) x
        exact wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x ⟨i, List.mem_cons_self⟩
      have hle := (Metric.dist_le_diam_of_mem
        (isBounded_ifsPointOrbit_mixedSandwichMap hf x) h1 h2).trans
        (diam_ifsPointOrbit_mixedSandwichMap_le_mixedPointRadius f x)
      linarith [mixedPointRadius_nonneg f x]
    · push Not at hu
      obtain ⟨θ, rfl⟩ := exists_word_map_inr_of_forall_not_inl hu
      have h1 : wordMap f (θ.map Sum.inr) x ∈ ifsPointOrbit (f ∘ Sum.inr) x := by
        rw [wordMap_map_inr]; exact wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x θ
      have h2 : f (.inl i) (wordMap f (θ.map Sum.inr) x) ∈
          ifsPointOrbit (mixedSandwichMap f) x := by
        change wordMap f (.inl i :: θ.map Sum.inr) x ∈ ifsPointOrbit (mixedSandwichMap f) x
        exact wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x ⟨i, List.mem_cons_self⟩
      have d1 : dist (wordMap f (θ.map Sum.inr) x) x ≤ mixedPointRadius f x :=
        (Metric.dist_le_diam_of_mem ((isOrbitalIIFSWith_right hf).isBounded_ifsPointOrbit x) h1
          (wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x [])).trans
          (diam_ifsPointOrbit_right_le_mixedPointRadius f x)
      have d2 : dist x (f (.inl i) (wordMap f (θ.map Sum.inr) x)) ≤ mixedPointRadius f x :=
        (Metric.dist_le_diam_of_mem (isBounded_ifsPointOrbit_mixedSandwichMap hf x)
          (wordMap_mem_ifsPointOrbit (mixedSandwichMap f) x []) h2).trans
          (diam_ifsPointOrbit_mixedSandwichMap_le_mixedPointRadius f x)
      exact (dist_triangle _ x _).trans (by linarith)

/-- Global Lipschitz bound on `wordMap f w`: each `.inl` letter contributes a factor of `r`,
while each `.inr` letter is `1`-Lipschitz. -/
theorem lipschitzWith_wordMap_countP_left {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (w : Word (I ⊕ J)) :
    LipschitzWith (r ^ (w.countP Sum.isLeft)) (wordMap f w) := by
  induction w with
  | nil => simpa using LipschitzWith.id
  | cons a u ih =>
    cases a with
    | inl i =>
      rw [List.countP_cons_of_pos (by simp), pow_succ', wordMap_cons]
      exact (hf.lipschitzWith_inl i).comp ih
    | inr j =>
      rw [List.countP_cons_of_neg (by simp), wordMap_cons]
      simpa using (hf.lipschitzWith_one (.inr j)).comp ih

end OrbitRadiusAndStepBounds

section WeaklyPicardConvergence

open Set Filter Metric
open scoped NNReal Topology

variable {I J X : Type*} [MetricSpace X] [Nonempty (I ⊕ J)]

private lemma dist_iterate_singleton_zero_le {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    dist ({x} : ClosedBoundeds X) (closedBoundedHutchinsonOp f hf.isBoundedIFS {x}) ≤
      mixedPointRadius f x := by
  rw [ClosedBoundeds.dist_eq, ClosedBoundeds.singleton_eq, coe_closedBoundedHutchinsonOp,
    ClosedBoundeds.coe_singleton]
  obtain ⟨k₀⟩ := ‹Nonempty (I ⊕ J)›
  refine Metric.hausdorffDist_le_of_mem_dist (mixedPointRadius_nonneg f x) ?_ ?_
  · intro a ha; rw [mem_singleton_iff.mp ha]
    exact ⟨f k₀ x, subset_closure (mem_iUnion.mpr ⟨k₀, x, mem_singleton x, rfl⟩),
      dist_apply_self_le_mixedPointRadius hf k₀ x⟩
  · intro y hy
    have hbdd : Bornology.IsBounded ({x} ∪ closure (⋃ k : I ⊕ J, f k '' {x})) :=
      Bornology.isBounded_singleton.union (hf.isBoundedIFS.isBounded_iUnion_image
        Bornology.isBounded_singleton).closure
    exact ⟨x, mem_singleton x, (Metric.dist_le_diam_of_mem hbdd (Or.inr hy) (Or.inl rfl)).trans
      (diam_singleton_union_closure_le_mixedPointRadius f x)⟩

omit [Nonempty (I ⊕ J)] in
private lemma dist_wordMap_pureRight_step_le {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) (u v : Word (I ⊕ J)) (θ : Word J) (j₀ : J)
    {m : ℕ} (hθ : m ≤ θ.length) :
    dist (wordMap f (u ++ θ.map Sum.inr ++ v) x)
        (wordMap f (u ++ (θ ++ [j₀]).map Sum.inr ++ v) x) ≤
      (r : ℝ) ^ m * mixedPointRadius f x := by
  set y := wordMap f v x
  have h1 : wordMap f (u ++ θ.map Sum.inr ++ v) x = wordMap f u (wordMap (f ∘ Sum.inr) θ y) := by
    simp [wordMap_append, y]
  have h2 : wordMap f (u ++ (θ ++ [j₀]).map Sum.inr ++ v) x =
      wordMap f u (wordMap (f ∘ Sum.inr) θ (f (.inr j₀) y)) := by
    simp [wordMap_append, y]
  rw [h1, h2]
  have hu_lip : LipschitzWith 1 (wordMap f u) := (lipschitzWith_wordMap_countP_left hf u).weaken
    (pow_le_one₀ r.coe_nonneg (NNReal.coe_lt_one.mpr hf.lt_one).le)
  have hw_lip := (isOrbitalIIFSWith_right hf).wordMap_lipschitzOnWith_closure_ifsPointOrbit y θ
  have hy1 : y ∈ closure (ifsPointOrbit (f ∘ Sum.inr) y) :=
    subset_closure (wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) y [])
  have hy2 : f (.inr j₀) y ∈ closure (ifsPointOrbit (f ∘ Sum.inr) y) :=
    subset_closure (wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) y [j₀])
  have hdist : dist (wordMap (f ∘ Sum.inr) θ y) (wordMap (f ∘ Sum.inr) θ (f (.inr j₀) y)) ≤
      (r : ℝ) ^ θ.length * dist y (f (.inr j₀) y) := by
    simpa [NNReal.coe_pow] using hw_lip.dist_le_mul y hy1 (f (.inr j₀) y) hy2
  have hrpow : (r : ℝ) ^ θ.length ≤ (r : ℝ) ^ m :=
    pow_le_pow_of_le_one r.coe_nonneg (NNReal.coe_lt_one.mpr hf.lt_one).le hθ
  calc dist (wordMap f u (wordMap (f ∘ Sum.inr) θ y))
          (wordMap f u (wordMap (f ∘ Sum.inr) θ (f (.inr j₀) y)))
      ≤ dist (wordMap (f ∘ Sum.inr) θ y) (wordMap (f ∘ Sum.inr) θ (f (.inr j₀) y)) := by
        simpa using hu_lip.dist_le_mul _ _
    _ ≤ (r : ℝ) ^ θ.length * dist y (f (.inr j₀) y) := hdist
    _ ≤ (r : ℝ) ^ m * mixedPointRadius f x :=
        mul_le_mul hrpow (dist_wordMap_cons_le_mixedPointRadius_of_inr hf j₀ v x)
          dist_nonneg (pow_nonneg r.coe_nonneg m)

private lemma dist_iterate_singleton_succ_aux {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) {w : Word (I ⊕ J)} {m : ℕ}
    (hcount : m + 1 ≤ w.countP Sum.isLeft) :
    ∃ w' : Word (I ⊕ J), w'.length = w.length + 1 ∧
      dist (wordMap f w x) (wordMap f w' x) ≤ (r : ℝ) ^ m * mixedPointRadius f x := by
  obtain ⟨k₀⟩ := ‹Nonempty (I ⊕ J)›
  refine ⟨w ++ [k₀], by simp, ?_⟩
  rw [wordMap_append, Function.comp_apply, wordMap_singleton]
  have hlip : dist (wordMap f w x) (wordMap f w (f k₀ x)) ≤
      (r : ℝ) ^ (w.countP Sum.isLeft) * dist x (f k₀ x) := by
    simpa [NNReal.coe_pow] using (lipschitzWith_wordMap_countP_left hf w).dist_le_mul x (f k₀ x)
  have hrpow : (r : ℝ) ^ (w.countP Sum.isLeft) ≤ (r : ℝ) ^ m :=
    pow_le_pow_of_le_one r.coe_nonneg (NNReal.coe_lt_one.mpr hf.lt_one).le (by omega)
  exact hlip.trans (mul_le_mul hrpow (dist_apply_self_le_mixedPointRadius hf k₀ x)
    dist_nonneg (pow_nonneg r.coe_nonneg m))

/-- Uniform Cauchy step bound for singleton iterates of `closedBoundedHutchinsonOp`: whenever
`(m + 1) ^ 2 ≤ n`, `dist (F^[n] {x}) (F^[n + 1] {x}) ≤ r ^ m * mixedPointRadius f x`. -/
theorem dist_iterate_singleton_succ_le {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) {m n : ℕ} (hmn : (m + 1) ^ 2 ≤ n) :
    dist ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X))
      ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n + 1] ({x} : ClosedBoundeds X)) ≤
        (r : ℝ) ^ m * mixedPointRadius f x := by
  rw [ClosedBoundeds.dist_eq, ClosedBoundeds.singleton_eq,
    closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength,
    closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength,
    ClosedBoundeds.coe_singleton, Metric.hausdorffDist_closure]
  refine Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg (pow_nonneg r.coe_nonneg m) (mixedPointRadius_nonneg f x)) ?_ ?_
  · intro y hy
    simp only [mem_iUnion, mem_image, mem_wordsOfLength_iff, mem_singleton_iff,
      exists_eq_left] at hy
    rcases hy with ⟨w, hw, rfl⟩
    by_cases hleft : m + 1 ≤ w.countP Sum.isLeft
    · obtain ⟨w', hw', hdist⟩ := dist_iterate_singleton_succ_aux hf x hleft
      exact ⟨wordMap f w' x,
        mem_iUnion₂.mpr ⟨w', by rw [mem_wordsOfLength_iff, hw', hw], ⟨x, rfl, rfl⟩⟩, hdist⟩
    · push Not at hleft
      obtain ⟨u, v, θ, rfl, hθ⟩ :=
        exists_word_eq_append_map_inr_of_countP_left_lt (hw ▸ hmn) hleft
      let j₀ := θ.head (fun h ↦ by simp [h] at hθ)
      let w' := u ++ (θ ++ [j₀]).map Sum.inr ++ v
      have hw' : w'.length = n + 1 := by
        simp only [w', List.length_append, List.length_map, List.length_singleton]
        simp only [List.length_append, List.length_map] at hw; omega
      exact ⟨wordMap f w' x, mem_iUnion₂.mpr ⟨w', hw', ⟨x, rfl, rfl⟩⟩,
        dist_wordMap_pureRight_step_le hf x u v θ j₀ (by omega)⟩
  · intro y' hy'
    simp only [mem_iUnion, mem_image, mem_wordsOfLength_iff, mem_singleton_iff,
      exists_eq_left] at hy'
    rcases hy' with ⟨w', hw', rfl⟩
    by_cases hleft : m + 1 ≤ w'.countP Sum.isLeft
    · cases hrev : w'.reverse with
      | nil =>
        have hlen0 : w'.length = 0 := by simpa using congrArg List.length hrev
        omega
      | cons k ur =>
        have hw'_eq : w' = ur.reverse ++ [k] := by simpa using congrArg List.reverse hrev
        set w := ur.reverse
        have hw_len : w.length = n := by
          have : w'.length = w.length + 1 := by rw [hw'_eq]; simp
          omega
        have hw_left : m ≤ w.countP Sum.isLeft := by
          have h1 : w'.countP Sum.isLeft = w.countP Sum.isLeft + [k].countP Sum.isLeft := by
            rw [hw'_eq, List.countP_append]
          have hk : [k].countP Sum.isLeft ≤ 1 := by cases k <;> simp
          omega
        refine ⟨wordMap f w x, mem_iUnion₂.mpr ⟨w, hw_len, ⟨x, rfl, rfl⟩⟩, ?_⟩
        rw [hw'_eq, wordMap_append, Function.comp_apply, wordMap_singleton]
        have hlip : dist (wordMap f w (f k x)) (wordMap f w x) ≤
            (r : ℝ) ^ (w.countP Sum.isLeft) * dist (f k x) x := by
          simpa [NNReal.coe_pow] using
            (lipschitzWith_wordMap_countP_left hf w).dist_le_mul (f k x) x
        have hrpow : (r : ℝ) ^ (w.countP Sum.isLeft) ≤ (r : ℝ) ^ m :=
          pow_le_pow_of_le_one r.coe_nonneg (NNReal.coe_lt_one.mpr hf.lt_one).le hw_left
        exact hlip.trans (mul_le_mul hrpow
          (by rw [dist_comm]; exact dist_apply_self_le_mixedPointRadius hf k x)
          dist_nonneg (pow_nonneg r.coe_nonneg m))
    · push Not at hleft
      obtain ⟨u, v, θ, rfl, hθ⟩ :=
        exists_word_eq_append_map_inr_of_countP_left_lt (by omega : (m + 1) ^ 2 ≤ _) hleft
      cases hrev : θ.reverse with
      | nil =>
        have hlen0 : θ.length = 0 := by simpa using congrArg List.length hrev
        omega
      | cons j₀ θr =>
        have hθ_eq : θ = θr.reverse ++ [j₀] := by simpa using congrArg List.reverse hrev
        set θ₀ := θr.reverse; set w := u ++ θ₀.map Sum.inr ++ v
        have hθ₀_len : θ₀.length + 1 = θ.length := by rw [hθ_eq]; simp
        have hw_len : w.length = n := by
          have : (u ++ θ.map Sum.inr ++ v).length = w.length + 1 := by
            simp [w, hθ_eq]; omega
          omega
        refine ⟨wordMap f w x, mem_iUnion₂.mpr ⟨w, hw_len, ⟨x, rfl, rfl⟩⟩, ?_⟩
        rw [dist_comm, hθ_eq]
        exact dist_wordMap_pureRight_step_le hf x u v θ₀ j₀ (by omega)

private lemma dist_iterate_singleton_succ_sqrt_le {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) (n : ℕ) :
    dist ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X))
      ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n + 1] ({x} : ClosedBoundeds X)) ≤
        (r : ℝ) ^ (Nat.sqrt n - 1) * mixedPointRadius f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using dist_iterate_singleton_zero_le hf x
  · have hpos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
    have hsq : ((Nat.sqrt n - 1) + 1) ^ 2 ≤ n := by
      rw [Nat.sub_add_cancel hpos]; simpa [sq] using Nat.sqrt_le n
    exact dist_iterate_singleton_succ_le hf x hsq

private lemma sum_range_sq_pow_sqrt {r : ℝ} (M : ℕ) :
    ∑ n ∈ Finset.range ((M + 1) ^ 2), r ^ (Nat.sqrt n - 1) =
      1 + ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 3) * r ^ k := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hle_sq : (M + 1) ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hsplit : Finset.range ((M + 2) ^ 2) =
        Finset.range ((M + 1) ^ 2) ∪ Finset.Ico ((M + 1) ^ 2) ((M + 2) ^ 2) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range ((M + 1) ^ 2)) (Finset.Ico ((M + 1) ^ 2) ((M + 2) ^ 2)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
    have hico : ∑ n ∈ Finset.Ico ((M + 1) ^ 2) ((M + 2) ^ 2), r ^ (Nat.sqrt n - 1) =
        (2 * (M : ℝ) + 3) * r ^ M := by
      have hcongr : ∑ n ∈ Finset.Ico ((M + 1) ^ 2) ((M + 2) ^ 2), r ^ (Nat.sqrt n - 1) =
          ∑ _n ∈ Finset.Ico ((M + 1) ^ 2) ((M + 2) ^ 2), r ^ M := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Ico] at hn
        have hsq : Nat.sqrt n = M + 1 := by
          have := Nat.le_sqrt.mpr (by simpa [sq] using hn.1)
          have := Nat.sqrt_lt'.mpr (by simpa [sq] using hn.2)
          omega
        rw [hsq, Nat.add_sub_cancel]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard : (M + 2) ^ 2 - (M + 1) ^ 2 = 2 * M + 3 := by zify [hle_sq]; ring
      rw [hcard]; push_cast; ring
    rw [hico]; ring

private lemma summable_pow_sqrt_sub_one {r : ℝ≥0} (hr : r < 1) :
    Summable (fun n : ℕ ↦ (r : ℝ) ^ (Nat.sqrt n - 1)) := by
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr
  have hnorm : ‖(r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg r.coe_nonneg]; exact hr1
  have hs1 : Summable (fun k : ℕ ↦ (2 : ℝ) * ((k : ℝ) * (r : ℝ) ^ k)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun k ↦ by simp).mul_left 2
  have hs : Summable (fun k : ℕ ↦ (2 * (k : ℝ) + 3) * (r : ℝ) ^ k) := by
    simpa [add_mul, mul_assoc] using
      hs1.add ((summable_geometric_of_lt_one r.coe_nonneg hr1).mul_left 3)
  refine summable_of_sum_range_le (c := 1 + ∑' k : ℕ, (2 * (k : ℝ) + 3) * (r : ℝ) ^ k)
    (fun _ ↦ pow_nonneg r.coe_nonneg _) fun N ↦ ?_
  have hle : ∑ n ∈ Finset.range N, (r : ℝ) ^ (Nat.sqrt n - 1) ≤
      ∑ n ∈ Finset.range ((N + 1) ^ 2), (r : ℝ) ^ (Nat.sqrt n - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith))
      fun _ _ _ ↦ pow_nonneg r.coe_nonneg _
  refine hle.trans ?_
  rw [sum_range_sq_pow_sqrt]; gcongr
  exact hs.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity

/-- The singleton iterate sequence `(closedBoundedHutchinsonOp f _)^[n] {x}` is Cauchy. -/
theorem cauchySeq_iterate_singleton {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    CauchySeq (fun n ↦
      (closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X)) :=
  cauchySeq_of_dist_le_of_summable
    (fun n ↦ (r : ℝ) ^ (Nat.sqrt n - 1) * mixedPointRadius f x)
    (fun n ↦ dist_iterate_singleton_succ_sqrt_le hf x n)
    ((summable_pow_sqrt_sub_one hf.lt_one).mul_right (mixedPointRadius f x))

private lemma iterate_closedBoundedHutchinsonOp_eq_closure_iUnion_singletons
    {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMixedIIFSWith r f) (B : ClosedBoundeds X) (n : ℕ) :
    ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] B : Set X) = closure (⋃ x : (B : Set X),
      ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n]
          ({x.val} : ClosedBoundeds X) : Set X)) := by
  let T := closedBoundedHutchinsonOp f hf.isBoundedIFS
  refine Subset.antisymm ?_ ?_
  · rw [closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength]
    refine closure_mono (iUnion₂_subset fun w hw ↦ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, wordMap_mem_iterate_closedBoundedHutchinsonOp hf.isBoundedIFS hw
      (by simp [ClosedBoundeds.singleton_eq])⟩
  · refine closure_minimal (iUnion_subset fun x ↦ ?_) (T^[n] B).isClosed
    refine (mono_closedBoundedHutchinsonOp f hf.isBoundedIFS).iterate n ?_
    change (({x.val} : ClosedBoundeds X) : Set X) ⊆ (B : Set X)
    rw [ClosedBoundeds.singleton_eq, ClosedBoundeds.coe_singleton]
    exact singleton_subset_iff.mpr x.property

variable [CompleteSpace X]

/-- Existence of the pointwise attractor limit of `(closedBoundedHutchinsonOp f _)^[n] {x}` in
`ClosedBoundeds X`. -/
theorem exists_tendsto_iterate_singleton {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    ∃ A : ClosedBoundeds X,
      Tendsto (fun n ↦ (closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X))
        atTop (𝓝 A) :=
  cauchySeq_tendsto_of_complete (cauchySeq_iterate_singleton hf x)

/-- The pointwise attractor $A_x \in CB(X)$ of a mixed IIFS `hf : IsMixedIIFSWith r f` at
seed point `x : X`, defined as the Hausdorff limit of `(closedBoundedHutchinsonOp f _)^[n] {x}`. -/
noncomputable def mixedPointAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) : ClosedBoundeds X :=
  (exists_tendsto_iterate_singleton hf x).choose

lemma mixedPointAttractor_def {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    mixedPointAttractor hf x = (exists_tendsto_iterate_singleton hf x).choose := rfl

/-- The iterates `(closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] {x}` converge in Hausdorff
distance to `Dynamics.mixedPointAttractor hf x`. -/
theorem tendsto_iterate_singleton_mixedPointAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    Tendsto (fun n ↦ (closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X))
      atTop (𝓝 (mixedPointAttractor hf x)) :=
  (exists_tendsto_iterate_singleton hf x).choose_spec

/-- Every pointwise attractor `Dynamics.mixedPointAttractor hf x` is a fixed point of
`Dynamics.closedBoundedHutchinsonOp f hf.isBoundedIFS`. -/
@[simp, grind =]
theorem closedBoundedHutchinsonOp_mixedPointAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    closedBoundedHutchinsonOp f hf.isBoundedIFS (mixedPointAttractor hf x) =
      mixedPointAttractor hf x := by
  have hcont : Continuous (closedBoundedHutchinsonOp f hf.isBoundedIFS) :=
    (lipschitzWith_closedBoundedHutchinsonOp hf.isBoundedIFS hf.lipschitzWith_one).continuous
  exact tendsto_nhds_unique (((hcont.tendsto _).comp
    (tendsto_iterate_singleton_mixedPointAttractor hf x)).congr
    fun n ↦ (Function.iterate_succ_apply' _ n ({x} : ClosedBoundeds X)).symm)
    ((tendsto_iterate_singleton_mixedPointAttractor hf x).comp (tendsto_add_atTop_nat 1))

/-- Independence of `Dynamics.mixedPointAttractor` from the chosen contraction factor `r`. -/
theorem mixedPointAttractor_eq {r₁ r₂ : ℝ≥0} {f : I ⊕ J → X → X}
    (hf₁ : IsMixedIIFSWith r₁ f) (hf₂ : IsMixedIIFSWith r₂ f) (x : X) :
    mixedPointAttractor hf₁ x = mixedPointAttractor hf₂ x :=
  tendsto_nhds_unique (tendsto_iterate_singleton_mixedPointAttractor hf₁ x)
    (tendsto_iterate_singleton_mixedPointAttractor hf₂ x)

/-- Quantitative tail-sum error bound for `(F_S)^[n] {x}` converging to
`mixedPointAttractor hf x`. -/
theorem dist_iterate_singleton_mixedPointAttractor_le {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) (n : ℕ) :
    dist ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X))
      (mixedPointAttractor hf x) ≤
        mixedPointRadius f x * ∑' k : ℕ, (r : ℝ) ^ (Nat.sqrt (n + k) - 1) := by
  let T := closedBoundedHutchinsonOp f hf.isBoundedIFS
  let g : ℕ → ℝ := fun m ↦ (r : ℝ) ^ (Nat.sqrt m - 1)
  have hg_shift : Summable (fun k : ℕ ↦ g (n + k)) :=
    (summable_pow_sqrt_sub_one hf.lt_one).comp_injective (add_right_injective n)
  have hfin : ∀ k : ℕ, dist (T^[n] ({x} : ClosedBoundeds X)) (T^[k + n] ({x} : ClosedBoundeds X)) ≤
      mixedPointRadius f x * ∑' i : ℕ, g (n + i) := fun k ↦ by
    have htri : ∀ j : ℕ,
        dist (T^[n] ({x} : ClosedBoundeds X)) (T^[j + n] ({x} : ClosedBoundeds X)) ≤
          ∑ i ∈ Finset.range j, dist (T^[i + n] ({x} : ClosedBoundeds X))
            (T^[i + 1 + n] ({x} : ClosedBoundeds X)) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, add_right_comm j 1 n]
        exact (dist_triangle _ (T^[j + n] {x}) _).trans (add_le_add ih le_rfl)
    have hstep : ∑ i ∈ Finset.range k, dist (T^[i + n] ({x} : ClosedBoundeds X))
        (T^[i + 1 + n] ({x} : ClosedBoundeds X)) ≤
        ∑ i ∈ Finset.range k, g (n + i) * mixedPointRadius f x := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show i + 1 + n = (i + n) + 1 by omega]
      simpa [g, add_comm n i] using dist_iterate_singleton_succ_sqrt_le hf x (i + n)
    refine (htri k).trans (hstep.trans ?_)
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hg_shift.sum_le_tsum (Finset.range k) fun i _ ↦ pow_nonneg r.coe_nonneg _)
      (mixedPointRadius_nonneg f x)
  exact le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp
    ((tendsto_iterate_singleton_mixedPointAttractor hf x).comp (tendsto_add_atTop_nat n)))
    (Eventually.of_forall hfin)

private lemma tendsto_tsum_pow_sqrt_shift_zero {r : ℝ≥0} (hr : r < 1) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (r : ℝ) ^ (Nat.sqrt (n + k) - 1)) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun m ↦ (r : ℝ) ^ (Nat.sqrt m - 1)
  have hg : Summable g := summable_pow_sqrt_sub_one hr
  have hsub : ∀ n : ℕ,
      ∑' k : ℕ, g (n + k) = (∑' m : ℕ, g m) - ∑ i ∈ Finset.range n, g i := fun n ↦ by
    have := hg.sum_add_tsum_nat_add n
    have : (∑' k : ℕ, g (k + n)) = ∑' k : ℕ, g (n + k) := tsum_congr fun k ↦ by rw [add_comm]
    linarith
  have ht : Tendsto (fun n : ℕ ↦ (∑' m : ℕ, g m) - ∑ i ∈ Finset.range n, g i) atTop
      (𝓝 ((∑' m : ℕ, g m) - (∑' m : ℕ, g m))) :=
    tendsto_const_nhds.sub hg.hasSum.tendsto_sum_nat
  rw [sub_self] at ht; exact ht.congr fun n ↦ (hsub n).symm

/-- Uniform convergence on any bounded set `B ⊆ X` of `(closedBoundedHutchinsonOp f _)^[n] {x}`
to `Dynamics.mixedPointAttractor hf x`. -/
theorem tendstoUniformlyOn_iterate_singleton_mixedPointAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) {B : Set X} (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : X) ↦
        (closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X))
      (mixedPointAttractor hf) atTop B := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto
      (fun n : ℕ ↦ mixedSetRadius f B * ∑' k : ℕ, (r : ℝ) ^ (Nat.sqrt (n + k) - 1))
      atTop (𝓝 0) := by
    simpa using (tendsto_tsum_pow_sqrt_shift_zero hf.lt_one).const_mul (mixedSetRadius f B)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
  rw [dist_comm]
  exact ((dist_iterate_singleton_mixedPointAttractor_le hf x n).trans
    (mul_le_mul_of_nonneg_right (mixedPointRadius_le_mixedSetRadius hf hB hx)
      (tsum_nonneg fun _ ↦ pow_nonneg r.coe_nonneg _))).trans_lt (hN n hn)

/-- Supremum convergence on any bounded set `B ⊆ X` for `(closedBoundedHutchinsonOp f _)^[n] {x}`
to `Dynamics.mixedPointAttractor hf x`. -/
theorem tendsto_iSup_dist_iterate_singleton_mixedPointAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) {B : Set X} (hB : Bornology.IsBounded B) :
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ B,
      dist ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] ({x} : ClosedBoundeds X))
        (mixedPointAttractor hf x)) atTop (𝓝 0) := by
  have htend : Tendsto
      (fun n : ℕ ↦ mixedSetRadius f B * ∑' k : ℕ, (r : ℝ) ^ (Nat.sqrt (n + k) - 1))
      atTop (𝓝 0) := by
    simpa using (tendsto_tsum_pow_sqrt_shift_zero hf.lt_one).const_mul (mixedSetRadius f B)
  refine squeeze_zero (fun n ↦ Real.iSup_nonneg fun x ↦ by
      by_cases hx : x ∈ B <;> simp [hx, dist_nonneg])
    (fun n ↦ Real.iSup_le (fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [ciSup_pos hx]
        exact (dist_iterate_singleton_mixedPointAttractor_le hf x n).trans
          (mul_le_mul_of_nonneg_right (mixedPointRadius_le_mixedSetRadius hf hB hx)
            (tsum_nonneg fun _ ↦ pow_nonneg r.coe_nonneg _))
      · simp only [ciSup_neg hx, Real.sSup_empty]
        exact mul_nonneg (mixedSetRadius_nonneg f B)
          (tsum_nonneg fun _ ↦ pow_nonneg r.coe_nonneg _))
      (mul_nonneg (mixedSetRadius_nonneg f B) (tsum_nonneg fun _ ↦ pow_nonneg r.coe_nonneg _)))
    htend

/-- For any bounded set `B ⊆ X`, the union `⋃ x ∈ B, (mixedPointAttractor hf x : Set X)` is
bounded in `X`. -/
theorem isBounded_iUnion_mixedPointAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) {B : Set X} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (⋃ x ∈ B, (mixedPointAttractor hf x : Set X)) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [Bornology.isBounded_empty]
  obtain ⟨R, hR⟩ := hB.subset_closedBall x₀
  set C : ℝ := mixedSetRadius f B * ∑' k : ℕ, (r : ℝ) ^ (Nat.sqrt (0 + k) - 1)
  refine (isBounded_closedBall (x := x₀) (r := C + 1 + R)).subset ?_
  rintro y hy; simp only [mem_iUnion, exists_prop] at hy; rcases hy with ⟨x, hx, hyx⟩
  have hdist : dist ((closedBoundedHutchinsonOp f hf.isBoundedIFS)^[0] ({x} : ClosedBoundeds X))
      (mixedPointAttractor hf x) < C + 1 :=
    (dist_iterate_singleton_mixedPointAttractor_le hf x 0).trans_lt (by
      have htsum : 0 ≤ ∑' k : ℕ, (r : ℝ) ^ (Nat.sqrt (0 + k) - 1) :=
        tsum_nonneg fun _ ↦ pow_nonneg r.coe_nonneg _
      have := mul_le_mul_of_nonneg_right (mixedPointRadius_le_mixedSetRadius hf hB hx) htsum
      linarith)
  rw [Function.iterate_zero_apply, ClosedBoundeds.dist_eq] at hdist
  obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyx
    (by rwa [Metric.hausdorffDist_comm])
    ((mixedPointAttractor hf x).hausdorffEDist_ne_top ({x} : ClosedBoundeds X))
  have hzx : z = x := by simpa [ClosedBoundeds.coe_singleton, ClosedBoundeds.singleton_eq] using hz
  subst hzx; rw [mem_closedBall]
  exact (dist_triangle y z x₀).trans (by linarith [mem_closedBall.mp (hR hx)])

/-- The closed-bounded attractor $A_B \in CB(X)$ associated with a seed `B : ClosedBoundeds X`
under a mixed orbital IIFS `hf`, defined as the closure of the union of pointwise attractors
`closure (⋃ x ∈ B, mixedPointAttractor hf x)`. -/
noncomputable def mixedAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (B : ClosedBoundeds X) : ClosedBoundeds X where
  carrier := closure (⋃ x ∈ (B : Set X), (mixedPointAttractor hf x : Set X))
  isClosedBounded' :=
    let ⟨x₀, hx₀⟩ := B.nonempty; let ⟨y₀, hy₀⟩ := (mixedPointAttractor hf x₀).nonempty
    isClosedBounded_iff.mpr ⟨⟨y₀, subset_closure (mem_iUnion₂.mpr ⟨x₀, hx₀, hy₀⟩)⟩,
      isClosed_closure, (isBounded_iUnion_mixedPointAttractor hf B.isBounded).closure⟩

lemma mixedAttractor_def {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (B : ClosedBoundeds X) :
    (mixedAttractor hf B : Set X) =
      closure (⋃ x ∈ (B : Set X), (mixedPointAttractor hf x : Set X)) := rfl

/-- Explicit union-of-point-attractors representation of `Dynamics.mixedAttractor`. -/
theorem mixedAttractor_eq_closure_iUnion {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (B : ClosedBoundeds X) :
    (mixedAttractor hf B : Set X) =
      closure (⋃ x ∈ (B : Set X), (mixedPointAttractor hf x : Set X)) := rfl

/-- Monotonicity of `Dynamics.mixedAttractor` with respect to set inclusion. -/
theorem mixedAttractor_mono {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) : Monotone (mixedAttractor hf) := fun _ _ hAB ↦
  closure_mono (iUnion₂_subset fun _ hx ↦
    subset_biUnion_of_mem (u := fun y ↦ (mixedPointAttractor hf y : Set X)) (hAB hx))

/-- On a singleton `{x}`, `Dynamics.mixedAttractor hf {x}` coincides with
`Dynamics.mixedPointAttractor hf x`. -/
theorem mixedAttractor_singleton {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (x : X) :
    mixedAttractor hf ({x} : ClosedBoundeds X) = mixedPointAttractor hf x := by
  refine ClosedBoundeds.coe_injective ?_
  rw [mixedAttractor_eq_closure_iUnion]
  have hU : (⋃ y ∈ (({x} : ClosedBoundeds X) : Set X), (mixedPointAttractor hf y : Set X)) =
      (mixedPointAttractor hf x : Set X) := by
    ext z; simp [ClosedBoundeds.coe_singleton, ClosedBoundeds.singleton_eq]
  rw [hU]; exact (mixedPointAttractor hf x).isClosed.closure_eq

/-- Weakly Picard convergence: for every `B : ClosedBoundeds X`, the iterates
`(closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] B` converge in Hausdorff distance to
`Dynamics.mixedAttractor hf B`. -/
theorem tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (B : ClosedBoundeds X) :
    Tendsto (fun n ↦ (closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] B)
      atTop (𝓝 (mixedAttractor hf B)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  let T := closedBoundedHutchinsonOp f hf.isBoundedIFS
  have htend : Tendsto
      (fun n : ℕ ↦ mixedSetRadius f (B : Set X) * ∑' k : ℕ, (r : ℝ) ^ (Nat.sqrt (n + k) - 1))
      atTop (𝓝 0) := by
    simpa using
      (tendsto_tsum_pow_sqrt_shift_zero hf.lt_one).const_mul (mixedSetRadius f (B : Set X))
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) htend
  have hB_iUnion : (⋃ x ∈ (B : Set X), (mixedPointAttractor hf x : Set X)) =
      ⋃ x : (B : Set X), (mixedPointAttractor hf x.val : Set X) := by ext y; simp
  have hAbdd : Bornology.IsBounded
      (⋃ x : (B : Set X), (T^[n] ({x.val} : ClosedBoundeds X) : Set X)) := by
    refine (T^[n] B).isBounded.subset (iUnion_subset fun x ↦ ?_)
    refine (mono_closedBoundedHutchinsonOp f hf.isBoundedIFS).iterate n ?_
    change (({x.val} : ClosedBoundeds X) : Set X) ⊆ (B : Set X)
    rw [ClosedBoundeds.singleton_eq, ClosedBoundeds.coe_singleton]
    exact singleton_subset_iff.mpr x.property
  have hBbdd : Bornology.IsBounded (⋃ x : (B : Set X), (mixedPointAttractor hf x.val : Set X)) := by
    rw [← hB_iUnion]; exact isBounded_iUnion_mixedPointAttractor hf B.isBounded
  have hle_iUnion : dist (T^[n] B) (mixedAttractor hf B) ≤
      ⨆ x : (B : Set X), dist (T^[n] ({x.val} : ClosedBoundeds X))
          (mixedPointAttractor hf x.val) := by
    rw [ClosedBoundeds.dist_eq, mixedAttractor_eq_closure_iUnion, hB_iUnion,
      iterate_closedBoundedHutchinsonOp_eq_closure_iUnion_singletons hf B n,
      Metric.hausdorffDist_closure]
    exact Metric.ClosedBoundeds.hausdorffDist_iUnion_le hAbdd hBbdd
  have hne : Nonempty (B : Set X) := B.nonempty.to_subtype
  refine hle_iUnion.trans (ciSup_le fun x ↦ ?_)
  exact (dist_iterate_singleton_mixedPointAttractor_le hf x.val n).trans
    (mul_le_mul_of_nonneg_right (mixedPointRadius_le_mixedSetRadius hf B.isBounded x.property)
      (tsum_nonneg fun _ ↦ pow_nonneg r.coe_nonneg _))

/-- Every set attractor `Dynamics.mixedAttractor hf B` is a fixed point of
`Dynamics.closedBoundedHutchinsonOp f hf.isBoundedIFS`. -/
@[simp, grind =]
theorem closedBoundedHutchinsonOp_mixedAttractor {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMixedIIFSWith r f) (B : ClosedBoundeds X) :
    closedBoundedHutchinsonOp f hf.isBoundedIFS (mixedAttractor hf B) = mixedAttractor hf B := by
  have hcont : Continuous (closedBoundedHutchinsonOp f hf.isBoundedIFS) :=
    (lipschitzWith_closedBoundedHutchinsonOp hf.isBoundedIFS hf.lipschitzWith_one).continuous
  exact tendsto_nhds_unique (((hcont.tendsto _).comp
    (tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor hf B)).congr
    fun n ↦ (Function.iterate_succ_apply' _ n B).symm)
    ((tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor hf B).comp
      (tendsto_add_atTop_nat 1))

/-- Uniqueness of the orbit limit `Dynamics.mixedAttractor hf B` along iterates starting from `B`.
-/
theorem eq_mixedAttractor_of_tendsto {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMixedIIFSWith r f)
    {B A : ClosedBoundeds X}
    (hA : Tendsto (fun n ↦ (closedBoundedHutchinsonOp f hf.isBoundedIFS)^[n] B) atTop (𝓝 A)) :
    A = mixedAttractor hf B :=
  tendsto_nhds_unique hA (tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor hf B)

/-- Independence of `Dynamics.mixedAttractor` from the chosen contraction factor `r`. -/
theorem mixedAttractor_eq {r₁ r₂ : ℝ≥0} {f : I ⊕ J → X → X}
    (hf₁ : IsMixedIIFSWith r₁ f) (hf₂ : IsMixedIIFSWith r₂ f) (B : ClosedBoundeds X) :
    mixedAttractor hf₁ B = mixedAttractor hf₂ B :=
  tendsto_nhds_unique (tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor hf₁ B)
    (tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor hf₂ B)

end WeaklyPicardConvergence

section ConcreteWitnesses

open Set Filter Metric
open scoped NNReal Topology

/-- A concrete infinite-index mixed orbital IFS on $\mathbb{R} \times \mathbb{R}$: left branches
`i ↦ (x / 2 + 1 / (i + 1), y / 2)` contract globally by `1 / 2`, while right branches
`j ↦ (x / 2 + 1 / (j + 1), y)` are globally `1`-Lipschitz and `(1 / 2)`-Lipschitz along every
right point orbit. -/
noncomputable def mixedShiftSplitIFS (k : ℕ ⊕ ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  match k with
  | .inl i => (p.1 / 2 + 1 / ((i : ℝ) + 1), p.2 / 2)
  | .inr j => (p.1 / 2 + 1 / ((j : ℝ) + 1), p.2)

lemma mixedShiftSplitIFS_def (k : ℕ ⊕ ℕ) (p : ℝ × ℝ) :
    mixedShiftSplitIFS k p = match k with
      | .inl i => (p.1 / 2 + 1 / ((i : ℝ) + 1), p.2 / 2)
      | .inr j => (p.1 / 2 + 1 / ((j : ℝ) + 1), p.2) := rfl
@[simp, grind =] lemma mixedShiftSplitIFS_inl (i : ℕ) (p : ℝ × ℝ) :
    mixedShiftSplitIFS (.inl i) p = (p.1 / 2 + 1 / ((i : ℝ) + 1), p.2 / 2) := rfl
@[simp, grind =] lemma mixedShiftSplitIFS_inr (j : ℕ) (p : ℝ × ℝ) :
    mixedShiftSplitIFS (.inr j) p = (p.1 / 2 + 1 / ((j : ℝ) + 1), p.2) := rfl

private lemma abs_half_shift_sub (a b c : ℝ) :
    |(a / 2 + c) - (b / 2 + c)| = ((1 / 2 : ℝ≥0) : ℝ) * |a - b| := by
  rw [show a / 2 + c - (b / 2 + c) = (1 / 2 : ℝ) * (a - b) by ring, abs_mul,
    abs_of_nonneg (by positivity)]; norm_num

private lemma lipschitzWith_mixedShiftSplitIFS_inl (i : ℕ) :
    LipschitzWith (1 / 2 : ℝ≥0) (mixedShiftSplitIFS (.inl i)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq, mixedShiftSplitIFS_inl, mixedShiftSplitIFS_inl]
  simp only [Real.dist_eq, abs_half_shift_sub]
  have h2 : |p.2 / 2 - q.2 / 2| = ((1 / 2 : ℝ≥0) : ℝ) * |p.2 - q.2| := by
    simpa using abs_half_shift_sub p.2 q.2 0
  rw [h2, ← mul_max_of_nonneg _ _ (by positivity)]

private lemma lipschitzWith_mixedShiftSplitIFS_one (k : ℕ ⊕ ℕ) :
    LipschitzWith 1 (mixedShiftSplitIFS k) := by
  cases k with
  | inl i => exact (lipschitzWith_mixedShiftSplitIFS_inl i).weaken (by norm_num)
  | inr j =>
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Prod.dist_eq, Prod.dist_eq, mixedShiftSplitIFS_inr, mixedShiftSplitIFS_inr]
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_half_shift_sub]
    exact max_le ((by norm_num; linarith [abs_nonneg (p.1 - q.1)] :
      ((1 / 2 : ℝ≥0) : ℝ) * |p.1 - q.1| ≤ |p.1 - q.1|).trans (le_max_left _ _)) (le_max_right _ _)

/-- Positive witness: `Dynamics.mixedShiftSplitIFS` is a mixed orbital IIFS on
$\mathbb{R} \times \mathbb{R}$ with contraction factor `1 / 2`. -/
theorem isMixedIIFSWith_mixedShiftSplitIFS :
    IsMixedIIFSWith (1 / 2 : ℝ≥0) mixedShiftSplitIFS := by
  have hbdd : IsBoundedIFS mixedShiftSplitIFS := by
    rw [isBoundedIFS_iff_isBounded_range_eval ⟨1, lipschitzWith_mixedShiftSplitIFS_one⟩ (0, 0)]
    refine ((isBounded_Icc (0 : ℝ) 1).prod (isBounded_Icc (0 : ℝ) 0)).subset ?_
    rintro _ ⟨k, rfl⟩
    cases k with
    | inl i =>
      simp only [mixedShiftSplitIFS_inl, zero_div, zero_add, mem_prod, mem_Icc]
      exact ⟨⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by positivity)⟩, le_rfl, le_rfl⟩
    | inr j =>
      simp only [mixedShiftSplitIFS_inr, zero_div, zero_add, mem_prod, mem_Icc]
      exact ⟨⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (by positivity)⟩, le_rfl, le_rfl⟩
  refine ⟨hbdd, by norm_num, lipschitzWith_mixedShiftSplitIFS_one,
    lipschitzWith_mixedShiftSplitIFS_inl, fun p j ↦ ?_⟩
  have hword : ∀ (w : Word ℕ) (y : ℝ × ℝ),
      (wordMap (mixedShiftSplitIFS ∘ Sum.inr) w y).2 = y.2 := fun w y ↦ by
    induction w with | nil => rfl | cons _ _ ih => simp [Function.comp_apply, ih]
  have hinv : ∀ q ∈ closure (ifsPointOrbit (mixedShiftSplitIFS ∘ Sum.inr) p), q.2 = p.2 :=
    closure_minimal (fun q hq ↦ by
      rcases mem_ifsOrbit_iff.mp hq with ⟨n, hqn⟩
      refine closure_minimal (iUnion₂_subset fun w _ ↦ ?_)
        (isClosed_eq continuous_snd continuous_const) hqn
      rintro _ ⟨y, rfl, rfl⟩; exact hword w y) (isClosed_eq continuous_snd continuous_const)
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq, mixedShiftSplitIFS_inr, mixedShiftSplitIFS_inr]
  simp only [Real.dist_eq, hinv a ha, hinv b hb, sub_self, abs_zero, abs_half_shift_sub]
  rw [max_eq_left (by positivity), max_eq_left (by positivity)]

theorem isMixedIIFS_mixedShiftSplitIFS : IsMixedIIFS mixedShiftSplitIFS :=
  isMixedIIFSWith_mixedShiftSplitIFS.isMixedIIFS

/-- Separation witness: `Dynamics.mixedShiftSplitIFS` is not globally hyperbolic. -/
theorem not_isHyperbolicIFS_mixedShiftSplitIFS : ¬ IsHyperbolicIFS mixedShiftSplitIFS := by
  rintro ⟨r, hr, hLip⟩
  have h := (hLip (.inr 0)).dist_le_mul (0, 0) (0, 1)
  have hd : dist (mixedShiftSplitIFS (.inr 0) (0, 0)) (mixedShiftSplitIFS (.inr 0) (0, 1)) = 1 := by
    rw [Prod.dist_eq, mixedShiftSplitIFS_inr, mixedShiftSplitIFS_inr, Real.dist_eq, Real.dist_eq]
    norm_num
  have hd0 : dist ((0, 0) : ℝ × ℝ) (0, 1) = 1 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  rw [hd, hd0, mul_one] at h; linarith [NNReal.coe_lt_one.mpr hr]

/-- Genuine Weakly Picard witness: for `Dynamics.mixedShiftSplitIFS`, different initial seeds
produce distinct pointwise attractors:
`mixedPointAttractor _ (0, 0) ≠ mixedPointAttractor _ (0, 1)`. -/
theorem mixedPointAttractor_mixedShiftSplitIFS_ne :
    mixedPointAttractor isMixedIIFSWith_mixedShiftSplitIFS (0, 0) ≠
      mixedPointAttractor isMixedIIFSWith_mixedShiftSplitIFS (0, 1) := by
  let T := closedBoundedHutchinsonOp mixedShiftSplitIFS
    isMixedIIFSWith_mixedShiftSplitIFS.isBoundedIFS
  have h0_sub : ∀ n : ℕ, (T^[n] ({(0, 0)} : ClosedBoundeds (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      {q : ℝ × ℝ | q.2 = 0} := fun n ↦ by
    induction n with
    | zero => simp [ClosedBoundeds.coe_singleton, ClosedBoundeds.singleton_eq]
    | succ n ih =>
      rw [Function.iterate_succ_apply', coe_closedBoundedHutchinsonOp]
      refine closure_minimal (iUnion_subset fun k ↦ ?_)
        (isClosed_eq continuous_snd continuous_const)
      rintro _ ⟨q, hq, rfl⟩; have hq2 : q.2 = 0 := ih hq
      cases k with
      | inl i => simp [mixedShiftSplitIFS_inl, hq2]
      | inr j => simp [mixedShiftSplitIFS_inr, hq2]
  have h0_mem : ∀ q ∈ mixedPointAttractor isMixedIIFSWith_mixedShiftSplitIFS (0, 0),
      q.2 = 0 := fun q hq ↦ by
    obtain ⟨u, hu_mem, hu_tend⟩ := (ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto
      (tendsto_iterate_singleton_mixedPointAttractor isMixedIIFSWith_mixedShiftSplitIFS
        (0, 0))).mp hq
    exact tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hu_tend)
      (tendsto_const_nhds.congr fun n ↦ (h0_sub n (hu_mem n)).symm)
  have h1_traj : ∀ n : ℕ,
      wordMap mixedShiftSplitIFS (List.replicate n (.inr 0)) (0, 1) =
        (2 - 2 / (2 : ℝ) ^ n, 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, wordMap_cons, Function.comp_apply, ih, mixedShiftSplitIFS_inr]
      ext <;> simp only [Nat.cast_zero, zero_add, div_one]
      rw [pow_succ]; field_simp; ring
  have h1_mem_21 : ((2 : ℝ), (1 : ℝ)) ∈
      mixedPointAttractor isMixedIIFSWith_mixedShiftSplitIFS (0, 1) := by
    refine (ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto
      (tendsto_iterate_singleton_mixedPointAttractor isMixedIIFSWith_mixedShiftSplitIFS
        (0, 1))).mpr ?_
    refine ⟨fun n ↦ wordMap mixedShiftSplitIFS (List.replicate n (.inr 0)) (0, 1), fun n ↦ ?_, ?_⟩
    · exact wordMap_mem_iterate_closedBoundedHutchinsonOp
        isMixedIIFSWith_mixedShiftSplitIFS.isBoundedIFS (by simp)
        (by simp [ClosedBoundeds.singleton_eq])
    · have htend1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) - 2 / (2 : ℝ) ^ n) atTop (𝓝 2) := by
        have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
        simpa [one_div, div_eq_mul_inv] using tendsto_const_nhds.sub hpow
      exact (htend1.prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ)))).congr fun n ↦
        (h1_traj n).symm
  intro heq; have hbad := h0_mem (2, 1) (heq ▸ h1_mem_21); norm_num at hbad

end ConcreteWitnesses

end Dynamics
