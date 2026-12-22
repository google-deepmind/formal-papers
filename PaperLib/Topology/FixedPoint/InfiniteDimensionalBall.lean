module

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Closed-Ball Fixed-Point and Sphere-Retraction Characterizations of Finite Dimensionality

This module establishes the Dugundji–Klee theorem on the failure of Brouwer's fixed-point theorem
for closed balls of positive radius in infinite-dimensional real normed spaces (without assuming
completeness), the Benyamini–Sternfeld continuous retraction of the closed unit ball onto the unit
sphere in infinite dimensions, and exact characterizations of `FiniteDimensional ℝ E` via the
closed-ball fixed-point property and the non-existence of unit-sphere retractions:

1. **Riesz unit-sphere sequences** (`Metric.rieszSphereSeq`): recursive construction of a sequence
   on the unit sphere of an infinite-dimensional real normed space whose $n$-th term lies at
   distance at least $3/4$ from the linear span of the preceding terms.
2. **Piecewise-linear half-line closed embeddings** (`Metric.rieszHalfLine`): $2$-Lipschitz
   piecewise-linear curve mapping $[0, \infty)$ into the closed unit ball with quantitative
   chord-arc lower bound $\frac{3}{20} \min(|t_2 - t_1|, 1) \le \|\gamma(t_2) - \gamma(t_1)\|$,
   yielding a uniform and closed topological embedding $[0, \infty) \hookrightarrow E$ without
   completeness of $E$.
3. **Dugundji–Klee fixed-point-free self-maps**: continuous extension of the inverse parameter map
   from the closed half-line image to the closed unit ball via
   `TopologicalSpace.dugundji_extension_of_convex` followed by unit shift $t \mapsto t + 1$,
   extended to arbitrary closed balls of positive radius by affine rescaling.
4. **Unit-sphere retractions and characterizations of `FiniteDimensional ℝ E`**: continuous
   retraction of `Metric.closedBall (0 : E) 1` onto `Metric.sphere (0 : E) 1` from any
   fixed-point-free self-map, and equivalence of `FiniteDimensional ℝ E` with both the closed-ball
   fixed-point property (via Brouwer's fixed-point theorem) and the non-retractability of the
   closed unit ball onto its boundary sphere, illustrated on `lp (fun _ : ℕ ↦ ℝ) ⊤` and
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Metric.rieszSphereSeq`, `Metric.norm_rieszSphereSeq`,
  `Metric.le_norm_rieszSphereSeq_sub_of_mem_span`: Riesz unit-sphere sequence.
- `Metric.rieszHalfLine`, `Metric.rieszHalfLine_mem_closedBall`,
  `Metric.lipschitzWith_rieszHalfLine`, `Metric.continuous_rieszHalfLine`,
  `Metric.min_sub_le_norm_rieszHalfLine_sub`, `Metric.isUniformEmbedding_rieszHalfLine_restrict`,
  `Metric.isClosedEmbedding_rieszHalfLine_restrict`: piecewise-linear half-line, chord-arc bound,
  and closed embedding on $[0, \infty)$.
- `Metric.exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional`,
  `Metric.exists_continuousMap_closedBall_no_fixedPt_of_infiniteDimensional`: Dugundji–Klee
  fixed-point-free continuous self-maps of closed balls of positive radius.
- `Metric.closedBallSphereRetraction`,
  `Metric.isSubsetRetract_closedBall_sphere_of_infiniteDimensional`,
  `Metric.isSubsetRetract_sphere_of_infiniteDimensional`,
  `Metric.forall_exists_isFixedPt_unitClosedBall_iff_finiteDimensional`,
  `Metric.forall_exists_isFixedPt_closedBall_iff_finiteDimensional`,
  `Metric.not_isSubsetRetract_closedBall_sphere_iff_finiteDimensional`,
  `Metric.not_isSubsetRetract_sphere_iff_finiteDimensional`: unit-sphere retractions and exact
  characterizations of `FiniteDimensional ℝ E`.
- `Metric.not_finiteDimensional_lp_nat_top`,
  `Metric.exists_continuousMap_unitClosedBall_lp_top_no_fixedPt`,
  `Metric.isSubsetRetract_closedBall_sphere_lp_top`,
  `Metric.forall_exists_isFixedPt_unitClosedBall_euclideanSpace_fin_two`,
  `Metric.not_isSubsetRetract_closedBall_sphere_euclideanSpace_fin_two`: concrete examples in
  $\ell^\infty(\mathbb{N}, \mathbb{R})$ and $\mathbb{R}^2$.

## References

* Nguyen Nang Thieu, Nguyen Dong Yen, *The Hartman-Stampacchia Theorem and the Maximum
  Displacements of Nonvanishing Continuous Vector-Valued Functions*, arXiv:2502.00746 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace Metric

/-! ### 1. Riesz Unit-Sphere Sequence -/

section RieszSphereSeq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_riesz_unit_vector_of_finite (hE : ¬ FiniteDimensional ℝ E)
    {s : Set E} (hs : s.Finite) :
    ∃ x ∉ Submodule.span ℝ s,
      ‖x‖ = 1 ∧ ∀ v ∈ Submodule.span ℝ s, (3 / 4 : ℝ) ≤ ‖x - v‖ := by
  let F : Subspace ℝ E := Submodule.span ℝ s
  have hF_fd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ hs
  have hF_prop : ∃ x : E, x ∉ F := by
    by_contra! hall
    have htop : F = ⊤ := Submodule.eq_top_iff'.mpr hall
    rw [htop] at hF_fd
    exact hE (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℝ) (M := E)))
  exact riesz_lemma_of_lt_one (𝕜 := ℝ) F.isClosed_of_finiteDimensional hF_prop (by norm_num)

private noncomputable def rieszSphereStep (hE : ¬ FiniteDimensional ℝ E) (n : ℕ)
    (prev : (m : ℕ) → m < n → E) : E :=
  have : Finite (Set.Iio n) := (Set.finite_Iio n).to_subtype
  (exists_riesz_unit_vector_of_finite hE
    (Set.finite_range fun i : Set.Iio n ↦ prev i.val i.property)).choose

private lemma rieszSphereStep_spec (hE : ¬ FiniteDimensional ℝ E) (n : ℕ)
    (prev : (m : ℕ) → m < n → E) :
    rieszSphereStep hE n prev ∉
        Submodule.span ℝ (Set.range fun i : Set.Iio n ↦ prev i.val i.property) ∧
      ‖rieszSphereStep hE n prev‖ = 1 ∧
      ∀ v ∈ Submodule.span ℝ (Set.range fun i : Set.Iio n ↦ prev i.val i.property),
        (3 / 4 : ℝ) ≤ ‖rieszSphereStep hE n prev - v‖ := by
  have : Finite (Set.Iio n) := (Set.finite_Iio n).to_subtype
  exact (exists_riesz_unit_vector_of_finite hE
    (Set.finite_range fun i : Set.Iio n ↦ prev i.val i.property)).choose_spec

/-- Recursive Riesz unit-sphere sequence in an infinite-dimensional real normed space $E$: at each
stage $n \in \mathbb{N}$, `rieszSphereSeq hE n` is a unit vector at distance at least $3/4$ from
the finite-dimensional closed subspace $\mathrm{span}_{\mathbb{R}}\{\text{rieszSphereSeq } k : k <
n\}$. -/
noncomputable def rieszSphereSeq (hE : ¬ FiniteDimensional ℝ E) : ℕ → E :=
  WellFounded.fix Nat.lt_wfRel.wf (rieszSphereStep hE)

private lemma rieszSphereSeq_eq_step (hE : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    rieszSphereSeq hE n = rieszSphereStep hE n (fun m _ ↦ rieszSphereSeq hE m) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (rieszSphereStep hE) n

/-- Every vector in `Metric.rieszSphereSeq` has norm $1$. -/
@[simp, grind =]
theorem norm_rieszSphereSeq (hE : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    ‖rieszSphereSeq hE n‖ = 1 := by
  rw [rieszSphereSeq_eq_step]; exact (rieszSphereStep_spec hE n _).2.1

/-- Every vector in `Metric.rieszSphereSeq` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem rieszSphereSeq_mem_sphere (hE : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    rieszSphereSeq hE n ∈ Metric.sphere (0 : E) 1 := by simp

/-- Every vector in `Metric.rieszSphereSeq` lies in the closed unit ball `Metric.closedBall 0 1`. -/
theorem rieszSphereSeq_mem_closedBall (hE : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    rieszSphereSeq hE n ∈ Metric.closedBall (0 : E) 1 :=
  Metric.sphere_subset_closedBall (rieszSphereSeq_mem_sphere hE n)

/-- For every $n \in \mathbb{N}$, `rieszSphereSeq hE n` does not belong to the real linear span of
its predecessors `{rieszSphereSeq hE k | k < n}`. -/
theorem rieszSphereSeq_notMem_span (hE : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    rieszSphereSeq hE n ∉ Submodule.span ℝ (rieszSphereSeq hE '' Set.Iio n) := by
  rw [Set.image_eq_range, rieszSphereSeq_eq_step]
  exact (rieszSphereStep_spec hE n (fun m _ ↦ rieszSphereSeq hE m)).1

/-- Riesz separation estimate: `rieszSphereSeq hE n` has distance at least $3/4$ from every vector
in $\mathrm{span}_{\mathbb{R}}(\mathrm{rieszSphereSeq}(hE)(\{k : k < n\}))$. -/
theorem le_norm_rieszSphereSeq_sub_of_mem_span (hE : ¬ FiniteDimensional ℝ E) {n : ℕ} {v : E}
    (hv : v ∈ Submodule.span ℝ (rieszSphereSeq hE '' Set.Iio n)) :
    (3 / 4 : ℝ) ≤ ‖rieszSphereSeq hE n - v‖ := by
  rw [Set.image_eq_range] at hv; rw [rieszSphereSeq_eq_step]
  exact (rieszSphereStep_spec hE n (fun m _ ↦ rieszSphereSeq hE m)).2.2 v hv

/-- Scaled Riesz separation estimate: for every scalar $c \in \mathbb{R}$ and every vector $v$ in
the span of `{rieszSphereSeq hE k | k < n}`, one has
$\frac{3}{4} |c| \le \|c \cdot \mathrm{rieszSphereSeq}(hE, n) - v\|$. -/
theorem le_norm_smul_rieszSphereSeq_sub_of_mem_span (hE : ¬ FiniteDimensional ℝ E) {n : ℕ}
    (c : ℝ) {v : E} (hv : v ∈ Submodule.span ℝ (rieszSphereSeq hE '' Set.Iio n)) :
    (3 / 4 : ℝ) * |c| ≤ ‖c • rieszSphereSeq hE n - v‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hdist := le_norm_rieszSphereSeq_sub_of_mem_span hE (Submodule.smul_mem _ c⁻¹ hv)
    have h_eq : c • rieszSphereSeq hE n - v = c • (rieszSphereSeq hE n - c⁻¹ • v) := by
      rw [smul_sub, smul_inv_smul₀ hc]
    rw [h_eq, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left hdist (abs_nonneg c)

/-- Distinct terms of `Metric.rieszSphereSeq` are separated in norm by at least $3/4$. -/
theorem pairwise_le_norm_rieszSphereSeq_sub (hE : ¬ FiniteDimensional ℝ E) :
    Pairwise fun m n ↦ (3 / 4 : ℝ) ≤ ‖rieszSphereSeq hE m - rieszSphereSeq hE n‖ := by
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [norm_sub_rev]
    exact le_norm_rieszSphereSeq_sub_of_mem_span hE (Submodule.subset_span ⟨m, hlt, rfl⟩)
  · exact absurd rfl hmn
  · exact le_norm_rieszSphereSeq_sub_of_mem_span hE (Submodule.subset_span ⟨n, hgt, rfl⟩)

/-- The sequence `Metric.rieszSphereSeq` is injective. -/
theorem rieszSphereSeq_injective (hE : ¬ FiniteDimensional ℝ E) :
    Function.Injective (rieszSphereSeq hE) := by
  intro m n hmn; by_contra hne
  have hsep : (3 / 4 : ℝ) ≤ ‖rieszSphereSeq hE m - rieszSphereSeq hE n‖ :=
    pairwise_le_norm_rieszSphereSeq_sub hE hne
  rw [hmn, sub_self, norm_zero] at hsep; linarith

end RieszSphereSeq

/-! ### 2. Piecewise-Linear Riesz Half-Line and Closed Embedding -/

section RieszHalfLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise-linear curve $\gamma : \mathbb{R} \to E$ interpolating the Riesz unit-sphere sequence
`Metric.rieszSphereSeq hE` on $[0, \infty)$ and constant at `rieszSphereSeq hE 0` on
$(-\infty, 0]$. -/
noncomputable def rieszHalfLine (hE : ¬ FiniteDimensional ℝ E) (t : ℝ) : E :=
  if t ≤ 0 then rieszSphereSeq hE 0
  else (1 - (t - ⌊t⌋₊)) • rieszSphereSeq hE ⌊t⌋₊ +
    (t - ⌊t⌋₊) • rieszSphereSeq hE (⌊t⌋₊ + 1)

/-- Definitional unfolding of `Metric.rieszHalfLine`. -/
theorem rieszHalfLine_def (hE : ¬ FiniteDimensional ℝ E) (t : ℝ) :
    rieszHalfLine hE t =
      if t ≤ 0 then rieszSphereSeq hE 0
      else (1 - (t - ⌊t⌋₊)) • rieszSphereSeq hE ⌊t⌋₊ +
        (t - ⌊t⌋₊) • rieszSphereSeq hE (⌊t⌋₊ + 1) := by
  rfl

/-- On $(-\infty, 0]$, `Metric.rieszHalfLine` takes the constant value `rieszSphereSeq hE 0`. -/
theorem rieszHalfLine_of_nonpos (hE : ¬ FiniteDimensional ℝ E) {t : ℝ} (ht : t ≤ 0) :
    rieszHalfLine hE t = rieszSphereSeq hE 0 :=
  ite_eq_left ht

/-- On $[0, \infty)$, `Metric.rieszHalfLine` linearly interpolates between `rieszSphereSeq hE ⌊t⌋₊`
and `rieszSphereSeq hE (⌊t⌋₊ + 1)`. -/
theorem rieszHalfLine_of_nonneg (hE : ¬ FiniteDimensional ℝ E) {t : ℝ} (ht : 0 ≤ t) :
    rieszHalfLine hE t =
      (1 - (t - ⌊t⌋₊)) • rieszSphereSeq hE ⌊t⌋₊ +
        (t - ⌊t⌋₊) • rieszSphereSeq hE (⌊t⌋₊ + 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [rieszHalfLine]
  · exact ite_eq_right (not_le.mpr hpos)

/-- At $t = 0$, `Metric.rieszHalfLine` evaluates to `rieszSphereSeq hE 0`. -/
@[simp, grind =]
theorem rieszHalfLine_zero (hE : ¬ FiniteDimensional ℝ E) :
    rieszHalfLine hE 0 = rieszSphereSeq hE 0 :=
  rieszHalfLine_of_nonpos hE le_rfl

/-- At every $n \in \mathbb{N}$, `Metric.rieszHalfLine` evaluates to `rieszSphereSeq hE n`. -/
@[simp, grind =]
theorem rieszHalfLine_natCast (hE : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    rieszHalfLine hE n = rieszSphereSeq hE n := by
  rw [rieszHalfLine_of_nonneg hE (Nat.cast_nonneg n), Nat.floor_natCast, sub_self, sub_zero,
    one_smul, zero_smul, add_zero]

/-- Affine segment representation of `Metric.rieszHalfLine` on $[n, n + 1]$ (including both
endpoints). -/
theorem rieszHalfLine_eq_of_mem_Icc (hE : ¬ FiniteDimensional ℝ E) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) (n + 1)) :
    rieszHalfLine hE t =
      (1 - (t - n)) • rieszSphereSeq hE n + (t - n) • rieszSphereSeq hE (n + 1) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
    rw [← hcast, rieszHalfLine_natCast, hcast, add_sub_cancel_left, sub_self, zero_smul, one_smul,
      zero_add]
  · have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1
    have hfl : ⌊t⌋₊ = n := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, hlt⟩
    rw [rieszHalfLine_of_nonneg hE ht0, hfl]

private lemma rieszHalfLine_sub_of_mem_Icc (hE : ¬ FiniteDimensional ℝ E) {n : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) (hy : y ∈ Set.Icc (n : ℝ) (n + 1)) :
    rieszHalfLine hE y - rieszHalfLine hE x =
      (y - x) • (rieszSphereSeq hE (n + 1) - rieszSphereSeq hE n) := by
  rw [rieszHalfLine_eq_of_mem_Icc hE hx, rieszHalfLine_eq_of_mem_Icc hE hy]
  have hlin (s : ℝ) : (1 - s) • rieszSphereSeq hE n + s • rieszSphereSeq hE (n + 1) =
      rieszSphereSeq hE n + s • (rieszSphereSeq hE (n + 1) - rieszSphereSeq hE n) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hlin (y - n), hlin (x - n), add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]

/-- Every point of `Metric.rieszHalfLine` lies in the closed unit ball `Metric.closedBall 0 1`. -/
theorem rieszHalfLine_mem_closedBall (hE : ¬ FiniteDimensional ℝ E) (t : ℝ) :
    rieszHalfLine hE t ∈ Metric.closedBall (0 : E) 1 := by
  by_cases ht : t ≤ 0
  · rw [rieszHalfLine_of_nonpos hE ht]
    exact rieszSphereSeq_mem_closedBall hE 0
  · have ht0 : 0 ≤ t := le_of_not_ge ht
    rw [rieszHalfLine_of_nonneg hE ht0]
    have hs0 : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.mpr (Nat.floor_le ht0)
    have hs1 : 0 ≤ 1 - (t - ⌊t⌋₊) := by linarith [Nat.lt_floor_add_one t]
    exact convex_closedBall (0 : E) 1
      (rieszSphereSeq_mem_closedBall hE ⌊t⌋₊)
      (rieszSphereSeq_mem_closedBall hE (⌊t⌋₊ + 1))
      hs1 hs0 (sub_add_cancel 1 (t - ⌊t⌋₊))

private lemma norm_rieszHalfLine_sub_le_of_nonneg_le_nat (hE : ¬ FiniteDimensional ℝ E) :
    ∀ (N : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ N →
      ‖rieszHalfLine hE y - rieszHalfLine hE x‖ ≤ 2 * (y - x)
  | 0, x, y, hx0, hxy, hy0 => by
      obtain rfl : x = 0 := le_antisymm (hxy.trans (by simpa using hy0)) hx0
      obtain rfl : y = 0 := le_antisymm (by simpa using hy0) hxy
      simp
  | N + 1, x, y, hx0, hxy, hyN1 => by
      have hseg : ∀ {u v : ℝ}, (N : ℝ) ≤ u → u ≤ v → v ≤ (N : ℝ) + 1 →
          ‖rieszHalfLine hE v - rieszHalfLine hE u‖ ≤ 2 * (v - u) := by
        intro u v hu huv hv
        rw [rieszHalfLine_sub_of_mem_Icc hE ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr huv), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr huv)
        calc
          ‖rieszSphereSeq hE (N + 1) - rieszSphereSeq hE N‖
              ≤ ‖rieszSphereSeq hE (N + 1)‖ + ‖rieszSphereSeq hE N‖ := norm_sub_le _ _
          _ = 2 := by norm_num [norm_rieszSphereSeq]
      have hyN1' : y ≤ (N : ℝ) + 1 := by simpa [Nat.cast_add_one] using hyN1
      by_cases hyN : y ≤ N
      · exact norm_rieszHalfLine_sub_le_of_nonneg_le_nat hE N hx0 hxy hyN
      · have hNy : (N : ℝ) ≤ y := le_of_not_ge hyN
        by_cases hxN : (N : ℝ) ≤ x
        · exact hseg hxN hxy hyN1'
        · have hxN' : x ≤ N := le_of_not_ge hxN
          have h1 := norm_rieszHalfLine_sub_le_of_nonneg_le_nat hE N hx0 hxN' le_rfl
          have h2 := hseg le_rfl hNy hyN1'
          calc
            ‖rieszHalfLine hE y - rieszHalfLine hE x‖
                ≤ ‖rieszHalfLine hE y - rieszHalfLine hE N‖ +
                    ‖rieszHalfLine hE N - rieszHalfLine hE x‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 2 * (y - N) + 2 * (N - x) := add_le_add h2 h1
            _ = 2 * (y - x) := by ring

/-- The piecewise-linear curve `Metric.rieszHalfLine` is globally $2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_rieszHalfLine (hE : ¬ FiniteDimensional ℝ E) :
    LipschitzWith 2 (rieszHalfLine hE) := by
  have hle : ∀ {x y : ℝ}, x ≤ y → ‖rieszHalfLine hE y - rieszHalfLine hE x‖ ≤ 2 * (y - x) := by
    intro x y hxy
    by_cases hy0 : y ≤ 0
    · rw [rieszHalfLine_of_nonpos hE hy0, rieszHalfLine_of_nonpos hE (hxy.trans hy0),
        sub_self, norm_zero]
      linarith
    · have hy_nonneg : 0 ≤ y := le_of_not_ge hy0
      have hy_ceil : y ≤ (⌊y⌋₊ + 1 : ℕ) := by
        rw [Nat.cast_add_one]
        exact (Nat.lt_floor_add_one y).le
      by_cases hx0 : x ≤ 0
      · rw [rieszHalfLine_of_nonpos hE hx0, ← rieszHalfLine_zero hE]
        calc
          ‖rieszHalfLine hE y - rieszHalfLine hE 0‖ ≤ 2 * (y - 0) :=
              norm_rieszHalfLine_sub_le_of_nonneg_le_nat hE (⌊y⌋₊ + 1) le_rfl hy_nonneg hy_ceil
          _ ≤ 2 * (y - x) := by linarith
      · exact norm_rieszHalfLine_sub_le_of_nonneg_le_nat hE (⌊y⌋₊ + 1)
          (le_of_not_ge hx0) hxy hy_ceil
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle hyx

/-- Continuity of `Metric.rieszHalfLine` on $\mathbb{R}$. -/
theorem continuous_rieszHalfLine (hE : ¬ FiniteDimensional ℝ E) :
    Continuous (rieszHalfLine hE) :=
  (lipschitzWith_rieszHalfLine hE).continuous

private lemma rieszHalfLine_mem_span_of_add_one_lt (hE : ¬ FiniteDimensional ℝ E) {t : ℝ}
    (ht : 0 ≤ t) {m : ℕ} (hm : ⌊t⌋₊ + 1 < m) :
    rieszHalfLine hE t ∈ Submodule.span ℝ (rieszSphereSeq hE '' Set.Iio m) := by
  rw [rieszHalfLine_of_nonneg hE ht]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨⌊t⌋₊, (Nat.lt_succ_self _).trans hm, rfl⟩
  · exact Submodule.subset_span ⟨⌊t⌋₊ + 1, hm, rfl⟩

private lemma min_sub_le_norm_rieszHalfLine_sub_of_le (hE : ¬ FiniteDimensional ℝ E) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    (3 / 20 : ℝ) * min (t₂ - t₁) 1 ≤ ‖rieszHalfLine hE t₂ - rieszHalfLine hE t₁‖ := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans h12
  have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h12
  have hmin_nonneg : 0 ≤ min (t₂ - t₁) 1 := le_min hdt zero_le_one
  have hmin_le_dt : min (t₂ - t₁) 1 ≤ t₂ - t₁ := min_le_left _ _
  have hmin_le_one : min (t₂ - t₁) 1 ≤ 1 := min_le_right _ _
  have hn_le : ⌊t₁⌋₊ ≤ ⌊t₂⌋₊ := Nat.floor_mono h12
  set n₁ := ⌊t₁⌋₊ with hn₁_def
  set n₂ := ⌊t₂⌋₊ with hn₂_def
  let s₁ := t₁ - n₁
  let s₂ := t₂ - n₂
  have hs₁_lt : s₁ < 1 := by
    dsimp [s₁]
    rw [hn₁_def]
    exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t₁)
  have hs₂_nonneg : 0 ≤ s₂ := by
    dsimp [s₂]
    rw [hn₂_def]
    exact sub_nonneg.mpr (Nat.floor_le ht₂)
  by_cases h_same : n₂ = n₁
  · -- Case 1: same segment `⌊t₁⌋₊ = ⌊t₂⌋₊`.
    have ht₁_mem : t₁ ∈ Set.Icc (n₁ : ℝ) (n₁ + 1) := by
      rw [hn₁_def]
      exact ⟨Nat.floor_le ht₁, (Nat.lt_floor_add_one t₁).le⟩
    have ht₂_mem : t₂ ∈ Set.Icc (n₁ : ℝ) (n₁ + 1) := by
      have h1 : (n₂ : ℝ) ≤ t₂ := hn₂_def ▸ Nat.floor_le ht₂
      have h2 : t₂ ≤ (n₂ : ℝ) + 1 := hn₂_def ▸ (Nat.lt_floor_add_one t₂).le
      rw [h_same] at h1 h2
      exact ⟨h1, h2⟩
    rw [rieszHalfLine_sub_of_mem_Icc hE ht₁_mem ht₂_mem, norm_smul, Real.norm_of_nonneg hdt]
    have hsep : (3 / 4 : ℝ) ≤ ‖rieszSphereSeq hE (n₁ + 1) - rieszSphereSeq hE n₁‖ :=
      le_norm_rieszSphereSeq_sub_of_mem_span hE
        (Submodule.subset_span ⟨n₁, Nat.lt_succ_self n₁, rfl⟩)
    calc
      (3 / 20 : ℝ) * min (t₂ - t₁) 1 ≤ (3 / 4 : ℝ) * (t₂ - t₁) := by linarith
      _ = (t₂ - t₁) * (3 / 4 : ℝ) := mul_comm _ _
      _ ≤ (t₂ - t₁) * ‖rieszSphereSeq hE (n₁ + 1) - rieszSphereSeq hE n₁‖ :=
          mul_le_mul_of_nonneg_left hsep hdt
  · by_cases h_adj : n₂ = n₁ + 1
    · -- Case 2: adjacent segments `⌊t₂⌋₊ = ⌊t₁⌋₊ + 1`.
      have hdt_eq : t₂ - t₁ = (1 - s₁) + s₂ := by
        have hn₂_cast : (n₂ : ℝ) = (n₁ : ℝ) + 1 := by exact_mod_cast h_adj
        dsimp [s₁, s₂]
        linarith
      by_cases hs₂_big : (t₂ - t₁) / 5 ≤ s₂
      · -- Subcase 2a: `s₂ ≥ (t₂ - t₁) / 5`, project onto `rieszSphereSeq hE (n₁ + 2)`.
        have hv_mem :
            rieszHalfLine hE t₁ - (1 - s₂) • rieszSphereSeq hE (n₁ + 1) ∈
              Submodule.span ℝ (rieszSphereSeq hE '' Set.Iio (n₁ + 2)) := by
          refine Submodule.sub_mem _
            (rieszHalfLine_mem_span_of_add_one_lt hE ht₁ (by rw [← hn₁_def]; omega))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n₁ + 1, Nat.lt_succ_self _, rfl⟩))
        have h_eq : rieszHalfLine hE t₂ - rieszHalfLine hE t₁ =
            s₂ • rieszSphereSeq hE (n₁ + 2) -
              (rieszHalfLine hE t₁ - (1 - s₂) • rieszSphereSeq hE (n₁ + 1)) := by
          rw [rieszHalfLine_of_nonneg hE ht₂, ← hn₂_def]
          change ((1 - s₂) • rieszSphereSeq hE n₂ + s₂ • rieszSphereSeq hE (n₂ + 1)) -
              rieszHalfLine hE t₁ = _
          rw [h_adj]
          abel
        have hproj := le_norm_smul_rieszSphereSeq_sub_of_mem_span hE s₂ hv_mem
        rw [abs_of_nonneg hs₂_nonneg, ← h_eq] at hproj
        linarith
      · -- Subcase 2b: `s₂ < (t₂ - t₁) / 5`, pivot through the shared vertex `e_{n₁ + 1}`.
        have hs₂_lt : s₂ ≤ (t₂ - t₁) / 5 := le_of_not_ge hs₂_big
        have h1_s₁ : (4 / 5 : ℝ) * (t₂ - t₁) ≤ 1 - s₁ := by linarith
        have ht₁_mem : t₁ ∈ Set.Icc (n₁ : ℝ) (n₁ + 1) := by
          rw [hn₁_def]
          exact ⟨Nat.floor_le ht₁, (Nat.lt_floor_add_one t₁).le⟩
        have hn₁1_mem : ((n₁ + 1 : ℕ) : ℝ) ∈ Set.Icc (n₁ : ℝ) (n₁ + 1) := by
          rw [Nat.cast_add_one]
          exact ⟨by linarith, le_rfl⟩
        have hleft : (3 / 5 : ℝ) * (t₂ - t₁) ≤
            ‖rieszSphereSeq hE (n₁ + 1) - rieszHalfLine hE t₁‖ := by
          rw [← rieszHalfLine_natCast hE (n₁ + 1),
            rieszHalfLine_sub_of_mem_Icc hE ht₁_mem hn₁1_mem, Nat.cast_add_one, norm_smul]
          have hcoef : (n₁ : ℝ) + 1 - t₁ = 1 - s₁ := by dsimp [s₁]; ring
          rw [hcoef, Real.norm_of_nonneg (by linarith)]
          have hsep : (3 / 4 : ℝ) ≤ ‖rieszSphereSeq hE (n₁ + 1) - rieszSphereSeq hE n₁‖ :=
            le_norm_rieszSphereSeq_sub_of_mem_span hE
              (Submodule.subset_span ⟨n₁, Nat.lt_succ_self n₁, rfl⟩)
          calc
            (3 / 5 : ℝ) * (t₂ - t₁) = (4 / 5 : ℝ) * (t₂ - t₁) * (3 / 4 : ℝ) := by ring
            _ ≤ (1 - s₁) * ‖rieszSphereSeq hE (n₁ + 1) - rieszSphereSeq hE n₁‖ :=
                mul_le_mul h1_s₁ hsep (by norm_num) (by linarith)
        have hright : ‖rieszHalfLine hE t₂ - rieszSphereSeq hE (n₁ + 1)‖ ≤
            (2 / 5 : ℝ) * (t₂ - t₁) := by
          have hlip := (lipschitzWith_rieszHalfLine hE).dist_le_mul t₂ ((n₂ : ℕ) : ℝ)
          rw [rieszHalfLine_natCast, NNReal.coe_ofNat, dist_eq_norm, Real.dist_eq,
            abs_of_nonneg hs₂_nonneg, h_adj] at hlip
          linarith
        have htri := norm_sub_le_norm_sub_add_norm_sub (rieszSphereSeq hE (n₁ + 1))
          (rieszHalfLine hE t₂) (rieszHalfLine hE t₁)
        rw [norm_sub_rev (rieszSphereSeq hE (n₁ + 1)) (rieszHalfLine hE t₂)] at htri
        linarith
    · -- Case 3: non-adjacent segments `⌊t₁⌋₊ + 2 ≤ ⌊t₂⌋₊`.
      have hn_gap : n₁ + 2 ≤ n₂ := by omega
      by_cases hs₂_big : (1 / 5 : ℝ) ≤ s₂
      · -- Subcase 3a: `s₂ ≥ 1 / 5`, project onto `rieszSphereSeq hE (n₂ + 1)`.
        have hv_mem :
            rieszHalfLine hE t₁ - (1 - s₂) • rieszSphereSeq hE n₂ ∈
              Submodule.span ℝ (rieszSphereSeq hE '' Set.Iio (n₂ + 1)) := by
          refine Submodule.sub_mem _
            (rieszHalfLine_mem_span_of_add_one_lt hE ht₁ (by rw [← hn₁_def]; omega))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n₂, Nat.lt_succ_self n₂, rfl⟩))
        have h_eq : rieszHalfLine hE t₂ - rieszHalfLine hE t₁ =
            s₂ • rieszSphereSeq hE (n₂ + 1) -
              (rieszHalfLine hE t₁ - (1 - s₂) • rieszSphereSeq hE n₂) := by
          rw [rieszHalfLine_of_nonneg hE ht₂, ← hn₂_def]
          change ((1 - s₂) • rieszSphereSeq hE n₂ + s₂ • rieszSphereSeq hE (n₂ + 1)) -
              rieszHalfLine hE t₁ = _
          abel
        have hproj := le_norm_smul_rieszSphereSeq_sub_of_mem_span hE s₂ hv_mem
        rw [abs_of_nonneg hs₂_nonneg, ← h_eq] at hproj
        linarith
      · -- Subcase 3b: `s₂ < 1 / 5`, pivot through `rieszSphereSeq hE n₂`.
        have hs₂_lt : s₂ ≤ 1 / 5 := le_of_not_ge hs₂_big
        have hleft : (3 / 4 : ℝ) ≤ ‖rieszSphereSeq hE n₂ - rieszHalfLine hE t₁‖ :=
          le_norm_rieszSphereSeq_sub_of_mem_span hE
            (rieszHalfLine_mem_span_of_add_one_lt hE ht₁ (by rw [← hn₁_def]; omega))
        have hright : ‖rieszHalfLine hE t₂ - rieszSphereSeq hE n₂‖ ≤ 2 / 5 := by
          have hlip := (lipschitzWith_rieszHalfLine hE).dist_le_mul t₂ (n₂ : ℝ)
          rw [rieszHalfLine_natCast, NNReal.coe_ofNat, dist_eq_norm, Real.dist_eq,
            abs_of_nonneg hs₂_nonneg] at hlip
          linarith
        have htri := norm_sub_le_norm_sub_add_norm_sub (rieszSphereSeq hE n₂)
          (rieszHalfLine hE t₂) (rieszHalfLine hE t₁)
        rw [norm_sub_rev (rieszSphereSeq hE n₂) (rieszHalfLine hE t₂)] at htri
        linarith

/-- Quantitative chord-arc lower bound for `Metric.rieszHalfLine` on $[0, \infty)$: for all
$t_1, t_2 \ge 0$,
$\frac{3}{20} \min(|t_2 - t_1|, 1) \le \|\mathrm{rieszHalfLine}(hE, t_2) -
\mathrm{rieszHalfLine}(hE, t_1)\|$. -/
theorem min_sub_le_norm_rieszHalfLine_sub (hE : ¬ FiniteDimensional ℝ E) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    (3 / 20 : ℝ) * min |t₂ - t₁| 1 ≤ ‖rieszHalfLine hE t₂ - rieszHalfLine hE t₁‖ := by
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
    exact min_sub_le_norm_rieszHalfLine_sub_of_le hE ht₁ h12
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21), norm_sub_rev]
    exact min_sub_le_norm_rieszHalfLine_sub_of_le hE ht₂ h21

/-- `Metric.rieszHalfLine` is injective on $[0, \infty)$. -/
theorem injOn_Ici_rieszHalfLine (hE : ¬ FiniteDimensional ℝ E) :
    Set.InjOn (rieszHalfLine hE) (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hbound := min_sub_le_norm_rieszHalfLine_sub hE ht₁ ht₂
  rw [heq, sub_self, norm_zero] at hbound
  have hmin_le : min |t₂ - t₁| 1 ≤ 0 := by linarith
  have hmin_eq : min |t₂ - t₁| 1 = 0 :=
    le_antisymm hmin_le (le_min (abs_nonneg _) zero_le_one)
  rcases min_eq_iff.mp hmin_eq with ⟨habs, _⟩ | ⟨hone, _⟩
  · exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm
  · norm_num at hone

/-- Restricting `Metric.rieszHalfLine` to $[0, \infty)$ gives a uniform embedding into $E$ (without
assuming completeness of $E$). -/
theorem isUniformEmbedding_rieszHalfLine_restrict (hE : ¬ FiniteDimensional ℝ E) :
    IsUniformEmbedding ((Set.Ici (0 : ℝ)).domRestrict (rieszHalfLine hE)) := by
  rw [Metric.isUniformEmbedding_iff]
  refine ⟨fun a b hab ↦ Subtype.ext (injOn_Ici_rieszHalfLine hE a.property b.property hab),
    ((lipschitzWith_rieszHalfLine hE).uniformContinuous).comp uniformContinuous_subtypeVal, ?_⟩
  intro δ hδ
  refine ⟨(3 / 20 : ℝ) * min δ 1, by positivity, ?_⟩
  intro a b hdist
  rw [Set.domRestrict_apply, Set.domRestrict_apply, dist_eq_norm, norm_sub_rev] at hdist
  have hlow := min_sub_le_norm_rieszHalfLine_sub hE a.property b.property
  have hlt : min |b.val - a.val| 1 < min δ 1 := by linarith
  have hab_lt_one : |b.val - a.val| < 1 := by
    by_contra hge
    have hmin1 : min |b.val - a.val| 1 = 1 := min_eq_right (le_of_not_gt hge)
    linarith [min_le_right δ 1]
  rw [min_eq_left hab_lt_one.le] at hlt
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact hlt.trans_le (min_le_left δ 1)

/-- Restricting `Metric.rieszHalfLine` to $[0, \infty)$ gives a closed topological embedding into
$E$ (without assuming completeness of $E$, since $[0, \infty) \subseteq \mathbb{R}$ is complete). -/
theorem isClosedEmbedding_rieszHalfLine_restrict (hE : ¬ FiniteDimensional ℝ E) :
    Topology.IsClosedEmbedding ((Set.Ici (0 : ℝ)).domRestrict (rieszHalfLine hE)) := by
  have : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  exact (isUniformEmbedding_rieszHalfLine_restrict hE).isClosedEmbedding

end RieszHalfLine

/-! ### 3. Dugundji–Klee Fixed-Point-Free Closed-Ball Self-Maps -/

section DugundjiKlee

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dugundji–Klee theorem (closed unit ball)**: in every infinite-dimensional real normed space
$E$ (not necessarily complete), the closed unit ball `Metric.closedBall (0 : E) 1` admits a
continuous self-map without fixed points. -/
theorem exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional
    (hE : ¬ FiniteDimensional ℝ E) :
    ∃ f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1),
      ∀ x, ¬ Function.IsFixedPt f x := by
  let B := Metric.closedBall (0 : E) 1
  let γB : Set.Ici (0 : ℝ) → B :=
    fun t ↦ ⟨rieszHalfLine hE t.val, rieszHalfLine_mem_closedBall hE t.val⟩
  have hγB_cont : Continuous γB :=
    ((continuous_rieszHalfLine hE).comp continuous_subtypeVal).subtype_mk _
  have hγB_emb : Topology.IsEmbedding γB :=
    Topology.IsEmbedding.of_comp hγB_cont continuous_subtypeVal
      (isClosedEmbedding_rieszHalfLine_restrict hE).isEmbedding
  have hγB_range : Set.range γB =
      (Subtype.val : B → E) ⁻¹' Set.range ((Set.Ici (0 : ℝ)).domRestrict (rieszHalfLine hE)) := by
    ext x
    exact ⟨by rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩, fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
  have hγB_closed : IsClosed (Set.range γB) :=
    hγB_range ▸ (isClosedEmbedding_rieszHalfLine_restrict hE).isClosed_range.preimage
      continuous_subtypeVal
  let eΓ : Set.Ici (0 : ℝ) ≃ₜ Set.range γB := hγB_emb.toHomeomorph
  obtain ⟨r, hr, -⟩ := TopologicalSpace.dugundji_extension_of_convex
    (Z := B) hγB_closed (E := ℝ) (C := Set.Ici (0 : ℝ))
    ⟨0, le_rfl⟩ (convex_Ici 0) eΓ.symm.toContinuousMap
  have hr_apply : ∀ t : Set.Ici (0 : ℝ), r (γB t) = t := by
    intro t
    have h1 : r.restrict (Set.range γB) (eΓ t) = eΓ.symm (eΓ t) := congr($(hr) (eΓ t))
    exact h1.trans (eΓ.symm_apply_apply t)
  let shift : C(B, Set.Ici (0 : ℝ)) :=
    ⟨fun x ↦ ⟨(r x : ℝ) + 1, add_nonneg (r x).property zero_le_one⟩,
      ((continuous_subtypeVal.comp r.continuous).add continuous_const).subtype_mk _⟩
  let f : C(B, B) := (⟨γB, hγB_cont⟩ : C(Set.Ici (0 : ℝ), B)).comp shift
  refine ⟨f, fun x hfix ↦ ?_⟩
  have hx : x = γB (shift x) := hfix.symm
  have hr_eq : r x = shift x := (congrArg r hx).trans (hr_apply (shift x))
  have hval : (r x : ℝ) = (r x : ℝ) + 1 := congrArg Subtype.val hr_eq
  linarith

private lemma unitClosedBallHomeomorph_toFun_mem (x₀ : E) {R : ℝ} (hR : 0 < R)
    (y : Metric.closedBall (0 : E) 1) :
    x₀ + R • (y : E) ∈ Metric.closedBall x₀ R := by
  rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp y.property)

private lemma unitClosedBallHomeomorph_invFun_mem (x₀ : E) {R : ℝ} (hR : 0 < R)
    (x : Metric.closedBall x₀ R) :
    R⁻¹ • ((x : E) - x₀) ∈ Metric.closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    ← dist_eq_norm]
  exact (inv_mul_le_iff₀ hR).mpr (by rw [mul_one]; exact mem_closedBall.mp x.property)

/-- Affine-rescaling homeomorphism `Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall x₀ R` for
any center $x_0 \in E$ and positive radius $R > 0$. -/
noncomputable def unitClosedBallHomeomorph (x₀ : E) {R : ℝ} (hR : 0 < R) :
    Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall x₀ R where
  toFun y := ⟨x₀ + R • (y : E), unitClosedBallHomeomorph_toFun_mem x₀ hR y⟩
  invFun x := ⟨R⁻¹ • ((x : E) - x₀), unitClosedBallHomeomorph_invFun_mem x₀ hR x⟩
  left_inv y := by apply Subtype.ext; dsimp only; rw [add_sub_cancel_left, inv_smul_smul₀ hR.ne']
  right_inv x := by apply Subtype.ext; dsimp only; rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
  continuous_toFun :=
    (continuous_const.add (continuous_const.smul continuous_subtypeVal)).subtype_mk
      (unitClosedBallHomeomorph_toFun_mem x₀ hR)
  continuous_invFun :=
    (continuous_const.smul (continuous_subtypeVal.sub continuous_const)).subtype_mk
      (unitClosedBallHomeomorph_invFun_mem x₀ hR)

/-- Forward affine formula for `Metric.unitClosedBallHomeomorph`. -/
@[simp, grind =]
theorem coe_unitClosedBallHomeomorph_apply (x₀ : E) {R : ℝ} (hR : 0 < R)
    (y : Metric.closedBall (0 : E) 1) :
    (unitClosedBallHomeomorph x₀ hR y : E) = x₀ + R • (y : E) := by rfl

/-- Inverse affine formula for `Metric.unitClosedBallHomeomorph`. -/
@[simp, grind =]
theorem coe_unitClosedBallHomeomorph_symm_apply (x₀ : E) {R : ℝ} (hR : 0 < R)
    (x : Metric.closedBall x₀ R) :
    ((unitClosedBallHomeomorph x₀ hR).symm x : E) = R⁻¹ • ((x : E) - x₀) := by rfl

/-- **Dugundji–Klee theorem (arbitrary closed balls of positive radius)**: in every
infinite-dimensional real normed space $E$, every closed ball `Metric.closedBall x₀ R` of positive
radius $R > 0$ admits a continuous self-map without fixed points. -/
theorem exists_continuousMap_closedBall_no_fixedPt_of_infiniteDimensional
    (hE : ¬ FiniteDimensional ℝ E) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ∃ f : C(Metric.closedBall x₀ R, Metric.closedBall x₀ R),
      ∀ x, ¬ Function.IsFixedPt f x := by
  obtain ⟨f₀, hf₀⟩ := exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional hE
  let e := unitClosedBallHomeomorph x₀ hR
  refine ⟨e.toContinuousMap.comp (f₀.comp e.symm.toContinuousMap), fun x hfix ↦ ?_⟩
  apply hf₀ (e.symm x)
  exact e.injective (by simpa [Function.IsFixedPt] using hfix)

end DugundjiKlee

/-! ### 4. Unit-Sphere Retraction and Characterizations of `FiniteDimensional ℝ E` -/

section SphereRetractionAuxScale

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def closedBallSphereAuxScale (x : Metric.closedBall (0 : E) 1) : ℝ :=
  max (1 / 2 : ℝ) ‖(x : E)‖

private lemma half_le_closedBallSphereAuxScale (x : Metric.closedBall (0 : E) 1) :
    (1 / 2 : ℝ) ≤ closedBallSphereAuxScale x :=
  le_max_left _ _

private lemma closedBallSphereAuxScale_pos (x : Metric.closedBall (0 : E) 1) :
    0 < closedBallSphereAuxScale x :=
  lt_of_lt_of_le (by norm_num) (half_le_closedBallSphereAuxScale x)

private lemma closedBallSphereAuxScale_le_one (x : Metric.closedBall (0 : E) 1) :
    closedBallSphereAuxScale x ≤ 1 :=
  max_le (by norm_num) (mem_closedBall_zero_iff.mp x.property)

end SphereRetractionAuxScale

section SphereRetractionAndCharacterizations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_inv_norm_smul {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private noncomputable def closedBallSphereAuxUnit (x : Metric.closedBall (0 : E) 1) :
    Metric.closedBall (0 : E) 1 :=
  ⟨(closedBallSphereAuxScale x)⁻¹ • (x : E), by
    have hpos := closedBallSphereAuxScale_pos x
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact le_max_right (1 / 2 : ℝ) ‖(x : E)‖)⟩

private noncomputable def closedBallSphereAuxVec
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1))
    (x : Metric.closedBall (0 : E) 1) : E :=
  (closedBallSphereAuxUnit x : E) -
    (2 * (1 - closedBallSphereAuxScale x)) • (f (closedBallSphereAuxUnit x) : E)

private lemma continuous_closedBallSphereAuxVec
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)) :
    Continuous (closedBallSphereAuxVec f) := by
  have hscale_cont : Continuous (closedBallSphereAuxScale (E := E)) :=
    continuous_const.max (continuous_norm.comp continuous_subtypeVal)
  have hinv_cont : Continuous fun x : Metric.closedBall (0 : E) 1 ↦
      (closedBallSphereAuxScale x)⁻¹ :=
    hscale_cont.inv₀ fun x ↦ (closedBallSphereAuxScale_pos x).ne'
  have hunit_cont : Continuous (closedBallSphereAuxUnit (E := E)) :=
    (hinv_cont.smul continuous_subtypeVal).subtype_mk _
  exact (continuous_subtypeVal.comp hunit_cont).sub
    ((continuous_const.mul (continuous_const.sub hscale_cont)).smul
      (continuous_subtypeVal.comp (f.continuous.comp hunit_cont)))

private lemma closedBallSphereAuxVec_ne_zero
    {f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)}
    (hf : ∀ x, ¬ Function.IsFixedPt f x) (x : Metric.closedBall (0 : E) 1) :
    closedBallSphereAuxVec f x ≠ 0 := by
  intro hzero
  have heq : (closedBallSphereAuxUnit x : E) =
      (2 * (1 - closedBallSphereAuxScale x)) • (f (closedBallSphereAuxUnit x) : E) :=
    sub_eq_zero.mp hzero
  by_cases hx : ‖(x : E)‖ ≤ 1 / 2
  · have hscale : closedBallSphereAuxScale x = 1 / 2 := max_eq_left hx
    rw [hscale] at heq
    norm_num at heq
    exact hf (closedBallSphereAuxUnit x) (Subtype.ext heq.symm)
  · have hx_gt : (1 / 2 : ℝ) < ‖(x : E)‖ := lt_of_not_ge hx
    have hscale : closedBallSphereAuxScale x = ‖(x : E)‖ := max_eq_right hx_gt.le
    have hx_ne : (x : E) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hu_norm : ‖(closedBallSphereAuxUnit x : E)‖ = 1 := by
      change ‖(closedBallSphereAuxScale x)⁻¹ • (x : E)‖ = 1
      rw [hscale, norm_inv_norm_smul hx_ne]
    have hcoef_nonneg : 0 ≤ 2 * (1 - closedBallSphereAuxScale x) :=
      by linarith [closedBallSphereAuxScale_le_one x]
    have hcoef_lt_one : 2 * (1 - closedBallSphereAuxScale x) < 1 := by linarith [hscale]
    have hfu_le : ‖(f (closedBallSphereAuxUnit x) : E)‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (f (closedBallSphereAuxUnit x)).property
    have hnorm_eq := congrArg norm heq
    rw [hu_norm, norm_smul, Real.norm_of_nonneg hcoef_nonneg] at hnorm_eq
    have hprod_le := mul_le_of_le_one_right hcoef_nonneg hfu_le
    linarith

private lemma closedBallSphereAuxVec_of_mem_sphere
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1))
    {x : Metric.closedBall (0 : E) 1} (hx : (x : E) ∈ Metric.sphere (0 : E) 1) :
    closedBallSphereAuxVec f x = (x : E) := by
  have hscale : closedBallSphereAuxScale x = 1 := by
    rw [closedBallSphereAuxScale, mem_sphere_zero_iff_norm.mp hx]; norm_num
  simp [closedBallSphereAuxVec, closedBallSphereAuxUnit, hscale]

/-- Continuous retraction `C(Metric.closedBall (0 : E) 1, Metric.sphere (0 : E) 1)` associated via
the Benyamini–Sternfeld two-zone normalization to any fixed-point-free continuous self-map $f$ of
the closed unit ball of a real normed space $E$. -/
noncomputable def closedBallSphereRetraction
    {f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)}
    (hf : ∀ x, ¬ Function.IsFixedPt f x) :
    C(Metric.closedBall (0 : E) 1, Metric.sphere (0 : E) 1) where
  toFun x := ⟨‖closedBallSphereAuxVec f x‖⁻¹ • closedBallSphereAuxVec f x,
    mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul (closedBallSphereAuxVec_ne_zero hf x))⟩
  continuous_toFun := by
    have hcont := continuous_closedBallSphereAuxVec f
    exact (((continuous_norm.comp hcont).inv₀ fun x ↦
      norm_ne_zero_iff.mpr (closedBallSphereAuxVec_ne_zero hf x)).smul hcont).subtype_mk _

/-- `Metric.closedBallSphereRetraction` fixes every point on the unit sphere `Metric.sphere 0 1`. -/
@[grind =]
theorem closedBallSphereRetraction_apply_of_mem_sphere
    {f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)}
    (hf : ∀ x, ¬ Function.IsFixedPt f x) {x : Metric.closedBall (0 : E) 1}
    (hx : (x : E) ∈ Metric.sphere (0 : E) 1) :
    (closedBallSphereRetraction hf x : E) = (x : E) := by
  change ‖closedBallSphereAuxVec f x‖⁻¹ • closedBallSphereAuxVec f x = (x : E)
  rw [closedBallSphereAuxVec_of_mem_sphere f hx, mem_sphere_zero_iff_norm.mp hx, inv_one, one_smul]

/-- **Benyamini–Sternfeld sphere retraction theorem (bundled map form)**: in every
infinite-dimensional real normed space $E$, there exists a continuous map from
`Metric.closedBall (0 : E) 1` onto `Metric.sphere (0 : E) 1` fixing `Metric.sphere (0 : E) 1`
pointwise. -/
theorem exists_continuousMap_closedBall_sphere_retraction_of_infiniteDimensional
    (hE : ¬ FiniteDimensional ℝ E) :
    ∃ r : C(Metric.closedBall (0 : E) 1, Metric.sphere (0 : E) 1),
      ∀ x : Metric.sphere (0 : E) 1,
        r ⟨(x : E), Metric.sphere_subset_closedBall x.property⟩ = x := by
  obtain ⟨f, hf⟩ := exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional hE
  refine ⟨closedBallSphereRetraction hf, fun x ↦ Subtype.ext ?_⟩
  exact closedBallSphereRetraction_apply_of_mem_sphere hf x.property

/-- **Benyamini–Sternfeld sphere retraction theorem (subset-retract form)**: in every
infinite-dimensional real normed space $E$, the unit sphere inside `Metric.closedBall (0 : E) 1` is
a subset retract (`TopologicalSpace.IsSubsetRetract`) of `Metric.closedBall (0 : E) 1`. -/
theorem isSubsetRetract_closedBall_sphere_of_infiniteDimensional
    (hE : ¬ FiniteDimensional ℝ E) :
    TopologicalSpace.IsSubsetRetract
      (((↑) : Metric.closedBall (0 : E) 1 → E) ⁻¹' Metric.sphere (0 : E) 1) := by
  obtain ⟨f, hf⟩ := exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional hE
  let r₀ := closedBallSphereRetraction hf
  refine ⟨⟨fun x ↦ ⟨⟨(r₀ x : E), Metric.sphere_subset_closedBall (r₀ x).property⟩, (r₀ x).property⟩,
    ((continuous_subtypeVal.comp r₀.continuous).subtype_mk _).subtype_mk _⟩, ?_⟩
  rintro ⟨x, hx⟩
  exact Subtype.ext (Subtype.ext (closedBallSphereRetraction_apply_of_mem_sphere hf hx))

/-- In every infinite-dimensional real normed space $E$, the unit sphere `Metric.sphere (0 : E) 1`
is also a global subset retract (`TopologicalSpace.IsSubsetRetract`) of the ambient space $E$,
obtained by composing radial clamping onto `Metric.closedBall (0 : E) 1` with
`Metric.closedBallSphereRetraction`. -/
theorem isSubsetRetract_sphere_of_infiniteDimensional
    (hE : ¬ FiniteDimensional ℝ E) :
    TopologicalSpace.IsSubsetRetract (Metric.sphere (0 : E) 1) := by
  obtain ⟨r, hr⟩ := exists_continuousMap_closedBall_sphere_retraction_of_infiniteDimensional hE
  have hclamp_mem : ∀ x : E, (max (1 : ℝ) ‖x‖)⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
    intro x
    have hpos : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact le_max_right (1 : ℝ) ‖x‖)
  have hclamp_cont : Continuous fun x : E ↦ (max (1 : ℝ) ‖x‖)⁻¹ • x :=
    (((continuous_const.max continuous_norm).inv₀ fun x ↦
      (lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) ‖x‖)).ne').smul continuous_id)
  let clamp : C(E, Metric.closedBall (0 : E) 1) :=
    ⟨fun x ↦ ⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, hclamp_mem x⟩, hclamp_cont.subtype_mk hclamp_mem⟩
  refine ⟨r.comp clamp, fun x ↦ ?_⟩
  have hclamp : clamp (x : E) = ⟨(x : E), Metric.sphere_subset_closedBall x.property⟩ := by
    apply Subtype.ext
    change (max (1 : ℝ) ‖(x : E)‖)⁻¹ • (x : E) = (x : E)
    rw [mem_sphere_zero_iff_norm.mp x.property, max_self, inv_one, one_smul]
  change r (clamp (x : E)) = x
  rw [hclamp]
  exact hr x

/-- **Closed-unit-ball fixed-point characterization of `FiniteDimensional ℝ E`**: every continuous
self-map of `Metric.closedBall (0 : E) 1` admits a fixed point if and only if $E$ is
finite-dimensional over $\mathbb{R}$. -/
theorem forall_exists_isFixedPt_unitClosedBall_iff_finiteDimensional :
    (∀ f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1),
      ∃ x, Function.IsFixedPt f x) ↔ FiniteDimensional ℝ E := by
  refine ⟨fun h ↦ ?_, fun hFD f ↦ TauCeti.brouwerFixedPoint_closedBall 0 zero_le_one f⟩
  by_contra hE
  obtain ⟨f, hf⟩ := exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional hE
  obtain ⟨x, hx⟩ := h f
  exact hf x hx

/-- **Closed-ball fixed-point characterization of `FiniteDimensional ℝ E`**: for any center
$x_0 \in E$ and positive radius $R > 0$, every continuous self-map of `Metric.closedBall x₀ R`
admits a fixed point if and only if $E$ is finite-dimensional over $\mathbb{R}$. -/
theorem forall_exists_isFixedPt_closedBall_iff_finiteDimensional
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    (∀ f : C(Metric.closedBall x₀ R, Metric.closedBall x₀ R),
      ∃ x, Function.IsFixedPt f x) ↔ FiniteDimensional ℝ E := by
  refine ⟨fun h ↦ ?_, fun hFD f ↦ TauCeti.brouwerFixedPoint_closedBall x₀ hR.le f⟩
  by_contra hE
  obtain ⟨f, hf⟩ := exists_continuousMap_closedBall_no_fixedPt_of_infiniteDimensional hE x₀ hR
  obtain ⟨x, hx⟩ := h f
  exact hf x hx

/-- **Sphere-retraction characterization of `FiniteDimensional ℝ E` (closed unit ball)**: the unit
sphere inside `Metric.closedBall (0 : E) 1` is *not* a subset retract of
`Metric.closedBall (0 : E) 1` if and only if $E$ is finite-dimensional over $\mathbb{R}$. -/
theorem not_isSubsetRetract_closedBall_sphere_iff_finiteDimensional :
    ¬ TopologicalSpace.IsSubsetRetract
        (((↑) : Metric.closedBall (0 : E) 1 → E) ⁻¹' Metric.sphere (0 : E) 1) ↔
      FiniteDimensional ℝ E := by
  refine ⟨fun hnot ↦ ?_, fun hFD hret ↦ ?_⟩
  · by_contra hE
    exact hnot (isSubsetRetract_closedBall_sphere_of_infiniteDimensional hE)
  · obtain ⟨r, hr⟩ := hret
    have hg_mem : ∀ x : Metric.closedBall (0 : E) 1,
        -((r x).val : E) ∈ Metric.closedBall (0 : E) 1 := by
      intro x
      rw [mem_closedBall_zero_iff, norm_neg]
      exact mem_closedBall_zero_iff.mp (r x).val.property
    have hg_cont : Continuous fun x : Metric.closedBall (0 : E) 1 ↦ -((r x).val : E) :=
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp r.continuous)).neg
    let g : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1) :=
      ⟨fun x ↦ ⟨-((r x).val : E), hg_mem x⟩, hg_cont.subtype_mk hg_mem⟩
    obtain ⟨x, hx⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : E) zero_le_one g
    have hx_val : -((r x).val : E) = (x : E) := congrArg Subtype.val hx
    have hr_norm : ‖((r x).val : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (r x).property
    have hx_norm : ‖(x : E)‖ = 1 := by
      rw [← hx_val, norm_neg, hr_norm]
    have hx_mem : (x : E) ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hx_norm
    have hr_fix : ((r x).val : E) = (x : E) :=
      congrArg (fun z ↦ (z.val : E)) (hr ⟨x, hx_mem⟩)
    rw [hr_fix] at hx_val
    have hsum : (x : E) + (x : E) = 0 := add_eq_zero_iff_neg_eq.mpr hx_val
    have htwo : ‖(2 : ℝ) • (x : E)‖ = 0 := by
      rw [two_smul, hsum, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, hx_norm, mul_one] at htwo
    linarith

/-- **Global sphere-retraction characterization of `FiniteDimensional ℝ E`**: the unit sphere
`Metric.sphere (0 : E) 1` is *not* a subset retract of the ambient space $E$ if and only if $E$ is
finite-dimensional over $\mathbb{R}$. -/
theorem not_isSubsetRetract_sphere_iff_finiteDimensional :
    ¬ TopologicalSpace.IsSubsetRetract (Metric.sphere (0 : E) 1) ↔
      FiniteDimensional ℝ E := by
  refine ⟨fun hnot ↦ ?_, fun hFD ⟨r, hr⟩ ↦ ?_⟩
  · by_contra hE
    exact hnot (isSubsetRetract_sphere_of_infiniteDimensional hE)
  · apply not_isSubsetRetract_closedBall_sphere_iff_finiteDimensional.mpr hFD
    have hmemB (x : Metric.closedBall (0 : E) 1) : (r x.val : E) ∈ Metric.closedBall (0 : E) 1 :=
      Metric.sphere_subset_closedBall (r x.val).property
    have hB_cont : Continuous fun x : Metric.closedBall (0 : E) 1 ↦
        (⟨(r x.val : E), hmemB x⟩ : Metric.closedBall (0 : E) 1) :=
      (continuous_subtypeVal.comp (r.continuous.comp continuous_subtypeVal)).subtype_mk hmemB
    have hmemS (x : Metric.closedBall (0 : E) 1) :
        (⟨(r x.val : E), hmemB x⟩ : Metric.closedBall (0 : E) 1) ∈
          (((↑) : Metric.closedBall (0 : E) 1 → E) ⁻¹' Metric.sphere (0 : E) 1) :=
              (r x.val).property
    refine ⟨⟨fun x ↦ ⟨⟨(r x.val : E), hmemB x⟩, hmemS x⟩, hB_cont.subtype_mk hmemS⟩, ?_⟩
    rintro ⟨x, hx⟩
    refine Subtype.ext (Subtype.ext ?_)
    change (r x.val : E) = x.val
    exact congrArg Subtype.val (hr ⟨x.val, hx⟩)

end SphereRetractionAndCharacterizations

section ZeroRadiusClosedBall

variable {E : Type*} [NormedAddCommGroup E]

/-- Sharpness of the positive-radius hypothesis $R > 0$ in
`Metric.forall_exists_isFixedPt_closedBall_iff_finiteDimensional`: at radius $R = 0$, every
continuous self-map of `Metric.closedBall x₀ 0` has a fixed point even when $E$ is
infinite-dimensional. -/
theorem exists_isFixedPt_closedBall_zero (x₀ : E)
    (f : C(Metric.closedBall x₀ 0, Metric.closedBall x₀ 0)) :
    ∃ x, Function.IsFixedPt f x := by
  let c : Metric.closedBall x₀ 0 := ⟨x₀, mem_closedBall_self le_rfl⟩
  refine ⟨c, Subtype.ext ?_⟩
  exact dist_le_zero.mp (mem_closedBall.mp (f c).property)

end ZeroRadiusClosedBall

/-! ### 5. Concrete Sequence-Space and Euclidean Plane Witnesses -/

section ConcreteWitnesses

/-- The Banach space $\ell^\infty(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) ⊤`) is not
finite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_lp_nat_top :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  intro hfin
  exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := ⊤)).finite

/-- Concrete infinite-dimensional witness: the closed unit ball of
$\ell^\infty(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) ⊤`) admits a continuous fixed-point-free
self-map. -/
theorem exists_continuousMap_unitClosedBall_lp_top_no_fixedPt :
    ∃ f : C(Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1,
        Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1),
      ∀ x, ¬ Function.IsFixedPt f x :=
  exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional
    not_finiteDimensional_lp_nat_top

/-- Concrete infinite-dimensional retraction witness: the unit sphere of
$\ell^\infty(\mathbb{N}, \mathbb{R})$ is a subset retract of its closed unit ball. -/
theorem isSubsetRetract_closedBall_sphere_lp_top :
    TopologicalSpace.IsSubsetRetract
      (((↑) : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 → lp (fun _ : ℕ ↦ ℝ) ⊤) ⁻¹'
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1) :=
  isSubsetRetract_closedBall_sphere_of_infiniteDimensional not_finiteDimensional_lp_nat_top

/-- Concrete finite-dimensional witness: every continuous self-map of the closed unit disk in
`EuclideanSpace ℝ (Fin 2)` admits a fixed point. -/
theorem forall_exists_isFixedPt_unitClosedBall_euclideanSpace_fin_two
    (f : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ x, Function.IsFixedPt f x :=
  forall_exists_isFixedPt_unitClosedBall_iff_finiteDimensional.mpr inferInstance f

/-- Concrete finite-dimensional non-retraction witness: the unit circle in
`EuclideanSpace ℝ (Fin 2)` is not a subset retract of the closed unit disk. -/
theorem not_isSubsetRetract_closedBall_sphere_euclideanSpace_fin_two :
    ¬ TopologicalSpace.IsSubsetRetract
        (((↑) : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
            EuclideanSpace ℝ (Fin 2)) ⁻¹'
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  not_isSubsetRetract_closedBall_sphere_iff_finiteDimensional.mpr inferInstance

end ConcreteWitnesses

end Metric
