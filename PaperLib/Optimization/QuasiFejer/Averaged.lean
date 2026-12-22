module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Geometry.Euclidean.MedialAxis

import Mathlib.Analysis.InnerProductSpace.Convex
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Averaged, Firmly Nonexpansive, Strictly Quasi-Nonexpansive, and Quasi-Nonexpansive Operators

This module develops subset averaged, firmly nonexpansive, strictly quasi-nonexpansive,
set-strictly quasi-nonexpansive, and quasi-nonexpansive operators extending
`PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging` and
`PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive` to arbitrary subsets `D : Set E` and the
closed endpoint `α ∈ Set.Ioc 0 1`:

- `Optimization.IsQuasiNonexpansiveOn`: subset quasi-nonexpansiveness without assuming
  `(fixedPointsOn D T).Nonempty`, together with closedness (without continuity of `T`),
  convexity, and intersection stability of fixed-point loci.
- `Optimization.IsStrictlyQuasiNonexpansiveOn` and
  `Optimization.IsSetStrictlyQuasiNonexpansiveOn`: strict and set-strict quasi-nonexpansiveness on
  subsets `D`, together with iterated list composition `Optimization.opCompose`.
- `Optimization.IsFirmlyNonexpansiveOn`: subset firm nonexpansiveness on normed groups, its
  inner-product, cocoercive, and reflected-nonexpansive characterizations, strict
  quasi-nonexpansiveness, and equivalence with `(1 / 2)`-averagedness.
- `Optimization.IsAveragedOn`: subset `α`-averagedness for `α ∈ Set.Ioc 0 1`, bridge to
  `IsAveraged` on `Set.univ` for `α < 1`, affine relaxation invariance under `krasnoselskiiAvg`,
  full-space decomposition into a `1`-Lipschitz operator, one-step descent inequalities, and weak
  convergence of Krasnosel'ski\v{\i}--Mann iterations via Groetsch, Browder, and Opial.
- Metric projection firm nonexpansiveness via `Metric.nearestPointProj`, stability under binary
  and iterated list compositions, finite and summable convex combinations, and concrete separation
  witnesses.

## Main definitions

- `Optimization.IsQuasiNonexpansiveOn`, `Optimization.isQuasiNonexpansiveOn_def`,
  `Optimization.isQuasiNonexpansiveOn_iff`, `Optimization.isQuasiNonexpansiveOn_iff_withoutNonempty`
- `Optimization.IsStrictlyQuasiNonexpansiveOn`, `Optimization.isStrictlyQuasiNonexpansiveOn_def`,
  `Optimization.isStrictlyQuasiNonexpansiveOn_iff`
- `Optimization.IsSetStrictlyQuasiNonexpansiveOn`,
  `Optimization.isSetStrictlyQuasiNonexpansiveOn_def`,
  `Optimization.isSetStrictlyQuasiNonexpansiveOn_iff`
- `Optimization.opCompose`, `Optimization.opCompose_def`, `Optimization.opCompose_nil`,
  `Optimization.opCompose_cons`, `Optimization.opCompose_singleton`, `Optimization.opCompose_append`
- `Optimization.IsFirmlyNonexpansiveOn`, `Optimization.isFirmlyNonexpansiveOn_def`,
  `Optimization.isFirmlyNonexpansiveOn_iff`,
  `Optimization.isFirmlyNonexpansiveOn_iff_norm_sq_add_le`
- `Optimization.IsAveragedOn`, `Optimization.isAveragedOn_def`, `Optimization.isAveragedOn_iff`

## Main results

- **Quasi-nonexpansive hierarchy and fixed-point loci**:
  `Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn`,
  `Optimization.IsQuasiNonexpansiveOn.of_isFirmlyNonexpansiveOn`,
  `Optimization.IsQuasiNonexpansiveOn.of_isStrictlyQuasiNonexpansiveOn`,
  `Optimization.IsQuasiNonexpansiveOn.isClosed_fixedPointsOn`,
  `Optimization.IsQuasiNonexpansiveOn.convex_fixedPointsOn`,
  `Optimization.IsQuasiNonexpansiveOn.isClosed_iInter_fixedPointsOn`,
  `Optimization.IsQuasiNonexpansiveOn.convex_iInter_fixedPointsOn`,
  `Optimization.IsFirmlyNonexpansiveOn.isNonexpansiveOn`,
  `Optimization.IsFirmlyNonexpansiveOn.isQuasiNonexpansiveOn`,
  `Optimization.IsFirmlyNonexpansiveOn.isStrictlyQuasiNonexpansiveOn`,
  `Optimization.IsStrictlyQuasiNonexpansiveOn.isQuasiNonexpansiveOn`,
  `Optimization.IsStrictlyQuasiNonexpansiveOn.isSetStrictlyQuasiNonexpansiveOn`,
  `Optimization.IsSetStrictlyQuasiNonexpansiveOn.mono`,
  `Optimization.isSetStrictlyQuasiNonexpansiveOn_fixedPointsOn_iff`.
- **Firm nonexpansiveness and averaged calculus**:
  `Optimization.isFirmlyNonexpansiveOn_univ_iff`, `Optimization.isFirmlyNonexpansiveOn_sub_id_iff`,
  `Optimization.isFirmlyNonexpansiveOn_iff_inner`,
  `Optimization.isFirmlyNonexpansiveOn_iff_two_smul_sub_id`,
  `Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half`, `Optimization.isAveragedOn_one_iff`,
  `Optimization.isAveragedOn_univ_iff_isAveraged`, `Optimization.isAveragedOn_krasnoselskiiAvg_iff`,
  `Optimization.IsAveragedOn.exists_lipschitzWith_one`,
  `Optimization.IsAveragedOn.norm_krasnoselskiiAvg_sub_sq_le`,
  `Optimization.IsAveragedOn.norm_krasnoselskiiAvg_sub_le`,
  `Optimization.IsAveragedOn.norm_sub_krasnoselskiiAvg_le`,
  `Optimization.IsAveragedOn.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann`.
- **Metric projections, compositions, and convex combinations**:
  `Optimization.isFirmlyNonexpansiveOn_nearestPointProj`,
  `Optimization.isFirmlyNonexpansiveOn_univ_nearestPointProj`,
  `Optimization.mapsTo_nearestPointProj`, `Optimization.fixedPointsOn_nearestPointProj`,
  `Optimization.isClosed_iInter_fixedPointsOn`, `Optimization.convex_iInter_fixedPointsOn`,
  `Optimization.convex_iInter_fixedPointsOn_of_isQuasiNonexpansiveOn`,
  `Optimization.IsNonexpansiveOn.comp`, `Optimization.IsStrictlyQuasiNonexpansiveOn.comp`,
  `Optimization.fixedPointsOn_opCompose_of_isStrictlyQuasiNonexpansiveOn`,
  `Optimization.isStrictlyQuasiNonexpansiveOn_opCompose`,
  `Optimization.fixedPointsOn_sum_smul_eq_biInter_of_isQuasiNonexpansiveOn`,
  `Optimization.isQuasiNonexpansiveOn_sum_smul`,
  `Optimization.isSetStrictlyQuasiNonexpansiveOn_sum_smul`,
  `Optimization.summable_smul_of_isQuasiNonexpansiveOn`,
  `Optimization.fixedPointsOn_tsum_smul_eq_iInter_of_isQuasiNonexpansiveOn`,
  `Optimization.isNonexpansiveOn_tsum_smul`, `Optimization.isQuasiNonexpansiveOn_tsum_smul`,
  `Optimization.isSetStrictlyQuasiNonexpansiveOn_tsum_smul`.
- **Separation witnesses**: `Optimization.not_isQuasiNonexpansiveOn_two_smul`,
  `Optimization.exists_isAveragedOn_one_not_isFirmlyNonexpansiveOn`, and witnesses on
  `[-1, 1] ⊆ ℝ`.

## References

- H. H. Bauschke, *The Approximation of Fixed Points of Compositions of Nonexpansive Mappings in
  Hilbert Space*, J. Math. Anal. Appl. 202 (1996), 150--159, DOI `10.1006/jmaa.1996.0308`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
- A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Springer, 2012,
  DOI `10.1007/978-3-642-30901-4`.
- P. L. Combettes and J.-C. Pesquet, *Stochastic Quasi-Fejér Block-Coordinate Fixed Point Iterations
  with Random Sweeping*, SIAM J. Optim. 25 (2015), 1221--1248, DOI `10.1137/140971233`.
- F. Kohsaka and W. Takahashi, *Existence and Approximation of Fixed Points of Firmly
  Nonexpansive-Type Mappings in Banach Spaces*, SIAM J. Optim. 19 (2008), 824--835,
  DOI `10.1137/070688717`.
- Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bull. Amer. Math. Soc. 73 (1967), 591--597, DOI `10.1090/s0002-9904-1967-11761-0`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization*, Cambridge Univ. Press, 2022,
  DOI `10.1017/9781009160865`.
* Hui Ouyang, *On the Stability of Krasnosel'ski\v{\i}-Mann Iterations*, arXiv:2203.04527 (2022)
  (source licensed under CC BY 4.0).

## Tags

averaged operators, firmly nonexpansive, strictly quasi-nonexpansive, quasi-nonexpansive,
fixed points, metric projection, Krasnoselskii-Mann iteration
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Subset Quasi-Nonexpansiveness -/

section QuasiNonexpansiveOn

variable {E : Type*} [NormedAddCommGroup E]

/-- A map $T : E \to E$ is *quasi-nonexpansive on $D \subseteq E$* if $\|T(x) - y\| \le \|x - y\|$
for every $x \in D$ and every fixed point $y \in D \cap \mathrm{Fix}(T)$ (without requiring
$D \cap \mathrm{Fix}(T)$ to be nonempty). -/
@[expose]
def IsQuasiNonexpansiveOn (D : Set E) (T : E → E) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ fixedPointsOn D T → ‖T x - y‖ ≤ ‖x - y‖

/-- Definitional equality for `Optimization.IsQuasiNonexpansiveOn`. -/
theorem isQuasiNonexpansiveOn_def (D : Set E) (T : E → E) :
    IsQuasiNonexpansiveOn D T =
      (∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ fixedPointsOn D T → ‖T x - y‖ ≤ ‖x - y‖) :=
  rfl

/-- Characterization of `Optimization.IsQuasiNonexpansiveOn`. -/
@[grind =]
theorem isQuasiNonexpansiveOn_iff {D : Set E} {T : E → E} :
    IsQuasiNonexpansiveOn D T ↔
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ fixedPointsOn D T → ‖T x - y‖ ≤ ‖x - y‖ :=
  Iff.rfl

/-- Bridge between `_root_.IsQuasiNonexpansiveOn` and `Optimization.IsQuasiNonexpansiveOn`. -/
theorem isQuasiNonexpansiveOn_iff_withoutNonempty {D : Set E} {T : E → E} :
    _root_.IsQuasiNonexpansiveOn D T ↔ (fixedPointsOn D T).Nonempty ∧ IsQuasiNonexpansiveOn D T :=
  Iff.rfl

/-- Every operator nonexpansive on `D` is quasi-nonexpansive on `D`. -/
theorem IsQuasiNonexpansiveOn.of_isNonexpansiveOn {D : Set E} {T : E → E}
    (hT : IsNonexpansiveOn D T) : IsQuasiNonexpansiveOn D T := fun _ hx _ hy ↦ by
  simpa [hy.2.eq] using hT hx hy.1

/-- Closedness of `fixedPointsOn D T` for any quasi-nonexpansive operator on a closed set `D`,
proved without assuming continuity of `T`. -/
theorem IsQuasiNonexpansiveOn.isClosed_fixedPointsOn {D : Set E} (hD : IsClosed D) {T : E → E}
    (hT : IsQuasiNonexpansiveOn D T) : IsClosed (fixedPointsOn D T) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y l hy hl
  have hlD : l ∈ D := hD.isSeqClosed (fun k ↦ (hy k).1) hl
  refine ⟨hlD, ?_⟩
  have hbound : ∀ k : ℕ, ‖T l - l‖ ≤ 2 * ‖l - y k‖ := fun k ↦ by
    have h1 : ‖T l - y k‖ ≤ ‖l - y k‖ := hT hlD (hy k)
    calc ‖T l - l‖ = ‖(T l - y k) + (y k - l)‖ := by abel_nf
      _ ≤ ‖T l - y k‖ + ‖y k - l‖ := norm_add_le _ _
      _ ≤ ‖l - y k‖ + ‖y k - l‖ := by gcongr
      _ = 2 * ‖l - y k‖ := by rw [norm_sub_rev (y k) l]; ring
  have hnorm : Tendsto (fun k ↦ 2 * ‖l - y k‖) atTop (𝓝 0) := by
    have hl' : Tendsto (fun k ↦ ‖l - y k‖) atTop (𝓝 0) := by
      simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hl
    simpa using hl'.const_mul 2
  have hle0 : ‖T l - l‖ ≤ 0 := ge_of_tendsto hnorm (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Convexity of `fixedPointsOn D T` for a quasi-nonexpansive map on a convex subset `D` of a
strictly convex real normed space. -/
theorem IsQuasiNonexpansiveOn.convex_fixedPointsOn [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) {T : E → E} (hT : IsQuasiNonexpansiveOn D T) :
    Convex ℝ (fixedPointsOn D T) :=
  convex_fixedPointsOn_of_norm_sub_le hD hT

/-- The intersection `⋂ i, fixedPointsOn D (T i)` of fixed-point loci of a family of
quasi-nonexpansive operators on a closed subset `D` is closed. -/
theorem IsQuasiNonexpansiveOn.isClosed_iInter_fixedPointsOn {ι : Type*}
    {D : Set E} (hD : IsClosed D) {T : ι → E → E} (hT : ∀ i, IsQuasiNonexpansiveOn D (T i)) :
    IsClosed (⋂ i, fixedPointsOn D (T i)) :=
  isClosed_iInter fun i ↦ (hT i).isClosed_fixedPointsOn hD

/-- The intersection `⋂ i, fixedPointsOn D (T i)` of fixed-point loci of a family of
quasi-nonexpansive operators on a convex subset `D` of a strictly convex real normed space is
convex. -/
theorem IsQuasiNonexpansiveOn.convex_iInter_fixedPointsOn [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {ι : Type*} {D : Set E} (hD : Convex ℝ D) {T : ι → E → E}
    (hT : ∀ i, IsQuasiNonexpansiveOn D (T i)) :
    Convex ℝ (⋂ i, fixedPointsOn D (T i)) :=
  convex_iInter fun i ↦ (hT i).convex_fixedPointsOn hD

end QuasiNonexpansiveOn

/-! ### Strict and Set-Strict Quasi-Nonexpansiveness and List Composition -/

section StrictAndOpCompose

variable {E : Type*} [NormedAddCommGroup E]

/-- A map $T : E \to E$ is *strictly quasi-nonexpansive on $D \subseteq E$* if
$\|T(x) - y\| < \|x - y\|$ for every $x \in D \setminus (D \cap \mathrm{Fix}(T))$ and every
$y \in D \cap \mathrm{Fix}(T)$. -/
@[expose]
def IsStrictlyQuasiNonexpansiveOn (D : Set E) (T : E → E) : Prop :=
  ∀ ⦃x⦄, x ∈ D \ fixedPointsOn D T → ∀ ⦃y⦄, y ∈ fixedPointsOn D T → ‖T x - y‖ < ‖x - y‖

/-- Definitional equality for `Optimization.IsStrictlyQuasiNonexpansiveOn`. -/
theorem isStrictlyQuasiNonexpansiveOn_def (D : Set E) (T : E → E) :
    IsStrictlyQuasiNonexpansiveOn D T =
      (∀ ⦃x⦄, x ∈ D \ fixedPointsOn D T → ∀ ⦃y⦄, y ∈ fixedPointsOn D T → ‖T x - y‖ < ‖x - y‖) :=
  rfl

/-- Characterization of `Optimization.IsStrictlyQuasiNonexpansiveOn`. -/
@[grind =]
theorem isStrictlyQuasiNonexpansiveOn_iff {D : Set E} {T : E → E} :
    IsStrictlyQuasiNonexpansiveOn D T ↔
      ∀ ⦃x⦄, x ∈ D \ fixedPointsOn D T → ∀ ⦃y⦄, y ∈ fixedPointsOn D T → ‖T x - y‖ < ‖x - y‖ :=
  Iff.rfl

/-- A map $T : E \to E$ is *strictly quasi-nonexpansive on $D$ with respect to $C \subseteq E$*
if $C$ is a nonempty subset of $D \cap \mathrm{Fix}(T)$, $T$ is quasi-nonexpansive on $D$, and
$\|T(x) - y\| < \|x - y\|$ for all $x \in D \setminus (D \cap \mathrm{Fix}(T))$ and $y \in C$. -/
@[expose]
def IsSetStrictlyQuasiNonexpansiveOn (D C : Set E) (T : E → E) : Prop :=
  C.Nonempty ∧ C ⊆ fixedPointsOn D T ∧ _root_.IsQuasiNonexpansiveOn D T ∧
    ∀ ⦃x⦄, x ∈ D \ fixedPointsOn D T → ∀ ⦃y⦄, y ∈ C → ‖T x - y‖ < ‖x - y‖

/-- Definitional equality for `Optimization.IsSetStrictlyQuasiNonexpansiveOn`. -/
theorem isSetStrictlyQuasiNonexpansiveOn_def (D C : Set E) (T : E → E) :
    IsSetStrictlyQuasiNonexpansiveOn D C T =
      (C.Nonempty ∧ C ⊆ fixedPointsOn D T ∧ _root_.IsQuasiNonexpansiveOn D T ∧
        ∀ ⦃x⦄, x ∈ D \ fixedPointsOn D T → ∀ ⦃y⦄, y ∈ C → ‖T x - y‖ < ‖x - y‖) :=
  rfl

/-- Characterization of `Optimization.IsSetStrictlyQuasiNonexpansiveOn`. -/
@[grind =]
theorem isSetStrictlyQuasiNonexpansiveOn_iff {D C : Set E} {T : E → E} :
    IsSetStrictlyQuasiNonexpansiveOn D C T ↔
      C.Nonempty ∧ C ⊆ fixedPointsOn D T ∧ _root_.IsQuasiNonexpansiveOn D T ∧
        ∀ ⦃x⦄, x ∈ D \ fixedPointsOn D T → ∀ ⦃y⦄, y ∈ C → ‖T x - y‖ < ‖x - y‖ :=
  Iff.rfl

/-- Every strictly quasi-nonexpansive map on `D` is quasi-nonexpansive on `D`. -/
theorem IsQuasiNonexpansiveOn.of_isStrictlyQuasiNonexpansiveOn {D : Set E} {T : E → E}
    (hT : IsStrictlyQuasiNonexpansiveOn D T) : IsQuasiNonexpansiveOn D T := fun x hx p hp ↦ by
  by_cases hxF : x ∈ fixedPointsOn D T
  · rw [hxF.2.eq]
  · exact (hT ⟨hx, hxF⟩ hp).le

/-- Every strictly quasi-nonexpansive map on $D$ with a fixed point in $D$ is quasi-nonexpansive
on $D$. -/
theorem IsStrictlyQuasiNonexpansiveOn.isQuasiNonexpansiveOn {D : Set E} {T : E → E}
    (hT : IsStrictlyQuasiNonexpansiveOn D T) (hF : (fixedPointsOn D T).Nonempty) :
    _root_.IsQuasiNonexpansiveOn D T :=
  ⟨hF, IsQuasiNonexpansiveOn.of_isStrictlyQuasiNonexpansiveOn hT⟩

/-- Every strictly quasi-nonexpansive map on $D$ is strictly quasi-nonexpansive with respect to any
nonempty subset $C \subseteq D \cap \mathrm{Fix}(T)$. -/
theorem IsStrictlyQuasiNonexpansiveOn.isSetStrictlyQuasiNonexpansiveOn {D C : Set E} {T : E → E}
    (hT : IsStrictlyQuasiNonexpansiveOn D T) (hC_ne : C.Nonempty) (hCD : C ⊆ fixedPointsOn D T) :
    IsSetStrictlyQuasiNonexpansiveOn D C T :=
  ⟨hC_ne, hCD, hT.isQuasiNonexpansiveOn (hC_ne.mono hCD), fun _ hx _ hy ↦ hT hx (hCD hy)⟩

/-- Restriction monotonicity of set-strict quasi-nonexpansiveness to a nonempty subset
$C' \subseteq C$. -/
theorem IsSetStrictlyQuasiNonexpansiveOn.mono {D C C' : Set E} {T : E → E}
    (hT : IsSetStrictlyQuasiNonexpansiveOn D C T) (hC'_ne : C'.Nonempty) (hCC' : C' ⊆ C) :
    IsSetStrictlyQuasiNonexpansiveOn D C' T :=
  ⟨hC'_ne, hCC'.trans hT.2.1, hT.2.2.1, fun _ hx _ hy ↦ hT.2.2.2 hx (hCC' hy)⟩

/-- Set-strict quasi-nonexpansiveness with respect to the full fixed-point locus
$D \cap \mathrm{Fix}(T)$ is equivalent to nonemptiness of $D \cap \mathrm{Fix}(T)$ together with
strict quasi-nonexpansiveness on $D$. -/
theorem isSetStrictlyQuasiNonexpansiveOn_fixedPointsOn_iff {D : Set E} {T : E → E} :
    IsSetStrictlyQuasiNonexpansiveOn D (fixedPointsOn D T) T ↔
      (fixedPointsOn D T).Nonempty ∧ IsStrictlyQuasiNonexpansiveOn D T :=
  ⟨fun h ↦ ⟨h.1, h.2.2.2⟩,
    fun ⟨hF, hS⟩ ↦ hS.isSetStrictlyQuasiNonexpansiveOn hF Subset.rfl⟩

/-- Left-to-right composition of a list of self-maps on `α`: `opCompose [f₁, …, fₘ] = f₁ ∘ … ∘ fₘ`,
with `opCompose [] = id`. -/
@[expose]
def opCompose {α : Type*} : List (α → α) → α → α
  | [] => id
  | f :: fs => f ∘ opCompose fs

/-- Definitional fold characterization for `Optimization.opCompose`. -/
theorem opCompose_def {α : Type*} (L : List (α → α)) :
    opCompose L = L.foldr (· ∘ ·) id := by
  induction L with
  | nil => rfl
  | cons f fs ih => simp [opCompose, ih]

/-- Empty-list evaluation for `Optimization.opCompose`. -/
@[simp, grind =]
theorem opCompose_nil {α : Type*} : opCompose ([] : List (α → α)) = id := rfl

/-- Cons evaluation for `Optimization.opCompose`. -/
@[simp, grind =]
theorem opCompose_cons {α : Type*} (f : α → α) (fs : List (α → α)) :
    opCompose (f :: fs) = f ∘ opCompose fs := rfl

/-- Singleton-list evaluation for `Optimization.opCompose`. -/
theorem opCompose_singleton {α : Type*} (f : α → α) : opCompose [f] = f := rfl

/-- Append law for `Optimization.opCompose`: `opCompose (L₁ ++ L₂) = opCompose L₁ ∘ opCompose L₂`.
-/
theorem opCompose_append {α : Type*} (L₁ L₂ : List (α → α)) :
    opCompose (L₁ ++ L₂) = opCompose L₁ ∘ opCompose L₂ := by
  induction L₁ with | nil => rfl | cons f fs ih => simp [ih, Function.comp_assoc]

end StrictAndOpCompose

/-! ### Subset Firm Nonexpansiveness and Averagedness -/

section FirmlyNonexpansiveAndAveragedOn

variable {E : Type*} [NormedAddCommGroup E]

/-- A map $T : E \to E$ is *firmly nonexpansive on $D \subseteq E$* if
$\|T(x) - T(y)\|^2 + \|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$ for all $x, y \in D$. -/
@[expose]
def IsFirmlyNonexpansiveOn (D : Set E) (T : E → E) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- Definitional equality for `Optimization.IsFirmlyNonexpansiveOn`. -/
theorem isFirmlyNonexpansiveOn_def (D : Set E) (T : E → E) :
    IsFirmlyNonexpansiveOn D T =
      (∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D →
        ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :=
  rfl

/-- Characterization of `Optimization.IsFirmlyNonexpansiveOn`. -/
@[grind =]
theorem isFirmlyNonexpansiveOn_iff {D : Set E} {T : E → E} :
    IsFirmlyNonexpansiveOn D T ↔
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D →
        ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Squared-norm equivalence for `Optimization.IsFirmlyNonexpansiveOn`. -/
theorem isFirmlyNonexpansiveOn_iff_norm_sq_add_le {D : Set E} {T : E → E} :
    IsFirmlyNonexpansiveOn D T ↔
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D →
        ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- On `Set.univ`, `Optimization.IsFirmlyNonexpansiveOn` coincides with `IsFirmlyNonexpansive`. -/
theorem isFirmlyNonexpansiveOn_univ_iff {T : E → E} :
    IsFirmlyNonexpansiveOn Set.univ T ↔ IsFirmlyNonexpansive T := by
  simp [isFirmlyNonexpansiveOn_iff, isFirmlyNonexpansive_iff]

private lemma norm_sq_le_of_sq_le_sq {u v : E} (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at habs

/-- Every operator firmly nonexpansive on `D` is nonexpansive on `D`. -/
theorem IsFirmlyNonexpansiveOn.isNonexpansiveOn {D : Set E} {T : E → E}
    (hT : IsFirmlyNonexpansiveOn D T) : IsNonexpansiveOn D T := fun x hx y hy ↦ by
  have hsq : ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [hT hx hy, sq_nonneg ‖(x - T x) - (y - T y)‖]
  exact norm_sq_le_of_sq_le_sq hsq

/-- Every map that is firmly nonexpansive on `D` is quasi-nonexpansive on `D`
(`Optimization.IsQuasiNonexpansiveOn`, without requiring fixed points). -/
theorem IsQuasiNonexpansiveOn.of_isFirmlyNonexpansiveOn {D : Set E} {T : E → E}
    (hT : IsFirmlyNonexpansiveOn D T) : IsQuasiNonexpansiveOn D T :=
  IsQuasiNonexpansiveOn.of_isNonexpansiveOn hT.isNonexpansiveOn

/-- Every map that is firmly nonexpansive on $D$ with a fixed point in $D$ is quasi-nonexpansive
on $D$. -/
theorem IsFirmlyNonexpansiveOn.isQuasiNonexpansiveOn {D : Set E} {T : E → E}
    (hT : IsFirmlyNonexpansiveOn D T) (hF : (fixedPointsOn D T).Nonempty) :
    _root_.IsQuasiNonexpansiveOn D T :=
  hT.isNonexpansiveOn.isQuasiNonexpansiveOn hF

/-- Every map that is firmly nonexpansive on $D$ is strictly quasi-nonexpansive on $D$. -/
theorem IsFirmlyNonexpansiveOn.isStrictlyQuasiNonexpansiveOn {D : Set E} {T : E → E}
    (hT : IsFirmlyNonexpansiveOn D T) : IsStrictlyQuasiNonexpansiveOn D T := by
  intro x hx y hy
  have h := hT hx.1 hy.1
  have hne : x - T x ≠ 0 := fun heq ↦ hx.2 ⟨hx.1, (sub_eq_zero.mp heq).symm⟩
  have hpos : 0 < ‖x - T x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [hy.2.eq, sub_self, sub_zero] at h
  have hlt : ‖T x - y‖ ^ 2 < ‖x - y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (T x - y), norm_nonneg (x - y)]

/-- `Id - T` is firmly nonexpansive on `D` if and only if `T` is firmly nonexpansive on `D`. -/
theorem isFirmlyNonexpansiveOn_sub_id_iff {D : Set E} {T : E → E} :
    IsFirmlyNonexpansiveOn D (fun x ↦ x - T x) ↔ IsFirmlyNonexpansiveOn D T := by
  simp only [isFirmlyNonexpansiveOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [sub_sub_cancel x (T x), sub_sub_cancel y (T y), add_comm]

section InnerProduct

variable [InnerProductSpace ℝ E]

/-- Inner-product characterization of `Optimization.IsFirmlyNonexpansiveOn`:
$\|T(x) - T(y)\|^2 \le \langle T(x) - T(y), x - y \rangle$ for all $x, y \in D$. -/
theorem isFirmlyNonexpansiveOn_iff_inner {D : Set E} {T : E → E} :
    IsFirmlyNonexpansiveOn D T ↔
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  simp only [isFirmlyNonexpansiveOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  have hsub : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
  have hexp : ‖(x - y) - (T x - T y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪T x - T y, x - y⟫_ℝ + ‖T x - T y‖ ^ 2 := by
    rw [norm_sub_sq_real (x - y) (T x - T y), real_inner_comm]
  rw [hsub, hexp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- An operator `T` is firmly nonexpansive on `D` if and only if `2 • T - Id` is nonexpansive on
`D`. -/
theorem isFirmlyNonexpansiveOn_iff_two_smul_sub_id {D : Set E} {T : E → E} :
    IsFirmlyNonexpansiveOn D T ↔ IsNonexpansiveOn D (fun x ↦ (2 : ℝ) • T x - x) := by
  rw [isFirmlyNonexpansiveOn_iff_inner, isNonexpansiveOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  have hsub : ((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y) = (2 : ℝ) • (T x - T y) - (x - y) := by
    rw [smul_sub]; abel
  have hexp : ‖(2 : ℝ) • (T x - T y) - (x - y)‖ ^ 2 =
      4 * ‖T x - T y‖ ^ 2 - 4 * ⟪T x - T y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real ((2 : ℝ) • (T x - T y)) (x - y), norm_smul, Real.norm_ofNat,
      real_inner_smul_left]
    ring
  have hsq : ‖(2 : ℝ) • (T x - T y) - (x - y)‖ ≤ ‖x - y‖ ↔
      ‖(2 : ℝ) • (T x - T y) - (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, norm_sq_le_of_sq_le_sq⟩
  change ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ ↔ ‖((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)‖ ≤
    ‖x - y‖
  rw [hsub, hsq, hexp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Given `α ∈ ℝ`, an operator `T : E → E` is *`α`-averaged on `D : Set E`* if `α ∈ (0, 1]` and
there exists `R : E → E` nonexpansive on `D` such that `T x = (1 - α) • x + α • R x` for all
`x ∈ D`. -/
@[expose]
def IsAveragedOn (α : ℝ) (D : Set E) (T : E → E) : Prop :=
  α ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∃ R : E → E, IsNonexpansiveOn D R ∧ ∀ ⦃x⦄, x ∈ D → T x = (1 - α) • x + α • R x

/-- Definitional equality for `Optimization.IsAveragedOn`. -/
theorem isAveragedOn_def (α : ℝ) (D : Set E) (T : E → E) :
    IsAveragedOn α D T =
      (α ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∃ R : E → E, IsNonexpansiveOn D R ∧ ∀ ⦃x⦄, x ∈ D → T x = (1 - α) • x + α • R x) :=
  rfl

/-- Characterization of `Optimization.IsAveragedOn`. -/
@[grind =]
theorem isAveragedOn_iff {α : ℝ} {D : Set E} {T : E → E} :
    IsAveragedOn α D T ↔
      α ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∃ R : E → E, IsNonexpansiveOn D R ∧ ∀ ⦃x⦄, x ∈ D → T x = (1 - α) • x + α • R x :=
  Iff.rfl

theorem IsAveragedOn.pos {α : ℝ} {D : Set E} {T : E → E} (hT : IsAveragedOn α D T) : 0 < α :=
  hT.1.1

theorem IsAveragedOn.le_one {α : ℝ} {D : Set E} {T : E → E} (hT : IsAveragedOn α D T) : α ≤ 1 :=
  hT.1.2

/-- Every operator `α`-averaged on `D` is nonexpansive on `D`. -/
theorem IsAveragedOn.isNonexpansiveOn {α : ℝ} {D : Set E} {T : E → E} (hT : IsAveragedOn α D T) :
    IsNonexpansiveOn D T := by
  obtain ⟨⟨hα0, hα1⟩, R, hR, hTR⟩ := hT
  intro x hx y hy
  rw [hTR hx, hTR hy]
  have hsub : ((1 - α) • x + α • R x) - ((1 - α) • y + α • R y) =
      (1 - α) • (x - y) + α • (R x - R y) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsub]
  calc ‖(1 - α) • (x - y) + α • (R x - R y)‖
      ≤ ‖(1 - α) • (x - y)‖ + ‖α • (R x - R y)‖ := norm_add_le _ _
    _ = (1 - α) * ‖x - y‖ + α * ‖R x - R y‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr hα1), norm_smul_of_nonneg hα0.le]
    _ ≤ (1 - α) * ‖x - y‖ + α * ‖x - y‖ := by
        have hRx := hR hx hy
        gcongr
    _ = ‖x - y‖ := by ring

/-- `1`-averagedness on `D` coincides with nonexpansiveness on `D`. -/
theorem isAveragedOn_one_iff {D : Set E} {T : E → E} :
    IsAveragedOn 1 D T ↔ IsNonexpansiveOn D T := by
  refine ⟨IsAveragedOn.isNonexpansiveOn, fun hT ↦ ⟨⟨zero_lt_one, le_rfl⟩, T, hT, fun x _ ↦ ?_⟩⟩
  simp

/-- For `α < 1`, `IsAveragedOn α Set.univ T` coincides with `IsAveraged α T`. -/
theorem isAveragedOn_univ_iff_isAveraged {α : ℝ} (hα : α < 1) {T : E → E} :
    IsAveragedOn α Set.univ T ↔ IsAveraged α T := by
  rw [isAveragedOn_iff, isAveraged_iff]
  refine and_congr ⟨fun h ↦ ⟨h.1, hα⟩, fun h ↦ ⟨h.1, hα.le⟩⟩ ?_
  constructor
  · rintro ⟨R, hR, hTR⟩
    refine ⟨R, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ hTR (mem_univ x)⟩
    simpa [dist_eq_norm] using hR (mem_univ x) (mem_univ y)
  · rintro ⟨N, hN, hTN⟩
    refine ⟨N, fun x _ y _ ↦ ?_, fun x _ ↦ hTN x⟩
    simpa [dist_eq_norm] using hN.dist_le_mul x y

/-- Bridge from `IsAveraged α T` (`α ∈ (0, 1)`) to `IsAveragedOn α Set.univ T`. -/
theorem isAveragedOn_univ_of_isAveraged {α : ℝ} {T : E → E} (hT : IsAveraged α T) :
    IsAveragedOn α Set.univ T :=
  (isAveragedOn_univ_iff_isAveraged hT.1.2).mpr hT

/-- An operator is firmly nonexpansive on `D` if and only if it is `(1 / 2)`-averaged on `D`. -/
theorem isFirmlyNonexpansiveOn_iff_isAveragedOn_half {D : Set E} {T : E → E} :
    IsFirmlyNonexpansiveOn D T ↔ IsAveragedOn (1 / 2 : ℝ) D T := by
  rw [isFirmlyNonexpansiveOn_iff_two_smul_sub_id, isAveragedOn_iff]
  refine ⟨fun hR ↦ ⟨⟨by norm_num, by norm_num⟩, fun x ↦ (2 : ℝ) • T x - x, hR, fun x _ ↦ ?_⟩, ?_⟩
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_sub, smul_smul]
    norm_num
  · rintro ⟨-, R, hR, hTR⟩ x hx y hy
    have heq : ∀ z ∈ D, (2 : ℝ) • T z - z = R z := fun z hz ↦ by
      rw [hTR hz, smul_add, smul_smul, smul_smul]
      norm_num
    change ‖((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)‖ ≤ ‖x - y‖
    rw [heq x hx, heq y hy]
    exact hR hx hy

/-- Affine relaxation invariance for `IsAveragedOn`: for `α ∈ (0, 1]` and `μ ∈ (0, 1 / α]`, `T`
is `α`-averaged on `D` if and only if `(1 - μ) Id + μ T` is `(μ * α)`-averaged on `D`. -/
theorem isAveragedOn_krasnoselskiiAvg_iff {α μ : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / α)) (D : Set E) (T : E → E) :
    IsAveragedOn α D T ↔ IsAveragedOn (μ * α) D (krasnoselskiiAvg μ T) := by
  have hμα_mem : μ * α ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hμ.1 hα.1, (mul_le_mul_of_nonneg_right hμ.2 hα.1.le).trans_eq
      (one_div_mul_cancel hα.1.ne')⟩
  rw [isAveragedOn_iff, isAveragedOn_iff]
  refine ⟨fun ⟨_, R, hR, hTR⟩ ↦ ⟨hμα_mem, R, hR, fun x hx ↦ ?_⟩,
    fun ⟨_, R, hR, hGR⟩ ↦ ⟨hα, R, hR, fun x hx ↦ ?_⟩⟩
  · rw [krasnoselskiiAvg_apply, hTR hx]
    module
  · have hμ0 : μ ≠ 0 := hμ.1.ne'
    have hmul := hGR hx
    rw [krasnoselskiiAvg_apply] at hmul
    have hTμ : μ • T x = μ • ((1 - α) • x + α • R x) := by
      calc μ • T x = ((1 - μ) • x + μ • T x) - (1 - μ) • x := by rw [add_sub_cancel_left]
        _ = ((1 - μ * α) • x + (μ * α) • R x) - (1 - μ) • x := by rw [hmul]
        _ = μ • ((1 - α) • x + α • R x) := by module
    exact smul_right_injective E hμ0 hTμ

end InnerProduct

end FirmlyNonexpansiveAndAveragedOn

/-! ### Full-Space Averaged Decomposition and Krasnosel'ski\v{\i}--Mann Convergence -/

section FullSpaceAveraged

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every `α`-averaged operator `T : E → E` on `Set.univ` (`α ∈ (0, 1]`) admits a `1`-Lipschitz
operator `R : E → E` with `Function.fixedPoints T = Function.fixedPoints R`,
`T - Id = α • (R - Id)`, and `krasnoselskiiAvg μ T x = krasnoselskiiAvg (α * μ) R x`. -/
theorem IsAveragedOn.exists_lipschitzWith_one {α : ℝ} {T : E → E}
    (hT : IsAveragedOn α Set.univ T) :
    ∃ R : E → E, LipschitzWith 1 R ∧
      Function.fixedPoints T = Function.fixedPoints R ∧
      (∀ u : E, T u - u = α • (R u - u)) ∧
      (∀ (μ : ℝ) (u : E), krasnoselskiiAvg μ T u = krasnoselskiiAvg (α * μ) R u) := by
  obtain ⟨⟨hα0, _⟩, R, hR, hTR⟩ := hT
  have hR_lip : LipschitzWith 1 R := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using hR (mem_univ x) (mem_univ y)
  have hT_sub : ∀ u : E, T u - u = α • (R u - u) := fun u ↦ by
    rw [hTR (mem_univ u)]; module
  have hfix : Function.fixedPoints T = Function.fixedPoints R := by
    ext u
    change T u = u ↔ R u = u
    rw [← sub_eq_zero, ← sub_eq_zero (a := R u), hT_sub u, smul_eq_zero,
      or_iff_right hα0.ne']
  refine ⟨R, hR_lip, hfix, hT_sub, fun μ u ↦ ?_⟩
  rw [krasnoselskiiAvg_apply, krasnoselskiiAvg_apply, hTR (mem_univ u)]
  module

/-- Quantitative one-step squared-distance descent for `krasnoselskiiAvg μ T` with `μ ≥ 0`
whenever `T` is `α`-averaged on `Set.univ` (`α ∈ (0, 1]`) and `z ∈ Function.fixedPoints T`. -/
theorem IsAveragedOn.norm_krasnoselskiiAvg_sub_sq_le {α : ℝ} {T : E → E}
    (hT : IsAveragedOn α Set.univ T) {μ : ℝ} (hμ : 0 ≤ μ) (x : E)
    {z : E} (hz : z ∈ Function.fixedPoints T) :
    ‖krasnoselskiiAvg μ T x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - μ * (1 / α - μ) * ‖x - T x‖ ^ 2 := by
  have hα0 : 0 < α := hT.pos
  obtain ⟨R, hR, hfix, hT_sub, havg⟩ := hT.exists_lipschitzWith_one
  have hzR : R z = z := Function.mem_fixedPoints_iff.mp (hfix ▸ hz)
  have hRx : ‖R x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have hd : ‖R x - R z‖ ≤ ‖x - z‖ := by
      simpa [dist_eq_norm] using hR.dist_le_mul x z
    rw [hzR] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hsub : krasnoselskiiAvg μ T x - z =
      (1 - α * μ) • (x - z) + (α * μ) • (R x - z) := by
    rw [havg μ x, krasnoselskiiAvg_apply]
    module
  have hdiff : (x - z) - (R x - z) = x - R x := by abel
  have hxT : x - T x = α • (x - R x) := by
    rw [← neg_sub (T x) x, hT_sub x, ← smul_neg, neg_sub]
  have hterm : (α * μ) * (1 - α * μ) * ‖x - R x‖ ^ 2 = μ * (1 / α - μ) * ‖x - T x‖ ^ 2 := by
    rw [hxT, norm_smul_of_nonneg hα0.le, mul_pow]
    field_simp [hα0.ne']
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff, hterm]
  have hmul : (α * μ) * ‖R x - z‖ ^ 2 ≤ (α * μ) * ‖x - z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hRx (mul_nonneg hα0.le hμ)
  linarith

/-- Anchor distance nonexpansion for `krasnoselskiiAvg μ T` when `μ ∈ [0, 1 / α]`. -/
theorem IsAveragedOn.norm_krasnoselskiiAvg_sub_le {α : ℝ} {T : E → E}
    (hT : IsAveragedOn α Set.univ T) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / α) (x : E)
    {z : E} (hz : z ∈ Function.fixedPoints T) :
    ‖krasnoselskiiAvg μ T x - z‖ ≤ ‖x - z‖ := by
  have hsq := hT.norm_krasnoselskiiAvg_sub_sq_le hμ0 x hz
  have hnonneg : 0 ≤ μ * (1 / α - μ) * ‖x - T x‖ ^ 2 :=
    mul_nonneg (mul_nonneg hμ0 (sub_nonneg.mpr hμ1)) (sq_nonneg _)
  exact norm_sq_le_of_sq_le_sq (by linarith)

/-- Residual norm non-increase `‖T (T_μ x) - T_μ x‖ ≤ ‖T x - x‖` for `α`-averaged `T` on
`Set.univ` and `μ ∈ [0, 1 / α]`. -/
theorem IsAveragedOn.norm_sub_krasnoselskiiAvg_le {α : ℝ} {T : E → E}
    (hT : IsAveragedOn α Set.univ T) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / α) (x : E) :
    ‖T (krasnoselskiiAvg μ T x) - krasnoselskiiAvg μ T x‖ ≤ ‖T x - x‖ := by
  have hα0 : 0 < α := hT.pos
  obtain ⟨R, hR, -, hT_sub, havg⟩ := hT.exists_lipschitzWith_one
  set y := krasnoselskiiAvg μ T x
  have h1αμ : 0 ≤ 1 - α * μ := by
    have := mul_le_mul_of_nonneg_left hμ1 hα0.le
    rw [mul_one_div_cancel hα0.ne'] at this
    linarith
  have hy' : y = (1 - α * μ) • x + (α * μ) • R x := by
    change krasnoselskiiAvg μ T x = _
    rw [havg μ x, krasnoselskiiAvg_apply]
  have hy_diff : R y - y = (R y - R x) + (1 - α * μ) • (R x - x) := by
    nth_rw 2 [hy']
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hR_lip : ‖R y - R x‖ ≤ ‖y - x‖ := by
    simpa [dist_eq_norm] using hR.dist_le_mul y x
  have hyx : y - x = (α * μ) • (R x - x) := by
    change krasnoselskiiAvg μ T x - x = _
    rw [havg μ x, krasnoselskiiAvg_sub_self]
  calc ‖T y - y‖ = α * ‖R y - y‖ := by rw [hT_sub y, norm_smul_of_nonneg hα0.le]
    _ ≤ α * (‖R y - R x‖ + (1 - α * μ) * ‖R x - x‖) := by
        gcongr
        calc ‖R y - y‖ = ‖(R y - R x) + (1 - α * μ) • (R x - x)‖ := by rw [hy_diff]
          _ ≤ ‖R y - R x‖ + ‖(1 - α * μ) • (R x - x)‖ := norm_add_le _ _
          _ = ‖R y - R x‖ + (1 - α * μ) * ‖R x - x‖ := by rw [norm_smul_of_nonneg h1αμ]
    _ ≤ α * (‖y - x‖ + (1 - α * μ) * ‖R x - x‖) := by gcongr
    _ = α * (α * μ * ‖R x - x‖ + (1 - α * μ) * ‖R x - x‖) := by
        rw [hyx, norm_smul_of_nonneg (mul_nonneg hα0.le hμ0)]
    _ = α * ‖R x - x‖ := by ring
    _ = ‖T x - x‖ := by rw [hT_sub x, norm_smul_of_nonneg hα0.le]

/-- Weak convergence of Krasnosel'ski\v{\i}--Mann iterations of an `α`-averaged operator
`T : E → E` (`α ∈ (0, 1]`) on a real Hilbert space with `lam k ∈ [0, 1 / α]` and
`∑ lam k * (1 - α * lam k) = ∞`. -/
theorem IsAveragedOn.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann
    [CompleteSpace E] {α : ℝ} {T : E → E} (hT : IsAveragedOn α Set.univ T)
    (hfix : (Function.fixedPoints T).Nonempty) {lam : ℕ → ℝ}
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∀ k, lam k ≤ 1 / α)
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 - α * lam k))) (x₀ : E) :
    ∃! xStar : E, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (krasnoselskiiMann T lam x₀ k))
        atTop (𝓝 (toWeakSpace ℝ E xStar)) := by
  have hα0 : 0 < α := hT.pos
  obtain ⟨R, hR, hfixR, -, havg⟩ := hT.exists_lipschitzWith_one
  let μ : ℕ → ℝ := fun k ↦ α * lam k
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ mul_nonneg hα0.le (hlam0 k)
  have hμ1 : ∀ k, μ k ≤ 1 := fun k ↦ by
    dsimp only [μ]
    calc α * lam k ≤ α * (1 / α) := mul_le_mul_of_nonneg_left (hlam1 k) hα0.le
      _ = 1 := mul_one_div_cancel hα0.ne'
  have hkm : krasnoselskiiMann T lam x₀ = krasnoselskiiMann R μ x₀ := by
    ext k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [krasnoselskiiMann_succ, ih]
      exact havg (lam k) (krasnoselskiiMann R μ x₀ k)
  have hdiv_μ : ¬ Summable (fun k ↦ μ k * (1 - μ k)) := fun hsum ↦ hdiv <| by
    have heq : (fun k ↦ lam k * (1 - α * lam k)) =
        fun k ↦ α⁻¹ * (μ k * (1 - μ k)) := by
      ext k; dsimp only [μ]; field_simp [hα0.ne']
    rw [heq]
    exact hsum.mul_left α⁻¹
  have hfejer : Metric.IsFejerMonotone (Function.fixedPoints T) (krasnoselskiiMann R μ x₀) := by
    rw [hfixR]
    exact isFejerMonotone_fixedPoints_krasnoselskiiMann hR hμ0 hμ1 x₀
  have hres : Tendsto (fun k ↦ krasnoselskiiMann R μ x₀ k - R (krasnoselskiiMann R μ x₀ k))
      atTop (𝓝 0) :=
    tendsto_sub_krasnoselskiiMann_zero hR hμ0 hμ1 hdiv_μ x₀ (hfixR ▸ hfix)
  rw [hkm]
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace hfix fun φ hφ z hz ↦ ?_
  rw [hfixR]
  exact isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero hR hz
    (by simpa using (hres.comp hφ.tendsto_atTop).norm)

end FullSpaceAveraged

/-! ### Metric Projection and Common Fixed-Point Geometry -/

section MetricProjectionAndCommonFixedPoints

section HilbertProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a Hilbert space, the metric projection `Metric.nearestPointProj C` onto any nonempty closed
convex subset $C$ is firmly nonexpansive on every subset $D \subseteq H$. -/
theorem isFirmlyNonexpansiveOn_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (D : Set H) :
    IsFirmlyNonexpansiveOn D (Metric.nearestPointProj C) := by
  rw [isFirmlyNonexpansiveOn_iff_inner]
  intro x _ y _
  set px := Metric.nearestPointProj C x
  set py := Metric.nearestPointProj C y
  have hpx := VariationalAnalysis.mem_convexNormalCone_iff.mp
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv x)
  have hpy := VariationalAnalysis.mem_convexNormalCone_iff.mp
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv y)
  have hx_le : ⟪x - px, py - px⟫_ℝ ≤ 0 := hpx.2 py hpy.1
  have hy_le : ⟪y - py, px - py⟫_ℝ ≤ 0 := hpy.2 px hpx.1
  have hdiff : ⟪px - py, px - py⟫_ℝ - ⟪x - y, px - py⟫_ℝ =
      ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
    have h1 : (px - py) - (x - y) = (y - py) - (x - px) := by abel
    have h2 : py - px = -(px - py) := by abel
    rw [← inner_sub_left, h1, inner_sub_left, h2, inner_neg_right]; ring
  have hle : ⟪px - py, px - py⟫_ℝ ≤ ⟪x - y, px - py⟫_ℝ := by linarith
  simpa [real_inner_self_eq_norm_sq, real_inner_comm] using hle

/-- In a Hilbert space, `Metric.nearestPointProj C` onto a nonempty closed convex subset $C$ is
firmly nonexpansive on the entire space. -/
theorem isFirmlyNonexpansiveOn_univ_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansiveOn Set.univ (Metric.nearestPointProj C) :=
  isFirmlyNonexpansiveOn_nearestPointProj hC_ne hC_closed hC_conv Set.univ

/-- If $C \subseteq D$ is nonempty, closed, and convex in a Hilbert space, then
`Metric.nearestPointProj C` maps $D$ into $D$. -/
theorem mapsTo_nearestPointProj [CompleteSpace H] {C D : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hCD : C ⊆ D) :
    Set.MapsTo (Metric.nearestPointProj C) D D := fun x _ ↦
  hCD (Metric.nearestPointProj_mem_of_mem_unpSet
    (by rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial))

/-- If $C \subseteq D$ is nonempty, closed, and convex in a Hilbert space, then the fixed-point
locus of `Metric.nearestPointProj C` on $D$ equals $C$. -/
theorem fixedPointsOn_nearestPointProj [CompleteSpace H] {C D : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hCD : C ⊆ D) :
    fixedPointsOn D (Metric.nearestPointProj C) = C := by
  ext x; simp only [mem_fixedPointsOn_iff, Function.IsFixedPt]
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hx ↦ ⟨hCD hx, Metric.nearestPointProj_of_mem hx⟩⟩
  rw [← hx]; exact Metric.nearestPointProj_mem_of_mem_unpSet
    (by rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial)

end HilbertProjection

/-- The intersection $\bigcap_{i} (D \cap \mathrm{Fix}(T_i))$ of fixed-point loci of a family
of nonexpansive maps on a closed subset $D$ is closed. -/
theorem isClosed_iInter_fixedPointsOn {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    {D : Set E} (hD : IsClosed D) {T : ι → E → E} (hT : ∀ i, IsNonexpansiveOn D (T i)) :
    IsClosed (⋂ i, fixedPointsOn D (T i)) :=
  isClosed_iInter fun i ↦ (hT i).isClosed_fixedPointsOn hD

/-- The intersection $\bigcap_{i} (D \cap \mathrm{Fix}(T_i))$ of fixed-point loci of a family
of nonexpansive maps on a convex subset $D$ of a real inner product space is convex. -/
theorem convex_iInter_fixedPointsOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {D : Set H} (hD : Convex ℝ D) {T : ι → H → H}
    (hT : ∀ i, IsNonexpansiveOn D (T i)) :
    Convex ℝ (⋂ i, fixedPointsOn D (T i)) :=
  convex_iInter fun i ↦ (hT i).convex_fixedPointsOn hD

/-- The intersection $\bigcap_{i} (D \cap \mathrm{Fix}(T_i))$ of fixed-point loci of a family
of quasi-nonexpansive maps on a convex subset $D$ of a strictly convex real normed space is
convex. -/
theorem convex_iInter_fixedPointsOn_of_isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {ι : Type*} {D : Set E} (hD : Convex ℝ D)
    {T : ι → E → E} (hT : ∀ i, _root_.IsQuasiNonexpansiveOn D (T i)) :
    Convex ℝ (⋂ i, fixedPointsOn D (T i)) :=
  convex_iInter fun i ↦ (hT i).convex_fixedPointsOn hD

end MetricProjectionAndCommonFixedPoints

/-! ### Compositions of Nonexpansive and Strictly Quasi-Nonexpansive Operators -/

section Compositions

variable {E : Type*} [NormedAddCommGroup E]

/-- If $T_1, T_2$ are nonexpansive on $D$ and $T_2(D) \subseteq D$, then $T_1 \circ T_2$ is
nonexpansive on $D$. -/
theorem IsNonexpansiveOn.comp {D : Set E} {T₁ T₂ : E → E}
    (hT₁ : IsNonexpansiveOn D T₁) (hT₂ : IsNonexpansiveOn D T₂) (hMaps₂ : Set.MapsTo T₂ D D) :
    IsNonexpansiveOn D (T₁ ∘ T₂) :=
  fun _ hx _ hy ↦ (hT₁ (hMaps₂ hx) (hMaps₂ hy)).trans (hT₂ hx hy)

/-- If $T_1, T_2$ are strictly quasi-nonexpansive on $D$, $T_2(D) \subseteq D$, and
$D \cap \mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$ is nonempty, then
$D \cap \mathrm{Fix}(T_1 \circ T_2) = (D \cap \mathrm{Fix}(T_1)) \cap (D \cap \mathrm{Fix}(T_2))$.
-/
theorem IsStrictlyQuasiNonexpansiveOn.fixedPointsOn_comp {D : Set E} {T₁ T₂ : E → E}
    (hT₁ : IsStrictlyQuasiNonexpansiveOn D T₁) (hT₂ : IsStrictlyQuasiNonexpansiveOn D T₂)
    (hMaps₂ : Set.MapsTo T₂ D D) (hFix : (fixedPointsOn D T₁ ∩ fixedPointsOn D T₂).Nonempty) :
    fixedPointsOn D (T₁ ∘ T₂) = fixedPointsOn D T₁ ∩ fixedPointsOn D T₂ := by
  obtain ⟨p, hp₁, hp₂⟩ := hFix
  have hQ₁ : _root_.IsQuasiNonexpansiveOn D T₁ := hT₁.isQuasiNonexpansiveOn ⟨p, hp₁⟩
  ext x; simp only [mem_inter_iff, mem_fixedPointsOn_iff, Function.IsFixedPt, Function.comp_apply]
  refine ⟨fun ⟨hxD, hcomp⟩ ↦ ?_, fun ⟨⟨hxD, hx₁⟩, ⟨_, hx₂⟩⟩ ↦ ⟨hxD, by rw [hx₂, hx₁]⟩⟩
  have hx₂ : x ∈ fixedPointsOn D T₂ := by
    by_contra hx_not
    have hlt : ‖T₂ x - p‖ < ‖x - p‖ := hT₂ ⟨hxD, hx_not⟩ hp₂
    have hle : ‖T₁ (T₂ x) - p‖ ≤ ‖T₂ x - p‖ := hQ₁.2 (hMaps₂ hxD) hp₁
    rw [hcomp] at hle; exact (hle.trans_lt hlt).false
  refine ⟨⟨hxD, ?_⟩, hx₂⟩; rwa [hx₂.2.eq] at hcomp

/-- If $T_1, T_2$ are strictly quasi-nonexpansive on $D$, $T_2(D) \subseteq D$, and
$D \cap \mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$ is nonempty, then $T_1 \circ T_2$ is strictly
quasi-nonexpansive on $D$. -/
theorem IsStrictlyQuasiNonexpansiveOn.comp {D : Set E} {T₁ T₂ : E → E}
    (hT₁ : IsStrictlyQuasiNonexpansiveOn D T₁) (hT₂ : IsStrictlyQuasiNonexpansiveOn D T₂)
    (hMaps₂ : Set.MapsTo T₂ D D) (hFix : (fixedPointsOn D T₁ ∩ fixedPointsOn D T₂).Nonempty) :
    IsStrictlyQuasiNonexpansiveOn D (T₁ ∘ T₂) := by
  intro x hx y hy
  rw [hT₁.fixedPointsOn_comp hT₂ hMaps₂ hFix] at hx hy
  obtain ⟨p, hp₁, _⟩ := hFix
  have hQ₁ : _root_.IsQuasiNonexpansiveOn D T₁ := hT₁.isQuasiNonexpansiveOn ⟨p, hp₁⟩
  by_cases hx₂ : x ∈ fixedPointsOn D T₂
  · have hx₁ : x ∉ fixedPointsOn D T₁ := fun h ↦ hx.2 ⟨h, hx₂⟩
    change ‖T₁ (T₂ x) - y‖ < ‖x - y‖; rw [hx₂.2.eq]; exact hT₁ ⟨hx.1, hx₁⟩ hy.1
  · exact (hQ₁.2 (hMaps₂ hx.1) hy.1).trans_lt (hT₂ ⟨hx.1, hx₂⟩ hy.2)

/-- If every operator in `L` maps `D` into `D`, then `Optimization.opCompose L` maps `D` into
`D`. -/
theorem mapsTo_opCompose {α : Type*} {D : Set α} {L : List (α → α)}
    (hMaps : ∀ T ∈ L, Set.MapsTo T D D) : Set.MapsTo (opCompose L) D D := by
  induction L with
  | nil => exact Set.mapsTo_id D
  | cons T ts ih =>
    rw [opCompose_cons]; exact (hMaps T (by simp)).comp (ih fun S hS ↦ hMaps S (by simp [hS]))

/-- If every operator in `L` maps `D` into `D` and is nonexpansive on `D`, then
`Optimization.opCompose L` is nonexpansive on `D`. -/
theorem isNonexpansiveOn_opCompose {D : Set E} {L : List (E → E)}
    (hMaps : ∀ T ∈ L, Set.MapsTo T D D) (hNE : ∀ T ∈ L, IsNonexpansiveOn D T) :
    IsNonexpansiveOn D (opCompose L) := by
  induction L with
  | nil => intro x _ y _; simp
  | cons T ts ih =>
    rw [opCompose_cons]
    exact IsNonexpansiveOn.comp (hNE T (by simp))
      (ih (fun S hS ↦ hMaps S (by simp [hS])) (fun S hS ↦ hNE S (by simp [hS])))
      (mapsTo_opCompose fun S hS ↦ hMaps S (by simp [hS]))

/-- For a nonempty list `L` of operators, the indexed intersection of `fixedPointsOn D T` over
`T ∈ L` equals `{x ∈ D | ∀ T ∈ L, T x = x}`. -/
theorem biInter_fixedPointsOn_eq {E' : Type*} {D : Set E'} {L : List (E' → E')} (hL : L ≠ []) :
    (⋂ T ∈ L, fixedPointsOn D T) = {x ∈ D | ∀ T ∈ L, T x = x} := by
  obtain ⟨T₀, hT₀⟩ := List.exists_mem_of_ne_nil L hL
  ext x; simp only [Set.mem_iInter, mem_fixedPointsOn_iff, Function.IsFixedPt, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨(h T₀ hT₀).1, fun T hT ↦ (h T hT).2⟩, fun ⟨hxD, h⟩ T hT ↦ ⟨hxD, h T hT⟩⟩

private lemma opCompose_fixed_and_sqne_aux {D : Set E} :
    ∀ (L : List (E → E)), L ≠ [] →
      (∀ T ∈ L, Set.MapsTo T D D) →
      (∀ T ∈ L, IsStrictlyQuasiNonexpansiveOn D T) →
      (⋂ T ∈ L, fixedPointsOn D T).Nonempty →
      fixedPointsOn D (opCompose L) = ⋂ T ∈ L, fixedPointsOn D T ∧
        IsStrictlyQuasiNonexpansiveOn D (opCompose L)
  | [], hL, _, _, _ => absurd rfl hL
  | [T], _, _, hSQ, _ => by
    have hfp : fixedPointsOn D (opCompose [T]) = ⋂ S ∈ ([T] : List (E → E)), fixedPointsOn D S := by
      rw [opCompose_singleton]; ext x; simp
    exact ⟨hfp, by rw [opCompose_singleton]; exact hSQ T (by simp)⟩
  | T :: T' :: ts, _, hMaps, hSQ, hFix => by
    have hL' : T' :: ts ≠ [] := List.cons_ne_nil T' ts
    have hInter : (⋂ S ∈ T :: T' :: ts, fixedPointsOn D S) =
        fixedPointsOn D T ∩ ⋂ S ∈ T' :: ts, fixedPointsOn D S := by
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp]
    rw [hInter] at hFix ⊢
    obtain ⟨ih_fp, ih_sq⟩ := opCompose_fixed_and_sqne_aux (T' :: ts) hL'
      (fun S hS ↦ hMaps S (List.mem_cons_of_mem T hS))
      (fun S hS ↦ hSQ S (List.mem_cons_of_mem T hS))
      (by obtain ⟨p, _, hp⟩ := hFix; exact ⟨p, hp⟩)
    have hFix' : (fixedPointsOn D T ∩ fixedPointsOn D (opCompose (T' :: ts))).Nonempty := by
      rwa [ih_fp]
    have hMaps' : Set.MapsTo (opCompose (T' :: ts)) D D :=
      mapsTo_opCompose fun S hS ↦ hMaps S (List.mem_cons_of_mem T hS)
    have hT : IsStrictlyQuasiNonexpansiveOn D T := hSQ T (by simp)
    rw [opCompose_cons]
    refine ⟨?_, hT.comp ih_sq hMaps' hFix'⟩
    rw [hT.fixedPointsOn_comp ih_sq hMaps' hFix', ih_fp]

/-- For a nonempty list `L` of $D$-invariant strictly quasi-nonexpansive operators with a common
fixed point in $D$, the fixed-point locus of `Optimization.opCompose L` on $D$ equals the
intersection of the fixed-point loci of the factors. -/
theorem fixedPointsOn_opCompose_of_isStrictlyQuasiNonexpansiveOn {D : Set E} {L : List (E → E)}
    (hL : L ≠ []) (hMaps : ∀ T ∈ L, Set.MapsTo T D D)
    (hSQ : ∀ T ∈ L, IsStrictlyQuasiNonexpansiveOn D T)
    (hFix : (⋂ T ∈ L, fixedPointsOn D T).Nonempty) :
    fixedPointsOn D (opCompose L) = ⋂ T ∈ L, fixedPointsOn D T :=
  (opCompose_fixed_and_sqne_aux L hL hMaps hSQ hFix).1

/-- For a nonempty list `L` of $D$-invariant strictly quasi-nonexpansive operators with a common
fixed point in $D$, `fixedPointsOn D (opCompose L) = {x ∈ D | ∀ T ∈ L, T x = x}`. -/
theorem fixedPointsOn_opCompose_eq_setOf_of_isStrictlyQuasiNonexpansiveOn {D : Set E}
    {L : List (E → E)} (hL : L ≠ []) (hMaps : ∀ T ∈ L, Set.MapsTo T D D)
    (hSQ : ∀ T ∈ L, IsStrictlyQuasiNonexpansiveOn D T)
    (hFix : ∃ p ∈ D, ∀ T ∈ L, T p = p) :
    fixedPointsOn D (opCompose L) = {x ∈ D | ∀ T ∈ L, T x = x} := by
  have hFix' : (⋂ T ∈ L, fixedPointsOn D T).Nonempty := by
    rw [biInter_fixedPointsOn_eq hL]; exact hFix
  rw [fixedPointsOn_opCompose_of_isStrictlyQuasiNonexpansiveOn hL hMaps hSQ hFix',
    biInter_fixedPointsOn_eq hL]

/-- If every operator in `L` maps `D` into `D` and is strictly quasi-nonexpansive on `D` with a
common fixed point in `⋂ T ∈ L, fixedPointsOn D T`, then `Optimization.opCompose L` is strictly
quasi-nonexpansive on `D`. -/
theorem isStrictlyQuasiNonexpansiveOn_opCompose {D : Set E} {L : List (E → E)}
    (hMaps : ∀ T ∈ L, Set.MapsTo T D D) (hSQ : ∀ T ∈ L, IsStrictlyQuasiNonexpansiveOn D T)
    (hFix : (⋂ T ∈ L, fixedPointsOn D T).Nonempty) :
    IsStrictlyQuasiNonexpansiveOn D (opCompose L) := by
  cases L with
  | nil => intro x hx; simp [opCompose_nil, fixedPointsOn_def] at hx
  | cons T ts =>
    exact (opCompose_fixed_and_sqne_aux (T :: ts) (List.cons_ne_nil T ts) hMaps hSQ hFix).2

end Compositions

/-! ### Finite Convex Combinations -/

section FiniteConvexCombinations

/-- A convex combination of $D$-invariant operators on a convex set $D$ maps $D$ into $D$. -/
theorem mapsTo_sum_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {D : Set E}
    (hD : Convex ℝ D) {s : Finset ι} {w : ι → ℝ} {T : ι → E → E}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (hMaps : ∀ i ∈ s, Set.MapsTo (T i) D D) :
    Set.MapsTo (fun x ↦ ∑ i ∈ s, w i • T i x) D D :=
  fun _ hx ↦ hD.sum_mem hw₀ hw₁ fun i hi ↦ hMaps i hi hx

/-- A finite convex combination of nonexpansive operators on $D$ is nonexpansive on $D$. -/
theorem isNonexpansiveOn_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {D : Set E} {s : Finset ι} {w : ι → ℝ} {T : ι → E → E}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (hT : ∀ i ∈ s, IsNonexpansiveOn D (T i)) :
    IsNonexpansiveOn D (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  intro x hx y hy
  rw [show (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y) = ∑ i ∈ s, w i • (T i x - T i y) from by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm]
  calc ‖∑ i ∈ s, w i • (T i x - T i y)‖ ≤ ∑ i ∈ s, ‖w i • (T i x - T i y)‖ := norm_sum_le s _
    _ = ∑ i ∈ s, w i * ‖T i x - T i y‖ := Finset.sum_congr rfl fun i hi ↦
        by rw [norm_smul, Real.norm_of_nonneg (hw₀ i hi)]
    _ ≤ ∑ i ∈ s, w i * ‖x - y‖ :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hT i hi hx hy) (hw₀ i hi)
    _ = (∑ i ∈ s, w i) * ‖x - y‖ := (Finset.sum_mul s w ‖x - y‖).symm
    _ = ‖x - y‖ := by rw [hw₁, one_mul]

private lemma sum_smul_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {w : ι → ℝ} (hw₁ : ∑ i ∈ s, w i = 1) (f : ι → E) (y : E) :
    (∑ i ∈ s, w i • f i) - y = ∑ i ∈ s, w i • (f i - y) := by
  conv_lhs => rw [← one_smul ℝ y, ← hw₁, Finset.sum_smul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (f i) y).symm

/-- In a real inner product space, the fixed-point locus on $D$ of a strictly positive finite
convex combination of quasi-nonexpansive operators on $D$ with a common fixed point equals the
common fixed-point locus $\bigcap_{i \in s} (D \cap \mathrm{Fix}(T_i))$. -/
theorem fixedPointsOn_sum_smul_eq_biInter_of_isQuasiNonexpansiveOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} {D : Set H} {s : Finset ι}
    {w : ι → ℝ} {T : ι → H → H} (hw₀ : ∀ i ∈ s, 0 < w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hT : ∀ i ∈ s, _root_.IsQuasiNonexpansiveOn D (T i))
    (hFix : (⋂ i ∈ s, fixedPointsOn D (T i)).Nonempty) :
    fixedPointsOn D (fun x ↦ ∑ i ∈ s, w i • T i x) = ⋂ i ∈ s, fixedPointsOn D (T i) := by
  have hs_ne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty] at hw₁
    exact zero_ne_one hw₁
  obtain ⟨p, hp⟩ := hFix
  simp only [Set.mem_iInter] at hp
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_iInter, Function.IsFixedPt]
  constructor
  · rintro ⟨hxD, hSx⟩
    have hvar := Finset.sum_mul_norm_sub_sq_eq s hw₁ p (fun i ↦ T i x)
    change ∑ i ∈ s, w i • T i x = x at hSx
    rw [hSx, norm_sub_rev p x] at hvar
    have hle : ∑ i ∈ s, w i * ‖p - T i x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
      calc ∑ i ∈ s, w i * ‖p - T i x‖ ^ 2
          = ∑ i ∈ s, w i * ‖T i x - p‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
        _ ≤ ∑ i ∈ s, w i * ‖x - p‖ ^ 2 := Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) ((hT i hi).2 hxD (hp i hi)) 2) (hw₀ i hi).le
        _ = ‖x - p‖ ^ 2 := by rw [← Finset.sum_mul, hw₁, one_mul]
    have hsum_zero : ∑ i ∈ s, w i * ‖x - T i x‖ ^ 2 = 0 := by
      refine le_antisymm (by linarith) ?_
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw₀ i hi).le (sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg
      fun i hi ↦ mul_nonneg (hw₀ i hi).le (sq_nonneg _)] at hsum_zero
    intro i hi; refine ⟨hxD, ?_⟩
    rcases mul_eq_zero.mp (hsum_zero i hi) with hwi | hnorm
    · exact absurd hwi (hw₀ i hi).ne'
    · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm
  · intro hx; obtain ⟨i₀, hi₀⟩ := hs_ne; refine ⟨(hx i₀ hi₀).1, ?_⟩
    calc ∑ i ∈ s, w i • T i x = ∑ i ∈ s, w i • x :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(hx i hi).2]
      _ = (∑ i ∈ s, w i) • x := (Finset.sum_smul (s := s) (f := w) (x := x)).symm
      _ = x := by rw [hw₁, one_smul]

private lemma norm_sum_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (f : ι → E) (y : E) {r : ℝ} (h : ∀ i ∈ s, ‖f i - y‖ ≤ r) :
    ‖(∑ i ∈ s, w i • f i) - y‖ ≤ r := by
  rw [sum_smul_sub_eq s hw₁ f y]
  calc ‖∑ i ∈ s, w i • (f i - y)‖ ≤ ∑ i ∈ s, ‖w i • (f i - y)‖ := norm_sum_le s _
    _ = ∑ i ∈ s, w i * ‖f i - y‖ := Finset.sum_congr rfl fun i hi ↦
        by rw [norm_smul, Real.norm_of_nonneg (hw₀ i hi)]
    _ ≤ ∑ i ∈ s, w i * r :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi) (hw₀ i hi)
    _ = (∑ i ∈ s, w i) * r := (Finset.sum_mul s w r).symm
    _ = r := by rw [hw₁, one_mul]

/-- A strictly positive finite convex combination of quasi-nonexpansive operators on $D$ with a
common fixed point in $D$ is quasi-nonexpansive on $D$. -/
theorem isQuasiNonexpansiveOn_sum_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {D : Set H} {s : Finset ι} {w : ι → ℝ} {T : ι → H → H}
    (hw₀ : ∀ i ∈ s, 0 < w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hT : ∀ i ∈ s, _root_.IsQuasiNonexpansiveOn D (T i))
    (hFix : (⋂ i ∈ s, fixedPointsOn D (T i)).Nonempty) :
    _root_.IsQuasiNonexpansiveOn D (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  have hfp := fixedPointsOn_sum_smul_eq_biInter_of_isQuasiNonexpansiveOn hw₀ hw₁ hT hFix
  refine ⟨by rwa [hfp], fun x hx p hp ↦ ?_⟩
  rw [hfp, Set.mem_iInter₂] at hp
  exact norm_sum_smul_sub_le s (fun i hi ↦ (hw₀ i hi).le) hw₁ (fun i ↦ T i x) p fun i hi ↦
    (hT i hi).2 hx (hp i hi)

/-- A strictly positive finite convex combination of operators that are strictly quasi-nonexpansive
on $D$ with respect to $C$ is again strictly quasi-nonexpansive on $D$ with respect to $C$. -/
theorem isSetStrictlyQuasiNonexpansiveOn_sum_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} {D C : Set H} {s : Finset ι} {w : ι → ℝ} {T : ι → H → H}
    (hw₀ : ∀ i ∈ s, 0 < w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hT : ∀ i ∈ s, IsSetStrictlyQuasiNonexpansiveOn D C (T i)) :
    IsSetStrictlyQuasiNonexpansiveOn D C (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  have hs_ne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty] at hw₁
    exact zero_ne_one hw₁
  obtain ⟨i₀, hi₀⟩ := hs_ne
  have hC_ne : C.Nonempty := (hT i₀ hi₀).1
  have hQ : ∀ i ∈ s, _root_.IsQuasiNonexpansiveOn D (T i) := fun i hi ↦ (hT i hi).2.2.1
  have hFix : (⋂ i ∈ s, fixedPointsOn D (T i)).Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hC_ne; exact ⟨p₀, Set.mem_iInter₂.mpr fun i hi ↦ (hT i hi).2.1 hp₀⟩
  have hfp := fixedPointsOn_sum_smul_eq_biInter_of_isQuasiNonexpansiveOn hw₀ hw₁ hQ hFix
  have hCD : C ⊆ fixedPointsOn D (fun x ↦ ∑ i ∈ s, w i • T i x) := by
    rw [hfp]; exact Set.subset_iInter₂ fun i hi ↦ (hT i hi).2.1
  refine ⟨hC_ne, hCD, isQuasiNonexpansiveOn_sum_smul hw₀ hw₁ hQ hFix, fun x hx y hy ↦ ?_⟩
  have hx_not : x ∉ ⋂ i ∈ s, fixedPointsOn D (T i) := by rw [← hfp]; exact hx.2
  simp only [Set.mem_iInter, not_forall] at hx_not
  obtain ⟨j, hj, hjx⟩ := hx_not
  have hlt_j : w j * ‖T j x - y‖ < w j * ‖x - y‖ :=
    mul_lt_mul_of_pos_left ((hT j hj).2.2.2 ⟨hx.1, hjx⟩ hy) (hw₀ j hj)
  have hle_i : ∀ i ∈ s, w i * ‖T i x - y‖ ≤ w i * ‖x - y‖ := fun i hi ↦
    mul_le_mul_of_nonneg_left ((hT i hi).2.2.1.2 hx.1 ((hT i hi).2.1 hy)) (hw₀ i hi).le
  rw [sum_smul_sub_eq s hw₁ (fun i ↦ T i x) y]
  calc ‖∑ i ∈ s, w i • (T i x - y)‖
      ≤ ∑ i ∈ s, ‖w i • (T i x - y)‖ := norm_sum_le s _
    _ = ∑ i ∈ s, w i * ‖T i x - y‖ := Finset.sum_congr rfl fun i hi ↦
        by rw [norm_smul, Real.norm_of_nonneg (hw₀ i hi).le]
    _ < ∑ i ∈ s, w i * ‖x - y‖ := Finset.sum_lt_sum hle_i ⟨j, hj, hlt_j⟩
    _ = (∑ i ∈ s, w i) * ‖x - y‖ := (Finset.sum_mul s w ‖x - y‖).symm
    _ = ‖x - y‖ := by rw [hw₁, one_mul]

end FiniteConvexCombinations

/-! ### Summable Convex Combinations -/

section SummableConvexCombinations

private lemma nonempty_of_hasSum_one {ι : Type*} {w : ι → ℝ} (hw₁ : HasSum w 1) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact one_ne_zero (hw₁.unique hasSum_empty)

/-- In a Banach space, for any family of quasi-nonexpansive operators on $D$ sharing a common fixed
point in $D$ and any summable nonnegative weights with $\sum_i w_i = 1$, the series
$\sum_i w_i T_i(x)$ is summable at every $x \in D$. -/
theorem summable_smul_of_isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ι : Type*} {D : Set E} {w : ι → ℝ} {T : ι → E → E}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : HasSum w 1) (hT : ∀ i, _root_.IsQuasiNonexpansiveOn D (T i))
    (hFix : (⋂ i, fixedPointsOn D (T i)).Nonempty) {x : E} (hx : x ∈ D) :
    Summable (fun i ↦ w i • T i x) := by
  obtain ⟨p, hp⟩ := hFix
  rw [Set.mem_iInter] at hp
  refine Summable.of_norm_bounded (hw₁.summable.mul_right (‖x - p‖ + ‖p‖)) fun i ↦ ?_
  have hbd : ‖T i x‖ ≤ ‖x - p‖ + ‖p‖ := by
    rw [show T i x = (T i x - p) + p by abel]
    exact (norm_add_le _ _).trans (by gcongr; exact (hT i).2 hx (hp i))
  rw [norm_smul, Real.norm_of_nonneg (hw₀ i)]; exact mul_le_mul_of_nonneg_left hbd (hw₀ i)

/-- If $D$ is closed and convex, every $T_i$ maps $D$ into $D$, the weights $w_i \ge 0$ satisfy
$\sum_i w_i = 1$, and $\sum_i w_i T_i(x)$ is summable at $x \in D$, then
$\sum_i w_i T_i(x) \in D$. -/
theorem tsum_smul_mem_of_isClosed_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {w : ι → ℝ} {T : ι → E → E} (hMaps : ∀ i, Set.MapsTo (T i) D D)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : HasSum w 1) {x : E} (hx : x ∈ D)
    (hsum : Summable (fun i ↦ w i • T i x)) : (∑' i, w i • T i x) ∈ D := by
  have htend_cm := (hw₁.inv₀ one_ne_zero).smul hsum.hasSum
  rw [inv_one, one_smul] at htend_cm
  exact hD_closed.mem_of_tendsto htend_cm ((hw₁.eventually (Ioi_mem_nhds zero_lt_one)).mono
    fun s hs ↦ hD_conv.centerMass_mem (fun i _ ↦ hw₀ i) hs fun i _ ↦ hMaps i hx)

/-- In a real Hilbert space, the fixed-point locus on $D$ of a summable convex combination with
strictly positive weights $w_i > 0$, $\sum_i w_i = 1$, of quasi-nonexpansive operators sharing a
common fixed point in $D$ equals $\bigcap_i (D \cap \mathrm{Fix}(T_i))$. -/
theorem fixedPointsOn_tsum_smul_eq_iInter_of_isQuasiNonexpansiveOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} {D : Set H}
    {w : ι → ℝ} {T : ι → H → H} (hw₀ : ∀ i, 0 < w i) (hw₁ : HasSum w 1)
    (hT : ∀ i, _root_.IsQuasiNonexpansiveOn D (T i))
    (hFix : (⋂ i, fixedPointsOn D (T i)).Nonempty) :
    fixedPointsOn D (fun x ↦ ∑' i, w i • T i x) = ⋂ i, fixedPointsOn D (T i) := by
  have hι : Nonempty ι := nonempty_of_hasSum_one hw₁
  obtain ⟨p, hp⟩ := hFix; rw [Set.mem_iInter] at hp
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_iInter, Function.IsFixedPt]
  constructor
  · rintro ⟨hxD, hSx⟩
    have hsum_T := summable_smul_of_isQuasiNonexpansiveOn (fun i ↦ (hw₀ i).le) hw₁ hT
      ⟨p, Set.mem_iInter.mpr hp⟩ hxD
    have hhas_diff : HasSum (fun i ↦ w i • (x - T i x)) 0 := by
      simpa only [smul_sub, one_smul, sub_self, hSx] using (hw₁.smul_const x).sub hsum_T.hasSum
    have hhas_inner : HasSum (fun i ↦ 2 * ⟪x - p, w i • (x - T i x)⟫_ℝ) 0 := by
      let φ : H →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (x - p)
      simpa only [φ, smul_apply, innerSL_apply_apply, smul_eq_mul, map_zero] using
        φ.hasSum hhas_diff
    have hsum_xp : Summable (fun i ↦ w i * ‖x - p‖ ^ 2) := hw₁.summable.mul_right _
    have hsum_Tp : Summable (fun i ↦ w i * ‖T i x - p‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw₀ i).le (sq_nonneg _))
        (fun i ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) ((hT i).2 hxD (hp i)) 2) (hw₀ i).le) hsum_xp
    have hsum_diff : Summable (fun i ↦ w i * ‖x - T i x‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw₀ i).le (sq_nonneg _)) (fun i ↦ ?_)
        (hw₁.summable.mul_right (4 * ‖x - p‖ ^ 2))
      have htri : ‖x - T i x‖ ≤ 2 * ‖x - p‖ := by
        rw [show x - T i x = (x - p) - (T i x - p) by abel]
        linarith [norm_sub_le (x - p) (T i x - p), (hT i).2 hxD (hp i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)) (hw₀ i).le
    have hid : ∀ i : ι, w i * ‖T i x - p‖ ^ 2 =
        w i * ‖x - p‖ ^ 2 - 2 * ⟪x - p, w i • (x - T i x)⟫_ℝ + w i * ‖x - T i x‖ ^ 2 := fun i ↦ by
      have hpt : ‖T i x - p‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, x - T i x⟫_ℝ + ‖x - T i x‖ ^ 2 := by
        rw [show T i x - p = (x - p) - (x - T i x) by abel, norm_sub_sq_real]
      rw [real_inner_smul_right, hpt]; ring
    have htsum_eq : ∑' i, w i * ‖T i x - p‖ ^ 2 = ‖x - p‖ ^ 2 + ∑' i, w i * ‖x - T i x‖ ^ 2 := by
      rw [tsum_congr hid, (hsum_xp.sub hhas_inner.summable).tsum_add hsum_diff,
        hsum_xp.tsum_sub hhas_inner.summable, hhas_inner.tsum_eq,
        (hw₁.mul_right (‖x - p‖ ^ 2)).tsum_eq, one_mul, sub_zero]
    have htsum_le : ∑' i, w i * ‖T i x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 :=
      (hsum_Tp.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((hT i).2 hxD (hp i)) 2) (hw₀ i).le) hsum_xp).trans_eq
        (by rw [(hw₁.mul_right (‖x - p‖ ^ 2)).tsum_eq, one_mul])
    have hdiff_nonpos : ∑' i, w i * ‖x - T i x‖ ^ 2 ≤ 0 := by linarith
    intro i; refine ⟨hxD, ?_⟩
    have hle_i : w i * ‖x - T i x‖ ^ 2 ≤ w i * 0 := by
      simpa only [mul_zero] using
        (hsum_diff.le_tsum i fun j _ ↦ mul_nonneg (hw₀ j).le (sq_nonneg _)).trans hdiff_nonpos
    have hsq_zero : ‖x - T i x‖ ^ 2 = 0 :=
      le_antisymm (le_of_mul_le_mul_left hle_i (hw₀ i)) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))).symm
  · intro hx; obtain ⟨i₀⟩ := hι; refine ⟨(hx i₀).1, ?_⟩
    rw [show (fun i ↦ w i • T i x) = fun i ↦ w i • x from funext fun i ↦ by rw [(hx i).2]]
    simpa only [one_smul] using (hw₁.smul_const x).tsum_eq

/-- In a Banach space, a summable convex combination of nonexpansive operators on $D$ sharing a
common fixed point in $D$ is nonexpansive on $D$. -/
theorem isNonexpansiveOn_tsum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type*} {D : Set E} {w : ι → ℝ} {T : ι → E → E}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : HasSum w 1) (hT : ∀ i, IsNonexpansiveOn D (T i))
    (hFix : (⋂ i, fixedPointsOn D (T i)).Nonempty) :
    IsNonexpansiveOn D (fun x ↦ ∑' i, w i • T i x) := by
  obtain ⟨p, hp⟩ := hFix; rw [Set.mem_iInter] at hp
  have hQ : ∀ i, _root_.IsQuasiNonexpansiveOn D (T i) :=
    fun i ↦ (hT i).isQuasiNonexpansiveOn ⟨p, hp i⟩
  intro x hx y hy
  have hx_sum := summable_smul_of_isQuasiNonexpansiveOn hw₀ hw₁ hQ ⟨p, Set.mem_iInter.mpr hp⟩ hx
  have hy_sum := summable_smul_of_isQuasiNonexpansiveOn hw₀ hw₁ hQ ⟨p, Set.mem_iInter.mpr hp⟩ hy
  have hdiff : HasSum (fun i ↦ w i • (T i x - T i y))
      ((∑' i, w i • T i x) - ∑' i, w i • T i y) := by
    simpa only [smul_sub] using hx_sum.hasSum.sub hy_sum.hasSum
  have hbd : HasSum (fun i ↦ w i * ‖x - y‖) ‖x - y‖ := by
    simpa only [one_mul] using hw₁.mul_right ‖x - y‖
  refine hdiff.norm_le_of_bounded hbd fun i ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (hw₀ i)]; exact mul_le_mul_of_nonneg_left (hT i hx hy) (hw₀ i)

private lemma norm_tsum_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : HasSum w 1) {f : ι → E}
    (hf : Summable (fun i ↦ w i • f i)) (y : E) {r : ℝ} (h : ∀ i, ‖f i - y‖ ≤ r) :
    ‖(∑' i, w i • f i) - y‖ ≤ r := by
  have hdiff : HasSum (fun i ↦ w i • (f i - y)) ((∑' i, w i • f i) - y) := by
    simpa only [smul_sub, one_smul] using hf.hasSum.sub (hw₁.smul_const y)
  have hbd : HasSum (fun i ↦ w i * r) r := by simpa only [one_mul] using hw₁.mul_right r
  refine hdiff.norm_le_of_bounded hbd fun i ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (hw₀ i)]
  exact mul_le_mul_of_nonneg_left (h i) (hw₀ i)

/-- In a real Hilbert space, a strictly positive summable convex combination of quasi-nonexpansive
operators on $D$ sharing a common fixed point in $D$ is quasi-nonexpansive on $D$. -/
theorem isQuasiNonexpansiveOn_tsum_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} {D : Set H} {w : ι → ℝ} {T : ι → H → H}
    (hw₀ : ∀ i, 0 < w i) (hw₁ : HasSum w 1) (hT : ∀ i, _root_.IsQuasiNonexpansiveOn D (T i))
    (hFix : (⋂ i, fixedPointsOn D (T i)).Nonempty) :
    _root_.IsQuasiNonexpansiveOn D (fun x ↦ ∑' i, w i • T i x) := by
  have hfp := fixedPointsOn_tsum_smul_eq_iInter_of_isQuasiNonexpansiveOn hw₀ hw₁ hT hFix
  refine ⟨by rwa [hfp], fun x hx p hp ↦ ?_⟩
  rw [hfp, Set.mem_iInter] at hp
  exact norm_tsum_smul_sub_le (fun i ↦ (hw₀ i).le) hw₁
    (summable_smul_of_isQuasiNonexpansiveOn (fun i ↦ (hw₀ i).le) hw₁ hT hFix hx) p
    fun i ↦ (hT i).2 hx (hp i)

/-- In a real Hilbert space, a strictly positive summable convex combination of operators that are
strictly quasi-nonexpansive on $D$ with respect to $C$ is strictly quasi-nonexpansive on $D$ with
respect to $C$. -/
theorem isSetStrictlyQuasiNonexpansiveOn_tsum_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} {D C : Set H} {w : ι → ℝ}
    {T : ι → H → H} (hw₀ : ∀ i, 0 < w i) (hw₁ : HasSum w 1)
    (hT : ∀ i, IsSetStrictlyQuasiNonexpansiveOn D C (T i)) :
    IsSetStrictlyQuasiNonexpansiveOn D C (fun x ↦ ∑' i, w i • T i x) := by
  obtain ⟨i₀⟩ := nonempty_of_hasSum_one hw₁
  have hC_ne : C.Nonempty := (hT i₀).1
  have hQ : ∀ i, _root_.IsQuasiNonexpansiveOn D (T i) := fun i ↦ (hT i).2.2.1
  have hFix : (⋂ i, fixedPointsOn D (T i)).Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hC_ne; exact ⟨p₀, Set.mem_iInter.mpr fun i ↦ (hT i).2.1 hp₀⟩
  have hfp := fixedPointsOn_tsum_smul_eq_iInter_of_isQuasiNonexpansiveOn hw₀ hw₁ hQ hFix
  have hCD : C ⊆ fixedPointsOn D (fun x ↦ ∑' i, w i • T i x) := by
    rw [hfp]; exact Set.subset_iInter fun i ↦ (hT i).2.1
  refine ⟨hC_ne, hCD, isQuasiNonexpansiveOn_tsum_smul hw₀ hw₁ hQ hFix, fun x hx y hy ↦ ?_⟩
  have hx_not : x ∉ ⋂ i, fixedPointsOn D (T i) := by rw [← hfp]; exact hx.2
  simp only [Set.mem_iInter, not_forall] at hx_not
  obtain ⟨j, hjx⟩ := hx_not
  have hx_sum := summable_smul_of_isQuasiNonexpansiveOn (fun i ↦ (hw₀ i).le) hw₁ hQ hFix hx.1
  have hdiff : HasSum (fun i ↦ w i • (T i x - y)) ((∑' i, w i • T i x) - y) := by
    simpa only [smul_sub, one_smul] using hx_sum.hasSum.sub (hw₁.smul_const y)
  have hsum_norm : Summable (fun i ↦ w i * ‖T i x - y‖) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw₀ i).le (norm_nonneg _))
      (fun i ↦ mul_le_mul_of_nonneg_left ((hT i).2.2.1.2 hx.1 ((hT i).2.1 hy)) (hw₀ i).le)
      (hw₁.summable.mul_right ‖x - y‖)
  have hnorm_le : ‖(∑' i, w i • T i x) - y‖ ≤ ∑' i, w i * ‖T i x - y‖ :=
    hdiff.norm_le_of_bounded hsum_norm.hasSum fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw₀ i).le]
  have hlt : ∑' i, w i * ‖T i x - y‖ < ‖x - y‖ :=
    (hsum_norm.tsum_lt_tsum (fun i ↦ mul_le_mul_of_nonneg_left
      ((hT i).2.2.1.2 hx.1 ((hT i).2.1 hy)) (hw₀ i).le)
      (mul_lt_mul_of_pos_left ((hT j).2.2.2 ⟨hx.1, hjx⟩ hy) (hw₀ j))
      (hw₁.summable.mul_right ‖x - y‖)).trans_eq
      (by simpa only [one_mul] using (hw₁.mul_right ‖x - y‖).tsum_eq)
  exact hnorm_le.trans_lt hlt

end SummableConvexCombinations

/-! ### Nontrivial Separation Witnesses -/

section Witnesses

/-- On any nontrivial real inner product space, the map `x ↦ 2 • x` is not quasi-nonexpansive on
`Set.univ`. -/
theorem not_isQuasiNonexpansiveOn_two_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsQuasiNonexpansiveOn (Set.univ : Set E) (fun x ↦ (2 : ℝ) • x) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h0 : (0 : E) ∈ fixedPointsOn (Set.univ : Set E) (fun x ↦ (2 : ℝ) • x) :=
    ⟨mem_univ 0, by simp [Function.IsFixedPt]⟩
  have hineq := h (mem_univ v) h0
  simp only [sub_zero, norm_smul, Real.norm_ofNat] at hineq
  linarith [norm_pos_iff.mpr hv]

/-- On any nontrivial real inner product space, `-id` is `1`-averaged on `Set.univ` (i.e.,
nonexpansive) yet not firmly nonexpansive on `Set.univ`. -/
theorem exists_isAveragedOn_one_not_isFirmlyNonexpansiveOn (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ T : E → E, IsAveragedOn 1 Set.univ T ∧ ¬ IsFirmlyNonexpansiveOn Set.univ T := by
  refine ⟨fun x ↦ -x, isAveragedOn_one_iff.mpr fun x _ y _ ↦ ?_, ?_⟩
  · rw [neg_sub_neg, norm_sub_rev]
  · rw [isFirmlyNonexpansiveOn_univ_iff]
    exact not_isFirmlyNonexpansive_neg_id

/-- The contraction $x \mapsto \frac{1}{2} x$ maps $[-1, 1] \subseteq \mathbb{R}$ into itself. -/
theorem mapsTo_half_smul_Icc :
    Set.MapsTo (fun x : ℝ ↦ (1 / 2 : ℝ) • x) (Set.Icc (-1) 1) (Set.Icc (-1) 1) := fun _ hx ↦
  ⟨by simp only [smul_eq_mul]; linarith [hx.1], by simp only [smul_eq_mul]; linarith [hx.2]⟩

/-- The fixed-point locus of $x \mapsto \frac{1}{2} x$ on $[-1, 1] \subseteq \mathbb{R}$ is
$\{0\}$. -/
theorem fixedPointsOn_half_smul_Icc :
    fixedPointsOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ (1 / 2 : ℝ) • x) = {0} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, smul_eq_mul,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ by linarith, fun h ↦ by subst h; norm_num⟩

/-- The contraction $x \mapsto \frac{1}{2} x$ is firmly nonexpansive on
$[-1, 1] \subseteq \mathbb{R}$. -/
theorem isFirmlyNonexpansiveOn_half_smul_Icc :
    IsFirmlyNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ (1 / 2 : ℝ) • x) := by
  rw [isFirmlyNonexpansiveOn_iff_inner]
  intro x _ y _
  rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs]
  nlinarith [sq_nonneg ‖x - y‖]

/-- The contraction $x \mapsto \frac{1}{2} x$ is strictly quasi-nonexpansive on
$[-1, 1] \subseteq \mathbb{R}$. -/
theorem isStrictlyQuasiNonexpansiveOn_half_smul_Icc :
    IsStrictlyQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ (1 / 2 : ℝ) • x) :=
  isFirmlyNonexpansiveOn_half_smul_Icc.isStrictlyQuasiNonexpansiveOn

/-- The contraction $x \mapsto \frac{1}{2} x$ is strictly quasi-nonexpansive on $[-1, 1]$ with
respect to $\{0\}$. -/
theorem isSetStrictlyQuasiNonexpansiveOn_half_smul_Icc :
    IsSetStrictlyQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) {0} (fun x ↦ (1 / 2 : ℝ) • x) :=
  isStrictlyQuasiNonexpansiveOn_half_smul_Icc.isSetStrictlyQuasiNonexpansiveOn
    (Set.singleton_nonempty 0) (by rw [fixedPointsOn_half_smul_Icc])

/-- The reflection $x \mapsto -x$ is not strictly quasi-nonexpansive on
$[-1, 1] \subseteq \mathbb{R}$, even though it is nonexpansive and quasi-nonexpansive on
$[-1, 1]$. -/
theorem not_isStrictlyQuasiNonexpansiveOn_neg_Icc :
    ¬ IsStrictlyQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) := fun hSQ ↦ by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 \ fixedPointsOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) := by
    rw [fixedPointsOn_neg_Icc]; exact ⟨by norm_num, by simp⟩
  have h0 : (0 : ℝ) ∈ fixedPointsOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) := by
    rw [fixedPointsOn_neg_Icc]; rfl
  have hlt := hSQ h1 h0; norm_num at hlt

/-- The reflection $x \mapsto -x$ is not firmly nonexpansive on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem not_isFirmlyNonexpansiveOn_neg_Icc :
    ¬ IsFirmlyNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) :=
  fun h ↦ not_isStrictlyQuasiNonexpansiveOn_neg_Icc h.isStrictlyQuasiNonexpansiveOn

/-- The reflection $x \mapsto -x$ is not strictly quasi-nonexpansive on $[-1, 1]$ with respect to
$\{0\}$. -/
theorem not_isSetStrictlyQuasiNonexpansiveOn_neg_Icc :
    ¬ IsSetStrictlyQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) {0} (fun x ↦ -x) := by
  rw [← fixedPointsOn_neg_Icc, isSetStrictlyQuasiNonexpansiveOn_fixedPointsOn_iff]
  rintro ⟨_, hSQ⟩; exact not_isStrictlyQuasiNonexpansiveOn_neg_Icc hSQ

/-- The map $x \mapsto -\frac{1}{2} x$ maps $[-1, 1] \subseteq \mathbb{R}$ into itself. -/
theorem mapsTo_neg_half_smul_Icc :
    Set.MapsTo (fun x : ℝ ↦ -(1 / 2 : ℝ) • x) (Set.Icc (-1) 1) (Set.Icc (-1) 1) := fun _ hx ↦
  ⟨by simp only [smul_eq_mul]; linarith [hx.2], by simp only [smul_eq_mul]; linarith [hx.1]⟩

/-- The fixed-point locus of $x \mapsto -\frac{1}{2} x$ on $[-1, 1] \subseteq \mathbb{R}$ is
$\{0\}$. -/
theorem fixedPointsOn_neg_half_smul_Icc :
    fixedPointsOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -(1 / 2 : ℝ) • x) = {0} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, smul_eq_mul,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ by linarith, fun h ↦ by subst h; norm_num⟩

/-- The map $x \mapsto -\frac{1}{2} x$ is nonexpansive on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem isNonexpansiveOn_neg_half_smul_Icc :
    IsNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -(1 / 2 : ℝ) • x) := fun x _ y _ ↦ by
  have hsub : -(1 / 2 : ℝ) • x - -(1 / 2 : ℝ) • y = (-(1 / 2 : ℝ)) • (x - y) := by
    simp only [smul_eq_mul]; ring
  have hnorm : ‖-(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [hsub, norm_smul, hnorm]; linarith [norm_nonneg (x - y)]

/-- The map $x \mapsto -\frac{1}{2} x$ is strictly quasi-nonexpansive on
$[-1, 1] \subseteq \mathbb{R}$. -/
theorem isStrictlyQuasiNonexpansiveOn_neg_half_smul_Icc :
    IsStrictlyQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -(1 / 2 : ℝ) • x) := by
  intro x hx y hy
  rw [fixedPointsOn_neg_half_smul_Icc] at hx hy
  simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hx hy
  subst hy
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have hnorm : ‖-(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  dsimp only; rw [sub_zero, sub_zero, norm_smul, hnorm]; linarith

/-- The map $x \mapsto -\frac{1}{2} x$ is not firmly nonexpansive on
$[-1, 1] \subseteq \mathbb{R}$, separating nonexpansive strictly quasi-nonexpansive maps from
firmly nonexpansive maps. -/
theorem not_isFirmlyNonexpansiveOn_neg_half_smul_Icc :
    ¬ IsFirmlyNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -(1 / 2 : ℝ) • x) := fun hFNE ↦ by
  rw [isFirmlyNonexpansiveOn_iff_inner] at hFNE
  have h10 := hFNE (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
  simp only [smul_eq_mul, mul_zero, sub_zero, mul_one, Real.norm_eq_abs, sq_abs] at h10
  norm_num at h10

/-- The dilation $x \mapsto 2 x$ is not nonexpansive on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem not_isNonexpansiveOn_two_smul_Icc :
    ¬ IsNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ (2 : ℝ) • x) := fun hNE ↦ by
  have h10 := hNE (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
  norm_num at h10

/-- The dilation $x \mapsto 2 x$ is not firmly nonexpansive on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem not_isFirmlyNonexpansiveOn_two_smul_Icc :
    ¬ IsFirmlyNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ (2 : ℝ) • x) :=
  fun h ↦ not_isNonexpansiveOn_two_smul_Icc h.isNonexpansiveOn

/-- The dilation $x \mapsto 2 x$ is not strictly quasi-nonexpansive on
$[-1, 1] \subseteq \mathbb{R}$. -/
theorem not_isStrictlyQuasiNonexpansiveOn_two_smul_Icc :
    ¬ IsStrictlyQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ (2 : ℝ) • x) := fun hSQ ↦
  not_isQuasiNonexpansiveOn_two_mul_Icc (hSQ.isQuasiNonexpansiveOn
    ⟨0, by simp [mem_fixedPointsOn_iff, Function.IsFixedPt]⟩)

end Witnesses

end Optimization
