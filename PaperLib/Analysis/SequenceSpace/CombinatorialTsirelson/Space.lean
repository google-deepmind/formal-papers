module

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.RegularFamily
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.PNat.Interval
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Combinatorial Tsirelson Banach Spaces

Constructs the combinatorial Tsirelson Banach spaces $T[\theta, \mathcal{F}]$
(`PaperLib.CombinatorialTsirelson.Space`) associated with a scalar field `𝕜` (`[RCLike 𝕜]`),
a contraction parameter $\theta \in (0, 1]$, and a family
$\mathcal{F} \subseteq [\mathbb{N}_+]^{<\omega}$ of finite subsets of the positive integers `ℕ+`.

For any sequence $x : \mathbb{N}_+ \to \mathbb{K}$, the inductive extended norms
$\|x\|_n \in [0, \infty]$ (`stepENorm`) are defined recursively by $\|x\|_0 = \sup_{i} \|x(i)\|$ and
$$\|x\|_{n+1} = \max\Bigl\{\|x\|_n,\; \sup\Bigl\{\theta \sum_{i=1}^d \|E_i x\|_n :
  (E_1, \dots, E_d)\text{ is }\mathcal{F}\text{-admissible}\Bigr\}\Bigr\},$$
where $(E_1, \dots, E_d)$ is $\mathcal{F}$-admissible (`IsBlockAdmissible`) when $d \ge 1$, each
$E_i \subseteq \mathbb{N}_+$ is nonempty, $E_1 < \dots < E_d$, and
$\{\min E_1, \dots, \min E_d\} \in \mathcal{F}$. The combinatorial Tsirelson extended norm
`tsirelsonENorm` is $\sup_{n \in \mathbb{N}} \|x\|_n$.

## Main declarations

* `PaperLib.CombinatorialTsirelson.blockMinima`,
  `PaperLib.CombinatorialTsirelson.mem_blockMinima_iff`,
  `PaperLib.CombinatorialTsirelson.IsBlockAdmissible`,
  `PaperLib.CombinatorialTsirelson.isBlockAdmissible_iff`,
  `PaperLib.CombinatorialTsirelson.IsBlockAdmissible.disjoint`,
  `PaperLib.CombinatorialTsirelson.isBlockAdmissible_singleton_one`,
  `PaperLib.CombinatorialTsirelson.not_isBlockAdmissible_schreierOne_pair_one_two`:
  $\mathcal{F}$-admissible tuples of consecutive finite blocks in `ℕ+` and benchmark checks.
* `PaperLib.CombinatorialTsirelson.restrict`, `PaperLib.CombinatorialTsirelson.restrict_apply`,
  `PaperLib.CombinatorialTsirelson.restrict_zero`, `PaperLib.CombinatorialTsirelson.restrict_add`,
  `PaperLib.CombinatorialTsirelson.restrict_sub`, `PaperLib.CombinatorialTsirelson.restrict_neg`,
  `PaperLib.CombinatorialTsirelson.restrict_smul`, `PaperLib.CombinatorialTsirelson.restrict_empty`,
  `PaperLib.CombinatorialTsirelson.restrict_restrict_of_subset`:
  coordinate restriction $E x$ of a sequence $x : \mathbb{N}_+ \to \mathbb{K}$ to `E : Finset ℕ+`.
* `PaperLib.CombinatorialTsirelson.stepENorm`,
  `PaperLib.CombinatorialTsirelson.stepENorm_zero_apply`,
  `PaperLib.CombinatorialTsirelson.stepENorm_succ`,
  `PaperLib.CombinatorialTsirelson.stepENorm_eq`,
  `PaperLib.CombinatorialTsirelson.tsirelsonENorm`,
  `PaperLib.CombinatorialTsirelson.tsirelsonENorm_def`,
  `PaperLib.CombinatorialTsirelson.tsirelsonENorm_le_tsum`,
  `PaperLib.CombinatorialTsirelson.tsirelsonENorm_single`,
  `PaperLib.CombinatorialTsirelson.tsirelsonENorm_eq`,
  `PaperLib.CombinatorialTsirelson.tsirelsonENorm_eq_iSup_restrict_Iic`:
  inductive and limiting extended norms, $\ell_1$ upper bound, unit vector norm, Fatou
  initial-segment approximation, and the implicit fixed-point norm equation.
* `PaperLib.CombinatorialTsirelson.Space`, `PaperLib.CombinatorialTsirelson.Space.basisVec`,
  `PaperLib.CombinatorialTsirelson.Space.coordCLM`,
  `PaperLib.CombinatorialTsirelson.Space.restrictOp`,
  `PaperLib.CombinatorialTsirelson.Space.norm_eq_max_sup`,
  `PaperLib.CombinatorialTsirelson.Space.norm_ge_theta_sum_restrict`,
  `PaperLib.CombinatorialTsirelson.Space.norm_sum_block_ge`,
  `PaperLib.CombinatorialTsirelson.Space.unconditionalBasis`,
  `PaperLib.CombinatorialTsirelson.Space.norm_unconditionalBasis`,
  `PaperLib.CombinatorialTsirelson.Space.norm_unconditionalBasis_proj_le`:
  the Banach sequence space $T[\theta, \mathcal{F}]$, its normalized $1$-unconditional Schauder
  basis $(e_i)_{i=1}^\infty$, implicit norm identity, and block lower bound.

## References

- P. G. Casazza and T. J. Shura, *Tsirelson's Space*, Lecture Notes in Mathematics, Springer,
  1989. DOI: `10.1007/bfb0085267`.
- S. A. Argyros and A. Tolias, *Methods in the theory of hereditarily indecomposable Banach
  spaces*, Memoirs of the American Mathematical Society, vol. 170, no. 806, 2004.
  DOI: `10.1090/memo/0806`.
- S. A. Argyros and R. G. Haydon, *A hereditarily indecomposable $\mathscr{L}_\infty$-space that
  solves the scalar-plus-compact problem*, Acta Mathematica, vol. 206, no. 1, pp. 1–54, 2011.
  DOI: `10.1007/s11511-011-0058-y`.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977.
  DOI: `10.1007/978-3-642-66557-8`.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Graduate Texts in Mathematics,
  Springer, 2016. DOI: `10.1007/978-3-319-31557-7`.
* Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*, arXiv:2209.00113 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.CombinatorialTsirelson

/-! ### Admissible tuples of consecutive finite subsets of `ℕ+` -/

section Admissible

/-- The finite set of minima `{(E i).min' _ : i : Fin d}` of a family of nonempty finite subsets
of `ℕ+`. -/
def blockMinima {d : ℕ} (E : Fin d → Finset ℕ+) (hE : ∀ i, (E i).Nonempty) : Finset ℕ+ :=
  Finset.univ.image fun i ↦ (E i).min' (hE i)

theorem mem_blockMinima_iff {d : ℕ} {E : Fin d → Finset ℕ+} {hE : ∀ i, (E i).Nonempty} {x : ℕ+} :
    x ∈ blockMinima E hE ↔ ∃ i : Fin d, (E i).min' (hE i) = x :=
  Finset.mem_image.trans <| by simp

/-- A finite tuple `E : Fin d → Finset ℕ+` is `ℱ`-admissible (`IsBlockAdmissible ℱ E`) when
`1 ≤ d`, every `E i` is nonempty, the blocks are strictly ordered (`FinsetLt (E i) (E j)` for
`i < j`), and the set of block minima belongs to `ℱ`. -/
def IsBlockAdmissible (ℱ : Set (Finset ℕ+)) {d : ℕ} (E : Fin d → Finset ℕ+) : Prop :=
  1 ≤ d ∧ (∀ i, (E i).Nonempty) ∧
    (∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j)) ∧
    ∃ hne : ∀ i, (E i).Nonempty, blockMinima E hne ∈ ℱ

theorem isBlockAdmissible_iff {ℱ : Set (Finset ℕ+)} {d : ℕ} {E : Fin d → Finset ℕ+} :
    IsBlockAdmissible ℱ E ↔
      1 ≤ d ∧ (∀ i, (E i).Nonempty) ∧
        (∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j)) ∧
        ∃ hne : ∀ i, (E i).Nonempty, blockMinima E hne ∈ ℱ :=
  Iff.rfl

/-- Constructor for `IsBlockAdmissible` from a single nonemptiness proof `hne`. -/
theorem IsBlockAdmissible.mk' {ℱ : Set (Finset ℕ+)} {d : ℕ} {E : Fin d → Finset ℕ+}
    (hd : 1 ≤ d) (hne : ∀ i, (E i).Nonempty)
    (hlt : ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j))
    (hmem : blockMinima E hne ∈ ℱ) : IsBlockAdmissible ℱ E :=
  ⟨hd, hne, hlt, ⟨hne, hmem⟩⟩

/-- Distinct blocks in an `ℱ`-admissible tuple are pairwise disjoint. -/
theorem IsBlockAdmissible.disjoint {ℱ : Set (Finset ℕ+)} {d : ℕ} {E : Fin d → Finset ℕ+}
    (hE : IsBlockAdmissible ℱ E) {i j : Fin d} (hij : i ≠ j) : Disjoint (E i) (E j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hE.2.2.1 hlt).disjoint
  · exact (hE.2.2.1 hgt).disjoint.symm

/-- Non-vacuity benchmark: the single block `({1} : Finset ℕ+)` is `schreierOne`-admissible. -/
theorem isBlockAdmissible_singleton_one :
    IsBlockAdmissible schreierOne (fun _ : Fin 1 ↦ ({1} : Finset ℕ+)) :=
  IsBlockAdmissible.mk' le_rfl (fun _ ↦ Finset.singleton_nonempty 1)
    (fun {i j} (hij : i < j) ↦ absurd hij (not_lt_of_ge (Subsingleton.elim j i).le))
    (by simp [blockMinima])

/-- Non-tautology benchmark: the two-block tuple `({1}, {2})` is not `schreierOne`-admissible. -/
theorem not_isBlockAdmissible_schreierOne_pair_one_two :
    ¬ IsBlockAdmissible schreierOne (fun i : Fin 2 ↦ if i.val = 0 then {1} else {2}) := by
  rintro ⟨_, _, _, hne, hmem⟩
  have hmin : blockMinima (fun i : Fin 2 ↦ if i.val = 0 then {1} else {2}) hne = {1, 2} := by
    ext x
    simp only [mem_blockMinima_iff, Fin.exists_fin_two, Fin.isValue, Fin.val_zero, ↓reduceIte,
      Finset.min'_singleton, Fin.val_one, one_ne_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hmin] at hmem
  exact pair_one_two_notMem_schreierOne hmem

end Admissible

/-! ### Coordinate restriction and inductive combinatorial Tsirelson extended norms -/

section RestrictAndENorm

/-- Coordinate restriction `E x` of a sequence `x : ℕ+ → 𝕜` to a finite set `E : Finset ℕ+`. -/
def restrict {𝕜 : Type*} [Zero 𝕜] (E : Finset ℕ+) (x : ℕ+ → 𝕜) : ℕ+ → 𝕜 :=
  fun n ↦ if n ∈ E then x n else 0

@[simp]
theorem restrict_apply {𝕜 : Type*} [Zero 𝕜] (E : Finset ℕ+) (x : ℕ+ → 𝕜) (n : ℕ+) :
    restrict E x n = if n ∈ E then x n else 0 := by
  unfold restrict; rfl

@[simp]
theorem restrict_zero {𝕜 : Type*} [Zero 𝕜] (E : Finset ℕ+) :
    restrict E (0 : ℕ+ → 𝕜) = 0 := by
  ext n; simp [restrict]

@[simp]
theorem restrict_empty {𝕜 : Type*} [Zero 𝕜] (x : ℕ+ → 𝕜) :
    restrict ∅ x = 0 := by
  ext n; simp [restrict]

@[simp]
theorem restrict_add {𝕜 : Type*} [AddZeroClass 𝕜] (E : Finset ℕ+) (x y : ℕ+ → 𝕜) :
    restrict E (x + y) = restrict E x + restrict E y := by
  ext n; simp only [restrict_apply, Pi.add_apply]; split_ifs <;> simp

@[simp]
theorem restrict_neg {𝕜 : Type*} [SubtractionMonoid 𝕜] (E : Finset ℕ+) (x : ℕ+ → 𝕜) :
    restrict E (-x) = -restrict E x := by
  ext n; simp only [restrict_apply, Pi.neg_apply]; split_ifs <;> simp

@[simp]
theorem restrict_sub {𝕜 : Type*} [SubtractionMonoid 𝕜] (E : Finset ℕ+) (x y : ℕ+ → 𝕜) :
    restrict E (x - y) = restrict E x - restrict E y := by
  ext n; simp only [restrict_apply, Pi.sub_apply]; split_ifs <;> simp

@[simp]
theorem restrict_smul {R 𝕜 : Type*} [Zero 𝕜] [SMulZeroClass R 𝕜] (E : Finset ℕ+) (c : R)
    (x : ℕ+ → 𝕜) : restrict E (c • x) = c • restrict E x := by
  ext n; simp only [restrict_apply, Pi.smul_apply]; split_ifs <;> simp

theorem restrict_restrict_of_subset {𝕜 : Type*} [Zero 𝕜] {E F : Finset ℕ+} (h : E ⊆ F)
    (x : ℕ+ → 𝕜) : restrict E (restrict F x) = restrict E x := by
  ext n; simp only [restrict_apply]
  split_ifs with h1 h2 <;> [rfl; exact absurd (h h1) h2; rfl]

/-- The `m`-th inductive combinatorial Tsirelson extended norm on `ℕ+ → 𝕜`. -/
noncomputable def stepENorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (θ : ℝ)
    (ℱ : Set (Finset ℕ+)) : ℕ → (ℕ+ → 𝕜) → ℝ≥0∞
  | 0, x => ⨆ n, ‖x n‖ₑ
  | m + 1, x =>
    max (stepENorm θ ℱ m x)
      (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
        ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x))

/-- Base-step unfolding of `stepENorm`: `stepENorm θ ℱ 0 x = ⨆ n, ‖x n‖ₑ`. -/
theorem stepENorm_zero_apply {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (θ : ℝ)
    (ℱ : Set (Finset ℕ+)) (x : ℕ+ → 𝕜) :
    stepENorm θ ℱ 0 x = ⨆ n, ‖x n‖ₑ := by
  rfl

/-- Successor-step unfolding of `stepENorm`. -/
theorem stepENorm_succ {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (θ : ℝ)
    (ℱ : Set (Finset ℕ+)) (m : ℕ) (x : ℕ+ → 𝕜) :
    stepENorm θ ℱ (m + 1) x =
      max (stepENorm θ ℱ m x)
        (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
          ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x)) := by
  rfl

/-- Recursive unfolding of `stepENorm` for an arbitrary step `m : ℕ`. -/
theorem stepENorm_eq {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (θ : ℝ)
    (ℱ : Set (Finset ℕ+)) (m : ℕ) (x : ℕ+ → 𝕜) :
    stepENorm θ ℱ m x =
      match m with
      | 0 => ⨆ n, ‖x n‖ₑ
      | k + 1 =>
        max (stepENorm θ ℱ k x)
          (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
            ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ k (restrict (E i) x)) := by
  cases m
  · exact stepENorm_zero_apply θ ℱ x
  · exact stepENorm_succ θ ℱ _ x

/-- The combinatorial Tsirelson extended norm `⨆ m, stepENorm θ ℱ m x`. -/
noncomputable def tsirelsonENorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (θ : ℝ)
    (ℱ : Set (Finset ℕ+)) (x : ℕ+ → 𝕜) : ℝ≥0∞ :=
  ⨆ m, stepENorm θ ℱ m x

theorem tsirelsonENorm_def {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (θ : ℝ)
    (ℱ : Set (Finset ℕ+)) (x : ℕ+ → 𝕜) :
    tsirelsonENorm θ ℱ x = ⨆ m, stepENorm θ ℱ m x := by
  unfold tsirelsonENorm; rfl

section ENormProperties

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {θ : ℝ} {ℱ : Set (Finset ℕ+)}

private lemma sum_iSup_of_monotone {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞)
    (hg : ∀ i, Monotone (g i)) : ∑ i ∈ s, ⨆ m, g i m = ⨆ m, ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]; simp_rw [Finset.sum_insert ha]
    refine le_antisymm ?_ (iSup_le fun m ↦ add_le_add (le_iSup (g a) m)
      (le_iSup (fun k ↦ ∑ i ∈ s, g i k) m))
    rw [ENNReal.iSup_add]; refine iSup_le fun m₁ ↦ ?_; rw [ENNReal.add_iSup]
    exact iSup_le fun m₂ ↦ le_iSup_of_le (max m₁ m₂)
      (add_le_add (hg a (le_max_left _ _)) (Finset.sum_le_sum fun i _ ↦ hg i (le_max_right _ _)))

/-- The inductive norms `stepENorm θ ℱ m x` are monotone in `m`. -/
theorem stepENorm_monotone (θ : ℝ) (ℱ : Set (Finset ℕ+)) (x : ℕ+ → 𝕜) :
    Monotone (fun m ↦ stepENorm θ ℱ m x) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

theorem stepENorm_mono_step {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : ℕ+ → 𝕜) :
    stepENorm θ ℱ m₁ x ≤ stepENorm θ ℱ m₂ x :=
  stepENorm_monotone θ ℱ x h

theorem stepENorm_le_tsirelsonENorm (m : ℕ) (x : ℕ+ → 𝕜) :
    stepENorm θ ℱ m x ≤ tsirelsonENorm θ ℱ x :=
  le_iSup (fun k ↦ stepENorm θ ℱ k x) m

theorem enorm_coord_le_stepENorm (m : ℕ) (x : ℕ+ → 𝕜) (n : ℕ+) :
    ‖x n‖ₑ ≤ stepENorm θ ℱ m x :=
  (le_iSup (fun k ↦ ‖x k‖ₑ) n).trans (stepENorm_mono_step (Nat.zero_le m) x)

theorem enorm_coord_le_tsirelsonENorm (x : ℕ+ → 𝕜) (n : ℕ+) :
    ‖x n‖ₑ ≤ tsirelsonENorm θ ℱ x :=
  (enorm_coord_le_stepENorm 0 x n).trans (stepENorm_le_tsirelsonENorm 0 x)

@[simp]
theorem stepENorm_zero (m : ℕ) : stepENorm θ ℱ m (0 : ℕ+ → 𝕜) = 0 := by
  induction m with
  | zero => simp [stepENorm]
  | succ m ih => simp [stepENorm, ih]

@[simp]
theorem tsirelsonENorm_zero : tsirelsonENorm θ ℱ (0 : ℕ+ → 𝕜) = 0 := by
  simp [tsirelsonENorm]

/-- Coordinatewise monotonicity of `stepENorm`. -/
theorem stepENorm_mono (m : ℕ) {x y : ℕ+ → 𝕜} (h : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) :
    stepENorm θ ℱ m x ≤ stepENorm θ ℱ m y := by
  induction m generalizing x y with
  | zero => exact iSup_le fun n ↦ (h n).trans (le_iSup (fun k ↦ ‖y k‖ₑ) n)
  | succ m ih =>
    refine max_le ((ih h).trans (le_max_left _ _)) ?_
    refine iSup_le fun d ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    refine le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hE ?_
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ih fun n ↦ ?_) _
    simp only [restrict_apply]
    split_ifs <;> [exact h n; exact le_rfl]

/-- Coordinatewise monotonicity of `tsirelsonENorm`. -/
theorem tsirelsonENorm_mono {x y : ℕ+ → 𝕜} (h : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) :
    tsirelsonENorm θ ℱ x ≤ tsirelsonENorm θ ℱ y :=
  iSup_le fun m ↦ (stepENorm_mono m h).trans (stepENorm_le_tsirelsonENorm m y)

/-- Triangle inequality for `stepENorm`. -/
theorem stepENorm_add_le (m : ℕ) (x y : ℕ+ → 𝕜) :
    stepENorm θ ℱ m (x + y) ≤ stepENorm θ ℱ m x + stepENorm θ ℱ m y := by
  induction m generalizing x y with
  | zero =>
    refine iSup_le fun n ↦ (eNorm_add_le (x n) (y n)).trans ?_
    exact add_le_add (enorm_coord_le_stepENorm 0 x n) (enorm_coord_le_stepENorm 0 y n)
  | succ m ih =>
    refine max_le ((ih x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
    refine iSup_le fun d ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    have hsum : ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) (x + y)) ≤
        ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x) +
        ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) y) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _
      rw [restrict_add]
      exact ih _ _
    refine hsum.trans (add_le_add ?_ ?_)
    · exact le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
    · exact le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl

/-- Triangle inequality for `tsirelsonENorm`. -/
theorem tsirelsonENorm_add_le (x y : ℕ+ → 𝕜) :
    tsirelsonENorm θ ℱ (x + y) ≤ tsirelsonENorm θ ℱ x + tsirelsonENorm θ ℱ y :=
  iSup_le fun m ↦ (stepENorm_add_le m x y).trans
    (add_le_add (stepENorm_le_tsirelsonENorm m x) (stepENorm_le_tsirelsonENorm m y))

/-- Scalar homogeneity of `stepENorm` over a normed division ring. -/
theorem stepENorm_smul {R : Type*} [NormedDivisionRing R] [Module R 𝕜] [NormSMulClass R 𝕜]
    (m : ℕ) (c : R) (x : ℕ+ → 𝕜) :
    stepENorm θ ℱ m (c • x) = ‖c‖ₑ * stepENorm θ ℱ m x := by
  by_cases hc : c = 0
  · subst hc; simp
  · induction m generalizing x with
    | zero =>
      simp only [stepENorm, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
    | succ m ih =>
      simp only [stepENorm, restrict_smul, ih, ← Finset.mul_sum, ← mul_assoc,
        mul_left_comm (ENNReal.ofReal θ) ‖c‖ₑ]
      have hinner :
          (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
            ‖c‖ₑ * ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x)) =
          ‖c‖ₑ * (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
            ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x)) := by
        simp only [mul_assoc, ENNReal.mul_iSup]
      rw [hinner]
      exact (Monotone.map_max (f := (‖c‖ₑ * ·))
        (fun _ _ h ↦ mul_le_mul_right h ‖c‖ₑ)).symm

/-- Scalar homogeneity of `tsirelsonENorm` over a normed division ring. -/
theorem tsirelsonENorm_smul {R : Type*} [NormedDivisionRing R] [Module R 𝕜] [NormSMulClass R 𝕜]
    (c : R) (x : ℕ+ → 𝕜) :
    tsirelsonENorm θ ℱ (c • x) = ‖c‖ₑ * tsirelsonENorm θ ℱ x := by
  simp only [tsirelsonENorm, stepENorm_smul, ENNReal.mul_iSup]

/-- For `θ ≤ 1`, every inductive norm `stepENorm θ ℱ m x` is bounded by `∑' n, ‖x n‖ₑ`. -/
theorem stepENorm_le_tsum (hθ : θ ≤ 1) (m : ℕ) (x : ℕ+ → 𝕜) :
    stepENorm θ ℱ m x ≤ ∑' n, ‖x n‖ₑ := by
  induction m generalizing x with
  | zero => exact iSup_le fun n ↦ le_tsum (fun k ↦ ‖x k‖ₑ) n
  | succ m ih =>
    refine max_le (ih x) (iSup_le fun d ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    have hθ_le : ENNReal.ofReal θ ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hθ
    calc
      ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x)
        ≤ 1 * ∑ i : Fin d, ∑' n, ‖restrict (E i) x n‖ₑ :=
          mul_le_mul hθ_le (Finset.sum_le_sum fun i _ ↦ ih _) zero_le zero_le_one
      _ = ∑ i : Fin d, ∑ n ∈ E i, ‖x n‖ₑ := by
          rw [one_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [tsum_eq_sum (s := E i) (fun n hn ↦ by simp [restrict_apply, hn])]
          exact Finset.sum_congr rfl fun n hn ↦ by simp [restrict_apply, hn]
      _ = ∑ n ∈ Finset.univ.biUnion E, ‖x n‖ₑ :=
          (Finset.sum_biUnion fun i _ j _ hij ↦ hE.disjoint hij).symm
      _ ≤ ∑' n, ‖x n‖ₑ := sum_le_tsum (Finset.univ.biUnion E)

/-- For `θ ≤ 1`, `tsirelsonENorm θ ℱ x ≤ ∑' n, ‖x n‖ₑ`. -/
theorem tsirelsonENorm_le_tsum (hθ : θ ≤ 1) (x : ℕ+ → 𝕜) :
    tsirelsonENorm θ ℱ x ≤ ∑' n, ‖x n‖ₑ :=
  iSup_le fun m ↦ stepENorm_le_tsum hθ m x

/-- For `θ ≤ 1` and `1`-normed unit element `1 : 𝕜`, `tsirelsonENorm θ ℱ (Pi.single n 1) = 1`. -/
@[simp]
theorem tsirelsonENorm_single {𝕜 : Type*} [NormedRing 𝕜] [NormOneClass 𝕜] (hθ : θ ≤ 1) (n : ℕ+) :
    tsirelsonENorm θ ℱ (Pi.single n (1 : 𝕜)) = 1 := by
  classical
  refine le_antisymm ?_
    ((by simp : (1 : ℝ≥0∞) = ‖(Pi.single n (1 : 𝕜) : ℕ+ → 𝕜) n‖ₑ).trans_le
      (enorm_coord_le_tsirelsonENorm _ n))
  refine (tsirelsonENorm_le_tsum hθ (Pi.single n (1 : 𝕜))).trans_eq ?_
  rw [tsum_eq_single n (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
  simp

/-- Implicit fixed-point equation for `tsirelsonENorm`. -/
theorem tsirelsonENorm_eq (x : ℕ+ → 𝕜) :
    tsirelsonENorm θ ℱ x = max (⨆ n, ‖x n‖ₑ)
      (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
        ENNReal.ofReal θ * ∑ i : Fin d, tsirelsonENorm θ ℱ (restrict (E i) x)) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m ↦ ?_
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      refine max_le ih (iSup_le fun d ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
      refine le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hE ?_
      exact mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ stepENorm_le_tsirelsonENorm m _) _
  · refine max_le (stepENorm_le_tsirelsonENorm 0 x) ?_
    refine iSup_le fun d ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    have hsum : ∑ i : Fin d, tsirelsonENorm θ ℱ (restrict (E i) x) =
        ⨆ m, ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x) :=
      sum_iSup_of_monotone Finset.univ
        (fun i m ↦ stepENorm θ ℱ m (restrict (E i) x))
        (fun i ↦ stepENorm_monotone θ ℱ _)
    rw [hsum, ENNReal.mul_iSup]
    refine iSup_le fun m ↦ ?_
    refine le_trans ?_ (stepENorm_le_tsirelsonENorm (m + 1) x)
    exact le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl

/-- Fatou initial-segment approximation: `tsirelsonENorm θ ℱ x` equals the supremum of the norms
of its finite initial truncations `restrict (Finset.Iic N) x`. -/
theorem tsirelsonENorm_eq_iSup_restrict_Iic (x : ℕ+ → 𝕜) :
    tsirelsonENorm θ ℱ x = ⨆ N : ℕ+, tsirelsonENorm θ ℱ (restrict (Finset.Iic N) x) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ tsirelsonENorm_mono fun n ↦ by
    simp only [restrict_apply]; split_ifs <;> simp)
  refine iSup_le fun m ↦ ?_
  induction m generalizing x with
  | zero =>
    refine iSup_le fun n ↦ ?_
    refine le_iSup_of_le n ?_
    calc
      ‖x n‖ₑ = ‖restrict (Finset.Iic n) x n‖ₑ := by simp [restrict_apply]
      _ ≤ tsirelsonENorm θ ℱ (restrict (Finset.Iic n) x) := enorm_coord_le_tsirelsonENorm _ n
  | succ m ih =>
    refine max_le (ih x) (iSup_le fun d ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    have hterm (i : Fin d) :
        stepENorm θ ℱ m (restrict (E i) x) ≤
          ⨆ N : ℕ+, stepENorm θ ℱ m (restrict (E i) (restrict (Finset.Iic N) x)) := by
      let N : ℕ+ := (E i).max' (hE.2.1 i)
      have hsub : E i ⊆ Finset.Iic N := fun a ha ↦ Finset.mem_Iic.mpr (Finset.le_max' _ a ha)
      refine le_iSup_of_le N ?_
      rw [restrict_restrict_of_subset hsub x]
    have hsum_le : ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x) ≤
        ⨆ N : ℕ+, ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) (restrict (Finset.Iic N) x)) := by
      calc
        ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x)
          ≤ ∑ i : Fin d,
              ⨆ N : ℕ+, stepENorm θ ℱ m (restrict (E i) (restrict (Finset.Iic N) x)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ⨆ N : ℕ+, ∑ i : Fin d,
              stepENorm θ ℱ m (restrict (E i) (restrict (Finset.Iic N) x)) := by
            classical
            induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, ihs]; simp_rw [Finset.sum_insert ha]
              refine le_antisymm ?_ (iSup_le fun N ↦ add_le_add
                (le_iSup (fun M ↦ stepENorm θ ℱ m (restrict (E a) (restrict (Finset.Iic M) x))) N)
                (le_iSup (fun M ↦ ∑ i ∈ s,
                  stepENorm θ ℱ m (restrict (E i) (restrict (Finset.Iic M) x))) N))
              rw [ENNReal.iSup_add]; refine iSup_le fun N₁ ↦ ?_; rw [ENNReal.add_iSup]
              refine iSup_le fun N₂ ↦ le_iSup_of_le (max N₁ N₂) (add_le_add ?_ ?_)
              · exact stepENorm_mono m fun n ↦ by
                  simp only [restrict_apply, Finset.mem_Iic]
                  by_cases hnE : n ∈ E a
                  · by_cases h1 : n ≤ N₁
                    · simp [hnE, h1, h1.trans (le_max_left N₁ N₂)]
                    · simp [hnE, h1]
                  · simp [hnE]
              · refine Finset.sum_le_sum fun i _ ↦ stepENorm_mono m fun n ↦ ?_
                simp only [restrict_apply, Finset.mem_Iic]
                by_cases hnE : n ∈ E i
                · by_cases h1 : n ≤ N₂
                  · simp [hnE, h1, h1.trans (le_max_right N₁ N₂)]
                  · simp [hnE, h1]
                · simp [hnE]
    calc
      ENNReal.ofReal θ * ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) x)
        ≤ ENNReal.ofReal θ *
            ⨆ N : ℕ+, ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) (restrict (Finset.Iic N) x)) :=
          mul_le_mul_right hsum_le _
      _ = ⨆ N : ℕ+, ENNReal.ofReal θ *
            ∑ i : Fin d, stepENorm θ ℱ m (restrict (E i) (restrict (Finset.Iic N) x)) :=
          ENNReal.mul_iSup (ENNReal.ofReal θ) _
      _ ≤ ⨆ N : ℕ+, stepENorm θ ℱ (m + 1) (restrict (Finset.Iic N) x) :=
          iSup_mono fun N ↦
            le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
      _ ≤ ⨆ N : ℕ+, tsirelsonENorm θ ℱ (restrict (Finset.Iic N) x) :=
          iSup_mono fun N ↦ stepENorm_le_tsirelsonENorm (m + 1) _

end ENormProperties

end RestrictAndENorm

/-! ### The Banach space `PaperLib.CombinatorialTsirelson.Space 𝕜 θ ℱ` -/

/-- The combinatorial Tsirelson Banach space `T[θ, ℱ]` over `𝕜` (`[SeminormedAddCommGroup 𝕜]`),
consisting of sequences `x : ℕ+ → 𝕜` with finite combinatorial Tsirelson extended norm
`tsirelsonENorm θ ℱ x < ⊤`. -/
structure Space (𝕜 : Type*) (θ : ℝ) (ℱ : Set (Finset ℕ+)) [SeminormedAddCommGroup 𝕜] where
  /-- The underlying coordinate sequence `ℕ+ → 𝕜`. -/
  toFun : ℕ+ → 𝕜
  /-- Finiteness of the combinatorial Tsirelson extended norm. -/
  mem_tsirelson : tsirelsonENorm θ ℱ toFun < ⊤

namespace Space

section BanachStructure

variable {𝕜 : Type*} {θ : ℝ} {ℱ : Set (Finset ℕ+)} [RCLike 𝕜]

/-- Coercion from `Space 𝕜 θ ℱ` to sequences `ℕ+ → 𝕜`. -/
instance : FunLike (Space 𝕜 θ ℱ) ℕ+ 𝕜 where
  coe := Space.toFun
  coe_injective x y h := by cases x; cases y; congr

@[ext]
theorem ext {x y : Space 𝕜 θ ℱ} (h : ∀ n, x n = y n) : x = y :=
  DFunLike.ext x y h

@[simp]
theorem coe_mk (f : ℕ+ → 𝕜) (hf : tsirelsonENorm θ ℱ f < ⊤) :
    ⇑(⟨f, hf⟩ : Space 𝕜 θ ℱ) = f := by
  rfl

instance : Zero (Space 𝕜 θ ℱ) := ⟨⟨0, by simp⟩⟩

instance : Add (Space 𝕜 θ ℱ) :=
  ⟨fun x y ↦ ⟨x + y, lt_of_le_of_lt (tsirelsonENorm_add_le x y)
    (ENNReal.add_lt_top.2 ⟨x.mem_tsirelson, y.mem_tsirelson⟩)⟩⟩

instance : Neg (Space 𝕜 θ ℱ) :=
  ⟨fun x ↦ ⟨-x, lt_of_le_of_lt
    (tsirelsonENorm_mono (x := -x.toFun) (y := x.toFun) fun n ↦ by simp) x.mem_tsirelson⟩⟩

instance : Sub (Space 𝕜 θ ℱ) := ⟨fun x y ↦ x + -y⟩

instance : SMul 𝕜 (Space 𝕜 θ ℱ) :=
  ⟨fun c x ↦ ⟨c • x, by
    rw [tsirelsonENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top x.mem_tsirelson⟩⟩

@[simp] theorem zero_apply (n : ℕ+) : (0 : Space 𝕜 θ ℱ) n = 0 := rfl

@[simp] theorem add_apply (x y : Space 𝕜 θ ℱ) (n : ℕ+) : (x + y) n = x n + y n := rfl

@[simp] theorem neg_apply (x : Space 𝕜 θ ℱ) (n : ℕ+) : (-x) n = -x n := rfl

@[simp] theorem sub_apply (x y : Space 𝕜 θ ℱ) (n : ℕ+) : (x - y) n = x n - y n :=
  (sub_eq_add_neg (x n) (y n)).symm

@[simp] theorem smul_apply (c : 𝕜) (x : Space 𝕜 θ ℱ) (n : ℕ+) : (c • x) n = c * x n := rfl

instance : AddCommGroup (Space 𝕜 θ ℱ) where
  add_assoc x y z := by ext n; exact add_assoc (x n) (y n) (z n)
  zero_add x := by ext n; exact zero_add (x n)
  add_zero x := by ext n; exact add_zero (x n)
  add_comm x y := by ext n; exact add_comm (x n) (y n)
  neg_add_cancel x := by ext n; exact neg_add_cancel (x n)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module 𝕜 (Space 𝕜 θ ℱ) where
  one_smul x := by ext n; exact one_mul (x n)
  mul_smul a b x := by ext n; exact mul_assoc a b (x n)
  smul_zero a := by ext _n; exact mul_zero a
  smul_add a x y := by ext n; exact mul_add a (x n) (y n)
  add_smul a b x := by ext n; exact add_mul a b (x n)
  zero_smul x := by ext n; exact zero_mul (x n)

@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Space 𝕜 θ ℱ) (n : ℕ+) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

noncomputable instance : Norm (Space 𝕜 θ ℱ) :=
  ⟨fun x ↦ (tsirelsonENorm θ ℱ x).toReal⟩

theorem norm_def (x : Space 𝕜 θ ℱ) : ‖x‖ = (tsirelsonENorm θ ℱ x).toReal := rfl

noncomputable instance : NormedAddCommGroup (Space 𝕜 θ ℱ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, show ⇑(0 : Space 𝕜 θ ℱ) = 0 from rfl, tsirelsonENorm_zero]; simp
      add_le' := fun x y ↦ (ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨x.mem_tsirelson.ne, y.mem_tsirelson.ne⟩)
        (tsirelsonENorm_add_le x y)).trans_eq
        (ENNReal.toReal_add x.mem_tsirelson.ne y.mem_tsirelson.ne)
      neg' := fun x ↦ congrArg ENNReal.toReal <| le_antisymm
        (tsirelsonENorm_mono fun n ↦ by simp) (tsirelsonENorm_mono fun n ↦ by simp)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : tsirelsonENorm θ ℱ x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right x.mem_tsirelson.ne
        refine ext fun n ↦ ?_
        have hle : ‖x n‖ₑ ≤ 0 := h0 ▸ enorm_coord_le_tsirelsonENorm x n
        simpa [zero_apply] using le_antisymm hle bot_le }

theorem enorm_eq_tsirelsonENorm (x : Space 𝕜 θ ℱ) : ‖x‖ₑ = tsirelsonENorm θ ℱ x := by
  rw [← ofReal_norm, norm_def]; exact ENNReal.ofReal_toReal x.mem_tsirelson.ne

noncomputable instance : NormedSpace 𝕜 (Space 𝕜 θ ℱ) where
  norm_smul_le c x := by
    change (tsirelsonENorm θ ℱ ⇑(c • x)).toReal ≤ ‖c‖ * (tsirelsonENorm θ ℱ ⇑x).toReal
    rw [show ⇑(c • x) = c • ⇑x by ext n; exact smul_apply c x n,
      tsirelsonENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Coordinatewise domination implies norm domination in `Space 𝕜 θ ℱ`. -/
theorem norm_le_of_norm_coord_le {x y : Space 𝕜 θ ℱ} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) :
    ‖x‖ ≤ ‖y‖ :=
  ENNReal.toReal_mono y.mem_tsirelson.ne (tsirelsonENorm_mono fun n ↦ by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h n))

/-- Each coordinate is bounded in norm by the combinatorial Tsirelson norm. -/
theorem coord_norm_le_norm (x : Space 𝕜 θ ℱ) (n : ℕ+) : ‖x n‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def]
  exact ENNReal.toReal_mono x.mem_tsirelson.ne (enorm_coord_le_tsirelsonENorm x n)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun b ↦ ∑ i ∈ s, g i b) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [zero_add] using
      (hg a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Completeness of `Space 𝕜 θ ℱ` for `θ ≤ 1`. -/
instance [Fact (θ ≤ 1)] : CompleteSpace (Space 𝕜 θ ℱ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hθ1 : θ ≤ 1 := Fact.out
  have hcoord (n : ℕ+) : ∃ l : 𝕜, Tendsto (fun a ↦ u a n) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 1 (fun z : Space 𝕜 θ ℱ ↦ z n) from fun x y ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa using coord_norm_le_norm (x - y) n))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ A : ℕ, ∀ a ≥ A,
      tsirelsonENorm θ ℱ (x - ⇑(u a)) ≤ ENNReal.ofReal ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨A, fun a ha ↦ ?_⟩
    rw [tsirelsonENorm_eq_iSup_restrict_Iic]
    refine iSup_le fun N ↦ ?_
    have hsplit (b : ℕ) :
        tsirelsonENorm θ ℱ (restrict (Finset.Iic N) (x - ⇑(u a))) ≤
        (∑ n ∈ Finset.Iic N, ‖x n - u b n‖ₑ) + tsirelsonENorm θ ℱ (⇑(u b) - ⇑(u a)) := by
      rw [show restrict (Finset.Iic N) (x - ⇑(u a)) =
          restrict (Finset.Iic N) (x - ⇑(u b)) +
          restrict (Finset.Iic N) (⇑(u b) - ⇑(u a)) by
        ext n; simp only [restrict_apply, Pi.add_apply, Pi.sub_apply]; split_ifs <;> abel]
      refine (tsirelsonENorm_add_le _ _).trans (add_le_add ?_
        (tsirelsonENorm_mono fun n ↦ by simp only [restrict_apply]; split_ifs <;> simp))
      refine (tsirelsonENorm_le_tsum hθ1 _).trans_eq ?_
      rw [tsum_eq_sum (s := Finset.Iic N) (fun n hn ↦ by simp [restrict_apply, hn])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [restrict_apply, hn]
    have htend : Tendsto (fun b ↦ ∑ n ∈ Finset.Iic N, ‖x n - u b n‖ₑ) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero (Finset.Iic N) _ fun n _ ↦ ?_
      have hsub : Tendsto (fun b ↦ x n - u b n) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := x n)).sub (hx n)
      simpa using hsub.eNorm
    refine ge_of_tendsto (by simpa only [zero_add] using htend.add tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop A] with b hb
    refine (hsplit b).trans (add_le_add le_rfl ?_)
    rw [show ⇑(u b) - ⇑(u a) = ⇑(u b - u a) by ext n; exact (sub_apply (u b) (u a) n).symm,
      ← enorm_eq_tsirelsonENorm (u b - u a), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (dist_eq_norm (u b) (u a) ▸ (hA b hb a ha).le)
  obtain ⟨A₀, hA₀⟩ := htail 1 zero_lt_one
  have hxmem : tsirelsonENorm θ ℱ x < ⊤ := by
    rw [show x = (x - ⇑(u A₀)) + ⇑(u A₀) by ext n; simp]
    exact lt_of_le_of_lt (tsirelsonENorm_add_le _ _)
      (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hA₀ A₀ le_rfl) ENNReal.ofReal_lt_top,
        (u A₀).mem_tsirelson⟩)
  refine ⟨⟨x, hxmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def,
    show ⇑((⟨x, hxmem⟩ : Space 𝕜 θ ℱ) - u a) = x - ⇑(u a) by
      ext n; exact sub_apply ⟨x, hxmem⟩ (u a) n]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA a ha)).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)

end BanachStructure

/-! ### Coordinate projections, implicit norm identity, block bounds, and basis -/

section OperationsAndBasis

variable (𝕜 : Type*) (θ : ℝ) (ℱ : Set (Finset ℕ+)) [RCLike 𝕜]

/-- The `n`-th standard unit basis vector `e_n` of `Space 𝕜 θ ℱ` (`θ ≤ 1`). -/
noncomputable def basisVec [Fact (θ ≤ 1)] (n : ℕ+) : Space 𝕜 θ ℱ :=
  ⟨Pi.single n (1 : 𝕜), by rw [tsirelsonENorm_single Fact.out n]; exact ENNReal.one_lt_top⟩

@[simp]
theorem basisVec_apply [Fact (θ ≤ 1)] (n m : ℕ+) :
    basisVec 𝕜 θ ℱ n m = (Pi.single n (1 : 𝕜) : ℕ+ → 𝕜) m := by
  unfold basisVec; rfl

@[simp]
theorem norm_basisVec [Fact (θ ≤ 1)] (n : ℕ+) : ‖basisVec 𝕜 θ ℱ n‖ = 1 := by
  simp [norm_def, basisVec, tsirelsonENorm_single Fact.out n]

/-- The `n`-th coordinate continuous linear functional `e_n^*` on `Space 𝕜 θ ℱ`. -/
noncomputable def coordCLM (n : ℕ+) : StrongDual 𝕜 (Space 𝕜 θ ℱ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by simpa using coord_norm_le_norm x n)

@[simp]
theorem coordCLM_apply (n : ℕ+) (x : Space 𝕜 θ ℱ) : coordCLM 𝕜 θ ℱ n x = x n := by
  unfold coordCLM; rfl

@[simp]
theorem norm_coordCLM [Fact (θ ≤ 1)] (n : ℕ+) : ‖coordCLM 𝕜 θ ℱ n‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using coord_norm_le_norm x n) ?_
  simpa [coordCLM_apply, basisVec_apply] using (coordCLM 𝕜 θ ℱ n).le_opNorm (basisVec 𝕜 θ ℱ n)

/-- Coordinate projection `E x` onto `E : Finset ℕ+` as a bounded linear operator on
`Space 𝕜 θ ℱ`. -/
noncomputable def restrictOp (E : Finset ℕ+) : Space 𝕜 θ ℱ →L[𝕜] Space 𝕜 θ ℱ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨restrict E x, lt_of_le_of_lt
        (tsirelsonENorm_mono fun n ↦ by
          simp only [restrict_apply]
          by_cases hn : n ∈ E
          · simp only [hn, ↓reduceIte]; exact le_rfl
          · simp [hn])
        x.mem_tsirelson⟩
      map_add' := fun x y ↦ by
        ext n
        change restrict E (⇑(x + y)) n = restrict E (⇑x) n + restrict E (⇑y) n
        simp only [restrict_apply, add_apply]
        by_cases hn : n ∈ E <;> simp [hn]
      map_smul' := fun c x ↦ by
        ext n
        change restrict E (⇑(c • x)) n = c * restrict E (⇑x) n
        simp only [restrict_apply, smul_apply]
        by_cases hn : n ∈ E <;> simp [hn] }
    1 (fun x ↦ by
      rw [one_mul]
      refine norm_le_of_norm_coord_le fun n ↦ ?_
      change ‖restrict E x n‖ ≤ ‖x n‖
      simp only [restrict_apply]
      by_cases hn : n ∈ E <;> simp [hn])

@[simp]
theorem restrictOp_apply (E : Finset ℕ+) (x : Space 𝕜 θ ℱ) (n : ℕ+) :
    restrictOp 𝕜 θ ℱ E x n = restrict E x n := by
  unfold restrictOp; rfl

theorem norm_restrictOp_le (E : Finset ℕ+) (x : Space 𝕜 θ ℱ) :
    ‖restrictOp 𝕜 θ ℱ E x‖ ≤ ‖x‖ := by
  refine norm_le_of_norm_coord_le fun n ↦ ?_
  simp only [restrictOp_apply, restrict_apply]
  by_cases hn : n ∈ E <;> simp [hn]

/-- For any `ℱ`-admissible tuple `E : Fin d → Finset ℕ+`, `θ * ∑ i, ‖restrictOp E_i x‖ ≤ ‖x‖`. -/
theorem norm_ge_theta_sum_restrict [Fact (0 < θ)] {d : ℕ} {E : Fin d → Finset ℕ+}
    (hE : IsBlockAdmissible ℱ E) (x : Space 𝕜 θ ℱ) :
    θ * ∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) x‖ ≤ ‖x‖ := by
  have hθ0 : 0 < θ := Fact.out
  have h1 : ENNReal.ofReal θ * ∑ i : Fin d, tsirelsonENorm θ ℱ (restrict (E i) (⇑x)) ≤
      tsirelsonENorm θ ℱ (⇑x) := by
    rw [tsirelsonENorm_eq (⇑x)]
    exact le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
  have hnorm : ∀ i : Fin d,
      ‖restrictOp 𝕜 θ ℱ (E i) x‖ = (tsirelsonENorm θ ℱ (restrict (E i) (⇑x))).toReal := by
    intro i
    change (tsirelsonENorm θ ℱ (⇑(restrictOp 𝕜 θ ℱ (E i) x))).toReal = _
    congr 2
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      tsirelsonENorm θ ℱ (restrict (E i) (⇑x)) ≠ ⊤ := by
    intro i _
    have hfun : restrict (E i) (⇑x) = ⇑(restrictOp 𝕜 θ ℱ (E i) x) :=
      funext fun n ↦ (restrictOp_apply 𝕜 θ ℱ (E i) x n).symm
    rw [hfun]
    exact (restrictOp 𝕜 θ ℱ (E i) x).mem_tsirelson.ne
  have hto := ENNReal.toReal_mono x.mem_tsirelson.ne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0.le, ENNReal.toReal_sum hfin] at hto
  rw [show (∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) x‖) =
      ∑ i : Fin d, (tsirelsonENorm θ ℱ (restrict (E i) (⇑x))).toReal from
    Finset.sum_congr rfl fun i _ ↦ hnorm i]
  exact hto

private lemma ciSup_admissible_le {d : ℕ} {g : (Fin d → Finset ℕ+) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ E, IsBlockAdmissible ℱ E → g E ≤ C) :
    (⨆ (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E), g E) ≤ C := by
  by_cases hne : ∃ E : Fin d → Finset ℕ+, IsBlockAdmissible ℱ E
  · obtain ⟨E₀, _⟩ := hne
    have : Nonempty (Fin d → Finset ℕ+) := ⟨E₀⟩
    refine ciSup_le fun E ↦ ?_
    by_cases hE : IsBlockAdmissible ℱ E
    · simp only [ciSup_pos hE]; exact hg E hE
    · simp only [ciSup_neg hE, Real.sSup_empty]; exact hC
  · push Not at hne
    have hE0 : ∀ E : Fin d → Finset ℕ+, (⨆ (_ : IsBlockAdmissible ℱ E), g E) = 0 := by
      intro E
      simp [hne E]
    simp_rw [hE0]
    simpa using hC

/-- Implicit fixed-point identity for the norm on `Space 𝕜 θ ℱ`:
`‖x‖ = max (⨆ n, ‖x n‖) (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
  θ * ∑ i, ‖restrictOp E_i x‖)`. -/
theorem norm_eq_max_sup [Fact (0 < θ)] (x : Space 𝕜 θ ℱ) :
    ‖x‖ = max (⨆ n, ‖x n‖)
      (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
        θ * ∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) x‖) := by
  have hθ0 : 0 < θ := Fact.out
  refine le_antisymm ?_ ?_
  · change (tsirelsonENorm θ ℱ (⇑x)).toReal ≤ _
    rw [tsirelsonENorm_eq (⇑x)]
    set A := (⨆ n, ‖x n‖ₑ)
    set B := (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
      ENNReal.ofReal θ * ∑ i : Fin d, tsirelsonENorm θ ℱ (restrict (E i) x))
    rcases le_total A B with hle | hle
    · rw [max_eq_right hle]
      refine le_max_of_le_right ?_
      have hbdd : BddAbove (Set.range fun d : ℕ ↦
          ⨆ (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
            θ * ∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) x‖) :=
        ⟨‖x‖, by
          rintro _ ⟨d, rfl⟩
          exact ciSup_admissible_le ℱ (norm_nonneg x)
            fun E hE ↦ norm_ge_theta_sum_restrict 𝕜 θ ℱ hE x⟩
      have hnonneg_sup : 0 ≤ ⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
          θ * ∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) x‖ := by
        have h0 : (⨆ (E : Fin 0 → Finset ℕ+) (_ : IsBlockAdmissible ℱ E),
            θ * ∑ i : Fin 0, ‖restrictOp 𝕜 θ ℱ (E i) x‖) = 0 := by
          have hE0 : ∀ E : Fin 0 → Finset ℕ+,
              (⨆ (_ : IsBlockAdmissible ℱ E), θ * ∑ i : Fin 0, ‖restrictOp 𝕜 θ ℱ (E i) x‖) = 0 := by
            intro E
            have hnotE : ¬ IsBlockAdmissible ℱ E := fun hE ↦ by have := hE.1; omega
            simp [hnotE]
          simp_rw [hE0]
          simp
        rw [← h0]; exact le_ciSup hbdd 0
      refine ENNReal.toReal_le_of_le_ofReal hnonneg_sup ?_
      refine iSup_le fun d ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
      have hval : ENNReal.ofReal (θ * ∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) x‖) =
          ENNReal.ofReal θ * ∑ i : Fin d, tsirelsonENorm θ ℱ (restrict (E i) x) := by
        rw [ENNReal.ofReal_mul hθ0.le,
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ norm_nonneg _)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ENNReal.ofReal (tsirelsonENorm θ ℱ (restrict (E i) x)).toReal = _
        exact ENNReal.ofReal_toReal (restrictOp 𝕜 θ ℱ (E i) x).mem_tsirelson.ne
      rw [← hval]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbddE : BddAbove (Set.range fun E : Fin d → Finset ℕ+ ↦
          ⨆ (_ : IsBlockAdmissible ℱ E), θ * ∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) x‖) := by
        refine ⟨‖x‖, ?_⟩
        rintro _ ⟨E', rfl⟩
        by_cases hE' : IsBlockAdmissible ℱ E'
        · simp only [ciSup_pos hE']; exact norm_ge_theta_sum_restrict 𝕜 θ ℱ hE' x
        · simp only [ciSup_neg hE', Real.sSup_empty]; exact norm_nonneg x
      have : Nonempty (Fin d → Finset ℕ+) := ⟨E⟩
      refine le_trans ?_ (le_ciSup hbdd d)
      refine le_trans ?_ (le_ciSup hbddE E)
      simp only [ciSup_pos hE, le_rfl]
    · rw [max_eq_left hle]
      refine le_max_of_le_left ?_
      have hbdd_n : BddAbove (Set.range fun n : ℕ+ ↦ ‖x n‖) :=
        ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact coord_norm_le_norm x n⟩
      refine ENNReal.toReal_le_of_le_ofReal
        (le_trans (norm_nonneg (x 1)) (le_ciSup hbdd_n 1)) ?_
      refine iSup_le fun n ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd_n n)
  · refine max_le (ciSup_le fun n ↦ coord_norm_le_norm x n) ?_
    refine ciSup_le fun d ↦ ciSup_admissible_le ℱ (norm_nonneg x)
      fun E hE ↦ norm_ge_theta_sum_restrict 𝕜 θ ℱ hE x

/-- Block lower bound: if `x : Fin d → Space 𝕜 θ ℱ` (`1 ≤ d`) consists of vectors supported
on strictly ordered finite sets `E i` (`E i ≠ ∅`, `FinsetLt (E i) (E j)` for `i < j`) whose minima
belong to `ℱ`, then `θ * ∑ i, ‖x i‖ ≤ ‖w + ∑ i, x i‖` for every `w` supported strictly before
`E 0`. -/
theorem norm_sum_block_ge [Fact (0 < θ)] {d : ℕ} (hd : 1 ≤ d) {E : Fin d → Finset ℕ+}
    (hEne : ∀ i, (E i).Nonempty) (hElt : ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j))
    (hEmem : blockMinima E hEne ∈ ℱ) {w : Space 𝕜 θ ℱ} {Ew : Finset ℕ+}
    (hw_supp : ∀ n, w n ≠ 0 → n ∈ Ew) (hw_lt : FinsetLt Ew (E ⟨0, hd⟩))
    {x : Fin d → Space 𝕜 θ ℱ} (hx_supp : ∀ i n, x i n ≠ 0 → n ∈ E i) :
    θ * ∑ i : Fin d, ‖x i‖ ≤ ‖w + ∑ i : Fin d, x i‖ := by
  have : NeZero d := ⟨by omega⟩
  have hadm : IsBlockAdmissible ℱ E := IsBlockAdmissible.mk' hd hEne hElt hEmem
  have hproj : ∀ i : Fin d, restrictOp 𝕜 θ ℱ (E i) (w + ∑ j : Fin d, x j) = x i := by
    intro i
    ext n
    simp only [restrictOp_apply, restrict_apply, add_apply, finset_sum_apply]
    by_cases hn : n ∈ E i
    · simp only [hn, ↓reduceIte]
      have hwn : w n = 0 := by
        by_contra hne
        have hlt_i : FinsetLt Ew (E i) := by
          by_cases hi0 : i = ⟨0, hd⟩
          · exact hi0 ▸ hw_lt
          · exact hw_lt.trans (hElt (Fin.pos_iff_ne_zero.mpr hi0)) (hEne ⟨0, hd⟩)
        exact lt_irrefl n (finsetLt_iff.mp hlt_i n (hw_supp n hne) n hn)
      have hsum_i : ∑ j : Fin d, x j n = x i n := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
        by_contra hne
        exact Finset.disjoint_left.mp (hadm.disjoint hji) (hx_supp j n hne) hn
      rw [hwn, zero_add, hsum_i]
    · simp only [hn, ↓reduceIte]
      by_contra hne
      exact hn (hx_supp i n (Ne.symm hne))
  calc
    θ * ∑ i : Fin d, ‖x i‖
      = θ * ∑ i : Fin d, ‖restrictOp 𝕜 θ ℱ (E i) (w + ∑ j : Fin d, x j)‖ := by
          simp_rw [hproj]
    _ ≤ ‖w + ∑ i : Fin d, x i‖ := norm_ge_theta_sum_restrict 𝕜 θ ℱ hadm _

private lemma finset_sum_smul_basisVec_apply [Fact (θ ≤ 1)] (s : Finset ℕ+) (a : ℕ+ → 𝕜)
    (n : ℕ+) : (∑ i ∈ s, a i • basisVec 𝕜 θ ℱ i) n = restrict s a n := by
  classical
  simp only [finset_sum_apply, smul_apply, basisVec_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, restrict_apply]
  exact Finset.sum_ite_eq s n a

private lemma tendsto_tail_zero_of_schreierOne_subset [Fact (0 < θ)]
    (hS1 : schreierOne ⊆ ℱ) (x : Space 𝕜 θ ℱ) :
    ∀ ε > 0, ∃ N : ℕ+, tsirelsonENorm θ ℱ (fun n ↦ if N < n then x n else 0) <
      ENNReal.ofReal ε := by
  have hθ0 : 0 < θ := Fact.out
  intro ε hε; by_contra hnot; push Not at hnot
  have hstep (L : ℕ+) : ∃ M : ℕ+, L < M ∧ ENNReal.ofReal (ε / 2) ≤
      tsirelsonENorm θ ℱ (restrict (Finset.Ioc L M) x) := by
    have hlt := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)) (hnot L)
    rw [tsirelsonENorm_eq_iSup_restrict_Iic] at hlt
    obtain ⟨M, hM⟩ := lt_iSup_iff.1 hlt
    have hLM : L < M := by
      by_contra hle
      have hlt_ML : M ≤ L := not_lt.1 hle
      have hzero : restrict (Finset.Iic M) (fun n ↦ if L < n then x n else 0) = 0 := by
        ext n; simp only [restrict_apply, Finset.mem_Iic, Pi.zero_apply]
        by_cases h1 : n ≤ M <;> by_cases h2 : L < n <;>
          simp only [h1, h2, ↓reduceIte]
        exact absurd h2 (not_lt.2 (h1.trans hlt_ML))
      rw [hzero, tsirelsonENorm_zero] at hM; exact not_lt_bot hM
    refine ⟨M, hLM, hM.le.trans_eq (congrArg _ (funext fun n ↦ ?_))⟩
    simp only [restrict_apply, Finset.mem_Iic, Finset.mem_Ioc]
    by_cases h1 : n ≤ M <;> by_cases h2 : L < n <;> simp [h1, h2]
  choose nextM hnextM_gt hnextM_norm using hstep
  have hreal (d : ℕ) (hd : 1 ≤ d) : θ * (d : ℝ) * (ε / 2) ≤ ‖x‖ := by
    have : NeZero d := ⟨by omega⟩
    let M₁ : ℕ+ := ⟨d, hd⟩
    let Lseq : ℕ → ℕ+ := Nat.rec M₁ (fun _ prev ↦ nextM prev + 1)
    have hL_lt_next : ∀ j : ℕ, Lseq j < nextM (Lseq j) := fun j ↦ hnextM_gt (Lseq j)
    have hL_strict : StrictMono Lseq := strictMono_nat_of_lt_succ fun j ↦
      lt_trans (hnextM_gt (Lseq j)) (PNat.lt_succ_self _)
    let E : Fin d → Finset ℕ+ := fun i ↦ Finset.Ioc (Lseq i.val) (nextM (Lseq i.val))
    have hEne : ∀ i, (E i).Nonempty := fun i ↦ Finset.nonempty_Ioc.2 (hL_lt_next i.val)
    have hElt : ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j) := by
      intro i j hij
      rw [finsetLt_iff]
      intro a ha b hb
      have h1 : a ≤ nextM (Lseq i.val) := (Finset.mem_Ioc.1 ha).2
      have h2 : Lseq (i.val + 1) ≤ Lseq j.val := hL_strict.monotone (Nat.succ_le_of_lt hij)
      have h3 : Lseq j.val < b := (Finset.mem_Ioc.1 hb).1
      exact lt_of_le_of_lt h1 (lt_trans (PNat.lt_succ_self _) (lt_of_le_of_lt h2 h3))
    have hmin_ge : ∀ i : Fin d, Lseq i.val ≤ (E i).min' (hEne i) := by
      intro i
      exact le_of_lt (Finset.mem_Ioc.1 (Finset.min'_mem _ (hEne i))).1
    have hmin_mem : blockMinima E hEne ∈ ℱ := by
      apply hS1
      rw [mem_schreierOne_iff]
      refine Or.inr fun a ha ↦ ?_
      rcases mem_blockMinima_iff.1 ha with ⟨i, rfl⟩
      have hcard : (blockMinima E hEne).card ≤ d :=
        (Finset.card_image_le).trans (by simp)
      have hle_L : M₁ ≤ Lseq i.val := hL_strict.monotone (Nat.zero_le i.val)
      exact hcard.trans (hle_L.trans (hmin_ge i))
    have hadm : IsBlockAdmissible ℱ E := IsBlockAdmissible.mk' hd hEne hElt hmin_mem
    have hbound : ENNReal.ofReal θ * (d : ℝ≥0∞) * ENNReal.ofReal (ε / 2) ≤
        tsirelsonENorm θ ℱ x := by
      have h1 : ENNReal.ofReal θ * (d : ℝ≥0∞) * ENNReal.ofReal (ε / 2) ≤
          ENNReal.ofReal θ * ∑ i : Fin d, tsirelsonENorm θ ℱ (restrict (E i) x) := by
        rw [show ENNReal.ofReal θ * (d : ℝ≥0∞) * ENNReal.ofReal (ε / 2) =
          ENNReal.ofReal θ * ∑ _ : Fin d, ENNReal.ofReal (ε / 2) by simp [mul_assoc]]
        exact mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hnextM_norm (Lseq i.val)) _
      refine h1.trans ?_
      rw [tsirelsonENorm_eq x]
      exact le_max_of_le_right <| le_iSup_of_le d <| le_iSup_of_le E <| le_iSup_of_le hadm le_rfl
    have hto := ENNReal.toReal_mono x.mem_tsirelson.ne hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0.le,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (half_pos hε).le] at hto
    exact hto
  have hpos : 0 < θ * (ε / 2) := by positivity
  obtain ⟨d, hd⟩ := exists_nat_gt (‖x‖ / (θ * (ε / 2)))
  have h1 := (div_lt_iff₀ hpos).1 (hd.trans_le (Nat.cast_le.2 (le_max_left d 1)))
  have h2 := hreal (max d 1) (le_max_right d 1)
  nlinarith

/-- When `schreierOne ⊆ ℱ` and `0 < θ ≤ 1`, `(basisVec 𝕜 θ ℱ n)_{n=1}^∞` is an unconditional
Schauder basis of `Space 𝕜 θ ℱ`. -/
noncomputable def unconditionalBasis [Fact (0 < θ)] [Fact (θ ≤ 1)] (hS1 : schreierOne ⊆ ℱ) :
    UnconditionalSchauderBasis ℕ+ 𝕜 (Space 𝕜 θ ℱ) where
  basis := basisVec 𝕜 θ ℱ
  coord := coordCLM 𝕜 θ ℱ
  ortho i j := by classical simp [coordCLM_apply, basisVec_apply, Pi.single_apply]
  expansion x := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := tendsto_tail_zero_of_schreierOne_subset 𝕜 θ ℱ hS1 x ε hε
    refine ⟨Finset.Iic N, fun s hs ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, norm_def]
    have hmono : tsirelsonENorm θ ℱ (⇑(x - ∑ i ∈ s, coordCLM 𝕜 θ ℱ i x • basisVec 𝕜 θ ℱ i)) ≤
        tsirelsonENorm θ ℱ (fun n ↦ if N < n then x n else 0) :=
      tsirelsonENorm_mono fun n ↦ by
        simp only [sub_apply, coordCLM_apply, finset_sum_smul_basisVec_apply, restrict_apply]
        by_cases hn : n ≤ N
        · simp [hs (Finset.mem_Iic.2 hn), not_lt.2 hn]
        · push Not at hn; simp only [hn, ↓reduceIte]; split_ifs <;> simp
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (lt_of_le_of_lt hmono hN)).trans_eq
      (ENNReal.toReal_ofReal hε.le)

@[simp]
theorem unconditionalBasis_apply [Fact (0 < θ)] [Fact (θ ≤ 1)] (hS1 : schreierOne ⊆ ℱ) (n : ℕ+) :
    unconditionalBasis 𝕜 θ ℱ hS1 n = basisVec 𝕜 θ ℱ n := by
  unfold unconditionalBasis; rfl

@[simp]
theorem unconditionalBasis_coord [Fact (0 < θ)] [Fact (θ ≤ 1)] (hS1 : schreierOne ⊆ ℱ) (n : ℕ+) :
    (unconditionalBasis 𝕜 θ ℱ hS1).coord n = coordCLM 𝕜 θ ℱ n := by
  unfold unconditionalBasis; rfl

/-- Each basis vector of `unconditionalBasis` is normalized (`‖e_n‖ = 1`). -/
theorem norm_unconditionalBasis [Fact (0 < θ)] [Fact (θ ≤ 1)] (hS1 : schreierOne ⊆ ℱ) (n : ℕ+) :
    ‖unconditionalBasis 𝕜 θ ℱ hS1 n‖ = 1 :=
  norm_basisVec 𝕜 θ ℱ n

/-- Finite projections of `unconditionalBasis` match `restrictOp`. -/
theorem unconditionalBasis_proj_apply [Fact (0 < θ)] [Fact (θ ≤ 1)] (hS1 : schreierOne ⊆ ℱ)
    (s : Finset ℕ+) (x : Space 𝕜 θ ℱ) (n : ℕ+) :
    (unconditionalBasis 𝕜 θ ℱ hS1).proj s x n = restrict s x n := by
  rw [GeneralSchauderBasis.proj_apply]; exact finset_sum_smul_basisVec_apply 𝕜 θ ℱ s x n

/-- All finite coordinate projections of `Space 𝕜 θ ℱ` have operator norm at most `1`. -/
theorem norm_unconditionalBasis_proj_le [Fact (0 < θ)] [Fact (θ ≤ 1)] (hS1 : schreierOne ⊆ ℱ)
    (s : Finset ℕ+) : ‖(unconditionalBasis 𝕜 θ ℱ hS1).proj s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; refine norm_le_of_norm_coord_le fun n ↦ ?_
    rw [unconditionalBasis_proj_apply, restrict_apply]; split_ifs <;> simp

end OperationsAndBasis

end Space

end PaperLib.CombinatorialTsirelson
