/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.QuasiIndependence
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.TorusLinearForm

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Inhomogeneous Linear-Form Metric Diophantine Approximation and Dilation Invariance

Metric theory of inhomogeneous systems of $m$ linear forms in $n$ variables on
$[0, 1)^{n \times m}$: inhomogeneous target and $\psi$-approximable sets, exact Lebesgue volumes,
pairwise independence for non-parallel integer vectors, the convergent inhomogeneous
Khintchine–Groshev theorem without monotonicity, Cassels–Beresnevich–Velani dilation invariance,
and the Allen–Ramírez open conjecture together with its truncation reductions.

## Main definitions

* `DiophantineApproximation.inhomLinearFormSet`: the level-`q` inhomogeneous linear-form target set
  inside `[0, 1)^{n × m}`.
* `DiophantineApproximation.inhomApproximableSetMultivariate`,
  `DiophantineApproximation.inhomApproximableSet`: multivariate and univariate inhomogeneous
  approximable sets on `[0, 1)^{n × m}`.
* `DiophantineApproximation.resonantHyperplane`, `DiophantineApproximation.l1Norm`: resonant affine
  hyperplane family and $\ell^1$-norm of a finitely indexed integer vector.
* `DiophantineApproximation.InhomogeneousKhintchineGroshevAt`,
  `DiophantineApproximation.AllenRamirezInhomogeneousKGConjecture`: the non-monotonic inhomogeneous
  Khintchine–Groshev zero–one predicate and the Allen–Ramírez conjecture in critical dimensions
  `(2, 1)` and `(1, 2)`.

## Main results

* `DiophantineApproximation.inhomLinearFormSet_eq_preimage_torusBall`,
  `DiophantineApproximation.inhomApproximableSetMultivariate_eq_shellLimsup`,
  `DiophantineApproximation.inhomApproximableSet_eq_shellLimsup`: torus-ball preimage and
  shell-`limsup` characterizations and measurability.
* `DiophantineApproximation.volume_inhomLinearFormSet_eq_pow_min`,
  `DiophantineApproximation.volume_inhomLinearFormSet`,
  `DiophantineApproximation.volume_inhomLinearFormSet_inter_of_not_areParallel`: exact target-set
  volume and pairwise independence for non-parallel `q, r`.
* `DiophantineApproximation.volume_inhomApproximableSetMultivariate_eq_zero_of_summable`,
  `DiophantineApproximation.volume_inhomApproximableSet_eq_zero_of_summable`: convergent
  inhomogeneous Khintchine–Groshev theorem without monotonicity.
* `DiophantineApproximation.setOf_exists_abs_realLinearForm_lt_eq_thickening`,
  `DiophantineApproximation.inhomApproximableSetMultivariate_mul_ae_eq`,
  `DiophantineApproximation.volume_iUnion_natCast_mul_inhomApproximableSetMultivariate_eq`,
  `DiophantineApproximation.inhomApproximableSet_mul_ae_eq`: exact $\ell^\infty$-thickening
  identity and Cassels–Beresnevich–Velani dilation invariance.
* `DiophantineApproximation.inhomogeneousKhintchineGroshevAt_iff_divergent`,
  `DiophantineApproximation.exists_le_of_not_summable_pow_mul`,
  `DiophantineApproximation.exists_le_div_of_not_summable_mul`: divergence-only and truncation
  reductions.

## References

* G. Harman, *Metric Number Theory*, London Mathematical Society Monographs, Oxford University
  Press, 1998, DOI `10.1093/oso/9780198500834.001.0001`.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785, Springer, 1980,
  DOI `10.1007/bfb0087376`.
* J. W. S. Cassels, "Some metrical theorems in Diophantine approximation. I",
  *Proc. Cambridge Philos. Soc.* **46** (1950), 209–218, DOI `10.1017/s0305004100025676`.
* V. Beresnevich and S. Velani, "A note on zero-one laws in metrical Diophantine approximation",
  *Acta Arith.* **133** (2008), no. 4, 363–374, DOI `10.4064/aa133-4-5`.
* F. A. Ramírez, "Counterexamples, covering systems, and zero-one laws for inhomogeneous
  approximation", *Int. J. Number Theory* **13** (2017), no. 3, 633–654,
  DOI `10.1142/s1793042117500324`.
* D. Allen and F. A. Ramírez, "Inhomogeneous approximation for systems of linear forms with
  primitivity constraints", *Math. Z.* **308** (2024), DOI `10.1007/s00209-024-03639-w`.
* S. Kim, "Inhomogeneous Khintchine–Groshev theorem without monotonicity",
  *Bull. Lond. Math. Soc.* (2025), DOI `10.1112/blms.70114`.
* Seongmin Kim, *Inhomogeneous Khintchine-Groshev theorem without monotonicity*,
  arXiv:2411.07932 (2025) (source licensed under CC BY 4.0).

## Tags

Diophantine approximation, Khintchine-Groshev, inhomogeneous approximation, dilation invariance,
metric number theory
-/

public section

open Filter Function MeasureTheory Measure Set
open scoped ENNReal Topology

namespace DiophantineApproximation

/-! ### Section 1: Inhomogeneous Linear-Form Target Sets and $\psi$-Approximable Sets -/

section TargetAndApproximableSets

/-- The level-`q` inhomogeneous linear-form target set inside `[0, 1)^{n × m}`, consisting of
matrices `x ∈ unitCube (Fin n × Fin m)` admitting `p : Fin m → ℤ` with
`|realLinearForm q x j - p j - y j| < δ` for all `j : Fin m`. -/
@[expose] def inhomLinearFormSet (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ) (δ : ℝ) :
    Set (Fin n × Fin m → ℝ) :=
  {x | x ∈ unitCube (Fin n × Fin m) ∧
    ∃ p : Fin m → ℤ, ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ}

lemma inhomLinearFormSet_def (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ) (δ : ℝ) :
    inhomLinearFormSet n m y q δ =
      {x | x ∈ unitCube (Fin n × Fin m) ∧
        ∃ p : Fin m → ℤ, ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ} := rfl

@[simp, grind =] lemma mem_inhomLinearFormSet {n m : ℕ} {y : Fin m → ℝ} {q : Fin n → ℤ} {δ : ℝ}
    {x : Fin n × Fin m → ℝ} :
    x ∈ inhomLinearFormSet n m y q δ ↔
      x ∈ unitCube (Fin n × Fin m) ∧
        ∃ p : Fin m → ℤ, ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ := Iff.rfl

/-- Every inhomogeneous linear-form target set lies inside `DiophantineApproximation.unitCube
(Fin n × Fin m)`. -/
theorem inhomLinearFormSet_subset_unitCube (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ) (δ : ℝ) :
    inhomLinearFormSet n m y q δ ⊆ unitCube (Fin n × Fin m) := fun _ hx ↦ hx.1

/-- When `0 < m` and `δ ≤ 0`, `DiophantineApproximation.inhomLinearFormSet n m y q δ` is empty. -/
theorem inhomLinearFormSet_eq_empty_of_nonpos {n m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    (q : Fin n → ℤ) {δ : ℝ} (hδ : δ ≤ 0) : inhomLinearFormSet n m y q δ = ∅ := by
  ext x; simp only [mem_inhomLinearFormSet, mem_empty_iff_false, iff_false, not_and, not_exists]
  exact fun _ p hp ↦ (abs_nonneg _).not_gt ((hp ⟨0, hm⟩).trans_le hδ)

/-- Monotonicity of `DiophantineApproximation.inhomLinearFormSet` in the tolerance `δ`. -/
theorem inhomLinearFormSet_mono {n m : ℕ} (y : Fin m → ℝ) (q : Fin n → ℤ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : inhomLinearFormSet n m y q δ₁ ⊆ inhomLinearFormSet n m y q δ₂ :=
  fun _ ⟨hx, p, hp⟩ ↦ ⟨hx, p, fun j ↦ (hp j).trans_le hδ⟩

/-- Whenever `1 / 2 < δ`, `DiophantineApproximation.inhomLinearFormSet n m y q δ = unitCube (Fin
n × Fin m)`. -/
theorem inhomLinearFormSet_eq_unitCube_of_half_lt {n m : ℕ} (y : Fin m → ℝ) (q : Fin n → ℤ)
    {δ : ℝ} (hδ : (1 / 2 : ℝ) < δ) : inhomLinearFormSet n m y q δ = unitCube (Fin n × Fin m) := by
  refine Subset.antisymm (inhomLinearFormSet_subset_unitCube n m y q δ) fun x hx ↦
    ⟨hx, fun j ↦ round (realLinearForm q x j - y j), fun j ↦ ?_⟩
  exact (show realLinearForm q x j - (round (realLinearForm q x j - y j) : ℝ) - y j =
    (realLinearForm q x j - y j) - round (realLinearForm q x j - y j) by ring) ▸
      (abs_sub_round _).trans_lt hδ

private lemma dist_unitAddCircle_lt_iff {u v δ : ℝ} :
    dist (u : UnitAddCircle) (v : UnitAddCircle) < δ ↔ ∃ p : ℤ, |u - (p : ℝ) - v| < δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  refine ⟨fun h ↦ ⟨round (u - v), by
      rwa [show u - (round (u - v) : ℝ) - v = (u - v) - round (u - v) by ring]⟩, fun ⟨p, hp⟩ ↦
    (round_le (u - v) p).trans_lt (by rwa [show (u - v) - (p : ℝ) = u - (p : ℝ) - v by ring])⟩

/-- Exact torus-ball preimage characterization of `DiophantineApproximation.inhomLinearFormSet n
m y q δ`. -/
theorem inhomLinearFormSet_eq_preimage_torusBall (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ)
    (δ : ℝ) : inhomLinearFormSet n m y q δ = unitCube (Fin n × Fin m) ∩
      (fun x : Fin n × Fin m → ℝ ↦ toUnitAddTorus (Fin m) (realLinearForm q x)) ⁻¹'
        Set.univ.pi (fun j : Fin m ↦ Metric.ball (y j : UnitAddCircle) δ) := by
  ext x; simp only [mem_inhomLinearFormSet, mem_inter_iff, mem_preimage, mem_univ_pi,
    Metric.mem_ball, toUnitAddTorus_apply, dist_unitAddCircle_lt_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ j ↦ ⟨p j, hp j⟩, Classical.skolem.mp⟩

private lemma measurableSet_torusBall (m : ℕ) (y : Fin m → ℝ) (δ : ℝ) :
    MeasurableSet (Set.univ.pi fun j : Fin m ↦ Metric.ball (y j : UnitAddCircle) δ) :=
  MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet

/-- Every inhomogeneous linear-form target set is measurable. -/
theorem measurableSet_inhomLinearFormSet (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ) (δ : ℝ) :
    MeasurableSet (inhomLinearFormSet n m y q δ) := by
  rw [inhomLinearFormSet_eq_preimage_torusBall]
  exact measurableSet_unitCube.inter ((measurableSet_torusBall m y δ).preimage
    ((measurable_toUnitAddTorus (Fin m)).comp (measurable_realLinearForm q)))

/-- The multivariate inhomogeneous `Ψ`-approximable set inside `[0, 1)^{n × m}`, consisting of
matrices `x ∈ unitCube (Fin n × Fin m)` admitting infinitely many pairs
`(q, p) ∈ (ℤ^n \ {0}) × ℤ^m` with `|realLinearForm q x j - p j - y j| < Ψ q` for all `j`. -/
@[expose] def inhomApproximableSetMultivariate (n m : ℕ) (y : Fin m → ℝ) (Ψ : (Fin n → ℤ) → ℝ) :
    Set (Fin n × Fin m → ℝ) :=
  {x | x ∈ unitCube (Fin n × Fin m) ∧
    {qp : (Fin n → ℤ) × (Fin m → ℤ) | qp.1 ≠ 0 ∧
      ∀ j : Fin m, |realLinearForm qp.1 x j - (qp.2 j : ℝ) - y j| < Ψ qp.1}.Infinite}

lemma inhomApproximableSetMultivariate_def (n m : ℕ) (y : Fin m → ℝ) (Ψ : (Fin n → ℤ) → ℝ) :
    inhomApproximableSetMultivariate n m y Ψ =
      {x | x ∈ unitCube (Fin n × Fin m) ∧
        {qp : (Fin n → ℤ) × (Fin m → ℤ) | qp.1 ≠ 0 ∧
          ∀ j : Fin m, |realLinearForm qp.1 x j - (qp.2 j : ℝ) - y j| < Ψ qp.1}.Infinite} := rfl

@[simp, grind =] lemma mem_inhomApproximableSetMultivariate {n m : ℕ} {y : Fin m → ℝ}
    {Ψ : (Fin n → ℤ) → ℝ} {x : Fin n × Fin m → ℝ} :
    x ∈ inhomApproximableSetMultivariate n m y Ψ ↔
      x ∈ unitCube (Fin n × Fin m) ∧
        {qp : (Fin n → ℤ) × (Fin m → ℤ) | qp.1 ≠ 0 ∧
          ∀ j : Fin m, |realLinearForm qp.1 x j - (qp.2 j : ℝ) - y j| < Ψ qp.1}.Infinite := Iff.rfl

/-- Every multivariate inhomogeneous approximable set lies inside `unitCube (Fin n × Fin m)`. -/
theorem inhomApproximableSetMultivariate_subset_unitCube (n m : ℕ) (y : Fin m → ℝ)
    (Ψ : (Fin n → ℤ) → ℝ) :
    inhomApproximableSetMultivariate n m y Ψ ⊆ unitCube (Fin n × Fin m) := fun _ hx ↦ hx.1

/-- Monotonicity of `DiophantineApproximation.inhomApproximableSetMultivariate` in `Ψ` on
nonzero vectors. -/
theorem inhomApproximableSetMultivariate_mono {n m : ℕ} (y : Fin m → ℝ)
    {Ψ₁ Ψ₂ : (Fin n → ℤ) → ℝ} (hΨ : ∀ q, q ≠ 0 → Ψ₁ q ≤ Ψ₂ q) :
    inhomApproximableSetMultivariate n m y Ψ₁ ⊆ inhomApproximableSetMultivariate n m y Ψ₂ := by
  intro x hx; rw [mem_inhomApproximableSetMultivariate] at hx ⊢
  refine ⟨hx.1, hx.2.mono ?_⟩
  rintro qp ⟨hq, hp⟩; exact ⟨hq, fun j ↦ (hp j).trans_le (hΨ qp.1 hq)⟩

/-- When `n = 0`, `DiophantineApproximation.inhomApproximableSetMultivariate 0 m y Ψ` is empty. -/
@[simp] theorem inhomApproximableSetMultivariate_zero_left (m : ℕ) (y : Fin m → ℝ)
    (Ψ : (Fin 0 → ℤ) → ℝ) : inhomApproximableSetMultivariate 0 m y Ψ = ∅ := by
  ext x; simp only [mem_inhomApproximableSetMultivariate, mem_empty_iff_false, iff_false, not_and]
  intro _ hinf
  have hempty : {qp : (Fin 0 → ℤ) × (Fin m → ℤ) | qp.1 ≠ 0 ∧
      ∀ j : Fin m, |realLinearForm qp.1 x j - (qp.2 j : ℝ) - y j| < Ψ qp.1} = ∅ := by
    ext qp; simp [Subsingleton.elim qp.1 0]
  exact hinf (hempty ▸ finite_empty)

private lemma finite_setOf_abs_realLinearForm_lt {n m : ℕ} (y : Fin m → ℝ) (q : Fin n → ℤ)
    (x : Fin n × Fin m → ℝ) (δ : ℝ) :
    {p : Fin m → ℤ | ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ}.Finite := by
  let F : Finset (Fin m → ℤ) := Fintype.piFinset fun j : Fin m ↦
    Finset.Icc ⌊realLinearForm q x j - y j - max δ 0⌋ ⌈realLinearForm q x j - y j + max δ 0⌉
  refine F.finite_toSet.subset fun p hp ↦ ?_
  simp only [Finset.mem_coe, F, Fintype.mem_piFinset, Finset.mem_Icc]; intro j
  have hlt := abs_lt.mp (hp j); have hmax : δ ≤ max δ 0 := le_max_left δ 0
  have hlo : (⌊realLinearForm q x j - y j - max δ 0⌋ : ℝ) < (p j : ℝ) :=
    (Int.floor_le _).trans_lt (by linarith)
  have hhi : (p j : ℝ) < (⌈realLinearForm q x j - y j + max δ 0⌉ : ℝ) :=
    (by linarith : (p j : ℝ) < realLinearForm q x j - y j + max δ 0).trans_le (Int.le_ceil _)
  exact ⟨(by exact_mod_cast hlo : _ < _).le, (by exact_mod_cast hhi : _ < _).le⟩

private lemma infinite_pairs_iff_infinite_q {n m : ℕ} (y : Fin m → ℝ) (Ψ : (Fin n → ℤ) → ℝ)
    (x : Fin n × Fin m → ℝ) :
    {qp : (Fin n → ℤ) × (Fin m → ℤ) | qp.1 ≠ 0 ∧
      ∀ j : Fin m, |realLinearForm qp.1 x j - (qp.2 j : ℝ) - y j| < Ψ qp.1}.Infinite ↔
    {q : Fin n → ℤ | q ≠ 0 ∧
      ∃ p : Fin m → ℤ, ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < Ψ q}.Infinite := by
  set S := {qp : (Fin n → ℤ) × (Fin m → ℤ) | qp.1 ≠ 0 ∧
    ∀ j : Fin m, |realLinearForm qp.1 x j - (qp.2 j : ℝ) - y j| < Ψ qp.1}
  set Q := {q : Fin n → ℤ | q ≠ 0 ∧
    ∃ p : Fin m → ℤ, ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < Ψ q}
  refine ⟨fun hS hQfin ↦ hS ((hQfin.biUnion fun q _ ↦
      (finite_setOf_abs_realLinearForm_lt y q x (Ψ q)).image (Prod.mk q)).subset
      fun ⟨q, p⟩ ⟨hq, hp⟩ ↦ mem_biUnion ⟨hq, p, hp⟩ ⟨p, hp, rfl⟩), fun hQ hSfin ↦ hQ ?_⟩
  have himg : Prod.fst '' S = Q := by
    ext q
    simp only [mem_image, mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right, S, Q]
    exact ⟨fun ⟨p, hq, hp⟩ ↦ ⟨hq, p, hp⟩, fun ⟨hq, p, hp⟩ ↦ ⟨p, hq, hp⟩⟩
  exact himg ▸ hSfin.image Prod.fst

/-- Identification of `DiophantineApproximation.inhomApproximableSetMultivariate` with the
shell-indexed `limsup` over `Int.shellFinset (Fin n)` of the target sets
`DiophantineApproximation.inhomLinearFormSet`. -/
theorem inhomApproximableSetMultivariate_eq_shellLimsup (n m : ℕ) (y : Fin m → ℝ)
    (Ψ : (Fin n → ℤ) → ℝ) :
    inhomApproximableSetMultivariate n m y Ψ =
      ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n))
        (fun q ↦ inhomLinearFormSet n m y q (Ψ q)) := by
  ext x; rw [mem_inhomApproximableSetMultivariate, infinite_pairs_iff_infinite_q,
    ProbabilityTheory.mem_shellLimsup]
  refine ⟨fun ⟨hx, hQinf⟩ K ↦ ?_, fun h ↦ ?_⟩
  · let B : Finset (Fin n → ℤ) := (Finset.range (K + 1)).biUnion (Int.shellFinset (Fin n))
    obtain ⟨q, ⟨_, p, hp⟩, hqnot⟩ := (hQinf.sdiff B.finite_toSet).nonempty
    have hgt : K + 1 ≤ Int.supNorm q := by
      by_contra hlt; exact hqnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨Int.supNorm q, Finset.mem_range.mpr (by omega), Int.mem_shellFinset.mpr rfl⟩))
    exact ⟨Int.supNorm q, hgt, q, Int.mem_shellFinset.mpr rfl, hx, p, hp⟩
  · obtain ⟨_, _, _, _, hx, _, _⟩ := h 0; refine ⟨hx, fun hfin ↦ ?_⟩
    let M : ℕ := hfin.toFinset.sup Int.supNorm
    obtain ⟨k, hk, q, hqsh, _, p, hp⟩ := h M
    have hsup : Int.supNorm q = k := Int.mem_shellFinset.mp hqsh
    have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hsup; omega
    have hle := Finset.le_sup (f := Int.supNorm) (hfin.mem_toFinset.mpr ⟨hq0, p, hp⟩)
    omega

/-- Every multivariate inhomogeneous approximable set is measurable. -/
theorem measurableSet_inhomApproximableSetMultivariate (n m : ℕ) (y : Fin m → ℝ)
    (Ψ : (Fin n → ℤ) → ℝ) : MeasurableSet (inhomApproximableSetMultivariate n m y Ψ) := by
  rw [inhomApproximableSetMultivariate_eq_shellLimsup]
  exact ProbabilityTheory.measurableSet_shellLimsup fun _ _ q _ ↦
    measurableSet_inhomLinearFormSet n m y q (Ψ q)

/-- The univariate inhomogeneous `ψ`-approximable set inside `[0, 1)^{n × m}`, obtained by
evaluating `ψ` at the supremum norm `Int.supNorm q`. -/
@[expose] def inhomApproximableSet (n m : ℕ) (y : Fin m → ℝ) (ψ : ℕ → ℝ) :
    Set (Fin n × Fin m → ℝ) :=
  inhomApproximableSetMultivariate n m y (fun q ↦ ψ (Int.supNorm q))

lemma inhomApproximableSet_def (n m : ℕ) (y : Fin m → ℝ) (ψ : ℕ → ℝ) :
    inhomApproximableSet n m y ψ =
      inhomApproximableSetMultivariate n m y (fun q ↦ ψ (Int.supNorm q)) := rfl

@[simp, grind =] lemma mem_inhomApproximableSet {n m : ℕ} {y : Fin m → ℝ} {ψ : ℕ → ℝ}
    {x : Fin n × Fin m → ℝ} :
    x ∈ inhomApproximableSet n m y ψ ↔
      x ∈ unitCube (Fin n × Fin m) ∧
        {qp : (Fin n → ℤ) × (Fin m → ℤ) | qp.1 ≠ 0 ∧
          ∀ j : Fin m,
            |realLinearForm qp.1 x j - (qp.2 j : ℝ) - y j| < ψ (Int.supNorm qp.1)}.Infinite :=
  Iff.rfl

/-- Every univariate inhomogeneous approximable set lies inside `unitCube (Fin n × Fin m)`. -/
theorem inhomApproximableSet_subset_unitCube (n m : ℕ) (y : Fin m → ℝ) (ψ : ℕ → ℝ) :
    inhomApproximableSet n m y ψ ⊆ unitCube (Fin n × Fin m) :=
  inhomApproximableSetMultivariate_subset_unitCube n m y _

/-- Monotonicity of `DiophantineApproximation.inhomApproximableSet` in `ψ` on positive integers. -/
theorem inhomApproximableSet_mono {n m : ℕ} (y : Fin m → ℝ) {ψ₁ ψ₂ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → ψ₁ q ≤ ψ₂ q) :
    inhomApproximableSet n m y ψ₁ ⊆ inhomApproximableSet n m y ψ₂ :=
  inhomApproximableSetMultivariate_mono y fun _ hq ↦ hψ _ (Int.supNorm_pos_of_ne_zero hq)

/-- Identification of `DiophantineApproximation.inhomApproximableSet` with
`ProbabilityTheory.shellLimsup`. -/
theorem inhomApproximableSet_eq_shellLimsup (n m : ℕ) (y : Fin m → ℝ) (ψ : ℕ → ℝ) :
    inhomApproximableSet n m y ψ =
      ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n))
        (fun q ↦ inhomLinearFormSet n m y q (ψ (Int.supNorm q))) :=
  inhomApproximableSetMultivariate_eq_shellLimsup n m y _

/-- Every univariate inhomogeneous approximable set is measurable. -/
theorem measurableSet_inhomApproximableSet (n m : ℕ) (y : Fin m → ℝ) (ψ : ℕ → ℝ) :
    MeasurableSet (inhomApproximableSet n m y ψ) :=
  measurableSet_inhomApproximableSetMultivariate n m y _

/-- When `n = 0`, `DiophantineApproximation.inhomApproximableSet 0 m y ψ` is empty. -/
@[simp] theorem inhomApproximableSet_zero_left (m : ℕ) (y : Fin m → ℝ) (ψ : ℕ → ℝ) :
    inhomApproximableSet 0 m y ψ = ∅ := inhomApproximableSetMultivariate_zero_left m y _

end TargetAndApproximableSets

/-! ### Section 2: Exact Volume, Pairwise Independence, and Convergent Khintchine–Groshev -/

section VolumeAndConvergentKG

private lemma volume_unitAddCircle_ball (c : UnitAddCircle) (δ : ℝ) :
    (volume : Measure UnitAddCircle) (Metric.ball c δ) = ENNReal.ofReal (min 1 (2 * δ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← measure_congr (AddCircle.closedBall_ae_eq_ball (T := (1 : ℝ)) (x := c) (ε := δ)),
    AddCircle.volume_closedBall]

private lemma volume_torusBall (m : ℕ) (y : Fin m → ℝ) (δ : ℝ) :
    (volume : Measure (UnitAddTorus (Fin m)))
        (Set.univ.pi fun j : Fin m ↦ Metric.ball (y j : UnitAddCircle) δ) =
      (ENNReal.ofReal (min 1 (2 * δ))) ^ m := by
  rw [MeasureTheory.volume_pi_pi]
  simp only [volume_unitAddCircle_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact volume of `DiophantineApproximation.inhomLinearFormSet n m y q δ` for `q ≠ 0` and all
`δ : ℝ`: `volume (inhomLinearFormSet n m y q δ) = (ENNReal.ofReal (min 1 (2 * δ))) ^ m`. -/
theorem volume_inhomLinearFormSet_eq_pow_min {n m : ℕ} (y : Fin m → ℝ) {q : Fin n → ℤ}
    (hq : q ≠ 0) (δ : ℝ) :
    volume (inhomLinearFormSet n m y q δ) = (ENNReal.ofReal (min 1 (2 * δ))) ^ m := by
  have hB := measurableSet_torusBall m y δ
  have hpre : MeasurableSet
      ((fun x : Fin n × Fin m → ℝ ↦ toUnitAddTorus (Fin m) (realLinearForm q x)) ⁻¹'
        Set.univ.pi fun j : Fin m ↦ Metric.ball (y j : UnitAddCircle) δ) :=
    hB.preimage ((measurable_toUnitAddTorus (Fin m)).comp (measurable_realLinearForm q))
  rw [inhomLinearFormSet_eq_preimage_torusBall, inter_comm, ← Measure.restrict_apply hpre,
    (measurePreserving_torusLinearForm_unitCube (m := m) hq).measure_preimage hB.nullMeasurableSet,
    volume_torusBall]

/-- Exact Lebesgue volume of `DiophantineApproximation.inhomLinearFormSet n m y q δ` for `q ≠
0`, `0 ≤ δ ≤ 1 / 2`. -/
theorem volume_inhomLinearFormSet {n m : ℕ} (y : Fin m → ℝ) {q : Fin n → ℤ} (hq : q ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    volume (inhomLinearFormSet n m y q δ) = ENNReal.ofReal ((2 * δ) ^ m) := by
  rw [volume_inhomLinearFormSet_eq_pow_min y hq δ, min_eq_right (by linarith),
    ENNReal.ofReal_pow (by positivity)]

/-- Real-valued volume of `DiophantineApproximation.inhomLinearFormSet n m y q δ` for `q ≠ 0`,
`0 ≤ δ ≤ 1 / 2`. -/
theorem volume_real_inhomLinearFormSet {n m : ℕ} (y : Fin m → ℝ) {q : Fin n → ℤ} (hq : q ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    volume.real (inhomLinearFormSet n m y q δ) = (2 * δ) ^ m := by
  rw [Measure.real, volume_inhomLinearFormSet y hq hδ0 hδ, ENNReal.toReal_ofReal (by positivity)]

/-- Universal Lebesgue volume upper bound `volume (inhomLinearFormSet n m y q δ) ≤ (2 * δ) ^ m`
for every `q ≠ 0` and `0 ≤ δ`. -/
theorem volume_inhomLinearFormSet_le {n m : ℕ} (y : Fin m → ℝ) {q : Fin n → ℤ} (hq : q ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    volume (inhomLinearFormSet n m y q δ) ≤ ENNReal.ofReal ((2 * δ) ^ m) := by
  rw [volume_inhomLinearFormSet_eq_pow_min y hq δ, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (min_le_right 1 (2 * δ))) m

/-- Real-valued volume upper bound `volume.real (inhomLinearFormSet n m y q δ) ≤ (2 * δ) ^ m`
for every `q ≠ 0` and `0 ≤ δ`. -/
theorem volume_real_inhomLinearFormSet_le {n m : ℕ} (y : Fin m → ℝ) {q : Fin n → ℤ} (hq : q ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) : volume.real (inhomLinearFormSet n m y q δ) ≤ (2 * δ) ^ m := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_inhomLinearFormSet_le y hq hδ0)

private lemma ne_zero_of_not_areParallel {ι : Type*} {q r : ι → ℤ}
    (hqr : ¬ Int.AreParallel q r) : q ≠ 0 ∧ r ≠ 0 :=
  ⟨fun h0 ↦ hqr (Int.areParallel_iff.mpr ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩),
   fun h0 ↦ hqr (Int.areParallel_iff.mpr ⟨0, 1, Or.inr one_ne_zero, by simp [h0]⟩)⟩

/-- **Pairwise independence of inhomogeneous linear-form target sets** (Sprindžuk Chap. 1 Lemma 9):
for non-parallel integer vectors `q, r : Fin n → ℤ` and arbitrary targets `y₁, y₂` and radii
`δ₁, δ₂`, the target sets `inhomLinearFormSet n m y₁ q δ₁` and `inhomLinearFormSet n m y₂ r δ₂`
have multiplicative Lebesgue volume. -/
theorem volume_inhomLinearFormSet_inter_of_not_areParallel {n m : ℕ}
    (y₁ y₂ : Fin m → ℝ) {q r : Fin n → ℤ} (hqr : ¬ Int.AreParallel q r) (δ₁ δ₂ : ℝ) :
    volume (inhomLinearFormSet n m y₁ q δ₁ ∩ inhomLinearFormSet n m y₂ r δ₂) =
      volume (inhomLinearFormSet n m y₁ q δ₁) * volume (inhomLinearFormSet n m y₂ r δ₂) := by
  have hB := (measurableSet_torusBall m y₁ δ₁).prod (measurableSet_torusBall m y₂ δ₂)
  let f : (Fin n × Fin m → ℝ) → UnitAddTorus (Fin m) × UnitAddTorus (Fin m) := fun x ↦
    (toUnitAddTorus (Fin m) (realLinearForm q x), toUnitAddTorus (Fin m) (realLinearForm r x))
  have hf : Measurable f :=
    ((measurable_toUnitAddTorus (Fin m)).comp (measurable_realLinearForm q)).prodMk
      ((measurable_toUnitAddTorus (Fin m)).comp (measurable_realLinearForm r))
  have hinter : inhomLinearFormSet n m y₁ q δ₁ ∩ inhomLinearFormSet n m y₂ r δ₂ =
      f ⁻¹' ((Set.univ.pi fun j ↦ Metric.ball (y₁ j : UnitAddCircle) δ₁) ×ˢ
        (Set.univ.pi fun j ↦ Metric.ball (y₂ j : UnitAddCircle) δ₂)) ∩
      unitCube (Fin n × Fin m) := by
    rw [inhomLinearFormSet_eq_preimage_torusBall, inhomLinearFormSet_eq_preimage_torusBall]
    ext x; simp only [mem_inter_iff, mem_preimage, mem_prod, f]; tauto
  rw [hinter, ← Measure.restrict_apply (hB.preimage hf),
    (measurePreserving_prod_torusLinearForm_unitCube (m := m) hqr).measure_preimage
      hB.nullMeasurableSet, Measure.prod_prod, volume_torusBall, volume_torusBall,
    volume_inhomLinearFormSet_eq_pow_min y₁ (ne_zero_of_not_areParallel hqr).1 δ₁,
    volume_inhomLinearFormSet_eq_pow_min y₂ (ne_zero_of_not_areParallel hqr).2 δ₂]

/-- Real-valued pairwise independence of `DiophantineApproximation.inhomLinearFormSet` for
non-parallel `q, r`. -/
theorem volume_real_inhomLinearFormSet_inter_of_not_areParallel {n m : ℕ}
    (y₁ y₂ : Fin m → ℝ) {q r : Fin n → ℤ} (hqr : ¬ Int.AreParallel q r) (δ₁ δ₂ : ℝ) :
    volume.real (inhomLinearFormSet n m y₁ q δ₁ ∩ inhomLinearFormSet n m y₂ r δ₂) =
      volume.real (inhomLinearFormSet n m y₁ q δ₁) *
        volume.real (inhomLinearFormSet n m y₂ r δ₂) := by
  simp only [Measure.real, volume_inhomLinearFormSet_inter_of_not_areParallel y₁ y₂ hqr δ₁ δ₂,
    ENNReal.toReal_mul]

private noncomputable def shellSigmaEquiv (n : ℕ) :
    (Σ k : ℕ, {q // q ∈ Int.shellFinset (Fin n) (k + 1)}) ≃ {q : Fin n → ℤ // q ≠ 0} where
  toFun := fun ⟨_, q, hq⟩ ↦
    ⟨q, fun h0 ↦ by rw [Int.mem_shellFinset, h0, Int.supNorm_zero] at hq; omega⟩
  invFun := fun ⟨q, hq⟩ ↦
    ⟨Int.supNorm q - 1, q,
      Int.mem_shellFinset.mpr (Nat.sub_add_cancel (Int.supNorm_pos_of_ne_zero hq)).symm⟩
  left_inv := fun ⟨k, q, hq⟩ ↦ by
    have hk : k = Int.supNorm q - 1 := by have := Int.mem_shellFinset.mp hq; omega
    subst hk; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma tsum_shell_eq_tsum_nonzero (n : ℕ) (g : (Fin n → ℤ) → ℝ≥0∞) :
    (∑' k : ℕ, ∑ q ∈ Int.shellFinset (Fin n) (k + 1), g q) =
      ∑' q : {q : Fin n → ℤ // q ≠ 0}, g q.val := by
  have hfin (k : ℕ) : ∑ q ∈ Int.shellFinset (Fin n) (k + 1), g q =
      ∑' q : {q // q ∈ Int.shellFinset (Fin n) (k + 1)}, g q.val := by
    rw [tsum_fintype]; exact (Finset.sum_coe_sort _ _).symm
  simp_rw [hfin]
  rw [← tsum_sigma' (f := fun p : (Σ k : ℕ, ↥(Int.shellFinset (Fin n) (k + 1))) ↦ g p.2.val)]
  exact (shellSigmaEquiv n).tsum_eq (fun q : {q : Fin n → ℤ // q ≠ 0} ↦ g q.val)

/-- **Convergent multivariate inhomogeneous Khintchine–Groshev theorem**: if `Ψ q ≥ 0` for `q ≠ 0`
and `∑_{q ≠ 0} (Ψ q) ^ m < ∞`, then `DiophantineApproximation.inhomApproximableSetMultivariate` has
Lebesgue volume `0`. -/
theorem volume_inhomApproximableSetMultivariate_eq_zero_of_summable {n m : ℕ} (y : Fin m → ℝ)
    {Ψ : (Fin n → ℤ) → ℝ} (hΨ_nonneg : ∀ q, q ≠ 0 → 0 ≤ Ψ q)
    (hΨ_sum : Summable fun q : {q : Fin n → ℤ // q ≠ 0} ↦ (Ψ q.val) ^ m) :
    volume (inhomApproximableSetMultivariate n m y Ψ) = 0 := by
  rw [inhomApproximableSetMultivariate_eq_shellLimsup, ProbabilityTheory.shellLimsup_eq_limsup]
  refine MeasureTheory.measure_limsup_atTop_eq_zero ?_
  have hstep (k : ℕ) :
      volume (⋃ q ∈ Int.shellFinset (Fin n) (k + 1), inhomLinearFormSet n m y q (Ψ q)) ≤
        ∑ q ∈ Int.shellFinset (Fin n) (k + 1), ENNReal.ofReal ((2 * Ψ q) ^ m) :=
    (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun q hq ↦ by
      have hq0 : q ≠ 0 := fun h0 ↦ by rw [Int.mem_shellFinset, h0, Int.supNorm_zero] at hq; omega
      exact volume_inhomLinearFormSet_le y hq0 (hΨ_nonneg q hq0)
  have hsum2 : Summable fun q : {q : Fin n → ℤ // q ≠ 0} ↦ (2 * Ψ q.val) ^ m := by
    simpa only [mul_pow] using hΨ_sum.mul_left ((2 : ℝ) ^ m)
  refine ne_top_of_le_ne_top ?_ ((tsum_le_tsum hstep).trans_eq (tsum_shell_eq_tsum_nonzero n _))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ by positivity [hΨ_nonneg q.val q.property]) hsum2]
  exact ENNReal.ofReal_ne_top

/-- **Convergent inhomogeneous Khintchine–Groshev theorem**: if `ψ q ≥ 0` for `q ≥ 1` and
`∑_{q ≥ 1} q^{n - 1} ψ(q)^m < ∞`, then `DiophantineApproximation.inhomApproximableSet n m y ψ` has
Lebesgue volume `0`. -/
theorem volume_inhomApproximableSet_eq_zero_of_summable {n m : ℕ} (y : Fin m → ℝ) {ψ : ℕ → ℝ}
    (hψ_nonneg : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hψ_sum : Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    volume (inhomApproximableSet n m y ψ) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine volume_inhomApproximableSetMultivariate_eq_zero_of_summable y
      (fun q hq ↦ hψ_nonneg _ (Int.supNorm_pos_of_ne_zero hq)) ?_
    let C : ℝ := (2 * n * 3 ^ (n - 1) : ℝ)
    have hstep (k : ℕ) :
        ∑ q ∈ Int.shellFinset (Fin n) (k + 1), ENNReal.ofReal ((ψ (Int.supNorm q)) ^ m) ≤
          ENNReal.ofReal (C * (((k + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (k + 1)) ^ m)) := by
      have hψk : 0 ≤ ψ (k + 1) := hψ_nonneg (k + 1) (Nat.succ_pos k)
      have hcard : ((Int.shellFinset (Fin n) (k + 1)).card : ℝ) ≤
          C * ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by
        dsimp [C]; exact_mod_cast Int.card_shellFinset_le hn (Nat.succ_pos k)
      rw [Finset.sum_congr rfl fun q hq ↦ by rw [Int.mem_shellFinset.mp hq],
        Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (pow_nonneg hψk m)).trans_eq
        (mul_assoc _ _ _))
    have hne_top :
        (∑' q : {q : Fin n → ℤ // q ≠ 0}, ENNReal.ofReal ((ψ (Int.supNorm q.val)) ^ m)) ≠ ⊤ := by
      rw [← tsum_shell_eq_tsum_nonzero n (fun q ↦ ENNReal.ofReal ((ψ (Int.supNorm q)) ^ m))]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hstep)
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (pow_nonneg (hψ_nonneg (k + 1) (Nat.succ_pos k)) m)))
        (hψ_sum.mul_left C)]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal hne_top).congr fun q ↦
      ENNReal.toReal_ofReal (pow_nonneg (hψ_nonneg _ (Int.supNorm_pos_of_ne_zero q.property)) m)

end VolumeAndConvergentKG

/-! ### Section 3: Cassels–Beresnevich–Velani Dilation Invariance -/

section DilationInvariance

/-- The resonant family of affine hyperplanes in `ℝ^{n × m}` associated with `(y, q)`: matrices `x`
for which `realLinearForm q x j - p j - y j = 0` holds for some `p : Fin m → ℤ` and all `j`. -/
@[expose] def resonantHyperplane (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ) :
    Set (Fin n × Fin m → ℝ) :=
  {x | ∃ p : Fin m → ℤ, ∀ j : Fin m, realLinearForm q x j - (p j : ℝ) - y j = 0}

lemma resonantHyperplane_def (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ) :
    resonantHyperplane n m y q =
      {x | ∃ p : Fin m → ℤ, ∀ j : Fin m, realLinearForm q x j - (p j : ℝ) - y j = 0} := rfl

@[simp, grind =] lemma mem_resonantHyperplane {n m : ℕ} {y : Fin m → ℝ} {q : Fin n → ℤ}
    {x : Fin n × Fin m → ℝ} :
    x ∈ resonantHyperplane n m y q ↔
      ∃ p : Fin m → ℤ, ∀ j : Fin m, realLinearForm q x j - (p j : ℝ) - y j = 0 := Iff.rfl

/-- The $\ell^1$-norm `∑ i, (q i).natAbs` of a finitely indexed integer vector `q : ι → ℤ`. -/
@[expose] def l1Norm {ι : Type*} [Fintype ι] (q : ι → ℤ) : ℕ := ∑ i : ι, (q i).natAbs

lemma l1Norm_def {ι : Type*} [Fintype ι] (q : ι → ℤ) : l1Norm q = ∑ i : ι, (q i).natAbs := rfl

@[simp, grind =] lemma l1Norm_zero {ι : Type*} [Fintype ι] : l1Norm (0 : ι → ℤ) = 0 := by
  simp [l1Norm_def]

/-- The $\ell^1$-norm of a finitely indexed integer vector vanishes iff the vector is zero. -/
@[simp] theorem l1Norm_eq_zero_iff {ι : Type*} [Fintype ι] {q : ι → ℤ} :
    l1Norm q = 0 ↔ q = 0 := by simp [l1Norm_def, funext_iff]

/-- Every nonzero integer vector has strictly positive $\ell^1$-norm. -/
theorem l1Norm_pos_of_ne_zero {ι : Type*} [Fintype ι] {q : ι → ℤ} (hq : q ≠ 0) : 0 < l1Norm q :=
  Nat.pos_iff_ne_zero.mpr (mt l1Norm_eq_zero_iff.mp hq)

/-- Comparison `Int.supNorm q ≤ DiophantineApproximation.l1Norm q` for every finitely indexed
integer vector. -/
theorem supNorm_le_l1Norm {ι : Type*} [Fintype ι] (q : ι → ℤ) : Int.supNorm q ≤ l1Norm q := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim q 0]; simp
  · obtain ⟨i, hi⟩ := Int.exists_natAbs_eq_supNorm q
    rw [← hi, l1Norm_def]
    exact Finset.single_le_sum (f := fun j ↦ (q j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)

/-- Comparison `DiophantineApproximation.l1Norm q ≤ Fintype.card ι * Int.supNorm q`. -/
theorem l1Norm_le_card_mul_supNorm {ι : Type*} [Fintype ι] (q : ι → ℤ) :
    l1Norm q ≤ Fintype.card ι * Int.supNorm q := by
  rw [l1Norm_def]
  exact (Finset.sum_le_sum fun i _ ↦ Int.natAbs_le_supNorm q i).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])

private lemma sum_mul_sign_eq_l1Norm {n : ℕ} (q : Fin n → ℤ) :
    (∑ i : Fin n, (q i : ℝ) * ((q i).sign : ℝ)) = (l1Norm q : ℝ) := by
  rw [l1Norm_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : q i * (q i).sign = ((q i).natAbs : ℤ) := by
    rcases lt_trichotomy (q i) 0 with hlt | h0 | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, mul_neg_one, Int.ofNat_natAbs_of_nonpos hlt.le]
    · simp [h0]
    · rw [Int.sign_eq_one_of_pos hgt, mul_one, Int.natAbs_of_nonneg hgt.le]
  rw [← Int.cast_mul, h, Int.cast_natCast]

private lemma sum_abs_eq_l1Norm {n : ℕ} (q : Fin n → ℤ) :
    (∑ i : Fin n, |(q i : ℝ)|) = (l1Norm q : ℝ) := by
  rw [l1Norm_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma abs_int_sign_cast_real_le_one (a : ℤ) : |(a.sign : ℝ)| ≤ 1 := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
  · simp
  · rw [Int.sign_eq_one_of_pos hgt]; norm_num

/-- **Exact thickening identity**: for `0 < m`, `q ≠ 0`, and any `δ : ℝ`, the inhomogeneous
linear-form neighborhood `{x | ∃ p, ∀ j, |realLinearForm q x j - p j - y j| < δ}` in the
$\ell^\infty$-metric space `Fin n × Fin m → ℝ` equals the open `(δ / l1Norm q)`-thickening of
`DiophantineApproximation.resonantHyperplane n m y q`. -/
theorem setOf_exists_abs_realLinearForm_lt_eq_thickening {n m : ℕ} (hm : 0 < m)
    (y : Fin m → ℝ) {q : Fin n → ℤ} (hq : q ≠ 0) (δ : ℝ) :
    {x : Fin n × Fin m → ℝ |
        ∃ p : Fin m → ℤ, ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < δ} =
      Metric.thickening (δ / (l1Norm q : ℝ)) (resonantHyperplane n m y q) := by
  have hL_pos : (0 : ℝ) < (l1Norm q : ℝ) := Nat.cast_pos.mpr (l1Norm_pos_of_ne_zero hq)
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [Metric.thickening_of_nonpos (div_nonpos_of_nonpos_of_nonneg hδ hL_pos.le)]
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    exact fun p hp ↦ (abs_nonneg _).not_gt ((hp ⟨0, hm⟩).trans_le hδ)
  · have hrad_pos : 0 < δ / (l1Norm q : ℝ) := div_pos hδ hL_pos
    ext x; rw [Metric.mem_thickening_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨x', ⟨p, hp⟩, hdist⟩ ↦ ?_⟩
    · let x' : Fin n × Fin m → ℝ := fun ij ↦
        x ij - ((q ij.1).sign : ℝ) / (l1Norm q : ℝ) *
          (realLinearForm q x ij.2 - (p ij.2 : ℝ) - y ij.2)
      refine ⟨x', ⟨p, fun j ↦ ?_⟩, (dist_pi_lt_iff hrad_pos).mpr fun ⟨i, j⟩ ↦ ?_⟩
      · set d : ℝ := realLinearForm q x j - (p j : ℝ) - y j
        have hlin : realLinearForm q x' j = realLinearForm q x j - d := by
          rw [realLinearForm_apply, realLinearForm_apply]
          have h1 : ∑ i : Fin n, (q i : ℝ) * x' (i, j) = (∑ i : Fin n, (q i : ℝ) * x (i, j)) -
              ((∑ i : Fin n, (q i : ℝ) * ((q i).sign : ℝ)) / (l1Norm q : ℝ)) * d := by
            rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [x', d]; ring
          rw [h1, sum_mul_sign_eq_l1Norm, div_self hL_pos.ne', one_mul]
        linarith
      · rw [Real.dist_eq, show x (i, j) - x' (i, j) = ((q i).sign : ℝ) / (l1Norm q : ℝ) *
            (realLinearForm q x j - (p j : ℝ) - y j) by dsimp [x']; ring,
          abs_mul, abs_div, abs_of_pos hL_pos]
        calc |((q i).sign : ℝ)| / (l1Norm q : ℝ) * |realLinearForm q x j - (p j : ℝ) - y j|
            ≤ 1 / (l1Norm q : ℝ) * |realLinearForm q x j - (p j : ℝ) - y j| := by
              gcongr; exact abs_int_sign_cast_real_le_one (q i)
          _ < 1 / (l1Norm q : ℝ) * δ := by gcongr; exact hp j
          _ = δ / (l1Norm q : ℝ) := by ring
    · rw [dist_pi_lt_iff hrad_pos] at hdist
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, q i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hq (funext hall)
      refine ⟨p, fun j ↦ ?_⟩
      have hdiff : realLinearForm q x j - (p j : ℝ) - y j =
          ∑ i : Fin n, (q i : ℝ) * (x (i, j) - x' (i, j)) := by
        rw [show realLinearForm q x j - (p j : ℝ) - y j =
            realLinearForm q x j - realLinearForm q x' j by linarith [hp j],
          realLinearForm_apply, realLinearForm_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdiff]
      calc |∑ i : Fin n, (q i : ℝ) * (x (i, j) - x' (i, j))|
          ≤ ∑ i : Fin n, |(q i : ℝ)| * |x (i, j) - x' (i, j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ < ∑ i : Fin n, |(q i : ℝ)| * (δ / (l1Norm q : ℝ)) :=
            Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
              (le_of_lt (by simpa [Real.dist_eq] using hdist (i, j))) (abs_nonneg _))
              ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left
                (by simpa [Real.dist_eq] using hdist (i₀, j))
                (abs_pos.mpr (Int.cast_ne_zero.mpr hi₀))⟩
        _ = δ := by rw [← Finset.sum_mul, sum_abs_eq_l1Norm, mul_div_cancel₀ _ hL_pos.ne']

/-- Unit-cube specialization of
`DiophantineApproximation.setOf_exists_abs_realLinearForm_lt_eq_thickening`. -/
theorem inhomLinearFormSet_eq_unitCube_inter_thickening {n m : ℕ} (hm : 0 < m)
    (y : Fin m → ℝ) {q : Fin n → ℤ} (hq : q ≠ 0) (δ : ℝ) :
    inhomLinearFormSet n m y q δ =
      unitCube (Fin n × Fin m) ∩
        Metric.thickening (δ / (l1Norm q : ℝ)) (resonantHyperplane n m y q) := by
  rw [← setOf_exists_abs_realLinearForm_lt_eq_thickening hm y hq δ]
  ext x; simp [mem_inhomLinearFormSet]

private lemma infinite_nonzero_int_pi {n : ℕ} (hn : 0 < n) :
    Infinite {q : Fin n → ℤ // q ≠ 0} :=
  Infinite.of_injective
    (fun k : ℕ ↦ ⟨fun _ ↦ ((k + 1 : ℕ) : ℤ), fun h0 ↦ by
      have := congrFun h0 ⟨0, hn⟩; simp only [Pi.zero_apply] at this; omega⟩)
    fun _ _ heq ↦ by
      have := congrFun (congrArg Subtype.val heq) ⟨0, hn⟩
      simp only [Nat.cast_add, Nat.cast_one] at this; omega

private lemma inhomApproximableSetMultivariate_eq_unitCube_inter_blimsup {n m : ℕ} (hm : 0 < m)
    (y : Fin m → ℝ) (Ψ : (Fin n → ℤ) → ℝ) (e : ℕ ≃ {q : Fin n → ℤ // q ≠ 0}) :
    inhomApproximableSetMultivariate n m y Ψ =
      unitCube (Fin n × Fin m) ∩
        (blimsup (fun k : ℕ ↦
            Metric.thickening (Ψ (e k).val / (l1Norm (e k).val : ℝ))
              (resonantHyperplane n m y (e k).val)) atTop (fun _ ↦ True) :
          Set (Fin n × Fin m → ℝ)) := by
  ext x
  rw [mem_inhomApproximableSetMultivariate, infinite_pairs_iff_infinite_q, mem_inter_iff,
    Filter.blimsup_true, Filter.mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]
  refine and_congr_right fun _ ↦ ?_
  have himg : (Subtype.val ∘ e) ''
      {k : ℕ | x ∈ Metric.thickening (Ψ (e k).val / (l1Norm (e k).val : ℝ))
        (resonantHyperplane n m y (e k).val)} =
      {q : Fin n → ℤ | q ≠ 0 ∧
        ∃ p : Fin m → ℤ, ∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - y j| < Ψ q} := by
    ext q; simp only [mem_image, comp_apply, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [← setOf_exists_abs_realLinearForm_lt_eq_thickening hm y (e k).property (Ψ
          (e k).val)] at hk
      exact ⟨(e k).property, hk⟩
    · rintro ⟨hq, hp⟩
      refine ⟨e.symm ⟨q, hq⟩, ?_, by simp⟩
      rwa [Equiv.apply_symm_apply,
        ← setOf_exists_abs_realLinearForm_lt_eq_thickening hm y hq (Ψ q)]
  rw [← himg, Set.infinite_image_iff (Subtype.val_injective.comp e.injective).injOn]

/-- **Cassels–Beresnevich–Velani dilation invariance**: for `0 < m`,
nonnegative `Ψ : (Fin n → ℤ) → ℝ` with `Ψ q / supNorm q → 0` as `supNorm q → ∞`, and any `c > 0`,
scaling `Ψ` by `c` leaves `DiophantineApproximation.inhomApproximableSetMultivariate n m y Ψ`
unchanged almost everywhere with respect to Lebesgue measure. -/
theorem inhomApproximableSetMultivariate_mul_ae_eq {n m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {Ψ : (Fin n → ℤ) → ℝ} (hΨ_nonneg : ∀ q, q ≠ 0 → 0 ≤ Ψ q)
    (hΨ_tendsto : ∀ ε > 0, ∃ Q : ℕ, ∀ q : Fin n → ℤ,
      Q ≤ Int.supNorm q → Ψ q / (Int.supNorm q : ℝ) < ε)
    {c : ℝ} (hc : 0 < c) :
    inhomApproximableSetMultivariate n m y (fun q ↦ c * Ψ q) =ᵐ[volume]
      inhomApproximableSetMultivariate n m y Ψ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Infinite {q : Fin n → ℤ // q ≠ 0} := infinite_nonzero_int_pi hn
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {q : Fin n → ℤ // q ≠ 0})
    let s : ℕ → Set (Fin n × Fin m → ℝ) := fun k ↦ resonantHyperplane n m y (e k).val
    let r : ℕ → ℝ := fun k ↦ Ψ (e k).val / (l1Norm (e k).val : ℝ)
    have hr : Tendsto r atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨Q, hQ⟩ := hΨ_tendsto ε hε
      let B : Finset (Fin n → ℤ) := (Finset.range Q).biUnion (Int.shellFinset (Fin n))
      have hF : ((Subtype.val ∘ e) ⁻¹' (B : Set (Fin n → ℤ))).Finite :=
        B.finite_toSet.preimage (Subtype.val_injective.comp e.injective).injOn
      refine ⟨hF.toFinset.sup id + 1, fun k hk ↦ ?_⟩
      have hge : Q ≤ Int.supNorm (e k).val := by
        by_contra hlt
        have hle : k ≤ hF.toFinset.sup id := Finset.le_sup (f := id)
          (hF.mem_toFinset.mpr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨Int.supNorm (e k).val, Finset.mem_range.mpr (by omega), Int.mem_shellFinset.mpr rfl⟩)))
        omega
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (hΨ_nonneg _ (e k).property) (Nat.cast_nonneg _))]
      exact (div_le_div_of_nonneg_left (hΨ_nonneg _ (e k).property)
        (Nat.cast_pos.mpr (Int.supNorm_pos_of_ne_zero (e k).property))
        (by exact_mod_cast supNorm_le_l1Norm (e k).val)).trans_lt (hQ (e k).val hge)
    have hmul := blimsup_thickening_mul_ae_eq (μ := (volume : Measure (Fin n × Fin m → ℝ)))
      (fun _ ↦ True) s hc r hr
    rw [show (fun k : ℕ ↦ Metric.thickening (c * r k) (s k)) =
      fun k : ℕ ↦ Metric.thickening (c * Ψ (e k).val / (l1Norm (e k).val : ℝ))
        (resonantHyperplane n m y
            (e k).val) from funext fun k ↦ by dsimp [r, s]; rw [mul_div_assoc]]
      at hmul
    rw [inhomApproximableSetMultivariate_eq_unitCube_inter_blimsup hm y (fun q ↦ c * Ψ q) e,
      inhomApproximableSetMultivariate_eq_unitCube_inter_blimsup hm y Ψ e]
    exact ae_eq_set_inter .rfl hmul

/-- Countable positive-integer dilation union of
`DiophantineApproximation.inhomApproximableSetMultivariate` is almost everywhere equal to the
undilated set under `Ψ q / supNorm q → 0`. -/
theorem iUnion_natCast_mul_inhomApproximableSetMultivariate_ae_eq {n m : ℕ} (hm : 0 < m)
    (y : Fin m → ℝ) {Ψ : (Fin n → ℤ) → ℝ} (hΨ_nonneg : ∀ q, q ≠ 0 → 0 ≤ Ψ q)
    (hΨ_tendsto : ∀ ε > 0, ∃ Q : ℕ, ∀ q : Fin n → ℤ,
      Q ≤ Int.supNorm q → Ψ q / (Int.supNorm q : ℝ) < ε) :
    (⋃ k : ℕ, inhomApproximableSetMultivariate n m y (fun q ↦ ((k + 1 : ℕ) : ℝ) * Ψ q))
      =ᵐ[volume] inhomApproximableSetMultivariate n m y Ψ := by
  let A : ℕ → Set (Fin n × Fin m → ℝ) := fun k ↦
    inhomApproximableSetMultivariate n m y (fun q ↦ ((k + 1 : ℕ) : ℝ) * Ψ q)
  have hsub : inhomApproximableSetMultivariate n m y Ψ ⊆ ⋃ k : ℕ, A k :=
    (show inhomApproximableSetMultivariate n m y Ψ = A 0 by simp [A]).symm ▸ subset_iUnion A 0
  rw [ae_eq_set]
  refine ⟨?_, measure_mono_null (sdiff_eq_empty.mpr hsub).subset measure_empty⟩
  rw [iUnion_sdiff, measure_iUnion_null_iff]
  exact fun k ↦ (ae_eq_set.mp (inhomApproximableSetMultivariate_mul_ae_eq hm y hΨ_nonneg hΨ_tendsto
    (Nat.cast_pos.mpr k.succ_pos))).1

/-- Measure invariance of `DiophantineApproximation.inhomApproximableSetMultivariate` under
countable positive integer dilations when `Ψ q / supNorm q → 0`. -/
theorem volume_iUnion_natCast_mul_inhomApproximableSetMultivariate_eq {n m : ℕ} (hm : 0 < m)
    (y : Fin m → ℝ) {Ψ : (Fin n → ℤ) → ℝ} (hΨ_nonneg : ∀ q, q ≠ 0 → 0 ≤ Ψ q)
    (hΨ_tendsto : ∀ ε > 0, ∃ Q : ℕ, ∀ q : Fin n → ℤ,
      Q ≤ Int.supNorm q → Ψ q / (Int.supNorm q : ℝ) < ε) :
    volume (⋃ k : ℕ, inhomApproximableSetMultivariate n m y (fun q ↦ ((k + 1 : ℕ) : ℝ) * Ψ q)) =
      volume (inhomApproximableSetMultivariate n m y Ψ) :=
  measure_congr
    (iUnion_natCast_mul_inhomApproximableSetMultivariate_ae_eq hm y hΨ_nonneg hΨ_tendsto)

/-- Univariate specialization of Cassels–Beresnevich–Velani dilation invariance. -/
theorem inhomApproximableSet_mul_ae_eq {n m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) {ψ : ℕ → ℝ}
    (hψ_nonneg : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hψ_tendsto : Tendsto (fun q : ℕ ↦ ψ q / (q : ℝ)) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    inhomApproximableSet n m y (fun q ↦ c * ψ q) =ᵐ[volume] inhomApproximableSet n m y ψ := by
  refine inhomApproximableSetMultivariate_mul_ae_eq hm y
    (fun q hq ↦ hψ_nonneg _ (Int.supNorm_pos_of_ne_zero hq)) (fun ε hε ↦ ?_) hc
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hψ_tendsto ε hε
  refine ⟨max Q 1, fun q hq ↦ ?_⟩
  have hdist := hQ (Int.supNorm q) ((le_max_left Q 1).trans hq)
  rwa [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (hψ_nonneg _ ((le_max_right Q 1).trans hq)) (Nat.cast_nonneg _))]
    at hdist

end DilationInvariance

/-! ### Section 4: Open Conjecture, Truncation Reductions, and Basic Examples -/

section ConjectureAndWitnesses

/-- The inhomogeneous Khintchine–Groshev zero–one law at parameters `(n, m, y)`: for every
nonnegative `ψ : ℕ → ℝ`, `DiophantineApproximation.inhomApproximableSet n m y ψ` has volume `0` when
`∑_{q ≥ 1} q^{n - 1} ψ(q)^m` converges and volume `1` when it diverges. -/
@[expose] def InhomogeneousKhintchineGroshevAt (n m : ℕ) (y : Fin m → ℝ) : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ q, 1 ≤ q → 0 ≤ ψ q) →
    (Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) →
      volume (inhomApproximableSet n m y ψ) = 0) ∧
    (¬ Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) →
      volume (inhomApproximableSet n m y ψ) = 1)

lemma inhomogeneousKhintchineGroshevAt_def (n m : ℕ) (y : Fin m → ℝ) :
    InhomogeneousKhintchineGroshevAt n m y =
      (∀ ψ : ℕ → ℝ, (∀ q, 1 ≤ q → 0 ≤ ψ q) →
        (Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) →
          volume (inhomApproximableSet n m y ψ) = 0) ∧
        (¬ Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) →
          volume (inhomApproximableSet n m y ψ) = 1)) := rfl

lemma inhomogeneousKhintchineGroshevAt_iff {n m : ℕ} {y : Fin m → ℝ} :
    InhomogeneousKhintchineGroshevAt n m y ↔
      ∀ ψ : ℕ → ℝ, (∀ q, 1 ≤ q → 0 ≤ ψ q) →
        (Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) →
          volume (inhomApproximableSet n m y ψ) = 0) ∧
        (¬ Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) →
          volume (inhomApproximableSet n m y ψ) = 1) := Iff.rfl

/-- **Allen–Ramírez inhomogeneous Khintchine–Groshev conjecture**: the non-monotonic inhomogeneous
Khintchine–Groshev dichotomy holds for every inhomogeneous shift `y` in the two remaining critical
dimensions `(n, m) = (2, 1)` and `(n, m) = (1, 2)`. -/
@[expose] def AllenRamirezInhomogeneousKGConjecture : Prop :=
  (∀ y : Fin 1 → ℝ, InhomogeneousKhintchineGroshevAt 2 1 y) ∧
    (∀ y : Fin 2 → ℝ, InhomogeneousKhintchineGroshevAt 1 2 y)

lemma allenRamirezInhomogeneousKGConjecture_def :
    AllenRamirezInhomogeneousKGConjecture =
      ((∀ y : Fin 1 → ℝ, InhomogeneousKhintchineGroshevAt 2 1 y) ∧
        (∀ y : Fin 2 → ℝ, InhomogeneousKhintchineGroshevAt 1 2 y)) := rfl

lemma allenRamirezInhomogeneousKGConjecture_iff :
    AllenRamirezInhomogeneousKGConjecture ↔
      (∀ y : Fin 1 → ℝ, InhomogeneousKhintchineGroshevAt 2 1 y) ∧
        (∀ y : Fin 2 → ℝ, InhomogeneousKhintchineGroshevAt 1 2 y) := Iff.rfl

/-- Reduction of `DiophantineApproximation.InhomogeneousKhintchineGroshevAt` to the divergent
branch, using the convergent inhomogeneous Khintchine–Groshev theorem. -/
theorem inhomogeneousKhintchineGroshevAt_iff_divergent (n m : ℕ) (y : Fin m → ℝ) :
    InhomogeneousKhintchineGroshevAt n m y ↔
      ∀ ψ : ℕ → ℝ, (∀ q, 1 ≤ q → 0 ≤ ψ q) →
        ¬ Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) →
        volume (inhomApproximableSet n m y ψ) = 1 :=
  ⟨fun h ψ hψ hdiv ↦ (h ψ hψ).2 hdiv,
    fun h ψ hψ ↦ ⟨volume_inhomApproximableSet_eq_zero_of_summable y hψ, h ψ hψ⟩⟩

private lemma not_summable_pow_mul_min_of_bound {n m : ℕ} {ψ f : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf_ge : ∀ q : ℕ, ε ≤ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (f (q + 1)) ^ m)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    ¬ Summable fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (min (ψ (q + 1)) (f (q + 1))) ^ m := by
  intro hsum
  obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) ε hε
  have heq (q : ℕ) :
      ((q + Q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + Q + 1)) ^ m =
        ((q + Q + 1 : ℕ) : ℝ) ^ (n - 1) * (min (ψ (q + Q + 1)) (f (q + Q + 1))) ^ m := by
    have hlt : ((q + Q + 1 : ℕ) : ℝ) ^ (n - 1) *
        (min (ψ (q + Q + 1)) (f (q + Q + 1))) ^ m < ε := by
      have hd := hQ (q + Q) (Nat.le_add_left Q q)
      rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
    have hne : min (ψ (q + Q + 1)) (f (q + Q + 1)) ≠ f (q + Q + 1) := fun hmin ↦ by
      rw [hmin] at hlt; exact (hf_ge (q + Q)).not_gt hlt
    rw [(min_choice (ψ (q + Q + 1)) (f (q + Q + 1))).resolve_right hne]
  exact hdiv ((summable_nat_add_iff Q).mp
    (by simpa only [heq] using (summable_nat_add_iff Q).mpr hsum))

/-- Constant truncation preserves divergence of `∑_{q ≥ 1} q^{n - 1} ψ(q)^m` for any `c > 0`. -/
theorem not_summable_pow_mul_min_const {n m : ℕ} {ψ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (min (ψ (q + 1)) c) ^ m := by
  refine not_summable_pow_mul_min_of_bound (f := fun _ ↦ c) (pow_pos hc m) (fun q ↦ ?_) hdiv
  have h1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ (n - 1) :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos q)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (pow_nonneg hc.le m)

/-- Existential constant-truncation reduction: if `∑_{q ≥ 1} q^{n - 1} ψ(q)^m` diverges and `c > 0`,
there exists a nonnegative `ψ' ≤ ψ` bounded above by `c` whose series still diverges and whose
inhomogeneous approximable set is contained in
`DiophantineApproximation.inhomApproximableSet n m y ψ`. -/
theorem exists_le_of_not_summable_pow_mul {n m : ℕ} (y : Fin m → ℝ) {ψ : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    ∃ ψ' : ℕ → ℝ,
      (∀ q, 1 ≤ q → 0 ≤ ψ' q) ∧ (∀ q, 1 ≤ q → ψ' q ≤ ψ q) ∧ (∀ q, 1 ≤ q → ψ' q ≤ c) ∧
      ¬ Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ' (q + 1)) ^ m) ∧
      inhomApproximableSet n m y ψ' ⊆ inhomApproximableSet n m y ψ :=
  ⟨fun q ↦ min (ψ q) c, fun q hq ↦ le_min (hψ q hq) hc.le, fun _ _ ↦ min_le_left _ _,
    fun _ _ ↦ min_le_right _ _, not_summable_pow_mul_min_const hc hdiv,
    inhomApproximableSet_mono y fun _ _ ↦ min_le_left _ _⟩

/-- In the `(n, m) = (2, 1)` regime, truncating `ψ(q)` at `c / q` (`c > 0`) preserves divergence
of `∑_{q ≥ 1} q ψ(q)`. -/
theorem not_summable_mul_min_div {ψ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1)) :
    ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * min (ψ (q + 1)) (c / ((q + 1 : ℕ) : ℝ)) := by
  have hdiv' : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (2 - 1) * (ψ (q + 1)) ^ 1 := by
    simpa only [Nat.reduceSub, pow_one] using hdiv
  simpa only [Nat.reduceSub, pow_one] using not_summable_pow_mul_min_of_bound (n := 2) (m := 1)
    (f := fun q : ℕ ↦ c / (q : ℝ)) hc
    (fun q ↦ by
      have hpos : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
      simp only [Nat.reduceSub, pow_one, mul_div_cancel₀ _ hpos, le_rfl])
    hdiv'

/-- Existential `(2, 1)` truncation reduction: if `∑_{q ≥ 1} q ψ(q)` diverges and `c > 0`, there
exists a nonnegative `ψ' ≤ ψ` satisfying `ψ' q ≤ c / q` for `q ≥ 1` whose series still diverges
and whose inhomogeneous approximable set is contained in
`DiophantineApproximation.inhomApproximableSet 2 1 y ψ`. -/
theorem exists_le_div_of_not_summable_mul (y : Fin 1 → ℝ) {ψ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1)) :
    ∃ ψ' : ℕ → ℝ,
      (∀ q, 1 ≤ q → 0 ≤ ψ' q) ∧ (∀ q, 1 ≤ q → ψ' q ≤ ψ q) ∧
      (∀ q, 1 ≤ q → ψ' q ≤ c / (q : ℝ)) ∧
      ¬ Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ' (q + 1)) ∧
      inhomApproximableSet 2 1 y ψ' ⊆ inhomApproximableSet 2 1 y ψ :=
  ⟨fun q ↦ min (ψ q) (c / (q : ℝ)),
    fun q hq ↦ le_min (hψ q hq) (div_nonneg hc.le (Nat.cast_nonneg q)),
    fun _ _ ↦ min_le_left _ _, fun _ _ ↦ min_le_right _ _,
    not_summable_mul_min_div hc hdiv, inhomApproximableSet_mono y fun _ _ ↦ min_le_left _ _⟩

/-! #### Basic Examples and Boundary Cases -/

/-- For `0 < m`, the zero approximation function yields the empty inhomogeneous approximable set. -/
theorem inhomApproximableSet_zero {n m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) :
    inhomApproximableSet n m y (fun _ ↦ 0) = ∅ := by
  rw [inhomApproximableSet_eq_shellLimsup]; ext x
  simp only [ProbabilityTheory.mem_shellLimsup, mem_empty_iff_false, iff_false]
  intro h; obtain ⟨_, _, q, _, hx⟩ := h 0
  rwa [inhomLinearFormSet_eq_empty_of_nonpos hm y q le_rfl] at hx

/-- For `0 < m`, the zero approximation function gives `volume = 0`. -/
theorem volume_inhomApproximableSet_zero {n m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) :
    volume (inhomApproximableSet n m y (fun _ ↦ 0)) = 0 := by
  rw [inhomApproximableSet_zero hm y, measure_empty]

/-- For `0 < n`, the constant approximation function `ψ = 1` yields the full unit cube. -/
theorem inhomApproximableSet_const_one {n m : ℕ} (hn : 0 < n) (y : Fin m → ℝ) :
    inhomApproximableSet n m y (fun _ ↦ 1) = unitCube (Fin n × Fin m) := by
  rw [inhomApproximableSet_eq_shellLimsup]; ext x; simp only [ProbabilityTheory.mem_shellLimsup]
  refine ⟨fun h ↦ let ⟨_, _, _, _, hx⟩ := h 0; inhomLinearFormSet_subset_unitCube _ _ _ _ _ hx,
    fun hx K ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.card_pos.mp
    ((pow_pos (Nat.succ_pos K) (n - 1)).trans_le (Int.card_shellFinset_ge hn))
  exact ⟨K + 1, le_rfl, q, hq,
    (inhomLinearFormSet_eq_unitCube_of_half_lt y q (δ := 1) (by norm_num)).symm ▸ hx⟩

/-- For `0 < n`, the constant approximation function `ψ = 1` gives volume `1`. -/
theorem volume_inhomApproximableSet_const_one {n m : ℕ} (hn : 0 < n) (y : Fin m → ℝ) :
    volume (inhomApproximableSet n m y (fun _ ↦ 1)) = 1 := by
  rw [inhomApproximableSet_const_one hn y, volume_unitCube]

private lemma realLinearForm_fin_two_half :
    realLinearForm (![1, 0] : Fin 2 → ℤ) (fun _ : Fin 2 × Fin 1 ↦ (1 / 2 : ℝ)) 0 = 1 / 2 := by
  simp [realLinearForm_apply, Fin.sum_univ_two]

/-- Positive `[Nontrivial]` witness for `DiophantineApproximation.inhomLinearFormSet` on `Fin 2
× Fin 1`. -/
theorem zero_mem_inhomLinearFormSet_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∈ inhomLinearFormSet 2 1 0 ![1, 0] (1 / 4) :=
  ⟨by simp, 0, fun _ ↦ by simp only [realLinearForm_apply, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Int.cast_zero, sub_zero, abs_zero]; norm_num⟩

/-- Negative `[Nontrivial]` witness for `DiophantineApproximation.inhomLinearFormSet` on `Fin 2
× Fin 1`. -/
theorem half_notMem_inhomLinearFormSet_fin_two_one :
    (fun _ : Fin 2 × Fin 1 ↦ (1 / 2 : ℝ)) ∉ inhomLinearFormSet 2 1 0 ![1, 0] (1 / 4) := by
  rintro ⟨_, p, hp⟩; have h0 := hp 0
  rw [realLinearForm_fin_two_half, Pi.zero_apply, sub_zero] at h0
  rcases le_or_gt (p 0) 0 with hle | hgt
  · have : (p 0 : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)] at h0; linarith
  · have : (1 : ℝ) ≤ (p 0 : ℝ) := by exact_mod_cast hgt
    rw [abs_of_neg (by linarith)] at h0; linarith

/-- Positive `[Nontrivial]` witness for `DiophantineApproximation.resonantHyperplane` on `Fin 2
× Fin 1`. -/
theorem zero_mem_resonantHyperplane_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∈ resonantHyperplane 2 1 0 ![1, 0] :=
  ⟨0, fun _ ↦ by simp [realLinearForm_apply]⟩

/-- Negative `[Nontrivial]` witness for `DiophantineApproximation.resonantHyperplane` on `Fin 2
× Fin 1`. -/
theorem half_notMem_resonantHyperplane_fin_two_one :
    (fun _ : Fin 2 × Fin 1 ↦ (1 / 2 : ℝ)) ∉ resonantHyperplane 2 1 0 ![1, 0] := by
  rintro ⟨p, hp⟩; have h0 := hp 0
  rw [realLinearForm_fin_two_half, Pi.zero_apply, sub_zero] at h0
  have h2 : (2 * p 0 : ℤ) = 1 := by
    have : ((2 * p 0 : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Concrete `(2, 1)` convergent witness: `ψ(q) = q⁻³` gives volume `0` for all `y : Fin 1 → ℝ`. -/
theorem volume_inhomApproximableSet_fin_two_one_inv_cube (y : Fin 1 → ℝ) :
    volume (inhomApproximableSet 2 1 y (fun q ↦ ((q : ℝ) ^ 3)⁻¹)) = 0 := by
  refine volume_inhomApproximableSet_eq_zero_of_summable y (fun q _ ↦ by positivity) ?_
  refine ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective).congr fun q ↦ ?_
  have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceSub, pow_one]; field_simp [hne]

/-- Concrete `(2, 1)` volume-`0` and volume-`1` witnesses at `ψ = 0` and `ψ = 1`. -/
theorem volume_inhomApproximableSet_fin_two_one_zero_and_one (y : Fin 1 → ℝ) :
    volume (inhomApproximableSet 2 1 y (fun _ ↦ 0)) = 0 ∧
      volume (inhomApproximableSet 2 1 y (fun _ ↦ 1)) = 1 :=
  ⟨volume_inhomApproximableSet_zero (by omega) y,
    volume_inhomApproximableSet_const_one (by omega) y⟩

/-- Concrete `(1, 2)` volume-`0` and volume-`1` witnesses at `ψ = 0` and `ψ = 1`. -/
theorem volume_inhomApproximableSet_fin_one_two_zero_and_one (y : Fin 2 → ℝ) :
    volume (inhomApproximableSet 1 2 y (fun _ ↦ 0)) = 0 ∧
      volume (inhomApproximableSet 1 2 y (fun _ ↦ 1)) = 1 :=
  ⟨volume_inhomApproximableSet_zero (by omega) y,
    volume_inhomApproximableSet_const_one (by omega) y⟩

/-- Boundary-sharpness witness for `DiophantineApproximation.InhomogeneousKhintchineGroshevAt`
at `n = 0`. -/
theorem not_inhomogeneousKhintchineGroshevAt_zero (m : ℕ) (y : Fin m → ℝ) :
    ¬ InhomogeneousKhintchineGroshevAt 0 m y := fun h ↦ by
  have hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (0 - 1) * ((1 : ℝ)) ^ m := by
    simp only [Nat.zero_sub, pow_zero, one_pow, mul_one]
    exact fun hsum ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  have hvol1 := (h (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).2 hdiv
  simp at hvol1

end ConjectureAndWitnesses

end DiophantineApproximation
