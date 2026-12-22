/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HenriciPerturbation
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SchurTriangular
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Normal Matrix Pseudospectra, Spectral Neighborhoods, and Schur Rigidity

For square complex matrices $A \in M_{\iota \times \iota}(\mathbb{C})$ equipped with the Euclidean
$\ell^2$ operator norm $\|\cdot\|_{2 \to 2}$, this module characterizes normality completely in
terms of the open $\varepsilon$-pseudospectrum $\Lambda_\varepsilon(A)$ under standard Lean
axioms:

- **Spectral neighborhood inclusion and metric distance**: for every matrix $A$ and
  $\varepsilon \in \mathbb{R}$, the Minkowski sum
  $\sigma(A) + B(0, \varepsilon) = \{z \in \mathbb{C} : \exists w \in \sigma(A),\,
  |z - w| < \varepsilon\} = \bigcup_{\mu \in \sigma(A)} B(\mu, \varepsilon)$ is contained in
  $\Lambda_\varepsilon(A)$, equals
  $\{z \in \mathbb{C} : \mathrm{dist}(z, \sigma(A)) < \varepsilon\}$ when $\iota$ is nonempty,
  and yields the universal resolvent lower bound
  $\mathrm{dist}(z, \sigma(A))^{-1} \le \|(z I - A)^{-1}\|_{2 \to 2}$ for $z \notin \sigma(A)$.
- **Normal matrix pseudospectrum and resolvent norm**: when $A$ is normal (`IsStarNormal A`),
  $\Lambda_\varepsilon(A) = \sigma(A) + B(0, \varepsilon)$ for all $\varepsilon > 0$ and
  $\|(z I - A)^{-1}\|_{2 \to 2} = \mathrm{dist}(z, \sigma(A))^{-1}$ for $z \notin \sigma(A)$ on
  nonempty index types.
- **Converse normality theorem**: if $\Lambda_\varepsilon(A) = \sigma(A) + B(0, \varepsilon)$ for
  every $\varepsilon > 0$, then $A$ is normal. The proof combines unitary Schur triangularization
  with strong induction across columns of an upper-triangular matrix using localized resolvent
  test vectors near each diagonal eigenvalue.
- **Non-normal Jordan block strictness**: for the $2 \times 2$ nilpotent Jordan block
  $J_2 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and $0 < \varepsilon < 1$, the inclusion
  $\sigma(J_2) + B(0, \varepsilon) \subsetneq \Lambda_\varepsilon(J_2)$ is strict.

## Main declarations

- `Matrix.spectrum_add_ball_eq`, `Matrix.spectrum_add_ball_eq_biUnion_ball`,
  `Matrix.mem_spectrum_add_ball_iff`, `Matrix.mem_spectrum_add_ball_iff_infDist_lt`,
  `Matrix.spectrum_add_ball_eq_infDist_lt`.
- `Matrix.spectrum_add_ball_subset_pseudospectrum`,
  `Matrix.inv_infDist_spectrum_le_l2_opNorm_inv_sub`.
- `Matrix.pseudospectrum_eq_spectrum_add_ball_of_isStarNormal`,
  `Matrix.l2_opNorm_inv_sub_of_isStarNormal`.
- `Matrix.l2_opNorm_inv_sub_le_of_forall_pseudospectrum_eq`,
  `Matrix.l2_opNorm_inv_sub_le_inv_infDist_of_forall_pseudospectrum_eq`,
  `Matrix.mul_norm_le_norm_sub_toEuclideanLin_of_forall_pseudospectrum_eq`.
- `Matrix.isStarNormal_of_forall_pseudospectrum_eq_spectrum_add_ball`,
  `Matrix.forall_pseudospectrum_eq_spectrum_add_ball_iff_isStarNormal`.
- `Matrix.not_isStarNormal_jordanTwoNilpotent`,
  `Matrix.jordanTwoNilpotent_pseudospectrum_strict_superset`.

## References

* Habib Ammari, Silvio Barandun, Bryn Davies, Erik Orvehed Hiltunen, Thea Kosche, et al.,
  *Exponentially localised interface eigenmodes in finite chains of resonators*,
  arXiv:2312.09667 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Pointwise Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Spectral Neighborhoods, Metric Distance, and Universal Lower Inclusion -/

section SpectralNeighborhood

/-- Pointwise sum of the spectrum with the open $\varepsilon$-ball around $0$ equals the set of
points strictly within distance $\varepsilon$ of some eigenvalue. -/
theorem spectrum_add_ball_eq (A : Matrix ι ι ℂ) (ε : ℝ) :
    spectrum ℂ A + Metric.ball (0 : ℂ) ε = {z : ℂ | ∃ w ∈ spectrum ℂ A, ‖z - w‖ < ε} := by
  ext z
  simp only [Set.mem_add, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨w, hw, u, hu, rfl⟩
    exact ⟨w, hw, by simpa [add_sub_cancel_left] using hu⟩
  · rintro ⟨w, hw, hzw⟩
    exact ⟨w, hw, z - w, hzw, add_sub_cancel w z⟩

/-- Pointwise sum of `spectrum ℂ A` with `Metric.ball 0 ε` equals the union of open
`ε`-balls centered at eigenvalues in `spectrum ℂ A`. -/
theorem spectrum_add_ball_eq_biUnion_ball (A : Matrix ι ι ℂ) (ε : ℝ) :
    spectrum ℂ A + Metric.ball (0 : ℂ) ε = ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε := by
  rw [spectrum_add_ball_eq]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop]

/-- Membership in `spectrum ℂ A + Metric.ball 0 ε` holds iff some eigenvalue lies strictly within
distance `ε`. -/
theorem mem_spectrum_add_ball_iff {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ spectrum ℂ A + Metric.ball (0 : ℂ) ε ↔ ∃ w ∈ spectrum ℂ A, ‖z - w‖ < ε := by
  rw [spectrum_add_ball_eq]
  rfl

/-- On a nonempty finite index type, `z ∈ spectrum ℂ A + Metric.ball 0 ε` holds iff
`Metric.infDist z (spectrum ℂ A) < ε`. -/
theorem mem_spectrum_add_ball_iff_infDist_lt [Nonempty ι] {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ spectrum ℂ A + Metric.ball (0 : ℂ) ε ↔ Metric.infDist z (spectrum ℂ A) < ε := by
  have hne : (spectrum ℂ A).Nonempty := spectrum.nonempty A
  rw [mem_spectrum_add_ball_iff, Metric.infDist_lt_iff hne]
  simp only [dist_eq_norm]

/-- On a nonempty finite index type, `spectrum ℂ A + Metric.ball 0 ε` equals the `ε`-sublevel set
of `Metric.infDist · (spectrum ℂ A)`. -/
theorem spectrum_add_ball_eq_infDist_lt [Nonempty ι] (A : Matrix ι ι ℂ) (ε : ℝ) :
    spectrum ℂ A + Metric.ball (0 : ℂ) ε = {z : ℂ | Metric.infDist z (spectrum ℂ A) < ε} := by
  ext z
  exact mem_spectrum_add_ball_iff_infDist_lt

/-- **Universal spectral-neighborhood lower inclusion**: for every complex matrix `A` and
`ε : ℝ`, `spectrum ℂ A + Metric.ball 0 ε ⊆ A.pseudospectrum ε` (both sides being `∅` when
`ε ≤ 0`). -/
theorem spectrum_add_ball_subset_pseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    spectrum ℂ A + Metric.ball (0 : ℂ) ε ⊆ A.pseudospectrum ε := by
  rcases isEmpty_or_nonempty ι with _ | _
  · intro z hz
    rw [mem_spectrum_add_ball_iff] at hz
    rcases hz with ⟨w, hw, _⟩
    simp [spectrum.of_subsingleton] at hw
  · intro z hz
    rw [mem_spectrum_add_ball_iff] at hz
    rcases hz with ⟨w, hw, hzw⟩
    rw [mem_pseudospectrum_iff_exists_add_spectrum]
    refine ⟨(z - w) • (1 : Matrix ι ι ℂ), ?_, ?_⟩
    · rwa [l2_opNorm_smul_one]
    · have hsub : z • (1 : Matrix ι ι ℂ) - (A + (z - w) • 1) = w • 1 - A := by
        rw [sub_smul]
        abel
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hsub] using hw

/-- **Universal resolvent-norm lower bound**: on a nonempty finite index type, every point
`z ∉ spectrum ℂ A` satisfies `(Metric.infDist z (spectrum ℂ A))⁻¹ ≤ ‖(z • 1 - A)⁻¹‖`. -/
theorem inv_infDist_spectrum_le_l2_opNorm_inv_sub [Nonempty ι] (A : Matrix ι ι ℂ) {z : ℂ}
    (hz : z ∉ spectrum ℂ A) :
    (Metric.infDist z (spectrum ℂ A))⁻¹ ≤ ‖(z • 1 - A)⁻¹‖ := by
  set d : ℝ := Metric.infDist z (spectrum ℂ A)
  have hne : (spectrum ℂ A).Nonempty := spectrum.nonempty A
  have hd_pos : 0 < d := ((spectrum.isClosed (𝕜 := ℂ) A).notMem_iff_infDist_pos hne).mp hz
  have hR_pos : 0 < ‖(z • 1 - A)⁻¹‖ := by
    have hmem : z ∈ A.pseudospectrum (d + 1) := by
      apply spectrum_add_ball_subset_pseudospectrum A (d + 1)
      rw [mem_spectrum_add_ball_iff_infDist_lt]
      linarith
    rcases (mem_pseudospectrum_iff.mp hmem).2 with hspec | hlt
    · exact absurd hspec hz
    · exact (inv_pos.mpr (by linarith)).trans hlt
  by_contra! hlt
  set ε : ℝ := ‖(z • 1 - A)⁻¹‖⁻¹
  have hd_lt : d < ε := by
    simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hd_pos) hR_pos).mpr hlt
  have hmem : z ∈ A.pseudospectrum ε := by
    apply spectrum_add_ball_subset_pseudospectrum A ε
    rwa [mem_spectrum_add_ball_iff_infDist_lt]
  rcases (mem_pseudospectrum_iff.mp hmem).2 with hspec | hstrict
  · exact hz hspec
  · rw [inv_inv] at hstrict
    exact lt_irrefl _ hstrict

end SpectralNeighborhood

/-! ### 2. Pseudospectrum and Resolvent Norm of Normal Matrices -/

section NormalForward

/-- **Normal matrix pseudospectrum theorem**: if `A` is normal (`IsStarNormal A`), then
`A.pseudospectrum ε = spectrum ℂ A + Metric.ball 0 ε` for every `ε : ℝ` (both sides being `∅`
when `ε ≤ 0`). -/
theorem pseudospectrum_eq_spectrum_add_ball_of_isStarNormal (A : Matrix ι ι ℂ) [IsStarNormal A]
    (ε : ℝ) :
    A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε := by
  refine Subset.antisymm ?_ (spectrum_add_ball_subset_pseudospectrum A ε)
  intro z hz
  obtain ⟨E, hE, hzE⟩ := mem_pseudospectrum_iff_exists_add_spectrum.mp hz
  obtain ⟨w, hw, hwz⟩ := exists_mem_spectrum_norm_sub_le_of_isStarNormal hzE
  rw [mem_spectrum_add_ball_iff]
  exact ⟨w, hw, (norm_sub_rev z w ▸ hwz).trans_lt hE⟩

/-- **Normal matrix resolvent norm identity**: on a nonempty finite index type, if `A` is normal
and `z ∉ spectrum ℂ A`, then `‖(z • 1 - A)⁻¹‖ = (Metric.infDist z (spectrum ℂ A))⁻¹`. -/
theorem l2_opNorm_inv_sub_of_isStarNormal [Nonempty ι] (A : Matrix ι ι ℂ) [IsStarNormal A]
    {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    ‖(z • 1 - A)⁻¹‖ = (Metric.infDist z (spectrum ℂ A))⁻¹ := by
  refine le_antisymm ?_ (inv_infDist_spectrum_le_l2_opNorm_inv_sub A hz)
  set d : ℝ := Metric.infDist z (spectrum ℂ A)
  have hne : (spectrum ℂ A).Nonempty := spectrum.nonempty A
  have hd_pos : 0 < d := ((spectrum.isClosed (𝕜 := ℂ) A).notMem_iff_infDist_pos hne).mp hz
  by_contra! hgt
  have hmem : z ∈ A.pseudospectrum d := mem_pseudospectrum_iff.mpr ⟨hd_pos, Or.inr hgt⟩
  rw [pseudospectrum_eq_spectrum_add_ball_of_isStarNormal A d,
    mem_spectrum_add_ball_iff_infDist_lt] at hmem
  exact lt_irrefl d hmem

end NormalForward

/-! ### 3. Converse Direction: Linear Pseudospectral Growth Implies Normality -/

section Converse

/-- If `A.pseudospectrum ε = spectrum ℂ A + Metric.ball 0 ε` for all `ε > 0`, then whenever
`0 < d` and every eigenvalue `w ∈ spectrum ℂ A` satisfies `d ≤ ‖z - w‖`, the resolvent norm obeys
`‖(z • 1 - A)⁻¹‖ ≤ d⁻¹`. -/
theorem l2_opNorm_inv_sub_le_of_forall_pseudospectrum_eq {A : Matrix ι ι ℂ}
    (h : ∀ ε > 0, A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε)
    {z : ℂ} {d : ℝ} (hd : 0 < d) (hdist : ∀ w ∈ spectrum ℂ A, d ≤ ‖z - w‖) :
    ‖(z • 1 - A)⁻¹‖ ≤ d⁻¹ := by
  by_contra! hgt
  have hmem : z ∈ A.pseudospectrum d := mem_pseudospectrum_iff.mpr ⟨hd, Or.inr hgt⟩
  rw [h d hd, mem_spectrum_add_ball_iff] at hmem
  rcases hmem with ⟨w, hw, hlt⟩
  exact (hdist w hw).not_gt hlt

/-- Metric `infDist` form of `l2_opNorm_inv_sub_le_of_forall_pseudospectrum_eq` on nonempty finite
index types. -/
theorem l2_opNorm_inv_sub_le_inv_infDist_of_forall_pseudospectrum_eq [Nonempty ι]
    {A : Matrix ι ι ℂ}
    (h : ∀ ε > 0, A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε)
    {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    ‖(z • 1 - A)⁻¹‖ ≤ (Metric.infDist z (spectrum ℂ A))⁻¹ := by
  have hne : (spectrum ℂ A).Nonempty := spectrum.nonempty A
  have hd : 0 < Metric.infDist z (spectrum ℂ A) :=
    ((spectrum.isClosed (𝕜 := ℂ) A).notMem_iff_infDist_pos hne).mp hz
  refine l2_opNorm_inv_sub_le_of_forall_pseudospectrum_eq h hd fun w hw ↦ ?_
  simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw

/-- Euclidean vector lower bound deduced from linear pseudospectral growth: if `0 < d` and
`∀ w ∈ spectrum ℂ A, d ≤ ‖z - w‖`, then `d * ‖v‖ ≤ ‖(z • 1 - A).toEuclideanLin v‖` for all `v`. -/
theorem mul_norm_le_norm_sub_toEuclideanLin_of_forall_pseudospectrum_eq {A : Matrix ι ι ℂ}
    (h : ∀ ε > 0, A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε)
    {z : ℂ} {d : ℝ} (hd : 0 < d) (hdist : ∀ w ∈ spectrum ℂ A, d ≤ ‖z - w‖)
    (v : EuclideanSpace ℂ ι) :
    d * ‖v‖ ≤ ‖(z • 1 - A).toEuclideanLin v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    by_contra! hlt
    let x : EuclideanSpace ℂ ι := (‖v‖ : ℂ)⁻¹ • v
    have hx1 : ‖x‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hx_lt : ‖(z • 1 - A).toEuclideanLin x‖ < d := by
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      exact (inv_mul_lt_iff₀ hv_pos).mpr (mul_comm d ‖v‖ ▸ hlt)
    have hmem : z ∈ A.pseudospectrum d :=
      mem_pseudospectrum_iff_exists_norm_one.mpr ⟨hd, x, hx1, hx_lt⟩
    rw [h d hd, mem_spectrum_add_ball_iff] at hmem
    rcases hmem with ⟨w, hw, hzw⟩
    exact (hdist w hw).not_gt hzw

private lemma pseudospectrum_subset_reindex {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (e : m₁ ≃ m₂) (M : Matrix m₁ m₁ ℂ) (ε : ℝ) :
    M.pseudospectrum ε ⊆ (reindex e e M).pseudospectrum ε := by
  intro z hz
  rcases mem_pseudospectrum_iff_exists_norm_one.mp hz with ⟨hε, x, hx1, hxlt⟩
  let y : EuclideanSpace ℂ m₂ := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact e.symm.sum_comp fun i ↦ ‖x.ofLp i‖ ^ 2
  have hact_norm :
      ‖(z • (1 : Matrix m₂ m₂ ℂ) - reindex e e M).toEuclideanLin y‖ =
        ‖(z • (1 : Matrix m₁ m₁ ℂ) - M).toEuclideanLin x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [← toEuclideanCLM_apply, ← toEuclideanCLM_apply, toEuclideanCLM_apply_apply,
      toEuclideanCLM_apply_apply, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [y, Matrix.one_apply, e.symm.injective.eq_iff]
  exact mem_pseudospectrum_iff_exists_norm_one.mpr ⟨hε, y, hy_norm.trans hx1,
    hact_norm.trans_lt hxlt⟩

private lemma pseudospectrum_reindex {m : Type*} [Fintype m] [DecidableEq m]
    (e : ι ≃ m) (A : Matrix ι ι ℂ) (ε : ℝ) :
    (reindex e e A).pseudospectrum ε = A.pseudospectrum ε := by
  refine Subset.antisymm ?_ (pseudospectrum_subset_reindex e A ε)
  simpa using pseudospectrum_subset_reindex e.symm (reindex e e A) ε

private lemma isDiag_of_isUpperTriangular_of_resolvent_bound {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular)
    (hres : ∀ z : ℂ, ∀ δ : ℝ, 0 < δ → (∀ w ∈ spectrum ℂ T, δ ≤ ‖z - w‖) →
      ∀ v : EuclideanSpace ℂ (Fin d), δ * ‖v‖ ≤ ‖(z • 1 - T).toEuclideanLin v‖) :
    T.IsDiag := by
  have hspec_sub : ∀ w ∈ spectrum ℂ T, ∃ m : Fin d, w = T m m := by
    intro w hw
    have htri : (w • (1 : Matrix (Fin d) (Fin d) ℂ) - T).IsUpperTriangular := by
      intro a b hba
      have hab : a ≠ b := ne_of_gt (show b < a from hba)
      simp [Matrix.one_apply_ne hab, hT hba]
    have hdet0 : (w • (1 : Matrix (Fin d) (Fin d) ℂ) - T).det = 0 := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero] using hw
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_eq_zero_iff] at hdet0
    rcases hdet0 with ⟨m, _, hm⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_eq_zero] at hm
    exact ⟨m, hm⟩
  have hcol : ∀ n : ℕ, ∀ hn : n < d, ∀ i : Fin d, i.val < n → T i ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn i hin
      let j : Fin d := ⟨n, hn⟩
      have hij : i < j := hin
      have hprev : ∀ k : Fin d, k < j → ∀ r : Fin d, r ≠ k → T r k = 0 := by
        intro k hkj r hrk
        rcases lt_or_gt_of_ne hrk with hr_lt | hk_lt
        · exact ih k.val hkj k.isLt r hr_lt
        · exact hT hk_lt
      let μ : ℂ := T j j
      let S : Finset ℂ := (Finset.univ.image fun m : Fin d ↦ T m m).filter (· ≠ μ)
      let δ : ℝ := if hS : S.Nonempty then (S.inf' hS fun w ↦ ‖μ - w‖) / 2 else 1
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        split_ifs with hS
        · refine half_pos ((Finset.lt_inf'_iff _).mpr fun w hw ↦ ?_)
          exact norm_sub_pos_iff.mpr (Finset.mem_filter.mp hw).2.symm
        · exact one_pos
      let z : ℂ := μ + (δ : ℂ)
      have hdiag_dist : ∀ m : Fin d, δ ≤ ‖z - T m m‖ := by
        intro m
        by_cases hm : T m m = μ
        · simp [z, hm, Complex.norm_real, abs_of_pos hδ_pos]
        · have hmS : T m m ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ m), hm⟩
          have hS : S.Nonempty := ⟨T m m, hmS⟩
          have h2δ : 2 * δ ≤ ‖μ - T m m‖ := by
            have hinf : S.inf' hS (fun w ↦ ‖μ - w‖) ≤ ‖μ - T m m‖ :=
              Finset.inf'_le (fun w ↦ ‖μ - w‖) hmS
            have hδ_eq : δ = (S.inf' hS fun w ↦ ‖μ - w‖) / 2 := by
              simp only [δ, hS, ↓reduceDIte]
            linarith
          have htri_ineq : ‖μ - T m m‖ ≤ δ + ‖z - T m m‖ := by
            calc ‖μ - T m m‖
              _ = ‖-(δ : ℂ) + (z - T m m)‖ := congrArg Norm.norm (by dsimp [z]; ring)
              _ ≤ ‖-(δ : ℂ)‖ + ‖z - T m m‖ := norm_add_le _ _
              _ = δ + ‖z - T m m‖ := by simp [Complex.norm_real, abs_of_pos hδ_pos]
          linarith
      have hdist : ∀ w ∈ spectrum ℂ T, δ ≤ ‖z - w‖ := by
        intro w hw
        obtain ⟨m, rfl⟩ := hspec_sub w hw
        exact hdiag_dist m
      have hsub_ne : ∀ m : Fin d, z - T m m ≠ 0 := by
        intro m h0
        have hle := hdiag_dist m
        rw [h0, norm_zero] at hle
        linarith
      let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun m : Fin d ↦
        if m < j then T m j / (z - T m m)
        else if m = j then 1
        else 0
      have hact : ∀ r : Fin d,
          (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix (Fin d) (Fin d) ℂ) - T) v) r =
            if r = j then (δ : ℂ) else 0 := by
        intro r
        rw [toEuclideanCLM_apply_apply]
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        rcases lt_trichotomy r j with hr_lt | rfl | hj_lt
        · rw [ite_eq_right_iff.mpr fun hrj ↦ absurd hrj hr_lt.ne]
          have hsum_eq :
              (∑ m : Fin d, (z * (1 : Matrix (Fin d) (Fin d) ℂ) r m - T r m) * v m) =
                (z * (1 : Matrix (Fin d) (Fin d) ℂ) r r - T r r) * v r +
                  (z * (1 : Matrix (Fin d) (Fin d) ℂ) r j - T r j) * v j := by
            rw [← Finset.sum_pair hr_lt.ne
              (f := fun m : Fin d ↦ (z * (1 : Matrix (Fin d) (Fin d) ℂ) r m - T r m) * v m)]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
            rcases lt_trichotomy m j with hm_lt | rfl | hm_gt
            · have hrm : r ≠ m := Ne.symm hm_not.1
              have hTrm : T r m = 0 := hprev m hm_lt r hrm
              simp [Matrix.one_apply_ne hrm, hTrm]
            · exact absurd rfl hm_not.2
            · have hvm : v m = 0 := by simp [v, not_lt.mpr hm_gt.le, hm_gt.ne']
              rw [hvm, mul_zero]
          rw [hsum_eq]
          have hvr : v r = T r j / (z - T r r) := by simp [v, hr_lt]
          have hvj : v j = 1 := by simp [v]
          rw [hvr, hvj, Matrix.one_apply_eq, Matrix.one_apply_ne hr_lt.ne]
          simp only [mul_one, mul_zero, zero_sub]
          rw [mul_div_cancel₀ _ (hsub_ne r)]
          ring
        · rw [ite_eq_left_iff.mpr fun hrj ↦ absurd rfl hrj, Finset.sum_eq_single j]
          · have hvj : v j = 1 := by simp [v]
            rw [hvj]
            simp [z, μ]
          · intro m _ hmj
            rcases lt_or_gt_of_ne hmj with hm_lt | hm_gt
            · have hjm : j ≠ m := hmj.symm
              have hTjm : T j m = 0 := hT hm_lt
              simp [Matrix.one_apply_ne hjm, hTjm]
            · have hvm : v m = 0 := by simp [v, not_lt.mpr hm_gt.le, hm_gt.ne']
              rw [hvm, mul_zero]
          · intro hj_not; exact absurd (Finset.mem_univ j) hj_not
        · rw [ite_eq_right_iff.mpr fun hrj ↦ absurd hrj hj_lt.ne']
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rcases le_or_gt m j with hm_le | hm_gt
          · have hmr : m < r := hm_le.trans_lt hj_lt
            have hrm : r ≠ m := hmr.ne'
            have hTrm : T r m = 0 := hT hmr
            simp [Matrix.one_apply_ne hrm, hTrm]
          · have hvm : v m = 0 := by simp [v, not_lt.mpr hm_gt.le, hm_gt.ne']
            rw [hvm, mul_zero]
      have hact_norm : ‖(z • (1 : Matrix (Fin d) (Fin d) ℂ) - T).toEuclideanLin v‖ = δ := by
        have hsq : ‖(z • (1 : Matrix (Fin d) (Fin d) ℂ) - T).toEuclideanLin v‖ ^ 2 = δ ^ 2 := by
          rw [← toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq]
          simp only [hact]
          rw [Finset.sum_eq_single j]
          · simp [Complex.norm_real, abs_of_pos hδ_pos]
          · intro m _ hmj; simp [hmj]
          · intro hj_not; exact absurd (Finset.mem_univ j) hj_not
        nlinarith [norm_nonneg ((z • (1 : Matrix (Fin d) (Fin d) ℂ) - T).toEuclideanLin v),
          hδ_pos]
      have hv_le_one : ‖v‖ ≤ 1 := by
        have hbound := hres z δ hδ_pos hdist v
        rw [hact_norm] at hbound
        nlinarith [hδ_pos]
      have hv_sq_le : ‖v‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg v, hv_le_one]
      have hpair_le : ‖v i‖ ^ 2 + ‖v j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq,
          ← Finset.sum_pair hij.ne (f := fun m : Fin d ↦ ‖v m‖ ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ sq_nonneg _
      have hvj_norm : ‖v j‖ ^ 2 = 1 := by simp [v]
      have hvi_zero : v i = 0 := by
        have hsq0 : ‖v i‖ ^ 2 ≤ 0 := by linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      have hvi_def : v i = T i j / (z - T i i) := by simp [v, hij]
      rw [hvi_def, div_eq_zero_iff] at hvi_zero
      exact hvi_zero.resolve_right (hsub_ne i)
  intro a b hab
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
  · exact hcol b.val b.isLt a hab_lt
  · exact hT hba_lt

private lemma isStarNormal_of_isDiag {m : Type*} [Fintype m]
    {D : Matrix m m ℂ} (hD : D.IsDiag) : IsStarNormal D := by
  classical
  have hdiag : D = diagonal D.diag := (Matrix.IsDiag.diagonal_diag hD).symm
  rw [hdiag, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab; simp [mul_comm]
  · simp [diagonal_apply_ne _ hab]

/-- **Converse normal-matrix pseudospectrum theorem**: if
`A.pseudospectrum ε = spectrum ℂ A + Metric.ball 0 ε` for every `ε > 0`, then `A` is normal. -/
theorem isStarNormal_of_forall_pseudospectrum_eq_spectrum_add_ball (A : Matrix ι ι ℂ)
    (h : ∀ ε > 0, A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε) :
    IsStarNormal A := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    reindexAlgEquiv ℂ ℂ e
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := reindex e e A
  obtain ⟨U, hU, hT_tri⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  let U_unit : unitaryGroup (Fin (Fintype.card ι)) ℂ := star ⟨U, hU⟩
  let ψ := Unitary.conjStarAlgAut ℂ
    (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) U_unit
  let T : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := star U * A' * U
  have hψA' : ψ A' = T := by
    simp [ψ, Unitary.conjStarAlgAut_apply, U_unit, T]
  have hT_eq : T = (U_unit : Matrix _ _ ℂ) * A' * (U_unit : Matrix _ _ ℂ)ᴴ := by
    simp [T, U_unit, star_eq_conjTranspose]
  have hspec_A' : spectrum ℂ A' = spectrum ℂ A := AlgEquiv.spectrum_eq φ A
  have hspec_T : spectrum ℂ T = spectrum ℂ A' := by
    rw [← hψA']
    exact AlgEquiv.spectrum_eq ψ.toAlgEquiv A'
  have hT_pseudo : ∀ ε > 0, T.pseudospectrum ε = spectrum ℂ T + Metric.ball (0 : ℂ) ε := by
    intro ε hε
    have hp1 : T.pseudospectrum ε = A'.pseudospectrum ε := by
      rw [hT_eq, pseudospectrum_conj_unitary]
    rw [hp1, pseudospectrum_reindex, h ε hε, hspec_T, hspec_A']
  have hT_diag : T.IsDiag :=
    isDiag_of_isUpperTriangular_of_resolvent_bound hT_tri fun z δ hδ hdist v ↦
      mul_norm_le_norm_sub_toEuclideanLin_of_forall_pseudospectrum_eq hT_pseudo hδ hdist v
  have hT_norm : IsStarNormal T := isStarNormal_of_isDiag hT_diag
  have hA'_norm : IsStarNormal A' := by
    rw [isStarNormal_iff, commute_iff_eq]
    apply EquivLike.injective ψ
    rw [map_mul, map_mul, map_star, hψA', hT_norm.star_comm_self.eq]
  rw [isStarNormal_iff, commute_iff_eq]
  apply φ.injective
  have hstar_φ : φ (star A) = star A' := by
    ext i j
    simp [A', φ, star_eq_conjTranspose]
  have hA'_φ : φ A = A' := rfl
  rw [map_mul, map_mul, hstar_φ, hA'_φ, hA'_norm.star_comm_self.eq]

end Converse

/-! ### 4. Equivalence and Strict Non-Normal Jordan Block Witness -/

section EquivalenceAndSharpness

/-- **Pseudospectral characterization of normal matrices**: a complex square matrix `A` is normal
if and only if `A.pseudospectrum ε = spectrum ℂ A + Metric.ball 0 ε` for every `ε > 0`. -/
theorem forall_pseudospectrum_eq_spectrum_add_ball_iff_isStarNormal (A : Matrix ι ι ℂ) :
    (∀ ε > 0, A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε) ↔ IsStarNormal A :=
  ⟨isStarNormal_of_forall_pseudospectrum_eq_spectrum_add_ball A,
    fun hA ε _ ↦ @pseudospectrum_eq_spectrum_add_ball_of_isStarNormal _ _ _ A hA ε⟩

/-- The `2 × 2` nilpotent Jordan block `Matrix.jordanTwoNilpotent` is not normal. -/
theorem not_isStarNormal_jordanTwoNilpotent : ¬ IsStarNormal jordanTwoNilpotent := by
  intro hnorm
  have hcomm := hnorm.star_comm_self.eq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hcomm
  simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- **Strict pseudospectral enlargement for a `2 × 2` nilpotent Jordan block**: for every
`0 < ε < 1`, `spectrum ℂ jordanTwoNilpotent + Metric.ball 0 ε` is a strict subset of
`jordanTwoNilpotent.pseudospectrum ε`. -/
theorem jordanTwoNilpotent_pseudospectrum_strict_superset {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    spectrum ℂ jordanTwoNilpotent + Metric.ball (0 : ℂ) ε ⊂
      jordanTwoNilpotent.pseudospectrum ε := by
  refine ssubset_iff_subset_not_subset.mpr
    ⟨spectrum_add_ball_subset_pseudospectrum jordanTwoNilpotent ε, ?_⟩
  intro hsub
  let δ : ℝ := (ε ^ 2 + ε) / 2
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε₀
  have hε_sq_lt : ε ^ 2 < ε := by nlinarith
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_ε : δ < ε := by dsimp [δ]; linarith
  have hε_sq_lt_δ : ε ^ 2 < δ := by dsimp [δ]; linarith
  have hz_mem : (Real.sqrt δ : ℂ) ∈ jordanTwoNilpotent.pseudospectrum ε := by
    rw [mem_pseudospectrum_iff_exists_add_spectrum]
    refine ⟨jordanTwoPerturb δ, ?_,
      ofReal_sqrt_mem_spectrum_jordanTwoNilpotent_add_perturb hδ_pos.le⟩
    rwa [norm_jordanTwoPerturb hδ_pos.le]
  have hz_ball := hsub hz_mem
  rw [mem_spectrum_add_ball_iff, spectrum_jordanTwoNilpotent] at hz_ball
  rcases hz_ball with ⟨w, hw, hlt⟩
  rw [Set.mem_singleton_iff] at hw
  subst hw
  rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg δ)] at hlt
  have hsq : δ < ε ^ 2 := by
    have h1 := mul_lt_mul'' hlt hlt (Real.sqrt_nonneg δ) (Real.sqrt_nonneg δ)
    rwa [Real.mul_self_sqrt hδ_pos.le, ← sq] at h1
  linarith

end EquivalenceAndSharpness

end Matrix
