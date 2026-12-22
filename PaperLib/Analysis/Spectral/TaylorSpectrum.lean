/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.JointApproxSpectrum
public import PaperLib.Analysis.Spectral.KoszulComplex
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition

/-!
# Taylor Joint Spectrum and Joint Spectral Radius

Taylor's joint spectrum $\sigma(T) \subseteq \mathbb{C}^d$ and Euclidean joint spectral radius
$r(T) = \sup\{\|\mu\|_2 : \mu \in \sigma(T)\}$ for commuting tuples of bounded linear operators
on complex Hilbert spaces, built on `PaperLib.Analysis.Spectral.KoszulComplex` and
`PaperLib.Analysis.Spectral.JointApproxSpectrum` under standard Lean axioms:

* `ContinuousLinearMap.taylorSpectrum`,
  `ContinuousLinearMap.mem_taylorSpectrum_iff_not_isUnit_vasilescuOp`: Taylor's joint spectrum and
  Vasilescu's self-adjoint invertibility characterization.
* `ContinuousLinearMap.taylorSpectrum_fin_one`, `ContinuousLinearMap.isClosed_taylorSpectrum`,
  `ContinuousLinearMap.isBounded_taylorSpectrum`, `ContinuousLinearMap.isCompact_taylorSpectrum`:
  single-operator compatibility, closedness, Euclidean norm bound by `‖vasilescuOp T‖`, and
  compactness.
* `ContinuousLinearMap.jointApproxPointSpectrum_subset_taylorSpectrum`,
  `ContinuousLinearMap.nonempty_taylorSpectrum`: containment of the joint approximate point spectrum
  and nonemptiness of $\sigma(T)$ on nontrivial complex Hilbert spaces via Bunce's theorem.
* `ContinuousLinearMap.taylorSpectrum_conj_linearIsometryEquiv`,
  `ContinuousLinearMap.taylorSpectrum_restrict_union_of_isReducing`: unitary conjugation invariance
  and orthogonal reducing-subspace decomposition
  $\sigma(T) = \sigma(T|_M) \cup \sigma(T|_{M^\perp})$.
* `ContinuousLinearMap.taylorSpectrum_eq_jointEigenvalues_of_finiteDimensional`,
  `ContinuousLinearMap.exists_jointEigenvector_of_mem_taylorSpectrum_of_isCompactOperator`:
  Chō–Takaguchi's joint-eigenvalue characterization in finite dimensions and Bhattacharyya's joint
  eigenvector theorem for nonzero Taylor spectral points of commuting compact operator tuples.
* `ContinuousLinearMap.jointSpectralRadius`, `ContinuousLinearMap.jointSpectralRadius_eq_zero_iff`,
  `ContinuousLinearMap.jointSpectralRadius_fin_one`, `ContinuousLinearMap.taylorSpectrum_smul_one`,
  `ContinuousLinearMap.jointSpectralRadius_smul_one`: Euclidean joint spectral radius and scalar
  tuple witnesses.

## References

* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ContinuousLinearMap

section TaylorSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def piLpSingleCLM {ι : Type*} [DecidableEq ι] (i : ι) :
    H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) i

@[simp]
private lemma piLpSingleCLM_ofLp {ι : Type*} [DecidableEq ι] (i j : ι) (x : H) :
    (piLpSingleCLM i x).ofLp j = if j = i then x else 0 := by
  simp [piLpSingleCLM]

/-- **Taylor's Joint Spectrum** $\sigma(T) \subseteq \mathbb{C}^d$ of a $d$-tuple of bounded
linear operators $T : \mathrm{Fin}\,d \to (H \toL[\mathbb{C}] H)$ (J. L. Taylor, 1970), consisting
of those $\mu \in \mathbb{C}^d$ for which the shifted Koszul differential $\delta_{T - \mu I}$ is
not exact. -/
def taylorSpectrum {d : ℕ} (T : Fin d → H →L[ℂ] H) : Set (Fin d → ℂ) :=
  {μ : Fin d → ℂ |
    ¬ Exact (koszulDiff (fun j ↦ T j - μ j • 1)) (koszulDiff (fun j ↦ T j - μ j • 1))}

/-- Definition unfolding for `taylorSpectrum`. -/
theorem taylorSpectrum_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    taylorSpectrum T =
      {μ : Fin d → ℂ |
        ¬ Exact (koszulDiff (fun j ↦ T j - μ j • 1)) (koszulDiff (fun j ↦ T j - μ j • 1))} := by
  rfl

@[simp, grind =]
theorem mem_taylorSpectrum_iff {d : ℕ} {T : Fin d → H →L[ℂ] H} {μ : Fin d → ℂ} :
    μ ∈ taylorSpectrum T ↔
      ¬ Exact (koszulDiff (fun j ↦ T j - μ j • 1)) (koszulDiff (fun j ↦ T j - μ j • 1)) := by
  rfl

private lemma commute_sub_smul_one {A B : H →L[ℂ] H} (hAB : Commute A B) (z w : ℂ) :
    Commute (A - z • 1) (B - w • 1) :=
  (hAB.sub_right ((Commute.one_right A).smul_right w)).sub_left
    (((Commute.one_left B).smul_left z).sub_right
      (((Commute.one_right (1 : H →L[ℂ] H)).smul_left z).smul_right w))

section Complete

variable [CompleteSpace H]

/-- Vasilescu's characterization of the Taylor joint spectrum: for a commuting tuple $T$ on a
complex Hilbert space $H$, $\mu \in \sigma(T)$ if and only if Vasilescu's self-adjoint Koszul
operator $\alpha_{T - \mu I}$ is not invertible. -/
theorem mem_taylorSpectrum_iff_not_isUnit_vasilescuOp {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) {μ : Fin d → ℂ} :
    μ ∈ taylorSpectrum T ↔ ¬ IsUnit (vasilescuOp (fun j ↦ T j - μ j • 1)) := by
  rw [mem_taylorSpectrum_iff, koszulDiff_exact_iff_isUnit_vasilescuOp
    (fun j k ↦ commute_sub_smul_one (hT j k) (μ j) (μ k))]

/-- For a single operator ($d = 1$), the Taylor spectrum coincides with the classical operator
spectrum `spectrum ℂ (T 0)`. -/
theorem taylorSpectrum_fin_one (T : Fin 1 → H →L[ℂ] H) :
    taylorSpectrum T = {μ : Fin 1 → ℂ | μ 0 ∈ spectrum ℂ (T 0)} := by
  ext μ
  let B : H →L[ℂ] H := T 0 - μ 0 • 1
  have hfun : (fun j : Fin 1 ↦ T j - μ j • (1 : H →L[ℂ] H)) = fun _ ↦ B :=
    funext fun j ↦ by rw [Fin.eq_zero j]
  simp only [mem_taylorSpectrum_iff, Set.mem_ofPred_eq, spectrum.mem_iff, hfun]
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) (μ 0) - T 0) ↔ IsUnit B := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨fun h ↦ by simpa [B, sub_eq_add_neg, add_comm] using h.neg,
      fun h ↦ by simpa [B, sub_eq_add_neg, add_comm] using h.neg⟩
  rw [hunit]
  refine not_congr ⟨fun hex ↦ ?_,
    fun hB ↦ koszulDiff_exact_of_isUnit_coord (fun _ _ ↦ Commute.refl B) (j₀ := 0) hB⟩
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  let δ := koszulDiff (fun _ : Fin 1 ↦ B)
  have hδ_empty : ∀ ψ : KoszulSpace 1 H, (δ ψ).ofLp ∅ = 0 := fun ψ ↦
    koszulDiff_apply _ ψ ∅ |>.trans (by simp)
  have hδ_zero : ∀ ψ : KoszulSpace 1 H, (δ ψ).ofLp {0} = B (ψ.ofLp ∅) := fun ψ ↦ by
    rw [show (δ ψ).ofLp {0} = koszulDiff (fun _ : Fin 1 ↦ B) ψ {0} from rfl,
      koszulDiff_apply, Finset.sum_singleton, Finset.erase_singleton, koszulSign_empty]
    simp
  have hfinset : ∀ U : Finset (Fin 1), U = ∅ ∨ U = {0} := fun U ↦ by
    by_cases h0 : (0 : Fin 1) ∈ U
    · exact Or.inr (Finset.ext fun x ↦ by rw [Fin.eq_zero x]; simp [h0])
    · exact Or.inl (Finset.ext fun x ↦ by rw [Fin.eq_zero x]; simp [h0])
  refine ⟨injective_iff_map_eq_zero _ |>.mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · let ψ : KoszulSpace 1 H := piLpSingleCLM ∅ x
    have hψ0 : δ ψ = 0 := by
      ext U; rcases hfinset U with rfl | rfl
      · exact hδ_empty ψ
      · rw [PiLp.zero_apply, hδ_zero, show ψ.ofLp ∅ = x by simp [ψ], hx]
    obtain ⟨η, hη⟩ := (hex ψ).mp hψ0
    have h1 := congr_fun (congr_arg WithLp.ofLp hη) ∅
    rw [hδ_empty] at h1
    simpa [ψ] using h1.symm
  · let ψ : KoszulSpace 1 H := piLpSingleCLM {0} y
    have hψ0 : δ ψ = 0 := by
      ext U; rcases hfinset U with rfl | rfl
      · exact hδ_empty ψ
      · rw [PiLp.zero_apply, hδ_zero]
        have h0 : ψ.ofLp ∅ = 0 := by
          simp [ψ, (Finset.singleton_nonempty (0 : Fin 1)).ne_empty.symm]
        rw [h0, map_zero]
    obtain ⟨η, hη⟩ := (hex ψ).mp hψ0
    refine ⟨η.ofLp ∅, ?_⟩
    have h1 := congr_fun (congr_arg WithLp.ofLp hη) {0}
    rw [hδ_zero] at h1
    simpa [ψ] using h1

/-- Every Taylor spectral point $\mu \in \sigma(T)$ of a commuting tuple $T$ satisfies the
Euclidean bound $\|\mu\|_2 \le \|\alpha_T\|$. -/
theorem norm_toLp_le_norm_vasilescuOp_of_mem_taylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) {μ : Fin d → ℂ} (hμ : μ ∈ taylorSpectrum T) :
    ‖WithLp.toLp 2 μ‖ ≤ ‖vasilescuOp T‖ := by
  by_contra! hlt
  have hpos : 0 < ‖WithLp.toLp 2 μ‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  let r2 : ℝ := ‖WithLp.toLp 2 μ‖ ^ 2
  have hr2_pos : 0 < r2 := sq_pos_of_pos hpos
  have hr2_eq : r2 = ∑ j : Fin d, ‖-μ j‖ ^ 2 := by simp [r2, PiLp.norm_sq_eq_of_L2]
  let A := vasilescuOp (fun j ↦ (-μ j) • (1 : H →L[ℂ] H))
  let B := ((r2 : ℂ)⁻¹) • A
  have hAsq : A * A = (r2 : ℂ) • 1 := by
    have := vasilescuOp_smul_one_sq (H := H) (fun j ↦ -μ j)
    rw [sq] at this; rw [this, hr2_eq]; push_cast; rfl
  have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  have hAB : A * B = 1 := by
    rw [mul_smul_comm, hAsq, smul_smul, inv_mul_cancel₀ hr2C, one_smul]
  have hBA : B * A = 1 := by
    rw [smul_mul_assoc, hAsq, smul_smul, inv_mul_cancel₀ hr2C, one_smul]
  have hA_unit : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hA_norm : ‖A‖ ≤ ‖WithLp.toLp 2 μ‖ := by
    refine (norm_vasilescuOp_smul_one_le (H := H) (fun j ↦ -μ j)).trans_eq ?_
    exact norm_neg (WithLp.toLp 2 μ)
  have hB_norm : ‖B‖ ≤ ‖WithLp.toLp 2 μ‖⁻¹ := by
    rw [show ‖B‖ = ‖((r2 : ℂ)⁻¹)‖ * ‖A‖ from norm_smul _ _, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr2_pos.le]
    calc r2⁻¹ * ‖A‖ ≤ r2⁻¹ * ‖WithLp.toLp 2 μ‖ :=
          mul_le_mul_of_nonneg_left hA_norm (inv_nonneg.mpr hr2_pos.le)
      _ = ‖WithLp.toLp 2 μ‖⁻¹ := by dsimp [r2]; field_simp [hpos.ne']
  have hpert_norm : ‖-(B * vasilescuOp T)‖ < 1 := by
    rw [norm_neg]
    calc ‖B * vasilescuOp T‖ ≤ ‖B‖ * ‖vasilescuOp T‖ := norm_mul_le _ _
      _ ≤ ‖WithLp.toLp 2 μ‖⁻¹ * ‖vasilescuOp T‖ :=
          mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)
      _ < ‖WithLp.toLp 2 μ‖⁻¹ * ‖WithLp.toLp 2 μ‖ :=
          mul_lt_mul_of_pos_left hlt (inv_pos.mpr hpos)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have h1_unit : IsUnit (1 - -(B * vasilescuOp T)) := isUnit_one_sub_of_norm_lt_one hpert_norm
  have hdecomp : vasilescuOp (fun j ↦ T j - μ j • 1) = A * (1 - -(B * vasilescuOp T)) := by
    have hsub : (fun j ↦ T j - μ j • (1 : H →L[ℂ] H)) =
        T + fun j ↦ (-μ j) • (1 : H →L[ℂ] H) := by ext j x; simp [sub_eq_add_neg]
    rw [hsub, vasilescuOp_add, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hAB, one_mul,
      add_comm]
  exact (mem_taylorSpectrum_iff_not_isUnit_vasilescuOp hT).mp hμ (hdecomp ▸ hA_unit.mul h1_unit)

/-- The Taylor joint spectrum of a commuting operator tuple is closed in $\mathbb{C}^d$. -/
theorem isClosed_taylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    IsClosed (taylorSpectrum T) := by
  have heq : taylorSpectrum T =
      (fun μ : Fin d → ℂ ↦ vasilescuOp (fun j ↦ T j - μ j • 1)) ⁻¹'
        {u : KoszulSpace d H →L[ℂ] KoszulSpace d H | ¬ IsUnit u} :=
    Set.ext fun _ ↦ mem_taylorSpectrum_iff_not_isUnit_vasilescuOp hT
  rw [heq]
  exact Units.isOpen.isClosed_compl.preimage (continuous_vasilescuOp_sub_smul T)

/-- The Taylor joint spectrum of a commuting operator tuple is bounded in $\mathbb{C}^d$. -/
theorem isBounded_taylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    Bornology.IsBounded (taylorSpectrum T) := by
  refine Metric.isBounded_closedBall (x := (0 : Fin d → ℂ)) (r := ‖vasilescuOp T‖) |>.subset ?_
  intro μ hμ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦
    (PiLp.norm_apply_le (WithLp.toLp 2 μ) j).trans
      (norm_toLp_le_norm_vasilescuOp_of_mem_taylorSpectrum hT hμ)

/-- The Taylor joint spectrum of a commuting operator tuple is compact in $\mathbb{C}^d$. -/
theorem isCompact_taylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    IsCompact (taylorSpectrum T) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_taylorSpectrum hT) (isBounded_taylorSpectrum hT)

/-- Every joint approximate eigenvalue of a commuting tuple $T$ belongs to the Taylor joint
spectrum $\sigma(T)$. -/
theorem mem_taylorSpectrum_of_approxEigenvector {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) {μ : Fin d → ℂ}
    (h : ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n ↦ ∑ j : Fin d, ‖(T j - μ j • 1) (u n)‖ ^ 2) atTop (𝓝 0)) :
    μ ∈ taylorSpectrum T := by
  rw [mem_taylorSpectrum_iff_not_isUnit_vasilescuOp hT]
  rintro ⟨v, hv⟩
  obtain ⟨u, hunorm, hutend⟩ := h
  let B : Fin d → H →L[ℂ] H := fun j ↦ T j - μ j • 1
  let R : KoszulSpace d H →L[ℂ] KoszulSpace d H := ↑v⁻¹
  have hRv : R * vasilescuOp B = 1 := by rw [← hv]; exact Units.inv_mul v
  have hψ_norm : ∀ x : H, ‖piLpSingleCLM (∅ : Finset (Fin d)) x‖ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single ∅]
    · simp
    · intro U _ hU
      have : (piLpSingleCLM (∅ : Finset (Fin d)) x).ofLp U = 0 := by simp [hU]
      rw [this, norm_zero, sq, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hα_norm : ∀ x : H,
      ‖vasilescuOp B (piLpSingleCLM (∅ : Finset (Fin d)) x)‖ ^ 2 =
        ∑ j : Fin d, ‖B j x‖ ^ 2 := fun x ↦ by
    let ψ := piLpSingleCLM (∅ : Finset (Fin d)) x
    have hadj0 : (koszulDiff B).adjoint ψ = 0 := by
      ext S; rw [PiLp.zero_apply, adjoint_koszulDiff_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : ψ.ofLp (insert j S) = 0 := by simp [ψ, (Finset.insert_nonempty j S).ne_empty]
      simp [this]
    rw [show vasilescuOp B ψ = koszulDiff B ψ by rw [vasilescuOp_def, add_apply, hadj0, add_zero],
      PiLp.norm_sq_eq_of_L2]
    have hsupp : ∀ U : Finset (Fin d), U.card ≠ 1 → (koszulDiff B ψ).ofLp U = 0 := fun U hU ↦ by
      rw [koszulDiff_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : U.erase j ≠ ∅ := fun he ↦ hU (by rw [← Finset.insert_erase hj, he]; simp)
      have : ψ.ofLp (U.erase j) = 0 := by simp [ψ, hne]
      simp [this]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin d) ↦ U.card = 1),
      Finset.sum_eq_zero (s := Finset.univ.filter (fun U : Finset (Fin d) ↦ ¬ U.card = 1))
        (fun U hU ↦ by simp [hsupp U (Finset.mem_filter.mp hU).2]), add_zero]
    symm
    refine Finset.sum_nbij (fun j : Fin d ↦ ({j} : Finset (Fin d)))
      (fun j _ ↦ by simp) (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun U hU ↦ by
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hU).2
        exact ⟨j, Finset.mem_univ j, rfl⟩)
      fun j _ ↦ ?_
    have hval : (koszulDiff B ψ).ofLp {j} = B j x := by
      rw [show (koszulDiff B ψ).ofLp {j} = koszulDiff B ψ {j} from rfl,
        koszulDiff_apply, Finset.sum_singleton, Finset.erase_singleton, koszulSign_empty]
      simp [ψ]
    rw [hval]
  have hbound : ∀ n : ℕ, 1 ≤ ‖R‖ ^ 2 * ∑ j : Fin d, ‖(T j - μ j • 1) (u n)‖ ^ 2 := fun n ↦ by
    have h1 : 1 = ‖piLpSingleCLM (∅ : Finset (Fin d)) (u n)‖ ^ 2 := by
      rw [hψ_norm, hunorm n, one_pow]
    have h2 : piLpSingleCLM (∅ : Finset (Fin d)) (u n) =
        R (vasilescuOp B (piLpSingleCLM ∅ (u n))) := by
      simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hRv (piLpSingleCLM ∅ (u n))).symm
    rw [h1, h2]
    calc ‖R (vasilescuOp B (piLpSingleCLM ∅ (u n)))‖ ^ 2
        ≤ (‖R‖ * ‖vasilescuOp B (piLpSingleCLM ∅ (u n))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
      _ = ‖R‖ ^ 2 * ∑ j : Fin d, ‖(T j - μ j • 1) (u n)‖ ^ 2 := by
          rw [mul_pow, hα_norm]
  have htend0 :
      Tendsto (fun n ↦ ‖R‖ ^ 2 * ∑ j : Fin d, ‖(T j - μ j • 1) (u n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using hutend.const_mul (‖R‖ ^ 2)
  linarith [ge_of_tendsto htend0 (Filter.Eventually.of_forall hbound)]

/-- Every joint eigenvalue of a commuting tuple $T$ belongs to its Taylor joint spectrum. -/
theorem mem_taylorSpectrum_of_jointEigenvector {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) {μ : Fin d → ℂ} {v : H} (hv : v ≠ 0)
    (heig : ∀ j, T j v = μ j • v) :
    μ ∈ taylorSpectrum T := by
  refine mem_taylorSpectrum_of_approxEigenvector hT ⟨fun _ ↦ (‖v‖ : ℂ)⁻¹ • v, fun _ ↦ ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · have hz : (fun _ : ℕ ↦ ∑ j : Fin d, ‖(T j - μ j • 1) ((‖v‖ : ℂ)⁻¹ • v)‖ ^ 2) = 0 := by
      ext n
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : (T j - μ j • 1) v = 0 := by simp [sub_apply, heig j]
      rw [map_smul, h0, smul_zero, norm_zero]
      norm_num
    rw [hz]
    exact tendsto_const_nhds

/-- The joint approximate point spectrum of a commuting tuple $T$ is contained in its Taylor joint
spectrum $\sigma_{\mathrm{ap}}(T) \subseteq \sigma(T)$. -/
theorem jointApproxPointSpectrum_subset_taylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    jointApproxPointSpectrum ℂ T ⊆ taylorSpectrum T := fun _ hμ ↦
  mem_taylorSpectrum_of_approxEigenvector hT (mem_jointApproxPointSpectrum_iff.mp hμ)

/-- **Nonemptiness of the Taylor Joint Spectrum** (J. L. Taylor, 1970, Corollary p. 185; proved
via Bunce's theorem under standard Lean axioms): every commuting $d$-tuple of bounded operators on
a nontrivial complex Hilbert space has nonempty Taylor joint spectrum. -/
theorem nonempty_taylorSpectrum {d : ℕ} [Nontrivial H] {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    (taylorSpectrum T).Nonempty :=
  (nonempty_jointApproxPointSpectrum ((isCommutingTuple_iff T).mpr hT)).mono
    (jointApproxPointSpectrum_subset_taylorSpectrum hT)

end Complete

/-- Unitary conjugation invariance of the Taylor joint spectrum. -/
theorem taylorSpectrum_conj_linearIsometryEquiv {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (T : Fin d → H →L[ℂ] H) :
    taylorSpectrum (fun j ↦ (U.toContinuousLinearEquiv : H →L[ℂ] K) ∘L T j ∘L
      (U.symm.toContinuousLinearEquiv : K →L[ℂ] H)) = taylorSpectrum T := by
  ext μ
  simp only [mem_taylorSpectrum_iff]
  refine not_congr (koszulDiff_exact_iff_of_intertwine U.toContinuousLinearEquiv
    fun j ↦ ?_).symm
  ext x; simp

/-- **Reducing Subspace Decomposition** (J. L. Taylor, 1970): if a closed subspace $M \subseteq H$
reduces every coordinate $T_j$ of an operator tuple $T$, then the Taylor joint spectrum decomposes
as $\sigma(T) = \sigma(T|_M) \cup \sigma(T|_{M^\perp})$. -/
theorem taylorSpectrum_restrict_union_of_isReducing {d : ℕ} [CompleteSpace H]
    {T : Fin d → H →L[ℂ] H} {M : Submodule ℂ H} [CompleteSpace M]
    (hM : ∀ j, M.IsReducing (T j : Module.End ℂ H)) :
    taylorSpectrum T =
      taylorSpectrum (fun j ↦ (T j).restrict (hM j).mem_invtSubmodule) ∪
        taylorSpectrum (fun j ↦ (T j).restrict (hM j).orthogonal_mem_invtSubmodule) := by
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  let p₁ : H →L[ℂ] M := M.orthogonalProjectionOnto
  let p₂ : H →L[ℂ] Mᗮ := Mᗮ.orthogonalProjectionOnto
  have hp₁₁ : ∀ x : M, p₁ x = x := M.orthogonalProjectionOnto_mem_subspace_eq_self
  have hp₂₂ : ∀ x : Mᗮ, p₂ x = x := Mᗮ.orthogonalProjectionOnto_mem_subspace_eq_self
  have hp₁₂ : ∀ x : Mᗮ, p₁ x = 0 := fun x ↦ M.orthogonalProjectionOnto_eq_zero_iff.mpr x.property
  have hp₂₁ : ∀ x : M, p₂ x = 0 := fun x ↦
    Mᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal M x.property)
  have hsum_id : ∀ x : H, (p₁ x : H) + (p₂ x : H) = x :=
    M.starProjection_add_starProjection_orthogonal
  ext μ
  have hM_sub : ∀ j, M.IsReducing ((T j - μ j • 1 : H →L[ℂ] H) : Module.End ℂ H) := fun j ↦ by
    rw [Submodule.isReducing_coe_iff_commute_starProjection]
    exact ((Submodule.isReducing_coe_iff_commute_starProjection).mp (hM j)).sub_right
      ((Commute.one_right M.starProjection).smul_right (μ j))
  simp only [mem_union, mem_taylorSpectrum_iff]
  rw [koszulDiff_exact_directSum p₁ p₂ hp₁₁ hp₁₂ hp₂₁ hp₂₂ hsum_id
    (fun j ↦ (hM_sub j).mem_invtSubmodule) (fun j ↦ (hM_sub j).orthogonal_mem_invtSubmodule),
    not_and_or]
  have hr₁ :
      (fun j ↦ (T j - μ j • 1).restrict (p := M) (q := M) (hM_sub j).mem_invtSubmodule) =
      fun j ↦ (T j).restrict (p := M) (q := M) (hM j).mem_invtSubmodule - μ j • 1 := by
    ext j x; rfl
  have hr₂ : (fun j ↦ (T j - μ j • 1).restrict (p := Mᗮ) (q := Mᗮ)
        (hM_sub j).orthogonal_mem_invtSubmodule) =
      fun j ↦ (T j).restrict (p := Mᗮ) (q := Mᗮ)
        (hM j).orthogonal_mem_invtSubmodule - μ j • 1 := by
    ext j x; rfl
  rw [hr₁, hr₂]

section FiniteDimAndCompact

private lemma koszulDiff_exact_of_no_joint_kernel_aux {d : ℕ} :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (S : Fin d → E →L[ℂ] E), Module.finrank ℂ E = n →
      (∀ j k, Commute (S j) (S k)) → (¬ ∃ v : E, v ≠ 0 ∧ ∀ j, S j v = 0) →
      Exact (koszulDiff S) (koszulDiff S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ S hn hS hker
    have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
    by_cases hn0 : n = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp (hn.trans hn0)
      refine fun ψ ↦ ⟨fun _ ↦ ⟨0, ?_⟩, fun _ ↦ ?_⟩
      · ext U; exact Subsingleton.elim _ _
      · ext U; exact Subsingleton.elim _ _
    · have hfin_pos : 0 < Module.finrank ℂ E := hn.symm ▸ Nat.pos_of_ne_zero hn0
      have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
      obtain ⟨c, v, hv_norm, hSv⟩ :=
        exists_common_unit_eigenvector_of_finiteDimensional ((isCommutingTuple_iff S).mpr hS)
      have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
      have hc_ne : ∃ j₀ : Fin d, c j₀ ≠ 0 := by
        by_contra h0; push Not at h0
        exact hker ⟨v, hv0, fun j ↦ by rw [show S j v = c j • v from hSv j, h0 j, zero_smul]⟩
      obtain ⟨j₀, hj₀⟩ := hc_ne
      let L : Submodule ℂ E := ℂ ∙ v
      let W : Submodule ℂ E := Lᗮ
      have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
      have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
      have hL_inv : ∀ j, L ∈ Module.End.invtSubmodule (S j : Module.End ℂ E) := fun j x hx ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        change S j (a • v) ∈ L
        rw [map_smul, show S j v = c j • v from hSv j, smul_smul]
        exact Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton v))
      let SL : Fin d → L →L[ℂ] L := fun j ↦ (S j).restrict (p := L) (q := L) (hL_inv j)
      let SW : Fin d → W →L[ℂ] W := fun j ↦ W.orthogonalProjectionOnto ∘L S j ∘L W.subtypeL
      have hSW_proj : ∀ j (x : E),
          W.orthogonalProjectionOnto (S j x) = SW j (W.orthogonalProjectionOnto x) := fun j x ↦ by
        have hdecomp := L.starProjection_add_starProjection_orthogonal x
        conv_lhs => rw [← hdecomp]
        rw [map_add, map_add]
        have hL0 : W.orthogonalProjectionOnto (S j (L.starProjection x)) = 0 := by
          rw [W.orthogonalProjectionOnto_eq_zero_iff]
          exact Submodule.le_orthogonal_orthogonal L (hL_inv j (L.starProjection_apply_mem x))
        rw [hL0, zero_add]; rfl
      have hSL_comm : ∀ j k, Commute (SL j) (SL k) := fun j k ↦
        ContinuousLinearMap.ext fun x ↦ Subtype.ext <| DFunLike.congr_fun (hS j k).eq x.val
      have hSW_comm : ∀ j k, Commute (SW j) (SW k) := fun j k ↦
        ContinuousLinearMap.ext fun x ↦ by
          change SW j (W.orthogonalProjectionOnto (S k x.val)) =
            SW k (W.orthogonalProjectionOnto (S j x.val))
          rw [← hSW_proj j (S k x.val), ← hSW_proj k (S j x.val),
            show S j (S k x.val) = S k (S j x.val) from DFunLike.congr_fun (hS j k).eq x.val]
      have hSL_unit : IsUnit (SL j₀) := by
        have hSL_eq : SL j₀ = c j₀ • (1 : L →L[ℂ] L) := by
          ext ⟨x, hx⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          change S j₀ (a • v) = c j₀ • (a • v)
          rw [map_smul, show S j₀ v = c j₀ • v from hSv j₀, smul_comm]
        rw [hSL_eq]
        exact ⟨⟨c j₀ • 1, (c j₀)⁻¹ • 1,
          ContinuousLinearMap.ext fun x ↦ by
            change c j₀ • ((c j₀)⁻¹ • x) = x
            rw [smul_smul, mul_inv_cancel₀ hj₀, one_smul],
          ContinuousLinearMap.ext fun x ↦ by
            change (c j₀)⁻¹ • (c j₀ • x) = x
            rw [smul_smul, inv_mul_cancel₀ hj₀, one_smul]⟩, rfl⟩
      have hexL : Exact (koszulDiff SL) (koszulDiff SL) :=
        koszulDiff_exact_of_isUnit_coord hSL_comm hSL_unit
      have hW_ker : ¬ ∃ w : W, w ≠ 0 ∧ ∀ j, SW j w = 0 := by
        rintro ⟨w, hw0, hSW0⟩
        have hmemL : ∀ j, S j w.val ∈ L := fun j ↦ by
          have : S j w.val ∈ Wᗮ := W.orthogonalProjectionOnto_eq_zero_iff.mp (hSW0 j)
          rwa [Submodule.orthogonal_orthogonal] at this
        choose a ha using fun j ↦ Submodule.mem_span_singleton.mp (hmemL j)
        let w' : E := (w : E) - (a j₀ / c j₀) • v
        have hw'_ker : ∀ j, S j w' = 0 := fun j ↦ by
          have hcomm : S j (S j₀ w.val) = S j₀ (S j w.val) := DFunLike.congr_fun (hS j j₀).eq w.val
          rw [← ha j₀, ← ha j, map_smul, map_smul, show S j v = c j • v from hSv j,
            show S j₀ v = c j₀ • v from hSv j₀, smul_smul, smul_smul] at hcomm
          have hcoef : a j₀ * c j = a j * c j₀ :=
            smul_left_injective ℂ hv0 hcomm
          have ha_eq : a j = (a j₀ / c j₀) * c j := by
            rw [div_mul_eq_mul_div, hcoef, mul_div_cancel_right₀ _ hj₀]
          simp only [w', map_sub, map_smul, ← ha j, show S j v = c j • v from hSv j, smul_smul,
            ← ha_eq, sub_self]
        have hw'0 : w' = 0 := by by_contra hne; exact hker ⟨w', hne, hw'_ker⟩
        have hwL : (w : E) ∈ L := by
          have heq : (w : E) = (a j₀ / c j₀) • v := sub_eq_zero.mp hw'0
          rw [heq]; exact Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton v))
        have hbot : (w : E) ∈ L ⊓ Lᗮ := ⟨hwL, w.property⟩
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
        exact hw0 (Subtype.ext hbot)
      have hW_dim : Module.finrank ℂ W < n := by
        have hsum := L.finrank_add_finrank_orthogonal
        have hL1 : Module.finrank ℂ L = 1 := finrank_span_singleton hv0
        change Module.finrank ℂ Lᗮ < n
        omega
      have hexW : Exact (koszulDiff SW) (koszulDiff SW) :=
        ih (Module.finrank ℂ W) hW_dim SW rfl hSW_comm hW_ker
      let iL : KoszulSpace d L →L[ℂ] KoszulSpace d E :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ E)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.pi fun U ↦ L.subtypeL ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ L) U
      let iW : KoszulSpace d W →L[ℂ] KoszulSpace d E :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ E)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.pi fun U ↦ W.subtypeL ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ W) U
      let qL : KoszulSpace d E →L[ℂ] KoszulSpace d L :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ L)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.pi fun U ↦
            L.orthogonalProjectionOnto ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ E) U
      let qW : KoszulSpace d E →L[ℂ] KoszulSpace d W :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ W)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.pi fun U ↦
            W.orthogonalProjectionOnto ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ E) U
      have hqWiW : ∀ ψ, qW (iW ψ) = ψ := fun ψ ↦ by
        ext U; exact congr_arg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self _)
      have hqWL : ∀ φ, qW φ = 0 → iL (qL φ) = φ := fun φ h0 ↦ by
        ext U
        have hW0 : W.orthogonalProjectionOnto (φ.ofLp U) = 0 :=
          congr_fun (congr_arg WithLp.ofLp h0) U
        have hW0' : Lᗮ.starProjection (φ.ofLp U) = 0 := by
          change (W.orthogonalProjectionOnto (φ.ofLp U) : E) = 0
          rw [hW0, ZeroMemClass.coe_zero]
        have hsum := L.starProjection_add_starProjection_orthogonal (φ.ofLp U)
        rw [hW0', add_zero] at hsum
        exact hsum
      have hiLδ : ∀ ψ, iL (koszulDiff SL ψ) = koszulDiff S (iL ψ) := fun ψ ↦ by
        ext U; change L.subtype ((koszulDiff SL ψ).ofLp U) = (koszulDiff S (iL ψ)).ofLp U
        rw [show (koszulDiff SL ψ).ofLp U = koszulDiff SL ψ U from rfl,
          show (koszulDiff S (iL ψ)).ofLp U = koszulDiff S (iL ψ) U from rfl,
          koszulDiff_apply, koszulDiff_apply, map_sum]; rfl
      have hqWδ : ∀ φ, qW (koszulDiff S φ) = koszulDiff SW (qW φ) := fun φ ↦ by
        ext U; change (W.orthogonalProjectionOnto ((koszulDiff S φ).ofLp U) : E) =
          ((koszulDiff SW (qW φ)).ofLp U : E)
        rw [show (koszulDiff S φ).ofLp U = koszulDiff S φ U from rfl,
          show (koszulDiff SW (qW φ)).ofLp U = koszulDiff SW (qW φ) U from rfl,
          koszulDiff_apply, koszulDiff_apply, map_sum, Submodule.coe_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hSW_proj]; rfl
      refine fun φ ↦ ⟨fun hφ ↦ ?_,
        fun ⟨η, hη⟩ ↦ hη ▸ DFunLike.congr_fun (koszulDiff_sq_eq_zero hS) η⟩
      obtain ⟨ηW, hηW⟩ := (hexW (qW φ)).mp (by rw [← hqWδ, hφ, map_zero])
      let ψ₁ : KoszulSpace d E := φ - koszulDiff S (iW ηW)
      have hψ₁W : qW ψ₁ = 0 := by
        simp [ψ₁, map_sub, hqWδ, hqWiW, hηW]
      have hψ₁δ : koszulDiff S ψ₁ = 0 := by
        have hsq0 : koszulDiff S (koszulDiff S (iW ηW)) = 0 :=
          DFunLike.congr_fun (koszulDiff_sq_eq_zero hS) (iW ηW)
        simp only [ψ₁, map_sub, hφ, hsq0, sub_zero]
      have hqLδ : koszulDiff SL (qL ψ₁) = 0 := by
        have h1 : iL (koszulDiff SL (qL ψ₁)) = 0 := by
          rw [hiLδ, hqWL ψ₁ hψ₁W, hψ₁δ]
        ext U; exact congr_fun (congr_arg WithLp.ofLp h1) U
      obtain ⟨ηL, hηL⟩ := (hexL (qL ψ₁)).mp hqLδ
      refine ⟨iW ηW + iL ηL, ?_⟩
      rw [map_add, ← hiLδ, hηL, hqWL ψ₁ hψ₁W]
      simp [ψ₁]

/-- **Chō–Takaguchi Theorem** (1979): on a finite-dimensional complex inner product space, the
Taylor joint spectrum of a commuting tuple $T$ coincides with the set of its joint eigenvalues. -/
theorem taylorSpectrum_eq_jointEigenvalues_of_finiteDimensional {d : ℕ} [FiniteDimensional ℂ H]
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k)) :
    taylorSpectrum T = {μ : Fin d → ℂ | ∃ v : H, v ≠ 0 ∧ ∀ j, T j v = μ j • v} := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  ext μ
  refine ⟨fun hμ ↦ ?_, fun ⟨v, hv, heig⟩ ↦ mem_taylorSpectrum_of_jointEigenvector hT hv heig⟩
  by_contra hno
  have hker : ¬ ∃ v : H, v ≠ 0 ∧ ∀ j, (T j - μ j • 1) v = 0 := by
    rintro ⟨v, hv, h0⟩
    exact hno ⟨v, hv, fun j ↦ sub_eq_zero.mp (by simpa [sub_apply] using h0 j)⟩
  exact hμ (koszulDiff_exact_of_no_joint_kernel_aux (Module.finrank ℂ H)
    (fun j ↦ T j - μ j • 1) rfl (fun j k ↦ commute_sub_smul_one (hT j k) (μ j) (μ k)) hker)

/-- **Bhattacharyya's Theorem** (T. Bhattacharyya, 1996, Theorem 3.1): every nonzero point of the
Taylor joint spectrum of a commuting tuple of compact operators on a complex Hilbert space is a
joint eigenvalue. -/
theorem exists_jointEigenvector_of_mem_taylorSpectrum_of_isCompactOperator {d : ℕ} [CompleteSpace H]
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k))
    (hK : ∀ j, IsCompactOperator (T j)) {μ : Fin d → ℂ} (hμ : μ ∈ taylorSpectrum T)
    (hμ0 : μ ≠ 0) :
    ∃ v : H, v ≠ 0 ∧ ∀ j, T j v = μ j • v := by
  have hex_j₀ : ∃ j₀ : Fin d, μ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hμ0 (funext h)
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  obtain ⟨p, P, hP_idem, hP_comm, hP_range_ker⟩ :=
    IsCompactOperator.exists_projection_ker_range_pow_sub_smul (hK j₀) hj₀
  let f : H →L[ℂ] H := T j₀ - μ j₀ • 1
  have hRp : P.range = LinearMap.ker ((f : H →ₗ[ℂ] H) ^ p) := (hP_range_ker p le_rfl).1
  have hKp : P.ker = LinearMap.range ((f : H →ₗ[ℂ] H) ^ p) := (hP_range_ker p le_rfl).2
  have hRp1 : P.range = LinearMap.ker ((f : H →ₗ[ℂ] H) ^ (p + 1)) :=
    (hP_range_ker (p + 1) (Nat.le_succ p)).1
  have hKp1 : P.ker = LinearMap.range ((f : H →ₗ[ℂ] H) ^ (p + 1)) :=
    (hP_range_ker (p + 1) (Nat.le_succ p)).2
  have hcomm_fp : ∀ j,
      Commute ((T j - μ j • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ((f : H →ₗ[ℂ] H) ^ p) := fun j ↦ by
    have h1 : Commute ((T j - μ j • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) (f : H →ₗ[ℂ] H) := by
      ext x; exact DFunLike.congr_fun (commute_sub_smul_one (hT j j₀) (μ j) (μ j₀)).eq x
    exact h1.pow_right p
  have hM₁_inv : ∀ j, P.range ∈ Module.End.invtSubmodule ((T j - μ j • 1 : H →L[ℂ] H) :
      Module.End ℂ H) := fun j x hx ↦ by
    rw [hRp] at hx ⊢
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    rw [LinearMap.mem_ker] at hx
    have hcx : ((f : H →ₗ[ℂ] H) ^ p) ((T j - μ j • 1) x) =
        (T j - μ j • 1) (((f : H →ₗ[ℂ] H) ^ p) x) :=
      DFunLike.congr_fun (hcomm_fp j).symm.eq x
    change ((f : H →ₗ[ℂ] H) ^ p) ((T j - μ j • 1) x) = 0
    rw [hcx, hx, map_zero]
  have hM₂_inv : ∀ j, P.ker ∈ Module.End.invtSubmodule ((T j - μ j • 1 : H →L[ℂ] H) :
      Module.End ℂ H) := fun j x hx ↦ by
    rw [hKp] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(T j - μ j • 1) y, ?_⟩
    exact DFunLike.congr_fun (hcomm_fp j).symm.eq y
  let p₁ : H →L[ℂ] P.range := P.codRestrict P.range fun x ↦ ⟨x, rfl⟩
  let p₂ : H →L[ℂ] P.ker := (1 - P).codRestrict P.ker fun x ↦ by
    change P (x - P x) = 0
    rw [map_sub, show P (P x) = P x from DFunLike.congr_fun hP_idem.eq x, sub_self]
  have hp₁₁ : ∀ x : P.range, p₁ x = x := fun x ↦ Subtype.ext <| by
    obtain ⟨y, hy⟩ := x.property
    change P x.val = x.val; rw [← hy]; exact DFunLike.congr_fun hP_idem.eq y
  have hp₁₂ : ∀ x : P.ker, p₁ x = 0 := fun ⟨_, hx⟩ ↦ Subtype.ext hx
  have hp₂₁ : ∀ x : P.range, p₂ x = 0 := fun x ↦ Subtype.ext <| by
    obtain ⟨y, hy⟩ := x.property
    have hPP : P (P y) = P y := DFunLike.congr_fun hP_idem.eq y
    change (1 - P) x.val = 0
    rw [sub_apply, one_apply_eq_self, ← hy]
    change P y - P (P y) = 0
    rw [hPP, sub_self]
  have hp₂₂ : ∀ x : P.ker, p₂ x = x := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    change x - P x = x; rw [show P x = 0 from hx, sub_zero]
  have hsum_id : ∀ x : H, (p₁ x : H) + (p₂ x : H) = x := fun x ↦ by
    change P x + (x - P x) = x; abel
  have hKp_closed : IsClosed (P.ker : Set H) := P.isClosed_ker
  have : CompleteSpace P.ker := hKp_closed.completeSpace_coe
  have hf_unit_M₂ : IsUnit (f.restrict (p := P.ker) (q := P.ker) (hM₂_inv j₀)) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    refine ⟨injective_iff_map_eq_zero _ |>.mpr fun ⟨x, hx⟩ hfx ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hx0 : f x = 0 := congr_arg Subtype.val hfx
      rw [hKp] at hx; obtain ⟨z, rfl⟩ := hx
      have hzp1 : z ∈ LinearMap.ker ((f : H →ₗ[ℂ] H) ^ (p + 1)) := by
        rw [LinearMap.mem_ker, pow_succ']
        exact show f (((f : H →ₗ[ℂ] H) ^ p) z) = 0 from hx0
      rw [← hRp1, hRp, LinearMap.mem_ker] at hzp1; exact hzp1
    · rw [hKp1] at hy; obtain ⟨z, rfl⟩ := hy
      refine ⟨⟨((f : H →ₗ[ℂ] H) ^ p) z, hKp.symm ▸ ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
      change f (((f : H →ₗ[ℂ] H) ^ p) z) = ((f : H →ₗ[ℂ] H) ^ (p + 1)) z
      rw [pow_succ']; rfl
  have hM₂_exact : Exact (koszulDiff fun j ↦ (T j - μ j • 1).restrict (hM₂_inv j))
      (koszulDiff fun j ↦ (T j - μ j • 1).restrict (hM₂_inv j)) :=
    koszulDiff_exact_of_isUnit_coord
      (fun j k ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext <|
        DFunLike.congr_fun (commute_sub_smul_one (hT j k) (μ j) (μ k)).eq (x : H))
      (j₀ := j₀) hf_unit_M₂
  have hM₁_not_exact : ¬ Exact (koszulDiff fun j ↦ (T j - μ j • 1).restrict (hM₁_inv j))
      (koszulDiff fun j ↦ (T j - μ j • 1).restrict (hM₁_inv j)) := fun h1 ↦
    hμ ((koszulDiff_exact_directSum p₁ p₂ hp₁₁ hp₁₂ hp₂₁ hp₂₂ hsum_id hM₁_inv hM₂_inv).mpr
      ⟨h1, hM₂_exact⟩)
  have hf_fred : f.IsFredholm := by
    have hK' : IsCompactOperator ((μ j₀)⁻¹ • T j₀) := (hK j₀).smul (μ j₀)⁻¹
    have h1 : (1 - (μ j₀)⁻¹ • T j₀).IsFredholm := TauCeti.isFredholm_one_sub hK'
    have hfeq : f = (-μ j₀) • (1 - (μ j₀)⁻¹ • T j₀) := by
      ext x; simp [f, smul_sub, smul_smul, mul_inv_cancel₀ hj₀]; abel
    rw [hfeq]; exact h1.smul (neg_ne_zero.mpr hj₀)
  have hfp_fred : (f ^ p).IsFredholm := by
    have hpow_fred : ∀ n : ℕ, (f ^ n).IsFredholm := fun n ↦ by
      induction n with
      | zero => rw [pow_zero]; exact ContinuousLinearMap.IsFredholm.id
      | succ k ih => rw [pow_succ]; exact ih.comp hf_fred
    exact hpow_fred p
  have : FiniteDimensional ℂ P.range := by
    have hpow_lin : ∀ n : ℕ, ((f ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) = (f : H →ₗ[ℂ] H) ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ, ContinuousLinearMap.toLinearMap_mul, ih]
    have hker_eq : P.range = (f ^ p).ker := by rw [hRp, ← hpow_lin p]
    rw [hker_eq]; exact hfp_fred.finite_ker
  have h0_mem : (0 : Fin d → ℂ) ∈ taylorSpectrum
      (fun j ↦ (T j - μ j • 1).restrict (p := P.range) (q := P.range) (hM₁_inv j)) := by
    simpa [mem_taylorSpectrum_iff] using hM₁_not_exact
  have hM₁_comm : ∀ j k, Commute
      ((T j - μ j • 1).restrict (p := P.range) (q := P.range) (hM₁_inv j))
      ((T k - μ k • 1).restrict (p := P.range) (q := P.range) (hM₁_inv k)) := fun j k ↦
    ContinuousLinearMap.ext fun x ↦ Subtype.ext <|
      DFunLike.congr_fun (commute_sub_smul_one (hT j k) (μ j) (μ k)).eq (x : H)
  rw [taylorSpectrum_eq_jointEigenvalues_of_finiteDimensional
    (T := fun j ↦ (T j - μ j • 1).restrict (p := P.range) (q := P.range) (hM₁_inv j))
    hM₁_comm] at h0_mem
  obtain ⟨⟨v, hvP⟩, hv0, h0v⟩ := h0_mem
  refine ⟨v, fun h ↦ hv0 (Subtype.ext h), fun j ↦ ?_⟩
  have hj : (T j - μ j • 1) v = 0 := by
    have hsub := congr_arg Subtype.val (h0v j)
    rw [Pi.zero_apply, zero_smul, ZeroMemClass.coe_zero] at hsub
    exact hsub
  exact sub_eq_zero.mp (by simpa [sub_apply] using hj)

end FiniteDimAndCompact

section JointSpectralRadiusAndWitnesses

variable [CompleteSpace H]

/-- The **Euclidean joint spectral radius** $r(T) = \sup\{\|\mu\|_2 : \mu \in \sigma(T)\}$ of a
$d$-tuple of bounded operators $T$ on a complex Hilbert space $H$. -/
noncomputable def jointSpectralRadius {d : ℕ} (T : Fin d → H →L[ℂ] H) : ℝ :=
  sSup ((fun μ : Fin d → ℂ ↦ ‖WithLp.toLp 2 μ‖) '' taylorSpectrum T)

omit [CompleteSpace H] in
/-- Definition unfolding for `jointSpectralRadius`. -/
theorem jointSpectralRadius_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    jointSpectralRadius T =
      sSup ((fun μ : Fin d → ℂ ↦ ‖WithLp.toLp 2 μ‖) '' taylorSpectrum T) := by rfl

omit [CompleteSpace H] in
theorem jointSpectralRadius_nonneg {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    0 ≤ jointSpectralRadius T :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem norm_le_jointSpectralRadius_of_mem_taylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) {μ : Fin d → ℂ} (hμ : μ ∈ taylorSpectrum T) :
    ‖WithLp.toLp 2 μ‖ ≤ jointSpectralRadius T :=
  le_csSup ⟨‖vasilescuOp T‖, fun _ ⟨_, hν, hr⟩ ↦
      hr ▸ norm_toLp_le_norm_vasilescuOp_of_mem_taylorSpectrum hT hν⟩
    ⟨μ, hμ, rfl⟩

omit [CompleteSpace H] in
theorem jointSpectralRadius_eq_zero_of_taylorSpectrum_subset_zero {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hsub : taylorSpectrum T ⊆ {0}) :
    jointSpectralRadius T = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨μ, hμ, hr⟩ ↦ by
    have hμ0 : μ = 0 := hsub hμ; subst hμ0; rw [← hr]; simp) le_rfl)
    (jointSpectralRadius_nonneg T)

/-- On a nontrivial complex Hilbert space, a commuting tuple has `jointSpectralRadius T = 0` if
and only if `taylorSpectrum T = {0}`. -/
theorem jointSpectralRadius_eq_zero_iff {d : ℕ} [Nontrivial H] {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    jointSpectralRadius T = 0 ↔ taylorSpectrum T = {0} := by
  refine ⟨fun hr0 ↦ ?_, fun hspec ↦
    jointSpectralRadius_eq_zero_of_taylorSpectrum_subset_zero hspec.subset⟩
  have hsub : taylorSpectrum T ⊆ {0} := fun μ hμ ↦ by
    have hnorm : ‖WithLp.toLp 2 μ‖ ≤ 0 :=
      hr0 ▸ norm_le_jointSpectralRadius_of_mem_taylorSpectrum hT hμ
    have h0 : WithLp.toLp 2 μ = 0 := norm_le_zero_iff.mp hnorm
    exact Set.mem_singleton_iff.mpr (WithLp.toLp_injective 2 h0)
  obtain ⟨μ, hμ⟩ := nonempty_taylorSpectrum hT
  have hμ0 : μ = 0 := hsub hμ
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hμ0 ▸ hμ))

/-- For a single operator ($d = 1$) on a nontrivial complex Hilbert space, the joint spectral
radius agrees with the classical real-valued spectral radius `(spectralRadius ℂ (T 0)).toReal`. -/
theorem jointSpectralRadius_fin_one [Nontrivial H] (T : Fin 1 → H →L[ℂ] H) :
    jointSpectralRadius T = (spectralRadius ℂ (T 0)).toReal := by
  have hne : (spectrum ℂ (T 0)).Nonempty := spectrum.nonempty (T 0)
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
  have hset : (fun μ : Fin 1 → ℂ ↦ ‖WithLp.toLp 2 μ‖) '' taylorSpectrum T =
      (fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (T 0) := by
    rw [taylorSpectrum_fin_one]
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨μ, hμ, hr⟩ ↦ ⟨μ 0, hμ, by
      simpa [PiLp.norm_eq_of_L2, Real.sqrt_sq (norm_nonneg _)] using hr⟩,
      fun ⟨z, hz, hr⟩ ↦ ⟨fun _ ↦ z, hz, by
        simpa [PiLp.norm_eq_of_L2, Real.sqrt_sq (norm_nonneg _)] using hr⟩⟩
  rw [jointSpectralRadius_def, hset]
  have htoReal : (spectralRadius ℂ (T 0)).toReal = ‖z₀‖ := by
    rw [← hz₀_eq]; rfl
  rw [htoReal]
  refine le_antisymm (Real.sSup_le (fun _ ⟨z, hz, hr⟩ ↦ ?_) (norm_nonneg z₀))
    (le_csSup ⟨‖T 0‖, fun _ ⟨z, hz, hr⟩ ↦ hr ▸ spectrum.norm_le_norm_of_mem hz⟩ ⟨z₀, hz₀, rfl⟩)
  rw [← hr]
  have hle : ‖z‖ₑ ≤ ‖z₀‖ₑ := by
    rw [hz₀_eq, spectralRadius_eq_of_unital]; exact le_biSup (fun k : ℂ ↦ ‖k‖ₑ) hz
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe] at hle
  dsimp only; exact_mod_cast hle

/-- The Taylor joint spectrum of a scalar tuple $(c_1 I, \dots, c_d I)$ on a nontrivial complex
Hilbert space is the singleton $\{c\}$. -/
theorem taylorSpectrum_smul_one {d : ℕ} [Nontrivial H] (c : Fin d → ℂ) :
    taylorSpectrum (fun j ↦ c j • (1 : H →L[ℂ] H)) = {c} := by
  have hcomm : ∀ j k : Fin d, Commute (c j • (1 : H →L[ℂ] H)) (c k • (1 : H →L[ℂ] H)) :=
    fun j k ↦ (Commute.one_right _).smul_left (c j) |>.smul_right (c k)
  ext μ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hμ
    by_contra hne
    have hpos : 0 < ∑ j : Fin d, ‖c j - μ j‖ ^ 2 := by
      have hex : ∃ j, c j - μ j ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext fun j ↦ (sub_eq_zero.mp (h j)).symm)
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖c j - μ j‖) (Finset.mem_univ j₀))
    have hfun : (fun j ↦ c j • (1 : H →L[ℂ] H) - μ j • 1) =
        fun j ↦ (c j - μ j) • (1 : H →L[ℂ] H) := by ext j x; simp [sub_smul]
    let A := vasilescuOp (fun j ↦ (c j - μ j) • (1 : H →L[ℂ] H))
    let r2 : ℝ := ∑ j : Fin d, ‖c j - μ j‖ ^ 2
    have hAsq : A * A = (r2 : ℂ) • 1 := by
      have := vasilescuOp_smul_one_sq (H := H) (fun j ↦ c j - μ j)
      rw [sq] at this; rw [this]; dsimp only [r2]; push_cast; rfl
    have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hunit : IsUnit A := ⟨⟨A, (r2 : ℂ)⁻¹ • A,
      by rw [mul_smul_comm, hAsq, smul_smul, inv_mul_cancel₀ hr2C, one_smul],
      by rw [smul_mul_assoc, hAsq, smul_smul, inv_mul_cancel₀ hr2C, one_smul]⟩, rfl⟩
    exact (mem_taylorSpectrum_iff_not_isUnit_vasilescuOp hcomm).mp hμ (hfun ▸ hunit)
  · rintro rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    exact mem_taylorSpectrum_of_jointEigenvector hcomm hv fun j ↦ rfl

/-- The Euclidean joint spectral radius of a scalar operator tuple $(c_1 I, \dots, c_d I)$ on any
nontrivial complex Hilbert space equals $\|c\|_2$. -/
theorem jointSpectralRadius_smul_one {d : ℕ} [Nontrivial H] (c : Fin d → ℂ) :
    jointSpectralRadius (fun j ↦ c j • (1 : H →L[ℂ] H)) = ‖WithLp.toLp 2 c‖ := by
  rw [jointSpectralRadius_def, taylorSpectrum_smul_one, Set.image_singleton, csSup_singleton]

/-- Concrete `Fin 2` witness: the scalar operator pair $(c_1 I, c_2 I)$ on any nontrivial complex
Hilbert space has Taylor spectrum $\{![c_1, c_2]\}$. -/
theorem taylorSpectrum_fin_two_smul_one [Nontrivial H] (c₁ c₂ : ℂ) :
    taylorSpectrum (fun j : Fin 2 ↦ ![c₁, c₂] j • (1 : H →L[ℂ] H)) = {![c₁, c₂]} :=
  taylorSpectrum_smul_one ![c₁, c₂]

/-- Concrete `Fin 2` witness: the joint spectral radius of the scalar operator pair
$(c_1 I, c_2 I)$ on any nontrivial complex Hilbert space is $\sqrt{\|c_1\|^2 + \|c_2\|^2}$. -/
theorem jointSpectralRadius_fin_two_smul_one [Nontrivial H] (c₁ c₂ : ℂ) :
    jointSpectralRadius (fun j : Fin 2 ↦ ![c₁, c₂] j • (1 : H →L[ℂ] H)) =
      √(‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
  rw [jointSpectralRadius_smul_one, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  rfl

end JointSpectralRadiusAndWitnesses

end TaylorSpectrum

end ContinuousLinearMap
