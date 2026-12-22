module

public import PaperLib.Analysis.InnerProductSpace.EssentialNumericalRange.Basic
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic

import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum

/-!
# Spectral Theory of the Essential Numerical Range and Infinite-Rank Scalar Compressions

This module links the essential numerical range `ContinuousLinearMap.essentialNumericalRange` to
the Fredholm essential spectrum `ContinuousLinearMap.essentialSpectrum`, proves the exact
self-adjoint identification with the convex hull of the essential spectrum, establishes exact
realization of interior points in every closed finite-codimension subspace, constructs infinite-rank
scalar compressions (and two-scalar-block orthogonal decompositions for self-adjoint operators),
and supplies concrete witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

- `ContinuousLinearMap.essentialSpectrum_subset_essentialNumericalRange`,
  `ContinuousLinearMap.convexHull_essentialSpectrum_subset_essentialNumericalRange`: inclusion of
  the essential spectrum and its convex hull in $W_e(T)$.
- `IsSelfAdjoint.essentialNumericalRange_eq_Icc`,
  `IsSelfAdjoint.essentialNumericalRange_eq_convexHull_essentialSpectrum`,
  `IsSelfAdjoint.ofReal_preimage_essentialNumericalRange_eq_Icc`,
  `IsSelfAdjoint.convexHull_realEssentialSpectrum_eq_Icc`,
  `IsSelfAdjoint.interior_convexHull_realEssentialSpectrum_eq_Ioo`: self-adjoint identity
  $W_e(T) = [\mathrm{essentialInf}(T), \mathrm{essentialSup}(T)] = \mathrm{conv}(\sigma_e(T))$ and
  its relative interior.
- `ContinuousLinearMap.exists_unit_mem_inner_eq_of_mem_interior_essentialNumericalRange`,
  `IsSelfAdjoint.exists_unit_mem_inner_eq_of_lt_essentialSup`,
  `IsSelfAdjoint.exists_unit_mem_inner_eq_of_mem_interior_realEssentialNumericalRange`: exact
  realization of interior points (and self-adjoint relative interior points) inside any closed
  finite-codimension subspace.
- `ContinuousLinearMap.exists_orthonormal_mem_inner_eq_of_mem_interior_essentialNumericalRange`,
  `ContinuousLinearMap.exists_infiniteRank_scalar_compression_of_mem_interior`,
  `ContinuousLinearMap.exists_infiniteRank_scalar_compression`,
  `IsSelfAdjoint.exists_infiniteRank_scalar_compression`,
  `IsSelfAdjoint.exists_twoScalarBlock_of_Icc_subset_interior`: infinite-rank scalar compressions
  and self-adjoint two-scalar-block decompositions.
- `ContinuousLinearMap.exists_infiniteRank_zero_compression_quadCycleL2`,
  `ContinuousLinearMap.altSignSeq`, `ContinuousLinearMap.altSignOp`,
  `ContinuousLinearMap.isSelfAdjoint_altSignOp`,
  `ContinuousLinearMap.realEssentialSpectrum_altSignOp`,
  `ContinuousLinearMap.essentialInf_altSignOp`, `ContinuousLinearMap.essentialSup_altSignOp`,
  `ContinuousLinearMap.essentialNumericalRange_altSignOp`: concrete witnesses on
  $\ell^2(\mathbb{N}, \mathbb{C})$.

## References

* Vladimir Müller, Yuri Tomilov, *On regularity of compressions and diagonals of operator
  functions*, arXiv:2512.15467 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology ENNReal lp

/-! ### Auxiliary Subspace, Fredholm, and Algebraic Helpers -/

section SpectralHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma finiteDimensional_quotient_inf {M N : Submodule ℂ H}
    [FiniteDimensional ℂ (H ⧸ M)] [FiniteDimensional ℂ (H ⧸ N)] :
    FiniteDimensional ℂ (H ⧸ (M ⊓ N)) := by
  let f : H →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := M.mkQ.prod N.mkQ
  have hker : LinearMap.ker f = M ⊓ N := by ext x; simp [f]
  let g : (H ⧸ (M ⊓ N)) →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := Submodule.liftQ (M ⊓ N) f (by rw [← hker])
  exact FiniteDimensional.of_injective g <| by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]

private lemma finiteDimensional_quotient_orthogonal_of_finiteDimensional
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (H ⧸ Fᗮ) := by
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  exact (Submodule.quotientEquivOfIsCompl Fᗮ F F.isCompl_orthogonal.symm).symm.finiteDimensional

/-- If two continuous sesquilinear forms `⟪x, T y⟫_ℂ` and `lam * ⟪x, y⟫_ℂ` agree on all pairs from
a generating set `s`, they agree on all pairs from `(Submodule.span ℂ s).topologicalClosure`. -/
private lemma inner_eq_smul_on_topologicalClosure (T : H →L[ℂ] H) (lam : ℂ) {s : Set H}
    (hs : ∀ x ∈ s, ∀ y ∈ s, ⟪x, T y⟫_ℂ = lam * ⟪x, y⟫_ℂ) :
    ∀ x ∈ (Submodule.span ℂ s).topologicalClosure, ∀ y ∈ (Submodule.span ℂ s).topologicalClosure,
      ⟪x, T y⟫_ℂ = lam * ⟪x, y⟫_ℂ := by
  have hspan_right : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, ⟪x, T y⟫_ℂ = lam * ⟪x, y⟫_ℂ :=
    fun x hx y hy ↦ Submodule.span_induction (fun z hz ↦ hs x hx z hz) (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add, inner_add_right, inner_add_right, hu, hv, mul_add])
      (fun c u _ hu ↦ by rw [map_smul, inner_smul_right, inner_smul_right, hu]; ring) hy
  have hspan : ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, ⟪x, T y⟫_ℂ = lam * ⟪x, y⟫_ℂ :=
    fun x hx y hy ↦ Submodule.span_induction (fun z hz ↦ hspan_right z hz y hy) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, inner_add_left, hu, hv, mul_add])
      (fun c u _ hu ↦ by rw [inner_smul_left, inner_smul_left, hu]; ring) hx
  have hcl_left : ∀ x ∈ (Submodule.span ℂ s).topologicalClosure, ∀ y ∈ Submodule.span ℂ s,
      ⟪x, T y⟫_ℂ = lam * ⟪x, y⟫_ℂ := fun x hx y hy ↦
    closure_minimal (fun u hu ↦ hspan u hu y hy)
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_const.mul (continuous_id.inner continuous_const))) hx
  intro x hx y hy
  exact closure_minimal (fun v hv ↦ hcl_left x hx v hv)
    (isClosed_eq (continuous_const.inner T.continuous)
      (continuous_const.mul (continuous_const.inner continuous_id))) hy

/-- Vanishing of `⟪x, T y⟫_ℂ` on `s₁ × s₂` extends to the product of their closed spans. -/
private lemma inner_eq_zero_on_topologicalClosure (T : H →L[ℂ] H) {s₁ s₂ : Set H}
    (hs : ∀ x ∈ s₁, ∀ y ∈ s₂, ⟪x, T y⟫_ℂ = 0) :
    ∀ x ∈ (Submodule.span ℂ s₁).topologicalClosure,
      ∀ y ∈ (Submodule.span ℂ s₂).topologicalClosure, ⟪x, T y⟫_ℂ = 0 := by
  have hspan_right : ∀ x ∈ s₁, ∀ y ∈ Submodule.span ℂ s₂, ⟪x, T y⟫_ℂ = 0 := fun x hx y hy ↦
    Submodule.span_induction (fun z hz ↦ hs x hx z hz) (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add, inner_add_right, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [map_smul, inner_smul_right, hu, mul_zero]) hy
  have hspan : ∀ x ∈ Submodule.span ℂ s₁, ∀ y ∈ Submodule.span ℂ s₂, ⟪x, T y⟫_ℂ = 0 :=
    fun x hx y hy ↦ Submodule.span_induction (fun z hz ↦ hspan_right z hz y hy) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hx
  have hcl_left : ∀ x ∈ (Submodule.span ℂ s₁).topologicalClosure, ∀ y ∈ Submodule.span ℂ s₂,
      ⟪x, T y⟫_ℂ = 0 := fun x hx y hy ↦
    closure_minimal (fun u hu ↦ hspan u hu y hy)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hx
  intro x hx y hy
  exact closure_minimal (fun v hv ↦ hcl_left x hx v hv)
    (isClosed_eq (continuous_const.inner T.continuous) continuous_const) hy

/-- Explicit 2D triangle convex-combination solver: if `z₀, z₁, z₂ : ℂ` lie within `r / 16` of
`lam + r`, `lam - r/2 + i·r/2`, `lam - r/2 - i·r/2` (`r > 0`), then `lam` is a convex combination
of `z₀, z₁, z₂`. -/
private lemma exists_convex_comb_three_of_perturbed_triangle {lam z₀ z₁ z₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (h₀ : ‖z₀ - (lam + (r : ℂ))‖ < r / 16)
    (h₁ : ‖z₁ - (lam + (-(r / 2) : ℝ) + ((r / 2 : ℝ) : ℂ) * Complex.I)‖ < r / 16)
    (h₂ : ‖z₂ - (lam + (-(r / 2) : ℝ) - ((r / 2 : ℝ) : ℂ) * Complex.I)‖ < r / 16) :
    ∃ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₀ + t₁ + t₂ = 1 ∧
      (t₀ : ℂ) * z₀ + (t₁ : ℂ) * z₁ + (t₂ : ℂ) * z₂ = lam := by
  let d₀ := z₀ - lam
  let d₁ := z₁ - lam
  let d₂ := z₂ - lam
  have hd₀re : |d₀.re - r| < r / 16 := by
    simpa [d₀, sub_sub] using (Complex.abs_re_le_norm _).trans_lt h₀
  have hd₀im : |d₀.im| < r / 16 := by
    simpa [d₀, sub_sub] using (Complex.abs_im_le_norm _).trans_lt h₀
  have hd₁re : |d₁.re + r / 2| < r / 16 := by
    simpa [d₁, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      (Complex.abs_re_le_norm _).trans_lt h₁
  have hd₁im : |d₁.im - r / 2| < r / 16 := by
    simpa [d₁, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      (Complex.abs_im_le_norm _).trans_lt h₁
  have hd₂re : |d₂.re + r / 2| < r / 16 := by
    simpa [d₂, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      (Complex.abs_re_le_norm _).trans_lt h₂
  have hd₂im : |d₂.im + r / 2| < r / 16 := by
    simpa [d₂, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      (Complex.abs_im_le_norm _).trans_lt h₂
  obtain ⟨h0rl, h0ru⟩ := abs_lt.mp hd₀re
  obtain ⟨h0il, h0iu⟩ := abs_lt.mp hd₀im
  obtain ⟨h1rl, h1ru⟩ := abs_lt.mp hd₁re
  obtain ⟨h1il, h1iu⟩ := abs_lt.mp hd₁im
  obtain ⟨h2rl, h2ru⟩ := abs_lt.mp hd₂re
  obtain ⟨h2il, h2iu⟩ := abs_lt.mp hd₂im
  let a₀ : ℝ := d₁.re * d₂.im - d₁.im * d₂.re
  let a₁ : ℝ := d₂.re * d₀.im - d₂.im * d₀.re
  let a₂ : ℝ := d₀.re * d₁.im - d₀.im * d₁.re
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; nlinarith
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; nlinarith
  have ha₂ : 0 < a₂ := by dsimp only [a₂]; nlinarith
  let s : ℝ := a₀ + a₁ + a₂
  have hs : 0 < s := by linarith
  refine ⟨a₀ / s, a₁ / s, a₂ / s, by positivity, by positivity, by positivity, by
    field_simp [hs.ne']; ring, ?_⟩
  have hre : a₀ * d₀.re + a₁ * d₁.re + a₂ * d₂.re = 0 := by dsimp only [a₀, a₁, a₂]; ring
  have him : a₀ * d₀.im + a₁ * d₁.im + a₂ * d₂.im = 0 := by dsimp only [a₀, a₁, a₂]; ring
  have hcomb : ((a₀ / s : ℝ) : ℂ) * d₀ + ((a₁ / s : ℝ) : ℂ) * d₁ + ((a₂ / s : ℝ) : ℂ) * d₂ = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero]
      linear_combination (1 / s) * hre
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero]
      linear_combination (1 / s) * him
  have hsum_c : ((a₀ / s : ℝ) : ℂ) + ((a₁ / s : ℝ) : ℂ) + ((a₂ / s : ℝ) : ℂ) = 1 := by
    norm_cast; field_simp [hs.ne']; ring
  have hsub : ((a₀ / s : ℝ) : ℂ) * z₀ + ((a₁ / s : ℝ) : ℂ) * z₁ +
      ((a₂ / s : ℝ) : ℂ) * z₂ - lam = 0 := by
    have h1 : ((a₀ / s : ℝ) : ℂ) * z₀ + ((a₁ / s : ℝ) : ℂ) * z₁ + ((a₂ / s : ℝ) : ℂ) * z₂ -
        (((a₀ / s : ℝ) : ℂ) + ((a₁ / s : ℝ) : ℂ) + ((a₂ / s : ℝ) : ℂ)) * lam =
        ((a₀ / s : ℝ) : ℂ) * d₀ + ((a₁ / s : ℝ) : ℂ) * d₁ + ((a₂ / s : ℝ) : ℂ) * d₂ := by
      simp only [d₀, d₁, d₂]; ring
    rw [hsum_c, one_mul] at h1
    exact h1.trans hcomb
  exact sub_eq_zero.mp hsub

variable [CompleteSpace H]

/-- If `S : H →L[ℂ] H` is bounded below on a closed finite-codimension subspace `M`, then `S` has
finite-dimensional kernel and closed range. -/
private lemma finiteDimensional_ker_and_isClosed_range_of_bounded_below
    (S : H →L[ℂ] H) {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)]
    {c : ℝ} (hc : 0 < c) (hbd : ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖) :
    FiniteDimensional ℂ (LinearMap.ker (S : H →ₗ[ℂ] H)) ∧
      IsClosed (LinearMap.range (S : H →ₗ[ℂ] H) : Set H) := by
  have hker_inf : LinearMap.ker (S : H →ₗ[ℂ] H) ⊓ M = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxker, hxM⟩
    have h0 : S x = 0 := hxker
    have hle : c * ‖x‖ ≤ 0 := by simpa [h0] using hbd x hxM
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hc)
  have hker_fin : FiniteDimensional ℂ (LinearMap.ker (S : H →ₗ[ℂ] H)) := by
    let φ : LinearMap.ker (S : H →ₗ[ℂ] H) →ₗ[ℂ] (H ⧸ M) := M.mkQ.comp (Submodule.subtype _)
    refine FiniteDimensional.of_injective φ ?_
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxM : (x : H) ∈ M := (Submodule.Quotient.mk_eq_zero M).mp hx
    have hxbot : (x : H) ∈ LinearMap.ker (S : H →ₗ[ℂ] H) ⊓ M := ⟨x.property, hxM⟩
    rw [hker_inf] at hxbot
    exact Subtype.ext hxbot
  have hSM_closed : IsClosed ((M.map (S : H →ₗ[ℂ] H)) : Set H) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨u, huM, hulim⟩ := mem_closure_iff_seq_limit.mp hy
    choose v hvM huv using huM
    have hv_cauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hulim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff := hbd (v m - v n) (M.sub_mem (hvM m) (hvM n))
      have huv' : ∀ k, S (v k) = u k := huv
      have hSdiff : S (v m - v n) = u m - u n := by rw [map_sub, huv' m, huv' n]
      rw [hSdiff, ← dist_eq_norm (v m) (v n), ← dist_eq_norm (u m) (u n)] at hdiff
      have hmul : c * dist (v m) (v n) < c * ε := lt_of_le_of_lt hdiff (hN m hm n hn)
      exact lt_of_mul_lt_mul_left hmul hc.le
    obtain ⟨x, hxM, hlim⟩ := cauchySeq_tendsto_of_isComplete hM.isComplete hvM hv_cauchy
    have hSx : Filter.Tendsto u Filter.atTop (nhds (S x)) :=
      (S.continuous.continuousAt.tendsto.comp hlim).congr fun n ↦ huv n
    rw [tendsto_nhds_unique hulim hSx]
    exact ⟨x, hxM, rfl⟩
  exact ⟨hker_fin,
    LinearMap.isClosed_range_of_isClosed_map_of_finiteDimensional_quotient (s := M) hSM_closed⟩

/-- If `S : H →L[ℂ] H` is not bounded below on any closed finite-codimension subspace, then `0`
belongs to `S.essentialNumericalRange`. -/
private lemma zero_mem_essentialNumericalRange_of_not_bounded_below (S : H →L[ℂ] H)
    (hnb : ∀ (M : Submodule ℂ H), IsClosed (M : Set H) → FiniteDimensional ℂ (H ⧸ M) →
      ∀ c > 0, ∃ x ∈ M, ‖S x‖ < c * ‖x‖) :
    (0 : ℂ) ∈ S.essentialNumericalRange := by
  rw [ContinuousLinearMap.mem_essentialNumericalRange_iff_forall_finiteCodim]
  intro ε hε M hM hMcodim
  obtain ⟨v, hvM, hvlt⟩ := hnb M hM hMcodim ε hε
  have hv0 : v ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero, mul_zero] at hvlt; exact lt_irrefl 0 hvlt
  let x : H := ((‖v‖ : ℂ)⁻¹) • v
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  refine ⟨x, M.smul_mem _ hvM, hx1, ?_⟩
  rw [sub_zero]
  have hSx : ‖S x‖ < ε := by
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hv0)).mpr (by linarith)
  calc ‖⟪x, S x⟫_ℂ‖ ≤ ‖x‖ * ‖S x‖ := norm_inner_le_norm x (S x)
    _ = ‖S x‖ := by rw [hx1, one_mul]
    _ < ε := hSx

/-- Recursive builder for a sequence `e : ℕ → H` inside `M` satisfying orthogonality to previous
`e_k, T e_k, T† e_k` and a diagonal property `P n (e n)`. -/
private noncomputable def diagOrthoStepSeq (T : H →L[ℂ] H) (M : Submodule ℂ H)
    {P : ℕ → H → Prop}
    (step : ∀ (n : ℕ) (N : Submodule ℂ H), IsClosed (N : Set H) → FiniteDimensional ℂ (H ⧸ N) →
      N ≤ M → ∃ x ∈ N, ‖x‖ = 1 ∧ P n x)
    (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    (n : ℕ) → {f : Fin n → H // (∀ i : Fin n, f i ∈ M) ∧ Orthonormal ℂ f ∧
      (∀ i j : Fin n, i ≠ j → ⟪f i, T (f j)⟫_ℂ = 0) ∧ ∀ i : Fin n, P i (f i)}
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1 =>
    let prev := diagOrthoStepSeq T M step hM n
    let S : Set H := Set.range prev.val ∪ Set.range (T ∘ prev.val) ∪
      Set.range (ContinuousLinearMap.adjoint T ∘ prev.val)
    let F : Submodule ℂ H := Submodule.span ℂ S
    have hSfin : S.Finite :=
      ((Set.finite_range prev.val).union (Set.finite_range _)).union (Set.finite_range _)
    have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ hSfin
    have : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
      finiteDimensional_quotient_orthogonal_of_finiteDimensional F
    have hNFcodim : FiniteDimensional ℂ (H ⧸ (M ⊓ Fᗮ)) := finiteDimensional_quotient_inf
    let hch := step n (M ⊓ Fᗮ) (hM.inter F.isClosed_orthogonal) hNFcodim inf_le_left
    let x := Classical.choose hch
    have hx := Classical.choose_spec hch
    have hxM : x ∈ M := hx.1.1
    have hx1 : ‖x‖ = 1 := hx.2.1
    have hxP : P n x := hx.2.2
    have hx_orth : ∀ i : Fin n, ⟪prev.val i, x⟫_ℂ = 0 := fun i ↦
      hx.1.2 (prev.val i) (Submodule.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
    have hx_Torth : ∀ i : Fin n, ⟪T (prev.val i), x⟫_ℂ = 0 := fun i ↦
      hx.1.2 (T (prev.val i)) (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    have hx_adjorth : ∀ i : Fin n, ⟪ContinuousLinearMap.adjoint T (prev.val i), x⟫_ℂ = 0 := fun i ↦
      hx.1.2 (ContinuousLinearMap.adjoint T (prev.val i)) (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
    ⟨Fin.snoc prev.val x, by
      refine ⟨fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hxM)
          (fun i' ↦ by simpa [Fin.snoc_castSucc] using prev.property.1 i') i,
        orthonormal_iff_ite.mpr fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, ↓reduceIte, inner_self_eq_norm_sq_to_K]
          rw [hx1]; norm_num
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
          rw [← inner_conj_symm, hx_orth j', map_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
          exact hx_orth i'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact orthonormal_iff_ite.mp prev.property.2.1 i' j'
      · revert hij
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hij; exact absurd rfl hij
        · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [← inner_conj_symm, hx_Torth j', map_zero]
        · intro _; simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [← ContinuousLinearMap.adjoint_inner_left]
          exact hx_adjorth i'
        · intro hij; simp only [Fin.snoc_castSucc]
          exact prev.property.2.2.1 i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [Fin.snoc_last] using hxP
        · simpa [Fin.snoc_castSucc, Fin.val_castSucc] using prev.property.2.2.2 i'⟩

/-- Extract an infinite orthonormal sequence `e : ℕ → H` in `M` with `⟪e i, T (e j)⟫_ℂ = 0` for
`i ≠ j` and `P n (e n)` for all `n`. -/
private lemma exists_diagOrtho_nat (T : H →L[ℂ] H) {M : Submodule ℂ H}
    (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)]
    {P : ℕ → H → Prop}
    (step : ∀ (n : ℕ) (N : Submodule ℂ H), IsClosed (N : Set H) → FiniteDimensional ℂ (H ⧸ N) →
      N ≤ M → ∃ x ∈ N, ‖x‖ = 1 ∧ P n x) :
    ∃ e : ℕ → H, (∀ n, e n ∈ M) ∧ Orthonormal ℂ e ∧
      (∀ i j, i ≠ j → ⟪e i, T (e j)⟫_ℂ = 0) ∧ ∀ n, P n (e n) := by
  have hcompat : ∀ (n : ℕ) (i : Fin n),
      (diagOrthoStepSeq T M step hM (n + 1)).val i.castSucc =
          (diagOrthoStepSeq T M step hM n).val i :=
    fun _ _ ↦ by simp [diagOrthoStepSeq, Fin.snoc_castSucc]
  have hle : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin m),
      (diagOrthoStepSeq T M step hM n).val (Fin.castLE h i) =
          (diagOrthoStepSeq T M step hM m).val i :=
    fun {m n} h ↦ by
      induction h with
      | refl => intro i; rfl
      | @step k hk ih =>
        intro i; simpa [Fin.castLE_succ] using (hcompat k (Fin.castLE hk i)).trans (ih i)
  refine ⟨fun n ↦ (diagOrthoStepSeq T M step hM (n + 1)).val (Fin.last n),
    fun n ↦ (diagOrthoStepSeq T M step hM (n + 1)).property.1 (Fin.last n),
    orthonormal_iff_ite.mpr fun i j ↦ ?_, fun i j hij ↦ ?_,
    fun n ↦ (diagOrthoStepSeq T M step hM (n + 1)).property.2.2.2 (Fin.last n)⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hi : (diagOrthoStepSeq T M step hM (j + 1)).val ⟨i, Nat.lt_succ_of_lt hlt⟩ =
          (diagOrthoStepSeq T M step hM (i + 1)).val (Fin.last i) :=
        hle (Nat.succ_le_succ hlt.le) (Fin.last i)
      rw [← hi, orthonormal_iff_ite.mp (diagOrthoStepSeq T M step hM (j + 1)).property.2.1
        ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j)]
      simp [Fin.ext_iff, hlt.ne]
    · rw [orthonormal_iff_ite.mp (diagOrthoStepSeq T M step hM (i + 1)).property.2.1
        (Fin.last i) (Fin.last i)]
      simp
    · have hj : (diagOrthoStepSeq T M step hM (i + 1)).val ⟨j, Nat.lt_succ_of_lt hgt⟩ =
          (diagOrthoStepSeq T M step hM (j + 1)).val (Fin.last j) :=
        hle (Nat.succ_le_succ hgt.le) (Fin.last j)
      rw [← hj, orthonormal_iff_ite.mp (diagOrthoStepSeq T M step hM (i + 1)).property.2.1
        (Fin.last i) ⟨j, Nat.lt_succ_of_lt hgt⟩]
      simp [Fin.ext_iff, hgt.ne']
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi : (diagOrthoStepSeq T M step hM (j + 1)).val ⟨i, Nat.lt_succ_of_lt hlt⟩ =
          (diagOrthoStepSeq T M step hM (i + 1)).val (Fin.last i) :=
        hle (Nat.succ_le_succ hlt.le) (Fin.last i)
      dsimp only
      rw [← hi]
      exact (diagOrthoStepSeq T M step hM (j +
          1)).property.2.2.1 ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j)
        (by simp [Fin.ext_iff, hlt.ne])
    · have hj : (diagOrthoStepSeq T M step hM (i + 1)).val ⟨j, Nat.lt_succ_of_lt hgt⟩ =
          (diagOrthoStepSeq T M step hM (j + 1)).val (Fin.last j) :=
        hle (Nat.succ_le_succ hgt.le) (Fin.last j)
      dsimp only
      rw [← hj]
      exact (diagOrthoStepSeq T M step hM (i +
          1)).property.2.2.1 (Fin.last i) ⟨j, Nat.lt_succ_of_lt hgt⟩
        (by simp [Fin.ext_iff, hgt.ne'])

end SpectralHelpers

/-! ### Essential Spectrum and the Essential Numerical Range -/

namespace ContinuousLinearMap

section EssentialSpectrumInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fredholm essential spectrum is contained in the essential numerical range:
`essentialSpectrum ℂ T ⊆ T.essentialNumericalRange`. -/
theorem essentialSpectrum_subset_essentialNumericalRange (T : H →L[ℂ] H) :
    essentialSpectrum ℂ T ⊆ T.essentialNumericalRange := by
  intro lam hlam
  rw [mem_essentialSpectrum_iff] at hlam
  set S : H →L[ℂ] H := T - lam • (1 : H →L[ℂ] H)
  have hnot_both : ¬ ((∃ (M : Submodule ℂ H), IsClosed (M : Set H) ∧ FiniteDimensional ℂ (H ⧸ M) ∧
        ∃ c > 0, ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖) ∧
      (∃ (N : Submodule ℂ H), IsClosed (N : Set H) ∧ FiniteDimensional ℂ (H ⧸ N) ∧
        ∃ d > 0, ∀ x ∈ N, d * ‖x‖ ≤ ‖adjoint S x‖)) := by
    rintro ⟨⟨M, hM, hMcodim, c, hc, hbdS⟩, ⟨N, hN, hNcodim, d, hd, hbdSadj⟩⟩
    obtain ⟨hkerS, hclS⟩ :=
      finiteDimensional_ker_and_isClosed_range_of_bounded_below S hM hc hbdS
    obtain ⟨hkerSadj, -⟩ :=
      finiteDimensional_ker_and_isClosed_range_of_bounded_below (adjoint S) hN hd hbdSadj
    have hrange_orth : (LinearMap.range (S : H →ₗ[ℂ] H))ᗮ =
        LinearMap.ker (adjoint S : H →ₗ[ℂ] H) := S.orthogonal_range
    have : CompleteSpace (LinearMap.range (S : H →ₗ[ℂ] H)) := hclS.completeSpace_coe
    have : (LinearMap.range (S : H →ₗ[ℂ] H)).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have hcokerS : FiniteDimensional ℂ (H ⧸ LinearMap.range (S : H →ₗ[ℂ] H)) := by
      have : FiniteDimensional ℂ (LinearMap.range (S : H →ₗ[ℂ] H))ᗮ := hrange_orth ▸ hkerSadj
      exact (Submodule.quotientEquivOfIsCompl _ _
        (LinearMap.range (S : H →ₗ[ℂ] H)).isCompl_orthogonal).symm.finiteDimensional
    exact hlam (IsFredholm.of_finite_ker_coker S hkerS hcokerS)
  rw [not_and_or] at hnot_both
  rcases hnot_both with hS | hSadj
  · push Not at hS
    have h0 : (0 : ℂ) ∈ S.essentialNumericalRange :=
      zero_mem_essentialNumericalRange_of_not_bounded_below S fun M hM hMcodim c hc ↦
        hS M hM hMcodim c hc
    rw [show S = T - lam • (1 : H →L[ℂ] H) from rfl,
      essentialNumericalRange_sub_smul_one] at h0
    obtain ⟨z, hz, hsub⟩ := h0
    rwa [sub_eq_zero.mp hsub] at hz
  · push Not at hSadj
    have h0 : (0 : ℂ) ∈ (adjoint S).essentialNumericalRange :=
      zero_mem_essentialNumericalRange_of_not_bounded_below (adjoint S) fun N hN hNcodim d hd ↦
        hSadj N hN hNcodim d hd
    have hadj_eq : adjoint S = adjoint T - star lam • (1 : H →L[ℂ] H) := by
      simp [S, ← star_eq_adjoint]
    rw [hadj_eq, essentialNumericalRange_sub_smul_one, essentialNumericalRange_adjoint] at h0
    obtain ⟨w, ⟨z, hz, rfl⟩, hsub⟩ := h0
    rwa [star_injective (sub_eq_zero.mp hsub)] at hz

/-- The convex hull of the Fredholm essential spectrum is contained in the essential numerical
range: `convexHull ℝ (essentialSpectrum ℂ T) ⊆ T.essentialNumericalRange`. -/
theorem convexHull_essentialSpectrum_subset_essentialNumericalRange (T : H →L[ℂ] H) :
    convexHull ℝ (essentialSpectrum ℂ T) ⊆ T.essentialNumericalRange :=
  (convex_essentialNumericalRange T).convexHull_subset_iff.mpr
    (essentialSpectrum_subset_essentialNumericalRange T)

end EssentialSpectrumInclusion

end ContinuousLinearMap

/-! ### Self-Adjoint Identification of the Essential Numerical Range -/

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a bounded self-adjoint operator `T` on an infinite-dimensional complex Hilbert space, the
essential numerical range is the real closed interval `[essentialInf T, essentialSup T]` embedded
in `ℂ`. -/
theorem essentialNumericalRange_eq_Icc (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    T.essentialNumericalRange =
      ((↑) : ℝ → ℂ) '' Set.Icc (ContinuousLinearMap.essentialInf T)
        (ContinuousLinearMap.essentialSup T) := by
  have hmin : ((ContinuousLinearMap.essentialInf T : ℝ) : ℂ) ∈
      ContinuousLinearMap.essentialSpectrum ℂ T :=
    ContinuousLinearMap.mem_realEssentialSpectrum_iff.mp
      (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hinf hT).1
  have hmax : ((ContinuousLinearMap.essentialSup T : ℝ) : ℂ) ∈
      ContinuousLinearMap.essentialSpectrum ℂ T :=
    ContinuousLinearMap.mem_realEssentialSpectrum_iff.mp
      (ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hinf hT).1
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    have him : z.im = 0 := by
      have hcl := T.essentialNumericalRange_subset_closure_numericalRange hz
      have hreal : T.numericalRange ⊆ {w : ℂ | w.im = 0} :=
        T.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp hT
      exact closure_minimal hreal (isClosed_eq Complex.continuous_im continuous_const) hcl
    have hre_ge : ContinuousLinearMap.essentialInf T ≤ z.re := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let a : ℝ := ContinuousLinearMap.essentialInf T - δ / 2
      let F := ContinuousLinearMap.spectralSubspaceBelow T hT a
      have : FiniteDimensional ℂ F :=
        ContinuousLinearMap.finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf
          hinf hT (show a < ContinuousLinearMap.essentialInf T by dsimp only [a]; linarith)
      have hcodim : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
        finiteDimensional_quotient_orthogonal_of_finiteDimensional F
      obtain ⟨x, hxF, hx1, hxz⟩ :=
        (ContinuousLinearMap.mem_essentialNumericalRange_iff_forall_finiteCodim T z).mp hz
          (δ / 2) (half_pos hδ) Fᗮ F.isClosed_orthogonal hcodim
      have hquad := ContinuousLinearMap.le_re_inner_of_mem_orthogonal_spectralSubspaceBelow
        T hT a hxF
      have hsym : (⟪T x, x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [hx1, one_pow, mul_one, hsym] at hquad
      have hre_diff : |(⟪x, T x⟫_ℂ).re - z.re| < δ / 2 := by
        simpa [Complex.sub_re] using
          (Complex.abs_re_le_norm (⟪x, T x⟫_ℂ - z)).trans_lt hxz
      dsimp only [a] at hquad
      linarith [(abs_lt.mp hre_diff).2]
    have hre_le : z.re ≤ ContinuousLinearMap.essentialSup T := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hneg_mem : -z ∈ (-T).essentialNumericalRange := by
        simpa [ContinuousLinearMap.essentialNumericalRange_neg] using hz
      let a : ℝ := ContinuousLinearMap.essentialInf (-T) - δ / 2
      let F := ContinuousLinearMap.spectralSubspaceBelow (-T) hT.neg a
      have : FiniteDimensional ℂ F :=
        ContinuousLinearMap.finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf
          hinf hT.neg (show a < ContinuousLinearMap.essentialInf (-T) by dsimp only [a]; linarith)
      have hcodim : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
        finiteDimensional_quotient_orthogonal_of_finiteDimensional F
      obtain ⟨x, hxF, hx1, hxz⟩ :=
        (ContinuousLinearMap.mem_essentialNumericalRange_iff_forall_finiteCodim (-T) (-z)).mp
          hneg_mem (δ / 2) (half_pos hδ) Fᗮ F.isClosed_orthogonal hcodim
      have hquad := ContinuousLinearMap.le_re_inner_of_mem_orthogonal_spectralSubspaceBelow
        (-T) hT.neg a hxF
      have hsym : (⟪(-T) x, x⟫_ℂ).re = (⟪x, (-T) x⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [hx1, one_pow, mul_one, hsym] at hquad
      have ha_eq : a = -ContinuousLinearMap.essentialSup T - δ / 2 := by
        dsimp only [a]
        rw [ContinuousLinearMap.essentialInf_neg]
      have hre_diff : |(⟪x, (-T) x⟫_ℂ).re - (-z).re| < δ / 2 := by
        simpa [Complex.sub_re] using
          (Complex.abs_re_le_norm (⟪x, (-T) x⟫_ℂ - (-z))).trans_lt hxz
      simp only [Complex.neg_re] at hre_diff
      linarith [(abs_lt.mp hre_diff).2]
    exact ⟨z.re, ⟨hre_ge, hre_le⟩, Complex.ext rfl (by simp [him])⟩
  · rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    have hseg := T.convex_essentialNumericalRange.segment_subset
      (T.essentialSpectrum_subset_essentialNumericalRange hmin)
      (T.essentialSpectrum_subset_essentialNumericalRange hmax)
    have h1 : r ∈ segment ℝ (ContinuousLinearMap.essentialInf T)
        (ContinuousLinearMap.essentialSup T) := by
      rw [segment_eq_Icc (hr1.trans hr2)]; exact ⟨hr1, hr2⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := h1
    exact hseg ⟨a, b, ha, hb, hab, by simp only [Complex.real_smul]; exact_mod_cast hcomb⟩

/-- For a bounded self-adjoint operator `T` on an infinite-dimensional complex Hilbert space, the
essential numerical range equals the convex hull of its Fredholm essential spectrum:
`T.essentialNumericalRange = convexHull ℝ (essentialSpectrum ℂ T)`. -/
theorem essentialNumericalRange_eq_convexHull_essentialSpectrum (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    T.essentialNumericalRange = convexHull ℝ (ContinuousLinearMap.essentialSpectrum ℂ T) := by
  refine Set.Subset.antisymm ?_
    (ContinuousLinearMap.convexHull_essentialSpectrum_subset_essentialNumericalRange T)
  rw [hT.essentialNumericalRange_eq_Icc hinf]
  rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
  have hmin : ((ContinuousLinearMap.essentialInf T : ℝ) : ℂ) ∈
      convexHull ℝ (ContinuousLinearMap.essentialSpectrum ℂ T) :=
    subset_convexHull ℝ _ (ContinuousLinearMap.mem_realEssentialSpectrum_iff.mp
      (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hinf hT).1)
  have hmax : ((ContinuousLinearMap.essentialSup T : ℝ) : ℂ) ∈
      convexHull ℝ (ContinuousLinearMap.essentialSpectrum ℂ T) :=
    subset_convexHull ℝ _ (ContinuousLinearMap.mem_realEssentialSpectrum_iff.mp
      (ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hinf hT).1)
  have h1 : r ∈ segment ℝ (ContinuousLinearMap.essentialInf T)
      (ContinuousLinearMap.essentialSup T) := by
    rw [segment_eq_Icc (hr1.trans hr2)]; exact ⟨hr1, hr2⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := h1
  convert (convex_convexHull ℝ (ContinuousLinearMap.essentialSpectrum ℂ T)) hmin hmax ha hb hab
    using 1
  simp only [Complex.real_smul]; exact_mod_cast hcomb.symm

/-- Real slice of the essential numerical range of a self-adjoint operator on an
infinite-dimensional Hilbert space: `ofReal ⁻¹' W_e(T) = [essentialInf T, essentialSup T]`. -/
theorem ofReal_preimage_essentialNumericalRange_eq_Icc (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((↑) : ℝ → ℂ) ⁻¹' T.essentialNumericalRange =
      Set.Icc (ContinuousLinearMap.essentialInf T) (ContinuousLinearMap.essentialSup T) := by
  rw [hT.essentialNumericalRange_eq_Icc hinf, Set.preimage_image_eq _ Complex.ofReal_injective]

/-- The real convex hull of `realEssentialSpectrum T` equals
`Set.Icc (essentialInf T) (essentialSup T)` on an infinite-dimensional complex Hilbert space. -/
theorem convexHull_realEssentialSpectrum_eq_Icc (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum T) =
      Set.Icc (ContinuousLinearMap.essentialInf T) (ContinuousLinearMap.essentialSup T) := by
  have hmin := ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hinf hT
  have hmax := ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hinf hT
  refine Set.Subset.antisymm ?_ ?_
  · exact (convex_Icc _ _).convexHull_subset_iff.mpr fun x hx ↦ ⟨hmin.2 hx, hmax.2 hx⟩
  · rw [← segment_eq_Icc (hmin.2 hmax.1)]
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hmin.1) (subset_convexHull ℝ _ hmax.1)

/-- The interior (in `ℝ`) of the convex hull of `realEssentialSpectrum T` is the open interval
`Set.Ioo (essentialInf T) (essentialSup T)` on an infinite-dimensional Hilbert space. -/
theorem interior_convexHull_realEssentialSpectrum_eq_Ioo (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum T)) =
      Set.Ioo (ContinuousLinearMap.essentialInf T) (ContinuousLinearMap.essentialSup T) := by
  rw [hT.convexHull_realEssentialSpectrum_eq_Icc hinf, interior_Icc]

end IsSelfAdjoint

/-! ### Exact Realization of Interior Points in Closed Finite-Codimension Subspaces -/

namespace ContinuousLinearMap

section ExactInteriorRealization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact realization of interior points of the essential numerical range: if
`lam ∈ interior T.essentialNumericalRange`, then every closed finite-codimension subspace `M ≤ H`
contains a unit vector `x ∈ M` with `⟪x, T x⟫_ℂ = lam`. -/
theorem exists_unit_mem_inner_eq_of_mem_interior_essentialNumericalRange (T : H →L[ℂ] H)
    {lam : ℂ} (hlam : lam ∈ interior T.essentialNumericalRange)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ x ∈ M, ‖x‖ = 1 ∧ ⟪x, T x⟫_ℂ = lam := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior lam hlam
  have hsub : Metric.ball lam r ⊆ T.essentialNumericalRange := hball.trans interior_subset
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr_pos
  have hr'_lt : r' < r := half_lt_self hr_pos
  let a₀ : ℂ := lam + (r' : ℂ)
  let a₁ : ℂ := lam + (-(r' / 2) : ℝ) + ((r' / 2 : ℝ) : ℂ) * Complex.I
  let a₂ : ℂ := lam + (-(r' / 2) : ℝ) - ((r' / 2 : ℝ) : ℂ) * Complex.I
  have ha₀ : a₀ ∈ T.essentialNumericalRange := hsub <| by
    rw [Metric.mem_ball, dist_eq_norm, show a₀ - lam = (r' : ℂ) by simp [a₀],
      Complex.norm_real, Real.norm_of_nonneg hr'.le]
    exact hr'_lt
  have ha₁ : a₁ ∈ T.essentialNumericalRange := hsub <| by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_sq : ‖a₁ - lam‖ ^ 2 = r' ^ 2 / 2 := by
      have hdiff : a₁ - lam = (-(r' / 2) : ℝ) + ((r' / 2 : ℝ) : ℂ) * Complex.I := by
        simp [a₁]; ring
      rw [hdiff, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    nlinarith [norm_nonneg (a₁ - lam)]
  have ha₂ : a₂ ∈ T.essentialNumericalRange := hsub <| by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_sq : ‖a₂ - lam‖ ^ 2 = r' ^ 2 / 2 := by
      have hdiff : a₂ - lam = (-(r' / 2) : ℝ) - ((r' / 2 : ℝ) : ℂ) * Complex.I := by
        simp [a₂]; ring
      rw [hdiff, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    nlinarith [norm_nonneg (a₂ - lam)]
  have hε : 0 < r' / 16 := by positivity
  obtain ⟨e₀, he₀M, he₀1, he₀a⟩ :=
    (mem_essentialNumericalRange_iff_forall_finiteCodim T a₀).mp ha₀ (r' / 16) hε M hM inferInstance
  let F₁ : Submodule ℂ H := Submodule.span ℂ ({e₀, T e₀, adjoint T e₀} : Set H)
  have : FiniteDimensional ℂ F₁ := FiniteDimensional.span_of_finite ℂ (by simp)
  have : FiniteDimensional ℂ (H ⧸ F₁ᗮ) :=
    finiteDimensional_quotient_orthogonal_of_finiteDimensional F₁
  have hM₁codim : FiniteDimensional ℂ (H ⧸ (M ⊓ F₁ᗮ)) := finiteDimensional_quotient_inf
  obtain ⟨e₁, he₁MF, he₁1, he₁a⟩ :=
    (mem_essentialNumericalRange_iff_forall_finiteCodim T a₁).mp ha₁ (r' / 16) hε (M ⊓ F₁ᗮ)
      (hM.inter F₁.isClosed_orthogonal) hM₁codim
  let F₂ : Submodule ℂ H :=
    Submodule.span ℂ ({e₀, e₁, T e₀, T e₁, adjoint T e₀, adjoint T e₁} : Set H)
  have : FiniteDimensional ℂ F₂ := FiniteDimensional.span_of_finite ℂ (by simp)
  have : FiniteDimensional ℂ (H ⧸ F₂ᗮ) :=
    finiteDimensional_quotient_orthogonal_of_finiteDimensional F₂
  have hM₂codim : FiniteDimensional ℂ (H ⧸ (M ⊓ F₂ᗮ)) := finiteDimensional_quotient_inf
  obtain ⟨e₂, he₂MF, he₂1, he₂a⟩ :=
    (mem_essentialNumericalRange_iff_forall_finiteCodim T a₂).mp ha₂ (r' / 16) hε (M ⊓ F₂ᗮ)
      (hM.inter F₂.isClosed_orthogonal) hM₂codim
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := he₁MF.2 e₀ (Submodule.subset_span (by simp))
  have h02 : ⟪e₀, e₂⟫_ℂ = 0 := he₂MF.2 e₀ (Submodule.subset_span (by simp))
  have h12 : ⟪e₁, e₂⟫_ℂ = 0 := he₂MF.2 e₁ (Submodule.subset_span (by simp))
  have hT01 : ⟪e₀, T e₁⟫_ℂ = 0 := by
    rw [← adjoint_inner_left]; exact he₁MF.2 (adjoint T e₀) (Submodule.subset_span (by simp))
  have hT10 : ⟪e₁, T e₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, he₁MF.2 (T e₀) (Submodule.subset_span (by simp)), map_zero]
  have hT02 : ⟪e₀, T e₂⟫_ℂ = 0 := by
    rw [← adjoint_inner_left]; exact he₂MF.2 (adjoint T e₀) (Submodule.subset_span (by simp))
  have hT20 : ⟪e₂, T e₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, he₂MF.2 (T e₀) (Submodule.subset_span (by simp)), map_zero]
  have hT12 : ⟪e₁, T e₂⟫_ℂ = 0 := by
    rw [← adjoint_inner_left]; exact he₂MF.2 (adjoint T e₁) (Submodule.subset_span (by simp))
  have hT21 : ⟪e₂, T e₁⟫_ℂ = 0 := by
    rw [← inner_conj_symm, he₂MF.2 (T e₁) (Submodule.subset_span (by simp)), map_zero]
  obtain ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, hcomb⟩ :=
    exists_convex_comb_three_of_perturbed_triangle hr' he₀a he₁a he₂a
  let v₀ : H := ((Real.sqrt t₀ : ℝ) : ℂ) • e₀
  let v₁ : H := ((Real.sqrt t₁ : ℝ) : ℂ) • e₁
  let v₂ : H := ((Real.sqrt t₂ : ℝ) : ℂ) • e₂
  let x : H := v₀ + v₁ + v₂
  have hxM : x ∈ M := M.add_mem (M.add_mem (M.smul_mem _ he₀M) (M.smul_mem _ he₁MF.1))
    (M.smul_mem _ he₂MF.1)
  have hx1 : ‖x‖ = 1 := by
    have horth01 : ⟪v₀, v₁⟫_ℂ = 0 := by
      simp only [v₀, v₁, inner_smul_left, inner_smul_right, h01, mul_zero]
    have horth012 : ⟪v₀ + v₁, v₂⟫_ℂ = 0 := by
      simp only [v₀, v₁, v₂, inner_add_left, inner_smul_left, inner_smul_right, h02, h12,
        mul_zero, add_zero]
    have hsq1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v₀ + v₁) v₂ horth012
    have hsq0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v₀ v₁ horth01
    have hn0 : ‖v₀‖ ^ 2 = t₀ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        he₀1, mul_one, Real.sq_sqrt ht₀]
    have hn1 : ‖v₁‖ ^ 2 = t₁ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        he₁1, mul_one, Real.sq_sqrt ht₁]
    have hn2 : ‖v₂‖ ^ 2 = t₂ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        he₂1, mul_one, Real.sq_sqrt ht₂]
    nlinarith [norm_nonneg x]
  have hxquad : ⟪x, T x⟫_ℂ = lam := by
    have hexp : ⟪x, T x⟫_ℂ = (t₀ : ℂ) * ⟪e₀, T e₀⟫_ℂ + (t₁ : ℂ) * ⟪e₁, T e₁⟫_ℂ +
        (t₂ : ℂ) * ⟪e₂, T e₂⟫_ℂ := by
      simp only [x, v₀, v₁, v₂, map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT01, hT10, hT02, hT20, hT12, hT21,
        mul_zero, add_zero, zero_add]
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht₀,
        ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht₁,
        ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht₂]
    exact hexp.trans hcomb
  exact ⟨x, hxM, hx1, hxquad⟩

end ExactInteriorRealization

end ContinuousLinearMap

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Self-adjoint exact realization: if `T` is self-adjoint on an infinite-dimensional complex
Hilbert space and `essentialInf T < lam < essentialSup T`, then every closed finite-codimension
subspace `M ≤ H` contains a unit vector `x ∈ M` with `⟪x, T x⟫_ℂ = (lam : ℂ)`. -/
theorem exists_unit_mem_inner_eq_of_lt_essentialSup (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {lam : ℝ}
    (hlo : ContinuousLinearMap.essentialInf T < lam)
    (hhi : lam < ContinuousLinearMap.essentialSup T)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ x ∈ M, ‖x‖ = 1 ∧ ⟪x, T x⟫_ℂ = (lam : ℂ) := by
  have hmin_mem : ((ContinuousLinearMap.essentialInf T : ℝ) : ℂ) ∈ T.essentialNumericalRange :=
    T.essentialSpectrum_subset_essentialNumericalRange
      (ContinuousLinearMap.mem_realEssentialSpectrum_iff.mp
        (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hinf hT).1)
  have hmax_mem : ((ContinuousLinearMap.essentialSup T : ℝ) : ℂ) ∈ T.essentialNumericalRange :=
    T.essentialSpectrum_subset_essentialNumericalRange
      (ContinuousLinearMap.mem_realEssentialSpectrum_iff.mp
        (ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hinf hT).1)
  obtain ⟨e₀, he₀M, he₀1, he₀lt⟩ :=
    (ContinuousLinearMap.mem_essentialNumericalRange_iff_forall_finiteCodim T _).mp hmin_mem
      (lam - ContinuousLinearMap.essentialInf T) (sub_pos.mpr hlo) M hM inferInstance
  let F : Submodule ℂ H := Submodule.span ℂ ({e₀, T e₀} : Set H)
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (by simp)
  have : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
    finiteDimensional_quotient_orthogonal_of_finiteDimensional F
  have hMFcodim : FiniteDimensional ℂ (H ⧸ (M ⊓ Fᗮ)) := finiteDimensional_quotient_inf
  obtain ⟨e₁, he₁MF, he₁1, he₁gt⟩ :=
    (ContinuousLinearMap.mem_essentialNumericalRange_iff_forall_finiteCodim T _).mp hmax_mem
      (ContinuousLinearMap.essentialSup T - lam) (sub_pos.mpr hhi) (M ⊓ Fᗮ)
      (hM.inter F.isClosed_orthogonal) hMFcodim
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := he₁MF.2 e₀ (Submodule.subset_span (by simp))
  have hT10 : ⟪e₁, T e₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, he₁MF.2 (T e₀) (Submodule.subset_span (by simp)), map_zero]
  have hT01 : ⟪e₀, T e₁⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
    exact he₁MF.2 (T e₀) (Submodule.subset_span (by simp))
  have hreal_unit : ∀ {v : H}, ‖v‖ = 1 → ⟪v, T v⟫_ℂ = ((⟪v, T v⟫_ℂ).re : ℂ) := fun {v} hv1 ↦ by
    have him := T.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp hT _
      (T.inner_apply_self_mem_numericalRange hv1)
    exact Complex.ext (by simp) (by simp [him])
  set r₀ : ℝ := (⟪e₀, T e₀⟫_ℂ).re
  set r₁ : ℝ := (⟪e₁, T e₁⟫_ℂ).re
  have hr₀_lt : r₀ < lam := by
    have h := (Complex.abs_re_le_norm _).trans_lt he₀lt
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    linarith [(abs_lt.mp h).2]
  have hr₁_gt : lam < r₁ := by
    have h := (Complex.abs_re_le_norm _).trans_lt he₁gt
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    linarith [(abs_lt.mp h).1]
  have hden : 0 < r₁ - r₀ := by linarith
  let t : ℝ := (r₁ - lam) / (r₁ - r₀)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have : 1 - t = (lam - r₀) / (r₁ - r₀) := by dsimp only [t]; field_simp [hden.ne']; ring
    rw [this]; positivity
  let x : H := ((Real.sqrt t : ℝ) : ℂ) • e₀ + ((Real.sqrt (1 - t) : ℝ) : ℂ) • e₁
  refine ⟨x, M.add_mem (M.smul_mem _ he₀M) (M.smul_mem _ he₁MF.1), ?_, ?_⟩
  · have horth : ⟪((Real.sqrt t : ℝ) : ℂ) • e₀, ((Real.sqrt (1 - t) : ℝ) : ℂ) • e₁⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hn0 : ‖((Real.sqrt t : ℝ) : ℂ) • e₀‖ ^ 2 = t := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        he₀1, mul_one, Real.sq_sqrt ht0]
    have hn1 : ‖((Real.sqrt (1 - t) : ℝ) : ℂ) • e₁‖ ^ 2 = 1 - t := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        he₁1, mul_one, Real.sq_sqrt ht1]
    nlinarith [norm_nonneg x]
  · have hexp : ⟪x, T x⟫_ℂ = (t : ℂ) * ⟪e₀, T e₀⟫_ℂ + ((1 - t : ℝ) : ℂ) * ⟪e₁, T e₁⟫_ℂ := by
      simp only [x, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, hT01, hT10, mul_zero, add_zero, zero_add]
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht0,
        ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht1]
    rw [hexp, hreal_unit he₀1, hreal_unit he₁1]
    norm_cast
    dsimp only [t]; field_simp [hden.ne']; ring

/-- Self-adjoint exact realization in terms of
`interior (convexHull ℝ (realEssentialSpectrum T))`. -/
theorem exists_unit_mem_inner_eq_of_mem_interior_realEssentialNumericalRange
    (hinf : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {lam : ℝ}
    (hlam : lam ∈ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum T)))
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ x ∈ M, ‖x‖ = 1 ∧ ⟪x, T x⟫_ℂ = (lam : ℂ) := by
  rw [hT.interior_convexHull_realEssentialSpectrum_eq_Ioo hinf] at hlam
  exact hT.exists_unit_mem_inner_eq_of_lt_essentialSup hinf hlam.1 hlam.2 hM

end IsSelfAdjoint

/-! ### Infinite-Rank Scalar Compressions and Two-Scalar-Block Decompositions -/

namespace ContinuousLinearMap

section ScalarCompressions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `lam ∈ interior T.essentialNumericalRange` and `M ≤ H` is a closed finite-codimension
subspace, then there exists an orthonormal sequence `e : ℕ → H` in `M` on which `T` acts as the
scalar `lam` in matrix coefficients: `⟪e i, T (e j)⟫_ℂ = if i = j then lam else 0`. -/
theorem exists_orthonormal_mem_inner_eq_of_mem_interior_essentialNumericalRange
    (T : H →L[ℂ] H) {lam : ℂ} (hlam : lam ∈ interior T.essentialNumericalRange)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ e : ℕ → H, (∀ n, e n ∈ M) ∧ Orthonormal ℂ e ∧
      ∀ i j, ⟪e i, T (e j)⟫_ℂ = if i = j then lam else 0 := by
  obtain ⟨e, heM, he_orth, he_off, he_diag⟩ := exists_diagOrtho_nat T hM
    (P := fun _ x ↦ ⟪x, T x⟫_ℂ = lam) fun _ N hN _ _ ↦
      T.exists_unit_mem_inner_eq_of_mem_interior_essentialNumericalRange hlam hN
  refine ⟨e, heM, he_orth, fun i j ↦ ?_⟩
  split_ifs with h
  · subst h; exact he_diag i
  · exact he_off i j h

omit [CompleteSpace H] in
/-- From an orthonormal sequence `e : ℕ → H` in `M` with
`⟪e i, T (e j)⟫_ℂ = if i = j then lam else 0`, its closed span `K ≤ M` is closed,
infinite-dimensional, and satisfies
`K.starProjection ∘L T ∘L K.starProjection = lam • K.starProjection`. -/
private lemma exists_infiniteRank_scalar_compression_of_orthonormal
    (T : H →L[ℂ] H) (lam : ℂ) {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    {e : ℕ → H} (heM : ∀ n, e n ∈ M) (he_orth : Orthonormal ℂ e)
    (he_mat : ∀ i j, ⟪e i, T (e j)⟫_ℂ = if i = j then lam else 0) :
    ∃ K : Submodule ℂ H, K ≤ M ∧ IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L T ∘L K.starProjection = lam • K.starProjection := by
  let K : Submodule ℂ H := (Submodule.span ℂ (Set.range e)).topologicalClosure
  have hKclosed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hKle : K ≤ M :=
    closure_minimal (Submodule.span_le.mpr (Set.range_subset_iff.mpr heM)) hM
  have hKinf : ¬ FiniteDimensional ℂ K := fun _ ↦ by
    let eK : ℕ → K := fun n ↦ ⟨e n, subset_closure (Submodule.subset_span ⟨n, rfl⟩)⟩
    have heK_orth : Orthonormal ℂ eK := orthonormal_iff_ite.mpr fun i j ↦
      orthonormal_iff_ite.mp he_orth i j
    exact Module.Finite.not_linearIndependent_of_infinite eK heK_orth.linearIndependent
  have hquad : ∀ x ∈ K, ∀ y ∈ K, ⟪x, T y⟫_ℂ = lam * ⟪x, y⟫_ℂ :=
    inner_eq_smul_on_topologicalClosure T lam fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ by
      subst hi; subst hj
      rw [he_mat i j, orthonormal_iff_ite.mp he_orth i j]
      split_ifs <;> simp
  refine ⟨K, hKle, hKclosed, hKinf, ?_⟩
  intro _
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  simp only [comp_apply, smul_apply, inner_smul_right]
  rw [← Submodule.inner_starProjection_left_eq_right K y (T (K.starProjection x)),
    hquad _ (K.starProjection_apply_mem y) _ (K.starProjection_apply_mem x),
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)]

/-- Infinite-rank scalar compression inside a closed finite-codimension subspace `M`: if
`lam ∈ interior T.essentialNumericalRange`, then there exists an infinite-dimensional closed
subspace `K ≤ M` whose orthogonal projection `P = K.starProjection` satisfies
`P ∘L T ∘L P = lam • P`. -/
theorem exists_infiniteRank_scalar_compression_of_mem_interior (T : H →L[ℂ] H)
    {lam : ℂ} (hlam : lam ∈ interior T.essentialNumericalRange)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ K : Submodule ℂ H, K ≤ M ∧ IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L T ∘L K.starProjection = lam • K.starProjection := by
  obtain ⟨e, heM, he_orth, he_mat⟩ :=
    T.exists_orthonormal_mem_inner_eq_of_mem_interior_essentialNumericalRange hlam hM
  exact exists_infiniteRank_scalar_compression_of_orthonormal T lam hM heM he_orth he_mat

/-- Infinite-rank scalar compression in `H`: if `lam ∈ interior T.essentialNumericalRange`, then
there exists an infinite-dimensional closed subspace `K ≤ H` whose orthogonal projection
`P = K.starProjection` satisfies `P ∘L T ∘L P = lam • P`. -/
theorem exists_infiniteRank_scalar_compression (T : H →L[ℂ] H)
    {lam : ℂ} (hlam : lam ∈ interior T.essentialNumericalRange) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L T ∘L K.starProjection = lam • K.starProjection := by
  have : FiniteDimensional ℂ (H ⧸ (⊤ : Submodule ℂ H)) := Submodule.CoFG.top
  obtain ⟨K, -, hKclosed, hKinf, hcomp⟩ :=
    T.exists_infiniteRank_scalar_compression_of_mem_interior hlam (M := ⊤) isClosed_univ
  exact ⟨K, hKclosed, hKinf, hcomp⟩

end ScalarCompressions

end ContinuousLinearMap

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Self-adjoint infinite-rank scalar compression: if `T` is self-adjoint on an
infinite-dimensional complex Hilbert space and `essentialInf T < lam < essentialSup T`, then there
exists an infinite-dimensional closed subspace `K ≤ H` with
`K.starProjection ∘L T ∘L K.starProjection = (lam : ℂ) • K.starProjection`. -/
theorem exists_infiniteRank_scalar_compression (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {lam : ℝ}
    (hlo : ContinuousLinearMap.essentialInf T < lam)
    (hhi : lam < ContinuousLinearMap.essentialSup T) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L T ∘L K.starProjection = (lam : ℂ) • K.starProjection := by
  have : FiniteDimensional ℂ (H ⧸ (⊤ : Submodule ℂ H)) := Submodule.CoFG.top
  obtain ⟨e, heM, he_orth, he_off, he_diag⟩ := exists_diagOrtho_nat T (M := ⊤) isClosed_univ
    (P := fun _ x ↦ ⟪x, T x⟫_ℂ = (lam : ℂ)) fun _ N hN _ _ ↦
      hT.exists_unit_mem_inner_eq_of_lt_essentialSup hinf hlo hhi hN
  obtain ⟨K, -, hKclosed, hKinf, hcomp⟩ :=
    ContinuousLinearMap.exists_infiniteRank_scalar_compression_of_orthonormal T (lam : ℂ)
      (M := ⊤) isClosed_univ heM he_orth fun i j ↦ by
        split_ifs with h
        · subst h; exact he_diag i
        · exact he_off i j h
  exact ⟨K, hKclosed, hKinf, hcomp⟩

/-- Two-scalar-block orthogonal decomposition for a self-adjoint operator: if `a < b` and
`Set.Icc a b ⊆ interior (convexHull ℝ (realEssentialSpectrum T))`, then there exist closed,
mutually orthogonal, infinite-dimensional subspaces `H_a H_b : Submodule ℂ H` on which `T`
compresses to the diagonal blocks `a • 1` and `b • 1` with vanishing cross-forms. -/
theorem exists_twoScalarBlock_of_Icc_subset_interior (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum T))) :
    ∃ H_a H_b : Submodule ℂ H,
      IsClosed (H_a : Set H) ∧ IsClosed (H_b : Set H) ∧ H_a ⟂ H_b ∧
      ¬ FiniteDimensional ℂ H_a ∧ ¬ FiniteDimensional ℂ H_b ∧
      (∀ x ∈ H_a, ∀ y ∈ H_a, ⟪x, T y⟫_ℂ = (a : ℂ) * ⟪x, y⟫_ℂ) ∧
      (∀ x ∈ H_b, ∀ y ∈ H_b, ⟪x, T y⟫_ℂ = (b : ℂ) * ⟪x, y⟫_ℂ) ∧
      (∀ x ∈ H_a, ∀ y ∈ H_b, ⟪x, T y⟫_ℂ = 0 ∧ ⟪y, T x⟫_ℂ = 0) := by
  have ha_mem : a ∈ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum T)) :=
    hsub ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum T)) :=
    hsub ⟨hab.le, le_rfl⟩
  have : FiniteDimensional ℂ (H ⧸ (⊤ : Submodule ℂ H)) := Submodule.CoFG.top
  obtain ⟨e, -, he_orth, he_off, he_diag⟩ := exists_diagOrtho_nat T (M := ⊤) isClosed_univ
    (P := fun n x ↦ ⟪x, T x⟫_ℂ = if Even n then (a : ℂ) else (b : ℂ))
    fun n N hN _ _ ↦ by
      by_cases hn : Even n
      · obtain ⟨x, hxN, hx1, hxa⟩ :=
          hT.exists_unit_mem_inner_eq_of_mem_interior_realEssentialNumericalRange hinf ha_mem hN
        exact ⟨x, hxN, hx1, by simp [hn, hxa]⟩
      · obtain ⟨x, hxN, hx1, hxb⟩ :=
          hT.exists_unit_mem_inner_eq_of_mem_interior_realEssentialNumericalRange hinf hb_mem hN
        exact ⟨x, hxN, hx1, by simp [hn, hxb]⟩
  let ea : ℕ → H := fun k ↦ e (2 * k)
  let eb : ℕ → H := fun k ↦ e (2 * k + 1)
  let H_a : Submodule ℂ H := (Submodule.span ℂ (Set.range ea)).topologicalClosure
  let H_b : Submodule ℂ H := (Submodule.span ℂ (Set.range eb)).topologicalClosure
  have hHa_cl : IsClosed (H_a : Set H) := Submodule.isClosed_topologicalClosure _
  have hHb_cl : IsClosed (H_b : Set H) := Submodule.isClosed_topologicalClosure _
  have hea_orth : Orthonormal ℂ ea :=
    he_orth.comp (fun k ↦ 2 * k) fun i j (hij : 2 * i = 2 * j) ↦ by omega
  have heb_orth : Orthonormal ℂ eb :=
    he_orth.comp (fun k ↦ 2 * k + 1) fun i j (hij : 2 * i + 1 = 2 * j + 1) ↦ by omega
  have hHa_inf : ¬ FiniteDimensional ℂ H_a := fun _ ↦ by
    let v : ℕ → H_a := fun k ↦ ⟨ea k, subset_closure (Submodule.subset_span ⟨k, rfl⟩)⟩
    have hv : Orthonormal ℂ v :=
      orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp hea_orth i j
    exact Module.Finite.not_linearIndependent_of_infinite v hv.linearIndependent
  have hHb_inf : ¬ FiniteDimensional ℂ H_b := fun _ ↦ by
    let v : ℕ → H_b := fun k ↦ ⟨eb k, subset_closure (Submodule.subset_span ⟨k, rfl⟩)⟩
    have hv : Orthonormal ℂ v :=
      orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp heb_orth i j
    exact Module.Finite.not_linearIndependent_of_infinite v hv.linearIndependent
  have hortho : H_a ⟂ H_b := by
    rw [Submodule.isOrtho_iff_inner_eq]
    have h1 := inner_eq_zero_on_topologicalClosure (1 : H →L[ℂ] H)
      (s₁ := Set.range ea) (s₂ := Set.range eb) fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ by
        subst hi; subst hj
        simpa [ea, eb] using he_orth.2 (show 2 * i ≠ 2 * j + 1 by omega)
    intro x hx y hy; simpa using h1 x hx y hy
  have hAa : ∀ x ∈ H_a, ∀ y ∈ H_a, ⟪x, T y⟫_ℂ = (a : ℂ) * ⟪x, y⟫_ℂ :=
    inner_eq_smul_on_topologicalClosure T (a : ℂ) fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ by
      subst hi; subst hj
      by_cases hij : i = j
      · subst hij
        have hev : Even (2 * i) := ⟨i, by ring⟩
        have h1 := he_diag (2 * i)
        simp only [hev, ↓reduceIte] at h1
        rw [h1, inner_self_eq_norm_sq_to_K, hea_orth.1 i]; norm_num
      · rw [he_off (2 * i) (2 * j) (fun h ↦ hij (by omega)), hea_orth.2 hij, mul_zero]
  have hAb : ∀ x ∈ H_b, ∀ y ∈ H_b, ⟪x, T y⟫_ℂ = (b : ℂ) * ⟪x, y⟫_ℂ :=
    inner_eq_smul_on_topologicalClosure T (b : ℂ) fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ by
      subst hi; subst hj
      by_cases hij : i = j
      · subst hij
        have hodd : ¬ Even (2 * i + 1) := Nat.not_even_iff_odd.mpr ⟨i, rfl⟩
        have h1 := he_diag (2 * i + 1)
        simp only [hodd, ↓reduceIte] at h1
        rw [h1, inner_self_eq_norm_sq_to_K, heb_orth.1 i]; norm_num
      · rw [he_off (2 * i + 1) (2 * j + 1) (fun h ↦ hij (by omega)), heb_orth.2 hij, mul_zero]
  have hAab1 : ∀ x ∈ H_a, ∀ y ∈ H_b, ⟪x, T y⟫_ℂ = 0 :=
    inner_eq_zero_on_topologicalClosure T fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ by
      subst hi; subst hj; exact he_off (2 * i) (2 * j + 1) (by omega)
  have hAab2 : ∀ y ∈ H_b, ∀ x ∈ H_a, ⟪y, T x⟫_ℂ = 0 :=
    inner_eq_zero_on_topologicalClosure T fun _ ⟨j, hj⟩ _ ⟨i, hi⟩ ↦ by
      subst hi; subst hj; exact he_off (2 * j + 1) (2 * i) (by omega)
  exact ⟨H_a, H_b, hHa_cl, hHb_cl, hortho, hHa_inf, hHb_inf, hAa, hAb,
    fun x hx y hy ↦ ⟨hAab1 x hx y hy, hAab2 y hy x hx⟩⟩

end IsSelfAdjoint

/-! ### Non-Vacuity Witnesses on `ℓ²(ℕ, ℂ)` -/

namespace ContinuousLinearMap

section SpectralWitnesses

/-- Positive witness for infinite-rank scalar compression: `quadCycleL2` admits an
infinite-dimensional closed subspace `K` whose orthogonal projection `P` satisfies
`P ∘L quadCycleL2 ∘L P = 0`. -/
theorem exists_infiniteRank_zero_compression_quadCycleL2 :
    ∃ K : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      IsClosed (K : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L quadCycleL2 ∘L K.starProjection = 0 := by
  obtain ⟨K, hKcl, hKinf, hcomp⟩ :=
    quadCycleL2.exists_infiniteRank_scalar_compression
      zero_mem_interior_essentialNumericalRange_quadCycleL2
  exact ⟨K, hKcl, hKinf, fun [K.HasOrthogonalProjection] ↦ by simpa using hcomp⟩

/-- The alternating sign sequence `n ↦ (-1)^n` in `ℓ^∞(ℕ, ℂ)`. -/
def altSignSeq : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ (-1 : ℂ) ^ n, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩

lemma altSignSeq_def :
    altSignSeq = ⟨fun n ↦ (-1 : ℂ) ^ n, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩ := rfl

@[simp, grind =] lemma altSignSeq_apply (n : ℕ) : altSignSeq n = (-1 : ℂ) ^ n := rfl

/-- The bounded self-adjoint alternating-sign diagonal operator `D e_n = (-1)^n e_n` on
`ℓ²(ℕ, ℂ)`. -/
noncomputable def altSignOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) altSignSeq

lemma altSignOp_def : altSignOp = lp.diagonalCLM (p := 2) altSignSeq := rfl

@[simp, grind =] lemma altSignOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    altSignOp x n = (-1 : ℂ) ^ n * x n := by
  rw [altSignOp_def, lp.diagonalCLM_apply, altSignSeq_apply]

/-- `altSignOp` is self-adjoint. -/
theorem isSelfAdjoint_altSignOp : IsSelfAdjoint altSignOp := by
  rw [altSignOp_def, lp.isSelfAdjoint_diagonalCLM_iff]
  intro n
  simp [altSignSeq_apply]

private lemma not_finiteDimensional_l2_nat_spectral :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

private lemma orthonormal_lp_single_nat_spectral :
    Orthonormal ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [lp.inner_single_left]; simp only [lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The real essential spectrum of `altSignOp` is `{-1, 1}`. -/
theorem realEssentialSpectrum_altSignOp : realEssentialSpectrum altSignOp = {-1, 1} := by
  ext r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hr
    have hsp : (r : ℂ) ∈ spectrum ℂ altSignOp :=
      essentialSpectrum_subset_spectrum altSignOp (mem_realEssentialSpectrum_iff.mp hr)
    rw [altSignOp_def, lp.mem_spectrum_diagonalCLM_iff] at hsp
    have hsub : Set.range (fun n : ℕ ↦ altSignSeq n) ⊆ ({(-1 : ℂ), 1} : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · right; simp [altSignSeq_apply]
      · left; simp [altSignSeq_apply, pow_add, pow_mul]
    have hcl : (r : ℂ) ∈ ({(-1 : ℂ), 1} : Set ℂ) :=
      closure_minimal hsub (Set.toFinite _).isClosed hsp
    rcases hcl with h | h
    · left; exact Complex.ofReal_injective (by simpa using h)
    · right; exact Complex.ofReal_injective (by simpa using h)
  · intro hr
    rw [mem_realEssentialSpectrum_iff,
      mem_essentialSpectrum_iff_exists_orthonormal_tendsto isSelfAdjoint_altSignOp]
    rcases hr with rfl | rfl
    · refine ⟨fun k ↦ lp.single 2 (2 * k + 1) (1 : ℂ),
        orthonormal_lp_single_nat_spectral.comp (fun k ↦ 2 * k + 1)
          (fun i j (hij : 2 * i + 1 = 2 * j + 1) ↦ by omega), ?_⟩
      have h0 : ∀ k, altSignOp (lp.single 2 (2 * k + 1) (1 : ℂ)) -
          ((-1 : ℝ) : ℂ) • lp.single 2 (2 * k + 1) (1 : ℂ) = 0 := fun k ↦ by
        ext n
        simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          altSignOp_apply, lp.single_apply, Pi.single_apply, FunLike.coe_zero, Pi.zero_apply]
        split_ifs with h
        · subst h; simp [pow_add]
        · simp
      simp_rw [h0, norm_zero]
      exact tendsto_const_nhds
    · refine ⟨fun k ↦ lp.single 2 (2 * k) (1 : ℂ),
        orthonormal_lp_single_nat_spectral.comp (fun k ↦ 2 * k)
          (fun i j (hij : 2 * i = 2 * j) ↦ by omega), ?_⟩
      have h0 : ∀ k, altSignOp (lp.single 2 (2 * k) (1 : ℂ)) -
          ((1 : ℝ) : ℂ) • lp.single 2 (2 * k) (1 : ℂ) = 0 := fun k ↦ by
        ext n
        simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          altSignOp_apply, lp.single_apply, Pi.single_apply, FunLike.coe_zero, Pi.zero_apply]
        split_ifs with h
        · subst h; simp
        · simp
      simp_rw [h0, norm_zero]
      exact tendsto_const_nhds

/-- `essentialInf altSignOp = -1`. -/
theorem essentialInf_altSignOp : essentialInf altSignOp = -1 := by
  rw [essentialInf_def, realEssentialSpectrum_altSignOp, sInf_pair]
  norm_num

/-- `essentialSup altSignOp = 1`. -/
theorem essentialSup_altSignOp : essentialSup altSignOp = 1 := by
  rw [essentialSup_def, realEssentialSpectrum_altSignOp, sSup_pair]
  norm_num

/-- `altSignOp.essentialNumericalRange = ofReal '' [-1, 1]`. -/
theorem essentialNumericalRange_altSignOp :
    altSignOp.essentialNumericalRange = ((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1 := by
  rw [isSelfAdjoint_altSignOp.essentialNumericalRange_eq_Icc
    not_finiteDimensional_l2_nat_spectral, essentialInf_altSignOp, essentialSup_altSignOp]

end SpectralWitnesses

end ContinuousLinearMap
