module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.Modular

import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.NumberTheory.Modular
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.Modular.Orbits

/-!
# Truncated Fundamental Domains, Hyperbolic Cusp Area, and Orbit Height Bounds

This module develops the threshold geometry, exact hyperbolic volume formulas, orbit height
reciprocity and maximization, and Siegel-set transporter finiteness for the truncated standard
fundamental domain `ModularGroup.truncatedFundamentalDomain` of $\mathrm{SL}_2(\mathbb{Z})$ acting
on the upper half-plane $\mathbb{H}$, following
:
* `ModularGroup.fdCusp` and `ModularGroup.maxOrbitHeight`: the cusp tail
  $\mathcal{D}^{> y} = \{\tau \in \mathcal{D}: \mathrm{Im}\,\tau > y\}$ above height
  $y \in \mathbb{R}$ and maximal orbit height $h_{\max}(q) = \sup\{\mathrm{Im}\,\tau: [\tau] = q\}$
  on $\mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$;
* Threshold geometry at $\frac{\sqrt{3}}{2}$: lower boundedness and infimum
  $\inf_{\tau \in \mathcal{D}} \mathrm{Im}\,\tau = \frac{\sqrt{3}}{2}$, disjoint partition
  $\mathcal{D} = \mathcal{D}_y \sqcup \mathcal{D}^{> y}$, nonemptiness/emptiness criteria,
  threshold slice $\mathcal{D}_{\sqrt{3}/2} = \{\rho, \rho + 1\}$, and redundancy vs.
  non-redundancy of the unit-circle condition on $\mathcal{D}^{> y}$;
* Exact hyperbolic area formulas with respect to `volume: Measure ℍ` ($y^{-2}\,dx\,dy$):
  vertical strip area `(b - a) / y`, high-truncation regime $y \ge 1$ giving
  $\mu(\mathcal{D}^{> y}) = 1 / y$ and $\mu(\mathcal{D}_y) = \pi / 3 - 1 / y$, arc-cutting regime
  $\frac{\sqrt{3}}{2} \le y \le 1$ giving
  $\mu(\mathcal{D}_y) = \pi / 3 - 2 \arcsin(\sqrt{1 - y^2}) - (1 - 2\sqrt{1 - y^2}) / y$,
  vanishing below $\frac{\sqrt{3}}{2}$, strict positivity iff $y > \frac{\sqrt{3}}{2}$, and
  convergence $\lim_{y \to +\infty} \mu(\mathcal{D}_y) = \pi / 3 = \mu(\mathcal{D})$;
* Height reciprocity $\mathrm{Im}(\gamma \cdot \tau)\,\mathrm{Im}\,\tau \le 1 / c^2 \le 1$ for
  $c = \gamma_{1,0} \ne 0$ with equality iff $\mathrm{Re}\,\tau = -d / c$, collar isolation above
  height $1$, global orbit height maximization on $\mathcal{D}$ (strict on $\mathcal{D}^\circ$ for
  $c \ne 0$), evaluation $h_{\max}([\tau]) = \mathrm{Im}\,\tau$ for $\tau \in \mathcal{D}$, and
  quotient image $\{[\tau]: \tau \in \mathcal{D}_y\} = \{q: h_{\max}(q) \le y\}$;
* `ModularGroup.siegelTransporter`: finiteness of bounded-norm-square integer pairs
  $\{(c, d) \in \mathbb{Z}^2: |c\tau + d|^2 \le B\}$, high bottom rows, and
  $\Sigma(\tau; R, h)$ ($h > 0$).

## Main declarations

- `ModularGroup.fdCusp`, `ModularGroup.maxOrbitHeight`: cusp tail $\mathcal{D}^{> y}$ and maximal
  orbit height
- `ModularGroup.sInf_image_im_fd`, `ModularGroup.truncatedFundamentalDomain_union_fdCusp`,
  `ModularGroup.truncatedFundamentalDomain_sqrt_three_div_two`, `ModularGroup.fdCusp_eq_of_one_le`,
  `ModularGroup.fdCusp_ssubset_of_lt_one`: threshold geometry and cusp decomposition
- `ModularGroup.volume_verticalStrip`, `ModularGroup.volume_fdCusp_of_one_le`,
  `ModularGroup.volume_truncatedFundamentalDomain_of_one_le`,
  `ModularGroup.volume_fdCusp_of_mem_Icc`,
  `ModularGroup.volume_truncatedFundamentalDomain_of_mem_Icc`,
  `ModularGroup.volume_truncatedFundamentalDomain_of_le`,
  `ModularGroup.volume_truncatedFundamentalDomain_pos_iff`,
  `ModularGroup.tendsto_volume_truncatedFundamentalDomain_atTop`: exact hyperbolic volume formulas
- `ModularGroup.im_smul_mul_im_le_one_div_sq`, `ModularGroup.im_smul_mul_im_eq_one_div_sq_iff`,
  `ModularGroup.c_eq_zero_of_one_lt_im_of_one_le_im_smul`, `ModularGroup.im_smul_le_im_of_mem_fd`,
  `ModularGroup.im_smul_lt_im_of_mem_fdo`, `ModularGroup.maxOrbitHeight_mk_of_mem_fd`,
  `ModularGroup.image_mk_truncatedFundamentalDomain`: height reciprocity, collar isolation, and
  orbit height maximization
- `ModularGroup.siegelTransporter`, `ModularGroup.finite_setOf_normSq_le`,
  `ModularGroup.finite_bottomRow_of_le_im_smul`, `ModularGroup.finite_siegelTransporter`:
  finiteness of high bottom rows and Siegel-set transporters
-/

@[expose] public section

open Filter Matrix MeasureTheory Set UpperHalfPlane
open scoped ENNReal MatrixGroups Modular NNReal Topology

namespace ModularGroup

/-! ### Cusp Tail and Maximal Orbit Height -/

/-- The cusp tail $\mathcal{D}^{> y} = \{\tau \in \mathcal{D} : y < \mathrm{Im}\,\tau\}$ of the
standard fundamental domain above real height `y`. -/
def fdCusp (y : ℝ) : Set ℍ :=
  {τ : ℍ | τ ∈ 𝒟 ∧ y < τ.im}

/-- Explicit definition of `ModularGroup.fdCusp`. -/
theorem fdCusp_def (y : ℝ) : fdCusp y = {τ : ℍ | τ ∈ 𝒟 ∧ y < τ.im} :=
  rfl

/-- Membership characterization for the cusp tail `ModularGroup.fdCusp`. -/
@[simp, grind =]
theorem mem_fdCusp_iff {y : ℝ} {τ : ℍ} : τ ∈ fdCusp y ↔ τ ∈ 𝒟 ∧ y < τ.im :=
  Iff.rfl

/-- Membership characterization for `ModularGroup.truncatedFundamentalDomain`. -/
@[simp, grind =]
theorem mem_truncatedFundamentalDomain_iff {y : ℝ} {τ : ℍ} :
    τ ∈ truncatedFundamentalDomain y ↔ τ ∈ 𝒟 ∧ τ.im ≤ y :=
  Iff.rfl

/-- Positive membership witness for `ModularGroup.fdCusp`: `UpperHalfPlane.I` lies in the cusp tail
above height `1 / 2`. -/
theorem I_mem_fdCusp_one_half : UpperHalfPlane.I ∈ fdCusp (1 / 2) :=
  ⟨I_mem_fd, by norm_num⟩

/-- Negative membership witness for `ModularGroup.fdCusp`: `UpperHalfPlane.I` does not lie in the
cusp tail above height `1`. -/
theorem I_notMem_fdCusp_one : UpperHalfPlane.I ∉ fdCusp 1 := by
  rw [mem_fdCusp_iff]; norm_num

/-- The maximal imaginary part $h_{\max}(q) = \sup\{\mathrm{Im}\,\tau : [\tau] = q\}$ attained
along an $\mathrm{SL}_2(\mathbb{Z})$-orbit `q` in the upper half-plane. -/
noncomputable def maxOrbitHeight (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) : ℝ :=
  sSup (UpperHalfPlane.im ''
    {τ : ℍ | (Quotient.mk'' τ : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = q})

/-- Explicit definition of `ModularGroup.maxOrbitHeight`. -/
theorem maxOrbitHeight_def (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    maxOrbitHeight q =
      sSup (UpperHalfPlane.im ''
        {τ : ℍ | (Quotient.mk'' τ : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = q}) :=
  rfl

/-! ### Threshold Geometry and Cusp Decomposition of `𝒟_y` -/

private theorem im_ρ_eq : (ρ : ℍ).im = Real.sqrt 3 / 2 :=
  rfl

private theorem vadd_one_ρ_mem_fd : (1 : ℝ) +ᵥ ρ ∈ 𝒟 :=
  TauCeti.ModularGroup.vadd_mem_fd_of_re_eq ρ_mem_fd (by rw [re_ρ]; ring)

/-- The set of imaginary parts of points in the standard fundamental domain `𝒟` is nonempty. -/
theorem image_im_fd_nonempty : (UpperHalfPlane.im '' (𝒟 : Set ℍ)).Nonempty :=
  ⟨(ρ : ℍ).im, ρ, ρ_mem_fd, rfl⟩

/-- Zero is a lower bound for the imaginary parts of points in `𝒟`, so the image of `𝒟` under
`UpperHalfPlane.im` is bounded below. -/
theorem bddBelow_image_im_fd : BddBelow (UpperHalfPlane.im '' (𝒟 : Set ℍ)) :=
  ⟨0, by rintro _ ⟨τ, -, rfl⟩; exact τ.im_pos.le⟩

/-- Every point `τ` in the standard fundamental domain `𝒟` has imaginary part at least
`Real.sqrt 3 / 2`. -/
theorem sqrt_three_div_two_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) :
    Real.sqrt 3 / 2 ≤ τ.im := by
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ τ.im ^ 2 := by
    have h3 : 3 ≤ 4 * τ.im ^ 2 := three_le_four_mul_im_sq_of_mem_fd hτ
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact le_of_sq_le_sq hsq τ.im_pos.le

/-- The infimum of imaginary parts over the standard fundamental domain `𝒟` equals
`Real.sqrt 3 / 2`. -/
theorem sInf_image_im_fd : sInf (UpperHalfPlane.im '' (𝒟 : Set ℍ)) = Real.sqrt 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [← im_ρ_eq]
    exact csInf_le bddBelow_image_im_fd ⟨ρ, ρ_mem_fd, rfl⟩
  · refine le_csInf image_im_fd_nonempty ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact sqrt_three_div_two_le_im_of_mem_fd hτ

/-- For any real truncation height `y`, the truncated fundamental domain
`truncatedFundamentalDomain y` and the cusp tail `fdCusp y` are disjoint. -/
theorem disjoint_truncatedFundamentalDomain_fdCusp (y : ℝ) :
    Disjoint (truncatedFundamentalDomain y) (fdCusp y) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.2

/-- For any real truncation height `y`, the standard fundamental domain `𝒟` decomposes into the
union of `truncatedFundamentalDomain y` and `fdCusp y`. -/
theorem truncatedFundamentalDomain_union_fdCusp (y : ℝ) :
    truncatedFundamentalDomain y ∪ fdCusp y = 𝒟 := by
  ext τ
  simp only [mem_union, mem_truncatedFundamentalDomain_iff, mem_fdCusp_iff]
  rcases le_or_gt τ.im y with h | h
  · exact ⟨fun _ ↦ by tauto, fun hfd ↦ Or.inl ⟨hfd, h⟩⟩
  · exact ⟨fun _ ↦ by tauto, fun hfd ↦ Or.inr ⟨hfd, h⟩⟩

/-- The truncated fundamental domain at height `y` is nonempty if and only if
`Real.sqrt 3 / 2 ≤ y`. -/
theorem truncatedFundamentalDomain_nonempty_iff {y : ℝ} :
    (truncatedFundamentalDomain y).Nonempty ↔ Real.sqrt 3 / 2 ≤ y := by
  refine ⟨?_, fun hy ↦ ⟨ρ, ρ_mem_fd, im_ρ_eq.trans_le hy⟩⟩
  rintro ⟨τ, hτ, hy⟩
  exact (sqrt_three_div_two_le_im_of_mem_fd hτ).trans hy

/-- The truncated fundamental domain at height `y` is empty if and only if
`y < Real.sqrt 3 / 2`. -/
theorem truncatedFundamentalDomain_eq_empty_iff {y : ℝ} :
    truncatedFundamentalDomain y = ∅ ↔ y < Real.sqrt 3 / 2 := by
  rw [← not_nonempty_iff_eq_empty, truncatedFundamentalDomain_nonempty_iff, not_le]

/-- At the threshold height `Real.sqrt 3 / 2`, the truncated fundamental domain consists precisely
of the two elliptic corners `ρ` and `(1 : ℝ) +ᵥ ρ`. -/
theorem truncatedFundamentalDomain_sqrt_three_div_two :
    truncatedFundamentalDomain (Real.sqrt 3 / 2) = {ρ, (1 : ℝ) +ᵥ ρ} := by
  ext τ
  simp only [mem_truncatedFundamentalDomain_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hτ, him⟩ ↦ ?_, ?_⟩
  · have him_eq : τ.im = Real.sqrt 3 / 2 :=
      le_antisymm him (sqrt_three_div_two_le_im_of_mem_fd hτ)
    have him_sq : τ.im ^ 2 = 3 / 4 := by
      rw [him_eq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h1 := hτ.1
    rw [Complex.normSq_apply, coe_re, coe_im] at h1
    have hre_sq : τ.re ^ 2 = (1 / 2) ^ 2 := by nlinarith [abs_le.mp hτ.2]
    have hnorm : ‖(τ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, coe_re, coe_im,
        show τ.re * τ.re + τ.im * τ.im = 1 by nlinarith, Real.sqrt_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with hre | hre
    · exact Or.inr (eq_vadd_one_ρ_of_re_eq_half hnorm hre)
    · exact Or.inl (eq_ρ_of_re_eq_neg_half hnorm hre)
  · rintro (rfl | rfl)
    · exact ⟨ρ_mem_fd, im_ρ_eq.le⟩
    · exact ⟨vadd_one_ρ_mem_fd, (vadd_im 1 ρ).trans_le im_ρ_eq.le⟩

/-- Whenever `1 ≤ y`, the unit-circle condition is redundant on `fdCusp y`, so `fdCusp y` equals
the full vertical strip `{τ : ℍ | |τ.re| ≤ 1 / 2 ∧ y < τ.im}`. -/
theorem fdCusp_eq_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    fdCusp y = {τ : ℍ | |τ.re| ≤ 1 / 2 ∧ y < τ.im} := by
  ext τ
  simp only [mem_fdCusp_iff, fd, mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, hre⟩, him⟩ ↦ ⟨hre, him⟩, fun ⟨hre, him⟩ ↦ ⟨⟨?_, hre⟩, him⟩⟩
  rw [Complex.normSq_apply, coe_re, coe_im]
  nlinarith [sq_nonneg τ.re]

/-- For every `y` with `Real.sqrt 3 / 2 ≤ y` and `y < 1`, the cusp tail `fdCusp y` is a strictly
proper subset of the vertical strip `{τ : ℍ | |τ.re| ≤ 1 / 2 ∧ y < τ.im}`. -/
theorem fdCusp_ssubset_of_lt_one {y : ℝ} (hy0 : Real.sqrt 3 / 2 ≤ y) (hy1 : y < 1) :
    fdCusp y ⊂ {τ : ℍ | |τ.re| ≤ 1 / 2 ∧ y < τ.im} := by
  refine LE.le.ssubset_of_not_superset (fun τ hτ ↦ ⟨hτ.1.2, hτ.2⟩) ?_
  intro hsub
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy0
  let τ₀ : ℍ := ⟨⟨0, (y + 1) / 2⟩, by dsimp; linarith⟩
  have hmem : τ₀ ∈ {τ : ℍ | |τ.re| ≤ 1 / 2 ∧ y < τ.im} := by
    simp only [mem_ofPred_eq, τ₀, mk_re, mk_im, abs_zero]
    exact ⟨by norm_num, by linarith⟩
  have hfd := (hsub hmem).1.1
  rw [Complex.normSq_apply] at hfd
  dsimp [τ₀] at hfd
  nlinarith

/-! ### Exact Hyperbolic Volume of `𝒟^{> y}` and `𝒟_y` -/

/-- For `a ≤ b` and `0 < y`, the hyperbolic measure of the vertical strip
`{τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ y < τ.im}` equals `ENNReal.ofReal ((b - a) / y)`. -/
theorem volume_verticalStrip {a b y : ℝ} (hab : a ≤ b) (hy : 0 < y) :
    (volume : Measure ℍ) {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ y < τ.im} =
      ENNReal.ofReal ((b - a) / y) := by
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Ioi y
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Ioi
  have himage : (↑) '' {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ y < τ.im} =
      Complex.measurableEquivRealProd ⁻¹' R := by
    ext w
    simp only [mem_image, mem_ofPred_eq, mem_preimage, Complex.measurableEquivRealProd_apply,
      R, mem_prod, mem_Icc, mem_Ioi]
    refine ⟨?_, fun ⟨⟨ha, hb⟩, hwy⟩ ↦ ⟨⟨w, hy.trans hwy⟩, ⟨ha, hb, hwy⟩, rfl⟩⟩
    rintro ⟨τ, ⟨ha, hb, hτy⟩, rfl⟩
    exact ⟨⟨ha, hb⟩, hτy⟩
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)
  have hFm : Measurable F := by fun_prop
  have hinner : ∀ x : ℝ, ∫⁻ η, R.indicator F (x, η) =
      (Icc a b).indicator (fun _ ↦ ENNReal.ofReal y⁻¹) x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · have h : (fun η ↦ R.indicator F (x, η)) = (Ioi y).indicator
          fun η ↦ (((1 / ‖η‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) :=
        funext fun η ↦ by simp [Set.indicator_apply, R, hx, F]
      rw [h, lintegral_indicator measurableSet_Ioi, Set.indicator_of_mem hx,
        TauCeti.lintegral_Ioi_inv_sq hy]
    · have h : (fun η ↦ R.indicator F (x, η)) = fun _ ↦ 0 := funext fun η ↦ by simp [R, hx]
      rw [h, lintegral_zero, Set.indicator_of_notMem hx]
  rw [UpperHalfPlane.volume_eq_lintegral, himage]
  refine (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding F _).trans ?_
  rw [Measure.volume_eq_prod, ← lintegral_indicator hRm,
    lintegral_prod _ (hFm.indicator hRm).aemeasurable]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul' (sub_nonneg.mpr hab), div_eq_mul_inv, mul_comm]

private theorem measurableSet_fdCusp (y : ℝ) : MeasurableSet (fdCusp y) :=
  isClosed_fd.measurableSet.inter (isOpen_lt continuous_const continuous_im).measurableSet

private theorem volume_truncatedFundamentalDomain_add_volume_fdCusp (y : ℝ) :
    (volume : Measure ℍ) (truncatedFundamentalDomain y) + (volume : Measure ℍ) (fdCusp y) =
      ENNReal.ofReal (Real.pi / 3) := by
  rw [← measure_union (disjoint_truncatedFundamentalDomain_fdCusp y) (measurableSet_fdCusp y),
    truncatedFundamentalDomain_union_fdCusp, volume_fd]

private theorem measure_eq_of_subset_of_subset_union_null {S T N : Set ℍ}
    (hsub : S ⊆ T) (hsup : T ⊆ S ∪ N) (hnull : (volume : Measure ℍ) N = 0) :
    (volume : Measure ℍ) S = (volume : Measure ℍ) T := by
  refine le_antisymm (measure_mono hsub) ?_
  calc (volume : Measure ℍ) T ≤ (volume : Measure ℍ) (S ∪ N) := measure_mono hsup
    _ ≤ (volume : Measure ℍ) S + (volume : Measure ℍ) N := measure_union_le S N
    _ = (volume : Measure ℍ) S := by rw [hnull, add_zero]

/-- For `1 ≤ y`, the cusp tail `fdCusp y` has hyperbolic measure `ENNReal.ofReal (1 / y)`. -/
theorem volume_fdCusp_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    (volume : Measure ℍ) (fdCusp y) = ENNReal.ofReal (1 / y) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hset : fdCusp y = {τ : ℍ | -(1 / 2) ≤ τ.re ∧ τ.re ≤ 1 / 2 ∧ y < τ.im} := by
    rw [fdCusp_eq_of_one_le hy]
    ext τ
    simp only [mem_ofPred_eq, abs_le, and_assoc]
  rw [hset, volume_verticalStrip (by norm_num) hy_pos]
  norm_num

/-- For `1 ≤ y`, the truncated fundamental domain `truncatedFundamentalDomain y` has hyperbolic
measure `ENNReal.ofReal (Real.pi / 3 - 1 / y)`. -/
theorem volume_truncatedFundamentalDomain_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    (volume : Measure ℍ) (truncatedFundamentalDomain y) =
      ENNReal.ofReal (Real.pi / 3 - 1 / y) := by
  have hsum := volume_truncatedFundamentalDomain_add_volume_fdCusp y
  rw [volume_fdCusp_of_one_le hy] at hsum
  have hnonneg : 0 ≤ 1 / y := by positivity
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum, ← ENNReal.ofReal_sub _ hnonneg]

private theorem three_div_four_le_sq_of_sqrt_three_div_two_le {y : ℝ}
    (hy0 : Real.sqrt 3 / 2 ≤ y) : 3 / 4 ≤ y ^ 2 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy0
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [(sq_le_sq₀ (by positivity) hy_pos.le).mpr hy0]

/-- For `Real.sqrt 3 / 2 ≤ y` and `y ≤ 1`, the cusp tail `fdCusp y` has hyperbolic measure
`ENNReal.ofReal (2 * Real.arcsin (Real.sqrt (1 - y ^ 2)) + (1 - 2 * Real.sqrt (1 - y ^ 2)) / y)`. -/
theorem volume_fdCusp_of_mem_Icc {y : ℝ} (hy0 : Real.sqrt 3 / 2 ≤ y) (hy1 : y ≤ 1) :
    (volume : Measure ℍ) (fdCusp y) =
      ENNReal.ofReal (2 * Real.arcsin (Real.sqrt (1 - y ^ 2)) +
        (1 - 2 * Real.sqrt (1 - y ^ 2)) / y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy0
  let s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hy_sq_ge : 3 / 4 ≤ y ^ 2 := three_div_four_le_sq_of_sqrt_three_div_two_le hy0
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_le_half : s ≤ 1 / 2 :=
    le_of_sq_le_sq (by linarith : s ^ 2 ≤ (1 / 2) ^ 2) (by norm_num)
  let S_mid : Set ℍ := {τ : ℍ | -s < τ.re ∧ τ.re < s ∧ 1 ≤ Complex.normSq (τ : ℂ)}
  let S_left : Set ℍ := {τ : ℍ | -(1 / 2) ≤ τ.re ∧ τ.re < -s ∧ y < τ.im}
  let S_right : Set ℍ := {τ : ℍ | s < τ.re ∧ τ.re ≤ 1 / 2 ∧ y < τ.im}
  have hnull_pair : (volume : Measure ℍ) ({τ : ℍ | τ.re = -s} ∪ {τ : ℍ | τ.re = s}) = 0 :=
    measure_union_null (TauCeti.UpperHalfPlane.volume_setOf_re_eq _)
      (TauCeti.UpperHalfPlane.volume_setOf_re_eq _)
  have hmid_vol : (volume : Measure ℍ) S_mid = ENNReal.ofReal (2 * Real.arcsin s) := by
    have heq := measure_eq_of_subset_of_subset_union_null (S := S_mid)
      (T := TauCeti.UpperHalfPlane.idealRegion (-s) s)
      (fun τ h ↦
        (TauCeti.UpperHalfPlane.mem_idealRegion_iff (-s) s τ).mpr ⟨h.1.le, h.2.1.le, h.2.2⟩)
      (fun τ hτ ↦ by
        obtain ⟨h1', h2', h3'⟩ := (TauCeti.UpperHalfPlane.mem_idealRegion_iff (-s) s τ).mp hτ
        rcases eq_or_lt_of_le h1' with h1 | h1
        · exact Or.inr (Or.inl h1.symm)
        · exact (lt_or_eq_of_le h2').imp (fun h2 ↦ ⟨h1, h2, h3'⟩) Or.inr)
      hnull_pair
    rw [heq, TauCeti.UpperHalfPlane.volume_idealRegion (by linarith) (by linarith) (by linarith),
      Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]
    congr 1
    ring
  have hleft_vol : (volume : Measure ℍ) S_left = ENNReal.ofReal ((1 / 2 - s) / y) := by
    have heq := measure_eq_of_subset_of_subset_union_null (S := S_left)
      (T := {τ : ℍ | -(1 / 2) ≤ τ.re ∧ τ.re ≤ -s ∧ y < τ.im})
      (fun τ h ↦ ⟨h.1, h.2.1.le, h.2.2⟩)
      (fun τ h ↦ (lt_or_eq_of_le h.2.1).imp (fun hlt ↦ ⟨h.1, hlt, h.2.2⟩) id)
      (TauCeti.UpperHalfPlane.volume_setOf_re_eq _)
    rw [heq, volume_verticalStrip (by linarith) hy_pos]
    congr 1
    ring
  have hright_vol : (volume : Measure ℍ) S_right = ENNReal.ofReal ((1 / 2 - s) / y) := by
    have heq := measure_eq_of_subset_of_subset_union_null (S := S_right)
      (T := {τ : ℍ | s ≤ τ.re ∧ τ.re ≤ 1 / 2 ∧ y < τ.im})
      (fun τ h ↦ ⟨h.1.le, h.2.1, h.2.2⟩)
      (fun τ h ↦ (eq_or_lt_of_le h.1).symm.imp (fun hlt ↦ ⟨hlt, h.2.1, h.2.2⟩) Eq.symm)
      (TauCeti.UpperHalfPlane.volume_setOf_re_eq _)
    rw [heq, volume_verticalStrip hs_le_half hy_pos]
  have hmeas_mid : MeasurableSet S_mid := by
    simp only [S_mid, Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_re).measurableSet.inter
      ((isOpen_lt continuous_re continuous_const).measurableSet.inter
        (isClosed_le continuous_const
          (Complex.continuous_normSq.comp continuous_coe)).measurableSet)
  have hmeas_right : MeasurableSet S_right := by
    simp only [S_right, Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_re).measurableSet.inter
      ((isClosed_le continuous_re continuous_const).measurableSet.inter
        (isOpen_lt continuous_const continuous_im).measurableSet)
  have hdisj_lm : Disjoint S_left S_mid :=
    Set.disjoint_left.mpr fun τ hl hm ↦ not_lt.mpr hl.2.1.le hm.1
  have hdisj_lmr : Disjoint (S_left ∪ S_mid) S_right :=
    Set.disjoint_left.mpr fun _ hlm hr ↦
      hlm.elim (fun hl ↦ by linarith [hl.2.1, hr.1, hs_nonneg]) (fun hm ↦ not_lt.mpr hm.2.1.le hr.1)
  have hsub_cusp : S_left ∪ S_mid ∪ S_right ⊆ fdCusp y := by
    rintro τ ((hl | hm) | hr)
    · refine ⟨⟨?_, abs_le.mpr ⟨hl.1, by linarith [hl.2.1, hs_le_half]⟩⟩, hl.2.2⟩
      rw [Complex.normSq_apply, coe_re, coe_im]
      nlinarith [hl.2.1, hs_nonneg, hl.2.2, hy_pos]
    · refine ⟨⟨hm.2.2, abs_le.mpr ⟨by linarith [hm.1, hs_le_half],
        by linarith [hm.2.1, hs_le_half]⟩⟩, ?_⟩
      have hre_sq : τ.re ^ 2 < s ^ 2 := by
        rw [sq_lt_sq, abs_of_nonneg hs_nonneg]
        exact abs_lt.mpr ⟨hm.1, hm.2.1⟩
      have hns := hm.2.2
      rw [Complex.normSq_apply, coe_re, coe_im] at hns
      nlinarith [τ.im_pos, hy_pos]
    · refine ⟨⟨?_, abs_le.mpr ⟨by linarith [hr.1, hs_le_half], hr.2.1⟩⟩, hr.2.2⟩
      rw [Complex.normSq_apply, coe_re, coe_im]
      nlinarith [hr.1, hs_nonneg, hr.2.2, hy_pos]
  have hsup_cusp : fdCusp y ⊆
      (S_left ∪ S_mid ∪ S_right) ∪ ({τ : ℍ | τ.re = -s} ∪ {τ : ℍ | τ.re = s}) := by
    intro τ ⟨⟨hns, hre⟩, him⟩
    obtain ⟨hre1, hre2⟩ := abs_le.mp hre
    rcases lt_trichotomy τ.re (-s) with hlt1 | heq1 | hgt1
    · exact Or.inl (Or.inl (Or.inl ⟨hre1, hlt1, him⟩))
    · exact Or.inr (Or.inl heq1)
    · rcases lt_trichotomy τ.re s with hlt2 | heq2 | hgt2
      · exact Or.inl (Or.inl (Or.inr ⟨hgt1, hlt2, hns⟩))
      · exact Or.inr (Or.inr heq2)
      · exact Or.inl (Or.inr ⟨hgt2, hre2, him⟩)
  have hcusp_eq : (volume : Measure ℍ) (fdCusp y) =
      (volume : Measure ℍ) (S_left ∪ S_mid ∪ S_right) :=
    (measure_eq_of_subset_of_subset_union_null hsub_cusp hsup_cusp hnull_pair).symm
  rw [hcusp_eq, measure_union hdisj_lmr hmeas_right, measure_union hdisj_lm hmeas_mid,
    hleft_vol, hmid_vol, hright_vol]
  have ha1 : 0 ≤ (1 / 2 - s) / y := div_nonneg (by linarith) hy_pos.le
  have ha2 : 0 ≤ 2 * Real.arcsin s := mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr hs_nonneg)
  rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add (add_nonneg ha1 ha2) ha1]
  congr 1; ring

/-- For `Real.sqrt 3 / 2 ≤ y` and `y ≤ 1`, the truncated fundamental domain
`truncatedFundamentalDomain y` has hyperbolic measure
`ENNReal.ofReal (Real.pi / 3 - 2 * Real.arcsin (Real.sqrt (1 - y ^ 2)) -
  (1 - 2 * Real.sqrt (1 - y ^ 2)) / y)`. -/
theorem volume_truncatedFundamentalDomain_of_mem_Icc {y : ℝ}
    (hy0 : Real.sqrt 3 / 2 ≤ y) (hy1 : y ≤ 1) :
    (volume : Measure ℍ) (truncatedFundamentalDomain y) =
      ENNReal.ofReal (Real.pi / 3 - 2 * Real.arcsin (Real.sqrt (1 - y ^ 2)) -
        (1 - 2 * Real.sqrt (1 - y ^ 2)) / y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy0
  have hy_sq_ge : 3 / 4 ≤ y ^ 2 := three_div_four_le_sq_of_sqrt_three_div_two_le hy0
  have hs_le_half : Real.sqrt (1 - y ^ 2) ≤ 1 / 2 := by
    have hs_sq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
    exact le_of_sq_le_sq (by linarith : Real.sqrt (1 - y ^ 2) ^ 2 ≤ (1 / 2) ^ 2) (by norm_num)
  have hsum := volume_truncatedFundamentalDomain_add_volume_fdCusp y
  rw [volume_fdCusp_of_mem_Icc hy0 hy1] at hsum
  have hnonneg :
      0 ≤ 2 * Real.arcsin (Real.sqrt (1 - y ^ 2)) + (1 - 2 * Real.sqrt (1 - y ^ 2)) / y :=
    add_nonneg (mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)))
      (div_nonneg (by linarith) hy_pos.le)
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum,
    ← ENNReal.ofReal_sub (Real.pi / 3) hnonneg]
  congr 1; ring

/-- For `y ≤ Real.sqrt 3 / 2`, the truncated fundamental domain `truncatedFundamentalDomain y`
has hyperbolic measure `0`. -/
theorem volume_truncatedFundamentalDomain_of_le {y : ℝ} (hy : y ≤ Real.sqrt 3 / 2) :
    (volume : Measure ℍ) (truncatedFundamentalDomain y) = 0 := by
  rcases lt_or_eq_of_le hy with hlt | rfl
  · rw [truncatedFundamentalDomain_eq_empty_iff.mpr hlt, measure_empty]
  · rw [truncatedFundamentalDomain_sqrt_three_div_two, Set.insert_eq,
      measure_union_null (measure_singleton _) (measure_singleton _)]

/-- Across all real truncation heights `y`, the truncated fundamental domain has strictly positive
hyperbolic measure if and only if `Real.sqrt 3 / 2 < y`. -/
theorem volume_truncatedFundamentalDomain_pos_iff {y : ℝ} :
    0 < (volume : Measure ℍ) (truncatedFundamentalDomain y) ↔ Real.sqrt 3 / 2 < y := by
  refine ⟨fun hpos ↦ ?_, fun hy ↦ ?_⟩
  · by_contra! hle
    exact hpos.ne' (volume_truncatedFundamentalDomain_of_le hle)
  · let y₀ : ℝ := min y 1
    have hy₀_gt : Real.sqrt 3 / 2 < y₀ := lt_min hy (by
      have : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith)
    have hy₀_pos : 0 < y₀ := lt_trans (by positivity) hy₀_gt
    have hy₀_le_one : y₀ ≤ 1 := min_le_right y 1
    have hy₀_sq_gt : 3 / 4 < y₀ ^ 2 := by
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [(sq_lt_sq₀ (by positivity) hy₀_pos.le).mpr hy₀_gt]
    let s₀ : ℝ := Real.sqrt (1 - y₀ ^ 2)
    have hs₀_nonneg : 0 ≤ s₀ := Real.sqrt_nonneg _
    have hs₀_lt : s₀ < 1 / 2 := by
      dsimp only [s₀]
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    let ξ₀ : ℝ := (s₀ + 1 / 2) / 2
    have hξ₀_gt : s₀ < ξ₀ := by dsimp only [ξ₀]; linarith
    have hξ₀_lt : ξ₀ < 1 / 2 := by dsimp only [ξ₀]; linarith
    have hξ₀_nonneg : 0 ≤ ξ₀ := by linarith
    have hsqrt_ξ₀_lt : Real.sqrt (1 - ξ₀ ^ 2) < y₀ := by
      rw [Real.sqrt_lt' hy₀_pos]
      have hs₀_sq : s₀ ^ 2 = 1 - y₀ ^ 2 := Real.sq_sqrt (by nlinarith)
      have hlt_sq : s₀ ^ 2 < ξ₀ ^ 2 := sq_lt_sq₀ hs₀_nonneg hξ₀_nonneg |>.mpr hξ₀_gt
      linarith
    have hsqrt_ξ₀_pos : 0 < Real.sqrt (1 - ξ₀ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    let τ₀ : ℍ := ⟨⟨ξ₀, (y₀ + Real.sqrt (1 - ξ₀ ^ 2)) / 2⟩, by dsimp; linarith⟩
    let U : Set ℍ := 𝒟ᵒ ∩ {τ : ℍ | τ.im < y₀}
    have hU_open : IsOpen U := isOpen_fdo.inter (isOpen_lt continuous_im continuous_const)
    have hU_nonempty : U.Nonempty := by
      refine ⟨τ₀, ⟨?_, ?_⟩, ?_⟩
      · rw [Complex.normSq_apply]
        dsimp [τ₀]
        have hsq : Real.sqrt (1 - ξ₀ ^ 2) ^ 2 = 1 - ξ₀ ^ 2 := Real.sq_sqrt (by nlinarith)
        have : Real.sqrt (1 - ξ₀ ^ 2) < (y₀ + Real.sqrt (1 - ξ₀ ^ 2)) / 2 := by linarith
        nlinarith
      · dsimp [τ₀, UpperHalfPlane.re]
        exact abs_lt.mpr ⟨by linarith, hξ₀_lt⟩
      · dsimp [τ₀, UpperHalfPlane.im]
        linarith
    have hU_sub : U ⊆ truncatedFundamentalDomain y := fun τ ⟨hτ, him⟩ ↦
      ⟨fdo_subset_fd hτ, him.le.trans (min_le_left y 1)⟩
    exact (hU_open.measure_pos volume hU_nonempty).trans_le (measure_mono hU_sub)

/-- As `y → +∞`, the hyperbolic measure of `truncatedFundamentalDomain y` converges to
`ENNReal.ofReal (Real.pi / 3)`. -/
theorem tendsto_volume_truncatedFundamentalDomain_atTop :
    Tendsto (fun y : ℝ ↦ (volume : Measure ℍ) (truncatedFundamentalDomain y))
      atTop (𝓝 (ENNReal.ofReal (Real.pi / 3))) := by
  have hlim : Tendsto (fun y : ℝ ↦ ENNReal.ofReal (Real.pi / 3 - 1 / y))
      atTop (𝓝 (ENNReal.ofReal (Real.pi / 3))) := by
    have h1 : Tendsto (fun y : ℝ ↦ Real.pi / 3 - 1 / y) atTop (𝓝 (Real.pi / 3 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  exact (volume_truncatedFundamentalDomain_of_one_le hy).symm

/-- As `y → +∞`, the hyperbolic measure of `truncatedFundamentalDomain y` converges to the
hyperbolic measure `(volume : Measure ℍ) 𝒟` of the full fundamental domain. -/
theorem tendsto_volume_truncatedFundamentalDomain_atTop_volume_fd :
    Tendsto (fun y : ℝ ↦ (volume : Measure ℍ) (truncatedFundamentalDomain y))
      atTop (𝓝 ((volume : Measure ℍ) 𝒟)) := by
  rw [volume_fd]
  exact tendsto_volume_truncatedFundamentalDomain_atTop

/-! ### Height Reciprocity, Collar Isolation, and Orbit Height Maximization -/

private theorem normSq_denom_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    Complex.normSq (denom γ τ) =
      ((γ 1 0 : ℝ) * τ.re + γ 1 1) ^ 2 + ((γ 1 0 : ℝ) * τ.im) ^ 2 := by
  rw [denom_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, coe_re, coe_im, zero_mul, sub_zero, add_zero]
  ring

/-- Height reciprocity upper bound: for `γ ∈ SL(2, ℤ)` with nonzero lower-left entry `γ 1 0 ≠ 0`
and every `τ : ℍ`, `(γ • τ).im * τ.im ≤ 1 / (γ 1 0 : ℝ) ^ 2`. -/
theorem im_smul_mul_im_le_one_div_sq {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) (τ : ℍ) :
    (γ • τ).im * τ.im ≤ 1 / (γ 1 0 : ℝ) ^ 2 := by
  have hc_real : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hden_pos : 0 < Complex.normSq (denom γ τ) := normSq_denom_pos γ τ.im_ne_zero
  rw [im_smul_eq_div_normSq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  calc τ.im * τ.im
      = 1 / (γ 1 0 : ℝ) ^ 2 * ((γ 1 0 : ℝ) * τ.im) ^ 2 := by field_simp [hc_real]
    _ ≤ 1 / (γ 1 0 : ℝ) ^ 2 * Complex.normSq (denom γ τ) := by
        gcongr
        rw [normSq_denom_eq]
        nlinarith [sq_nonneg ((γ 1 0 : ℝ) * τ.re + γ 1 1)]

/-- For `γ ∈ SL(2, ℤ)` with `γ 1 0 ≠ 0`, `1 / (γ 1 0 : ℝ) ^ 2 ≤ 1`. -/
theorem one_div_c_sq_le_one {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) :
    1 / (γ 1 0 : ℝ) ^ 2 ≤ 1 := by
  have hc_sq : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
    have hcast : (1 : ℝ) ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    nlinarith [sq_abs (γ 1 0 : ℝ)]
  exact div_le_one_of_le₀ hc_sq (sq_nonneg _)

/-- Equality in height reciprocity: for `γ ∈ SL(2, ℤ)` with `γ 1 0 ≠ 0` and `τ : ℍ`,
`(γ • τ).im * τ.im = 1 / (γ 1 0 : ℝ) ^ 2` holds if and only if
`τ.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)`. -/
theorem im_smul_mul_im_eq_one_div_sq_iff {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) (τ : ℍ) :
    (γ • τ).im * τ.im = 1 / (γ 1 0 : ℝ) ^ 2 ↔ τ.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) := by
  have hc_real : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hden_pos : 0 < Complex.normSq (denom γ τ) := normSq_denom_pos γ τ.im_ne_zero
  have hsq_pos : 0 < (γ 1 0 : ℝ) ^ 2 := sq_pos_of_ne_zero hc_real
  rw [im_smul_eq_div_normSq, div_mul_eq_mul_div, div_eq_div_iff hden_pos.ne' hsq_pos.ne',
    one_mul, normSq_denom_eq]
  constructor
  · intro h
    have hlin_sq : ((γ 1 0 : ℝ) * τ.re + γ 1 1) ^ 2 = 0 := by
      have : τ.im * τ.im * (γ 1 0 : ℝ) ^ 2 = ((γ 1 0 : ℝ) * τ.im) ^ 2 := by ring
      linarith
    rw [eq_div_iff hc_real]
    linarith [sq_eq_zero_iff.mp hlin_sq]
  · intro hre
    have hlin : (γ 1 0 : ℝ) * τ.re + γ 1 1 = 0 := by
      rw [hre]
      field_simp [hc_real]
      ring
    rw [hlin]
    ring

/-- Collar isolation at infinity (entry form): if `1 < τ.im` and `1 ≤ (γ • τ).im` for
`γ ∈ SL(2, ℤ)`, then `γ 1 0 = 0`. -/
theorem c_eq_zero_of_one_lt_im_of_one_le_im_smul {γ : SL(2, ℤ)} {τ : ℍ}
    (hτ : 1 < τ.im) (hγτ : 1 ≤ (γ • τ).im) : γ 1 0 = 0 := by
  by_contra hc
  have hprod : (γ • τ).im * τ.im ≤ 1 :=
    (im_smul_mul_im_le_one_div_sq hc τ).trans (one_div_c_sq_le_one hc)
  nlinarith

/-- Collar isolation at infinity (translation decomposition): if `1 < τ.im` and `1 ≤ (γ • τ).im`
for `γ ∈ SL(2, ℤ)`, then `γ = ± T ^ n` for some integer `n : ℤ`. -/
theorem exists_eq_T_zpow_or_neg_T_zpow_of_one_lt_im_of_one_le_im_smul {γ : SL(2, ℤ)} {τ : ℍ}
    (hτ : 1 < τ.im) (hγτ : 1 ≤ (γ • τ).im) :
    ∃ n : ℤ, γ = T ^ n ∨ γ = -T ^ n := by
  have hc : γ 1 0 = 0 := c_eq_zero_of_one_lt_im_of_one_le_im_smul hτ hγτ
  rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
  · exact ⟨γ 0 1, Or.inl h⟩
  · exact ⟨-γ 0 1, Or.inr h⟩

/-- Collar isolation at infinity (height preservation): if `1 < τ.im` and `1 ≤ (γ • τ).im` for
`γ ∈ SL(2, ℤ)`, then `(γ • τ).im = τ.im`. -/
theorem im_smul_eq_im_of_one_lt_im_of_one_le_im_smul {γ : SL(2, ℤ)} {τ : ℍ}
    (hτ : 1 < τ.im) (hγτ : 1 ≤ (γ • τ).im) :
    (γ • τ).im = τ.im := by
  obtain ⟨n, rfl | rfl⟩ :=
    exists_eq_T_zpow_or_neg_T_zpow_of_one_lt_im_of_one_le_im_smul hτ hγτ
  · exact im_T_zpow_smul τ n
  · rw [SL_neg_smul, im_T_zpow_smul]

private theorem normSq_denom_ge_of_abs_c_ge_two {τ : ℍ} (h3 : 3 ≤ 4 * τ.im ^ 2)
    {γ : SL(2, ℤ)} (hc2 : 2 ≤ |γ 1 0|) : 3 ≤ Complex.normSq (denom γ τ) := by
  have hc_sq : (4 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
    have hc_r : (2 : ℝ) ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast hc2
    have hsq := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr hc_r
    rw [sq_abs] at hsq
    linarith
  rw [normSq_denom_eq]
  have hcy_sq : ((γ 1 0 : ℝ) * τ.im) ^ 2 = (γ 1 0 : ℝ) ^ 2 * τ.im ^ 2 := by ring
  nlinarith [sq_nonneg ((γ 1 0 : ℝ) * τ.re + γ 1 1), sq_nonneg τ.im]

private theorem normSq_denom_of_abs_c_eq_one {τ : ℍ} {γ : SL(2, ℤ)} (hc : |γ 1 0| = 1) :
    Complex.normSq (denom γ τ) = ((γ 1 0 : ℝ) * τ.re + γ 1 1) ^ 2 + τ.im ^ 2 := by
  have hc_sq : (γ 1 0 : ℝ) ^ 2 = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc with hc' | hc' <;> simp [hc']
  rw [normSq_denom_eq, mul_pow, hc_sq, one_mul]

/-- For every `τ ∈ 𝒟` and every `γ ∈ SL(2, ℤ)`, the automorphy factor satisfies
`1 ≤ Complex.normSq (denom γ τ)`. -/
theorem one_le_normSq_denom_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) (γ : SL(2, ℤ)) :
    1 ≤ Complex.normSq (denom γ τ) := by
  have h3 : 3 ≤ 4 * τ.im ^ 2 := three_le_four_mul_im_sq_of_mem_fd hτ
  rcases eq_or_ne (γ 1 0) 0 with hc0 | hc0
  · have hd : IsUnit (γ 1 1) := isCoprime_zero_left.mp (hc0 ▸ bottom_row_coprime γ)
    have hd_sq : (γ 1 1 : ℝ) ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hd with hd1 | hd1 <;> simp [hd1]
    rw [normSq_denom_eq]
    simp [hc0, hd_sq]
  · rcases lt_or_ge |γ 1 0| 2 with hc1 | hc2
    · have hc_abs : |γ 1 0| = 1 := by
        have := Int.one_le_abs hc0
        omega
      rw [normSq_denom_of_abs_c_eq_one hc_abs]
      rcases eq_or_ne (γ 1 1) 0 with hd0 | hd0
      · have h1 := hτ.1
        rw [Complex.normSq_apply, coe_re, coe_im] at h1
        have hc_sq : (γ 1 0 : ℝ) ^ 2 = 1 := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc_abs with hc' | hc' <;> simp [hc']
        simp only [hd0, Int.cast_zero, add_zero, mul_pow, hc_sq, one_mul]
        nlinarith
      · have hd_abs : (1 : ℝ) ≤ |(γ 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
        have hc_r : |(γ 1 0 : ℝ)| = 1 := by exact_mod_cast hc_abs
        have hcx : |(γ 1 0 : ℝ) * τ.re| ≤ 1 / 2 := by rw [abs_mul, hc_r, one_mul]; exact hτ.2
        have hlin : (1 / 2 : ℝ) ≤ |(γ 1 0 : ℝ) * τ.re + γ 1 1| := by
          have htri := abs_sub_abs_le_abs_add (γ 1 1 : ℝ) ((γ 1 0 : ℝ) * τ.re)
          rw [add_comm] at htri
          linarith
        have hlin_sq : (1 / 2) ^ 2 ≤ ((γ 1 0 : ℝ) * τ.re + γ 1 1) ^ 2 := by
          simpa only [sq_abs] using (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr hlin
        nlinarith
    · linarith [normSq_denom_ge_of_abs_c_ge_two h3 hc2]

/-- Every point `τ ∈ 𝒟` maximizes imaginary part along its entire `SL(2, ℤ)`-orbit:
`(γ • τ).im ≤ τ.im` for all `γ ∈ SL(2, ℤ)`. -/
theorem im_smul_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) (γ : SL(2, ℤ)) :
    (γ • τ).im ≤ τ.im := by
  rw [im_smul_eq_div_normSq]
  exact div_le_self τ.im_pos.le (one_le_normSq_denom_of_mem_fd hτ γ)

/-- For every `τ ∈ 𝒟ᵒ` in the open fundamental domain and every `γ ∈ SL(2, ℤ)` with `γ 1 0 ≠ 0`,
`1 < Complex.normSq (denom γ τ)`. -/
theorem one_lt_normSq_denom_of_mem_fdo {τ : ℍ} (hτ : τ ∈ 𝒟ᵒ) {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) :
    1 < Complex.normSq (denom γ τ) := by
  have h3 : 3 < 4 * τ.im ^ 2 := three_lt_four_mul_im_sq_of_mem_fdo hτ
  rcases lt_or_ge |γ 1 0| 2 with hc1 | hc2
  · have hc_abs : |γ 1 0| = 1 := by
      have := Int.one_le_abs hc
      omega
    rw [normSq_denom_of_abs_c_eq_one hc_abs]
    rcases eq_or_ne (γ 1 1) 0 with hd0 | hd0
    · have h1 := hτ.1
      rw [Complex.normSq_apply, coe_re, coe_im] at h1
      have hc_sq : (γ 1 0 : ℝ) ^ 2 = 1 := by
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc_abs with hc' | hc' <;> simp [hc']
      simp only [hd0, Int.cast_zero, add_zero, mul_pow, hc_sq, one_mul]
      nlinarith
    · have hd_abs : (1 : ℝ) ≤ |(γ 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
      have hc_r : |(γ 1 0 : ℝ)| = 1 := by exact_mod_cast hc_abs
      have hcx : |(γ 1 0 : ℝ) * τ.re| < 1 / 2 := by rw [abs_mul, hc_r, one_mul]; exact hτ.2
      have hlin : (1 / 2 : ℝ) < |(γ 1 0 : ℝ) * τ.re + γ 1 1| := by
        have htri := abs_sub_abs_le_abs_add (γ 1 1 : ℝ) ((γ 1 0 : ℝ) * τ.re)
        rw [add_comm] at htri
        linarith
      have hlin_sq : (1 / 2) ^ 2 < ((γ 1 0 : ℝ) * τ.re + γ 1 1) ^ 2 := by
        simpa only [sq_abs] using (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mpr hlin
      nlinarith
  · linarith [normSq_denom_ge_of_abs_c_ge_two h3.le hc2]

/-- Strict orbit height decrease off the cusp stabilizer: for `τ ∈ 𝒟ᵒ` and `γ ∈ SL(2, ℤ)` with
`γ 1 0 ≠ 0`, `(γ • τ).im < τ.im`. -/
theorem im_smul_lt_im_of_mem_fdo {τ : ℍ} (hτ : τ ∈ 𝒟ᵒ) {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) :
    (γ • τ).im < τ.im := by
  rw [im_smul_eq_div_normSq]
  exact div_lt_self τ.im_pos (one_lt_normSq_denom_of_mem_fdo hτ hc)

/-- For every `SL(2, ℤ)`-orbit `q`, the set of imaginary parts `{z.im | Quotient.mk'' z = q}` is
nonempty. -/
theorem image_im_orbit_nonempty (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    (UpperHalfPlane.im ''
      {z : ℍ | (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = q}).Nonempty := by
  obtain ⟨τ₀, hq, -⟩ := TauCeti.ModularGroup.exists_rep_mem_fd q
  exact ⟨τ₀.im, τ₀, hq, rfl⟩

/-- For every `SL(2, ℤ)`-orbit `q`, the set of imaginary parts `{z.im | Quotient.mk'' z = q}` is
bounded above. -/
theorem bddAbove_image_im_orbit (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    BddAbove (UpperHalfPlane.im ''
      {z : ℍ | (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = q}) := by
  obtain ⟨τ₀, hq, hτ₀⟩ := TauCeti.ModularGroup.exists_rep_mem_fd q
  refine ⟨τ₀.im, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨γ, rfl⟩ : ∃ γ : SL(2, ℤ), γ • τ₀ = z := Quotient.exact' (hz.trans hq.symm)
  exact im_smul_le_im_of_mem_fd hτ₀ γ

/-- For every point `τ ∈ 𝒟`, the maximal height of its `SL(2, ℤ)`-orbit equals `τ.im`. -/
theorem maxOrbitHeight_mk_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) :
    maxOrbitHeight (Quotient.mk'' τ) = τ.im := by
  rw [maxOrbitHeight_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (image_im_orbit_nonempty _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨γ, rfl⟩ : ∃ γ : SL(2, ℤ), γ • τ = z := Quotient.exact' hz
    exact im_smul_le_im_of_mem_fd hτ γ
  · exact le_csSup (bddAbove_image_im_orbit _) ⟨τ, rfl, rfl⟩

/-- For every real height `y`, the image of `truncatedFundamentalDomain y` in the modular orbit
quotient `SL(2, ℤ) \ ℍ` is precisely the sublevel set `{q | maxOrbitHeight q ≤ y}`. -/
theorem image_mk_truncatedFundamentalDomain (y : ℝ) :
    (fun τ : ℍ ↦ (Quotient.mk'' τ : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ)) ''
      truncatedFundamentalDomain y = {q | maxOrbitHeight q ≤ y} := by
  ext q
  simp only [mem_image, mem_truncatedFundamentalDomain_iff, mem_ofPred_eq]
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨τ, ⟨hτ, him⟩, rfl⟩
    rwa [maxOrbitHeight_mk_of_mem_fd hτ]
  · obtain ⟨τ₀, rfl, hτ₀⟩ := TauCeti.ModularGroup.exists_rep_mem_fd q
    rw [maxOrbitHeight_mk_of_mem_fd hτ₀] at hq
    exact ⟨τ₀, ⟨hτ₀, hq⟩, rfl⟩

/-! ### Finiteness of High Bottom Rows and Siegel-Set Transporters -/

/-- The Siegel-set transporter $\Sigma(\tau; R, h) = \{\gamma \in \mathrm{SL}_2(\mathbb{Z}) :
|\mathrm{Re}(\gamma \cdot \tau)| \le R \text{ and } h \le \mathrm{Im}(\gamma \cdot \tau)\}$
carrying `τ : ℍ` into the Siegel box of width `R` and height `h`. -/
def siegelTransporter (τ : ℍ) (R h : ℝ) : Set SL(2, ℤ) :=
  {γ : SL(2, ℤ) | |(γ • τ).re| ≤ R ∧ h ≤ (γ • τ).im}

/-- Explicit definition of `ModularGroup.siegelTransporter`. -/
theorem siegelTransporter_def (τ : ℍ) (R h : ℝ) :
    siegelTransporter τ R h = {γ : SL(2, ℤ) | |(γ • τ).re| ≤ R ∧ h ≤ (γ • τ).im} :=
  rfl

/-- Characterization of membership in `ModularGroup.siegelTransporter`. -/
@[simp, grind =]
theorem mem_siegelTransporter_iff {τ : ℍ} {R h : ℝ} {γ : SL(2, ℤ)} :
    γ ∈ siegelTransporter τ R h ↔ |(γ • τ).re| ≤ R ∧ h ≤ (γ • τ).im :=
  Iff.rfl

/-- Positive membership witness for `ModularGroup.siegelTransporter`: `1` lies in
`siegelTransporter UpperHalfPlane.I 1 1`. -/
theorem one_mem_siegelTransporter_I :
    (1 : SL(2, ℤ)) ∈ siegelTransporter UpperHalfPlane.I 1 1 := by simp

/-- Negative membership witness for `ModularGroup.siegelTransporter`: `T ^ (2 : ℤ)` does not lie in
`siegelTransporter UpperHalfPlane.I 1 1`. -/
theorem T_sq_notMem_siegelTransporter_I :
    T ^ (2 : ℤ) ∉ siegelTransporter UpperHalfPlane.I 1 1 := by
  rw [mem_siegelTransporter_iff, re_T_zpow_smul, im_T_zpow_smul]; norm_num

private theorem int_mem_Icc_floor_ceil_of_le {a b : ℝ} {n : ℤ}
    (ha : a ≤ n) (hb : (n : ℝ) ≤ b) : n ∈ Icc (⌊a⌋ - 1) (⌈b⌉ + 1) := by
  refine ⟨?_, ?_⟩
  · have hlt : ((⌊a⌋ - 1 : ℤ) : ℝ) < (n : ℝ) := by
      push_cast; linarith [Int.floor_le a]
    exact Int.le_of_lt (Int.cast_lt.mp hlt)
  · have hlt : (n : ℝ) < ((⌈b⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil b]
    exact Int.le_of_lt (Int.cast_lt.mp hlt)

/-- For every `τ : ℍ` and every real bound `B : ℝ`, the set of integer pairs `(c, d) ∈ ℤ × ℤ`
with `Complex.normSq ((c : ℂ) * τ + d) ≤ B` is finite. -/
theorem finite_setOf_normSq_le (τ : ℍ) (B : ℝ) :
    {cd : ℤ × ℤ | Complex.normSq ((cd.1 : ℂ) * τ + cd.2) ≤ B}.Finite := by
  rcases lt_or_ge B 0 with hB | hB
  · have hemp : {cd : ℤ × ℤ | Complex.normSq ((cd.1 : ℂ) * τ + cd.2) ≤ B} = ∅ :=
      eq_empty_of_forall_notMem fun cd hcd ↦
        not_lt_of_ge (Complex.normSq_nonneg _) (hcd.trans_lt hB)
    rw [hemp]
    exact finite_empty
  · let M : ℤ := ⌊Real.sqrt B / τ.im⌋ + 1
    let Cset : Set ℤ := Icc (-M) M
    let Dset : ℤ → Set ℤ := fun c ↦
      Icc (⌊-(c : ℝ) * τ.re - Real.sqrt B⌋ - 1) (⌈-(c : ℝ) * τ.re + Real.sqrt B⌉ + 1)
    have hfin : (⋃ c ∈ Cset, (Prod.mk c) '' Dset c).Finite :=
      (finite_Icc (-M) M).biUnion fun c _ ↦ (finite_Icc _ _).image (Prod.mk c)
    refine hfin.subset ?_
    rintro ⟨c, d⟩ hcd
    have hns : ((c : ℝ) * τ.re + d) ^ 2 + ((c : ℝ) * τ.im) ^ 2 ≤ B := by
      have h1 : Complex.normSq ((c : ℂ) * τ + d) ≤ B := hcd
      rw [Complex.normSq_apply] at h1
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.add_im, Complex.mul_im, coe_re, coe_im, zero_mul, sub_zero, add_zero] at h1
      nlinarith
    have hc_sq : ((c : ℝ) * τ.im) ^ 2 ≤ Real.sqrt B ^ 2 := by
      rw [Real.sq_sqrt hB]
      nlinarith [sq_nonneg ((c : ℝ) * τ.re + d)]
    have hc_abs : |(c : ℝ)| * τ.im ≤ Real.sqrt B := by
      have h1 : |(c : ℝ) * τ.im| ≤ Real.sqrt B :=
        (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg B)).mp (by rwa [sq_abs])
      rwa [abs_mul, abs_of_pos τ.im_pos] at h1
    have hc_div : |(c : ℝ)| ≤ Real.sqrt B / τ.im := (le_div_iff₀ τ.im_pos).mpr hc_abs
    have hc_mem : c ∈ Cset := by
      have hM_gt : Real.sqrt B / τ.im < M := by
        dsimp only [M]
        push_cast
        linarith [Int.lt_floor_add_one (Real.sqrt B / τ.im)]
      have hc_lt : ((|c| : ℤ) : ℝ) < (M : ℝ) := by
        rw [Int.cast_abs]
        exact hc_div.trans_lt hM_gt
      exact abs_le.mp (Int.le_of_lt (Int.cast_lt.mp hc_lt))
    have hd_sq : ((c : ℝ) * τ.re + d) ^ 2 ≤ Real.sqrt B ^ 2 := by
      rw [Real.sq_sqrt hB]
      nlinarith [sq_nonneg ((c : ℝ) * τ.im)]
    have hd_abs : |(c : ℝ) * τ.re + d| ≤ Real.sqrt B :=
      (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg B)).mp (by rwa [sq_abs])
    obtain ⟨hd1, hd2⟩ := abs_le.mp hd_abs
    exact mem_biUnion hc_mem
      ⟨d, int_mem_Icc_floor_ceil_of_le (by linarith) (by linarith), rfl⟩

/-- For every `τ : ℍ` and `0 < h`, the set of bottom rows `(γ 1 0, γ 1 1) ∈ ℤ × ℤ` of matrices
`γ ∈ SL(2, ℤ)` satisfying `h ≤ (γ • τ).im` is finite. -/
theorem finite_bottomRow_of_le_im_smul (τ : ℍ) {h : ℝ} (hh : 0 < h) :
    ((fun γ : SL(2, ℤ) ↦ (γ 1 0, γ 1 1)) '' {γ : SL(2, ℤ) | h ≤ (γ • τ).im}).Finite := by
  refine (finite_setOf_normSq_le τ (τ.im / h)).subset ?_
  rintro ⟨c, d⟩ ⟨γ, hγ, hcd⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd
  change Complex.normSq ((γ 1 0 : ℂ) * τ + γ 1 1) ≤ τ.im / h
  have hden_eq : ((γ 1 0 : ℂ) * τ + γ 1 1) = denom γ τ := by simp [denom_apply]
  rw [hden_eq, le_div_iff₀ hh, mul_comm]
  have hden_pos : 0 < Complex.normSq (denom γ τ) := normSq_denom_pos γ τ.im_ne_zero
  have him : h ≤ τ.im / Complex.normSq (denom γ τ) := by rwa [← im_smul_eq_div_normSq]
  exact (le_div_iff₀ hden_pos).mp him

private theorem mul_inv_eq_T_zpow_of_bottomRow_eq {γ γ₀ : SL(2, ℤ)}
    (hc : γ 1 0 = γ₀ 1 0) (hd : γ 1 1 = γ₀ 1 1) :
    γ * γ₀⁻¹ = T ^ (γ₀ 0 0 * γ 0 1 - γ 0 0 * γ₀ 0 1) := by
  have hdetγ : γ 0 0 * γ₀ 1 1 - γ 0 1 * γ₀ 1 0 = 1 := by
    have h := γ.det_coe
    rw [det_fin_two, hc, hd] at h
    exact h
  have hdetγ₀ : γ₀ 0 0 * γ₀ 1 1 - γ₀ 0 1 * γ₀ 1 0 = 1 := by
    simpa only [det_fin_two] using γ₀.det_coe
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      ModularGroup.coe_T_zpow, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
  · linear_combination hdetγ
  · ring
  · ring
  · linear_combination hdetγ₀

/-- For every `τ : ℍ`, `R : ℝ`, and `0 < h`, the Siegel-set transporter `siegelTransporter τ R h`
is finite. -/
theorem finite_siegelTransporter (τ : ℍ) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    (siegelTransporter τ R h).Finite := by
  classical
  let row : SL(2, ℤ) → ℤ × ℤ := fun γ ↦ (γ 1 0, γ 1 1)
  let F : Set (ℤ × ℤ) := row '' siegelTransporter τ R h
  have hF_fin : F.Finite :=
    (finite_bottomRow_of_le_im_smul τ hh).subset (image_mono fun _ hγ ↦ hγ.2)
  have hcover : siegelTransporter τ R h ⊆
      ⋃ cd ∈ F, siegelTransporter τ R h ∩ row ⁻¹' {cd} := fun γ hγ ↦
    mem_biUnion ⟨γ, hγ, rfl⟩ ⟨hγ, rfl⟩
  refine (hF_fin.biUnion fun cd hcd ↦ ?_).subset hcover
  obtain ⟨γ₀, -, hrow₀⟩ := hcd
  let x₀ : ℝ := (γ₀ • τ).re
  have hN_fin : (Icc (⌊-R - x₀⌋ - 1) (⌈R - x₀⌉ + 1) : Set ℤ).Finite := finite_Icc _ _
  refine (hN_fin.image (fun n : ℤ ↦ T ^ n * γ₀)).subset ?_
  rintro γ ⟨hγ, hrow⟩
  obtain ⟨hc, hd⟩ := Prod.mk.inj (hrow.trans hrow₀.symm)
  let n : ℤ := γ₀ 0 0 * γ 0 1 - γ 0 0 * γ₀ 0 1
  have hγ_eq : γ = T ^ n * γ₀ :=
    eq_mul_of_div_eq (mul_inv_eq_T_zpow_of_bottomRow_eq hc hd)
  have hre : (γ • τ).re = x₀ + n := by rw [hγ_eq, mul_smul, re_T_zpow_smul]
  obtain ⟨hre1, hre2⟩ := abs_le.mp (hre ▸ hγ.1)
  exact ⟨n, int_mem_Icc_floor_ceil_of_le (by linarith) (by linarith), hγ_eq.symm⟩

end ModularGroup
