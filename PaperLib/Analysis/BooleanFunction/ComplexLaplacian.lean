module

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex Hypercube Laplacian, Shifted Complex Powers, and Tail Spaces

Complex inner product, Hölder and $L^p$ duality, sup-norm bridges, complex Walsh–Fourier degree
subadditivity, directional derivatives $\partial_i$, the complex hypercube Laplacian $\Delta$,
its iterates $\Delta^k$ and reverse-heat Taylor series $e^{t\Delta}$, the shifted Laplacian
$L_\gamma = \Delta + \gamma I$ and its holomorphic spectral powers $L_\gamma^z$, tail spaces
$\mathrm{Tail}_{\ge d}$, and the Cowling imaginary-power $L^p$ interface on
$(\iota \to \mathrm{Bool}) \to \mathbb{C}$.

## Main declarations
- `BooleanFunction.cubeInnerC`, `BooleanFunction.cubeInnerC_conj_symm`,
  `BooleanFunction.cubeInnerC_self_re`, `BooleanFunction.plancherel_cubeInnerC`,
  `BooleanFunction.norm_cubeInnerC_le_cubeLpNormC_mul`, `BooleanFunction.norm_cubeInnerC_le`,
  `BooleanFunction.cubeLpNormC_le_of_forall_unit_norm_cubeInnerC_le`,
  `BooleanFunction.cubeLpNormC_le_of_forall_norm_cubeInnerC_le`,
  `BooleanFunction.cubeLpNormC_le_norm`, `BooleanFunction.hasFourierDegreeLEC_iff_re_im`,
  `BooleanFunction.hasFourierDegreeLEC_ofReal_iff`, `BooleanFunction.HasFourierDegreeLEC.mul`.
- `BooleanFunction.partialDiffC`, `BooleanFunction.fourierCoeffC_partialDiffC`,
  `BooleanFunction.sum_cubeLpNormC_two_sq_partialDiffC`,
  `BooleanFunction.cubeLpNormC_one_partialDiffC_le_two_mul_sq`.
- `BooleanFunction.cubeLaplacianC`, `BooleanFunction.fourierCoeffC_cubeLaplacianC`,
  `BooleanFunction.cubeLaplacianC_ofReal`, `BooleanFunction.cubeLaplacianC_eq_sum_partialDiffC`,
  `BooleanFunction.norm_cubeLaplacianC_le`, `BooleanFunction.cubeInnerC_cubeLaplacianC_left`,
  `BooleanFunction.HasFourierDegreeLEC.cubeLaplacianC`,
  `BooleanFunction.HasFourierDegreeLEC.iterate_cubeLaplacianC`,
  `BooleanFunction.fourierCoeffC_iterate_cubeLaplacianC`,
  `BooleanFunction.HasFourierDegreeLEC.cubeLpNormC_two_iterate_cubeLaplacianC_le`,
  `BooleanFunction.HasFourierDegreeLEC.cubeLpNormC_two_cubeLaplacianC_le`.
- `BooleanFunction.cubeHeatOpC`, `BooleanFunction.fourierCoeffC_cubeHeatOpC`,
  `BooleanFunction.cubeHeatOpC_add`, `BooleanFunction.cubeHeatOpC_neg_cancel`,
  `BooleanFunction.cubeLpNormC_cubeHeatOpC_le`,
  `BooleanFunction.summable_taylor_cubeLaplacianC`, `BooleanFunction.cubeHeatOpC_neg_eq_tsum`,
  `BooleanFunction.cubeLpNormC_cubeHeatOpC_neg_le_of_iterate_le`.
- `BooleanFunction.cubeShiftedLaplacianC`, `BooleanFunction.cubeShiftedLaplacianPowC`,
  `BooleanFunction.fourierCoeffC_cubeShiftedLaplacianPowC`,
  `BooleanFunction.cubeShiftedLaplacianPowC_zero_exp`,
  `BooleanFunction.cubeShiftedLaplacianPowC_natCast`,
  `BooleanFunction.differentiable_cubeShiftedLaplacianPowC`,
  `BooleanFunction.HasFourierDegreeLEC.cubeLpNormC_two_cubeShiftedLaplacianPowC_le`,
  `BooleanFunction.tendsto_cubeLpNormC_iterate_cubeShiftedLaplacianC`.
- `BooleanFunction.HasFourierMinDegreeGEC`,
  `BooleanFunction.HasFourierMinDegreeGEC.cubeLpNormC_two_cubeHeatOpC_le`,
  `BooleanFunction.HasCubeImaginaryPowerBound`,
  `BooleanFunction.HasCubeImaginaryPowerBound.cubeLpNormC_le`,
  `BooleanFunction.hasCubeImaginaryPowerBound_two_of_one_lt`,
  `BooleanFunction.hasCubeImaginaryPowerBound_two`,
  `BooleanFunction.not_hasCubeImaginaryPowerBound_of_le_one`.

## References

* Komla Domelevo, Polona Durcik, Valentia Fragkiadaki, Ohad Klein, Diogo Oliveira e Silva, et
  al., *Dimension-free estimates for low degree functions on the Hamming cube*, arXiv:2401.07699
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter
open scoped BigOperators Topology BooleanFunction
open CommunicationComplexity (boolSign_false)

local notation "Ω[" ι "]" => (ι → Bool)

private lemma tendsto_finset_sum_nhds {ι' α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι') {g : ι' → α → β} {a : ι' → β}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (a i))) :
    Tendsto (fun y ↦ ∑ i ∈ s, g i y) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-! ### Complex Inner Product, Hölder Duality, Sup-Norm Bridges, and Degree Subadditivity -/

section ComplexInnerAndDuality
variable {ι : Type*} [Fintype ι]
/-- Hermitian inner product $\langle f, g \rangle := \mathbb{E}_x[f(x)\,\overline{g(x)}]$ on
$(\iota \to \mathrm{Bool}) \to \mathbb{C}$. -/
def cubeInnerC (f g : Ω[ι] → ℂ) : ℂ := cubeExpectC (fun x ↦ f x * starRingEnd ℂ (g x))

lemma cubeInnerC_def (f g : Ω[ι] → ℂ) :
    cubeInnerC f g = cubeExpectC (fun x ↦ f x * starRingEnd ℂ (g x)) := rfl

@[simp, grind =] lemma cubeInnerC_zero_left (g : Ω[ι] → ℂ) : cubeInnerC 0 g = 0 := by
  simp [cubeInnerC_def]

@[simp, grind =] lemma cubeInnerC_zero_right (f : Ω[ι] → ℂ) : cubeInnerC f 0 = 0 := by
  simp [cubeInnerC_def]

lemma cubeInnerC_add_left (f₁ f₂ g : Ω[ι] → ℂ) :
    cubeInnerC (fun x ↦ f₁ x + f₂ x) g = cubeInnerC f₁ g + cubeInnerC f₂ g := by
  simp_rw [cubeInnerC_def, add_mul, cubeExpectC_add]

lemma cubeInnerC_add_right (f g₁ g₂ : Ω[ι] → ℂ) :
    cubeInnerC f (fun x ↦ g₁ x + g₂ x) = cubeInnerC f g₁ + cubeInnerC f g₂ := by
  simp_rw [cubeInnerC_def, map_add, mul_add, cubeExpectC_add]

lemma cubeInnerC_sub_left (f₁ f₂ g : Ω[ι] → ℂ) :
    cubeInnerC (fun x ↦ f₁ x - f₂ x) g = cubeInnerC f₁ g - cubeInnerC f₂ g := by
  simp_rw [cubeInnerC_def, sub_mul, cubeExpectC_sub]

lemma cubeInnerC_sub_right (f g₁ g₂ : Ω[ι] → ℂ) :
    cubeInnerC f (fun x ↦ g₁ x - g₂ x) = cubeInnerC f g₁ - cubeInnerC f g₂ := by
  simp_rw [cubeInnerC_def, map_sub, mul_sub, cubeExpectC_sub]

lemma cubeInnerC_smul_left (c : ℂ) (f g : Ω[ι] → ℂ) :
    cubeInnerC (fun x ↦ c * f x) g = c * cubeInnerC f g := by
  simp_rw [cubeInnerC_def, mul_assoc, cubeExpectC_smul]

lemma cubeInnerC_smul_right (c : ℂ) (f g : Ω[ι] → ℂ) :
    cubeInnerC f (fun x ↦ c * g x) = starRingEnd ℂ c * cubeInnerC f g := by
  simp_rw [cubeInnerC_def, map_mul, mul_left_comm _ (starRingEnd ℂ c) _, cubeExpectC_smul]

lemma cubeInnerC_sum_left {α : Type*} (s : Finset α) (f : α → Ω[ι] → ℂ) (g : Ω[ι] → ℂ) :
    cubeInnerC (fun x ↦ ∑ a ∈ s, f a x) g = ∑ a ∈ s, cubeInnerC (f a) g := by
  simp_rw [cubeInnerC_def, Finset.sum_mul, cubeExpectC_sum]

lemma cubeInnerC_sum_right {α : Type*} (s : Finset α) (f : Ω[ι] → ℂ) (g : α → Ω[ι] → ℂ) :
    cubeInnerC f (fun x ↦ ∑ a ∈ s, g a x) = ∑ a ∈ s, cubeInnerC f (g a) := by
  simp_rw [cubeInnerC_def, map_sum, Finset.mul_sum, cubeExpectC_sum]

/-- Conjugate symmetry $\langle f, g \rangle = \overline{\langle g, f \rangle}$ of
`BooleanFunction.cubeInnerC`. -/
theorem cubeInnerC_conj_symm (f g : Ω[ι] → ℂ) :
    cubeInnerC f g = starRingEnd ℂ (cubeInnerC g f) := by
  rw [cubeInnerC_def, cubeInnerC_def, ← cubeExpectC_conj]; congr 1; funext x; simp [mul_comm]

@[simp] lemma cubeInnerC_ofReal (f g : Ω[ι] → ℝ) :
    cubeInnerC (fun x ↦ (f x : ℂ)) (fun x ↦ (g x : ℂ)) = (cubeInner f g : ℂ) := by
  rw [cubeInnerC_def, cubeInner_def, ← cubeExpectC_ofReal]; congr 1; funext x; simp

/-- Self-inner-product identity $\mathrm{Re}\,\langle f, f \rangle = \|f\|_2^2$. -/
theorem cubeInnerC_self_re (f : Ω[ι] → ℂ) : (cubeInnerC f f).re = cubeLpNormC 2 f ^ 2 := by
  rw [cubeInnerC_def, cubeExpectC_re_eq, cubeLpNormC_two_sq]
  congr 1; funext x; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma cubeInnerC_self_eq_ofReal_sq (f : Ω[ι] → ℂ) :
    cubeInnerC f f = ((cubeLpNormC 2 f ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, cubeInnerC_self_re]
  · rw [Complex.ofReal_im, cubeInnerC_def, cubeExpectC_im_eq]; simp [Complex.mul_conj]

/-- **Complex Plancherel identity** for `BooleanFunction.cubeInnerC`:
$\langle f, g \rangle = \sum_{S \subseteq \iota} \widehat{f}(S)\,\overline{\widehat{g}(S)}$. -/
theorem plancherel_cubeInnerC (f g : Ω[ι] → ℂ) :
    cubeInnerC f g = ∑ S : Finset ι, fourierCoeffC f S * starRingEnd ℂ (fourierCoeffC g S) :=
  plancherel_C f g

/-- **Complex Hölder inequality** $\|\langle f, g \rangle\| \le \|f\|_p\,\|g\|_q$ for
$1 < p, q$ with $1/p + 1/q = 1$. -/
theorem norm_cubeInnerC_le_cubeLpNormC_mul {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (f g : Ω[ι] → ℂ) :
    ‖cubeInnerC f g‖ ≤ cubeLpNormC p f * cubeLpNormC q g := by
  calc
    ‖cubeInnerC f g‖ ≤ cubeExpect (fun x ↦ ‖f x * starRingEnd ℂ (g x)‖) := norm_cubeExpectC_le _
    _ = cubeInner (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖) := by
      rw [cubeInner_def]; congr 1; funext x; simp
    _ ≤ |cubeInner (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖)| := le_abs_self _
    _ ≤ cubeLpNorm p (fun x ↦ ‖f x‖) * cubeLpNorm q (fun x ↦ ‖g x‖) :=
      abs_cubeInner_le_cubeLpNorm_mul hp hq hpq _ _
    _ = cubeLpNormC p f * cubeLpNormC q g := by
      rw [cubeLpNormC_eq_cubeLpNorm_norm, cubeLpNormC_eq_cubeLpNorm_norm]

/-- **Complex Cauchy–Schwarz inequality** $\|\langle f, g \rangle\| \le \|f\|_2\,\|g\|_2$. -/
theorem norm_cubeInnerC_le (f g : Ω[ι] → ℂ) :
    ‖cubeInnerC f g‖ ≤ cubeLpNormC 2 f * cubeLpNormC 2 g :=
  norm_cubeInnerC_le_cubeLpNormC_mul one_lt_two one_lt_two (by norm_num) f g

/-- **Normalized unit-sphere complex $L^p$ duality**: if $1 < p, q$ satisfy $1/p + 1/q = 1$,
$0 \le C$, and $\|\langle f, g \rangle\| \le C$ whenever $\|g\|_q = 1$, then $\|f\|_p \le C$. -/
theorem cubeLpNormC_le_of_forall_unit_norm_cubeInnerC_le {p q C : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hC : 0 ≤ C) (f : Ω[ι] → ℂ)
    (h : ∀ g : Ω[ι] → ℂ, cubeLpNormC q g = 1 → ‖cubeInnerC f g‖ ≤ C) :
    cubeLpNormC p f ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  by_cases hf0 : f = 0
  · subst hf0; simpa [cubeLpNormC_zero hp0] using hC
  have hpq_mul : (p - 1) * q = p := by
    have h1 := eq_sub_of_add_eq hpq; field_simp [hp0.ne', hq0.ne'] at h1; linarith
  let w : Ω[ι] → ℂ := fun x ↦
    if f x = 0 then 0 else (f x / (‖f x‖ : ℂ)) * ((‖f x‖ ^ (p - 1) : ℝ) : ℂ)
  have hfw : ∀ x, f x * starRingEnd ℂ (w x) = ((‖f x‖ ^ p : ℝ) : ℂ) := fun x ↦ by
    dsimp [w]; split_ifs with hx
    · rw [hx, norm_zero, Real.zero_rpow hp0.ne', Complex.ofReal_zero, zero_mul]
    · have hnx : 0 < ‖f x‖ := norm_pos_iff.mpr hx
      have hconj : f x * starRingEnd ℂ (f x / (‖f x‖ : ℂ)) = (‖f x‖ : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnx.ne')]
      rw [map_mul, Complex.conj_ofReal, ← mul_assoc, hconj, ← Complex.ofReal_mul]
      congr 1; simpa [add_sub_cancel] using (Real.rpow_add hnx 1 (p - 1)).symm
  have hnw : ∀ x, ‖w x‖ ^ q = ‖f x‖ ^ p := fun x ↦ by
    dsimp [w]; split_ifs with hx
    · rw [hx, norm_zero, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']
    · have hnx : 0 < ‖f x‖ := norm_pos_iff.mpr hx
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self hnx.ne', one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le, hpq_mul]
  have hpos_pf : 0 < cubeLpNormC p f := (cubeLpNormC_pos_iff hp0).mpr hf0
  have hw_norm : cubeLpNormC q w = cubeLpNormC p f ^ (p / q) := by
    rw [cubeLpNormC_def, funext hnw, ← cubeLpNormC_rpow hp0,
      ← Real.rpow_mul (cubeLpNormC_nonneg p f)]; congr 1; ring
  have hw_pos : 0 < cubeLpNormC q w := hw_norm ▸ Real.rpow_pos_of_pos hpos_pf _
  let g : Ω[ι] → ℂ := fun x ↦ ((cubeLpNormC q w : ℂ))⁻¹ * w x
  have hg_unit : cubeLpNormC q g = 1 := by
    rw [cubeLpNormC_smul hq0, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
  have hinner : ‖cubeInnerC f g‖ = cubeLpNormC p f := by
    have h1 : cubeInnerC f w = ((cubeLpNormC p f ^ p : ℝ) : ℂ) := by
      rw [cubeInnerC_def, funext hfw, cubeExpectC_ofReal, cubeLpNormC_rpow hp0]
    have hsub : p - p / q = 1 := by
      have hpq' : 1 / p = 1 - 1 / q := eq_sub_of_add_eq hpq
      calc p - p / q = p * (1 - 1 / q) := by ring
        _ = p * (1 / p) := by rw [← hpq']
        _ = 1 := mul_one_div_cancel hp0.ne'
    rw [show cubeInnerC f g = starRingEnd ℂ ((cubeLpNormC q w : ℂ))⁻¹ * cubeInnerC f w from
      cubeInnerC_smul_right _ f w, map_inv₀, Complex.conj_ofReal, h1, hw_norm,
      norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos_pf _),
      abs_of_pos (Real.rpow_pos_of_pos hpos_pf _), inv_mul_eq_div,
      ← Real.rpow_sub hpos_pf, hsub, Real.rpow_one]
  exact hinner ▸ h g hg_unit

/-- **Complex $L^p$ duality**: if $1 < p, q$ satisfy $1/p + 1/q = 1$, $0 \le C$, and
$\|\langle f, g \rangle\| \le C\,\|g\|_q$ for all $g$, then $\|f\|_p \le C$. -/
theorem cubeLpNormC_le_of_forall_norm_cubeInnerC_le {p q C : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hC : 0 ≤ C) (f : Ω[ι] → ℂ)
    (h : ∀ g : Ω[ι] → ℂ, ‖cubeInnerC f g‖ ≤ C * cubeLpNormC q g) :
    cubeLpNormC p f ≤ C :=
  cubeLpNormC_le_of_forall_unit_norm_cubeInnerC_le hp hq hpq hC f fun g hg ↦ by simpa [hg] using h g

/-- Bound of the uniform $L^p$ functional by the canonical `Pi` sup-norm on
$(\iota \to \mathrm{Bool}) \to \mathbb{C}$: $\|f\|_p \le \|f\|_\infty$ for $p > 0$. -/
theorem cubeLpNormC_le_norm {p : ℝ} (hp : 0 < p) (f : Ω[ι] → ℂ) : cubeLpNormC p f ≤ ‖f‖ := by
  rw [cubeLpNormC_def]
  have hpt : cubeExpect (fun x ↦ ‖f x‖ ^ p) ≤ ‖f‖ ^ p :=
    (cubeExpect_mono fun x ↦
      Real.rpow_le_rpow (norm_nonneg (f x)) (norm_le_pi_norm f x) hp.le).trans_eq
      (cubeExpect_const _)
  exact (Real.rpow_le_rpow
    (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) p) hpt
    (by positivity : 0 ≤ 1 / p)).trans_eq
    (by rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one])

/-- Real-and-imaginary part characterization of bounded complex Walsh–Fourier degree. -/
theorem hasFourierDegreeLEC_iff_re_im {d : ℕ} {f : Ω[ι] → ℂ} :
    HasFourierDegreeLEC d f ↔
      HasFourierDegreeLE d (fun x ↦ (f x).re) ∧ HasFourierDegreeLE d (fun x ↦ (f x).im) := by
  simp only [hasFourierDegreeLEC_iff, hasFourierDegreeLE_iff]
  refine ⟨fun h ↦ ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩, fun ⟨hre, him⟩ S hS ↦ ?_⟩
  · rw [← fourierCoeffC_re_eq, h S hS, Complex.zero_re]
  · rw [← fourierCoeffC_im_eq, h S hS, Complex.zero_im]
  · apply Complex.ext
    · simpa [fourierCoeffC_re_eq] using hre S hS
    · simpa [fourierCoeffC_im_eq] using him S hS

/-- Real-valued functions coerced to $\mathbb{C}$ have complex Fourier degree $\le d$ iff they have
real Fourier degree $\le d$. -/
theorem hasFourierDegreeLEC_ofReal_iff {d : ℕ} {f : Ω[ι] → ℝ} :
    HasFourierDegreeLEC d (fun x ↦ (f x : ℂ)) ↔ HasFourierDegreeLE d f := by
  rw [hasFourierDegreeLEC_iff_re_im]; simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact and_iff_left (hasFourierDegreeLE_zero d)

/-- Subadditivity of complex Walsh–Fourier degree under pointwise multiplication. -/
theorem HasFourierDegreeLEC.mul {d₁ d₂ : ℕ} {f g : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d₁ f) (hg : HasFourierDegreeLEC d₂ g) :
    HasFourierDegreeLEC (d₁ + d₂) (fun x ↦ f x * g x) := by
  rw [hasFourierDegreeLEC_iff_re_im] at hf hg ⊢
  exact ⟨by simpa only [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2),
    by simpa only [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩
end ComplexInnerAndDuality

/-! ### Complex Directional Derivatives, Hypercube Laplacian, Iterates, and Heat Semigroup -/

section PartialDiff
variable {ι : Type*}
/-- Complex directional derivative
$\partial_i f(x) := \frac{f(x) - f(x^{\oplus i})}{2}$ along coordinate $i \in \iota$. -/
def partialDiffC (i : ι) (f : Ω[ι] → ℂ) (x : Ω[ι]) : ℂ := by
  classical exact (f x - f (flipCoord i x)) / 2

lemma partialDiffC_def (i : ι) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    partialDiffC i f x = by classical exact (f x - f (flipCoord i x)) / 2 := rfl

private lemma flipCoord_congr_dec [DecidableEq ι] (i : ι) (x : Ω[ι]) :
    (@flipCoord ι (Classical.decEq ι) i x) = flipCoord i x := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · rw [@flipCoord_of_ne ι (Classical.decEq ι) i j x hj, flipCoord_of_ne x hj]

@[simp, grind =] lemma partialDiffC_apply [DecidableEq ι] (i : ι) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    partialDiffC i f x = (f x - f (flipCoord i x)) / 2 := by
  rw [partialDiffC_def, flipCoord_congr_dec]

@[simp, grind =] lemma partialDiffC_zero (i : ι) : partialDiffC i (0 : Ω[ι] → ℂ) = 0 := by
  classical ext x; simp [partialDiffC_apply]

@[simp] lemma partialDiffC_const (i : ι) (c : ℂ) : partialDiffC i (fun _ : Ω[ι] ↦ c) = 0 := by
  classical ext x; simp [partialDiffC_apply]

lemma partialDiffC_add (i : ι) (f g : Ω[ι] → ℂ) :
    partialDiffC i (fun x ↦ f x + g x) = fun x ↦ partialDiffC i f x + partialDiffC i g x := by
  classical ext x; simp only [partialDiffC_apply]; ring

lemma partialDiffC_sub (i : ι) (f g : Ω[ι] → ℂ) :
    partialDiffC i (fun x ↦ f x - g x) = fun x ↦ partialDiffC i f x - partialDiffC i g x := by
  classical ext x; simp only [partialDiffC_apply]; ring

lemma partialDiffC_smul (i : ι) (c : ℂ) (f : Ω[ι] → ℂ) :
    partialDiffC i (fun x ↦ c * f x) = fun x ↦ c * partialDiffC i f x := by
  classical ext x; simp only [partialDiffC_apply]; ring
end PartialDiff

section PartialDiffSpectral
variable {ι : Type*} [Fintype ι]
/-- Uniform sup-norm bound $\|\partial_i f\|_\infty \le \|f\|_\infty$. -/
theorem norm_partialDiffC_le (i : ι) (f : Ω[ι] → ℂ) : ‖partialDiffC i f‖ ≤ ‖f‖ := by
  have hpt : ∀ y : Ω[ι], ‖f y‖ ≤ ‖f‖ := norm_le_pi_norm f
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun x ↦ ?_
  have h1 := hpt x
  have h2 : ‖f (by classical exact flipCoord i x)‖ ≤ ‖f‖ := hpt _
  rw [partialDiffC_def, norm_div, Complex.norm_ofNat]
  linarith [norm_sub_le (f x) (f (by classical exact flipCoord i x))]

private lemma fourierCoeffC_comp_flipCoord [DecidableEq ι] (i : ι) (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ f (flipCoord i x)) S =
      if i ∈ S then -fourierCoeffC f S else fourierCoeffC f S := by
  rw [fourierCoeffC_def, ← cubeExpectC_comp_equiv (flipCoordEquiv i)]
  simp only [flipCoordEquiv_apply, flipCoord_flipCoord, walshChar_flipCoord]
  split_ifs
  · simp_rw [Complex.ofReal_neg, mul_neg, cubeExpectC_neg, ← fourierCoeffC_def]
  · rfl

/-- Spectral multiplier formula
$\widehat{\partial_i f}(S) = \mathbf{1}_{i \in S}\,\widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffC_partialDiffC [DecidableEq ι] (i : ι) (f : Ω[ι] → ℂ)
    (S : Finset ι) :
    fourierCoeffC (partialDiffC i f) S = if i ∈ S then fourierCoeffC f S else 0 := by
  rw [show partialDiffC i f = fun x ↦ (1 / 2 : ℂ) * (f x - f (flipCoord i x)) from
      funext fun x ↦ by rw [partialDiffC_apply]; ring,
    fourierCoeffC_smul, fourierCoeffC_sub, fourierCoeffC_comp_flipCoord]
  split_ifs <;> ring

/-- Dirichlet energy identity
$\sum_{i \in \iota} \|\partial_i f\|_2^2 = \sum_{S \subseteq \iota} |S|\,\|\widehat{f}(S)\|^2$. -/
theorem sum_cubeLpNormC_two_sq_partialDiffC (f : Ω[ι] → ℂ) :
    ∑ i : ι, cubeLpNormC 2 (partialDiffC i f) ^ 2 =
      ∑ S : Finset ι, (S.card : ℝ) * ‖fourierCoeffC f S‖ ^ 2 := by
  classical
  simp_rw [parseval_C, fourierCoeffC_partialDiffC]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : ∀ i : ι, ‖(if i ∈ S then fourierCoeffC f S else 0)‖ ^ 2 =
      if i ∈ S then ‖fourierCoeffC f S‖ ^ 2 else 0 := fun i ↦ by split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]

/-- For $\{-1, 0, 1\}$-valued functions, $\|\partial_i f\|_1 \le 2\,\|\partial_i f\|_2^2$. -/
theorem cubeLpNormC_one_partialDiffC_le_two_mul_sq {f : Ω[ι] → ℂ}
    (hf : ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1) (i : ι) :
    cubeLpNormC 1 (partialDiffC i f) ≤ 2 * cubeLpNormC 2 (partialDiffC i f) ^ 2 := by
  classical
  rw [cubeLpNormC_one, cubeLpNormC_two_sq, ← cubeExpect_smul]
  refine cubeExpect_mono fun x ↦ ?_
  rw [partialDiffC_apply]
  rcases hf x with hx | hx | hx <;> rcases hf (flipCoord i x) with hy | hy | hy <;>
    rw [hx, hy] <;> norm_num
end PartialDiffSpectral

section CubeLaplacianC
variable {ι : Type*} [Fintype ι]
/-- Complex hypercube Laplacian
$\Delta f(x) := \sum_{S \subseteq \iota} |S|\,\widehat{f}(S)\,\chi_S(x)$. -/
def cubeLaplacianC (f : Ω[ι] → ℂ) (x : Ω[ι]) : ℂ :=
  ∑ S : Finset ι, (S.card : ℂ) * fourierCoeffC f S * (walshChar S x : ℂ)

lemma cubeLaplacianC_def (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    cubeLaplacianC f x = ∑ S : Finset ι, (S.card : ℂ) * fourierCoeffC f S * (walshChar S x : ℂ) :=
  rfl

/-- Spectral multiplier formula $\widehat{\Delta f}(S) = |S|\,\widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffC_cubeLaplacianC (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (cubeLaplacianC f) S = (S.card : ℂ) * fourierCoeffC f S := by
  classical
  change fourierCoeffC
    (fun x ↦ ∑ T : Finset ι, ((T.card : ℂ) * fourierCoeffC f T) * (walshChar T x : ℂ)) S = _
  rw [fourierCoeffC_sum]; simp_rw [fourierCoeffC_smul, fourierCoeffC_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
    (fun hS ↦ absurd (Finset.mem_univ S) hS)]; simp

/-- Compatibility of `BooleanFunction.cubeLaplacianC` with real `BooleanFunction.cubeLaplacian`. -/
@[simp] theorem cubeLaplacianC_ofReal (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    cubeLaplacianC (fun y ↦ (f y : ℂ)) x = (cubeLaplacian f x : ℂ) := by
  rw [cubeLaplacianC_def, cubeLaplacian_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeffC_ofReal]; push_cast; rfl

lemma cubeLaplacianC_re (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    (cubeLaplacianC f x).re = cubeLaplacian (fun y ↦ (f y).re) x := by
  rw [cubeLaplacianC_def, cubeLaplacian_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [← fourierCoeffC_re_eq]; simp [Complex.mul_re]

lemma cubeLaplacianC_im (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    (cubeLaplacianC f x).im = cubeLaplacian (fun y ↦ (f y).im) x := by
  rw [cubeLaplacianC_def, cubeLaplacian_def, Complex.im_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [← fourierCoeffC_im_eq]; simp [Complex.mul_im]

@[simp, grind =] lemma cubeLaplacianC_zero : cubeLaplacianC (0 : Ω[ι] → ℂ) = 0 := by
  ext x; simp [cubeLaplacianC_def]

@[simp] lemma cubeLaplacianC_const (c : ℂ) : cubeLaplacianC (fun _ : Ω[ι] ↦ c) = 0 := by
  refine eq_of_fourierCoeffC_eq fun S ↦ ?_
  rw [fourierCoeffC_cubeLaplacianC, fourierCoeffC_zero, fourierCoeffC_const]
  by_cases hS : S.Nonempty
  · simp [hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

lemma cubeLaplacianC_add (f g : Ω[ι] → ℂ) :
    cubeLaplacianC (fun x ↦ f x + g x) = fun x ↦ cubeLaplacianC f x + cubeLaplacianC g x := by
  ext x; simp only [cubeLaplacianC_def, fourierCoeffC_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma cubeLaplacianC_sub (f g : Ω[ι] → ℂ) :
    cubeLaplacianC (fun x ↦ f x - g x) = fun x ↦ cubeLaplacianC f x - cubeLaplacianC g x := by
  ext x; simp only [cubeLaplacianC_def, fourierCoeffC_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma cubeLaplacianC_smul (c : ℂ) (f : Ω[ι] → ℂ) :
    cubeLaplacianC (fun x ↦ c * f x) = fun x ↦ c * cubeLaplacianC f x := by
  ext x; simp only [cubeLaplacianC_def, fourierCoeffC_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma cubeLaplacianC_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → ℂ) :
    cubeLaplacianC (fun x ↦ ∑ a ∈ s, f a x) = fun x ↦ ∑ a ∈ s, cubeLaplacianC (f a) x := by
  ext x; simp_rw [cubeLaplacianC_def, fourierCoeffC_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

@[simp] lemma cubeLaplacianC_walshChar (S : Finset ι) :
    cubeLaplacianC (fun x ↦ (walshChar S x : ℂ)) =
      fun x ↦ (S.card : ℂ) * (walshChar S x : ℂ) := by
  classical
  ext x; rw [cubeLaplacianC_def]; simp_rw [fourierCoeffC_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [Ne.symm hTS])
    (fun hS ↦ absurd (Finset.mem_univ S) hS)]; simp

/-- Coordinate-derivative representation $\Delta f(x) = \sum_{i \in \iota} \partial_i f(x)$. -/
theorem cubeLaplacianC_eq_sum_partialDiffC (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    cubeLaplacianC f x = ∑ i : ι, partialDiffC i f x := by
  classical
  have hfun : cubeLaplacianC f = fun y ↦ ∑ i : ι, partialDiffC i f y :=
    eq_of_fourierCoeffC_eq fun S ↦ by
      rw [fourierCoeffC_cubeLaplacianC, fourierCoeffC_sum]; simp_rw [fourierCoeffC_partialDiffC]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
  exact congr_fun hfun x

/-- Trivial uniform sup-norm bound $\|\Delta f\|_\infty \le |\iota|\,\|f\|_\infty$. -/
theorem norm_cubeLaplacianC_le (f : Ω[ι] → ℂ) :
    ‖cubeLaplacianC f‖ ≤ (Fintype.card ι : ℝ) * ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x ↦ ?_
  rw [cubeLaplacianC_eq_sum_partialDiffC]
  calc
    ‖∑ i : ι, partialDiffC i f x‖ ≤ ∑ i : ι, ‖partialDiffC i f x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖f‖ := Finset.sum_le_sum fun i _ ↦
      (norm_le_pi_norm (partialDiffC i f) x).trans (norm_partialDiffC_le i f)
    _ = (Fintype.card ι : ℝ) * ‖f‖ := by simp

/-- Self-adjointness $\langle \Delta f, g \rangle = \langle f, \Delta g \rangle$ of
`BooleanFunction.cubeLaplacianC`. -/
theorem cubeInnerC_cubeLaplacianC_left (f g : Ω[ι] → ℂ) :
    cubeInnerC (cubeLaplacianC f) g = cubeInnerC f (cubeLaplacianC g) := by
  rw [plancherel_cubeInnerC, plancherel_cubeInnerC]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeffC_cubeLaplacianC, fourierCoeffC_cubeLaplacianC, map_mul, Complex.conj_natCast]
  ring

/-- `BooleanFunction.cubeLaplacianC` preserves bounded complex Walsh–Fourier degree. -/
theorem HasFourierDegreeLEC.cubeLaplacianC {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) : HasFourierDegreeLEC d (BooleanFunction.cubeLaplacianC f) :=
  fun S hS ↦ by rw [fourierCoeffC_cubeLaplacianC, hf S hS, mul_zero]

/-- Iterates $\Delta^k$ preserve bounded complex Walsh–Fourier degree. -/
theorem HasFourierDegreeLEC.iterate_cubeLaplacianC {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) (k : ℕ) :
    HasFourierDegreeLEC d (BooleanFunction.cubeLaplacianC^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.cubeLaplacianC

/-- Spectral multiplier formula $\widehat{\Delta^k f}(S) = |S|^k\,\widehat{f}(S)$ for iterates of
`BooleanFunction.cubeLaplacianC`. -/
@[simp, grind =] theorem fourierCoeffC_iterate_cubeLaplacianC (k : ℕ) (f : Ω[ι] → ℂ)
    (S : Finset ι) :
    fourierCoeffC (cubeLaplacianC^[k] f) S = (S.card : ℂ) ^ k * fourierCoeffC f S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fourierCoeffC_cubeLaplacianC, ih, pow_succ']; ring

lemma iterate_cubeLaplacianC_smul (k : ℕ) (c : ℂ) (f : Ω[ι] → ℂ) :
    cubeLaplacianC^[k] (fun x ↦ c * f x) = fun x ↦ c * (cubeLaplacianC^[k] f x) :=
  eq_of_fourierCoeffC_eq fun S ↦ by
    rw [fourierCoeffC_iterate_cubeLaplacianC, fourierCoeffC_smul, fourierCoeffC_smul,
      fourierCoeffC_iterate_cubeLaplacianC]; ring

lemma iterate_cubeLaplacianC_sum {α : Type*} (k : ℕ) (s : Finset α) (f : α → Ω[ι] → ℂ) :
    cubeLaplacianC^[k] (fun x ↦ ∑ a ∈ s, f a x) =
      fun x ↦ ∑ a ∈ s, cubeLaplacianC^[k] (f a) x :=
  eq_of_fourierCoeffC_eq fun S ↦ by
    rw [fourierCoeffC_iterate_cubeLaplacianC, fourierCoeffC_sum, fourierCoeffC_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (fourierCoeffC_iterate_cubeLaplacianC k (f a) S).symm

lemma iterate_cubeLaplacianC_walshChar (k : ℕ) (S : Finset ι) (x : Ω[ι]) :
    cubeLaplacianC^[k] (fun y ↦ (walshChar S y : ℂ)) x =
      (S.card : ℂ) ^ k * (walshChar S x : ℂ) := by
  classical
  have hfun : cubeLaplacianC^[k] (fun y ↦ (walshChar S y : ℂ)) =
      fun y ↦ (S.card : ℂ) ^ k * (walshChar S y : ℂ) :=
    eq_of_fourierCoeffC_eq fun T ↦ by
      rw [fourierCoeffC_iterate_cubeLaplacianC, fourierCoeffC_smul, fourierCoeffC_walshChar]
      split_ifs with hST <;> [subst hST; skip] <;> simp
  exact congr_fun hfun x

/-- **$L^2$ Bernstein–Markov inequality for iterates $\Delta^k$**: if $f$ has Fourier degree
at most $d$, then $\|\Delta^k f\|_2 \le d^k\,\|f\|_2$. -/
theorem HasFourierDegreeLEC.cubeLpNormC_two_iterate_cubeLaplacianC_le {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) (k : ℕ) :
    cubeLpNormC 2 (BooleanFunction.cubeLaplacianC^[k] f) ≤ (d : ℝ) ^ k * cubeLpNormC 2 f := by
  have hsq : cubeLpNormC 2 (BooleanFunction.cubeLaplacianC^[k] f) ^ 2 ≤
      ((d : ℝ) ^ k * cubeLpNormC 2 f) ^ 2 := by
    rw [mul_pow, parseval_C, parseval_C, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [fourierCoeffC_iterate_cubeLaplacianC, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
    by_cases hS : S.card ≤ d
    · gcongr
    · rw [hf S (lt_of_not_ge hS)]; simp
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (cubeLpNormC_nonneg 2 f))

/-- **$L^2$ Bernstein–Markov inequality for $\Delta$**: if $f$ has Fourier degree at most $d$,
then $\|\Delta f\|_2 \le d\,\|f\|_2$. -/
theorem HasFourierDegreeLEC.cubeLpNormC_two_cubeLaplacianC_le {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) :
    cubeLpNormC 2 (BooleanFunction.cubeLaplacianC f) ≤ (d : ℝ) * cubeLpNormC 2 f := by
  simpa using hf.cubeLpNormC_two_iterate_cubeLaplacianC_le 1
end CubeLaplacianC

section CubeHeatOpC
variable {ι : Type*} [Fintype ι]
/-- Complex heat semigroup $e^{-t\Delta} f := T_{e^{-t}} f$ on
$(\iota \to \mathrm{Bool}) \to \mathbb{C}$ at real time parameter $t \in \mathbb{R}$. -/
def cubeHeatOpC (t : ℝ) (f : Ω[ι] → ℂ) : Ω[ι] → ℂ := complexNoiseOp (Real.exp (-t) : ℂ) f

lemma cubeHeatOpC_def (t : ℝ) (f : Ω[ι] → ℂ) :
    cubeHeatOpC t f = complexNoiseOp (Real.exp (-t) : ℂ) f := rfl

/-- Spectral multiplier formula $\widehat{e^{-t\Delta} f}(S) = e^{-t|S|}\,\widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffC_cubeHeatOpC (t : ℝ) (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (cubeHeatOpC t f) S = (Real.exp (-t * (S.card : ℝ)) : ℂ) * fourierCoeffC f S := by
  rw [cubeHeatOpC_def, fourierCoeffC_complexNoiseOp, ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
  ring_nf

@[simp, grind =] lemma cubeHeatOpC_zero (f : Ω[ι] → ℂ) : cubeHeatOpC 0 f = f := by
  simp [cubeHeatOpC_def]

/-- Semigroup law $e^{-(t + s)\Delta} f = e^{-t\Delta}(e^{-s\Delta} f)$. -/
theorem cubeHeatOpC_add (t s : ℝ) (f : Ω[ι] → ℂ) :
    cubeHeatOpC (t + s) f = cubeHeatOpC t (cubeHeatOpC s f) := by
  rw [cubeHeatOpC_def, cubeHeatOpC_def, cubeHeatOpC_def, complexNoiseOp_complexNoiseOp,
    ← Complex.ofReal_mul, ← Real.exp_add, neg_add]

/-- Group inversion $e^{t\Delta}(e^{-t\Delta} f) = f$ on the finite-dimensional cube. -/
@[simp, grind =] theorem cubeHeatOpC_neg_cancel (t : ℝ) (f : Ω[ι] → ℂ) :
    cubeHeatOpC (-t) (cubeHeatOpC t f) = f := by
  rw [← cubeHeatOpC_add, neg_add_cancel, cubeHeatOpC_zero]

lemma cubeHeatOpC_smul (t : ℝ) (c : ℂ) (f : Ω[ι] → ℂ) :
    cubeHeatOpC t (fun x ↦ c * f x) = fun x ↦ c * cubeHeatOpC t f x :=
  complexNoiseOp_smul _ c f

/-- `BooleanFunction.cubeHeatOpC` preserves bounded complex Walsh–Fourier degree. -/
theorem HasFourierDegreeLEC.cubeHeatOpC {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) (t : ℝ) :
    HasFourierDegreeLEC d (BooleanFunction.cubeHeatOpC t f) :=
  hf.complexNoiseOp _

/-- **$L^p$ contractivity of the heat semigroup**: for $0 \le t$ and $1 \le p$,
$\|e^{-t\Delta} f\|_p \le \|f\|_p$. -/
theorem cubeLpNormC_cubeHeatOpC_le {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (f : Ω[ι] → ℂ) :
    cubeLpNormC p (cubeHeatOpC t f) ≤ cubeLpNormC p f :=
  cubeLpNormC_complexNoiseOp_real_le_of_abs_le_one hp
    (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)) f

private lemma hasSum_cubeHeatOpC_neg_aux (t : ℝ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    HasSum (fun k : ℕ ↦ ((t : ℂ) ^ k / (k.factorial : ℂ)) * (cubeLaplacianC^[k] f x))
      (cubeHeatOpC (-t) f x) := by
  have hterm : ∀ k : ℕ, ((t : ℂ) ^ k / (k.factorial : ℂ)) * (cubeLaplacianC^[k] f x) =
      ∑ S : Finset ι, (((t * (S.card : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) *
        (fourierCoeffC f S * (walshChar S x : ℂ))) := fun k ↦ by
    conv_lhs => rw [show f = fun y ↦ ∑ S : Finset ι, fourierCoeffC f S * (walshChar S y : ℂ) from
      funext (fourier_inversion_C f)]
    rw [iterate_cubeLaplacianC_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [iterate_cubeLaplacianC_smul]; dsimp only
    rw [iterate_cubeLaplacianC_walshChar]; push_cast; rw [mul_pow]; ring
  simp_rw [hterm]
  have hsum_S : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      HasSum (fun k : ℕ ↦ (((t * (S.card : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) *
        (fourierCoeffC f S * (walshChar S x : ℂ))))
        (Complex.exp (t * (S.card : ℝ)) * (fourierCoeffC f S * (walshChar S x : ℂ))) :=
    fun S _ ↦ by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (t * (S.card : ℝ) : ℂ)).mul_right _
  have hval : ∑ S : Finset ι,
      Complex.exp (t * (S.card : ℝ)) * (fourierCoeffC f S * (walshChar S x : ℂ)) =
        cubeHeatOpC (-t) f x := by
    rw [cubeHeatOpC_def, neg_neg, complexNoiseOp_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul, show (S.card : ℝ) * t =
        t * (S.card : ℝ) by ring,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  exact hval ▸ hasSum_sum hsum_S

/-- Summability of the Taylor series $\sum_{k=0}^\infty \frac{t^k}{k!}\,\Delta^k f(x)$ on the
Boolean hypercube. -/
theorem summable_taylor_cubeLaplacianC (t : ℝ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    Summable (fun k : ℕ ↦ ((t : ℂ) ^ k / (k.factorial : ℂ)) * (cubeLaplacianC^[k] f x)) :=
  (hasSum_cubeHeatOpC_neg_aux t f x).summable

/-- **Pointwise Taylor series of $e^{t\Delta}$**:
$e^{t\Delta} f(x) = \sum_{k=0}^\infty \frac{t^k}{k!}\,\Delta^k f(x)$. -/
theorem cubeHeatOpC_neg_eq_tsum (t : ℝ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    cubeHeatOpC (-t) f x =
      ∑' k : ℕ, ((t : ℂ) ^ k / (k.factorial : ℂ)) * (cubeLaplacianC^[k] f x) :=
  (hasSum_cubeHeatOpC_neg_aux t f x).tsum_eq.symm

/-- **Reverse-heat $L^p$ Taylor series bound**: if $1 \le p$, $0 \le t$, and
$\|\Delta^k f\|_p \le M^k\,B$ for all $k \in \mathbb{N}$, then
$\|e^{t\Delta} f\|_p \le e^{M t}\,B$. -/
theorem cubeLpNormC_cubeHeatOpC_neg_le_of_iterate_le {p t M B : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t)
    {f : Ω[ι] → ℂ} (hiter : ∀ k : ℕ, cubeLpNormC p (cubeLaplacianC^[k] f) ≤ M ^ k * B) :
    cubeLpNormC p (cubeHeatOpC (-t) f) ≤ Real.exp (M * t) * B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let sN : ℕ → Ω[ι] → ℂ := fun N x ↦
    ∑ k ∈ Finset.range N, ((t : ℂ) ^ k / (k.factorial : ℂ)) * (cubeLaplacianC^[k] f x)
  have htend_pt : ∀ x : Ω[ι], Tendsto (fun N ↦ sN N x) atTop (𝓝 (cubeHeatOpC (-t) f x)) :=
    fun x ↦ (hasSum_cubeHeatOpC_neg_aux t f x).tendsto_sum_nat
  have htend_norm : Tendsto (fun N ↦ cubeLpNormC p (sN N)) atTop
      (𝓝 (cubeLpNormC p (cubeHeatOpC (-t) f))) := by
    simp_rw [cubeLpNormC_eq_sum]
    exact ((tendsto_finset_sum_nhds (β := ℝ) Finset.univ fun x _ ↦
      (htend_pt x).norm.rpow tendsto_const_nhds (Or.inr hp0)).div_const _).rpow
      tendsto_const_nhds (Or.inr (by positivity))
  have hhas_exp : HasSum (fun k : ℕ ↦ ((M * t) ^ k / (k.factorial : ℝ)) * B)
      (Real.exp (M * t) * B) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (M * t)).mul_right B
  refine le_of_tendsto_of_tendsto htend_norm hhas_exp.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  calc
    cubeLpNormC p (sN N) ≤ ∑ k ∈ Finset.range N,
        cubeLpNormC p (fun x ↦ ((t : ℂ) ^ k / (k.factorial : ℂ)) * (cubeLaplacianC^[k] f x)) :=
      cubeLpNormC_sum_le hp (Finset.range N) _
    _ ≤ ∑ k ∈ Finset.range N, ((M * t) ^ k / (k.factorial : ℝ)) * B := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [cubeLpNormC_smul hp0, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht, Complex.norm_natCast]
      calc
        t ^ k / (k.factorial : ℝ) * cubeLpNormC p (cubeLaplacianC^[k] f)
          ≤ t ^ k / (k.factorial : ℝ) * (M ^ k * B) :=
            mul_le_mul_of_nonneg_left (hiter k) (by positivity)
        _ = ((M * t) ^ k / (k.factorial : ℝ)) * B := by rw [mul_pow]; ring
end CubeHeatOpC

/-! ### Shifted Laplacian, Spectral Complex Powers, Holomorphicity, and $\gamma \to 0$ Continuity -/

section ShiftedLaplacian
variable {ι : Type*} [Fintype ι]
/-- Shifted complex hypercube Laplacian $L_\gamma f(x) := \Delta f(x) + \gamma\,f(x)$ for
$\gamma \in \mathbb{R}$. -/
def cubeShiftedLaplacianC (γ : ℝ) (f : Ω[ι] → ℂ) (x : Ω[ι]) : ℂ :=
  cubeLaplacianC f x + (γ : ℂ) * f x

lemma cubeShiftedLaplacianC_def (γ : ℝ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    cubeShiftedLaplacianC γ f x = cubeLaplacianC f x + (γ : ℂ) * f x := rfl

@[simp, grind =] lemma cubeShiftedLaplacianC_zero_shift (f : Ω[ι] → ℂ) :
    cubeShiftedLaplacianC 0 f = cubeLaplacianC f := by
  ext x; simp [cubeShiftedLaplacianC_def]

@[simp, grind =] lemma cubeShiftedLaplacianC_zero (γ : ℝ) :
    cubeShiftedLaplacianC γ (0 : Ω[ι] → ℂ) = 0 := by
  ext x; simp [cubeShiftedLaplacianC_def]

lemma cubeShiftedLaplacianC_add (γ : ℝ) (f g : Ω[ι] → ℂ) :
    cubeShiftedLaplacianC γ (fun x ↦ f x + g x) =
      fun x ↦ cubeShiftedLaplacianC γ f x + cubeShiftedLaplacianC γ g x := by
  ext x; simp only [cubeShiftedLaplacianC_def, cubeLaplacianC_add]; ring

lemma cubeShiftedLaplacianC_sub (γ : ℝ) (f g : Ω[ι] → ℂ) :
    cubeShiftedLaplacianC γ (fun x ↦ f x - g x) =
      fun x ↦ cubeShiftedLaplacianC γ f x - cubeShiftedLaplacianC γ g x := by
  ext x; simp only [cubeShiftedLaplacianC_def, cubeLaplacianC_sub]; ring

lemma cubeShiftedLaplacianC_smul (γ : ℝ) (c : ℂ) (f : Ω[ι] → ℂ) :
    cubeShiftedLaplacianC γ (fun x ↦ c * f x) = fun x ↦ c * cubeShiftedLaplacianC γ f x := by
  ext x; simp only [cubeShiftedLaplacianC_def, cubeLaplacianC_smul]; ring

/-- Spectral multiplier formula $\widehat{L_\gamma f}(S) = (|S| + \gamma)\,\widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffC_cubeShiftedLaplacianC (γ : ℝ) (f : Ω[ι] → ℂ)
    (S : Finset ι) :
    fourierCoeffC (cubeShiftedLaplacianC γ f) S =
      (((S.card : ℝ) + γ : ℂ)) * fourierCoeffC f S := by
  change fourierCoeffC (fun x ↦ cubeLaplacianC f x + (γ : ℂ) * f x) S = _
  rw [fourierCoeffC_add, fourierCoeffC_cubeLaplacianC, fourierCoeffC_smul]; push_cast; ring

/-- Spectral multiplier formula $\widehat{L_\gamma^k f}(S) = (|S| + \gamma)^k\,\widehat{f}(S)$ for
iterates of `BooleanFunction.cubeShiftedLaplacianC`. -/
@[simp, grind =] theorem fourierCoeffC_iterate_cubeShiftedLaplacianC (γ : ℝ) (k : ℕ) (f : Ω[ι] → ℂ)
    (S : Finset ι) :
    fourierCoeffC ((cubeShiftedLaplacianC γ)^[k] f) S =
      (((S.card : ℝ) + γ : ℂ)) ^ k * fourierCoeffC f S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fourierCoeffC_cubeShiftedLaplacianC, ih, pow_succ']; ring

/-- Spectral complex power
$L_\gamma^z f(x) := \sum_{S \subseteq \iota} (|S| + \gamma)^z\,\widehat{f}(S)\,\chi_S(x)$ of the
shifted hypercube Laplacian. -/
def cubeShiftedLaplacianPowC (γ : ℝ) (z : ℂ) (f : Ω[ι] → ℂ) (x : Ω[ι]) : ℂ :=
  ∑ S : Finset ι, (((S.card : ℝ) + γ : ℂ) ^ z) * fourierCoeffC f S * (walshChar S x : ℂ)

lemma cubeShiftedLaplacianPowC_def (γ : ℝ) (z : ℂ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    cubeShiftedLaplacianPowC γ z f x =
      ∑ S : Finset ι, (((S.card : ℝ) + γ : ℂ) ^ z) * fourierCoeffC f S * (walshChar S x : ℂ) := rfl

/-- Spectral multiplier formula $\widehat{L_\gamma^z f}(S) = (|S| + \gamma)^z\,\widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffC_cubeShiftedLaplacianPowC (γ : ℝ) (z : ℂ) (f : Ω[ι] → ℂ)
    (S : Finset ι) :
    fourierCoeffC (cubeShiftedLaplacianPowC γ z f) S =
      (((S.card : ℝ) + γ : ℂ) ^ z) * fourierCoeffC f S := by
  classical
  change fourierCoeffC (fun x ↦ ∑ T : Finset ι,
    ((((T.card : ℝ) + γ : ℂ) ^ z) * fourierCoeffC f T) * (walshChar T x : ℂ)) S = _
  rw [fourierCoeffC_sum]; simp_rw [fourierCoeffC_smul, fourierCoeffC_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
    (fun hS ↦ absurd (Finset.mem_univ S) hS)]; simp

@[simp, grind =] lemma cubeShiftedLaplacianPowC_zero (γ : ℝ) (z : ℂ) :
    cubeShiftedLaplacianPowC γ z (0 : Ω[ι] → ℂ) = 0 := by
  ext x; simp [cubeShiftedLaplacianPowC_def]

lemma cubeShiftedLaplacianPowC_add (γ : ℝ) (z : ℂ) (f g : Ω[ι] → ℂ) :
    cubeShiftedLaplacianPowC γ z (fun x ↦ f x + g x) =
      fun x ↦ cubeShiftedLaplacianPowC γ z f x + cubeShiftedLaplacianPowC γ z g x := by
  ext x; simp only [cubeShiftedLaplacianPowC_def, fourierCoeffC_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma cubeShiftedLaplacianPowC_sub (γ : ℝ) (z : ℂ) (f g : Ω[ι] → ℂ) :
    cubeShiftedLaplacianPowC γ z (fun x ↦ f x - g x) =
      fun x ↦ cubeShiftedLaplacianPowC γ z f x - cubeShiftedLaplacianPowC γ z g x := by
  ext x; simp only [cubeShiftedLaplacianPowC_def, fourierCoeffC_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma cubeShiftedLaplacianPowC_smul (γ : ℝ) (z c : ℂ) (f : Ω[ι] → ℂ) :
    cubeShiftedLaplacianPowC γ z (fun x ↦ c * f x) =
      fun x ↦ c * cubeShiftedLaplacianPowC γ z f x := by
  ext x; simp only [cubeShiftedLaplacianPowC_def, fourierCoeffC_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma cubeShiftedLaplacianPowC_sum {α : Type*} (γ : ℝ) (z : ℂ) (s : Finset α)
    (f : α → Ω[ι] → ℂ) :
    cubeShiftedLaplacianPowC γ z (fun x ↦ ∑ a ∈ s, f a x) =
      fun x ↦ ∑ a ∈ s, cubeShiftedLaplacianPowC γ z (f a) x := by
  ext x; simp_rw [cubeShiftedLaplacianPowC_def, fourierCoeffC_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- At exponent $z = 0$, $L_\gamma^0$ is the identity operator for every $\gamma \in \mathbb{R}$. -/
@[simp, grind =] theorem cubeShiftedLaplacianPowC_zero_exp (γ : ℝ) (f : Ω[ι] → ℂ) :
    cubeShiftedLaplacianPowC γ 0 f = f :=
  eq_of_fourierCoeffC_eq fun S ↦ by simp

/-- **Agreement of spectral complex powers at natural exponents with iterates**:
$L_\gamma^{(k : \mathbb{C})} f = L_\gamma^{[k]} f$. -/
@[simp, grind =] theorem cubeShiftedLaplacianPowC_natCast (γ : ℝ) (k : ℕ) (f : Ω[ι] → ℂ) :
    cubeShiftedLaplacianPowC γ (k : ℂ) f = (cubeShiftedLaplacianC γ)^[k] f :=
  eq_of_fourierCoeffC_eq fun S ↦ by
    rw [fourierCoeffC_cubeShiftedLaplacianPowC, fourierCoeffC_iterate_cubeShiftedLaplacianC,
      Complex.cpow_natCast]

/-- **Holomorphicity of $z \mapsto L_\gamma^z f(x)$** on $\mathbb{C}$ when $\gamma > 0$. -/
theorem differentiable_cubeShiftedLaplacianPowC {γ : ℝ} (hγ : 0 < γ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    Differentiable ℂ (fun z : ℂ ↦ cubeShiftedLaplacianPowC γ z f x) := by
  simp_rw [cubeShiftedLaplacianPowC_def, mul_assoc]
  refine Differentiable.fun_sum fun S _ ↦ ?_
  have hpos : 0 < (S.card : ℝ) + γ := by positivity
  have hne : (((S.card : ℝ) + γ : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  exact (differentiable_id.const_cpow (Or.inl hne)).mul_const _

/-- **$L^2$ spectral bound for $L_\gamma^z$**: when $\gamma > 0$, $\mathrm{Re}\,z \ge 0$, and $f$
has complex Fourier degree at most $d$,
$\|L_\gamma^z f\|_2 \le (d + \gamma)^{\mathrm{Re}\,z}\,\|f\|_2$. -/
theorem HasFourierDegreeLEC.cubeLpNormC_two_cubeShiftedLaplacianPowC_le {d : ℕ} {γ : ℝ} {z : ℂ}
    {f : Ω[ι] → ℂ} (hf : HasFourierDegreeLEC d f) (hγ : 0 < γ) (hz : 0 ≤ z.re) :
    cubeLpNormC 2 (cubeShiftedLaplacianPowC γ z f) ≤
      ((d : ℝ) + γ) ^ z.re * cubeLpNormC 2 f := by
  have hdγ_pos : 0 < (d : ℝ) + γ := by positivity
  have hsq : cubeLpNormC 2 (cubeShiftedLaplacianPowC γ z f) ^ 2 ≤
      (((d : ℝ) + γ) ^ z.re * cubeLpNormC 2 f) ^ 2 := by
    rw [mul_pow, parseval_C, parseval_C, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [fourierCoeffC_cubeShiftedLaplacianPowC, norm_mul, mul_pow]
    by_cases hS : S.card ≤ d
    · have hSγ_pos : 0 < (S.card : ℝ) + γ := by positivity
      have hnorm : ‖(((S.card : ℝ) + γ : ℂ) ^ z)‖ = ((S.card : ℝ) + γ) ^ z.re := by
        simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using
          Complex.norm_cpow_eq_rpow_re_of_pos hSγ_pos z
      rw [hnorm]
      have hle_base : (S.card : ℝ) + γ ≤ (d : ℝ) + γ := by
        linarith [show (S.card : ℝ) ≤ (d : ℝ) from Nat.cast_le.mpr hS]
      have hle_rpow : ((S.card : ℝ) + γ) ^ z.re ≤ ((d : ℝ) + γ) ^ z.re :=
        Real.rpow_le_rpow hSγ_pos.le hle_base hz
      gcongr
    · rw [hf S (lt_of_not_ge hS)]; simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.rpow_nonneg hdγ_pos.le _) (cubeLpNormC_nonneg 2 f))

/-- **Continuity of $\|L_\gamma^k f\|_p$ as $\gamma \to 0$**: for $p > 0$ and $k \in \mathbb{N}$,
$\|( \Delta + \gamma I )^k f\|_p \to \|\Delta^k f\|_p$ as $\gamma \to 0$. -/
theorem tendsto_cubeLpNormC_iterate_cubeShiftedLaplacianC {p : ℝ} (hp : 0 < p) (k : ℕ)
    (f : Ω[ι] → ℂ) :
    Tendsto (fun γ : ℝ ↦ cubeLpNormC p ((cubeShiftedLaplacianC γ)^[k] f))
      (𝓝 0) (𝓝 (cubeLpNormC p (cubeLaplacianC^[k] f))) := by
  have htend_pt : ∀ x : Ω[ι],
      Tendsto (fun γ : ℝ ↦ ((cubeShiftedLaplacianC γ)^[k] f) x)
        (𝓝 0) (𝓝 ((cubeLaplacianC^[k] f) x)) := fun x ↦ by
    have hexp_shift : ∀ γ : ℝ, ((cubeShiftedLaplacianC γ)^[k] f) x =
        ∑ S : Finset ι, (((S.card : ℝ) + γ : ℂ)) ^ k * fourierCoeffC f S * (walshChar S x : ℂ) :=
      fun γ ↦ by
        rw [fourier_inversion_C ((cubeShiftedLaplacianC γ)^[k] f) x]
        exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeffC_iterate_cubeShiftedLaplacianC]
    have hexp_lim : ((cubeLaplacianC^[k] f) x) =
        ∑ S : Finset ι, (((S.card : ℝ) + (0 : ℝ) : ℂ)) ^ k * fourierCoeffC f S *
          (walshChar S x : ℂ) := by
      rw [fourier_inversion_C (cubeLaplacianC^[k] f) x]
      exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeffC_iterate_cubeLaplacianC]; simp
    simp_rw [hexp_shift, hexp_lim]
    refine tendsto_finset_sum_nhds (β := ℂ) Finset.univ fun S _ ↦ ?_
    exact ((((continuous_const.add Complex.continuous_ofReal).pow k).mul continuous_const).mul
      continuous_const).continuousAt.tendsto
  simp_rw [cubeLpNormC_eq_sum]
  exact ((tendsto_finset_sum_nhds (β := ℝ) Finset.univ fun x _ ↦
    (htend_pt x).norm.rpow tendsto_const_nhds (Or.inr hp)).div_const _).rpow
    tendsto_const_nhds (Or.inr (by positivity))
end ShiftedLaplacian

/-! ### Tail Spaces $\mathrm{Tail}_{\ge d}$ and Cowling Imaginary-Power Interface -/

section TailSpaceAndImaginaryPowers
variable {ι : Type*} [Fintype ι]
/-- Predicate asserting that $f$ lies in the $d$-th complex Walsh–Fourier tail space
$\mathrm{Tail}_{\ge d}$, i.e., $\widehat{f}(S) = 0$ whenever $|S| < d$. -/
def HasFourierMinDegreeGEC (d : ℕ) (f : Ω[ι] → ℂ) : Prop :=
  ∀ S : Finset ι, S.card < d → fourierCoeffC f S = 0

lemma hasFourierMinDegreeGEC_def (d : ℕ) (f : Ω[ι] → ℂ) :
    HasFourierMinDegreeGEC d f = (∀ S : Finset ι, S.card < d → fourierCoeffC f S = 0) := rfl

@[simp, grind =] lemma hasFourierMinDegreeGEC_iff {d : ℕ} {f : Ω[ι] → ℂ} :
    HasFourierMinDegreeGEC d f ↔ ∀ S : Finset ι, S.card < d → fourierCoeffC f S = 0 := Iff.rfl

@[grind =] lemma hasFourierMinDegreeGEC_zero_deg (f : Ω[ι] → ℂ) :
    HasFourierMinDegreeGEC 0 f := fun _ hS ↦ absurd hS (Nat.not_lt_zero _)

lemma HasFourierMinDegreeGEC.antitone {d₁ d₂ : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierMinDegreeGEC d₂ f) (hd : d₁ ≤ d₂) : HasFourierMinDegreeGEC d₁ f :=
  fun S hS ↦ hf S (hS.trans_le hd)

lemma hasFourierMinDegreeGEC_zero (d : ℕ) : HasFourierMinDegreeGEC d (0 : Ω[ι] → ℂ) :=
  fun S _ ↦ fourierCoeffC_zero S

lemma HasFourierMinDegreeGEC.add {d : ℕ} {f g : Ω[ι] → ℂ}
    (hf : HasFourierMinDegreeGEC d f) (hg : HasFourierMinDegreeGEC d g) :
    HasFourierMinDegreeGEC d (fun x ↦ f x + g x) :=
  fun S hS ↦ by rw [fourierCoeffC_add, hf S hS, hg S hS, add_zero]

lemma HasFourierMinDegreeGEC.sub {d : ℕ} {f g : Ω[ι] → ℂ}
    (hf : HasFourierMinDegreeGEC d f) (hg : HasFourierMinDegreeGEC d g) :
    HasFourierMinDegreeGEC d (fun x ↦ f x - g x) :=
  fun S hS ↦ by rw [fourierCoeffC_sub, hf S hS, hg S hS, sub_zero]

lemma HasFourierMinDegreeGEC.smul {d : ℕ} (c : ℂ) {f : Ω[ι] → ℂ}
    (hf : HasFourierMinDegreeGEC d f) : HasFourierMinDegreeGEC d (fun x ↦ c * f x) :=
  fun S hS ↦ by rw [fourierCoeffC_smul, hf S hS, mul_zero]

lemma hasFourierMinDegreeGEC_walshChar {d : ℕ} {S : Finset ι} (hS : d ≤ S.card) :
    HasFourierMinDegreeGEC d (fun x ↦ (walshChar S x : ℂ)) := fun T hT ↦ by
  classical rw [fourierCoeffC_walshChar]; simp [show S ≠ T from fun h ↦ not_lt_of_ge hS (h ▸ hT)]

/-- `BooleanFunction.cubeHeatOpC` preserves the tail space $\mathrm{Tail}_{\ge d}$. -/
theorem HasFourierMinDegreeGEC.cubeHeatOpC {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierMinDegreeGEC d f) (t : ℝ) :
    HasFourierMinDegreeGEC d (BooleanFunction.cubeHeatOpC t f) :=
  fun S hS ↦ by rw [fourierCoeffC_cubeHeatOpC, hf S hS, mul_zero]

/-- **$L^2$ exponential heat decay on $\mathrm{Tail}_{\ge d}$**: for $t \ge 0$ and
$f \in \mathrm{Tail}_{\ge d}$, $\|e^{-t\Delta} f\|_2 \le e^{-t d}\,\|f\|_2$. -/
theorem HasFourierMinDegreeGEC.cubeLpNormC_two_cubeHeatOpC_le {d : ℕ} {t : ℝ} {f : Ω[ι] → ℂ}
    (hf : HasFourierMinDegreeGEC d f) (ht : 0 ≤ t) :
    cubeLpNormC 2 (BooleanFunction.cubeHeatOpC t f) ≤
      Real.exp (-t * (d : ℝ)) * cubeLpNormC 2 f := by
  have hsq : cubeLpNormC 2 (BooleanFunction.cubeHeatOpC t f) ^ 2 ≤
      (Real.exp (-t * (d : ℝ)) * cubeLpNormC 2 f) ^ 2 := by
    rw [mul_pow, parseval_C, parseval_C, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [fourierCoeffC_cubeHeatOpC, norm_mul, mul_pow]
    by_cases hS : d ≤ S.card
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-t * (S.card : ℝ)) ≤ Real.exp (-t * (d : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [show (d : ℝ) ≤ (S.card : ℝ) from Nat.cast_le.mpr hS])
      gcongr
    · rw [hf S (lt_of_not_ge hS)]; simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_nonneg _) (cubeLpNormC_nonneg 2 f))
end TailSpaceAndImaginaryPowers

section CowlingInterface
/-- Dimension-free Cowling imaginary-power $L^p$ bound predicate for the shifted hypercube Laplacian
$L_\gamma = \Delta + \gamma I$: $1 < C$ and for all $n \in \mathbb{N}$, $\gamma > 0$,
$u \in \mathbb{R}$, and $f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathbb{C}$,
$\|L_\gamma^{i u} f\|_p \le C \exp\bigl((\pi |1/p - 1/2| + 1) |u|\bigr) \|f\|_p$. -/
def HasCubeImaginaryPowerBound (p C : ℝ) : Prop :=
  1 < C ∧ ∀ (n : ℕ) (γ : ℝ), 0 < γ → ∀ (u : ℝ) (f : Ω[Fin n] → ℂ),
    cubeLpNormC p (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f) ≤
      C * Real.exp ((Real.pi * |1 / p - 1 / 2| + 1) * |u|) * cubeLpNormC p f

lemma hasCubeImaginaryPowerBound_def (p C : ℝ) :
    HasCubeImaginaryPowerBound p C =
      (1 < C ∧ ∀ (n : ℕ) (γ : ℝ), 0 < γ → ∀ (u : ℝ) (f : Ω[Fin n] → ℂ),
        cubeLpNormC p (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f) ≤
          C * Real.exp ((Real.pi * |1 / p - 1 / 2| + 1) * |u|) * cubeLpNormC p f) := rfl

@[simp, grind =] lemma hasCubeImaginaryPowerBound_iff {p C : ℝ} :
    HasCubeImaginaryPowerBound p C ↔
      1 < C ∧ ∀ (n : ℕ) (γ : ℝ), 0 < γ → ∀ (u : ℝ) (f : Ω[Fin n] → ℂ),
        cubeLpNormC p (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f) ≤
          C * Real.exp ((Real.pi * |1 / p - 1 / 2| + 1) * |u|) * cubeLpNormC p f := Iff.rfl

/-- Monotonicity of `BooleanFunction.HasCubeImaginaryPowerBound` in the constant $C$. -/
theorem HasCubeImaginaryPowerBound.mono {p C₁ C₂ : ℝ}
    (h : HasCubeImaginaryPowerBound p C₁) (hC : C₁ ≤ C₂) :
    HasCubeImaginaryPowerBound p C₂ :=
  ⟨h.1.trans_le hC, fun n γ hγ u f ↦ (h.2 n γ hγ u f).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)) (cubeLpNormC_nonneg p f)⟩

/-- Coordinate-reindexing invariance of `BooleanFunction.cubeShiftedLaplacianPowC`. -/
lemma cubeShiftedLaplacianPowC_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (γ : ℝ) (z : ℂ) (f : Ω[ι'] → ℂ) (x : Ω[ι]) :
    cubeShiftedLaplacianPowC γ z (fun y : Ω[ι] ↦ f (y ∘ e)) x =
      cubeShiftedLaplacianPowC γ z f (x ∘ e) := by
  rw [cubeShiftedLaplacianPowC_def, cubeShiftedLaplacianPowC_def]
  simp_rw [fourierCoeffC_comp_equiv e f]
  refine Finset.sum_bij (fun S _ ↦ S.map e.symm.toEmbedding) (fun _ _ ↦ Finset.mem_univ _)
    (fun S₁ _ S₂ _ h ↦ Finset.map_injective e.symm.toEmbedding h)
    (fun T _ ↦ ⟨T.map e.toEmbedding, Finset.mem_univ _, by ext j; simp⟩) (fun S _ ↦ ?_)
  have hwalsh : walshChar S x = walshChar (S.map e.symm.toEmbedding) (x ∘ e) := by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [Finset.card_map, hwalsh]

/-- Transfer of `BooleanFunction.HasCubeImaginaryPowerBound` from `Fin n → Bool` to any finite
index type `[Fintype ι]`. -/
theorem HasCubeImaginaryPowerBound.cubeLpNormC_le {ι : Type*} [Fintype ι] {p C γ : ℝ}
    (h : HasCubeImaginaryPowerBound p C) (hγ : 0 < γ) (u : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f) ≤
      C * Real.exp ((Real.pi * |1 / p - 1 / 2| + 1) * |u|) * cubeLpNormC p f := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eΩ : Ω[Fin (Fintype.card ι)] ≃ Ω[ι] :=
    ⟨fun y ↦ y ∘ e, fun x ↦ x ∘ e.symm,
      fun y ↦ funext fun i ↦ by simp, fun x ↦ funext fun i ↦ by simp⟩
  have h1 : cubeLpNormC p (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f) =
      cubeLpNormC p (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ))
        (fun y : Ω[Fin (Fintype.card ι)] ↦ f (y ∘ e))) := by
    rw [← cubeLpNormC_comp_equiv eΩ p (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f)]
    congr 1; funext y
    exact (cubeShiftedLaplacianPowC_comp_equiv e γ (Complex.I * (u : ℂ)) f y).symm
  rw [h1, ← cubeLpNormC_comp_equiv eΩ p f]
  exact h.2 (Fintype.card ι) γ hγ u _

/-- **Unconditional (under standard Lean axioms) imaginary-power bound at $p = 2$**: for every $C >
1$,
`BooleanFunction.HasCubeImaginaryPowerBound 2 C` holds via Parseval's identity. -/
theorem hasCubeImaginaryPowerBound_two_of_one_lt {C : ℝ} (hC : 1 < C) :
    HasCubeImaginaryPowerBound 2 C := by
  refine ⟨hC, fun n γ hγ u f ↦ ?_⟩
  have hre : (Complex.I * (u : ℂ)).re = 0 := by simp
  have hlhs : cubeLpNormC 2 (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f) =
      cubeLpNormC 2 f := by
    have hsq : cubeLpNormC 2 (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f) ^ 2 =
        cubeLpNormC 2 f ^ 2 := by
      rw [parseval_C, parseval_C]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hpos : 0 < (S.card : ℝ) + γ := by positivity
      have hnorm : ‖(((S.card : ℝ) + γ : ℂ) ^ (Complex.I * (u : ℂ)))‖ = 1 := by
        rw [show (((S.card : ℝ) + γ : ℂ)) = (((S.card : ℝ) + γ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre, Real.rpow_zero]
      rw [fourierCoeffC_cubeShiftedLaplacianPowC, norm_mul, hnorm, one_mul]
    nlinarith [cubeLpNormC_nonneg 2 (cubeShiftedLaplacianPowC γ (Complex.I * (u : ℂ)) f),
      cubeLpNormC_nonneg 2 f]
  rw [hlhs]
  have hexp_ge : 1 ≤ Real.exp ((Real.pi * |1 / (2 : ℝ) - 1 / 2| + 1) * |u|) :=
    Real.one_le_exp (by positivity)
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (by nlinarith :
      1 ≤ C * Real.exp ((Real.pi * |1 / (2 : ℝ) - 1 / 2| + 1) * |u|)) (cubeLpNormC_nonneg 2 f)

/-- Concrete unconditional $p = 2$ witness `HasCubeImaginaryPowerBound 2 2`. -/
theorem hasCubeImaginaryPowerBound_two : HasCubeImaginaryPowerBound 2 2 :=
  hasCubeImaginaryPowerBound_two_of_one_lt one_lt_two

/-- Sharpness of $1 < C$ in `BooleanFunction.HasCubeImaginaryPowerBound`. -/
theorem not_hasCubeImaginaryPowerBound_of_le_one {p C : ℝ} (hC : C ≤ 1) :
    ¬ HasCubeImaginaryPowerBound p C :=
  fun h ↦ not_lt_of_ge hC h.1
end CowlingInterface

/-! ### Non-Vacuity and Separation Witnesses on `Fin 2 → Bool` -/

section Witnesses
/-- Positive witness for `BooleanFunction.HasFourierMinDegreeGEC` on `Fin 2 → Bool`. -/
lemma exists_hasFourierMinDegreeGEC_one_fin_two :
    ∃ f : Ω[Fin 2] → ℂ, f ≠ 0 ∧ HasFourierMinDegreeGEC 1 f := by
  refine ⟨fun x ↦ (walshChar ({0} : Finset (Fin 2)) x : ℂ), ?_,
    hasFourierMinDegreeGEC_walshChar (by simp)⟩
  intro h; have h0 := congr_fun h (fun _ ↦ false)
  simp [walshChar_singleton, boolSign_false] at h0

/-- Negative witness for `BooleanFunction.HasFourierMinDegreeGEC` on `Fin 2 → Bool`. -/
lemma exists_not_hasFourierMinDegreeGEC_one_fin_two :
    ∃ f : Ω[Fin 2] → ℂ, ¬ HasFourierMinDegreeGEC 1 f := by
  refine ⟨fun _ ↦ (1 : ℂ), fun h ↦ ?_⟩
  have h0 := h (∅ : Finset (Fin 2)) (by simp); simp at h0
end Witnesses

end BooleanFunction
