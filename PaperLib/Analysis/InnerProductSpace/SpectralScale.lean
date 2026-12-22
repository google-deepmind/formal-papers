module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.InnerProductSpace.TraceClassSpectral
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison

/-!
# Spectral Scales, Wave Propagators, Fractional Powers, and Heinz–Kato Interpolation

Spectral functional calculus, fractional-power Hilbert scales $H^\beta$, spectral cosine and sine
wave propagators, finite-dimensional positive self-adjoint fractional powers (specialized from
`ContinuousLinearMap.posRpow` in `PaperLib.Analysis.InnerProductSpace.TraceClassSpectral`),
Heinz–Kato and Löwner–Heinz interpolation, and Hilbert–Schmidt spectral Parseval identities on real
Hilbert spaces, built on canonical `HilbertBasis`, `OrthonormalBasis`, `ContinuousLinearMap`,
`lp.diagonalCLM`, `LinearMap.IsSymmetric.cfc`, `Real.sinc`, and `hilbertSchmidtEnergy`.

## Main declarations

- `HilbertBasis`: `spectralMultiplier`, `InSpectralSpace`, `spectralNormSq`, `spectralNorm`,
  `spectralPow`, `spectralPowApply`, `spectralNorm_interp_le`, `spectralNorm_heinzKato`,
  `spectralCos`, `spectralSinNorm`, `spectralSin` (with algebraic, energy, derivative, and scale
  bounds).
- `ContinuousLinearMap`: `posPow`, `posPow_eq_posRpow`, `posPow_add`, `posPow_posPow`,
  `norm_posPow_interp_le`, `norm_posPow_heinzKato`, `norm_posPow_half_heinzKato`,
  `inner_posPow_le_of_inner_le`, `hilbertSchmidtEnergy_comp_spectralMultiplier`,
  `hilbertSchmidtEnergy_spectralMultiplier_comp`, `sq_hilbertSchmidtNorm_spectralMultiplier_comp`.
- Witnesses: `HilbertBasis.witness_inSpectralSpace_finTwo`,
  `HilbertBasis.witness_not_inSpectralSpace_l2`, `ContinuousLinearMap.witness_posPow_finTwo`,
  `HilbertBasis.witness_wave_propagators_finTwo`.
-/

public section

open Filter Topology
open scoped InnerProductSpace ENNReal lp

namespace HilbertBasis

private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

/-! ### Bounded Spectral Multipliers -/

section SpectralMultiplier

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

private lemma memℓp_infty_of_abs_le {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C) : Memℓp f ∞ := by
  obtain ⟨C, hC⟩ := hf
  exact memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hC i⟩

/-- Bounded spectral multiplier associated with a bounded real symbol `f : ι → ℝ` relative to a
Hilbert basis `b`, defined by conjugating `lp.diagonalCLM` with `b.repr`. -/
noncomputable def spectralMultiplier (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) : H →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) ⟨f, memℓp_infty_of_abs_le hf⟩).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem spectralMultiplier_def (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x : H) :
    b.spectralMultiplier f hf x = b.repr.symm (lp.diagonalCLM (p := 2)
      ⟨f, memℓp_infty ⟨hf.choose, by
        rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hf.choose_spec i⟩⟩ (b.repr x)) := by rfl
@[simp] theorem repr_spectralMultiplier (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x : H) (i : ι) :
    b.repr (b.spectralMultiplier f hf x) i = f i * b.repr x i := by simp [spectralMultiplier_def]
@[simp] theorem spectralMultiplier_apply_basis (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (i : ι) :
    b.spectralMultiplier f hf (b i) = f i • b i := by
  classical
  apply b.repr.injective; ext j
  simp only [repr_spectralMultiplier, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

/-- Two bounded symbols that agree pointwise define the same spectral multiplier. -/
theorem spectralMultiplier_congr {f g : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hg : ∃ C, ∀ i, |g i| ≤ C) (hfg : ∀ i, f i = g i) :
    b.spectralMultiplier f hf = b.spectralMultiplier g hg := by
  ext x; apply b.repr.injective; ext i; simp [hfg i]

/-- Pointwise Parseval formula for the squared norm of a spectral multiplier. -/
theorem norm_sq_spectralMultiplier (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x : H) :
    ‖b.spectralMultiplier f hf x‖ ^ 2 = ∑' i, (f i) ^ 2 * (b.repr x i) ^ 2 := by
  rw [← b.tsum_norm_inner_sq]
  exact tsum_congr fun i ↦ by
    rw [← b.repr_apply_apply, repr_spectralMultiplier, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Pointwise norm bound for a bounded spectral multiplier. -/
theorem norm_spectralMultiplier_apply_le (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, |f i| ≤ C) (x : H) :
    ‖b.spectralMultiplier f hf x‖ ≤ C * ‖x‖ := by
  let d : ℓ^∞(ι, ℝ) := ⟨f, memℓp_infty_of_abs_le hf⟩
  have hnorm : ‖d‖ ≤ C :=
    lp.norm_le_of_forall_le hC fun i ↦ by simpa [d, Real.norm_eq_abs] using hbound i
  calc ‖b.spectralMultiplier f hf x‖
      = ‖lp.diagonalCLM (p := 2) d (b.repr x)‖ := by
        rw [spectralMultiplier_def, b.repr.symm.norm_map]
    _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖b.repr x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖d‖ * ‖x‖ := by rw [lp.norm_diagonalCLM, b.repr.norm_map]
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)

/-- Operator norm bound for a bounded spectral multiplier. -/
theorem norm_spectralMultiplier_le (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, |f i| ≤ C) : ‖b.spectralMultiplier f hf‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (b.norm_spectralMultiplier_apply_le f hf hC hbound)

/-- Composition of spectral multipliers multiplies their symbols. -/
theorem spectralMultiplier_comp {f g : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hg : ∃ C, ∀ i, |g i| ≤ C)
    (hfg : ∃ C, ∀ i, |f i * g i| ≤ C := ⟨max hf.choose 0 * max hg.choose 0, fun i ↦ by
      rw [abs_mul]; exact mul_le_mul ((hf.choose_spec i).trans (le_max_left _ _))
        ((hg.choose_spec i).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩) :
    (b.spectralMultiplier f hf).comp (b.spectralMultiplier g hg) =
      b.spectralMultiplier (fun i ↦ f i * g i) hfg := by
  ext x; apply b.repr.injective; ext i; simp [mul_assoc]
/-- Sum of spectral multipliers adds their symbols. -/
theorem spectralMultiplier_add {f g : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hg : ∃ C, ∀ i, |g i| ≤ C)
    (hfg : ∃ C, ∀ i, |f i + g i| ≤ C := ⟨hf.choose + hg.choose, fun i ↦
      (abs_add_le _ _).trans (add_le_add (hf.choose_spec i) (hg.choose_spec i))⟩) :
    b.spectralMultiplier f hf + b.spectralMultiplier g hg =
      b.spectralMultiplier (fun i ↦ f i + g i) hfg := by
  ext x; apply b.repr.injective; ext i; simp [add_mul]
/-- Difference of spectral multipliers subtracts their symbols. -/
theorem spectralMultiplier_sub {f g : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hg : ∃ C, ∀ i, |g i| ≤ C)
    (hfg : ∃ C, ∀ i, |f i - g i| ≤ C := ⟨hf.choose + hg.choose, fun i ↦
      (abs_sub _ _).trans (add_le_add (hf.choose_spec i) (hg.choose_spec i))⟩) :
    b.spectralMultiplier f hf - b.spectralMultiplier g hg =
      b.spectralMultiplier (fun i ↦ f i - g i) hfg := by
  ext x; apply b.repr.injective; ext i; simp [sub_mul]
/-- Scalar multiple of a spectral multiplier scales its symbol. -/
theorem spectralMultiplier_smul (c : ℝ) {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hcf : ∃ C, ∀ i, |c * f i| ≤ C := ⟨|c| * max hf.choose 0, fun i ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((hf.choose_spec i).trans (le_max_left _ _)) (abs_nonneg c)⟩) :
    c • b.spectralMultiplier f hf = b.spectralMultiplier (fun i ↦ c * f i) hcf := by
  ext x; apply b.repr.injective; ext i; simp [mul_assoc]
@[simp] theorem spectralMultiplier_one
    (h1 : ∃ C, ∀ _ : ι, |(1 : ℝ)| ≤ C := ⟨1, fun _ ↦ by norm_num⟩) :
    b.spectralMultiplier (fun _ ↦ 1) h1 = ContinuousLinearMap.id ℝ H := by
  ext x; apply b.repr.injective; ext i; simp
@[simp] theorem spectralMultiplier_zero
    (h0 : ∃ C, ∀ _ : ι, |(0 : ℝ)| ≤ C := ⟨0, fun _ ↦ by norm_num⟩) :
    b.spectralMultiplier (fun _ ↦ 0) h0 = 0 := by
  ext x; apply b.repr.injective; ext i; simp

/-- Inner product expansion for a bounded spectral multiplier. -/
theorem inner_spectralMultiplier (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) (x y : H) :
    ⟪b.spectralMultiplier f hf x, y⟫_ℝ = ∑' i, f i * b.repr x i * b.repr y i := by
  rw [← (b.hasSum_inner_mul_inner (b.spectralMultiplier f hf x) y).tsum_eq]
  exact tsum_congr fun i ↦ by
    rw [real_inner_comm (b i)]; simp only [← b.repr_apply_apply, repr_spectralMultiplier]

/-- Every real bounded spectral multiplier is symmetric. -/
theorem isSymmetric_spectralMultiplier (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) :
    ((b.spectralMultiplier f hf) : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
  change ⟪b.spectralMultiplier f hf x, y⟫_ℝ = ⟪x, b.spectralMultiplier f hf y⟫_ℝ
  rw [real_inner_comm (b.spectralMultiplier f hf y) x, inner_spectralMultiplier,
    inner_spectralMultiplier]
  exact tsum_congr fun i ↦ by ring
/-- Every real bounded spectral multiplier on a complete Hilbert space is self-adjoint. -/
@[simp] theorem adjoint_spectralMultiplier [CompleteSpace H] (f : ι → ℝ)
    (hf : ∃ C, ∀ i, |f i| ≤ C) :
    ContinuousLinearMap.adjoint (b.spectralMultiplier f hf) = b.spectralMultiplier f hf :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (b.isSymmetric_spectralMultiplier f hf)).adjoint_eq
/-- Any two bounded spectral multipliers relative to the same Hilbert basis commute. -/
theorem spectralMultiplier_commute {f g : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hg : ∃ C, ∀ i, |g i| ≤ C) :
    Commute (b.spectralMultiplier f hf) (b.spectralMultiplier g hg) := by
  rw [Commute, SemiconjBy]; ext x; apply b.repr.injective; ext i
  simp only [mul_apply_eq_comp, repr_spectralMultiplier]; ring
/-- A spectral multiplier with nonnegative symbol is positive semidefinite. -/
theorem inner_spectralMultiplier_self_nonneg {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hnn : ∀ i, 0 ≤ f i) (x : H) : 0 ≤ ⟪b.spectralMultiplier f hf x, x⟫_ℝ := by
  rw [inner_spectralMultiplier]
  exact tsum_nonneg fun i ↦ by rw [mul_assoc]; exact mul_nonneg (hnn i) (mul_self_nonneg _)

end SpectralMultiplier

/-! ### Fractional Powers and Hilbert Spectral Scales -/

section SpectralScale

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

/-- Membership of `x : H` in the fractional-power Hilbert spectral space $H^\beta$ associated
with a Hilbert basis `b` and spectral weights `ev : ι → ℝ`. -/
def InSpectralSpace (ev : ι → ℝ) (β : ℝ) (x : H) : Prop :=
  Summable fun i ↦ (ev i) ^ β * (b.repr x i) ^ 2

theorem inSpectralSpace_def (ev : ι → ℝ) (β : ℝ) (x : H) :
    b.InSpectralSpace ev β x = Summable (fun i ↦ (ev i) ^ β * (b.repr x i) ^ 2) := by rfl
@[simp, grind =] theorem inSpectralSpace_iff (ev : ι → ℝ) (β : ℝ) (x : H) :
    b.InSpectralSpace ev β x ↔ Summable fun i ↦ (ev i) ^ β * (b.repr x i) ^ 2 := by rfl

/-- Squared fractional-power spectral norm $\sum_i \lambda_i^\beta \langle b_i, x \rangle^2$. -/
noncomputable def spectralNormSq (ev : ι → ℝ) (β : ℝ) (x : H) : ℝ :=
  ∑' i, (ev i) ^ β * (b.repr x i) ^ 2
theorem spectralNormSq_def (ev : ι → ℝ) (β : ℝ) (x : H) :
    b.spectralNormSq ev β x = ∑' i, (ev i) ^ β * (b.repr x i) ^ 2 := by rfl

/-- Fractional-power spectral norm
$\|x\|_{H^\beta} = (\sum_i \lambda_i^\beta \langle b_i, x \rangle^2)^{1/2}$. -/
noncomputable def spectralNorm (ev : ι → ℝ) (β : ℝ) (x : H) : ℝ :=
  Real.sqrt (b.spectralNormSq ev β x)
theorem spectralNorm_def (ev : ι → ℝ) (β : ℝ) (x : H) :
    b.spectralNorm ev β x = Real.sqrt (b.spectralNormSq ev β x) := by rfl

theorem inSpectralSpace_zero (ev : ι → ℝ) (β : ℝ) : b.InSpectralSpace ev β 0 := by
  simp [inSpectralSpace_iff]
theorem inSpectralSpace_smul (ev : ι → ℝ) (β c : ℝ) {x : H} (hx : b.InSpectralSpace ev β x) :
    b.InSpectralSpace ev β (c • x) := by
  rw [inSpectralSpace_iff] at hx ⊢; convert hx.mul_left (c ^ 2) using 1
  ext i; simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow]; ring
theorem inSpectralSpace_neg (ev : ι → ℝ) (β : ℝ) {x : H} (hx : b.InSpectralSpace ev β x) :
    b.InSpectralSpace ev β (-x) := by simpa using b.inSpectralSpace_smul ev β (-1) hx

/-- The spectral space $H^\beta$ is closed under addition when the weights `ev` are nonnegative. -/
theorem inSpectralSpace_add {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ) {x y : H}
    (hx : b.InSpectralSpace ev β x) (hy : b.InSpectralSpace ev β y) :
    b.InSpectralSpace ev β (x + y) := by
  rw [inSpectralSpace_iff] at hx hy ⊢
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i) β) (sq_nonneg _)) (fun i ↦ ?_)
    ((hx.mul_left 2).add (hy.mul_left 2))
  simp only [map_add, FunLike.coe_add, Pi.add_apply]
  have hsq : (b.repr x i + b.repr y i) ^ 2 ≤ 2 * (b.repr x i) ^ 2 + 2 * (b.repr y i) ^ 2 := by
    nlinarith [sq_nonneg (b.repr x i - b.repr y i)]
  linarith [mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (hev i) β)]

theorem inSpectralSpace_sub {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ) {x y : H}
    (hx : b.InSpectralSpace ev β x) (hy : b.InSpectralSpace ev β y) :
    b.InSpectralSpace ev β (x - y) :=
  sub_eq_add_neg x y ▸ b.inSpectralSpace_add hev β hx (b.inSpectralSpace_neg ev β hy)
theorem inSpectralSpace_basis (ev : ι → ℝ) (β : ℝ) (i : ι) :
    b.InSpectralSpace ev β (b i) := by
  classical
  exact summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
    simp [b.repr_self, lp.single_apply, Finset.mem_singleton.not.mp hj]
theorem inSpectralSpace_zero_exp (ev : ι → ℝ) (x : H) : b.InSpectralSpace ev 0 x := by
  simpa only [inSpectralSpace_iff, Real.rpow_zero, one_mul, b.repr_apply_apply,
    Real.norm_eq_abs, sq_abs] using b.summable_norm_inner_sq x

theorem spectralNormSq_nonneg {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ) (x : H) :
    0 ≤ b.spectralNormSq ev β x :=
  tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i) β) (sq_nonneg _)
theorem spectralNorm_nonneg (ev : ι → ℝ) (β : ℝ) (x : H) :
    0 ≤ b.spectralNorm ev β x := Real.sqrt_nonneg _
theorem spectralNorm_sq {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ) (x : H) :
    (b.spectralNorm ev β x) ^ 2 = b.spectralNormSq ev β x :=
  Real.sq_sqrt (b.spectralNormSq_nonneg hev β x)
@[simp] theorem spectralNormSq_zero (ev : ι → ℝ) (β : ℝ) :
    b.spectralNormSq ev β 0 = 0 := by simp [spectralNormSq_def]
@[simp] theorem spectralNorm_zero (ev : ι → ℝ) (β : ℝ) :
    b.spectralNorm ev β 0 = 0 := by simp [spectralNorm_def]
theorem spectralNormSq_smul (ev : ι → ℝ) (β c : ℝ) (x : H) :
    b.spectralNormSq ev β (c • x) = c ^ 2 * b.spectralNormSq ev β x := by
  rw [spectralNormSq_def, spectralNormSq_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow]; ring
@[simp] theorem spectralNorm_smul (ev : ι → ℝ) (β c : ℝ) (x : H) :
    b.spectralNorm ev β (c • x) = |c| * b.spectralNorm ev β x := by
  rw [spectralNorm_def, spectralNorm_def, spectralNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]
@[simp] theorem spectralNorm_neg (ev : ι → ℝ) (β : ℝ) (x : H) :
    b.spectralNorm ev β (-x) = b.spectralNorm ev β x := by
  simpa using b.spectralNorm_smul ev β (-1) x

/-- Triangle inequality for the fractional-power spectral norm on $H^\beta$. -/
theorem spectralNorm_add_le {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ) {x y : H}
    (hx : b.InSpectralSpace ev β x) (hy : b.InSpectralSpace ev β y) :
    b.spectralNorm ev β (x + y) ≤ b.spectralNorm ev β x + b.spectralNorm ev β y := by
  have hnn : ∀ i, 0 ≤ (ev i) ^ β := fun i ↦ Real.rpow_nonneg (hev i) β
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (b.spectralNorm_nonneg ev β x) (b.spectralNorm_nonneg ev β y)) ?_
  rw [b.spectralNorm_sq hev, spectralNormSq_def]
  refine (b.inSpectralSpace_add hev β hx hy).tsum_le_of_sum_le fun s ↦ ?_
  have hsum_le (z : H) (hz : b.InSpectralSpace ev β z) :
      ∑ i ∈ s, (ev i) ^ β * (b.repr z i) ^ 2 ≤ (b.spectralNorm ev β z) ^ 2 := by
    rw [b.spectralNorm_sq hev, spectralNormSq_def]
    exact hz.sum_le_tsum s fun i _ ↦ mul_nonneg (hnn i) (sq_nonneg _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun i ↦ Real.sqrt ((ev i) ^ β) * b.repr x i) (fun i ↦ Real.sqrt ((ev i) ^ β) * b.repr y i)
  have hsq_eq (z : H) : ∑ i ∈ s, (Real.sqrt ((ev i) ^ β) * b.repr z i) ^ 2 =
      ∑ i ∈ s, (ev i) ^ β * (b.repr z i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hnn i)]
  have hexp : ∑ i ∈ s, (ev i) ^ β * (b.repr (x + y) i) ^ 2 =
      ∑ i ∈ s, (ev i) ^ β * (b.repr x i) ^ 2 + 2 * ∑ i ∈ s,
        (Real.sqrt ((ev i) ^ β) * b.repr x i) * (Real.sqrt ((ev i) ^ β) * b.repr y i) +
      ∑ i ∈ s, (ev i) ^ β * (b.repr y i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [map_add, FunLike.coe_add, Pi.add_apply]
      rw [show (Real.sqrt ((ev i) ^ β) * b.repr x i) * (Real.sqrt ((ev i) ^ β) * b.repr y i) =
        (ev i) ^ β * b.repr x i * b.repr y i by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hnn i)]; ring]; ring
  rw [hsq_eq x, hsq_eq y] at hcs
  have hprod := mul_le_mul (Real.sqrt_le_iff.mpr ⟨b.spectralNorm_nonneg _ _ _, hsum_le x hx⟩)
    (Real.sqrt_le_iff.mpr ⟨b.spectralNorm_nonneg _ _ _, hsum_le y hy⟩)
    (Real.sqrt_nonneg _) (b.spectralNorm_nonneg _ _ _)
  rw [hexp]; nlinarith [hsum_le x hx, hsum_le y hy]

@[simp] theorem spectralNorm_zero_exp (ev : ι → ℝ) (x : H) : b.spectralNorm ev 0 x = ‖x‖ := by
  have h : (∑' i, (ev i) ^ (0 : ℝ) * (b.repr x i) ^ 2) = ‖x‖ ^ 2 := by
    rw [← b.tsum_norm_inner_sq x]
    exact tsum_congr fun i ↦ by
      rw [Real.rpow_zero, one_mul, b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [spectralNorm_def, spectralNormSq_def, h, Real.sqrt_sq (norm_nonneg x)]

/-- The $H^\beta$-norm of a basis vector $b_i$ equals $\lambda_i^{\beta/2}$ whenever
$\lambda_i > 0$. -/
@[simp] theorem spectralNorm_basis (ev : ι → ℝ) (β : ℝ) {i : ι} (hi : 0 < ev i) :
    b.spectralNorm ev β (b i) = (ev i) ^ (β / 2) := by
  classical
  rw [spectralNorm_def, spectralNormSq_def, tsum_eq_single i
    (fun j hj ↦ by simp [b.repr_self, lp.single_apply, hj])]
  simp only [b.repr_self, lp.single_apply_self, one_pow, mul_one, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hi.le]; congr 1; ring

private lemma rpow_le_scale_term {ev : ι → ℝ} {c : ℝ} (hc : 0 < c) (hge : ∀ i, c ≤ ev i)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (x : H) (i : ι) :
    (ev i) ^ β₁ * (b.repr x i) ^ 2 ≤ c ^ (β₁ - β₂) * ((ev i) ^ β₂ * (b.repr x i) ^ 2) := by
  have hpos : 0 < ev i := hc.trans_le (hge i)
  rw [show (ev i) ^ β₁ = (ev i) ^ (β₁ - β₂) * (ev i) ^ β₂ by
    rw [← Real.rpow_add hpos, sub_add_cancel], mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc (hge i) (sub_nonpos.mpr hβ))
    (mul_nonneg (Real.rpow_nonneg hpos.le β₂) (sq_nonneg _))

/-- Scale inclusion: if $0 < c \le \lambda_i$ for all $i$ and $\beta_1 \le \beta_2$, then
$H^{\beta_2} \subseteq H^{\beta_1}$. -/
theorem inSpectralSpace_of_le {ev : ι → ℝ} {c : ℝ} (hc : 0 < c) (hge : ∀ i, c ≤ ev i)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {x : H} (hx : b.InSpectralSpace ev β₂ x) :
    b.InSpectralSpace ev β₁ x :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hc.le.trans (hge i)) β₁) (sq_nonneg _))
    (b.rpow_le_scale_term hc hge hβ x) (hx.mul_left (c ^ (β₁ - β₂)))

/-- Scale norm comparison: if $0 < c \le \lambda_i$ for all $i$ and $\beta_1 \le \beta_2$, then
$\|x\|_{H^{\beta_1}} \le c^{(\beta_1 - \beta_2)/2} \|x\|_{H^{\beta_2}}$ for $x \in H^{\beta_2}$. -/
theorem spectralNorm_le_of_le {ev : ι → ℝ} {c : ℝ} (hc : 0 < c) (hge : ∀ i, c ≤ ev i)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {x : H} (hx : b.InSpectralSpace ev β₂ x) :
    b.spectralNorm ev β₁ x ≤ c ^ ((β₁ - β₂) / 2) * b.spectralNorm ev β₂ x := by
  have hev : ∀ i, 0 ≤ ev i := fun i ↦ hc.le.trans (hge i)
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.rpow_nonneg hc.le _) (b.spectralNorm_nonneg ev β₂ x)) ?_
  rw [b.spectralNorm_sq hev, mul_pow, b.spectralNorm_sq hev, rpow_sq_eq hc.le,
    mul_div_cancel₀ _ two_ne_zero, spectralNormSq_def, spectralNormSq_def, ← tsum_mul_left]
  exact (b.inSpectralSpace_of_le hc hge hβ hx).tsum_le_tsum
    (b.rpow_le_scale_term hc hge hβ x) (hx.mul_left _)

private lemma spectralMultiplier_scale_term_le {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ)
    {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C) {C : ℝ} (hbound : ∀ i, |f i| ≤ C) (x : H) (i : ι) :
    (ev i) ^ β * (b.repr (b.spectralMultiplier f hf x) i) ^ 2 ≤
      C ^ 2 * ((ev i) ^ β * (b.repr x i) ^ 2) := by
  rw [repr_spectralMultiplier, mul_pow, ← mul_assoc, mul_comm ((ev i) ^ β), mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq_abs (f i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2)
    (mul_nonneg (Real.rpow_nonneg (hev i) β) (sq_nonneg _))

/-- Bounded spectral multipliers preserve every spectral space $H^\beta$. -/
theorem inSpectralSpace_spectralMultiplier {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ)
    {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C) {x : H} (hx : b.InSpectralSpace ev β x) :
    b.InSpectralSpace ev β (b.spectralMultiplier f hf x) :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i) β) (sq_nonneg _))
    (b.spectralMultiplier_scale_term_le hev β hf hf.choose_spec x) (hx.mul_left (hf.choose ^ 2))

/-- Bounded spectral multipliers are bounded on every spectral space $H^\beta$ with the same
supremum bound. -/
theorem spectralNorm_spectralMultiplier_le {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β : ℝ)
    {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, |f i| ≤ C)
    {x : H} (hx : b.InSpectralSpace ev β x) :
    b.spectralNorm ev β (b.spectralMultiplier f hf x) ≤ C * b.spectralNorm ev β x := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (b.spectralNorm_nonneg ev β x)) ?_
  rw [b.spectralNorm_sq hev, mul_pow, b.spectralNorm_sq hev,
    spectralNormSq_def, spectralNormSq_def, ← tsum_mul_left]
  exact (b.inSpectralSpace_spectralMultiplier hev β hf hx).tsum_le_tsum
    (b.spectralMultiplier_scale_term_le hev β hf hbound x) (hx.mul_left _)

omit b in
/-- Nonpositive real powers of eigenvalues bounded below by $c > 0$ are uniformly bounded by
$c^\alpha$. -/
theorem bounded_rpow_of_le_zero {ev : ι → ℝ} {c : ℝ} (hc : 0 < c) (hge : ∀ i, c ≤ ev i)
    {α : ℝ} (hα : α ≤ 0) : ∃ C, ∀ i, |(ev i) ^ α| ≤ C :=
  ⟨c ^ α, fun i ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (hc.le.trans (hge i)) α)]
    exact Real.rpow_le_rpow_of_nonpos hc (hge i) hα⟩

/-- Bounded spectral fractional power $\Lambda^\alpha$ associated with a uniformly bounded
power symbol `i ↦ (ev i) ^ α`. -/
noncomputable def spectralPow (ev : ι → ℝ) (α : ℝ) (hbd : ∃ C, ∀ i, |(ev i) ^ α| ≤ C) :
    H →L[ℝ] H := b.spectralMultiplier (fun i ↦ (ev i) ^ α) hbd
theorem spectralPow_def (ev : ι → ℝ) (α : ℝ) (hbd : ∃ C, ∀ i, |(ev i) ^ α| ≤ C) :
    b.spectralPow ev α hbd = b.spectralMultiplier (fun i ↦ (ev i) ^ α) hbd := by rfl
@[simp] theorem repr_spectralPow (ev : ι → ℝ) (α : ℝ) (hbd : ∃ C, ∀ i, |(ev i) ^ α| ≤ C) (x : H)
    (i : ι) : b.repr (b.spectralPow ev α hbd x) i = (ev i) ^ α * b.repr x i :=
  b.repr_spectralMultiplier _ hbd x i

/-- Exact scale shift identity: $\|\Lambda^\alpha x\|_{H^\beta} = \|x\|_{H^{\beta + 2\alpha}}$
for strictly positive spectral weights. -/
theorem spectralNorm_spectralPow_eq {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (α β : ℝ)
    (hbd : ∃ C, ∀ i, |(ev i) ^ α| ≤ C) (x : H) :
    b.spectralNorm ev β (b.spectralPow ev α hbd x) = b.spectralNorm ev (β + 2 * α) x := by
  rw [spectralNorm_def, spectralNorm_def, spectralNormSq_def, spectralNormSq_def]
  congr 1; exact tsum_congr fun i ↦ by
    rw [repr_spectralPow, mul_pow, rpow_sq_eq (hev i).le, ← mul_assoc, ← Real.rpow_add (hev i)]
/-- Exact negative-power scale shift:
$\|\Lambda^{-\alpha} x\|_{H^\beta} = \|x\|_{H^{\beta - 2\alpha}}$. -/
theorem spectralNorm_spectralPow_neg_eq {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (α β : ℝ)
    (hbd : ∃ C, ∀ i, |(ev i) ^ (-α)| ≤ C) (x : H) :
    b.spectralNorm ev β (b.spectralPow ev (-α) hbd x) = b.spectralNorm ev (β - 2 * α) x := by
  rw [b.spectralNorm_spectralPow_eq hev (-α) β hbd x]; ring_nf

/-- Unbounded spectral power application $\Lambda^\alpha x \in H$ for $x \in H^{2\alpha}$ with
nonnegative spectral weights. -/
noncomputable def spectralPowApply {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (α : ℝ) (x : H)
    (hx : b.InSpectralSpace ev (2 * α) x) : H :=
  b.repr.symm ⟨fun i ↦ (ev i) ^ α * b.repr x i, by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
    simpa only [inSpectralSpace_iff, fun i ↦ rpow_sq_eq (hev i) α] using hx⟩
@[simp] theorem repr_spectralPowApply {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (α : ℝ) (x : H)
    (hx : b.InSpectralSpace ev (2 * α) x) (i : ι) :
    b.repr (b.spectralPowApply hev α x hx) i = (ev i) ^ α * b.repr x i := by simp [spectralPowApply]
theorem norm_spectralPowApply {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (α : ℝ) (x : H)
    (hx : b.InSpectralSpace ev (2 * α) x) :
    ‖b.spectralPowApply hev α x hx‖ = b.spectralNorm ev (2 * α) x := by
  have hsq : ‖b.spectralPowApply hev α x hx‖ ^ 2 = b.spectralNormSq ev (2 * α) x := by
    rw [spectralNormSq_def, ← b.tsum_norm_inner_sq]
    exact tsum_congr fun i ↦ by
      rw [← b.repr_apply_apply, repr_spectralPowApply, Real.norm_eq_abs, sq_abs, mul_pow,
        rpow_sq_eq (hev i)]
  rw [spectralNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma interp_rpow_term {r c β₀ β₁ θ : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    r ^ ((1 - θ) * β₀ + θ * β₁) * c = (r ^ β₀ * c) ^ (1 - θ) * (r ^ β₁ * c) ^ θ := by
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le β₀) hc, Real.mul_rpow (Real.rpow_nonneg hr.le β₁) hc,
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, mul_mul_mul_comm, ← Real.rpow_add hr,
    ← Real.rpow_add' hc (by linarith : (1 - θ) + θ ≠ 0), sub_add_cancel, Real.rpow_one,
    mul_comm β₀ (1 - θ), mul_comm β₁ θ]

/-- Scale interpolation membership:
$H^{\beta_0} \cap H^{\beta_1} \subseteq H^{(1-\theta)\beta_0 + \theta\beta_1}$. -/
theorem inSpectralSpace_interp {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) {β₀ β₁ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {x : H}
    (hx0 : b.InSpectralSpace ev β₀ x) (hx1 : b.InSpectralSpace ev β₁ x) :
    b.InSpectralSpace ev ((1 - θ) * β₀ + θ * β₁) x :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i).le _) (sq_nonneg _))
    (fun i ↦ by
      rw [interp_rpow_term (hev i) (sq_nonneg _)]
      exact Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hθ1) hθ0
        (mul_nonneg (Real.rpow_nonneg (hev i).le β₀) (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (hev i).le β₁) (sq_nonneg _)) (sub_add_cancel 1 θ))
    ((hx0.mul_left (1 - θ)).add (hx1.mul_left θ))

/-- Moment (log-convexity / Hölder) interpolation inequality on Hilbert spectral scales:
$\|x\|_{H^{(1-\theta)\beta_0 + \theta\beta_1}} \le
  \|x\|_{H^{\beta_0}}^{1-\theta} \|x\|_{H^{\beta_1}}^\theta$. -/
theorem spectralNorm_interp_le {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) {β₀ β₁ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {x : H}
    (hx0 : b.InSpectralSpace ev β₀ x) (hx1 : b.InSpectralSpace ev β₁ x) :
    b.spectralNorm ev ((1 - θ) * β₀ + θ * β₁) x ≤
      (b.spectralNorm ev β₀ x) ^ (1 - θ) * (b.spectralNorm ev β₁ x) ^ θ := by
  have hnn : ∀ i, 0 ≤ ev i := fun i ↦ (hev i).le
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'; · simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'; · simp
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ1'
  have hpq : (1 - θ)⁻¹.HolderConjugate θ⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ h1).mpr (by linarith), by simp⟩
  let u₀ : ι → ℝ := fun i ↦ (ev i) ^ β₀ * (b.repr x i) ^ 2
  let u₁ : ι → ℝ := fun i ↦ (ev i) ^ β₁ * (b.repr x i) ^ 2
  have hu₀ : ∀ i, 0 ≤ u₀ i := fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i).le _) (sq_nonneg _)
  have hu₁ : ∀ i, 0 ≤ u₁ i := fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i).le _) (sq_nonneg _)
  have hp0 (i : ι) : (u₀ i ^ (1 - θ)) ^ (1 - θ)⁻¹ = u₀ i := by
    rw [← Real.rpow_mul (hu₀ i), mul_inv_cancel₀ h1.ne', Real.rpow_one]
  have hp1 (i : ι) : (u₁ i ^ θ) ^ θ⁻¹ = u₁ i := by
    rw [← Real.rpow_mul (hu₁ i), mul_inv_cancel₀ hθ0'.ne', Real.rpow_one]
  have hhold := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (f := fun i ↦ u₀ i ^ (1 - θ))
    (g := fun i ↦ u₁ i ^ θ) hpq (fun i ↦ Real.rpow_nonneg (hu₀ i) _)
    (fun i ↦ Real.rpow_nonneg (hu₁ i) _) (by simpa [hp0] using hx0) (by simpa [hp1] using hx1)
  simp only [hp0, hp1, one_div, inv_inv] at hhold
  have hle : b.spectralNormSq ev ((1 - θ) * β₀ + θ * β₁) x ≤
      (b.spectralNormSq ev β₀ x) ^ (1 - θ) * (b.spectralNormSq ev β₁ x) ^ θ := by
    rw [spectralNormSq_def, spectralNormSq_def, spectralNormSq_def,
      show (fun i ↦ (ev i) ^ ((1 - θ) * β₀ + θ * β₁) * (b.repr x i) ^ 2) =
        fun i ↦ u₀ i ^ (1 - θ) * u₁ i ^ θ from
        funext fun i ↦ interp_rpow_term (hev i) (sq_nonneg _)]
    exact hhold
  have hS₀ := b.spectralNormSq_nonneg hnn β₀ x; have hS₁ := b.spectralNormSq_nonneg hnn β₁ x
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hS₀, ← Real.rpow_mul hS₁, mul_comm (1 / 2 : ℝ),
    mul_comm (1 / 2 : ℝ), Real.rpow_mul hS₀, Real.rpow_mul hS₁,
    ← Real.mul_rpow (Real.rpow_nonneg hS₀ _) (Real.rpow_nonneg hS₁ _)]
  exact Real.rpow_le_rpow (b.spectralNormSq_nonneg hnn _ x) hle (by norm_num)

end SpectralScale

/-! ### Spectral Cosine and Sine Wave Propagators -/

section WavePropagators

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

private lemma abs_sinc_le_one (y : ℝ) : |Real.sinc y| ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [Real.sinc_of_ne_zero hy, abs_div, div_le_one (abs_pos.mpr hy)]; exact Real.abs_sin_le_abs

private lemma abs_mul_sinc_le (t ω : ℝ) : |t * Real.sinc (t * ω)| ≤ |t| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (abs_sinc_le_one _)

/-- Spectral cosine propagator $\cos(t \Lambda^{1/2})$. -/
noncomputable def spectralCos (ev : ι → ℝ) (t : ℝ) : H →L[ℝ] H :=
  b.spectralMultiplier (fun i ↦ Real.cos (t * Real.sqrt (ev i))) ⟨1, fun _ ↦ Real.abs_cos_le_one _⟩
/-- Normalized spectral sine propagator $\sin(t \Lambda^{1/2}) = \Lambda^{1/2} S(t)$. -/
noncomputable def spectralSinNorm (ev : ι → ℝ) (t : ℝ) : H →L[ℝ] H :=
  b.spectralMultiplier (fun i ↦ Real.sin (t * Real.sqrt (ev i))) ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩
/-- Spectral sine propagator $\Lambda^{-1/2} \sin(t \Lambda^{1/2})$, realized uniformly via
$i \mapsto t\,\mathrm{sinc}(t \sqrt{\lambda_i})$. -/
noncomputable def spectralSin (ev : ι → ℝ) (t : ℝ) : H →L[ℝ] H :=
  b.spectralMultiplier (fun i ↦ t * Real.sinc (t * Real.sqrt (ev i)))
    ⟨|t|, fun _ ↦ abs_mul_sinc_le t _⟩

theorem spectralCos_def (ev : ι → ℝ) (t : ℝ) :
    b.spectralCos ev t = b.spectralMultiplier (fun i ↦ Real.cos (t * Real.sqrt (ev i)))
      ⟨1, fun _ ↦ Real.abs_cos_le_one _⟩ := by rfl
theorem spectralSinNorm_def (ev : ι → ℝ) (t : ℝ) :
    b.spectralSinNorm ev t = b.spectralMultiplier (fun i ↦ Real.sin (t * Real.sqrt (ev i)))
      ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩ := by rfl
theorem spectralSin_def (ev : ι → ℝ) (t : ℝ) :
    b.spectralSin ev t = b.spectralMultiplier (fun i ↦ t * Real.sinc (t * Real.sqrt (ev i)))
      ⟨|t|, fun i ↦ by
        rw [abs_mul]; refine mul_le_of_le_one_right (abs_nonneg t) ?_
        by_cases h : t * Real.sqrt (ev i) = 0
        · simp [h]
        · rw [Real.sinc_of_ne_zero h, abs_div, div_le_one (abs_pos.mpr h)]
          exact Real.abs_sin_le_abs⟩ := by rfl

@[simp] theorem repr_spectralCos (ev : ι → ℝ) (t : ℝ) (x : H) (i : ι) :
    b.repr (b.spectralCos ev t x) i = Real.cos (t * Real.sqrt (ev i)) * b.repr x i :=
  b.repr_spectralMultiplier _ _ x i
@[simp] theorem repr_spectralSinNorm (ev : ι → ℝ) (t : ℝ) (x : H) (i : ι) :
    b.repr (b.spectralSinNorm ev t x) i = Real.sin (t * Real.sqrt (ev i)) * b.repr x i :=
  b.repr_spectralMultiplier _ _ x i
@[simp] theorem repr_spectralSin (ev : ι → ℝ) (t : ℝ) (x : H) (i : ι) :
    b.repr (b.spectralSin ev t x) i = t * Real.sinc (t * Real.sqrt (ev i)) * b.repr x i :=
  b.repr_spectralMultiplier _ _ x i

@[simp] theorem spectralCos_zero (ev : ι → ℝ) :
    b.spectralCos ev 0 = ContinuousLinearMap.id ℝ H := by ext x; apply b.repr.injective; ext i; simp
@[simp] theorem spectralSinNorm_zero (ev : ι → ℝ) :
    b.spectralSinNorm ev 0 = 0 := by ext x; apply b.repr.injective; ext i; simp
@[simp] theorem spectralSin_zero (ev : ι → ℝ) :
    b.spectralSin ev 0 = 0 := by ext x; apply b.repr.injective; ext i; simp
@[simp] theorem spectralCos_neg (ev : ι → ℝ) (t : ℝ) : b.spectralCos ev (-t) =
    b.spectralCos ev t := by ext x; apply b.repr.injective; ext i; simp [neg_mul, Real.cos_neg]
@[simp] theorem spectralSinNorm_neg (ev : ι → ℝ) (t : ℝ) : b.spectralSinNorm ev (-t) =
    -(b.spectralSinNorm ev t) := by
  ext x; apply b.repr.injective; ext i; simp [neg_mul, Real.sin_neg]
@[simp] theorem spectralSin_neg (ev : ι → ℝ) (t : ℝ) : b.spectralSin ev (-t) =
    -(b.spectralSin ev t) := by
  ext x; apply b.repr.injective; ext i; simp [neg_mul, Real.sinc_neg]

/-- Addition law for the spectral cosine propagator. -/
theorem spectralCos_add (ev : ι → ℝ) (s t : ℝ) :
    b.spectralCos ev (s + t) = (b.spectralCos ev s).comp (b.spectralCos ev t) -
      (b.spectralSinNorm ev s).comp (b.spectralSinNorm ev t) := by
  ext x; apply b.repr.injective; ext i
  simp only [repr_spectralCos, sub_apply, ContinuousLinearMap.comp_apply,
    map_sub, repr_spectralSinNorm, add_mul, Real.cos_add]; ring

/-- Addition law for the normalized spectral sine propagator. -/
theorem spectralSinNorm_add (ev : ι → ℝ) (s t : ℝ) :
    b.spectralSinNorm ev (s + t) = (b.spectralSinNorm ev s).comp (b.spectralCos ev t) +
      (b.spectralCos ev s).comp (b.spectralSinNorm ev t) := by
  ext x; apply b.repr.injective; ext i
  simp only [repr_spectralSinNorm, add_apply, ContinuousLinearMap.comp_apply,
    map_add, repr_spectralCos, add_mul, Real.sin_add]; ring

/-- Addition law for the spectral sine propagator, valid uniformly including zero eigenvalues. -/
theorem spectralSin_add (ev : ι → ℝ) (s t : ℝ) :
    b.spectralSin ev (s + t) = (b.spectralSin ev s).comp (b.spectralCos ev t) +
      (b.spectralCos ev s).comp (b.spectralSin ev t) := by
  ext x; apply b.repr.injective; ext i
  simp only [repr_spectralSin, add_apply, ContinuousLinearMap.comp_apply,
    map_add, repr_spectralCos]
  set ω := Real.sqrt (ev i)
  have hsym : (s + t) * Real.sinc ((s + t) * ω) =
      s * Real.sinc (s * ω) * Real.cos (t * ω) + Real.cos (s * ω) * (t * Real.sinc (t * ω)) := by
    by_cases hω : ω = 0
    · simp [hω]
    · have h1 (u : ℝ) : u * Real.sinc (u * ω) = Real.sin (u * ω) / ω := by
        simpa [mul_comm] using Real.mul_sinc_mul_of_ne_zero hω u
      rw [h1, h1, h1, add_mul, Real.sin_add]; ring
  rw [hsym]; ring

/-- Pointwise wave energy identity:
$\|\cos(t\Lambda^{1/2}) x\|^2 + \|\sin(t\Lambda^{1/2}) x\|^2 = \|x\|^2$. -/
theorem norm_spectralCos_sq_add_norm_spectralSinNorm_sq (ev : ι → ℝ) (t : ℝ) (x : H) :
    ‖b.spectralCos ev t x‖ ^ 2 + ‖b.spectralSinNorm ev t x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [spectralCos_def, spectralSinNorm_def, b.norm_sq_spectralMultiplier,
    b.norm_sq_spectralMultiplier]
  have hle (f : ι → ℝ) (hf : ∀ i, (f i) ^ 2 ≤ 1) : Summable fun i ↦ (f i) ^ 2 * (b.repr x i) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun i ↦ by simpa using mul_le_of_le_one_left (sq_nonneg _) (hf i))
      (b.inSpectralSpace_zero_exp ev x)
  rw [← (hle _ fun _ ↦ Real.cos_sq_le_one _).tsum_add (hle _ fun _ ↦ Real.sin_sq_le_one _),
    ← b.tsum_norm_inner_sq x]
  exact tsum_congr fun i ↦ by
    rw [← add_mul, Real.cos_sq_add_sin_sq, one_mul, b.repr_apply_apply, Real.norm_eq_abs, sq_abs]

theorem norm_spectralCos_le (ev : ι → ℝ) (t : ℝ) : ‖b.spectralCos ev t‖ ≤ 1 :=
  b.norm_spectralMultiplier_le _ _ zero_le_one fun _ ↦ Real.abs_cos_le_one _
theorem norm_spectralSinNorm_le (ev : ι → ℝ) (t : ℝ) : ‖b.spectralSinNorm ev t‖ ≤ 1 :=
  b.norm_spectralMultiplier_le _ _ zero_le_one fun _ ↦ Real.abs_sin_le_one _
theorem norm_spectralSin_le (ev : ι → ℝ) (t : ℝ) : ‖b.spectralSin ev t‖ ≤ |t| :=
  b.norm_spectralMultiplier_le _ _ (abs_nonneg t) fun _ ↦ abs_mul_sinc_le t _

/-- Uniform-in-time operator norm bound for the spectral sine propagator under a spectral gap
$0 < c \le \lambda_i$. -/
theorem norm_spectralSin_le_inv_sqrt {ev : ι → ℝ} {c : ℝ} (hc : 0 < c) (hge : ∀ i, c ≤ ev i)
    (t : ℝ) : ‖b.spectralSin ev t‖ ≤ 1 / Real.sqrt c := by
  refine b.norm_spectralMultiplier_le _ _ (by positivity) fun i ↦ ?_
  have hω : 0 < Real.sqrt (ev i) := Real.sqrt_pos.mpr (hc.trans_le (hge i))
  rw [show t * Real.sinc (t * Real.sqrt (ev i)) =
    Real.sin (t * Real.sqrt (ev i)) / Real.sqrt (ev i) by
    simpa [mul_comm] using Real.mul_sinc_mul_of_ne_zero hω.ne' t, abs_div, abs_of_pos hω]
  exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (Real.sqrt_pos.mpr hc)
    (Real.sqrt_le_sqrt (hge i))

private lemma abs_slope_le_of_hasDerivAt {φ φ' : ℝ → ℝ} {M : ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hM : ∀ u, |φ' u| ≤ M) {s t : ℝ} (hs : s ≠ t) :
    |(s - t)⁻¹ * (φ s - φ t)| ≤ M := by
  have hlt (a b : ℝ) (hab : a < b) : |(b - a)⁻¹ * (φ b - φ a)| ≤ M := by
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope φ φ' hab
      (fun u _ ↦ (hφ u).continuousAt.continuousWithinAt) (fun u _ ↦ hφ u)
    rw [inv_mul_eq_div, ← hc]; exact hM c
  rcases lt_or_gt_of_ne hs with h | h
  · rw [inv_mul_eq_div, ← neg_div_neg_eq, neg_sub, neg_sub, ← inv_mul_eq_div]; exact hlt s t h
  · exact hlt t s h

private lemma tendsto_tsum_zero_of_dominated {α : Type*} {l : Filter α}
    {a : α → ι → ℝ} {g : ι → ℝ} (hg : Summable g)
    (hnn : ∀ᶠ t in l, ∀ i, 0 ≤ a t i) (hdom : ∀ᶠ t in l, ∀ i, a t i ≤ g i)
    (hpt : ∀ i, Tendsto (fun t ↦ a t i) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑' i, a t i) l (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hg.hasSum (ε / 2) (half_pos hε)
  have hrem : ∑' i : {i : ι // i ∉ s}, g i < ε / 2 := by
    have := hg.sum_add_tsum_subtype_compl s; have hdist := hs s le_rfl
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  have hfin : Tendsto (fun t ↦ ∑ i ∈ s, a t i) l (𝓝 0) := by
    simpa using tendsto_finsetSum s fun i _ ↦ hpt i
  filter_upwards [hnn, hdom, hfin.eventually (gt_mem_nhds (half_pos hε))] with t ht0 htdom htfin
  have hsumm : Summable (a t) := Summable.of_nonneg_of_le ht0 htdom hg
  have htail : ∑' i : {i : ι // i ∉ s}, a t i ≤ ∑' i : {i : ι // i ∉ s}, g i :=
    (hsumm.subtype _).tsum_le_tsum (fun i ↦ htdom i.val) (hg.subtype _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg ht0),
    ← hsumm.sum_add_tsum_subtype_compl s]; linarith

private theorem continuousAt_spectralMultiplier_apply
    {f : ℝ → ι → ℝ} (hf : ∀ t, ∃ C, ∀ i, |f t i| ≤ C) (t₀ : ℝ) (x : H)
    (hcont : ∀ i, ContinuousAt (fun t ↦ f t i) t₀) {M : ℝ} (hloc : ∀ t i, |f t i - f t₀ i| ≤ M) :
    ContinuousAt (fun t ↦ b.spectralMultiplier (f t) (hf t) x) t₀ := by
  have hg : Summable fun i ↦ M ^ 2 * (b.repr x i) ^ 2 := by
    simpa only [inSpectralSpace_iff, Real.rpow_zero, one_mul] using
      (b.inSpectralSpace_zero_exp (fun _ ↦ 1) x).mul_left (M ^ 2)
  have hsq : Tendsto (fun t ↦ ∑' i, (f t i - f t₀ i) ^ 2 * (b.repr x i) ^ 2) (𝓝 t₀) (𝓝 0) :=
    tendsto_tsum_zero_of_dominated hg (Eventually.of_forall fun _ _ ↦ by positivity)
      (Eventually.of_forall fun t i ↦ mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hloc t i) 2) (sq_nonneg _))
      fun i ↦ by
        have hc : ContinuousAt (fun t ↦ (f t i - f t₀ i) ^ 2 * (b.repr x i) ^ 2) t₀ :=
          (((hcont i).sub continuousAt_const).pow 2).mul continuousAt_const
        simpa using hc.tendsto
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hlt⟩ :=
    Metric.eventually_nhds_iff.mp (hsq.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdiff : ‖b.spectralMultiplier (f t) (hf t) x - b.spectralMultiplier (f t₀) (hf t₀) x‖ ^ 2 =
      ∑' i, (f t i - f t₀ i) ^ 2 * (b.repr x i) ^ 2 := by
    rw [← sub_apply, b.spectralMultiplier_sub (hf t) (hf t₀) ⟨M, hloc t⟩,
      b.norm_sq_spectralMultiplier]
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le (hdiff ▸ hlt ht)

/-- Strong continuity of the spectral cosine propagator. -/
theorem continuous_spectralCos_apply (ev : ι → ℝ) (x : H) :
    Continuous (fun t ↦ b.spectralCos ev t x) :=
  continuous_iff_continuousAt.mpr fun t₀ ↦
    b.continuousAt_spectralMultiplier_apply (fun _ ↦ ⟨1, fun _ ↦ Real.abs_cos_le_one _⟩) t₀ x
      (fun _ ↦ (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt)
      (M := 2) fun t i ↦ (abs_sub _ _).trans <| by
        linarith [Real.abs_cos_le_one (t * Real.sqrt (ev i)),
          Real.abs_cos_le_one (t₀ * Real.sqrt (ev i))]

/-- Strong continuity of the normalized spectral sine propagator. -/
theorem continuous_spectralSinNorm_apply (ev : ι → ℝ) (x : H) :
    Continuous (fun t ↦ b.spectralSinNorm ev t x) :=
  continuous_iff_continuousAt.mpr fun t₀ ↦
    b.continuousAt_spectralMultiplier_apply (fun _ ↦ ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩) t₀ x
      (fun _ ↦ (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt)
      (M := 2) fun t i ↦ (abs_sub _ _).trans <| by
        linarith [Real.abs_sin_le_one (t * Real.sqrt (ev i)),
          Real.abs_sin_le_one (t₀ * Real.sqrt (ev i))]

private theorem hasDerivAt_spectralMultiplier_apply
    {f : ℝ → ι → ℝ} (hf : ∀ t, ∃ C, ∀ i, |f t i| ≤ C) {t₀ : ℝ} {x y : H}
    {g : ι → ℝ} (hg : Summable g)
    (hderiv : ∀ i, HasDerivAt (fun t ↦ f t i * b.repr x i) (b.repr y i) t₀)
    (hdom : ∀ t, t ≠ t₀ → ∀ i,
      ((t - t₀)⁻¹ * (f t i - f t₀ i) * b.repr x i - b.repr y i) ^ 2 ≤ g i) :
    HasDerivAt (fun t ↦ b.spectralMultiplier (f t) (hf t) x) y t₀ := by
  have hsq : Tendsto
      (fun h : ℝ ↦ ∑' i, (h⁻¹ * (f (t₀ + h) i - f t₀ i) * b.repr x i - b.repr y i) ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_tsum_zero_of_dominated hg (Eventually.of_forall fun _ _ ↦ sq_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh i ↦ by
        simpa [add_sub_cancel_left] using hdom (t₀ + h) (by simpa [add_eq_left] using hh) i)
      fun i ↦ by
        have hi := (hasDerivAt_iff_tendsto_slope_zero.mp (hderiv i)).sub_const (b.repr y i)
        rw [sub_self] at hi
        simpa using (hi.congr' (Eventually.of_forall fun h ↦ by
          simp only [smul_eq_mul]; ring)).pow 2
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hsq.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with h hh
  have hnorm_sq : ‖h⁻¹ • (b.spectralMultiplier (f (t₀ + h)) (hf (t₀ + h)) x -
      b.spectralMultiplier (f t₀) (hf t₀) x) - y‖ ^ 2 =
      ∑' i, (h⁻¹ * (f (t₀ + h) i - f t₀ i) * b.repr x i - b.repr y i) ^ 2 := by
    rw [← b.tsum_norm_inner_sq]
    exact tsum_congr fun i ↦ by
      rw [← b.repr_apply_apply, map_sub, map_smul, map_sub, FunLike.coe_sub, FunLike.coe_smul,
        FunLike.coe_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        repr_spectralMultiplier, repr_spectralMultiplier, Real.norm_eq_abs, sq_abs]; ring_nf
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq ▸ hh)

/-- Strong time derivative of the spectral sine propagator:
$\frac{d}{dt} S(t) x = \cos(t \Lambda^{1/2}) x$ for every $x \in H$. -/
theorem hasDerivAt_spectralSin_apply (ev : ι → ℝ) (t : ℝ) (x : H) :
    HasDerivAt (fun s ↦ b.spectralSin ev s x) (b.spectralCos ev t x) t := by
  have hg : Summable fun i ↦ 4 * (b.repr x i) ^ 2 := by
    simpa only [inSpectralSpace_iff, Real.rpow_zero, one_mul] using
      (b.inSpectralSpace_zero_exp ev x).mul_left 4
  refine b.hasDerivAt_spectralMultiplier_apply
    (fun s ↦ ⟨|s|, fun _ ↦ abs_mul_sinc_le s _⟩) hg (fun i ↦ ?_) (fun s hs i ↦ ?_)
  · rw [repr_spectralCos]
    have hd : HasDerivAt (fun u ↦ u * Real.sinc (u * Real.sqrt (ev i)))
        (Real.cos (t * Real.sqrt (ev i))) t := by
      simpa [mul_comm] using Real.hasDerivAt_mul_sinc_mul (Real.sqrt (ev i)) t
    exact hd.mul_const _
  · set ω := Real.sqrt (ev i)
    have hmvt := abs_slope_le_of_hasDerivAt
      (fun u ↦ by simpa [mul_comm] using Real.hasDerivAt_mul_sinc_mul ω u)
      (fun u ↦ Real.abs_cos_le_one (u * ω)) hs
    rw [repr_spectralCos, ← sub_mul, mul_pow]
    set d := (s - t)⁻¹ * (s * Real.sinc (s * ω) - t * Real.sinc (t * ω)) - Real.cos (t * ω)
    have hdiff : |d| ≤ 2 := (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (t * ω)])
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; nlinarith [abs_nonneg d]) (sq_nonneg _)

/-- Strong continuity of the spectral sine propagator. -/
theorem continuous_spectralSin_apply (ev : ι → ℝ) (x : H) :
    Continuous (fun t ↦ b.spectralSin ev t x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (b.hasDerivAt_spectralSin_apply ev t x).continuousAt

/-- Strong time derivative of the spectral cosine propagator on $H^1$:
$\frac{d}{dt} \cos(t \Lambda^{1/2}) x = -\sin(t \Lambda^{1/2}) \Lambda^{1/2} x$. -/
theorem hasDerivAt_spectralCos_apply {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (t : ℝ) {x : H}
    (hx : b.InSpectralSpace ev 1 x) :
    HasDerivAt (fun s ↦ b.spectralCos ev s x)
      (-(b.spectralSinNorm ev t
        (b.spectralPowApply hev (1 / 2) x (by simpa [mul_one_div_cancel] using hx)))) t := by
  have hg : Summable fun i ↦ 4 * (ev i * (b.repr x i) ^ 2) := by
    rw [inSpectralSpace_iff] at hx; simpa only [Real.rpow_one] using hx.mul_left 4
  refine b.hasDerivAt_spectralMultiplier_apply
    (fun _ ↦ ⟨1, fun _ ↦ Real.abs_cos_le_one _⟩) hg (fun i ↦ ?_) (fun s hs i ↦ ?_)
  · simp only [map_neg, FunLike.coe_neg, Pi.neg_apply, repr_spectralSinNorm, repr_spectralPowApply,
      ← Real.sqrt_eq_rpow]
    have hd : HasDerivAt (fun u ↦ Real.cos (u * Real.sqrt (ev i)))
        (-(Real.sin (t * Real.sqrt (ev i)) * Real.sqrt (ev i))) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).mul_const (Real.sqrt (ev i))).cos
    convert hd.mul_const (b.repr x i) using 1; ring
  · set ω := Real.sqrt (ev i)
    simp only [map_neg, FunLike.coe_neg, Pi.neg_apply, repr_spectralSinNorm, repr_spectralPowApply,
      ← Real.sqrt_eq_rpow]
    have hmvt := abs_slope_le_of_hasDerivAt
      (fun u ↦ by simpa [mul_comm] using ((hasDerivAt_id u).mul_const ω).cos)
      (fun _ ↦ by
        rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)) hs
    rw [show (s - t)⁻¹ * (Real.cos (s * ω) - Real.cos (t * ω)) * b.repr x i -
        -(Real.sin (t * ω) * (ω * b.repr x i)) =
        ((s - t)⁻¹ * (Real.cos (s * ω) - Real.cos (t * ω)) + Real.sin (t * ω) * ω) *
          b.repr x i by ring, mul_pow]
    set d := (s - t)⁻¹ * (Real.cos (s * ω) - Real.cos (t * ω)) + Real.sin (t * ω) * ω
    have hsin : |Real.sin (t * ω) * ω| ≤ ω := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
    have hdiff : |d| ≤ 2 * ω := (abs_add_le _ _).trans (by linarith)
    have hsq : d ^ 2 ≤ 4 * ev i := by
      rw [← sq_abs, ← Real.sq_sqrt (hev i)]; nlinarith [abs_nonneg d, Real.sqrt_nonneg (ev i)]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (b.repr x i))]

/-- The spectral cosine propagator is nonexpansive in every $H^\beta$ norm. -/
theorem spectralNorm_spectralCos_le {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) (β t : ℝ) {x : H}
    (hx : b.InSpectralSpace ev β x) :
    b.spectralNorm ev β (b.spectralCos ev t x) ≤ b.spectralNorm ev β x := by
  rw [spectralCos_def]; simpa using b.spectralNorm_spectralMultiplier_le hev β
    (f := fun i ↦ Real.cos (t * Real.sqrt (ev i))) ⟨1, fun _ ↦ Real.abs_cos_le_one _⟩
    zero_le_one (fun _ ↦ Real.abs_cos_le_one _) hx

private lemma spectralSin_term_le {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (β t : ℝ) (x : H) (i : ι) :
    (ev i) ^ (β + 1) * (b.repr (b.spectralSin ev t x) i) ^ 2 ≤ (ev i) ^ β * (b.repr x i) ^ 2 := by
  rw [repr_spectralSin, mul_pow, show t * Real.sinc (t * Real.sqrt (ev i)) =
    Real.sin (t * Real.sqrt (ev i)) / Real.sqrt (ev i) by
    simpa [mul_comm] using Real.mul_sinc_mul_of_ne_zero (Real.sqrt_pos.mpr (hev i)).ne' t,
    div_pow, Real.sq_sqrt (hev i).le, Real.rpow_add (hev i), Real.rpow_one,
    show (ev i) ^ β * ev i * (Real.sin (t * Real.sqrt (ev i)) ^ 2 / ev i * (b.repr x i) ^ 2) =
      Real.sin (t * Real.sqrt (ev i)) ^ 2 * ((ev i) ^ β * (b.repr x i) ^ 2) by
      field_simp [(hev i).ne']]
  exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (hev i).le β) (sq_nonneg _))
    (Real.sin_sq_le_one _)

/-- The spectral sine propagator gains one order of spectral regularity:
$S(t) : H^\beta \to H^{\beta + 1}$. -/
theorem inSpectralSpace_spectralSin {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (β t : ℝ) {x : H}
    (hx : b.InSpectralSpace ev β x) : b.InSpectralSpace ev (β + 1) (b.spectralSin ev t x) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev i).le _) (sq_nonneg _))
    (b.spectralSin_term_le hev β t x) hx
/-- Regularizing spectral norm bound for the sine propagator:
$\|S(t) x\|_{H^{\beta + 1}} \le \|x\|_{H^\beta}$ for strictly positive spectral weights. -/
theorem spectralNorm_spectralSin_le {ev : ι → ℝ} (hev : ∀ i, 0 < ev i) (β t : ℝ) {x : H}
    (hx : b.InSpectralSpace ev β x) :
    b.spectralNorm ev (β + 1) (b.spectralSin ev t x) ≤ b.spectralNorm ev β x := by
  have hnn : ∀ i, 0 ≤ ev i := fun i ↦ (hev i).le
  refine le_of_pow_le_pow_left₀ two_ne_zero (b.spectralNorm_nonneg ev β x) ?_
  rw [b.spectralNorm_sq hnn, b.spectralNorm_sq hnn, spectralNormSq_def, spectralNormSq_def]
  exact (b.inSpectralSpace_spectralSin hev β t hx).tsum_le_tsum (b.spectralSin_term_le hev β t x) hx

end WavePropagators

/-! ### Spectral-Scale Heinz–Kato Interpolation via Hadamard's Three-Lines Theorem -/

section SpectralHeinzKato

variable {ι₁ ι₂ H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma complex_cpow_mul_exp_re {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (r y φ t : ℝ) :
    ((a : ℂ) ^ ((r : ℂ) + (y : ℂ) * Complex.I) * (q : ℂ) ^ (-((r : ℂ) + (y : ℂ) * Complex.I)) *
      (t : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)).re =
      a ^ r * q ^ (-r) * t * (Real.cos (y * Real.log a - φ) * Real.cos (y * Real.log q) +
        Real.sin (y * Real.log a - φ) * Real.sin (y * Real.log q)) := by
  have h1 : (a : ℂ) ^ ((r : ℂ) + (y : ℂ) * Complex.I) =
      ((a ^ r : ℝ) : ℂ) * Complex.exp (((y * Real.log a : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), ← Complex.ofReal_cpow ha.le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), ← Complex.ofReal_log ha.le]
    congr 2; push_cast; ring
  have h2 : (q : ℂ) ^ (-((r : ℂ) + (y : ℂ) * Complex.I)) =
      ((q ^ (-r) : ℝ) : ℂ) * Complex.exp (-(((y * Real.log q : ℝ) : ℂ) * Complex.I)) := by
    rw [show -((r : ℂ) + (y : ℂ) * Complex.I) = -(r : ℂ) + -((y : ℂ) * Complex.I) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne'), ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow hq.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
      ← Complex.ofReal_log hq.le]; congr 2; push_cast; ring
  rw [h1, h2, show ((a ^ r : ℝ) : ℂ) * Complex.exp (((y * Real.log a : ℝ) : ℂ) * Complex.I) *
      (((q ^ (-r) : ℝ) : ℂ) * Complex.exp (-(((y * Real.log q : ℝ) : ℂ) * Complex.I))) * (t : ℂ) *
      Complex.exp (-(φ : ℂ) * Complex.I) = (((a ^ r * q ^ (-r) * t : ℝ) : ℂ)) *
        Complex.exp (((y * Real.log a - φ - y * Real.log q : ℝ) : ℂ) * Complex.I) by
      rw [show (((y * Real.log a - φ - y * Real.log q : ℝ) : ℂ) * Complex.I) =
        (((y * Real.log a : ℝ) : ℂ) * Complex.I + -(((y * Real.log q : ℝ) : ℂ) * Complex.I)) +
          -(φ : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_add]
      push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_sub]

private lemma repr_sum_finset_basis {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (s : Finset ι) (c : ι → ℝ) (i : ι) :
    b.repr (∑ j ∈ s, c j • b j) i = if i ∈ s then c i else 0 := by
  rw [b.repr_apply_apply, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]

private lemma norm_sum_finset_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (s : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • b i‖ ^ 2 = ∑ i ∈ s, (c i) ^ 2 := by
  classical
  rw [← b.tsum_norm_inner_sq]
  have hcoord (j : ι) : ‖⟪b j, ∑ i ∈ s, c i • b i⟫_ℝ‖ ^ 2 = if j ∈ s then (c j) ^ 2 else 0 := by
    rw [← b.repr_apply_apply, repr_sum_finset_basis]; split_ifs <;> simp [Real.norm_eq_abs]
  simp_rw [hcoord]; rw [tsum_eq_sum (s := s) (fun j hj ↦ by simp [hj])]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

private lemma cs_pair_bound {a₁ a₂ b₁ b₂ U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ha : a₁ ^ 2 + a₂ ^ 2 = U ^ 2) (hb : b₁ ^ 2 + b₂ ^ 2 = V ^ 2) : b₁ * a₁ + b₂ * a₂ ≤ U * V := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hU hV) ?_
  have hsq : (b₁ * a₁ + b₂ * a₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    nlinarith [sq_nonneg (b₁ * a₂ - b₂ * a₁)]
  rwa [ha, hb, ← mul_pow] at hsq

private lemma heinzKato_edge_bound (b₁ : HilbertBasis ι₁ ℝ H₁) (b₂ : HilbertBasis ι₂ ℝ H₂)
    {ev₁ : ι₁ → ℝ} {ev₂ : ι₂ → ℝ} (hev₁ : ∀ i, 0 < ev₁ i) (hev₂ : ∀ k, 0 < ev₂ k)
    (T : H₁ →L[ℝ] H₂) (r M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ u : H₁, b₁.InSpectralSpace ev₁ (2 * r) u →
      b₂.InSpectralSpace ev₂ (2 * r) (T u) ∧
        b₂.spectralNorm ev₂ (2 * r) (T u) ≤ M * b₁.spectralNorm ev₁ (2 * r) u)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (c : ι₁ → ℝ) (d : ι₂ → ℝ) (y : ℝ) :
    ‖∑ j ∈ s₁, ∑ k ∈ s₂, (ev₂ k : ℂ) ^ ((r : ℂ) + (y : ℂ) * Complex.I) *
        (ev₁ j : ℂ) ^ (-((r : ℂ) + (y : ℂ) * Complex.I)) *
        ((⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k : ℝ) : ℂ)‖ ≤
      M * Real.sqrt (∑ j ∈ s₁, (c j) ^ 2) * Real.sqrt (∑ k ∈ s₂, (d k) ^ 2) := by
  classical
  set w := ∑ j ∈ s₁, ∑ k ∈ s₂, (ev₂ k : ℂ) ^ ((r : ℂ) + (y : ℂ) * Complex.I) *
    (ev₁ j : ℂ) ^ (-((r : ℂ) + (y : ℂ) * Complex.I)) * ((⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k : ℝ) : ℂ)
  set φ := w.arg
  have hφ : ‖w‖ = (w * Complex.exp (-(φ : ℂ) * Complex.I)).re := by
    rw [show w * Complex.exp (-(φ : ℂ) * Complex.I) = (‖w‖ : ℂ) by
      rw [← Complex.norm_mul_exp_arg_mul_I w, mul_assoc, ← Complex.exp_add]; simp [φ],
      Complex.ofReal_re]
  set u₁ : H₁ := ∑ j ∈ s₁, ((ev₁ j) ^ (-r) * Real.cos (y * Real.log (ev₁ j)) * c j) • b₁ j
  set u₂ : H₁ := ∑ j ∈ s₁, ((ev₁ j) ^ (-r) * Real.sin (y * Real.log (ev₁ j)) * c j) • b₁ j
  set d₁ : ι₂ → ℝ := fun k ↦ Real.cos (y * Real.log (ev₂ k) - φ) * d k
  set d₂ : ι₂ → ℝ := fun k ↦ Real.sin (y * Real.log (ev₂ k) - φ) * d k
  have hre_eq : (w * Complex.exp (-(φ : ℂ) * Complex.I)).re =
      ∑ k ∈ s₂, d₁ k * ((ev₂ k) ^ r * b₂.repr (T u₁) k) +
        ∑ k ∈ s₂, d₂ k * ((ev₂ k) ^ r * b₂.repr (T u₂) k) := by
    simp only [w, Finset.sum_mul, Complex.re_sum]
    have hterm (j : ι₁) (k : ι₂) :
        ((ev₂ k : ℂ) ^ ((r : ℂ) + (y : ℂ) * Complex.I) *
          (ev₁ j : ℂ) ^ (-((r : ℂ) + (y : ℂ) * Complex.I)) *
          ((⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k : ℝ) : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)).re =
        d₁ k * ((ev₂ k) ^ r *
          (((ev₁ j) ^ (-r) * Real.cos (y * Real.log (ev₁ j)) * c j) * ⟪b₂ k, T (b₁ j)⟫_ℝ)) +
        d₂ k * ((ev₂ k) ^ r *
          (((ev₁ j) ^ (-r) * Real.sin (y * Real.log (ev₁ j)) * c j) * ⟪b₂ k, T (b₁ j)⟫_ℝ)) := by
      rw [complex_cpow_mul_exp_re (hev₂ k) (hev₁ j) r y φ]; simp only [d₁, d₂]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hTsum (a : ι₁ → ℝ) (k : ι₂) :
        b₂.repr (T (∑ j ∈ s₁, a j • b₁ j)) k = ∑ j ∈ s₁, a j * ⟪b₂ k, T (b₁ j)⟫_ℝ := by
      rw [b₂.repr_apply_apply]; simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [u₁, hTsum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [u₂, hTsum, Finset.mul_sum]
  have hfin_mem (a : ι₁ → ℝ) : b₁.InSpectralSpace ev₁ (2 * r) (∑ j ∈ s₁, a j • b₁ j) :=
    summable_of_ne_finset_zero (s := s₁) fun i hi ↦ by rw [repr_sum_finset_basis]; simp [hi]
  have hspec_u (a : ι₁ → ℝ) : b₁.spectralNormSq ev₁ (2 * r) (∑ j ∈ s₁, a j • b₁ j) =
      ∑ j ∈ s₁, (ev₁ j) ^ (2 * r) * (a j) ^ 2 := by
    rw [spectralNormSq_def, tsum_eq_sum (s := s₁) fun i hi ↦ by
      rw [repr_sum_finset_basis]; simp [hi]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [repr_sum_finset_basis]; simp [hj]
  have hpart (u : H₁) (g : ι₂ → ℝ) (hu : b₁.InSpectralSpace ev₁ (2 * r) u) :
      ∑ k ∈ s₂, g k * ((ev₂ k) ^ r * b₂.repr (T u) k) ≤
        Real.sqrt (∑ k ∈ s₂, (g k) ^ 2) * (M * b₁.spectralNorm ev₁ (2 * r) u) := by
    obtain ⟨hTu, hTu_le⟩ := hr u hu
    have htail : ∑ k ∈ s₂, ((ev₂ k) ^ r * b₂.repr (T u) k) ^ 2 ≤
        b₂.spectralNormSq ev₂ (2 * r) (T u) := by
      rw [spectralNormSq_def]; simp_rw [mul_pow, fun k ↦ rpow_sq_eq (hev₂ k).le r]
      exact hTu.sum_le_tsum s₂ fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hev₂ i).le _) (sq_nonneg _)
    exact (Real.sum_mul_le_sqrt_mul_sqrt s₂ g _).trans <|
      mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt htail).trans hTu_le) (Real.sqrt_nonneg _)
  set U := Real.sqrt (∑ j ∈ s₁, (c j) ^ 2); set V := Real.sqrt (∑ k ∈ s₂, (d k) ^ 2)
  have hU_sq :
      (b₁.spectralNorm ev₁ (2 * r) u₁) ^ 2 + (b₁.spectralNorm ev₁ (2 * r) u₂) ^ 2 = U ^ 2 := by
    rw [b₁.spectralNorm_sq (fun i ↦ (hev₁ i).le), b₁.spectralNorm_sq (fun i ↦ (hev₁ i).le),
      hspec_u, hspec_u, ← Finset.sum_add_distrib,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (ev₁ j) ^ (2 * r) * ((ev₁ j) ^ (-r)) ^ 2 = 1 := by
      rw [rpow_sq_eq (hev₁ j).le, ← Real.rpow_add (hev₁ j),
        show 2 * r + 2 * -r = 0 by ring, Real.rpow_zero]
    calc _ = ((ev₁ j) ^ (2 * r) * ((ev₁ j) ^ (-r)) ^ 2) *
          (Real.cos (y * Real.log (ev₁ j)) ^ 2 + Real.sin (y * Real.log (ev₁ j)) ^ 2) *
          (c j) ^ 2 := by ring
      _ = (c j) ^ 2 := by rw [hpow, Real.cos_sq_add_sin_sq, one_mul, one_mul]
  have hV_sq :
      Real.sqrt (∑ k ∈ s₂, (d₁ k) ^ 2) ^ 2 + Real.sqrt (∑ k ∈ s₂, (d₂ k) ^ 2) ^ 2 = V ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [d₁, d₂, mul_pow, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
  rw [hφ, hre_eq]
  have hpair := cs_pair_bound (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hU_sq hV_sq
  have hadd := add_le_add (hpart u₁ d₁ (hfin_mem _)) (hpart u₂ d₂ (hfin_mem _))
  nlinarith

private lemma norm_finset_heinzKato_aux (b₁ : HilbertBasis ι₁ ℝ H₁) (b₂ : HilbertBasis ι₂ ℝ H₂)
    {ev₁ : ι₁ → ℝ} {ev₂ : ι₂ → ℝ} (hev₁ : ∀ i, 0 < ev₁ i) (hev₂ : ∀ k, 0 < ev₂ k)
    (T : H₁ →L[ℝ] H₂) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ u : H₁, ‖T u‖ ≤ M₀ * ‖u‖)
    (h1 : ∀ u : H₁, b₁.InSpectralSpace ev₁ 2 u →
      b₂.InSpectralSpace ev₂ 2 (T u) ∧ b₂.spectralNorm ev₂ 2 (T u) ≤ M₁ * b₁.spectralNorm ev₁ 2 u)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (c : ι₁ → ℝ) (d : ι₂ → ℝ) :
    |∑ j ∈ s₁, ∑ k ∈ s₂, (ev₂ k) ^ θ * (ev₁ j) ^ (-θ) * ⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k| ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * Real.sqrt (∑ j ∈ s₁, (c j) ^ 2) *
        Real.sqrt (∑ k ∈ s₂, (d k) ^ 2) := by
  set F : ℂ → ℂ := fun z ↦ ∑ j ∈ s₁, ∑ k ∈ s₂,
    (ev₂ k : ℂ) ^ z * (ev₁ j : ℂ) ^ (-z) * ((⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k : ℝ) : ℂ)
  set U := Real.sqrt (∑ j ∈ s₁, (c j) ^ 2); set V := Real.sqrt (∑ k ∈ s₂, (d k) ^ 2)
  have hdiff : Differentiable ℂ F :=
    Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun k _ ↦
      ((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (hev₂ k).ne'))).mul
        (differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (hev₁ j).ne')))).mul
        (differentiable_const _)
  have hbdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ j ∈ s₁, ∑ k ∈ s₂,
      max 1 (ev₂ k) * max 1 (ev₁ j)⁻¹ * |⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (hev₂ k),
      Complex.norm_cpow_eq_rpow_re_of_pos (hev₁ j), Complex.neg_re]
    have ha : (ev₂ k) ^ z.re ≤ max 1 (ev₂ k) := (le_total 1 (ev₂ k)).elim
      (fun h ↦ (Real.rpow_le_rpow_of_exponent_le h hz.2).trans
        (by rw [Real.rpow_one]; exact le_max_right _ _))
      (fun h ↦ (Real.rpow_le_one (hev₂ k).le h hz.1).trans (le_max_left _ _))
    have hr : (ev₁ j) ^ (-z.re) ≤ max 1 (ev₁ j)⁻¹ := (le_total 1 (ev₁ j)).elim
      (fun h ↦ (Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hz.1)).trans
        (le_max_left _ _))
      (fun h ↦ (Real.rpow_le_rpow_of_exponent_ge (hev₁ j) h (neg_le_neg hz.2)).trans
        (by rw [Real.rpow_neg_one]; exact le_max_right _ _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha hr (Real.rpow_nonneg (hev₁ j).le _)
      (le_trans zero_le_one (le_max_left _ _))) (abs_nonneg _)
  have hedge (r M : ℝ) (hM : 0 ≤ M)
      (hr : ∀ u, b₁.InSpectralSpace ev₁ (2 * r) u → b₂.InSpectralSpace ev₂ (2 * r) (T u) ∧
        b₂.spectralNorm ev₂ (2 * r) (T u) ≤ M * b₁.spectralNorm ev₁ (2 * r) u)
      (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {r}) : ‖F z‖ ≤ M * U * V := by
    rw [(Complex.ext (by simpa using Set.mem_singleton_iff.mp hz) (by simp) :
      z = (r : ℂ) + (z.im : ℂ) * Complex.I)]
    exact heinzKato_edge_bound b₁ b₂ hev₁ hev₂ T r M hM hr s₁ s₂ c d z.im
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := F) (z := (θ : ℂ)) (a := M₀ * U * V) (b := M₁ * U * V) zero_lt_one
    (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1]) hdiff.diffContOnCl hbdd
    (hedge 0 M₀ hM₀ fun u _ ↦ ⟨by simpa using b₂.inSpectralSpace_zero_exp ev₂ (T u),
      by simpa [spectralNorm_zero_exp] using h0 u⟩)
    (hedge 1 M₁ hM₁ fun u hu ↦ by simpa using h1 u (by simpa using hu))
  have hEq : F (θ : ℂ) = ((∑ j ∈ s₁, ∑ k ∈ s₂,
      (ev₂ k) ^ θ * (ev₁ j) ^ (-θ) * ⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k : ℝ) : ℂ) := by
    simp only [F, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [← Complex.ofReal_cpow (hev₂ k).le, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (hev₁ j).le]; push_cast; ring
  rw [hEq, Complex.norm_real, Real.norm_eq_abs] at hhad
  simp only [Complex.ofReal_re, sub_zero, div_one] at hhad
  refine hhad.trans_eq ?_
  have hUV : 0 ≤ U * V := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [mul_assoc M₀ U V, mul_assoc M₁ U V, Real.mul_rpow hM₀ hUV, Real.mul_rpow hM₁ hUV,
    mul_mul_mul_comm, ← Real.rpow_add' hUV (by linarith : (1 - θ) + θ ≠ 0),
    sub_add_cancel, Real.rpow_one]; ring

/-- **Spectral-scale Heinz–Kato interpolation theorem**: if $T : H_1 \to_L H_2$ satisfies
$\|T u\| \le M_0 \|u\|$ and $\|T u\|_{H^2} \le M_1 \|u\|_{H^2}$ on $H^2$, then for every
$\theta \in [0, 1]$, $T$ maps $H^{2\theta}$ into $H^{2\theta}$ with
$\|T x\|_{H^{2\theta}} \le M_0^{1-\theta} M_1^\theta \|x\|_{H^{2\theta}}$. -/
theorem spectralNorm_heinzKato (b₁ : HilbertBasis ι₁ ℝ H₁) (b₂ : HilbertBasis ι₂ ℝ H₂)
    {ev₁ : ι₁ → ℝ} {ev₂ : ι₂ → ℝ} (hev₁ : ∀ i, 0 < ev₁ i) (hev₂ : ∀ k, 0 < ev₂ k)
    (T : H₁ →L[ℝ] H₂) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ u : H₁, ‖T u‖ ≤ M₀ * ‖u‖)
    (h1 : ∀ u : H₁, b₁.InSpectralSpace ev₁ 2 u →
      b₂.InSpectralSpace ev₂ 2 (T u) ∧ b₂.spectralNorm ev₂ 2 (T u) ≤ M₁ * b₁.spectralNorm ev₁ 2 u)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {x : H₁} (hx : b₁.InSpectralSpace ev₁ (2 * θ) x) :
    b₂.InSpectralSpace ev₂ (2 * θ) (T x) ∧
      b₂.spectralNorm ev₂ (2 * θ) (T x) ≤
        M₀ ^ (1 - θ) * M₁ ^ θ * b₁.spectralNorm ev₁ (2 * θ) x := by
  classical
  set K : ℝ := M₀ ^ (1 - θ) * M₁ ^ θ * b₁.spectralNorm ev₁ (2 * θ) x
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _))
    (b₁.spectralNorm_nonneg _ _ _)
  have hfin_bound : ∀ s₂ : Finset ι₂,
      ∑ k ∈ s₂, (ev₂ k) ^ (2 * θ) * (b₂.repr (T x) k) ^ 2 ≤ K ^ 2 := fun s₂ ↦ by
    set uTrunc : Finset ι₁ → H₁ := fun s₁ ↦ ∑ j ∈ s₁, b₁.repr x j • b₁ j
    have hT_tend : Tendsto (fun s₁ ↦ ∑ k ∈ s₂, (ev₂ k) ^ (2 * θ) * (b₂.repr (T (uTrunc s₁)) k) ^ 2)
        atTop (𝓝 (∑ k ∈ s₂, (ev₂ k) ^ (2 * θ) * (b₂.repr (T x) k) ^ 2)) :=
      tendsto_finsetSum s₂ fun k _ ↦ by
        have hk : Tendsto (fun s₁ ↦ b₂.repr (T (uTrunc s₁)) k) atTop (𝓝 (b₂.repr (T x) k)) := by
          simp only [b₂.repr_apply_apply]
          exact (((innerSL ℝ (b₂ k)).comp T).continuous.tendsto x).comp (b₁.hasSum_repr x)
        exact tendsto_const_nhds.mul (hk.pow 2)
    refine le_of_tendsto hT_tend (Eventually.of_forall fun s₁ ↦ ?_)
    set c : ι₁ → ℝ := fun j ↦ (ev₁ j) ^ θ * b₁.repr x j
    set d : ι₂ → ℝ := fun k ↦ (ev₂ k) ^ θ * b₂.repr (T (uTrunc s₁)) k
    have hsum_eq : ∑ j ∈ s₁, ∑ k ∈ s₂, (ev₂ k) ^ θ * (ev₁ j) ^ (-θ) *
        ⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k =
        ∑ k ∈ s₂, (ev₂ k) ^ (2 * θ) * (b₂.repr (T (uTrunc s₁)) k) ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinner : b₂.repr (T (uTrunc s₁)) k = ∑ j ∈ s₁, b₁.repr x j * ⟪b₂ k, T (b₁ j)⟫_ℝ := by
        rw [b₂.repr_apply_apply]; simp only [uTrunc, map_sum, map_smul, inner_sum, inner_smul_right]
      have hterm (j : ι₁) : (ev₂ k) ^ θ * (ev₁ j) ^ (-θ) * ⟪b₂ k, T (b₁ j)⟫_ℝ * c j * d k =
          ((ev₂ k) ^ (2 * θ) * b₂.repr (T (uTrunc s₁)) k) * (b₁.repr x j * ⟪b₂ k, T (b₁ j)⟫_ℝ) := by
        simp only [c, d]
        calc _ = ((ev₂ k) ^ θ * (ev₂ k) ^ θ) * ((ev₁ j) ^ (-θ) * (ev₁ j) ^ θ) *
            b₂.repr (T (uTrunc s₁)) k * (b₁.repr x j * ⟪b₂ k, T (b₁ j)⟫_ℝ) := by ring
          _ = _ := by
            rw [← Real.rpow_add (hev₂ k), two_mul, ← Real.rpow_add (hev₁ j), neg_add_cancel,
              Real.rpow_zero, mul_one]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, ← hinner]; ring
    have haux := norm_finset_heinzKato_aux b₁ b₂ hev₁ hev₂ T hM₀ hM₁ h0 h1 hθ0 hθ1 s₁ s₂ c d
    rw [hsum_eq] at haux
    have hD : ∑ k ∈ s₂, (d k) ^ 2 = ∑ k ∈ s₂, (ev₂ k) ^ (2 * θ) * (b₂.repr (T (uTrunc s₁)) k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [d, mul_pow, rpow_sq_eq (hev₂ k).le]
    have hC : Real.sqrt (∑ j ∈ s₁, (c j) ^ 2) ≤ b₁.spectralNorm ev₁ (2 * θ) x := by
      rw [spectralNorm_def, spectralNormSq_def]; refine Real.sqrt_le_sqrt ?_
      simp_rw [c, mul_pow, fun j ↦ rpow_sq_eq (hev₁ j).le θ]
      exact hx.sum_le_tsum s₁ fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hev₁ j).le _) (sq_nonneg _)
    set S := ∑ k ∈ s₂, (ev₂ k) ^ (2 * θ) * (b₂.repr (T (uTrunc s₁)) k) ^ 2
    have hSnn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (hev₂ k).le _) (sq_nonneg _)
    rw [abs_of_nonneg hSnn, hD] at haux
    have hS_le : S ≤ K * Real.sqrt S :=
      haux.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC
        (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _))) (Real.sqrt_nonneg _))
    nlinarith [Real.sq_sqrt hSnn, sq_nonneg (Real.sqrt S - K), Real.sqrt_nonneg S]
  have hsumm : b₂.InSpectralSpace ev₂ (2 * θ) (T x) :=
    summable_of_sum_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (hev₂ k).le _) (sq_nonneg _)) hfin_bound
  refine ⟨hsumm, le_of_pow_le_pow_left₀ two_ne_zero hK ?_⟩
  rw [b₂.spectralNorm_sq (fun k ↦ (hev₂ k).le), spectralNormSq_def]
  exact hsumm.tsum_le_of_sum_le hfin_bound

end SpectralHeinzKato

end HilbertBasis

/-! ### Finite-Dimensional Positive Self-Adjoint Fractional Powers and Heinz–Kato / Löwner–Heinz -/

namespace ContinuousLinearMap

section FinitePosPow
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SingleOp
variable (A : V →L[ℝ] V) (hsym : A.toLinearMap.IsSymmetric)

/-- Every eigenvalue of a symmetric strictly positive operator on a finite-dimensional real
inner product space is strictly positive. -/
theorem eigenvalues_pos_of_isSymmetric_pos (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ)
    {n : ℕ} (hn : Module.finrank ℝ V = n) (i : Fin n) : 0 < hsym.eigenvalues hn i := by
  have h := hpos (hsym.eigenvectorBasis hn i) ((hsym.eigenvectorBasis hn).orthonormal.ne_zero i)
  rw [show A (hsym.eigenvectorBasis hn i) = hsym.eigenvalues hn i • hsym.eigenvectorBasis hn i from
    hsym.apply_eigenvectorBasis hn i, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, (hsym.eigenvectorBasis hn).orthonormal.1 i] at h
  simpa using h

include hsym in
private lemma isStrictlyPositive_of_isSymmetric_pos
    (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) : IsStrictlyPositive A :=
  (isStrictlyPositive_iff_forall_pos_eigenvalues
    (isSelfAdjoint_iff_isSymmetric.mpr hsym) rfl).mpr
    (eigenvalues_pos_of_isSymmetric_pos A hsym hpos rfl)

/-- Real fractional power $A^\alpha$ ($\alpha \in \mathbb{R}$) of a symmetric operator $A$ on a
finite-dimensional real inner product space, specialized from `ContinuousLinearMap.posRpow`. -/
noncomputable def posPow (α : ℝ) : V →L[ℝ] V :=
  let _ := hsym
  A.posRpow α

/-- Definitional identification of finite-dimensional `posPow` with `posRpow`. -/
theorem posPow_eq_posRpow (α : ℝ) : A.posPow hsym α = A.posRpow α := by
  unfold posPow
  rfl

theorem posPow_def (α : ℝ) :
    A.posPow hsym α = (hsym.cfc (fun μ : ℝ ↦ μ ^ α)).toContinuousLinearMap := by
  have hA : A.toLinearMap.toContinuousLinearMap = A := by ext; rfl
  rw [posPow_eq_posRpow, posRpow_def, hsym.toContinuousLinearMap_cfc, hA]

@[simp] theorem posPow_apply_eigenvectorBasis {n : ℕ} (hn : Module.finrank ℝ V = n) (α : ℝ)
    (i : Fin n) : A.posPow hsym α (hsym.eigenvectorBasis hn i) =
      (hsym.eigenvalues hn i) ^ α • hsym.eigenvectorBasis hn i := by
  rw [posPow_def]; exact hsym.cfc_apply_eigenvectorBasis hn (fun μ : ℝ ↦ μ ^ α) i

/-- Composition law for real fractional powers: $A^{\alpha + \beta} = A^\alpha \circ A^\beta$. -/
theorem posPow_add (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (α β : ℝ) :
    A.posPow hsym (α + β) = (A.posPow hsym α).comp (A.posPow hsym β) := by
  simp only [posPow_eq_posRpow]
  exact posRpow_add_of_isStrictlyPositive
    (isStrictlyPositive_of_isSymmetric_pos A hsym hpos) α β

@[simp] theorem posPow_zero : A.posPow hsym 0 = ContinuousLinearMap.id ℝ V := by
  rw [posPow_eq_posRpow]
  exact posRpow_zero (isSelfAdjoint_iff_isSymmetric.mpr hsym)

@[simp] theorem posPow_one : A.posPow hsym 1 = A := by
  rw [posPow_eq_posRpow]
  exact posRpow_one_of_isSelfAdjoint (isSelfAdjoint_iff_isSymmetric.mpr hsym)

theorem posPow_two_inv_sq (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    (A.posPow hsym 2⁻¹).comp (A.posPow hsym 2⁻¹) = A := by
  rw [← A.posPow_add hsym hpos, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, A.posPow_one]

theorem posPow_neg_comp (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (α : ℝ) :
    (A.posPow hsym (-α)).comp (A.posPow hsym α) = ContinuousLinearMap.id ℝ V := by
  simp only [posPow_eq_posRpow]
  exact posRpow_neg_comp (isStrictlyPositive_of_isSymmetric_pos A hsym hpos) α

theorem isSymmetric_posPow (α : ℝ) : (A.posPow hsym α).toLinearMap.IsSymmetric := by
  rw [posPow_eq_posRpow]
  exact isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_posRpow A α)

@[simp] theorem adjoint_posPow (α : ℝ) :
    ContinuousLinearMap.adjoint (A.posPow hsym α) = A.posPow hsym α := by
  rw [posPow_eq_posRpow]
  exact adjoint_posRpow A α

/-- Every real fractional power $A^\alpha$ of a strictly positive symmetric operator is strictly
positive. -/
theorem posPow_pos (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (α : ℝ) (v : V) (hv : v ≠ 0) :
    0 < ⟪A.posPow hsym α v, v⟫_ℝ := by
  have h1 : ⟪A.posPow hsym α v, v⟫_ℝ = ‖A.posPow hsym (α / 2) v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (A.isSymmetric_posPow hsym (α / 2)).apply_clm,
      ← ContinuousLinearMap.comp_apply, ← A.posPow_add hsym hpos, add_halves]
  rw [h1]; refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv ?_)
  have := congrArg (A.posPow hsym (-(α / 2))) h0
  rwa [map_zero, ← ContinuousLinearMap.comp_apply, A.posPow_neg_comp hsym hpos, id_apply] at this

/-- Nested fractional powers multiply their exponents: $(A^\alpha)^\beta = A^{\alpha\beta}$. -/
theorem posPow_posPow (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (α β : ℝ) :
    (A.posPow hsym α).posPow (A.isSymmetric_posPow hsym α) β = A.posPow hsym (α * β) := by
  simp only [posPow_eq_posRpow]
  exact posRpow_posRpow_of_isStrictlyPositive
    (isStrictlyPositive_of_isSymmetric_pos A hsym hpos) α β

theorem norm_posPow_sq_eq_inner (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (α : ℝ) (v : V) :
    ‖A.posPow hsym α v‖ ^ 2 = ⟪A.posPow hsym (2 * α) v, v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← (A.isSymmetric_posPow hsym α).apply_clm,
    ← ContinuousLinearMap.comp_apply, ← A.posPow_add hsym hpos, two_mul]
theorem norm_posPow_half_sq (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (v : V) :
    ‖A.posPow hsym (1 / 2) v‖ ^ 2 = ⟪A v, v⟫_ℝ := by
  rw [A.norm_posPow_sq_eq_inner hsym hpos (1 / 2) v,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, A.posPow_one]

/-- Bridge between finite-dimensional `posPow` and `HilbertBasis.spectralNorm` in the
orthonormal eigenbasis of `A`. -/
theorem norm_posPow_eq_spectralNorm (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) (α : ℝ) (v : V) :
    ‖A.posPow hsym α v‖ =
      (hsym.eigenvectorBasis rfl).toHilbertBasis.spectralNorm (hsym.eigenvalues rfl) (2 * α) v := by
  set b := (hsym.eigenvectorBasis rfl).toHilbertBasis; set ev := hsym.eigenvalues rfl
  have hev : ∀ i, 0 < ev i := fun i ↦ eigenvalues_pos_of_isSymmetric_pos A hsym hpos rfl i
  have hsq : ‖A.posPow hsym α v‖ ^ 2 = b.spectralNormSq ev (2 * α) v := by
    rw [HilbertBasis.spectralNormSq_def, ← b.tsum_norm_inner_sq]
    refine tsum_congr fun i ↦ ?_
    have hinner : ⟪b i, A.posPow hsym α v⟫_ℝ = (ev i) ^ α * b.repr v i := by
      rw [← (A.isSymmetric_posPow hsym α).apply_clm, b.repr_apply_apply,
        congrFun (hsym.eigenvectorBasis rfl).coe_toHilbertBasis i,
        A.posPow_apply_eigenvectorBasis hsym rfl α i, inner_smul_left, RCLike.conj_to_real]
    rw [hinner, Real.norm_eq_abs, sq_abs, mul_pow, HilbertBasis.rpow_sq_eq (hev i).le]
  rw [HilbertBasis.spectralNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Finite-dimensional Hilbert-space moment inequality:
$\|A^\theta v\| \le \|v\|^{1-\theta} \|A v\|^\theta$ for $\theta \in [0, 1]$. -/
theorem norm_posPow_interp_le (hpos : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (v : V) :
    ‖A.posPow hsym θ v‖ ≤ ‖v‖ ^ (1 - θ) * ‖A v‖ ^ θ := by
  set b := (hsym.eigenvectorBasis rfl).toHilbertBasis
  have h := b.spectralNorm_interp_le
    (fun i ↦ eigenvalues_pos_of_isSymmetric_pos A hsym hpos rfl i) (β₀ := 0) (β₁ := 2) hθ0 hθ1
    (x := v) (hasSum_fintype _).summable (hasSum_fintype _).summable
  rwa [show (1 - θ) * 0 + θ * 2 = 2 * θ by ring, b.spectralNorm_zero_exp,
    ← A.norm_posPow_eq_spectralNorm hsym hpos θ v, show (2 : ℝ) = 2 * 1 by norm_num,
    ← A.norm_posPow_eq_spectralNorm hsym hpos 1 v, A.posPow_one] at h

end SingleOp

/-- **Finite-dimensional Heinz–Kato inequality**: if $\|T u\| \le M_0 \|u\|$ and
$\|A (T u)\| \le M_1 \|B u\|$, then for all $\theta \in [0, 1]$,
$\|A^\theta (T u)\| \le M_0^{1-\theta} M_1^\theta \|B^\theta u\|$. -/
theorem norm_posPow_heinzKato {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    (A : V →L[ℝ] V) (hsymA : A.toLinearMap.IsSymmetric) (hposA : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ)
    (B : U →L[ℝ] U) (hsymB : B.toLinearMap.IsSymmetric) (hposB : ∀ u : U, u ≠ 0 → 0 < ⟪B u, u⟫_ℝ)
    (T : U →L[ℝ] V) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ u : U, ‖T u‖ ≤ M₀ * ‖u‖) (h1 : ∀ u : U, ‖A (T u)‖ ≤ M₁ * ‖B u‖)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (u : U) :
    ‖A.posPow hsymA θ (T u)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖B.posPow hsymB θ u‖ := by
  set b₁ := (hsymB.eigenvectorBasis rfl).toHilbertBasis
  set b₂ := (hsymA.eigenvectorBasis rfl).toHilbertBasis
  have h := (HilbertBasis.spectralNorm_heinzKato b₁ b₂
    (fun i ↦ eigenvalues_pos_of_isSymmetric_pos B hsymB hposB rfl i)
    (fun k ↦ eigenvalues_pos_of_isSymmetric_pos A hsymA hposA rfl k)
    T hM₀ hM₁ h0 (fun w _ ↦ ⟨(hasSum_fintype _).summable, by
      rw [show (2 : ℝ) = 2 * 1 by norm_num, ← A.norm_posPow_eq_spectralNorm hsymA hposA 1 (T w),
        ← B.norm_posPow_eq_spectralNorm hsymB hposB 1 w, A.posPow_one, B.posPow_one]; exact h1 w⟩)
    hθ0 hθ1 (x := u) (hasSum_fintype _).summable).2
  rwa [← A.norm_posPow_eq_spectralNorm hsymA hposA θ (T u),
    ← B.norm_posPow_eq_spectralNorm hsymB hposB θ u] at h

/-- **Quadratic-form Heinz–Kato inequality**: if $\|T u\| \le M_0 \|u\|$ and
$\|A^{1/2}(T u)\| \le M_1 \|B^{1/2} u\|$, then
$\|A^{\theta/2}(T u)\| \le M_0^{1-\theta} M_1^\theta \|B^{\theta/2} u\|$ for $\theta \in [0, 1]$. -/
theorem norm_posPow_half_heinzKato {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    (A : V →L[ℝ] V) (hsymA : A.toLinearMap.IsSymmetric) (hposA : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ)
    (B : U →L[ℝ] U) (hsymB : B.toLinearMap.IsSymmetric) (hposB : ∀ u : U, u ≠ 0 → 0 < ⟪B u, u⟫_ℝ)
    (T : U →L[ℝ] V) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ u : U, ‖T u‖ ≤ M₀ * ‖u‖)
    (h1 : ∀ u : U, ‖A.posPow hsymA (1 / 2) (T u)‖ ≤ M₁ * ‖B.posPow hsymB (1 / 2) u‖)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (u : U) :
    ‖A.posPow hsymA (θ / 2) (T u)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖B.posPow hsymB (θ / 2) u‖ := by
  have h := norm_posPow_heinzKato
    (A.posPow hsymA (1 / 2)) (A.isSymmetric_posPow hsymA (1 / 2))
    (A.posPow_pos hsymA hposA (1 / 2)) (B.posPow hsymB (1 / 2))
    (B.isSymmetric_posPow hsymB (1 / 2)) (B.posPow_pos hsymB hposB (1 / 2))
    T hM₀ hM₁ h0 h1 hθ0 hθ1 u
  rwa [A.posPow_posPow hsymA hposA, B.posPow_posPow hsymB hposB, one_div_mul_eq_div] at h

/-- **Löwner–Heinz operator monotonicity**: if $0 < A \le B$ in the quadratic-form order on a
finite-dimensional real inner product space, then $A^\theta \le B^\theta$ for every
$\theta \in [0, 1]$. -/
theorem inner_posPow_le_of_inner_le
    (A : V →L[ℝ] V) (hsymA : A.toLinearMap.IsSymmetric) (hposA : ∀ v : V, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ)
    (B : V →L[ℝ] V) (hsymB : B.toLinearMap.IsSymmetric) (hposB : ∀ v : V, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ)
    (hle : ∀ v : V, ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (v : V) :
    ⟪A.posPow hsymA θ v, v⟫_ℝ ≤ ⟪B.posPow hsymB θ v, v⟫_ℝ := by
  have hhk := norm_posPow_half_heinzKato A hsymA hposA B hsymB hposB (ContinuousLinearMap.id ℝ V)
    zero_le_one zero_le_one (fun u ↦ by simp) (fun u ↦ by
      rw [one_mul]; refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [A.norm_posPow_half_sq hsymA hposA, B.norm_posPow_half_sq hsymB hposB]; exact hle u)
    hθ0 hθ1 v
  simp only [id_apply, Real.one_rpow, mul_one, one_mul] at hhk
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hhk 2
  rwa [A.norm_posPow_sq_eq_inner hsymA hposA (θ / 2) v,
    B.norm_posPow_sq_eq_inner hsymB hposB (θ / 2) v, mul_div_cancel₀ _ two_ne_zero] at hsq

end FinitePosPow

/-! ### Hilbert–Schmidt Spectral Parseval Identities -/

section HilbertSchmidtParseval
variable {ι κ E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Right-composition Hilbert–Schmidt energy formula for a spectral multiplier:
$E_{b_E}(T \circ M_f) = \sum_i \|f_i\|_e^2 \|T(b_E(i))\|_e^2$. -/
theorem hilbertSchmidtEnergy_comp_spectralMultiplier (bE : HilbertBasis κ ℝ E)
    (T : E →L[ℝ] H) (f : κ → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) :
    (T.comp (bE.spectralMultiplier f hf)).hilbertSchmidtEnergy bE =
      ∑' i, ‖f i‖ₑ ^ 2 * ‖T (bE i)‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_def]; exact tsum_congr fun i ↦ by
    rw [comp_apply, bE.spectralMultiplier_apply_basis, map_smul, eNorm_smul, mul_pow]
/-- Left-composition Hilbert–Schmidt spectral Parseval formula via adjoint swap:
$E_{b_E}(M_f \circ T) = \sum_i \|f_i\|_e^2 \|T^\dagger(b_i)\|_e^2$. -/
theorem hilbertSchmidtEnergy_spectralMultiplier_comp [CompleteSpace E] [CompleteSpace H]
    (bE : HilbertBasis κ ℝ E) (b : HilbertBasis ι ℝ H)
    (T : E →L[ℝ] H) (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C) :
    ((b.spectralMultiplier f hf).comp T).hilbertSchmidtEnergy bE =
      ∑' i, ‖f i‖ₑ ^ 2 * ‖adjoint T (b i)‖ₑ ^ 2 := by
  rw [← hilbertSchmidtEnergy_adjoint _ bE b, adjoint_comp, b.adjoint_spectralMultiplier]
  exact hilbertSchmidtEnergy_comp_spectralMultiplier b (adjoint T) f hf
/-- Real Hilbert–Schmidt norm-squared spectral Parseval formula for finite-energy left
compositions with a bounded spectral multiplier. -/
theorem sq_hilbertSchmidtNorm_spectralMultiplier_comp [CompleteSpace E] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (T : E →L[ℝ] H) (f : ι → ℝ) (hf : ∃ C, ∀ i, |f i| ≤ C)
    (hsumm : Summable fun i ↦ (f i) ^ 2 * ‖adjoint T (b i)‖ ^ 2) :
    ((b.spectralMultiplier f hf).comp T).hilbertSchmidtNorm ^ 2 =
      ∑' i, (f i) ^ 2 * ‖adjoint T (b i)‖ ^ 2 := by
  obtain ⟨_, bE, -⟩ := exists_hilbertBasis ℝ E
  rw [sq_hilbertSchmidtNorm _ bE, hilbertSchmidtEnergy_spectralMultiplier_comp bE b T f hf]
  have hEq : (∑' i, ‖f i‖ₑ ^ 2 * ‖adjoint T (b i)‖ₑ ^ 2) =
      ENNReal.ofReal (∑' i, (f i) ^ 2 * ‖adjoint T (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsumm]; exact tsum_congr fun i ↦ by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ← sq_abs (f i), ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hEq, ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ by positivity)]

end HilbertSchmidtParseval
end ContinuousLinearMap

/-! ### Non-Vacuity and Sharpness Witnesses -/
section Witnesses
private lemma finTwo_norm_eq_sqrt (c₀ c₁ : ℝ) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    ‖c₀ • b 0 + c₁ • b 1‖ = Real.sqrt (c₀ ^ 2 + c₁ ^ 2) := by
  intro b; rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1; simpa [Fin.sum_univ_two] using HilbertBasis.norm_sum_finset_basis b Finset.univ ![c₀, c₁]
private lemma finTwo_repr_add (c₀ c₁ : ℝ) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    b.repr (c₀ • b 0 + c₁ • b 1) 0 = c₀ ∧ b.repr (c₀ • b 0 + c₁ • b 1) 1 = c₁ := by
  intro b
  have h : c₀ • b 0 + c₁ • b 1 = ∑ j ∈ (Finset.univ : Finset (Fin 2)), (![c₀, c₁] j) • b j := by
    simp [Fin.sum_univ_two]
  rw [h, HilbertBasis.repr_sum_finset_basis, HilbertBasis.repr_sum_finset_basis]; simp

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exhibiting exact spectral-norm evaluation. -/
theorem HilbertBasis.witness_inSpectralSpace_finTwo :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    let ev : Fin 2 → ℝ := ![1, 4]
    let x : EuclideanSpace ℝ (Fin 2) := b 0 + b 1
    b.InSpectralSpace ev 1 x ∧ b.spectralNormSq ev 1 x = 5 ∧
      b.spectralNorm ev 0 x = Real.sqrt 2 := by
  intro b ev x; have hx : x = (1 : ℝ) • b 0 + (1 : ℝ) • b 1 := by simp [x]
  obtain ⟨h0, h1⟩ := finTwo_repr_add 1 1; rw [← hx] at h0 h1
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩
  · rw [HilbertBasis.spectralNormSq_def, tsum_fintype, Fin.sum_univ_two, h0, h1]; norm_num [ev]
  · rw [HilbertBasis.spectralNorm_zero_exp, hx, finTwo_norm_eq_sqrt]; norm_num

/-- Negative witness on $\ell^2(\mathbb{N}, \mathbb{R})$: with weights $\lambda_n = (n + 1)^2$,
the vector $x_n = (n + 1)^{-1}$ lies in $H^0 = \ell^2$ but not in $H^1$. -/
theorem HilbertBasis.witness_not_inSpectralSpace_l2 :
    let b : HilbertBasis ℕ ℝ (ℓ^2(ℕ, ℝ)) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let ev : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ)) ^ 2
    ∃ x : ℓ^2(ℕ, ℝ), b.InSpectralSpace ev 0 x ∧ ¬ b.InSpectralSpace ev 1 x := by
  intro b ev
  have hmem : Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) 2 := by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_inv, inv_pow, sq_abs]
    simpa only [Function.comp_def, Nat.cast_succ, Real.rpow_two] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective Nat.succ_injective
  refine ⟨⟨fun n ↦ ((n + 1 : ℝ))⁻¹, hmem⟩, b.inSpectralSpace_zero_exp ev _, fun h1 ↦ ?_⟩
  rw [HilbertBasis.inSpectralSpace_iff] at h1
  have hconst : (fun n : ℕ ↦ (ev n) ^ (1 : ℝ) *
      (b.repr ⟨fun n ↦ ((n + 1 : ℝ))⁻¹, hmem⟩ n) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext n; change ((n + 1 : ℝ) ^ 2) ^ (1 : ℝ) * ((n + 1 : ℝ)⁻¹) ^ 2 = 1
    rw [Real.rpow_one]; field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]
  rw [hconst] at h1
  have h0 := h1.tendsto_cofinite_zero; rw [Nat.cofinite_eq_atTop] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for `ContinuousLinearMap.posPow` on
$\mathrm{diag}(1, 4)$, verifying $A^{1/2} = \mathrm{diag}(1, 2)$ and strict moment inequality. -/
theorem ContinuousLinearMap.witness_posPow_finTwo :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      b.spectralMultiplier (![1, 4]) ⟨4, fun i ↦ by fin_cases i <;> norm_num⟩
    ∃ hsym : A.toLinearMap.IsSymmetric, (∀ v, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) ∧
      A.posPow hsym (1 / 2) (b 1) = (2 : ℝ) • b 1 ∧
        ‖A.posPow hsym (1 / 2) (b 0 + b 1)‖ <
          ‖b 0 + b 1‖ ^ (1 / 2 : ℝ) * ‖A (b 0 + b 1)‖ ^ (1 / 2 : ℝ) := by
  intro b A
  have hsym : A.toLinearMap.IsSymmetric := b.isSymmetric_spectralMultiplier _ _
  have hpos : ∀ v, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ := fun v hv ↦ by
    rw [HilbertBasis.inner_spectralMultiplier, tsum_fintype, Fin.sum_univ_two]; norm_num
    by_contra hle; apply hv; apply b.repr.injective; ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (b.repr v 0), sq_nonneg (b.repr v 1)]
  have heig0 : A.toLinearMap (b 0) = (1 : ℝ) • b 0 := by simp [A]
  have heig1 : A.toLinearMap (b 1) = (4 : ℝ) • b 1 := by simp [A]
  have hp0 : A.posPow hsym (1 / 2) (b 0) = (1 : ℝ) • b 0 := by
    rw [ContinuousLinearMap.posPow_def]
    change hsym.cfc (fun μ : ℝ ↦ μ ^ (1 / 2 : ℝ)) (b 0) = (1 : ℝ) • b 0
    rw [hsym.cfc_apply_of_apply_eq_smul _ heig0]; norm_num
  have hp1 : A.posPow hsym (1 / 2) (b 1) = (2 : ℝ) • b 1 := by
    rw [ContinuousLinearMap.posPow_def]
    change hsym.cfc (fun μ : ℝ ↦ μ ^ (1 / 2 : ℝ)) (b 1) = (2 : ℝ) • b 1
    rw [hsym.cfc_apply_of_apply_eq_smul _ heig1]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [-one_div, h4]
  refine ⟨hsym, hpos, hp1, ?_⟩
  have hL : ‖A.posPow hsym (1 / 2) (b 0 + b 1)‖ = Real.sqrt 5 := by
    rw [map_add, hp0, hp1, finTwo_norm_eq_sqrt]; norm_num
  have hR1 : ‖b 0 + b 1‖ = Real.sqrt 2 := by
    rw [show b 0 + b 1 = (1 : ℝ) • b 0 + (1 : ℝ) • b 1 by simp, finTwo_norm_eq_sqrt]; norm_num
  have hR2 : ‖A (b 0 + b 1)‖ = Real.sqrt 17 := by
    rw [map_add]; change ‖A.toLinearMap (b 0) + A.toLinearMap (b 1)‖ = Real.sqrt 17
    rw [heig0, heig1, finTwo_norm_eq_sqrt]; norm_num
  rw [hL, hR1, hR2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_lt_sqrt (by norm_num) <|
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for wave propagators demonstrating exact
energy conservation and sharp norm attainment. -/
theorem HilbertBasis.witness_wave_propagators_finTwo :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    let ev : Fin 2 → ℝ := ![1, 4]
    ‖b.spectralCos ev (Real.pi / 2) (b 0)‖ = 0 ∧ ‖b.spectralSinNorm ev (Real.pi / 2) (b 0)‖ = 1 ∧
      ‖b.spectralCos ev (Real.pi / 2) (b 1)‖ = 1 := by
  intro b ev
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [HilbertBasis.spectralCos_def, HilbertBasis.spectralMultiplier_apply_basis]; simp [ev]
  · rw [HilbertBasis.spectralSinNorm_def, HilbertBasis.spectralMultiplier_apply_basis]
    simp [ev, b.orthonormal.1 0]
  · rw [HilbertBasis.spectralCos_def, HilbertBasis.spectralMultiplier_apply_basis]
    simp [ev, h4, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), b.orthonormal.1 1]
end Witnesses
