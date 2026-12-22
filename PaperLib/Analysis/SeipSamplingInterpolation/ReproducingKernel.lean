module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Scalar Reproducing Kernel Sampling, Interpolation, and Separation

Sampling and interpolating subsets of a scalar reproducing kernel Hilbert space (`RKHS 𝕜 H X 𝕜`),
their duality with Hilbert frames and Riesz sequences of normalized reproducing kernels, and
universal off-diagonal kernel separation.

## Main declarations

- Normalized scalar kernels (`RKHS`): `scalarKer`, `normKerFun`, `normKerFun_eq_smul`,
  `norm_normKerFun`, `inner_normKerFun_left`, `norm_inner_normKerFun`.
- Sampling and interpolating sets (`RKHS`): `IsSamplingSet`, `IsInterpolatingSet`,
  `isSamplingSet_iff_isHilbertFrame`, `IsInterpolatingSet.inv_sq_le_bessel`,
  `isInterpolatingSet_iff_isRieszSequence`, `IsInterpolatingSet.one_le`,
  `IsInterpolatingSet.inv_sq_le_one_sub_norm_inner_sq`,
  `IsInterpolatingSet.norm_inner_sq_le_one_sub_inv_sq`,
  `exists_sampling_and_interpolating_witness_finTwo`.

## References

* Christopher Felder, Trieu Le, *Analogues of Finite Blaschke Products as Inner Functions*,
  arXiv:2105.01766 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open scoped InnerProductSpace ComplexConjugate lp

namespace RKHS

/-! ### Normalized scalar reproducing kernels, sampling sets, and interpolating sets -/

section ScalarKernel

variable {𝕜 X : Type*} [RCLike 𝕜]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Real inner product space structure on `H` obtained by scalar restriction from `𝕜`. -/
local instance instInnerProductSpaceReal : InnerProductSpace ℝ H :=
  InnerProductSpace.rclikeToReal 𝕜 H

variable [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- Reproducing kernel vector `k_x := RKHS.kerFun H x 1` in a scalar RKHS `H` over `𝕜`. -/
def scalarKer (x : X) : H := RKHS.kerFun H x 1

/-- Definitional equation for `RKHS.scalarKer`. -/
theorem scalarKer_def (x : X) : scalarKer H x = RKHS.kerFun H x 1 := by rfl

variable {H} in
/-- Reproducing property `⟪scalarKer H x, f⟫_𝕜 = f x`. -/
@[simp, grind =]
theorem inner_scalarKer_left (x : X) (f : H) : ⟪scalarKer H x, f⟫_𝕜 = f x := by simp [scalarKer]

variable {H} in
/-- Conjugate reproducing property `⟪f, scalarKer H x⟫_𝕜 = conj (f x)`. -/
@[simp, grind =]
theorem inner_scalarKer_right (f : H) (x : X) : ⟪f, scalarKer H x⟫_𝕜 = conj (f x) := by
  simp [scalarKer]

/-- Pointwise evaluation `scalarKer H x y = RKHS.kernel H y x 1`. -/
@[simp, grind =]
theorem scalarKer_apply (x y : X) : scalarKer H x y = RKHS.kernel H y x 1 := by simp [scalarKer]

/-- Normalized reproducing kernel `\tilde{k}_x := NormedSpace.normalize (scalarKer H x)`. -/
def normKerFun (x : X) : H := NormedSpace.normalize (scalarKer H x)

/-- Definitional equation for `RKHS.normKerFun`. -/
theorem normKerFun_def (x : X) : normKerFun H x = NormedSpace.normalize (scalarKer H x) := by rfl

/-- Scalar-multiplication formula `normKerFun H x = (‖scalarKer H x‖ : 𝕜)⁻¹ • scalarKer H x`. -/
theorem normKerFun_eq_smul (x : X) :
    normKerFun H x = (‖scalarKer H x‖ : 𝕜)⁻¹ • scalarKer H x := by
  rw [normKerFun, NormedSpace.normalize]
  change ((‖scalarKer H x‖⁻¹ : ℝ) : 𝕜) • scalarKer H x = _
  rw [RCLike.ofReal_inv]

variable {H} in
/-- Unit norm `‖normKerFun H x‖ = 1` whenever `scalarKer H x ≠ 0`. -/
@[simp, grind =]
theorem norm_normKerFun {x : X} (hx : scalarKer H x ≠ 0) : ‖normKerFun H x‖ = 1 :=
  NormedSpace.norm_normalize hx

variable {H} in
/-- Vanishing `normKerFun H x = 0` when `scalarKer H x = 0`. -/
@[simp]
theorem normKerFun_of_scalarKer_eq_zero {x : X} (hx : scalarKer H x = 0) :
    normKerFun H x = 0 := by simp [normKerFun, hx]

variable {H} in
/-- Normalized reproducing evaluation `⟪normKerFun H x, f⟫_𝕜 = f x / ‖scalarKer H x‖`. -/
@[simp, grind =]
theorem inner_normKerFun_left (x : X) (f : H) :
    ⟪normKerFun H x, f⟫_𝕜 = f x / (‖scalarKer H x‖ : 𝕜) := by
  rw [normKerFun_eq_smul, inner_smul_left, map_inv₀, RCLike.conj_ofReal, inner_scalarKer_left,
    div_eq_mul_inv, mul_comm]

variable {H} in
/-- Norm of the inner product against a normalized reproducing kernel. -/
theorem norm_inner_normKerFun (x : X) (f : H) :
    ‖⟪normKerFun H x, f⟫_𝕜‖ = ‖f x‖ / ‖scalarKer H x‖ := by
  rw [inner_normKerFun_left, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]

/-- A subset `Λ : Set X` is an `(A, B)`-sampling set for a scalar RKHS `H` if `0 < A ≤ B`,
`scalarKer H x ≠ 0` on `Λ`, and `(‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2)_{x ∈ Λ}` is summable with sum
in `[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]` for every `f : H`. -/
def IsSamplingSet (Λ : Set X) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ (∀ x ∈ Λ, scalarKer H x ≠ 0) ∧
    ∀ f : H, Summable (fun x : Λ ↦ ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' x : Λ, ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ∧
      (∑' x : Λ, ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `RKHS.IsSamplingSet`. -/
theorem isSamplingSet_def (Λ : Set X) (A B : ℝ) :
    IsSamplingSet H Λ A B = (0 < A ∧ A ≤ B ∧ (∀ x ∈ Λ, scalarKer H x ≠ 0) ∧
      ∀ f : H, Summable (fun x : Λ ↦ ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' x : Λ, ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ∧
        (∑' x : Λ, ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ≤ B * ‖f‖ ^ 2) := by rfl

variable {H} in
/-- Characterization of `RKHS.IsSamplingSet`. -/
@[simp, grind =]
theorem isSamplingSet_iff {Λ : Set X} {A B : ℝ} :
    IsSamplingSet H Λ A B ↔ 0 < A ∧ A ≤ B ∧ (∀ x ∈ Λ, scalarKer H x ≠ 0) ∧
      ∀ f : H, Summable (fun x : Λ ↦ ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' x : Λ, ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ∧
        (∑' x : Λ, ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- A subset `Λ : Set X` is an `M`-interpolating set for a scalar RKHS `H` if `0 < M`,
`scalarKer H x ≠ 0` on `Λ`, and every `c : ℓ²(Λ, 𝕜)` is realized by some `f : H` with
`f x / ‖scalarKer H x‖ = c x` (`x : Λ`) and `‖f‖ ≤ M * ‖c‖`. -/
def IsInterpolatingSet (Λ : Set X) (M : ℝ) : Prop :=
  0 < M ∧ (∀ x ∈ Λ, scalarKer H x ≠ 0) ∧
    ∀ c : lp (fun _ : Λ ↦ 𝕜) 2, ∃ f : H,
      (∀ x : Λ, f x / (‖scalarKer H x‖ : 𝕜) = c x) ∧ ‖f‖ ≤ M * ‖c‖

/-- Definitional equation for `RKHS.IsInterpolatingSet`. -/
theorem isInterpolatingSet_def (Λ : Set X) (M : ℝ) :
    IsInterpolatingSet H Λ M = (0 < M ∧ (∀ x ∈ Λ, scalarKer H x ≠ 0) ∧
      ∀ c : lp (fun _ : Λ ↦ 𝕜) 2, ∃ f : H,
        (∀ x : Λ, f x / (‖scalarKer H x‖ : 𝕜) = c x) ∧ ‖f‖ ≤ M * ‖c‖) := by rfl

variable {H} in
/-- Characterization of `RKHS.IsInterpolatingSet`. -/
@[simp, grind =]
theorem isInterpolatingSet_iff {Λ : Set X} {M : ℝ} :
    IsInterpolatingSet H Λ M ↔ 0 < M ∧ (∀ x ∈ Λ, scalarKer H x ≠ 0) ∧
      ∀ c : lp (fun _ : Λ ↦ 𝕜) 2, ∃ f : H,
        (∀ x : Λ, f x / (‖scalarKer H x‖ : 𝕜) = c x) ∧ ‖f‖ ≤ M * ‖c‖ := by rfl

/-! ### Sampling–frame duality, interpolation–Riesz duality, and universal separation -/

variable {H}

/-- **Sampling–frame equivalence**: when `scalarKer H x ≠ 0` on `Λ`, `Λ` is `(A, B)`-sampling iff
`(normKerFun H x)_{x ∈ Λ}` is an `(A, B)`-Hilbert frame. -/
theorem isSamplingSet_iff_isHilbertFrame {Λ : Set X} {A B : ℝ}
    (hΛ : ∀ x ∈ Λ, scalarKer H x ≠ 0) :
    IsSamplingSet H Λ A B ↔
      InnerProductSpace.IsHilbertFrame 𝕜 (fun x : Λ ↦ normKerFun H x) A B := by
  rw [isSamplingSet_iff, InnerProductSpace.isHilbertFrame_iff]
  have hterm : ∀ (f : H) (x : Λ),
      ‖⟪normKerFun H (x : X), f⟫_𝕜‖ ^ 2 = ‖f x‖ ^ 2 / ‖scalarKer H x‖ ^ 2 := fun f x ↦ by
    rw [norm_inner_normKerFun, div_pow]
  exact ⟨fun ⟨hA, hAB, _, hf⟩ ↦ ⟨hA, hAB, fun f ↦ by simpa only [hterm] using hf f⟩,
    fun ⟨hA, hAB, hf⟩ ↦ ⟨hA, hAB, hΛ, fun f ↦ by simpa only [hterm] using hf f⟩⟩

/-- If `Λ` is nonempty and `M`-interpolating and `(normKerFun H x)_{x ∈ Λ}` is `B`-Bessel, then
`M⁻¹ ^ 2 ≤ B`. -/
theorem IsInterpolatingSet.inv_sq_le_bessel {Λ : Set X} {M B : ℝ}
    (hi : IsInterpolatingSet H Λ M) (hΛne : Λ.Nonempty)
    (hB : InnerProductSpace.IsBesselFamily 𝕜 (fun x : Λ ↦ normKerFun H x) B) :
    M⁻¹ ^ 2 ≤ B := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΛne
  let i₀ : Λ := ⟨x₀, hx₀⟩
  let c : lp (fun _ : Λ ↦ 𝕜) 2 := lp.single 2 i₀ 1
  obtain ⟨hM, _, hint⟩ := hi
  obtain ⟨f, hf_eq, hf_norm⟩ := hint c
  have hf_le : ‖f‖ ≤ M := by simpa [c] using hf_norm
  have hval : ⟪normKerFun H (i₀ : X), f⟫_𝕜 = 1 := by
    rw [inner_normKerFun_left, hf_eq i₀]; simp [c]
  have h1 : (1 : ℝ) ≤ M ^ 2 * B := by
    calc (1 : ℝ) = ‖⟪normKerFun H (i₀ : X), f⟫_𝕜‖ ^ 2 := by simp [hval]
      _ ≤ ∑' x : Λ, ‖⟪normKerFun H (x : X), f⟫_𝕜‖ ^ 2 :=
        (hB.summable f).le_tsum i₀ fun _ _ ↦ sq_nonneg _
      _ ≤ B * ‖f‖ ^ 2 := hB.tsum_le f
      _ ≤ M ^ 2 * B := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg f) hf_le 2) hB.nonneg
  rw [inv_pow]; exact (inv_le_iff_one_le_mul₀' (sq_pos_of_pos hM)).mpr h1

/-- **Interpolation–Riesz equivalence**: assuming `scalarKer H x ≠ 0` on `Λ`, `B`-Bessel normalized
kernels, `0 < M`, and `M⁻¹ ^ 2 ≤ B`, `Λ` is `M`-interpolating iff `(normKerFun H x)_{x ∈ Λ}` is an
`(M⁻¹ ^ 2, B)`-Riesz sequence. -/
theorem isInterpolatingSet_iff_isRieszSequence {Λ : Set X} {M B : ℝ}
    (hΛ : ∀ x ∈ Λ, scalarKer H x ≠ 0)
    (hB : InnerProductSpace.IsBesselFamily 𝕜 (fun x : Λ ↦ normKerFun H x) B)
    (hM : 0 < M) (hMB : M⁻¹ ^ 2 ≤ B) :
    IsInterpolatingSet H Λ M ↔
      InnerProductSpace.IsRieszSequence 𝕜 (fun x : Λ ↦ normKerFun H x) (M⁻¹ ^ 2) B := by
  rw [isInterpolatingSet_iff,
    InnerProductSpace.isRieszSequence_iff_bessel_and_moment (by positivity) hMB]
  have hnorm_iff : ∀ (c : lp (fun _ : Λ ↦ 𝕜) 2) (f : H),
      ‖f‖ ≤ M * ‖c‖ ↔ ‖f‖ ^ 2 ≤ (M⁻¹ ^ 2)⁻¹ * ‖c‖ ^ 2 := fun c f ↦ by
    rw [inv_pow, inv_inv, ← mul_pow, sq_le_sq₀ (norm_nonneg f) (by positivity)]
  refine ⟨fun ⟨_, _, hc⟩ ↦ ⟨hB, fun c ↦ ?_⟩, fun ⟨_, hc⟩ ↦ ⟨hM, hΛ, fun c ↦ ?_⟩⟩
  · obtain ⟨f, hfeq, hfn⟩ := hc c
    exact ⟨f, fun x ↦ by rw [inner_normKerFun_left, hfeq x], (hnorm_iff c f).mp hfn⟩
  · obtain ⟨f, hfeq, hfn⟩ := hc c
    exact ⟨f, fun x ↦ by rw [← inner_normKerFun_left, hfeq x], (hnorm_iff c f).mpr hfn⟩

/-- Any nonempty `M`-interpolating set satisfies `1 ≤ M`. -/
theorem IsInterpolatingSet.one_le {Λ : Set X} {M : ℝ} (hi : IsInterpolatingSet H Λ M)
    (hΛne : Λ.Nonempty) : 1 ≤ M := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΛne
  let i₀ : Λ := ⟨x₀, hx₀⟩
  let c : lp (fun _ : Λ ↦ 𝕜) 2 := lp.single 2 i₀ 1
  obtain ⟨_, hker, hint⟩ := hi
  obtain ⟨f, hf_eq, hf_norm⟩ := hint c
  have hval : ⟪normKerFun H x₀, f⟫_𝕜 = 1 := by rw [inner_normKerFun_left, hf_eq i₀]; simp [c]
  calc (1 : ℝ) = ‖⟪normKerFun H x₀, f⟫_𝕜‖ := by simp [hval]
    _ ≤ ‖normKerFun H x₀‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖f‖ := by rw [norm_normKerFun (hker x₀ hx₀), one_mul]
    _ ≤ M := by simpa [c] using hf_norm

/-- **Universal off-diagonal kernel separation**: for distinct points `x, y ∈ Λ` of an
`M`-interpolating set `Λ`, `M⁻¹ ^ 2 ≤ 1 - ‖⟪normKerFun H x, normKerFun H y⟫_𝕜‖ ^ 2`. -/
theorem IsInterpolatingSet.inv_sq_le_one_sub_norm_inner_sq {Λ : Set X} {M : ℝ}
    (hi : IsInterpolatingSet H Λ M) {x y : X} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    M⁻¹ ^ 2 ≤ 1 - ‖⟪normKerFun H x, normKerFun H y⟫_𝕜‖ ^ 2 := by
  classical
  obtain ⟨hM, hker, hint⟩ := hi
  let ix : Λ := ⟨x, hx⟩; let iy : Λ := ⟨y, hy⟩
  have hixy : iy ≠ ix := fun h ↦ hxy (congrArg Subtype.val h).symm
  let c : lp (fun _ : Λ ↦ 𝕜) 2 := lp.single 2 ix 1
  obtain ⟨f, hf_eq, hf_norm⟩ := hint c
  have hf_le : ‖f‖ ≤ M := by simpa [c] using hf_norm
  set kx := normKerFun H x; set ky := normKerFun H y
  have hkx : ‖kx‖ = 1 := norm_normKerFun (hker x hx)
  have hky : ‖ky‖ = 1 := norm_normKerFun (hker y hy)
  have hfx : ⟪kx, f⟫_𝕜 = 1 := by rw [inner_normKerFun_left, hf_eq ix]; simp [c]
  have hfy : ⟪ky, f⟫_𝕜 = 0 := by
    rw [inner_normKerFun_left, hf_eq iy]; simp [c, Pi.single_eq_of_ne hixy]
  let u := kx - ⟪ky, kx⟫_𝕜 • ky
  have huf : ⟪u, f⟫_𝕜 = 1 := by simp [u, inner_sub_left, inner_smul_left, hfx, hfy]
  have horth : ⟪u, ⟪ky, kx⟫_𝕜 • ky⟫_𝕜 = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hky]
    simp [inner_conj_symm]
  have hu_sq : ‖u‖ ^ 2 = 1 - ‖⟪kx, ky⟫_𝕜‖ ^ 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (⟪ky, kx⟫_𝕜 • ky) horth
    rw [sub_add_cancel] at hpyth
    simp only [← sq, hkx, one_pow, norm_smul, hky, mul_one, norm_inner_symm (𝕜 := 𝕜) ky kx] at hpyth
    linarith
  have h1 : 1 ≤ M ^ 2 * (1 - ‖⟪kx, ky⟫_𝕜‖ ^ 2) := by
    calc (1 : ℝ) = ‖⟪u, f⟫_𝕜‖ ^ 2 := by simp [huf]
      _ ≤ (‖u‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u f) 2
      _ = ‖u‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖u‖ ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg f) hf_le 2) (sq_nonneg ‖u‖)
      _ = M ^ 2 * (1 - ‖⟪kx, ky⟫_𝕜‖ ^ 2) := by rw [hu_sq, mul_comm]
  rw [inv_pow]; exact (inv_le_iff_one_le_mul₀' (sq_pos_of_pos hM)).mpr h1

/-- Off-diagonal kernel bound `‖⟪normKerFun H x, normKerFun H y⟫_𝕜‖ ^ 2 ≤ 1 - M⁻¹ ^ 2`. -/
theorem IsInterpolatingSet.norm_inner_sq_le_one_sub_inv_sq {Λ : Set X} {M : ℝ}
    (hi : IsInterpolatingSet H Λ M) {x y : X} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    ‖⟪normKerFun H x, normKerFun H y⟫_𝕜‖ ^ 2 ≤ 1 - M⁻¹ ^ 2 := by
  linarith [hi.inv_sq_le_one_sub_norm_inner_sq hx hy hxy]

end ScalarKernel

/-! ### Non-vacuity witnesses for scalar RKHS sampling and interpolation -/

section RKHSWitnesses

/-- Non-vacuity witness on the nontrivial scalar RKHS
`RKHS.OfKernel (RKHS.outerKernel ℂ (fun _ : Fin 2 ↦ (1 : ℂ)))` separating sampling and
interpolating subsets. -/
theorem exists_sampling_and_interpolating_witness_finTwo :
    let H1 := RKHS.OfKernel (RKHS.outerKernel ℂ (fun _ : Fin 2 ↦ (1 : ℂ)))
    Nontrivial H1 ∧ IsSamplingSet H1 {0} 1 1 ∧ IsInterpolatingSet H1 {0} 1 ∧
      (∀ M : ℝ, ¬ IsInterpolatingSet H1 Set.univ M) ∧
      (∀ A B : ℝ, ¬ IsSamplingSet H1 ∅ A B) := by
  intro H1
  have hker_inner : ∀ i j : Fin 2, ⟪scalarKer H1 i, scalarKer H1 j⟫_ℂ = 1 := fun i j ↦ by
    rw [inner_scalarKer_left, scalarKer_apply, RKHS.OfKernel.kernel_ofKernel]; simp
  have hker_norm : ∀ i : Fin 2, ‖scalarKer H1 i‖ = 1 := fun i ↦ by
    have hsq : ‖scalarKer H1 i‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hker_inner i i]; simp
    nlinarith [norm_nonneg (scalarKer H1 i)]
  have hker_ne : ∀ i : Fin 2, scalarKer H1 i ≠ 0 := fun i h0 ↦ by
    have := hker_norm i; simp [h0] at this
  have hker_eq : scalarKer H1 1 = scalarKer H1 0 := by
    have hsub : ‖scalarKer H1 1 - scalarKer H1 0‖ ^ 2 = 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        hker_inner, hker_inner, hker_inner, hker_inner]; simp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  have hortho : Orthonormal ℂ (fun x : ({0} : Set (Fin 2)) ↦ normKerFun H1 x) :=
    ⟨fun x ↦ norm_normKerFun (hker_ne x), fun x y hxy ↦
      (hxy (Subtype.ext ((Set.mem_singleton_iff.mp x.property).trans
        (Set.mem_singleton_iff.mp y.property).symm))).elim⟩
  let hb : HilbertBasis ({0} : Set (Fin 2)) ℂ H1 :=
    HilbertBasis.mkOfOrthogonalEqBot hortho <| (Submodule.eq_bot_iff _).mpr fun f hf ↦ by
      have hf0 : f 0 = 0 := by
        have hm : normKerFun H1 0 ∈ Submodule.span ℂ
            (Set.range fun x : ({0} : Set (Fin 2)) ↦ normKerFun H1 x) :=
          Submodule.subset_span ⟨⟨0, rfl⟩, rfl⟩
        have hz := hf (normKerFun H1 0) hm
        simpa [hker_norm 0] using hz
      have hf_zero : ∀ i : Fin 2, f i = 0 := by
        intro i; fin_cases i
        · exact hf0
        · change f 1 = 0; rw [← inner_scalarKer_left 1 f, hker_eq, inner_scalarKer_left]; exact hf0
      exact RKHS.ext fun i ↦ by simp [hf_zero i]
  have hcoe : ((hb : HilbertBasis ({0} : Set (Fin 2)) ℂ H1) : ({0} : Set (Fin 2)) → H1) =
      fun x : ({0} : Set (Fin 2)) ↦ normKerFun H1 (x : Fin 2) :=
    HilbertBasis.coe_mkOfOrthogonalEqBot hortho _
  have hframe : InnerProductSpace.IsHilbertFrame ℂ
      (fun x : ({0} : Set (Fin 2)) ↦ normKerFun H1 x) 1 1 :=
    hcoe ▸ InnerProductSpace.isParsevalFrame_iff.mp hb.isParsevalFrame
  have hriesz : InnerProductSpace.IsRieszSequence ℂ
      (fun x : ({0} : Set (Fin 2)) ↦ normKerFun H1 x) 1 1 :=
    hcoe ▸ (InnerProductSpace.isRieszBasis_iff.mp hb.isRieszBasis).1
  refine ⟨⟨⟨scalarKer H1 0, 0, hker_ne 0⟩⟩,
    (isSamplingSet_iff_isHilbertFrame (fun x _ ↦ hker_ne x)).mpr hframe,
    (isInterpolatingSet_iff_isRieszSequence (fun x _ ↦ hker_ne x) hframe.isBesselFamily
      zero_lt_one (by norm_num)).mpr (by simpa using hriesz), fun M hi ↦ ?_, fun A B hs ↦ ?_⟩
  · have hsep := hi.inv_sq_le_one_sub_norm_inner_sq (Set.mem_univ (0 : Fin 2))
      (Set.mem_univ (1 : Fin 2)) (by decide)
    have h1 : ‖⟪normKerFun H1 0, normKerFun H1 1⟫_ℂ‖ ^ 2 = 1 := by
      simp [normKerFun_eq_smul, hker_norm, hker_inner]
    rw [h1, sub_self] at hsep; linarith [show 0 < M⁻¹ ^ 2 by positivity [hi.1]]
  · have hle := (hs.2.2.2 (scalarKer H1 0)).2.1
    simp only [tsum_empty, hker_norm 0, one_pow, mul_one] at hle; linarith [hs.1]

end RKHSWitnesses

end RKHS
