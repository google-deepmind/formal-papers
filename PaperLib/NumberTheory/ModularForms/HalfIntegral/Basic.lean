module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Half-Integral Weight Modular Forms

Foundational theory of Shimura's half-integral weight cusp forms $S_{k+1/2}(\Gamma_0(4N))$ on the
upper half-plane $\mathbb{H}$ (Shimura 1973, pp. 442–447).

## Main declarations

- `PaperLib.HalfIntegralModular.shimuraEps`, `PaperLib.HalfIntegralModular.shimuraJ`:
  Shimura's multiplier $\epsilon_d$ and automorphy factor
  $j(\gamma, z) = (c/d)\,\epsilon_d^{-1}\,(cz+d)^{1/2}$.
- `PaperLib.HalfIntegralModular.cpow_add_half_eq_pow_mul`,
  `PaperLib.HalfIntegralModular.cpow_half_pow_two_mul_add_one`,
  `PaperLib.HalfIntegralModular.norm_cpow_add_half`: half-integer complex power identities.
- `PaperLib.HalfIntegralModular.MetaplecticElem`, `PaperLib.HalfIntegralModular.halfSlash`,
  `PaperLib.HalfIntegralModular.metaplecticOfSL`: the metaplectic cover
  $\widetilde{\mathrm{GL}}_2^+(\mathbb{R})$, weight-$(k + 1/2)$ slash action, and
  $\mathrm{SL}_2(\mathbb{Z})$ lift.
- `PaperLib.HalfIntegralModular.HalfIntegralCuspForm`: bundled space $S_{k+1/2}(\Gamma_0(4N))$ with
  `AddCommGroup`, `Module ℂ`, Fourier coefficients `coeff`, width-$8N$ cusp $q$-expansions
  (`exists_cusp_qExpansion`), and Petersson / mean-square / Hecke bounds
  (`exists_uniform_bound`, `exists_sum_sq_coeff_bound`, `exists_coeff_bound`).

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup Topology UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Pointwise Real

namespace PaperLib.HalfIntegralModular

/-! ### 1. Shimura multiplier, Kronecker symbol helpers, and half-integer powers -/

/-- Shimura's multiplier $\epsilon_d$ on integers: `1` when $d \equiv 1 \pmod 4$,
`Complex.I` when $d \equiv 3 \pmod 4$, and `0` when $d$ is even. -/
@[expose] def shimuraEps (d : ℤ) : ℂ :=
  if d % 4 = 1 then 1 else if d % 4 = 3 then Complex.I else 0

/-- Definitional equation for `shimuraEps`. -/
lemma shimuraEps_def (d : ℤ) :
    shimuraEps d = if d % 4 = 1 then 1 else if d % 4 = 3 then Complex.I else 0 := rfl

@[simp] lemma shimuraEps_of_emod_four_eq_one {d : ℤ} (hd : d % 4 = 1) : shimuraEps d = 1 := by
  simp [shimuraEps_def, hd]

@[simp] lemma shimuraEps_of_emod_four_eq_three {d : ℤ} (hd : d % 4 = 3) :
    shimuraEps d = Complex.I := by simp [shimuraEps_def, hd]

@[simp] lemma shimuraEps_of_even {d : ℤ} (hd : Even d) : shimuraEps d = 0 := by
  obtain ⟨k, rfl⟩ := hd; rw [shimuraEps_def]; split_ifs <;> first | exfalso; omega | rfl

@[simp, grind =] lemma shimuraEps_one : shimuraEps 1 = 1 :=
  shimuraEps_of_emod_four_eq_one (by decide)

@[simp, grind =] lemma shimuraEps_neg_one : shimuraEps (-1) = Complex.I :=
  shimuraEps_of_emod_four_eq_three (by decide)

private lemma odd_emod_four_eq_one_or_three {d : ℤ} (hd : Odd d) : d % 4 = 1 ∨ d % 4 = 3 := by
  rw [Int.odd_iff] at hd; omega

/-- For odd $d$, $\lVert \epsilon_d \rVert = 1$. -/
lemma norm_shimuraEps_of_odd {d : ℤ} (hd : Odd d) : ‖shimuraEps d‖ = 1 := by
  rcases odd_emod_four_eq_one_or_three hd with h | h <;> simp [h]

/-- For odd $d$, $\epsilon_d \neq 0$. -/
lemma shimuraEps_ne_zero_of_odd {d : ℤ} (hd : Odd d) : shimuraEps d ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_shimuraEps_of_odd hd]; exact one_ne_zero

/-- For odd $d$, $\epsilon_d^2 = 1$ if $d \equiv 1 \pmod 4$ and `-1` if $d \equiv 3 \pmod 4$. -/
lemma shimuraEps_sq_of_odd {d : ℤ} (hd : Odd d) :
    shimuraEps d ^ 2 = if d % 4 = 1 then 1 else -1 := by
  rcases odd_emod_four_eq_one_or_three hd with h | h <;> simp [h]

/-- For odd $d$, $\epsilon_{-d} = i \epsilon_d^{-1}$. -/
lemma shimuraEps_neg_of_odd {d : ℤ} (hd : Odd d) :
    shimuraEps (-d) = Complex.I * (shimuraEps d)⁻¹ := by
  rcases odd_emod_four_eq_one_or_three hd with h | h
  · simp [h, show (-d) % 4 = 3 by omega]
  · simp [h, show (-d) % 4 = 1 by omega]

private lemma mem_gamma0_iff (N : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma mem_gamma0_of_dvd {M N : ℕ} (h : M ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) : γ ∈ CongruenceSubgroup.Gamma0 M :=
  (mem_gamma0_iff M γ).mpr ((Int.natCast_dvd_natCast.mpr h).trans ((mem_gamma0_iff N γ).mp hγ))

private lemma sl_det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe; rwa [Matrix.det_fin_two] at h

private lemma odd_of_mul_sub_even_eq_one (a b c : ℤ) (h : a * b - 2 * c = 1) : Odd b := by
  rw [Int.odd_iff]
  have hm := congrArg (· % 2) (show a * b = 1 + 2 * c by linear_combination h)
  rw [Int.mul_emod] at hm; rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp_all

/-- For $\gamma \in \Gamma_0(4)$, the lower-right entry $\gamma_{1,1}$ is odd. -/
lemma odd_apply_one_one_of_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    Odd (γ 1 1) := by
  obtain ⟨k, hk⟩ := (mem_gamma0_iff 4 γ).mp hγ
  have hdet := sl_det_eq_one γ; rw [hk] at hdet
  exact odd_of_mul_sub_even_eq_one (γ 0 0) (γ 1 1) (2 * γ 0 1 * k)
    (by push_cast at hdet; linear_combination hdet)

private lemma kroneckerSym_sq_eq_one_of_sl (δ : SL(2, ℤ)) :
    (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) ^ 2 = 1 := by
  have hcop : (δ 1 0).gcd (δ 1 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-δ 0 1, δ 0 0, by linear_combination sl_det_eq_one δ⟩
  rcases TauCeti.kroneckerSym_trichotomy (δ 1 0) (δ 1 1) with h | h | h
  · exact absurd (TauCeti.kroneckerSym_eq_zero_iff.mp h) (not_not.mpr hcop)
  · simp [h]
  · simp [h]

/-- For $\gamma \in \Gamma_0(4)$, the Kronecker symbol $(\gamma_{1,0} / \gamma_{1,1})$ has complex
norm `1` and $\gamma_{1,1}$ is odd. -/
lemma norm_kroneckerSym_of_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    ‖(TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ)‖ = 1 ∧ Odd (γ 1 1) := by
  refine ⟨?_, odd_apply_one_one_of_mem_gamma0 hγ⟩
  have hsq : ‖(TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, kroneckerSym_sq_eq_one_of_sl γ, norm_one]
  nlinarith [norm_nonneg (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ)]

/-- For $w \neq 0$ and $k \in \mathbb{Z}$, $w^{k + 1/2} = w^k w^{1/2}$. -/
lemma cpow_add_half_eq_pow_mul {w : ℂ} (hw : w ≠ 0) (k : ℤ) :
    w ^ ((k : ℂ) + 1 / 2) = w ^ k * w ^ (1 / 2 : ℂ) := by
  rw [Complex.cpow_add _ _ hw, Complex.cpow_intCast]

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw]; norm_num

/-- For $w \neq 0$ and $k \in \mathbb{N}$, $(w^{1/2})^{2k + 1} = w^{k + 1/2}$. -/
lemma cpow_half_pow_two_mul_add_one {w : ℂ} (hw : w ≠ 0) (k : ℕ) :
    (w ^ (1 / 2 : ℂ)) ^ (2 * k + 1) = w ^ ((k : ℂ) + 1 / 2) := by
  rw [pow_add, pow_mul, pow_one, cpow_half_sq hw, ← Complex.cpow_natCast,
    ← Complex.cpow_add _ _ hw]

private lemma norm_cpow_of_im_zero {w s : ℂ} (hw : w ≠ 0) (hs : s.im = 0) :
    ‖w ^ s‖ = ‖w‖ ^ s.re := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, hs, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

/-- For $w \neq 0$ and $k \in \mathbb{Z}$,
$\lVert w^{k + 1/2} \rVert = \lVert w \rVert^{k + 1/2}$. -/
lemma norm_cpow_add_half {w : ℂ} (hw : w ≠ 0) (k : ℤ) :
    ‖w ^ ((k : ℂ) + 1 / 2)‖ = ‖w‖ ^ ((k : ℝ) + 1 / 2) := by
  rw [norm_cpow_of_im_zero hw (by simp)]; simp

private lemma cpow_half_neg_one : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show Real.pi * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp

private lemma cpow_half_eq_of_sq_of_re_pos {z w : ℂ} (hsq : w ^ 2 = z) (hre : 0 < w.re) :
    z ^ (1 / 2 : ℂ) = w := by rw [← hsq, one_div]; exact Complex.sq_cpow_two_inv hre

private lemma arg_mem_Ioo_of_im_pos {w : ℂ} (hw : 0 < w.im) : w.arg ∈ Set.Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le)
      fun e ↦ by have := Complex.arg_eq_zero_iff.mp e.symm; linarith,
    Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')⟩

private lemma arg_mem_Ioo_of_im_neg {w : ℂ} (hw : w.im < 0) : w.arg ∈ Set.Ioo (-Real.pi) 0 :=
  ⟨Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.mpr hw⟩

/-- Shimura's half-integral weight automorphy factor
$j(\gamma, z) = (c/d)\,\epsilon_d^{-1}\,(cz + d)^{1/2}$ for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$
and $z \in \mathbb{H}$. -/
@[expose] noncomputable def shimuraJ (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * (shimuraEps (γ 1 1))⁻¹ *
    (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)

/-- Definitional equation for `shimuraJ`. -/
lemma shimuraJ_def (γ : SL(2, ℤ)) (z : ℍ) :
    shimuraJ γ z = (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * (shimuraEps (γ 1 1))⁻¹ *
      (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ) := rfl

@[simp, grind =] lemma shimuraJ_one (z : ℍ) : shimuraJ 1 z = 1 := by simp [shimuraJ_def]

@[simp, grind =] lemma shimuraJ_T (z : ℍ) : shimuraJ ModularGroup.T z = 1 := by
  have h10 : ModularGroup.T 1 0 = 0 := rfl; have h11 : ModularGroup.T 1 1 = 1 := rfl
  rw [shimuraJ_def, ModularGroup.denom_apply, h10, h11]; simp

@[simp, grind =] lemma shimuraJ_neg_one (z : ℍ) : shimuraJ (-1) z = 1 := by
  have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) z = -1 := by simp [UpperHalfPlane.denom]
  rw [shimuraJ_def, hden, cpow_half_neg_one]; simp

/-- For $\gamma \in \Gamma_0(4)$, $\lVert j(\gamma, z) \rVert = \lVert cz + d \rVert^{1/2}$. -/
lemma norm_shimuraJ_of_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (z : ℍ) : ‖shimuraJ γ z‖ = ‖UpperHalfPlane.denom γ z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨hkron, hodd⟩ := norm_kroneckerSym_of_gamma0 hγ
  rw [shimuraJ_def, norm_mul, norm_mul, hkron, one_mul, norm_inv, norm_shimuraEps_of_odd hodd,
    inv_one, one_mul, norm_cpow_of_im_zero (UpperHalfPlane.denom_ne_zero γ z) (by simp)]; simp

/-- For $\gamma \in \Gamma_0(4)$, $j(\gamma, z) \neq 0$. -/
lemma shimuraJ_ne_zero_of_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (z : ℍ) : shimuraJ γ z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_shimuraJ_of_mem_gamma0 hγ]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ z)) _).ne'

/-- Expansion of $j(\gamma, z)^{2k+1}$ into arithmetic multiplier times $(cz+d)^{k + 1/2}$. -/
lemma shimuraJ_pow_two_mul_add_one (γ : SL(2, ℤ)) (z : ℍ) (k : ℕ) :
    shimuraJ γ z ^ (2 * k + 1) =
      ((TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * (shimuraEps (γ 1 1))⁻¹) ^ (2 * k + 1) *
        (UpperHalfPlane.denom γ z) ^ ((k : ℂ) + 1 / 2) := by
  rw [shimuraJ_def, mul_pow, cpow_half_pow_two_mul_add_one (UpperHalfPlane.denom_ne_zero γ z) k]

/-! ### 2. Metaplectic elements and half-integral slash action -/

private lemma mapGL_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ • z = γ • z := rfl

private lemma denom_mapGL_eq (γ : SL(2, ℤ)) (w : ℂ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) w = UpperHalfPlane.denom γ w := by
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma gl_denom_mul {g₁ g₂ : GL (Fin 2) ℝ} (hg₂ : 0 < g₂.val.det) (z : ℍ) :
    UpperHalfPlane.denom (g₁ * g₂) z =
      UpperHalfPlane.denom g₁ ((g₂ • z : ℍ) : ℂ) * UpperHalfPlane.denom g₂ z := by
  have h := UpperHalfPlane.denom_cocycle_σ g₁ g₂ z
  have hσ : UpperHalfPlane.σ g₂ = ContinuousAlgEquiv.refl ℝ ℂ := by simp [UpperHalfPlane.σ, hg₂]
  rwa [hσ, ContinuousAlgEquiv.refl_apply] at h

private lemma sl_denom_mul (γ₁ γ₂ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (γ₁ * γ₂ : SL(2, ℤ)) z =
      UpperHalfPlane.denom γ₁ ((γ₂ • z : ℍ) : ℂ) * UpperHalfPlane.denom γ₂ z := by
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ₂).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
    exact one_pos
  rw [← denom_mapGL_eq (γ₁ * γ₂) z, map_mul, gl_denom_mul hdet z,
    denom_mapGL_eq, denom_mapGL_eq, mapGL_smul_eq]

/-- An element of the metaplectic cover $\widetilde{\mathrm{GL}}_2^+(\mathbb{R})$: a matrix
`mat` of positive determinant paired with a holomorphic square root `factor` satisfying
`factor z ^ 2 = tau * (det mat)^(-1/2) * denom mat z` for a unit-modulus scalar `tau`. -/
@[ext]
structure MetaplecticElem where
  /-- Underlying matrix in $\mathrm{GL}_2(\mathbb{R})$. -/
  mat : GL (Fin 2) ℝ
  /-- Positivity of the determinant, placing `mat` in $\mathrm{GL}_2^+(\mathbb{R})$. -/
  det_pos : 0 < mat.val.det
  /-- Chosen holomorphic square-root automorphy factor on $\mathbb{H}$. -/
  factor : ℍ → ℂ
  /-- Holomorphy of `factor` on the upper half-plane $\mathbb{H}$. -/
  holo : MDiff factor
  /-- Unit-modulus scalar twisting the square of `factor`. -/
  tau : ℂ
  /-- Unit-modulus condition $\lVert \tau \rVert = 1$. -/
  norm_tau : ‖tau‖ = 1
  /-- Defining square relation $\phi(z)^2 = \tau (\det \alpha)^{-1/2} \mathrm{denom}(\alpha, z)$. -/
  sq_eq : ∀ z : ℍ, factor z ^ 2 =
    tau * ((mat.val.det : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * UpperHalfPlane.denom mat z

namespace MetaplecticElem

/-- The scalar `ξ.tau` of a metaplectic element is nonzero. -/
lemma tau_ne_zero (ξ : MetaplecticElem) : ξ.tau ≠ 0 := by
  rw [← norm_ne_zero_iff, ξ.norm_tau]; exact one_ne_zero

/-- The automorphy factor `ξ.factor z` is nowhere vanishing on `ℍ`. -/
lemma factor_ne_zero (ξ : MetaplecticElem) (z : ℍ) : ξ.factor z ≠ 0 := by
  intro h0; have hsq := ξ.sq_eq z; rw [h0, zero_pow two_ne_zero] at hsq
  have hpow0 : ((ξ.mat.val.det : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (Complex.ofReal_ne_zero.mpr ξ.det_pos.ne')
  exact mul_ne_zero (mul_ne_zero ξ.tau_ne_zero hpow0)
    (UpperHalfPlane.denom_ne_zero ξ.mat z) hsq.symm

/-- Norm of the metaplectic automorphy factor:
$\lVert \phi(z) \rVert = (\det \alpha)^{-1/4} \lVert \mathrm{denom}(\alpha, z) \rVert^{1/2}$. -/
lemma norm_factor (ξ : MetaplecticElem) (z : ℍ) :
    ‖ξ.factor z‖ =
      ξ.mat.val.det ^ (-(1 / 4 : ℝ)) * ‖UpperHalfPlane.denom ξ.mat z‖ ^ (1 / 2 : ℝ) := by
  have hdet0 : ((ξ.mat.val.det : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ξ.det_pos.ne'
  have hsq : ‖ξ.factor z‖ ^ 2 =
      ξ.mat.val.det ^ (-(1 / 2 : ℝ)) * ‖UpperHalfPlane.denom ξ.mat z‖ := by
    have := congrArg norm (ξ.sq_eq z)
    rw [norm_pow, norm_mul, norm_mul, ξ.norm_tau, one_mul,
      norm_cpow_of_im_zero hdet0 (by simp)] at this
    simpa [Real.norm_of_nonneg ξ.det_pos.le] using this
  have hpos : 0 ≤ ξ.mat.val.det ^ (-(1 / 4 : ℝ)) * ‖UpperHalfPlane.denom ξ.mat z‖ ^ (1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg ξ.det_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hpos, hsq]
  congr 1; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ξ.det_pos.le,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num

/-- Identity element of the metaplectic cover $\widetilde{\mathrm{GL}}_2^+(\mathbb{R})$. -/
noncomputable instance instOne : One MetaplecticElem where
  one := ⟨1, by simp, fun _ ↦ 1, mdifferentiable_const, 1, norm_one,
    fun z ↦ by simp [UpperHalfPlane.denom]⟩

@[simp, grind =] lemma one_mat : (1 : MetaplecticElem).mat = 1 := rfl

@[simp, grind =] lemma one_factor (z : ℍ) : (1 : MetaplecticElem).factor z = 1 := rfl

@[simp, grind =] lemma one_tau : (1 : MetaplecticElem).tau = 1 := rfl

/-- Cocycle multiplication on the metaplectic cover $\widetilde{\mathrm{GL}}_2^+(\mathbb{R})$. -/
noncomputable instance instMul : Mul MetaplecticElem where
  mul ξ₁ ξ₂ :=
    { mat := ξ₁.mat * ξ₂.mat
      det_pos := by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]; exact mul_pos ξ₁.det_pos ξ₂.det_pos
      factor := fun z ↦ ξ₁.factor (ξ₂.mat • z) * ξ₂.factor z
      holo := (ξ₁.holo.comp (UpperHalfPlane.mdifferentiable_smul ξ₂.det_pos)).mul ξ₂.holo
      tau := ξ₁.tau * ξ₂.tau
      norm_tau := by rw [norm_mul, ξ₁.norm_tau, ξ₂.norm_tau, mul_one]
      sq_eq := fun z ↦ by
        rw [mul_pow, ξ₁.sq_eq (ξ₂.mat • z), ξ₂.sq_eq z, gl_denom_mul ξ₂.det_pos z,
          show (((ξ₁.mat * ξ₂.mat).val.det : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) =
            ((ξ₁.mat.val.det : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
              ((ξ₂.mat.val.det : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) by
            rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, Complex.ofReal_mul,
              Complex.ofReal_mul_cpow ξ₁.det_pos.le]]; ring }

@[simp, grind =] lemma mul_mat (ξ₁ ξ₂ : MetaplecticElem) : (ξ₁ * ξ₂).mat = ξ₁.mat * ξ₂.mat := rfl

@[simp, grind =] lemma mul_factor (ξ₁ ξ₂ : MetaplecticElem) (z : ℍ) :
    (ξ₁ * ξ₂).factor z = ξ₁.factor (ξ₂.mat • z) * ξ₂.factor z := rfl

@[simp, grind =] lemma mul_tau (ξ₁ ξ₂ : MetaplecticElem) : (ξ₁ * ξ₂).tau = ξ₁.tau * ξ₂.tau := rfl

/-- Two metaplectic elements with equal underlying matrix and automorphy factor are equal. -/
lemma ext_of_mat_factor {ξ₁ ξ₂ : MetaplecticElem}
    (hm : ξ₁.mat = ξ₂.mat) (hf : ξ₁.factor = ξ₂.factor) : ξ₁ = ξ₂ := by
  refine MetaplecticElem.ext hm hf ?_
  have h1 := ξ₁.sq_eq UpperHalfPlane.I; have h2 := ξ₂.sq_eq UpperHalfPlane.I
  rw [hf, hm] at h1; rw [h1, mul_assoc, mul_assoc] at h2
  have hpow0 : ((ξ₂.mat.val.det : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (Complex.ofReal_ne_zero.mpr ξ₂.det_pos.ne')
  exact mul_right_cancel₀ (mul_ne_zero hpow0 (UpperHalfPlane.denom_ne_zero _ _)) h2

/-- Monoid structure on the metaplectic cover $\widetilde{\mathrm{GL}}_2^+(\mathbb{R})$. -/
noncomputable instance instMonoid : Monoid MetaplecticElem where
  mul_assoc _ _ _ := ext_of_mat_factor (mul_assoc _ _ _) (by ext z; simp [mul_smul, mul_assoc])
  one_mul _ := ext_of_mat_factor (one_mul _) (by ext z; simp)
  mul_one _ := ext_of_mat_factor (mul_one _) (by ext z; simp)

end MetaplecticElem

/-- Weight-$(k + 1/2)$ slash action of $\xi$ on $f : \mathbb{H} \to \mathbb{C}$:
`halfSlash k f ξ z = f (ξ.mat • z) * ξ.factor z ^ (-(2 * k + 1 : ℤ))`. -/
@[expose] noncomputable def halfSlash (k : ℕ) (f : ℍ → ℂ) (ξ : MetaplecticElem) (z : ℍ) : ℂ :=
  f (ξ.mat • z) * ξ.factor z ^ (-(2 * k + 1 : ℤ))

/-- Definitional equation for `halfSlash`. -/
lemma halfSlash_def (k : ℕ) (f : ℍ → ℂ) (ξ : MetaplecticElem) (z : ℍ) :
    halfSlash k f ξ z = f (ξ.mat • z) * ξ.factor z ^ (-(2 * k + 1 : ℤ)) := rfl

@[simp, grind =] lemma halfSlash_one (k : ℕ) (f : ℍ → ℂ) : halfSlash k f 1 = f := by
  ext z; simp [halfSlash_def]

/-- Right action compatibility of the weight-$(k + 1/2)$ slash operator under multiplication in
$\widetilde{\mathrm{GL}}_2^+(\mathbb{R})$. -/
lemma halfSlash_mul (k : ℕ) (f : ℍ → ℂ) (ξ₁ ξ₂ : MetaplecticElem) :
    halfSlash k f (ξ₁ * ξ₂) = halfSlash k (halfSlash k f ξ₁) ξ₂ := by
  ext z; simp only [halfSlash_def, MetaplecticElem.mul_mat, MetaplecticElem.mul_factor, mul_smul]
  rw [mul_zpow, mul_assoc]

@[simp, grind =] lemma halfSlash_add (k : ℕ) (f g : ℍ → ℂ) (ξ : MetaplecticElem) :
    halfSlash k (f + g) ξ = halfSlash k f ξ + halfSlash k g ξ := by
  ext z; simp [halfSlash_def, add_mul]

@[simp, grind =] lemma halfSlash_smul (k : ℕ) (c : ℂ) (f : ℍ → ℂ) (ξ : MetaplecticElem) :
    halfSlash k (c • f) ξ = c • halfSlash k f ξ := by ext z; simp [halfSlash_def, mul_assoc]

/-- The half-integral slash operator preserves holomorphy (`MDiff`). -/
lemma halfSlash_mdiff (k : ℕ) {f : ℍ → ℂ} (hf : MDiff f) (ξ : MetaplecticElem) :
    MDiff (halfSlash k f ξ) := by
  refine (hf.comp (UpperHalfPlane.mdifferentiable_smul ξ.det_pos)).mul fun z ↦ ?_
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  exact (UpperHalfPlane.mdifferentiableAt_iff.mp (ξ.holo z)).zpow
    (Or.inl (by simpa [UpperHalfPlane.ofComplex_apply] using ξ.factor_ne_zero z))

/-- Canonical lift of $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ to `MetaplecticElem` with factor
$(cz + d)^{1/2}$ and $\tau = 1$. -/
@[expose] noncomputable def metaplecticOfSL (γ : SL(2, ℤ)) : MetaplecticElem where
  mat := Matrix.SpecialLinearGroup.mapGL ℝ γ
  det_pos := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
    exact one_pos
  factor := fun z ↦ (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)
  holo := by
    by_cases hc : γ 1 0 = 0
    · rw [show (fun z : ℍ ↦ (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) =
        fun _ ↦ ((γ 1 1 : ℤ) : ℂ) ^ (1 / 2 : ℂ) from by ext z; simp [ModularGroup.denom_apply, hc]]
      exact mdifferentiable_const
    · intro z; rw [UpperHalfPlane.mdifferentiableAt_iff]
      have hmem : (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) ∈ Complex.slitPlane := Or.inr <| by
        rw [show ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)).im = (γ 1 0 : ℝ) * z.im by
          simp [Complex.add_im, Complex.mul_im]]
        exact mul_ne_zero (Int.cast_ne_zero.mpr hc) z.im_ne_zero
      have han : DifferentiableAt ℂ
          (fun w : ℂ ↦ ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) ^ (1 / 2 : ℂ)) (z : ℂ) :=
        (AnalyticAt.cpow ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
          analyticAt_const hmem).differentiableAt
      refine han.congr_of_eventuallyEq ?_
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw, ModularGroup.denom_apply]
  tau := 1
  norm_tau := norm_one
  sq_eq := fun z ↦ by
    have hdet : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det : ℝ) = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]; rfl
    rw [hdet, Complex.ofReal_one, Complex.one_cpow, one_mul, one_mul]
    exact cpow_half_sq (UpperHalfPlane.denom_ne_zero γ z)

@[simp, grind =] lemma metaplecticOfSL_mat (γ : SL(2, ℤ)) :
    (metaplecticOfSL γ).mat = Matrix.SpecialLinearGroup.mapGL ℝ γ := rfl

@[simp, grind =] lemma metaplecticOfSL_factor (γ : SL(2, ℤ)) (z : ℍ) :
    (metaplecticOfSL γ).factor z = (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ) := rfl

@[simp, grind =] lemma metaplecticOfSL_tau (γ : SL(2, ℤ)) : (metaplecticOfSL γ).tau = 1 := rfl

/-! ### 3. Half-integral weight cusp forms $S_{k+1/2}(\Gamma_0(4N))$ -/

/-- A cusp form of half-integral weight $k + 1/2$ for $\Gamma_0(4N)$. -/
structure HalfIntegralCuspForm (N k : ℕ) where
  /-- Underlying complex-valued function on the upper half-plane $\mathbb{H}$. -/
  toFun : ℍ → ℂ
  /-- Holomorphy of `toFun` on $\mathbb{H}$. -/
  holo' : MDiff toFun
  /-- Weight-$(k + 1/2)$ transformation law under $\Gamma_0(4N)$ with Shimura's multiplier. -/
  slash_eq' : ∀ γ ∈ CongruenceSubgroup.Gamma0 (4 * N), ∀ z : ℍ,
    toFun (γ • z) = shimuraJ γ z ^ (2 * k + 1) * toFun z
  /-- Vanishing of $f|_{k+1/2}\gamma$ as $\mathrm{im}\, z \to \infty$ at every cusp
  $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
  zero_at_cusps' : ∀ γ : SL(2, ℤ),
    Filter.Tendsto (fun z : ℍ ↦ halfSlash k toFun (metaplecticOfSL γ) z)
      UpperHalfPlane.atImInfty (𝓝 0)

namespace HalfIntegralCuspForm

/-- Function coercion on `HalfIntegralCuspForm N k`. -/
instance instFunLike {N k : ℕ} : FunLike (HalfIntegralCuspForm N k) ℍ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for half-integral weight cusp forms. -/
@[ext] lemma ext {N k : ℕ} {f g : HalfIntegralCuspForm N k} (h : ∀ z : ℍ, f z = g z) :
    f = g := DFunLike.ext f g h

/-- Every half-integral weight cusp form is holomorphic on $\mathbb{H}$. -/
lemma holo {N k : ℕ} (f : HalfIntegralCuspForm N k) : MDiff f := f.holo'

/-- Weight-$(k + 1/2)$ transformation equation of `f` under $\gamma \in \Gamma_0(4N)$. -/
lemma slash_eq {N k : ℕ} (f : HalfIntegralCuspForm N k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * N)) (z : ℍ) :
    f (γ • z) = shimuraJ γ z ^ (2 * k + 1) * f z := f.slash_eq' γ hγ z

/-- Vanishing of $f|_{k+1/2}\gamma$ at $i\infty$ for any $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
lemma zero_at_cusps {N k : ℕ} (f : HalfIntegralCuspForm N k) (γ : SL(2, ℤ)) :
    Filter.Tendsto (fun z : ℍ ↦ halfSlash k f (metaplecticOfSL γ) z)
      UpperHalfPlane.atImInfty (𝓝 0) := f.zero_at_cusps' γ

/-- The zero half-integral weight cusp form. -/
instance instZero {N k : ℕ} : Zero (HalfIntegralCuspForm N k) where
  zero := ⟨0, mdifferentiable_const, fun _ _ _ ↦ by simp, fun _ ↦ by simp [halfSlash_def]⟩

/-- `HalfIntegralCuspForm N k` is inhabited by `0`. -/
instance instInhabited {N k : ℕ} : Inhabited (HalfIntegralCuspForm N k) := ⟨0⟩

/-- Pointwise addition of half-integral weight cusp forms. -/
instance instAdd {N k : ℕ} : Add (HalfIntegralCuspForm N k) where
  add f g := ⟨f + g, f.holo.add g.holo,
    fun γ hγ z ↦ by simp only [Pi.add_apply, f.slash_eq hγ z, g.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_add] using (f.zero_at_cusps γ).add (g.zero_at_cusps γ)⟩

/-- Pointwise negation of half-integral weight cusp forms. -/
instance instNeg {N k : ℕ} : Neg (HalfIntegralCuspForm N k) where
  neg f := ⟨-f, f.holo.neg,
    fun γ hγ z ↦ by simp only [Pi.neg_apply, f.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_def] using (f.zero_at_cusps γ).neg⟩

/-- Pointwise subtraction of half-integral weight cusp forms. -/
instance instSub {N k : ℕ} : Sub (HalfIntegralCuspForm N k) where
  sub f g := ⟨f - g, f.holo.sub g.holo,
    fun γ hγ z ↦ by simp only [Pi.sub_apply, f.slash_eq hγ z, g.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_def, sub_mul] using (f.zero_at_cusps γ).sub (g.zero_at_cusps γ)⟩

/-- Pointwise complex scalar multiplication on half-integral weight cusp forms. -/
instance instSMulComplex {N k : ℕ} : SMul ℂ (HalfIntegralCuspForm N k) where
  smul c f := ⟨c • ⇑f, mdifferentiable_const.mul f.holo,
    fun γ hγ z ↦ by simp only [Pi.smul_apply, smul_eq_mul, f.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_smul] using tendsto_const_nhds.mul (f.zero_at_cusps γ)⟩

@[simp] lemma coe_zero {N k : ℕ} : ((0 : HalfIntegralCuspForm N k) : ℍ → ℂ) = 0 := rfl

@[simp, grind =] lemma zero_apply {N k : ℕ} (z : ℍ) : (0 : HalfIntegralCuspForm N k) z = 0 := rfl

@[simp] lemma coe_add {N k : ℕ} (f g : HalfIntegralCuspForm N k) :
    ((f + g : HalfIntegralCuspForm N k) : ℍ → ℂ) = f + g := rfl

@[simp, grind =] lemma add_apply {N k : ℕ} (f g : HalfIntegralCuspForm N k) (z : ℍ) :
    (f + g) z = f z + g z := rfl

@[simp] lemma coe_neg {N k : ℕ} (f : HalfIntegralCuspForm N k) :
    ((-f : HalfIntegralCuspForm N k) : ℍ → ℂ) = -f := rfl

@[simp, grind =] lemma neg_apply {N k : ℕ} (f : HalfIntegralCuspForm N k) (z : ℍ) :
    (-f) z = -f z := rfl

@[simp] lemma coe_sub {N k : ℕ} (f g : HalfIntegralCuspForm N k) :
    ((f - g : HalfIntegralCuspForm N k) : ℍ → ℂ) = f - g := rfl

@[simp, grind =] lemma sub_apply {N k : ℕ} (f g : HalfIntegralCuspForm N k) (z : ℍ) :
    (f - g) z = f z - g z := rfl

@[simp] lemma coe_smul {N k : ℕ} (c : ℂ) (f : HalfIntegralCuspForm N k) :
    ((c • f : HalfIntegralCuspForm N k) : ℍ → ℂ) = c • ⇑f := rfl

@[simp, grind =] lemma smul_apply {N k : ℕ} (c : ℂ) (f : HalfIntegralCuspForm N k) (z : ℍ) :
    (c • f) z = c * f z := rfl

/-- Additive abelian group structure on $S_{k+1/2}(\Gamma_0(4N))$. -/
instance instAddCommGroup {N k : ℕ} : AddCommGroup (HalfIntegralCuspForm N k) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _; add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- Complex vector space structure on $S_{k+1/2}(\Gamma_0(4N))$. -/
instance instModule {N k : ℕ} : Module ℂ (HalfIntegralCuspForm N k) where
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _

/-! #### Periodicity at $\infty$ and Fourier expansion -/

/-- Any half-integral cusp form is `1`-periodic on $\mathbb{H}$: $f(z + 1) = f(z)$. -/
lemma periodic_one {N k : ℕ} (f : HalfIntegralCuspForm N k) (z : ℍ) :
    f ((1 : ℝ) +ᵥ z) = f z := by
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 (4 * N) := by
    rw [mem_gamma0_iff]; simp [ModularGroup.T]
  have h := f.slash_eq hT z; rwa [UpperHalfPlane.modular_T_smul, shimuraJ_T, one_pow, one_mul] at h

private lemma periodic_comp_ofComplex_of_vadd {g : ℍ → ℂ} {h : ℝ}
    (hg : ∀ z : ℍ, g (h +ᵥ z) = g z) : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) h := by
  intro w; by_cases hw : 0 < w.im
  · have hw' : 0 < (w + h).im := by simpa using hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw']
    rw [show (⟨w + h, hw'⟩ : ℍ) = h +ᵥ ⟨w, hw⟩ from by ext; simp [add_comm], hg]
  · have hw' : (w + h).im ≤ 0 := by simpa using not_lt.mp hw
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hw']

/-- `f ∘ UpperHalfPlane.ofComplex` has period `1`. -/
lemma periodic_comp_ofComplex {N k : ℕ} (f : HalfIntegralCuspForm N k) :
    Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 :=
  periodic_comp_ofComplex_of_vadd f.periodic_one

/-- `f` tends to `0` at $i\infty$. -/
lemma zero_at_imInfty {N k : ℕ} (f : HalfIntegralCuspForm N k) :
    UpperHalfPlane.IsZeroAtImInfty f := by
  simpa [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, halfSlash_def] using f.zero_at_cusps 1

/-- The $n$-th Fourier coefficient of `f : HalfIntegralCuspForm N k` at the cusp $\infty$. -/
@[expose] noncomputable def coeff {N k : ℕ} (f : HalfIntegralCuspForm N k) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 f).coeff n

/-- Definitional equation for `HalfIntegralCuspForm.coeff`. -/
lemma coeff_def {N k : ℕ} (f : HalfIntegralCuspForm N k) (n : ℕ) :
    f.coeff n = (UpperHalfPlane.qExpansion 1 f).coeff n := rfl

private lemma analyticAt_cuspFunction {N k : ℕ} (f : HalfIntegralCuspForm N k) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos f.periodic_comp_ofComplex f.holo
    f.zero_at_imInfty.isBoundedAtImInfty

@[simp, grind =] lemma coeff_zero {N k : ℕ} (f : HalfIntegralCuspForm N k) : f.coeff 0 = 0 := by
  rw [coeff_def, UpperHalfPlane.qExpansion_coeff_zero one_pos
    (analyticAt_cuspFunction f) f.periodic_comp_ofComplex, f.zero_at_imInfty.valueAtInfty_eq_zero]

/-- The Fourier series of `f` at $\infty$ converges to `f z`. -/
lemma hasSum_qExpansion {N k : ℕ} (f : HalfIntegralCuspForm N k) (z : ℍ) :
    HasSum (fun n : ℕ ↦ f.coeff n * Function.Periodic.qParam 1 z ^ n) (f z) := by
  simpa [coeff_def, smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion one_pos
    f.periodic_comp_ofComplex f.holo f.zero_at_imInfty.isBoundedAtImInfty z

/-- The Fourier coefficient map `f ↦ f.coeff` is injective. -/
lemma coeff_injective {N k : ℕ} : Function.Injective (coeff (N := N) (k := k)) := by
  intro f g hfg; ext z
  have hf := f.hasSum_qExpansion z; rw [hfg] at hf; exact hf.unique (g.hasSum_qExpansion z)

@[simp, grind =] lemma coeff_add {N k : ℕ} (f g : HalfIntegralCuspForm N k) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  simp [coeff_def, coe_add,
    UpperHalfPlane.qExpansion_add (analyticAt_cuspFunction f) (analyticAt_cuspFunction g)]

@[simp, grind =] lemma coeff_smul {N k : ℕ} (c : ℂ) (f : HalfIntegralCuspForm N k) (n : ℕ) :
    (c • f).coeff n = c * f.coeff n := by
  simp [coeff_def, coe_smul, UpperHalfPlane.qExpansion_smul (analyticAt_cuspFunction f) c]

@[simp, grind =] lemma coeff_zero_form {N k : ℕ} (n : ℕ) :
    (0 : HalfIntegralCuspForm N k).coeff n = 0 := by
  simpa using coeff_smul (0 : ℂ) (0 : HalfIntegralCuspForm N k) n

@[simp, grind =] lemma coeff_neg {N k : ℕ} (f : HalfIntegralCuspForm N k) (n : ℕ) :
    (-f).coeff n = -f.coeff n := by
  simp [coeff_def, coe_neg, UpperHalfPlane.qExpansion_neg (analyticAt_cuspFunction f)]

@[simp, grind =] lemma coeff_sub {N k : ℕ} (f g : HalfIntegralCuspForm N k) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by
  simp [coeff_def, coe_sub,
    UpperHalfPlane.qExpansion_sub (analyticAt_cuspFunction f) (analyticAt_cuspFunction g)]

/-! #### Cusp periodicity, uniform Petersson bound, mean-square bound, and Hecke bound -/

private lemma cpow_half_div_eq_of_same_im_sign {w₁ w₂ : ℂ}
    (h : (0 < w₁.im ∧ 0 < w₂.im) ∨ (w₁.im < 0 ∧ w₂.im < 0)) :
    (w₁ / w₂) ^ (1 / 2 : ℂ) = w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ) := by
  have hw₁ : w₁ ≠ 0 := fun e ↦ by rcases h with ⟨a, _⟩ | ⟨a, _⟩ <;> simp [e] at a
  have hw₂ : w₂ ≠ 0 := fun e ↦ by rcases h with ⟨_, b⟩ | ⟨_, b⟩ <;> simp [e] at b
  have harg : -Real.pi < w₁.arg - w₂.arg ∧ w₁.arg - w₂.arg < Real.pi := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 := arg_mem_Ioo_of_im_pos h1; have a2 := arg_mem_Ioo_of_im_pos h2
      exact ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
    · have a1 := arg_mem_Ioo_of_im_neg h1; have a2 := arg_mem_Ioo_of_im_neg h2
      exact ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  refine cpow_half_eq_of_sq_of_re_pos (by rw [div_pow, cpow_half_sq hw₁, cpow_half_sq hw₂]) ?_
  rw [Complex.cpow_def_of_ne_zero hw₁, Complex.cpow_def_of_ne_zero hw₂, ← Complex.exp_sub,
    ← sub_mul, Complex.exp_re, show ((Complex.log w₁ - Complex.log w₂) * (1 / 2 : ℂ)).im =
      (w₁.arg - w₂.arg) / 2 by simp [Complex.log_im]; ring]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [harg.2]⟩)

private lemma conj_T_zpow_entries (γ : SL(2, ℤ)) (N : ℕ) :
    (γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹) 1 0 = -((4 * N : ℤ) * γ 1 0 ^ 2) ∧
      (γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹) 1 1 = 1 + 4 * N * γ 1 0 * γ 0 0 := by
  have hinv : (γ⁻¹ : SL(2, ℤ)) 0 0 = γ 1 1 ∧ (γ⁻¹ : SL(2, ℤ)) 1 0 = -γ 1 0 ∧
      (γ⁻¹ : SL(2, ℤ)) 0 1 = -γ 0 1 ∧ (γ⁻¹ : SL(2, ℤ)) 1 1 = γ 0 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_T_zpow, hinv]
  exact ⟨by simp; ring, by simp; linear_combination sl_det_eq_one γ⟩

/-- Quasi-periodicity at any cusp $\gamma \infty$: translating $z$ by $4N$ multiplies
$f|_{k+1/2}\gamma$ by $(\delta_{1,0} / \delta_{1,1}) \in \{1, -1\}$, where
$\delta = \gamma T^{4N} \gamma^{-1} \in \Gamma_0(4N)$. -/
lemma halfSlash_vadd_four_mul {N k : ℕ} (f : HalfIntegralCuspForm N k) (γ : SL(2, ℤ)) (z : ℍ) :
    halfSlash k f (metaplecticOfSL γ) (((4 * N : ℕ) : ℝ) +ᵥ z) =
      (TauCeti.kroneckerSym ((γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹) 1 0)
        ((γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹) 1 1) : ℂ) *
        halfSlash k f (metaplecticOfSL γ) z := by
  let δ := γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹
  let z' : ℍ := ((4 * N : ℕ) : ℝ) +ᵥ z
  let u := (UpperHalfPlane.denom γ z') ^ (1 / 2 : ℂ)
  let v := (UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)
  obtain ⟨hδ10, hδ11_eq⟩ := conj_T_zpow_entries γ N
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 (4 * N) := by
    rw [mem_gamma0_iff, hδ10]; exact dvd_neg.mpr (dvd_mul_right _ _)
  have hδ11 : δ 1 1 % 4 = 1 := by
    rw [show δ 1 1 = 1 + 4 * (N * γ 1 0 * γ 0 0) by linear_combination hδ11_eq]; omega
  have hTsmul : ModularGroup.T ^ (4 * N : ℤ) • z = z' := by
    rw [UpperHalfPlane.modular_T_zpow_smul]; simp [z']
  have hγT : γ • z' = δ • (γ • z) := by
    rw [← hTsmul, ← mul_smul, ← mul_smul]; congr 1; simp [δ]
  have hden_rel : UpperHalfPlane.denom δ ((γ • z : ℍ) : ℂ) =
      UpperHalfPlane.denom γ z' / UpperHalfPlane.denom γ z := by
    have h1 := sl_denom_mul δ γ z; have h2 := sl_denom_mul γ (ModularGroup.T ^ (4 * N : ℤ)) z
    have hdenT : UpperHalfPlane.denom (ModularGroup.T ^ (4 * N : ℤ) : SL(2, ℤ)) z = 1 := by
      have hT10 : (ModularGroup.T ^ (4 * N : ℤ)) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
      have hT11 : (ModularGroup.T ^ (4 * N : ℤ)) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
      rw [ModularGroup.denom_apply, hT10, hT11]; simp
    rw [show δ * γ = γ * ModularGroup.T ^ (4 * N : ℤ) from by simp [δ]] at h1
    rw [hTsmul, hdenT, mul_one] at h2
    rw [eq_div_iff (UpperHalfPlane.denom_ne_zero γ z), ← h1]; exact h2
  have hsqrt : (UpperHalfPlane.denom δ ((γ • z : ℍ) : ℂ)) ^ (1 / 2 : ℂ) = u / v := by
    rw [hden_rel]; by_cases hc : γ 1 0 = 0
    · have h11_ne : (γ 1 1 : ℂ) ≠ 0 := fun h0 ↦ by
        have hdet := sl_det_eq_one γ; rw [Int.cast_eq_zero] at h0; simp [hc, h0] at hdet
      simp only [u, v, ModularGroup.denom_apply, hc, Int.cast_zero, zero_mul, zero_add]
      rw [div_self h11_ne, Complex.one_cpow,
        div_self ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr h11_ne)]
    · have him1 : (UpperHalfPlane.denom γ z').im = (γ 1 0 : ℝ) * z.im := by
        rw [ModularGroup.denom_apply, UpperHalfPlane.coe_vadd]; simp
      have him2 : (UpperHalfPlane.denom γ z).im = (γ 1 0 : ℝ) * z.im := by
        simp [ModularGroup.denom_apply]
      refine cpow_half_div_eq_of_same_im_sign ?_
      rcases lt_or_gt_of_ne hc with hc' | hc'
      · exact Or.inr ⟨him1 ▸ mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc') z.im_pos,
          him2 ▸ mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc') z.im_pos⟩
      · exact Or.inl ⟨him1 ▸ mul_pos (Int.cast_pos.mpr hc') z.im_pos,
          him2 ▸ mul_pos (Int.cast_pos.mpr hc') z.im_pos⟩
  have hj : shimuraJ δ (γ • z) ^ (2 * k + 1) =
      (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) * u ^ (2 * k + 1 : ℤ) *
        v ^ (-(2 * k + 1 : ℤ)) := by
    rw [shimuraJ_def, shimuraEps_of_emod_four_eq_one hδ11, inv_one, mul_one, mul_pow, hsqrt,
      div_pow, show (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) ^ (2 * k + 1) =
        TauCeti.kroneckerSym (δ 1 0) (δ 1 1) by
          rw [pow_add, pow_mul, kroneckerSym_sq_eq_one_of_sl δ, one_pow, one_mul, pow_one],
      div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg]; push_cast; ring
  have hcancel : u ^ (2 * k + 1 : ℤ) * u ^ (-(2 * k + 1 : ℤ)) = 1 := by
    rw [← zpow_add₀ ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (UpperHalfPlane.denom_ne_zero _ _)), add_neg_cancel, zpow_zero]
  change f (γ • z') * u ^ (-(2 * k + 1 : ℤ)) =
    (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) * (f (γ • z) * v ^ (-(2 * k + 1 : ℤ)))
  rw [hγT, f.slash_eq hδ (γ • z), hj]
  calc _ = (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) * (f (γ • z) * v ^ (-(2 * k + 1 : ℤ))) *
        (u ^ (2 * k + 1 : ℤ) * u ^ (-(2 * k + 1 : ℤ))) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- At any cusp $\gamma \infty$, $f|_{k+1/2}\gamma$ is strictly periodic with period $8N$. -/
lemma periodic_halfSlash_eight_mul {N k : ℕ} (f : HalfIntegralCuspForm N k) (γ : SL(2, ℤ))
    (z : ℍ) :
    halfSlash k f (metaplecticOfSL γ) (((8 * N : ℕ) : ℝ) +ᵥ z) =
      halfSlash k f (metaplecticOfSL γ) z := by
  have hv : (((8 * N : ℕ) : ℝ) +ᵥ z) = ((4 * N : ℕ) : ℝ) +ᵥ (((4 * N : ℕ) : ℝ) +ᵥ z) := by
    ext; simp; ring
  rw [hv, halfSlash_vadd_four_mul, halfSlash_vadd_four_mul, ← mul_assoc, ← sq,
    kroneckerSym_sq_eq_one_of_sl, one_mul]

private lemma sl_im_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / ‖UpperHalfPlane.denom γ z‖ ^ 2 := by
  rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq,
    denom_mapGL_eq]; simp [Matrix.SpecialLinearGroup.det_mapGL]

private lemma norm_halfSlash_metaplecticOfSL_mul_rpow {N k : ℕ} (f : HalfIntegralCuspForm N k)
    (γ : SL(2, ℤ)) (z : ℍ) :
    ‖halfSlash k f (metaplecticOfSL γ) z‖ * z.im ^ ((k : ℝ) / 2 + 1 / 4) =
      ‖f (γ • z)‖ * (γ • z).im ^ ((k : ℝ) / 2 + 1 / 4) := by
  have hden := UpperHalfPlane.denom_ne_zero γ z
  have hden_pos : 0 < ‖UpperHalfPlane.denom γ z‖ := norm_pos_iff.mpr hden
  have hfac : ‖((metaplecticOfSL γ).factor z) ^ (-(2 * k + 1 : ℤ))‖ =
      ‖UpperHalfPlane.denom γ z‖ ^ (-((k : ℝ) + 1 / 2)) := by
    rw [norm_zpow, metaplecticOfSL_factor, norm_cpow_of_im_zero hden (by simp),
      ← Real.rpow_intCast, ← Real.rpow_mul hden_pos.le]; congr 1; simp; ring
  have hden_pow : (‖UpperHalfPlane.denom γ z‖ ^ 2) ^ ((k : ℝ) / 2 + 1 / 4) =
      ‖UpperHalfPlane.denom γ z‖ ^ ((k : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]; congr 1; push_cast; ring
  rw [halfSlash_def, norm_mul, metaplecticOfSL_mat, mapGL_smul_eq, hfac, sl_im_smul_eq,
    Real.div_rpow z.im_pos.le (sq_nonneg _), hden_pow, Real.rpow_neg hden_pos.le]
  field_simp [(Real.rpow_pos_of_pos hden_pos _).ne']

/-- **Uniform Petersson bound**: for $N \ge 1$, there exists $A > 0$ such that
$\lVert f(z) \rVert \le A / (\mathrm{im}\, z)^{k/2 + 1/4}$ for all $z \in \mathbb{H}$. -/
theorem exists_uniform_bound {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    ∃ A > 0, ∀ z : ℍ, ‖f z‖ ≤ A / z.im ^ ((k : ℝ) / 2 + 1 / 4) := by
  have : NeZero (4 * N) := ⟨by omega⟩
  let F : ℍ → ℝ := fun z ↦ ‖f z‖ * z.im ^ ((k : ℝ) / 2 + 1 / 4)
  have hF_cont : Continuous F := (f.holo.continuous.norm).mul
    (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)
  have hF_inv : ∀ γ ∈ CongruenceSubgroup.Gamma0 (4 * N), ∀ z : ℍ, F (γ • z) = F z := by
    intro γ hγ z
    have hden_pos : 0 < ‖UpperHalfPlane.denom γ z‖ :=
      norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ z)
    have hj : ‖shimuraJ γ z ^ (2 * k + 1)‖ = ‖UpperHalfPlane.denom γ z‖ ^ ((k : ℝ) + 1 / 2) := by
      rw [norm_pow, norm_shimuraJ_of_mem_gamma0 (mem_gamma0_of_dvd (dvd_mul_right 4 N) hγ) z,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    have hden_pow : (‖UpperHalfPlane.denom γ z‖ ^ 2) ^ ((k : ℝ) / 2 + 1 / 4) =
        ‖UpperHalfPlane.denom γ z‖ ^ ((k : ℝ) + 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]; congr 1; push_cast; ring
    simp only [F, f.slash_eq hγ z, norm_mul, hj, sl_im_smul_eq,
      Real.div_rpow z.im_pos.le (sq_nonneg _), hden_pow]
    field_simp [(Real.rpow_pos_of_pos hden_pos _).ne']
  have hF_cusp : ∀ γ : SL(2, ℤ),
      (fun z ↦ F (γ • z)) =O[UpperHalfPlane.atImInfty] fun z ↦ z.im ^ (0 : ℝ) := by
    intro γ; let g : ℍ → ℂ := halfSlash k f (metaplecticOfSL γ)
    have hg_zero : UpperHalfPlane.IsZeroAtImInfty g := f.zero_at_cusps γ
    have hg_exp := hg_zero.exp_decay_atImInfty (by positivity : 0 < ((8 * N : ℕ) : ℝ))
      (periodic_comp_ofComplex_of_vadd (periodic_halfSlash_eight_mul f γ))
      (halfSlash_mdiff k f.holo (metaplecticOfSL γ)) hg_zero.isBoundedAtImInfty
    have htend : Filter.Tendsto (fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im / ((8 * N : ℕ) : ℝ)) *
        z.im ^ ((k : ℝ) / 2 + 1 / 4)) UpperHalfPlane.atImInfty (𝓝 0) := by
      have hlimb := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2 + 1 / 4)
        (2 * Real.pi / ((8 * N : ℕ) : ℝ)) (by positivity)
      have hcomp : Filter.Tendsto (fun z : ℍ ↦ z.im) UpperHalfPlane.atImInfty Filter.atTop := by
        simpa [UpperHalfPlane.atImInfty] using Filter.tendsto_comap
      refine (hlimb.comp hcomp).congr fun z ↦ ?_; simp only [Function.comp_apply]; ring_nf
    have hbig : (fun z : ℍ ↦ F (γ • z)) =O[UpperHalfPlane.atImInfty]
        fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im / ((8 * N : ℕ) : ℝ)) *
          z.im ^ ((k : ℝ) / 2 + 1 / 4) :=
      (hg_exp.norm_left.mul (Asymptotics.isBigO_refl _ _)).congr'
        (Eventually.of_forall fun z ↦ norm_halfSlash_metaplecticOfSL_mul_rpow f γ z)
        EventuallyEq.rfl
    simpa [Real.rpow_zero] using (hbig.trans_tendsto htend).isBigO_one ℝ
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO
    hF_cont le_rfl hF_cusp (Γ := CongruenceSubgroup.Gamma0 (4 * N)) hF_inv
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z ↦ ?_⟩
  rw [le_div_iff₀ (Real.rpow_pos_of_pos z.im_pos _)]
  have hz : ‖F z‖ ≤ C := by simpa [Real.rpow_zero] using hC z
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg z.im_pos.le _))] at hz
  exact hz.trans (le_max_left _ _)

private lemma exists_sum_sq_coeff_bound_of_periodic_of_bound {g : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hgper : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) h) (hghol : MDiff g)
    (hgbdd : UpperHalfPlane.IsBoundedAtImInfty g) {A e : ℝ} (hA : 0 < A)
    (hgbound : ∀ z : ℍ, ‖g z‖ ≤ A / z.im ^ (e / 2)) :
    ∃ C > 0, ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, ‖(UpperHalfPlane.qExpansion h g).coeff n‖ ^ 2 ≤
      C * (M : ℝ) ^ e := by
  have hC (z : ℍ) : ‖g z‖ ^ 2 * z.im ^ e ≤ A ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hgbound z) 2
    rw [div_pow, ← Real.rpow_natCast (z.im ^ (e / 2)) 2, ← Real.rpow_mul z.im_pos.le,
      show (e / 2) * (2 : ℕ) = e by push_cast; ring] at hpow
    exact (le_div_iff₀ (Real.rpow_pos_of_pos z.im_pos _)).mp hpow
  refine ⟨Real.exp (8 * Real.pi / h) * A ^ 2, by positivity, fun M ↦ ?_⟩
  rcases M.eq_zero_or_pos with rfl | hM
  · simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]; positivity
  have hy : (0 : ℝ) < 1 / M := by positivity
  have key (z : ℍ) (hz : z.im = 1 / M) : ‖g z‖ ^ 2 ≤ A ^ 2 * (M : ℝ) ^ e := by
    have hz' := hC z
    rw [hz, Real.div_rpow zero_le_one (Nat.cast_nonneg M), Real.one_rpow, one_div,
      ← div_eq_mul_inv] at hz'
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) e)).mp hz'
  have hc : Continuous g := hghol.continuous
  have hint₀ : ∫ x in 0..h, ‖g ⟨x + (1 / M : ℝ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤
      ∫ _ in 0..h, A ^ 2 * (M : ℝ) ^ e :=
    intervalIntegral.integral_mono_on hh.le
      (Continuous.intervalIntegrable (by fun_prop) 0 h) intervalIntegrable_const
      fun x _ ↦ key _ (by simp)
  have hsum_le : ∑ n ∈ Finset.Icc 1 M, ‖(UpperHalfPlane.qExpansion h g).coeff n‖ ^ 2 ≤
      ∑ n ∈ Finset.range (M + 1), ‖(UpperHalfPlane.qExpansion h g).coeff n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)) fun _ _ _ ↦ sq_nonneg _
  have hbes := UpperHalfPlane.sum_range_norm_sq_qExpansion_coeff_le hh hgper hghol hgbdd hy (M + 1)
  have hexp : Real.exp (4 * Real.pi * (M + 1 : ℕ) * (1 / M) / h) ≤ Real.exp (8 * Real.pi / h) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hh.le)
    have hM1 : ((M + 1 : ℕ) : ℝ) * (1 / M) ≤ 2 := by
      push_cast; rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hM)]
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    rw [mul_assoc (4 * Real.pi)]
    exact (mul_le_mul_of_nonneg_left hM1 (by positivity)).trans_eq (by ring)
  have hint_nonneg : 0 ≤ h⁻¹ * ∫ x in 0..h,
      ‖g ⟨x + (1 / M : ℝ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hh.le) (intervalIntegral.integral_nonneg hh.le fun _ _ ↦ sq_nonneg _)
  refine hsum_le.trans (hbes.trans ?_)
  calc Real.exp (4 * Real.pi * ↑(M + 1) * (1 / ↑M) / h) *
        (h⁻¹ * ∫ x in 0..h, ‖g ⟨x + (1 / M : ℝ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2)
      ≤ Real.exp (8 * Real.pi / h) * (h⁻¹ * ∫ _ in 0..h, A ^ 2 * (M : ℝ) ^ e) := by gcongr
    _ = Real.exp (8 * Real.pi / h) * A ^ 2 * (M : ℝ) ^ e := by
        simp [intervalIntegral.integral_const, hh.ne', mul_assoc, mul_left_comm]

private lemma exists_coeff_bound_of_periodic_of_bound {g : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hgper : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) h) (hghol : MDiff g)
    (hgbdd : UpperHalfPlane.IsBoundedAtImInfty g)
    (hg0 : (UpperHalfPlane.qExpansion h g).coeff 0 = 0)
    {A e : ℝ} (hA : 0 < A) (hgbound : ∀ z : ℍ, ‖g z‖ ≤ A / z.im ^ (e / 2)) :
    ∃ C > 0, ∀ n : ℕ, ‖(UpperHalfPlane.qExpansion h g).coeff n‖ ≤ C * (n : ℝ) ^ (e / 2) := by
  obtain ⟨C₀, hC₀, hsum⟩ :=
    exists_sum_sq_coeff_bound_of_periodic_of_bound hh hgper hghol hgbdd hA hgbound
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [hg0, norm_zero, Nat.cast_zero]; positivity
  have hle : ‖(UpperHalfPlane.qExpansion h g).coeff n‖ ^ 2 ≤ C₀ * (n : ℝ) ^ e :=
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖(UpperHalfPlane.qExpansion h g).coeff m‖)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).trans (hsum n)
  calc ‖(UpperHalfPlane.qExpansion h g).coeff n‖
      ≤ Real.sqrt (C₀ * (n : ℝ) ^ e) := Real.le_sqrt_of_sq_le hle
    _ = Real.sqrt C₀ * (n : ℝ) ^ (e / 2) := by
        rw [Real.sqrt_mul hC₀.le, Real.sqrt_eq_rpow ((n : ℝ) ^ e),
          ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 2; ring

/-- **Mean-square bound** for the Fourier coefficients of a half-integral cusp form:
$\sum_{1 \le n \le M} \lVert a_n(f) \rVert^2 \le C M^{k + 1/2}$. -/
theorem exists_sum_sq_coeff_bound {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    ∃ C > 0, ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, ‖f.coeff n‖ ^ 2 ≤ C * (M : ℝ) ^ ((k : ℝ) + 1 / 2) := by
  obtain ⟨A, hA, hbound⟩ := f.exists_uniform_bound hN
  refine exists_sum_sq_coeff_bound_of_periodic_of_bound (e := (k : ℝ) + 1 / 2) one_pos
    f.periodic_comp_ofComplex f.holo f.zero_at_imInfty.isBoundedAtImInfty hA fun z ↦ ?_
  rw [show ((k : ℝ) + 1 / 2) / 2 = (k : ℝ) / 2 + 1 / 4 by ring]; exact hbound z

/-- **Hecke bound** for the Fourier coefficients of a half-integral cusp form:
$\lVert a_n(f) \rVert \le C n^{k/2 + 1/4}$. -/
theorem exists_coeff_bound {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    ∃ C > 0, ∀ n : ℕ, ‖f.coeff n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2 + 1 / 4) := by
  obtain ⟨A, hA, hbound⟩ := f.exists_uniform_bound hN
  have heq : ((k : ℝ) + 1 / 2) / 2 = (k : ℝ) / 2 + 1 / 4 := by ring
  obtain ⟨C, hC, hcoeff⟩ := exists_coeff_bound_of_periodic_of_bound (e := (k : ℝ) + 1 / 2) one_pos
    f.periodic_comp_ofComplex f.holo f.zero_at_imInfty.isBoundedAtImInfty f.coeff_zero
    hA fun z ↦ by rw [heq]; exact hbound z
  exact ⟨C, hC, fun n ↦ by rw [← heq]; exact hcoeff n⟩

/-- **Cusp $q$-expansion** of $f|_{k+1/2}\gamma$ for any $\gamma \in \mathrm{SL}_2(\mathbb{Z})$:
a convergent expansion in $\exp(2\pi i n z / (8N))$ with vanishing constant term, polynomial
coefficient bound, and nonvanishing positive-index term (including a least one) when $f \ne 0$. -/
theorem exists_cusp_qExpansion {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (γ : SL(2, ℤ)) :
    ∃ b : ℕ → ℂ,
      (∀ z : ℍ, HasSum (fun n ↦ b n * Complex.exp (2 * Real.pi * Complex.I * n * z / (8 * N)))
        (halfSlash k f (metaplecticOfSL γ) z)) ∧
      b 0 = 0 ∧ (∃ C > 0, ∃ α : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C * (n : ℝ) ^ α) ∧
      (f ≠ 0 → ∃ c ≥ 1, b c ≠ 0 ∧ ∀ m : ℕ, 1 ≤ m → m < c → b m = 0) := by
  let g : ℍ → ℂ := halfSlash k f (metaplecticOfSL γ); let h : ℝ := ((8 * N : ℕ) : ℝ)
  have hh : 0 < h := by positivity
  have hg_per := periodic_comp_ofComplex_of_vadd (periodic_halfSlash_eight_mul f γ)
  have hg_hol : MDiff g := halfSlash_mdiff k f.holo (metaplecticOfSL γ)
  have hg_zero : UpperHalfPlane.IsZeroAtImInfty g := f.zero_at_cusps γ
  have hg_bdd := hg_zero.isBoundedAtImInfty
  let b : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion h g).coeff n
  have hb0 : b 0 = 0 := by
    rw [show b 0 = (UpperHalfPlane.qExpansion h g).coeff 0 from rfl,
      UpperHalfPlane.qExpansion_coeff_zero hh
        (UpperHalfPlane.analyticAt_cuspFunction_zero hh hg_per hg_hol hg_bdd) hg_per,
      hg_zero.valueAtInfty_eq_zero]
  obtain ⟨A, hA, hbound⟩ := f.exists_uniform_bound hN
  have hg_bound : ∀ z : ℍ, ‖g z‖ ≤ A / z.im ^ (((k : ℝ) + 1 / 2) / 2) := fun z ↦ by
    rw [show ((k : ℝ) + 1 / 2) / 2 = (k : ℝ) / 2 + 1 / 4 by ring, le_div_iff₀ (by positivity)]
    exact (norm_halfSlash_metaplecticOfSL_mul_rpow f γ z).le.trans
      ((le_div_iff₀ (by positivity)).mp (hbound (γ • z)))
  obtain ⟨C, hC, hcoeff⟩ := exists_coeff_bound_of_periodic_of_bound (e := (k : ℝ) + 1 / 2) hh
    hg_per hg_hol hg_bdd hb0 hA hg_bound
  refine ⟨b, fun z ↦ ?_, hb0, ⟨C, hC, ((k : ℝ) + 1 / 2) / 2, hcoeff⟩, fun hfne ↦ ?_⟩
  · refine (UpperHalfPlane.hasSum_qExpansion hh hg_per hg_hol hg_bdd z).congr_fun fun n ↦ ?_
    rw [smul_eq_mul, Function.Periodic.qParam, ← exp_natCast_mul]; congr 2; simp only [h]
    push_cast; ring
  · have hex : ∃ c ≥ 1, b c ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hall (n : ℕ) : b n = 0 := n.eq_zero_or_pos.elim (fun h0 ↦ h0 ▸ hb0) (hnone n)
      have hg0 (z : ℍ) : g z = 0 := by
        have hs := UpperHalfPlane.hasSum_qExpansion hh hg_per hg_hol hg_bdd z
        rw [show (fun n : ℕ ↦ b n • Function.Periodic.qParam h z ^ n) = 0 from by
          ext n; simp [hall n]] at hs
        exact hs.unique hasSum_zero
      apply hfne; ext z; have hz := hg0 (γ⁻¹ • z)
      simp only [g, halfSlash_def, metaplecticOfSL_mat, metaplecticOfSL_factor] at hz
      change f (γ • (γ⁻¹ • z)) * _ = 0 at hz; rw [smul_inv_smul] at hz
      exact (mul_eq_zero.mp hz).resolve_right (zpow_ne_zero _
        ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
          (UpperHalfPlane.denom_ne_zero _ _)))
    classical
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun m hm1 hmc ↦ by_contra fun hbm ↦ Nat.find_min hex hmc ⟨hm1, hbm⟩⟩

end HalfIntegralCuspForm

end PaperLib.HalfIntegralModular
