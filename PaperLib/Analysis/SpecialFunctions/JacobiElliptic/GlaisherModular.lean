module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaRealization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Glaisher Quotients and Modular Transformations of Complex Jacobi Elliptic Functions

Develops Glaisher's nine quotient and reciprocal elliptic functions (`ns`, `nc`, `nd`, `sc`, `sd`,
`cd`, `cs`, `ds`, `dc`) associated with the theta-realized complex Jacobi elliptic functions on the
upper half-plane $\mathbb{H}$ (Lawden 1989, Ch. 2 and Ch. 9; Whittaker & Watson 1927, Ch. 21–22):
algebraic quadratic identities, complex derivatives and meromorphicity, Jacobi's imaginary
$S$-transformation $\tau \mapsto -1/\tau$, and the modular $T$-transformation $\tau \mapsto \tau+1$.

## Main declarations

- `UpperHalfPlane.jacobiNs`, `UpperHalfPlane.jacobiNc`, `UpperHalfPlane.jacobiNd`,
  `UpperHalfPlane.jacobiSc`, `UpperHalfPlane.jacobiSd`, `UpperHalfPlane.jacobiCd`,
  `UpperHalfPlane.jacobiCs`, `UpperHalfPlane.jacobiDs`, `UpperHalfPlane.jacobiDc`: Glaisher's
  nine reciprocal and quotient elliptic functions on $\mathbb{H} \times \mathbb{C}$, with `_def`
  identities, regular values at $0$, and parity laws.
- `UpperHalfPlane.jacobiNc_sq_sub_jacobiSc_sq`,
  `UpperHalfPlane.jacobiDc_sq_sub_compModulus_sq_mul_jacobiSc_sq`,
  `UpperHalfPlane.jacobiDc_sq_sub_compModulus_sq_mul_jacobiNc_sq`,
  `UpperHalfPlane.jacobiNs_sq_sub_jacobiCs_sq`, `UpperHalfPlane.jacobiNs_sq_sub_jacobiDs_sq`,
  `UpperHalfPlane.jacobiDs_sq_sub_jacobiCs_sq`,
  `UpperHalfPlane.jacobiNd_sq_sub_modulus_sq_mul_jacobiSd_sq`,
  `UpperHalfPlane.jacobiCd_sq_add_compModulus_sq_mul_jacobiSd_sq`,
  `UpperHalfPlane.compModulus_sq_mul_jacobiNd_sq_add_modulus_sq_mul_jacobiCd_sq`: the nine
  quadratic relations among Glaisher's functions.
- `UpperHalfPlane.hasDerivAt_jacobiNc`, `UpperHalfPlane.hasDerivAt_jacobiSc`,
  `UpperHalfPlane.hasDerivAt_jacobiDc`, `UpperHalfPlane.hasDerivAt_jacobiNs`,
  `UpperHalfPlane.hasDerivAt_jacobiCs`, `UpperHalfPlane.hasDerivAt_jacobiDs`,
  `UpperHalfPlane.hasDerivAt_jacobiNd`, `UpperHalfPlane.hasDerivAt_jacobiCd`,
  `UpperHalfPlane.hasDerivAt_jacobiSd`, and `UpperHalfPlane.meromorphicAt_jacobi*`: complex
  derivatives on the regular nonvanishing loci and meromorphicity on $\mathbb{C}$.
- `UpperHalfPlane.jacobiModulus_S`, `UpperHalfPlane.jacobiCompModulus_S`,
  `UpperHalfPlane.isRegularJacobiPoint_S_iff`, `UpperHalfPlane.jacobiSn_S`,
  `UpperHalfPlane.jacobiCn_S`, `UpperHalfPlane.jacobiDn_S`, `UpperHalfPlane.jacobiSc_S`,
  `UpperHalfPlane.jacobiNc_S`, `UpperHalfPlane.jacobiDc_S`, `UpperHalfPlane.jacobiCs_S`,
  `UpperHalfPlane.jacobiDs_S`, `UpperHalfPlane.jacobiNs_S`, `UpperHalfPlane.jacobiNd_S`,
  `UpperHalfPlane.jacobiCd_S`, `UpperHalfPlane.jacobiSd_S`: Jacobi's imaginary $S$-transformation.
- `UpperHalfPlane.jacobiModulus_T`, `UpperHalfPlane.jacobiCompModulus_T`,
  `UpperHalfPlane.isRegularJacobiPoint_T_iff`, `UpperHalfPlane.jacobiSn_T`,
  `UpperHalfPlane.jacobiCn_T`, `UpperHalfPlane.jacobiDn_T`, and the $T$-transformation of all
  nine Glaisher quotients.

## References

* Arindam Chakraborty, *Witt type Realizations of 2-D Cayley-Klein Algebras with non-zero
  curvatures*, arXiv:2512.00064 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter PaperLib.UpperHalfPlane Topology
open scoped ModularForm Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### Glaisher's Nine Quotients and Reciprocals -/

/-- Glaisher reciprocal elliptic function $\mathrm{ns}(z, k(\tau)) = 1/\mathrm{sn}(z, k(\tau))$. -/
noncomputable def jacobiNs (τ : ℍ) (z : ℂ) : ℂ := (τ.jacobiSn z)⁻¹

/-- Defining formula for `UpperHalfPlane.jacobiNs`. -/
theorem jacobiNs_def (τ : ℍ) (z : ℂ) : τ.jacobiNs z = (τ.jacobiSn z)⁻¹ := (rfl)

/-- Glaisher reciprocal elliptic function $\mathrm{nc}(z, k(\tau)) = 1/\mathrm{cn}(z, k(\tau))$. -/
noncomputable def jacobiNc (τ : ℍ) (z : ℂ) : ℂ := (τ.jacobiCn z)⁻¹

/-- Defining formula for `UpperHalfPlane.jacobiNc`. -/
theorem jacobiNc_def (τ : ℍ) (z : ℂ) : τ.jacobiNc z = (τ.jacobiCn z)⁻¹ := (rfl)

/-- Glaisher reciprocal elliptic function $\mathrm{nd}(z, k(\tau)) = 1/\mathrm{dn}(z, k(\tau))$. -/
noncomputable def jacobiNd (τ : ℍ) (z : ℂ) : ℂ := (τ.jacobiDn z)⁻¹

/-- Defining formula for `UpperHalfPlane.jacobiNd`. -/
theorem jacobiNd_def (τ : ℍ) (z : ℂ) : τ.jacobiNd z = (τ.jacobiDn z)⁻¹ := (rfl)

/-- Glaisher quotient $\mathrm{sc}(z, k(\tau)) = \mathrm{sn}(z)/\mathrm{cn}(z)$. -/
noncomputable def jacobiSc (τ : ℍ) (z : ℂ) : ℂ := τ.jacobiSn z / τ.jacobiCn z

/-- Defining formula for `UpperHalfPlane.jacobiSc`. -/
theorem jacobiSc_def (τ : ℍ) (z : ℂ) : τ.jacobiSc z = τ.jacobiSn z / τ.jacobiCn z := (rfl)

/-- Glaisher quotient $\mathrm{sd}(z, k(\tau)) = \mathrm{sn}(z)/\mathrm{dn}(z)$. -/
noncomputable def jacobiSd (τ : ℍ) (z : ℂ) : ℂ := τ.jacobiSn z / τ.jacobiDn z

/-- Defining formula for `UpperHalfPlane.jacobiSd`. -/
theorem jacobiSd_def (τ : ℍ) (z : ℂ) : τ.jacobiSd z = τ.jacobiSn z / τ.jacobiDn z := (rfl)

/-- Glaisher quotient $\mathrm{cd}(z, k(\tau)) = \mathrm{cn}(z)/\mathrm{dn}(z)$. -/
noncomputable def jacobiCd (τ : ℍ) (z : ℂ) : ℂ := τ.jacobiCn z / τ.jacobiDn z

/-- Defining formula for `UpperHalfPlane.jacobiCd`. -/
theorem jacobiCd_def (τ : ℍ) (z : ℂ) : τ.jacobiCd z = τ.jacobiCn z / τ.jacobiDn z := (rfl)

/-- Glaisher quotient $\mathrm{cs}(z, k(\tau)) = \mathrm{cn}(z)/\mathrm{sn}(z)$. -/
noncomputable def jacobiCs (τ : ℍ) (z : ℂ) : ℂ := τ.jacobiCn z / τ.jacobiSn z

/-- Defining formula for `UpperHalfPlane.jacobiCs`. -/
theorem jacobiCs_def (τ : ℍ) (z : ℂ) : τ.jacobiCs z = τ.jacobiCn z / τ.jacobiSn z := (rfl)

/-- Glaisher quotient $\mathrm{ds}(z, k(\tau)) = \mathrm{dn}(z)/\mathrm{sn}(z)$. -/
noncomputable def jacobiDs (τ : ℍ) (z : ℂ) : ℂ := τ.jacobiDn z / τ.jacobiSn z

/-- Defining formula for `UpperHalfPlane.jacobiDs`. -/
theorem jacobiDs_def (τ : ℍ) (z : ℂ) : τ.jacobiDs z = τ.jacobiDn z / τ.jacobiSn z := (rfl)

/-- Glaisher quotient $\mathrm{dc}(z, k(\tau)) = \mathrm{dn}(z)/\mathrm{cn}(z)$. -/
noncomputable def jacobiDc (τ : ℍ) (z : ℂ) : ℂ := τ.jacobiDn z / τ.jacobiCn z

/-- Defining formula for `UpperHalfPlane.jacobiDc`. -/
theorem jacobiDc_def (τ : ℍ) (z : ℂ) : τ.jacobiDc z = τ.jacobiDn z / τ.jacobiCn z := (rfl)

/-- Value of `jacobiNc` at the origin. -/
@[simp] theorem jacobiNc_zero (τ : ℍ) : τ.jacobiNc 0 = 1 := by simp [jacobiNc_def]

/-- Value of `jacobiNd` at the origin. -/
@[simp] theorem jacobiNd_zero (τ : ℍ) : τ.jacobiNd 0 = 1 := by simp [jacobiNd_def]

/-- Value of `jacobiSc` at the origin. -/
@[simp] theorem jacobiSc_zero (τ : ℍ) : τ.jacobiSc 0 = 0 := by simp [jacobiSc_def]

/-- Value of `jacobiSd` at the origin. -/
@[simp] theorem jacobiSd_zero (τ : ℍ) : τ.jacobiSd 0 = 0 := by simp [jacobiSd_def]

/-- Value of `jacobiCd` at the origin. -/
@[simp] theorem jacobiCd_zero (τ : ℍ) : τ.jacobiCd 0 = 1 := by simp [jacobiCd_def]

/-- Value of `jacobiDc` at the origin. -/
@[simp] theorem jacobiDc_zero (τ : ℍ) : τ.jacobiDc 0 = 1 := by simp [jacobiDc_def]

/-- Oddness of `jacobiNs`. -/
@[simp] theorem jacobiNs_neg (τ : ℍ) (z : ℂ) : τ.jacobiNs (-z) = -τ.jacobiNs z := by
  simp [jacobiNs_def]

/-- Evenness of `jacobiNc`. -/
@[simp] theorem jacobiNc_neg (τ : ℍ) (z : ℂ) : τ.jacobiNc (-z) = τ.jacobiNc z := by
  simp [jacobiNc_def]

/-- Evenness of `jacobiNd`. -/
@[simp] theorem jacobiNd_neg (τ : ℍ) (z : ℂ) : τ.jacobiNd (-z) = τ.jacobiNd z := by
  simp [jacobiNd_def]

/-- Oddness of `jacobiSc`. -/
@[simp] theorem jacobiSc_neg (τ : ℍ) (z : ℂ) : τ.jacobiSc (-z) = -τ.jacobiSc z := by
  simp [jacobiSc_def, neg_div]

/-- Oddness of `jacobiSd`. -/
@[simp] theorem jacobiSd_neg (τ : ℍ) (z : ℂ) : τ.jacobiSd (-z) = -τ.jacobiSd z := by
  simp [jacobiSd_def, neg_div]

/-- Evenness of `jacobiCd`. -/
@[simp] theorem jacobiCd_neg (τ : ℍ) (z : ℂ) : τ.jacobiCd (-z) = τ.jacobiCd z := by
  simp [jacobiCd_def]

/-- Oddness of `jacobiCs`. -/
@[simp] theorem jacobiCs_neg (τ : ℍ) (z : ℂ) : τ.jacobiCs (-z) = -τ.jacobiCs z := by
  simp [jacobiCs_def, div_neg]

/-- Oddness of `jacobiDs`. -/
@[simp] theorem jacobiDs_neg (τ : ℍ) (z : ℂ) : τ.jacobiDs (-z) = -τ.jacobiDs z := by
  simp [jacobiDs_def, div_neg]

/-- Evenness of `jacobiDc`. -/
@[simp] theorem jacobiDc_neg (τ : ℍ) (z : ℂ) : τ.jacobiDc (-z) = τ.jacobiDc z := by
  simp [jacobiDc_def]

/-! ### Algebraic Quadratic Identities -/

private lemma jacobi_cn_sq_sub_k_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) :
    τ.jacobiDn z ^ 2 - τ.jacobiModulus ^ 2 * τ.jacobiCn z ^ 2 = τ.jacobiCompModulus ^ 2 := by
  have h1 := jacobiSn_sq_add_jacobiCn_sq τ hz
  have h2 := jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq τ hz
  have h3 := jacobiModulus_sq_add_jacobiCompModulus_sq τ
  linear_combination h2 - τ.jacobiModulus ^ 2 * h1 - h3

private lemma jacobi_dn_sq_sub_cn_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) :
    τ.jacobiDn z ^ 2 - τ.jacobiCn z ^ 2 = τ.jacobiCompModulus ^ 2 * τ.jacobiSn z ^ 2 := by
  have h1 := jacobiSn_sq_add_jacobiCn_sq τ hz
  have h2 := jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq τ hz
  have h3 := jacobiModulus_sq_add_jacobiCompModulus_sq τ
  linear_combination h2 - h1 - τ.jacobiSn z ^ 2 * h3

private lemma jacobi_k'_sq_add_k_sq_cn_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) :
    τ.jacobiCompModulus ^ 2 + τ.jacobiModulus ^ 2 * τ.jacobiCn z ^ 2 = τ.jacobiDn z ^ 2 := by
  linear_combination -(jacobi_cn_sq_sub_k_sq τ hz)

/-- Quadratic relation $\mathrm{nc}(z)^2 - \mathrm{sc}(z)^2 = 1$. -/
theorem jacobiNc_sq_sub_jacobiSc_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hcn : τ.jacobiCn z ≠ 0) : τ.jacobiNc z ^ 2 - τ.jacobiSc z ^ 2 = 1 := by
  rw [jacobiNc_def, jacobiSc_def]
  have h1 := jacobiSn_sq_add_jacobiCn_sq τ hz
  field_simp [hcn]
  linear_combination -h1

/-- Quadratic relation $\mathrm{dc}(z)^2 - k'(\tau)^2\,\mathrm{sc}(z)^2 = 1$. -/
theorem jacobiDc_sq_sub_compModulus_sq_mul_jacobiSc_sq (τ : ℍ) {z : ℂ}
    (hz : τ.IsRegularJacobiPoint z) (hcn : τ.jacobiCn z ≠ 0) :
    τ.jacobiDc z ^ 2 - τ.jacobiCompModulus ^ 2 * τ.jacobiSc z ^ 2 = 1 := by
  rw [jacobiDc_def, jacobiSc_def]
  have hid := jacobi_dn_sq_sub_cn_sq τ hz
  field_simp [hcn]
  linear_combination hid

/-- Quadratic relation $\mathrm{dc}(z)^2 - k'(\tau)^2\,\mathrm{nc}(z)^2 = k(\tau)^2$. -/
theorem jacobiDc_sq_sub_compModulus_sq_mul_jacobiNc_sq (τ : ℍ) {z : ℂ}
    (hz : τ.IsRegularJacobiPoint z) (hcn : τ.jacobiCn z ≠ 0) :
    τ.jacobiDc z ^ 2 - τ.jacobiCompModulus ^ 2 * τ.jacobiNc z ^ 2 = τ.jacobiModulus ^ 2 := by
  rw [jacobiDc_def, jacobiNc_def]
  have hid := jacobi_cn_sq_sub_k_sq τ hz
  field_simp [hcn]
  linear_combination hid

/-- Quadratic relation $\mathrm{ns}(z)^2 - \mathrm{cs}(z)^2 = 1$. -/
theorem jacobiNs_sq_sub_jacobiCs_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hsn : τ.jacobiSn z ≠ 0) : τ.jacobiNs z ^ 2 - τ.jacobiCs z ^ 2 = 1 := by
  rw [jacobiNs_def, jacobiCs_def]
  have h1 := jacobiSn_sq_add_jacobiCn_sq τ hz
  field_simp [hsn]
  linear_combination -h1

/-- Quadratic relation $\mathrm{ns}(z)^2 - \mathrm{ds}(z)^2 = k(\tau)^2$. -/
theorem jacobiNs_sq_sub_jacobiDs_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hsn : τ.jacobiSn z ≠ 0) : τ.jacobiNs z ^ 2 - τ.jacobiDs z ^ 2 = τ.jacobiModulus ^ 2 := by
  rw [jacobiNs_def, jacobiDs_def]
  have h2 := jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq τ hz
  field_simp [hsn]
  linear_combination -h2

/-- Quadratic relation $\mathrm{ds}(z)^2 - \mathrm{cs}(z)^2 = k'(\tau)^2$. -/
theorem jacobiDs_sq_sub_jacobiCs_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hsn : τ.jacobiSn z ≠ 0) :
    τ.jacobiDs z ^ 2 - τ.jacobiCs z ^ 2 = τ.jacobiCompModulus ^ 2 := by
  rw [jacobiDs_def, jacobiCs_def]
  have hid := jacobi_dn_sq_sub_cn_sq τ hz
  field_simp [hsn]
  linear_combination hid

/-- Quadratic relation $\mathrm{nd}(z)^2 - k(\tau)^2\,\mathrm{sd}(z)^2 = 1$. -/
theorem jacobiNd_sq_sub_modulus_sq_mul_jacobiSd_sq (τ : ℍ) {z : ℂ}
    (hz : τ.IsRegularJacobiPoint z) (hdn : τ.jacobiDn z ≠ 0) :
    τ.jacobiNd z ^ 2 - τ.jacobiModulus ^ 2 * τ.jacobiSd z ^ 2 = 1 := by
  rw [jacobiNd_def, jacobiSd_def]
  have h2 := jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq τ hz
  field_simp [hdn]
  linear_combination -h2

/-- Quadratic relation $\mathrm{cd}(z)^2 + k'(\tau)^2\,\mathrm{sd}(z)^2 = 1$. -/
theorem jacobiCd_sq_add_compModulus_sq_mul_jacobiSd_sq (τ : ℍ) {z : ℂ}
    (hz : τ.IsRegularJacobiPoint z) (hdn : τ.jacobiDn z ≠ 0) :
    τ.jacobiCd z ^ 2 + τ.jacobiCompModulus ^ 2 * τ.jacobiSd z ^ 2 = 1 := by
  rw [jacobiCd_def, jacobiSd_def]
  have hid := jacobi_dn_sq_sub_cn_sq τ hz
  field_simp [hdn]
  linear_combination -hid

/-- Quadratic relation $k'(\tau)^2\,\mathrm{nd}(z)^2 + k(\tau)^2\,\mathrm{cd}(z)^2 = 1$. -/
theorem compModulus_sq_mul_jacobiNd_sq_add_modulus_sq_mul_jacobiCd_sq (τ : ℍ) {z : ℂ}
    (hz : τ.IsRegularJacobiPoint z) (hdn : τ.jacobiDn z ≠ 0) :
    τ.jacobiCompModulus ^ 2 * τ.jacobiNd z ^ 2 + τ.jacobiModulus ^ 2 * τ.jacobiCd z ^ 2 = 1 := by
  rw [jacobiNd_def, jacobiCd_def]
  have hid := jacobi_k'_sq_add_k_sq_cn_sq τ hz
  field_simp [hdn]
  exact hid

/-! ### Complex Derivatives and Meromorphicity -/

/-- $\frac{d}{dz}\mathrm{nc}(z, k(\tau)) = \mathrm{sc}(z, k(\tau))\,\mathrm{dc}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiNc (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hcn : τ.jacobiCn z ≠ 0) : HasDerivAt τ.jacobiNc (τ.jacobiSc z * τ.jacobiDc z) z := by
  rw [funext (jacobiNc_def τ), jacobiSc_def, jacobiDc_def]
  refine ((hasDerivAt_jacobiCn τ hz).inv hcn).congr_deriv ?_
  field_simp [hcn]

/-- $\frac{d}{dz}\mathrm{sc}(z, k(\tau)) = \mathrm{nc}(z, k(\tau))\,\mathrm{dc}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiSc (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hcn : τ.jacobiCn z ≠ 0) : HasDerivAt τ.jacobiSc (τ.jacobiNc z * τ.jacobiDc z) z := by
  rw [funext (jacobiSc_def τ), jacobiNc_def, jacobiDc_def]
  refine ((hasDerivAt_jacobiSn τ hz).div (hasDerivAt_jacobiCn τ hz) hcn).congr_deriv ?_
  have h1 := jacobiSn_sq_add_jacobiCn_sq τ hz
  field_simp [hcn]
  linear_combination τ.jacobiDn z * h1

/-- $\frac{d}{dz}\mathrm{dc}(z, k(\tau)) = k'(\tau)^2\,\mathrm{sc}(z)\,\mathrm{nc}(z)$. -/
theorem hasDerivAt_jacobiDc (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hcn : τ.jacobiCn z ≠ 0) :
    HasDerivAt τ.jacobiDc (τ.jacobiCompModulus ^ 2 * τ.jacobiSc z * τ.jacobiNc z) z := by
  rw [funext (jacobiDc_def τ), jacobiSc_def, jacobiNc_def]
  refine ((hasDerivAt_jacobiDn τ hz).div (hasDerivAt_jacobiCn τ hz) hcn).congr_deriv ?_
  have hid := jacobi_cn_sq_sub_k_sq τ hz
  field_simp [hcn]
  linear_combination τ.jacobiSn z * hid

/-- $\frac{d}{dz}\mathrm{ns}(z, k(\tau)) = -\mathrm{cs}(z, k(\tau))\,\mathrm{ds}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiNs (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hsn : τ.jacobiSn z ≠ 0) : HasDerivAt τ.jacobiNs (-τ.jacobiCs z * τ.jacobiDs z) z := by
  rw [funext (jacobiNs_def τ), jacobiCs_def, jacobiDs_def]
  refine ((hasDerivAt_jacobiSn τ hz).inv hsn).congr_deriv ?_
  field_simp [hsn]

/-- $\frac{d}{dz}\mathrm{cs}(z, k(\tau)) = -\mathrm{ns}(z, k(\tau))\,\mathrm{ds}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiCs (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hsn : τ.jacobiSn z ≠ 0) : HasDerivAt τ.jacobiCs (-τ.jacobiNs z * τ.jacobiDs z) z := by
  rw [funext (jacobiCs_def τ), jacobiNs_def, jacobiDs_def]
  refine ((hasDerivAt_jacobiCn τ hz).div (hasDerivAt_jacobiSn τ hz) hsn).congr_deriv ?_
  have h1 := jacobiSn_sq_add_jacobiCn_sq τ hz
  field_simp [hsn]
  linear_combination -τ.jacobiDn z * h1

/-- $\frac{d}{dz}\mathrm{ds}(z, k(\tau)) = -\mathrm{cs}(z, k(\tau))\,\mathrm{ns}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiDs (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hsn : τ.jacobiSn z ≠ 0) : HasDerivAt τ.jacobiDs (-τ.jacobiCs z * τ.jacobiNs z) z := by
  rw [funext (jacobiDs_def τ), jacobiCs_def, jacobiNs_def]
  refine ((hasDerivAt_jacobiDn τ hz).div (hasDerivAt_jacobiSn τ hz) hsn).congr_deriv ?_
  have h2 := jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq τ hz
  field_simp [hsn]
  linear_combination -τ.jacobiCn z * h2

/-- $\frac{d}{dz}\mathrm{nd}(z, k(\tau)) = k(\tau)^2\,\mathrm{cd}(z)\,\mathrm{sd}(z)$. -/
theorem hasDerivAt_jacobiNd (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hdn : τ.jacobiDn z ≠ 0) :
    HasDerivAt τ.jacobiNd (τ.jacobiModulus ^ 2 * τ.jacobiCd z * τ.jacobiSd z) z := by
  rw [funext (jacobiNd_def τ), jacobiCd_def, jacobiSd_def]
  refine ((hasDerivAt_jacobiDn τ hz).inv hdn).congr_deriv ?_
  field_simp [hdn]

/-- $\frac{d}{dz}\mathrm{cd}(z, k(\tau)) = -k'(\tau)^2\,\mathrm{nd}(z)\,\mathrm{sd}(z)$. -/
theorem hasDerivAt_jacobiCd (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hdn : τ.jacobiDn z ≠ 0) :
    HasDerivAt τ.jacobiCd (-τ.jacobiCompModulus ^ 2 * τ.jacobiNd z * τ.jacobiSd z) z := by
  rw [funext (jacobiCd_def τ), jacobiNd_def, jacobiSd_def]
  refine ((hasDerivAt_jacobiCn τ hz).div (hasDerivAt_jacobiDn τ hz) hdn).congr_deriv ?_
  have hid := jacobi_cn_sq_sub_k_sq τ hz
  field_simp [hdn]
  linear_combination -τ.jacobiSn z * hid

/-- $\frac{d}{dz}\mathrm{sd}(z, k(\tau)) = \mathrm{cd}(z, k(\tau))\,\mathrm{nd}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiSd (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z)
    (hdn : τ.jacobiDn z ≠ 0) : HasDerivAt τ.jacobiSd (τ.jacobiCd z * τ.jacobiNd z) z := by
  rw [funext (jacobiSd_def τ), jacobiCd_def, jacobiNd_def]
  refine ((hasDerivAt_jacobiSn τ hz).div (hasDerivAt_jacobiDn τ hz) hdn).congr_deriv ?_
  have h2 := jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq τ hz
  field_simp [hdn]
  linear_combination τ.jacobiCn z * h2

/-- `τ.jacobiNs` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiNs (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiNs z₀ := by
  rw [funext (jacobiNs_def τ)]; exact (meromorphicAt_jacobiSn τ z₀).inv

/-- `τ.jacobiNc` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiNc (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiNc z₀ := by
  rw [funext (jacobiNc_def τ)]; exact (meromorphicAt_jacobiCn τ z₀).inv

/-- `τ.jacobiNd` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiNd (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiNd z₀ := by
  rw [funext (jacobiNd_def τ)]; exact (meromorphicAt_jacobiDn τ z₀).inv

/-- `τ.jacobiSc` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiSc (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiSc z₀ := by
  rw [funext (jacobiSc_def τ)]
  exact (meromorphicAt_jacobiSn τ z₀).div (meromorphicAt_jacobiCn τ z₀)

/-- `τ.jacobiSd` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiSd (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiSd z₀ := by
  rw [funext (jacobiSd_def τ)]
  exact (meromorphicAt_jacobiSn τ z₀).div (meromorphicAt_jacobiDn τ z₀)

/-- `τ.jacobiCd` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiCd (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiCd z₀ := by
  rw [funext (jacobiCd_def τ)]
  exact (meromorphicAt_jacobiCn τ z₀).div (meromorphicAt_jacobiDn τ z₀)

/-- `τ.jacobiCs` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiCs (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiCs z₀ := by
  rw [funext (jacobiCs_def τ)]
  exact (meromorphicAt_jacobiCn τ z₀).div (meromorphicAt_jacobiSn τ z₀)

/-- `τ.jacobiDs` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiDs (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiDs z₀ := by
  rw [funext (jacobiDs_def τ)]
  exact (meromorphicAt_jacobiDn τ z₀).div (meromorphicAt_jacobiSn τ z₀)

/-- `τ.jacobiDc` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiDc (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiDc z₀ := by
  rw [funext (jacobiDc_def τ)]
  exact (meromorphicAt_jacobiDn τ z₀).div (meromorphicAt_jacobiCn τ z₀)

/-! ### Jacobi Imaginary $S$-Transformation ($\tau \mapsto -1/\tau$) -/

private lemma cpow_half_ne_zero (τ : ℍ) : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h0
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero
    ((Complex.cpow_eq_zero_iff _ _).mp h0).1

private lemma cpow_half_sq (τ : ℍ) :
    ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -Complex.I * (τ : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow (-Complex.I * (τ : ℂ)) two_ne_zero

private lemma theta00_S_zero (τ : ℍ) :
    theta00 (ModularGroup.S • τ) 0 = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta00 τ 0 := by
  simpa using theta00_S τ 0

private lemma theta01_S_zero (τ : ℍ) :
    theta01 (ModularGroup.S • τ) 0 = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta10 τ 0 := by
  simpa using theta01_S τ 0

private lemma theta10_S_zero (τ : ℍ) :
    theta10 (ModularGroup.S • τ) 0 = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta01 τ 0 := by
  simpa using theta10_S τ 0

/-- Under $S(\tau) = -1/\tau$, the elliptic modulus satisfies $k(-1/\tau) = k'(\tau)$. -/
theorem jacobiModulus_S (τ : ℍ) : (ModularGroup.S • τ).jacobiModulus = τ.jacobiCompModulus := by
  rw [jacobiModulus_def, jacobiCompModulus_def, theta10_S_zero, theta00_S_zero, mul_pow, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (cpow_half_ne_zero τ))

/-- Under $S(\tau) = -1/\tau$, the complementary modulus satisfies $k'(-1/\tau) = k(\tau)$. -/
theorem jacobiCompModulus_S (τ : ℍ) :
    (ModularGroup.S • τ).jacobiCompModulus = τ.jacobiModulus := by
  rw [jacobiCompModulus_def, jacobiModulus_def, theta01_S_zero, theta00_S_zero, mul_pow, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (cpow_half_ne_zero τ))

/-- Normalized theta-coordinate transformation under $S$:
$w(-1/\tau, z) = w(\tau, i z) / \tau$. -/
theorem jacobiThetaCoord_S (τ : ℍ) (z : ℂ) :
    (ModularGroup.S • τ).jacobiThetaCoord z = τ.jacobiThetaCoord (Complex.I * z) / (τ : ℂ) := by
  rw [jacobiThetaCoord_def, jacobiThetaCoord_def, theta00_S_zero, mul_pow, cpow_half_sq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, theta00_zero_ne_zero τ, τ.ne_zero, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

/-- Regularity characterization under $S(\tau) = -1/\tau$:
$z$ is regular for $-1/\tau$ iff $\theta_{10}(\tau, w(\tau, i z)) \neq 0$. -/
theorem isRegularJacobiPoint_S_iff (τ : ℍ) (z : ℂ) :
    (ModularGroup.S • τ).IsRegularJacobiPoint z ↔
      theta10 τ (τ.jacobiThetaCoord (Complex.I * z)) ≠ 0 := by
  rw [isRegularJacobiPoint_iff, jacobiThetaCoord_S, theta01_S]
  have hc : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
      cexp (π * Complex.I * τ.jacobiThetaCoord (Complex.I * z) ^ 2 / (τ : ℂ)) ≠ 0 :=
    mul_ne_zero (cpow_half_ne_zero τ) (Complex.exp_ne_zero _)
  exact mul_ne_zero_iff_left hc

private lemma theta10_ne_zero_of_jacobiCn_ne_zero (τ : ℍ) {u : ℂ} (hc : τ.jacobiCn u ≠ 0) :
    theta10 τ (τ.jacobiThetaCoord u) ≠ 0 := by
  intro h0
  apply hc
  rw [jacobiCn_def, h0, zero_div, mul_zero]

private lemma theta00_ne_zero_of_jacobiDn_ne_zero (τ : ℍ) {u : ℂ} (hd : τ.jacobiDn u ≠ 0) :
    theta00 τ (τ.jacobiThetaCoord u) ≠ 0 := by
  intro h0
  apply hd
  rw [jacobiDn_def, h0, zero_div, mul_zero]

/-- Jacobi imaginary transformation for $\mathrm{sn}$:
$\mathrm{sn}(z, k(-1/\tau)) = -i\,\mathrm{sc}(i z, k(\tau))$. -/
theorem jacobiSn_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiSn z = -Complex.I * τ.jacobiSc (Complex.I * z) := by
  have h10 := theta10_ne_zero_of_jacobiCn_ne_zero τ hc
  have h01 := (isRegularJacobiPoint_iff τ (Complex.I * z)).mp hz
  have hcp := cpow_half_ne_zero τ
  rw [neg_mul] at hcp
  rw [jacobiSn_def, jacobiSc_def, jacobiSn_def, jacobiCn_def, jacobiThetaCoord_S,
    theta00_S_zero, theta10_S_zero, theta11_S, theta01_S]
  field_simp [cpow_half_ne_zero τ, hcp, Complex.exp_ne_zero _, theta00_zero_ne_zero τ,
    theta01_zero_ne_zero τ, theta10_zero_ne_zero τ, h01, h10]

/-- Jacobi imaginary transformation for $\mathrm{cn}$:
$\mathrm{cn}(z, k(-1/\tau)) = \mathrm{nc}(i z, k(\tau))$. -/
theorem jacobiCn_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiCn z = τ.jacobiNc (Complex.I * z) := by
  have h10 := theta10_ne_zero_of_jacobiCn_ne_zero τ hc
  have h01 := (isRegularJacobiPoint_iff τ (Complex.I * z)).mp hz
  have hcp := cpow_half_ne_zero τ
  rw [neg_mul] at hcp
  rw [jacobiCn_def, jacobiNc_def, jacobiCn_def, jacobiThetaCoord_S,
    theta01_S_zero, theta10_S_zero, theta10_S, theta01_S]
  field_simp [cpow_half_ne_zero τ, hcp, Complex.exp_ne_zero _, theta01_zero_ne_zero τ,
    theta10_zero_ne_zero τ, h01, h10]

/-- Jacobi imaginary transformation for $\mathrm{dn}$:
$\mathrm{dn}(z, k(-1/\tau)) = \mathrm{dc}(i z, k(\tau))$. -/
theorem jacobiDn_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiDn z = τ.jacobiDc (Complex.I * z) := by
  have h10 := theta10_ne_zero_of_jacobiCn_ne_zero τ hc
  have h01 := (isRegularJacobiPoint_iff τ (Complex.I * z)).mp hz
  have hcp := cpow_half_ne_zero τ
  rw [neg_mul] at hcp
  rw [jacobiDn_def, jacobiDc_def, jacobiDn_def, jacobiCn_def, jacobiThetaCoord_S,
    theta01_S_zero, theta00_S_zero, theta00_S, theta01_S]
  field_simp [cpow_half_ne_zero τ, hcp, Complex.exp_ne_zero _, theta00_zero_ne_zero τ,
    theta01_zero_ne_zero τ, theta10_zero_ne_zero τ, h01, h10]

/-- Jacobi imaginary transformation for $\mathrm{sc}$:
$\mathrm{sc}(z, k(-1/\tau)) = -i\,\mathrm{sn}(i z, k(\tau))$. -/
theorem jacobiSc_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiSc z = -Complex.I * τ.jacobiSn (Complex.I * z) := by
  rw [jacobiSc_def, jacobiSn_S τ hz hc, jacobiCn_S τ hz hc, jacobiSc_def, jacobiNc_def]
  field_simp [hc]

/-- Jacobi imaginary transformation for $\mathrm{nc}$:
$\mathrm{nc}(z, k(-1/\tau)) = \mathrm{cn}(i z, k(\tau))$. -/
theorem jacobiNc_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiNc z = τ.jacobiCn (Complex.I * z) := by
  rw [jacobiNc_def, jacobiCn_S τ hz hc, jacobiNc_def, inv_inv]

/-- Jacobi imaginary transformation for $\mathrm{dc}$:
$\mathrm{dc}(z, k(-1/\tau)) = \mathrm{dn}(i z, k(\tau))$. -/
theorem jacobiDc_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiDc z = τ.jacobiDn (Complex.I * z) := by
  rw [jacobiDc_def, jacobiDn_S τ hz hc, jacobiCn_S τ hz hc, jacobiDc_def, jacobiNc_def]
  field_simp [hc]

/-- Jacobi imaginary transformation for $\mathrm{cs}$:
$\mathrm{cs}(z, k(-1/\tau)) = i\,\mathrm{ns}(i z, k(\tau))$. -/
theorem jacobiCs_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) (hs : τ.jacobiSn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiCs z = Complex.I * τ.jacobiNs (Complex.I * z) := by
  rw [jacobiCs_def, jacobiCn_S τ hz hc, jacobiSn_S τ hz hc, jacobiNc_def, jacobiSc_def,
    jacobiNs_def]
  field_simp [hc, hs, Complex.I_ne_zero]
  rw [Complex.I_sq]

/-- Jacobi imaginary transformation for $\mathrm{ds}$:
$\mathrm{ds}(z, k(-1/\tau)) = i\,\mathrm{ds}(i z, k(\tau))$. -/
theorem jacobiDs_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) (hs : τ.jacobiSn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiDs z = Complex.I * τ.jacobiDs (Complex.I * z) := by
  rw [jacobiDs_def, jacobiDn_S τ hz hc, jacobiSn_S τ hz hc, jacobiDc_def, jacobiSc_def,
    jacobiDs_def]
  field_simp [hc, hs, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

/-- Jacobi imaginary transformation for $\mathrm{ns}$:
$\mathrm{ns}(z, k(-1/\tau)) = i\,\mathrm{cs}(i z, k(\tau))$. -/
theorem jacobiNs_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) (hs : τ.jacobiSn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiNs z = Complex.I * τ.jacobiCs (Complex.I * z) := by
  rw [jacobiNs_def, jacobiSn_S τ hz hc, jacobiSc_def, jacobiCs_def]
  field_simp [hc, hs, Complex.I_ne_zero]
  rw [Complex.I_sq]

/-- Jacobi imaginary transformation for $\mathrm{nd}$:
$\mathrm{nd}(z, k(-1/\tau)) = \mathrm{cd}(i z, k(\tau))$. -/
theorem jacobiNd_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) (hd : τ.jacobiDn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiNd z = τ.jacobiCd (Complex.I * z) := by
  rw [jacobiNd_def, jacobiDn_S τ hz hc, jacobiDc_def, jacobiCd_def]
  field_simp [hc, hd]

/-- Jacobi imaginary transformation for $\mathrm{cd}$:
$\mathrm{cd}(z, k(-1/\tau)) = \mathrm{nd}(i z, k(\tau))$. -/
theorem jacobiCd_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) (hd : τ.jacobiDn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiCd z = τ.jacobiNd (Complex.I * z) := by
  rw [jacobiCd_def, jacobiCn_S τ hz hc, jacobiDn_S τ hz hc, jacobiNc_def, jacobiDc_def,
    jacobiNd_def]
  field_simp [hc, hd]

/-- Jacobi imaginary transformation for $\mathrm{sd}$:
$\mathrm{sd}(z, k(-1/\tau)) = -i\,\mathrm{sd}(i z, k(\tau))$. -/
theorem jacobiSd_S (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint (Complex.I * z))
    (hc : τ.jacobiCn (Complex.I * z) ≠ 0) (hd : τ.jacobiDn (Complex.I * z) ≠ 0) :
    (ModularGroup.S • τ).jacobiSd z = -Complex.I * τ.jacobiSd (Complex.I * z) := by
  rw [jacobiSd_def, jacobiSn_S τ hz hc, jacobiDn_S τ hz hc, jacobiSc_def, jacobiDc_def,
    jacobiSd_def]
  field_simp [hc, hd]

/-! ### Modular $T$-Transformation ($\tau \mapsto \tau + 1$) -/

private lemma exp_pi_I_div_four_ne_zero : cexp (π * Complex.I / 4) ≠ 0 := Complex.exp_ne_zero _

private lemma exp_pi_I_div_four_sq : cexp (π * Complex.I / 4) ^ 2 = Complex.I := by
  rw [← Complex.exp_natCast_mul]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast; ring

/-- Under $T(\tau) = \tau + 1$, the modulus satisfies $k(\tau + 1) = i\,k(\tau) / k'(\tau)$. -/
theorem jacobiModulus_T (τ : ℍ) :
    (ModularGroup.T • τ).jacobiModulus = Complex.I * (τ.jacobiModulus / τ.jacobiCompModulus) := by
  rw [jacobiModulus_def, jacobiModulus_def, jacobiCompModulus_def, theta10_T, theta00_T, mul_pow,
    exp_pi_I_div_four_sq]
  field_simp [theta00_zero_ne_zero τ, theta01_zero_ne_zero τ]

/-- Under $T(\tau) = \tau + 1$, the complementary modulus satisfies
$k'(\tau + 1) = 1 / k'(\tau)$. -/
theorem jacobiCompModulus_T (τ : ℍ) :
    (ModularGroup.T • τ).jacobiCompModulus = 1 / τ.jacobiCompModulus := by
  rw [jacobiCompModulus_def, jacobiCompModulus_def, theta01_T, theta00_T]
  field_simp [theta00_zero_ne_zero τ, theta01_zero_ne_zero τ]

/-- Normalized theta-coordinate transformation under $T$:
$w(\tau + 1, k'(\tau) z) = w(\tau, z)$. -/
theorem jacobiThetaCoord_T (τ : ℍ) (z : ℂ) :
    (ModularGroup.T • τ).jacobiThetaCoord (τ.jacobiCompModulus * z) = τ.jacobiThetaCoord z := by
  rw [jacobiThetaCoord_def, jacobiThetaCoord_def, jacobiCompModulus_def, theta00_T]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, theta00_zero_ne_zero τ, theta01_zero_ne_zero τ]

/-- Regularity characterization under $T(\tau) = \tau + 1$:
$k'(\tau) z$ is regular for $\tau + 1$ iff $\theta_{00}(\tau, w(\tau, z)) \neq 0$. -/
theorem isRegularJacobiPoint_T_iff (τ : ℍ) (z : ℂ) :
    (ModularGroup.T • τ).IsRegularJacobiPoint (τ.jacobiCompModulus * z) ↔
      theta00 τ (τ.jacobiThetaCoord z) ≠ 0 := by
  rw [isRegularJacobiPoint_iff, jacobiThetaCoord_T, theta01_T]

/-- Modular $T$-transformation for $\mathrm{sn}$:
$\mathrm{sn}(k'(\tau) z, k(\tau + 1)) = k'(\tau)\,\mathrm{sd}(z, k(\tau))$. -/
theorem jacobiSn_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0) :
    (ModularGroup.T • τ).jacobiSn (τ.jacobiCompModulus * z) =
      τ.jacobiCompModulus * τ.jacobiSd z := by
  have h00 := theta00_ne_zero_of_jacobiDn_ne_zero τ hd
  have h01 := (isRegularJacobiPoint_iff τ z).mp hz
  rw [jacobiSn_def, jacobiSd_def, jacobiSn_def, jacobiDn_def, jacobiThetaCoord_T,
    jacobiCompModulus_def, theta00_T, theta10_T, theta11_T, theta01_T]
  field_simp [exp_pi_I_div_four_ne_zero, theta00_zero_ne_zero τ, theta01_zero_ne_zero τ,
    theta10_zero_ne_zero τ, h00, h01]

/-- Modular $T$-transformation for $\mathrm{cn}$:
$\mathrm{cn}(k'(\tau) z, k(\tau + 1)) = \mathrm{cd}(z, k(\tau))$. -/
theorem jacobiCn_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0) :
    (ModularGroup.T • τ).jacobiCn (τ.jacobiCompModulus * z) = τ.jacobiCd z := by
  have h00 := theta00_ne_zero_of_jacobiDn_ne_zero τ hd
  have h01 := (isRegularJacobiPoint_iff τ z).mp hz
  rw [jacobiCn_def, jacobiCd_def, jacobiCn_def, jacobiDn_def, jacobiThetaCoord_T,
    theta01_T, theta10_T, theta10_T, theta01_T]
  field_simp [exp_pi_I_div_four_ne_zero, theta00_zero_ne_zero τ, theta01_zero_ne_zero τ,
    theta10_zero_ne_zero τ, h00, h01]

/-- Modular $T$-transformation for $\mathrm{dn}$:
$\mathrm{dn}(k'(\tau) z, k(\tau + 1)) = \mathrm{nd}(z, k(\tau))$. -/
theorem jacobiDn_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0) :
    (ModularGroup.T • τ).jacobiDn (τ.jacobiCompModulus * z) = τ.jacobiNd z := by
  have h00 := theta00_ne_zero_of_jacobiDn_ne_zero τ hd
  have h01 := (isRegularJacobiPoint_iff τ z).mp hz
  rw [jacobiDn_def, jacobiNd_def, jacobiDn_def, jacobiThetaCoord_T,
    theta01_T, theta00_T, theta00_T, theta01_T]
  field_simp [theta00_zero_ne_zero τ, theta01_zero_ne_zero τ, h00, h01]

/-- Modular $T$-transformation for $\mathrm{sc}$:
$\mathrm{sc}(k'(\tau) z, k(\tau + 1)) = k'(\tau)\,\mathrm{sc}(z, k(\tau))$. -/
theorem jacobiSc_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0)
    (hc : τ.jacobiCn z ≠ 0) :
    (ModularGroup.T • τ).jacobiSc (τ.jacobiCompModulus * z) =
      τ.jacobiCompModulus * τ.jacobiSc z := by
  rw [jacobiSc_def, jacobiSn_T τ hz hd, jacobiCn_T τ hz hd, jacobiSd_def, jacobiCd_def,
    jacobiSc_def]
  field_simp [hd, hc]

/-- Modular $T$-transformation for $\mathrm{nc}$:
$\mathrm{nc}(k'(\tau) z, k(\tau + 1)) = \mathrm{dc}(z, k(\tau))$. -/
theorem jacobiNc_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0)
    (hc : τ.jacobiCn z ≠ 0) :
    (ModularGroup.T • τ).jacobiNc (τ.jacobiCompModulus * z) = τ.jacobiDc z := by
  rw [jacobiNc_def, jacobiCn_T τ hz hd, jacobiCd_def, jacobiDc_def]
  field_simp [hd, hc]

/-- Modular $T$-transformation for $\mathrm{dc}$:
$\mathrm{dc}(k'(\tau) z, k(\tau + 1)) = \mathrm{nc}(z, k(\tau))$. -/
theorem jacobiDc_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0)
    (hc : τ.jacobiCn z ≠ 0) :
    (ModularGroup.T • τ).jacobiDc (τ.jacobiCompModulus * z) = τ.jacobiNc z := by
  rw [jacobiDc_def, jacobiDn_T τ hz hd, jacobiCn_T τ hz hd, jacobiNd_def, jacobiCd_def,
    jacobiNc_def]
  field_simp [hd, hc]

/-- Modular $T$-transformation for $\mathrm{cs}$:
$\mathrm{cs}(k'(\tau) z, k(\tau + 1)) = k'(\tau)^{-1}\,\mathrm{cs}(z, k(\tau))$. -/
theorem jacobiCs_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0)
    (hs : τ.jacobiSn z ≠ 0) :
    (ModularGroup.T • τ).jacobiCs (τ.jacobiCompModulus * z) =
      (τ.jacobiCompModulus)⁻¹ * τ.jacobiCs z := by
  rw [jacobiCs_def, jacobiCn_T τ hz hd, jacobiSn_T τ hz hd, jacobiCd_def, jacobiSd_def,
    jacobiCs_def]
  field_simp [jacobiCompModulus_ne_zero τ, hd, hs]

/-- Modular $T$-transformation for $\mathrm{ds}$:
$\mathrm{ds}(k'(\tau) z, k(\tau + 1)) = k'(\tau)^{-1}\,\mathrm{ns}(z, k(\tau))$. -/
theorem jacobiDs_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0)
    (hs : τ.jacobiSn z ≠ 0) :
    (ModularGroup.T • τ).jacobiDs (τ.jacobiCompModulus * z) =
      (τ.jacobiCompModulus)⁻¹ * τ.jacobiNs z := by
  rw [jacobiDs_def, jacobiDn_T τ hz hd, jacobiSn_T τ hz hd, jacobiNd_def, jacobiSd_def,
    jacobiNs_def]
  field_simp [jacobiCompModulus_ne_zero τ, hd, hs]

/-- Modular $T$-transformation for $\mathrm{ns}$:
$\mathrm{ns}(k'(\tau) z, k(\tau + 1)) = k'(\tau)^{-1}\,\mathrm{ds}(z, k(\tau))$. -/
theorem jacobiNs_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0)
    (hs : τ.jacobiSn z ≠ 0) :
    (ModularGroup.T • τ).jacobiNs (τ.jacobiCompModulus * z) =
      (τ.jacobiCompModulus)⁻¹ * τ.jacobiDs z := by
  rw [jacobiNs_def, jacobiSn_T τ hz hd, jacobiSd_def, jacobiDs_def]
  field_simp [jacobiCompModulus_ne_zero τ, hd, hs]

/-- Modular $T$-transformation for $\mathrm{nd}$:
$\mathrm{nd}(k'(\tau) z, k(\tau + 1)) = \mathrm{dn}(z, k(\tau))$. -/
theorem jacobiNd_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0) :
    (ModularGroup.T • τ).jacobiNd (τ.jacobiCompModulus * z) = τ.jacobiDn z := by
  rw [jacobiNd_def, jacobiDn_T τ hz hd, jacobiNd_def, inv_inv]

/-- Modular $T$-transformation for $\mathrm{cd}$:
$\mathrm{cd}(k'(\tau) z, k(\tau + 1)) = \mathrm{cn}(z, k(\tau))$. -/
theorem jacobiCd_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0) :
    (ModularGroup.T • τ).jacobiCd (τ.jacobiCompModulus * z) = τ.jacobiCn z := by
  rw [jacobiCd_def, jacobiCn_T τ hz hd, jacobiDn_T τ hz hd, jacobiCd_def, jacobiNd_def]
  field_simp [hd]

/-- Modular $T$-transformation for $\mathrm{sd}$:
$\mathrm{sd}(k'(\tau) z, k(\tau + 1)) = k'(\tau)\,\mathrm{sn}(z, k(\tau))$. -/
theorem jacobiSd_T (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) (hd : τ.jacobiDn z ≠ 0) :
    (ModularGroup.T • τ).jacobiSd (τ.jacobiCompModulus * z) =
      τ.jacobiCompModulus * τ.jacobiSn z := by
  rw [jacobiSd_def, jacobiSn_T τ hz hd, jacobiDn_T τ hz hd, jacobiSd_def, jacobiNd_def]
  field_simp [hd]

end UpperHalfPlane
