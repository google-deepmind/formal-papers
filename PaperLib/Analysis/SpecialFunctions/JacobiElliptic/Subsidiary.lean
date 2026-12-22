module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subsidiary Jacobi elliptic functions in Glaisher notation

In Glaisher's notation (DLMF §22.2), the subsidiary Jacobi elliptic functions of a real argument
`u` and modulus `k` are the quotients and reciprocals of `sn`, `cn`, and `dn` with denominator
`sn`:

* `jacobiDs k u = jacobiDn k u / jacobiSn k u` (`ds(u, k)`);
* `jacobiNs k u = (jacobiSn k u)⁻¹` (`ns(u, k)`);
* `jacobiCs k u = jacobiCn k u / jacobiSn k u` (`cs(u, k)`).

Away from the zeros of `jacobiSn k`, these functions satisfy Pythagorean identities, closed-form
first derivatives, and autonomous first- and second-order polynomial differential equations, which
simplify further in the lemniscatic case `k ^ 2 = 1 / 2`.

## Main declarations

* `TauCeti.Real.jacobiDs`, `TauCeti.Real.jacobiNs`, `TauCeti.Real.jacobiCs`: Glaisher subsidiary
  Jacobi elliptic functions `ds`, `ns`, `cs`, together with unfolding `_def` lemmas.
* `TauCeti.Real.jacobiDs_neg`, `TauCeti.Real.jacobiNs_neg`, `TauCeti.Real.jacobiCs_neg`: oddness
  in the real argument.
* `TauCeti.Real.jacobiDs_neg_modulus`, `TauCeti.Real.jacobiNs_neg_modulus`,
  `TauCeti.Real.jacobiCs_neg_modulus`: evenness in the modulus.
* `TauCeti.Real.jacobiDs_sq_add_sq`, `TauCeti.Real.jacobiNs_sq_sub_jacobiCs_sq`,
  `TauCeti.Real.jacobiDs_sq_sub_jacobiCs_sq`: Pythagorean identities away from the poles.
* `TauCeti.Real.hasDerivAt_jacobiDs`, `TauCeti.Real.hasDerivAt_jacobiNs`,
  `TauCeti.Real.hasDerivAt_jacobiCs`: first-order derivatives for `k ^ 2 < 1` and
  `jacobiSn k u ≠ 0`.
* `TauCeti.Real.deriv_jacobiDs_sq`, `TauCeti.Real.hasDerivAt_deriv_jacobiDs`,
  `TauCeti.Real.deriv_jacobiDs_sq_lemniscatic`,
  `TauCeti.Real.hasDerivAt_deriv_jacobiDs_lemniscatic`,
  `TauCeti.Real.deriv_jacobiNs_add_jacobiCs_sq_lemniscatic`,
  `TauCeti.Real.hasDerivAt_deriv_jacobiNs_add_jacobiCs_lemniscatic`: first-order and second-order
  autonomous nonlinear differential equations, including the lemniscatic specialization
  `k ^ 2 = 1 / 2`.

## References

* NIST *Digital Library of Mathematical Functions*, §§22.2, 22.6, 22.13,
  <https://dlmf.nist.gov/22>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Chapter XXII.
* Sirendaoreji, *Variable separated ODE method--A powerful tool for testing traveling wave
  solutions of nonlinear equations*, arXiv:1811.05406 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace TauCeti.Real

open _root_.Real Filter Topology

/-! ### Definitions -/

/-- **The Glaisher subsidiary Jacobi elliptic function** `ds(u, k) = dn(u, k) / sn(u, k)`
(DLMF §22.2). -/
def jacobiDs (k u : ℝ) : ℝ := jacobiDn k u / jacobiSn k u

/-- **The Glaisher subsidiary Jacobi elliptic function** `ns(u, k) = (sn(u, k))⁻¹`
(DLMF §22.2). -/
def jacobiNs (k u : ℝ) : ℝ := (jacobiSn k u)⁻¹

/-- **The Glaisher subsidiary Jacobi elliptic function** `cs(u, k) = cn(u, k) / sn(u, k)`
(DLMF §22.2). -/
def jacobiCs (k u : ℝ) : ℝ := jacobiCn k u / jacobiSn k u

theorem jacobiDs_def (k u : ℝ) : jacobiDs k u = jacobiDn k u / jacobiSn k u := (rfl)

theorem jacobiNs_def (k u : ℝ) : jacobiNs k u = (jacobiSn k u)⁻¹ := (rfl)

theorem jacobiCs_def (k u : ℝ) : jacobiCs k u = jacobiCn k u / jacobiSn k u := (rfl)

/-! ### Parity, periodicity, and special values -/

/-- `ds` is odd in its argument: `ds(-u, k) = -ds(u, k)`. -/
@[simp]
theorem jacobiDs_neg (k u : ℝ) : jacobiDs k (-u) = -jacobiDs k u := by
  simp [jacobiDs_def, div_neg]

/-- `ns` is odd in its argument: `ns(-u, k) = -ns(u, k)`. -/
@[simp]
theorem jacobiNs_neg (k u : ℝ) : jacobiNs k (-u) = -jacobiNs k u := by
  simp [jacobiNs_def]

/-- `cs` is odd in its argument: `cs(-u, k) = -cs(u, k)`. -/
@[simp]
theorem jacobiCs_neg (k u : ℝ) : jacobiCs k (-u) = -jacobiCs k u := by
  simp [jacobiCs_def, div_neg]

/-- `ds` is even in the modulus: `ds(u, -k) = ds(u, k)`. -/
@[simp]
theorem jacobiDs_neg_modulus (k : ℝ) : jacobiDs (-k) = jacobiDs k := by
  ext u
  simp [jacobiDs_def]

/-- `ns` is even in the modulus: `ns(u, -k) = ns(u, k)`. -/
@[simp]
theorem jacobiNs_neg_modulus (k : ℝ) : jacobiNs (-k) = jacobiNs k := by
  ext u
  simp [jacobiNs_def]

/-- `cs` is even in the modulus: `cs(u, -k) = cs(u, k)`. -/
@[simp]
theorem jacobiCs_neg_modulus (k : ℝ) : jacobiCs (-k) = jacobiCs k := by
  ext u
  simp [jacobiCs_def]

/-- `ds` changes sign under a shift by `2K`: `ds(u + 2K, k) = -ds(u, k)`. -/
theorem jacobiDs_antiperiodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Antiperiodic (jacobiDs k) (2 * legendreK k) := fun u ↦ by
  simp [jacobiDs_def, jacobiDn_periodic hk u, jacobiSn_antiperiodic hk u, div_neg]

/-- `ns` changes sign under a shift by `2K`: `ns(u + 2K, k) = -ns(u, k)`. -/
theorem jacobiNs_antiperiodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Antiperiodic (jacobiNs k) (2 * legendreK k) := fun u ↦ by
  simp [jacobiNs_def, jacobiSn_antiperiodic hk u]

/-- `cs` has period `2K`: `cs(u + 2K, k) = cs(u, k)`. -/
theorem jacobiCs_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiCs k) (2 * legendreK k) := fun u ↦ by
  simp [jacobiCs_def, jacobiCn_antiperiodic hk u, jacobiSn_antiperiodic hk u]

/-- `ds` has period `4K`. -/
theorem jacobiDs_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiDs k) (4 * legendreK k) := by
  have h := (jacobiDs_antiperiodic hk).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- `ns` has period `4K`. -/
theorem jacobiNs_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiNs k) (4 * legendreK k) := by
  have h := (jacobiNs_antiperiodic hk).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

@[simp]
theorem jacobiDs_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiDs k (legendreK k) = √(1 - k ^ 2) := by
  simp [jacobiDs_def, hk]

@[simp]
theorem jacobiNs_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiNs k (legendreK k) = 1 := by
  simp [jacobiNs_def, hk]

@[simp]
theorem jacobiCs_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiCs k (legendreK k) = 0 := by
  simp [jacobiCs_def, hk]

@[simp]
theorem jacobiDs_zero_modulus : jacobiDs 0 = fun u ↦ (sin u)⁻¹ := by
  ext u
  simp [jacobiDs_def]

@[simp]
theorem jacobiNs_zero_modulus : jacobiNs 0 = fun u ↦ (sin u)⁻¹ := by
  ext u
  simp [jacobiNs_def]

@[simp]
theorem jacobiCs_zero_modulus : jacobiCs 0 = fun u ↦ cos u / sin u := by
  ext u
  simp [jacobiCs_def]

/-! ### Pythagorean identities -/

/-- The Pythagorean relation `ds² + k² = ns²` (DLMF §22.6(i)). -/
theorem jacobiDs_sq_add_sq {k u : ℝ} (hk : k ^ 2 ≤ 1) (hsn : jacobiSn k u ≠ 0) :
    jacobiDs k u ^ 2 + k ^ 2 = jacobiNs k u ^ 2 := by
  rw [jacobiDs_def, jacobiNs_def, div_pow, inv_pow]
  field_simp [hsn]
  linarith [jacobiDn_sq_add_sq_mul_jacobiSn_sq hk u]

/-- The Pythagorean relation `ns² - cs² = 1` (DLMF §22.6(i)). -/
theorem jacobiNs_sq_sub_jacobiCs_sq {k u : ℝ} (hsn : jacobiSn k u ≠ 0) :
    jacobiNs k u ^ 2 - jacobiCs k u ^ 2 = 1 := by
  rw [jacobiNs_def, jacobiCs_def, inv_pow, div_pow, inv_eq_one_div, ← sub_div,
    div_eq_one_iff_eq (pow_ne_zero 2 hsn)]
  linarith [jacobiSn_sq_add_jacobiCn_sq k u]

/-- The Pythagorean relation `ds² - cs² = 1 - k²` (DLMF §22.6(i)). -/
theorem jacobiDs_sq_sub_jacobiCs_sq {k u : ℝ} (hk : k ^ 2 ≤ 1) (hsn : jacobiSn k u ≠ 0) :
    jacobiDs k u ^ 2 - jacobiCs k u ^ 2 = 1 - k ^ 2 := by
  linarith [jacobiDs_sq_add_sq hk hsn, jacobiNs_sq_sub_jacobiCs_sq hsn]

/-! ### First-order derivatives -/

/-- `ds′ = -cs · ns` away from the zeros of `sn` (DLMF §22.13(i)). -/
theorem hasDerivAt_jacobiDs {k u : ℝ} (hk : k ^ 2 < 1) (hsn : jacobiSn k u ≠ 0) :
    HasDerivAt (jacobiDs k) (-jacobiCs k u * jacobiNs k u) u := by
  have h := (hasDerivAt_jacobiDn hk u).div (hasDerivAt_jacobiSn hk u) hsn
  refine h.congr_of_eventuallyEq (.of_forall (jacobiDs_def k)) |>.congr_deriv ?_
  rw [jacobiCs_def, jacobiNs_def]
  have hpyth := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  field_simp [hsn]
  linear_combination -jacobiCn k u * hpyth

/-- `ns′ = -cs · ds` away from the zeros of `sn` (DLMF §22.13(i)). -/
theorem hasDerivAt_jacobiNs {k u : ℝ} (hk : k ^ 2 < 1) (hsn : jacobiSn k u ≠ 0) :
    HasDerivAt (jacobiNs k) (-jacobiCs k u * jacobiDs k u) u := by
  have h := (hasDerivAt_jacobiSn hk u).inv hsn
  refine h.congr_of_eventuallyEq (.of_forall (jacobiNs_def k)) |>.congr_deriv ?_
  rw [jacobiCs_def, jacobiDs_def]
  field_simp [hsn]

/-- `cs′ = -ns · ds` away from the zeros of `sn` (DLMF §22.13(i)). -/
theorem hasDerivAt_jacobiCs {k u : ℝ} (hk : k ^ 2 < 1) (hsn : jacobiSn k u ≠ 0) :
    HasDerivAt (jacobiCs k) (-jacobiNs k u * jacobiDs k u) u := by
  have h := (hasDerivAt_jacobiCn hk u).div (hasDerivAt_jacobiSn hk u) hsn
  refine h.congr_of_eventuallyEq (.of_forall (jacobiCs_def k)) |>.congr_deriv ?_
  rw [jacobiNs_def, jacobiDs_def]
  have hpyth := jacobiSn_sq_add_jacobiCn_sq k u
  field_simp [hsn]
  linear_combination -jacobiDn k u * hpyth

/-! ### Autonomous first- and second-order differential equations -/

/-- **The first-order differential equation of `ds`** (DLMF §22.13(ii)):
`(ds′)² = (ds² - (1 - k²))(ds² + k²)`. -/
theorem deriv_jacobiDs_sq {k u : ℝ} (hk : k ^ 2 < 1) (hsn : jacobiSn k u ≠ 0) :
    deriv (jacobiDs k) u ^ 2 =
      (jacobiDs k u ^ 2 - (1 - k ^ 2)) * (jacobiDs k u ^ 2 + k ^ 2) := by
  rw [(hasDerivAt_jacobiDs hk hsn).deriv, neg_mul, neg_sq, mul_pow,
    jacobiDs_sq_add_sq hk.le hsn]
  have hcs : jacobiCs k u ^ 2 = jacobiDs k u ^ 2 - (1 - k ^ 2) := by
    linarith [jacobiDs_sq_sub_jacobiCs_sq hk.le hsn]
  rw [hcs]

/-- **The second-order differential equation of `ds`**:
`ds′′ = ds · (2 ds² + 2 k² - 1)` away from the zeros of `sn`. -/
theorem hasDerivAt_deriv_jacobiDs {k u : ℝ} (hk : k ^ 2 < 1) (hsn : jacobiSn k u ≠ 0) :
    HasDerivAt (deriv (jacobiDs k))
      (jacobiDs k u * (2 * jacobiDs k u ^ 2 + 2 * k ^ 2 - 1)) u := by
  have hev : ∀ᶠ v in 𝓝 u, deriv (jacobiDs k) v = -jacobiCs k v * jacobiNs k v := by
    filter_upwards [(continuous_jacobiSn k).continuousAt.eventually_ne hsn] with v hv
    exact (hasDerivAt_jacobiDs hk hv).deriv
  have h := ((hasDerivAt_jacobiCs hk hsn).neg.mul (hasDerivAt_jacobiNs hk hsn))
  refine h.congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hns : jacobiNs k u ^ 2 = jacobiDs k u ^ 2 + k ^ 2 :=
    (jacobiDs_sq_add_sq hk.le hsn).symm
  have hcs : jacobiCs k u ^ 2 = jacobiDs k u ^ 2 - (1 - k ^ 2) := by
    linarith [jacobiDs_sq_sub_jacobiCs_sq hk.le hsn]
  calc
    -(-jacobiNs k u * jacobiDs k u) * jacobiNs k u +
        -jacobiCs k u * (-jacobiCs k u * jacobiDs k u)
      = jacobiDs k u * (jacobiNs k u ^ 2 + jacobiCs k u ^ 2) := by ring
    _ = jacobiDs k u * (2 * jacobiDs k u ^ 2 + 2 * k ^ 2 - 1) := by
      rw [hns, hcs]
      ring

/-- **Lemniscatic first-order differential equation of `ds`**: for `k² = 1 / 2` and `sn(u, k) ≠ 0`,
`(ds′)² = ds⁴ - 1 / 4`. -/
theorem deriv_jacobiDs_sq_lemniscatic {k u : ℝ} (hk : k ^ 2 = 1 / 2) (hsn : jacobiSn k u ≠ 0) :
    deriv (jacobiDs k) u ^ 2 = jacobiDs k u ^ 4 - 1 / 4 := by
  have hk1 : k ^ 2 < 1 := by linarith
  rw [deriv_jacobiDs_sq hk1 hsn, hk]
  ring

/-- **Lemniscatic second-order differential equation of `ds`**: for `k² = 1 / 2` and `sn(u, k) ≠ 0`,
`ds′′ = 2 ds³`. -/
theorem hasDerivAt_deriv_jacobiDs_lemniscatic {k u : ℝ} (hk : k ^ 2 = 1 / 2)
    (hsn : jacobiSn k u ≠ 0) :
    HasDerivAt (deriv (jacobiDs k)) (2 * jacobiDs k u ^ 3) u := by
  have hk1 : k ^ 2 < 1 := by linarith
  refine (hasDerivAt_deriv_jacobiDs hk1 hsn).congr_deriv ?_
  rw [hk]
  ring

/-- **Lemniscatic first-order differential equation of `ns + cs`**: for `k² = 1 / 2` and
`sn(u, k) ≠ 0`, `((ns + cs)′)² = (1 / 4)(ns + cs)⁴ + 1 / 4`. -/
theorem deriv_jacobiNs_add_jacobiCs_sq_lemniscatic {k u : ℝ} (hk : k ^ 2 = 1 / 2)
    (hsn : jacobiSn k u ≠ 0) :
    deriv (fun v ↦ jacobiNs k v + jacobiCs k v) u ^ 2 =
      (1 / 4) * (jacobiNs k u + jacobiCs k u) ^ 4 + 1 / 4 := by
  have hk1 : k ^ 2 < 1 := by linarith
  have hd : HasDerivAt (fun v ↦ jacobiNs k v + jacobiCs k v)
      (-(jacobiNs k u + jacobiCs k u) * jacobiDs k u) u := by
    refine ((hasDerivAt_jacobiNs hk1 hsn).add (hasDerivAt_jacobiCs hk1 hsn)).congr_deriv ?_
    ring
  rw [hd.deriv]
  have h1 : jacobiNs k u ^ 2 + jacobiCs k u ^ 2 = 2 * jacobiDs k u ^ 2 := by
    linarith [jacobiDs_sq_add_sq hk1.le hsn, jacobiDs_sq_sub_jacobiCs_sq hk1.le hsn]
  have h2 : jacobiNs k u ^ 2 - jacobiCs k u ^ 2 = 1 := jacobiNs_sq_sub_jacobiCs_sq hsn
  calc
    (-(jacobiNs k u + jacobiCs k u) * jacobiDs k u) ^ 2
      = (1 / 2) * (jacobiNs k u + jacobiCs k u) ^ 2 *
          (jacobiNs k u ^ 2 + jacobiCs k u ^ 2) := by
      rw [h1]
      ring
    _ = (1 / 4) * (jacobiNs k u + jacobiCs k u) ^ 4 +
          (1 / 4) * (jacobiNs k u ^ 2 - jacobiCs k u ^ 2) ^ 2 := by ring
    _ = (1 / 4) * (jacobiNs k u + jacobiCs k u) ^ 4 + 1 / 4 := by rw [h2]; ring

/-- **Lemniscatic second-order differential equation of `ns + cs`**: for `k² = 1 / 2` and
`sn(u, k) ≠ 0`, `(ns + cs)′′ = (1 / 2)(ns + cs)³`. -/
theorem hasDerivAt_deriv_jacobiNs_add_jacobiCs_lemniscatic {k u : ℝ} (hk : k ^ 2 = 1 / 2)
    (hsn : jacobiSn k u ≠ 0) :
    HasDerivAt (deriv (fun v ↦ jacobiNs k v + jacobiCs k v))
      ((1 / 2) * (jacobiNs k u + jacobiCs k u) ^ 3) u := by
  have hk1 : k ^ 2 < 1 := by linarith
  have hderiv : ∀ {v : ℝ}, jacobiSn k v ≠ 0 →
      HasDerivAt (fun t ↦ jacobiNs k t + jacobiCs k t)
        (-(jacobiNs k v + jacobiCs k v) * jacobiDs k v) v := fun hv ↦ by
    refine ((hasDerivAt_jacobiNs hk1 hv).add (hasDerivAt_jacobiCs hk1 hv)).congr_deriv ?_
    ring
  have hev : ∀ᶠ v in 𝓝 u,
      deriv (fun t ↦ jacobiNs k t + jacobiCs k t) v =
        -(jacobiNs k v + jacobiCs k v) * jacobiDs k v := by
    filter_upwards [(continuous_jacobiSn k).continuousAt.eventually_ne hsn] with v hv
    exact (hderiv hv).deriv
  have h := (hderiv hsn).neg.mul (hasDerivAt_jacobiDs hk1 hsn)
  refine h.congr_of_eventuallyEq hev |>.congr_deriv ?_
  have h1 : jacobiNs k u ^ 2 + jacobiCs k u ^ 2 = 2 * jacobiDs k u ^ 2 := by
    linarith [jacobiDs_sq_add_sq hk1.le hsn, jacobiDs_sq_sub_jacobiCs_sq hk1.le hsn]
  calc
    -(-(jacobiNs k u + jacobiCs k u) * jacobiDs k u) * jacobiDs k u +
        -(jacobiNs k u + jacobiCs k u) * (-jacobiCs k u * jacobiNs k u)
      = (1 / 2) * (jacobiNs k u + jacobiCs k u) *
          (2 * jacobiDs k u ^ 2 + 2 * jacobiNs k u * jacobiCs k u) := by ring
    _ = (1 / 2) * (jacobiNs k u + jacobiCs k u) ^ 3 := by
      rw [← h1]
      ring

end TauCeti.Real
