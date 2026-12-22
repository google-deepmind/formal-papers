module
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
import PaperLib.NumberTheory.ModularForms.MumfordTheta.Duplication
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-! # Theta-Function Realization of Complex Jacobi Elliptic Functions
Realizes $\mathrm{sn}(z, k(\tau))$, $\mathrm{cn}(z, k(\tau))$, and $\mathrm{dn}(z, k(\tau))$
($\tau \in \mathbb{H}$) via Mumford's theta functions (Lawden 1989, Ch. 2; Whittaker & Watson,
Ch. 21–22): moduli $k(\tau), k'(\tau)$, quartic and derivative identities, $q$-products,
Pythagorean and ODE laws, meromorphicity, punctured nonvanishing, surjectivity of $k(it)$ on
$(0, 1)$, and real-axis agreement with `TauCeti.Real.jacobiSn`, `jacobiCn`, and `jacobiDn`.

## References

* Arindam Chakraborty, *Witt type Realizations of 2-D Cayley-Klein Algebras with non-zero
  curvatures*, arXiv:2512.00064 (2025) (source licensed under CC BY 4.0).
-/
public section
open Asymptotics Complex Filter PaperLib.UpperHalfPlane Set Topology
open scoped ModularForm Real UpperHalfPlane
namespace UpperHalfPlane

/-- Jacobi elliptic modulus $k(\tau) = \theta_{10}(\tau, 0)^2 / \theta_{00}(\tau, 0)^2$. -/
noncomputable def jacobiModulus (τ : ℍ) : ℂ := theta10 τ 0 ^ 2 / theta00 τ 0 ^ 2

/-- Defining formula for `UpperHalfPlane.jacobiModulus`. -/
theorem jacobiModulus_def (τ : ℍ) : τ.jacobiModulus = theta10 τ 0 ^ 2 / theta00 τ 0 ^ 2 := (rfl)

/-- Complementary Jacobi modulus $k'(\tau) = \theta_{01}(\tau, 0)^2 / \theta_{00}(\tau, 0)^2$. -/
noncomputable def jacobiCompModulus (τ : ℍ) : ℂ := theta01 τ 0 ^ 2 / theta00 τ 0 ^ 2

/-- Defining formula for `UpperHalfPlane.jacobiCompModulus`. -/
theorem jacobiCompModulus_def (τ : ℍ) :
    τ.jacobiCompModulus = theta01 τ 0 ^ 2 / theta00 τ 0 ^ 2 := (rfl)

/-- Nonvanishing of $k(\tau)$ on $\mathbb{H}$. -/
theorem jacobiModulus_ne_zero (τ : ℍ) : τ.jacobiModulus ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (theta10_zero_ne_zero τ)) (pow_ne_zero 2 (theta00_zero_ne_zero τ))

/-- Nonvanishing of $k'(\tau)$ on $\mathbb{H}$. -/
theorem jacobiCompModulus_ne_zero (τ : ℍ) : τ.jacobiCompModulus ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (theta01_zero_ne_zero τ)) (pow_ne_zero 2 (theta00_zero_ne_zero τ))

/-- Jacobi's four-square identity $\theta_{10}(0)^4 + \theta_{01}(0)^4 = \theta_{00}(0)^4$. -/
theorem theta10_zero_pow_four_add_theta01_zero_pow_four (τ : ℍ) :
    theta10 τ 0 ^ 4 + theta01 τ 0 ^ 4 = theta00 τ 0 ^ 4 := by
  have h1 := theta00_sq_add_theta01_sq_eq τ 0; have h2 := theta00_sq_sub_theta01_sq_eq τ 0
  have h3 := theta10_sq_add_theta11_sq_eq τ 0; simp only [mul_zero, theta11_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1 h2 h3
  have h12 : (theta00 τ 0 ^ 2 + theta01 τ 0 ^ 2) * (theta00 τ 0 ^ 2 - theta01 τ 0 ^ 2) =
      (2 * theta10 (scalePos 2 two_pos τ) 0 * theta00 (scalePos 2 two_pos τ) 0) ^ 2 := by
    rw [h1, h2]; ring
  rw [← h3] at h12; linear_combination -h12

/-- Pythagorean relation $k(\tau)^2 + k'(\tau)^2 = 1$. -/
@[simp] theorem jacobiModulus_sq_add_jacobiCompModulus_sq (τ : ℍ) :
    τ.jacobiModulus ^ 2 + τ.jacobiCompModulus ^ 2 = 1 := by
  rw [jacobiModulus_def, jacobiCompModulus_def]
  calc _ = (theta10 τ 0 ^ 4 + theta01 τ 0 ^ 4) / theta00 τ 0 ^ 4 := by ring
    _ = 1 := by rw [theta10_zero_pow_four_add_theta01_zero_pow_four,
      div_self (pow_ne_zero 4 (theta00_zero_ne_zero τ))]

/-- Formula $\theta_{11}'(\tau, 0) = -\pi\theta_{00}(0)\theta_{01}(0)\theta_{10}(0)$. -/
theorem theta11_deriv_zero_eq_neg_pi_mul_triple (τ : ℍ) :
    deriv (theta11 τ) 0 = -Real.pi * theta00 τ 0 * theta01 τ 0 * theta10 τ 0 := by
  rw [deriv_theta11_zero_eq, theta00_zero_eq_eta, theta01_zero_eq_eta, theta10_zero_eq_eta]
  field_simp [ModularForm.eta_ne_zero τ.im_pos,
    ModularForm.eta_ne_zero (show 0 < ((τ : ℂ) / 2).im by simpa using τ.im_pos),
    ModularForm.eta_ne_zero (show 0 < (2 * (τ : ℂ)).im by simpa using τ.im_pos)]

private lemma tprod_div_pow_four {f g : ℕ → ℂ} (hf : Multipliable f) (hg : Multipliable g)
    (hg0 : ∏' n : ℕ, g n ≠ 0) :
    ∏' n : ℕ, (f n / g n) ^ 4 = ((∏' n : ℕ, f n) / ∏' n : ℕ, g n) ^ 4 := by
  have hfg := hf.div₀ hg hg0; have h2 := hfg.mul hfg
  have h4 : (∏' n : ℕ, f n / g n) ^ 4 = ∏' n : ℕ, (f n / g n) ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]; simp_rw [pow_add, pow_two]
    rw [← hfg.tprod_mul hfg, ← h2.tprod_mul h2]
  rw [← h4, hf.tprod_div₀ hg hg0]

private lemma tprod_theta_setup (τ : ℍ) : let s := cexp (π * Complex.I * (τ : ℂ))
    ‖s‖ < 1 ∧ ‖s ^ 2‖ < 1 ∧ (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ≠ 0 ∧
      theta00 τ 0 = (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) ∧
      cexp (2 * π * Complex.I * (τ : ℂ)) = s ^ 2 := by
  intro s
  have hs := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr τ.im_pos
  have hs2 : ‖s ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero
  have hq := Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq (τ : ℂ)
  have h00 : theta00 τ 0 = (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 *
      ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by simpa only [hq] using theta00_zero_eq_tprod τ
  exact ⟨hs, hs2, fun h0 ↦ theta00_zero_ne_zero τ (by rw [h00, h0, zero_pow two_ne_zero, zero_mul]),
    h00, hq⟩

/-- Product formula $k(\tau) = 4 q^{1/2} \prod_{n=0}^\infty ((1+q^{2n+2})/(1+q^{2n+1}))^4$. -/
theorem jacobiModulus_eq_tprod (τ : ℍ) :
    τ.jacobiModulus = 4 * cexp (Real.pi * Complex.I * (τ : ℂ) / 2) *
      ∏' n : ℕ, ((1 + cexp (Real.pi * Complex.I * (τ : ℂ)) ^ (2 * n + 2)) /
        (1 + cexp (Real.pi * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) ^ 4 := by
  obtain ⟨hs, hs2, hodd_ne, h00, hq⟩ := tprod_theta_setup τ; set s := cexp (π * Complex.I * (τ : ℂ))
  have hm_even : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 2) := by
    simpa only [← pow_mul, mul_add, mul_one] using TauCeti.multipliable_one_add_pow hs2
  have hdiv := tprod_div_pow_four hm_even (TauCeti.multipliable_one_add_pow_odd hs) hodd_ne
  have hq2 : cexp (2 * π * Complex.I * (2 * (τ : ℂ))) = (s ^ 2) ^ 2 := by
    rw [← hq, ← exp_natCast_mul]; congr 1; push_cast; ring
  have h10 : theta10 τ 0 = 2 * cexp (π * Complex.I * (τ : ℂ) / 4) *
      (∏' n : ℕ, (1 + s ^ (2 * n + 2))) ^ 2 * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    rw [theta10_zero_eq_tprod, hq, hq2, ← TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow hs2]
    simp_rw [show ∀ n : ℕ, (s ^ 2) ^ (n + 1) = s ^ (2 * n + 2) from
      fun n ↦ by rw [← pow_mul, mul_add, mul_one]]; ring
  have hexp : cexp (π * Complex.I * (τ : ℂ) / 4) ^ 2 = cexp (π * Complex.I * (τ : ℂ) / 2) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [jacobiModulus_def, h10, h00, hdiv]; dsimp only [s] at *
  field_simp [TauCeti.tprod_one_sub_pow_ne_zero hs2, hodd_ne]; rw [hexp]; ring

/-- Product formula $k'(\tau) = \prod_{n=0}^\infty ((1-q^{2n+1})/(1+q^{2n+1}))^4$. -/
theorem jacobiCompModulus_eq_tprod (τ : ℍ) :
    τ.jacobiCompModulus = ∏' n : ℕ, ((1 - cexp (Real.pi * Complex.I * (τ : ℂ)) ^ (2 * n + 1)) /
      (1 + cexp (Real.pi * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) ^ 4 := by
  obtain ⟨hs, hs2, hodd_ne, h00, hq⟩ := tprod_theta_setup τ; set s := cexp (π * Complex.I * (τ : ℂ))
  have hdiv := tprod_div_pow_four (TauCeti.multipliable_one_sub_pow_odd hs)
    (TauCeti.multipliable_one_add_pow_odd hs) hodd_ne
  have h01 : theta01 τ 0 = (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 *
      ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by simpa only [hq] using theta01_zero_eq_tprod τ
  rw [jacobiCompModulus_def, h01, h00, hdiv]; dsimp only [s] at *
  field_simp [TauCeti.tprod_one_sub_pow_ne_zero hs2, hodd_ne]

/-- Normalized theta-coordinate map $z \mapsto z / (\pi\,\theta_{00}(\tau, 0)^2)$. -/
noncomputable def jacobiThetaCoord (τ : ℍ) (z : ℂ) : ℂ := z / ((Real.pi : ℂ) * theta00 τ 0 ^ 2)

/-- Defining formula for `UpperHalfPlane.jacobiThetaCoord`. -/
theorem jacobiThetaCoord_def (τ : ℍ) (z : ℂ) :
    τ.jacobiThetaCoord z = z / ((Real.pi : ℂ) * theta00 τ 0 ^ 2) := (rfl)

/-- The normalized theta coordinate vanishes at $z = 0$. -/
@[simp] theorem jacobiThetaCoord_zero (τ : ℍ) : τ.jacobiThetaCoord 0 = 0 := zero_div _

/-- Oddness of `jacobiThetaCoord`. -/
@[simp] theorem jacobiThetaCoord_neg (τ : ℍ) (z : ℂ) :
    τ.jacobiThetaCoord (-z) = -τ.jacobiThetaCoord z := neg_div _ _

private lemma pi_mul_theta00_sq_ne_zero (τ : ℍ) : (Real.pi : ℂ) * theta00 τ 0 ^ 2 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (pow_ne_zero 2 (theta00_zero_ne_zero τ))

/-- Regularity locus $\theta_{01}(\tau, z / (\pi\,\theta_{00}(\tau, 0)^2)) \neq 0$. -/
def IsRegularJacobiPoint (τ : ℍ) (z : ℂ) : Prop := theta01 τ (τ.jacobiThetaCoord z) ≠ 0

/-- Characterization of `UpperHalfPlane.IsRegularJacobiPoint`. -/
@[simp] theorem isRegularJacobiPoint_iff (τ : ℍ) (z : ℂ) :
    τ.IsRegularJacobiPoint z ↔ theta01 τ (τ.jacobiThetaCoord z) ≠ 0 := Iff.rfl

/-- The origin $z = 0$ is always a regular Jacobi point. -/
theorem isRegularJacobiPoint_zero (τ : ℍ) : τ.IsRegularJacobiPoint 0 := by
  simpa using theta01_zero_ne_zero τ

/-- Regularity is invariant under negation. -/
theorem isRegularJacobiPoint_neg (τ : ℍ) (z : ℂ) :
    τ.IsRegularJacobiPoint (-z) ↔ τ.IsRegularJacobiPoint z := by simp [isRegularJacobiPoint_iff]

/-- Complex Jacobi elliptic sine $\mathrm{sn}(z, k(\tau))$ via Mumford theta functions. -/
noncomputable def jacobiSn (τ : ℍ) (z : ℂ) : ℂ := -(theta00 τ 0 / theta10 τ 0) *
    (theta11 τ (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z))

/-- Defining formula for `UpperHalfPlane.jacobiSn`. -/
theorem jacobiSn_def (τ : ℍ) (z : ℂ) : τ.jacobiSn z = -(theta00 τ 0 / theta10 τ 0) *
    (theta11 τ (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z)) := (rfl)

/-- Complex Jacobi elliptic cosine $\mathrm{cn}(z, k(\tau))$ via Mumford theta functions. -/
noncomputable def jacobiCn (τ : ℍ) (z : ℂ) : ℂ := (theta01 τ 0 / theta10 τ 0) *
    (theta10 τ (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z))

/-- Defining formula for `UpperHalfPlane.jacobiCn`. -/
theorem jacobiCn_def (τ : ℍ) (z : ℂ) : τ.jacobiCn z = (theta01 τ 0 / theta10 τ 0) *
    (theta10 τ (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z)) := (rfl)

/-- Complex Jacobi elliptic delta-amplitude $\mathrm{dn}(z, k(\tau))$ via theta functions. -/
noncomputable def jacobiDn (τ : ℍ) (z : ℂ) : ℂ := (theta01 τ 0 / theta00 τ 0) *
    (theta00 τ (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z))

/-- Defining formula for `UpperHalfPlane.jacobiDn`. -/
theorem jacobiDn_def (τ : ℍ) (z : ℂ) : τ.jacobiDn z = (theta01 τ 0 / theta00 τ 0) *
    (theta00 τ (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z)) := (rfl)

/-- Value of `jacobiSn` at the origin. -/
@[simp] theorem jacobiSn_zero (τ : ℍ) : τ.jacobiSn 0 = 0 := by simp [jacobiSn_def]

/-- Value of `jacobiCn` at the origin. -/
@[simp] theorem jacobiCn_zero (τ : ℍ) : τ.jacobiCn 0 = 1 := by
  simp [jacobiCn_def]; field_simp [theta10_zero_ne_zero τ, theta01_zero_ne_zero τ]

/-- Value of `jacobiDn` at the origin. -/
@[simp] theorem jacobiDn_zero (τ : ℍ) : τ.jacobiDn 0 = 1 := by
  simp [jacobiDn_def]; field_simp [theta00_zero_ne_zero τ, theta01_zero_ne_zero τ]

/-- Oddness of `jacobiSn`. -/
@[simp] theorem jacobiSn_neg (τ : ℍ) (z : ℂ) : τ.jacobiSn (-z) = -τ.jacobiSn z := by
  simp [jacobiSn_def, neg_div]

/-- Evenness of `jacobiCn`. -/
@[simp] theorem jacobiCn_neg (τ : ℍ) (z : ℂ) : τ.jacobiCn (-z) = τ.jacobiCn z := by
  simp [jacobiCn_def]

/-- Evenness of `jacobiDn`. -/
@[simp] theorem jacobiDn_neg (τ : ℍ) (z : ℂ) : τ.jacobiDn (-z) = τ.jacobiDn z := by
  simp [jacobiDn_def]

private lemma theta11_shifts (τ : ℍ) (x : ℂ) :
    theta11 τ (x - 1 / 2) = theta10 τ x ∧
    theta11 τ (x - (τ : ℂ) / 2) =
      Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * x) * theta01 τ x ∧
    theta11 τ (x + (1 + (τ : ℂ)) / 2) =
      -cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * x) * theta00 τ x ∧
    theta11 τ (x - (1 + (τ : ℂ)) / 2) =
      cexp (-π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * x) * theta00 τ x := by
  have h3 : ∀ y : ℂ, theta11 τ (y + (1 + (τ : ℂ)) / 2) =
      -cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * y) * theta00 τ y := fun y ↦ by
    rw [show y + (1 + (τ : ℂ)) / 2 = (y + (τ : ℂ) / 2) + 1 / 2 by ring, theta11_add_half,
      theta10_add_half_tau]; ring
  exact ⟨by rw [show x - 1 / 2 = -(-x + 1 / 2) by ring, theta11_neg, theta11_add_half, theta10_neg,
              neg_neg],
    by rw [show x - (τ : ℂ) / 2 = -(-x + (τ : ℂ) / 2) by ring, theta11_neg, theta11_add_half_tau,
         theta01_neg, show -π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * -x =
           -π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * x by ring]; ring, h3 x,
    by rw [show x - (1 + (τ : ℂ)) / 2 = -(-x + (1 + (τ : ℂ)) / 2) by ring, theta11_neg, h3 (-x),
         theta00_neg, neg_mul, neg_neg, show -π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * -x =
           -π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * x by ring]⟩

private lemma cexp_pair {a b e : ℂ} (h : a + b = e) : cexp a * cexp b = cexp e := by
  rw [← Complex.exp_add, h]

private lemma i_cexp_pair {a b e : ℂ} (h : a + b = e) :
    (-Complex.I * cexp a) * (Complex.I * cexp b) = cexp e := by
  calc _ = (-Complex.I * Complex.I) * (cexp a * cexp b) := by ring
    _ = _ := by rw [← Complex.exp_add, h]; simp

private lemma i_cexp_quad {a b c d e : ℂ} (h : a + b + c + d = e) :
    (cexp a * (-Complex.I * cexp b)) * (cexp c * (Complex.I * cexp d)) = cexp e := by
  calc _ = (-Complex.I * Complex.I) * (cexp a * cexp b * cexp c * cexp d) := by ring
    _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, h]; simp

private lemma theta11_pairs (τ : ℍ) (x : ℂ) :
    theta11 τ (x + (τ : ℂ) / 2) * theta11 τ (x - (τ : ℂ) / 2) =
      cexp (-π * Complex.I * (τ : ℂ) / 2) * theta01 τ x ^ 2 ∧
    theta11 τ (x + (1 + (τ : ℂ)) / 2) * theta11 τ (x - (1 + (τ : ℂ)) / 2) =
      -cexp (-π * Complex.I * (τ : ℂ) / 2) * theta00 τ x ^ 2 ∧
    theta11 τ ((1 - (τ : ℂ)) / 2) = -cexp (-π * Complex.I * (τ : ℂ) / 4) * theta00 τ 0 := by
  let q := -π * Complex.I * (τ : ℂ) / 4; refine ⟨?_, ?_, ?_⟩
  · rw [theta11_add_half_tau, (theta11_shifts τ x).2.1]
    linear_combination (theta01 τ x ^ 2) * i_cexp_pair (a := q - π * Complex.I * x)
      (b := q + π * Complex.I * x) (e := -π * Complex.I * (τ : ℂ) / 2) (by dsimp only [q]; ring)
  · rw [(theta11_shifts τ x).2.2.1, (theta11_shifts τ x).2.2.2]
    linear_combination -(theta00 τ x ^ 2) * cexp_pair (a := q - π * Complex.I * x)
      (b := q + π * Complex.I * x) (e := -π * Complex.I * (τ : ℂ) / 2) (by dsimp only [q]; ring)
  · rw [show (1 - (τ : ℂ)) / 2 = -(1 + (τ : ℂ)) / 2 + 1 by ring, theta11_add_one,
      show -(1 + (τ : ℂ)) / 2 = -((1 + (τ : ℂ)) / 2) by ring, theta11_neg, neg_neg,
      show (1 + (τ : ℂ)) / 2 = 0 + (1 + (τ : ℂ)) / 2 by ring, (theta11_shifts τ 0).2.2.1]; simp

private lemma riemann_theta11_eq (τ : ℍ) (u v w r : ℂ) {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℂ}
    (ha₁ : u + v = a₁ := by ring) (ha₂ : u - v = a₂ := by ring) (ha₃ : w + r = a₃ := by ring)
    (ha₄ : w - r = a₄ := by ring) (hb₁ : u + w = b₁ := by ring) (hb₂ : u - w = b₂ := by ring)
    (hb₃ : v + r = b₃ := by ring) (hb₄ : v - r = b₄ := by ring) (hc₁ : u + r = c₁ := by ring)
    (hc₂ : u - r = c₂ := by ring) (hc₃ : v + w = c₃ := by ring) (hc₄ : v - w = c₄ := by ring) :
    theta11 τ a₁ * theta11 τ a₂ * theta11 τ a₃ * theta11 τ a₄ =
      theta11 τ b₁ * theta11 τ b₂ * theta11 τ b₃ * theta11 τ b₄ -
        theta11 τ c₁ * theta11 τ c₂ * theta11 τ c₃ * theta11 τ c₄ := by
  rw [← ha₁, ← ha₂, ← ha₃, ← ha₄, ← hb₁, ← hb₂, ← hb₃, ← hb₄, ← hc₁, ← hc₂, ← hc₃, ← hc₄]
  simpa only [← theta11_eq_jacobiOddTheta] using jacobiOddTheta_riemann_addition τ u v w r

/-- First Pythagorean identity $\mathrm{sn}(z, k(\tau))^2 + \mathrm{cn}(z, k(\tau))^2 = 1$. -/
theorem jacobiSn_sq_add_jacobiCn_sq (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) :
    τ.jacobiSn z ^ 2 + τ.jacobiCn z ^ 2 = 1 := by
  set x := τ.jacobiThetaCoord z
  have hr : theta11 τ x * theta11 τ x * theta11 τ (0 + (1 + (τ : ℂ)) / 2) *
      theta11 τ ((1 - (τ : ℂ)) / 2) = theta11 τ (x + 1 / 2) * theta11 τ (x - 1 / 2) *
        theta11 τ (0 + (τ : ℂ) / 2) * theta11 τ (0 - (τ : ℂ) / 2) -
      theta11 τ (x + (τ : ℂ) / 2) * theta11 τ (x - (τ : ℂ) / 2) * theta11 τ (0 + 1 / 2) *
        theta11 τ (0 - 1 / 2) := riemann_theta11_eq τ x 0 (1 / 2) ((τ : ℂ) / 2)
  rw [(theta11_shifts τ 0).2.2.1, (theta11_pairs τ x).2.2, theta11_add_half, (theta11_shifts τ x).1,
    theta11_add_half, (theta11_shifts τ 0).1] at hr
  have hid : theta00 τ 0 ^ 2 * theta11 τ x ^ 2 + theta01 τ 0 ^ 2 * theta10 τ x ^ 2 =
      theta10 τ 0 ^ 2 * theta01 τ x ^ 2 := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-π * Complex.I * (τ : ℂ) / 2))
    linear_combination hr - (theta00 τ 0 ^ 2 * theta11 τ x ^ 2) *
        cexp_pair (a := -π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * 0)
          (b := -π * Complex.I * (τ : ℂ) / 4) (e := -π * Complex.I * (τ : ℂ) / 2) (by ring) -
      theta10 τ x ^ 2 * (theta11_pairs τ 0).1 + theta10 τ 0 ^ 2 * (theta11_pairs τ x).1
  rw [jacobiSn_def, jacobiCn_def]
  field_simp [theta10_zero_ne_zero τ, (isRegularJacobiPoint_iff τ z).mp hz]; linear_combination hid

/-- Second Pythagorean identity $\mathrm{dn}(z, k)^2 + k^2\,\mathrm{sn}(z, k)^2 = 1$. -/
theorem jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq (τ : ℍ) {z : ℂ}
    (hz : τ.IsRegularJacobiPoint z) :
    τ.jacobiDn z ^ 2 + τ.jacobiModulus ^ 2 * τ.jacobiSn z ^ 2 = 1 := by
  set x := τ.jacobiThetaCoord z
  have hr : theta11 τ x * theta11 τ x * theta11 τ ((0 + 1 / 2) + (τ : ℂ)) * theta11 τ (0 + 1 / 2) =
      theta11 τ (x + (1 + (τ : ℂ)) / 2) * theta11 τ (x - (1 + (τ : ℂ)) / 2) *
        theta11 τ (0 + (τ : ℂ) / 2) * theta11 τ (0 - (τ : ℂ) / 2) -
      theta11 τ (x + (τ : ℂ) / 2) * theta11 τ (x - (τ : ℂ) / 2) *
        theta11 τ (0 + (1 + (τ : ℂ)) / 2) * theta11 τ (0 - (1 + (τ : ℂ)) / 2) :=
    riemann_theta11_eq τ x 0 ((1 + (τ : ℂ)) / 2) ((τ : ℂ) / 2)
  rw [theta11_add_tau, theta11_add_half τ 0] at hr
  have hexp : -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (0 + 1 / 2)) =
      cexp (-π * Complex.I * (τ : ℂ)) := by
    rw [show -π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (0 + 1 / 2) =
        -(π * Complex.I) + (-π * Complex.I * (τ : ℂ)) by ring,
      Complex.exp_add, Complex.exp_neg_pi_mul_I]; ring
  have hid : theta01 τ 0 ^ 2 * theta00 τ x ^ 2 + theta10 τ 0 ^ 2 * theta11 τ x ^ 2 =
      theta00 τ 0 ^ 2 * theta01 τ x ^ 2 := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-π * Complex.I * (τ : ℂ)))
    linear_combination hr - (theta10 τ 0 ^ 2 * theta11 τ x ^ 2) * hexp +
      congrArg₂ (· * ·) (theta11_pairs τ x).2.1 (theta11_pairs τ 0).1 -
      congrArg₂ (· * ·) (theta11_pairs τ x).1 (theta11_pairs τ 0).2.1 -
      (theta01 τ 0 ^ 2 * theta00 τ x ^ 2 - theta00 τ 0 ^ 2 * theta01 τ x ^ 2) *
        cexp_pair (a := -π * Complex.I * (τ : ℂ) / 2) (b := -π * Complex.I * (τ : ℂ) / 2)
          (e := -π * Complex.I * (τ : ℂ)) (by ring)
  rw [jacobiDn_def, jacobiModulus_def, jacobiSn_def]
  field_simp [theta00_zero_ne_zero τ, theta10_zero_ne_zero τ, (isRegularJacobiPoint_iff τ z).mp hz]
  linear_combination hid

private lemma hasDerivAt_jacobi_riemann (τ : ℍ) {f g p q : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : Differentiable ℂ p) (hq : Differentiable ℂ q) {c₀ : ℂ}
    (hg : g = fun z ↦ c₀ * (f (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z)))
    {z : ℂ} (hz : τ.IsRegularJacobiPoint z) {c A c₁ c₂ c₃ c₃' rhs d : ℂ}
    (hc : c ≠ 0) (hp0 : p 0 ≠ 0) (hq0 : q 0 ≠ 0)
    (heq : ∀ h : ℂ, (c * cexp (A - π * Complex.I * (c₃ * h)) * p (h / 2) * q (h / 2)) *
      (f (τ.jacobiThetaCoord z + h) * theta01 τ (τ.jacobiThetaCoord z) -
        f (τ.jacobiThetaCoord z) * theta01 τ (τ.jacobiThetaCoord z + h)) =
      -((theta11 τ (c₁ + h / 2) * theta11 τ (c₂ + h / 2) * theta11 τ c₃') * theta11 τ h))
    (hrhs : (c * cexp (A - π * Complex.I * (c₃ * 0)) * p 0 * q 0) * rhs =
      -((theta11 τ c₁ * theta11 τ c₂ * theta11 τ c₃') *
        (-Real.pi * theta00 τ 0 * theta01 τ 0 * theta10 τ 0)))
    (hd : c₀ * (rhs / (theta01 τ (τ.jacobiThetaCoord z) ^ 2 *
      ((Real.pi : ℂ) * theta00 τ 0 ^ 2))) = d) : HasDerivAt g d z := by
  let w := τ.jacobiThetaCoord z
  let F : ℂ → ℂ := fun h ↦ c * cexp (A - π * Complex.I * (c₃ * h)) * p (h / 2) * q (h / 2)
  let G : ℂ → ℂ := fun h ↦ theta11 τ (c₁ + h / 2) * theta11 τ (c₂ + h / 2) * theta11 τ c₃'
  have hF : DifferentiableAt ℂ F 0 :=
    ((((Differentiable.cexp (by fun_prop)).const_mul c).mul
      (hp.comp (differentiable_id.div_const 2))).mul (hq.comp (differentiable_id.div_const 2))) 0
  have hG : DifferentiableAt ℂ G 0 :=
    ((((differentiable_theta11 τ).comp (by fun_prop)).mul
      ((differentiable_theta11 τ).comp (by fun_prop))).mul_const _) 0
  have hlin : HasDerivAt (fun h : ℂ ↦ w + h) 1 0 := by simpa using (hasDerivAt_id 0).const_add w
  have hf' : HasDerivAt (fun h ↦ f (w + h)) (deriv f w) 0 := by
    simpa [Function.comp_def] using (hf (w + 0)).hasDerivAt.comp 0 hlin
  have hg' : HasDerivAt (fun h ↦ theta01 τ (w + h)) (deriv (theta01 τ) w) 0 := by
    simpa [Function.comp_def] using (differentiable_theta01 τ (w + 0)).hasDerivAt.comp 0 hlin
  have hL : HasDerivAt (fun h ↦ F h * (f (w + h) * theta01 τ w - f w * theta01 τ (w + h)))
      (F 0 * (deriv f w * theta01 τ w - f w * deriv (theta01 τ) w)) 0 := by
    simpa [sub_self] using hF.hasDerivAt.fun_mul
      ((hf'.mul_const (theta01 τ w)).sub (hg'.const_mul (f w)))
  have hR : HasDerivAt (fun h ↦ -1 * (G h * theta11 τ h)) (-(G 0 * deriv (theta11 τ) 0)) 0 := by
    simpa [theta11_zero] using
      (hG.hasDerivAt.fun_mul (differentiable_theta11 τ 0).hasDerivAt).const_mul (-1 : ℂ)
  have hwr0 := hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ by
    dsimp only [F, G, w]; rw [heq h]; ring))
  rw [theta11_deriv_zero_eq_neg_pi_mul_triple] at hwr0; dsimp only [F, G] at hwr0
  simp only [zero_div, add_zero] at hwr0
  have hwr : deriv f (τ.jacobiThetaCoord z) * theta01 τ (τ.jacobiThetaCoord z) -
      f (τ.jacobiThetaCoord z) * deriv (theta01 τ) (τ.jacobiThetaCoord z) = rhs :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) hp0) hq0)
      (hwr0.trans hrhs.symm)
  have hc' : HasDerivAt τ.jacobiThetaCoord (((Real.pi : ℂ) * theta00 τ 0 ^ 2)⁻¹) z := by
    rw [funext (jacobiThetaCoord_def τ)]
    exact ((hasDerivAt_id z).div_const ((Real.pi : ℂ) * theta00 τ 0 ^ 2)).congr_deriv (one_div _)
  have h01 : theta01 τ (τ.jacobiThetaCoord z) ≠ 0 := (isRegularJacobiPoint_iff τ z).mp hz
  have hr : HasDerivAt (fun u ↦ f (τ.jacobiThetaCoord u) / theta01 τ (τ.jacobiThetaCoord u))
      (rhs / (theta01 τ (τ.jacobiThetaCoord z) ^ 2 * ((Real.pi : ℂ) * theta00 τ 0 ^ 2))) z := by
    refine (((hf (τ.jacobiThetaCoord z)).hasDerivAt.comp z hc').div
      ((differentiable_theta01 τ (τ.jacobiThetaCoord z)).hasDerivAt.comp z hc') h01).congr_deriv ?_
    simp only [Function.comp_apply, ← hwr]; field_simp [h01, pi_mul_theta00_sq_ne_zero τ]
  subst hg; exact (hr.const_mul c₀).congr_deriv hd

/-- $\frac{d}{dz}\mathrm{sn}(z, k(\tau)) = \mathrm{cn}(z, k(\tau))\,\mathrm{dn}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiSn (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) :
    HasDerivAt τ.jacobiSn (τ.jacobiCn z * τ.jacobiDn z) z := by
  let w := τ.jacobiThetaCoord z
  refine hasDerivAt_jacobi_riemann τ (differentiable_theta11 τ) (differentiable_theta10 τ)
    (differentiable_theta00 τ) (funext (jacobiSn_def τ)) hz (c := Complex.I)
    (A := -π * Complex.I * (τ : ℂ) / 2 - π * Complex.I * w) (c₃ := 1 / 2)
    (c₁ := w + (1 + (τ : ℂ)) / 2) (c₂ := w - 1 / 2) (c₃' := -((τ : ℂ) / 2))
    (rhs := -(Real.pi : ℂ) * theta01 τ 0 ^ 2 * theta10 τ w * theta00 τ w)
    Complex.I_ne_zero (theta10_zero_ne_zero τ) (theta00_zero_ne_zero τ) ?_ ?_ ?_
  · intro h; let q := -π * Complex.I * (τ : ℂ) / 4; let eh := -π * Complex.I * (τ : ℂ) / 2 -
      π * Complex.I * τ.jacobiThetaCoord z - π * Complex.I * (1 / 2 * h)
    have hr : theta11 τ (w + h) * theta11 τ (w + (τ : ℂ) / 2) *
        theta11 τ (-(h / 2) + 1 / 2) * theta11 τ (-(h / 2) - (1 + (τ : ℂ)) / 2) =
        theta11 τ w * theta11 τ (w + h + (τ : ℂ) / 2) * theta11 τ (h / 2 + 1 / 2) *
          theta11 τ (h / 2 - (1 + (τ : ℂ)) / 2) -
        (theta11 τ (w + (1 + (τ : ℂ)) / 2 + h / 2) * theta11 τ (w - 1 / 2 + h / 2) *
          theta11 τ (-((τ : ℂ) / 2))) * theta11 τ h :=
      riemann_theta11_eq τ (w + ((τ : ℂ) / 2 + h) / 2) ((-((τ : ℂ) / 2) + h) / 2)
        ((-((τ : ℂ) / 2) - h) / 2) (1 / 2 + (τ : ℂ) / 4)
    rw [theta11_add_half_tau, theta11_add_half, (theta11_shifts τ (-(h / 2))).2.2.2,
      theta11_add_half_tau, theta11_add_half, (theta11_shifts τ (h / 2)).2.2.2,
      theta10_neg, theta00_neg] at hr; dsimp only [w] at hr ⊢
    linear_combination hr - (Complex.I * theta11 τ (τ.jacobiThetaCoord z + h) *
      theta01 τ (τ.jacobiThetaCoord z) * theta10 τ (h / 2) * theta00 τ (h / 2)) *
        cexp_pair (e := eh) (a := q - π * Complex.I * τ.jacobiThetaCoord z)
          (b := q + π * Complex.I * -(h / 2)) (by dsimp only [eh, q]; ring) +
      (Complex.I * theta11 τ (τ.jacobiThetaCoord z) * theta01 τ (τ.jacobiThetaCoord z + h) *
        theta10 τ (h / 2) * theta00 τ (h / 2)) *
        cexp_pair (e := eh) (a := q - π * Complex.I * (τ.jacobiThetaCoord z + h))
          (b := q + π * Complex.I * (h / 2)) (by dsimp only [eh, q]; ring)
  · rw [(theta11_shifts τ w).2.2.1, (theta11_shifts τ w).1, show -((τ : ℂ) / 2) = 0 - (τ : ℂ) / 2
      by ring, (theta11_shifts τ 0).2.1]; let q := -π * Complex.I * (τ : ℂ) / 4
    linear_combination (Complex.I * Real.pi * theta00 τ 0 * theta01 τ 0 ^ 2 * theta10 τ 0 *
      theta10 τ w * theta00 τ w) * cexp_pair (e := -π * Complex.I * (τ : ℂ) / 2 -
        π * Complex.I * w - π * Complex.I * (1 / 2 * 0)) (a := q - π * Complex.I * w)
        (b := q + π * Complex.I * 0) (by dsimp only [q]; ring)
  · dsimp only [w]; rw [jacobiCn_def, jacobiDn_def]
    field_simp [theta00_zero_ne_zero τ, theta10_zero_ne_zero τ,
      (isRegularJacobiPoint_iff τ z).mp hz, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- $\frac{d}{dz}\mathrm{cn}(z, k(\tau)) = -\mathrm{sn}(z, k(\tau))\,\mathrm{dn}(z, k(\tau))$. -/
theorem hasDerivAt_jacobiCn (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) :
    HasDerivAt τ.jacobiCn (-τ.jacobiSn z * τ.jacobiDn z) z := by
  let w := τ.jacobiThetaCoord z
  refine hasDerivAt_jacobi_riemann τ (differentiable_theta10 τ) (differentiable_theta10 τ)
    (differentiable_theta01 τ) (funext (jacobiCn_def τ)) hz (c := 1)
    (A := -π * Complex.I * (τ : ℂ) / 2 - π * Complex.I * w) (c₃ := 1 / 2)
    (c₁ := w + (1 + (τ : ℂ)) / 2) (c₂ := w) (c₃' := (1 - (τ : ℂ)) / 2)
    (rhs := (Real.pi : ℂ) * theta00 τ 0 ^ 2 * theta11 τ w * theta00 τ w)
    one_ne_zero (theta10_zero_ne_zero τ) (theta01_zero_ne_zero τ) ?_ ?_ ?_
  · intro h; let q := -π * Complex.I * (τ : ℂ) / 4; let eh := -π * Complex.I * (τ : ℂ) / 2 -
      π * Complex.I * τ.jacobiThetaCoord z - π * Complex.I * (1 / 2 * h)
    have hr : theta11 τ ((w + h) + 1 / 2) * theta11 τ (w + (τ : ℂ) / 2) *
        theta11 τ (-(h / 2) + 1 / 2) * theta11 τ (-(h / 2) - (τ : ℂ) / 2) =
        theta11 τ (w + 1 / 2) * theta11 τ ((w + h) + (τ : ℂ) / 2) *
          theta11 τ (h / 2 + 1 / 2) * theta11 τ (h / 2 - (τ : ℂ) / 2) -
        (theta11 τ (w + (1 + (τ : ℂ)) / 2 + h / 2) * theta11 τ (w + h / 2) *
          theta11 τ ((1 - (τ : ℂ)) / 2)) * theta11 τ h :=
      riemann_theta11_eq τ (w + (1 / 2 + (τ : ℂ) / 2 + h) / 2) ((1 / 2 - (τ : ℂ) / 2 + h) / 2)
        ((1 / 2 - (τ : ℂ) / 2 - h) / 2) ((1 + (τ : ℂ)) / 4)
    rw [theta11_add_half, theta11_add_half_tau, theta11_add_half, (theta11_shifts τ (-(h / 2))).2.1,
      theta11_add_half, theta11_add_half_tau, theta11_add_half, (theta11_shifts τ (h / 2)).2.1,
      theta10_neg, theta01_neg] at hr; dsimp only [w] at hr ⊢
    linear_combination hr - (theta10 τ (τ.jacobiThetaCoord z + h) *
      theta01 τ (τ.jacobiThetaCoord z) * theta10 τ (h / 2) * theta01 τ (h / 2)) *
        i_cexp_pair (e := eh) (a := q - π * Complex.I * τ.jacobiThetaCoord z)
          (b := q + π * Complex.I * -(h / 2)) (by dsimp only [eh, q]; ring) +
      (theta10 τ (τ.jacobiThetaCoord z) * theta01 τ (τ.jacobiThetaCoord z + h) *
        theta10 τ (h / 2) * theta01 τ (h / 2)) *
        i_cexp_pair (e := eh) (a := q - π * Complex.I * (τ.jacobiThetaCoord z + h))
          (b := q + π * Complex.I * (h / 2)) (by dsimp only [eh, q]; ring)
  · rw [(theta11_shifts τ w).2.2.1, (theta11_pairs τ w).2.2]; let q := -π * Complex.I * (τ : ℂ) / 4
    linear_combination -(Real.pi * theta00 τ 0 ^ 2 * theta01 τ 0 * theta10 τ 0 *
      theta11 τ w * theta00 τ w) * cexp_pair (e := -π * Complex.I * (τ : ℂ) / 2 -
        π * Complex.I * w - π * Complex.I * (1 / 2 * 0)) (a := q - π * Complex.I * w)
        (b := q) (by dsimp only [q]; ring)
  · dsimp only [w]; rw [jacobiSn_def, jacobiDn_def]
    field_simp [theta00_zero_ne_zero τ, theta10_zero_ne_zero τ,
      (isRegularJacobiPoint_iff τ z).mp hz, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- $\frac{d}{dz}\mathrm{dn}(z, k) = -k^2\,\mathrm{sn}(z, k)\,\mathrm{cn}(z, k)$. -/
theorem hasDerivAt_jacobiDn (τ : ℍ) {z : ℂ} (hz : τ.IsRegularJacobiPoint z) :
    HasDerivAt τ.jacobiDn (-τ.jacobiModulus ^ 2 * τ.jacobiSn z * τ.jacobiCn z) z := by
  let w := τ.jacobiThetaCoord z
  refine hasDerivAt_jacobi_riemann τ (differentiable_theta00 τ) (differentiable_theta00 τ)
    (differentiable_theta01 τ) (funext (jacobiDn_def τ)) hz (c := 1)
    (A := -π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * w) (c₃ := 1)
    (c₁ := w + 1 / 2 + (τ : ℂ)) (c₂ := w) (c₃' := 0 + 1 / 2)
    (rhs := (Real.pi : ℂ) * theta10 τ 0 ^ 2 * theta11 τ w * theta10 τ w)
    one_ne_zero (theta00_zero_ne_zero τ) (theta01_zero_ne_zero τ) ?_ ?_ ?_
  · intro h; let q := -π * Complex.I * (τ : ℂ) / 4; let eh := -π * Complex.I * (τ : ℂ) -
      2 * π * Complex.I * τ.jacobiThetaCoord z - π * Complex.I * (1 * h)
    have hr : theta11 τ ((w + h) + (1 + (τ : ℂ)) / 2) * theta11 τ (w + (τ : ℂ) / 2) *
        theta11 τ (-(h / 2) + (1 + (τ : ℂ)) / 2) * theta11 τ (-(h / 2) - (τ : ℂ) / 2) =
        theta11 τ (w + (1 + (τ : ℂ)) / 2) * theta11 τ ((w + h) + (τ : ℂ) / 2) *
          theta11 τ (h / 2 + (1 + (τ : ℂ)) / 2) * theta11 τ (h / 2 - (τ : ℂ) / 2) -
        (theta11 τ ((w + 1 / 2 + (τ : ℂ)) + h / 2) * theta11 τ (w + h / 2) *
          theta11 τ (0 + 1 / 2)) * theta11 τ h :=
      riemann_theta11_eq τ (w + (1 / 2 + (τ : ℂ) + h) / 2) ((1 / 2 + h) / 2)
        ((1 / 2 - h) / 2) (1 / 4 + (τ : ℂ) / 2)
    rw [(theta11_shifts τ (w + h)).2.2.1, theta11_add_half_tau, (theta11_shifts τ (-(h / 2))).2.2.1,
      (theta11_shifts τ (-(h / 2))).2.1, (theta11_shifts τ w).2.2.1, theta11_add_half_tau,
      (theta11_shifts τ (h / 2)).2.2.1, (theta11_shifts τ (h / 2)).2.1,
      theta00_neg, theta01_neg] at hr; dsimp only [w] at hr ⊢
    linear_combination hr - (theta00 τ (τ.jacobiThetaCoord z + h) *
      theta01 τ (τ.jacobiThetaCoord z) * theta00 τ (h / 2) * theta01 τ (h / 2)) *
        i_cexp_quad (e := eh) (a := q - π * Complex.I * (τ.jacobiThetaCoord z + h))
          (b := q - π * Complex.I * τ.jacobiThetaCoord z) (c := q - π * Complex.I * -(h / 2))
          (d := q + π * Complex.I * -(h / 2)) (by dsimp only [eh, q]; ring) +
      (theta00 τ (τ.jacobiThetaCoord z) * theta01 τ (τ.jacobiThetaCoord z + h) *
        theta00 τ (h / 2) * theta01 τ (h / 2)) *
        i_cexp_quad (e := eh) (a := q - π * Complex.I * τ.jacobiThetaCoord z)
          (b := q - π * Complex.I * (τ.jacobiThetaCoord z + h)) (c := q - π * Complex.I * (h / 2))
          (d := q + π * Complex.I * (h / 2)) (by dsimp only [eh, q]; ring)
  · rw [show w + 1 / 2 + (τ : ℂ) = (w + 1 / 2) + (τ : ℂ) by ring, theta11_add_tau,
      theta11_add_half, theta11_add_half]
    have h0 : -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w + 1 / 2)) =
        cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * w - π * Complex.I * (1 * 0)) := by
      rw [show -π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (w + 1 / 2) = -(π * Complex.I) +
          (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * w - π * Complex.I * (1 * 0)) by ring,
        Complex.exp_add, Complex.exp_neg_pi_mul_I]; ring
    linear_combination -(Real.pi * theta00 τ 0 * theta01 τ 0 * theta10 τ 0 ^ 2 *
      theta11 τ w * theta10 τ w) * h0
  · dsimp only [w]; rw [jacobiModulus_def, jacobiSn_def, jacobiCn_def]
    field_simp [theta00_zero_ne_zero τ, theta10_zero_ne_zero τ,
      (isRegularJacobiPoint_iff τ z).mp hz, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma meromorphic_and_ne_zero_of_eq (τ : ℍ) {g f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (w c : ℂ) (hw : f (τ.jacobiThetaCoord w) ≠ 0) (hc : c ≠ 0)
    (hg : ∀ z, g z = c * (f (τ.jacobiThetaCoord z) / theta01 τ (τ.jacobiThetaCoord z))) (z₀ : ℂ) :
    MeromorphicAt g z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := by
  rw [funext hg]; have hlin : Differentiable ℂ τ.jacobiThetaCoord := by
    rw [funext (jacobiThetaCoord_def τ)]; exact differentiable_id.div_const _
  have hfc := hf.comp hlin; have h01c := (differentiable_theta01 τ).comp hlin
  have hev : ∀ {p : ℂ → ℂ} (u : ℂ), Differentiable ℂ p → p u ≠ 0 → ∀ᶠ z in 𝓝[≠] z₀, p z ≠ 0 :=
    fun u hp hpu ↦ (hp.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h0 ↦ hpu (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hp.analyticAt z)
        analyticOnNhd_const isPreconnected_univ (Set.mem_univ z₀) h0 (Set.mem_univ u))
  refine ⟨(MeromorphicAt.const c z₀).mul
      ((hfc.analyticAt z₀).meromorphicAt.div (h01c.analyticAt z₀).meromorphicAt), ?_⟩
  filter_upwards [hev w hfc hw, hev 0 h01c (by simp [theta01_zero_ne_zero τ])] with z hfz hz01
    using mul_ne_zero hc (div_ne_zero hfz hz01)

private lemma jacobi_mero_ne (τ : ℍ) (z₀ : ℂ) :
    (MeromorphicAt τ.jacobiSn z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, τ.jacobiSn z ≠ 0) ∧
    (MeromorphicAt τ.jacobiCn z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, τ.jacobiCn z ≠ 0) ∧
    (MeromorphicAt τ.jacobiDn z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, τ.jacobiDn z ≠ 0) := by
  let w₀ := (1 / 2 : ℂ) * ((Real.pi : ℂ) * theta00 τ 0 ^ 2)
  have hsn : theta11 τ (τ.jacobiThetaCoord w₀) ≠ 0 := by
    rw [jacobiThetaCoord_def, mul_div_cancel_right₀ _ (pi_mul_theta00_sq_ne_zero τ),
      show (1 / 2 : ℂ) = 0 + 1 / 2 by ring, theta11_add_half]
    exact neg_ne_zero.mpr (theta10_zero_ne_zero τ)
  exact ⟨meromorphic_and_ne_zero_of_eq τ (differentiable_theta11 τ) w₀ _ hsn
      (neg_ne_zero.mpr (div_ne_zero (theta00_zero_ne_zero τ) (theta10_zero_ne_zero τ)))
      (jacobiSn_def τ) z₀,
    meromorphic_and_ne_zero_of_eq τ (differentiable_theta10 τ) 0 _
      (by simpa using theta10_zero_ne_zero τ)
      (div_ne_zero (theta01_zero_ne_zero τ) (theta10_zero_ne_zero τ)) (jacobiCn_def τ) z₀,
    meromorphic_and_ne_zero_of_eq τ (differentiable_theta00 τ) 0 _
      (by simpa using theta00_zero_ne_zero τ)
      (div_ne_zero (theta01_zero_ne_zero τ) (theta00_zero_ne_zero τ)) (jacobiDn_def τ) z₀⟩

/-- `τ.jacobiSn` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiSn (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiSn z₀ :=
  (jacobi_mero_ne τ z₀).1.1

/-- `τ.jacobiCn` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiCn (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiCn z₀ :=
  (jacobi_mero_ne τ z₀).2.1.1

/-- `τ.jacobiDn` is meromorphic at every point of $\mathbb{C}$. -/
theorem meromorphicAt_jacobiDn (τ : ℍ) (z₀ : ℂ) : MeromorphicAt τ.jacobiDn z₀ :=
  (jacobi_mero_ne τ z₀).2.2.1

/-- Every point of $\mathbb{C}$ has a punctured neighborhood of regular Jacobi points. -/
theorem eventually_isRegularJacobiPoint (τ : ℍ) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, τ.IsRegularJacobiPoint z :=
  (jacobi_mero_ne τ z₀).2.2.2.mono fun _ hz h0 ↦ hz (by simp [jacobiDn_def, h0])

/-- On a punctured neighborhood of any $z_0 \in \mathbb{C}$, `τ.jacobiSn` does not vanish. -/
theorem eventually_jacobiSn_ne_zero (τ : ℍ) (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, τ.jacobiSn z ≠ 0 :=
  (jacobi_mero_ne τ z₀).1.2

/-- On a punctured neighborhood of any $z_0 \in \mathbb{C}$, `τ.jacobiCn` does not vanish. -/
theorem eventually_jacobiCn_ne_zero (τ : ℍ) (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, τ.jacobiCn z ≠ 0 :=
  (jacobi_mero_ne τ z₀).2.1.2

/-- On a punctured neighborhood of any $z_0 \in \mathbb{C}$, `τ.jacobiDn` does not vanish. -/
theorem eventually_jacobiDn_ne_zero (τ : ℍ) (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, τ.jacobiDn z ≠ 0 :=
  (jacobi_mero_ne τ z₀).2.2.2

/-- Embedding of $(0, \infty)$ into $\mathbb{H}$ via $t \mapsto i t$. -/
noncomputable def ofImag (t : ℝ) (ht : 0 < t) : ℍ := ⟨Complex.I * t, by simpa using ht⟩

/-- Defining formula for `UpperHalfPlane.ofImag`. -/
theorem ofImag_def (t : ℝ) (ht : 0 < t) : ofImag t ht = ⟨Complex.I * t, by simpa using ht⟩ := (rfl)

/-- Coercion of `ofImag t ht` to `ℂ` is `Complex.I * (t : ℂ)`. -/
@[simp] theorem coe_ofImag (t : ℝ) (ht : 0 < t) : ((ofImag t ht : ℍ) : ℂ) = Complex.I * t := (rfl)

private lemma eq_re_of_im_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl hz

private lemma theta_ofImag_im (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (theta00 (ofImag t ht) x).im = 0 ∧ (theta01 (ofImag t ht) x).im = 0 ∧
      (theta10 (ofImag t ht) x).im = 0 ∧ (theta11 (ofImag t ht) x).im = 0 := by
  have him : ∀ a b : ℝ, a = 0 ∨ a = 1 / 2 →
      (jacobiThetaChar (a : ℂ) (b : ℂ) (ofImag t ht) (x : ℂ)).im = 0 := fun a b ha ↦ by
    let e : ℤ ≃ ℤ := if a = 0 then Equiv.neg ℤ else
      ⟨fun n ↦ -1 - n, fun n ↦ -1 - n, fun n ↦ by ring, fun n ↦ by ring⟩
    have he : ∀ n : ℤ, ((e n : ℤ) : ℂ) + (a : ℂ) = -((n : ℂ) + (a : ℂ)) := fun n ↦ by
      rcases ha with rfl | rfl; · simp [e]
      · simp [e]; ring
    have hf := hasSum_jacobiThetaChar (a : ℂ) (b : ℂ) (ofImag t ht) x
    have hstar := hf.map (starRingEnd ℂ) Complex.continuous_conj; rw [← e.hasSum_iff] at hstar
    refine Complex.conj_eq_iff_im.mp ((hstar.congr_fun fun n ↦ ?_).unique hf)
    simp only [Function.comp_apply, ← Complex.exp_conj]; congr 1; rw [he n]
    simp only [coe_ofImag, map_neg, map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_ofNat]; ring
  exact ⟨by simpa [theta00_def] using him 0 0 (.inl rfl),
    by simpa [theta01_def] using him 0 (1 / 2) (.inl rfl),
    by simpa [theta10_def] using him (1 / 2) 0 (.inr rfl),
    by simpa [theta11_def] using him (1 / 2) (1 / 2) (.inr rfl)⟩

private lemma sq_div_sq_im_and_pos {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0)
    (hne : a ^ 2 / b ^ 2 ≠ 0) : (a ^ 2 / b ^ 2).im = 0 ∧ 0 < (a ^ 2 / b ^ 2).re := by
  have heq : a ^ 2 / b ^ 2 = (((a.re / b.re) ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [eq_re_of_im_zero ha, eq_re_of_im_zero hb]
    push_cast; ring
  have him : (a ^ 2 / b ^ 2).im = 0 := by rw [heq]; exact Complex.ofReal_im _
  exact ⟨him, lt_of_le_of_ne (by rw [heq, Complex.ofReal_re]; exact sq_nonneg _)
    (fun h0 ↦ hne (Complex.ext h0.symm him))⟩

private lemma ofImag_moduli_props (t : ℝ) (ht : 0 < t) :
    ((ofImag t ht).jacobiModulus).im = 0 ∧ ((ofImag t ht).jacobiCompModulus).im = 0 ∧
      0 < ((ofImag t ht).jacobiModulus).re ∧ 0 < ((ofImag t ht).jacobiCompModulus).re ∧
      ((ofImag t ht).jacobiModulus).re ^ 2 + ((ofImag t ht).jacobiCompModulus).re ^ 2 = 1 := by
  have h := theta_ofImag_im t ht 0
  have hk := jacobiModulus_def (ofImag t ht) ▸ sq_div_sq_im_and_pos (by simpa using h.2.2.1)
    (by simpa using h.1) (jacobiModulus_ne_zero (ofImag t ht))
  have hk' := jacobiCompModulus_def (ofImag t ht) ▸ sq_div_sq_im_and_pos (by simpa using h.2.1)
    (by simpa using h.1) (jacobiCompModulus_ne_zero (ofImag t ht))
  have hsq := jacobiModulus_sq_add_jacobiCompModulus_sq (ofImag t ht)
  rw [eq_re_of_im_zero hk.1, eq_re_of_im_zero hk'.1] at hsq
  exact ⟨hk.1, hk'.1, hk.2, hk'.2, by exact_mod_cast hsq⟩

/-- For $t > 0$, the Jacobi modulus $k(it)$ is real. -/
theorem jacobiModulus_ofImag_im (t : ℝ) (ht : 0 < t) : ((ofImag t ht).jacobiModulus).im = 0 :=
  (ofImag_moduli_props t ht).1

/-- For $t > 0$, the complementary Jacobi modulus $k'(it)$ is real. -/
theorem jacobiCompModulus_ofImag_im (t : ℝ) (ht : 0 < t) :
    ((ofImag t ht).jacobiCompModulus).im = 0 := (ofImag_moduli_props t ht).2.1

/-- For $t > 0$, $0 < k(it)$. -/
theorem jacobiModulus_ofImag_re_pos (t : ℝ) (ht : 0 < t) :
    0 < ((ofImag t ht).jacobiModulus).re := (ofImag_moduli_props t ht).2.2.1

/-- For $t > 0$, $k(it) < 1$. -/
theorem jacobiModulus_ofImag_re_lt_one (t : ℝ) (ht : 0 < t) :
    ((ofImag t ht).jacobiModulus).re < 1 := by
  obtain ⟨_, _, hk0, hk'0, hsq⟩ := ofImag_moduli_props t ht; nlinarith [sq_pos_of_pos hk'0]

/-- For $t > 0$, $k'(it) = \sqrt{1 - k(it)^2}$. -/
theorem jacobiCompModulus_ofImag_re_eq_sqrt (t : ℝ) (ht : 0 < t) :
    ((ofImag t ht).jacobiCompModulus).re =
      Real.sqrt (1 - ((ofImag t ht).jacobiModulus).re ^ 2) := by
  obtain ⟨_, _, _, hk'0, hsq⟩ := ofImag_moduli_props t ht
  rw [show 1 - ((ofImag t ht).jacobiModulus).re ^ 2 = ((ofImag t ht).jacobiCompModulus).re ^ 2 by
    linarith, Real.sqrt_sq hk'0.le]

/-- **Modulus surjectivity on the positive imaginary ray**: for $\gamma \in (0, 1)$, there exists
$t > 0$ with $k(it) = \gamma$ and $k'(it) = \sqrt{1 - \gamma^2}$. -/
theorem exists_ofImag_jacobiModulus_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (t : ℝ) (ht : 0 < t), (ofImag t ht).jacobiModulus = γ ∧
      (ofImag t ht).jacobiCompModulus = Real.sqrt (1 - γ ^ 2) := by
  let f : ℝ → ℝ := fun s ↦ (resToImagAxis (fun τ ↦ τ.jacobiModulus) s).re
  have hcontAt : ∀ t : ℝ, 0 < t → ContinuousAt f t := fun t ht ↦ by
    have hIm : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
    have hmap : ContinuousAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) t :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    have hθ00 := (differentiableAt_jacobiTheta₂_snd 0 hIm).continuousAt.comp_of_eq hmap rfl
    have hθ01 := (differentiableAt_jacobiTheta₂_snd (1 / 2) hIm).continuousAt.comp_of_eq hmap rfl
    have hden0 : jacobiTheta₂ 0 (Complex.I * (t : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (theta00_eq_jacobiTheta₂ (ofImag t ht) 0 ▸ theta00_zero_ne_zero (ofImag t ht))
    have hcomp : ContinuousAt (fun s : ℝ ↦ (jacobiTheta₂ (1 / 2) (Complex.I * (s : ℂ)) ^ 2 /
        jacobiTheta₂ 0 (Complex.I * (s : ℂ)) ^ 2).re) t :=
      Complex.continuous_re.continuousAt.comp ((hθ01.pow 2).div (hθ00.pow 2) hden0)
    have hc1 : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) t := continuousAt_const
    refine ((Real.continuous_sqrt.continuousAt).comp (hc1.sub (hcomp.pow 2))).congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    have hk_eq : ((ofImag s hs).jacobiModulus).re =
        Real.sqrt (1 - ((ofImag s hs).jacobiCompModulus).re ^ 2) := by
      rw [show 1 - ((ofImag s hs).jacobiCompModulus).re ^ 2 =
        ((ofImag s hs).jacobiModulus).re ^ 2 by linarith [(ofImag_moduli_props s hs).2.2.2.2],
        Real.sqrt_sq (jacobiModulus_ofImag_re_pos s hs).le]
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply, f]
    rw [resToImagAxis_of_pos _ hs,
      show (⟨Complex.I * s, by simpa using hs⟩ : ℍ) = ofImag s hs from rfl,
      hk_eq, jacobiCompModulus_def, ← coe_ofImag s hs, ← theta00_eq_jacobiTheta₂ (ofImag s hs) 0,
      show (1 / 2 : ℂ) = 0 + 1 / 2 by ring, ← theta01_eq_jacobiTheta₂ (ofImag s hs) 0]
  have heq := (isEquivalent_theta10_resToImagAxis 0).trans
    (isEquivalent_theta00_resToImagAxis 0).symm; simp only [zero_mul] at heq
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), resToImagAxis (fun τ ↦ theta00 τ 0) s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [resToImagAxis_of_pos _ hs]; exact theta00_zero_ne_zero ⟨Complex.I * s, by simpa using hs⟩
  have hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hsq : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℂ) ^ 2).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((((isEquivalent_iff_tendsto_one hne).mp heq).pow 2).congr' (by
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          rw [Pi.div_apply, resToImagAxis_of_pos _ hs, resToImagAxis_of_pos _ hs,
            resToImagAxis_of_pos _ hs, jacobiModulus_def, div_pow]))
    simpa using hsq
  have hinv : Tendsto (fun s : ℝ ↦ Real.sqrt (1 - (f s⁻¹) ^ 2))
      atTop (𝓝 (Real.sqrt (1 - (1 : ℝ) ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub
      ((hzero.comp tendsto_inv_atTop_nhdsGT_zero).pow 2))
  rw [one_pow, sub_self, Real.sqrt_zero] at hinv
  have htop : Tendsto f atTop (𝓝 0) := hinv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
    let τ' := ofImag s⁻¹ (inv_pos.mpr hs)
    have hS : ModularGroup.S • τ' = ofImag s hs := by
      ext1; simp only [τ', modular_S_smul, coe_mk, coe_ofImag, inv_neg, Complex.ofReal_inv]
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hs.ne']; rw [Complex.I_sq]
    have h10 := theta10_S τ' 0; have h00 := theta00_S τ' 0
    rw [hS, zero_div, zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
      at h10 h00
    have hc_ne : (-Complex.I * (τ' : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ'.ne_zero
        ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    have hmod_inv : (ofImag s hs).jacobiModulus = τ'.jacobiCompModulus := by
      rw [jacobiModulus_def, jacobiCompModulus_def, h10, h00, mul_pow, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero 2 hc_ne)
    dsimp only [f]
    rw [resToImagAxis_of_pos _ hs, resToImagAxis_of_pos _ (inv_pos.mpr hs),
      show (⟨Complex.I * s, by simpa using hs⟩ : ℍ) = ofImag s hs from rfl,
      show (⟨Complex.I * ↑s⁻¹, by simpa using inv_pos.mpr hs⟩ : ℍ) = τ' from rfl,
      hmod_inv, jacobiCompModulus_ofImag_re_eq_sqrt])
  obtain ⟨a, ha_gt, ha0⟩ := ((hzero.eventually (Ioi_mem_nhds hγ1)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hab⟩ :=
    ((htop.eventually (Iio_mem_nhds hγ0)).and (eventually_ge_atTop a)).exists
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc' hab
    (fun s hs ↦ (hcontAt s (lt_of_lt_of_le ha0 hs.1)).continuousWithinAt) ⟨hb_lt.le, ha_gt.le⟩
  have ht0 : 0 < t := lt_of_lt_of_le ha0 ht_mem.1
  have hre : ((ofImag t ht0).jacobiModulus).re = γ := by
    have h := hft; dsimp only [f] at h; rwa [resToImagAxis_of_pos _ ht0] at h
  exact ⟨t, ht0, Complex.ext hre (jacobiModulus_ofImag_im t ht0), Complex.ext
    (by rw [jacobiCompModulus_ofImag_re_eq_sqrt t ht0, hre, Complex.ofReal_re])
    (jacobiCompModulus_ofImag_im t ht0)⟩

private lemma jacobiThetaCoord_ofImag_ofReal_im (t : ℝ) (ht : 0 < t) (x : ℝ) :
    ((ofImag t ht).jacobiThetaCoord (x : ℂ)).im = 0 := by
  have h0 : (theta00 (ofImag t ht) 0).im = 0 := by simpa using (theta_ofImag_im t ht 0).1
  rw [jacobiThetaCoord_def, eq_re_of_im_zero h0, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_div]; exact Complex.ofReal_im _

/-- Every $x \in \mathbb{R}$ is regular for pure-imaginary $\tau = i t$ ($t > 0$). -/
theorem isRegularJacobiPoint_ofImag_ofReal (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (ofImag t ht).IsRegularJacobiPoint (x : ℂ) := by
  rw [isRegularJacobiPoint_iff, ne_eq, theta01_eq_zero_iff]; intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_ofImag, mul_one] at hmn
  have him := congrArg Complex.im hmn
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im,
    zero_mul, mul_zero, add_zero, one_mul, zero_add,
    jacobiThetaCoord_ofImag_ofReal_im t ht x] at him
  have hm2 : 2 * m = 1 := by
    exact_mod_cast (by linarith [mul_right_cancel₀ ht.ne' (by linarith : (m : ℝ) * t = 1 / 2 * t)] :
      (2 : ℝ) * m = 1)
  omega

private lemma ode_uniqueness_jacobi_real (t : ℝ) (ht : 0 < t) (x : ℝ) :
    let τ := ofImag t ht; let γ := (τ.jacobiModulus).re
    τ.jacobiSn x = TauCeti.Real.jacobiSn γ x ∧ τ.jacobiCn x = TauCeti.Real.jacobiCn γ x ∧
      τ.jacobiDn x = TauCeti.Real.jacobiDn γ x := by
  intro τ γ
  have hdiv_im : ∀ {a b c d : ℂ}, a.im = 0 → b.im = 0 → c.im = 0 → d.im = 0 →
      ((a / b) * (c / d)).im = 0 := fun ha hb hc hd ↦ by
    rw [eq_re_of_im_zero ha, eq_re_of_im_zero hb, eq_re_of_im_zero hc, eq_re_of_im_zero hd,
      ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul]; exact Complex.ofReal_im _
  have him : ∀ u : ℝ, (τ.jacobiSn u).im = 0 ∧ (τ.jacobiCn u).im = 0 ∧ (τ.jacobiDn u).im = 0 :=
    fun u ↦ by
      have h0 := theta_ofImag_im t ht 0; have hx := theta_ofImag_im t ht (τ.jacobiThetaCoord u).re
      have hc := eq_re_of_im_zero (jacobiThetaCoord_ofImag_ofReal_im t ht u)
      exact ⟨by rw [jacobiSn_def, hc, neg_mul, Complex.neg_im, neg_eq_zero]
                exact hdiv_im (by simpa using h0.1) (by simpa using h0.2.2.1) hx.2.2.2 hx.2.1,
        by rw [jacobiCn_def, hc]; exact hdiv_im (by simpa using h0.2.1) (by simpa using h0.2.2.1)
             hx.2.2.1 hx.2.1,
        by rw [jacobiDn_def, hc]; exact hdiv_im (by simpa using h0.2.1) (by simpa using h0.1)
             hx.1 hx.2.1⟩
  have hnonneg : ∀ y : ℝ, 0 ≤ y → (τ.jacobiSn y).re = TauCeti.Real.jacobiSn γ y ∧
      (τ.jacobiCn y).re = TauCeti.Real.jacobiCn γ y ∧
      (τ.jacobiDn y).re = TauCeti.Real.jacobiDn γ y := fun y hy ↦ by
    have hγsq : γ ^ 2 < 1 := by
      nlinarith [jacobiModulus_ofImag_re_pos t ht, jacobiModulus_ofImag_re_lt_one t ht]
    let s₁ : ℝ → ℝ := fun u ↦ (τ.jacobiSn u).re; let c₁ : ℝ → ℝ := fun u ↦ (τ.jacobiCn u).re
    let d₁ : ℝ → ℝ := fun u ↦ (τ.jacobiDn u).re; let s₂ := TauCeti.Real.jacobiSn γ
    let c₂ := TauCeti.Real.jacobiCn γ; let d₂ := TauCeti.Real.jacobiDn γ
    have hs₁_eq : ∀ u : ℝ, τ.jacobiSn (u : ℂ) = (s₁ u : ℂ) := fun u ↦ Complex.ext rfl (him u).1
    have hc₁_eq : ∀ u : ℝ, τ.jacobiCn (u : ℂ) = (c₁ u : ℂ) := fun u ↦ Complex.ext rfl (him u).2.1
    have hd₁_eq : ∀ u : ℝ, τ.jacobiDn (u : ℂ) = (d₁ u : ℂ) := fun u ↦ Complex.ext rfl (him u).2.2
    have hs₁' : ∀ u : ℝ, HasDerivAt s₁ (c₁ u * d₁ u) u := fun u ↦ by
      have h := (hasDerivAt_jacobiSn τ (isRegularJacobiPoint_ofImag_ofReal t ht u)).real_of_complex
      rwa [hc₁_eq u, hd₁_eq u, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    have hc₁' : ∀ u : ℝ, HasDerivAt c₁ (-s₁ u * d₁ u) u := fun u ↦ by
      have h := (hasDerivAt_jacobiCn τ (isRegularJacobiPoint_ofImag_ofReal t ht u)).real_of_complex
      rw [hs₁_eq u, hd₁_eq u, neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        Complex.ofReal_re] at h; simpa [neg_mul] using h
    have hd₁' : ∀ u : ℝ, HasDerivAt d₁ (-γ ^ 2 * s₁ u * c₁ u) u := fun u ↦ by
      have hmod : τ.jacobiModulus = (γ : ℂ) := Complex.ext rfl (jacobiModulus_ofImag_im t ht)
      have h := (hasDerivAt_jacobiDn τ (isRegularJacobiPoint_ofImag_ofReal t ht u)).real_of_complex
      rw [hmod, hs₁_eq u, hc₁_eq u] at h; norm_cast at h
    let E : ℝ → ℝ := fun u ↦ (s₁ u - s₂ u) ^ 2 + (c₁ u - c₂ u) ^ 2 + (d₁ u - d₂ u) ^ 2
    let E' : ℝ → ℝ := fun u ↦ 2 * (s₁ u - s₂ u) * (c₁ u * d₁ u - c₂ u * d₂ u) +
      2 * (c₁ u - c₂ u) * (-s₁ u * d₁ u - -s₂ u * d₂ u) +
      2 * (d₁ u - d₂ u) * (-γ ^ 2 * s₁ u * c₁ u - -γ ^ 2 * s₂ u * c₂ u)
    have hE' : ∀ u : ℝ, HasDerivAt E (E' u) u := fun u ↦ by
      convert (((hs₁' u).sub (TauCeti.Real.hasDerivAt_jacobiSn hγsq u)).pow 2 |>.add
        (((hc₁' u).sub (TauCeti.Real.hasDerivAt_jacobiCn hγsq u)).pow 2)).add
        (((hd₁' u).sub (TauCeti.Real.hasDerivAt_jacobiDn hγsq u)).pow 2) using 1
      simp only [Pi.sub_apply]; dsimp only [E', s₂, c₂, d₂]; ring
    have hE_bound : ∀ u : ℝ, E' u ≤ 4 * E u := fun u ↦ by
      have hsc₁ : s₁ u ^ 2 + c₁ u ^ 2 = 1 := by
        have h := jacobiSn_sq_add_jacobiCn_sq τ (isRegularJacobiPoint_ofImag_ofReal t ht u)
        rw [hs₁_eq u, hc₁_eq u] at h; exact_mod_cast h
      have hc1 : c₁ u ^ 2 ≤ 1 := by linarith [sq_nonneg (s₁ u)]
      have hc2 : c₂ u ^ 2 ≤ 1 := by
        linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq γ u, sq_nonneg (s₂ u)]
      have hs2 : s₂ u ^ 2 ≤ 1 := by
        linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq γ u, sq_nonneg (c₂ u)]
      have h_alg : 4 * E u - E' u = ((s₁ u - s₂ u) - c₂ u * (d₁ u - d₂ u)) ^ 2 +
          ((s₁ u - s₂ u) + γ ^ 2 * c₁ u * (d₁ u - d₂ u)) ^ 2 +
          (1 + γ ^ 2) * ((c₁ u - c₂ u) + s₂ u * (d₁ u - d₂ u)) ^ 2 +
          (2 * (s₁ u - s₂ u) ^ 2 + (3 - γ ^ 2) * (c₁ u - c₂ u) ^ 2 +
            (4 - c₂ u ^ 2 - γ ^ 4 * c₁ u ^ 2 - (1 + γ ^ 2) * s₂ u ^ 2) * (d₁ u - d₂ u) ^ 2) := by
        dsimp only [E, E']; ring
      have hγ4 : γ ^ 4 ≤ 1 := by nlinarith [sq_nonneg γ]
      have h3 : 0 ≤ 4 - c₂ u ^ 2 - γ ^ 4 * c₁ u ^ 2 - (1 + γ ^ 2) * s₂ u ^ 2 := by
        nlinarith [sq_nonneg (c₁ u), sq_nonneg (s₂ u), sq_nonneg γ]
      linarith [mul_nonneg (by positivity : 0 ≤ 1 + γ ^ 2)
          (sq_nonneg ((c₁ u - c₂ u) + s₂ u * (d₁ u - d₂ u))),
        mul_nonneg (by linarith : 0 ≤ 3 - γ ^ 2) (sq_nonneg (c₁ u - c₂ u)),
        mul_nonneg h3 (sq_nonneg (d₁ u - d₂ u)), sq_nonneg ((s₁ u - s₂ u) - c₂ u * (d₁ u - d₂ u)),
        sq_nonneg ((s₁ u - s₂ u) + γ ^ 2 * c₁ u * (d₁ u - d₂ u)), sq_nonneg (s₁ u - s₂ u)]
    let g : ℝ → ℝ := fun u ↦ Real.exp (-4 * u) * E u
    have hg' : ∀ u : ℝ, HasDerivAt g (Real.exp (-4 * u) * (E' u - 4 * E u)) u := fun u ↦ by
      convert (by simpa using ((hasDerivAt_id u).const_mul (-4 : ℝ)).exp :
        HasDerivAt (fun v : ℝ ↦ Real.exp (-4 * v)) (Real.exp (-4 * u) * -4) u).mul (hE' u) using 1
      ring
    have hg_anti : Antitone g := antitone_of_deriv_nonpos (fun u ↦ (hg' u).differentiableAt)
      fun u ↦ (hg' u).deriv ▸ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hE_bound u))
    have hE0 : E 0 = 0 := by dsimp only [E, s₁, c₁, d₁, s₂, c₂, d₂]; simp [Complex.ofReal_zero]
    have hEy0 : (s₁ y - s₂ y) ^ 2 + (c₁ y - c₂ y) ^ 2 + (d₁ y - d₂ y) ^ 2 = 0 := by
      have hgy := hg_anti hy; simp only [g, hE0, mul_zero] at hgy
      exact le_antisymm (nonpos_of_mul_nonpos_right hgy (Real.exp_pos _)) (by positivity)
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ?_), sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩ <;>
      nlinarith [sq_nonneg (s₁ y - s₂ y), sq_nonneg (c₁ y - c₂ y), sq_nonneg (d₁ y - d₂ y)]
  rcases le_total 0 x with hx | hx
  · obtain ⟨hs, hc, hd⟩ := hnonneg x hx
    exact ⟨Complex.ext (by simpa using hs) (by simpa using (him x).1), Complex.ext
      (by simpa using hc) (by simpa using (him x).2.1), Complex.ext (by simpa using hd)
      (by simpa using (him x).2.2)⟩
  · obtain ⟨hs, hc, hd⟩ := hnonneg (-x) (neg_nonneg.mpr hx)
    exact ⟨Complex.ext (by simpa [Complex.ofReal_neg] using neg_inj.mpr hs)
      (by simpa using (him x).1), Complex.ext (by simpa [Complex.ofReal_neg] using hc)
      (by simpa using (him x).2.1), Complex.ext (by simpa [Complex.ofReal_neg] using hd)
      (by simpa using (him x).2.2)⟩

/-- Agreement of theta-realized `jacobiSn` on `ofImag t ht` with `TauCeti.Real.jacobiSn`. -/
theorem jacobiSn_ofImag_ofReal (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (ofImag t ht).jacobiSn x = TauCeti.Real.jacobiSn ((ofImag t ht).jacobiModulus).re x :=
  (ode_uniqueness_jacobi_real t ht x).1

/-- Agreement of theta-realized `jacobiCn` on `ofImag t ht` with `TauCeti.Real.jacobiCn`. -/
theorem jacobiCn_ofImag_ofReal (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (ofImag t ht).jacobiCn x = TauCeti.Real.jacobiCn ((ofImag t ht).jacobiModulus).re x :=
  (ode_uniqueness_jacobi_real t ht x).2.1

/-- Agreement of theta-realized `jacobiDn` on `ofImag t ht` with `TauCeti.Real.jacobiDn`. -/
theorem jacobiDn_ofImag_ofReal (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (ofImag t ht).jacobiDn x = TauCeti.Real.jacobiDn ((ofImag t ht).jacobiModulus).re x :=
  (ode_uniqueness_jacobi_real t ht x).2.2
end UpperHalfPlane
