module

public import PaperLib.Algebra.Lie.AffineA11.AffineA11Loop
public import PaperLib.Algebra.Vertex.SmallN4Module
public import PaperLib.Meta.Megatheorem

import PaperLib.Algebra.Lie.AffineA11.AffineA11Alpha0
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Characters of Integrable and Principal Admissible $\widehat{A}(1,1)$-Modules

Establishes the analytic and representation-theoretic foundations for characters of irreducible
highest-weight modules `A11Irred` of $\widehat{A}(1,1)$:

1. **Standard-Lean-axioms denominator, mock-theta, convergence, boundary-wall, and sharpness
   theorems**:
   - `a11Denom_ne_zero_of_inWeylKacCone`: nonvanishing of $\widehat{R}^{(\pm)}(\tau, z_1, z_2)$ on
     the open Weyl--Kac convergence chamber `InWeylKacCone τ z₁ z₂`.
   - `a11Denom_mul_a11Char_irred_zero`: exact base case at $\lambda = 0$.
   - `appellA11Phi_self_sub_tau_eq_zero`, `appellA11Phi_self_sub_tau_add_half_eq_zero`: exact
     vanishing of $\Phi^{(A(1|1))[m, m+1]}(\tau, w, w - \tau, t)$ for all $m \in \mathbb{R}$ and
     $\tau, w, t \in \mathbb{C}$.
   - `differentiableAt_appellA11Phi_affine`, `tendsto_appellA11Phi_affine_nhdsGT_zero`:
     holomorphicity and one-sided radial continuity of $\Phi^{(A(1|1))[m, s]}$ away from lattice
     poles.
   - `admissibleW_notMem_lattice_of_qhrStrip`, `tendsto_a11Denom_qhrReg_zero`,
     `eventually_inWeylKacCone_qhrReg`: lattice-pole avoidance, denominator vanishing, and
     Weyl--Kac chamber inclusion along the regularized QHR ray `qhrRegCoord`.
   - `exists_not_integrable_char_outside_weylKacCone`: hypothesis-sharpness counterexample showing
     that dropping `InWeylKacCone` falsifies the integrable character formula.
   - `a11Irred_hasFiniteWeightSpaces`, `summable_a11Char_of_inWeylKacCone`: unconditional proofs
     under standard Lean axioms of weight-space finiteness for every irreducible highest-weight
     module `A11Irred lam p₀` and absolute summability of its `(±)` character series on
     `InWeylKacCone`.
   - `kac_wakimoto_a11_alpha0_integrable_wall_limit`: unconditional proof under standard Lean
     axioms of the existence of a finite radial boundary limit of
     $\mathrm{ch}^{(\pm)}_{L(\lambda)}(\mathrm{qhrRegCoord}(\sigma, \tau, z, r))$ as $r \to 0^+$
     whenever $\lambda$ is integrable with respect to the real simple root $\alpha_0$.
2. **Canonical published external pillar (`megatheorem`)**:
   - `kac_wakimoto_a11_admissible_character`: Gorelik--Kac / Kac--Wakimoto character formula for
     the $M = 1$ integer-level relatively integrable atypical $\widehat{A}(1,1)$-modules
     $\Lambda^{[K(m), m_2]}$ with rank-2 $\widehat{\mathfrak{psl}}(2\mid 2)$ denominator `a11Denom`
     ($\eta(\tau)^4$).
3. **Open conjecture for general $M \ge 1$ principal admissible characters**:
   - `KacWakimotoA11AdmissibleConjecture`, `kacWakimotoA11AdmissibleConjecture_def`, and
     `kac_wakimoto_a11_integrable_of_admissibleConjecture`: general $M \ge 1$ principal admissible
     character conjecture across all four types `AdmissibleType` and its $M = 1$ specialization.

## Main declarations

- `PaperLib.Algebra.Lie.AffineA11.AdmissibleType.admissibleW1`,
  `PaperLib.Algebra.Lie.AffineA11.AdmissibleType.admissibleW2`,
  `PaperLib.Algebra.Lie.AffineA11.AdmissibleType.admissibleT`,
  `PaperLib.Algebra.Lie.AffineA11.qhrRegZ1`, `PaperLib.Algebra.Lie.AffineA11.qhrRegZ2`,
  `PaperLib.Algebra.Lie.AffineA11.qhrRegT`, `PaperLib.Algebra.Lie.AffineA11.qhrRegCoord`
- `PaperLib.Algebra.Lie.AffineA11.a11Denom_ne_zero_of_inWeylKacCone`,
  `PaperLib.Algebra.Lie.AffineA11.a11Denom_mul_a11Char_irred_zero`,
  `PaperLib.Algebra.Lie.AffineA11.appellA11Phi_self_sub_tau_eq_zero`,
  `PaperLib.Algebra.Lie.AffineA11.differentiableAt_appellA11Phi_affine`,
  `PaperLib.Algebra.Lie.AffineA11.admissibleW_notMem_lattice_of_qhrStrip`,
  `PaperLib.Algebra.Lie.AffineA11.tendsto_a11Denom_qhrReg_zero`,
  `PaperLib.Algebra.Lie.AffineA11.exists_not_integrable_char_outside_weylKacCone`
- `PaperLib.Algebra.Lie.AffineA11.kac_wakimoto_a11_admissible_character`,
  `PaperLib.Algebra.Lie.AffineA11.KacWakimotoA11AdmissibleConjecture`,
  `PaperLib.Algebra.Lie.AffineA11.kacWakimotoA11AdmissibleConjecture_def`,
  `PaperLib.Algebra.Lie.AffineA11.kac_wakimoto_a11_integrable_of_admissibleConjecture`,
  `PaperLib.Algebra.Lie.AffineA11.a11Irred_hasFiniteWeightSpaces`,
  `PaperLib.Algebra.Lie.AffineA11.summable_a11Char_of_inWeylKacCone`,
  `PaperLib.Algebra.Lie.AffineA11.kac_wakimoto_a11_alpha0_integrable_wall_limit`

## References

- M. Gorelik, V. G. Kac, *Characters of (relatively) integrable modules over affine Lie
  superalgebras*, Japan. J. Math. 10 (2015), 135--235, Thm. 1.1 & §§10--13.
- V. G. Kac, M. Wakimoto, *Representations of superconformal algebras and mock theta functions*,
  Transform. Groups 19 (2014), 387--455, §§7--8.
- V. G. Kac, M. Wakimoto, *A remark on boundary level admissible representations*,
  Adv. Math. 300 (2016), 17--70.
- V. G. Kac, M. Wakimoto, *On characters of irreducible highest weight modules of negative
  integer level over affine Lie superalgebras*, Trans. Moscow Math. Soc. 78 (2017), 9--74, §8.
- V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge Univ. Press, 1990,
  Prop. 10.6; V. G. Kac, M. Wakimoto, *Integrable highest weight modules over affine superalgebras
  and Appell's function*, Commun. Math. Phys. 215 (2001), 631--682, §2.
* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.Algebra.Lie.AffineA11

open Superalgebra LieSuperalgebra Complex ModularForm Filter Set Topology
open PaperLib.Algebra.Vertex.SmallN4
open scoped DirectSum Real ModularForm

/-! ### 1. Admissible Coordinate Projections and Regularized QHR Ray -/

namespace AdmissibleType

/-- First elliptic argument $w_1$ of `admissibleCoord`. -/
@[expose] def admissibleW1 (tp : AdmissibleType) (k₁ τ z₁ z₂ : ℂ) : ℂ :=
  match tp with
  | .I => z₁ + k₁ * τ
  | .II => -z₁ + k₁ * τ
  | .III => -z₂ + k₁ * τ
  | .IV => z₂ + k₁ * τ

theorem admissibleW1_def (tp : AdmissibleType) (k₁ τ z₁ z₂ : ℂ) :
    tp.admissibleW1 k₁ τ z₁ z₂ =
      match tp with
      | .I => z₁ + k₁ * τ
      | .II => -z₁ + k₁ * τ
      | .III => -z₂ + k₁ * τ
      | .IV => z₂ + k₁ * τ := rfl

/-- Second elliptic argument $w_2$ of `admissibleCoord`. -/
@[expose] def admissibleW2 (tp : AdmissibleType) (k₁ k₂ τ z₁ z₂ : ℂ) : ℂ :=
  match tp with
  | .I => z₂ - (k₁ + k₂) * τ
  | .II => -z₂ - (k₁ + k₂) * τ
  | .III => -z₁ - (k₁ + k₂) * τ
  | .IV => z₁ - (k₁ + k₂) * τ

theorem admissibleW2_def (tp : AdmissibleType) (k₁ k₂ τ z₁ z₂ : ℂ) :
    tp.admissibleW2 k₁ k₂ τ z₁ z₂ =
      match tp with
      | .I => z₂ - (k₁ + k₂) * τ
      | .II => -z₂ - (k₁ + k₂) * τ
      | .III => -z₁ - (k₁ + k₂) * τ
      | .IV => z₁ - (k₁ + k₂) * τ := rfl

/-- Auxiliary $t$-argument of `admissibleCoord`. -/
@[expose] def admissibleT (tp : AdmissibleType) (M k₁ k₂ τ z₁ z₂ t : ℂ) : ℂ :=
  match tp with
  | .I => (t + (k₁ + k₂) * z₁ - k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M
  | .II => (t - (k₁ + k₂) * z₁ + k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M
  | .III => (t + k₁ * z₁ - (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M
  | .IV => (t - k₁ * z₁ + (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M

theorem admissibleT_def (tp : AdmissibleType) (M k₁ k₂ τ z₁ z₂ t : ℂ) :
    tp.admissibleT M k₁ k₂ τ z₁ z₂ t =
      match tp with
      | .I => (t + (k₁ + k₂) * z₁ - k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M
      | .II => (t - (k₁ + k₂) * z₁ + k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M
      | .III => (t + k₁ * z₁ - (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M
      | .IV => (t - k₁ * z₁ + (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M := rfl

theorem admissibleCoord_eq_coord (tp : AdmissibleType) (M k₁ k₂ τ z₁ z₂ t : ℂ) :
    tp.admissibleCoord M k₁ k₂ τ z₁ z₂ t =
      coord (M * τ) (tp.admissibleW1 k₁ τ z₁ z₂) (tp.admissibleW2 k₁ k₂ τ z₁ z₂)
        (tp.admissibleT M k₁ k₂ τ z₁ z₂ t) := by
  rw [admissibleCoord_eq]
  cases tp <;> rfl

end AdmissibleType

/-- At $M = 1$, $(k_1, k_2) = (0, 0)$, and type `.I`, `principalAdmissibleWeight` reduces to
`integrableWeight m m₂`. -/
theorem principalAdmissibleWeight_one_zero (m m₂ : ℂ) :
    principalAdmissibleWeight .I 1 m m₂ 0 0 = integrableWeight m m₂ := by
  rw [principalAdmissibleWeight_eq .I one_ne_zero]
  ext <;> simp [AdmissibleType.weylElem_def, AdmissibleType.shiftVec_def] <;> ring

/-- First elliptic coordinate along the regularized QHR ray (`r > 0`). -/
@[expose] def qhrRegZ1 (σ : SmallN4Sector) (τ z : ℂ) (r : ℝ) : ℂ :=
  match σ with
  | .NS => z + τ / 2 - (r : ℂ) * I
  | .R => -z - (r : ℂ) * I

theorem qhrRegZ1_def (σ : SmallN4Sector) (τ z : ℂ) (r : ℝ) :
    qhrRegZ1 σ τ z r =
      match σ with
      | .NS => z + τ / 2 - (r : ℂ) * I
      | .R => -z - (r : ℂ) * I := rfl

/-- Second elliptic coordinate along the regularized QHR ray. -/
@[expose] def qhrRegZ2 (σ : SmallN4Sector) (τ z : ℂ) : ℂ :=
  match σ with
  | .NS => z - τ / 2
  | .R => -z - τ

theorem qhrRegZ2_def (σ : SmallN4Sector) (τ z : ℂ) :
    qhrRegZ2 σ τ z =
      match σ with
      | .NS => z - τ / 2
      | .R => -z - τ := rfl

/-- Auxiliary $t$-coordinate along the regularized QHR ray. -/
@[expose] def qhrRegT (σ : SmallN4Sector) (τ z : ℂ) (r : ℝ) : ℂ :=
  match σ with
  | .NS => τ / 4
  | .R => -z - (r : ℂ) * I / 2

theorem qhrRegT_def (σ : SmallN4Sector) (τ z : ℂ) (r : ℝ) :
    qhrRegT σ τ z r =
      match σ with
      | .NS => τ / 4
      | .R => -z - (r : ℂ) * I / 2 := rfl

/-- Regularized QHR Cartan trajectory approaching `qhrCoord τ z` (for `.NS`) and
`w0 (qhrCoord τ z)` (for `.R`) from inside `InWeylKacCone` as $r \to 0^+$. -/
def qhrRegCoord (σ : SmallN4Sector) (τ z : ℂ) (r : ℝ) : Cartan :=
  coord τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) (qhrRegT σ τ z r)

theorem qhrRegCoord_def (σ : SmallN4Sector) (τ z : ℂ) (r : ℝ) :
    qhrRegCoord σ τ z r = coord τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) (qhrRegT σ τ z r) := (rfl)

@[simp] theorem qhrRegCoord_NS_zero (τ z : ℂ) : qhrRegCoord .NS τ z 0 = qhrCoord τ z := by
  simp [qhrRegCoord, qhrRegZ1, qhrRegZ2, qhrRegT, qhrCoord_eq_coord]

@[simp] theorem qhrRegCoord_R_zero (τ z : ℂ) : qhrRegCoord .R τ z 0 = w0 (qhrCoord τ z) := by
  rw [qhrCoord_eq_coord, w0_coord]
  simp only [qhrRegCoord, qhrRegZ1, qhrRegZ2, qhrRegT, Complex.ofReal_zero, zero_mul, sub_zero,
    zero_div]
  congr 1 <;> ring

theorem qhrRegCoord_R_eq_w0 (τ z : ℂ) (r : ℝ) :
    qhrRegCoord .R τ z r = w0 (coord τ (z + τ / 2) (z - τ / 2 + (r : ℂ) * I) (τ / 4)) := by
  rw [w0_coord, qhrRegCoord_def]
  simp only [qhrRegZ1, qhrRegZ2, qhrRegT]
  congr 1 <;> ring

/-- On `InSmallN4Strip τ z`, the regularized QHR coordinates lie inside `InWeylKacCone` for all
sufficiently small $r > 0$. -/
theorem eventually_inWeylKacCone_qhrReg (σ : SmallN4Sector) {τ z : ℂ} (h : InSmallN4Strip τ z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, InWeylKacCone τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z) := by
  obtain ⟨h1, h2⟩ := (inSmallN4Strip_iff τ z).mp h
  let δ : ℝ := min (-z.im) (z.im + τ.im / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
  have hr1 : r < -z.im := lt_of_lt_of_le hrδ (min_le_left _ _)
  have hr2 : r < z.im + τ.im / 2 := lt_of_lt_of_le hrδ (min_le_right _ _)
  cases σ <;> rw [inWeylKacCone_iff] <;>
    simp only [qhrRegZ1, qhrRegZ2, Complex.add_im, Complex.sub_im, Complex.neg_im,
      Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 2. Denominator Nonvanishing, Vanishing Identities, Continuity, and Sharpness -/

private lemma notMem_lattice_of_im_bounds_a11 {τ w : ℂ} (hτ : 0 < τ.im)
    (hlo : -τ.im < w.im) (hhi : w.im < τ.im) (hne : w.im ≠ 0) :
    w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
    Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
    zero_mul] at hlo hhi hne
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt ha
    nlinarith
  · exact hne (by simp)
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith

/-- Both $\widehat{A}(1,1)$ denominators `a11Denom sign τ z₁ z₂` are nonzero on `InWeylKacCone`. -/
theorem a11Denom_ne_zero_of_inWeylKacCone (sign : Bool) {τ z₁ z₂ : ℂ}
    (h : InWeylKacCone τ z₁ z₂) : a11Denom sign τ z₁ z₂ ≠ 0 := by
  have hτ := h.im_tau_pos
  obtain ⟨h1, h2, h3⟩ := (inWeylKacCone_iff τ z₁ z₂).mp h
  have hsum : jacobiTheta11 τ (z₁ + z₂) ≠ 0 :=
    jacobiTheta11_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
      (by simp; linarith) (by simp; linarith) (by simp; linarith))
  have hdiff : jacobiTheta11 τ (z₁ - z₂) ≠ 0 :=
    jacobiTheta11_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
      (by simp; linarith) (by simp; linarith) (by simp; linarith))
  have heta4 : cexp (π * I * τ / 6) * η τ ^ 4 ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 4 (eta_ne_zero hτ))
  have hnum : cexp (π * I * τ / 6) * η τ ^ 4 * jacobiTheta11 τ (z₁ + z₂) *
      jacobiTheta11 τ (z₁ - z₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero heta4 hsum) hdiff
  rw [a11Denom_def]
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hz1 : jacobiTheta11 τ z₁ ≠ 0 :=
      jacobiTheta11_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
        (by linarith) (by linarith) (by linarith))
    have hz2 : jacobiTheta11 τ z₂ ≠ 0 :=
      jacobiTheta11_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
        (by linarith) (by linarith) (by linarith))
    exact div_ne_zero hnum (mul_ne_zero (pow_ne_zero 2 hz1) (pow_ne_zero 2 hz2))
  · simp only [↓reduceIte]
    have hz1 : jacobiTheta10 τ z₁ ≠ 0 :=
      jacobiTheta10_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
        (by simp; linarith) (by simp; linarith) (by simp; linarith))
    have hz2 : jacobiTheta10 τ z₂ ≠ 0 :=
      jacobiTheta10_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
        (by simp; linarith) (by simp; linarith) (by simp; linarith))
    exact div_ne_zero hnum (mul_ne_zero (pow_ne_zero 2 hz1) (pow_ne_zero 2 hz2))

/-- Base case of the Weyl--Kac denominator-character product at $\lambda = 0$. -/
theorem a11Denom_mul_a11Char_irred_zero (sign : Bool) (p₀ : ZMod 2) (τ z₁ z₂ t : ℂ) :
    a11Denom sign τ z₁ z₂ * a11Char sign (a11IrredGrading 0 p₀) (coord τ z₁ z₂ t) =
      (if sign ∨ p₀ = 0 then 1 else -1) * a11Denom sign τ z₁ z₂ := by
  rw [a11Char_irred_zero, mul_comm]

/-- Along the regularized QHR ray, `a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z)` converges
to `0` as $r \to 0^+$ for every `(τ, z) ∈ InSmallN4Strip`, because `qhrRegZ1 - qhrRegZ2 = τ - r I`
approaches the simple lattice zero $\tau$ of $\vartheta_{11}(\tau, \cdot)$. -/
theorem tendsto_a11Denom_qhrReg_zero (σ : SmallN4Sector) (sign : Bool) {τ z : ℂ}
    (h : InSmallN4Strip τ z) :
    Tendsto (fun r : ℝ ↦ a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z)) (𝓝[>] 0) (𝓝 0) := by
  have hτ := h.im_tau_pos
  obtain ⟨h1, h2⟩ := (inSmallN4Strip_iff τ z).mp h
  have hcont : ContinuousAt
      (fun r : ℝ ↦ a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z)) 0 := by
    have hz1_im : 0 < (qhrRegZ1 σ τ z 0).im ∧ (qhrRegZ1 σ τ z 0).im < τ.im := by
      cases σ <;> simp [qhrRegZ1] <;> constructor <;> linarith
    have hz2_im : -τ.im < (qhrRegZ2 σ τ z).im ∧ (qhrRegZ2 σ τ z).im < 0 := by
      cases σ <;> simp [qhrRegZ2] <;> constructor <;> linarith
    have hc_z1 : Continuous fun r : ℝ ↦ qhrRegZ1 σ τ z r := by
      cases σ <;> simp only [qhrRegZ1] <;> fun_prop
    have hc_num : ContinuousAt (fun r : ℝ ↦ cexp (π * I * τ / 6) * η τ ^ 4 *
        jacobiTheta11 τ (qhrRegZ1 σ τ z r + qhrRegZ2 σ τ z) *
        jacobiTheta11 τ (qhrRegZ1 σ τ z r - qhrRegZ2 σ τ z)) 0 := by
      refine ((continuousAt_const.mul ?_).mul ?_)
      · exact ((differentiable_jacobiTheta11 hτ).continuous.comp
          (hc_z1.add continuous_const)).continuousAt
      · exact ((differentiable_jacobiTheta11 hτ).continuous.comp
          (hc_z1.sub continuous_const)).continuousAt
    rw [show (fun r : ℝ ↦ a11Denom sign τ (qhrRegZ1 σ τ z r) (qhrRegZ2 σ τ z)) = _ from
      funext fun r ↦ a11Denom_def sign τ _ _]
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hd1 : jacobiTheta11 τ (qhrRegZ1 σ τ z 0) ≠ 0 :=
        jacobiTheta11_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
          (by linarith [hz1_im.1]) hz1_im.2 (by linarith [hz1_im.1]))
      have hd2 : jacobiTheta11 τ (qhrRegZ2 σ τ z) ≠ 0 :=
        jacobiTheta11_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
          hz2_im.1 (by linarith [hz2_im.2]) (by linarith [hz2_im.2]))
      refine hc_num.div ?_ (mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2))
      exact ((((differentiable_jacobiTheta11 hτ).continuous.comp hc_z1).pow 2).mul
        continuous_const).continuousAt
    · simp only [↓reduceIte]
      have hd1 : jacobiTheta10 τ (qhrRegZ1 σ τ z 0) ≠ 0 :=
        jacobiTheta10_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
          (by simp; linarith [hz1_im.1]) (by simp; linarith [hz1_im.2])
          (by simp; linarith [hz1_im.1]))
      have hd2 : jacobiTheta10 τ (qhrRegZ2 σ τ z) ≠ 0 :=
        jacobiTheta10_ne_zero hτ (notMem_lattice_of_im_bounds_a11 hτ
          (by simp; linarith [hz2_im.1]) (by simp; linarith [hz2_im.2])
          (by simp; linarith [hz2_im.2]))
      refine hc_num.div ?_ (mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2))
      have hc10 : Continuous fun u : ℂ ↦ jacobiTheta10 τ u := by
        have heq : (fun u : ℂ ↦ jacobiTheta10 τ u) =
            fun u ↦ -jacobiTheta11 τ (u + 1 / 2) := funext fun u ↦ by
          rw [jacobiTheta11_add_half, neg_neg]
        rw [heq]
        exact ((differentiable_jacobiTheta11 hτ).continuous.comp
          (continuous_id.add continuous_const)).neg
      exact (((hc10.comp hc_z1).pow 2).mul continuous_const).continuousAt
  have hval0 : a11Denom sign τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) = 0 := by
    have hdiff : qhrRegZ1 σ τ z 0 - qhrRegZ2 σ τ z = τ := by
      cases σ <;> simp [qhrRegZ1, qhrRegZ2]
    have hthτ : jacobiTheta11 τ τ = 0 := by
      simpa using jacobiTheta11_add_tau τ 0
    rw [a11Denom_def, hdiff, hthτ]
    cases sign <;> simp
  exact hval0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Exact vanishing identity $\Phi^{(A(1|1))[m, m+1]}(\tau, w, w - \tau, t) = 0$ for all
$m \in \mathbb{R}$ and $\tau, w, t \in \mathbb{C}$, proved via the involution $j \mapsto -j - 1$.
-/
theorem appellA11Phi_self_sub_tau_eq_zero (m : ℝ) (τ w t : ℂ) :
    appellA11Phi m (m + 1) τ w (w - τ) t = 0 := by
  rw [appellA11Phi_def, appellA11Phi1_def, appellA11Phi2_def, ← mul_sub]
  suffices hsum : (∑' j : ℤ, appellA11Term1 m (m + 1) τ w (w - τ) j) =
      ∑' j : ℤ, appellA11Term2 m (m + 1) τ w (w - τ) j by
    rw [hsum, sub_self, mul_zero]
  let e : ℤ ≃ ℤ := ⟨fun j ↦ -j - 1, fun j ↦ -j - 1, fun j ↦ by ring, fun j ↦ by ring⟩
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [e, Equiv.coe_fn_mk, appellA11Term1_def, appellA11Term2_def]
  set E : ℂ := cexp (2 * π * I * (w + (j : ℂ) * τ))
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hinv : cexp (2 * π * I * (-(w - τ) + ((-j - 1 : ℤ) : ℂ) * τ)) = E⁻¹ := by
    dsimp only [E]
    rw [← Complex.exp_neg]
    congr 1; push_cast; ring
  rw [hinv]
  by_cases hE1 : E = 1
  · rw [hE1, inv_one, sub_self]; simp
  · have hden : (1 - E⁻¹) ^ 2 = (1 - E) ^ 2 / E ^ 2 := by
      field_simp [hE0]
      ring
    rw [hden, div_div_eq_mul_div, ← exp_natCast_mul]
    congr 1
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

/-- Half-period shifted corollary
$\Phi^{(A(1|1))[m, m+1]}(\tau, w + 1/2, w - \tau + 1/2, t) = 0$. -/
theorem appellA11Phi_self_sub_tau_add_half_eq_zero (m : ℝ) (τ w t : ℂ) :
    appellA11Phi m (m + 1) τ (w + 1 / 2) (w - τ + 1 / 2) t = 0 := by
  rw [show w - τ + (1 / 2 : ℂ) = (w + 1 / 2) - τ by ring]
  exact appellA11Phi_self_sub_tau_eq_zero m τ (w + 1 / 2) t

private lemma differentiableAt_tsum_a11_of_tail_bound {T : ℤ → ℂ → ℂ} {U : Set ℂ} {u₀ : ℂ}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U) (N : ℕ) {g : ℤ → ℝ} (hg : Summable g)
    (hg_nn : ∀ j : ℤ, 0 ≤ g j) (hT_diff : ∀ j : ℤ, DifferentiableOn ℂ (T j) U)
    (hT_bound : ∀ j : ℤ, N < j.natAbs → ∀ u ∈ U, ‖T j u‖ ≤ g j)
    (hT_summ : ∀ u ∈ U, Summable fun j : ℤ ↦ T j u) :
    DifferentiableAt ℂ (fun u ↦ ∑' j : ℤ, T j u) u₀ := by
  let F : ℤ → ℂ → ℂ := fun j u ↦ if j.natAbs ≤ N then 0 else T j u
  have hF_diff : ∀ j : ℤ, DifferentiableOn ℂ (F j) U := fun j ↦ by
    by_cases hj : j.natAbs ≤ N <;> simp [F, hj, differentiableOn_const, hT_diff j]
  have hF_le : ∀ (j : ℤ) (u : ℂ), u ∈ U → ‖F j u‖ ≤ g j := fun j u hu ↦ by
    by_cases hj : j.natAbs ≤ N
    · simpa [F, hj] using hg_nn j
    · simpa [F, hj] using hT_bound j (not_le.mp hj) u hu
  have htail := Complex.differentiableOn_tsum_of_summable_norm hg hF_diff hU hF_le
  refine ((DifferentiableAt.fun_sum fun j (_ : j ∈ Finset.Icc (-N : ℤ) N) ↦
    (hT_diff j u₀ hu₀).differentiableAt (hU.mem_nhds hu₀)).add
    ((htail u₀ hu₀).differentiableAt (hU.mem_nhds hu₀))).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hu₀] with u hu
  rw [← (hT_summ u hu).sum_add_tsum_compl (s := Finset.Icc (-N : ℤ) N),
    tsum_subtype (↑(Finset.Icc (-N : ℤ) N) : Set ℤ)ᶜ (fun j ↦ T j u)]
  refine congrArg _ (tsum_congr fun j ↦ ?_)
  have hmem : j ∈ (↑(Finset.Icc (-N : ℤ) N) : Set ℤ)ᶜ ↔ ¬ j.natAbs ≤ N := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega
  by_cases hj : j.natAbs ≤ N
  · rw [Set.indicator_of_notMem (by rw [hmem]; exact not_not.mpr hj)]; simp [F, hj]
  · rw [Set.indicator_of_mem (hmem.mpr hj)]; simp [F, hj]

/-- Complex differentiability at `u = 0` of `appellA11Phi` along any complex affine line
`u ↦ (w₁₀ + a₁ * u, w₂₀ + a₂ * u, t₀ + a₃ * u)` avoiding the period lattice at `u = 0`. -/
theorem differentiableAt_appellA11Phi_affine {m : ℝ} (hm : 0 < m) (s : ℝ) {σ' : ℂ}
    (hσ' : 0 < σ'.im) {w₁₀ w₂₀ : ℂ}
    (hw₁ : w₁₀ ∉ (UpperHalfPlane.periodPair ⟨σ', hσ'⟩).lattice)
    (hw₂ : w₂₀ ∉ (UpperHalfPlane.periodPair ⟨σ', hσ'⟩).lattice)
    (a₁ a₂ a₃ t₀ : ℂ) :
    DifferentiableAt ℂ
      (fun u : ℂ ↦ appellA11Phi m s σ' (w₁₀ + a₁ * u) (w₂₀ + a₂ * u) (t₀ + a₃ * u)) 0 := by
  let L := UpperHalfPlane.periodPair ⟨σ', hσ'⟩
  have hopen1 : IsOpen {u : ℂ | w₁₀ + a₁ * u ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage
      (continuous_const.add (continuous_const.mul continuous_id))
  have hopen2 : IsOpen {u : ℂ | w₂₀ + a₂ * u ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage
      (continuous_const.add (continuous_const.mul continuous_id))
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hopen1 0 (by simpa using hw₁)
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp hopen2 0 (by simpa using hw₂)
  let r₀ : ℝ := min (min r₁ r₂) 1
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) one_pos
  let R₁ : ℝ := |w₁₀.im| + ‖a₁‖
  let R₂ : ℝ := |w₂₀.im| + ‖a₂‖
  have him_le : ∀ (w a u : ℂ), u ∈ Metric.ball (0 : ℂ) r₀ → |(w + a * u).im| ≤ |w.im| + ‖a‖ := by
    intro w a u hu
    have hu1 : ‖u‖ < 1 := by
      simpa [dist_zero_right] using lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ 1)
    calc |(w + a * u).im|
        = |w.im + (a * u).im| := by rw [Complex.add_im]
      _ ≤ |w.im| + |(a * u).im| := abs_add_le _ _
      _ ≤ |w.im| + ‖a * u‖ := by gcongr; exact Complex.abs_im_le_norm _
      _ = |w.im| + ‖a‖ * ‖u‖ := by rw [norm_mul]
      _ ≤ |w.im| + ‖a‖ * 1 := by gcongr
      _ = |w.im| + ‖a‖ := by ring
  obtain ⟨N₁, hN₁⟩ := exists_nat_norm_appellA11Term1_le hm s hσ' R₁ R₂
  obtain ⟨N₂, hN₂⟩ := exists_nat_norm_appellA11Term2_le hm s hσ' R₁ R₂
  have hd1 : DifferentiableAt ℂ
      (fun u : ℂ ↦ ∑' j : ℤ, appellA11Term1 m s σ' (w₁₀ + a₁ * u) (w₂₀ + a₂ * u) j) 0 :=
    differentiableAt_tsum_a11_of_tail_bound Metric.isOpen_ball (Metric.mem_ball_self hr₀) N₁
      (summable_appellGaussianBound hm hσ' _ _) (fun _ ↦ by positivity)
      (fun j u hu ↦ DifferentiableAt.differentiableWithinAt <| by
        simp_rw [appellA11Term1_def]
        have hnot1 : w₁₀ + a₁ * u ∉ L.lattice :=
          hsub₁ (Metric.ball_subset_ball ((min_le_left _ 1).trans (min_le_left r₁ r₂)) hu)
        exact (by fun_prop : DifferentiableAt ℂ (fun v ↦ cexp (2 * π * I *
          (m * j * ((w₁₀ + a₁ * v) + (w₂₀ + a₂ * v)) + s * (w₁₀ + a₁ * v)) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * σ')) u).div (by fun_prop)
          (pow_ne_zero 2 (sub_ne_zero.mpr
            ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hσ' _).mpr hnot1 j).symm)))
      (fun j hj u hu ↦ hN₁ j hj _ _ (him_le w₁₀ a₁ u hu) (him_le w₂₀ a₂ u hu))
      (fun u _ ↦ summable_appellA11Term1 hm hσ' s _ _)
  have hd2 : DifferentiableAt ℂ
      (fun u : ℂ ↦ ∑' j : ℤ, appellA11Term2 m s σ' (w₁₀ + a₁ * u) (w₂₀ + a₂ * u) j) 0 :=
    differentiableAt_tsum_a11_of_tail_bound Metric.isOpen_ball (Metric.mem_ball_self hr₀) N₂
      (summable_appellGaussianBound hm hσ' _ _) (fun _ ↦ by positivity)
      (fun j u hu ↦ DifferentiableAt.differentiableWithinAt <| by
        simp_rw [appellA11Term2_def]
        have hnot2 : w₂₀ + a₂ * u ∉ L.lattice :=
          hsub₂ (Metric.ball_subset_ball ((min_le_left _ 1).trans (min_le_right r₁ r₂)) hu)
        exact (by fun_prop : DifferentiableAt ℂ (fun v ↦ cexp (2 * π * I *
          (-m * j * ((w₁₀ + a₁ * v) + (w₂₀ + a₂ * v)) - s * (w₂₀ + a₂ * v)) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * σ')) u).div (by fun_prop)
          (pow_ne_zero 2 (sub_ne_zero.mpr
            ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hσ' _).mpr hnot2 j).symm)))
      (fun j hj u hu ↦ hN₂ j hj _ _ (him_le w₁₀ a₁ u hu) (him_le w₂₀ a₂ u hu))
      (fun u _ ↦ summable_appellA11Term2 hm hσ' s _ _)
  have hexp : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (-2 * π * I * m * (t₀ + a₃ * u))) 0 := by
    fun_prop
  refine ((hexp.mul hd1).sub (hexp.mul hd2)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ ?_)
  simp [appellA11Phi_def, appellA11Phi1_def, appellA11Phi2_def]

/-- Right-hand radial limit $r \to 0^+$ for `appellA11Phi` along an affine line avoiding the period
lattice at $r = 0$. -/
theorem tendsto_appellA11Phi_affine_nhdsGT_zero {m : ℝ} (hm : 0 < m) (s : ℝ) {σ' : ℂ}
    (hσ' : 0 < σ'.im) {w₁₀ w₂₀ : ℂ}
    (hw₁ : w₁₀ ∉ (UpperHalfPlane.periodPair ⟨σ', hσ'⟩).lattice)
    (hw₂ : w₂₀ ∉ (UpperHalfPlane.periodPair ⟨σ', hσ'⟩).lattice)
    (a₁ a₂ a₃ t₀ : ℂ) :
    Tendsto
      (fun r : ℝ ↦ appellA11Phi m s σ' (w₁₀ + a₁ * (r : ℂ)) (w₂₀ + a₂ * (r : ℂ))
        (t₀ + a₃ * (r : ℂ)))
      (𝓝[>] 0) (𝓝 (appellA11Phi m s σ' w₁₀ w₂₀ t₀)) := by
  have hc := (differentiableAt_appellA11Phi_affine hm s hσ' hw₁ hw₂ a₁ a₂ a₃ t₀).continuousAt
  have hcomp : ContinuousAt
      (fun r : ℝ ↦ appellA11Phi m s σ' (w₁₀ + a₁ * (r : ℂ)) (w₂₀ + a₂ * (r : ℂ))
        (t₀ + a₃ * (r : ℂ))) 0 :=
    hc.comp_of_eq Complex.continuous_ofReal.continuousAt Complex.ofReal_zero
  simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
    hcomp.tendsto.mono_left nhdsWithin_le_nhds

/-- For every admissible parameter tuple `(tp, M, k₁, k₂)` satisfying `tp.paramRange M k₁ k₂`
(`0 < M`), every `(τ, z)` in `InSmallN4Strip τ z`, either sector `σ`, and any real shift
`shift : ℝ` (such as `0` or `1 / 2`), the specialized arguments `admissibleW1 + shift` and
`admissibleW2 + shift` at `r = 0` avoid the period lattice `ℤ(M τ) + ℤ`. -/
theorem admissibleW_notMem_lattice_of_qhrStrip (tp : AdmissibleType) {M : ℕ} (hM : 0 < M)
    {k₁ k₂ : ℤ} (hrange : tp.paramRange M k₁ k₂) (σ : SmallN4Sector) {τ z : ℂ}
    (h : InSmallN4Strip τ z) (shift : ℝ) :
    let hMτ := im_natCast_mul_pos hM h.im_tau_pos
    tp.admissibleW1 k₁ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) + (shift : ℂ) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice ∧
      tp.admissibleW2 k₁ k₂ τ (qhrRegZ1 σ τ z 0) (qhrRegZ2 σ τ z) + (shift : ℂ) ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice := by
  have hτ := h.im_tau_pos
  have hMτ := im_natCast_mul_pos hM hτ
  obtain ⟨hz1_strip, hz2_strip⟩ := (inSmallN4Strip_iff τ z).mp h
  have hMτ_im : ((M : ℂ) * τ).im = (M : ℝ) * τ.im := by
    rw [show (M : ℂ) * τ = ((M : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
  set z₁ := qhrRegZ1 σ τ z 0
  set z₂ := qhrRegZ2 σ τ z
  have hz₁ : 0 < z₁.im ∧ z₁.im < τ.im / 2 := by
    cases σ <;> simp [z₁, qhrRegZ1] <;> constructor <;> linarith
  have hz₂ : -τ.im < z₂.im ∧ z₂.im < -(τ.im / 2) := by
    cases σ <;> simp [z₂, qhrRegZ2] <;> constructor <;> linarith
  rw [AdmissibleType.paramRange_def] at hrange
  have hw1_bounds : 0 < (tp.admissibleW1 k₁ τ z₁ z₂ + (shift : ℂ)).im ∧
      (tp.admissibleW1 k₁ τ z₁ z₂ + (shift : ℂ)).im < ((M : ℂ) * τ).im := by
    rw [hMτ_im]
    cases tp
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hk1R : (0 : ℝ) ≤ k₁ := by exact_mod_cast hk1
      have hhi : (k₁ : ℝ) + 1 / 2 ≤ (M : ℝ) := by
        have : 2 * k₁ + 1 ≤ (M : ℤ) := by omega
        have hR : (2 : ℝ) * k₁ + 1 ≤ M := by exact_mod_cast this
        linarith
      simp only [AdmissibleType.admissibleW1, Complex.add_im, Complex.ofReal_im, add_zero,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hk1R : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk1
      have hhi : (k₁ : ℝ) < (M : ℝ) := by
        have : k₁ < (M : ℤ) := by omega
        exact_mod_cast this
      simp only [AdmissibleType.admissibleW1, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
        add_zero, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hk1R : (0 : ℝ) ≤ k₁ := by exact_mod_cast hk1
      have hhi : (k₁ : ℝ) + 1 ≤ (M : ℝ) := by
        have : k₁ + 1 ≤ (M : ℤ) := by omega
        exact_mod_cast this
      simp only [AdmissibleType.admissibleW1, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
        add_zero, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hk1R : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk1
      have hhi : (k₁ : ℝ) - 1 / 2 < (M : ℝ) := by
        have : k₁ ≤ (M : ℤ) := by omega
        have hR : (k₁ : ℝ) ≤ M := by exact_mod_cast this
        linarith
      simp only [AdmissibleType.admissibleW1, Complex.add_im, Complex.ofReal_im, add_zero,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
  have hw2_bounds : -((M : ℂ) * τ).im < (tp.admissibleW2 k₁ k₂ τ z₁ z₂ + (shift : ℂ)).im ∧
      (tp.admissibleW2 k₁ k₂ τ z₁ z₂ + (shift : ℂ)).im < 0 := by
    rw [hMτ_im]
    cases tp
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hlo : (k₁ : ℝ) + k₂ + 1 ≤ (M : ℝ) := by
        have : k₁ + k₂ + 1 ≤ (M : ℤ) := by omega
        exact_mod_cast this
      have hnn : (0 : ℝ) ≤ (k₁ : ℝ) + k₂ := by
        have : 0 ≤ k₁ + k₂ := by omega
        exact_mod_cast this
      simp only [AdmissibleType.admissibleW2, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        add_zero, Complex.mul_im, Complex.add_re, Complex.intCast_re, Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hlo : (k₁ : ℝ) + k₂ ≤ (M : ℝ) := by
        have : k₁ + k₂ ≤ (M : ℤ) := by omega
        exact_mod_cast this
      have hge2 : (2 : ℝ) ≤ (k₁ : ℝ) + k₂ := by
        have : 2 ≤ k₁ + k₂ := by omega
        exact_mod_cast this
      simp only [AdmissibleType.admissibleW2, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.ofReal_im, add_zero, Complex.mul_im, Complex.add_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hlo : (k₁ : ℝ) + k₂ + 1 / 2 ≤ (M : ℝ) := by
        have : k₁ + k₂ + 1 ≤ (M : ℤ) := by omega
        have hR : (k₁ : ℝ) + k₂ + 1 ≤ M := by exact_mod_cast this
        linarith
      have hge1 : (1 : ℝ) ≤ (k₁ : ℝ) + k₂ := by
        have : 1 ≤ k₁ + k₂ := by omega
        exact_mod_cast this
      simp only [AdmissibleType.admissibleW2, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.ofReal_im, add_zero, Complex.mul_im, Complex.add_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hk1, hk2, hsum⟩ := hrange
      have hlo : (k₁ : ℝ) + k₂ ≤ (M : ℝ) := by
        have : k₁ + k₂ ≤ (M : ℤ) := by omega
        exact_mod_cast this
      have hge1 : (1 : ℝ) ≤ (k₁ : ℝ) + k₂ := by
        have : 1 ≤ k₁ + k₂ := by omega
        exact_mod_cast this
      simp only [AdmissibleType.admissibleW2, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        add_zero, Complex.mul_im, Complex.add_re, Complex.intCast_re, Complex.intCast_im, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨notMem_lattice_of_im_bounds_a11 hMτ (by linarith [hw1_bounds.1]) hw1_bounds.2
      (by linarith [hw1_bounds.1]),
    notMem_lattice_of_im_bounds_a11 hMτ hw2_bounds.1 (by linarith [hw2_bounds.2])
      (by linarith [hw2_bounds.2])⟩

/-- **Hypothesis sharpness for `InWeylKacCone` (under standard Lean axioms)**: outside the open
Weyl--Kac chamber, at $(\tau, z_1, z_2) = (2i, i/2, i/2)$ where $\mathrm{Im}\,\tau = 2 > 0$ but
$\mathrm{Im}(z_1 + z_2) = 1 \not< 0$, there exists $m_2 \le 1$ for which the integrable
supercharacter identity $\widehat{R}^{(-)} \cdot \mathrm{ch}^{(-)}_{L(\Lambda^{[K(1), m_2]})} =
\Phi^{(A(1|1))[1, m_2+1]}$ fails. -/
theorem exists_not_integrable_char_outside_weylKacCone :
    ∃ (τ z₁ z₂ : ℂ) (m₂ : ℕ), 0 < τ.im ∧ m₂ ≤ 1 ∧ ¬ InWeylKacCone τ z₁ z₂ ∧
      a11Denom false τ z₁ z₂ *
          a11Char false (a11IrredGrading (integrableWeight 1 m₂) 0) (coord τ z₁ z₂ 0) ≠
        appellA11Phi 1 (m₂ + 1) τ z₁ z₂ 0 := by
  have hτ : 0 < ((2 : ℂ) * I).im := by simp
  have hnot_cone : ¬ InWeylKacCone (2 * I) (I / 2) (I / 2) := by
    rw [inWeylKacCone_iff]; simp
  have hden0 : a11Denom false (2 * I) (I / 2) (I / 2) = 0 := by
    rw [a11Denom_def, sub_self, jacobiTheta11_zero]; simp
  have hz_not : (I / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨2 * I, hτ⟩).lattice :=
    notMem_lattice_of_im_bounds_a11 hτ (by simp; norm_num) (by simp; norm_num) (by simp)
  have h2z_not : (I / 2 + I / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨2 * I, hτ⟩).lattice :=
    notMem_lattice_of_im_bounds_a11 hτ (by simp; norm_num) (by simp) (by simp)
  have hphi_ne : appellPhi 1 1 (2 * I) (I / 2) (I / 2) 0 ≠ 0 := by
    have hshift := appellPhi_one_int hτ 1 (I / 2) (I / 2) 0
      ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz_not)
      ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz_not)
    simp only [Int.cast_one] at hshift
    rw [hshift, appellPhi_one_zero_eq_eta_cube_mul_jacobiTheta11 hτ (I / 2) (I / 2) 0 hz_not hz_not]
    have hth1 := jacobiTheta11_ne_zero hτ hz_not
    have hth2 := jacobiTheta11_ne_zero hτ h2z_not
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _))
      (div_ne_zero (mul_ne_zero (pow_ne_zero 3 (eta_ne_zero hτ)) hth2) (mul_ne_zero hth1 hth1))
  have hdiff := appellA11Phi_sub_add_one one_pos 1 hτ (I / 2) (I / 2) 0
  by_cases h0 : appellA11Phi 1 ((0 : ℕ) + 1) (2 * I) (I / 2) (I / 2) 0 ≠ 0
  · exact ⟨2 * I, I / 2, I / 2, 0, hτ, by omega, hnot_cone, by rw [hden0, zero_mul]; exact h0.symm⟩
  · push Not at h0
    simp only [Nat.cast_zero, zero_add] at h0
    have h1 : appellA11Phi 1 ((1 : ℕ) + 1) (2 * I) (I / 2) (I / 2) 0 ≠ 0 := by
      intro h10
      simp only [Nat.cast_one] at h10
      rw [h0, h10, sub_zero] at hdiff
      exact hphi_ne hdiff.symm
    exact ⟨2 * I, I / 2, I / 2, 1, hτ, le_rfl, hnot_cone, by rw [hden0, zero_mul]; exact h1.symm⟩

/-! ### 3. Kac--Wakimoto Principal Admissible Characters and $\alpha_0$-Wall Limit -/

/-- **Gorelik--Kac / Kac--Wakimoto Integrable Character Formula for $\widehat{A}(1,1)$ (`M = 1`).**
For any positive integer `0 < m`, integer `m₂ ≤ m`, `(τ, z₁, z₂) ∈ InWeylKacCone τ z₁ z₂`,
`t: ℂ`, and `sign: Bool`, the $M = 1$ integer-level relatively integrable atypical
$\widehat{A}(1,1)$-module $L(\Lambda^{[K(m), m_2]}; 0)$ has `(±)` character multiplied by the
rank-2 $\widehat{\mathfrak{psl}}(2\mid 2)$ Weyl--Kac denominator `a11Denom` ($\eta(\tau)^4$) given
by $(-1)^{m_2 + 1} \Phi^{(A(1|1))[m, m_2 + 1]}(\tau, z_1 + 1/2, z_2 + 1/2, t)$ for `sign = true`
(`(+)`) and $\Phi^{(A(1|1))[m, m_2 + 1]}(\tau, z_1, z_2, t)$ for `sign = false` (`(-)`).

Citations: M. Gorelik, V. G. Kac, *Japan. J. Math.* 10 (2015), 135--235, Thm. 1.1 & §§10--13;
V. G. Kac, M. Wakimoto, *Transform. Groups* 19 (2014), 387--455, §§7--8. -/
megatheorem kac_wakimoto_a11_admissible_character
    (m m₂ : ℕ) (hm : 0 < m) (hm₂ : m₂ ≤ m)
    {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂) (t : ℂ) (sign : Bool) :
    a11Denom sign τ z₁ z₂ *
        a11Char sign (a11IrredGrading (integrableWeight m m₂) 0) (coord τ z₁ z₂ t) =
      if sign then
        (-1 : ℂ) ^ (m₂ + 1) *
          appellA11Phi m (m₂ + 1) τ (z₁ + 1 / 2) (z₂ + 1 / 2) t
      else
        appellA11Phi m (m₂ + 1) τ z₁ z₂ t

/-- **Kac--Wakimoto Principal Admissible Character Conjecture for $\widehat{A}(1,1)$ (`M ≥ 1`).**
Conjectural extension of `kac_wakimoto_a11_admissible_character` to all principal admissible
$\widehat{A}(1,1)$-modules $L(\Lambda^{(M)[K(m), m_2](\mathrm{tp})}_{k_1, k_2}; 0)$ across all
four types `tp: AdmissibleType`, positive integers `0 < M` and `0 < m` with `Nat.Coprime M m`,
`m₂ ≤ m`, `(k₁, k₂)` in `tp.paramRange M k₁ k₂`, and `(τ, z₁, z₂) ∈ InWeylKacCone τ z₁ z₂`.
See V. G. Kac, M. Wakimoto, *Transform. Groups* 19 (2014), 387--455, §§7--8; *Adv. Math.* 300
(2016), 17--70; *Trans. Moscow Math. Soc.* 78 (2017), 9--74, §8. -/
def KacWakimotoA11AdmissibleConjecture : Prop :=
  ∀ (tp : AdmissibleType) {M : ℕ} (m m₂ : ℕ) (k₁ k₂ : ℤ),
    0 < M → 0 < m → Nat.Coprime M m → m₂ ≤ m → tp.paramRange M k₁ k₂ →
    ∀ {τ z₁ z₂ : ℂ}, InWeylKacCone τ z₁ z₂ → ∀ (t : ℂ) (sign : Bool),
      a11Denom sign τ z₁ z₂ *
          a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
            (coord τ z₁ z₂ t) =
        if sign then
          (-1 : ℂ) ^ (m₂ + 1) *
            appellA11Phi m (m₂ + 1) (M * τ)
              (tp.admissibleW1 k₁ τ z₁ z₂ + 1 / 2)
              (tp.admissibleW2 k₁ k₂ τ z₁ z₂ + 1 / 2)
              (tp.admissibleT M k₁ k₂ τ z₁ z₂ t)
        else
          appellA11Phi m (m₂ + 1) (M * τ)
            (tp.admissibleW1 k₁ τ z₁ z₂) (tp.admissibleW2 k₁ k₂ τ z₁ z₂)
            (tp.admissibleT M k₁ k₂ τ z₁ z₂ t)

/-- Definitional unfolding of `KacWakimotoA11AdmissibleConjecture`. -/
theorem kacWakimotoA11AdmissibleConjecture_def :
    KacWakimotoA11AdmissibleConjecture ↔
      ∀ (tp : AdmissibleType) {M : ℕ} (m m₂ : ℕ) (k₁ k₂ : ℤ),
        0 < M → 0 < m → Nat.Coprime M m → m₂ ≤ m → tp.paramRange M k₁ k₂ →
        ∀ {τ z₁ z₂ : ℂ}, InWeylKacCone τ z₁ z₂ → ∀ (t : ℂ) (sign : Bool),
          a11Denom sign τ z₁ z₂ *
              a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
                (coord τ z₁ z₂ t) =
            if sign then
              (-1 : ℂ) ^ (m₂ + 1) *
                appellA11Phi m (m₂ + 1) (M * τ)
                  (tp.admissibleW1 k₁ τ z₁ z₂ + 1 / 2)
                  (tp.admissibleW2 k₁ k₂ τ z₁ z₂ + 1 / 2)
                  (tp.admissibleT M k₁ k₂ τ z₁ z₂ t)
            else
              appellA11Phi m (m₂ + 1) (M * τ)
                (tp.admissibleW1 k₁ τ z₁ z₂) (tp.admissibleW2 k₁ k₂ τ z₁ z₂)
                (tp.admissibleT M k₁ k₂ τ z₁ z₂ t) :=
  Iff.rfl

/-- Conditional derivation of the $M = 1$ integrable character formula from
`KacWakimotoA11AdmissibleConjecture`. -/
theorem kac_wakimoto_a11_integrable_of_admissibleConjecture
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (m m₂ : ℕ) (hm : 0 < m) (hm₂ : m₂ ≤ m)
    {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂) (t : ℂ) (sign : Bool) :
    a11Denom sign τ z₁ z₂ *
        a11Char sign (a11IrredGrading (integrableWeight m m₂) 0) (coord τ z₁ z₂ t) =
      if sign then
        (-1 : ℂ) ^ (m₂ + 1) * appellA11Phi m (m₂ + 1) τ (z₁ + 1 / 2) (z₂ + 1 / 2) t
      else
        appellA11Phi m (m₂ + 1) τ z₁ z₂ t := by
  have hmain := hKW .I m m₂ 0 0 Nat.one_pos hm (Nat.coprime_one_left m) hm₂
    (by simp [AdmissibleType.paramRange_def]) hcone t sign
  rw [Nat.cast_one, Int.cast_zero, principalAdmissibleWeight_one_zero] at hmain
  simpa [AdmissibleType.admissibleW1, AdmissibleType.admissibleW2, AdmissibleType.admissibleT]
    using hmain

example :
    (0 < (2 : ℕ) ∧ (1 : ℕ) ≤ 2 ∧ InWeylKacCone (4 * I) I (-2 * I)) ∧
      (0 < (3 : ℕ) ∧ 0 < (1 : ℕ) ∧ Nat.Coprime 3 1 ∧ (1 : ℕ) ≤ 1 ∧
        AdmissibleType.I.paramRange 3 1 0 ∧ InWeylKacCone (4 * I) I (-2 * I)) := by
  have hcone : InWeylKacCone (4 * I) I (-2 * I) := by
    rw [inWeylKacCone_iff]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  refine ⟨⟨by omega, by omega, hcone⟩, ⟨by omega, by omega, by decide, le_rfl, ?_, hcone⟩⟩
  simp [AdmissibleType.paramRange_def]

private lemma summable_finsupp_prod_pow {ι : Type*} {ρ : ι → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) (hsum : Summable ρ) :
    Summable fun f : ι →₀ ℕ ↦ f.prod fun i m ↦ ρ i ^ m := by
  classical
  have hfin : Set.Finite {i : ι | (1 / 2 : ℝ) ≤ ρ i} := by
    have hev : ∀ᶠ i in Filter.cofinite, ρ i < (1 / 2 : ℝ) := by
      have h0 : Tendsto ρ Filter.cofinite (𝓝 0) := hsum.tendsto_cofinite_zero
      exact h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun i hi hlt ↦ not_lt.mpr hi hlt
  let F : Finset ι := hfin.toFinset
  have hmax : ∃ r : ℝ, r < 1 ∧ ∀ i : ι, ρ i ≤ r := by
    by_cases hne : F.Nonempty
    · refine ⟨max (1 / 2) (F.sup' hne ρ),
        max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun i _ ↦ hρ1 i), fun i ↦ ?_⟩
      by_cases hi : i ∈ F
      · exact le_trans (Finset.le_sup' ρ hi) (le_max_right _ _)
      · have hlt : ρ i < 1 / 2 := by
          have : i ∉ {i : ι | (1 / 2 : ℝ) ≤ ρ i} := by simpa [F] using hi
          exact not_le.mp this
        exact le_trans hlt.le (le_max_left _ _)
    · refine ⟨1 / 2, by norm_num, fun i ↦ ?_⟩
      have hi : i ∉ F := by simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      have : i ∉ {i : ι | (1 / 2 : ℝ) ≤ ρ i} := by simpa [F] using hi
      exact (not_le.mp this).le
  obtain ⟨r, hr1, hr_le⟩ := hmax
  let c : ℝ := (1 - r)⁻¹
  have hc0 : 0 < c := inv_pos.mpr (sub_pos.mpr hr1)
  have hinv_le : ∀ i : ι, (1 - ρ i)⁻¹ ≤ Real.exp (c * ρ i) := fun i ↦ by
    have h1 : 0 < 1 - ρ i := sub_pos.mpr (hρ1 i)
    have h2 : 1 - r ≤ 1 - ρ i := sub_le_sub_left (hr_le i) 1
    have h3 : (1 - ρ i)⁻¹ = 1 + ρ i / (1 - ρ i) := by field_simp [h1.ne']; ring
    have h4 : ρ i / (1 - ρ i) ≤ c * ρ i := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.mpr hr1) h2) (hρ0 i)
    calc (1 - ρ i)⁻¹ = 1 + ρ i / (1 - ρ i) := h3
      _ ≤ 1 + c * ρ i := by linarith
      _ ≤ Real.exp (c * ρ i) := by linarith [Real.add_one_le_exp (c * ρ i)]
  refine summable_of_sum_le (c := Real.exp (c * ∑' i, ρ i))
    (fun f ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hρ0 i) _) fun T ↦ ?_
  let I₀ : Finset ι := T.biUnion Finsupp.support
  let M : ℕ := T.sup fun f ↦ I₀.sup f
  let restr : (ι →₀ ℕ) → (I₀ → ℕ) := fun f i ↦ f i.val
  have hinj : Set.InjOn restr (T : Set (ι →₀ ℕ)) := fun f hf g hg hfg ↦ by
    ext i
    by_cases hi : i ∈ I₀
    · exact congrFun hfg ⟨i, hi⟩
    · have hf0 : f i = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hi (Finset.mem_biUnion.mpr ⟨f, hf, h⟩)
      have hg0 : g i = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hi (Finset.mem_biUnion.mpr ⟨g, hg, h⟩)
      rw [hf0, hg0]
  have hmem_pi : ∀ f ∈ T, restr f ∈ Fintype.piFinset fun _ : I₀ ↦ Finset.range (M + 1) :=
    fun f hf ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr <| Nat.lt_succ_of_le <| by
      have h1 : f i.val ≤ I₀.sup f := Finset.le_sup (f := f) i.property
      have h2 : I₀.sup f ≤ M := Finset.le_sup (f := fun g : ι →₀ ℕ ↦ I₀.sup g) hf
      exact h1.trans h2
  have hprod_eq : ∀ f ∈ T, f.prod (fun i m ↦ ρ i ^ m) = ∏ i : I₀, ρ i.val ^ restr f i :=
    fun f hf ↦ by
      rw [Finsupp.prod_of_support_subset f
        (fun i hi ↦ Finset.mem_biUnion.mpr ⟨f, hf, hi⟩) (fun i m ↦ ρ i ^ m) (fun _ _ ↦ pow_zero _),
        ← Finset.prod_coe_sort I₀]
  have hsum_img : ∑ f ∈ T, f.prod (fun i m ↦ ρ i ^ m) =
      ∑ g ∈ T.image restr, ∏ i : I₀, ρ i.val ^ g i := by
    rw [Finset.sum_image (fun f hf g hg h ↦ hinj hf hg h)]
    exact Finset.sum_congr rfl hprod_eq
  have hpi : ∏ i : I₀, ∑ m ∈ Finset.range (M + 1), ρ i.val ^ m =
      ∑ g ∈ Fintype.piFinset (fun _ : I₀ ↦ Finset.range (M + 1)), ∏ i : I₀, ρ i.val ^ g i :=
    Finset.prod_univ_sum (t := fun _ : I₀ ↦ Finset.range (M + 1)) (f := fun i m ↦ ρ i.val ^ m)
  calc ∑ f ∈ T, f.prod (fun i m ↦ ρ i ^ m)
      = ∑ g ∈ T.image restr, ∏ i : I₀, ρ i.val ^ g i := hsum_img
    _ ≤ ∑ g ∈ Fintype.piFinset (fun _ : I₀ ↦ Finset.range (M + 1)), ∏ i : I₀, ρ i.val ^ g i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmem_pi)
          (fun g _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hρ0 i.val) _)
    _ = ∏ i : I₀, ∑ m ∈ Finset.range (M + 1), ρ i.val ^ m := hpi.symm
    _ ≤ ∏ i : I₀, (1 - ρ i.val)⁻¹ := by
        gcongr with i _
        · exact fun i _ ↦ Finset.sum_nonneg fun m _ ↦ pow_nonneg (hρ0 i.val) m
        · have h1 : 0 < 1 - ρ i.val := sub_pos.mpr (hρ1 i.val)
          rw [geom_sum_eq (ne_of_lt
              (hρ1 i.val)), ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
          calc (1 - ρ i.val ^ (M + 1)) * (1 - ρ i.val)⁻¹
              ≤ 1 * (1 - ρ i.val)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (sub_le_self 1 (pow_nonneg (hρ0 i.val) _)) (inv_nonneg.mpr h1.le)
            _ = (1 - ρ i.val)⁻¹ := one_mul _
    _ ≤ ∏ i : I₀, Real.exp (c * ρ i.val) := by
        gcongr with i _
        · exact fun i _ ↦ inv_nonneg.mpr (sub_pos.mpr (hρ1 i.val)).le
        · exact hinv_le i.val
    _ = Real.exp (∑ i : I₀, c * ρ i.val) := (Real.exp_sum _ _).symm
    _ = Real.exp (c * ∑ i ∈ I₀, ρ i) := by
        rw [Finset.sum_coe_sort I₀ (fun i ↦ c * ρ i), ← Finset.mul_sum]
    _ ≤ Real.exp (c * ∑' i, ρ i) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum I₀ fun i _ ↦ hρ0 i) hc0.le)

private lemma summable_uNeg_rho {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable fun s : UNegIdx ↦
      Real.exp (-(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b)) := by
  classical
  let ρ : UNegIdx → ℝ := fun s ↦
    Real.exp (-(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b))
  have hρ_nn : ∀ s, 0 ≤ ρ s := fun _ ↦ (Real.exp_pos _).le
  have hcol : ∀ i : Fin 14, Summable fun k : ℕ ↦ ρ (.degGe2 k i) := fun i ↦ by
    have hgeom : Summable fun k : ℕ ↦ (Real.exp (-(2 * a + b))) ^ k :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun _ ↦ hρ_nn _) (fun k ↦ ?_) hgeom
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hc1 : (2 * (k + 1) : ℝ) ≤ (uNegCoeffs (.degGe2 k i)).2.1 := by
      exact_mod_cast uNegCoeffs_degGe2_c1 k i
    have hc2 : ((k + 1 : ℕ) : ℝ) ≤ (uNegCoeffs (.degGe2 k i)).2.2 := by
      exact_mod_cast uNegCoeffs_degGe2_c2 k i
    push_cast at hc2
    nlinarith
  let C : ℝ := (∑ i : Fin 6, ρ (.deg0 i)) + (∑ i : Fin 13, ρ (.deg1 i)) +
    ∑ i : Fin 14, ∑' k : ℕ, ρ (.degGe2 k i)
  refine summable_of_sum_le (c := C) hρ_nn fun T ↦ ?_
  let K : ℕ := T.sup fun s ↦ match s with | .degGe2 k _ => k | _ => 0
  let B0 : Finset UNegIdx := Finset.univ.image UNegIdx.deg0
  let B1 : Finset UNegIdx := Finset.univ.image UNegIdx.deg1
  let B2 : Finset UNegIdx :=
    (Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 14))).image fun p ↦ UNegIdx.degGe2 p.1 p.2
  have hTB : T ⊆ B0 ∪ B1 ∪ B2 := fun s hs ↦ by
    cases s with
    | deg0 i =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | deg1 i =>
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | degGe2 k i =>
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, i), ?_, rfl⟩)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), Finset.mem_univ _⟩
      exact Finset.le_sup (f := fun s : UNegIdx ↦ match s with | .degGe2 k _ => k | _ => 0) hs
  have hd01 : Disjoint B0 B1 := Finset.disjoint_left.mpr fun s h0 h1 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1
    cases h
  have hd012 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_left.mpr fun s h01 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h0; cases h
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; cases h
  have hsum0 : ∑ s ∈ B0, ρ s = ∑ i : Fin 6, ρ (.deg0 i) :=
    Finset.sum_image fun _ _ _ _ h ↦ UNegIdx.deg0.inj h
  have hsum1 : ∑ s ∈ B1, ρ s = ∑ i : Fin 13, ρ (.deg1 i) :=
    Finset.sum_image fun _ _ _ _ h ↦ UNegIdx.deg1.inj h
  have hsum2 : ∑ s ∈ B2, ρ s ≤ ∑ i : Fin 14, ∑' k : ℕ, ρ (.degGe2 k i) := by
    rw [Finset.sum_image (fun p _ q _ h ↦ by cases p; cases q; cases h; rfl)]
    rw [Finset.sum_product_right]
    exact Finset.sum_le_sum fun i _ ↦ (hcol i).sum_le_tsum _ fun _ _ ↦ hρ_nn _
  calc ∑ s ∈ T, ρ s ≤ ∑ s ∈ B0 ∪ B1 ∪ B2, ρ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hTB fun _ _ _ ↦ hρ_nn _
    _ = (∑ s ∈ B0, ρ s) + (∑ s ∈ B1, ρ s) + ∑ s ∈ B2, ρ s := by
        rw [Finset.sum_union hd012, Finset.sum_union hd01]
    _ ≤ C := by rw [hsum0, hsum1]; dsimp only [C]; linarith

/-- Every irreducible highest-weight $\widehat{A}(1,1)$-module `A11Irred lam p₀` has
finite-dimensional weight spaces (unconditionally under standard Lean axioms). -/
theorem a11Irred_hasFiniteWeightSpaces (lam : Cartan) (p₀ : ZMod 2) :
    HasFiniteWeightSpaces a11Triangular (a11IrredGrading lam p₀) :=
  hasFiniteWeightSpaces_a11Irred lam p₀

/-- On the open Weyl--Kac convergence chamber `InWeylKacCone τ z₁ z₂`, the `(±)` character weight
series of every irreducible highest-weight $\widehat{A}(1,1)$-module `A11Irred lam p₀` at
`coord τ z₁ z₂ t` is unconditionally summable under standard Lean axioms. -/
theorem summable_a11Char_of_inWeylKacCone (lam : Cartan) (p₀ : ZMod 2)
    {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂) (t : ℂ) (sign : Bool) :
    Summable (fun mu : ↥a11Triangular.H →ₗ[ℂ] ℂ ↦
      ((weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) +
        (if sign then (1 : ℂ) else -1) *
          (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)) *
        a11WeightVal (coord τ z₁ z₂ t) mu) := by
  classical
  obtain ⟨hz1, hz12, htau⟩ := (inWeylKacCone_iff τ z₁ z₂).mp hcone
  let a₀ : ℝ := 2 * π * (τ.im - z₁.im + z₂.im)
  let a₁ : ℝ := 2 * π * z₁.im
  let a₂ : ℝ := -2 * π * (z₁.im + z₂.im)
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; nlinarith [Real.pi_pos]
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; nlinarith [Real.pi_pos]
  have ha₂ : 0 < a₂ := by dsimp only [a₂]; nlinarith [Real.pi_pos]
  have hα0 : (-bilinearForm alpha0 (coord τ z₁ z₂ t)).re = -a₀ := by
    have heq : -bilinearForm alpha0 (coord τ z₁ z₂ t) =
        ((2 * π : ℝ) : ℂ) * (I * (τ - z₁ + z₂)) := by
      simp [alpha0_theta, alpha0_delta, alpha0_lam0, alpha0_alpha2]
      ring
    rw [heq, Complex.re_ofReal_mul]
    simp [a₀]; ring
  have hα1 : (-bilinearForm alpha1 (coord τ z₁ z₂ t)).re = -a₁ := by
    rw [bilinearForm_alpha1_coord]
    have heq : -(-2 * (π : ℂ) * I * z₁) = ((2 * π : ℝ) : ℂ) * (I * z₁) := by
      push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
    simp [a₁]
  have hα2 : (-bilinearForm alpha2 (coord τ z₁ z₂ t)).re = -a₂ := by
    rw [bilinearForm_alpha2_coord]
    have heq : -(2 * (π : ℂ) * I * (z₁ + z₂)) = ((-2 * π : ℝ) : ℂ) * (I * (z₁ + z₂)) := by
      push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
    simp [a₂]; ring
  let ρ : UNegIdx → ℝ := fun s ↦
    Real.exp (-(((uNegCoeffs s).2.1 : ℝ) * a₁ + ((uNegCoeffs s).2.2 : ℝ) * a₂))
  have hρ0 : ∀ s : UNegIdx, 0 ≤ ρ s := fun _ ↦ (Real.exp_pos _).le
  have hρ1 : ∀ s : UNegIdx, ρ s < 1 := fun s ↦ by
    refine Real.exp_lt_one_iff.mpr ?_
    have hpos : (1 : ℝ) ≤ (uNegCoeffs s).2.1 + (uNegCoeffs s).2.2 := by
      exact_mod_cast uNegCoeffs_pos s
    have _hc1 : (0 : ℝ) ≤ (uNegCoeffs s).2.1 := Nat.cast_nonneg _
    have _hc2 : (0 : ℝ) ≤ (uNegCoeffs s).2.2 := Nat.cast_nonneg _
    have hmin_pos : 0 < min a₁ a₂ := lt_min ha₁ ha₂
    have hmin_le : min a₁ a₂ ≤ ((uNegCoeffs s).2.1 : ℝ) * a₁ + ((uNegCoeffs s).2.2 : ℝ) * a₂ := by
      nlinarith [min_le_left a₁ a₂, min_le_right a₁ a₂]
    linarith
  have hρ_summ : Summable ρ := summable_uNeg_rho ha₁ ha₂
  have hprod_summ : Summable fun f : UNegIdx →₀ ℕ ↦ f.prod fun s m ↦ ρ s ^ m :=
    summable_finsupp_prod_pow hρ0 hρ1 hρ_summ
  let q : ℝ := Real.exp (-a₀)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq_summ : Summable fun j : ℕ ↦ q ^ j :=
    summable_geometric_of_lt_one hq0 (Real.exp_lt_one_iff.mpr (by linarith))
  let C_lam : ℝ := Real.exp (bilinearForm lam (coord τ z₁ z₂ t)).re
  have hC_nn : 0 ≤ C_lam := (Real.exp_pos _).le
  let F_tot : (UNegIdx →₀ ℕ) × ℕ → ℝ := fun p ↦ C_lam * (p.1.prod fun s m ↦ ρ s ^ m) * q ^ p.2
  have hF_nn : ∀ p, 0 ≤ F_tot p := fun p ↦
    mul_nonneg (mul_nonneg hC_nn (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hρ0 s) _))
      (pow_nonneg hq0 p.2)
  have hF_summ : Summable F_tot := by
    have hrow : Summable fun f : UNegIdx →₀ ℕ ↦ C_lam * f.prod fun s m ↦ ρ s ^ m :=
      hprod_summ.mul_left C_lam
    refine summable_of_sum_le
      (c := (∑' f : UNegIdx →₀ ℕ, C_lam * f.prod fun s m ↦ ρ s ^ m) * ∑' j : ℕ, q ^ j)
      hF_nn fun T ↦ ?_
    have hsub : T ⊆ (T.image Prod.fst) ×ˢ (T.image Prod.snd) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp,
        Finset.mem_image_of_mem Prod.snd hp⟩
    calc ∑ p ∈ T, F_tot p
        ≤ ∑ p ∈ (T.image Prod.fst) ×ˢ (T.image Prod.snd), F_tot p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hF_nn _
      _ = (∑ f ∈ T.image Prod.fst, C_lam * f.prod fun s m ↦ ρ s ^ m) *
            ∑ j ∈ T.image Prod.snd, q ^ j := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ (∑' f : UNegIdx →₀ ℕ, C_lam * f.prod fun s m ↦ ρ s ^ m) * ∑' j : ℕ, q ^ j :=
          mul_le_mul
            (hrow.sum_le_tsum _ fun f _ ↦
              mul_nonneg hC_nn (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hρ0 s) _))
            (hq_summ.sum_le_tsum _ fun j _ ↦ pow_nonneg hq0 j)
            (Finset.sum_nonneg fun j _ ↦ pow_nonneg hq0 j)
            (tsum_nonneg fun f ↦
              mul_nonneg hC_nn (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hρ0 s) _))
  let G : (↥a11Triangular.H →ₗ[ℂ] ℂ) → ℝ := fun mu ↦ ∑ p ∈ a11FullFiber lam mu, F_tot p
  have hG_summ : Summable G := by
    refine summable_of_sum_le (c := ∑' p, F_tot p)
      (fun mu ↦ Finset.sum_nonneg fun p _ ↦ hF_nn p) fun K ↦ ?_
    have hdisj : Set.PairwiseDisjoint (K : Set (↥a11Triangular.H →ₗ[ℂ] ℂ))
        (a11FullFiber lam) := fun mu₁ _ mu₂ _ hne ↦
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne <| by
        rw [← (mem_a11FullFiber_iff.mp hp1), mem_a11FullFiber_iff.mp hp2]
    rw [← Finset.sum_biUnion hdisj]
    exact hF_summ.sum_le_tsum _ fun p _ ↦ hF_nn p
  have hre_nat_mul : ∀ (k : ℕ) (w : ℂ), ((k : ℂ) * w).re = (k : ℝ) * w.re := fun k w ↦ by
    rw [show (k : ℂ) * w = ((k : ℝ) : ℂ) * w by push_cast; rfl, Complex.re_ofReal_mul]
  have hwt_le : ∀ p : (UNegIdx →₀ ℕ) × ℕ,
      ‖a11WeightVal (coord τ z₁ z₂ t) (a11Weight (uNegWeight lam p.1 p.2))‖ ≤ F_tot p := by
    intro p
    rw [a11WeightVal_a11Weight, Complex.norm_exp]
    have hexp_re : (bilinearForm (uNegWeight lam p.1 p.2) (coord τ z₁ z₂ t)).re =
        (bilinearForm lam (coord τ z₁ z₂ t)).re +
          (p.2 : ℝ) * (-bilinearForm alpha0 (coord τ z₁ z₂ t)).re +
          p.1.sum fun s m ↦ (m : ℝ) * (-bilinearForm (uNegRoot s) (coord τ z₁ z₂ t)).re := by
      rw [uNegWeight_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul,
        show (bilinearForm (p.1.sum fun s m ↦ (m : ℂ) • uNegRoot s)) (coord τ z₁ z₂ t) =
          p.1.sum fun s m ↦ (m : ℂ) * bilinearForm (uNegRoot s) (coord τ z₁ z₂ t) by
            simp [Finsupp.sum, map_sum]]
      rw [Complex.sub_re, Complex.sub_re, hre_nat_mul, Complex.neg_re]
      have hsum_re : (p.1.sum fun s m ↦
          (m : ℂ) * bilinearForm (uNegRoot s) (coord τ z₁ z₂ t)).re =
          p.1.sum fun s m ↦ (m : ℝ) * (bilinearForm (uNegRoot s) (coord τ z₁ z₂ t)).re := by
        simp only [Finsupp.sum, Complex.re_sum, hre_nat_mul]
      rw [hsum_re]
      have hneg_sum : -(p.1.sum fun s m ↦
          (m : ℝ) * (bilinearForm (uNegRoot s) (coord τ z₁ z₂ t)).re) =
          p.1.sum fun s m ↦ (m : ℝ) * (-bilinearForm (uNegRoot s) (coord τ z₁ z₂ t)).re := by
        simp only [Finsupp.sum, ← Finset.sum_neg_distrib, Complex.neg_re, mul_neg]
      linarith
    have hroot_le : ∀ s : UNegIdx,
        (-bilinearForm (uNegRoot s) (coord τ z₁ z₂ t)).re ≤
          -(((uNegCoeffs s).2.1 : ℝ) * a₁ + ((uNegCoeffs s).2.2 : ℝ) * a₂) := fun s ↦ by
      rw [uNegRoot_def, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_nsmul, map_nsmul, map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Complex.neg_re, Complex.add_re, hre_nat_mul]
      have h0 : (bilinearForm alpha0 (coord τ z₁ z₂ t)).re = a₀ := by
        have := hα0; rw [Complex.neg_re] at this; linarith
      have h1 : (bilinearForm alpha1 (coord τ z₁ z₂ t)).re = a₁ := by
        have := hα1; rw [Complex.neg_re] at this; linarith
      have h2 : (bilinearForm alpha2 (coord τ z₁ z₂ t)).re = a₂ := by
        have := hα2; rw [Complex.neg_re] at this; linarith
      rw [h0, h1, h2]
      have _hc0 : (0 : ℝ) ≤ (uNegCoeffs s).1 := Nat.cast_nonneg _
      nlinarith
    have hsum_le : (p.1.sum fun s m ↦
        (m : ℝ) * (-bilinearForm (uNegRoot s) (coord τ z₁ z₂ t)).re) ≤
        p.1.sum fun s m ↦
          (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a₁ + ((uNegCoeffs s).2.2 : ℝ) * a₂)) :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hroot_le s) (Nat.cast_nonneg _)
    have htot_le : (bilinearForm (uNegWeight lam p.1 p.2) (coord τ z₁ z₂ t)).re ≤
        (bilinearForm lam (coord τ z₁ z₂ t)).re + ((p.2 : ℝ) * (-a₀)) +
          p.1.sum fun s m ↦
            (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a₁ + ((uNegCoeffs s).2.2 : ℝ) * a₂)) := by
      rw [hexp_re, hα0]; linarith
    calc Real.exp (bilinearForm (uNegWeight lam p.1 p.2) (coord τ z₁ z₂ t)).re
        ≤ Real.exp ((bilinearForm lam (coord τ z₁ z₂ t)).re + ((p.2 : ℝ) * (-a₀)) +
            p.1.sum fun s m ↦
              (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a₁ + ((uNegCoeffs s).2.2 : ℝ) * a₂))) :=
          Real.exp_le_exp.mpr htot_le
      _ = C_lam * q ^ p.2 *
            Real.exp (p.1.sum fun s m ↦
              (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a₁ + ((uNegCoeffs s).2.2 : ℝ) * a₂))) := by
          rw [Real.exp_add, Real.exp_add]; simp only [C_lam, q, ← Real.exp_natCast_mul]
      _ = F_tot p := by
          dsimp only [F_tot, ρ, Finsupp.sum, Finsupp.prod]
          rw [Real.exp_sum, mul_right_comm]
          congr 2
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [Real.exp_natCast_mul]
  refine Summable.of_norm_bounded hG_summ fun mu ↦ ?_
  have hcard : ((weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) +
      (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ)) ≤
      ((a11FullFiber lam mu).card : ℝ) := by
    exact_mod_cast weightEvenDim_add_weightOddDim_le_card_a11FullFiber lam p₀ mu
  have hcoeff_le :
      ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) +
        (if sign then (1 : ℂ) else -1) *
          (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ ≤
      ((a11FullFiber lam mu).card : ℝ) := by
    have hs : ‖(if sign then (1 : ℂ) else -1)‖ = 1 := by cases sign <;> simp
    calc ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) +
            (if sign then (1 : ℂ) else -1) *
              (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖
        ≤ ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ +
            ‖(if sign then (1 : ℂ) else -1) *
              (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ := norm_add_le _ _
      _ = (weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) +
            (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) := by
          rw [norm_mul, hs, one_mul]; simp
      _ ≤ ((a11FullFiber lam mu).card : ℝ) := hcard
  rw [norm_mul]
  calc ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) +
          (if sign then (1 : ℂ) else -1) *
            (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ *
        ‖a11WeightVal (coord τ z₁ z₂ t) mu‖
      ≤ ((a11FullFiber lam mu).card : ℝ) * ‖a11WeightVal (coord τ z₁ z₂ t) mu‖ :=
        mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
    _ = ∑ _p ∈ a11FullFiber lam mu, ‖a11WeightVal (coord τ z₁ z₂ t) mu‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ a11FullFiber lam mu, F_tot p := Finset.sum_le_sum fun p hp ↦ by
        rw [← mem_a11FullFiber_iff.mp hp]
        exact hwt_le p

private lemma qhrRegCoord_root_re_bounds (σ : SmallN4Sector) {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    ∃ (δ a b : ℝ), 0 < δ ∧ 0 < a ∧ 0 < b ∧
      ∀ r ∈ Set.Icc (0 : ℝ) δ,
        (-bilinearForm alpha0 (qhrRegCoord σ τ z r)).re ≤ 0 ∧
        (-bilinearForm alpha1 (qhrRegCoord σ τ z r)).re ≤ -a ∧
        (-bilinearForm alpha2 (qhrRegCoord σ τ z r)).re ≤ -b := by
  obtain ⟨h1, h2⟩ := (inSmallN4Strip_iff τ z).mp hz
  let δ : ℝ := min (-z.im) (z.im + τ.im / 2) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact half_pos (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ -z.im / 2 := by
    dsimp only [δ]; linarith [min_le_left (-z.im) (z.im + τ.im / 2)]
  have hδ2 : δ ≤ (z.im + τ.im / 2) / 2 := by
    dsimp only [δ]; linarith [min_le_right (-z.im) (z.im + τ.im / 2)]
  have hα0 : ∀ r : ℝ, (-bilinearForm alpha0 (qhrRegCoord σ τ z r)).re = -2 * π * r := fun r ↦ by
    have heq : -bilinearForm alpha0 (qhrRegCoord σ τ z r) = ((-2 * π * r : ℝ) : ℂ) := by
      rw [qhrRegCoord_def]
      cases σ <;> simp [qhrRegZ1, qhrRegZ2, qhrRegT] <;> ring_nf <;>
        simp [Complex.I_sq]
    rw [heq, Complex.ofReal_re]
  have hα1 : ∀ r : ℝ, (-bilinearForm alpha1 (qhrRegCoord σ τ z r)).re =
      -2 * π * (qhrRegZ1 σ τ z r).im := fun r ↦ by
    rw [qhrRegCoord_def, bilinearForm_alpha1_coord]
    have heq : -(-2 * (π : ℂ) * I * qhrRegZ1 σ τ z r) =
        ((2 * π : ℝ) : ℂ) * (I * qhrRegZ1 σ τ z r) := by
      push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
    simp
  have hα2 : ∀ r : ℝ, (-bilinearForm alpha2 (qhrRegCoord σ τ z r)).re =
      2 * π * ((qhrRegZ1 σ τ z r).im + (qhrRegZ2 σ τ z).im) := fun r ↦ by
    rw [qhrRegCoord_def, bilinearForm_alpha2_coord]
    have heq : -(2 * (π : ℂ) * I * (qhrRegZ1 σ τ z r + qhrRegZ2 σ τ z)) =
        ((-2 * π : ℝ) : ℂ) * (I * (qhrRegZ1 σ τ z r + qhrRegZ2 σ τ z)) := by
      push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
    simp; ring
  cases σ
  · refine ⟨δ, π * (z.im + τ.im / 2), -4 * π * z.im, hδ, by nlinarith [Real.pi_pos],
      by nlinarith [Real.pi_pos], fun r ⟨hr0, hrδ⟩ ↦ ?_⟩
    rw [hα0, hα1, hα2]
    simp only [qhrRegZ1, qhrRegZ2, Complex.add_im, Complex.sub_im, Complex.div_ofNat_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  · refine ⟨δ, -π * z.im, 2 * π * (2 * z.im + τ.im), hδ, by nlinarith [Real.pi_pos],
      by nlinarith [Real.pi_pos], fun r ⟨hr0, hrδ⟩ ↦ ?_⟩
    rw [hα0, hα1, hα2]
    simp only [qhrRegZ1, qhrRegZ2, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private def qhrRegDir (σ : SmallN4Sector) : Cartan :=
  match σ with
  | .NS => coord 0 (-I) 0 0
  | .R => coord 0 (-I) 0 (-I / 2)

private lemma qhrRegCoord_eq_add_smul (σ : SmallN4Sector) (τ z : ℂ) (r : ℝ) :
    qhrRegCoord σ τ z r = qhrRegCoord σ τ z 0 + (r : ℂ) • qhrRegDir σ := by
  cases σ <;> ext <;>
    simp only [qhrRegCoord_def, qhrRegZ1, qhrRegZ2, qhrRegT, qhrRegDir,
      Cartan.add_lam0, Cartan.add_theta, Cartan.add_alpha2, Cartan.add_delta,
      Cartan.smul_lam0, Cartan.smul_theta, Cartan.smul_alpha2, Cartan.smul_delta,
      coord_lam0, coord_theta, coord_alpha2, coord_delta, Complex.ofReal_zero] <;> ring

private lemma exists_a11Weight_eq (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    ∃ nu : Cartan, a11Weight nu = mu := by
  let nu : Cartan :=
    ⟨mu (affCartanEquiv delta), mu (affCartanEquiv theta) / 2,
      -mu (affCartanEquiv alpha2) / 2, mu (affCartanEquiv Lambda0)⟩
  refine ⟨nu, LinearMap.ext fun h ↦ ?_⟩
  obtain ⟨u, rfl⟩ := affCartanEquiv.surjective h
  have hu : u = u.lam0 • Lambda0 + u.theta • theta + u.alpha2 • alpha2 + u.delta • delta := by
    ext <;> simp
  rw [a11Weight_apply_affCartanEquiv, bilinearForm_apply]
  conv_rhs => rw [hu]
  simp only [map_add, map_smul, smul_eq_mul, nu]
  ring

private lemma continuous_a11WeightVal_qhrRegCoord (σ : SmallN4Sector) (τ z : ℂ)
    (mu : ↥a11Triangular.H →ₗ[ℂ] ℂ) :
    Continuous fun r : ℝ ↦ a11WeightVal (qhrRegCoord σ τ z r) mu := by
  obtain ⟨nu, rfl⟩ := exists_a11Weight_eq mu
  have heq : (fun r : ℝ ↦ a11WeightVal (qhrRegCoord σ τ z r) (a11Weight nu)) =
      fun r : ℝ ↦ cexp (bilinearForm nu (qhrRegCoord σ τ z 0) +
        (r : ℂ) * bilinearForm nu (qhrRegDir σ)) := funext fun r ↦ by
    rw [a11WeightVal_a11Weight, qhrRegCoord_eq_add_smul, map_add, map_smul, smul_eq_mul]
  rw [heq]
  fun_prop

/-- **Regularity at the $\alpha_0$-Wall for $\alpha_0$-Integrable $\widehat{A}(1,1)$-Modules.**
Whenever `lam: Cartan` is integrable with respect to the even real simple root
$\alpha_0 = \delta - \theta$ (`IsIntegrableAt lam alpha0`), the root $\mathfrak{sl}_2$-subalgebra
$\mathfrak{g}_{(\alpha_0)}$ acts locally finitely on `A11Irred lam p₀`, so for every
`(τ, z) ∈ InSmallN4Strip`, the character `a11Char sign (a11IrredGrading lam p₀)` along the
regularized QHR ray `qhrRegCoord σ τ z r` (`e^{-α₀} = e^{-2π r} → 1`, while
`|e^{-α₁}|, |e^{-α₂}|, |e^{-α₃}| < 1`) approaches a finite complex limit as $r \to 0^+$.

Proved unconditionally under standard Lean axioms from the $\mathfrak{sl}_2(\alpha_0)$ singular
vector annihilation, parabolic nilradical PBW weight-space fiber bound (`AffineA11Alpha0`), and
dominated convergence for `tsum`.

Citations: V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge Univ. Press, 1990,
Lemma 10.1 & Prop. 10.6; V. G. Kac, M. Wakimoto, *Commun. Math. Phys.* 215 (2001), 631--682, §2. -/
theorem kac_wakimoto_a11_alpha0_integrable_wall_limit
    (lam : Cartan) (hα0 : IsIntegrableAt lam alpha0) (p₀ : ZMod 2)
    (σ : SmallN4Sector) (sign : Bool) {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    ∃ L : ℂ, Tendsto
      (fun r : ℝ ↦ a11Char sign (a11IrredGrading lam p₀) (qhrRegCoord σ τ z r))
      (𝓝[>] 0) (𝓝 L) := by
  classical
  have hn_ex : ∃ n : ℕ, (n : ℂ) = bilinearForm lam alpha0 := by
    obtain ⟨_, n, hn⟩ := isIntegrableAt_iff.mp hα0
    refine ⟨n, ?_⟩
    have hden : bilinearForm alpha0 alpha0 = 2 := by simp
    rw [hden] at hn
    linear_combination hn
  obtain ⟨n, hn⟩ := hn_ex
  obtain ⟨δ, a, b, hδ, ha, hb, hroots⟩ := qhrRegCoord_root_re_bounds σ hz
  let ρ : UNegIdx → ℝ := fun s ↦
    Real.exp (-(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b))
  have hρ0 : ∀ s : UNegIdx, 0 ≤ ρ s := fun _ ↦ (Real.exp_pos _).le
  have hρ1 : ∀ s : UNegIdx, ρ s < 1 := fun s ↦ by
    refine Real.exp_lt_one_iff.mpr ?_
    have hpos : (1 : ℝ) ≤ (uNegCoeffs s).2.1 + (uNegCoeffs s).2.2 := by
      exact_mod_cast uNegCoeffs_pos s
    have _hc1 : (0 : ℝ) ≤ (uNegCoeffs s).2.1 := Nat.cast_nonneg _
    have _hc2 : (0 : ℝ) ≤ (uNegCoeffs s).2.2 := Nat.cast_nonneg _
    have hmin_pos : 0 < min a b := lt_min ha hb
    have hmin_le : min a b ≤ ((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b := by
      nlinarith [min_le_left a b, min_le_right a b]
    linarith
  have hρ_summ : Summable ρ := summable_uNeg_rho ha hb
  have hprod_summ : Summable fun f : UNegIdx →₀ ℕ ↦ f.prod fun s m ↦ ρ s ^ m :=
    summable_finsupp_prod_pow hρ0 hρ1 hρ_summ
  let A₀ : ℝ := (bilinearForm lam (qhrRegCoord σ τ z 0)).re
  let B₀ : ℝ := (bilinearForm lam (qhrRegDir σ)).re
  let C_lam : ℝ := Real.exp (A₀ + δ * |B₀|)
  have hC_nn : 0 ≤ C_lam := (Real.exp_pos _).le
  have hlam_re : ∀ r ∈ Set.Icc (0 : ℝ) δ,
      (bilinearForm lam (qhrRegCoord σ τ z r)).re ≤ A₀ + δ * |B₀| := fun r ⟨hr0, hrδ⟩ ↦ by
    rw [qhrRegCoord_eq_add_smul, map_add, map_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    have h1 : r * B₀ ≤ r * |B₀| := mul_le_mul_of_nonneg_left (le_abs_self B₀) hr0
    have h2 : r * |B₀| ≤ δ * |B₀| := mul_le_mul_of_nonneg_right hrδ (abs_nonneg B₀)
    dsimp only [A₀, B₀]; linarith
  let F_tot : (UNegIdx →₀ ℕ) × Fin (n + 1) → ℝ := fun p ↦ C_lam * p.1.prod fun s m ↦ ρ s ^ m
  have hF_nn : ∀ p, 0 ≤ F_tot p := fun p ↦
    mul_nonneg hC_nn (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hρ0 s) _)
  have hF_summ : Summable F_tot := by
    have hrow : Summable fun f : UNegIdx →₀ ℕ ↦ C_lam * f.prod fun s m ↦ ρ s ^ m :=
      hprod_summ.mul_left C_lam
    refine summable_of_sum_le
      (c := ((n + 1 : ℕ) : ℝ) * ∑' f : UNegIdx →₀ ℕ, C_lam * f.prod fun s m ↦ ρ s ^ m)
      hF_nn fun T ↦ ?_
    have hsub : T ⊆ (T.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin (n + 1))) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
    calc ∑ p ∈ T, F_tot p
        ≤ ∑ p ∈ (T.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin (n + 1))), F_tot p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hF_nn _
      _ = ∑ _j : Fin (n + 1), ∑ f ∈ T.image Prod.fst, C_lam * f.prod fun s m ↦ ρ s ^ m := by
          rw [Finset.sum_product_right]
      _ ≤ ∑ _j : Fin (n + 1), ∑' f : UNegIdx →₀ ℕ, C_lam * f.prod fun s m ↦ ρ s ^ m :=
          Finset.sum_le_sum fun _ _ ↦ hrow.sum_le_tsum _ fun f _ ↦
            mul_nonneg hC_nn (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hρ0 s) _)
      _ = ((n + 1 : ℕ) : ℝ) * ∑' f : UNegIdx →₀ ℕ, C_lam * f.prod fun s m ↦ ρ s ^ m := by
          simp [Finset.sum_const, nsmul_eq_mul]
  let G : (↥a11Triangular.H →ₗ[ℂ] ℂ) → ℝ := fun mu ↦ ∑ p ∈ a11Alpha0Fiber lam n mu, F_tot p
  have hG_summ : Summable G := by
    refine summable_of_sum_le (c := ∑' p, F_tot p)
      (fun mu ↦ Finset.sum_nonneg fun p _ ↦ hF_nn p) fun K ↦ ?_
    have hdisj : Set.PairwiseDisjoint (K : Set (↥a11Triangular.H →ₗ[ℂ] ℂ))
        (a11Alpha0Fiber lam n) := fun mu₁ _ mu₂ _ hne ↦
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne <| by
        rw [← (mem_a11Alpha0Fiber_iff.mp hp1), mem_a11Alpha0Fiber_iff.mp hp2]
    rw [← Finset.sum_biUnion hdisj]
    exact hF_summ.sum_le_tsum _ fun p _ ↦ hF_nn p
  have hre_nat_mul : ∀ (k : ℕ) (w : ℂ), ((k : ℂ) * w).re = (k : ℝ) * w.re := fun k w ↦ by
    rw [show (k : ℂ) * w = ((k : ℝ) : ℂ) * w by push_cast; rfl, Complex.re_ofReal_mul]
  have hwt_le : ∀ r ∈ Set.Icc (0 : ℝ) δ, ∀ (p : (UNegIdx →₀ ℕ) × Fin (n + 1)),
      ‖a11WeightVal (qhrRegCoord σ τ z r) (a11Weight (uNegWeight lam p.1 p.2))‖ ≤ F_tot p := by
    intro r hr p
    obtain ⟨hr0, hr1, hr2⟩ := hroots r hr
    rw [a11WeightVal_a11Weight, Complex.norm_exp]
    have hexp_re : (bilinearForm (uNegWeight lam p.1 p.2) (qhrRegCoord σ τ z r)).re =
        (bilinearForm lam (qhrRegCoord σ τ z r)).re +
          ((p.2 : ℕ) : ℝ) * (-bilinearForm alpha0 (qhrRegCoord σ τ z r)).re +
          p.1.sum fun s m ↦
            (m : ℝ) * (-bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r)).re := by
      rw [uNegWeight_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul,
        show (bilinearForm (p.1.sum fun s m ↦ (m : ℂ) • uNegRoot s)) (qhrRegCoord σ τ z r) =
          p.1.sum fun s m ↦ (m : ℂ) * bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r) by
            simp [Finsupp.sum, map_sum]]
      rw [Complex.sub_re, Complex.sub_re, hre_nat_mul, Complex.neg_re]
      have hsum_re : (p.1.sum fun s m ↦
          (m : ℂ) * bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r)).re =
          p.1.sum fun s m ↦ (m : ℝ) * (bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r)).re := by
        simp only [Finsupp.sum, Complex.re_sum, hre_nat_mul]
      rw [hsum_re]
      have hneg_sum : -(p.1.sum fun s m ↦
          (m : ℝ) * (bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r)).re) =
          p.1.sum fun s m ↦
            (m : ℝ) * (-bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r)).re := by
        simp only [Finsupp.sum, ← Finset.sum_neg_distrib, Complex.neg_re, mul_neg]
      linarith
    have hroot_le : ∀ s : UNegIdx,
        (-bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r)).re ≤
          -(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b) := fun s ↦ by
      rw [uNegRoot_def, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_nsmul, map_nsmul, map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Complex.neg_re, Complex.add_re, hre_nat_mul] at hr0 hr1 hr2 ⊢
      have _hc0 : (0 : ℝ) ≤ (uNegCoeffs s).1 := Nat.cast_nonneg _
      have _hc1 : (0 : ℝ) ≤ (uNegCoeffs s).2.1 := Nat.cast_nonneg _
      have _hc2 : (0 : ℝ) ≤ (uNegCoeffs s).2.2 := Nat.cast_nonneg _
      nlinarith
    have hsum_le : (p.1.sum fun s m ↦
        (m : ℝ) * (-bilinearForm (uNegRoot s) (qhrRegCoord σ τ z r)).re) ≤
        p.1.sum fun s m ↦
          (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b)) := by
      refine Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hroot_le s) (Nat.cast_nonneg _)
    have hj_le : ((p.2 : ℕ) : ℝ) * (-bilinearForm alpha0 (qhrRegCoord σ τ z r)).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr0
    have htot_le : (bilinearForm (uNegWeight lam p.1 p.2) (qhrRegCoord σ τ z r)).re ≤
        (A₀ + δ * |B₀|) + p.1.sum fun s m ↦
          (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b)) := by
      linarith [hlam_re r hr]
    calc Real.exp (bilinearForm (uNegWeight lam p.1 p.2) (qhrRegCoord σ τ z r)).re
        ≤ Real.exp ((A₀ + δ * |B₀|) + p.1.sum fun s m ↦
            (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b))) :=
          Real.exp_le_exp.mpr htot_le
      _ = C_lam * Real.exp (p.1.sum fun s m ↦
            (m : ℝ) * (-(((uNegCoeffs s).2.1 : ℝ) * a + ((uNegCoeffs s).2.2 : ℝ) * b))) :=
          Real.exp_add _ _
      _ = F_tot p := by
          dsimp only [F_tot, ρ, Finsupp.sum, Finsupp.prod]
          rw [Real.exp_sum]
          congr 1
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [Real.exp_natCast_mul]
  let coeff : (↥a11Triangular.H →ₗ[ℂ] ℂ) → ℂ := fun mu ↦
    if sign then
      (weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) +
        (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)
    else
      (weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) -
        (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)
  have hchar_eq : ∀ r : ℝ,
      a11Char sign (a11IrredGrading lam p₀) (qhrRegCoord σ τ z r) =
        ∑' mu : ↥a11Triangular.H →ₗ[ℂ] ℂ,
          coeff mu * a11WeightVal (qhrRegCoord σ τ z r) mu := fun r ↦ by
    cases sign <;> simp [a11Char_def, signedCharacter_def, character_def, superCharacter_def, coeff]
  have hcoeff_le : ∀ mu : ↥a11Triangular.H →ₗ[ℂ] ℂ,
      ‖coeff mu‖ ≤ ((a11Alpha0Fiber lam n mu).card : ℝ) := fun mu ↦ by
    have hcard : ((weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) +
        (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ)) ≤
        ((a11Alpha0Fiber lam n mu).card : ℝ) := by
      exact_mod_cast weightEvenDim_add_weightOddDim_le_card_a11Alpha0Fiber lam hn p₀ mu
    cases sign
    · dsimp only [coeff]; simp only [Bool.false_eq_true, ↓reduceIte]
      calc ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) -
              (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖
          ≤ ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ +
              ‖(weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ := norm_sub_le _ _
        _ = (weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) +
              (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) := by simp
        _ ≤ ((a11Alpha0Fiber lam n mu).card : ℝ) := hcard
    · dsimp only [coeff]; simp only [↓reduceIte]
      calc ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ) +
              (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖
          ≤ ‖(weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ +
              ‖(weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℂ)‖ := norm_add_le _ _
        _ = (weightEvenDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) +
              (weightOddDim a11Triangular (a11IrredGrading lam p₀) mu : ℝ) := by simp
        _ ≤ ((a11Alpha0Fiber lam n mu).card : ℝ) := hcard
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) δ, ∀ mu : ↥a11Triangular.H →ₗ[ℂ] ℂ,
      ‖coeff mu * a11WeightVal (qhrRegCoord σ τ z r) mu‖ ≤ G mu := fun r hr mu ↦ by
    rw [norm_mul]
    calc ‖coeff mu‖ * ‖a11WeightVal (qhrRegCoord σ τ z r) mu‖
        ≤ ((a11Alpha0Fiber lam n mu).card : ℝ) * ‖a11WeightVal (qhrRegCoord σ τ z r) mu‖ :=
          mul_le_mul_of_nonneg_right (hcoeff_le mu) (norm_nonneg _)
      _ = ∑ _p ∈ a11Alpha0Fiber lam n mu, ‖a11WeightVal (qhrRegCoord σ τ z r) mu‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ a11Alpha0Fiber lam n mu, F_tot p := Finset.sum_le_sum fun p hp ↦ by
          rw [← mem_a11Alpha0Fiber_iff.mp hp]
          exact hwt_le r hr p
  refine ⟨a11Char sign (a11IrredGrading lam p₀) (qhrRegCoord σ τ z 0), ?_⟩
  simp_rw [hchar_eq]
  refine tendsto_tsum_of_dominated_convergence hG_summ (fun mu ↦ ?_) ?_
  · have hc : Continuous fun r : ℝ ↦ coeff mu * a11WeightVal (qhrRegCoord σ τ z r) mu :=
      continuous_const.mul (continuous_a11WeightVal_qhrRegCoord σ τ z mu)
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hδ] with r hr mu
    exact hbound r (Ioo_subset_Icc_self hr) mu

end PaperLib.Algebra.Lie.AffineA11
