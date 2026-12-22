module

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Hierarchical Non-Separable Symplectic Splitting Integrators

General $d$-level hierarchical splitting theory for non-separable Hamiltonians
$H(q, p) = \sum_{i < d} K_i(q_0, \dots, q_{i-1}, p_i) + V(q)$ on block phase spaces
$(\mathrm{Fin}\ d \to E) \times (\mathrm{Fin}\ d \to E)$, together with quadratic
Baker–Campbell–Hausdorff commutator cancellation for palindromic $5$-stage compositions and
fourth-order Yoshida triple-step composition.

## Main declarations

* `HierarchicalSplitting.bch2`, `HierarchicalSplitting.palindromic_bch2_cancellation`,
  `HierarchicalSplitting.bch2_ne_add_of_bracket_ne_zero`: quadratic Baker–Campbell–Hausdorff
  truncation and exact commutator cancellation for palindromic $5$-stage compositions.
* `HierarchicalSplitting.yoshidaAlpha`, `HierarchicalSplitting.yoshidaBeta`,
  `HierarchicalSplitting.yoshidaTripleWeights`, `HierarchicalSplitting.yoshida_sum_eq_one`,
  `HierarchicalSplitting.yoshida_cube_sum_eq_zero`, `HierarchicalSplitting.yoshidaTripleStep`,
  `HierarchicalSplitting.yoshidaTripleStep_neg_comp`,
  `HierarchicalSplitting.yoshidaTripleStep_reversibility`,
  `HierarchicalSplitting.isSymplecticFDerivAt_yoshidaTripleStep`: fourth-order Yoshida triple
  composition weights and geometric structure preservation.
* `HierarchicalSplitting.IsHierarchicalGradient`, `HierarchicalSplitting.kineticEulerStep`,
  `HierarchicalSplitting.potentialKickStep`, `HierarchicalSplitting.kineticEulerStep_add`,
  `HierarchicalSplitting.kineticEulerStep_neg_comp`,
  `HierarchicalSplitting.hasDerivAt_kineticEulerStep`: strictly hierarchical kinetic-potential
  partial gradients and exact one-parameter Euler sub-flows.
* `HierarchicalSplitting.forwardHalfKineticStep`, `HierarchicalSplitting.backwardHalfKineticStep`,
  `HierarchicalSplitting.hierarchicalSplittingStep`, `HierarchicalSplitting.explicitForwardQ`,
  `HierarchicalSplitting.explicitMidP`, `HierarchicalSplitting.explicitBackwardP`,
  `HierarchicalSplitting.explicitFinalQ`, `HierarchicalSplitting.explicitSweepStep`,
  `HierarchicalSplitting.IsGeneralizedStormerVerlet`,
  `HierarchicalSplitting.isGeneralizedStormerVerlet_iff_eq_explicitSweep`,
  `HierarchicalSplitting.hierarchicalSplittingStep_eq_explicitSweep`,
  `HierarchicalSplitting.hierarchicalSplittingStep_isGeneralizedStormerVerlet`,
  `HierarchicalSplitting.hierarchicalSplittingStep_neg_comp`,
  `HierarchicalSplitting.hierarchicalSplittingStep_momentum_reversibility`: palindromic
  $(2 d + 1)$-stage composition, unconditional global equivalence with generalized Störmer–Verlet,
  and time-reversibility.
* `HierarchicalSplitting.kineticEulerStepLp`, `HierarchicalSplitting.potentialKickStepLp`,
  `HierarchicalSplitting.hierarchicalSplittingStepLp`,
  `HierarchicalSplitting.isSymplecticFDerivAt_kineticEulerStepLp`,
  `HierarchicalSplitting.isSymplecticFDerivAt_potentialKickStepLp`,
  `HierarchicalSplitting.isSymplecticFDerivAt_hierarchicalSplittingStepLp`: Fréchet symplecticity on
  Hilbert/inner-product block phase spaces `(WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))`.
* `HierarchicalSplitting.not_exists_stormerVerlet_bilinear_at_two`,
  `HierarchicalSplitting.nonlinear_twoLevel_hierarchical_witness`: sharpness and non-vacuity
  witnesses.

## References

* Ana Silva, Eitan Ben Av, Efi Efrati, *Explicit, time-reversible and symplectic integrator for
  Hamiltonians in isotropic uniformly curved geometries*, arXiv:2104.10908 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace HierarchicalSplitting

/-! ### 1. Quadratic BCH Commutator Cancellation and Yoshida Triple Composition -/

section BCH2
variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] (bracket : 𝔤 → 𝔤 → 𝔤)

/-- Linear-plus-quadratic Baker–Campbell–Hausdorff truncation
$\mathcal{B}_2(A, B) = A + B + \frac{1}{2}[A, B]$. -/
noncomputable def bch2 (A B : 𝔤) : 𝔤 := A + B + (1 / 2 : ℝ) • bracket A B

lemma bch2_def (A B : 𝔤) : bch2 bracket A B = A + B + (1 / 2 : ℝ) • bracket A B := rfl

@[simp, grind =] lemma bch2_apply (A B : 𝔤) :
    bch2 bracket A B = A + B + (1 / 2 : ℝ) • bracket A B := rfl

/-- Exact quadratic Baker–Campbell–Hausdorff commutator cancellation for a palindromic $5$-stage
composition $e^Y e^X e^U e^X e^Y$: with $Z' = \mathcal{B}_2(Y, X)$ and
$T = \mathcal{B}_2(U, X + Y) + \frac{1}{2}[X, Y]$, every quadratic commutator in the second-order
truncation $Z' + T + \frac{1}{2}[Y + X, U + X + Y]$ cancels identically to yield
$2 X + 2 Y + U$. -/
theorem palindromic_bch2_cancellation
    (h_add_left : ∀ A B C : 𝔤, bracket (A + B) C = bracket A C + bracket B C)
    (h_add_right : ∀ A B C : 𝔤, bracket A (B + C) = bracket A B + bracket A C)
    (h_self : ∀ A : 𝔤, bracket A A = 0)
    (X Y U : 𝔤) :
    let Z' := bch2 bracket Y X
    let T := bch2 bracket U (X + Y) + (1 / 2 : ℝ) • bracket X Y
    Z' + T + (1 / 2 : ℝ) • bracket (Y + X) (U + X + Y) = (2 : ℝ) • X + (2 : ℝ) • Y + U := by
  have h_skew : ∀ A B : 𝔤, bracket A B + bracket B A = 0 := fun A B ↦ by
    have h0 := h_self (A + B)
    rw [h_add_left, h_add_right, h_add_right, h_self A, h_self B, zero_add, add_zero] at h0
    exact h0
  have h_yx_xy : (1 / 2 : ℝ) • bracket Y X + (1 / 2 : ℝ) • bracket X Y = 0 := by
    rw [← smul_add, h_skew Y X, smul_zero]
  have h_xy_yx : Y + X = X + Y := add_comm Y X
  have h_br_self : bracket (Y + X) (X + Y) = 0 := by rw [h_xy_yx, h_self]
  have h_br_u : bracket (Y + X) U + bracket U (X + Y) = 0 := by
    rw [h_xy_yx]; exact h_skew (X + Y) U
  dsimp only [bch2_apply]
  have h_expand : bracket (Y + X) (U + X + Y) =
      bracket (Y + X) U + bracket (Y + X) (X + Y) := by
    rw [show U + X + Y = U + (X + Y) by abel, h_add_right]
  calc
    Y + X + (1 / 2 : ℝ) • bracket Y X +
        (U + (X + Y) + (1 / 2 : ℝ) • bracket U (X + Y) + (1 / 2 : ℝ) • bracket X Y) +
        (1 / 2 : ℝ) • bracket (Y + X) (U + X + Y)
      = (Y + X + (X + Y) + U) +
          ((1 / 2 : ℝ) • bracket Y X + (1 / 2 : ℝ) • bracket X Y) +
          (1 / 2 : ℝ) • (bracket (Y + X) U + bracket U (X + Y)) +
          (1 / 2 : ℝ) • bracket (Y + X) (X + Y) := by
          rw [h_expand, smul_add, smul_add]; abel
    _ = (2 : ℝ) • X + (2 : ℝ) • Y + U := by
          rw [h_yx_xy, h_br_u, h_br_self, smul_zero, add_zero, add_zero, add_zero, two_smul,
            two_smul]
          abel

/-- Non-commuting sharpness witness: whenever `[X, U] ≠ 0`, the quadratic BCH truncation
`bch2 bracket X U` differs strictly from the naive additive sum `X + U`. -/
theorem bch2_ne_add_of_bracket_ne_zero {X U : 𝔤} (hXU : bracket X U ≠ 0) :
    bch2 bracket X U ≠ X + U := by
  intro heq
  have h0 : (1 / 2 : ℝ) • bracket X U = 0 := by
    have h1 := sub_eq_zero.mpr heq
    rw [bch2_apply, add_sub_cancel_left] at h1
    exact h1
  exact hXU ((smul_eq_zero.mp h0).resolve_left (by norm_num))

end BCH2

section YoshidaTriple

/-- Outer Yoshida $4$th-order triple-composition weight $w_1 = (2 - 2^{1/3})^{-1}$. -/
noncomputable def yoshidaAlpha : ℝ := 1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

lemma yoshidaAlpha_def : yoshidaAlpha = 1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3)) := rfl

/-- Central negative Yoshida $4$th-order triple-composition weight
$w_0 = -2^{1/3} / (2 - 2^{1/3})$. -/
noncomputable def yoshidaBeta : ℝ := -((2 : ℝ) ^ ((1 : ℝ) / 3)) / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

lemma yoshidaBeta_def :
    yoshidaBeta = -((2 : ℝ) ^ ((1 : ℝ) / 3)) / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3)) := rfl

/-- Three-stage palindromic Yoshida weight list $[w_1, w_0, w_1]$. -/
noncomputable def yoshidaTripleWeights : List ℝ := [yoshidaAlpha, yoshidaBeta, yoshidaAlpha]

lemma yoshidaTripleWeights_def :
    yoshidaTripleWeights = [yoshidaAlpha, yoshidaBeta, yoshidaAlpha] := rfl

private lemma rpow_two_one_third_gt_one : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.one_lt_rpow (by norm_num) (by norm_num)

private lemma rpow_two_one_third_lt_two : (2 : ℝ) ^ ((1 : ℝ) / 3) < 2 := by
  have h8 : ((8 : ℝ) ^ ((1 : ℝ) / 3)) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc
    (2 : ℝ) ^ ((1 : ℝ) / 3) < (8 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := h8

private lemma rpow_two_one_third_pow_three : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma two_sub_rpow_two_one_third_pos : 0 < 2 - (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  linarith [rpow_two_one_third_lt_two]

private lemma two_sub_rpow_two_one_third_lt_one : 2 - (2 : ℝ) ^ ((1 : ℝ) / 3) < 1 := by
  linarith [rpow_two_one_third_gt_one]

/-- Outer Yoshida step weight exceeds $1$: $w_1 > 1$. -/
theorem one_lt_yoshidaAlpha : 1 < yoshidaAlpha := by
  rw [yoshidaAlpha_def, one_lt_div two_sub_rpow_two_one_third_pos]
  exact two_sub_rpow_two_one_third_lt_one

/-- Central Yoshida step weight is strictly less than $-1$: $w_0 < -1$. -/
theorem yoshidaBeta_lt_neg_one : yoshidaBeta < -1 := by
  rw [yoshidaBeta_def, div_lt_iff₀ two_sub_rpow_two_one_third_pos]
  linarith [rpow_two_one_third_gt_one]

/-- First-order consistency of the Yoshida triple weights: $2 w_1 + w_0 = 1$. -/
theorem yoshida_sum_eq_one : 2 * yoshidaAlpha + yoshidaBeta = 1 := by
  have hden : 2 - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := two_sub_rpow_two_one_third_pos.ne'
  rw [yoshidaAlpha_def, yoshidaBeta_def]
  field_simp [hden]; ring

/-- Cubic error cancellation of the Yoshida triple weights: $2 w_1^3 + w_0^3 = 0$. -/
theorem yoshida_cube_sum_eq_zero : 2 * yoshidaAlpha ^ 3 + yoshidaBeta ^ 3 = 0 := by
  have hden : 2 - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := two_sub_rpow_two_one_third_pos.ne'
  have hneg : (-((2 : ℝ) ^ ((1 : ℝ) / 3))) ^ 3 = -(((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
  rw [yoshidaAlpha_def, yoshidaBeta_def, div_pow, div_pow, one_pow, hneg,
    rpow_two_one_third_pow_three]
  field_simp [hden]; ring

/-- The Yoshida triple weight list is palindromic. -/
@[simp, grind =] theorem yoshidaTripleWeights_reverse :
    yoshidaTripleWeights.reverse = yoshidaTripleWeights := rfl

/-- Sum of the Yoshida triple weights equals $1$. -/
theorem yoshidaTripleWeights_sum : yoshidaTripleWeights.sum = 1 := by
  simp only [yoshidaTripleWeights_def, List.sum_cons, List.sum_nil, add_zero]
  linarith [yoshida_sum_eq_one]

/-- Sum of cubes of the Yoshida triple weights vanishes identically. -/
theorem yoshidaTripleWeights_cube_sum :
    (yoshidaTripleWeights.map (fun w ↦ w ^ 3)).sum = 0 := by
  simp only [yoshidaTripleWeights_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  linarith [yoshida_cube_sum_eq_zero]

/-- Fourth-order Yoshida triple-step composition
$\Phi^{(4)}_h(z) = \Phi_{w_1 h}\bigl(\Phi_{w_0 h}\bigl(\Phi_{w_1 h}(z)\bigr)\bigr)$
for a one-parameter numerical step family $\Phi : \mathbb{R} \times X \to X$. -/
noncomputable def yoshidaTripleStep {X : Type*} (Φ : ℝ → X → X) (h : ℝ) (z : X) : X :=
  Φ (yoshidaAlpha * h) (Φ (yoshidaBeta * h) (Φ (yoshidaAlpha * h) z))

lemma yoshidaTripleStep_def {X : Type*} (Φ : ℝ → X → X) (h : ℝ) (z : X) :
    yoshidaTripleStep Φ h z =
      Φ (yoshidaAlpha * h) (Φ (yoshidaBeta * h) (Φ (yoshidaAlpha * h) z)) := rfl

@[simp, grind =] lemma yoshidaTripleStep_apply {X : Type*} (Φ : ℝ → X → X) (h : ℝ) (z : X) :
    yoshidaTripleStep Φ h z =
      Φ (yoshidaAlpha * h) (Φ (yoshidaBeta * h) (Φ (yoshidaAlpha * h) z)) := rfl

/-- Zero-step identity for `yoshidaTripleStep` whenever `Φ 0 = id`. -/
theorem yoshidaTripleStep_zero_apply {X : Type*} {Φ : ℝ → X → X}
    (h0 : ∀ z : X, Φ 0 z = z) (z : X) :
    yoshidaTripleStep Φ 0 z = z := by
  simp [yoshidaTripleStep_apply, h0]

/-- Exact time-symmetry of `yoshidaTripleStep` whenever `Φ` is time-symmetric. -/
theorem yoshidaTripleStep_neg_comp {X : Type*} {Φ : ℝ → X → X}
    (hsym : ∀ (τ : ℝ) (z : X), Φ (-τ) (Φ τ z) = z) (h : ℝ) (z : X) :
    yoshidaTripleStep Φ (-h) (yoshidaTripleStep Φ h z) = z := by
  simp only [yoshidaTripleStep_apply, mul_neg]
  rw [hsym (yoshidaAlpha * h), hsym (yoshidaBeta * h), hsym (yoshidaAlpha * h)]

/-- Exact $R$-reversibility of `yoshidaTripleStep` for an involution $R$ ($R \circ R = \mathrm{id}$)
whenever $R \circ \Phi_\tau \circ R = \Phi_{-\tau}$. -/
theorem yoshidaTripleStep_reversibility {X : Type*} {Φ : ℝ → X → X} {R : X → X}
    (hR : ∀ z : X, R (R z) = z)
    (hrev : ∀ (τ : ℝ) (z : X), R (Φ τ (R z)) = Φ (-τ) z) (h : ℝ) (z : X) :
    R (yoshidaTripleStep Φ h (R z)) = yoshidaTripleStep Φ (-h) z := by
  have h1 : Φ (yoshidaAlpha * h) (R z) = R (Φ (-(yoshidaAlpha * h)) z) := by
    rw [← hR (Φ (yoshidaAlpha * h) (R z)), hrev]
  have h2 : Φ (yoshidaBeta * h) (R (Φ (-(yoshidaAlpha * h)) z)) =
      R (Φ (-(yoshidaBeta * h)) (Φ (-(yoshidaAlpha * h)) z)) := by
    rw [← hR (Φ (yoshidaBeta * h) (R (Φ (-(yoshidaAlpha * h)) z))), hrev]
  simp only [yoshidaTripleStep_apply, mul_neg]
  rw [h1, h2, hrev]

/-- Fréchet symplecticity of `yoshidaTripleStep` on any inner-product phase space `E × E`
whenever each base step `Φ τ` is everywhere Fréchet symplectic. -/
theorem isSymplecticFDerivAt_yoshidaTripleStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Φ : ℝ → E × E → E × E}
    (hsym : ∀ (τ : ℝ) (w : E × E), SeparableSplitting.IsSymplecticFDerivAt (Φ τ) w)
    (h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (yoshidaTripleStep Φ h) z := by
  have hcomp : yoshidaTripleStep Φ h =
      Φ (yoshidaAlpha * h) ∘ (Φ (yoshidaBeta * h) ∘ Φ (yoshidaAlpha * h)) := rfl
  rw [hcomp]
  exact (hsym _ _).comp ((hsym _ _).comp (hsym _ _))

end YoshidaTriple

/-! ### 2. Strictly Hierarchical Kinetic-Potential Gradients and Elementary Euler Sub-Flows -/

section HierarchicalDefs
variable {E : Type*}

/-- Strict coordinate-momentum hierarchy for $d$-level kinetic partial-gradient families
$G^{(i)}_p, G^{(i)}_q : (\mathrm{Fin}\ d \to E) \times (\mathrm{Fin}\ d \to E) \to
(\mathrm{Fin}\ d \to E)$:
1. $G^{(i)}_p$ acts only in coordinate block $i$ (`(Gp i q p) k = 0` for $k \ne i$);
2. $G^{(i)}_q$ acts only in coordinate blocks strictly below $i$ (`(Gq i q p) k = 0` for $i \le k$);
3. both $G^{(i)}_p$ and $G^{(i)}_q$ depend solely on $q_{< i}$ and $p_i$. -/
def IsHierarchicalGradient [Zero E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)) : Prop :=
  ∀ i : Fin d,
    (∀ (q p : Fin d → E) (k : Fin d), k ≠ i → Gp i q p k = 0) ∧
    (∀ (q p : Fin d → E) (k : Fin d), i ≤ k → Gq i q p k = 0) ∧
    (∀ (q q' p p' : Fin d → E),
      (∀ k : Fin d, k < i → q' k = q k) → p' i = p i →
      Gp i q' p' = Gp i q p ∧ Gq i q' p' = Gq i q p)

lemma isHierarchicalGradient_def [Zero E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)) :
    IsHierarchicalGradient Gp Gq =
      (∀ i : Fin d,
        (∀ (q p : Fin d → E) (k : Fin d), k ≠ i → Gp i q p k = 0) ∧
        (∀ (q p : Fin d → E) (k : Fin d), i ≤ k → Gq i q p k = 0) ∧
        (∀ (q q' p p' : Fin d → E),
          (∀ k : Fin d, k < i → q' k = q k) → p' i = p i →
          Gp i q' p' = Gp i q p ∧ Gq i q' p' = Gq i q p)) := rfl

@[simp, grind =] lemma isHierarchicalGradient_iff [Zero E] {d : ℕ}
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)} :
    IsHierarchicalGradient Gp Gq ↔
      ∀ i : Fin d,
        (∀ (q p : Fin d → E) (k : Fin d), k ≠ i → Gp i q p k = 0) ∧
        (∀ (q p : Fin d → E) (k : Fin d), i ≤ k → Gq i q p k = 0) ∧
        (∀ (q q' p p' : Fin d → E),
          (∀ k : Fin d, k < i → q' k = q k) → p' i = p i →
          Gp i q' p' = Gp i q p ∧ Gq i q' p' = Gq i q p) := Iff.rfl

/-- Elementary $i$-th kinetic Euler sub-step
$\mathcal{E}^{(i)}_\tau(q, p) = (q + \tau G^{(i)}_p(q, p),\, p - \tau G^{(i)}_q(q, p))$. -/
def kineticEulerStep [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (i : Fin d) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (Fin d → E) × (Fin d → E) :=
  (z.1 + τ • Gp i z.1 z.2, z.2 - τ • Gq i z.1 z.2)

lemma kineticEulerStep_def [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (i : Fin d) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    kineticEulerStep Gp Gq i τ z =
      (z.1 + τ • Gp i z.1 z.2, z.2 - τ • Gq i z.1 z.2) := rfl

@[simp, grind =] lemma kineticEulerStep_fst [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (i : Fin d) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (kineticEulerStep Gp Gq i τ z).1 = z.1 + τ • Gp i z.1 z.2 := rfl

@[simp, grind =] lemma kineticEulerStep_snd [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (i : Fin d) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (kineticEulerStep Gp Gq i τ z).2 = z.2 - τ • Gq i z.1 z.2 := rfl

/-- Elementary potential kick sub-step $\mathcal{E}^V_\tau(q, p) = (q, p - \tau G^V_q(q))$. -/
def potentialKickStep [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (GV : (Fin d → E) → (Fin d → E)) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (Fin d → E) × (Fin d → E) :=
  (z.1, z.2 - τ • GV z.1)

lemma potentialKickStep_def [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (GV : (Fin d → E) → (Fin d → E)) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    potentialKickStep GV τ z = (z.1, z.2 - τ • GV z.1) := rfl

@[simp, grind =] lemma potentialKickStep_fst [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (GV : (Fin d → E) → (Fin d → E)) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (potentialKickStep GV τ z).1 = z.1 := rfl

@[simp, grind =] lemma potentialKickStep_snd [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (GV : (Fin d → E) → (Fin d → E)) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (potentialKickStep GV τ z).2 = z.2 - τ • GV z.1 := rfl

end HierarchicalDefs

section SubflowProperties
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
  {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}

/-- Invariance of all coordinates $k \ne i$ and all momenta $k \ge i$ under `kineticEulerStep`
at level $i$. -/
theorem IsHierarchicalGradient.kineticEulerStep_invariant (hG : IsHierarchicalGradient Gp Gq)
    (i : Fin d) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (∀ k : Fin d, k ≠ i → (kineticEulerStep Gp Gq i τ z).1 k = z.1 k) ∧
    (∀ k : Fin d, i ≤ k → (kineticEulerStep Gp Gq i τ z).2 k = z.2 k) := by
  obtain ⟨hp0, hq0, _⟩ := hG i
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp [kineticEulerStep_fst, hp0 z.1 z.2 k hk]
  · simp [kineticEulerStep_snd, hq0 z.1 z.2 k hk]

/-- Invariance of `Gp i` and `Gq i` along the $i$-th kinetic Euler sub-step. -/
theorem IsHierarchicalGradient.grad_kineticEulerStep (hG : IsHierarchicalGradient Gp Gq)
    (i : Fin d) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    Gp i (kineticEulerStep Gp Gq i τ z).1 (kineticEulerStep Gp Gq i τ z).2 = Gp i z.1 z.2 ∧
    Gq i (kineticEulerStep Gp Gq i τ z).1 (kineticEulerStep Gp Gq i τ z).2 = Gq i z.1 z.2 := by
  obtain ⟨hinv_q, hinv_p⟩ := hG.kineticEulerStep_invariant i τ z
  exact (hG i).2.2 z.1 _ z.2 _ (fun k hk ↦ hinv_q k (ne_of_lt hk)) (hinv_p i le_rfl)

/-- Zero-step identity for `kineticEulerStep`. -/
@[simp, grind =] theorem kineticEulerStep_zero_apply (i : Fin d)
    (z : (Fin d → E) × (Fin d → E)) :
    kineticEulerStep Gp Gq i 0 z = z := by
  ext <;> simp

/-- Exact one-parameter additive group law for each hierarchical kinetic Euler sub-step:
$\mathcal{E}^{(i)}_{\tau_1}\bigl(\mathcal{E}^{(i)}_{\tau_2}(z)\bigr) =
\mathcal{E}^{(i)}_{\tau_1 + \tau_2}(z)$. -/
theorem IsHierarchicalGradient.kineticEulerStep_add (hG : IsHierarchicalGradient Gp Gq)
    (i : Fin d) (τ₁ τ₂ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    kineticEulerStep Gp Gq i τ₁ (kineticEulerStep Gp Gq i τ₂ z) =
      kineticEulerStep Gp Gq i (τ₁ + τ₂) z := by
  obtain ⟨hgp, hgq⟩ := hG.grad_kineticEulerStep i τ₂ z
  ext k
  · conv_lhs => rw [kineticEulerStep_fst, hgp, kineticEulerStep_fst]
    rw [kineticEulerStep_fst]
    simp only [Pi.add_apply, Pi.smul_apply, add_smul]
    abel
  · conv_lhs => rw [kineticEulerStep_snd, hgq, kineticEulerStep_snd]
    simp [kineticEulerStep_snd, add_smul, sub_eq_add_neg]
    abel

/-- Exact inverse cancellation for `kineticEulerStep` with negated step size. -/
theorem IsHierarchicalGradient.kineticEulerStep_neg_apply
    (hG : IsHierarchicalGradient Gp Gq) (i : Fin d) (τ : ℝ)
    (z : (Fin d → E) × (Fin d → E)) :
    kineticEulerStep Gp Gq i (-τ) (kineticEulerStep Gp Gq i τ z) = z := by
  rw [hG.kineticEulerStep_add, neg_add_cancel, kineticEulerStep_zero_apply]

/-- Function-composition inverse identity
$\mathcal{E}^{(i)}_{-\tau} \circ \mathcal{E}^{(i)}_\tau = \mathrm{id}$. -/
theorem IsHierarchicalGradient.kineticEulerStep_neg_comp
    (hG : IsHierarchicalGradient Gp Gq) (i : Fin d) (τ : ℝ) :
    kineticEulerStep Gp Gq i (-τ) ∘ kineticEulerStep Gp Gq i τ = id :=
  funext (hG.kineticEulerStep_neg_apply i τ)

/-- Zero-step identity for `potentialKickStep`. -/
@[simp, grind =] theorem potentialKickStep_zero_apply (GV : (Fin d → E) → (Fin d → E))
    (z : (Fin d → E) × (Fin d → E)) :
    potentialKickStep GV 0 z = z := by
  ext <;> simp

/-- Exact one-parameter additive group law for `potentialKickStep`. -/
theorem potentialKickStep_add (GV : (Fin d → E) → (Fin d → E)) (τ₁ τ₂ : ℝ)
    (z : (Fin d → E) × (Fin d → E)) :
    potentialKickStep GV τ₁ (potentialKickStep GV τ₂ z) =
      potentialKickStep GV (τ₁ + τ₂) z := by
  ext k <;> simp [potentialKickStep_snd, potentialKickStep_fst, add_smul, sub_eq_add_neg]; abel

/-- Exact inverse cancellation for `potentialKickStep` with negated step size. -/
@[simp, grind =] theorem potentialKickStep_neg_apply (GV : (Fin d → E) → (Fin d → E)) (τ : ℝ)
    (z : (Fin d → E) × (Fin d → E)) :
    potentialKickStep GV (-τ) (potentialKickStep GV τ z) = z := by
  rw [potentialKickStep_add, neg_add_cancel, potentialKickStep_zero_apply]

/-- Exact ODE trajectory property on any normed space: $\tau \mapsto \mathcal{E}^{(i)}_\tau(z)$
solves $\dot{q} = G^{(i)}_p(q, p)$, $\dot{p} = -G^{(i)}_q(q, p)$ identically for all
$\tau \in \mathbb{R}$. -/
theorem IsHierarchicalGradient.hasDerivAt_kineticEulerStep
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Gp' Gq' : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F)}
    (hG : IsHierarchicalGradient Gp' Gq') (i : Fin d)
    (z : (Fin d → F) × (Fin d → F)) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kineticEulerStep Gp' Gq' i s z)
      (Gp' i (kineticEulerStep Gp' Gq' i τ z).1 (kineticEulerStep Gp' Gq' i τ z).2,
        -Gq' i (kineticEulerStep Gp' Gq' i τ z).1 (kineticEulerStep Gp' Gq' i τ z).2) τ := by
  obtain ⟨hgp, hgq⟩ := hG.grad_kineticEulerStep i τ z
  rw [hgp, hgq]
  have hd1 : HasDerivAt (fun s : ℝ ↦ z.1 + s • Gp' i z.1 z.2) (Gp' i z.1 z.2) τ := by
    have h1 := ((hasDerivAt_id τ).smul_const (Gp' i z.1 z.2)).const_add z.1
    rw [one_smul] at h1
    exact h1
  have hd2 : HasDerivAt (fun s : ℝ ↦ z.2 - s • Gq' i z.1 z.2) (-Gq' i z.1 z.2) τ := by
    have h2 := ((hasDerivAt_id τ).smul_const (-Gq' i z.1 z.2)).const_add z.2
    rw [one_smul] at h2
    have hfun : (fun s : ℝ ↦ z.2 - s • Gq' i z.1 z.2) =
        (fun s : ℝ ↦ z.2 + s • (-Gq' i z.1 z.2)) :=
      funext fun s ↦ by rw [sub_eq_add_neg, smul_neg]
    rwa [hfun]
  exact hd1.prodMk hd2

end SubflowProperties

/-! ### 3. Palindromic $(2 d + 1)$-Stage Splitting and Generalized Störmer–Verlet Equivalence -/

section Equivalence
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}

/-- Ascending half-step kinetic composition
$\mathcal{E}^{(d-1)}_{h/2} \circ \cdots \circ \mathcal{E}^{(0)}_{h/2}$. -/
noncomputable def forwardHalfKineticStep
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (Fin d → E) × (Fin d → E) :=
  (List.finRange d).foldl (fun w i ↦ kineticEulerStep Gp Gq i (h / 2) w) z

/-- Descending half-step kinetic composition
$\mathcal{E}^{(0)}_{h/2} \circ \cdots \circ \mathcal{E}^{(d-1)}_{h/2}$. -/
noncomputable def backwardHalfKineticStep
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (Fin d → E) × (Fin d → E) :=
  (List.finRange d).foldr (fun i w ↦ kineticEulerStep Gp Gq i (h / 2) w) z

/-- Palindromic $(2 d + 1)$-stage hierarchical splitting integrator $\Phi^{\mathrm{hier}}_h =
\mathcal{E}^{(0)}_{h/2} \circ \cdots \circ \mathcal{E}^{(d-1)}_{h/2} \circ \mathcal{E}^V_h
\circ \mathcal{E}^{(d-1)}_{h/2} \circ \cdots \circ \mathcal{E}^{(0)}_{h/2}$. -/
noncomputable def hierarchicalSplittingStep
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (Fin d → E) × (Fin d → E) :=
  backwardHalfKineticStep Gp Gq h (potentialKickStep GV h (forwardHalfKineticStep Gp Gq h z))

lemma hierarchicalSplittingStep_def
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    hierarchicalSplittingStep Gp Gq GV h z =
      backwardHalfKineticStep Gp Gq h
        (potentialKickStep GV h (forwardHalfKineticStep Gp Gq h z)) := rfl

/-- Auxiliary prefix recursion for `explicitForwardQ`. -/
noncomputable def forwardSweepAux
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (p : Fin d → E) : ℕ → (Fin d → E) → (Fin d → E)
  | 0, q => q
  | m + 1, q =>
      let qPrev := forwardSweepAux Gp h p m q
      if hm : m < d then
        let i : Fin d := ⟨m, hm⟩
        Function.update qPrev i (qPrev i + (h / 2) • Gp i qPrev p i)
      else qPrev

/-- Zero-step unfolding for `forwardSweepAux`. -/
lemma forwardSweepAux_zero
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (p q : Fin d → E) :
    forwardSweepAux Gp h p 0 q = q := rfl

/-- Successor-step unfolding for `forwardSweepAux`. -/
lemma forwardSweepAux_succ
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (p : Fin d → E) (m : ℕ) (q : Fin d → E) :
    forwardSweepAux Gp h p (m + 1) q =
      let qPrev := forwardSweepAux Gp h p m q
      if hm : m < d then
        let i : Fin d := ⟨m, hm⟩
        Function.update qPrev i (qPrev i + (h / 2) • Gp i qPrev p i)
      else qPrev := rfl

/-- Explicit recursive forward coordinate sweep computing $q_{1/2}$ in ascending order
$i = 0, \dots, d - 1$. -/
noncomputable def explicitForwardQ
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (q p : Fin d → E) : Fin d → E :=
  forwardSweepAux Gp h p d q

/-- Definitional unfolding of `explicitForwardQ`. -/
lemma explicitForwardQ_def
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (q p : Fin d → E) :
    explicitForwardQ Gp h q p = forwardSweepAux Gp h p d q := rfl

/-- Explicit midpoint momentum evaluation
$p_{1/2} = p - \frac{h}{2}\bigl(\sum_{i < d} G^{(i)}_q(q_{1/2}, p) + G^V_q(q_{1/2})\bigr)$. -/
noncomputable def explicitMidP
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf p : Fin d → E) : Fin d → E :=
  p - (h / 2) • (∑ i : Fin d, Gq i qHalf p + GV qHalf)

/-- Definitional unfolding of `explicitMidP`. -/
lemma explicitMidP_def
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf p : Fin d → E) :
    explicitMidP Gq GV h qHalf p =
      p - (h / 2) • (∑ i : Fin d, Gq i qHalf p + GV qHalf) := rfl

/-- Auxiliary suffix recursion for `explicitBackwardP`. -/
noncomputable def backwardSweepAux
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf : Fin d → E) : ℕ → (Fin d → E) → (Fin d → E)
  | 0, pHalf => pHalf
  | r + 1, pHalf =>
      let pPrev := backwardSweepAux Gq GV h qHalf r pHalf
      if hr : r < d then
        let i : Fin d := ⟨d - 1 - r, by omega⟩
        Function.update pPrev i
          (pPrev i - (h / 2) • GV qHalf i -
            (h / 2) • ∑ j : Fin d with i < j, Gq j qHalf pPrev i)
      else pPrev

/-- Zero-step unfolding for `backwardSweepAux`. -/
lemma backwardSweepAux_zero
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pHalf : Fin d → E) :
    backwardSweepAux Gq GV h qHalf 0 pHalf = pHalf := rfl

/-- Successor-step unfolding for `backwardSweepAux`. -/
lemma backwardSweepAux_succ
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf : Fin d → E) (r : ℕ) (pHalf : Fin d → E) :
    backwardSweepAux Gq GV h qHalf (r + 1) pHalf =
      let pPrev := backwardSweepAux Gq GV h qHalf r pHalf
      if hr : r < d then
        let i : Fin d := ⟨d - 1 - r, by omega⟩
        Function.update pPrev i
          (pPrev i - (h / 2) • GV qHalf i -
            (h / 2) • ∑ j : Fin d with i < j, Gq j qHalf pPrev i)
      else pPrev := rfl

/-- Explicit recursive backward momentum sweep computing $p_+$ in descending order
$i = d - 1, \dots, 0$. -/
noncomputable def explicitBackwardP
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pHalf : Fin d → E) : Fin d → E :=
  backwardSweepAux Gq GV h qHalf d pHalf

/-- Definitional unfolding of `explicitBackwardP`. -/
lemma explicitBackwardP_def
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pHalf : Fin d → E) :
    explicitBackwardP Gq GV h qHalf pHalf =
      backwardSweepAux Gq GV h qHalf d pHalf := rfl

/-- Explicit final coordinate update
$q_+ = q_{1/2} + \frac{h}{2}\sum_{i < d} G^{(i)}_p(q_{1/2}, p_+)$. -/
noncomputable def explicitFinalQ
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pPlus : Fin d → E) : Fin d → E :=
  qHalf + (h / 2) • ∑ i : Fin d, Gp i qHalf pPlus

/-- Definitional unfolding of `explicitFinalQ`. -/
lemma explicitFinalQ_def
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pPlus : Fin d → E) :
    explicitFinalQ Gp h qHalf pPlus =
      qHalf + (h / 2) • ∑ i : Fin d, Gp i qHalf pPlus := rfl

/-- Complete explicit forward-backward sweep step $(q, p) \mapsto (q_+, p_+)$. -/
noncomputable def explicitSweepStep
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    (Fin d → E) × (Fin d → E) :=
  let qHalf := explicitForwardQ Gp h z.1 z.2
  let pHalf := explicitMidP Gq GV h qHalf z.2
  let pPlus := explicitBackwardP Gq GV h qHalf pHalf
  (explicitFinalQ Gp h qHalf pPlus, pPlus)

/-- Definitional unfolding of `explicitSweepStep`. -/
lemma explicitSweepStep_def
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    explicitSweepStep Gp Gq GV h z =
      let qHalf := explicitForwardQ Gp h z.1 z.2
      let pHalf := explicitMidP Gq GV h qHalf z.2
      let pPlus := explicitBackwardP Gq GV h qHalf pHalf
      (explicitFinalQ Gp h qHalf pPlus, pPlus) := rfl

/-- Generalized Störmer–Verlet / leapfrog system relating $(z, z_{1/2}, z_+)$. -/
def IsGeneralizedStormerVerlet
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E)) (h : ℝ)
    (z zHalf zPlus : (Fin d → E) × (Fin d → E)) : Prop :=
  zHalf.1 = z.1 + (h / 2) • ∑ i : Fin d, Gp i zHalf.1 z.2 ∧
  zHalf.2 = z.2 - (h / 2) • (∑ i : Fin d, Gq i zHalf.1 z.2 + GV zHalf.1) ∧
  zPlus.1 = zHalf.1 + (h / 2) • ∑ i : Fin d, Gp i zHalf.1 zPlus.2 ∧
  zPlus.2 = zHalf.2 - (h / 2) • (∑ i : Fin d, Gq i zHalf.1 zPlus.2 + GV zHalf.1)

private lemma forwardSweepAux_eq_of_ge
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (p q : Fin d → E) :
    ∀ (m : ℕ) (k : Fin d), m ≤ k.val → forwardSweepAux Gp h p m q k = q k
  | 0, _, _ => rfl
  | m + 1, k, hmk => by
      dsimp only [forwardSweepAux]
      split_ifs with hm
      · have hne : k ≠ ⟨m, hm⟩ := fun heq ↦ by
          have hv : k.val = m := congrArg Fin.val heq
          omega
        rw [Function.update_of_ne hne, forwardSweepAux_eq_of_ge Gp h p q m k (by omega)]
      · exact forwardSweepAux_eq_of_ge Gp h p q m k (by omega)

private lemma forwardSweepAux_eq_of_lt
    (Gp : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (h : ℝ) (p q : Fin d → E) :
    ∀ (m : ℕ) (k : Fin d), k.val < m →
      forwardSweepAux Gp h p m q k = explicitForwardQ Gp h q p k
  | 0, _, hk => by omega
  | m + 1, k, hk => by
      have hkd : k.val < d := k.isLt
      dsimp only [forwardSweepAux]
      split_ifs with hm
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq_val
        · have hne : k ≠ ⟨m, hm⟩ := fun h' ↦ by
            have hv : k.val = m := congrArg Fin.val h'
            omega
          rw [Function.update_of_ne hne, forwardSweepAux_eq_of_lt Gp h p q m k hlt]
        · have hk_eq : k = ⟨m, hm⟩ := Fin.ext heq_val
          subst hk_eq
          dsimp only [explicitForwardQ]
          suffices ∀ n : ℕ, m < n →
              forwardSweepAux Gp h p n q ⟨m, hm⟩ = forwardSweepAux Gp h p (m + 1) q ⟨m, hm⟩ by
            simpa only [forwardSweepAux, hm, ↓reduceDIte, Function.update_self] using
              (this d hm).symm
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt' | heq'
              · conv_lhs => dsimp only [forwardSweepAux]
                split_ifs with hn_lt
                · have hne' : (⟨m, hm⟩ : Fin d) ≠ ⟨n, hn_lt⟩ := fun h' ↦ by
                    have hv : m = n := congrArg Fin.val h'
                    omega
                  rw [Function.update_of_ne hne', ih hlt']
                · exact ih hlt'
              · subst heq'; rfl
      · exact forwardSweepAux_eq_of_lt Gp h p q m k (by omega)

private lemma explicitForwardQ_apply
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (h : ℝ) (q p : Fin d → E) (i : Fin d) :
    explicitForwardQ Gp h q p i =
      q i + (h / 2) • (∑ j : Fin d, Gp j (explicitForwardQ Gp h q p) p) i := by
  have hi_lt : i.val < d := i.isLt
  have hstep : explicitForwardQ Gp h q p i = forwardSweepAux Gp h p (i.val + 1) q i :=
    (forwardSweepAux_eq_of_lt Gp h p q (i.val + 1) i (Nat.lt_succ_self _)).symm
  rw [hstep]
  simp only [forwardSweepAux, hi_lt, ↓reduceDIte]
  have hfin : (⟨i.val, hi_lt⟩ : Fin d) = i := Fin.ext rfl
  rw [hfin, Function.update_self, forwardSweepAux_eq_of_ge Gp h p q i.val i le_rfl]
  have hgp_eq : Gp i (forwardSweepAux Gp h p i.val q) p = Gp i (explicitForwardQ Gp h q p) p :=
    ((hG i).2.2 _ _ p p (fun k hk ↦ forwardSweepAux_eq_of_lt Gp h p q i.val k hk) rfl).1
  rw [hgp_eq, Finset.sum_apply, Finset.sum_eq_single i]
  · intro j _ hji; exact (hG j).1 _ p i hji.symm
  · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

private lemma backwardSweepAux_eq_of_le
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pHalf : Fin d → E) :
    ∀ (r : ℕ) (k : Fin d), k.val + r < d →
      backwardSweepAux Gq GV h qHalf r pHalf k = pHalf k
  | 0, _, _ => rfl
  | r + 1, k, hkr => by
      dsimp only [backwardSweepAux]
      split_ifs with hr
      · have hne : k ≠ ⟨d - 1 - r, by omega⟩ := fun heq ↦ by
          have hv : k.val = d - 1 - r := congrArg Fin.val heq
          omega
        rw [Function.update_of_ne hne,
          backwardSweepAux_eq_of_le Gq GV h qHalf pHalf r k (by omega)]
      · exact backwardSweepAux_eq_of_le Gq GV h qHalf pHalf r k (by omega)

private lemma backwardSweepAux_eq_of_gt
    (Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E))
    (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pHalf : Fin d → E) :
    ∀ (r : ℕ) (k : Fin d), d ≤ k.val + r →
      backwardSweepAux Gq GV h qHalf r pHalf k = explicitBackwardP Gq GV h qHalf pHalf k
  | 0, k, hk => by have := k.isLt; omega
  | r + 1, k, hk => by
      have hkd : k.val < d := k.isLt
      dsimp only [backwardSweepAux]
      split_ifs with hr
      · have hidx_lt : d - 1 - r < d :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hr) zero_lt_one)
        by_cases hle_step : d ≤ k.val + r
        · have hne : k ≠ ⟨d - 1 - r, hidx_lt⟩ := fun h' ↦ by
            have hv : k.val = d - 1 - r := congrArg Fin.val h'
            have hlt_sub : d - 1 - r < k.val := by
              rw [Nat.sub_sub]
              exact Nat.sub_lt_left_of_lt_add (by omega) (by omega)
            exact absurd hv (ne_of_gt hlt_sub)
          rw [Function.update_of_ne hne,
            backwardSweepAux_eq_of_gt Gq GV h qHalf pHalf r k hle_step]
        · have heq_val : d = k.val + r + 1 := by omega
          have hkr_eq : d - 1 - r = k.val := calc
            d - 1 - r = k.val + r + 1 - 1 - r := congrArg (fun x ↦ x - 1 - r) heq_val
            _ = k.val := by omega
          have hk_eq : k = ⟨d - 1 - r, hidx_lt⟩ := Fin.ext hkr_eq.symm
          subst hk_eq
          dsimp only [explicitBackwardP]
          suffices ∀ n : ℕ, r < n → n ≤ d →
              backwardSweepAux Gq GV h qHalf n pHalf ⟨d - 1 - r, hidx_lt⟩ =
                backwardSweepAux Gq GV h qHalf (r + 1) pHalf ⟨d - 1 - r, hidx_lt⟩ by
            simpa only [backwardSweepAux, hr, ↓reduceDIte, Function.update_self] using
              (this d hr le_rfl).symm
          intro n hn hnd
          induction n with
          | zero => omega
          | succ n ih =>
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt' | heq'
              · conv_lhs => dsimp only [backwardSweepAux]
                split_ifs with hn_lt
                · have hne' : (⟨d - 1 - r, hidx_lt⟩ : Fin d) ≠ ⟨d - 1 - n, by omega⟩ := fun h' ↦ by
                    have hv : d - 1 - r = d - 1 - n := congrArg Fin.val h'
                    omega
                  rw [Function.update_of_ne hne', ih hlt' (by omega)]
                · exact ih hlt' (by omega)
              · subst heq'; rfl
      · exact backwardSweepAux_eq_of_gt Gq GV h qHalf pHalf r k (by omega)

private lemma explicitBackwardP_apply
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (qHalf pHalf : Fin d → E) (i : Fin d) :
    explicitBackwardP Gq GV h qHalf pHalf i =
      pHalf i - (h / 2) • (∑ j : Fin d, Gq j qHalf (explicitBackwardP Gq GV h qHalf pHalf) +
        GV qHalf) i := by
  let r : ℕ := d - 1 - i.val
  have hr_lt : r < d := by dsimp [r]; omega
  have hi_eq : (⟨d - 1 - r, by omega⟩ : Fin d) = i := Fin.ext (by dsimp [r]; omega)
  have hstep : explicitBackwardP Gq GV h qHalf pHalf i =
      backwardSweepAux Gq GV h qHalf (r + 1) pHalf i :=
    (backwardSweepAux_eq_of_gt Gq GV h qHalf pHalf (r + 1) i (by dsimp [r]; omega)).symm
  rw [hstep]
  simp only [backwardSweepAux, hr_lt, ↓reduceDIte, hi_eq, Function.update_self]
  rw [backwardSweepAux_eq_of_le Gq GV h qHalf pHalf r i (by dsimp [r]; omega)]
  have hsum_eq : (∑ j : Fin d with i < j,
      Gq j qHalf (backwardSweepAux Gq GV h qHalf r pHalf) i) =
      (∑ j : Fin d, Gq j qHalf (explicitBackwardP Gq GV h qHalf pHalf)) i := by
    rw [Finset.sum_apply, ← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin d ↦ i < j)
      (s₂ := Finset.univ) (Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hgq_eq := ((hG j).2.2 qHalf qHalf _ _ (fun _ _ ↦ rfl)
        (backwardSweepAux_eq_of_gt Gq GV h qHalf pHalf r j (by dsimp [r]; omega))).2
      exact congrFun hgq_eq i
    · intro j _ hj_not
      have hji : j ≤ i :=
        not_lt.mp (fun hij ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩))
      exact (hG j).2.1 _ _ i hji
  rw [hsum_eq, Pi.add_apply, smul_add]
  abel

/-- Unconditional global uniqueness and equivalence of the generalized Störmer–Verlet equations
with the explicit forward-backward sweep for ALL step sizes $h \in \mathbb{R}$. -/
theorem IsHierarchicalGradient.isGeneralizedStormerVerlet_iff_eq_explicitSweep
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z zHalf zPlus : (Fin d → E) × (Fin d → E)) :
    IsGeneralizedStormerVerlet Gp Gq GV h z zHalf zPlus ↔
      zHalf = (explicitForwardQ Gp h z.1 z.2,
        explicitMidP Gq GV h (explicitForwardQ Gp h z.1 z.2) z.2) ∧
      zPlus = explicitSweepStep Gp Gq GV h z := by
  constructor
  · rintro ⟨hqH, hpH, hqP, hpP⟩
    have hqH_eq : zHalf.1 = explicitForwardQ Gp h z.1 z.2 := by
      suffices ∀ (n : ℕ) (hn : n < d),
          zHalf.1 ⟨n, hn⟩ = explicitForwardQ Gp h z.1 z.2 ⟨n, hn⟩ from
        funext fun i ↦ this i.val i.isLt
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro hn
          let i : Fin d := ⟨n, hn⟩
          change zHalf.1 i = explicitForwardQ Gp h z.1 z.2 i
          rw [congrFun hqH i, explicitForwardQ_apply hG h z.1 z.2 i]
          rw [Pi.add_apply, Pi.smul_apply]
          congr 2
          rw [Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji
            have hgp := ((hG i).2.2 zHalf.1 (explicitForwardQ Gp h z.1 z.2) z.2 z.2
              (fun k hk ↦ (ih k.val hk k.isLt).symm) rfl).1
            rw [hgp]
          · rw [(hG j).1 _ z.2 i (Ne.symm hji), (hG j).1 _ z.2 i (Ne.symm hji)]
    have hpH_eq : zHalf.2 = explicitMidP Gq GV h (explicitForwardQ Gp h z.1 z.2) z.2 := by
      rw [hpH, hqH_eq]; rfl
    have hpP_eq : zPlus.2 = explicitBackwardP Gq GV h (explicitForwardQ Gp h z.1 z.2)
        (explicitMidP Gq GV h (explicitForwardQ Gp h z.1 z.2) z.2) := by
      ext i
      have hdesc : ∀ (r : ℕ) (k : Fin d), d - 1 - k.val ≤ r →
          zPlus.2 k = explicitBackwardP Gq GV h (explicitForwardQ Gp h z.1 z.2)
            (explicitMidP Gq GV h (explicitForwardQ Gp h z.1 z.2) z.2) k := by
        intro r
        induction r with
        | zero =>
            intro k hk
            rw [congrFun hpP k, hpH_eq, hqH_eq, explicitBackwardP_apply hG GV h]
            dsimp only [explicitMidP]
            rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply]
            congr 2
            rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hjk : j ≤ k := Fin.le_def.mpr (by omega)
            rw [(hG j).2.1 _ _ k hjk, (hG j).2.1 _ _ k hjk]
        | succ r ih =>
            intro k hk
            rw [congrFun hpP k, hpH_eq, hqH_eq, explicitBackwardP_apply hG GV h]
            dsimp only [explicitMidP]
            rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply]
            congr 2
            rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hkj : k < j
            · have hj_ih := ih j (by have := Fin.lt_def.mp hkj; omega)
              have hgq := ((hG j).2.2 (explicitForwardQ Gp h z.1 z.2)
                (explicitForwardQ Gp h z.1 z.2) zPlus.2 _ (fun _ _ ↦ rfl) hj_ih.symm).2
              rw [← hgq]; rfl
            · have hjk : j ≤ k := not_lt.mp hkj
              rw [(hG j).2.1 _ _ k hjk, (hG j).2.1 _ _ k hjk]
      exact hdesc (d - 1 - i.val) i le_rfl
    have hqP_eq : zPlus.1 = explicitFinalQ Gp h (explicitForwardQ Gp h z.1 z.2)
        (explicitBackwardP Gq GV h (explicitForwardQ Gp h z.1 z.2)
          (explicitMidP Gq GV h (explicitForwardQ Gp h z.1 z.2) z.2)) := by
      rw [hqP, hqH_eq, hpP_eq]; rfl
    exact ⟨Prod.ext hqH_eq hpH_eq, Prod.ext hqP_eq hpP_eq⟩
  · rintro ⟨hzH, hzP⟩
    rw [hzH, hzP]
    refine ⟨?_, rfl, rfl, ?_⟩
    · ext i; exact explicitForwardQ_apply hG h z.1 z.2 i
    · ext i; exact explicitBackwardP_apply hG GV h _ _ i

private lemma foldl_kineticEulerStep_eq
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (h : ℝ) :
    ∀ (l : List (Fin d)) (_hl_nodup : l.Nodup)
      (_hl_sorted : l.Pairwise (· < ·)) (z : (Fin d → E) × (Fin d → E)),
      let z' := l.foldl (fun w i ↦ kineticEulerStep Gp Gq i (h / 2) w) z
      (∀ k : Fin d, k ∉ l → z'.1 k = z.1 k) ∧
      z'.1 = z.1 + (h / 2) • ∑ i ∈ l.toFinset, Gp i z'.1 z.2 ∧
      z'.2 = z.2 - (h / 2) • ∑ i ∈ l.toFinset, Gq i z'.1 z.2 := by
  intro l
  induction l with
  | nil =>
      intro _ _ z
      simp
  | cons a t ih =>
      intro hl_nodup hl_sorted z
      rw [List.nodup_cons] at hl_nodup
      rw [List.pairwise_cons] at hl_sorted
      set z1 := kineticEulerStep Gp Gq a (h / 2) z
      obtain ⟨hrest_out, hrest_q, hrest_p⟩ := ih hl_nodup.2 hl_sorted.2 z1
      set z' := t.foldl (fun w i ↦ kineticEulerStep Gp Gq i (h / 2) w) z1
      have ha_not_t : a ∉ t := hl_nodup.1
      have h_below_a : ∀ k : Fin d, k < a → z'.1 k = z.1 k := fun k hka ↦ by
        have hk_not_t : k ∉ t := fun hkt ↦ lt_asymm hka (hl_sorted.1 k hkt)
        rw [hrest_out k hk_not_t, (hG.kineticEulerStep_invariant a (h / 2) z).1 k (ne_of_lt hka)]
      have h_p_above_a : ∀ j ∈ t, z1.2 j = z.2 j := fun j hjt ↦
        (hG.kineticEulerStep_invariant a (h / 2) z).2 j (le_of_lt (hl_sorted.1 j hjt))
      have hgp_a : Gp a z.1 z.2 = Gp a z'.1 z.2 :=
        ((hG a).2.2 z'.1 z.1 z.2 z.2 (fun k hk ↦ (h_below_a k hk).symm) rfl).1
      have hgq_a : Gq a z.1 z.2 = Gq a z'.1 z.2 :=
        ((hG a).2.2 z'.1 z.1 z.2 z.2 (fun k hk ↦ (h_below_a k hk).symm) rfl).2
      have hgp_sum : ∑ i ∈ t.toFinset, Gp i z'.1 z1.2 = ∑ i ∈ t.toFinset, Gp i z'.1 z.2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit : i ∈ t := List.mem_toFinset.mp hi
        exact ((hG i).2.2 z'.1 z'.1 z.2 z1.2 (fun _ _ ↦ rfl) (h_p_above_a i hit)).1
      have hgq_sum : ∑ i ∈ t.toFinset, Gq i z'.1 z1.2 = ∑ i ∈ t.toFinset, Gq i z'.1 z.2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit : i ∈ t := List.mem_toFinset.mp hi
        exact ((hG i).2.2 z'.1 z'.1 z.2 z1.2 (fun _ _ ↦ rfl) (h_p_above_a i hit)).2
      rw [List.foldl_cons]
      change (∀ k, k ∉ a :: t → z'.1 k = z.1 k) ∧
        z'.1 = z.1 + (h / 2) • ∑ i ∈ (a :: t).toFinset, Gp i z'.1 z.2 ∧
        z'.2 = z.2 - (h / 2) • ∑ i ∈ (a :: t).toFinset, Gq i z'.1 z.2
      refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
      · simp only [List.mem_cons, not_or] at hk
        rw [hrest_out k hk.2, (hG.kineticEulerStep_invariant a (h / 2) z).1 k hk.1]
      · conv_lhs => rw [hrest_q, hgp_sum]
        dsimp only [z1]
        rw [kineticEulerStep_fst, hgp_a, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr ha_not_t), smul_add]
        abel
      · conv_lhs => rw [hrest_p, hgq_sum]
        dsimp only [z1]
        rw [kineticEulerStep_snd, hgq_a, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr ha_not_t), sub_eq_add_neg, sub_eq_add_neg,
          sub_eq_add_neg, smul_add]
        abel

private lemma foldr_kineticEulerStep_eq
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (h : ℝ) :
    ∀ (l : List (Fin d)) (_hl_nodup : l.Nodup)
      (_hl_sorted : l.Pairwise (· < ·)) (z : (Fin d → E) × (Fin d → E)),
      let z' := l.foldr (fun i w ↦ kineticEulerStep Gp Gq i (h / 2) w) z
      z'.1 = z.1 + (h / 2) • ∑ i ∈ l.toFinset, Gp i z.1 z'.2 ∧
      z'.2 = z.2 - (h / 2) • ∑ i ∈ l.toFinset, Gq i z.1 z'.2 := by
  intro l
  induction l with
  | nil =>
      intro _ _ z
      simp
  | cons a t ih =>
      intro hl_nodup hl_sorted z
      rw [List.nodup_cons] at hl_nodup
      rw [List.pairwise_cons] at hl_sorted
      set z1 := t.foldr (fun i w ↦ kineticEulerStep Gp Gq i (h / 2) w) z
      obtain ⟨hrest_q, hrest_p⟩ := ih hl_nodup.2 hl_sorted.2 z
      set z' := kineticEulerStep Gp Gq a (h / 2) z1
      have ha_not_t : a ∉ t := hl_nodup.1
      have hza_p : z'.2 a = z1.2 a :=
        (hG.kineticEulerStep_invariant a (h / 2) z1).2 a le_rfl
      have h_above_a : ∀ j ∈ t, z'.2 j = z1.2 j := fun j hjt ↦
        (hG.kineticEulerStep_invariant a (h / 2) z1).2 j (le_of_lt (hl_sorted.1 j hjt))
      have h_q_below_a : ∀ k : Fin d, k < a → z1.1 k = z.1 k := fun k hka ↦ by
        have hz1q : z1.1 = z.1 + (h / 2) • ∑ i ∈ t.toFinset, Gp i z.1 z1.2 := hrest_q
        rw [hz1q, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_eq_zero,
          smul_zero, add_zero]
        intro j hj
        have hjt : j ∈ t := List.mem_toFinset.mp hj
        exact (hG j).1 _ _ k (ne_of_lt (lt_trans hka (hl_sorted.1 j hjt)))
      have hgp_a : Gp a z1.1 z1.2 = Gp a z.1 z'.2 :=
        ((hG a).2.2 z.1 z1.1 z'.2 z1.2 (fun k hk ↦ h_q_below_a k hk) hza_p.symm).1
      have hgq_a : Gq a z1.1 z1.2 = Gq a z.1 z'.2 :=
        ((hG a).2.2 z.1 z1.1 z'.2 z1.2 (fun k hk ↦ h_q_below_a k hk) hza_p.symm).2
      have hgp_sum : ∑ i ∈ t.toFinset, Gp i z.1 z1.2 = ∑ i ∈ t.toFinset, Gp i z.1 z'.2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit : i ∈ t := List.mem_toFinset.mp hi
        exact ((hG i).2.2 z.1 z.1 z'.2 z1.2 (fun _ _ ↦ rfl) (h_above_a i hit).symm).1
      have hgq_sum : ∑ i ∈ t.toFinset, Gq i z.1 z1.2 = ∑ i ∈ t.toFinset, Gq i z.1 z'.2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit : i ∈ t := List.mem_toFinset.mp hi
        exact ((hG i).2.2 z.1 z.1 z'.2 z1.2 (fun _ _ ↦ rfl) (h_above_a i hit).symm).2
      rw [List.foldr_cons]
      change z'.1 = _ ∧ z'.2 = _
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [kineticEulerStep_fst, hgp_a, hrest_q, hgp_sum]
        rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr ha_not_t), smul_add]
        abel
      · conv_lhs => rw [kineticEulerStep_snd, hgq_a, hrest_p, hgq_sum]
        rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr ha_not_t),
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, smul_add]
        abel

/-- Exact identity between the palindromic $(2 d + 1)$-stage composition
`hierarchicalSplittingStep` and the explicit forward-backward sweep `explicitSweepStep`
for all $h \in \mathbb{R}$. -/
theorem IsHierarchicalGradient.hierarchicalSplittingStep_eq_explicitSweep
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    hierarchicalSplittingStep Gp Gq GV h z = explicitSweepStep Gp Gq GV h z := by
  have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
  have hsorted : (List.finRange d).Pairwise (· < ·) := List.pairwise_lt_finRange d
  have htoFinset : (List.finRange d).toFinset = Finset.univ := List.toFinset_finRange d
  set zFwd := forwardHalfKineticStep Gp Gq h z
  set zMid := potentialKickStep GV h zFwd
  set zPlus := backwardHalfKineticStep Gp Gq h zMid
  obtain ⟨_, hfwd_q, hfwd_p⟩ :=
    foldl_kineticEulerStep_eq hG h (List.finRange d) hnodup hsorted z
  obtain ⟨hbwd_q, hbwd_p⟩ :=
    foldr_kineticEulerStep_eq hG h (List.finRange d) hnodup hsorted zMid
  change zFwd.1 = _ at hfwd_q
  change zFwd.2 = _ at hfwd_p
  change zPlus.1 = _ at hbwd_q
  change zPlus.2 = _ at hbwd_p
  rw [htoFinset] at hfwd_q hfwd_p hbwd_q hbwd_p
  set zHalf : (Fin d → E) × (Fin d → E) :=
    (zFwd.1, z.2 - (h / 2) • (∑ i : Fin d, Gq i zFwd.1 z.2 + GV zFwd.1))
  have hsv : IsGeneralizedStormerVerlet Gp Gq GV h z zHalf zPlus := by
    refine ⟨hfwd_q, rfl, ?_, ?_⟩
    · dsimp only [zHalf, zMid, potentialKickStep_fst] at hbwd_q ⊢; exact hbwd_q
    · dsimp only [zHalf, zMid, potentialKickStep_fst, potentialKickStep_snd] at hbwd_p ⊢
      conv_lhs => rw [hbwd_p, hfwd_p]
      rw [show (List.finRange d).foldl (fun w i ↦ kineticEulerStep Gp Gq i (h / 2) w) z = zFwd
        from rfl,
        show (List.finRange d).foldr (fun i w ↦ kineticEulerStep Gp Gq i (h / 2) w)
          (potentialKickStep GV h zFwd) = zPlus from rfl]
      rw [smul_add]
      have hhalf : h • GV zFwd.1 = (h / 2) • GV zFwd.1 + (h / 2) • GV zFwd.1 := by
        rw [← add_smul]; ring_nf
      rw [hhalf, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, smul_add]
      abel
  exact ((hG.isGeneralizedStormerVerlet_iff_eq_explicitSweep GV h z zHalf zPlus).mp hsv).2

/-- Every step of `hierarchicalSplittingStep` solves the generalized Störmer–Verlet system. -/
theorem IsHierarchicalGradient.hierarchicalSplittingStep_isGeneralizedStormerVerlet
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    let qHalf := explicitForwardQ Gp h z.1 z.2
    IsGeneralizedStormerVerlet Gp Gq GV h z (qHalf, explicitMidP Gq GV h qHalf z.2)
      (hierarchicalSplittingStep Gp Gq GV h z) := by
  dsimp only
  rw [hG.hierarchicalSplittingStep_eq_explicitSweep]
  exact (hG.isGeneralizedStormerVerlet_iff_eq_explicitSweep GV h z _ _).mpr ⟨rfl, rfl⟩

/-- Exact time-symmetry $\Phi^{\mathrm{hier}}_{-h} \circ \Phi^{\mathrm{hier}}_h = \mathrm{id}$
for all $h \in \mathbb{R}$. -/
theorem IsHierarchicalGradient.hierarchicalSplittingStep_neg_comp
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (hG : IsHierarchicalGradient Gp Gq) (GV : (Fin d → E) → (Fin d → E))
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    hierarchicalSplittingStep Gp Gq GV (-h) (hierarchicalSplittingStep Gp Gq GV h z) = z := by
  have hfwd_inv : ∀ (l : List (Fin d)) (w : (Fin d → E) × (Fin d → E)),
      l.foldr (fun i u ↦ kineticEulerStep Gp Gq i (-(h / 2)) u)
        (l.foldl (fun u i ↦ kineticEulerStep Gp Gq i (h / 2) u) w) = w := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons a t ih =>
        intro w
        rw [List.foldl_cons, List.foldr_cons, ih, hG.kineticEulerStep_neg_apply]
  have hbwd_inv : ∀ (l : List (Fin d)) (w : (Fin d → E) × (Fin d → E)),
      l.foldl (fun u i ↦ kineticEulerStep Gp Gq i (-(h / 2)) u)
        (l.foldr (fun i u ↦ kineticEulerStep Gp Gq i (h / 2) u) w) = w := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons a t ih =>
        intro w
        rw [List.foldr_cons, List.foldl_cons, hG.kineticEulerStep_neg_apply, ih]
  dsimp only [hierarchicalSplittingStep, forwardHalfKineticStep, backwardHalfKineticStep]
  rw [neg_div, hbwd_inv, potentialKickStep_neg_apply, hfwd_inv]

/-- Exact momentum-flip reversibility
$R \circ \Phi^{\mathrm{hier}}_h \circ R = \Phi^{\mathrm{hier}}_{-h}$
under $R(q, p) = (q, -p)$ whenever kinetic velocities are odd in $p$ and kinetic forces are
even in $p$. -/
theorem IsHierarchicalGradient.hierarchicalSplittingStep_momentum_reversibility
    {Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)}
    (GV : (Fin d → E) → (Fin d → E))
    (hGp_odd : ∀ (i : Fin d) (q p : Fin d → E), Gp i q (-p) = -Gp i q p)
    (hGq_even : ∀ (i : Fin d) (q p : Fin d → E), Gq i q (-p) = Gq i q p)
    (h : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    let R : (Fin d → E) × (Fin d → E) → (Fin d → E) × (Fin d → E) := fun w ↦ (w.1, -w.2)
    R (hierarchicalSplittingStep Gp Gq GV h (R z)) =
      hierarchicalSplittingStep Gp Gq GV (-h) z := by
  dsimp only
  have hneg_invol : ∀ w : (Fin d → E) × (Fin d → E), (w.1, -(-w.2)) = w := fun w ↦ by
    ext <;> simp
  have hkin : ∀ (i : Fin d) (τ : ℝ) (w : (Fin d → E) × (Fin d → E)),
      (fun u : (Fin d → E) × (Fin d → E) ↦ (u.1, -u.2))
        (kineticEulerStep Gp Gq i τ (w.1, -w.2)) = kineticEulerStep Gp Gq i (-τ) w := by
    intro i τ w
    ext k
    · simp only [kineticEulerStep_fst, hGp_odd, Pi.add_apply, neg_smul, smul_neg]
    · simp only [kineticEulerStep_snd, hGq_even, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, neg_smul, sub_eq_add_neg]
      abel
  have hkin' : ∀ (i : Fin d) (τ : ℝ) (w : (Fin d → E) × (Fin d → E)),
      kineticEulerStep Gp Gq i τ (w.1, -w.2) =
        ((kineticEulerStep Gp Gq i (-τ) w).1, -(kineticEulerStep Gp Gq i (-τ) w).2) := by
    intro i τ w
    rw [← hkin i τ w]
    dsimp only
    rw [hneg_invol]
  have hpot : ∀ (τ : ℝ) (w : (Fin d → E) × (Fin d → E)),
      (fun u : (Fin d → E) × (Fin d → E) ↦ (u.1, -u.2))
        (potentialKickStep GV τ (w.1, -w.2)) = potentialKickStep GV (-τ) w := by
    intro τ w
    ext k <;> simp [potentialKickStep_snd, sub_eq_add_neg]; abel
  have hpot' : ∀ (τ : ℝ) (w : (Fin d → E) × (Fin d → E)),
      potentialKickStep GV τ (w.1, -w.2) =
        ((potentialKickStep GV (-τ) w).1, -(potentialKickStep GV (-τ) w).2) := by
    intro τ w
    ext k <;> simp [potentialKickStep_snd, sub_eq_add_neg]; abel
  have hfoldl : ∀ (l : List (Fin d)) (w : (Fin d → E) × (Fin d → E)),
      l.foldl (fun u i ↦ kineticEulerStep Gp Gq i (h / 2) u) (w.1, -w.2) =
      ((l.foldl (fun u i ↦ kineticEulerStep Gp Gq i (-(h / 2)) u) w).1,
        -(l.foldl (fun u i ↦ kineticEulerStep Gp Gq i (-(h / 2)) u) w).2) := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons a t ih =>
        intro w
        rw [List.foldl_cons, List.foldl_cons, hkin' a (h / 2) w, ih]
  have hfoldr : ∀ (l : List (Fin d)) (w : (Fin d → E) × (Fin d → E)),
      (fun u : (Fin d → E) × (Fin d → E) ↦ (u.1, -u.2))
        (l.foldr (fun i u ↦ kineticEulerStep Gp Gq i (h / 2) u) (w.1, -w.2)) =
      l.foldr (fun i u ↦ kineticEulerStep Gp Gq i (-(h / 2)) u) w := by
    intro l
    induction l with
    | nil => intro w; simp
    | cons a t ih =>
        intro w
        rw [List.foldr_cons, List.foldr_cons, ← ih w]
        set r := t.foldr (fun i u ↦ kineticEulerStep Gp Gq i (h / 2) u) (w.1, -w.2)
        have hstep := hkin a (h / 2) (r.1, -r.2)
        simpa only [hneg_invol r] using hstep
  dsimp only [hierarchicalSplittingStep, forwardHalfKineticStep, backwardHalfKineticStep]
  rw [neg_div, hfoldl, hpot']
  exact hfoldr _ _

end Equivalence

/-! ### 4. Fréchet Symplecticity on Inner-Product Block Phase Spaces and Witnesses -/

section SymplecticLp
open scoped InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}

/-- Lifted $i$-th kinetic Euler sub-step on the Hilbert/inner-product block phase space
`(WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))`. -/
noncomputable def kineticEulerStepLp
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F))
    (i : Fin d) (τ : ℝ)
    (z : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) :
    (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) :=
  let w := kineticEulerStep Gp Gq i τ (z.1.ofLp, z.2.ofLp)
  (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2)

/-- Lifted potential kick sub-step on `(WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))`. -/
noncomputable def potentialKickStepLp (GV : (Fin d → F) → (Fin d → F)) (τ : ℝ)
    (z : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) :
    (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) :=
  let w := potentialKickStep GV τ (z.1.ofLp, z.2.ofLp)
  (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2)

/-- Lifted palindromic $(2 d + 1)$-stage hierarchical splitting step on
`(WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))`. -/
noncomputable def hierarchicalSplittingStepLp
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F))
    (GV : (Fin d → F) → (Fin d → F)) (h : ℝ)
    (z : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) :
    (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) :=
  let w := hierarchicalSplittingStep Gp Gq GV h (z.1.ofLp, z.2.ofLp)
  (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2)

/-- Fréchet symplecticity of each hierarchical kinetic Euler sub-step `kineticEulerStepLp` when
the block gradients are Fréchet differentiable with Schwarz-symmetric mixed partials and
orthogonal coordinate/momentum index supports. -/
theorem isSymplecticFDerivAt_kineticEulerStepLp
    {Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F)}
    {i : Fin d}
    {z : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))}
    {DGp DGq : ((WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) →L[ℝ] WithLp 2 (Fin d → F)}
    (hDGp : HasFDerivAt (fun w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
      WithLp.toLp 2 (Gp i w.1.ofLp w.2.ofLp)) DGp z)
    (hDGq : HasFDerivAt (fun w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
      WithLp.toLp 2 (Gq i w.1.ofLp w.2.ofLp)) DGq z)
    (hGp_supp : ∀ (u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) (k : Fin d),
      k ≠ i → (DGp u).ofLp k = 0)
    (hGq_supp : ∀ (v : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))),
      (DGq v).ofLp i = 0)
    (h_schwarz : ∀ u v : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)),
      ⟪DGp u, v.2⟫_ℝ - ⟪u.1, DGq v⟫_ℝ = ⟪DGp v, u.2⟫_ℝ - ⟪v.1, DGq u⟫_ℝ)
    (τ : ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt (kineticEulerStepLp Gp Gq i τ) z := by
  let L : ((WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) →L[ℝ]
      ((WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) :=
    (ContinuousLinearMap.fst ℝ _ _ + τ • DGp).prod
      (ContinuousLinearMap.snd ℝ _ _ - τ • DGq)
  have hL : HasFDerivAt (kineticEulerStepLp Gp Gq i τ) L z := by
    have h1 : HasFDerivAt
        (fun w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
          w.1 + τ • WithLp.toLp 2 (Gp i w.1.ofLp w.2.ofLp))
        (ContinuousLinearMap.fst ℝ _ _ + τ • DGp) z :=
      hasFDerivAt_fst.add (hDGp.const_smul τ)
    have h2 : HasFDerivAt
        (fun w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
          w.2 - τ • WithLp.toLp 2 (Gq i w.1.ofLp w.2.ofLp))
        (ContinuousLinearMap.snd ℝ _ _ - τ • DGq) z :=
      hasFDerivAt_snd.sub (hDGq.const_smul τ)
    exact h1.prodMk h2
  refine ⟨L, hL, fun u v ↦ ?_⟩
  have horth : ∀ a b : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)),
      ⟪DGp a, DGq b⟫_ℝ = 0 := fun a b ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_zero]
    intro k _
    by_cases hki : k = i
    · subst hki; simp [hGq_supp b]
    · simp [hGp_supp a k hki]
  have hlin1 : ⟪u.1 + τ • DGp u, v.2 - τ • DGq v⟫_ℝ =
      ⟪u.1, v.2⟫_ℝ + τ * (⟪DGp u, v.2⟫_ℝ - ⟪u.1, DGq v⟫_ℝ) - τ ^ 2 * ⟪DGp u, DGq v⟫_ℝ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hlin2 : ⟪v.1 + τ • DGp v, u.2 - τ • DGq u⟫_ℝ =
      ⟪v.1, u.2⟫_ℝ + τ * (⟪DGp v, u.2⟫_ℝ - ⟪v.1, DGq u⟫_ℝ) - τ ^ 2 * ⟪DGp v, DGq u⟫_ℝ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [SeparableSplitting.pairingSymplecticForm_apply, L, ContinuousLinearMap.prod_apply,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hlin1, hlin2, horth u v, horth v u]
  linear_combination τ * h_schwarz u v

/-- Fréchet symplecticity of `potentialKickStepLp` when the potential gradient is Fréchet
differentiable with self-adjoint derivative. -/
theorem isSymplecticFDerivAt_potentialKickStepLp
    {GV : (Fin d → F) → (Fin d → F)}
    {z : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))}
    {DGV : WithLp 2 (Fin d → F) →L[ℝ] WithLp 2 (Fin d → F)}
    (hDGV : HasFDerivAt (fun q : WithLp 2 (Fin d → F) ↦ WithLp.toLp 2 (GV q.ofLp)) DGV z.1)
    (h_selfadj : ∀ u v : WithLp 2 (Fin d → F), ⟪DGV u, v⟫_ℝ = ⟪u, DGV v⟫_ℝ)
    (τ : ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt (potentialKickStepLp GV τ) z := by
  let L : ((WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) →L[ℝ]
      ((WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - τ • DGV.comp (ContinuousLinearMap.fst ℝ _ _))
  have hL : HasFDerivAt (potentialKickStepLp GV τ) L z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub ((hDGV.comp z hasFDerivAt_fst).const_smul τ))
  refine ⟨L, hL, fun u v ↦ ?_⟩
  simp only [SeparableSplitting.pairingSymplecticForm_apply, L, ContinuousLinearMap.prod_apply,
    sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.comp_apply, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm (DGV u.1) v.1]
  linear_combination τ * h_selfadj u.1 v.1

/-- Global Fréchet symplecticity of `hierarchicalSplittingStepLp` whenever every kinetic
sub-step and the potential kick step are everywhere Fréchet symplectic. -/
theorem isSymplecticFDerivAt_hierarchicalSplittingStepLp
    {Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F)}
    {GV : (Fin d → F) → (Fin d → F)}
    (hkin : ∀ (i : Fin d) (τ : ℝ) (w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))),
      SeparableSplitting.IsSymplecticFDerivAt (kineticEulerStepLp Gp Gq i τ) w)
    (hpot : ∀ (τ : ℝ) (w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))),
      SeparableSplitting.IsSymplecticFDerivAt (potentialKickStepLp GV τ) w)
    (h : ℝ) (z : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))) :
    SeparableSplitting.IsSymplecticFDerivAt (hierarchicalSplittingStepLp Gp Gq GV h) z := by
  have hfoldl : ∀ (l : List (Fin d)) (w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))),
      SeparableSplitting.IsSymplecticFDerivAt
        (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
          (let r := l.foldl (fun acc i ↦ kineticEulerStep Gp Gq i (h / 2) acc)
              (u.1.ofLp, u.2.ofLp);
            (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2))) w := by
    intro l
    induction l with
    | nil => intro w; exact SeparableSplitting.isSymplecticFDerivAt_id w
    | cons a t ih =>
        intro w
        have hcomp :
            (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
              (let r := (a :: t).foldl (fun acc i ↦ kineticEulerStep Gp Gq i (h / 2) acc)
                  (u.1.ofLp, u.2.ofLp);
                (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2))) =
            (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
              (let r := t.foldl (fun acc i ↦ kineticEulerStep Gp Gq i (h / 2) acc)
                  (u.1.ofLp, u.2.ofLp);
                (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2))) ∘
            kineticEulerStepLp Gp Gq a (h / 2) := rfl
        rw [hcomp]
        exact (ih _).comp (hkin a (h / 2) w)
  have hfoldr : ∀ (l : List (Fin d)) (w : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))),
      SeparableSplitting.IsSymplecticFDerivAt
        (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
          (let r := l.foldr (fun i acc ↦ kineticEulerStep Gp Gq i (h / 2) acc)
              (u.1.ofLp, u.2.ofLp);
            (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2))) w := by
    intro l
    induction l with
    | nil => intro w; exact SeparableSplitting.isSymplecticFDerivAt_id w
    | cons a t ih =>
        intro w
        have hcomp :
            (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
              (let r := (a :: t).foldr (fun i acc ↦ kineticEulerStep Gp Gq i (h / 2) acc)
                  (u.1.ofLp, u.2.ofLp);
                (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2))) =
            kineticEulerStepLp Gp Gq a (h / 2) ∘
            (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
              (let r := t.foldr (fun i acc ↦ kineticEulerStep Gp Gq i (h / 2) acc)
                  (u.1.ofLp, u.2.ofLp);
                (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2))) := rfl
        rw [hcomp]
        exact (hkin a (h / 2) _).comp (ih w)
  have hfull : hierarchicalSplittingStepLp Gp Gq GV h =
      (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
        (let r := (List.finRange d).foldr (fun i acc ↦ kineticEulerStep Gp Gq i (h / 2) acc)
            (u.1.ofLp, u.2.ofLp);
          (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2))) ∘
      (potentialKickStepLp GV h ∘
      (fun u : (WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F)) ↦
        (let r := (List.finRange d).foldl (fun acc i ↦ kineticEulerStep Gp Gq i (h / 2) acc)
            (u.1.ofLp, u.2.ofLp);
          (WithLp.toLp 2 r.1, WithLp.toLp 2 r.2)))) := rfl
  rw [hfull]
  exact (hfoldr _ _).comp ((hpot h _).comp (hfoldl _ z))

end SymplecticLp

section Witnesses

/-- Sharpness witness for strict hierarchy: at $d = 1$, $E = \mathbb{R}$ for the non-hierarchical
bilinear Hamiltonian $H(q, p) = q p$ ($\nabla_p H(q, p) = q$, $\nabla_q H(q, p) = p$), the
generalized Störmer–Verlet relation at $h = 2$ has no solution whenever $q_0 \ne 0$. -/
theorem not_exists_stormerVerlet_bilinear_at_two {q₀ : ℝ} (hq₀ : q₀ ≠ 0) (p₀ : ℝ) :
    ¬ ∃ zHalf zPlus : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      IsGeneralizedStormerVerlet
        (fun _ q _ ↦ q) (fun _ _ p ↦ p) (fun _ ↦ (0 : Fin 1 → ℝ))
        2 (fun _ ↦ q₀, fun _ ↦ p₀) zHalf zPlus := by
  rintro ⟨zHalf, zPlus, hqH, _, _, _⟩
  have h0 := congrFun hqH 0
  simp only [Pi.add_apply, Pi.smul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, smul_eq_mul] at h0
  norm_num at h0
  exact hq₀ h0

/-- Non-vacuity witness on a genuinely curved non-separable $2$-level Hamiltonian
$H(q, p) = \frac{1}{2} p_0^2 + \frac{1}{2}(1 + q_0^2) p_1^2 + \frac{1}{2} q_1^2$ on
$(\mathrm{Fin}\ 2 \to \mathbb{R})^2$: verifies `IsHierarchicalGradient`, exact time-symmetry,
and non-trivial cross-level coupling in `hierarchicalSplittingStep`. -/
theorem nonlinear_twoLevel_hierarchical_witness :
    let Gp : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i q p ↦
      match i with
      | ⟨0, _⟩ => ![p 0, 0]
      | ⟨1, _⟩ => ![0, (1 + q 0 ^ 2) * p 1]
    let Gq : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i q p ↦
      match i with
      | ⟨0, _⟩ => ![0, 0]
      | ⟨1, _⟩ => ![q 0 * p 1 ^ 2, 0]
    let GV : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q ↦ ![0, q 1]
    IsHierarchicalGradient Gp Gq ∧
      (∀ (h : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)),
        hierarchicalSplittingStep Gp Gq GV (-h) (hierarchicalSplittingStep Gp Gq GV h z) = z) ∧
      (hierarchicalSplittingStep Gp Gq GV 2 (![1, 0], ![0, 1])).2 0 = -10 := by
  intro Gp Gq GV
  have hG : IsHierarchicalGradient Gp Gq := by
    intro i; fin_cases i
    · refine ⟨fun q p k hk ↦ ?_, fun q p k _ ↦ ?_, fun q q' p p' _ hp ↦ ?_⟩
      · fin_cases k
        · exact absurd rfl hk
        · rfl
      · fin_cases k <;> rfl
      · have hp0 : p' 0 = p 0 := hp
        exact ⟨by simp [Gp, hp0], rfl⟩
    · refine ⟨fun q p k hk ↦ ?_, fun q p k hk ↦ ?_, fun q q' p p' hq hp ↦ ?_⟩
      · fin_cases k
        · rfl
        · exact absurd rfl hk
      · fin_cases k
        · exact absurd hk (by decide)
        · rfl
      · have hq0 : q' 0 = q 0 := hq 0 (by decide)
        have hp1 : p' 1 = p 1 := hp
        exact ⟨by simp [Gp, hq0, hp1], by simp [Gq, hq0, hp1]⟩
  refine ⟨hG, fun h z ↦ hG.hierarchicalSplittingStep_neg_comp GV h z, ?_⟩
  rw [hG.hierarchicalSplittingStep_eq_explicitSweep]
  simp [explicitSweepStep, explicitForwardQ, forwardSweepAux, explicitMidP,
    explicitBackwardP, backwardSweepAux, explicitFinalQ, Gp, Gq, GV,
    Finset.sum_filter, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  norm_num

end Witnesses

end HierarchicalSplitting
