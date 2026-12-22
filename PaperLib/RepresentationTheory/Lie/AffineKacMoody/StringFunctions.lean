module

public import PaperLib.RepresentationTheory.Lie.AffineKacMoody.Basic
public import PaperLib.RepresentationTheory.Lie.AffineKacMoody.Lattice
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove

/-!
# Untwisted Affine Kac–Moody Theta Functions, Weyl–Kac Sums, and String Functions

This module develops the analytic and representation-theoretic foundations of untwisted affine
Kac–Moody theta functions, Weyl–Kac alternating sums, and Kac–Peterson string functions under
standard Lean axioms:

* `PaperLib.AffineKacMoody.coweightPairingComplex`, `PaperLib.AffineKacMoody.affineThetaFunction`:
  complexified simple-coroot pairing and level-$m$ affine lattice theta functions
  $\Theta_{\mu, m}(\tau, \eta)$ over `longRootSublattice b`, with proved absolute summability
  (`summable_affineThetaFunction_term`), lattice-translation and Weyl-group invariance, entire
  holomorphicity along complex lines (`differentiable_affineThetaFunction_line`), and Fourier
  orthogonality on the unit cube $[0, 1]^r$
  (`integral_affineThetaFunction_mul_exp_neg_coweightPairingComplex`).
* `PaperLib.AffineKacMoody.weylKacAlternatingSum`, `PaperLib.AffineKacMoody.weylKacDenominator`,
  `PaperLib.AffineKacMoody.weylKacNumerator`: Weyl–Kac alternating theta sums, Weyl alternation,
  reflection-wall vanishing, entire holomorphicity along complex lines, the affine alcove
  uniqueness lemma (`eq_one_and_zero_of_weylGroup_smul_weylVector_add_dualCoxeterNumber`),
  nonvanishing of the Weyl–Kac denominator (`exists_weylKacDenominator_ne_zero`), linear
  independence of level-$k$ theta functions (`affineThetaFunction_linearIndependent`), and
  cancellation of `weylKacDenominator` in theta-function linear combinations.
* `PaperLib.AffineKacMoody.WeightLatticeModScaledLongRoot`,
  `PaperLib.AffineKacMoody.weightModLongRootPairingChar`,
  `PaperLib.AffineKacMoody.IsStringFunctionFamily`, `PaperLib.AffineKacMoody.stringFunction`:
  the finite quotient $P_{\mathrm{wt}} / k M_{\mathrm{long}}$, its Fourier pairing character, the
  characterization of Kac–Peterson string-function families, the general uniqueness theorem
  (`IsStringFunctionFamily.unique`), characterization of the canonical `stringFunction`
  (`stringFunction_eq_of_isStringFunctionFamily`), and boundary/sharpness lemmas.

## References

* Peter Bouwknegt, Shane Chern, Bolin Han, *q-Identities for parafermion theories*,
  arXiv:2403.03464 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Function Complex UpperHalfPlane MeasureTheory
open scoped Pointwise Topology

namespace PaperLib.AffineKacMoody

/-! ### 1. Complexified Pairing and Affine Lattice Theta Functions -/

section CoweightPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- Complexified simple-coroot pairing $\langle x, \eta \rangle_{\mathbb{C}} =
\sum_{i \in b.\mathrm{support}} \eta_i \langle x, \alpha_i^\vee \rangle$ for $x \in M$ and
$\eta : b.\mathrm{support} \to \mathbb{C}$. -/
def coweightPairingComplex (x : M) (η : b.support → ℂ) : ℂ :=
  ∑ i : b.support, η i * ((P.coroot' i x : ℚ) : ℂ)

lemma coweightPairingComplex_def (x : M) (η : b.support → ℂ) :
    coweightPairingComplex b x η = ∑ i : b.support, η i * ((P.coroot' i x : ℚ) : ℂ) := by rfl

@[simp]
lemma coweightPairingComplex_zero_right (x : M) :
    coweightPairingComplex b x 0 = 0 := by
  simp [coweightPairingComplex]

lemma coweightPairingComplex_add_left (x y : M) (η : b.support → ℂ) :
    coweightPairingComplex b (x + y) η =
      coweightPairingComplex b x η + coweightPairingComplex b y η := by
  simp only [coweightPairingComplex, map_add, Rat.cast_add, mul_add, Finset.sum_add_distrib]

lemma coweightPairingComplex_sub_left (x y : M) (η : b.support → ℂ) :
    coweightPairingComplex b (x - y) η =
      coweightPairingComplex b x η - coweightPairingComplex b y η := by
  simp only [coweightPairingComplex, map_sub, Rat.cast_sub, mul_sub, Finset.sum_sub_distrib]

lemma coweightPairingComplex_zsmul_left (m : ℤ) (x : M) (η : b.support → ℂ) :
    coweightPairingComplex b (m • x) η = (m : ℂ) * coweightPairingComplex b x η := by
  simp only [coweightPairingComplex, map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma coweightPairingComplex_add_right (x : M) (η₁ η₂ : b.support → ℂ) :
    coweightPairingComplex b x (η₁ + η₂) =
      coweightPairingComplex b x η₁ + coweightPairingComplex b x η₂ := by
  simp only [coweightPairingComplex, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma coweightPairingComplex_smul_right (x : M) (t : ℂ) (η : b.support → ℂ) :
    coweightPairingComplex b x (t • η) = t * coweightPairingComplex b x η := by
  simp only [coweightPairingComplex, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end CoweightPairing

section AffineTheta

variable {ι M N : Type*} [Fintype ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- The classical level-$m$ affine lattice theta function
$$\Theta_{\mu, m}(\tau, \eta) = \sum_{\gamma \in M_{\mathrm{long}}}
  \exp\!\left(\frac{\pi i \tau}{m} (\mu + m\gamma \mid \mu + m\gamma)
  + 2\pi i \langle \mu + m\gamma, \eta \rangle_{\mathbb{C}}\right).$$ -/
def affineThetaFunction (m : ℤ) (μ : M) (τ : UpperHalfPlane) (η : b.support → ℂ) : ℂ :=
  ∑' γ : longRootSublattice b,
    Complex.exp
      ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
          ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℂ) +
        (2 * Real.pi * Complex.I) * coweightPairingComplex b (μ + m • (γ : M)) η)

lemma affineThetaFunction_def (m : ℤ) (μ : M) (τ : UpperHalfPlane) (η : b.support → ℂ) :
    affineThetaFunction b m μ τ η =
      ∑' γ : longRootSublattice b,
        Complex.exp
          ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
              ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℂ) +
            (2 * Real.pi * Complex.I) * coweightPairingComplex b (μ + m • (γ : M)) η) := by rfl

private lemma summable_pi_prod_fin_int :
    ∀ {n : ℕ} (f : Fin n → ℤ → ℝ),
      (∀ i, Summable (f i)) → (∀ i k, 0 ≤ f i k) →
      Summable (fun z : Fin n → ℤ ↦ ∏ i : Fin n, f i (z i))
  | 0, _, _, _ => Summable.of_finite
  | n + 1, f, hf, hnn => by
    have ih : Summable (fun z : Fin n → ℤ ↦ ∏ i : Fin n, f i.succ (z i)) :=
      summable_pi_prod_fin_int (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (fun i k ↦ hnn i.succ k)
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
      (hf 0).mul_of_nonneg ih (fun k ↦ hnn 0 k) (fun z ↦ Finset.prod_nonneg fun i _ ↦ hnn _ _)
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      { toFun := fun z ↦ (z 0, fun i ↦ z i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun z ↦ by
          ext i
          refine Fin.cases rfl (fun j ↦ rfl) i
        right_inv := fun p ↦ by
          ext <;> simp }
    have hcomp := hprod.comp_injective e.injective
    refine hcomp.congr fun z ↦ ?_
    change f 0 (z 0) * ∏ i : Fin n, f i.succ (z i.succ) = ∏ i : Fin (n + 1), f i (z i)
    rw [Fin.prod_univ_succ]

private lemma summable_pi_prod_int {κ : Type*} [Fintype κ] (f : κ → ℤ → ℝ)
    (hf : ∀ i, Summable (f i)) (hnn : ∀ i k, 0 ≤ f i k) :
    Summable (fun z : κ → ℤ ↦ ∏ i : κ, f i (z i)) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hfin := summable_pi_prod_fin_int (fun j ↦ f (e.symm j)) (fun j ↦ hf _) (fun j k ↦ hnn _ k)
  let eFun : (κ → ℤ) ≃ (Fin (Fintype.card κ) → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  refine (hfin.comp_injective eFun.injective).congr fun z ↦ ?_
  change (∏ j : Fin (Fintype.card κ), f (e.symm j) (z (e.symm j))) = ∏ i : κ, f i (z i)
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

private lemma exists_denom_longRootSublattice :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ γ ∈ longRootSublattice b, ∀ i : b.support,
      ∃ z : ℤ, (D : ℚ) * P.coroot' i γ = (z : ℚ) := by
  let g : b.support → b.support → ℚ := fun i l ↦
    P.coroot' i ((2 / normalizedRootForm b (P.root l) (P.root l)) • P.root l)
  let D : ℕ := ∏ i : b.support, ∏ l : b.support, (g i l).den
  have hD_pos : 1 ≤ D :=
    Finset.one_le_prod fun i _ ↦ Finset.one_le_prod fun l _ ↦ (g i l).pos
  refine ⟨D, hD_pos, fun γ hγ ↦ ?_⟩
  induction hγ using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨l, rfl⟩ := hu
    intro i
    obtain ⟨q₁, hq₁⟩ := Finset.dvd_prod_of_mem (fun i' : b.support ↦
      ∏ l' : b.support, (g i' l').den) (Finset.mem_univ i)
    obtain ⟨q₂, hq₂⟩ := Finset.dvd_prod_of_mem (fun l' : b.support ↦ (g i l').den)
      (Finset.mem_univ l)
    have hD_eq : D = (g i l).den * (q₂ * q₁) := by
      have : D = ((g i l).den * q₂) * q₁ := by rw [← hq₂]; exact hq₁
      linarith
    have hden_ne : ((g i l).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g i l).den_nz
    refine ⟨(q₂ * q₁ : ℕ) * (g i l).num, ?_⟩
    change (D : ℚ) * g i l = _
    calc (D : ℚ) * g i l
        = (((g i l).den : ℚ) * ((q₂ * q₁ : ℕ) : ℚ)) *
            (((g i l).num : ℚ) / ((g i l).den : ℚ)) := by
            rw [hD_eq, Nat.cast_mul, Rat.num_div_den]
      _ = ((q₂ * q₁ : ℕ) : ℚ) * ((g i l).num : ℚ) := by field_simp [hden_ne]
      _ = (((q₂ * q₁ : ℕ) * (g i l).num : ℤ) : ℚ) := by push_cast; ring
  | zero => intro i; exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    intro i
    obtain ⟨a, ha⟩ := hu i
    obtain ⟨c, hc⟩ := hv i
    exact ⟨a + c, by rw [map_add, mul_add, ha, hc, Int.cast_add]⟩
  | neg u _ hu =>
    intro i
    obtain ⟨a, ha⟩ := hu i
    exact ⟨-a, by rw [map_neg, mul_neg, ha, Int.cast_neg]⟩

private lemma normalizedRootForm_ge_sum_sq_simple_coroot' [P.IsRootSystem] (x : M) :
    (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) *
        (∑ i : b.support, (P.coroot' i x) ^ 2) ≤
      normalizedRootForm b x x := by
  have hc_pos : 0 < 2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) :=
    div_pos two_pos (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero b.highestRoot))
  rw [normalizedRootForm_apply]
  refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
  rw [P.rootForm_apply_apply, Finset.sum_coe_sort b.support (fun j ↦ P.coroot' j x ^ 2)]
  simp_rw [sq]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_self_nonneg _

private lemma real_quad_linear_le {a B μ s : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℤ) :
    -a * (μ + s * (n : ℝ)) ^ 2 + B * |μ + s * (n : ℝ)| ≤
      (B ^ 2 / (2 * a) + (a / 2) * μ ^ 2) - (a * s ^ 2 / 4) * |(n : ℝ)| := by
  set x : ℝ := μ + s * (n : ℝ)
  have h1 : B * |x| ≤ (a / 2) * x ^ 2 + B ^ 2 / (2 * a) := by
    have hEq : (a / 2) * x ^ 2 + B ^ 2 / (2 * a) - B * |x| = (a * |x| - B) ^ 2 / (2 * a) := by
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]; nlinarith [sq_abs x]
    rw [← sub_nonneg, hEq]; exact div_nonneg (sq_nonneg _) (by positivity)
  have h2 : (s * (n : ℝ)) ^ 2 ≤ 2 * x ^ 2 + 2 * μ ^ 2 := by
    have hsn : s * (n : ℝ) = x - μ := by simp [x]
    rw [hsn]; nlinarith [sq_nonneg (x + μ)]
  have h3 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    have hnat : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self n.natAbs)
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by simp [Int.cast_abs]
    rw [← sq_abs (n : ℝ), habs]; exact hnat
  have h4 : (a * s ^ 2 / 4) * |(n : ℝ)| ≤ (a / 4) * (s * (n : ℝ)) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a * s ^ 2 / 4 by positivity)
    linarith
  nlinarith

private lemma re_affineTheta_exponent (m : ℤ) (μ : M) (τ : UpperHalfPlane) (η : b.support → ℂ)
    (γ : longRootSublattice b) :
    ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
        ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℂ) +
      (2 * Real.pi * Complex.I) * coweightPairingComplex b (μ + m • (γ : M)) η).re =
      -(Real.pi * τ.im / (m : ℝ)) *
          ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) -
        ∑ i : b.support,
          2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) := by
  have hm_re : ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
      ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℂ)).re =
      -(Real.pi * τ.im / (m : ℝ)) *
        ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) := by
    rw [← Complex.ofReal_intCast m, ← Complex.ofReal_ratCast, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im, mul_zero, sub_zero, zero_mul,
      add_zero, mul_one, zero_sub]
    ring
  have hpair_re : ((2 * Real.pi * Complex.I) *
      coweightPairingComplex b (μ + m • (γ : M)) η).re =
      -∑ i : b.support,
        2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) := by
    rw [coweightPairingComplex_def, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.ratCast_re, Complex.ratCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    ring
  rw [Complex.add_re, hm_re, hpair_re, sub_eq_add_neg]

private lemma exists_summable_majorant_affineTheta [P.IsRootSystem] {m : ℤ} (hm : 1 ≤ m)
    (μ : M) (τ : UpperHalfPlane) (M_im : b.support → ℝ) :
    ∃ u : longRootSublattice b → ℝ, Summable u ∧
      ∀ (η : b.support → ℂ), (∀ i, |(η i).im| ≤ M_im i) →
        ∀ γ : longRootSublattice b,
          ‖Complex.exp
            ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
                ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℂ) +
              (2 * Real.pi * Complex.I) *
                coweightPairingComplex b (μ + m • (γ : M)) η)‖ ≤ u γ := by
  obtain ⟨D, hD_pos, hD_int⟩ := exists_denom_longRootSublattice b
  let emb : longRootSublattice b → (b.support → ℤ) :=
    fun γ i ↦ (hD_int γ.val γ.property i).choose
  have hemb_spec (γ : longRootSublattice b) (i : b.support) :
      (D : ℚ) * P.coroot' i (γ : M) = (emb γ i : ℚ) :=
    (hD_int γ.val γ.property i).choose_spec
  have hemb_inj : Function.Injective emb := by
    intro γ₁ γ₂ h
    ext
    rw [eq_sum_coroot'_smul_fundamentalWeight b (γ₁ : M),
      eq_sum_coroot'_smul_fundamentalWeight b (γ₂ : M)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hEq : (D : ℚ) * P.coroot' i (γ₁ : M) = (D : ℚ) * P.coroot' i (γ₂ : M) := by
      rw [hemb_spec γ₁ i, hemb_spec γ₂ i, congrFun h i]
    exact mul_left_cancel₀ hD_ne hEq
  let c₀ : ℝ := ((2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) : ℚ) : ℝ)
  have hc₀_pos : 0 < c₀ := by
    have : (0 : ℚ) < 2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) :=
      div_pos two_pos (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero b.highestRoot))
    dsimp only [c₀]
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℤ) < m by omega)
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := (Real.pi * τ.im / (m : ℝ)) * c₀
  have ha_pos : 0 < a := mul_pos (div_pos (mul_pos Real.pi_pos τ.coe_im_pos) hm_pos) hc₀_pos
  let s : ℝ := (m : ℝ) / (D : ℝ)
  have hs_pos : 0 < s := div_pos hm_pos hD_pos_r
  let B : b.support → ℝ := fun i ↦ 2 * Real.pi * M_im i
  let C : b.support → ℝ := fun i ↦
    (B i) ^ 2 / (2 * a) + (a / 2) * ((P.coroot' i μ : ℚ) : ℝ) ^ 2
  let δ : ℝ := a * s ^ 2 / 4
  have hδ_pos : 0 < δ := by positivity
  let factor : b.support → ℤ → ℝ := fun i k ↦ Real.exp (C i) * Real.exp (-(δ * |(k : ℝ)|))
  have hfactor_sum (i : b.support) : Summable (factor i) :=
    (TauCeti.summable_exp_neg_mul_abs_int hδ_pos).mul_left (Real.exp (C i))
  have hfactor_nn (i : b.support) (k : ℤ) : 0 ≤ factor i k := by positivity
  have hprod_sum : Summable (fun z : b.support → ℤ ↦ ∏ i : b.support, factor i (z i)) :=
    summable_pi_prod_int factor hfactor_sum hfactor_nn
  refine ⟨fun γ ↦ ∏ i : b.support, factor i (emb γ i), hprod_sum.comp_injective hemb_inj,
    fun η hη γ ↦ ?_⟩
  rw [Complex.norm_exp, re_affineTheta_exponent]
  have hquad_q := normalizedRootForm_ge_sum_sq_simple_coroot' b (μ + m • (γ : M))
  have hquad_r :
      c₀ * (∑ i : b.support, ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ^ 2) ≤
        ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) := by
    have hcast : ((2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) *
        ∑ i : b.support, P.coroot' i (μ + m • (γ : M)) ^ 2 : ℚ) : ℝ) ≤
        ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) := by
      exact_mod_cast hquad_q
    simpa [c₀, Rat.cast_mul, Rat.cast_sum, Rat.cast_pow] using hcast
  have hA_pos : 0 < Real.pi * τ.im / (m : ℝ) :=
    div_pos (mul_pos Real.pi_pos τ.coe_im_pos) hm_pos
  have h1 : -(Real.pi * τ.im / (m : ℝ)) *
        ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) ≤
      ∑ i : b.support, (-a * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ^ 2) := by
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hquad_r hA_pos.le
    have ha_eq : -(Real.pi * τ.im / (m : ℝ)) * (c₀ *
        ∑ i : b.support, ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ^ 2) =
      -a * ∑ i : b.support, ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ^ 2 := by
      simp only [a]; ring
    linarith
  have h2 : -∑ i : b.support,
        2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ≤
      ∑ i : b.support, B i * |((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h_abs :
        -(2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)) ≤
          2 * Real.pi * |(η i).im| * |((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)| := by
      calc -(2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ))
          ≤ |2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)| :=
            neg_le_abs _
        _ = 2 * Real.pi * |(η i).im| * |((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    refine h_abs.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hη i) (by positivity)) (abs_nonneg _)
  have hcoord (i : b.support) :
      ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) =
        ((P.coroot' i μ : ℚ) : ℝ) + s * (emb γ i : ℝ) := by
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos_r.ne'
    have hq : P.coroot' i (μ + m • (γ : M)) = P.coroot' i μ + (m : ℚ) * P.coroot' i (γ : M) := by
      simp [map_add, map_zsmul, zsmul_eq_mul]
    have hcast : ((D : ℚ) * P.coroot' i (γ : M) : ℚ) = (emb γ i : ℚ) := hemb_spec γ i
    have hcast_r : (D : ℝ) * ((P.coroot' i (γ : M) : ℚ) : ℝ) = (emb γ i : ℝ) := by
      exact_mod_cast hcast
    rw [hq, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
    dsimp only [s]
    field_simp [hD_ne]
    nlinarith [hcast_r]
  have hsum_le :
      -(Real.pi * τ.im / (m : ℝ)) *
          ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) -
        ∑ i : b.support,
          2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ≤
        ∑ i : b.support, (C i - δ * |(emb γ i : ℝ)|) := by
    calc -(Real.pi * τ.im / (m : ℝ)) *
            ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) -
          ∑ i : b.support,
            2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)
        ≤ (∑ i : b.support, (-a * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ^ 2)) +
          ∑ i : b.support, B i * |((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)| := by
          linarith [h1, h2]
      _ = ∑ i : b.support,
            (-a * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ) ^ 2 +
              B i * |((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ)|) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ i : b.support, (C i - δ * |(emb γ i : ℝ)|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hcoord i]
          exact real_quad_linear_le ha_pos hs_pos (emb γ i)
  calc Real.exp
        (-(Real.pi * τ.im / (m : ℝ)) *
            ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℝ) -
          ∑ i : b.support,
            2 * Real.pi * (η i).im * ((P.coroot' i (μ + m • (γ : M)) : ℚ) : ℝ))
      ≤ Real.exp (∑ i : b.support, (C i - δ * |(emb γ i : ℝ)|)) := Real.exp_le_exp.mpr hsum_le
    _ = ∏ i : b.support, Real.exp (C i - δ * |(emb γ i : ℝ)|) := Real.exp_sum _ _
    _ = ∏ i : b.support, factor i (emb γ i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [factor, sub_eq_add_neg, Real.exp_add]

/-- Absolute summability of the defining series of `affineThetaFunction b m μ τ η` for
$m \ge 1$ and $\tau \in \mathbb{H}$. -/
theorem summable_affineThetaFunction_term [P.IsRootSystem] {m : ℤ} (hm : 1 ≤ m)
    (μ : M) (τ : UpperHalfPlane) (η : b.support → ℂ) :
    Summable fun γ : longRootSublattice b ↦
      Complex.exp
        ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
            ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℂ) +
          (2 * Real.pi * Complex.I) * coweightPairingComplex b (μ + m • (γ : M)) η) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_affineTheta b hm μ τ (fun i ↦ |(η i).im|)
  exact Summable.of_norm_bounded hu (hle η (fun _ ↦ le_rfl))

/-- Translation invariance of `affineThetaFunction b m` under $m \cdot M_{\mathrm{long}}$. -/
theorem affineThetaFunction_add_zsmul_longRoot (m : ℤ) (μ : M) {γ₀ : M}
    (hγ₀ : γ₀ ∈ longRootSublattice b) (τ : UpperHalfPlane) (η : b.support → ℂ) :
    affineThetaFunction b m (μ + m • γ₀) τ η = affineThetaFunction b m μ τ η := by
  let g₀ : longRootSublattice b := ⟨γ₀, hγ₀⟩
  let e : longRootSublattice b ≃ longRootSublattice b :=
    { toFun := fun γ ↦ g₀ + γ
      invFun := fun γ ↦ -g₀ + γ
      left_inv := fun γ ↦ by simp
      right_inv := fun γ ↦ by simp }
  rw [affineThetaFunction_def, affineThetaFunction_def]
  conv_rhs => rw [← e.tsum_eq]
  congr 1 with γ
  have hvec : (μ + m • γ₀) + m • (γ : M) = μ + m • ((e γ : longRootSublattice b) : M) := by
    change (μ + m • γ₀) + m • (γ : M) = μ + m • ((g₀ + γ : longRootSublattice b) : M)
    rw [AddSubgroup.coe_add, smul_add, add_assoc]
  rw [hvec]

/-- Congruence invariance of `affineThetaFunction b m` modulo $m \cdot M_{\mathrm{long}}$. -/
theorem affineThetaFunction_eq_of_sub_mem_zsmul_longRoot (m : ℤ) {μ ν : M}
    (h : μ - ν ∈ m • longRootSublattice b) (τ : UpperHalfPlane) (η : b.support → ℂ) :
    affineThetaFunction b m μ τ η = affineThetaFunction b m ν τ η := by
  rw [AddSubgroup.mem_smul_pointwise_iff_exists] at h
  obtain ⟨γ₀, hγ₀, hEq⟩ := h
  have hμ : μ = ν + m • γ₀ := eq_add_of_sub_eq' hEq.symm
  rw [hμ]
  exact affineThetaFunction_add_zsmul_longRoot b m ν hγ₀ τ η

/-- Weyl-group invariance of `affineThetaFunction b m μ τ 0` at $\eta = 0$. -/
theorem affineThetaFunction_weylGroup_smul_zero [P.IsRootSystem] [P.IsCrystallographic]
    (m : ℤ) (w : P.weylGroup) (μ : M) (τ : UpperHalfPlane) :
    affineThetaFunction b m (w • μ) τ 0 = affineThetaFunction b m μ τ 0 := by
  let e : longRootSublattice b ≃ longRootSublattice b :=
    { toFun := fun γ ↦ ⟨w • (γ : M), weylGroup_smul_mem_longRootSublattice b w γ.property⟩
      invFun := fun γ ↦ ⟨w⁻¹ • (γ : M), weylGroup_smul_mem_longRootSublattice b w⁻¹ γ.property⟩
      left_inv := fun γ ↦ by ext; exact inv_smul_smul w (γ : M)
      right_inv := fun γ ↦ by ext; exact smul_inv_smul w (γ : M) }
  rw [affineThetaFunction_def, affineThetaFunction_def, ← e.tsum_eq]
  congr 1 with γ
  have hvec : w • μ + m • ((e γ : longRootSublattice b) : M) = w • (μ + m • (γ : M)) := by
    change w • μ + m • ((w : P.Aut).weightEquiv (γ : M)) =
      (w : P.Aut).weightEquiv (μ + m • (γ : M))
    rw [map_add, map_zsmul]
    rfl
  simp only [coweightPairingComplex_zero_right, mul_zero, add_zero, hvec,
    normalizedRootForm_weylGroup_smul]

/-- Entire holomorphicity of `affineThetaFunction b m μ τ` along any complex affine line
$t \mapsto \eta_0 + t \eta_1$ in $\mathbb{C}^{b.\mathrm{support}}$. -/
theorem differentiable_affineThetaFunction_line [P.IsRootSystem] {m : ℤ} (hm : 1 ≤ m)
    (μ : M) (τ : UpperHalfPlane) (η₀ η₁ : b.support → ℂ) :
    Differentiable ℂ fun t : ℂ ↦ affineThetaFunction b m μ τ (η₀ + t • η₁) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_affineTheta b hm μ τ
    (fun i ↦ ‖η₀ i‖ + R * ‖η₁ i‖)
  have hdiffOn : DifferentiableOn ℂ
      (fun t : ℂ ↦ affineThetaFunction b m μ τ (η₀ + t • η₁)) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun γ ↦ ?_) Metric.isOpen_ball
      (fun γ t ht ↦ ?_)
    · have hterm : Differentiable ℂ fun t : ℂ ↦
          Complex.exp
            ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
                ((normalizedRootForm b (μ + m • (γ : M)) (μ + m • (γ : M)) : ℚ) : ℂ) +
              (2 * Real.pi * Complex.I) *
                coweightPairingComplex b (μ + m • (γ : M)) (η₀ + t • η₁)) := by
        refine Differentiable.cexp (Differentiable.const_add _ ?_)
        simp_rw [coweightPairingComplex_add_right, coweightPairingComplex_smul_right]
        exact (differentiable_const _ |>.add (differentiable_id.mul_const _)).const_mul _
      exact hterm.differentiableOn
    · refine hle (η₀ + t • η₁) (fun i ↦ ?_) γ
      have ht_lt : ‖t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ht
      calc |((η₀ + t • η₁) i).im|
          ≤ ‖(η₀ + t • η₁) i‖ := Complex.abs_im_le_norm _
        _ = ‖η₀ i + t * η₁ i‖ := rfl
        _ ≤ ‖η₀ i‖ + ‖t * η₁ i‖ := norm_add_le _ _
        _ = ‖η₀ i‖ + ‖t‖ * ‖η₁ i‖ := by rw [norm_mul]
        _ ≤ ‖η₀ i‖ + R * ‖η₁ i‖ := by gcongr
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, dist_zero_right, R]
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

private lemma integral_Ioc_exp_two_pi_I_int (z : ℤ) :
    ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (t : ℂ))
      ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) = if z = 0 then 1 else 0 := by
  have hEq : ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (t : ℂ))
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (t : ℂ)) :=
    (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hEq]
  split_ifs with hz
  · subst hz
    simp
  · have hc : (2 * Real.pi * Complex.I * (z : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hz)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) = 1 := by
      have harg : 2 * Real.pi * Complex.I * (z : ℂ) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I z
    rw [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, h1, Complex.exp_zero,
      sub_self, zero_div]

omit [Fintype ι] [Nonempty ι] in
private lemma integral_unitCube_exp_coweightPairingComplex [P.IsRootSystem] {v : M}
    (hv : v ∈ finiteWeightLattice b) [Decidable (v = 0)] :
    ∫ x : b.support → ℝ,
      Complex.exp (2 * Real.pi * Complex.I *
        coweightPairingComplex b v (fun i ↦ (x i : ℂ)))
      ∂(Measure.pi fun _ : b.support ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      if v = 0 then 1 else 0 := by
  let z : b.support → ℤ := finiteWeightLatticeEquivFun b ⟨v, hv⟩
  have hz_spec (i : b.support) : P.coroot' i v = (z i : ℚ) :=
    coroot'_eq_finiteWeightLatticeEquivFun b ⟨v, hv⟩ i
  have hprod_eq (x : b.support → ℝ) :
      Complex.exp (2 * Real.pi * Complex.I *
          coweightPairingComplex b v (fun i ↦ (x i : ℂ))) =
        ∏ i : b.support, Complex.exp (2 * Real.pi * Complex.I * (z i : ℂ) * (x i : ℂ)) := by
    rw [coweightPairingComplex_def, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    rw [hz_spec i, Rat.cast_intCast]
    ring
  simp_rw [hprod_eq]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (i : b.support) (t : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * (z i : ℂ) * (t : ℂ)))]
  simp_rw [integral_Ioc_exp_two_pi_I_int]
  have hv_iff : (∀ i : b.support, z i = 0) ↔ v = 0 := by
    constructor
    · intro h0
      rw [eq_sum_coroot'_smul_fundamentalWeight b v]
      simp [hz_spec, h0]
    · rintro rfl i
      have h := hz_spec i
      simp only [map_zero] at h
      exact Int.cast_injective (α := ℚ) h.symm
  split_ifs with hv0
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [hv_iff.mpr hv0 i]
  · have hne : ¬ ∀ i : b.support, z i = 0 := fun h ↦ hv0 (hv_iff.mp h)
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Fourier orthogonality of `affineThetaFunction b m` on the unit cube $[0, 1]^r$: integrating
$\Theta_{\nu, m}(\tau, x)\, e^{-2\pi i \langle \mu, x \rangle}$ over $x \in [0, 1]^r$ extracts
the Gaussian weight at $\mu$ if $\mu - \nu \in m M_{\mathrm{long}}$, and vanishes otherwise. -/
theorem integral_affineThetaFunction_mul_exp_neg_coweightPairingComplex
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    {m : ℤ} (hm : 1 ≤ m) {μ ν : M}
    (hμ : μ ∈ finiteWeightLattice b) (hν : ν ∈ finiteWeightLattice b)
    (τ : UpperHalfPlane) [Decidable (μ - ν ∈ m • longRootSublattice b)] :
    ∫ x : b.support → ℝ,
      affineThetaFunction b m ν τ (fun i ↦ (x i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          coweightPairingComplex b μ (fun i ↦ (x i : ℂ)))
      ∂(Measure.pi fun _ : b.support ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      if μ - ν ∈ m • longRootSublattice b then
        Complex.exp
          ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
            ((normalizedRootForm b μ μ : ℚ) : ℂ))
      else 0 := by
  classical
  let μ_cube : Measure (b.support → ℝ) :=
    Measure.pi fun _ : b.support ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hprob_factor : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    constructor
    simp [Real.volume_Ioc]
  have hprob : IsProbabilityMeasure μ_cube := inferInstance
  have hcnt : Countable (longRootSublattice b) := by
    have hinj : Function.Injective (fun γ : longRootSublattice b ↦
        finiteWeightLatticeEquivFun b
          ⟨γ.val, finiteRootLattice_le_finiteWeightLattice b
            (longRootSublattice_le_finiteRootLattice b γ.property)⟩) := by
      intro γ₁ γ₂ h
      have hsub := (finiteWeightLatticeEquivFun b).injective h
      exact Subtype.ext (congrArg (Subtype.val : finiteWeightLattice b → M) hsub)
    exact hinj.countable
  let coeff : longRootSublattice b → ℂ := fun γ ↦
    Complex.exp
      ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
        ((normalizedRootForm b (ν + m • (γ : M)) (ν + m • (γ : M)) : ℚ) : ℂ))
  let F : longRootSublattice b → (b.support → ℝ) → ℂ := fun γ x ↦
    coeff γ * Complex.exp
      (2 * Real.pi * Complex.I *
        coweightPairingComplex b (ν + m • (γ : M) - μ) (fun i ↦ (x i : ℂ)))
  have hterm_eq (γ : longRootSublattice b) (x : b.support → ℝ) :
      Complex.exp
          ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
              ((normalizedRootForm b (ν + m • (γ : M)) (ν + m • (γ : M)) : ℚ) : ℂ) +
            (2 * Real.pi * Complex.I) *
              coweightPairingComplex b (ν + m • (γ : M)) (fun i ↦ (x i : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I *
          coweightPairingComplex b μ (fun i ↦ (x i : ℂ))) = F γ x := by
    simp only [F, coeff, ← Complex.exp_add, coweightPairingComplex_sub_left]
    congr 1
    ring
  have hfun_eq (x : b.support → ℝ) :
      affineThetaFunction b m ν τ (fun i ↦ (x i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          coweightPairingComplex b μ (fun i ↦ (x i : ℂ))) = ∑' γ, F γ x := by
    rw [affineThetaFunction_def, ← tsum_mul_right]
    exact tsum_congr fun γ ↦ hterm_eq γ x
  simp_rw [hfun_eq]
  have hF_norm (γ : longRootSublattice b) (x : b.support → ℝ) : ‖F γ x‖ = ‖coeff γ‖ := by
    simp only [F, norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I *
        coweightPairingComplex b (ν + m • (γ : M) - μ) (fun i ↦ (x i : ℂ))).re = 0 := by
      rw [coweightPairingComplex_def, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.ratCast_re, Complex.ratCast_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre, Real.exp_zero, mul_one]
  have hF_int (γ : longRootSublattice b) : Integrable (F γ) μ_cube := by
    have hcont : Continuous (F γ) := by
      refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
      simp only [coweightPairingComplex_def]
      exact continuous_finsetSum _ fun i _ ↦
        (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const
    exact Integrable.of_bound hcont.aestronglyMeasurable ‖coeff γ‖
      (Filter.Eventually.of_forall fun x ↦ (hF_norm γ x).le)
  have hcoeff_sum : Summable (fun γ ↦ ‖coeff γ‖) := by
    obtain ⟨u, hu, hle⟩ := exists_summable_majorant_affineTheta b hm ν τ 0
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_) hu
    have := hle 0 (fun _ ↦ by simp) γ
    simpa [coeff] using this
  have hF_sum : Summable (fun γ ↦ ∫ x, ‖F γ x‖ ∂μ_cube) := by
    refine hcoeff_sum.congr fun γ ↦ ?_
    simp [hF_norm]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm_int (γ : longRootSublattice b) :
      ∫ x, F γ x ∂μ_cube =
        if ν + m • (γ : M) - μ = 0 then coeff γ else 0 := by
    have hmem : ν + m • (γ : M) - μ ∈ finiteWeightLattice b :=
      sub_mem (add_mem hν (zsmul_mem
        (finiteRootLattice_le_finiteWeightLattice b
          (longRootSublattice_le_finiteRootLattice b γ.property)) m)) hμ
    simp only [F, MeasureTheory.integral_const_mul]
    rw [integral_unitCube_exp_coweightPairingComplex b hmem]
    split_ifs <;> simp
  simp_rw [hterm_int]
  split_ifs with hsub
  · rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hsub
    obtain ⟨γ₀, hγ₀, hEq⟩ := hsub
    let g₀ : longRootSublattice b := ⟨γ₀, hγ₀⟩
    have hg₀_eq : ν + m • (g₀ : M) = μ := by
      change ν + m • γ₀ = μ
      rw [hEq, add_sub_cancel]
    rw [tsum_eq_single g₀]
    · dsimp only [coeff]
      rw [hg₀_eq, sub_self]
      simp
    · intro γ hne
      have hne0 : ν + m • (γ : M) - μ ≠ 0 := by
        intro h0
        apply hne
        ext
        have h1 : m • (γ : M) = m • (g₀ : M) := by
          have : ν + m • (γ : M) = ν + m • (g₀ : M) := (sub_eq_zero.mp h0).trans hg₀_eq.symm
          exact add_left_cancel this
        rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h1
        exact smul_right_injective M (Int.cast_ne_zero.mpr (by omega : m ≠ 0)) h1
      simp [hne0]
  · have h0 : ∀ γ : longRootSublattice b,
        (if ν + m • (γ : M) - μ = 0 then coeff γ else 0) = 0 := fun γ ↦ by
      have hne0 : ν + m • (γ : M) - μ ≠ 0 := by
        intro h0
        apply hsub
        rw [AddSubgroup.mem_smul_pointwise_iff_exists]
        exact ⟨γ.val, γ.property, eq_sub_of_add_eq' (sub_eq_zero.mp h0)⟩
      simp [hne0]
    simp [h0]

private lemma integrable_affineThetaFunction_mul_exp [P.IsRootSystem] {m : ℤ} (hm : 1 ≤ m)
    (μ ν : M) (τ : UpperHalfPlane) :
    Integrable
      (fun x : b.support → ℝ ↦
        affineThetaFunction b m ν τ (fun i ↦ (x i : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            coweightPairingComplex b μ (fun i ↦ (x i : ℂ))))
      (Measure.pi fun _ : b.support ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hprob_factor : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    constructor
    simp [Real.volume_Ioc]
  have hprob : IsProbabilityMeasure
      (Measure.pi fun _ : b.support ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := inferInstance
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_affineTheta b hm ν τ 0
  have hcont_theta : Continuous fun x : b.support → ℝ ↦
      affineThetaFunction b m ν τ (fun i ↦ (x i : ℂ)) := by
    refine continuous_tsum (fun γ ↦ ?_) hu (fun γ x ↦ hle (fun i ↦ (x i : ℂ)) (fun _ ↦ by simp) γ)
    refine Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul ?_))
    simp only [coweightPairingComplex_def]
    exact continuous_finsetSum _ fun i _ ↦
      (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const
  have hcont_exp : Continuous fun x : b.support → ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I *
        coweightPairingComplex b μ (fun i ↦ (x i : ℂ))) := by
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    simp only [coweightPairingComplex_def]
    exact continuous_finsetSum _ fun i _ ↦
      (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const
  refine Integrable.of_bound (hcont_theta.mul hcont_exp).aestronglyMeasurable (∑' γ, u γ)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I *
      coweightPairingComplex b μ (fun i ↦ (x i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * Real.pi * Complex.I *
        coweightPairingComplex b μ (fun i ↦ (x i : ℂ))).re = 0 := by
      rw [coweightPairingComplex_def, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ratCast_re, Complex.ratCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero, neg_zero]
    rw [hre, Real.exp_zero]
  rw [hexp_norm, mul_one, affineThetaFunction_def]
  have hsum_norm : Summable fun γ : longRootSublattice b ↦
      ‖Complex.exp
        ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
            ((normalizedRootForm b (ν + m • (γ : M)) (ν + m • (γ : M)) : ℚ) : ℂ) +
          (2 * Real.pi * Complex.I) *
            coweightPairingComplex b (ν + m • (γ : M)) (fun i ↦ (x i : ℂ)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun γ ↦ hle (fun i ↦ (x i : ℂ)) (fun _ ↦ by simp) γ) hu
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (hsum_norm.tsum_le_tsum (fun γ ↦ hle (fun i ↦ (x i : ℂ)) (fun _ ↦ by simp) γ) hu)

end AffineTheta

/-! ### 2. Weyl–Kac Alternating Sums, Denominator Nonvanishing, and Linear Independence -/

section WeylKacAndQuotient

variable {ι M N : Type*} [Fintype ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

omit [Nonempty ι] in
/-- Finiteness (`Fintype`) of the Weyl group of a finite root system. -/
@[instance_reducible]
def fintypeWeylGroup [P.IsRootSystem] : Fintype P.weylGroup :=
  @Fintype.ofFinite _ P.finite_weylGroup

/-- The Weyl–Kac alternating theta sum
$$A_{\mu, m}(\tau, \eta) = \sum_{w \in W} \det(w)\, \Theta_{w(\mu),\, m}(\tau, \eta).$$ -/
def weylKacAlternatingSum [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (m : ℤ) (μ : M) (τ : UpperHalfPlane) (η : b.support → ℂ) : ℂ :=
  ∑ w ∈ @Finset.univ _ (fintypeWeylGroup (P := P)),
    ((TauCeti.weylSign P b w : ℤ) : ℂ) * affineThetaFunction b m (w • μ) τ η

lemma weylKacAlternatingSum_def [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (m : ℤ) (μ : M) (τ : UpperHalfPlane) (η : b.support → ℂ) :
    weylKacAlternatingSum b m μ τ η =
      ∑ w ∈ @Finset.univ _ (fintypeWeylGroup (P := P)),
        ((TauCeti.weylSign P b w : ℤ) : ℂ) * affineThetaFunction b m (w • μ) τ η := by rfl

/-- The Weyl–Kac denominator $A_{\bar{\rho},\, h^\vee}(\tau, \eta)$. -/
def weylKacDenominator [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (τ : UpperHalfPlane) (η : b.support → ℂ) : ℂ :=
  weylKacAlternatingSum b b.dualCoxeterNumber (TauCeti.weylVector P b) τ η

lemma weylKacDenominator_def [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (τ : UpperHalfPlane) (η : b.support → ℂ) :
    weylKacDenominator b τ η =
      weylKacAlternatingSum b b.dualCoxeterNumber (TauCeti.weylVector P b) τ η := by rfl

/-- The Weyl–Kac numerator $A_{\bar{\Lambda} + \bar{\rho},\, k + h^\vee}(\tau, \eta)$ for an
affine weight $\Lambda$ of level $k$. -/
def weylKacNumerator [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (k : ℤ) (Λ : AffineWeight M) (τ : UpperHalfPlane) (η : b.support → ℂ) : ℂ :=
  weylKacAlternatingSum b (k + b.dualCoxeterNumber)
    (Λ.finitePart + TauCeti.weylVector P b) τ η

lemma weylKacNumerator_def [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (k : ℤ) (Λ : AffineWeight M) (τ : UpperHalfPlane) (η : b.support → ℂ) :
    weylKacNumerator b k Λ τ η =
      weylKacAlternatingSum b (k + b.dualCoxeterNumber)
        (Λ.finitePart + TauCeti.weylVector P b) τ η := by rfl

/-- At level $k = 0$ and $\Lambda = 0$, the Weyl–Kac numerator coincides identically with the
Weyl–Kac denominator. -/
theorem weylKacNumerator_level_zero [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (τ : UpperHalfPlane) (η : b.support → ℂ) :
    weylKacNumerator b 0 0 τ η = weylKacDenominator b τ η := by
  simp [weylKacNumerator, weylKacDenominator]

/-- Weyl-group alternation of `weylKacAlternatingSum b m μ τ 0` at $\eta = 0$:
$A_{w(\mu), m}(\tau, 0) = \det(w)\, A_{\mu, m}(\tau, 0)$. -/
theorem weylKacAlternatingSum_weylGroup_smul_zero [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (m : ℤ) (w : P.weylGroup) (μ : M)
    (τ : UpperHalfPlane) :
    weylKacAlternatingSum b m (w • μ) τ 0 =
      ((TauCeti.weylSign P b w : ℤ) : ℂ) * weylKacAlternatingSum b m μ τ 0 := by
  let _ : Fintype P.weylGroup := fintypeWeylGroup (P := P)
  let e : P.weylGroup ≃ P.weylGroup :=
    { toFun := fun u ↦ u * w⁻¹
      invFun := fun u ↦ u * w
      left_inv := fun u ↦ by simp
      right_inv := fun u ↦ by simp }
  rw [weylKacAlternatingSum_def, weylKacAlternatingSum_def, Finset.mul_sum]
  refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm
  have hsmul : (u * w⁻¹) • (w • μ) = u • μ := by rw [mul_smul, inv_smul_smul]
  have hinv : (TauCeti.weylSign P b w)⁻¹ = TauCeti.weylSign P b w := by
    rcases Int.units_eq_one_or (TauCeti.weylSign P b w) with h | h <;> rw [h] <;> decide
  have hsign : TauCeti.weylSign P b (u * w⁻¹) =
      TauCeti.weylSign P b w * TauCeti.weylSign P b u := by
    rw [map_mul, map_inv, hinv, mul_comm]
  change ((TauCeti.weylSign P b w : ℤ) : ℂ) *
      (((TauCeti.weylSign P b u : ℤ) : ℂ) * affineThetaFunction b m (u • μ) τ 0) =
    ((TauCeti.weylSign P b (u * w⁻¹) : ℤ) : ℂ) *
      affineThetaFunction b m ((u * w⁻¹) • (w • μ)) τ 0
  rw [hsmul, hsign, Units.val_mul, Int.cast_mul, mul_assoc]

/-- Wall vanishing of the Weyl–Kac alternating sum: if $\mu$ is fixed by a root reflection
$s_i$, then $A_{\mu, m}(\tau, 0) = 0$. -/
theorem weylKacAlternatingSum_eq_zero_of_reflection_fixed [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (m : ℤ) (i : ι) {μ : M}
    (hμ : P.reflection i μ = μ) (τ : UpperHalfPlane) :
    weylKacAlternatingSum b m μ τ 0 = 0 := by
  let s : P.weylGroup := RootPairing.weylGroup.ofIdx P i
  have hsμ : s • μ = μ := hμ
  have h := weylKacAlternatingSum_weylGroup_smul_zero b m s μ τ
  rw [hsμ, TauCeti.weylSign_ofIdx] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  have h2 : (2 : ℂ) * weylKacAlternatingSum b m μ τ 0 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

omit [Fintype ι] in
private lemma one_le_dualCoxeterNumber [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] : 1 ≤ b.dualCoxeterNumber := by
  rw [← sum_affineComarks b, Fintype.sum_option, affineComarks_none]
  have hnonneg : (0 : ℤ) ≤ ∑ i : b.support, affineComarks b (some i) :=
    Finset.sum_nonneg fun i _ ↦ (affineComarks_pos b (some i)).le
  omega

/-- Entire holomorphicity of `weylKacDenominator b τ` along any complex affine line
$t \mapsto \eta_0 + t \eta_1$ in $\mathbb{C}^{b.\mathrm{support}}$. -/
theorem differentiable_weylKacDenominator_line [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (τ : UpperHalfPlane) (η₀ η₁ : b.support → ℂ) :
    Differentiable ℂ fun t : ℂ ↦ weylKacDenominator b τ (η₀ + t • η₁) := by
  simp only [weylKacDenominator_def, weylKacAlternatingSum_def]
  exact Differentiable.fun_sum fun w _ ↦
    (differentiable_affineThetaFunction_line b (one_le_dualCoxeterNumber b)
      (w • TauCeti.weylVector P b) τ η₀ η₁).const_mul _

/-- Affine alcove stabilizer triviality for the finite Weyl vector $\bar{\rho}$ at level
$h^\vee$: if $w \in W$ and $\gamma \in M_{\mathrm{long}}$ satisfy
$w(\bar{\rho}) + h^\vee \gamma = \bar{\rho}$, then $w = 1$ and $\gamma = 0$. -/
theorem eq_one_and_zero_of_weylGroup_smul_weylVector_add_dualCoxeterNumber
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    {w : P.weylGroup} {γ : M} (hγ : γ ∈ longRootSublattice b)
    (h : w • TauCeti.weylVector P b + b.dualCoxeterNumber • γ = TauCeti.weylVector P b) :
    w = 1 ∧ γ = 0 := by
  have hcθ_pos : 0 < 2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) :=
    div_pos two_pos (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero b.highestRoot))
  let cθ : ℚ := 2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)
  let φ : M ≃ₗ[ℚ] N := (LinearEquiv.smulOfNeZero ℚ M cθ hcθ_pos.ne').trans P.PolarizationEquiv
  have hφ_apply (x : M) : φ x = cθ • P.PolarizationEquiv x := by
    simp only [φ, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, map_smul]
  have hφ_root' (j : ι) (x : M) : P.root' j (φ x) = normalizedRootForm b x (P.root j) := by
    change P.toLinearMap (P.root j) (φ x) = _
    rw [hφ_apply, map_smul, smul_eq_mul, P.polarizationEquiv_apply,
      P.toLinearMap_apply_apply_Polarization, normalizedRootForm_apply]
  have hφ_gen (i : ι) :
      φ ((2 / normalizedRootForm b (P.root i) (P.root i)) • P.root i) = P.coroot i := by
    have hi_ne : P.RootForm (P.root i) (P.root i) ≠ 0 :=
      (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero i)).ne'
    have hθ_ne : P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) ≠ 0 :=
      (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero b.highestRoot)).ne'
    rw [map_smul, hφ_apply, smul_smul, P.coroot_eq_polarizationEquiv_apply_root i]
    congr 1
    simp only [normalizedRootForm_apply, cθ]
    field_simp [hi_ne, hθ_ne]
  have hφ_mem_corootSpan_aux : ∀ u ∈ longRootSublattice b, φ u ∈ P.corootSpan ℤ := by
    intro u hu
    induction hu using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hφ_gen i]
      exact Submodule.subset_span (Set.mem_range_self (i : ι))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  have hφ_mem_corootSpan : φ γ ∈ P.corootSpan ℤ := hφ_mem_corootSpan_aux γ hγ
  have hφ_refl (j : ι) (x : M) : φ (P.reflection j x) = P.coreflection j (φ x) := by
    rw [RootPairing.reflection_apply, RootPairing.coreflection_apply, map_sub, map_smul]
    congr 1
    have hj_ne := normalizedRootForm_root_ne_zero b j
    have h1 := normalizedRootForm_self_mul_coroot' b j x
    have hroot : φ (P.root j) =
        (normalizedRootForm b (P.root j) (P.root j) / 2) • P.coroot j := by
      rw [← hφ_gen j, map_smul, smul_smul]
      have hsc : (normalizedRootForm b (P.root j) (P.root j) / 2) *
          (2 / normalizedRootForm b (P.root j) (P.root j)) = 1 := by field_simp [hj_ne]
      rw [hsc, one_smul]
    rw [hroot, smul_smul, hφ_root' j x]
    congr 1
    linarith
  let wN : N ≃ₗ[ℚ] N := φ.symm.trans (((w : P.Aut).weightEquiv).trans φ)
  have hwN_apply (x : M) : wN (φ x) = φ (w • x) := by
    simp only [wN, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  have hwN_mem_aux : ∀ g ∈ P.weylGroup,
      φ.symm.trans (g.weightEquiv.trans φ) ∈ Subgroup.closure (Set.range P.coreflection) := by
    intro g hg
    induction hg using RootPairing.weylGroup.induction with
    | mem j =>
      have hEq : φ.symm.trans ((RootPairing.Equiv.reflection P j).weightEquiv.trans φ) =
          P.coreflection j := by
        ext y
        simpa using hφ_refl j (φ.symm y)
      rw [hEq]
      exact Subgroup.subset_closure (Set.mem_range_self j)
    | one =>
      have hEq : φ.symm.trans ((1 : P.Aut).weightEquiv.trans φ) = 1 := by ext y; simp
      rw [hEq]
      exact one_mem _
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      have hEq : φ.symm.trans ((g₁ * g₂).weightEquiv.trans φ) =
          (φ.symm.trans (g₁.weightEquiv.trans φ)) * (φ.symm.trans (g₂.weightEquiv.trans φ)) := by
        ext y; simp
      rw [hEq]
      exact mul_mem ih₁ ih₂
  have hwN_mem : wN ∈ Subgroup.closure (Set.range P.coreflection) := hwN_mem_aux w.val w.property
  let f : N ≃ᵃ[ℚ] N := AffineEquiv.constVAdd ℚ N (φ γ) * wN.toAffineEquiv
  have hf_apply (y : N) : f y = wN y + φ γ := by
    simp [f, add_comm]
  have hf_lin : f.linear = wN := by
    ext y
    have h1 := f.map_vadd (0 : N) y
    simp only [vadd_eq_add, add_zero, hf_apply, map_zero, zero_add] at h1
    exact add_right_cancel h1.symm
  have hf_mem : f ∈ P.affineWeylGroup := by
    rw [P.mem_affineWeylGroup_iff]
    exact ⟨by rw [hf_lin]; exact hwN_mem, by simpa [hf_apply] using hφ_mem_corootSpan⟩
  have hh_pos : (0 : ℚ) < (b.dualCoxeterNumber : ℚ) := by
    exact_mod_cast (show (0 : ℤ) < b.dualCoxeterNumber by linarith [one_le_dualCoxeterNumber b])
  let xρ : N := φ ((b.dualCoxeterNumber : ℚ)⁻¹ • TauCeti.weylVector P b)
  have hxρ_mem : xρ ∈ RootPairing.fundamentalAlcove P b := by
    rw [RootPairing.mem_fundamentalAlcove]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [hφ_root', map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hpair := normalizedRootForm_self_mul_coroot' b i (TauCeti.weylVector P b)
      rw [TauCeti.coroot'_weylVector P b hi, mul_one] at hpair
      have hpos : 0 < normalizedRootForm b (TauCeti.weylVector P b) (P.root i) := by
        linarith [normalizedRootForm_root_pos b i]
      exact mul_pos (inv_pos.mpr hh_pos) hpos
    · rw [hφ_root', map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hpair := normalizedRootForm_self_mul_coroot' b b.highestRoot (TauCeti.weylVector P b)
      rw [normalizedRootForm_highestRoot_self b,
        TauCeti.coroot'_weylVector_eq_height_flip P b b.highestRoot] at hpair
      have hform : normalizedRootForm b (TauCeti.weylVector P b) (P.root b.highestRoot) =
          (b.dualCoxeterNumber : ℚ) - 1 := by
        have hdef : (b.dualCoxeterNumber : ℚ) = (b.flip.height b.highestRoot : ℚ) + 1 := by
          exact_mod_cast b.dualCoxeterNumber_def
        linarith
      rw [hform]
      have hh_ne : (b.dualCoxeterNumber : ℚ) ≠ 0 := hh_pos.ne'
      have hlt : (b.dualCoxeterNumber : ℚ)⁻¹ * ((b.dualCoxeterNumber : ℚ) - 1) =
          1 - (b.dualCoxeterNumber : ℚ)⁻¹ := by field_simp [hh_ne]
      rw [hlt]
      linarith [inv_pos.mpr hh_pos]
  have hfxρ : f xρ = xρ := by
    rw [hf_apply, hwN_apply]
    have hsmul : w • ((b.dualCoxeterNumber : ℚ)⁻¹ • TauCeti.weylVector P b) + γ =
        (b.dualCoxeterNumber : ℚ)⁻¹ • TauCeti.weylVector P b := by
      have hwlin : w • ((b.dualCoxeterNumber : ℚ)⁻¹ • TauCeti.weylVector P b) =
          (b.dualCoxeterNumber : ℚ)⁻¹ • (w • TauCeti.weylVector P b) :=
        map_smul (w : P.Aut).weightEquiv _ _
      rw [hwlin]
      have hscaled := congrArg ((b.dualCoxeterNumber : ℚ)⁻¹ • ·) h
      rw [smul_add, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hh_pos.ne',
        one_smul] at hscaled
      exact hscaled
    rw [← map_add, hsmul]
  have hf1 : f = 1 :=
    RootPairing.eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove b hf_mem hxρ_mem
      (by rwa [hfxρ])
  have hγ0 : γ = 0 := by
    have h0 : φ γ = 0 := by
      have := congrArg (fun g : N ≃ᵃ[ℚ] N ↦ g 0) hf1
      simpa [hf_apply] using this
    exact φ.map_eq_zero_iff.mp h0
  have hw1 : w = 1 := by
    refine RootPairing.weylGroup.eq_one_of_smul_eq_self fun x ↦ ?_
    apply φ.injective
    rw [← hwN_apply]
    have hlin : wN = 1 := by
      have h1 : f.linear = (1 : N ≃ᵃ[ℚ] N).linear := congrArg AffineEquiv.linear hf1
      rw [hf_lin, AffineEquiv.one_def, AffineEquiv.linear_refl] at h1
      exact h1
    rw [hlin]
    rfl
  exact ⟨hw1, hγ0⟩

/-- Nonvanishing of the Weyl–Kac denominator: for every $\tau \in \mathbb{H}$, there exists
$\eta : b.\mathrm{support} \to \mathbb{C}$ with $A_{\bar{\rho}, h^\vee}(\tau, \eta) \ne 0$. -/
theorem exists_weylKacDenominator_ne_zero [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (τ : UpperHalfPlane) :
    ∃ η : b.support → ℂ, weylKacDenominator b τ η ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  let μ_cube : Measure (b.support → ℝ) :=
    Measure.pi fun _ : b.support ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)
  let ρ : M := TauCeti.weylVector P b
  have hρ_wt : ρ ∈ finiteWeightLattice b := (mem_finiteWeightLattice_iff b).mpr fun i ↦
    ⟨1, by simp [ρ, TauCeti.coroot'_weylVector P b i.property]⟩
  have hzero : ∫ x : b.support → ℝ,
      weylKacDenominator b τ (fun i ↦ (x i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          coweightPairingComplex b ρ (fun i ↦ (x i : ℂ))) ∂μ_cube = 0 := by
    simp [hall]
  have hexpand : ∫ x : b.support → ℝ,
      weylKacDenominator b τ (fun i ↦ (x i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          coweightPairingComplex b ρ (fun i ↦ (x i : ℂ))) ∂μ_cube =
      ∑ w ∈ @Finset.univ _ (fintypeWeylGroup (P := P)),
        ((TauCeti.weylSign P b w : ℤ) : ℂ) *
          (if ρ - w • ρ ∈ b.dualCoxeterNumber • longRootSublattice b then
            Complex.exp
              ((Real.pi * Complex.I * (τ : ℂ) / (b.dualCoxeterNumber : ℂ)) *
                ((normalizedRootForm b ρ ρ : ℚ) : ℂ))
          else 0) := by
    simp_rw [weylKacDenominator_def, weylKacAlternatingSum_def, Finset.sum_mul,
      mul_assoc ((TauCeti.weylSign P b _ : ℤ) : ℂ)]
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact integral_affineThetaFunction_mul_exp_neg_coweightPairingComplex b
        (one_le_dualCoxeterNumber b) hρ_wt (weylGroup_smul_mem_finiteWeightLattice b w hρ_wt) τ
    · intro w _
      exact (integrable_affineThetaFunction_mul_exp b (one_le_dualCoxeterNumber b) ρ (w • ρ)
        τ).const_mul _
  rw [hexpand] at hzero
  have hsingle :
      ∑ w ∈ @Finset.univ _ (fintypeWeylGroup (P := P)),
        ((TauCeti.weylSign P b w : ℤ) : ℂ) *
          (if ρ - w • ρ ∈ b.dualCoxeterNumber • longRootSublattice b then
            Complex.exp
              ((Real.pi * Complex.I * (τ : ℂ) / (b.dualCoxeterNumber : ℂ)) *
                ((normalizedRootForm b ρ ρ : ℚ) : ℂ))
          else 0) =
        Complex.exp
          ((Real.pi * Complex.I * (τ : ℂ) / (b.dualCoxeterNumber : ℂ)) *
            ((normalizedRootForm b ρ ρ : ℚ) : ℂ)) := by
    rw [Finset.sum_eq_single (1 : P.weylGroup)]
    · simp
    · intro w _ hw1
      have hnot : ρ - w • ρ ∉ b.dualCoxeterNumber • longRootSublattice b := by
        intro hmem
        rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hmem
        obtain ⟨γ, hγ, hEq⟩ := hmem
        have hsum : w • ρ + b.dualCoxeterNumber • γ = ρ := by
          rw [hEq, add_sub_cancel]
        exact hw1 (eq_one_and_zero_of_weylGroup_smul_weylVector_add_dualCoxeterNumber b hγ hsum).1
      simp [hnot]
    · intro h1; exact absurd (@Finset.mem_univ _ (fintypeWeylGroup (P := P)) 1) h1
  rw [hsingle] at hzero
  exact Complex.exp_ne_zero _ hzero

/-- The finite quotient $P_{\mathrm{wt}} / k M_{\mathrm{long}}$ of the finite weight lattice by
$k$ times the long-root sublattice. -/
abbrev WeightLatticeModScaledLongRoot (k : ℤ) :=
  (finiteWeightLattice b) ⧸
    (k • longRootSublattice b).comap (finiteWeightLattice b).subtype

/-- Finiteness (`Fintype`) of $P_{\mathrm{wt}} / k M_{\mathrm{long}}$ for any positive integer
$k \ge 1$. -/
@[instance_reducible]
def fintypeWeightLatticeModScaledLongRoot [P.IsRootSystem] {k : ℤ}
    (hk : 1 ≤ k) : Fintype (WeightLatticeModScaledLongRoot b k) :=
  @Fintype.ofFinite _ (finite_weightLattice_quotient_zsmul_longRootSublattice b k hk)

/-- Finiteness (`Fintype`) of the set $P_+^k$ of level-$k$ integrable dominant weights. -/
instance fintypeIntegrableDominantWeight [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (k : ℤ) :
    Fintype {Λ' : AffineWeight M // IsIntegrableDominantWeight b k Λ'} :=
  @Fintype.ofFinite _ (finite_integrableDominantWeight b k)

private lemma quot_scaledLongRoot_eq_iff {k : ℤ} (x y : finiteWeightLattice b) :
    (QuotientAddGroup.mk x : WeightLatticeModScaledLongRoot b k) = QuotientAddGroup.mk y ↔
      ∃ γ ∈ longRootSublattice b, (y : M) = (x : M) + k • γ := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
    AddSubgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨γ, hγ, hEq⟩
    refine ⟨γ, hγ, ?_⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hEq
    exact eq_add_of_neg_add_eq hEq.symm
  · rintro ⟨γ, hγ, hEq⟩
    refine ⟨γ, hγ, ?_⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    exact (neg_add_eq_of_eq_add hEq).symm

/-- The Fourier pairing character $\exp\!\left(\frac{2\pi i (\bar{\lambda} \mid q')}{k}\right)$
for $\bar{\lambda} \in P_{\mathrm{wt}}$ and $q' \in P_{\mathrm{wt}} / k M_{\mathrm{long}}$,
well-defined because $(P_{\mathrm{wt}} \mid M_{\mathrm{long}}) \subseteq \mathbb{Z}$. -/
def weightModLongRootPairingChar [P.IsRootSystem] (k : ℤ) (hk : 1 ≤ k) {x : M}
    (hx : x ∈ finiteWeightLattice b) (q' : WeightLatticeModScaledLongRoot b k) : ℂ :=
  Quotient.liftOn q'
    (fun y : finiteWeightLattice b ↦
      Complex.exp
        (2 * Real.pi * Complex.I *
          ((normalizedRootForm b x (y : M) : ℚ) : ℂ) / (k : ℂ)))
    (fun y₁ y₂ hrel ↦ by
      have hquot :
          (QuotientAddGroup.mk y₁ : WeightLatticeModScaledLongRoot b k) =
            QuotientAddGroup.mk y₂ := Quotient.sound hrel
      obtain ⟨γ, hγ, hEq⟩ := (quot_scaledLongRoot_eq_iff b y₁ y₂).mp hquot
      obtain ⟨z, hz⟩ :=
        normalizedRootForm_mem_int_of_mem_finiteWeightLattice_of_mem_longRootSublattice b hx hγ
      have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have harg :
          2 * Real.pi * Complex.I * ((normalizedRootForm b x (y₂ : M) : ℚ) : ℂ) / (k : ℂ) =
            2 * Real.pi * Complex.I * ((normalizedRootForm b x (y₁ : M) : ℚ) : ℂ) / (k : ℂ) +
              (z : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hEq, map_add, map_zsmul, zsmul_eq_mul, hz]
        push_cast
        field_simp [hk_ne]
      rw [harg]
      exact (Complex.exp_periodic.int_mul z _).symm)

lemma weightModLongRootPairingChar_mk [P.IsRootSystem] (k : ℤ) (hk : 1 ≤ k) {x : M}
    (hx : x ∈ finiteWeightLattice b) (y : finiteWeightLattice b) :
    weightModLongRootPairingChar b k hk hx (QuotientAddGroup.mk y) =
      Complex.exp
        (2 * Real.pi * Complex.I *
          ((normalizedRootForm b x (y : M) : ℚ) : ℂ) / (k : ℂ)) := by rfl

/-- Linear independence of the level-$k$ affine theta functions
$\{\Theta_{q, k}(\tau, \cdot)\}_{q \in P_{\mathrm{wt}} / k M_{\mathrm{long}}}$ over
$\mathbb{C}$ for any $k \ge 1$ and $\tau \in \mathbb{H}$. -/
theorem affineThetaFunction_linearIndependent [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] {k : ℤ} (hk : 1 ≤ k) (τ : UpperHalfPlane)
    (a : WeightLatticeModScaledLongRoot b k → ℂ)
    (h : ∀ η : b.support → ℂ,
      ∑ q ∈ @Finset.univ _ (fintypeWeightLatticeModScaledLongRoot b hk),
        a q * affineThetaFunction b k ((Quotient.out q : finiteWeightLattice b) : M) τ η = 0) :
    ∀ q, a q = 0 := by
  classical
  intro q₀
  let μ_cube : Measure (b.support → ℝ) :=
    Measure.pi fun _ : b.support ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)
  let x₀ : finiteWeightLattice b := Quotient.out q₀
  have hzero : ∫ x : b.support → ℝ,
      (∑ q ∈ @Finset.univ _ (fintypeWeightLatticeModScaledLongRoot b hk),
        a q * affineThetaFunction b k ((Quotient.out q : finiteWeightLattice b) : M) τ
          (fun i ↦ (x i : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I *
          coweightPairingComplex b (x₀ : M) (fun i ↦ (x i : ℂ))) ∂μ_cube = 0 := by
    simp [h]
  simp_rw [Finset.sum_mul, mul_assoc (a _)] at hzero
  rw [MeasureTheory.integral_finsetSum] at hzero
  · have hterm (q : WeightLatticeModScaledLongRoot b k) :
        ∫ x : b.support → ℝ,
          a q * (affineThetaFunction b k ((Quotient.out q : finiteWeightLattice b) : M) τ
              (fun i ↦ (x i : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              coweightPairingComplex b (x₀ : M) (fun i ↦ (x i : ℂ)))) ∂μ_cube =
          a q * (if (x₀ : M) - ((Quotient.out q : finiteWeightLattice b) : M) ∈
              k • longRootSublattice b then
            Complex.exp
              ((Real.pi * Complex.I * (τ : ℂ) / (k : ℂ)) *
                ((normalizedRootForm b (x₀ : M) (x₀ : M) : ℚ) : ℂ))
          else 0) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact integral_affineThetaFunction_mul_exp_neg_coweightPairingComplex b hk
        x₀.property (Quotient.out q).property τ
    simp_rw [hterm] at hzero
    rw [Finset.sum_eq_single q₀] at hzero
    · have hself : (x₀ : M) - ((Quotient.out q₀ : finiteWeightLattice b) : M) ∈
          k • longRootSublattice b := by simp [x₀]
      simp only [hself, ↓reduceIte] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right (Complex.exp_ne_zero _)
    · intro q _ hq
      have hnot : (x₀ : M) - ((Quotient.out q : finiteWeightLattice b) : M) ∉
          k • longRootSublattice b := by
        intro hmem
        apply hq
        rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hmem
        obtain ⟨γ, hγ, hEq⟩ := hmem
        have hmk : (QuotientAddGroup.mk (Quotient.out q) : WeightLatticeModScaledLongRoot b k) =
            QuotientAddGroup.mk x₀ :=
          (quot_scaledLongRoot_eq_iff b (Quotient.out q) x₀).mpr
            ⟨γ, hγ, eq_add_of_sub_eq' hEq.symm⟩
        exact (Quotient.out_eq q).symm.trans (hmk.trans (Quotient.out_eq q₀))
      simp [hnot]
    · intro hq₀
      exact absurd (@Finset.mem_univ _ (fintypeWeightLatticeModScaledLongRoot b hk) q₀) hq₀
  · intro q _
    exact (integrable_affineThetaFunction_mul_exp b hk (x₀ : M)
      ((Quotient.out q : finiteWeightLattice b) : M) τ).const_mul _

/-- Cancellation of the Weyl–Kac denominator in a linear combination of level-$k$ affine theta
functions: if $A_{\bar{\rho}, h^\vee}(\tau, \eta) \sum_q a_q \Theta_{q, k}(\tau, \eta) = 0$
for all $\eta$, then $a_q = 0$ for all $q \in P_{\mathrm{wt}} / k M_{\mathrm{long}}$. -/
theorem eq_zero_of_weylKacDenominator_mul_sum_affineThetaFunction_eq_zero
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    {k : ℤ} (hk : 1 ≤ k) (τ : UpperHalfPlane)
    (a : WeightLatticeModScaledLongRoot b k → ℂ)
    (h : ∀ η : b.support → ℂ,
      weylKacDenominator b τ η *
        (∑ q ∈ @Finset.univ _ (fintypeWeightLatticeModScaledLongRoot b hk),
          a q * affineThetaFunction b k ((Quotient.out q : finiteWeightLattice b) : M) τ η) = 0) :
    ∀ q, a q = 0 := by
  obtain ⟨η₀, hη₀⟩ := exists_weylKacDenominator_ne_zero b τ
  refine affineThetaFunction_linearIndependent b hk τ a fun η₁ ↦ ?_
  let g : ℂ → ℂ := fun t ↦ weylKacDenominator b τ (η₀ + t • (η₁ - η₀))
  let F : ℂ → ℂ := fun t ↦
    ∑ q ∈ @Finset.univ _ (fintypeWeightLatticeModScaledLongRoot b hk),
      a q * affineThetaFunction b k ((Quotient.out q : finiteWeightLattice b) : M) τ
        (η₀ + t • (η₁ - η₀))
  have hg_diff : Differentiable ℂ g :=
    differentiable_weylKacDenominator_line b τ η₀ (η₁ - η₀)
  have hF_diff : Differentiable ℂ F :=
    Differentiable.fun_sum fun q _ ↦
      (differentiable_affineThetaFunction_line b hk
        ((Quotient.out q : finiteWeightLattice b) : M) τ η₀ (η₁ - η₀)).const_mul _
  have hg0 : g 0 ≠ 0 := by simpa [g] using hη₀
  have hg_ev : ∀ᶠ t in 𝓝 (0 : ℂ), g t ≠ 0 :=
    hg_diff.continuous.continuousAt.eventually_ne hg0
  have hF_ev : F =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hg_ev] with t ht
    exact (mul_eq_zero.mp (h (η₀ + t • (η₁ - η₀)))).resolve_left ht
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    hF_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hF_zero := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) hF_ev (Set.mem_univ (1 : ℂ))
  simpa [F] using hF_zero

end WeylKacAndQuotient

/-! ### 3. Kac–Peterson String Functions and Uniqueness -/

section StringFunctionsSec

variable {ι M N : Type*} [Fintype ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- Characterization of a Kac–Peterson string-function family $c^\Lambda_\lambda(\tau)$
($\lambda \in \mathfrak{h}^*$) for an affine weight $\Lambda$ at integer level $k \ge 1$
via weight-lattice support (vanishing unless $\lambda.\mathrm{level} = k$ and
$\bar{\lambda} \in P_{\mathrm{wt}}$), strict null-root invariance (independence of
$\lambda.\mathrm{nullCoord}$, since shifting $\lambda \mapsto \lambda + m\delta$ shifts
$s_\Lambda(\lambda)$ by $-m$ and cancels the $q^m$ shift of the multiplicity sum),
$k M_{\mathrm{long}}$-translation invariance, and the Weyl–Kac character theta-function
decomposition. -/
def IsStringFunctionFamily [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (k : ℤ) (hk : 1 ≤ k) (Λ : AffineWeight M)
    (c : AffineWeight M → UpperHalfPlane → ℂ) : Prop :=
  (∀ lam : AffineWeight M,
    (lam.level ≠ k ∨ lam.finitePart ∉ finiteWeightLattice b) →
      ∀ τ : UpperHalfPlane, c lam τ = 0) ∧
  (∀ (lam : AffineWeight M) (a : ℚ) (τ : UpperHalfPlane),
    c ⟨lam.finitePart, lam.level, a⟩ τ = c lam τ) ∧
  (∀ (lam : AffineWeight M) (γ : M),
    γ ∈ longRootSublattice b → ∀ τ : UpperHalfPlane,
      c ⟨lam.finitePart + k • γ, lam.level, lam.nullCoord⟩ τ = c lam τ) ∧
  (∀ (τ : UpperHalfPlane) (η : b.support → ℂ),
    weylKacDenominator b τ η *
      (∑ q ∈ @Finset.univ _ (fintypeWeightLatticeModScaledLongRoot b hk),
        c ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ τ *
          affineThetaFunction b k ((Quotient.out q : finiteWeightLattice b) : M) τ η) =
      weylKacNumerator b k Λ τ η)

lemma isStringFunctionFamily_def [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (k : ℤ) (hk : 1 ≤ k) (Λ : AffineWeight M)
    (c : AffineWeight M → UpperHalfPlane → ℂ) :
    IsStringFunctionFamily b k hk Λ c ↔
      (∀ lam : AffineWeight M,
        (lam.level ≠ k ∨ lam.finitePart ∉ finiteWeightLattice b) →
          ∀ τ : UpperHalfPlane, c lam τ = 0) ∧
      (∀ (lam : AffineWeight M) (a : ℚ) (τ : UpperHalfPlane),
        c ⟨lam.finitePart, lam.level, a⟩ τ = c lam τ) ∧
      (∀ (lam : AffineWeight M) (γ : M),
        γ ∈ longRootSublattice b → ∀ τ : UpperHalfPlane,
          c ⟨lam.finitePart + k • γ, lam.level, lam.nullCoord⟩ τ = c lam τ) ∧
      (∀ (τ : UpperHalfPlane) (η : b.support → ℂ),
        weylKacDenominator b τ η *
          (∑ q ∈ @Finset.univ _ (fintypeWeightLatticeModScaledLongRoot b hk),
            c ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ τ *
              affineThetaFunction b k ((Quotient.out q : finiteWeightLattice b) : M) τ η) =
          weylKacNumerator b k Λ τ η) := by rfl

/-- **Uniqueness of Kac–Peterson string functions**: for any finite reduced irreducible
crystallographic root system over $\mathbb{Q}$, integer level $k \ge 1$, and affine weight
$\Lambda$, at most one family $c^\Lambda_\lambda : \mathbb{H} \to \mathbb{C}$ satisfies
`IsStringFunctionFamily b k hk Λ`. -/
theorem IsStringFunctionFamily.unique [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] {k : ℤ} {hk : 1 ≤ k} {Λ : AffineWeight M}
    {c₁ c₂ : AffineWeight M → UpperHalfPlane → ℂ}
    (h₁ : IsStringFunctionFamily b k hk Λ c₁) (h₂ : IsStringFunctionFamily b k hk Λ c₂) :
    c₁ = c₂ := by
  funext lam τ
  by_cases hsupp : lam.level = k ∧ lam.finitePart ∈ finiteWeightLattice b
  · obtain ⟨hlev, hwt⟩ := hsupp
    have hdiff_zero : ∀ q : WeightLatticeModScaledLongRoot b k,
        c₁ ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ τ -
          c₂ ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ τ = 0 := by
      refine eq_zero_of_weylKacDenominator_mul_sum_affineThetaFunction_eq_zero b hk τ _ fun η ↦ ?_
      have hsub := congrArg₂ (· - ·) (h₁.2.2.2 τ η) (h₂.2.2.2 τ η)
      rw [sub_self, ← mul_sub, ← Finset.sum_sub_distrib] at hsub
      convert hsub using 2
      exact Finset.sum_congr rfl fun q _ ↦ sub_mul _ _ _
    let q : WeightLatticeModScaledLongRoot b k := QuotientAddGroup.mk ⟨lam.finitePart, hwt⟩
    have hq_eq : (QuotientAddGroup.mk (Quotient.out q) : WeightLatticeModScaledLongRoot b k) =
        QuotientAddGroup.mk ⟨lam.finitePart, hwt⟩ := Quotient.out_eq q
    obtain ⟨γ, hγ, hlam_fin⟩ :=
      (quot_scaledLongRoot_eq_iff b (Quotient.out q) ⟨lam.finitePart, hwt⟩).mp hq_eq
    have hlam_eq : lam = ⟨lam.finitePart, k, lam.nullCoord⟩ := by
      ext <;> simp [hlev]
    have hshift₁ := h₁.2.1 ⟨lam.finitePart, k, 0⟩ lam.nullCoord τ
    have hshift₂ := h₂.2.1 ⟨lam.finitePart, k, 0⟩ lam.nullCoord τ
    have htrans₁ := h₁.2.2.1 ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ γ hγ τ
    have htrans₂ := h₂.2.2.1 ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ γ hγ τ
    have hbase : c₁ ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ τ =
        c₂ ⟨((Quotient.out q : finiteWeightLattice b) : M), k, 0⟩ τ :=
      sub_eq_zero.mp (hdiff_zero q)
    rw [hlam_eq, hshift₁, hshift₂]
    dsimp only at hlam_fin htrans₁ htrans₂
    rw [hlam_fin, htrans₁, htrans₂, hbase]
  · have hor : lam.level ≠ k ∨ lam.finitePart ∉ finiteWeightLattice b := by
      by_cases h1 : lam.level = k
      · exact Or.inr (fun h2 ↦ hsupp ⟨h1, h2⟩)
      · exact Or.inl h1
    rw [h₁.1 lam hor τ, h₂.1 lam hor τ]

/-- The canonical Kac–Peterson string function $c^\Lambda_\lambda : \mathbb{H} \to \mathbb{C}$
attached to an affine weight $\Lambda$ of level $k$ and an affine weight $\lambda$. Returns the
unique `IsStringFunctionFamily` solution when one exists at level $k \ge 1$, and $0$ otherwise. -/
def stringFunction [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (k : ℤ) (Λ lam : AffineWeight M) (τ : UpperHalfPlane) : ℂ :=
  let _ := Classical.propDecidable
  if h : ∃ hk : 1 ≤ k, ∃ c, IsStringFunctionFamily b k hk Λ c then
    h.choose_spec.choose lam τ
  else 0

/-- Any family satisfying `IsStringFunctionFamily b k hk Λ` coincides with the canonical
`stringFunction b k Λ`. -/
theorem stringFunction_eq_of_isStringFunctionFamily [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] {k : ℤ} {hk : 1 ≤ k} {Λ : AffineWeight M}
    {c : AffineWeight M → UpperHalfPlane → ℂ}
    (hc : IsStringFunctionFamily b k hk Λ c) :
    stringFunction b k Λ = c := by
  have hex : ∃ hk' : 1 ≤ k, ∃ c', IsStringFunctionFamily b k hk' Λ c' := ⟨hk, c, hc⟩
  have huniq : hex.choose_spec.choose = c :=
    IsStringFunctionFamily.unique b hex.choose_spec.choose_spec hc
  funext lam τ
  simp only [stringFunction, dite_eq_left hex, huniq]

/-- Outside the existence domain of `IsStringFunctionFamily`, `stringFunction` vanishes. -/
theorem stringFunction_eq_zero_of_not_exists [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] (k : ℤ) (Λ lam : AffineWeight M)
    (h : ¬ ∃ hk : 1 ≤ k, ∃ c, IsStringFunctionFamily b k hk Λ c) (τ : UpperHalfPlane) :
    stringFunction b k Λ lam τ = 0 := by
  simp [stringFunction, h]

/-- At level $k = 0$, `stringFunction b 0 Λ lam τ` vanishes identically. -/
theorem stringFunction_level_zero [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (Λ lam : AffineWeight M) (τ : UpperHalfPlane) :
    stringFunction b 0 Λ lam τ = 0 :=
  stringFunction_eq_zero_of_not_exists b 0 Λ lam (by rintro ⟨hk, _⟩; omega) τ

end StringFunctionsSec

/-! ### 4. Boundary and Sharpness Lemmas -/

section Sharpness

variable {ι M N : Type*} [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- Hypothesis sharpness of `IsIntegrableDominantWeight`: negating a fundamental weight yields a
level-$1$ weight that is not integrable dominant. -/
theorem not_isIntegrableDominantWeight_neg_fundamentalWeight [P.IsRootSystem]
    (i : b.support) :
    ¬ IsIntegrableDominantWeight b 1 ⟨-fundamentalWeight b i, 1, 0⟩ := by
  intro h
  obtain ⟨_, _, _, _, hdom, _⟩ := (isIntegrableDominantWeight_def b 1 _).mp h
  have hi := hdom i
  dsimp only at hi
  rw [map_neg, coroot'_fundamentalWeight_self b i] at hi
  linarith

/-- Hypothesis sharpness of level matching in `IsIntegrableDominantWeight`: a weight with
`Λ.level ≠ k` cannot belong to $P_+^k$. -/
theorem not_isIntegrableDominantWeight_of_level_ne
    {k : ℤ} {Λ : AffineWeight M} (h : Λ.level ≠ k) :
    ¬ IsIntegrableDominantWeight b k Λ :=
  fun hΛ ↦ h ((isIntegrableDominantWeight_def b k Λ).mp hΛ).2.1

omit [Finite ι] in
/-- Hypothesis sharpness of $1 \le k$ in `stringExponent_add_zsmul_nullRoot`: at level $k = 0$,
shifting $\lambda = 0$ by $\delta$ leaves `stringExponent b 0 0` unchanged ($0 \ne -1$) because
the $1/(2k)$ term degenerates at $k = 0$. -/
theorem stringExponent_level_zero_nullRoot_shift_ne [Fintype ι] :
    stringExponent b 0 0 (0 + (1 : ℤ) • nullRoot) ≠ stringExponent b 0 0 0 - 1 := by
  rw [stringExponent_level_zero_zero, stringExponent_def]
  simp [affineForm_def]

end Sharpness

end PaperLib.AffineKacMoody
