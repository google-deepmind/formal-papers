module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CharacteristicsModular
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerchTheta

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Symmetries and Modular Transformations of Higher-Level Appell–Lerch Functions

This module proves the lattice period-shift, variable-swap, and negation symmetries as well as
the modular $T$- and $S$-transformations for the level-$M$ Appell–Lerch function
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ (`ModularForm.appellPsi`) and the modular $T$-shift for
Dedekind's $\eta$.

## Main declarations

- `appellPsi_one_zero_add_int_mul`, `appellPsi_one_zero_neg_pair_swap`,
  `appellPsi_one_zero_swap`, `appellPsi_one_zero_neg_pair`: lattice period-shift, swap, and negation
  symmetries.
- `eta_add_one`, `appellPsi_one_zero_T_transform`, `appellPsi_one_zero_T_transform_half`,
  `appellPsi_one_int_T_transform`, `appellPsi_one_zero_S_transform`,
  `appellPsi_one_int_S_transform`: modular $T$- and $S$-transformations.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real ModularForm

namespace ModularForm

private lemma mem_lattice_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice ↔ ∃ a b : ℤ, (a : ℂ) * τ + b = z := by
  simp [PeriodPair.mem_lattice, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]

private lemma notMem_lattice_of_add {τ w w' : ℂ} (hτ : 0 < τ.im) (a b : ℤ)
    (heq : w' = w + a * τ + b) (hw : w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    w' ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := (mem_lattice_iff hτ _).mp h
  exact hw ((mem_lattice_iff hτ _).mpr ⟨x - a, y - b, by push_cast; linear_combination hxy + heq⟩)


private lemma tendsto_affine_nhdsWithin_ne {a c w₀ y : ℂ} (ha : a ≠ 0) (hy : a * w₀ + c = y) :
    Tendsto (fun w ↦ a * w + c) (𝓝[≠] w₀) (𝓝[≠] y) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id |>.add
    continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp [hy]),
    ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw heq
  exact hw (mul_left_cancel₀ ha (by change a * w + c = y at heq; linear_combination heq - hy))

private lemma eq_zpow_mul_of_step_add {g : ℂ → ℂ} {ω s : ℂ} (hs : s ≠ 0)
    (hstep : ∀ w, g (w + ω) = s * g w) (k : ℤ) (w : ℂ) : g (w + k * ω) = s ^ k * g w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢; rw [show w + ((m : ℂ) + 1) * ω = (w + m * ω) + ω by ring, hstep, ih,
      zpow_add₀ hs, zpow_one]; ring
  | pred m ih =>
    push_cast at ih ⊢; have h := hstep (w + (-(m : ℂ) - 1) * ω)
    rw [show w + (-(m : ℂ) - 1) * ω + ω = w + (-(m : ℂ)) * ω by ring, ih,
      show s ^ (-m : ℤ) = s * s ^ (-m - 1 : ℤ) by rw [← zpow_one_add₀ hs]; congr 1; ring,
      mul_assoc] at h; exact (mul_left_cancel₀ hs h).symm


private lemma differentiableAt_sub_div_jacobiTheta11_affine {σ : ℂ} (hσ : 0 < σ.im)
    (a c w₀ : ℂ) (l : ℤ) (ha : a ≠ 0) (h0 : a * w₀ + c = l) :
    DifferentiableAt ℂ
      (fun w ↦ if w = w₀ then ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a)⁻¹
        else (w - w₀) / jacobiTheta11 σ (a * w + c)) w₀ := by
  let L := UpperHalfPlane.periodPair ⟨σ, hσ⟩
  let f : ℂ → ℂ := fun w ↦ if w = w₀ then ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a)⁻¹
    else (w - w₀) / jacobiTheta11 σ (a * w + c)
  have hD_ne : (-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (mul_ne_zero (by simp [Real.pi_ne_zero]) (pow_ne_zero 3 (eta_ne_zero hσ)))) ha
  have hth_l : jacobiTheta11 σ (l : ℂ) = 0 := by
    rw [← zero_add (l : ℂ), jacobiTheta11_add_int, jacobiTheta11_zero, mul_zero]
  have hd_on : ∀ᶠ w in 𝓝[≠] w₀, DifferentiableAt ℂ f w := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_affine_nhdsWithin_ne ha h0).eventually
      (L.eventually_notMem_lattice l)] with w hw hwL
    have hopen : IsOpen {u : ℂ | u ≠ w₀ ∧ a * u + c ∉ L.lattice} := isOpen_ne.inter
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id |>.add
        continuous_const))
    refine ((differentiableAt_id.sub_const w₀).div ((differentiable_jacobiTheta11 hσ).comp
      ((differentiable_const a |>.mul differentiable_id).add (differentiable_const c)) w)
      (jacobiTheta11_ne_zero hσ hwL)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hw, hwL⟩] with u hu; simp [f, hu.1]
  have hc_at : ContinuousAt f w₀ := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hf0 : f w₀ = ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a)⁻¹ := by simp [f]
    rw [hf0]
    have hslope : Tendsto (fun w ↦ jacobiTheta11 σ (a * w + c) / (w - w₀)) (𝓝[≠] w₀)
        (𝓝 ((-1 : ℂ) ^ l * (-2 * π * η σ ^ 3) * a)) :=
      ((hasDerivAt_jacobiTheta11_affine hσ a c w₀ l h0).tendsto_slope).congr
        fun w ↦ by simp [slope_def_field, h0, hth_l, div_eq_inv_mul]
    refine (hslope.inv₀ hD_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw; simp [f, show w ≠ w₀ from hw, inv_div]
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd_on
    hc_at).differentiableAt

/-! ### 4. Lattice Period-Shift, Swap, and Negation Symmetries -/

/-- Lattice period-shift symmetry in $(j, k) \mapsto (j + a M, k + b M)$ for
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$. -/
theorem appellPsi_one_zero_add_int_mul {M : ℕ} (hM : 0 < M) (ε j k : ℝ) (a b : ℤ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε (j + a * M) (k + b * M) τ z₁ z₂ t =
      cexp (2 * π * I * ((a : ℂ) - b) * ε) * appellPsi M 1 0 ε j k τ z₁ z₂ t := by
  have hMτ := im_natCast_mul_pos hM hτ; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
    appellPsi_one_int_eq hM 0 ε (j + a * M) (k + b * M) hτ z₁ z₂ t
      (notMem_lattice_of_add hMτ a 0 (by push_cast; ring) hz₁)
      (notMem_lattice_of_add hMτ b 0 (by push_cast; ring) hz₂),
    appellPsi_one_int_eq hM 0 ε j k hτ z₁ z₂ t hz₁ hz₂]
  set σ : ℂ := (M : ℂ) * τ; set w₁ : ℂ := z₁ + j * τ + ε
  set w₂ : ℂ := z₂ + k * τ - ε; set w₁₂ : ℂ := z₁ + z₂ + (j + k) * τ
  rw [show z₁ + ((j + a * M : ℝ) : ℂ) * τ + ε = w₁ + a * σ by push_cast; ring,
    show z₂ + ((k + b * M : ℝ) : ℂ) * τ - ε = w₂ + b * σ by push_cast; ring,
    show z₁ + z₂ + (((j + a * M : ℝ) : ℂ) + ((k + b * M : ℝ) : ℂ)) * τ =
      w₁₂ + ((a + b : ℤ) : ℂ) * σ by push_cast; ring,
    jacobiTheta11_add_int_mul_tau σ w₁₂ (a + b), jacobiTheta11_add_int_mul_tau σ w₁ a,
    jacobiTheta11_add_int_mul_tau σ w₂ b]
  set E₁₂ := cexp (-π * I * ((a + b : ℤ) : ℂ) ^ 2 * σ - 2 * π * I * ((a + b : ℤ) : ℂ) * w₁₂)
  set E₁ := cexp (-π * I * (a : ℂ) ^ 2 * σ - 2 * π * I * (a : ℂ) * w₁)
  set E₂ := cexp (-π * I * (b : ℂ) ^ 2 * σ - 2 * π * I * (b : ℂ) * w₂)
  set P_L := cexp (2 * π * I * (((j + a * M : ℝ) : ℂ) * ((k + b * M : ℝ) : ℂ) * τ +
    ((k + b * M : ℝ) : ℂ) * z₁ + ((j + a * M : ℝ) : ℂ) * z₂ - t) / M)
  have hexp : P_L * (E₁₂ / (E₁ * E₂)) = cexp (2 * π * I * ((a : ℂ) - b) * ε) *
      cexp (2 * π * I * (j * k * τ + k * z₁ + j * z₂ - t) / M) := by
    rw [← mul_div_assoc, div_eq_iff (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]
    dsimp only [P_L, E₁₂, E₁, E₂]; simp_rw [← Complex.exp_add]
    congr 1; simp only [σ, w₁, w₂, w₁₂]; push_cast; field_simp [hM0]; ring
  rw [show η σ ^ 3 * ((-1 : ℂ) ^ (a + b) * E₁₂ * jacobiTheta11 σ w₁₂) /
        (((-1 : ℂ) ^ a * E₁ * jacobiTheta11 σ w₁) * ((-1 : ℂ) ^ b * E₂ * jacobiTheta11 σ w₂)) =
      (E₁₂ / (E₁ * E₂)) * (η σ ^ 3 * jacobiTheta11 σ w₁₂ /
        (jacobiTheta11 σ w₁ * jacobiTheta11 σ w₂)) by
      rw [zpow_add₀ (by norm_num) a b]
      field_simp [jacobiTheta11_ne_zero hMτ hz₁, jacobiTheta11_ne_zero hMτ hz₂,
        zpow_ne_zero a (by norm_num : (-1 : ℂ) ≠ 0), zpow_ne_zero b (by norm_num : (-1 : ℂ) ≠ 0)],
    ← mul_assoc, mul_assoc (-I) P_L, hexp]; ring

private lemma notMem_lattice_neg_pair {L : PeriodPair} {ε j : ℝ} {τ z : ℂ}
    (hz : -z + j * τ + ε ∉ L.lattice) : z + ((-j : ℝ) : ℂ) * τ - ε ∉ L.lattice := fun h ↦ by
  have hn := L.lattice.neg_mem h
  rw [show -(z + ((-j : ℝ) : ℂ) * τ - ε) = -z + j * τ + ε by push_cast; ring] at hn; exact hz hn

/-- Combined negation and $(j, k) \leftrightarrow (-k, -j)$, $(z_1, z_2) \leftrightarrow (z_2, z_1)$
symmetry for $\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$. -/
theorem appellPsi_one_zero_neg_pair_swap {M : ℕ} (hM : 0 < M) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : -z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : -z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k τ (-z₁) (-z₂) t = -appellPsi M 1 0 ε (-k) (-j) τ z₂ z₁ t := by
  have hz₁' : z₂ + ((-k : ℝ) : ℂ) * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice := by
    simpa [sub_neg_eq_add] using
      notMem_lattice_neg_pair (ε := -ε) (by simpa [sub_eq_add_neg] using hz₂)
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
    appellPsi_one_int_eq hM 0 ε j k hτ (-z₁) (-z₂) t hz₁ hz₂,
    appellPsi_one_int_eq hM 0 ε (-k) (-j) hτ z₂ z₁ t hz₁' (notMem_lattice_neg_pair hz₁),
    show -z₁ + -z₂ + (j + k) * τ = -(z₂ + z₁ + ((-k : ℝ) + (-j : ℝ)) * τ) by push_cast; ring,
    show -z₁ + j * τ + ε = -(z₁ + ((-j : ℝ) : ℂ) * τ - ε) by push_cast; ring,
    show -z₂ + k * τ - ε = -(z₂ + ((-k : ℝ) : ℂ) * τ + ε) by push_cast; ring,
    show (j : ℂ) * k * τ + k * (-z₁) + j * (-z₂) - t = ((-k : ℝ) : ℂ) * ((-j : ℝ) : ℂ) * τ +
      ((-j : ℝ) : ℂ) * z₂ + ((-k : ℝ) : ℂ) * z₁ - t by push_cast; ring,
    jacobiTheta11_neg, jacobiTheta11_neg, jacobiTheta11_neg]; ring

/-- Swap symmetry $(j, k) \leftrightarrow (k, j)$, $(z_1, z_2) \leftrightarrow (z_2, z_1)$ for
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$ when $2\varepsilon \in \mathbb{Z}$. -/
theorem appellPsi_one_zero_swap {M : ℕ} (hM : 0 < M) (ε j k : ℝ) (hε : ∃ p : ℤ, 2 * ε = p)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₂ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₁ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k τ z₂ z₁ t = appellPsi M 1 0 ε k j τ z₁ z₂ t := by
  obtain ⟨p, hp⟩ := hε; have hpc : (2 : ℂ) * ε = p := by exact_mod_cast hp
  have hMτ := im_natCast_mul_pos hM hτ
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, appellPsi_one_int_eq hM 0 ε j k hτ z₂ z₁ t hz₁ hz₂,
    appellPsi_one_int_eq hM 0 ε k j hτ z₁ z₂ t
      (notMem_lattice_of_add hMτ 0 p (by linear_combination hpc) hz₂)
      (notMem_lattice_of_add hMτ 0 (-p) (by push_cast; linear_combination -hpc) hz₁),
    show z₂ + j * τ + ε = (z₂ + j * τ - ε) + p by linear_combination hpc,
    show z₁ + k * τ - ε = (z₁ + k * τ + ε) + ((-p : ℤ) : ℂ) by push_cast; linear_combination -hpc,
    jacobiTheta11_add_int _ _ p, jacobiTheta11_add_int _ _ (-p),
    show ((-1 : ℂ) ^ p * jacobiTheta11 (M * τ) (z₂ + j * τ - ε)) *
        ((-1 : ℂ) ^ (-p) * jacobiTheta11 (M * τ) (z₁ + k * τ + ε)) =
      ((-1 : ℂ) ^ p * (-1 : ℂ) ^ (-p)) * (jacobiTheta11 (M * τ) (z₁ + k * τ + ε) *
        jacobiTheta11 (M * τ) (z₂ + j * τ - ε)) by ring,
    ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul,
    show z₂ + z₁ + (j + k) * τ = z₁ + z₂ + (k + j) * τ by ring,
    show (j : ℂ) * k * τ + k * z₂ + j * z₁ - t = k * j * τ + j * z₁ + k * z₂ - t by ring]

/-- Negation symmetry for $\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$ when $2\varepsilon \in \mathbb{Z}$.
-/
theorem appellPsi_one_zero_neg_pair {M : ℕ} (hM : 0 < M) (ε j k : ℝ) (hε : ∃ p : ℤ, 2 * ε = p)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : -z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : -z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k τ (-z₁) (-z₂) t = -appellPsi M 1 0 ε (-j) (-k) τ z₁ z₂ t := by
  have hz₁' : z₂ + ((-k : ℝ) : ℂ) * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice := by
    simpa [sub_neg_eq_add] using
      notMem_lattice_neg_pair (ε := -ε) (by simpa [sub_eq_add_neg] using hz₂)
  rw [appellPsi_one_zero_neg_pair_swap hM ε j k hτ z₁ z₂ t hz₁ hz₂,
    appellPsi_one_zero_swap hM ε (-k) (-j) hε hτ z₁ z₂ t hz₁' (notMem_lattice_neg_pair hz₁)]

/-! ### 5. Modular $T$- and $S$-Transformations -/

/-- Modular $T$-transformation of Dedekind's $\eta$:
$\eta(\tau + 1) = e^{\pi i / 12}\,\eta(\tau)$. -/
theorem eta_add_one (τ : ℂ) : η (τ + 1) = cexp (π * I / 12) * η τ := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    show ∏' n : ℕ, (1 - cexp (2 * π * I * (τ + 1)) ^ (n + 1)) =
      ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) from tprod_congr fun n ↦ by
      rw [show 2 * π * I * (τ + 1) = 2 * π * I * τ + ((1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one],
    show cexp (2 * π * I * (τ + 1) / 24) = cexp (π * I / 12) * cexp (2 * π * I * τ / 24) by
      rw [← Complex.exp_add]; congr 1; ring, mul_assoc]

private lemma eta_add_natCast (σ : ℂ) (M : ℕ) : η (σ + M) = cexp (M * π * I / 12) * η σ := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, eta_add_one, ih, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma jacobiTheta11_add_natCast (σ w : ℂ) (M : ℕ) :
    jacobiTheta11 (σ + M) w = cexp (M * π * I / 4) * jacobiTheta11 σ w := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, jacobiTheta11_add_one, ih, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring

private lemma mem_lattice_natCast_mul_add_one_iff {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im)
    (w : ℂ) :
    w ∈ (UpperHalfPlane.periodPair ⟨(M : ℂ) * (τ + 1),
        im_natCast_mul_pos hM (by simpa using hτ)⟩).lattice ↔
      w ∈ (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice := by
  rw [mem_lattice_iff, mem_lattice_iff]; constructor <;> rintro ⟨a, b, rfl⟩
  · exact ⟨a, b + a * M, by push_cast; ring⟩
  · exact ⟨a, b - a * M, by push_cast; ring⟩

private lemma notMem_lattice_T_shift {M : ℕ} (hM : 0 < M) {ε ε' j k : ℝ}
    {p n₁ n₂ : ℤ} (hp : 2 * ε' = p) (hn₁ : j - ε' = n₁) (hn₂ : k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) {z₁ z₂ : ℂ}
    (hz₁ : z₁ + j * τ + (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    (z₁ + j * (τ + 1) + ε ∉ (UpperHalfPlane.periodPair ⟨(M : ℂ) * (τ + 1),
        im_natCast_mul_pos hM (by simpa using hτ)⟩).lattice) ∧
      (z₂ + k * (τ + 1) - ε ∉ (UpperHalfPlane.periodPair ⟨(M : ℂ) * (τ + 1),
        im_natCast_mul_pos hM (by simpa using hτ)⟩).lattice) := by
  have hε'c : (2 : ℂ) * ε' = p := by exact_mod_cast hp
  have hjc : (j : ℂ) = ε' + n₁ := by exact_mod_cast (by linarith : j = ε' + n₁)
  have hkc : (k : ℂ) = ε' + n₂ := by exact_mod_cast (by linarith : k = ε' + n₂)
  rw [mem_lattice_natCast_mul_add_one_iff hM hτ, mem_lattice_natCast_mul_add_one_iff hM hτ]
  have hMτ := im_natCast_mul_pos hM hτ
  exact ⟨notMem_lattice_of_add hMτ 0 n₁ (by push_cast; linear_combination hjc) hz₁,
    notMem_lattice_of_add hMτ 0 (p + n₂) (by push_cast; linear_combination hkc + hε'c) hz₂⟩

/-- Modular $T$-transformation $\tau \mapsto \tau + 1$ for
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$. -/
theorem appellPsi_one_zero_T_transform {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ)
    (hε' : ∃ p : ℤ, 2 * ε' = p) (hj : ∃ n₁ : ℤ, j - ε' = n₁) (hk : ∃ n₂ : ℤ, k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k (τ + 1) z₁ z₂ t =
      cexp (2 * π * I * j * k / M) * appellPsi M 1 0 (ε + ε') j k τ z₁ z₂ t := by
  obtain ⟨p, hp⟩ := hε'; obtain ⟨n₁, hn₁⟩ := hj; obtain ⟨n₂, hn₂⟩ := hk
  have hε'c : (2 : ℂ) * ε' = p := by exact_mod_cast hp
  have hjc : (j : ℂ) = ε' + n₁ := by exact_mod_cast (by linarith : j = ε' + n₁)
  have hkc : (k : ℂ) = ε' + n₂ := by exact_mod_cast (by linarith : k = ε' + n₂)
  have hMτ := im_natCast_mul_pos hM hτ
  obtain ⟨hz₁', hz₂'⟩ := notMem_lattice_T_shift hM hp hn₁ hn₂ hτ hz₁ hz₂
  have hz₁c : z₁ + j * τ + ((ε + ε' : ℝ) : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice := by push_cast; exact hz₁
  have hz₂c : z₂ + k * τ - ((ε + ε' : ℝ) : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, hMτ⟩).lattice := by push_cast; exact hz₂
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
    appellPsi_one_int_eq hM 0 ε j k (by simpa using hτ) z₁ z₂ t hz₁' hz₂',
    appellPsi_one_int_eq hM 0 (ε + ε') j k hτ z₁ z₂ t hz₁c hz₂c,
    show (M : ℂ) * (τ + 1) = (M : ℂ) * τ + (M : ℕ) by ring,
    show z₁ + j * (τ + 1) + ε = (z₁ + j * τ + ((ε + ε' : ℝ) : ℂ)) + (n₁ : ℂ) by
      push_cast; linear_combination hjc,
    show z₂ + k * (τ + 1) - ε = (z₂ + k * τ - ((ε + ε' : ℝ) : ℂ)) + ((p + n₂ : ℤ) : ℂ) by
      push_cast; linear_combination hkc + hε'c,
    show z₁ + z₂ + (j + k) * (τ + 1) = (z₁ + z₂ + (j + k) * τ) + ((p + n₁ + n₂ : ℤ) : ℂ) by
      push_cast; linear_combination (hjc + hkc) + hε'c,
    eta_add_natCast, jacobiTheta11_add_natCast, jacobiTheta11_add_natCast,
    jacobiTheta11_add_natCast, jacobiTheta11_add_int _ _ (p + n₁ + n₂),
    jacobiTheta11_add_int _ _ n₁, jacobiTheta11_add_int _ _ (p + n₂),
    show (cexp (M * π * I / 12) * η (M * τ)) ^ 3 = cexp (M * π * I / 4) * η (M * τ) ^ 3 by
      rw [mul_pow, ← exp_natCast_mul]; congr 2; push_cast; ring,
    show (-1 : ℂ) ^ (p + n₁ + n₂) = (-1 : ℂ) ^ n₁ * (-1 : ℂ) ^ (p + n₂) by
      rw [show p + n₁ + n₂ = n₁ + (p + n₂) by ring, zpow_add₀ (by norm_num)],
    show cexp (2 * π * I * (j * k * (τ + 1) + k * z₁ + j * z₂ - t) / M) =
      cexp (2 * π * I * j * k / M) * cexp (2 * π * I * (j * k * τ + k * z₁ + j * z₂ - t) / M) by
      rw [← Complex.exp_add]; congr 1; ring]
  field_simp [Complex.exp_ne_zero (M * π * I / 4), jacobiTheta11_ne_zero hMτ hz₁c,
    jacobiTheta11_ne_zero hMτ hz₂c, zpow_ne_zero n₁ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_ne_zero (p + n₂) (by norm_num : (-1 : ℂ) ≠ 0)]

/-- Half-integer specialization of the modular $T$-transformation for
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$ when $\varepsilon, \varepsilon' \in \{0, 1/2\}$. -/
theorem appellPsi_one_zero_T_transform_half {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ)
    (hε : ε = 0 ∨ ε = 1 / 2) (hε' : ε' = 0 ∨ ε' = 1 / 2)
    (hj : ∃ n₁ : ℤ, j - ε' = n₁) (hk : ∃ n₂ : ℤ, k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k (τ + 1) z₁ z₂ t =
      cexp (2 * π * I * j * k / M) *
        appellPsi M 1 0 (if ε = ε' then 0 else 1 / 2) j k τ z₁ z₂ t := by
  rw [appellPsi_one_zero_T_transform hM ε ε' j k
    (by rcases hε' with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩])
    hj hk hτ z₁ z₂ t hz₁ hz₂]
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · simp
  · norm_num
  · norm_num
  · rw [show (if (1 / 2 : ℝ) = 1 / 2 then (0 : ℝ) else 1 / 2) = 0 by simp,
      show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by norm_num, appellPsi_one_zero_eps_add_one]

/-- Modular $T$-transformation $\tau \mapsto \tau + 1$ for
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ with arbitrary integer $s \in \mathbb{Z}$. -/
theorem appellPsi_one_int_T_transform {M : ℕ} (hM : 0 < M) (s : ℤ) (ε ε' j k : ℝ)
    (hε' : ∃ p : ℤ, 2 * ε' = p) (hj : ∃ n₁ : ℤ, j - ε' = n₁) (hk : ∃ n₂ : ℤ, k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) ε j k (τ + 1) z₁ z₂ t =
      cexp (2 * π * I * j * k / M) * appellPsi M 1 (s : ℝ) (ε + ε') j k τ z₁ z₂ t := by
  obtain ⟨p, hp⟩ := hε'; obtain ⟨n₁, hn₁⟩ := hj; obtain ⟨n₂, hn₂⟩ := hk
  obtain ⟨hz₁', hz₂'⟩ := notMem_lattice_T_shift hM hp hn₁ hn₂ hτ hz₁ hz₂
  rw [appellPsi_one_int_eq_zero hM s ε j k (by simpa using hτ) z₁ z₂ t hz₁' hz₂',
    appellPsi_one_int_eq_zero hM s (ε + ε') j k hτ z₁ z₂ t (by push_cast; exact hz₁)
      (by push_cast; exact hz₂),
    appellPsi_one_zero_T_transform hM ε ε' j k ⟨p, hp⟩ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hτ z₁ z₂ t hz₁ hz₂]

/-! #### Modular $S$-Transformation -/

section STransform

private abbrev pLat {τ : ℂ} (hτ : 0 < τ.im) : Submodule ℤ ℂ :=
  (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice

private abbrev icoM (M : ℕ) : Finset ℤ := Finset.Ico (0 : ℤ) M

private lemma im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩

private lemma im_div_natCast_pos {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / M).im := by
  rw [show τ / (M : ℂ) = (((M : ℝ)⁻¹ : ℝ) : ℂ) * τ by push_cast; ring, im_ofReal_mul]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) hτ

private lemma differentiable_cexp_affine (a b : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ cexp (a * w + b)) :=
  Complex.differentiable_exp.comp ((differentiable_id.const_mul a).add_const b)

private lemma differentiable_jacobiTheta11_affine {σ : ℂ} (hσ : 0 < σ.im) (a b : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ jacobiTheta11 σ (a * w + b)) :=
  (differentiable_jacobiTheta11 hσ).comp ((differentiable_id.const_mul a).add_const b)

private lemma notMem_lattice_of_forall_Ico {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ a ∈ icoM M, z + a * τ ∉ pLat (im_natCast_mul_pos hM hτ)) : z ∉ pLat hτ := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := (mem_lattice_iff hτ z).mp h
  have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  have hdiv : (x : ℂ) + ((-x) % M : ℤ) = (-((-x) / M) : ℤ) * (M : ℂ) := by
    exact_mod_cast (by linarith [Int.mul_ediv_add_emod (-x) M] : x + (-x) % M = -((-x) / M) * M)
  refine hz ((-x) % M) (Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩)
    ((mem_lattice_iff (im_natCast_mul_pos hM hτ) _).mpr
      ⟨-((-x) / M), y, by rw [← hxy]; linear_combination -τ * hdiv⟩)

private lemma notMem_div_lattice_of_notMem {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : z ∉ pLat hτ) : z / M ∉ pLat (im_div_natCast_pos hM hτ) := fun h ↦ by
  obtain ⟨a, b, hab⟩ := (mem_lattice_iff (im_div_natCast_pos hM hτ) _).mp h
  exact hz ((mem_lattice_iff hτ z).mpr ⟨a, b * M, by
    push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne'] at hab; linear_combination hab⟩)

private lemma notMem_div_tau_lattice_of_notMem {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : z ∉ pLat hτ) : z / τ ∉ pLat (im_natCast_mul_pos hM (im_neg_one_div_pos hτ)) := fun h ↦ by
  obtain ⟨a, b, hab⟩ := (mem_lattice_iff _ _).mp h
  have hτ0 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  exact hz ((mem_lattice_iff hτ z).mpr ⟨b, -a * M, by
    push_cast; field_simp [hτ0] at hab ⊢; linear_combination hab⟩)

private lemma notMem_Ico_lattice_of_notMem {M : ℕ} (hM : 0 < M) {ε ε' : ℝ} {τ w : ℂ}
    (hτ : 0 < τ.im) (hw : w + (ε * τ + ε') ∉ pLat hτ) (a : ℤ) :
    w + ((ε : ℂ) + a) * τ + ε' ∉ pLat (im_natCast_mul_pos hM hτ) := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := (mem_lattice_iff (im_natCast_mul_pos hM hτ) _).mp h
  exact hw ((mem_lattice_iff hτ _).mpr ⟨x * M - a, y, by push_cast; linear_combination hxy⟩)

private lemma notMem_sub_left_of_notMem {ε ε' j : ℝ} {p n₁ : ℤ} (hp : 2 * ε' = p)
    (hj : j - ε' = n₁) {τ w : ℂ} (hτ : 0 < τ.im) (hw : w + (ε * τ + ε') ∉ pLat hτ) :
    w - j + ε * τ ∉ pLat hτ :=
  notMem_lattice_of_add hτ 0 (-(p + n₁)) (by
    have hpc : (2 : ℂ) * ε' = p := by exact_mod_cast hp
    have hjc : (j : ℂ) = ε' + n₁ := by exact_mod_cast (by linarith : j = ε' + n₁)
    push_cast; linear_combination -hjc - hpc) hw

private lemma notMem_sub_right_of_notMem {ε ε' k : ℝ} {q n₂ : ℤ} (hq : 2 * ε = q)
    (hk : k - ε' = n₂) {τ z : ℂ} (hτ : 0 < τ.im) (hz : z + (ε * τ - ε') ∉ pLat hτ) :
    z - k - ε * τ ∉ pLat hτ :=
  notMem_lattice_of_add hτ (-q) (-n₂) (by
    have hqc : (2 : ℂ) * ε = q := by exact_mod_cast hq
    have hkc : (k : ℂ) = ε' + n₂ := by exact_mod_cast (by linarith : k = ε' + n₂)
    push_cast; linear_combination -hkc - τ * hqc) hz

private lemma cexp_S_nonres {M : ℕ} (hM : 0 < M) {τ z : ℂ} (hτ : 0 < τ.im) (hz : z ∉ pLat hτ)
    (n : ℤ) : cexp (-2 * π * I * z / M) * cexp (-2 * π * I * n * (τ / M)) ≠ 1 := by
  rw [← Complex.exp_add, show -2 * π * I * z / M + -2 * π * I * n * (τ / M) =
    (-(z + n * τ) / M) * (2 * π * I) by ring, Ne, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hm' := mul_right_cancel₀ (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hm
  exact hz ((mem_lattice_iff hτ z).mpr ⟨-n, -m * M, by
    push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne'] at hm'; linear_combination hm'⟩)

private def appellSL_num (M : ℕ) (ε j k : ℝ) (τ z₂ w : ℂ) : ℂ :=
  -I * (τ / M) *
      cexp (2 * π * I * w * z₂ / (M * τ) + 2 * π * I * ε * (z₂ - w + j - k - ε * τ) / M) *
    (η (τ / M) ^ 3 * jacobiTheta11 (τ / M) ((w + z₂ - (j + k)) / M) /
      jacobiTheta11 (τ / M) ((z₂ - k - ε * τ) / M))

private def appellSL (M : ℕ) (ε j k : ℝ) (τ z₂ w : ℂ) : ℂ :=
  appellSL_num M ε j k τ z₂ w / jacobiTheta11 (τ / M) ((w - j + ε * τ) / M)

private def appellSR_phase (M : ℕ) (ε j k : ℝ) (τ z₂ : ℂ) (a b : ℤ) (w : ℂ) : ℂ :=
  cexp (2 * π * I * (((ε : ℂ) + a) * ((ε : ℂ) + b) * τ + ((ε : ℂ) + b) * w +
    ((ε : ℂ) + a) * z₂ - ((ε : ℂ) + a) * k - ((ε : ℂ) + b) * j) / M)

private def appellSR_term (M : ℕ) (ε ε' j k : ℝ) (τ z₂ : ℂ) (a b : ℤ) (w : ℂ) : ℂ :=
  -I * appellSR_phase M ε j k τ z₂ a b w *
    (η (M * τ) ^ 3 * jacobiTheta11 (M * τ) (w + z₂ + (2 * (ε : ℂ) + a + b) * τ) /
      (jacobiTheta11 (M * τ) (w + ((ε : ℂ) + a) * τ + ε') *
        jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + b) * τ - ε')))

private def appellSR_num0 (M : ℕ) (ε ε' j k : ℝ) (τ z₂ w : ℂ) : ℂ :=
  (τ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) * ∑ b ∈ icoM M,
    -I * appellSR_phase M ε j k τ z₂ 0 b w *
      (η (M * τ) ^ 3 * jacobiTheta11 (M * τ) (w + z₂ + (2 * (ε : ℂ) + b) * τ) /
        jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + b) * τ - ε'))

private def appellSR (M : ℕ) (ε ε' j k : ℝ) (τ z₂ w : ℂ) : ℂ :=
  (τ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) *
    ∑ a ∈ icoM M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w

private lemma appellSL_eq_appellPsi {M : ℕ} (hM : 0 < M) (ε j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z₂ w : ℂ} (hw : w - j + ε * τ ∉ pLat hτ) (hz₂ : z₂ - k - ε * τ ∉ pLat hτ) :
    appellPsi M 1 0 ε j k (-1 / τ) (w / τ) (z₂ / τ) 0 = appellSL M ε j k τ z₂ w := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ₀ := im_div_natCast_pos hM hτ; have hσ₀_ne : τ / M ≠ 0 := fun h ↦ by simp [h] at hσ₀
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
    appellPsi_one_int_eq hM 0 ε j k (im_neg_one_div_pos hτ) (w / τ) (z₂ / τ) 0
      (by simpa [show w / τ + j * (-1 / τ) + ε = (w - j + ε * τ) / τ by field_simp [hτ0]; ring]
        using notMem_div_tau_lattice_of_notMem hM hτ hw)
      (by simpa [show z₂ / τ + k * (-1 / τ) - ε = (z₂ - k - ε * τ) / τ by field_simp [hτ0]; ring]
        using notMem_div_tau_lattice_of_notMem hM hτ hz₂)]
  set σ₀ := τ / M; set v₁ := (w - j + ε * τ) / M; set v₂ := (z₂ - k - ε * τ) / M
  set v₁₂ := (w + z₂ - (j + k)) / M
  rw [show (M : ℂ) * (-1 / τ) = -1 / σ₀ by dsimp [σ₀]; field_simp [hM0, hτ0],
    show w / τ + z₂ / τ + (j + k) * (-1 / τ) = v₁₂ / σ₀ by dsimp [σ₀, v₁₂]; field_simp; ring,
    show w / τ + j * (-1 / τ) + ε = v₁ / σ₀ by dsimp [σ₀, v₁]; field_simp; ring,
    show z₂ / τ + k * (-1 / τ) - ε = v₂ / σ₀ by dsimp [σ₀, v₂]; field_simp; ring,
    eta_cube_mul_jacobiTheta11_neg_one_div hσ₀ v₁₂, jacobiTheta11_neg_one_div hσ₀ v₁,
    jacobiTheta11_neg_one_div hσ₀ v₂]
  have hc : (-I * (-I * σ₀) ^ (1 / 2 : ℂ)) * (-I * (-I * σ₀) ^ (1 / 2 : ℂ)) = I * σ₀ := by
    have hsq : ((-I * σ₀) ^ (1 / 2 : ℂ)) ^ 2 = -I * σ₀ :=
      one_div (2 : ℂ) ▸ Complex.cpow_ofNat_inv_pow (-I * σ₀) 2
    linear_combination -hsq + ((-I * σ₀) ^ (1 / 2 : ℂ)) ^ 2 * I_sq
  have hc_ne : (-I * (-I * σ₀) ^ (1 / 2 : ℂ)) ≠ 0 := fun h0 ↦
    mul_ne_zero I_ne_zero hσ₀_ne (by rw [← hc, h0, zero_mul])
  rw [show -I * cexp (2 * π * I * (j * k * (-1 / τ) + k * (w / τ) + j * (z₂ / τ) - 0) / M) *
        (I * σ₀ ^ 2 * cexp (π * I * v₁₂ ^ 2 / σ₀) * (η σ₀ ^ 3 * jacobiTheta11 σ₀ v₁₂) /
          ((-I * (-I * σ₀) ^ (1 / 2 : ℂ) * cexp (π * I * v₁ ^ 2 / σ₀) * jacobiTheta11 σ₀ v₁) *
            (-I * (-I * σ₀) ^ (1 / 2 : ℂ) * cexp (π * I * v₂ ^ 2 / σ₀) * jacobiTheta11 σ₀ v₂))) =
      -I * ((I * σ₀ ^ 2 / (I * σ₀)) * (cexp (2 * π * I * (j * k * (-1 / τ) +
          k * (w / τ) + j * (z₂ / τ) - 0) / M) * (cexp (π * I * v₁₂ ^ 2 / σ₀) /
          (cexp (π * I * v₁ ^ 2 / σ₀) * cexp (π * I * v₂ ^ 2 / σ₀)))) *
        (η σ₀ ^ 3 * jacobiTheta11 σ₀ v₁₂ / jacobiTheta11 σ₀ v₂) / jacobiTheta11 σ₀ v₁) by
      rw [← hc]
      field_simp [jacobiTheta11_ne_zero hσ₀ (notMem_div_lattice_of_notMem hM hτ hw),
        jacobiTheta11_ne_zero hσ₀ (notMem_div_lattice_of_notMem hM hτ hz₂), hc_ne],
    show I * σ₀ ^ 2 / (I * σ₀) = τ / M by dsimp [σ₀]; field_simp [I_ne_zero, hM0, hτ0],
    show cexp (2 * π * I * (j * k * (-1 / τ) + k * (w / τ) + j * (z₂ / τ) - 0) / M) *
        (cexp (π * I * v₁₂ ^ 2 / σ₀) / (cexp (π * I * v₁ ^ 2 / σ₀) * cexp (π * I * v₂ ^ 2 / σ₀))) =
      cexp (2 * π * I * w * z₂ / (M * τ) + 2 * π * I * ε * (z₂ - w + j - k - ε * τ) / M) by
      rw [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add]
      congr 1; simp only [σ₀, v₁, v₂, v₁₂]; field_simp [hM0, hτ0]; ring]
  simp only [appellSL, appellSL_num, σ₀, v₁, v₂, v₁₂]; ring

private lemma appellSR_eq_rhs {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z₂ w : ℂ} (hw : w + (ε * τ + ε') ∉ pLat hτ)
    (hz₂ : ∀ a ∈ icoM M, z₂ + ((ε : ℂ) + a) * τ - ε' ∉ pLat (im_natCast_mul_pos hM hτ)) :
    (τ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) * ∑ a ∈ icoM M, ∑ b ∈ icoM M,
        cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
          appellPsi M 1 0 ε' (ε + a) (ε + b) τ w z₂ 0 = appellSR M ε ε' j k τ z₂ w := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, appellPsi_one_int_eq hM 0 ε' (ε + a) (ε + b) hτ w z₂
    0 (by push_cast; exact notMem_Ico_lattice_of_notMem hM hτ hw a) (by push_cast; exact hz₂ b hb)]
  simp only [appellSR_term]; push_cast
  have hexp : cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
      cexp (2 * π * I * (((ε : ℂ) + a) * ((ε : ℂ) + b) * τ + ((ε : ℂ) + b) * w +
        ((ε : ℂ) + a) * z₂ - 0) / M) = appellSR_phase M ε j k τ z₂ a b w := by
    dsimp [appellSR_phase]; rw [← Complex.exp_add]; congr 1; field_simp [hM0]; ring
  rw [← hexp, show w + z₂ + (((ε : ℂ) + a) + ((ε : ℂ) + b)) * τ =
    w + z₂ + (2 * (ε : ℂ) + a + b) * τ by ring]; ring

private lemma appellSL_add_natCast {M : ℕ} (hM : 0 < M) (ε j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₂ w : ℂ) :
    appellSL M ε j k τ z₂ (w + M) = cexp (2 * π * I * (z₂ / τ - ε)) * appellSL M ε j k τ z₂ w := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  simp only [appellSL, appellSL_num,
    show (w + M + z₂ - (j + k)) / M = (w + z₂ - (j + k)) / M + 1 by field_simp [hM0]; ring,
    show (w + M - j + ε * τ) / M = (w - j + ε * τ) / M + 1 by field_simp [hM0]; ring,
    jacobiTheta11_add_one_right, show cexp (2 * π * I * (w + M) * z₂ / (M * τ) +
      2 * π * I * ε * (z₂ - (w + M) + j - k - ε * τ) / M) = cexp (2 * π * I * (z₂ / τ - ε)) *
      cexp (2 * π * I * w * z₂ / (M * τ) + 2 * π * I * ε * (z₂ - w + j - k - ε * τ) / M) by
      rw [← Complex.exp_add]; congr 1; field_simp [hM0, hτ0]; ring,
    mul_neg, neg_mul, neg_div_neg_eq]; ring

private lemma appellSL_add_tau {M : ℕ} (hM : 0 < M) (ε j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₂ w : ℂ) :
    appellSL M ε j k τ z₂ (w + τ) = cexp (2 * π * I * k / M) * appellSL M ε j k τ z₂ w := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set E_den := -cexp (-π * I * (τ / M) - 2 * π * I * ((w - j + ε * τ) / M))
  have he1 : -cexp (-π * I * (τ / M) - 2 * π * I * ((w + z₂ - (j + k)) / M)) =
      E_den * cexp (-2 * π * I * (z₂ - k - ε * τ) / M) := by
    dsimp [E_den]; rw [neg_mul (cexp _), ← Complex.exp_add]; congr 2; field_simp [hM0]; ring
  simp only [appellSL, appellSL_num,
    show (w + τ + z₂ - (j + k)) / M = (w + z₂ - (j + k)) / M + τ / M by field_simp [hM0]; ring,
    show (w + τ - j + ε * τ) / M = (w - j + ε * τ) / M + τ / M by field_simp [hM0]; ring,
    jacobiTheta11_add_tau, he1]
  set E_num := cexp (2 * π * I * (w + τ) * z₂ / (M * τ) +
    2 * π * I * ε * (z₂ - (w + τ) + j - k - ε * τ) / M)
  rw [show (-I * (τ / M) * E_num * (η (τ / M) ^ 3 * (E_den * cexp (-2 * π * I *
        (z₂ - k - ε * τ) / M) * jacobiTheta11 (τ / M) ((w + z₂ - (j + k)) / M)) /
        jacobiTheta11 (τ / M) ((z₂ - k - ε * τ) / M))) /
      (E_den * jacobiTheta11 (τ / M) ((w - j + ε * τ) / M)) =
      (-I * (τ / M) * (E_num * cexp (-2 * π * I * (z₂ - k - ε * τ) / M)) *
        (η (τ / M) ^ 3 * jacobiTheta11 (τ / M) ((w + z₂ - (j + k)) / M) /
          jacobiTheta11 (τ / M) ((z₂ - k - ε * τ) / M))) /
        jacobiTheta11 (τ / M) ((w - j + ε * τ) / M) by
      rw [← mul_div_mul_left _ (jacobiTheta11 (τ / M) ((w - j + ε * τ) / M))
        (neg_ne_zero.mpr (Complex.exp_ne_zero _) : E_den ≠ 0)]; congr 1; ring,
    show E_num * cexp (-2 * π * I * (z₂ - k - ε * τ) / M) = cexp (2 * π * I * k / M) *
      cexp (2 * π * I * w * z₂ / (M * τ) + 2 * π * I * ε * (z₂ - w + j - k - ε * τ) / M) by
      dsimp [E_num]; rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp [hM0, hτ0]; ring]
  ring

private lemma appellSR_add_natCast {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) {q : ℤ} (hq : 2 * ε = q)
    {τ : ℂ} (hτ : 0 < τ.im) (z₂ w : ℂ) :
    appellSR M ε ε' j k τ z₂ (w + M) =
      cexp (2 * π * I * (z₂ / τ - ε)) * appellSR M ε ε' j k τ z₂ w := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hqc : (2 : ℂ) * ε = q := by exact_mod_cast hq
  have hε_eq : cexp (2 * π * I * ε) = cexp (-2 * π * I * ε) := by
    rw [show 2 * π * I * (ε : ℂ) = -2 * π * I * ε + (q : ℂ) * (2 * π * I) by
      linear_combination (2 * π * I) * hqc, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hterm : ∀ a b : ℤ, appellSR_term M ε ε' j k τ z₂ a b (w + M) =
      cexp (-2 * π * I * ε) * appellSR_term M ε ε' j k τ z₂ a b w := fun a b ↦ by
    have hexp : appellSR_phase M ε j k τ z₂ a b (w + M) =
        cexp (-2 * π * I * ε) * appellSR_phase M ε j k τ z₂ a b w := by
      dsimp [appellSR_phase]; rw [← hε_eq, ← Complex.exp_add, show 2 * π * I * (ε : ℂ) +
        2 * π * I * (((ε : ℂ) + a) * ((ε : ℂ) + b) * τ + ((ε : ℂ) + b) * w + ((ε : ℂ) + a) * z₂ -
          ((ε : ℂ) + a) * k - ((ε : ℂ) + b) * j) / M =
        2 * π * I * (((ε : ℂ) + a) * ((ε : ℂ) + b) * τ + ((ε : ℂ) + b) * (w + M) +
          ((ε : ℂ) + a) * z₂ - ((ε : ℂ) + a) * k - ((ε : ℂ) + b) * j) / M -
          (b : ℂ) * (2 * π * I) by field_simp [hM0]; ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    simp only [appellSR_term, show w + M + z₂ + (2 * (ε : ℂ) + a + b) * τ =
        (w + z₂ + (2 * (ε : ℂ) + a + b) * τ) + (M : ℤ) by push_cast; ring,
      show w + M + ((ε : ℂ) + a) * τ + ε' = (w + ((ε : ℂ) + a) * τ + ε') + (M : ℤ) by
        push_cast; ring, jacobiTheta11_add_int _ _ (M : ℤ), hexp]
    field_simp [zpow_ne_zero (M : ℤ) (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [appellSR, hterm, ← Finset.mul_sum]
  rw [show cexp (2 * π * I * (w + M) * z₂ / (M * τ)) =
      cexp (2 * π * I * (z₂ / τ)) * cexp (2 * π * I * w * z₂ / (M * τ)) by
      rw [← Complex.exp_add]; congr 1; field_simp [hM0, hτ0]; ring,
    show cexp (2 * π * I * (z₂ / τ - ε)) = cexp (2 * π * I * (z₂ / τ)) * cexp (-2 * π * I * ε) by
      rw [← Complex.exp_add]; congr 1; ring]; ring

private lemma appellSR_add_tau {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) {n₂ : ℤ} (hn₂ : k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₂ w : ℂ) :
    appellSR M ε ε' j k τ z₂ (w + τ) = cexp (2 * π * I * k / M) * appellSR M ε ε' j k τ z₂ w := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hkc : (k : ℂ) = ε' + n₂ := by exact_mod_cast (by linarith : k = ε' + n₂)
  have hstep : ∀ a b : ℤ, appellSR_term M ε ε' j k τ z₂ a b (w + τ) =
      cexp (2 * π * I * (k - z₂) / M) * appellSR_term M ε ε' j k τ z₂ (a + 1) b w := fun a b ↦ by
    have hexp : cexp (2 * π * I * (k - z₂) / M) * appellSR_phase M ε j k τ z₂ (a + 1) b w =
        appellSR_phase M ε j k τ z₂ a b (w + τ) := by
      dsimp [appellSR_phase]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hM0]; ring
    simp only [appellSR_term]; push_cast
    rw [show w + τ + z₂ + (2 * (ε : ℂ) + a + b) * τ = w + z₂ + (2 * (ε : ℂ) + (a + 1) + b) * τ by
        ring, show w + τ + ((ε : ℂ) + a) * τ + ε' = w + ((ε : ℂ) + (a + 1)) * τ + ε' by ring,
      ← hexp]; ring
  have hwrap : ∀ b : ℤ, appellSR_term M ε ε' j k τ z₂ M b w =
      appellSR_term M ε ε' j k τ z₂ 0 b w := fun b ↦ by
    set E_den := -cexp (-π * I * ((M : ℂ) * τ) - 2 * π * I * (w + ε * τ + ε'))
    have he_th : -cexp (-π * I * ((M : ℂ) * τ) - 2 * π * I * (w + z₂ + (2 * (ε : ℂ) + b) * τ)) =
        E_den * cexp (-2 * π * I * (z₂ + ((ε : ℂ) + b) * τ - ε')) := by
      dsimp [E_den]; rw [neg_mul (cexp _), ← Complex.exp_add]; congr 2; ring
    have he_pre : appellSR_phase M ε j k τ z₂ M b w *
          cexp (-2 * π * I * (z₂ + ((ε : ℂ) + b) * τ - ε')) =
        appellSR_phase M ε j k τ z₂ 0 b w := by
      dsimp [appellSR_phase]; rw [← Complex.exp_add, show 2 * π * I * (((ε : ℂ) + ((M : ℤ) : ℂ)) *
          ((ε : ℂ) + b) * τ + ((ε : ℂ) + b) * w + ((ε : ℂ) + ((M : ℤ) : ℂ)) * z₂ -
          ((ε : ℂ) + ((M : ℤ) : ℂ)) * k - ((ε : ℂ) + b) * j) / M +
          -2 * π * I * (z₂ + ((ε : ℂ) + b) * τ - ε') =
        2 * π * I * (((ε : ℂ) + ((0 : ℤ) : ℂ)) * ((ε : ℂ) + b) * τ + ((ε : ℂ) + b) * w +
          ((ε : ℂ) + ((0 : ℤ) : ℂ)) * z₂ - ((ε : ℂ) + ((0 : ℤ) : ℂ)) * k -
          ((ε : ℂ) + b) * j) / M + ((-n₂ : ℤ) : ℂ) * (2 * π * I) by
        rw [hkc]; push_cast; field_simp [hM0]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [appellSR_term, Int.cast_zero, add_zero]
    rw [show w + z₂ + (2 * (ε : ℂ) + ((M : ℤ) : ℂ) + b) * τ =
        (w + z₂ + (2 * (ε : ℂ) + b) * τ) + (M : ℂ) * τ by push_cast; ring,
      show w + ((ε : ℂ) + ((M : ℤ) : ℂ)) * τ + ε' = (w + ε * τ + ε') + (M : ℂ) * τ by
        push_cast; ring, jacobiTheta11_add_tau, jacobiTheta11_add_tau, he_th]
    set th := jacobiTheta11 (M * τ) (w + z₂ + (2 * (ε : ℂ) + b) * τ)
    set th1 := jacobiTheta11 (M * τ) (w + ε * τ + ε')
    set th2 := jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + b) * τ - ε')
    rw [show -I * appellSR_phase M ε j k τ z₂ M b w * (η (M * τ) ^ 3 *
          (E_den * cexp (-2 * π * I * (z₂ + ((ε : ℂ) + b) * τ - ε')) * th) / (E_den * th1 * th2)) =
        (-I * (appellSR_phase M ε j k τ z₂ M b w *
            cexp (-2 * π * I * (z₂ + ((ε : ℂ) + b) * τ - ε'))) *
          (η (M * τ) ^ 3 * th)) / (th1 * th2) by
      rw [← mul_div_mul_left _ (th1 * th2) (neg_ne_zero.mpr (Complex.exp_ne_zero _) : E_den ≠ 0),
        ← mul_div_assoc]; congr 1 <;> ring, he_pre]; ring
  have hsum : (∑ a ∈ icoM M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ (a + 1) b w) =
      ∑ a ∈ icoM M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w := by
    let g : ℤ → ℂ := fun a ↦ ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w
    change ∑ a ∈ icoM M, g (a + 1) = ∑ a ∈ icoM M, g a
    rw [icoM, Finset.sum_Ico_add' g 0 (M : ℤ) 1, zero_add,
      ← Finset.sum_Ico_add_eq_sum_Ico_add_one (by omega : (1 : ℤ) ≤ M),
      show g (M : ℤ) = g 0 from Finset.sum_congr rfl fun b _ ↦ hwrap b, add_comm,
      ← Finset.sum_insert (by simp : (0 : ℤ) ∉ Finset.Ico 1 (M : ℤ)),
      show (1 : ℤ) = 0 + 1 by rfl, Finset.insert_Ico_add_one_left_eq_Ico (Int.natCast_pos.mpr hM)]
  simp only [appellSR, hstep, ← Finset.mul_sum, hsum]
  rw [show cexp (2 * π * I * (w + τ) * z₂ / (M * τ)) =
      cexp (2 * π * I * z₂ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) by
      rw [← Complex.exp_add]; congr 1; field_simp [hM0, hτ0]; ring,
    show cexp (2 * π * I * k / M) = cexp (2 * π * I * z₂ / M) * cexp (2 * π * I * (k - z₂) / M) by
      rw [← Complex.exp_add]; congr 1; ring]; ring

private lemma appellSR_eq_div_add_reg {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) (τ z₂ w : ℂ) :
    appellSR M ε ε' j k τ z₂ w =
      appellSR_num0 M ε ε' j k τ z₂ w / jacobiTheta11 (M * τ) (w + ε * τ + ε') +
        (τ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) *
          ∑ a ∈ Finset.Ico (1 : ℤ) M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w := by
  let g : ℤ → ℂ := fun a ↦ ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w
  have hsplit : ∑ a ∈ icoM M, g a = g 0 + ∑ a ∈ Finset.Ico (1 : ℤ) M, g a := by
    rw [icoM, ← Finset.insert_Ico_add_one_left_eq_Ico (Int.natCast_pos.mpr hM), zero_add,
      Finset.sum_insert (by simp : (0 : ℤ) ∉ Finset.Ico 1 (M : ℤ))]
  rw [appellSR, show (∑ a ∈ icoM M, _) = _ from hsplit, mul_add]; congr 1
  simp only [g, appellSR_num0, appellSR_term, Int.cast_zero, add_zero]
  conv_rhs => rw [mul_div_assoc, Finset.sum_div]
  exact congrArg ((τ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) * ·)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma differentiable_appellSR_phase (M : ℕ) (ε j k : ℝ) (τ z₂ : ℂ) (a b : ℤ) :
    Differentiable ℂ (appellSR_phase M ε j k τ z₂ a b) := by
  let c := ((ε : ℂ) + a) * ((ε : ℂ) + b) * τ + ((ε : ℂ) + a) * z₂ -
    ((ε : ℂ) + a) * k - ((ε : ℂ) + b) * j
  rw [show appellSR_phase M ε j k τ z₂ a b = fun u ↦
      cexp ((2 * π * I * ((ε : ℂ) + b) / M) * u + (2 * π * I * c / M)) from funext fun u ↦ by
    dsimp [appellSR_phase, c]; congr 1; ring]
  exact differentiable_cexp_affine _ _

private lemma appellSL_num_diff {M : ℕ} (hM : 0 < M) (ε j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₂ : ℂ) : Differentiable ℂ (appellSL_num M ε j k τ z₂) := by
  rw [show appellSL_num M ε j k τ z₂ = fun w ↦
      (-I * (τ / M) * η (τ / M) ^ 3 / jacobiTheta11 (τ / M) ((z₂ - k - ε * τ) / M)) *
        (cexp ((2 * π * I * z₂ / (M * τ) - 2 * π * I * ε / M) * w +
          (2 * π * I * ε * (z₂ + j - k - ε * τ) / M)) *
          jacobiTheta11 (τ / M) ((1 / M) * w + (z₂ - (j + k)) / M)) from funext fun w ↦ by
    dsimp [appellSL_num]
    rw [show 2 * π * I * w * z₂ / (M * τ) + 2 * π * I * ε * (z₂ - w + j - k - ε * τ) / M =
        (2 * π * I * z₂ / (M * τ) - 2 * π * I * ε / M) * w +
          (2 * π * I * ε * (z₂ + j - k - ε * τ) / M) by ring,
      show (w + z₂ - (j + k)) / M = (1 / M) * w + (z₂ - (j + k)) / M by ring]; ring]
  exact ((differentiable_cexp_affine _ _).fun_mul
    (differentiable_jacobiTheta11_affine (im_div_natCast_pos hM hτ) _ _)).const_mul _

private lemma appellSR_num0_diff {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₂ : ℂ) : Differentiable ℂ (appellSR_num0 M ε ε' j k τ z₂) := by
  rw [show appellSR_num0 M ε ε' j k τ z₂ = fun w ↦
      ((τ / M) * cexp ((2 * π * I * z₂ / (M * τ)) * w + 0)) * ∑ b ∈ icoM M,
        (-I * η (M * τ) ^ 3 / jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + b) * τ - ε')) *
          (appellSR_phase M ε j k τ z₂ 0 b w *
            jacobiTheta11 (M * τ) (1 * w + (z₂ + (2 * (ε : ℂ) + b) * τ))) from funext fun w ↦ by
    dsimp [appellSR_num0]; congr 1
    · rw [add_zero, show 2 * π * I * z₂ / (M * τ) * w = 2 * π * I * w * z₂ / (M * τ) by ring]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_mul, add_assoc]; ring]
  exact ((differentiable_cexp_affine _ _).const_mul _).fun_mul (Differentiable.fun_sum fun b _ ↦
    ((differentiable_appellSR_phase M ε j k τ z₂ 0 b).fun_mul
      (differentiable_jacobiTheta11_affine (im_natCast_mul_pos hM hτ) _ _)).const_mul _)

private lemma appellSR_term_diffAt {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z₂ w : ℂ} (a b : ℤ) (hwa : w + ((ε : ℂ) + a) * τ + ε' ∉ pLat (im_natCast_mul_pos hM hτ)) :
    DifferentiableAt ℂ (appellSR_term M ε ε' j k τ z₂ a b) w := by
  have hMτ := im_natCast_mul_pos hM hτ
  rw [show appellSR_term M ε ε' j k τ z₂ a b = fun u ↦
      ((-I * η (M * τ) ^ 3 / jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + b) * τ - ε')) *
        appellSR_phase M ε j k τ z₂ a b u *
        jacobiTheta11 (M * τ) (1 * u + (z₂ + (2 * (ε : ℂ) + a + b) * τ))) /
      jacobiTheta11 (M * τ) (1 * u + (((ε : ℂ) + a) * τ + ε')) from funext fun u ↦ by
    dsimp [appellSR_term]; rw [one_mul, add_assoc u z₂, add_assoc u]; ring]
  exact (((differentiable_appellSR_phase M ε j k τ z₂ a b w).const_mul _).mul
    (differentiable_jacobiTheta11_affine hMτ _ _ w)).div
    (differentiable_jacobiTheta11_affine hMτ _ _ w)
    (by rw [one_mul, ← add_assoc]; exact jacobiTheta11_ne_zero hMτ hwa)

private lemma appellSR_diffAt_of_forall {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z₂ w : ℂ} (hw : ∀ a ∈ icoM M, w + ((ε : ℂ) + a) * τ + ε' ∉ pLat (im_natCast_mul_pos hM hτ)) :
    DifferentiableAt ℂ (appellSR M ε ε' j k τ z₂) w := by
  rw [show appellSR M ε ε' j k τ z₂ = fun u ↦
      ((τ / M) * cexp ((2 * π * I * z₂ / (M * τ)) * u + 0)) *
        ∑ a ∈ icoM M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b u from funext fun u ↦ by
    dsimp [appellSR]; rw [add_zero, show 2 * π * I * z₂ / (M * τ) * u =
      2 * π * I * u * z₂ / (M * τ) by ring]]
  exact ((differentiable_cexp_affine _ _ w).const_mul _).mul
    (DifferentiableAt.fun_sum fun a ha ↦ DifferentiableAt.fun_sum fun b _ ↦
      appellSR_term_diffAt hM ε ε' j k hτ a b (hw a ha))

private lemma appellSR_num0_eval_wStar {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    {z₂ : ℂ} (hz₂ : ∀ b ∈ icoM M, z₂ + ((ε : ℂ) + b) * τ - ε' ∉ pLat (im_natCast_mul_pos hM hτ))
    {p n₁ : ℤ} (hp : 2 * ε' = p) (hn₁ : j - ε' = n₁) (l : ℤ) :
    appellSR_num0 M ε ε' j k τ z₂ (-ε' + l - ε * τ) =
      (τ / M) * cexp (2 * π * I * (-ε' + l - ε * τ) * z₂ / (M * τ)) * (-I) * (-1 : ℂ) ^ l *
        η (M * τ) ^ 3 * cexp (2 * π * I * ε * (l - ε' + z₂ - k - j) / M) *
        ∑ b ∈ Finset.range M, cexp (2 * π * I * ((l - (p + n₁) : ℤ) : ℂ) / M) ^ b := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hε'c : (ε' : ℂ) = p / 2 := by
    linear_combination (by exact_mod_cast hp : (2 : ℂ) * ε' = p) / 2
  have hjc : (j : ℂ) = p / 2 + n₁ := by
    linear_combination (by exact_mod_cast (by linarith : j = ε' + n₁) : (j : ℂ) = ε' + n₁) + hε'c
  simp only [appellSR_num0]
  have hsum : (∑ b ∈ icoM M, -I * appellSR_phase M ε j k τ z₂ 0 b (-ε' + l - ε * τ) *
        (η (M * τ) ^ 3 * jacobiTheta11 (M * τ) ((-ε' + l - ε * τ) + z₂ + (2 * (ε : ℂ) + b) * τ) /
          jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + b) * τ - ε'))) =
      (-I * (-1 : ℂ) ^ l * η (M * τ) ^ 3 * cexp (2 * π * I * ε * (l - ε' + z₂ - k - j) / M)) *
        ∑ b ∈ Finset.range M, cexp (2 * π * I * ((l - (p + n₁) : ℤ) : ℂ) / M) ^ b := by
    rw [Finset.mul_sum, ← Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
      (fun n hn ↦ Finset.mem_Ico.mpr
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Finset.mem_range.mp hn)⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun b hb ↦ by have := Finset.mem_Ico.mp hb; exact ⟨b.toNat, Finset.mem_range.mpr (by omega),
        by omega⟩) (fun _ _ ↦ rfl)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hth : jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + ((b : ℕ) : ℤ)) * τ - ε') ≠ 0 := by
      push_cast; exact jacobiTheta11_ne_zero (im_natCast_mul_pos hM hτ) (hz₂ b (Finset.mem_Ico.mpr
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Finset.mem_range.mp hb)⟩))
    rw [show (-ε' + (l : ℂ) - ε * τ) + z₂ + (2 * (ε : ℂ) + ((b : ℕ) : ℤ)) * τ =
        (z₂ + ((ε : ℂ) + ((b : ℕ) : ℤ)) * τ - ε') + (l : ℂ) by push_cast; ring,
      jacobiTheta11_add_int, show η (M * τ) ^ 3 * ((-1 : ℂ) ^ l *
        jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + ((b : ℕ) : ℤ)) * τ - ε')) /
        jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + ((b : ℕ) : ℤ)) * τ - ε') =
        η (M * τ) ^ 3 * (-1 : ℂ) ^ l by
        rw [show η (M * τ) ^ 3 * ((-1 : ℂ) ^ l *
          jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + ((b : ℕ) : ℤ)) * τ - ε')) =
          (η (M * τ) ^ 3 * (-1 : ℂ) ^ l) *
          jacobiTheta11 (M * τ) (z₂ + ((ε : ℂ) + ((b : ℕ) : ℤ)) * τ - ε') by ring,
          mul_div_cancel_right₀ _ hth], ← exp_natCast_mul]; dsimp [appellSR_phase]
    rw [show 2 * π * I * (((ε : ℂ) + ((0 : ℤ) : ℂ)) * ((ε : ℂ) + ((b : ℕ) : ℤ)) * τ +
        ((ε : ℂ) + ((b : ℕ) : ℤ)) * (-ε' + l - ε * τ) + ((ε : ℂ) + ((0 : ℤ) : ℂ)) * z₂ -
        ((ε : ℂ) + ((0 : ℤ) : ℂ)) * k - ((ε : ℂ) + ((b : ℕ) : ℤ)) * j) / M =
      2 * π * I * ε * (l - ε' + z₂ - k - j) / M +
        (b : ℕ) * (2 * π * I * ((l - (p + n₁) : ℤ) : ℂ) / M) by
      rw [hε'c, hjc]; push_cast; field_simp [hM0]; ring, Complex.exp_add]; ring
  rw [hsum]; ring

private lemma appellSL_sub_appellSR_tendsto_wStar {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ)
    {q p n₁ : ℤ} (hq : 2 * ε = q) (hp : 2 * ε' = p) (hn₁ : j - ε' = n₁)
    {τ : ℂ} (hτ : 0 < τ.im) {z₂ : ℂ} (hz₂_v : z₂ - k - ε * τ ∉ pLat hτ)
    (hz₂ : ∀ b ∈ icoM M, z₂ + ((ε : ℂ) + b) * τ - ε' ∉ pLat (im_natCast_mul_pos hM hτ)) (l : ℤ) :
    ∃ c : ℂ, Tendsto (fun w ↦ appellSL M ε j k τ z₂ w - appellSR M ε ε' j k τ z₂ w)
      (𝓝[≠] (-ε' + l - ε * τ)) (𝓝 c) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ₀ := im_div_natCast_pos hM hτ; have hMτ := im_natCast_mul_pos hM hτ
  let w₀ : ℂ := -ε' + l - ε * τ; let d : ℤ := l - (p + n₁)
  have hεc : (ε : ℂ) = q / 2 := by linear_combination (by exact_mod_cast hq : (2 : ℂ) * ε = q) / 2
  have hε'c : (ε' : ℂ) = p / 2 := by
    linear_combination (by exact_mod_cast hp : (2 : ℂ) * ε' = p) / 2
  have hjc : (j : ℂ) = p / 2 + n₁ := by
    linear_combination (by exact_mod_cast (by linarith : j = ε' + n₁) : (j : ℂ) = ε' + n₁) + hε'c
  have hreg_cont : ContinuousAt (fun w ↦ (τ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) *
      ∑ a ∈ Finset.Ico (1 : ℤ) M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w) w₀ := by
    have hwa : ∀ a ∈ Finset.Ico (1 : ℤ) M,
        w₀ + ((ε : ℂ) + a) * τ + ε' ∉ pLat hMτ := fun a ha hm ↦ by
      rw [show (w₀ + ((ε : ℂ) + a) * τ + ε' : ℂ) = (a : ℂ) * τ + l by dsimp [w₀]; ring] at hm
      obtain ⟨x, _, hxy⟩ := (mem_lattice_iff hMτ _).mp hm
      have him := congrArg Complex.im hxy
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] at him
      have hxm : x * (M : ℤ) = a := by
        exact_mod_cast mul_right_cancel₀ hτ.ne'
          (by linear_combination him : (x * (M : ℤ) : ℝ) * τ.im = (a : ℝ) * τ.im)
      have := Finset.mem_Ico.mp ha
      rcases le_or_gt x 0 with hx | hx
      · have : x * (M : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx (by omega); omega
      · have : (M : ℤ) ≤ x * (M : ℤ) := le_mul_of_one_le_left (by omega) (by omega); omega
    rw [show (fun w ↦ (τ / M) * cexp (2 * π * I * w * z₂ / (M * τ)) *
          ∑ a ∈ Finset.Ico (1 : ℤ) M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w) =
        fun w ↦ ((τ / M) * cexp ((2 * π * I * z₂ / (M * τ)) * w + 0)) *
          ∑ a ∈ Finset.Ico (1 : ℤ) M, ∑ b ∈ icoM M, appellSR_term M ε ε' j k τ z₂ a b w from
        funext fun w ↦ by
          rw [add_zero, show 2 * π * I * z₂ / (M * τ) * w = 2 * π * I * w * z₂ / (M * τ) by ring]]
    exact (((differentiable_cexp_affine _ _ w₀).const_mul _).mul
      (DifferentiableAt.fun_sum fun a ha ↦ DifferentiableAt.fun_sum fun b _ ↦
        appellSR_term_diffAt hM ε ε' j k hτ a b (hwa a ha))).continuousAt
  have hw0_L : (1 / M : ℂ) * w₀ + (-j + ε * τ) / M = (d : ℂ) / M := by
    dsimp [w₀, d]; rw [hε'c, hjc]; push_cast; field_simp [hM0]; ring
  have hw0_R : (1 : ℂ) * w₀ + (ε * τ + ε') = l := by dsimp [w₀]; ring
  have hsub_lim : ∃ c : ℂ, Tendsto (fun w ↦ appellSL M ε j k τ z₂ w -
      appellSR_num0 M ε ε' j k τ z₂ w / jacobiTheta11 (M * τ) (w + ε * τ + ε'))
      (𝓝[≠] w₀) (𝓝 c) := by
    by_cases hdvd : (M : ℤ) ∣ d
    · obtain ⟨r, hr⟩ := hdvd
      have hw0_L' : (1 / M : ℂ) * w₀ + (-j + ε * τ) / M = r := by
        rw [hw0_L, hr]; push_cast; field_simp [hM0]
      let cL : ℂ := ((-1 : ℂ) ^ r * (-2 * π * η (τ / M) ^ 3) * (1 / M))⁻¹
      let cR : ℂ := ((-1 : ℂ) ^ l * (-2 * π * η (M * τ) ^ 3) * 1)⁻¹
      let fL : ℂ → ℂ := fun w ↦ if w = w₀ then cL else
        (w - w₀) / jacobiTheta11 (τ / M) ((1 / M : ℂ) * w + (-j + ε * τ) / M)
      let fR : ℂ → ℂ := fun w ↦ if w = w₀ then cR else
        (w - w₀) / jacobiTheta11 (M * τ) ((1 : ℂ) * w + (ε * τ + ε'))
      let H_diff : ℂ → ℂ := fun w ↦
        appellSL_num M ε j k τ z₂ w * fL w - appellSR_num0 M ε ε' j k τ z₂ w * fR w
      have hH_diff : DifferentiableAt ℂ H_diff w₀ :=
        ((appellSL_num_diff hM ε j k hτ z₂ w₀).mul (differentiableAt_sub_div_jacobiTheta11_affine
          hσ₀ (1 / M) ((-j + ε * τ) / M) w₀ r (one_div_ne_zero hM0) hw0_L')).sub
          ((appellSR_num0_diff hM ε ε' j k hτ z₂ w₀).mul
            (differentiableAt_sub_div_jacobiTheta11_affine hMτ 1 (ε * τ + ε') w₀ l
              one_ne_zero hw0_R))
      have hH0 : H_diff w₀ = 0 := by
        have hsum_M : (∑ b ∈ Finset.range M,
            cexp (2 * π * I * ((l - (p + n₁) : ℤ) : ℂ) / M) ^ b) = M := by
          change (∑ b ∈ Finset.range M, cexp (2 * π * I * (d : ℂ) / M) ^ b) = M
          simp [show cexp (2 * π * I * (d : ℂ) / M) = 1 by
            rw [show 2 * π * I * (d : ℂ) / M = (r : ℂ) * (2 * π * I) by
              rw [hr]; push_cast; field_simp [hM0], Complex.exp_int_mul_two_pi_mul_I]]
        have hth_v2 := jacobiTheta11_ne_zero hσ₀ (notMem_div_lattice_of_notMem hM hτ hz₂_v)
        have hth_v12 : jacobiTheta11 (τ / M) ((w₀ + z₂ - (j + k)) / M) =
            (-1 : ℂ) ^ r * jacobiTheta11 (τ / M) ((z₂ - k - ε * τ) / M) := by
          rw [show (w₀ + z₂ - (j + k)) / M = (z₂ - k - ε * τ) / M + (r : ℂ) by
            dsimp [w₀]; linear_combination hw0_L', jacobiTheta11_add_int, mul_comm]
        have hl : (l : ℂ) = M * r + p + n₁ := by exact_mod_cast (by linarith [hr] : l = _)
        have hexp_eq : cexp (2 * π * I * w₀ * z₂ / (M * τ) +
              2 * π * I * ε * (z₂ - w₀ + j - k - ε * τ) / M) =
            cexp (2 * π * I * w₀ * z₂ / (M * τ)) *
              cexp (2 * π * I * ε * (l - ε' + z₂ - k - j) / M) := by
          rw [← Complex.exp_add, show 2 * π * I * w₀ * z₂ / (M * τ) +
              2 * π * I * ε * (l - ε' + z₂ - k - j) / M =
            (2 * π * I * w₀ * z₂ / (M * τ) + 2 * π * I * ε * (z₂ - w₀ + j - k - ε * τ) / M) +
              ((q * r : ℤ) : ℂ) * (2 * π * I) by
            dsimp [w₀]; rw [hεc, hε'c, hjc, hl]; push_cast; field_simp [hM0]; ring,
            Complex.exp_add (_ + _), Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hL_val : appellSL_num M ε j k τ z₂ w₀ * cL =
            (I * τ / (2 * π)) * cexp (2 * π * I * w₀ * z₂ / (M * τ) +
              2 * π * I * ε * (z₂ - w₀ + j - k - ε * τ) / M) := by
          dsimp [appellSL_num, cL]; rw [hth_v12]
          set th := jacobiTheta11 (τ / M) ((z₂ - k - ε * τ) / M); set Eη := η (τ / M)
          have hEη : Eη ≠ 0 := eta_ne_zero hσ₀
          field_simp [hM0, hpi, hEη, zpow_ne_zero r (by norm_num : (-1 : ℂ) ≠ 0), hth_v2]
        have hR_val : appellSR_num0 M ε ε' j k τ z₂ w₀ * cR =
            (I * τ / (2 * π)) * (cexp (2 * π * I * w₀ * z₂ / (M * τ)) *
              cexp (2 * π * I * ε * (l - ε' + z₂ - k - j) / M)) := by
          rw [appellSR_num0_eval_wStar hM ε ε' j k hτ hz₂ hp hn₁ l, hsum_M]; dsimp [cR, w₀]
          set Eη := η (M * τ); have hEη : Eη ≠ 0 := eta_ne_zero hMτ
          field_simp [hM0, hpi, hEη, zpow_ne_zero l (by norm_num : (-1 : ℂ) ≠ 0)]
        simp only [H_diff, fL, fR, ↓reduceIte, hL_val, hR_val, hexp_eq, sub_self]
      refine ⟨deriv H_diff w₀, (hH_diff.hasDerivAt.tendsto_slope).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w ≠ w₀ := hw
      rw [slope_def_field, hH0, sub_zero]; simp only [H_diff, fL, fR, hne, ↓reduceIte, appellSL]
      rw [show (1 / M : ℂ) * w + (-j + ε * τ) / M = (w - j + ε * τ) / M by ring,
        show (1 : ℂ) * w + (ε * τ + ε') = w + ε * τ + ε' by ring]
      field_simp [sub_ne_zero.mpr hne]
    · have hζ_ne : cexp (2 * π * I * (d : ℂ) / M) ≠ 1 := fun heq ↦ by
        rw [show 2 * π * I * (d : ℂ) / M = ((d : ℂ) / M) * (2 * π * I) by ring,
          Complex.exp_eq_one_iff] at heq
        obtain ⟨m, hm⟩ := heq
        have : d = m * M := by exact_mod_cast (div_eq_iff hM0).mp (mul_right_cancel₀ (mul_ne_zero
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hm)
        exact hdvd ⟨m, by linarith⟩
      have hsum_zero : (∑ b ∈ Finset.range M, cexp (2 * π * I * (d : ℂ) / M) ^ b) = 0 := by
        have hgeom := geom_sum_mul (cexp (2 * π * I * (d : ℂ) / M)) M
        rw [← exp_natCast_mul, show (M : ℂ) * (2 * π * I * (d : ℂ) / M) =
          (d : ℂ) * (2 * π * I) by field_simp [hM0], Complex.exp_int_mul_two_pi_mul_I,
          sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
      have hL_notMem : (w₀ - j + ε * τ) / M ∉ pLat hσ₀ := fun h ↦ by
        obtain ⟨x, y, hxy⟩ := (mem_lattice_iff hσ₀ _).mp h
        have him := congrArg Complex.im hxy
        rw [show (w₀ - j + ε * τ) / M = (d : ℂ) / M by linear_combination hw0_L,
          show ((d : ℂ) / M).im = 0 by
            rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
              Complex.ofReal_im]] at him
        simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero] at him
        have hx0z : x = 0 := Int.cast_eq_zero.mp (mul_right_cancel₀ hσ₀.ne'
          (by linear_combination him : (x : ℝ) * (τ / M).im = 0 * (τ / M).im))
        rw [show (w₀ - j + ε * τ) / M = (d : ℂ) / M by linear_combination hw0_L, hx0z,
          Int.cast_zero, zero_mul, zero_add] at hxy
        have : d = y * M := by exact_mod_cast (div_eq_iff hM0).mp hxy.symm
        exact hdvd ⟨y, by linarith⟩
      have hL_cont : ContinuousAt (appellSL M ε j k τ z₂) w₀ := by
        rw [show appellSL M ε j k τ z₂ = fun w ↦ appellSL_num M ε j k τ z₂ w /
          jacobiTheta11 (τ / M) ((1 / M) * w + (-j + ε * τ) / M) from
          funext fun w ↦ by dsimp [appellSL]; congr 2; ring]
        exact (appellSL_num_diff hM ε j k hτ z₂ w₀).continuousAt.div
          (differentiable_jacobiTheta11_affine hσ₀ _ _ w₀).continuousAt
          (jacobiTheta11_ne_zero hσ₀ (by
            rwa [show (1 / M : ℂ) * w₀ + (-j + ε * τ) / M = (w₀ - j + ε * τ) / M by ring]))
      exact ⟨_, (hL_cont.tendsto.mono_left nhdsWithin_le_nhds).sub
        ((tendsto_div_jacobiTheta11_affine hMτ (a := 1) (c := ε * τ + ε') (w₀ := w₀) (l := l)
          one_ne_zero hw0_R (appellSR_num0_diff hM ε ε' j k hτ z₂ w₀)
          (by rw [appellSR_num0_eval_wStar hM ε ε' j k hτ hz₂ hp hn₁ l, hsum_zero,
            mul_zero])).congr fun _ ↦ by rw [one_mul, ← add_assoc])⟩
  obtain ⟨c, hc⟩ := hsub_lim
  refine ⟨c - _, (hc.sub (hreg_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩
  filter_upwards with w; rw [appellSR_eq_div_add_reg hM ε ε' j k τ z₂ w]; ring

end STransform

/-- Modular $S$-transformation $(\tau, z_1, z_2) \mapsto (-1/\tau, z_1/\tau, z_2/\tau)$ for
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$. -/
theorem appellPsi_one_zero_S_transform {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ)
    (hε : ∃ q : ℤ, 2 * ε = q) (hε' : ∃ p : ℤ, 2 * ε' = p)
    (hj : ∃ n₁ : ℤ, j - ε' = n₁) (hk : ∃ n₂ : ℤ, k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ a ∈ Finset.Ico (0 : ℤ) M,
      z₁ + ((ε : ℂ) + a) * τ + ε' ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : ∀ a ∈ Finset.Ico (0 : ℤ) M,
      z₂ + ((ε : ℂ) + a) * τ - ε' ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k (-1 / τ) (z₁ / τ) (z₂ / τ) t =
      (τ / M) * cexp (2 * π * I * z₁ * z₂ / (M * τ)) *
        ∑ a ∈ Finset.Ico (0 : ℤ) M, ∑ b ∈ Finset.Ico (0 : ℤ) M,
          cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
            appellPsi M 1 0 ε' (ε + a) (ε + b) τ z₁ z₂ t := by
  rw [appellPsi_eq_exp_mul_zero, show (τ / M) * cexp (2 * π * I * z₁ * z₂ / (M * τ)) *
      ∑ a ∈ icoM M, ∑ b ∈ icoM M, cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
          appellPsi M 1 0 ε' (ε + a) (ε + b) τ z₁ z₂ t =
    cexp (-2 * π * I * ((1 : ℝ) / M) * t) * ((τ / M) * cexp (2 * π * I * z₁ * z₂ / (M * τ)) *
      ∑ a ∈ icoM M, ∑ b ∈ icoM M, cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
          appellPsi M 1 0 ε' (ε + a) (ε + b) τ z₁ z₂ 0) by
    simp_rw [appellPsi_eq_exp_mul_zero M 1 0 ε' _ _ τ z₁ z₂ t,
      mul_left_comm _ (cexp (-2 * π * I * ((1 : ℝ) / M) * t)), ← Finset.mul_sum]; ring]; congr 1
  classical
  obtain ⟨q, hq⟩ := hε; obtain ⟨p, hp⟩ := hε'; obtain ⟨n₁, hn₁⟩ := hj; obtain ⟨n₂, hn₂⟩ := hk
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ₀ := im_div_natCast_pos hM hτ; let Lτ := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  have hz₁_L : z₁ + (ε * τ + ε') ∉ Lτ.lattice := notMem_lattice_of_forall_Ico hM hτ fun a ha ↦ by
    rw [show z₁ + (ε * τ + ε') + a * τ = z₁ + ((ε : ℂ) + a) * τ + ε' by ring]; exact hz₁ a ha
  have hz₂_L : z₂ + (ε * τ - ε') ∉ Lτ.lattice := notMem_lattice_of_forall_Ico hM hτ fun a ha ↦ by
    rw [show z₂ + (ε * τ - ε') + a * τ = z₂ + ((ε : ℂ) + a) * τ - ε' by ring]; exact hz₂ a ha
  have hz₁_v := notMem_sub_left_of_notMem hp hn₁ hτ hz₁_L
  have hz₂_v := notMem_sub_right_of_notMem hq hn₂ hτ hz₂_L
  let F_raw : ℂ → ℂ := fun w ↦ appellSL M ε j k τ z₂ w - appellSR M ε ε' j k τ z₂ w
  let P : Set ℂ := {w : ℂ | w + (ε * τ + ε') ∈ Lτ.lattice}
  have hP_closed : IsClosed P := Lτ.isClosed_lattice.preimage (continuous_id.add continuous_const)
  have hP_cnt : P.Countable := Lτ.countable_lattice.preimage (add_left_injective (ε * τ + ε'))
  have hF_M : ∀ w, F_raw (w + M) = cexp (2 * π * I * (z₂ / τ - ε)) * F_raw w := fun w ↦ by
    simp only [F_raw, appellSL_add_natCast hM ε j k hτ, appellSR_add_natCast hM ε ε' j k hq hτ]
    ring
  have hF_τ : ∀ w, F_raw (w + τ) = cexp (2 * π * I * k / M) * F_raw w := fun w ↦ by
    simp only [F_raw, appellSL_add_tau hM ε j k hτ, appellSR_add_tau hM ε ε' j k hn₂ hτ]; ring
  have hF_diff : ∀ w ∉ P, DifferentiableAt ℂ F_raw w := fun w hw ↦ by
    have hL_d : DifferentiableAt ℂ (appellSL M ε j k τ z₂) w := by
      rw [show appellSL M ε j k τ z₂ = fun u ↦ appellSL_num M ε j k τ z₂ u /
        jacobiTheta11 (τ / M) ((1 / M) * u + (-j + ε * τ) / M) from
        funext fun u ↦ by dsimp [appellSL]; congr 2; ring]
      exact (appellSL_num_diff hM ε j k hτ z₂ w).div (differentiable_jacobiTheta11_affine hσ₀ _ _ w)
        (jacobiTheta11_ne_zero hσ₀ (by
          rw [show (1 / M : ℂ) * w + (-j + ε * τ) / M = (w - j + ε * τ) / M by ring]
          exact notMem_div_lattice_of_notMem hM hτ (notMem_sub_left_of_notMem hp hn₁ hτ hw)))
    exact hL_d.sub (appellSR_diffAt_of_forall hM ε ε' j k hτ
      (fun a _ ↦ notMem_Ico_lattice_of_notMem hM hτ hw a))
  have hF_lim : ∀ w₀ ∈ P, ∃ c : ℂ, Tendsto F_raw (𝓝[≠] w₀) (𝓝 c) := fun w₀ hw₀ ↦ by
    obtain ⟨m, l, hml⟩ := (mem_lattice_iff hτ _).mp hw₀
    obtain ⟨c₀, hc₀⟩ := appellSL_sub_appellSR_tendsto_wStar hM ε ε' j k hq hp hn₁ hτ hz₂_v hz₂ l
    refine ⟨cexp (2 * π * I * k / M) ^ m * c₀, (tendsto_const_nhds.mul (hc₀.comp
      (tendsto_affine_nhdsWithin_ne (a := 1) (c := -m * τ) one_ne_zero
        (by linear_combination -hml)))).congr fun w ↦ ?_⟩
    change cexp (2 * π * I * k / M) ^ m * F_raw (1 * w + -(m : ℂ) * τ) = F_raw w
    rw [one_mul, neg_mul, ← sub_eq_add_neg,
      ← eq_zpow_mul_of_step_add (Complex.exp_ne_zero _) hF_τ m (w - m * τ), sub_add_cancel]
  let F_ext : ℂ → ℂ := fun w ↦ if w ∈ P then Filter.limUnder (𝓝[≠] w) F_raw else F_raw w
  have hF_ext_cont : Continuous F_ext := continuous_iff_continuousAt.mpr fun w₀ ↦ by
    by_cases hw₀ : w₀ ∈ P
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      obtain ⟨c, hc⟩ := hF_lim w₀ hw₀
      rw [show F_ext w₀ = c by simp only [F_ext, hw₀, ↓reduceIte, hc.limUnder_eq]]
      exact hc.congr' (((tendsto_affine_nhdsWithin_ne (a := 1) (c := ε * τ + ε') one_ne_zero
        (by ring : (1 : ℂ) * w₀ + (ε * τ + ε') = w₀ + (ε * τ + ε'))).eventually
        (Lτ.eventually_notMem_lattice _)).mono fun w hw ↦ by
        simp only [one_mul] at hw; simp [F_ext, show w ∉ P from hw])
    · refine (hF_diff w₀ hw₀).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hP_closed.isOpen_compl.mem_nhds hw₀] with w hw
      simp [F_ext, show w ∉ P from hw]
  have hF_ext_step : ∀ {ω μ : ℂ}, (∀ w, F_raw (w + ω) = μ * F_raw w) →
      ∀ w, F_ext (w + ω) = μ * F_ext w := fun {ω μ} hstep w ↦
    congrFun ((hF_ext_cont.comp (continuous_id.add continuous_const)).ext_on
      ((hP_cnt.union (hP_cnt.preimage (add_left_injective ω))).dense_compl ℂ)
      (continuous_const.mul hF_ext_cont) fun u hu ↦ by
        simp [F_ext, show u ∉ P from fun h ↦ hu (Or.inl h),
          show u + ω ∉ P from fun h ↦ hu (Or.inr h), hstep]) w
  let H : ℂ → ℂ := fun u ↦ cexp (-2 * π * I * (z₂ / τ - ε) * u) * F_ext (M * u)
  have hH_cont : Continuous H :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hF_ext_cont.comp (continuous_const.mul continuous_id))
  have hH_diff : ∀ u ∉ ((fun x : ℂ ↦ (M : ℂ) * x) ⁻¹' P), DifferentiableAt ℂ H u :=
    fun u hu ↦ by
      have hF_ext_diff : DifferentiableAt ℂ F_ext ((M : ℂ) * u) :=
        (hF_diff _ hu).congr_of_eventuallyEq (by
          filter_upwards [hP_closed.isOpen_compl.mem_nhds hu] with w hw
          simp [F_ext, show w ∉ P from hw])
      exact ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)) u).mul
        (hF_ext_diff.comp u ((differentiableAt_id : DifferentiableAt ℂ id u).const_mul (M : ℂ)))
  have hH_per1 : ∀ u, H (u + 1) = H u := fun u ↦ by
    dsimp only [H]
    rw [show (M : ℂ) * (u + 1) = (M : ℂ) * u + M by ring, hF_ext_step hF_M, ← mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  have hH_perτ : ∀ u, H (u + τ / M) = cexp (-2 * π * I * (z₂ - k - ε * τ) / M) * H u :=
    fun u ↦ by
      have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
      dsimp only [H]
      rw [show (M : ℂ) * (u + τ / M) = (M : ℂ) * u + τ by field_simp [hM0], hF_ext_step hF_τ,
        ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
      congr 2; field_simp [hM0, hτ0]; ring
  have hH_zero := eq_zero_of_quasiPeriodic hH_cont
    (hP_cnt.preimage (mul_right_injective₀ hM0)) hH_diff hH_per1 hH_perτ
    (cexp_S_nonres hM hτ hz₂_v) (z₁ / M)
  simp only [H, show (M : ℂ) * (z₁ / M) = z₁ by field_simp [hM0], mul_eq_zero,
    Complex.exp_ne_zero, false_or, F_ext, show z₁ ∉ P from hz₁_L, ↓reduceIte, F_raw,
    sub_eq_zero] at hH_zero
  rwa [← appellSL_eq_appellPsi hM ε j k hτ hz₁_v hz₂_v,
    ← appellSR_eq_rhs hM ε ε' j k hτ hz₁_L hz₂] at hH_zero

/-- Modular $S$-transformation $(\tau, z_1, z_2) \mapsto (-1/\tau, z_1/\tau, z_2/\tau)$ for
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}$ with arbitrary integer $s \in \mathbb{Z}$. -/
theorem appellPsi_one_int_S_transform {M : ℕ} (hM : 0 < M) (s : ℤ) (ε ε' j k : ℝ)
    (hε : ∃ q : ℤ, 2 * ε = q) (hε' : ∃ p : ℤ, 2 * ε' = p)
    (hj : ∃ n₁ : ℤ, j - ε' = n₁) (hk : ∃ n₂ : ℤ, k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ a ∈ Finset.Ico (0 : ℤ) M,
      z₁ + ((ε : ℂ) + a) * τ + ε' ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : ∀ a ∈ Finset.Ico (0 : ℤ) M,
      z₂ + ((ε : ℂ) + a) * τ - ε' ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 (s : ℝ) ε j k (-1 / τ) (z₁ / τ) (z₂ / τ) t =
      (τ / M) * cexp (2 * π * I * z₁ * z₂ / (M * τ)) *
        ∑ a ∈ Finset.Ico (0 : ℤ) M, ∑ b ∈ Finset.Ico (0 : ℤ) M,
          cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
            appellPsi M 1 (s : ℝ) ε' (ε + a) (ε + b) τ z₁ z₂ t := by
  obtain ⟨q, hq⟩ := hε; obtain ⟨p, hp⟩ := hε'; obtain ⟨n₁, hn₁⟩ := hj; obtain ⟨n₂, hn₂⟩ := hk
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hz₁_L : z₁ + (ε * τ + ε') ∉ pLat hτ := notMem_lattice_of_forall_Ico hM hτ fun a ha ↦ by
    rw [show z₁ + (ε * τ + ε') + a * τ = z₁ + ((ε : ℂ) + a) * τ + ε' by ring]; exact hz₁ a ha
  have hz₂_L : z₂ + (ε * τ - ε') ∉ pLat hτ := notMem_lattice_of_forall_Ico hM hτ fun a ha ↦ by
    rw [show z₂ + (ε * τ - ε') + a * τ = z₂ + ((ε : ℂ) + a) * τ - ε' by ring]; exact hz₂ a ha
  rw [appellPsi_one_int_eq_zero hM s ε j k (im_neg_one_div_pos hτ) (z₁ / τ) (z₂ / τ) t
    (by rw [show z₁ / τ + j * (-1 / τ) + ε = (z₁ - j + ε * τ) / τ by field_simp [hτ0]; ring]
        exact notMem_div_tau_lattice_of_notMem hM hτ (notMem_sub_left_of_notMem hp hn₁ hτ hz₁_L))
    (by rw [show z₂ / τ + k * (-1 / τ) - ε = (z₂ - k - ε * τ) / τ by field_simp [hτ0]; ring]
        exact notMem_div_tau_lattice_of_notMem hM hτ (notMem_sub_right_of_notMem hq hn₂ hτ hz₂_L)),
    show (∑ a ∈ icoM M, ∑ b ∈ icoM M,
        cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
          appellPsi M 1 (s : ℝ) ε' (ε + a) (ε + b) τ z₁ z₂ t) =
      ∑ a ∈ icoM M, ∑ b ∈ icoM M, cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
          appellPsi M 1 0 ε' (ε + a) (ε + b) τ z₁ z₂ t from
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ by
        rw [appellPsi_one_int_eq_zero hM s ε' (ε + a) (ε + b) hτ z₁ z₂ t
          (by push_cast; exact notMem_Ico_lattice_of_notMem hM hτ hz₁_L a)
          (by push_cast; exact hz₂ b hb)]]
  exact appellPsi_one_zero_S_transform hM ε ε' j k ⟨q, hq⟩ ⟨p, hp⟩ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    hτ z₁ z₂ t hz₁ hz₂

end ModularForm

end
