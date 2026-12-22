module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic

import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO

/-!
# Completed and Uncompleted L-Functions of Cusp-Vanishing and Character Eisenstein Series

This module develops the analytic theory of completed (`ModularForm.Λ`) and uncompleted
(`ModularForm.L`) L-functions for modular forms vanishing at `∞` and `0` (without requiring
vanishing at all cusps), level-raising scaling under `TauCeti.ModularForm.levelRaise`, and explicit
Dirichlet L-function factorizations for Eisenstein series with character.

## Main declarations

- `ModularForm.isStrongFEPair_of_valueAtInfty_eq_zero`,
  `ModularForm.differentiable_Λ_of_valueAtInfty_eq_zero`,
  `ModularForm.Λ_eq_mellin_of_valueAtInfty_eq_zero`,
  `ModularForm.differentiable_L_of_valueAtInfty_eq_zero`,
  `ModularForm.eq_strictWidthInfty_cpow_mul_L_of_valueAtInfty_eq_zero`,
  `ModularForm.Λ_smul`, `ModularForm.L_smul`:
  strong functional-equation pairs, entire continuation of `Λ` and `L`, Mellin integral
  representation, uniqueness of the entire extension, and scalar linearity for modular forms
  vanishing at `∞` and `0`, with `constantTermAt` counterparts.
- `ModularForm.valueAtInfty_levelRaise`, `ModularForm.valueAtInfty_translate_S_levelRaise`,
  `ModularForm.Λ_levelRaise_of_valueAtInfty_eq_zero`,
  `ModularForm.L_levelRaise_of_valueAtInfty_eq_zero`, `CuspForm.Λ_levelRaise`,
  `CuspForm.L_levelRaise`:
  cusp transport and Mellin scaling `Λ(V_d f, s) = d^(-s) Λ(f, s)` and
  `L(V_d f, s) = d^(-s) L(f, s)` under level raising.
- `TauCeti.EisensteinSeries.constantTermAt_one_charEisensteinSeriesMF`,
  `TauCeti.EisensteinSeries.constantTermAt_S_charEisensteinSeriesMF`,
  `TauCeti.EisensteinSeries.isStrongFEPair_charEisensteinSeriesMF`,
  `TauCeti.EisensteinSeries.differentiable_Λ_charEisensteinSeriesMF`,
  `TauCeti.EisensteinSeries.differentiable_L_charEisensteinSeriesMF` (and companions for
  `normalizedCharEisensteinSeriesMF`, `charEisensteinSeriesMFRaise`, and
  `normalizedCharEisensteinSeriesMFRaise`):
  vanishing at `∞` when `ψ ≠ 1`, vanishing at `0` when `φ ≠ 1`, entire continuation when
  `ψ ≠ 1` and `φ ≠ 1`, and level-raising scaling.
- `DirichletCharacter.LSeries_twistedDivisorSum`,
  `TauCeti.EisensteinSeries.L_normalizedCharEisensteinSeriesMF`,
  `TauCeti.EisensteinSeries.L_normalizedCharEisensteinSeriesMFRaise`,
  `TauCeti.EisensteinSeries.L_charEisensteinSeriesMF`,
  `TauCeti.EisensteinSeries.L_charEisensteinSeriesMFRaise`,
  `TauCeti.EisensteinSeries.L_charEisensteinSeriesMF_inv`,
  `TauCeti.EisensteinSeries.L_charEisensteinSeriesMFRaise_inv`:
  Dirichlet L-function factorizations on `Re s > k + 1` (for arbitrary `ψ, φ` with `φ` primitive
  and matching parity) and globally on `ℂ` when `ψ ≠ 1` and `φ ≠ 1`, plus mod-`5` non-vacuity and
  sharpness witnesses.

## References

* Johann Franke, *L-series of Eisenstein series vanishing at critical values*, arXiv:2401.08230
  (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter MeasureTheory
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped ConjAct MatrixGroups ModularForm Pointwise Real Topology

namespace ModularForm

private local instance {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] :
    Subgroup.IsArithmetic (ConjAct.toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ • Γ) := by
  convert Subgroup.IsArithmetic.conj Γ ↑(ModularGroup.S⁻¹)
  simp only [ModularGroup.S_inv, ← map_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

/-! ### 1. Strong FE-Pairs, Analyticity, and Scaling for Forms Vanishing at `∞` and `0` -/

section CuspZeroFE

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]

/-- For an arithmetic determinant-one subgroup, `constantTermAt 1 f` equals `valueAtInfty f`. -/
theorem constantTermAt_one_eq_valueAtInfty [Γ.HasDetOne] (f : ModularForm Γ k) :
    constantTermAt 1 f = valueAtInfty f := by
  rw [constantTermAt_eq_valueAtInfty]
  congr 1
  ext z
  simp only [coe_translate, map_one, SlashAction.slash_one]

/-- For an arithmetic determinant-one subgroup, `constantTermAt ModularGroup.S f` equals
`valueAtInfty (translate f ModularGroup.S)`. -/
theorem constantTermAt_S_eq_valueAtInfty [Γ.HasDetOne] (f : ModularForm Γ k) :
    constantTermAt ModularGroup.S f = valueAtInfty (translate f ModularGroup.S) := by
  rw [constantTermAt_eq_valueAtInfty]
  rfl

private lemma valueAtInfty_smul_fun [ModularFormClass F Γ k] (c : ℂ) (f : F) :
    valueAtInfty (c • ⇑f) = c * valueAtInfty f := by
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos_iff.mpr Fact.out
  exact ((TauCeti.ModularFormClass.tendsto_valueAtInfty f hh
    Γ.strictWidthInfty_mem_strictPeriods).const_smul c).limUnder_eq

/-- Scaling a modular form scales its value at `∞`. -/
theorem valueAtInfty_smul (c : ℂ) (f : ModularForm Γ k) :
    valueAtInfty (c • f) = c * valueAtInfty f :=
  valueAtInfty_smul_fun c f

/-- A modular form vanishing at `∞` and `0` (`ModularGroup.S`) induces a strong FE-pair. -/
theorem isStrongFEPair_of_valueAtInfty_eq_zero (hk : 0 < k) [ModularFormClass F Γ k] (f : F)
    (hf_infty : valueAtInfty f = 0)
    (hf_zero : valueAtInfty (translate f ModularGroup.S) = 0) :
    IsStrongFEPair (weakFEPair hk f) where
  hf₀ := hf_infty
  hg₀ := hf_zero

/-- The completed L-function `ModularForm.Λ` of a positive-weight modular form vanishing at `∞`
and `0` is entire. -/
theorem differentiable_Λ_of_valueAtInfty_eq_zero (hk : 0 < k) [ModularFormClass F Γ k] (f : F)
    (hf_infty : valueAtInfty f = 0)
    (hf_zero : valueAtInfty (translate f ModularGroup.S) = 0) :
    Differentiable ℂ (Λ hk f) :=
  (isStrongFEPair_of_valueAtInfty_eq_zero hk f hf_infty hf_zero).differentiable_Λ

/-- For a positive-weight modular form vanishing at `∞` and `0`, `ModularForm.Λ` equals the
Mellin transform of `t ↦ f (ofComplex (I * t))` everywhere on `ℂ`. -/
theorem Λ_eq_mellin_of_valueAtInfty_eq_zero (hk : 0 < k) [ModularFormClass F Γ k] (f : F)
    (hf_infty : valueAtInfty f = 0)
    (hf_zero : valueAtInfty (translate f ModularGroup.S) = 0) :
    Λ hk f = mellin (fun t ↦ f (ofComplex (I * t))) :=
  (isStrongFEPair_of_valueAtInfty_eq_zero hk f hf_infty hf_zero).Λ_eq

/-- The L-function `ModularForm.L` of a positive-weight modular form vanishing at `∞` and `0`
is entire. -/
theorem differentiable_L_of_valueAtInfty_eq_zero (hk : 0 < k) [ModularFormClass F Γ k] (f : F)
    (hf_infty : valueAtInfty f = 0)
    (hf_zero : valueAtInfty (translate f ModularGroup.S) = 0) :
    Differentiable ℂ (L hk f) := by
  have hΛ : Differentiable ℂ (Λ hk f) :=
    differentiable_Λ_of_valueAtInfty_eq_zero hk f hf_infty hf_zero
  rw [L, Function.update_eq_self_iff.2 <| by simp [hf_infty, Gammaℂ]]
  simp only [div_eq_mul_inv]
  fun_prop

/-- Any entire function agreeing with the coefficient Dirichlet series of a positive-weight
modular form vanishing at `∞` and `0` on `Re s > k + 1` equals
`s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s` everywhere on `ℂ`. -/
theorem eq_strictWidthInfty_cpow_mul_L_of_valueAtInfty_eq_zero
    (hk : 0 < k) [ModularFormClass F Γ k] (f : F)
    (hf_infty : valueAtInfty f = 0)
    (hf_zero : valueAtInfty (translate f ModularGroup.S) = 0)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGL : ∀ {s : ℂ}, (k : ℝ) + 1 < s.re →
      G s = LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s) :
    G = fun s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s := by
  have hL : Differentiable ℂ (L hk f) :=
    differentiable_L_of_valueAtInfty_eq_zero hk f hf_infty hf_zero
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      ((Differentiable.const_cpow differentiable_neg
        (Or.inl (Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'))).mul hL)) (by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{s : ℂ | (k : ℝ) + 1 < s.re}, ?_, ?_⟩
      · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
          simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
          linarith : (((k : ℝ) + 2 : ℝ) : ℂ) ∈ {s : ℂ | (k : ℝ) + 1 < s.re})
      · exact fun s hs ↦ (hGL hs).trans (LSeries_qExpansion_coeff_eq hk f hs))

/-- A modular form whose constant terms at `1` and `ModularGroup.S` vanish induces a strong
FE-pair. -/
theorem isStrongFEPair_of_constantTermAt_eq_zero [Γ.HasDetOne] (hk : 0 < k)
    (f : ModularForm Γ k) (hf1 : constantTermAt 1 f = 0)
    (hfS : constantTermAt ModularGroup.S f = 0) :
    IsStrongFEPair (weakFEPair hk f) :=
  isStrongFEPair_of_valueAtInfty_eq_zero hk f
    (constantTermAt_one_eq_valueAtInfty f ▸ hf1)
    (constantTermAt_S_eq_valueAtInfty f ▸ hfS)

/-- The completed L-function `ModularForm.Λ` of a positive-weight modular form whose constant
terms at `1` and `ModularGroup.S` vanish is entire. -/
theorem differentiable_Λ_of_constantTermAt_eq_zero [Γ.HasDetOne] (hk : 0 < k)
    (f : ModularForm Γ k) (hf1 : constantTermAt 1 f = 0)
    (hfS : constantTermAt ModularGroup.S f = 0) :
    Differentiable ℂ (Λ hk f) :=
  (isStrongFEPair_of_constantTermAt_eq_zero hk f hf1 hfS).differentiable_Λ

/-- For a positive-weight modular form whose constant terms at `1` and `ModularGroup.S` vanish,
`ModularForm.Λ` equals the Mellin transform of `t ↦ f (ofComplex (I * t))`. -/
theorem Λ_eq_mellin_of_constantTermAt_eq_zero [Γ.HasDetOne] (hk : 0 < k)
    (f : ModularForm Γ k) (hf1 : constantTermAt 1 f = 0)
    (hfS : constantTermAt ModularGroup.S f = 0) :
    Λ hk f = mellin (fun t ↦ f (ofComplex (I * t))) :=
  (isStrongFEPair_of_constantTermAt_eq_zero hk f hf1 hfS).Λ_eq

/-- The L-function `ModularForm.L` of a positive-weight modular form whose constant terms at `1`
and `ModularGroup.S` vanish is entire. -/
theorem differentiable_L_of_constantTermAt_eq_zero [Γ.HasDetOne] (hk : 0 < k)
    (f : ModularForm Γ k) (hf1 : constantTermAt 1 f = 0)
    (hfS : constantTermAt ModularGroup.S f = 0) :
    Differentiable ℂ (L hk f) :=
  differentiable_L_of_valueAtInfty_eq_zero hk f
    (constantTermAt_one_eq_valueAtInfty f ▸ hf1)
    (constantTermAt_S_eq_valueAtInfty f ▸ hfS)

/-- Any entire function agreeing with the coefficient Dirichlet series of a positive-weight
modular form with vanishing constant terms at `1` and `ModularGroup.S` on `Re s > k + 1` equals
`s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s` everywhere on `ℂ`. -/
theorem eq_strictWidthInfty_cpow_mul_L_of_constantTermAt_eq_zero [Γ.HasDetOne] (hk : 0 < k)
    (f : ModularForm Γ k) (hf1 : constantTermAt 1 f = 0)
    (hfS : constantTermAt ModularGroup.S f = 0)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGL : ∀ {s : ℂ}, (k : ℝ) + 1 < s.re →
      G s = LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s) :
    G = fun s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s :=
  eq_strictWidthInfty_cpow_mul_L_of_valueAtInfty_eq_zero hk f
    (constantTermAt_one_eq_valueAtInfty f ▸ hf1)
    (constantTermAt_S_eq_valueAtInfty f ▸ hfS) hG hGL

/-- Scalar multiplication commutes with `ModularForm.Λ` everywhere on `ℂ`. -/
theorem Λ_smul [Γ.HasDetOne] (hk : 0 < k) (c : ℂ) (f : ModularForm Γ k) (s : ℂ) :
    Λ hk (c • f) s = c * Λ hk f s := by
  have hf0 : valueAtInfty (c • ⇑f) = c * valueAtInfty f := valueAtInfty_smul_fun c f
  have htr : ⇑(translate (c • f) ModularGroup.S) = c • ⇑(translate f ModularGroup.S) := by
    ext z
    rw [coe_translate, coe_translate, FunLike.coe_smul, smul_slash,
      σ_eq_refl_of_det_pos (by simp [ModularGroup.S, Matrix.det_fin_two]),
      ContinuousAlgEquiv.refl_apply]
  have hg0 : valueAtInfty (translate (c • f) ModularGroup.S) =
      c * valueAtInfty (translate f ModularGroup.S) := by
    rw [htr]
    exact valueAtInfty_smul_fun c (translate f ModularGroup.S)
  have hmodif : (weakFEPair hk (c • f)).f_modif = fun x ↦ c • (weakFEPair hk f).f_modif x := by
    ext x
    simp only [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_apply, weakFEPair_f,
      weakFEPair_f₀, weakFEPair_g₀, weakFEPair_ε, weakFEPair_k, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hf0, hg0]
    split_ifs <;> ring
  have hΛ₀ : (weakFEPair hk (c • f)).Λ₀ s = c * (weakFEPair hk f).Λ₀ s := by
    rw [WeakFEPair.Λ₀, WeakFEPair.Λ₀, hmodif, mellin_const_smul, smul_eq_mul]
  rw [Λ, Λ, WeakFEPair.Λ, WeakFEPair.Λ, hΛ₀]
  simp only [weakFEPair_f₀, weakFEPair_g₀, weakFEPair_ε, weakFEPair_k, FunLike.coe_smul, hf0, hg0,
    smul_eq_mul]
  ring

/-- Scalar multiplication commutes with `ModularForm.L` everywhere on `ℂ`. -/
theorem L_smul [Γ.HasDetOne] (hk : 0 < k) (c : ℂ) (f : ModularForm Γ k) (s : ℂ) :
    L hk (c • f) s = c * L hk f s := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hf0 : valueAtInfty (c • ⇑f) = c * valueAtInfty f := valueAtInfty_smul_fun c f
    simp only [L_apply_zero, FunLike.coe_smul, hf0]
    ring
  · rw [L_apply_of_ne_zero hk (c • f) hs, L_apply_of_ne_zero hk f hs, Λ_smul]
    ring

end CuspZeroFE

/-! ### 2. Level-Raising Scaling for Completed and Uncompleted L-Functions -/

private lemma mellin_comp_scaleGL (d : ℕ) [NeZero d] {f g : ℍ → ℂ}
    (hfg : ∀ z : ℍ, g z = f (TauCeti.scaleGL d • z)) (s : ℂ) :
    mellin (fun t : ℝ ↦ g (ofComplex (I * t))) s =
      (d : ℂ) ^ (-s) * mellin (fun t : ℝ ↦ f (ofComplex (I * t))) s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hcongr : mellin (fun t : ℝ ↦ g (ofComplex (I * t))) s =
      mellin (fun t : ℝ ↦ f (ofComplex (I * ((d : ℝ) * t : ℝ)))) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only
    rw [hfg]
    congr 2
    apply UpperHalfPlane.ext
    rw [TauCeti.coe_scaleGL_smul, ofComplex_apply_of_im_pos (by simpa using ht),
      ofComplex_apply_of_im_pos (by simpa using mul_pos hd_pos ht), coe_mk, coe_mk]
    push_cast
    ring
  rw [hcongr, mellin_comp_mul_left (fun u : ℝ ↦ f (ofComplex (I * u))) s hd_pos, smul_eq_mul,
    Complex.ofReal_natCast]

section LevelRaise

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
  [Γ'.HasDetOne] [Γ'.IsArithmetic] {k : ℤ}

/-- Level raising preserves `valueAtInfty`. -/
theorem valueAtInfty_levelRaise (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : ModularForm Γ k) :
    valueAtInfty (TauCeti.ModularForm.levelRaise d h f) = valueAtInfty f := by
  rw [← constantTermAt_one_eq_valueAtInfty, ← constantTermAt_one_eq_valueAtInfty]
  have hct := constantTermAt_levelRaise f h 1 1 (by simp) (by simp)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simpa [hd] using hct

/-- Level raising scales `valueAtInfty (translate _ ModularGroup.S)` by `d ^ (-k)`. -/
theorem valueAtInfty_translate_S_levelRaise (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : ModularForm Γ k) :
    valueAtInfty (translate (TauCeti.ModularForm.levelRaise d h f) ModularGroup.S) =
      (d : ℂ) ^ (-k) * valueAtInfty (translate f ModularGroup.S) := by
  rw [← constantTermAt_S_eq_valueAtInfty, ← constantTermAt_S_eq_valueAtInfty]
  have hct := constantTermAt_levelRaise f h ModularGroup.S ModularGroup.S (by simp) (by simp)
  simpa [div_zpow, one_div, _root_.zpow_neg] using hct

/-- **Level-raising scaling for `ModularForm.Λ`**: if `f` vanishes at `∞` and `0`, then for all
`s : ℂ`, `Λ(V_d f, s) = d ^ (-s) * Λ(f, s)`. -/
theorem Λ_levelRaise_of_valueAtInfty_eq_zero (hk : 0 < k) (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : ModularForm Γ k)
    (hf_infty : valueAtInfty f = 0)
    (hf_zero : valueAtInfty (translate f ModularGroup.S) = 0) (s : ℂ) :
    Λ hk (TauCeti.ModularForm.levelRaise d h f) s = (d : ℂ) ^ (-s) * Λ hk f s := by
  have hg_infty : valueAtInfty (TauCeti.ModularForm.levelRaise d h f) = 0 := by
    rw [valueAtInfty_levelRaise, hf_infty]
  have hg_zero : valueAtInfty (translate (TauCeti.ModularForm.levelRaise d h f) ModularGroup.S) =
      0 := by
    rw [valueAtInfty_translate_S_levelRaise, hf_zero, mul_zero]
  rw [Λ_eq_mellin_of_valueAtInfty_eq_zero hk _ hg_infty hg_zero,
    Λ_eq_mellin_of_valueAtInfty_eq_zero hk f hf_infty hf_zero]
  exact mellin_comp_scaleGL d (TauCeti.ModularForm.levelRaise_apply h f) s

/-- **Level-raising scaling for `ModularForm.L`**: if `f` vanishes at `∞` and `0`, then for all
`s : ℂ`, `L(V_d f, s) = d ^ (-s) * L(f, s)`. -/
theorem L_levelRaise_of_valueAtInfty_eq_zero (hk : 0 < k) (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : ModularForm Γ k)
    (hf_infty : valueAtInfty f = 0)
    (hf_zero : valueAtInfty (translate f ModularGroup.S) = 0) (s : ℂ) :
    L hk (TauCeti.ModularForm.levelRaise d h f) s = (d : ℂ) ^ (-s) * L hk f s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [L_apply_zero, L_apply_zero, valueAtInfty_levelRaise, hf_infty, neg_zero, mul_zero]
  · rw [L_apply_of_ne_zero hk _ hs, L_apply_of_ne_zero hk f hs,
      Λ_levelRaise_of_valueAtInfty_eq_zero hk d h f hf_infty hf_zero s]
    ring

/-- Level-raising scaling for `ModularForm.Λ` in terms of `constantTermAt` at `1` and `S`. -/
theorem Λ_levelRaise_of_constantTermAt_eq_zero (hk : 0 < k) (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : ModularForm Γ k)
    (hf1 : constantTermAt 1 f = 0) (hfS : constantTermAt ModularGroup.S f = 0) (s : ℂ) :
    Λ hk (TauCeti.ModularForm.levelRaise d h f) s = (d : ℂ) ^ (-s) * Λ hk f s :=
  Λ_levelRaise_of_valueAtInfty_eq_zero hk d h f
    (constantTermAt_one_eq_valueAtInfty f ▸ hf1)
    (constantTermAt_S_eq_valueAtInfty f ▸ hfS) s

/-- Level-raising scaling for `ModularForm.L` in terms of `constantTermAt` at `1` and `S`. -/
theorem L_levelRaise_of_constantTermAt_eq_zero (hk : 0 < k) (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : ModularForm Γ k)
    (hf1 : constantTermAt 1 f = 0) (hfS : constantTermAt ModularGroup.S f = 0) (s : ℂ) :
    L hk (TauCeti.ModularForm.levelRaise d h f) s = (d : ℂ) ^ (-s) * L hk f s :=
  L_levelRaise_of_valueAtInfty_eq_zero hk d h f
    (constantTermAt_one_eq_valueAtInfty f ▸ hf1)
    (constantTermAt_S_eq_valueAtInfty f ▸ hfS) s

end LevelRaise

end ModularForm

namespace CuspForm

open ModularForm

/-- Level-raising scaling for `ModularForm.Λ` on cusp forms. -/
theorem Λ_levelRaise {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ'.HasDetOne] [Γ'.IsArithmetic] {k : ℤ} (hk : 0 < k) (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : CuspForm Γ k) (s : ℂ) :
    Λ hk (TauCeti.CuspForm.levelRaise d h f) s = (d : ℂ) ^ (-s) * Λ hk f s := by
  rw [CuspForm.Λ_eq_mellin hk (TauCeti.CuspForm.levelRaise d h f), CuspForm.Λ_eq_mellin hk f]
  exact mellin_comp_scaleGL d (TauCeti.CuspForm.levelRaise_apply h f) s

/-- Level-raising scaling for `ModularForm.L` on cusp forms. -/
theorem L_levelRaise {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ'.HasDetOne] [Γ'.IsArithmetic] {k : ℤ} (hk : 0 < k) (d : ℕ) [NeZero d]
    (h : Γ' ≤ ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • Γ) (f : CuspForm Γ k) (s : ℂ) :
    L hk (TauCeti.CuspForm.levelRaise d h f) s = (d : ℂ) ^ (-s) * L hk f s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [L_apply_zero, L_apply_zero,
      (CuspFormClass.zero_at_infty (TauCeti.CuspForm.levelRaise d h f)).valueAtInfty_eq_zero,
      (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero, neg_zero, mul_zero]
  · rw [L_apply_of_ne_zero hk _ hs, L_apply_of_ne_zero hk f hs, CuspForm.Λ_levelRaise]
    ring

end CuspForm

/-! ### 3. Dirichlet L-Series of Twisted Divisor Sums -/

namespace DirichletCharacter

private lemma twistedDivisorSum_eq_convolution {u v : ℕ} (e : ℕ)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (n : ℕ) :
    LSeries.convolution (fun m : ℕ ↦ ψ m) (fun m : ℕ ↦ φ m * (m : ℂ) ^ e) n =
      twistedDivisorSum e ψ φ n := by
  rw [LSeries.convolution_def, twistedDivisorSum_apply]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (fun a b : ℕ ↦ ψ a * (φ b * (b : ℂ) ^ e))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

private lemma term_mul_pow {v : ℕ} (e : ℕ) (φ : DirichletCharacter ℂ v) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ ↦ φ m * (m : ℂ) ^ e) s n = LSeries.term (φ ·) (s - (e : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [LSeries.term_of_ne_zero hn]
    rw [← Complex.cpow_natCast (n : ℂ) e, Complex.cpow_sub _ _ hn0, div_div_eq_mul_div]

private lemma LSeriesSummable_right {v : ℕ} [NeZero v] (e : ℕ)
    (φ : DirichletCharacter ℂ v) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ φ n * (n : ℂ) ^ e) s := by
  have hs' : 1 < (s - (e : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  exact ((LSeriesSummable_iff (NeZero.ne v) φ).mpr hs').congr fun n ↦
    (term_mul_pow e φ s n).symm

/-- The Dirichlet series of `twistedDivisorSum e ψ φ` converges absolutely on `Re s > e + 1`. -/
theorem LSeriesSummable_twistedDivisorSum {u v : ℕ} [NeZero u] [NeZero v] (e : ℕ)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) {s : ℂ}
    (hs : (e : ℝ) + 1 < s.re) :
    LSeriesSummable (fun n ↦ twistedDivisorSum e ψ φ n) s := by
  have hs1 : 1 < s.re := by linarith [show (0 : ℝ) ≤ e from Nat.cast_nonneg e]
  exact (((LSeriesSummable_iff (NeZero.ne u) ψ).mpr hs1).convolution
    (LSeriesSummable_right e φ hs)).congr
    (fun n ↦ LSeries.term_congr (fun {_} _ ↦ twistedDivisorSum_eq_convolution e ψ φ _) s n)

/-- On `Re s > e + 1`, the Dirichlet series of `twistedDivisorSum e ψ φ` factors as
`ψ.LFunction s * φ.LFunction (s - e)`. -/
theorem LSeries_twistedDivisorSum {u v : ℕ} [NeZero u] [NeZero v] (e : ℕ)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) {s : ℂ}
    (hs : (e : ℝ) + 1 < s.re) :
    LSeries (fun n ↦ twistedDivisorSum e ψ φ n) s = ψ.LFunction s * φ.LFunction (s - (e : ℂ)) := by
  have hs1 : 1 < s.re := by linarith [show (0 : ℝ) ≤ e from Nat.cast_nonneg e]
  have hs' : 1 < (s - (e : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hψ : LSeriesSummable (fun n ↦ ψ n) s := (LSeriesSummable_iff (NeZero.ne u) ψ).mpr hs1
  rw [LSeries_congr (fun {_} _ ↦ (twistedDivisorSum_eq_convolution e ψ φ _).symm) s,
    LSeries_convolution' hψ (LSeriesSummable_right e φ hs),
    ψ.LFunction_eq_LSeries hs1, φ.LFunction_eq_LSeries hs']
  congr 1
  exact tsum_congr (term_mul_pow e φ s)

end DirichletCharacter

/-! ### 4. Cusp Vanishing and L-Functions of Character Eisenstein Series -/

open _root_.ModularForm

namespace TauCeti.EisensteinSeries

open Complex (I)
open Real (pi)
open ZMod (stdAddChar isPrimitive_stdAddChar)

private lemma ne_one_of_ne_one {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) : m ≠ 1 := by
  rintro rfl
  exact hχ (Subsingleton.elim χ 1)

private lemma not_natCast_dvd_one {m : ℕ} (hm : m ≠ 1) : ¬ ((m : ℤ) ∣ 1) :=
  fun hdvd ↦ hm (Int.natCast_dvd.mp hdvd |> Nat.eq_one_of_dvd_one)

section CuspVanishing

variable {u v N t : ℕ} {k : ℤ} [NeZero N]
  (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- If `ψ ≠ 1`, the constant term of `charEisensteinSeriesMF ψ φ hk huv` at `1` (`∞`) vanishes. -/
theorem constantTermAt_one_charEisensteinSeriesMF (hk : 3 ≤ k) (huv : u * v ∣ N) (hψ : ψ ≠ 1) :
    constantTermAt 1 (charEisensteinSeriesMF ψ φ hk huv) = 0 := by
  rw [constantTermAt_charEisensteinSeriesMF]
  simp [ψ.map_zero' (ne_one_of_ne_one hψ)]

/-- If `ψ ≠ 1`, `valueAtInfty (charEisensteinSeriesMF ψ φ hk huv) = 0`. -/
theorem valueAtInfty_charEisensteinSeriesMF_eq_zero (hk : 3 ≤ k) (huv : u * v ∣ N)
    (hψ : ψ ≠ 1) :
    valueAtInfty (charEisensteinSeriesMF ψ φ hk huv) = 0 :=
  (constantTermAt_one_eq_valueAtInfty _).symm.trans
    (constantTermAt_one_charEisensteinSeriesMF ψ φ hk huv hψ)

/-- If `φ ≠ 1`, the constant term of `charEisensteinSeriesMF ψ φ hk huv` at `ModularGroup.S` (`0`)
vanishes. -/
theorem constantTermAt_S_charEisensteinSeriesMF (hk : 3 ≤ k) (huv : u * v ∣ N) (hφ : φ ≠ 1) :
    constantTermAt ModularGroup.S (charEisensteinSeriesMF ψ φ hk huv) = 0 := by
  rw [constantTermAt_charEisensteinSeriesMF]
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := rfl
  simp [hS10, not_natCast_dvd_one (ne_one_of_ne_one hφ)]

/-- If `φ ≠ 1`,
`valueAtInfty (translate (charEisensteinSeriesMF ψ φ hk huv) ModularGroup.S) = 0`. -/
theorem valueAtInfty_translate_S_charEisensteinSeriesMF_eq_zero (hk : 3 ≤ k) (huv : u * v ∣ N)
    (hφ : φ ≠ 1) :
    valueAtInfty (translate (charEisensteinSeriesMF ψ φ hk huv) ModularGroup.S) = 0 :=
  (constantTermAt_S_eq_valueAtInfty _).symm.trans
    (constantTermAt_S_charEisensteinSeriesMF ψ φ hk huv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `charEisensteinSeriesMF ψ φ hk huv` induces a strong FE-pair. -/
theorem isStrongFEPair_charEisensteinSeriesMF (hk : 3 ≤ k) (huv : u * v ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    IsStrongFEPair (weakFEPair (by omega : 0 < k) (charEisensteinSeriesMF ψ φ hk huv)) :=
  isStrongFEPair_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_charEisensteinSeriesMF_eq_zero ψ φ hk huv hψ)
    (valueAtInfty_translate_S_charEisensteinSeriesMF_eq_zero ψ φ hk huv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.Λ` of `charEisensteinSeriesMF ψ φ hk huv` is
entire. -/
theorem differentiable_Λ_charEisensteinSeriesMF (hk : 3 ≤ k) (huv : u * v ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ (ModularForm.Λ (by omega : 0 < k) (charEisensteinSeriesMF ψ φ hk huv)) :=
  (isStrongFEPair_charEisensteinSeriesMF ψ φ hk huv hψ hφ).differentiable_Λ

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.L` of `charEisensteinSeriesMF ψ φ hk huv` is
entire. -/
theorem differentiable_L_charEisensteinSeriesMF (hk : 3 ≤ k) (huv : u * v ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ (ModularForm.L (by omega : 0 < k) (charEisensteinSeriesMF ψ φ hk huv)) :=
  differentiable_L_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_charEisensteinSeriesMF_eq_zero ψ φ hk huv hψ)
    (valueAtInfty_translate_S_charEisensteinSeriesMF_eq_zero ψ φ hk huv hφ)

/-- If `ψ ≠ 1`, the constant term of `charEisensteinSeriesMFRaise ψ φ t hk htuv` at `1` (`∞`)
vanishes. -/
theorem constantTermAt_one_charEisensteinSeriesMFRaise (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hψ : ψ ≠ 1) :
    constantTermAt 1 (charEisensteinSeriesMFRaise ψ φ t hk htuv) = 0 := by
  have : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  have : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [constantTermAt_one_eq_valueAtInfty, charEisensteinSeriesMFRaise_eq_levelRaise,
    valueAtInfty_levelRaise]
  exact valueAtInfty_charEisensteinSeriesMF_eq_zero ψ φ hk dvd_rfl hψ

/-- If `ψ ≠ 1`, `valueAtInfty (charEisensteinSeriesMFRaise ψ φ t hk htuv) = 0`. -/
theorem valueAtInfty_charEisensteinSeriesMFRaise_eq_zero (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hψ : ψ ≠ 1) :
    valueAtInfty (charEisensteinSeriesMFRaise ψ φ t hk htuv) = 0 :=
  (constantTermAt_one_eq_valueAtInfty _).symm.trans
    (constantTermAt_one_charEisensteinSeriesMFRaise ψ φ hk htuv hψ)

/-- If `φ ≠ 1`, the constant term of `charEisensteinSeriesMFRaise ψ φ t hk htuv` at
`ModularGroup.S` (`0`) vanishes. -/
theorem constantTermAt_S_charEisensteinSeriesMFRaise (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hφ : φ ≠ 1) :
    constantTermAt ModularGroup.S (charEisensteinSeriesMFRaise ψ φ t hk htuv) = 0 := by
  have : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  have : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [constantTermAt_S_eq_valueAtInfty, charEisensteinSeriesMFRaise_eq_levelRaise,
    valueAtInfty_translate_S_levelRaise,
    valueAtInfty_translate_S_charEisensteinSeriesMF_eq_zero ψ φ hk dvd_rfl hφ, mul_zero]

/-- If `φ ≠ 1`,
`valueAtInfty (translate (charEisensteinSeriesMFRaise ψ φ t hk htuv) ModularGroup.S) = 0`. -/
theorem valueAtInfty_translate_S_charEisensteinSeriesMFRaise_eq_zero (hk : 3 ≤ k)
    (htuv : t * (u * v) ∣ N) (hφ : φ ≠ 1) :
    valueAtInfty (translate (charEisensteinSeriesMFRaise ψ φ t hk htuv) ModularGroup.S) = 0 :=
  (constantTermAt_S_eq_valueAtInfty _).symm.trans
    (constantTermAt_S_charEisensteinSeriesMFRaise ψ φ hk htuv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `charEisensteinSeriesMFRaise ψ φ t hk htuv` induces a strong
FE-pair. -/
theorem isStrongFEPair_charEisensteinSeriesMFRaise (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    IsStrongFEPair (weakFEPair (by omega : 0 < k) (charEisensteinSeriesMFRaise ψ φ t hk htuv)) :=
  isStrongFEPair_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_charEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hψ)
    (valueAtInfty_translate_S_charEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.Λ` of `charEisensteinSeriesMFRaise ψ φ t hk htuv`
is entire. -/
theorem differentiable_Λ_charEisensteinSeriesMFRaise (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ
      (ModularForm.Λ (by omega : 0 < k) (charEisensteinSeriesMFRaise ψ φ t hk htuv)) :=
  (isStrongFEPair_charEisensteinSeriesMFRaise ψ φ hk htuv hψ hφ).differentiable_Λ

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.L` of `charEisensteinSeriesMFRaise ψ φ t hk htuv`
is entire. -/
theorem differentiable_L_charEisensteinSeriesMFRaise (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ
      (ModularForm.L (by omega : 0 < k) (charEisensteinSeriesMFRaise ψ φ t hk htuv)) :=
  differentiable_L_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_charEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hψ)
    (valueAtInfty_translate_S_charEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hφ)

/-- Level-raising scaling of `ModularForm.Λ` for `charEisensteinSeriesMFRaise`. -/
theorem Λ_charEisensteinSeriesMFRaise_levelRaise (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) (s : ℂ)
    (_huv_ne : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)) :
    ModularForm.Λ (by omega : 0 < k) (charEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ModularForm.Λ (by omega : 0 < k) (charEisensteinSeriesMF ψ φ hk dvd_rfl) s := by
  have : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  rw [charEisensteinSeriesMFRaise_eq_levelRaise]
  exact Λ_levelRaise_of_valueAtInfty_eq_zero (by omega) t _ _
    (valueAtInfty_charEisensteinSeriesMF_eq_zero ψ φ hk dvd_rfl hψ)
    (valueAtInfty_translate_S_charEisensteinSeriesMF_eq_zero ψ φ hk dvd_rfl hφ) s

/-- Level-raising scaling of `ModularForm.L` for `charEisensteinSeriesMFRaise`. -/
theorem L_charEisensteinSeriesMFRaise_levelRaise (hk : 3 ≤ k) (htuv : t * (u * v) ∣ N)
    (hψ : ψ ≠ 1) (hφ : φ ≠ 1) (s : ℂ)
    (_huv_ne : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)) :
    ModularForm.L (by omega : 0 < k) (charEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ModularForm.L (by omega : 0 < k) (charEisensteinSeriesMF ψ φ hk dvd_rfl) s := by
  have : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  rw [charEisensteinSeriesMFRaise_eq_levelRaise]
  exact L_levelRaise_of_valueAtInfty_eq_zero (by omega) t _ _
    (valueAtInfty_charEisensteinSeriesMF_eq_zero ψ φ hk dvd_rfl hψ)
    (valueAtInfty_translate_S_charEisensteinSeriesMF_eq_zero ψ φ hk dvd_rfl hφ) s

end CuspVanishing

section NormalizedCuspVanishing

variable {u v N t k : ℕ} [NeZero N]
  (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- If `ψ ≠ 1`, the constant term of `normalizedCharEisensteinSeriesMF ψ φ hk huv` at `1` (`∞`)
vanishes. -/
theorem constantTermAt_one_normalizedCharEisensteinSeriesMF (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hψ : ψ ≠ 1) :
    constantTermAt 1 (normalizedCharEisensteinSeriesMF ψ φ hk huv) = 0 := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)
  rw [normalizedCharEisensteinSeriesMF_def, map_smul,
    constantTermAt_one_charEisensteinSeriesMF ψ φ hk huv hψ, smul_zero]

/-- If `ψ ≠ 1`, `valueAtInfty (normalizedCharEisensteinSeriesMF ψ φ hk huv) = 0`. -/
theorem valueAtInfty_normalizedCharEisensteinSeriesMF_eq_zero (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hψ : ψ ≠ 1) :
    valueAtInfty (normalizedCharEisensteinSeriesMF ψ φ hk huv) = 0 :=
  (constantTermAt_one_eq_valueAtInfty _).symm.trans
    (constantTermAt_one_normalizedCharEisensteinSeriesMF ψ φ hk huv hψ)

/-- If `φ ≠ 1`, the constant term of `normalizedCharEisensteinSeriesMF ψ φ hk huv` at
`ModularGroup.S` (`0`) vanishes. -/
theorem constantTermAt_S_normalizedCharEisensteinSeriesMF (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hφ : φ ≠ 1) :
    constantTermAt ModularGroup.S (normalizedCharEisensteinSeriesMF ψ φ hk huv) = 0 := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)
  rw [normalizedCharEisensteinSeriesMF_def, map_smul,
    constantTermAt_S_charEisensteinSeriesMF ψ φ hk huv hφ, smul_zero]

/-- If `φ ≠ 1`,
`valueAtInfty (translate (normalizedCharEisensteinSeriesMF ψ φ hk huv) ModularGroup.S) = 0`. -/
theorem valueAtInfty_translate_S_normalizedCharEisensteinSeriesMF_eq_zero (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hφ : φ ≠ 1) :
    valueAtInfty (translate (normalizedCharEisensteinSeriesMF ψ φ hk huv) ModularGroup.S) = 0 :=
  (constantTermAt_S_eq_valueAtInfty _).symm.trans
    (constantTermAt_S_normalizedCharEisensteinSeriesMF ψ φ hk huv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `normalizedCharEisensteinSeriesMF ψ φ hk huv` induces a strong
FE-pair. -/
theorem isStrongFEPair_normalizedCharEisensteinSeriesMF (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    IsStrongFEPair
      (weakFEPair (by omega : 0 < (k : ℤ)) (normalizedCharEisensteinSeriesMF ψ φ hk huv)) :=
  isStrongFEPair_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_normalizedCharEisensteinSeriesMF_eq_zero ψ φ hk huv hψ)
    (valueAtInfty_translate_S_normalizedCharEisensteinSeriesMF_eq_zero ψ φ hk huv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.Λ` of `normalizedCharEisensteinSeriesMF ψ φ hk huv`
is entire. -/
theorem differentiable_Λ_normalizedCharEisensteinSeriesMF (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ
      (ModularForm.Λ (by omega : 0 < (k : ℤ)) (normalizedCharEisensteinSeriesMF ψ φ hk huv)) :=
  (isStrongFEPair_normalizedCharEisensteinSeriesMF ψ φ hk huv hψ hφ).differentiable_Λ

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.L` of `normalizedCharEisensteinSeriesMF ψ φ hk huv`
is entire. -/
theorem differentiable_L_normalizedCharEisensteinSeriesMF (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ
      (ModularForm.L (by omega : 0 < (k : ℤ)) (normalizedCharEisensteinSeriesMF ψ φ hk huv)) :=
  differentiable_L_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_normalizedCharEisensteinSeriesMF_eq_zero ψ φ hk huv hψ)
    (valueAtInfty_translate_S_normalizedCharEisensteinSeriesMF_eq_zero ψ φ hk huv hφ)

/-- If `ψ ≠ 1`, the constant term of `normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv` at `1`
(`∞`) vanishes. -/
theorem constantTermAt_one_normalizedCharEisensteinSeriesMFRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hψ : ψ ≠ 1) :
    constantTermAt 1 (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) = 0 := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
    ((dvd_mul_left (u * v) t).trans htuv))
  rw [normalizedCharEisensteinSeriesMFRaise_eq_smul, map_smul,
    constantTermAt_one_charEisensteinSeriesMFRaise ψ φ hk htuv hψ, smul_zero]

/-- If `ψ ≠ 1`, `valueAtInfty (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) = 0`. -/
theorem valueAtInfty_normalizedCharEisensteinSeriesMFRaise_eq_zero (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hψ : ψ ≠ 1) :
    valueAtInfty (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) = 0 :=
  (constantTermAt_one_eq_valueAtInfty _).symm.trans
    (constantTermAt_one_normalizedCharEisensteinSeriesMFRaise ψ φ hk htuv hψ)

/-- If `φ ≠ 1`, the constant term of `normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv` at
`ModularGroup.S` (`0`) vanishes. -/
theorem constantTermAt_S_normalizedCharEisensteinSeriesMFRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hφ : φ ≠ 1) :
    constantTermAt ModularGroup.S (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) = 0 := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
    ((dvd_mul_left (u * v) t).trans htuv))
  rw [normalizedCharEisensteinSeriesMFRaise_eq_smul, map_smul,
    constantTermAt_S_charEisensteinSeriesMFRaise ψ φ hk htuv hφ, smul_zero]

/-- If `φ ≠ 1`,
`valueAtInfty (translate (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) ModularGroup.S) = 0`.
-/
theorem valueAtInfty_translate_S_normalizedCharEisensteinSeriesMFRaise_eq_zero (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hφ : φ ≠ 1) :
    valueAtInfty
      (translate (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) ModularGroup.S) = 0 :=
  (constantTermAt_S_eq_valueAtInfty _).symm.trans
    (constantTermAt_S_normalizedCharEisensteinSeriesMFRaise ψ φ hk htuv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv` induces
a strong FE-pair. -/
theorem isStrongFEPair_normalizedCharEisensteinSeriesMFRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    IsStrongFEPair
      (weakFEPair (by omega : 0 < (k : ℤ))
        (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv)) :=
  isStrongFEPair_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_normalizedCharEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hψ)
    (valueAtInfty_translate_S_normalizedCharEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hφ)

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.Λ` of
`normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv` is entire. -/
theorem differentiable_Λ_normalizedCharEisensteinSeriesMFRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ
      (ModularForm.Λ (by omega : 0 < (k : ℤ))
        (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv)) :=
  (isStrongFEPair_normalizedCharEisensteinSeriesMFRaise ψ φ hk htuv hψ hφ).differentiable_Λ

/-- When both `ψ ≠ 1` and `φ ≠ 1`, `ModularForm.L` of
`normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv` is entire. -/
theorem differentiable_L_normalizedCharEisensteinSeriesMFRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) :
    Differentiable ℂ
      (ModularForm.L (by omega : 0 < (k : ℤ))
        (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv)) :=
  differentiable_L_of_valueAtInfty_eq_zero (by omega) _
    (valueAtInfty_normalizedCharEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hψ)
    (valueAtInfty_translate_S_normalizedCharEisensteinSeriesMFRaise_eq_zero ψ φ hk htuv hφ)

/-- Level-raising scaling of `ModularForm.Λ` for `normalizedCharEisensteinSeriesMFRaise`. -/
theorem Λ_normalizedCharEisensteinSeriesMFRaise_levelRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) (s : ℂ)
    (_huv_ne : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)) :
    ModularForm.Λ (by omega : 0 < (k : ℤ))
        (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ModularForm.Λ (by omega : 0 < (k : ℤ))
          (normalizedCharEisensteinSeriesMF ψ φ hk dvd_rfl) s := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
    ((dvd_mul_left (u * v) t).trans htuv))
  rw [normalizedCharEisensteinSeriesMFRaise_eq_smul, Λ_smul,
    Λ_charEisensteinSeriesMFRaise_levelRaise ψ φ hk htuv hψ hφ s,
    normalizedCharEisensteinSeriesMF_def (N := u * v) ψ φ hk dvd_rfl, Λ_smul]
  ring

/-- Level-raising scaling of `ModularForm.L` for `normalizedCharEisensteinSeriesMFRaise`. -/
theorem L_normalizedCharEisensteinSeriesMFRaise_levelRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hψ : ψ ≠ 1) (hφ : φ ≠ 1) (s : ℂ)
    (_huv_ne : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)) :
    ModularForm.L (by omega : 0 < (k : ℤ))
        (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ModularForm.L (by omega : 0 < (k : ℤ))
          (normalizedCharEisensteinSeriesMF ψ φ hk dvd_rfl) s := by
  have : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
    ((dvd_mul_left (u * v) t).trans htuv))
  rw [normalizedCharEisensteinSeriesMFRaise_eq_smul, L_smul,
    L_charEisensteinSeriesMFRaise_levelRaise ψ φ hk htuv hψ hφ s,
    normalizedCharEisensteinSeriesMF_def (N := u * v) ψ φ hk dvd_rfl, L_smul]
  ring

end NormalizedCuspVanishing

section LFunctionFactorization

private lemma LSeries_ite_dvd_div (a : ℕ → ℂ) {t : ℕ} (ht : t ≠ 0) (s : ℂ) :
    LSeries (fun n ↦ if t ∣ n then a (n / t) else 0) s = (t : ℂ) ^ (-s) * LSeries a s := by
  rw [LSeries, LSeries, ← tsum_mul_left]
  refine ((mul_right_injective₀ ht).tsum_eq ?_).symm.trans (tsum_congr fun m ↦ ?_)
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_cases htn : t ∣ n
    · obtain ⟨m, rfl⟩ := htn
      exact ⟨m, rfl⟩
    · exfalso
      rcases eq_or_ne n 0 with rfl | hn0 <;> simp [LSeries.term, *] at hn
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have htm : t * m ≠ 0 := mul_ne_zero ht hm0
      simp only [LSeries.term_of_ne_zero htm, LSeries.term_of_ne_zero hm0, dvd_mul_right,
        ↓reduceIte, Nat.mul_div_right m (Nat.pos_of_ne_zero ht)]
      rw [show ((t * m : ℕ) : ℂ) = (t : ℂ) * (m : ℂ) by push_cast; rfl,
        ← Complex.ofReal_natCast t,
        Complex.ofReal_mul_cpow (Nat.cast_nonneg t),
        Complex.ofReal_natCast t, Complex.cpow_neg]
      ring

variable {u v N t k : ℕ} [NeZero N]
  (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- On the half-plane `Re s > k + 1`, the uncompleted L-function of
`normalizedCharEisensteinSeriesMF ψ φ hk huv` factors as
`ψ.LFunction s * φ.LFunction (s - k + 1)` without requiring `ψ ≠ 1` or `φ ≠ 1`. -/
theorem L_normalizedCharEisensteinSeriesMF_of_lt_re (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) {s : ℂ} (hs : (k : ℝ) + 1 < s.re)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (normalizedCharEisensteinSeriesMF ψ φ hk huv) s =
      ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1) := by
  have hkpos : (0 : ℤ) < (k : ℤ) := by omega
  have hq := ModularForm.LSeries_qExpansion_coeff_eq hkpos
    (normalizedCharEisensteinSeriesMF ψ φ hk huv) (by exact_mod_cast hs)
  simp only [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at hq
  rw [← hq, LSeries_congr (fun hn ↦
    qExpansion_normalizedCharEisensteinSeriesMF_coeff ψ φ hk huv hpar hφ hn) s]
  have hk1 : 1 ≤ k := by omega
  have hs' : ((k - 1 : ℕ) : ℝ) + 1 < s.re := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  rw [DirichletCharacter.LSeries_twistedDivisorSum (k - 1) ψ φ hs', Nat.cast_sub hk1, Nat.cast_one]
  ring_nf

/-- When `ψ ≠ 1` and `φ ≠ 1`, the uncompleted L-function of
`normalizedCharEisensteinSeriesMF ψ φ hk huv` factors globally on `ℂ` as
`ψ.LFunction s * φ.LFunction (s - k + 1)`. -/
theorem L_normalizedCharEisensteinSeriesMF (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (s : ℂ)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (normalizedCharEisensteinSeriesMF ψ φ hk huv) s =
      ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1) := by
  let G : ℂ → ℂ := fun z ↦ ψ.LFunction z * φ.LFunction (z - (k : ℂ) + 1)
  have hG : Differentiable ℂ G :=
    (DirichletCharacter.differentiable_LFunction hψne).mul
      ((DirichletCharacter.differentiable_LFunction hφne).comp
        ((differentiable_id.sub_const (k : ℂ)).add_const 1))
  have heq := eq_strictWidthInfty_cpow_mul_L_of_valueAtInfty_eq_zero (by omega : 0 < (k : ℤ))
    (normalizedCharEisensteinSeriesMF ψ φ hk huv)
    (valueAtInfty_normalizedCharEisensteinSeriesMF_eq_zero ψ φ hk huv hψne)
    (valueAtInfty_translate_S_normalizedCharEisensteinSeriesMF_eq_zero ψ φ hk huv hφne)
    hG (fun {z} hz ↦ (L_normalizedCharEisensteinSeriesMF_of_lt_re ψ φ hk huv hpar hφ hz).symm.trans
      (by
        have hq := ModularForm.LSeries_qExpansion_coeff_eq (by omega : 0 < (k : ℤ))
          (normalizedCharEisensteinSeriesMF ψ φ hk huv) (by exact_mod_cast hz)
        simpa using hq.symm))
  have hs := congrFun heq s
  simpa [G] using hs.symm

/-- On `Re s > k + 1`, the uncompleted L-function of
`normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv` factors as
`t ^ (-s) * (ψ.LFunction s * φ.LFunction (s - k + 1))` without requiring `ψ ≠ 1` or `φ ≠ 1`. -/
theorem L_normalizedCharEisensteinSeriesMFRaise_of_lt_re (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) {s : ℂ} (hs : (k : ℝ) + 1 < s.re)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans
      ((dvd_mul_left (u * v) t).trans htuv)))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
      ((dvd_mul_left (u * v) t).trans htuv))) :
    ModularForm.L (by omega : 0 < (k : ℤ))
        (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) * (ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1)) := by
  have : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  have hkpos : (0 : ℤ) < (k : ℤ) := by omega
  have hq := ModularForm.LSeries_qExpansion_coeff_eq hkpos
    (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) (by exact_mod_cast hs)
  simp only [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at hq
  rw [← hq, LSeries_congr (fun hn ↦
    qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff ψ φ hk htuv hpar hφ hn) s,
    LSeries_ite_dvd_div _ (NeZero.ne t) s]
  have hk1 : 1 ≤ k := by omega
  have hs' : ((k - 1 : ℕ) : ℝ) + 1 < s.re := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  rw [DirichletCharacter.LSeries_twistedDivisorSum (k - 1) ψ φ hs', Nat.cast_sub hk1, Nat.cast_one]
  ring_nf

/-- When `ψ ≠ 1` and `φ ≠ 1`, the uncompleted L-function of
`normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv` factors globally on `ℂ` as
`t ^ (-s) * (ψ.LFunction s * φ.LFunction (s - k + 1))`. -/
theorem L_normalizedCharEisensteinSeriesMFRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (s : ℂ)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans
      ((dvd_mul_left (u * v) t).trans htuv)))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
      ((dvd_mul_left (u * v) t).trans htuv))) :
    ModularForm.L (by omega : 0 < (k : ℤ))
        (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) * (ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1)) := by
  have : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [L_normalizedCharEisensteinSeriesMFRaise_levelRaise ψ φ hk htuv hψne hφne s,
    L_normalizedCharEisensteinSeriesMF ψ φ hk dvd_rfl hpar hφ hψne hφne s]

private lemma eisenstein_scale_mul_inv {v k : ℕ} [NeZero v]
    (φ : DirichletCharacter ℂ v) (hφ : φ.IsPrimitive) :
    (2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) *
      (2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * gaussSum φ⁻¹ stdAddChar)⁻¹ = 1 := by
  have hφInv : (φ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hφ
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have hgauss := DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hφInv (isPrimitive_stdAddChar v)
  have hfactorial : ((k - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hscale :
      2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * gaussSum φ⁻¹ stdAddChar ≠ 0 :=
    mul_ne_zero
      (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero k hpi))
        (mul_ne_zero hfactorial (pow_ne_zero k hv))) hgauss
  rw [← div_mul_eq_mul_div, mul_inv_cancel₀ hscale]

/-- On `Re s > k + 1`, the uncompleted L-function of `charEisensteinSeriesMF ψ φ hk huv` factors
as `(2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) *
ψ.LFunction s * φ.LFunction (s - k + 1)` without requiring `ψ ≠ 1` or `φ ≠ 1`. -/
theorem L_charEisensteinSeriesMF_of_lt_re (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) {s : ℂ} (hs : (k : ℝ) + 1 < s.re)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMF ψ φ hk huv) s =
      (2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) *
        ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1) := by
  have hnorm : charEisensteinSeriesMF ψ φ hk huv =
      (2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) •
        normalizedCharEisensteinSeriesMF ψ φ hk huv := by
    rw [normalizedCharEisensteinSeriesMF_def, smul_smul, eisenstein_scale_mul_inv φ hφ, one_smul]
  rw [hnorm, ModularForm.L_smul,
    L_normalizedCharEisensteinSeriesMF_of_lt_re ψ φ hk huv hpar hφ hs]
  ring

/-- When `ψ ≠ 1` and `φ ≠ 1`, the uncompleted L-function of `charEisensteinSeriesMF ψ φ hk huv`
factors globally on `ℂ`. -/
theorem L_charEisensteinSeriesMF (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (s : ℂ)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMF ψ φ hk huv) s =
      (2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) *
        ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1) := by
  have hnorm : charEisensteinSeriesMF ψ φ hk huv =
      (2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) •
        normalizedCharEisensteinSeriesMF ψ φ hk huv := by
    rw [normalizedCharEisensteinSeriesMF_def, smul_smul, eisenstein_scale_mul_inv φ hφ, one_smul]
  rw [hnorm, ModularForm.L_smul,
    L_normalizedCharEisensteinSeriesMF ψ φ hk huv hpar hφ hψne hφne s]
  ring

/-- On `Re s > k + 1`, the uncompleted L-function of `charEisensteinSeriesMFRaise ψ φ t hk htuv`
factors in terms of `ψ.LFunction` and `φ.LFunction` without requiring `ψ ≠ 1` or `φ ≠ 1`. -/
theorem L_charEisensteinSeriesMFRaise_of_lt_re (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) {s : ℂ} (hs : (k : ℝ) + 1 < s.re)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans
      ((dvd_mul_left (u * v) t).trans htuv)))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
      ((dvd_mul_left (u * v) t).trans htuv))) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ((2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) *
          ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1)) := by
  have hnorm : charEisensteinSeriesMFRaise ψ φ t hk htuv =
      (2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) •
        normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv := by
    rw [normalizedCharEisensteinSeriesMFRaise_eq_smul, smul_smul, eisenstein_scale_mul_inv φ hφ,
      one_smul]
  rw [hnorm, ModularForm.L_smul,
    L_normalizedCharEisensteinSeriesMFRaise_of_lt_re ψ φ hk htuv hpar hφ hs]
  ring

/-- When `ψ ≠ 1` and `φ ≠ 1`, the uncompleted L-function of
`charEisensteinSeriesMFRaise ψ φ t hk htuv` factors globally on `ℂ`. -/
theorem L_charEisensteinSeriesMFRaise (hk : 3 ≤ (k : ℤ))
    (htuv : t * (u * v) ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) (s : ℂ)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans
      ((dvd_mul_left (u * v) t).trans htuv)))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
      ((dvd_mul_left (u * v) t).trans htuv))) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMFRaise ψ φ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ((2 * (-2 * π * I) ^ k * gaussSum φ⁻¹ stdAddChar / ((k - 1).factorial * v ^ k)) *
          ψ.LFunction s * φ.LFunction (s - (k : ℂ) + 1)) := by
  have : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [L_charEisensteinSeriesMFRaise_levelRaise ψ φ hk htuv hψne hφne s,
    L_charEisensteinSeriesMF ψ φ hk dvd_rfl hpar hφ hψne hφne s]

/-- On `Re s > k + 1`, in the `(χ, ψ⁻¹)` convention (`E_k(χ, ψ; N_ψ τ)`), the uncompleted
L-function of `charEisensteinSeriesMF χ ψ⁻¹ hk huv` factors as
`(2 * (-2 * π * I) ^ k * gaussSum ψ stdAddChar / ((k - 1).factorial * v ^ k)) *
χ.LFunction s * (ψ⁻¹).LFunction (s - k + 1)`. -/
theorem L_charEisensteinSeriesMF_inv_of_lt_re
    (χ : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : χ (-1) * (ψ⁻¹) (-1) = (-1) ^ (k : ℤ))
    (hψ : ψ.IsPrimitive) {s : ℂ} (hs : (k : ℝ) + 1 < s.re)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMF χ ψ⁻¹ hk huv) s =
      (2 * (-2 * π * I) ^ k * gaussSum ψ stdAddChar / ((k - 1).factorial * v ^ k)) *
        χ.LFunction s * (ψ⁻¹).LFunction (s - (k : ℂ) + 1) := by
  have h := L_charEisensteinSeriesMF_of_lt_re χ ψ⁻¹ hk huv hpar hψ.inv hs
  rwa [inv_inv] at h

/-- When `χ ≠ 1` and `ψ ≠ 1`, in the `(χ, ψ⁻¹)` convention (`E_k(χ, ψ; N_ψ τ)`), the
uncompleted L-function of `charEisensteinSeriesMF χ ψ⁻¹ hk huv` factors globally on `ℂ`. -/
theorem L_charEisensteinSeriesMF_inv
    (χ : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : χ (-1) * (ψ⁻¹) (-1) = (-1) ^ (k : ℤ))
    (hψ : ψ.IsPrimitive) (hχne : χ ≠ 1) (hψne : ψ ≠ 1) (s : ℂ)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans huv))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans huv)) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMF χ ψ⁻¹ hk huv) s =
      (2 * (-2 * π * I) ^ k * gaussSum ψ stdAddChar / ((k - 1).factorial * v ^ k)) *
        χ.LFunction s * (ψ⁻¹).LFunction (s - (k : ℂ) + 1) := by
  have h := L_charEisensteinSeriesMF χ ψ⁻¹ hk huv hpar hψ.inv hχne (inv_ne_one.mpr hψne) s
  rwa [inv_inv] at h

/-- On `Re s > k + 1`, in the `(χ, ψ⁻¹)` convention, the uncompleted L-function of
`charEisensteinSeriesMFRaise χ ψ⁻¹ t hk htuv` factors in terms of `χ.LFunction` and
`(ψ⁻¹).LFunction`. -/
theorem L_charEisensteinSeriesMFRaise_inv_of_lt_re
    (χ : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (htuv : t * (u * v) ∣ N)
    (hpar : χ (-1) * (ψ⁻¹) (-1) = (-1) ^ (k : ℤ))
    (hψ : ψ.IsPrimitive) {s : ℂ} (hs : (k : ℝ) + 1 < s.re)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans
      ((dvd_mul_left (u * v) t).trans htuv)))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
      ((dvd_mul_left (u * v) t).trans htuv))) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMFRaise χ ψ⁻¹ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ((2 * (-2 * π * I) ^ k * gaussSum ψ stdAddChar / ((k - 1).factorial * v ^ k)) *
          χ.LFunction s * (ψ⁻¹).LFunction (s - (k : ℂ) + 1)) := by
  have h := L_charEisensteinSeriesMFRaise_of_lt_re χ ψ⁻¹ hk htuv hpar hψ.inv hs
  rwa [inv_inv] at h

/-- When `χ ≠ 1` and `ψ ≠ 1`, in the `(χ, ψ⁻¹)` convention, the uncompleted L-function of
`charEisensteinSeriesMFRaise χ ψ⁻¹ t hk htuv` factors globally on `ℂ`. -/
theorem L_charEisensteinSeriesMFRaise_inv
    (χ : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (htuv : t * (u * v) ∣ N)
    (hpar : χ (-1) * (ψ⁻¹) (-1) = (-1) ^ (k : ℤ))
    (hψ : ψ.IsPrimitive) (hχne : χ ≠ 1) (hψne : ψ ≠ 1) (s : ℂ)
    (_hu : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans
      ((dvd_mul_left (u * v) t).trans htuv)))
    (_hv : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans
      ((dvd_mul_left (u * v) t).trans htuv))) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (charEisensteinSeriesMFRaise χ ψ⁻¹ t hk htuv) s =
      (t : ℂ) ^ (-s) *
        ((2 * (-2 * π * I) ^ k * gaussSum ψ stdAddChar / ((k - 1).factorial * v ^ k)) *
          χ.LFunction s * (ψ⁻¹).LFunction (s - (k : ℂ) + 1)) := by
  have h := L_charEisensteinSeriesMFRaise χ ψ⁻¹ hk htuv hpar hψ.inv hχne (inv_ne_one.mpr hψne) s
  rwa [inv_inv] at h

end LFunctionFactorization

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private def legendreModFive : DirichletCharacter ℂ 5 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)

private lemma legendreModFive_ne_one : legendreModFive ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact TauCeti.quadraticChar_ringHomComp_ne_one (R := ℂ)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by simp)

private lemma legendreModFive_isPrimitive : legendreModFive.IsPrimitive := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [DirichletCharacter.isPrimitive_def]
  simpa [legendreModFive] using
    DirichletCharacter.conductor_changeLevel_quadraticChar (R := ℂ) (p := 5)
      (by simp) (by decide) (dvd_refl 5)

private lemma legendreModFive_neg_one : legendreModFive (-1) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hquad : legendreModFive.IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod 5)).comp (Int.castRingHom ℂ)
  have h2 : (-1 : ZMod 5) = (2 : ZMod 5) ^ 2 := rfl
  rw [h2, map_pow]
  rcases hquad 2 with h0 | h1 | hneg
  · have h2u : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, rfl, rfl⟩, rfl⟩
    exact absurd h0 (IsUnit.ne_zero (h2u.map legendreModFive))
  · simp [h1]
  · simp [hneg]

/-- **Non-vacuity witness**: the quadratic Dirichlet character modulo `5` is primitive and
non-principal, and its weight-`4` normalized Eisenstein series at level `25` is nonzero, induces a
strong FE-pair, has entire `Λ` and `L`, and satisfies
`L(f, s) = L(χ₅, s) L(χ₅, s - 3)` everywhere on `ℂ`. -/
theorem exists_isStrongFEPair_normalizedCharEisensteinSeriesMF_modFive :
    ∃ (χ : DirichletCharacter ℂ 5)
      (f : ModularForm ((Gamma1 (5 * 5)).map (mapGL ℝ)) ((4 : ℕ) : ℤ)),
      χ ≠ 1 ∧ χ.IsPrimitive ∧ f ≠ 0 ∧
        IsStrongFEPair (weakFEPair (by omega : 0 < ((4 : ℕ) : ℤ)) f) ∧
        Differentiable ℂ (ModularForm.Λ (by omega : 0 < ((4 : ℕ) : ℤ)) f) ∧
        Differentiable ℂ (ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) f) ∧
        ∀ s : ℂ, ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) f s =
          χ.LFunction s * χ.LFunction (s - 3) := by
  have hpar : legendreModFive (-1) * legendreModFive (-1) = (-1 : ℂ) ^ ((4 : ℕ) : ℤ) := by
    rw [legendreModFive_neg_one]
    norm_num
  refine ⟨legendreModFive,
    normalizedCharEisensteinSeriesMF legendreModFive legendreModFive (by omega) (dvd_refl (5 * 5)),
    legendreModFive_ne_one, legendreModFive_isPrimitive,
    normalizedCharEisensteinSeriesMF_ne_zero legendreModFive legendreModFive (by omega)
      (dvd_refl (5 * 5)) hpar legendreModFive_isPrimitive,
    isStrongFEPair_normalizedCharEisensteinSeriesMF legendreModFive legendreModFive (by omega)
      (dvd_refl (5 * 5)) legendreModFive_ne_one legendreModFive_ne_one,
    differentiable_Λ_normalizedCharEisensteinSeriesMF legendreModFive legendreModFive (by omega)
      (dvd_refl (5 * 5)) legendreModFive_ne_one legendreModFive_ne_one,
    differentiable_L_normalizedCharEisensteinSeriesMF legendreModFive legendreModFive (by omega)
      (dvd_refl (5 * 5)) legendreModFive_ne_one legendreModFive_ne_one,
    fun s ↦ ?_⟩
  rw [L_normalizedCharEisensteinSeriesMF legendreModFive legendreModFive (by omega)
    (dvd_refl (5 * 5)) hpar legendreModFive_isPrimitive legendreModFive_ne_one
    legendreModFive_ne_one s]
  congr 1
  ring_nf

private lemma neg_zpow_neg_four (x : ℂ) : (-x) ^ (-(4 : ℤ)) = x ^ (-(4 : ℤ)) := by
  rw [show (-(4 : ℤ)) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    neg_pow]
  norm_num

private lemma even_char_term_eq {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ) :
    χ (n : ZMod m) * (n : ℂ) ^ (-(4 : ℤ)) = LSeries.term (χ ·) 4 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, show (-(4 : ℤ)) = -((4 : ℕ) : ℤ) by rfl, zpow_neg,
      zpow_natCast, show (4 : ℂ) = ((4 : ℕ) : ℂ) by rfl, Complex.cpow_natCast, div_eq_mul_inv]

private lemma even_char_nat_term_eq {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ) :
    χ ((n : ℤ) : ZMod m) * ((n : ℤ) : ℂ) ^ (-(4 : ℤ)) = LSeries.term (χ ·) 4 n := by
  push_cast
  exact even_char_term_eq χ n

private lemma even_char_neg_nat_term_eq {m : ℕ} (χ : DirichletCharacter ℂ m)
    (heven : χ (-1) = 1) (n : ℕ) :
    χ ((-(n : ℤ)) : ZMod m) * ((-(n : ℤ)) : ℂ) ^ (-(4 : ℤ)) = LSeries.term (χ ·) 4 n := by
  push_cast
  rw [← neg_one_mul (n : ZMod m), map_mul, heven, one_mul, neg_zpow_neg_four]
  exact even_char_term_eq χ n

private lemma tsum_even_char_zpow_neg_four_ne_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (heven : χ (-1) = 1) :
    (∑' n : ℤ, χ (n : ZMod m) * (n : ℂ) ^ (-(4 : ℤ))) ≠ 0 := by
  let f : ℤ → ℂ := fun n ↦ χ (n : ZMod m) * (n : ℂ) ^ (-(4 : ℤ))
  change (∑' n : ℤ, f n) ≠ 0
  have hs4 : (1 : ℝ) < (4 : ℂ).re := by norm_num
  have hsum_nat : Summable fun n : ℕ ↦ LSeries.term (χ ·) 4 n :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne m) χ).mpr hs4
  have hsum_pos : Summable fun n : ℕ ↦ f n :=
    hsum_nat.congr fun n ↦ by simpa [f] using (even_char_nat_term_eq χ n).symm
  have hsum_neg : Summable fun n : ℕ ↦ f (-n) :=
    hsum_nat.congr fun n ↦ by simpa [f] using (even_char_neg_nat_term_eq χ heven n).symm
  have hsum_int : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_pos, hsum_neg⟩
  have hpos_pnat : (∑' n : ℕ+, f n) = ∑' n : ℕ+, LSeries.term (χ ·) 4 n :=
    tsum_congr fun n ↦ by simpa [f] using even_char_nat_term_eq χ n
  have hneg_pnat : (∑' n : ℕ+, f (-n)) = ∑' n : ℕ+, LSeries.term (χ ·) 4 n :=
    tsum_congr fun n ↦ by simpa [f] using even_char_neg_nat_term_eq χ heven n
  have hf0 : f 0 = 0 := by simp [f]
  have hL : (∑' n : ℕ, LSeries.term (χ ·) 4 n) = ∑' n : ℕ, LSeries.term (χ ·) 4 (n + 1) := by
    rw [hsum_nat.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  rw [tsum_int_eq_zero_add_tsum_pnat hsum_int, hf0, zero_add, hpos_pnat, hneg_pnat, ← two_mul,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ LSeries.term (χ ·) 4 n), ← hL]
  exact mul_ne_zero two_ne_zero (DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs4)

/-- **Sharpness witness (both characters principal)**: for `ψ = 1` and `φ = 1` at level `1` and
weight `4`, neither `valueAtInfty` nor `valueAtInfty (translate _ ModularGroup.S)` vanishes, so the
induced FE-pair is not strong. -/
theorem not_isStrongFEPair_charEisensteinSeriesMF_one_one :
    let G := charEisensteinSeriesMF (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
      (by omega : 3 ≤ (4 : ℤ)) (dvd_refl (1 * 1))
    valueAtInfty G ≠ 0 ∧ valueAtInfty (translate G ModularGroup.S) ≠ 0 ∧
      ¬ IsStrongFEPair (weakFEPair (by omega : 0 < (4 : ℤ)) G) := by
  intro G
  have h10 : ((1 : SL(2, ℤ)) 1 0) = 0 := rfl
  have h00 : ((1 : SL(2, ℤ)) 0 0) = 1 := rfl
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := rfl
  have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := rfl
  have hone_neg : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ 1, map_one]
  have h1 : valueAtInfty G ≠ 0 := by
    rw [← ModularForm.constantTermAt_one_eq_valueAtInfty, constantTermAt_charEisensteinSeriesMF]
    simp only [h10, h00, Nat.cast_one, one_dvd, ↓reduceIte, neg_zero, Int.ediv_one,
      Int.cast_zero, Int.cast_one, map_one]
    simpa [one_mul] using
      tsum_even_char_zpow_neg_four_ne_zero (1 : DirichletCharacter ℂ 1) hone_neg
  have hS : valueAtInfty (translate G ModularGroup.S) ≠ 0 := by
    rw [← ModularForm.constantTermAt_S_eq_valueAtInfty, constantTermAt_charEisensteinSeriesMF]
    simp only [hS10, hS00, Nat.cast_one, one_dvd, ↓reduceIte, Int.ediv_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero]
    rw [hone_neg]
    simpa [one_mul] using
      tsum_even_char_zpow_neg_four_ne_zero (1 : DirichletCharacter ℂ 1) hone_neg
  exact ⟨h1, hS, fun hstrong ↦ h1 hstrong.hf₀⟩

/-- **Sharpness witness for `ψ ≠ 1`**: there exists a primitive non-principal character `φ` mod `5`
such that `charEisensteinSeriesMF 1 φ` vanishes at `0` (`ModularGroup.S`) but not at `∞` (`1`), so
it does not induce a strong FE-pair. -/
theorem not_isStrongFEPair_charEisensteinSeriesMF_one_left :
    ∃ (φ : DirichletCharacter ℂ 5), φ ≠ 1 ∧ φ.IsPrimitive ∧
      let G := charEisensteinSeriesMF (1 : DirichletCharacter ℂ 1) φ
        (by omega : 3 ≤ (4 : ℤ)) (dvd_refl (1 * 5))
      constantTermAt ModularGroup.S G = 0 ∧ constantTermAt 1 G ≠ 0 ∧
        ¬ IsStrongFEPair (weakFEPair (by omega : 0 < (4 : ℤ)) G) := by
  refine ⟨legendreModFive, legendreModFive_ne_one, legendreModFive_isPrimitive, ?_⟩
  dsimp only
  set G := charEisensteinSeriesMF (1 : DirichletCharacter ℂ 1) legendreModFive
    (by omega : 3 ≤ (4 : ℤ)) (dvd_refl (1 * 5))
  have hS : constantTermAt ModularGroup.S G = 0 :=
    constantTermAt_S_charEisensteinSeriesMF (1 : DirichletCharacter ℂ 1) legendreModFive
      (by omega) (dvd_refl (1 * 5)) legendreModFive_ne_one
  have h1 : constantTermAt 1 G ≠ 0 := by
    rw [constantTermAt_charEisensteinSeriesMF]
    have h10 : ((1 : SL(2, ℤ)) 1 0) = 0 := rfl
    have h00 : ((1 : SL(2, ℤ)) 0 0) = 1 := rfl
    simp only [h10, h00, Nat.cast_ofNat, dvd_zero, ↓reduceIte, neg_zero, Int.zero_ediv,
      Int.cast_zero, Int.cast_one, map_one]
    simpa [one_mul] using tsum_even_char_zpow_neg_four_ne_zero legendreModFive⁻¹
      (by rw [MulChar.inv_apply_eq_inv', legendreModFive_neg_one, inv_one])
  exact ⟨hS, h1, fun hstrong ↦ h1 (by
    rw [ModularForm.constantTermAt_one_eq_valueAtInfty]
    exact hstrong.hf₀)⟩

/-- **Sharpness witness for `φ ≠ 1`**: there exists a primitive non-principal character `ψ` mod `5`
such that `charEisensteinSeriesMF ψ 1` vanishes at `∞` (`1`) but not at `0` (`ModularGroup.S`), so
it does not induce a strong FE-pair. -/
theorem not_isStrongFEPair_charEisensteinSeriesMF_one_right :
    ∃ (ψ : DirichletCharacter ℂ 5), ψ ≠ 1 ∧ ψ.IsPrimitive ∧
      let G := charEisensteinSeriesMF ψ (1 : DirichletCharacter ℂ 1)
        (by omega : 3 ≤ (4 : ℤ)) (dvd_refl (5 * 1))
      constantTermAt 1 G = 0 ∧ constantTermAt ModularGroup.S G ≠ 0 ∧
        ¬ IsStrongFEPair (weakFEPair (by omega : 0 < (4 : ℤ)) G) := by
  refine ⟨legendreModFive, legendreModFive_ne_one, legendreModFive_isPrimitive, ?_⟩
  dsimp only
  set G := charEisensteinSeriesMF legendreModFive (1 : DirichletCharacter ℂ 1)
    (by omega : 3 ≤ (4 : ℤ)) (dvd_refl (5 * 1))
  have h1 : constantTermAt 1 G = 0 :=
    constantTermAt_one_charEisensteinSeriesMF legendreModFive (1 : DirichletCharacter ℂ 1)
      (by omega) (dvd_refl (5 * 1)) legendreModFive_ne_one
  have hS : constantTermAt ModularGroup.S G ≠ 0 := by
    rw [constantTermAt_charEisensteinSeriesMF]
    have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := rfl
    have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := rfl
    simp only [hS10, hS00, Nat.cast_one, one_dvd, ↓reduceIte, Int.ediv_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero]
    rw [legendreModFive_neg_one]
    simpa [mul_one] using
      tsum_even_char_zpow_neg_four_ne_zero legendreModFive legendreModFive_neg_one
  exact ⟨h1, hS, fun hstrong ↦ hS (by
    rw [ModularForm.constantTermAt_S_eq_valueAtInfty]
    exact hstrong.hg₀)⟩

end Witnesses

end TauCeti.EisensteinSeries

end
