/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.NonElementary
public import PaperLib.FieldTheory.IntermediateField.FinGenExtension
public import PaperLib.Geometry.Hyperbolic.GeodesicReflection

import TauCeti.GroupTheory.Finiteness

/-!
# Trace Fields, Hyperbolic Translation Lengths, and Non-Arithmeticity of Fuchsian Length Spectra

This module develops the projective trace field `Matrix.ProjectiveSpecialLinearGroup.traceField`,
spectral and trace-field properties of hyperbolic translation length in `PSL(2, ℝ)`, and Dal'Bo's
non-arithmeticity theorem for the length spectrum of non-elementary subgroups of `PSL(2, ℝ)`:

1. **Projective trace fields in `PSL(2, F)`**:
   - `Matrix.ProjectiveSpecialLinearGroup.traceField`: the subfield of `F` generated over the prime
     subfield by traces of `SL(2, F)` lifts of elements of `Γ ≤ PSL(2, F)` (equivalently by
     `|tr A|` when `F` is linearly ordered, or as `Matrix.GeneralLinearGroup.traceField` of the
     preimage subgroup in `GL(2, F)`).
   - Monotonicity, conjugation invariance, trivial-subgroup evaluation, and finite generation
     (`Matrix.ProjectiveSpecialLinearGroup.field_fg_traceField_of_fg`,
     `Matrix.ProjectiveSpecialLinearGroup.essFiniteType_rat_traceField_of_fg`) for finitely
     generated subgroups of `PSL(2, F)`.
2. **Hyperbolic translation length, eigenvalues, and quadraticity over the trace field**:
   - `Matrix.ProjectiveSpecialLinearGroup.translationLength_pos_iff_isHyperbolic`,
     `translationLength_pow`, `translationLength_zpow`: positivity and homogeneity of
     `translationLength`.
   - `abs_trace_eq_exp_add_exp_neg_half_translationLength`,
     `translationLength_eq_two_mul_log_abs_of_isRoot_charpoly`,
     `exists_isRoot_charpoly_translationLength_eq`,
     `translationLength_eq_two_mul_log_abs_of_conj_diagonal`: exact identification of
     `translationLength g` with `2 * log |λ|` for the eigenvalue `λ` with `|λ| ≥ 1`, and with
     `|tr A| = exp (ℓ / 2) + exp (-ℓ / 2)`.
   - `isIntegral_exp_half_translationLength`,
     `natDegree_minpoly_exp_half_translationLength_le_two`,
     `finrank_adjoin_exp_half_translationLength_le_two`: for any hyperbolic `g ∈ Γ` and subfield
     `K` containing `traceField Γ`, `exp (translationLength g / 2)` is at most quadratic over `K`.
3. **Length spectrum and Dal'Bo's non-arithmeticity theorem**:
   - `Fuchsian.lengthSpectrum Γ`: the set of translation lengths of hyperbolic elements in
     `Γ ≤ PSL(2, ℝ)`.
   - `Fuchsian.dense_addSubgroup_closure_lengthSpectrum`: for every non-elementary subgroup
     `Γ ≤ PSL(2, ℝ)`, `Fuchsian.lengthSpectrum Γ` generates a dense additive subgroup of `ℝ`, proved
     directly from an independent hyperbolic pair `(g, h)` via the non-constant asymptotics of
     `translationLength (g ^ n * h) - n * translationLength g → 2 * log |H₀₀|` and
     `AddSubgroup.dense_of_not_isolated_zero`.
   - `Fuchsian.not_exists_lengthSpectrum_subset_zmultiples`: consequently, `lengthSpectrum Γ` is
     not contained in `ℤ • c` for any `c : ℝ`.
4. **Positive, negative, and sharpness witnesses**:
   - `Fuchsian.sanovSubgroup` has rational trace field `⊥` (`Field.FG`), explicit hyperbolic
     element `sanovA * sanovB` of length `2 * log (3 + 2 * √2)`, and dense additive length group.
   - `Subgroup.zpowers (dilation 1)` is elementary with discrete additive length group `ℤ • 1`,
     witnessing sharpness of `Fuchsian.IsNonElementary`.
   - `⊤ : Subgroup PSL(2, ℝ)` has trace field `⊤`, witnessing sharpness of `[Group.FG Γ]`.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.traceField`,
  `Matrix.ProjectiveSpecialLinearGroup.traceField_def`,
  `Matrix.ProjectiveSpecialLinearGroup.trace_mem_traceField`,
  `Matrix.ProjectiveSpecialLinearGroup.abs_trace_mem_traceField`,
  `Matrix.ProjectiveSpecialLinearGroup.traceField_eq_closure_abs_trace`,
  `Matrix.ProjectiveSpecialLinearGroup.traceField_eq_generalLinearGroup_traceField`,
  `Matrix.ProjectiveSpecialLinearGroup.traceField_mono`,
  `Matrix.ProjectiveSpecialLinearGroup.traceField_conj`,
  `Matrix.ProjectiveSpecialLinearGroup.traceField_conjAct_smul`,
  `Matrix.ProjectiveSpecialLinearGroup.traceField_bot`,
  `Matrix.ProjectiveSpecialLinearGroup.field_fg_traceField_of_fg`,
  `Matrix.ProjectiveSpecialLinearGroup.essFiniteType_rat_traceField_of_fg`
* `Matrix.ProjectiveSpecialLinearGroup.translationLength_pos_iff_isHyperbolic`,
  `Matrix.ProjectiveSpecialLinearGroup.translationLength_eq_zero_of_not_isHyperbolic`,
  `Matrix.ProjectiveSpecialLinearGroup.translationLength_pow`,
  `Matrix.ProjectiveSpecialLinearGroup.translationLength_zpow`,
  `Matrix.ProjectiveSpecialLinearGroup.abs_trace_eq_two_mul_cosh_half_translationLength`,
  `Matrix.ProjectiveSpecialLinearGroup.abs_trace_eq_exp_add_exp_neg_half_translationLength`,
  `Matrix.ProjectiveSpecialLinearGroup.translationLength_eq_two_mul_log_abs_of_isRoot_charpoly`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_isRoot_charpoly_translationLength_eq`,
  `Matrix.ProjectiveSpecialLinearGroup.translationLength_eq_two_mul_log_abs_of_conj_diagonal`,
  `Matrix.ProjectiveSpecialLinearGroup.exp_half_translationLength_sq_sub_mul_add_one`,
  `Matrix.ProjectiveSpecialLinearGroup.isIntegral_exp_half_translationLength`,
  `Matrix.ProjectiveSpecialLinearGroup.natDegree_minpoly_exp_half_translationLength_le_two`,
  `Matrix.ProjectiveSpecialLinearGroup.finrank_adjoin_exp_half_translationLength_le_two`
* `Fuchsian.lengthSpectrum`, `Fuchsian.lengthSpectrum_def`, `Fuchsian.mem_lengthSpectrum_iff`,
  `Fuchsian.translationLength_mem_lengthSpectrum`, `Fuchsian.pos_of_mem_lengthSpectrum`,
  `Fuchsian.lengthSpectrum_mono`, `Fuchsian.lengthSpectrum_conjAct_smul`,
  `Fuchsian.lengthSpectrum_bot`, `Fuchsian.nonempty_lengthSpectrum_of_isNonElementary`,
  `Fuchsian.dense_addSubgroup_closure_lengthSpectrum`,
  `Fuchsian.not_exists_lengthSpectrum_subset_zmultiples`
* Witnesses: `Fuchsian.sanovSubgroup_traceField_eq_bot`,
  `Fuchsian.field_fg_traceField_sanovSubgroup`,
  `Fuchsian.two_mul_log_mem_lengthSpectrum_sanovSubgroup`,
  `Fuchsian.sanovSubgroup_dense_addSubgroup_closure_lengthSpectrum`,
  `Fuchsian.lengthSpectrum_zpowers_dilation_one`,
  `Fuchsian.not_dense_addSubgroup_closure_lengthSpectrum_zpowers_dilation_one`,
  `Fuchsian.traceField_top_psl_two_real`, `Fuchsian.not_field_fg_traceField_top_psl_two_real`,
  `Fuchsian.not_group_fg_top_psl_two_real`

## References

* George Peterzil, Guy Sapire, *Irrationality of the Length Spectrum*, arXiv:2503.03461 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MulAction OnePoint Polynomial Set Subgroup Topology
open scoped IntermediateField MatrixGroups Pointwise

/-! ### 1. Projective Trace Fields in `PSL(2, F)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

section TraceField

variable {F : Type*} [Field F]

/-- The projective trace field `ℚ(tr A : [A] ∈ Γ)` of a subgroup `Γ ≤ PSL(2, F)`, generated over
the prime subfield of `F` by the traces of all `SL(2, F)` lifts of elements of `Γ`. -/
@[expose] def traceField (Γ : Subgroup PSL(2, F)) : Subfield F :=
  Subfield.closure
    { t : F | ∃ A : SL(2, F), (A : PSL(2, F)) ∈ Γ ∧
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) = t }

/-- Definitional unfolding of `Matrix.ProjectiveSpecialLinearGroup.traceField`. -/
lemma traceField_def (Γ : Subgroup PSL(2, F)) :
    traceField Γ = Subfield.closure
      { t : F | ∃ A : SL(2, F), (A : PSL(2, F)) ∈ Γ ∧
        Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) = t } := rfl

/-- The trace of any `SL(2, F)` lift of an element of `Γ` lies in `traceField Γ`. -/
@[simp]
lemma trace_mem_traceField {Γ : Subgroup PSL(2, F)} {A : SL(2, F)} (hA : (A : PSL(2, F)) ∈ Γ) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) ∈ traceField Γ :=
  Subfield.subset_closure ⟨A, hA, rfl⟩

/-- Over a linearly ordered field, the absolute value of the trace of any lift of an element of `Γ`
lies in `traceField Γ`. -/
lemma abs_trace_mem_traceField [LinearOrder F]
    {Γ : Subgroup PSL(2, F)} {A : SL(2, F)} (hA : (A : PSL(2, F)) ∈ Γ) :
    |Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)| ∈ traceField Γ := by
  rcases abs_choice (Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)) with hpos | hneg
  · rw [hpos]; exact trace_mem_traceField hA
  · rw [hneg]; exact (traceField Γ).neg_mem (trace_mem_traceField hA)

/-- Over a linearly ordered field, `traceField Γ` is generated by the absolute values of traces of
lifts of elements of `Γ`. -/
theorem traceField_eq_closure_abs_trace [LinearOrder F] [IsStrictOrderedRing F]
    (Γ : Subgroup PSL(2, F)) :
    traceField Γ = Subfield.closure
      { t : F | ∃ A : SL(2, F), (A : PSL(2, F)) ∈ Γ ∧
        |Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)| = t } := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
  · rintro _ ⟨A, hA, rfl⟩
    rcases le_total 0 (Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)) with h0 | h0
    · rw [← abs_of_nonneg h0]
      exact Subfield.subset_closure ⟨A, hA, rfl⟩
    · have hmem : |Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)| ∈
          Subfield.closure { t : F | ∃ A : SL(2, F), (A : PSL(2, F)) ∈ Γ ∧
            |Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)| = t } :=
        Subfield.subset_closure ⟨A, hA, rfl⟩
      rw [← neg_neg (Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)), ← abs_of_nonpos h0]
      exact Subfield.neg_mem _ hmem
  · rintro _ ⟨A, hA, rfl⟩
    exact abs_trace_mem_traceField hA

/-- `Matrix.ProjectiveSpecialLinearGroup.traceField Γ` coincides with
`Matrix.GeneralLinearGroup.traceField` applied to the preimage subgroup of `Γ` in `GL(2, F)`. -/
theorem traceField_eq_generalLinearGroup_traceField (Γ : Subgroup PSL(2, F)) :
    traceField Γ = Matrix.GeneralLinearGroup.traceField
      ((Γ.comap (QuotientGroup.mk' (Subgroup.center (SL(2, F))))).map
        Matrix.SpecialLinearGroup.toGL) := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
  · rintro _ ⟨A, hA, rfl⟩
    have hmem : Matrix.SpecialLinearGroup.toGL A ∈
        (Γ.comap (QuotientGroup.mk' (Subgroup.center (SL(2, F))))).map
          Matrix.SpecialLinearGroup.toGL :=
      ⟨A, hA, rfl⟩
    simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
      Matrix.GeneralLinearGroup.trace_mem_traceField hmem
  · rintro _ ⟨⟨g, A, hA, rfl⟩, rfl⟩
    simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using trace_mem_traceField hA

/-- Monotonicity of `Matrix.ProjectiveSpecialLinearGroup.traceField` under subgroup inclusion. -/
theorem traceField_mono {Γ₁ Γ₂ : Subgroup PSL(2, F)} (h : Γ₁ ≤ Γ₂) :
    traceField Γ₁ ≤ traceField Γ₂ :=
  Subfield.closure_le.mpr (by rintro _ ⟨A, hA, rfl⟩; exact trace_mem_traceField (h hA))

/-- Conjugation in `PSL(2, F)` preserves `traceField`. -/
@[simp, grind =]
theorem traceField_conj (Γ : Subgroup PSL(2, F)) (g : PSL(2, F)) :
    traceField (Γ.map (↑(MulAut.conj g) : PSL(2, F) →* PSL(2, F))) = traceField Γ := by
  obtain ⟨S, rfl⟩ := QuotientGroup.mk_surjective g
  have htr : ∀ A : SL(2, F),
      Matrix.trace ((S * A * S⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) := fun A ↦ by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨h, hh, hconj⟩ := hA
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective h
    have hmk : ((S⁻¹ * A * S : SL(2, F)) : PSL(2, F)) = (B : PSL(2, F)) := by
      have h1 : (S : PSL(2, F)) * (B : PSL(2, F)) * (S : PSL(2, F))⁻¹ = (A : PSL(2, F)) := hconj
      calc ((S⁻¹ * A * S : SL(2, F)) : PSL(2, F))
          = (S : PSL(2, F))⁻¹ * (A : PSL(2, F)) * (S : PSL(2, F)) := by
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        _ = (S : PSL(2, F))⁻¹ * ((S : PSL(2, F)) * (B : PSL(2, F)) * (S : PSL(2, F))⁻¹) *
            (S : PSL(2, F)) := by rw [h1]
        _ = (B : PSL(2, F)) := by group
    rcases mk_eq_mk_iff.mp hmk with hpos | hneg
    · have hA_eq : A = S * B * S⁻¹ := by
        calc A = S * (S⁻¹ * A * S) * S⁻¹ := by group
          _ = S * B * S⁻¹ := by rw [hpos]
      rw [hA_eq, htr B]
      exact trace_mem_traceField hh
    · have hB_eq : S⁻¹ * A * S = -B := by rw [hneg, neg_neg]
      have hA_eq : A = -(S * B * S⁻¹) := by
        calc A = S * (S⁻¹ * A * S) * S⁻¹ := by group
          _ = S * (-B) * S⁻¹ := by rw [hB_eq]
          _ = -(S * B * S⁻¹) := by simp
      rw [hA_eq, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, htr B]
      exact (traceField Γ).neg_mem (trace_mem_traceField hh)
  · rintro _ ⟨A, hA, rfl⟩
    rw [← htr A]
    have hmem : ((S * A * S⁻¹ : SL(2, F)) : PSL(2, F)) ∈
        Γ.map (↑(MulAut.conj (S : PSL(2, F))) : PSL(2, F) →* PSL(2, F)) := by
      refine ⟨(A : PSL(2, F)), hA, ?_⟩
      simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact trace_mem_traceField hmem

/-- Pointwise `ConjAct` conjugation preserves `traceField`. -/
@[simp, grind =]
theorem traceField_conjAct_smul (Γ : Subgroup PSL(2, F)) (g : PSL(2, F)) :
    traceField (ConjAct.toConjAct g • Γ) = traceField Γ := by
  have heq : ConjAct.toConjAct g • Γ =
      Γ.map (↑(MulAut.conj g) : PSL(2, F) →* PSL(2, F)) := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map]
    constructor
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, ?_⟩
      · simpa [ConjAct.smul_def, mul_assoc] using hx
      · change g * (g⁻¹ * x * g) * g⁻¹ = x
        group
    · rintro ⟨y, hy, rfl⟩
      simpa [ConjAct.smul_def, MulAut.conj_apply, mul_assoc] using hy
  rw [heq, traceField_conj]

/-- The trivial subgroup of `PSL(2, F)` has trace field equal to the prime subfield `⊥`. -/
@[simp, grind =]
theorem traceField_bot : traceField (⊥ : Subgroup PSL(2, F)) = ⊥ := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) bot_le
  rintro _ ⟨A, hA, rfl⟩
  have h1 : (A : PSL(2, F)) = (1 : SL(2, F)) := Subgroup.mem_bot.mp hA
  rcases mk_eq_mk_iff.mp h1 with hpos | hneg
  · have hA1 : A = 1 := hpos.symm
    rw [hA1, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    exact natCast_mem (⊥ : Subfield F) 2
  · have hA1 : A = -1 := by rw [← neg_eq_iff_eq_neg]; exact hneg.symm
    rw [hA1, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
    exact (⊥ : Subfield F).neg_mem (natCast_mem (⊥ : Subfield F) 2)

/-- The projective trace field of any finitely generated subgroup `Γ ≤ PSL(2, F)` is a finitely
generated field (`Field.FG`). -/
theorem field_fg_traceField_of_fg (Γ : Subgroup PSL(2, F)) [Group.FG Γ] :
    Field.FG (traceField Γ) := by
  let π : SL(2, F) →* PSL(2, F) := QuotientGroup.mk' (Subgroup.center (SL(2, F)))
  let Γtilde : Subgroup SL(2, F) := Γ.comap π
  have hmap : Γtilde.map π = Γ :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) Γ
  have hmap_fg : (Γtilde.map π).FG := by
    rw [hmap]
    exact (Group.fg_iff_subgroup_fg Γ).mp ‹Group.FG Γ›
  have hker_fin : Finite ↥(Γtilde ⊓ π.ker) := by
    have hinj : Function.Injective
        (fun x : ↥(Γtilde ⊓ π.ker) ↦ (⟨x.val, by
          have hx : x.val ∈ π.ker := (Subgroup.mem_inf.mp x.property).2
          simpa [π] using hx⟩ : Subgroup.center (SL(2, F)))) :=
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : Subgroup.center (SL(2, F)) → SL(2, F)) h)
    have : Finite (Subgroup.center (SL(2, F))) := Matrix.SpecialLinearGroup.finite_center
    exact Finite.of_injective _ hinj
  have hker_fg : (Γtilde ⊓ π.ker).FG :=
    (Subgroup.fg_iff _).mpr ⟨_, Subgroup.closure_eq _, @Set.toFinite _ _ hker_fin⟩
  have htilde_fg : Γtilde.FG := Subgroup.fg_of_fg_map_of_fg_inf_ker π hmap_fg hker_fg
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff Γtilde).mp htilde_fg
  let Δ : Subgroup (GL (Fin 2) F) := Γtilde.map Matrix.SpecialLinearGroup.toGL
  have hΔ_eq : Δ = Subgroup.closure (Matrix.SpecialLinearGroup.toGL '' S) := by
    dsimp only [Δ]
    rw [← hS, MonoidHom.map_closure]
  have hΔ_fg : Group.FG Δ :=
    (Subgroup.fg_iff Δ).mpr ⟨Matrix.SpecialLinearGroup.toGL '' S, hΔ_eq.symm, hSfin.image _⟩
  rw [traceField_eq_generalLinearGroup_traceField]
  exact Matrix.GeneralLinearGroup.field_fg_traceField_of_fg Δ

/-- Over a field of characteristic zero, the projective trace field of any finitely generated
subgroup `Γ ≤ PSL(2, F)` is essentially of finite type over `ℚ`. -/
theorem essFiniteType_rat_traceField_of_fg [CharZero F] (Γ : Subgroup PSL(2, F)) [Group.FG Γ] :
    Algebra.EssFiniteType ℚ (traceField Γ) :=
  (Field.fg_iff_essFiniteType_rat (traceField Γ)).mp (field_fg_traceField_of_fg Γ)

end TraceField

/-! ### 2. Hyperbolic Translation Length, Eigenvalues, and Quadraticity Over Trace Fields -/

section TranslationLength

open Matrix.SpecialLinearGroup (dilation)

/-- `0 < translationLength g` if and only if `g` is hyperbolic (`IsHyperbolic g`). -/
theorem translationLength_pos_iff_isHyperbolic (g : PSL(2, ℝ)) :
    0 < translationLength g ↔ IsHyperbolic g :=
  (TauCeti.UpperHalfPlane.translationLength_pos_iff_isHyperbolic g).trans
    (TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic g)

/-- `translationLength g = 0` for every non-hyperbolic element `g : PSL(2, ℝ)`. -/
theorem translationLength_eq_zero_of_not_isHyperbolic {g : PSL(2, ℝ)} (hg : ¬ IsHyperbolic g) :
    translationLength g = 0 :=
  TauCeti.UpperHalfPlane.translationLength_eq_zero_of_not_isHyperbolic
    (mt (TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic g).mp hg)

/-- `translationLength` scales linearly under natural-number powers. -/
theorem translationLength_pow (g : PSL(2, ℝ)) (n : ℕ) :
    translationLength (g ^ n) = (n : ℝ) * translationLength g := by
  by_cases hg : IsHyperbolic g
  · obtain ⟨σ, s, hs, rfl⟩ := Fuchsian.isHyperbolic_iff_exists_conj_dilation.mp hg
    have hpow : (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) ^ n =
        σ * ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
      rw [← zpow_natCast, conj_zpow, ← QuotientGroup.mk_zpow,
        Matrix.SpecialLinearGroup.dilation_zpow]
      simp
    rw [hpow, translationLength_conj_dilation, translationLength_conj_dilation,
      abs_of_pos hs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hs.le)]
  · by_cases hn : n = 0
    · subst hn; simp
    · have hpow_nh : ¬ IsHyperbolic (g ^ n) := by
        rw [← zpow_natCast, Fuchsian.isHyperbolic_zpow_iff (Int.natCast_ne_zero.mpr hn)]
        exact hg
      rw [translationLength_eq_zero_of_not_isHyperbolic hpow_nh,
        translationLength_eq_zero_of_not_isHyperbolic hg, mul_zero]

/-- `translationLength` scales by `|(n : ℝ)|` under integer powers. -/
theorem translationLength_zpow (g : PSL(2, ℝ)) (n : ℤ) :
    translationLength (g ^ n) = |(n : ℝ)| * translationLength g := by
  rcases le_total 0 n with hn | hn
  · lift n to ℕ using hn
    rw [zpow_natCast, translationLength_pow, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · lift -n to ℕ using neg_nonneg.mpr hn with m hm
    have hnm : n = -(m : ℤ) := by omega
    rw [hnm, _root_.zpow_neg g (m : ℤ), zpow_natCast, translationLength_inv, translationLength_pow,
      Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]

/-- Every `SL(2, ℝ)` lift of a hyperbolic `g : PSL(2, ℝ)` satisfies
`|tr A| = 2 * cosh (translationLength g / 2)`. -/
theorem abs_trace_eq_two_mul_cosh_half_translationLength {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g) :
    |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * Real.cosh (translationLength g / 2) :=
  TauCeti.UpperHalfPlane.abs_trace_eq_two_mul_cosh_half_translationLength
    ((TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic g).mpr hg) hA

/-- Every `SL(2, ℝ)` lift of a hyperbolic `g : PSL(2, ℝ)` satisfies
`|tr A| = exp (translationLength g / 2) + exp (-(translationLength g / 2))`. -/
theorem abs_trace_eq_exp_add_exp_neg_half_translationLength {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g) :
    |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| =
      Real.exp (translationLength g / 2) + Real.exp (-(translationLength g / 2)) := by
  rw [abs_trace_eq_two_mul_cosh_half_translationLength hg hA, Real.cosh_eq]
  ring

private lemma abs_add_inv_eq_abs_add_abs_inv (lam : ℝ) :
    |lam + lam⁻¹| = |lam| + |lam|⁻¹ := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hle : lam + lam⁻¹ ≤ 0 := add_nonpos hneg.le (inv_nonpos.mpr hneg.le)
    rw [abs_of_nonpos hle, abs_of_neg hneg, neg_add, inv_neg]
  · simp
  · have hge : 0 ≤ lam + lam⁻¹ := add_nonneg hpos.le (inv_nonneg.mpr hpos.le)
    rw [abs_of_nonneg hge, abs_of_pos hpos]

/-- **Spectral formula for hyperbolic translation length**: if `g : PSL(2, ℝ)` is hyperbolic with
lift `A : SL(2, ℝ)` and `lam : ℝ` is an eigenvalue of `A` (a root of `A.charpoly`) satisfying
`1 ≤ |lam|`, then `translationLength g = 2 * Real.log |lam|`. -/
theorem translationLength_eq_two_mul_log_abs_of_isRoot_charpoly {g : PSL(2, ℝ)}
    (hg : IsHyperbolic g) {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g) {lam : ℝ}
    (hroot : Polynomial.IsRoot (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly lam)
    (hlam : 1 ≤ |lam|) :
    translationLength g = 2 * Real.log |lam| := by
  have hchar : (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (A : Matrix (Fin 2) (Fin 2) ℝ).trace * Polynomial.X +
        Polynomial.C (1 : ℝ) := by
    rw [Matrix.charpoly_fin_two, A.det_coe]
  rw [Polynomial.IsRoot.def, hchar] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0] at hlam
    norm_num at hlam
  have htr_lam : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = lam + lam⁻¹ := by
    field_simp [hlam_ne]
    linear_combination -hroot
  have habs_lam : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = |lam| + |lam|⁻¹ := by
    rw [htr_lam, abs_add_inv_eq_abs_add_abs_inv]
  set e : ℝ := Real.exp (translationLength g / 2)
  have hlen_pos : 0 < translationLength g := (translationLength_pos_iff_isHyperbolic g).mpr hg
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by linarith)
  have habs_e : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = e + e⁻¹ := by
    rw [abs_trace_eq_exp_add_exp_neg_half_translationLength hg hA, Real.exp_neg]
  have hprod : (|lam| - e) * (|lam| * e - 1) = 0 := by
    have he_ne : e ≠ 0 := (Real.exp_pos _).ne'
    have hlam_abs_ne : |lam| ≠ 0 := (zero_lt_one.trans_le hlam).ne'
    have heq : |lam| + |lam|⁻¹ = e + e⁻¹ := habs_lam.symm.trans habs_e
    field_simp [he_ne, hlam_abs_ne] at heq
    linear_combination heq
  have hfac_ne : |lam| * e - 1 ≠ 0 := by nlinarith
  have hlam_eq : |lam| = e := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hfac_ne)
  rw [hlam_eq, Real.log_exp]
  ring

/-- Every `SL(2, ℝ)` lift of a hyperbolic `g : PSL(2, ℝ)` has a real eigenvalue `lam` with
`1 < |lam|` and `translationLength g = 2 * Real.log |lam|`. -/
theorem exists_isRoot_charpoly_translationLength_eq {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g) :
    ∃ lam : ℝ, 1 < |lam| ∧
      Polynomial.IsRoot (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly lam ∧
      translationLength g = 2 * Real.log |lam| := by
  set e : ℝ := Real.exp (translationLength g / 2)
  have hlen_pos : 0 < translationLength g := (translationLength_pos_iff_isHyperbolic g).mpr hg
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by linarith)
  have he_ne : e ≠ 0 := (Real.exp_pos _).ne'
  have habs_e : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = e + e⁻¹ := by
    rw [abs_trace_eq_exp_add_exp_neg_half_translationLength hg hA, Real.exp_neg]
  have hchar : (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (A : Matrix (Fin 2) (Fin 2) ℝ).trace * Polynomial.X +
        Polynomial.C (1 : ℝ) := by
    rw [Matrix.charpoly_fin_two, A.det_coe]
  rcases abs_choice (A : Matrix (Fin 2) (Fin 2) ℝ).trace with hpos | hneg
  · refine ⟨e, by rwa [abs_of_pos (zero_lt_one.trans he_gt)], ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, hchar]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = e + e⁻¹ := hpos ▸ habs_e
      rw [htr]
      field_simp [he_ne]
      ring
    · rw [abs_of_pos (zero_lt_one.trans he_gt), Real.log_exp]
      ring
  · refine ⟨-e, by rw [abs_neg, abs_of_pos (zero_lt_one.trans he_gt)]; exact he_gt, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, hchar]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = -(e + e⁻¹) := by
        linarith [hneg, habs_e]
      rw [htr]
      field_simp [he_ne]
      ring
    · rw [abs_neg, abs_of_pos (zero_lt_one.trans he_gt), Real.log_exp]
      ring

/-- If a lift `A : SL(2, ℝ)` of a hyperbolic `g : PSL(2, ℝ)` is conjugated to `Matrix.diagonal d`
by `P : GL (Fin 2) ℝ` with `1 ≤ |d 0|`, then `translationLength g = 2 * Real.log |d 0|`. -/
theorem translationLength_eq_two_mul_log_abs_of_conj_diagonal {g : PSL(2, ℝ)}
    (hg : IsHyperbolic g) {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g)
    {P : GL (Fin 2) ℝ} {d : Fin 2 → ℝ}
    (hdiag : (P : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) *
      ((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal d)
    (hd0 : 1 ≤ |d 0|) :
    translationLength g = 2 * Real.log |d 0| := by
  have hP_mul : (P⁻¹ : GL (Fin 2) ℝ).val * (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp
  have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = d 0 + d 1 := by
    have htc : (Matrix.diagonal d).trace = (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rw [← hdiag, Matrix.trace_mul_cycle, hP_mul, Matrix.one_mul]
    rw [← htc, Matrix.trace_fin_two]
    simp
  have hdet : d 0 * d 1 = 1 := by
    have hd : (Matrix.diagonal d).det = 1 := by
      rw [← hdiag, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
      have hPP : (P : Matrix (Fin 2) (Fin 2) ℝ) *
          ((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp
      rw [hPP, Matrix.det_one, one_mul, A.det_coe]
    simpa [Matrix.det_diagonal, Fin.prod_univ_two] using hd
  refine translationLength_eq_two_mul_log_abs_of_isRoot_charpoly hg hA ?_ hd0
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, A.det_coe, htr]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -hdet

/-- For hyperbolic `g : PSL(2, ℝ)` with lift `A : SL(2, ℝ)`, `x = exp (translationLength g / 2)`
satisfies the quadratic equation `x ^ 2 - |tr A| * x + 1 = 0`. -/
theorem exp_half_translationLength_sq_sub_mul_add_one {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g) :
    Real.exp (translationLength g / 2) ^ 2 -
      |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| * Real.exp (translationLength g / 2) + 1 = 0 := by
  rw [abs_trace_eq_exp_add_exp_neg_half_translationLength hg hA, Real.exp_neg]
  have he : Real.exp (translationLength g / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [he]
  ring

private lemma exists_quadratic_root_exp_half_translationLength {Γ : Subgroup PSL(2, ℝ)}
    {K : Type*} [Field K] [Algebra K ℝ]
    (hK : ∀ x ∈ traceField Γ, x ∈ Set.range (algebraMap K ℝ))
    {g : PSL(2, ℝ)} (hgΓ : g ∈ Γ) (hg : IsHyperbolic g) :
    ∃ p : K[X], p.Monic ∧ p.natDegree ≤ 2 ∧
      Polynomial.aeval (Real.exp (translationLength g / 2)) p = 0 := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
  obtain ⟨t, ht⟩ := hK |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|
    (abs_trace_mem_traceField (hA ▸ hgΓ))
  let p : K[X] := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1
  have hp_mon : p.Monic := by
    dsimp only [p]
    monicity!
  have hp_deg : p.natDegree ≤ 2 := by
    dsimp only [p]
    compute_degree!
  have hp_root : Polynomial.aeval (Real.exp (translationLength g / 2)) p = 0 := by
    simp only [p, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, ht]
    exact exp_half_translationLength_sq_sub_mul_add_one hg hA
  exact ⟨p, hp_mon, hp_deg, hp_root⟩

/-- For any hyperbolic `g ∈ Γ` and subfield `K : Subfield ℝ` containing `traceField Γ`,
`exp (translationLength g / 2)` is integral over `K`. -/
theorem isIntegral_exp_half_translationLength {Γ : Subgroup PSL(2, ℝ)} {K : Subfield ℝ}
    (hK : traceField Γ ≤ K) {g : PSL(2, ℝ)} (hgΓ : g ∈ Γ) (hg : IsHyperbolic g) :
    IsIntegral K (Real.exp (translationLength g / 2)) := by
  obtain ⟨p, hp_mon, -, hp_root⟩ :=
    exists_quadratic_root_exp_half_translationLength
      (K := K) (fun x hx ↦ ⟨⟨x, hK hx⟩, rfl⟩) hgΓ hg
  exact ⟨p, hp_mon, hp_root⟩

/-- For any hyperbolic `g ∈ Γ` and subfield `K : Subfield ℝ` containing `traceField Γ`, the
minimal polynomial of `exp (translationLength g / 2)` over `K` has degree at most `2`. -/
theorem natDegree_minpoly_exp_half_translationLength_le_two {Γ : Subgroup PSL(2, ℝ)}
    {K : Subfield ℝ} (hK : traceField Γ ≤ K) {g : PSL(2, ℝ)} (hgΓ : g ∈ Γ)
    (hg : IsHyperbolic g) :
    (minpoly K (Real.exp (translationLength g / 2))).natDegree ≤ 2 := by
  obtain ⟨p, hp_mon, hp_deg, hp_root⟩ :=
    exists_quadratic_root_exp_half_translationLength
      (K := K) (fun x hx ↦ ⟨⟨x, hK hx⟩, rfl⟩) hgΓ hg
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hp_root) hp_mon.ne_zero).trans hp_deg

/-- For any hyperbolic `g ∈ Γ` and field extension `K / ℚ` embedding into `ℝ` with image containing
`traceField Γ`, the simple extension `K⟮exp (translationLength g / 2)⟯` has degree at most `2`
over `K`. -/
theorem finrank_adjoin_exp_half_translationLength_le_two {Γ : Subgroup PSL(2, ℝ)}
    {K : Type*} [Field K] [Algebra K ℝ]
    (hK : ∀ x ∈ traceField Γ, x ∈ Set.range (algebraMap K ℝ))
    {g : PSL(2, ℝ)} (hgΓ : g ∈ Γ) (hg : IsHyperbolic g) :
    Module.finrank K K⟮Real.exp (translationLength g / 2)⟯ ≤ 2 := by
  obtain ⟨p, hp_mon, hp_deg, hp_root⟩ :=
    exists_quadratic_root_exp_half_translationLength hK hgΓ hg
  have hint : IsIntegral K (Real.exp (translationLength g / 2)) := ⟨p, hp_mon, hp_root⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hp_root) hp_mon.ne_zero).trans hp_deg

end TranslationLength

end Matrix.ProjectiveSpecialLinearGroup

/-! ### 3. Length Spectrum and Dal'Bo's Non-Arithmeticity Theorem -/

namespace Fuchsian

open Matrix.ProjectiveSpecialLinearGroup
open Matrix.SpecialLinearGroup (dilation)

/-- The **length spectrum** `L(Γ)` of a subgroup `Γ ≤ PSL(2, ℝ)`: the set of hyperbolic
translation lengths of hyperbolic elements in `Γ`. -/
@[expose] def lengthSpectrum (Γ : Subgroup PSL(2, ℝ)) : Set ℝ :=
  { ℓ : ℝ | ∃ g ∈ Γ, IsHyperbolic g ∧ translationLength g = ℓ }

/-- Definitional unfolding of `Fuchsian.lengthSpectrum`. -/
lemma lengthSpectrum_def (Γ : Subgroup PSL(2, ℝ)) :
    lengthSpectrum Γ = { ℓ : ℝ | ∃ g ∈ Γ, IsHyperbolic g ∧ translationLength g = ℓ } := rfl

/-- Membership characterization of `Fuchsian.lengthSpectrum`. -/
@[simp, grind =]
lemma mem_lengthSpectrum_iff (Γ : Subgroup PSL(2, ℝ)) (ℓ : ℝ) :
    ℓ ∈ lengthSpectrum Γ ↔ ∃ g ∈ Γ, IsHyperbolic g ∧ translationLength g = ℓ := Iff.rfl

/-- The translation length of any hyperbolic element of `Γ` lies in `Fuchsian.lengthSpectrum Γ`. -/
lemma translationLength_mem_lengthSpectrum {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hgΓ : g ∈ Γ) (hg : IsHyperbolic g) :
    translationLength g ∈ lengthSpectrum Γ :=
  ⟨g, hgΓ, hg, rfl⟩

/-- Every element of `Fuchsian.lengthSpectrum Γ` is strictly positive. -/
theorem pos_of_mem_lengthSpectrum {Γ : Subgroup PSL(2, ℝ)} {ℓ : ℝ}
    (hℓ : ℓ ∈ lengthSpectrum Γ) : 0 < ℓ := by
  obtain ⟨g, -, hg, rfl⟩ := (mem_lengthSpectrum_iff Γ ℓ).mp hℓ
  exact (translationLength_pos_iff_isHyperbolic g).mpr hg

/-- Monotonicity of `Fuchsian.lengthSpectrum` under subgroup inclusion. -/
theorem lengthSpectrum_mono {Γ Δ : Subgroup PSL(2, ℝ)} (h : Γ ≤ Δ) :
    lengthSpectrum Γ ⊆ lengthSpectrum Δ := by
  rintro ℓ ⟨g, hgΓ, hg, rfl⟩
  exact ⟨g, h hgΓ, hg, rfl⟩

/-- Conjugating a subgroup `Γ ≤ PSL(2, ℝ)` preserves its length spectrum. -/
@[simp, grind =]
theorem lengthSpectrum_conjAct_smul (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    lengthSpectrum (ConjAct.toConjAct g • Γ) = lengthSpectrum Γ := by
  ext ℓ
  simp only [mem_lengthSpectrum_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul]
  constructor
  · rintro ⟨x, hx, hxhyp, rfl⟩
    refine ⟨g⁻¹ * x * g, ?_, ?_, ?_⟩
    · simpa [inv_inv, mul_assoc] using hx
    · simpa [mul_assoc] using (isHyperbolic_conj_iff g⁻¹ x).mpr hxhyp
    · simpa [mul_assoc] using translationLength_conj g⁻¹ x
  · rintro ⟨x, hx, hxhyp, rfl⟩
    refine ⟨g * x * g⁻¹, ?_, (isHyperbolic_conj_iff g x).mpr hxhyp, translationLength_conj g x⟩
    simpa [mul_assoc] using hx

/-- The trivial subgroup has empty length spectrum. -/
@[simp, grind =]
theorem lengthSpectrum_bot : lengthSpectrum (⊥ : Subgroup PSL(2, ℝ)) = ∅ := by
  ext ℓ
  simp only [mem_lengthSpectrum_iff, Subgroup.mem_bot, Set.mem_empty_iff_false, iff_false]
  rintro ⟨g, rfl, hg, -⟩
  exact not_isHyperbolic_one hg

/-- Every non-elementary subgroup of `PSL(2, ℝ)` has nonempty length spectrum. -/
theorem nonempty_lengthSpectrum_of_isNonElementary {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) : (lengthSpectrum Γ).Nonempty := by
  obtain ⟨g, hgΓ, hg⟩ := hΓ.exists_isHyperbolic
  exact ⟨translationLength g, translationLength_mem_lengthSpectrum hgΓ hg⟩

private lemma exists_lift_pos_topLeft_indep_of_dilation {Γ : Subgroup PSL(2, ℝ)}
    {h₀ : PSL(2, ℝ)} (hh₀Γ : h₀ ∈ Γ) (hh₀ : IsHyperbolic h₀)
    (h0_ne : h₀ • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ))
    (hinf_ne : h₀ • (∞ : OnePoint ℝ) ≠ ∞) :
    ∃ (h₁ : PSL(2, ℝ)) (H : SL(2, ℝ)),
      h₁ ∈ Γ ∧ (H : PSL(2, ℝ)) = h₁ ∧
      0 < H 0 0 ∧ H 0 1 ≠ 0 ∧ H 1 0 ≠ 0 ∧ H 0 0 * H 1 1 ≠ 1 := by
  obtain ⟨H₀, hH₀⟩ := QuotientGroup.mk_surjective h₀
  obtain ⟨h₁, H₁, hh₁Γ, hH₁, hH₁_00, h0_ne₁, hinf_ne₁⟩ :
      ∃ (h₁ : PSL(2, ℝ)) (H₁ : SL(2, ℝ)),
        h₁ ∈ Γ ∧ (H₁ : PSL(2, ℝ)) = h₁ ∧ H₁ 0 0 ≠ 0 ∧
        h₁ • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) ∧
        h₁ • (∞ : OnePoint ℝ) ≠ ∞ := by
    by_cases ha0 : H₀ 0 0 = 0
    · refine ⟨h₀ ^ 2, H₀ ^ 2, Γ.pow_mem hh₀Γ 2, ?_, ?_, ?_, ?_⟩
      · rw [QuotientGroup.mk_pow, hH₀]
      · have hdet : H₀ 0 0 * H₀ 1 1 - H₀ 0 1 * H₀ 1 0 = 1 := H₀.fin_two_mul_sub_mul_eq_one
        have hsq : (H₀ ^ 2) 0 0 = H₀ 0 0 * H₀ 0 0 + H₀ 0 1 * H₀ 1 0 := by
          rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        rw [ha0, zero_mul, zero_sub] at hdet
        rw [hsq, ha0, mul_zero, zero_add]
        linarith
      · have hfix := fixedBy_zpow_eq_of_isHyperbolic hh₀ (n := 2) (by decide)
        intro hfx
        have hmem : ((0 : ℝ) : OnePoint ℝ) ∈ fixedBy (OnePoint ℝ) (h₀ ^ (2 : ℤ)) := hfx
        rw [hfix, MulAction.mem_fixedBy] at hmem
        exact h0_ne hmem
      · have hfix := fixedBy_zpow_eq_of_isHyperbolic hh₀ (n := 2) (by decide)
        intro hfx
        have hmem : (∞ : OnePoint ℝ) ∈ fixedBy (OnePoint ℝ) (h₀ ^ (2 : ℤ)) := hfx
        rw [hfix, MulAction.mem_fixedBy] at hmem
        exact hinf_ne hmem
    · exact ⟨h₀, H₀, hh₀Γ, hH₀, ha0, h0_ne, hinf_ne⟩
  obtain ⟨H, hH, hH00_pos⟩ : ∃ H : SL(2, ℝ), (H : PSL(2, ℝ)) = h₁ ∧ 0 < H 0 0 := by
    rcases lt_or_gt_of_ne hH₁_00 with hneg | hpos
    · refine ⟨-H₁, ?_, ?_⟩
      · rw [Matrix.ProjectiveSpecialLinearGroup.mk_neg, hH₁]
      · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        linarith
    · exact ⟨H₁, hH₁, hpos⟩
  have h10 : H 1 0 ≠ 0 := by
    intro hzero
    apply hinf_ne₁
    rw [← hH]
    exact (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff H).mpr hzero
  have h01 : H 0 1 ≠ 0 := by
    intro hzero
    apply h0_ne₁
    rw [← hH]
    have hdet : H 0 0 * H 1 1 = 1 := by
      simpa [hzero] using H.fin_two_mul_sub_mul_eq_one
    have h11 : H 1 1 ≠ 0 := fun h ↦ by simp [h] at hdet
    exact (Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff).mpr
      ⟨h11, by simp [hzero]⟩
  have had : H 0 0 * H 1 1 ≠ 1 := by
    have hdet := H.fin_two_mul_sub_mul_eq_one
    intro heq
    have hbc : H 0 1 * H 1 0 = 0 := by linarith
    rcases mul_eq_zero.mp hbc with hb | hc
    · exact h01 hb
    · exact h10 hc
  exact ⟨h₁, H, hh₁Γ, hH, hH00_pos, h01, h10, had⟩

private lemma trace_dilation_pow_mul (s : ℝ) (n : ℕ) (H : SL(2, ℝ)) :
    ((dilation s ^ n * H : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      Real.exp (s / 2) ^ n * H 0 0 + (Real.exp (s / 2))⁻¹ ^ n * H 1 1 := by
  have hpow : dilation s ^ n = dilation ((n : ℝ) * s) := by
    rw [← zpow_natCast, Matrix.SpecialLinearGroup.dilation_zpow]
    simp
  rw [hpow, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_dilation,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, add_zero, zero_add]
  have h00 : Real.exp ((n : ℝ) * s / 2) = Real.exp (s / 2) ^ n := by
    rw [show (n : ℝ) * s / 2 = (n : ℝ) * (s / 2) by ring, Real.exp_natCast_mul]
  have h11 : Real.exp (-((n : ℝ) * s / 2)) = (Real.exp (s / 2))⁻¹ ^ n := by
    rw [Real.exp_neg, h00, inv_pow]
  rw [h00, h11]

private lemma dalbo_asymptotics {s a d : ℝ} (hs : 0 < s) (ha : 0 < a) (had : a * d ≠ 1)
    {ℓ : ℕ → ℝ}
    (hℓ_pos : ∀ᶠ n in atTop, 0 < ℓ n)
    (hℓ_tr : ∀ᶠ n in atTop,
      Real.exp (ℓ n / 2) + Real.exp (-(ℓ n / 2)) =
        Real.exp (s / 2) ^ n * a + (Real.exp (s / 2))⁻¹ ^ n * d) :
    ∃ N : ℕ, (∀ n ≥ N, ℓ (n + 1) - ((n + 1 : ℕ) : ℝ) * s ≠ ℓ n - (n : ℝ) * s) ∧
      Tendsto (fun n : ℕ ↦ ℓ n - (n : ℝ) * s) atTop (𝓝 (2 * Real.log a)) := by
  set lam : ℝ := Real.exp (s / 2)
  have hlam : 1 < lam := Real.one_lt_exp_iff.mpr (by linarith)
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_inv_nonneg : 0 ≤ lam⁻¹ := (inv_pos.mpr hlam_pos).le
  have hlam_inv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  let t : ℕ → ℝ := fun n ↦ lam ^ n * a + lam⁻¹ ^ n * d
  let u : ℕ → ℝ := fun n ↦ ℓ n - (n : ℝ) * s
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hℓ_pos
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hℓ_tr
  let N : ℕ := max N₁ N₂
  have hne_all : ∀ n ≥ N, u (n + 1) ≠ u n := by
    intro n hn heq
    set c : ℝ := Real.exp (u n / 2)
    have hc_pos : 0 < c := Real.exp_pos _
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hkey : ∀ k ∈ ({n, n + 1} : Set ℕ),
        (c - a) * lam ^ (2 * k) = d - c⁻¹ := by
      intro k hk
      have hk_ge : N ≤ k := by
        rcases hk with rfl | rfl <;> omega
      have htr_k := hN₂ k (le_trans (le_max_right N₁ N₂) hk_ge)
      have huk : u k = u n := by
        rcases hk with rfl | rfl
        · rfl
        · exact heq
      have hexp_k : Real.exp (ℓ k / 2) = c * lam ^ k := by
        have h1 : ℓ k / 2 = u k / 2 + (k : ℝ) * (s / 2) := by
          dsimp only [u]; ring
        rw [h1, Real.exp_add, huk, show (k : ℝ) * (s / 2) = (k : ℝ) * (s / 2) by rfl,
          Real.exp_natCast_mul]
      have hexp_neg_k : Real.exp (-(ℓ k / 2)) = c⁻¹ * lam⁻¹ ^ k := by
        rw [Real.exp_neg, hexp_k, mul_inv, inv_pow]
      rw [hexp_k, hexp_neg_k] at htr_k
      have hlamk_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam_pos.ne'
      have hmul_k : (c * lam ^ k + c⁻¹ * lam⁻¹ ^ k) * lam ^ k =
          (a * lam ^ k + d * lam⁻¹ ^ k) * lam ^ k := by
        linear_combination htr_k * lam ^ k
      have hpow2 : (lam ^ k) ^ 2 = lam ^ (2 * k) := by
        rw [← pow_mul, mul_comm k 2]
      have hinvk : lam⁻¹ ^ k * lam ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow]
      calc (c - a) * lam ^ (2 * k)
          = (c - a) * (lam ^ k) ^ 2 := by rw [hpow2]
        _ = (c * lam ^ k + c⁻¹ * lam⁻¹ ^ k) * lam ^ k -
              (a * lam ^ k + d * lam⁻¹ ^ k) * lam ^ k + (d - c⁻¹) * (lam⁻¹ ^ k * lam ^ k) := by
            ring
        _ = d - c⁻¹ := by rw [hmul_k, sub_self, zero_add, hinvk, mul_one]
    have h0 := hkey n (Set.mem_insert n _)
    have h1 := hkey (n + 1) (Set.mem_insert_of_mem n (Set.mem_singleton (n + 1)))
    have hdiff : (c - a) * (lam ^ (2 * (n + 1)) - lam ^ (2 * n)) = 0 := by linarith
    have hlt_pow : lam ^ (2 * n) < lam ^ (2 * (n + 1)) :=
      pow_lt_pow_right₀ hlam (by omega)
    have hca : c = a :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hlt_pow.ne'))
    rw [hca, sub_self, zero_mul] at h0
    have ha_inv : a * d = 1 := by
      have hd_eq : d = a⁻¹ := sub_eq_zero.mp h0.symm
      rw [hd_eq, mul_inv_cancel₀ ha.ne']
    exact had ha_inv
  have hlim_exp : Tendsto (fun n : ℕ ↦ Real.exp (u n / 2)) atTop (𝓝 a) := by
    have hlam2_nonneg : 0 ≤ lam⁻¹ ^ 2 := sq_nonneg lam⁻¹
    have hlam2_lt : lam⁻¹ ^ 2 < 1 := pow_lt_one₀ hlam_inv_nonneg hlam_inv_lt (by decide)
    have hlim_q : Tendsto (fun n : ℕ ↦ (lam⁻¹ ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hlam2_nonneg hlam2_lt
    have hlim_r : Tendsto (fun n : ℕ ↦ a + (lam⁻¹ ^ 2) ^ n * d) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add (hlim_q.mul_const d)
    have hlim_sq : Tendsto
        (fun n : ℕ ↦ (a + (lam⁻¹ ^ 2) ^ n * d) ^ 2 - 4 * (lam⁻¹ ^ 2) ^ n) atTop (𝓝 (a ^ 2)) := by
      simpa using (hlim_r.pow 2).sub (tendsto_const_nhds.mul hlim_q)
    have hlim_sqrt : Tendsto
        (fun n : ℕ ↦ Real.sqrt ((a + (lam⁻¹ ^ 2) ^ n * d) ^ 2 - 4 * (lam⁻¹ ^ 2) ^ n))
        atTop (𝓝 a) := by
      simpa [Real.sqrt_sq ha.le] using hlim_sq.sqrt
    have hlim_avg : Tendsto
        (fun n : ℕ ↦ ((a + (lam⁻¹ ^ 2) ^ n * d) +
          Real.sqrt ((a + (lam⁻¹ ^ 2) ^ n * d) ^ 2 - 4 * (lam⁻¹ ^ 2) ^ n)) / 2)
        atTop (𝓝 a) := by
      simpa [add_halves] using (hlim_r.add hlim_sqrt).div_const 2
    refine hlim_avg.congr' ?_
    filter_upwards [hℓ_pos, hℓ_tr] with n hn_pos hn_tr
    have hlamn_pos : 0 < lam ^ n := pow_pos hlam_pos n
    have hlamn_ne : lam ^ n ≠ 0 := hlamn_pos.ne'
    have hE_gt : 1 < Real.exp (ℓ n / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have hE_sub_pos : 0 < Real.exp (ℓ n / 2) - Real.exp (-(ℓ n / 2)) := by
      have hinv_lt : Real.exp (-(ℓ n / 2)) < 1 := by
        rw [Real.exp_neg]
        exact inv_lt_one_of_one_lt₀ hE_gt
      linarith
    have hE_sub_sq : (Real.exp (ℓ n / 2) - Real.exp (-(ℓ n / 2))) ^ 2 = t n ^ 2 - 4 := by
      have h1 : Real.exp (ℓ n / 2) + Real.exp (-(ℓ n / 2)) = t n := hn_tr
      have hprod : Real.exp (ℓ n / 2) * Real.exp (-(ℓ n / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (Real.exp (ℓ n / 2) + Real.exp (-(ℓ n / 2)) + t n) * h1 - 4 * hprod
    have hE_sub : Real.exp (ℓ n / 2) - Real.exp (-(ℓ n / 2)) = Real.sqrt (t n ^ 2 - 4) := by
      rw [← hE_sub_sq, Real.sqrt_sq hE_sub_pos.le]
    have hE_eq : Real.exp (ℓ n / 2) = (t n + Real.sqrt (t n ^ 2 - 4)) / 2 := by
      linarith [hn_tr, hE_sub]
    have hexp_u : Real.exp (u n / 2) = Real.exp (ℓ n / 2) / lam ^ n := by
      have h1 : u n / 2 = ℓ n / 2 - (n : ℝ) * (s / 2) := by dsimp only [u]; ring
      rw [h1, Real.exp_sub, Real.exp_natCast_mul]
    have ht_div : t n / lam ^ n = a + (lam⁻¹ ^ 2) ^ n * d := by
      dsimp only [t]
      have h2 : (lam⁻¹ ^ 2) ^ n = lam⁻¹ ^ n / lam ^ n := by
        rw [← pow_mul, mul_comm 2 n, pow_mul, sq, inv_pow, div_eq_mul_inv]
      rw [add_div, mul_div_cancel_left₀ a hlamn_ne, h2]
      ring
    have hsqrt_div : Real.sqrt (t n ^ 2 - 4) / lam ^ n =
        Real.sqrt ((a + (lam⁻¹ ^ 2) ^ n * d) ^ 2 - 4 * (lam⁻¹ ^ 2) ^ n) := by
      have htn_nonneg : 0 ≤ t n ^ 2 - 4 := by
        linarith [sq_nonneg (Real.exp (ℓ n / 2) - Real.exp (-(ℓ n / 2))), hE_sub_sq]
      rw [← Real.sqrt_sq hlamn_pos.le, ← Real.sqrt_div htn_nonneg]
      congr 1
      have h2 : (lam⁻¹ ^ 2) ^ n = ((lam ^ n) ^ 2)⁻¹ := by
        rw [← pow_mul, ← pow_mul, mul_comm 2 n, inv_pow]
      rw [← ht_div, h2]
      field_simp [hlamn_ne]
    exact Eq.symm <| calc Real.exp (u n / 2)
        = (t n + Real.sqrt (t n ^ 2 - 4)) / 2 / lam ^ n := by rw [hexp_u, hE_eq]
      _ = (t n / lam ^ n + Real.sqrt (t n ^ 2 - 4) / lam ^ n) / 2 := by ring
      _ = ((a + (lam⁻¹ ^ 2) ^ n * d) +
            Real.sqrt ((a + (lam⁻¹ ^ 2) ^ n * d) ^ 2 - 4 * (lam⁻¹ ^ 2) ^ n)) / 2 := by
          rw [ht_div, hsqrt_div]
  refine ⟨N, hne_all, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ 2 * Real.log (Real.exp (u n / 2))) atTop (𝓝 (2 * Real.log a)) :=
    (tendsto_const_nhds.mul (Real.continuousAt_log ha.ne').tendsto).comp hlim_exp
  refine hlog.congr fun n ↦ ?_
  rw [Real.log_exp]
  ring

/-- **Dal'Bo's Non-Arithmeticity Theorem**: for every non-elementary subgroup `Γ ≤ PSL(2, ℝ)`,
the length spectrum `Fuchsian.lengthSpectrum Γ` generates a dense additive subgroup of `ℝ`. -/
theorem dense_addSubgroup_closure_lengthSpectrum {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) :
    Dense (AddSubgroup.closure (lengthSpectrum Γ) : Set ℝ) := by
  obtain ⟨g₀, hg₀Γ, h₀, hh₀Γ, hind⟩ :=
    (isNonElementary_iff_exists_areIndependentHyperbolic Γ).mp hΓ
  obtain ⟨hg₀_hyp, hh₀_hyp, hdisj⟩ := (areIndependentHyperbolic_def g₀ h₀).mp hind
  obtain ⟨σ, s, hs, rfl⟩ := isHyperbolic_iff_exists_conj_dilation.mp hg₀_hyp
  let Γ' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct σ⁻¹ • Γ
  have hlen_eq : lengthSpectrum Γ' = lengthSpectrum Γ := lengthSpectrum_conjAct_smul σ⁻¹ Γ
  rw [← hlen_eq]
  let g : PSL(2, ℝ) := ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))
  have hgΓ' : g ∈ Γ' := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
      ConjAct.toConjAct_smul]
    exact hg₀Γ
  let h₀' : PSL(2, ℝ) := σ⁻¹ * h₀ * σ
  have hh₀'Γ' : h₀' ∈ Γ' := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
      ConjAct.toConjAct_smul]
    simpa [h₀', mul_assoc] using hh₀Γ
  have hh₀'_hyp : IsHyperbolic h₀' := by
    simpa [h₀', mul_assoc] using (isHyperbolic_conj_iff σ⁻¹ h₀).mpr hh₀_hyp
  have hdisj' : Disjoint (fixedBy (OnePoint ℝ) g) (fixedBy (OnePoint ℝ) h₀') := by
    have hfix_g : fixedBy (OnePoint ℝ) g = σ⁻¹ • fixedBy (OnePoint ℝ) (σ * g * σ⁻¹) := by
      have hg_eq : g = σ⁻¹ * (σ * g * σ⁻¹) * (σ⁻¹)⁻¹ := by group
      nth_rw 1 [hg_eq]
      exact fixedBy_conj_eq_smul σ⁻¹ (σ * g * σ⁻¹)
    have hfix_h : fixedBy (OnePoint ℝ) h₀' = σ⁻¹ • fixedBy (OnePoint ℝ) h₀ := by
      have hh_eq : h₀' = σ⁻¹ * h₀ * (σ⁻¹)⁻¹ := by simp [h₀']
      rw [hh_eq, fixedBy_conj_eq_smul]
    rw [hfix_g, hfix_h]
    exact Set.disjoint_image_of_injective (MulAction.injective σ⁻¹) hdisj
  have h0_ne : h₀' • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) := by
    have h0g : ((0 : ℝ) : OnePoint ℝ) ∈ fixedBy (OnePoint ℝ) g :=
      TauCeti.UpperHalfPlane.dilation_smul_zero s
    exact Set.disjoint_left.mp hdisj' h0g
  have hinf_ne : h₀' • (∞ : OnePoint ℝ) ≠ ∞ := by
    have hinfg : (∞ : OnePoint ℝ) ∈ fixedBy (OnePoint ℝ) g :=
      TauCeti.UpperHalfPlane.dilation_smul_infty s
    exact Set.disjoint_left.mp hdisj' hinfg
  obtain ⟨h₁, H, hh₁Γ', hH, ha_pos, _, _, had⟩ :=
    exists_lift_pos_topLeft_indep_of_dilation hh₀'Γ' hh₀'_hyp h0_ne hinf_ne
  set lam : ℝ := Real.exp (s / 2)
  have hlam : 1 < lam := Real.one_lt_exp_iff.mpr (by linarith)
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_inv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  let t : ℕ → ℝ := fun n ↦ lam ^ n * H 0 0 + lam⁻¹ ^ n * H 1 1
  have htr_gt : ∀ᶠ n in atTop, 2 < t n := by
    have htend : Tendsto (fun n : ℕ ↦ lam ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hlam
    filter_upwards [(tendsto_atTop.mp htend) ((3 + |H 1 1|) / H 0 0)] with n hn
    have h1 : 3 + |H 1 1| ≤ lam ^ n * H 0 0 := (div_le_iff₀ ha_pos).mp hn
    have hinv_le : lam⁻¹ ^ n ≤ 1 := pow_le_one₀ (inv_pos.mpr hlam_pos).le hlam_inv_lt.le
    have h2 : -|H 1 1| ≤ lam⁻¹ ^ n * H 1 1 := by
      have hbd : |lam⁻¹ ^ n * H 1 1| ≤ |H 1 1| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_pos.mpr hlam_pos).le n)]
        exact mul_le_of_le_one_left (abs_nonneg _) hinv_le
      linarith [(abs_le.mp hbd).1]
    dsimp only [t]
    linarith
  have hhyp_ev : ∀ᶠ n in atTop, IsHyperbolic (g ^ n * h₁) := by
    filter_upwards [htr_gt] with n hn
    have hmk : ((dilation s ^ n * H : SL(2, ℝ)) : PSL(2, ℝ)) = g ^ n * h₁ := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, hH]
    rw [← hmk, isHyperbolic_mk_iff_two_lt_abs_trace, trace_dilation_pow_mul]
    exact hn.trans_le (le_abs_self _)
  let ℓ : ℕ → ℝ := fun n ↦ translationLength (g ^ n * h₁)
  have hℓ_pos : ∀ᶠ n in atTop, 0 < ℓ n := by
    filter_upwards [hhyp_ev] with n hn
    exact (translationLength_pos_iff_isHyperbolic _).mpr hn
  have hℓ_tr : ∀ᶠ n in atTop,
      Real.exp (ℓ n / 2) + Real.exp (-(ℓ n / 2)) =
        lam ^ n * H 0 0 + lam⁻¹ ^ n * H 1 1 := by
    filter_upwards [hhyp_ev, htr_gt] with n hn_hyp hn_gt
    have hmk : ((dilation s ^ n * H : SL(2, ℝ)) : PSL(2, ℝ)) = g ^ n * h₁ := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, hH]
    have heq := abs_trace_eq_exp_add_exp_neg_half_translationLength hn_hyp hmk
    rw [trace_dilation_pow_mul] at heq
    rw [abs_of_pos (zero_lt_two.trans hn_gt)] at heq
    exact heq.symm
  obtain ⟨N, hne_all, hu_tend⟩ := dalbo_asymptotics hs ha_pos had hℓ_pos hℓ_tr
  let u : ℕ → ℝ := fun n ↦ ℓ n - (n : ℝ) * s
  have hu_mem : ∀ᶠ n in atTop, u n ∈ AddSubgroup.closure (lengthSpectrum Γ') := by
    filter_upwards [hhyp_ev] with n hn_hyp
    have hℓ_mem : ℓ n ∈ AddSubgroup.closure (lengthSpectrum Γ') :=
      AddSubgroup.subset_closure (translationLength_mem_lengthSpectrum
        (Γ'.mul_mem (Γ'.pow_mem hgΓ' n) hh₁Γ') hn_hyp)
    have hs_mem : s ∈ AddSubgroup.closure (lengthSpectrum Γ') := by
      have hsg : translationLength g = s := by
        simp [g, abs_of_pos hs]
      have hghyp : IsHyperbolic g := (translationLength_pos_iff_isHyperbolic g).mp (hsg ▸ hs)
      rw [← hsg]
      exact AddSubgroup.subset_closure (translationLength_mem_lengthSpectrum hgΓ' hghyp)
    have hns_mem : (n : ℝ) * s ∈ AddSubgroup.closure (lengthSpectrum Γ') := by
      simpa [nsmul_eq_mul] using (AddSubgroup.closure (lengthSpectrum Γ')).nsmul_mem hs_mem n
    exact (AddSubgroup.closure (lengthSpectrum Γ')).sub_mem hℓ_mem hns_mem
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hu_mem.and (eventually_atTop.mpr ⟨N, fun _ hn ↦ hn⟩))
  have hdiff_tend : Tendsto (fun n : ℕ ↦ |u (n + 1) - u n|) atTop (𝓝 0) := by
    simpa [u, sub_self, abs_zero] using
      (hu_tend.comp (tendsto_add_atTop_nat 1)).sub hu_tend |>.abs
  refine (AddSubgroup.closure (lengthSpectrum Γ')).dense_of_not_isolated_zero fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hdiff_tend) ε hε)
  let n : ℕ := max M K
  have hn_mem : u n ∈ AddSubgroup.closure (lengthSpectrum Γ') := (hM n (le_max_left M K)).1
  have hn1_mem : u (n + 1) ∈ AddSubgroup.closure (lengthSpectrum Γ') :=
    (hM (n + 1) (le_trans (le_max_left M K) (Nat.le_succ n))).1
  have hn_N : N ≤ n := (hM n (le_max_left M K)).2
  have hne : u (n + 1) ≠ u n := hne_all n hn_N
  have hdiff_pos : 0 < |u (n + 1) - u n| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdiff_lt : |u (n + 1) - u n| < ε := by
    simpa [Real.dist_eq, sub_zero, abs_abs] using hK n (le_max_right M K)
  have hdiff_mem : |u (n + 1) - u n| ∈ AddSubgroup.closure (lengthSpectrum Γ') := by
    have hsub : u (n + 1) - u n ∈ AddSubgroup.closure (lengthSpectrum Γ') :=
      (AddSubgroup.closure (lengthSpectrum Γ')).sub_mem hn1_mem hn_mem
    rcases abs_choice (u (n + 1) - u n) with hpos | hneg
    · rw [hpos]; exact hsub
    · rw [hneg]; exact (AddSubgroup.closure (lengthSpectrum Γ')).neg_mem hsub
  exact ⟨|u (n + 1) - u n|, hdiff_mem, hdiff_pos, hdiff_lt⟩

/-- **Non-discreteness of the length spectrum**: for a non-elementary subgroup `Γ ≤ PSL(2, ℝ)`,
`lengthSpectrum Γ` cannot be contained in any cyclic additive subgroup
`AddSubgroup.zmultiples c`. -/
theorem not_exists_lengthSpectrum_subset_zmultiples {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) :
    ¬ ∃ c : ℝ, lengthSpectrum Γ ⊆ AddSubgroup.zmultiples c := by
  rintro ⟨c, hc⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain ⟨ℓ, hℓ⟩ := nonempty_lengthSpectrum_of_isNonElementary hΓ
    have h0 : ℓ = 0 := by simpa using hc hℓ
    exact (pos_of_mem_lengthSpectrum hℓ).ne' h0
  · have hcl : (AddSubgroup.closure (lengthSpectrum Γ) : Set ℝ) ⊆ AddSubgroup.zmultiples c :=
      (AddSubgroup.closure_le (AddSubgroup.zmultiples c)).mpr hc
    have hdense := dense_addSubgroup_closure_lengthSpectrum hΓ
    have hpos : 0 < |c| := abs_pos.mpr hc0
    obtain ⟨x, hx_mem, hx_Ioo⟩ :=
      hdense.exists_mem_open (isOpen_Ioo (a := (0 : ℝ)) (b := |c|))
        ⟨|c| / 2, by positivity, by linarith⟩
    obtain ⟨k, hk⟩ := (AddSubgroup.mem_zmultiples_iff).mp (hcl hx_mem)
    rw [zsmul_eq_mul] at hk
    have hlt_abs : |(k : ℝ)| * |c| < 1 * |c| := by
      have h1 : |x| < |c| := abs_lt.mpr ⟨by linarith [hx_Ioo.1], hx_Ioo.2⟩
      rw [← hk, abs_mul] at h1
      simpa using h1
    have hlt_k : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt_abs (abs_nonneg c)
    have hlt_int : (-1 : ℤ) < k ∧ k < 1 := by
      exact_mod_cast (abs_lt.mp hlt_k)
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul] at hk
    linarith [hx_Ioo.1, hk]

end Fuchsian

/-! ### 4. Positive, Negative, and Sharpness Witnesses -/

namespace Fuchsian

open Matrix.ProjectiveSpecialLinearGroup
open Matrix.SpecialLinearGroup (dilation)

/-- The projective trace field of `Fuchsian.sanovSubgroup` is `⊥` (every lift has integral
trace). -/
theorem sanovSubgroup_traceField_eq_bot : traceField sanovSubgroup = ⊥ := by
  let H : Subgroup PSL(2, ℝ) :=
    (Subgroup.closure ({sanovMatA, sanovMatB} : Set SL(2, ℤ))).map sl2zToPSL2R
  have hle : sanovSubgroup ≤ H := by
    rw [sanovSubgroup_eq_closure, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨sanovMatA, Subgroup.subset_closure (by simp), by rw [sanovA_def]⟩
    · exact ⟨sanovMatB, Subgroup.subset_closure (by simp), by rw [sanovB_def]⟩
  refine le_antisymm ((traceField_mono hle).trans (Subfield.closure_le.mpr ?_)) bot_le
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨M, -, hM⟩ := hA
  have hM_mk : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M : SL(2, ℝ)) : PSL(2, ℝ)) =
      (A : PSL(2, ℝ)) := by
    simpa [sl2zToPSL2R_apply] using hM
  have htr_int : ∃ z : ℤ, Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = (z : ℝ) := by
    rcases mk_eq_mk_iff.mp hM_mk with heq | heq
    · refine ⟨Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℤ), ?_⟩
      have htr := congrArg (fun X : SL(2, ℝ) ↦ Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℝ)) heq
      rw [htr]
      simp [Matrix.trace_fin_two]
    · refine ⟨-Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℤ), ?_⟩
      have htr := congrArg (fun X : SL(2, ℝ) ↦ Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℝ)) heq
      rw [htr]
      simp [Matrix.trace_fin_two]
  obtain ⟨z, hz⟩ := htr_int
  rw [hz]
  exact intCast_mem (⊥ : Subfield ℝ) z

/-- Positive witness: `Fuchsian.sanovSubgroup` is finitely generated with finitely generated
trace field `⊥`. -/
theorem field_fg_traceField_sanovSubgroup : Field.FG (traceField sanovSubgroup) := by
  have hfg : Group.FG sanovSubgroup :=
    (Subgroup.fg_iff sanovSubgroup).mpr ⟨_, sanovSubgroup_eq_closure.symm, by simp⟩
  exact field_fg_traceField_of_fg sanovSubgroup

/-- Positive witness: `sanovA * sanovB ∈ sanovSubgroup` is hyperbolic with translation length
`2 * Real.log (3 + 2 * Real.sqrt 2) ∈ lengthSpectrum sanovSubgroup`. -/
theorem two_mul_log_mem_lengthSpectrum_sanovSubgroup :
    2 * Real.log (3 + 2 * Real.sqrt 2) ∈ lengthSpectrum sanovSubgroup := by
  let M : SL(2, ℤ) := sanovMatA * sanovMatB
  let A : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M
  have hA_mk : (A : PSL(2, ℝ)) = sanovA * sanovB := by
    rw [sanovA_def, sanovB_def, ← MonoidHom.map_mul]
    simp [A, M, sl2zToPSL2R_apply]
  have hA_tr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 6 := by
    have hM_coe : (M : Matrix (Fin 2) (Fin 2) ℤ) = !![5, 2; 2, 1] := by
      dsimp only [M]
      rw [Matrix.SpecialLinearGroup.coe_mul, sanovMatA_coe, sanovMatB_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hA_coe : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![5, 2; 2, 1] := by
      dsimp only [A]
      ext i j
      simp only [Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.map_apply, Int.coe_castRingHom]
      fin_cases i <;> fin_cases j <;> simp [hM_coe]
    rw [hA_coe, Matrix.trace_fin_two]
    norm_num
  have hhyp : IsHyperbolic (sanovA * sanovB) := by
    rw [← hA_mk, isHyperbolic_mk_iff_two_lt_abs_trace, hA_tr]
    norm_num
  let lam : ℝ := 3 + 2 * Real.sqrt 2
  have hlam_ge : 1 ≤ |lam| := by
    have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hroot : Polynomial.IsRoot (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly lam := by
    rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, A.det_coe, hA_tr]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [lam]
    linear_combination 4 * hsq
  have hlen : translationLength (sanovA * sanovB) = 2 * Real.log (3 + 2 * Real.sqrt 2) := by
    have h1 := translationLength_eq_two_mul_log_abs_of_isRoot_charpoly hhyp hA_mk hroot hlam_ge
    rwa [abs_of_nonneg (by positivity)] at h1
  rw [← hlen]
  exact translationLength_mem_lengthSpectrum
    (sanovSubgroup.mul_mem sanovA_mem_sanovSubgroup sanovB_mem_sanovSubgroup) hhyp

/-- Positive witness: `Fuchsian.sanovSubgroup` satisfies Dal'Bo's non-arithmeticity theorem. -/
theorem sanovSubgroup_dense_addSubgroup_closure_lengthSpectrum :
    Dense (AddSubgroup.closure (lengthSpectrum sanovSubgroup) : Set ℝ) :=
  dense_addSubgroup_closure_lengthSpectrum sanovSubgroup_isNonElementary

/-- The cyclic hyperbolic subgroup generated by `dilation 1` has length spectrum
`{ (n : ℝ) | ∃ n : ℕ, 0 < n }`. -/
theorem lengthSpectrum_zpowers_dilation_one :
    lengthSpectrum (Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ))) =
      { ℓ : ℝ | ∃ n : ℕ, 0 < n ∧ (n : ℝ) = ℓ } := by
  let d : PSL(2, ℝ) := (dilation 1 : SL(2, ℝ))
  have hd_hyp : IsHyperbolic d :=
    (translationLength_pos_iff_isHyperbolic d).mp (by simp [d])
  have hd_len : translationLength d = 1 := by
    simp [d]
  ext ℓ
  simp only [mem_lengthSpectrum_iff, Subgroup.mem_zpowers_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, ⟨k, rfl⟩, hgk, rfl⟩
    have hk_ne : k ≠ 0 := by
      rintro rfl
      simp at hgk
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk_ne, ?_⟩
    rw [translationLength_zpow, hd_len, mul_one, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨d ^ (n : ℤ), ⟨n, rfl⟩, (isHyperbolic_zpow_iff (Int.natCast_ne_zero.mpr hn.ne')).mpr
      hd_hyp, ?_⟩
    rw [translationLength_zpow, hd_len, mul_one, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg n)]

/-- **Sharpness of `Fuchsian.IsNonElementary` in Dal'Bo's theorem**: the elementary hyperbolic
cyclic group `Subgroup.zpowers (dilation 1)` has additive length group `ℤ • 1`, which is not dense
in `ℝ`. -/
theorem not_dense_addSubgroup_closure_lengthSpectrum_zpowers_dilation_one :
    ¬ Dense (AddSubgroup.closure
      (lengthSpectrum (Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ)))) : Set ℝ) := by
  rw [lengthSpectrum_zpowers_dilation_one]
  have hsub : AddSubgroup.closure { ℓ : ℝ | ∃ n : ℕ, 0 < n ∧ (n : ℝ) = ℓ } ≤
      AddSubgroup.zmultiples (1 : ℝ) := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨n, -, rfl⟩
    exact (AddSubgroup.mem_zmultiples_iff).mpr ⟨(n : ℤ), by simp⟩
  intro hdense
  obtain ⟨x, hx_mem, hx_Ioo⟩ :=
    hdense.exists_mem_open (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
      ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  obtain ⟨k, hk⟩ := (AddSubgroup.mem_zmultiples_iff).mp (hsub hx_mem)
  rw [zsmul_eq_mul, mul_one] at hk
  have hlt : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := ⟨hk ▸ hx_Ioo.1, hk ▸ hx_Ioo.2⟩
  have hlt_int : (0 : ℤ) < k ∧ k < 1 := by exact_mod_cast hlt
  omega

/-- The projective trace field of the full group `PSL(2, ℝ)` is `⊤ : Subfield ℝ`. -/
theorem traceField_top_psl_two_real : traceField (⊤ : Subgroup PSL(2, ℝ)) = ⊤ := by
  refine eq_top_iff.mpr fun r _ ↦ ?_
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![r, 1; -1, 0]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    ring
  let A : SL(2, ℝ) := ⟨M, hdet⟩
  have htr : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = r := by
    rw [Matrix.trace_fin_two]
    simp [A, M]
  exact htr ▸ trace_mem_traceField (Γ := (⊤ : Subgroup PSL(2, ℝ))) trivial

/-- Negative witness: `traceField (⊤ : Subgroup PSL(2, ℝ))` is not finitely generated. -/
theorem not_field_fg_traceField_top_psl_two_real :
    ¬ Field.FG (traceField (⊤ : Subgroup PSL(2, ℝ))) := by
  rw [traceField_top_psl_two_real]
  exact Field.not_fg_top_subfield_real

/-- **Sharpness of `[Group.FG Γ]`**: `(⊤ : Subgroup PSL(2, ℝ))` is not finitely generated, since
its projective trace field is `⊤ : Subfield ℝ`. -/
theorem not_group_fg_top_psl_two_real : ¬ Group.FG (⊤ : Subgroup PSL(2, ℝ)) := by
  intro h
  exact not_field_fg_traceField_top_psl_two_real (field_fg_traceField_of_fg _)

end Fuchsian

end
