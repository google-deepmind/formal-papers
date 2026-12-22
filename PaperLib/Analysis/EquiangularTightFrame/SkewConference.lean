module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.EquiangularTightFrame.Switching
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.Combinatorics.BlockDesign.DifferenceSet
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Skew-Conference Matrices, Paley ETFs, and Möbius / `PSL(2, F)` Rigidity

Skew-conference matrices over general rings, the Paley skew-conference construction on `Option F`
for finite fields `F` with `Fintype.card F % 4 = 3`, purely imaginary skew-conference Gram
matrices, Möbius / `SL(2, F)` / `PSL(2, F)` actions and invariance, odd point-stabilizer parity,
the elementary-abelian-2 translation obstruction in dimension `d ≥ 3`, and `PSL(2, F)` rigidity for
purely imaginary skew-conference equiangular tight frames.

## Main declarations

- Skew-conference matrices and Paley construction (`Matrix`): `Matrix.IsSkewConferenceMatrix`,
  `Matrix.isSkewConferenceMatrix_def`, `Matrix.isSkewConferenceMatrix_iff`,
  `Matrix.purelyImagGramMatrix`, `Matrix.purelyImagGramMatrix_def`,
  `Matrix.purelyImagGramMatrix_apply`, `Matrix.paleySkewConferenceMatrix`,
  `Matrix.paleySkewConferenceMatrix_def`, `Matrix.paleySkewConferenceMatrix_none_none`,
  `Matrix.paleySkewConferenceMatrix_none_some`, `Matrix.paleySkewConferenceMatrix_some_none`,
  `Matrix.paleySkewConferenceMatrix_some_some`,
  `Matrix.isSkewConferenceMatrix_paleySkewConferenceMatrix`,
  `Matrix.IsSkewConferenceMatrix.exists_etf_purely_imaginary`.
- Möbius action and `SL(2, F)` / `PSL(2, F)` invariance (`Matrix`): `Matrix.paleyMobiusFun`,
  `Matrix.paleyMobiusFun_def`, `Matrix.paleyMobiusFun_none`, `Matrix.paleyMobiusFun_some`,
  `Matrix.paleyMobiusPerm`, `Matrix.paleyMobiusPerm_def`, `Matrix.paleyMobiusPerm_apply`,
  `Matrix.paleyMobiusGauge`, `Matrix.paleyMobiusGauge_def`, `Matrix.paleyMobiusGauge_none`,
  `Matrix.paleyMobiusGauge_some`, `Matrix.paleyMobiusGauge_sq_one`,
  `Matrix.paleySkewConferenceMatrix_mobius`, `Matrix.slTwoMobiusHom`, `Matrix.slTwoMobiusHom_def`,
  `Matrix.slTwoMobiusHom_apply`, `Matrix.ker_slTwoMobiusHom`, `Matrix.pslTwoMobiusHom`,
  `Matrix.pslTwoMobiusHom_def`, `Matrix.pslTwoMobiusHom_mk`, `Matrix.pslTwoMobiusHom_injective`.
- Odd stabilizer and elementary-abelian-2 obstruction (`Matrix`):
  `Matrix.IsETF.odd_natCard_stabilizer_of_purelyImagGramMatrix`,
  `Matrix.IsETF.not_two_mul_card_dvd_of_purelyImagGramMatrix`,
  `Matrix.not_forall_addLeft_tripleSign_invariant_zmod_two`,
  `Matrix.IsETF.not_isTranslationInvariant_zmod_two_of_purelyImagGramMatrix`.
- `PSL(2, F)` skew-conference rigidity (`Matrix`):
  `Matrix.IsETF.exists_paleySkewConference_of_pslTwo_le_lineSymmetryGroup`.
- Concrete `[Nontrivial]` witnesses (`Matrix`): `Matrix.isSkewConferenceMatrix_paley_zmod_three`,
  `Matrix.not_isSkewConferenceMatrix_one_fin_four`.

## References

* Emily J. King, *$k$-Homogeneous Equiangular Tight Frames*, arXiv:2505.00160 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Matrix

section SkewConference

variable {𝕜 n : Type*}

private lemma unitary_conjT_mul {I : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I 𝕜) : U.valᴴ * U.val = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.property)

private lemma exists_tight_factor_of_scaled_proj {J : Type*} [RCLike 𝕜] [Fintype J]
    {H : Matrix J J 𝕜} {A : ℝ} {r : ℕ} (hA : 0 < A) (hH : H.IsHermitian)
    (hidem : H * H = (A : 𝕜) • H) (htr : H.trace = (((r : ℝ) * A : ℝ) : 𝕜)) :
    ∃ Ψ : Matrix (Fin r) J 𝕜,
      Ψᴴ * Ψ = H ∧ Ψ * Ψᴴ = (A : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
  classical
  have heig_dich : ∀ j : J, hH.eigenvalues j = 0 ∨ hH.eigenvalues j = A := fun j ↦ by
    let v := hH.eigenvectorBasis j
    have hv1 : H *ᵥ ⇑v = (hH.eigenvalues j) • ⇑v := hH.mulVec_eigenvectorBasis j
    have hdiff : ((hH.eigenvalues j) ^ 2 - A * hH.eigenvalues j) • (⇑v : J → 𝕜) = 0 := by
      rw [sub_smul, show ((hH.eigenvalues j) ^ 2 : ℝ) • (⇑v : J → 𝕜) = (H * H) *ᵥ ⇑v by
        rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul, sq],
        hidem, Matrix.smul_mulVec, hv1, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
        sub_self]
    have hvne : (⇑v : J → 𝕜) ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
      rwa [show v = 0 from PiLp.ext fun k ↦ congrFun h0 k, norm_zero] at h1
    have hscalar := (smul_eq_zero.mp hdiff).resolve_right hvne
    exact (mul_eq_zero.mp (show hH.eigenvalues j * (hH.eigenvalues j - A) = 0 by linarith)).imp
      id sub_eq_zero.mp
  let S : Finset J := Finset.univ.filter fun j ↦ hH.eigenvalues j = A
  have hsum_eigs : ∑ j : J, hH.eigenvalues j = (S.card : ℝ) * A := by
    have hite : ∀ j : J, hH.eigenvalues j = if j ∈ S then A else 0 := fun j ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases heig_dich j with h | h <;> simp [h]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hScard : S.card = r := by
    have htr_eigs : H.trace = ((∑ j : J, hH.eigenvalues j : ℝ) : 𝕜) := by
      rw [hH.trace_eq_sum_eigenvalues, RCLike.ofReal_sum]
    exact_mod_cast mul_right_cancel₀ hA.ne'
      (hsum_eigs ▸ (RCLike.ofReal_inj (K := 𝕜)).mp (htr_eigs.symm.trans htr))
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let U : Matrix.unitaryGroup J 𝕜 := hH.eigenvectorUnitary
  let Ψ : Matrix (Fin r) J 𝕜 := Matrix.of fun k j ↦ ((√A : ℝ) : 𝕜) * (U.valᴴ) (e k).val j
  have hsqA : ((√A : ℝ) : 𝕜) * ((√A : ℝ) : 𝕜) = (A : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hA.le]
  have hΨH (j : J) (k : Fin r) : (Ψᴴ) j k = ((√A : ℝ) : 𝕜) * U.val j (e k).val := by
    simp [Ψ, Matrix.conjTranspose_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal]
  refine ⟨Ψ, ?_, ?_⟩
  · have hspec : H = U.val * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    ext j₁ j₂; rw [Matrix.mul_apply]
    have hlhs : ∑ k : Fin r, (Ψᴴ) j₁ k * Ψ k j₂ =
        ∑ s ∈ S, U.val j₁ s * ((A : 𝕜) * (U.valᴴ) s j₂) := by
      have hterm (k : Fin r) : (Ψᴴ) j₁ k * Ψ k j₂ =
          U.val j₁ (e k).val * ((A : 𝕜) * (U.valᴴ) (e k).val j₂) := by
        rw [hΨH]; simp only [Ψ, Matrix.of_apply]; rw [← hsqA]; ring
      simp_rw [hterm, ← Finset.sum_attach S]
      exact Equiv.sum_comp e fun s : S ↦ U.val j₁ s.val * ((A : 𝕜) * (U.valᴴ) s.val j₂)
    have hrhs : H j₁ j₂ = ∑ s : J, U.val j₁ s * ((hH.eigenvalues s : 𝕜) * (U.valᴴ) s j₂) := by
      rw [congrFun (congrFun hspec j₁) j₂, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.mul_diagonal]; simp [mul_assoc]
    rw [hlhs, hrhs, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    · intro s _ hsS
      simp [(heig_dich s).resolve_right fun h ↦ hsS (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)]
  · ext k₁ k₂; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrow (j : J) : Ψ k₁ j * (Ψᴴ) j k₂ =
        (A : 𝕜) * ((U.valᴴ) (e k₁).val j * U.val j (e k₂).val) := by
      rw [hΨH]; simp only [Ψ, Matrix.of_apply]; rw [← hsqA]; ring
    simp_rw [hrow, ← Finset.mul_sum]
    have hU := congrFun (congrFun (unitary_conjT_mul U) (e k₁).val) (e k₂).val
    rw [Matrix.mul_apply] at hU; rw [hU]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk, show (e k₁).val ≠ (e k₂).val from fun h ↦ hk (e.injective (Subtype.ext h))]

/-- A matrix `C : Matrix n n 𝕜` over `[Ring 𝕜]` is a skew-conference matrix if `Cᵀ = -C`,
diagonal entries vanish, off-diagonal entries are `±1`, and `C * Cᵀ = (card n - 1) • 1`. -/
def IsSkewConferenceMatrix [Ring 𝕜] [Fintype n] [DecidableEq n] (C : Matrix n n 𝕜) : Prop :=
  Cᵀ = -C ∧ (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
    C * Cᵀ = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜)

theorem isSkewConferenceMatrix_def [Ring 𝕜] [Fintype n] [DecidableEq n] (C : Matrix n n 𝕜) :
    IsSkewConferenceMatrix C =
      (Cᵀ = -C ∧ (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
        C * Cᵀ = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜)) := rfl

@[simp, grind =] theorem isSkewConferenceMatrix_iff [Ring 𝕜] [Fintype n] [DecidableEq n]
    {C : Matrix n n 𝕜} :
    IsSkewConferenceMatrix C ↔
      Cᵀ = -C ∧ (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
        C * Cᵀ = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜) := Iff.rfl

/-- The Paley skew-conference matrix of order `q + 1` on `Option F` for a finite field `F`
with `Fintype.card F % 4 = 3`. -/
def paleySkewConferenceMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some x, some y => (quadraticChar F (y - x) : ℝ)

theorem paleySkewConferenceMatrix_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleySkewConferenceMatrix F =
      Matrix.of fun a b ↦ match a, b with
        | none, none => 0
        | none, some _ => 1
        | some _, none => -1
        | some x, some y => (quadraticChar F (y - x) : ℝ) := rfl

@[simp, grind =] theorem paleySkewConferenceMatrix_none_none (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] : paleySkewConferenceMatrix F none none = 0 := rfl

@[simp, grind =] theorem paleySkewConferenceMatrix_none_some (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (x : F) : paleySkewConferenceMatrix F none (some x) = 1 := rfl

@[simp, grind =] theorem paleySkewConferenceMatrix_some_none (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (x : F) : paleySkewConferenceMatrix F (some x) none = -1 := rfl

@[simp, grind =] theorem paleySkewConferenceMatrix_some_some (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (x y : F) :
    paleySkewConferenceMatrix F (some x) (some y) = (quadraticChar F (y - x) : ℝ) := rfl

/-- **Paley skew-conference theorem**: for any finite field `F` with `Fintype.card F % 4 = 3`,
`paleySkewConferenceMatrix F` is a skew-conference matrix. -/
theorem isSkewConferenceMatrix_paleySkewConferenceMatrix (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 3) :
    IsSkewConferenceMatrix (paleySkewConferenceMatrix F) := by
  have hchar : ringChar F ≠ 2 := FiniteField.ringChar_ne_two_of_card_mod_four_eq_three hq
  have hneg1 : quadraticChar F (-1 : F) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (FiniteField.not_isSquare_neg_one_of_card_mod_four_eq_three hq)
  have hchi_neg (x : F) : quadraticChar F (-x) = -quadraticChar F x := by
    rw [show -x = (-1 : F) * x by ring, map_mul, hneg1]; ring
  have hchi_sq (x : F) (hx : x ≠ 0) : (quadraticChar F x : ℝ) ^ 2 = 1 := by
    rcases quadraticChar_dichotomy hx with h | h <;> simp [h]
  have hchi_sum : ∑ x : F, (quadraticChar F x : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hchar
  have hchi_corr (d : F) (hd : d ≠ 0) :
      ∑ z : F, (quadraticChar F z : ℝ) * (quadraticChar F (z + d) : ℝ) = -1 := by
    have hsplit : ∑ z : F, (quadraticChar F z : ℝ) * (quadraticChar F (z + d) : ℝ) =
        ∑ z ∈ (Finset.univ : Finset F).erase 0, (quadraticChar F (1 + d * z⁻¹) : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
        quadraticChar_zero, Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      rw [← Int.cast_mul, ← map_mul,
        show z * (z + d) = z ^ 2 * (1 + d * z⁻¹) by field_simp [hz0],
        map_mul, quadraticChar_sq_one' hz0, one_mul]
    have hbij : ∑ z ∈ (Finset.univ : Finset F).erase 0, (quadraticChar F (1 + d * z⁻¹) : ℝ) =
        ∑ u ∈ (Finset.univ : Finset F).erase 1, (quadraticChar F u : ℝ) :=
      Finset.sum_bij (fun z _ ↦ 1 + d * z⁻¹)
        (fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ mul_ne_zero hd
          (inv_ne_zero (Finset.mem_erase.mp hz).1) (by linear_combination h), Finset.mem_univ _⟩)
        (fun _ _ _ _ heq ↦ inv_injective (mul_left_cancel₀ hd (by linear_combination heq)))
        (fun u hu ↦ ⟨d * (u - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd
          (inv_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hu).1)), Finset.mem_univ _⟩,
          by field_simp [hd, sub_ne_zero.mpr (Finset.mem_erase.mp hu).1]; ring⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit, hbij]
    have hall := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun u ↦ (quadraticChar F u : ℝ)) (Finset.mem_univ (1 : F))
    rw [hchi_sum, map_one, Int.cast_one] at hall; linarith
  refine ⟨by
      ext a b; cases a with
      | none => cases b <;> simp
      | some x => cases b with
        | none => simp
        | some y =>
          simp only [Matrix.transpose_apply, Matrix.neg_apply, paleySkewConferenceMatrix_some_some]
          rw [show x - y = -(y - x) by ring, hchi_neg, Int.cast_neg],
    fun a ↦ by cases a <;> simp, fun a b hab ↦ ?_, ?_⟩
  · cases a with
    | none => cases b with | none => exact (hab rfl).elim | some _ => exact Or.inl rfl
    | some x => cases b with
      | none => exact Or.inr rfl
      | some y =>
        have hne : y - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (congrArg some h.symm)
        rcases quadraticChar_dichotomy hne with h | h <;> [left; right] <;> simp [h]
  · ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_option,
      Nat.add_sub_cancel]
    cases a with
    | none => cases b with
      | none => simp [Fintype.sum_option]
      | some y =>
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, Fintype.sum_option,
          paleySkewConferenceMatrix_none_none, paleySkewConferenceMatrix_none_some,
          Matrix.transpose_apply, paleySkewConferenceMatrix_some_none,
          paleySkewConferenceMatrix_some_some, zero_mul, zero_add, one_mul]
        simpa [sub_eq_add_neg] using
          (Equiv.sum_comp (Equiv.subRight y) fun z : F ↦ (quadraticChar F z : ℝ)).trans hchi_sum
    | some x => cases b with
      | none =>
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, Fintype.sum_option,
          paleySkewConferenceMatrix_some_none, paleySkewConferenceMatrix_none_none,
          Matrix.transpose_apply, paleySkewConferenceMatrix_some_some,
          paleySkewConferenceMatrix_none_some, mul_zero, zero_add, mul_one]
        simpa using
          (Equiv.sum_comp (Equiv.subRight x) fun z : F ↦ (quadraticChar F z : ℝ)).trans hchi_sum
      | some y =>
        rw [Fintype.sum_option]
        simp only [paleySkewConferenceMatrix_some_none, Matrix.transpose_apply,
          paleySkewConferenceMatrix_some_some, mul_neg_one, neg_neg]
        by_cases hxy : x = y
        · subst hxy; simp only [↓reduceIte, mul_one]
          have hsum : ∑ z : F, (quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - x) : ℝ) =
              (Fintype.card F : ℝ) - 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), sub_self,
              quadraticChar_zero, Int.cast_zero, zero_mul, zero_add]
            have hterm : ∑ z ∈ (Finset.univ : Finset F).erase x,
                (quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - x) : ℝ) =
                ∑ _z ∈ (Finset.univ : Finset F).erase x, (1 : ℝ) :=
              Finset.sum_congr rfl fun z hz ↦ by
                rw [← sq]; exact hchi_sq (z - x) (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1)
            rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
              Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          linarith
        · have hne_opt : (some x : Option F) ≠ some y := fun h ↦ hxy (Option.some.inj h)
          simp only [hne_opt, ↓reduceIte, mul_zero]
          have hreindex : ∑ z : F, (quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - y) : ℝ) =
              ∑ u : F, (quadraticChar F u : ℝ) * (quadraticChar F (u + (x - y)) : ℝ) :=
            (Equiv.sum_comp (Equiv.addRight x) _).symm.trans <| Finset.sum_congr rfl fun u _ ↦ by
              change (quadraticChar F ((u + x) - x) : ℝ) *
                (quadraticChar F ((u + x) - y) : ℝ) = _
              rw [add_sub_cancel_right]; congr 3; ring
          rw [hreindex, hchi_corr (x - y) (sub_ne_zero.mpr hxy)]; ring

/-- **Skew-conference to purely imaginary ETF construction**: a real skew-conference matrix
`C : Matrix n n ℝ` with `card n = 2 * d` (`1 ≤ d`) yields a `(2, 1, 1 / √(2d - 1))`-ETF `Ψ` over
`ℂ` with Gram matrix `I + (i / √(2d - 1)) C`. -/
theorem IsSkewConferenceMatrix.exists_etf_purely_imaginary [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsSkewConferenceMatrix C) {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card n = 2 * d) :
    ∃ Ψ : Matrix (Fin d) n ℂ,
      IsETF Ψ 2 1 (1 / √((2 * d - 1 : ℕ) : ℝ)) ∧
      Ψᴴ * Ψ = (1 : Matrix n n ℂ) +
        (Complex.I / ((√((2 * d - 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
          C.map (RCLike.ofReal : ℝ → ℂ) ∧
      ∀ j k : n, j ≠ k → (⟪frameCol Ψ j, frameCol Ψ k⟫_ℂ).re = 0 := by
  let m : ℕ := 2 * d - 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let Cℂ : Matrix n n ℂ := C.map (RCLike.ofReal : ℝ → ℂ)
  let c : ℂ := Complex.I / ((√(m : ℝ) : ℝ) : ℂ)
  let G : Matrix n n ℂ := (1 : Matrix n n ℂ) + c • Cℂ
  have hCℂ_herm : Cℂᴴ = -Cℂ := by
    ext i j; have hij := congrFun (congrFun hC.1 j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij; simp [Cℂ, hij]
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [G, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      hCℂ_herm, smul_neg, show star c = -c by simp [c, RCLike.star_def, Complex.conj_I, neg_div],
      neg_smul, neg_neg]
  have hCℂ_sq : Cℂ * Cℂ = -(m : ℂ) • (1 : Matrix n n ℂ) := by
    have hCT : C * Cᵀ = (m : ℝ) • (1 : Matrix n n ℝ) := by simpa [m, hcard] using hC.2.2.2
    have hCC : C * C = -(m : ℝ) • (1 : Matrix n n ℝ) := by
      have h1 : C * (-C) = (m : ℝ) • (1 : Matrix n n ℝ) := hC.1 ▸ hCT
      calc C * C = -(C * (-C)) := by rw [Matrix.mul_neg, neg_neg]
        _ = -(m : ℝ) • (1 : Matrix n n ℝ) := by rw [h1]; simp
    ext i j
    rw [show (Cℂ * Cℂ) i j = (((C * C) i j : ℝ) : ℂ) by simp [Cℂ, Matrix.mul_apply],
      congrFun (congrFun hCC i) j]
    by_cases h : i = j <;> simp [h]
  have hG_idem : G * G = (2 : ℂ) • G := by
    have hc2 : c * c = -((m : ℂ)⁻¹) := by
      simp only [c, div_mul_div_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hm_pos.le, neg_div, one_div]; push_cast; rfl
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    calc G * G = 1 + c • Cℂ + c • Cℂ + (c * c) • (Cℂ * Cℂ) := by
          simp [G, Matrix.add_mul, Matrix.mul_add, smul_smul, add_assoc]
      _ = 1 + c • Cℂ + c • Cℂ + 1 := by
          rw [hc2, hCℂ_sq, smul_smul, neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ hm_ne, one_smul]
      _ = (2 : ℂ) • G := by simp only [G, smul_add, two_smul]; abel
  have hG_tr : G.trace = ((((d : ℝ) * 2 : ℝ) : ℂ)) := by
    have hCtr : Cℂ.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, Cℂ, hC.2.1]
    rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, hCtr, smul_zero, add_zero, hcard]
    push_cast; ring
  obtain ⟨Ψ, hΨ_gram, hΨ_tight⟩ :=
    exists_tight_factor_of_scaled_proj (by norm_num : (0 : ℝ) < 2) hG_herm hG_idem hG_tr
  refine ⟨Ψ, ⟨⟨by norm_num, hΨ_tight⟩,
    ⟨by norm_num, by positivity, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩, hΨ_gram, fun j k hjk ↦ ?_⟩
  · have hdiag := congrFun (congrFun hΨ_gram j) j
    rw [← inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      at hdiag
    simp only [G, Cℂ, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      hC.2.1 j, RCLike.ofReal_zero, smul_zero, add_zero] at hdiag
    exact (RCLike.ofReal_inj (K := ℂ)).mp (by simpa using hdiag)
  · rw [inner_frameCol_eq_conjTranspose_mul, hΨ_gram]
    simp only [G, Cℂ, Matrix.add_apply, Matrix.one_apply_ne hjk, Matrix.smul_apply,
      Matrix.map_apply, zero_add, smul_eq_mul, c, norm_mul, norm_div, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hsm_pos.le]
    rcases hC.2.2.1 j k hjk with h | h <;> simp [h, m]
  · rw [inner_frameCol_eq_conjTranspose_mul, hΨ_gram]
    have hentry : G j k = ((C j k / √(m : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [G, Cℂ, Matrix.add_apply, Matrix.one_apply_ne hjk, Matrix.smul_apply,
        Matrix.map_apply, zero_add, smul_eq_mul, c, RCLike.ofReal_eq_complex_ofReal]
      push_cast; ring
    rw [hentry, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

/-- The complex Gram matrix `(b : ℂ) • 1 + ((a : ℂ) * I) • S` for a real matrix `S`. -/
noncomputable def purelyImagGramMatrix {J : Type*} [DecidableEq J]
    (b a : ℝ) (S : Matrix J J ℝ) : Matrix J J ℂ :=
  (b : ℂ) • (1 : Matrix J J ℂ) +
    ((a : ℂ) * Complex.I) • S.map (RCLike.ofReal : ℝ → ℂ)

theorem purelyImagGramMatrix_def {J : Type*} [DecidableEq J] (b a : ℝ) (S : Matrix J J ℝ) :
    purelyImagGramMatrix b a S =
      (b : ℂ) • (1 : Matrix J J ℂ) +
        ((a : ℂ) * Complex.I) • S.map (RCLike.ofReal : ℝ → ℂ) := rfl

@[simp, grind =] theorem purelyImagGramMatrix_apply {J : Type*} [DecidableEq J]
    (b a : ℝ) (S : Matrix J J ℝ) (j k : J) :
    purelyImagGramMatrix b a S j k =
      (if j = k then (b : ℂ) else 0) + ((a : ℂ) * Complex.I) * (S j k : ℂ) := by
  simp [purelyImagGramMatrix_def, Matrix.one_apply]

end SkewConference

/-! ### Möbius action on `Option F`, Paley invariance, and `PSL(2, F)` embedding -/

section MobiusAction

/-- Fractional linear (Möbius) map on `Option F = F ∪ {∞}` attached to `[[a, b], [c, d]]`. -/
def paleyMobiusFun {F : Type*} [Field F] [DecidableEq F] (a b c d : F) : Option F → Option F
  | none => if c = 0 then none else some (a / c)
  | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))

theorem paleyMobiusFun_def {F : Type*} [Field F] [DecidableEq F] (a b c d : F) :
    paleyMobiusFun a b c d = fun
      | none => if c = 0 then none else some (a / c)
      | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d)) := rfl

@[simp, grind =] theorem paleyMobiusFun_none {F : Type*} [Field F] [DecidableEq F] (a b c d : F) :
    paleyMobiusFun a b c d none = if c = 0 then none else some (a / c) := rfl

@[simp, grind =] theorem paleyMobiusFun_some {F : Type*} [Field F] [DecidableEq F]
    (a b c d x : F) :
    paleyMobiusFun a b c d (some x) =
      if c * x + d = 0 then none else some ((a * x + b) / (c * x + d)) := rfl

private lemma paleyMobiusFun_inv {F : Type*} [Field F] [DecidableEq F] {a b c d : F}
    (hdet : a * d - b * c = 1) (u : Option F) :
    paleyMobiusFun d (-b) (-c) a (paleyMobiusFun a b c d u) = u := by
  cases u with
  | none =>
    simp only [paleyMobiusFun]
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte, neg_mul, mul_div_cancel₀ _ hc, neg_add_cancel]
  | some x =>
    simp only [paleyMobiusFun]
    by_cases hcx : c * x + d = 0
    · have hc : c ≠ 0 := fun hc0 ↦ by
        rw [hc0, zero_mul, zero_add] at hcx; rw [hc0, hcx] at hdet; norm_num at hdet
      have hx : d / (-c) = x := by rw [div_eq_iff (neg_ne_zero.mpr hc)]; linear_combination hcx
      simp only [hcx, ↓reduceIte, neg_eq_zero, hc, hx]
    · have hden : -c * ((a * x + b) / (c * x + d)) + a = 1 / (c * x + d) := by
        field_simp [hcx]; linear_combination hdet
      have hden_ne : -c * ((a * x + b) / (c * x + d)) + a ≠ 0 := by
        rw [hden]; exact div_ne_zero one_ne_zero hcx
      have hval : (d * ((a * x + b) / (c * x + d)) + -b) /
          (-c * ((a * x + b) / (c * x + d)) + a) = x := by
        rw [hden, div_div_eq_mul_div, div_one, add_mul, mul_div_assoc',
          div_mul_cancel₀ _ hcx]; linear_combination x * hdet
      simp only [hcx, hden_ne, ↓reduceIte, hval]

/-- The Möbius permutation of `Option F` induced by a determinant-`1` matrix `[[a, b], [c, d]]`. -/
def paleyMobiusPerm {F : Type*} [Field F] [DecidableEq F] (a b c d : F)
    (hdet : a * d - b * c = 1) : Equiv.Perm (Option F) where
  toFun := paleyMobiusFun a b c d
  invFun := paleyMobiusFun d (-b) (-c) a
  left_inv u := by exact paleyMobiusFun_inv hdet u
  right_inv u := by
    have hdet' : d * a - (-b) * (-c) = 1 := by linear_combination hdet
    simpa only [neg_neg] using paleyMobiusFun_inv hdet' u

theorem paleyMobiusPerm_def {F : Type*} [Field F] [DecidableEq F] (a b c d : F)
    (hdet : a * d - b * c = 1) :
    (paleyMobiusPerm a b c d hdet : Option F → Option F) = paleyMobiusFun a b c d := rfl

@[simp, grind =] theorem paleyMobiusPerm_apply {F : Type*} [Field F] [DecidableEq F]
    (a b c d : F) (hdet : a * d - b * c = 1) (u : Option F) :
    paleyMobiusPerm a b c d hdet u = paleyMobiusFun a b c d u := rfl

/-- Sign gauge on `Option F` witnessing invariance of `paleySkewConferenceMatrix F` under
`paleyMobiusPerm a b c d hdet`. -/
def paleyMobiusGauge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a c d : F) : Option F → ℤ
  | none => if c = 0 then quadraticChar F a else -quadraticChar F c
  | some x => if c * x + d = 0 then quadraticChar F c else quadraticChar F (c * x + d)

theorem paleyMobiusGauge_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a c d : F) :
    paleyMobiusGauge a c d = fun
      | none => if c = 0 then quadraticChar F a else -quadraticChar F c
      | some x => if c * x + d = 0 then quadraticChar F c else quadraticChar F (c * x + d) := rfl

@[simp, grind =] theorem paleyMobiusGauge_none {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a c d : F) :
    paleyMobiusGauge a c d none = if c = 0 then quadraticChar F a else -quadraticChar F c := rfl

@[simp, grind =] theorem paleyMobiusGauge_some {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a c d x : F) :
    paleyMobiusGauge a c d (some x) =
      if c * x + d = 0 then quadraticChar F c else quadraticChar F (c * x + d) := rfl

/-- The Möbius sign gauge takes values in `{±1}` whenever `a * d - b * c = 1`. -/
theorem paleyMobiusGauge_sq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b c d : F} (hdet : a * d - b * c = 1) (u : Option F) :
    (paleyMobiusGauge a c d u : ℝ) ^ 2 = 1 := by
  cases u with
  | none =>
    simp only [paleyMobiusGauge]
    by_cases hc : c = 0
    · have ha : a ≠ 0 := fun ha0 ↦ by rw [ha0, hc] at hdet; norm_num at hdet
      simp only [hc, ↓reduceIte]; exact_mod_cast quadraticChar_sq_one ha
    · simp only [hc, ↓reduceIte, Int.cast_neg, neg_sq]; exact_mod_cast quadraticChar_sq_one hc
  | some x =>
    simp only [paleyMobiusGauge]
    by_cases hcx : c * x + d = 0
    · have hc : c ≠ 0 := fun hc0 ↦ by
        rw [hc0, zero_mul, zero_add] at hcx; rw [hc0, hcx] at hdet; norm_num at hdet
      simp only [hcx, ↓reduceIte]; exact_mod_cast quadraticChar_sq_one hc
    · simp only [hcx, ↓reduceIte]; exact_mod_cast quadraticChar_sq_one hcx

/-- **Möbius invariance of the Paley skew-conference matrix**: for `Fintype.card F % 4 = 3`,
`paleyMobiusPerm a b c d hdet` conjugates `paleySkewConferenceMatrix F` by the `±1` diagonal
sign gauge `paleyMobiusGauge a c d`. -/
theorem paleySkewConferenceMatrix_mobius {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) {a b c d : F} (hdet : a * d - b * c = 1) (u v : Option F) :
    paleySkewConferenceMatrix F (paleyMobiusPerm a b c d hdet u)
        (paleyMobiusPerm a b c d hdet v) =
      (paleyMobiusGauge a c d u : ℝ) * (paleyMobiusGauge a c d v : ℝ) *
        paleySkewConferenceMatrix F u v := by
  have hS := isSkewConferenceMatrix_paleySkewConferenceMatrix F hq
  have hskew (p q : Option F) :
      paleySkewConferenceMatrix F p q = -paleySkewConferenceMatrix F q p := by
    have := congrFun (congrFun hS.1 q) p; simpa [Matrix.transpose_apply] using this
  have hneg1 : quadraticChar F (-1 : F) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (FiniteField.not_isSquare_neg_one_of_card_mod_four_eq_three hq)
  have hchi_neg (x : F) : quadraticChar F (-x) = -quadraticChar F x := by
    rw [show -x = (-1 : F) * x by ring, map_mul, hneg1]; ring
  have hchi_inv (x : F) (hx : x ≠ 0) : quadraticChar F x⁻¹ = quadraticChar F x := by
    have h1 : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    rcases quadraticChar_dichotomy hx with h | h <;> rw [h] at h1 <;> linarith
  have hchi_div (x y : F) (hy : y ≠ 0) :
      quadraticChar F (x / y) = quadraticChar F x * quadraticChar F y := by
    rw [div_eq_mul_inv, map_mul, hchi_inv y hy]
  have hchi_sq (x : F) (hx : x ≠ 0) :
      (quadraticChar F x : ℝ) * (quadraticChar F x : ℝ) = 1 := by
    rw [← sq]; exact_mod_cast quadraticChar_sq_one hx
  have hnone_some (y : F) :
      paleySkewConferenceMatrix F (paleyMobiusFun a b c d none)
          (paleyMobiusFun a b c d (some y)) =
        (paleyMobiusGauge a c d none : ℝ) * (paleyMobiusGauge a c d (some y) : ℝ) *
          paleySkewConferenceMatrix F none (some y) := by
    simp only [paleyMobiusFun, paleyMobiusGauge, paleySkewConferenceMatrix_none_some, mul_one]
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd0 ↦ by rw [hd0, hc] at hdet; norm_num at hdet
      have had : a * d = 1 := by linear_combination hdet + b * hc
      simp only [hc, zero_mul, zero_add, hd, ↓reduceIte, paleySkewConferenceMatrix_none_some]
      rw [← Int.cast_mul, ← map_mul, had, map_one, Int.cast_one]
    · by_cases hcy : c * y + d = 0
      · simp only [hc, hcy, ↓reduceIte, paleySkewConferenceMatrix_some_none,
          Int.cast_neg, neg_mul]; rw [hchi_sq c hc]
      · simp only [hc, hcy, ↓reduceIte, paleySkewConferenceMatrix_some_some,
          Int.cast_neg, neg_mul]
        have hdiff : (a * y + b) / (c * y + d) - a / c = -(1 / (c * (c * y + d))) := by
          rw [div_sub_div _ _ hcy hc, div_eq_iff (mul_ne_zero hcy hc)]
          have hmul : -(1 / (c * (c * y + d))) * ((c * y + d) * c) = -1 := by
            rw [mul_comm (c * y + d) c, neg_mul, one_div_mul_cancel (mul_ne_zero hc hcy)]
          rw [hmul]; linear_combination -hdet
        rw [hdiff, hchi_neg, hchi_div 1 (c * (c * y + d)) (mul_ne_zero hc hcy), map_one,
          one_mul, map_mul, Int.cast_neg, Int.cast_mul]
  have hsome_zero (x y : F) (hcx : c * x + d = 0) (hcy : c * y + d ≠ 0) :
      paleySkewConferenceMatrix F (paleyMobiusFun a b c d (some x))
          (paleyMobiusFun a b c d (some y)) =
        (paleyMobiusGauge a c d (some x) : ℝ) * (paleyMobiusGauge a c d (some y) : ℝ) *
          paleySkewConferenceMatrix F (some x) (some y) := by
    have hc : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_mul, zero_add] at hcx; rw [hc0, hcx] at hdet; norm_num at hdet
    have hcy_eq : c * y + d = c * (y - x) := by linear_combination hcx
    have hne : y - x ≠ 0 := fun h0 ↦ hcy (by rw [hcy_eq, h0, mul_zero])
    simp only [paleyMobiusFun, paleyMobiusGauge, paleySkewConferenceMatrix_some_some,
      hcx, hcy, ↓reduceIte, paleySkewConferenceMatrix_none_some]
    rw [hcy_eq, map_mul, Int.cast_mul, ← mul_assoc, hchi_sq c hc, one_mul, hchi_sq (y - x) hne]
  simp only [paleyMobiusPerm_apply]
  cases u with
  | none => cases v with
    | none => simp only [paleySkewConferenceMatrix_none_none, mul_zero]; exact hS.2.1 _
    | some y => exact hnone_some y
  | some x => cases v with
    | none => rw [hskew, hnone_some x, hskew (some x) none]; ring
    | some y =>
      by_cases hcx : c * x + d = 0 <;> by_cases hcy : c * y + d = 0
      · have hc : c ≠ 0 := fun hc0 ↦ by
          rw [hc0, zero_mul, zero_add] at hcx; rw [hc0, hcx] at hdet; norm_num at hdet
        have hxy : y - x = 0 := mul_left_cancel₀ hc (by linear_combination hcy - hcx)
        simp [paleyMobiusFun, hcx, hcy, hxy]
      · exact hsome_zero x y hcx hcy
      · rw [hskew, hsome_zero y x hcy hcx, hskew (some x) (some y)]; ring
      · simp only [paleyMobiusFun, paleyMobiusGauge, paleySkewConferenceMatrix_some_some,
          hcx, hcy, ↓reduceIte]
        have hdiff : (a * y + b) / (c * y + d) - (a * x + b) / (c * x + d) =
            (y - x) / ((c * x + d) * (c * y + d)) := by
          rw [div_sub_div _ _ hcy hcx, div_eq_iff (mul_ne_zero hcy hcx)]
          have hmul : (y - x) / ((c * x + d) * (c * y + d)) * ((c * y + d) * (c * x + d)) =
              y - x := by rw [mul_comm (c * y + d), div_mul_cancel₀ _ (mul_ne_zero hcx hcy)]
          rw [hmul]; linear_combination (y - x) * hdet
        rw [hdiff, hchi_div (y - x) ((c * x + d) * (c * y + d)) (mul_ne_zero hcx hcy),
          map_mul, Int.cast_mul, Int.cast_mul]; ring

private lemma paleyMobiusFun_comp {F : Type*} [Field F] [DecidableEq F]
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F} (h₂ : a₂ * d₂ - b₂ * c₂ = 1) (u : Option F) :
    paleyMobiusFun (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) u =
      paleyMobiusFun a₁ b₁ c₁ d₁ (paleyMobiusFun a₂ b₂ c₂ d₂ u) := by
  cases u with
  | none =>
    simp only [paleyMobiusFun]
    by_cases hc₂ : c₂ = 0
    · have ha₂ : a₂ ≠ 0 := fun h0 ↦ by rw [h0, hc₂] at h₂; norm_num at h₂
      simp only [hc₂, mul_zero, add_zero, ↓reduceIte, mul_eq_zero, ha₂, or_false]
      by_cases hc₁ : c₁ = 0
      · simp [hc₁]
      · simp only [hc₁, ↓reduceIte, Option.some.injEq]; rw [mul_div_mul_right _ _ ha₂]
    · simp only [hc₂, ↓reduceIte]
      have hden : c₁ * (a₂ / c₂) + d₁ = (c₁ * a₂ + d₁ * c₂) / c₂ := by
        rw [add_div, mul_div_cancel_right₀ d₁ hc₂, mul_div_assoc']
      by_cases hca : c₁ * a₂ + d₁ * c₂ = 0
      · have hden0 : c₁ * (a₂ / c₂) + d₁ = 0 := by rw [hden, hca, zero_div]
        simp [hca, hden0]
      · have hdenne : c₁ * (a₂ / c₂) + d₁ ≠ 0 := by rw [hden]; exact div_ne_zero hca hc₂
        simp only [hca, hdenne, ↓reduceIte, Option.some.injEq]
        have hnum : a₁ * (a₂ / c₂) + b₁ = (a₁ * a₂ + b₁ * c₂) / c₂ := by
          rw [add_div, mul_div_cancel_right₀ b₁ hc₂, mul_div_assoc']
        rw [hnum, hden, div_div_div_cancel_right₀ hc₂]
  | some x =>
    simp only [paleyMobiusFun]
    have hnum_eq : (a₁ * a₂ + b₁ * c₂) * x + (a₁ * b₂ + b₁ * d₂) =
        a₁ * (a₂ * x + b₂) + b₁ * (c₂ * x + d₂) := by ring
    have hden_eq : (c₁ * a₂ + d₁ * c₂) * x + (c₁ * b₂ + d₁ * d₂) =
        c₁ * (a₂ * x + b₂) + d₁ * (c₂ * x + d₂) := by ring
    rw [hnum_eq, hden_eq]
    by_cases h₂x : c₂ * x + d₂ = 0
    · have ha₂x : a₂ * x + b₂ ≠ 0 := fun h0 ↦ by
        have hrel : a₂ * (c₂ * x + d₂) - c₂ * (a₂ * x + b₂) = 1 := by linear_combination h₂
        rw [h0, h₂x, mul_zero, mul_zero, sub_zero] at hrel; exact zero_ne_one hrel
      simp only [h₂x, mul_zero, add_zero, ↓reduceIte, mul_eq_zero, ha₂x, or_false]
      by_cases hc₁ : c₁ = 0
      · simp [hc₁]
      · simp only [hc₁, ↓reduceIte, Option.some.injEq]; rw [mul_div_mul_right _ _ ha₂x]
    · simp only [h₂x, ↓reduceIte]
      have hden' : c₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + d₁ =
          (c₁ * (a₂ * x + b₂) + d₁ * (c₂ * x + d₂)) / (c₂ * x + d₂) := by
        rw [eq_div_iff h₂x, add_mul, mul_div_assoc', div_mul_cancel₀ _ h₂x]
      by_cases h12 : c₁ * (a₂ * x + b₂) + d₁ * (c₂ * x + d₂) = 0
      · have hden0 : c₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + d₁ = 0 := by rw [hden', h12, zero_div]
        simp [h12, hden0]
      · have hdenne : c₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + d₁ ≠ 0 := by
          rw [hden']; exact div_ne_zero h12 h₂x
        simp only [h12, hdenne, ↓reduceIte, Option.some.injEq]
        have hnum' : a₁ * ((a₂ * x + b₂) / (c₂ * x + d₂)) + b₁ =
            (a₁ * (a₂ * x + b₂) + b₁ * (c₂ * x + d₂)) / (c₂ * x + d₂) := by
          rw [eq_div_iff h₂x, add_mul, mul_div_assoc', div_mul_cancel₀ _ h₂x]
        rw [hnum', hden', div_div_div_cancel_right₀ h₂x]

/-- The Möbius action homomorphism `SL(2, F) →* Equiv.Perm (Option F)`. -/
def slTwoMobiusHom (F : Type*) [Field F] [DecidableEq F] :
    Matrix.SpecialLinearGroup (Fin 2) F →* Equiv.Perm (Option F) where
  toFun g := paleyMobiusPerm (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)
    (by rw [← Matrix.det_fin_two]; exact g.property)
  map_one' := Equiv.ext fun u ↦ by cases u <;> simp [paleyMobiusPerm_apply]
  map_mul' g₁ g₂ := Equiv.ext fun u ↦ by
    have h₂ : g₂.val 0 0 * g₂.val 1 1 - g₂.val 0 1 * g₂.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g₂.property
    have hm (i j : Fin 2) : (g₁ * g₂).val i j =
        g₁.val i 0 * g₂.val 0 j + g₁.val i 1 * g₂.val 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Equiv.Perm.mul_apply, paleyMobiusPerm_apply, hm]
    exact paleyMobiusFun_comp h₂ u

theorem slTwoMobiusHom_def (F : Type*) [Field F] [DecidableEq F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    slTwoMobiusHom F g = paleyMobiusPerm (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)
      (by rw [← Matrix.det_fin_two]; exact g.property) := rfl

@[simp, grind =] theorem slTwoMobiusHom_apply (F : Type*) [Field F] [DecidableEq F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) (u : Option F) :
    slTwoMobiusHom F g u = paleyMobiusFun (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) u := rfl

/-- The kernel of `slTwoMobiusHom F` is the center of `SL(2, F)`. -/
theorem ker_slTwoMobiusHom (F : Type*) [Field F] [DecidableEq F] :
    (slTwoMobiusHom F).ker = Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
  ext g; rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · intro h
    have hinf : paleyMobiusFun (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) none = none := by
      simpa [slTwoMobiusHom_apply] using DFunLike.congr_fun h none
    have hc : g.val 1 0 = 0 := by
      by_contra hc; simp [paleyMobiusFun, hc] at hinf
    have hdet : g.val 0 0 * g.val 1 1 = 1 := by
      have := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this; exact this
    have hd : g.val 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    have h0 : paleyMobiusFun (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) (some 0) = some 0 := by
      simpa [slTwoMobiusHom_apply] using DFunLike.congr_fun h (some 0)
    have hb : g.val 0 1 = 0 := by
      simp only [paleyMobiusFun, hc, mul_zero, zero_add, hd, ↓reduceIte, Option.some.injEq,
        div_eq_zero_iff, or_false] at h0
      exact h0
    have h1 : paleyMobiusFun (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) (some 1) = some 1 := by
      simpa [slTwoMobiusHom_apply] using DFunLike.congr_fun h (some 1)
    have had : g.val 0 0 = g.val 1 1 := by
      simp only [paleyMobiusFun, hc, hb, mul_one, zero_add, add_zero, hd, ↓reduceIte,
        Option.some.injEq] at h1
      exact (div_eq_one_iff_eq hd).mp h1
    refine ⟨g.val 0 0, by simpa [Fintype.card_fin, sq, ← had] using hdet, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hb, hc, had]
  · rintro ⟨r, hr, hmat⟩
    have hr0 : r ≠ 0 := by
      intro h0; simp [Fintype.card_fin, h0] at hr
    have hg00 : g.val 0 0 = r := by
      simpa [Matrix.scalar_apply] using (congrFun (congrFun hmat 0) 0).symm
    have hg01 : g.val 0 1 = 0 := by
      simpa [Matrix.scalar_apply] using (congrFun (congrFun hmat 0) 1).symm
    have hg10 : g.val 1 0 = 0 := by
      simpa [Matrix.scalar_apply] using (congrFun (congrFun hmat 1) 0).symm
    have hg11 : g.val 1 1 = r := by
      simpa [Matrix.scalar_apply] using (congrFun (congrFun hmat 1) 1).symm
    refine Equiv.ext fun u ↦ ?_; cases u with
    | none => simp [slTwoMobiusHom_apply, hg10]
    | some x => simp [slTwoMobiusHom_apply, hg00, hg01, hg10, hg11, hr0, mul_div_cancel_left₀]

/-- The faithful Möbius action homomorphism `PSL(2, F) →* Equiv.Perm (Option F)`. -/
def pslTwoMobiusHom (F : Type*) [Field F] [DecidableEq F] :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) F →* Equiv.Perm (Option F) :=
  QuotientGroup.lift (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) (slTwoMobiusHom F)
    (ker_slTwoMobiusHom F).ge

theorem pslTwoMobiusHom_def (F : Type*) [Field F] [DecidableEq F] :
    pslTwoMobiusHom F =
      QuotientGroup.lift (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
        (slTwoMobiusHom F) (ker_slTwoMobiusHom F).ge := rfl

@[simp, grind =] theorem pslTwoMobiusHom_mk (F : Type*) [Field F] [DecidableEq F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    pslTwoMobiusHom F (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      slTwoMobiusHom F g :=
  QuotientGroup.lift_mk' _ _ g

/-- `pslTwoMobiusHom F : PSL(2, F) →* Equiv.Perm (Option F)` is injective. -/
theorem pslTwoMobiusHom_injective (F : Type*) [Field F] [DecidableEq F] :
    Function.Injective (pslTwoMobiusHom F) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr (ker_slTwoMobiusHom F).symm

end MobiusAction

/-! ### Odd stabilizer parity and elementary-abelian-2 obstruction -/

section OddStabilizerAndObstruction

private lemma tripleProduct_purelyImag {I J : Type*} [Fintype I] [DecidableEq J]
    {Ψ : Matrix I J ℂ} {b a : ℝ} {S : Matrix J J ℝ}
    (hG : Ψᴴ * Ψ = purelyImagGramMatrix b a S) {x y z : J}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    tripleProduct Ψ x y z =
      ((a : ℂ) * Complex.I) ^ 3 * ((S x y * S y z * S z x : ℝ) : ℂ) := by
  have hent {u v : J} (huv : u ≠ v) :
      ⟪frameCol Ψ u, frameCol Ψ v⟫_ℂ = ((a : ℂ) * Complex.I) * (S u v : ℂ) := by
    rw [inner_frameCol_eq_conjTranspose_mul, hG, purelyImagGramMatrix_apply]; simp [huv]
  rw [tripleProduct_def, hent hxy, hent hyz, hent hzx]; push_cast; ring

/-- **Odd point-stabilizer theorem**: if a complex ETF `Φ` switches to `Ψ` with Gram matrix
`purelyImagGramMatrix b a S` for a real skew-conference matrix `S` and `0 < a`, then every point
stabilizer in `lineSymmetryGroup Φ` has odd order. -/
theorem IsETF.odd_natCard_stabilizer_of_purelyImagGramMatrix {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J ℂ} {A b a : ℝ} {S : Matrix J J ℝ}
    (hΦ : IsETF Φ A b a) (ha : 0 < a) (hsw : IsSwitchingEquivalent Φ Ψ)
    (hS : IsSkewConferenceMatrix S) (hG : Ψᴴ * Ψ = purelyImagGramMatrix b a S) (x₀ : J) :
    Odd (Nat.card (MulAction.stabilizer (lineSymmetryGroup Φ) x₀)) := by
  rw [Nat.odd_iff]; by_contra hne
  have hdvd : 2 ∣ Nat.card (MulAction.stabilizer (lineSymmetryGroup Φ) x₀) :=
    Nat.dvd_of_mod_eq_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨τ, hτ_ord⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  let σ : Equiv.Perm J := τ.val.val
  have hσ_fix : σ x₀ = x₀ := τ.property
  have hσ_ne1 : σ ≠ 1 := fun h1 ↦ by
    have hτ1 : τ = 1 := Subtype.ext (Subtype.ext h1)
    rw [hτ1, orderOf_one] at hτ_ord; omega
  have hσ_sq : σ * σ = 1 := by
    have h := congrArg (fun g : MulAction.stabilizer (lineSymmetryGroup Φ) x₀ ↦ g.val.val)
      (show τ ^ 2 = 1 by rw [← hτ_ord, pow_orderOf_eq_one])
    simpa [sq] using h
  obtain ⟨c, hc⟩ : ∃ c : J, σ c ≠ c := by
    by_contra hall; push Not at hall; exact hσ_ne1 (Equiv.ext hall)
  let d : J := σ c
  have hcx₀ : c ≠ x₀ := fun h ↦ hc (by rw [h, hσ_fix])
  have hdx₀ : d ≠ x₀ := fun h ↦ hcx₀ (σ.injective (h.trans hσ_fix.symm))
  have hσd : σ d = c := by change (σ * σ) c = c; rw [hσ_sq]; rfl
  have htp_eq : tripleProduct Ψ x₀ c d = tripleProduct Ψ x₀ d c := by
    have h1 := (hΦ.mem_lineSymmetryGroup_iff.mp τ.val.property) x₀ c d hcx₀.symm hc.symm hdx₀
    rwa [hσ_fix, show σ c = d from rfl, hσd, hsw.tripleProduct_eq x₀ c d,
      hsw.tripleProduct_eq x₀ d c] at h1
  have hskew (u v : J) : S v u = -S u v := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hS.1 u) v
  have htp_neg : tripleProduct Ψ x₀ d c = -tripleProduct Ψ x₀ c d := by
    rw [tripleProduct_purelyImag hG hcx₀.symm hc.symm hdx₀,
      tripleProduct_purelyImag hG hdx₀.symm hc hcx₀, hskew d x₀, hskew c d, hskew x₀ c]
    push_cast; ring
  have htp_ne : tripleProduct Ψ x₀ c d ≠ 0 := by
    rw [tripleProduct_purelyImag hG hcx₀.symm hc.symm hdx₀]
    have hS_ne {u v : J} (huv : u ≠ v) : S u v ≠ 0 := by
      rcases hS.2.2.1 u v huv with h | h <;> norm_num [h]
    refine mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (by exact_mod_cast ha.ne') Complex.I_ne_zero)) ?_
    exact_mod_cast mul_ne_zero (mul_ne_zero (hS_ne hcx₀.symm) (hS_ne hc.symm)) (hS_ne hdx₀)
  exact htp_ne ((mul_eq_zero.mp (by linear_combination htp_eq + htp_neg :
    (2 : ℂ) * tripleProduct Ψ x₀ c d = 0)).resolve_left (by norm_num))

/-- For any transitive subgroup `N ≤ lineSymmetryGroup Φ` of a purely imaginary skew-conference
ETF, `2 * Fintype.card J` never divides `Nat.card N`. -/
theorem IsETF.not_two_mul_card_dvd_of_purelyImagGramMatrix {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J ℂ} {A b a : ℝ} {S : Matrix J J ℝ}
    (hΦ : IsETF Φ A b a) (ha : 0 < a) (hsw : IsSwitchingEquivalent Φ Ψ)
    (hS : IsSkewConferenceMatrix S) (hG : Ψᴴ * Ψ = purelyImagGramMatrix b a S)
    {N : Subgroup (Equiv.Perm J)} (hNle : N ≤ lineSymmetryGroup Φ)
    (hNtrans : MulAction.IsPretransitive N J) :
    ¬ (2 * Fintype.card J ∣ Nat.card N) := by
  classical
  rintro ⟨k, hk⟩
  rcases isEmpty_or_nonempty J with hJ | hne
  · rw [Fintype.card_eq_zero, mul_zero, zero_mul] at hk; exact (Nat.card_pos (α := N)).ne' hk
  have : Nonempty J := hne; obtain ⟨x₀⟩ := hne
  have hos : Fintype.card J * Nat.card (MulAction.stabilizer N x₀) = Nat.card N := by
    have horb : Nat.card (MulAction.orbit N x₀) = Fintype.card J := by
      rw [MulAction.orbit_eq_univ N x₀, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N x₀
    simp only [← Nat.card_eq_fintype_card, horb] at h1
    simpa only [Nat.card_eq_fintype_card] using h1
  have hstab_even : 2 ∣ Nat.card (MulAction.stabilizer N x₀) :=
    ⟨k, Nat.eq_of_mul_eq_mul_left Fintype.card_pos (by linarith)⟩
  let f : MulAction.stabilizer N x₀ →* MulAction.stabilizer (lineSymmetryGroup Φ) x₀ :=
    ⟨⟨fun g ↦ ⟨⟨g.val.val, hNle g.val.property⟩, g.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hdvd_full : Nat.card (MulAction.stabilizer N x₀) ∣
      Nat.card (MulAction.stabilizer (lineSymmetryGroup Φ) x₀) := by
    rw [Nat.card_congr (Equiv.ofInjective f fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.val.val) h)))]
    exact Subgroup.card_subgroup_dvd_card f.range
  obtain ⟨m, hm⟩ := hΦ.odd_natCard_stabilizer_of_purelyImagGramMatrix ha hsw hS hG x₀
  obtain ⟨r, hr⟩ := hstab_even.trans hdvd_full; omega

/-- **Elementary-abelian-2 triple-sign obstruction (`d ≥ 3`)**: no skew-symmetric `±1` matrix on
`Fin d → ZMod 2` (`3 ≤ d`) has translation-invariant triple products `S x y * S y z * S z x`. -/
theorem not_forall_addLeft_tripleSign_invariant_zmod_two {d : ℕ} (hd : 3 ≤ d)
    (S : Matrix (Fin d → ZMod 2) (Fin d → ZMod 2) ℝ)
    (hskew : Sᵀ = -S) (hoff : ∀ x y, x ≠ y → S x y = 1 ∨ S x y = -1) :
    ¬ ∀ (v x y z : Fin d → ZMod 2), x ≠ y → y ≠ z → z ≠ x →
      S (x + v) (y + v) * S (y + v) (z + v) * S (z + v) (x + v) =
        S x y * S y z * S z x := by
  intro hinv
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  let e₀ : Fin d → ZMod 2 := Pi.single i₀ 1; let e₁ : Fin d → ZMod 2 := Pi.single i₁ 1
  let e₂ : Fin d → ZMod 2 := Pi.single i₂ 1
  let p₀ : Fin d → ZMod 2 := 0; let p₁ := e₀; let p₂ := e₁; let p₃ := e₀ + e₁
  let p₄ := e₂; let p₅ := e₀ + e₂; let p₆ := e₁ + e₂
  have h2 (u : Fin d → ZMod 2) : u + u = 0 := by
    ext i; change u i + u i = 0; generalize u i = c; fin_cases c <;> decide
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hi02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hi12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hne {u v : Fin d → ZMod 2} {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2}
      (hu : u = a₁ • e₀ + b₁ • e₁ + c₁ • e₂) (hv : v = a₂ • e₀ + b₂ • e₁ + c₂ • e₂)
      (h : (a₁, b₁, c₁) ≠ (a₂, b₂, c₂)) : u ≠ v := fun huv ↦ by
    have hc (a b c : ZMod 2) (w : Fin d → ZMod 2) (hw : w = a • e₀ + b • e₁ + c • e₂) :
        w i₀ = a ∧ w i₁ = b ∧ w i₂ = c := by
      rw [hw]; simp [e₀, e₁, e₂, hi01, hi01.symm, hi02, hi02.symm, hi12, hi12.symm]
    have ⟨h1, h2', h3⟩ := hc a₁ b₁ c₁ u hu; have ⟨h4, h5, h6⟩ := hc a₂ b₂ c₂ v hv
    rw [huv] at h1 h2' h3; exact h (by rw [← h1, ← h4, ← h2', ← h5, ← h3, ← h6])
  have hp0 : p₀ = (0 : ZMod 2) • e₀ + (0 : ZMod 2) • e₁ + (0 : ZMod 2) • e₂ := by simp [p₀]
  have hp1 : p₁ = (1 : ZMod 2) • e₀ + (0 : ZMod 2) • e₁ + (0 : ZMod 2) • e₂ := by simp [p₁]
  have hp2 : p₂ = (0 : ZMod 2) • e₀ + (1 : ZMod 2) • e₁ + (0 : ZMod 2) • e₂ := by simp [p₂]
  have hp3 : p₃ = (1 : ZMod 2) • e₀ + (1 : ZMod 2) • e₁ + (0 : ZMod 2) • e₂ := by simp [p₃]
  have hp4 : p₄ = (0 : ZMod 2) • e₀ + (0 : ZMod 2) • e₁ + (1 : ZMod 2) • e₂ := by simp [p₄]
  have hp5 : p₅ = (1 : ZMod 2) • e₀ + (0 : ZMod 2) • e₁ + (1 : ZMod 2) • e₂ := by simp [p₅]
  have hp6 : p₆ = (0 : ZMod 2) • e₀ + (1 : ZMod 2) • e₁ + (1 : ZMod 2) • e₂ := by simp [p₆]
  have h01 := hne hp0 hp1 (by decide); have h02 := hne hp0 hp2 (by decide)
  have h03 := hne hp0 hp3 (by decide); have h04 := hne hp0 hp4 (by decide)
  have h05 := hne hp0 hp5 (by decide); have h06 := hne hp0 hp6 (by decide)
  have h12 := hne hp1 hp2 (by decide); have h13 := hne hp1 hp3 (by decide)
  have h14 := hne hp1 hp4 (by decide); have h15 := hne hp1 hp5 (by decide)
  have h16 := hne hp1 hp6 (by decide); have h23 := hne hp2 hp3 (by decide)
  have h24 := hne hp2 hp4 (by decide); have h25 := hne hp2 hp5 (by decide)
  have h35 := hne hp3 hp5 (by decide); have h45 := hne hp4 hp5 (by decide)
  have hsk (u v : Fin d → ZMod 2) : S v u = -S u v := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hskew u) v
  have hsq {u v : Fin d → ZMod 2} (huv : u ≠ v) : S u v ^ 2 = 1 := by
    rcases hoff u v huv with h | h <;> norm_num [h]
  have hnz {u v : Fin d → ZMod 2} (huv : u ≠ v) : S u v ≠ 0 := by
    rcases hoff u v huv with h | h <;> norm_num [h]
  have hadd1 : p₀ + p₁ = p₁ ∧ p₂ + p₁ = p₃ ∧ p₄ + p₁ = p₅ ∧ p₁ + p₁ = p₀ :=
    ⟨zero_add _, add_comm e₁ e₀, add_comm e₂ e₀, h2 e₀⟩
  have hadd2 : p₀ + p₂ = p₂ ∧ p₁ + p₂ = p₃ ∧ p₂ + p₂ = p₀ := ⟨zero_add _, rfl, h2 e₁⟩
  have hadd4 : p₀ + p₄ = p₄ ∧ p₁ + p₄ = p₅ ∧ p₄ + p₄ = p₀ ∧ p₆ + p₄ = p₂ :=
    ⟨zero_add _, rfl, h2 e₂, by simp only [p₆, p₄, p₂, add_assoc, h2 e₂, add_zero]⟩
  have hadd3 : p₀ + p₃ = p₃ ∧ p₁ + p₃ = p₂ ∧ p₆ + p₃ = p₅ :=
    ⟨zero_add _, by calc e₀ + (e₀ + e₁) = (e₀ + e₀) + e₁ := (add_assoc _ _ _).symm
        _ = e₁ := by rw [h2 e₀, zero_add],
      by calc (e₁ + e₂) + (e₀ + e₁) = e₀ + ((e₁ + e₁) + e₂) := by abel
        _ = e₀ + e₂ := by rw [h2 e₁, zero_add]⟩
  have eq1 := hinv p₁ p₀ p₂ p₄ h02 h24 h04.symm
  rw [hadd1.1, hadd1.2.1, hadd1.2.2.1, hsk p₀ p₄, hsk p₁ p₅] at eq1
  have eq2 := hinv p₁ p₀ p₁ p₂ h01 h12 h02.symm
  rw [hadd1.1, hadd1.2.2.2, hadd1.2.1, hsk p₀ p₂, hsk p₀ p₁, hsk p₁ p₃] at eq2
  have eq3 := hinv p₂ p₀ p₁ p₂ h01 h12 h02.symm
  rw [hadd2.1, hadd2.2.1, hadd2.2.2, hsk p₀ p₂, hsk p₀ p₃] at eq3
  have eq4 := hinv p₄ p₀ p₁ p₄ h01 h14 h04.symm
  rw [hadd4.1, hadd4.2.1, hadd4.2.2.1, hsk p₀ p₄, hsk p₀ p₅] at eq4
  have eq5 := hinv p₁ p₀ p₁ p₄ h01 h14 h04.symm
  rw [hadd1.1, hadd1.2.2.2, hadd1.2.2.1, hsk p₀ p₄, hsk p₀ p₁, hsk p₁ p₅] at eq5
  have eq6 := hinv p₃ p₀ p₁ p₆ h01 h16 h06.symm
  rw [hadd3.1, hadd3.2.1, hadd3.2.2, hsk p₀ p₆, hsk p₂ p₃, hsk p₃ p₅] at eq6
  have eq7 := hinv p₄ p₀ p₁ p₆ h01 h16 h06.symm
  rw [hadd4.1, hadd4.2.1, hadd4.2.2.2, hsk p₀ p₆, hsk p₂ p₅] at eq7
  have hprod :
      (S p₁ p₃ * S p₃ p₅ * -S p₁ p₅) * (-S p₀ p₁ * S p₀ p₃ * -S p₁ p₃) *
      (S p₂ p₃ * -S p₀ p₃ * S p₀ p₂) * (S p₄ p₅ * -S p₀ p₅ * S p₀ p₄) *
      (-S p₀ p₁ * S p₀ p₅ * -S p₁ p₅) * (-S p₂ p₃ * S p₂ p₅ * -S p₃ p₅) *
      (S p₄ p₅ * -S p₂ p₅ * S p₂ p₄) =
      (S p₀ p₂ * S p₂ p₄ * -S p₀ p₄) * (S p₀ p₁ * S p₁ p₂ * -S p₀ p₂) *
      (S p₀ p₁ * S p₁ p₂ * -S p₀ p₂) * (S p₀ p₁ * S p₁ p₄ * -S p₀ p₄) *
      (S p₀ p₁ * S p₁ p₄ * -S p₀ p₄) * (S p₀ p₁ * S p₁ p₆ * -S p₀ p₆) *
      (S p₀ p₁ * S p₁ p₆ * -S p₀ p₆) := by rw [eq1, eq2, eq3, eq4, eq5, eq6, eq7]
  have hsimp : (S p₀ p₂ * S p₂ p₄ * S p₀ p₄) * (S p₀ p₁ ^ 2 * S p₀ p₃ ^ 2 * S p₀ p₅ ^ 2 *
        S p₁ p₃ ^ 2 * S p₁ p₅ ^ 2 * S p₂ p₃ ^ 2 * S p₂ p₅ ^ 2 * S p₃ p₅ ^ 2 * S p₄ p₅ ^ 2) =
      -(S p₀ p₂ * S p₂ p₄ * S p₀ p₄) * ((S p₀ p₁ ^ 2) ^ 3 * S p₀ p₂ ^ 2 * S p₀ p₄ ^ 2 *
        S p₀ p₆ ^ 2 * S p₁ p₂ ^ 2 * S p₁ p₄ ^ 2 * S p₁ p₆ ^ 2) := by linear_combination hprod
  rw [hsq h01, hsq h02, hsq h03, hsq h04, hsq h05, hsq h06, hsq h12, hsq h13, hsq h14, hsq h15,
    hsq h16, hsq h23, hsq h25, hsq h35, hsq h45] at hsimp
  exact mul_ne_zero (mul_ne_zero (hnz h02) (hnz h24)) (hnz h04)
    ((mul_eq_zero.mp (by linarith : 2 * (S p₀ p₂ * S p₂ p₄ * S p₀ p₄) = 0)).resolve_left
      (by norm_num))

/-- **Elementary-abelian-2 ETF translation obstruction (`d ≥ 3`)**: a complex ETF switching to a
purely imaginary skew-conference Gram matrix on `Fin d → ZMod 2` (`3 ≤ d`) cannot admit the full
elementary-abelian translation group inside `lineSymmetryGroup Φ`. -/
theorem IsETF.not_isTranslationInvariant_zmod_two_of_purelyImagGramMatrix {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J ℂ} {A b a : ℝ} {S : Matrix J J ℝ} {d : ℕ}
    (hΦ : IsETF Φ A b a) (ha : 0 < a) (hsw : IsSwitchingEquivalent Φ Ψ)
    (hS : IsSkewConferenceMatrix S) (hG : Ψᴴ * Ψ = purelyImagGramMatrix b a S)
    (hd : 3 ≤ d) (e : J ≃ (Fin d → ZMod 2)) :
    ¬ ∀ v : Fin d → ZMod 2,
      (e.trans ((Equiv.addLeft v).trans e.symm)) ∈ lineSymmetryGroup Φ := by
  intro htrans
  let S' : Matrix (Fin d → ZMod 2) (Fin d → ZMod 2) ℝ := S.submatrix e.symm e.symm
  refine not_forall_addLeft_tripleSign_invariant_zmod_two hd S'
    (by ext x y; simpa [S', Matrix.transpose_apply] using
      congrFun (congrFun hS.1 (e.symm x)) (e.symm y))
    (fun x y hxy ↦ hS.2.2.1 (e.symm x) (e.symm y) (e.symm.injective.ne hxy)) ?_
  intro v x y z hxy hyz hzx
  let σ : Equiv.Perm J := e.trans ((Equiv.addLeft v).trans e.symm)
  have hσ_app (u : Fin d → ZMod 2) : σ (e.symm u) = e.symm (u + v) := by simp [σ, add_comm]
  have htp := (hΦ.mem_lineSymmetryGroup_iff.mp (htrans v)) (e.symm x) (e.symm y) (e.symm z)
    (e.symm.injective.ne hxy) (e.symm.injective.ne hyz) (e.symm.injective.ne hzx)
  rw [hsw.tripleProduct_eq, hsw.tripleProduct_eq, hσ_app x, hσ_app y, hσ_app z,
    tripleProduct_purelyImag hG (e.symm.injective.ne hxy) (e.symm.injective.ne hyz)
      (e.symm.injective.ne hzx),
    tripleProduct_purelyImag hG (e.symm.injective.ne (by simpa using hxy))
      (e.symm.injective.ne (by simpa using hyz))
      (e.symm.injective.ne (by simpa using hzx))] at htp
  have ha_ne : ((a : ℂ) * Complex.I) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (mul_ne_zero (by exact_mod_cast ha.ne') Complex.I_ne_zero)
  exact_mod_cast mul_left_cancel₀ ha_ne htp.symm

end OddStabilizerAndObstruction

/-! ### `PSL(2, F)` skew-conference rigidity -/

section PSLRigidity

private lemma natCard_pslTwo_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) * 2 =
      Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  classical
  set q := Fintype.card F
  have hq3 : 3 ≤ q := by omega
  have hSL : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q - 1) * (q + 1) := by
    rw [Matrix.card_SL_field 2, Fin.prod_univ_two]
    have hq1_pos : 0 < q - 1 := by omega
    have h1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      have : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
      zify [this, show 1 ≤ q by omega]; ring
    have h2 : q ^ 2 - q = q * (q - 1) := by
      have : q ≤ q ^ 2 := by nlinarith
      zify [this, show 1 ≤ q by omega]; ring
    change (q ^ 2 - q ^ 0) * (q ^ 2 - q ^ 1) / (q - 1) = q * (q - 1) * (q + 1)
    have hnum : (q ^ 2 - q ^ 0) * (q ^ 2 - q ^ 1) = (q * (q - 1) * (q + 1)) * (q - 1) := by
      simp only [pow_zero, pow_one, h1, h2]; ring
    rw [hnum, Nat.mul_div_cancel _ hq1_pos]
  have hchar2 : ringChar F ≠ 2 := FiniteField.ringChar_ne_two_of_card_mod_four_eq_three hq
  have hne1 : (-1 : F) ≠ 1 := by
    intro h
    have h20 : (2 : F) = 0 := by linear_combination -h
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h20)
    have hprime : Nat.Prime (ringChar F) :=
      (FiniteField.card (K := F) (ringChar F)).choose_spec.1
    exact hchar2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd)
  have hZ : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) = 2 := by
    let e : Bool ≃ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
      { toFun := fun b ↦ if b then ⟨1, Subgroup.one_mem _⟩ else ⟨-1, Subgroup.mem_center_iff.mpr
          fun g ↦ by rw [neg_one_mul, mul_neg_one]⟩
        invFun := fun z ↦ decide (z.val = 1)
        left_inv := fun b ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
            intro h; exact hne1 (by simpa using congrFun (congrFun (congrArg Subtype.val h) 0) 0)
          · simp
        right_inv := fun z ↦ by
          obtain ⟨r, hr, hmat⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp z.property
          have hr2 : r * r = 1 := by simpa [Fintype.card_fin, sq] using hr
          rcases mul_self_eq_one_iff.mp hr2 with rfl | rfl
          · have hz1 : z.val = 1 := Subtype.ext (by rw [← hmat]; simp)
            apply Subtype.ext; simp [hz1]
          · have hzm1 : z.val = -1 := Subtype.ext (by
              rw [← hmat]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply])
            have hne : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 := fun h1 ↦ hne1 (by
              simpa using congrFun (congrFun (congrArg Subtype.val h1) 0) 0)
            apply Subtype.ext; simp [hzm1, hne] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hidx := (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)).index_mul_card
  rw [hZ, hSL] at hidx; exact hidx

private lemma pslTwo_stabilizer_eq_borel_of_conj {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 3)
    {H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)}
    (hHcard : Nat.card H * (Fintype.card F + 1) =
      Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      ∀ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
        x ∈ H.map (MulAut.conj g).toMonoidHom ↔ pslTwoMobiusHom F x none = none := by
  classical
  set q := Fintype.card F
  have hq3 : 3 ≤ q := by omega
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F
  let B : Subgroup G :=
    { carrier := {x : G | pslTwoMobiusHom F x none = none}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change pslTwoMobiusHom F (x * y) none = none
        rw [map_mul, Equiv.Perm.mul_apply]; exact hy.symm ▸ hx
      inv_mem' := fun {x} hx ↦ by
        change pslTwoMobiusHom F x⁻¹ none = none
        rw [map_inv]
        exact (pslTwoMobiusHom F x).injective (by simpa using hx.symm) }
  let slU (t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => t | 1, 0 => 0 | 1, 1 => 1,
      by simp [Matrix.det_fin_two]⟩
  let uHom : Multiplicative F →* G :=
    { toFun := fun t ↦ (slU (Multiplicative.toAdd t) : G)
      map_one' := by
        change (slU 0 : G) = 1
        rw [← QuotientGroup.mk_one]; congr 1; apply Subtype.ext
        ext i j; fin_cases i <;> fin_cases j <;> simp [slU]
      map_mul' := fun t₁ t₂ ↦ by
        change (slU (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂) : G) = _
        rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext
        change (slU _).val = (slU _).val * (slU _).val
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [slU, Matrix.mul_apply, Fin.sum_univ_two, add_comm] }
  have huHom_app (t x : F) :
      pslTwoMobiusHom F (uHom (Multiplicative.ofAdd t)) (some x) = some (x + t) := by
    change pslTwoMobiusHom F (QuotientGroup.mk (slU t)) (some x) = some (x + t)
    rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [slU, add_comm]
  have huHom_none (t : F) : pslTwoMobiusHom F (uHom (Multiplicative.ofAdd t)) none = none := by
    change pslTwoMobiusHom F (QuotientGroup.mk (slU t)) none = none
    rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [slU]
  have huHom_inj : Function.Injective uHom := fun t₁ t₂ h ↦ by
    have h0 := DFunLike.congr_fun (congrArg (pslTwoMobiusHom F) h) (some 0)
    have h1 := huHom_app (Multiplicative.toAdd t₁) 0
    have h2 := huHom_app (Multiplicative.toAdd t₂) 0
    rw [ofAdd_toAdd] at h1 h2
    rw [h1, h2, zero_add, zero_add, Option.some.injEq] at h0
    exact Multiplicative.toAdd.injective h0
  let U : Subgroup G := uHom.range
  have hUcard : Nat.card U = q := by
    have he : Multiplicative F ≃ U := (MulEquiv.ofBijective uHom.rangeRestrict
      ⟨fun a b h ↦ huHom_inj (congrArg Subtype.val h), uHom.rangeRestrict_surjective⟩).toEquiv
    rw [← Nat.card_congr he, Nat.card_eq_fintype_card,
      Fintype.card_of_bijective Multiplicative.toAdd.bijective]
  have hU_le_B : U ≤ B := by rintro _ ⟨t, rfl⟩; exact huHom_none (Multiplicative.toAdd t)
  have hGcard2 := natCard_pslTwo_of_card_mod_four_eq_three hq
  have hGcard : Nat.card G = q * (q - 1) / 2 * (q + 1) := by
    have heven : 2 ∣ q * (q - 1) := dvd_mul_of_dvd_right ⟨(q - 1) / 2, by omega⟩ q
    have hmul : q * (q - 1) / 2 * (q + 1) * 2 = q * (q - 1) * (q + 1) := by
      calc q * (q - 1) / 2 * (q + 1) * 2 = q * (q - 1) / 2 * 2 * (q + 1) := by ring
        _ = q * (q - 1) * (q + 1) := by rw [Nat.div_mul_cancel heven]
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) (hGcard2.trans hmul.symm)
  have hHcard_eq : Nat.card H = q * (q - 1) / 2 :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1) (hHcard.trans hGcard)
  let _ : MulAction G (Option F) := MulAction.compHom (Option F) (pslTwoMobiusHom F)
  have hBcard : Nat.card B = q * (q - 1) / 2 := by
    have htrans : ∀ u : Option F, ∃ g : G, pslTwoMobiusHom F g none = u := fun u ↦ by
      cases u with
      | none => exact ⟨1, by simp⟩
      | some x =>
        let m : Matrix.SpecialLinearGroup (Fin 2) F :=
          ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => x | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0,
            by simp [Matrix.det_fin_two]⟩
        refine ⟨(m : G), ?_⟩
        rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [m]
    have horb : Nat.card (MulAction.orbit G (none : Option F)) = q + 1 := by
      have huniv : MulAction.orbit G (none : Option F) = Set.univ := by
        ext u; simp only [Set.mem_univ, iff_true]
        obtain ⟨g, hg⟩ := htrans u; exact ⟨g, hg⟩
      rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_option]
    have hst : MulAction.stabilizer G (none : Option F) = B := rfl
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (none : Option F)
    simp only [← Nat.card_eq_fintype_card, horb, hst] at hos
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) (hos.trans (by rw [hGcard]; ring))
  obtain ⟨n, hp, hq_pow⟩ := FiniteField.card (K := F) (ringChar F)
  set p := ringChar F
  have : Fact p.Prime := ⟨hp⟩
  have hq_pow' : q = p ^ (n : ℕ) := hq_pow
  have hq_dvd_H : q ∣ Nat.card H := by
    rw [hHcard_eq]; refine ⟨(q - 1) / 2, ?_⟩
    rw [Nat.mul_div_assoc q ⟨(q - 1) / 2, by omega⟩]
  have hU_sylow : IsPGroup p U := IsPGroup.of_card (hUcard.trans hq_pow')
  have hnotdvd_idx : ¬ p ∣ U.index := by
    intro hdvd
    have hmul : q * U.index = Nat.card G := hUcard ▸ U.card_mul_index
    have hG2 : q * (U.index * 2) = q * ((q - 1) * (q + 1)) := by
      calc q * (U.index * 2) = Nat.card G * 2 := by rw [← mul_assoc, hmul]
        _ = q * ((q - 1) * (q + 1)) := by rw [hGcard2]; ring
    have hidx2 : U.index * 2 = (q - 1) * (q + 1) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hG2
    have hpdvd : p ∣ (q - 1) * (q + 1) := hidx2 ▸ dvd_mul_of_dvd_left hdvd 2
    have hp_dvd_q : p ∣ q := hq_pow'.symm ▸ dvd_pow_self p n.pos.ne'
    rcases hp.dvd_mul.mp hpdvd with h1 | h1
    · exact hp.not_dvd_one ((by omega : q - (q - 1) = 1) ▸ Nat.dvd_sub hp_dvd_q h1)
    · exact hp.not_dvd_one ((Nat.dvd_add_right hp_dvd_q).mp h1)
  let P_U : Sylow p G := hU_sylow.toSylow hnotdvd_idx
  obtain ⟨K, hKcard⟩ := Sylow.exists_subgroup_card_pow_prime p (G := H) (hq_pow' ▸ hq_dvd_H)
  let K' : Subgroup G := K.map H.subtype
  have hK'_le_H : K' ≤ H := Subgroup.map_subtype_le K
  have hK'card : Nat.card K' = q := by
    have he : K ≃ K' := (Subgroup.equivMapOfInjective K H.subtype Subtype.coe_injective).toEquiv
    rw [← Nat.card_congr he, hKcard, ← hq_pow']
  have hK'_sylow : IsPGroup p K' := IsPGroup.of_card (hK'card.trans hq_pow')
  have hK'_idx : ¬ p ∣ K'.index := by
    have h1 := K'.card_mul_index; have h2 := U.card_mul_index
    rw [hK'card] at h1; rw [hUcard] at h2
    have heq : K'.index = U.index := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (h1.trans h2.symm)
    rwa [heq]
  let P_K : Sylow p G := hK'_sylow.toSylow hK'_idx
  obtain ⟨g, hg⟩ := (Sylow.isPretransitive_of_finite (p := p) (G := G)).exists_smul_eq P_K P_U
  refine ⟨g, ?_⟩
  let H' : Subgroup G := H.map (MulAut.conj g).toMonoidHom
  have hH'card : Nat.card H' = q * (q - 1) / 2 := by
    have he : H ≃ H' :=
      (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).toEquiv
    rw [← Nat.card_congr he, hHcard_eq]
  have hU_le_H' : U ≤ H' := by
    have hPU : (P_U : Subgroup G) = U := rfl; have hPK : (P_K : Subgroup G) = K' := rfl
    rw [← hPU, ← hg, Sylow.coe_subgroup_smul, hPK]
    rintro x ⟨y, hy, rfl⟩; exact ⟨y, hK'_le_H hy, rfl⟩
  have hH'_le_B : H' ≤ B := by
    intro h hh; change pslTwoMobiusHom F h none = none
    by_contra hne
    cases hmov : pslTwoMobiusHom F h none with
    | none => exact hne hmov
    | some x₀ =>
      have huniq_fix (g₁ : G) (u : U) (hu1 : (u : G) ≠ 1) (w : Option F)
          (hw : pslTwoMobiusHom F (g₁ * u.val * g₁⁻¹) w = w) :
          w = pslTwoMobiusHom F g₁ none := by
        obtain ⟨t, ht⟩ := u.property
        have ht0 : Multiplicative.toAdd t ≠ 0 :=
          fun h0 ↦ hu1 (by rw [← ht, show t = 1 from h0, map_one])
        let σ := pslTwoMobiusHom F g₁
        have hw' : pslTwoMobiusHom F u.val (σ⁻¹ w) = σ⁻¹ w := by
          have := congrArg (fun z ↦ σ⁻¹ z) hw
          simpa [σ, map_mul, map_inv] using this
        cases hgw : σ⁻¹ w with
        | none =>
          have := congrArg (fun z ↦ σ z) hgw
          simpa [σ] using this
        | some y =>
          rw [hgw, ← ht] at hw'
          have hyt := huHom_app (Multiplicative.toAdd t) y
          rw [ofAdd_toAdd] at hyt; rw [hyt, Option.some.injEq] at hw'
          exact (ht0 (by linear_combination hw')).elim
      let f : Option F × {t : F // t ≠ 0} → H' := fun ⟨z, t⟩ ↦
        match z with
        | none => ⟨uHom (Multiplicative.ofAdd t.val), hU_le_H' ⟨Multiplicative.ofAdd t.val, rfl⟩⟩
        | some x =>
          let u_x : G := uHom (Multiplicative.ofAdd (x - x₀))
          have hu_x : u_x ∈ H' := hU_le_H' ⟨Multiplicative.ofAdd (x - x₀), rfl⟩
          ⟨(u_x * h) * uHom (Multiplicative.ofAdd t.val) * (u_x * h)⁻¹,
            H'.mul_mem (H'.mul_mem (H'.mul_mem hu_x hh)
              (hU_le_H' ⟨Multiplicative.ofAdd t.val, rfl⟩)) (H'.inv_mem (H'.mul_mem hu_x hh))⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨z₁, t₁⟩ ⟨z₂, t₂⟩ hfeq
        have hval : (f (z₁, t₁) : G) = (f (z₂, t₂) : G) := congrArg Subtype.val hfeq
        have hfix_of (z : Option F) (t : {t : F // t ≠ 0}) :
            ∃ g₁ : G, (f (z, t) : G) = g₁ * uHom (Multiplicative.ofAdd t.val) * g₁⁻¹ ∧
              pslTwoMobiusHom F g₁ none = z := by
          cases z with
          | none => exact ⟨1, by simp [f], by simp⟩
          | some x =>
            refine ⟨uHom (Multiplicative.ofAdd (x - x₀)) * h, rfl, ?_⟩
            rw [map_mul, Equiv.Perm.mul_apply, hmov, huHom_app]; congr 1; ring
        obtain ⟨g₁, hg₁, hgz₁⟩ := hfix_of z₁ t₁; obtain ⟨g₂, hg₂, hgz₂⟩ := hfix_of z₂ t₂
        have ht₁_ne1 : uHom (Multiplicative.ofAdd t₁.val) ≠ 1 :=
          fun h1 ↦ t₁.property (huHom_inj (h1.trans (map_one uHom).symm))
        have hfix2 : pslTwoMobiusHom F (g₁ * uHom (Multiplicative.ofAdd t₁.val) * g₁⁻¹) z₂ =
            z₂ := by
          rw [← hg₁, hval, hg₂, ← hgz₂, map_mul, map_mul, map_inv]; simp [huHom_none]
        have hz_eq : z₂ = z₁ := (huniq_fix g₁ ⟨uHom (Multiplicative.ofAdd t₁.val),
          ⟨Multiplicative.ofAdd t₁.val, rfl⟩⟩ ht₁_ne1 z₂ hfix2).trans hgz₁
        subst hz_eq
        cases z₂ with
        | none => simp only [f] at hval; exact Prod.ext rfl (Subtype.ext (huHom_inj hval))
        | some x =>
          simp only [f] at hval
          exact Prod.ext rfl (Subtype.ext (huHom_inj (mul_left_cancel (mul_right_cancel hval))))
      have hle := Fintype.card_le_of_injective f hf_inj
      have hcard_dom : Fintype.card (Option F × {t : F // t ≠ 0}) = (q + 1) * (q - 1) := by
        rw [Fintype.card_prod, Fintype.card_option, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]
      rw [hcard_dom, ← Nat.card_eq_fintype_card, hH'card] at hle
      have h2 : 2 * ((q + 1) * (q - 1)) ≤ q * (q - 1) :=
        (Nat.mul_le_mul_left 2 hle).trans (Nat.mul_div_le (q * (q - 1)) 2)
      have h2' : 2 * (q + 1) ≤ q :=
        Nat.le_of_mul_le_mul_right (by linarith : 2 * (q + 1) * (q - 1) ≤ q * (q - 1)) (by omega)
      omega
  have hEq : H' = B := Subgroup.eq_of_le_of_card_ge hH'_le_B (by rw [hH'card, hBcard])
  intro x; rw [show x ∈ H.map (MulAut.conj g).toMonoidHom ↔ x ∈ H' from Iff.rfl, hEq]; rfl

/-- **standard Lean axioms `PSL(2, F)` skew-conference rigidity theorem**: if a complex ETF `Φ`
switches to a
purely imaginary skew-conference Gram matrix `purelyImagGramMatrix b a S` (`0 < a`) on a set `J`
of size `|F| + 1` (`|F| % 4 = 3`) and `lineSymmetryGroup Φ` contains a transitive subgroup
isomorphic to `PSL(2, F)`, then `Φ` switches to `paleySkewConferenceMatrix F` up to a column
bijection `e : J ≃ Option F`. -/
theorem IsETF.exists_paleySkewConference_of_pslTwo_le_lineSymmetryGroup {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Φ Ψ : Matrix I J ℂ} {A b a : ℝ} {S : Matrix J J ℝ}
    (hΦ : IsETF Φ A b a) (ha : 0 < a) (hsw : IsSwitchingEquivalent Φ Ψ)
    (hS : IsSkewConferenceMatrix S) (hG : Ψᴴ * Ψ = purelyImagGramMatrix b a S)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) (hcardJ : Fintype.card J = Fintype.card F + 1)
    {N : Subgroup (Equiv.Perm J)} (hNle : N ≤ lineSymmetryGroup Φ)
    (hNtrans : MulAction.IsPretransitive N J)
    (eN : N ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :
    ∃ (Ψ' : Matrix I J ℂ) (e : J ≃ Option F),
      IsSwitchingEquivalent Φ Ψ' ∧
      Ψ'ᴴ * Ψ' = purelyImagGramMatrix b a ((paleySkewConferenceMatrix F).submatrix e e) := by
  classical
  set q := Fintype.card F
  have hq3 : 3 ≤ q := by omega
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F
  have hneJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j₀⟩ := hneJ
  let H : Subgroup G := (MulAction.stabilizer N j₀).map eN.toMonoidHom
  have hHcard : Nat.card H * (q + 1) = Nat.card G := by
    have hH_eq : Nat.card H = Nat.card (MulAction.stabilizer N j₀) := by
      have he : MulAction.stabilizer N j₀ ≃ H :=
        (Subgroup.equivMapOfInjective (MulAction.stabilizer N j₀) eN.toMonoidHom
          eN.injective).toEquiv
      exact (Nat.card_congr he).symm
    have horb : Nat.card (MulAction.orbit N j₀) = q + 1 := by
      rw [MulAction.orbit_eq_univ N j₀, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, hcardJ]
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N j₀
    simp only [← Nat.card_eq_fintype_card, horb] at hos
    rw [hH_eq, mul_comm, hos, Nat.card_congr eN.toEquiv]
  obtain ⟨g₀, hg₀⟩ := pslTwo_stabilizer_eq_borel_of_conj hq hHcard
  let eN' : N ≃* G := eN.trans (MulAut.conj g₀)
  have hstab_iff (n : N) : n.val j₀ = j₀ ↔ pslTwoMobiusHom F (eN' n) none = none := by
    have hmem : eN' n ∈ H.map (MulAut.conj g₀).toMonoidHom ↔ n ∈ MulAction.stabilizer N j₀ := by
      simp only [H, Subgroup.mem_map, eN', MulEquiv.trans_apply, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨m, hm, rfl⟩, h⟩
        have hm' : m = n := eN.injective ((MulAut.conj g₀).injective h)
        exact hm' ▸ hm
      · intro hn; exact ⟨eN n, ⟨n, hn, rfl⟩, rfl⟩
    rw [hg₀ (eN' n)] at hmem; exact hmem.symm
  have hmob_trans (u : Option F) : ∃ g : G, pslTwoMobiusHom F g none = u := by
    cases u with
    | none => exact ⟨1, by simp⟩
    | some x =>
      let m : Matrix.SpecialLinearGroup (Fin 2) F :=
        ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => x | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0,
          by simp [Matrix.det_fin_two]⟩
      refine ⟨(m : G), ?_⟩
      rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [m]
  have hfn_well (n₁ n₂ : N) (h : n₁.val j₀ = n₂.val j₀) :
      pslTwoMobiusHom F (eN' n₁) none = pslTwoMobiusHom F (eN' n₂) none := by
    have hfix : (n₂⁻¹ * n₁).val j₀ = j₀ := by
      change n₂.val⁻¹ (n₁.val j₀) = j₀; rw [h]; exact n₂.val.symm_apply_apply j₀
    have hmob := (hstab_iff (n₂⁻¹ * n₁)).mp hfix
    rw [map_mul, map_inv, map_mul, map_inv, Equiv.Perm.mul_apply] at hmob
    have := congrArg (pslTwoMobiusHom F (eN' n₂)) hmob
    simpa using this
  let toF : J → Option F := fun j ↦
    pslTwoMobiusHom F (eN' (Classical.choose (hNtrans.exists_smul_eq j₀ j))) none
  have htoF_smul (n : N) : toF (n.val j₀) = pslTwoMobiusHom F (eN' n) none :=
    hfn_well _ n (Classical.choose_spec (hNtrans.exists_smul_eq j₀ (n.val j₀)))
  have htoF_equiv (n : N) (j : J) : toF (n.val j) = pslTwoMobiusHom F (eN' n) (toF j) := by
    obtain ⟨m, rfl⟩ := hNtrans.exists_smul_eq j₀ j
    change toF ((n * m).val j₀) = _
    rw [htoF_smul (n * m), htoF_smul m, map_mul, map_mul, Equiv.Perm.mul_apply]
  have htoF_surj : Function.Surjective toF := fun u ↦ by
    obtain ⟨g, rfl⟩ := hmob_trans u
    exact ⟨(eN'.symm g).val j₀, by rw [htoF_smul, eN'.apply_symm_apply]⟩
  let e : J ≃ Option F := Equiv.ofBijective toF
    ((Fintype.bijective_iff_surjective_and_card toF).mpr
      ⟨htoF_surj, by rw [hcardJ, Fintype.card_option]⟩)
  let S₁ : Matrix (Option F) (Option F) ℝ := S.submatrix e.symm e.symm
  let η : J → ℂ := fun j ↦ if j = e.symm none then 1 else (S (e.symm none) j : ℂ)
  have hη_norm (j : J) : ‖η j‖ = 1 := by
    by_cases hj : j = e.symm none
    · simp [η, hj]
    · simp only [η, hj, ↓reduceIte, Complex.norm_real]
      rcases hS.2.2.1 (e.symm none) j (Ne.symm hj) with h | h <;> simp [h]
  let Ψ₁ : Matrix I J ℂ := Ψ * Matrix.diagonal η
  have hsw₁ : IsSwitchingEquivalent Φ Ψ₁ := hsw.trans ⟨1, η, hη_norm, by simp [Ψ₁]⟩
  let σsign : Option F → ℝ := fun u ↦ if u = none then 1 else S (e.symm none) (e.symm u)
  have hσ_sq (u : Option F) : σsign u ^ 2 = 1 := by
    by_cases hu : u = none
    · simp [σsign, hu]
    · simp only [σsign, hu, ↓reduceIte]
      rcases hS.2.2.1 (e.symm none) (e.symm u) (e.symm.injective.ne (Ne.symm hu)) with h | h <;>
        norm_num [h]
  let S₂ : Matrix (Option F) (Option F) ℝ := Matrix.of fun u v ↦ σsign u * S₁ u v * σsign v
  have hG₁ : Ψ₁ᴴ * Ψ₁ = purelyImagGramMatrix b a (S₂.submatrix e e) := by
    ext j k
    have hinner := inner_frameCol_unitary_mul_diagonal (1 : Matrix.unitaryGroup I ℂ) Ψ η j k
    simp only [OneMemClass.coe_one, Matrix.one_mul] at hinner
    rw [← inner_frameCol_eq_conjTranspose_mul]; change ⟪frameCol Ψ₁ j, frameCol Ψ₁ k⟫_ℂ = _
    rw [hinner, inner_frameCol_eq_conjTranspose_mul, hG, purelyImagGramMatrix_apply,
      purelyImagGramMatrix_apply]
    have hη_eq (u : J) : η u = (σsign (e u) : ℂ) := by
      simp only [η, σsign]; by_cases hu : u = e.symm none
      · subst hu; simp
      · have hne : e u ≠ none := fun h ↦ hu (e.injective (h.trans (e.apply_symm_apply none).symm))
        simp [hu, hne]
    rw [hη_eq j, hη_eq k, RCLike.star_def, Complex.conj_ofReal]
    by_cases hjk : j = k
    · subst hjk
      have hSjj : S j j = 0 := hS.2.1 j
      have hS₂jj : S₂ (e j) (e j) = 0 := by simp [S₂, S₁, hSjj]
      simp only [↓reduceIte, Matrix.submatrix_apply, hSjj, hS₂jj, Complex.ofReal_zero, mul_zero,
        add_zero]
      have hsq : ((σsign (e j) : ℂ) * (σsign (e j) : ℂ)) = 1 := by
        rw [← sq]; exact_mod_cast hσ_sq (e j)
      linear_combination (b : ℂ) * hsq
    · simp only [hjk, ↓reduceIte, zero_add, Matrix.submatrix_apply, S₂, S₁, Matrix.of_apply,
        Equiv.symm_apply_apply]; push_cast; ring
  have hS₂_skew (u v : Option F) : S₂ v u = -S₂ u v := by
    have h := congrFun (congrFun hS.1 (e.symm u)) (e.symm v)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [S₂, S₁, Matrix.of_apply, Matrix.submatrix_apply, h]; ring
  have hS₂_none (x : F) : S₂ none (some x) = 1 := by
    simp only [S₂, S₁, σsign, Matrix.of_apply, Matrix.submatrix_apply, ↓reduceIte,
      Option.some_ne_none, one_mul, ← sq]
    rcases hS.2.2.1 (e.symm none) (e.symm (some x))
      (e.symm.injective.ne (Option.some_ne_none x).symm) with h | h <;> norm_num [h]
  have hS₂_some_none (x : F) : S₂ (some x) none = -1 := by rw [hS₂_skew, hS₂_none]
  have hS₂_diag (u : Option F) : S₂ u u = 0 := by simp [S₂, S₁, hS.2.1]
  have hS₂_off {u v : Option F} (huv : u ≠ v) : S₂ u v = 1 ∨ S₂ u v = -1 := by
    have h1 : S₂ u v ^ 2 = 1 := by
      simp only [S₂, S₁, Matrix.of_apply, Matrix.submatrix_apply, mul_pow, hσ_sq]
      rcases hS.2.2.1 (e.symm u) (e.symm v) (e.symm.injective.ne huv) with h | h <;> norm_num [h]
    exact sq_eq_one_iff.mp h1
  have hS₂_borel_inv (g : G) (hg : pslTwoMobiusHom F g none = none) {x y : F} (hxy : x ≠ y)
      {x' y' : F} (hx : pslTwoMobiusHom F g (some x) = some x')
      (hy : pslTwoMobiusHom F g (some y) = some y') :
      S₂ (some x') (some y') = S₂ (some x) (some y) := by
    let n : N := eN'.symm g
    have hn_mem : n.val ∈ lineSymmetryGroup Φ := hNle n.property
    have hn_act (u : Option F) : n.val (e.symm u) = e.symm (pslTwoMobiusHom F g u) := by
      apply e.injective
      change toF (n.val (e.symm u)) = toF (e.symm (pslTwoMobiusHom F g u))
      rw [htoF_equiv n (e.symm u)]
      have h1 : toF (e.symm u) = u := e.apply_symm_apply u
      have h2 : toF (e.symm (pslTwoMobiusHom F g u)) = pslTwoMobiusHom F g u :=
        e.apply_symm_apply _
      rw [h1, h2, eN'.apply_symm_apply]
    have htp := (hΦ.mem_lineSymmetryGroup_iff.mp hn_mem) (e.symm none) (e.symm (some x))
      (e.symm (some y)) (e.symm.injective.ne (Option.some_ne_none x).symm)
      (e.symm.injective.ne (fun h ↦ hxy (Option.some.inj h)))
      (e.symm.injective.ne (Option.some_ne_none y))
    rw [hsw₁.tripleProduct_eq, hsw₁.tripleProduct_eq, hn_act none, hn_act (some x),
      hn_act (some y), hg, hx, hy,
      tripleProduct_purelyImag hG₁ (e.symm.injective.ne (Option.some_ne_none x).symm)
        (e.symm.injective.ne (fun h ↦ hxy (Option.some.inj h)))
        (e.symm.injective.ne (Option.some_ne_none y)),
      tripleProduct_purelyImag hG₁ (e.symm.injective.ne (Option.some_ne_none x').symm)
        (e.symm.injective.ne (fun h ↦ hxy (Option.some.inj
          ((pslTwoMobiusHom F g).injective (hx.trans (h.trans hy.symm))))))
        (e.symm.injective.ne (Option.some_ne_none y'))] at htp
    have ha_ne : ((a : ℂ) * Complex.I) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (mul_ne_zero (by exact_mod_cast ha.ne') Complex.I_ne_zero)
    have hreal : (S₂.submatrix e e) (e.symm none) (e.symm (some x)) *
          (S₂.submatrix e e) (e.symm (some x)) (e.symm (some y)) *
          (S₂.submatrix e e) (e.symm (some y)) (e.symm none) =
        (S₂.submatrix e e) (e.symm none) (e.symm (some x')) *
          (S₂.submatrix e e) (e.symm (some x')) (e.symm (some y')) *
          (S₂.submatrix e e) (e.symm (some y')) (e.symm none) := by
      exact_mod_cast mul_left_cancel₀ ha_ne htp
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, hS₂_none, hS₂_some_none] at hreal
    linarith
  have hS₂_trans (x y : F) (hxy : x ≠ y) : S₂ (some x) (some y) = S₂ (some 0) (some (y - x)) := by
    let m : Matrix.SpecialLinearGroup (Fin 2) F :=
      ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => -x | 1, 0 => 0 | 1, 1 => 1,
        by simp [Matrix.det_fin_two]⟩
    have hm_none : pslTwoMobiusHom F (QuotientGroup.mk m) none = none := by
      rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [m]
    have hm_some (z : F) : pslTwoMobiusHom F (QuotientGroup.mk m) (some z) = some (z - x) := by
      rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [m, sub_eq_add_neg]
    exact (hS₂_borel_inv (QuotientGroup.mk m) hm_none hxy
      (by simpa [sub_self] using hm_some x) (hm_some y)).symm
  have hS₂_sq (s : F) (hs : s ≠ 0) : S₂ (some 0) (some (s * s)) = S₂ (some 0) (some 1) := by
    let m : Matrix.SpecialLinearGroup (Fin 2) F :=
      ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => s | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => s⁻¹,
        by simp [Matrix.det_fin_two, mul_inv_cancel₀ hs]⟩
    have hm_none : pslTwoMobiusHom F (QuotientGroup.mk m) none = none := by
      rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [m]
    have hm_0 : pslTwoMobiusHom F (QuotientGroup.mk m) (some 0) = some 0 := by
      rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [m, hs]
    have hm_1 : pslTwoMobiusHom F (QuotientGroup.mk m) (some 1) = some (s * s) := by
      rw [pslTwoMobiusHom_mk, slTwoMobiusHom_apply]; simp [m, hs, div_inv_eq_mul]
    exact hS₂_borel_inv (QuotientGroup.mk m) hm_none zero_ne_one hm_0 hm_1
  let ε : ℝ := S₂ (some 0) (some 1)
  have hε_pm : ε = 1 ∨ ε = -1 := hS₂_off (by simp)
  have hneg1 : quadraticChar F (-1 : F) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (FiniteField.not_isSquare_neg_one_of_card_mod_four_eq_three hq)
  have hS₂_formula (x y : F) : S₂ (some x) (some y) = ε * (quadraticChar F (y - x) : ℝ) := by
    by_cases hxy : x = y
    · subst hxy; simp [hS₂_diag]
    · rw [hS₂_trans x y hxy]
      set d := y - x
      have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      rcases quadraticChar_dichotomy hd with h1 | hm1
      · obtain ⟨s, hs⟩ := (quadraticChar_one_iff_isSquare hd).mp h1
        have hs0 : s ≠ 0 := fun h0 ↦ hd (by simp [hs, h0])
        rw [h1, Int.cast_one, mul_one, hs, hS₂_sq s hs0]
      · have hneg_sq : IsSquare (-d) := by
          rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hd),
            show -d = (-1 : F) * d by ring, map_mul, hneg1, hm1]; norm_num
        obtain ⟨s, hs⟩ := hneg_sq
        have hs0 : s ≠ 0 := fun h0 ↦ hd (neg_eq_zero.mp (by simp [hs, h0]))
        have hsd : S₂ (some 0) (some (-d)) = ε := hs ▸ hS₂_sq s hs0
        have hsym : S₂ (some 0) (some d) = -S₂ (some 0) (some (-d)) := by
          have h1 := hS₂_skew (some 0) (some (-d))
          have h2 := hS₂_trans (-d) 0 (neg_ne_zero.mpr hd)
          rw [zero_sub, neg_neg] at h2; linarith
        rw [hm1, Int.cast_neg, Int.cast_one, hsym, hsd]; ring
  rcases hε_pm with hε1 | hεm1
  · refine ⟨Ψ₁, e, hsw₁, ?_⟩
    rw [hG₁]; congr 1; ext j k; simp only [Matrix.submatrix_apply]
    cases hj : e j with
    | none => cases hk : e k with
      | none => simp [hS₂_diag]
      | some y => simp [hS₂_none]
    | some x => cases hk : e k with
      | none => simp [hS₂_some_none]
      | some y => simp [hS₂_formula, hε1]
  · let e' : J ≃ Option F := e.trans (Equiv.optionCongr (Equiv.neg F))
    refine ⟨Ψ₁, e', hsw₁, ?_⟩
    rw [hG₁]; congr 1; ext j k; simp only [Matrix.submatrix_apply, e', Equiv.trans_apply]
    cases hj : e j with
    | none => cases hk : e k with
      | none => simp [hS₂_diag]
      | some y => simp [hS₂_none]
    | some x => cases hk : e k with
      | none => simp [hS₂_some_none]
      | some y =>
        simp only [Equiv.optionCongr_apply, Option.map_some, Equiv.neg_apply,
          paleySkewConferenceMatrix_some_some, hS₂_formula, hεm1]
        rw [show -y - -x = (-1 : F) * (y - x) by ring, map_mul, hneg1]; push_cast; ring

end PSLRigidity

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Positive skew-conference witness: order-`4` Paley skew-conference matrix over `ZMod 3`. -/
theorem isSkewConferenceMatrix_paley_zmod_three :
    IsSkewConferenceMatrix (paleySkewConferenceMatrix (ZMod 3)) :=
  isSkewConferenceMatrix_paleySkewConferenceMatrix (ZMod 3) (by rw [ZMod.card 3])

/-- Negative skew-conference witness: `(1 : Matrix (Fin 4) (Fin 4) ℝ)` is not skew-conference. -/
theorem not_isSkewConferenceMatrix_one_fin_four :
    ¬ IsSkewConferenceMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rintro ⟨_, hdiag, _, _⟩; have h0 := hdiag 0; simp at h0

end Witnesses

end Matrix
