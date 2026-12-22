module

public import PaperLib.NumberTheory.FunctionField.HasseMinkowski.Local
public import PaperLib.NumberTheory.LocalField.Classification
public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import PaperLib.FieldTheory.QuadraticForm.WittPrime.LocalGlobal
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Reduction
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.LinearAlgebra.QuadraticForm.UInvariant
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Global Level, Pythagoras Number, and Siegel's Four-Square Theorem

Local–global theory of sums of squares, levels (`Ring.stufe`), Pythagoras numbers
(`Ring.pythagorasNumber`), and sum-of-squares lengths (`Ring.sumSqLength`) over algebraic number
fields in arbitrary universes and global function fields of odd characteristic.

## Main declarations

- `PaperLib.NumberField.exists_sq_sub_mul_sq_iff_forall_places`,
  `PaperLib.QuadraticForm.not_anisotropic_of_five_le_finrank_of_forall_realPlace_univ`.
- `PaperLib.Ring.stufe_padicTwo`, `PaperLib.NumberField.IsDyadicPrime`,
  `PaperLib.NumberField.IsOddDegreeDyadicPrime`,
  `PaperLib.NumberField.dyadicPrimeFinset`, `PaperLib.NumberField.dyadicOddPrimeFinset`,
  `PaperLib.NumberField.isOddDegreeDyadicPrime_iff_odd_finrank`,
  `PaperLib.NumberField.isOddDegreeDyadicPrime_iff_stufe_adicCompletion_eq_four`,
  `PaperLib.NumberField.hilbertSymbol_neg_one_neg_one_adicCompletion_eq_neg_one_iff`,
  `PaperLib.NumberField.hilbertSymbol_neg_one_neg_one_adicCompletion_eq_one_iff`,
  `PaperLib.QuadraticForm.not_anisotropic_weightedSumSquares_one_one_one_unit_of_not_isSquare`,
  `PaperLib.NumberField.not_anisotropic_weightedSumSquares_four_adicCompletion_iff_not_isSquare`.
- `PaperLib.NumberField.mem_sumSqBounded_four_iff_forall_realPlace_pos`,
  `PaperLib.NumberField.isSumSq_iff_mem_sumSqBounded_four`,
  `PaperLib.NumberField.pythagorasNumber_le_four`,
  `PaperLib.NumberField.sumSqLength_le_four_of_isSumSq`,
  `PaperLib.NumberField.stufe_mem_one_two_four_top`,
  `PaperLib.NumberField.stufe_eq_top_iff_nonempty_realPlace`,
  `PaperLib.NumberField.stufe_le_two_iff`, `PaperLib.NumberField.stufe_eq_four_iff`.
- `PaperLib.FunctionField.stufe_eq_stufe_algebraicClosure`,
  `PaperLib.FunctionField.stufe_eq_stufe_of_isIntegrallyClosedIn`,
  `PaperLib.FunctionField.stufe_eq_one_or_two`,
  `PaperLib.FunctionField.sumSqBounded_three_eq_univ`,
  `PaperLib.FunctionField.pythagorasNumber_le_three`,
  `PaperLib.FunctionField.sumSqLength_le_three`.
- `PaperLib.Ring.sumSqLength_three_rat`, `PaperLib.Ring.sumSqLength_seven_rat`,
  `PaperLib.Ring.stufe_ratFunc_zmod_five`, `PaperLib.Ring.stufe_ratFunc_zmod_three`,
  `PaperLib.Ring.pythagorasNumber_ratFunc_zmod_three_le_three`.

## References

* Przemysław Koprowski, *Solving sums of squares in global fields*, arXiv:2111.08558 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  QuadraticMap TauCeti
open scoped IntermediateField ValuativeRel WithZero

namespace PaperLib

/-! ### 1. Universe-polymorphic quadratic norm principle and Meyer's theorem -/

section GlobalHasseMinkowskiUniv

namespace NumberField

/-- **Global quadratic norm principle in Hilbert-symbol form** over any number field `K : Type*`. -/
theorem exists_sq_sub_mul_sq_iff_forall_places {K : Type*} [Field K] [NumberField K] (d a : Kˣ) :
    (∃ x y : K, (a : K) = x ^ 2 - (d : K) * y ^ 2) ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
        TauCeti.hilbertSymbol (v.unitAtFinitePlace d) (v.unitAtFinitePlace a) = 1) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w d) (TauCeti.unitAtRealPlace w a) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  open _root_.QuadraticForm in
  rw [← TauCeti.hilbertSymbol_eq_one_iff,
    TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares,
    not_anisotropic_weightedSumSquares_one_neg_neg_iff_isLocallyIsotropic,
    isLocallyIsotropic_iff]
  open _root_.QuadraticForm in
  exact and_congr
    (forall_congr' fun v ↦
      not_anisotropic_atFinitePlace_weightedSumSquares_one_neg_neg_iff_hilbertSymbol_eq_one v d a)
    (forall_congr' fun w ↦
      not_anisotropic_atRealPlace_weightedSumSquares_one_neg_neg_iff_hilbertSymbol_eq_one w d a)

end NumberField

namespace QuadraticForm

/-- **Universe-polymorphic generalized Meyer's theorem** (`finrank ≥ 5`) over `K : Type*`. -/
theorem not_anisotropic_of_five_le_finrank_of_forall_realPlace_univ {K : Type*} [Field K]
    [NumberField K] {V : Type*} [AddCommGroup V] [Module K V] (Q : _root_.QuadraticForm K V)
    (hV : 5 ≤ Module.finrank K V)
    (hreal : ∀ w : {w : InfinitePlace K // w.IsReal}, ¬ (Q.atRealPlace w).Anisotropic) :
    ¬ Q.Anisotropic := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  exact _root_.QuadraticForm.not_anisotropic_of_isLocallyIsotropic
    ((_root_.QuadraticForm.isLocallyIsotropic_iff Q).mpr
      ⟨_root_.QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank Q hV, hreal⟩)

end QuadraticForm
end GlobalHasseMinkowskiUniv

/-! ### 2. Local level over nonarchimedean local fields and `ℚ_[2]` extensions -/

section LocalStufeAndIsotropy

private lemma le_two_of_two_pow_le_four {k : ℕ} (h : ((2 ^ k : ℕ) : ℕ∞) ≤ ((4 : ℕ) : ℕ∞)) :
    k ≤ 2 := by
  have hk : 2 ^ k ≤ 4 := Nat.cast_le.mp h
  by_contra! hgt
  exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)).trans hk) (by decide)

private lemma neg_one_mem_sumSqBounded_iff_not_anisotropic_weightedSumSquares {F : Type*}
    [Field F] {n : ℕ} : (-1 : F) ∈ _root_.Ring.sumSqBounded F n ↔
      ¬ (QuadraticMap.weightedSumSquares F (fun _ : Fin (n + 1) ↦ (1 : F))).Anisotropic := by
  rw [_root_.Ring.mem_sumSqBounded_iff, not_anisotropic_iff_exists]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨Fin.cons 1 f, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩,
    fun ⟨u, hu0, hQu⟩ ↦ ?_⟩
  · rw [weightedSumSquares_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul, one_mul, ← pow_two, one_pow, ← hf]; ring
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (n + 1), u i ≠ 0 := Function.ne_iff.mp hu0
    let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 i₀
    have hQu' : ∑ j : Fin (n + 1), (u (σ j)) ^ 2 = 0 := by
      rw [Equiv.sum_comp σ fun j ↦ (u j) ^ 2]
      simpa [weightedSumSquares_apply, ← pow_two] using hQu
    rw [Fin.sum_univ_succ, Equiv.swap_apply_left] at hQu'
    refine ⟨fun j ↦ u (σ j.succ) / u i₀, mul_left_cancel₀ (pow_ne_zero 2 hi₀) ?_⟩
    have hdiv : (u i₀) ^ 2 * ∑ j : Fin n, (u (σ j.succ) / u i₀) ^ 2 =
        ∑ j : Fin n, (u (σ j.succ)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
    rw [hdiv, show ∑ j : Fin n, (u (σ j.succ)) ^ 2 = -(u i₀) ^ 2 by linear_combination hQu']; ring

private lemma stufe_localField_le_four {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Invertible (2 : L)] : _root_.Ring.stufe L ≤ 4 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, _root_.Ring.stufe_le_nat_iff (by omega),
    neg_one_mem_sumSqBounded_iff_not_anisotropic_weightedSumSquares]
  have heq : QuadraticMap.weightedSumSquares L (fun _ : Fin 5 ↦ (1 : L)) =
      presentedForm (⟨5, fun _ ↦ (1 : Lˣ)⟩ : RegularFormPresentation L) := by
    rw [presentedForm_eq_weightedSumSquares_coe]; rfl
  rw [heq]; exact TauCeti.not_anisotropic_presentedForm_five _

private lemma stufe_localField_le_two_iff_hilbertSymbol {L : Type*} [Field L] :
    _root_.Ring.stufe L ≤ 2 ↔ TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = 1 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, _root_.Ring.stufe_le_nat_iff (by omega),
    show (-1 : L) = ((-1 : Lˣ) : L) by simp,
    ← TauCeti.hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two (-1 : Lˣ)]

private lemma stufe_localField_eq_four_iff_hilbertSymbol {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Invertible (2 : L)] :
    _root_.Ring.stufe L = 4 ↔ TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = -1 := by
  have hle4 : _root_.Ring.stufe L ≤ 4 := stufe_localField_le_four
  have hle2_iff := stufe_localField_le_two_iff_hilbertSymbol (L := L)
  rcases Field.stufe_eq_top_or_exists_two_pow L with htop | ⟨k, hk⟩
  · exact absurd (htop ▸ hle4) (by simp)
  · have hk2 : k ≤ 2 := le_two_of_two_pow_le_four
      (by simpa [← hk] using (hle4 : _root_.Ring.stufe L ≤ ((4 : ℕ) : ℕ∞)))
    interval_cases k
    · have hs1 : _root_.Ring.stufe L = 1 := by simpa using hk
      rw [hs1, hle2_iff.mp (by rw [hs1]; norm_num)]; decide
    · have hs2 : _root_.Ring.stufe L = 2 := by simpa using hk
      rw [hs2, hle2_iff.mp (by rw [hs2])]; decide
    · have hs4 : _root_.Ring.stufe L = 4 := by norm_num at hk; exact hk
      have hh_ne1 : TauCeti.hilbertSymbol (-1 : Lˣ) (-1) ≠ 1 := fun hh1 ↦ by
        have := hle2_iff.mpr hh1; rw [hs4] at this; norm_num at this
      rw [hs4, Int.units_ne_iff_eq_neg.mp hh_ne1]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace Ring

/-- Over `ℚ_[2]`, the level `Ring.stufe ℚ_[2]` equals `4`. -/
theorem stufe_padicTwo : _root_.Ring.stufe ℚ_[2] = 4 := by
  let _ : Invertible (2 : ℚ_[2]) := invertibleOfNonzero two_ne_zero
  exact stufe_localField_eq_four_iff_hilbertSymbol.mpr
    TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo

end Ring

private lemma stufe_le_two_of_quadratic_localField {E₀ F₂ : Type*} [Field E₀] [ValuativeRel E₀]
    [TopologicalSpace E₀] [IsNonarchimedeanLocalField E₀] [Invertible (2 : E₀)]
    [Field F₂] [Algebra E₀ F₂] (hdeg : Module.finrank E₀ F₂ = 2) : _root_.Ring.stufe F₂ ≤ 2 := by
  have : NeZero (2 : E₀) := ⟨Invertible.ne_zero (2 : E₀)⟩
  obtain ⟨s, d, hs_not_mem, hs_sq⟩ := TauCeti.exists_sq_eq_algebraMap_units_of_finrank_eq_two hdeg
  have hd_nsq : ¬ IsSquare d := fun ⟨r, hr⟩ ↦ by
    have hr2 : s ^ 2 = (algebraMap E₀ F₂ (r : E₀)) ^ 2 := by
      rw [hs_sq, _root_.sq, ← map_mul, show (r : E₀) * r = (d : E₀) from congrArg Units.val hr.symm]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr2 with hpos | hneg
    · exact hs_not_mem ⟨r, hpos.symm⟩
    · exact hs_not_mem ⟨-(r : E₀), by rw [map_neg, hneg]⟩
  obtain ⟨v, hv⟩ := Set.mem_range.mp <| (represents_iff _ _).mp <| mem_unitValueSet.mp <|
    TauCeti.neg_mem_unitValueSet_presentedForm_three_of_not_isSquare (K := E₀) ![1, 1, 1] d
      (by simpa using hd_nsq)
  rw [presentedForm_apply, Fin.sum_univ_three] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Units.val_one, one_mul, Units.val_neg] at hv
  set a := v 0; set b := v 1; set c := v 2
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = -(d : E₀) := by simpa only [pow_two] using hv
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, _root_.Ring.stufe_le_nat_iff (by omega),
    _root_.Ring.mem_sumSqBounded_two_iff]
  by_cases hab0 : a ^ 2 + b ^ 2 = 0
  · by_cases hb0 : b = 0
    · have ha0 : a = 0 := sq_eq_zero_iff.mp (by simpa [hb0] using hab0)
      have hc2 : c ^ 2 = -(d : E₀) := by simpa [ha0, hb0] using habc
      refine ⟨s / algebraMap E₀ F₂ c, 0, ?_⟩
      rw [div_pow, hs_sq, ← map_pow, hc2, map_neg, zero_pow two_ne_zero, add_zero]
      field_simp [(map_ne_zero (algebraMap E₀ F₂)).mpr d.ne_zero]
    · have hbF : algebraMap E₀ F₂ b ≠ 0 := (map_ne_zero _).mpr hb0
      have ha2 : (algebraMap E₀ F₂ a) ^ 2 = -(algebraMap E₀ F₂ b) ^ 2 := by
        rw [← map_pow, ← map_pow, ← map_neg, show a ^ 2 = -b ^ 2 by linear_combination hab0]
      exact ⟨algebraMap E₀ F₂ a / algebraMap E₀ F₂ b, 0,
        by rw [div_pow, ha2, zero_pow two_ne_zero, add_zero]; field_simp [hbF]⟩
  · set a' := algebraMap E₀ F₂ a; set b' := algebraMap E₀ F₂ b; set c' := algebraMap E₀ F₂ c
    have habF : a' ^ 2 + b' ^ 2 ≠ 0 := by
      dsimp [a', b']; rw [← map_pow, ← map_pow, ← map_add]; exact (map_ne_zero _).mpr hab0
    have habcF : a' ^ 2 + b' ^ 2 + c' ^ 2 = -algebraMap E₀ F₂ (d : E₀) := by
      dsimp [a', b', c']; rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add, habc, map_neg]
    refine ⟨(b' * s + a' * c') / (a' ^ 2 + b' ^ 2), (-a' * s + b' * c') / (a' ^ 2 + b' ^ 2), ?_⟩
    have hnum : (b' * s + a' * c') ^ 2 + (-a' * s + b' * c') ^ 2 = -(a' ^ 2 + b' ^ 2) ^ 2 := by
      calc (b' * s + a' * c') ^ 2 + (-a' * s + b' * c') ^ 2
          = (a' ^ 2 + b' ^ 2) * (s ^ 2 + c' ^ 2) := by ring
        _ = (a' ^ 2 + b' ^ 2) * (-(a' ^ 2 + b' ^ 2)) := by
          rw [hs_sq]; congr 1; linear_combination habcF
        _ = -(a' ^ 2 + b' ^ 2) ^ 2 := by ring
    field_simp [habF]; linear_combination -hnum

private lemma stufe_le_two_of_even_finrank_padicTwo {L : Type*} [Field L] [Algebra ℚ_[2] L]
    [FiniteDimensional ℚ_[2] L] (heven : Even (Module.finrank ℚ_[2] L)) :
    _root_.Ring.stufe L ≤ 2 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[2] L
  let f := minpoly ℚ_[2] α; let M := Polynomial.SplittingField f
  have hα_int : IsIntegral ℚ_[2] α := Algebra.IsIntegral.isIntegral α
  obtain ⟨β, hβ⟩ := (Polynomial.SplittingField.splits f).exists_eval_eq_zero <|
    Polynomial.degree_ne_of_natDegree_ne <| by
      rw [Polynomial.natDegree_map]; exact (minpoly.natDegree_pos hα_int).ne'
  let eRoot : AdjoinRoot f ≃ₐ[ℚ_[2]] L :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ_[2] hα_int).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let ψ : L →ₐ[ℚ_[2]] M := (AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ_[2] M) β
    (show Polynomial.eval₂ (algebraMap ℚ_[2] M) β f = 0 by
      rwa [Polynomial.eval₂_eq_eval_map])).comp eRoot.symm.toAlgHom
  let L' : IntermediateField ℚ_[2] M := ψ.fieldRange
  rw [_root_.Ring.stufe_congr ψ.equivFieldRange.toRingEquiv]
  have : FiniteDimensional ℚ_[2] M := Polynomial.IsSplittingField.finiteDimensional M f
  have : IsGalois ℚ_[2] M :=
    IsGalois.of_separable_splitting_field (Algebra.IsSeparable.isSeparable ℚ_[2] α)
  let G := Gal(M/ℚ_[2]); let H : Subgroup G := L'.fixingSubgroup
  have hH_card : Nat.card H = Module.finrank L' M :=
    (Nat.card_congr (IntermediateField.fixingSubgroupEquiv L').toEquiv).trans
      (IsGalois.card_aut_eq_finrank L' M)
  have hH_idx : H.index = Module.finrank ℚ_[2] L :=
    (L'.finrank_eq_fixingSubgroup_index).symm.trans
      ψ.equivFieldRange.symm.toLinearEquiv.finrank_eq
  let P : Sylow 2 H := Classical.arbitrary (Sylow 2 H)
  have hP_odd : Odd P.toSubgroup.index :=
    Nat.not_even_iff_odd.mp fun hev ↦ P.not_dvd_index (even_iff_two_dvd.mp hev)
  let P₁ : Subgroup G := P.toSubgroup.map H.subtype
  have hP₁_le_H : P₁ ≤ H := Subgroup.map_subtype_le P.toSubgroup
  have hP₁_card : Nat.card P₁ = Nat.card P.toSubgroup :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hP₁_pgroup : IsPGroup 2 P₁ := P.isPGroup.map H.subtype
  obtain ⟨S, hP₁_le_S⟩ := hP₁_pgroup.exists_le_sylow
  obtain ⟨m, hSm⟩ := IsPGroup.iff_card.mp S.isPGroup
  obtain ⟨k, hPk⟩ := IsPGroup.iff_card.mp hP₁_pgroup
  have hkm : k < m := by
    by_contra! hm_le
    have hS_pos : 0 < Nat.card S.toSubgroup := by rw [hSm]; positivity
    have hP₁_pos : 0 < Nat.card P₁ := by rw [hPk]; positivity
    have hcard_eq : Nat.card P₁ = Nat.card S.toSubgroup := le_antisymm
      (Subgroup.card_le_of_le hP₁_le_S)
      (Nat.le_of_dvd hP₁_pos (by rw [hSm, hPk]; exact Nat.pow_dvd_pow 2 hm_le))
    have hPS_idx : P₁.index = S.toSubgroup.index := Nat.eq_of_mul_eq_mul_right hS_pos <| by
      have h1 := Subgroup.index_mul_card P₁
      rw [hcard_eq] at h1; exact h1.trans (Subgroup.index_mul_card S.toSubgroup).symm
    have hidx_P₁ :
        P₁.index * Nat.card P₁ = H.index * (P.toSubgroup.index * Nat.card P.toSubgroup) := by
      rw [Subgroup.index_mul_card P₁, Subgroup.index_mul_card P.toSubgroup,
        Subgroup.index_mul_card H]
    rw [hP₁_card] at hidx_P₁ hP₁_pos
    have hP₁_idx_eq : P₁.index = H.index * P.toSubgroup.index :=
      Nat.eq_of_mul_eq_mul_right hP₁_pos (by linear_combination hidx_P₁)
    rw [hPS_idx, hH_idx] at hP₁_idx_eq
    exact S.not_dvd_index (hP₁_idx_eq ▸ dvd_mul_of_dvd_left (even_iff_two_dvd.mp heven) _)
  obtain ⟨M₁, hM₁_card, hP₁_le_M₁, hM₁_le_S⟩ :=
    Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two (n := m - 1)
      (by rw [hPk]; exact Nat.pow_dvd_pow 2 (by omega))
      (by rw [hSm]; exact Nat.pow_dvd_pow 2 (by omega)) hP₁_le_S
  let E₀ : IntermediateField ℚ_[2] M := IntermediateField.fixedField S.toSubgroup
  let F₂ : IntermediateField ℚ_[2] M := IntermediateField.fixedField M₁
  let E₁ : IntermediateField ℚ_[2] M := IntermediateField.fixedField P₁
  have hE₀_le_F₂ : E₀ ≤ F₂ := IntermediateField.fixedField_antitone hM₁_le_S
  have hF₂_le_E₁ : F₂ ≤ E₁ := IntermediateField.fixedField_antitone hP₁_le_M₁
  have hL'_le_E₁ : L' ≤ E₁ :=
    (IsGalois.fixedField_fixingSubgroup L') ▸ IntermediateField.fixedField_antitone hP₁_le_H
  let _ : Algebra E₀ F₂ := (IntermediateField.inclusion hE₀_le_F₂).toRingHom.toAlgebra
  have _ : IsScalarTower E₀ F₂ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra L' E₁ := (IntermediateField.inclusion hL'_le_E₁).toRingHom.toAlgebra
  have _ : IsScalarTower L' E₁ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hdeg_F₂_E₀ : Module.finrank E₀ F₂ = 2 := by
    have hmul := Module.finrank_mul_finrank (↥E₀) (↥F₂) M
    rw [IntermediateField.finrank_fixedField_eq_card S.toSubgroup,
      IntermediateField.finrank_fixedField_eq_card M₁, hSm, hM₁_card,
      show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ']; congr 1; omega] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hdeg_E₁_L' : Odd (Module.finrank L' E₁) := by
    have hmul := Module.finrank_mul_finrank (↥L') (↥E₁) M
    have hH_eq := Subgroup.index_mul_card P.toSubgroup
    rw [← hH_card, IntermediateField.finrank_fixedField_eq_card P₁, hP₁_card] at hmul
    have hP_pos : 0 < Nat.card P.toSubgroup := by rw [← hP₁_card, hPk]; positivity
    rwa [Nat.eq_of_mul_eq_mul_right hP_pos (hmul.trans hH_eq.symm)]
  obtain ⟨vE₀, tE₀, hLF_E₀, ⟨hcz_E₀⟩, -, -⟩ :=
    TauCeti.mixed_char_realization_of_finiteExtension 2 E₀
  let _ := vE₀; let _ := tE₀; let _ := hLF_E₀; let _ := hcz_E₀
  let _ : Invertible (2 : E₀) := invertibleOfNonzero two_ne_zero
  have : FiniteDimensional L' E₁ := Module.finite_of_finrank_pos hdeg_E₁_L'.pos
  rw [← Field.stufe_eq_of_odd_finrank hdeg_E₁_L']
  exact (_root_.Ring.stufe_le_of_ringHom (IntermediateField.inclusion hF₂_le_E₁).toRingHom).trans
    (stufe_le_two_of_quadratic_localField hdeg_F₂_E₀)

namespace QuadraticForm

/-- Over any nonarchimedean local field `L` with `Invertible (2 : L)`, if `b : Lˣ` is not a square
then `⟨1, 1, 1, b⟩` is isotropic over `L`. -/
theorem not_anisotropic_weightedSumSquares_one_one_one_unit_of_not_isSquare {L : Type*}
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Invertible (2 : L)] {b : Lˣ} (hb : ¬ IsSquare b) :
    ¬ (QuadraticMap.weightedSumSquares L ![1, 1, 1, (b : L)]).Anisotropic := by
  have heq : QuadraticMap.weightedSumSquares L ![1, 1, 1, (b : L)] =
      presentedForm ⟨4, ![1, 1, 1, b]⟩ := by
    rw [presentedForm_eq_weightedSumSquares_coe]; congr 1; ext i; fin_cases i <;> simp
  rw [heq]
  exact TauCeti.not_anisotropic_presentedForm_four_of_not_isSquare ![1, 1, 1, b] (by simpa using hb)

/-- Over any nonarchimedean local field `L` with `Invertible (2 : L)` and `b : Lˣ`, `⟨1, 1, 1, b⟩`
is isotropic over `L` iff `¬ IsSquare b ∨ (-1, -1)_L = 1`. -/
theorem not_anisotropic_weightedSumSquares_one_one_one_unit_iff {L : Type*}
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Invertible (2 : L)] (b : Lˣ) :
    ¬ (QuadraticMap.weightedSumSquares L ![1, 1, 1, (b : L)]).Anisotropic ↔
      ¬ IsSquare b ∨ TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = 1 := by
  by_cases hb : IsSquare b
  · have heq : QuadraticMap.weightedSumSquares L ![1, 1, 1, (b : L)] =
        presentedForm ⟨4, ![1, 1, 1, b]⟩ := by
      rw [presentedForm_eq_weightedSumSquares_coe]; congr 1; ext i; fin_cases i <;> simp
    rw [heq, TauCeti.not_anisotropic_presentedForm_four_iff_of_isSquare ![1, 1, 1, b]
      (by simpa using hb)]; simp [hb, eq_comm]
  · simp [hb, not_anisotropic_weightedSumSquares_one_one_one_unit_of_not_isSquare hb]

end QuadraticForm
end LocalStufeAndIsotropy

/-! ### 3. Dyadic primes and odd-degree dyadic primes of a number field -/

namespace NumberField

section DyadicPrimeDefs
variable {K : Type*} [Field K]

/-- A finite prime `v` of a field `K` is *dyadic* if `(2 : 𝓞 K) ∈ v.asIdeal`. -/
@[expose] def IsDyadicPrime (v : HeightOneSpectrum (𝓞 K)) : Prop := (2 : 𝓞 K) ∈ v.asIdeal

/-- Definitional expansion of `PaperLib.NumberField.IsDyadicPrime`. -/
theorem isDyadicPrime_def (v : HeightOneSpectrum (𝓞 K)) :
    IsDyadicPrime v = ((2 : 𝓞 K) ∈ v.asIdeal) := rfl

@[simp, grind =] theorem isDyadicPrime_iff {v : HeightOneSpectrum (𝓞 K)} :
    IsDyadicPrime v ↔ (2 : 𝓞 K) ∈ v.asIdeal := Iff.rfl

/-- A finite prime `v` of a field `K` is an *odd-degree dyadic prime* if it is dyadic and both
`v.asIdeal.ramificationIdx ℤ` and `v.asIdeal.inertiaDeg ℤ` are odd. -/
@[expose] def IsOddDegreeDyadicPrime (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  IsDyadicPrime v ∧ Odd (v.asIdeal.ramificationIdx ℤ) ∧ Odd (v.asIdeal.inertiaDeg ℤ)

/-- Definitional expansion of `PaperLib.NumberField.IsOddDegreeDyadicPrime`. -/
theorem isOddDegreeDyadicPrime_def (v : HeightOneSpectrum (𝓞 K)) :
    IsOddDegreeDyadicPrime v =
      (IsDyadicPrime v ∧ Odd (v.asIdeal.ramificationIdx ℤ) ∧ Odd (v.asIdeal.inertiaDeg ℤ)) := rfl

@[grind =] theorem isOddDegreeDyadicPrime_iff {v : HeightOneSpectrum (𝓞 K)} :
    IsOddDegreeDyadicPrime v ↔
      IsDyadicPrime v ∧ Odd (v.asIdeal.ramificationIdx ℤ) ∧ Odd (v.asIdeal.inertiaDeg ℤ) :=
  Iff.rfl

/-- Every odd-degree dyadic prime is dyadic. -/
theorem IsOddDegreeDyadicPrime.isDyadicPrime {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsOddDegreeDyadicPrime v) : IsDyadicPrime v := hv.1

/-- Every dyadic prime `v` of `𝓞 K` lies over `Ideal.span {(2 : ℤ)}`. -/
theorem IsDyadicPrime.liesOver_span_two {v : HeightOneSpectrum (𝓞 K)} (hv : IsDyadicPrime v) :
    v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
  have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  have hprime : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hle : Ideal.span {(2 : ℤ)} ≤ v.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_ofNat]; exact hv
  exact ⟨hmax.eq_of_le hprime.ne_top hle⟩

end DyadicPrimeDefs

section DyadicPrimes
variable {K : Type*} [Field K] [NumberField K]

/-- Every height-one prime of `𝓞 K` has finite residue field, supplying
`IsNonarchimedeanLocalField (v.adicCompletion K)`. -/
local instance instFiniteQuotientHeightOneSpectrum (v : HeightOneSpectrum (𝓞 K)) :
    Finite (𝓞 K ⧸ v.asIdeal) := _root_.Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private instance instCharZeroAdicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective

/-- `IsDyadicPrime v` holds if and only if `v.valuation K 2 < 1`. -/
theorem isDyadicPrime_iff_valuation_two_lt_one (v : HeightOneSpectrum (𝓞 K)) :
    IsDyadicPrime v ↔ v.valuation K 2 < 1 := by
  have h2 : (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) := (map_ofNat (algebraMap (𝓞 K) K) 2).symm
  rw [h2, v.valuation_lt_one_iff_mem (2 : 𝓞 K), isDyadicPrime_iff]

/-- `¬ IsDyadicPrime v` holds if and only if `2` is a unit in `𝒪[v.adicCompletion K]`. -/
theorem not_isDyadicPrime_iff_isUnit_two (v : HeightOneSpectrum (𝓞 K)) :
    ¬ IsDyadicPrime v ↔ IsUnit (2 : 𝒪[v.adicCompletion K]) :=
  (v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).symm

/-- At a dyadic prime `v`, `v.asIdeal.ramificationIdx ℤ` equals the local normalized valuation
`TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero`. -/
theorem IsDyadicPrime.ramificationIdx_int_eq_natCastValuation {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsDyadicPrime v) :
    v.asIdeal.ramificationIdx ℤ = TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero := by
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := hv.liesOver_span_two
  have hmap : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {((2 : ℕ) : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]; simp
  have hne : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap, ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr (by decide)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(2 : ℤ)}) v.asIdeal hne,
    hmap, v.natCastValuation_completion_eq_multiplicity_span 2 two_ne_zero]

/-- At a dyadic prime `v`, `TauCeti.residueChar (v.adicCompletion K)` equals `2`. -/
theorem IsDyadicPrime.residueChar_eq_two {v : HeightOneSpectrum (𝓞 K)} (hv : IsDyadicPrime v) :
    TauCeti.residueChar (v.adicCompletion K) = 2 :=
  (Nat.prime_dvd_prime_iff_eq (TauCeti.prime_residueChar (v.adicCompletion K)) Nat.prime_two).mp
    ((v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := 2)).mpr hv)

/-- At a dyadic prime `v`, `v.asIdeal.inertiaDeg ℤ` equals
`TauCeti.absoluteInertiaDegree (v.adicCompletion K)`. -/
theorem IsDyadicPrime.inertiaDeg_int_eq_absoluteInertiaDegree {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsDyadicPrime v) :
    v.asIdeal.inertiaDeg ℤ = TauCeti.absoluteInertiaDegree (v.adicCompletion K) := by
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := hv.liesOver_span_two
  have _ : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  let _ : Field (ℤ ⧸ Ideal.span {(2 : ℤ)}) := Ideal.Quotient.field (Ideal.span {(2 : ℤ)})
  have hcard_z2 : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 := by
    simpa [Nat.card_zmod] using Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv
  have hcard1 : Nat.card (𝓞 K ⧸ v.asIdeal) = 2 ^ v.asIdeal.inertiaDeg ℤ := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(2 : ℤ)}) v.asIdeal, ← hcard_z2]
    exact Module.natCard_eq_pow_finrank
  have hcard2 : Nat.card (𝓞 K ⧸ v.asIdeal) =
      2 ^ TauCeti.absoluteInertiaDegree (v.adicCompletion K) := by
    rw [Nat.card_congr (v.residueFieldEquivAdicCompletion (K := K)).toEquiv,
      TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree (v.adicCompletion K),
      hv.residueChar_eq_two]
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) (hcard1.symm.trans hcard2)

/-- Canonical `FinitePadicExtension (v.adicCompletion K) 2` attached to a dyadic prime `v`. -/
@[instance_reducible]
noncomputable def IsDyadicPrime.finitePadicExtension {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsDyadicPrime v) : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 :=
    hv.residueChar_eq_two ▸ TauCeti.charP_residueField_residueChar (v.adicCompletion K)
  exact TauCeti.finitePadicExtensionOfCharZero (v.adicCompletion K) 2

/-- At a dyadic prime `v`, `[v.adicCompletion K : ℚ_[2]] = e(v / 2) * f(v / 2)`. -/
theorem IsDyadicPrime.finrank_adicCompletion_over_padicTwo {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsDyadicPrime v) :
    let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 := hv.finitePadicExtension
    Module.finrank ℚ_[2] (v.adicCompletion K) =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 :=
    hv.residueChar_eq_two ▸ TauCeti.charP_residueField_residueChar (v.adicCompletion K)
  dsimp only
  have heq := TauCeti.finrank_over_padic_eq (v.adicCompletion K) 2; dsimp only at heq
  rw [Subsingleton.elim hv.finitePadicExtension
    (TauCeti.finitePadicExtensionOfCharZero (v.adicCompletion K) 2)]
  exact heq.trans (congrArg₂ (· * ·) hv.ramificationIdx_int_eq_natCastValuation.symm
    hv.inertiaDeg_int_eq_absoluteInertiaDegree.symm)

variable (K) in
private theorem finite_setOf_isDyadicPrime :
    {v : HeightOneSpectrum (𝓞 K) | IsDyadicPrime v}.Finite :=
  (HeightOneSpectrum.finite_setOfPred_valuation_ne_one (two_ne_zero' K)).subset fun v hv ↦
    ne_of_lt ((isDyadicPrime_iff_valuation_two_lt_one v).mp hv)

variable (K) in
private theorem finite_setOf_isOddDegreeDyadicPrime :
    {v : HeightOneSpectrum (𝓞 K) | IsOddDegreeDyadicPrime v}.Finite :=
  (finite_setOf_isDyadicPrime K).subset fun _ hv ↦ hv.1

variable (K) in
/-- The finite set of dyadic primes of a number field `K`. -/
noncomputable def dyadicPrimeFinset : Finset (HeightOneSpectrum (𝓞 K)) :=
  (finite_setOf_isDyadicPrime K).toFinset

@[simp, grind =] theorem mem_dyadicPrimeFinset_iff {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ dyadicPrimeFinset K ↔ IsDyadicPrime v := (finite_setOf_isDyadicPrime K).mem_toFinset

variable (K) in
/-- Characterization of `PaperLib.NumberField.dyadicPrimeFinset K` via carrier set. -/
theorem dyadicPrimeFinset_def : (dyadicPrimeFinset K : Set (HeightOneSpectrum (𝓞 K))) =
    {v : HeightOneSpectrum (𝓞 K) | IsDyadicPrime v} := by ext v; simp

variable (K) in
/-- The finite set of odd-degree dyadic primes of a number field `K`. -/
noncomputable def dyadicOddPrimeFinset : Finset (HeightOneSpectrum (𝓞 K)) :=
  (finite_setOf_isOddDegreeDyadicPrime K).toFinset

@[simp, grind =] theorem mem_dyadicOddPrimeFinset_iff {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ dyadicOddPrimeFinset K ↔ IsOddDegreeDyadicPrime v :=
  (finite_setOf_isOddDegreeDyadicPrime K).mem_toFinset

variable (K) in
/-- Characterization of `PaperLib.NumberField.dyadicOddPrimeFinset K` via carrier set. -/
theorem dyadicOddPrimeFinset_def : (dyadicOddPrimeFinset K : Set (HeightOneSpectrum (𝓞 K))) =
    {v : HeightOneSpectrum (𝓞 K) | IsOddDegreeDyadicPrime v} := by ext v; simp

/-- `dyadicOddPrimeFinset K` is a subset of `dyadicPrimeFinset K`. -/
theorem dyadicOddPrimeFinset_subset_dyadicPrimeFinset :
    dyadicOddPrimeFinset K ⊆ dyadicPrimeFinset K := fun _ hv ↦
  mem_dyadicPrimeFinset_iff.mpr (mem_dyadicOddPrimeFinset_iff.mp hv).1

/-- For a dyadic prime `v`, `IsOddDegreeDyadicPrime v` holds iff `[K_v : ℚ_[2]]` is odd. -/
theorem IsDyadicPrime.isOddDegreeDyadicPrime_iff_odd_finrank {v : HeightOneSpectrum (𝓞 K)}
    (hv : IsDyadicPrime v) :
    let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 := hv.finitePadicExtension
    IsOddDegreeDyadicPrime v ↔ Odd (Module.finrank ℚ_[2] (v.adicCompletion K)) := by
  intro _
  rw [isOddDegreeDyadicPrime_iff, and_iff_right hv, hv.finrank_adicCompletion_over_padicTwo,
    Nat.odd_mul]

/-- Characterization of `IsOddDegreeDyadicPrime v` by dyadicity and odd `[K_v : ℚ_[2]]`. -/
theorem isOddDegreeDyadicPrime_iff_odd_finrank (v : HeightOneSpectrum (𝓞 K)) :
    IsOddDegreeDyadicPrime v ↔ ∃ hv : IsDyadicPrime v,
      let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 := hv.finitePadicExtension
      Odd (Module.finrank ℚ_[2] (v.adicCompletion K)) :=
  ⟨fun h ↦ ⟨h.1, (h.1.isOddDegreeDyadicPrime_iff_odd_finrank).mp h⟩,
    fun ⟨hv, hodd⟩ ↦ (hv.isOddDegreeDyadicPrime_iff_odd_finrank).mpr hodd⟩

/-- A finite prime `v` is an odd-degree dyadic prime iff `Ring.stufe (v.adicCompletion K) = 4`. -/
theorem isOddDegreeDyadicPrime_iff_stufe_adicCompletion_eq_four (v : HeightOneSpectrum (𝓞 K)) :
    IsOddDegreeDyadicPrime v ↔ _root_.Ring.stufe (v.adicCompletion K) = 4 := by
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  by_cases hv : IsDyadicPrime v
  · let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 := hv.finitePadicExtension
    have hiff := hv.isOddDegreeDyadicPrime_iff_odd_finrank; dsimp only at hiff; rw [hiff]
    refine ⟨fun hodd ↦ by rw [Field.stufe_eq_of_odd_finrank hodd, PaperLib.Ring.stufe_padicTwo],
      fun hs4 ↦ ?_⟩
    by_contra hnot_odd
    have hle2 := stufe_le_two_of_even_finrank_padicTwo (Nat.not_odd_iff_even.mp hnot_odd)
    rw [hs4] at hle2; norm_num at hle2
  · refine ⟨fun h ↦ absurd h.1 hv, fun hs4 ↦ False.elim ?_⟩
    have hh1 := TauCeti.hilbertSymbol_neg_one_neg_one_of_isUnit_two
      ((not_isDyadicPrime_iff_isUnit_two v).mp hv)
    have hle2 := stufe_localField_le_two_iff_hilbertSymbol.mpr hh1
    rw [hs4] at hle2; norm_num at hle2

/-- `¬ IsOddDegreeDyadicPrime v` iff `Ring.stufe (v.adicCompletion K) ≤ 2`. -/
theorem not_isOddDegreeDyadicPrime_iff_stufe_adicCompletion_le_two (v : HeightOneSpectrum (𝓞 K)) :
    ¬ IsOddDegreeDyadicPrime v ↔ _root_.Ring.stufe (v.adicCompletion K) ≤ 2 := by
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  rw [isOddDegreeDyadicPrime_iff_stufe_adicCompletion_eq_four,
    stufe_localField_eq_four_iff_hilbertSymbol, stufe_localField_le_two_iff_hilbertSymbol,
    ← Int.units_ne_iff_eq_neg, not_not]

/-- At a finite prime `v`, `(-1, -1)_{K_v} = -1` iff `IsOddDegreeDyadicPrime v`. -/
theorem hilbertSymbol_neg_one_neg_one_adicCompletion_eq_neg_one_iff (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) = -1 ↔ IsOddDegreeDyadicPrime v := by
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  rw [isOddDegreeDyadicPrime_iff_stufe_adicCompletion_eq_four,
    stufe_localField_eq_four_iff_hilbertSymbol]

/-- At a finite prime `v`, `(-1, -1)_{K_v} = 1` iff `¬ IsOddDegreeDyadicPrime v`. -/
theorem hilbertSymbol_neg_one_neg_one_adicCompletion_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) = 1 ↔ ¬ IsOddDegreeDyadicPrime v := by
  rw [not_isOddDegreeDyadicPrime_iff_stufe_adicCompletion_le_two,
    stufe_localField_le_two_iff_hilbertSymbol]

/-- Over `v.adicCompletion K`, `⟨1, 1, 1⟩` is isotropic iff `¬ IsOddDegreeDyadicPrime v`. -/
theorem not_anisotropic_weightedSumSquares_three_adicCompletion_iff (v : HeightOneSpectrum (𝓞 K)) :
    ¬ (QuadraticMap.weightedSumSquares (v.adicCompletion K) ![1, 1, 1]).Anisotropic ↔
      ¬ IsOddDegreeDyadicPrime v := by
  have hw : QuadraticMap.weightedSumSquares (v.adicCompletion K) ![1, 1, 1] =
      QuadraticMap.weightedSumSquares (v.adicCompletion K)
        (fun _ : Fin 3 ↦ (1 : v.adicCompletion K)) := by
    ext x; simp [weightedSumSquares_apply, Fin.sum_univ_three]
  rw [hw, ← neg_one_mem_sumSqBounded_iff_not_anisotropic_weightedSumSquares (n := 2),
    ← _root_.Ring.stufe_le_nat_iff (by omega), show ((2 : ℕ) : ℕ∞) = 2 from rfl,
    not_isOddDegreeDyadicPrime_iff_stufe_adicCompletion_le_two]

/-- If `¬ IsOddDegreeDyadicPrime v`, then `⟨1, 1, 1⟩` is isotropic over `v.adicCompletion K`. -/
theorem not_anisotropic_weightedSumSquares_three_of_not_isOddDegreeDyadicPrime
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ IsOddDegreeDyadicPrime v) :
    ¬ (QuadraticMap.weightedSumSquares (v.adicCompletion K) ![1, 1, 1]).Anisotropic :=
  (not_anisotropic_weightedSumSquares_three_adicCompletion_iff v).mpr hv

/-- If `¬ IsOddDegreeDyadicPrime v`, then `⟨1, 1, 1, x⟩` is isotropic over `v.adicCompletion K`. -/
theorem not_anisotropic_weightedSumSquares_four_of_not_isOddDegreeDyadicPrime
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ IsOddDegreeDyadicPrime v) (x : v.adicCompletion K) :
    ¬ (QuadraticMap.weightedSumSquares (v.adicCompletion K) ![1, 1, 1, x]).Anisotropic := by
  obtain ⟨u, hu0, hu⟩ := (not_anisotropic_iff_exists _).mp
    (not_anisotropic_weightedSumSquares_three_of_not_isOddDegreeDyadicPrime hv)
  refine (not_anisotropic_iff_exists _).mpr ⟨![u 0, u 1, u 2, 0], fun h ↦ hu0 <| funext fun i ↦ by
    fin_cases i <;> first | exact congrFun h 0 | exact congrFun h 1 | exact congrFun h 2, ?_⟩
  rw [weightedSumSquares_apply, Fin.sum_univ_three] at hu
  rw [weightedSumSquares_apply, Fin.sum_univ_four]; simpa using hu

/-- At an odd-degree dyadic prime `v`, `⟨1, 1, 1, b⟩` (`b : K_vˣ`) is isotropic iff
`¬ IsSquare b`. -/
theorem not_anisotropic_weightedSumSquares_four_adicCompletion_iff_not_isSquare
    {v : HeightOneSpectrum (𝓞 K)} (hv : IsOddDegreeDyadicPrime v) (b : (v.adicCompletion K)ˣ) :
    ¬ (QuadraticMap.weightedSumSquares (v.adicCompletion K)
        ![1, 1, 1, (b : v.adicCompletion K)]).Anisotropic ↔ ¬ IsSquare b := by
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  rw [PaperLib.QuadraticForm.not_anisotropic_weightedSumSquares_one_one_one_unit_iff b,
    (hilbertSymbol_neg_one_neg_one_adicCompletion_eq_neg_one_iff v).mpr hv]; simp

end DyadicPrimes

/-! ### 4. Siegel's four-square theorem and global level of number fields -/

section SiegelFourSquares
variable {K : Type*} [Field K] [NumberField K]

/-- **Siegel's Four-Square Theorem** (unit form): `a : Kˣ` belongs to `Ring.sumSqBounded K 4` iff
it is positive at every real place of `K`. -/
theorem mem_sumSqBounded_four_iff_forall_realPlace_pos (a : Kˣ) :
    (a : K) ∈ _root_.Ring.sumSqBounded K 4 ↔
      ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.property (a : K) := by
  refine ⟨fun ⟨f, hf⟩ w ↦ lt_of_le_of_ne
    (by rw [hf, map_sum]; exact Finset.sum_nonneg fun i _ ↦ by rw [map_pow]; exact sq_nonneg _)
    (((map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr a.ne_zero).symm),
    fun hpos ↦ ?_⟩
  let Q : _root_.QuadraticForm K (Fin 5 → K) :=
    QuadraticMap.weightedSumSquares K ![1, 1, 1, 1, -(a : K)]
  have hreal (w : {w : InfinitePlace K // w.IsReal}) : ¬ (Q.atRealPlace w).Anisotropic := by
    rw [Equivalent.anisotropic_iff ⟨_root_.QuadraticForm.atRealPlaceWeightedSumSquares w _⟩,
      not_anisotropic_iff_exists]
    refine ⟨![Real.sqrt (embedding_of_isReal w.property (a : K)), 0, 0, 0, 1],
      fun h ↦ one_ne_zero (congrFun h 4), ?_⟩
    rw [weightedSumSquares_apply, Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
      map_one, one_mul, map_neg, ← pow_two]
    rw [Real.sq_sqrt (hpos w).le]; ring
  obtain ⟨x, hx0, hQx⟩ := (not_anisotropic_iff_exists Q).mp <|
    PaperLib.QuadraticForm.not_anisotropic_of_five_le_finrank_of_forall_realPlace_univ Q (by simp)
      hreal
  rw [weightedSumSquares_apply, Fin.sum_univ_five] at hQx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
    one_mul, ← pow_two] at hQx
  by_cases hx4 : x 4 = 0
  · have hu_ne : ![x 0, x 1, x 2, x 3] ≠ 0 := fun h0 ↦ hx0 <| funext fun j ↦ by
      fin_cases j
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact congrFun h0 2
      · exact congrFun h0 3
      · exact hx4
    have hu_sum : (QuadraticMap.weightedSumSquares K (fun _ : Fin 4 ↦ (1 : K)))
        ![x 0, x 1, x 2, x 3] = 0 := by
      rw [weightedSumSquares_apply, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
        one_mul, ← pow_two]
      have hQx0 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + -(a : K) * 0 ^ 2 = 0 := hx4 ▸ hQx
      linear_combination hQx0
    have hneg3 : (-1 : K) ∈ _root_.Ring.sumSqBounded K 3 :=
      neg_one_mem_sumSqBounded_iff_not_anisotropic_weightedSumSquares.mpr
        ((not_anisotropic_iff_exists _).mpr ⟨_, hu_ne, hu_sum⟩)
    have hneg_part : -(((a : K) - 1) / 2) ^ 2 ∈ _root_.Ring.sumSqBounded K 3 := by
      simpa only [neg_one_mul] using _root_.Ring.mul_sq_mem_sumSqBounded hneg3 (((a : K) - 1) / 2)
    have hsum := _root_.Ring.sumSqBounded_add
      (_root_.Ring.mem_sumSqBounded_one_iff.mpr ⟨((a : K) + 1) / 2, pow_two _⟩) hneg_part
    rwa [show (((a : K) + 1) / 2) ^ 2 + -(((a : K) - 1) / 2) ^ 2 = (a : K) by
      field_simp [two_ne_zero]; ring] at hsum
  · refine ⟨![x 0 / x 4, x 1 / x 4, x 2 / x 4, x 3 / x 4], ?_⟩
    rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hx4]; linear_combination -hQx

/-- **Artin–Siegel characterization**: `x : K` is a sum of squares iff nonnegative at all real
places. -/
theorem isSumSq_iff_forall_realPlace_nonneg (x : K) :
    IsSumSq x ↔ ∀ w : {w : InfinitePlace K // w.IsReal}, 0 ≤ embedding_of_isReal w.property x := by
  by_cases hx : x = 0
  · subst hx; simp [IsSumSq.zero]
  · refine ⟨fun hs w ↦ ?_, fun hnn ↦ ?_⟩
    · obtain ⟨n, _, hn⟩ := _root_.Ring.exists_pos_mem_sumSqBounded_of_isSumSq hs
      exact (_root_.Ring.isSumSq_of_mem_sumSqBounded
        (_root_.Ring.map_mem_sumSqBounded (embedding_of_isReal w.property) hn)).nonneg
    · exact _root_.Ring.isSumSq_of_mem_sumSqBounded <|
        (mem_sumSqBounded_four_iff_forall_realPlace_pos (Units.mk0 x hx)).mpr fun w ↦
          lt_of_le_of_ne (hnn w)
            (((map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr hx).symm)

/-- **Siegel's Four-Square Theorem** (general form): `IsSumSq x ↔ x ∈ Ring.sumSqBounded K 4`. -/
theorem isSumSq_iff_mem_sumSqBounded_four (x : K) :
    IsSumSq x ↔ x ∈ _root_.Ring.sumSqBounded K 4 := by
  by_cases hx : x = 0
  · subst hx; exact iff_of_true IsSumSq.zero (_root_.Ring.zero_mem_sumSqBounded 4)
  · refine ⟨fun hs ↦ (mem_sumSqBounded_four_iff_forall_realPlace_pos (Units.mk0 x hx)).mpr fun w ↦
      lt_of_le_of_ne ((isSumSq_iff_forall_realPlace_nonneg x).mp hs w)
        (((map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr hx).symm),
      _root_.Ring.isSumSq_of_mem_sumSqBounded⟩

variable (K) in
/-- **Pythagoras bound for number fields**: `Ring.pythagorasNumber K ≤ 4`. -/
theorem pythagorasNumber_le_four : _root_.Ring.pythagorasNumber K ≤ 4 :=
  (_root_.Ring.pythagorasNumber_le_nat_iff (m := 4) (by omega)).mpr fun x hx ↦
    (isSumSq_iff_mem_sumSqBounded_four x).mp (Subsemiring.mem_sumSq.mp hx)

/-- Every sum of squares `x` in a number field `K : Type*` has `Ring.sumSqLength x ≤ 4`. -/
theorem sumSqLength_le_four_of_isSumSq {x : K} (hx : IsSumSq x) :
    _root_.Ring.sumSqLength x ≤ 4 :=
  (_root_.Ring.sumSqLength_le_pythagorasNumber hx).trans (pythagorasNumber_le_four K)

variable (K) in
/-- Over any number field `K : Type*`, `Ring.stufe K = ⊤` iff `K` has at least one real place. -/
theorem stufe_eq_top_iff_nonempty_realPlace :
    _root_.Ring.stufe K = ⊤ ↔ Nonempty {w : InfinitePlace K // w.IsReal} := by
  refine ⟨fun htop ↦ ?_, fun ⟨w⟩ ↦ top_unique <| by
    rw [← _root_.Ring.stufe_real]
    exact _root_.Ring.stufe_le_of_ringHom (embedding_of_isReal w.property)⟩
  by_contra hempty; rw [not_nonempty_iff] at hempty
  have hle4 : _root_.Ring.stufe K ≤ 4 := (_root_.Ring.stufe_le_nat_iff (m := 4) (by omega)).mpr
    ((mem_sumSqBounded_four_iff_forall_realPlace_pos (-1 : Kˣ)).mpr fun w ↦ hempty.elim w)
  rw [htop] at hle4; exact absurd hle4 (by simp)

variable (K) in
/-- **Global level values of a number field**: `Ring.stufe K ∈ {1, 2, 4, ⊤}`. -/
theorem stufe_mem_one_two_four_top :
    _root_.Ring.stufe K = 1 ∨ _root_.Ring.stufe K = 2 ∨ _root_.Ring.stufe K = 4 ∨
      _root_.Ring.stufe K = ⊤ := by
  by_cases hreal : Nonempty {w : InfinitePlace K // w.IsReal}
  · exact Or.inr (Or.inr (Or.inr ((stufe_eq_top_iff_nonempty_realPlace K).mpr hreal)))
  · rw [not_nonempty_iff] at hreal
    have hle4 : _root_.Ring.stufe K ≤ 4 := (_root_.Ring.stufe_le_nat_iff (m := 4) (by omega)).mpr
      ((mem_sumSqBounded_four_iff_forall_realPlace_pos (-1 : Kˣ)).mpr fun w ↦ hreal.elim w)
    rcases Field.stufe_eq_top_or_exists_two_pow K with htop | ⟨k, hk⟩
    · exact Or.inr (Or.inr (Or.inr htop))
    · have hk2 : k ≤ 2 := le_two_of_two_pow_le_four
        (by simpa [← hk] using (hle4 : _root_.Ring.stufe K ≤ ((4 : ℕ) : ℕ∞)))
      interval_cases k
      · exact Or.inl (by simpa using hk)
      · exact Or.inr (Or.inl (by simpa using hk))
      · exact Or.inr (Or.inr (Or.inl (by norm_num at hk; exact hk)))

variable (K) in
/-- Over a number field `K : Type*`, `Ring.stufe K ≤ 2` iff `K` has no real places and
`dyadicOddPrimeFinset K = ∅`. -/
theorem stufe_le_two_iff : _root_.Ring.stufe K ≤ 2 ↔
    IsEmpty {w : InfinitePlace K // w.IsReal} ∧ dyadicOddPrimeFinset K = ∅ := by
  have h1 : _root_.Ring.stufe K ≤ 2 ↔
      ∃ x y : K, ((-1 : Kˣ) : K) = x ^ 2 - ((-1 : Kˣ) : K) * y ^ 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, _root_.Ring.stufe_le_nat_iff (by omega),
      _root_.Ring.mem_sumSqBounded_two_iff]; simp
  rw [h1, exists_sq_sub_mul_sq_iff_forall_places (-1 : Kˣ) (-1 : Kˣ)]
  have hfin_iff : (∀ v : HeightOneSpectrum (𝓞 K),
        TauCeti.hilbertSymbol (v.unitAtFinitePlace (-1)) (v.unitAtFinitePlace (-1)) = 1) ↔
      dyadicOddPrimeFinset K = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; refine forall_congr' fun v ↦ ?_
    rw [show v.unitAtFinitePlace (-1 : Kˣ) = -1 from Units.ext (by simp),
      hilbertSymbol_neg_one_neg_one_adicCompletion_eq_one_iff, mem_dyadicOddPrimeFinset_iff]
  have hreal_iff : (∀ w : {w : InfinitePlace K // w.IsReal},
        TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (-1))
          (TauCeti.unitAtRealPlace w (-1)) = 1) ↔
      IsEmpty {w : InfinitePlace K // w.IsReal} := by
    rw [isEmpty_iff]; refine forall_congr' fun w ↦ ⟨fun hw ↦ ?_, False.elim⟩
    rw [show TauCeti.unitAtRealPlace w (-1 : Kˣ) = -1 from Units.ext (by simp),
      TauCeti.hilbertSymbol_eq_one_iff] at hw
    obtain ⟨x, y, hxy⟩ := hw
    have : (0 : ℝ) ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
    have hxy' : (-1 : ℝ) = x ^ 2 + y ^ 2 := by simpa using hxy
    linarith
  rw [hfin_iff, hreal_iff, and_comm]

variable (K) in
/-- Over a number field `K : Type*`, `Ring.stufe K = 2` iff `-1` is not a square in `K`, `K` has no
real places, and `dyadicOddPrimeFinset K = ∅`. -/
theorem stufe_eq_two_iff : _root_.Ring.stufe K = 2 ↔ ¬ IsSquare (-1 : K) ∧
    IsEmpty {w : InfinitePlace K // w.IsReal} ∧ dyadicOddPrimeFinset K = ∅ := by
  rw [← stufe_le_two_iff, ← _root_.Ring.stufe_eq_one_iff_isSquare_neg_one]
  rcases stufe_mem_one_two_four_top K with h | h | h | h <;> rw [h] <;> norm_num

variable (K) in
/-- Over a number field `K : Type*`, `Ring.stufe K = 4` iff `K` has no real places and
`(dyadicOddPrimeFinset K).Nonempty`. -/
theorem stufe_eq_four_iff : _root_.Ring.stufe K = 4 ↔
    IsEmpty {w : InfinitePlace K // w.IsReal} ∧ (dyadicOddPrimeFinset K).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  have htop := stufe_eq_top_iff_nonempty_realPlace K
  have hle2 := stufe_le_two_iff K
  rcases stufe_mem_one_two_four_top K with h | h | h | h
  · obtain ⟨hempty, hd⟩ := hle2.mp (by rw [h]; norm_num); rw [h]; simp [hempty, hd]
  · obtain ⟨hempty, hd⟩ := hle2.mp (by rw [h]); rw [h]; simp [hempty, hd]
  · have hntop : ¬ Nonempty {w : InfinitePlace K // w.IsReal} := fun hn ↦
      ENat.natCast_ne_top 4 (by simpa [h] using htop.mpr hn)
    rw [not_nonempty_iff] at hntop
    have hnle2 : ¬ (_root_.Ring.stufe K ≤ 2) := by rw [h]; norm_num
    rw [hle2] at hnle2; rw [h]; exact iff_of_true rfl ⟨hntop, fun he ↦ hnle2 ⟨hntop, he⟩⟩
  · simp [h, not_isEmpty_iff.mpr (htop.mp h)]

end SiegelFourSquares
end NumberField

/-! ### 5. Global function fields of odd characteristic -/

namespace FunctionField
section GlobalFunctionField

private lemma stufe_of_charTwo (F : Type*) [Field F] [CharP F 2] :
    _root_.Ring.stufe F = 1 :=
  _root_.Ring.stufe_eq_one_iff_isSquare_neg_one.mpr (by rw [CharTwo.neg_eq]; exact IsSquare.one)

private lemma stufe_of_finite_eq_one_or_two {K : Type*} [Field K] [Finite K] [Invertible (2 : K)] :
    (IsSquare (-1 : K) ∧ _root_.Ring.stufe K = 1) ∨
      (¬ IsSquare (-1 : K) ∧ _root_.Ring.stufe K = 2) := by
  by_cases h : IsSquare (-1 : K)
  · exact Or.inl ⟨h, _root_.Ring.stufe_eq_one_iff_isSquare_neg_one.mpr h⟩
  · refine Or.inr ⟨h, ?_⟩
    let Q : _root_.QuadraticForm K (Fin 2 → K) :=
      QuadraticMap.weightedSumSquares K (fun _ : Fin 2 ↦ (1 : K))
    have hQ : Q.Nondegenerate := by
      simpa [Q, presentedForm_eq_weightedSumSquares_coe] using
        nondegenerate_presentedForm (⟨2, fun _ ↦ (1 : Kˣ)⟩ : RegularFormPresentation K)
    obtain ⟨v, hv⟩ := (QuadraticMap.represents_iff Q (-1)).mp <|
      _root_.QuadraticForm.represents_of_uInvariant_le_finrank Q hQ
        (by rw [TauCeti.uInvariant_of_finite, Module.finrank_fin_fun]; rfl) (-1 : K)
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, _root_.Ring.stufe_eq_nat_iff]
    refine ⟨by omega, _root_.Ring.mem_sumSqBounded_two_iff.mpr ⟨v 0, v 1, ?_⟩,
      fun m hm1 hm2 hm ↦ ?_⟩
    · rw [← hv]; simp [Q, weightedSumSquares_apply, Fin.sum_univ_two, pow_two]
    · obtain rfl : m = 1 := by omega
      exact h (_root_.Ring.mem_sumSqBounded_one_iff.mp hm)

/-- If a finite field `k` is integrally closed in a field extension `F / k`, then
`Ring.stufe F = Ring.stufe k`. -/
theorem stufe_eq_stufe_of_isIntegrallyClosedIn {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] [IsIntegrallyClosedIn k F] : _root_.Ring.stufe F = _root_.Ring.stufe k := by
  by_cases h2 : (2 : F) = 0
  · have h2k : (2 : k) = 0 := (algebraMap k F).injective (by rw [map_ofNat, h2, map_zero])
    have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2k
    rw [stufe_of_charTwo F, stufe_of_charTwo k]
  · have h2k : (2 : k) ≠ 0 := fun hk ↦
      h2 (by rw [← map_ofNat (algebraMap k F) 2, hk, map_zero])
    let _ : Invertible (2 : k) := invertibleOfNonzero h2k
    have hle : _root_.Ring.stufe F ≤ _root_.Ring.stufe k :=
      _root_.Ring.stufe_le_of_ringHom (algebraMap k F)
    rcases stufe_of_finite_eq_one_or_two (K := k) with ⟨_, hk1⟩ | ⟨hnsq, hk2⟩
    · exact le_antisymm (hk1 ▸ hle) (hk1.symm ▸ _root_.Ring.one_le_stufe F)
    · rw [hk2] at hle ⊢
      have hnsqF : ¬ IsSquare (-1 : F) := fun ⟨y, hy⟩ ↦ by
        have hy_int : IsIntegral k y := ⟨Polynomial.X ^ 2 + 1,
          Polynomial.monic_X_pow_add_C 1 two_ne_zero,
          by rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
            _root_.sq, ← hy]; ring⟩
        obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (R := k) hy_int
        exact hnsq ⟨c, (algebraMap k F).injective (by rw [map_neg, map_one, map_mul, ← hy])⟩
      have hne1 : _root_.Ring.stufe F ≠ 1 :=
        mt _root_.Ring.stufe_eq_one_iff_isSquare_neg_one.mp hnsqF
      have hge1 : 1 ≤ _root_.Ring.stufe F := _root_.Ring.one_le_stufe F
      lift _root_.Ring.stufe F to ℕ using (ne_top_of_le_ne_top (by simp) hle) with m
      have hm1 : 1 ≤ m := Nat.cast_le.mp hge1
      have hm2 : m ≤ 2 := Nat.cast_le.mp hle
      have hne1' : m ≠ 1 := fun h1 ↦ hne1 (by rw [h1]; rfl)
      rw [show m = 2 by omega]; rfl

/-- Over a global function field `F / k` (`k` finite), `Ring.stufe F` equals the level of its full
field of constants `algebraicClosure k F`. -/
theorem stufe_eq_stufe_algebraicClosure {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) :
    _root_.Ring.stufe F = _root_.Ring.stufe (algebraicClosure k F) := by
  have : FiniteDimensional k (algebraicClosure k F) := hF.finiteDimensional_algebraicClosure
  have : Finite (algebraicClosure k F) := Module.finite_of_finite k
  exact stufe_eq_stufe_of_isIntegrallyClosedIn

/-- Over a global function field `F / k` (`k` finite) of odd characteristic,
`Ring.stufe F = 1 ∨ Ring.stufe F = 2`. -/
theorem stufe_eq_one_or_two {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    [Invertible (2 : F)] (hF : TauCeti.IsFunctionField k F) :
    _root_.Ring.stufe F = 1 ∨ _root_.Ring.stufe F = 2 := by
  rw [stufe_eq_stufe_algebraicClosure hF]
  have : FiniteDimensional k (algebraicClosure k F) := hF.finiteDimensional_algebraicClosure
  have : Finite (algebraicClosure k F) := Module.finite_of_finite k
  let _ : Invertible (2 : algebraicClosure k F) :=
    invertibleOfNonzero fun h0 ↦ Invertible.ne_zero (2 : F)
      (by rw [← map_ofNat (algebraMap (algebraicClosure k F) F) 2, h0, map_zero])
  exact (stufe_of_finite_eq_one_or_two (K := algebraicClosure k F)).imp
    And.right And.right

/-- Over a global function field `F / k` (`k` finite) of odd characteristic,
`Ring.sumSqBounded F 3 = Set.univ`. -/
theorem sumSqBounded_three_eq_univ {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    [Invertible (2 : F)] (hF : TauCeti.IsFunctionField k F) :
    _root_.Ring.sumSqBounded F 3 = Set.univ := by
  rcases stufe_eq_one_or_two hF with h1 | h2
  · exact Set.eq_univ_of_subset (_root_.Ring.sumSqBounded_mono (by omega : 2 ≤ 3))
      (Field.sumSqBounded_succ_eq_univ_of_stufe_eq_nat (n := 1) h1)
  · exact Field.sumSqBounded_succ_eq_univ_of_stufe_eq_nat (n := 2) h2

/-- Over a global function field `F / k` (`k` finite) of odd characteristic,
`Ring.pythagorasNumber F ≤ 3`. -/
theorem pythagorasNumber_le_three {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    [Invertible (2 : F)] (hF : TauCeti.IsFunctionField k F) :
    _root_.Ring.pythagorasNumber F ≤ 3 :=
  (_root_.Ring.pythagorasNumber_le_nat_iff (m := 3) (by omega)).mpr
    (sumSqBounded_three_eq_univ hF ▸ Set.subset_univ _)

/-- Over a global function field `F / k` (`k` finite) of odd characteristic, every `a : F`
satisfies `Ring.sumSqLength a ≤ 3`. -/
theorem sumSqLength_le_three {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    [Invertible (2 : F)] (hF : TauCeti.IsFunctionField k F) (a : F) :
    _root_.Ring.sumSqLength a ≤ 3 :=
  (_root_.Ring.sumSqLength_le_nat_iff (m := 3) (by omega)).mpr
    (sumSqBounded_three_eq_univ hF ▸ Set.mem_univ a)

end GlobalFunctionField
end FunctionField

/-! ### 6. Non-vacuity and sharpness benchmarks (`ℚ`, `RatFunc (ZMod 5)`, `RatFunc (ZMod 3)`) -/

namespace Ring

/-- Over `ℚ`, `3 = 1 ^ 2 + 1 ^ 2 + 1 ^ 2` is not a sum of two rational squares, so
`Ring.sumSqLength (3 : ℚ) = 3`. -/
theorem sumSqLength_three_rat : _root_.Ring.sumSqLength (3 : ℚ) = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, _root_.Ring.sumSqLength_eq_nat_iff (by omega)]
  refine ⟨⟨![1, 1, 1], by rw [Fin.sum_univ_three]; norm_num⟩, fun m _ hm3 hmem ↦ ?_⟩
  have h2 := _root_.Ring.map_mem_sumSqBounded (algebraMap ℚ ℚ_[2])
    (_root_.Ring.sumSqBounded_mono (by omega : m ≤ 2) hmem)
  have hu : (algebraMap ℚ ℚ_[2] 3) =
      ((Units.mk0 (3 : ℚ_[2]) (by norm_num) : ℚ_[2]ˣ) : ℚ_[2]) := by
    simp
  rw [hu, ← TauCeti.hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two] at h2
  have hchi := TauCeti.coe_hilbertSymbol_neg_one_natCast_padicTwo (n := 3) (by decide)
  rw [show (Units.mk0 ((3 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.2 (by decide))) =
      Units.mk0 (3 : ℚ_[2]) (by norm_num) from rfl, h2] at hchi
  exact absurd hchi (by decide)

/-- Over `ℚ`, `7 = 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2` is not a sum of three rational squares, so
`Ring.sumSqLength (7 : ℚ) = 4`. -/
theorem sumSqLength_seven_rat : _root_.Ring.sumSqLength (7 : ℚ) = 4 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, _root_.Ring.sumSqLength_eq_nat_iff (by omega)]
  refine ⟨⟨![2, 1, 1, 1], by rw [Fin.sum_univ_four]; norm_num⟩, fun m _ hm4 hmem ↦ ?_⟩
  obtain ⟨f, hf⟩ := _root_.Ring.sumSqBounded_mono (by omega : m ≤ 3) hmem
  rw [Fin.sum_univ_three] at hf
  let d : ℕ := (f 0).den * (f 1).den * (f 2).den
  let x : ℤ := (f 0).num * ((f 1).den * (f 2).den)
  let y : ℤ := (f 1).num * ((f 0).den * (f 2).den)
  let z : ℤ := (f 2).num * ((f 0).den * (f 1).den)
  have hmul (q : ℚ) (k n : ℕ) (h : q.den * k * n = d) :
      ((q.num * (k * n) : ℤ) : ℚ) = q * d := by
    rw [← h]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  refine Int.not_exists_sq_add_sq_add_sq_of_isThreeSquareExceptional
    ((Nat.sq_mul_isThreeSquareExceptional_iff (by positivity : d ≠ 0) 7).mpr
      Nat.isThreeSquareExceptional_seven) ⟨x, y, z, ?_⟩
  have h0 : (x : ℚ) = f 0 * d := hmul (f 0) (f 1).den (f 2).den rfl
  have h1 : (y : ℚ) = f 1 * d := hmul (f 1) (f 0).den (f 2).den (by dsimp [d]; ring)
  have h2 : (z : ℚ) = f 2 * d := hmul (f 2) (f 0).den (f 1).den (by dsimp [d]; ring)
  exact_mod_cast (show (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 = ((d ^ 2 * 7 : ℕ) : ℚ) by
    rw [h0, h1, h2]; push_cast; linear_combination -(d : ℚ) ^ 2 * hf)

/-- Over `RatFunc (ZMod 5)`, the level equals `1`. -/
theorem stufe_ratFunc_zmod_five : _root_.Ring.stufe (RatFunc (ZMod 5)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [PaperLib.FunctionField.stufe_eq_stufe_of_isIntegrallyClosedIn (k := ZMod 5),
    _root_.Ring.stufe_zmod_five]

/-- Over `RatFunc (ZMod 3)`, the level equals `2`. -/
theorem stufe_ratFunc_zmod_three : _root_.Ring.stufe (RatFunc (ZMod 3)) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [PaperLib.FunctionField.stufe_eq_stufe_of_isIntegrallyClosedIn (k := ZMod 3),
    _root_.Ring.stufe_zmod_three]

/-- Over `RatFunc (ZMod 3)`, the Pythagoras number is bounded above by `3`. -/
theorem pythagorasNumber_ratFunc_zmod_three_le_three :
    _root_.Ring.pythagorasNumber (RatFunc (ZMod 3)) ≤ 3 := by
  have h2_z3 : (2 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Invertible (2 : RatFunc (ZMod 3)) :=
    invertibleOfNonzero fun h0 ↦
      h2_z3 ((algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective (by rw [map_ofNat, h0, map_zero]))
  exact PaperLib.FunctionField.pythagorasNumber_le_three
    (TauCeti.IsFunctionField.ratFunc (ZMod 3))

end Ring
end PaperLib
end
