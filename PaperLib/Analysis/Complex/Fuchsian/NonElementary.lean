module

public import PaperLib.Analysis.Complex.Fuchsian.Sanov
public import PaperLib.Geometry.Hyperbolic.NECIsometry
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Elementary and Non-Elementary Fuchsian Groups

Classification of elementary and non-elementary subgroups of `PSL(2, ℝ)`, with a focus on discrete
subgroups (Fuchsian groups), following Beardon (*The Geometry of Discrete Groups*, §5.1, §§8.2–8.4)
and Katok (*Fuchsian Groups*, §2.4). A subgroup `Γ ≤ PSL(2, ℝ)` is **elementary**
(`Fuchsian.IsElementary`) if it has a finite orbit in `ℍ` or on `OnePoint ℝ`, and **non-elementary**
(`Fuchsian.IsNonElementary`) otherwise.

## Main declarations

* `IsElementary`, `IsNonElementary`, `isElementary_def`, `isNonElementary_def`,
  `not_isNonElementary_iff`, `isElementary_mono`, `isNonElementary_mono`,
  `isElementary_conjAct_smul_iff`, `isNonElementary_conjAct_smul_iff`, `isElementary_of_finite`.
* `isHyperbolic_iff_exists_conj_dilation`, `isHyperbolic_zpow_iff`,
  `orderOf_eq_zero_of_isHyperbolic`, `not_isOfFinOrder_of_isHyperbolic`, `fixedBy_conj_eq_smul`,
  `fixedBy_zpow_eq_of_isHyperbolic`, `isHyperbolic_iff_ne_one_and_exists_conj_diagonal`.
* `exists_smul_eq_self_of_finite`, `isCyclic_of_finite`,
  `isCyclic_of_discrete_smul_onePoint_eq_self`, `isCyclic_of_discrete_isMulCommutative`.
* `isElementary_iff_isVirtuallyCyclic`, `isNonElementary_iff_not_isVirtuallyCyclic`,
  `isElementary_iff_exists_isCyclic_finiteIndex`,
  `isNonElementary_iff_not_exists_isCyclic_finiteIndex`,
  `isElementary_iff_exists_isMulCommutative_finiteIndex`,
  `isElementary_iff_isCyclic_of_isMulTorsionFree`,
  `isElementary_iff_isMulCommutative_of_isMulTorsionFree`,
  `isNonElementary_iff_not_isMulCommutative_of_isMulTorsionFree`.
* `isNonElementary_iff_exists_areIndependentHyperbolic`, `IsNonElementary.exists_isHyperbolic`,
  `IsNonElementary.exists_fg_le`.
* `not_isCofinite_of_isCyclic`, `isNonElementary_of_isCofinite`.
* Witnesses: `sanovSubgroup_isNonElementary`, `isElementary_bot`,
  `isElementary_zpowers_rotation_pi_div_three`, `isElementary_zpowers_upperRightHom_one`,
  `isElementary_zpowers_dilation_one`, `exists_discrete_isElementary_not_isMulCommutative`,
  `exists_isElementary_isMulCommutative_not_isVirtuallyCyclic`.

## References

* George Peterzil, Guy Sapire, *Irrationality of the Length Spectrum*, arXiv:2503.03461 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory MulAction OnePoint Set Subgroup Topology UpperHalfPlane
open scoped MatrixGroups Pointwise commutatorElement

namespace Fuchsian

open Matrix.ProjectiveSpecialLinearGroup
open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Elementary and Non-Elementary Subgroups of `PSL(2, ℝ)` -/

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is **elementary** if it has a finite orbit in the upper
half-plane `ℍ` or on the ideal boundary `OnePoint ℝ`. -/
def IsElementary (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  (∃ z : ℍ, (orbit Γ z).Finite) ∨ (∃ ξ : OnePoint ℝ, (orbit Γ ξ).Finite)

/-- Definitional unfolding of `Fuchsian.IsElementary`. -/
lemma isElementary_def (Γ : Subgroup PSL(2, ℝ)) :
    IsElementary Γ ↔ (∃ z : ℍ, (orbit Γ z).Finite) ∨ (∃ ξ : OnePoint ℝ, (orbit Γ ξ).Finite) :=
  Iff.rfl

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is **non-elementary** if every orbit in `ℍ` and `OnePoint ℝ` is
infinite. -/
def IsNonElementary (Γ : Subgroup PSL(2, ℝ)) : Prop := ¬ IsElementary Γ

/-- Definitional unfolding of `Fuchsian.IsNonElementary`. -/
lemma isNonElementary_def (Γ : Subgroup PSL(2, ℝ)) : IsNonElementary Γ ↔ ¬ IsElementary Γ := Iff.rfl

@[simp, grind =]
theorem not_isNonElementary_iff (Γ : Subgroup PSL(2, ℝ)) : ¬ IsNonElementary Γ ↔ IsElementary Γ :=
  not_not

/-- Every subgroup of an elementary subgroup of `PSL(2, ℝ)` is elementary. -/
theorem isElementary_mono {Γ Δ : Subgroup PSL(2, ℝ)} (h : Γ ≤ Δ) (hΔ : IsElementary Δ) :
    IsElementary Γ := by
  rcases hΔ with ⟨z, hz⟩ | ⟨ξ, hξ⟩
  · exact Or.inl ⟨z, hz.subset <| by rintro _ ⟨g, rfl⟩; exact ⟨⟨g, h g.property⟩, rfl⟩⟩
  · exact Or.inr ⟨ξ, hξ.subset <| by rintro _ ⟨g, rfl⟩; exact ⟨⟨g, h g.property⟩, rfl⟩⟩

/-- Any subgroup of `PSL(2, ℝ)` containing a non-elementary subgroup is non-elementary. -/
theorem isNonElementary_mono {Γ Δ : Subgroup PSL(2, ℝ)} (h : Γ ≤ Δ) (hΓ : IsNonElementary Γ) :
    IsNonElementary Δ := fun hΔ ↦ hΓ (isElementary_mono h hΔ)

private lemma orbit_conjAct_smul_eq {α : Type*} [MulAction PSL(2, ℝ) α]
    (a : PSL(2, ℝ)) (H : Subgroup PSL(2, ℝ)) (x : α) :
    orbit ((ConjAct.toConjAct a • H : Subgroup PSL(2, ℝ))) (a • x) = (a • ·) '' orbit H x := by
  ext y; constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv] at hk
    exact ⟨(a⁻¹ * k * a) • x, ⟨⟨a⁻¹ * k * a, hk⟩, rfl⟩,
      by simp only [Subgroup.smul_def, mul_smul, smul_inv_smul]⟩
  · rintro ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
    refine ⟨⟨a * k * a⁻¹, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr ?_⟩, ?_⟩
    · rw [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul]; simpa [mul_assoc] using hk
    · simp only [Subgroup.smul_def, mul_smul, inv_smul_smul]

@[simp, grind =]
theorem isElementary_conjAct_smul_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsElementary (ConjAct.toConjAct g • Γ) ↔ IsElementary Γ := by
  have hfwd : ∀ (a : PSL(2, ℝ)) (H : Subgroup PSL(2, ℝ)),
      IsElementary H → IsElementary (ConjAct.toConjAct a • H) := by
    rintro a H (⟨z, hz⟩ | ⟨ξ, hξ⟩)
    · exact Or.inl ⟨a • z, (orbit_conjAct_smul_eq a H z).symm ▸ hz.image (a • ·)⟩
    · exact Or.inr ⟨a • ξ, (orbit_conjAct_smul_eq a H ξ).symm ▸ hξ.image (a • ·)⟩
  refine ⟨fun h ↦ ?_, hfwd g Γ⟩
  simpa [smul_smul, ← map_mul] using hfwd g⁻¹ (ConjAct.toConjAct g • Γ) h

@[simp, grind =]
theorem isNonElementary_conjAct_smul_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsNonElementary (ConjAct.toConjAct g • Γ) ↔ IsNonElementary Γ :=
  not_congr (isElementary_conjAct_smul_iff g Γ)

/-- Every finite subgroup of `PSL(2, ℝ)` is elementary. -/
theorem isElementary_of_finite (Γ : Subgroup PSL(2, ℝ)) [Finite Γ] : IsElementary Γ :=
  Or.inl ⟨UpperHalfPlane.I, Set.finite_range fun g : Γ ↦ g • UpperHalfPlane.I⟩

/-! ### 2. Hyperbolic Elements and Normal Forms -/

private lemma two_lt_abs_trace_dilation {s : ℝ} (hs : s ≠ 0) :
    2 < |(dilation s : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rw [Matrix.SpecialLinearGroup.trace_dilation]
  have hne : Real.exp (s / 2) ≠ 1 :=
    fun h ↦ hs (by linarith [Real.exp_injective (h.trans Real.exp_zero.symm)])
  have hmul : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (-(s / 2)) := Real.exp_pos _
  exact (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)] :
    2 < Real.exp (s / 2) + Real.exp (-(s / 2))).trans_le (le_abs_self _)

/-- **Positive dilation normal form for hyperbolic elements**: `g ∈ PSL(2, ℝ)` is hyperbolic
(`|trace A| > 2` for lifts `A`) if and only if `g` is conjugate in `PSL(2, ℝ)` to a strictly
positive dilation `dilation s` (`0 < s`). -/
theorem isHyperbolic_iff_exists_conj_dilation {g : PSL(2, ℝ)} :
    IsHyperbolic g ↔
      ∃ (σ : PSL(2, ℝ)) (s : ℝ), 0 < s ∧
        g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
  constructor
  · intro hg
    induction g using QuotientGroup.induction_on with | H A =>
    rw [isHyperbolic_mk_iff_two_lt_abs_trace] at hg
    obtain ⟨σ, s, hs, hA⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace hg
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · refine ⟨σ * TauCeti.pslS, -s, neg_pos.mpr hneg, ?_⟩
      rw [hA, _root_.mul_inv_rev, TauCeti.pslS_inv]
      have hconj : σ * TauCeti.pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
          (TauCeti.pslS * σ⁻¹) =
          σ * (TauCeti.pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS) *
            σ⁻¹ := by group
      rw [hconj, TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS, neg_neg]
    · exact ⟨σ, s, hpos, hA⟩
  · rintro ⟨σ, s, hs, rfl⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff,
      isHyperbolic_mk_iff_two_lt_abs_trace]
    exact two_lt_abs_trace_dilation hs.ne'

/-- `g ^ n` (`n ≠ 0`) is hyperbolic if and only if `g : PSL(2, ℝ)` is hyperbolic. -/
theorem isHyperbolic_zpow_iff {g : PSL(2, ℝ)} {n : ℤ} (hn : n ≠ 0) :
    IsHyperbolic (g ^ n) ↔ IsHyperbolic g := by
  constructor
  · intro hgn
    rcases classification_trichotomy g with rfl | hell | hpar | hhyp
    · rw [_root_.one_zpow] at hgn; exact absurd hgn not_isHyperbolic_one
    · obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isElliptic hell
      have hfix : (g ^ n) • z = z := (stabilizer PSL(2, ℝ) z).zpow_mem hz n
      obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (g ^ n)
      have hfixA : Matrix.SpecialLinearGroup.mapGL ℝ A • z = z := by
        change A • z = z; rw [← UpperHalfPlane.pslMk_smul, hA]; exact hfix
      have hell_pow : IsElliptic (g ^ n) := by
        rw [← hA, isElliptic_mk_iff]
        simpa [Matrix.GeneralLinearGroup.IsElliptic, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
          using Matrix.SpecialLinearGroup.isElliptic_of_smul_eq_self_of_ne_one hfixA
            (hA ▸ hgn.ne_one)
      exact absurd hgn hell_pow.not_isHyperbolic
    · exact absurd hgn (hpar.zpow hn).not_isHyperbolic
    · exact hhyp
  · intro hg
    obtain ⟨σ, s, hs, rfl⟩ := isHyperbolic_iff_exists_conj_dilation.mp hg
    rw [conj_zpow, ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow,
      Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff,
      isHyperbolic_mk_iff_two_lt_abs_trace]
    exact two_lt_abs_trace_dilation (mul_ne_zero (Int.cast_ne_zero.mpr hn) hs.ne')

/-- Every hyperbolic element of `PSL(2, ℝ)` has infinite order (`orderOf g = 0`). -/
theorem orderOf_eq_zero_of_isHyperbolic {g : PSL(2, ℝ)} (hg : IsHyperbolic g) : orderOf g = 0 := by
  rw [orderOf_eq_zero_iff']; intro n hn hpow
  have h1 := (isHyperbolic_zpow_iff (g := g) (Int.natCast_ne_zero.mpr hn.ne')).mpr hg
  rw [zpow_natCast, hpow] at h1; exact not_isHyperbolic_one h1

/-- Every hyperbolic element of `PSL(2, ℝ)` has infinite order (`¬ IsOfFinOrder g`). -/
theorem not_isOfFinOrder_of_isHyperbolic {g : PSL(2, ℝ)} (hg : IsHyperbolic g) : ¬ IsOfFinOrder g :=
  fun h ↦ (orderOf_pos_iff.mpr h).ne' (orderOf_eq_zero_of_isHyperbolic hg)

/-- The ideal fixed-point set of `g * h * g⁻¹` is `g • fixedBy (OnePoint ℝ) h`. -/
@[simp, grind =]
theorem fixedBy_conj_eq_smul (g h : PSL(2, ℝ)) :
    fixedBy (OnePoint ℝ) (g * h * g⁻¹) = g • fixedBy (OnePoint ℝ) h := by
  ext ξ; rw [Set.mem_smul_set_iff_inv_smul_mem, mem_fixedBy, mem_fixedBy, mul_smul, mul_smul,
    smul_eq_iff_eq_inv_smul, eq_comm]

/-- Any nonzero power `h ^ n` of a hyperbolic `h` has the same ideal fixed-point set as `h`. -/
theorem fixedBy_zpow_eq_of_isHyperbolic {h : PSL(2, ℝ)} (hh : IsHyperbolic h) {n : ℤ}
    (hn : n ≠ 0) : fixedBy (OnePoint ℝ) (h ^ n) = fixedBy (OnePoint ℝ) h := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> have hm : m ≠ 0 := by rintro rfl; exact hn (by simp)
  · simpa only [zpow_natCast] using (isHyperbolic_pow_and_fixedBy_eq hh hm).2
  · have hinv : fixedBy (OnePoint ℝ) (h ^ (-(m : ℤ))) = fixedBy (OnePoint ℝ) (h ^ m) := by
      ext ξ; rw [_root_.zpow_neg, zpow_natCast, mem_fixedBy, mem_fixedBy, inv_smul_eq_iff, eq_comm]
    exact hinv.trans (isHyperbolic_pow_and_fixedBy_eq hh hm).2

/-- **Real diagonalizability characterization of hyperbolic elements**: an element `g : PSL(2, ℝ)`
is hyperbolic if and only if `g ≠ 1` and some lift `A ∈ SL(2, ℝ)` is diagonalizable over `ℝ`. -/
theorem isHyperbolic_iff_ne_one_and_exists_conj_diagonal {g : PSL(2, ℝ)} :
    IsHyperbolic g ↔
      g ≠ 1 ∧ ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = g ∧
        ∃ P : GL (Fin 2) ℝ,
          Matrix.IsDiag ((P : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) *
            ((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  constructor
  · intro hg
    obtain ⟨σ, s, _, rfl⟩ := isHyperbolic_iff_exists_conj_dilation.mp hg
    obtain ⟨S, rfl⟩ := QuotientGroup.mk_surjective σ
    refine ⟨hg.ne_one, S * dilation s * S⁻¹, by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv],
      (S⁻¹ : GL (Fin 2) ℝ), ?_⟩
    have hconj : (((S⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((S * dilation s * S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        (((S⁻¹ : GL (Fin 2) ℝ)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) =
        (dilation s : Matrix (Fin 2) (Fin 2) ℝ) := by
      let Sm : Matrix (Fin 2) (Fin 2) ℝ := S
      let Smi : Matrix (Fin 2) (Fin 2) ℝ := ((S⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      have hS1 : Smi * Sm = 1 := by simp [Smi, Sm]
      have hSinv : ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Smi := by
        have hm : Sm * ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          rw [show Sm = (S : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
            ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
        calc ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
            = (Smi * Sm) * ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
              rw [hS1, Matrix.one_mul]
          _ = Smi := by rw [Matrix.mul_assoc, hm, Matrix.mul_one]
      rw [inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hSinv]
      change Smi * (Sm * (dilation s : Matrix (Fin 2) (Fin 2) ℝ) * Smi) * Sm = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS1, Matrix.one_mul, Matrix.mul_assoc, hS1,
        Matrix.mul_one]
    rw [hconj]; intro i j hij; fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.SpecialLinearGroup.coe_dilation]
  · rintro ⟨hne, A, rfl, P, hdiag⟩
    let Pm : Matrix (Fin 2) (Fin 2) ℝ := P
    let Pmi : Matrix (Fin 2) (Fin 2) ℝ := (P⁻¹ : GL (Fin 2) ℝ)
    have hP1 : Pmi * Pm = 1 := by simp [Pmi, Pm]
    have hP2 : Pm * Pmi = 1 := by simp [Pmi, Pm]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Pm * (A : Matrix (Fin 2) (Fin 2) ℝ) * Pmi
    have h01 : D 0 1 = 0 := hdiag (by decide); have h10 : D 1 0 = 0 := hdiag (by decide)
    have hdet : D 0 0 * D 1 1 = 1 := by
      have hd : D.det = 1 := by
        dsimp only [D]
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hP2,
          Matrix.det_one, one_mul, A.det_coe]
      simpa [Matrix.det_fin_two, h01, h10] using hd
    have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = D 0 0 + D 1 1 := by
      have htc : D.trace = (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by
        dsimp only [D]; rw [Matrix.trace_mul_cycle, hP1, Matrix.one_mul]
      rw [← htc, Matrix.trace_fin_two]
    have hd0_ne : D 0 0 ^ 2 ≠ 1 := fun hsq ↦ hne <| by
      have h11 : D 1 1 = D 0 0 := by linear_combination D 0 0 * hdet - D 1 1 * hsq
      have hD_scal : D = D 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h01, h10]
      have hA_scal : (A : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (D 0 0) := by
        have hPmD : Pmi * D * Pm = (A : Matrix (Fin 2) (Fin 2) ℝ) := by
          dsimp only [D]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP1, Matrix.one_mul,
            Matrix.mul_assoc, hP1, Matrix.mul_one]
        rw [← hPmD, hD_scal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP1]
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
      exact ⟨D 0 0, by simpa using hsq, hA_scal.symm⟩
    have hdiff_ne : D 0 0 - D 1 1 ≠ 0 := fun h ↦ hd0_ne (by linear_combination hdet + D 0 0 * h)
    have hsq_gt : 4 < (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 := by
      have hiden : (D 0 0 + D 1 1) ^ 2 = (D 0 0 - D 1 1) ^ 2 + 4 := by linear_combination 4 * hdet
      rw [htr, hiden]; linarith [sq_pos_of_ne_zero hdiff_ne]
    rw [isHyperbolic_mk_iff_two_lt_abs_trace, ← sq_lt_sq₀ (by positivity) (abs_nonneg _), sq_abs]
    linarith

/-! ### 3. Finite, Boundary-Fixing, and Commutative Fuchsian Subgroups -/

private lemma exists_finset_lift_of_finite (Γ : Subgroup PSL(2, ℝ)) [Finite Γ] :
    ∃ F : Finset SL(2, ℝ), (1 : SL(2, ℝ)) ∈ F ∧ ∀ A : SL(2, ℝ), A ∈ F ↔ (A : PSL(2, ℝ)) ∈ Γ := by
  classical
  let Γtilde : Set SL(2, ℝ) := {A : SL(2, ℝ) | (A : PSL(2, ℝ)) ∈ Γ}
  have hfin : Γtilde.Finite := by
    have hsub : Γtilde ⊆ ⋃ g : Γ, (QuotientGroup.mk ⁻¹' {(g : PSL(2, ℝ))} : Set SL(2, ℝ)) :=
      fun A hA ↦ Set.mem_iUnion.mpr ⟨⟨A, hA⟩, rfl⟩
    refine (Set.finite_iUnion fun g : Γ ↦ ?_).subset hsub
    obtain ⟨A₀, hA₀⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℝ))
    refine ((Set.finite_singleton A₀).insert (-A₀)).subset fun A hA ↦ ?_
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases mk_eq_mk_iff.mp ((Set.mem_singleton_iff.mp hA).trans hA₀.symm) with rfl | hneg
    · exact Or.inr rfl
    · exact Or.inl (by rw [hneg, neg_neg])
  exact ⟨hfin.toFinset, hfin.mem_toFinset.mpr Γ.one_mem, fun _ ↦ hfin.mem_toFinset⟩

private lemma exists_invariant_posDef_matrix_of_finset {Γ : Subgroup PSL(2, ℝ)}
    {F : Finset SL(2, ℝ)} (h1F : (1 : SL(2, ℝ)) ∈ F)
    (hmemF : ∀ A : SL(2, ℝ), A ∈ F ↔ (A : PSL(2, ℝ)) ∈ Γ) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 ∧
      M 1 0 = M 0 1 ∧
      ∀ A ∈ F, (A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * M * (A : Matrix (Fin 2) (Fin 2) ℝ) = M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    ∑ A ∈ F, (A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (A : Matrix (Fin 2) (Fin 2) ℝ)
  let Q (N : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) : ℝ :=
    u ^ 2 * N 0 0 + 2 * u * v * N 0 1 + v ^ 2 * N 1 1
  have hM_quad : ∀ u v : ℝ, u ^ 2 + v ^ 2 ≤ Q M u v := fun u v ↦ by
    have hsum : Q M u v =
        ∑ A ∈ F, Q ((A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (A : Matrix (Fin 2) (Fin 2) ℝ)) u v := by
      simp only [Q, M, Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    have h1 : u ^ 2 + v ^ 2 = Q (((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) u v := by simp [Q]
    rw [h1, hsum]
    refine Finset.single_le_sum (s := F) (f := fun A : SL(2, ℝ) ↦
        Q ((A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (A : Matrix (Fin 2) (Fin 2) ℝ)) u v)
      (fun A _ ↦ ?_) h1F
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (A 0 0 * u + A 0 1 * v), sq_nonneg (A 1 0 * u + A 1 1 * v)]
  have hM00 : 0 < M 0 0 := by linarith [hM_quad 1 0]
  have hMdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    have h := hM_quad (-M 0 1) (M 0 0)
    have hpos : 0 < (-M 0 1) ^ 2 + M 0 0 ^ 2 := by nlinarith [sq_pos_of_pos hM00]
    dsimp only [Q] at h; nlinarith
  have hM10 : M 1 0 = M 0 1 := by
    simp only [M, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨M, hM00, hMdet, hM10, fun A hA ↦ ?_⟩
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * M * (A : Matrix (Fin 2) (Fin 2) ℝ) =
      ∑ B ∈ F, ((B * A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        ((B * A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [M, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun B _ ↦ by simp [Matrix.mul_assoc, Matrix.transpose_mul]
  rw [hmul]
  refine Finset.sum_bij (fun B _ ↦ B * A)
    (fun B hB ↦ (hmemF _).mpr <| by
      rw [QuotientGroup.mk_mul]; exact Γ.mul_mem ((hmemF B).mp hB) ((hmemF A).mp hA))
    (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun B hB ↦ ⟨B * A⁻¹, (hmemF _).mpr (by
      simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using
        Γ.mul_mem ((hmemF B).mp hB) (Γ.inv_mem ((hmemF A).mp hA))), by group⟩)
    (fun _ _ ↦ rfl)

/-- **Cartan fixed-point theorem for finite subgroups of `PSL(2, ℝ)`**: every finite subgroup of
`PSL(2, ℝ)` fixes at least one point in the upper half-plane `ℍ`. -/
theorem exists_smul_eq_self_of_finite (Γ : Subgroup PSL(2, ℝ)) [Finite Γ] :
    ∃ z : ℍ, ∀ g : Γ, g • z = z := by
  obtain ⟨F, h1F, hmemF⟩ := exists_finset_lift_of_finite Γ
  obtain ⟨M, hM00_pos, hM_det_pos, hM10, hM_inv⟩ :=
    exists_invariant_posDef_matrix_of_finset h1F hmemF
  let disc : ℝ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
  have hdisc_pos : 0 < disc := Real.sqrt_pos.mpr hM_det_pos
  have hM00C : (M 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM00_pos.ne'
  let z₀ : ℍ := ⟨((-M 0 1 : ℝ) + Complex.I * disc) / M 0 0, by
    have him : ((((-M 0 1 : ℝ) + Complex.I * disc) / (M 0 0 : ℂ))).im = disc / M 0 0 := by
      simp [Complex.div_ofReal_im]
    exact him ▸ div_pos hdisc_pos hM00_pos⟩
  have hdisc_sq : (disc : ℂ) ^ 2 = (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hM_det_pos.le
  have hz₀_quad : (M 0 0 : ℂ) * (z₀ : ℂ) ^ 2 + 2 * (M 0 1 : ℂ) * (z₀ : ℂ) + (M 1 1 : ℂ) = 0 := by
    change (M 0 0 : ℂ) * (((-M 0 1 : ℝ) + Complex.I * disc) / M 0 0) ^ 2 +
      2 * (M 0 1 : ℂ) * (((-M 0 1 : ℝ) + Complex.I * disc) / M 0 0) + (M 1 1 : ℂ) = 0
    have hnum : (((-M 0 1 : ℝ) : ℂ) + Complex.I * disc) ^ 2 +
        2 * (M 0 1 : ℂ) * (((-M 0 1 : ℝ) : ℂ) + Complex.I * disc) +
        (M 0 0 : ℂ) * (M 1 1 : ℂ) = 0 := by
      push_cast
      calc (-(M 0 1 : ℂ) + Complex.I * disc) ^ 2 +
            2 * (M 0 1 : ℂ) * (-(M 0 1 : ℂ) + Complex.I * disc) + (M 0 0 : ℂ) * (M 1 1 : ℂ)
          = (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) ^ 2 + Complex.I ^ 2 * (disc : ℂ) ^ 2 := by ring
        _ = 0 := by rw [Complex.I_sq, hdisc_sq]; ring
    calc (M 0 0 : ℂ) * (((-M 0 1 : ℝ) + Complex.I * disc) / M 0 0) ^ 2 +
          2 * (M 0 1 : ℂ) * (((-M 0 1 : ℝ) + Complex.I * disc) / M 0 0) + (M 1 1 : ℂ)
        = ((((-M 0 1 : ℝ) : ℂ) + Complex.I * disc) ^ 2 +
            2 * (M 0 1 : ℂ) * (((-M 0 1 : ℝ) : ℂ) + Complex.I * disc) +
            (M 0 0 : ℂ) * (M 1 1 : ℂ)) / M 0 0 := by field_simp [hM00C]
      _ = 0 := by rw [hnum, zero_div]
  refine ⟨z₀, fun g ↦ ?_⟩
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℝ))
  have hAinv := hM_inv A ((hmemF A).mpr (hA ▸ g.property))
  let w : ℍ := A • z₀
  rw [Subgroup.smul_def, show (g : PSL(2, ℝ)) • z₀ = w by rw [← hA]; rfl]
  have hw_coe : (w : ℂ) = (A 0 0 * (z₀ : ℂ) + A 0 1) / (A 1 0 * (z₀ : ℂ) + A 1 1) := by
    simp [w, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hden : (A 1 0 : ℂ) * (z₀ : ℂ) + (A 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z₀
  have hw_quad : (M 0 0 : ℂ) * (w : ℂ) ^ 2 + 2 * (M 0 1 : ℂ) * (w : ℂ) + (M 1 1 : ℂ) = 0 := by
    have h00eq := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 0) hAinv
    have h01eq := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) hAinv
    have h11eq := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 1 1) hAinv
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hM10] at h00eq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hM10] at h01eq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hM10] at h11eq
    have h00C : ((A 0 0 * M 0 0 + A 1 0 * M 0 1) * A 0 0 +
        (A 0 0 * M 0 1 + A 1 0 * M 1 1) * A 1 0 : ℂ) = (M 0 0 : ℂ) := by exact_mod_cast h00eq
    have h01C : ((A 0 0 * M 0 0 + A 1 0 * M 0 1) * A 0 1 +
        (A 0 0 * M 0 1 + A 1 0 * M 1 1) * A 1 1 : ℂ) = (M 0 1 : ℂ) := by exact_mod_cast h01eq
    have h11C : ((A 0 1 * M 0 0 + A 1 1 * M 0 1) * A 0 1 +
        (A 0 1 * M 0 1 + A 1 1 * M 1 1) * A 1 1 : ℂ) = (M 1 1 : ℂ) := by exact_mod_cast h11eq
    rw [hw_coe]; generalize (z₀ : ℂ) = zc at hz₀_quad hden ⊢
    have hmul0 : (M 0 0 : ℂ) * (A 0 0 * zc + A 0 1) ^ 2 +
        2 * (M 0 1 : ℂ) * (A 0 0 * zc + A 0 1) * (A 1 0 * zc + A 1 1) +
        (M 1 1 : ℂ) * (A 1 0 * zc + A 1 1) ^ 2 = 0 := by
      linear_combination zc ^ 2 * h00C + 2 * zc * h01C + h11C + hz₀_quad
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ (pow_ne_zero 2 hden) hden,
      div_add' _ _ _ (mul_ne_zero (pow_ne_zero 2 hden) hden), div_eq_zero_iff]
    left; linear_combination (A 1 0 * zc + A 1 1) * hmul0
  have hconj : starRingEnd ℂ (z₀ : ℂ) = ((-M 0 1 : ℝ) - Complex.I * disc) / M 0 0 := by
    apply Complex.ext <;> [simp [z₀, Complex.div_ofReal_re]; simp [z₀, Complex.div_ofReal_im]]
  have hsum : (z₀ : ℂ) + starRingEnd ℂ (z₀ : ℂ) = -2 * (M 0 1 : ℂ) / (M 0 0 : ℂ) := by
    rw [hconj]; change (((-M 0 1 : ℝ) + Complex.I * disc) / M 0 0) +
      (((-M 0 1 : ℝ) - Complex.I * disc) / M 0 0) = _
    field_simp [hM00C]; push_cast; ring
  have hprod : (z₀ : ℂ) * starRingEnd ℂ (z₀ : ℂ) = (M 1 1 : ℂ) / (M 0 0 : ℂ) := by
    rw [hconj]; change (((-M 0 1 : ℝ) + Complex.I * disc) / M 0 0) *
      (((-M 0 1 : ℝ) - Complex.I * disc) / M 0 0) = _
    field_simp [hM00C]
    calc (((-M 0 1 : ℝ) : ℂ) + Complex.I * disc) * (((-M 0 1 : ℝ) : ℂ) - Complex.I * disc)
        = (M 0 1 : ℂ) ^ 2 - Complex.I ^ 2 * (disc : ℂ) ^ 2 := by push_cast; ring
      _ = (M 0 0 : ℂ) * (M 1 1 : ℂ) := by rw [Complex.I_sq, hdisc_sq]; ring
  have hfac : (M 0 0 : ℂ) * ((w : ℂ) - (z₀ : ℂ)) * ((w : ℂ) - starRingEnd ℂ (z₀ : ℂ)) = 0 := by
    calc (M 0 0 : ℂ) * ((w : ℂ) - (z₀ : ℂ)) * ((w : ℂ) - starRingEnd ℂ (z₀ : ℂ))
        = (M 0 0 : ℂ) * ((w : ℂ) ^ 2 - ((z₀ : ℂ) + starRingEnd ℂ (z₀ : ℂ)) * (w : ℂ) +
            (z₀ : ℂ) * starRingEnd ℂ (z₀ : ℂ)) := by ring
      _ = (M 0 0 : ℂ) * (w : ℂ) ^ 2 + 2 * (M 0 1 : ℂ) * (w : ℂ) + (M 1 1 : ℂ) := by
          rw [hsum, hprod]; field_simp [hM00C]; ring
      _ = 0 := hw_quad
  rcases mul_eq_zero.mp hfac with hm | hconj_eq
  · exact UpperHalfPlane.coe_injective (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hM00C))
  · have him := congrArg Complex.im (sub_eq_zero.mp hconj_eq)
    simp only [UpperHalfPlane.coe_im, Complex.conj_im] at him; linarith [w.im_pos, z₀.im_pos]

/-- Every finite subgroup of `PSL(2, ℝ)` is cyclic. -/
theorem isCyclic_of_finite (Γ : Subgroup PSL(2, ℝ)) [Finite Γ] : IsCyclic Γ := by
  obtain ⟨z, hz⟩ := exists_smul_eq_self_of_finite Γ
  have htop : stabilizer Γ z = ⊤ := eq_top_iff.mpr fun g _ ↦ hz g
  have hcyc : IsCyclic (stabilizer Γ z) := Subgroup.isCyclic_stabilizer Γ z
  exact isCyclic_of_surjective _ ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).surjective

private lemma false_of_dilation_mem_of_upperTri {Γ' : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ']
    {s : ℝ} (hs : s ≠ 0) (hD : (dilation s : PSL(2, ℝ)) ∈ Γ')
    {X : SL(2, ℝ)} (hX : (X : PSL(2, ℝ)) ∈ Γ') (h10 : X 1 0 = 0) (h01 : X 0 1 ≠ 0) : False := by
  let C : SL(2, ℝ) := ⁅dilation s, X⁆
  set w : ℝ := (Real.exp s - 1) * X 0 0 * X 0 1
  have hCmem : (C : PSL(2, ℝ)) ∈ Γ' := by
    simp only [C, commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact Γ'.mul_mem (Γ'.mul_mem (Γ'.mul_mem hD hX) (Γ'.inv_mem hD)) (Γ'.inv_mem hX)
  have hdetX : X 0 0 * X 1 1 = 1 := by
    have h := X.det_coe; rw [Matrix.det_fin_two, h10] at h; linarith
  have hCeq : C = Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) w := by
    have hmul : C = dilation s * X * dilation (-s) * X⁻¹ := by
      simp [C, commutatorElement_def, Matrix.SpecialLinearGroup.dilation_inv]
    refine Subtype.ext (Matrix.ext <| Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
      rw [hmul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [Matrix.SpecialLinearGroup.dilation_conj_apply_zero_zero,
        Matrix.SpecialLinearGroup.dilation_conj_apply_zero_one,
        Matrix.SpecialLinearGroup.dilation_conj_apply_one_zero,
        Matrix.SpecialLinearGroup.dilation_conj_apply_one_one,
        Matrix.SpecialLinearGroup.transvection_coe, h10, hdetX, w] <;>
      [ring; linarith]
  have hw_ne : w ≠ 0 := mul_ne_zero (mul_ne_zero
    (by rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact hs)
    (left_ne_zero_of_mul_eq_one hdetX)) h01
  let ε : ℤ := if 0 < s then -1 else 1
  have hεs : (ε : ℝ) * s = -|s| := by
    by_cases hp : 0 < s <;> [simp [ε, hp, abs_of_pos hp];
      simp [ε, hp, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hs)]]
  let M (n : ℕ) : SL(2, ℝ) := dilation ((n * ε : ℤ) * s) * C * dilation (-((n * ε : ℤ) * s))
  have hMmem : ∀ n, (M n : PSL(2, ℝ)) ∈ Γ' := fun n ↦ by
    have hpow : (dilation ((n * ε : ℤ) * s) : PSL(2, ℝ)) ∈ Γ' := by
      rw [← Matrix.SpecialLinearGroup.dilation_zpow, QuotientGroup.mk_zpow]; exact Γ'.zpow_mem hD _
    simp only [M, ← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
    exact Γ'.mul_mem (Γ'.mul_mem hpow hCmem) (Γ'.inv_mem hpow)
  have hM01 : ∀ n, M n 0 1 = (Real.exp (-|s|)) ^ n * w := fun n ↦ by
    simp only [M, Matrix.SpecialLinearGroup.dilation_conj_apply_zero_one, hCeq,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
      Matrix.one_apply_ne zero_ne_one, zero_add, Matrix.single_apply_same, ← Real.exp_natCast_mul]
    congr 2; push_cast; rw [mul_assoc, hεs]
  have hMtend : Tendsto M atTop (𝓝 (1 : SL(2, ℝ))) := by
    rw [(⟨rfl⟩ : Topology.IsInducing (fun A : SL(2, ℝ) ↦ fun i j ↦
      (A : Matrix (Fin 2) (Fin 2) ℝ) i j)).tendsto_nhds_iff]
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    fin_cases i <;> fin_cases j <;> dsimp only [Function.comp_def]
    · simp [M, hCeq, Matrix.SpecialLinearGroup.dilation_conj_apply_zero_zero,
        Matrix.SpecialLinearGroup.transvection_coe]
    · have hlim : Tendsto (fun n ↦ (Real.exp (-|s|)) ^ n * w) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hs)))).mul_const w
      change Tendsto (fun n ↦ (M n : Matrix (Fin 2) (Fin 2) ℝ) 0 1) atTop
        (𝓝 (((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1))
      rw [show ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 by simp]
      exact hlim.congr (fun n ↦ (hM01 n).symm)
    · simp [M, hCeq, Matrix.SpecialLinearGroup.dilation_conj_apply_one_zero,
        Matrix.SpecialLinearGroup.transvection_coe]
    · simp [M, hCeq, Matrix.SpecialLinearGroup.dilation_conj_apply_one_one,
        Matrix.SpecialLinearGroup.transvection_coe]
  obtain ⟨n, hn⟩ := (Subgroup.eventually_mk_eq_of_tendsto hMmem Γ'.one_mem hMtend).exists
  rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hn
  exact mul_ne_zero (pow_ne_zero n (Real.exp_ne_zero _)) hw_ne
    (hM01 n ▸ (by rcases hn with h | h <;> simp [h] : M n 0 1 = 0))

private noncomputable def dilationAddChar : AddChar ℝ PSL(2, ℝ) where
  toFun s := (dilation s : PSL(2, ℝ))
  map_zero_eq_one' := by simp [Matrix.SpecialLinearGroup.dilation_zero]
  map_add_eq_mul' s t := by rw [Matrix.SpecialLinearGroup.dilation_add, QuotientGroup.mk_mul]

private lemma dilationAddChar_injective : Function.Injective dilationAddChar := fun s t h ↦ by
  rcases mk_eq_mk_iff.mp h with h1 | h1
  · have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h1
    simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val_zero] at h00
    linarith [Real.exp_injective h00.symm]
  · have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h1
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val_zero] at h00
    linarith [Real.exp_pos (t / 2), Real.exp_pos (s / 2)]

private lemma continuous_dilationAddChar : Continuous dilationAddChar := by
  have h : Continuous fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show (fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun s ↦ ![![Real.exp (s / 2), 0], ![0, Real.exp (-(s / 2))]] by
      ext s i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_dilation]]
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
  exact continuous_quot_mk.comp (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr h)

private lemma isCyclic_of_discrete_le_range_addChar {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] (φ : AddChar ℝ PSL(2, ℝ)) (hφ_inj : Function.Injective φ)
    (hφ_cont : Continuous φ) (hmem : ∀ g ∈ Γ, ∃ x : ℝ, φ x = g) : IsCyclic Γ := by
  let A : AddSubgroup ℝ := (Γ.toAddSubgroup).comap φ.toAddMonoidHom
  have hA_disc : DiscreteTopology A := DiscreteTopology.of_continuous_injective
    (f := fun x : A ↦ (⟨φ x.val, x.property⟩ : Γ))
    (continuous_induced_rng.mpr (hφ_cont.comp continuous_subtypeVal))
    fun _ _ h ↦ Subtype.ext (hφ_inj (congrArg Subtype.val h))
  have hA_cyc : IsAddCyclic A := AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hA_disc
  let e : Multiplicative A ≃* Γ :=
    { toFun := fun x ↦ ⟨φ (Multiplicative.toAdd x).val, (Multiplicative.toAdd x).property⟩
      invFun := fun g ↦ Multiplicative.ofAdd ⟨(hmem g.val g.property).choose, by
        change φ (hmem g.val g.property).choose ∈ Γ; rw
          [(hmem g.val g.property).choose_spec]; exact g.property⟩
      left_inv := fun x ↦ Multiplicative.toAdd.injective (Subtype.ext
        (hφ_inj (hmem _ (Multiplicative.toAdd x).property).choose_spec))
      right_inv := fun g ↦ Subtype.ext (hmem g.val g.property).choose_spec
      map_mul' := fun _ _ ↦ Subtype.ext (φ.map_add_eq_mul _ _) }
  exact isCyclic_of_surjective e e.surjective

private noncomputable def conjSubgroupEquiv (σ : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    Γ ≃* (ConjAct.toConjAct σ • Γ : Subgroup PSL(2, ℝ)) where
  toFun g := ⟨σ * g.val * σ⁻¹, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
    change (ConjAct.toConjAct σ)⁻¹ • (σ * g.val * σ⁻¹) ∈ Γ
    rw [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul]; simp [mul_assoc])⟩
  invFun g := ⟨σ⁻¹ * g.val * σ, by
    have hg := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp g.property
    change (ConjAct.toConjAct σ)⁻¹ • g.val ∈ Γ at hg
    rwa [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv] at hg⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

/-- Every discrete subgroup of `PSL(2, ℝ)` fixing an ideal boundary point `ξ : OnePoint ℝ` is
cyclic (trivial, infinite cyclic parabolic, or infinite cyclic hyperbolic). -/
theorem isCyclic_of_discrete_smul_onePoint_eq_self (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] {ξ : OnePoint ℝ} (hξ : ∀ g ∈ Γ, g • ξ = ξ) : IsCyclic Γ := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℝ) ξ (∞ : OnePoint ℝ)
  let Γ' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct σ • Γ
  have hΓ'_disc : DiscreteTopology Γ' := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  have hΓ'_fix : ∀ g ∈ Γ', g • (∞ : OnePoint ℝ) = ∞ := fun g hg ↦ by
    have hg' : (σ⁻¹ * g * σ) • ξ = ξ := hξ _ ((conjSubgroupEquiv σ Γ).symm ⟨g, hg⟩).property
    have hconj : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
    rw [hconj, mul_smul, mul_smul, inv_smul_eq_iff.mpr hσ.symm, hg', hσ]
  suffices hcyc' : IsCyclic Γ' from
    isCyclic_of_surjective (conjSubgroupEquiv σ Γ).symm (conjSubgroupEquiv σ Γ).symm.surjective
  by_cases hhyp : ∃ d ∈ Γ', IsHyperbolic d
  · obtain ⟨d, hd_mem, hd_hyp⟩ := hhyp
    obtain ⟨η₁, η₂, hne, hη₁, hη₂⟩ := hd_hyp.exists_ne_fixedBy
    obtain ⟨η, hη_ne, hη_fix⟩ : ∃ η : OnePoint ℝ, η ≠ ∞ ∧ d • η = η := by
      by_cases h1 : η₁ = ∞
      · exact ⟨η₂, h1 ▸ hne.symm, hη₂⟩
      · exact ⟨η₁, h1, hη₁⟩
    obtain ⟨r, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hη_ne
    let τ : PSL(2, ℝ) := upperRightHom (-r)
    let Γ'' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct τ • Γ'
    have hΓ''_disc : DiscreteTopology Γ'' := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
    have hΓ''_fix_inf : ∀ g ∈ Γ'', g • (∞ : OnePoint ℝ) = ∞ := fun g hg ↦ by
      have hg' : (τ⁻¹ * g * τ) • (∞ : OnePoint ℝ) = ∞ :=
        hΓ'_fix _ ((conjSubgroupEquiv τ Γ').symm ⟨g, hg⟩).property
      have hconj : g = τ * (τ⁻¹ * g * τ) * τ⁻¹ := by group
      rw [hconj, mul_smul, mul_smul, show τ⁻¹ • (∞ : OnePoint ℝ) = ∞ by
        rw [inv_smul_eq_iff]; simp [τ], hg']; simp [τ]
    have hd''_mem : τ * d * τ⁻¹ ∈ Γ'' := ((conjSubgroupEquiv τ Γ') ⟨d, hd_mem⟩).property
    have hd''_hyp : IsHyperbolic (τ * d * τ⁻¹) :=
      (Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff τ d).mpr hd_hyp
    have hd''_fix0 : (τ * d * τ⁻¹) • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
      have hτr : τ • (r : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
        simp [τ, upperRightHom_smul_coe]
      rw [mul_smul, mul_smul, ← hτr, inv_smul_smul, hη_fix]
    obtain ⟨s, hs_eq⟩ := TauCeti.UpperHalfPlane.exists_eq_dilation_of_smul_zero_of_smul_infty
      hd''_fix0 (hΓ''_fix_inf _ hd''_mem)
    have hs0 : s ≠ 0 := fun h0 ↦ hd''_hyp.ne_one (by
      rw [hs_eq, h0, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one])
    have hΓ''_cyc : IsCyclic Γ'' := by
      refine isCyclic_of_discrete_le_range_addChar dilationAddChar dilationAddChar_injective
        continuous_dilationAddChar fun g hg ↦ ?_
      obtain ⟨X, rfl⟩ := QuotientGroup.mk_surjective g
      have h10 : X 1 0 = 0 := (mk_smul_infty_eq_infty_iff X).mp (hΓ''_fix_inf _ hg)
      have h01 : X 0 1 = 0 := by
        by_contra hne0
        exact false_of_dilation_mem_of_upperTri hs0 (hs_eq ▸ hd''_mem) hg h10 hne0
      have hdet : X 0 0 * X 1 1 = 1 := by
        have h := X.det_coe; rw [Matrix.det_fin_two, h10, h01] at h; linarith
      rcases (left_ne_zero_of_mul_eq_one hdet).lt_or_gt with hneg | hpos
      · refine ⟨2 * Real.log (-X 0 0), ?_⟩
        have hd := Matrix.SpecialLinearGroup.eq_dilation_two_mul_log (A := -X)
          (by simp [h10]) (by simp [h01]) (by simpa using neg_pos.mpr hneg)
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at hd
        change (dilation (2 * Real.log (-X 0 0)) : PSL(2, ℝ)) = (X : PSL(2, ℝ))
        rw [← hd, mk_neg]
      · refine ⟨2 * Real.log (X 0 0), ?_⟩
        change (dilation (2 * Real.log (X 0 0)) : PSL(2, ℝ)) = (X : PSL(2, ℝ))
        rw [← Matrix.SpecialLinearGroup.eq_dilation_two_mul_log h10 h01 hpos]
    exact isCyclic_of_surjective (conjSubgroupEquiv τ Γ').symm
      (conjSubgroupEquiv τ Γ').symm.surjective
  · refine isCyclic_of_discrete_le_range_addChar upperRightHom upperRightHom_injective
      continuous_upperRightHom fun g hg ↦ ?_
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    have h10 : A 1 0 = 0 := (mk_smul_infty_eq_infty_iff A).mp (hΓ'_fix _ hg)
    have hnot : ¬ 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := fun hlt ↦
      hhyp ⟨(A : PSL(2, ℝ)), hg, (isHyperbolic_mk_iff_two_lt_abs_trace A).mpr hlt⟩
    have hdet : A 0 0 * A 1 1 = 1 := by
      have h := A.det_coe; rw [Matrix.det_fin_two, h10] at h; linarith
    have htr_le : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 ≤ 4 := by
      have hle : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := not_lt.mp hnot
      nlinarith [sq_abs (A : Matrix (Fin 2) (Fin 2) ℝ).trace,
        abs_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ).trace]
    have hsq0 : (A 0 0 - A 1 1) ^ 2 ≤ 0 := by rw [Matrix.trace_fin_two] at htr_le; nlinarith [hdet]
    have hd : A 0 0 = A 1 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    exact ⟨A 0 0 * A 0 1, (mk_eq_upperRightHom A h10 hd).symm⟩

/-- Every discrete commutative subgroup of `PSL(2, ℝ)` is cyclic. -/
theorem isCyclic_of_discrete_isMulCommutative (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [hcomm : IsMulCommutative Γ] : IsCyclic Γ := by
  by_cases hsub : Subsingleton Γ
  · exact inferInstance
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨g, hg1⟩ := exists_ne (1 : Γ)
    have hg1' : (g : PSL(2, ℝ)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
    rcases classification_trichotomy (g : PSL(2, ℝ)) with h1 | hell | hpar | hhyp
    · exact absurd h1 hg1'
    · obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isElliptic hell
      have htop : stabilizer Γ z = ⊤ := eq_top_iff.mpr fun h _ ↦ by
        have hc : (g : PSL(2, ℝ)) * h = h * g := congrArg Subtype.val (hcomm.is_comm.comm g h)
        have hfix : (g : PSL(2, ℝ)) • ((h : PSL(2, ℝ)) • z) = (h : PSL(2, ℝ)) • z := by
          rw [← mul_smul, hc, mul_smul, hz]
        by_contra hne; exact hg1' (eq_one_of_smul_eq_self_of_smul_eq_self hz hfix hne)
      have : IsCyclic (stabilizer Γ z) := Subgroup.isCyclic_stabilizer Γ z
      exact isCyclic_of_surjective _
        ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).surjective
    · refine isCyclic_of_discrete_smul_onePoint_eq_self Γ
        (ξ := parabolicFixedPoint (g : PSL(2, ℝ))) fun h hh ↦ ?_
      have hc : (g : PSL(2, ℝ)) * h = h * g := congrArg Subtype.val (hcomm.is_comm.comm g ⟨h, hh⟩)
      exact hpar.smul_eq_self_iff.mp
        (by rw [← mul_smul, hc, mul_smul, hpar.smul_parabolicFixedPoint])
    · obtain ⟨ξ, _, _, hξ, _⟩ := hhyp.exists_ne_fixedBy
      refine isCyclic_of_discrete_smul_onePoint_eq_self Γ (ξ := ξ) fun h hh ↦ ?_
      have hc : toPGL h * toPGL (g : PSL(2, ℝ)) = toPGL (g : PSL(2, ℝ)) * toPGL h := by
        rw [← map_mul, ← map_mul]
        exact congrArg (fun x : Γ ↦ toPGL (x : PSL(2, ℝ))) (hcomm.is_comm.comm ⟨h, hh⟩ g)
      simpa using ProjGenLinGroup.smul_eq_self_of_commute_toPGL_of_isHyperbolic hhyp hc ξ hξ

/-! ### 4. Characterizations of Elementary and Non-Elementary Subgroups -/

private lemma fixedBy_eq_pair_of_isHyperbolic {h : PSL(2, ℝ)} (hh : IsHyperbolic h)
    {ξ₁ ξ₂ : OnePoint ℝ} (hne : ξ₁ ≠ ξ₂) (hξ₁ : ξ₁ ∈ fixedBy (OnePoint ℝ) h)
    (hξ₂ : ξ₂ ∈ fixedBy (OnePoint ℝ) h) : fixedBy (OnePoint ℝ) h = {ξ₁, ξ₂} := by
  ext x; constructor
  · intro hx; by_contra hxnot
    have hsub : ({x, ξ₁, ξ₂} : Set (OnePoint ℝ)) ⊆ fixedBy (OnePoint ℝ) h := by
      rintro y (rfl | rfl | rfl) <;> assumption
    have h3 : ({x, ξ₁, ξ₂} : Set (OnePoint ℝ)).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp_all), Set.encard_pair hne]; norm_num
    have hcard : (3 : ENat) ≤ (fixedBy (OnePoint ℝ) h).encard := h3 ▸ Set.encard_le_encard hsub
    rw [hh.encard_fixedBy_eq_two] at hcard; norm_num at hcard
  · rintro (rfl | rfl) <;> assumption

private lemma virtuallyCyclic_discrete_cases (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hvc : Group.IsVirtuallyCyclic Γ) :
    Finite Γ ∨ (∃ ξ : OnePoint ℝ, ∀ γ ∈ Γ, γ • ξ = ξ) ∨
      (∃ (h : PSL(2, ℝ)) (ξ₁ ξ₂ : OnePoint ℝ),
        IsHyperbolic h ∧ h ∈ Γ ∧ ξ₁ ≠ ξ₂ ∧ h • ξ₁ = ξ₁ ∧ h • ξ₂ = ξ₂ ∧
          ∀ γ ∈ Γ, γ • ξ₁ ∈ ({ξ₁, ξ₂} : Set (OnePoint ℝ)) ∧
            γ • ξ₂ ∈ ({ξ₁, ξ₂} : Set (OnePoint ℝ))) := by
  obtain ⟨N, hNcyc, hNfi, hNnorm⟩ :=
    Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal Γ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
  rcases classification_trichotomy ((g : Γ) : PSL(2, ℝ)) with h1 | hell | hpar | hhyp
  · have hg1 : g = 1 := Subtype.ext (Subtype.ext h1)
    have hNbot : N = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      obtain ⟨k, hk⟩ := hg ⟨x, hx⟩; dsimp only at hk
      have hx1 : (⟨x, hx⟩ : N) = 1 := by rw [← hk, hg1, _root_.one_zpow]
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx1)
    have : (⊥ : Subgroup Γ).FiniteIndex := hNbot ▸ hNfi
    exact Or.inl (Subgroup.finiteIndex_bot_iff.mp this)
  · obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isElliptic hell
    have hsub : Set.range (fun k : ℤ ↦ ((g ^ k : N) : Γ)) ⊆ (stabilizer Γ z : Set Γ) := by
      rintro _ ⟨k, rfl⟩; exact (stabilizer Γ z).zpow_mem hz k
    have him : Subtype.val '' (Set.univ : Set N) ⊆ Set.range fun k : ℤ ↦ ((g ^ k : N) : Γ) := by
      rintro _ ⟨x, -, rfl⟩; obtain ⟨k, rfl⟩ := hg x; exact ⟨k, rfl⟩
    have hstab_fin : (stabilizer Γ z : Set Γ).Finite :=
      Set.finite_coe_iff.mpr (inferInstance : Finite (stabilizer Γ z))
    have hfin_N : Finite N := Set.finite_univ_iff.mp
      ((hstab_fin.subset hsub).subset him |>.of_finite_image Subtype.val_injective.injOn)
    exact Or.inl ((Subgroup.finite_iff_finite_and_finiteIndex N).mpr ⟨hfin_N, hNfi⟩)
  · refine Or.inr (Or.inl ⟨parabolicFixedPoint ((g : Γ) : PSL(2, ℝ)), fun γ hγ ↦ ?_⟩)
    obtain ⟨k, hk⟩ := hg ⟨⟨γ, hγ⟩ * (g : Γ) * ⟨γ, hγ⟩⁻¹, hNnorm.conj_mem (g : Γ) g.property ⟨γ, hγ⟩⟩
    have hkeq : γ * ((g : Γ) : PSL(2, ℝ)) * γ⁻¹ = ((g : Γ) : PSL(2, ℝ)) ^ k := by
      simpa using (congrArg (fun x : N ↦ ((x : Γ) : PSL(2, ℝ))) hk).symm
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [_root_.zpow_zero] at hkeq
      exact hpar.ne_one (by simpa [mul_assoc] using congrArg (fun x ↦ γ⁻¹ * x * γ) hkeq)
    have hp_conj := hpar.parabolicFixedPoint_conj γ
    rw [hkeq] at hp_conj
    have hfixk : (((g : Γ) : PSL(2, ℝ)) ^ k) • parabolicFixedPoint ((g : Γ) : PSL(2, ℝ)) =
        parabolicFixedPoint ((g : Γ) : PSL(2, ℝ)) :=
      (stabilizer PSL(2, ℝ) _).zpow_mem hpar.smul_parabolicFixedPoint k
    rw [← hp_conj]; exact ((hpar.zpow hk0).smul_eq_self_iff.mp hfixk).symm
  · obtain ⟨ξ₁, ξ₂, hne, hξ₁, hξ₂⟩ := hhyp.exists_ne_fixedBy
    have hF_eq := fixedBy_eq_pair_of_isHyperbolic hhyp hne hξ₁ hξ₂
    refine Or.inr (Or.inr ⟨((g : Γ) : PSL(2, ℝ)), ξ₁, ξ₂, hhyp, g.val.property, hne, hξ₁, hξ₂,
      fun γ hγ ↦ ?_⟩)
    obtain ⟨k, hk⟩ := hg ⟨⟨γ, hγ⟩ * (g : Γ) * ⟨γ, hγ⟩⁻¹, hNnorm.conj_mem (g : Γ) g.property ⟨γ, hγ⟩⟩
    have hkeq : γ * ((g : Γ) : PSL(2, ℝ)) * γ⁻¹ = ((g : Γ) : PSL(2, ℝ)) ^ k := by
      simpa using (congrArg (fun x : N ↦ ((x : Γ) : PSL(2, ℝ))) hk).symm
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [_root_.zpow_zero] at hkeq
      exact hhyp.ne_one (by simpa [mul_assoc] using congrArg (fun x ↦ γ⁻¹ * x * γ) hkeq)
    have hmem : ∀ ξ ∈ ({ξ₁, ξ₂} : Set (OnePoint ℝ)),
        γ • ξ ∈ ({ξ₁, ξ₂} : Set (OnePoint ℝ)) := fun ξ hξ ↦ by
      have hm : γ • ξ ∈ fixedBy (OnePoint ℝ) (γ * ((g : Γ) : PSL(2, ℝ)) * γ⁻¹) := by
        rw [fixedBy_conj_eq_smul]; exact Set.smul_mem_smul_set (hF_eq ▸ hξ)
      rwa [hkeq, fixedBy_zpow_eq_of_isHyperbolic hhyp hk0, hF_eq] at hm
    exact ⟨hmem ξ₁ (Set.mem_insert _ _), hmem ξ₂ (Set.mem_insert_of_mem _ rfl)⟩

/-- A Fuchsian group `Γ ≤ PSL(2, ℝ)` is elementary iff it is virtually cyclic. -/
theorem isElementary_iff_isVirtuallyCyclic (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    IsElementary Γ ↔ Group.IsVirtuallyCyclic Γ := by
  constructor
  · rintro (⟨z, hz⟩ | ⟨ξ, hξ⟩)
    · have : Finite (orbit Γ z) := hz
      have : Finite (Γ ⧸ stabilizer Γ z) := Finite.of_equiv _ (orbitEquivQuotientStabilizer Γ z)
      exact ⟨stabilizer Γ z, Subgroup.isCyclic_stabilizer Γ z,
        Subgroup.finiteIndex_of_finite_quotient⟩
    · have : Finite (orbit Γ ξ) := hξ
      let φ : Γ →* Equiv.Perm (orbit Γ ξ) := MulAction.toPermHom Γ (orbit Γ ξ)
      let K : Subgroup Γ := φ.ker
      let K' : Subgroup PSL(2, ℝ) := K.map Γ.subtype
      have : DiscreteTopology K' :=
        DiscreteTopology.of_subset inferInstance (Subgroup.map_subtype_le K)
      have hK'cyc : IsCyclic K' := isCyclic_of_discrete_smul_onePoint_eq_self K' (ξ := ξ) <| by
        rintro _ ⟨k, hk, rfl⟩; exact congrArg Subtype.val (congrArg
          (fun p : Equiv.Perm (orbit Γ ξ) ↦ p ⟨ξ, mem_orbit_self ξ⟩) (MonoidHom.mem_ker.mp hk))
      exact ⟨K, isCyclic_of_surjective _
          (K.equivMapOfInjective Γ.subtype Γ.subtype_injective).symm.surjective,
        Subgroup.finiteIndex_ker φ⟩
  · intro hvc
    rcases virtuallyCyclic_discrete_cases Γ hvc with
      hfin | ⟨ξ, hξ⟩ | ⟨_, ξ₁, ξ₂, _, _, _, _, _, hstab⟩
    · exact isElementary_of_finite Γ
    · exact Or.inr ⟨ξ, (Set.finite_singleton ξ).subset <| by
        rintro _ ⟨γ, rfl⟩; exact hξ γ.val γ.property⟩
    · exact Or.inr ⟨ξ₁, ((Set.finite_singleton ξ₂).insert ξ₁).subset <| by
        rintro _ ⟨γ, rfl⟩; exact (hstab γ.val γ.property).1⟩

/-- A Fuchsian group `Γ ≤ PSL(2, ℝ)` is non-elementary iff it is not virtually cyclic. -/
theorem isNonElementary_iff_not_isVirtuallyCyclic (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    IsNonElementary Γ ↔ ¬ Group.IsVirtuallyCyclic Γ :=
  not_congr (isElementary_iff_isVirtuallyCyclic Γ)

/-- A Fuchsian group `Γ ≤ PSL(2, ℝ)` is elementary iff it has a finite-index cyclic subgroup. -/
theorem isElementary_iff_exists_isCyclic_finiteIndex (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    IsElementary Γ ↔ ∃ H : Subgroup Γ, IsCyclic H ∧ H.FiniteIndex :=
  (isElementary_iff_isVirtuallyCyclic Γ).trans (Group.isVirtuallyCyclic_iff Γ)

/-- A Fuchsian group `Γ ≤ PSL(2, ℝ)` is non-elementary iff it has no finite-index cyclic
subgroup. -/
theorem isNonElementary_iff_not_exists_isCyclic_finiteIndex (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] : IsNonElementary Γ ↔ ¬ ∃ H : Subgroup Γ, IsCyclic H ∧ H.FiniteIndex :=
  not_congr (isElementary_iff_exists_isCyclic_finiteIndex Γ)

/-- A Fuchsian group `Γ ≤ PSL(2, ℝ)` is elementary iff it has a finite-index abelian
subgroup. -/
theorem isElementary_iff_exists_isMulCommutative_finiteIndex (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] :
    IsElementary Γ ↔ ∃ H : Subgroup Γ, IsMulCommutative H ∧ H.FiniteIndex := by
  rw [isElementary_iff_exists_isCyclic_finiteIndex]
  refine ⟨fun ⟨H, _, hfi⟩ ↦ ⟨H, inferInstance, hfi⟩, fun ⟨H, hcomm, hfi⟩ ↦ ?_⟩
  let H' : Subgroup PSL(2, ℝ) := H.map Γ.subtype
  let e : H ≃* H' := H.equivMapOfInjective Γ.subtype Γ.subtype_injective
  have : DiscreteTopology H' := DiscreteTopology.of_subset inferInstance (Subgroup.map_subtype_le H)
  have : IsMulCommutative H' := ⟨⟨fun a b ↦ by
    simpa [map_mul] using congrArg e (hcomm.is_comm.comm (e.symm a) (e.symm b))⟩⟩
  have hH'cyc : IsCyclic H' := isCyclic_of_discrete_isMulCommutative H'
  exact ⟨H, isCyclic_of_surjective _ e.symm.surjective, hfi⟩

/-- A torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` is elementary if and only if it is cyclic. -/
theorem isElementary_iff_isCyclic_of_isMulTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsElementary Γ ↔ IsCyclic Γ := by
  refine ⟨fun hΓ ↦ ?_, fun _ ↦ (isElementary_iff_isVirtuallyCyclic Γ).mpr inferInstance⟩
  rcases virtuallyCyclic_discrete_cases Γ ((isElementary_iff_isVirtuallyCyclic Γ).mp hΓ) with
    hfin | ⟨ξ, hξ⟩ | ⟨_, ξ₁, ξ₂, _, _, hne, _, _, hstab⟩
  · exact isCyclic_of_finite Γ
  · exact isCyclic_of_discrete_smul_onePoint_eq_self Γ fun γ hγ ↦ hξ γ hγ
  · refine isCyclic_of_discrete_smul_onePoint_eq_self Γ (ξ := ξ₁) fun γ hγ ↦ ?_
    rcases (hstab γ hγ).1 with hfix | hswap
    · exact hfix
    · have hswap₁ : γ • ξ₁ = ξ₂ := Set.mem_singleton_iff.mp hswap
      have hswap₂ : γ • ξ₂ = ξ₁ := (hstab γ hγ).2.elim id fun h22 ↦
        absurd (MulAction.injective γ (hswap₁.trans h22.symm)) hne
      obtain ⟨σ, hσ0, hσinf⟩ := OnePoint.exists_psl_smul_zero_infty_eq hne
      let γ' : PSL(2, ℝ) := σ⁻¹ * γ * σ
      have hγ'0 : γ' • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
        rw [show γ' = σ⁻¹ * γ * σ from rfl, mul_smul, mul_smul, hσ0, hswap₁, ← hσinf, inv_smul_smul]
      have hγ'inf : γ' • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
        rw [show γ' = σ⁻¹ * γ * σ from rfl, mul_smul, mul_smul, hσinf, hswap₂, ← hσ0, inv_smul_smul]
      obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective γ'
      have hA11 : A 1 1 = 0 := (mk_smul_zero_eq_infty_iff A).mp (hA ▸ hγ'0)
      have hA00 : A 0 0 = 0 := by
        simpa using ((mk_smul_infty_eq_coe_iff (A := A) (e := 0)).mp (hA ▸ hγ'inf)).2
      have hdet : A 0 1 * A 1 0 = -1 := by
        have h := A.det_coe; rw [Matrix.det_fin_two, hA00, hA11] at h; linarith
      have hAsq : A ^ 2 = -1 := Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sq, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11, hdet, mul_comm]
      have hγ'sq : γ' ^ 2 = 1 := by
        rw [← hA, ← QuotientGroup.mk_pow, hAsq, mk_neg, QuotientGroup.mk_one]
      have hγsq : (⟨γ, hγ⟩ : Γ) ^ 2 = 1 := Subtype.ext <| by
        calc γ ^ 2 = σ * γ' ^ 2 * σ⁻¹ := by simp [γ', sq]; group
          _ = 1 := by rw [hγ'sq]; simp
      have hγ1 : γ = 1 := congrArg Subtype.val (sq_eq_one.mp hγsq)
      have hγ'1 : γ' = 1 := by simp [γ', hγ1]
      rw [hγ'1, one_smul] at hγ'0; exact absurd hγ'0 (OnePoint.coe_ne_infty 0)

/-- A torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` is elementary if and only if it is
commutative. -/
theorem isElementary_iff_isMulCommutative_of_isMulTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsElementary Γ ↔ IsMulCommutative Γ :=
  (isElementary_iff_isCyclic_of_isMulTorsionFree Γ).trans
    ⟨fun _ ↦ inferInstance, fun _ ↦ isCyclic_of_discrete_isMulCommutative Γ⟩

/-- A torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` is non-elementary if and only if it is
non-abelian. -/
theorem isNonElementary_iff_not_isMulCommutative_of_isMulTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsNonElementary Γ ↔ ¬ IsMulCommutative Γ :=
  not_congr (isElementary_iff_isMulCommutative_of_isMulTorsionFree Γ)

private lemma exists_isHyperbolic_of_isNonElementary {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) : ∃ h ∈ Γ, IsHyperbolic h := by
  by_contra hnone; push Not at hnone
  by_cases hbot : Γ = ⊥
  · rw [hbot] at hΓ; exact hΓ (isElementary_of_finite ⊥)
  · by_cases hpar : ∃ p ∈ Γ, IsParabolic p
    · obtain ⟨p, hp_mem, hp_par⟩ := hpar
      set ξ : OnePoint ℝ := parabolicFixedPoint p
      obtain ⟨h, hh_mem, hh_ne⟩ : ∃ h ∈ Γ, h • ξ ≠ ξ := by
        by_contra hfix; push Not at hfix
        exact hΓ (Or.inr ⟨ξ, (Set.finite_singleton ξ).subset
          (by rintro _ ⟨g, rfl⟩; exact hfix g.val g.property)⟩)
      obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℝ) ξ (∞ : OnePoint ℝ)
      let p' : PSL(2, ℝ) := σ * p * σ⁻¹; let h' : PSL(2, ℝ) := σ * h * σ⁻¹
      have hp'_par : IsParabolic p' := (isParabolic_conj_iff σ p).mpr hp_par
      have hp'_fix : p' • (∞ : OnePoint ℝ) = ∞ := by
        rw [← hσ, show p' • (σ • ξ) = σ • (p • ξ) by simp [p', mul_smul],
          hp_par.smul_parabolicFixedPoint]
      obtain ⟨w, hw0, hp'eq⟩ := (isParabolic_iff_exists_eq_upperRightHom hp'_fix).mp hp'_par
      have hh'_ne : h' • (∞ : OnePoint ℝ) ≠ ∞ := fun heq ↦ hh_ne <| by
        rw [← hσ, ← inv_smul_eq_iff] at heq; simpa [h', mul_smul] using congrArg (σ⁻¹ • ·) heq
      obtain ⟨H, hH⟩ := QuotientGroup.mk_surjective h'
      have hH10 : H 1 0 ≠ 0 := fun h0 ↦ hh'_ne (hH ▸ (mk_smul_infty_eq_infty_iff H).mpr h0)
      let n : ℤ := ⌈(3 + |H 0 0 + H 1 1|) / |w * H 1 0|⌉
      have hden_pos : 0 < |w * H 1 0| := abs_pos.mpr (mul_ne_zero hw0 hH10)
      have hn_ge : (3 + |H 0 0 + H 1 1|) / |w * H 1 0| ≤ n := Int.le_ceil _
      have hmul_ge : 3 + |H 0 0 + H 1 1| ≤ |(n : ℝ) * w * H 1 0| := by
        have h1 := (div_le_iff₀ hden_pos).mp hn_ge
        rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (le_trans (div_nonneg (by positivity)
          hden_pos.le) hn_ge), ← abs_mul w (H 1 0)]; exact h1
      let P : SL(2, ℝ) := Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (n * w)
      have hP_mk : (P : PSL(2, ℝ)) = p' ^ n := by
        rw [show p' ^ n = upperRightHom (n * w) by
          rw [hp'eq, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow], upperRightHom_apply]
      have hPH_tr : ((P * H : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
          (H 0 0 + H 1 1) + (n : ℝ) * w * H 1 0 := by
        simp only [P, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.transvection_coe,
          Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]; norm_num; ring
      have hPH_hyp : IsHyperbolic ((P * H : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [isHyperbolic_mk_iff_two_lt_abs_trace, hPH_tr]
        have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * w * H 1 0) (-(H 0 0 + H 1 1))
        rw [sub_neg_eq_add, abs_neg, add_comm ((n : ℝ) * w * H 1 0)] at htri; linarith
      have hconj_eq : σ⁻¹ * ((P * H : SL(2, ℝ)) : PSL(2, ℝ)) * σ = p ^ n * h := by
        rw [QuotientGroup.mk_mul, hP_mk, hH]; simp only [p', h', conj_zpow]; group
      exact hnone _ (Γ.mul_mem (Γ.zpow_mem hp_mem n) hh_mem)
        (hconj_eq ▸ (Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff' σ _).mpr hPH_hyp)
    · obtain ⟨g, hg_mem, hg1⟩ : ∃ g ∈ Γ, g ≠ 1 := by
        by_contra h1; push Not at h1; exact hbot (eq_bot_iff.mpr h1)
      have hg_ell : IsElliptic g := by
        rcases classification_trichotomy g with h1 | hell | hp | hh
        · exact absurd h1 hg1
        · exact hell
        · exact absurd ⟨g, hg_mem, hp⟩ hpar
        · exact absurd hh (hnone g hg_mem)
      obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isElliptic hg_ell
      obtain ⟨h, hh_mem, hh_ne⟩ : ∃ h ∈ Γ, h • z ≠ z := by
        by_contra hfix; push Not at hfix
        exact hΓ (Or.inl ⟨z, (Set.finite_singleton z).subset
          (by rintro _ ⟨k, rfl⟩; exact hfix k.val k.property)⟩)
      obtain ⟨G, rfl⟩ := QuotientGroup.mk_surjective g
      obtain ⟨H, rfl⟩ := QuotientGroup.mk_surjective h
      have hcomm_hyp : IsHyperbolic ((⁅G, H⁆ : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [isHyperbolic_mk_iff_two_lt_abs_trace]
        exact (Matrix.SpecialLinearGroup.two_lt_trace_commutatorElement_of_smul_eq_self
          hz hg1 hh_ne).trans_le (le_abs_self _)
      have hcomm_mem : ((⁅G, H⁆ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ := by
        simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg_mem hh_mem) (Γ.inv_mem hg_mem)) (Γ.inv_mem hh_mem)
      exact hnone _ hcomm_mem hcomm_hyp

private lemma exists_conj_disjoint_fixedBy {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ)
    {h₁ : PSL(2, ℝ)} (hh₁_hyp : IsHyperbolic h₁) :
    ∃ g ∈ Γ, Disjoint (g • fixedBy (OnePoint ℝ) h₁) (fixedBy (OnePoint ℝ) h₁) := by
  obtain ⟨ξ₁, ξ₂, hne, hξ₁, hξ₂⟩ := hh₁_hyp.exists_ne_fixedBy
  have hF_eq := fixedBy_eq_pair_of_isHyperbolic hh₁_hyp hne hξ₁ hξ₂
  by_contra hnot; push Not at hnot
  let H₁ : Subgroup Γ := stabilizer Γ ξ₁; let H₂ : Subgroup Γ := stabilizer Γ ξ₂
  have hinf₁ : Infinite (Γ ⧸ H₁) := not_finite_iff_infinite.mp fun hfin ↦ by
    have : Finite (Γ ⧸ H₁) := hfin
    exact hΓ (Or.inr ⟨ξ₁, Set.finite_coe_iff.mpr
      (Finite.of_equiv (Γ ⧸ H₁) (orbitEquivQuotientStabilizer Γ ξ₁).symm)⟩)
  have hinf₂ : Infinite (Γ ⧸ H₂) := not_finite_iff_infinite.mp fun hfin ↦ by
    have : Finite (Γ ⧸ H₂) := hfin
    exact hΓ (Or.inr ⟨ξ₂, Set.finite_coe_iff.mpr
      (Finite.of_equiv (Γ ⧸ H₂) (orbitEquivQuotientStabilizer Γ ξ₂).symm)⟩)
  let S₁ : Set Γ := {g : Γ | g • ξ₁ = ξ₁ ∨ g • ξ₁ = ξ₂}
  let S₂ : Set Γ := {g : Γ | g • ξ₂ = ξ₁ ∨ g • ξ₂ = ξ₂}
  have huniv : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall fun g ↦ by
    obtain ⟨y, hy₁, hy₂⟩ := Set.not_disjoint_iff.mp (hnot g.val g.property)
    rw [hF_eq, Set.mem_smul_set_iff_inv_smul_mem] at hy₁; rw [hF_eq] at hy₂
    rcases hy₁ with h1 | h2
    · left; change (g : PSL(2, ℝ)) • ξ₁ = ξ₁ ∨ (g : PSL(2, ℝ)) • ξ₁ = ξ₂
      rw [← inv_smul_eq_iff.mp h1]; exact hy₂
    · right; change (g : PSL(2, ℝ)) • ξ₂ = ξ₁ ∨ (g : PSL(2, ℝ)) • ξ₂ = ξ₂
      rw [← inv_smul_eq_iff.mp h2]; exact hy₂
  let q₁ : Γ → Γ ⧸ H₁ := QuotientGroup.mk; let q₂ : Γ → Γ ⧸ H₂ := QuotientGroup.mk
  have hq_fin : ∀ (ξ : OnePoint ℝ) (S : Set Γ), (∀ g ∈ S, g • ξ = ξ₁ ∨ g • ξ = ξ₂) →
      ((QuotientGroup.mk : Γ → Γ ⧸ stabilizer Γ ξ) '' S).Finite := fun ξ S hS ↦ by
    let f : Γ ⧸ stabilizer Γ ξ → OnePoint ℝ := Quotient.lift (fun g : Γ ↦ g • ξ) fun a b hab ↦ by
      have hstab : (a⁻¹ * b) • ξ = ξ := QuotientGroup.leftRel_apply.mp hab
      simpa [mul_smul] using (congrArg (a • ·) hstab).symm
    have hfinj : Function.Injective f := fun x y hxy ↦ by
      induction x using QuotientGroup.induction_on with | _ a =>
      induction y using QuotientGroup.induction_on with | _ b =>
      rw [QuotientGroup.eq]; change (a⁻¹ * b) • ξ = ξ
      rw [mul_smul, inv_smul_eq_iff]; exact hxy.symm
    refine (((Set.finite_singleton ξ₁).insert ξ₂).subset ?_).of_finite_image hfinj.injOn
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    rcases hS g hg with h | h <;> simp [f, h]
  have hq₁_fin : (q₁ '' S₁).Finite := hq_fin ξ₁ S₁ fun _ hg ↦ hg
  have hq₂_fin : (q₂ '' S₂).Finite := hq_fin ξ₂ S₂ fun _ hg ↦ hg
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ.sdiff hq₁_fin).nonempty
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  have hxH₁ : ∀ h ∈ H₁, x * h ∈ S₂ := fun h hh ↦
    (huniv ▸ Set.mem_univ (x * h)).resolve_left fun hmem ↦ hc ⟨x * h, hmem, by
      change QuotientGroup.mk (x * h) = QuotientGroup.mk x
      rw [QuotientGroup.eq]; simpa [mul_assoc] using H₁.inv_mem hh⟩
  have hH₁_q₂_fin : (q₂ '' (H₁ : Set Γ)).Finite := by
    have him : (x • ·) '' (q₂ '' (H₁ : Set Γ)) ⊆ q₂ '' S₂ := by
      rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨x * h, hxH₁ h hh, rfl⟩
    exact (hq₂_fin.subset him).of_finite_image fun _ _ _ _ h ↦ MulAction.injective x h
  have hS₁_q₂_fin : (q₂ '' S₁).Finite :=
      (hq₁_fin.biUnion fun c _ ↦ hH₁_q₂_fin.image (c.out • ·)).subset <| by
    rintro _ ⟨g, hg, rfl⟩
    have hq : (q₁ g).out⁻¹ * g ∈ H₁ := QuotientGroup.eq.mp (QuotientGroup.out_eq' (q₁ g))
    refine Set.mem_iUnion₂.mpr ⟨q₁ g, ⟨g, hg, rfl⟩, q₂ ((q₁ g).out⁻¹ * g), ⟨_, hq, rfl⟩, ?_⟩
    change QuotientGroup.mk (s := H₂) ((q₁ g).out * ((q₁ g).out⁻¹ * g)) =
      QuotientGroup.mk (s := H₂) g
    simp
  have huniv_q₂ : (Set.univ : Set (Γ ⧸ H₂)).Finite := by
    rw [show (Set.univ : Set (Γ ⧸ H₂)) = q₂ '' (S₁ ∪ S₂) by
      rw [huniv, Set.image_univ_of_surjective QuotientGroup.mk_surjective], Set.image_union]
    exact hS₁_q₂_fin.union hq₂_fin
  exact not_finite_iff_infinite.mpr hinf₂ (Set.finite_univ_iff.mp huniv_q₂)

private lemma pow_smul_eq_self_of_finite_orbit {α : Type*} [MulAction PSL(2, ℝ) α]
    {Γ : Subgroup PSL(2, ℝ)} {x : α} (hx : (orbit Γ x).Finite) {h : PSL(2, ℝ)} (hh : h ∈ Γ) :
    ∃ n : ℕ, 0 < n ∧ (h ^ n) • x = x := by
  obtain ⟨m, n, hlt, heq⟩ := hx.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ ↦ (⟨h, hh⟩ : Γ) ^ n • x) fun n ↦ mem_orbit x ((⟨h, hh⟩ : Γ) ^ n)
  refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
  have heq' : (h ^ m) • x = (h ^ n) • x := by simpa [Subgroup.smul_def] using heq
  exact MulAction.injective (h ^ m) (by
    dsimp only; rw [← mul_smul, ← pow_add, Nat.add_comm, Nat.sub_add_cancel hlt.le]
    exact heq'.symm)

/-- **Independent hyperbolic pair characterization**: a subgroup `Γ ≤ PSL(2, ℝ)` is non-elementary
if and only if `Γ` contains two independent hyperbolic elements `h₁, h₂` (having disjoint ideal
fixed-point sets in `OnePoint ℝ`). This equivalence holds without assuming discreteness. -/
theorem isNonElementary_iff_exists_areIndependentHyperbolic (Γ : Subgroup PSL(2, ℝ)) :
    IsNonElementary Γ ↔ ∃ h₁ ∈ Γ, ∃ h₂ ∈ Γ, AreIndependentHyperbolic h₁ h₂ := by
  simp only [areIndependentHyperbolic_def]
  constructor
  · intro hΓ
    obtain ⟨h₁, hh₁_mem, hh₁_hyp⟩ := exists_isHyperbolic_of_isNonElementary hΓ
    obtain ⟨g, hg_mem, hdisj⟩ := exists_conj_disjoint_fixedBy hΓ hh₁_hyp
    refine ⟨h₁, hh₁_mem, g * h₁ * g⁻¹, Γ.mul_mem (Γ.mul_mem hg_mem hh₁_mem)
      (Γ.inv_mem hg_mem), hh₁_hyp, (Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff g
        h₁).mpr hh₁_hyp, ?_⟩
    rw [fixedBy_conj_eq_smul]; exact hdisj.symm
  · rintro ⟨h₁, hh₁_mem, h₂, hh₂_mem, hh₁_hyp, hh₂_hyp, hdisj⟩ (⟨z, hz⟩ | ⟨ξ, hξ⟩)
    · obtain ⟨n, hn, hpow⟩ := pow_smul_eq_self_of_finite_orbit hz hh₁_mem
      have hhyp_pow : IsHyperbolic (h₁ ^ n) := (isHyperbolic_pow_and_fixedBy_eq hh₁_hyp hn.ne').1
      obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (h₁ ^ n)
      have hfixA : Matrix.SpecialLinearGroup.mapGL ℝ A • z = z := by
        change A • z = z; rw [← UpperHalfPlane.pslMk_smul, hA]; exact hpow
      have hell : IsElliptic (h₁ ^ n) := by
        rw [← hA, isElliptic_mk_iff]
        simpa [Matrix.GeneralLinearGroup.IsElliptic, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
          using Matrix.SpecialLinearGroup.isElliptic_of_smul_eq_self_of_ne_one hfixA
            (hA ▸ hhyp_pow.ne_one)
      exact hell.not_isHyperbolic hhyp_pow
    · obtain ⟨n₁, hn₁, hpow₁⟩ := pow_smul_eq_self_of_finite_orbit hξ hh₁_mem
      obtain ⟨n₂, hn₂, hpow₂⟩ := pow_smul_eq_self_of_finite_orbit hξ hh₂_mem
      have hm₁ : ξ ∈ fixedBy (OnePoint ℝ) h₁ := by
        rw [← (isHyperbolic_pow_and_fixedBy_eq hh₁_hyp hn₁.ne').2]; exact hpow₁
      have hm₂ : ξ ∈ fixedBy (OnePoint ℝ) h₂ := by
        rw [← (isHyperbolic_pow_and_fixedBy_eq hh₂_hyp hn₂.ne').2]; exact hpow₂
      exact Set.disjoint_left.mp hdisj hm₁ hm₂

/-- Every non-elementary subgroup of `PSL(2, ℝ)` contains a hyperbolic element. -/
theorem IsNonElementary.exists_isHyperbolic {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ) :
    ∃ h ∈ Γ, IsHyperbolic h :=
  exists_isHyperbolic_of_isNonElementary hΓ

/-- Every non-elementary subgroup `Γ ≤ PSL(2, ℝ)` contains a finitely generated non-elementary
subgroup `Δ ≤ Γ` (generated by two independent hyperbolic elements; if `Γ` is discrete,
`DiscreteTopology Δ` holds by `DiscreteTopology.of_subset`). -/
theorem IsNonElementary.exists_fg_le {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ) :
    ∃ Δ : Subgroup PSL(2, ℝ), Δ ≤ Γ ∧ Group.FG Δ ∧ IsNonElementary Δ := by
  obtain ⟨h₁, hh₁, h₂, hh₂, hind⟩ :=
    (isNonElementary_iff_exists_areIndependentHyperbolic Γ).mp hΓ
  let Δ : Subgroup PSL(2, ℝ) := Subgroup.closure ({h₁, h₂} : Set PSL(2, ℝ))
  have hle : Δ ≤ Γ := by
    rw [Subgroup.closure_le]; exact Set.insert_subset_iff.mpr ⟨hh₁, by simpa using hh₂⟩
  exact ⟨Δ, hle, (Subgroup.fg_iff Δ).mpr ⟨{h₁, h₂}, rfl, (Set.finite_singleton h₂).insert h₁⟩,
    (isNonElementary_iff_exists_areIndependentHyperbolic Δ).mpr
      ⟨h₁, Subgroup.subset_closure (by simp), h₂, Subgroup.subset_closure (by simp), hind⟩⟩

/-! ### 5. Cofinite Fuchsian Groups Are Non-Elementary -/

private lemma volume_univ_upperHalfPlane_eq_top : (volume : Measure ℍ) Set.univ = ⊤ := by
  have htop : (volume : Measure ℍ) {z : ℍ | z.re ∈ (Set.univ : Set ℝ) ∧ 1 < z.im} = ⊤ := by
    rw [UpperHalfPlane.volume_setOf_re_mem_and_lt_im (Set.univ : Set ℝ) one_pos, Real.volume_univ]
    simp
  exact top_unique (htop ▸ measure_mono (Set.subset_univ _))

private lemma not_isCofinite_of_finite (Γ : Subgroup PSL(2, ℝ)) [Finite Γ] :
    ¬ Γ.IsCofinite := by
  intro hΓ
  have := hΓ.discreteTopology
  have hbot : (⊥ : Subgroup PSL(2, ℝ)).IsCofinite := by
    rw [Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (bot_le : (⊥ : Subgroup PSL(2, ℝ)) ≤ Γ)]
    exact ⟨hΓ, Subgroup.finiteIndex_of_finite_quotient⟩
  have hfd : IsFundamentalDomain (⊥ : Subgroup PSL(2, ℝ)) (Set.univ : Set ℍ) :=
    IsFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun _ ↦
      ⟨1, trivial, fun g _ ↦ Subsingleton.elim g 1⟩
  exact hbot.covolume_ne_top (hfd.covolume_eq_volume.trans volume_univ_upperHalfPlane_eq_top)

private lemma not_isCofinite_zpowers_upperRightHom {w : ℝ} (hw : 0 < w) :
    ¬ (Subgroup.zpowers (upperRightHom w)).IsCofinite := by
  intro hΓ; have := hΓ.discreteTopology
  let S : Set ℍ := {z : ℍ | 0 ≤ z.re ∧ z.re < w}
  have hmeas : MeasurableSet S :=
    (measurableSet_le measurable_const UpperHalfPlane.continuous_re.measurable).inter
      (measurableSet_lt UpperHalfPlane.continuous_re.measurable measurable_const)
  have hfd : IsFundamentalDomain (Subgroup.zpowers (upperRightHom w)) S := by
    refine IsFundamentalDomain.mk' hmeas.nullMeasurableSet fun z ↦ ?_
    let n : ℤ := -⌊z.re / w⌋
    have hzpow : ∀ k : ℤ, ((upperRightHom w ^ k : PSL(2, ℝ)) • z).re = z.re + k * w := fun k ↦ by
      rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, TauCeti.UpperHalfPlane.upperRightHom_smul]
      simp [add_comm]
    have hmem : ((⟨upperRightHom w ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩ :
        Subgroup.zpowers (upperRightHom w)) • z) ∈ S := by
      change 0 ≤ ((upperRightHom w ^ n : PSL(2, ℝ)) • z).re ∧
        ((upperRightHom w ^ n : PSL(2, ℝ)) • z).re < w
      rw [hzpow n, show (n : ℝ) = -(⌊z.re / w⌋ : ℝ) by simp [n]]
      exact ⟨by linarith [(le_div_iff₀ hw).mp (Int.floor_le (z.re / w))],
        by linarith [(div_lt_iff₀ hw).mp (Int.lt_floor_add_one (z.re / w))]⟩
    refine ⟨⟨upperRightHom w ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, hmem, ?_⟩
    rintro ⟨g, hg⟩ hgm; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hgm' : 0 ≤ z.re + m * w ∧ z.re + m * w < w := by simpa [S, hzpow m] using hgm
    have hmem' : 0 ≤ z.re + n * w ∧ z.re + n * w < w := by simpa [S, hzpow n] using hmem
    have h1 : m - n < 1 := by exact_mod_cast (by nlinarith : (m : ℝ) - n < 1)
    have h2 : n - m < 1 := by exact_mod_cast (by nlinarith : (n : ℝ) - m < 1)
    obtain rfl : m = n := by omega
    rfl
  have htop : (volume : Measure ℍ) S = ⊤ := by
    by_contra hne; obtain ⟨N, hN⟩ := exists_nat_gt (((volume : Measure ℍ) S).toReal / w)
    let N₁ : ℕ := max N 1
    have hvol : (volume : Measure ℍ) {z : ℍ | z.re ∈ Set.Ioo 0 w ∧ (N₁ : ℝ)⁻¹ < z.im} =
        ENNReal.ofReal (w * N₁) := by
      rw [UpperHalfPlane.volume_setOf_re_mem_and_lt_im (Set.Ioo 0 w) (by positivity),
        Real.volume_Ioo, sub_zero, inv_inv, ← ENNReal.ofReal_mul hw.le]
    have hle : w * N₁ ≤ ((volume : Measure ℍ) S).toReal := (ENNReal.ofReal_le_iff_le_toReal hne).mp
      (hvol ▸ measure_mono fun _ hz ↦ ⟨hz.1.1.le, hz.1.2⟩)
    linarith [(div_lt_iff₀ hw).mp (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1 :
      (N : ℝ) ≤ N₁))]
  exact hΓ.volume_ne_top hfd htop

private lemma not_isCofinite_zpowers_dilation {s : ℝ} (hs : 0 < s) :
    ¬ (Subgroup.zpowers (dilation s : PSL(2, ℝ))).IsCofinite := by
  intro hΓ; have := hΓ.discreteTopology
  let S : Set ℍ := {z : ℍ | 1 ≤ z.im ∧ z.im < Real.exp s}
  have hmeas : MeasurableSet S :=
    (measurableSet_le measurable_const UpperHalfPlane.continuous_im.measurable).inter
      (measurableSet_lt UpperHalfPlane.continuous_im.measurable measurable_const)
  have hfd : IsFundamentalDomain (Subgroup.zpowers (dilation s : PSL(2, ℝ))) S := by
    refine IsFundamentalDomain.mk' hmeas.nullMeasurableSet fun z ↦ ?_
    let n : ℤ := -⌊Real.log z.im / s⌋
    have hzpow : ∀ k : ℤ,
        (((dilation s : PSL(2, ℝ)) ^ k : PSL(2, ℝ)) • z).im = Real.exp (k * s) * z.im := fun k ↦ by
      rw [← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow,
        UpperHalfPlane.pslMk_smul]
      change ((dilation ((k : ℝ) * s) • z : ℍ) : ℂ).im = _
      rw [TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, zero_mul, add_zero, UpperHalfPlane.coe_im]
    have hmem : ((⟨(dilation s : PSL(2, ℝ)) ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩ :
        Subgroup.zpowers (dilation s : PSL(2, ℝ))) • z) ∈ S := by
      change 1 ≤ (((dilation s : PSL(2, ℝ)) ^ n : PSL(2, ℝ)) • z).im ∧
        (((dilation s : PSL(2, ℝ)) ^ n : PSL(2, ℝ)) • z).im < Real.exp s
      rw [hzpow n, show (n : ℝ) = -(⌊Real.log z.im / s⌋ : ℝ) by simp [n]]
      have h0 : 0 ≤ -(⌊Real.log z.im / s⌋ : ℝ) * s + Real.log z.im := by
        linarith [(le_div_iff₀ hs).mp (Int.floor_le (Real.log z.im / s))]
      have h1 : -(⌊Real.log z.im / s⌋ : ℝ) * s + Real.log z.im < s := by
        linarith [(div_lt_iff₀ hs).mp (Int.lt_floor_add_one (Real.log z.im / s))]
      rw [show Real.exp (-(⌊Real.log z.im / s⌋ : ℝ) * s) * z.im =
        Real.exp (-(⌊Real.log z.im / s⌋ : ℝ) * s + Real.log z.im) by
          rw [Real.exp_add, Real.exp_log z.im_pos]]
      exact ⟨Real.one_le_exp h0, Real.exp_lt_exp.mpr h1⟩
    refine ⟨⟨(dilation s : PSL(2, ℝ)) ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, hmem, ?_⟩
    rintro ⟨g, hg⟩ hgm; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hgm' : 1 ≤ Real.exp (m * s) * z.im ∧ Real.exp (m * s) * z.im < Real.exp s := by
      simpa [S, hzpow m] using hgm
    have hmem' : 1 ≤ Real.exp (n * s) * z.im ∧ Real.exp (n * s) * z.im < Real.exp s := by
      simpa [S, hzpow n] using hmem
    have hmn_lt : ∀ a b : ℤ, Real.exp (a * s) * z.im < Real.exp s →
        1 ≤ Real.exp (b * s) * z.im → a - b < 1 := fun a b ha hb ↦ by
      have h2 : Real.exp (a * s) * z.im < Real.exp (s + b * s) * z.im := by
        calc Real.exp (a * s) * z.im < Real.exp s * (Real.exp (b * s) * z.im) := by
              nlinarith [ha, hb, Real.exp_pos s]
          _ = Real.exp (s + b * s) * z.im := by rw [Real.exp_add]; ring
      exact_mod_cast (by nlinarith [Real.exp_lt_exp.mp (lt_of_mul_lt_mul_right h2 z.im_pos.le)] :
        (a : ℝ) - b < 1)
    have h1 := hmn_lt m n hgm'.2 hmem'.1; have h2 := hmn_lt n m hmem'.2 hgm'.1
    obtain rfl : m = n := by omega
    rfl
  have htop : (volume : Measure ℍ) S = ⊤ := by
    by_contra hne
    let c : ℝ := 1 - Real.exp (-(s / 2))
    have hcpos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    obtain ⟨R, hR⟩ := exists_nat_gt (((volume : Measure ℍ) S).toReal / (2 * c))
    let R₁ : ℝ := max (R : ℝ) 1; have hR₁pos : 0 < R₁ := by positivity
    let A₁ : Set ℍ := {z : ℍ | z.re ∈ Set.Ioo (-R₁) R₁ ∧ 1 < z.im}
    let A₂ : Set ℍ := {z : ℍ | z.re ∈ Set.Ioo (-R₁) R₁ ∧ Real.exp (s / 2) < z.im}
    have hvol₁ : (volume : Measure ℍ) A₁ = ENNReal.ofReal (2 * R₁) := by
      rw [UpperHalfPlane.volume_setOf_re_mem_and_lt_im (Set.Ioo (-R₁) R₁) one_pos, Real.volume_Ioo]
      simp [show R₁ - -R₁ = 2 * R₁ by ring]
    have hvol₂ : (volume : Measure ℍ) A₂ = ENNReal.ofReal (2 * R₁ * Real.exp (-(s / 2))) := by
      rw [UpperHalfPlane.volume_setOf_re_mem_and_lt_im (Set.Ioo (-R₁) R₁) (Real.exp_pos _),
        Real.volume_Ioo, ← Real.exp_neg, ← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
    have hbound : (volume : Measure ℍ) A₁ ≤ (volume : Measure ℍ) S + (volume : Measure ℍ) A₂ :=
      (measure_mono fun z hz ↦ if hlt : z.im < Real.exp s then Or.inl ⟨hz.2.le, hlt⟩
        else Or.inr ⟨hz.1, (Real.exp_lt_exp.mpr (by linarith)).trans_le (not_lt.mp hlt)⟩).trans
        (measure_union_le S A₂)
    rw [hvol₁, hvol₂] at hbound
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne, ENNReal.ofReal_ne_top⟩) hbound
    rw [ENNReal.toReal_add hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * c)).mp
      (lt_of_lt_of_le hR (le_max_left (R : ℝ) 1))]
  exact hΓ.volume_ne_top hfd htop

private lemma conjAct_smul_zpowers (σ a b : PSL(2, ℝ)) (h : a = σ * b * σ⁻¹) :
    ConjAct.toConjAct σ⁻¹ • Subgroup.zpowers a = Subgroup.zpowers b := by
  ext y; simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    calc b ^ k = σ⁻¹ * (σ * b ^ k * σ⁻¹) * σ := by group
      _ = σ⁻¹ * (a ^ k) * σ := by rw [← conj_zpow, ← h]
      _ = y := by rw [hk]; group
  · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; rw [h, conj_zpow]

/-- No cyclic subgroup of `PSL(2, ℝ)` is cofinite. -/
theorem not_isCofinite_of_isCyclic (Γ : Subgroup PSL(2, ℝ)) [IsCyclic Γ] : ¬ Γ.IsCofinite := by
  intro hΓ; have := hΓ.discreteTopology
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Γ)
  have hΓ_eq : Γ = Subgroup.zpowers (g : PSL(2, ℝ)) := by
    ext x; refine ⟨fun hx ↦ let ⟨k, hk⟩ := hg ⟨x, hx⟩; Subgroup.mem_zpowers_iff.mpr
      ⟨k, congrArg Subtype.val hk⟩, fun hx ↦ let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx;
      hk ▸ Γ.zpow_mem g.property k⟩
  rcases classification_trichotomy (g : PSL(2, ℝ)) with h1 | hell | hpar | hhyp
  · have : Finite Γ := Set.finite_univ_iff.mp <| (Set.finite_singleton (1 : Γ)).subset fun x _ ↦ by
      obtain ⟨k, rfl⟩ := hg x; have hg1 : g = 1 := Subtype.ext h1; simp [hg1]
    exact not_isCofinite_of_finite Γ hΓ
  · obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isElliptic hell
    have htop : stabilizer Γ z = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨k, rfl⟩ := hg x; exact (stabilizer Γ z).zpow_mem hz k
    have : Finite Γ := Finite.of_equiv (stabilizer Γ z)
      ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).toEquiv
    exact not_isCofinite_of_finite Γ hΓ
  · obtain ⟨σ, x, hx0, hgx⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
    have hzcof : (Subgroup.zpowers (upperRightHom x)).IsCofinite := by
      rw [← conjAct_smul_zpowers σ (g : PSL(2, ℝ)) (upperRightHom x) hgx, ← hΓ_eq,
        Subgroup.isCofinite_conjAct_smul_iff]; exact hΓ
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · have hinv : Subgroup.zpowers (upperRightHom x) = Subgroup.zpowers (upperRightHom (-x)) := by
        rw [AddChar.map_neg_eq_inv upperRightHom x, Subgroup.zpowers_inv]
      exact not_isCofinite_zpowers_upperRightHom (neg_pos.mpr hxneg) (hinv ▸ hzcof)
    · exact not_isCofinite_zpowers_upperRightHom hxpos hzcof
  · obtain ⟨σ, s, hspos, hgs⟩ := isHyperbolic_iff_exists_conj_dilation.mp hhyp
    have hzcof : (Subgroup.zpowers (dilation s : PSL(2, ℝ))).IsCofinite := by
      rw [← conjAct_smul_zpowers σ (g : PSL(2, ℝ)) (dilation s : PSL(2, ℝ)) hgs, ← hΓ_eq,
        Subgroup.isCofinite_conjAct_smul_iff]; exact hΓ
    exact not_isCofinite_zpowers_dilation hspos hzcof

/-- **Every cofinite Fuchsian group is non-elementary.** -/
theorem isNonElementary_of_isCofinite {Γ : Subgroup PSL(2, ℝ)} (hΓ : Γ.IsCofinite) :
    IsNonElementary Γ := by
  have := hΓ.discreteTopology
  rw [isNonElementary_iff_not_exists_isCyclic_finiteIndex]
  rintro ⟨H, hHcyc, hHfi⟩
  let H' : Subgroup PSL(2, ℝ) := H.map Γ.subtype
  have hH'eq : H'.subgroupOf Γ = H := by ext x; simp [H', Subgroup.mem_subgroupOf]
  have hH'fi : (H'.subgroupOf Γ).FiniteIndex := by rw [hH'eq]; exact hHfi
  have hH'cof : H'.IsCofinite :=
    (Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (Subgroup.map_subtype_le H)).mpr ⟨hΓ, hH'fi⟩
  have hH'cyc : IsCyclic H' :=
    isCyclic_of_surjective _ (H.equivMapOfInjective Γ.subtype Γ.subtype_injective).surjective
  exact not_isCofinite_of_isCyclic H' hH'cof

/-! ### 6. Positive, Negative, and Sharpness Witnesses -/

/-- **Positive witness**: `Fuchsian.sanovSubgroup` is a non-elementary Fuchsian group. -/
theorem sanovSubgroup_isNonElementary : IsNonElementary sanovSubgroup :=
  isNonElementary_of_isCofinite sanovSubgroup_isCofinite

/-- **Elementary witness (trivial group)**: `⊥ ≤ PSL(2, ℝ)` is elementary. -/
theorem isElementary_bot : IsElementary (⊥ : Subgroup PSL(2, ℝ)) := isElementary_of_finite ⊥

/-- **Elementary witness (finite elliptic cyclic)**: `zpowers (rotation (π / 3))` is elementary. -/
theorem isElementary_zpowers_rotation_pi_div_three :
    IsElementary (Subgroup.zpowers
      (Matrix.SpecialLinearGroup.rotation (Real.pi / 3) : PSL(2, ℝ))) :=
  Or.inl ⟨UpperHalfPlane.I, (Set.finite_singleton UpperHalfPlane.I).subset <| by
    rintro _ ⟨⟨k, hk⟩, rfl⟩; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    have h1 : (Matrix.SpecialLinearGroup.rotation (Real.pi / 3) : PSL(2, ℝ)) • UpperHalfPlane.I =
        UpperHalfPlane.I := by
      rw [UpperHalfPlane.pslMk_smul]; exact TauCeti.UpperHalfPlane.rotation_smul_I _
    exact (stabilizer PSL(2, ℝ) UpperHalfPlane.I).zpow_mem h1 n⟩

/-- **Elementary witness (infinite parabolic cyclic)**: `zpowers (upperRightHom 1)` is
elementary. -/
theorem isElementary_zpowers_upperRightHom_one :
    IsElementary (Subgroup.zpowers (upperRightHom (1 : ℝ))) :=
  Or.inr ⟨∞, (Set.finite_singleton (∞ : OnePoint ℝ)).subset <| by
    rintro _ ⟨⟨k, hk⟩, rfl⟩; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    change (upperRightHom (1 : ℝ) ^ n) • (∞ : OnePoint ℝ) = ∞
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, upperRightHom_smul_infty]⟩

/-- **Elementary witness (infinite hyperbolic cyclic)**: `zpowers (dilation 1)` is elementary. -/
theorem isElementary_zpowers_dilation_one :
    IsElementary (Subgroup.zpowers (dilation 1 : PSL(2, ℝ))) :=
  Or.inr ⟨∞, (Set.finite_singleton (∞ : OnePoint ℝ)).subset <| by
    rintro _ ⟨⟨k, hk⟩, rfl⟩; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    change ((dilation 1 : PSL(2, ℝ)) ^ n) • (∞ : OnePoint ℝ) = ∞
    rw [← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]
    exact TauCeti.UpperHalfPlane.dilation_smul_infty _⟩

private lemma dihedral_mem_form {g : PSL(2, ℝ)}
    (hg : g ∈ Subgroup.closure {(dilation 1 : PSL(2, ℝ)), TauCeti.pslS}) :
    ∃ k : ℤ, g = (dilation 1 : PSL(2, ℝ)) ^ k ∨
      g = TauCeti.pslS * (dilation 1 : PSL(2, ℝ)) ^ k := by
  let d : PSL(2, ℝ) := (dilation 1 : PSL(2, ℝ)); let s : PSL(2, ℝ) := TauCeti.pslS
  have hsd_conj : s * d * s⁻¹ = d⁻¹ := by
    rw [TauCeti.pslS_inv]
    simpa [s, d, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv] using
      TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS 1
  have hs_conj_zpow : ∀ k : ℤ, d ^ k * s = s * d ^ (-k) := fun k ↦ by
    have h := congrArg (fun z ↦ z ^ k) hsd_conj
    rw [conj_zpow, _root_.inv_zpow, ← _root_.zpow_neg] at h
    calc d ^ k * s = s * (s⁻¹ * d ^ k * s) := by group
      _ = s * (s * d ^ k * s⁻¹) := by rw [TauCeti.pslS_inv]
      _ = s * d ^ (-k) := by rw [h]
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ k : ℤ, x = d ^ k ∨ x = s * d ^ k)
    (fun x hx ↦ ?_) ⟨0, Or.inl (by simp)⟩ (fun _ _ _ _ hx hy ↦ ?_) (fun _ _ hx ↦ ?_) hg
  · rcases hx with rfl | rfl <;> [exact ⟨1, Or.inl (by simp [d])⟩; exact ⟨0, Or.inr (by simp [s])⟩]
  · obtain ⟨k, rfl | rfl⟩ := hx <;> obtain ⟨m, rfl | rfl⟩ := hy
    · exact ⟨k + m, Or.inl (_root_.zpow_add d k m).symm⟩
    · exact ⟨m - k, Or.inr (by
        rw [← mul_assoc, hs_conj_zpow k, mul_assoc, ← _root_.zpow_add]; congr 2; omega)⟩
    · exact ⟨k + m, Or.inr (by rw [mul_assoc, _root_.zpow_add])⟩
    · refine ⟨m - k, Or.inl ?_⟩
      calc s * d ^ k * (s * d ^ m) = (s * s) * (d ^ (-k) * d ^ m) := by
            rw [mul_assoc s (d ^ k), ← mul_assoc (d ^ k), hs_conj_zpow k]; group
        _ = d ^ (m - k) := by
            rw [TauCeti.pslS_mul_self, one_mul, ← _root_.zpow_add]; congr 1; omega
  · obtain ⟨k, rfl | rfl⟩ := hx
    · exact ⟨-k, Or.inl (_root_.zpow_neg d k).symm⟩
    · exact ⟨k, Or.inr (by
        rw [_root_.mul_inv_rev, ← _root_.zpow_neg, TauCeti.pslS_inv]
        simpa using hs_conj_zpow (-k))⟩

private lemma dihedral_discreteTopology :
    DiscreteTopology (Subgroup.closure {(dilation 1 : PSL(2, ℝ)), TauCeti.pslS}) := by
  let Γ := Subgroup.closure {(dilation 1 : PSL(2, ℝ)), TauCeti.pslS}
  let W : Set PSL(2, ℝ) := QuotientGroup.mk '' {A : SL(2, ℝ) | |A 0 0 - 1| < 1 / 3}
  have hcont00 : Continuous fun A : SL(2, ℝ) ↦ A 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal)
  have hopen_PSL : IsOpen W := QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
    (isOpen_Iio.preimage ((hcont00.sub continuous_const).abs))
  have hpre : (Subtype.val ⁻¹' W : Set Γ) = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
    constructor
    · rintro ⟨A, h00, hAg⟩
      have h00' : |A 0 0 - 1| < 1 / 3 := h00
      obtain ⟨k, hgk | hgk⟩ := dihedral_mem_form hg
      · have hA_eq : (A : PSL(2, ℝ)) = (dilation (k : ℝ) : PSL(2, ℝ)) := by
          rw [hAg, hgk, ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]; simp
        rcases mk_eq_mk_iff.mp hA_eq with hpos | hneg
        · have hA00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hpos
          simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
            Matrix.cons_val_zero] at hA00
          have hk0 : k = 0 := by
            by_contra hk_ne
            have hexp_ge : 3 / 2 ≤ Real.exp (1 / 2 : ℝ) := by
              linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
            have hexp_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
              rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
            rw [← hA00, abs_lt] at h00'
            rcases Int.lt_or_lt_of_ne hk_ne with hneg_k | hpos_k
            · have hk_le : (k : ℝ) / 2 ≤ -(1 / 2) := by
                linarith [(by exact_mod_cast (by omega : k ≤ -1) : (k : ℝ) ≤ -1)]
              linarith [(Real.exp_le_exp.mpr hk_le).trans hexp_le]
            · have hk_ge : (1 / 2 : ℝ) ≤ (k : ℝ) / 2 := by
                linarith [(by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ k)]
              linarith [hexp_ge.trans (Real.exp_le_exp.mpr hk_ge)]
          rw [hgk, hk0, _root_.zpow_zero]
        · have hA00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hneg
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
            Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val_zero] at hA00
          rw [show A 0 0 = -Real.exp ((k : ℝ) / 2) by linarith, abs_lt] at h00'
          linarith [Real.exp_pos ((k : ℝ) / 2)]
      · have hA_eq : (A : PSL(2, ℝ)) = ((Matrix.SpecialLinearGroup.rotation (Real.pi / 2) *
            dilation (k : ℝ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [hAg, hgk, QuotientGroup.mk_mul, Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two,
            ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]; simp
        have hrot00 :
            (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) * dilation (k : ℝ)) 0 0 = 0 := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.SpecialLinearGroup.coe_rotation, Matrix.SpecialLinearGroup.coe_dilation]
        have hA00 : A 0 0 = 0 := by
          rcases mk_eq_mk_iff.mp hA_eq with h | h <;>
            have h0 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h
          · rw [hrot00] at h0; exact h0.symm
          · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hrot00] at h0; linarith
        rw [hA00, abs_lt] at h00'; linarith
    · rintro rfl; exact ⟨1, by simp, rfl⟩
  exact discreteTopology_of_isOpen_singleton_one
    (hpre ▸ (isOpen_induced_iff.mpr ⟨W, hopen_PSL, rfl⟩))

/-- **Sharpness of `[IsMulTorsionFree Γ]`**: the infinite dihedral Fuchsian group
`⟨dilation 1, pslS⟩ ≤ PSL(2, ℝ)` is discrete, elementary, and virtually cyclic, yet neither
commutative nor cyclic. -/
theorem exists_discrete_isElementary_not_isMulCommutative :
    ∃ Γ : Subgroup PSL(2, ℝ), DiscreteTopology Γ ∧ IsElementary Γ ∧
      Group.IsVirtuallyCyclic Γ ∧ ¬ IsMulCommutative Γ ∧ ¬ IsCyclic Γ := by
  let d : PSL(2, ℝ) := (dilation 1 : PSL(2, ℝ)); let s : PSL(2, ℝ) := TauCeti.pslS
  let Γ : Subgroup PSL(2, ℝ) := Subgroup.closure {d, s}
  have hdk : ∀ k : ℤ, d ^ k = (dilation (k : ℝ) : PSL(2, ℝ)) := fun k ↦ by
    simp [d, ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]
  have helem : IsElementary Γ := by
    refine Or.inr ⟨∞, ((Set.finite_singleton ((0 : ℝ) : OnePoint ℝ)).insert ∞).subset ?_⟩
    rintro _ ⟨⟨g, hg⟩, rfl⟩; obtain ⟨k, rfl | rfl⟩ := dihedral_mem_form hg
    · change (d ^ k) • (∞ : OnePoint ℝ) ∈ _
      rw [hdk k, TauCeti.UpperHalfPlane.dilation_smul_infty]; exact Set.mem_insert _ _
    · change (s * d ^ k) • (∞ : OnePoint ℝ) ∈ _
      rw [mul_smul, hdk k, TauCeti.UpperHalfPlane.dilation_smul_infty,
        TauCeti.UpperHalfPlane.pslS_smul_infty]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hnc : ¬ IsMulCommutative Γ := by
    intro hcomm
    have heq : s * d = d * s := congrArg Subtype.val (hcomm.is_comm.comm
      ⟨s, Subgroup.subset_closure (by simp)⟩ ⟨d, Subgroup.subset_closure (by simp)⟩)
    have hsd_conj : s * d * s⁻¹ = d⁻¹ := by
      rw [TauCeti.pslS_inv]
      simpa [s, d, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv] using
        TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS 1
    have hinv : d⁻¹ = d := by rw [← hsd_conj, heq]; group
    have hdsq : d ^ 2 = 1 := by rw [sq]; nth_rw 1 [← hinv]; exact inv_mul_cancel d
    have hd_hyp : IsHyperbolic d := by
      rw [isHyperbolic_mk_iff_two_lt_abs_trace]; exact two_lt_abs_trace_dilation one_ne_zero
    exact not_isOfFinOrder_of_isHyperbolic hd_hyp
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hdsq⟩)
  have hdisc : DiscreteTopology Γ := dihedral_discreteTopology
  exact ⟨Γ, hdisc, helem, (isElementary_iff_isVirtuallyCyclic Γ).mp helem, hnc,
    fun _ ↦ hnc inferInstance⟩

/-- **Sharpness of `[DiscreteTopology Γ]`**: the rotation stabilizer
`stabilizer PSL(2, ℝ) UpperHalfPlane.I` is elementary and commutative, yet neither virtually
cyclic nor cyclic (since it is uncountable). -/
theorem exists_isElementary_isMulCommutative_not_isVirtuallyCyclic :
    ∃ Γ : Subgroup PSL(2, ℝ), IsElementary Γ ∧ IsMulCommutative Γ ∧
      ¬ Group.IsVirtuallyCyclic Γ ∧ ¬ IsCyclic Γ := by
  let Γ : Subgroup PSL(2, ℝ) := stabilizer PSL(2, ℝ) UpperHalfPlane.I
  have helem : IsElementary Γ := Or.inl ⟨UpperHalfPlane.I, (Set.finite_singleton _).subset <| by
    rintro _ ⟨⟨g, hg⟩, rfl⟩; exact hg⟩
  have hcomm : IsMulCommutative Γ := ⟨⟨fun a b ↦ by
    obtain ⟨θ₁, hθ₁⟩ := exists_rotation_eq_of_smul_I_eq_I a.property
    obtain ⟨θ₂, hθ₂⟩ := exists_rotation_eq_of_smul_I_eq_I b.property
    apply Subtype.ext; change (a : PSL(2, ℝ)) * b = (b : PSL(2, ℝ)) * a
    rw [hθ₁, hθ₂, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← Matrix.SpecialLinearGroup.rotation_add,
      ← Matrix.SpecialLinearGroup.rotation_add, add_comm]⟩⟩
  have hunc : Uncountable Γ := by
    let ι : ℝ → Γ := fun x ↦
      ⟨(Matrix.SpecialLinearGroup.rotation (Real.pi / 2 + Real.arctan x) : PSL(2, ℝ)), by
        rw [mem_stabilizer_iff, UpperHalfPlane.pslMk_smul]
        exact TauCeti.UpperHalfPlane.rotation_smul_I _⟩
    have hinj : Function.Injective ι := fun x y h ↦ by
      have hbd : ∀ t : ℝ, Real.pi / 2 + Real.arctan t ∈ Set.Ioo 0 Real.pi := fun t ↦
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan t], by linarith [Real.arctan_lt_pi_div_two t]⟩
      rcases mk_eq_mk_iff.mp (congrArg Subtype.val h) with heq | heq
      · have hcos := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) heq
        simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply,
          Matrix.cons_val_zero] at hcos
        have hcos' := Real.injOn_cos
          ⟨(hbd y).1.le, (hbd y).2.le⟩ ⟨(hbd x).1.le, (hbd x).2.le⟩ hcos
        exact Real.arctan_injective (by linarith)
      · have hsin := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) heq
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
          Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsin
        linarith [Real.sin_pos_of_pos_of_lt_pi (hbd x).1 (hbd x).2,
          Real.sin_pos_of_pos_of_lt_pi (hbd y).1 (hbd y).2]
    exact hinj.uncountable
  have hnot_vc : ¬ Group.IsVirtuallyCyclic Γ := fun hvc ↦ by
    obtain ⟨H, _, hHfi⟩ := (Group.isVirtuallyCyclic_iff Γ).mp hvc
    obtain ⟨h₀, hh₀⟩ := IsCyclic.exists_generator (α := H)
    have : Countable H := Function.Surjective.countable (f := fun k : ℤ ↦ h₀ ^ k) fun x ↦ hh₀ x
    have hsurj : Function.Surjective (fun p : (Γ ⧸ H) × H ↦ p.1.out * (p.2 : Γ)) := fun g ↦ by
      let q := QuotientGroup.mk (s := H) g
      exact ⟨(q, ⟨q.out⁻¹ * g, by rw [← QuotientGroup.eq]; exact QuotientGroup.out_eq' q⟩),
        by simp⟩
    exact not_countable_iff.mpr hunc hsurj.countable
  exact ⟨Γ, helem, hcomm, hnot_vc, fun _ ↦ hnot_vc inferInstance⟩

end Fuchsian
