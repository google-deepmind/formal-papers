module

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.GradedAlgebra.Radical
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Apolarity, Linear-Form Powers, and Waring Rank for Multivariate Polynomials

Classical Macaulay apolarity for `MvPolynomial σ R`, built on `MvPolynomial.diffOp` and
`MvPolynomial.fischerBilin` (`PaperLib.Analysis.MvPolynomial.FischerInner.Basic`):
apolar annihilator ideals and homogeneous degree calculus, characteristic-zero nondegeneracy and
double annihilator, differential calculus of linear-form powers, projective point vanishing ideals,
the Apolarity Lemma, and Waring decompositions and Waring rank.

## Main declarations

- `MvPolynomial.apolarAnnihilator`, `MvPolynomial.apolarAnnihilator_def`,
  `MvPolynomial.mem_apolarAnnihilator_iff`, `MvPolynomial.apolarAnnihilator_zero`,
  `MvPolynomial.apolarAnnihilator_smul`, `MvPolynomial.isHomogeneous_diffOp`,
  `MvPolynomial.diffOp_eq_zero_of_lt`, `MvPolynomial.isHomogeneous_apolarAnnihilator`,
  `MvPolynomial.apolarAnnihilatorHomog`, `MvPolynomial.toIdeal_apolarAnnihilatorHomog`
- `MvPolynomial.diffOp_eq_C_fischerBilin`, `MvPolynomial.eq_zero_of_forall_fischerBilin_eq_zero`,
  `MvPolynomial.apolarAnnihilator_eq_top_iff`, `MvPolynomial.mem_of_forall_diffOp_eq_zero`
- `MvPolynomial.linearForm`, `MvPolynomial.linearForm_def`, `MvPolynomial.linearForm_zero`,
  `MvPolynomial.linearForm_smul`, `MvPolynomial.eval_linearForm`,
  `MvPolynomial.isHomogeneous_linearForm`, `MvPolynomial.linearForm_eq_zero_iff`,
  `MvPolynomial.pderiv_linearForm_pow`, `MvPolynomial.diffOp_linearForm_pow`,
  `MvPolynomial.diffOp_linearForm_pow_eq_C`, `MvPolynomial.fischerBilin_linearForm_pow`,
  `MvPolynomial.diffOp_linearForm_pow_eq_zero_iff`
- `MvPolynomial.projPointIdeal`, `MvPolynomial.mem_projPointIdeal_iff_of_isHomogeneous`,
  `MvPolynomial.isPrime_projPointIdeal`, `MvPolynomial.not_irrelevant_le_projPointIdeal`,
  `MvPolynomial.projPointIdeal_injective`, `MvPolynomial.projPointsIdeal`,
  `MvPolynomial.mem_projPointsIdeal_iff_of_isHomogeneous`,
  `MvPolynomial.isRadical_projPointsIdeal`, `MvPolynomial.projPointsIdeal_empty`,
  `MvPolynomial.projPointsIdeal_singleton`, `MvPolynomial.projPointsIdeal_union`,
  `MvPolynomial.apolarity_lemma`, `MvPolynomial.apolarity_lemma_fin`
- `MvPolynomial.HasWaringRankAtMost`, `MvPolynomial.hasWaringRankAtMost_def`,
  `MvPolynomial.hasWaringRankAtMost_iff`, `MvPolynomial.waringRank`,
  `MvPolynomial.waringRank_def`, `MvPolynomial.waringRank_zero`,
  `MvPolynomial.HasWaringDecomp`, `MvPolynomial.HasWaringDecomp.hasWaringRankAtMost`,
  `MvPolynomial.hasWaringDecomp_iff_hasWaringRankAtMost`,
  `MvPolynomial.waringRank_eq_sInf_hasWaringDecomp`,
  `MvPolynomial.exists_hasWaringDecomp`, `MvPolynomial.hasWaringDecomp_waringRank`,
  `MvPolynomial.waringRank_le_of_hasWaringDecomp`, `MvPolynomial.le_waringRank_iff`,
  `MvPolynomial.waringRank_eq_sInf_apolar`, `MvPolynomial.waringRank_le_of_apolar`,
  `MvPolynomial.le_waringRank_of_forall_apolar`,
  `MvPolynomial.waringRank_X_zero_sq_rat`, `MvPolynomial.waringRank_X_zero_mul_X_one_rat`

## References

* Laura Brustenga i Moncusí, Shreedevi K. Masuti, *The Waring rank of binary binomial forms*,
  arXiv:2106.15658 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Apolar Annihilator and Homogeneous Degree Calculus -/

section DegreeCalculus

variable {σ R : Type*} [CommSemiring R]

private lemma isHomogeneous_hasseDeriv {α : σ →₀ ℕ} {F : MvPolynomial σ R} {a d : ℕ}
    (hα : α.degree = a) (hF : F.IsHomogeneous d) (had : a ≤ d) :
    (hasseDeriv α F).IsHomogeneous (d - a) := fun β hβ ↦ by
  rw [hasseDeriv_coeff] at hβ
  have hdeg : (β + α).degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (right_ne_zero_of_mul hβ)
  rw [map_add, hα] at hdeg
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]; omega

private lemma hasseDeriv_eq_zero_of_lt {α : σ →₀ ℕ} {F : MvPolynomial σ R} {a d : ℕ}
    (hα : α.degree = a) (hF : F.IsHomogeneous d) (hda : d < a) :
    hasseDeriv α F = 0 := by
  ext β
  rw [hasseDeriv_coeff, AddMonoidAlgebra.coeff_zero, zero_apply,
    hF.coeff_eq_zero (by rw [map_add, hα]; omega), mul_zero]

/-- Applying a degree-`a` homogeneous differential operator to a degree-`d` homogeneous polynomial
(`a ≤ d`) yields a homogeneous polynomial of degree `d - a`. -/
theorem isHomogeneous_diffOp {g F : MvPolynomial σ R} {a d : ℕ}
    (hg : g.IsHomogeneous a) (hF : F.IsHomogeneous d) (had : a ≤ d) :
    (diffOp g F).IsHomogeneous (d - a) := by
  rw [g.as_sum, map_sum, LinearMap.sum_apply]
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  rw [diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul R]
  have hdeg : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hα)
  exact (homogeneousSubmodule σ R (d - a)).smul_mem _
    ((homogeneousSubmodule σ R (d - a)).smul_mem _ (isHomogeneous_hasseDeriv hdeg hF had))

/-- A homogeneous differential operator of degree `a > d` annihilates every degree-`d` form. -/
theorem diffOp_eq_zero_of_lt {g F : MvPolynomial σ R} {a d : ℕ}
    (hg : g.IsHomogeneous a) (hF : F.IsHomogeneous d) (hda : d < a) :
    diffOp g F = 0 := by
  rw [g.as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdeg : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hα)
  rw [diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply,
    hasseDeriv_eq_zero_of_lt hdeg hF hda, smul_zero, smul_zero]

/-- On equal-degree homogeneous polynomials, `diffOp g F = C (fischerBilin σ R g F)`. -/
theorem diffOp_eq_C_fischerBilin {g F : MvPolynomial σ R} {d : ℕ}
    (hg : g.IsHomogeneous d) (hF : F.IsHomogeneous d) :
    diffOp g F = C (fischerBilin σ R g F) := by
  have hhom : (diffOp g F).IsHomogeneous 0 := by
    simpa only [Nat.sub_self] using isHomogeneous_diffOp hg hF le_rfl
  rw [← constantCoeff_diffOp_eq_fischerBilin g F,
    totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr hhom)]
  simp

end DegreeCalculus

section ApolarAnnihilator

variable {σ R : Type*} [CommRing R]

/-- The apolar (Macaulay) annihilator ideal `F^⊥ = { g | diffOp g F = 0 }` of `F`. -/
@[expose]
noncomputable def apolarAnnihilator (F : MvPolynomial σ R) : Ideal (MvPolynomial σ R) where
  carrier := { g | diffOp g F = 0 }
  add_mem' {g₁ g₂} h₁ h₂ := by
    change diffOp (g₁ + g₂) F = 0; rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  zero_mem' := by change diffOp (0 : MvPolynomial σ R) F = 0; rw [map_zero, LinearMap.zero_apply]
  smul_mem' h {g} hg := by
    change diffOp (h * g) F = 0; rw [diffOp_mul, mul_apply_eq_comp, hg, map_zero]

/-- Definitional carrier expansion of `apolarAnnihilator F`. -/
theorem apolarAnnihilator_def (F : MvPolynomial σ R) :
    (apolarAnnihilator F : Set (MvPolynomial σ R)) = { g | diffOp g F = 0 } := rfl

/-- Membership criterion: `g ∈ apolarAnnihilator F` iff `diffOp g F = 0`. -/
@[simp, grind =]
theorem mem_apolarAnnihilator_iff {F g : MvPolynomial σ R} :
    g ∈ apolarAnnihilator F ↔ diffOp g F = 0 := Iff.rfl

/-- The apolar annihilator of `0` is `⊤`. -/
@[simp, grind =]
theorem apolarAnnihilator_zero : apolarAnnihilator (0 : MvPolynomial σ R) = ⊤ := by
  ext; simp [mem_apolarAnnihilator_iff]

/-- `apolarAnnihilator F = ⊤` if and only if `F = 0`. -/
@[simp, grind =]
theorem apolarAnnihilator_eq_top_iff {F : MvPolynomial σ R} :
    apolarAnnihilator F = ⊤ ↔ F = 0 := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · have h1 : (1 : MvPolynomial σ R) ∈ apolarAnnihilator F := htop ▸ Submodule.mem_top
    rwa [mem_apolarAnnihilator_iff, map_one, one_apply_eq_self] at h1
  · rintro rfl; exact apolarAnnihilator_zero

/-- Scaling a polynomial by a nonzero field element preserves its apolar annihilator. -/
theorem apolarAnnihilator_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (F : MvPolynomial σ K) : apolarAnnihilator (c • F) = apolarAnnihilator F := by
  ext; simp only [mem_apolarAnnihilator_iff, map_smul, smul_eq_zero, hc, false_or]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- If `F` is homogeneous of degree `d`, then `apolarAnnihilator F` is a homogeneous ideal. -/
theorem isHomogeneous_apolarAnnihilator {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (apolarAnnihilator F).IsHomogeneous (homogeneousSubmodule σ R) := by
  intro a g hg
  rw [mem_apolarAnnihilator_iff] at hg ⊢
  change diffOp ((decomposition.decompose' g a : MvPolynomial σ R)) F = 0
  rw [decomposition.decompose'_apply]
  by_cases had : a ≤ d
  · have hsum : diffOp g F =
        ∑ k ∈ Finset.range (g.totalDegree + 1), diffOp (homogeneousComponent k g) F := by
      conv_lhs => rw [← sum_homogeneousComponent g]
      rw [map_sum, LinearMap.sum_apply]
    have hcomp := congrArg (homogeneousComponent (d - a)) (hsum.symm.trans hg)
    rw [map_zero, map_sum] at hcomp
    have hterm : ∀ k ∈ Finset.range (g.totalDegree + 1),
        homogeneousComponent (d - a) (diffOp (homogeneousComponent k g) F) =
          if k = a then diffOp (homogeneousComponent a g) F else 0 := fun k _ ↦ by
      by_cases hkd : k ≤ d
      · have hhom := isHomogeneous_diffOp (homogeneousComponent_isHomogeneous k g) hF hkd
        rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule (d - k) _).mpr hhom)]
        by_cases hka : k = a
        · subst hka; simp
        · have hne : d - a ≠ d - k := by omega
          simp [hka, hne]
      · simp [diffOp_eq_zero_of_lt (homogeneousComponent_isHomogeneous k g) hF (by omega),
          show k ≠ a by omega]
    rw [Finset.sum_congr rfl hterm] at hcomp
    by_cases ha : a ∈ Finset.range (g.totalDegree + 1)
    · simpa [ha] using hcomp
    · rw [homogeneousComponent_eq_zero a g (by rw [Finset.mem_range] at ha; omega),
        map_zero, LinearMap.zero_apply]
  · exact diffOp_eq_zero_of_lt (homogeneousComponent_isHomogeneous a g) hF (by omega)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The apolar annihilator of a homogeneous polynomial `F` bundled as a `HomogeneousIdeal`. -/
@[expose]
noncomputable def apolarAnnihilatorHomog {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    HomogeneousIdeal (homogeneousSubmodule σ R) :=
  ⟨apolarAnnihilator F, isHomogeneous_apolarAnnihilator hF⟩

/-- Underlying ideal of `apolarAnnihilatorHomog hF`. -/
@[simp, grind =]
theorem toIdeal_apolarAnnihilatorHomog {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (apolarAnnihilatorHomog hF).toIdeal = apolarAnnihilator F := rfl

end ApolarAnnihilator

/-! ### 2. Nondegeneracy of `fischerBilin` and `diffOp` in Characteristic Zero -/

section Nondegeneracy

variable {σ K : Type*} [Field K] [CharZero K]

/-- In characteristic zero, `fischerBilin` is nondegenerate on each homogeneous piece. -/
theorem eq_zero_of_forall_fischerBilin_eq_zero {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d)
    (h : ∀ g : MvPolynomial σ K, g.IsHomogeneous d → fischerBilin σ K g F = 0) : F = 0 := by
  classical
  ext α
  rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_cases hdeg : α.degree = d
  · have hzero := h (monomial α 1) (isHomogeneous_monomial 1 hdeg)
    rw [fischerBilin_def, support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton,
      coeff_monomial, ite_eq_left rfl, mul_one] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))
  · exact hF.coeff_eq_zero hdeg

private noncomputable def fischerDualMap (d : ℕ) :
    homogeneousSubmodule σ K d →ₗ[K] Module.Dual K (homogeneousSubmodule σ K d) where
  toFun g := { toFun F := fischerBilin σ K g.val F.val, map_add' _ _ := by simp,
               map_smul' _ _ := by simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- **Double annihilator on homogeneous pieces**: for finite `σ` in characteristic zero, every
`F : homogeneousSubmodule σ K d` killed by all degree-`d` operators killing `W` lies in `W`. -/
theorem mem_of_forall_diffOp_eq_zero [Finite σ] {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) (F : homogeneousSubmodule σ K d)
    (h : ∀ g ∈ homogeneousSubmodule σ K d, (∀ w ∈ W, diffOp g w.val = 0) → diffOp g F.val = 0) :
    F ∈ W := by
  have : Module.Finite K (homogeneousSubmodule σ K d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ K d)
  let Φ := fischerDualMap (σ := σ) (K := K) d
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro g hg; apply Subtype.ext
    refine eq_zero_of_forall_fischerBilin_eq_zero
        ((mem_homogeneousSubmodule d g.val).mp g.property) ?_
    intro q hq; simpa [Φ, fischerDualMap, fischerBilin_comm] using LinearMap.congr_fun hg ⟨q, hq⟩
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := homogeneousSubmodule σ K d)).symm).mp hΦ_inj
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W F]
  intro φ hφ; obtain ⟨g, rfl⟩ := hΦ_surj φ
  have hdiffW : ∀ w ∈ W, diffOp g.val w.val = 0 := fun w hw ↦ by
    rw [diffOp_eq_C_fischerBilin ((mem_homogeneousSubmodule d g.val).mp g.property)
      ((mem_homogeneousSubmodule d w.val).mp w.property)]
    have hgw : fischerBilin σ K g.val w.val = 0 := (Submodule.mem_dualAnnihilator (Φ g)).mp hφ w hw
    rw [hgw, map_zero]
  have hdiffF := h g.val g.property hdiffW
  rw [diffOp_eq_C_fischerBilin ((mem_homogeneousSubmodule d g.val).mp g.property)
    ((mem_homogeneousSubmodule d F.val).mp F.property)] at hdiffF
  exact C_eq_zero.mp hdiffF

end Nondegeneracy

/-! ### 3. Linear Forms and Their `d`-th Powers -/

section LinearFormSemiring

variable {σ R : Type*} [CommSemiring R] [Fintype σ]

/-- The homogeneous linear form `∑ i, C (v i) * X i` associated to `v : σ → R`. -/
@[expose]
noncomputable def linearForm (v : σ → R) : MvPolynomial σ R := ∑ i : σ, C (v i) * X i

/-- Definitional expansion of `linearForm v`. -/
theorem linearForm_def (v : σ → R) : linearForm v = ∑ i : σ, C (v i) * X i := rfl

/-- The linear form of the zero vector is `0`. -/
@[simp, grind =]
theorem linearForm_zero : linearForm (0 : σ → R) = 0 := by simp [linearForm_def]

/-- Scaling the coefficient vector scales `linearForm v` by `C c`. -/
@[simp, grind =]
theorem linearForm_smul (c : R) (v : σ → R) : linearForm (c • v) = C c * linearForm v := by
  simp only [linearForm_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

/-- Evaluating `linearForm v` at `x : σ → R` computes `∑ i, v i * x i`. -/
@[simp, grind =]
theorem eval_linearForm (v x : σ → R) : eval x (linearForm v) = ∑ i : σ, v i * x i := by
  simp [linearForm_def]

/-- Every linear form `linearForm v` is homogeneous of degree `1`. -/
theorem isHomogeneous_linearForm (v : σ → R) : (linearForm v).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (v i) i

/-- `linearForm v = 0` if and only if `v = 0`. -/
@[simp, grind =]
theorem linearForm_eq_zero_iff {v : σ → R} : linearForm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i
    have hcoeff := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single i 1)) h
    classical
    simp only [linearForm_def, coeff_sum, coeff_C_mul, coeff_X, AddMonoidAlgebra.coeff_zero,
      zero_apply] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      simp [Finsupp.single_left_inj, hji.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  · rintro rfl; exact linearForm_zero

/-- The partial derivative of `linearForm v` with respect to `X i` is `C (v i)`. -/
@[simp, grind =]
theorem pderiv_linearForm (i : σ) (v : σ → R) : pderiv i (linearForm v) = C (v i) := by
  classical
  rw [linearForm_def, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hji; rw [pderiv_C_mul, pderiv_X_of_ne hji, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Differentiating `linearForm v ^ (d + 1)` with respect to `X i` yields
`C (d + 1) * C (v i) * linearForm v ^ d`. -/
theorem pderiv_linearForm_pow (i : σ) (v : σ → R) (d : ℕ) :
    pderiv i (linearForm v ^ (d + 1)) = C ((d + 1 : ℕ) : R) * C (v i) * linearForm v ^ d := by
  rw [pderiv_pow, Nat.add_sub_cancel, pderiv_linearForm, map_natCast]; ring

private lemma diffOp_monomial_linearForm_pow (v : σ → R) :
    ∀ (a : ℕ) (α : σ →₀ ℕ) (c : R) (d : ℕ), α.degree = a → a ≤ d →
      diffOp (monomial α c) (linearForm v ^ d) =
        C ((d.descFactorial a : ℕ) : R) * C (eval v (monomial α c)) * linearForm v ^ (d - a)
  | 0, α, c, d, hα, _ => by
    have hα0 : α = 0 := by
      ext j; rw [zero_apply]
      have hle : α j ≤ α.degree := by
        rw [Finsupp.degree_apply]
        by_cases hj : j ∈ α.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
        · simp [Finsupp.notMem_support_iff.mp hj]
      omega
    subst hα0
    rw [monomial_zero', diffOp_C, LinearMap.smul_apply, one_apply_eq_self, eval_C,
      Nat.descFactorial_zero, Nat.cast_one, map_one, one_mul, Nat.sub_zero, smul_eq_C_mul]
  | a + 1, α, c, d, hα, had => by
    have hα_ne : α ≠ 0 := by rintro rfl; simp at hα
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra! h; exact hα_ne (Finsupp.ext h)
    let β : σ →₀ ℕ := α - Finsupp.single i 1
    have hα_eq : α = β + Finsupp.single i 1 := by
      ext j; classical
      by_cases hji : j = i
      · subst hji; simp only [β, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [β, hji]
    have hβ_deg : β.degree = a := by
      have h1 := congrArg Finsupp.degree hα_eq; rw [hα, map_add, Finsupp.degree_single] at h1; omega
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hmon : monomial α c = monomial β c * X i := by
      rw [hα_eq, X, monomial_mul_monomial, mul_one]
    rw [hmon, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe,
      pderiv_linearForm_pow, ← map_mul, ← smul_eq_C_mul, map_smul, smul_eq_C_mul,
      diffOp_monomial_linearForm_pow v a β c d' hβ_deg (by omega),
      Nat.succ_descFactorial_succ, Nat.succ_sub_succ, Nat.cast_mul, map_mul,
      eval_mul, eval_X, map_mul, map_mul]
    ring

/-- **Differential action on powers of linear forms**: for `g` homogeneous of degree `a ≤ d`,
`diffOp g (linearForm v ^ d) = C (d.descFactorial a) * C (eval v g) * linearForm v ^ (d - a)`. -/
theorem diffOp_linearForm_pow {g : MvPolynomial σ R} {a d : ℕ} (v : σ → R)
    (hg : g.IsHomogeneous a) (had : a ≤ d) :
    diffOp g (linearForm v ^ d) =
      C ((d.descFactorial a : ℕ) : R) * C (eval v g) * linearForm v ^ (d - a) := by
  rw [g.as_sum, map_sum, LinearMap.sum_apply, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hα)
  exact diffOp_monomial_linearForm_pow v a α (g.coeff α) d hdeg had

/-- In equal degree `d`, `diffOp g (linearForm v ^ d) = C (d!) * C (eval v g)`. -/
theorem diffOp_linearForm_pow_eq_C {g : MvPolynomial σ R} {d : ℕ} (v : σ → R)
    (hg : g.IsHomogeneous d) :
    diffOp g (linearForm v ^ d) = C ((d.factorial : ℕ) : R) * C (eval v g) := by
  rw [diffOp_linearForm_pow v hg le_rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]

/-- In equal degree `d`, `fischerBilin σ R g (linearForm v ^ d) = d! * eval v g`. -/
theorem fischerBilin_linearForm_pow {g : MvPolynomial σ R} {d : ℕ} (v : σ → R)
    (hg : g.IsHomogeneous d) :
    fischerBilin σ R g (linearForm v ^ d) = (d.factorial : R) * eval v g := by
  rw [← constantCoeff_diffOp_eq_fischerBilin, diffOp_linearForm_pow_eq_C v hg,
    map_mul, constantCoeff_C, constantCoeff_C]

end LinearFormSemiring

section LinearFormCharZero

variable {σ K : Type*} [Field K] [CharZero K] [Fintype σ]

/-- Over a characteristic-zero field, a degree-`a` homogeneous operator (`a ≤ d`) annihilates
`linearForm v ^ d` for `v ≠ 0` if and only if `eval v g = 0`. -/
theorem diffOp_linearForm_pow_eq_zero_iff {g : MvPolynomial σ K} {a d : ℕ} {v : σ → K}
    (hg : g.IsHomogeneous a) (had : a ≤ d) (hv : v ≠ 0) :
    diffOp g (linearForm v ^ d) = 0 ↔ eval v g = 0 := by
  rw [diffOp_linearForm_pow v hg had]
  have hdesc : d.descFactorial a ≠ 0 := by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hlin : linearForm v ^ (d - a) ≠ 0 := pow_ne_zero _ (mt linearForm_eq_zero_iff.mp hv)
  rw [mul_eq_zero, mul_eq_zero, or_iff_left hlin, C_eq_zero, C_eq_zero, Nat.cast_eq_zero,
    or_iff_right hdesc]

end LinearFormCharZero

/-! ### 4. Projective Point Ideals and the Apolarity Lemma -/

section ProjectivePointIdeal

variable {σ K : Type*} [Field K]

private lemma eval_homogeneousComponent_eq_zero_iff_of_mk_eq {v : σ → K} (hv : v ≠ 0)
    {P : Projectivization K (σ → K)} (hP : Projectivization.mk K v hv = P)
    (d : ℕ) (g : MvPolynomial σ K) :
    eval P.rep (homogeneousComponent d g) = 0 ↔ eval v (homogeneousComponent d g) = 0 := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv).mp
    (P.mk_rep.trans hP.symm)
  have hsmul : eval (u • v) (homogeneousComponent d g) =
      (u : K) ^ d * eval v (homogeneousComponent d g) := by
    simpa only [Units.smul_def, smul_eq_mul] using
      (homogeneousComponent_isHomogeneous d g).eval_smul (u : K) v
  rw [← hu, hsmul]; simp [pow_ne_zero d u.ne_zero]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous vanishing ideal `I(P)` of a projective point `P : Projectivization K (σ → K)`. -/
@[expose]
noncomputable def projPointIdeal (P : Projectivization K (σ → K)) :
    HomogeneousIdeal (homogeneousSubmodule σ K) where
  carrier := { g | ∀ d : ℕ, eval P.rep (homogeneousComponent d g) = 0 }
  add_mem' {g₁ g₂} h₁ h₂ d := by rw [map_add, map_add, h₁ d, h₂ d, add_zero]
  zero_mem' d := by rw [map_zero, map_zero]
  smul_mem' f {g} hg d := by
    classical
    rw [smul_eq_mul, ← decomposition.decompose'_apply]
    change eval P.rep ((DirectSum.decompose (homogeneousSubmodule σ K) (f * g) d : _)) = 0
    rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply, map_sum]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    rw [map_mul]
    change _ * eval P.rep ((decomposition.decompose' g ij.2 : _)) = 0
    rw [decomposition.decompose'_apply, hg ij.2, mul_zero]
  is_homogeneous' a g hg d := by
    change eval P.rep (homogeneousComponent d ((decomposition.decompose' g a : _))) = 0
    rw [decomposition.decompose'_apply]
    by_cases hda : d = a
    · subst hda; rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d g)]
      exact hg d
    · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule a _).mpr
        (homogeneousComponent_isHomogeneous a g)), ite_eq_right hda, map_zero]

/-- Definitional membership criterion for `projPointIdeal P`. -/
@[simp, grind =]
theorem mem_projPointIdeal_iff {P : Projectivization K (σ → K)} {g : MvPolynomial σ K} :
    g ∈ projPointIdeal P ↔ ∀ d : ℕ, eval P.rep (homogeneousComponent d g) = 0 := Iff.rfl

/-- For `g` homogeneous of degree `d` and `Projectivization.mk K v hv = P`,
`g ∈ projPointIdeal P ↔ eval v g = 0`. -/
theorem mem_projPointIdeal_iff_of_isHomogeneous {P : Projectivization K (σ → K)}
    {v : σ → K} (hv : v ≠ 0) (hP : Projectivization.mk K v hv = P)
    {g : MvPolynomial σ K} {d : ℕ} (hg : g.IsHomogeneous d) :
    g ∈ projPointIdeal P ↔ eval v g = 0 := by
  rw [mem_projPointIdeal_iff]
  refine ⟨fun h ↦ ?_, fun hv0 n ↦ ?_⟩
  · have hd := (eval_homogeneousComponent_eq_zero_iff_of_mk_eq hv hP d g).mp (h d)
    rwa [homogeneousComponent_eq_self hg] at hd
  · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule d g).mpr hg)]
    split_ifs with hnd
    · subst hnd
      have hrep := (eval_homogeneousComponent_eq_zero_iff_of_mk_eq hv hP n g).mpr
        (by rwa [homogeneousComponent_eq_self hg])
      rwa [homogeneousComponent_eq_self hg] at hrep
    · simp

/-- The vanishing ideal of a projective point is prime. -/
theorem isPrime_projPointIdeal (P : Projectivization K (σ → K)) :
    (projPointIdeal P).toIdeal.IsPrime := by
  refine (projPointIdeal P).isHomogeneous.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    have h1 : (1 : MvPolynomial σ K) ∈ projPointIdeal P := by
      rw [← HomogeneousIdeal.mem_iff, htop]; exact Submodule.mem_top
    have h0 := (mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep
      (isHomogeneous_one σ K)).mp h1
    simp at h0
  · rintro x y ⟨dx, hx⟩ ⟨dy, hy⟩ hxy
    have hprod : (x * y).IsHomogeneous (dx + dy) :=
      ((mem_homogeneousSubmodule dx x).mp hx).mul ((mem_homogeneousSubmodule dy y).mp hy)
    rw [HomogeneousIdeal.mem_iff,
      mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hprod,
      map_mul, mul_eq_zero] at hxy
    rwa [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_iff,
      mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hx,
      mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hy]

/-- The vanishing ideal of a projective point does not contain the irrelevant ideal. -/
theorem not_irrelevant_le_projPointIdeal (P : Projectivization K (σ → K)) :
    ¬ HomogeneousIdeal.irrelevant (homogeneousSubmodule σ K) ≤ projPointIdeal P := by
  intro hle
  obtain ⟨i, hi⟩ : ∃ i : σ, P.rep i ≠ 0 := by
    by_contra! h; exact P.rep_ne_zero (_root_.funext h)
  have hXi : (X i : MvPolynomial σ K) ∈ projPointIdeal P :=
    hle (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
      ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X K i)))
  have hval := (mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep
    (isHomogeneous_X K i)).mp hXi
  rw [eval_X] at hval; exact hi hval

/-- Distinct projective points have distinct vanishing ideals. -/
theorem projPointIdeal_injective : Function.Injective (projPointIdeal (σ := σ) (K := K)) := by
  intro P Q hPQ
  obtain ⟨i, hi⟩ : ∃ i : σ, P.rep i ≠ 0 := by
    by_contra! h; exact P.rep_ne_zero (_root_.funext h)
  have hQi : Q.rep i ≠ 0 := fun h0 ↦ by
    have hXiQ : (X i : MvPolynomial σ K) ∈ projPointIdeal Q :=
      (mem_projPointIdeal_iff_of_isHomogeneous Q.rep_ne_zero Q.mk_rep
        (isHomogeneous_X K i)).mpr (by simp [h0])
    rw [← hPQ] at hXiQ
    have hXiP := (mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep
      (isHomogeneous_X K i)).mp hXiQ
    rw [eval_X] at hXiP; exact hi hXiP
  have hprop : ∀ j : σ, (P.rep i / Q.rep i) * Q.rep j = P.rep j := fun j ↦ by
    let L : MvPolynomial σ K := C (P.rep j) * X i - C (P.rep i) * X j
    have hLhom : L.IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X (P.rep j) i).sub (isHomogeneous_C_mul_X (P.rep i) j)
    have hLP : L ∈ projPointIdeal P := by
      rw [mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hLhom]
      simp only [L, map_sub, map_mul, eval_C, eval_X]; ring
    rw [hPQ] at hLP
    have hLQ := (mem_projPointIdeal_iff_of_isHomogeneous Q.rep_ne_zero Q.mk_rep hLhom).mp hLP
    simp only [L, map_sub, map_mul, eval_C, eval_X, sub_eq_zero] at hLQ
    rw [div_mul_eq_mul_div, ← hLQ, mul_div_cancel_right₀ _ hQi]
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨P.rep i / Q.rep i, _root_.funext hprop⟩

/-- The homogeneous vanishing ideal `I(X) = ⋂_{P ∈ X} I(P)` of a set `X` of projective points. -/
@[expose]
noncomputable def projPointsIdeal (X : Set (Projectivization K (σ → K))) :
    HomogeneousIdeal (homogeneousSubmodule σ K) := ⨅ P ∈ X, projPointIdeal P

/-- Definitional expansion of `projPointsIdeal X`. -/
theorem projPointsIdeal_def (X : Set (Projectivization K (σ → K))) :
    projPointsIdeal X = ⨅ P ∈ X, projPointIdeal P := rfl

/-- Membership criterion for `projPointsIdeal X`. -/
@[simp, grind =]
theorem mem_projPointsIdeal_iff {X : Set (Projectivization K (σ → K))} {g : MvPolynomial σ K} :
    g ∈ projPointsIdeal X ↔ ∀ P ∈ X, g ∈ projPointIdeal P := by
  rw [projPointsIdeal_def, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_iInf₂]
  simp only [Ideal.mem_iInf, HomogeneousIdeal.mem_iff]

/-- A homogeneous polynomial `g` belongs to `projPointsIdeal X` iff `eval P.rep g = 0` on `X`. -/
theorem mem_projPointsIdeal_iff_of_isHomogeneous {X : Set (Projectivization K (σ → K))}
    {g : MvPolynomial σ K} {d : ℕ} (hg : g.IsHomogeneous d) :
    g ∈ projPointsIdeal X ↔ ∀ P ∈ X, eval P.rep g = 0 := by
  rw [mem_projPointsIdeal_iff]
  exact forall₂_congr fun P _ ↦ mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hg

/-- The vanishing ideal of any set of projective points is radical. -/
theorem isRadical_projPointsIdeal (X : Set (Projectivization K (σ → K))) :
    (projPointsIdeal X).toIdeal.IsRadical := by
  rw [projPointsIdeal_def, HomogeneousIdeal.toIdeal_iInf₂]
  exact Ideal.isRadical_iInf _ fun P ↦
    Ideal.isRadical_iInf _ fun _ ↦ (isPrime_projPointIdeal P).isRadical

/-- The vanishing ideal of `∅` is `⊤`. -/
@[simp, grind =]
theorem projPointsIdeal_empty :
    projPointsIdeal (∅ : Set (Projectivization K (σ → K))) = ⊤ := by ext; simp

/-- The vanishing ideal of `{P}` is `projPointIdeal P`. -/
@[simp, grind =]
theorem projPointsIdeal_singleton (P : Projectivization K (σ → K)) :
    projPointsIdeal ({P} : Set (Projectivization K (σ → K))) = projPointIdeal P := by ext; simp

/-- The vanishing ideal of `X ∪ Y` is `projPointsIdeal X ⊓ projPointsIdeal Y`. -/
@[simp, grind =]
theorem projPointsIdeal_union (X Y : Set (Projectivization K (σ → K))) :
    projPointsIdeal (X ∪ Y) = projPointsIdeal X ⊓ projPointsIdeal Y := by
  ext g
  simp only [HomogeneousIdeal.mem_iff, mem_projPointsIdeal_iff, Set.mem_union,
    HomogeneousIdeal.toIdeal_inf, Ideal.mem_inf]
  exact ⟨fun h ↦ ⟨fun P hP ↦ h P (Or.inl hP), fun P hP ↦ h P (Or.inr hP)⟩,
    fun ⟨hX, hY⟩ P hP ↦ hP.elim (hX P) (hY P)⟩

end ProjectivePointIdeal

section ApolarityLemma

variable {σ K : Type*} [Field K] [CharZero K] [Fintype σ]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The Apolarity Lemma**: for homogeneous `F` of degree `d` in characteristic zero and finite
`X ⊆ ℙ(σ → K)`, `(projPointsIdeal X).toIdeal ≤ apolarAnnihilator F` iff `F` is a `K`-linear
combination of `linearForm P.rep ^ d` for `P ∈ X`. -/
theorem apolarity_lemma {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d)
    (X : Finset (Projectivization K (σ → K))) :
    (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ≤ apolarAnnihilator F ↔
      ∃ c : X → K, F = ∑ P : X, C (c P) * linearForm P.val.rep ^ d := by
  constructor
  · intro hle
    let fpow : X → homogeneousSubmodule σ K d := fun P ↦ ⟨linearForm P.val.rep ^ d, by
      simpa only [mem_homogeneousSubmodule, one_mul] using
        (isHomogeneous_linearForm P.val.rep).pow d⟩
    let W : Submodule K (homogeneousSubmodule σ K d) := Submodule.span K (Set.range fpow)
    have hFmem : (⟨F, hF⟩ : homogeneousSubmodule σ K d) ∈ W := by
      refine mem_of_forall_diffOp_eq_zero W ⟨F, hF⟩ fun g hg hW ↦ ?_
      have hg_hom : g.IsHomogeneous d := (mem_homogeneousSubmodule d g).mp hg
      have hg_in : g ∈ projPointsIdeal (X : Set (Projectivization K (σ → K))) := by
        rw [mem_projPointsIdeal_iff_of_isHomogeneous hg_hom]; intro P hP
        exact (diffOp_linearForm_pow_eq_zero_iff hg_hom le_rfl P.rep_ne_zero).mp
          (hW (fpow ⟨P, hP⟩) (Submodule.subset_span ⟨⟨P, hP⟩, rfl⟩))
      exact mem_apolarAnnihilator_iff.mp (hle hg_in)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hFmem
    refine ⟨c, ?_⟩
    have hc' := congrArg Subtype.val hc
    rw [Submodule.coe_sum] at hc'
    simp only [SetLike.val_smul, smul_eq_C_mul, fpow] at hc'
    exact hc'.symm
  · rintro ⟨c, rfl⟩ g hg
    rw [mem_apolarAnnihilator_iff, map_sum]
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul]
    suffices diffOp g (linearForm P.val.rep ^ d) = 0 by rw [this, smul_zero]
    conv_lhs => rw [← sum_homogeneousComponent g]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hga_hom := homogeneousComponent_isHomogeneous a g
    have hga_in := homogeneousComponent_mem_of_mem
      (projPointsIdeal (X : Set (Projectivization K (σ → K)))).isHomogeneous hg a
    by_cases had : a ≤ d
    · exact (diffOp_linearForm_pow_eq_zero_iff hga_hom had P.val.rep_ne_zero).mpr
        ((mem_projPointsIdeal_iff_of_isHomogeneous hga_hom).mp hga_in P.val P.property)
    · have hpow_hom : (linearForm P.val.rep ^ d).IsHomogeneous d := by
        simpa only [one_mul] using (isHomogeneous_linearForm P.val.rep).pow d
      exact diffOp_eq_zero_of_lt hga_hom hpow_hom (by omega)

/-- **Tuple-indexed Apolarity Lemma**: for nonzero `v : Fin r → (σ → K)` with projective image `X`,
`(projPointsIdeal X).toIdeal ≤ apolarAnnihilator F` iff `F` is in the span of
`linearForm (v i) ^ d`. -/
theorem apolarity_lemma_fin [DecidableEq (Projectivization K (σ → K))]
    {F : MvPolynomial σ K} {d r : ℕ} (hF : F.IsHomogeneous d)
    (v : Fin r → (σ → K)) (hv : ∀ i, v i ≠ 0) :
    let X : Finset (Projectivization K (σ → K)) :=
      Finset.univ.image fun i ↦ Projectivization.mk K (v i) (hv i)
    (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ≤ apolarAnnihilator F ↔
      ∃ α : Fin r → K, F = ∑ i : Fin r, C (α i) * linearForm (v i) ^ d := by
  intro X
  rw [apolarity_lemma hF X]
  let π : Fin r → Projectivization K (σ → K) := fun i ↦ Projectivization.mk K (v i) (hv i)
  choose u hu using fun i ↦ Projectivization.exists_smul_eq_mk_rep K (v i) (hv i)
  have hpow_rep : ∀ i : Fin r,
      linearForm (π i).rep ^ d = C ((u i : K) ^ d) * linearForm (v i) ^ d := fun i ↦ by
    rw [← hu i, Units.smul_def, linearForm_smul, mul_pow, map_pow]
  constructor
  · rintro ⟨c, rfl⟩
    choose idx hidx using fun P : X ↦ Finset.mem_image.mp P.property
    have hidx_inj : Function.Injective idx := fun P Q h ↦ Subtype.ext <| by
      rw [← (hidx P).2, ← (hidx Q).2, h]
    classical
    refine ⟨fun i ↦ if h : ∃ P : X, idx P = i then c h.choose * (u i : K) ^ d else 0, ?_⟩
    have hsum_eq :
        ∑ i : Fin r, C (if h : ∃ P : X, idx P = i then c h.choose * (u i : K) ^ d else 0) *
            linearForm (v i) ^ d =
          ∑ i ∈ Finset.univ.image idx,
            C (if h : ∃ P : X, idx P = i then c h.choose * (u i : K) ^ d else 0) *
              linearForm (v i) ^ d := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp [show ¬ ∃ P : X, idx P = i from fun ⟨P, hp⟩ ↦
        hi (hp ▸ Finset.mem_image_of_mem idx (Finset.mem_univ P))]
    rw [hsum_eq, Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hex : ∃ Q : X, idx Q = idx P := ⟨P, rfl⟩
    rw [dite_eq_left hex, hidx_inj hex.choose_spec, ← (hidx P).2, hpow_rep (idx P),
      map_mul, mul_assoc]
  · rintro ⟨α, rfl⟩
    refine ⟨fun P ↦ ∑ i : Fin r with π i = P.val, α i * ((u i)⁻¹ : K) ^ d, ?_⟩
    rw [Finset.sum_coe_sort X (fun P ↦
      C (∑ i : Fin r with π i = P, α i * ((u i)⁻¹ : K) ^ d) * linearForm P.rep ^ d)]
    have hcongr : ∀ P ∈ X,
        C (∑ i : Fin r with π i = P, α i * ((u i)⁻¹ : K) ^ d) * linearForm P.rep ^ d =
          ∑ i : Fin r with π i = P, C (α i) * linearForm (v i) ^ d := fun P _ ↦ by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← (Finset.mem_filter.mp hi).2, hpow_rep i, map_mul, ← mul_assoc, mul_assoc (C (α i)),
        ← map_mul, ← mul_pow, inv_mul_cancel₀ (u i).ne_zero, one_pow, map_one, mul_one]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_fiberwise_of_maps_to (g := π)]
    exact fun i _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ i)

end ApolarityLemma

/-! ### 5. Waring Decompositions, Waring Rank, and Concrete Witnesses -/

section HasWaringRankAtMost

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `F : MvPolynomial σ R` has degree-`d` Waring rank at most `r` if it is a
weighted sum of `r` `d`-th powers of homogeneous linear forms over `R`. -/
@[expose]
def HasWaringRankAtMost (d r : ℕ) (F : MvPolynomial σ R) : Prop :=
  ∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
    (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F

/-- Definitional expansion of `HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_def (d r : ℕ) (F : MvPolynomial σ R) :
    HasWaringRankAtMost d r F =
      (∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
        (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F) := rfl

/-- Characterization of `HasWaringRankAtMost` as an existential power-sum representation. -/
@[grind =]
theorem hasWaringRankAtMost_iff (d r : ℕ) (F : MvPolynomial σ R) :
    HasWaringRankAtMost d r F ↔
      ∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
        (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F := Iff.rfl

/-- The **Waring rank** of `F` in degree `d`: `sInf { r | HasWaringRankAtMost d r F }`. -/
@[expose]
noncomputable def waringRank (F : MvPolynomial σ R) (d : ℕ) : ℕ :=
  sInf { r : ℕ | HasWaringRankAtMost d r F }

/-- Definitional expansion of `waringRank`. -/
theorem waringRank_def (F : MvPolynomial σ R) (d : ℕ) :
    waringRank F d = sInf { r : ℕ | HasWaringRankAtMost d r F } := rfl

/-- The Waring rank of `0` is `0`. -/
@[simp, grind =]
theorem waringRank_zero (d : ℕ) : waringRank (0 : MvPolynomial σ R) d = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩)

end HasWaringRankAtMost

section WaringRank

variable {σ K : Type*} [Field K] [Fintype σ]

/-- `F` has a Waring decomposition of degree `d` and length `r` if it is a `K`-linear combination
of `d`-th powers of `r` nonzero linear forms. -/
@[expose]
def HasWaringDecomp (F : MvPolynomial σ K) (d r : ℕ) : Prop :=
  ∃ (α : Fin r → K) (v : Fin r → (σ → K)),
    (∀ i, v i ≠ 0) ∧ F = ∑ i : Fin r, C (α i) * linearForm (v i) ^ d

/-- Definitional expansion of `HasWaringDecomp`. -/
theorem hasWaringDecomp_def (F : MvPolynomial σ K) (d r : ℕ) :
    HasWaringDecomp F d r = ∃ (α : Fin r → K) (v : Fin r → (σ → K)),
      (∀ i, v i ≠ 0) ∧ F = ∑ i : Fin r, C (α i) * linearForm (v i) ^ d := rfl

/-- Any `HasWaringDecomp` induces `HasWaringRankAtMost`. -/
theorem HasWaringDecomp.hasWaringRankAtMost {F : MvPolynomial σ K} {d r : ℕ}
    (h : HasWaringDecomp F d r) : HasWaringRankAtMost d r F := by
  rcases h with ⟨α, v, -, rfl⟩
  exact ⟨α, fun i ↦ linearForm (v i), fun i ↦ isHomogeneous_linearForm (v i), rfl⟩

/-- When `σ` is nonempty, `HasWaringDecomp F d r` is equivalent to `HasWaringRankAtMost d r F`. -/
theorem hasWaringDecomp_iff_hasWaringRankAtMost [Nonempty σ] (F : MvPolynomial σ K) (d r : ℕ) :
    HasWaringDecomp F d r ↔ HasWaringRankAtMost d r F := by
  refine ⟨HasWaringDecomp.hasWaringRankAtMost, ?_⟩
  rintro ⟨c, l, hl, rfl⟩
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let v₀ : σ → K := Pi.single i₀ 1
  have hv₀ : v₀ ≠ 0 := fun h ↦
    one_ne_zero (α := K) (by simpa [v₀] using congrFun h i₀)
  let u : Fin r → (σ → K) := fun i j ↦ (l i).coeff (Finsupp.single j (1 : ℕ))
  have hl_eq : ∀ i, l i = linearForm (u i) := fun i ↦ by
    have hcomp := homogeneousComponent_one_eq_sum (l i)
    rw [homogeneousComponent_eq_self (hl i)] at hcomp
    simpa [u, linearForm_def, smul_eq_C_mul] using hcomp
  refine ⟨fun i ↦ if u i = 0 then (if d = 0 then c i else 0) else c i,
    fun i ↦ if u i = 0 then v₀ else u i,
    fun i ↦ by dsimp only; split_ifs with h <;> assumption, ?_⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  by_cases hui : u i = 0
  · simp only [hui, ↓reduceIte, hl_eq i, linearForm_zero]
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simp [zero_pow hd, hd]
  · simp [hui, hl_eq i]

/-- When `σ` is nonempty, `waringRank F d = sInf { r : ℕ | HasWaringDecomp F d r }`. -/
theorem waringRank_eq_sInf_hasWaringDecomp [Nonempty σ] (F : MvPolynomial σ K) (d : ℕ) :
    waringRank F d = sInf { r : ℕ | HasWaringDecomp F d r } := by
  simp only [waringRank_def, hasWaringDecomp_iff_hasWaringRankAtMost]

/-- `0` admits a length-`0` Waring decomposition in every degree `d`. -/
theorem hasWaringDecomp_zero (d : ℕ) : HasWaringDecomp (0 : MvPolynomial σ K) d 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- Every degree-`d` homogeneous polynomial in characteristic zero (`[Nonempty σ]`) admits a
Waring decomposition. -/
theorem exists_hasWaringDecomp [CharZero K] [Nonempty σ] {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) : ∃ r : ℕ, HasWaringDecomp F d r := by
  classical
  have hdense : ∀ q : MvPolynomial σ K,
      (∀ x ∈ ({v : σ → K | v ≠ 0} : Set (σ → K)), eval x q = 0) → q = 0 := fun q hq ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_zero]
    by_cases hx : x = 0
    · subst hx
      let p1 : Polynomial K := aeval (fun _ : σ ↦ Polynomial.X) q
      have hev_t : ∀ t : K, p1.eval t = eval (fun _ : σ ↦ t) q := fun t ↦
        RingHom.congr_fun (by ext <;> simp : (Polynomial.evalRingHom t).comp
          (aeval (R := K) (S₁ := Polynomial K) (fun _ : σ ↦ Polynomial.X)).toRingHom =
          (eval (fun _ : σ ↦ t) : MvPolynomial σ K →+* K)) q
      have hp1_zero : p1 = 0 := by
        by_contra hp1_ne
        refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K)))
          ((p1.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_)
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
        simp [Polynomial.mem_roots hp1_ne, hev_t t, hq (fun _ ↦ t) fun h0 ↦ ht (congrFun h0 i₀)]
      have h0 : eval (0 : σ → K) q = p1.eval 0 := (hev_t 0).symm
      rw [h0, hp1_zero, Polynomial.eval_zero]
    · exact hq x hx
  have hFmem : F ∈ Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ d) ''
      {v : σ → K | v ≠ 0}) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule
      (σ := σ) (K := K) {v : σ → K | v ≠ 0} hdense d, mem_homogeneousSubmodule]; exact hF
  obtain ⟨S, hSsub, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp hFmem
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun i ↦ c (e i), fun i ↦ (e i).val, fun i ↦ hSsub (e i).property, ?_⟩
  rw [← hc, ← e.sum_comp (fun x : S ↦ c x • (∑ j : σ, x.val j • X j : MvPolynomial σ K) ^ d)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [linearForm_def, smul_eq_C_mul]

/-- Every `r` witnessing `HasWaringDecomp F d r` bounds `waringRank F d` from above. -/
theorem waringRank_le_of_hasWaringDecomp {F : MvPolynomial σ K} {d r : ℕ}
    (h : HasWaringDecomp F d r) : waringRank F d ≤ r :=
  Nat.sInf_le h.hasWaringRankAtMost

/-- In characteristic zero (`[Nonempty σ]`), every degree-`d` form `F` admits a Waring
decomposition of length `waringRank F d`. -/
theorem hasWaringDecomp_waringRank [CharZero K] [Nonempty σ] {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) : HasWaringDecomp F d (waringRank F d) := by
  rw [waringRank_eq_sInf_hasWaringDecomp]
  exact Nat.sInf_mem (s := { r : ℕ | HasWaringDecomp F d r }) (exists_hasWaringDecomp hF)

/-- Lower-bound characterization of `waringRank F d`. -/
theorem le_waringRank_iff [CharZero K] [Nonempty σ] {F : MvPolynomial σ K} {d m : ℕ}
    (hF : F.IsHomogeneous d) :
    m ≤ waringRank F d ↔ ∀ r : ℕ, HasWaringDecomp F d r → m ≤ r :=
  ⟨fun hm _ hr ↦ hm.trans (waringRank_le_of_hasWaringDecomp hr),
    fun hall ↦ hall (waringRank F d) (hasWaringDecomp_waringRank hF)⟩

end WaringRank

section ApolarWaringRank

variable {σ K : Type*} [Field K] [Finite σ] [CharZero K] [Nonempty σ]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Apolar characterization of Waring rank**: `waringRank F d` equals the minimum cardinality of
a finite apolar set `X ⊆ ℙ(σ → K)` with `(projPointsIdeal X).toIdeal ≤ apolarAnnihilator F`. -/
theorem waringRank_eq_sInf_apolar {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    waringRank F d = sInf { r : ℕ | ∃ X : Finset (Projectivization K (σ → K)),
      X.card = r ∧
        (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ≤
          apolarAnnihilator F } := by
  classical
  let := Fintype.ofFinite σ
  rw [waringRank_eq_sInf_hasWaringDecomp]
  let S₁ : Set ℕ := { r : ℕ | HasWaringDecomp F d r }
  let S₂ : Set ℕ := { r : ℕ | ∃ X : Finset (Projectivization K (σ → K)),
    X.card = r ∧
      (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ≤ apolarAnnihilator F }
  have hS₂_sub : S₂ ⊆ S₁ := by
    rintro r ⟨X, rfl, hX⟩
    obtain ⟨c, hc⟩ := (apolarity_lemma hF X).mp hX
    let e : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
    refine ⟨fun i ↦ c (e i), fun i ↦ (e i).val.rep, fun i ↦ (e i).val.rep_ne_zero, ?_⟩
    rw [hc, ← e.sum_comp (fun P : X ↦ C (c P) * linearForm P.val.rep ^ d)]
  have hS₁_le : ∀ r ∈ S₁, ∃ r' ∈ S₂, r' ≤ r := by
    rintro r ⟨α, v, hv, hFv⟩
    let X : Finset (Projectivization K (σ → K)) :=
      Finset.univ.image fun i ↦ Projectivization.mk K (v i) (hv i)
    exact ⟨X.card, ⟨X, rfl, (apolarity_lemma_fin hF v hv).mpr ⟨α, hFv⟩⟩,
      Finset.card_image_le.trans_eq (by simp)⟩
  obtain ⟨r₀, hr₀⟩ := exists_hasWaringDecomp hF
  obtain ⟨r₁, hr₁, _⟩ := hS₁_le r₀ hr₀
  refine le_antisymm (Nat.sInf_le (hS₂_sub (Nat.sInf_mem ⟨r₁, hr₁⟩))) ?_
  obtain ⟨r', hr', hle⟩ := hS₁_le (sInf S₁) (Nat.sInf_mem ⟨r₀, hr₀⟩)
  exact (Nat.sInf_le hr').trans hle

/-- Any finite apolar set `X` gives an upper bound `waringRank F d ≤ X.card`. -/
theorem waringRank_le_of_apolar {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) {X : Finset (Projectivization K (σ → K))}
    (hX : (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ≤
      apolarAnnihilator F) : waringRank F d ≤ X.card := by
  rw [waringRank_eq_sInf_apolar hF]; exact Nat.sInf_le ⟨X, rfl, hX⟩

/-- If every finite apolar set `X` for `F` has cardinality `≥ m`, then `m ≤ waringRank F d`. -/
theorem le_waringRank_of_forall_apolar {F : MvPolynomial σ K} {d m : ℕ}
    (hF : F.IsHomogeneous d)
    (h : ∀ X : Finset (Projectivization K (σ → K)),
      (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ≤ apolarAnnihilator F →
        m ≤ X.card) : m ≤ waringRank F d := by
  classical
  let := Fintype.ofFinite σ
  rw [waringRank_eq_sInf_apolar hF]
  obtain ⟨r, α, v, hv, hFv⟩ := exists_hasWaringDecomp hF
  let X := Finset.univ.image fun i ↦ Projectivization.mk K (v i) (hv i)
  obtain ⟨Y, hcard, hY⟩ := Nat.sInf_mem (s := { r : ℕ | ∃ X : Finset (Projectivization K (σ → K)),
      X.card = r ∧
        (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ≤ apolarAnnihilator F })
    ⟨X.card, X, rfl, (apolarity_lemma_fin hF v hv).mpr ⟨α, hFv⟩⟩
  exact hcard ▸ h Y hY

end ApolarWaringRank

section Witnesses

/-- Concrete `[Nontrivial]` witness over `ℚ`: `waringRank (X 0 ^ 2) 2 = 1` on `Fin 2`. -/
theorem waringRank_X_zero_sq_rat : waringRank ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2) 2 = 1 := by
  refine le_antisymm
    (waringRank_le_of_hasWaringDecomp ⟨fun _ ↦ 1, fun _ ↦ ![1, 0],
      fun _ h ↦ one_ne_zero (congrFun h 0), by simp [linearForm_def, Fin.sum_univ_two]⟩)
    ((le_waringRank_iff (isHomogeneous_X_pow 0 2)).mpr fun r ⟨_, _, _, heq⟩ ↦ ?_)
  by_contra hlt; obtain rfl : r = 0 := by omega
  have h0 := congrArg (eval ![1, 0]) heq; simp at h0

/-- Concrete `[Nontrivial]` witness over `ℚ`: `waringRank (X 0 * X 1) 2 = 2` on `Fin 2`. -/
theorem waringRank_X_zero_mul_X_one_rat :
    waringRank ((X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) 2 = 2 := by
  refine le_antisymm ?_
    ((le_waringRank_iff ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1))).mpr
      fun r ⟨α, v, _, heq⟩ ↦ ?_)
  · refine waringRank_le_of_hasWaringDecomp ⟨![1 / 4, -(1 / 4)], ![![1, 1], ![1, -1]],
      fun i ↦ by fin_cases i <;> intro h <;> exact one_ne_zero (congrFun h 0), ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, linearForm_def,
      map_neg, map_one]
    have h4 : (4 : MvPolynomial (Fin 2) ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    rw [show C (1 / 4 : ℚ) * (1 * X 0 + 1 * X 1) ^ 2 +
        -(C (1 / 4 : ℚ)) * (1 * X 0 + -(1 : MvPolynomial (Fin 2) ℚ) * X 1) ^ 2 =
        ((4 : MvPolynomial (Fin 2) ℚ) * C (1 / 4 : ℚ)) * (X 0 * X 1) by ring, h4, one_mul]
  · by_contra hlt; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · have h0 := congrArg (eval ![1, 1]) heq; simp at h0
    · simp only [Fin.sum_univ_one, linearForm_def, Fin.sum_univ_two] at heq
      have h10 := congrArg (eval ![1, 0]) heq
      have h01 := congrArg (eval ![0, 1]) heq
      have h11 := congrArg (eval ![1, 1]) heq
      simp only [map_mul, map_pow, map_add, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h10 h01 h11
      have ha : α 0 ≠ 0 := fun ha0 ↦ one_ne_zero (by rwa [ha0, zero_mul] at h11)
      have hv0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h10.symm).resolve_left ha)
      have hv1 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h01.symm).resolve_left ha)
      rw [hv0, hv1, add_zero, zero_pow (by norm_num), mul_zero] at h11
      exact one_ne_zero h11

end Witnesses

end MvPolynomial
