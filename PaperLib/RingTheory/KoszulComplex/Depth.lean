module

public import PaperLib.RingTheory.StanleyDepth.Basic
public import PaperLib.RingTheory.GradedResolution.KoszulResolution
public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Basic

import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Homotopy
import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.LongExact
import PaperLib.RingTheory.KoszulComplex.SelfDuality
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Koszul Homology and Depth Sensitivity for Weakly Regular Sequences

For an arbitrary commutative ring `R`, a natural number `r`, and a weakly `R`-regular sequence
`x : Fin r → R` generating the ideal `I = Ideal.span (Set.range x)`, the exterior Koszul complex
`TauCeti.koszulComplex (Fintype.linearCombination R x)` equipped with
`TauCeti.koszulAugmentation x` forms a categorical projective resolution
(`Ideal.koszulSpanProjectiveResolution`) of `ModuleCat.of R (R ⧸ I)` by finite free `R`-modules
`⋀[R]^q (Fin r → R)`.

Combining this projective resolution with Poincaré self-duality
(`TauCeti.koszulPoincareHomologyEquiv`) identifies the vanishing of
`Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R N) q` with the vanishing of the complementary
Koszul homology `(PaperLib.koszulModuleComplex (Fintype.linearCombination R x) N).homology p`
whenever `p + q = r`, while `Ext` vanishes unconditionally for `r < q`. Translating the
Ext-theoretic grade `I.depth (ModuleCat.of R N)` across this duality establishes the unconditional
Bruns–Herzog depth-sensitivity theorem (W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge
University Press, 1998, Theorem 1.6.17) over arbitrary commutative rings `R` and arbitrary
`R`-modules `N`, together with its specialization to the coordinate variables `MvPolynomial.X` and
graded depth `MvPolynomial.mvPolyGradedDepth` over `MvPolynomial (Fin n) K`.

## Main declarations

* `Ideal.koszulSpanProjectiveResolution`, `Ideal.koszulSpanProjectiveResolution_complex`, and
  `Ideal.koszulSpanProjectiveResolution_π_f_zero`: projective resolution of
  `ModuleCat.of R (R ⧸ Ideal.span (Set.range x))` by the Koszul complex of a weakly `R`-regular
  sequence `x : Fin r → R`.
* `Ideal.subsingleton_ext_span_of_lt`,
  `Ideal.subsingleton_ext_span_iff_subsingleton_koszulHomology`, and
  `Ideal.nontrivial_ext_span_iff_nontrivial_koszulHomology`: vanishing of `Ext^q(R ⧸ I, N)` above
  `r` and complementary Poincaré equivalence between `Ext^q(R ⧸ I, N) = 0` and `H_p(x; N) = 0` for
  `p + q = r`.
* `Ideal.le_depth_span_iff_subsingleton_koszulHomology`,
  `Ideal.depth_span_eq_top_iff_subsingleton_koszulHomology`,
  `Ideal.lt_depth_span_iff_subsingleton_koszulHomology`,
  `Ideal.depth_span_le_of_nontrivial_koszulHomology`,
  `Ideal.depth_span_eq_iff_koszulHomology`, `Ideal.depth_span_eq_of_koszulHomology`, and
  `Ideal.depth_span_le_of_smul_top_lt_top`: Koszul-homology characterizations and bounds for
  `(Ideal.span (Set.range x)).depth (ModuleCat.of R N)`.
* `MvPolynomial.span_range_X_eq_coordVarIdeal_univ`,
  `MvPolynomial.le_mvPolyGradedDepth_iff_subsingleton_koszulHomology`,
  `MvPolynomial.mvPolyGradedDepth_eq_top_iff_subsingleton_koszulHomology`,
  `MvPolynomial.lt_mvPolyGradedDepth_iff_subsingleton_koszulHomology`,
  `MvPolynomial.mvPolyGradedDepth_le_of_nontrivial_koszulHomology`,
  `MvPolynomial.mvPolyGradedDepth_eq_iff_koszulHomology`,
  `MvPolynomial.mvPolyGradedDepth_eq_of_koszulHomology`, and
  `MvPolynomial.mvPolyGradedDepth_le_card_of_smul_top_lt_top`: specialization to the coordinate
  sequence `MvPolynomial.X : Fin n → MvPolynomial (Fin n) K` and `mvPolyGradedDepth`.
* `MvPolynomial.mvPolyGradedDepth_self`,
  `MvPolynomial.mvPolyGradedDepth_quotient_coordVarIdeal_univ`,
  `MvPolynomial.mvPolyGradedDepth_rat_fin_two_self`, and
  `MvPolynomial.mvPolyGradedDepth_rat_fin_two_quotient_coordVarIdeal_univ`: graded depth evaluations
  via the Koszul homology criterion over nontrivial coefficient rings and over `ℚ[X₀, X₁]`.

## References

* Dorin Popescu, *Upper bounds of depth of monomial ideals*, arXiv:1206.3977 (2012) (source
  licensed under CC-PDDC).
-/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian Limits TauCeti PaperLib
open scoped Pointwise

namespace Ideal

/-! ### 1. Koszul Projective Resolution and Complementary `Ext`–Homology Vanishing -/

section ProjectiveResolutionAndExt

variable {R : Type u} [CommRing R] {r : ℕ}

/-- **Koszul projective resolution of `R ⧸ (x₀, …, x_{r-1})`**: for any weakly `R`-regular sequence
`x : Fin r → R` over a commutative ring `R`, the exterior Koszul complex
`koszulComplex (Fintype.linearCombination R x)` together with `koszulAugmentation x` forms a
`CategoryTheory.ProjectiveResolution` of `ModuleCat.of R (R ⧸ Ideal.span (Set.range x))`. -/
@[expose]
def koszulSpanProjectiveResolution (x : Fin r → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) :=
  let K := koszulComplex (Fintype.linearCombination R x)
  let π : K ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) :=
    (K.toSingle₀Equiv (ModuleCat.of R (R ⧸ Ideal.span (Set.range x)))).symm
      ⟨ModuleCat.ofHom (koszulAugmentation x), by
        rw [koszulComplex_d]
        exact ModuleCat.hom_ext
          (exact_koszulDifferential_koszulAugmentation x).linearMap_comp_eq_zero⟩
  { complex := K
    projective p :=
      have : Module.Projective R (⋀[R]^p (Fin r → R)) := exteriorPower.instProjective p
      ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (⋀[R]^p (Fin r → R)))
    π := π
    quasiIso := by
      constructor
      intro i
      cases i with
      | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
        have hπ : π.f 0 = ModuleCat.ofHom (koszulAugmentation x) :=
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
        refine ⟨?_, ?_⟩
        · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
          change Function.Exact (K.d 1 0).hom (π.f 0).hom
          rw [koszulComplex_d, hπ]
          exact exact_koszulDifferential_koszulAugmentation x
        · change Epi (π.f 0)
          rw [hπ]
          exact (ModuleCat.epi_iff_surjective _).mpr (koszulAugmentation_surjective x)
      | succ k =>
        rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
        exact koszulComplex.exactAt_of_isWeaklyRegular x hx k }

/-- The underlying chain complex of `koszulSpanProjectiveResolution x hx` is
`koszulComplex (Fintype.linearCombination R x)`. -/
@[simp]
theorem koszulSpanProjectiveResolution_complex (x : Fin r → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (koszulSpanProjectiveResolution x hx).complex =
      koszulComplex (Fintype.linearCombination R x) :=
  (rfl)

/-- In degree `0`, the augmentation of `koszulSpanProjectiveResolution x hx` is
`ModuleCat.ofHom (koszulAugmentation x)`. -/
@[simp]
theorem koszulSpanProjectiveResolution_π_f_zero (x : Fin r → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    (koszulSpanProjectiveResolution x hx).π.f 0 = ModuleCat.ofHom (koszulAugmentation x) := by
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- For a weakly `R`-regular sequence `x : Fin r → R` and any `R`-module `N`,
`Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) (ModuleCat.of R N) q` vanishes whenever
`r < q`. -/
theorem subsingleton_ext_span_of_lt {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    (N : Type u) [AddCommGroup N] [Module R N] {q : ℕ} (hq : r < q) :
    Subsingleton
      (Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) (ModuleCat.of R N) q) := by
  have : Subsingleton (⋀[R]^q (Fin r → R)) :=
    subsingleton_exteriorPower_of_lt (Pi.basisFun R (Fin r)) hq
  have hzero : IsZero ((koszulSpanProjectiveResolution x hx).complex.X q) :=
    ModuleCat.isZero_of_subsingleton (ModuleCat.of R (⋀[R]^q (Fin r → R)))
  have : Subsingleton ((koszulSpanProjectiveResolution x hx).complex.X q ⟶ ModuleCat.of R N) :=
    ⟨fun f g ↦ hzero.eq_of_src f g⟩
  exact (koszulSpanProjectiveResolution x hx).subsingleton_ext_of_subsingleton_hom q

/-- **Complementary Poincaré vanishing equivalence for `Ext` and Koszul homology**: for a weakly
`R`-regular sequence `x : Fin r → R`, any `R`-module `N`, and complementary degrees
`hpq : p + q = r`, `Ext^q_R(R ⧸ (x), N)` is a subsingleton if and only if `H_p(x; N)` is a
subsingleton. -/
theorem subsingleton_ext_span_iff_subsingleton_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) :
    Subsingleton
        (Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) (ModuleCat.of R N) q) ↔
      Subsingleton
        ((koszulModuleComplex (Fintype.linearCombination R x) N).homology p) := by
  rw [(koszulSpanProjectiveResolution x hx).subsingleton_ext_iff_exactAt R q,
    koszulSpanProjectiveResolution_complex, HomologicalComplex.exactAt_iff_isZero_homology,
    ModuleCat.isZero_iff_subsingleton]
  exact (koszulPoincareHomologyEquiv (Pi.basisFun R (Fin r)) (Fintype.linearCombination R x) N
    hpq).symm.toEquiv.subsingleton_congr

/-- **Complementary Poincaré nonvanishing equivalence for `Ext` and Koszul homology**: for a weakly
`R`-regular sequence `x : Fin r → R`, any `R`-module `N`, and complementary degrees
`hpq : p + q = r`, `Ext^q_R(R ⧸ (x), N)` is nontrivial if and only if `H_p(x; N)` is nontrivial. -/
theorem nontrivial_ext_span_iff_nontrivial_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) :
    Nontrivial
        (Ext (ModuleCat.of R (R ⧸ Ideal.span (Set.range x))) (ModuleCat.of R N) q) ↔
      Nontrivial
        ((koszulModuleComplex (Fintype.linearCombination R x) N).homology p) := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_ext_span_iff_subsingleton_koszulHomology hx hpq]

end ProjectiveResolutionAndExt

/-! ### 2. Depth Sensitivity of Koszul Homology (Bruns–Herzog) -/

section DepthSensitivity

variable {R : Type u} [CommRing R] {r : ℕ}

private theorem ideal_depth_eq_moduleCat_depth (I : Ideal R) (N : Type u) [AddCommGroup N]
    [Module R N] :
    I.depth (ModuleCat.of R N) =
      (ModuleCat.of R (R ⧸ I)).depth (ModuleCat.of R N) :=
  ModuleCat.depth_eq_of_iso_left (ModuleCat.of R N) (Shrink.linearEquiv R (R ⧸ I)).toModuleIso

private theorem natCast_le_moduleCat_depth_iff (X Y : ModuleCat.{u} R) (t : ℕ) :
    (t : ℕ∞) ≤ X.depth Y ↔ ∀ q : ℕ, q < t → Subsingleton (Ext X Y q) := by
  refine ⟨fun ht q hq ↦
    ModuleCat.subsingleton_ext_of_lt_depth ((Nat.cast_lt.mpr hq).trans_le ht),
    fun h ↦ le_sSup ?_⟩
  intro q hq
  exact h q (Nat.cast_lt.mp hq)

/-- **Depth sensitivity of Koszul homology (lower-bound criterion)**: for a weakly `R`-regular
sequence `x : Fin r → R`, any `R`-module `N`, and any `t ≤ r`, the grade
`(Ideal.span (Set.range x)).depth (ModuleCat.of R N)` is at least `t` if and only if `H_p(x; N)`
vanishes for every degree `p > r - t`. -/
theorem le_depth_span_iff_subsingleton_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] {t : ℕ} (ht : t ≤ r) :
    (t : ℕ∞) ≤ (Ideal.span (Set.range x)).depth (ModuleCat.of R N) ↔
      ∀ p : ℕ, r - t < p →
        Subsingleton ((koszulModuleComplex (Fintype.linearCombination R x) N).homology p) := by
  rw [ideal_depth_eq_moduleCat_depth, natCast_le_moduleCat_depth_iff]
  refine ⟨fun hExt p hp ↦ ?_, fun hHom q hq ↦ ?_⟩
  · by_cases hpr : r < p
    · exact koszulModuleComplex.subsingleton_homology_fin_of_lt x N hpr
    · exact (subsingleton_ext_span_iff_subsingleton_koszulHomology hx
        (p := p) (q := r - p) (by omega)).mp (hExt (r - p) (by omega))
  · exact (subsingleton_ext_span_iff_subsingleton_koszulHomology hx
      (p := r - q) (q := q) (by omega)).mpr (hHom (r - q) (by omega))

/-- For a weakly `R`-regular sequence `x : Fin r → R` and any `R`-module `N`, the grade
`(Ideal.span (Set.range x)).depth (ModuleCat.of R N)` equals `⊤` if and only if `H_p(x; N)`
vanishes in every degree `p : ℕ`. -/
theorem depth_span_eq_top_iff_subsingleton_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] :
    (Ideal.span (Set.range x)).depth (ModuleCat.of R N) = ⊤ ↔
      ∀ p : ℕ,
        Subsingleton ((koszulModuleComplex (Fintype.linearCombination R x) N).homology p) := by
  rw [ideal_depth_eq_moduleCat_depth, ModuleCat.depth_eq_top_iff]
  refine ⟨fun hExt p ↦ ?_, fun hHom q ↦ ?_⟩
  · by_cases hpr : r < p
    · exact koszulModuleComplex.subsingleton_homology_fin_of_lt x N hpr
    · exact (subsingleton_ext_span_iff_subsingleton_koszulHomology hx
        (p := p) (q := r - p) (by omega)).mp (hExt (r - p))
  · by_cases hqr : r < q
    · exact subsingleton_ext_span_of_lt hx N hqr
    · exact (subsingleton_ext_span_iff_subsingleton_koszulHomology hx
        (p := r - q) (q := q) (by omega)).mpr (hHom (r - q))

/-- **Depth sensitivity of Koszul homology (strict lower-bound criterion)**: for a weakly
`R`-regular sequence `x : Fin r → R`, any `R`-module `N`, and any `j ≤ r`,
`(j : ℕ∞) < (Ideal.span (Set.range x)).depth (ModuleCat.of R N)` holds if and only if `H_p(x; N)`
vanishes for every degree `p ≥ r - j`. -/
theorem lt_depth_span_iff_subsingleton_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] {j : ℕ} (hj : j ≤ r) :
    (j : ℕ∞) < (Ideal.span (Set.range x)).depth (ModuleCat.of R N) ↔
      ∀ p : ℕ, r - j ≤ p →
        Subsingleton ((koszulModuleComplex (Fintype.linearCombination R x) N).homology p) := by
  have hlt_iff :
      (j : ℕ∞) < (Ideal.span (Set.range x)).depth (ModuleCat.of R N) ↔
        ((j + 1 : ℕ) : ℕ∞) ≤ (Ideal.span (Set.range x)).depth (ModuleCat.of R N) := by
    cases (Ideal.span (Set.range x)).depth (ModuleCat.of R N) with
    | top => simp
    | coe m => exact Nat.cast_lt.trans (Nat.lt_iff_add_one_le.trans Nat.cast_le.symm)
  rw [hlt_iff, ideal_depth_eq_moduleCat_depth, natCast_le_moduleCat_depth_iff]
  refine ⟨fun hExt p hp ↦ ?_, fun hHom q hq ↦ ?_⟩
  · by_cases hpr : r < p
    · exact koszulModuleComplex.subsingleton_homology_fin_of_lt x N hpr
    · exact (subsingleton_ext_span_iff_subsingleton_koszulHomology hx
        (p := p) (q := r - p) (by omega)).mp (hExt (r - p) (by omega))
  · exact (subsingleton_ext_span_iff_subsingleton_koszulHomology hx
      (p := r - q) (q := q) (by omega)).mpr (hHom (r - q) (by omega))

/-- **Nonvanishing Koszul homology upper bound on grade**: for a weakly `R`-regular sequence
`x : Fin r → R`, any `R`-module `N`, and `j ≤ r`, if `H_{r - j}(x; N)` is nontrivial, then
`(Ideal.span (Set.range x)).depth (ModuleCat.of R N) ≤ (j : ℕ∞)`. -/
theorem depth_span_le_of_nontrivial_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] {j : ℕ} (hj : j ≤ r)
    (h : Nontrivial ((koszulModuleComplex (Fintype.linearCombination R x) N).homology (r - j))) :
    (Ideal.span (Set.range x)).depth (ModuleCat.of R N) ≤ (j : ℕ∞) := by
  by_contra! hlt
  exact (not_subsingleton_iff_nontrivial.mpr h)
    ((lt_depth_span_iff_subsingleton_koszulHomology hx hj).mp hlt (r - j) le_rfl)

/-- **Exact grade characterization via Koszul homology**: for a weakly `R`-regular sequence
`x : Fin r → R`, any `R`-module `N`, and `t ≤ r`, the grade
`(Ideal.span (Set.range x)).depth (ModuleCat.of R N)` equals `t` if and only if `H_{r - t}(x; N)`
is nontrivial and `H_p(x; N)` vanishes for every `p > r - t`. -/
theorem depth_span_eq_iff_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] {t : ℕ} (ht : t ≤ r) :
    (Ideal.span (Set.range x)).depth (ModuleCat.of R N) = (t : ℕ∞) ↔
      Nontrivial ((koszulModuleComplex (Fintype.linearCombination R x) N).homology (r - t)) ∧
        ∀ p : ℕ, r - t < p →
          Subsingleton ((koszulModuleComplex (Fintype.linearCombination R x) N).homology p) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hnt, hsub⟩ ↦
    le_antisymm (depth_span_le_of_nontrivial_koszulHomology hx ht hnt)
      ((le_depth_span_iff_subsingleton_koszulHomology hx ht).mpr hsub)⟩
  have hle : (t : ℕ∞) ≤ (Ideal.span (Set.range x)).depth (ModuleCat.of R N) := heq.symm.le
  rw [ideal_depth_eq_moduleCat_depth, ModuleCat.depth_eq_iff] at heq
  exact ⟨(nontrivial_ext_span_iff_nontrivial_koszulHomology hx
      (p := r - t) (q := t) (by omega)).mp heq.1,
    (le_depth_span_iff_subsingleton_koszulHomology hx ht).mp hle⟩

/-- **Exact grade determination from Koszul homology**: for a weakly `R`-regular sequence
`x : Fin r → R`, any `R`-module `N`, and `t ≤ r`, if `H_{r - t}(x; N)` is nontrivial and
`H_p(x; N)` vanishes for all `p > r - t`, then
`(Ideal.span (Set.range x)).depth (ModuleCat.of R N) = (t : ℕ∞)`. -/
theorem depth_span_eq_of_koszulHomology {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N] {t : ℕ} (ht : t ≤ r)
    (hnt : Nontrivial ((koszulModuleComplex (Fintype.linearCombination R x) N).homology (r - t)))
    (hsub : ∀ p : ℕ, r - t < p →
      Subsingleton ((koszulModuleComplex (Fintype.linearCombination R x) N).homology p)) :
    (Ideal.span (Set.range x)).depth (ModuleCat.of R N) = (t : ℕ∞) :=
  (depth_span_eq_iff_koszulHomology hx ht).mpr ⟨hnt, hsub⟩

/-- For a weakly `R`-regular sequence `x : Fin r → R` and any `R`-module `N` satisfying
`Ideal.span (Set.range x) • (⊤ : Submodule R N) < ⊤`, the grade
`(Ideal.span (Set.range x)).depth (ModuleCat.of R N)` is at most `r`. -/
theorem depth_span_le_of_smul_top_lt_top {x : Fin r → R}
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x))
    {N : Type u} [AddCommGroup N] [Module R N]
    (hsmul : Ideal.span (Set.range x) • (⊤ : Submodule R N) < ⊤) :
    (Ideal.span (Set.range x)).depth (ModuleCat.of R N) ≤ (r : ℕ∞) := by
  have hquot : Nontrivial (N ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule R N))) :=
    Submodule.Quotient.nontrivial_iff.mpr hsmul.ne
  have hH0 : Nontrivial ((koszulModuleComplex (Fintype.linearCombination R x) N).homology 0) :=
    (koszulModuleComplex.homologyZeroEquivSpan N x).toEquiv.nontrivial_congr.mpr hquot
  exact depth_span_le_of_nontrivial_koszulHomology hx le_rfl
    (by simpa only [Nat.sub_self] using hH0)

end DepthSensitivity

end Ideal

namespace MvPolynomial

/-! ### 3. Coordinate Variables and Graded Depth over `MvPolynomial (Fin n) K` -/

section CoordinateDepth

open TauCeti Ideal

/-- Over any commutative semiring `K`, the ideal spanned by the coordinate variables
`MvPolynomial.X : Fin n → MvPolynomial (Fin n) K` coincides with
`MvPolynomial.coordVarIdeal K (Set.univ : Set (Fin n))`. -/
theorem span_range_X_eq_coordVarIdeal_univ {K : Type u} [CommSemiring K] {n : ℕ} :
    Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) =
      MvPolynomial.coordVarIdeal K (Set.univ : Set (Fin n)) := by
  rw [coordVarIdeal_def, Set.image_univ]

variable {K : Type u} [CommRing K] {n : ℕ}
  {N : Type u} [AddCommGroup N] [Module (MvPolynomial (Fin n) K) N]

/-- **Koszul-homology lower-bound criterion for polynomial graded depth**: for `t ≤ n`,
`(t : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) N` holds if and only if the coordinate Koszul homology
`H_p(X; N)` vanishes for every `p > n - t`. -/
theorem le_mvPolyGradedDepth_iff_subsingleton_koszulHomology {t : ℕ} (ht : t ≤ n) :
    (t : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) N ↔
      ∀ p : ℕ, n - t < p →
        Subsingleton
          ((koszulModuleComplex
            (Fintype.linearCombination (MvPolynomial (Fin n) K)
              (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology p) := by
  rw [mvPolyGradedDepth_def, ← span_range_X_eq_coordVarIdeal_univ]
  exact le_depth_span_iff_subsingleton_koszulHomology (isWeaklyRegular_mvPolynomial_X K n) ht

/-- For any `MvPolynomial (Fin n) K`-module `N`, `mvPolyGradedDepth K (Fin n) N = ⊤` holds if and
only if the coordinate Koszul homology `H_p(X; N)` vanishes in every degree `p : ℕ`. -/
theorem mvPolyGradedDepth_eq_top_iff_subsingleton_koszulHomology :
    mvPolyGradedDepth K (Fin n) N = ⊤ ↔
      ∀ p : ℕ,
        Subsingleton
          ((koszulModuleComplex
            (Fintype.linearCombination (MvPolynomial (Fin n) K)
              (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology p) := by
  rw [mvPolyGradedDepth_def, ← span_range_X_eq_coordVarIdeal_univ]
  exact depth_span_eq_top_iff_subsingleton_koszulHomology (isWeaklyRegular_mvPolynomial_X K n)

/-- **Koszul-homology strict lower-bound criterion for polynomial graded depth**: for `j ≤ n`,
`(j : ℕ∞) < mvPolyGradedDepth K (Fin n) N` holds if and only if `H_p(X; N)` vanishes for every
`p ≥ n - j`. -/
theorem lt_mvPolyGradedDepth_iff_subsingleton_koszulHomology {j : ℕ} (hj : j ≤ n) :
    (j : ℕ∞) < mvPolyGradedDepth K (Fin n) N ↔
      ∀ p : ℕ, n - j ≤ p →
        Subsingleton
          ((koszulModuleComplex
            (Fintype.linearCombination (MvPolynomial (Fin n) K)
              (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology p) := by
  rw [mvPolyGradedDepth_def, ← span_range_X_eq_coordVarIdeal_univ]
  exact lt_depth_span_iff_subsingleton_koszulHomology (isWeaklyRegular_mvPolynomial_X K n) hj

/-- **Nonvanishing coordinate Koszul homology upper bound on graded depth**: for `j ≤ n`, if
`H_{n - j}(X; N)` is nontrivial, then `mvPolyGradedDepth K (Fin n) N ≤ (j : ℕ∞)`. -/
theorem mvPolyGradedDepth_le_of_nontrivial_koszulHomology {j : ℕ} (hj : j ≤ n)
    (h : Nontrivial
      ((koszulModuleComplex
        (Fintype.linearCombination (MvPolynomial (Fin n) K)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology (n - j))) :
    mvPolyGradedDepth K (Fin n) N ≤ (j : ℕ∞) := by
  rw [mvPolyGradedDepth_def, ← span_range_X_eq_coordVarIdeal_univ]
  exact depth_span_le_of_nontrivial_koszulHomology (isWeaklyRegular_mvPolynomial_X K n) hj h

/-- **Exact polynomial graded depth characterization via coordinate Koszul homology**: for `t ≤ n`,
`mvPolyGradedDepth K (Fin n) N = (t : ℕ∞)` holds if and only if `H_{n - t}(X; N)` is nontrivial
and `H_p(X; N)` vanishes for all `p > n - t`. -/
theorem mvPolyGradedDepth_eq_iff_koszulHomology {t : ℕ} (ht : t ≤ n) :
    mvPolyGradedDepth K (Fin n) N = (t : ℕ∞) ↔
      Nontrivial
        ((koszulModuleComplex
          (Fintype.linearCombination (MvPolynomial (Fin n) K)
            (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology (n - t)) ∧
        ∀ p : ℕ, n - t < p →
          Subsingleton
            ((koszulModuleComplex
              (Fintype.linearCombination (MvPolynomial (Fin n) K)
                (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology p) := by
  rw [mvPolyGradedDepth_def, ← span_range_X_eq_coordVarIdeal_univ]
  exact depth_span_eq_iff_koszulHomology (isWeaklyRegular_mvPolynomial_X K n) ht

/-- **Exact polynomial graded depth determination from coordinate Koszul homology**: for `t ≤ n`,
if `H_{n - t}(X; N)` is nontrivial and `H_p(X; N)` vanishes for all `p > n - t`, then
`mvPolyGradedDepth K (Fin n) N = (t : ℕ∞)`. -/
theorem mvPolyGradedDepth_eq_of_koszulHomology {t : ℕ} (ht : t ≤ n)
    (hnt : Nontrivial
      ((koszulModuleComplex
        (Fintype.linearCombination (MvPolynomial (Fin n) K)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology (n - t)))
    (hsub : ∀ p : ℕ, n - t < p →
      Subsingleton
        ((koszulModuleComplex
          (Fintype.linearCombination (MvPolynomial (Fin n) K)
            (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) N).homology p)) :
    mvPolyGradedDepth K (Fin n) N = (t : ℕ∞) :=
  (mvPolyGradedDepth_eq_iff_koszulHomology ht).mpr ⟨hnt, hsub⟩

/-- If `coordVarIdeal K (Set.univ : Set (Fin n)) • ⊤ < ⊤` on `N`, then
`mvPolyGradedDepth K (Fin n) N ≤ (n : ℕ∞)`. -/
theorem mvPolyGradedDepth_le_card_of_smul_top_lt_top
    (hsmul : coordVarIdeal K (Set.univ : Set (Fin n)) •
      (⊤ : Submodule (MvPolynomial (Fin n) K) N) < ⊤) :
    mvPolyGradedDepth K (Fin n) N ≤ (n : ℕ∞) := by
  rw [mvPolyGradedDepth_def, ← span_range_X_eq_coordVarIdeal_univ]
  rw [← span_range_X_eq_coordVarIdeal_univ] at hsmul
  exact depth_span_le_of_smul_top_lt_top (isWeaklyRegular_mvPolynomial_X K n) hsmul

end CoordinateDepth

/-! ### 4. Graded Depth Evaluations via the Koszul Homology Criterion -/

section Witnesses

open TauCeti

/-- Over any nontrivial commutative ring `K` and any `n : ℕ`, the polynomial ring
`MvPolynomial (Fin n) K` has graded depth `n` with respect to `coordVarIdeal K Set.univ`, proved
via the coordinate Koszul homology criterion. -/
theorem mvPolyGradedDepth_self (K : Type u) [CommRing K] [Nontrivial K] (n : ℕ) :
    mvPolyGradedDepth K (Fin n) (MvPolynomial (Fin n) K) = (n : ℕ∞) := by
  let S := MvPolynomial (Fin n) K
  let x : Fin n → S := MvPolynomial.X
  refine mvPolyGradedDepth_eq_of_koszulHomology (N := S) le_rfl ?_ fun p hp ↦ ?_
  · rw [Nat.sub_self]
    have hquot : Nontrivial (S ⧸ Ideal.span (Set.range x)) :=
      (mvPolynomialQuotientVarsAlgEquiv K n).toEquiv.nontrivial_congr.mpr inferInstance
    have hsmul : Ideal.span (Set.range x) • (⊤ : Submodule S S) = Ideal.span (Set.range x) := by
      rw [smul_eq_mul, Ideal.mul_top]
    have htop : Nontrivial (S ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule S S))) :=
      (Submodule.quotEquivOfEq _ _ hsmul).toEquiv.nontrivial_congr.mpr hquot
    exact (koszulModuleComplex.homologyZeroEquivSpan S x).toEquiv.nontrivial_congr.mpr htop
  · rw [Nat.sub_self] at hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hex : (koszulComplex (Fintype.linearCombination S x)).ExactAt (k + 1) :=
      koszulComplex.exactAt_of_isWeaklyRegular x (isWeaklyRegular_mvPolynomial_X K n) k
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton] at hex
    exact (koszulModuleComplex.homologyUnitEquiv (Fintype.linearCombination S x)
      (k + 1)).toEquiv.subsingleton_congr.mpr hex

/-- Over any nontrivial commutative ring `K` and any `n : ℕ`, the residue module
`MvPolynomial (Fin n) K ⧸ coordVarIdeal K Set.univ` has graded depth `0`, proved via top-degree
Koszul homology torsion. -/
theorem mvPolyGradedDepth_quotient_coordVarIdeal_univ (K : Type u) [CommRing K] [Nontrivial K]
    (n : ℕ) :
    mvPolyGradedDepth K (Fin n)
        (MvPolynomial (Fin n) K ⧸ coordVarIdeal K (Set.univ : Set (Fin n))) = 0 := by
  let S := MvPolynomial (Fin n) K
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin n))
  let x : Fin n → S := MvPolynomial.X
  refine mvPolyGradedDepth_eq_of_koszulHomology (N := S ⧸ 𝔪) (Nat.zero_le n) ?_ fun p hp ↦ ?_
  · rw [Nat.sub_zero, (koszulTopHomologySpanTorsionEquiv x (S ⧸ 𝔪)).toEquiv.nontrivial_congr]
    have h1_mem : Ideal.Quotient.mk 𝔪 (1 : S) ∈
        Submodule.torsionBySet S (S ⧸ 𝔪) (Ideal.span (Set.range x)) := by
      rw [span_range_X_eq_coordVarIdeal_univ, Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      change a • Ideal.Quotient.mk 𝔪 (1 : S) = 0
      rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    have h1_ne : Ideal.Quotient.mk 𝔪 (1 : S) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, mem_coordVarIdeal_univ_iff_coeff_zero, coeff_one]
      simp only [↓reduceIte, one_ne_zero, not_false_eq_true]
    exact ⟨⟨⟨Ideal.Quotient.mk 𝔪 1, h1_mem⟩, 0, fun h0 ↦ h1_ne (congrArg Subtype.val h0)⟩⟩
  · rw [Nat.sub_zero] at hp
    exact koszulModuleComplex.subsingleton_homology_fin_of_lt x (S ⧸ 𝔪) hp

/-- Positive benchmark over `ℚ[X₀, X₁]`: `mvPolyGradedDepth ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ) = 2`.
-/
theorem mvPolyGradedDepth_rat_fin_two_self :
    mvPolyGradedDepth ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ) = 2 :=
  mvPolyGradedDepth_self ℚ 2

/-- Zero-depth benchmark over `ℚ[X₀, X₁]`:
`mvPolyGradedDepth ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ ⧸ coordVarIdeal ℚ Set.univ) = 0`. -/
theorem mvPolyGradedDepth_rat_fin_two_quotient_coordVarIdeal_univ :
    mvPolyGradedDepth ℚ (Fin 2)
      (MvPolynomial (Fin 2) ℚ ⧸ coordVarIdeal ℚ (Set.univ : Set (Fin 2))) = 0 :=
  mvPolyGradedDepth_quotient_coordVarIdeal_univ ℚ 2

end Witnesses

end MvPolynomial
