module

public import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.EulerCharacteristic
public import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
public import TauCeti.Analysis.Complex.RiemannSurface.Ramification
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.Topology.Triangulable.Basic

import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Cover
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RamificationDegree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-!
# Analytic Genus Formulas and Prime-Level Classification of Modular Curves

This module develops the topological and complex-analytic invariant theory of compactified modular
curves $X(H) := (H.\mathrm{map}\;\mathrm{sl2zToPSL2R}).\mathrm{CompactifiedQuotient}$ for
finite-index subgroups $H \le \mathrm{SL}_2(\mathbb{Z})$: finite-CW foundations via Morse theory,
$\chi(X(H)) = 2 - b_1(X(H))$, evenness of $\chi(X(H))$ and $b_1(X(H))$, the
$12(g(X(H)) - 1)$ genus identity, Riemann–Hurwitz genus monotonicity, closed genus formulas for
$X_0(N)$, $X_1(N)$, and $X(N)$, and sharp prime-level genus-$0$ and genus-$1$ classifications.

## Main declarations

* `Subgroup.orderTwoEllipticCount`, `Subgroup.orderThreeEllipticCount`, `Subgroup.cuspCount`,
  `Subgroup.modularCurveBettiOne`, `Subgroup.modularCurveGenus`, `CongruenceSubgroup.gamma0Genus`,
  `CongruenceSubgroup.gamma1Genus`, `CongruenceSubgroup.gammaGenus`: analytic invariants and genera.
* `Subgroup.finsum_mem_ellipticOrbits_map_sl2zToPSL2R`,
  `Subgroup.finiteCWType_compactifiedQuotient_map_sl2zToPSL2R`,
  `Subgroup.even_eulerChar_compactifiedQuotient`, `Subgroup.even_modularCurveBettiOne`,
  `Subgroup.twelve_mul_modularCurveGenus_sub_one`, `Subgroup.modularCurveGenus_mono`: finite-CW
  foundations, parity/evenness, the $12(g - 1)$ genus identity, and genus monotonicity.
* `CongruenceSubgroup.twelve_mul_gamma0Genus_sub_one`,
  `CongruenceSubgroup.twentyFour_mul_gamma1Genus_sub_one`,
  `CongruenceSubgroup.twentyFour_mul_gamma1Genus_prime`,
  `CongruenceSubgroup.two_mul_cuspCount_Gamma`,
  `CongruenceSubgroup.twentyFour_mul_gammaGenus_sub_one`,
  `CongruenceSubgroup.gamma0Genus_prime_eq_ite`, `CongruenceSubgroup.gamma0Genus_prime_eq_zero_iff`,
  `CongruenceSubgroup.gamma0Genus_prime_eq_one_iff`: closed congruence genus formulas and prime
  genus-$0$/$1$ criteria.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CongruenceSubgroup Function Matrix Matrix.SpecialLinearGroup
  Module MulAction Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.Subgroup.CuspDatum UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise TauCeti.ComplexManifold

/-! ### Analytic invariants of modular curves -/

namespace Subgroup

/-- Number $\varepsilon_2(H)$ of interior $\bar{H}$-orbits on $\mathbb{H}$ with effective
stabilizer order $2$. -/
def orderTwoEllipticCount (H : Subgroup SL(2, ℤ)) : ℕ :=
  Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2}

/-- Unfolded cardinality definition of `Subgroup.orderTwoEllipticCount`. -/
theorem orderTwoEllipticCount_def (H : Subgroup SL(2, ℤ)) :
    H.orderTwoEllipticCount =
      Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} := by
  rfl

/-- Number $\varepsilon_3(H)$ of interior $\bar{H}$-orbits on $\mathbb{H}$ with effective
stabilizer order $3$. -/
def orderThreeEllipticCount (H : Subgroup SL(2, ℤ)) : ℕ :=
  Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3}

/-- Unfolded cardinality definition of `Subgroup.orderThreeEllipticCount`. -/
theorem orderThreeEllipticCount_def (H : Subgroup SL(2, ℤ)) :
    H.orderThreeEllipticCount =
      Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} := by
  rfl

/-- Number $\varepsilon_\infty(H)$ of cusp orbits of $\bar{H} \le \mathrm{PSL}_2(\mathbb{R})$. -/
def cuspCount (H : Subgroup SL(2, ℤ)) : ℕ := Nat.card (H.map sl2zToPSL2R).CuspOrbit

/-- Unfolded cardinality definition of `Subgroup.cuspCount`. -/
theorem cuspCount_def (H : Subgroup SL(2, ℤ)) :
    H.cuspCount = Nat.card (H.map sl2zToPSL2R).CuspOrbit := by rfl

/-- First rational Betti number $b_1(X(H)) := \dim_{\mathbb{Q}} H_1(X(H); \mathbb{Q})$. -/
def modularCurveBettiOne (H : Subgroup SL(2, ℤ)) : ℕ :=
  finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of (H.map sl2zToPSL2R).CompactifiedQuotient))

/-- Unfolded singular-homology rank definition of `Subgroup.modularCurveBettiOne`. -/
theorem modularCurveBettiOne_def (H : Subgroup SL(2, ℤ)) :
    H.modularCurveBettiOne =
      finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (H.map sl2zToPSL2R).CompactifiedQuotient)) := by rfl

/-- Topological genus $g(X(H)) := \lfloor b_1(X(H)) / 2 \rfloor$ (`TauCeti.surfaceGenus`). -/
def modularCurveGenus (H : Subgroup SL(2, ℤ)) : ℕ :=
  surfaceGenus (H.map sl2zToPSL2R).CompactifiedQuotient

/-- Unfolded `TauCeti.surfaceGenus` definition of `Subgroup.modularCurveGenus`. -/
theorem modularCurveGenus_def (H : Subgroup SL(2, ℤ)) :
    H.modularCurveGenus = surfaceGenus (H.map sl2zToPSL2R).CompactifiedQuotient := by rfl

/-- The topological genus of $X(H)$ equals $\lfloor b_1(X(H)) / 2 \rfloor$. -/
theorem modularCurveGenus_eq_div_two (H : Subgroup SL(2, ℤ)) :
    H.modularCurveGenus = H.modularCurveBettiOne / 2 := by
  rw [modularCurveGenus_def, surfaceGenus_def, modularCurveBettiOne_def]

end Subgroup

namespace CongruenceSubgroup

/-- Topological genus $g_0(N) := g(X_0(N))$ of $X_0(N)$. -/
def gamma0Genus (N : ℕ) : ℕ := (Gamma0 N).modularCurveGenus

/-- Unfolded definition of `CongruenceSubgroup.gamma0Genus`. -/
theorem gamma0Genus_def (N : ℕ) : gamma0Genus N = (Gamma0 N).modularCurveGenus := by rfl

/-- Topological genus $g_1(N) := g(X_1(N))$ of $X_1(N)$. -/
def gamma1Genus (N : ℕ) : ℕ := (Gamma1 N).modularCurveGenus

/-- Unfolded definition of `CongruenceSubgroup.gamma1Genus`. -/
theorem gamma1Genus_def (N : ℕ) : gamma1Genus N = (Gamma1 N).modularCurveGenus := by rfl

/-- Topological genus $g_{\mathrm{full}}(N) := g(X(N))$ of $X(N)$. -/
def gammaGenus (N : ℕ) : ℕ := (Gamma N).modularCurveGenus

/-- Unfolded definition of `CongruenceSubgroup.gammaGenus`. -/
theorem gammaGenus_def (N : ℕ) : gammaGenus N = (Gamma N).modularCurveGenus := by rfl

end CongruenceSubgroup

/-! ### Elliptic orbit partition, finite-CW foundations, and general genus formula -/

namespace Subgroup

/-- Every elliptic orbit of $\bar{H}$ on $\mathbb{H}$ has effective stabilizer order $2$ or $3$. -/
theorem cardStabilizerOnOrbit_eq_two_or_three_of_mem_ellipticOrbits (H : Subgroup SL(2, ℤ))
    {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ} (hq : q ∈ (H.map sl2zToPSL2R).ellipticOrbits) :
    cardStabilizerOnOrbit q = 2 ∨ cardStabilizerOnOrbit q = 3 := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [quotientMk_mem_ellipticOrbits_iff, mem_freeLocus, ← Subgroup.card_eq_one] at hq
    rw [cardStabilizerOnOrbit_mk]
    rcases H.exists_smul_eq_of_card_stabilizer_ne_one hq with ⟨_, -, h2⟩ | ⟨_, -, h3⟩
    · exact Or.inl h2
    · exact Or.inr h3

/-- Decomposition of $\mathrm{Ell}(\bar{H})$ into order-$2$ and order-$3$ elliptic orbits. -/
theorem ellipticOrbits_map_sl2zToPSL2R_eq_union (H : Subgroup SL(2, ℤ)) :
    (H.map sl2zToPSL2R).ellipticOrbits =
      {q | cardStabilizerOnOrbit q = 2} ∪ {q | cardStabilizerOnOrbit q = 3} := by
  ext q
  constructor
  · exact fun hq ↦ H.cardStabilizerOnOrbit_eq_two_or_three_of_mem_ellipticOrbits hq
  · rintro (h2 | h3) <;>
    · induction q using Quotient.inductionOn with
      | h z =>
        rw [Set.mem_ofPred_eq, cardStabilizerOnOrbit_mk] at *
        exact (quotientMk_mem_ellipticOrbits_iff _ _).mpr
          (by rw [mem_freeLocus, ← Subgroup.card_eq_one]; omega)

/-- Orbifold elliptic defect sum $\sum_{q \in \mathrm{Ell}(\bar{H})} (1 - m_q^{-1}) =
\frac{1}{2}\varepsilon_2(H) + \frac{2}{3}\varepsilon_3(H)$ for finite-index $H$. -/
theorem finsum_mem_ellipticOrbits_map_sl2zToPSL2R (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    ∑ᶠ q ∈ (H.map sl2zToPSL2R).ellipticOrbits, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (H.orderTwoEllipticCount : ℝ) / 2 + 2 * (H.orderThreeEllipticCount : ℝ) / 3 := by
  have hfin := H.isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits
  let S₂ : Set (orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) := {q | cardStabilizerOnOrbit q = 2}
  let S₃ : Set (orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) := {q | cardStabilizerOnOrbit q = 3}
  have hunion := H.ellipticOrbits_map_sl2zToPSL2R_eq_union
  have hfin₂ : S₂.Finite := hfin.subset (hunion ▸ Set.subset_union_left)
  have hfin₃ : S₃.Finite := hfin.subset (hunion ▸ Set.subset_union_right)
  have hdisj : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun q h2 h3 ↦ by
    change cardStabilizerOnOrbit q = 2 at h2; change cardStabilizerOnOrbit q = 3 at h3; omega
  rw [hunion, finsum_mem_union hdisj hfin₂ hfin₃]
  have hsum₂ : ∑ᶠ q ∈ S₂, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (H.orderTwoEllipticCount : ℝ) / 2 := by
    have hcongr : ∑ᶠ q ∈ S₂, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) = ∑ᶠ _ ∈ S₂, ((1 : ℝ) / 2) :=
      finsum_mem_congr rfl fun q hq ↦ by
        change cardStabilizerOnOrbit q = 2 at hq; rw [hq]; norm_num
    have hcard : H.orderTwoEllipticCount = hfin₂.toFinset.card := by
      rw [orderTwoEllipticCount_def]
      exact (Nat.card_coe_set_eq S₂).trans (Set.ncard_eq_toFinset_card S₂ hfin₂)
    rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hfin₂, Finset.sum_const, nsmul_eq_mul, ← hcard]
    ring
  have hsum₃ : ∑ᶠ q ∈ S₃, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      2 * (H.orderThreeEllipticCount : ℝ) / 3 := by
    have hcongr : ∑ᶠ q ∈ S₃, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) = ∑ᶠ _ ∈ S₃, ((2 : ℝ) / 3) :=
      finsum_mem_congr rfl fun q hq ↦ by
        change cardStabilizerOnOrbit q = 3 at hq; rw [hq]; norm_num
    have hcard : H.orderThreeEllipticCount = hfin₃.toFinset.card := by
      rw [orderThreeEllipticCount_def]
      exact (Nat.card_coe_set_eq S₃).trans (Set.ncard_eq_toFinset_card S₃ hfin₃)
    rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hfin₃, Finset.sum_const, nsmul_eq_mul, ← hcard]
    ring
  rw [hsum₂, hsum₃]

/-- For any finite-index subgroup $H \le \mathrm{SL}_2(\mathbb{Z})$, $X(H)$ has finite CW type. -/
instance finiteCWType_compactifiedQuotient_map_sl2zToPSL2R (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex] : FiniteCWType (H.map sl2zToPSL2R).CompactifiedQuotient :=
  FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := (H.map sl2zToPSL2R).CompactifiedQuotient)

end Subgroup

namespace TauCeti.ModularGroup

private theorem isTriangulable_onePoint_complex : IsTriangulable.{0} (OnePoint ℂ) :=
  (((AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere 2).trans
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
      (by rw [Complex.finrank_real_complex, Fintype.card_fin])).symm).isTriangulable_iff).mp
    (AbstractSimplicialComplex.isTriangulable_realization _)

/-- The level-one modular curve $X(1)$ is triangulable via $j : X(1) \xrightarrow{\sim}
\widehat{\mathbb{C}} \simeq S^2$. -/
theorem isTriangulable_compactifiedQuotient :
    IsTriangulable.{0} psl2zToPSL2R.range.CompactifiedQuotient :=
  jBiholomorph.toHomeomorph.symm.isTriangulable_iff.mp isTriangulable_onePoint_complex

end TauCeti.ModularGroup

namespace Subgroup

private def homologicalOrientationCompactifiedQuotient (H : Subgroup SL(2, ℤ)) :
    HomologicalOrientation (H.map sl2zToPSL2R).CompactifiedQuotient ℂ 2 :=
  ((complexManifoldOrientation ℂ (H.map sl2zToPSL2R).CompactifiedQuotient).reindex
    (finCongr (by rw [finrank_self]))).toHomologicalOrientation Complex.finrank_real_complex

/-- Euler–Poincaré identity $\chi(X(H)) = 2 - b_1(X(H))$ for finite-index $H \le
\mathrm{SL}_2(\mathbb{Z})$. -/
theorem eulerChar_compactifiedQuotient_eq_two_sub_bettiOne (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex] :
    eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient = 2 - (H.modularCurveBettiOne : ℤ) :=
  (homologicalOrientationCompactifiedQuotient H).eulerChar_eq_two_sub_finrank_singularHomology_one
    Complex.finrank_real_complex

/-- For any finite-index subgroup $H \le \mathrm{SL}_2(\mathbb{Z})$, $\chi(X(H)) \le 2$. -/
theorem eulerChar_compactifiedQuotient_le_two (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient ≤ 2 :=
  (homologicalOrientationCompactifiedQuotient H).eulerChar_le_two Complex.finrank_real_complex

/-- Cleared-denominator Fuchsian Riemann–Hurwitz identity over $X(1)$:
$6\chi(X(H)) = -[\mathrm{SL}_2(\mathbb{Z}) : \pm H] + 6\varepsilon_\infty(H) +
3\varepsilon_2(H) + 4\varepsilon_3(H)$. -/
theorem six_mul_eulerChar_compactifiedQuotient (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    6 * eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient =
      -(H.withCenter.index : ℤ) + 6 * H.cuspCount + 3 * H.orderTwoEllipticCount +
        4 * H.orderThreeEllipticCount := by
  have hle := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hrh :=
    TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree hle
  have hram := TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub hle
    TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange
  have hidx : (((H.map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range).index) = H.withCenter.index := by
    rw [← Subgroup.relIndex, H.relIndex_map_sl2zToPSL2R]
  rw [hidx, TauCeti.ModularGroup.eulerChar_compactifiedQuotient] at hrh
  rw [hidx, Nat.card_unique, TauCeti.ModularGroup.finsum_mem_ellipticOrbits_psl2zToPSL2RRange,
    ← H.cuspCount_def, H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R] at hram
  have hrh_real : (eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient : ℝ) =
      (H.withCenter.index : ℝ) * 2 - (ramificationDegree (compactifiedQuotientMap hle) : ℝ) := by
    exact_mod_cast hrh
  have h6 : (6 * eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient : ℝ) =
      (-(H.withCenter.index : ℤ) + 6 * H.cuspCount + 3 * H.orderTwoEllipticCount +
        4 * H.orderThreeEllipticCount : ℤ) := by push_cast; linarith
  exact_mod_cast h6

/-- Involution-fiber parity congruence: $[\mathrm{SL}_2(\mathbb{Z}) : \pm H] \equiv
\varepsilon_2(H) \pmod{2}$. -/
theorem withCenter_index_modEq_orderTwoEllipticCount (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    H.withCenter.index ≡ H.orderTwoEllipticCount [MOD 2] := by
  classical
  let hle := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  let qI : orbitRel.Quotient psl2zToPSL2R.range ℍ := Quotient.mk _ UpperHalfPlane.I
  let Fib := {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
    Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) hle) q = qI}
  have hsum := sum_localMultiplicity_compactifiedQuotientMap_fiber_ofQuotient hle qI
  have hidx : (((H.map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range).index) = H.withCenter.index := by
    rw [← Subgroup.relIndex, H.relIndex_map_sl2zToPSL2R]
  let e := orbitFiberEquivCompactifiedFiber hle qI
  have : Finite {y : (H.map sl2zToPSL2R).CompactifiedQuotient //
      compactifiedQuotientMap hle y = ofQuotient qI} :=
    finite_fiber_compactifiedQuotientMap hle (ofQuotient qI)
  have hfinF : Finite Fib := Finite.of_equiv _ e.symm
  let fF := Fintype.ofFinite Fib
  rw [hidx, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype] at hsum
  have hval (x : Fib) : localMultiplicity (compactifiedQuotientMap hle) (e x).val =
      if cardStabilizerOnOrbit x.val = 2 then 1 else 2 := by
    obtain ⟨q, hq⟩ := x
    induction q using Quotient.inductionOn with
    | h z =>
      have hqz : Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z =
          Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) UpperHalfPlane.I := by
        simpa [Setoid.map_of_le_mk] using hq
      have hcard1 : Nat.card (stabilizer psl2zToPSL2R.range z) = 2 := by
        have hc := congrArg cardStabilizerOnOrbit hqz
        rwa [cardStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk,
          TauCeti.ModularGroup.card_stabilizer_psl2zToPSL2RRange_I] at hc
      have hmul := card_stabilizer_mul_ellipticRamificationIndex hle z
      rw [hcard1] at hmul
      rw [orbitFiberEquivCompactifiedFiber_apply,
        localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex,
        cardStabilizerOnOrbit_mk]
      have hdvd : Nat.card (stabilizer (H.map sl2zToPSL2R) z) = 1 ∨
          Nat.card (stabilizer (H.map sl2zToPSL2R) z) = 2 := by
        have hpos : 0 < Nat.card (stabilizer (H.map sl2zToPSL2R) z) := Nat.card_pos
        have hle2 := Nat.le_of_dvd two_pos ⟨_, hmul.symm⟩
        omega
      rcases hdvd with h1 | h2
      · rw [h1] at hmul ⊢; simp only [OfNat.one_ne_ofNat, ↓reduceIte]; omega
      · rw [h2] at hmul ⊢; simp only [↓reduceIte]; omega
  have hsum' : (∑ x : Fib, if cardStabilizerOnOrbit x.val = 2 then 1 else 2) = H.withCenter.index :=
    (Finset.sum_congr rfl fun x _ ↦ (hval x).symm).trans hsum
  let equivE2 : {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} ≃
      {x : Fib // cardStabilizerOnOrbit x.val = 2} :=
    { toFun q := ⟨⟨q.val, by
        obtain ⟨q0, hq0⟩ := q
        induction q0 using Quotient.inductionOn with
        | h z =>
          rw [cardStabilizerOnOrbit_mk] at hq0
          rcases H.exists_smul_eq_of_card_stabilizer_ne_one (z := z) (by omega) with
            ⟨γ, hγ, -⟩ | ⟨_, -, h3⟩
          · change Setoid.map_of_le _ (Quotient.mk _ z) = qI
            rw [Setoid.map_of_le_mk]
            exact Quotient.sound (orbitRel_apply.mpr
              ⟨⟨sl2zToPSL2R γ, TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨γ, rfl⟩⟩,
                by simpa [Subgroup.smul_def, sl2zToPSL2R_smul] using hγ⟩)
          · omega⟩, q.property⟩
      invFun x := ⟨x.val.val, x.property⟩
      left_inv q := by cases q; rfl
      right_inv x := by obtain ⟨⟨_, _⟩, _⟩ := x; rfl }
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Fib ↦ cardStabilizerOnOrbit x.val = 2)] at hsum'
  have hs1 : (∑ x ∈ Finset.univ.filter (fun x : Fib ↦ cardStabilizerOnOrbit x.val = 2),
      if cardStabilizerOnOrbit x.val = 2 then 1 else 2) = H.orderTwoEllipticCount := by
    have hc : (∑ x ∈ Finset.univ.filter (fun x : Fib ↦ cardStabilizerOnOrbit x.val = 2),
        if cardStabilizerOnOrbit x.val = 2 then 1 else 2) =
        ∑ _ ∈ Finset.univ.filter (fun x : Fib ↦ cardStabilizerOnOrbit x.val = 2), 1 :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hc, Finset.sum_const, smul_eq_mul, mul_one, orderTwoEllipticCount_def,
      Nat.card_congr equivE2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs2 : (∑ x ∈ Finset.univ.filter (fun x : Fib ↦ ¬ cardStabilizerOnOrbit x.val = 2),
      if cardStabilizerOnOrbit x.val = 2 then 1 else 2) =
      2 * (Finset.univ.filter fun x : Fib ↦ ¬ cardStabilizerOnOrbit x.val = 2).card := by
    have hc : (∑ x ∈ Finset.univ.filter (fun x : Fib ↦ ¬ cardStabilizerOnOrbit x.val = 2),
        if cardStabilizerOnOrbit x.val = 2 then 1 else 2) =
        ∑ _ ∈ Finset.univ.filter (fun x : Fib ↦ ¬ cardStabilizerOnOrbit x.val = 2), 2 :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hs1, hs2] at hsum'
  rw [Nat.ModEq]; omega

/-- The Euler characteristic $\chi(X(H))$ is even for every finite-index subgroup
$H \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem even_eulerChar_compactifiedQuotient (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Even (eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  ⟨1 - RiemannSurface.genus (H.map sl2zToPSL2R).CompactifiedQuotient, by
    rw [(homologicalOrientationCompactifiedQuotient H).eulerChar_eq_two_sub_two_mul_genus
      Complex.finrank_real_complex]
    ring⟩

/-- The first rational Betti number $b_1(X(H))$ is even for every finite-index subgroup
$H \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem even_modularCurveBettiOne (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Even H.modularCurveBettiOne := by
  obtain ⟨k, hk⟩ := H.even_eulerChar_compactifiedQuotient
  have he := H.eulerChar_compactifiedQuotient_eq_two_sub_bettiOne
  rw [Nat.even_iff]; omega

/-- For every finite-index subgroup $H \le \mathrm{SL}_2(\mathbb{Z})$, $b_1(X(H)) = 2 g(X(H))$. -/
theorem modularCurveBettiOne_eq_two_mul_modularCurveGenus (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex] : H.modularCurveBettiOne = 2 * H.modularCurveGenus := by
  obtain ⟨k, hk⟩ := H.even_modularCurveBettiOne
  rw [H.modularCurveGenus_eq_div_two, hk]; omega

/-- General modular curve genus identity: for any finite-index subgroup
$H \le \mathrm{SL}_2(\mathbb{Z})$,
$12(g(X(H)) - 1) = [\mathrm{SL}_2(\mathbb{Z}) : \pm H] - 3\varepsilon_2(H) -
4\varepsilon_3(H) - 6\varepsilon_\infty(H)$ in $\mathbb{Z}$. -/
theorem twelve_mul_modularCurveGenus_sub_one (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    12 * ((H.modularCurveGenus : ℤ) - 1) =
      (H.withCenter.index : ℤ) - 3 * H.orderTwoEllipticCount - 4 * H.orderThreeEllipticCount -
        6 * H.cuspCount := by
  have h6 := H.six_mul_eulerChar_compactifiedQuotient
  rw [H.eulerChar_compactifiedQuotient_eq_two_sub_bettiOne,
    H.modularCurveBettiOne_eq_two_mul_modularCurveGenus] at h6
  push_cast at h6; linarith

/-- At the full modular group $\top = \mathrm{SL}_2(\mathbb{Z})$, $g(X(1)) = 0$. -/
@[simp] theorem modularCurveGenus_top : (⊤ : Subgroup SL(2, ℤ)).modularCurveGenus = 0 := by
  have h12 := (⊤ : Subgroup SL(2, ℤ)).twelve_mul_modularCurveGenus_sub_one
  have hidx : (⊤ : Subgroup SL(2, ℤ)).withCenter.index = 1 := by
    rw [eq_top_iff.mpr ((⊤ : Subgroup SL(2, ℤ)).le_withCenter), Subgroup.index_top]
  rw [hidx] at h12; omega

/-- Branched-cover Riemann–Hurwitz Euler-characteristic formula along $H' \le H \le
\mathrm{SL}_2(\mathbb{Z})$: $\chi(X(H')) = \deg(X(H') \to X(H)) \cdot \chi(X(H)) - R$. -/
theorem eulerChar_compactifiedQuotient_eq_degree_mul_sub_ramificationDegree
    {H' H : Subgroup SL(2, ℤ)} [H'.FiniteIndex] [H.FiniteIndex] (hle : H' ≤ H) :
    eulerChar (H'.map sl2zToPSL2R).CompactifiedQuotient =
      (degree (compactifiedQuotientMap (Subgroup.map_mono hle :
        H'.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)) : ℤ) *
        eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient -
      ramificationDegree (compactifiedQuotientMap (Subgroup.map_mono hle :
        H'.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)) := by
  let hmap : H'.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle
  have : (H'.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
    Subgroup.IsFiniteRelIndex.map sl2zToPSL2R Subgroup.isFiniteRelIndex_of_finiteIndex
  let f := TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap hmap
  simpa [f] using f.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree

/-- Riemann–Hurwitz genus monotonicity: for $H' \le H \le \mathrm{SL}_2(\mathbb{Z})$ of finite
index, $g(X(H)) \le g(X(H'))$. -/
theorem modularCurveGenus_mono {H' H : Subgroup SL(2, ℤ)} [H'.FiniteIndex] (hle : H' ≤ H) :
    H.modularCurveGenus ≤ H'.modularCurveGenus := by
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hle
  let hmap : H'.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle
  have : (H'.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
    Subgroup.IsFiniteRelIndex.map sl2zToPSL2R Subgroup.isFiniteRelIndex_of_finiteIndex
  rw [H.modularCurveGenus_def, H'.modularCurveGenus_def,
    ← (homologicalOrientationCompactifiedQuotient H).genus_eq_surfaceGenus
      Complex.finrank_real_complex,
    ← (homologicalOrientationCompactifiedQuotient H').genus_eq_surfaceGenus
      Complex.finrank_real_complex]
  exact (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap hmap).genus_le_genus

end Subgroup

/-! ### Closed genus formulas for $X_0(N)$, $X_1(N)$, and $X(N)$, and prime levels -/

namespace CongruenceSubgroup

/-- Elliptic-point count $\varepsilon_2(\Gamma_0(N))$ via roots of $x^2 + 1 = 0$ in `ZMod N`. -/
theorem orderTwoEllipticCount_Gamma0 (N : ℕ) :
    (Gamma0 N).orderTwoEllipticCount = Nat.card {x : ZMod N // x ^ 2 + 1 = 0} :=
  card_orderTwoElliptic_Gamma0 N

/-- Elliptic-point count $\varepsilon_3(\Gamma_0(N))$ via roots of $x^2 - x + 1 = 0$ in `ZMod N`. -/
theorem orderThreeEllipticCount_Gamma0 (N : ℕ) :
    (Gamma0 N).orderThreeEllipticCount = Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} :=
  card_orderThreeElliptic_Gamma0 N

/-- Cusp count $\varepsilon_\infty(\Gamma_0(N)) = \sum_{g \mid N} \varphi(\gcd(g, N / g))$. -/
theorem cuspCount_Gamma0 (N : ℕ) [NeZero N] :
    (Gamma0 N).cuspCount = ∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) :=
  card_cuspOrbit_Gamma0 N

/-- Closed genus formula for $X_0(N)$ ($N \ge 1$). -/
theorem twelve_mul_gamma0Genus_sub_one (N : ℕ) [NeZero N] :
    12 * ((gamma0Genus N : ℤ) - 1) =
      (N.dedekindPsi : ℤ) - 3 * (Gamma0 N).orderTwoEllipticCount -
        4 * (Gamma0 N).orderThreeEllipticCount -
        6 * ∑ g ∈ N.divisors, (Nat.totient (Nat.gcd g (N / g)) : ℤ) := by
  have h := (Gamma0 N).twelve_mul_modularCurveGenus_sub_one
  rwa [← gamma0Genus_def, Gamma0_withCenter_index, cuspCount_Gamma0, Nat.cast_sum] at h

private theorem card_orderElliptic_eq_zero {H : Subgroup SL(2, ℤ)} {m : ℕ} (hm : m ≠ 1)
    (hbot : ∀ z : ℍ, stabilizer (H.map sl2zToPSL2R) z = ⊥) :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = m} = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun z hqz ↦ by
    rw [cardStabilizerOnOrbit_mk, hbot z, Subgroup.card_bot] at hqz; exact hm hqz.symm) hq⟩)

/-- For $N \ge 4$, $\Gamma_1(N)$ has no order-$2$ elliptic points. -/
theorem orderTwoEllipticCount_Gamma1_eq_zero {N : ℕ} (hN : 4 ≤ N) :
    (Gamma1 N).orderTwoEllipticCount = 0 :=
  card_orderElliptic_eq_zero (by decide) (stabilizer_Gamma1_map_eq_bot hN)

/-- For $N \ge 4$, $\Gamma_1(N)$ has no order-$3$ elliptic points. -/
theorem orderThreeEllipticCount_Gamma1_eq_zero {N : ℕ} (hN : 4 ≤ N) :
    (Gamma1 N).orderThreeEllipticCount = 0 :=
  card_orderElliptic_eq_zero (by decide) (stabilizer_Gamma1_map_eq_bot hN)

/-- Closed genus formula for $X_1(N)$ at every level $N \ge 5$:
$24(g_1(N) - 1) = \varphi(N)\psi(N) - 6\sum_{g \mid N} \varphi(g)\varphi(N / g)$. -/
theorem twentyFour_mul_gamma1Genus_sub_one {N : ℕ} (hN : 5 ≤ N) :
    24 * ((gamma1Genus N : ℤ) - 1) =
      (Nat.totient N : ℤ) * N.dedekindPsi -
        6 * ∑ g ∈ N.divisors, (Nat.totient g : ℤ) * Nat.totient (N / g) := by
  have : NeZero N := ⟨by omega⟩
  have h := (Gamma1 N).twelve_mul_modularCurveGenus_sub_one
  have hidx : 2 * ((Gamma1 N).withCenter.index : ℤ) = (Nat.totient N : ℤ) * N.dedekindPsi := by
    exact_mod_cast (two_mul_Gamma1_withCenter_index (by omega : 3 ≤ N))
  have hcusp : 2 * ((Gamma1 N).cuspCount : ℤ) =
      ∑ g ∈ N.divisors, (Nat.totient g : ℤ) * Nat.totient (N / g) := by
    exact_mod_cast card_cuspOrbit_Gamma1 N (by omega) (by omega)
  rw [← gamma1Genus_def, orderTwoEllipticCount_Gamma1_eq_zero (by omega),
    orderThreeEllipticCount_Gamma1_eq_zero (by omega)] at h
  linear_combination 2 * h + hidx - 6 * hcusp

/-- Evaluation $g_1(6) = 0$. -/
@[simp] theorem gamma1Genus_six : gamma1Genus 6 = 0 := by
  have h := twentyFour_mul_gamma1Genus_sub_one (N := 6) (by decide)
  have hpsi : (6 : ℕ).dedekindPsi = 12 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.dedekindPsi_mul_of_coprime (by decide),
      Nat.dedekindPsi_prime Nat.prime_two, Nat.dedekindPsi_prime Nat.prime_three]
  rw [hpsi, (by decide : Nat.totient 6 = 2),
    (by decide : (∑ g ∈ (6 : ℕ).divisors, (Nat.totient g : ℤ) * Nat.totient (6 / g)) = 8)] at h
  omega

/-- Evaluation $g_1(8) = 0$. -/
@[simp] theorem gamma1Genus_eight : gamma1Genus 8 = 0 := by
  have h := twentyFour_mul_gamma1Genus_sub_one (N := 8) (by decide)
  have hpsi : (8 : ℕ).dedekindPsi = 12 := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.dedekindPsi_prime_pow Nat.prime_two (by decide)]
    norm_num
  rw [hpsi, (by decide : Nat.totient 8 = 4),
    (by decide : (∑ g ∈ (8 : ℕ).divisors, (Nat.totient g : ℤ) * Nat.totient (8 / g)) = 12)] at h
  omega

/-- For $1 \le N \le 4$, $X_1(N)$ has genus $0$. -/
theorem gamma1Genus_of_le_four {N : ℕ} [NeZero N] (hN : N ≤ 4) : gamma1Genus N = 0 := by
  have := NeZero.pos N
  have hle (M : ℕ) [NeZero M] (h : N ∣ M) (hM : gamma1Genus M = 0) : gamma1Genus N = 0 :=
    Nat.eq_zero_of_le_zero
      ((Subgroup.modularCurveGenus_mono (Gamma1_le_Gamma1_of_dvd h)).trans_eq hM)
  interval_cases N
  exacts [hle 6 (by decide) gamma1Genus_six, hle 6 (by decide) gamma1Genus_six,
    hle 6 (by decide) gamma1Genus_six, hle 8 (by decide) gamma1Genus_eight]

/-- Evaluation $g_1(1) = 0$. -/
@[simp] theorem gamma1Genus_one : gamma1Genus 1 = 0 := gamma1Genus_of_le_four (by decide)

/-- Evaluation $g_1(2) = 0$. -/
@[simp] theorem gamma1Genus_two : gamma1Genus 2 = 0 := gamma1Genus_of_le_four (by decide)

/-- Evaluation $g_1(3) = 0$. -/
@[simp] theorem gamma1Genus_three : gamma1Genus 3 = 0 := gamma1Genus_of_le_four (by decide)

/-- Evaluation $g_1(4) = 0$. -/
@[simp] theorem gamma1Genus_four : gamma1Genus 4 = 0 := gamma1Genus_of_le_four (by decide)

/-- At any prime $p \ge 5$, $24 g_1(p) = (p - 5)(p - 7)$. -/
theorem twentyFour_mul_gamma1Genus_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 * gamma1Genus p = (p - 5) * (p - 7) := by
  have h := twentyFour_mul_gamma1Genus_sub_one hp5
  have hsum : (∑ g ∈ p.divisors, (Nat.totient g : ℤ) * Nat.totient (p / g)) = 2 * (p - 1) := by
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_self hp.pos, Nat.div_one,
      Nat.totient_one, Nat.totient_prime hp]; omega
  rw [Nat.dedekindPsi_prime hp, Nat.totient_prime hp, hsum] at h
  rcases eq_or_lt_of_le hp5 with rfl | hp6
  · omega
  · have hp7 : 7 ≤ p := by
      by_contra hlt; obtain rfl : p = 6 := by omega
      exact absurd hp (by decide)
    zify [hp5, hp7, hp.pos] at h ⊢; linarith

/-- Evaluation $g_1(5) = 0$. -/
@[simp] theorem gamma1Genus_five : gamma1Genus 5 = 0 := by
  have := twentyFour_mul_gamma1Genus_prime (by decide : Nat.Prime 5) (by decide); omega

/-- Evaluation $g_1(7) = 0$. -/
@[simp] theorem gamma1Genus_seven : gamma1Genus 7 = 0 := by
  have := twentyFour_mul_gamma1Genus_prime (by decide : Nat.Prime 7) (by decide); omega

/-- Evaluation $g_1(11) = 1$. -/
@[simp] theorem gamma1Genus_eleven : gamma1Genus 11 = 1 := by
  have := twentyFour_mul_gamma1Genus_prime (by decide : Nat.Prime 11) (by decide); omega

/-- For $1 \le N \le 4$, $X_0(N)$ has genus $0$. -/
theorem gamma0Genus_of_le_four {N : ℕ} [NeZero N] (hN : N ≤ 4) : gamma0Genus N = 0 :=
  Nat.eq_zero_of_le_zero
    ((Subgroup.modularCurveGenus_mono (Gamma1_le_Gamma0 N)).trans_eq (gamma1Genus_of_le_four hN))

/-- Evaluation $g_0(1) = 0$. -/
@[simp] theorem gamma0Genus_one : gamma0Genus 1 = 0 := gamma0Genus_of_le_four (by decide)

/-- Evaluation $g_0(2) = 0$. -/
@[simp] theorem gamma0Genus_two : gamma0Genus 2 = 0 := gamma0Genus_of_le_four (by decide)

/-- Evaluation $g_0(3) = 0$. -/
@[simp] theorem gamma0Genus_three : gamma0Genus 3 = 0 := gamma0Genus_of_le_four (by decide)

/-- Evaluation $g_0(4) = 0$. -/
@[simp] theorem gamma0Genus_four : gamma0Genus 4 = 0 := gamma0Genus_of_le_four (by decide)

/-- At level $N \ge 3$, only the identity matrix in $\Gamma(N)$ fixes a point of $\mathbb{H}$. -/
theorem eq_one_of_mem_Gamma_of_smul_eq_self {N : ℕ} {γ : SL(2, ℤ)} {z : ℍ}
    (hN : 3 ≤ N) (hγ : γ ∈ Gamma N) (hz : γ • z = z) : γ = 1 := by
  by_cases hN4 : 4 ≤ N
  · exact eq_one_of_mem_Gamma1_of_smul_eq_self hN4 (Gamma_le_Gamma1 N hγ) hz
  · obtain rfl : N = 3 := by omega
    by_cases hc : γ ∈ Subgroup.center SL(2, ℤ)
    · rcases mem_center_iff_eq_one_or_eq_neg_one.mp hc with rfl | rfl
      · rfl
      · exact absurd (neg_one_mem_Gamma_iff_congruence_index.mp hγ) (by decide)
    · exfalso
      have ht := ModularGroup.trace_sq_lt_four_of_smul_eq_self_of_not_mem_center hz hc
      obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hγ
      obtain ⟨a, ha⟩ : (3 : ℤ) ∣ γ 0 0 - 1 :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (γ 0 0) 3).mp (by simpa using h00.symm)
      obtain ⟨b, hb⟩ : (3 : ℤ) ∣ γ 0 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) 3).mp h01
      obtain ⟨c, hc'⟩ : (3 : ℤ) ∣ γ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 3).mp h10
      obtain ⟨d, hd⟩ : (3 : ℤ) ∣ γ 1 1 - 1 :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (γ 1 1) 3).mp (by simpa using h11.symm)
      have htr : (γ : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 + 3 * (a + d) := by
        rw [Matrix.trace_fin_two]; linarith
      have had : a + d = -1 := by nlinarith
      have hdet := fin_two_mul_sub_mul_eq_one γ
      have h9 : 9 * (a * (a + 1) + b * c) = -3 := by
        have h00' : γ 0 0 = 1 + 3 * a := by omega
        have h11' : γ 1 1 = -2 - 3 * a := by omega
        rw [h00', h11', hb, hc'] at hdet
        linarith
      omega

/-- At level $N \ge 3$, every point stabilizer of $\Gamma(N)$ on $\mathbb{H}$ is trivial. -/
@[simp] theorem stabilizer_Gamma_eq_bot {N : ℕ} (hN : 3 ≤ N) (z : ℍ) :
    stabilizer (Gamma N) z = ⊥ :=
  eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr <| Subtype.ext <|
    eq_one_of_mem_Gamma_of_smul_eq_self hN g.property
      (by simpa only [mem_stabilizer_iff, Subgroup.smul_def] using hg)

/-- At level $N \ge 3$, the effective image of $\Gamma(N)$ acts freely on $\mathbb{H}$. -/
@[simp] theorem stabilizer_Gamma_map_eq_bot {N : ℕ} (hN : 3 ≤ N) (z : ℍ) :
    stabilizer ((Gamma N).map sl2zToPSL2R) z = ⊥ :=
  eq_bot_iff.mpr fun ⟨_, γ, hγ, rfl⟩ hg ↦ Subgroup.mem_bot.mpr <| Subtype.ext <| by
    simp [eq_one_of_mem_Gamma_of_smul_eq_self hN hγ
      (by simpa only [mem_stabilizer_iff, Subgroup.smul_def, sl2zToPSL2R_smul] using hg)]

/-- For $N \ge 3$, $\Gamma(N)$ has no order-$2$ elliptic points. -/
theorem orderTwoEllipticCount_Gamma_eq_zero {N : ℕ} (hN : 3 ≤ N) :
    (Gamma N).orderTwoEllipticCount = 0 :=
  card_orderElliptic_eq_zero (by decide) (stabilizer_Gamma_map_eq_bot hN)

/-- For $N \ge 3$, $\Gamma(N)$ has no order-$3$ elliptic points. -/
theorem orderThreeEllipticCount_Gamma_eq_zero {N : ℕ} (hN : 3 ≤ N) :
    (Gamma N).orderThreeEllipticCount = 0 :=
  card_orderElliptic_eq_zero (by decide) (stabilizer_Gamma_map_eq_bot hN)

/-- Cusp count of $\Gamma(N)$ for $N \ge 3$:
$2\varepsilon_\infty(\Gamma(N)) = \varphi(N)\psi(N)$. -/
theorem two_mul_cuspCount_Gamma {N : ℕ} (hN : 3 ≤ N) :
    2 * (Gamma N).cuspCount = Nat.totient N * N.dedekindPsi := by
  have : NeZero N := ⟨by omega⟩
  have hmult (C : ((Gamma N).map sl2zToPSL2R).CuspOrbit) :
      localMultiplicity
        (compactifiedQuotientMap (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) (ofCusp C) =
        N := by
    obtain ⟨γ, rfl⟩ := (Gamma N).cuspOrbitOfSL2Z_surjective C
    let D := (cuspDatumInftyGamma N).conj (conjAct_sl2zToPSL2R_smul_map_Gamma γ)
    have hDO : D.cuspOrbit = (Gamma N).cuspOrbitOfSL2Z γ := Subtype.ext <| by
      rw [CuspDatum.cuspOrbit_val, CuspDatum.conj_cusp, cuspDatumInftyGamma_cusp,
        cuspOrbitOfSL2Z_val]
    have hg1 : sl2zToPSL2R γ ∈ psl2zToPSL2R.range :=
      TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨γ, rfl⟩
    let E := TauCeti.ModularGroup.cuspDatumInfty.conj
      (conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg1))
    have hσ : D.scaling = E.scaling := by simp [D, E, TauCeti.ModularGroup.cuspDatumInfty_scaling]
    rw [← hDO, localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex
      (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hσ]
    have hw := width_eq_widthIndex_mul (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hσ
    have hDw : D.width = N := by simp [D]
    have hEw : E.width = 1 := by simp [E, TauCeti.ModularGroup.cuspDatumInfty_width]
    rw [hDw, hEw, mul_one] at hw; exact_mod_cast hw.symm
  have hsum := sum_localMultiplicity_compactifiedQuotientMap_fiber_ofCusp
    (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R TauCeti.ModularGroup.cuspOrbitInfty
  let e := (Equiv.subtypeUnivEquiv fun D : ((Gamma N).map sl2zToPSL2R).CuspOrbit ↦
    Subsingleton.elim (cuspOrbitMap (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R D)
      TauCeti.ModularGroup.cuspOrbitInfty).symm.trans
    (cuspOrbitFiberEquivCompactifiedFiber (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      TauCeti.ModularGroup.cuspOrbitInfty)
  have hfintype := Fintype.ofFinite ((Gamma N).map sl2zToPSL2R).CuspOrbit
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype] at hsum
  have hsum' : (∑ C : ((Gamma N).map sl2zToPSL2R).CuspOrbit, N) =
      ((((Gamma N).map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range).index) :=
    (Finset.sum_congr rfl fun C _ ↦ by simpa [e] using (hmult C).symm).trans hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Subgroup.relIndex, Subgroup.relIndex_map_sl2zToPSL2R] at hsum'
  have h2 : 2 * ((Gamma N).cuspCount * N) = (Nat.totient N * N.dedekindPsi) * N := by
    calc 2 * ((Gamma N).cuspCount * N)
        = 2 * (Gamma N).withCenter.index := by rw [Subgroup.cuspCount_def, hsum']
      _ = N * Nat.totient N * N.dedekindPsi := two_mul_Gamma_withCenter_index hN
      _ = (Nat.totient N * N.dedekindPsi) * N := by ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (by linarith)

/-- Closed genus formula for $X(N)$ at every level $N \ge 3$:
$24(g_{\mathrm{full}}(N) - 1) = (N - 6)\varphi(N)\psi(N)$. -/
theorem twentyFour_mul_gammaGenus_sub_one {N : ℕ} (hN : 3 ≤ N) :
    24 * ((gammaGenus N : ℤ) - 1) = ((N : ℤ) - 6) * Nat.totient N * N.dedekindPsi := by
  have : NeZero N := ⟨by omega⟩
  have h := (Gamma N).twelve_mul_modularCurveGenus_sub_one
  have hidx : 2 * ((Gamma N).withCenter.index : ℤ) =
      (N : ℤ) * Nat.totient N * N.dedekindPsi := by
    exact_mod_cast two_mul_Gamma_withCenter_index hN
  have hcusp : 2 * ((Gamma N).cuspCount : ℤ) = (Nat.totient N : ℤ) * N.dedekindPsi := by
    exact_mod_cast two_mul_cuspCount_Gamma hN
  rw [← gammaGenus_def, orderTwoEllipticCount_Gamma_eq_zero hN,
    orderThreeEllipticCount_Gamma_eq_zero hN] at h
  linear_combination 2 * h + hidx - 6 * hcusp

/-- Evaluation $g_{\mathrm{full}}(3) = 0$. -/
@[simp] theorem gammaGenus_three : gammaGenus 3 = 0 := by
  have h := twentyFour_mul_gammaGenus_sub_one (N := 3) (by decide)
  rw [Nat.dedekindPsi_prime Nat.prime_three, (by decide : Nat.totient 3 = 2)] at h; omega

/-- Evaluation $g_{\mathrm{full}}(4) = 0$. -/
@[simp] theorem gammaGenus_four : gammaGenus 4 = 0 := by
  have h := twentyFour_mul_gammaGenus_sub_one (N := 4) (by decide)
  have hpsi : (4 : ℕ).dedekindPsi = 6 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.dedekindPsi_prime_pow Nat.prime_two (by decide)]
    norm_num
  rw [hpsi, (by decide : Nat.totient 4 = 2)] at h; omega

/-- Evaluation $g_{\mathrm{full}}(5) = 0$. -/
@[simp] theorem gammaGenus_five : gammaGenus 5 = 0 := by
  have h := twentyFour_mul_gammaGenus_sub_one (N := 5) (by decide)
  rw [Nat.dedekindPsi_prime (by decide), (by decide : Nat.totient 5 = 4)] at h; omega

/-- Evaluation $g_{\mathrm{full}}(6) = 1$. -/
@[simp] theorem gammaGenus_six : gammaGenus 6 = 1 := by
  have := twentyFour_mul_gammaGenus_sub_one (N := 6) (by decide); omega

/-- Evaluation $g_{\mathrm{full}}(7) = 3$. -/
@[simp] theorem gammaGenus_seven : gammaGenus 7 = 3 := by
  have h := twentyFour_mul_gammaGenus_sub_one (N := 7) (by decide)
  rw [Nat.dedekindPsi_prime (by decide), (by decide : Nat.totient 7 = 6)] at h; omega

/-- For $1 \le N \le 5$, $X(N)$ has genus $0$. -/
theorem gammaGenus_of_le_five {N : ℕ} [NeZero N] (hN : N ≤ 5) : gammaGenus N = 0 := by
  have := NeZero.pos N
  have hle (h : N ∣ 4) : gammaGenus N = 0 :=
    Nat.eq_zero_of_le_zero
      ((Subgroup.modularCurveGenus_mono (Gamma_le_Gamma_of_dvd h)).trans_eq gammaGenus_four)
  interval_cases N
  exacts [hle (by decide), hle (by decide), gammaGenus_three, gammaGenus_four, gammaGenus_five]

/-- Evaluation $g_{\mathrm{full}}(1) = 0$. -/
@[simp] theorem gammaGenus_one : gammaGenus 1 = 0 := gammaGenus_of_le_five (by decide)

/-- Evaluation $g_{\mathrm{full}}(2) = 0$. -/
@[simp] theorem gammaGenus_two : gammaGenus 2 = 0 := gammaGenus_of_le_five (by decide)

/-- Prime-level genus identity for $X_0(p)$:
$12 g_0(p) + 3\varepsilon_2(\Gamma_0(p)) + 4\varepsilon_3(\Gamma_0(p)) = p + 1$. -/
theorem twelve_mul_gamma0Genus_prime_add {p : ℕ} (hp : p.Prime) :
    12 * gamma0Genus p + 3 * (Gamma0 p).orderTwoEllipticCount +
      4 * (Gamma0 p).orderThreeEllipticCount = p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := (Gamma0 p).twelve_mul_modularCurveGenus_sub_one
  rw [← gamma0Genus_def, Gamma0_withCenter_index, Nat.dedekindPsi_prime hp,
    Subgroup.cuspCount_def, card_cuspOrbit_Gamma0_of_prime] at h
  omega

private theorem mod_twelve_prime_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have hp2 : ¬ (2 ∣ p) := fun h2 ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2; omega
  have hp3 : ¬ (3 ∣ p) := fun h3 ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3; omega
  omega

/-- Piecewise modulo-$12$ genus formula for $X_0(p)$ at any prime $p \ge 5$. -/
theorem gamma0Genus_prime_eq_ite {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    gamma0Genus p =
      if p % 12 = 1 then (p - 13) / 12
      else if p % 12 = 5 then (p - 5) / 12
      else if p % 12 = 7 then (p - 7) / 12
      else (p + 1) / 12 := by
  have hmod12 := mod_twelve_prime_of_five_le hp hp5
  have hp4 : ¬ (4 ∣ p) := by omega
  have hp9 : ¬ (9 ∣ p) := by omega
  have he2 : ((Gamma0 p).orderTwoEllipticCount : ℤ) = if p % 4 = 1 then 2 else 0 := by
    rw [Subgroup.orderTwoEllipticCount_def, card_orderTwoElliptic_Gamma0_eq_prod]
    simp only [hp4, ↓reduceIte, hp.primeFactors, Finset.prod_singleton]
    rw [ZMod.χ₄_nat_mod_four]
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> simp [h]
  have he3 : ((Gamma0 p).orderThreeEllipticCount : ℤ) = if p % 3 = 1 then 2 else 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Subgroup.orderThreeEllipticCount_def, card_orderThreeElliptic_Gamma0_eq_prod]
    simp only [hp9, ↓reduceIte, hp.primeFactors, Finset.prod_singleton]
    rw [legendreSym.mod, show (p : ℤ) % (3 : ℕ) = ↑(p % 3) from (Int.natCast_emod p 3).symm]
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> rw [h] <;> decide
  have hid : (12 : ℤ) * gamma0Genus p + 3 * (Gamma0 p).orderTwoEllipticCount +
      4 * (Gamma0 p).orderThreeEllipticCount = p + 1 := by
    exact_mod_cast twelve_mul_gamma0Genus_prime_add hp
  rcases hmod12 with h12 | h12 | h12 | h12
  · simp only [show p % 4 = 1 by omega, show p % 3 = 1 by omega, ↓reduceIte] at he2 he3
    rw [h12]; norm_num; omega
  · simp only [show p % 4 = 1 by omega, show p % 3 ≠ 1 by omega, ↓reduceIte] at he2 he3
    rw [h12]; norm_num; omega
  · simp only [show p % 4 ≠ 1 by omega, show p % 3 = 1 by omega, ↓reduceIte] at he2 he3
    rw [h12]; norm_num; omega
  · simp only [show p % 4 ≠ 1 by omega, show p % 3 ≠ 1 by omega, ↓reduceIte] at he2 he3
    rw [h12]; norm_num; omega

/-- Complete classification of primes $p$ with $g_0(p) = 0$:
$g_0(p) = 0 \iff p \in \{2, 3, 5, 7, 13\}$. -/
theorem gamma0Genus_prime_eq_zero_iff {p : ℕ} (hp : p.Prime) :
    gamma0Genus p = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  by_cases hp5 : 5 ≤ p
  · have hpw := gamma0Genus_prime_eq_ite hp hp5
    refine ⟨fun hg0 ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;>
      first | omega | (rw [hpw]; norm_num)⟩
    rw [hg0] at hpw
    rcases mod_twelve_prime_of_five_le hp hp5 with h | h | h | h <;>
      (rw [h] at hpw; norm_num at hpw; omega)
  · have hp2 := hp.two_le
    interval_cases p <;> first | exact absurd hp (by decide) | simp

/-- Complete classification of primes $p$ with $g_0(p) = 1$:
$g_0(p) = 1 \iff p \in \{11, 17, 19\}$. -/
theorem gamma0Genus_prime_eq_one_iff {p : ℕ} (hp : p.Prime) :
    gamma0Genus p = 1 ↔ p = 11 ∨ p = 17 ∨ p = 19 := by
  by_cases hp5 : 5 ≤ p
  · have hpw := gamma0Genus_prime_eq_ite hp hp5
    refine ⟨fun hg1 ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> (rw [hpw]; norm_num)⟩
    rw [hg1] at hpw
    rcases mod_twelve_prime_of_five_le hp hp5 with h | h | h | h <;> rw [h] at hpw <;>
      norm_num at hpw
    · obtain rfl : p = 25 := by omega
      exact absurd hp (by decide)
    all_goals omega
  · have hp2 := hp.two_le
    interval_cases p <;> first | exact absurd hp (by decide) | simp

end CongruenceSubgroup

end
