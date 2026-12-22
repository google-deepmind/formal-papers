module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.ParabolicDipole
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Conformal
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Riemann Surface Uniformization and Transitive Conformal Automorphisms

This module formalizes complex-analytic foundations, Möbius biholomorphisms, covering simple
connectivity, base cases and hypothesis-sharpness counterexamples, the Poincaré–Koebe
uniformization theorem (`Complex.poincareKoebe_uniformization`) with its corollaries, and
transitive conformal automorphism groups,

1. **Riemann sphere Möbius biholomorphisms and marked complex tori** (`Complex.mobiusMap`,
   `Complex.riemannSphereMobiusBiholomorph`, `Complex.periodLattice`,
   `Complex.MarkedComplexTorus`): fractional linear transformations on `OnePoint ℂ` bridged to
   `TauCeti`'s complex-analytic `GL (Fin 2) ℂ` action, and marked complex one-tori
   $\mathbb{B}_\tau = \mathbb{C} / (\mathbb{Z} + \mathbb{Z}\tau)$ ($\tau \in \mathbb{H}$).
2. **Covering simple connectivity, Cayley biholomorphism, and model exclusivity**
   (`TopologicalSpace.IsSimplyConnectedSpace`, `Complex.cayleyBiholomorphBallUpperHalfPlane`,
   `Complex.isEmpty_biholomorph_riemannSphere_complex`,
   `Complex.isEmpty_biholomorph_riemannSphere_upperHalfPlane`,
   `Complex.isEmpty_biholomorph_complex_upperHalfPlane`): covering simple connectivity on
   `OnePoint ℂ`, $\mathbb{C}$, $\mathbb{H}$, and the open unit disc, explicit Cayley
   biholomorphism between the unit disc and $\mathbb{H}$, failure on $\mathbb{B}_\tau$ and
   $\mathbb{C} \oplus \mathbb{C}$, and pairwise biholomorphic exclusivity of the three models.
3. **Transitive conformal automorphisms and the Farkas–Kra classification**
   (`Complex.HasTransitiveBiholomorphAut`, `Complex.RiemannSurfaceTransitiveAutClassification`):
   transitivity on `OnePoint ℂ`, $\mathbb{C}$, $\mathbb{H}$, and $\mathbb{B}_\tau$, failure on
   $\mathbb{C} \oplus \mathbb{B}_\tau$, and topological exclusivity `OnePoint ℂ` vs
   $\mathbb{B}_\tau$.
4. **Poincaré–Koebe uniformization theorem and corollaries**
   (`Complex.poincareKoebe_uniformization`, `Complex.compactSpace_iff_biholomorph_riemannSphere`,
   `Complex.noncompact_uniformization_complex_or_upperHalfPlane`,
   `Complex.poincareKoebe_uniformization_ball`,
   `Complex.hasTransitiveBiholomorphAut_of_isSimplyConnectedSpace`,
   `Complex.nonempty_biholomorph_upperHalfPlane_of_noncompact_bounded_holomorphic`): proved via
   Perron's method, harmonic Green's functions, Schwarz alternating dipoles, and the Riemann
   mapping theorem, accompanied by base-case witnesses (`Complex.poincareKoebe_baseCase_unitBall`,
   `Complex.poincareKoebe_baseCase_models`) and sharpness counterexamples
   (`Complex.not_uniformizable_markedComplexTorus`, `Complex.not_uniformizable_sum_complex`).

## Main declarations

- `Complex.mobiusMap`, `Complex.mobiusEquiv`, `Complex.riemannSphereMobiusBiholomorph`,
  `Complex.mobiusHomeomorph`, `Complex.exists_mobius_zero_one_infty_eq`, `Complex.periodLattice`,
  `Complex.MarkedComplexTorus`, `Complex.markedComplexTorusMk`,
  `Complex.markedComplexTorusTranslate`.
- `TopologicalSpace.IsSimplyConnectedSpace`, `Complex.instChartedSpaceUnitBall`,
  `Complex.instIsManifoldUnitBall`, `Complex.cayleyBiholomorphBallUpperHalfPlane`,
  `Complex.isSimplyConnectedSpace_complex`, `Complex.isSimplyConnectedSpace_riemannSphere`,
  `Complex.isSimplyConnectedSpace_unitBall`, `Complex.isSimplyConnectedSpace_upperHalfPlane`,
  `Complex.not_isSimplyConnectedSpace_markedComplexTorus`, `Complex.not_compactSpace_complex`,
  `Complex.not_compactSpace_upperHalfPlane`, `Complex.isEmpty_biholomorph_riemannSphere_complex`,
  `Complex.isEmpty_biholomorph_riemannSphere_upperHalfPlane`,
  `Complex.isEmpty_biholomorph_complex_upperHalfPlane`.
- `Complex.HasTransitiveBiholomorphAut`, `Complex.RiemannSurfaceTransitiveAutClassification`,
  `Complex.hasTransitiveBiholomorphAut_riemannSphere`,
  `Complex.hasTransitiveBiholomorphAut_complex`,
  `Complex.hasTransitiveBiholomorphAut_upperHalfPlane`,
  `Complex.hasTransitiveBiholomorphAut_markedComplexTorus`,
  `Complex.not_hasTransitiveBiholomorphAut_sum_complex_torus`,
  `Complex.isEmpty_homeomorph_riemannSphere_markedComplexTorus`,
  `Complex.isEmpty_biholomorph_riemannSphere_markedComplexTorus`,
  `Complex.not_both_riemannSphere_and_markedComplexTorus_biholomorph`.
- Base cases and sharpness counterexamples: `Complex.poincareKoebe_baseCase_unitBall`,
  `Complex.poincareKoebe_baseCase_models`, `Complex.not_uniformizable_markedComplexTorus`,
  `Complex.not_uniformizable_sum_complex`.
- Poincaré–Koebe uniformization theorem and corollaries:
  `Complex.poincareKoebe_uniformization`,
  `Complex.compactSpace_iff_biholomorph_riemannSphere`,
  `Complex.noncompact_uniformization_complex_or_upperHalfPlane`,
  `Complex.poincareKoebe_uniformization_ball`,
  `Complex.hasTransitiveBiholomorphAut_of_isSimplyConnectedSpace`,
  `Complex.nonempty_biholomorph_upperHalfPlane_of_noncompact_bounded_holomorphic`.
-/

@[expose] public section

namespace Complex

section RiemannSphereAndMarkedTorus

open Filter Function Matrix Metric OnePoint Set Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

/-- Second-countable topology on `OnePoint ℂ` via stereographic equivalence with $S^2$. -/
instance instSecondCountableTopologyOnePointComplex : SecondCountableTopology (OnePoint ℂ) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp)).isInducing.secondCountableTopology

/-- Fractional linear (Möbius) transformation $z \mapsto (a z + b) / (c z + d)$ on
`OnePoint ℂ`. -/
noncomputable def mobiusMap (a b c d : ℂ) (p : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec (if c = 0 then (∞ : OnePoint ℂ) else ((a / c : ℂ) : OnePoint ℂ))
    (fun z : ℂ ↦ if c * z + d = 0 then (∞ : OnePoint ℂ)
      else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ)) p

/-- Definitional unfolding of `mobiusMap`. -/
lemma mobiusMap_def (a b c d : ℂ) (p : OnePoint ℂ) :
    mobiusMap a b c d p =
      OnePoint.rec (if c = 0 then (∞ : OnePoint ℂ) else ((a / c : ℂ) : OnePoint ℂ))
        (fun z : ℂ ↦ if c * z + d = 0 then (∞ : OnePoint ℂ)
          else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ)) p := rfl

/-- Evaluation of `mobiusMap a b c d` at `∞`. -/
@[simp, grind =]
lemma mobiusMap_infty (a b c d : ℂ) :
    mobiusMap a b c d ∞ =
      if c = 0 then (∞ : OnePoint ℂ) else ((a / c : ℂ) : OnePoint ℂ) := rfl

/-- Evaluation of `mobiusMap a b c d` at a finite point `z : ℂ`. -/
@[simp, grind =]
lemma mobiusMap_coe (a b c d z : ℂ) :
    mobiusMap a b c d z = if c * z + d = 0 then (∞ : OnePoint ℂ)
      else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ) := rfl

private noncomputable def mobiusGL {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]]) (by
    rw [Matrix.det_fin_two]; exact hdet)

private lemma mobiusMap_eq_gl_smul {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    mobiusMap a b c d p = (by classical exact mobiusGL hdet • p) := by
  classical
  induction p using OnePoint.rec with
  | infty =>
    rw [mobiusMap_infty, OnePoint.smul_infty_eq_ite]
    simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe z =>
    rw [mobiusMap_coe, OnePoint.smul_some_eq_ite]
    simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- Left-inverse law for nondegenerate Möbius transformations via the adjugate matrix. -/
theorem mobiusMap_inv_left {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    mobiusMap d (-b) (-c) a (mobiusMap a b c d p) = p := by
  classical
  have hdet' : d * a - (-b) * (-c) ≠ 0 := by convert hdet using 1; ring
  rw [mobiusMap_eq_gl_smul hdet, mobiusMap_eq_gl_smul hdet']
  change mobiusGL hdet' • (mobiusGL hdet • p) = p
  rw [← mul_smul]
  have hmul : mobiusGL hdet' * mobiusGL hdet =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (a * d - b * c) hdet) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.scalar_apply] <;> ring
  rw [hmul]
  exact TauCeti.scalar_smul_onePoint_eq_self _ p

/-- Every nondegenerate Möbius transformation ($a d - b c \ne 0$) is $C^n$-holomorphic on
`OnePoint ℂ` (including $n = \omega$). -/
theorem contMDiff_mobiusMap {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (mobiusMap a b c d) := by
  classical
  have heq : mobiusMap a b c d = fun p : OnePoint ℂ ↦ mobiusGL hdet • p :=
    funext (mobiusMap_eq_gl_smul hdet)
  rw [heq]
  exact (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) (mobiusGL hdet)).of_le le_top

/-- Bundled bijection `OnePoint ℂ ≃ OnePoint ℂ` for $a d - b c \ne 0$. -/
noncomputable def mobiusEquiv {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    OnePoint ℂ ≃ OnePoint ℂ where
  toFun := mobiusMap a b c d
  invFun := mobiusMap d (-b) (-c) a
  left_inv := mobiusMap_inv_left hdet
  right_inv p := by
    have hdet' : d * a - (-b) * (-c) ≠ 0 := by convert hdet using 1; ring
    simpa using mobiusMap_inv_left hdet' p

/-- Underlying function of `mobiusEquiv hdet`. -/
lemma mobiusEquiv_def {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    ⇑(mobiusEquiv hdet) = mobiusMap a b c d := rfl

/-- Evaluation of `mobiusEquiv hdet` at `p`. -/
@[simp, grind =]
lemma mobiusEquiv_apply {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    mobiusEquiv hdet p = mobiusMap a b c d p := rfl

/-- Evaluation of the inverse `(mobiusEquiv hdet).symm` at `p`. -/
@[simp, grind =]
lemma mobiusEquiv_symm_apply {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    (mobiusEquiv hdet).symm p = mobiusMap d (-b) (-c) a p := rfl

/-- Bundled biholomorphic automorphism of `OnePoint ℂ` for $a d - b c \ne 0$. -/
noncomputable def riemannSphereMobiusBiholomorph {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ where
  toEquiv := mobiusEquiv hdet
  contMDiff_toFun := contMDiff_mobiusMap hdet ω
  contMDiff_invFun := contMDiff_mobiusMap (by convert hdet using 1; ring) ω

/-- Underlying equivalence of `riemannSphereMobiusBiholomorph hdet`. -/
lemma riemannSphereMobiusBiholomorph_def {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    (riemannSphereMobiusBiholomorph hdet).toEquiv = mobiusEquiv hdet := rfl

/-- Evaluation of `riemannSphereMobiusBiholomorph hdet` at `p`. -/
@[simp, grind =]
lemma riemannSphereMobiusBiholomorph_apply {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (p : OnePoint ℂ) : riemannSphereMobiusBiholomorph hdet p = mobiusMap a b c d p := rfl

/-- Evaluation of the inverse `(riemannSphereMobiusBiholomorph hdet).symm` at `p`. -/
@[simp, grind =]
lemma riemannSphereMobiusBiholomorph_symm_apply {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (p : OnePoint ℂ) :
    (riemannSphereMobiusBiholomorph hdet).symm p = mobiusMap d (-b) (-c) a p := rfl

/-- Bundled homeomorphism `OnePoint ℂ ≃ₜ OnePoint ℂ` for $a d - b c \ne 0$. -/
noncomputable def mobiusHomeomorph {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (riemannSphereMobiusBiholomorph hdet).toHomeomorph

/-- Definitional unfolding of `mobiusHomeomorph hdet` via `riemannSphereMobiusBiholomorph`. -/
lemma mobiusHomeomorph_def {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    mobiusHomeomorph hdet = (riemannSphereMobiusBiholomorph hdet).toHomeomorph := rfl

/-- Evaluation of `mobiusHomeomorph hdet` at `p`. -/
@[simp, grind =]
lemma mobiusHomeomorph_apply {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    mobiusHomeomorph hdet p = mobiusMap a b c d p := rfl

/-- Evaluation of the inverse `(mobiusHomeomorph hdet).symm` at `p`. -/
@[simp, grind =]
lemma mobiusHomeomorph_symm_apply {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    (mobiusHomeomorph hdet).symm p = mobiusMap d (-b) (-c) a p := rfl

/-- Three-point transitivity of Möbius maps sending $(0, 1, \infty)$ to $(q_1, q_2, q_3)$. -/
theorem exists_mobius_zero_one_infty_eq {q₁ q₂ q₃ : OnePoint ℂ}
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      mobiusMap a b c d ((0 : ℂ) : OnePoint ℂ) = q₁ ∧
      mobiusMap a b c d ((1 : ℂ) : OnePoint ℂ) = q₂ ∧
      mobiusMap a b c d ∞ = q₃ := by
  classical
  obtain ⟨g, hg0, hg1, hginf⟩ := OnePoint.exists_smul_zero_one_infty_eq h12 h13 h23
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using g.det_ne_zero
  have hgl : mobiusGL hdet = g := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, hdet, ?_, ?_, ?_⟩
  · rw [mobiusMap_eq_gl_smul hdet]; simpa [hgl] using hg0
  · rw [mobiusMap_eq_gl_smul hdet]; simpa [hgl] using hg1
  · rw [mobiusMap_eq_gl_smul hdet]; simpa [hgl] using hginf

/-- Normalized period lattice $\Lambda_\tau = \mathbb{Z} + \mathbb{Z}\tau \subset \mathbb{C}$ for
$\tau \in \mathbb{H}$. -/
noncomputable def periodLattice (τ : ℍ) : Submodule ℤ ℂ := τ.periodPair.lattice

/-- Definitional unfolding of `periodLattice τ` via `UpperHalfPlane.periodPair`. -/
lemma periodLattice_def (τ : ℍ) : periodLattice τ = τ.periodPair.lattice := rfl

/-- Discrete subspace topology on `periodLattice τ`. -/
instance instDiscreteTopologyPeriodLattice (τ : ℍ) : DiscreteTopology (periodLattice τ) :=
  inferInstanceAs (DiscreteTopology τ.periodPair.lattice)

/-- Full $\mathbb{R}$-rank $\mathbb{Z}$-lattice instance on `periodLattice τ`. -/
instance instIsZLatticePeriodLattice (τ : ℍ) : IsZLattice ℝ (periodLattice τ) :=
  inferInstanceAs (IsZLattice ℝ τ.periodPair.lattice)

/-- Membership in `periodLattice τ` holds iff `z = m + n τ` for integers `m, n : ℤ`. -/
@[simp, grind =]
lemma mem_periodLattice_iff {τ : ℍ} {z : ℂ} :
    z ∈ periodLattice τ ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * (τ : ℂ) = z := by
  rw [periodLattice_def, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  exact ⟨fun ⟨n, m, h⟩ ↦ ⟨m, n, by linear_combination h⟩,
    fun ⟨m, n, h⟩ ↦ ⟨n, m, by linear_combination h⟩⟩

/-- Marked complex one-torus $\mathbb{B}_\tau = \mathbb{C} / \Lambda_\tau$ ($\tau \in \mathbb{H}$),
realized as the `TauCeti` orbit quotient `AddAction.orbitRel.Quotient (periodLattice τ) ℂ`. -/
abbrev MarkedComplexTorus (τ : ℍ) : Type := AddAction.orbitRel.Quotient (periodLattice τ) ℂ

/-- Additive universal covering projection $\pi_\tau : \mathbb{C} \to+ \mathbb{B}_\tau$. -/
noncomputable def markedComplexTorusMk (τ : ℍ) : ℂ →+ MarkedComplexTorus τ :=
  (periodLattice τ).orbitRelQuotientMkHom

/-- Definitional unfolding of `markedComplexTorusMk τ` as the orbit-quotient homomorphism. -/
lemma markedComplexTorusMk_def (τ : ℍ) :
    markedComplexTorusMk τ = (periodLattice τ).orbitRelQuotientMkHom := rfl

/-- Pointwise evaluation of `markedComplexTorusMk τ` as the quotient class `Quotient.mk _ z`. -/
lemma markedComplexTorusMk_apply (τ : ℍ) (z : ℂ) :
    markedComplexTorusMk τ z = Quotient.mk _ z := by
  rw [markedComplexTorusMk_def, (periodLattice τ).coe_orbitRelQuotientMkHom]

/-- Two complex numbers project to the same point of `MarkedComplexTorus τ` iff their difference
lies in `periodLattice τ`. -/
@[simp, grind =]
lemma markedComplexTorusMk_eq_iff {τ : ℍ} {z w : ℂ} :
    markedComplexTorusMk τ z = markedComplexTorusMk τ w ↔ z - w ∈ periodLattice τ := by
  rw [markedComplexTorusMk_def]
  change ⇑(periodLattice τ).orbitRelQuotientMkHom z =
    ⇑(periodLattice τ).orbitRelQuotientMkHom w ↔ _
  rw [(periodLattice τ).coe_orbitRelQuotientMkHom]
  exact (periodLattice τ).orbitRelQuotient_mk_eq_mk_iff

/-- Nontriviality of every marked complex torus $\mathbb{B}_\tau$ ($[1/2] \ne [0]$). -/
instance instNontrivialMarkedComplexTorus (τ : ℍ) : Nontrivial (MarkedComplexTorus τ) := by
  refine ⟨⟨markedComplexTorusMk τ (1 / 2 : ℂ), markedComplexTorusMk τ 0, fun h ↦ ?_⟩⟩
  have hmem : (1 / 2 : ℂ) ∈ τ.periodPair.lattice := by
    simpa [periodLattice_def] using markedComplexTorusMk_eq_iff.mp h
  exact τ.periodPair.ω₂_div_two_notMem_lattice (by simpa using hmem)

/-- The projection $\pi_\tau : \mathbb{C} \to \mathbb{B}_\tau$ is a covering map. -/
theorem isCoveringMap_markedComplexTorusMk (τ : ℍ) :
    IsCoveringMap (markedComplexTorusMk τ) := by
  let _ : DiscreteTopology (periodLattice τ).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (periodLattice τ))
  rw [markedComplexTorusMk_def, (periodLattice τ).coe_orbitRelQuotientMkHom]
  exact
    (AddSubgroup.isAddQuotientCoveringMap_quotientMk (periodLattice τ).toAddSubgroup).isCoveringMap

/-- The projection $\pi_\tau : \mathbb{C} \to \mathbb{B}_\tau$ is an open quotient map. -/
theorem isOpenQuotientMap_markedComplexTorusMk (τ : ℍ) :
    IsOpenQuotientMap (markedComplexTorusMk τ) := by
  rw [markedComplexTorusMk_def, (periodLattice τ).coe_orbitRelQuotientMkHom]
  exact AddAction.isOpenQuotientMap_quotientMk

/-- The projection $\pi_\tau : \mathbb{C} \to \mathbb{B}_\tau$ is $C^n$-holomorphic. -/
theorem contMDiff_markedComplexTorusMk (τ : ℍ) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (markedComplexTorusMk τ) := by
  rw [markedComplexTorusMk_def, (periodLattice τ).coe_orbitRelQuotientMkHom]
  exact (TauCeti.isLocalDiffeomorph_addQuotientMk (G := periodLattice τ) (M := ℂ)
    (I := 𝓘(ℂ)) (n := n)).contMDiff

/-- Complex Lie group translation $[z] \mapsto [z] + a$ on `MarkedComplexTorus τ`. -/
noncomputable def markedComplexTorusTranslate (τ : ℍ) (a : MarkedComplexTorus τ) :
    MarkedComplexTorus τ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ where
  toEquiv := { toFun := (· + a), invFun := (· - a),
               left_inv := (add_sub_cancel_right · a), right_inv := (sub_add_cancel · a) }
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

/-- Underlying equivalence action of `markedComplexTorusTranslate τ a`. -/
lemma markedComplexTorusTranslate_def (τ : ℍ) (a x : MarkedComplexTorus τ) :
    (markedComplexTorusTranslate τ a).toEquiv x = x + a := rfl

/-- Evaluation of `markedComplexTorusTranslate τ a` as right translation `x + a`. -/
@[simp, grind =]
lemma markedComplexTorusTranslate_apply (τ : ℍ) (a x : MarkedComplexTorus τ) :
    markedComplexTorusTranslate τ a x = x + a := rfl

/-- Evaluation of the inverse `(markedComplexTorusTranslate τ a).symm` as `x - a`. -/
@[simp, grind =]
lemma markedComplexTorusTranslate_symm_apply (τ : ℍ) (a x : MarkedComplexTorus τ) :
    (markedComplexTorusTranslate τ a).symm x = x - a := rfl

end RiemannSphereAndMarkedTorus

end Complex

namespace TopologicalSpace

section CoveringSimpleConnectivity

open Filter Function Metric Set Topology

/- Explicit universe variable `u` binds covering total spaces `E : Type u` to `S : Type u`. -/
/-- Covering simple connectivity: $S$ is nonempty, path-connected, and every covering map
$p : E \to S$ from a nonempty path-connected space $E$ in the same universe is a homeomorphism. -/
def IsSimplyConnectedSpace.{u} (S : Type u) [TopologicalSpace S] : Prop :=
  Nonempty S ∧ IsPathConnected (Set.univ : Set S) ∧
    ∀ (E : Type u) [TopologicalSpace E],
      Nonempty E → IsPathConnected (Set.univ : Set E) →
      ∀ p : E → S, IsCoveringMap p → IsHomeomorph p

/- Explicit universe variable `u` matches `IsSimplyConnectedSpace.{u}` on `S : Type u`. -/
/-- Definitional characterization of `IsSimplyConnectedSpace` in terms of nonemptiness,
path-connectedness, and triviality of connected covering maps. -/
@[simp, grind =]
lemma isSimplyConnectedSpace_iff.{u} (S : Type u) [TopologicalSpace S] :
    IsSimplyConnectedSpace S ↔
      Nonempty S ∧ IsPathConnected (Set.univ : Set S) ∧
        ∀ (E : Type u) [TopologicalSpace E],
          Nonempty E → IsPathConnected (Set.univ : Set E) →
          ∀ p : E → S, IsCoveringMap p → IsHomeomorph p := Iff.rfl

/-- Every `SimplyConnectedSpace` satisfies `IsSimplyConnectedSpace` via path-lifting monodromy. -/
theorem isSimplyConnectedSpace_of_simplyConnectedSpace (S : Type*) [TopologicalSpace S]
    [SimplyConnectedSpace S] : IsSimplyConnectedSpace S := by
  refine ⟨inferInstance, pathConnectedSpace_iff_univ.mp inferInstance,
    fun E _ hne hpc p hp ↦ ?_⟩
  have : PathConnectedSpace E := pathConnectedSpace_iff_univ.mpr hpc
  obtain ⟨e₀⟩ := hne
  refine ⟨hp.continuous, hp.isOpenMap, ⟨fun e₁ e₂ heq ↦ ?_, fun s ↦ ?_⟩⟩
  · obtain ⟨γ⟩ := PathConnectedSpace.joined e₁ e₂
    let δ : Path (p e₁) (p e₁) :=
      { toContinuousMap := ⟨p ∘ γ, hp.continuous.comp γ.continuous⟩
        source' := by simp
        target' := (congrArg p γ.target).trans heq.symm }
    have hq_eq : Path.Homotopic.Quotient.mk δ = Path.Homotopic.Quotient.refl (p e₁) :=
      (Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic δ _)).trans
        (Path.Homotopic.Quotient.mk_refl (p e₁))
    have hmono := congrArg (fun q ↦ hp.monodromy q ⟨e₁, rfl⟩) hq_eq
    rw [IsCoveringMap.monodromy_refl] at hmono
    have huniq : γ.toContinuousMap = hp.liftPath δ.toContinuousMap e₁ (by simp [δ]) :=
      (hp.eq_liftPath_iff' _).mpr ⟨rfl, γ.source⟩
    have htarget : (hp.monodromy (Path.Homotopic.Quotient.mk δ) ⟨e₁, rfl⟩).val = e₂ := by
      change hp.liftPath δ.toContinuousMap e₁ _ 1 = e₂
      rw [← huniq, Path.coe_toContinuousMap, γ.target]
    exact (congrArg Subtype.val hmono).symm.trans htarget
  · obtain ⟨γ⟩ := PathConnectedSpace.joined (p e₀) s
    refine ⟨hp.liftPath γ.toContinuousMap e₀ γ.source 1, ?_⟩
    exact (congrFun (hp.liftPath_lifts γ.toContinuousMap e₀ γ.source) 1).trans γ.target

/- Explicit universe variable `u` ties `{S T : Type u}` across `S ≃ₜ T`. -/
/-- Homeomorphism invariance of `IsSimplyConnectedSpace` within a common universe. -/
theorem isSimplyConnectedSpace_of_homeomorph.{u} {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] (e : S ≃ₜ T) (hS : IsSimplyConnectedSpace S) :
    IsSimplyConnectedSpace T := by
  refine ⟨hS.1.map e, ?_, fun E _ hne hpc p hp ↦ ?_⟩
  · rw [← Set.image_univ_of_surjective e.surjective]; exact hS.2.1.image e.continuous
  · have hp' : IsCoveringMap (e.symm ∘ p) := fun s ↦ by
      have hev := (hp (e s)).homeomorph_comp e.symm
      have hpre : (⇑e.symm ∘ p) ⁻¹' {s} = p ⁻¹' {e s} := by
        ext z; simp [Homeomorph.symm_apply_eq]
      rw [e.symm_apply_apply] at hev; exact hpre ▸ hev
    have hp_eq : p = e ∘ (e.symm ∘ p) := by ext x; simp
    rw [hp_eq]; exact e.isHomeomorph.comp (hS.2.2 E hne hpc (e.symm ∘ p) hp')

end CoveringSimpleConnectivity

end TopologicalSpace

namespace Complex

section UniformizationFoundations

open Filter Function Metric OnePoint Set Topology TopologicalSpace
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

/-- Single-chart complex manifold structure on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
noncomputable instance instChartedSpaceUnitBall : ChartedSpace ℂ (Metric.ball (0 : ℂ) 1) :=
  letI : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace

/-- Complex-analytic manifold structure on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
instance instIsManifoldUnitBall : IsManifold 𝓘(ℂ) ω (Metric.ball (0 : ℂ) 1) :=
  letI : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isManifold_singleton

private lemma one_sub_ne_zero_of_mem_unitBall (w : Metric.ball (0 : ℂ) 1) :
    (1 : ℂ) - w.val ≠ 0 := by
  intro h
  have hw1 : w.val = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  rw [hw1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- For $w \in B(0, 1)$, the Cayley image $i (1 + w) / (1 - w)$ lies in the upper half-plane. -/
theorem cayley_toUpperHalfPlane_im_pos (w : Metric.ball (0 : ℂ) 1) :
    0 < (Complex.I * (1 + w.val) / (1 - w.val)).im := by
  have hden : (1 : ℂ) - w.val ≠ 0 := one_sub_ne_zero_of_mem_unitBall w
  have hnorm : Complex.normSq w.val < 1 := by
    have hlt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg w.val]
  have him : (Complex.I * (1 + w.val) / (1 - w.val)).im =
      (1 - Complex.normSq w.val) / Complex.normSq (1 - w.val) := by
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.normSq_apply]
    ring
  rw [him]
  exact div_pos (sub_pos.mpr hnorm) (Complex.normSq_pos.mpr hden)

private lemma upperHalfPlane_add_I_ne_zero (z : ℍ) : (z : ℂ) + Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im, UpperHalfPlane.coe_im] at him
  linarith [z.im_pos]

/-- For $z \in \mathbb{H}$, the inverse Cayley image $(z - i) / (z + i)$ lies in $B(0, 1)$. -/
theorem cayley_toUnitBall_mem (z : ℍ) :
    ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_div]
  have hden : 0 < ‖(z : ℂ) + Complex.I‖ := norm_pos_iff.mpr (upperHalfPlane_add_I_ne_zero z)
  rw [div_lt_one hden, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.I_re, sub_zero, add_zero, Complex.sub_im,
    Complex.add_im, Complex.I_im, UpperHalfPlane.coe_im]
  nlinarith [z.im_pos]

/-- Explicit Cayley biholomorphism $w \mapsto i (1 + w) / (1 - w)$ from the open unit disc
`Metric.ball (0 : ℂ) 1` onto the upper half-plane $\mathbb{H}$, with inverse
$z \mapsto (z - i) / (z + i)$. -/
noncomputable def cayleyBiholomorphBallUpperHalfPlane :
    (Metric.ball (0 : ℂ) 1) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toEquiv :=
    { toFun w := ⟨Complex.I * (1 + w.val) / (1 - w.val), cayley_toUpperHalfPlane_im_pos w⟩
      invFun z := ⟨((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I), cayley_toUnitBall_mem z⟩
      left_inv w := by
        ext
        have h1 : (1 : ℂ) - w.val ≠ 0 := one_sub_ne_zero_of_mem_unitBall w
        have h2 : Complex.I * (1 + w.val) / (1 - w.val) + Complex.I ≠ 0 :=
          upperHalfPlane_add_I_ne_zero ⟨_, cayley_toUpperHalfPlane_im_pos w⟩
        have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        field_simp [h1, h2, hI]
        ring
      right_inv z := by
        ext
        have h1 : (z : ℂ) + Complex.I ≠ 0 := upperHalfPlane_add_I_ne_zero z
        have h2 : (1 : ℂ) - ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) ≠ 0 :=
          one_sub_ne_zero_of_mem_unitBall ⟨_, cayley_toUnitBall_mem z⟩
        field_simp [h1, h2]
        ring }
  contMDiff_toFun := by
    have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
    have hval : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) :=
      contMDiff_isOpenEmbedding Metric.isOpen_ball.isOpenEmbedding_subtypeVal
    refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe (fun w ↦ ?_)
    have han : AnalyticAt ℂ (fun u : ℂ ↦ Complex.I * (1 + u) / (1 - u)) w.val :=
      (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.sub analyticAt_id) (one_sub_ne_zero_of_mem_unitBall w)
    exact (han.contDiffAt (n := ω)).contMDiffAt.comp w (hval w)
  contMDiff_invFun := by
    have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
    refine ContMDiff.of_comp_isOpenEmbedding Metric.isOpen_ball.isOpenEmbedding_subtypeVal
      (fun z ↦ ?_)
    have han : AnalyticAt ℂ (fun u : ℂ ↦ (u - Complex.I) / (u + Complex.I)) (z : ℂ) :=
      (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
        (upperHalfPlane_add_I_ne_zero z)
    exact (han.contDiffAt (n := ω)).contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)

/-- Underlying equivalence formula for `cayleyBiholomorphBallUpperHalfPlane`. -/
lemma cayleyBiholomorphBallUpperHalfPlane_def (w : Metric.ball (0 : ℂ) 1) :
    ((cayleyBiholomorphBallUpperHalfPlane).toEquiv w : ℂ) =
      Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)) := rfl

/-- Evaluation of `cayleyBiholomorphBallUpperHalfPlane` as $w \mapsto i (1 + w) / (1 - w)$. -/
@[simp, grind =]
lemma cayleyBiholomorphBallUpperHalfPlane_apply (w : Metric.ball (0 : ℂ) 1) :
    (cayleyBiholomorphBallUpperHalfPlane w : ℂ) =
      Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)) := rfl

/-- Evaluation of the inverse `cayleyBiholomorphBallUpperHalfPlane.symm` as
$z \mapsto (z - i) / (z + i)$. -/
@[simp, grind =]
lemma cayleyBiholomorphBallUpperHalfPlane_symm_apply (z : ℍ) :
    (cayleyBiholomorphBallUpperHalfPlane.symm z : ℂ) =
      ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) := rfl

/-- Positive `[Nontrivial]` witness: $\mathbb{C}$ satisfies `IsSimplyConnectedSpace`. -/
theorem isSimplyConnectedSpace_complex : IsSimplyConnectedSpace ℂ :=
  isSimplyConnectedSpace_of_simplyConnectedSpace ℂ

/-- Simple connectivity of `OnePoint ℂ` via stereographic homeomorphism with $S^2$. -/
theorem isSimplyConnectedSpace_riemannSphere : IsSimplyConnectedSpace (OnePoint ℂ) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact isSimplyConnectedSpace_of_homeomorph
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).symm
    (isSimplyConnectedSpace_of_simplyConnectedSpace _)

/-- Simple connectivity of the open unit disc `Metric.ball (0 : ℂ) 1` via convexity. -/
theorem isSimplyConnectedSpace_unitBall : IsSimplyConnectedSpace (Metric.ball (0 : ℂ) 1) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  exact isSimplyConnectedSpace_of_simplyConnectedSpace (Metric.ball (0 : ℂ) 1)

/-- Simple connectivity of the upper half-plane $\mathbb{H}$ via the Cayley biholomorphism. -/
theorem isSimplyConnectedSpace_upperHalfPlane : IsSimplyConnectedSpace ℍ :=
  isSimplyConnectedSpace_of_homeomorph cayleyBiholomorphBallUpperHalfPlane.toHomeomorph
    isSimplyConnectedSpace_unitBall

/-- Negative `[Nontrivial]` witness: no marked torus $\mathbb{B}_\tau$ is simply connected. -/
theorem not_isSimplyConnectedSpace_markedComplexTorus (τ : ℍ) :
    ¬ IsSimplyConnectedSpace (MarkedComplexTorus τ) := by
  rintro ⟨_, _, hcov⟩
  have hhom := hcov ℂ ⟨0⟩ isPathConnected_univ (markedComplexTorusMk τ)
    (isCoveringMap_markedComplexTorusMk τ)
  have heq : markedComplexTorusMk τ 0 = markedComplexTorusMk τ 1 := by
    rw [markedComplexTorusMk_eq_iff, mem_periodLattice_iff]; exact ⟨-1, 0, by ring⟩
  exact zero_ne_one (hhom.bijective.1 heq)

/-- The complex plane $\mathbb{C}$ is not compact. -/
theorem not_compactSpace_complex : ¬ CompactSpace ℂ :=
  not_compactSpace_iff.mpr inferInstance

/-- The upper half-plane $\mathbb{H}$ is not compact. -/
theorem not_compactSpace_upperHalfPlane : ¬ CompactSpace ℍ := by
  intro h
  have him : IsCompact (Set.range (fun τ : ℍ ↦ τ.im)) :=
    isCompact_range (Complex.continuous_im.comp UpperHalfPlane.continuous_coe)
  obtain ⟨M, hM⟩ := him.isBounded.subset_closedBall (0 : ℝ)
  have hpos : 0 < max M 0 + 1 := by positivity
  let τ₀ : ℍ := ⟨((max M 0 + 1 : ℝ) : ℂ) * Complex.I, by simp [hpos]⟩
  have hmem : τ₀.im ∈ closedBall (0 : ℝ) M := hM ⟨τ₀, rfl⟩
  simp only [mem_closedBall, Real.dist_eq, sub_zero, τ₀, UpperHalfPlane.im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
    abs_of_pos hpos] at hmem
  linarith [le_max_left M 0]

/-- No biholomorphism exists between `OnePoint ℂ` and `ℂ`. -/
theorem isEmpty_biholomorph_riemannSphere_complex :
    IsEmpty (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) :=
  ⟨fun e ↦ not_compactSpace_complex e.toHomeomorph.compactSpace⟩

/-- No biholomorphism exists between `OnePoint ℂ` and `ℍ`. -/
theorem isEmpty_biholomorph_riemannSphere_upperHalfPlane :
    IsEmpty (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) :=
  ⟨fun e ↦ not_compactSpace_upperHalfPlane e.toHomeomorph.compactSpace⟩

/-- No biholomorphism exists between `ℂ` and `ℍ` (Cayley transform and Liouville's theorem). -/
theorem isEmpty_biholomorph_complex_upperHalfPlane :
    IsEmpty (ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) := ⟨fun e ↦ by
  have hf_mdiff : MDiff e :=
    (e.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
  have hden : ∀ z : ℂ, (e z : ℂ) + Complex.I ≠ 0 :=
    fun z ↦ upperHalfPlane_add_I_ne_zero (e z)
  let g : ℂ → ℂ := fun z ↦ ((e z : ℂ) - Complex.I) / ((e z : ℂ) + Complex.I)
  have hfz_diff : Differentiable ℂ (fun z : ℂ ↦ (e z : ℂ)) := fun z ↦
    mdifferentiableAt_iff_differentiableAt.mp
      ((UpperHalfPlane.mdifferentiable_coe (e z)).comp z (hf_mdiff z))
  have hg_diff : Differentiable ℂ g :=
    (hfz_diff.sub (differentiable_const _)).div (hfz_diff.add (differentiable_const _)) hden
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    exact cayley_toUnitBall_mem (e z)
  have h01 : g 0 = g 1 := hg_diff.apply_eq_apply_of_bounded hg_bdd 0 1
  have he01 : (e 0 : ℂ) = (e 1 : ℂ) := by
    dsimp only [g] at h01
    rw [div_eq_div_iff (hden 0) (hden 1)] at h01
    have hlin : 2 * Complex.I * ((e 0 : ℂ) - (e 1 : ℂ)) = 0 := by linear_combination h01
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  exact zero_ne_one (e.injective (UpperHalfPlane.ext he01))⟩

/-- A complex manifold $S$ *has a transitive biholomorphic automorphism group* if for every
$x, y \in S$ there exists $\Phi : S \simeq_m^\omega S$ with $\Phi(x) = y$. -/
def HasTransitiveBiholomorphAut (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] : Prop :=
  ∀ x y : S, ∃ Φ : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S, Φ x = y

/-- Definitional characterization of `HasTransitiveBiholomorphAut`. -/
@[simp, grind =]
lemma hasTransitiveBiholomorphAut_iff (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] :
    HasTransitiveBiholomorphAut S ↔
      ∀ x y : S, ∃ Φ : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S, Φ x = y := Iff.rfl

/-- Transfer of `HasTransitiveBiholomorphAut` across any biholomorphism $S \simeq_m^\omega T$. -/
theorem hasTransitiveBiholomorphAut_of_biholomorph {S T : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T] [ChartedSpace ℂ T]
    (e : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ T) (hS : HasTransitiveBiholomorphAut S) :
    HasTransitiveBiholomorphAut T := by
  intro x y
  obtain ⟨Φ, hΦ⟩ := hS (e.symm x) (e.symm y)
  exact ⟨(e.symm.trans Φ).trans e, by simp [hΦ]⟩

/-- Positive `[Nontrivial]` witness: Möbius biholomorphisms act transitively on `OnePoint ℂ`. -/
theorem hasTransitiveBiholomorphAut_riemannSphere : HasTransitiveBiholomorphAut (OnePoint ℂ) := by
  classical
  intro x y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℂ) x y
  exact ⟨Diffeomorph.constSmul 𝓘(ℂ) ω g, by simp⟩

/-- Positive `[Nontrivial]` witness: translations act transitively by biholomorphisms on `ℂ`. -/
theorem hasTransitiveBiholomorphAut_complex : HasTransitiveBiholomorphAut ℂ := by
  intro x y
  refine ⟨{ toEquiv := Equiv.addRight (y - x)
            contMDiff_toFun := contMDiff_id.add contMDiff_const
            contMDiff_invFun := contMDiff_id.sub contMDiff_const }, ?_⟩
  change x + (y - x) = y; ring

/-- Positive `[Nontrivial]` witness: real affine biholomorphisms $z \mapsto a z + b$ ($a > 0$,
$b \in \mathbb{R}$) act transitively on the upper half-plane $\mathbb{H}$. -/
theorem hasTransitiveBiholomorphAut_upperHalfPlane : HasTransitiveBiholomorphAut ℍ := by
  intro x y
  let a : ℝ := y.im / x.im
  let b : ℝ := y.re - a * x.re
  have ha : 0 < a := div_pos y.im_pos x.im_pos
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let toFun : ℍ → ℍ := fun z ↦
    ⟨(a : ℂ) * (z : ℂ) + (b : ℂ), by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, UpperHalfPlane.coe_im]
      exact mul_pos ha z.im_pos⟩
  let invFun : ℍ → ℍ := fun w ↦
    ⟨((a⁻¹ : ℝ) : ℂ) * (w : ℂ) + ((-(a⁻¹ * b) : ℝ) : ℂ), by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, UpperHalfPlane.coe_im]
      exact mul_pos (inv_pos.mpr ha) w.im_pos⟩
  refine ⟨{ toEquiv :=
              { toFun := toFun
                invFun := invFun
                left_inv z := by
                  ext
                  simp only [toFun, invFun, Complex.ofReal_neg, Complex.ofReal_mul,
                    Complex.ofReal_inv]
                  field_simp [ha_ne]
                  ring
                right_inv w := by
                  ext
                  simp only [toFun, invFun, Complex.ofReal_neg, Complex.ofReal_mul,
                    Complex.ofReal_inv]
                  field_simp [ha_ne]
                  ring }
            contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
              ((contMDiff_const.mul UpperHalfPlane.contMDiff_coe).add contMDiff_const)
            contMDiff_invFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
              ((contMDiff_const.mul UpperHalfPlane.contMDiff_coe).add contMDiff_const) }, ?_⟩
  change toFun x = y
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simp only [toFun, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, UpperHalfPlane.coe_re, b]
    ring
  · simp only [toFun, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im, a]
    exact div_mul_cancel₀ y.im x.im_pos.ne'

/-- Positive `[Nontrivial]` witness: translations act transitively on $\mathbb{B}_\tau$. -/
theorem hasTransitiveBiholomorphAut_markedComplexTorus (τ : ℍ) :
    HasTransitiveBiholomorphAut (MarkedComplexTorus τ) :=
  fun x y ↦ ⟨markedComplexTorusTranslate τ (y - x), by
    rw [markedComplexTorusTranslate_apply]; abel⟩

/-- Negative `[Nontrivial]` witness: $\mathbb{C} \oplus \mathbb{B}_\tau$ fails
`HasTransitiveBiholomorphAut` by compactness vs non-compactness of connected components. -/
theorem not_hasTransitiveBiholomorphAut_sum_complex_torus (τ : ℍ) :
    ¬ HasTransitiveBiholomorphAut (ℂ ⊕ MarkedComplexTorus τ) := by
  intro htr
  obtain ⟨Φ, hΦ⟩ := htr (Sum.inl 0) (Sum.inr 0)
  let inlRange := Set.range (Sum.inl : ℂ → ℂ ⊕ MarkedComplexTorus τ)
  let inrRange := Set.range (Sum.inr : MarkedComplexTorus τ → ℂ ⊕ MarkedComplexTorus τ)
  have hcomp_torus : IsCompact inrRange := isCompact_range continuous_inr
  have hcompl_inl : inlRangeᶜ = inrRange := by ext x; cases x <;> simp [inlRange, inrRange]
  have hcompl_inr : inrRangeᶜ = inlRange := by ext x; cases x <;> simp [inlRange, inrRange]
  have hclosed_inl : IsClosed inlRange :=
    isOpen_compl_iff.mp (hcompl_inl ▸ IsOpenEmbedding.inr.isOpen_range)
  have hclopen_inr : IsClopen inrRange :=
    ⟨isOpen_compl_iff.mp (hcompl_inr ▸ IsOpenEmbedding.inl.isOpen_range),
      IsOpenEmbedding.inr.isOpen_range⟩
  have hconn_img : IsConnected (Φ '' inlRange) := by
    rw [show inlRange = Sum.inl '' Set.univ from Set.image_univ.symm]
    exact ((isConnected_univ (α := ℂ)).image _ continuous_inl.continuousOn).image _
      Φ.continuous.continuousOn
  have hsub : Φ '' inlRange ⊆ inrRange :=
    hconn_img.isPreconnected.subset_isClopen hclopen_inr
      ⟨Φ (Sum.inl 0), ⟨Sum.inl 0, ⟨0, rfl⟩, rfl⟩, hΦ ▸ ⟨0, rfl⟩⟩
  have hcomp_img : IsCompact (Φ '' inlRange) :=
    hcomp_torus.of_isClosed_subset (Φ.toHomeomorph.isClosed_image.mpr hclosed_inl) hsub
  have hcomp_inl : IsCompact inlRange := by
    simpa [Set.preimage_image_eq _ Φ.injective] using hcomp_img.image Φ.symm.continuous
  exact not_compactSpace_complex
    ⟨IsOpenEmbedding.inl.isInducing.isCompact_iff.mpr (by simpa [inlRange] using hcomp_inl)⟩

/-- **Farkas–Kra Transitive Conformal Automorphism Classification**: every compact connected
Hausdorff second-countable Riemann surface with transitive biholomorphic automorphism group is
biholomorphic either to `OnePoint ℂ` or to `MarkedComplexTorus τ` for some $\tau \in \mathbb{H}$.
-/
def RiemannSurfaceTransitiveAutClassification : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S] [SecondCountableTopology S],
    HasTransitiveBiholomorphAut S →
      Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
      ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ)

/-- Definitional characterization of `RiemannSurfaceTransitiveAutClassification`. -/
@[simp, grind =]
lemma riemannSurfaceTransitiveAutClassification_iff :
    RiemannSurfaceTransitiveAutClassification ↔
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
        [CompactSpace S] [ConnectedSpace S] [T2Space S] [SecondCountableTopology S],
        HasTransitiveBiholomorphAut S →
          Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
          ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) :=
  Iff.rfl

/-- `OnePoint ℂ` is never homeomorphic to any marked complex torus `MarkedComplexTorus τ`. -/
theorem isEmpty_homeomorph_riemannSphere_markedComplexTorus (τ : ℍ) :
    IsEmpty (OnePoint ℂ ≃ₜ MarkedComplexTorus τ) :=
  ⟨fun e ↦ not_isSimplyConnectedSpace_markedComplexTorus τ
    (isSimplyConnectedSpace_of_homeomorph e isSimplyConnectedSpace_riemannSphere)⟩

/-- `OnePoint ℂ` is never biholomorphic to any marked complex torus `MarkedComplexTorus τ`. -/
theorem isEmpty_biholomorph_riemannSphere_markedComplexTorus (τ : ℍ) :
    IsEmpty (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) :=
  ⟨fun e ↦ (isEmpty_homeomorph_riemannSphere_markedComplexTorus τ).false e.toHomeomorph⟩

/-- Mutual exclusivity of the two branches in `RiemannSurfaceTransitiveAutClassification`. -/
theorem not_both_riemannSphere_and_markedComplexTorus_biholomorph (S : Type*) [TopologicalSpace S]
    [ChartedSpace ℂ S] (τ : ℍ) :
    ¬ (Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∧
        Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ)) :=
  fun ⟨⟨e₁⟩, ⟨e₂⟩⟩ ↦
    (isEmpty_biholomorph_riemannSphere_markedComplexTorus τ).false (e₁.symm.trans e₂)

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

/-- Base case (under standard Lean axioms) of Poincaré–Koebe uniformization: the open unit disc
`Metric.ball (0 : ℂ) 1` is covering-simply-connected and explicitly biholomorphic to
$\mathbb{H}$ via the Cayley map. -/
theorem poincareKoebe_baseCase_unitBall :
    IsSimplyConnectedSpace (Metric.ball (0 : ℂ) 1) ∧
    Nonempty ((Metric.ball (0 : ℂ) 1) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) :=
  ⟨isSimplyConnectedSpace_unitBall, ⟨cayleyBiholomorphBallUpperHalfPlane⟩⟩

/-- Base case (under standard Lean axioms) of Poincaré–Koebe uniformization: all three canonical
models
(`OnePoint ℂ`, $\mathbb{C}$, and $\mathbb{H}$) unconditionally satisfy `IsSimplyConnectedSpace`
and the uniformization conclusion. -/
theorem poincareKoebe_baseCase_models :
    (IsSimplyConnectedSpace (OnePoint ℂ) ∧
      (Nonempty (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       Nonempty (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
       Nonempty (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ))) ∧
    (IsSimplyConnectedSpace ℂ ∧
      (Nonempty (ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       Nonempty (ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
       Nonempty (ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ))) ∧
    (IsSimplyConnectedSpace ℍ ∧
      (Nonempty (ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       Nonempty (ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
       Nonempty (ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ))) :=
  ⟨⟨isSimplyConnectedSpace_riemannSphere, Or.inl ⟨Diffeomorph.refl _ _ _⟩⟩,
   ⟨isSimplyConnectedSpace_complex, Or.inr (Or.inl ⟨Diffeomorph.refl _ _ _⟩)⟩,
   ⟨isSimplyConnectedSpace_upperHalfPlane, Or.inr (Or.inr ⟨Diffeomorph.refl _ _ _⟩)⟩⟩

/-- Sharpness (under standard Lean axioms) counterexample (dropping simple connectivity): for every
$\tau \in \mathbb{H}$, the compact connected genus-$1$ Riemann surface `MarkedComplexTorus τ` is
not biholomorphic to `OnePoint ℂ`, $\mathbb{C}$, or $\mathbb{H}$. -/
theorem not_uniformizable_markedComplexTorus (τ : ℍ) :
    ¬ (Nonempty (MarkedComplexTorus τ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       Nonempty (MarkedComplexTorus τ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
       Nonempty (MarkedComplexTorus τ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) := by
  rintro (h | h | h)
  · obtain ⟨e⟩ := h
    exact not_isSimplyConnectedSpace_markedComplexTorus τ
      (isSimplyConnectedSpace_of_homeomorph e.symm.toHomeomorph
        isSimplyConnectedSpace_riemannSphere)
  · obtain ⟨e⟩ := h
    exact not_isSimplyConnectedSpace_markedComplexTorus τ
      (isSimplyConnectedSpace_of_homeomorph e.symm.toHomeomorph isSimplyConnectedSpace_complex)
  · obtain ⟨e⟩ := h
    exact not_isSimplyConnectedSpace_markedComplexTorus τ
      (isSimplyConnectedSpace_of_homeomorph e.symm.toHomeomorph
        isSimplyConnectedSpace_upperHalfPlane)

private lemma not_isSimplyConnectedSpace_sum_complex : ¬ IsSimplyConnectedSpace (ℂ ⊕ ℂ) := by
  rintro ⟨_, hpc, _⟩
  let inlRange : Set (ℂ ⊕ ℂ) := Set.range Sum.inl
  let inrRange : Set (ℂ ⊕ ℂ) := Set.range Sum.inr
  have hcompl : inlRangeᶜ = inrRange := by ext x; cases x <;> simp [inlRange, inrRange]
  have hclopen : IsClopen inlRange :=
    ⟨isOpen_compl_iff.mp (hcompl ▸ IsOpenEmbedding.inr.isOpen_range),
      IsOpenEmbedding.inl.isOpen_range⟩
  have hsub : (Set.univ : Set (ℂ ⊕ ℂ)) ⊆ inlRange :=
    hpc.isConnected.isPreconnected.subset_isClopen hclopen ⟨Sum.inl 0, trivial, ⟨0, rfl⟩⟩
  obtain ⟨z, hz⟩ := hsub (Set.mem_univ (Sum.inr (0 : ℂ)))
  exact Sum.inl_ne_inr hz

/-- Sharpness (under standard Lean axioms) counterexample (dropping connectedness): the disconnected
Hausdorff
second-countable Riemann surface $\mathbb{C} \oplus \mathbb{C}$ is not biholomorphic to
`OnePoint ℂ`, $\mathbb{C}$, or $\mathbb{H}$. -/
theorem not_uniformizable_sum_complex :
    ¬ (Nonempty ((ℂ ⊕ ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       Nonempty ((ℂ ⊕ ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
       Nonempty ((ℂ ⊕ ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) := by
  rintro (h | h | h)
  · obtain ⟨e⟩ := h
    exact not_isSimplyConnectedSpace_sum_complex
      (isSimplyConnectedSpace_of_homeomorph e.symm.toHomeomorph
        isSimplyConnectedSpace_riemannSphere)
  · obtain ⟨e⟩ := h
    exact not_isSimplyConnectedSpace_sum_complex
      (isSimplyConnectedSpace_of_homeomorph e.symm.toHomeomorph isSimplyConnectedSpace_complex)
  · obtain ⟨e⟩ := h
    exact not_isSimplyConnectedSpace_sum_complex
      (isSimplyConnectedSpace_of_homeomorph e.symm.toHomeomorph
        isSimplyConnectedSpace_upperHalfPlane)

end UniformizationFoundations

section PoincareKoebeUniformization

open Filter Function Metric OnePoint Set Topology TopologicalSpace
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

private lemma simplyConnectedSpace_of_isSimplyConnectedSpace
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    (hsc : IsSimplyConnectedSpace S) : SimplyConnectedSpace S := by
  obtain ⟨x₀⟩ := hsc.1
  have : LocallyPathConnectedSpace S :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_univ.mpr hsc.2.1
  have : TauCeti.SemilocallySimplyConnectedSpace S :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) S
  have hcov : IsCoveringMap (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
    TauCeti.UniversalCover.isCoveringMap x₀
  have hhom : IsHomeomorph (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
    hsc.2.2 (TauCeti.UniversalCover x₀) inferInstance
      (pathConnectedSpace_iff_univ.mp inferInstance) _ hcov
  exact (IsHomeomorph.homeomorph _ hhom).symm.toHomotopyEquiv.simplyConnectedSpace

private lemma isOpenMap_of_injective_mdifferentiable
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : Function.Injective f) :
    IsOpenMap f := by
  refine TauCeti.RiemannSurface.isOpenMap_of_forall_not_eventuallyConst hf fun x hconst ↦ ?_
  have : Nonempty Y := ⟨f x⟩
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
  have hc' : ∀ᶠ y in 𝓝 x, f y = f x := by
    have hfx : f x = c := hc.self_of_nhds
    exact hc.mono fun y hy ↦ hy.trans hfx.symm
  have hsrc : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have htgt : chartAt ℂ x x ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hsrc
  have hev : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      z ∈ (chartAt ℂ x).target ∧ f ((chartAt ℂ x).symm z) = f x := by
    have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), z ∈ (chartAt ℂ x).target :=
      (chartAt ℂ x).open_target.mem_nhds htgt
    have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), f ((chartAt ℂ x).symm z) = f x :=
      ((chartAt ℂ x).continuousAt_symm htgt).eventually
        (by
          rw [(chartAt ℂ x).left_inv hsrc]
          exact hc' : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), f y = f x)
    exact h1.and h2
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let w : ℂ := chartAt ℂ x x + (r / 2 : ℝ)
  have hw_dist : dist w (chartAt ℂ x x) < r := by
    rw [dist_eq_norm, show w - chartAt ℂ x x = ((r / 2 : ℝ) : ℂ) by simp [w],
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨hwt, hfw⟩ := hr hw_dist
  have hw_ne : w ≠ chartAt ℂ x x := by
    intro heq
    have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
    have : r / 2 = 0 := by exact_mod_cast h0
    linarith
  have hsymm_eq : (chartAt ℂ x).symm w = x := hinj hfw
  have h1 : w = chartAt ℂ x x := by
    rw [← (chartAt ℂ x).right_inv hwt, hsymm_eq]
  exact hw_ne h1

private noncomputable def biholomorph_of_bijective_mdifferentiable
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hbij : Function.Bijective f) :
    X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y where
  toEquiv := Equiv.ofBijective f hbij
  contMDiff_toFun := by
    have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    exact hf.contMDiff
  contMDiff_invFun := by
    have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    let e := Equiv.ofBijective f hbij
    have hinv_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
      intro y
      let x := e.symm y
      have hfx : f x = y := e.apply_symm_apply y
      let c := chartAt ℂ x
      let c' := chartAt ℂ y
      let U : Set ℂ := c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source)
      have hUo : IsOpen U :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target
          (c'.open_source.preimage hf.continuous)
      have hzxU : c x ∈ U := ⟨c.map_source (mem_chart_source ℂ x), by
        rw [mem_preimage, mem_preimage, c.left_inv (mem_chart_source ℂ x), hfx]
        exact mem_chart_source ℂ y⟩
      let g : ℂ → ℂ := c' ∘ f ∘ c.symm
      have hg_diff : DifferentiableOn ℂ g U := by
        intro z hz
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm z :=
          mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz.1
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (c.symm z) := hf (c.symm z)
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' (f (c.symm z)) :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hz.2
        have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := h3.comp z (h2.comp z h1)
        exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt
      have hg_inj : InjOn g U := by
        intro z₁ hz₁ z₂ hz₂ heq
        have h1 : f (c.symm z₁) = f (c.symm z₂) := c'.injOn hz₁.2 hz₂.2 heq
        have h2 : c.symm z₁ = c.symm z₂ := hbij.1 h1
        exact c.symm.injOn hz₁.1 hz₂.1 h2
      have hV_open : IsOpen (g '' U) :=
        TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo hg_diff hg_inj
      have hcy_mem : c' y ∈ g '' U := ⟨c x, hzxU, by
        simp only [g, Function.comp_apply, c.left_inv (mem_chart_source ℂ x), hfx]⟩
      have hinv_diff : DifferentiableAt ℂ (Function.invFunOn g U) (c' y) :=
        (hg_diff.invFunOn hUo hg_inj).differentiableAt (hV_open.mem_nhds hcy_mem)
      have hlocal_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (c.symm ∘ Function.invFunOn g U ∘ c') y := by
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' y :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ y) (mem_chart_source ℂ y)
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn g U) (c' y) :=
          mdifferentiableAt_iff_differentiableAt.mpr hinv_diff
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (Function.invFunOn g U (c' y)) := by
          have hinv_cy : Function.invFunOn g U (c' y) = c x := by
            have hgx : g (c x) = c' y := by
              simp only [g, Function.comp_apply, c.left_inv (mem_chart_source ℂ x), hfx]
            rw [← hgx]
            exact hg_inj.leftInvOn_invFunOn hzxU
          rw [hinv_cy]
          exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hzxU.1
        exact h3.comp y (h2.comp y h1)
      refine hlocal_mdiff.congr_of_eventuallyEq ?_
      have hW_open : IsOpen (c'.source ∩ c' ⁻¹' (g '' U)) :=
        c'.continuousOn.isOpen_inter_preimage c'.open_source hV_open
      have hyW : y ∈ c'.source ∩ c' ⁻¹' (g '' U) := ⟨mem_chart_source ℂ y, hcy_mem⟩
      filter_upwards [hW_open.mem_nhds hyW] with w ⟨hw_src, z, hzU, hgz⟩
      have hfw : f (c.symm z) = w := c'.injOn hzU.2 hw_src hgz
      have hsymm_w : e.symm w = c.symm z :=
        hbij.1 ((e.apply_symm_apply w).trans hfw.symm)
      simp only [Function.comp_apply, ← hgz, hg_inj.leftInvOn_invFunOn hzU, hsymm_w]
    exact hinv_mdiff.contMDiff

/-- **Poincaré–Koebe Uniformization Theorem** (Poincaré 1907; Koebe 1907): every
covering-simply-connected Hausdorff second-countable $1$-dimensional complex-analytic manifold $S$
is biholomorphic to `OnePoint ℂ`, `ℂ`, or `ℍ`. -/
theorem poincareKoebe_uniformization
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] [SecondCountableTopology S] (hsc : IsSimplyConnectedSpace S) :
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) := by
  cases ‹SecondCountableTopology S›
  have : SimplyConnectedSpace S := simplyConnectedSpace_of_isSimplyConnectedSpace S hsc
  have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  obtain ⟨F, hF_mdiff, hF_inj⟩ :=
    Complex.Uniformization.exists_injective_mdifferentiable_onePoint (S := S)
  by_cases hsurj : Function.Surjective F
  · exact Or.inl ⟨biholomorph_of_bijective_mdifferentiable hF_mdiff ⟨hF_inj, hsurj⟩⟩
  · simp only [Function.Surjective, not_forall, not_exists] at hsurj
    obtain ⟨a, ha⟩ := hsurj
    obtain ⟨φ, hφa⟩ :
        ∃ φ : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ, φ a = (∞ : OnePoint ℂ) := by
      induction a using OnePoint.rec with
      | infty =>
        refine ⟨riemannSphereMobiusBiholomorph (a := 1) (b := 0) (c := 0) (d := 1)
          (by norm_num), ?_⟩
        simp [riemannSphereMobiusBiholomorph_apply, mobiusMap_infty]
      | coe a₀ =>
        refine ⟨riemannSphereMobiusBiholomorph (a := 0) (b := 1) (c := 1) (d := -a₀)
          (by norm_num), ?_⟩
        simp [riemannSphereMobiusBiholomorph_apply, mobiusMap_coe]
    let F₁ : S → OnePoint ℂ := φ ∘ F
    have hF₁_ne : ∀ x : S, F₁ x ≠ (∞ : OnePoint ℂ) := fun x hx ↦
      ha x (φ.injective (hx.trans hφa.symm))
    have hF₁_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F₁ := fun x ↦
      ((φ.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero (F x)).comp
        x (hF_mdiff x)
    let G : S → ℂ := OnePoint.affineChart ∘ F₁
    have hG_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := fun x ↦
      ((OnePoint.mdifferentiableAt_iff_of_ne_infty (hF₁_ne x)).mp (hF₁_mdiff x)).2
    have hG_inj : Function.Injective G := fun x₁ x₂ h ↦ by
      obtain ⟨z₁, hz₁⟩ := OnePoint.ne_infty_iff_exists.mp (hF₁_ne x₁)
      obtain ⟨z₂, hz₂⟩ := OnePoint.ne_infty_iff_exists.mp (hF₁_ne x₂)
      have hz : z₁ = z₂ := by
        simpa [G, Function.comp_apply, ← hz₁, ← hz₂, OnePoint.affineChart_coe] using h
      exact hF_inj (φ.injective
        (hz₁.symm.trans ((congrArg ((↑) : ℂ → OnePoint ℂ) hz).trans hz₂)))
    let Ω : Set ℂ := Set.range G
    have hG_open : IsOpenMap G := isOpenMap_of_injective_mdifferentiable hG_mdiff hG_inj
    have hΩo : IsOpen Ω := hG_open.isOpen_range
    by_cases hΩ : Ω = Set.univ
    · exact Or.inr (Or.inl ⟨biholomorph_of_bijective_mdifferentiable hG_mdiff
        ⟨hG_inj, Set.range_eq_univ.mp hΩ⟩⟩)
    · have hG_emb : IsOpenEmbedding G :=
        .of_continuous_injective_isOpenMap hG_mdiff.continuous hG_inj hG_open
      have hΩsc : IsSimplyConnected Ω :=
        hG_emb.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
      obtain ⟨e, he_src, he_tgt, he_diff, -, -, -⟩ :=
        TauCeti.riemannMapping_openPartialHomeomorph hΩo hΩsc hΩ
      let H : S → Metric.ball (0 : ℂ) 1 :=
        fun x ↦ ⟨e (G x), he_tgt ▸ e.map_source (he_src ▸ mem_range_self x)⟩
      have hH_val_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ H) := fun x ↦ by
        have he_at : DifferentiableAt ℂ e (G x) :=
          he_diff.differentiableAt (hΩo.mem_nhds (mem_range_self x))
        exact (mdifferentiableAt_iff_differentiableAt.mpr he_at).comp x (hG_mdiff x)
      have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
      have hH_contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H :=
        ContMDiff.of_comp_isOpenEmbedding Metric.isOpen_ball.isOpenEmbedding_subtypeVal
          hH_val_mdiff.contMDiff
      have hH_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H :=
        (hH_contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      have hH_bij : Function.Bijective H := by
        refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
        · have hval : e (G x₁) = e (G x₂) := congrArg Subtype.val h
          exact hG_inj (e.injOn (he_src ▸ mem_range_self x₁)
            (he_src ▸ mem_range_self x₂) hval)
        · have hmem : e.symm w ∈ Ω := he_src ▸ e.map_target (he_tgt ▸ hw)
          obtain ⟨x, hx⟩ := hmem
          refine ⟨x, Subtype.ext ?_⟩
          change e (G x) = w
          rw [hx, e.right_inv (he_tgt ▸ hw)]
      exact Or.inr (Or.inr
        ⟨(biholomorph_of_bijective_mdifferentiable hH_mdiff hH_bij).trans
          cayleyBiholomorphBallUpperHalfPlane⟩)

/-- A covering-simply-connected Hausdorff second-countable Riemann surface $S$ is compact iff it is
biholomorphic to `OnePoint ℂ`. -/
theorem compactSpace_iff_biholomorph_riemannSphere
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] [SecondCountableTopology S] (hsc : IsSimplyConnectedSpace S) :
    CompactSpace S ↔ Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  refine ⟨fun _ ↦ ?_, fun ⟨e⟩ ↦ e.symm.toHomeomorph.compactSpace⟩
  rcases poincareKoebe_uniformization S hsc with h1 | h2 | h3
  · exact h1
  · obtain ⟨e⟩ := h2; exact (not_compactSpace_complex e.toHomeomorph.compactSpace).elim
  · obtain ⟨e⟩ := h3; exact (not_compactSpace_upperHalfPlane e.toHomeomorph.compactSpace).elim

/-- Every noncompact covering-simply-connected Hausdorff second-countable Riemann surface $S$ is
biholomorphic to either $\mathbb{C}$ or $\mathbb{H}$. -/
theorem noncompact_uniformization_complex_or_upperHalfPlane
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] [SecondCountableTopology S] (hsc : IsSimplyConnectedSpace S)
    (hnc : ¬ CompactSpace S) :
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) := by
  rcases poincareKoebe_uniformization S hsc with h1 | h2 | h3
  · obtain ⟨e⟩ := h1; exact (hnc e.symm.toHomeomorph.compactSpace).elim
  · exact Or.inl h2
  · exact Or.inr h3

/-- Disc form of Poincaré–Koebe uniformization: every covering-simply-connected Hausdorff
second-countable Riemann surface $S$ is biholomorphic to `OnePoint ℂ`, $\mathbb{C}$, or the open
unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem poincareKoebe_uniformization_ball
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] [SecondCountableTopology S] (hsc : IsSimplyConnectedSpace S) :
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Metric.ball (0 : ℂ) 1)) := by
  rcases poincareKoebe_uniformization S hsc with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · obtain ⟨e⟩ := h3
    exact Or.inr (Or.inr ⟨e.trans cayleyBiholomorphBallUpperHalfPlane.symm⟩)

/-- Every covering-simply-connected Hausdorff second-countable Riemann surface $S$ has a transitive
biholomorphic automorphism group. -/
theorem hasTransitiveBiholomorphAut_of_isSimplyConnectedSpace
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] [SecondCountableTopology S] (hsc : IsSimplyConnectedSpace S) :
    HasTransitiveBiholomorphAut S := by
  rcases poincareKoebe_uniformization S hsc with h1 | h2 | h3
  · obtain ⟨e⟩ := h1
    exact hasTransitiveBiholomorphAut_of_biholomorph e.symm
      hasTransitiveBiholomorphAut_riemannSphere
  · obtain ⟨e⟩ := h2
    exact hasTransitiveBiholomorphAut_of_biholomorph e.symm
      hasTransitiveBiholomorphAut_complex
  · obtain ⟨e⟩ := h3
    exact hasTransitiveBiholomorphAut_of_biholomorph e.symm
      hasTransitiveBiholomorphAut_upperHalfPlane

/-- Hyperbolic uniformization criterion: any noncompact covering-simply-connected Hausdorff
second-countable Riemann surface $S$ admitting a nonconstant bounded holomorphic function
$f : S \to \mathbb{C}$ is biholomorphic to $\mathbb{H}$. -/
theorem nonempty_biholomorph_upperHalfPlane_of_noncompact_bounded_holomorphic
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] [SecondCountableTopology S] (hsc : IsSimplyConnectedSpace S)
    (hnc : ¬ CompactSpace S)
    (f : S → ℂ) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hbdd : Bornology.IsBounded (Set.range f))
    (hnonconst : ∃ x y : S, f x ≠ f y) :
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) := by
  rcases noncompact_uniformization_complex_or_upperHalfPlane S hsc hnc with hC | hH
  · obtain ⟨e⟩ := hC
    exfalso
    have he_mdiff : MDiff e.symm :=
      (e.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
    have hg_diff : Differentiable ℂ (f ∘ e.symm) := fun z ↦
      mdifferentiableAt_iff_differentiableAt.mp ((hf (e.symm z)).comp z (he_mdiff z))
    have hg_bdd : Bornology.IsBounded (Set.range (f ∘ e.symm)) :=
      hbdd.subset (Set.range_comp_subset_range e.symm f)
    obtain ⟨x, y, hxy⟩ := hnonconst
    have heq := hg_diff.apply_eq_apply_of_bounded hg_bdd (e x) (e y)
    simp only [Function.comp_apply, e.symm_apply_apply] at heq
    exact hxy heq
  · exact hH

end PoincareKoebeUniformization

end Complex
