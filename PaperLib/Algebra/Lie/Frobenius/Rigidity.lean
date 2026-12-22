module

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.Frobenius.Deformation
public import PaperLib.Algebra.Lie.Frobenius.Eigenspace
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Whitehead
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Topological Index Semicontinuity, Spectral Constancy, and Infinitesimal / Formal Rigidity

This module completes the deformation and rigidity theory of Frobenius Lie algebras:
1. Topological openness of bounded-index and Frobenius loci and joint upper semicontinuity of
   functional index on finite-dimensional normed spaces.
2. Constancy of the rational spectrum (characteristic polynomial, eigenvalues, and eigenspace
   dimensions) of the principal element across continuous families of saturated Frobenius
   subalgebras of `sl n ℂ`.
3. Infinitesimal rigidity `H²(L, L) = 0`, its dual-number (`DualNumber R = TrivSqZeroExt R R`)
   first-order deformation characterization, formal power-series rigidity over `R⟦X⟧`, and
   `[Nontrivial R]` positive/negative rigidity witnesses.

## Main declarations

* **Topological openness and upper semicontinuity**: `LieAlgebra.continuousBilinToLinear`,
  `LieAlgebra.ContinuousLieBracket`, `LieAlgebra.exists_open_nhds_functionalIndex_le`,
  `LieAlgebra.isOpen_setOf_functionalIndex_le`, `LieAlgebra.upperSemicontinuous_functionalIndex`,
  `LieAlgebra.exists_open_nhds_index_le`, `LieAlgebra.isOpen_setOf_index_le`,
  `LieAlgebra.upperSemicontinuous_index`, `LieAlgebra.isOpen_setOf_isFrobenius`.
* **Spectral constancy under continuous deformation**:
  `LieAlgebra.charpoly_ad_principalElement_eq_of_continuousFrame`,
  `LieAlgebra.finrank_principalEigenspace_eq_of_continuousFrame`,
  `LieAlgebra.hasEigenvalue_ad_principalElement_iff_of_continuousFrame`.
* **Infinitesimal rigidity and dual-number deformations**: `LieAlgebra.IsInfinitesimallyRigid`,
  `LieAlgebra.isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero`,
  `LieAlgebra.isInfinitesimallyRigid_iff_twoCocycle_eq_range_d₁₂`,
  `LieAlgebra.isInfinitesimallyRigid_of_isKilling`, `LieAlgebra.dualNumberTensorEquiv`,
  `LieAlgebra.dualNumberBracket`, `LieAlgebra.isLieBracket_dualNumberBracket_iff`,
  `LieAlgebra.dualNumberAuto`, `LieAlgebra.dualNumberAuto_preserves_bracket_iff`,
  `LieAlgebra.dualNumberLieEquiv`,
  `LieAlgebra.exists_dualNumberLieEquiv_of_isInfinitesimallyRigid`.
* **Formal power-series rigidity and witnesses**: `FormalSeriesModule.seriesComp`,
  `FormalSeriesModule.seriesId`, `FormalSeriesModule.seriesInv`,
  `FormalSeriesModule.seriesLinearEquiv`,
  `LieAlgebra.exists_lieEquiv_trivialFormalSeries_of_isInfinitesimallyRigid`,
  `LieAlgebra.isInfinitesimallyRigid_ofLieBracket_zero_self`,
  `LieAlgebra.isInfinitesimallyRigid_affineLine`,
  `LieAlgebra.not_isInfinitesimallyRigid_of_isLieAbelian`,
  `LieAlgebra.not_isInfinitesimallyRigid_ofLieBracket_zero_prod`.
-/

@[expose] public section

open scoped Matrix PowerSeries TensorProduct DualNumber Topology
open Module (Dual Basis finrank)
open LinearMap (BilinForm)

/-! ### Part 1: Topological Openness and Upper Semicontinuity of Index -/

namespace LieAlgebra
section TopologicalSemicontinuity
variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Forget continuity to view a continuous bilinear map `V →L[𝕜] V →L[𝕜] V` as an algebraic
bilinear map `V →ₗ[𝕜] V →ₗ[𝕜] V`. -/
def continuousBilinToLinear (μ : V →L[𝕜] V →L[𝕜] V) : V →ₗ[𝕜] V →ₗ[𝕜] V :=
  (ContinuousLinearMap.coeLM 𝕜).comp μ.toLinearMap

/-- Definitional unfolding of `LieAlgebra.continuousBilinToLinear`. -/
theorem continuousBilinToLinear_def (μ : V →L[𝕜] V →L[𝕜] V) :
    continuousBilinToLinear μ = (ContinuousLinearMap.coeLM 𝕜).comp μ.toLinearMap := rfl

@[simp, grind =] theorem continuousBilinToLinear_apply (μ : V →L[𝕜] V →L[𝕜] V) (x y : V) :
    continuousBilinToLinear μ x y = μ x y := rfl

variable (𝕜 V) in
/-- The topological space of continuous Lie brackets on a normed space `V` over `𝕜`, equipped with
the subspace topology inherited from `V →L[𝕜] V →L[𝕜] V`. -/
abbrev ContinuousLieBracket : Type _ :=
  {μ : V →L[𝕜] V →L[𝕜] V // IsLieBracket (continuousBilinToLinear μ)}

private theorem continuous_eval_bilin_pair (x y : V) :
    Continuous fun p : (V →L[𝕜] V →L[𝕜] V) × StrongDual 𝕜 V ↦ p.2 (p.1 x y) := by
  have hev : Continuous fun μ : V →L[𝕜] V →L[𝕜] V ↦ μ x y :=
    ((ContinuousLinearMap.apply 𝕜 V y).comp
      (ContinuousLinearMap.apply 𝕜 (V →L[𝕜] V) x)).continuous
  exact (isBoundedBilinearMap_apply (𝕜 := 𝕜) (E := V) (F := 𝕜)).continuous.comp
    (continuous_snd.prodMk (hev.comp continuous_fst))

private theorem continuous_matrix_det_general {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (M : X → Matrix ι ι R) (hM : ∀ i j, Continuous fun x ↦ M x i j) :
    Continuous fun x ↦ (M x).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum _ fun σ _ ↦
    continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hM (σ i) i)

private theorem upperSemicontinuous_nat_of_isOpen_le {X : Type*} [TopologicalSpace X] {g : X → ℕ}
    (hg : ∀ r : ℕ, IsOpen {x : X | g x ≤ r}) : UpperSemicontinuous g := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  rintro (_ | r)
  · convert isOpen_empty
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero (g x) hx
  · have heq : g ⁻¹' Set.Iio (r + 1) = {x : X | g x ≤ r} := Set.ext fun _ ↦ Nat.lt_succ_iff
    rw [heq]; exact hg r

variable [FiniteDimensional 𝕜 V]

/-- **Joint upper semicontinuity (explicit neighborhood form)**: around every continuous Lie
bracket `μ₀` and continuous functional `F₀`, there is an open neighborhood `U` in
`(V →L[𝕜] V →L[𝕜] V) × StrongDual 𝕜 V` on which
`functionalIndex (pullDual hμ F) ≤ functionalIndex (pullDual hμ₀ F₀)` for every Lie bracket `μ`. -/
theorem exists_open_nhds_functionalIndex_le {μ₀ : V →L[𝕜] V →L[𝕜] V}
    (hμ₀ : IsLieBracket (continuousBilinToLinear μ₀)) (F₀ : StrongDual 𝕜 V) :
    ∃ U : Set ((V →L[𝕜] V →L[𝕜] V) × StrongDual 𝕜 V),
      IsOpen U ∧ (μ₀, F₀) ∈ U ∧
      ∀ (μ : V →L[𝕜] V →L[𝕜] V) (F : StrongDual 𝕜 V), (μ, F) ∈ U →
        ∀ hμ : IsLieBracket (continuousBilinToLinear μ),
          functionalIndex (OfLieBracket.pullDual hμ F.toLinearMap) ≤
            functionalIndex (OfLieBracket.pullDual hμ₀ F₀.toLinearMap) := by
  obtain ⟨m, _, x₀, y₀, _, _, _, hdim, hxy, hxx, hyy⟩ :=
    exists_darboux_decomposition (OfLieBracket.pullDual hμ₀ F₀.toLinearMap)
  let w : Fin m ⊕ Fin m → V := Sum.elim (fun i ↦ (x₀ i).toVal) (fun i ↦ (y₀ i).toVal)
  let Φ : (V →L[𝕜] V →L[𝕜] V) × StrongDual 𝕜 V → 𝕜 :=
    fun p ↦ (Matrix.of fun a b ↦ p.2 (p.1 (w a) (w b))).det
  have hΦ_cont : Continuous Φ :=
    continuous_matrix_det_general _ fun a b ↦ continuous_eval_bilin_pair (w a) (w b)
  have hΦ_zero : Φ (μ₀, F₀) = 1 := by
    have hmat : (Matrix.of fun a b ↦ F₀ (μ₀ (w a) (w b))) =
        Matrix.of fun a b ↦ (OfLieBracket.pullDual hμ₀ F₀.toLinearMap).kirillovForm
          (Sum.elim x₀ y₀ a) (Sum.elim x₀ y₀ b) := by ext (i | i) (j | j) <;> simp [w]
    change (Matrix.of fun a b ↦ F₀ (μ₀ (w a) (w b))).det = 1
    rw [hmat]
    exact det_sumElim_eq_one_of_darboux
      (OfLieBracket.pullDual hμ₀ F₀.toLinearMap).isAlt_kirillovForm x₀ y₀
      (fun i j ↦ by rw [Dual.kirillovForm_apply]; exact hxy i j)
      (fun i j ↦ by rw [Dual.kirillovForm_apply]; exact hxx i j)
      (fun i j ↦ by rw [Dual.kirillovForm_apply]; exact hyy i j)
  refine ⟨Φ ⁻¹' {0}ᶜ, isOpen_ne.preimage hΦ_cont, by simp [hΦ_zero], fun μ F hmem hμ ↦ ?_⟩
  have hdet : (Matrix.of fun a b ↦ F (μ (w a) (w b))).det ≠ 0 := hmem
  have hcard := card_add_functionalIndex_le_of_isUnit_gram_det
    (OfLieBracket.pullDual hμ F.toLinearMap) (OfLieBracket.ofVal ∘ w)
    (by simpa [OfLieBracket.kirillovForm_pullDual_apply] using hdet.isUnit)
  rw [Fintype.card_sum, Fintype.card_fin, OfLieBracket.finrank_eq] at hcard
  rw [OfLieBracket.finrank_eq] at hdim
  omega

/-- **Openness of bounded functional-index sublevel sets**: for every `r : ℕ`, the set of pairs
`(μ, F)` with `functionalIndex ≤ r` is open in `ContinuousLieBracket 𝕜 V × StrongDual 𝕜 V`. -/
theorem isOpen_setOf_functionalIndex_le (r : ℕ) :
    IsOpen {p : ContinuousLieBracket 𝕜 V × StrongDual 𝕜 V |
      functionalIndex (OfLieBracket.pullDual p.1.property p.2.toLinearMap) ≤ r} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨μ₀, F₀⟩ hle
  obtain ⟨U, hU_open, hU_mem, hU_le⟩ := exists_open_nhds_functionalIndex_le μ₀.property F₀
  refine ⟨(fun p : ContinuousLieBracket 𝕜 V × StrongDual 𝕜 V ↦ (p.1.val, p.2)) ⁻¹' U,
    fun p hp ↦ (hU_le p.1.val p.2 hp p.1.property).trans hle,
    hU_open.preimage (continuous_subtypeVal.prodMap continuous_id), hU_mem⟩

/-- **Joint upper semicontinuity of functional index**:
`(μ, F) ↦ functionalIndex (pullDual μ.2 F)` is upper semicontinuous on
`ContinuousLieBracket 𝕜 V × StrongDual 𝕜 V`. -/
theorem upperSemicontinuous_functionalIndex :
    UpperSemicontinuous (fun p : ContinuousLieBracket 𝕜 V × StrongDual 𝕜 V ↦
      functionalIndex (OfLieBracket.pullDual p.1.property p.2.toLinearMap)) :=
  upperSemicontinuous_nat_of_isOpen_le isOpen_setOf_functionalIndex_le

section CompleteField
variable [CompleteSpace 𝕜]

/-- **Upper semicontinuity of index (explicit neighborhood form)**: over a complete normed field
`𝕜`, around every continuous Lie bracket `μ₀` there is an open neighborhood
`U ⊆ V →L[𝕜] V →L[𝕜] V` on which every Lie bracket `μ` satisfies
`index 𝕜 (OfLieBracket hμ) ≤ index 𝕜 (OfLieBracket hμ₀)`. -/
theorem exists_open_nhds_index_le {μ₀ : V →L[𝕜] V →L[𝕜] V}
    (hμ₀ : IsLieBracket (continuousBilinToLinear μ₀)) :
    ∃ U : Set (V →L[𝕜] V →L[𝕜] V), IsOpen U ∧ μ₀ ∈ U ∧
      ∀ (μ : V →L[𝕜] V →L[𝕜] V), μ ∈ U →
        ∀ hμ : IsLieBracket (continuousBilinToLinear μ),
          index 𝕜 (OfLieBracket hμ) ≤ index 𝕜 (OfLieBracket hμ₀) := by
  obtain ⟨F₀, hF₀⟩ := exists_functionalIndex_eq_index (K := 𝕜) (L := OfLieBracket hμ₀)
  let F : StrongDual 𝕜 V :=
    (F₀.comp (OfLieBracket.linearEquiv hμ₀).symm.toLinearMap).toContinuousLinearMap
  have hF_pull : OfLieBracket.pullDual hμ₀ F.toLinearMap = F₀ := by
    ext x; simp [F]
  obtain ⟨U, hU_open, hU_mem, hU_le⟩ := exists_open_nhds_functionalIndex_le hμ₀ F
  refine ⟨(fun μ ↦ (μ, F)) ⁻¹' U, hU_open.preimage (continuous_id.prodMk continuous_const),
    hU_mem, fun μ hmem hμ ↦ ?_⟩
  exact (index_le_functionalIndex _).trans
    ((hU_le μ F hmem hμ).trans (by rw [hF_pull, hF₀]))

/-- **Topological openness of bounded-index loci**: for every `r : ℕ`,
`{μ | index 𝕜 (OfLieBracket μ.2) ≤ r}` is open in `ContinuousLieBracket 𝕜 V`. -/
theorem isOpen_setOf_index_le (r : ℕ) :
    IsOpen {μ : ContinuousLieBracket 𝕜 V | index 𝕜 (OfLieBracket μ.property) ≤ r} := by
  rw [isOpen_iff_forall_mem_open]
  intro μ₀ hle
  obtain ⟨U, hU_open, hU_mem, hU_le⟩ := exists_open_nhds_index_le μ₀.property
  refine ⟨Subtype.val ⁻¹' U, fun μ hμ ↦ (hU_le μ.val hμ μ.property).trans hle,
    hU_open.preimage continuous_subtypeVal, hU_mem⟩

/-- **Topological upper semicontinuity of the Lie algebra index**:
`μ ↦ index 𝕜 (OfLieBracket μ.2)` is upper semicontinuous on `ContinuousLieBracket 𝕜 V`. -/
theorem upperSemicontinuous_index :
    UpperSemicontinuous (fun μ : ContinuousLieBracket 𝕜 V ↦ index 𝕜 (OfLieBracket μ.property)) :=
  upperSemicontinuous_nat_of_isOpen_le isOpen_setOf_index_le

/-- **Topological openness of the Frobenius locus**: over a complete normed field `𝕜`, the locus of
Frobenius Lie brackets is open in `ContinuousLieBracket 𝕜 V`. -/
theorem isOpen_setOf_isFrobenius :
    IsOpen {μ : ContinuousLieBracket 𝕜 V | IsFrobenius 𝕜 (OfLieBracket μ.property)} := by
  convert isOpen_setOf_index_le (𝕜 := 𝕜) (V := V) 0 using 1
  ext μ; simp only [Set.mem_ofPred_eq, Nat.le_zero, isFrobenius_iff_index_eq_zero]

end CompleteField
end TopologicalSemicontinuity

/-! ### Part 2: Constancy of the Rational Spectrum under Continuous Deformation -/

section DeformationConstancy
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem continuousOn_coeff_prod_poly_gen {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (S : Finset ι) (P : ι → X → Polynomial ℂ)
    (hP : ∀ i ∈ S, ∀ k : ℕ, ContinuousOn (fun t ↦ (P i t).coeff k) s) :
    ∀ k : ℕ, ContinuousOn (fun t ↦ (∏ i ∈ S, P i t).coeff k) s := by
  classical
  induction S using Finset.induction_on with
  | empty => intro k; simp only [Finset.prod_empty]; exact continuousOn_const
  | insert a S ha ih =>
    intro k; simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    exact continuousOn_finsetSum _ fun p _ ↦ (hP a (Finset.mem_insert_self a S) p.1).mul
      (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) p.2)

private theorem continuousOn_charpoly_coeff_gen {X m : Type*} [TopologicalSpace X] [Fintype m]
    [DecidableEq m] {s : Set X} (A : X → Matrix m m ℂ)
    (hA : ∀ i j : m, ContinuousOn (fun t ↦ A t i j) s) (k : ℕ) :
    ContinuousOn (fun t ↦ (A t).charpoly.coeff k) s := by
  have heq : (fun t ↦ (A t).charpoly.coeff k) = fun t ↦ ∑ σ : Equiv.Perm m,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : m, Matrix.charmatrix (A t) (σ i) i).coeff k := by
    ext t; rw [Matrix.charpoly, Matrix.det_apply]
    change Polynomial.lcoeff ℂ k _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign σ • ∏ i : m, Matrix.charmatrix (A t) (σ i) i).coeff k = _
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul]
  have hC (a b : m) (r : ℕ) : ContinuousOn (fun t ↦ (Polynomial.C (A t a b)).coeff r) s := by
    cases r with
    | zero => simpa using hA a b
    | succ r => simp only [Polynomial.coeff_C_succ]; exact continuousOn_const
  rw [heq]; refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul <|
    continuousOn_coeff_prod_poly_gen Finset.univ _ (fun i _ r ↦ ?_) k
  by_cases hσ : σ i = i
  · convert (continuousOn_const (c := (Polynomial.X : Polynomial ℂ).coeff r)).sub
      (hC (σ i) i r) using 1
    ext t; simp [Matrix.charmatrix_apply_eq, hσ]
  · convert (hC (σ i) i r).neg using 1
    ext t; simp [Matrix.charmatrix_apply_ne _ _ _ hσ]

private theorem continuousOn_matrix_det_gen {X m : Type*} [TopologicalSpace X] [Fintype m]
    [DecidableEq m] {s : Set X} (M : X → Matrix m m ℂ)
    (hM : ∀ i j : m, ContinuousOn (fun t ↦ M t i j) s) :
    ContinuousOn (fun t ↦ (M t).det) s := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuousOn_finsetSum _ fun σ _ ↦
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ ↦ hM (σ i) i)

private theorem continuousOn_matrix_inv_entry_gen {X m : Type*} [TopologicalSpace X] [Fintype m]
    [DecidableEq m] {s : Set X} (M : X → Matrix m m ℂ)
    (hM : ∀ i j : m, ContinuousOn (fun t ↦ M t i j) s)
    (hdet : ∀ t ∈ s, (M t).det ≠ 0) (i j : m) : ContinuousOn (fun t ↦ (M t)⁻¹ i j) s := by
  have hadj : ContinuousOn (fun t ↦ (M t).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]; refine continuousOn_matrix_det_gen _ fun a b ↦ ?_
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne haj]; exact hM a b
  refine (((continuousOn_matrix_det_gen M hM).inv₀ hdet).mul hadj).congr fun t ht ↦ ?_
  rw [Matrix.nonsing_inv_apply (M t) (isUnit_iff_ne_zero.mpr (hdet t ht))]; simp [smul_eq_mul]

private theorem continuous_sl_linearMap {n : Type*} [Fintype n] [DecidableEq n] {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] (φ : SpecialLinear.sl n ℂ →ₗ[ℂ] E) : Continuous φ := by
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective
    (SpecialLinear.sl n ℂ).toSubmodule.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hcomp : (φ : SpecialLinear.sl n ℂ → E) = (φ.comp q) ∘ Subtype.val := by
    ext x; exact (congrArg φ (LinearMap.congr_fun hq x)).symm
  rw [hcomp]
  exact (LinearMap.continuous_of_finiteDimensional (φ.comp q)).comp continuous_subtypeVal

private theorem continuous_sl_bracket {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun p : SpecialLinear.sl n ℂ × SpecialLinear.sl n ℂ ↦ ⁅p.1, p.2⁆ := by
  rw [continuous_induced_rng]
  exact (continuous_mul.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)).sub
    (continuous_mul.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
      (continuous_subtypeVal.comp continuous_fst)))

private theorem eq_of_continuous_connected_rat {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    {g : T → ℝ} (hg : Continuous g) (hrat : ∀ t : T, g t ∈ Set.range (Rat.cast : ℚ → ℝ))
    (t₁ t₂ : T) : g t₁ = g t₂ := by
  have hlt {a b : T} (h : g a < g b) : False := by
    obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn h
    obtain ⟨t, rfl⟩ := (isConnected_range hg).isPreconnected.ordConnected.out
      ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨h1.le, h2.le⟩
    obtain ⟨q, hq⟩ := hrat t; exact hr ⟨q, hq⟩
  by_contra hne; exact (lt_or_gt_of_ne hne).elim hlt hlt

private theorem repr_eq_inv_mulVec_of_proj {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    {g : LieSubalgebra ℂ (SpecialLinear.sl n ℂ)} (bt : Basis (Fin d) ℂ g)
    (π : SpecialLinear.sl n ℂ →ₗ[ℂ] (Fin d → ℂ))
    (hdet : (Matrix.of fun i j ↦ π (bt j : SpecialLinear.sl n ℂ) i).det ≠ 0) (v : g) (l : Fin d) :
    bt.repr v l = ∑ r : Fin d,
      (Matrix.of fun i j ↦ π (bt j : SpecialLinear.sl n ℂ) i)⁻¹ l r * π v.val r := by
  let L : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ π (bt j : SpecialLinear.sl n ℂ) i
  have hmulVec : L.mulVec (fun r ↦ bt.repr v r) = π v.val := by
    ext r
    have hv1 : v.val = ∑ j : Fin d, bt.repr v j • (bt j : SpecialLinear.sl n ℂ) := by
      have h := congrArg (g.toSubmodule.subtype) (bt.sum_repr v).symm
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using h
    rw [Matrix.mulVec, dotProduct, hv1, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [L, Matrix.of_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hinv := congrArg (fun u ↦ L⁻¹.mulVec u l) hmulVec
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec] at hinv
  exact hinv

/-- **Constancy of the rational spectrum under continuous deformation**: if
`f : T → LieSubalgebra ℂ (SpecialLinear.sl n ℂ)` is a continuous family of `d`-dimensional
saturated Frobenius Lie subalgebras over a connected topological space `T` (locally spanned by
continuous frames `b : T → Fin d → sl n ℂ`), then the characteristic polynomial of
`ad ℂ (f t) (principalElement hF)` is constant across `T` and independent of the choice of
Frobenius functional. -/
theorem charpoly_ad_principalElement_eq_of_continuousFrame {n T : Type*} [Fintype n]
    [DecidableEq n] [TopologicalSpace T] [ConnectedSpace T] {d : ℕ}
    (f : T → LieSubalgebra ℂ (SpecialLinear.sl n ℂ))
    (hsat : ∀ t : T, (f t).IsSaturated) (hfrob : ∀ t : T, IsFrobenius ℂ (f t))
    (hframe : ∀ t₀ : T, ∃ U ∈ 𝓝 t₀, ∃ b : T → Fin d → SpecialLinear.sl n ℂ,
      ContinuousOn b U ∧ ∀ t ∈ U, LinearIndependent ℂ (b t) ∧
        Submodule.span ℂ (Set.range (b t)) = (f t).toSubmodule)
    {t₁ t₂ : T} {F₁ : Dual ℂ (f t₁)} {F₂ : Dual ℂ (f t₂)}
    (hF₁ : IsFrobeniusFunctional F₁) (hF₂ : IsFrobeniusFunctional F₂) :
    (ad ℂ (f t₁) (principalElement hF₁)).charpoly =
      (ad ℂ (f t₂) (principalElement hF₂)).charpoly := by
  classical
  let χ : T → Polynomial ℂ := fun t ↦
    (ad ℂ (f t) (principalElement (hfrob t).choose_spec)).charpoly
  have hχ_eq (t : T) {F : Dual ℂ (f t)} (hF : IsFrobeniusFunctional F) :
      (ad ℂ (f t) (principalElement hF)).charpoly = χ t :=
    charpoly_ad_principalElement_eq_of_isSaturated_sl_complex (hsat t) hF (hfrob t).choose_spec
  have hχ_rat (t : T) (k : ℕ) : (χ t).coeff k ∈ Set.range (Rat.cast : ℚ → ℂ) :=
    charpoly_ad_principalElement_coeff_mem_range_ratCast (hsat t) (hfrob t).choose_spec k
  have hχ_cont (k : ℕ) : Continuous fun t ↦ (χ t).coeff k := by
    rw [continuous_iff_continuousAt]; intro t₀
    obtain ⟨U₀, hU₀_nhds, b, hb_cont, hb_frame⟩ := hframe t₀
    obtain ⟨U, hU_sub, hU_open, ht₀_U⟩ := mem_nhds_iff.mp hU₀_nhds
    have hb_cont_i (i : Fin d) : ContinuousOn (fun t ↦ b t i) U :=
      (continuous_apply i).comp_continuousOn (hb_cont.mono hU_sub)
    have hb_mem (t : T) (ht : t ∈ U) (i : Fin d) : b t i ∈ f t := by
      change b t i ∈ (f t).toSubmodule
      rw [← (hb_frame t (hU_sub ht)).2]; exact Submodule.subset_span ⟨i, rfl⟩
    let bt (t : T) (ht : t ∈ U) : Basis (Fin d) ℂ (f t) :=
      Basis.mk (v := fun i ↦ ⟨b t i, hb_mem t ht i⟩)
        (LinearIndependent.of_comp (f t).toSubmodule.subtype (hb_frame t (hU_sub ht)).1)
        (by
          intro x _
          have hx : x.val ∈ Submodule.span ℂ (Set.range (b t)) := by
            rw [(hb_frame t (hU_sub ht)).2]; exact x.property
          have hmap : Submodule.map (f t).toSubmodule.subtype
              (Submodule.span ℂ (Set.range fun i : Fin d ↦ (⟨b t i, hb_mem t ht i⟩ : f t))) =
              Submodule.span ℂ (Set.range (b t)) := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
          rw [← hmap] at hx; obtain ⟨y, hy, hyx⟩ := hx; exact (Subtype.ext hyx) ▸ hy)
    have hbt_coe (t : T) (ht : t ∈ U) (i : Fin d) : (bt t ht i : SpecialLinear.sl n ℂ) = b t i := by
      simp [bt]
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (f t₀).toSubmodule.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hp_apply (x : f t₀) : p x.val = x := LinearMap.congr_fun hp x
    let π : SpecialLinear.sl n ℂ →ₗ[ℂ] (Fin d → ℂ) := (bt t₀ ht₀_U).equivFun.toLinearMap.comp p
    have hπ_cont : Continuous π := continuous_sl_linearMap π
    have hπ_b0 (j : Fin d) : π (b t₀ j) = Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) := by
      ext i
      rw [← hbt_coe t₀ ht₀_U j]
      change (bt t₀ ht₀_U).equivFun (p (bt t₀ ht₀_U j).val) i =
        Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) i
      simp [hp_apply, Pi.single_apply, eq_comm]
    let L : T → Matrix (Fin d) (Fin d) ℂ := fun t ↦ Matrix.of fun i j ↦ π (b t j) i
    have hL_cont (i j : Fin d) : ContinuousOn (fun t ↦ L t i j) U :=
      ((continuous_apply i).comp hπ_cont).comp_continuousOn (hb_cont_i j)
    have hL_det_t0 : (L t₀).det ≠ 0 := by
      have hL_t0 : L t₀ = 1 := by ext i j; simp [L, hπ_b0, Matrix.one_apply, Pi.single_apply]
      rw [hL_t0, Matrix.det_one]; exact one_ne_zero
    let U' : Set T := U ∩ {t | (L t).det ≠ 0}
    have hU'_open : IsOpen U' :=
      (continuousOn_matrix_det_gen L hL_cont).isOpen_inter_preimage hU_open isOpen_ne
    have ht₀_U' : t₀ ∈ U' := ⟨ht₀_U, hL_det_t0⟩
    let F₀ : Dual ℂ (f t₀) := (hfrob t₀).choose
    have hF₀ : IsFrobeniusFunctional F₀ := (hfrob t₀).choose_spec
    let F_ext : Dual ℂ (SpecialLinear.sl n ℂ) := F₀.comp p
    have hF_ext_cont : Continuous F_ext := continuous_sl_linearMap F_ext
    let Ft (t : T) : Dual ℂ (f t) := F_ext.comp (f t).toSubmodule.subtype
    let M : T → Matrix (Fin d) (Fin d) ℂ := fun t ↦ Matrix.of fun i j ↦ F_ext ⁅b t i, b t j⁆
    have hbr_cont (i j : Fin d) : ContinuousOn (fun t ↦ ⁅b t i, b t j⁆) U' :=
      continuous_sl_bracket.comp_continuousOn
        (((hb_cont_i i).mono Set.inter_subset_left).prodMk
          ((hb_cont_i j).mono Set.inter_subset_left))
    have hM_cont (i j : Fin d) : ContinuousOn (fun t ↦ M t i j) U' :=
      hF_ext_cont.comp_continuousOn (hbr_cont i j)
    have hM_eq (t : T) (ht : t ∈ U) :
        M t = BilinForm.toMatrix (bt t ht) (Ft t).kirillovForm := by
      ext i j
      rw [BilinForm.toMatrix_apply, Dual.kirillovForm_apply]
      change F_ext ⁅b t i, b t j⁆ = F_ext ((⁅bt t ht i, bt t ht j⁆ : f t) : SpecialLinear.sl n ℂ)
      rw [LieSubalgebra.coe_bracket, hbt_coe t ht i, hbt_coe t ht j]
    have hM_det_t0 : (M t₀).det ≠ 0 := by
      have hFt_t0 : Ft t₀ = F₀ := LinearMap.ext fun x ↦ congrArg F₀ (hp_apply x)
      rw [hM_eq t₀ ht₀_U, hFt_t0]
      exact (isFrobeniusFunctional_iff_det_ne_zero (bt t₀ ht₀_U) F₀).mp hF₀
    let V : Set T := U' ∩ {t | (M t).det ≠ 0}
    have hV_open : IsOpen V :=
      (continuousOn_matrix_det_gen M hM_cont).isOpen_inter_preimage hU'_open isOpen_ne
    have ht₀_V : t₀ ∈ V := ⟨ht₀_U', hM_det_t0⟩
    have hFt_frob (t : T) (ht : t ∈ V) : IsFrobeniusFunctional (Ft t) :=
      (isFrobeniusFunctional_iff_det_ne_zero (bt t ht.1.1) (Ft t)).mpr
        (by rw [← hM_eq t ht.1.1]; exact ht.2)
    let C (t : T) (i j l : Fin d) : ℂ := ∑ r : Fin d, (L t)⁻¹ l r * π ⁅b t i, b t j⁆ r
    have hC_eq (t : T) (ht : t ∈ U') (i j l : Fin d) :
        (bt t ht.1).repr ⁅bt t ht.1 i, bt t ht.1 j⁆ l = C t i j l := by
      have hLbt : (Matrix.of fun r s ↦ π (bt t ht.1 s : SpecialLinear.sl n ℂ) r) = L t := by
        ext r s; simp [L, hbt_coe t ht.1]
      rw [repr_eq_inv_mulVec_of_proj (bt t ht.1) π (hLbt.symm ▸ ht.2), hLbt]
      simp [C, hbt_coe t ht.1]
    have hC_cont (i j l : Fin d) : ContinuousOn (fun t ↦ C t i j l) V :=
      continuousOn_finsetSum _ fun r _ ↦
        ((continuousOn_matrix_inv_entry_gen L (fun a c ↦ (hL_cont a c).mono Set.inter_subset_left)
          (fun _ ht ↦ ht.2) l r).mono Set.inter_subset_left).mul
          ((((continuous_apply r).comp hπ_cont).comp_continuousOn (hbr_cont i j)).mono
            Set.inter_subset_left)
    let pe_coords (t : T) (i : Fin d) : ℂ := ∑ j : Fin d, F_ext (b t j) * (M t)⁻¹ j i
    have hpe_cont (i : Fin d) : ContinuousOn (fun t ↦ pe_coords t i) V :=
      continuousOn_finsetSum _ fun j _ ↦
        (hF_ext_cont.comp_continuousOn
          ((hb_cont_i j).mono (Set.inter_subset_left.trans Set.inter_subset_left))).mul
          (continuousOn_matrix_inv_entry_gen M (fun a c ↦ (hM_cont a c).mono Set.inter_subset_left)
            (fun _ ht ↦ ht.2) j i)
    let A (t : T) : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun l j ↦ ∑ i : Fin d, pe_coords t i * C t i j l
    have hA_cont (l j : Fin d) : ContinuousOn (fun t ↦ A t l j) V :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ (hpe_cont i).mul (hC_cont i j l)
    have hA_char (t : T) (ht : t ∈ V) : (A t).charpoly = χ t := by
      rw [← hχ_eq t (hFt_frob t ht), ← LinearMap.charpoly_toMatrix (b := bt t ht.1.1)]
      congr 1
      have hpe_eq : principalElement (hFt_frob t ht) =
          ∑ i : Fin d, pe_coords t i • bt t ht.1.1 i := by
        have hF_exp : Ft t = ∑ j : Fin d, F_ext (b t j) • (bt t ht.1.1).dualBasis j :=
          (bt t ht.1.1).ext fun j ↦ by
            change F_ext (bt t ht.1.1 j : SpecialLinear.sl n ℂ) = _
            rw [hbt_coe t ht.1.1 j, LinearMap.sum_apply]; simp [Finsupp.single_apply]
        calc principalElement (hFt_frob t ht) = kirillovRSharp (hFt_frob t ht) (Ft t) := rfl
          _ = ∑ j : Fin d, F_ext (b t j) • ∑ i : Fin d, (M t)⁻¹ j i • bt t ht.1.1 i := by
                rw [congrArg (kirillovRSharp (hFt_frob t ht)) hF_exp, map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [map_smul, kirillovRSharp_dualBasis (bt t ht.1.1) (hFt_frob t ht) j,
                    ← hM_eq t ht.1.1]
          _ = ∑ i : Fin d, pe_coords t i • bt t ht.1.1 i := by
                simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul ..).symm
      ext l j
      rw [LinearMap.toMatrix_apply, hpe_eq, map_sum, LinearMap.sum_apply, map_sum,
        ← FunLike.evalLinearMap_apply ℂ (Fin d →₀ ℂ) l, map_sum]
      simp only [map_smul, LinearMap.smul_apply, ad_apply, smul_eq_mul, FunLike.evalLinearMap_apply,
        hC_eq t ht.1, A, Matrix.of_apply]
    exact ((continuousOn_charpoly_coeff_gen A hA_cont k).congr
      fun t ht ↦ by rw [hA_char t ht]).continuousAt (hV_open.mem_nhds ht₀_V)
  rw [hχ_eq t₁ hF₁, hχ_eq t₂ hF₂]; ext k
  have hre : ((χ t₁).coeff k).re = ((χ t₂).coeff k).re :=
    eq_of_continuous_connected_rat (Complex.continuous_re.comp (hχ_cont k))
      (fun t ↦ by obtain ⟨q, hq⟩ := hχ_rat t k; exact ⟨q, by simp [← hq]⟩) t₁ t₂
  obtain ⟨q₁, hq₁⟩ := hχ_rat t₁ k; obtain ⟨q₂, hq₂⟩ := hχ_rat t₂ k
  rw [← hq₁, ← hq₂, Complex.ratCast_re, Complex.ratCast_re] at hre
  rw [← hq₁, ← hq₂, Rat.cast_injective (α := ℝ) hre]

/-- **Constancy of principal eigenspace dimensions under continuous deformation**: in a continuous
family of saturated Frobenius subalgebras of `sl n ℂ` over a connected space `T`, every principal
eigenspace dimension is constant across `T` and independent of the Frobenius functional. -/
theorem finrank_principalEigenspace_eq_of_continuousFrame {n T : Type*} [Fintype n]
    [DecidableEq n] [TopologicalSpace T] [ConnectedSpace T] {d : ℕ}
    (f : T → LieSubalgebra ℂ (SpecialLinear.sl n ℂ))
    (hsat : ∀ t : T, (f t).IsSaturated) (hfrob : ∀ t : T, IsFrobenius ℂ (f t))
    (hframe : ∀ t₀ : T, ∃ U ∈ 𝓝 t₀, ∃ b : T → Fin d → SpecialLinear.sl n ℂ,
      ContinuousOn b U ∧ ∀ t ∈ U, LinearIndependent ℂ (b t) ∧
        Submodule.span ℂ (Set.range (b t)) = (f t).toSubmodule)
    {t₁ t₂ : T} {F₁ : Dual ℂ (f t₁)} {F₂ : Dual ℂ (f t₂)}
    (hF₁ : IsFrobeniusFunctional F₁) (hF₂ : IsFrobeniusFunctional F₂) (μ : ℂ) :
    finrank ℂ (principalEigenspace hF₁ μ) = finrank ℂ (principalEigenspace hF₂ μ) := by
  have hss₁ :=
    (isSemisimple_ad_principalElement_of_isSaturated_sl (hsat t₁) hF₁).isFinitelySemisimple
  have hss₂ :=
    (isSemisimple_ad_principalElement_of_isSaturated_sl (hsat t₂) hF₂).isFinitelySemisimple
  rw [principalEigenspace_def, principalEigenspace_def,
    ← hss₁.rootMultiplicity_charpoly μ, ← hss₂.rootMultiplicity_charpoly μ,
    charpoly_ad_principalElement_eq_of_continuousFrame f hsat hfrob hframe hF₁ hF₂]

/-- **Constancy of principal eigenvalues under continuous deformation**: in a continuous family of
saturated Frobenius subalgebras of `sl n ℂ` over a connected space `T`, the set of principal
eigenvalues is constant across `T` and independent of the Frobenius functional. -/
theorem hasEigenvalue_ad_principalElement_iff_of_continuousFrame {n T : Type*} [Fintype n]
    [DecidableEq n] [TopologicalSpace T] [ConnectedSpace T] {d : ℕ}
    (f : T → LieSubalgebra ℂ (SpecialLinear.sl n ℂ))
    (hsat : ∀ t : T, (f t).IsSaturated) (hfrob : ∀ t : T, IsFrobenius ℂ (f t))
    (hframe : ∀ t₀ : T, ∃ U ∈ 𝓝 t₀, ∃ b : T → Fin d → SpecialLinear.sl n ℂ,
      ContinuousOn b U ∧ ∀ t ∈ U, LinearIndependent ℂ (b t) ∧
        Submodule.span ℂ (Set.range (b t)) = (f t).toSubmodule)
    {t₁ t₂ : T} {F₁ : Dual ℂ (f t₁)} {F₂ : Dual ℂ (f t₂)}
    (hF₁ : IsFrobeniusFunctional F₁) (hF₂ : IsFrobeniusFunctional F₂) (μ : ℂ) :
    Module.End.HasEigenvalue (ad ℂ (f t₁) (principalElement hF₁)) μ ↔
      Module.End.HasEigenvalue (ad ℂ (f t₂) (principalElement hF₂)) μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℂ), ← Module.finrank_pos_iff (R := ℂ),
    ← principalEigenspace_def hF₁, ← principalEigenspace_def hF₂,
    finrank_principalEigenspace_eq_of_continuousFrame f hsat hfrob hframe hF₁ hF₂ μ]

end DeformationConstancy

/-! ### Part 3: Infinitesimal Rigidity and First-Order Dual-Number Deformations -/

section InfinitesimalRigidity
open LieModule.Cohomology
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra `L` over `R` is **infinitesimally rigid** if its second adjoint
Chevalley--Eilenberg cohomology `H²(L, L) = secondCohomology R L L` vanishes (`Subsingleton`). -/
def IsInfinitesimallyRigid : Prop := Subsingleton (secondCohomology R L L)

/-- Definitional unfolding of `LieAlgebra.IsInfinitesimallyRigid`. -/
theorem isInfinitesimallyRigid_def :
    IsInfinitesimallyRigid R L = Subsingleton (secondCohomology R L L) := rfl

/-- `L` is infinitesimally rigid iff every adjoint `2`-cochain `c` with `d₂₃ c = 0` is a
coboundary `d₁₂ f`. -/
theorem isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero :
    IsInfinitesimallyRigid R L ↔
      ∀ c : twoCochain R L L, d₂₃ R L L c = 0 → ∃ f : oneCochain R L L, d₁₂ R L L f = c := by
  rw [isInfinitesimallyRigid_def, subsingleton_secondCohomology_iff]
  refine ⟨fun h c hc ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h ⟨c, (mem_twoCocycle_iff R L L c).mpr hc⟩
    exact ⟨f, by simpa [coe_d₁₂Cocycle] using congrArg Subtype.val hf⟩
  · obtain ⟨f, hf⟩ := h c.val ((mem_twoCocycle_iff R L L c.val).mp c.property)
    exact ⟨f, Subtype.ext (by simpa [coe_d₁₂Cocycle] using hf)⟩

/-- `L` is infinitesimally rigid iff `twoCocycle R L L = LinearMap.range (d₁₂ R L L)`. -/
theorem isInfinitesimallyRigid_iff_twoCocycle_eq_range_d₁₂ :
    IsInfinitesimallyRigid R L ↔ twoCocycle R L L = LinearMap.range (d₁₂ R L L) := by
  rw [isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero]
  refine ⟨fun h ↦ le_antisymm (fun c hc ↦ h c ((mem_twoCocycle_iff R L L c).mp hc))
      range_d₁₂_le_twoCocycle, fun h c hc ↦ ?_⟩
  have hmem : c ∈ twoCocycle R L L := (mem_twoCocycle_iff R L L c).mpr hc
  rwa [h] at hmem

/-- **Whitehead rigidity**: over a field `K` of characteristic zero, every Lie algebra with
nondegenerate Killing form is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_of_isKilling {K : Type*} [Field K] [CharZero K]
    {M : Type*} [LieRing M] [LieAlgebra K M] [LieAlgebra.IsKilling K M] :
    IsInfinitesimallyRigid K M := by
  have : Module.Finite K M := TauCeti.finite_of_isKilling (R := K) (L := M)
  exact (isInfinitesimallyRigid_iff_twoCocycle_eq_range_d₁₂ K M).mpr
    (LieModule.Cohomology.twoCocycle_eq_range_d₁₂ (K := K) (L := M) (M := M))

variable {R L}

/-- Cyclic Jacobiator identity for `d₂₃ R L L`:
`d₂₃ c x y z = ∑_cyc (⁅x, c y z⁆ + c x ⁅y, z⁆)`. -/
theorem d₂₃_eq_cyclic_sum (c : twoCochain R L L) (x y z : L) :
    d₂₃ R L L c x y z =
      ⁅x, c y z⁆ + ⁅y, c z x⁆ + ⁅z, c x y⁆ + c x ⁅y, z⁆ + c y ⁅z, x⁆ + c z ⁅x, y⁆ := by
  rw [d₂₃_apply]
  have h1 : c x z = -c z x := (twoCochain_skew c z x).symm
  have h2 : c ⁅x, y⁆ z = -c z ⁅x, y⁆ := (twoCochain_skew c z ⁅x, y⁆).symm
  have h3 : c ⁅x, z⁆ y = c y ⁅z, x⁆ := by
    have : c ⁅x, z⁆ y = -c ⁅z, x⁆ y := by
      change c.val ⁅x, z⁆ y = -c.val ⁅z, x⁆ y
      rw [← lie_skew z x, map_neg, LinearMap.neg_apply, neg_neg]
    rw [this, twoCochain_skew c ⁅z, x⁆ y]
  have h4 : c ⁅y, z⁆ x = -c x ⁅y, z⁆ := (twoCochain_skew c x ⁅y, z⁆).symm
  rw [h1, h2, h3, h4, lie_neg]; abel

/-- Canonical `R`-linear decomposition `DualNumber R ⊗[R] L ≃ₗ[R] L × L` extracting the constant
and `ε`-coefficients. -/
noncomputable def dualNumberTensorEquiv : (DualNumber R ⊗[R] L) ≃ₗ[R] L × L :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun z :=
          { toFun x := (TrivSqZeroExt.fst z • x, TrivSqZeroExt.snd z • x)
            map_add' _ _ := Prod.ext (smul_add _ _ _) (smul_add _ _ _)
            map_smul' _ _ := Prod.ext (smul_comm _ _ _) (smul_comm _ _ _) }
        map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (add_smul _ _ _) (add_smul _ _ _)
        map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (mul_smul _ _ _) (mul_smul _ _ _) })
    { toFun p := (1 : DualNumber R) ⊗ₜ[R] p.1 + (DualNumber.eps : DualNumber R) ⊗ₜ[R] p.2
      map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]; abel
      map_smul' _ _ := by
        simp only [Prod.smul_fst, Prod.smul_snd, TensorProduct.tmul_smul, smul_add,
          RingHom.id_apply] }
    (LinearMap.ext fun ⟨_, _⟩ ↦ by simp)
    (LinearMap.ext fun u ↦ by
      refine u.inductionOn (fun z x ↦ ?_) fun _ _ ha hb ↦ by
        simp only [map_add, LinearMap.id_apply] at ha hb ⊢; rw [ha, hb]
      change (1 : DualNumber R) ⊗ₜ[R] (TrivSqZeroExt.fst z • x) +
        (DualNumber.eps : DualNumber R) ⊗ₜ[R] (TrivSqZeroExt.snd z • x) = z ⊗ₜ[R] x
      have hz : z = (TrivSqZeroExt.fst z • (1 : DualNumber R)) +
          (TrivSqZeroExt.snd z • (DualNumber.eps : DualNumber R)) := by ext <;> simp
      conv_rhs => rw [hz]
      rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul])

@[simp] theorem dualNumberTensorEquiv_tmul (z : DualNumber R) (x : L) :
    dualNumberTensorEquiv (z ⊗ₜ[R] x) =
      (TrivSqZeroExt.fst z • x, TrivSqZeroExt.snd z • x) := rfl

@[simp] theorem dualNumberTensorEquiv_symm_apply (p : L × L) :
    dualNumberTensorEquiv.symm p =
      (1 : DualNumber R) ⊗ₜ[R] p.1 + (DualNumber.eps : DualNumber R) ⊗ₜ[R] p.2 := rfl

private theorem eps_tmul_eq_zero_iff (x : L) :
    ((DualNumber.eps : DualNumber R) ⊗ₜ[R] x = 0) ↔ x = 0 :=
  ⟨fun h ↦ by simpa using congrArg (fun u ↦ (dualNumberTensorEquiv u).2) h,
    by rintro rfl; simp⟩

/-- Base change of an `R`-bilinear map `B : L →ₗ[R] L →ₗ[R] L` to a `DualNumber R`-bilinear map
on `DualNumber R ⊗[R] L`. -/
noncomputable def dualNumberBaseChangeBilin (B : L →ₗ[R] L →ₗ[R] L) :
    (DualNumber R ⊗[R] L) →ₗ[DualNumber R] (DualNumber R ⊗[R] L) →ₗ[DualNumber R]
      (DualNumber R ⊗[R] L) :=
  TensorProduct.curry <|
    TensorProduct.AlgebraTensorModule.map (LinearMap.mul' (DualNumber R) (DualNumber R))
        (TensorProduct.lift B) ∘ₗ
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R (DualNumber R) (DualNumber R)
        (DualNumber R) L (DualNumber R) L).toLinearMap

@[simp] theorem dualNumberBaseChangeBilin_tmul (B : L →ₗ[R] L →ₗ[R] L)
    (s t : DualNumber R) (x y : L) :
    dualNumberBaseChangeBilin B (s ⊗ₜ[R] x) (t ⊗ₜ[R] y) = (s * t) ⊗ₜ[R] B x y := rfl

/-- First-order deformed bracket `[x, y]_ε = [x, y] + ε μ₁(x, y)` on `DualNumber R ⊗[R] L`
associated to a `2`-cochain `μ₁ : twoCochain R L L`. -/
noncomputable def dualNumberBracket (μ₁ : twoCochain R L L) :
    (DualNumber R ⊗[R] L) →ₗ[DualNumber R] (DualNumber R ⊗[R] L) →ₗ[DualNumber R]
      (DualNumber R ⊗[R] L) :=
  ad (DualNumber R) (DualNumber R ⊗[R] L) +
    (DualNumber.eps : DualNumber R) • dualNumberBaseChangeBilin μ₁.val

/-- Definitional unfolding of `LieAlgebra.dualNumberBracket`. -/
theorem dualNumberBracket_def (μ₁ : twoCochain R L L) :
    dualNumberBracket μ₁ =
      ad (DualNumber R) (DualNumber R ⊗[R] L) +
        (DualNumber.eps : DualNumber R) • dualNumberBaseChangeBilin μ₁.val := rfl

@[simp] theorem dualNumberBracket_tmul (μ₁ : twoCochain R L L)
    (s t : DualNumber R) (x y : L) :
    dualNumberBracket μ₁ (s ⊗ₜ[R] x) (t ⊗ₜ[R] y) =
      (s * t) ⊗ₜ[R] ⁅x, y⁆ + (DualNumber.eps * (s * t)) ⊗ₜ[R] μ₁ x y := by
  simp [dualNumberBracket_def, TensorProduct.smul_tmul']

private theorem dualNumberBracket_self (μ₁ : twoCochain R L L) (u : DualNumber R ⊗[R] L) :
    dualNumberBracket μ₁ u u = 0 := by
  let S (a b : DualNumber R ⊗[R] L) := dualNumberBracket μ₁ a b + dualNumberBracket μ₁ b a
  have hS_l (a₁ a₂ b) : S (a₁ + a₂) b = S a₁ b + S a₂ b := by
    simp only [S, map_add, LinearMap.add_apply]; abel
  have hS_r (a b₁ b₂) : S a (b₁ + b₂) = S a b₁ + S a b₂ := by
    simp only [S, map_add, LinearMap.add_apply]; abel
  have hskew (a b : DualNumber R ⊗[R] L) : S a b = 0 := by
    refine a.inductionOn (fun s x ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [hS_l, h₁, h₂, add_zero])
    refine b.inductionOn (fun t y ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [hS_r, h₁, h₂, add_zero])
    simp only [S, dualNumberBracket_tmul, mul_comm t s, ← lie_skew x y, ← twoCochain_skew μ₁ x y,
      TensorProduct.tmul_neg]; abel
  refine u.inductionOn (fun _ _ ↦ by simp) fun a b ha hb ↦ ?_
  simp only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero]; exact hskew b a

private theorem dualNumberBracket_jacobi_tmul (μ₁ : twoCochain R L L)
    (s₁ s₂ s₃ : DualNumber R) (x y z : L) :
    dualNumberBracket μ₁ (s₁ ⊗ₜ[R] x) (dualNumberBracket μ₁ (s₂ ⊗ₜ[R] y) (s₃ ⊗ₜ[R] z)) +
    dualNumberBracket μ₁ (s₂ ⊗ₜ[R] y) (dualNumberBracket μ₁ (s₃ ⊗ₜ[R] z) (s₁ ⊗ₜ[R] x)) +
    dualNumberBracket μ₁ (s₃ ⊗ₜ[R] z) (dualNumberBracket μ₁ (s₁ ⊗ₜ[R] x) (s₂ ⊗ₜ[R] y)) =
      (DualNumber.eps * (s₁ * (s₂ * s₃))) ⊗ₜ[R] d₂₃ R L L μ₁ x y z := by
  have hterm (a b c : DualNumber R) (u v w : L) :
      dualNumberBracket μ₁ (a ⊗ₜ[R] u) (dualNumberBracket μ₁ (b ⊗ₜ[R] v) (c ⊗ₜ[R] w)) =
        (a * (b * c)) ⊗ₜ[R] ⁅u, ⁅v, w⁆⁆ +
        (DualNumber.eps * (a * (b * c))) ⊗ₜ[R] (⁅u, μ₁ v w⁆ + μ₁ u ⁅v, w⁆) := by
    rw [dualNumberBracket_tmul, map_add, dualNumberBracket_tmul, dualNumberBracket_tmul]
    have heps2 : DualNumber.eps * (a * (DualNumber.eps * (b * c))) = 0 := by
      rw [show DualNumber.eps * (a * (DualNumber.eps * (b * c))) =
        (DualNumber.eps * DualNumber.eps) * (a * (b * c)) by ring, DualNumber.eps_mul_eps, zero_mul]
    rw [heps2, TensorProduct.zero_tmul, add_zero,
      show a * (DualNumber.eps * (b * c)) = DualNumber.eps * (a * (b * c)) by ring,
      TensorProduct.tmul_add]; abel
  rw [hterm s₁ s₂ s₃ x y z, hterm s₂ s₃ s₁ y z x, hterm s₃ s₁ s₂ z x y,
    show s₂ * (s₃ * s₁) = s₁ * (s₂ * s₃) by ring, show s₃ * (s₁ * s₂) = s₁ * (s₂ * s₃) by ring]
  have hjac : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 :=
    (isLieBracket_ad (R := R) (L := L)).2 x y z
  calc _ = (s₁ * (s₂ * s₃)) ⊗ₜ[R] (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) +
        (DualNumber.eps * (s₁ * (s₂ * s₃))) ⊗ₜ[R]
          (⁅x, μ₁ y z⁆ + ⁅y, μ₁ z x⁆ + ⁅z, μ₁ x y⁆ + μ₁ x ⁅y, z⁆ + μ₁ y ⁅z, x⁆ + μ₁ z ⁅x, y⁆) := by
            simp only [TensorProduct.tmul_add]; abel
    _ = (DualNumber.eps * (s₁ * (s₂ * s₃))) ⊗ₜ[R] d₂₃ R L L μ₁ x y z := by
          rw [hjac, TensorProduct.tmul_zero, zero_add, d₂₃_eq_cyclic_sum]

/-- **First-order deformation cocycle criterion**: `[x, y]_ε = [x, y] + ε μ₁(x, y)` defines a Lie
bracket over `DualNumber R` iff `μ₁ ∈ twoCocycle R L L`. -/
theorem isLieBracket_dualNumberBracket_iff (μ₁ : twoCochain R L L) :
    IsLieBracket (dualNumberBracket μ₁) ↔ μ₁ ∈ twoCocycle R L L := by
  rw [isLieBracket_iff, mem_twoCocycle_iff]
  constructor
  · intro ⟨_, hjac⟩; ext x y z
    have h := hjac ((1 : DualNumber R) ⊗ₜ[R] x) ((1 : DualNumber R) ⊗ₜ[R] y)
      ((1 : DualNumber R) ⊗ₜ[R] z)
    rw [dualNumberBracket_jacobi_tmul, one_mul, one_mul, mul_one] at h
    exact (eps_tmul_eq_zero_iff _).mp h
  · intro hd
    let J (a b c : DualNumber R ⊗[R] L) :=
      dualNumberBracket μ₁ a (dualNumberBracket μ₁ b c) +
      dualNumberBracket μ₁ b (dualNumberBracket μ₁ c a) +
      dualNumberBracket μ₁ c (dualNumberBracket μ₁ a b)
    have hJ_l (a₁ a₂ b c) : J (a₁ + a₂) b c = J a₁ b c + J a₂ b c := by
      simp only [J, map_add, LinearMap.add_apply]; abel
    have hJ_m (a b₁ b₂ c) : J a (b₁ + b₂) c = J a b₁ c + J a b₂ c := by
      simp only [J, map_add, LinearMap.add_apply]; abel
    have hJ_r (a b c₁ c₂) : J a b (c₁ + c₂) = J a b c₁ + J a b c₂ := by
      simp only [J, map_add, LinearMap.add_apply]; abel
    refine ⟨dualNumberBracket_self μ₁, fun u v w ↦ ?_⟩
    change J u v w = 0
    refine u.inductionOn (fun s₁ x ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [hJ_l, h₁, h₂, add_zero])
    refine v.inductionOn (fun s₂ y ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [hJ_m, h₁, h₂, add_zero])
    refine w.inductionOn (fun s₃ z ↦ ?_) (fun _ _ h₁ h₂ ↦ by rw [hJ_r, h₁, h₂, add_zero])
    dsimp only [J]; rw [dualNumberBracket_jacobi_tmul, hd]; simp

/-- The `DualNumber R`-linear automorphism `Φ_ε = id - ε f` of `DualNumber R ⊗[R] L` attached to
`f : oneCochain R L L`. -/
noncomputable def dualNumberAuto (f : oneCochain R L L) :
    (DualNumber R ⊗[R] L) ≃ₗ[DualNumber R] (DualNumber R ⊗[R] L) := by
  let B : (DualNumber R ⊗[R] L) →ₗ[DualNumber R] (DualNumber R ⊗[R] L) :=
    (DualNumber.eps : DualNumber R) • f.baseChange (DualNumber R)
  have hB2 : B.comp B = 0 := LinearMap.ext fun u ↦ by
    simp only [B, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
      DualNumber.eps_mul_eps, zero_smul, LinearMap.zero_apply]
  refine LinearEquiv.ofLinearMap (LinearMap.id - B) (LinearMap.id + B) ?_ ?_
  · simp [LinearMap.sub_comp, LinearMap.comp_add, hB2]
  · simp [LinearMap.add_comp, LinearMap.comp_sub, hB2]

@[simp] theorem dualNumberAuto_tmul (f : oneCochain R L L) (s : DualNumber R) (x : L) :
    dualNumberAuto f (s ⊗ₜ[R] x) = s ⊗ₜ[R] x - (DualNumber.eps * s) ⊗ₜ[R] f x := by
  change (s ⊗ₜ[R] x) - (DualNumber.eps : DualNumber R) • (s ⊗ₜ[R] f x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

@[simp] theorem dualNumberAuto_symm_tmul (f : oneCochain R L L) (s : DualNumber R) (x : L) :
    (dualNumberAuto f).symm (s ⊗ₜ[R] x) = s ⊗ₜ[R] x + (DualNumber.eps * s) ⊗ₜ[R] f x := by
  change (s ⊗ₜ[R] x) + (DualNumber.eps : DualNumber R) • (s ⊗ₜ[R] f x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- **First-order coboundary trivialization criterion**: `Φ_ε = id - ε f` intertwines the
undeformed bracket on `DualNumber R ⊗[R] L` with `dualNumberBracket μ₁` iff `μ₁ = d₁₂ R L L f`. -/
theorem dualNumberAuto_preserves_bracket_iff (μ₁ : twoCochain R L L) (f : oneCochain R L L) :
    (∀ u v : DualNumber R ⊗[R] L,
        dualNumberAuto f ⁅u, v⁆ =
          dualNumberBracket μ₁ (dualNumberAuto f u) (dualNumberAuto f v)) ↔
      μ₁ = d₁₂ R L L f := by
  have htmul (s t : DualNumber R) (x y : L) :
      dualNumberBracket μ₁ (dualNumberAuto f (s ⊗ₜ[R] x)) (dualNumberAuto f (t ⊗ₜ[R] y)) -
        dualNumberAuto f ⁅s ⊗ₜ[R] x, t ⊗ₜ[R] y⁆ =
      (DualNumber.eps * (s * t)) ⊗ₜ[R] (μ₁ x y - d₁₂ R L L f x y) := by
    rw [dualNumberAuto_tmul, dualNumberAuto_tmul, ExtendScalars.bracket_tmul, dualNumberAuto_tmul]
    simp only [map_sub, LinearMap.sub_apply, dualNumberBracket_tmul]
    have heps (a b : DualNumber R) : DualNumber.eps * (a * (DualNumber.eps * b)) = 0 := by
      rw [show DualNumber.eps * (a * (DualNumber.eps * b)) =
        (DualNumber.eps * DualNumber.eps) * (a * b) by ring, DualNumber.eps_mul_eps, zero_mul]
    rw [show (DualNumber.eps * s) * (DualNumber.eps * t) =
          DualNumber.eps * (s * (DualNumber.eps * t)) by ring, heps s t,
      show DualNumber.eps * ((DualNumber.eps * s) * t) =
          DualNumber.eps * (t * (DualNumber.eps * s)) by ring, heps t s,
      show s * (DualNumber.eps * t) = DualNumber.eps * (s * t) by ring,
      show (DualNumber.eps * s) * t = DualNumber.eps * (s * t) by ring]
    simp only [mul_zero, TensorProduct.zero_tmul, add_zero, sub_zero, d₁₂_apply_apply,
      ← lie_skew y (f x), TensorProduct.tmul_sub, TensorProduct.tmul_neg]; abel
  constructor
  · intro h; ext x y
    have hsub := htmul 1 1 x y
    rw [← h ((1 : DualNumber R) ⊗ₜ[R] x) ((1 : DualNumber R) ⊗ₜ[R] y), sub_self, one_mul,
      mul_one] at hsub
    exact sub_eq_zero.mp ((eps_tmul_eq_zero_iff _).mp hsub.symm)
  · rintro rfl u v
    refine u.inductionOn ?_ fun _ _ h₁ h₂ ↦ by
      rw [add_lie, map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    intro s x
    refine v.inductionOn ?_ fun _ _ h₁ h₂ ↦ by
      rw [lie_add, map_add, map_add, map_add, h₁, h₂]
    intro t y
    have h := htmul s t x y; rw [sub_self, TensorProduct.tmul_zero] at h
    exact (sub_eq_zero.mp h).symm

/-- When `μ₁ = d₁₂ R L L f`, `dualNumberAuto f` promotes to a `DualNumber R`-Lie algebra
equivalence `(DualNumber R ⊗[R] L) ≃ₗ⁅DualNumber R⁆ OfLieBracket hμ₁`. -/
noncomputable def dualNumberLieEquiv {μ₁ : twoCochain R L L}
    (hμ₁ : IsLieBracket (dualNumberBracket μ₁)) (f : oneCochain R L L)
    (hf : μ₁ = d₁₂ R L L f) :
    (DualNumber R ⊗[R] L) ≃ₗ⁅DualNumber R⁆ OfLieBracket hμ₁ :=
  { (dualNumberAuto f).trans (OfLieBracket.linearEquiv hμ₁).symm with
    map_lie' {u v} := OfLieBracket.ext
      ((dualNumberAuto_preserves_bracket_iff μ₁ f).mpr hf u v) }

@[simp] theorem dualNumberLieEquiv_toVal {μ₁ : twoCochain R L L}
    (hμ₁ : IsLieBracket (dualNumberBracket μ₁)) (f : oneCochain R L L) (hf : μ₁ = d₁₂ R L L f)
    (u : DualNumber R ⊗[R] L) :
    (dualNumberLieEquiv hμ₁ f hf u).toVal = dualNumberAuto f u := rfl

/-- **First-order infinitesimal rigidity**: if `IsInfinitesimallyRigid R L`, every first-order
dual-number deformation `dualNumberBracket μ₁` is Lie-isomorphic to `DualNumber R ⊗[R] L` via an
equivalence of the form `id - ε f`. -/
theorem exists_dualNumberLieEquiv_of_isInfinitesimallyRigid (hrigid : IsInfinitesimallyRigid R L)
    {μ₁ : twoCochain R L L} (hμ₁ : IsLieBracket (dualNumberBracket μ₁)) :
    ∃ (f : oneCochain R L L) (Φ : (DualNumber R ⊗[R] L) ≃ₗ⁅DualNumber R⁆ OfLieBracket hμ₁),
      ∀ u : DualNumber R ⊗[R] L, (Φ u).toVal = dualNumberAuto f u := by
  have hcoc : d₂₃ R L L μ₁ = 0 :=
    (mem_twoCocycle_iff R L L μ₁).mp ((isLieBracket_dualNumberBracket_iff μ₁).mp hμ₁)
  obtain ⟨f, hf⟩ := (isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero R L).mp hrigid μ₁ hcoc
  exact ⟨f, dualNumberLieEquiv hμ₁ f hf.symm, dualNumberLieEquiv_toVal hμ₁ f hf.symm⟩

end InfinitesimalRigidity
end LieAlgebra

/-! ### Part 4: Formal Power-Series Rigidity and Non-Vacuity Witnesses -/

namespace FormalSeriesModule
section SeriesEndomorphisms
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Cauchy convolution composition of two sequences of `R`-endomorphisms `ℕ → (M →ₗ[R] M)`. -/
def seriesComp (φ ψ : ℕ → (M →ₗ[R] M)) : ℕ → (M →ₗ[R] M) :=
  fun n ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (φ ij.1).comp (ψ ij.2)

/-- Identity sequence `0 ↦ id`, `n + 1 ↦ 0` for `FormalSeriesModule.seriesLinearMap`. -/
def seriesId : ℕ → (M →ₗ[R] M) := fun n ↦ if n = 0 then LinearMap.id else 0

@[simp] theorem seriesId_zero : seriesId (R := R) (M := M) 0 = LinearMap.id := rfl

@[simp] theorem seriesId_succ (n : ℕ) : seriesId (R := R) (M := M) (n + 1) = 0 := rfl

@[simp] theorem seriesLinearMap_seriesId :
    seriesLinearMap (seriesId (R := R) (M := M)) = LinearMap.id := by
  ext x n
  rw [coeff_seriesLinearMap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; cases k with | zero => exact (hk rfl).elim | succ k => simp
  · simp

theorem seriesLinearMap_comp (φ ψ : ℕ → (M →ₗ[R] M)) :
    (seriesLinearMap φ).comp (seriesLinearMap ψ) = seriesLinearMap (seriesComp φ ψ) := by
  ext x n
  simp only [LinearMap.comp_apply, coeff_seriesLinearMap, seriesComp, LinearMap.sum_apply, map_sum]
  exact (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
    fun a b c ↦ φ a (ψ b (x.coeff c))).symm

theorem coeff_seriesLinearMap_congr_of_le {φ φ' : ℕ → (M →ₗ[R] M)}
    {x x' : FormalSeriesModule R M} {N n : ℕ} (hn : n ≤ N)
    (hφ : ∀ k ≤ N, φ k = φ' k) (hx : ∀ k ≤ N, x.coeff k = x'.coeff k) :
    (seriesLinearMap φ x).coeff n = (seriesLinearMap φ' x').coeff n := by
  simp only [coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hφ ij.1 (by omega), hx ij.2 (by omega)]

/-- Right-inverse sequence of a formal endomorphism `φ : ℕ → (M →ₗ[R] M)` with `φ 0 = id`,
defined by strong recursion. -/
def seriesInv (φ : ℕ → (M →ₗ[R] M)) : ℕ → (M →ₗ[R] M)
  | 0 => LinearMap.id
  | n + 1 => -∑ k : Fin (n + 1), (φ (n + 1 - k.val)).comp (seriesInv φ k.val)

@[simp] theorem seriesInv_zero (φ : ℕ → (M →ₗ[R] M)) : seriesInv φ 0 = LinearMap.id := by
  rw [seriesInv]

theorem seriesComp_seriesInv {φ : ℕ → (M →ₗ[R] M)} (hφ0 : φ 0 = LinearMap.id) :
    seriesComp φ (seriesInv φ) = seriesId := by
  funext n
  cases n with
  | zero => simp [seriesComp, hφ0]
  | succ n =>
    rw [seriesComp, ← Finset.Nat.sum_antidiagonal_swap (n := n + 1)
        (f := fun ij : ℕ × ℕ ↦ (φ ij.1).comp (seriesInv φ ij.2)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [Prod.fst_swap, Prod.snd_swap, Nat.sub_self, hφ0, LinearMap.id_comp, seriesId_succ,
      seriesInv, ← Fin.sum_univ_eq_sum_range]
    exact add_neg_cancel _

/-- Any formal endomorphism `φ : ℕ → (M →ₗ[R] M)` with `φ 0 = LinearMap.id` induces an
`R⟦X⟧`-linear automorphism of `FormalSeriesModule R M`. -/
noncomputable def seriesLinearEquiv (φ : ℕ → (M →ₗ[R] M)) (hφ0 : φ 0 = LinearMap.id) :
    FormalSeriesModule R M ≃ₗ[R⟦X⟧] FormalSeriesModule R M := by
  have hright : (seriesLinearMap φ).comp (seriesLinearMap (seriesInv φ)) = LinearMap.id := by
    rw [seriesLinearMap_comp, seriesComp_seriesInv hφ0, seriesLinearMap_seriesId]
  have hright2 :
      (seriesLinearMap (seriesInv φ)).comp (seriesLinearMap (seriesInv (seriesInv φ))) =
        LinearMap.id := by
    rw [seriesLinearMap_comp, seriesComp_seriesInv (seriesInv_zero φ), seriesLinearMap_seriesId]
  have hleft : (seriesLinearMap (seriesInv φ)).comp (seriesLinearMap φ) = LinearMap.id := by
    calc (seriesLinearMap (seriesInv φ)).comp (seriesLinearMap φ)
        = ((seriesLinearMap (seriesInv φ)).comp (seriesLinearMap φ)).comp
            ((seriesLinearMap (seriesInv φ)).comp
              (seriesLinearMap (seriesInv (seriesInv φ)))) := by rw [hright2, LinearMap.comp_id]
      _ = (seriesLinearMap (seriesInv φ)).comp
            (((seriesLinearMap φ).comp (seriesLinearMap (seriesInv φ))).comp
              (seriesLinearMap (seriesInv (seriesInv φ)))) := by simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by rw [hright, LinearMap.id_comp, hright2]
  exact LinearEquiv.ofLinearMap (seriesLinearMap φ) (seriesLinearMap (seriesInv φ)) hright hleft

@[simp] theorem seriesLinearEquiv_apply (φ : ℕ → (M →ₗ[R] M)) (hφ0 : φ 0 = LinearMap.id)
    (x : FormalSeriesModule R M) : seriesLinearEquiv φ hφ0 x = seriesLinearMap φ x := rfl

@[simp] theorem seriesLinearEquiv_symm_apply (φ : ℕ → (M →ₗ[R] M)) (hφ0 : φ 0 = LinearMap.id)
    (x : FormalSeriesModule R M) :
    (seriesLinearEquiv φ hφ0).symm x = seriesLinearMap (seriesInv φ) x := rfl

end SeriesEndomorphisms
end FormalSeriesModule

namespace LieAlgebra
section FormalRigidity
open LieModule.Cohomology FormalSeriesModule
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private theorem coeff_formalBracket_congr_series {μ ν : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    {x y : FormalSeriesModule R L} {N n : ℕ} (hn : n ≤ N) (hμν : ∀ k ≤ N, μ k = ν k) :
    (formalBracket μ x y).coeff n = (formalBracket ν x y).coeff n := by
  simp only [coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb hpb ↦ Finset.sum_congr rfl fun ia hia ↦ ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpb
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hia
  rw [hμν ia.1 (by omega)]

private theorem inl_smul_eq_C_smul (r : R) (x : L) :
    FormalSeriesModule.inl (R := R) (r • x) =
      (PowerSeries.C r : R⟦X⟧) • FormalSeriesModule.inl (R := R) x := by
  rw [← PowerSeries.algebraMap_eq, algebraMap_smul, map_smul]

/-- Pullback of a formal bracket sequence `μ` along an invertible formal endomorphism `φ`
(`φ 0 = id`): `n ↦ (x, y) ↦ (Φ⁻¹ [Φ(x), Φ(y)]_μ).coeff n`. -/
noncomputable def FormalDeformation.conjSeries (μ : ℕ → (L →ₗ[R] L →ₗ[R] L))
    (φ : ℕ → (L →ₗ[R] L)) (hφ0 : φ 0 = LinearMap.id) : ℕ → (L →ₗ[R] L →ₗ[R] L) :=
  fun n ↦
    { toFun x :=
        { toFun y :=
            ((seriesLinearEquiv φ hφ0).symm
              (formalBracket μ (seriesLinearMap φ (FormalSeriesModule.inl x))
                (seriesLinearMap φ (FormalSeriesModule.inl y)))).coeff n
          map_add' _ _ := by simp
          map_smul' r y := by
            rw [inl_smul_eq_C_smul, map_smul, map_smul, map_smul, ← PowerSeries.algebraMap_eq,
              algebraMap_smul, coeff_smul_base]; rfl }
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp
      map_smul' r x := LinearMap.ext fun y ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [inl_smul_eq_C_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul,
          ← PowerSeries.algebraMap_eq, algebraMap_smul, coeff_smul_base] }

private theorem conjSeries_apply (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (φ : ℕ → (L →ₗ[R] L))
    (hφ0 : φ 0 = LinearMap.id) (n : ℕ) (x y : L) :
    FormalDeformation.conjSeries μ φ hφ0 n x y =
      ((seriesLinearEquiv φ hφ0).symm
        (formalBracket μ (seriesLinearMap φ (FormalSeriesModule.inl x))
          (seriesLinearMap φ (FormalSeriesModule.inl y)))).coeff n := rfl

private theorem formalBracket_conjSeries (μ : ℕ → (L →ₗ[R] L →ₗ[R] L))
    (φ : ℕ → (L →ₗ[R] L)) (hφ0 : φ 0 = LinearMap.id) (u v : FormalSeriesModule R L) :
    formalBracket (FormalDeformation.conjSeries μ φ hφ0) u v =
      (seriesLinearEquiv φ hφ0).symm
        (formalBracket μ (seriesLinearMap φ u) (seriesLinearMap φ v)) := by
  set e := seriesLinearEquiv φ hφ0
  let B₁ := formalBracket (FormalDeformation.conjSeries μ φ hφ0)
  let B₂ : FormalSeriesModule R L →ₗ[R⟦X⟧] FormalSeriesModule R L →ₗ[R⟦X⟧]
      FormalSeriesModule R L :=
    { toFun a := e.symm.toLinearMap.comp ((formalBracket μ (e a)).comp e.toLinearMap)
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := LinearMap.ext fun _ ↦ by simp }
  have hinl (x y : L) :
      B₁ (FormalSeriesModule.inl x) (FormalSeriesModule.inl y) =
        B₂ (FormalSeriesModule.inl x) (FormalSeriesModule.inl y) :=
    FormalSeriesModule.ext fun n ↦ by
      rw [coeff_formalBracket_inl]; exact conjSeries_apply μ φ hφ0 n x y
  have htrunc (N : ℕ) : B₁ (trunc N u) (trunc N v) = B₂ (trunc N u) (trunc N v) := by
    simp only [trunc_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, hinl]
  refine FormalSeriesModule.ext fun n ↦ ?_
  change (B₁ u v).coeff n = (B₂ u v).coeff n
  have h1 : (B₁ u v).coeff n = (B₁ (trunc n u) (trunc n v)).coeff n :=
    coeff_formalBracket_congr_of_le le_rfl
      (fun k hk ↦ (coeff_trunc_of_le hk u).symm) (fun k hk ↦ (coeff_trunc_of_le hk v).symm)
  have h2 : (B₂ u v).coeff n = (B₂ (trunc n u) (trunc n v)).coeff n := by
    change (seriesLinearMap (seriesInv φ) (formalBracket μ (seriesLinearMap φ u)
        (seriesLinearMap φ v))).coeff n =
      (seriesLinearMap (seriesInv φ) (formalBracket μ (seriesLinearMap φ (trunc n u))
        (seriesLinearMap φ (trunc n v)))).coeff n
    refine coeff_seriesLinearMap_congr_of_le le_rfl (fun _ _ ↦ rfl) fun k hk ↦ ?_
    exact coeff_formalBracket_congr_of_le hk
      (fun j hj ↦ coeff_seriesLinearMap_congr_of_le hj (fun _ _ ↦ rfl)
        (fun l hl ↦ (coeff_trunc_of_le hl u).symm))
      (fun j hj ↦ coeff_seriesLinearMap_congr_of_le hj (fun _ _ ↦ rfl)
        (fun l hl ↦ (coeff_trunc_of_le hl v).symm))
  rw [h1, h2, htrunc n]

private theorem isFormalDeformation_conjSeries {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    (hμ : IsFormalDeformation μ) (φ : ℕ → (L →ₗ[R] L)) (hφ0 : φ 0 = LinearMap.id) :
    IsFormalDeformation (FormalDeformation.conjSeries μ φ hφ0) := by
  have hB : IsLieBracket (formalBracket (FormalDeformation.conjSeries μ φ hφ0)) := by
    have hμB := hμ.isLieBracket_formalBracket
    have hcancel (a : FormalSeriesModule R L) :
        seriesLinearMap φ ((seriesLinearEquiv φ hφ0).symm a) = a :=
      (seriesLinearEquiv φ hφ0).apply_symm_apply a
    refine ⟨fun u ↦ by rw [formalBracket_conjSeries, hμB.1, map_zero], fun u v w ↦ ?_⟩
    simp only [formalBracket_conjSeries, hcancel, ← map_add]; rw [hμB.2, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    rw [conjSeries_apply, seriesLinearEquiv_symm_apply]
    simp [coeff_seriesLinearMap, coeff_formalBracket, hφ0, hμ.zero_eq]
  · intro n x
    have h := congrArg (fun s : FormalSeriesModule R L ↦ s.coeff n)
      (hB.1 (FormalSeriesModule.inl x))
    rwa [coeff_formalBracket_inl, coeff_zero] at h
  · intro n x y z
    have hterm (a b c : L) :
        (formalBracket (FormalDeformation.conjSeries μ φ hφ0) (FormalSeriesModule.inl a)
          (formalBracket (FormalDeformation.conjSeries μ φ hφ0) (FormalSeriesModule.inl b)
            (FormalSeriesModule.inl c))).coeff n =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            FormalDeformation.conjSeries μ φ hφ0 ij.1 a
              (FormalDeformation.conjSeries μ φ hφ0 ij.2 b c) := by
      rw [coeff_formalBracket]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [coeff_formalBracket_inl, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_eq_single ij.1]
      · simp
      · intro k hk hki
        have hnk : ij.1 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
        simp [hnk]
      · simp
    have h := congrArg (fun s : FormalSeriesModule R L ↦ s.coeff n)
      (hB.2 (FormalSeriesModule.inl x) (FormalSeriesModule.inl y) (FormalSeriesModule.inl z))
    simp only [coeff_add, hterm, coeff_zero, ← Finset.sum_add_distrib] at h
    exact h

private theorem formalDeformation_leading_mem_twoCocycle {ν : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    (hν : IsFormalDeformation ν) {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ k, 1 ≤ k → k < m → ν k = 0) : d₂₃ R L L ⟨ν m, hν.alt m⟩ = 0 := by
  ext x y z
  rw [d₂₃_eq_cyclic_sum, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  have hjac := hν.jacobi m x y z
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self] at hjac
  have h0 :
      (∑ k ∈ Finset.range m,
        (ν k x (ν (m - k) y z) + ν k y (ν (m - k) z x) + ν k z (ν (m - k) x y))) =
      ν 0 x (ν m y z) + ν 0 y (ν m z x) + ν 0 z (ν m x y) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0; rw [Finset.mem_range] at hk; rw [hvan k (by omega) hk]; simp
    · intro h0'; exact (h0' (Finset.mem_range.mpr (by omega))).elim
  rw [h0, hν.zero_eq] at hjac
  change ⁅x, ν m y z⁆ + ⁅y, ν m z x⁆ + ⁅z, ν m x y⁆ + ν m x ⁅y, z⁆ + ν m y ⁅z, x⁆ +
    ν m z ⁅x, y⁆ = 0
  simpa [ad_apply, add_assoc] using hjac

private def singleShear (m : ℕ) (f : L →ₗ[R] L) : ℕ → (L →ₗ[R] L) :=
  fun k ↦ if k = 0 then LinearMap.id else if k = m then -f else 0

private theorem singleShear_zero (m : ℕ) (f : L →ₗ[R] L) :
    singleShear m f 0 = LinearMap.id := by simp [singleShear]

private theorem singleShear_eq_zero {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (f : L →ₗ[R] L) :
    singleShear m f k = 0 := by
  simp [singleShear, Nat.ne_of_gt hk1, Nat.ne_of_lt hkm]

private theorem singleShear_self {m : ℕ} (hm : 1 ≤ m) (f : L →ₗ[R] L) :
    singleShear m f m = -f := by
  simp [singleShear, Nat.ne_of_gt hm]

private theorem coeff_seriesInv_singleShear_lt {m k : ℕ} (hkm : k < m)
    (f : L →ₗ[R] L) (u : FormalSeriesModule R L) :
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).symm u).coeff k = u.coeff k := by
  have hlt (v : FormalSeriesModule R L) :
      (seriesLinearMap (singleShear m f) v).coeff k = v.coeff k := by
    rw [coeff_seriesLinearMap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0]
    · simp [singleShear_zero]
    · intro j hj hj0
      rw [Finset.mem_range_succ_iff] at hj
      rw [singleShear_eq_zero (m := m) (k := j) (by omega) (by omega) f]; simp
    · simp
  have heq := congrArg (fun s : FormalSeriesModule R L ↦ s.coeff k)
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).apply_symm_apply u)
  rwa [seriesLinearEquiv_apply, hlt] at heq

private theorem coeff_seriesInv_singleShear_self {m : ℕ} (hm : 1 ≤ m)
    (f : L →ₗ[R] L) (u : FormalSeriesModule R L) :
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).symm u).coeff m =
      u.coeff m + f (u.coeff 0) := by
  have hself (v : FormalSeriesModule R L) :
      (seriesLinearMap (singleShear m f) v).coeff m = v.coeff m - f (v.coeff 0) := by
    rw [coeff_seriesLinearMap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, singleShear_self hm, Finset.sum_eq_single 0]
    · simp [singleShear_zero, sub_eq_add_neg]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [singleShear_eq_zero (m := m) (k := j) (by omega) hj f]; simp
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  have heq := congrArg (fun s : FormalSeriesModule R L ↦ s.coeff m)
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).apply_symm_apply u)
  rw [seriesLinearEquiv_apply, hself, coeff_seriesInv_singleShear_lt (k := 0) (by omega)] at heq
  exact eq_add_of_sub_eq heq

private theorem formalDeformation_cancel_step {ν : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    (hν : IsFormalDeformation ν) {m : ℕ} (hm : 1 ≤ m) (hvan : ∀ k, 1 ≤ k → k < m → ν k = 0)
    (f : oneCochain R L L) (hf : d₁₂ R L L f = ⟨ν m, hν.alt m⟩) :
    ∀ k, 1 ≤ k → k ≤ m →
      FormalDeformation.conjSeries ν (singleShear m f) (singleShear_zero m f) k = 0 := by
  have hbr_zero (x y : L) :
      (formalBracket ν (seriesLinearMap (singleShear m f) (FormalSeriesModule.inl x))
        (seriesLinearMap (singleShear m f) (FormalSeriesModule.inl y))).coeff 0 = ⁅x, y⁆ := by
    simp [coeff_formalBracket, singleShear_zero, hν.zero_eq]
  have hbr_lt (x y : L) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
      (formalBracket ν (seriesLinearMap (singleShear m f) (FormalSeriesModule.inl x))
        (seriesLinearMap (singleShear m f) (FormalSeriesModule.inl y))).coeff k = 0 := by
    rw [coeff_formalBracket]
    refine Finset.sum_eq_zero fun pb hpb ↦ Finset.sum_eq_zero fun ia hia ↦ ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpb
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hia
    rw [coeff_seriesLinearMap_inl, coeff_seriesLinearMap_inl]
    by_cases hi : ia.1 = 0
    · by_cases ha : ia.2 = 0
      · rw [singleShear_eq_zero (m := m) (k := pb.2) (by omega) (by omega) f]; simp
      · rw [singleShear_eq_zero (m := m) (k := ia.2) (by omega) (by omega) f]; simp
    · rw [hvan ia.1 (by omega) (by omega)]; simp
  have hbr_m (x y : L) :
      (formalBracket ν (seriesLinearMap (singleShear m f) (FormalSeriesModule.inl x))
        (seriesLinearMap (singleShear m f) (FormalSeriesModule.inl y))).coeff m =
        ν m x y - ⁅x, f y⁆ + ⁅y, f x⁆ := by
    rw [coeff_formalBracket, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, coeff_seriesLinearMap_inl, singleShear_zero,
      LinearMap.id_apply]
    have hfirst :
        (∑ k ∈ Finset.range m, ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal k,
          ν ia.1 ((seriesLinearMap (singleShear m f) (FormalSeriesModule.inl x)).coeff ia.2)
            ((seriesLinearMap (singleShear m f) (FormalSeriesModule.inl y)).coeff (m - k))) =
          -⁅x, f y⁆ := by
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          coeff_seriesLinearMap_inl, singleShear_zero, LinearMap.id_apply, singleShear_self hm,
          LinearMap.neg_apply, hν.zero_eq]
        change ⁅x, -f y⁆ = -⁅x, f y⁆; exact lie_neg x (f y)
      · intro k hk hk0; rw [Finset.mem_range] at hk
        refine Finset.sum_eq_zero fun ia _ ↦ ?_
        rw [coeff_seriesLinearMap_inl, coeff_seriesLinearMap_inl,
          singleShear_eq_zero (m := m) (k := m - k) (by omega) (by omega) f]; simp
      · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
    rw [hfirst, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.sub_self, coeff_seriesLinearMap_inl, singleShear_zero, LinearMap.id_apply]
    have hsecond :
        (∑ k ∈ Finset.range m,
          ν k ((seriesLinearMap (singleShear m f) (FormalSeriesModule.inl x)).coeff (m - k)) y) =
          ⁅y, f x⁆ := by
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, coeff_seriesLinearMap_inl, singleShear_self hm,
          LinearMap.neg_apply, hν.zero_eq]
        change ⁅-f x, y⁆ = ⁅y, f x⁆; rw [neg_lie, ← lie_skew y (f x)]
      · intro k hk hk0; rw [Finset.mem_range] at hk; rw [hvan k (by omega) hk]; simp
      · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
    rw [hsecond]; abel
  intro k hk1 hkm; ext x y
  rw [conjSeries_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · rw [coeff_seriesInv_singleShear_self hm, hbr_m, hbr_zero]
    have hxy : ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ = ν k x y :=
      congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
        (congrArg Subtype.val hf)) x)) y
    rw [← hxy]; abel
  · rw [coeff_seriesInv_singleShear_lt hlt, hbr_lt x y hk1 hlt]

private structure RigidityStep (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (m : ℕ) where
  ν : ℕ → (L →ₗ[R] L →ₗ[R] L)
  hν : IsFormalDeformation ν
  hvan : ∀ k, 1 ≤ k → k ≤ m → ν k = 0
  φ : ℕ → (L →ₗ[R] L)
  hφ0 : φ 0 = LinearMap.id
  hintertwine : ∀ u v : FormalSeriesModule R L,
    seriesLinearMap φ (formalBracket ν u v) =
      formalBracket μ (seriesLinearMap φ u) (seriesLinearMap φ v)

/-- **Formal power-series rigidity**: if `IsInfinitesimallyRigid R L` (every adjoint `2`-cocycle
is a coboundary), then every formal power-series deformation `hμ : IsFormalDeformation μ` over
`R⟦X⟧` is Lie-isomorphic to the undeformed formal Lie algebra
`FormalDeformation isFormalDeformation_trivialFormalSeries` via an `R⟦X⟧`-Lie equivalence `Φ`
induced by a formal series `φ : ℕ → (L →ₗ[R] L)` with `φ 0 = id` (in particular having constant
term `id`). -/
theorem exists_lieEquiv_trivialFormalSeries_of_isInfinitesimallyRigid
    (hrigid : IsInfinitesimallyRigid R L)
    {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)} (hμ : IsFormalDeformation μ) :
    ∃ (φ : ℕ → (L →ₗ[R] L))
      (Φ : FormalDeformation (isFormalDeformation_trivialFormalSeries (R := R) (L := L)) ≃ₗ⁅R⟦X⟧⁆
        FormalDeformation hμ),
      φ 0 = LinearMap.id ∧
      (∀ u, (Φ u).toVal = seriesLinearMap φ u.toVal) ∧
      (∀ x : L, (Φ (FormalDeformation.inl _ x)).toVal.coeff 0 = x) := by
  have hstep_fn : ∀ (m : ℕ) (s : RigidityStep μ m),
      { s' : RigidityStep μ (m + 1) // ∀ k ≤ m, s'.φ k = s.φ k } := fun m s ↦ by
    have hcoc : d₂₃ R L L ⟨s.ν (m + 1), s.hν.alt (m + 1)⟩ = 0 :=
      formalDeformation_leading_mem_twoCocycle s.hν (Nat.succ_pos m)
        (fun k hk1 hkl ↦ s.hvan k hk1 (Nat.lt_succ_iff.mp hkl))
    have hex := (isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero R L).mp hrigid
      ⟨s.ν (m + 1), s.hν.alt (m + 1)⟩ hcoc
    let f : oneCochain R L L := Classical.choose hex
    have hf : d₁₂ R L L f = ⟨s.ν (m + 1), s.hν.alt (m + 1)⟩ := Classical.choose_spec hex
    let ψ := singleShear (m + 1) f
    have hψ0 : ψ 0 = LinearMap.id := singleShear_zero (m + 1) f
    refine ⟨⟨FormalDeformation.conjSeries s.ν ψ hψ0, isFormalDeformation_conjSeries s.hν ψ hψ0,
      formalDeformation_cancel_step s.hν (Nat.succ_pos m)
        (fun k hk1 hkl ↦ s.hvan k hk1 (Nat.lt_succ_iff.mp hkl)) f hf,
      seriesComp s.φ ψ, by simp [seriesComp, s.hφ0, hψ0], fun u v ↦ ?_⟩, fun k hk ↦ ?_⟩
    · rw [← seriesLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        formalBracket_conjSeries, ← s.hintertwine]
      congr 1; exact (seriesLinearEquiv ψ hψ0).apply_symm_apply _
    · change (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, (s.φ ij.1).comp (ψ ij.2)) = s.φ k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single k]
      · simp [hψ0]
      · intro j hj hjk; rw [Finset.mem_range_succ_iff] at hj; dsimp only [ψ]
        rw [singleShear_eq_zero (m := m + 1) (k := k - j) (by omega) (by omega) f]; simp
      · simp
  let seq : ∀ m : ℕ, RigidityStep μ m :=
    Nat.rec
      ⟨μ, hμ, fun k hk1 hk0 ↦ (Nat.not_succ_le_zero _ (hk1.trans hk0)).elim,
        seriesId, rfl, fun u v ↦ by simp⟩
      fun m s ↦ (hstep_fn m s).val
  have hstab (n m : ℕ) (hnm : n ≤ m) : (seq m).φ n = (seq n).φ n := by
    induction m with
    | zero => obtain rfl := Nat.le_zero.mp hnm; rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · rw [(hstep_fn m (seq m)).property n (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]
  let φ_lim : ℕ → (L →ₗ[R] L) := fun n ↦ (seq n).φ n
  have hφ_lim0 : φ_lim 0 = LinearMap.id := (seq 0).hφ0
  have hintertwine_lim (u v : FormalSeriesModule R L) :
      seriesLinearMap φ_lim (formalBracket (trivialFormalSeries (R := R) (L := L)) u v) =
        formalBracket μ (seriesLinearMap φ_lim u) (seriesLinearMap φ_lim v) := by
    refine FormalSeriesModule.ext fun n ↦ ?_
    have hφ_eq (k : ℕ) (hk : k ≤ n) : φ_lim k = (seq n).φ k := (hstab k n hk).symm
    have hν_eq (k : ℕ) (hk : k ≤ n) : trivialFormalSeries (R := R) (L := L) k = (seq n).ν k := by
      cases k with
      | zero => exact ((seq n).hν.zero_eq).symm
      | succ k => exact ((seq n).hvan (k + 1) (Nat.succ_pos k) hk).symm
    calc (seriesLinearMap φ_lim (formalBracket (trivialFormalSeries (R := R) (L := L)) u v)).coeff n
        = (seriesLinearMap (seq n).φ (formalBracket (seq n).ν u v)).coeff n :=
            coeff_seriesLinearMap_congr_of_le le_rfl hφ_eq fun k hk ↦
              coeff_formalBracket_congr_series hk hν_eq
      _ = (formalBracket μ (seriesLinearMap (seq n).φ u) (seriesLinearMap (seq n).φ v)).coeff n :=
            congrArg (fun s : FormalSeriesModule R L ↦ s.coeff n) ((seq n).hintertwine u v)
      _ = (formalBracket μ (seriesLinearMap φ_lim u) (seriesLinearMap φ_lim v)).coeff n :=
            coeff_formalBracket_congr_of_le le_rfl
              (fun k hk ↦ (coeff_seriesLinearMap_congr_of_le hk hφ_eq (fun _ _ ↦ rfl)).symm)
              (fun k hk ↦ (coeff_seriesLinearMap_congr_of_le hk hφ_eq (fun _ _ ↦ rfl)).symm)
  let Φ : FormalDeformation (isFormalDeformation_trivialFormalSeries (R := R) (L := L)) ≃ₗ⁅R⟦X⟧⁆
      FormalDeformation hμ :=
    { (FormalDeformation.linearEquivSeries _).trans
        ((seriesLinearEquiv φ_lim hφ_lim0).trans (FormalDeformation.linearEquivSeries hμ).symm) with
      map_lie' {u v} := OfLieBracket.ext (hintertwine_lim u.toVal v.toVal) }
  refine ⟨φ_lim, Φ, hφ_lim0, fun _ ↦ rfl, fun x ↦ ?_⟩
  change (seriesLinearMap φ_lim (FormalSeriesModule.inl x)).coeff 0 = x
  rw [coeff_seriesLinearMap_inl, hφ_lim0, LinearMap.id_apply]

end FormalRigidity

section RigidityWitnesses
open LieModule.Cohomology

/-- **Positive witness (rank-one abelian Lie algebra)**: `OfLieBracket (isLieBracket_zero (V := R))`
is infinitesimally rigid over every commutative ring `R`, since every alternating `2`-cochain on a
cyclic `R`-module vanishes identically. -/
theorem isInfinitesimallyRigid_ofLieBracket_zero_self (R : Type*) [CommRing R] :
    IsInfinitesimallyRigid R (OfLieBracket (isLieBracket_zero (R := R) (V := R))) := by
  rw [isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero]
  intro c _; refine ⟨0, ?_⟩; ext x y
  have h1 : x = x.toVal • OfLieBracket.ofVal (hμ := isLieBracket_zero (R := R) (V := R)) (1 : R) :=
    OfLieBracket.ext (by simp)
  have h2 : y = y.toVal • OfLieBracket.ofVal (hμ := isLieBracket_zero (R := R) (V := R)) (1 : R) :=
    OfLieBracket.ext (by simp)
  rw [h1, h2]; simp

/-- **Positive witness (2-dimensional Frobenius Lie algebra `aff₁(R)`)**: `AffineLine R` is
infinitesimally rigid over every commutative ring `R`. -/
theorem isInfinitesimallyRigid_affineLine (R : Type*) [CommRing R] :
    IsInfinitesimallyRigid R (TauCeti.LieAlgebra.AffineLine R) := by
  open TauCeti.LieAlgebra in
  rw [isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero]
  intro c _
  let e : AffineLine R := AffineLine.dilation R
  let t : AffineLine R := AffineLine.translation R
  let a : R := (c e t).1; let b : R := (c e t).2
  let f : oneCochain R (AffineLine R) (AffineLine R) :=
    { toFun x := (b * x.1 - a * x.2, 0)
      map_add' _ _ := by ext <;> simp; ring
      map_smul' _ _ := by ext <;> simp; ring }
  refine ⟨f, Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)⟩
  have hfet : d₁₂ R (AffineLine R) (AffineLine R) f e t = c e t := by
    rw [d₁₂_apply_apply]; ext <;> simp [e, t, f, a, b]
  change d₁₂ R (AffineLine R) (AffineLine R) f x y = c x y
  have hx : x = x.1 • e + x.2 • t := by ext <;> simp [e, t]
  have hy : y = y.1 • e + y.2 • t := by ext <;> simp [e, t]
  have hskew_c : c t e = -c e t := (twoCochain_skew c e t).symm
  have hskew_d : d₁₂ R (AffineLine R) (AffineLine R) f t e =
      -d₁₂ R (AffineLine R) (AffineLine R) f e t :=
    (twoCochain_skew (d₁₂ R (AffineLine R) (AffineLine R) f) e t).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, twoCochain_alt,
    smul_zero, zero_add, add_zero, hskew_c, hskew_d, hfet]

/-- Any abelian Lie algebra admitting a nonzero alternating `2`-cochain `L × L → L` is not
infinitesimally rigid (every `2`-cochain is a `2`-cocycle, while every `2`-coboundary vanishes). -/
theorem not_isInfinitesimallyRigid_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian L] {c : twoCochain R L L} (hc : c ≠ 0) :
    ¬ IsInfinitesimallyRigid R L := by
  intro hrigid
  have hcoc : d₂₃ R L L c = 0 := by ext x y z; simp [d₂₃_apply, trivial_lie_zero]
  obtain ⟨f, hf⟩ := (isInfinitesimallyRigid_iff_forall_d₂₃_eq_zero R L).mp hrigid c hcoc
  have hd0 : d₁₂ R L L f = 0 := by ext x y; simp [d₁₂_apply_apply, trivial_lie_zero]
  exact hc (hf.symm.trans hd0)

/-- **Negative witness (rank-two abelian Lie algebra)**: over any nontrivial commutative ring `R`,
the 2-dimensional abelian Lie algebra `OfLieBracket (isLieBracket_zero (V := R × R))` is not
infinitesimally rigid. -/
theorem not_isInfinitesimallyRigid_ofLieBracket_zero_prod (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsInfinitesimallyRigid R (OfLieBracket (isLieBracket_zero (R := R) (V := R × R))) := by
  have : IsLieAbelian (OfLieBracket (isLieBracket_zero (R := R) (V := R × R))) :=
    ⟨fun _ _ ↦ OfLieBracket.ext rfl⟩
  let detBilin : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
    LinearMap.mk₂ R (fun x y : R × R ↦ (0, x.1 * y.2 - x.2 * y.1))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
      (fun _ _ _ ↦ Prod.ext (by simp) (by dsimp; ring))
  let e := OfLieBracket.linearEquiv (isLieBracket_zero (R := R) (V := R × R))
  let c : twoCochain R (OfLieBracket (isLieBracket_zero (R := R) (V := R × R)))
      (OfLieBracket (isLieBracket_zero (R := R) (V := R × R))) :=
    ⟨(detBilin.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap,
      fun x ↦ OfLieBracket.ext (Prod.ext rfl (by simp [e, detBilin, mul_comm]))⟩
  refine not_isInfinitesimallyRigid_of_isLieAbelian (c := c) fun h0 ↦ ?_
  have h1 : (c (e.symm (1, 0)) (e.symm (0, 1))).toVal.2 = (1 : R) := by
    change (1 : R) * 1 - 0 * 0 = 1; ring
  have h2 : c (e.symm (1, 0)) (e.symm (0, 1)) = 0 := by rw [h0]; rfl
  rw [h2] at h1
  exact one_ne_zero h1.symm

end RigidityWitnesses
end LieAlgebra
