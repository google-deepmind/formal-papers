module

public import PaperLib.Analysis.HarmonicAnalysis.LocalField.VectorNormHaar
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic

import TauCeti.NumberTheory.LocalField.Unramified.Factorization

/-!
# Unramified Extensions, Residue-Lifted Integral Bases, and Coordinate Isomorphisms

This module proves existence and uniqueness of degree-$n$ unramified extensions of a
nonarchimedean local field $K$, lifts residue bases of $\kappa_L / \kappa_K$ to integral
$\mathcal{O}_K$-bases of $\mathcal{O}_L$ and coordinate equivalences
$\mathcal{U} : K^n \xrightarrow{\sim} L$, establishes the fundamental norm theorem
$|\mathcal{U}(x)|_L = \|x\|_K^n$ and Haar pushforward $\mathcal{U}_* \mu_{K^n} = \mu_L$, and
verifies a concrete witness on `TauCeti.UnramifiedQuadratic` over $\mathbb{Q}_2$, all under
standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.Unramified.isSplittingField`,
  `LocalFieldAnalysis.Unramified.exists_unramifiedExtension_finrank_eq`,
  `LocalFieldAnalysis.Unramified.existsUnique_unramifiedIntermediateField_finrank_eq`,
  `LocalFieldAnalysis.Unramified.nonempty_algEquiv_of_finrank_eq`: existence and uniqueness of
  degree-$n$ unramified extensions.
* `LocalFieldAnalysis.Unramified.exists_integerRing_basis_fin`,
  `LocalFieldAnalysis.Unramified.finrank_eq_of_integerBasis`,
  `LocalFieldAnalysis.Unramified.one_le_of_integerBasis`,
  `LocalFieldAnalysis.Unramified.fieldBasisOfIntegerBasis`,
  `LocalFieldAnalysis.Unramified.fieldBasisOfIntegerBasis_def`,
  `LocalFieldAnalysis.Unramified.fieldBasisOfIntegerBasis_apply`,
  `LocalFieldAnalysis.Unramified.fieldBasisOfIntegerBasis_repr_coe`,
  `LocalFieldAnalysis.Unramified.coordEquiv`, `LocalFieldAnalysis.Unramified.coordEquiv_def`,
  `LocalFieldAnalysis.Unramified.coordEquiv_apply`,
  `LocalFieldAnalysis.Unramified.coordEquiv_single`,
  `LocalFieldAnalysis.Unramified.coordEquiv_symm_apply`: residue-lifted integral bases and
  coordinate linear equivalences $K^n \simeq_K L$.
* `LocalFieldAnalysis.Unramified.normalizedAbsoluteValue_algebraMap`,
  `LocalFieldAnalysis.Unramified.normalizedAbsoluteValue_coordEquiv`,
  `LocalFieldAnalysis.Unramified.normalizedAbsoluteValue_coordEquiv_rpow`,
  `LocalFieldAnalysis.Unramified.localVecNorm_coordEquiv_symm`,
  `LocalFieldAnalysis.Unramified.coordEquiv_mem_integerRing_iff`,
  `LocalFieldAnalysis.Unramified.image_integerBox_coordEquiv`,
  `LocalFieldAnalysis.Unramified.coordEquiv_mem_valuationBall_iff`,
  `LocalFieldAnalysis.Unramified.image_localLatticeBox_coordEquiv`,
  `LocalFieldAnalysis.Unramified.image_localVecSphere_coordEquiv`: fundamental norm identity
  and lattice/sphere correspondence.
* `LocalFieldAnalysis.Unramified.continuous_coordEquiv`,
  `LocalFieldAnalysis.Unramified.continuous_coordEquiv_symm`,
  `LocalFieldAnalysis.Unramified.coordHomeomorph`,
  `LocalFieldAnalysis.Unramified.coordHomeomorph_def`,
  `LocalFieldAnalysis.Unramified.coordHomeomorph_apply`,
  `LocalFieldAnalysis.Unramified.coordHomeomorph_symm_apply`,
  `LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv`,
  `LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv_def`,
  `LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv_apply`,
  `LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv_symm_apply`,
  `LocalFieldAnalysis.Unramified.map_coordEquiv_localVecHaar`,
  `LocalFieldAnalysis.Unramified.map_coordEquiv_symm_localAddHaar`,
  `LocalFieldAnalysis.Unramified.lintegral_coordEquiv`,
  `LocalFieldAnalysis.Unramified.integrable_coordEquiv_iff`,
  `LocalFieldAnalysis.Unramified.integral_coordEquiv`,
  `LocalFieldAnalysis.Unramified.unramifiedQuadratic_basis_witness`: topological equivalences,
  Haar pushforward, change of variables, and $\mathbb{Q}_2(\zeta_3)$ witness.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis.Unramified

open Filter IsLocalRing MeasureTheory Measure Polynomial Set TauCeti Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

/-! ### Existence and Uniqueness of Degree-$n$ Unramified Extensions -/

section ExistenceUniqueness

/-- Every finite unramified extension $L / K$ of degree $n$ is a splitting field over $K$ of the
polynomial $X^{q^n} - X$, where $q = |\kappa_K|$. -/
theorem isSplittingField {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]
    {n : ℕ} (hn : Module.finrank K L = n) :
    IsSplittingField K L (X ^ Nat.card 𝓀[K] ^ n - X) := by
  have hfin := finite_of_valuativeExtension K L
  have hn0 : n ≠ 0 := by rw [← hn]; exact Module.finrank_pos.ne'
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_natCard_pow_inertiaDegree_sub_one K L
  rw [IsUnramified.inertiaDegree_eq_finrank, hn] at hζ
  have hq : 1 < Nat.card 𝓀[K] ^ n := Nat.one_lt_pow hn0 Finite.one_lt_card
  have hsucc : Nat.card 𝓀[K] ^ n = (Nat.card 𝓀[K] ^ n - 1) + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [Polynomial.map_sub, Polynomial.map_pow, map_X, hsucc, pow_succ, ← sub_one_mul]
    exact (C_1 (R := L) ▸ X_pow_sub_one_splits hζ).mul Splits.X
  · have htop : unramifiedExtension K L n = ⊤ := by
      rw [← hn, ← IsUnramified.inertiaDegree_eq_finrank]
      exact IsUnramified.unramifiedExtension_inertiaDegree_eq_top K L
    rw [unramifiedExtension_def] at htop
    exact (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      fun y _ ↦ Algebra.IsAlgebraic.isAlgebraic y).mp htop

/-- For every nonarchimedean local field $K$ and every $n \ge 1$, there exists an unramified
local field extension $L / K$ of degree $n$. -/
theorem exists_unramifiedExtension_finrank_eq.{u} (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L),
      IsUnramified K L ∧ Module.finrank K L = n := by
  obtain ⟨E, ⟨_, hE_unr, hE_deg⟩, _⟩ :=
    existsUnique_isUnramified_finrank_eq K (AlgebraicClosure K) (by omega : n ≠ 0)
  exact ⟨E, inferInstance, finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E,
    finiteIntermediateFieldTopology K (AlgebraicClosure K) E,
    finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) E,
    inferInstance, finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) E,
    hE_unr, hE_deg⟩

/-- Inside `AlgebraicClosure K`, for every $n \ge 1$ there is a unique unramified intermediate
field of degree $n$ over $K$, namely `TauCeti.unramifiedExtension K (AlgebraicClosure K) n`. -/
theorem existsUnique_unramifiedIntermediateField_finrank_eq (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (hn : 1 ≤ n) :
    ∃! E : IntermediateField K (AlgebraicClosure K), ∃ (_ : Module.Finite K E),
      let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E
      let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) E
      have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) E
      have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) E
      IsUnramified K E ∧ Module.finrank K E = n := by
  simpa using existsUnique_isUnramified_finrank_eq K (AlgebraicClosure K) (by omega : n ≠ 0)

/-- Any two finite unramified extensions $L / K$ and $L' / K$ of equal degree over $K$ are
$K$-isomorphic as field extensions ($L \simeq_K L'$). -/
theorem nonempty_algEquiv_of_finrank_eq {K L L' : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [IsUnramified K L] [Field L'] [ValuativeRel L'] [TopologicalSpace L']
    [IsNonarchimedeanLocalField L'] [Algebra K L'] [ValuativeExtension K L']
    [IsUnramified K L'] (h : Module.finrank K L = Module.finrank K L') :
    Nonempty (L ≃ₐ[K] L') := by
  have := isSplittingField (K := K) (L := L) rfl
  have := isSplittingField (K := K) (L := L') h.symm
  exact ⟨(IsSplittingField.algEquiv L (X ^ Nat.card 𝓀[K] ^ Module.finrank K L - X)).trans
    (IsSplittingField.algEquiv L' (X ^ Nat.card 𝓀[K] ^ Module.finrank K L - X)).symm⟩

end ExistenceUniqueness

/-! ### Residue-Lifted Integral Basis and Coordinate Equivalence -/

section CoordinateEquiv

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Every unramified extension $L / K$ of degree $n$ admits a residue $\kappa_K$-basis of
$\kappa_L$ and a lifted integral $\mathcal{O}_K$-basis $B$ of $\mathcal{O}_L$. -/
theorem exists_integerRing_basis_fin [IsUnramified K L] {n : ℕ}
    (hn : Module.finrank K L = n) :
    ∃ (b : Module.Basis (Fin n) 𝓀[K] 𝓀[L]) (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]),
      ∀ i : Fin n, residue 𝒪[L] (B i) = b i := by
  have hres : Module.finrank 𝓀[K] 𝓀[L] = n := by
    rw [← inertiaDegree_def, IsUnramified.inertiaDegree_eq_finrank, hn]
  let b : Module.Basis (Fin n) 𝓀[K] 𝓀[L] :=
    (Module.finBasis 𝓀[K] 𝓀[L]).reindex (finCongr hres)
  obtain ⟨B, hB⟩ := IsUnramified.exists_basis_residue_eq b
  exact ⟨b, B, hB⟩

/-- If $\mathcal{O}_L$ admits a free $\mathcal{O}_K$-basis indexed by $\mathrm{Fin}\,n$, then
$[L : K] = n$. -/
theorem finrank_eq_of_integerBasis {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : Module.finrank K L = n := by
  rw [← finrank_integerRing K L, Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- Any free $\mathcal{O}_K$-basis of $\mathcal{O}_L$ indexed by $\mathrm{Fin}\,n$ satisfies
$1 \le n$. -/
theorem one_le_of_integerBasis {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : 1 ≤ n := by
  have := finite_of_valuativeExtension K L
  rw [← finrank_eq_of_integerBasis B]; exact Module.finrank_pos

/-- Promotion of an integral $\mathcal{O}_K$-basis `B` of $\mathcal{O}_L$ to a $K$-basis of
$L$. -/
noncomputable def fieldBasisOfIntegerBasis {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : Module.Basis (Fin n) K L :=
  let _ := isLocalization_integerRing K L
  let _ : IsLocalizedModule (nonZeroDivisors 𝒪[K])
      (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap :=
    (isLocalizedModule_iff_isLocalization ..).2 ‹_›
  B.ofIsLocalizedModule K (nonZeroDivisors 𝒪[K])
    (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap

/-- Defining formula for `fieldBasisOfIntegerBasis`. -/
theorem fieldBasisOfIntegerBasis_def {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    fieldBasisOfIntegerBasis B =
      (let _ := isLocalization_integerRing K L
       let _ : IsLocalizedModule (nonZeroDivisors 𝒪[K])
           (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap :=
         (isLocalizedModule_iff_isLocalization ..).2 ‹_›
       B.ofIsLocalizedModule K (nonZeroDivisors 𝒪[K])
         (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap) := by rfl

/-- Each basis vector of `fieldBasisOfIntegerBasis B` is `(B i : L)`. -/
@[simp, grind =] theorem fieldBasisOfIntegerBasis_apply {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (i : Fin n) :
    fieldBasisOfIntegerBasis B i = (B i : L) := by
  let _ := isLocalization_integerRing K L
  have : IsLocalizedModule (nonZeroDivisors 𝒪[K])
      (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap :=
    (isLocalizedModule_iff_isLocalization ..).2 ‹_›
  exact B.ofIsLocalizedModule_apply K (nonZeroDivisors 𝒪[K]) _ i

/-- Coordinates of $(m : L)$ in `fieldBasisOfIntegerBasis B` are `B.repr m` coerced to $K$. -/
@[simp, grind =] theorem fieldBasisOfIntegerBasis_repr_coe {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (m : 𝒪[L]) (i : Fin n) :
    (fieldBasisOfIntegerBasis B).repr (m : L) i = (B.repr m i : K) := by
  let _ := isLocalization_integerRing K L
  have : IsLocalizedModule (nonZeroDivisors 𝒪[K])
      (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap :=
    (isLocalizedModule_iff_isLocalization ..).2 ‹_›
  exact B.ofIsLocalizedModule_repr_apply K (nonZeroDivisors 𝒪[K]) _ m i

/-- The $K$-linear coordinate isomorphism $\mathcal{U} : K^n \xrightarrow{\sim} L$ attached to an
integral $\mathcal{O}_K$-basis `B` of $\mathcal{O}_L$. -/
noncomputable def coordEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : (Fin n → K) ≃ₗ[K] L :=
  (fieldBasisOfIntegerBasis B).equivFun.symm

/-- Defining formula for `coordEquiv`. -/
theorem coordEquiv_def {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    coordEquiv B = (fieldBasisOfIntegerBasis B).equivFun.symm := by rfl

/-- Evaluation formula for `coordEquiv B` as a linear combination of `(B i : L)`. -/
theorem coordEquiv_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (x : Fin n → K) : coordEquiv B x = ∑ i : Fin n, x i • (B i : L) := by
  rw [coordEquiv_def, Module.Basis.equivFun_symm_apply]; simp

/-- Action of `coordEquiv B` on a single-coordinate vector `Pi.single i a`. -/
@[simp, grind =] theorem coordEquiv_single {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (i : Fin n) (a : K) :
    coordEquiv B (Pi.single i a) = a • (B i : L) := by
  rw [coordEquiv_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Inverse coordinate formula for `(coordEquiv B).symm`. -/
theorem coordEquiv_symm_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (y : L) (i : Fin n) :
    (coordEquiv B).symm y i = (fieldBasisOfIntegerBasis B).repr y i := by rfl

end CoordinateEquiv

/-! ### Fundamental Norm Theorem and Lattice Correspondence -/

section NormTheorem

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- In an unramified extension $L / K$, $|a|_L = |a|_K^{[L : K]}$ for every $a \in K$. -/
@[simp, grind =] theorem normalizedAbsoluteValue_algebraMap (a : K) :
    normalizedAbsoluteValue L (algebraMap K L a) =
      normalizedAbsoluteValue K a ^ Module.finrank K L := by
  have := finite_of_valuativeExtension K L
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Module.finrank_pos.ne']
  · set au : Kˣ := Units.mk0 a ha
    have hval : (Units.map (algebraMap K L : K →* L) au : L) = algebraMap K L a := rfl
    rw [← hval, normalizedAbsoluteValue_coe, IsUnramified.normalizedValuation_algebraMap,
      natCard_residueField K L, IsUnramified.inertiaDegree_eq_finrank]
    have hau : normalizedAbsoluteValue K a =
        (Nat.card 𝓀[K] : ℚ≥0) ^ (-(normalizedValuation K au).toAdd) := by
      simpa [au] using normalizedAbsoluteValue_coe au
    rw [hau, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- **Fundamental norm theorem for unramified coordinates**: for every integral
$\mathcal{O}_K$-basis `B` of $\mathcal{O}_L$ and every $x \in K^n$,
$|\mathcal{U}(x)|_L = \|x\|_K^n$. -/
@[simp, grind =] theorem normalizedAbsoluteValue_coordEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    normalizedAbsoluteValue L (coordEquiv B x) = localVecNorm K x ^ n := by
  have hn1 : 1 ≤ n := one_le_of_integerBasis B
  have hfin : Module.finrank K L = n := finrank_eq_of_integerBasis B
  rcases eq_or_ne x 0 with rfl | hx
  · simp [show n ≠ 0 by omega]
  · obtain ⟨i₀, hi₀⟩ := exists_coord_localVecNorm_eq hn1 x
    have hnorm0 : localVecNorm K x ≠ 0 := mt localVecNorm_eq_zero_iff.mp hx
    have hxi0 : x i₀ ≠ 0 := fun h0 ↦ hnorm0 (by rw [h0, map_zero] at hi₀; exact hi₀.symm)
    set y : Fin n → K := (x i₀)⁻¹ • x
    have hxy : x = x i₀ • y := by simp [y, smul_smul, hxi0]
    have hy_mem : ∀ i : Fin n, y i ∈ 𝒪[K] := fun i ↦ by
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
      simp only [y, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
      rw [hi₀, inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hnorm0), mul_one]
      exact normalizedAbsoluteValue_le_localVecNorm x i
    set yO : Fin n → 𝒪[K] := fun i ↦ ⟨y i, hy_mem i⟩
    have hyO_i0 : yO i₀ = 1 := Subtype.ext (by simp [yO, y, inv_mul_cancel₀ hxi0])
    set uO : 𝒪[L] := ∑ i : Fin n, yO i • B i
    have huO_coe : (uO : L) = coordEquiv B y := by
      rw [coordEquiv_apply]
      change 𝒪[L].subtype (∑ i : Fin n, yO i • B i) = _
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((yO i • B i : 𝒪[L]) : L) = y i • (B i : L)
      rw [Algebra.smul_def, Algebra.smul_def, Subring.coe_mul,
        Valuation.HasExtension.val_algebraMap]
    have hrepr : B.repr uO i₀ = 1 := by dsimp only [uO]; rw [B.repr_sum_self, hyO_i0]
    have huO_unit : IsUnit uO :=
      (IsUnramified.isUnit_iff_exists_isUnit_repr B uO).mpr ⟨i₀, hrepr ▸ isUnit_one⟩
    have hy_abs : normalizedAbsoluteValue L (coordEquiv B y) = 1 := by
      rw [← huO_coe, ← huO_unit.unit_spec]
      exact normalizedAbsoluteValue_coe_unit huO_unit.unit
    conv_lhs => rw [hxy, map_smul, Algebra.smul_def, map_mul, hy_abs, mul_one,
      normalizedAbsoluteValue_algebraMap, hfin]
    rw [hi₀]

/-- Real root form of the fundamental norm theorem: $|\mathcal{U}(x)|_L^{1/n} = \|x\|_K$. -/
theorem normalizedAbsoluteValue_coordEquiv_rpow {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    (normalizedAbsoluteValue L (coordEquiv B x) : ℝ) ^ ((1 : ℝ) / n) =
      localVecNorm K x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast one_le_of_integerBasis B
  rw [normalizedAbsoluteValue_coordEquiv, NNRat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (NNRat.cast_nonneg _), one_div, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- Inverse form of the fundamental norm theorem: $\|\mathcal{U}^{-1}(y)\|_K^n = |y|_L$. -/
theorem localVecNorm_coordEquiv_symm {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (y : L) :
    localVecNorm K ((coordEquiv B).symm y) ^ n = normalizedAbsoluteValue L y := by
  rw [← normalizedAbsoluteValue_coordEquiv B ((coordEquiv B).symm y),
    LinearEquiv.apply_symm_apply]

/-- An element $\mathcal{U}(x)$ lies in $\mathcal{O}_L$ if and only if
$x \in \mathcal{O}_K^n$. -/
theorem coordEquiv_mem_integerRing_iff {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    coordEquiv B x ∈ 𝒪[L] ↔ x ∈ integerBox K (Fin n) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (one_le_of_integerBasis B)
  rw [mem_integer_iff_normalizedAbsoluteValue_le_one, normalizedAbsoluteValue_coordEquiv,
    mem_integerBox_iff_localVecNorm_le_one, pow_le_one_iff_of_nonneg zero_le hn0]

/-- The coordinate map $\mathcal{U}$ maps $\mathcal{O}_K^n$ bijectively onto
$\mathcal{O}_L$. -/
theorem image_integerBox_coordEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    coordEquiv B '' integerBox K (Fin n) = (𝒪[L] : Set L) := by
  ext y; obtain ⟨x, rfl⟩ := (coordEquiv B).surjective y
  rw [(coordEquiv B).injective.mem_set_image]
  exact (coordEquiv_mem_integerRing_iff B x).symm

/-- An element $\mathcal{U}(x)$ lies in `valuationBall L k` iff $x \in$
`localLatticeBox K n k`. -/
theorem coordEquiv_mem_valuationBall_iff {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (k : ℤ) (x : Fin n → K) :
    coordEquiv B x ∈ valuationBall L k ↔ x ∈ localLatticeBox K n k := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (one_le_of_integerBasis B)
  have hfin : Module.finrank K L = n := finrank_eq_of_integerBasis B
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, normalizedAbsoluteValue_coordEquiv,
    mem_localLatticeBox_iff_localVecNorm_le, natCard_residueField K L,
    IsUnramified.inertiaDegree_eq_finrank, hfin, Nat.cast_pow,
    ← zpow_natCast (Nat.card 𝓀[K] : ℚ≥0) n, ← zpow_mul, mul_comm (n : ℤ) (-k), zpow_mul,
    zpow_natCast]
  exact pow_le_pow_iff_left₀ zero_le zero_le hn0

/-- The coordinate map $\mathcal{U}$ maps `localLatticeBox K n k` onto `valuationBall L k`. -/
theorem image_localLatticeBox_coordEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (k : ℤ) :
    coordEquiv B '' (localLatticeBox K n k : Set (Fin n → K)) = valuationBall L k := by
  ext y; obtain ⟨x, rfl⟩ := (coordEquiv B).surjective y
  rw [(coordEquiv B).injective.mem_set_image]
  exact (coordEquiv_mem_valuationBall_iff B k x).symm

/-- The coordinate map $\mathcal{U}$ maps `localVecSphere K n k` onto `valuationSphere L k`. -/
theorem image_localVecSphere_coordEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (k : ℤ) :
    coordEquiv B '' localVecSphere K n k = valuationSphere L k := by
  rw [localVecSphere_eq_sdiff, valuationSphere_eq_sdiff,
    Set.image_sdiff (coordEquiv B).injective,
    image_localLatticeBox_coordEquiv B k, image_localLatticeBox_coordEquiv B (k + 1)]

end NormTheorem

/-! ### Topological Equivalence and Haar Measure Preservation -/

section HomeomorphAndHaar

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

private lemma exists_valuationBall_subset_of_mem_nhds_zero_aux {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {U : Set F}
    (hU : U ∈ 𝓝 (0 : F)) : ∃ k : ℤ, valuationBall F k ⊆ U := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero F).mem_iff.mp hU
  obtain ⟨k, hk⟩ :=
    exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation F) hϖ) γ
  refine ⟨k, fun x hx ↦ hγ ?_⟩
  rw [← image_maximalIdeal_pow_eq_valuationBall k] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact ((hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation F) k).le hy).trans_lt hk

private lemma isOpen_valuationBall_aux {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (k : ℤ) :
    IsOpen (valuationBall F k) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ k ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ k : Fˣ).ne_zero)

/-- Continuity of `coordEquiv B`. -/
@[fun_prop] theorem continuous_coordEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : Continuous (coordEquiv B) := by
  refine continuous_of_continuousAt_zero (coordEquiv B).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]; intro U hU
  obtain ⟨k, hk⟩ := exists_valuationBall_subset_of_mem_nhds_zero_aux hU
  exact mem_of_superset ((isOpen_localLatticeBox n k).mem_nhds (localLatticeBox K n k).zero_mem)
    fun x hx ↦ hk ((coordEquiv_mem_valuationBall_iff B k x).mpr hx)

/-- Continuity of `(coordEquiv B).symm`. -/
@[fun_prop] theorem continuous_coordEquiv_symm {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : Continuous (coordEquiv B).symm := by
  refine continuous_of_continuousAt_zero (coordEquiv B).symm.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]; intro V hV
  obtain ⟨k, hk⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hV
  refine mem_of_superset ((isOpen_valuationBall_aux k).mem_nhds (zero_mem_valuationBall k))
    fun y hy ↦ hk ?_
  rw [SetLike.mem_coe, ← coordEquiv_mem_valuationBall_iff B k]
  change coordEquiv B ((coordEquiv B).symm y) ∈ valuationBall L k
  rwa [LinearEquiv.apply_symm_apply]

/-- The coordinate homeomorphism $\mathcal{U} : K^n \xrightarrow{\sim}_t L$ attached to an
integral $\mathcal{O}_K$-basis `B` of $\mathcal{O}_L$. -/
noncomputable def coordHomeomorph {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : (Fin n → K) ≃ₜ L where
  toEquiv := (coordEquiv B).toEquiv
  continuous_toFun := continuous_coordEquiv B
  continuous_invFun := continuous_coordEquiv_symm B

/-- Defining equivalence identity for `coordHomeomorph`. -/
theorem coordHomeomorph_def {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    (coordHomeomorph B).toEquiv = (coordEquiv B).toEquiv := by rfl

/-- Evaluation of `coordHomeomorph B` agrees with `coordEquiv B`. -/
@[simp, grind =] theorem coordHomeomorph_apply {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    coordHomeomorph B x = coordEquiv B x := by rfl

/-- Inverse evaluation of `coordHomeomorph B` agrees with `(coordEquiv B).symm`. -/
@[simp, grind =] theorem coordHomeomorph_symm_apply {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (y : L) :
    (coordHomeomorph B).symm y = (coordEquiv B).symm y := by rfl

/-- The coordinate topological $K$-linear isomorphism $\mathcal{U} : K^n \simeqL_K L$ attached
to an integral $\mathcal{O}_K$-basis `B` of $\mathcal{O}_L$. -/
noncomputable def coordContinuousLinearEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : (Fin n → K) ≃L[K] L where
  toLinearEquiv := coordEquiv B
  continuous_toFun := (coordHomeomorph B).continuous
  continuous_invFun := (coordHomeomorph B).symm.continuous

/-- Defining linear-equivalence identity for `coordContinuousLinearEquiv`. -/
theorem coordContinuousLinearEquiv_def {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    (coordContinuousLinearEquiv B).toLinearEquiv = coordEquiv B := by rfl

/-- Evaluation of `coordContinuousLinearEquiv B` agrees with `coordEquiv B`. -/
@[simp, grind =] theorem coordContinuousLinearEquiv_apply {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    coordContinuousLinearEquiv B x = coordEquiv B x := by rfl

/-- Inverse evaluation of `coordContinuousLinearEquiv B` agrees with `(coordEquiv B).symm`. -/
@[simp, grind =] theorem coordContinuousLinearEquiv_symm_apply {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (y : L) :
    (coordContinuousLinearEquiv B).symm y = (coordEquiv B).symm y := by rfl

/-- **Haar measure pushforward**: `coordHomeomorph B` pushes `localVecHaar K n` forward to
`localAddHaar L`. -/
theorem map_coordEquiv_localVecHaar {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [MeasurableSpace L] [BorelSpace L] (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    Measure.map (coordHomeomorph B) (localVecHaar K n) = localAddHaar L := by
  let e : (Fin n → K) ≃ₜ L := coordHomeomorph B
  let eAdd : (Fin n → K) ≃+ L := (coordEquiv B).toAddEquiv
  have hhaar : (Measure.map e (localVecHaar K n)).IsAddHaarMeasure :=
    eAdd.isAddHaarMeasure_map (localVecHaar K n) e.continuous e.symm.continuous
  refine eq_localAddHaar_of_measure_integer_eq_one _ _ ?_
  rw [← e.toMeasurableEquiv_coe, MeasurableEquiv.map_apply, e.toMeasurableEquiv_coe,
    show e ⁻¹' (𝒪[L] : Set L) = integerBox K (Fin n) from
      Set.ext fun x ↦ coordEquiv_mem_integerRing_iff B x, localVecHaar_integerBox]

/-- **Inverse Haar pushforward**: `(coordHomeomorph B).symm` pushes `localAddHaar L` forward to
`localVecHaar K n`. -/
theorem map_coordEquiv_symm_localAddHaar {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [MeasurableSpace L] [BorelSpace L] (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    Measure.map (coordHomeomorph B).symm (localAddHaar L) = localVecHaar K n := by
  rw [← map_coordEquiv_localVecHaar B,
    Measure.map_map (coordHomeomorph B).symm.continuous.measurable
      (coordHomeomorph B).continuous.measurable]
  simp

/-- Lebesgue change of variables along `coordEquiv B`. -/
theorem lintegral_coordEquiv {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [MeasurableSpace L] [BorelSpace L] (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (f : L → ℝ≥0∞) :
    ∫⁻ y : L, f y ∂(localAddHaar L) =
      ∫⁻ x : Fin n → K, f (coordEquiv B x) ∂(localVecHaar K n) := by
  rw [← map_coordEquiv_localVecHaar B,
    ← (coordHomeomorph B).toMeasurableEquiv_coe, lintegral_map_equiv]
  simp

/-- Integrability transfer along `coordEquiv B`. -/
theorem integrable_coordEquiv_iff {n : ℕ} {E : Type*}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [MeasurableSpace L] [BorelSpace L] [NormedAddCommGroup E]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (f : L → E) :
    Integrable (fun x : Fin n → K ↦ f (coordEquiv B x)) (localVecHaar K n) ↔
      Integrable f (localAddHaar L) := by
  rw [← map_coordEquiv_localVecHaar B,
    ← (coordHomeomorph B).toMeasurableEquiv_coe, integrable_map_equiv]; rfl

/-- Bochner change of variables along `coordEquiv B`. -/
theorem integral_coordEquiv {n : ℕ} {E : Type*}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [MeasurableSpace L] [BorelSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (f : L → E) :
    ∫ y : L, f y ∂(localAddHaar L) =
      ∫ x : Fin n → K, f (coordEquiv B x) ∂(localVecHaar K n) := by
  rw [← map_coordEquiv_localVecHaar B,
    ← (coordHomeomorph B).toMeasurableEquiv_coe, integral_map_equiv]
  simp

end HomeomorphAndHaar

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_2(\zeta_3)$ over $\mathbb{Q}_2$ -/

section ConcreteWitness

/-- Concrete non-vacuity witness on $K = \mathbb{Q}_2$, $n = 2$, and
$L = \mathbb{Q}_2(\zeta_3)$ (`TauCeti.UnramifiedQuadratic`): verifies the fundamental norm
identity and Haar measure pushforward. -/
theorem unramifiedQuadratic_basis_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
    have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
    Nontrivial UnramifiedQuadratic ∧ IsUnramified ℚ_[2] UnramifiedQuadratic ∧
      Module.finrank ℚ_[2] UnramifiedQuadratic = 2 ∧
      Nat.card 𝓀[UnramifiedQuadratic] = 4 ∧
      (∃ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
        (∀ x : Fin 2 → ℚ_[2],
          normalizedAbsoluteValue UnramifiedQuadratic (coordEquiv B x) =
            localVecNorm ℚ_[2] x ^ 2) ∧
        normalizedAbsoluteValue UnramifiedQuadratic
          (coordEquiv B ![(2 : ℚ_[2]), (1 : ℚ_[2])]) = 1 ∧
        normalizedAbsoluteValue UnramifiedQuadratic
          (coordEquiv B ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]) = 4 ∧
        Measure.map (coordHomeomorph B) (localVecHaar ℚ_[2] 2) =
          localAddHaar UnramifiedQuadratic ∧
        Measure.map (coordHomeomorph B) (localVecHaar ℚ_[2] 2)
          (𝒪[UnramifiedQuadratic] : Set UnramifiedQuadratic) = 1 ∧
        localAddHaar UnramifiedQuadratic
          (coordEquiv B '' integerBox ℚ_[2] (Fin 2)) = 1) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
  have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
  have hcard : Nat.card 𝓀[UnramifiedQuadratic] = 4 := by
    rw [natCard_residueField ℚ_[2] UnramifiedQuadratic,
      IsUnramified.inertiaDegree_eq_finrank, UnramifiedQuadratic.finrank_eq_two,
      _root_.Padic.natCard_residueField 2]; norm_num
  obtain ⟨_, B, _⟩ := exists_integerRing_basis_fin UnramifiedQuadratic.finrank_eq_two
  obtain ⟨_, hv1, _, _, _, hv2, _⟩ := localVecNorm_padic_two_witness
  refine ⟨inferInstance, inferInstance, UnramifiedQuadratic.finrank_eq_two, hcard, ⟨B, ?_⟩⟩
  refine ⟨fun x ↦ normalizedAbsoluteValue_coordEquiv B x, ?_, ?_,
    map_coordEquiv_localVecHaar B, ?_, ?_⟩
  · rw [normalizedAbsoluteValue_coordEquiv, hv1]; norm_num
  · rw [normalizedAbsoluteValue_coordEquiv, hv2]; norm_num
  · rw [map_coordEquiv_localVecHaar B, localAddHaar_integer]
  · rw [image_integerBox_coordEquiv B, localAddHaar_integer]

end ConcreteWitness

end LocalFieldAnalysis.Unramified
