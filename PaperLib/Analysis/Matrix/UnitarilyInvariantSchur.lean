module

public import PaperLib.Analysis.Matrix.SchurMultiplier
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm

import TauCeti.Analysis.InnerProductSpace.DiagonalSum
import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Schur Multiplier Interpolation to Unitarily Invariant Seminorms

For finite rectangular matrices over `[RCLike 𝕜]` and linear maps between finite-dimensional inner
product spaces, this module extends the spectral Schur multiplier theory of
`PaperLib.Analysis.Matrix.SchurMultiplier` and `PaperLib.Analysis.Matrix.HadamardProduct`
to the nuclear norm, all Ky Fan $k$-seminorms, and every `TauCeti.UnitarilyInvariantSeminorm`:

1. **Ky Fan $K$-functional and linear-map interpolation**: subadditive upper bound
   `LinearMap.kyFanSum_add_le_nuclear_add_mul_opNorm`, exact singular-value truncation attainment
   `LinearMap.exists_add_eq_and_kyFanSum_eq_nuclear_add_mul_opNorm`, and interpolation of
   simultaneous spectral/nuclear bounds to all Ky Fan sums
   (`LinearMap.kyFanSum_map_le_of_opNorm_of_nuclear`) and arbitrary unitarily invariant seminorms
   (`TauCeti.UnitarilyInvariantSeminorm.map_linearMap_le_of_opNorm_of_nuclear`).
2. **Unitary matrix invariance**: two-sided and one-sided invariance of `N M.toEuclideanLin` under
   left/right multiplication by matrices in `Matrix.unitaryGroup`.
3. **Schur multiplier bounds in unitarily invariant seminorms**: entrywise conjugation invariance
   `Matrix.schurMultiplierNorm_map_star`, the rank-one trace-duality nuclear bound
   `Matrix.nuclear_toEuclideanLin_hadamard_le_schurMultiplierNorm_mul`, Ky Fan interpolation
   `Matrix.kyFanSum_toEuclideanLin_hadamard_le_schurMultiplierNorm_mul`, and the universal bound
   `N (A ⊙ B).toEuclideanLin ≤ A.schurMultiplierNorm * N B.toEuclideanLin`
   (`Matrix.unitarilyInvariantSeminorm_hadamard_le_schurMultiplierNorm_mul`).
4. **Positive-semidefinite and submatrix Schur multiplier bounds**: explicit diagonal-bound,
   supremum-diagonal, unit-diagonal (correlation), and arbitrary submatrix pullback bounds for
   `Matrix.schurMultiplierNorm` and `TauCeti.UnitarilyInvariantSeminorm` under `Matrix.PosSemidef`.
5. **Non-vacuity and sharpness witnesses on `Fin 2`**: Ky Fan $K$-functional attainment and nuclear
   separation, a positive-definite non-diagonal unit-diagonal contraction witness, and a symmetric
   indefinite unit-diagonal counterexample violating the PSD contraction inequality across operator,
   Frobenius, and nuclear norms.

## Main declarations

- `LinearMap.kyFanSum_add_le_nuclear_add_mul_opNorm`,
  `LinearMap.exists_add_eq_and_kyFanSum_eq_nuclear_add_mul_opNorm`,
  `LinearMap.kyFanSum_map_le_of_opNorm_of_nuclear`,
  `TauCeti.UnitarilyInvariantSeminorm.map_linearMap_le_of_opNorm_of_nuclear`.
- `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_unitary_mul_mul`,
  `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_unitary_mul_mul_conjTranspose`,
  `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_unitary_mul`,
  `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_mul_unitary`.
- `Matrix.schurMultiplierNorm_map_star`,
  `Matrix.nuclear_toEuclideanLin_hadamard_le_schurMultiplierNorm_mul`,
  `Matrix.kyFanSum_toEuclideanLin_hadamard_le_schurMultiplierNorm_mul`,
  `Matrix.unitarilyInvariantSeminorm_hadamard_le_schurMultiplierNorm_mul`.
- `Matrix.PosSemidef.schurMultiplierNorm_le_of_re_diag_le`,
  `Matrix.PosSemidef.schurMultiplierNorm_le_sSup_re_diag`,
  `Matrix.PosSemidef.schurMultiplierNorm_submatrix_le_of_re_diag_le`,
  `Matrix.PosSemidef.unitarilyInvariantSeminorm_hadamard_le_of_re_diag_le`,
  `Matrix.PosSemidef.unitarilyInvariantSeminorm_hadamard_le_sSup_re_diag_mul`,
  `Matrix.PosSemidef.unitarilyInvariantSeminorm_hadamard_le_of_diag_eq_one`,
  `Matrix.PosSemidef.unitarilyInvariantSeminorm_submatrix_hadamard_le_of_re_diag_le`.
- `Matrix.kyFanSum_kfunctional_witness_fin_two`,
  `Matrix.posDef_unitDiag_schur_contraction_witness_fin_two`,
  `Matrix.indefinite_unitDiag_schur_counterexample_fin_two`.

## References

* Guanghua Shi, *Norm Inequalities Related to Heinz and Logarithmic Means*, arXiv:2206.05632
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module InnerProductSpace
open scoped Matrix

noncomputable section

/-! ### 1. Ky Fan $K$-Functional and Linear-Map Interpolation -/

section KyFanInterpolation

private lemma nuclear_eq_sum_fin_min {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F T =
      ∑ r : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)), T.singularValues r := by
  rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, Fin.sum_univ_eq_sum_range, Finsupp.sum]
  refine Finset.sum_subset ?_ fun i _ hi ↦ ?_
  · intro i hi
    rw [LinearMap.support_singularValues, Finset.mem_range] at hi
    rw [Finset.mem_range, lt_min_iff]
    exact ⟨hi.trans_le T.finrank_range_le, hi.trans_le (Submodule.finrank_le _)⟩
  · by_contra hne
    exact hi (Finsupp.mem_support_iff.mpr hne)

private lemma singularValues_diagonalSum_std_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {x : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ} (hx : Antitone x) (hx0 : ∀ i, 0 ≤ x i)
    (i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F))) :
    (LinearMap.diagonalSum 𝕜
      (stdOrthonormalBasis 𝕜 E ∘ Fin.castLE (min_le_left (finrank 𝕜 E) (finrank 𝕜 F)))
      (stdOrthonormalBasis 𝕜 F ∘ Fin.castLE (min_le_right (finrank 𝕜 E) (finrank 𝕜 F)))
      x).singularValues i = x i := by
  let v₀ : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → E :=
    stdOrthonormalBasis 𝕜 E ∘ Fin.castLE (min_le_left _ _)
  let w₀ : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → F :=
    stdOrthonormalBasis 𝕜 F ∘ Fin.castLE (min_le_right _ _)
  have hw₀ : Orthonormal 𝕜 w₀ :=
    (stdOrthonormalBasis 𝕜 F).orthonormal.comp _ (Fin.castLE_injective _)
  set e := stdOrthonormalBasis 𝕜 E
  let d : Fin (finrank 𝕜 E) → ℝ := fun k ↦
    if h : (k : ℕ) < min (finrank 𝕜 E) (finrank 𝕜 F) then x ⟨k, h⟩ else 0
  have hd0 (k : Fin (finrank 𝕜 E)) : 0 ≤ d k := by
    simp only [d]
    split_ifs
    exacts [hx0 _, le_rfl]
  have hdiag : LinearMap.diagonalSum 𝕜 e e d =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal fun k ↦ (d k : 𝕜)) := by
    refine e.toBasis.ext fun k ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, Matrix.toLin_diagonal_apply_self, LinearMap.diagonalSum_apply]
    simp [orthonormal_iff_ite.mp e.orthonormal]
  have hnorm (z : E) :
      ‖LinearMap.diagonalSum 𝕜 v₀ w₀ x z‖ = ‖LinearMap.diagonalSum 𝕜 e e d z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [LinearMap.norm_diagonalSum_apply_sq _ hw₀,
      LinearMap.norm_diagonalSum_apply_sq _ e.orthonormal]
    refine Fintype.sum_of_injective (Fin.castLE (min_le_left _ _)) (Fin.castLE_injective _) _ _
      (fun k hk ↦ ?_) fun j ↦ ?_
    · have hk' : ¬ (k : ℕ) < min (finrank 𝕜 E) (finrank 𝕜 F) := fun h ↦ hk ⟨⟨k, h⟩, rfl⟩
      simp only [d, hk', ↓reduceDIte]
      ring
    · simp only [d, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta, Function.comp_apply, e, v₀]
  have hanti : Antitone fun k ↦ ‖(d k : 𝕜)‖ := fun k l hkl ↦ by
    dsimp only
    rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (hd0 k), abs_of_nonneg (hd0 l)]
    by_cases hl : (l : ℕ) < min (finrank 𝕜 E) (finrank 𝕜 F)
    · have hk := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hkl) hl
      simp only [d, hl, hk, ↓reduceDIte]
      exact hx (Fin.mk_le_mk.mpr hkl)
    · simp only [d, hl, ↓reduceDIte]
      exact hd0 k
  have h := Matrix.singularValues_toLin_diagonal e (fun k ↦ (d k : 𝕜)) (Equiv.refl _) hanti
    (Fin.castLE (min_le_left _ _) i)
  rw [LinearMap.singularValues_eq_of_norm_apply_eq hnorm, hdiag]
  have hi := (lt_min_iff.mp i.isLt).2
  simpa [d, hi, abs_of_nonneg (hx0 i)] using h

private lemma singularValues_diagonalSum_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {v : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → E}
    {w : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → F}
    (hv : Orthonormal 𝕜 v) (hw : Orthonormal 𝕜 w)
    {x : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ} (hx : Antitone x) (hx0 : ∀ i, 0 ≤ x i)
    (i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F))) :
    (LinearMap.diagonalSum 𝕜 v w x).singularValues i = x i := by
  let v₀ := stdOrthonormalBasis 𝕜 E ∘ Fin.castLE (min_le_left (finrank 𝕜 E) (finrank 𝕜 F))
  let w₀ := stdOrthonormalBasis 𝕜 F ∘ Fin.castLE (min_le_right (finrank 𝕜 E) (finrank 𝕜 F))
  have hv₀ : Orthonormal 𝕜 v₀ :=
    (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ (Fin.castLE_injective _)
  have hw₀ : Orthonormal 𝕜 w₀ :=
    (stdOrthonormalBasis 𝕜 F).orthonormal.comp _ (Fin.castLE_injective _)
  have horb := LinearMap.singularValues_eq_of_mem_twoSidedUnitaryOrbit
    (LinearMap.diagonalSum_mem_twoSidedUnitaryOrbit hv₀ hv hw₀ hw x)
  rw [horb]
  exact singularValues_diagonalSum_std_eq hx hx0 i

end KyFanInterpolation

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Ky Fan $K$-functional upper bound**: for any two linear maps `A₁, A₂ : E →ₗ[𝕜] F` and any
`k : ℕ`, `(A₁ + A₂).kyFanSum k ≤ nuclear 𝕜 E F A₁ + k * opNorm 𝕜 E F A₂`. -/
theorem kyFanSum_add_le_nuclear_add_mul_opNorm (A₁ A₂ : E →ₗ[𝕜] F) (k : ℕ) :
    (A₁ + A₂).kyFanSum k ≤
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A₁ +
        (k : ℝ) * TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E F A₂ := by
  have h1 : A₁.kyFanSum k ≤ TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A₁ := by
    rw [← A₁.kyFanSum_min_finrank_range k]
    exact (A₁.kyFanSum_mono (min_le_right _ _)).trans_eq (A₁.kyFanSum_eq_nuclear le_rfl)
  have h2 : A₂.kyFanSum k ≤ (k : ℝ) * TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E F A₂ := by
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
      A₂.norm_toContinuousLinearMap_eq_singularValues_zero, kyFanSum_def]
    calc
      ∑ i ∈ Finset.range k, A₂.singularValues i
        ≤ ∑ _i ∈ Finset.range k, A₂.singularValues 0 :=
          Finset.sum_le_sum fun i _ ↦ A₂.singularValues_antitone (Nat.zero_le i)
      _ = (k : ℝ) * A₂.singularValues 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (A₁.kyFanSum_add_le A₂ k).trans (add_le_add h1 h2)

/-- **Ky Fan $K$-functional attainment**: every linear map `A : E →ₗ[𝕜] F` splits as `A = A₁ + A₂`
with `A.kyFanSum k = nuclear 𝕜 E F A₁ + k * opNorm 𝕜 E F A₂` for any prescribed `k : ℕ`. -/
theorem exists_add_eq_and_kyFanSum_eq_nuclear_add_mul_opNorm (A : E →ₗ[𝕜] F) (k : ℕ) :
    ∃ A₁ A₂ : E →ₗ[𝕜] F, A = A₁ + A₂ ∧
      A.kyFanSum k =
        TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A₁ +
          (k : ℝ) * TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E F A₂ := by
  classical
  set p : ℕ := min (finrank 𝕜 E) (finrank 𝕜 F)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨0, A, (zero_add A).symm, ?_⟩
    simp
  by_cases hpk : p ≤ k
  · refine ⟨A, 0, (add_zero A).symm, ?_⟩
    have hrk : finrank 𝕜 (range A) ≤ k :=
      (le_min A.finrank_range_le (Submodule.finrank_le (range A))).trans hpk
    rw [A.kyFanSum_eq_nuclear hrk, map_zero, mul_zero, add_zero]
  have hk_lt : k < p := Nat.lt_of_not_ge hpk
  have hp_pos : 0 < p := hk_pos.trans hk_lt
  obtain ⟨v, w, hv, hw, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hA_diag : A = diagonalSum 𝕜 v w fun i ↦ A.singularValues i := by
    simpa only [diagonalSum_def] using hA
  let τ : ℝ := A.singularValues (k - 1)
  let α : Fin p → ℝ := fun i ↦ max (A.singularValues i - τ) 0
  let β : Fin p → ℝ := fun i ↦ min (A.singularValues i) τ
  have hα0 (i : Fin p) : 0 ≤ α i := le_max_right _ _
  have hβ0 (i : Fin p) : 0 ≤ β i := le_min (A.singularValues_nonneg i) (A.singularValues_nonneg _)
  have hα_anti : Antitone α := fun i j hij ↦
    max_le_max (sub_le_sub_right (A.singularValues_antitone hij) τ) le_rfl
  have hβ_anti : Antitone β := fun i j hij ↦
    min_le_min (A.singularValues_antitone hij) le_rfl
  let A₁ : E →ₗ[𝕜] F := diagonalSum 𝕜 v w α
  let A₂ : E →ₗ[𝕜] F := diagonalSum 𝕜 v w β
  refine ⟨A₁, A₂, ?_, ?_⟩
  · have hsum : α + β = fun i : Fin p ↦ A.singularValues i := by
      ext i
      dsimp only [Pi.add_apply, α, β]
      rcases le_total (A.singularValues i) τ with h | h <;> simp [h]
    rw [hA_diag, ← diagonalSum_add, hsum]
  · have hA₁_nuc :
        TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A₁ = A.kyFanSum k - (k : ℝ) * τ := by
      rw [nuclear_eq_sum_fin_min]
      have hsv (i : Fin p) : A₁.singularValues i = α i :=
        singularValues_diagonalSum_eq hv hw hα_anti hα0 i
      simp_rw [hsv]
      have hα_split (i : Fin p) :
          α i = if (i : ℕ) < k then A.singularValues i - τ else 0 := by
        dsimp only [α]
        split_ifs with hik
        · have hle : τ ≤ A.singularValues i :=
            A.singularValues_antitone (Nat.le_pred_of_lt hik)
          exact max_eq_left (sub_nonneg.mpr hle)
        · have hge : A.singularValues i ≤ τ :=
            A.singularValues_antitone (Nat.sub_le_of_le_add (by omega))
          exact max_eq_right (sub_nonpos.mpr hge)
      have hsum_alpha : (∑ i : Fin p, α i) =
          ∑ i ∈ Finset.range p, (if i < k then A.singularValues i - τ else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ hα_split i
      have hfilter : (Finset.range p).filter (· < k) = Finset.range k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hsum_alpha, ← Finset.sum_filter, hfilter, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, kyFanSum_def]
    have hA₂_op : TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E F A₂ = τ := by
      rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
        A₂.norm_toContinuousLinearMap_eq_singularValues_zero]
      have hsv0 : A₂.singularValues ((⟨0, hp_pos⟩ : Fin p) : ℕ) = β ⟨0, hp_pos⟩ :=
        singularValues_diagonalSum_eq hv hw hβ_anti hβ0 ⟨0, hp_pos⟩
      change A₂.singularValues ((⟨0, hp_pos⟩ : Fin p) : ℕ) = τ
      rw [hsv0]
      exact min_eq_right (A.singularValues_antitone (Nat.zero_le _))
    rw [hA₁_nuc, hA₂_op]
    ring

/-- **Linear-map Ky Fan interpolation**: any `𝕜`-linear map bounded by `c` in both the operator
norm and the nuclear norm is bounded by `c` in every Ky Fan `k`-sum. -/
theorem kyFanSum_map_le_of_opNorm_of_nuclear {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
    (Φ : (E →ₗ[𝕜] F) →ₗ[𝕜] (E' →ₗ[𝕜] F')) {c : ℝ}
    (hop : ∀ A, TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E' F' (Φ A) ≤
      c * TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E F A)
    (hnuc : ∀ A, TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E' F' (Φ A) ≤
      c * TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A)
    (A : E →ₗ[𝕜] F) (k : ℕ) : (Φ A).kyFanSum k ≤ c * A.kyFanSum k := by
  obtain ⟨A₁, A₂, hsplit, hattains⟩ :=
    A.exists_add_eq_and_kyFanSum_eq_nuclear_add_mul_opNorm k
  calc
    (Φ A).kyFanSum k = (Φ A₁ + Φ A₂).kyFanSum k := by rw [hsplit, map_add]
    _ ≤ TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E' F' (Φ A₁) +
          (k : ℝ) * TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E' F' (Φ A₂) :=
        kyFanSum_add_le_nuclear_add_mul_opNorm (Φ A₁) (Φ A₂) k
    _ ≤ c * TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A₁ +
          (k : ℝ) * (c * TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E F A₂) :=
        add_le_add (hnuc A₁) (mul_le_mul_of_nonneg_left (hop A₂) (Nat.cast_nonneg k))
    _ = c * (TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A₁ +
          (k : ℝ) * TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 E F A₂) := by ring
    _ = c * A.kyFanSum k := by rw [hattains]

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Universal unitarily invariant linear-map interpolation**: any `𝕜`-linear endomorphism
`Φ : (E →ₗ[𝕜] F) →ₗ[𝕜] (E →ₗ[𝕜] F)` bounded by `c ≥ 0` in both `opNorm` and `nuclear` satisfies
`N (Φ A) ≤ c * N A` for every unitarily invariant seminorm `N` on `E →ₗ[𝕜] F`. -/
theorem map_linearMap_le_of_opNorm_of_nuclear (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (Φ : (E →ₗ[𝕜] F) →ₗ[𝕜] (E →ₗ[𝕜] F)) {c : ℝ} (hc : 0 ≤ c)
    (hop : ∀ A, opNorm 𝕜 E F (Φ A) ≤ c * opNorm 𝕜 E F A)
    (hnuc : ∀ A, nuclear 𝕜 E F (Φ A) ≤ c * nuclear 𝕜 E F A) (A : E →ₗ[𝕜] F) :
    N (Φ A) ≤ c * N A := by
  calc
    N (Φ A) ≤ N ((c : 𝕜) • A) := N.map_le_of_kyFanSum_le fun k ↦ by
      rw [LinearMap.kyFanSum_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
      exact LinearMap.kyFanSum_map_le_of_opNorm_of_nuclear Φ hop hnuc A k
    _ = c * N A := by rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hc]

/-! ### 2. Unitary Matrix Invariance for `UnitarilyInvariantSeminorm` -/

/-- Two-sided unitary matrix invariance of `N M.toEuclideanLin` for `U ∈ Matrix.unitaryGroup m 𝕜`
and `V ∈ Matrix.unitaryGroup n 𝕜`. -/
theorem map_toEuclideanLin_unitary_mul_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    (M : Matrix m n 𝕜) {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜)
    {V : Matrix n n 𝕜} (hV : V ∈ Matrix.unitaryGroup n 𝕜) :
    N (U * M * V).toEuclideanLin = N M.toEuclideanLin := by
  refine N.map_eq_of_singularValues_eq ?_
  calc
    (U * M * V).toEuclideanLin.singularValues
      = (U * M).toEuclideanLin.singularValues :=
        Matrix.singularValues_toEuclideanLin_mul_unitary (U * M) ⟨V, hV⟩
    _ = M.toEuclideanLin.singularValues :=
        Matrix.singularValues_toEuclideanLin_unitary_mul M ⟨U, hU⟩

/-- Two-sided unitary matrix invariance of `N (U * M * Vᴴ).toEuclideanLin` for
`U ∈ Matrix.unitaryGroup m 𝕜` and `V ∈ Matrix.unitaryGroup n 𝕜`. -/
theorem map_toEuclideanLin_unitary_mul_mul_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    (M : Matrix m n 𝕜) {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜)
    {V : Matrix n n 𝕜} (hV : V ∈ Matrix.unitaryGroup n 𝕜) :
    N (U * M * Vᴴ).toEuclideanLin = N M.toEuclideanLin :=
  N.map_toEuclideanLin_unitary_mul_mul M hU (Unitary.star_mem hV)

/-- Left multiplication by a unitary matrix preserves `N M.toEuclideanLin`. -/
theorem map_toEuclideanLin_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜) (M : Matrix m n 𝕜) :
    N (U * M).toEuclideanLin = N M.toEuclideanLin :=
  N.map_eq_of_singularValues_eq (Matrix.singularValues_toEuclideanLin_unitary_mul M ⟨U, hU⟩)

/-- Right multiplication by a unitary matrix preserves `N M.toEuclideanLin`. -/
theorem map_toEuclideanLin_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    (M : Matrix m n 𝕜) {V : Matrix n n 𝕜} (hV : V ∈ Matrix.unitaryGroup n 𝕜) :
    N (M * V).toEuclideanLin = N M.toEuclideanLin :=
  N.map_eq_of_singularValues_eq (Matrix.singularValues_toEuclideanLin_mul_unitary M ⟨V, hV⟩)

end TauCeti.UnitarilyInvariantSeminorm

/-! ### 3. Nuclear-Norm and Universal Unitarily Invariant Schur Multiplier Bounds -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

section SchurUIN

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Entrywise conjugation (`star`) preserves `Matrix.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_map_star (A : Matrix m n 𝕜) :
    (A.map star).schurMultiplierNorm = A.schurMultiplierNorm := by
  classical
  rw [show A.map star = (Aᴴ)ᵀ by ext i j; simp, schurMultiplierNorm_transpose,
    schurMultiplierNorm_conjTranspose]

@[simp] theorem schurMultiplierNorm_map_conj (A : Matrix m n 𝕜) :
    (A.map (starRingEnd 𝕜)).schurMultiplierNorm = A.schurMultiplierNorm := by
  simpa only [← RCLike.star_def] using schurMultiplierNorm_map_star A

private lemma toEuclideanLin_vecMulVec_star (u : EuclideanSpace 𝕜 m) (z : EuclideanSpace 𝕜 n) :
    (Matrix.vecMulVec u.ofLp (fun j ↦ star (z.ofLp j))).toEuclideanLin =
      (InnerProductSpace.rankOne 𝕜 u z).toLinearMap := by
  ext x i
  simp only [toLpLin_apply, mulVec, dotProduct, vecMulVec_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, ← RCLike.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma nuclear_toEuclideanLin_hadamard_vecMulVec_le (A : Matrix m n 𝕜)
    {u : EuclideanSpace 𝕜 m} {z : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (A ⊙ Matrix.vecMulVec u.ofLp (fun j ↦ star (z.ofLp j))).toEuclideanLin ≤
      A.schurMultiplierNorm := by
  classical
  let M : Matrix m n 𝕜 := A ⊙ Matrix.vecMulVec u.ofLp (fun j ↦ star (z.ofLp j))
  obtain ⟨q, p', hq, hp', hM_eq⟩ :=
    M.toEuclideanLin.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let p : ℕ := min (finrank 𝕜 (EuclideanSpace 𝕜 n)) (finrank 𝕜 (EuclideanSpace 𝕜 m))
  let W : Matrix m n 𝕜 :=
    ∑ s : Fin p, Matrix.vecMulVec (p' s).ofLp (fun j ↦ star ((q s).ofLp j))
  have hW_lin : W.toEuclideanLin = LinearMap.diagonalSum 𝕜 q p' (fun _ ↦ 1) := by
    rw [LinearMap.diagonalSum_def]
    simp only [W, map_sum, toEuclideanLin_vecMulVec_star, RCLike.ofReal_one, one_smul]
    rfl
  have hW_le : ‖W‖ ≤ 1 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hact : ‖((toEuclideanLin.trans LinearMap.toContinuousLinearMap) W) x‖ ^ 2 =
        ∑ s : Fin p, ‖⟪q s, x⟫_𝕜‖ ^ 2 := by
      change ‖W.toEuclideanLin x‖ ^ 2 = _
      rw [hW_lin, LinearMap.norm_diagonalSum_apply_sq q hp']
      simp only [one_pow, one_mul]
      rfl
    rw [hact]
    exact hq.sum_inner_products_le x
  have hM_apply (s : Fin p) :
      M.toEuclideanLin (q s) = ((M.toEuclideanLin.singularValues s : ℝ) : 𝕜) • p' s := by
    conv_lhs => rw [hM_eq]
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, ContinuousLinearMap.coe_coe,
      Finset.sum_apply, Pi.smul_apply, InnerProductSpace.rankOne_apply]
    rw [Finset.sum_eq_single s]
    · simp [hq.1 s]
    · intro t _ hts
      simp [orthonormal_iff_ite.mp hq, hts]
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
  have hT_eq :
      ((∑ s : Fin p, M.toEuclideanLin.singularValues s : ℝ) : 𝕜) =
        ∑ s : Fin p, ⟪p' s, M.toEuclideanLin (q s)⟫_𝕜 := by
    rw [RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hM_apply s, inner_smul_right]
    simp [hp'.1 s]
  have hsum_inner :
      (∑ s : Fin p, ⟪p' s, M.toEuclideanLin (q s)⟫_𝕜) =
        ⟪((A.map star) ⊙ W).toEuclideanLin z, u⟫_𝕜 := by
    have hW_star (i : m) (j : n) :
        star (W i j) = ∑ s : Fin p, (q s).ofLp j * star ((p' s).ofLp i) := by
      simp only [W, Matrix.sum_apply, vecMulVec_apply, star_sum, star_mul, star_star, mul_comm]
    have hLHS : (∑ s : Fin p, ⟪p' s, M.toEuclideanLin (q s)⟫_𝕜) =
        ∑ i : m, ∑ j : n, star (W i j) * M i j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, toLpLin_apply, mulVec,
        dotProduct, Finset.sum_mul]
      calc
        ∑ s : Fin p, ∑ i : m, ∑ j : n, M i j * (q s).ofLp j * star ((p' s).ofLp i)
          = ∑ i : m, ∑ s : Fin p, ∑ j : n, M i j * (q s).ofLp j * star ((p' s).ofLp i) :=
            Finset.sum_comm
        _ = ∑ i : m, ∑ j : n, ∑ s : Fin p, M i j * (q s).ofLp j * star ((p' s).ofLp i) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : m, ∑ j : n, star (W i j) * M i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [hW_star i j, Finset.sum_mul]
              exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hRHS : ⟪((A.map star) ⊙ W).toEuclideanLin z, u⟫_𝕜 =
        ∑ i : m, ∑ j : n, star (W i j) * M i j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, toLpLin_apply, mulVec,
        dotProduct, hadamard_apply, map_apply, star_sum, star_mul, star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [M, hadamard_apply, vecMulVec_apply]
      ring
    exact hLHS.trans hRHS.symm
  rw [nuclear_eq_sum_fin_min]
  have hnonneg : 0 ≤ ∑ s : Fin p, M.toEuclideanLin.singularValues s :=
    Finset.sum_nonneg fun s _ ↦ M.toEuclideanLin.singularValues_nonneg s
  calc
    ∑ s : Fin p, M.toEuclideanLin.singularValues s
      = ‖((∑ s : Fin p, M.toEuclideanLin.singularValues s : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnonneg]
    _ = ‖⟪((A.map star) ⊙ W).toEuclideanLin z, u⟫_𝕜‖ := by rw [hT_eq, hsum_inner]
    _ ≤ ‖((A.map star) ⊙ W).toEuclideanLin z‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ (‖(A.map star) ⊙ W‖ * ‖z‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (((A.map star) ⊙ W).l2_opNorm_mulVec z) (norm_nonneg u)
    _ ≤ ((A.map star).schurMultiplierNorm * ‖W‖ * ‖z‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (l2_opNorm_hadamard_le_schurMultiplierNorm_mul (A.map star) W) (norm_nonneg z))
          (norm_nonneg u)
    _ ≤ A.schurMultiplierNorm := by
        rw [schurMultiplierNorm_map_star, hz, hu, mul_one, mul_one]
        exact mul_le_of_le_one_right A.schurMultiplierNorm_nonneg hW_le

/-- **Nuclear-norm Schur multiplier bound**:
`nuclear 𝕜 _ _ (A ⊙ B).toEuclideanLin ≤ A.schurMultiplierNorm * nuclear 𝕜 _ _ B.toEuclideanLin`. -/
theorem nuclear_toEuclideanLin_hadamard_le_schurMultiplierNorm_mul (A B : Matrix m n 𝕜) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (A ⊙ B).toEuclideanLin ≤
      A.schurMultiplierNorm *
        TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
          B.toEuclideanLin := by
  let p : ℕ := min (finrank 𝕜 (EuclideanSpace 𝕜 n)) (finrank 𝕜 (EuclideanSpace 𝕜 m))
  obtain ⟨v, w, hv, hw, hB_eq⟩ :=
    B.toEuclideanLin.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hB :
      B = ∑ r : Fin p, (B.toEuclideanLin.singularValues r : 𝕜) •
        Matrix.vecMulVec (w r).ofLp (fun j ↦ star ((v r).ofLp j)) := by
    apply Matrix.toEuclideanLin.injective
    simpa only [map_sum, map_smul, toEuclideanLin_vecMulVec_star] using hB_eq
  have hAB :
      (A ⊙ B).toEuclideanLin =
        ∑ r : Fin p, (B.toEuclideanLin.singularValues r : 𝕜) •
          (A ⊙ Matrix.vecMulVec (w r).ofLp (fun j ↦ star ((v r).ofLp j))).toEuclideanLin := by
    have hAB_mat :
        A ⊙ B =
          ∑ r : Fin p, (B.toEuclideanLin.singularValues r : 𝕜) •
            (A ⊙ Matrix.vecMulVec (w r).ofLp (fun j ↦ star ((v r).ofLp j))) := by
      conv_lhs => rw [hB]
      ext i j
      simp only [hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hAB_mat, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _
  let nuc :=
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
  calc
    nuc (A ⊙ B).toEuclideanLin
      = nuc (∑ r : Fin p, (B.toEuclideanLin.singularValues r : 𝕜) •
          (A ⊙ Matrix.vecMulVec (w r).ofLp (fun j ↦ star ((v r).ofLp j))).toEuclideanLin) := by
          rw [hAB]
    _ ≤ ∑ r : Fin p, nuc ((B.toEuclideanLin.singularValues r : 𝕜) •
          (A ⊙ Matrix.vecMulVec (w r).ofLp (fun j ↦ star ((v r).ofLp j))).toEuclideanLin) :=
        Finset.le_sum_of_subadditive nuc (map_zero nuc).le (map_add_le_add nuc) _ _
    _ = ∑ r : Fin p, B.toEuclideanLin.singularValues r *
          nuc (A ⊙ Matrix.vecMulVec (w r).ofLp (fun j ↦ star ((v r).ofLp j))).toEuclideanLin := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul_eq_mul, RCLike.norm_ofReal,
          abs_of_nonneg (B.toEuclideanLin.singularValues_nonneg r)]
    _ ≤ ∑ r : Fin p, B.toEuclideanLin.singularValues r * A.schurMultiplierNorm :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (nuclear_toEuclideanLin_hadamard_vecMulVec_le A (hw.1 r) (hv.1 r))
          (B.toEuclideanLin.singularValues_nonneg r)
    _ = A.schurMultiplierNorm * nuc B.toEuclideanLin := by
        rw [← Finset.sum_mul, mul_comm, nuclear_eq_sum_fin_min]

private noncomputable def hadamardLinearOp (A : Matrix m n 𝕜) :
    (EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) →ₗ[𝕜]
      (EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) where
  toFun T := (A ⊙ Matrix.toEuclideanLin.symm T).toEuclideanLin
  map_add' T₁ T₂ := by
    rw [map_add, hadamard_add, map_add]
  map_smul' c T := by
    have hsmul (X : Matrix m n 𝕜) : A ⊙ (c • X) = c • (A ⊙ X) := by
      ext i j
      simp [mul_left_comm]
    rw [map_smul, hsmul, map_smul, RingHom.id_apply]

omit [Fintype m] in
private lemma hadamardLinearOp_apply (A : Matrix m n 𝕜) (B : Matrix m n 𝕜) :
    hadamardLinearOp A B.toEuclideanLin = (A ⊙ B).toEuclideanLin := by
  simp [hadamardLinearOp]

private lemma opNorm_toEuclideanLin_eq (X : Matrix m n 𝕜) :
    TauCeti.UnitarilyInvariantSeminorm.opNorm
        𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) X.toEuclideanLin = ‖X‖ := by
  rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, l2_opNorm_def]
  rfl

private lemma opNorm_hadamardLinearOp_le (A : Matrix m n 𝕜)
    (T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) :
    TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (hadamardLinearOp A T) ≤
      A.schurMultiplierNorm *
        TauCeti.UnitarilyInvariantSeminorm.opNorm
          𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) T := by
  let X : Matrix m n 𝕜 := Matrix.toEuclideanLin.symm T
  have hT : T = X.toEuclideanLin := (Matrix.toEuclideanLin.apply_symm_apply T).symm
  rw [hT, hadamardLinearOp_apply, opNorm_toEuclideanLin_eq, opNorm_toEuclideanLin_eq]
  exact l2_opNorm_hadamard_le_schurMultiplierNorm_mul A X

private lemma nuclear_hadamardLinearOp_le (A : Matrix m n 𝕜)
    (T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (hadamardLinearOp A T) ≤
      A.schurMultiplierNorm *
        TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
          T := by
  let X : Matrix m n 𝕜 := Matrix.toEuclideanLin.symm T
  have hT : T = X.toEuclideanLin := (Matrix.toEuclideanLin.apply_symm_apply T).symm
  rw [hT, hadamardLinearOp_apply]
  exact nuclear_toEuclideanLin_hadamard_le_schurMultiplierNorm_mul A X

/-- **Ky Fan Schur multiplier bound**:
`(A ⊙ B).toEuclideanLin.kyFanSum k ≤ A.schurMultiplierNorm * B.toEuclideanLin.kyFanSum k`. -/
theorem kyFanSum_toEuclideanLin_hadamard_le_schurMultiplierNorm_mul (A B : Matrix m n 𝕜) (k : ℕ) :
    (A ⊙ B).toEuclideanLin.kyFanSum k ≤ A.schurMultiplierNorm * B.toEuclideanLin.kyFanSum k := by
  simpa only [hadamardLinearOp_apply] using
    LinearMap.kyFanSum_map_le_of_opNorm_of_nuclear (hadamardLinearOp A)
      (opNorm_hadamardLinearOp_le A) (nuclear_hadamardLinearOp_le A) B.toEuclideanLin k

/-- **Universal unitarily invariant Schur multiplier bound**: for every unitarily invariant seminorm
`N` on `EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m`,
`N (A ⊙ B).toEuclideanLin ≤ A.schurMultiplierNorm * N B.toEuclideanLin`. -/
theorem unitarilyInvariantSeminorm_hadamard_le_schurMultiplierNorm_mul
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    (A B : Matrix m n 𝕜) :
    N (A ⊙ B).toEuclideanLin ≤ A.schurMultiplierNorm * N B.toEuclideanLin := by
  simpa only [hadamardLinearOp_apply] using
    N.map_linearMap_le_of_opNorm_of_nuclear (hadamardLinearOp A) A.schurMultiplierNorm_nonneg
      (opNorm_hadamardLinearOp_le A) (nuclear_hadamardLinearOp_le A) B.toEuclideanLin

end SchurUIN

/-! ### 4. Positive-Semidefinite and Submatrix Schur Multiplier Bounds -/

section PosSemidefSchur

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Schur multiplier norm bound for positive-semidefinite matrices**: if `P.PosSemidef`,
`0 ≤ c`, and `RCLike.re (P i i) ≤ c` for all `i`, then `P.schurMultiplierNorm ≤ c`. -/
theorem PosSemidef.schurMultiplierNorm_le_of_re_diag_le {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hdiag : ∀ i : n, RCLike.re (P i i) ≤ c) : P.schurMultiplierNorm ≤ c :=
  (schurMultiplierNorm_le_iff_mul P hc).mpr fun B ↦
    hP.l2_opNorm_hadamard_le_of_re_diag_le B hc hdiag

/-- **Supremum diagonal Schur multiplier norm bound**: for any positive-semidefinite matrix `P`,
`P.schurMultiplierNorm ≤ sSup ((fun i ↦ RCLike.re (P i i)) '' Set.univ)`. -/
theorem PosSemidef.schurMultiplierNorm_le_sSup_re_diag {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) :
    P.schurMultiplierNorm ≤ sSup ((fun i : n ↦ RCLike.re (P i i)) '' Set.univ) :=
  (schurMultiplierNorm_le_iff_mul P hP.sSup_re_diag_nonneg).mpr
    hP.l2_opNorm_hadamard_le_sSup_re_diag_mul

/-- **Submatrix Schur multiplier norm bound for positive-semidefinite kernels**: if `P.PosSemidef`,
`0 ≤ c`, and `RCLike.re (P i i) ≤ c` for all `i : ι`, then
`(P.submatrix f g).schurMultiplierNorm ≤ c` for arbitrary pullback maps `f : m → ι` and
`g : n → ι`. -/
theorem PosSemidef.schurMultiplierNorm_submatrix_le_of_re_diag_le {ι m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {P : Matrix ι ι 𝕜} (hP : P.PosSemidef)
    (f : m → ι) (g : n → ι) {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ i : ι, RCLike.re (P i i) ≤ c) :
    (P.submatrix f g).schurMultiplierNorm ≤ c := by
  classical
  let h : m ⊕ n → ι := Sum.elim f g
  let Q : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := P.submatrix h h
  have hQ : Q.PosSemidef := hP.submatrix h
  have hQ_diag : ∀ k : m ⊕ n, RCLike.re (Q k k) ≤ c := fun k ↦ by
    cases k with
    | inl i => exact hdiag (f i)
    | inr j => exact hdiag (g j)
  have hQ_schur : Q.schurMultiplierNorm ≤ c :=
    hQ.schurMultiplierNorm_le_of_re_diag_le hc hQ_diag
  have hsub : P.submatrix f g = Q.submatrix Sum.inl Sum.inr := by
    ext i j
    rfl
  rw [hsub]
  exact (schurMultiplierNorm_submatrix_le Q Sum.inl Sum.inr).trans hQ_schur

/-- **Horn--Johnson PSD Schur multiplier bound** in arbitrary unitarily invariant seminorms
(explicit diagonal bound `c`): if `P.PosSemidef`, `0 ≤ c`, and `RCLike.re (P i i) ≤ c` for all
`i`, then `N (P ⊙ B).toEuclideanLin ≤ c * N B.toEuclideanLin`. -/
theorem PosSemidef.unitarilyInvariantSeminorm_hadamard_le_of_re_diag_le {n : Type*}
    [Fintype n] [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ i : n, RCLike.re (P i i) ≤ c) (B : Matrix n n 𝕜) :
    N (P ⊙ B).toEuclideanLin ≤ c * N B.toEuclideanLin :=
  (unitarilyInvariantSeminorm_hadamard_le_schurMultiplierNorm_mul N P B).trans
    (mul_le_mul_of_nonneg_right (hP.schurMultiplierNorm_le_of_re_diag_le hc hdiag)
      (apply_nonneg N _))

/-- **Horn--Johnson PSD Schur multiplier bound** (supremum-diagonal form): if `P.PosSemidef`, then
`N (P ⊙ B).toEuclideanLin ≤ sSup ((fun i ↦ RCLike.re (P i i)) '' Set.univ) * N B.toEuclideanLin`. -/
theorem PosSemidef.unitarilyInvariantSeminorm_hadamard_le_sSup_re_diag_mul {n : Type*}
    [Fintype n] [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (B : Matrix n n 𝕜) :
    N (P ⊙ B).toEuclideanLin ≤
      sSup ((fun i : n ↦ RCLike.re (P i i)) '' Set.univ) * N B.toEuclideanLin :=
  (unitarilyInvariantSeminorm_hadamard_le_schurMultiplierNorm_mul N P B).trans
    (mul_le_mul_of_nonneg_right hP.schurMultiplierNorm_le_sSup_re_diag (apply_nonneg N _))

/-- **Correlation-matrix Schur contraction** in arbitrary unitarily invariant seminorms: if
`P.PosSemidef` and `P i i = 1` for all `i`, then `N (P ⊙ B).toEuclideanLin ≤ N B.toEuclideanLin`. -/
theorem PosSemidef.unitarilyInvariantSeminorm_hadamard_le_of_diag_eq_one {n : Type*}
    [Fintype n] [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    (hdiag : ∀ i : n, P i i = 1) (B : Matrix n n 𝕜) :
    N (P ⊙ B).toEuclideanLin ≤ N B.toEuclideanLin := by
  simpa only [one_mul] using
    hP.unitarilyInvariantSeminorm_hadamard_le_of_re_diag_le N zero_le_one
      (fun i ↦ by rw [hdiag i, RCLike.one_re]) B

/-- **Rectangular submatrix PSD Schur multiplier bound** in arbitrary unitarily invariant
seminorms: if `P.PosSemidef`, `0 ≤ c`, and `RCLike.re (P i i) ≤ c` for all `i : ι`, then
`N (P.submatrix f g ⊙ X).toEuclideanLin ≤ c * N X.toEuclideanLin` for arbitrary maps `f : m → ι`
and `g : n → ι`. -/
theorem PosSemidef.unitarilyInvariantSeminorm_submatrix_hadamard_le_of_re_diag_le
    {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {P : Matrix ι ι 𝕜}
    (hP : P.PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    (f : m → ι) (g : n → ι) {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ i : ι, RCLike.re (P i i) ≤ c)
    (X : Matrix m n 𝕜) :
    N (P.submatrix f g ⊙ X).toEuclideanLin ≤ c * N X.toEuclideanLin :=
  (unitarilyInvariantSeminorm_hadamard_le_schurMultiplierNorm_mul N (P.submatrix f g) X).trans
    (mul_le_mul_of_nonneg_right
      (hP.schurMultiplierNorm_submatrix_le_of_re_diag_le f g hc hdiag) (apply_nonneg N _))

end PosSemidefSchur

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma singularValues_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    (diagonal (![a, b] : Fin 2 → ℝ)).toEuclideanLin.singularValues 0 = a ∧
      (diagonal (![a, b] : Fin 2 → ℝ)).toEuclideanLin.singularValues 1 = b := by
  let d : Fin 2 → ℝ := ![a, b]
  have hanti : Antitone fun k : Fin 2 ↦ ‖d ((Equiv.refl (Fin 2)) k)‖ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Equiv.refl_apply, Real.norm_eq_abs, d]
    · rfl
    · simpa [abs_of_nonneg ha, abs_of_nonneg hb] using hab
    · exact absurd hij (by decide)
    · rfl
  have h0 := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ) d
    (Equiv.refl (Fin 2)) hanti 0
  have h1 := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ) d
    (Equiv.refl (Fin 2)) hanti 1
  rw [← toEuclideanLin_eq_toLin_orthonormal] at h0 h1
  simp only [Equiv.refl_apply, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_of_nonneg ha, abs_of_nonneg hb, d] at h0 h1
  exact ⟨h0, h1⟩

/-- Concrete `Fin 2` Ky Fan $K$-functional attainment and strict nuclear separation witness:
for $D = \mathrm{diag}(3, 1)$, $D_1 = \mathrm{diag}(2, 0)$, and $D_2 = \mathrm{diag}(1, 1)$,
$D = D_1 + D_2$ attains $\|D\|_{(1)} = \|D_1\|_1 + 1 \cdot \|D_2\|_{2 \to 2} = 3 < 4 = \|D\|_1$. -/
theorem kyFanSum_kfunctional_witness_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
    D = D₁ + D₂ ∧
      D.toEuclideanLin.kyFanSum 1 = 3 ∧
      TauCeti.UnitarilyInvariantSeminorm.nuclear
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D₁.toEuclideanLin = 2 ∧
      TauCeti.UnitarilyInvariantSeminorm.opNorm
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D₂.toEuclideanLin = 1 ∧
      D.toEuclideanLin.kyFanSum 1 =
        TauCeti.UnitarilyInvariantSeminorm.nuclear
            ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D₁.toEuclideanLin +
          (1 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.opNorm
            ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D₂.toEuclideanLin ∧
      D.toEuclideanLin.kyFanSum 1 <
        TauCeti.UnitarilyInvariantSeminorm.nuclear
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D.toEuclideanLin := by
  intro D D₁ D₂
  have hsum : D = D₁ + D₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, D₁, D₂]; norm_num
  obtain ⟨hD0, hD1⟩ := singularValues_diagonal_fin_two 3 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hD₁0, hD₁1⟩ :=
    singularValues_diagonal_fin_two 2 0 (by norm_num) le_rfl (by norm_num)
  have hD_ky1 : D.toEuclideanLin.kyFanSum 1 = 3 := by
    simp only [LinearMap.kyFanSum_def, Finset.sum_range_one]
    exact hD0
  have hD_nuc :
      TauCeti.UnitarilyInvariantSeminorm.nuclear
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D.toEuclideanLin = 4 := by
    rw [nuclear_eq_sum_fin_min, finrank_euclideanSpace, Fintype.card_fin, min_self,
      Fin.sum_univ_two]
    change D.toEuclideanLin.singularValues 0 + D.toEuclideanLin.singularValues 1 = 4
    rw [hD0, hD1]
    norm_num
  have hD₁_nuc :
      TauCeti.UnitarilyInvariantSeminorm.nuclear
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D₁.toEuclideanLin = 2 := by
    rw [nuclear_eq_sum_fin_min, finrank_euclideanSpace, Fintype.card_fin, min_self,
      Fin.sum_univ_two]
    change D₁.toEuclideanLin.singularValues 0 + D₁.toEuclideanLin.singularValues 1 = 2
    rw [hD₁0, hD₁1]
    norm_num
  have hD₂_eq_one : D₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D₂]
  have hD₂_op :
      TauCeti.UnitarilyInvariantSeminorm.opNorm
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) D₂.toEuclideanLin = 1 := by
    rw [opNorm_toEuclideanLin_eq, hD₂_eq_one]
    refine le_antisymm l2_opNorm_one_le ?_
    simpa only [Matrix.one_apply_eq, norm_one] using
      norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  refine ⟨hsum, hD_ky1, hD₁_nuc, hD₂_op, ?_, ?_⟩
  · rw [hD_ky1, hD₁_nuc, hD₂_op]
    norm_num
  · rw [hD_ky1, hD_nuc]
    norm_num

/-- Positive-definite non-diagonal correlation witness on `Fin 2`:
`P = [[1, 1/2], [1/2, 1]]` satisfies `P.PosDef`, `∀ i, P i i = 1`,
`P.schurMultiplierNorm = 1 < 3 / 2 = ‖P‖`, and `N (P ⊙ X).toEuclideanLin ≤ N X.toEuclideanLin`
for every unitarily invariant seminorm `N` (with equality at `X = 1`). -/
theorem posDef_unitDiag_schur_contraction_witness_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
    P.PosDef ∧
      (∀ i : Fin 2, P i i = 1) ∧
      P.schurMultiplierNorm = 1 ∧
      P.schurMultiplierNorm < ‖P‖ ∧
      ‖P‖ = 3 / 2 ∧
      (∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
          (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (X : Matrix (Fin 2) (Fin 2) ℝ),
        N (P ⊙ X).toEuclideanLin ≤ N X.toEuclideanLin) ∧
      P ⊙ (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  intro P
  have hP_herm : P.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hP_pd : P.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hP_herm, fun x hx ↦ ?_⟩
    have hq : star x ⬝ᵥ (P *ᵥ x) = (x 0 + x 1 / 2) ^ 2 + 3 / 4 * x 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, P, of_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hq]
    by_contra! hle
    have h1 : (x 0 + x 1 / 2) ^ 2 ≤ 0 := by linarith [sq_nonneg (x 1)]
    have h2 : x 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (x 0 + x 1 / 2)]
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
    have hx0 : x 0 = 0 := by
      have hsum0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
      linarith
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hdiag : ∀ i : Fin 2, P i i = 1 := fun i ↦ by simp [P]
  have hschur : P.schurMultiplierNorm = 1 := by
    refine le_antisymm
      (hP_pd.posSemidef.schurMultiplierNorm_le_of_re_diag_le zero_le_one fun i ↦ by
        simp [hdiag i]) ?_
    simpa only [hdiag 0, norm_one] using norm_entry_le_schurMultiplierNorm P 0 0
  have hnormP : ‖P‖ = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      change ‖(P.toEuclideanLin y).ofLp 0‖ ^ 2 + ‖(P.toEuclideanLin y).ofLp 1‖ ^ 2 ≤ _
      simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, P, of_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (y.ofLp 0 - y.ofLp 1)]
    · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      have hv_sq : ‖v‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
        norm_num
      have hv_pos : 0 < ‖v‖ := by
        by_contra! hle
        have hv0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg v)
        linarith [show ‖v‖ ^ 2 = 0 by rw [hv0]; ring]
      have hPv : ‖P.toEuclideanLin v‖ = 3 / 2 * ‖v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, hv_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, P, of_apply, v,
          WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        norm_num
      exact le_of_mul_le_mul_right (hPv ▸ P.l2_opNorm_mulVec v) hv_pos
  refine ⟨hP_pd, hdiag, hschur, ?_, hnormP, ?_, ?_⟩
  · rw [hschur, hnormP]
    norm_num
  · intro N X
    exact hP_pd.posSemidef.unitarilyInvariantSeminorm_hadamard_le_of_diag_eq_one N hdiag X
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P]

/-- Non-positive-semidefinite sharpness counterexample on `Fin 2`:
`A = [[1, 2], [2, 1]]` is symmetric with unit diagonal (`sSup re (A i i) = 1`), yet
`¬ A.PosSemidef`, and for the swap matrix `X = [[0, 1], [1, 0]]` we have `A ⊙ X = (2 : ℝ) • X`,
violating `N (A ⊙ X) ≤ (sSup re diag) * N X` in the operator, Frobenius, and nuclear norms. -/
theorem indefinite_unitDiag_schur_counterexample_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    A.IsSymm ∧
      (∀ i : Fin 2, A i i = 1) ∧
      sSup ((fun i : Fin 2 ↦ RCLike.re (A i i)) '' Set.univ) = 1 ∧
      ¬ A.PosSemidef ∧
      A ⊙ X = (2 : ℝ) • X ∧
      TauCeti.UnitarilyInvariantSeminorm.opNorm
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) X.toEuclideanLin <
        TauCeti.UnitarilyInvariantSeminorm.opNorm
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (A ⊙ X).toEuclideanLin ∧
      TauCeti.UnitarilyInvariantSeminorm.frobenius
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) X.toEuclideanLin <
        TauCeti.UnitarilyInvariantSeminorm.frobenius
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (A ⊙ X).toEuclideanLin ∧
      TauCeti.UnitarilyInvariantSeminorm.nuclear
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) X.toEuclideanLin <
        TauCeti.UnitarilyInvariantSeminorm.nuclear
          ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (A ⊙ X).toEuclideanLin := by
  intro A X
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : ∀ i : Fin 2, A i i = 1 := fun i ↦ by simp [A]
  have hsSup : sSup ((fun i : Fin 2 ↦ RCLike.re (A i i)) '' Set.univ) = 1 := by
    have himg : ((fun i : Fin 2 ↦ RCLike.re (A i i)) '' Set.univ) = {1} := by
      ext r
      simp [hdiag]
    rw [himg, csSup_singleton]
  have hnot_psd : ¬ A.PosSemidef := by
    intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, A, of_apply,
      cons_val_zero, cons_val_one] at hq
    norm_num at hq
  have hAX : A ⊙ X = (2 : ℝ) • X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, X]
  have hX_unitary : X ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [X]
  have hN_scale (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (hpos : 0 < N (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) :
      N X.toEuclideanLin < N (A ⊙ X).toEuclideanLin := by
    have hNX : N X.toEuclideanLin = N (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin := by
      simpa only [Matrix.mul_one] using
        N.map_toEuclideanLin_unitary_mul hX_unitary (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hN2X : N (A ⊙ X).toEuclideanLin = 2 * N X.toEuclideanLin := by
      rw [hAX, map_smul, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hop_pos :
      0 < TauCeti.UnitarilyInvariantSeminorm.opNorm
        ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin := by
    rw [opNorm_toEuclideanLin_eq]
    have h1 : (1 : ℝ) ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
      simpa only [Matrix.one_apply_eq, norm_one] using
        norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    linarith
  have hfrob_pos :
      0 < TauCeti.UnitarilyInvariantSeminorm.frobenius
        ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin := by
    rw [TauCeti.UnitarilyInvariantSeminorm.frobenius_apply (EuclideanSpace.basisFun (Fin 2) ℝ)]
    refine Real.sqrt_pos.mpr ?_
    simp
  have hnuc_pos :
      0 < TauCeti.UnitarilyInvariantSeminorm.nuclear
        ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin := by
    have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    obtain ⟨hs0, hs1⟩ := singularValues_diagonal_fin_two 1 1 zero_le_one zero_le_one le_rfl
    rw [h1_diag, nuclear_eq_sum_fin_min, finrank_euclideanSpace, Fintype.card_fin, min_self,
      Fin.sum_univ_two]
    change (diagonal (![1, 1] : Fin 2 → ℝ)).toEuclideanLin.singularValues 0 +
      (diagonal (![1, 1] : Fin 2 → ℝ)).toEuclideanLin.singularValues 1 > 0
    rw [hs0, hs1]
    norm_num
  exact ⟨hsym, hdiag, hsSup, hnot_psd, hAX, hN_scale _ hop_pos, hN_scale _ hfrob_pos,
    hN_scale _ hnuc_pos⟩

end Witnesses

end Matrix

end
