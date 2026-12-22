module

public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import PaperLib.Analysis.OperatorSpace.Multilinear

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Operator-Valued Multilinear Complete Boundedness and Smith's Theorem

This module extends `PaperLib.Analysis.OperatorSpace.CompletelyBounded` and
`PaperLib.Analysis.OperatorSpace.Multilinear` in three directions over any `RCLike` scalar
field `𝕜` (`ℝ` or `ℂ`):
1. Real-valued completely bounded norm `ContinuousLinearMap.cbNorm` and its norm/composition API.
2. **Smith's finite-dimensional target theorem**: for any operator space `E` and any
   finite-dimensional inner product spaces `H₁`, `H₂`, every continuous linear map
   `u : E →L[𝕜] (H₁ →L[𝕜] H₂)` is automatically completely bounded with
   `u.cbNorm = ‖u.opAmplify d d‖`, where `d = max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂)`.
3. **Operator-valued multilinear matrix-product amplifications**
   `ContinuousMultilinearMap.opMatrixAmplify`, extended and real completely bounded norms
   (`opEcbNorm`, `IsOpCompletelyBounded`, `opCbNorm`), bilinear pair domains `BilinDom E₀ E₁`,
   post-composition bounds, scalar-codomain agreement, and concrete matrix separation witnesses.

## Main declarations

- `ContinuousLinearMap.cbNorm`, `ContinuousLinearMap.cbNorm_def`,
  `ContinuousLinearMap.cbNorm_nonneg`, `ContinuousLinearMap.cbNorm_zero`,
  `ContinuousLinearMap.cbNorm_neg`, `ContinuousLinearMap.cbNorm_smul`,
  `ContinuousLinearMap.cbNorm_add_le`, `ContinuousLinearMap.norm_le_cbNorm`,
  `ContinuousLinearMap.norm_opAmplify_le_cbNorm`, `ContinuousLinearMap.cbNorm_le_iff`,
  `ContinuousLinearMap.cbNorm_le_iff_rect`, `ContinuousLinearMap.cbNorm_eq_sSup`,
  `ContinuousLinearMap.cbNorm_comp_le`, `ContinuousLinearMap.cbNorm_id_le`,
  `ContinuousLinearMap.cbNorm_to_self`, `CompletelyBoundedMap.norm_eq_cbNorm`: real completely
  bounded norm API on continuous linear maps.
- `ContinuousLinearMap.norm_opAmplify_le_of_finrank`,
  `ContinuousLinearMap.isCompletelyBounded_of_finiteDimensional_target`,
  `ContinuousLinearMap.cbNorm_eq_norm_opAmplify_of_finiteDimensional_target`,
  `ContinuousLinearMap.cbNorm_eq_norm_opAmplify_col`,
  `ContinuousLinearMap.cbNorm_eq_norm_opAmplify_row`: Smith's finite-dimensional target theorem.
- `ContinuousMultilinearMap.BilinDom`, `ContinuousMultilinearMap.BilinDom.pair`,
  `ContinuousMultilinearMap.BilinDom.pairOpMatrix`, `ContinuousMultilinearMap.mkBilin`,
  `ContinuousMultilinearMap.opMatrixAmplify`, `ContinuousMultilinearMap.opMatrixAmplify_two_apply`,
  `ContinuousMultilinearMap.matrixAmplify_two_apply`,
  `ContinuousMultilinearMap.opEcbNorm`, `ContinuousMultilinearMap.IsOpCompletelyBounded`,
  `ContinuousMultilinearMap.opCbNorm`, `ContinuousMultilinearMap.opCbNorm_self_eq`,
  `ContinuousMultilinearMap.opCbNorm_comp_le`: operator-valued multilinear completely bounded maps.
- `ContinuousLinearMap.exists_fin_two_smith_attainment`,
  `ContinuousMultilinearMap.exists_cstarMatrix_opValued_norm_lt_opCbNorm`: concrete witnesses.

## References

* Erik Christensen, *Bilinear forms, Schur multipliers, complete boundedness and duality*,
  arXiv:2301.05005 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal Matrix InnerProductSpace ComplexOrder

/-! ### Real Completely Bounded Norm API on `ContinuousLinearMap` -/

namespace ContinuousLinearMap

section CBNormAPI

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OperatorSpace 𝕜 G]

/-- Real-valued completely bounded norm `‖u‖_cb := u.ecbNorm.toReal` of `u : E →L[𝕜] F`. -/
noncomputable def cbNorm (u : E →L[𝕜] F) : ℝ := u.ecbNorm.toReal

/-- Definitional unfolding of `ContinuousLinearMap.cbNorm` as `u.ecbNorm.toReal`. -/
lemma cbNorm_def (u : E →L[𝕜] F) : u.cbNorm = u.ecbNorm.toReal := rfl

/-- The completely bounded norm `u.cbNorm` is always nonnegative. -/
@[simp] lemma cbNorm_nonneg (u : E →L[𝕜] F) : 0 ≤ u.cbNorm := ENNReal.toReal_nonneg

/-- The completely bounded norm of the zero map is `0`. -/
@[simp] lemma cbNorm_zero : (0 : E →L[𝕜] F).cbNorm = 0 := by simp [cbNorm_def]

/-- Negation preserves `cbNorm`: `(-u).cbNorm = u.cbNorm`. -/
@[simp] lemma cbNorm_neg (u : E →L[𝕜] F) : (-u).cbNorm = u.cbNorm := by simp [cbNorm_def]

/-- Scalar homogeneity of `cbNorm`: `(c • u).cbNorm = ‖c‖ * u.cbNorm`. -/
@[simp] lemma cbNorm_smul (c : 𝕜) (u : E →L[𝕜] F) : (c • u).cbNorm = ‖c‖ * u.cbNorm := by
  rw [cbNorm_def, cbNorm_def, ecbNorm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]

/-- Triangle inequality for `cbNorm` on completely bounded maps. -/
lemma cbNorm_add_le {u v : E →L[𝕜] F} (hu : u.IsCompletelyBounded 𝕜)
    (hv : v.IsCompletelyBounded 𝕜) : (u + v).cbNorm ≤ u.cbNorm + v.cbNorm := by
  rw [cbNorm_def, cbNorm_def, cbNorm_def, ← ENNReal.toReal_add hu.ne hv.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.ne, hv.ne⟩) (ecbNorm_add_le u v)

/-- Coercing `u.cbNorm` to `ℝ≥0∞` recovers `u.ecbNorm` when `u` is completely bounded. -/
lemma ofReal_cbNorm_eq_ecbNorm {u : E →L[𝕜] F} (hu : u.IsCompletelyBounded 𝕜) :
    ENNReal.ofReal u.cbNorm = u.ecbNorm :=
  ENNReal.ofReal_toReal hu.ne

/-- Every `(m, n)` amplification norm is bounded above by `u.cbNorm` when `u` is completely
bounded. -/
lemma norm_opAmplify_le_cbNorm {u : E →L[𝕜] F} (hu : u.IsCompletelyBounded 𝕜) (m n : ℕ) :
    ‖u.opAmplify m n‖ ≤ u.cbNorm := by
  have h := ENNReal.toReal_mono hu.ne (u.le_ecbNorm_opAmplify m n)
  simpa only [ENNReal.coe_toReal, coe_nnNorm, cbNorm_def] using h

/-- The operator norm `‖u‖` is bounded above by `u.cbNorm` when `u` is completely bounded. -/
lemma norm_le_cbNorm {u : E →L[𝕜] F} (hu : u.IsCompletelyBounded 𝕜) : ‖u‖ ≤ u.cbNorm := by
  rw [← u.norm_opAmplify_one_one]
  exact norm_opAmplify_le_cbNorm hu 1 1

/-- Upper-bound characterization of `u.cbNorm` for a completely bounded map `u`. -/
theorem cbNorm_le_iff {u : E →L[𝕜] F} (hu : u.IsCompletelyBounded 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    u.cbNorm ≤ C ↔ ∀ n : ℕ, ‖u.opAmplify n n‖ ≤ C := by
  refine ⟨fun h n ↦ (norm_opAmplify_le_cbNorm hu n n).trans h, fun h ↦ ?_⟩
  rw [cbNorm_def]
  refine ENNReal.toReal_le_of_le_ofReal hC (iSup_le fun n ↦ ?_)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (h n)

/-- Rectangular upper-bound characterization of `u.cbNorm` for a completely bounded map `u`. -/
theorem cbNorm_le_iff_rect {u : E →L[𝕜] F} (hu : u.IsCompletelyBounded 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    u.cbNorm ≤ C ↔ ∀ m n : ℕ, ‖u.opAmplify m n‖ ≤ C :=
  ⟨fun h m n ↦ (norm_opAmplify_le_cbNorm hu m n).trans h,
    fun h ↦ (cbNorm_le_iff hu hC).mpr fun n ↦ h n n⟩

/-- For a completely bounded map `u`, `u.cbNorm` equals the supremum of its square amplification
norms. -/
theorem cbNorm_eq_sSup {u : E →L[𝕜] F} (hu : u.IsCompletelyBounded 𝕜) :
    u.cbNorm = sSup (Set.range fun n : ℕ ↦ ‖u.opAmplify n n‖) := by
  have hbdd := (isCompletelyBounded_iff_bddAbove u).mp hu
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦
    hn ▸ norm_opAmplify_le_cbNorm hu n n)
  exact (cbNorm_le_iff hu ((norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩))).mpr
    fun n ↦ le_csSup hbdd ⟨n, rfl⟩

/-- Submultiplicativity of `cbNorm` under composition of completely bounded maps. -/
lemma cbNorm_comp_le {v : F →L[𝕜] G} {u : E →L[𝕜] F} (hv : v.IsCompletelyBounded 𝕜)
    (hu : u.IsCompletelyBounded 𝕜) : (v.comp u).cbNorm ≤ v.cbNorm * u.cbNorm := by
  rw [cbNorm_def, cbNorm_def, cbNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hv.ne hu.ne) (ecbNorm_comp_le v u)

/-- The identity map has `cbNorm` at most `1`. -/
lemma cbNorm_id_le : (ContinuousLinearMap.id 𝕜 E).cbNorm ≤ 1 := by
  rw [cbNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ecbNorm_id_le (𝕜 := 𝕜) (E := E))

/-- Scalar functionals `φ : E →L[𝕜] 𝕜` satisfy `φ.cbNorm = ‖φ‖`. -/
@[simp] lemma cbNorm_to_self (φ : E →L[𝕜] 𝕜) : φ.cbNorm = ‖φ‖ := by
  simp [cbNorm_def]

end CBNormAPI

end ContinuousLinearMap

namespace CompletelyBoundedMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]

/-- The norm of `u : CompletelyBoundedMap 𝕜 E F` equals `u.toContinuousLinearMap.cbNorm`. -/
lemma norm_eq_cbNorm (u : CompletelyBoundedMap 𝕜 E F) :
    ‖u‖ = u.toContinuousLinearMap.cbNorm := rfl

end CompletelyBoundedMap

/-! ### Smith's Finite-Dimensional Target Theorem -/

namespace ContinuousLinearMap

section SmithTarget

variable {𝕜 E H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]

private lemma l2OpNorm_le_one_of_diag_proj {k d : ℕ} (s : ℕ)
    (V : Matrix (Fin k) (Fin d) 𝕜)
    (hVV : Vᴴ * V = Matrix.diagonal fun q : Fin d ↦ if q.val < s then (1 : 𝕜) else 0) :
    Matrix.l2OpNorm V ≤ 1 := by
  classical
  have hdiag : Matrix.l2OpNorm (Vᴴ * V) ≤ 1 := by
    rw [hVV, Matrix.l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.l2_opNorm_def, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ by split_ifs <;> simp
  have hsq : Matrix.l2OpNorm V * Matrix.l2OpNorm V ≤ 1 := by
    rw [Matrix.l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.l2_opNorm_def, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_def,
      ← Matrix.l2OpNorm_def]
    exact hdiag
  nlinarith [Matrix.l2OpNorm_nonneg V]

private lemma sum_univ_of_not_lt {d s : ℕ} (hsd : s ≤ d) {β : Type*} [AddCommMonoid β]
    (f : Fin d → β) (hf : ∀ q : Fin d, ¬ q.val < s → f q = 0) :
    ∑ q : Fin d, f q = ∑ l : Fin s, f (Fin.castLE hsd l) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hsd))) ?_,
    Finset.sum_map]
  · rfl
  · intro q _ hq
    exact hf q fun hlt ↦ hq (Finset.mem_map.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma exists_orthonormal_col_factor {k r d : ℕ} (hrd : r ≤ d)
    (M : Matrix (Fin k) (Fin r) 𝕜) :
    ∃ (V : Matrix (Fin k) (Fin d) 𝕜) (M₀ : Matrix (Fin d) (Fin r) 𝕜),
      Matrix.l2OpNorm V ≤ 1 ∧ V * M₀ = M ∧
        ∑ q : Fin d, ∑ a : Fin r, ‖M₀ q a‖ ^ 2 = ∑ t : Fin k, ∑ a : Fin r, ‖M t a‖ ^ 2 := by
  classical
  let cols : Fin r → EuclideanSpace 𝕜 (Fin k) := fun a ↦ WithLp.toLp 2 fun t ↦ M t a
  let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin k)) := Submodule.span 𝕜 (Set.range cols)
  have hS_fin : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let s : ℕ := Module.finrank 𝕜 S
  have hs_le_r : s ≤ r := by
    have h1 := finrank_span_le_card (R := 𝕜) (Set.range cols)
    have h2 : (Set.range cols).toFinset.card ≤ Fintype.card (Fin r) := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := cols)
    have h3 : (Set.range cols).toFinset.card ≤ r := h2.trans (by simp)
    exact h1.trans h3
  have hsd : s ≤ d := hs_le_r.trans hrd
  let e := stdOrthonormalBasis 𝕜 S
  let V : Matrix (Fin k) (Fin d) 𝕜 := Matrix.of fun t q ↦
    if hq : q.val < s then ((e ⟨q.val, hq⟩ : S) : EuclideanSpace 𝕜 (Fin k)).ofLp t else 0
  have hVV : Vᴴ * V = Matrix.diagonal fun q : Fin d ↦ if q.val < s then (1 : 𝕜) else 0 := by
    ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases h1 : q₁.val < s <;> by_cases h2 : q₂.val < s
    · have hV₁ (t : Fin k) :
          V t q₁ = ((e ⟨q₁.val, h1⟩ : S) : EuclideanSpace 𝕜 (Fin k)).ofLp t := by
        simp [V, h1]
      have hV₂ (t : Fin k) :
          V t q₂ = ((e ⟨q₂.val, h2⟩ : S) : EuclideanSpace 𝕜 (Fin k)).ofLp t := by
        simp [V, h2]
      have hinner :
          (∑ t : Fin k, Vᴴ q₁ t * V t q₂) =
            ⟪((e ⟨q₁.val, h1⟩ : S) : EuclideanSpace 𝕜 (Fin k)),
              ((e ⟨q₂.val, h2⟩ : S) : EuclideanSpace 𝕜 (Fin k))⟫_𝕜 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Matrix.conjTranspose_apply, hV₁, hV₂, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
      rw [hinner, ← Submodule.coe_inner, orthonormal_iff_ite.mp e.orthonormal]
      by_cases hq : q₁ = q₂
      · subst hq; simp [h1]
      · have hne : (⟨q₁.val, h1⟩ : Fin s) ≠ ⟨q₂.val, h2⟩ := fun h ↦
          hq (Fin.ext (congrArg (Fin.val : Fin s → ℕ) h))
        simp [hq, hne]
    · have hzero (t : Fin k) : V t q₂ = 0 := by simp [V, h2]
      simp only [hzero, mul_zero, Finset.sum_const_zero]
      by_cases hq : q₁ = q₂
      · subst hq; exact absurd h1 h2
      · simp [hq]
    · have hzero (t : Fin k) : V t q₁ = 0 := by simp [V, h1]
      simp only [Matrix.conjTranspose_apply, hzero, star_zero, zero_mul, Finset.sum_const_zero]
      by_cases hq : q₁ = q₂
      · subst hq; exact absurd h2 h1
      · simp [hq]
    · have hzero (t : Fin k) : V t q₁ = 0 := by simp [V, h1]
      simp only [Matrix.conjTranspose_apply, hzero, star_zero, zero_mul, Finset.sum_const_zero]
      by_cases hq : q₁ = q₂
      · subst hq; simp [h1]
      · simp [hq]
  let M₀ : Matrix (Fin d) (Fin r) 𝕜 := Vᴴ * M
  have hcoeff (a : Fin r) (l : Fin s) :
      e.repr ⟨cols a, Submodule.subset_span ⟨a, rfl⟩⟩ l = M₀ (Fin.castLE hsd l) a := by
    rw [e.repr_apply_apply, Submodule.coe_inner, PiLp.inner_apply]
    simp only [M₀, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    have hV : V t' (Fin.castLE hsd l) = ((e l : S) : EuclideanSpace 𝕜 (Fin k)).ofLp t' := by
      simp [V, l.isLt]
    rw [hV, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  refine ⟨V, M₀, l2OpNorm_le_one_of_diag_proj s V hVV, ?_, ?_⟩
  · ext t a
    let ca : S := ⟨cols a, Submodule.subset_span ⟨a, rfl⟩⟩
    have hexp : ∑ l : Fin s, (e.repr ca) l • e l = ca := by
      simpa only [← e.repr_apply_apply] using e.sum_repr' ca
    have hcoord := congrArg (fun v : S ↦ (v : EuclideanSpace 𝕜 (Fin k)).ofLp t) hexp
    have hLHS_coord : (∑ l : Fin s, (e.repr ca) l • ((e l : S) : EuclideanSpace 𝕜 (Fin k))).ofLp t =
        M t a := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ca, cols] using hcoord
    change (V * M₀) t a = M t a
    rw [Matrix.mul_apply, sum_univ_of_not_lt hsd (fun q ↦ V t q * M₀ q a)
      fun q hnq ↦ by simp [V, hnq]]
    rw [← hLHS_coord]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hV : V t (Fin.castLE hsd l) = ((e l : S) : EuclideanSpace 𝕜 (Fin k)).ofLp t := by
      simp [V, l.isLt]
    rw [hV, hcoeff a l, mul_comm]
  · rw [Finset.sum_comm]
    nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let ca : S := ⟨cols a, Submodule.subset_span ⟨a, rfl⟩⟩
    have hparse : ∑ l : Fin s, ‖e.repr ca l‖ ^ 2 = ‖ca‖ ^ 2 := by
      rw [← e.repr.norm_map ca, EuclideanSpace.norm_sq_eq]
    have hnorm_ca : ‖ca‖ ^ 2 = ∑ t : Fin k, ‖M t a‖ ^ 2 := by
      change ‖cols a‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq]
    have hM₀_sum : ∑ q : Fin d, ‖M₀ q a‖ ^ 2 = ∑ l : Fin s, ‖e.repr ca l‖ ^ 2 := by
      rw [sum_univ_of_not_lt hsd (fun q ↦ ‖M₀ q a‖ ^ 2) fun q hnq ↦ by
        have hzero : M₀ q a = 0 := by
          simp [M₀, Matrix.mul_apply, Matrix.conjTranspose_apply, V, hnq]
        simp [hzero]]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hcoeff a l]
    rw [hM₀_sum, hparse, hnorm_ca]

/-- **Smith's Finite-Dimensional Target Theorem (Amplification Bound)**: for any operator space
`E` and finite-dimensional inner product spaces `H₁, H₂`, every `(m, n)` amplification of
`u : E →L[𝕜] (H₁ →L[𝕜] H₂)` is bounded in operator norm by `‖u.opAmplify d d‖`, where
`d = max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂)`. -/
theorem norm_opAmplify_le_of_finrank (u : E →L[𝕜] (H₁ →L[𝕜] H₂)) (m n : ℕ) :
    ‖u.opAmplify m n‖ ≤
      ‖u.opAmplify (max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂))
        (max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂))‖ := by
  let r := Module.finrank 𝕜 H₁
  let m₂ := Module.finrank 𝕜 H₂
  let d := max r m₂
  change ‖u.opAmplify m n‖ ≤ ‖u.opAmplify d d‖
  refine (u.opAmplify m n).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  change ‖blockCLM (x.toMatrix.map u)‖ ≤ ‖u.opAmplify d d‖ * ‖x‖
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg x))
    fun Λ ↦ ?_
  let z := blockCLM (x.toMatrix.map u) Λ
  by_cases hz : ‖z‖ = 0
  · change ‖z‖ ≤ _; rw [hz]; exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg x))
      (norm_nonneg Λ)
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    let Θ : PiLp 2 (fun _ : Fin m ↦ H₂) := z
    let b₁ := stdOrthonormalBasis 𝕜 H₁
    let b₂ := stdOrthonormalBasis 𝕜 H₂
    let Lmat : Matrix (Fin n) (Fin r) 𝕜 := Matrix.of fun t a ↦ b₁.repr (Λ t) a
    let Tmat : Matrix (Fin m) (Fin m₂) 𝕜 := Matrix.of fun s i ↦ b₂.repr (Θ s) i
    obtain ⟨V₁, L₀, hV₁, hVL, hL₀_sq⟩ := exists_orthonormal_col_factor (le_max_left r m₂) Lmat
    obtain ⟨V₂, T₀, hV₂, hVT, hT₀_sq⟩ := exists_orthonormal_col_factor (le_max_right r m₂) Tmat
    let Λ₀ : PiLp 2 (fun _ : Fin d ↦ H₁) := WithLp.toLp 2 fun q ↦ ∑ a : Fin r, L₀ q a • b₁ a
    let Θ₀ : PiLp 2 (fun _ : Fin d ↦ H₂) := WithLp.toLp 2 fun p ↦ ∑ i : Fin m₂, T₀ p i • b₂ i
    have hΛ₀_norm : ‖Λ₀‖ = ‖Λ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hLHS : ∑ q : Fin d, ‖Λ₀ q‖ ^ 2 = ∑ q : Fin d, ∑ a : Fin r, ‖L₀ q a‖ ^ 2 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hrepr : b₁.repr (Λ₀ q) = WithLp.toLp 2 (fun a : Fin r ↦ L₀ q a) := by
          ext a
          rw [b₁.repr_apply_apply]
          change ⟪b₁ a, ∑ a' : Fin r, L₀ q a' • b₁ a'⟫_𝕜 = L₀ q a
          rw [inner_sum]
          simp_rw [inner_smul_right, orthonormal_iff_ite.mp b₁.orthonormal]
          simp
        rw [← b₁.repr.norm_map (Λ₀ q), hrepr, EuclideanSpace.norm_sq_eq]
      have hRHS : ∑ t : Fin n, ‖Λ t‖ ^ 2 = ∑ t : Fin n, ∑ a : Fin r, ‖Lmat t a‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← b₁.repr.norm_map (Λ t), EuclideanSpace.norm_sq_eq]
        rfl
      rw [hLHS, hRHS, hL₀_sq]
    have hΘ₀_norm : ‖Θ₀‖ = ‖Θ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hLHS : ∑ p : Fin d, ‖Θ₀ p‖ ^ 2 = ∑ p : Fin d, ∑ i : Fin m₂, ‖T₀ p i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hrepr : b₂.repr (Θ₀ p) = WithLp.toLp 2 (fun i : Fin m₂ ↦ T₀ p i) := by
          ext i
          rw [b₂.repr_apply_apply]
          change ⟪b₂ i, ∑ i' : Fin m₂, T₀ p i' • b₂ i'⟫_𝕜 = T₀ p i
          rw [inner_sum]
          simp_rw [inner_smul_right, orthonormal_iff_ite.mp b₂.orthonormal]
          simp
        rw [← b₂.repr.norm_map (Θ₀ p), hrepr, EuclideanSpace.norm_sq_eq]
      have hRHS : ∑ s : Fin m, ‖Θ s‖ ^ 2 = ∑ s : Fin m, ∑ i : Fin m₂, ‖Tmat s i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← b₂.repr.norm_map (Θ s), EuclideanSpace.norm_sq_eq]
        rfl
      rw [hLHS, hRHS, hT₀_sq]
    let A₀ : Matrix (Fin d) (Fin d) E := Matrix.opBimodule V₂ᴴ x.toMatrix V₁
    have hA₀_norm : OperatorSpace.matrixNorm 𝕜 d d A₀ ≤ ‖x‖ := by
      calc OperatorSpace.matrixNorm 𝕜 d d A₀
          ≤ Matrix.l2OpNorm V₂ᴴ * OperatorSpace.matrixNorm 𝕜 m n x.toMatrix *
              Matrix.l2OpNorm V₁ := OperatorSpace.ruan_bimodule_le V₂ᴴ x.toMatrix V₁
        _ ≤ 1 * ‖x‖ * 1 := by
            rw [Matrix.l2OpNorm_conjTranspose, OpMatrix.norm_def]
            exact mul_le_mul (mul_le_mul hV₂ le_rfl (OperatorSpace.matrixNorm_nonneg _)
              zero_le_one) hV₁ (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one
                (OperatorSpace.matrixNorm_nonneg _))
        _ = ‖x‖ := by ring
    have hinner :
        ⟪Θ, blockCLM (x.toMatrix.map u) Λ⟫_𝕜 = ⟪Θ₀, blockCLM (A₀.map u) Λ₀⟫_𝕜 := by
      have hΛ_exp (t : Fin n) :
          Λ.ofLp t = ∑ q : Fin d, ∑ a : Fin r, (V₁ t q * L₀ q a) • b₁ a := by
        rw [← b₁.sum_repr' (Λ.ofLp t)]
        have hc (a : Fin r) : ⟪b₁ a, Λ.ofLp t⟫_𝕜 = ∑ q : Fin d, V₁ t q * L₀ q a := by
          rw [← b₁.repr_apply_apply]
          have := congrFun (congrFun hVL t) a
          simpa [Lmat, Matrix.mul_apply] using this.symm
        simp_rw [hc, Finset.sum_smul]
        exact Finset.sum_comm
      have hΘ_exp (s : Fin m) :
          Θ.ofLp s = ∑ p : Fin d, ∑ i : Fin m₂, (V₂ s p * T₀ p i) • b₂ i := by
        rw [← b₂.sum_repr' (Θ.ofLp s)]
        have hc (i : Fin m₂) : ⟪b₂ i, Θ.ofLp s⟫_𝕜 = ∑ p : Fin d, V₂ s p * T₀ p i := by
          rw [← b₂.repr_apply_apply]
          have := congrFun (congrFun hVT s) i
          simpa [Tmat, Matrix.mul_apply] using this.symm
        simp_rw [hc, Finset.sum_smul]
        exact Finset.sum_comm
      have hLHS :
          ⟪Θ, blockCLM (x.toMatrix.map u) Λ⟫_𝕜 =
            ∑ s : Fin m, ∑ t : Fin n, ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin m₂, ∑ a : Fin r,
              star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        conv_lhs => rhs; rw [blockCLM_apply]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        change ⟪Θ.ofLp s, u (x.toMatrix s t) (Λ.ofLp t)⟫_𝕜 = _
        rw [hΘ_exp s, hΛ_exp t]
        simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun a _ ↦ ?_
        have hV₂H : star (V₂ s p) = V₂ᴴ p s := rfl
        rw [map_mul, ← RCLike.star_def, hV₂H]
        ring
      have hRHS :
          ⟪Θ₀, blockCLM (A₀.map u) Λ₀⟫_𝕜 =
            ∑ s : Fin m, ∑ t : Fin n, ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin m₂, ∑ a : Fin r,
              star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜 := by
        rw [PiLp.inner_apply]
        have hstep1 :
            (∑ p : Fin d, ⟪Θ₀.ofLp p, blockCLM (A₀.map u) Λ₀ p⟫_𝕜) =
              ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin m₂, ∑ a : Fin r, ∑ s : Fin m, ∑ t : Fin n,
                star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                  ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [blockCLM_apply, inner_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change ⟪∑ i : Fin m₂, T₀ p i • b₂ i,
              u (A₀ p q) (∑ a : Fin r, L₀ q a • b₁ a)⟫_𝕜 = _
          simp_rw [A₀, Matrix.opBimodule_apply, map_sum, map_smul, sum_apply, smul_apply]
          simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
          simp_rw [inner_sum, inner_smul_right, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
              rw [← RCLike.star_def]; ring
        rw [hstep1]
        have hmove_a (p q : Fin d) :
            (∑ i : Fin m₂, ∑ a : Fin r, ∑ s : Fin m, ∑ t : Fin n,
              star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜) =
              ∑ s : Fin m, ∑ t : Fin n, ∑ i : Fin m₂, ∑ a : Fin r,
                star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                  ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜 := by
          calc ∑ i : Fin m₂, ∑ a : Fin r, ∑ s : Fin m, ∑ t : Fin n,
                star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                  ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜
              = ∑ i : Fin m₂, ∑ s : Fin m, ∑ t : Fin n, ∑ a : Fin r,
                  star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                    ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
            _ = ∑ s : Fin m, ∑ t : Fin n, ∑ i : Fin m₂, ∑ a : Fin r,
                  star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                    ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        simp_rw [hmove_a]
        have hmove_q (p : Fin d) :
            (∑ q : Fin d, ∑ s : Fin m, ∑ t : Fin n, ∑ i : Fin m₂, ∑ a : Fin r,
              star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜) =
              ∑ s : Fin m, ∑ t : Fin n, ∑ q : Fin d, ∑ i : Fin m₂, ∑ a : Fin r,
                star (T₀ p i) * V₂ᴴ p s * V₁ t q * L₀ q a *
                  ⟪b₂ i, u (x.toMatrix s t) (b₁ a)⟫_𝕜 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        simp_rw [hmove_q]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
      rw [hLHS, hRHS]
    have hsq : ‖z‖ * ‖z‖ ≤ ‖u.opAmplify d d‖ * ‖x‖ * ‖Λ‖ * ‖z‖ := by
      have hself : ‖z‖ * ‖z‖ = ‖⟪Θ, blockCLM (x.toMatrix.map u) Λ⟫_𝕜‖ := by
        change ‖z‖ * ‖z‖ = ‖⟪z, z⟫_𝕜‖
        rw [← sq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
          abs_of_nonneg (sq_nonneg _)]
      rw [hself, hinner]
      have huA₀ : ‖blockCLM (A₀.map u)‖ ≤ ‖u.opAmplify d d‖ * ‖x‖ := by
        calc ‖blockCLM (A₀.map u)‖
            = OperatorSpace.matrixNorm 𝕜 d d (A₀.map u) := (matrixNorm_apply d d _).symm
          _ ≤ ‖u.opAmplify d d‖ * OperatorSpace.matrixNorm 𝕜 d d A₀ :=
              u.matrixNorm_map_le_opAmplify d d A₀
          _ ≤ ‖u.opAmplify d d‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_left hA₀_norm (norm_nonneg _)
      calc ‖⟪Θ₀, blockCLM (A₀.map u) Λ₀⟫_𝕜‖
          ≤ ‖Θ₀‖ * ‖blockCLM (A₀.map u) Λ₀‖ := norm_inner_le_norm _ _
        _ ≤ ‖Θ₀‖ * (‖blockCLM (A₀.map u)‖ * ‖Λ₀‖) :=
            mul_le_mul_of_nonneg_left ((blockCLM (A₀.map u)).le_opNorm Λ₀) (norm_nonneg _)
        _ ≤ ‖z‖ * (‖u.opAmplify d d‖ * ‖x‖ * ‖Λ‖) := by
            rw [hΘ₀_norm, hΛ₀_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right huA₀ (norm_nonneg _)) (norm_nonneg _)
        _ = ‖u.opAmplify d d‖ * ‖x‖ * ‖Λ‖ * ‖z‖ := by ring
    exact le_of_mul_le_mul_right hsq hz_pos

/-- Every continuous linear map from an operator space into finite-dimensional Hilbert operators
`H₁ →L[𝕜] H₂` is automatically completely bounded. -/
theorem isCompletelyBounded_of_finiteDimensional_target (u : E →L[𝕜] (H₁ →L[𝕜] H₂)) :
    u.IsCompletelyBounded 𝕜 :=
  (isCompletelyBounded_iff_bddAbove u).mpr
    ⟨_, Set.forall_mem_range.mpr fun n ↦ norm_opAmplify_le_of_finrank u n n⟩

/-- **Smith's Finite-Dimensional Target CB Norm Formula**:
`u.cbNorm = ‖u.opAmplify d d‖` where `d = max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂)`. -/
theorem cbNorm_eq_norm_opAmplify_of_finiteDimensional_target (u : E →L[𝕜] (H₁ →L[𝕜] H₂)) :
    u.cbNorm =
      ‖u.opAmplify (max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂))
        (max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂))‖ := by
  let d := max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₂)
  have hu := isCompletelyBounded_of_finiteDimensional_target u
  exact le_antisymm
    ((cbNorm_le_iff hu (norm_nonneg _)).mpr fun n ↦ norm_opAmplify_le_of_finrank u n n)
    (norm_opAmplify_le_cbNorm hu d d)

/-- Specialization of Smith's theorem to column targets `EuclideanSpace 𝕜 (Fin 1) →L[𝕜] H₂`
with `1 ≤ Module.finrank 𝕜 H₂`:
`u.cbNorm = ‖u.opAmplify (Module.finrank 𝕜 H₂) (Module.finrank 𝕜 H₂)‖`. -/
theorem cbNorm_eq_norm_opAmplify_col
    (u : E →L[𝕜] (EuclideanSpace 𝕜 (Fin 1) →L[𝕜] H₂)) (hm : 1 ≤ Module.finrank 𝕜 H₂) :
    u.cbNorm = ‖u.opAmplify (Module.finrank 𝕜 H₂) (Module.finrank 𝕜 H₂)‖ := by
  have hmax : max (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 1))) (Module.finrank 𝕜 H₂) =
      Module.finrank 𝕜 H₂ := by
    rw [finrank_euclideanSpace_fin]
    exact max_eq_right hm
  have h := cbNorm_eq_norm_opAmplify_of_finiteDimensional_target u
  rwa [hmax] at h

/-- Specialization of Smith's theorem to row targets `H₁ →L[𝕜] EuclideanSpace 𝕜 (Fin 1)`
with `1 ≤ Module.finrank 𝕜 H₁`:
`u.cbNorm = ‖u.opAmplify (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₁)‖`. -/
theorem cbNorm_eq_norm_opAmplify_row
    (u : E →L[𝕜] (H₁ →L[𝕜] EuclideanSpace 𝕜 (Fin 1))) (hn : 1 ≤ Module.finrank 𝕜 H₁) :
    u.cbNorm = ‖u.opAmplify (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 H₁)‖ := by
  have hmax : max (Module.finrank 𝕜 H₁) (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 1))) =
      Module.finrank 𝕜 H₁ := by
    rw [finrank_euclideanSpace_fin]
    exact max_eq_left hn
  have h := cbNorm_eq_norm_opAmplify_of_finiteDimensional_target u
  rwa [hmax] at h

end SmithTarget

end ContinuousLinearMap

/-! ### Bilinear Pair Domains `BilinDom E₀ E₁` -/

section BilinDomSec

universe u

namespace ContinuousMultilinearMap

/-- Two-slot dependent family `r ↦ cond (r == 0) E₀ E₁` indexing heterogeneous bilinear domains
`E₀ × E₁` inside `ContinuousMultilinearMap`. -/
def BilinDom (E₀ E₁ : Type u) (r : Fin 2) : Type u :=
  cond (r == 0) E₀ E₁

namespace BilinDom

variable {𝕜 : Type*} {E₀ E₁ : Type u}

/-- `NormedAddCommGroup` on each slot of `BilinDom E₀ E₁`. -/
instance instNormedAddCommGroup [NormedAddCommGroup E₀] [NormedAddCommGroup E₁]
    (r : Fin 2) : NormedAddCommGroup (BilinDom E₀ E₁ r) :=
  match r with
  | ⟨0, _⟩ => ‹NormedAddCommGroup E₀›
  | ⟨1, _⟩ => ‹NormedAddCommGroup E₁›

/-- `NormedSpace 𝕜` on each slot of `BilinDom E₀ E₁`. -/
instance instNormedSpace [RCLike 𝕜] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    (r : Fin 2) : NormedSpace 𝕜 (BilinDom E₀ E₁ r) :=
  match r with
  | ⟨0, _⟩ => ‹NormedSpace 𝕜 E₀›
  | ⟨1, _⟩ => ‹NormedSpace 𝕜 E₁›

/-- `OperatorSpace 𝕜` on each slot of `BilinDom E₀ E₁`. -/
noncomputable instance instOperatorSpace [RCLike 𝕜]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [OperatorSpace 𝕜 E₀]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [OperatorSpace 𝕜 E₁]
    (r : Fin 2) : OperatorSpace 𝕜 (BilinDom E₀ E₁ r) :=
  match r with
  | ⟨0, _⟩ => ‹OperatorSpace 𝕜 E₀›
  | ⟨1, _⟩ => ‹OperatorSpace 𝕜 E₁›

/-- Packs `(x, y) : E₀ × E₁` into a dependent tuple `∀ r : Fin 2, BilinDom E₀ E₁ r`. -/
def pair (x : E₀) (y : E₁) : ∀ r : Fin 2, BilinDom E₀ E₁ r
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- Evaluating `BilinDom.pair x y` at index `0` returns `x`. -/
@[simp, grind =] lemma pair_zero (x : E₀) (y : E₁) : pair x y 0 = x := rfl

/-- Evaluating `BilinDom.pair x y` at index `1` returns `y`. -/
@[simp, grind =] lemma pair_one (x : E₀) (y : E₁) : pair x y 1 = y := rfl

/-- Any dependent tuple `v : ∀ r : Fin 2, BilinDom E₀ E₁ r` equals `BilinDom.pair (v 0) (v 1)`. -/
@[simp] lemma pair_eta (v : ∀ r : Fin 2, BilinDom E₀ E₁ r) : pair (v 0) (v 1) = v := by
  ext r; fin_cases r <;> rfl

/-- Updating `BilinDom.pair x y` at index `0` yields `BilinDom.pair x' y`. -/
@[simp] lemma update_pair_zero (x x' : E₀) (y : E₁) :
    Function.update (pair x y) 0 x' = pair x' y := by
  ext r; fin_cases r <;> rfl

/-- Updating `BilinDom.pair x y` at index `1` yields `BilinDom.pair x y'`. -/
@[simp] lemma update_pair_one (x : E₀) (y y' : E₁) :
    Function.update (pair x y) 1 y' = pair x y' := by
  ext r; fin_cases r <;> rfl

/-- Packs `(A, B) : OpMatrix 𝕜 m m E₀ × OpMatrix 𝕜 m m E₁` into a dependent tuple
`∀ r : Fin 2, OpMatrix 𝕜 m m (BilinDom E₀ E₁ r)`. -/
def pairOpMatrix (𝕜 : Type*) (m : ℕ) (A : OpMatrix 𝕜 m m E₀) (B : OpMatrix 𝕜 m m E₁) :
    ∀ r : Fin 2, OpMatrix 𝕜 m m (BilinDom E₀ E₁ r)
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

/-- Evaluating `BilinDom.pairOpMatrix 𝕜 m A B` at index `0` returns `A`. -/
@[simp, grind =] lemma pairOpMatrix_zero (𝕜 : Type*) (m : ℕ)
    (A : OpMatrix 𝕜 m m E₀) (B : OpMatrix 𝕜 m m E₁) :
    pairOpMatrix 𝕜 m A B 0 = A := rfl

/-- Evaluating `BilinDom.pairOpMatrix 𝕜 m A B` at index `1` returns `B`. -/
@[simp, grind =] lemma pairOpMatrix_one (𝕜 : Type*) (m : ℕ)
    (A : OpMatrix 𝕜 m m E₀) (B : OpMatrix 𝕜 m m E₁) :
    pairOpMatrix 𝕜 m A B 1 = B := rfl

end BilinDom

/-! ### Operator-Valued Multilinear Matrix Amplifications and `opCbNorm` -/


section MkBilin

variable {𝕜 : Type*} [RCLike 𝕜] {E₀ E₁ : Type u} {F : Type*}
  [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Constructs a continuous bilinear `ContinuousMultilinearMap 𝕜 (BilinDom E₀ E₁) F` from an
algebraic bilinear map `B : E₀ →ₗ[𝕜] E₁ →ₗ[𝕜] F` satisfying `‖B x y‖ ≤ C * ‖x‖ * ‖y‖`. -/
noncomputable def mkBilin (B : E₀ →ₗ[𝕜] E₁ →ₗ[𝕜] F) (C : ℝ)
    (hC : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) :
    ContinuousMultilinearMap 𝕜 (BilinDom E₀ E₁) F :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ B (v 0) (v 1)
      map_update_add' := fun v r x y ↦ by
        obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl]
        · have h0 (z : E₀) : (Function.update v 0 z 0 : E₀) = z := Function.update_self 0 z v
          have h1 (z : E₀) : (Function.update v 0 z 1 : E₁) = v 1 :=
            Function.update_of_ne
              (fun h : (1 : Fin 2) = 0 ↦ absurd (congrArg Fin.val h) (by decide)) z v
          exact (congrArg₂ (fun a b ↦ B a b) (h0 (x + y)) (h1 (x + y))).trans <|
            ((B.flip (v 1)).map_add x y).trans
              (congrArg₂ (· + ·)
                (congrArg₂ (fun a b ↦ B a b) (h0 x) (h1 x)).symm
                (congrArg₂ (fun a b ↦ B a b) (h0 y) (h1 y)).symm)
        · have h0 (z : E₁) : (Function.update v 1 z 0 : E₀) = v 0 :=
            Function.update_of_ne
              (fun h : (0 : Fin 2) = 1 ↦ absurd (congrArg Fin.val h) (by decide)) z v
          have h1 (z : E₁) : (Function.update v 1 z 1 : E₁) = z := Function.update_self 1 z v
          exact (congrArg₂ (fun a b ↦ B a b) (h0 (x + y)) (h1 (x + y))).trans <|
            ((B (v 0)).map_add x y).trans
              (congrArg₂ (· + ·)
                (congrArg₂ (fun a b ↦ B a b) (h0 x) (h1 x)).symm
                (congrArg₂ (fun a b ↦ B a b) (h0 y) (h1 y)).symm)
      map_update_smul' := fun v r c x ↦ by
        obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl]
        · have h0 (z : E₀) : (Function.update v 0 z 0 : E₀) = z := Function.update_self 0 z v
          have h1 (z : E₀) : (Function.update v 0 z 1 : E₁) = v 1 :=
            Function.update_of_ne
              (fun h : (1 : Fin 2) = 0 ↦ absurd (congrArg Fin.val h) (by decide)) z v
          exact (congrArg₂ (fun a b ↦ B a b) (h0 (c • x)) (h1 (c • x))).trans <|
            ((B.flip (v 1)).map_smul c x).trans
              (congrArg (c • ·) (congrArg₂ (fun a b ↦ B a b) (h0 x) (h1 x)).symm)
        · have h0 (z : E₁) : (Function.update v 1 z 0 : E₀) = v 0 :=
            Function.update_of_ne
              (fun h : (0 : Fin 2) = 1 ↦ absurd (congrArg Fin.val h) (by decide)) z v
          have h1 (z : E₁) : (Function.update v 1 z 1 : E₁) = z := Function.update_self 1 z v
          exact (congrArg₂ (fun a b ↦ B a b) (h0 (c • x)) (h1 (c • x))).trans <|
            ((B (v 0)).map_smul c x).trans
              (congrArg (c • ·) (congrArg₂ (fun a b ↦ B a b) (h0 x) (h1 x)).symm) }
    C fun v ↦ by
      rw [Fin.prod_univ_two]
      exact (hC (v 0) (v 1)).trans_eq (mul_assoc C _ _)

/-- Evaluating `mkBilin B C hC` on `BilinDom.pair x y` gives `B x y`. -/
@[simp, grind =] lemma mkBilin_pair (B : E₀ →ₗ[𝕜] E₁ →ₗ[𝕜] F) (C : ℝ)
    (hC : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (x : E₀) (y : E₁) :
    mkBilin B C hC (BilinDom.pair x y) = B x y := rfl

end MkBilin

section OpValuedAmplify

variable {𝕜 : Type*} [RCLike 𝕜] {t : ℕ} {E : Fin t → Type*} {F G : Type*}
  [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace 𝕜 (E r)] [∀ r, OperatorSpace 𝕜 (E r)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OperatorSpace 𝕜 G]

omit [RCLike 𝕜] [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace 𝕜 (E r)]
  [∀ r, OperatorSpace 𝕜 (E r)] in
private lemma update_opMatrix_entry' {m : ℕ} [DecidableEq (Fin t)]
    (X : ∀ r, OpMatrix 𝕜 m m (E r)) (r : Fin t) (Y : OpMatrix 𝕜 m m (E r))
    (p : Fin (t + 1) → Fin m) :
    (fun s : Fin t ↦ (Function.update X r Y s).toMatrix (p s.castSucc) (p s.succ)) =
      Function.update (fun s : Fin t ↦ (X s).toMatrix (p s.castSucc) (p s.succ)) r
        (Y.toMatrix (p r.castSucc) (p r.succ)) := by
  funext s; by_cases hs : s = r
  · subst hs; simp
  · simp [hs]

/-- The `m`-th operator-valued matrix-product amplification of
`T : ContinuousMultilinearMap 𝕜 E F`, contracting `T` along all index paths
`p : Fin (t + 1) → Fin m` from `i` to `j`. -/
noncomputable def opMatrixAmplify (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    ContinuousMultilinearMap 𝕜 (fun r ↦ OpMatrix 𝕜 m m (E r)) (OpMatrix 𝕜 m m F) :=
  MultilinearMap.mkContinuous
    { toFun := fun X ↦ OpMatrix.ofMatrix <| Matrix.of fun i j ↦
        ∑ p : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j },
          T (fun r ↦ (X r).toMatrix (p.val r.castSucc) (p.val r.succ))
      map_update_add' := fun X r Y₁ Y₂ ↦ by
        apply OpMatrix.ext; ext i j
        simp only [OpMatrix.toMatrix_ofMatrix, OpMatrix.toMatrix_add, Matrix.of_apply,
          Matrix.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [update_opMatrix_entry' X r (Y₁ + Y₂), update_opMatrix_entry' X r Y₁,
          update_opMatrix_entry' X r Y₂, OpMatrix.toMatrix_add, Matrix.add_apply, T.map_update_add]
      map_update_smul' := fun X r c Y ↦ by
        apply OpMatrix.ext; ext i j
        simp only [OpMatrix.toMatrix_ofMatrix, OpMatrix.toMatrix_smul, Matrix.of_apply,
          Matrix.smul_apply, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [update_opMatrix_entry' X r (c • Y), update_opMatrix_entry' X r Y,
          OpMatrix.toMatrix_smul, Matrix.smul_apply, T.map_update_smul] }
    ((m : ℝ) ^ (t + 1) * ‖T‖) fun X ↦ by
      change ‖OpMatrix.ofMatrix (𝕜 := 𝕜) _‖ ≤ _; rw [OpMatrix.norm_ofMatrix]
      let e : (Σ i : Fin m, Σ j : Fin m,
          { q : Fin (t + 1) → Fin m // q 0 = i ∧ q (Fin.last t) = j }) ≃ (Fin (t + 1) → Fin m) :=
        ⟨fun s ↦ s.2.2.val, fun q ↦ ⟨q 0, q (Fin.last t), ⟨q, rfl, rfl⟩⟩,
         fun ⟨_, _, ⟨_, hi, hj⟩⟩ ↦ by subst hi; subst hj; rfl, fun _ ↦ rfl⟩
      refine (OperatorSpace.matrixNorm_le_sum_norm _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
            (T.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦
                OperatorSpace.norm_entry_le_matrixNorm (𝕜 := 𝕜) (X r).toMatrix _ _)
              (norm_nonneg T)).trans_eq ?_
      simp_rw [← Fintype.sum_sigma', ← OpMatrix.norm_def]
      rw [Fintype.sum_equiv e _ (fun _ ↦ ‖T‖ * ∏ r, ‖X r‖) fun _ ↦ rfl]
      simp [Finset.sum_const, mul_assoc]

/-- Definitional unfolding of `T.opMatrixAmplify m X`. -/
lemma opMatrixAmplify_def (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ)
    (X : ∀ r, OpMatrix 𝕜 m m (E r)) :
    T.opMatrixAmplify m X = OpMatrix.ofMatrix (Matrix.of fun i j ↦
      ∑ p : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j },
        T (fun r ↦ (X r).toMatrix (p.val r.castSucc) (p.val r.succ))) := rfl

/-- Entrywise evaluation of `T.opMatrixAmplify m X` at `(i, j)`. -/
@[simp, grind =] lemma opMatrixAmplify_apply (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ)
    (X : ∀ r, OpMatrix 𝕜 m m (E r)) (i j : Fin m) :
    (T.opMatrixAmplify m X).toMatrix i j =
      ∑ p : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j },
        T (fun r ↦ (X r).toMatrix (p.val r.castSucc) (p.val r.succ)) := rfl

/-- Explicit Christensen–Sinclair matrix-product formula for `t = 2` on `BilinDom E₀ E₁`:
`(T.opMatrixAmplify m (BilinDom.pairOpMatrix 𝕜 m A B)).toMatrix i j` equals
`∑ l, T (BilinDom.pair (A.toMatrix i l) (B.toMatrix l j))`. -/
lemma opMatrixAmplify_two_apply {E₀ E₁ : Type u}
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [OperatorSpace 𝕜 E₀]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [OperatorSpace 𝕜 E₁]
    (T : ContinuousMultilinearMap 𝕜 (BilinDom E₀ E₁) F) (m : ℕ)
    (A : OpMatrix 𝕜 m m E₀) (B : OpMatrix 𝕜 m m E₁) (i j : Fin m) :
    (T.opMatrixAmplify m (BilinDom.pairOpMatrix 𝕜 m A B)).toMatrix i j =
      ∑ l : Fin m, T (BilinDom.pair (A.toMatrix i l) (B.toMatrix l j)) := by
  rw [opMatrixAmplify_apply]
  let e : Fin m ≃ { p : Fin 3 → Fin m // p 0 = i ∧ p (Fin.last 2) = j } :=
    ⟨fun l ↦ ⟨![i, l, j], rfl, rfl⟩, fun p ↦ p.val 1, fun _ ↦ rfl, fun p ↦ Subtype.ext <|
      funext fun s ↦ by fin_cases s; exacts [p.property.1.symm, rfl, p.property.2.symm]⟩
  refine (Fintype.sum_equiv e (fun l ↦ T (BilinDom.pair (A.toMatrix i l) (B.toMatrix l j)))
    (fun p ↦ T (fun r ↦
      (BilinDom.pairOpMatrix 𝕜 m A B r).toMatrix (p.val r.castSucc) (p.val r.succ)))
    fun l ↦ ?_).symm
  congr 1; ext r; fin_cases r <;> rfl

/-- Explicit Christensen–Sinclair matrix-product formula for scalar bilinear forms on
`BilinDom E₀ E₁`. -/
lemma matrixAmplify_two_apply {E₀ E₁ : Type u}
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [OperatorSpace 𝕜 E₀]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [OperatorSpace 𝕜 E₁]
    (T : ContinuousMultilinearMap 𝕜 (BilinDom E₀ E₁) 𝕜) (m : ℕ)
    (A : OpMatrix 𝕜 m m E₀) (B : OpMatrix 𝕜 m m E₁) (i j : Fin m) :
    (T.matrixAmplify m (BilinDom.pairOpMatrix 𝕜 m A B)).toMatrix i j =
      ∑ l : Fin m, T (BilinDom.pair (A.toMatrix i l) (B.toMatrix l j)) := by
  rw [matrixAmplify_apply]
  let e : Fin m ≃ { p : Fin 3 → Fin m // p 0 = i ∧ p (Fin.last 2) = j } :=
    ⟨fun l ↦ ⟨![i, l, j], rfl, rfl⟩, fun p ↦ p.val 1, fun _ ↦ rfl, fun p ↦ Subtype.ext <|
      funext fun s ↦ by fin_cases s; exacts [p.property.1.symm, rfl, p.property.2.symm]⟩
  refine (Fintype.sum_equiv e (fun l ↦ T (BilinDom.pair (A.toMatrix i l) (B.toMatrix l j)))
    (fun p ↦ T (fun r ↦
      (BilinDom.pairOpMatrix 𝕜 m A B r).toMatrix (p.val r.castSucc) (p.val r.succ)))
    fun l ↦ ?_).symm
  congr 1; ext r; fin_cases r <;> rfl

/-- The `m`-th operator-valued matrix amplification of the zero multilinear map is zero. -/
@[simp] lemma opMatrixAmplify_zero (m : ℕ) :
    (0 : ContinuousMultilinearMap 𝕜 E F).opMatrixAmplify m = 0 := by ext X i j; simp

/-- Operator-valued matrix amplification is additive. -/
lemma opMatrixAmplify_add (T S : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    (T + S).opMatrixAmplify m = T.opMatrixAmplify m + S.opMatrixAmplify m := by
  ext X i j; simp [Finset.sum_add_distrib]

/-- Operator-valued matrix amplification is `𝕜`-homogeneous. -/
lemma opMatrixAmplify_smul (c : 𝕜) (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    (c • T).opMatrixAmplify m = c • T.opMatrixAmplify m := by
  ext X i j; simp [Finset.smul_sum]

/-- Operator-valued matrix amplification commutes with negation. -/
@[simp] lemma opMatrixAmplify_neg (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    (-T).opMatrixAmplify m = -(T.opMatrixAmplify m) := by ext X i j; simp

/-- Operator-valued matrix amplification respects subtraction. -/
lemma opMatrixAmplify_sub (T S : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    (T - S).opMatrixAmplify m = T.opMatrixAmplify m - S.opMatrixAmplify m := by
  rw [sub_eq_add_neg, opMatrixAmplify_add, opMatrixAmplify_neg, sub_eq_add_neg]

/-- Crude power bound `‖T.opMatrixAmplify m‖ ≤ m ^ (t + 1) * ‖T‖`. -/
lemma norm_opMatrixAmplify_le_pow (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    ‖T.opMatrixAmplify m‖ ≤ (m : ℝ) ^ (t + 1) * ‖T‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

/-- At level `m = 0`, `T.opMatrixAmplify 0` has operator norm `0`. -/
@[simp] lemma norm_opMatrixAmplify_zero (T : ContinuousMultilinearMap 𝕜 E F) :
    ‖T.opMatrixAmplify 0‖ = 0 :=
  le_antisymm (by simpa using norm_opMatrixAmplify_le_pow T 0) (norm_nonneg _)

private noncomputable def opMatrixOneEquiv' (H : Type*) [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [OperatorSpace 𝕜 H] : H ≃ₗᵢ[𝕜] OpMatrix 𝕜 1 1 H :=
  ⟨⟨⟨⟨fun v ↦ OpMatrix.ofMatrix (Matrix.of fun _ _ ↦ v), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun y ↦ y.toMatrix 0 0, fun _ ↦ rfl, fun y ↦ OpMatrix.ext <| Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl⟩, OperatorSpace.matrixNorm_one_one⟩

/-- Level-1 isometry: `‖T.opMatrixAmplify 1‖ = ‖T‖` for every continuous multilinear map into an
operator space `F`. -/
@[simp] theorem norm_opMatrixAmplify_one (T : ContinuousMultilinearMap 𝕜 E F) :
    ‖T.opMatrixAmplify 1‖ = ‖T‖ := by
  let eOut := (opMatrixOneEquiv' (𝕜 := 𝕜) F).toLinearIsometry.toContinuousLinearMap
  have hcomp : eOut.compContinuousMultilinearMap T = (T.opMatrixAmplify 1).compContinuousLinearMap
      (fun r ↦ (opMatrixOneEquiv' (𝕜 := 𝕜) (E r) : E r →L[𝕜] OpMatrix 𝕜 1 1 (E r))) := by
    ext x i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [compContinuousLinearMap_apply, opMatrixAmplify_apply]
    rw [Finset.sum_eq_single ⟨fun _ ↦ 0, rfl, rfl⟩]
    · rfl
    · exact fun p _ hp ↦ absurd (Subtype.ext <| funext fun k ↦ Subsingleton.elim (p.val k) 0) hp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [← LinearIsometry.norm_compContinuousMultilinearMap
      (opMatrixOneEquiv' (𝕜 := 𝕜) F).toLinearIsometry T,
    show _ = eOut.compContinuousMultilinearMap T from rfl, hcomp,
    norm_compContinuous_linearIsometryEquiv]

/-- Dimensional monotonicity: `m ≤ m' → ‖T.opMatrixAmplify m‖ ≤ ‖T.opMatrixAmplify m'‖`. -/
theorem norm_opMatrixAmplify_mono (T : ContinuousMultilinearMap 𝕜 E F) {m m' : ℕ} (hm : m ≤ m') :
    ‖T.opMatrixAmplify m‖ ≤ ‖T.opMatrixAmplify m'‖ := by
  refine opNorm_le_bound (norm_nonneg _) fun X ↦ ?_
  let X' : ∀ r, OpMatrix 𝕜 m' m' (E r) :=
    fun r ↦ OpMatrix.ofMatrix (OperatorSpace.padMatrix hm hm (X r).toMatrix)
  have hsub : (T.opMatrixAmplify m X).toMatrix =
      ((T.opMatrixAmplify m' X').toMatrix).submatrix (Fin.castLEEmb hm) (Fin.castLEEmb hm) := by
    ext i j; simp only [opMatrixAmplify_apply, Matrix.submatrix_apply, Fin.castLEEmb_apply]
    let ι : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j } ↪
        { q : Fin (t + 1) → Fin m' // q 0 = Fin.castLE hm i ∧ q (Fin.last t) = Fin.castLE hm j } :=
      ⟨fun p ↦
        ⟨fun k ↦ Fin.castLE hm (p.val k), congrArg _ p.property.1, congrArg _ p.property.2⟩,
       fun _ _ h ↦ Subtype.ext <| funext fun k ↦
         Fin.castLE_injective hm (congrFun (congrArg Subtype.val h) k)⟩
    symm
    rw [(Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))
      (f := fun q ↦ T (fun r ↦ (X' r).toMatrix (q.val r.castSucc) (q.val r.succ)))
      fun q _ hq ↦ by
      obtain ⟨k, hk⟩ : ∃ k : Fin (t + 1), ¬ (q.val k).val < m := by
        by_contra hall; push Not at hall; exact hq <| Finset.mem_map.mpr
          ⟨⟨fun k ↦ ⟨(q.val k).val, hall k⟩,
            Fin.ext (by simpa using congrArg Fin.val q.property.1),
            Fin.ext (by simpa using congrArg Fin.val q.property.2)⟩, Finset.mem_univ _, rfl⟩
      have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦
        hk (by rw [show k = 0 from Fin.ext h0, q.property.1]; exact i.isLt)
      let r : Fin t := ⟨k.val - 1, by omega⟩
      refine T.map_coord_zero r ?_
      rw [show r.succ = k from Fin.ext (by dsimp [r]; omega)]
      simp only [X', OpMatrix.toMatrix_ofMatrix, OperatorSpace.padMatrix_apply]
      by_cases h1 : (q.val r.castSucc).val < m <;> simp [h1, hk]).symm, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ ↦ congrArg T <| funext fun r ↦
      OperatorSpace.padMatrix_castLE_castLE hm hm (X r).toMatrix
        (p.val r.castSucc) (p.val r.succ)
  refine (show ‖T.opMatrixAmplify m X‖ ≤ ‖T.opMatrixAmplify m' X'‖ by
    rw [OpMatrix.norm_def, hsub]
    exact OperatorSpace.matrixNorm_submatrix_embedding_le (Fin.castLEEmb hm) (Fin.castLEEmb hm) _)
    |>.trans <| ((T.opMatrixAmplify m').le_opNorm X').trans_eq (by simp [X', OpMatrix.norm_def])

/-- Post-composing `T` with `u : F →L[𝕜] G` intertwines `opMatrixAmplify` with `u.opAmplify`. -/
lemma opMatrixAmplify_compContinuousLinearMap (u : F →L[𝕜] G)
    (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) (X : ∀ r, OpMatrix 𝕜 m m (E r)) :
    (u.compContinuousMultilinearMap T).opMatrixAmplify m X =
      u.opAmplify m m (T.opMatrixAmplify m X) := by
  apply OpMatrix.ext; ext i j
  simp [opMatrixAmplify_apply]

/-- Norm bound for `opMatrixAmplify` under post-composition with `u : F →L[𝕜] G`. -/
theorem norm_opMatrixAmplify_comp_le (u : F →L[𝕜] G) (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    ‖(u.compContinuousMultilinearMap T).opMatrixAmplify m‖ ≤
      ‖u.opAmplify m m‖ * ‖T.opMatrixAmplify m‖ := by
  refine opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun X ↦ ?_
  rw [opMatrixAmplify_compContinuousLinearMap]
  exact ((u.opAmplify m m).le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_left ((T.opMatrixAmplify m).le_opNorm X) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm

/-- Extended `[0, ∞]`-valued completely bounded norm of `T : ContinuousMultilinearMap 𝕜 E F`. -/
noncomputable def opEcbNorm (T : ContinuousMultilinearMap 𝕜 E F) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal ‖T.opMatrixAmplify m‖

/-- Definitional unfolding of `T.opEcbNorm`. -/
lemma opEcbNorm_def (T : ContinuousMultilinearMap 𝕜 E F) :
    T.opEcbNorm = ⨆ m : ℕ, ENNReal.ofReal ‖T.opMatrixAmplify m‖ := rfl

/-- A continuous multilinear operator-valued map `T` is completely bounded if `T.opEcbNorm ≠ ⊤`. -/
def IsOpCompletelyBounded (T : ContinuousMultilinearMap 𝕜 E F) : Prop := T.opEcbNorm ≠ ⊤

/-- Definitional unfolding of `T.IsOpCompletelyBounded`. -/
lemma isOpCompletelyBounded_def (T : ContinuousMultilinearMap 𝕜 E F) :
    T.IsOpCompletelyBounded ↔ T.opEcbNorm ≠ ⊤ := Iff.rfl

/-- Characterization of `T.IsOpCompletelyBounded` as `T.opEcbNorm ≠ ⊤`. -/
@[simp, grind =] lemma isOpCompletelyBounded_iff_opEcbNorm_ne_top
    (T : ContinuousMultilinearMap 𝕜 E F) :
    T.IsOpCompletelyBounded ↔ T.opEcbNorm ≠ ⊤ := Iff.rfl

/-- Real-valued completely bounded norm `T.opCbNorm := T.opEcbNorm.toReal`. -/
noncomputable def opCbNorm (T : ContinuousMultilinearMap 𝕜 E F) : ℝ := T.opEcbNorm.toReal

/-- Definitional unfolding of `T.opCbNorm`. -/
lemma opCbNorm_def (T : ContinuousMultilinearMap 𝕜 E F) : T.opCbNorm = T.opEcbNorm.toReal := rfl

/-- Each amplification norm is bounded above by `T.opEcbNorm`. -/
lemma le_opEcbNorm_opMatrixAmplify (T : ContinuousMultilinearMap 𝕜 E F) (m : ℕ) :
    ENNReal.ofReal ‖T.opMatrixAmplify m‖ ≤ T.opEcbNorm :=
  le_iSup (fun n : ℕ ↦ ENNReal.ofReal ‖T.opMatrixAmplify n‖) m

/-- Complete boundedness is equivalent to boundedness above of amplification norms in `ℝ`. -/
theorem isOpCompletelyBounded_iff_bddAbove (T : ContinuousMultilinearMap 𝕜 E F) :
    T.IsOpCompletelyBounded ↔ BddAbove (Set.range fun m : ℕ ↦ ‖T.opMatrixAmplify m‖) :=
  ⟨fun h ↦ ⟨T.opEcbNorm.toReal, fun _ ⟨m, hm⟩ ↦ hm ▸
      (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le
        (ENNReal.toReal_mono h (le_opEcbNorm_opMatrixAmplify T m))⟩,
   fun ⟨_, hC⟩ ↦ ne_of_lt
     ((iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hC ⟨m, rfl⟩)).trans_lt ENNReal.ofReal_lt_top)⟩

/-- `T.IsOpCompletelyBounded` holds iff there exists `C ≥ 0` bounding `‖T.opMatrixAmplify m‖`
uniformly in `m`. -/
lemma isOpCompletelyBounded_iff_exists_bound (T : ContinuousMultilinearMap 𝕜 E F) :
    T.IsOpCompletelyBounded ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖T.opMatrixAmplify m‖ ≤ C := by
  rw [isOpCompletelyBounded_iff_bddAbove]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right _ _, fun m ↦ (hC ⟨m, rfl⟩).trans (le_max_left _ _)⟩,
    fun ⟨C, _, hC⟩ ↦ ⟨C, by rintro _ ⟨m, rfl⟩; exact hC m⟩⟩

/-- `T.opCbNorm` is always nonnegative. -/
@[simp] lemma opCbNorm_nonneg (T : ContinuousMultilinearMap 𝕜 E F) : 0 ≤ T.opCbNorm :=
  ENNReal.toReal_nonneg

/-- The completely bounded norm of the zero multilinear map is `0`. -/
@[simp] lemma opCbNorm_zero : (0 : ContinuousMultilinearMap 𝕜 E F).opCbNorm = 0 := by
  simp [opCbNorm_def, opEcbNorm_def]

/-- Negation preserves `opCbNorm`. -/
@[simp] lemma opCbNorm_neg (T : ContinuousMultilinearMap 𝕜 E F) : (-T).opCbNorm = T.opCbNorm := by
  simp [opCbNorm_def, opEcbNorm_def]

/-- Scalar homogeneity of `opCbNorm`. -/
@[simp] lemma opCbNorm_smul (c : 𝕜) (T : ContinuousMultilinearMap 𝕜 E F) :
    (c • T).opCbNorm = ‖c‖ * T.opCbNorm := by
  have he : (c • T).opEcbNorm = ENNReal.ofReal ‖c‖ * T.opEcbNorm := by
    simp only [opEcbNorm_def, opMatrixAmplify_smul, norm_smul, ENNReal.ofReal_mul (norm_nonneg c),
      ENNReal.mul_iSup]
  rw [opCbNorm_def, opCbNorm_def, he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]

/-- Subadditivity of `opEcbNorm`. -/
lemma opEcbNorm_add_le (T S : ContinuousMultilinearMap 𝕜 E F) :
    (T + S).opEcbNorm ≤ T.opEcbNorm + S.opEcbNorm :=
  iSup_le fun m ↦ by
    rw [opMatrixAmplify_add]
    exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans <|
      (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).trans_le <|
        add_le_add (le_opEcbNorm_opMatrixAmplify T m) (le_opEcbNorm_opMatrixAmplify S m)

/-- Subadditivity of `opCbNorm` for completely bounded multilinear maps. -/
lemma opCbNorm_add_le {T S : ContinuousMultilinearMap 𝕜 E F}
    (hT : T.IsOpCompletelyBounded) (hS : S.IsOpCompletelyBounded) :
    (T + S).opCbNorm ≤ T.opCbNorm + S.opCbNorm := by
  rw [opCbNorm_def, opCbNorm_def, opCbNorm_def, ← ENNReal.toReal_add hT hS]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hT, hS⟩) (opEcbNorm_add_le T S)

/-- Every `m`-th matrix amplification norm is bounded above by `T.opCbNorm`. -/
lemma norm_opMatrixAmplify_le_opCbNorm {T : ContinuousMultilinearMap 𝕜 E F}
    (hT : T.IsOpCompletelyBounded) (m : ℕ) : ‖T.opMatrixAmplify m‖ ≤ T.opCbNorm :=
  (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le
    (ENNReal.toReal_mono hT (le_opEcbNorm_opMatrixAmplify T m))

/-- Upper-bound characterization of `T.opCbNorm`. -/
theorem opCbNorm_le_iff {T : ContinuousMultilinearMap 𝕜 E F}
    (hT : T.IsOpCompletelyBounded) {c : ℝ} (hc : 0 ≤ c) :
    T.opCbNorm ≤ c ↔ ∀ m : ℕ, ‖T.opMatrixAmplify m‖ ≤ c :=
  ⟨fun h m ↦ (norm_opMatrixAmplify_le_opCbNorm hT m).trans h,
   fun h ↦ ENNReal.toReal_le_of_le_ofReal hc (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (h m))⟩

/-- `T.opCbNorm` equals the supremum of amplification norms. -/
theorem opCbNorm_eq_sSup {T : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsOpCompletelyBounded) :
    T.opCbNorm = sSup (Set.range fun m : ℕ ↦ ‖T.opMatrixAmplify m‖) :=
  let hbdd := (isOpCompletelyBounded_iff_bddAbove T).mp hT
  le_antisymm
    ((opCbNorm_le_iff hT ((norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩))).mpr
      fun m ↦ le_csSup hbdd ⟨m, rfl⟩)
    (csSup_le (Set.range_nonempty _) fun _ ⟨m, hm⟩ ↦ hm ▸ norm_opMatrixAmplify_le_opCbNorm hT m)

/-- The multilinear operator norm `‖T‖` is bounded above by `T.opCbNorm`. -/
theorem norm_le_opCbNorm {T : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsOpCompletelyBounded) :
    ‖T‖ ≤ T.opCbNorm := by
  rw [← norm_opMatrixAmplify_one T]; exact norm_opMatrixAmplify_le_opCbNorm hT 1

/-- Post-composition by a completely bounded linear map preserves complete boundedness and obeys
`(u.compContinuousMultilinearMap T).opCbNorm ≤ u.cbNorm * T.opCbNorm`. -/
theorem isOpCompletelyBounded_comp {u : F →L[𝕜] G} (hu : u.IsCompletelyBounded 𝕜)
    {T : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsOpCompletelyBounded) :
    (u.compContinuousMultilinearMap T).IsOpCompletelyBounded :=
  (isOpCompletelyBounded_iff_exists_bound _).mpr
    ⟨u.cbNorm * T.opCbNorm, mul_nonneg u.cbNorm_nonneg T.opCbNorm_nonneg, fun m ↦
      (norm_opMatrixAmplify_comp_le u T m).trans
        (mul_le_mul (u.norm_opAmplify_le_cbNorm hu m m) (norm_opMatrixAmplify_le_opCbNorm hT m)
          (norm_nonneg _) u.cbNorm_nonneg)⟩

/-- Post-composition bound for `opCbNorm`. -/
theorem opCbNorm_comp_le {u : F →L[𝕜] G} (hu : u.IsCompletelyBounded 𝕜)
    {T : ContinuousMultilinearMap 𝕜 E F} (hT : T.IsOpCompletelyBounded) :
    (u.compContinuousMultilinearMap T).opCbNorm ≤ u.cbNorm * T.opCbNorm :=
  (opCbNorm_le_iff (isOpCompletelyBounded_comp hu hT)
    (mul_nonneg u.cbNorm_nonneg T.opCbNorm_nonneg)).mpr fun m ↦
    (norm_opMatrixAmplify_comp_le u T m).trans
      (mul_le_mul (u.norm_opAmplify_le_cbNorm hu m m) (norm_opMatrixAmplify_le_opCbNorm hT m)
        (norm_nonneg _) u.cbNorm_nonneg)

/-- For scalar-valued multilinear maps `T : ContinuousMultilinearMap 𝕜 E 𝕜`, `T.opMatrixAmplify`
coincides identically with `T.matrixAmplify`. -/
lemma opMatrixAmplify_self_eq (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    T.opMatrixAmplify m = T.matrixAmplify m := rfl

/-- For scalar-valued multilinear maps, `T.opEcbNorm = T.ecbNorm`. -/
@[simp] lemma opEcbNorm_self_eq (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.opEcbNorm = T.ecbNorm := rfl

/-- For scalar-valued multilinear maps, `T.IsOpCompletelyBounded ↔ T.IsCompletelyBounded`. -/
lemma isOpCompletelyBounded_self_iff (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.IsOpCompletelyBounded ↔ T.IsCompletelyBounded := Iff.rfl

/-- For scalar-valued multilinear maps, `T.opCbNorm = T.cbNorm`. -/
@[simp] lemma opCbNorm_self_eq (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.opCbNorm = T.cbNorm := rfl

end OpValuedAmplify

end ContinuousMultilinearMap

end BilinDomSec

/-! ### Concrete Witnesses -/

namespace ContinuousLinearMap

/-- Concrete Smith-attainment and separation witness on $M_2(\mathbb{C})$:
`CStarMatrix.transposeCLM (Fin 2)` satisfies `‖τ₂‖ = 1 < ‖τ₂‖_{cb} = ‖τ₂^{(2)}‖ = 2`. -/
theorem exists_fin_two_smith_attainment :
    ∃ u : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 ∧ u.IsCompletelyBounded ℂ ∧ u.cbNorm = 2 ∧
        u.cbNorm = ‖u.opAmplify 2 2‖ ∧ ‖u‖ < u.cbNorm := by
  let f := (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 2) (A := ℂ)).symm.trans
    Matrix.toEuclideanCLM
  let e : CStarMatrix (Fin 2) (Fin 2) ℂ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := f
      invFun := f.symm
      left_inv := f.left_inv
      right_inv := f.right_inv
      map_add' := map_add f
      map_smul' := map_smul f
      norm_map' := fun M ↦ StarAlgEquiv.norm_map f M }
  let eCLM : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    e.toContinuousLinearEquiv.toContinuousLinearMap
  let eSymmCLM : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
      CStarMatrix (Fin 2) (Fin 2) ℂ :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let u := eCLM.comp (CStarMatrix.transposeCLM (Fin 2))
  have he_cb (m n : ℕ) : ‖eCLM.opAmplify m n‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_opAmplify_le_iff _ zero_le_one]
    intro x
    rw [one_mul]
    have he_iso : OperatorSpace.matrixNorm ℂ m n (x.map eCLM) =
        OperatorSpace.matrixNorm ℂ m n x := by
      have hmap : x.map eCLM = x.map f := rfl
      rw [hmap]
      simpa using CStarAlgebra.matrixNorm_map_representation f f.injective m n x
    exact he_iso.le
  have he_symm_cb (m n : ℕ) : ‖eSymmCLM.opAmplify m n‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_opAmplify_le_iff _ zero_le_one]
    intro x
    rw [one_mul]
    have hmap : x = (x.map eSymmCLM).map eCLM :=
      Matrix.ext fun i j ↦ (f.apply_symm_apply (x i j)).symm
    have hback : OperatorSpace.matrixNorm ℂ m n ((x.map eSymmCLM).map eCLM) =
        OperatorSpace.matrixNorm ℂ m n (x.map eSymmCLM) := by
      have h1 : (x.map eSymmCLM).map eCLM = (x.map eSymmCLM).map f := rfl
      rw [h1]
      simpa using CStarAlgebra.matrixNorm_map_representation f f.injective m n (x.map eSymmCLM)
    rw [← hback, ← hmap]
  have hu_amp (m n : ℕ) : ‖u.opAmplify m n‖ =
      ‖(CStarMatrix.transposeCLM (Fin 2)).opAmplify m n‖ := by
    refine le_antisymm ?_ ?_
    · have hc : u.opAmplify m n =
          (eCLM.opAmplify m n).comp ((CStarMatrix.transposeCLM (Fin 2)).opAmplify m n) :=
        (opAmplify_comp m n eCLM (CStarMatrix.transposeCLM (Fin 2))).symm
      rw [hc]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (he_cb m n))
    · have htr : (CStarMatrix.transposeCLM (Fin 2)).opAmplify m n =
          (eSymmCLM.opAmplify m n).comp (u.opAmplify m n) := by
        rw [← opAmplify_comp]; congr 1
        exact ContinuousLinearMap.ext fun M ↦
          (f.symm_apply_apply (CStarMatrix.transposeCLM (Fin 2) M)).symm
      rw [htr]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (he_symm_cb m n))
  have hu_norm : ‖u‖ = 1 := by
    rw [← u.norm_opAmplify_one_one, hu_amp,
      (CStarMatrix.transposeCLM (Fin 2)).norm_opAmplify_one_one,
      CStarMatrix.norm_transposeCLM]
  have hu_cb : u.IsCompletelyBounded ℂ := isCompletelyBounded_of_finiteDimensional_target u
  have hu_smith : u.cbNorm = ‖u.opAmplify 2 2‖ := by
    have h := cbNorm_eq_norm_opAmplify_of_finiteDimensional_target u
    rw [finrank_euclideanSpace_fin, max_self] at h
    exact h
  have hu_two : u.cbNorm = 2 := by
    rw [hu_smith, hu_amp, CStarMatrix.norm_opAmplify_transposeCLM_fin]
    norm_num
  exact ⟨u, hu_norm, hu_cb, hu_two, hu_smith, by linarith⟩

end ContinuousLinearMap

namespace ContinuousMultilinearMap

/-- Concrete $t = 2$ operator-valued witness on $M_2(\mathbb{C})$: lifting the bilinear pairing
`B(A, C) = A 0 0 * C 0 0 + A 1 0 * C 0 1` to `1`-operator codomain `ℂ →L[ℂ] ℂ` satisfies
`T.IsOpCompletelyBounded`, `‖T‖ = 1`, and `T.opCbNorm = 2`. -/
theorem exists_cstarMatrix_opValued_norm_lt_opCbNorm :
    ∃ T : ContinuousMultilinearMap ℂ
        (fun _ : Fin 2 ↦ CStarMatrix (Fin 2) (Fin 2) ℂ) (ℂ →L[ℂ] ℂ),
      T.IsOpCompletelyBounded ∧ ‖T‖ = 1 ∧ T.opCbNorm = 2 ∧ ‖T‖ < T.opCbNorm := by
  obtain ⟨B, hB_cb, hB_norm, hB_cbNorm⟩ := exists_cstarMatrix_bilinear_norm_lt_cbNorm
  let ι : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ) :=
    ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ ℂ (ContinuousLinearMap.id ℂ ℂ)
  let π : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  have hι_cb : ∀ m n : ℕ, ‖ι.opAmplify m n‖ ≤ 1 := by
    intro m n
    rw [ContinuousLinearMap.norm_opAmplify_le_iff _ zero_le_one]
    intro x
    rw [one_mul, ContinuousLinearMap.matrixNorm_apply, OperatorSpace.matrixNorm_self,
      Matrix.l2OpNorm_def]
    refine le_of_eq <| congrArg norm ?_
    ext ξ i
    simp only [ContinuousLinearMap.blockCLM_apply, Matrix.map_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hι_norm : ‖ι‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul]; simp [ι, ContinuousLinearMap.norm_id]) ?_
    have h := ι.le_opNorm (1 : ℂ)
    simp [ι] at h ⊢
  let T := ι.compContinuousMultilinearMap B
  have hT_norm : ‖T‖ = 1 := by
    have h1 : ‖T‖ ≤ ‖ι‖ * ‖B‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le ι B
    have hle : ‖T‖ ≤ 1 := by rw [hι_norm, hB_norm, mul_one] at h1; exact h1
    have hge : 1 ≤ ‖T‖ := by
      have hπT : π.compContinuousMultilinearMap T = B := by
        ext X; simp [T, π, ι]
      have hle2 : ‖B‖ ≤ ‖π‖ * ‖T‖ := by
        rw [← hπT]
        exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le π T
      have hπ_norm : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
        simpa [π] using f.le_opNorm (1 : ℂ)
      rw [hB_norm] at hle2
      nlinarith [norm_nonneg T]
    exact le_antisymm hle hge
  have hι_isCB : ι.IsCompletelyBounded ℂ :=
    (ContinuousLinearMap.isCompletelyBounded_iff_bddAbove ι).mpr
      ⟨1, Set.forall_mem_range.mpr fun n ↦ hι_cb n n⟩
  have hι_cbNorm : ι.cbNorm ≤ 1 :=
    (ContinuousLinearMap.cbNorm_le_iff hι_isCB zero_le_one).mpr fun n ↦ hι_cb n n
  have hT_cb : T.IsOpCompletelyBounded := isOpCompletelyBounded_comp hι_isCB hB_cb
  have hT_le : T.opCbNorm ≤ 2 := by
    have h := opCbNorm_comp_le hι_isCB hB_cb
    change T.opCbNorm ≤ ι.cbNorm * B.opCbNorm at h
    rw [opCbNorm_self_eq, hB_cbNorm] at h
    nlinarith
  have hT_ge : 2 ≤ T.opCbNorm := by
    have hπT : π.compContinuousMultilinearMap T = B := by
      ext X; simp [T, π, ι]
    have h := opCbNorm_comp_le (ContinuousLinearMap.isCompletelyBounded_to_self π) hT_cb
    rw [hπT, opCbNorm_self_eq, hB_cbNorm] at h
    have hπ_cb : π.cbNorm ≤ 1 := by
      rw [ContinuousLinearMap.cbNorm_to_self]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
        simpa [π] using f.le_opNorm (1 : ℂ)
    nlinarith [opCbNorm_nonneg T]
  have hT_cbNorm : T.opCbNorm = 2 := le_antisymm hT_le hT_ge
  exact ⟨T, hT_cb, hT_norm, hT_cbNorm, by linarith⟩

end ContinuousMultilinearMap
