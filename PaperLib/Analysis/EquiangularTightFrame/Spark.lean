module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.LinearAlgebra.Matrix.Spark

/-!
# Spark, Full Spark, and Welch–Spark Bound

Matroid-theoretic linear dependence of finite column subfamilies
(`Matrix.IsLinearlyDependentSubfamily`), the natural-number spark (girth) of a matrix
(`Matrix.sparkNat`, bridged to the canonical `ℕ∞`-valued `Matrix.spark` from
`PaperLib.LinearAlgebra.Matrix.Spark` via `Matrix.sparkNat_eq_toNat_spark` and
`Matrix.natCast_sparkNat_eq_spark`), full-spark matrices (`Matrix.IsFullSpark`) and their
determinant characterization, concrete rank-`d` spark witnesses, and the Welch–spark lower bound
(`Matrix.IsEquiangular.one_add_div_le_sparkNat`, `Matrix.IsETF.one_add_sqrt_le_sparkNat`), together
with `[Nontrivial]` positive and negative full-spark witnesses.

## Main declarations

- Dependent subfamilies (`Matrix`): `Matrix.IsLinearlyDependentSubfamily`,
  `Matrix.isLinearlyDependentSubfamily_def`, `Matrix.isLinearlyDependentSubfamily_iff`,
  `Matrix.isLinearlyDependentSubfamily_iff_exists_sum_eq_zero`,
  `Matrix.IsLinearlyDependentSubfamily.mono`, `Matrix.not_isLinearlyDependentSubfamily_empty`,
  `Matrix.IsLinearlyDependentSubfamily.nonempty`, `Matrix.IsLinearlyDependentSubfamily.card_pos`,
  `Matrix.isLinearlyDependentSubfamily_singleton`, `Matrix.isLinearlyDependentSubfamily_of_card_lt`,
  `Matrix.exists_isLinearlyDependentSubfamily_of_card_lt`,
  `Matrix.isLinearlyDependentSubfamily_unitary_mul_diagonal_iff`,
  `Matrix.isLinearlyDependentSubfamily_submatrix_equiv_iff`,
  `Matrix.isLinearlyDependentSubfamily_submatrix_equiv_image_iff`.
- Natural-number spark and bridge to `Matrix.spark` (`Matrix`): `Matrix.sparkNat`,
  `Matrix.sparkNat_def`, `Matrix.sparkNat_eq_toNat_spark`, `Matrix.natCast_sparkNat_eq_spark`,
  `Matrix.sparkNat_le_card`,
  `Matrix.exists_isLinearlyDependentSubfamily_card_eq_sparkNat_of_exists`,
  `Matrix.exists_isLinearlyDependentSubfamily_card_eq_sparkNat`,
  `Matrix.linearIndependent_of_card_lt_sparkNat`, `Matrix.sparkNat_le_card_add_one`,
  `Matrix.one_le_sparkNat_of_card_lt`, `Matrix.IsEquiangular.two_le_sparkNat_of_card_lt`,
  `Matrix.IsEquiangular.coherence_pos_of_card_lt`,
  `Matrix.sparkNat_eq_one_of_frameCol_eq_zero`, `Matrix.sparkNat_eq_two_of_frameCol_eq`,
  `Matrix.sparkNat_unitary_mul_diagonal`, `Matrix.sparkNat_submatrix_equiv`.
- Full spark (`Matrix`): `Matrix.IsFullSpark`, `Matrix.isFullSpark_def`, `Matrix.isFullSpark_iff`,
  `Matrix.isFullSpark_iff_inGeneralLinearPosition`, `Matrix.isFullSpark_iff_forall_card_le`,
  `Matrix.isFullSpark_of_forall_det_submatrix_ne_zero`,
  `Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero`,
  `Matrix.isFullSpark_unitary_mul_diagonal_iff`, `Matrix.isFullSpark_submatrix_equiv_iff`.
- Rank-`d` spark witnesses (`Matrix`): `Matrix.stdBasisAllOnesMatrix`,
  `Matrix.sparkNat_stdBasisAllOnesMatrix`, `Matrix.isFullSpark_stdBasisAllOnesMatrix`,
  `Matrix.finrank_span_range_stdBasisAllOnesMatrix`, `Matrix.stdBasisDupMatrix`,
  `Matrix.sparkNat_stdBasisDupMatrix`, `Matrix.not_isFullSpark_stdBasisDupMatrix`,
  `Matrix.finrank_span_range_stdBasisDupMatrix`, `Matrix.stdBasisZeroColMatrix`,
  `Matrix.sparkNat_stdBasisZeroColMatrix`, `Matrix.not_isFullSpark_stdBasisZeroColMatrix`,
  `Matrix.finrank_span_range_stdBasisZeroColMatrix`, `Matrix.exists_nontrivial_isFullSpark`,
  `Matrix.exists_nontrivial_not_isFullSpark`.
- Welch–spark bound (`Matrix`): `Matrix.IsEquiangular.one_add_div_le_card_of_dependent`,
  `Matrix.IsEquiangular.one_add_div_le_sparkNat`, `Matrix.IsETF.div_coherence_eq_sqrt`,
  `Matrix.IsETF.one_add_sqrt_le_sparkNat`.

## References

* Emily J. King, *$k$-Homogeneous Equiangular Tight Frames*, arXiv:2505.00160 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Matrix

/-! ### Linearly dependent subfamilies -/

section DependentSubfamily

variable {𝕜 I J : Type*}

/-- A finite subset `S : Finset J` of column indices of `Φ : Matrix I J 𝕜` is *linearly
dependent* if the indexed subfamily `(frameCol Φ j)_{j ∈ S}` is not `𝕜`-linearly independent. -/
def IsLinearlyDependentSubfamily [Ring 𝕜] (Φ : Matrix I J 𝕜) (S : Finset J) : Prop :=
  ¬ LinearIndependent 𝕜 fun j : S ↦ frameCol Φ j.val

/-- Definitional equation for `Matrix.IsLinearlyDependentSubfamily`. -/
theorem isLinearlyDependentSubfamily_def [Ring 𝕜] (Φ : Matrix I J 𝕜) (S : Finset J) :
    IsLinearlyDependentSubfamily Φ S =
      (¬ LinearIndependent 𝕜 fun j : S ↦ frameCol Φ j.val) := rfl

/-- Characterization of `Matrix.IsLinearlyDependentSubfamily`. -/
@[simp, grind =]
theorem isLinearlyDependentSubfamily_iff [Ring 𝕜] {Φ : Matrix I J 𝕜} {S : Finset J} :
    IsLinearlyDependentSubfamily Φ S ↔
      ¬ LinearIndependent 𝕜 fun j : S ↦ frameCol Φ j.val := Iff.rfl

/-- Coefficient-sum characterization of `Matrix.IsLinearlyDependentSubfamily`. -/
theorem isLinearlyDependentSubfamily_iff_exists_sum_eq_zero [Ring 𝕜]
    {Φ : Matrix I J 𝕜} {S : Finset J} :
    IsLinearlyDependentSubfamily Φ S ↔
      ∃ c : J → 𝕜, (∃ j ∈ S, c j ≠ 0) ∧ ∑ j ∈ S, c j • frameCol Φ j = 0 := by
  classical
  rw [isLinearlyDependentSubfamily_iff, Fintype.not_linearIndependent_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hsum, j₀, hj₀⟩
    refine ⟨fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0,
      ⟨j₀.val, j₀.property, by simp [j₀.property, hj₀]⟩, ?_⟩
    rw [← S.sum_coe_sort (fun j ↦ (if hj : j ∈ S then c ⟨j, hj⟩ else 0) • frameCol Φ j)]
    have heq : (∑ s : S, (if hj : s.val ∈ S then c ⟨s.val, hj⟩ else 0) • frameCol Φ s.val) =
        ∑ s : S, c s • frameCol Φ s.val :=
      Finset.sum_congr rfl fun s _ ↦ by simp [s.property]
    rw [heq, hsum]
  · rintro ⟨c, ⟨j₀, hj₀, hcj₀⟩, hsum⟩
    refine ⟨fun s : S ↦ c s.val, ?_, ⟨j₀, hj₀⟩, hcj₀⟩
    exact (S.sum_coe_sort (fun j ↦ c j • frameCol Φ j)).trans hsum

/-- Linear dependence of column subfamilies is monotone under inclusion `S ⊆ T`. -/
theorem IsLinearlyDependentSubfamily.mono [Ring 𝕜] {Φ : Matrix I J 𝕜} {S T : Finset J}
    (hST : S ⊆ T) (hS : IsLinearlyDependentSubfamily Φ S) :
    IsLinearlyDependentSubfamily Φ T := fun hT ↦
  hS (hT.comp (Set.inclusion hST) (Set.inclusion_injective hST))

/-- The empty column subfamily is never linearly dependent. -/
theorem not_isLinearlyDependentSubfamily_empty [Ring 𝕜] (Φ : Matrix I J 𝕜) :
    ¬ IsLinearlyDependentSubfamily Φ ∅ := by
  rw [isLinearlyDependentSubfamily_iff, not_not]
  exact linearIndependent_empty_type

/-- Every linearly dependent column subfamily is nonempty. -/
theorem IsLinearlyDependentSubfamily.nonempty [Ring 𝕜] {Φ : Matrix I J 𝕜} {S : Finset J}
    (hS : IsLinearlyDependentSubfamily Φ S) : S.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  exact not_isLinearlyDependentSubfamily_empty Φ hS

/-- Every linearly dependent column subfamily has strictly positive cardinality. -/
theorem IsLinearlyDependentSubfamily.card_pos [Ring 𝕜] {Φ : Matrix I J 𝕜} {S : Finset J}
    (hS : IsLinearlyDependentSubfamily Φ S) : 0 < S.card :=
  Finset.card_pos.mpr hS.nonempty

/-- A singleton `{j}` is linearly dependent if and only if the `j`-th column is zero. -/
theorem isLinearlyDependentSubfamily_singleton [Ring 𝕜] [IsDomain 𝕜]
    (Φ : Matrix I J 𝕜) (j : J) :
    IsLinearlyDependentSubfamily Φ {j} ↔ frameCol Φ j = 0 := by
  rw [isLinearlyDependentSubfamily_iff_exists_sum_eq_zero]
  refine ⟨?_, fun hj ↦ ⟨fun _ ↦ 1, ⟨j, Finset.mem_singleton_self j, one_ne_zero⟩, by simp [hj]⟩⟩
  rintro ⟨c, ⟨k, hk, hck⟩, hsum⟩
  rw [Finset.mem_singleton] at hk; subst hk
  rw [Finset.sum_singleton] at hsum
  refine PiLp.ext fun i ↦ ?_
  have hi := congrArg (fun x : EuclideanSpace 𝕜 I ↦ WithLp.ofLp x i) hsum
  rw [WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
  change c k * frameCol Φ k i = (0 : 𝕜) at hi
  change frameCol Φ k i = (0 : 𝕜)
  exact (mul_eq_zero.mp hi).resolve_left hck

/-- Any column subfamily `S` of cardinality strictly exceeding `Fintype.card I` is linearly
dependent. -/
theorem isLinearlyDependentSubfamily_of_card_lt [DivisionRing 𝕜] [Fintype I]
    {Φ : Matrix I J 𝕜} {S : Finset J} (h : Fintype.card I < S.card) :
    IsLinearlyDependentSubfamily Φ S := by
  intro hli
  have hle := hli.fintype_card_le_finrank
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 I) = Fintype.card I := by
    rw [(WithLp.linearEquiv 2 𝕜 (I → 𝕜)).finrank_eq, Module.finrank_fintype_fun_eq_card]
  rw [hfin, Fintype.card_coe] at hle
  omega

/-- Pigeonhole principle: if `Fintype.card I < Fintype.card J`, there exists a linearly dependent
column subfamily of cardinality `Fintype.card I + 1`. -/
theorem exists_isLinearlyDependentSubfamily_of_card_lt [DivisionRing 𝕜] [Fintype I] [Fintype J]
    (Φ : Matrix I J 𝕜) (h : Fintype.card I < Fintype.card J) :
    ∃ S : Finset J, S.card = Fintype.card I + 1 ∧ IsLinearlyDependentSubfamily Φ S := by
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (n := Fintype.card I + 1) (by simpa [Finset.card_univ] using h)
  exact ⟨S, hScard, isLinearlyDependentSubfamily_of_card_lt (by omega)⟩

private def unitaryEuclideanLinearEquiv [Fintype I] [DecidableEq I] [CommRing 𝕜] [StarRing 𝕜]
    (U : Matrix.unitaryGroup I 𝕜) : EuclideanSpace 𝕜 I ≃ₗ[𝕜] EuclideanSpace 𝕜 I :=
  (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm)

private lemma unitaryEuclideanLinearEquiv_frameCol [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [CommRing 𝕜] [StarRing 𝕜] (U : Matrix.unitaryGroup I 𝕜) (Φ : Matrix I J 𝕜)
    (η : J → 𝕜) (j : J) :
    frameCol (U.val * Φ * Matrix.diagonal η) j =
      η j • unitaryEuclideanLinearEquiv U (frameCol Φ j) := by
  refine PiLp.ext fun i ↦ ?_
  change (U.val * Φ * Matrix.diagonal η) i j =
    η j * (Matrix.UnitaryGroup.toLinearEquiv U (fun i' ↦ Φ i' j)) i
  rw [Matrix.mul_diagonal, Matrix.mul_apply, mul_comm]
  rfl

/-- Left-multiplying by a unitary matrix and right-multiplying by a nonzero diagonal matrix
preserves and reflects linear dependence of every column subfamily. -/
theorem isLinearlyDependentSubfamily_unitary_mul_diagonal_iff [Field 𝕜] [StarRing 𝕜]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : Matrix.unitaryGroup I 𝕜) (Φ : Matrix I J 𝕜) {η : J → 𝕜} (hη : ∀ j, η j ≠ 0)
    (S : Finset J) :
    IsLinearlyDependentSubfamily (U.val * Φ * Matrix.diagonal η) S ↔
      IsLinearlyDependentSubfamily Φ S := by
  rw [isLinearlyDependentSubfamily_iff, isLinearlyDependentSubfamily_iff]
  refine not_congr ?_
  let w : S → 𝕜ˣ := fun j ↦ Units.mk0 (η j.val) (hη j.val)
  have hfun : (fun j : S ↦ frameCol (U.val * Φ * Matrix.diagonal η) j.val) =
      w • fun j : S ↦ unitaryEuclideanLinearEquiv U (frameCol Φ j.val) :=
    funext fun j ↦ unitaryEuclideanLinearEquiv_frameCol U Φ η j.val
  rw [hfun, LinearIndependent.units_smul_iff]
  exact (unitaryEuclideanLinearEquiv U).toLinearMap.linearIndependent_iff
    (unitaryEuclideanLinearEquiv U).ker

private def reindexEuclideanLinearEquiv [Ring 𝕜] {I' : Type*} (e : I' ≃ I) :
    EuclideanSpace 𝕜 I ≃ₗ[𝕜] EuclideanSpace 𝕜 I' where
  toFun x := WithLp.toLp 2 (x ∘ e)
  invFun y := WithLp.toLp 2 (y ∘ e.symm)
  left_inv x := PiLp.ext fun i ↦ by
    change x.ofLp (e (e.symm i)) = x.ofLp i
    rw [e.apply_symm_apply]
  right_inv y := PiLp.ext fun i' ↦ by
    change y.ofLp (e.symm (e i')) = y.ofLp i'
    rw [e.symm_apply_apply]
  map_add' _ _ := PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ rfl

/-- Reindexing rows and columns by equivalences `e₁ : I' ≃ I` and `e₂ : J' ≃ J` transports linear
dependence of subfamilies via `Finset.map e₂.toEmbedding`. -/
theorem isLinearlyDependentSubfamily_submatrix_equiv_iff [Ring 𝕜] {I' J' : Type*}
    (Φ : Matrix I J 𝕜) (e₁ : I' ≃ I) (e₂ : J' ≃ J) (S : Finset J') :
    IsLinearlyDependentSubfamily (Φ.submatrix e₁ e₂) S ↔
      IsLinearlyDependentSubfamily Φ (S.map e₂.toEmbedding) := by
  rw [isLinearlyDependentSubfamily_iff, isLinearlyDependentSubfamily_iff]
  refine not_congr ?_
  let eS : S ≃ S.map e₂.toEmbedding :=
    { toFun := fun j ↦ ⟨e₂ j.val, Finset.mem_map_of_mem _ j.property⟩
      invFun := fun k ↦ ⟨e₂.symm k.val, by
        obtain ⟨j, hj, hjk⟩ := Finset.mem_map.mp k.property
        simpa [← hjk] using hj⟩
      left_inv := fun j ↦ Subtype.ext (e₂.symm_apply_apply j.val)
      right_inv := fun k ↦ Subtype.ext (e₂.apply_symm_apply k.val) }
  let f : EuclideanSpace 𝕜 I ≃ₗ[𝕜] EuclideanSpace 𝕜 I' := reindexEuclideanLinearEquiv e₁
  have hcol : (fun j : S ↦ frameCol (Φ.submatrix e₁ e₂) j.val) =
      f.toLinearMap ∘ fun j : S ↦ frameCol Φ (eS j).val :=
    funext fun j ↦ PiLp.ext fun i' ↦ rfl
  rw [hcol, f.toLinearMap.linearIndependent_iff f.ker]
  exact linearIndependent_equiv (R := 𝕜)
    (f := fun k : S.map e₂.toEmbedding ↦ frameCol Φ k.val) eS

/-- `Finset.image` version of `Matrix.isLinearlyDependentSubfamily_submatrix_equiv_iff` under
`[DecidableEq J]`. -/
theorem isLinearlyDependentSubfamily_submatrix_equiv_image_iff [Ring 𝕜] {I' J' : Type*}
    [DecidableEq J] (Φ : Matrix I J 𝕜) (e₁ : I' ≃ I) (e₂ : J' ≃ J) (S : Finset J') :
    IsLinearlyDependentSubfamily (Φ.submatrix e₁ e₂) S ↔
      IsLinearlyDependentSubfamily Φ (S.image e₂) := by
  have himg : S.map e₂.toEmbedding = S.image e₂ := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_image]
  rw [isLinearlyDependentSubfamily_submatrix_equiv_iff, himg]

end DependentSubfamily

/-! ### Spark (girth) of a matrix -/

section Spark

variable {𝕜 I J : Type*}

/-- The natural-number *spark* (or *girth*) of `Φ : Matrix I J 𝕜` is the minimum cardinality of a
linearly dependent column subfamily `S : Finset J` (defaulting to `0` if all subfamilies are
linearly independent). -/
noncomputable def sparkNat [Ring 𝕜] (Φ : Matrix I J 𝕜) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset J, S.card = k ∧ IsLinearlyDependentSubfamily Φ S}

/-- Definitional equation for `Matrix.sparkNat`. -/
theorem sparkNat_def [Ring 𝕜] (Φ : Matrix I J 𝕜) :
    sparkNat Φ = sInf {k : ℕ | ∃ S : Finset J, S.card = k ∧ IsLinearlyDependentSubfamily Φ S} := rfl

/-- The spark of `Φ` is at most the cardinality of any linearly dependent column subfamily. -/
theorem sparkNat_le_card [Ring 𝕜] {Φ : Matrix I J 𝕜} {S : Finset J}
    (hS : IsLinearlyDependentSubfamily Φ S) : sparkNat Φ ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Given a witness of a linearly dependent column subfamily, there exists one of cardinality
`sparkNat Φ`. -/
theorem exists_isLinearlyDependentSubfamily_card_eq_sparkNat_of_exists [Ring 𝕜]
    {Φ : Matrix I J 𝕜} (hex : ∃ S : Finset J, IsLinearlyDependentSubfamily Φ S) :
    ∃ S : Finset J, S.card = sparkNat Φ ∧ IsLinearlyDependentSubfamily Φ S := by
  obtain ⟨S, hS⟩ := hex
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ S : Finset J, S.card = k ∧ IsLinearlyDependentSubfamily Φ S})
    ⟨S.card, S, rfl, hS⟩

/-- When `Fintype.card I < Fintype.card J`, there exists a linearly dependent column subfamily of
cardinality `sparkNat Φ`. -/
theorem exists_isLinearlyDependentSubfamily_card_eq_sparkNat [DivisionRing 𝕜]
    [Fintype I] [Fintype J] (Φ : Matrix I J 𝕜) (h : Fintype.card I < Fintype.card J) :
    ∃ S : Finset J, S.card = sparkNat Φ ∧ IsLinearlyDependentSubfamily Φ S := by
  obtain ⟨S, -, hS⟩ := exists_isLinearlyDependentSubfamily_of_card_lt Φ h
  exact exists_isLinearlyDependentSubfamily_card_eq_sparkNat_of_exists ⟨S, hS⟩

/-- Every column subfamily of cardinality strictly less than `sparkNat Φ` is linearly
independent. -/
theorem linearIndependent_of_card_lt_sparkNat [Ring 𝕜] {Φ : Matrix I J 𝕜} {S : Finset J}
    (hS : S.card < sparkNat Φ) : LinearIndependent 𝕜 fun j : S ↦ frameCol Φ j.val := by
  by_contra hdep
  exact not_le_of_gt hS (sparkNat_le_card ((isLinearlyDependentSubfamily_iff).mpr hdep))

/-- When `Fintype.card I < Fintype.card J`, `sparkNat Φ ≤ Fintype.card I + 1`. -/
theorem sparkNat_le_card_add_one [DivisionRing 𝕜] [Fintype I] [Fintype J] (Φ : Matrix I J 𝕜)
    (h : Fintype.card I < Fintype.card J) : sparkNat Φ ≤ Fintype.card I + 1 := by
  obtain ⟨S, hScard, hSdep⟩ := exists_isLinearlyDependentSubfamily_of_card_lt Φ h
  exact (sparkNat_le_card hSdep).trans_eq hScard

/-- When `Fintype.card I < Fintype.card J`, `1 ≤ sparkNat Φ`. -/
theorem one_le_sparkNat_of_card_lt [DivisionRing 𝕜] [Fintype I] [Fintype J] (Φ : Matrix I J 𝕜)
    (h : Fintype.card I < Fintype.card J) : 1 ≤ sparkNat Φ := by
  obtain ⟨S, hScard, hSdep⟩ := exists_isLinearlyDependentSubfamily_card_eq_sparkNat Φ h
  exact hScard ▸ hSdep.card_pos

/-- For any `(b, a)`-equiangular matrix `Φ` with `Fintype.card I < Fintype.card J`,
`2 ≤ sparkNat Φ`. -/
theorem IsEquiangular.two_le_sparkNat_of_card_lt [RCLike 𝕜] [Fintype I] [Fintype J]
    {Φ : Matrix I J 𝕜} {b a : ℝ} (hΦ : IsEquiangular Φ b a)
    (h : Fintype.card I < Fintype.card J) : 2 ≤ sparkNat Φ := by
  obtain ⟨S, hScard, hSdep⟩ := exists_isLinearlyDependentSubfamily_card_eq_sparkNat Φ h
  have h1 : 1 ≤ S.card := hSdep.card_pos
  by_contra hlt
  have hcard1 : S.card = 1 := by omega
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
  rw [isLinearlyDependentSubfamily_singleton] at hSdep
  have hsq := hΦ.norm_frameCol_sq j
  rw [hSdep, norm_zero, zero_pow two_ne_zero] at hsq
  exact hΦ.sq_norm_pos.ne hsq

/-- Any equiangular matrix with `Fintype.card I < Fintype.card J` has strictly positive off-diagonal
coherence `0 < a`. -/
theorem IsEquiangular.coherence_pos_of_card_lt [RCLike 𝕜] [Fintype I] [Fintype J]
    {Φ : Matrix I J 𝕜} {b a : ℝ} (hΦ : IsEquiangular Φ b a)
    (h : Fintype.card I < Fintype.card J) : 0 < a := by
  refine lt_of_le_of_ne hΦ.coherence_nonneg fun ha0 ↦ ?_
  have hne (j : J) : frameCol Φ j ≠ 0 := fun hj ↦ by
    have hsq := hΦ.norm_frameCol_sq j
    rw [hj, norm_zero, zero_pow two_ne_zero] at hsq
    exact hΦ.sq_norm_pos.ne hsq
  have horth : ∀ j k : J, j ≠ k → ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 = 0 := fun j k hjk ↦
    norm_eq_zero.mp (ha0 ▸ hΦ.norm_inner_frameCol_of_ne hjk)
  have hle := (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth).fintype_card_le_finrank
  rw [finrank_euclideanSpace] at hle
  omega

/-- If `Φ` has a zero column, then `sparkNat Φ = 1`. -/
theorem sparkNat_eq_one_of_frameCol_eq_zero [Ring 𝕜] [IsDomain 𝕜] {Φ : Matrix I J 𝕜} {j : J}
    (hj : frameCol Φ j = 0) : sparkNat Φ = 1 := by
  have hdep : IsLinearlyDependentSubfamily Φ {j} :=
    (isLinearlyDependentSubfamily_singleton Φ j).mpr hj
  have hle : sparkNat Φ ≤ 1 := (sparkNat_le_card hdep).trans_eq (Finset.card_singleton j)
  obtain ⟨S, hScard, hSdep⟩ :=
    exists_isLinearlyDependentSubfamily_card_eq_sparkNat_of_exists ⟨{j}, hdep⟩
  have hge : 1 ≤ sparkNat Φ := hScard ▸ hSdep.card_pos
  omega

/-- If `Φ` has no zero columns and has two distinct equal columns, then `sparkNat Φ = 2`. -/
theorem sparkNat_eq_two_of_frameCol_eq [Ring 𝕜] [IsDomain 𝕜] {Φ : Matrix I J 𝕜}
    (hne_zero : ∀ j : J, frameCol Φ j ≠ 0) {j₁ j₂ : J} (hj : j₁ ≠ j₂)
    (heq : frameCol Φ j₁ = frameCol Φ j₂) : sparkNat Φ = 2 := by
  classical
  have hdep : IsLinearlyDependentSubfamily Φ {j₁, j₂} := by
    rw [isLinearlyDependentSubfamily_iff_exists_sum_eq_zero]
    refine ⟨fun j ↦ if j = j₁ then 1 else -1, ⟨j₁, Finset.mem_insert_self _ _, by simp⟩, ?_⟩
    rw [Finset.sum_pair hj]
    simp [hj.symm, heq]
  have hle : sparkNat Φ ≤ 2 := (sparkNat_le_card hdep).trans_eq (Finset.card_pair hj)
  obtain ⟨S, hScard, hSdep⟩ :=
    exists_isLinearlyDependentSubfamily_card_eq_sparkNat_of_exists ⟨{j₁, j₂}, hdep⟩
  have hpos : 0 < S.card := hSdep.card_pos
  have hne1 : S.card ≠ 1 := fun h1 ↦ by
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    exact hne_zero j ((isLinearlyDependentSubfamily_singleton Φ j).mp hSdep)
  omega

/-- Left-multiplying by a unitary matrix and right-multiplying by a nonzero diagonal matrix
preserves `Matrix.sparkNat`. -/
@[simp]
theorem sparkNat_unitary_mul_diagonal [Field 𝕜] [StarRing 𝕜] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (U : Matrix.unitaryGroup I 𝕜) (Φ : Matrix I J 𝕜)
    {η : J → 𝕜} (hη : ∀ j, η j ≠ 0) :
    sparkNat (U.val * Φ * Matrix.diagonal η) = sparkNat Φ := by
  simp only [sparkNat_def, isLinearlyDependentSubfamily_unitary_mul_diagonal_iff U Φ hη]

/-- Reindexing rows and columns by equivalences preserves `Matrix.sparkNat`. -/
@[simp]
theorem sparkNat_submatrix_equiv [Ring 𝕜] {I' J' : Type*} (Φ : Matrix I J 𝕜)
    (e₁ : I' ≃ I) (e₂ : J' ≃ J) : sparkNat (Φ.submatrix e₁ e₂) = sparkNat Φ := by
  simp only [sparkNat_def]
  congr 1; ext k
  constructor
  · rintro ⟨S', hS', hdep⟩
    exact ⟨S'.map e₂.toEmbedding, by simpa using hS',
      (isLinearlyDependentSubfamily_submatrix_equiv_iff Φ e₁ e₂ S').mp hdep⟩
  · rintro ⟨S, hS, hdep⟩
    refine ⟨S.map e₂.symm.toEmbedding, by simpa using hS, ?_⟩
    rw [isLinearlyDependentSubfamily_submatrix_equiv_iff]
    have hmap : (S.map e₂.symm.toEmbedding).map e₂.toEmbedding = S := by
      ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨j', ⟨j₀, hj₀, rfl⟩, rfl⟩; simpa using hj₀,
        fun hj ↦ ⟨e₂.symm j, ⟨j, hj, rfl⟩, e₂.apply_symm_apply j⟩⟩
    rwa [hmap]

/-- Bridge to the canonical `ℕ∞`-valued `Matrix.spark` (`PaperLib.LinearAlgebra.Matrix.Spark`):
over a field with `[Fintype J]`, `sparkNat Φ = (Matrix.spark Φ).toNat` (both vanish when `Φ` has
injective column map and otherwise agree on the minimum size of a dependent column subfamily). -/
theorem sparkNat_eq_toNat_spark [Field 𝕜] [Fintype J] (Φ : Matrix I J 𝕜) :
    sparkNat Φ = (Matrix.spark Φ).toNat := by
  classical
  have hcol_li (S : Finset J) :
      LinearIndependent 𝕜 (fun j : S ↦ frameCol Φ j.val) ↔
        LinearIndependent 𝕜 (fun j : S ↦ Φ.col j.val) := by
    have hfun : (fun j : S ↦ frameCol Φ j.val) =
        (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm.toLinearMap ∘ (fun j : S ↦ Φ.col j.val) :=
      funext fun _ ↦ rfl
    rw [hfun, (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm.toLinearMap.linearIndependent_iff
      (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm.ker]
  have hle_iff (k : ℕ) : (k : ℕ∞) ≤ Matrix.spark Φ ↔
      ∀ S : Finset J, S.card < k → ¬ IsLinearlyDependentSubfamily Φ S := by
    rw [Matrix.natCast_le_spark_iff]
    refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
    rw [isLinearlyDependentSubfamily_iff, not_not, hcol_li]
  cases hsp : Matrix.spark Φ with
  | top =>
    have hall : ∀ S : Finset J, ¬ IsLinearlyDependentSubfamily Φ S := fun S ↦
      (hle_iff (S.card + 1)).mp (hsp ▸ le_top) S (Nat.lt_succ_self _)
    have hempty : {k : ℕ | ∃ S : Finset J, S.card = k ∧ IsLinearlyDependentSubfamily Φ S} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S _; exact hall S
    rw [sparkNat_def, hempty, Nat.sInf_empty]
    rfl
  | coe m =>
    have hmem : m ∈ {k : ℕ | ∃ S : Finset J, S.card = k ∧ IsLinearlyDependentSubfamily Φ S} := by
      have hnot : ¬ ((m + 1 : ℕ) : ℕ∞) ≤ Matrix.spark Φ := by
        rw [hsp]; exact_mod_cast Nat.not_succ_le_self m
      rw [hle_iff] at hnot; push Not at hnot
      obtain ⟨S, hSlt, hSdep⟩ := hnot
      have hSge : m ≤ S.card := by
        by_contra hlt
        exact (hle_iff m).mp (hsp ▸ le_rfl) S (Nat.lt_of_not_ge hlt) hSdep
      exact ⟨S, by omega, hSdep⟩
    have hlb : ∀ k ∈ {k : ℕ | ∃ S : Finset J, S.card = k ∧ IsLinearlyDependentSubfamily Φ S},
        m ≤ k := by
      rintro k ⟨S, rfl, hSdep⟩
      by_contra hlt
      exact (hle_iff m).mp (hsp ▸ le_rfl) S (Nat.lt_of_not_ge hlt) hSdep
    simpa [sparkNat_def] using le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨m, hmem⟩ hlb)

/-- Whenever `Matrix.spark Φ ≠ ⊤` (in particular for every underdetermined matrix with
`Fintype.card I < Fintype.card J`), `(sparkNat Φ : ℕ∞) = Matrix.spark Φ`. -/
theorem natCast_sparkNat_eq_spark [Field 𝕜] [Fintype J] {Φ : Matrix I J 𝕜}
    (htop : Matrix.spark Φ ≠ ⊤) : (sparkNat Φ : ℕ∞) = Matrix.spark Φ := by
  rw [sparkNat_eq_toNat_spark, ENat.natCast_toNat htop]

end Spark

/-! ### Full-spark matrices and square-submatrix determinant criteria -/

section FullSpark

variable {𝕜 I J : Type*}

/-- A matrix `Φ : Matrix I J 𝕜` has *full spark* if `Fintype.card I < Fintype.card J` and
`sparkNat Φ = Fintype.card I + 1`. -/
def IsFullSpark [Ring 𝕜] [Fintype I] [Fintype J] (Φ : Matrix I J 𝕜) : Prop :=
  Fintype.card I < Fintype.card J ∧ sparkNat Φ = Fintype.card I + 1

/-- Definitional equation for `Matrix.IsFullSpark`. -/
theorem isFullSpark_def [Ring 𝕜] [Fintype I] [Fintype J] (Φ : Matrix I J 𝕜) :
    IsFullSpark Φ = (Fintype.card I < Fintype.card J ∧ sparkNat Φ = Fintype.card I + 1) := rfl

/-- Characterization of `Matrix.IsFullSpark`. -/
@[simp, grind =]
theorem isFullSpark_iff [Ring 𝕜] [Fintype I] [Fintype J] {Φ : Matrix I J 𝕜} :
    IsFullSpark Φ ↔ Fintype.card I < Fintype.card J ∧ sparkNat Φ = Fintype.card I + 1 := Iff.rfl

/-- Strict cardinality inequality `Fintype.card I < Fintype.card J` for a full-spark matrix. -/
theorem IsFullSpark.card_lt [Ring 𝕜] [Fintype I] [Fintype J] {Φ : Matrix I J 𝕜}
    (h : IsFullSpark Φ) : Fintype.card I < Fintype.card J := h.1

/-- Spark formula `sparkNat Φ = Fintype.card I + 1` for a full-spark matrix. -/
theorem IsFullSpark.sparkNat_eq [Ring 𝕜] [Fintype I] [Fintype J] {Φ : Matrix I J 𝕜}
    (h : IsFullSpark Φ) : sparkNat Φ = Fintype.card I + 1 := h.2

/-- Bridge between `Matrix.IsFullSpark` and `Matrix.InGeneralLinearPosition` from
`PaperLib.LinearAlgebra.Matrix.Spark`: over a field, a matrix is full spark if and only if
it is underdetermined (`Fintype.card I < Fintype.card J`) and in General Linear Position. -/
theorem isFullSpark_iff_inGeneralLinearPosition [Field 𝕜] [Fintype I] [Fintype J]
    {Φ : Matrix I J 𝕜} :
    IsFullSpark Φ ↔ Fintype.card I < Fintype.card J ∧ Φ.InGeneralLinearPosition := by
  rw [isFullSpark_iff]
  refine and_congr_right fun hcard ↦ ?_
  rw [Matrix.inGeneralLinearPosition_iff_spark_eq_card_add_one hcard,
    ← natCast_sparkNat_eq_spark (Matrix.spark_ne_top_of_card_lt Φ hcard)]
  norm_cast

/-- When `Fintype.card I < Fintype.card J`, `Φ` is full spark if and only if every column
subfamily of cardinality at most `Fintype.card I` is linearly independent. -/
theorem isFullSpark_iff_forall_card_le [DivisionRing 𝕜] [Fintype I] [Fintype J]
    {Φ : Matrix I J 𝕜} (h : Fintype.card I < Fintype.card J) :
    IsFullSpark Φ ↔
      ∀ S : Finset J, S.card ≤ Fintype.card I → ¬ IsLinearlyDependentSubfamily Φ S := by
  rw [isFullSpark_iff]
  refine ⟨fun ⟨_, hsp⟩ S hS hdep ↦ ?_, fun hindep ↦ ⟨h, ?_⟩⟩
  · have := sparkNat_le_card hdep
    omega
  · have hle := sparkNat_le_card_add_one Φ h
    obtain ⟨S, hScard, hSdep⟩ := exists_isLinearlyDependentSubfamily_card_eq_sparkNat Φ h
    have hnot : ¬ S.card ≤ Fintype.card I := fun hle' ↦ hindep S hle' hSdep
    omega

/-- Determinant sufficiency for full spark: if `Fintype.card I < Fintype.card J` and every
`I × I` column-selection submatrix `Φ.submatrix id cols` has nonzero determinant, then `Φ` has
full spark. -/
theorem isFullSpark_of_forall_det_submatrix_ne_zero [Field 𝕜] [Fintype I] [DecidableEq I]
    [Fintype J] {Φ : Matrix I J 𝕜} (hcard : Fintype.card I < Fintype.card J)
    (hdet : ∀ cols : I ↪ J, (Φ.submatrix id cols).det ≠ 0) :
    IsFullSpark Φ := by
  classical
  refine (isFullSpark_iff_forall_card_le hcard).mpr fun S hS hdep ↦ ?_
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS hcard.le
  let e : I ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hTcard])
  let cols : I ↪ J := ⟨fun i ↦ (e i).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hcols_li : LinearIndependent 𝕜 (Φ.submatrix id cols).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero (hdet cols)
  have hli_cols : LinearIndependent 𝕜 (fun i : I ↦ frameCol Φ (cols i)) :=
    hcols_li.map' (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm.toLinearMap
      (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).symm.ker
  have hT_li : LinearIndependent 𝕜 fun t : T ↦ frameCol Φ t.val := by
    have hfun : (fun t : T ↦ frameCol Φ (cols (e.symm t))) = fun t : T ↦ frameCol Φ t.val :=
      funext fun t ↦ by
        change frameCol Φ (e (e.symm t)).val = frameCol Φ t.val
        rw [e.apply_symm_apply]
    rw [← hfun]
    exact hli_cols.comp e.symm e.symm.injective
  exact (hdep.mono hST) hT_li

/-- Characterization of full spark (when `Fintype.card I < Fintype.card J`) as nonvanishing of all
`I × I` column-selection submatrix determinants. -/
theorem isFullSpark_iff_forall_det_submatrix_ne_zero [Field 𝕜] [Fintype I] [DecidableEq I]
    [Fintype J] {Φ : Matrix I J 𝕜} (hcard : Fintype.card I < Fintype.card J) :
    IsFullSpark Φ ↔ ∀ cols : I ↪ J, (Φ.submatrix id cols).det ≠ 0 := by
  refine ⟨fun hfull cols hdet ↦ ?_, isFullSpark_of_forall_det_submatrix_ne_zero hcard⟩
  classical
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsum : ∑ i : I, v i • frameCol Φ (cols i) = 0 := PiLp.ext fun r ↦ by
    have hr := congrFun hv_mul r
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      frameCol_apply, WithLp.ofLp_zero, Pi.zero_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hr
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h0; push Not at h0; exact hv_ne (funext h0)
  have hnot_li : ¬ LinearIndependent 𝕜 (fun i : I ↦ frameCol Φ (cols i)) :=
    Fintype.not_linearIndependent_iff.mpr ⟨v, hsum, i₀, hi₀⟩
  let S : Finset J := Finset.univ.map cols
  have hS_li := (isFullSpark_iff_forall_card_le hcard).mp hfull S (by simp [S])
  rw [isLinearlyDependentSubfamily_iff, not_not] at hS_li
  exact hnot_li (hS_li.comp (fun i ↦ ⟨cols i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
    (fun _ _ h ↦ cols.injective (congrArg Subtype.val h)))

/-- Unitary left-multiplication and nonzero diagonal scaling preserve `Matrix.IsFullSpark`. -/
theorem isFullSpark_unitary_mul_diagonal_iff [Field 𝕜] [StarRing 𝕜] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (U : Matrix.unitaryGroup I 𝕜) (Φ : Matrix I J 𝕜)
    {η : J → 𝕜} (hη : ∀ j, η j ≠ 0) :
    IsFullSpark (U.val * Φ * Matrix.diagonal η) ↔ IsFullSpark Φ := by
  simp only [isFullSpark_iff, sparkNat_unitary_mul_diagonal U Φ hη]

/-- Equivalence reindexing preserves `Matrix.IsFullSpark`. -/
theorem isFullSpark_submatrix_equiv_iff [Ring 𝕜] [Fintype I] [Fintype J] {I' J' : Type*}
    [Fintype I'] [Fintype J'] (Φ : Matrix I J 𝕜) (e₁ : I' ≃ I) (e₂ : J' ≃ J) :
    IsFullSpark (Φ.submatrix e₁ e₂) ↔ IsFullSpark Φ := by
  simp only [isFullSpark_iff, Fintype.card_congr e₁, Fintype.card_congr e₂,
    sparkNat_submatrix_equiv Φ e₁ e₂]

end FullSpark

/-! ### Concrete rank-`d` spark witnesses -/

section RankDSparkWitnesses

variable (I 𝕜 : Type*)

/-- The `I × Option I` matrix whose `some k` column is the `k`-th standard basis vector and whose
extra column `none` is the all-ones vector. -/
def stdBasisAllOnesMatrix [DecidableEq I] [Zero 𝕜] [One 𝕜] : Matrix I (Option I) 𝕜 :=
  Matrix.of fun i j ↦ Option.casesOn j 1 fun k ↦ if i = k then 1 else 0

/-- Definitional equation for `Matrix.stdBasisAllOnesMatrix`. -/
theorem stdBasisAllOnesMatrix_def [DecidableEq I] [Zero 𝕜] [One 𝕜] :
    (stdBasisAllOnesMatrix I 𝕜 : Matrix I (Option I) 𝕜) =
      Matrix.of fun i j ↦ Option.casesOn j 1 fun k ↦ if i = k then 1 else 0 := rfl

@[simp, grind =]
theorem stdBasisAllOnesMatrix_apply_none [DecidableEq I] [Zero 𝕜] [One 𝕜] (i : I) :
    stdBasisAllOnesMatrix I 𝕜 i none = 1 := rfl

@[simp, grind =]
theorem stdBasisAllOnesMatrix_apply_some [DecidableEq I] [Zero 𝕜] [One 𝕜] (i k : I) :
    stdBasisAllOnesMatrix I 𝕜 i (some k) = if i = k then 1 else 0 := rfl

/-- The `I × Option I` matrix whose `some k` column is the `k`-th standard basis vector and whose
extra column `none` duplicates column `some i₀`. -/
def stdBasisDupMatrix [DecidableEq I] [Zero 𝕜] [One 𝕜] (i₀ : I) : Matrix I (Option I) 𝕜 :=
  Matrix.of fun i j ↦ Option.casesOn j (if i = i₀ then 1 else 0) fun k ↦ if i = k then 1 else 0

/-- Definitional equation for `Matrix.stdBasisDupMatrix`. -/
theorem stdBasisDupMatrix_def [DecidableEq I] [Zero 𝕜] [One 𝕜] (i₀ : I) :
    (stdBasisDupMatrix I 𝕜 i₀ : Matrix I (Option I) 𝕜) =
      Matrix.of fun i j ↦
        Option.casesOn j (if i = i₀ then 1 else 0) fun k ↦ if i = k then 1 else 0 := rfl

@[simp, grind =]
theorem stdBasisDupMatrix_apply_none [DecidableEq I] [Zero 𝕜] [One 𝕜] (i₀ i : I) :
    stdBasisDupMatrix I 𝕜 i₀ i none = if i = i₀ then 1 else 0 := rfl

@[simp, grind =]
theorem stdBasisDupMatrix_apply_some [DecidableEq I] [Zero 𝕜] [One 𝕜] (i₀ i k : I) :
    stdBasisDupMatrix I 𝕜 i₀ i (some k) = if i = k then 1 else 0 := rfl

/-- The `I × Option I` matrix whose `some k` column is the `k`-th standard basis vector and whose
extra column `none` is the zero vector. -/
def stdBasisZeroColMatrix [DecidableEq I] [Zero 𝕜] [One 𝕜] : Matrix I (Option I) 𝕜 :=
  Matrix.of fun i j ↦ Option.casesOn j 0 fun k ↦ if i = k then 1 else 0

/-- Definitional equation for `Matrix.stdBasisZeroColMatrix`. -/
theorem stdBasisZeroColMatrix_def [DecidableEq I] [Zero 𝕜] [One 𝕜] :
    (stdBasisZeroColMatrix I 𝕜 : Matrix I (Option I) 𝕜) =
      Matrix.of fun i j ↦ Option.casesOn j 0 fun k ↦ if i = k then 1 else 0 := rfl

@[simp, grind =]
theorem stdBasisZeroColMatrix_apply_none [DecidableEq I] [Zero 𝕜] [One 𝕜] (i : I) :
    stdBasisZeroColMatrix I 𝕜 i none = 0 := rfl

@[simp, grind =]
theorem stdBasisZeroColMatrix_apply_some [DecidableEq I] [Zero 𝕜] [One 𝕜] (i k : I) :
    stdBasisZeroColMatrix I 𝕜 i (some k) = if i = k then 1 else 0 := rfl

private lemma finrank_span_range_of_some_stdBasis [Fintype I] [DecidableEq I] [DivisionRing 𝕜]
    (Φ : Matrix I (Option I) 𝕜) (hsome : ∀ i k : I, Φ i (some k) = if i = k then 1 else 0) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (frameCol Φ))) = Fintype.card I := by
  have htop : Submodule.span 𝕜 (Set.range (frameCol Φ)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = ∑ k : I, v k • frameCol Φ (some k) := PiLp.ext fun i ↦ by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        frameCol_apply, hsome, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    rw [hv]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨some k, rfl⟩)
  rw [htop, finrank_top, (WithLp.linearEquiv 2 𝕜 (I → 𝕜)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

/-- The matrix `stdBasisAllOnesMatrix I 𝕜` has full spark `Fintype.card I + 1`. -/
theorem isFullSpark_stdBasisAllOnesMatrix [Fintype I] [DecidableEq I] [DivisionRing 𝕜] :
    IsFullSpark (stdBasisAllOnesMatrix I 𝕜) := by
  classical
  refine (isFullSpark_iff_forall_card_le (by simp)).mpr fun S hS hdep ↦ ?_
  obtain ⟨c, ⟨j₀, hj₀, hcj₀⟩, hcsum⟩ := isLinearlyDependentSubfamily_iff_exists_sum_eq_zero.mp hdep
  have hcoord (i : I) :
      (if some i ∈ S then c (some i) else 0) + (if none ∈ S then c none else 0) = 0 := by
    have hi := congrArg (fun x : EuclideanSpace 𝕜 I ↦ WithLp.ofLp x i) hcsum
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      frameCol_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
    have hsplit : ∑ j ∈ S, c j * stdBasisAllOnesMatrix I 𝕜 i j =
        (if some i ∈ S then c (some i) else 0) + (if none ∈ S then c none else 0) := by
      have hterm (j : Option I) :
          c j * stdBasisAllOnesMatrix I 𝕜 i j =
            (if j = some i then c (some i) else 0) + (if j = none then c none else 0) := by
        rcases j with _ | k
        · simp
        · by_cases hki : k = i
          · subst hki; simp
          · simp [hki, Ne.symm hki]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    exact hsplit.symm.trans hi
  have hnone : none ∈ S → c none = 0 := fun hn ↦ by
    have hmiss : ∃ i₀ : I, some i₀ ∉ S := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset I).map ⟨some, Option.some_injective I⟩ ⊆ S.erase none :=
        fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_erase.mpr ⟨Option.some_ne_none i, hall i⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_univ, Finset.card_erase_of_mem hn] at hle
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨none, hn⟩
      omega
    obtain ⟨i₀, hi₀⟩ := hmiss
    simpa [hi₀, hn] using hcoord i₀
  rcases j₀ with _ | k
  · exact hcj₀ (hnone hj₀)
  · have hc0 := hcoord k
    by_cases hn : none ∈ S
    · simp only [hj₀, hn, hnone hn, ↓reduceIte, add_zero] at hc0; exact hcj₀ hc0
    · simp only [hj₀, hn, ↓reduceIte, add_zero] at hc0; exact hcj₀ hc0

/-- The spark of `stdBasisAllOnesMatrix I 𝕜` is `Fintype.card I + 1`. -/
theorem sparkNat_stdBasisAllOnesMatrix [Fintype I] [DecidableEq I] [DivisionRing 𝕜] :
    sparkNat (stdBasisAllOnesMatrix I 𝕜) = Fintype.card I + 1 :=
  (isFullSpark_stdBasisAllOnesMatrix I 𝕜).sparkNat_eq

/-- The columns of `stdBasisAllOnesMatrix I 𝕜` span a space of dimension `Fintype.card I`. -/
theorem finrank_span_range_stdBasisAllOnesMatrix [Fintype I] [DecidableEq I] [DivisionRing 𝕜] :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (frameCol (stdBasisAllOnesMatrix I 𝕜)))) =
      Fintype.card I :=
  finrank_span_range_of_some_stdBasis I 𝕜 (stdBasisAllOnesMatrix I 𝕜) fun _ _ ↦ rfl

/-- The spark of `stdBasisDupMatrix I 𝕜 i₀` is `2`. -/
theorem sparkNat_stdBasisDupMatrix [DecidableEq I] [Ring 𝕜] [IsDomain 𝕜] (i₀ : I) :
    sparkNat (stdBasisDupMatrix I 𝕜 i₀) = 2 := by
  refine sparkNat_eq_two_of_frameCol_eq (Φ := stdBasisDupMatrix I 𝕜 i₀) ?_
    (Option.some_ne_none i₀).symm ?_
  · intro j hzero
    rcases j with _ | k
    · have h1 := congrArg (fun x : EuclideanSpace 𝕜 I ↦ WithLp.ofLp x i₀) hzero
      rw [WithLp.ofLp_zero, Pi.zero_apply] at h1
      change stdBasisDupMatrix I 𝕜 i₀ i₀ none = 0 at h1
      rw [stdBasisDupMatrix_apply_none] at h1
      simp only [↓reduceIte] at h1
      exact one_ne_zero h1
    · have h1 := congrArg (fun x : EuclideanSpace 𝕜 I ↦ WithLp.ofLp x k) hzero
      rw [WithLp.ofLp_zero, Pi.zero_apply] at h1
      change stdBasisDupMatrix I 𝕜 i₀ k (some k) = 0 at h1
      rw [stdBasisDupMatrix_apply_some] at h1
      simp only [↓reduceIte] at h1
      exact one_ne_zero h1
  · exact PiLp.ext fun i ↦ by
      rw [frameCol_apply, frameCol_apply, stdBasisDupMatrix_apply_none,
        stdBasisDupMatrix_apply_some]

/-- For `2 ≤ Fintype.card I`, `stdBasisDupMatrix I 𝕜 i₀` is not full spark. -/
theorem not_isFullSpark_stdBasisDupMatrix [Fintype I] [DecidableEq I] [Ring 𝕜] [IsDomain 𝕜]
    (i₀ : I) (hd : 2 ≤ Fintype.card I) : ¬ IsFullSpark (stdBasisDupMatrix I 𝕜 i₀) := by
  intro hfull
  have hsp := hfull.sparkNat_eq
  rw [sparkNat_stdBasisDupMatrix] at hsp
  omega

/-- The columns of `stdBasisDupMatrix I 𝕜 i₀` span a space of dimension `Fintype.card I`. -/
theorem finrank_span_range_stdBasisDupMatrix [Fintype I] [DecidableEq I] [DivisionRing 𝕜]
    (i₀ : I) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (frameCol (stdBasisDupMatrix I 𝕜 i₀)))) =
      Fintype.card I :=
  finrank_span_range_of_some_stdBasis I 𝕜 (stdBasisDupMatrix I 𝕜 i₀) fun _ _ ↦ rfl

/-- The spark of `stdBasisZeroColMatrix I 𝕜` is `1`. -/
theorem sparkNat_stdBasisZeroColMatrix [DecidableEq I] [Ring 𝕜] [IsDomain 𝕜] :
    sparkNat (stdBasisZeroColMatrix I 𝕜) = 1 :=
  sparkNat_eq_one_of_frameCol_eq_zero (j := none) <| PiLp.ext fun i ↦ by
    change stdBasisZeroColMatrix I 𝕜 i none = (WithLp.ofLp (0 : EuclideanSpace 𝕜 I)) i
    rw [stdBasisZeroColMatrix_apply_none, WithLp.ofLp_zero, Pi.zero_apply]

/-- On any nonempty row type `I`, `stdBasisZeroColMatrix I 𝕜` is not full spark. -/
theorem not_isFullSpark_stdBasisZeroColMatrix [Fintype I] [DecidableEq I] [Nonempty I]
    [Ring 𝕜] [IsDomain 𝕜] : ¬ IsFullSpark (stdBasisZeroColMatrix I 𝕜) := by
  intro hfull
  have hsp := hfull.sparkNat_eq
  rw [sparkNat_stdBasisZeroColMatrix] at hsp
  have hpos : 0 < Fintype.card I := Fintype.card_pos
  omega

/-- The columns of `stdBasisZeroColMatrix I 𝕜` span a space of dimension `Fintype.card I`. -/
theorem finrank_span_range_stdBasisZeroColMatrix [Fintype I] [DecidableEq I] [DivisionRing 𝕜] :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (frameCol (stdBasisZeroColMatrix I 𝕜)))) =
      Fintype.card I :=
  finrank_span_range_of_some_stdBasis I 𝕜 (stdBasisZeroColMatrix I 𝕜) fun _ _ ↦ rfl

end RankDSparkWitnesses

/-! ### Welch–spark lower bound -/

section WelchSpark

variable {𝕜 I J : Type*} [RCLike 𝕜]

private lemma diag_eq_neg_sum_off [Fintype I] {Φ : Matrix I J 𝕜} {b : ℝ}
    (hdiag : ∀ j, ‖frameCol Φ j‖ ^ 2 = b) {S : Finset J} {c : J → 𝕜} (j₀ : J) (hj₀ : j₀ ∈ S)
    (hsum : ∑ j ∈ S, c j • frameCol Φ j = 0) :
    c j₀ * (b : 𝕜) =
      -∑ j ∈ (by classical exact S.erase j₀), c j * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜 := by
  classical
  have h0 : ⟪frameCol Φ j₀, ∑ j ∈ S, c j • frameCol Φ j⟫_𝕜 = 0 := by rw [hsum, inner_zero_right]
  rw [inner_sum, ← Finset.add_sum_erase S _ hj₀, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hdiag j₀] at h0
  have hser : ∑ j ∈ S.erase j₀, ⟪frameCol Φ j₀, c j • frameCol Φ j⟫_𝕜 =
      ∑ j ∈ S.erase j₀, c j * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜 :=
    Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
  rw [hser] at h0
  exact eq_neg_iff_add_eq_zero.mpr h0

private lemma norm_diag_le_sum_off [Fintype I] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (hΦ : IsEquiangular Φ b a) {S : Finset J} {c : J → 𝕜} (j₀ : J) (hj₀ : j₀ ∈ S)
    (hsum : ∑ j ∈ S, c j • frameCol Φ j = 0) :
    ‖c j₀‖ * b ≤ ∑ j ∈ (by classical exact S.erase j₀), ‖c j‖ * a := by
  classical
  have hdiag := diag_eq_neg_sum_off hΦ.norm_frameCol_sq j₀ hj₀ hsum
  calc ‖c j₀‖ * b
      = ‖c j₀ * (b : 𝕜)‖ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hΦ.sq_norm_pos]
    _ = ‖∑ j ∈ S.erase j₀, c j * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜‖ := by rw [hdiag, norm_neg]
    _ ≤ ∑ j ∈ S.erase j₀, ‖c j * ⟪frameCol Φ j₀, frameCol Φ j⟫_𝕜‖ := norm_sum_le _ _
    _ = ∑ j ∈ S.erase j₀, ‖c j‖ * a := Finset.sum_congr rfl fun j hj ↦ by
        rw [norm_mul, hΦ.norm_inner_frameCol_of_ne (Finset.ne_of_mem_erase hj).symm]

/-- For any `(b, a)`-equiangular matrix `Φ` with `0 < a` and any linearly dependent column
subfamily `S`, `1 + b / a ≤ (S.card : ℝ)`. -/
theorem IsEquiangular.one_add_div_le_card_of_dependent [Fintype I] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (hΦ : IsEquiangular Φ b a) (ha : 0 < a) {S : Finset J}
    (hSdep : IsLinearlyDependentSubfamily Φ S) :
    1 + b / a ≤ (S.card : ℝ) := by
  classical
  obtain ⟨c, ⟨j₁, hj₁, hcj₁⟩, hsum⟩ := isLinearlyDependentSubfamily_iff_exists_sum_eq_zero.mp hSdep
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S (fun j ↦ ‖c j‖) hSdep.nonempty
  have hnorm_pos : 0 < ‖c j₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hcj₁) (hmax j₁ hj₁)
  have hle : ‖c j₀‖ * b ≤ ((S.card : ℝ) - 1) * ‖c j₀‖ * a := by
    calc ‖c j₀‖ * b ≤ ∑ j ∈ S.erase j₀, ‖c j‖ * a := norm_diag_le_sum_off hΦ j₀ hj₀ hsum
      _ ≤ ∑ _j ∈ S.erase j₀, ‖c j₀‖ * a := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (hmax j (Finset.erase_subset _ _ hj)) ha.le
      _ = ((S.card : ℝ) - 1) * ‖c j₀‖ * a := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hj₀, nsmul_eq_mul,
            Nat.cast_sub hSdep.card_pos, Nat.cast_one]
          ring
  have hba : b / a ≤ (S.card : ℝ) - 1 := by
    rw [div_le_iff₀ ha]
    exact le_of_mul_le_mul_left (by linarith) hnorm_pos
  linarith

/-- **Welch–spark bound for equiangular matrices**: if `Φ` is `(b, a)`-equiangular with `0 < a`
and `Fintype.card I < Fintype.card J`, then `1 + b / a ≤ (sparkNat Φ : ℝ)`. -/
theorem IsEquiangular.one_add_div_le_sparkNat [Fintype I] [Fintype J] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (hΦ : IsEquiangular Φ b a) (ha : 0 < a) (hcard : Fintype.card I < Fintype.card J) :
    1 + b / a ≤ (sparkNat Φ : ℝ) := by
  obtain ⟨S, hScard, hSdep⟩ := exists_isLinearlyDependentSubfamily_card_eq_sparkNat Φ hcard
  exact hScard ▸ hΦ.one_add_div_le_card_of_dependent ha hSdep

/-- For an `(A, b, a)`-ETF `Φ` with `Fintype.card I < Fintype.card J`, `0 < a` and
`b / a = √((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) /
  ((Fintype.card J : ℝ) - Fintype.card I))`. -/
theorem IsETF.div_coherence_eq_sqrt [Fintype I] [DecidableEq I] [Fintype J] {Φ : Matrix I J 𝕜}
    {A b a : ℝ} (hΦ : IsETF Φ A b a) (hcard : Fintype.card I < Fintype.card J) :
    0 < a ∧ b / a = √((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) /
      ((Fintype.card J : ℝ) - Fintype.card I)) := by
  have : Nonempty I := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : (Fintype.card I : ℝ) * A = 0 := by simp [Fintype.card_eq_zero]
    rw [hΦ.card_mul_bound_eq_card_mul_sq_norm] at h0
    have hJn : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [mul_pos hJn hΦ.2.sq_norm_pos]
  have ha : 0 < a := hΦ.2.coherence_pos_of_card_lt hcard
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hJ : 1 < Fintype.card J := lt_of_le_of_lt (Nat.succ_le_of_lt Fintype.card_pos) hcard
  have hnd : (0 : ℝ) < (Fintype.card J : ℝ) - Fintype.card I := by
    have : (Fintype.card I : ℝ) < Fintype.card J := by exact_mod_cast hcard
    linarith
  have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card J := by exact_mod_cast hJ
    linarith
  have hsq := hΦ.coherence_sq_eq hJ
  have hba_sq : (b / a) ^ 2 =
      (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) /
        ((Fintype.card J : ℝ) - Fintype.card I) := by
    have h1 := (eq_div_iff (mul_pos hd hn1).ne').mp hsq
    rw [div_pow, div_eq_div_iff (pow_pos ha 2).ne' hnd.ne']
    calc b ^ 2 * ((Fintype.card J : ℝ) - Fintype.card I)
        = a ^ 2 * ((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1)) := h1.symm
      _ = (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) * a ^ 2 := mul_comm _ _
  refine ⟨ha, ?_⟩
  rw [← hba_sq, Real.sqrt_sq (div_pos hΦ.2.sq_norm_pos ha).le]

/-- **Welch–spark bound for ETFs**: if `Φ` is an `(A, b, a)`-ETF with
`Fintype.card I < Fintype.card J`, then
`1 + √(card I * (card J - 1) / (card J - card I)) ≤ sparkNat Φ`. -/
theorem IsETF.one_add_sqrt_le_sparkNat [Fintype I] [DecidableEq I] [Fintype J] {Φ : Matrix I J 𝕜}
    {A b a : ℝ} (hΦ : IsETF Φ A b a) (hcard : Fintype.card I < Fintype.card J) :
    1 + √((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) /
        ((Fintype.card J : ℝ) - Fintype.card I)) ≤ (sparkNat Φ : ℝ) := by
  obtain ⟨ha, hsqrt⟩ := hΦ.div_coherence_eq_sqrt hcard
  rw [← hsqrt]
  exact hΦ.2.one_add_div_le_sparkNat ha hcard

end WelchSpark

/-! ### `[Nontrivial]` full-spark witnesses -/

section FullSparkWitnesses

/-- `[Nontrivial]` positive witness of a full-spark matrix. -/
theorem exists_nontrivial_isFullSpark :
    ∃ Φ : Matrix (Fin 2) (Option (Fin 2)) ℝ, IsFullSpark Φ :=
  ⟨stdBasisAllOnesMatrix (Fin 2) ℝ, isFullSpark_stdBasisAllOnesMatrix (Fin 2) ℝ⟩

/-- `[Nontrivial]` negative witness of a non-full-spark matrix with full row rank. -/
theorem exists_nontrivial_not_isFullSpark :
    ∃ Φ : Matrix (Fin 2) (Option (Fin 2)) ℝ, ¬ IsFullSpark Φ :=
  ⟨stdBasisDupMatrix (Fin 2) ℝ 0,
    not_isFullSpark_stdBasisDupMatrix (Fin 2) ℝ 0 (by rw [Fintype.card_fin])⟩

end FullSparkWitnesses

end Matrix
