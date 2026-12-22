module

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism

import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Hilbert Essential-Norm Identities and Calkin Simplicity

Building on the canonical compact two-sided ideal `ContinuousLinearMap.compactTwoSidedIdeal`, the
Calkin algebra `ContinuousLinearMap.CalkinAlgebra`, the essential norm
`ContinuousLinearMap.essentialNorm`, and Atkinson's theorem from
`PaperLib.Analysis.Fredholm.CalkinAlgebra`, this module establishes:

1. Rectangular positivity and `⨅`-form approximation-number characterizations of the essential norm,
   together with the real-and-complex Hilbert-space `C⋆`-identities
   `‖T† ∘L T‖_ess = ‖T ∘L T†‖_ess = ‖T‖_ess ^ 2`.
2. Calkin's ideal classification and simplicity theorem on infinite-dimensional separable Hilbert
   spaces over `ℝ` or `ℂ`: every nonzero two-sided ideal of `H →L[𝕜] H` contains all bounded
   finite-rank operators, every proper two-sided ideal is contained in `compactTwoSidedIdeal 𝕜 H`,
   `compactTwoSidedIdeal 𝕜 H` is both the unique maximal two-sided ideal and the unique proper
   nonzero norm-closed two-sided ideal of `H →L[𝕜] H`, and `CalkinAlgebra 𝕜 H` is a simple ring.

## Main declarations

* `ContinuousLinearMap.essentialNorm_pos_iff`,
  `ContinuousLinearMap.essentialNorm_eq_iInf_singularValue`,
  `ContinuousLinearMap.essentialNorm_comp_adjoint_self`,
  `ContinuousLinearMap.essentialNorm_comp_self_adjoint`: positivity characterization,
  indexed-infimum approximation-number formula, and real/complex Hilbert-space `C⋆`-identities for
  the essential norm.
* `ContinuousLinearMap.rankOne_mem_of_ne_bot`,
  `ContinuousLinearMap.mem_of_hasFiniteRange_of_ne_bot`,
  `ContinuousLinearMap.compactTwoSidedIdeal_le_of_isClosed_of_ne_bot`,
  `ContinuousLinearMap.exists_comp_eq_id_of_not_isCompactOperator`,
  `ContinuousLinearMap.eq_top_of_not_isCompactOperator_mem`,
  `ContinuousLinearMap.le_compactTwoSidedIdeal_of_ne_top`,
  `ContinuousLinearMap.isMaximal_compactTwoSidedIdeal`,
  `ContinuousLinearMap.isMaximal_iff_eq_compactTwoSidedIdeal`,
  `ContinuousLinearMap.ne_bot_and_ne_top_and_isClosed_iff_eq_compactTwoSidedIdeal`,
  `ContinuousLinearMap.isSimpleRing_calkinAlgebra`: Calkin's theorem classifying two-sided ideals
  of `H →L[𝕜] H` and establishing simplicity of `CalkinAlgebra 𝕜 H` on infinite-dimensional
  separable Hilbert spaces, with concrete witnesses on `ℓ²(ℕ, ℂ)`
  (`ContinuousLinearMap.instIsSimpleRingCalkinAlgebraL2NatComplex`,
  `ContinuousLinearMap.exists_mem_and_not_mem_compactTwoSidedIdeal_l2_nat_complex`).
-/

public section

open Filter
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### 1. Essential-norm positivity, singular-value infimum, and Hilbert `C⋆`-identities -/

section EssentialNormBanach

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Into a Banach space `F`, positivity of the essential norm characterizes non-compact
operators. -/
theorem essentialNorm_pos_iff {T : E →L[𝕜] F} :
    0 < T.essentialNorm ↔ ¬ IsCompactOperator T := by
  rw [lt_iff_le_and_ne, and_iff_right T.essentialNorm_nonneg, ne_comm, Ne,
    essentialNorm_eq_zero_iff]

end EssentialNormBanach

section InnerProductSingularValue

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Singular-value infimum formula for the essential norm**: when the target `F` is an inner
product space over `ℝ` or `ℂ` and `T : E →L[𝕜] F`, `‖T‖_ess = ⨅ n : ℕ, (T.singularValue n : ℝ)`. -/
theorem essentialNorm_eq_iInf_singularValue (T : E →L[𝕜] F) :
    T.essentialNorm = ⨅ n : ℕ, (T.singularValue n : ℝ) := by
  rw [essentialNorm_eq_sInf_singularValue, sInf_range]

end InnerProductSingularValue

section HilbertSingularValue

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma sq_singularValue_le_singularValue_comp_adjoint_self (T : H →L[𝕜] H) (n : ℕ) :
    T.singularValue n ^ 2 ≤ (T† ∘L T).singularValue n := by
  rw [← NNReal.coe_le_coe, NNReal.coe_pow]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases le_or_gt r 0 with hr0 | hr0
  · exact hr0.trans (NNReal.coe_nonneg _)
  have hr_sqrt : Real.sqrt r < (T.singularValue n : ℝ) :=
    (Real.sqrt_lt hr0.le (NNReal.coe_nonneg _)).mpr hr
  obtain ⟨s, hrs, v, hv, hs⟩ := TauCeti.hasMinMaxLowerBound_iff.mp
    (TauCeti.HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜) (E := H) (F := H)) T n
      (Real.sqrt_nonneg r) hr_sqrt
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg r).trans hrs.le
  have hrs2 : r ≤ s ^ 2 := by
    calc r = Real.sqrt r ^ 2 := (Real.sq_sqrt hr0.le).symm
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg r) hrs.le 2
  refine hrs2.trans (le_singularValue_of_linearIndependent _ hv fun x hx ↦ ?_)
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsq : s ^ 2 * ‖x‖ ^ 2 ≤ ‖(T† ∘L T) x‖ * ‖x‖ := by
    calc s ^ 2 * ‖x‖ ^ 2 = (s * ‖x‖) ^ 2 := by ring
      _ ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hs x hx) 2
      _ = ‖⟪T x, T x⟫_𝕜‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      _ = ‖⟪x, (T† ∘L T) x⟫_𝕜‖ := by rw [comp_apply, adjoint_inner_right]
      _ ≤ ‖x‖ * ‖(T† ∘L T) x‖ := norm_inner_le_norm _ _
      _ = ‖(T† ∘L T) x‖ * ‖x‖ := mul_comm _ _
  exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) hxpos

/-- **`C⋆`-identity for the essential norm** on any Hilbert space `H` over `ℝ` or `ℂ`:
`‖T† ∘L T‖_ess = ‖T‖_ess ^ 2`. -/
@[simp]
theorem essentialNorm_comp_adjoint_self (T : H →L[𝕜] H) :
    (T† ∘L T).essentialNorm = T.essentialNorm ^ 2 := by
  refine le_antisymm
    ((essentialNorm_comp_le_mul (T†) T).trans_eq (by rw [essentialNorm_adjoint, sq])) ?_
  refine le_of_tendsto_of_tendsto ((tendsto_singularValue_essentialNorm T).pow 2)
    (tendsto_singularValue_essentialNorm (T† ∘L T)) (Eventually.of_forall fun n ↦ ?_)
  exact_mod_cast sq_singularValue_le_singularValue_comp_adjoint_self T n

/-- **`C⋆`-identity for the essential norm** (dual order) on any Hilbert space `H` over `ℝ` or `ℂ`:
`‖T ∘L T†‖_ess = ‖T‖_ess ^ 2`. -/
@[simp]
theorem essentialNorm_comp_self_adjoint (T : H →L[𝕜] H) :
    (T ∘L T†).essentialNorm = T.essentialNorm ^ 2 := by
  simpa only [adjoint_adjoint, essentialNorm_adjoint] using essentialNorm_comp_adjoint_self (T†)

end HilbertSingularValue

/-! ### 2. Calkin's ideal classification and simplicity of the Calkin algebra -/

section CalkinRankOne

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every nonzero two-sided ideal `I` of `H →L[𝕜] H` contains every rank-one operator
`InnerProductSpace.rankOne 𝕜 v u`. -/
theorem rankOne_mem_of_ne_bot {I : TwoSidedIdeal (H →L[𝕜] H)} (hI : I ≠ ⊥) (v u : H) :
    InnerProductSpace.rankOne 𝕜 v u ∈ I := by
  obtain ⟨A, hAI, hA0⟩ : ∃ A ∈ I, A ≠ 0 := by
    by_contra! h
    exact hI (eq_bot_iff.mpr fun A hA ↦ (TwoSidedIdeal.mem_bot _).mpr (h A hA))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, A x₀ ≠ 0 := by
    by_contra! h
    exact hA0 (ContinuousLinearMap.ext h)
  have hfac : TauCeti.rankOneDivNormSq 𝕜 v (A x₀) * A *
      InnerProductSpace.rankOne 𝕜 x₀ u = InnerProductSpace.rankOne 𝕜 v u := by
    ext z
    simp only [mul_def, comp_apply, InnerProductSpace.rankOne_apply, map_smul,
      TauCeti.rankOneDivNormSq_apply_self v hx₀]
  rw [← hfac]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hAI)

end CalkinRankOne

section CalkinFiniteRank

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Calkin's theorem (finite-rank minimum)**: on any Hilbert space `H` over `ℝ` or `ℂ`, every
nonzero two-sided ideal `I : TwoSidedIdeal (H →L[𝕜] H)` contains every bounded finite-rank operator
on `H`. -/
theorem mem_of_hasFiniteRange_of_ne_bot {I : TwoSidedIdeal (H →L[𝕜] H)} (hI : I ≠ ⊥)
    {F : H →L[𝕜] H} (hF : (F : H →ₗ[𝕜] H).HasFiniteRange) : F ∈ I := by
  let W : Submodule 𝕜 H := LinearMap.range (F : H →ₗ[𝕜] H)
  have : FiniteDimensional 𝕜 W := .of_fg hF
  let b := stdOrthonormalBasis 𝕜 W
  have hsum : F = ∑ i, InnerProductSpace.rankOne 𝕜 (b i : H) ((F†) (b i : H)) := by
    ext x
    have hval := congrArg Subtype.val (b.sum_repr ⟨F x, ⟨x, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
      OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] at hval
    rw [← hval, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [InnerProductSpace.rankOne_apply, adjoint_inner_left]
  rw [hsum]
  exact sum_mem fun i _ ↦ rankOne_mem_of_ne_bot hI _ _

/-- **Calkin's theorem, closed-ideal minimum**: on any Hilbert space `H` over `ℝ` or `ℂ`, every
nonzero norm-closed two-sided ideal `I : TwoSidedIdeal (H →L[𝕜] H)` contains
`compactTwoSidedIdeal 𝕜 H`. -/
theorem compactTwoSidedIdeal_le_of_isClosed_of_ne_bot {I : TwoSidedIdeal (H →L[𝕜] H)}
    (hI : I ≠ ⊥) (hcl : IsClosed (I : Set (H →L[𝕜] H))) :
    compactTwoSidedIdeal 𝕜 H ≤ I := by
  intro K hK
  obtain ⟨R, hR, hRK⟩ := tendsto_singularValue_nhds_zero_iff.mp
    (mem_compactTwoSidedIdeal_iff.mp hK).tendsto_singularValue
  refine hcl.mem_of_tendsto hRK (Eventually.of_forall fun n ↦ ?_)
  have hfin : Module.Finite 𝕜 (LinearMap.range (R n : H →ₗ[𝕜] H)) :=
    Module.rank_lt_aleph0_iff.mp ((hR n).trans_lt Cardinal.natCast_lt_aleph0)
  exact mem_of_hasFiniteRange_of_ne_bot hI (Module.Finite.iff_fg.mp hfin)

end CalkinFiniteRank

section CalkinSimplicity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma nonempty_hilbertBasis_nat [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) : Nonempty (HilbertBasis ℕ 𝕜 H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  have hw_count : Countable w := by
    have hdisj : Pairwise fun i j : w ↦
        Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2)) := by
      intro i j hij
      apply Metric.ball_disjoint_ball
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq 𝕜, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
        simp; norm_num
      rw [dist_eq_norm]; nlinarith [norm_nonneg (b i - b j)]
    exact Pairwise.countable_of_isOpen_disjoint hdisj (fun _ ↦ Metric.isOpen_ball)
      (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  have hw_inf : Infinite w := not_finite_iff_infinite.mp fun hfin ↦ hinf <| by
    let _ : Fintype w := Fintype.ofFinite w
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ w) := nonempty_equiv_of_countable
  have hv : Orthonormal 𝕜 (b ∘ σ) := b.orthonormal.comp σ σ.injective
  have hrange : Set.range (b ∘ σ) = Set.range b := by
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
  exact ⟨HilbertBasis.mk hv (by rw [hrange, b.dense_span])⟩

private lemma exists_orthonormal_pairwise_apply {T : H →L[𝕜] H} {η : ℝ} (hη : 0 < η)
    (ha : ∀ n : ℕ, η < (T.singularValue n : ℝ)) :
    ∃ e : ℕ → H, Orthonormal 𝕜 e ∧ (Pairwise fun i j ↦ ⟪T (e i), T (e j)⟫_𝕜 = 0) ∧
      ∀ n, η < ‖T (e n)‖ := by
  have hstep : ∀ (k : ℕ) (f : Fin k → H),
      ∃ v : H, ‖v‖ = 1 ∧ η < ‖T v‖ ∧ (∀ j : Fin k, ⟪f j, v⟫_𝕜 = 0) ∧
        (∀ j : Fin k, ⟪T (f j), T v⟫_𝕜 = 0) := by
    intro k f
    let w : Fin k ⊕ Fin k → H := Sum.elim f (fun j ↦ (T†) (T (f j)))
    let U : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range w)
    have hUrank : Module.rank 𝕜 U ≤ (2 * k : ℕ) := by
      have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
      rw [← Module.finrank_eq_rank]
      exact Nat.cast_le.mpr ((finrank_range_le_card w).trans_eq (by simp [two_mul]))
    have hlt : η < ‖T ∘L Uᗮ.subtypeL‖ := (ha (2 * k)).trans_le
      (by exact_mod_cast T.singularValue_le_nnnorm_comp_orthogonal hUrank)
    obtain ⟨u, hu_lt⟩ := (T ∘L Uᗮ.subtypeL).exists_mul_lt_of_lt_opNorm hη.le hlt
    have hu_ne : (u : H) ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 := Subtype.ext h0
      simp only [hu0, map_zero, norm_zero, mul_zero, lt_self_iff_false] at hu_lt
    have hunorm_pos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr hu_ne
    let v : H := ((‖(u : H)‖⁻¹ : ℝ) : 𝕜) • (u : H)
    have hvU : v ∈ Uᗮ := Uᗮ.smul_mem _ u.property
    refine ⟨v, ?_, ?_, fun j ↦ (Submodule.mem_orthogonal U v).mp hvU (f j)
      (Submodule.subset_span ⟨Sum.inl j, rfl⟩), fun j ↦ ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hunorm_pos.ne']
    · simp only [v, map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_eq_div,
        lt_div_iff₀ hunorm_pos]
      simpa using hu_lt
    · rw [← adjoint_inner_left]
      exact (Submodule.mem_orthogonal U v).mp hvU ((T†) (T (f j)))
        (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  choose next hnext using hstep
  let seq : (k : ℕ) → Fin k → H := Nat.rec Fin.elim0 (fun k f ↦ Fin.snoc f (next k f))
  have hseq_mono : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m), seq n (Fin.castLE hmn i) = seq m i := by
    intro m n hmn
    induction hmn with
    | refl => intro _; rfl
    | @step _ hml ih => intro i; exact (Fin.snoc_castSucc _ _ (Fin.castLE hml i)).trans (ih i)
  let e : ℕ → H := fun k ↦ next k (seq k)
  have he_eq : ∀ {k n : ℕ} (hkn : k < n), seq n ⟨k, hkn⟩ = e k := fun {k n} hkn ↦
    (hseq_mono hkn (Fin.last k)).trans (Fin.snoc_last _ _)
  refine ⟨e, ⟨fun k ↦ (hnext k (seq k)).1, fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_,
    fun k ↦ (hnext k (seq k)).2.1⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := (hnext j (seq j)).2.2.1 ⟨i, hlt⟩; rwa [he_eq hlt] at this
    · exact False.elim (hij rfl)
    · have := (hnext i (seq i)).2.2.1 ⟨j, hgt⟩
      rw [he_eq hgt] at this; rw [← inner_conj_symm, this, map_zero]
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := (hnext j (seq j)).2.2.2 ⟨i, hlt⟩; rwa [he_eq hlt] at this
    · exact False.elim (hij rfl)
    · have := (hnext i (seq i)).2.2.2 ⟨j, hgt⟩
      rw [he_eq hgt] at this; rw [← inner_conj_symm, this, map_zero]

private lemma exists_comp_eq_id_of_orthonormal (b : HilbertBasis ℕ 𝕜 H) {e : ℕ → H}
    (he : Orthonormal 𝕜 e) {T : H →L[𝕜] H} {η : ℝ} (hη : 0 < η)
    (hTe_orth : Pairwise fun i j ↦ ⟪T (e i), T (e j)⟫_𝕜 = 0)
    (hTe_gt : ∀ k : ℕ, η < ‖T (e k)‖) :
    ∃ U V : H →L[𝕜] H, U ∘L T ∘L V = ContinuousLinearMap.id 𝕜 H := by
  have hTe_pos : ∀ k : ℕ, 0 < ‖T (e k)‖ := fun k ↦ hη.trans (hTe_gt k)
  let f : ℕ → H := fun k ↦ ((‖T (e k)‖⁻¹ : ℝ) : 𝕜) • T (e k)
  have hf : Orthonormal 𝕜 f := ⟨fun k ↦ by
      rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ (hTe_pos k).ne'],
    fun _ _ hij ↦ by simp only [f, inner_smul_left, inner_smul_right, hTe_orth hij, mul_zero]⟩
  have he_fam := he.orthogonalFamily
  have hf_fam := hf.orthogonalFamily
  let Je : ℓ²(ℕ, 𝕜) →L[𝕜] H := he_fam.linearIsometry.toContinuousLinearMap
  let Jf : ℓ²(ℕ, 𝕜) →L[𝕜] H := hf_fam.linearIsometry.toContinuousLinearMap
  let d : ℓ^∞(ℕ, 𝕜) := ⟨fun k ↦ ((‖T (e k)‖⁻¹ : ℝ) : 𝕜),
    memℓp_infty ⟨η⁻¹, by
      rintro _ ⟨k, rfl⟩; dsimp only
      rw [RCLike.norm_ofReal, abs_inv, abs_norm]
      exact inv_anti₀ hη (hTe_gt k).le⟩⟩
  let V : H →L[𝕜] H := Je ∘L b.repr.toLinearIsometry.toContinuousLinearMap
  let U : H →L[𝕜] H := b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    lp.diagonalCLM (p := 2) d ∘L (Jf†)
  refine ⟨U, V, ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_⟩
  rintro _ ⟨k, rfl⟩
  have hVb : V (b k) = e k := by
    simp only [V, Je, comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, b.repr_self,
      he_fam.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]
  have hJf_adj : (Jf†) (T (e k)) = lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k ((‖T (e k)‖ : ℝ) : 𝕜) := by
    refine lp.ext (funext fun j ↦ ?_)
    have h1 := lp.inner_single_left (𝕜 := 𝕜) (G := fun _ : ℕ ↦ 𝕜) j (1 : 𝕜) ((Jf†) (T (e k)))
    rw [RCLike.inner_apply, map_one, mul_one] at h1
    rw [← h1, adjoint_inner_right]
    have hJfj : Jf (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 j (1 : 𝕜)) = f j := by
      simp only [Jf, LinearIsometry.coe_toContinuousLinearMap,
        hf_fam.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]
    rw [hJfj]
    by_cases hjk : j = k
    · subst hjk
      simp only [f, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
        lp.single_apply_self]
      have hne : ((‖T (e j)‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (hTe_pos j).ne'
      push_cast; field_simp [hne]
    · simp only [f, inner_smul_left, hTe_orth hjk, mul_zero,
        lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 2 k _ hjk]
  simp only [U, comp_apply, id_apply, hVb, hJf_adj, lp.diagonalCLM_single]
  have hd_mul : d k * ((‖T (e k)‖ : ℝ) : 𝕜) = 1 := by
    change ((‖T (e k)‖⁻¹ : ℝ) : 𝕜) * ((‖T (e k)‖ : ℝ) : 𝕜) = 1
    rw [← RCLike.ofReal_mul, inv_mul_cancel₀ (hTe_pos k).ne', RCLike.ofReal_one]
  rw [hd_mul, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    b.repr_symm_single]

/-- **Factorization of the identity through any non-compact operator**: on an infinite-dimensional
separable Hilbert space `H` over `ℝ` or `ℂ`, every non-compact operator `T : H →L[𝕜] H` admits
bounded operators `U, V : H →L[𝕜] H` such that `U ∘L T ∘L V = ContinuousLinearMap.id 𝕜 H`. -/
theorem exists_comp_eq_id_of_not_isCompactOperator [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →L[𝕜] H} (hT : ¬ IsCompactOperator T) :
    ∃ U V : H →L[𝕜] H, U ∘L T ∘L V = ContinuousLinearMap.id 𝕜 H := by
  have hpos : 0 < T.essentialNorm := essentialNorm_pos_iff.mpr hT
  have hη : 0 < T.essentialNorm / 2 := half_pos hpos
  obtain ⟨b⟩ := nonempty_hilbertBasis_nat (𝕜 := 𝕜) hinf
  obtain ⟨e, he, hTe_orth, hTe_gt⟩ := exists_orthonormal_pairwise_apply hη fun n ↦
    (half_lt_self hpos).trans_le (T.essentialNorm_le_singularValue n)
  exact exists_comp_eq_id_of_orthonormal b he hη hTe_orth hTe_gt

/-- **Calkin's theorem (non-compact generation)**: on an infinite-dimensional separable Hilbert
space `H` over `ℝ` or `ℂ`, if a two-sided ideal `I : TwoSidedIdeal (H →L[𝕜] H)` (not assumed
norm-closed) contains any non-compact operator `T`, then `I = ⊤`. -/
theorem eq_top_of_not_isCompactOperator_mem [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) {I : TwoSidedIdeal (H →L[𝕜] H)} {T : H →L[𝕜] H}
    (hTI : T ∈ I) (hT : ¬ IsCompactOperator T) : I = ⊤ := by
  obtain ⟨U, V, hUV⟩ := exists_comp_eq_id_of_not_isCompactOperator hinf hT
  rw [← I.one_mem_iff, one_def, ← hUV, ← mul_def, ← mul_def]
  exact I.mul_mem_right _ V (I.mul_mem_left U T hTI)

/-- Every proper two-sided ideal of `H →L[𝕜] H` on an infinite-dimensional separable Hilbert space
is contained in `compactTwoSidedIdeal 𝕜 H` (without assuming closedness). -/
theorem le_compactTwoSidedIdeal_of_ne_top [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) {I : TwoSidedIdeal (H →L[𝕜] H)} (hI : I ≠ ⊤) :
    I ≤ compactTwoSidedIdeal 𝕜 H := fun T hTI ↦
  mem_compactTwoSidedIdeal_iff.mpr (by_contra fun hnc ↦
    hI (eq_top_of_not_isCompactOperator_mem hinf (T := T) hTI hnc))

/-- **Calkin's theorem (maximality)**: on an infinite-dimensional separable Hilbert space `H` over
`ℝ` or `ℂ`, `compactTwoSidedIdeal 𝕜 H` is a maximal two-sided ideal of `H →L[𝕜] H`. -/
theorem isMaximal_compactTwoSidedIdeal [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) : (compactTwoSidedIdeal 𝕜 H).IsMaximal :=
  TwoSidedIdeal.isMaximal_iff.mpr ⟨compactTwoSidedIdeal_ne_top_iff.mpr hinf, fun J hJ ↦
    by_contra fun hJtop ↦ hJ.not_ge (le_compactTwoSidedIdeal_of_ne_top hinf (I := J) hJtop)⟩

/-- **Calkin's theorem (unique maximal two-sided ideal)**: on an infinite-dimensional separable
Hilbert space `H` over `ℝ` or `ℂ`, `compactTwoSidedIdeal 𝕜 H` is the unique maximal two-sided ideal
of `H →L[𝕜] H`. -/
theorem isMaximal_iff_eq_compactTwoSidedIdeal [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) {M : TwoSidedIdeal (H →L[𝕜] H)} :
    M.IsMaximal ↔ M = compactTwoSidedIdeal 𝕜 H :=
  ⟨fun hM ↦ hM.eq_of_le (compactTwoSidedIdeal_ne_top_iff.mpr hinf)
    (le_compactTwoSidedIdeal_of_ne_top hinf hM.ne_top),
    fun hEq ↦ hEq ▸ isMaximal_compactTwoSidedIdeal hinf⟩

/-- **Calkin's theorem (unique proper nonzero norm-closed two-sided ideal)**: on an
infinite-dimensional separable Hilbert space `H` over `ℝ` or `ℂ`, `compactTwoSidedIdeal 𝕜 H` is the
unique proper nonzero norm-closed two-sided ideal of `H →L[𝕜] H`. -/
theorem ne_bot_and_ne_top_and_isClosed_iff_eq_compactTwoSidedIdeal
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional 𝕜 H)
    {I : TwoSidedIdeal (H →L[𝕜] H)} :
    (I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsClosed (I : Set (H →L[𝕜] H))) ↔ I = compactTwoSidedIdeal 𝕜 H := by
  refine ⟨fun ⟨hbot, htop, hcl⟩ ↦ le_antisymm (le_compactTwoSidedIdeal_of_ne_top hinf htop)
    (compactTwoSidedIdeal_le_of_isClosed_of_ne_bot hbot hcl), ?_⟩
  rintro rfl
  refine ⟨fun hbot ↦ ?_, compactTwoSidedIdeal_ne_top_iff.mpr hinf, inferInstance⟩
  have : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hinf inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let R : H →L[𝕜] H := TauCeti.rankOneDivNormSq 𝕜 v v
  have hRfin : (R : H →ₗ[𝕜] H).HasFiniteRange := by
    have hrange : LinearMap.range (R : H →ₗ[𝕜] H) ≤ 𝕜 ∙ v := by
      rintro _ ⟨z, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_, (TauCeti.rankOneDivNormSq_apply v v z).symm⟩
    have : FiniteDimensional 𝕜 (LinearMap.range (R : H →ₗ[𝕜] H)) :=
      Submodule.finiteDimensional_of_le hrange
    exact Module.Finite.iff_fg.mp inferInstance
  have hRmem : R ∈ compactTwoSidedIdeal 𝕜 H :=
    mem_compactTwoSidedIdeal_iff.mpr hRfin.isCompactOperator
  rw [hbot, TwoSidedIdeal.mem_bot] at hRmem
  have hv0 := congrArg (fun T : H →L[𝕜] H ↦ T v) hRmem
  exact hv (by simpa [R, TauCeti.rankOneDivNormSq_apply_self v hv] using hv0)

/-- **Calkin's simplicity theorem**: for any infinite-dimensional separable Hilbert space `H` over
`ℝ` or `ℂ`, the Calkin algebra `CalkinAlgebra 𝕜 H` is a simple ring. -/
theorem isSimpleRing_calkinAlgebra [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) : IsSimpleRing (CalkinAlgebra 𝕜 H) :=
  TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp (isMaximal_compactTwoSidedIdeal hinf)

end CalkinSimplicity

section Witnesses

/-- Concrete `[Nontrivial]` simplicity witness: the complex Calkin `C⋆`-algebra
`CalkinAlgebra ℂ ℓ²(ℕ, ℂ)` is a simple ring (and hence nontrivial). -/
scoped instance instIsSimpleRingCalkinAlgebraL2NatComplex :
    IsSimpleRing (CalkinAlgebra ℂ ℓ²(ℕ, ℂ)) := by
  let _ : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℂ) := lp.separableSpace (by norm_num)
  exact isSimpleRing_calkinAlgebra (nontrivial_calkinAlgebra_iff.mp inferInstance)

/-- Concrete compact vs. non-compact separation witness on `ℓ²(ℕ, ℂ)`: there exist a nonzero
compact operator in `compactTwoSidedIdeal ℂ ℓ²(ℕ, ℂ)` (essential norm `0`) and a non-compact
operator outside `compactTwoSidedIdeal ℂ ℓ²(ℕ, ℂ)` (essential norm `1`). -/
theorem exists_mem_and_not_mem_compactTwoSidedIdeal_l2_nat_complex :
    ∃ K T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
      K ∈ compactTwoSidedIdeal ℂ ℓ²(ℕ, ℂ) ∧ K ≠ 0 ∧ K.essentialNorm = 0 ∧
      T ∉ compactTwoSidedIdeal ℂ ℓ²(ℕ, ℂ) ∧ T.essentialNorm = 1 := by
  obtain ⟨K, U, hK_ne, hK_cpt, hK_ess, -, hU_ess, -⟩ := exists_compact_and_unit_l2Complex
  exact ⟨K, U, mem_compactTwoSidedIdeal_iff.mpr hK_cpt, hK_ne, hK_ess,
    fun hU ↦ one_ne_zero (hU_ess.symm.trans
      (essentialNorm_eq_zero_of_isCompactOperator (mem_compactTwoSidedIdeal_iff.mp hU))),
    hU_ess⟩

end Witnesses

end ContinuousLinearMap

end
