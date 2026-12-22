/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Spectral Sequences of Compact Coercive Variational Forms

Let `V` and `H` be real Hilbert spaces, let `B : V →L[ℝ] V →L[ℝ] ℝ` be a symmetric coercive
continuous bilinear form on `V`, and let `J : V →L[ℝ] H` be a compact linear operator. The
variational eigenvalue problem asks for `λ > 0` and `u ∈ V` such that

`B u v = λ ⟪J u, J v⟫_ℝ` for all `v : V`.

Building on the `ℕ`-indexed monotone variational spectral sequence
`IsCoercive.exists_hilbertBasis_nat_monotone` from
`TauCeti.Analysis.InnerProductSpace.Variational.Spectrum`, this module establishes:

* **Unconditional range-closure spectral sequence**
  (`IsCoercive.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner`): dropping the
  dense-range assumption, restricting `J` to the topological closure `M` of its range yields the
  same positive nondecreasing divergent spectral sequence with an `ℕ`-indexed Hilbert basis of `M`
  whenever `M` is infinite-dimensional.
* **Algebraic one-sided bounded bilinear form bridge**
  (`LinearMap.abs_apply_le_of_oneSidedBound`, `LinearMap.mkContinuousOfOneSidedBound`,
  `IsCoercive.exists_hilbertBasis_nat_of_linear_oneSidedBound`): a bilinear form
  `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` satisfying the one-sided upper bound `B u v ≤ c₀ ‖u‖ ‖v‖` automatically
  satisfies `|B u v| ≤ c₀ ‖u‖ ‖v‖` (by negating `u`), bundling directly into a continuous bilinear
  form and yielding the variational spectral sequence for algebraic symmetric coercive forms.
* **Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℝ)`**
  (`IsCoercive.harmonicDiagOp`, `IsCoercive.shiftedHarmonicOp`): the harmonic diagonal operator
  `x ↦ (x n / (n + 1))` is compact, injective, contractive, and has dense range on the
  infinite-dimensional Hilbert space `ℓ²(ℕ, ℝ)`, providing an explicit non-vacuity witness;
  composing it with the unilateral right shift yields an injective, compact, contractive operator
  whose range fails to be dense and cannot contain any `ℕ`-indexed Hilbert basis of `ℓ²(ℕ, ℝ)`,
  demonstrating the sharpness of the dense-range hypothesis.

## Main declarations

* `IsCoercive.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner`: unconditional
  `ℕ`-indexed monotone divergent variational spectral sequence on the topological closure of the
  range of `J`.
* `LinearMap.abs_apply_le_of_oneSidedBound`, `LinearMap.mkContinuousOfOneSidedBound`,
  `IsCoercive.isCoercive_mkContinuousOfOneSidedBound`,
  `IsCoercive.exists_hilbertBasis_nat_of_linear_oneSidedBound`: one-sided upper bound upgrade to
  continuous bilinear forms and algebraic variational spectral sequence corollary.
* `IsCoercive.harmonicDiagOp`, `IsCoercive.isCompactOperator_harmonicDiagOp`,
  `IsCoercive.injective_harmonicDiagOp`, `IsCoercive.norm_harmonicDiagOp_le`,
  `IsCoercive.denseRange_harmonicDiagOp`, `IsCoercive.exists_hilbertBasis_nat_harmonicDiagOp`:
  positive non-vacuity witness on `ℓ²(ℕ, ℝ)`.
* `IsCoercive.unilateralRightShift`, `IsCoercive.shiftedHarmonicOp`,
  `IsCoercive.isCompactOperator_shiftedHarmonicOp`, `IsCoercive.injective_shiftedHarmonicOp`,
  `IsCoercive.norm_shiftedHarmonicOp_le`, `IsCoercive.not_denseRange_shiftedHarmonicOp`,
  `IsCoercive.not_exists_hilbertBasis_range_shiftedHarmonicOp`,
  `IsCoercive.shiftedHarmonicOp_sharpness_witness`: sharpness counterexample without dense range.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### Algebraic one-sided bounded bilinear forms -/

namespace LinearMap

section OneSidedBound

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- A real bilinear form bounded above by `c₀ ‖u‖ ‖v‖` is automatically bounded in absolute value
by `c₀ ‖u‖ ‖v‖`, by replacing `u` with `-u`. -/
theorem abs_apply_le_of_oneSidedBound (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {c₀ : ℝ}
    (hB : ∀ u v, B u v ≤ c₀ * ‖u‖ * ‖v‖) (u : E) (v : F) :
    |B u v| ≤ c₀ * ‖u‖ * ‖v‖ := by
  refine abs_le.mpr ⟨?_, hB u v⟩
  have hneg := hB (-u) v
  rw [map_neg, LinearMap.neg_apply, norm_neg] at hneg
  linarith

/-- Bundle an algebraic real bilinear form `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` satisfying the one-sided upper
bound `B u v ≤ c₀ ‖u‖ ‖v‖` into a continuous bilinear map `E →L[ℝ] F →L[ℝ] ℝ`. -/
def mkContinuousOfOneSidedBound (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (c₀ : ℝ)
    (hB : ∀ u v, B u v ≤ c₀ * ‖u‖ * ‖v‖) : E →L[ℝ] F →L[ℝ] ℝ :=
  B.mkContinuous₂ c₀ fun u v ↦ by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_of_oneSidedBound B hB u v

theorem mkContinuousOfOneSidedBound_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (c₀ : ℝ)
    (hB : ∀ u v, B u v ≤ c₀ * ‖u‖ * ‖v‖) :
    B.mkContinuousOfOneSidedBound c₀ hB =
      B.mkContinuous₂ c₀ (fun u v ↦ by
        rw [Real.norm_eq_abs]
        exact abs_apply_le_of_oneSidedBound B hB u v) :=
  rfl

@[simp, grind =]
theorem mkContinuousOfOneSidedBound_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (c₀ : ℝ)
    (hB : ∀ u v, B u v ≤ c₀ * ‖u‖ * ‖v‖) (u : E) (v : F) :
    B.mkContinuousOfOneSidedBound c₀ hB u v = B u v :=
  rfl

/-- Operator norm bound for a bilinear form constructed from a nonnegative one-sided upper bound. -/
theorem mkContinuousOfOneSidedBound_norm_le (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hB : ∀ u v, B u v ≤ c₀ * ‖u‖ * ‖v‖) :
    ‖B.mkContinuousOfOneSidedBound c₀ hB‖ ≤ c₀ :=
  B.mkContinuous₂_norm_le hc₀ fun u v ↦ by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_of_oneSidedBound B hB u v

end OneSidedBound

end LinearMap

namespace IsCoercive

/-! ### Coercivity of one-sided bounded bilinear forms -/

section AlgebraicCoercive

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A real bilinear form with a one-sided upper bound and quadratic lower bound `γ₀ ‖u‖² ≤ B u u`
(`0 < γ₀`) yields a coercive continuous bilinear form. -/
theorem isCoercive_mkContinuousOfOneSidedBound (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c₀ γ₀ : ℝ}
    (hbound : ∀ u v : V, B u v ≤ c₀ * ‖u‖ * ‖v‖) (hγ₀ : 0 < γ₀)
    (hcoerc : ∀ u : V, γ₀ * ‖u‖ ^ 2 ≤ B u u) :
    IsCoercive (B.mkContinuousOfOneSidedBound c₀ hbound) :=
  ⟨γ₀, hγ₀, fun u ↦ by simpa [sq, mul_assoc] using hcoerc u⟩

end AlgebraicCoercive

/-! ### Range-closure and one-sided bounded `ℕ`-indexed spectral sequences -/

section SpectralSequence

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- **Unconditional range-closure variational spectral sequence.** Without assuming that `J` has
dense range in `H`, let `M` be the topological closure of the range of `J`. Whenever `M` is
infinite-dimensional, the variational eigenvalues of a symmetric coercive form `B` along compact `J`
form a positive nondecreasing sequence `0 < eigval 0 ≤ eigval 1 ≤ ⋯ → ∞` with eigenfunctions
`eigvec : ℕ → V` whose `J`-images form an `ℕ`-indexed Hilbert basis of `M`. -/
theorem exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner (hB : IsCoercive B)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) (hsymm : ∀ u v : V, B u v = B v u)
    (hinf : ¬ FiniteDimensional ℝ (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure) :
    ∃ (basis : HilbertBasis ℕ ℝ (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure)
      (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = (basis n : H)) ∧
      ∀ (n : ℕ) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ := by
  let M : Submodule ℝ H := (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure
  have hMclosed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hMclosed.completeSpace_coe
  let J_M : V →L[ℝ] M :=
    J.codRestrict M fun v ↦
      Submodule.le_topologicalClosure (LinearMap.range (J : V →ₗ[ℝ] H)) ⟨v, rfl⟩
  have hJM_compact : IsCompactOperator J_M :=
    hJ.codRestrict
      (fun v ↦ Submodule.le_topologicalClosure (LinearMap.range (J : V →ₗ[ℝ] H)) ⟨v, rfl⟩)
      hMclosed
  have hJM_dense : DenseRange J_M := by
    intro ⟨y, hy⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have himg : ((↑) : M → H) '' Set.range J_M = (LinearMap.range (J : V →ₗ[ℝ] H) : Set H) := by
      ext z
      simp [J_M]
    change y ∈ closure (((↑) : M → H) '' Set.range J_M)
    rw [himg]
    exact hy
  obtain ⟨basis, eigval, eigvec, hmono, htend, hpos, hJeq, heig, -, -⟩ :=
    hB.exists_hilbertBasis_nat_monotone hJM_compact hJM_dense hsymm hinf
  refine ⟨basis, eigval, eigvec, hpos, hmono, htend, fun n ↦ ?_, fun n v ↦ ?_⟩
  · exact congrArg Subtype.val (hJeq n)
  · simpa [J_M, Submodule.coe_inner] using heig n v

/-- **Algebraic one-sided bounded variational spectral sequence.** For an algebraic symmetric
bilinear form `B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` satisfying a one-sided upper bound `B u v ≤ c₀ ‖u‖ ‖v‖` and
coercivity `γ₀ ‖u‖² ≤ B u u` (`0 < γ₀`), together with a compact dense-range operator
`J : V →L[ℝ] H` into an infinite-dimensional real Hilbert space `H`, there exist an `ℕ`-indexed
Hilbert basis of `H` and a positive nondecreasing divergent sequence of variational eigenvalues
and eigenfunctions. -/
theorem exists_hilbertBasis_nat_of_linear_oneSidedBound (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c₀ γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hbound : ∀ u v : V, B u v ≤ c₀ * ‖u‖ * ‖v‖)
    (hcoerc : ∀ u : V, γ₀ * ‖u‖ ^ 2 ≤ B u u) (hsymm : ∀ u v : V, B u v = B v u)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = basis n) ∧
      ∀ (n : ℕ) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ := by
  have hB : IsCoercive (B.mkContinuousOfOneSidedBound c₀ hbound) :=
    isCoercive_mkContinuousOfOneSidedBound B hbound hγ₀ hcoerc
  obtain ⟨basis, eigval, eigvec, hmono, htend, hpos, hJeq, heig, -, -⟩ :=
    hB.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig⟩

end SpectralSequence

/-! ### Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

/-- The harmonic diagonal operator `x ↦ (n ↦ x n / (n + 1))` on `ℓ²(ℕ, ℝ)`. -/
def harmonicDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2)
    ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

@[simp, grind =]
theorem harmonicDiagOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicDiagOp x n = x n / ((n : ℝ) + 1) := by
  rw [harmonicDiagOp, lp.diagonalCLM_apply]
  change ((n : ℝ) + 1)⁻¹ * x n = x n / ((n : ℝ) + 1)
  rw [div_eq_inv_mul]

/-- `harmonicDiagOp` is a compact operator on `ℓ²(ℕ, ℝ)`. -/
theorem isCompactOperator_harmonicDiagOp : IsCompactOperator harmonicDiagOp := by
  rw [harmonicDiagOp]
  refine lp.isCompactOperator_diagonalCLM (p := 2) _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  change Tendsto (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) atTop (𝓝 0)
  rw [hnorm]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- `harmonicDiagOp` is injective on `ℓ²(ℕ, ℝ)`. -/
theorem injective_harmonicDiagOp : Function.Injective harmonicDiagOp := by
  intro x y hxy
  ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f n) hxy
  simp only [harmonicDiagOp_apply] at hn
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  exact (div_left_inj₀ hpos).mp hn

/-- `harmonicDiagOp` is a contraction on `ℓ²(ℕ, ℝ)`. -/
theorem norm_harmonicDiagOp_le (x : lp (fun _ : ℕ ↦ ℝ) 2) : ‖harmonicDiagOp x‖ ≤ ‖x‖ := by
  have hop : ‖harmonicDiagOp‖ ≤ 1 := by
    rw [harmonicDiagOp, lp.norm_diagonalCLM]
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    change ‖((n : ℝ) + 1)⁻¹‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (harmonicDiagOp.le_opNorm x).trans (by nlinarith [norm_nonneg x])

/-- `harmonicDiagOp` has dense range in `ℓ²(ℕ, ℝ)`. -/
theorem denseRange_harmonicDiagOp : DenseRange harmonicDiagOp := by
  intro x
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, lp.single 2 n (x n)) atTop (𝓝 x) :=
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x).tendsto_sum_nat
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun N ↦ ?_)
  refine ⟨∑ n ∈ Finset.range N, lp.single 2 n (((n : ℝ) + 1) * x n), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ext k
  rw [harmonicDiagOp_apply, lp.single_apply, lp.single_apply]
  by_cases hk : k = n
  · subst hk
    simp only [Pi.single_eq_same]
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  · simp [hk]

private lemma isCoercive_innerSL_lp :
    IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)) :=
  ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_mul_norm]⟩

/-- Positive non-vacuity witness: the standard inner product on `ℓ²(ℕ, ℝ)` together with
`harmonicDiagOp` satisfies all hypotheses of
`IsCoercive.exists_hilbertBasis_nat_monotone`, yielding an explicit `ℕ`-indexed
variational eigenbasis and divergent positive eigenvalue sequence. -/
theorem exists_hilbertBasis_nat_harmonicDiagOp :
    ∃ (basis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (eigval : ℕ → ℝ)
      (eigvec : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, harmonicDiagOp (eigvec n) = basis n) ∧
      ∀ (n : ℕ) (v : lp (fun _ : ℕ ↦ ℝ) 2),
        ⟪eigvec n, v⟫_ℝ = eigval n * ⟪harmonicDiagOp (eigvec n), harmonicDiagOp v⟫_ℝ := by
  obtain ⟨basis, eigval, eigvec, hmono, htend, hpos, hJeq, heig, -, -⟩ :=
    isCoercive_innerSL_lp.exists_hilbertBasis_nat_monotone
      isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp
      (fun u v ↦ real_inner_comm v u) lp.not_finite
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig⟩

/-- The unilateral right shift `(y₀, y₁, …) ↦ (0, y₀, y₁, …)` on `ℓ²(ℕ, ℝ)`. -/
def unilateralRightShift : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨{k : ℕ | 1 ≤ k}.indicator (x ∘ fun k ↦ k - 1),
          Memℓp.indicator_comp (lp.memℓp x) fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab⟩
      map_add' := fun x y ↦ by
        ext n
        change {k : ℕ | 1 ≤ k}.indicator ((x + y : lp (fun _ : ℕ ↦ ℝ) 2) ∘ (· - 1)) n =
          {k : ℕ | 1 ≤ k}.indicator (x ∘ (· - 1)) n +
          {k : ℕ | 1 ≤ k}.indicator (y ∘ (· - 1)) n
        cases n with
        | zero => simp
        | succ k =>
          have hmem : k + 1 ∈ {m : ℕ | 1 ≤ m} := Nat.succ_pos k
          simp only [Set.indicator_of_mem hmem, Function.comp_apply, Nat.add_sub_cancel]
          rfl
      map_smul' := fun c x ↦ by
        ext n
        cases n with
        | zero => simp
        | succ k => simp [Pi.smul_apply] }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl)

@[simp, grind =]
theorem unilateralRightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    unilateralRightShift x 0 = 0 := by
  simp [unilateralRightShift]

@[simp, grind =]
theorem unilateralRightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    unilateralRightShift x (n + 1) = x n := by
  simp [unilateralRightShift]

/-- `unilateralRightShift` is a contraction on `ℓ²(ℕ, ℝ)`. -/
theorem norm_unilateralRightShift_le (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖unilateralRightShift x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_eq_indicator_comp
    (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl

/-- The shifted harmonic operator on `ℓ²(ℕ, ℝ)`, sending
`(x₀, x₁, …) ↦ (0, x₀ / 1, x₁ / 2, …)`. -/
def shiftedHarmonicOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  unilateralRightShift.comp harmonicDiagOp

theorem shiftedHarmonicOp_def :
    shiftedHarmonicOp = unilateralRightShift.comp harmonicDiagOp :=
  rfl

@[simp, grind =]
theorem shiftedHarmonicOp_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    shiftedHarmonicOp x 0 = 0 := by
  simp [shiftedHarmonicOp]

@[simp, grind =]
theorem shiftedHarmonicOp_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    shiftedHarmonicOp x (n + 1) = x n / ((n : ℝ) + 1) := by
  simp [shiftedHarmonicOp]

/-- `shiftedHarmonicOp` is a compact operator on `ℓ²(ℕ, ℝ)`. -/
theorem isCompactOperator_shiftedHarmonicOp : IsCompactOperator shiftedHarmonicOp :=
  isCompactOperator_harmonicDiagOp.clm_comp unilateralRightShift

/-- `shiftedHarmonicOp` is injective on `ℓ²(ℕ, ℝ)`. -/
theorem injective_shiftedHarmonicOp : Function.Injective shiftedHarmonicOp := by
  intro x y hxy
  ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f (n + 1)) hxy
  simp only [shiftedHarmonicOp_apply_succ] at hn
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  exact (div_left_inj₀ hpos).mp hn

/-- `shiftedHarmonicOp` is a contraction on `ℓ²(ℕ, ℝ)`. -/
theorem norm_shiftedHarmonicOp_le (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖shiftedHarmonicOp x‖ ≤ ‖x‖ :=
  (norm_unilateralRightShift_le (harmonicDiagOp x)).trans (norm_harmonicDiagOp_le x)

/-- `shiftedHarmonicOp` does not have dense range in `ℓ²(ℕ, ℝ)`, as every vector in its range
vanishes at coordinate `0`. -/
theorem not_denseRange_shiftedHarmonicOp : ¬ DenseRange shiftedHarmonicOp := by
  intro hdense
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have horth : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ⟪e0, shiftedHarmonicOp x⟫_ℝ = 0 := fun x ↦ by
    rw [lp.inner_single_left, shiftedHarmonicOp_apply_zero, inner_zero_right]
  have he0 : e0 = 0 := hdense.eq_zero_of_inner_left ℝ horth
  have h0 : e0 0 = 0 := by rw [he0]; rfl
  simp [e0] at h0

/-- No `ℕ`-indexed Hilbert basis of `ℓ²(ℕ, ℝ)` can lie in the range of `shiftedHarmonicOp`. -/
theorem not_exists_hilbertBasis_range_shiftedHarmonicOp :
    ¬ ∃ (basis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      ∀ n, basis n ∈ Set.range shiftedHarmonicOp := by
  rintro ⟨basis, hmem⟩
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hrepr : basis.repr e0 = 0 := by
    ext n
    obtain ⟨x, hx⟩ := hmem n
    rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply, ← hx,
      lp.inner_single_right, shiftedHarmonicOp_apply_zero, inner_zero_left]
  have he0 : e0 = 0 := basis.repr.map_eq_zero_iff.mp hrepr
  have h0 : e0 0 = 0 := by rw [he0]; rfl
  simp [e0] at h0

/-- Sharpness witness showing that the dense-range hypothesis in
`IsCoercive.exists_hilbertBasis_nat_monotone` cannot be omitted: the standard
inner product `innerSL ℝ` and `shiftedHarmonicOp` on `ℓ²(ℕ, ℝ)` satisfy coercivity, symmetry,
compactness, injectivity, contractivity, and infinite-dimensionality, yet admit no `ℕ`-indexed
Hilbert basis of `ℓ²(ℕ, ℝ)` realized as `shiftedHarmonicOp (eigvec n)`. -/
theorem shiftedHarmonicOp_sharpness_witness :
    IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      (∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, innerSL ℝ u v = innerSL ℝ v u) ∧
      IsCompactOperator shiftedHarmonicOp ∧
      Function.Injective shiftedHarmonicOp ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ‖shiftedHarmonicOp x‖ ≤ ‖x‖) ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ ∃ (basis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (eigval : ℕ → ℝ)
        (eigvec : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
        (∀ n, 0 < eigval n) ∧
        Monotone eigval ∧
        Tendsto eigval atTop atTop ∧
        (∀ n, shiftedHarmonicOp (eigvec n) = basis n) ∧
        ∀ (n : ℕ) (v : lp (fun _ : ℕ ↦ ℝ) 2),
          innerSL ℝ (eigvec n) v =
            eigval n * ⟪shiftedHarmonicOp (eigvec n), shiftedHarmonicOp v⟫_ℝ := by
  refine ⟨isCoercive_innerSL_lp,
    fun u v ↦ real_inner_comm v u,
    isCompactOperator_shiftedHarmonicOp,
    injective_shiftedHarmonicOp,
    norm_shiftedHarmonicOp_le,
    lp.not_finite, ?_⟩
  rintro ⟨basis, _, eigvec, -, -, -, hJeq, -⟩
  exact not_exists_hilbertBasis_range_shiftedHarmonicOp ⟨basis, fun n ↦ ⟨eigvec n, hJeq n⟩⟩

end Witnesses

end IsCoercive
