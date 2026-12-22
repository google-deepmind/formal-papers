module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.MarkovOperator
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Ruelle–Perron–Frobenius Transfer Matrices and Doob Normalization

Finite-dimensional Ruelle–Perron–Frobenius transfer matrices, spectral pressure calculus, Doob
`h`-transform Markov normalization, stationary Parry–Gibbs distributions, and explicit all-ones and
golden-mean witnesses for `(M : Matrix α α ℝ)` with two-state potential `φ : α × α → ℝ`.

## Main declarations
- `Matrix.ruelleMatrix`, `Matrix.ruelleOp`, `Matrix.isIrreducible_ruelleMatrix_iff`,
  `Matrix.isPrimitive_ruelleMatrix_iff`, `Matrix.ruelleEigenvalue`,
  `Matrix.ruelleRightEigenvector`, `Matrix.ruelleLeftEigenvector`, `Matrix.spectralPressure`,
  `Matrix.doobTransitionMatrix`, `Matrix.gibbsStationaryVec`, `Matrix.ruellePartitionFunction`,
  `Matrix.tendsto_log_ruellePartitionFunction_div`, `Matrix.convexOn_univ_spectralPressure`,
  `Matrix.mulVec_doobTransitionMatrix_eq_doobTransform`, `Matrix.pow_doobTransitionMatrix_apply`,
  `Matrix.vecMul_gibbsStationaryVec`, `Matrix.gibbsStationaryVec_mul_prod_doobTransitionMatrix`,
  `Matrix.spectralPressure_ones_eq_logSumExp`, `Matrix.goldenMeanMatrix`
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section Basic

variable {α : Type*}

/-- The Ruelle transfer matrix of `M` and `φ`, with entries `M i j * Real.exp (φ (i, j))`. -/
noncomputable def ruelleMatrix (M : Matrix α α ℝ) (φ : α × α → ℝ) : Matrix α α ℝ :=
  Matrix.of fun i j ↦ M i j * Real.exp (φ (i, j))

/-- Definitional unfolding of `ruelleMatrix`. -/
lemma ruelleMatrix_def (M : Matrix α α ℝ) (φ : α × α → ℝ) :
    ruelleMatrix M φ = Matrix.of fun i j ↦ M i j * Real.exp (φ (i, j)) := rfl

/-- Entrywise evaluation of `ruelleMatrix`. -/
@[simp, grind =] lemma ruelleMatrix_apply (M : Matrix α α ℝ) (φ : α × α → ℝ) (i j : α) :
    ruelleMatrix M φ i j = M i j * Real.exp (φ (i, j)) := rfl

/-- At the zero potential `0`, the Ruelle transfer matrix equals `M`. -/
@[simp] lemma ruelleMatrix_zero_potential (M : Matrix α α ℝ) : ruelleMatrix M 0 = M := by
  ext i j; simp

/-- Entrywise nonnegativity of `ruelleMatrix M φ` from entrywise nonnegativity of `M`. -/
theorem ruelleMatrix_nonneg {M : Matrix α α ℝ} (hM : ∀ i j, 0 ≤ M i j) (φ : α × α → ℝ) (i j : α) :
    0 ≤ ruelleMatrix M φ i j := mul_nonneg (hM i j) (Real.exp_nonneg (φ (i, j)))

/-- Entrywise strict positivity equivalence `(ruelleMatrix M φ) i j > 0 ↔ M i j > 0`. -/
@[grind =] theorem ruelleMatrix_pos_iff (M : Matrix α α ℝ) (φ : α × α → ℝ) (i j : α) :
    0 < ruelleMatrix M φ i j ↔ 0 < M i j := mul_pos_iff_of_pos_right (Real.exp_pos (φ (i, j)))

/-- `(ruelleMatrix M φ)ᵀ` equals the Ruelle matrix of `Mᵀ` with swapped potential. -/
theorem transpose_ruelleMatrix (M : Matrix α α ℝ) (φ : α × α → ℝ) :
    (ruelleMatrix M φ)ᵀ = ruelleMatrix Mᵀ (fun p ↦ φ p.swap) := by ext i j; rfl

private lemma isIrreducible_of_pos_iff {A B : Matrix α α ℝ} (hB_nonneg : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j ↔ 0 < B i j) (hA : A.IsIrreducible) : B.IsIrreducible := by
  refine ⟨hB_nonneg, fun i j ↦ ?_⟩
  let _ : Quiver α := A.toQuiver
  have hmap : ∀ {x y : α} (p : Quiver.Path x y),
      ∃ q : @Quiver.Path α B.toQuiver x y,
        @Quiver.Path.length α B.toQuiver x y q = p.length := by
    intro x y p
    induction p with
    | nil => exact ⟨@Quiver.Path.nil α B.toQuiver x, rfl⟩
    | @cons b c _ e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons α B.toQuiver x b c q' (PLift.up ((hpos b c).mp e.down)),
        by simpa only [Quiver.Path.length_cons] using congrArg Nat.succ hq'⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  obtain ⟨q, hq⟩ := hmap p
  exact ⟨q, hq.symm ▸ hp⟩

/-- For an entrywise nonnegative matrix `M`, `ruelleMatrix M φ` is irreducible iff `M` is. -/
theorem isIrreducible_ruelleMatrix_iff {M : Matrix α α ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (φ : α × α → ℝ) : (ruelleMatrix M φ).IsIrreducible ↔ M.IsIrreducible :=
  ⟨isIrreducible_of_pos_iff hM fun i j ↦ ruelleMatrix_pos_iff M φ i j,
    isIrreducible_of_pos_iff (ruelleMatrix_nonneg hM φ) fun i j ↦
      (ruelleMatrix_pos_iff M φ i j).symm⟩

/-- If `M` is irreducible, then `ruelleMatrix M φ` is irreducible for every potential `φ`. -/
theorem IsIrreducible.ruelleMatrix {M : Matrix α α ℝ} (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    (Matrix.ruelleMatrix M φ).IsIrreducible := (isIrreducible_ruelleMatrix_iff hM.nonneg φ).mpr hM

/-- If `M` is irreducible, then `(ruelleMatrix M φ)ᵀ` is irreducible for every potential `φ`. -/
theorem IsIrreducible.transpose_ruelleMatrix {M : Matrix α α ℝ} (hM : M.IsIrreducible)
    (φ : α × α → ℝ) : (Matrix.ruelleMatrix M φ)ᵀ.IsIrreducible := (hM.ruelleMatrix φ).transpose

/-- The all-ones matrix `Matrix.of (fun _ _ : α ↦ (1 : ℝ))` is irreducible on any type `α`. -/
theorem isIrreducible_ones : (Matrix.of fun _ _ : α ↦ (1 : ℝ)).IsIrreducible :=
  ⟨fun _ _ ↦ zero_le_one, fun i j ↦ by
    let _ : Quiver α := (Matrix.of fun _ _ : α ↦ (1 : ℝ)).toQuiver
    exact ⟨Quiver.Hom.toPath (PLift.up zero_lt_one),
      by rw [Quiver.Path.length_toPath]; exact zero_lt_one⟩⟩

/-- Positive non-vacuity witness on any nontrivial type `α` for irreducibility of `ruelleMatrix`. -/
theorem exists_isIrreducible_ruelleMatrix [Nontrivial α] (φ : α × α → ℝ) :
    ∃ M : Matrix α α ℝ, (∃ i j, i ≠ j ∧ 0 < M i j) ∧ (ruelleMatrix M φ).IsIrreducible := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨Matrix.of fun _ _ ↦ 1, ⟨a, b, hab, zero_lt_one⟩, isIrreducible_ones.ruelleMatrix φ⟩

/-- On any nontrivial `α`, some nonzero nonnegative `M` has reducible `ruelleMatrix M φ`. -/
theorem exists_not_isIrreducible_ruelleMatrix [Nontrivial α] (φ : α × α → ℝ) :
    ∃ M : Matrix α α ℝ, (∀ i j, 0 ≤ M i j) ∧ M ≠ 0 ∧ ¬ (ruelleMatrix M φ).IsIrreducible := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matrix α α ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by dsimp [M]; split_ifs <;> norm_num
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have ha : M a a = 0 := by rw [h0, Matrix.zero_apply]
    simp [M] at ha
  refine ⟨M, hM_nn, hM_ne, fun hirr ↦ ?_⟩
  let _ : Quiver α := M.toQuiver
  have hdiag : ∀ {x y : α}, Quiver.Path x y → x = y := by
    intro x y p; induction p with
    | nil => rfl
    | @cons u v _ e ih =>
      exact ih.trans (by by_contra hne; have hp : 0 < M u v := e.down; simp [M, hne] at hp)
  obtain ⟨p, _⟩ := ((isIrreducible_ruelleMatrix_iff hM_nn φ).mp hirr).connected a b
  exact hab (hdiag p)

end Basic

section RuelleOperator

variable {α : Type*} [Fintype α]

/-- The finite-state Ruelle transfer operator `f ↦ ruelleMatrix M φ *ᵥ f`. -/
noncomputable def ruelleOp (M : Matrix α α ℝ) (φ : α × α → ℝ) (f : α → ℝ) : α → ℝ :=
  ruelleMatrix M φ *ᵥ f

/-- Definitional unfolding of `ruelleOp`. -/
lemma ruelleOp_def (M : Matrix α α ℝ) (φ : α × α → ℝ) (f : α → ℝ) :
    ruelleOp M φ f = ruelleMatrix M φ *ᵥ f := rfl

/-- Coordinatewise evaluation of `ruelleOp`. -/
@[simp, grind =] lemma ruelleOp_apply (M : Matrix α α ℝ) (φ : α × α → ℝ) (f : α → ℝ) (i : α) :
    ruelleOp M φ f i = ∑ j : α, M i j * Real.exp (φ (i, j)) * f j := rfl

/-- Additivity of `Matrix.ruelleOp`. -/
theorem ruelleOp_add (M : Matrix α α ℝ) (φ : α × α → ℝ) (f g : α → ℝ) :
    ruelleOp M φ (f + g) = ruelleOp M φ f + ruelleOp M φ g := mulVec_add (ruelleMatrix M φ) f g

/-- Real scalar homogeneity of `Matrix.ruelleOp`. -/
theorem ruelleOp_smul (M : Matrix α α ℝ) (φ : α × α → ℝ) (c : ℝ) (f : α → ℝ) :
    ruelleOp M φ (c • f) = c • ruelleOp M φ f := mulVec_smul (ruelleMatrix M φ) c f

/-- Pointwise monotonicity of `Matrix.ruelleOp` when `M` has nonnegative entries. -/
theorem ruelleOp_mono {M : Matrix α α ℝ} (hM : ∀ i j, 0 ≤ M i j) (φ : α × α → ℝ)
    {f g : α → ℝ} (hfg : f ≤ g) : ruelleOp M φ f ≤ ruelleOp M φ g :=
  mulVec_mono (ruelleMatrix_nonneg hM φ) hfg

end RuelleOperator

section PrimitivityAndIterate

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `n`-th iterate `(ruelleOp M φ)^[n] f` equals `(ruelleMatrix M φ ^ n) *ᵥ f`. -/
theorem iterate_ruelleOp (M : Matrix α α ℝ) (φ : α × α → ℝ) (n : ℕ) (f : α → ℝ) :
    (ruelleOp M φ)^[n] f = (ruelleMatrix M φ ^ n) *ᵥ f := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ruelleOp_def, mulVec_mulVec, ← pow_succ']

private lemma pow_apply_pos_of_pos_imp {A B : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ i j, 0 < A i j → 0 < B i j) (k : ℕ) (i j : α) (hk : 0 < (A ^ k) i j) :
    0 < (B ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero] at hk ⊢; exact hk
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg (fun l _ ↦ mul_nonneg (pow_apply_nonneg hA m i l) (hA l j))]
      at hk
    obtain ⟨l, _, hmul⟩ := hk
    have h1 := (pow_apply_nonneg hA m i l).lt_of_ne' fun h0 ↦ by simp [h0] at hmul
    have h2 := (hA l j).lt_of_ne' fun h0 ↦ by simp [h0] at hmul
    rw [pow_succ, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg (fun x _ ↦ mul_nonneg (pow_apply_nonneg hB m i x) (hB x j))]
    exact ⟨l, Finset.mem_univ l, mul_pos (ih i l h1) (hAB l j h2)⟩

/-- For an entrywise nonnegative matrix `M`, `ruelleMatrix M φ` is primitive iff `M` is. -/
theorem isPrimitive_ruelleMatrix_iff {M : Matrix α α ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (φ : α × α → ℝ) : (ruelleMatrix M φ).IsPrimitive ↔ M.IsPrimitive := by
  rw [isPrimitive_iff, isPrimitive_iff]
  have hL := ruelleMatrix_nonneg hM φ
  refine ⟨fun ⟨_, k, hk, hpos⟩ ↦ ⟨hM, k, hk, fun i j ↦
    pow_apply_pos_of_pos_imp hL hM (fun a b ↦ (ruelleMatrix_pos_iff M φ a b).mp) k i j (hpos i j)⟩,
    fun ⟨_, k, hk, hpos⟩ ↦ ⟨hL, k, hk, fun i j ↦
      pow_apply_pos_of_pos_imp hM hL (fun a b ↦ (ruelleMatrix_pos_iff M φ a b).mpr) k i j
        (hpos i j)⟩⟩

/-- If `M` is primitive, then `ruelleMatrix M φ` is primitive for every potential `φ`. -/
theorem IsPrimitive.ruelleMatrix {M : Matrix α α ℝ} (hM : M.IsPrimitive) (φ : α × α → ℝ) :
    (Matrix.ruelleMatrix M φ).IsPrimitive := (isPrimitive_ruelleMatrix_iff hM.nonneg φ).mpr hM

/-- The all-ones matrix `Matrix.of (fun _ _ : α ↦ (1 : ℝ))` is primitive on any finite type `α`. -/
theorem isPrimitive_ones : (Matrix.of fun _ _ : α ↦ (1 : ℝ)).IsPrimitive :=
  ⟨fun _ _ ↦ zero_le_one, 1, zero_lt_one, fun i j ↦ by simp⟩

/-- Positive non-vacuity witness on any finite nontrivial type `α` for primitivity. -/
theorem exists_isPrimitive_ruelleMatrix [Nontrivial α] (φ : α × α → ℝ) :
    ∃ M : Matrix α α ℝ, (∃ i j, i ≠ j ∧ 0 < M i j) ∧ (ruelleMatrix M φ).IsPrimitive := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨Matrix.of fun _ _ ↦ 1, ⟨a, b, hab, zero_lt_one⟩, isPrimitive_ones.ruelleMatrix φ⟩

/-- On any finite nontrivial `α`, some nonzero nonnegative `M` has non-primitive Ruelle matrix. -/
theorem exists_not_isPrimitive_ruelleMatrix [Nontrivial α] (φ : α × α → ℝ) :
    ∃ M : Matrix α α ℝ, (∀ i j, 0 ≤ M i j) ∧ M ≠ 0 ∧ ¬ (ruelleMatrix M φ).IsPrimitive := by
  obtain ⟨M, hM_nn, hM_ne, hnot_irr⟩ := exists_not_isIrreducible_ruelleMatrix (α := α) φ
  exact ⟨M, hM_nn, hM_ne, fun hprim ↦ hnot_irr hprim.isIrreducible⟩

end PrimitivityAndIterate

section SpectralAndDoob

variable {α : Type*} [Fintype α] [Nonempty α] {M : Matrix α α ℝ}

/-- Existence of a positive Perron root and probability-normalized positive right eigenvector. -/
theorem exists_pos_ruelleRightEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : α → ℝ, (∀ i, 0 < v i) ∧ ∑ i, v i = 1 ∧
      ruelleMatrix M φ *ᵥ v = r • v := by
  obtain ⟨r, hr, v₀, hv₀_pos, hv₀_eig⟩ := (hM.ruelleMatrix φ).exists_mulVec_eq_smul
  have hs : 0 < ∑ i, v₀ i := Finset.sum_pos (fun i _ ↦ hv₀_pos i) Finset.univ_nonempty
  refine ⟨r, hr, (∑ i, v₀ i)⁻¹ • v₀, fun i ↦ mul_pos (inv_pos.mpr hs) (hv₀_pos i), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  · rw [mulVec_smul, hv₀_eig, smul_comm]

/-- The Perron–Frobenius eigenvalue `λ(M, φ) > 0` of `ruelleMatrix M φ`. -/
noncomputable def ruelleEigenvalue (hM : M.IsIrreducible) (φ : α × α → ℝ) : ℝ :=
  (exists_pos_ruelleRightEigenvector hM φ).choose

/-- Definitional unfolding of `ruelleEigenvalue`. -/
lemma ruelleEigenvalue_def (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ruelleEigenvalue hM φ = (exists_pos_ruelleRightEigenvector hM φ).choose := rfl

/-- The unique positive right Perron eigenvector `r_{M, φ}` normalized by `∑ i, r_{M, φ} i = 1`. -/
noncomputable def ruelleRightEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) : α → ℝ :=
  (exists_pos_ruelleRightEigenvector hM φ).choose_spec.2.choose

/-- Definitional unfolding of `ruelleRightEigenvector`. -/
lemma ruelleRightEigenvector_def (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ruelleRightEigenvector hM φ =
      (exists_pos_ruelleRightEigenvector hM φ).choose_spec.2.choose := rfl

/-- Strict positivity of the Perron root `ruelleEigenvalue hM φ`. -/
theorem ruelleEigenvalue_pos (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    0 < ruelleEigenvalue hM φ := (exists_pos_ruelleRightEigenvector hM φ).choose_spec.1

/-- Coordinatewise strict positivity of `ruelleRightEigenvector hM φ`. -/
theorem ruelleRightEigenvector_pos (hM : M.IsIrreducible) (φ : α × α → ℝ) (i : α) :
    0 < ruelleRightEigenvector hM φ i :=
  (exists_pos_ruelleRightEigenvector hM φ).choose_spec.2.choose_spec.1 i

private lemma ruelleRightEigenvector_inf'_pos (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    0 < Finset.univ.inf' Finset.univ_nonempty (ruelleRightEigenvector hM φ) :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ruelleRightEigenvector_pos hM φ i

private lemma ruelleRightEigenvector_sup'_pos (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    0 < Finset.univ.sup' Finset.univ_nonempty (ruelleRightEigenvector hM φ) := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  exact (ruelleRightEigenvector_pos hM φ i₀).trans_le
    (Finset.le_sup' (ruelleRightEigenvector hM φ) (Finset.mem_univ i₀))

/-- Probability simplex normalization `∑ i, ruelleRightEigenvector hM φ i = 1`. -/
@[simp] theorem sum_ruelleRightEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ∑ i : α, ruelleRightEigenvector hM φ i = 1 :=
  (exists_pos_ruelleRightEigenvector hM φ).choose_spec.2.choose_spec.2.1

/-- Right Perron eigenvector equation for `ruelleRightEigenvector hM φ`. -/
theorem mulVec_ruelleRightEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ruelleMatrix M φ *ᵥ ruelleRightEigenvector hM φ =
      ruelleEigenvalue hM φ • ruelleRightEigenvector hM φ :=
  (exists_pos_ruelleRightEigenvector hM φ).choose_spec.2.choose_spec.2.2

/-- Existence of a positive left Perron eigenvector biorthogonal to the right eigenvector. -/
theorem exists_pos_ruelleLeftEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ∃ u : α → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i * ruelleRightEigenvector hM φ i = 1 ∧
      u ᵥ* ruelleMatrix M φ = ruelleEigenvalue hM φ • u := by
  obtain ⟨s, _, u₀, hu₀_pos, hu₀_eig⟩ := (hM.transpose_ruelleMatrix φ).exists_mulVec_eq_smul
  rw [mulVec_transpose] at hu₀_eig
  set r := ruelleRightEigenvector hM φ
  have hpair := dotProduct_mulVec u₀ (ruelleMatrix M φ) r
  rw [mulVec_ruelleRightEigenvector hM φ, hu₀_eig, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul] at hpair
  have hc : 0 < u₀ ⬝ᵥ r :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu₀_pos i) (ruelleRightEigenvector_pos hM φ i))
      Finset.univ_nonempty
  rw [mul_right_cancel₀ hc.ne' hpair.symm] at hu₀_eig
  refine ⟨(u₀ ⬝ᵥ r)⁻¹ • u₀, fun i ↦ mul_pos (inv_pos.mpr hc) (hu₀_pos i), ?_, ?_⟩
  · have hsum : ∑ i, (u₀ ⬝ᵥ r)⁻¹ * u₀ i * r i = (u₀ ⬝ᵥ r)⁻¹ * (u₀ ⬝ᵥ r) := by
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    simpa only [Pi.smul_apply, smul_eq_mul, hsum] using inv_mul_cancel₀ hc.ne'
  · rw [smul_vecMul, hu₀_eig, smul_comm]

/-- The unique positive left Perron eigenvector `ℓ_{M, φ}` with `∑ i, ℓ i * r i = 1`. -/
noncomputable def ruelleLeftEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) : α → ℝ :=
  (exists_pos_ruelleLeftEigenvector hM φ).choose

/-- Definitional unfolding of `ruelleLeftEigenvector`. -/
lemma ruelleLeftEigenvector_def (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ruelleLeftEigenvector hM φ = (exists_pos_ruelleLeftEigenvector hM φ).choose := rfl

/-- Coordinatewise strict positivity of `ruelleLeftEigenvector hM φ`. -/
theorem ruelleLeftEigenvector_pos (hM : M.IsIrreducible) (φ : α × α → ℝ) (i : α) :
    0 < ruelleLeftEigenvector hM φ i := (exists_pos_ruelleLeftEigenvector hM φ).choose_spec.1 i

/-- Biorthogonal normalization of `ruelleLeftEigenvector hM φ` against the right eigenvector. -/
@[simp] theorem sum_ruelleLeftEigenvector_mul_right (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ∑ i : α, ruelleLeftEigenvector hM φ i * ruelleRightEigenvector hM φ i = 1 :=
  (exists_pos_ruelleLeftEigenvector hM φ).choose_spec.2.1

/-- Left Perron eigenvector equation in `vecMul` form. -/
theorem vecMul_ruelleLeftEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ruelleLeftEigenvector hM φ ᵥ* ruelleMatrix M φ =
      ruelleEigenvalue hM φ • ruelleLeftEigenvector hM φ :=
  (exists_pos_ruelleLeftEigenvector hM φ).choose_spec.2.2

/-- Left Perron eigenvector equation in transpose `mulVec` form. -/
theorem transpose_mulVec_ruelleLeftEigenvector (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    (ruelleMatrix M φ)ᵀ *ᵥ ruelleLeftEigenvector hM φ =
      ruelleEigenvalue hM φ • ruelleLeftEigenvector hM φ := by
  rw [mulVec_transpose, vecMul_ruelleLeftEigenvector]

/-- The spectral pressure `P_spec(M, φ) := log λ(M, φ)` of an irreducible matrix `M` with `φ`. -/
noncomputable def spectralPressure (hM : M.IsIrreducible) (φ : α × α → ℝ) : ℝ :=
  Real.log (ruelleEigenvalue hM φ)

/-- Definitional unfolding of `spectralPressure`. -/
lemma spectralPressure_def (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    spectralPressure hM φ = Real.log (ruelleEigenvalue hM φ) := rfl

/-- Exponential recovery `exp (spectralPressure hM φ) = ruelleEigenvalue hM φ`. -/
@[simp] theorem exp_spectralPressure (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    Real.exp (spectralPressure hM φ) = ruelleEigenvalue hM φ :=
  Real.exp_log (ruelleEigenvalue_pos hM φ)

/-- The Doob–Ruelle row-stochastic transition matrix `Q_{M, φ}` of `(M, φ)`. -/
noncomputable def doobTransitionMatrix (hM : M.IsIrreducible) (φ : α × α → ℝ) : Matrix α α ℝ :=
  Matrix.of fun i j ↦ (ruelleMatrix M φ i j * ruelleRightEigenvector hM φ j) /
    (ruelleEigenvalue hM φ * ruelleRightEigenvector hM φ i)

/-- Definitional unfolding of `doobTransitionMatrix`. -/
lemma doobTransitionMatrix_def (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    doobTransitionMatrix hM φ = Matrix.of fun i j ↦
      (ruelleMatrix M φ i j * ruelleRightEigenvector hM φ j) /
        (ruelleEigenvalue hM φ * ruelleRightEigenvector hM φ i) := rfl

/-- Entrywise evaluation of `doobTransitionMatrix`. -/
@[simp, grind =] lemma doobTransitionMatrix_apply (hM : M.IsIrreducible) (φ : α × α → ℝ)
    (i j : α) : doobTransitionMatrix hM φ i j =
      (ruelleMatrix M φ i j * ruelleRightEigenvector hM φ j) /
        (ruelleEigenvalue hM φ * ruelleRightEigenvector hM φ i) := rfl

/-- The stationary Parry–Gibbs probability vector `π_{M, φ}(i) := ℓ_{M, φ}(i) * r_{M, φ}(i)`. -/
noncomputable def gibbsStationaryVec (hM : M.IsIrreducible) (φ : α × α → ℝ) (i : α) : ℝ :=
  ruelleLeftEigenvector hM φ i * ruelleRightEigenvector hM φ i

/-- Definitional unfolding of `gibbsStationaryVec`. -/
lemma gibbsStationaryVec_def (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    gibbsStationaryVec hM φ = fun i ↦
      ruelleLeftEigenvector hM φ i * ruelleRightEigenvector hM φ i := rfl

/-- Coordinatewise evaluation of `gibbsStationaryVec`. -/
@[simp, grind =] lemma gibbsStationaryVec_apply (hM : M.IsIrreducible) (φ : α × α → ℝ) (i : α) :
    gibbsStationaryVec hM φ i = ruelleLeftEigenvector hM φ i * ruelleRightEigenvector hM φ i := rfl

/-- Any nonzero nonnegative right eigenvector of `ruelleMatrix M φ` has Perron eigenvalue. -/
theorem eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg (hM : M.IsIrreducible)
    (φ : α × α → ℝ) {v : α → ℝ} {μ : ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0)
    (heig : ruelleMatrix M φ *ᵥ v = μ • v) : μ = ruelleEigenvalue hM φ :=
  (hM.ruelleMatrix φ).eq_of_mulVec_eq_smul_of_nonneg (ruelleRightEigenvector_pos hM φ)
    (mulVec_ruelleRightEigenvector hM φ) hv hv0 heig

/-- Uniqueness of the Perron root and probability-normalized nonnegative right eigenvector. -/
theorem eq_ruelleEigenvalue_and_rightEigenvector_of_nonneg (hM : M.IsIrreducible)
    (φ : α × α → ℝ) {v : α → ℝ} {μ : ℝ} (hv : 0 ≤ v) (hsum : ∑ i, v i = 1)
    (heig : ruelleMatrix M φ *ᵥ v = μ • v) :
    μ = ruelleEigenvalue hM φ ∧ v = ruelleRightEigenvector hM φ := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hsum
  refine ⟨eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg hM φ hv hv0 heig, ?_⟩
  obtain ⟨c, _, rfl⟩ := (hM.ruelleMatrix φ).exists_pos_eq_smul_of_mulVec_eq_smul
    (ruelleRightEigenvector_pos hM φ) (mulVec_ruelleRightEigenvector hM φ) hv hv0 heig
  have hc : c = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_ruelleRightEigenvector, mul_one] using hsum
  rw [hc, one_smul]

/-- Uniqueness of the Perron root and biorthogonally normalized nonnegative left eigenvector. -/
theorem eq_ruelleEigenvalue_and_leftEigenvector_of_nonneg (hM : M.IsIrreducible)
    (φ : α × α → ℝ) {u : α → ℝ} {ν : ℝ} (hu : 0 ≤ u)
    (hsum : ∑ i, u i * ruelleRightEigenvector hM φ i = 1)
    (heig : u ᵥ* ruelleMatrix M φ = ν • u) :
    ν = ruelleEigenvalue hM φ ∧ u = ruelleLeftEigenvector hM φ := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hsum
  have heigT : (ruelleMatrix M φ)ᵀ *ᵥ u = ν • u := by rwa [mulVec_transpose]
  refine ⟨(hM.transpose_ruelleMatrix φ).eq_of_mulVec_eq_smul_of_nonneg
    (ruelleLeftEigenvector_pos hM φ) (transpose_mulVec_ruelleLeftEigenvector hM φ) hu hu0 heigT,
    ?_⟩
  obtain ⟨c, _, rfl⟩ := (hM.transpose_ruelleMatrix φ).exists_pos_eq_smul_of_mulVec_eq_smul
    (ruelleLeftEigenvector_pos hM φ) (transpose_mulVec_ruelleLeftEigenvector hM φ) hu hu0 heigT
  have hc : c = 1 := by
    have hmul : ∑ i, c * ruelleLeftEigenvector hM φ i * ruelleRightEigenvector hM φ i =
        c * ∑ i, ruelleLeftEigenvector hM φ i * ruelleRightEigenvector hM φ i := by
      simp only [Finset.mul_sum, mul_assoc]
    simpa only [Pi.smul_apply, smul_eq_mul, hmul, sum_ruelleLeftEigenvector_mul_right,
      mul_one] using hsum
  rw [hc, one_smul]

/-- The complex spectral radius of `ruelleMatrix M φ` equals `ENNReal.ofReal` of its Perron root. -/
theorem spectralRadius_ruelleMatrix_eq (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    spectralRadius ℂ ((ruelleMatrix M φ).map (↑) : Matrix α α ℂ) =
      ENNReal.ofReal (ruelleEigenvalue hM φ) :=
  spectralRadius_eq_of_mulVec_eq_smul (ruelleMatrix_nonneg hM.nonneg φ)
    (ruelleRightEigenvector_pos hM φ) (mulVec_ruelleRightEigenvector hM φ)

/-- Every complex spectral value `ζ ≠ λ(M, φ)` of primitive `ruelleMatrix M φ` has `‖ζ‖ < λ`. -/
theorem IsPrimitive.norm_lt_ruelleEigenvalue_of_mem_spectrum [DecidableEq α]
    (hM : M.IsPrimitive) (φ : α × α → ℝ) {ζ : ℂ}
    (hζ : ζ ∈ spectrum ℂ ((Matrix.ruelleMatrix M φ).map (↑) : Matrix α α ℂ))
    (hζ_ne : ζ ≠ ruelleEigenvalue hM.isIrreducible φ) :
    ‖ζ‖ < ruelleEigenvalue hM.isIrreducible φ :=
  (hM.ruelleMatrix φ).norm_lt_of_mem_spectrum (ruelleRightEigenvector_pos hM.isIrreducible φ)
    (mulVec_ruelleRightEigenvector hM.isIrreducible φ) hζ hζ_ne

/-- Entrywise monotonicity of `ruelleEigenvalue hM` with respect to the potential. -/
theorem ruelleEigenvalue_mono (hM : M.IsIrreducible) {φ ψ : α × α → ℝ}
    (hφψ : ∀ i j, φ (i, j) ≤ ψ (i, j)) : ruelleEigenvalue hM φ ≤ ruelleEigenvalue hM ψ := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  set r₁ := ruelleRightEigenvector hM φ
  have hr₁_ne : r₁ ≠ 0 := fun h ↦ (ruelleRightEigenvector_pos hM φ i₀).ne' (congrFun h i₀)
  have hle : ruelleEigenvalue hM φ • r₁ ≤ ruelleMatrix M ψ *ᵥ r₁ := fun i ↦ by
    rw [← mulVec_ruelleRightEigenvector hM φ]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hφψ i j)) (hM.nonneg i j))
      (ruelleRightEigenvector_pos hM φ j).le
  exact le_of_smul_le_mulVec (ruelleMatrix_nonneg hM.nonneg ψ)
    (ruelleRightEigenvector_pos hM ψ) (mulVec_ruelleRightEigenvector hM ψ).le
    (fun i ↦ (ruelleRightEigenvector_pos hM φ i).le) hr₁_ne hle

/-- Entrywise monotonicity of `spectralPressure hM` with respect to the potential. -/
theorem spectralPressure_mono (hM : M.IsIrreducible) {φ ψ : α × α → ℝ}
    (hφψ : ∀ i j, φ (i, j) ≤ ψ (i, j)) : spectralPressure hM φ ≤ spectralPressure hM ψ :=
  Real.log_le_log (ruelleEigenvalue_pos hM φ) (ruelleEigenvalue_mono hM hφψ)

/-- Adding a constant `c` to the potential scales `ruelleEigenvalue hM φ` by `exp c`. -/
theorem ruelleEigenvalue_add_const (hM : M.IsIrreducible) (φ : α × α → ℝ) (c : ℝ) :
    ruelleEigenvalue hM (fun p ↦ φ p + c) = ruelleEigenvalue hM φ * Real.exp c := by
  set r := ruelleRightEigenvector hM φ
  have heig : ruelleMatrix M (fun p ↦ φ p + c) *ᵥ r = (ruelleEigenvalue hM φ * Real.exp c) • r := by
    ext i
    have hpull : (ruelleMatrix M (fun p ↦ φ p + c) *ᵥ r) i =
        Real.exp c * (ruelleMatrix M φ *ᵥ r) i := by
      simp only [mulVec, dotProduct, ruelleMatrix_apply, Real.exp_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, mulVec_ruelleRightEigenvector hM φ, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]; ring
  exact ((eq_ruelleEigenvalue_and_rightEigenvector_of_nonneg hM (fun p ↦ φ p + c)
    (fun i ↦ (ruelleRightEigenvector_pos hM φ i).le) (sum_ruelleRightEigenvector hM φ)
    heig).1).symm

/-- Constant-shift equivariance `P_spec(M, φ + c) = P_spec(M, φ) + c`. -/
theorem spectralPressure_add_const (hM : M.IsIrreducible) (φ : α × α → ℝ) (c : ℝ) :
    spectralPressure hM (fun p ↦ φ p + c) = spectralPressure hM φ + c := by
  rw [spectralPressure_def, ruelleEigenvalue_add_const,
    Real.log_mul (ruelleEigenvalue_pos hM φ).ne' (Real.exp_ne_zero c), Real.log_exp,
    spectralPressure_def]

/-- Coboundary invariance of `ruelleEigenvalue`: adding `u j - u i` leaves `λ(M, φ)` unchanged. -/
theorem ruelleEigenvalue_add_coboundary (hM : M.IsIrreducible) (φ : α × α → ℝ) (u : α → ℝ) :
    ruelleEigenvalue hM (fun p ↦ φ p + u p.2 - u p.1) = ruelleEigenvalue hM φ := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  set v : α → ℝ := fun i ↦ Real.exp (-u i) * ruelleRightEigenvector hM φ i
  have hv_pos (i) : 0 < v i := mul_pos (Real.exp_pos (-u i)) (ruelleRightEigenvector_pos hM φ i)
  have hv_ne : v ≠ 0 := fun h ↦ (hv_pos i₀).ne' (congrFun h i₀)
  have heig : ruelleMatrix M (fun p ↦ φ p + u p.2 - u p.1) *ᵥ v = ruelleEigenvalue hM φ • v := by
    ext i
    have hpull : (ruelleMatrix M (fun p ↦ φ p + u p.2 - u p.1) *ᵥ v) i =
        Real.exp (-u i) * (ruelleMatrix M φ *ᵥ ruelleRightEigenvector hM φ) i := by
      simp only [mulVec, dotProduct, ruelleMatrix_apply, v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : Real.exp (φ (i, j) + u j - u i) * Real.exp (-u j) =
          Real.exp (-u i) * Real.exp (φ (i, j)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination M i j * ruelleRightEigenvector hM φ j * hexp
    rw [hpull, mulVec_ruelleRightEigenvector hM φ]
    simp only [Pi.smul_apply, smul_eq_mul, v]; ring
  exact (eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg hM _ (fun i ↦ (hv_pos i).le)
    hv_ne heig).symm

/-- Coboundary invariance of `spectralPressure`: adding `u j - u i` leaves `P_spec(M, φ)` fixed. -/
theorem spectralPressure_add_coboundary (hM : M.IsIrreducible) (φ : α × α → ℝ) (u : α → ℝ) :
    spectralPressure hM (fun p ↦ φ p + u p.2 - u p.1) = spectralPressure hM φ := by
  rw [spectralPressure_def, ruelleEigenvalue_add_coboundary, spectralPressure_def]

/-- Global convexity of `φ ↦ spectralPressure hM φ` on `Set.univ : Set (α × α → ℝ)`. -/
theorem convexOn_univ_spectralPressure (hM : M.IsIrreducible) :
    ConvexOn ℝ Set.univ (fun φ : α × α → ℝ ↦ spectralPressure hM φ) := by
  refine ⟨convex_univ, fun φ _ ψ _ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_smul, zero_add] at hab ⊢; rw [hab, one_smul, one_smul]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [zero_smul, add_zero] at hab ⊢; rw [hab, one_smul, one_smul]
  obtain ⟨i₀⟩ := ‹Nonempty α›
  set r₁ := ruelleRightEigenvector hM φ
  set r₂ := ruelleRightEigenvector hM ψ
  have hlam₁ : 0 < ruelleEigenvalue hM φ := ruelleEigenvalue_pos hM φ
  have hlam₂ : 0 < ruelleEigenvalue hM ψ := ruelleEigenvalue_pos hM ψ
  set v : α → ℝ := fun i ↦ r₁ i ^ a * r₂ i ^ b
  have hv_pos : ∀ i, 0 < v i := fun i ↦ mul_pos
    (Real.rpow_pos_of_pos (ruelleRightEigenvector_pos hM φ i) a)
    (Real.rpow_pos_of_pos (ruelleRightEigenvector_pos hM ψ i) b)
  have hpq : (a⁻¹).HolderConjugate (b⁻¹) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by rw [inv_inv, inv_inv, hab]⟩
  have hmulVec_le : ruelleMatrix M (a • φ + b • ψ) *ᵥ v ≤
      (ruelleEigenvalue hM φ ^ a * ruelleEigenvalue hM ψ ^ b) • v := fun i ↦ by
    set f : α → ℝ := fun j ↦ (ruelleMatrix M φ i j * r₁ j) ^ a
    set g : α → ℝ := fun j ↦ (ruelleMatrix M ψ i j * r₂ j) ^ b
    have hA_nn : ∀ j, 0 ≤ ruelleMatrix M φ i j * r₁ j := fun j ↦
      mul_nonneg (ruelleMatrix_nonneg hM.nonneg φ i j) (ruelleRightEigenvector_pos hM φ j).le
    have hB_nn : ∀ j, 0 ≤ ruelleMatrix M ψ i j * r₂ j := fun j ↦
      mul_nonneg (ruelleMatrix_nonneg hM.nonneg ψ i j) (ruelleRightEigenvector_pos hM ψ j).le
    have hterm : ∀ j, ruelleMatrix M (a • φ + b • ψ) i j * v j = f j * g j := fun j ↦ by
      have hM_split : M i j = M i j ^ a * M i j ^ b := by
        rw [← Real.rpow_add' (hM.nonneg i j) (by linarith), hab, Real.rpow_one]
      have hexp_split : Real.exp ((a • φ + b • ψ) (i, j)) =
          Real.exp (φ (i, j)) ^ a * Real.exp (ψ (i, j)) ^ b := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
          Real.log_exp, Real.log_exp, mul_comm (φ (i, j)) a, mul_comm (ψ (i, j)) b]
      have hmexp (χ : α × α → ℝ) := mul_nonneg (hM.nonneg i j) (Real.exp_nonneg (χ (i, j)))
      simp only [f, g, v, ruelleMatrix_apply]
      rw [Real.mul_rpow (hmexp φ) (ruelleRightEigenvector_pos hM φ j).le,
        Real.mul_rpow (hmexp ψ) (ruelleRightEigenvector_pos hM ψ j).le,
        Real.mul_rpow (hM.nonneg i j) (Real.exp_nonneg _),
        Real.mul_rpow (hM.nonneg i j) (Real.exp_nonneg _), hexp_split]
      conv_lhs => rw [hM_split]
      ring
    have hf_pow : ∀ j, f j ^ a⁻¹ = ruelleMatrix M φ i j * r₁ j := fun j ↦ by
      simp only [f, ← Real.rpow_mul (hA_nn j), mul_inv_cancel₀ ha_pos.ne', Real.rpow_one]
    have hg_pow : ∀ j, g j ^ b⁻¹ = ruelleMatrix M ψ i j * r₂ j := fun j ↦ by
      simp only [g, ← Real.rpow_mul (hB_nn j), mul_inv_cancel₀ hb_pos.ne', Real.rpow_one]
    calc (ruelleMatrix M (a • φ + b • ψ) *ᵥ v) i
      _ = ∑ j : α, f j * g j := by simp only [mulVec, dotProduct, hterm]
      _ ≤ (∑ j : α, f j ^ a⁻¹) ^ (1 / a⁻¹) * (∑ j : α, g j ^ b⁻¹) ^ (1 / b⁻¹) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
          (fun j _ ↦ Real.rpow_nonneg (hA_nn j) a) (fun j _ ↦ Real.rpow_nonneg (hB_nn j) b)
      _ = ((ruelleMatrix M φ *ᵥ r₁) i) ^ a * ((ruelleMatrix M ψ *ᵥ r₂) i) ^ b := by
        simp only [one_div, inv_inv, hf_pow, hg_pow, mulVec, dotProduct]
      _ = ((ruelleEigenvalue hM φ ^ a * ruelleEigenvalue hM ψ ^ b) • v) i := by
        rw [mulVec_ruelleRightEigenvector hM φ, mulVec_ruelleRightEigenvector hM ψ]
        simp only [Pi.smul_apply, smul_eq_mul, v,
          Real.mul_rpow hlam₁.le (ruelleRightEigenvector_pos hM φ i).le,
          Real.mul_rpow hlam₂.le (ruelleRightEigenvector_pos hM ψ i).le]; ring
  have hr₃_ne : ruelleRightEigenvector hM (a • φ + b • ψ) ≠ 0 := fun h ↦
    (ruelleRightEigenvector_pos hM (a • φ + b • ψ) i₀).ne' (congrFun h i₀)
  have hlam_le := le_of_smul_le_mulVec (ruelleMatrix_nonneg hM.nonneg _) hv_pos hmulVec_le
    (fun i ↦ (ruelleRightEigenvector_pos hM _ i).le) hr₃_ne
    (mulVec_ruelleRightEigenvector hM (a • φ + b • ψ)).ge
  have hlog := Real.log_le_log (ruelleEigenvalue_pos hM (a • φ + b • ψ)) hlam_le
  rw [Real.log_mul (Real.rpow_pos_of_pos hlam₁ a).ne' (Real.rpow_pos_of_pos hlam₂ b).ne',
    Real.log_rpow hlam₁, Real.log_rpow hlam₂, ← spectralPressure_def, ← spectralPressure_def,
    ← spectralPressure_def] at hlog
  simpa only [smul_eq_mul] using hlog

/-- Entrywise nonnegativity of `doobTransitionMatrix hM φ`. -/
theorem doobTransitionMatrix_nonneg (hM : M.IsIrreducible) (φ : α × α → ℝ) (i j : α) :
    0 ≤ doobTransitionMatrix hM φ i j := div_nonneg
    (mul_nonneg (ruelleMatrix_nonneg hM.nonneg φ i j) (ruelleRightEigenvector_pos hM φ j).le)
    (mul_pos (ruelleEigenvalue_pos hM φ) (ruelleRightEigenvector_pos hM φ i)).le

/-- Strict positivity equivalence `0 < doobTransitionMatrix hM φ i j ↔ 0 < M i j`. -/
@[grind =] theorem doobTransitionMatrix_pos_iff (hM : M.IsIrreducible) (φ : α × α → ℝ)
    (i j : α) : 0 < doobTransitionMatrix hM φ i j ↔ 0 < M i j := by
  have hden := mul_pos (ruelleEigenvalue_pos hM φ) (ruelleRightEigenvector_pos hM φ i)
  rw [doobTransitionMatrix_apply, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_right (ruelleRightEigenvector_pos hM φ j), ruelleMatrix_pos_iff]

/-- Zero-entry equivalence `doobTransitionMatrix hM φ i j = 0 ↔ M i j = 0`. -/
@[grind =] theorem doobTransitionMatrix_eq_zero_iff (hM : M.IsIrreducible)
    (φ : α × α → ℝ) (i j : α) : doobTransitionMatrix hM φ i j = 0 ↔ M i j = 0 := by
  refine ⟨fun h ↦ le_antisymm (not_lt.mp ?_) (hM.nonneg i j),
    fun h ↦ by simp [doobTransitionMatrix_apply, h]⟩
  rw [← doobTransitionMatrix_pos_iff hM φ i j, h]; exact lt_irrefl 0

/-- The Doob–Ruelle stochastic transition matrix `doobTransitionMatrix hM φ` is irreducible. -/
theorem isIrreducible_doobTransitionMatrix (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    (doobTransitionMatrix hM φ).IsIrreducible := isIrreducible_of_pos_iff
  (doobTransitionMatrix_nonneg hM φ) (fun i j ↦ (doobTransitionMatrix_pos_iff hM φ i j).symm) hM

/-- Row-stochasticity of `doobTransitionMatrix hM φ`: every row sums to `1`. -/
theorem sum_doobTransitionMatrix_eq_one (hM : M.IsIrreducible) (φ : α × α → ℝ) (i : α) :
    ∑ j : α, doobTransitionMatrix hM φ i j = 1 := by
  have hden := mul_ne_zero (ruelleEigenvalue_pos hM φ).ne' (ruelleRightEigenvector_pos hM φ i).ne'
  have hnum : ∑ j : α, ruelleMatrix M φ i j * ruelleRightEigenvector hM φ j =
      ruelleEigenvalue hM φ * ruelleRightEigenvector hM φ i := by
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
      congrFun (mulVec_ruelleRightEigenvector hM φ) i
  simp_rw [doobTransitionMatrix_apply, ← Finset.sum_div, hnum, div_self hden]

/-- `doobTransitionMatrix hM φ *ᵥ f` equals `(λ(M, φ))⁻¹` times the Doob `h`-transform. -/
theorem mulVec_doobTransitionMatrix_eq_doobTransform (hM : M.IsIrreducible)
    (φ : α × α → ℝ) (f : α → ℝ) :
    doobTransitionMatrix hM φ *ᵥ f = (ruelleEigenvalue hM φ)⁻¹ •
      MeasureTheory.doobTransform (ruelleOp M φ) (ruelleRightEigenvector hM φ) f := by
  ext i; simp only [mulVec, dotProduct, doobTransitionMatrix_apply, ruelleMatrix_apply,
    Pi.smul_apply, smul_eq_mul, MeasureTheory.doobTransform_apply, ruelleOp_apply]
  rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The linear operator `f ↦ doobTransitionMatrix hM φ *ᵥ f` is a Markov operator on `Set.univ`. -/
theorem isMarkovOperatorOn_univ_mulVec_doobTransitionMatrix (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    MeasureTheory.IsMarkovOperatorOn Set.univ (fun f ↦ doobTransitionMatrix hM φ *ᵥ f) := by
  set L' : (α → ℝ) → (α → ℝ) := fun g ↦ (ruelleEigenvalue hM φ)⁻¹ • ruelleOp M φ g
  have hdoob : (fun f ↦ doobTransitionMatrix hM φ *ᵥ f) =
      MeasureTheory.doobTransform L' (ruelleRightEigenvector hM φ) := by
    ext f i; rw [mulVec_doobTransitionMatrix_eq_doobTransform, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.doobTransform_apply, MeasureTheory.doobTransform_apply]
    simp only [L', Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [hdoob]
  refine (MeasureTheory.isMarkovOperatorOn_doobTransform_iff
    (fun f g x _ ↦ ?_) (fun c f x _ ↦ ?_) (fun f g hfg x _ ↦ ?_)
    (fun x _ ↦ ruelleRightEigenvector_pos hM φ x)).mpr (fun x _ ↦ ?_)
  · simp only [L', ruelleOp_add, smul_add, Pi.add_apply]
  · simp only [L', ruelleOp_smul, Pi.smul_apply, smul_eq_mul]; ring
  · exact mul_le_mul_of_nonneg_left
      (ruelleOp_mono hM.nonneg φ (fun y ↦ hfg y (Set.mem_univ y)) x)
      (inv_nonneg.mpr (ruelleEigenvalue_pos hM φ).le)
  · simp only [L', ruelleOp_def, mulVec_ruelleRightEigenvector, smul_smul,
      inv_mul_cancel₀ (ruelleEigenvalue_pos hM φ).ne', one_smul]

/-- Matrix-power conjugacy `(Q ^ n) i j = (L ^ n) i j * r j / (λ ^ n * r i)`. -/
theorem pow_doobTransitionMatrix_apply [DecidableEq α] (hM : M.IsIrreducible)
    (φ : α × α → ℝ) (n : ℕ) (i j : α) :
    (doobTransitionMatrix hM φ ^ n) i j =
      (ruelleMatrix M φ ^ n) i j * ruelleRightEigenvector hM φ j /
        (ruelleEigenvalue hM φ ^ n * ruelleRightEigenvector hM φ i) := by
  have hlam : ruelleEigenvalue hM φ ≠ 0 := (ruelleEigenvalue_pos hM φ).ne'
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_mul, Matrix.one_apply]
    split_ifs with hij
    · subst hij; rw [one_mul, div_self (ruelleRightEigenvector_pos hM φ i).ne']
    · simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih i l, doobTransitionMatrix_apply, pow_succ]
    have hri := (ruelleRightEigenvector_pos hM φ i).ne'
    have hrl := (ruelleRightEigenvector_pos hM φ l).ne'
    have hpow : ruelleEigenvalue hM φ ^ k ≠ 0 := pow_ne_zero k hlam
    field_simp

/-- Coordinatewise strict positivity of `gibbsStationaryVec hM φ`. -/
theorem gibbsStationaryVec_pos (hM : M.IsIrreducible) (φ : α × α → ℝ) (i : α) :
    0 < gibbsStationaryVec hM φ i := mul_pos (ruelleLeftEigenvector_pos hM φ i)
  (ruelleRightEigenvector_pos hM φ i)

/-- Total mass normalization `∑ i, gibbsStationaryVec hM φ i = 1`. -/
theorem sum_gibbsStationaryVec_eq_one (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    ∑ i : α, gibbsStationaryVec hM φ i = 1 := sum_ruelleLeftEigenvector_mul_right hM φ

/-- `gibbsStationaryVec hM φ` is a probability simplex weight on `Finset.univ`. -/
theorem isSimplexWeightOn_univ_gibbsStationaryVec (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    (Finset.univ : Finset α).IsSimplexWeightOn (gibbsStationaryVec hM φ) :=
  Finset.isSimplexWeightOn_iff.mpr
    ⟨fun i _ ↦ (gibbsStationaryVec_pos hM φ i).le, sum_gibbsStationaryVec_eq_one hM φ⟩

/-- Left stationarity of `gibbsStationaryVec hM φ` under `doobTransitionMatrix hM φ`. -/
@[simp] theorem vecMul_gibbsStationaryVec (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    gibbsStationaryVec hM φ ᵥ* doobTransitionMatrix hM φ = gibbsStationaryVec hM φ := by
  ext j
  have hlam : ruelleEigenvalue hM φ ≠ 0 := (ruelleEigenvalue_pos hM φ).ne'
  have hterm : ∀ i : α, gibbsStationaryVec hM φ i * doobTransitionMatrix hM φ i j =
      ruelleLeftEigenvector hM φ i * ruelleMatrix M φ i j *
        (ruelleRightEigenvector hM φ j / ruelleEigenvalue hM φ) := fun i ↦ by
    have hri := (ruelleRightEigenvector_pos hM φ i).ne'
    rw [gibbsStationaryVec_apply, doobTransitionMatrix_apply]; field_simp
  have hleft := congrFun (vecMul_ruelleLeftEigenvector hM φ) j
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hleft ⊢
  simp_rw [hterm, ← Finset.sum_mul, hleft, gibbsStationaryVec_apply]; field_simp

/-- Transpose stationarity of `gibbsStationaryVec hM φ` under `doobTransitionMatrix hM φ`. -/
@[simp] theorem transpose_mulVec_gibbsStationaryVec (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    (doobTransitionMatrix hM φ)ᵀ *ᵥ gibbsStationaryVec hM φ = gibbsStationaryVec hM φ := by
  rw [mulVec_transpose, vecMul_gibbsStationaryVec]

/-- Uniqueness of the stationary probability vector (`w ᵥ* Q = w`). -/
theorem eq_gibbsStationaryVec_of_vecMul (hM : M.IsIrreducible) (φ : α × α → ℝ)
    {w : α → ℝ} (hw : 0 ≤ w) (hsum : ∑ i, w i = 1)
    (hstat : w ᵥ* doobTransitionMatrix hM φ = w) : w = gibbsStationaryVec hM φ := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hsum
  have hQ_irr := (isIrreducible_doobTransitionMatrix hM φ).transpose
  have hπ_eig : (doobTransitionMatrix hM φ)ᵀ *ᵥ gibbsStationaryVec hM φ =
      (1 : ℝ) • gibbsStationaryVec hM φ := by rw [one_smul, transpose_mulVec_gibbsStationaryVec]
  have hw_eig : (doobTransitionMatrix hM φ)ᵀ *ᵥ w = (1 : ℝ) • w := by
    rw [mulVec_transpose, one_smul, hstat]
  obtain ⟨c, _, rfl⟩ := hQ_irr.exists_pos_eq_smul_of_mulVec_eq_smul
    (gibbsStationaryVec_pos hM φ) hπ_eig hw hw0 hw_eig
  have hc : c = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_gibbsStationaryVec_eq_one, mul_one] using hsum
  rw [hc, one_smul]

/-- Logarithmic coboundary decomposition of `doobTransitionMatrix hM φ i j` when `M i j = 1`. -/
theorem log_doobTransitionMatrix_of_eq_one (hM : M.IsIrreducible) (φ : α × α → ℝ)
    {i j : α} (hij : M i j = 1) :
    Real.log (doobTransitionMatrix hM φ i j) =
      φ (i, j) + Real.log (ruelleRightEigenvector hM φ j) -
        Real.log (ruelleRightEigenvector hM φ i) - spectralPressure hM φ := by
  have hrj := (ruelleRightEigenvector_pos hM φ j).ne'
  have hri := (ruelleRightEigenvector_pos hM φ i).ne'
  have hlam := (ruelleEigenvalue_pos hM φ).ne'
  rw [doobTransitionMatrix_apply, ruelleMatrix_apply, hij, one_mul,
    Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hrj) (mul_ne_zero hlam hri),
    Real.log_mul (Real.exp_ne_zero _) hrj, Real.log_mul hlam hri, Real.log_exp,
    spectralPressure_def]
  ring

/-- Trajectory telescoping product identity along unit-weight transitions `M_{w_k, w_{k+1}} = 1`. -/
theorem gibbsStationaryVec_mul_prod_doobTransitionMatrix (hM : M.IsIrreducible) (φ : α × α → ℝ)
    {n : ℕ} (w : Fin (n + 1) → α) (hw : ∀ k : Fin n, M (w k.castSucc) (w k.succ) = 1) :
    gibbsStationaryVec hM φ (w 0) *
        ∏ k : Fin n, doobTransitionMatrix hM φ (w k.castSucc) (w k.succ) =
      ruelleLeftEigenvector hM φ (w 0) * ruelleRightEigenvector hM φ (w (Fin.last n)) *
        Real.exp ((∑ k : Fin n, φ (w k.castSucc, w k.succ)) -
          (n : ℝ) * spectralPressure hM φ) := by
  induction n with
  | zero => simp [gibbsStationaryVec_apply]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.succ_castSucc]
    have hpre := ih (fun k ↦ w k.castSucc) fun k ↦ by
      simpa only [Fin.succ_castSucc] using hw k.castSucc
    simp only [Fin.castSucc_zero] at hpre
    rw [hpre, doobTransitionMatrix_apply, ruelleMatrix_apply, hw (Fin.last m), one_mul,
      ← exp_spectralPressure, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    set S := ∑ k : Fin m, φ (w k.castSucc.castSucc, w k.succ.castSucc)
    set P := spectralPressure hM φ
    set a := φ (w (Fin.last m).castSucc, w (Fin.last (m + 1)))
    have hrm := (ruelleRightEigenvector_pos hM φ (w (Fin.last m).castSucc)).ne'
    have hexpP := Real.exp_ne_zero P
    have hexp : Real.exp (S - (m : ℝ) * P) * Real.exp a / Real.exp P =
        Real.exp ((S + a) - ((m + 1 : ℕ) : ℝ) * P) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; push_cast; ring
    rw [← hexp]; field_simp

end SpectralAndDoob

section PartitionFunction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `n`-step Ruelle partition function `Z_n(M, φ) := ∑ i, ∑ j, (ruelleMatrix M φ ^ n) i j`. -/
noncomputable def ruellePartitionFunction (M : Matrix α α ℝ) (φ : α × α → ℝ) (n : ℕ) : ℝ :=
  ∑ i : α, ∑ j : α, (ruelleMatrix M φ ^ n) i j

/-- Definitional unfolding of `ruellePartitionFunction`. -/
lemma ruellePartitionFunction_def (M : Matrix α α ℝ) (φ : α × α → ℝ) (n : ℕ) :
    ruellePartitionFunction M φ n = ∑ i : α, ∑ j : α, (ruelleMatrix M φ ^ n) i j := rfl

section NonemptyPartition

variable [Nonempty α] {M : Matrix α α ℝ}

/-- Uniform lower bound on the `i`-th row sum of `ruelleMatrix M φ ^ n`. -/
theorem sum_pow_ruelleMatrix_ge (hM : M.IsIrreducible) (φ : α × α → ℝ) (n : ℕ) (i : α) :
    ruelleRightEigenvector hM φ i /
        Finset.univ.sup' Finset.univ_nonempty (ruelleRightEigenvector hM φ) *
        ruelleEigenvalue hM φ ^ n ≤
      ∑ j : α, (ruelleMatrix M φ ^ n) i j := by
  set r := ruelleRightEigenvector hM φ
  have hpow := congrFun (pow_mulVec_eq_pow_smul (mulVec_ruelleRightEigenvector hM φ) n) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hpow
  have hle : ruelleEigenvalue hM φ ^ n * r i ≤
      (∑ j : α, (ruelleMatrix M φ ^ n) i j) * Finset.univ.sup' Finset.univ_nonempty r := by
    rw [← hpow, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' r (Finset.mem_univ j))
      (pow_apply_nonneg (ruelleMatrix_nonneg hM.nonneg φ) n i j)
  rwa [div_mul_eq_mul_div, div_le_iff₀ (ruelleRightEigenvector_sup'_pos hM φ), mul_comm (r i)]

/-- Uniform upper bound on the `i`-th row sum of `ruelleMatrix M φ ^ n`. -/
theorem sum_pow_ruelleMatrix_le (hM : M.IsIrreducible) (φ : α × α → ℝ) (n : ℕ) (i : α) :
    ∑ j : α, (ruelleMatrix M φ ^ n) i j ≤
      ruelleRightEigenvector hM φ i /
        Finset.univ.inf' Finset.univ_nonempty (ruelleRightEigenvector hM φ) *
        ruelleEigenvalue hM φ ^ n := by
  set r := ruelleRightEigenvector hM φ
  have hpow := congrFun (pow_mulVec_eq_pow_smul (mulVec_ruelleRightEigenvector hM φ) n) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hpow
  have hle : (∑ j : α, (ruelleMatrix M φ ^ n) i j) * Finset.univ.inf' Finset.univ_nonempty r ≤
      ruelleEigenvalue hM φ ^ n * r i := by
    rw [← hpow, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (Finset.inf'_le r (Finset.mem_univ j))
      (pow_apply_nonneg (ruelleMatrix_nonneg hM.nonneg φ) n i j)
  rwa [div_mul_eq_mul_div, le_div_iff₀ (ruelleRightEigenvector_inf'_pos hM φ), mul_comm (r i)]

/-- Uniform lower bound on `ruellePartitionFunction M φ n`. -/
theorem ruellePartitionFunction_ge (hM : M.IsIrreducible) (φ : α × α → ℝ) (n : ℕ) :
    1 / Finset.univ.sup' Finset.univ_nonempty (ruelleRightEigenvector hM φ) *
        ruelleEigenvalue hM φ ^ n ≤
      ruellePartitionFunction M φ n := by
  have h1 : 1 / Finset.univ.sup' Finset.univ_nonempty (ruelleRightEigenvector hM φ) *
      ruelleEigenvalue hM φ ^ n = ∑ i : α, ruelleRightEigenvector hM φ i /
        Finset.univ.sup' Finset.univ_nonempty (ruelleRightEigenvector hM φ) *
        ruelleEigenvalue hM φ ^ n := by
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_ruelleRightEigenvector]
  rw [ruellePartitionFunction_def, h1]
  exact Finset.sum_le_sum fun i _ ↦ sum_pow_ruelleMatrix_ge hM φ n i

/-- Uniform upper bound on `ruellePartitionFunction M φ n`. -/
theorem ruellePartitionFunction_le (hM : M.IsIrreducible) (φ : α × α → ℝ) (n : ℕ) :
    ruellePartitionFunction M φ n ≤
      (Fintype.card α : ℝ) /
        Finset.univ.inf' Finset.univ_nonempty (ruelleRightEigenvector hM φ) *
        ruelleEigenvalue hM φ ^ n := by
  set r := ruelleRightEigenvector hM φ
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hsum : ∑ i : α, ∑ j : α, (ruelleMatrix M φ ^ n) i j ≤
      1 / rmin * ruelleEigenvalue hM φ ^ n := by
    have h1 : ∑ i : α, r i / rmin * ruelleEigenvalue hM φ ^ n =
        1 / rmin * ruelleEigenvalue hM φ ^ n := by
      rw [← Finset.sum_mul, ← Finset.sum_div, sum_ruelleRightEigenvector]
    exact (Finset.sum_le_sum fun i _ ↦ sum_pow_ruelleMatrix_le hM φ n i).trans_eq h1
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr Fintype.card_pos)
      (ruelleRightEigenvector_inf'_pos hM φ).le)
    (pow_nonneg (ruelleEigenvalue_pos hM φ).le n))

/-- Strict positivity of `ruellePartitionFunction M φ n` for every `n : ℕ`. -/
theorem ruellePartitionFunction_pos (hM : M.IsIrreducible) (φ : α × α → ℝ) (n : ℕ) :
    0 < ruellePartitionFunction M φ n := (mul_pos (one_div_pos.mpr
  (ruelleRightEigenvector_sup'_pos hM φ)) (pow_pos (ruelleEigenvalue_pos hM φ) n)).trans_le
  (ruellePartitionFunction_ge hM φ n)

/-- Exact logarithmic growth rate `log Z_n(M, φ) / n → spectralPressure hM φ` as `n → ∞`. -/
theorem tendsto_log_ruellePartitionFunction_div (hM : M.IsIrreducible) (φ : α × α → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (ruellePartitionFunction M φ n) / (n : ℝ))
      Filter.atTop (nhds (spectralPressure hM φ)) := by
  set c₁ : ℝ := 1 / Finset.univ.sup' Finset.univ_nonempty (ruelleRightEigenvector hM φ)
  set c₂ : ℝ := (Fintype.card α : ℝ) / Finset.univ.inf' Finset.univ_nonempty
    (ruelleRightEigenvector hM φ)
  have hc₁ : 0 < c₁ := one_div_pos.mpr (ruelleRightEigenvector_sup'_pos hM φ)
  have hc₂ : 0 < c₂ := div_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (ruelleRightEigenvector_inf'_pos hM φ)
  have hlam : 0 < ruelleEigenvalue hM φ := ruelleEigenvalue_pos hM φ
  have hlim (a : ℝ) :
      Filter.Tendsto (fun n : ℕ ↦ Real.log a / (n : ℝ) + spectralPressure hM φ)
        Filter.atTop (nhds (spectralPressure hM φ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.log a / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [zero_add] using h0.add tendsto_const_nhds
  have hlog_pow {c : ℝ} (hc : c ≠ 0) (n : ℕ) (hn : (n : ℝ) ≠ 0) :
      Real.log (c * ruelleEigenvalue hM φ ^ n) / (n : ℝ) =
        Real.log c / (n : ℝ) + spectralPressure hM φ := by
    rw [Real.log_mul hc (pow_ne_zero n hlam.ne'), Real.log_pow, ← spectralPressure_def,
      add_div, mul_div_cancel_left₀ _ hn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim c₁) (hlim c₂) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← hlog_pow hc₁.ne' n hn_pos.ne']
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos hc₁ (pow_pos hlam n)) (ruellePartitionFunction_ge hM φ n)) hn_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← hlog_pow hc₂.ne' n hn_pos.ne']
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (ruellePartitionFunction_pos hM φ n) (ruellePartitionFunction_le hM φ n))
      hn_pos.le

end NonemptyPartition

end PartitionFunction

section TransferWitnesses

/-- For the all-ones matrix and `φ (i, j) = ψ i`, `ruelleEigenvalue` equals `∑ i, exp (ψ i)`. -/
theorem ruelleEigenvalue_ones_eq_sum_exp {α : Type*} [Fintype α] [Nonempty α] (ψ : α → ℝ)
    (hJ : (Matrix.of fun _ _ : α ↦ (1 : ℝ)).IsIrreducible := isIrreducible_ones) :
    ruelleEigenvalue hJ (fun p ↦ ψ p.1) = ∑ i : α, Real.exp (ψ i) := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  set v : α → ℝ := fun i ↦ Real.exp (ψ i)
  have hv_ne : v ≠ 0 := fun h ↦ (Real.exp_pos (ψ i₀)).ne' (congrFun h i₀)
  have heig : ruelleMatrix (Matrix.of fun _ _ : α ↦ (1 : ℝ)) (fun p ↦ ψ p.1) *ᵥ v =
      (∑ j : α, Real.exp (ψ j)) • v := by
    ext i; simp only [mulVec, dotProduct, ruelleMatrix_apply, of_apply, one_mul, v,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_comm]
  exact (eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg hJ (fun p ↦ ψ p.1)
    (fun i ↦ Real.exp_nonneg (ψ i)) hv_ne heig).symm

/-- For the all-ones matrix and `φ (i, j) = ψ i`, `spectralPressure` is `univ.logSumExp ψ`. -/
theorem spectralPressure_ones_eq_logSumExp {α : Type*} [Fintype α] [Nonempty α] (ψ : α → ℝ)
    (hJ : (Matrix.of fun _ _ : α ↦ (1 : ℝ)).IsIrreducible := isIrreducible_ones) :
    spectralPressure hJ (fun p ↦ ψ p.1) = (Finset.univ : Finset α).logSumExp ψ := by
  rw [spectralPressure_def, ruelleEigenvalue_ones_eq_sum_exp, Finset.logSumExp_def]

/-- The `2 × 2` golden-mean adjacency matrix on `Fin 2` forbidding only `(1, 1)`. -/
def goldenMeanMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (0 : ℝ) else 1

/-- Definitional unfolding of `goldenMeanMatrix`. -/
lemma goldenMeanMatrix_def :
    goldenMeanMatrix = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (0 : ℝ) else 1 := rfl

/-- Entrywise evaluation of `goldenMeanMatrix`. -/
@[simp, grind =] lemma goldenMeanMatrix_apply (i j : Fin 2) :
    goldenMeanMatrix i j = if i = 1 ∧ j = 1 then (0 : ℝ) else 1 := rfl

/-- The golden-mean adjacency matrix `goldenMeanMatrix` is primitive (since `G ^ 2 > 0`). -/
theorem isPrimitive_goldenMeanMatrix : goldenMeanMatrix.IsPrimitive := by
  refine ⟨fun i j ↦ ?_, 2, by norm_num, fun i j ↦ ?_⟩
  · rw [goldenMeanMatrix_apply]; split_ifs <;> norm_num
  · rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [goldenMeanMatrix_apply]

/-- The golden-mean adjacency matrix `goldenMeanMatrix` is irreducible. -/
theorem isIrreducible_goldenMeanMatrix : goldenMeanMatrix.IsIrreducible :=
  isPrimitive_goldenMeanMatrix.isIrreducible

/-- The Perron root of `goldenMeanMatrix` at zero potential equals `(1 + √5) / 2`. -/
theorem ruelleEigenvalue_goldenMeanMatrix_zero
    (hG : goldenMeanMatrix.IsIrreducible := isIrreducible_goldenMeanMatrix) :
    ruelleEigenvalue hG 0 = (1 + Real.sqrt 5) / 2 := by
  let g : ℝ := (1 + Real.sqrt 5) / 2
  have hg_pos : 0 < g := by positivity
  have hg_sq : g * g = g + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [g]; nlinarith
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then g else 1
  have hv_nn : 0 ≤ v := fun i ↦ by fin_cases i <;> dsimp [v] <;> linarith
  have hv_ne : v ≠ 0 := fun h ↦ by have h1 := congrFun h 1; norm_num [v] at h1
  have heig : ruelleMatrix goldenMeanMatrix 0 *ᵥ v = g • v := by
    rw [ruelleMatrix_zero_potential]; ext i
    rw [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp [v] <;> norm_num [goldenMeanMatrix_apply]
    linarith [hg_sq]
  exact (eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg hG 0 hv_nn hv_ne heig).symm

/-- The golden-mean zero-potential spectral pressure lies strictly in `(0, log 2)`. -/
theorem spectralPressure_goldenMeanMatrix_zero_mem_Ioo
    (hG : goldenMeanMatrix.IsIrreducible := isIrreducible_goldenMeanMatrix) :
    spectralPressure hG 0 ∈ Set.Ioo 0 (Real.log 2) := by
  rw [spectralPressure_def, ruelleEigenvalue_goldenMeanMatrix_zero]
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨Real.log_pos (by linarith), Real.log_lt_log (by linarith) (by linarith)⟩

/-- On `Fin 2`, some `M` has `ruelleMatrix M φ` irreducible but not primitive. -/
theorem exists_isIrreducible_and_not_isPrimitive_ruelleMatrix (φ : Fin 2 × Fin 2 → ℝ) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (ruelleMatrix M φ).IsIrreducible ∧ ¬ (ruelleMatrix M φ).IsPrimitive := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by dsimp [M]; split_ifs <;> norm_num
  have hM_sq : M ^ 2 = 1 := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_irr : M.IsIrreducible := by
    rw [isIrreducible_iff_exists_pow_pos hM_nn]; intro i j
    by_cases hij : i = j
    · subst hij; exact ⟨2, by norm_num, by rw [hM_sq]; simp⟩
    · exact ⟨1, by norm_num, by rw [pow_one]; simp [M, hij]⟩
  have hM_not_prim : ¬ M.IsPrimitive := by
    intro hprim; obtain ⟨k, _, hk⟩ := hprim.exists_pos_pow
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have h01 := hk 0 1; rw [pow_mul, hM_sq, one_pow] at h01; simp at h01
    · have h00 := hk 0 0; rw [pow_succ, pow_mul, hM_sq, one_pow, one_mul] at h00; simp [M] at h00
  exact ⟨M, hM_irr.ruelleMatrix φ, fun hprim ↦
    hM_not_prim ((isPrimitive_ruelleMatrix_iff hM_nn φ).mp hprim)⟩

end TransferWitnesses

end Matrix
