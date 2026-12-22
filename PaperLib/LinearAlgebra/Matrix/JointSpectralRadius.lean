module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

/-!
# Joint Spectral Radius and the Lagarias–Wang Finiteness Property

This module develops the Rota–Strang joint spectral radius `Matrix.jointSpectralRadius` for finite
real square matrices, norm-equivalence invariance across `Matrix.entryL1Norm` and the `L^∞`
operator norm `‖·‖` (`Matrix.Norms.Operator`), the Berger–Wang finite-word spectral lower bound,
and the Lagarias–Wang finiteness property `Matrix.HasJointSpectralFiniteness`.

## Main declarations

* Entrywise `ℓ¹` norm multiplicativity and `L^∞` operator-norm equivalence (extending
  `PaperLib.Analysis.Matrix.SparsityNorm`):
  `Matrix.entryL1Norm_eq_sum_of_nonneg`, `Matrix.entryL1Norm_mul_le`, `Matrix.entryL1Norm_one`,
  `Matrix.linfty_opNorm_le_entryL1Norm`, `Matrix.entryL1Norm_le_card_mul_linfty_opNorm`,
  `Matrix.isBounded_iff_bddAbove_linfty_opNorm`, `Matrix.isBounded_iff_bddAbove_entryL1Norm`.
* Word-product suprema:
  `Matrix.jointProductOpNormSup`, `Matrix.jointProductEntryL1Sup`, submultiplicativity,
  monotonicity, scaling, transpose invariance, and exact `Finset.sup'` formulas on finite sets.
* Rota–Strang joint spectral radius:
  `Matrix.jointSpectralRadius`, Fekete convergence `Matrix.tendsto_jointSpectralRadius_opNorm`,
  `Matrix.tendsto_jointSpectralRadius_entryL1Norm`, and
  `Matrix.tendsto_jointSpectralRadius_of_equiv_norm`, Rota–Strang infimum
  `Matrix.jointSpectralRadius_eq_iInf_opNorm`, singleton identity
  `Matrix.jointSpectralRadius_singleton`, Berger–Wang lower bound
  `Matrix.perronRoot_prod_rpow_le_jointSpectralRadius`, monotonicity, scaling, norm upper bounds,
  and transpose invariance `Matrix.jointSpectralRadius_image_transpose`.
* Lagarias–Wang finiteness property and zero-gap criterion:
  `Matrix.HasJointSpectralFiniteness`, `Matrix.hasJointSpectralFiniteness_singleton`,
  `Matrix.hasJointSpectralFiniteness_smul`, `Matrix.hasJointSpectralFiniteness_image_transpose`,
  `Matrix.hasJointSpectralFiniteness_of_le_perronRoot_prod`,
  `Matrix.hasJointSpectralFiniteness_of_mem_le_perronRoot`.
* Concrete `Fin 2` separation and sharpness witnesses:
  `Matrix.exists_fin_two_pair_perronRoot_zero_jointSpectralRadius_one`,
  `Matrix.jointSpectralRadius_single_zero_one_lt_entryL1Sup`,
  `Matrix.exists_bounded_nonempty_not_hasJointSpectralFiniteness`.

## References

* Derong Kong, Beibei Sun, Zhiqiang Wang, *Open dynamical systems with a moving hole*,
  arXiv:2505.02336 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix NNReal Pointwise Topology Matrix.Norms.Operator

namespace Matrix

/-! ### 1. Entrywise `ℓ¹` norm algebra and `L^∞` operator-norm equivalence -/

section EntryL1AndOpNorm

section Rectangular
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- For an entrywise nonnegative real matrix, `Matrix.entryL1Norm` equals the sum of entries. -/
theorem entryL1Norm_eq_sum_of_nonneg {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    M.entryL1Norm = ∑ i : m, ∑ j : n, M i j := by
  rw [entryL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hM i j)

/-- Submultiplicativity of `Matrix.entryL1Norm` under matrix multiplication. -/
theorem entryL1Norm_mul_le (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).entryL1Norm ≤ A.entryL1Norm * B.entryL1Norm := by
  rw [entryL1Norm_def, entryL1Norm_def, entryL1Norm_def]
  calc ∑ i : l, ∑ k : n, |(A * B) i k|
      = ∑ i : l, ∑ k : n, |∑ j : m, A i j * B j k| := by simp [Matrix.mul_apply]
    _ ≤ ∑ i : l, ∑ k : n, ∑ j : m, |A i j * B j k| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : l, ∑ j : m, |A i j| * ∑ k : n, |B j k| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [abs_mul, ← Finset.mul_sum]
    _ ≤ ∑ i : l, ∑ j : m, |A i j| * ∑ r : m, ∑ k : n, |B r k| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun r : m ↦ ∑ k : n, |B r k|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
            (abs_nonneg _)
    _ = (∑ i : l, ∑ j : m, |A i j|) * (∑ r : m, ∑ k : n, |B r k|) := by
        simp_rw [← Finset.sum_mul]

/-- The `L^∞` operator norm of a real matrix is bounded above by its entrywise `ℓ¹` norm. -/
theorem linfty_opNorm_le_entryL1Norm (M : Matrix m n ℝ) : ‖M‖ ≤ M.entryL1Norm := by
  rw [Matrix.linfty_opNorm_def]
  let c : ℝ≥0 := ⟨M.entryL1Norm, entryL1Norm_nonneg M⟩
  change ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (c : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe]
  change ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ M.entryL1Norm
  rw [NNReal.coe_sum, entryL1Norm_def]
  have hrow : (∑ j : n, (‖M i j‖₊ : ℝ)) = ∑ j : n, |M i j| :=
    Finset.sum_congr rfl fun j _ ↦ by rw [coe_nnNorm, Real.norm_eq_abs]
  rw [hrow]
  exact Finset.single_le_sum (f := fun r : m ↦ ∑ j : n, |M r j|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- The entrywise `ℓ¹` norm is bounded by `Fintype.card m * ‖M‖` under the `L^∞` operator norm. -/
theorem entryL1Norm_le_card_mul_linfty_opNorm (M : Matrix m n ℝ) :
    M.entryL1Norm ≤ Fintype.card m * ‖M‖ := by
  rw [entryL1Norm_def, Matrix.linfty_opNorm_def]
  calc ∑ i : m, ∑ j : n, |M i j|
      ≤ ∑ _i : m, ((Finset.univ.sup fun r : m ↦ ∑ j : n, ‖M r j‖₊ : ℝ≥0) : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrow : (∑ j : n, |M i j|) = ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [coe_nnNorm, Real.norm_eq_abs]
        rw [hrow, NNReal.coe_le_coe]
        exact Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖M r j‖₊) (Finset.mem_univ i)
    _ = Fintype.card m * ((Finset.univ.sup fun r : m ↦ ∑ j : n, ‖M r j‖₊ : ℝ≥0) : ℝ) := by
        simp

/-- A set of finite real matrices is `Bornology.IsBounded` (for the `L^∞` operator norm) iff its
image under `‖·‖` is bounded above. -/
theorem isBounded_iff_bddAbove_linfty_opNorm (S : Set (Matrix m n ℝ)) :
    Bornology.IsBounded S ↔ BddAbove ((fun M : Matrix m n ℝ ↦ ‖M‖) '' S) := by
  rw [isBounded_iff_forall_norm_le]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun _ ⟨M, hM, hEq⟩ ↦ hEq ▸ hC M hM⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun M hM ↦ hC ⟨M, hM, rfl⟩⟩⟩

/-- A set of finite real matrices is `Bornology.IsBounded` (for the `L^∞` operator norm) iff its
image under `Matrix.entryL1Norm` is bounded above. -/
theorem isBounded_iff_bddAbove_entryL1Norm (S : Set (Matrix m n ℝ)) :
    Bornology.IsBounded S ↔ BddAbove (Matrix.entryL1Norm '' S) := by
  rw [isBounded_iff_bddAbove_linfty_opNorm]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Fintype.card m * max C 0, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact (entryL1Norm_le_card_mul_linfty_opNorm M).trans
      (mul_le_mul_of_nonneg_left ((hC ⟨M, hM, rfl⟩).trans (le_max_left C 0)) (Nat.cast_nonneg _))
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact (linfty_opNorm_le_entryL1Norm M).trans (hC ⟨M, hM, rfl⟩)

/-- Upper-boundedness of a matrix set is equivalent under the `L^∞` operator norm and the
entrywise `ℓ¹` norm. -/
theorem bddAbove_linfty_opNorm_iff_bddAbove_entryL1Norm (S : Set (Matrix m n ℝ)) :
    BddAbove ((fun M : Matrix m n ℝ ↦ ‖M‖) '' S) ↔ BddAbove (Matrix.entryL1Norm '' S) := by
  rw [← isBounded_iff_bddAbove_linfty_opNorm, isBounded_iff_bddAbove_entryL1Norm]

end Rectangular

/-- Entrywise `ℓ¹` norm of the `ι × ι` identity matrix equals `Fintype.card ι`. -/
@[simp]
theorem entryL1Norm_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).entryL1Norm = Fintype.card ι := by
  rw [entryL1Norm_def]
  have hrow (i : ι) : (∑ j : ι, |(1 : Matrix ι ι ℝ) i j|) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.one_apply_ne hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [hrow]

end EntryL1AndOpNorm

/-! ### 2. Word-product suprema and submultiplicativity -/

section WordProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma list_ofFn_add {α : Type*} {k l : ℕ} (f : Fin (k + l) → α) :
    List.ofFn f =
      List.ofFn (fun r : Fin k ↦ f (Fin.castAdd l r)) ++
        List.ofFn (fun r : Fin l ↦ f (Fin.natAdd k r)) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simp [hik])]
    simp
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    rw [List.getElem_append_right (by simp [hki])]
    simp only [List.getElem_ofFn, List.length_ofFn]
    congr 1; ext; simp [Nat.add_sub_of_le hki]

private lemma list_ofFn_finCongr {α : Type*} {a b : ℕ} (h : a = b) (φ : Fin b → α) :
    List.ofFn (fun r : Fin a ↦ φ (finCongr h r)) = List.ofFn φ := by
  subst h; rfl

private lemma list_ofFn_map_transpose {k : ℕ} (f : Fin k → Matrix ι ι ℝ) :
    (List.ofFn fun r : Fin k ↦ (f r)ᵀ).prod = (List.ofFn fun r : Fin k ↦ f r.rev).prodᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih]
    have hrev : (List.ofFn fun r : Fin (k + 1) ↦ f r.rev) =
        (List.ofFn fun r : Fin k ↦ f r.rev.succ) ++ [f 0] := by
      rw [List.ofFn_succ']
      simp [Fin.rev_castSucc, Fin.rev_last]
    rw [hrev, List.prod_append, List.prod_singleton, Matrix.transpose_mul]

private lemma list_ofFn_smul {k : ℕ} (c : ℝ) (g : Fin k → Matrix ι ι ℝ) :
    (List.ofFn fun r : Fin k ↦ c • g r).prod = c ^ k • (List.ofFn g).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, pow_succ',
      smul_mul_smul_comm]

private lemma isBounded_smul_iff {c : ℝ} (hc : c ≠ 0) (S : Set (Matrix ι ι ℝ)) :
    Bornology.IsBounded (c • S) ↔ Bornology.IsBounded S := by
  rw [isBounded_iff_bddAbove_linfty_opNorm, isBounded_iff_bddAbove_linfty_opNorm]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / |c|, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    have hle : |c| * ‖A‖ ≤ C := by
      simpa [norm_smul, Real.norm_eq_abs] using hC ⟨c • A, ⟨A, hA, rfl⟩, rfl⟩
    exact (le_div_iff₀ (abs_pos.mpr hc)).mpr (by simpa [mul_comm] using hle)
  · rintro ⟨C, hC⟩
    refine ⟨|c| * max C 0, ?_⟩
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    dsimp only
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC ⟨A, hA, rfl⟩).trans (le_max_left C 0)) (abs_nonneg c)

private lemma isBounded_image_transpose_iff (S : Set (Matrix ι ι ℝ)) :
    Bornology.IsBounded (Matrix.transpose '' S) ↔ Bornology.IsBounded S := by
  rw [isBounded_iff_bddAbove_entryL1Norm, isBounded_iff_bddAbove_entryL1Norm]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ by simpa using hC ⟨Aᵀ, ⟨A, hA, rfl⟩, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun _ ⟨_, ⟨A, hA, rfl⟩, hEq⟩ ↦ hEq ▸ by simpa using hC ⟨A, hA, rfl⟩⟩⟩

private lemma bddAbove_opNorm_word_set {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) (k : ℕ) :
    BddAbove {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ‖(List.ofFn f).prod‖} := by
  obtain ⟨M, hM⟩ := (isBounded_iff_bddAbove_linfty_opNorm S).mp hS
  refine ⟨(max M 0) ^ k, ?_⟩
  rintro x ⟨_, _, _, f, hf, rfl⟩
  have hprod : ∀ {m : ℕ} (g : Fin m → Matrix ι ι ℝ), (∀ r, g r ∈ S) →
      ‖(List.ofFn g).prod‖ ≤ (max M 0) ^ m := by
    intro m g hg
    induction m with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, pow_zero]
      by_cases hι : Nonempty ι
      · simp
      · have hem : IsEmpty ι := not_nonempty_iff.mp hι
        have h1 : (1 : Matrix ι ι ℝ) = 0 := Subsingleton.elim _ _
        simp [h1]
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, pow_succ']
      refine (Matrix.linfty_opNorm_mul _ _).trans ?_
      exact mul_le_mul ((hM ⟨g 0, hg 0, rfl⟩).trans (le_max_left M 0))
        (ih (fun r ↦ g r.succ) (fun r ↦ hg r.succ)) (norm_nonneg _) (by positivity)
  exact hprod f hf

private noncomputable def wordNormSup (ν : Matrix ι ι ℝ → ℝ)
    (S : Set (Matrix ι ι ℝ)) (k : ℕ) : ℝ :=
  sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
    ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod}

private lemma wordNormSup_def (ν : Matrix ι ι ℝ → ℝ) (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    wordNormSup ν S k =
      sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
        ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod} := rfl

private lemma bddAbove_wordNormSup_set {ν : Matrix ι ι ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hν : ∀ M, ν M ≤ C * ‖M‖) {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) (k : ℕ) :
    BddAbove {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod} := by
  obtain ⟨M, hM⟩ := bddAbove_opNorm_word_set hS k
  refine ⟨C * max M 0, ?_⟩
  rintro _ ⟨hι, hSne, hSb, f, hf, rfl⟩
  exact (hν _).trans (mul_le_mul_of_nonneg_left
    ((hM ⟨hι, hSne, hSb, f, hf, rfl⟩).trans (le_max_left M 0)) hC)

private lemma wordNormSup_eq_zero_of_not (ν : Matrix ι ι ℝ → ℝ) {S : Set (Matrix ι ι ℝ)}
    (h : ¬ (Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S)) (k : ℕ) :
    wordNormSup ν S k = 0 := by
  have hem : {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨hι, hSne, hSb, _⟩ ↦ h ⟨hι, hSne, hSb⟩
  rw [wordNormSup_def, hem, Real.sSup_empty]

private lemma wordNormSup_nonneg {ν : Matrix ι ι ℝ → ℝ} (hν : ∀ M, 0 ≤ ν M)
    (S : Set (Matrix ι ι ℝ)) (k : ℕ) : 0 ≤ wordNormSup ν S k := by
  rw [wordNormSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, rfl⟩
  exact hν _

private lemma wordNormSup_zero (ν : Matrix ι ι ℝ → ℝ) [Nonempty ι] {S : Set (Matrix ι ι ℝ)}
    (hSne : S.Nonempty) (hS : Bornology.IsBounded S) : wordNormSup ν S 0 = ν 1 := by
  have hset : {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin 0 → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod} = {ν 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ‹Nonempty ι›, hSne, hS, true_and,
      List.ofFn_zero, List.prod_nil]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨Fin.elim0, fun r ↦ r.elim0, hx⟩⟩
  rw [wordNormSup_def, hset, csSup_singleton]

private lemma wordNormSup_singleton (ν : Matrix ι ι ℝ → ℝ) [Nonempty ι]
    (A : Matrix ι ι ℝ) (k : ℕ) : wordNormSup ν {A} k = ν (A ^ k) := by
  have hS : Bornology.IsBounded ({A} : Set (Matrix ι ι ℝ)) := (Set.finite_singleton A).isBounded
  have hset : {x : ℝ | Nonempty ι ∧ ({A} : Set (Matrix ι ι ℝ)).Nonempty ∧
      Bornology.IsBounded ({A} : Set (Matrix ι ι ℝ)) ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ ({A} : Set (Matrix ι ι ℝ))) ∧
        x = ν (List.ofFn f).prod} = {ν (A ^ k)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ‹Nonempty ι›, Set.singleton_nonempty,
      hS, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hconst : f = fun _ ↦ A := funext fun r ↦ hf r
      rw [hconst, List.ofFn_const, List.prod_replicate]
    · intro hx
      refine ⟨fun _ ↦ A, fun _ ↦ rfl, ?_⟩
      rw [List.ofFn_const, List.prod_replicate, hx]
  rw [wordNormSup_def, hset, csSup_singleton]

private lemma wordNormSup_add_le {ν : Matrix ι ι ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hν_nn : ∀ M, 0 ≤ ν M) (hν_bdd : ∀ M, ν M ≤ C * ‖M‖)
    (hν_mul : ∀ A B, ν (A * B) ≤ ν A * ν B) (S : Set (Matrix ι ι ℝ)) (k l : ℕ) :
    wordNormSup ν S (k + l) ≤ wordNormSup ν S k * wordNormSup ν S l := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have ⟨A, hA⟩ := hSne
    rw [wordNormSup_def]
    refine csSup_le ⟨ν (List.ofFn fun _ : Fin (k + l) ↦ A).prod,
      hι, hSne, hS, fun _ ↦ A, fun _ ↦ hA, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    rw [list_ofFn_add, List.prod_append]
    refine (hν_mul _ _).trans (mul_le_mul ?_ ?_ (hν_nn _) (wordNormSup_nonneg hν_nn S k))
    · rw [wordNormSup_def]
      exact le_csSup (bddAbove_wordNormSup_set hC hν_bdd hS k)
        ⟨hι, hSne, hS, fun r ↦ f (Fin.castAdd l r), fun r ↦ hf _, rfl⟩
    · rw [wordNormSup_def]
      exact le_csSup (bddAbove_wordNormSup_set hC hν_bdd hS l)
        ⟨hι, hSne, hS, fun r ↦ f (Fin.natAdd k r), fun r ↦ hf _, rfl⟩
  · rw [wordNormSup_eq_zero_of_not ν hcond (k + l), wordNormSup_eq_zero_of_not ν hcond k,
      wordNormSup_eq_zero_of_not ν hcond l, mul_zero]

private lemma wordNormSup_mono {ν : Matrix ι ι ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hν_nn : ∀ M, 0 ≤ ν M) (hν_bdd : ∀ M, ν M ≤ C * ‖M‖)
    {S T : Set (Matrix ι ι ℝ)} (hST : S ⊆ T) (hT : Bornology.IsBounded T) (k : ℕ) :
    wordNormSup ν S k ≤ wordNormSup ν T k := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty
  · obtain ⟨hι, hSne⟩ := hcond
    have hS : Bornology.IsBounded S := hT.subset hST
    have hTne : T.Nonempty := hSne.mono hST
    have ⟨A, hA⟩ := hSne
    rw [wordNormSup_def]
    refine csSup_le ⟨ν (List.ofFn fun _ : Fin k ↦ A).prod,
      hι, hSne, hS, fun _ ↦ A, fun _ ↦ hA, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    rw [wordNormSup_def]
    exact le_csSup (bddAbove_wordNormSup_set hC hν_bdd hT k)
      ⟨hι, hTne, hT, f, fun r ↦ hST (hf r), rfl⟩
  · rw [wordNormSup_eq_zero_of_not ν (fun ⟨h1, h2, _⟩ ↦ hcond ⟨h1, h2⟩)]
    exact wordNormSup_nonneg hν_nn T k

private lemma wordNormSup_smul {ν : Matrix ι ι ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hν_zero : ν 0 = 0) (hν_smul : ∀ c : ℝ, ∀ M, ν (c • M) = |c| * ν M)
    (hν_bdd : ∀ M, ν M ≤ C * ‖M‖)
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) (c : ℝ) (k : ℕ) :
    wordNormSup ν (c • S) k = |c| ^ k * wordNormSup ν S k := by
  by_cases hι : Nonempty ι
  · by_cases hSne : S.Nonempty
    · by_cases hc : c = 0
      · subst hc
        have h0 : (0 : ℝ) • S = {0} := by
          ext A
          simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨B, hB⟩ := hSne; ⟨B, hB, h.symm⟩⟩
        rw [h0, wordNormSup_singleton]
        cases k with
        | zero =>
          rw [pow_zero, abs_zero, pow_zero, one_mul, wordNormSup_zero ν hSne hS]
        | succ k =>
          rw [zero_pow (Nat.succ_ne_zero k), hν_zero, abs_zero,
            zero_pow (Nat.succ_ne_zero k), zero_mul]
      · have hcpos : 0 < |c| ^ k := pow_pos (abs_pos.mpr hc) k
        have hSmul : Bornology.IsBounded (c • S) := (isBounded_smul_iff hc S).mpr hS
        have hcSne : (c • S).Nonempty := let ⟨A, hA⟩ := hSne; ⟨c • A, A, hA, rfl⟩
        have ⟨A₀, hA₀⟩ := hSne
        refine le_antisymm ?_ ?_
        · rw [wordNormSup_def]
          refine csSup_le ⟨ν (List.ofFn fun _ : Fin k ↦ c • A₀).prod,
            hι, hcSne, hSmul, fun _ ↦ c • A₀, fun _ ↦ ⟨A₀, hA₀, rfl⟩, rfl⟩ ?_
          rintro _ ⟨_, _, _, f, hf, rfl⟩
          choose g hg hgf using fun r ↦ hf r
          have hf_eq : f = fun r ↦ c • g r := funext fun r ↦ (hgf r).symm
          rw [hf_eq, list_ofFn_smul, hν_smul, abs_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [wordNormSup_def]
          exact le_csSup (bddAbove_wordNormSup_set hC hν_bdd hS k) ⟨hι, hSne, hS, g, hg, rfl⟩
        · rw [← le_div_iff₀' hcpos, wordNormSup_def]
          refine csSup_le ⟨ν (List.ofFn fun _ : Fin k ↦ A₀).prod,
            hι, hSne, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
          rintro _ ⟨_, _, _, g, hg, rfl⟩
          rw [le_div_iff₀' hcpos]
          have hprod : |c| ^ k * ν (List.ofFn g).prod =
              ν (List.ofFn fun r : Fin k ↦ c • g r).prod := by
            rw [list_ofFn_smul, hν_smul, abs_pow]
          rw [hprod, wordNormSup_def]
          exact le_csSup (bddAbove_wordNormSup_set hC hν_bdd hSmul k)
            ⟨hι, hcSne, hSmul, fun r ↦ c • g r, fun r ↦ ⟨g r, hg r, rfl⟩, rfl⟩
    · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
      rw [hS0, Set.smul_set_empty, wordNormSup_eq_zero_of_not ν (by simp) k, mul_zero]
  · have hem : IsEmpty ι := not_nonempty_iff.mp hι
    have hnot : ∀ T : Set (Matrix ι ι ℝ), ¬ (Nonempty ι ∧ T.Nonempty ∧ Bornology.IsBounded T) :=
      fun _ ⟨h, _⟩ ↦ isEmptyElim h.some
    rw [wordNormSup_eq_zero_of_not ν (hnot (c • S)), wordNormSup_eq_zero_of_not ν (hnot S),
      mul_zero]

private lemma wordNormSup_finset_eq_sup' {ν : Matrix ι ι ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hν_bdd : ∀ M, ν M ≤ C * ‖M‖) [Nonempty ι] {F : Finset (Matrix ι ι ℝ)}
    (hF : F.Nonempty) (k : ℕ) :
    wordNormSup ν (F : Set (Matrix ι ι ℝ)) k =
      (Fintype.piFinset fun _ : Fin k ↦ F).sup' (hF.piFinset_const)
        fun f ↦ ν (List.ofFn f).prod := by
  have hSne : (F : Set (Matrix ι ι ℝ)).Nonempty := hF
  have hS : Bornology.IsBounded (F : Set (Matrix ι ι ℝ)) := F.finite_toSet.isBounded
  have ⟨A, hA⟩ := hF
  refine le_antisymm ?_ ?_
  · rw [wordNormSup_def]
    refine csSup_le ⟨ν (List.ofFn fun _ : Fin k ↦ A).prod,
      ‹Nonempty ι›, hSne, hS, fun _ ↦ A, fun _ ↦ hA, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    exact Finset.le_sup' (fun g ↦ ν (List.ofFn g).prod) (Fintype.mem_piFinset.mpr hf)
  · refine Finset.sup'_le _ _ fun f hf ↦ ?_
    rw [wordNormSup_def]
    exact le_csSup (bddAbove_wordNormSup_set hC hν_bdd hS k)
      ⟨‹Nonempty ι›, hSne, hS, f, Fintype.mem_piFinset.mp hf, rfl⟩

/-- Supremum of the `L^∞` operator norms `‖A₀ * ⋯ * Aₖ₋₁‖` over length-`k` words in `S`, guarded
to `0` when `ι` is empty, `S` is empty, or `S` is unbounded. -/
noncomputable def jointProductOpNormSup (S : Set (Matrix ι ι ℝ)) (k : ℕ) : ℝ :=
  sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
    ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ‖(List.ofFn f).prod‖}

theorem jointProductOpNormSup_def (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductOpNormSup S k =
      sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
        ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = ‖(List.ofFn f).prod‖} := rfl

private lemma jointProductOpNormSup_eq_wordNormSup (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductOpNormSup S k = wordNormSup (fun M ↦ ‖M‖) S k := rfl

/-- Nonnegativity of `Matrix.jointProductOpNormSup`. -/
theorem jointProductOpNormSup_nonneg (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    0 ≤ jointProductOpNormSup S k :=
  wordNormSup_nonneg norm_nonneg S k

@[simp]
theorem jointProductOpNormSup_empty (k : ℕ) :
    jointProductOpNormSup (∅ : Set (Matrix ι ι ℝ)) k = 0 :=
  wordNormSup_eq_zero_of_not (fun M ↦ ‖M‖) (by simp) k

/-- On an empty index type, `Matrix.jointProductOpNormSup` is guarded to `0`. -/
theorem jointProductOpNormSup_of_isEmpty [IsEmpty ι] (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductOpNormSup S k = 0 :=
  wordNormSup_eq_zero_of_not (fun M ↦ ‖M‖) (fun ⟨hι, _⟩ ↦ isEmptyElim hι.some) k

/-- For an unbounded set `S`, `Matrix.jointProductOpNormSup` is guarded to `0`. -/
theorem jointProductOpNormSup_of_not_isBounded {S : Set (Matrix ι ι ℝ)}
    (hS : ¬ Bornology.IsBounded S) (k : ℕ) : jointProductOpNormSup S k = 0 :=
  wordNormSup_eq_zero_of_not (fun M ↦ ‖M‖) (fun ⟨_, _, hSb⟩ ↦ hS hSb) k

/-- On a nonempty index type, `jointProductOpNormSup S 0 = 1` for nonempty bounded `S`. -/
theorem jointProductOpNormSup_zero [Nonempty ι] {S : Set (Matrix ι ι ℝ)}
    (hSne : S.Nonempty) (hS : Bornology.IsBounded S) : jointProductOpNormSup S 0 = 1 := by
  rw [jointProductOpNormSup_eq_wordNormSup, wordNormSup_zero (fun M : Matrix ι ι ℝ ↦ ‖M‖) hSne hS,
    norm_one]

/-- Every positive-length word product in a bounded set `S` has `L^∞` operator norm at most
`jointProductOpNormSup S k`. -/
theorem norm_list_prod_le_jointProductOpNormSup {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 0 < k) {f : Fin k → Matrix ι ι ℝ}
    (hf : ∀ r, f r ∈ S) :
    ‖(List.ofFn f).prod‖ ≤ jointProductOpNormSup S k := by
  by_cases hι : Nonempty ι
  · have hSne : S.Nonempty := ⟨f ⟨0, hk⟩, hf ⟨0, hk⟩⟩
    rw [jointProductOpNormSup_def]
    exact le_csSup (bddAbove_opNorm_word_set hS k) ⟨hι, hSne, hS, f, hf, rfl⟩
  · have hem : IsEmpty ι := not_nonempty_iff.mp hι
    have hz : (List.ofFn f).prod = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact jointProductOpNormSup_nonneg S k

/-- Exact formula `jointProductOpNormSup {A} k = ‖A ^ k‖` on a nonempty index type. -/
theorem jointProductOpNormSup_singleton [Nonempty ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    jointProductOpNormSup ({A} : Set (Matrix ι ι ℝ)) k = ‖A ^ k‖ :=
  wordNormSup_singleton (fun M : Matrix ι ι ℝ ↦ ‖M‖) A k

/-- Submultiplicativity of `Matrix.jointProductOpNormSup` in word length. -/
theorem jointProductOpNormSup_add_le (S : Set (Matrix ι ι ℝ)) (k l : ℕ) :
    jointProductOpNormSup S (k + l) ≤ jointProductOpNormSup S k * jointProductOpNormSup S l :=
  wordNormSup_add_le zero_le_one norm_nonneg (fun M ↦ by rw [one_mul]) Matrix.linfty_opNorm_mul
    S k l

/-- `Matrix.jointProductOpNormSup S` is submultiplicative on `ℕ`. -/
theorem submultiplicative_jointProductOpNormSup (S : Set (Matrix ι ι ℝ)) :
    Submultiplicative (jointProductOpNormSup S) :=
  jointProductOpNormSup_add_le S

/-- Monotonicity of `Matrix.jointProductOpNormSup` with respect to set inclusion. -/
theorem jointProductOpNormSup_mono {S T : Set (Matrix ι ι ℝ)} (hST : S ⊆ T)
    (hT : Bornology.IsBounded T) (k : ℕ) :
    jointProductOpNormSup S k ≤ jointProductOpNormSup T k :=
  wordNormSup_mono zero_le_one norm_nonneg (fun M ↦ by rw [one_mul]) hST hT k

/-- Positive homogeneity of `Matrix.jointProductOpNormSup` under scalar scaling of a bounded
matrix set. -/
theorem jointProductOpNormSup_smul {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    (c : ℝ) (k : ℕ) :
    jointProductOpNormSup (c • S) k = |c| ^ k * jointProductOpNormSup S k :=
  wordNormSup_smul zero_le_one norm_zero (fun r M ↦ by rw [norm_smul, Real.norm_eq_abs])
    (fun M ↦ by rw [one_mul]) hS c k

/-- Exact finite-maximum characterization of `Matrix.jointProductOpNormSup` on a nonempty
`Finset` of matrices. -/
theorem jointProductOpNormSup_finset_eq_sup' [Nonempty ι] {F : Finset (Matrix ι ι ℝ)}
    (hF : F.Nonempty) (k : ℕ) :
    jointProductOpNormSup (F : Set (Matrix ι ι ℝ)) k =
      (Fintype.piFinset fun _ : Fin k ↦ F).sup' (hF.piFinset_const)
        fun f ↦ ‖(List.ofFn f).prod‖ :=
  wordNormSup_finset_eq_sup' zero_le_one (fun M ↦ by rw [one_mul]) hF k

/-- Supremum of the entrywise `ℓ¹` norms `(A₀ * ⋯ * Aₖ₋₁).entryL1Norm` over length-`k` words
in `S`, guarded to `0` when `ι` is empty, `S` is empty, or `S` is unbounded. -/
noncomputable def jointProductEntryL1Sup (S : Set (Matrix ι ι ℝ)) (k : ℕ) : ℝ :=
  sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
    ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = (List.ofFn f).prod.entryL1Norm}

theorem jointProductEntryL1Sup_def (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductEntryL1Sup S k =
      sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
        ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = (List.ofFn f).prod.entryL1Norm} := rfl

private lemma jointProductEntryL1Sup_eq_wordNormSup (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductEntryL1Sup S k = wordNormSup Matrix.entryL1Norm S k := rfl

/-- Nonnegativity of `Matrix.jointProductEntryL1Sup`. -/
theorem jointProductEntryL1Sup_nonneg (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    0 ≤ jointProductEntryL1Sup S k :=
  wordNormSup_nonneg entryL1Norm_nonneg S k

@[simp]
theorem jointProductEntryL1Sup_empty (k : ℕ) :
    jointProductEntryL1Sup (∅ : Set (Matrix ι ι ℝ)) k = 0 :=
  wordNormSup_eq_zero_of_not Matrix.entryL1Norm (by simp) k

/-- On an empty index type, `Matrix.jointProductEntryL1Sup` is guarded to `0`. -/
theorem jointProductEntryL1Sup_of_isEmpty [IsEmpty ι] (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductEntryL1Sup S k = 0 :=
  wordNormSup_eq_zero_of_not Matrix.entryL1Norm (fun ⟨hι, _⟩ ↦ isEmptyElim hι.some) k

/-- For an unbounded set `S`, `Matrix.jointProductEntryL1Sup` is guarded to `0`. -/
theorem jointProductEntryL1Sup_of_not_isBounded {S : Set (Matrix ι ι ℝ)}
    (hS : ¬ Bornology.IsBounded S) (k : ℕ) : jointProductEntryL1Sup S k = 0 :=
  wordNormSup_eq_zero_of_not Matrix.entryL1Norm (fun ⟨_, _, hSb⟩ ↦ hS hSb) k

/-- On a nonempty index type, `jointProductEntryL1Sup S 0 = Fintype.card ι` for nonempty bounded
`S`. -/
theorem jointProductEntryL1Sup_zero [Nonempty ι] {S : Set (Matrix ι ι ℝ)}
    (hSne : S.Nonempty) (hS : Bornology.IsBounded S) :
    jointProductEntryL1Sup S 0 = Fintype.card ι := by
  rw [jointProductEntryL1Sup_eq_wordNormSup, wordNormSup_zero Matrix.entryL1Norm hSne hS,
    entryL1Norm_one]

/-- Every positive-length word product in a bounded set `S` has entrywise `ℓ¹` norm at most
`jointProductEntryL1Sup S k`. -/
theorem entryL1Norm_list_prod_le_jointProductEntryL1Sup {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 0 < k) {f : Fin k → Matrix ι ι ℝ}
    (hf : ∀ r, f r ∈ S) :
    (List.ofFn f).prod.entryL1Norm ≤ jointProductEntryL1Sup S k := by
  by_cases hι : Nonempty ι
  · have hSne : S.Nonempty := ⟨f ⟨0, hk⟩, hf ⟨0, hk⟩⟩
    rw [jointProductEntryL1Sup_def]
    exact le_csSup (bddAbove_wordNormSup_set (Nat.cast_nonneg _)
      entryL1Norm_le_card_mul_linfty_opNorm hS k) ⟨hι, hSne, hS, f, hf, rfl⟩
  · have hem : IsEmpty ι := not_nonempty_iff.mp hι
    have hz : (List.ofFn f).prod = 0 := Subsingleton.elim _ _
    rw [hz, entryL1Norm_zero]
    exact jointProductEntryL1Sup_nonneg S k

/-- Exact formula `jointProductEntryL1Sup {A} k = (A ^ k).entryL1Norm` on a nonempty index type. -/
theorem jointProductEntryL1Sup_singleton [Nonempty ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    jointProductEntryL1Sup ({A} : Set (Matrix ι ι ℝ)) k = (A ^ k).entryL1Norm :=
  wordNormSup_singleton Matrix.entryL1Norm A k

/-- Submultiplicativity of `Matrix.jointProductEntryL1Sup` in word length. -/
theorem jointProductEntryL1Sup_add_le (S : Set (Matrix ι ι ℝ)) (k l : ℕ) :
    jointProductEntryL1Sup S (k + l) ≤ jointProductEntryL1Sup S k * jointProductEntryL1Sup S l :=
  wordNormSup_add_le (Nat.cast_nonneg _) entryL1Norm_nonneg
    entryL1Norm_le_card_mul_linfty_opNorm entryL1Norm_mul_le S k l

/-- `Matrix.jointProductEntryL1Sup S` is submultiplicative on `ℕ`. -/
theorem submultiplicative_jointProductEntryL1Sup (S : Set (Matrix ι ι ℝ)) :
    Submultiplicative (jointProductEntryL1Sup S) :=
  jointProductEntryL1Sup_add_le S

/-- Monotonicity of `Matrix.jointProductEntryL1Sup` with respect to set inclusion. -/
theorem jointProductEntryL1Sup_mono {S T : Set (Matrix ι ι ℝ)} (hST : S ⊆ T)
    (hT : Bornology.IsBounded T) (k : ℕ) :
    jointProductEntryL1Sup S k ≤ jointProductEntryL1Sup T k :=
  wordNormSup_mono (Nat.cast_nonneg _) entryL1Norm_nonneg
    entryL1Norm_le_card_mul_linfty_opNorm hST hT k

/-- Positive homogeneity of `Matrix.jointProductEntryL1Sup` under scalar scaling of a bounded
matrix set. -/
theorem jointProductEntryL1Sup_smul {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    (c : ℝ) (k : ℕ) :
    jointProductEntryL1Sup (c • S) k = |c| ^ k * jointProductEntryL1Sup S k :=
  wordNormSup_smul (Nat.cast_nonneg _) entryL1Norm_zero entryL1Norm_smul
    entryL1Norm_le_card_mul_linfty_opNorm hS c k

/-- Entrywise `ℓ¹` word-product suprema are invariant under entrywise matrix transposition. -/
theorem jointProductEntryL1Sup_image_transpose (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductEntryL1Sup (Matrix.transpose '' S) k = jointProductEntryL1Sup S k := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have hTne : (Matrix.transpose '' S).Nonempty := hSne.image Matrix.transpose
    have hT : Bornology.IsBounded (Matrix.transpose '' S) :=
      (isBounded_image_transpose_iff S).mpr hS
    have ⟨A₀, hA₀⟩ := hSne
    have hbddS := bddAbove_wordNormSup_set (Nat.cast_nonneg _)
      entryL1Norm_le_card_mul_linfty_opNorm hS k
    have hbddT := bddAbove_wordNormSup_set (Nat.cast_nonneg _)
      entryL1Norm_le_card_mul_linfty_opNorm hT k
    refine le_antisymm ?_ ?_
    · rw [jointProductEntryL1Sup_def]
      refine csSup_le ⟨(List.ofFn fun _ : Fin k ↦ A₀ᵀ).prod.entryL1Norm,
        hι, hTne, hT, fun _ ↦ A₀ᵀ, fun _ ↦ ⟨A₀, hA₀, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      choose g hg hgf using fun r ↦ hf r
      have hf_eq : f = fun r ↦ (g r)ᵀ := funext fun r ↦ (hgf r).symm
      rw [hf_eq, list_ofFn_map_transpose, entryL1Norm_transpose, jointProductEntryL1Sup_def]
      exact le_csSup hbddS ⟨hι, hSne, hS, fun r ↦ g r.rev, fun r ↦ hg r.rev, rfl⟩
    · rw [jointProductEntryL1Sup_def]
      refine csSup_le ⟨(List.ofFn fun _ : Fin k ↦ A₀).prod.entryL1Norm,
        hι, hSne, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
      rintro _ ⟨_, _, _, g, hg, rfl⟩
      have hprod : (List.ofFn g).prod.entryL1Norm =
          (List.ofFn fun r : Fin k ↦ (g r.rev)ᵀ).prod.entryL1Norm := by
        rw [list_ofFn_map_transpose, entryL1Norm_transpose]
        simp [Fin.rev_rev]
      rw [hprod, jointProductEntryL1Sup_def]
      exact le_csSup hbddT
        ⟨hι, hTne, hT, fun r ↦ (g r.rev)ᵀ, fun r ↦ ⟨g r.rev, hg r.rev, rfl⟩, rfl⟩
  · have hcondT : ¬ (Nonempty ι ∧ (Matrix.transpose '' S).Nonempty ∧
        Bornology.IsBounded (Matrix.transpose '' S)) := by
      rintro ⟨hι, hTne, hT⟩
      exact hcond ⟨hι, hTne.of_image, (isBounded_image_transpose_iff S).mp hT⟩
    rw [jointProductEntryL1Sup_eq_wordNormSup, wordNormSup_eq_zero_of_not Matrix.entryL1Norm hcondT,
      jointProductEntryL1Sup_eq_wordNormSup, wordNormSup_eq_zero_of_not Matrix.entryL1Norm hcond]

/-- Exact finite-maximum characterization of `Matrix.jointProductEntryL1Sup` on a nonempty
`Finset` of matrices. -/
theorem jointProductEntryL1Sup_finset_eq_sup' [Nonempty ι] {F : Finset (Matrix ι ι ℝ)}
    (hF : F.Nonempty) (k : ℕ) :
    jointProductEntryL1Sup (F : Set (Matrix ι ι ℝ)) k =
      (Fintype.piFinset fun _ : Fin k ↦ F).sup' (hF.piFinset_const)
        fun f ↦ (List.ofFn f).prod.entryL1Norm :=
  wordNormSup_finset_eq_sup' (Nat.cast_nonneg _) entryL1Norm_le_card_mul_linfty_opNorm hF k

/-- Comparison `jointProductOpNormSup S k ≤ jointProductEntryL1Sup S k`. -/
theorem jointProductOpNormSup_le_jointProductEntryL1Sup (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductOpNormSup S k ≤ jointProductEntryL1Sup S k := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have ⟨A₀, hA₀⟩ := hSne
    rw [jointProductOpNormSup_def]
    refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ A₀).prod‖,
      hι, hSne, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    refine (linfty_opNorm_le_entryL1Norm _).trans ?_
    rw [jointProductEntryL1Sup_def]
    exact le_csSup (bddAbove_wordNormSup_set (Nat.cast_nonneg _)
      entryL1Norm_le_card_mul_linfty_opNorm hS k) ⟨hι, hSne, hS, f, hf, rfl⟩
  · rw [jointProductOpNormSup_eq_wordNormSup, wordNormSup_eq_zero_of_not (fun M ↦ ‖M‖) hcond]
    exact jointProductEntryL1Sup_nonneg S k

/-- Comparison `jointProductEntryL1Sup S k ≤ Fintype.card ι * jointProductOpNormSup S k`. -/
theorem jointProductEntryL1Sup_le_card_mul_jointProductOpNormSup (S : Set (Matrix ι ι ℝ))
    (k : ℕ) :
    jointProductEntryL1Sup S k ≤ Fintype.card ι * jointProductOpNormSup S k := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have ⟨A₀, hA₀⟩ := hSne
    rw [jointProductEntryL1Sup_def]
    refine csSup_le ⟨(List.ofFn fun _ : Fin k ↦ A₀).prod.entryL1Norm,
      hι, hSne, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    refine (entryL1Norm_le_card_mul_linfty_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [jointProductOpNormSup_def]
    exact le_csSup (bddAbove_opNorm_word_set hS k) ⟨hι, hSne, hS, f, hf, rfl⟩
  · rw [jointProductEntryL1Sup_eq_wordNormSup, wordNormSup_eq_zero_of_not Matrix.entryL1Norm hcond]
    exact mul_nonneg (Nat.cast_nonneg _) (jointProductOpNormSup_nonneg S k)

end WordProducts

/-! ### 3. Rota–Strang joint spectral radius, Fekete limits, and Berger–Wang lower bound -/

section JointSpectralRadius

section PerronBasic
variable {ι : Type*} [Fintype ι]

private lemma perronRoot_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) :
    perronRoot A = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have h0 : (0 : Matrix ι ι ℝ).map Complex.ofReal = 0 := by ext i j; simp
  rw [perronRoot_eq_gelfandRadius A, Subsingleton.elim A 0, h0, gelfandRadius_zero]

private lemma perronRoot_transpose_self (A : Matrix ι ι ℝ) :
    perronRoot Aᵀ = perronRoot A := by
  rw [perronRoot_def, perronRoot_def]
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := rfl
  rw [hmap, Matrix.spectralRadius_transpose]

/-- The real Perron root vanishes at the zero matrix. -/
@[simp]
theorem perronRoot_zero : perronRoot (0 : Matrix ι ι ℝ) = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have h0 : (0 : Matrix ι ι ℝ).map Complex.ofReal = 0 := by ext i j; simp
  rw [perronRoot_eq_gelfandRadius, h0, gelfandRadius_zero]

/-- Positive homogeneity of `Matrix.perronRoot` under real scalar multiplication. -/
theorem perronRoot_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    perronRoot (c • A) = |c| * perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
    ext i j; simp
  rw [hmap, gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs]

end PerronBasic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a nonempty finite index type, the identity matrix has Perron root `1`. -/
@[simp]
theorem perronRoot_one [Nonempty ι] : perronRoot (1 : Matrix ι ι ℝ) = 1 := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  have h1 : (1 : Matrix ι ι ℝ).map Complex.ofReal = (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [h1, gelfandRadius_one]

private lemma map_ofReal_pow (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma linfty_opNorm_map_ofReal (A : Matrix ι ι ℝ) :
    let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.nnNorm_real]

/-- The Rota–Strang joint spectral radius of a bounded matrix family `S`, defined as the Fekete
infimum of `jointProductOpNormSup S n ^ (n : ℝ)⁻¹` over positive word lengths `n ≥ 1` (and
guarded to `0` when `ι` is empty, `S` is empty, or `S` is unbounded). -/
noncomputable def jointSpectralRadius (S : Set (Matrix ι ι ℝ)) : ℝ :=
  sInf ((fun n : ℕ ↦ jointProductOpNormSup S n ^ (n : ℝ)⁻¹) '' Set.Ici 1)

theorem jointSpectralRadius_def (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius S =
      sInf ((fun n : ℕ ↦ jointProductOpNormSup S n ^ (n : ℝ)⁻¹) '' Set.Ici 1) := rfl

private lemma jointSpectralRadius_eq_zero_of_forall_sup_zero {S : Set (Matrix ι ι ℝ)}
    (h : ∀ n : ℕ, jointProductOpNormSup S n = 0) :
    jointSpectralRadius S = 0 := by
  rw [jointSpectralRadius_def]
  have hset : ((fun n : ℕ ↦ jointProductOpNormSup S n ^ (n : ℝ)⁻¹) '' Set.Ici 1) = {0} := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, h, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn, hx⟩ ↦ hx ▸ Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))),
      fun hx ↦ ⟨1, le_rfl, by simp [hx]⟩⟩
  rw [hset, csInf_singleton]

/-- Nonnegativity of `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_nonneg (S : Set (Matrix ι ι ℝ)) :
    0 ≤ jointSpectralRadius S := by
  rw [jointSpectralRadius_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, _, rfl⟩
  exact Real.rpow_nonneg (jointProductOpNormSup_nonneg S n) _

@[simp]
theorem jointSpectralRadius_empty :
    jointSpectralRadius (∅ : Set (Matrix ι ι ℝ)) = 0 :=
  jointSpectralRadius_eq_zero_of_forall_sup_zero jointProductOpNormSup_empty

/-- On an empty index type, `Matrix.jointSpectralRadius` is guarded to `0`. -/
theorem jointSpectralRadius_of_isEmpty [IsEmpty ι] (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius S = 0 :=
  jointSpectralRadius_eq_zero_of_forall_sup_zero (jointProductOpNormSup_of_isEmpty S)

/-- For an unbounded set `S`, `Matrix.jointSpectralRadius` is guarded to `0`. -/
theorem jointSpectralRadius_of_not_isBounded {S : Set (Matrix ι ι ℝ)}
    (hS : ¬ Bornology.IsBounded S) : jointSpectralRadius S = 0 :=
  jointSpectralRadius_eq_zero_of_forall_sup_zero (jointProductOpNormSup_of_not_isBounded hS)

/-- Fekete convergence of `jointProductOpNormSup S k ^ (k : ℝ)⁻¹` to `jointSpectralRadius S`. -/
theorem tendsto_jointSpectralRadius_opNorm (S : Set (Matrix ι ι ℝ)) :
    Tendsto (fun k : ℕ ↦ jointProductOpNormSup S k ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius S)) :=
  (submultiplicative_jointProductOpNormSup S).tendsto_lim (jointProductOpNormSup_nonneg S)

/-- Rota–Strang infimum characterization of `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_eq_iInf_opNorm (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius S =
      ⨅ k : {k : ℕ // 0 < k}, jointProductOpNormSup S k.val ^ (k.val : ℝ)⁻¹ := by
  rw [jointSpectralRadius_def, iInf]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx⟩, fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx⟩⟩

/-- For every positive `k`, `jointSpectralRadius S ≤ jointProductOpNormSup S k ^ (k : ℝ)⁻¹`. -/
theorem jointSpectralRadius_le_jointProductOpNormSup_rpow (S : Set (Matrix ι ι ℝ))
    {k : ℕ} (hk : 0 < k) :
    jointSpectralRadius S ≤ jointProductOpNormSup S k ^ (k : ℝ)⁻¹ :=
  (submultiplicative_jointProductOpNormSup S).lim_le_rpow (jointProductOpNormSup_nonneg S) hk.ne'

private lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat

private lemma tendsto_rpow_inv_of_sandwich (S : Set (Matrix ι ι ℝ)) {u : ℕ → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hu : ∀ k : ℕ, 0 < k →
      c₁ * jointProductOpNormSup S k ≤ u k ∧ u k ≤ c₂ * jointProductOpNormSup S k) :
    Tendsto (fun k : ℕ ↦ u k ^ (k : ℝ)⁻¹) atTop (𝓝 (jointSpectralRadius S)) := by
  have hlow : Tendsto (fun k : ℕ ↦ c₁ ^ (k : ℝ)⁻¹ * jointProductOpNormSup S k ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius S)) := by
    simpa using (tendsto_const_rpow_inv_nat hc₁).mul (tendsto_jointSpectralRadius_opNorm S)
  have hupp : Tendsto (fun k : ℕ ↦ c₂ ^ (k : ℝ)⁻¹ * jointProductOpNormSup S k ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius S)) := by
    simpa using (tendsto_const_rpow_inv_nat hc₂).mul (tendsto_jointSpectralRadius_opNorm S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hpow : (c₁ * jointProductOpNormSup S k) ^ (k : ℝ)⁻¹ ≤ u k ^ (k : ℝ)⁻¹ :=
      Real.rpow_le_rpow (mul_nonneg hc₁.le (jointProductOpNormSup_nonneg S k))
        (hu k hk).1 (by positivity)
    rwa [Real.mul_rpow hc₁.le (jointProductOpNormSup_nonneg S k)] at hpow
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hnn : 0 ≤ u k := (mul_nonneg hc₁.le (jointProductOpNormSup_nonneg S k)).trans (hu k hk).1
    have hpow : u k ^ (k : ℝ)⁻¹ ≤ (c₂ * jointProductOpNormSup S k) ^ (k : ℝ)⁻¹ :=
      Real.rpow_le_rpow hnn (hu k hk).2 (by positivity)
    rwa [Real.mul_rpow hc₂.le (jointProductOpNormSup_nonneg S k)] at hpow

/-- **Norm independence of the joint spectral radius**: for any matrix functional `ν` satisfying
`c₁ * ‖M‖ ≤ ν M ≤ c₂ * ‖M‖` with `0 < c₁, c₂`, the `k`-th root of the word-product supremum
in `ν` converges to `jointSpectralRadius S` on nonempty bounded sets over a nonempty index type. -/
theorem tendsto_jointSpectralRadius_of_equiv_norm [Nonempty ι] {S : Set (Matrix ι ι ℝ)}
    (hSne : S.Nonempty) (hS : Bornology.IsBounded S) (ν : Matrix ι ι ℝ → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hν : ∀ M : Matrix ι ι ℝ, c₁ * ‖M‖ ≤ ν M ∧ ν M ≤ c₂ * ‖M‖) :
    Tendsto (fun k : ℕ ↦
      (sSup {x : ℝ | ∃ f : Fin k → Matrix ι ι ℝ,
        (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod}) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius S)) := by
  refine tendsto_rpow_inv_of_sandwich S hc₁ hc₂ fun k _ ↦ ?_
  have ⟨A₀, hA₀⟩ := hSne
  have hne : {x : ℝ | ∃ f : Fin k → Matrix ι ι ℝ,
      (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod}.Nonempty :=
    ⟨ν (List.ofFn fun _ : Fin k ↦ A₀).prod, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩
  have hbdd : BddAbove {x : ℝ | ∃ f : Fin k → Matrix ι ι ℝ,
      (∀ r, f r ∈ S) ∧ x = ν (List.ofFn f).prod} := by
    refine ⟨c₂ * jointProductOpNormSup S k, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine (hν _).2.trans (mul_le_mul_of_nonneg_left ?_ hc₂.le)
    rw [jointProductOpNormSup_def]
    exact le_csSup (bddAbove_opNorm_word_set hS k) ⟨‹Nonempty ι›, hSne, hS, f, hf, rfl⟩
  constructor
  · rw [← le_div_iff₀' hc₁, jointProductOpNormSup_def]
    refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ A₀).prod‖,
      ‹Nonempty ι›, hSne, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    rw [le_div_iff₀' hc₁]
    exact (hν _).1.trans (le_csSup hbdd ⟨f, hf, rfl⟩)
  · refine csSup_le hne ?_
    rintro _ ⟨f, hf, rfl⟩
    refine (hν _).2.trans (mul_le_mul_of_nonneg_left ?_ hc₂.le)
    rw [jointProductOpNormSup_def]
    exact le_csSup (bddAbove_opNorm_word_set hS k) ⟨‹Nonempty ι›, hSne, hS, f, hf, rfl⟩

/-- Fekete convergence of `jointProductEntryL1Sup S k ^ (k : ℝ)⁻¹` to `jointSpectralRadius S`. -/
theorem tendsto_jointSpectralRadius_entryL1Norm (S : Set (Matrix ι ι ℝ)) :
    Tendsto (fun k : ℕ ↦ jointProductEntryL1Sup S k ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius S)) := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, _, _⟩ := hcond
    refine tendsto_rpow_inv_of_sandwich S one_pos
      (Nat.cast_pos.mpr (@Fintype.card_pos ι _ hι)) fun k _ ↦ ?_
    exact ⟨by simpa using jointProductOpNormSup_le_jointProductEntryL1Sup S k,
      jointProductEntryL1Sup_le_card_mul_jointProductOpNormSup S k⟩
  · have hJ0 : jointSpectralRadius S = 0 :=
      jointSpectralRadius_eq_zero_of_forall_sup_zero
        (fun n ↦ wordNormSup_eq_zero_of_not (fun M ↦ ‖M‖) hcond n)
    rw [hJ0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [jointProductEntryL1Sup_eq_wordNormSup,
      wordNormSup_eq_zero_of_not Matrix.entryL1Norm hcond k,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))]

/-- For a singleton `{A}`, the joint spectral radius equals `Matrix.perronRoot A`. -/
@[simp]
theorem jointSpectralRadius_singleton (A : Matrix ι ι ℝ) :
    jointSpectralRadius ({A} : Set (Matrix ι ι ℝ)) = perronRoot A := by
  by_cases hι : Nonempty ι
  · let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    have h1 := tendsto_jointSpectralRadius_opNorm ({A} : Set (Matrix ι ι ℝ))
    have h2 : Tendsto (fun k : ℕ ↦ ‖A ^ k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 (perronRoot A)) := by
      rw [perronRoot_eq_gelfandRadius A]
      refine (tendsto_gelfandRadius (A.map Complex.ofReal)).congr fun k ↦ ?_
      rw [map_ofReal_pow, linfty_opNorm_map_ofReal]
    have h1' : Tendsto (fun k : ℕ ↦ ‖A ^ k‖ ^ (k : ℝ)⁻¹)
        atTop (𝓝 (jointSpectralRadius ({A} : Set (Matrix ι ι ℝ)))) :=
      h1.congr fun k ↦ by rw [jointProductOpNormSup_singleton]
    exact tendsto_nhds_unique h1' h2
  · have hem : IsEmpty ι := not_nonempty_iff.mp hι
    rw [jointSpectralRadius_of_isEmpty, perronRoot_of_isEmpty]

private lemma exists_word_pow_eq {S : Set (Matrix ι ι ℝ)} {k : ℕ} {f : Fin k → Matrix ι ι ℝ}
    (hf : ∀ r, f r ∈ S) :
    ∀ m : ℕ, ∃ g : Fin (m * k) → Matrix ι ι ℝ,
      (∀ r, g r ∈ S) ∧ (List.ofFn g).prod = (List.ofFn f).prod ^ m
  | 0 => ⟨fun r ↦ Fin.elim0 (finCongr (Nat.zero_mul k) r),
      fun r ↦ (finCongr (Nat.zero_mul k) r).elim0, by
      rw [list_ofFn_finCongr (Nat.zero_mul k) Fin.elim0]
      simp⟩
  | m + 1 => by
    obtain ⟨g, hg, hprod⟩ := exists_word_pow_eq hf m
    have hmem : ∀ idx : Fin (m * k + k), Fin.addCases g f idx ∈ S :=
      Fin.addCases (m := m * k) (n := k) (motive := fun idx ↦ Fin.addCases g f idx ∈ S)
        (fun i ↦ by rw [Fin.addCases_left]; exact hg i)
        (fun j ↦ by rw [Fin.addCases_right]; exact hf j)
    refine ⟨fun r ↦ Fin.addCases g f (finCongr (Nat.succ_mul m k) r),
      fun r ↦ hmem (finCongr (Nat.succ_mul m k) r), ?_⟩
    rw [list_ofFn_finCongr (Nat.succ_mul m k) (Fin.addCases g f), list_ofFn_add, List.prod_append]
    have hL : (fun r : Fin (m * k) ↦ Fin.addCases g f (Fin.castAdd k r)) = g :=
      funext fun r ↦ Fin.addCases_left r
    have hR : (fun r : Fin k ↦ Fin.addCases g f (Fin.natAdd (m * k) r)) = f :=
      funext fun r ↦ Fin.addCases_right r
    rw [hL, hR, hprod, pow_succ]

/-- **Berger–Wang finite-word spectral lower bound**: for every positive-length word in a bounded
set `S`, the `k`-th root of the Perron root of the word product is at most
`jointSpectralRadius S`. -/
theorem perronRoot_prod_rpow_le_jointSpectralRadius {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 0 < k) {f : Fin k → Matrix ι ι ℝ}
    (hf : ∀ r, f r ∈ S) :
    perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹ ≤ jointSpectralRadius S := by
  by_cases hι : Nonempty ι
  · let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    set P : Matrix ι ι ℝ := (List.ofFn f).prod
    have hP : Tendsto (fun m : ℕ ↦ ‖P ^ m‖ ^ (m : ℝ)⁻¹) atTop (𝓝 (perronRoot P)) := by
      rw [perronRoot_eq_gelfandRadius P]
      refine (tendsto_gelfandRadius (P.map Complex.ofReal)).congr fun m ↦ ?_
      rw [map_ofReal_pow, linfty_opNorm_map_ofReal]
    have hLHS : Tendsto (fun m : ℕ ↦ (‖P ^ m‖ ^ (m : ℝ)⁻¹) ^ (k : ℝ)⁻¹)
        atTop (𝓝 (perronRoot P ^ (k : ℝ)⁻¹)) :=
      (Real.continuousAt_rpow_const (perronRoot P) (k : ℝ)⁻¹
        (Or.inr (by positivity))).tendsto.comp hP
    have hmul : Tendsto (fun m : ℕ ↦ m * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ le_trans hm (Nat.le_mul_of_pos_right m hk)⟩
    have hRHS : Tendsto (fun m : ℕ ↦ jointProductOpNormSup S (m * k) ^ ((m * k : ℕ) : ℝ)⁻¹)
        atTop (𝓝 (jointSpectralRadius S)) :=
      (tendsto_jointSpectralRadius_opNorm S).comp hmul
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨g, hg, hprod⟩ := exists_word_pow_eq hf m
    have hmk : 0 < m * k := Nat.mul_pos hm hk
    have hnorm : ‖P ^ m‖ ≤ jointProductOpNormSup S (m * k) := by
      rw [← hprod]
      exact norm_list_prod_le_jointProductOpNormSup hS hmk hg
    have hpow : ‖P ^ m‖ ^ ((m * k : ℕ) : ℝ)⁻¹ ≤
        jointProductOpNormSup S (m * k) ^ ((m * k : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
    have hrew : (‖P ^ m‖ ^ (m : ℝ)⁻¹) ^ (k : ℝ)⁻¹ = ‖P ^ m‖ ^ ((m * k : ℕ) : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, mul_inv]
    rwa [hrew]
  · have hem : IsEmpty ι := not_nonempty_iff.mp hι
    rw [perronRoot_of_isEmpty, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))]
    exact jointSpectralRadius_nonneg S

/-- Power form of the Berger–Wang spectral lower bound:
`perronRoot (List.ofFn f).prod ≤ jointSpectralRadius S ^ k`. -/
theorem perronRoot_prod_le_jointSpectralRadius_pow {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 0 < k) {f : Fin k → Matrix ι ι ℝ}
    (hf : ∀ r, f r ∈ S) :
    perronRoot (List.ofFn f).prod ≤ jointSpectralRadius S ^ k := by
  have hle := perronRoot_prod_rpow_le_jointSpectralRadius hS hk hf
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (perronRoot_nonneg _) _) hle k
  have hL : (perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹) ^ k = perronRoot (List.ofFn f).prod := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (perronRoot_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  rwa [hL] at hpow

/-- Every member `A ∈ S` of a bounded set satisfies `perronRoot A ≤ jointSpectralRadius S`. -/
theorem perronRoot_le_jointSpectralRadius {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {A : Matrix ι ι ℝ} (hA : A ∈ S) :
    perronRoot A ≤ jointSpectralRadius S := by
  have h := perronRoot_prod_rpow_le_jointSpectralRadius hS Nat.one_pos
    (f := fun _ : Fin 1 ↦ A) (fun _ ↦ hA)
  simpa using h

/-- Monotonicity of `Matrix.jointSpectralRadius` on bounded matrix sets. -/
theorem jointSpectralRadius_mono {S T : Set (Matrix ι ι ℝ)} (hST : S ⊆ T)
    (hT : Bornology.IsBounded T) :
    jointSpectralRadius S ≤ jointSpectralRadius T :=
  le_of_tendsto_of_tendsto (tendsto_jointSpectralRadius_opNorm S)
    (tendsto_jointSpectralRadius_opNorm T) <|
    Eventually.of_forall fun k ↦
      Real.rpow_le_rpow (jointProductOpNormSup_nonneg S k)
        (jointProductOpNormSup_mono hST hT k) (by positivity)

/-- Positive homogeneity of `Matrix.jointSpectralRadius` under real scalar multiplication. -/
theorem jointSpectralRadius_smul (c : ℝ) (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius (c • S) = |c| * jointSpectralRadius S := by
  by_cases hS : Bornology.IsBounded S
  · have h1 := tendsto_jointSpectralRadius_opNorm (c • S)
    have h2 : Tendsto (fun k : ℕ ↦ |c| * jointProductOpNormSup S k ^ (k : ℝ)⁻¹)
        atTop (𝓝 (|c| * jointSpectralRadius S)) :=
      (tendsto_jointSpectralRadius_opNorm S).const_mul |c|
    have h2' : Tendsto (fun k : ℕ ↦ jointProductOpNormSup (c • S) k ^ (k : ℝ)⁻¹)
        atTop (𝓝 (|c| * jointSpectralRadius S)) := by
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [jointProductOpNormSup_smul hS c k, Real.mul_rpow (by positivity)
        (jointProductOpNormSup_nonneg S k)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
    exact tendsto_nhds_unique h1 h2'
  · have hSne : S.Nonempty := by
      by_contra hem
      exact hS ((Set.not_nonempty_iff_eq_empty.mp hem) ▸ Bornology.isBounded_empty)
    by_cases hc : c = 0
    · subst hc
      have h0 : (0 : ℝ) • S = {0} := by
        ext A
        simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨B, hB⟩ := hSne; ⟨B, hB, h.symm⟩⟩
      rw [h0, jointSpectralRadius_singleton, perronRoot_zero, abs_zero, zero_mul]
    · have hcS : ¬ Bornology.IsBounded (c • S) := by rwa [isBounded_smul_iff hc S]
      rw [jointSpectralRadius_of_not_isBounded hcS, jointSpectralRadius_of_not_isBounded hS,
        mul_zero]

/-- Uniform `L^∞` operator-norm upper bound on `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_le_of_norm_le {S : Set (Matrix ι ι ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ A ∈ S, ‖A‖ ≤ M) :
    jointSpectralRadius S ≤ M := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty
  · obtain ⟨hι, hSne⟩ := hcond
    have hSb : Bornology.IsBounded S :=
      (isBounded_iff_bddAbove_linfty_opNorm S).mpr ⟨M, fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hS A hA⟩
    have h1 : jointProductOpNormSup S 1 ≤ M := by
      have ⟨A₀, hA₀⟩ := hSne
      rw [jointProductOpNormSup_def]
      refine csSup_le ⟨‖(List.ofFn fun _ : Fin 1 ↦ A₀).prod‖,
        hι, hSne, hSb, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      simpa using hS (f 0) (hf 0)
    have hle := jointSpectralRadius_le_jointProductOpNormSup_rpow S Nat.one_pos
    exact hle.trans (by simpa using h1)
  · have hJ0 : jointSpectralRadius S = 0 := by
      by_cases hι : Nonempty ι
      · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦ hcond ⟨hι, h⟩
        simp [hS0]
      · have hem : IsEmpty ι := not_nonempty_iff.mp hι
        exact jointSpectralRadius_of_isEmpty S
    linarith

/-- Uniform entrywise `ℓ¹` norm upper bound on `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_le_of_entryL1Norm_le {S : Set (Matrix ι ι ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ A ∈ S, A.entryL1Norm ≤ M) :
    jointSpectralRadius S ≤ M :=
  jointSpectralRadius_le_of_norm_le hM fun A hA ↦ (linfty_opNorm_le_entryL1Norm A).trans (hS A hA)

/-- Transposition invariance of `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_image_transpose (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius (Matrix.transpose '' S) = jointSpectralRadius S := by
  have h1 := tendsto_jointSpectralRadius_entryL1Norm (Matrix.transpose '' S)
  have h2 : Tendsto (fun k : ℕ ↦ jointProductEntryL1Sup (Matrix.transpose '' S) k ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius S)) :=
    (tendsto_jointSpectralRadius_entryL1Norm S).congr fun k ↦ by
      rw [jointProductEntryL1Sup_image_transpose]
  exact tendsto_nhds_unique h1 h2

end JointSpectralRadius

/-! ### 4. Lagarias–Wang finiteness property and zero-gap criterion -/

section FinitenessProperty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Lagarias–Wang finiteness property**: a matrix family `S` has the finiteness property if
there exist a positive word length `k` and a length-`k` word `f` in `S` whose product achieves the
joint spectral radius, `(perronRoot (List.ofFn f).prod) ^ (k : ℝ)⁻¹ = jointSpectralRadius S`. -/
def HasJointSpectralFiniteness (S : Set (Matrix ι ι ℝ)) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix ι ι ℝ),
    (∀ r, f r ∈ S) ∧ perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹ = jointSpectralRadius S

theorem hasJointSpectralFiniteness_def (S : Set (Matrix ι ι ℝ)) :
    HasJointSpectralFiniteness S ↔
      ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix ι ι ℝ),
        (∀ r, f r ∈ S) ∧ perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹ = jointSpectralRadius S :=
  Iff.rfl

/-- Power-form characterization of `Matrix.HasJointSpectralFiniteness`. -/
theorem hasJointSpectralFiniteness_iff (S : Set (Matrix ι ι ℝ)) :
    HasJointSpectralFiniteness S ↔
      ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix ι ι ℝ),
        (∀ r, f r ∈ S) ∧ perronRoot (List.ofFn f).prod = jointSpectralRadius S ^ k := by
  rw [hasJointSpectralFiniteness_def]
  constructor
  · rintro ⟨k, hk, f, hf, heq⟩
    refine ⟨k, hk, f, hf, ?_⟩
    have hpow := congrArg (· ^ k) heq
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (perronRoot_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one] at hpow
  · rintro ⟨k, hk, f, hf, heq⟩
    refine ⟨k, hk, f, hf, ?_⟩
    rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (jointSpectralRadius_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]

/-- Every singleton matrix set `{A}` has the Lagarias–Wang finiteness property. -/
theorem hasJointSpectralFiniteness_singleton (A : Matrix ι ι ℝ) :
    HasJointSpectralFiniteness ({A} : Set (Matrix ι ι ℝ)) := by
  refine ⟨1, Nat.one_pos, fun _ ↦ A, fun _ ↦ rfl, ?_⟩
  simp

/-- The empty matrix set does not have the Lagarias–Wang finiteness property. -/
theorem not_hasJointSpectralFiniteness_empty :
    ¬ HasJointSpectralFiniteness (∅ : Set (Matrix ι ι ℝ)) := by
  rintro ⟨k, hk, f, hf, _⟩
  exact hf ⟨0, hk⟩

/-- Invariance of `Matrix.HasJointSpectralFiniteness` under nonzero scalar multiplication. -/
theorem hasJointSpectralFiniteness_smul {c : ℝ} (hc : c ≠ 0) (S : Set (Matrix ι ι ℝ)) :
    HasJointSpectralFiniteness (c • S) ↔ HasJointSpectralFiniteness S := by
  rw [hasJointSpectralFiniteness_def, hasJointSpectralFiniteness_def]
  have hcpos : 0 < |c| := abs_pos.mpr hc
  constructor
  · rintro ⟨k, hk, f, hf, heq⟩
    choose g hg hgf using fun r ↦ hf r
    refine ⟨k, hk, g, hg, ?_⟩
    have hf_eq : f = fun r ↦ c • g r := funext fun r ↦ (hgf r).symm
    rw [hf_eq, list_ofFn_smul, perronRoot_smul, abs_pow,
      Real.mul_rpow (by positivity) (perronRoot_nonneg _), jointSpectralRadius_smul] at heq
    have hpow : (|c| ^ k) ^ (k : ℝ)⁻¹ = |c| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
    rw [hpow] at heq
    exact mul_left_cancel₀ hcpos.ne' heq
  · rintro ⟨k, hk, g, hg, heq⟩
    refine ⟨k, hk, fun r ↦ c • g r, fun r ↦ ⟨g r, hg r, rfl⟩, ?_⟩
    rw [list_ofFn_smul, perronRoot_smul, abs_pow,
      Real.mul_rpow (by positivity) (perronRoot_nonneg _), jointSpectralRadius_smul]
    have hpow : (|c| ^ k) ^ (k : ℝ)⁻¹ = |c| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
    rw [hpow, heq]

/-- Invariance of `Matrix.HasJointSpectralFiniteness` under matrix transposition. -/
theorem hasJointSpectralFiniteness_image_transpose (S : Set (Matrix ι ι ℝ)) :
    HasJointSpectralFiniteness (Matrix.transpose '' S) ↔ HasJointSpectralFiniteness S := by
  rw [hasJointSpectralFiniteness_def, hasJointSpectralFiniteness_def]
  constructor
  · rintro ⟨k, hk, f, hf, heq⟩
    choose g hg hgf using fun r ↦ hf r
    refine ⟨k, hk, fun r ↦ g r.rev, fun r ↦ hg r.rev, ?_⟩
    have hf_eq : f = fun r ↦ (g r)ᵀ := funext fun r ↦ (hgf r).symm
    rw [hf_eq, list_ofFn_map_transpose, perronRoot_transpose_self,
      jointSpectralRadius_image_transpose] at heq
    exact heq
  · rintro ⟨k, hk, g, hg, heq⟩
    refine ⟨k, hk, fun r ↦ (g r.rev)ᵀ, fun r ↦ ⟨g r.rev, hg r.rev, rfl⟩, ?_⟩
    have hprod : (List.ofFn fun r : Fin k ↦ (g r.rev)ᵀ).prod = (List.ofFn g).prodᵀ := by
      rw [list_ofFn_map_transpose]
      simp [Fin.rev_rev]
    rw [hprod, perronRoot_transpose_self, jointSpectralRadius_image_transpose, heq]

/-- Zero-gap Lagarias–Wang finiteness criterion for a finite-length word product: if `S` is
bounded and some positive-length word `f` satisfies
`jointSpectralRadius S ≤ perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹`, then equality holds and `S`
has the finiteness property. -/
theorem hasJointSpectralFiniteness_of_le_perronRoot_prod {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 0 < k) {f : Fin k → Matrix ι ι ℝ}
    (hf : ∀ r, f r ∈ S)
    (hle : jointSpectralRadius S ≤ perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹) :
    jointSpectralRadius S = perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹ ∧
      HasJointSpectralFiniteness S := by
  have heq : jointSpectralRadius S = perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹ :=
    le_antisymm hle (perronRoot_prod_rpow_le_jointSpectralRadius hS hk hf)
  exact ⟨heq, k, hk, f, hf, heq.symm⟩

/-- Specialization (`k = 1`) of the zero-gap finiteness criterion: if `S` is bounded, `A ∈ S`, and
`jointSpectralRadius S ≤ perronRoot A`, then `jointSpectralRadius S = perronRoot A` and `S` has
the Lagarias–Wang finiteness property. -/
theorem hasJointSpectralFiniteness_of_mem_le_perronRoot {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {A : Matrix ι ι ℝ} (hA : A ∈ S)
    (hle : jointSpectralRadius S ≤ perronRoot A) :
    jointSpectralRadius S = perronRoot A ∧ HasJointSpectralFiniteness S := by
  have h := hasJointSpectralFiniteness_of_le_perronRoot_prod hS Nat.one_pos
    (f := fun _ : Fin 1 ↦ A) (fun _ ↦ hA) (by simpa using hle)
  simpa using h

end FinitenessProperty

/-! ### 5. Concrete `Fin 2` separation and sharpness witnesses -/

section Witnesses

private lemma perronRoot_single_zero_one_fin_two :
    perronRoot (Matrix.single (0 : Fin 2) 1 (1 : ℝ)) = 0 := by
  set E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  have hsq : E ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : ∀ k : ℕ, 2 ≤ k → E ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hsq, zero_mul]
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  have hlim : Tendsto (fun k : ℕ ↦ ‖E ^ k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 (perronRoot E)) := by
    rw [perronRoot_eq_gelfandRadius E]
    refine (tendsto_gelfandRadius (E.map Complex.ofReal)).congr fun k ↦ ?_
    rw [map_ofReal_pow, linfty_opNorm_map_ofReal]
  refine tendsto_nhds_unique hlim ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [hpow k hk, norm_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

private lemma list_ofFn_smul_one {k : ℕ} (c : Fin k → ℝ) :
    (List.ofFn fun r : Fin k ↦ c r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod =
      (∏ r : Fin k, c r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ, smul_mul_smul_comm, mul_one]

/-- Positive witness for `Matrix.HasJointSpectralFiniteness` with `k = 2` attainment and strict
gap over individual Perron roots: for `E₀₁ = single 0 1 1` and `E₁₀ = single 1 0 1` in
`M₂(ℝ)`, both generators are nilpotent (`perronRoot = 0`) while `jointSpectralRadius {E₀₁, E₁₀} = 1`
and `{E₀₁, E₁₀}` has the Lagarias–Wang finiteness property. -/
theorem exists_fin_two_pair_perronRoot_zero_jointSpectralRadius_one :
    let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    let E₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1
    perronRoot E₀₁ = 0 ∧ perronRoot E₁₀ = 0 ∧
      jointSpectralRadius ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
      HasJointSpectralFiniteness ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro E₀₁ E₁₀
  have hE01 : perronRoot E₀₁ = 0 := perronRoot_single_zero_one_fin_two
  have hT : E₀₁ᵀ = E₁₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₁, E₁₀]
  have hE10 : perronRoot E₁₀ = 0 := by rw [← hT, perronRoot_transpose_self, hE01]
  have hnorm01 : ‖E₀₁‖ ≤ 1 := by
    refine (linfty_opNorm_le_entryL1Norm E₀₁).trans ?_
    rw [entryL1Norm_def, Fin.sum_univ_two]
    simp [E₀₁, Fin.sum_univ_two]
  have hnorm10 : ‖E₁₀‖ ≤ 1 := by
    refine (linfty_opNorm_le_entryL1Norm E₁₀).trans ?_
    rw [entryL1Norm_def, Fin.sum_univ_two]
    simp [E₁₀, Fin.sum_univ_two]
  have hupper : jointSpectralRadius ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 :=
    jointSpectralRadius_le_of_norm_le zero_le_one fun A hA ↦ by
      rcases hA with rfl | rfl <;> assumption
  set P : Matrix (Fin 2) (Fin 2) ℝ := E₀₁ * E₁₀
  have hP00 : P = Matrix.single 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, E₀₁, E₁₀]
  have hP_idemp : P * P = P := by
    rw [hP00]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP_pow : ∀ k : ℕ, 1 ≤ k → P ^ k = P := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hk (Nat.lt_succ_self _))) with
        hk0 | hk1
      · have hk0' : k = 0 := by omega
        subst hk0'; simp
      · rw [pow_succ, ih (by omega), hP_idemp]
  have hP_norm : ‖P‖ = 1 := by
    have hP_le : ‖P‖ ≤ 1 := by
      refine (linfty_opNorm_le_entryL1Norm P).trans ?_
      rw [hP00, entryL1Norm_def, Fin.sum_univ_two]
      simp [Fin.sum_univ_two]
    have hP_ge : 1 ≤ ‖P‖ := by
      rw [hP00, Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe]
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
      simp [Fin.sum_univ_two]
    exact le_antisymm hP_le hP_ge
  have hP_root : perronRoot P = 1 := by
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
    have hlim : Tendsto (fun k : ℕ ↦ ‖P ^ k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 (perronRoot P)) := by
      rw [perronRoot_eq_gelfandRadius P]
      refine (tendsto_gelfandRadius (P.map Complex.ofReal)).congr fun k ↦ ?_
      rw [map_ofReal_pow, linfty_opNorm_map_ofReal]
    refine tendsto_nhds_unique hlim ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hP_pow k hk, hP_norm, Real.one_rpow]
  set f : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![E₀₁, E₁₀]
  have hf : ∀ r : Fin 2, f r ∈ ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ)) := fun r ↦ by
    fin_cases r <;> simp [f]
  have hprod : (List.ofFn f).prod = P := by
    simp [f, List.ofFn_succ, P]
  have hS : Bornology.IsBounded ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    (Set.toFinite ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ))).isBounded
  have hlower : 1 ≤ jointSpectralRadius ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    have h := perronRoot_prod_rpow_le_jointSpectralRadius hS (by omega : 0 < 2) hf
    rw [hprod, hP_root, Real.one_rpow] at h
    exact h
  have hJ : jointSpectralRadius ({E₀₁, E₁₀} : Set (Matrix (Fin 2) (Fin 2) ℝ)) = 1 :=
    le_antisymm hupper hlower
  refine ⟨hE01, hE10, hJ, 2, by omega, f, hf, ?_⟩
  rw [hprod, hP_root, Real.one_rpow, hJ]

/-- Strict separation between the joint spectral radius and the length-`1` entrywise `ℓ¹` word
supremum for the nilpotent Jordan generator `single 0 1 1`. -/
theorem jointSpectralRadius_single_zero_one_lt_entryL1Sup :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    jointSpectralRadius ({E} : Set (Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
      jointProductEntryL1Sup ({E} : Set (Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1 ∧
      jointSpectralRadius ({E} : Set (Matrix (Fin 2) (Fin 2) ℝ)) <
        jointProductEntryL1Sup ({E} : Set (Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  intro E
  have hJ : jointSpectralRadius ({E} : Set (Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    rw [jointSpectralRadius_singleton, perronRoot_single_zero_one_fin_two]
  have hL : jointProductEntryL1Sup ({E} : Set (Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1 := by
    rw [jointProductEntryL1Sup_singleton, pow_one, entryL1Norm_def, Fin.sum_univ_two]
    simp [E, Fin.sum_univ_two]
  exact ⟨hJ, hL, by linarith⟩

/-- Negative witness for `Matrix.HasJointSpectralFiniteness` on a nonempty bounded family of
matrices with `jointSpectralRadius S = 1`: `S = {c • I₂ | c ∈ [0, 1)}` is bounded, nonempty, and
satisfies `jointSpectralRadius S = 1`, yet no finite word attains the joint spectral radius. -/
theorem exists_bounded_nonempty_not_hasJointSpectralFiniteness :
    ∃ S : Set (Matrix (Fin 2) (Fin 2) ℝ),
      S.Nonempty ∧ Bornology.IsBounded S ∧
      jointSpectralRadius S = 1 ∧ ¬ HasJointSpectralFiniteness S := by
  set S : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    (fun c : ℝ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) '' Set.Ico 0 1
  have hSne : S.Nonempty := ⟨0 • 1, 0, Set.left_mem_Ico.mpr zero_lt_one, rfl⟩
  have hnorm : ∀ A ∈ S, ‖A‖ ≤ 1 := by
    rintro _ ⟨c, ⟨hc0, hc1⟩, rfl⟩
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact hc1.le
  have hSb : Bornology.IsBounded S :=
    (isBounded_iff_bddAbove_linfty_opNorm S).mpr ⟨1, fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hnorm A hA⟩
  have hupper : jointSpectralRadius S ≤ 1 := jointSpectralRadius_le_of_norm_le zero_le_one hnorm
  have hlower : 1 ≤ jointSpectralRadius S := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    by_cases hr0 : r ≤ 0
    · exact hr0.trans (jointSpectralRadius_nonneg S)
    · have hr0' : 0 < r := lt_of_not_ge hr0
      have hmem : r • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ S := ⟨r, ⟨hr0'.le, hr⟩, rfl⟩
      have hle := perronRoot_le_jointSpectralRadius hSb hmem
      rwa [perronRoot_smul, perronRoot_one, mul_one, abs_of_nonneg hr0'.le] at hle
  have hJ : jointSpectralRadius S = 1 := le_antisymm hupper hlower
  refine ⟨S, hSne, hSb, hJ, ?_⟩
  rintro ⟨k, hk, f, hf, heq⟩
  choose c hc hcf using fun r ↦ hf r
  have hf_eq : f = fun r ↦ c r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := funext fun r ↦ (hcf r).symm
  have hprod : (List.ofFn f).prod = (∏ r : Fin k, c r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hf_eq, list_ofFn_smul_one]
  have hlt1 : ∏ r : Fin k, c r < 1 := by
    have h0 : ∀ r : Fin k, 0 ≤ c r := fun r ↦ (hc r).1
    have h1 : ∀ r : Fin k, c r < 1 := fun r ↦ (hc r).2
    have hprod_le : (∏ r : Fin k, c r) ≤ c ⟨0, hk⟩ := by
      have hsplit : ∏ r : Fin k, c r =
          c ⟨0, hk⟩ * ∏ r ∈ Finset.univ.erase ⟨0, hk⟩, c r :=
        (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ ⟨0, hk⟩)).symm
      rw [hsplit]
      refine mul_le_of_le_one_right (h0 ⟨0, hk⟩) ?_
      exact Finset.prod_le_one₀ (fun r _ ↦ h0 r) (fun r _ ↦ (h1 r).le)
    exact hprod_le.trans_lt (h1 ⟨0, hk⟩)
  have hnn : 0 ≤ ∏ r : Fin k, c r := Finset.prod_nonneg fun r _ ↦ (hc r).1
  rw [hprod, perronRoot_smul, perronRoot_one, mul_one, abs_of_nonneg hnn, hJ] at heq
  have hlt_rpow : (∏ r : Fin k, c r) ^ (k : ℝ)⁻¹ < 1 := by
    have h1pow : (1 : ℝ) ^ (k : ℝ)⁻¹ = 1 := Real.one_rpow _
    rw [← h1pow]
    exact Real.rpow_lt_rpow hnn hlt1 (by positivity)
  linarith

end Witnesses

end Matrix
