module

public import PaperLib.Analysis.SignRegularity.Basic

/-!
# Density of Strictly Sign-Regular Matrices and Line Insertion

The Gantmacher–Krein density theorem for sign-regular matrices and the Choudhury–Yadav line
insertion theorem for strictly sign-regular matrices.

## Main declarations

* Vanishing-minor order & Gaussian smoothing: `Matrix.HasVanishingMinorsAbove`,
  `Matrix.exists_nonzero_minor_of_le`, `Matrix.gaussKernel`,
  `Matrix.gaussKernel_eq_diagonal_mul_exp_mul_diagonal`, `Matrix.isTotallyPositive_gaussKernel`,
  `Matrix.tendsto_gaussKernel_atTop`, `Matrix.exists_rankOne_bump_strictSign`.
* **Gantmacher–Krein density theorem**: `Matrix.exists_isStrictlySignRegularWith_abs_sub_lt`,
  `Matrix.exists_tendsto_isStrictlySignRegularWith`, `Matrix.isClosed_isSignRegularWith`,
  `Matrix.closure_isStrictlySignRegularWith`, `Matrix.dense_isStrictlySignRegularWith`,
  `Matrix.exists_isStrictlySignRegular_abs_sub_lt`, `Matrix.exists_tendsto_isStrictlySignRegular`.
* **Choudhury–Yadav line insertion theorem**: `Matrix.exists_snocRow_isStrictlySignRegularWith`,
  `Matrix.exists_consRow_isStrictlySignRegularWith`,
  `Matrix.exists_snocCol_isStrictlySignRegularWith`,
  `Matrix.exists_consCol_isStrictlySignRegularWith`,
  `Matrix.exists_submatrix_isStrictlySignRegularWith_of_le_rect`,
  `Matrix.exists_submatrix_isStrictlySignRegularWith_of_le`.
* Nontrivial witnesses: `Matrix.exists_isStrictlySignRegularWith_abs_sub_lt_one_finTwo`,
  `Matrix.exists_snocCol_isStrictlySignRegularWith_finTwo_finThree`,
  `Matrix.exists_submatrix_isStrictlySignRegularWith_finTwo_finThree`.

## References

* Projesh Nath Choudhury, Shivangi Yadav, *Sign regularity preserving linear operators*,
  arXiv:2408.02428 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Vanishing minors above an order, polynomial dominance, and determinant helpers -/

section VanishingMinors

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R]

/-- `A : Matrix ι κ R` has **vanishing minors above order `r`** if every `k × k` minor with
`r < k` and strictly increasing row and column indices has determinant `0`. -/
def HasVanishingMinorsAbove (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, r < k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → (A.submatrix rows cols).det = 0

theorem hasVanishingMinorsAbove_def (r : ℕ) (A : Matrix ι κ R) :
    A.HasVanishingMinorsAbove r ↔
      ∀ ⦃k : ℕ⦄, r < k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → (A.submatrix rows cols).det = 0 :=
  Iff.rfl

theorem HasVanishingMinorsAbove.mono {r₁ r₂ : ℕ} {A : Matrix ι κ R}
    (hA : A.HasVanishingMinorsAbove r₁) (hr : r₁ ≤ r₂) : A.HasVanishingMinorsAbove r₂ :=
  fun _ hk _ _ hr' hc' ↦ hA (hr.trans_lt hk) hr' hc'

protected theorem HasVanishingMinorsAbove.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {r : ℕ} {A : Matrix ι κ R} (hA : A.HasVanishingMinorsAbove r)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).HasVanishingMinorsAbove r :=
  fun _ hk _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk (hf.comp hr) (hg.comp hc)

protected theorem HasVanishingMinorsAbove.transpose {r : ℕ} {A : Matrix ι κ R}
    (hA : A.HasVanishingMinorsAbove r) : Aᵀ.HasVanishingMinorsAbove r :=
  fun _ hk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk hc hr

@[simp, grind =] theorem hasVanishingMinorsAbove_transpose_iff (r : ℕ) (A : Matrix ι κ R) :
    Aᵀ.HasVanishingMinorsAbove r ↔ A.HasVanishingMinorsAbove r :=
  ⟨fun h ↦ by simpa using h.transpose, HasVanishingMinorsAbove.transpose⟩

private lemma exists_nonzero_minor_pred {A : Matrix ι κ R} {k : ℕ}
    (hk : ∃ (rows : Fin (k + 1) → ι) (cols : Fin (k + 1) → κ),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0) :
    ∃ (rows : Fin k → ι) (cols : Fin k → κ),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0 := by
  obtain ⟨rows, cols, hrows, hcols, hdet⟩ := hk
  rw [det_succ_row_zero] at hdet
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨rows ∘ Fin.succ, cols ∘ j.succAbove, hrows.comp Fin.strictMono_succ,
    hcols.comp j.strictMono_succAbove, ?_⟩
  simpa [submatrix_submatrix] using right_ne_zero_of_mul hj

/-- Downward propagation of nonzero minors: if `A` has a nonzero `r × r` minor and `k ≤ r`, then
`A` has a nonzero `k × k` minor (via Laplace expansion along the top row). -/
theorem exists_nonzero_minor_of_le {A : Matrix ι κ R} {k r : ℕ} (hkr : k ≤ r)
    (hr : ∃ (rows : Fin r → ι) (cols : Fin r → κ),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0) :
    ∃ (rows : Fin k → ι) (cols : Fin k → κ),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
  clear hkr
  induction d with
  | zero => exact hr
  | succ d ih =>
    have hr' : ∃ (rows : Fin (k + d + 1) → ι) (cols : Fin (k + d + 1) → κ),
        StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0 := by
      rwa [Nat.add_assoc]
    exact ih (exists_nonzero_minor_pred hr')

end VanishingMinors

section RealHelpers

private lemma tendsto_matrix_of_entrywise {X m n R : Type*} [TopologicalSpace R] {F : Filter X}
    {f : X → Matrix m n R} {A : Matrix m n R}
    (h : ∀ i j, Filter.Tendsto (fun x ↦ f x i j) F (nhds (A i j))) :
    Filter.Tendsto f F (nhds A) := by
  have hcont : Continuous (Matrix.of : (m → n → R) → Matrix m n R) :=
    continuous_matrix fun i j ↦ continuous_apply_apply i j
  exact hcont.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j)

private lemma exists_pow_sum_pos_of_pos_top {ι : Type*} [Fintype ι]
    (E : ι → ℕ) (c : ι → ℝ) (i₀ : ι) (hc₀ : 0 < c i₀) (hE : ∀ i ≠ i₀, E i < E i₀) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → 0 < ∑ i : ι, c i * M ^ E i := by
  classical
  let s : Finset ι := Finset.univ.erase i₀
  have hsum : ∀ M : ℝ, ∑ i : ι, c i * M ^ E i =
      c i₀ * M ^ E i₀ + ∑ i ∈ s, c i * M ^ E i := fun M ↦
    (Finset.add_sum_erase Finset.univ (fun i ↦ c i * M ^ E i) (Finset.mem_univ i₀)).symm
  rcases s.eq_empty_or_nonempty with hs | hne
  · refine ⟨1, le_rfl, fun M hM ↦ ?_⟩
    rw [hsum, hs, Finset.sum_empty, add_zero]
    exact mul_pos hc₀ (pow_pos (by linarith) _)
  · obtain ⟨i₁, hi₁⟩ := hne
    have hEpos : 1 ≤ E i₀ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (hE i₁ (Finset.ne_of_mem_erase hi₁)))
    let C : ℝ := ∑ i ∈ s, |c i|
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨max 1 ((C + 1) / c i₀), le_max_left _ _, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
    have hM0 : 0 < M := by linarith
    have hcM : C + 1 ≤ c i₀ * M := by
      have h := (div_le_iff₀ hc₀).mp ((le_max_right _ _).trans hM)
      linarith
    have hpow : M ^ (E i₀ - 1) > 0 := pow_pos hM0 _
    have hbound : ∑ i ∈ s, |c i * M ^ E i| ≤ C * M ^ (E i₀ - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hM0.le _)]
      have hle : E i ≤ E i₀ - 1 := Nat.le_pred_of_lt (hE i (Finset.ne_of_mem_erase hi))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hle) (abs_nonneg _)
    have hneg : -(C * M ^ (E i₀ - 1)) ≤ ∑ i ∈ s, c i * M ^ E i :=
      (abs_le.mp ((Finset.abs_sum_le_sum_abs _ _).trans hbound)).1
    have htop : c i₀ * M ^ E i₀ = (c i₀ * M) * M ^ (E i₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hEpos, pow_add, pow_one]
      ring
    rw [hsum, htop]
    nlinarith

private lemma exists_forall_ge_one {α : Type*} [Finite α] (P : α → ℝ → Prop)
    (hP : ∀ a, ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → P a M) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ a : α, ∀ M : ℝ, M₀ ≤ M → P a M := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have hfin : ∀ s : Finset α, ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ a ∈ s, ∀ M : ℝ, M₀ ≤ M → P a M := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨1, le_rfl, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
    | insert a s ha ih =>
      obtain ⟨M₁, hM₁, hP₁⟩ := hP a
      obtain ⟨M₂, hM₂, hP₂⟩ := ih
      refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun b hb M hM ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hP₁ M ((le_max_left _ _).trans hM)
      · exact hP₂ b hb M ((le_max_right _ _).trans hM)
  obtain ⟨M₀, hM₀, h⟩ := hfin Finset.univ
  exact ⟨M₀, hM₀, fun a M hM ↦ h a (Finset.mem_univ a) M hM⟩

private lemma det_updateRow_eq_sum {r : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (a : Fin (r + 1)) (v : Fin (r + 1) → R) :
    (C.updateRow a v).det =
      ∑ b : Fin (r + 1),
        (-1 : R) ^ (a.val + b.val) * v b * (C.submatrix a.succAbove b.succAbove).det := by
  rw [det_succ_row (C.updateRow a v) a]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsub : (C.updateRow a v).submatrix a.succAbove b.succAbove =
      C.submatrix a.succAbove b.succAbove := by
    ext i j
    simp
  simp [hsub]

private lemma det_add_vecMulVec {k : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin k) (Fin k) R) (u v : Fin k → R) :
    (C + Matrix.of fun a b ↦ u a * v b).det =
      C.det + ∑ a : Fin k, u a * (C.updateRow a v).det := by
  classical
  let M : Finset (Fin k) → Matrix (Fin k) (Fin k) R := fun t ↦
    Matrix.of fun a b ↦ if a ∈ t then C a b + u a * v b else C a b
  have hkeep : ∀ (a₀ : Fin k) (t : Finset (Fin k)), a₀ ∉ t →
      ((M t).updateRow a₀ v).det = (C.updateRow a₀ v).det := by
    intro a₀ t ha₀
    induction t using Finset.induction with
    | empty =>
      have h0 : M ∅ = C := by ext a b; simp [M]
      rw [h0]
    | insert a₁ t' ha₁ ih =>
      have hne : a₁ ≠ a₀ := fun h ↦ ha₀ (h ▸ Finset.mem_insert_self a₁ t')
      have ha₀' : a₀ ∉ t' := fun h ↦ ha₀ (Finset.mem_insert_of_mem h)
      have hrow : (M (insert a₁ t')).updateRow a₀ v =
          ((M t').updateRow a₀ v).updateRow a₁ (C a₁ + u a₁ • v) := by
        ext a b
        rcases eq_or_ne a a₀ with rfl | h1
        · simp [hne.symm]
        · rcases eq_or_ne a a₁ with rfl | h2
          · simp [M, h1]
          · simp [M, h1, h2]
      rw [hrow, det_updateRow_add, det_updateRow_smul]
      have hzero : (((M t').updateRow a₀ v).updateRow a₁ v).det = 0 :=
        det_zero_of_row_eq hne (by simp [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm])
      have hsame : ((M t').updateRow a₀ v).updateRow a₁ (C a₁) = (M t').updateRow a₀ v := by
        ext a b
        rcases eq_or_ne a a₁ with rfl | h2
        · simp [M, ha₁, hne]
        · simp [h2]
      rw [hsame, hzero, mul_zero, add_zero, ih ha₀']
  have hmain : ∀ t : Finset (Fin k),
      (M t).det = C.det + ∑ a ∈ t, u a * (C.updateRow a v).det := by
    intro t
    induction t using Finset.induction with
    | empty =>
      have h0 : M ∅ = C := by ext a b; simp [M]
      simp [h0]
    | insert a₀ t' ha₀ ih =>
      have hrow : M (insert a₀ t') = (M t').updateRow a₀ (C a₀ + u a₀ • v) := by
        ext a b
        rcases eq_or_ne a a₀ with rfl | h1
        · simp [M]
        · simp [M, h1]
      rw [hrow, det_updateRow_add, det_updateRow_smul]
      have hsame : (M t').updateRow a₀ (C a₀) = M t' := by
        ext a b
        rcases eq_or_ne a a₀ with rfl | h1
        · simp [M, ha₀]
        · simp [h1]
      rw [hsame, ih, hkeep a₀ t' ha₀, Finset.sum_insert ha₀]
      ring
  have hfull : M Finset.univ = C + Matrix.of fun a b ↦ u a * v b := by
    ext a b
    simp [M]
  simpa [hfull] using hmain Finset.univ

end RealHelpers

/-! ### 2. Gaussian smoothing and the Gantmacher–Krein density theorem -/

section GaussianKernel

/-- The `m × m` Gaussian smoothing kernel `(exp (-t * (i - j)^2))`. -/
noncomputable def gaussKernel (m : ℕ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-t * ((i : ℝ) - (j : ℝ)) ^ 2)

theorem gaussKernel_def (m : ℕ) (t : ℝ) :
    gaussKernel m t = Matrix.of fun (i j : Fin m) ↦ Real.exp (-t * ((i : ℝ) - (j : ℝ)) ^ 2) :=
  rfl

@[simp, grind =] theorem gaussKernel_apply (m : ℕ) (t : ℝ) (i j : Fin m) :
    gaussKernel m t i j = Real.exp (-t * ((i : ℝ) - (j : ℝ)) ^ 2) := rfl

/-- Factorization of `gaussKernel m t` into positive diagonal matrices flanking an exponential
kernel `(exp ((2 * t * i) * j))`. -/
theorem gaussKernel_eq_diagonal_mul_exp_mul_diagonal (m : ℕ) (t : ℝ) :
    gaussKernel m t =
      diagonal (fun i : Fin m ↦ Real.exp (-t * (i : ℝ) ^ 2)) *
        (Matrix.of fun i j : Fin m ↦ Real.exp ((2 * t * (i : ℝ)) * (j : ℝ))) *
        diagonal (fun j : Fin m ↦ Real.exp (-t * (j : ℝ) ^ 2)) := by
  ext i j
  simp only [gaussKernel_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, of_apply,
    ← Real.exp_add]
  congr 1
  ring

/-- For `t > 0`, the Gaussian kernel `gaussKernel m t` is totally positive. -/
theorem isTotallyPositive_gaussKernel (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (gaussKernel m t).IsTotallyPositive := by
  rw [gaussKernel_eq_diagonal_mul_exp_mul_diagonal,
    isTotallyPositive_diagonal_mul_mul_diagonal_iff _
      (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)]
  refine isTotallyPositive_exp_mul ?_ ?_
  · intro i j hij
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    nlinarith
  · intro i j hij
    exact Nat.cast_lt.mpr hij

/-- As `t → +∞`, `gaussKernel m t` converges entrywise to the identity matrix `1`. -/
theorem tendsto_gaussKernel_atTop (m : ℕ) :
    Filter.Tendsto (gaussKernel m) Filter.atTop (nhds 1) := by
  refine tendsto_matrix_of_entrywise fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [gaussKernel_apply]
  · have hne : ((i : ℝ) - (j : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij))
    have hsq : 0 < ((i : ℝ) - (j : ℝ)) ^ 2 := sq_pos_of_ne_zero hne
    have hlim : Filter.Tendsto (fun t : ℝ ↦ -t * ((i : ℝ) - (j : ℝ)) ^ 2)
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.atBot_mul_const hsq
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * ((i : ℝ) - (j : ℝ)) ^ 2))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlim
    simpa [gaussKernel_apply, Matrix.one_apply, hij] using hexp

end GaussianKernel

section GantmacherKrein

private lemma card_le_min_of_strictMono' {m n k : ℕ} {r : Fin k → Fin m} {c : Fin k → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.injective)

private lemma exists_max_minor_order {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ r : ℕ, r ≤ min m n ∧ A.HasVanishingMinorsAbove r ∧
      (1 ≤ r → ∃ (rows : Fin r → Fin m) (cols : Fin r → Fin n),
        StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0) := by
  classical
  let S : Finset ℕ := (Finset.range (min m n + 1)).filter fun k ↦
    ∃ (rows : Fin k → Fin m) (cols : Fin k → Fin n),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, ?_⟩⟩
    simp [det_isEmpty]
  let r := S.max' hS
  have hr_mem : r ∈ S := Finset.max'_mem S hS
  obtain ⟨hr_range, hr_ex⟩ := Finset.mem_filter.mp hr_mem
  refine ⟨r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_range), ?_, fun _ ↦ hr_ex⟩
  intro k hk rows cols hrows hcols
  by_contra hne
  have hk_le : k ≤ min m n := card_le_min_of_strictMono' hrows hcols
  have hk_mem : k ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rows, cols, hrows, hcols, hne⟩
  exact absurd (Finset.le_max' S k hk_mem) (not_le_of_gt hk)

private lemma det_submatrix_gaussKernel_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    ((gaussKernel m t * A * gaussKernel n t).submatrix rows cols).det =
      ∑ s : {s : Finset (Fin n) // s.card = k},
        ∑ u : {u : Finset (Fin m) // u.card = k},
          ((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
            (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det *
            ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det := by
  rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t * A) (gaussKernel n t) rows cols]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t) A rows
      (s.val.orderEmbOfFin s.property),
    Finset.sum_mul]

private lemma strictMono_orderEmb_eq {m k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) :
    ⇑((Finset.univ.image f).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin])) =
      f := by
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  refine ((Finset.univ.image f).orderEmbOfFin hcard).strictMono.eq_of_range_eq hf ?_
  ext x
  simp [Finset.range_orderEmbOfFin]

private lemma gaussKernel_smoothing_props {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularWith ε)
    (hA_van : A.HasVanishingMinorsAbove r)
    (hA_nz : 1 ≤ r → ∃ (rows : Fin r → Fin m) (cols : Fin r → Fin n),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    (∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
      StrictMono rows → StrictMono cols →
      0 < (ε k : ℝ) * ((gaussKernel m t * A * gaussKernel n t).submatrix rows cols).det) ∧
    (gaussKernel m t * A * gaussKernel n t).HasVanishingMinorsAbove r := by
  have hGm := isTotallyPositive_gaussKernel m ht
  have hGn := isTotallyPositive_gaussKernel n ht
  refine ⟨?_, ?_⟩
  · intro k hk1 hkr rows cols hrows hcols
    rw [det_submatrix_gaussKernel_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hnn : ∀ (s : {s : Finset (Fin n) // s.card = k})
        (u : {u : Finset (Fin m) // u.card = k}),
        0 ≤ (ε k : ℝ) * (((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
          (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det *
          ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det) := by
      intro s u
      have hm_pos : 0 < ((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det :=
        hGm hrows (u.val.orderEmbOfFin u.property).strictMono
      have hn_pos : 0 < ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det :=
        hGn (s.val.orderEmbOfFin s.property).strictMono hcols
      have ha_nn : 0 ≤ (ε k : ℝ) *
          (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det :=
        hA hk1 (u.val.orderEmbOfFin u.property).strictMono
            (s.val.orderEmbOfFin s.property).strictMono
      have hre : (ε k : ℝ) * (((gaussKernel m t).submatrix rows
          (u.val.orderEmbOfFin u.property)).det *
            (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det *
            ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det) =
          ((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
            ((ε k : ℝ) * (A.submatrix (u.val.orderEmbOfFin u.property)
                (s.val.orderEmbOfFin s.property)).det) *
            ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det := by ring
      rw [hre]
      exact mul_nonneg (mul_nonneg hm_pos.le ha_nn) hn_pos.le
    obtain ⟨u₀, s₀, hu₀, hs₀, hdet₀⟩ := exists_nonzero_minor_of_le hkr (hA_nz (hk1.trans hkr))
    let u₀' : {u : Finset (Fin m) // u.card = k} :=
      ⟨Finset.univ.image u₀, by rw [Finset.card_image_of_injective _ hu₀.injective]; simp⟩
    let s₀' : {s : Finset (Fin n) // s.card = k} :=
      ⟨Finset.univ.image s₀, by rw [Finset.card_image_of_injective _ hs₀.injective]; simp⟩
    have hpos : 0 < (ε k : ℝ) *
        (((gaussKernel m t).submatrix rows (u₀'.val.orderEmbOfFin u₀'.property)).det *
          (A.submatrix (u₀'.val.orderEmbOfFin u₀'.property)
              (s₀'.val.orderEmbOfFin s₀'.property)).det *
          ((gaussKernel n t).submatrix (s₀'.val.orderEmbOfFin s₀'.property) cols).det) := by
      have hu_eq : ⇑(u₀'.val.orderEmbOfFin u₀'.property) = u₀ := strictMono_orderEmb_eq hu₀
      have hs_eq : ⇑(s₀'.val.orderEmbOfFin s₀'.property) = s₀ := strictMono_orderEmb_eq hs₀
      have hm_pos : 0 < ((gaussKernel m t).submatrix rows
          (u₀'.val.orderEmbOfFin u₀'.property)).det :=
        hGm hrows (u₀'.val.orderEmbOfFin u₀'.property).strictMono
      have hn_pos : 0 < ((gaussKernel n t).submatrix
          (s₀'.val.orderEmbOfFin s₀'.property) cols).det :=
        hGn (s₀'.val.orderEmbOfFin s₀'.property).strictMono hcols
      have ha_nn : 0 ≤ (ε k : ℝ) * (A.submatrix u₀ s₀).det := hA hk1 hu₀ hs₀
      have ha_ne : (ε k : ℝ) * (A.submatrix u₀ s₀).det ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (ε k).ne_zero) hdet₀
      have ha_pos : 0 < (ε k : ℝ) * (A.submatrix u₀ s₀).det := lt_of_le_of_ne ha_nn ha_ne.symm
      rw [hu_eq] at hm_pos
      rw [hs_eq] at hn_pos
      rw [hu_eq, hs_eq]
      have hre : (ε k : ℝ) * (((gaussKernel m t).submatrix rows u₀).det *
            (A.submatrix u₀ s₀).det * ((gaussKernel n t).submatrix s₀ cols).det) =
          ((gaussKernel m t).submatrix rows u₀).det *
            ((ε k : ℝ) * (A.submatrix u₀ s₀).det) * ((gaussKernel n t).submatrix s₀ cols).det := by
        ring
      rw [hre]
      exact mul_pos (mul_pos hm_pos ha_pos) hn_pos
    exact Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun u _ ↦ hnn s u)
      ⟨s₀', Finset.mem_univ _, Finset.sum_pos' (fun u _ ↦ hnn s₀' u) ⟨u₀', Finset.mem_univ _, hpos⟩⟩
  · intro k hk rows cols _ _
    rw [det_submatrix_gaussKernel_mul]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    rw [hA_van hk (u.val.orderEmbOfFin u.property).strictMono
        (s.val.orderEmbOfFin s.property).strictMono]
    ring

private lemma exists_rankOne_bump_base {m n r : ℕ} {ε : ℕ → ℤˣ}
    {B : Matrix (Fin m) (Fin n) ℝ}
    (hB_pos : ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
      StrictMono rows → StrictMono cols → 0 < (ε k : ℝ) * (B.submatrix rows cols).det) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ ⦃rows : Fin (r + 1) → Fin m⦄ ⦃cols : Fin (r + 1) → Fin n⦄,
        StrictMono rows → StrictMono cols →
        0 < ((if r = 0 then (1 : ℤˣ) else ε r : ℤˣ) : ℝ) *
          ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            (-1 : ℝ) ^ (a.val + b.val) * M ^ ((rows a).val + (cols b).val) *
              ((B.submatrix rows cols).submatrix a.succAbove b.succAbove).det := by
  let s_r : ℤˣ := if r = 0 then 1 else ε r
  let PIdx := {rows : Fin (r + 1) → Fin m // StrictMono rows} ×
    {cols : Fin (r + 1) → Fin n // StrictMono cols}
  obtain ⟨M₀, hM₀, hM⟩ := exists_forall_ge_one (fun p : PIdx ↦ fun M : ℝ ↦
      0 < (s_r : ℝ) * ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        (-1 : ℝ) ^ (a.val + b.val) * M ^ ((p.1.val a).val + (p.2.val b).val) *
          (((B.submatrix p.1.val p.2.val).submatrix a.succAbove b.succAbove).det))
    fun ⟨⟨rows, hrows⟩, ⟨cols, hcols⟩⟩ ↦ by
      let E : Fin (r + 1) × Fin (r + 1) → ℕ := fun ab ↦ (rows ab.1).val + (cols ab.2).val
      let c : Fin (r + 1) × Fin (r + 1) → ℝ := fun ab ↦
        (s_r : ℝ) * ((-1 : ℝ) ^ (ab.1.val + ab.2.val) *
          ((B.submatrix rows cols).submatrix ab.1.succAbove ab.2.succAbove).det)
      have hc_top : 0 < c (Fin.last r, Fin.last r) := by
        have hpow : (-1 : ℝ) ^ ((Fin.last r).val + (Fin.last r).val) = 1 := by
          simp [← two_mul, pow_mul]
        rw [show c (Fin.last r, Fin.last r) =
            (s_r : ℝ) * (((B.submatrix rows cols).submatrix
              (Fin.last r).succAbove (Fin.last r).succAbove).det) by simp [c]]
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [s_r, det_isEmpty]
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hsr : s_r = ε r := ite_eq_right_iff.mpr fun h ↦ absurd h hr0
          rw [hsr, submatrix_submatrix]
          exact hB_pos hr1 le_rfl (hrows.comp (Fin.last r).strictMono_succAbove)
            (hcols.comp (Fin.last r).strictMono_succAbove)
      have hE : ∀ ab ≠ (Fin.last r, Fin.last r), E ab < E (Fin.last r, Fin.last r) := by
        intro ⟨a, b⟩ hab
        have hle_a : (rows a).val ≤ (rows (Fin.last r)).val := hrows.monotone (Fin.le_last a)
        have hle_b : (cols b).val ≤ (cols (Fin.last r)).val := hcols.monotone (Fin.le_last b)
        rcases ne_or_eq a (Fin.last r) with ha | rfl
        · have hlt : (rows a).val < (rows (Fin.last r)).val :=
            hrows (lt_of_le_of_ne (Fin.le_last a) ha)
          simp only [E]
          omega
        · have hb : b ≠ Fin.last r := fun h ↦ hab (Prod.ext rfl h)
          have hlt : (cols b).val < (cols (Fin.last r)).val :=
            hcols (lt_of_le_of_ne (Fin.le_last b) hb)
          simp only [E]
          omega
      obtain ⟨M₀, hM₀, hsum⟩ := exists_pow_sum_pos_of_pos_top E c (Fin.last r, Fin.last r) hc_top hE
      refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
      have hre : (s_r : ℝ) * ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            (-1 : ℝ) ^ (a.val + b.val) * M ^ ((rows a).val + (cols b).val) *
              ((B.submatrix rows cols).submatrix a.succAbove b.succAbove).det =
          ∑ ab : Fin (r + 1) × Fin (r + 1), c ab * M ^ E ab := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by simp only [c, E]; ring
      rw [hre]
      exact hsum M hM
  exact ⟨M₀, hM₀, fun rows cols hrows hcols ↦ hM ⟨⟨rows, hrows⟩, ⟨cols, hcols⟩⟩ M₀ le_rfl⟩

/-- **Rank-1 bumping lemma**: if `B` has strict sign `ε k` on all `k × k` minors with `1 ≤ k ≤ r`
and vanishing minors above order `r`, then adding a sufficiently small rank-1 exponential
perturbation yields `B'` with strict sign `ε k` on all `1 ≤ k ≤ r + 1`, vanishing minors above
`r + 1`, and entrywise distance `< δ` from `B`. -/
theorem exists_rankOne_bump_strictSign {m n r : ℕ} {ε : ℕ → ℤˣ}
    {B : Matrix (Fin m) (Fin n) ℝ}
    (hB_pos : ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
      StrictMono rows → StrictMono cols → 0 < (ε k : ℝ) * (B.submatrix rows cols).det)
    (hB_van : B.HasVanishingMinorsAbove r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B' : Matrix (Fin m) (Fin n) ℝ,
      (∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r + 1 → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
        StrictMono rows → StrictMono cols → 0 < (ε k : ℝ) * (B'.submatrix rows cols).det) ∧
      B'.HasVanishingMinorsAbove (r + 1) ∧
      ∀ i j, |B' i j - B i j| < δ := by
  let s_r : ℤˣ := if r = 0 then 1 else ε r
  obtain ⟨M, _, hM_base⟩ := exists_rankOne_bump_base hB_pos
  let V : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ M ^ i.val * M ^ j.val
  let sgn : ℝ := ((s_r * ε (r + 1) : ℤˣ) : ℝ)
  let f : ℝ → Matrix (Fin m) (Fin n) ℝ := fun δ₀ ↦ B + (sgn * δ₀) • V
  have hf_cont : Continuous f :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have hf_tend : Filter.Tendsto f (nhds 0) (nhds B) := by
    have h0 : f 0 = B := by simp [f]
    rw [← h0]
    exact hf_cont.continuousAt
  let SmallIdx := Σ k : Fin (r + 1),
    {rows : Fin k.val → Fin m // StrictMono rows} × {cols : Fin k.val → Fin n // StrictMono cols}
  have hev_small : ∀ idx : SmallIdx, ∀ᶠ δ₀ in nhds (0 : ℝ),
      1 ≤ idx.1.val → 0 < (ε idx.1.val : ℝ) * ((f δ₀).submatrix idx.2.1.val idx.2.2.val).det := by
    intro ⟨k, ⟨rows, hrows⟩, ⟨cols, hcols⟩⟩
    by_cases hk1 : 1 ≤ k.val
    · have hcont_det : Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦
          (ε k.val : ℝ) * (X.submatrix rows cols).det :=
        continuous_const.mul (Continuous.matrix_det (continuous_id.matrix_submatrix rows cols))
      have hev := (hcont_det.continuousAt.tendsto.comp hf_tend).eventually
        (eventually_gt_nhds (hB_pos hk1 (Nat.le_of_lt_succ k.isLt) hrows hcols))
      exact hev.mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hk1
  have hev_dist : ∀ p : Fin m × Fin n, ∀ᶠ δ₀ in nhds (0 : ℝ), |f δ₀ p.1 p.2 - B p.1 p.2| < δ := by
    intro ⟨i, j⟩
    have hcont_entry : Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦ |X i j - B i j| :=
      ((continuous_apply_apply i j).sub continuous_const).abs
    exact (hcont_entry.continuousAt.tendsto.comp hf_tend).eventually
      (eventually_lt_nhds (by simpa using hδ))
  have hev_all : ∀ᶠ δ₀ in nhds (0 : ℝ),
      (∀ idx : SmallIdx, 1 ≤ idx.1.val →
        0 < (ε idx.1.val : ℝ) * ((f δ₀).submatrix idx.2.1.val idx.2.2.val).det) ∧
      (∀ p : Fin m × Fin n, |f δ₀ p.1 p.2 - B p.1 p.2| < δ) :=
    (Filter.eventually_all.mpr hev_small).and (Filter.eventually_all.mpr hev_dist)
  obtain ⟨e₀, he₀, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  let δ₀ : ℝ := e₀ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos he₀
  have hδ₀_mem : dist δ₀ 0 < e₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
    exact half_lt_self he₀
  obtain ⟨hsmall, hdist⟩ := hball hδ₀_mem
  have hdet_bump : ∀ ⦃k : ℕ⦄ (rows : Fin k → Fin m) (cols : Fin k → Fin n),
      ((f δ₀).submatrix rows cols).det =
        (B.submatrix rows cols).det +
          (sgn * δ₀) * ∑ a : Fin k, M ^ (rows a).val *
            ((B.submatrix rows cols).updateRow a (fun b ↦ M ^ (cols b).val)).det := by
    intro k rows cols
    have hsub : (f δ₀).submatrix rows cols =
        B.submatrix rows cols +
          Matrix.of fun a b ↦ ((sgn * δ₀) * M ^ (rows a).val) * M ^ (cols b).val := by
      ext a b
      dsimp [f, V]
      ring
    rw [hsub, det_add_vecMulVec]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  refine ⟨f δ₀, ?_, ?_, fun i j ↦ hdist (i, j)⟩
  · intro k hk1 hkr rows cols hrows hcols
    rcases Nat.lt_or_eq_of_le hkr with hlt | rfl
    · exact hsmall ⟨⟨k, hlt⟩, ⟨rows, hrows⟩, ⟨cols, hcols⟩⟩ hk1
    · rw [hdet_bump rows cols, hB_van (Nat.lt_succ_self r) hrows hcols, zero_add]
      have hsum_eq : ∑ a : Fin (r + 1), M ^ (rows a).val *
            ((B.submatrix rows cols).updateRow a (fun b ↦ M ^ (cols b).val)).det =
          ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            (-1 : ℝ) ^ (a.val + b.val) * M ^ ((rows a).val + (cols b).val) *
              ((B.submatrix rows cols).submatrix a.succAbove b.succAbove).det := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [det_updateRow_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by rw [pow_add]; ring
      rw [hsum_eq]
      have hsgn : (ε (r + 1) : ℝ) * sgn = (s_r : ℝ) := by
        simp only [sgn, Units.val_mul, Int.cast_mul]
        have hsq : ((ε (r + 1) : ℤ) : ℝ) * ((ε (r + 1) : ℤ) : ℝ) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        calc
          ((ε (r + 1) : ℤ) : ℝ) * (((s_r : ℤ) : ℝ) * ((ε (r + 1) : ℤ) : ℝ))
              = ((s_r : ℤ) : ℝ) * (((ε (r + 1) : ℤ) : ℝ) * ((ε (r + 1) : ℤ) : ℝ)) := by ring
          _ = ((s_r : ℤ) : ℝ) := by rw [hsq, mul_one]
      have hmul : (ε (r + 1) : ℝ) * (sgn * δ₀ *
            ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
              (-1 : ℝ) ^ (a.val + b.val) * M ^ ((rows a).val + (cols b).val) *
                ((B.submatrix rows cols).submatrix a.succAbove b.succAbove).det) =
          δ₀ * ((s_r : ℝ) * ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            (-1 : ℝ) ^ (a.val + b.val) * M ^ ((rows a).val + (cols b).val) *
              ((B.submatrix rows cols).submatrix a.succAbove b.succAbove).det) := by
        rw [← mul_assoc, ← mul_assoc, hsgn]
        ring
      rw [hmul]
      exact mul_pos hδ₀_pos (hM_base hrows hcols)
  · intro k hk rows cols hrows hcols
    rcases k with _ | k
    · omega
    · rw [hdet_bump rows cols, hB_van (by omega) hrows hcols, zero_add]
      have hzero : ∀ a : Fin (k + 1),
          ((B.submatrix rows cols).updateRow a (fun b ↦ M ^ (cols b).val)).det = 0 := by
        intro a
        rw [det_updateRow_eq_sum]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [submatrix_submatrix, hB_van (by omega) (hrows.comp (Fin.strictMono_succAbove a))
          (hcols.comp (Fin.strictMono_succAbove b)), mul_zero]
      simp [hzero]

private lemma exists_ssr_from_partial {m n : ℕ} {ε : ℕ → ℤˣ} :
    ∀ (d r : ℕ), r + d = min m n →
      ∀ B : Matrix (Fin m) (Fin n) ℝ,
        (∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
          StrictMono rows → StrictMono cols → 0 < (ε k : ℝ) * (B.submatrix rows cols).det) →
        B.HasVanishingMinorsAbove r →
        ∀ {δ : ℝ}, 0 < δ →
          ∃ C : Matrix (Fin m) (Fin n) ℝ,
            C.IsStrictlySignRegularWith ε ∧ ∀ i j, |C i j - B i j| < δ := by
  intro d
  induction d with
  | zero =>
    intro r hr B hB_pos _ δ hδ
    have hr_eq : r = min m n := by omega
    refine ⟨B, fun k hk rows cols hrows hcols ↦ ?_, fun i j ↦ by simpa using hδ⟩
    exact hB_pos hk (hr_eq ▸ card_le_min_of_strictMono' hrows hcols) hrows hcols
  | succ d ih =>
    intro r hr B hB_pos hB_van δ hδ
    obtain ⟨B₁, hB₁_pos, hB₁_van, hB₁_dist⟩ :=
      exists_rankOne_bump_strictSign hB_pos hB_van (half_pos hδ)
    obtain ⟨C, hC_ssr, hC_dist⟩ := ih (r + 1) (by omega) B₁ hB₁_pos hB₁_van (half_pos hδ)
    refine ⟨C, hC_ssr, fun i j ↦ ?_⟩
    calc
      |C i j - B i j| = |(C i j - B₁ i j) + (B₁ i j - B i j)| := by ring_nf
      _ ≤ |C i j - B₁ i j| + |B₁ i j - B i j| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hC_dist i j) (hB₁_dist i j)
      _ = δ := add_halves δ

/-- **Gantmacher–Krein density theorem**: every real sign-regular matrix with sign pattern `ε` can
be approximated arbitrarily closely entrywise by a strictly sign-regular matrix with the same sign
pattern `ε`. -/
theorem exists_isStrictlySignRegularWith_abs_sub_lt {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularWith ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsStrictlySignRegularWith ε ∧ ∀ i j, |B i j - A i j| < δ := by
  obtain ⟨r, hr_le, hA_van, hA_nz⟩ := exists_max_minor_order A
  let f : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ gaussKernel m t * A * gaussKernel n t
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds A) := by
    have hcont : Continuous fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        p.1 * A * p.2 :=
      (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
    have hlim := (hcont.tendsto (1, 1)).comp
      ((tendsto_gaussKernel_atTop m).prodMk_nhds (tendsto_gaussKernel_atTop n))
    have hlim' : Filter.Tendsto f Filter.atTop
        (nhds ((1 : Matrix (Fin m) (Fin m) ℝ) * A * (1 : Matrix (Fin n) (Fin n) ℝ))) := hlim
    simpa using hlim'
  have hev_dist : ∀ p : Fin m × Fin n, ∀ᶠ t in Filter.atTop, |f t p.1 p.2 - A p.1 p.2| < δ / 2 := by
    intro ⟨i, j⟩
    have hcont : Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦ |X i j - A i j| :=
      ((continuous_apply_apply i j).sub continuous_const).abs
    exact (hcont.continuousAt.tendsto.comp hf_tend).eventually
      (eventually_lt_nhds (by simpa using half_pos hδ))
  have hev_all : ∀ᶠ t : ℝ in Filter.atTop,
      0 < t ∧ ∀ p : Fin m × Fin n, |f t p.1 p.2 - A p.1 p.2| < δ / 2 :=
    (Filter.eventually_gt_atTop 0).and (Filter.eventually_all.mpr hev_dist)
  obtain ⟨t, ht, hdist⟩ := hev_all.exists
  obtain ⟨hA₁_pos, hA₁_van⟩ := gaussKernel_smoothing_props hA hA_van hA_nz ht
  obtain ⟨B, hB_ssr, hB_dist⟩ :=
    exists_ssr_from_partial (min m n - r) r (Nat.add_sub_of_le hr_le) (f t) hA₁_pos hA₁_van
      (half_pos hδ)
  refine ⟨B, hB_ssr, fun i j ↦ ?_⟩
  calc
    |B i j - A i j| = |(B i j - f t i j) + (f t i j - A i j)| := by ring_nf
    _ ≤ |B i j - f t i j| + |f t i j - A i j| := abs_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hB_dist i j) (hdist (i, j))
    _ = δ := add_halves δ

/-- **Gantmacher–Krein density theorem (sequential form)**: every real sign-regular matrix with sign
pattern `ε` is the limit of a sequence of strictly sign-regular matrices with the same sign pattern
`ε`. -/
theorem exists_tendsto_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularWith ε) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ k, (B k).IsStrictlySignRegularWith ε) ∧ Filter.Tendsto B Filter.atTop (nhds A) := by
  have hstep : ∀ k : ℕ, ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsStrictlySignRegularWith ε ∧ ∀ i j, |B i j - A i j| < 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_isStrictlySignRegularWith_abs_sub_lt hA (by positivity)
  choose B hB_ssr hB_dist using hstep
  refine ⟨B, hB_ssr, tendsto_matrix_of_entrywise fun i j ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact (hB_dist k i j).trans (hle.trans_lt hN)

/-- The set of real `m × n` matrices sign-regular with pattern `ε` is closed. -/
theorem isClosed_isSignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) :
    IsClosed {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      ⋂ (k : {k : ℕ // 1 ≤ k}) (rows : {rows : Fin k.val → Fin m // StrictMono rows})
        (cols : {cols : Fin k.val → Fin n // StrictMono cols}),
        (fun A : Matrix (Fin m) (Fin n) ℝ ↦ (ε k.val : ℝ) * (A.submatrix rows.val cols.val).det) ⁻¹'
          Set.Ici 0 := by
    ext A
    simp only [Set.mem_ofPred_eq, isSignRegularWith_def, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ici, Subtype.forall]
    exact ⟨fun h k hk rows hrows cols hcols ↦ h hk hrows hcols,
      fun h k hk rows cols hrows hcols ↦ h k hk rows hrows cols hcols⟩
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun rows ↦ isClosed_iInter fun cols ↦ ?_
  refine isClosed_Ici.preimage ?_
  exact continuous_const.mul (Continuous.matrix_det
      (continuous_id.matrix_submatrix rows.val cols.val))

/-- The closure of the set of strictly sign-regular matrices with pattern `ε` equals the set of
sign-regular matrices with pattern `ε`. -/
theorem closure_isStrictlySignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) :
    closure {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularWith ε} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine (isClosed_isSignRegularWith m n ε).closure_subset_iff.mpr fun A hA ↦ ?_
    exact hA.isSignRegularWith
  · intro A hA
    obtain ⟨B, hB_ssr, hB_tend⟩ := exists_tendsto_isStrictlySignRegularWith hA
    exact mem_closure_of_tendsto hB_tend (Filter.Eventually.of_forall hB_ssr)

/-- **Gantmacher–Krein density theorem (topological form)**: strictly sign-regular matrices with
sign pattern `ε` form a dense subset of all sign-regular matrices with sign pattern `ε`. -/
theorem dense_isStrictlySignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) :
    Dense {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} |
      B.val.IsStrictlySignRegularWith ε} := by
  rw [dense_iff_closure_eq]
  ext ⟨A, hA⟩
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have himg : Subtype.val ''
      {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} |
        B.val.IsStrictlySignRegularWith ε} =
      {B : Matrix (Fin m) (Fin n) ℝ | B.IsStrictlySignRegularWith ε} := by
    ext B
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.isSignRegularWith, h⟩⟩
  rw [himg, closure_isStrictlySignRegularWith]
  exact hA

/-- Pattern-free entrywise approximation corollary of the Gantmacher–Krein density theorem. -/
theorem exists_isStrictlySignRegular_abs_sub_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSignRegular) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ, B.IsStrictlySignRegular ∧ ∀ i j, |B i j - A i j| < δ := by
  obtain ⟨ε, hε⟩ := hA
  obtain ⟨B, hB, hdist⟩ := exists_isStrictlySignRegularWith_abs_sub_lt hε hδ
  exact ⟨B, hB.isStrictlySignRegular, hdist⟩

/-- Pattern-free sequential approximation corollary of the Gantmacher–Krein density theorem. -/
theorem exists_tendsto_isStrictlySignRegular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSignRegular) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ k, (B k).IsStrictlySignRegular) ∧ Filter.Tendsto B Filter.atTop (nhds A) := by
  obtain ⟨ε, hε⟩ := hA
  obtain ⟨B, hB, htend⟩ := exists_tendsto_isStrictlySignRegularWith hε
  exact ⟨B, fun k ↦ (hB k).isStrictlySignRegular, htend⟩

end GantmacherKrein

/-! ### 3. Choudhury–Yadav line insertion theorem for strictly sign-regular matrices -/

section LineInsertion

private lemma snoc_castSucc_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) (i : Fin m) (j : Fin n) :
    Fin.snoc (α := fun _ ↦ Fin n → R) A v i.castSucc j = A i j :=
  congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin n → R) v A i) j

private lemma snoc_last_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) (j : Fin n) :
    Fin.snoc (α := fun _ ↦ Fin n → R) A v (Fin.last m) j = v j :=
  congrFun (Fin.snoc_last (α := fun _ ↦ Fin n → R) v A) j

private lemma cons_zero_apply {m n : ℕ} {R : Type*} (v : Fin n → R)
    (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    Fin.cons (α := fun _ ↦ Fin n → R) v A 0 j = v j :=
  congrFun (Fin.cons_zero (α := fun _ ↦ Fin n → R) v A) j

private lemma cons_succ_apply {m n : ℕ} {R : Type*} (v : Fin n → R)
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    Fin.cons (α := fun _ ↦ Fin n → R) v A i.succ j = A i j :=
  congrFun (Fin.cons_succ (α := fun _ ↦ Fin n → R) v A i) j

private lemma det_snoc_add {k : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin k) (Fin (k + 1)) R)
    (v₁ v₂ : Fin (k + 1) → R) :
    (Matrix.of (Fin.snoc M (v₁ + v₂))).det =
      (Matrix.of (Fin.snoc M v₁)).det + (Matrix.of (Fin.snoc M v₂)).det := by
  have h1 : Matrix.of (Fin.snoc M (v₁ + v₂)) =
      (Matrix.of (Fin.snoc M v₁)).updateRow (Fin.last k) (v₁ + v₂) := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [snoc_last_apply]
    · simp [Fin.castSucc_ne_last i', snoc_castSucc_apply]
  have h2 : (Matrix.of (Fin.snoc M v₁)).updateRow (Fin.last k) v₁ = Matrix.of (Fin.snoc M v₁) := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [snoc_last_apply]
    · simp [Fin.castSucc_ne_last i']
  have h3 : (Matrix.of (Fin.snoc M v₁)).updateRow (Fin.last k) v₂ = Matrix.of (Fin.snoc M v₂) := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [snoc_last_apply]
    · simp [Fin.castSucc_ne_last i', snoc_castSucc_apply]
  rw [h1, det_updateRow_add, h2, h3]

private lemma det_snoc_smul {k : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin k) (Fin (k + 1)) R)
    (c : R) (v : Fin (k + 1) → R) :
    (Matrix.of (Fin.snoc M (c • v))).det = c * (Matrix.of (Fin.snoc M v)).det := by
  have h1 : Matrix.of (Fin.snoc M (c • v)) =
      (Matrix.of (Fin.snoc M v)).updateRow (Fin.last k) (c • v) := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [snoc_last_apply]
    · simp [Fin.castSucc_ne_last i', snoc_castSucc_apply]
  have h2 : (Matrix.of (Fin.snoc M v)).updateRow (Fin.last k) v = Matrix.of (Fin.snoc M v) := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [snoc_last_apply]
    · simp [Fin.castSucc_ne_last i']
  rw [h1, det_updateRow_smul, h2]

private lemma det_snoc_eq_zero_of_mem {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin k) (Fin (k + 1)) R) (i₀ : Fin k) :
    (Matrix.of (Fin.snoc M (M i₀))).det = 0 := by
  refine det_zero_of_row_eq (Fin.castSucc_ne_last i₀) ?_
  ext j
  simp [snoc_castSucc_apply, snoc_last_apply]

private lemma card_fin_gt_eq {m : ℕ} (r₀ : Fin m) :
    (Finset.univ.filter (fun s : Fin m ↦ r₀ < s)).card = m - 1 - r₀.val := by
  have hbij : (Finset.univ.filter (fun s : Fin m ↦ r₀ < s)).card =
      (Finset.univ : Finset (Fin (m - 1 - r₀.val))).card := by
    refine Finset.card_bij (fun s hs ↦ ⟨s.val - r₀.val - 1, by
        have hlt : r₀ < s := (Finset.mem_filter.mp hs).2
        have : r₀.val < s.val := hlt
        omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' : r₀.val < a.val := (Finset.mem_filter.mp ha).2
      have hb' : r₀.val < b.val := (Finset.mem_filter.mp hb).2
      have hval : a.val - r₀.val - 1 = b.val - r₀.val - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro y _
      refine ⟨⟨r₀.val + 1 + y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change r₀.val < r₀.val + 1 + y.val; omega
      · ext; simp; omega
  simpa using hbij

private lemma det_snoc_submatrix_eq_sorted {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {rows' : Fin k → Fin m} (hrows' : StrictMono rows') (cols : Fin (k + 1) → Fin n)
    (r₀ : Fin m) (hr₀_not : r₀ ∉ Set.range rows')
    (hr₀_top : ∀ s : Fin m, r₀ < s → s ∈ Set.range rows') :
    ∃ rowsPlus : Fin (k + 1) → Fin m, StrictMono rowsPlus ∧
      (-1 : ℝ) ^ (m - 1 - r₀.val) *
          (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).det =
        (A.submatrix rowsPlus cols).det := by
  classical
  let S : Finset (Fin m) := insert r₀ (Finset.univ.image rows')
  have hr₀_not_img : r₀ ∉ Finset.univ.image rows' := by
    simpa using hr₀_not
  have hS_card : S.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hr₀_not_img,
      Finset.card_image_of_injective _ hrows'.injective, Finset.card_univ, Fintype.card_fin]
  let rowsPlus : Fin (k + 1) → Fin m := S.orderEmbOfFin hS_card
  have hrowsPlus_mono : StrictMono rowsPlus := (S.orderEmbOfFin hS_card).strictMono
  have hr₀_mem_S : r₀ ∈ S := Finset.mem_insert_self r₀ _
  have hr₀_range : r₀ ∈ Set.range rowsPlus := by
    simpa [rowsPlus, Finset.range_orderEmbOfFin] using hr₀_mem_S
  obtain ⟨p, hp⟩ := hr₀_range
  have hcomp : rowsPlus ∘ p.succAbove = rows' := by
    refine (hrowsPlus_mono.comp p.strictMono_succAbove).eq_of_range_eq hrows' ?_
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      have hx_ne : p.succAbove x ≠ p := Fin.succAbove_ne p x
      have hs_mem : rowsPlus (p.succAbove x) ∈ S := by
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (s := S) (h := hS_card)]
        exact ⟨p.succAbove x, rfl⟩
      have hs_ne : rowsPlus (p.succAbove x) ≠ r₀ := by
        rw [← hp]
        exact hrowsPlus_mono.injective.ne hx_ne
      rcases Finset.mem_insert.mp hs_mem with h | h
      · exact absurd h hs_ne
      · simpa using h
    · rintro ⟨y, rfl⟩
      have hy_mem : rows' y ∈ S := Finset.mem_insert_of_mem (by simp)
      have hy_range : rows' y ∈ Set.range rowsPlus := by
        simpa [rowsPlus, Finset.range_orderEmbOfFin] using hy_mem
      obtain ⟨z, hz⟩ := hy_range
      have hz_ne : z ≠ p := by
        intro hzp
        apply hr₀_not
        refine ⟨y, ?_⟩
        rw [← hz, hzp, hp]
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hz_ne
      exact ⟨x, hz⟩
  have hgap_count : k - p.val = m - 1 - r₀.val := by
    have hbij : (Finset.univ.filter (fun x : Fin (k + 1) ↦ p < x)).card =
        (Finset.univ.filter (fun s : Fin m ↦ r₀ < s)).card := by
      refine Finset.card_bij (fun x _ ↦ rowsPlus x) ?_ ?_ ?_
      · intro x hx
        have hx' : p < x := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hp]
        exact hrowsPlus_mono hx'
      · intro x _ y _ hxy
        exact hrowsPlus_mono.injective hxy
      · intro s hs
        have hs' : r₀ < s := (Finset.mem_filter.mp hs).2
        have hs_range : s ∈ Set.range rows' := hr₀_top s hs'
        have hs_S : s ∈ S := Finset.mem_insert_of_mem (by simpa using hs_range)
        have hs_plus : s ∈ Set.range rowsPlus := by
          simpa [rowsPlus, Finset.range_orderEmbOfFin] using hs_S
        obtain ⟨x, hx⟩ := hs_plus
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx⟩
        exact hrowsPlus_mono.lt_iff_lt.mp (by rw [hp, hx]; exact hs')
    rw [card_fin_gt_eq p, card_fin_gt_eq r₀] at hbij
    omega
  refine ⟨rowsPlus, hrowsPlus_mono, ?_⟩
  rw [det_succ_row (A.submatrix rowsPlus cols) p,
    det_succ_row (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))) (Fin.last k),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry1 : (A.submatrix rowsPlus cols) p j = A r₀ (cols j) := by simp [hp]
  have hentry2 : (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))) (Fin.last k) j =
      A r₀ (cols j) := snoc_last_apply (A.submatrix rows' cols) (A r₀ ∘ cols) j
  have hsub1 : (A.submatrix rowsPlus cols).submatrix p.succAbove j.succAbove =
      A.submatrix rows' (cols ∘ j.succAbove) := by
    rw [submatrix_submatrix, hcomp]
  have hsub2 : (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).submatrix
      (Fin.last k).succAbove j.succAbove = A.submatrix rows' (cols ∘ j.succAbove) := by
    ext a b
    simp only [submatrix_apply, Fin.succAbove_last, of_apply, Function.comp_apply]
    exact snoc_castSucc_apply (A.submatrix rows' cols) (A r₀ ∘ cols) a (j.succAbove b)
  have hsign : (-1 : ℝ) ^ (m - 1 - r₀.val) * (-1 : ℝ) ^ ((Fin.last k).val + j.val) =
      (-1 : ℝ) ^ (p.val + j.val) := by
    have hpk : m - 1 - r₀.val + (k + j.val) = p.val + j.val + 2 * (k - p.val) := by
      have hp_le : p.val ≤ k := Nat.le_of_lt_succ p.isLt
      omega
    rw [Fin.val_last, ← pow_add, hpk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hentry1, hentry2, hsub1, hsub2]
  calc
    (-1 : ℝ) ^ (m - 1 - r₀.val) *
        ((-1 : ℝ) ^ ((Fin.last k).val + j.val) * A r₀ (cols j) *
          (A.submatrix rows' (cols ∘ j.succAbove)).det)
        = ((-1 : ℝ) ^ (m - 1 - r₀.val) * (-1 : ℝ) ^ ((Fin.last k).val + j.val)) *
            A r₀ (cols j) * (A.submatrix rows' (cols ∘ j.succAbove)).det := by ring
    _ = (-1 : ℝ) ^ (p.val + j.val) * A r₀ (cols j) *
          (A.submatrix rows' (cols ∘ j.succAbove)).det := by rw [hsign]

private lemma exists_snoc_exp_dom_pos {m' n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin (m' + 1)) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ u₀ : Fin n → ℝ,
      ∀ (cols : Fin (m' + 2) → Fin n), StrictMono cols →
        0 < (σ : ℝ) * (Matrix.of (Fin.snoc (A.submatrix id cols) (u₀ ∘ cols))).det := by
  let m := m' + 1
  let ColIdx := {cols : Fin (m + 1) → Fin n // StrictMono cols}
  obtain ⟨M, _, hM⟩ := exists_forall_ge_one (fun cols : ColIdx ↦ fun M : ℝ ↦
      0 < (ε m : ℝ) * (Matrix.of (Fin.snoc (A.submatrix id cols.val)
        ((fun j : Fin n ↦ M ^ j.val) ∘ cols.val))).det) fun ⟨cols, hcols⟩ ↦ by
    let E : Fin (m + 1) → ℕ := fun b ↦ (cols b).val
    let c : Fin (m + 1) → ℝ := fun b ↦
      (ε m : ℝ) * ((-1 : ℝ) ^ (m + b.val) * (A.submatrix id (cols ∘ b.succAbove)).det)
    have hc_last : 0 < c (Fin.last m) := by
      have hpow : (-1 : ℝ) ^ (m + (Fin.last m).val) = 1 := by simp [← two_mul, pow_mul]
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le m')
      simpa [c, hpow, Fin.succAbove_last] using
        hA hm1 strictMono_id (hcols.comp Fin.strictMono_castSucc)
    have hE : ∀ b ≠ Fin.last m, E b < E (Fin.last m) := fun b hb ↦
      hcols (lt_of_le_of_ne (Fin.le_last b) hb)
    obtain ⟨M₀, hM₀, hsum⟩ := exists_pow_sum_pos_of_pos_top E c (Fin.last m) hc_last hE
    refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
    rw [det_succ_row _ (Fin.last m), Finset.mul_sum]
    have hre : ∑ b : Fin (m + 1), (ε m : ℝ) *
          ((-1 : ℝ) ^ ((Fin.last m).val + b.val) *
            (Matrix.of (Fin.snoc (A.submatrix id cols)
              ((fun j : Fin n ↦ M ^ j.val) ∘ cols))) (Fin.last m) b *
            ((Matrix.of (Fin.snoc (A.submatrix id cols)
              ((fun j : Fin n ↦ M ^ j.val) ∘ cols))).submatrix
              (Fin.last m).succAbove b.succAbove).det) =
        ∑ b : Fin (m + 1), c b * M ^ E b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsub : (Matrix.of (Fin.snoc (A.submatrix id cols)
          ((fun j : Fin n ↦ M ^ j.val) ∘ cols))).submatrix
          (Fin.last m).succAbove b.succAbove = A.submatrix id (cols ∘ b.succAbove) := by
        ext x y
        simp only [submatrix_apply, Fin.succAbove_last, of_apply, id_eq, Function.comp_apply]
        exact snoc_castSucc_apply (A.submatrix id cols) ((fun j ↦ M ^ j.val) ∘ cols) x
          (b.succAbove y)
      have hlast : (Matrix.of (Fin.snoc (A.submatrix id cols)
          ((fun j : Fin n ↦ M ^ j.val) ∘ cols))) (Fin.last m) b = M ^ (cols b).val := by
        rw [of_apply, snoc_last_apply, Function.comp_apply]
      simp only [c, E, hsub, hlast, Fin.val_last]
      ring
    rw [hre]
    exact hsum M hM
  refine ⟨((ε m * σ : ℤˣ) : ℝ) • (fun j : Fin n ↦ M ^ j.val), fun cols hcols ↦ ?_⟩
  have hcomp : (((ε m * σ : ℤˣ) : ℝ) • (fun j : Fin n ↦ M ^ j.val)) ∘ cols =
      ((ε m * σ : ℤˣ) : ℝ) • ((fun j : Fin n ↦ M ^ j.val) ∘ cols) := rfl
  rw [hcomp, det_snoc_smul]
  have hsq : (σ : ℝ) * ((ε m * σ : ℤˣ) : ℝ) = (ε m : ℝ) := by
    have h1 : (σ : ℝ) * (σ : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    calc
      (σ : ℝ) * ((ε m * σ : ℤˣ) : ℝ) = ((ε m : ℤ) : ℝ) * ((σ : ℝ) * (σ : ℝ)) := by
        simp only [Units.val_mul, Int.cast_mul]; ring
      _ = (ε m : ℝ) := by rw [h1, mul_one]
  rw [← mul_assoc, hsq]
  exact hM ⟨cols, hcols⟩ M le_rfl

private lemma exists_snoc_extend_rows {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ)
    {u₀ : Fin n → ℝ}
    (hu₀ : ∀ (cols : Fin (m + 1) → Fin n), StrictMono cols →
      0 < (σ : ℝ) * (Matrix.of (Fin.snoc (A.submatrix id cols) (u₀ ∘ cols))).det) :
    ∀ t : ℕ, t ≤ m → ∃ v : Fin n → ℝ,
      (∀ (cols : Fin (m + 1) → Fin n), StrictMono cols →
        0 < (σ : ℝ) * (Matrix.of (Fin.snoc (A.submatrix id cols) (v ∘ cols))).det) ∧
      (∀ ⦃k' : ℕ⦄, k' + 1 ≤ m → ∀ ⦃rows' : Fin k' → Fin m⦄ ⦃cols : Fin (k' + 1) → Fin n⦄,
        StrictMono rows' → StrictMono cols →
        (∀ s : Fin m, t ≤ s.val → s ∈ Set.range rows') →
        0 < (ε (k' + 1) : ℝ) *
          (Matrix.of (Fin.snoc (A.submatrix rows' cols) (v ∘ cols))).det) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨u₀, hu₀, fun k' hk' rows' cols hrows' _ hfull ↦ ?_⟩
    exfalso
    have hlt : (Finset.univ.image rows').card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_image_of_injective _ hrows'.injective, Finset.card_univ,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨s, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact hs.2 (by simpa using hfull s (Nat.zero_le _))
  | succ t ih =>
    intro ht
    obtain ⟨v, hv_top, hv_prev⟩ := ih (Nat.le_of_succ_le ht)
    let r₀ : Fin m := ⟨t, ht⟩
    let StepIdx := Σ k' : Fin m,
      {rows' : Fin k'.val → Fin m // StrictMono rows' ∧ r₀ ∉ Set.range rows' ∧
        ∀ s : Fin m, t + 1 ≤ s.val → s ∈ Set.range rows'} ×
      {cols : Fin (k'.val + 1) → Fin n // StrictMono cols}
    obtain ⟨C, _, hC_ge⟩ := exists_forall_ge_one (fun idx : StepIdx ↦ fun C : ℝ ↦
        0 < (ε (idx.1.val + 1) : ℝ) *
          ((Matrix.of (Fin.snoc (A.submatrix idx.2.1.val idx.2.2.val) (v ∘ idx.2.2.val))).det +
            C * ((-1 : ℝ) ^ (m - 1 - t) *
              (Matrix.of (Fin.snoc (A.submatrix idx.2.1.val idx.2.2.val)
                (A r₀ ∘ idx.2.2.val))).det))) fun idx ↦ by
      rcases idx with ⟨k', ⟨rows', hrows', hr₀_not, hr₀_top⟩, ⟨cols, hcols⟩⟩
      obtain ⟨rowsPlus, hrowsPlus, hdet_eq⟩ := det_snoc_submatrix_eq_sorted A hrows' cols
        r₀ hr₀_not (fun s hs ↦ hr₀_top s hs)
      have hstep_pos : 0 < (ε (k'.val + 1) : ℝ) * ((-1 : ℝ) ^ (m - 1 - t) *
          (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).det) := by
        change 0 < (ε (k'.val + 1) : ℝ) * ((-1 : ℝ) ^ (m - 1 - r₀.val) *
          (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).det)
        rw [hdet_eq]
        exact hA (Nat.succ_pos k'.val) hrowsPlus hcols
      let a := (ε (k'.val + 1) : ℝ) *
        (Matrix.of (Fin.snoc (A.submatrix rows' cols) (v ∘ cols))).det
      let b := (ε (k'.val + 1) : ℝ) * ((-1 : ℝ) ^ (m - 1 - t) *
        (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).det)
      refine ⟨max 1 ((|a| + 1) / b), le_max_left _ _, fun C hC ↦ ?_⟩
      have hCb : |a| + 1 ≤ C * b := by
        have h := (div_le_iff₀ hstep_pos).mp ((le_max_right _ _).trans hC)
        linarith
      have ha : -|a| ≤ a := neg_abs_le a
      have hmul : (ε (k'.val + 1) : ℝ) *
            ((Matrix.of (Fin.snoc (A.submatrix rows' cols) (v ∘ cols))).det +
              C * ((-1 : ℝ) ^ (m - 1 - t) *
                (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).det)) =
          a + C * b := by simp only [a, b]; ring
      rw [hmul]
      linarith
    let v' : Fin n → ℝ := v + (C * (-1 : ℝ) ^ (m - 1 - t)) • A r₀
    refine ⟨v', ?_, ?_⟩
    · intro cols hcols
      have hcomp : v' ∘ cols = v ∘ cols + (C * (-1 : ℝ) ^ (m - 1 - t)) • (A r₀ ∘ cols) := rfl
      rw [hcomp, det_snoc_add, det_snoc_smul]
      have hzero : (Matrix.of (Fin.snoc (A.submatrix id cols) (A r₀ ∘ cols))).det = 0 := by
        have hrow : A r₀ ∘ cols = (A.submatrix id cols) r₀ := rfl
        rw [hrow]
        exact det_snoc_eq_zero_of_mem (A.submatrix id cols) r₀
      rw [hzero, mul_zero, add_zero]
      exact hv_top cols hcols
    · intro k' hk' rows' cols hrows' hcols hfull
      have hcomp : v' ∘ cols = v ∘ cols + (C * (-1 : ℝ) ^ (m - 1 - t)) • (A r₀ ∘ cols) := rfl
      rw [hcomp, det_snoc_add, det_snoc_smul]
      by_cases hr₀_mem : r₀ ∈ Set.range rows'
      · obtain ⟨i₀, hi₀⟩ := hr₀_mem
        have hrow : A r₀ ∘ cols = (A.submatrix rows' cols) i₀ := by ext j; simp [hi₀]
        rw [hrow, det_snoc_eq_zero_of_mem, mul_zero, add_zero]
        refine hv_prev hk' hrows' hcols fun s hs ↦ ?_
        rcases eq_or_lt_of_le hs with hst | hst
        · exact ⟨i₀, hi₀.trans (Fin.ext hst)⟩
        · exact hfull s hst
      · have hre : (Matrix.of (Fin.snoc (A.submatrix rows' cols) (v ∘ cols))).det +
              C * (-1 : ℝ) ^ (m - 1 - t) *
                (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).det =
            (Matrix.of (Fin.snoc (A.submatrix rows' cols) (v ∘ cols))).det +
              C * ((-1 : ℝ) ^ (m - 1 - t) *
                (Matrix.of (Fin.snoc (A.submatrix rows' cols) (A r₀ ∘ cols))).det) := by ring
        rw [hre]
        exact hC_ge ⟨⟨k', hk'⟩, ⟨rows', hrows', hr₀_mem, hfull⟩, ⟨cols, hcols⟩⟩ C le_rfl

/-- **Choudhury–Yadav line insertion theorem (bottom row)**: given a real strictly sign-regular
`m × n` matrix `A` with sign pattern `ε` and any sign `σ : ℤˣ`, there exists a row `v : Fin n → ℝ`
such that appending `v` at the bottom yields a strictly sign-regular `(m + 1) × n` matrix with sign
pattern `Function.update ε (m + 1) σ`. -/
theorem exists_snocRow_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ v : Fin n → ℝ,
      (Matrix.of (Fin.snoc A v)).IsStrictlySignRegularWith (Function.update ε (m + 1) σ) := by
  rcases m with _ | m'
  · refine ⟨fun _ ↦ (σ : ℝ), fun k hk rows cols hrows hcols ↦ ?_⟩
    have hkle : k ≤ 1 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
    have hk1 : k = 1 := by omega
    subst hk1
    have hrow0 : rows 0 = 0 := Fin.ext (by omega)
    simp only [Function.update_self, det_fin_one, submatrix_apply, hrow0, of_apply]
    change 0 < (σ : ℝ) * Fin.snoc (α := fun _ ↦ Fin n → ℝ) A (fun _ ↦ (σ : ℝ)) (Fin.last 0) (cols 0)
    rw [snoc_last_apply]
    simp
  · let m := m' + 1
    obtain ⟨u₀, hu₀⟩ := exists_snoc_exp_dom_pos hA σ
    obtain ⟨v, hv_top, hv_small⟩ := exists_snoc_extend_rows hA σ hu₀ m le_rfl
    refine ⟨v, fun k hk rows cols hrows hcols ↦ ?_⟩
    have hkle : k ≤ m + 1 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
    rcases eq_or_lt_of_le hkle with rfl | hlt
    · have hid : rows = id := by
        ext i
        have hlt_i : i.val ≤ (rows i).val := hrows.id_le i
        have hstep : ∀ d : ℕ, (hd : i.val + d ≤ m) →
            (rows i).val + d ≤ (rows ⟨i.val + d, by omega⟩).val := fun d ↦ by
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            have := ihd (by omega)
            have hlt' := hrows (show (⟨i.val + d, by omega⟩ : Fin (m + 1)) < ⟨i.val + (d +
                1), by omega⟩
              from Nat.lt_succ_self _)
            change (rows ⟨i.val + d, by omega⟩).val < (rows ⟨i.val + (d + 1), by omega⟩).val at hlt'
            omega
        have hle_last : (rows i).val + (m - i.val) ≤ (rows (Fin.last m)).val := by
          have h := hstep (m - i.val) (by omega)
          have hfin : (⟨i.val + (m - i.val), by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          rwa [hfin] at h
        have hlast_le : (rows (Fin.last m)).val ≤ m := Nat.le_of_lt_succ (rows (Fin.last m)).isLt
        change (rows i).val = i.val
        omega
      subst hid
      have hsub : (Matrix.of (Fin.snoc A v)).submatrix id cols =
          Matrix.of (Fin.snoc (A.submatrix id cols) (v ∘ cols)) := by
        ext a b
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · simp only [submatrix_apply, id_eq, of_apply]
          exact (snoc_last_apply A v (cols b)).trans
            (snoc_last_apply (A.submatrix id cols) (v ∘ cols) b).symm
        · simp only [submatrix_apply, id_eq, of_apply]
          exact (snoc_castSucc_apply A v a' (cols b)).trans
            (snoc_castSucc_apply (A.submatrix id cols) (v ∘ cols) a' b).symm
      rw [hsub, Function.update_self]
      exact hv_top cols hcols
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [Function.update_of_ne (by omega)]
      rcases k with _ | k'
      · omega
      · by_cases hlast : rows (Fin.last k') = Fin.last m
        · let rows' : Fin k' → Fin m := fun a ↦
            ⟨(rows a.castSucc).val, by
              have : rows a.castSucc < rows (Fin.last k') := hrows (Fin.castSucc_lt_last a)
              rw [hlast] at this
              exact this⟩
          have hrows' : StrictMono rows' := fun a b hab ↦
            hrows (Fin.castSucc_lt_castSucc_iff.mpr hab)
          have hsub : (Matrix.of (Fin.snoc A v)).submatrix rows cols =
              Matrix.of (Fin.snoc (A.submatrix rows' cols) (v ∘ cols)) := by
            ext a b
            refine Fin.lastCases ?_ (fun a' ↦ ?_) a
            · simp only [submatrix_apply, of_apply, hlast]
              exact (snoc_last_apply A v (cols b)).trans
                (snoc_last_apply (A.submatrix rows' cols) (v ∘ cols) b).symm
            · simp only [submatrix_apply, of_apply]
              have hcast : rows a'.castSucc = (rows' a').castSucc := Fin.ext rfl
              rw [hcast]
              exact (snoc_castSucc_apply A v (rows' a') (cols b)).trans
                (snoc_castSucc_apply (A.submatrix rows' cols) (v ∘ cols) a' b).symm
          rw [hsub]
          exact hv_small hkm hrows' hcols (fun s hs ↦ absurd hs (not_le_of_gt s.isLt))
        · have halt : ∀ a : Fin (k' + 1), (rows a).val < m := fun a ↦ by
            have hle : rows a ≤ rows (Fin.last k') := hrows.monotone (Fin.le_last a)
            have hlt' : (rows (Fin.last k')).val < m :=
              lt_of_le_of_ne (Nat.le_of_lt_succ (rows (Fin.last k')).isLt) (Fin.val_ne_of_ne hlast)
            exact lt_of_le_of_lt hle hlt'
          let rows' : Fin (k' + 1) → Fin m := fun a ↦ ⟨(rows a).val, halt a⟩
          have hrows' : StrictMono rows' := fun a b hab ↦ hrows hab
          have hsub : (Matrix.of (Fin.snoc A v)).submatrix rows cols =
              A.submatrix rows' cols := by
            ext a b
            have hcast : rows a = (rows' a).castSucc := Fin.ext rfl
            simp only [submatrix_apply, of_apply, hcast]
            exact snoc_castSucc_apply A v (rows' a) (cols b)
          rw [hsub]
          exact hA hk hrows' hcols

/-- **Choudhury–Yadav line insertion theorem (top row)**: given a real strictly sign-regular
`m × n` matrix `A` with sign pattern `ε` and any sign `σ : ℤˣ`, there exists a row `v : Fin n → ℝ`
such that prepending `v` at the top yields a strictly sign-regular `(m + 1) × n` matrix with sign
pattern `Function.update ε (m + 1) σ`. -/
theorem exists_consRow_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ v : Fin n → ℝ,
      (Matrix.of (Fin.cons v A)).IsStrictlySignRegularWith (Function.update ε (m + 1) σ) := by
  have hArev : (A.submatrix Fin.rev id).IsStrictlySignRegularWith (revSignPattern ε) := by
    rwa [isStrictlySignRegularWith_submatrix_rev_id_iff, revSignPattern_revSignPattern]
  let σ' : ℤˣ := (-1 : ℤˣ) ^ ((m + 1) / 2) * σ
  obtain ⟨v, hv⟩ := exists_snocRow_isStrictlySignRegularWith hArev σ'
  refine ⟨v, ?_⟩
  have hcons : Matrix.of (Fin.cons v A) =
      (Matrix.of (Fin.snoc (A.submatrix Fin.rev id) v)).submatrix Fin.rev id := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [of_apply, submatrix_apply, id_eq, Fin.rev_zero]
      exact (cons_zero_apply v A j).trans
        (snoc_last_apply (A.submatrix Fin.rev id) v j).symm
    · simp only [of_apply, submatrix_apply, id_eq, Fin.rev_succ]
      rw [cons_succ_apply v A i' j, snoc_castSucc_apply (A.submatrix Fin.rev id) v i'.rev j]
      simp
  rw [hcons, isStrictlySignRegularWith_submatrix_rev_id_iff]
  refine hv.congr_pattern fun k _ ↦ ?_
  by_cases hk : k = m + 1
  · subst hk
    simp [revSignPattern_apply, σ']
  · simp [Function.update_of_ne hk, revSignPattern_apply]

/-- **Choudhury–Yadav line insertion theorem (right column)**: given a real strictly sign-regular
`m × n` matrix `A` with sign pattern `ε` and any sign `σ : ℤˣ`, there exists a column
`v : Fin m → ℝ` such that appending `v` on the right yields a strictly sign-regular `m × (n + 1)`
matrix with sign pattern `Function.update ε (n + 1) σ`. -/
theorem exists_snocCol_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ v : Fin m → ℝ,
      (Matrix.of fun i ↦ Fin.snoc (A i) (v i)).IsStrictlySignRegularWith
        (Function.update ε (n + 1) σ) := by
  obtain ⟨v, hv⟩ := exists_snocRow_isStrictlySignRegularWith hA.transpose σ
  refine ⟨v, ?_⟩
  have htr : (Matrix.of fun i ↦ Fin.snoc (A i) (v i)) = (Matrix.of (Fin.snoc Aᵀ v))ᵀ := by
    ext i j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [of_apply, Fin.snoc_last, transpose_apply]
      exact (snoc_last_apply Aᵀ v i).symm
    · simp only [of_apply, Fin.snoc_castSucc, transpose_apply]
      exact (snoc_castSucc_apply Aᵀ v j' i).symm
  rw [htr]
  exact hv.transpose

/-- **Choudhury–Yadav line insertion theorem (left column)**: given a real strictly sign-regular
`m × n` matrix `A` with sign pattern `ε` and any sign `σ : ℤˣ`, there exists a column
`v : Fin m → ℝ` such that prepending `v` on the left yields a strictly sign-regular `m × (n + 1)`
matrix with sign pattern `Function.update ε (n + 1) σ`. -/
theorem exists_consCol_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ v : Fin m → ℝ,
      (Matrix.of fun i ↦ Fin.cons (v i) (A i)).IsStrictlySignRegularWith
        (Function.update ε (n + 1) σ) := by
  obtain ⟨v, hv⟩ := exists_consRow_isStrictlySignRegularWith hA.transpose σ
  refine ⟨v, ?_⟩
  have htr : (Matrix.of fun i ↦ Fin.cons (v i) (A i)) = (Matrix.of (Fin.cons v Aᵀ))ᵀ := by
    ext i j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [of_apply, Fin.cons_zero, transpose_apply]
      exact (cons_zero_apply v Aᵀ i).symm
    · simp only [of_apply, Fin.cons_succ, transpose_apply]
      exact (cons_succ_apply v Aᵀ j' i).symm
  rw [htr]
  exact hv.transpose

private lemma exists_addRows_isStrictlySignRegularWith {m₀ n₀ : ℕ} (p : ℕ) {ε : ℕ → ℤˣ}
    (A : Matrix (Fin m₀) (Fin n₀) ℝ) (hA : A.IsStrictlySignRegularWith ε) :
    ∃ B : Matrix (Fin (m₀ + p)) (Fin n₀) ℝ,
      B.IsStrictlySignRegularWith ε ∧ B.submatrix (Fin.castAdd p) id = A := by
  induction p with
  | zero =>
    refine ⟨A, hA, ?_⟩
    ext i j
    simp
  | succ p ih =>
    obtain ⟨B, hB_ssr, hB_sub⟩ := ih
    obtain ⟨v, hv⟩ := exists_snocRow_isStrictlySignRegularWith hB_ssr (ε (m₀ + p + 1))
    refine ⟨Matrix.of (Fin.snoc B v), ?_, ?_⟩
    · simpa [Function.update_eq_self] using hv
    · ext i j
      have hcast : Fin.castAdd (p + 1) i = (Fin.castAdd p i).castSucc := rfl
      simp only [submatrix_apply, id_eq, hcast, of_apply]
      rw [snoc_castSucc_apply]
      exact congrArg (fun M : Matrix (Fin m₀) (Fin n₀) ℝ ↦ M i j) hB_sub

private lemma exists_addCols_isStrictlySignRegularWith {m n₀ : ℕ} (q : ℕ) {ε : ℕ → ℤˣ}
    (A : Matrix (Fin m) (Fin n₀) ℝ) (hA : A.IsStrictlySignRegularWith ε) :
    ∃ B : Matrix (Fin m) (Fin (n₀ + q)) ℝ,
      B.IsStrictlySignRegularWith ε ∧ B.submatrix id (Fin.castAdd q) = A := by
  induction q with
  | zero =>
    refine ⟨A, hA, ?_⟩
    ext i j
    simp
  | succ q ih =>
    obtain ⟨B, hB_ssr, hB_sub⟩ := ih
    obtain ⟨v, hv⟩ := exists_snocCol_isStrictlySignRegularWith hB_ssr (ε (n₀ + q + 1))
    refine ⟨Matrix.of fun i ↦ Fin.snoc (B i) (v i), ?_, ?_⟩
    · simpa [Function.update_eq_self] using hv
    · ext i j
      have hcast : Fin.castAdd (q + 1) j = (Fin.castAdd q j).castSucc := rfl
      simp only [submatrix_apply, id_eq, hcast, of_apply, Fin.snoc_castSucc]
      exact congrArg (fun M : Matrix (Fin m) (Fin n₀) ℝ ↦ M i j) hB_sub

/-- **Choudhury–Yadav embedding theorem (rectangular form)**: any real strictly sign-regular
`m₀ × n₀` matrix `A` with sign pattern `ε` embeds as the leading `m₀ × n₀` submatrix of an
`m × n` strictly sign-regular matrix `B` with any prescribed sign pattern `ε'` agreeing with `ε` on
`1 ≤ k ≤ min m₀ n₀`. -/
theorem exists_submatrix_isStrictlySignRegularWith_of_le_rect {m₀ n₀ m n : ℕ} (hm : m₀ ≤ m)
    (hn : n₀ ≤ n) {ε ε' : ℕ → ℤˣ} {A : Matrix (Fin m₀) (Fin n₀) ℝ}
    (hA : A.IsStrictlySignRegularWith ε)
    (hε : ∀ k, 1 ≤ k → k ≤ min m₀ n₀ → ε' k = ε k) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsStrictlySignRegularWith ε' ∧ B.submatrix (Fin.castLE hm) (Fin.castLE hn) = A := by
  have hA' : A.IsStrictlySignRegularWith ε' := fun k hk rows cols hrows hcols ↦ by
    rw [hε k hk (card_le_min_of_strictMono' hrows hcols)]
    exact hA hk hrows hcols
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hn
  subst hp hq
  obtain ⟨B₁, hB₁_ssr, hB₁_sub⟩ := exists_addRows_isStrictlySignRegularWith p A hA'
  obtain ⟨B₂, hB₂_ssr, hB₂_sub⟩ := exists_addCols_isStrictlySignRegularWith q B₁ hB₁_ssr
  refine ⟨B₂, hB₂_ssr, ?_⟩
  ext i j
  have hi : Fin.castLE hm i = Fin.castAdd p i := Fin.ext rfl
  have hj : Fin.castLE hn j = Fin.castAdd q j := Fin.ext rfl
  simp only [submatrix_apply, hi, hj]
  have h1 := congrArg (fun M : Matrix (Fin (m₀ + p)) (Fin n₀) ℝ ↦ M (Fin.castAdd p i) j) hB₂_sub
  have h2 := congrArg (fun M : Matrix (Fin m₀) (Fin n₀) ℝ ↦ M i j) hB₁_sub
  simpa using h1.trans h2

/-- **Choudhury–Yadav embedding theorem**: any real strictly sign-regular `d × d` matrix `A` with
sign pattern `ε` embeds as the leading `d × d` submatrix of an `m × n` (`d ≤ m`, `d ≤ n`)
strictly sign-regular matrix `B` with any prescribed sign pattern `ε'` agreeing with `ε` on
`1 ≤ k ≤ d`. -/
theorem exists_submatrix_isStrictlySignRegularWith_of_le {d m n : ℕ} (hm : d ≤ m) (hn : d ≤ n)
    {ε ε' : ℕ → ℤˣ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε : ∀ k, 1 ≤ k → k ≤ d → ε' k = ε k) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsStrictlySignRegularWith ε' ∧ B.submatrix (Fin.castLE hm) (Fin.castLE hn) = A :=
  exists_submatrix_isStrictlySignRegularWith_of_le_rect hm hn hA (by simpa using hε)

end LineInsertion

/-! ### 4. Nontrivial density and line-insertion witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` density witness: the `2 × 2` identity matrix is not strictly sign-regular,
yet for every `δ > 0` there is a strictly sign-regular (totally positive) `2 × 2` matrix within `δ`
entrywise of `1`. -/
theorem exists_isStrictlySignRegularWith_abs_sub_lt_one_finTwo {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsStrictlySignRegularWith 1 ∧
      ∀ i j : Fin 2, |B i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < δ :=
  exists_isStrictlySignRegularWith_abs_sub_lt
    ((isSignRegularWith_one_iff_isTotallyNonnegRect _).mpr IsTotallyNonneg.one) hδ

/-- Nontrivial line-insertion witness from `2 × 2` to `2 × 3`: the `2 × 2` alternating strictly
sign-regular matrix extends by appending a column on the right while preserving the `(1, -1)` sign
pattern. -/
theorem exists_snocCol_isStrictlySignRegularWith_finTwo_finThree :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) ∧
      (Matrix.of fun i ↦ Fin.snoc (A i) (v i)).IsStrictlySignRegularWith
        (fun k ↦ (-1) ^ (k - 1)) := by
  obtain ⟨A, hA, _⟩ := exists_isStrictlySignRegularWith_alt_finTwo
  obtain ⟨v, hv⟩ := exists_snocCol_isStrictlySignRegularWith hA 1
  refine ⟨A, v, hA, hv.congr_pattern fun k _ ↦ ?_⟩
  rcases eq_or_ne k 3 with rfl | hne
  · decide
  · simp [Function.update_of_ne hne]

/-- Nontrivial embedding witness from `2 × 2` to `3 × 3`: the `2 × 2` alternating strictly
sign-regular matrix with pattern `(1, -1)` embeds as the leading `2 × 2` principal submatrix of a
`3 × 3` strictly sign-regular matrix with sign pattern `(1, -1, -1)`. -/
theorem exists_submatrix_isStrictlySignRegularWith_finTwo_finThree :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
      A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) ∧
      B.IsStrictlySignRegularWith (fun k ↦ if k ≤ 1 then 1 else -1) ∧
      B.submatrix (Fin.castLE (by decide)) (Fin.castLE (by decide)) = A := by
  obtain ⟨A, hA, _⟩ := exists_isStrictlySignRegularWith_alt_finTwo
  obtain ⟨B, hB, hsub⟩ :=
    exists_submatrix_isStrictlySignRegularWith_of_le (d := 2) (m := 3) (n := 3)
      (by decide) (by decide) hA (ε' := fun k ↦ if k ≤ 1 then 1 else -1) fun k hk1 hk2 ↦ by
        interval_cases k <;> decide
  exact ⟨A, B, hA, hB, hsub⟩

end Witnesses

end Matrix
