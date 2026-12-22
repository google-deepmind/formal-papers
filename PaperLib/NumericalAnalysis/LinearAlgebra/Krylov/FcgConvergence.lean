module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Kantorovich

/-!
# Flexible Conjugate Gradients and Notay Convergence Theory

For a finite real symmetric positive definite matrix $A \in M_{I \times I}(\mathbb{R})$, a general
(possibly nonlinear) preconditioner $\mathcal{P} : \ell^2(I, \mathbb{R}) \to \ell^2(I, \mathbb{R})$,
and a truncation window schedule $m : \mathbb{N} \to \mathbb{N}$, this module develops:

1. **Flexible Conjugate Gradient (FCG) recurrence and truncation schedule**:
   the cyclic window schedule `Matrix.fcgTruncWindow` and the FCG iterates `Matrix.fcgIterate`,
   residuals `Matrix.fcgResidual`, preconditioned directions `Matrix.fcgPrecondDir`, and
   $A$-reorthogonalized search directions `Matrix.fcgDir`.
2. **Unconditional orthogonality and energy descent (`m 0 = 0`, `m (k + 1) ≤ m k + 1`)**:
   local $A$-conjugacy $\langle p_j, A p_k \rangle = 0$ and residual orthogonality
   $\langle p_j, r_k \rangle = 0$ for $j \in [k - m_k, k)$, the inner-product identity
   $\langle p_i, r_i \rangle = \langle w_i, r_i \rangle$, direction energy bound
   $\|p_i\|_A \le \|w_i\|_A$, and monotone descent of $\|u_k - u_*\|_A$.
3. **Notay's (2000) FCG convergence theorem**:
   whenever $\|w_i - B^{-1} r_i\|_B \le \varepsilon_i \|B^{-1} r_i\|_B$ ($0 \le \varepsilon_i < 1$)
   for an SPD reference preconditioner $B > 0$, combining orthogonality with the perturbed
   Kantorovich inequality yields explicit energy-norm contraction bounds with
   $\kappa_2(B^{-1/2} A B^{-1/2})\gamma_{\mathrm{sharp}}(\varepsilon_i)$,
   $\kappa_2(B^{-1/2} A B^{-1/2})\gamma(\varepsilon_i)$, and
   $\kappa_2(B^{-1} A)\gamma(\varepsilon_i)$,
   including specialization to `Matrix.fcgTruncWindow`.
4. **Equivalence with standard Conjugate Gradients (`P = id`, `m k = k`)**:
   `Matrix.fcgIterate_id_eq_cgIterate`.
5. **Non-vacuity and window-nesting counterexample witnesses**:
   a nonlinear non-additive preconditioner witness on `Fin 2` and a `Fin 3` witness showing that
   dropping `m (k + 1) ≤ m k + 1` violates Notay's contraction bound.

## Main declarations

- `Matrix.fcgTruncWindow`, `Matrix.fcgTruncWindow_def`, `Matrix.fcgTruncWindow_zero`,
  `Matrix.fcgTruncWindow_le`, `Matrix.fcgTruncWindow_succ_le`, `Matrix.fcgTruncWindow_eq_self`.
- `Matrix.fcgIterate`, `Matrix.fcgResidual`, `Matrix.fcgPrecondDir`, `Matrix.fcgDir`,
  `Matrix.fcgIterate_def`, `Matrix.fcgResidual_def`, `Matrix.fcgPrecondDir_def`,
  `Matrix.fcgDir_def`, `Matrix.fcgIterate_zero`, `Matrix.fcgResidual_zero`,
  `Matrix.fcgResidual_eq`, `Matrix.fcgPrecondDir_eq`, `Matrix.fcgDir_eq`,
  `Matrix.fcgIterate_succ`, `Matrix.fcgResidual_succ`, `Matrix.fcgIterate_add_const`.
- `Matrix.fcgResidual_eq_sub`, `Matrix.fcgResidual_eq_mulVec_sub`,
  `Matrix.inner_fcgDir_toEuclideanLin_fcgDir_eq_zero`, `Matrix.inner_fcgDir_fcgResidual_eq_zero`,
  `Matrix.inner_fcgDir_fcgResidual_eq`, `Matrix.energyNorm_fcgDir_le`,
  `Matrix.sq_energyNorm_fcgIterate_sub_succ`, `Matrix.energyNorm_fcgIterate_sub_antitone`.
- `Matrix.fcg_energyNorm_sub_le`, `Matrix.fcg_energyNorm_sub_le_notay`,
  `Matrix.fcg_energyNorm_ratio_le_notay`, `Matrix.fcg_energyNorm_sub_le_l2CondNumber`,
  `Matrix.fcg_trunc_energyNorm_sub_le_notay`.
- `Matrix.fcgIterate_sub_mem_krylovSubspace`, `Matrix.fcgIterate_id_eq_cgIterate`.
- `Matrix.exists_fcg_nonlinear_convergence_fin_two`,
  `Matrix.exists_fcg_unconstrained_window_counterexample_fin_three`.

## References

* Alexander Rudikov, Vladimir Fanaskov, Ekaterina Muravleva, Yuri M. Laevsky, Ivan Oseledets,
  *Neural operators meet conjugate gradients: The FCG-NO method for efficient PDE solving*,
  arXiv:2402.05598 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix InnerProductSpace MatrixOrder

/-! ### 1. Cyclic Truncation Window Schedule and FCG Recurrence -/

section TruncWindow

/-- Cyclic FCG truncation window schedule `min i (max 1 (i % (mMax + 1)))`. -/
def fcgTruncWindow (mMax i : ℕ) : ℕ := min i (max 1 (i % (mMax + 1)))

/-- Definitional expansion of `Matrix.fcgTruncWindow`. -/
theorem fcgTruncWindow_def (mMax i : ℕ) :
    fcgTruncWindow mMax i = min i (max 1 (i % (mMax + 1))) := by rfl

/-- At `i = 0`, `fcgTruncWindow mMax 0 = 0`. -/
@[simp, grind =] theorem fcgTruncWindow_zero (mMax : ℕ) : fcgTruncWindow mMax 0 = 0 := by
  simp [fcgTruncWindow_def]

/-- `fcgTruncWindow mMax i ≤ i` for every `i : ℕ`. -/
theorem fcgTruncWindow_le (mMax i : ℕ) : fcgTruncWindow mMax i ≤ i :=
  min_le_left _ _

/-- Successor nesting property `fcgTruncWindow mMax (i + 1) ≤ fcgTruncWindow mMax i + 1`. -/
theorem fcgTruncWindow_succ_le (mMax i : ℕ) :
    fcgTruncWindow mMax (i + 1) ≤ fcgTruncWindow mMax i + 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using fcgTruncWindow_le mMax 1
  · rcases Nat.eq_zero_or_pos mMax with rfl | hm
    · simp only [fcgTruncWindow_def, zero_add, Nat.mod_one]
      omega
    · have hmod : (i + 1) % (mMax + 1) = (i % (mMax + 1) + 1) % (mMax + 1) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < mMax + 1)]
      have hcase : (i + 1) % (mMax + 1) = 0 ∨ (i + 1) % (mMax + 1) = i % (mMax + 1) + 1 := by
        rw [hmod]
        by_cases hlt : i % (mMax + 1) + 1 < mMax + 1
        · right; exact Nat.mod_eq_of_lt hlt
        · have hbn : i % (mMax + 1) < mMax + 1 := Nat.mod_lt i (Nat.succ_pos mMax)
          left
          have heq : i % (mMax + 1) + 1 = mMax + 1 := by omega
          rw [heq, Nat.mod_self]
      simp only [fcgTruncWindow_def]
      rcases hcase with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega

/-- For `i ≤ mMax`, `fcgTruncWindow mMax i = i`. -/
theorem fcgTruncWindow_eq_self {mMax i : ℕ} (hi : i ≤ mMax) :
    fcgTruncWindow mMax i = i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · rw [fcgTruncWindow_def, Nat.mod_eq_of_lt (by omega : i < mMax + 1)]
    omega

end TruncWindow

section FcgRecurrence

variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def fcgState (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ) :
    ℕ → EuclideanSpace ℝ I × EuclideanSpace ℝ I × (ℕ → EuclideanSpace ℝ I) ×
      (ℕ → EuclideanSpace ℝ I)
  | 0 => (u₀, b - A.toEuclideanLin u₀, fun _ ↦ 0, fun _ ↦ 0)
  | k + 1 =>
    let st := fcgState A P b u₀ m k
    let u := st.1
    let r := st.2.1
    let histP := st.2.2.1
    let histS := st.2.2.2
    let w := P r
    let p := w - ∑ j ∈ Finset.Ico (k - m k) k,
      (⟪w, histS j⟫_ℝ / ⟪histP j, histS j⟫_ℝ) • histP j
    let s := A.toEuclideanLin p
    let α := ⟪p, r⟫_ℝ / ⟪p, s⟫_ℝ
    let histP' := fun j ↦ if j = k then p else histP j
    let histS' := fun j ↦ if j = k then s else histS j
    (u + α • p, r - α • s, histP', histS')

/-- The `k`-th Flexible Conjugate Gradient iterate $u_k$ starting from `u₀`. -/
noncomputable def fcgIterate (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) : EuclideanSpace ℝ I :=
  (fcgState A P b u₀ m k).1

/-- The `k`-th Flexible Conjugate Gradient residual $r_k$. -/
noncomputable def fcgResidual (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) : EuclideanSpace ℝ I :=
  (fcgState A P b u₀ m k).2.1

/-- The `k`-th preconditioned FCG search direction $w_k = \mathcal{P}(r_k)$. -/
noncomputable def fcgPrecondDir (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) : EuclideanSpace ℝ I :=
  P (A.fcgResidual P b u₀ m k)

/-- The `k`-th $A$-reorthogonalized FCG search direction $p_k$. -/
noncomputable def fcgDir (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) : EuclideanSpace ℝ I :=
  (fcgState A P b u₀ m (k + 1)).2.2.1 k

private lemma fcgState_hist_stable (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ) :
    ∀ k j : ℕ, j < k →
      (fcgState A P b u₀ m k).2.2.1 j = A.fcgDir P b u₀ m j ∧
        (fcgState A P b u₀ m k).2.2.2 j = A.toEuclideanLin (A.fcgDir P b u₀ m j) := by
  intro k
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hk := ih j hlt
      refine ⟨?_, ?_⟩
      · simpa [fcgState, hlt.ne] using hk.1
      · simpa [fcgState, hlt.ne] using hk.2
    · refine ⟨by rfl, ?_⟩
      simp only [fcgDir, fcgState, ↓reduceIte]

/-- The `0`-th FCG iterate equals the initial guess `u₀`. -/
@[simp, grind =] theorem fcgIterate_zero (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ) :
    A.fcgIterate P b u₀ m 0 = u₀ := by rfl

/-- The `0`-th FCG residual equals `b - A.toEuclideanLin u₀`. -/
@[simp, grind =] theorem fcgResidual_zero (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ) :
    A.fcgResidual P b u₀ m 0 = b - A.toEuclideanLin u₀ := by rfl

/-- Definitional expansion of `Matrix.fcgPrecondDir`. -/
theorem fcgPrecondDir_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgPrecondDir P b u₀ m k = P (A.fcgResidual P b u₀ m k) := by rfl

/-- Definitional expansion of `Matrix.fcgDir` in terms of `fcgPrecondDir` and prior `fcgDir`s. -/
theorem fcgDir_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgDir P b u₀ m k =
      let w := A.fcgPrecondDir P b u₀ m k
      w - ∑ j ∈ Finset.Ico (k - m k) k,
        (⟪w, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ /
          ⟪A.fcgDir P b u₀ m j, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ) •
          A.fcgDir P b u₀ m j := by
  change (fcgState A P b u₀ m (k + 1)).2.2.1 k = _
  simp only [fcgState, ↓reduceIte, fcgPrecondDir, fcgResidual]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hp, hs⟩ := fcgState_hist_stable A P b u₀ m k j (Finset.mem_Ico.mp hj).2
  rw [hp, hs]

/-- Expanded FCG search direction formula $p_k$ directly in terms of $\mathcal{P}(r_k)$. -/
theorem fcgDir_eq (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgDir P b u₀ m k =
      P (A.fcgResidual P b u₀ m k) - ∑ j ∈ Finset.Ico (k - m k) k,
        (⟪P (A.fcgResidual P b u₀ m k), A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ /
          ⟪A.fcgDir P b u₀ m j, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ) •
          A.fcgDir P b u₀ m j :=
  fcgDir_def A P b u₀ m k

/-- Recursive step equation for `Matrix.fcgIterate`. -/
@[simp, grind =] theorem fcgIterate_succ (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgIterate P b u₀ m (k + 1) =
      A.fcgIterate P b u₀ m k +
        (⟪A.fcgDir P b u₀ m k, A.fcgResidual P b u₀ m k⟫_ℝ /
          ⟪A.fcgDir P b u₀ m k, A.toEuclideanLin (A.fcgDir P b u₀ m k)⟫_ℝ) •
          A.fcgDir P b u₀ m k := by
  have hsum : ∑ j ∈ Finset.Ico (k - m k) k,
      (⟪P (A.fcgResidual P b u₀ m k), (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ /
        ⟪(fcgState A P b u₀ m k).2.2.1 j, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ) •
        (fcgState A P b u₀ m k).2.2.1 j =
      ∑ j ∈ Finset.Ico (k - m k) k,
        (⟪P (A.fcgResidual P b u₀ m k), A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ /
          ⟪A.fcgDir P b u₀ m j, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ) •
          A.fcgDir P b u₀ m j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hpj, hsj⟩ := fcgState_hist_stable A P b u₀ m k j (Finset.mem_Ico.mp hj).2
    rw [hpj, hsj]
  have hdir : P (fcgState A P b u₀ m k).2.1 - ∑ j ∈ Finset.Ico (k - m k) k,
      (⟪P (fcgState A P b u₀ m k).2.1, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ /
        ⟪(fcgState A P b u₀ m k).2.2.1 j, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ) •
        (fcgState A P b u₀ m k).2.2.1 j = A.fcgDir P b u₀ m k := by
    change P (A.fcgResidual P b u₀ m k) - ∑ j ∈ Finset.Ico (k - m k) k,
      (⟪P (A.fcgResidual P b u₀ m k), (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ /
        ⟪(fcgState A P b u₀ m k).2.2.1 j, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ) •
        (fcgState A P b u₀ m k).2.2.1 j = _
    rw [hsum, ← fcgDir_eq]
  change (fcgState A P b u₀ m (k + 1)).1 = _
  simp only [fcgState]
  change A.fcgIterate P b u₀ m k + _ = _
  rw [hdir]; rfl

/-- Recursive step equation for `Matrix.fcgResidual`. -/
@[simp, grind =] theorem fcgResidual_succ (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgResidual P b u₀ m (k + 1) =
      A.fcgResidual P b u₀ m k -
        (⟪A.fcgDir P b u₀ m k, A.fcgResidual P b u₀ m k⟫_ℝ /
          ⟪A.fcgDir P b u₀ m k, A.toEuclideanLin (A.fcgDir P b u₀ m k)⟫_ℝ) •
          A.toEuclideanLin (A.fcgDir P b u₀ m k) := by
  have hsum : ∑ j ∈ Finset.Ico (k - m k) k,
      (⟪P (A.fcgResidual P b u₀ m k), (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ /
        ⟪(fcgState A P b u₀ m k).2.2.1 j, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ) •
        (fcgState A P b u₀ m k).2.2.1 j =
      ∑ j ∈ Finset.Ico (k - m k) k,
        (⟪P (A.fcgResidual P b u₀ m k), A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ /
          ⟪A.fcgDir P b u₀ m j, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ) •
          A.fcgDir P b u₀ m j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hpj, hsj⟩ := fcgState_hist_stable A P b u₀ m k j (Finset.mem_Ico.mp hj).2
    rw [hpj, hsj]
  have hdir : P (fcgState A P b u₀ m k).2.1 - ∑ j ∈ Finset.Ico (k - m k) k,
      (⟪P (fcgState A P b u₀ m k).2.1, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ /
        ⟪(fcgState A P b u₀ m k).2.2.1 j, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ) •
        (fcgState A P b u₀ m k).2.2.1 j = A.fcgDir P b u₀ m k := by
    change P (A.fcgResidual P b u₀ m k) - ∑ j ∈ Finset.Ico (k - m k) k,
      (⟪P (A.fcgResidual P b u₀ m k), (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ /
        ⟪(fcgState A P b u₀ m k).2.2.1 j, (fcgState A P b u₀ m k).2.2.2 j⟫_ℝ) •
        (fcgState A P b u₀ m k).2.2.1 j = _
    rw [hsum, ← fcgDir_eq]
  change (fcgState A P b u₀ m (k + 1)).2.1 = _
  simp only [fcgState]
  rw [hdir]; rfl

/-- Definitional piecewise characterization of `Matrix.fcgIterate`. -/
theorem fcgIterate_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgIterate P b u₀ m k = match k with
      | 0 => u₀
      | j + 1 =>
        let p := A.fcgDir P b u₀ m j
        let r := A.fcgResidual P b u₀ m j
        A.fcgIterate P b u₀ m j + (⟪p, r⟫_ℝ / ⟪p, A.toEuclideanLin p⟫_ℝ) • p := by
  cases k with
  | zero => exact fcgIterate_zero A P b u₀ m
  | succ j => exact fcgIterate_succ A P b u₀ m j

/-- Definitional piecewise characterization of `Matrix.fcgResidual`. -/
theorem fcgResidual_def (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgResidual P b u₀ m k = match k with
      | 0 => b - A.toEuclideanLin u₀
      | j + 1 =>
        let p := A.fcgDir P b u₀ m j
        let r := A.fcgResidual P b u₀ m j
        let s := A.toEuclideanLin p
        r - (⟪p, r⟫_ℝ / ⟪p, s⟫_ℝ) • s := by
  cases k with
  | zero => exact fcgResidual_zero A P b u₀ m
  | succ j => exact fcgResidual_succ A P b u₀ m j

/-- Unconditional residual identity $r_k = b - A u_k$. -/
theorem fcgResidual_eq_sub (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgResidual P b u₀ m k = b - A.toEuclideanLin (A.fcgIterate P b u₀ m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fcgResidual_succ, fcgIterate_succ, map_add, map_smul, ih]
    abel

/-- Telescoping sum representation of `Matrix.fcgResidual`. -/
theorem fcgResidual_eq (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgResidual P b u₀ m k =
      (b - A.toEuclideanLin u₀) - ∑ j ∈ Finset.range k,
        (⟪A.fcgDir P b u₀ m j, A.fcgResidual P b u₀ m j⟫_ℝ /
          ⟪A.fcgDir P b u₀ m j, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ) •
          A.toEuclideanLin (A.fcgDir P b u₀ m j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fcgResidual_succ, Finset.sum_range_succ, ih]
    abel

/-- Expression of `fcgPrecondDir` directly in terms of `fcgIterate`. -/
theorem fcgPrecondDir_eq (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgPrecondDir P b u₀ m k = P (b - A.toEuclideanLin (A.fcgIterate P b u₀ m k)) := by
  rw [fcgPrecondDir_def, fcgResidual_eq_sub]

/-- Translation equivariance: shifting initial guess and RHS leaves residuals/directions
unchanged and shifts every FCG iterate by the constant vector `c`. -/
theorem fcgIterate_add_const (A : Matrix I I ℝ)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ c : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgIterate P (b + A.toEuclideanLin c) (u₀ + c) m k =
      A.fcgIterate P b u₀ m k + c := by
  have hinv : ∀ n : ℕ,
      A.fcgResidual P (b + A.toEuclideanLin c) (u₀ + c) m n = A.fcgResidual P b u₀ m n ∧
      A.fcgDir P (b + A.toEuclideanLin c) (u₀ + c) m n = A.fcgDir P b u₀ m n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hr : A.fcgResidual P (b + A.toEuclideanLin c) (u₀ + c) m n =
          A.fcgResidual P b u₀ m n := by
        cases n with
        | zero =>
          simp only [fcgResidual_zero, map_add]
          abel
        | succ j =>
          obtain ⟨ihr, ihp⟩ := ih j (Nat.lt_succ_self j)
          rw [fcgResidual_succ, fcgResidual_succ, ihr, ihp]
      refine ⟨hr, ?_⟩
      rw [fcgDir_eq, fcgDir_eq, hr]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hp := (ih j (Finset.mem_Ico.mp hj).2).2
      rw [hp]
  induction k with
  | zero => simp
  | succ k ihk =>
    obtain ⟨hrk, hpk⟩ := hinv k
    rw [fcgIterate_succ, fcgIterate_succ, ihk, hrk, hpk]
    abel

end FcgRecurrence

/-! ### 2. Unconditional Orthogonality and Energy Descent -/

section OrthogonalityAndDescent

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma sub_window_mono {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) :
    ∀ {a b : ℕ}, a ≤ b → a - m a ≤ b - m b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hle ih =>
    have hmk : m k ≤ k := by
      clear hle ih
      induction k with
      | zero => simp [hm0]
      | succ t iht => exact (hmsucc t).trans (Nat.succ_le_succ iht)
    have hstep : k - m k ≤ (k + 1) - m (k + 1) := by
      have := hmsucc k
      omega
    exact ih.trans hstep

private lemma mem_Ico_window_of_lt {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {j l k : ℕ}
    (hj : j ∈ Finset.Ico (k - m k) k) (hl : l < k) (hjl : j < l) :
    j ∈ Finset.Ico (l - m l) l :=
  Finset.mem_Ico.mpr
    ⟨(sub_window_mono hm0 hmsucc hl.le).trans (Finset.mem_Ico.mp hj).1, hjl⟩

private lemma inner_toEuclideanLin_comm {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma inner_toEuclideanLin_nonneg {A : Matrix I I ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ I) : 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have h := hA.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have hdot : ⟪v, A.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rwa [hdot]

private lemma inner_toEuclideanLin_pos {A : Matrix I I ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ I} (hv : v ≠ 0) : 0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  have h := hA.dotProduct_mulVec_pos hv'
  have hdot : ⟪v, A.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rwa [hdot]

/-- Error-form identity for the FCG residual when $A > 0$: $r_k = A (u_* - u_k)$ where
$u_* = A^{-1} b$. -/
theorem fcgResidual_eq_mulVec_sub {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (k : ℕ) :
    A.fcgResidual P b u₀ m k =
      A.toEuclideanLin (A⁻¹.toEuclideanLin b - A.fcgIterate P b u₀ m k) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hAb : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
    apply WithLp.ofLp_injective 2
    rw [toLpLin_apply, toLpLin_apply, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  rw [fcgResidual_eq_sub, map_sub, hAb]

/-- Local $A$-conjugacy of FCG search directions: under `m 0 = 0` and `m (k + 1) ≤ m k + 1`,
for every $j \in [k - m_k, k)$, $\langle p_j, A p_k \rangle = 0$. -/
theorem inner_fcgDir_toEuclideanLin_fcgDir_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) (k : ℕ) :
    ∀ j ∈ Finset.Ico (k - m k) k,
      ⟪A.fcgDir P b u₀ m j, A.toEuclideanLin (A.fcgDir P b u₀ m k)⟫_ℝ = 0 := by
  let p := A.fcgDir P b u₀ m
  let r := A.fcgResidual P b u₀ m
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro l hl
    rw [inner_toEuclideanLin_comm hA.isHermitian, real_inner_comm]
    change ⟪p k, A.toEuclideanLin (p l)⟫_ℝ = 0
    have hl_lt : l < k := (Finset.mem_Ico.mp hl).2
    have hp_expand : p k = P (r k) - ∑ j ∈ Finset.Ico (k - m k) k,
        (⟪P (r k), A.toEuclideanLin (p j)⟫_ℝ / ⟪p j, A.toEuclideanLin (p j)⟫_ℝ) • p j :=
      fcgDir_eq A P b u₀ m k
    rw [hp_expand, inner_sub_left, sum_inner]
    have hsum_single : ∑ j ∈ Finset.Ico (k - m k) k,
        ⟪(⟪P (r k), A.toEuclideanLin (p j)⟫_ℝ / ⟪p j, A.toEuclideanLin (p j)⟫_ℝ) • p j,
          A.toEuclideanLin (p l)⟫_ℝ = ⟪P (r k), A.toEuclideanLin (p l)⟫_ℝ := by
      rw [Finset.sum_eq_single l]
      · rw [inner_smul_left, conj_trivial]
        by_cases hpl : p l = 0
        · simp [hpl]
        · have hpos : 0 < ⟪p l, A.toEuclideanLin (p l)⟫_ℝ := inner_toEuclideanLin_pos hA hpl
          rw [div_mul_cancel₀ _ hpos.ne']
      · intro j hj hjl
        rw [inner_smul_left, conj_trivial]
        have horth_jl : ⟪p j, A.toEuclideanLin (p l)⟫_ℝ = 0 := by
          rcases lt_or_gt_of_ne hjl with hj_lt | hl_lt_j
          · exact ih l hl_lt j (mem_Ico_window_of_lt hm0 hmsucc hj hl_lt hj_lt)
          · rw [inner_toEuclideanLin_comm hA.isHermitian, real_inner_comm]
            exact ih j (Finset.mem_Ico.mp hj).2 l
              (mem_Ico_window_of_lt hm0 hmsucc hl (Finset.mem_Ico.mp hj).2 hl_lt_j)
        rw [horth_jl, mul_zero]
      · intro hnot; exact absurd hl hnot
    rw [hsum_single, sub_self]

/-- Local residual orthogonality of FCG: under `m 0 = 0` and `m (k + 1) ≤ m k + 1`,
for every $j \in [k - m_k, k)$, $\langle p_j, r_k \rangle = 0$. -/
theorem inner_fcgDir_fcgResidual_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) (k : ℕ) :
    ∀ j ∈ Finset.Ico (k - m k) k,
      ⟪A.fcgDir P b u₀ m j, A.fcgResidual P b u₀ m k⟫_ℝ = 0 := by
  let p := A.fcgDir P b u₀ m
  let r := A.fcgResidual P b u₀ m
  induction k with
  | zero => intro j hj; simp at hj
  | succ k ih =>
    intro j hj
    have hj_mem := Finset.mem_Ico.mp hj
    have hsucc : r (k + 1) = r k - (⟪p k, r k⟫_ℝ / ⟪p k, A.toEuclideanLin (p k)⟫_ℝ) •
        A.toEuclideanLin (p k) := fcgResidual_succ A P b u₀ m k
    change ⟪p j, r (k + 1)⟫_ℝ = 0
    rw [hsucc, inner_sub_right, inner_smul_right]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj_mem.2 with hj_lt | rfl
    · have hj_prev : j ∈ Finset.Ico (k - m k) k :=
        Finset.mem_Ico.mpr ⟨(sub_window_mono hm0 hmsucc (Nat.le_succ k)).trans hj_mem.1, hj_lt⟩
      rw [ih j hj_prev, inner_fcgDir_toEuclideanLin_fcgDir_eq_zero hA P b u₀ hm0 hmsucc k j hj_prev,
        mul_zero, sub_zero]
    · by_cases hpk : p j = 0
      · simp [hpk]
      · have hpos : 0 < ⟪p j, A.toEuclideanLin (p j)⟫_ℝ := inner_toEuclideanLin_pos hA hpk
        rw [div_mul_cancel₀ _ hpos.ne', sub_self]

/-- Identity $\langle p_i, r_i \rangle = \langle w_i, r_i \rangle$ under `m 0 = 0` and
`m (k + 1) ≤ m k + 1`. -/
theorem inner_fcgDir_fcgResidual_eq {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) (i : ℕ) :
    ⟪A.fcgDir P b u₀ m i, A.fcgResidual P b u₀ m i⟫_ℝ =
      ⟪A.fcgPrecondDir P b u₀ m i, A.fcgResidual P b u₀ m i⟫_ℝ := by
  rw [fcgDir_def, inner_sub_left, sum_inner]
  have hzero : ∑ j ∈ Finset.Ico (i - m i) i,
      ⟪(⟪A.fcgPrecondDir P b u₀ m i, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ /
          ⟪A.fcgDir P b u₀ m j, A.toEuclideanLin (A.fcgDir P b u₀ m j)⟫_ℝ) •
          A.fcgDir P b u₀ m j, A.fcgResidual P b u₀ m i⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_left, conj_trivial,
        inner_fcgDir_fcgResidual_eq_zero hA P b u₀ hm0 hmsucc i j hj, mul_zero]
  rw [hzero, sub_zero]

/-- Energy-norm nonexpansion $\|p_i\|_A \le \|w_i\|_A$ under `m 0 = 0` and
`m (k + 1) ≤ m k + 1`. -/
theorem energyNorm_fcgDir_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) (i : ℕ) :
    A.energyNorm (A.fcgDir P b u₀ m i) ≤ A.energyNorm (A.fcgPrecondDir P b u₀ m i) := by
  let p := A.fcgDir P b u₀ m
  let w := A.fcgPrecondDir P b u₀ m
  let d : EuclideanSpace ℝ I := ∑ j ∈ Finset.Ico (i - m i) i,
    (⟪w i, A.toEuclideanLin (p j)⟫_ℝ / ⟪p j, A.toEuclideanLin (p j)⟫_ℝ) • p j
  have hw : w i = p i + d := by
    have hdir := fcgDir_def A P b u₀ m i
    change p i = w i - d at hdir
    exact eq_add_of_sub_eq hdir.symm
  have hd_orth : ⟪d, A.toEuclideanLin (p i)⟫_ℝ = 0 := by
    simp only [d, sum_inner, inner_smul_left, conj_trivial]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_fcgDir_toEuclideanLin_fcgDir_eq_zero hA P b u₀ hm0 hmsucc i j hj, mul_zero]
  have hd_nonneg : 0 ≤ ⟪d, A.toEuclideanLin d⟫_ℝ := inner_toEuclideanLin_nonneg hA d
  have hw_sq : ⟪w i, A.toEuclideanLin (w i)⟫_ℝ =
      ⟪p i, A.toEuclideanLin (p i)⟫_ℝ + ⟪d, A.toEuclideanLin d⟫_ℝ := by
    rw [hw, map_add, inner_add_left, inner_add_right, inner_add_right, hd_orth,
      show ⟪p i, A.toEuclideanLin d⟫_ℝ = 0 by
        rw [inner_toEuclideanLin_comm hA.isHermitian, real_inner_comm, hd_orth]]
    ring
  rw [energyNorm_def, energyNorm_def, RCLike.re_to_real, RCLike.re_to_real]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Exact squared $A$-energy descent identity for one FCG step:
$\|u_{i+1} - u_*\|_A^2 = \|u_i - u_*\|_A^2
- \frac{\langle p_i, r_i \rangle^2}{\langle p_i, A p_i \rangle}$. -/
theorem sq_energyNorm_fcgIterate_sub_succ {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (i : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ^ 2 =
      A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2 -
        ⟪A.fcgDir P b u₀ m i, A.fcgResidual P b u₀ m i⟫_ℝ ^ 2 /
          ⟪A.fcgDir P b u₀ m i, A.toEuclideanLin (A.fcgDir P b u₀ m i)⟫_ℝ := by
  intro x_star
  let u := A.fcgIterate P b u₀ m
  let r := A.fcgResidual P b u₀ m
  let p := A.fcgDir P b u₀ m
  let α : ℝ := ⟪p i, r i⟫_ℝ / ⟪p i, A.toEuclideanLin (p i)⟫_ℝ
  have hAe : A.toEuclideanLin (u i - x_star) = -(r i) := by
    change A.toEuclideanLin (A.fcgIterate P b u₀ m i - x_star) = -(A.fcgResidual P b u₀ m i)
    rw [fcgResidual_eq_mulVec_sub hA P b u₀ m i, ← map_neg, neg_sub]
  have he_succ : u (i + 1) - x_star = (u i - x_star) + α • p i := by
    change A.fcgIterate P b u₀ m (i + 1) - x_star = _
    rw [fcgIterate_succ]
    change u i + α • p i - x_star = _
    abel
  have he_nn : ∀ v : EuclideanSpace ℝ I, 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ :=
    inner_toEuclideanLin_nonneg hA
  rw [energyNorm_def, energyNorm_def, RCLike.re_to_real, RCLike.re_to_real,
    Real.sq_sqrt (he_nn _), Real.sq_sqrt (he_nn _)]
  change ⟪u (i + 1) - x_star, A.toEuclideanLin (u (i + 1) - x_star)⟫_ℝ =
    ⟪u i - x_star, A.toEuclideanLin (u i - x_star)⟫_ℝ - ⟪p i, r i⟫_ℝ ^ 2 /
      ⟪p i, A.toEuclideanLin (p i)⟫_ℝ
  rw [he_succ, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    show ⟪u i - x_star, A.toEuclideanLin (p i)⟫_ℝ = ⟪p i, A.toEuclideanLin (u i - x_star)⟫_ℝ by
      rw [inner_toEuclideanLin_comm hA.isHermitian, real_inner_comm],
    show ⟪p i, A.toEuclideanLin (u i - x_star)⟫_ℝ = -⟪p i, r i⟫_ℝ by
      rw [hAe, inner_neg_right]]
  by_cases hpi : p i = 0
  · simp [α, hpi]
  · have hpos : 0 < ⟪p i, A.toEuclideanLin (p i)⟫_ℝ := inner_toEuclideanLin_pos hA hpi
    simp only [α]
    field_simp [hpos.ne']
    ring

/-- Monotone $A$-energy error descent of FCG under `m 0 = 0` and `m (k + 1) ≤ m k + 1`. -/
theorem energyNorm_fcgIterate_sub_antitone {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ) :
    Antitone (fun k ↦ A.energyNorm (A.fcgIterate P b u₀ m k - A⁻¹.toEuclideanLin b)) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hsq := sq_energyNorm_fcgIterate_sub_succ hA P b u₀ m i
  dsimp only at hsq
  have hden_nn : 0 ≤ ⟪A.fcgDir P b u₀ m i, A.toEuclideanLin (A.fcgDir P b u₀ m i)⟫_ℝ :=
    inner_toEuclideanLin_nonneg hA (A.fcgDir P b u₀ m i)
  have hsub_le : A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - A⁻¹.toEuclideanLin b) ^ 2 ≤
      A.energyNorm (A.fcgIterate P b u₀ m i - A⁻¹.toEuclideanLin b) ^ 2 := by
    rw [hsq]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) hden_nn)
  exact (sq_le_sq₀ (A.energyNorm_nonneg _) (A.energyNorm_nonneg _)).mp hsub_le

end OrthogonalityAndDescent

/-! ### 3. Notay FCG Convergence Theorems -/

section NotayConvergence

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inv_sqrt_sq_eq {B : Matrix I I ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
  have hB_eq : B = CFC.sqrt B * CFC.sqrt B :=
    (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg).symm
  conv_rhs => rw [hB_eq, Matrix.mul_inv_rev]

private lemma precondSymm_inv_eq {A B : Matrix I I ℝ} (hB : B.PosDef) :
    (Matrix.precondSymm A B)⁻¹ = CFC.sqrt B * A⁻¹ * CFC.sqrt B := by
  have hS_det : IsUnit (CFC.sqrt B).det := by
    rw [hB.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hB.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hB.det_pos).ne'.isUnit
  rw [Matrix.precondSymm_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv (CFC.sqrt B) hS_det, Matrix.mul_assoc]

private lemma sqrt_mul_inv_eq_inv_sqrt {B : Matrix I I ℝ} (hB : B.PosDef) :
    CFC.sqrt B * B⁻¹ = (CFC.sqrt B)⁻¹ := by
  have hS_det : IsUnit (CFC.sqrt B).det := by
    rw [hB.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hB.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hB.det_pos).ne'.isUnit
  rw [← inv_sqrt_sq_eq hB, ← Matrix.mul_assoc, mul_nonsing_inv (CFC.sqrt B) hS_det, Matrix.one_mul]

private lemma toEuclideanLin_mul_eq {X Y : Matrix I I ℝ} (v : EuclideanSpace ℝ I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by rw [toLpLin_apply, toLpLin_apply, toLpLin_apply, mulVec_mulVec])

private lemma norm_sqrt_toEuclideanLin_eq_energyNorm {B : Matrix I I ℝ} (hB : B.PosDef)
    (v : EuclideanSpace ℝ I) :
    ‖(CFC.sqrt B).toEuclideanLin v‖ = B.energyNorm v := by
  have hS_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hS_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hinner : ⟪(CFC.sqrt B).toEuclideanLin v, (CFC.sqrt B).toEuclideanLin v⟫_ℝ =
      ⟪v, B.toEuclideanLin v⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq,
      ← toEuclideanLin_mul_eq, hS_sq]
  rw [B.energyNorm_def, RCLike.re_to_real, ← hinner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private lemma frac_sub_one_div_add_one_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (x - 1) / (x + 1) ≤ (y - 1) / (y + 1) := by
  have hx0 : 0 < x + 1 := by linarith
  have hy0 : 0 < y + 1 := by linarith
  rw [← sub_nonneg]
  have hid : (y - 1) / (y + 1) - (x - 1) / (x + 1) =
      2 * (y - x) / ((y + 1) * (x + 1)) := by
    field_simp [hx0.ne', hy0.ne']; ring
  rw [hid]
  exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hxy)) (mul_pos hy0 hx0).le

variable [Nonempty I]

/-- **Notay FCG convergence theorem (sharp distortion factor)**: under $A, B > 0$,
`m 0 = 0`, `m (k + 1) ≤ m k + 1`, and relative $B$-energy approximation
$\|w_i - B^{-1} r_i\|_B \le \varepsilon_i \|B^{-1} r_i\|_B$ ($0 \le \varepsilon_i < 1$),
$\|u_{i+1} - u_*\|_A \le \frac{K_{\mathrm{sharp}} - 1}{K_{\mathrm{sharp}} + 1}\,\|u_i - u_*\|_A$
with $K_{\mathrm{sharp}} = \kappa_2(B^{-1/2} A B^{-1/2}) \gamma_{\mathrm{sharp}}(\varepsilon_i)$. -/
theorem fcg_energyNorm_sub_le {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (A.fcgPrecondDir P b u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i))) :
    let x_star := A⁻¹.toEuclideanLin b
    let K := (Matrix.precondSymm A B).l2CondNumber * notayGammaSharp ε
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ≤
      ((K - 1) / (K + 1)) * A.energyNorm (A.fcgIterate P b u₀ m i - x_star) := by
  intro x_star K
  let M : Matrix I I ℝ := Matrix.precondSymm A B
  have hM : M.PosDef := hA.precondSymm hB
  have hK_ge : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le hM.one_le_l2CondNumber (one_le_notayGammaSharp hε0 hε1)
  have hrate_nn : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  by_cases hei : A.fcgIterate P b u₀ m i - x_star = 0
  · dsimp only [x_star] at hei ⊢
    have hsucc_le : A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - A⁻¹.toEuclideanLin b) ≤
        A.energyNorm (A.fcgIterate P b u₀ m i - A⁻¹.toEuclideanLin b) :=
      energyNorm_fcgIterate_sub_antitone hA P b u₀ m (Nat.le_succ i)
    rw [hei, energyNorm_zero_right] at hsucc_le ⊢
    rw [mul_zero]
    exact le_antisymm hsucc_le (A.energyNorm_nonneg _) |>.le
  · have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    have hS_herm : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    have hS_det : IsUnit (CFC.sqrt B).det := by
      rw [hB.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hB.posSemidef.det_nonneg]
      exact (Real.sqrt_pos.mpr hB.det_pos).ne'.isUnit
    have hSinv_herm : (CFC.sqrt B)⁻¹.IsHermitian := hS_herm.inv
    let r_i := A.fcgResidual P b u₀ m i
    let w_i := A.fcgPrecondDir P b u₀ m i
    let p_i := A.fcgDir P b u₀ m i
    let w : EuclideanSpace ℝ I := (CFC.sqrt B).toEuclideanLin w_i
    let z : EuclideanSpace ℝ I := (CFC.sqrt B)⁻¹.toEuclideanLin r_i
    have hr_ne : r_i ≠ 0 := by
      intro hr0
      have hAe : A.toEuclideanLin (x_star - A.fcgIterate P b u₀ m i) = 0 := by
        rwa [← fcgResidual_eq_mulVec_sub hA P b u₀ m i]
      have hdiff0 : x_star - A.fcgIterate P b u₀ m i = 0 := by
        have h := congr_arg A⁻¹.toEuclideanLin hAe
        rw [map_zero, ← toEuclideanLin_mul_eq, nonsing_inv_mul A hA_det] at h
        simpa [toLpLin_one] using h
      exact hei (neg_inj.mp (by rw [neg_sub, neg_zero]; exact hdiff0))
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h := congr_arg (CFC.sqrt B).toEuclideanLin hz0
      rw [map_zero, ← toEuclideanLin_mul_eq, mul_nonsing_inv (CFC.sqrt B) hS_det] at h
      exact hr_ne (by simpa [toLpLin_one] using h)
    have hw_sub_z : w - z =
        (CFC.sqrt B).toEuclideanLin (w_i - B⁻¹.toEuclideanLin r_i) := by
      rw [map_sub, ← toEuclideanLin_mul_eq, sqrt_mul_inv_eq_inv_sqrt hB]
    have hz_eq_SBr : z = (CFC.sqrt B).toEuclideanLin (B⁻¹.toEuclideanLin r_i) := by
      rw [← toEuclideanLin_mul_eq, sqrt_mul_inv_eq_inv_sqrt hB]
    have hwz : ‖w - z‖ ≤ ε * ‖z‖ := by
      rw [hw_sub_z, hz_eq_SBr, norm_sqrt_toEuclideanLin_eq_energyNorm hB,
        norm_sqrt_toEuclideanLin_eq_energyNorm hB]
      exact happrox
    obtain ⟨hwz_pos, _⟩ := hM.perturbed_kantorovich_inner_mul_inv_le hM.minEigenvalue_pos
      le_rfl le_rfl hε0 hε1 hz_ne hwz
    obtain ⟨_, hpk_sqrt⟩ := hM.one_sub_perturbed_kantorovich_le hε0 hε1 hz_ne hwz
    have hwz_inner : ⟪w, z⟫_ℝ = ⟪p_i, r_i⟫_ℝ := by
      calc ⟪w, z⟫_ℝ
          = ⟪w_i, (CFC.sqrt B).toEuclideanLin ((CFC.sqrt B)⁻¹.toEuclideanLin r_i)⟫_ℝ := by
            rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
              hS_herm.eq]
        _ = ⟪w_i, r_i⟫_ℝ := by
            rw [← toEuclideanLin_mul_eq, mul_nonsing_inv (CFC.sqrt B) hS_det, toLpLin_one]
            rfl
        _ = ⟪p_i, r_i⟫_ℝ := (inner_fcgDir_fcgResidual_eq hA P b u₀ hm0 hmsucc i).symm
    have hwMw : ⟪w, M.toEuclideanLin w⟫_ℝ = A.energyNorm w_i ^ 2 := by
      have hM_mul : CFC.sqrt B * M * CFC.sqrt B = A := by
        calc CFC.sqrt B * M * CFC.sqrt B
            = (CFC.sqrt B * (CFC.sqrt B)⁻¹) * A * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) := by
              simp only [M, Matrix.precondSymm_def, Matrix.mul_assoc]
          _ = A := by
              rw [mul_nonsing_inv (CFC.sqrt B) hS_det, Matrix.one_mul,
                nonsing_inv_mul (CFC.sqrt B) hS_det, Matrix.mul_one]
      calc ⟪w, M.toEuclideanLin w⟫_ℝ
          = ⟪w_i, (CFC.sqrt B * M * CFC.sqrt B).toEuclideanLin w_i⟫_ℝ := by
            rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
              hS_herm.eq, toEuclideanLin_mul_eq, toEuclideanLin_mul_eq]
        _ = ⟪w_i, A.toEuclideanLin w_i⟫_ℝ := by rw [hM_mul]
        _ = A.energyNorm w_i ^ 2 := by
            rw [A.energyNorm_def, RCLike.re_to_real,
              Real.sq_sqrt (inner_toEuclideanLin_nonneg hA _)]
    have hzMinvz : ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ =
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2 := by
      have hSM_inv : (CFC.sqrt B)⁻¹ * M⁻¹ * (CFC.sqrt B)⁻¹ = A⁻¹ := by
        calc (CFC.sqrt B)⁻¹ * M⁻¹ * (CFC.sqrt B)⁻¹
            = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * A⁻¹ * (CFC.sqrt B * (CFC.sqrt B)⁻¹) := by
              rw [precondSymm_inv_eq hB]
              simp only [Matrix.mul_assoc]
          _ = A⁻¹ := by
              rw [nonsing_inv_mul (CFC.sqrt B) hS_det, Matrix.one_mul,
                mul_nonsing_inv (CFC.sqrt B) hS_det, Matrix.mul_one]
      have hAinv_r : A⁻¹.toEuclideanLin r_i = x_star - A.fcgIterate P b u₀ m i := by
        dsimp only [r_i]
        rw [fcgResidual_eq_mulVec_sub hA P b u₀ m i, ← toEuclideanLin_mul_eq,
          nonsing_inv_mul A hA_det, toLpLin_one]
        rfl
      calc ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ
          = ⟪r_i, ((CFC.sqrt B)⁻¹ * M⁻¹ * (CFC.sqrt B)⁻¹).toEuclideanLin r_i⟫_ℝ := by
            rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
              hSinv_herm.eq, toEuclideanLin_mul_eq, toEuclideanLin_mul_eq]
        _ = ⟪r_i, A⁻¹.toEuclideanLin r_i⟫_ℝ := by rw [hSM_inv]
        _ = ⟪A.toEuclideanLin (x_star - A.fcgIterate P b u₀ m i),
              x_star - A.fcgIterate P b u₀ m i⟫_ℝ := by
            rw [hAinv_r, ← fcgResidual_eq_mulVec_sub hA P b u₀ m i]
        _ = ⟪A.fcgIterate P b u₀ m i - x_star,
              A.toEuclideanLin (A.fcgIterate P b u₀ m i - x_star)⟫_ℝ := by
            rw [real_inner_comm, ← neg_sub (A.fcgIterate P b u₀ m i) x_star, map_neg,
              inner_neg_left, inner_neg_right, neg_neg]
        _ = A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2 := by
            rw [A.energyNorm_def, RCLike.re_to_real,
              Real.sq_sqrt (inner_toEuclideanLin_nonneg hA _)]
    have hpr_pos : 0 < ⟪p_i, r_i⟫_ℝ := hwz_inner ▸ hwz_pos
    have hp_ne : p_i ≠ 0 := fun h0 ↦ by simp [h0] at hpr_pos
    have hpAp_pos : 0 < ⟪p_i, A.toEuclideanLin p_i⟫_ℝ := inner_toEuclideanLin_pos hA hp_ne
    have hpAp_eq : ⟪p_i, A.toEuclideanLin p_i⟫_ℝ = A.energyNorm p_i ^ 2 := by
      rw [A.energyNorm_def, RCLike.re_to_real, Real.sq_sqrt hpAp_pos.le]
    have hpAp_le : ⟪p_i, A.toEuclideanLin p_i⟫_ℝ ≤ ⟪w, M.toEuclideanLin w⟫_ℝ := by
      rw [hpAp_eq, hwMw]
      exact sq_le_sq₀ (A.energyNorm_nonneg _) (A.energyNorm_nonneg _) |>.mpr
        (energyNorm_fcgDir_le hA P b u₀ hm0 hmsucc i)
    have hei_pos : 0 < A.energyNorm (A.fcgIterate P b u₀ m i - x_star) :=
      lt_of_le_of_ne (A.energyNorm_nonneg _) (Ne.symm (mt (energyNorm_eq_zero_iff hA).mp hei))
    have hden_pos : 0 < ⟪p_i, A.toEuclideanLin p_i⟫_ℝ *
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2 :=
      mul_pos hpAp_pos (sq_pos_of_pos hei_pos)
    have hfrac_le : ⟪w, z⟫_ℝ ^ 2 / (⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ) ≤
        ⟪p_i, r_i⟫_ℝ ^ 2 / (⟪p_i, A.toEuclideanLin p_i⟫_ℝ *
          A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2) := by
      rw [hwz_inner, hzMinvz]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos
        (mul_le_mul_of_nonneg_right hpAp_le (sq_nonneg _))
    have hsq_step := sq_energyNorm_fcgIterate_sub_succ hA P b u₀ m i
    dsimp only at hsq_step
    have hratio_sq : A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ^ 2 /
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2 =
        1 - ⟪p_i, r_i⟫_ℝ ^ 2 / (⟪p_i, A.toEuclideanLin p_i⟫_ℝ *
          A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2) := by
      have hpAp_ne : ⟪A.fcgDir P b u₀ m i,
          A.toEuclideanLin (A.fcgDir P b u₀ m i)⟫_ℝ ≠ 0 := hpAp_pos.ne'
      have hei_ne : A.energyNorm (A.fcgIterate P b u₀ m i - A⁻¹.toEuclideanLin b) ≠ 0 :=
        hei_pos.ne'
      dsimp only [x_star, p_i, r_i]
      rw [hsq_step]
      field_simp [hpAp_ne, hei_ne]
    have hsqrt_ratio : A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) /
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ≤ (K - 1) / (K + 1) := by
      have h1 : A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) /
          A.energyNorm (A.fcgIterate P b u₀ m i - x_star) =
          Real.sqrt (A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ^ 2 /
            A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ^ 2) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (A.energyNorm_nonneg _),
          Real.sqrt_sq hei_pos.le]
      rw [h1, hratio_sq]
      exact (Real.sqrt_le_sqrt (sub_le_sub_left hfrac_le 1)).trans hpk_sqrt
    exact (div_le_iff₀ hei_pos).mp hsqrt_ratio

/-- **Notay FCG convergence theorem** with Notay's factor
$K = \kappa_2(B^{-1/2} A B^{-1/2}) \gamma(\varepsilon_i)$. -/
theorem fcg_energyNorm_sub_le_notay {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (A.fcgPrecondDir P b u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i))) :
    let x_star := A⁻¹.toEuclideanLin b
    let K := (Matrix.precondSymm A B).l2CondNumber * notayGamma ε
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ≤
      ((K - 1) / (K + 1)) * A.energyNorm (A.fcgIterate P b u₀ m i - x_star) := by
  intro x_star K
  have hM : (Matrix.precondSymm A B).PosDef := hA.precondSymm hB
  let Ks := (Matrix.precondSymm A B).l2CondNumber * notayGammaSharp ε
  have hKs_ge : 1 ≤ Ks :=
    one_le_mul_of_one_le_of_one_le hM.one_le_l2CondNumber (one_le_notayGammaSharp hε0 hε1)
  have hKs_le : Ks ≤ K := mul_le_mul_of_nonneg_left (notayGammaSharp_le_notayGamma hε0 hε1)
    (l2CondNumber_nonneg _)
  have hbase := fcg_energyNorm_sub_le hA hB P b u₀ hm0 hmsucc hε0 hε1 happrox
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (frac_sub_one_div_add_one_mono hKs_ge hKs_le) (A.energyNorm_nonneg _))

/-- Ratio form of `Matrix.fcg_energyNorm_sub_le_notay` when `u_i ≠ x_star`. -/
theorem fcg_energyNorm_ratio_le_notay {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hne : A.fcgIterate P b u₀ m i ≠ A⁻¹.toEuclideanLin b)
    (happrox : B.energyNorm (A.fcgPrecondDir P b u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i))) :
    let x_star := A⁻¹.toEuclideanLin b
    let K := (Matrix.precondSymm A B).l2CondNumber * notayGamma ε
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) /
        A.energyNorm (A.fcgIterate P b u₀ m i - x_star) ≤ (K - 1) / (K + 1) := by
  have hei_pos : 0 < A.energyNorm (A.fcgIterate P b u₀ m i - A⁻¹.toEuclideanLin b) :=
    lt_of_le_of_ne (A.energyNorm_nonneg _)
      (Ne.symm (mt (energyNorm_eq_zero_iff hA).mp (sub_ne_zero.mpr hne)))
  exact (div_le_iff₀ hei_pos).mpr (fcg_energyNorm_sub_le_notay hA hB P b u₀ hm0 hmsucc hε0 hε1
    happrox)

/-- **Notay FCG convergence theorem** stated directly in terms of $\kappa_2(B^{-1} A)$. -/
theorem fcg_energyNorm_sub_le_l2CondNumber {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I) {m : ℕ → ℕ}
    (hm0 : m 0 = 0) (hmsucc : ∀ k, m (k + 1) ≤ m k + 1) {i : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (A.fcgPrecondDir P b u₀ m i -
        B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m i))) :
    let x_star := A⁻¹.toEuclideanLin b
    let K := (B⁻¹ * A).l2CondNumber * notayGamma ε
    A.energyNorm (A.fcgIterate P b u₀ m (i + 1) - x_star) ≤
      ((K - 1) / (K + 1)) * A.energyNorm (A.fcgIterate P b u₀ m i - x_star) := by
  intro x_star K
  have hM : (Matrix.precondSymm A B).PosDef := hA.precondSymm hB
  let Ksym := (Matrix.precondSymm A B).l2CondNumber * notayGamma ε
  have hKsym_ge : 1 ≤ Ksym :=
    one_le_mul_of_one_le_of_one_le hM.one_le_l2CondNumber (one_le_notayGamma hε0 hε1)
  have hKsym_le : Ksym ≤ K := mul_le_mul_of_nonneg_right
    (PosDef.l2CondNumber_precondSymm_le_l2CondNumber_inv_mul hA hB)
    (zero_le_one.trans (one_le_notayGamma hε0 hε1))
  exact (fcg_energyNorm_sub_le_notay hA hB P b u₀ hm0 hmsucc hε0 hε1 happrox).trans
    (mul_le_mul_of_nonneg_right (frac_sub_one_div_add_one_mono hKsym_ge hKsym_le)
      (A.energyNorm_nonneg _))

/-- Specialization of Notay's convergence bound to the cyclic truncation window
`Matrix.fcgTruncWindow mMax`. -/
theorem fcg_trunc_energyNorm_sub_le_notay {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b u₀ : EuclideanSpace ℝ I)
    (mMax i : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : B.energyNorm (A.fcgPrecondDir P b u₀ (fcgTruncWindow mMax) i -
        B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ (fcgTruncWindow mMax) i)) ≤
      ε * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ (fcgTruncWindow mMax) i))) :
    let x_star := A⁻¹.toEuclideanLin b
    let K := (B⁻¹ * A).l2CondNumber * notayGamma ε
    A.energyNorm (A.fcgIterate P b u₀ (fcgTruncWindow mMax) (i + 1) - x_star) ≤
      ((K - 1) / (K + 1)) *
        A.energyNorm (A.fcgIterate P b u₀ (fcgTruncWindow mMax) i - x_star) :=
  fcg_energyNorm_sub_le_l2CondNumber hA hB P b u₀ (fcgTruncWindow_zero mMax)
    (fcgTruncWindow_succ_le mMax) hε0 hε1 happrox

end NotayConvergence

/-! ### 4. Equivalence of Full FCG with Identity Preconditioner and CG -/

section CgEquivalence

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma fcg_id_krylov_invariants (A : Matrix I I ℝ) (b u₀ : EuclideanSpace ℝ I) :
    ∀ k : ℕ,
      A.fcgIterate id b u₀ (fun n ↦ n) k - u₀ ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin u₀) k ∧
      A.fcgResidual id b u₀ (fun n ↦ n) k ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin u₀) (k + 1) ∧
      A.fcgDir id b u₀ (fun n ↦ n) k ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin u₀) (k + 1) := by
  let fA : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let r₀ := b - fA u₀
  let K := Module.End.krylovSubspace fA r₀
  have hmap_le : ∀ n : ℕ, (K n).map fA ≤ K (n + 1) := fun n ↦ by
    dsimp only [K]
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    change fA ((fA ^ j) r₀) ∈ K (n + 1)
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact Module.End.pow_apply_mem_krylovSubspace fA r₀ (Nat.succ_lt_succ hj)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hdir_of_mem_res : ∀ n ≤ k,
        A.fcgResidual id b u₀ (fun t ↦ t) n ∈ K (n + 1) →
        (∀ j < n, A.fcgDir id b u₀ (fun t ↦ t) j ∈ K (j + 1)) →
        A.fcgDir id b u₀ (fun t ↦ t) n ∈ K (n + 1) := by
      intro n _ hn_res hprev
      rw [fcgDir_eq, Nat.sub_self]
      refine Submodule.sub_mem _ hn_res (Submodule.sum_mem _ fun j hj ↦ ?_)
      have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
      exact Submodule.smul_mem _ _
        (Module.End.krylovSubspace_mono fA r₀ (Nat.succ_le_succ hj_lt.le) (hprev j hj_lt))
    cases k with
    | zero =>
      have hu : A.fcgIterate id b u₀ (fun n ↦ n) 0 - u₀ ∈ K 0 := by simp [K]
      have hr : A.fcgResidual id b u₀ (fun n ↦ n) 0 ∈ K 1 := by
        rw [fcgResidual_zero]
        exact Module.End.mem_krylovSubspace_self le_rfl
      have hp : A.fcgDir id b u₀ (fun n ↦ n) 0 ∈ K 1 :=
        hdir_of_mem_res 0 le_rfl hr fun j hj ↦ absurd hj (Nat.not_lt_zero j)
      exact ⟨hu, hr, hp⟩
    | succ k =>
      obtain ⟨ihu, ihr, ihp⟩ := ih k (Nat.lt_succ_self k)
      have hu' : A.fcgIterate id b u₀ (fun n ↦ n) (k + 1) - u₀ ∈ K (k + 1) := by
        rw [fcgIterate_succ]
        let c : ℝ := ⟪A.fcgDir id b u₀ (fun n ↦ n) k, A.fcgResidual id b u₀ (fun n ↦ n) k⟫_ℝ /
          ⟪A.fcgDir id b u₀ (fun n ↦ n) k, fA (A.fcgDir id b u₀ (fun n ↦ n) k)⟫_ℝ
        have heq : A.fcgIterate id b u₀ (fun n ↦ n) k + c • A.fcgDir id b u₀ (fun n ↦ n) k - u₀ =
            (A.fcgIterate id b u₀ (fun n ↦ n) k - u₀) + c • A.fcgDir id b u₀ (fun n ↦ n) k := by
          abel
        rw [heq]
        exact Submodule.add_mem _ (Module.End.krylovSubspace_mono fA r₀ (Nat.le_succ k) ihu)
          (Submodule.smul_mem _ _ ihp)
      have hr' : A.fcgResidual id b u₀ (fun n ↦ n) (k + 1) ∈ K (k + 2) := by
        rw [fcgResidual_succ]
        exact Submodule.sub_mem _ (Module.End.krylovSubspace_mono fA r₀ (Nat.le_succ (k + 1)) ihr)
          (Submodule.smul_mem _ _ (hmap_le (k + 1) (Submodule.mem_map_of_mem ihp)))
      have hp' : A.fcgDir id b u₀ (fun n ↦ n) (k + 1) ∈ K (k + 2) :=
        hdir_of_mem_res (k + 1) le_rfl hr' fun j hj ↦ (ih j hj).2.2
      exact ⟨hu', hr', hp'⟩

/-- Every full-window FCG iterate with $\mathcal{P} = \mathrm{id}$ lies in
$u_0 + \mathcal{K}_k(A, b - A u_0)$. -/
theorem fcgIterate_sub_mem_krylovSubspace (A : Matrix I I ℝ) (b u₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    A.fcgIterate id b u₀ (fun n ↦ n) k - u₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin u₀) k :=
  (fcg_id_krylov_invariants A b u₀ k).1

private lemma fcgResidual_mem_span_fcgDir (A : Matrix I I ℝ) (b u₀ : EuclideanSpace ℝ I) (t : ℕ) :
    A.fcgResidual id b u₀ (fun n ↦ n) t ∈
      Submodule.span ℝ (A.fcgDir id b u₀ (fun n ↦ n) '' Set.Iio (t + 1)) := by
  let p := A.fcgDir id b u₀ (fun n ↦ n)
  let r := A.fcgResidual id b u₀ (fun n ↦ n)
  have hdir : p t = r t - ∑ j ∈ Finset.Ico (t - t) t,
      (⟪r t, A.toEuclideanLin (p j)⟫_ℝ / ⟪p j, A.toEuclideanLin (p j)⟫_ℝ) • p j :=
    fcgDir_eq A id b u₀ (fun n ↦ n) t
  have hr_eq : r t = p t + ∑ j ∈ Finset.Ico 0 t,
      (⟪r t, A.toEuclideanLin (p j)⟫_ℝ / ⟪p j, A.toEuclideanLin (p j)⟫_ℝ) • p j := by
    rw [Nat.sub_self] at hdir
    exact eq_add_of_sub_eq hdir.symm
  change r t ∈ _
  rw [hr_eq]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨t, Nat.lt_succ_self t, rfl⟩)
    (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨j, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2, rfl⟩

private lemma fcgResidual_zero_of_lt {A : Matrix I I ℝ}
    (P : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (b u₀ : EuclideanSpace ℝ I) (m : ℕ → ℕ) {t k : ℕ} (htk : t ≤ k)
    (hrt : A.fcgResidual P b u₀ m t = 0) :
    A.fcgResidual P b u₀ m k = 0 := by
  induction k, htk using Nat.le_induction with
  | base => exact hrt
  | succ j _ ih =>
    rw [fcgResidual_succ, ih, inner_zero_right, zero_div, zero_smul, sub_zero]

private lemma krylovSubspace_le_span_fcgDir {A : Matrix I I ℝ} (hA : A.PosDef)
    (b u₀ : EuclideanSpace ℝ I) :
    ∀ k : ℕ, (∀ t < k, A.fcgResidual id b u₀ (fun n ↦ n) t ≠ 0) →
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin u₀) k ≤
        Submodule.span ℝ (A.fcgDir id b u₀ (fun n ↦ n) '' Set.Iio k) := by
  let fA : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let r₀ := b - fA u₀
  let r := A.fcgResidual id b u₀ (fun n ↦ n)
  let p := A.fcgDir id b u₀ (fun n ↦ n)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hne
    have ihk := ih fun t ht ↦ hne t (Nat.lt_succ_of_lt ht)
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    cases j with
    | zero =>
      have hp0 : p 0 = r₀ := by
        dsimp only [p, r₀, fA]
        rw [fcgDir_eq, fcgResidual_zero, Nat.sub_self, Finset.Ico_self, Finset.sum_empty, sub_zero]
        rfl
      rw [pow_zero]
      change r₀ ∈ _
      rw [← hp0]
      exact Submodule.subset_span ⟨0, Nat.succ_pos k, rfl⟩
    | succ j =>
      have hj_lt : j < k := Nat.lt_of_succ_lt_succ hj
      have hj_mem : (fA ^ j) r₀ ∈ Module.End.krylovSubspace fA r₀ k :=
        Module.End.pow_apply_mem_krylovSubspace fA r₀ hj_lt
      have hj_span : (fA ^ j) r₀ ∈ Submodule.span ℝ (p '' Set.Iio k) := ihk hj_mem
      have hmap : (Submodule.span ℝ (p '' Set.Iio k)).map fA ≤
          Submodule.span ℝ (p '' Set.Iio (k + 1)) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have ht' : t < k := ht
        have hrt_ne : r t ≠ 0 := hne t (Nat.lt_succ_of_lt ht')
        have hpr_pos : 0 < ⟪p t, r t⟫_ℝ := by
          dsimp only [p, r]
          rw [inner_fcgDir_fcgResidual_eq hA id b u₀ (m := fun n ↦ n) rfl (fun _ ↦ le_rfl) t]
          change 0 < ⟪r t, r t⟫_ℝ
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr hrt_ne)
        have hpt_ne : p t ≠ 0 := fun h0 ↦ by simp [h0] at hpr_pos
        have hpAp_pos : 0 < ⟪p t, fA (p t)⟫_ℝ := inner_toEuclideanLin_pos hA hpt_ne
        let α : ℝ := ⟪p t, r t⟫_ℝ / ⟪p t, fA (p t)⟫_ℝ
        have hα_ne : α ≠ 0 := div_ne_zero hpr_pos.ne' hpAp_pos.ne'
        have hfApt : fA (p t) = α⁻¹ • (r t - r (t + 1)) := by
          have hrs : r (t + 1) = r t - α • fA (p t) := by
            simp [r, α, p, fA]
          have hsub : α • fA (p t) = r t - r (t + 1) := by rw [hrs]; abel
          rw [← hsub, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
        change fA (p t) ∈ Submodule.span ℝ (p '' Set.Iio (k + 1))
        rw [hfApt]
        have hspan_mono : ∀ {a b : ℕ}, a ≤ b →
            Submodule.span ℝ (p '' Set.Iio a) ≤ Submodule.span ℝ (p '' Set.Iio b) :=
          fun hab ↦ Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hab))
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (hspan_mono (by omega : t + 1 ≤ k + 1) (fcgResidual_mem_span_fcgDir A b u₀ t))
          (hspan_mono (by omega : t + 2 ≤ k + 1) (fcgResidual_mem_span_fcgDir A b u₀ (t + 1))))
      have hsucc : (fA ^ (j + 1)) r₀ = fA ((fA ^ j) r₀) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc]
      exact hmap (Submodule.mem_map_of_mem hj_span)

/-- For $A > 0$, full-window FCG with identity preconditioner coincides exactly with the
standard Conjugate Gradient iterate `Matrix.cgIterate` for every step $k \in \mathbb{N}$. -/
theorem fcgIterate_id_eq_cgIterate {A : Matrix I I ℝ} (hA : A.PosDef) (b u₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    A.fcgIterate id b u₀ (fun n ↦ n) k = A.cgIterate b u₀ k := by
  have hmem := fcgIterate_sub_mem_krylovSubspace A b u₀ k
  refine ((existsUnique_cgIterate_orthog hA b u₀ k).2 _ hmem).2.mp fun w hw ↦ ?_
  rw [← fcgResidual_eq_sub]
  by_cases hrk : A.fcgResidual id b u₀ (fun n ↦ n) k = 0
  · rw [hrk, inner_zero_left]
  · have hne : ∀ t < k, A.fcgResidual id b u₀ (fun n ↦ n) t ≠ 0 := fun t ht hrt ↦
      hrk (fcgResidual_zero_of_lt id b u₀ (fun n ↦ n) ht.le hrt)
    have hw_span : w ∈ Submodule.span ℝ (A.fcgDir id b u₀ (fun n ↦ n) '' Set.Iio k) :=
      krylovSubspace_le_span_fcgDir hA b u₀ k hne hw
    have horth : ∀ v ∈ Submodule.span ℝ (A.fcgDir id b u₀ (fun n ↦ n) '' Set.Iio k),
        ⟪A.fcgResidual id b u₀ (fun n ↦ n) k, v⟫_ℝ = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
        rw [inner_add_right, hx, hy, add_zero]) (fun a _ _ hx ↦ by
        rw [inner_smul_right, hx, mul_zero]) hv
      rintro _ ⟨j, hj, rfl⟩
      rw [real_inner_comm]
      exact inner_fcgDir_fcgResidual_eq_zero hA id b u₀ (m := fun n ↦ n) rfl (fun _ ↦ le_rfl) k j
        (Finset.mem_Ico.mpr ⟨by omega, hj⟩)
    exact horth w hw_span

end CgEquivalence

/-! ### 5. Non-Vacuity and Window-Nesting Counterexample Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 2`: a genuinely nonlinear (non-additive)
preconditioner $P$ satisfies Notay's relative $B$-energy approximation with $\varepsilon = 1/2$ and
achieves strict one-step $A$-energy contraction in FCG. -/
theorem exists_fcg_nonlinear_convergence_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun r ↦ r + ((1 / 2 : ℝ) * min 1 ‖r‖) • e₁
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    A.PosDef ∧ B.PosDef ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2), P (x + y) ≠ P x + P y) ∧
      B.energyNorm (A.fcgPrecondDir P b u₀ (fun n ↦ n) 0 -
          B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ (fun n ↦ n) 0)) ≤
        (1 / 2 : ℝ) * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ (fun n ↦ n) 0)) ∧
      A.energyNorm (A.fcgIterate P b u₀ (fun n ↦ n) 1 - A⁻¹.toEuclideanLin b) ≤
        (((B⁻¹ * A).l2CondNumber * notayGamma (1 / 2) - 1) /
          ((B⁻¹ * A).l2CondNumber * notayGamma (1 / 2) + 1)) *
          A.energyNorm (A.fcgIterate P b u₀ (fun n ↦ n) 0 - A⁻¹.toEuclideanLin b) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  set B : Matrix (Fin 2) (Fin 2) ℝ := 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ r + ((1 / 2 : ℝ) * min 1 ‖r‖) • e₁
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  set u₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.one
  have he1_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₁, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hnonadd : ∃ x y : EuclideanSpace ℝ (Fin 2), P (x + y) ≠ P x + P y := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    refine ⟨x, x, fun h ↦ ?_⟩
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x, Fin.sum_univ_two]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    have hxx_norm : ‖x + x‖ = 2 := by
      rw [← two_smul ℝ x, norm_smul, Real.norm_of_nonneg (by norm_num), hx_norm, mul_one]
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp only [P, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx_norm, hxx_norm] at h1
    norm_num at h1
    linarith
  have hr0 : A.fcgResidual P b u₀ (fun n ↦ n) 0 = b := by
    rw [fcgResidual_zero, map_zero, sub_zero]
  have hnorm_b : 1 ≤ ‖b‖ := by
    have hbsq : 1 ≤ ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [b, Fin.sum_univ_two]
    nlinarith [norm_nonneg b]
  have hB_enorm : ∀ v : EuclideanSpace ℝ (Fin 2), B.energyNorm v = ‖v‖ := fun v ↦ by
    rw [B.energyNorm_def, RCLike.re_to_real]
    have h1 : B.toEuclideanLin v = v := WithLp.ofLp_injective 2 (by simp [B])
    rw [h1, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have happrox : B.energyNorm (A.fcgPrecondDir P b u₀ (fun n ↦ n) 0 -
      B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ (fun n ↦ n) 0)) ≤
      (1 / 2 : ℝ) * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ (fun n ↦ n) 0)) := by
    rw [fcgPrecondDir_def, hr0, show B⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) from inv_one,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin b = b from
        WithLp.ofLp_injective 2 (by simp),
      hB_enorm, hB_enorm, show P b - b = ((1 / 2 : ℝ) * min 1 ‖b‖) • e₁ by
        simp only [P]; abel,
      min_eq_left hnorm_b, mul_one, norm_smul, Real.norm_of_nonneg (by norm_num), he1_norm,
      mul_one]
    linarith
  have hrate := fcg_energyNorm_sub_le_l2CondNumber hA hB P b u₀ (m := fun n ↦ n)
    (by rfl) (fun _ ↦ le_rfl) (i := 0) (ε := 1 / 2) (by norm_num) (by norm_num) happrox
  exact ⟨hA, hB, hnonadd, happrox, hrate⟩

/-- Concrete `Fin 3` counterexample showing Notay's window-nesting hypothesis
`m (k + 1) ≤ m k + 1` cannot be dropped from Theorem `fcg_energyNorm_sub_le_l2CondNumber`:
for `A = diagonal ![1, 2, 10]`, `B = 1`, `P = id`, `b = (1, 1, 1)`, `u₀ = 0`, and
`m = ![0, 0, 2, ...]`, step `i = 2` violates Notay's contraction rate `9 / 11`. -/
theorem exists_fcg_unconstrained_window_counterexample_fin_three :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℝ) (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (b u₀ : EuclideanSpace ℝ (Fin 3)) (m : ℕ → ℕ),
      A.PosDef ∧ B.PosDef ∧ m 0 = 0 ∧
      B.energyNorm (A.fcgPrecondDir P b u₀ m 2 -
          B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m 2)) ≤
        (0 : ℝ) * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m 2)) ∧
      ((B⁻¹ * A).l2CondNumber * notayGamma 0 - 1) /
          ((B⁻¹ * A).l2CondNumber * notayGamma 0 + 1) *
        A.energyNorm (A.fcgIterate P b u₀ m 2 - A⁻¹.toEuclideanLin b) <
        A.energyNorm (A.fcgIterate P b u₀ m 3 - A⁻¹.toEuclideanLin b) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 10]
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1
  let P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let u₀ : EuclideanSpace ℝ (Fin 3) := 0
  let m : ℕ → ℕ := fun k ↦ if k = 2 then 2 else 0
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.one
  have hm0 : m 0 = 0 := rfl
  have hB_inv_one : B⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := inv_one
  have happrox : B.energyNorm (A.fcgPrecondDir P b u₀ m 2 -
      B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m 2)) ≤
      (0 : ℝ) * B.energyNorm (B⁻¹.toEuclideanLin (A.fcgResidual P b u₀ m 2)) := by
    rw [fcgPrecondDir_def, hB_inv_one,
      show (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin _ = A.fcgResidual P b u₀ m 2 from
        WithLp.ofLp_injective 2 (by simp),
      show P (A.fcgResidual P b u₀ m 2) = A.fcgResidual P b u₀ m 2 from rfl,
      sub_self, energyNorm_zero_right, zero_mul]
  let vec3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun x y z ↦ WithLp.toLp 2 ![x, y, z]
  have hAvec : ∀ x y z : ℝ, A.toEuclideanLin (vec3 x y z) = vec3 x (2 * y) (10 * z) := by
    intro x y z
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, vec3, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hinner3 : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
    intro x₁ y₁ z₁ x₂ y₂ z₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [vec3, dotProduct, Fin.sum_univ_three]
    ring
  have henorm3 : ∀ x y z : ℝ,
      A.energyNorm (vec3 x y z) ^ 2 = x ^ 2 + 2 * y ^ 2 + 10 * z ^ 2 := by
    intro x y z
    rw [A.energyNorm_def, RCLike.re_to_real, Real.sq_sqrt (by
      rw [hAvec, hinner3]; nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]), hAvec, hinner3]
    ring
  have hcond : (B⁻¹ * A).l2CondNumber = 10 := by
    rw [hB_inv_one, Matrix.one_mul]
    have hmin_ge : 1 ≤ hA.isHermitian.minEigenvalue :=
      hA.isHermitian.le_minEigenvalue_of_forall_le_re_inner fun x ↦ by
        rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.norm_sq_eq]
        simp [A, toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hmin_le : hA.isHermitian.minEigenvalue ≤ 1 := by
      let e0 : EuclideanSpace ℝ (Fin 3) := vec3 1 0 0
      have h := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner e0
      have he0_norm : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e0, vec3, Fin.sum_univ_three]
      rw [RCLike.re_to_real, he0_norm, mul_one, show e0 = vec3 1 0 0 from rfl, hAvec, hinner3] at h
      linarith
    have hmax_le : hA.isHermitian.maxEigenvalue ≤ 10 :=
      hA.isHermitian.maxEigenvalue_le_of_forall_re_inner_le fun x ↦ by
        rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.norm_sq_eq]
        simp [A, toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hmax_ge : 10 ≤ hA.isHermitian.maxEigenvalue := by
      let e2 : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1
      have h := hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq e2
      have he2_norm : ‖e2‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e2, vec3, Fin.sum_univ_three]
      rw [RCLike.re_to_real, he2_norm, mul_one, show e2 = vec3 0 0 1 from rfl, hAvec, hinner3] at h
      linarith
    rw [hA.l2CondNumber_eq_div_eigenvalues, le_antisymm hmin_le hmin_ge,
      le_antisymm hmax_ge hmax_le, div_one]
  have hr0 : A.fcgResidual P b u₀ m 0 = vec3 1 1 1 := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [fcgResidual_zero, u₀, b, vec3]
  have hp0 : A.fcgDir P b u₀ m 0 = vec3 1 1 1 := by
    rw [fcgDir_eq, show (0 : ℕ) - m 0 = 0 from rfl, Finset.Ico_self, Finset.sum_empty, sub_zero]
    exact hr0
  have hu1 : A.fcgIterate P b u₀ m 1 = vec3 (3 / 13) (3 / 13) (3 / 13) := by
    rw [fcgIterate_succ, fcgIterate_zero, zero_add, hp0, hr0, hAvec, hinner3, hinner3]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hr1 : A.fcgResidual P b u₀ m 1 = vec3 (10 / 13) (7 / 13) (-17 / 13) := by
    rw [fcgResidual_eq_sub, hu1, hAvec]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [b, vec3] <;> norm_num
  have hp1 : A.fcgDir P b u₀ m 1 = vec3 (10 / 13) (7 / 13) (-17 / 13) := by
    have hm1 : m 1 = 0 := rfl
    rw [fcgDir_eq, hm1, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, sub_zero]
    exact hr1
  have hu2 : A.fcgIterate P b u₀ m 2 = vec3 (3411 / 10036) (6165 / 20072) (909 / 20072) := by
    rw [fcgIterate_succ, hu1, hp1, hr1, hAvec, hinner3, hinner3]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hr2 : A.fcgResidual P b u₀ m 2 = vec3 (6625 / 10036) (3871 / 10036) (5491 / 10036) := by
    rw [fcgResidual_eq_sub, hu2, hAvec]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [b, vec3] <;> norm_num
  have hp2 : A.fcgDir P b u₀ m 2 =
      vec3 (3033077 / 7747792) (594439 / 15495584) (-6660593 / 15495584) := by
    have hm2 : m 2 = 2 := rfl
    rw [fcgDir_eq, hm2, Nat.sub_self, show Finset.Ico 0 2 = {0, 1} by decide]
    rw [Finset.sum_pair (by decide), show P (A.fcgResidual P b u₀ m 2) = vec3 (6625 / 10036)
      (3871 / 10036) (5491 / 10036) from hr2, hp0, hp1, hAvec, hAvec, hinner3, hinner3, hinner3,
      hinner3]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hu3 : A.fcgIterate P b u₀ m 3 = vec3 (7839369927 / 22571773828)
      (180679981869 / 586866119528) (21788328933 / 586866119528) := by
    rw [fcgIterate_succ, hu2, hp2, hr2, hAvec, hinner3, hinner3]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [vec3] <;> norm_num
  have hxstar : A⁻¹.toEuclideanLin b = vec3 1 (1 / 2) (1 / 10) := by
    have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    have hinv : A.toEuclideanLin (vec3 1 (1 / 2) (1 / 10)) = b := by
      rw [hAvec]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [b, vec3]
    have h := congr_arg A⁻¹.toEuclideanLin hinv
    rw [← toEuclideanLin_mul_eq, nonsing_inv_mul A hA_det, toLpLin_one, LinearMap.id_apply] at h
    exact h.symm
  have hvec3_sub : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
    intro x₁ y₁ z₁ x₂ y₂ z₂
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [vec3]
  have he2_sq : A.energyNorm (A.fcgIterate P b u₀ m 2 - A⁻¹.toEuclideanLin b) ^ 2 =
      352319 / 652340 := by
    rw [hu2, hxstar, hvec3_sub, henorm3]
    norm_num
  have he3_sq : A.energyNorm (A.fcgIterate P b u₀ m 3 - A⁻¹.toEuclideanLin b) ^ 2 =
      10287345234911 / 19073148884660 := by
    rw [hu3, hxstar, hvec3_sub, henorm3]
    norm_num
  have hlt : ((B⁻¹ * A).l2CondNumber * notayGamma 0 - 1) /
        ((B⁻¹ * A).l2CondNumber * notayGamma 0 + 1) *
      A.energyNorm (A.fcgIterate P b u₀ m 2 - A⁻¹.toEuclideanLin b) <
      A.energyNorm (A.fcgIterate P b u₀ m 3 - A⁻¹.toEuclideanLin b) := by
    rw [hcond, notayGamma_zero, mul_one, show ((10 : ℝ) - 1) / (10 + 1) = 9 / 11 by norm_num]
    have hsq_lt : ((9 / 11 : ℝ) *
        A.energyNorm (A.fcgIterate P b u₀ m 2 - A⁻¹.toEuclideanLin b)) ^ 2 <
        A.energyNorm (A.fcgIterate P b u₀ m 3 - A⁻¹.toEuclideanLin b) ^ 2 := by
      rw [mul_pow, he2_sq, he3_sq]
      norm_num
    have h1 : (9 / 11 : ℝ) * A.energyNorm (A.fcgIterate P b u₀ m 2 - A⁻¹.toEuclideanLin b) =
        Real.sqrt (((9 / 11 : ℝ) *
          A.energyNorm (A.fcgIterate P b u₀ m 2 - A⁻¹.toEuclideanLin b)) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg (by norm_num) (A.energyNorm_nonneg _))).symm
    have h2 : A.energyNorm (A.fcgIterate P b u₀ m 3 - A⁻¹.toEuclideanLin b) =
        Real.sqrt (A.energyNorm (A.fcgIterate P b u₀ m 3 - A⁻¹.toEuclideanLin b) ^ 2) :=
      (Real.sqrt_sq (A.energyNorm_nonneg _)).symm
    rw [h1, h2]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  exact ⟨A, B, P, b, u₀, m, hA, hB, hm0, happrox, hlt⟩

end Witnesses

end Matrix
