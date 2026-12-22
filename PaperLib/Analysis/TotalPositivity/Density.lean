module

public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Topology.Instances.Matrix

import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Whitney's Density Theorem and Koteljanskii's Principal-Minor Inequality

This module establishes the topological closure of totally positive real matrices inside totally
nonnegative real matrices (Whitney's density theorem) together with Koteljanskii's submultiplicative
principal-minor inequality and its Fischer–Fan and Hadamard specializations, proved under standard
Lean axioms.

1. **Gaussian smoothing kernel (`Matrix.gaussianSmoothing`)**: the `m × m` matrix with `(i, j)`
   entry `exp (-t * (i - j)^2)` is totally positive for every `t > 0` (by diagonal scaling of the
   exponential kernel `exp ((2 * t * i) * j)`) and converges entrywise to the identity matrix as
   `t → +∞`.
2. **Whitney's density theorem**: every rectangular totally nonnegative matrix
   `A : Matrix (Fin m) (Fin n) ℝ` (`A.IsTotallyNonnegRect`) is the entrywise limit of a sequence of
   totally positive matrices, obtained by `min m n` rounds of positive `(0, 0)`-corner rank-raising
   perturbations interleaved with two-sided Gaussian smoothing. Consequently,
   `closure {A | A.IsTotallyPositive} = {A | A.IsTotallyNonnegRect}` (and in the square case
   `closure {A | A.IsTotallyPositive} = {A | A.IsTotallyNonneg}`).
3. **Koteljanskii's inequality and specializations**: for every square totally nonnegative matrix
   `A : Matrix (Fin n) (Fin n) ℝ` and all index subsets `I, J : Finset (Fin n)`,
   `det A[I ∪ J] * det A[I ∩ J] ≤ det A[I] * det A[J]`, proved first for totally positive matrices
   by Sylvester's bordered-minor condensation identity and strong induction on `#(I \ J) + #(J \ I)`
   and extended to all totally nonnegative matrices by Whitney density; specializing to `J = Iᶜ`
   and inducting gives the Fischer–Fan (`det A ≤ det A[I] * det A[Iᶜ]`) and Hadamard
   (`det A ≤ ∏ i, A i i`) inequalities.

## Main declarations

* Gaussian smoothing: `Matrix.gaussianSmoothing`, `Matrix.gaussianSmoothing_def`,
  `Matrix.gaussianSmoothing_apply`, `Matrix.isTotallyPositive_gaussianSmoothing`,
  `Matrix.isTotallyNonneg_gaussianSmoothing`, `Matrix.tendsto_gaussianSmoothing_atTop`
* Whitney's density theorem:
  `Matrix.IsTotallyNonnegRect.exists_seq_isTotallyPositive_tendsto`,
  `Matrix.IsTotallyNonnegRect.mem_closure_isTotallyPositive`,
  `Matrix.isClosed_isTotallyNonnegRect`,
  `Matrix.closure_isTotallyPositive_eq_isTotallyNonnegRect`,
  `Matrix.IsTotallyNonneg.exists_seq_isTotallyPositive_tendsto`,
  `Matrix.IsTotallyNonneg.mem_closure_isTotallyPositive`,
  `Matrix.isClosed_isTotallyNonneg`,
  `Matrix.closure_isTotallyPositive_square_eq_isTotallyNonneg`
* Principal-minor inequalities & witness:
  `Matrix.IsTotallyNonneg.det_union_mul_det_inter_le`,
  `Matrix.IsTotallyNonneg.det_le_det_mul_det_compl`,
  `Matrix.IsTotallyNonneg.det_le_prod_diag`,
  `Matrix.exists_strict_koteljanskii_finThree`

## References

* Mark Skandera, Daniel Soskin, *Permanental inequalities for totally positive matrices*,
  arXiv:2406.00963 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Gaussian smoothing kernel -/

section GaussianSmoothing

/-- The `m × m` Gaussian smoothing matrix with `(i, j)`-entry `exp (-t * (i - j)^2)`. -/
noncomputable def gaussianSmoothing (m : ℕ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦ Real.exp (-t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)

/-- Definitional unfolding of `Matrix.gaussianSmoothing`. -/
theorem gaussianSmoothing_def (m : ℕ) (t : ℝ) :
    gaussianSmoothing m t =
      Matrix.of fun i j : Fin m ↦ Real.exp (-t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) := by
  rfl

/-- Entrywise evaluation of `Matrix.gaussianSmoothing`. -/
@[simp, grind =]
theorem gaussianSmoothing_apply (m : ℕ) (t : ℝ) (i j : Fin m) :
    gaussianSmoothing m t i j = Real.exp (-t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) := by
  rfl

/-- For every `t > 0`, the Gaussian smoothing matrix `gaussianSmoothing m t` is totally
positive. -/
theorem isTotallyPositive_gaussianSmoothing {m : ℕ} {t : ℝ} (ht : 0 < t) :
    (gaussianSmoothing m t).IsTotallyPositive := by
  let d : Fin m → ℝ := fun i ↦ Real.exp (-t * ((i : ℕ) : ℝ) ^ 2)
  let E : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j : Fin m ↦ Real.exp ((2 * t * ((i : ℕ) : ℝ)) * ((j : ℕ) : ℝ))
  have hfac : gaussianSmoothing m t = diagonal d * E * diagonal d := by
    ext i j
    simp only [gaussianSmoothing_apply, diagonal_mul, mul_diagonal, d, E, of_apply,
      ← Real.exp_add]
    congr 1
    ring
  rw [hfac, isTotallyPositive_diagonal_mul_mul_diagonal_iff E (fun _ ↦ Real.exp_pos _)
    (fun _ ↦ Real.exp_pos _)]
  have hx : StrictMono (fun i : Fin m ↦ 2 * t * ((i : ℕ) : ℝ)) := fun i j hij ↦
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by positivity)
  have hy : StrictMono (fun j : Fin m ↦ ((j : ℕ) : ℝ)) := fun i j hij ↦ Nat.cast_lt.mpr hij
  exact isTotallyPositive_exp_mul hx hy

/-- For every `t > 0`, the Gaussian smoothing matrix `gaussianSmoothing m t` is totally
nonnegative. -/
theorem isTotallyNonneg_gaussianSmoothing {m : ℕ} {t : ℝ} (ht : 0 < t) :
    (gaussianSmoothing m t).IsTotallyNonneg :=
  (isTotallyPositive_gaussianSmoothing ht).isTotallyNonneg

/-- As `t → +∞`, the Gaussian smoothing matrix `gaussianSmoothing m t` converges to the `m × m`
identity matrix. -/
theorem tendsto_gaussianSmoothing_atTop (m : ℕ) :
    Tendsto (gaussianSmoothing m) atTop (𝓝 (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hpi : Tendsto (fun t : ℝ ↦ fun i j : Fin m ↦ gaussianSmoothing m t i j) atTop
      (𝓝 (fun i j : Fin m ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro j
    by_cases hij : i = j
    · subst hij
      simp [gaussianSmoothing_apply]
    · rw [one_apply_ne hij]
      have hne : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij))
      have hc : 0 < (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 := sq_pos_of_ne_zero hne
      have hexp : Tendsto (fun t : ℝ ↦ -t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) atTop atBot := by
        have hmul : Tendsto (fun t : ℝ ↦ t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) atTop atTop :=
          Filter.Tendsto.atTop_mul_const hc tendsto_id
        simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hmul
      simpa only [gaussianSmoothing_apply, Function.comp_def] using
        Real.tendsto_exp_atBot.comp hexp
  have hcont : Continuous (fun f : Fin m → Fin m → ℝ ↦ Matrix.of f) :=
    continuous_matrixOf.mpr continuous_id
  exact (hcont.tendsto _).comp hpi

end GaussianSmoothing

/-! ### 2. Whitney's density theorem -/

section WhitneyDensity

private lemma det_submatrix_add_single_zero {m' n' k : ℕ}
    (M : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ) (δ : ℝ)
    (rows : Fin (k + 1) → Fin (m' + 1)) (cols : Fin (k + 1) → Fin (n' + 1))
    (hrows : StrictMono rows) (hcols : StrictMono cols) (hr0 : rows 0 = 0) (hc0 : cols 0 = 0) :
    (((M + δ • Matrix.single 0 0 1).submatrix rows cols)).det =
      (M.submatrix rows cols).det +
        δ * (M.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ)).det := by
  let N := M + δ • Matrix.single 0 0 1
  have hsub_succ : ∀ j : Fin (k + 1),
      (N.submatrix rows cols).submatrix Fin.succ j.succAbove =
        (M.submatrix rows cols).submatrix Fin.succ j.succAbove := by
    intro j; ext a b
    have hra : rows a.succ ≠ 0 := (hr0 ▸ hrows (Fin.succ_pos a)).ne'
    simp [N, hra.symm]
  have hrow_succ : ∀ j : Fin k, (N.submatrix rows cols) 0 j.succ =
      (M.submatrix rows cols) 0 j.succ := by
    intro j
    have hcj : cols j.succ ≠ 0 := (hc0 ▸ hcols (Fin.succ_pos j)).ne'
    simp [N, hcj.symm]
  rw [det_succ_row_zero (N.submatrix rows cols), det_succ_row_zero (M.submatrix rows cols),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail :
      (∑ x : Fin k, (-1 : ℝ) ^ (x.succ : ℕ) * (N.submatrix rows cols) 0 x.succ *
          ((N.submatrix rows cols).submatrix Fin.succ x.succ.succAbove).det) =
      ∑ x : Fin k, (-1 : ℝ) ^ (x.succ : ℕ) * (M.submatrix rows cols) 0 x.succ *
          ((M.submatrix rows cols).submatrix Fin.succ x.succ.succAbove).det :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hrow_succ x, hsub_succ x.succ]
  have h00 : (N.submatrix rows cols) 0 0 = M 0 0 + δ := by simp [N, hr0, hc0]
  have hm00 : (M.submatrix rows cols) 0 0 = M 0 0 := by simp [hr0, hc0]
  have h0sub : (M.submatrix rows cols).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
      M.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := by ext a b; simp
  rw [htail, hsub_succ 0, h00, hm00, h0sub]
  simp only [Fin.val_zero, pow_zero, one_mul]
  ring

private lemma isTotallyNonnegRect_add_single_zero {m' n' : ℕ}
    {M : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ} (hM : M.IsTotallyNonnegRect)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (M + δ • Matrix.single 0 0 1).IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  cases k with
  | zero => simp [det_isEmpty]
  | succ k' =>
    by_cases h0 : rows 0 = 0 ∧ cols 0 = 0
    · rw [det_submatrix_add_single_zero M δ rows cols hrows hcols h0.1 h0.2]
      exact add_nonneg (hM hrows hcols)
        (mul_nonneg hδ (hM (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ)))
    · have heq : (M + δ • Matrix.single 0 0 1).submatrix rows cols =
          M.submatrix rows cols := by
        ext u v
        have huv : ¬(0 = rows u ∧ 0 = cols v) := by
          rintro ⟨hru, hcv⟩
          have hr0 : rows 0 = 0 :=
            le_antisymm (hru ▸ hrows.monotone (Fin.zero_le u)) (Fin.zero_le _)
          have hc0 : cols 0 = 0 :=
            le_antisymm (hcv ▸ hcols.monotone (Fin.zero_le v)) (Fin.zero_le _)
          exact h0 ⟨hr0, hc0⟩
        simp [huv]
      rw [heq]
      exact hM hrows hcols

private lemma isTotallyPositiveOfOrder_mul_of_exists_pos_minor {m n r : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsTotallyPositive) (hN : N.IsTotallyNonnegRect) (hR : R.IsTotallyPositive)
    (hex : ∀ k ≤ r, ∃ (rows₀ : Fin k → Fin m) (cols₀ : Fin k → Fin n),
      StrictMono rows₀ ∧ StrictMono cols₀ ∧ 0 < (N.submatrix rows₀ cols₀).det) :
    (L * N * R).IsTotallyNonnegRect ∧ (L * N * R).IsTotallyPositiveOfOrder r := by
  have hLN : (L * N).IsTotallyNonnegRect := hL.isTotallyNonnegRect.mul hN
  refine ⟨hLN.mul hR.isTotallyNonnegRect, fun k hk rows cols hrows hcols ↦ ?_⟩
  obtain ⟨rows₀, cols₀, hr₀, hc₀, hpos₀⟩ := hex k hk
  let I₀ : Finset (Fin m) := Finset.univ.map ⟨rows₀, hr₀.injective⟩
  let J₀ : Finset (Fin n) := Finset.univ.map ⟨cols₀, hc₀.injective⟩
  have hI₀ : I₀.card = k := by simp [I₀]
  have hJ₀ : J₀.card = k := by simp [J₀]
  have hembI : (I₀.orderEmbOfFin hI₀ : Fin k → Fin m) = rows₀ :=
    (Finset.orderEmbOfFin_unique hI₀ (fun x ↦ by simp [I₀]) hr₀).symm
  have hembJ : (J₀.orderEmbOfFin hJ₀ : Fin k → Fin n) = cols₀ :=
    (Finset.orderEmbOfFin_unique hJ₀ (fun x ↦ by simp [J₀]) hc₀).symm
  have hLN_pos : 0 < ((L * N).submatrix rows cols₀).det := by
    rw [det_submatrix_mul_eq_sum_powersetCard]
    refine Finset.sum_pos' (fun s _ ↦ mul_nonneg
      (hL.isTotallyNonnegRect hrows (s.val.orderEmbOfFin s.property).strictMono)
      (hN (s.val.orderEmbOfFin s.property).strictMono hc₀))
      ⟨⟨I₀, hI₀⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    rw [hembI]
    exact mul_pos (hL hrows hr₀) hpos₀
  rw [det_submatrix_mul_eq_sum_powersetCard]
  refine Finset.sum_pos' (fun t _ ↦ mul_nonneg
    (hLN hrows (t.val.orderEmbOfFin t.property).strictMono)
    (hR.isTotallyNonnegRect (t.val.orderEmbOfFin t.property).strictMono hcols))
    ⟨⟨J₀, hJ₀⟩, Finset.mem_univ _, ?_⟩
  dsimp only
  rw [hembJ]
  exact mul_pos hLN_pos (hR hc₀ hcols)

private noncomputable def whitneyApproxAux {m' n' : ℕ}
    (A : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ) :
    ℕ → ℕ → Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ
  | 0, _ => A
  | s + 1, k =>
    gaussianSmoothing (m' + 1) ((k : ℝ) + 1) *
      (whitneyApproxAux A s k + ((k : ℝ) + 1)⁻¹ • Matrix.single 0 0 1) *
      gaussianSmoothing (n' + 1) ((k : ℝ) + 1)

private lemma whitneyApproxAux_props {m' n' : ℕ}
    {A : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ} (hA : A.IsTotallyNonnegRect)
    (s : ℕ) (hs : s ≤ min (m' + 1) (n' + 1)) (k : ℕ) :
    (whitneyApproxAux A s k).IsTotallyNonnegRect ∧
      (whitneyApproxAux A s k).IsTotallyPositiveOfOrder s := by
  induction s with
  | zero =>
    refine ⟨hA, fun q hq _ _ _ _ ↦ ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hq
    simp [det_isEmpty]
  | succ s ih =>
    obtain ⟨hTN, hTPs⟩ := ih (Nat.le_of_succ_le hs)
    have ht : 0 < (k : ℝ) + 1 := by positivity
    have hδ : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr ht
    let M := whitneyApproxAux A s k
    let N := M + ((k : ℝ) + 1)⁻¹ • Matrix.single 0 0 1
    refine isTotallyPositiveOfOrder_mul_of_exists_pos_minor
      (isTotallyPositive_gaussianSmoothing ht)
      (isTotallyNonnegRect_add_single_zero hTN hδ.le)
      (isTotallyPositive_gaussianSmoothing ht) ?_
    intro q hq
    cases q with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, by simp [det_isEmpty]⟩
    | succ q' =>
      have hqm : q' + 1 ≤ m' + 1 := hq.trans (hs.trans (min_le_left _ _))
      have hqn : q' + 1 ≤ n' + 1 := hq.trans (hs.trans (min_le_right _ _))
      let r₀ : Fin (q' + 1) → Fin (m' + 1) := Fin.castLE hqm
      let c₀ : Fin (q' + 1) → Fin (n' + 1) := Fin.castLE hqn
      have hr₀ : StrictMono r₀ := fun a b hab ↦ hab
      have hc₀ : StrictMono c₀ := fun a b hab ↦ hab
      refine ⟨r₀, c₀, hr₀, hc₀, ?_⟩
      change 0 < (N.submatrix r₀ c₀).det
      rw [det_submatrix_add_single_zero M _ r₀ c₀ hr₀ hc₀ rfl rfl]
      exact add_pos_of_nonneg_of_pos (hTN hr₀ hc₀)
        (mul_pos hδ (hTPs (Nat.succ_le_succ_iff.mp hq)
          (hr₀.comp Fin.strictMono_succ) (hc₀.comp Fin.strictMono_succ)))

private lemma tendsto_whitneyApproxAux {m' n' : ℕ}
    (A : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ) (s : ℕ) :
    Tendsto (whitneyApproxAux A s) atTop (𝓝 A) := by
  induction s with
  | zero => exact tendsto_const_nhds
  | succ s ih =>
    have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hL : Tendsto (fun k : ℕ ↦ gaussianSmoothing (m' + 1) ((k : ℝ) + 1)) atTop (𝓝 1) :=
      (tendsto_gaussianSmoothing_atTop (m' + 1)).comp ht
    have hR : Tendsto (fun k : ℕ ↦ gaussianSmoothing (n' + 1) ((k : ℝ) + 1)) atTop (𝓝 1) :=
      (tendsto_gaussianSmoothing_atTop (n' + 1)).comp ht
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht
    have hsmul : Tendsto
        (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ •
          (Matrix.single 0 0 1 : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ))
        atTop (𝓝 0) := by
      simpa using hinv.smul_const (Matrix.single 0 0 1 : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ)
    have hmid : Tendsto
        (fun k : ℕ ↦ whitneyApproxAux A s k +
          ((k : ℝ) + 1)⁻¹ • (Matrix.single 0 0 1 : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ))
        atTop (𝓝 A) := by
      simpa using ih.add hsmul
    have hmul1 : Tendsto
        (fun k : ℕ ↦ gaussianSmoothing (m' + 1) ((k : ℝ) + 1) *
          (whitneyApproxAux A s k + ((k : ℝ) + 1)⁻¹ • Matrix.single 0 0 1))
        atTop (𝓝 A) := by
      simpa only [Function.comp_def, Matrix.one_mul] using
        ((continuous_fst.matrix_mul continuous_snd).tendsto
          ((1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ), A)).comp (hL.prodMk_nhds hmid)
    simpa only [Function.comp_def, Matrix.mul_one, whitneyApproxAux] using
      ((continuous_fst.matrix_mul continuous_snd).tendsto
        (A, (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℝ))).comp (hmul1.prodMk_nhds hR)

/-- **Whitney's density theorem (sequential rectangular form, 1952)**: every totally nonnegative
`m × n` real matrix is the limit of a sequence of totally positive `m × n` real matrices. -/
theorem IsTotallyNonnegRect.exists_seq_isTotallyPositive_tendsto {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyNonnegRect) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ k, (B k).IsTotallyPositive) ∧ Tendsto B atTop (𝓝 A) := by
  cases m with
  | zero =>
    refine ⟨fun _ ↦ A, fun _ ↦ (isTotallyPositive_iff_ofOrder (r := 0) A (by simp)).mpr ?_,
      tendsto_const_nhds⟩
    intro q hq _ _ _ _
    obtain rfl := Nat.eq_zero_of_le_zero hq
    simp [det_isEmpty]
  | succ m' =>
    cases n with
    | zero =>
      refine ⟨fun _ ↦ A, fun _ ↦ (isTotallyPositive_iff_ofOrder (r := 0) A (by simp)).mpr ?_,
        tendsto_const_nhds⟩
      intro q hq _ _ _ _
      obtain rfl := Nat.eq_zero_of_le_zero hq
      simp [det_isEmpty]
    | succ n' =>
      refine ⟨whitneyApproxAux A (min (m' + 1) (n' + 1)), fun k ↦ ?_,
        tendsto_whitneyApproxAux A _⟩
      exact (isTotallyPositive_iff_ofOrder _ le_rfl).mpr
        (whitneyApproxAux_props hA _ le_rfl k).2

/-- Every rectangular totally nonnegative real matrix belongs to the topological closure of the set
of totally positive matrices. -/
theorem IsTotallyNonnegRect.mem_closure_isTotallyPositive {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyNonnegRect) :
    A ∈ closure {B : Matrix (Fin m) (Fin n) ℝ | B.IsTotallyPositive} := by
  obtain ⟨B, hB, hlim⟩ := hA.exists_seq_isTotallyPositive_tendsto
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hB)

/-- The set of rectangular totally nonnegative `m × n` real matrices is closed. -/
theorem isClosed_isTotallyNonnegRect (m n : ℕ) :
    IsClosed {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegRect} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegRect} =
      ⋂ (k : ℕ) (rows : Fin k → Fin m) (cols : Fin k → Fin n)
        (_ : StrictMono rows) (_ : StrictMono cols),
        {A : Matrix (Fin m) (Fin n) ℝ | 0 ≤ (A.submatrix rows cols).det} := by
    ext A; simp [isTotallyNonnegRect_def]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun rows ↦ isClosed_iInter fun cols ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((continuous_id.matrix_submatrix rows cols).matrix_det)

/-- **Whitney's density theorem (topological closure rectangular form, 1952)**: the closure of the
set of totally positive `m × n` real matrices is the set of totally nonnegative `m × n` real
matrices. -/
theorem closure_isTotallyPositive_eq_isTotallyNonnegRect (m n : ℕ) :
    closure {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyPositive} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsTotallyNonnegRect} :=
  Set.Subset.antisymm
    (closure_minimal (fun _ hA ↦ hA.isTotallyNonnegRect) (isClosed_isTotallyNonnegRect m n))
    (fun _ hA ↦ hA.mem_closure_isTotallyPositive)

/-- **Whitney's density theorem (sequential square form)**: every square totally nonnegative real
matrix is the limit of a sequence of totally positive matrices. -/
theorem IsTotallyNonneg.exists_seq_isTotallyPositive_tendsto {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTotallyNonneg) :
    ∃ B : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ k, (B k).IsTotallyPositive) ∧ Tendsto B atTop (𝓝 A) :=
  IsTotallyNonnegRect.exists_seq_isTotallyPositive_tendsto hA

/-- Every square totally nonnegative real matrix belongs to the closure of the set of totally
positive matrices. -/
theorem IsTotallyNonneg.mem_closure_isTotallyPositive {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTotallyNonneg) :
    A ∈ closure {B : Matrix (Fin n) (Fin n) ℝ | B.IsTotallyPositive} :=
  IsTotallyNonnegRect.mem_closure_isTotallyPositive hA

/-- The set of `n × n` totally nonnegative real matrices is closed. -/
theorem isClosed_isTotallyNonneg (n : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.IsTotallyNonneg} :=
  isClosed_isTotallyNonnegRect n n

/-- **Whitney's density theorem (topological closure square form)**: the closure of the set of
`n × n` totally positive real matrices is the set of `n × n` totally nonnegative real matrices. -/
theorem closure_isTotallyPositive_square_eq_isTotallyNonneg (n : ℕ) :
    closure {A : Matrix (Fin n) (Fin n) ℝ | A.IsTotallyPositive} =
      {A : Matrix (Fin n) (Fin n) ℝ | A.IsTotallyNonneg} :=
  closure_isTotallyPositive_eq_isTotallyNonnegRect n n

end WhitneyDensity

/-! ### 3. Koteljanskii's inequality and Fischer–Fan / Hadamard specializations -/

section Koteljanskii

private def pMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det

private lemma pMinor_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTotallyPositive)
    (S : Finset (Fin n)) : 0 < pMinor A S :=
  hA (S.orderEmbOfFin rfl).strictMono (S.orderEmbOfFin rfl).strictMono

private lemma exists_perm_border_insert {n m : ℕ} (K : Finset (Fin n)) (hK : K.card = m)
    {w : Fin n} (hw : w ∉ K) (hKw : (insert w K).card = m + 1) :
    ∃ σ : Equiv.Perm (Fin (m + 1)),
      (Sum.elim (K.orderEmbOfFin hK) (fun _ : Fin 1 ↦ w)) =
        ((insert w K).orderEmbOfFin hKw) ∘ σ ∘ finSumFinEquiv := by
  let g : Fin m ⊕ Fin 1 → Fin n := Sum.elim (K.orderEmbOfFin hK) (fun _ : Fin 1 ↦ w)
  let f : Fin (m + 1) → Fin n := (insert w K).orderEmbOfFin hKw
  have hg_inj : Function.Injective g := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl ((K.orderEmbOfFin hK).injective hab)
    · exfalso
      have hmem : K.orderEmbOfFin hK a ∈ K := Finset.orderEmbOfFin_mem K hK a
      change K.orderEmbOfFin hK a = w at hab
      exact hw (hab ▸ hmem)
    · exfalso
      have hmem : K.orderEmbOfFin hK b ∈ K := Finset.orderEmbOfFin_mem K hK b
      change w = K.orderEmbOfFin hK b at hab
      exact hw (hab.symm ▸ hmem)
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  have hrange : ∀ z : Fin n,
      z ∈ Set.range (g ∘ finSumFinEquiv.symm) ↔ z ∈ Set.range f := by
    intro z
    have hsurj : z ∈ Set.range (g ∘ finSumFinEquiv.symm) ↔ z ∈ Set.range g :=
      ⟨fun ⟨u, hu⟩ ↦ ⟨finSumFinEquiv.symm u, hu⟩,
        fun ⟨v, hv⟩ ↦ ⟨finSumFinEquiv v, by simpa using hv⟩⟩
    rw [hsurj]
    simp only [Set.mem_range, g, f, Finset.range_orderEmbOfFin, Finset.mem_coe,
      Finset.mem_insert]
    constructor
    · rintro ⟨a | a, rfl⟩
      · exact Or.inr (Finset.orderEmbOfFin_mem K hK a)
      · exact Or.inl rfl
    · rintro (rfl | hz)
      · exact ⟨Sum.inr 0, rfl⟩
      · have hmem : z ∈ Set.range (K.orderEmbOfFin hK) := by rwa [Finset.range_orderEmbOfFin]
        obtain ⟨a, rfl⟩ := hmem
        exact ⟨Sum.inl a, rfl⟩
  let eg : Fin (m + 1) ≃ Set.range (g ∘ finSumFinEquiv.symm) :=
    Equiv.ofInjective (g ∘ finSumFinEquiv.symm) (hg_inj.comp finSumFinEquiv.symm.injective)
  let ef : Fin (m + 1) ≃ Set.range f :=
    Equiv.ofInjective f ((insert w K).orderEmbOfFin hKw).injective
  let er : Set.range (g ∘ finSumFinEquiv.symm) ≃ Set.range f :=
    ⟨fun u ↦ ⟨u.val, (hrange u.val).mp u.property⟩, fun u ↦ ⟨u.val, (hrange u.val).mpr u.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ : Equiv.Perm (Fin (m + 1)) := (eg.trans er).trans ef.symm
  refine ⟨σ, funext fun x ↦ ?_⟩
  have hx : f (σ (finSumFinEquiv x)) = (eg (finSumFinEquiv x) : Fin n) := by
    change (ef (ef.symm (er (eg (finSumFinEquiv x)))) : Fin n) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have heg : (eg (finSumFinEquiv x) : Fin n) = g x := by
    change (g ∘ finSumFinEquiv.symm) (finSumFinEquiv x) = g x
    simp
  exact (hx.trans heg).symm

private lemma det_fromBlocks_border_eq_sign_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Finset (Fin n)) (hK : K.card = m) {w₁ w₂ : Fin n}
    (f₁ : Fin (m + 1) → Fin n) (σ₁ : Equiv.Perm (Fin (m + 1)))
    (h₁ : Sum.elim (K.orderEmbOfFin hK) (fun _ : Fin 1 ↦ w₁) = f₁ ∘ σ₁ ∘ finSumFinEquiv)
    (f₂ : Fin (m + 1) → Fin n) (σ₂ : Equiv.Perm (Fin (m + 1)))
    (h₂ : Sum.elim (K.orderEmbOfFin hK) (fun _ : Fin 1 ↦ w₂) = f₂ ∘ σ₂ ∘ finSumFinEquiv) :
    (fromBlocks (A.submatrix (K.orderEmbOfFin hK) (K.orderEmbOfFin hK))
      (of fun r (_ : Fin 1) ↦ A (K.orderEmbOfFin hK r) w₂)
      (of fun (_ : Fin 1) s ↦ A w₁ (K.orderEmbOfFin hK s))
      (of fun (_ _ : Fin 1) ↦ A w₁ w₂)).det =
      (Equiv.Perm.sign σ₁ : ℝ) * (Equiv.Perm.sign σ₂ : ℝ) *
        (A.submatrix f₁ f₂).det := by
  have hblk : fromBlocks (A.submatrix (K.orderEmbOfFin hK) (K.orderEmbOfFin hK))
      (of fun r (_ : Fin 1) ↦ A (K.orderEmbOfFin hK r) w₂)
      (of fun (_ : Fin 1) s ↦ A w₁ (K.orderEmbOfFin hK s))
      (of fun (_ _ : Fin 1) ↦ A w₁ w₂) =
      (((A.submatrix f₁ f₂).submatrix id σ₂).submatrix σ₁ id).submatrix
        finSumFinEquiv finSumFinEquiv := by
    have hfb : fromBlocks (A.submatrix (K.orderEmbOfFin hK) (K.orderEmbOfFin hK))
        (of fun r (_ : Fin 1) ↦ A (K.orderEmbOfFin hK r) w₂)
        (of fun (_ : Fin 1) s ↦ A w₁ (K.orderEmbOfFin hK s))
        (of fun (_ _ : Fin 1) ↦ A w₁ w₂) =
        A.submatrix (Sum.elim (K.orderEmbOfFin hK) (fun _ : Fin 1 ↦ w₁))
          (Sum.elim (K.orderEmbOfFin hK) (fun _ : Fin 1 ↦ w₂)) := by
      ext (r | r) (s | s) <;> simp
    rw [hfb, h₁, h₂]
    rfl
  rw [hblk, det_submatrix_equiv_self, det_permute, det_permute']
  ring

private lemma insert_inter_of_sdiff_singleton {n : ℕ} {I J : Finset (Fin n)} {x : Fin n}
    (hIJ : I \ J = {x}) : insert x (I ∩ J) = I := by
  have hxI : x ∈ I := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self x)).1
  ext z; simp only [Finset.mem_insert, Finset.mem_inter]
  refine ⟨by rintro (rfl | ⟨hzI, _⟩) <;> assumption, fun hzI ↦ ?_⟩
  by_cases hzJ : z ∈ J
  · exact Or.inr ⟨hzI, hzJ⟩
  · exact Or.inl (Finset.mem_singleton.mp (hIJ ▸ Finset.mem_sdiff.mpr ⟨hzI, hzJ⟩))

private lemma det_submatrix_orderEmb_eq_pMinor {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {T S : Finset (Fin n)} (hT : T.card = k) (hTS : T = S) :
    (A.submatrix (T.orderEmbOfFin hT) (T.orderEmbOfFin hT)).det = pMinor A S := by
  let e : Fin S.card ≃ Fin k := finCongr (by rw [← hTS, hT])
  have hemb : ((T.orderEmbOfFin hT : Fin k → Fin n) ∘ e) = S.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl (fun a ↦ hTS.subset (Finset.orderEmbOfFin_mem T hT (e a)))
      ((T.orderEmbOfFin hT).strictMono.comp fun _ _ huv ↦ huv)
  have hsub : (A.submatrix (T.orderEmbOfFin hT) (T.orderEmbOfFin hT)).submatrix e e =
      A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl) := by ext a b; simp [← hemb]
  rw [← det_submatrix_equiv_self e, hsub]; rfl

private lemma isTotallyPositive_koteljanskii_card_one_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) {I J : Finset (Fin n)} {x y : Fin n}
    (hIJ : I \ J = {x}) (hJI : J \ I = {y}) (hxy : x < y) :
    pMinor A (I ∪ J) * pMinor A (I ∩ J) < pMinor A I * pMinor A J := by
  have hxI : x ∈ I := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self x)).1
  have hxJ : x ∉ J := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self x)).2
  have hyJ : y ∈ J := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self y)).1
  have hyI : y ∉ I := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self y)).2
  let K := I ∩ J
  let U := I ∪ J
  have hxK : x ∉ K := fun h ↦ hxJ (Finset.mem_inter.mp h).2
  have hyK : y ∉ K := fun h ↦ hyI (Finset.mem_inter.mp h).1
  have hI_eq : insert x K = I := insert_inter_of_sdiff_singleton hIJ
  have hJ_eq : insert y K = J := by
    simpa only [K, Finset.inter_comm] using insert_inter_of_sdiff_singleton hJI
  have hU_eq : insert x (insert y K) = U := by ext z; simp [U, ← hI_eq, ← hJ_eq]; tauto
  let m := K.card
  have hKx : (insert x K).card = m + 1 := Finset.card_insert_of_notMem hxK
  have hKy : (insert y K).card = m + 1 := Finset.card_insert_of_notMem hyK
  have hU_card : U.card = m + 2 := by
    rw [← hU_eq, Finset.card_insert_of_notMem (by simp [hxy.ne, hxK]), hKy]
  let eU : Fin U.card ↪o Fin n := U.orderEmbOfFin rfl
  let M : Matrix (Fin U.card) (Fin U.card) ℝ := A.submatrix eU eU
  let S : Finset (Fin U.card) := Finset.univ.filter (fun u ↦ eU u ∈ K)
  obtain ⟨ux, hux⟩ : ∃ u : Fin U.card, eU u = x := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_union_left J hxI
  obtain ⟨uy, huy⟩ : ∃ u : Fin U.card, eU u = y := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact Finset.mem_union_right I hyJ
  have huxy : ux < uy := eU.lt_iff_lt.mp (by simpa [hux, huy] using hxy)
  have hSc_eq : Sᶜ = {ux, uy} := by
    ext u; simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have huU : eU u ∈ insert x (insert y K) := hU_eq.symm ▸ Finset.orderEmbOfFin_mem U rfl u
    rw [Finset.mem_insert, Finset.mem_insert] at huU
    refine ⟨fun hnK ↦ ?_, by rintro (rfl | rfl) <;> [rwa [hux]; rwa [huy]]⟩
    rcases huU with h1 | h2 | h3
    · exact Or.inl (eU.injective (h1.trans hux.symm))
    · exact Or.inr (eU.injective (h2.trans huy.symm))
    · exact (hnK h3).elim
  have hSc_card : Sᶜ.card = 2 := by rw [hSc_eq, Finset.card_pair huxy.ne]
  have hS_card : S.card = m := by
    have hsum := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hsum; omega
  have heU_S_apply : ∀ a : Fin m, eU (S.orderEmbOfFin hS_card a) = K.orderEmbOfFin rfl a :=
    congrFun (Finset.orderEmbOfFin_unique rfl
      (fun a ↦ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS_card a)).2)
      (eU.strictMono.comp (S.orderEmbOfFin hS_card).strictMono))
  have hSc_card' : Sᶜ.card = U.card - m := by omega
  let e2 : Fin 2 ≃ Fin (U.card - m) := finCongr (by omega)
  have hSc_emb : ((fun i : Fin 2 ↦ if i = 0 then ux else uy) ∘ e2.symm :
      Fin (U.card - m) → Fin U.card) = Sᶜ.orderEmbOfFin hSc_card' := by
    refine Finset.orderEmbOfFin_unique hSc_card' (fun i ↦ ?_) (fun a b hab ↦ ?_)
    · rw [hSc_eq]; by_cases hi : e2.symm i = 0 <;> simp [hi]
    · have hab' : e2.symm a < e2.symm b := hab
      generalize hu : e2.symm a = u at hab' ⊢; generalize hv : e2.symm b = v at hab' ⊢
      fin_cases u <;> fin_cases v <;> simp_all
  have hc0 : eU (Sᶜ.orderEmbOfFin hSc_card' (e2 0)) = x := by
    rw [congrFun hSc_emb.symm (e2 0)]; simpa using hux
  have hc1 : eU (Sᶜ.orderEmbOfFin hSc_card' (e2 1)) = y := by
    rw [congrFun hSc_emb.symm (e2 1)]; simpa using huy
  have hsyl := det_sylvesterBordered M S hS_card (by omega)
  have hMS : M.submatrix (S.orderEmbOfFin hS_card) (S.orderEmbOfFin hS_card) =
      A.submatrix (K.orderEmbOfFin rfl) (K.orderEmbOfFin rfl) := by ext a b; simp [M, heU_S_apply]
  rw [hMS, show U.card - m - 1 = 1 by omega, pow_one,
    ← det_submatrix_equiv_self e2 (sylvesterBordered M S hS_card), det_fin_two] at hsyl
  obtain ⟨σx, hσx⟩ := exists_perm_border_insert K rfl hxK hKx
  obtain ⟨σy, hσy⟩ := exists_perm_border_insert K rfl hyK hKy
  let fx : Fin (m + 1) → Fin n := (insert x K).orderEmbOfFin hKx
  let fy : Fin (m + 1) → Fin n := (insert y K).orderEmbOfFin hKy
  have hentry : ∀ u v : Fin 2,
      ((sylvesterBordered M S hS_card).submatrix e2 e2) u v =
      (if u.val = 0 then (Equiv.Perm.sign σx : ℝ) else (Equiv.Perm.sign σy : ℝ)) *
      (if v.val = 0 then (Equiv.Perm.sign σx : ℝ) else (Equiv.Perm.sign σy : ℝ)) *
      (A.submatrix (if u.val = 0 then fx else fy) (if v.val = 0 then fx else fy)).det := by
    intro u v; rw [submatrix_apply, sylvesterBordered_apply]
    have hr_col : ∀ r : Fin m, M (S.orderEmbOfFin hS_card r) (Sᶜ.orderEmbOfFin hSc_card' (e2 v)) =
        A (K.orderEmbOfFin rfl r) (eU (Sᶜ.orderEmbOfFin hSc_card' (e2 v))) := fun _ ↦ by
      simp [M, heU_S_apply]
    have hr_row : ∀ s : Fin m, M (Sᶜ.orderEmbOfFin hSc_card' (e2 u)) (S.orderEmbOfFin hS_card s) =
        A (eU (Sᶜ.orderEmbOfFin hSc_card' (e2 u))) (K.orderEmbOfFin rfl s) := fun _ ↦ by
      simp [M, heU_S_apply]
    simp only [hMS, hr_col, hr_row]
    fin_cases u <;> fin_cases v
    · simp only [Fin.zero_eta, ↓reduceIte, M, submatrix_apply, hc0]
      exact det_fromBlocks_border_eq_sign_mul A K rfl fx σx hσx fx σx hσx
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero, M, submatrix_apply, hc0, hc1]
      exact det_fromBlocks_border_eq_sign_mul A K rfl fx σx hσx fy σy hσy
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta, M, submatrix_apply, hc0, hc1]
      exact det_fromBlocks_border_eq_sign_mul A K rfl fy σy hσy fx σx hσx
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, M, submatrix_apply, hc1]
      exact det_fromBlocks_border_eq_sign_mul A K rfl fy σy hσy fy σy hσy
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0] at hsyl
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hsyl
  set sx : ℝ := (Equiv.Perm.sign σx : ℝ)
  set sy : ℝ := (Equiv.Perm.sign σy : ℝ)
  have hsqx : sx * sx = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σx) with h | h <;> simp [sx, h]
  have hsqy : sy * sy = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σy) with h | h <;> simp [sy, h]
  have hprod : (sx * sy) * (sy * sx) = 1 := by
    calc (sx * sy) * (sy * sx) = (sx * sx) * (sy * sy) := by ring
      _ = 1 := by rw [hsqx, hsqy, one_mul]
  have hfx_eq : (A.submatrix fx fx).det = pMinor A I :=
    det_submatrix_orderEmb_eq_pMinor A hKx hI_eq
  have hfy_eq : (A.submatrix fy fy).det = pMinor A J :=
    det_submatrix_orderEmb_eq_pMinor A hKy hJ_eq
  have hid : pMinor A U * pMinor A K =
      pMinor A I * pMinor A J - (A.submatrix fx fy).det * (A.submatrix fy fx).det := by
    change M.det * (A.submatrix (K.orderEmbOfFin rfl) (K.orderEmbOfFin rfl)).det = _
    rw [mul_comm M.det _, ← hsyl, hsqx, hsqy, one_mul, one_mul, hfx_eq, hfy_eq]
    calc pMinor A I * pMinor A J -
          (sx * sy * (A.submatrix fx fy).det) * (sy * sx * (A.submatrix fy fx).det)
        = pMinor A I * pMinor A J - ((sx * sy) * (sy * sx)) *
            ((A.submatrix fx fy).det * (A.submatrix fy fx).det) := by ring
      _ = pMinor A I * pMinor A J - (A.submatrix fx fy).det * (A.submatrix fy fx).det := by
            rw [hprod, one_mul]
  have hpos_off : 0 < (A.submatrix fx fy).det * (A.submatrix fy fx).det :=
    mul_pos (hA ((insert x K).orderEmbOfFin hKx).strictMono
        ((insert y K).orderEmbOfFin hKy).strictMono)
      (hA ((insert y K).orderEmbOfFin hKy).strictMono
        ((insert x K).orderEmbOfFin hKx).strictMono)
  linarith

private lemma isTotallyPositive_koteljanskii_card_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) {I J : Finset (Fin n)}
    (hIJ : (I \ J).card = 1) (hJI : (J \ I).card = 1) :
    pMinor A (I ∪ J) * pMinor A (I ∩ J) < pMinor A I * pMinor A J := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hIJ
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hJI
  have hne : x ≠ y := by
    rintro rfl
    exact (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
      (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self x)).1
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact isTotallyPositive_koteljanskii_card_one_lt hA hx hy hxy
  · have hsym := isTotallyPositive_koteljanskii_card_one_lt hA hy hx hyx
    rwa [Finset.union_comm, Finset.inter_comm, mul_comm (pMinor A J)] at hsym

private lemma isTotallyPositive_koteljanskii_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) {I J : Finset (Fin n)} (d : ℕ)
    (hd : (I \ J).card + (J \ I).card = d) (hI : 2 ≤ (I \ J).card)
    (ih : ∀ d' < d, ∀ I₁ J₁ : Finset (Fin n), (I₁ \ J₁).card + (J₁ \ I₁).card = d' →
      pMinor A (I₁ ∪ J₁) * pMinor A (I₁ ∩ J₁) ≤ pMinor A I₁ * pMinor A J₁) :
    pMinor A (I ∪ J) * pMinor A (I ∩ J) ≤ pMinor A I * pMinor A J := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (I \ J).card)
  obtain ⟨haI, haJ⟩ := Finset.mem_sdiff.mp ha
  let I' := I.erase a
  have h1_union : (I' ∪ J) ∪ I = I ∪ J := by
    ext z; simp only [I', Finset.mem_union, Finset.mem_erase]; tauto
  have h1_inter : (I' ∪ J) ∩ I = I' := by
    ext z; simp only [I', Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨(⟨hne, hzI⟩ | hzJ), hzI'⟩
      · exact ⟨hne, hzI⟩
      · exact ⟨fun hza ↦ haJ (hza ▸ hzJ), hzI'⟩
    · rintro ⟨hne, hzI⟩
      exact ⟨Or.inl ⟨hne, hzI⟩, hzI⟩
  have h1_sdiff1 : (I' ∪ J) \ I = J \ I := by
    ext z; simp only [I', Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]; tauto
  have h1_sdiff2 : I \ (I' ∪ J) = {a} := by
    ext z
    simp only [I', Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hzI, hnot⟩
      by_contra hza
      exact hnot (Or.inl ⟨hza, hzI⟩)
    · rintro rfl
      exact ⟨haI, by simp [haJ]⟩
  have h2_inter : I' ∩ J = I ∩ J := by
    ext z; simp only [I', Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hzI⟩, hzJ⟩ ↦ ⟨hzI, hzJ⟩,
      fun ⟨hzI, hzJ⟩ ↦ ⟨⟨fun hza ↦ haJ (hza ▸ hzJ), hzI⟩, hzJ⟩⟩
  have h2_sdiff1 : I' \ J = (I \ J).erase a := by
    ext z; simp only [I', Finset.mem_sdiff, Finset.mem_erase]; tauto
  have h2_sdiff2 : J \ I' = J \ I := by
    ext z; simp only [I', Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨fun ⟨hzJ, hn⟩ ↦ ⟨hzJ, fun hzI ↦ hn ⟨fun hza ↦ haJ (hza ▸ hzJ), hzI⟩⟩,
      fun ⟨hzJ, hnI⟩ ↦ ⟨hzJ, fun ⟨_, hzI⟩ ↦ hnI hzI⟩⟩
  have hd1 : ((I' ∪ J) \ I).card + (I \ (I' ∪ J)).card < d := by
    rw [h1_sdiff1, h1_sdiff2, Finset.card_singleton]; omega
  have hd2 : (I' \ J).card + (J \ I').card < d := by
    rw [h2_sdiff1, h2_sdiff2, Finset.card_erase_of_mem ha]; omega
  have hle1 := ih _ hd1 (I' ∪ J) I rfl
  rw [h1_union, h1_inter] at hle1
  have hle2 := ih _ hd2 I' J rfl
  rw [h2_inter] at hle2
  have hpos_I' := pMinor_pos hA I'
  have hpos_I := pMinor_pos hA I
  have hpos_inter := pMinor_pos hA (I ∩ J)
  have hmul : (pMinor A (I ∪ J) * pMinor A (I ∩ J)) * pMinor A I' ≤
      (pMinor A I * pMinor A J) * pMinor A I' := calc
    (pMinor A (I ∪ J) * pMinor A (I ∩ J)) * pMinor A I'
        = (pMinor A (I ∪ J) * pMinor A I') * pMinor A (I ∩ J) := by ring
      _ ≤ (pMinor A (I' ∪ J) * pMinor A I) * pMinor A (I ∩ J) :=
          mul_le_mul_of_nonneg_right hle1 hpos_inter.le
      _ = (pMinor A (I' ∪ J) * pMinor A (I ∩ J)) * pMinor A I := by ring
      _ ≤ (pMinor A I' * pMinor A J) * pMinor A I :=
          mul_le_mul_of_nonneg_right hle2 hpos_I.le
      _ = (pMinor A I * pMinor A J) * pMinor A I' := by ring
  exact le_of_mul_le_mul_right hmul hpos_I'

private lemma isTotallyPositive_koteljanskii {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) (I J : Finset (Fin n)) :
    pMinor A (I ∪ J) * pMinor A (I ∩ J) ≤ pMinor A I * pMinor A J := by
  have haux : ∀ (d : ℕ) (I₁ J₁ : Finset (Fin n)), (I₁ \ J₁).card + (J₁ \ I₁).card = d →
      pMinor A (I₁ ∪ J₁) * pMinor A (I₁ ∩ J₁) ≤ pMinor A I₁ * pMinor A J₁ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro I₁ J₁ hd
      by_cases hc1 : (I₁ \ J₁).card = 0
      · have hsub : I₁ ⊆ J₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc1)
        rw [Finset.union_eq_right.mpr hsub, Finset.inter_eq_left.mpr hsub, mul_comm]
      · by_cases hc2 : (J₁ \ I₁).card = 0
        · have hsub : J₁ ⊆ I₁ :=
            Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc2)
          rw [Finset.union_eq_left.mpr hsub, Finset.inter_eq_right.mpr hsub]
        · by_cases hboth1 : (I₁ \ J₁).card = 1 ∧ (J₁ \ I₁).card = 1
          · exact (isTotallyPositive_koteljanskii_card_one hA hboth1.1 hboth1.2).le
          · by_cases hge2 : 2 ≤ (I₁ \ J₁).card
            · exact isTotallyPositive_koteljanskii_step hA d hd hge2 ih
            · have hge2' : 2 ≤ (J₁ \ I₁).card := by omega
              have hsym := isTotallyPositive_koteljanskii_step hA d (by omega) hge2' ih
              rwa [Finset.union_comm, Finset.inter_comm, mul_comm (pMinor A J₁)] at hsym
  exact haux _ I J rfl

private lemma continuous_pMinor {n : ℕ} (S : Finset (Fin n)) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ pMinor A S) :=
  (continuous_id.matrix_submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).matrix_det

/-- **Koteljanskii's inequality (1953/1963)**: for every `n × n` totally nonnegative real matrix
`A` and all index subsets `I, J ⊆ Fin n`,
`det A[I ∪ J] * det A[I ∩ J] ≤ det A[I] * det A[J]`. -/
theorem IsTotallyNonneg.det_union_mul_det_inter_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (I J : Finset (Fin n)) :
    (A.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).det *
        (A.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).det ≤
      (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).det *
        (A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).det := by
  obtain ⟨B, hB_tp, hB_lim⟩ := hA.exists_seq_isTotallyPositive_tendsto
  have hLHS : Tendsto (fun k ↦ pMinor (B k) (I ∪ J) * pMinor (B k) (I ∩ J))
      atTop (𝓝 (pMinor A (I ∪ J) * pMinor A (I ∩ J))) :=
    (((continuous_pMinor (I ∪ J)).tendsto A).comp hB_lim).mul
      (((continuous_pMinor (I ∩ J)).tendsto A).comp hB_lim)
  have hRHS : Tendsto (fun k ↦ pMinor (B k) I * pMinor (B k) J)
      atTop (𝓝 (pMinor A I * pMinor A J)) :=
    (((continuous_pMinor I).tendsto A).comp hB_lim).mul
      (((continuous_pMinor J).tendsto A).comp hB_lim)
  exact le_of_tendsto_of_tendsto hLHS hRHS
    (Filter.Eventually.of_forall fun k ↦ isTotallyPositive_koteljanskii (hB_tp k) I J)

/-- **Fischer–Fan principal-minor inequality for totally nonnegative matrices (Carlson 1967)**:
for every `n × n` totally nonnegative real matrix `A` and every subset `I ⊆ Fin n`,
`det A ≤ det A[I] * det A[Iᶜ]`. -/
theorem IsTotallyNonneg.det_le_det_mul_det_compl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (I : Finset (Fin n)) :
    A.det ≤ (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).det *
      (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).det := by
  have hkot : pMinor A (I ∪ Iᶜ) * pMinor A (I ∩ Iᶜ) ≤ pMinor A I * pMinor A Iᶜ :=
    hA.det_union_mul_det_inter_le I Iᶜ
  rw [Finset.union_compl, Finset.inter_compl] at hkot
  have huniv : pMinor A Finset.univ = A.det := by
    let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := finCongr (Finset.card_fin n)
    have hemb : ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl :
        Fin (Finset.univ : Finset (Fin n)).card → Fin n) = e :=
      (Finset.orderEmbOfFin_unique rfl (fun _ ↦ Finset.mem_univ _) fun a b hab ↦ hab).symm
    change (A.submatrix ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)
      ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)).det = A.det
    rw [hemb, det_submatrix_equiv_self]
  have hempty : pMinor A ∅ = 1 := by
    have : IsEmpty (Fin (∅ : Finset (Fin n)).card) := by simp
    exact det_isEmpty
  rw [huniv, hempty, mul_one] at hkot
  exact hkot

private lemma pMinor_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n) :
    pMinor A {x} = A x x := by
  let e0 : Fin 1 ≃ Fin ({x} : Finset (Fin n)).card := finCongr (Finset.card_singleton x).symm
  have hemb : ∀ u : Fin 1, ({x} : Finset (Fin n)).orderEmbOfFin rfl (e0 u) = x := fun u ↦
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {x} rfl (e0 u))
  have hsub : (A.submatrix (({x} : Finset (Fin n)).orderEmbOfFin rfl)
      (({x} : Finset (Fin n)).orderEmbOfFin rfl)).submatrix e0 e0 =
      of fun (_ _ : Fin 1) ↦ A x x := by
    ext u v; simp [hemb]
  change (A.submatrix (({x} : Finset (Fin n)).orderEmbOfFin rfl)
    (({x} : Finset (Fin n)).orderEmbOfFin rfl)).det = A x x
  rw [← det_submatrix_equiv_self e0, hsub, det_fin_one]
  rfl

private lemma pMinor_compl_zero {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    pMinor A ({0} : Finset (Fin (m + 1)))ᶜ = (A.submatrix Fin.succ Fin.succ).det := by
  have hc_card : (({0} : Finset (Fin (m + 1)))ᶜ).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
  let ec : Fin (({0} : Finset (Fin (m + 1)))ᶜ).card ≃ Fin m := finCongr hc_card
  have hemb : (Fin.succ ∘ ec : Fin (({0} : Finset (Fin (m + 1)))ᶜ).card → Fin (m + 1)) =
      (({0} : Finset (Fin (m + 1)))ᶜ).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl (fun i ↦ by simp [Fin.succ_ne_zero])
      (Fin.strictMono_succ.comp fun a b hab ↦ hab)
  have hsub : (A.submatrix Fin.succ Fin.succ).submatrix ec ec =
      A.submatrix ((({0} : Finset (Fin (m + 1)))ᶜ).orderEmbOfFin rfl)
        ((({0} : Finset (Fin (m + 1)))ᶜ).orderEmbOfFin rfl) := by
    ext u v; simp [← hemb]
  change (A.submatrix ((({0} : Finset (Fin (m + 1)))ᶜ).orderEmbOfFin rfl)
    ((({0} : Finset (Fin (m + 1)))ᶜ).orderEmbOfFin rfl)).det = _
  rw [← hsub, det_submatrix_equiv_self]

/-- **Hadamard's inequality for totally nonnegative matrices**: for every `n × n` totally
nonnegative real matrix `A`, `det A ≤ ∏ i, A i i`. -/
theorem IsTotallyNonneg.det_le_prod_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) : A.det ≤ ∏ i : Fin n, A i i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hf : A.det ≤ pMinor A {0} * pMinor A ({0} : Finset (Fin (m + 1)))ᶜ :=
      hA.det_le_det_mul_det_compl {0}
    rw [pMinor_singleton, pMinor_compl_zero] at hf
    rw [Fin.prod_univ_succ]
    have hnn0 : 0 ≤ A 0 0 :=
      ((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).entry_nonneg 0 0
    have hsub_tn : (A.submatrix Fin.succ Fin.succ).IsTotallyNonneg :=
      ((isTotallyNonnegRect_iff_isTotallyNonneg _).mp
        (((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).submatrix
          Fin.strictMono_succ Fin.strictMono_succ))
    exact hf.trans (mul_le_mul_of_nonneg_left (ih hsub_tn) hnn0)

/-- Non-vacuity and strictness witness on `Fin 3`: the Gaussian smoothing matrix
`gaussianSmoothing 3 1` is totally positive (with positive principal minors) and satisfies a
strict Koteljanskii inequality on the overlapping subsets `{0, 1}` and `{1, 2}`. -/
theorem exists_strict_koteljanskii_finThree :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (I J : Finset (Fin 3)),
      A.IsTotallyPositive ∧
      0 < (A.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).det ∧
      (A.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).det *
          (A.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).det <
        (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).det *
          (A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).det := by
  refine ⟨gaussianSmoothing 3 1, {0, 1}, {1, 2}, isTotallyPositive_gaussianSmoothing zero_lt_one,
    pMinor_pos (isTotallyPositive_gaussianSmoothing zero_lt_one) _, ?_⟩
  exact isTotallyPositive_koteljanskii_card_one
    (isTotallyPositive_gaussianSmoothing zero_lt_one) (by decide) (by decide)

end Koteljanskii

end Matrix
