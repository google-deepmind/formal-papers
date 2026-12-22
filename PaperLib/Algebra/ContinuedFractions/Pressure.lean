module

public import PaperLib.Algebra.ContinuedFractions.Cylinders

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Subadditive

/-!
# Subsystem Topological Pressure of the Gauss Continued-Fraction Map

Thermodynamic formalism for symbolic subshifts of the classical Gauss continued-fraction map
`GenContFract.gaussMap` (`T(x) = Int.fract x⁻¹`) on `[0, 1)`:

1. **Symbolic subshifts and finite-word inverse branches**: `gaussSubshift A`, `gaussFullSubshift`
   (`= [0, 1) \ ℚ`), periodic fixed-point witnesses `infEvalInt 0 (fun _ ↦ a₀)`, forward invariance
   under `gaussMap`, and finite-word Möbius branches `gaussWordParam n w x` (`gaussWordSeq w`) with
   concatenation, iterate inversion, digit extraction, and subshift invariance.
2. **Irrational differentiability and continuant chain law**: `HasDerivAt gaussMap (-(x ^ 2)⁻¹) x`
   and `|deriv gaussMap x| = (x ^ 2)⁻¹` at every irrational `x ∈ [0, 1)`, together with the exact
   product and logarithmic Birkhoff sum identities `(q_n(w) + x q_{n-1}(w)) ^ 2 ∈ [q_n^2, 4 q_n^2]`.
3. **Birkhoff sums, cylinder variation, and subsystem pressure**: `gaussBirkhoffSum`,
   `gaussCylinderVar` in `ℝ≥0∞`, `gaussPartitionSum`, `gaussPointwisePartitionSum`,
   `gaussPressureRatio`, `gaussSubsystemPressure` in `EReal`, and `gaussPressure`.
4. **Li–Wang–Wu–Xu convergence and supremum removal**: convergence of normalized partition sums to
   `gaussSubsystemPressure A ψ` and equality with the supremum-free pointwise partition-sum limit
   at any `x₀ ∈ gaussSubshift A` under `gaussCylinderVar ψ 1 < ⊤` and `gaussCylinderVar ψ → 0`.
5. **Hanus–Mauldin–Urbański finite-subsystem approximation**: continuity of full Gauss pressure
   across finite alphabets `F ⊂ ℕ_{>0}` and initial segments `Set.Icc 1 M`.
6. **Geometric potentials and continuant partition sums**: explicit cylinder-variation decay for
   `gaussGeomPotential s c`, continuant partition-sum limit `gaussContinuantSum`, and concrete
   topological-entropy witnesses `gaussSubsystemPressure (Set.Icc 1 2) (gaussGeomPotential 0 0) =
   Real.log 2` and `gaussPressure (gaussGeomPotential 0 0) = ⊤`.

## Main declarations

- `GenContFract.gaussSubshift`, `GenContFract.gaussFullSubshift`,
  `GenContFract.mem_gaussFullSubshift_iff`, `GenContFract.gaussSubshift_nonempty`,
  `GenContFract.gaussMap_mem_gaussSubshift`, `GenContFract.gaussWordSeq`,
  `GenContFract.gaussWordParam`, `GenContFract.gaussWordParam_append`,
  `GenContFract.gaussWordParam_mem_gaussSubshift`
- `GenContFract.hasDerivAt_gaussMap_of_mem_Ico_irrational`,
  `GenContFract.deriv_gaussMap_of_irrational`, `GenContFract.abs_deriv_gaussMap_of_irrational`,
  `GenContFract.prod_abs_deriv_gaussMap_gaussWordParam`,
  `GenContFract.sum_log_abs_deriv_gaussMap_gaussWordParam`,
  `GenContFract.log_cfDenSeq_sq_le_sum_log_abs_deriv_gaussMap`,
  `GenContFract.sum_log_abs_deriv_gaussMap_le_log_four_mul_cfDenSeq_sq`
- `GenContFract.gaussBirkhoffSum`, `GenContFract.gaussCylinderVar`,
  `GenContFract.gaussPartitionSum`, `GenContFract.gaussPointwisePartitionSum`,
  `GenContFract.gaussPressureRatio`, `GenContFract.gaussSubsystemPressure`,
  `GenContFract.gaussPressure`, `GenContFract.gaussSubsystemPressure_mono`
- `GenContFract.tendsto_gaussSubsystemPressure`,
  `GenContFract.tendsto_gaussPointwisePartitionSum`
- `GenContFract.gaussPressure_eq_iSup_Icc`, `GenContFract.gaussPressure_eq_iSup_finset`
- `GenContFract.gaussGeomPotential`, `GenContFract.gaussContinuantSum`,
  `GenContFract.gaussCylinderVar_gaussGeomPotential_one_lt_top`,
  `GenContFract.tendsto_gaussCylinderVar_gaussGeomPotential`,
  `GenContFract.tendsto_gaussContinuantSum`,
  `GenContFract.gaussSubsystemPressure_Icc_one_two_zero`,
  `GenContFract.gaussPressure_gaussGeomPotential_zero`

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *A Hausdorff dimension analysis of sets with the
  product of consecutive vs single partial quotients in continued fractions*, arXiv:2208.09091
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### Section 1: Gauss Symbolic Subshifts and Finite-Word Inverse Branches -/

section Subshift

/-- Symbolic subshift `{x ∈ [0, 1) | ∀ n ≥ 1, cfDigit x n ∈ A}` of the Gauss map over `A ⊆ ℕ`. -/
def gaussSubshift (A : Set ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ n, 1 ≤ n → cfDigit x n ∈ A}

theorem gaussSubshift_def (A : Set ℕ) :
    gaussSubshift A = {x ∈ Set.Ico (0 : ℝ) 1 | ∀ n, 1 ≤ n → cfDigit x n ∈ A} := by rfl

@[simp, grind =] theorem mem_gaussSubshift_iff {A : Set ℕ} {x : ℝ} :
    x ∈ gaussSubshift A ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n, 1 ≤ n → cfDigit x n ∈ A := by
  rw [gaussSubshift_def]; rfl

/-- Every Gauss subshift is contained in `[0, 1)`. -/
theorem gaussSubshift_subset_Ico (A : Set ℕ) : gaussSubshift A ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hx ↦ (mem_gaussSubshift_iff.mp hx).1

/-- Monotonicity of `gaussSubshift` with respect to the digit alphabet. -/
theorem gaussSubshift_mono {A B : Set ℕ} (hAB : A ⊆ B) : gaussSubshift A ⊆ gaussSubshift B := by
  intro x hx; rw [mem_gaussSubshift_iff] at hx ⊢; exact ⟨hx.1, fun n hn ↦ hAB (hx.2 n hn)⟩

/-- The full Gauss subshift `{x ∈ [0, 1) | ∀ n ≥ 1, 1 ≤ cfDigit x n}` over `ℕ_{>0}`. -/
def gaussFullSubshift : Set ℝ := gaussSubshift {k : ℕ | 1 ≤ k}

theorem gaussFullSubshift_def : gaussFullSubshift = gaussSubshift {k : ℕ | 1 ≤ k} := by rfl

/-- Characterization of `gaussFullSubshift` as the set of irrational numbers in `[0, 1)`. -/
@[simp, grind =] theorem mem_gaussFullSubshift_iff {x : ℝ} :
    x ∈ gaussFullSubshift ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational x := by
  rw [gaussFullSubshift_def, mem_gaussSubshift_iff]
  exact and_congr_right fun hx ↦ (irrational_iff_forall_one_le_cfDigit hx).symm

/-- Every point of `gaussFullSubshift` lies strictly inside `(0, 1)`. -/
theorem gaussFullSubshift_subset_Ioo : gaussFullSubshift ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ by
  rw [mem_gaussFullSubshift_iff] at hx
  exact ⟨lt_of_le_of_ne hx.1.1 hx.2.ne_zero.symm, hx.1.2⟩

/-- Purely periodic constant-digit continued fraction `[0; a₀, a₀, …]` in `gaussSubshift A`. -/
theorem infEvalInt_const_mem_gaussSubshift {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {a₀ : ℕ}
    (ha₀ : a₀ ∈ A) : infEvalInt 0 (fun _ ↦ a₀) ∈ gaussSubshift A := by
  have h1 : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ a₀) i := fun _ _ ↦ hA ha₀
  rw [mem_gaussSubshift_iff]
  refine ⟨⟨(infEvalInt_zero_pos h1).le, infEvalInt_zero_lt_one h1⟩, fun n hn ↦ ?_⟩
  simpa [cfDigit_infEvalInt_zero h1 hn] using ha₀

/-- For `1 ≤ a₀`, `infEvalInt 0 (fun _ ↦ a₀)` is a fixed point of `gaussMap`. -/
theorem gaussMap_infEvalInt_const {a₀ : ℕ} (ha₀ : 1 ≤ a₀) :
    gaussMap (infEvalInt 0 (fun _ ↦ a₀)) = infEvalInt 0 (fun _ ↦ a₀) :=
  gaussMap_infEvalInt_zero fun _ _ ↦ ha₀

/-- Any nonempty alphabet `A ⊆ {k | 1 ≤ k}` has a nonempty Gauss subshift. -/
theorem gaussSubshift_nonempty {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) :
    (gaussSubshift A).Nonempty :=
  let ⟨a₀, ha₀⟩ := hne; ⟨infEvalInt 0 (fun _ ↦ a₀), infEvalInt_const_mem_gaussSubshift hA ha₀⟩

/-- Forward invariance of `gaussSubshift A` under `gaussMap`. -/
theorem gaussMap_mem_gaussSubshift {A : Set ℕ} {x : ℝ} (hx : x ∈ gaussSubshift A) :
    gaussMap x ∈ gaussSubshift A := by
  rw [mem_gaussSubshift_iff] at hx ⊢
  refine ⟨gaussMap_mem_Ico x, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfDigit_gaussMap]; exact hx.2 (k + 2) (by omega)

/-- Forward invariance of `gaussSubshift A` under all iterates `gaussMap^[n]`. -/
theorem iterate_gaussMap_mem_gaussSubshift {A : Set ℕ} {x : ℝ} (hx : x ∈ gaussSubshift A)
    (n : ℕ) : gaussMap^[n] x ∈ gaussSubshift A := by
  induction n with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact gaussMap_mem_gaussSubshift ih

private lemma cfDigit_iterate_gaussMap (x : ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cfDigit (gaussMap^[n] x) m = cfDigit x (n + m) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_succ_apply, ih (gaussMap x),
      show n + (k + 1) = (n + k) + 1 by omega, cfDigit_gaussMap]
    congr 1; omega

/-- Extension of a finite word `w : Fin n → ℕ` to a `1`-indexed sequence `ℕ → ℕ`, padded by `1`
outside `{1, …, n}`. -/
def gaussWordSeq {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then w ⟨k - 1, by omega⟩ else 1

theorem gaussWordSeq_def {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    gaussWordSeq w k = if h : 1 ≤ k ∧ k ≤ n then w ⟨k - 1, by omega⟩ else 1 := by rfl

@[simp, grind =] theorem gaussWordSeq_zero {n : ℕ} (w : Fin n → ℕ) : gaussWordSeq w 0 = 1 := by
  simp [gaussWordSeq_def]

@[simp, grind =] theorem gaussWordSeq_succ {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    gaussWordSeq w (i.val + 1) = w i := by
  have h : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n := ⟨by omega, by omega⟩
  simp [gaussWordSeq_def, h]

/-- On `{1, …, n}`, `gaussWordSeq w k` evaluates to `w ⟨k - 1, _⟩`. -/
theorem gaussWordSeq_of_mem {n : ℕ} (w : Fin n → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    gaussWordSeq w k = w ⟨k - 1, by omega⟩ := by simp [gaussWordSeq_def, hk1, hkn]

/-- Positivity preservation `1 ≤ gaussWordSeq w k` when `∀ i, 1 ≤ w i`. -/
theorem one_le_gaussWordSeq {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (k : ℕ) :
    1 ≤ gaussWordSeq w k := by rw [gaussWordSeq_def]; split_ifs <;> [exact hw _; exact le_rfl]

/-- Inverse Möbius branch `φ_w(x) = (p_n(w) + x p_{n-1}(w)) / (q_n(w) + x q_{n-1}(w))` associated
with a finite word `w : Fin n → ℕ`. -/
noncomputable def gaussWordParam (n : ℕ) (w : Fin n → ℕ) (x : ℝ) : ℝ :=
  cylinderParamEval (gaussWordSeq w) n x

theorem gaussWordParam_def (n : ℕ) (w : Fin n → ℕ) (x : ℝ) :
    gaussWordParam n w x = cylinderParamEval (gaussWordSeq w) n x := by rfl

@[simp, grind =] theorem gaussWordParam_zero (w : Fin 0 → ℕ) (x : ℝ) :
    gaussWordParam 0 w x = x := by rw [gaussWordParam_def, cylinderParamEval_zero]

@[simp, grind =] theorem gaussWordParam_one (w : Fin 1 → ℕ) (x : ℝ) :
    gaussWordParam 1 w x = gaussBranch (w 0 : ℝ) x := by
  rw [gaussWordParam_def, cylinderParamEval_one]
  simpa using congrArg (fun m : ℕ ↦ gaussBranch (m : ℝ) x) (gaussWordSeq_succ w 0)

private lemma gaussWordParam_nonneg {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ gaussWordParam n w x := by
  rw [gaussWordParam_def, cylinderParamEval_def]
  refine div_nonneg (add_nonneg ?_ (mul_nonneg hx ?_))
    (cylinderParamEval_den_pos (fun j _ _ ↦ one_le_gaussWordSeq hw j) hx).le
  · exact_mod_cast cfNumSeqInt_zero_nonneg (gaussWordSeq w) n
  · exact_mod_cast cfNumZeroPrev_nonneg (gaussWordSeq w) n

private lemma gaussWordParam_eq_foldr {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {x : ℝ}
    (hx : 0 ≤ x) :
    gaussWordParam n w x = (List.ofFn fun i : Fin n ↦ (w i : ℝ)).foldr gaussBranch x := by
  rw [gaussWordParam_def, cylinderParamEval_eq_foldr (fun j _ _ ↦ one_le_gaussWordSeq hw j) hx]
  congr 1; refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact congrArg Nat.cast (gaussWordSeq_succ w ⟨i, hi⟩)

/-- Head-tail step identity `gaussWordParam (n + 1) w x = gaussBranch (w 0) (gaussWordParam n
(Fin.tail w) x)` for positive words and `x ≥ 0`. -/
theorem gaussWordParam_succ (n : ℕ) {w : Fin (n + 1) → ℕ} (hw : ∀ i, 1 ≤ w i) {x : ℝ}
    (hx : 0 ≤ x) :
    gaussWordParam (n + 1) w x = gaussBranch (w 0 : ℝ) (gaussWordParam n (Fin.tail w) x) := by
  rw [gaussWordParam_eq_foldr hw hx,
    gaussWordParam_eq_foldr (w := Fin.tail w) (fun i ↦ hw i.succ) hx, List.ofFn_succ,
    List.foldr_cons]; rfl

/-- Cons step identity `gaussWordParam (n + 1) (Fin.cons a u) x = gaussBranch a
(gaussWordParam n u x)` for `1 ≤ a`, `∀ i, 1 ≤ u i`, and `0 ≤ x`. -/
@[simp] theorem gaussWordParam_cons {n : ℕ} {a : ℕ} (ha : 1 ≤ a) {u : Fin n → ℕ}
    (hu : ∀ i, 1 ≤ u i) {x : ℝ} (hx : 0 ≤ x) :
    gaussWordParam (n + 1) (Fin.cons a u) x = gaussBranch (a : ℝ) (gaussWordParam n u x) := by
  have hw : ∀ i : Fin (n + 1), 1 ≤ Fin.cons (α := fun _ ↦ ℕ) a u i := fun i ↦ by
    induction i using Fin.cases with | zero => exact ha | succ j => simpa using hu j
  simpa using gaussWordParam_succ n hw hx

/-- Right-end step identity `gaussWordParam (n + 1) w x = gaussWordParam n (Fin.init w)
(gaussBranch (w (Fin.last n)) x)`. -/
theorem gaussWordParam_succ_last (n : ℕ) (w : Fin (n + 1) → ℕ) {x : ℝ}
    (hx : 0 < (w (Fin.last n) : ℝ) + x) :
    gaussWordParam (n + 1) w x =
      gaussWordParam n (Fin.init w) (gaussBranch (w (Fin.last n) : ℝ) x) := by
  have hlast : gaussWordSeq w (n + 1) = w (Fin.last n) := gaussWordSeq_succ w (Fin.last n)
  rw [gaussWordParam_def, cylinderParamEval_succ (gaussWordSeq w) n (by rwa [hlast]), hlast,
    gaussWordParam_def]
  refine cylinderParamEval_congr (fun j hj1 hjn ↦ ?_) _
  rw [gaussWordSeq_of_mem w hj1 (by omega), gaussWordSeq_of_mem (Fin.init w) hj1 hjn]; rfl

/-- Concatenation law `gaussWordParam (m + k) (Fin.append u v) x = gaussWordParam m u
(gaussWordParam k v x)` for positive words and `0 ≤ x`. -/
@[simp] theorem gaussWordParam_append {m k : ℕ} {u : Fin m → ℕ} {v : Fin k → ℕ}
    (hu : ∀ i, 1 ≤ u i) (hv : ∀ i, 1 ≤ v i) {x : ℝ} (hx : 0 ≤ x) :
    gaussWordParam (m + k) (Fin.append u v) x =
      gaussWordParam m u (gaussWordParam k v x) := by
  have huv : ∀ i : Fin (m + k), 1 ≤ Fin.append u v i := fun i ↦ by
    rcases lt_or_ge i.val m with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.val, hlt⟩ from Fin.ext rfl, Fin.append_left]; exact hu _
    · rw [show i = Fin.natAdd m ⟨i.val - m, by omega⟩ by ext; simp; omega, Fin.append_right]
      exact hv _
  rw [gaussWordParam_eq_foldr huv hx, gaussWordParam_eq_foldr hu (gaussWordParam_nonneg hv hx),
    gaussWordParam_eq_foldr hv hx, ← List.foldr_append]
  congr 1; refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp only [List.length_ofFn] at h1; rw [List.getElem_ofFn]
  rcases lt_or_ge i m with him | him
  · rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
    exact congrArg Nat.cast (Fin.append_left u v ⟨i, him⟩)
  · rw [List.getElem_append_right (by simpa using him), List.getElem_ofFn]
    simp only [List.length_ofFn]
    rw [show (⟨i, h1⟩ : Fin (m + k)) = Fin.natAdd m ⟨i - m, by omega⟩ by ext; simp; omega,
      Fin.append_right]

private lemma gaussWordParam_mem_Ioo {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : gaussWordParam n w x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem : gaussWordParam n w x ∈ openCylinder (gaussWordSeq w) n := by
    rw [openCylinder_eq_image fun j _ _ ↦ one_le_gaussWordSeq hw j]
    exact ⟨x, hx, by rw [gaussWordParam_def]⟩
  exact openCylinder_subset_Ioo_zero_one (fun j _ _ ↦ one_le_gaussWordSeq hw j) hmem

/-- Exact `n`-fold left-inverse law `gaussMap^[n] (gaussWordParam n w x) = x` on
`gaussFullSubshift`. -/
@[simp] theorem iterate_gaussMap_gaussWordParam_self (n : ℕ) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    gaussMap^[n] (gaussWordParam n w x) = x := by
  have hx01 := gaussFullSubshift_subset_Ioo hx; rw [gaussWordParam_def]
  exact (cfDigit_eq_of_cylinderParamEval (fun j _ _ ↦ one_le_gaussWordSeq hw j)
    hx01.1.le hx01.2 (Or.inr (Or.inl hx01.1))).1

/-- Digit extraction `cfDigit (gaussWordParam n w x) k = w ⟨k - 1, _⟩` for `1 ≤ k ≤ n` and
`x ∈ gaussFullSubshift`. -/
theorem cfDigit_gaussWordParam {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    cfDigit (gaussWordParam n w x) k = w ⟨k - 1, by omega⟩ := by
  have hx01 := gaussFullSubshift_subset_Ioo hx
  have hd := (cfDigit_eq_of_cylinderParamEval (fun j _ _ ↦ one_le_gaussWordSeq hw j)
    hx01.1.le hx01.2 (Or.inr (Or.inl hx01.1))).2 k hk1 hkn
  rwa [← gaussWordParam_def, gaussWordSeq_of_mem w hk1 hkn] at hd

/-- Inverse-branch invariance of `gaussSubshift A` under `gaussWordParam`. -/
theorem gaussWordParam_mem_gaussSubshift {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, w i ∈ A) {x : ℝ} (hx : x ∈ gaussSubshift A) :
    gaussWordParam n w x ∈ gaussSubshift A := by
  have hw1 : ∀ i, 1 ≤ w i := fun i ↦ hA (hw i)
  have hfull : x ∈ gaussFullSubshift := gaussSubshift_mono hA hx
  have hy01 := gaussWordParam_mem_Ioo hw1 (gaussFullSubshift_subset_Ioo hfull)
  rw [mem_gaussSubshift_iff]; refine ⟨⟨hy01.1.le, hy01.2⟩, fun k hk1 ↦ ?_⟩
  rcases le_or_gt k n with hkn | hnk
  · rw [cfDigit_gaussWordParam hk1 hkn hw1 hfull]; exact hw _
  · have hm : 1 ≤ k - n := by omega
    rw [show k = n + (k - n) by omega, ← cfDigit_iterate_gaussMap _ n hm,
      iterate_gaussMap_gaussWordParam_self n hw1 hfull]
    exact (mem_gaussSubshift_iff.mp hx).2 (k - n) hm

/-- Inverse-branch invariance of `gaussFullSubshift` under `gaussWordParam`. -/
theorem gaussWordParam_mem_gaussFullSubshift {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {x : ℝ} (hx : x ∈ gaussFullSubshift) : gaussWordParam n w x ∈ gaussFullSubshift := by
  rw [gaussFullSubshift_def] at hx ⊢
  exact gaussWordParam_mem_gaussSubshift Subset.rfl hw hx

/-- Iterates `gaussMap^[k] (gaussWordParam n w x)` (`k ≤ n`) drop the first `k` letters of `w`. -/
theorem iterate_gaussMap_gaussWordParam {n k : ℕ} (hkn : k ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    gaussMap^[k] (gaussWordParam n w x) =
      gaussWordParam (n - k) (fun j : Fin (n - k) ↦ w ⟨k + j, by omega⟩) x := by
  let u : Fin k → ℕ := fun i ↦ w ⟨i, by omega⟩
  let v : Fin (n - k) → ℕ := fun j ↦ w ⟨k + j, by omega⟩
  have hu : ∀ i, 1 ≤ u i := fun _ ↦ hw _
  have hv : ∀ j, 1 ≤ v j := fun _ ↦ hw _
  have hx0 : 0 ≤ x := (gaussFullSubshift_subset_Ioo hx).1.le
  have hsplit : gaussWordParam n w x = gaussWordParam (k + (n - k)) (Fin.append u v) x := by
    rw [gaussWordParam_eq_foldr hw hx0, gaussWordParam_append hu hv hx0,
      gaussWordParam_eq_foldr hu (gaussWordParam_nonneg hv hx0),
      gaussWordParam_eq_foldr hv hx0, ← List.foldr_append]
    congr 1; refine List.ext_getElem (by simp [Nat.add_sub_of_le hkn]) fun i h1 _ ↦ ?_
    simp only [List.length_ofFn] at h1; rw [List.getElem_ofFn]
    rcases lt_or_ge i k with hik | hik
    · rw [List.getElem_append_left (by simpa using hik), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simpa using hik), List.getElem_ofFn]
      simp only [List.length_ofFn, v]; congr 2; ext; simp; omega
  rw [hsplit, gaussWordParam_append hu hv hx0,
    iterate_gaussMap_gaussWordParam_self k hu (gaussWordParam_mem_gaussFullSubshift hv hx)]

end Subshift

/-! ### Section 2: Irrational Differentiability of `gaussMap` and Continuant Chain Law -/

section Derivative

/-- On `(1 / (m + 1), 1 / m)` (`1 ≤ m`), `gaussMap` coincides with `y ↦ y⁻¹ - m`. -/
theorem gaussMap_eq_inv_sub_on_Ioo {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ))) :
    gaussMap x = x⁻¹ - (m : ℝ) := by
  have hm_int : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  simpa [gaussMap_def, one_div] using
    (genGaussMap_eq_on_Ioo (K := ℝ) zero_lt_one hm_int (by simpa using hx)).2

/-- Differentiability of `gaussMap` on `(1 / (m + 1), 1 / m)` (`1 ≤ m`) with derivative
`-(x ^ 2)⁻¹`. -/
theorem hasDerivAt_gaussMap_of_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ))) :
    HasDerivAt gaussMap (-(x ^ 2)⁻¹) x := by
  have hx_pos : 0 < x := lt_trans (one_div_pos.mpr (by positivity)) hx.1
  refine ((hasDerivAt_inv hx_pos.ne').sub_const (m : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact gaussMap_eq_inv_sub_on_Ioo hm hy

private lemma mem_Ioo_cfDigit_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational x) :
    x ∈ Set.Ioo (1 / ((cfDigit x 1 : ℝ) + 1)) (1 / (cfDigit x 1 : ℝ)) := by
  have hm : 1 ≤ cfDigit x 1 := (irrational_iff_forall_one_le_cfDigit hx).mp hirr 1 le_rfl
  have hmem : x ∈ openCylinder (cfDigit x) 1 :=
    (mem_openCylinder_iff_of_irrational hx hirr fun j _ _ ↦ by
      obtain rfl : j = 1 := by omega
      exact hm).mpr fun _ _ _ ↦ rfl
  rw [openCylinder_def, cylinderLeft_of_odd _ odd_one, cylinderRight_of_odd _ odd_one,
    cfNumZeroPrev_one, cfDenPrev_one] at hmem
  simpa using hmem

/-- At every irrational `x ∈ [0, 1)`, `gaussMap` has derivative `-(x ^ 2)⁻¹`. -/
theorem hasDerivAt_gaussMap_of_mem_Ico_irrational {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) : HasDerivAt gaussMap (-(x ^ 2)⁻¹) x :=
  hasDerivAt_gaussMap_of_mem_Ioo
    ((irrational_iff_forall_one_le_cfDigit hx).mp hirr 1 le_rfl) (mem_Ioo_cfDigit_one hx hirr)

/-- Exact derivative `deriv gaussMap x = -(x ^ 2)⁻¹` for irrational `x ∈ [0, 1)`. -/
theorem deriv_gaussMap_of_irrational {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) : deriv gaussMap x = -(x ^ 2)⁻¹ :=
  (hasDerivAt_gaussMap_of_mem_Ico_irrational hx hirr).deriv

/-- Exact absolute derivative `|deriv gaussMap x| = (x ^ 2)⁻¹` for irrational `x ∈ [0, 1)`. -/
theorem abs_deriv_gaussMap_of_irrational {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) : |deriv gaussMap x| = (x ^ 2)⁻¹ := by
  rw [deriv_gaussMap_of_irrational hx hirr, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]

/-- Strict positivity `0 < |deriv gaussMap x|` for irrational `x ∈ [0, 1)`. -/
theorem abs_deriv_gaussMap_pos_of_irrational {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) : 0 < |deriv gaussMap x| := by
  rw [abs_deriv_gaussMap_of_irrational hx hirr]
  exact inv_pos.mpr (sq_pos_of_ne_zero hirr.ne_zero)

/-- Continuant chain-rule product identity along an inverse branch:
`∏_{k < n} |T'(T^k(φ_w(x)))| = (q_n(w) + x q_{n-1}(w)) ^ 2`. -/
theorem prod_abs_deriv_gaussMap_gaussWordParam (n : ℕ) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    ∏ k ∈ Finset.range n, |deriv gaussMap (gaussMap^[k] (gaussWordParam n w x))| =
      ((cfDenSeq (gaussWordSeq w) n : ℝ) + x * (cfDenPrev (gaussWordSeq w) n : ℝ)) ^ 2 := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    let u : Fin m → ℕ := Fin.init w
    let b : ℕ := w (Fin.last m)
    have hu : ∀ i, 1 ≤ u i := fun i ↦ hw i.castSucc
    have hb : 1 ≤ b := hw (Fin.last m)
    have hx_pos : 0 < x := (gaussFullSubshift_subset_Ioo hx).1
    have hbx_pos : 0 < (b : ℝ) + x := by
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    let y : ℝ := gaussBranch (b : ℝ) x
    have hy_mem : y ∈ gaussFullSubshift := by
      have hy_eq : y = gaussWordParam 1 (fun _ : Fin 1 ↦ b) x :=
        (gaussWordParam_one (fun _ : Fin 1 ↦ b) x).symm
      rw [hy_eq]; exact gaussWordParam_mem_gaussFullSubshift (fun _ ↦ hb) hx
    rw [Finset.prod_range_succ, gaussWordParam_succ_last m w hbx_pos, ih hu hy_mem,
      iterate_gaussMap_gaussWordParam_self m hu hy_mem]
    have hy_irr := mem_gaussFullSubshift_iff.mp hy_mem
    rw [abs_deriv_gaussMap_of_irrational hy_irr.1 hy_irr.2]
    have hy_inv : (y ^ 2)⁻¹ = ((b : ℝ) + x) ^ 2 := by
      dsimp [y]; rw [gaussBranch_eq_inv, inv_pow, inv_inv]
    have hq_congr : cfDenSeq (gaussWordSeq u) m = cfDenSeq (gaussWordSeq w) m :=
      cfDenSeq_congr fun j hj1 hjm ↦ by
        rw [gaussWordSeq_of_mem u hj1 hjm, gaussWordSeq_of_mem w hj1 (by omega)]; rfl
    have hqp_congr : cfDenPrev (gaussWordSeq u) m = cfDenPrev (gaussWordSeq w) m :=
      cfDenPrev_congr fun j hj1 hjm ↦ by
        rw [gaussWordSeq_of_mem u hj1 (by omega), gaussWordSeq_of_mem w hj1 (by omega)]; rfl
    have hlast : gaussWordSeq w (m + 1) = b := gaussWordSeq_succ w (Fin.last m)
    rw [hy_inv, hq_congr, hqp_congr, ← mul_pow,
      cfDenSeq_succ_eq_mul_add_prev (gaussWordSeq w) m, hlast, cfDenPrev_succ]
    congr 1; dsimp [y, b]; rw [gaussBranch_eq_inv]; push_cast; field_simp [hbx_pos.ne']; ring

/-- Telescoping Birkhoff log-derivative identity along `gaussWordParam`:
`∑_{k < n} log |T'(T^k(φ_w(x)))| = log ((q_n(w) + x q_{n-1}(w)) ^ 2)`. -/
theorem sum_log_abs_deriv_gaussMap_gaussWordParam (n : ℕ) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    ∑ k ∈ Finset.range n, Real.log |deriv gaussMap (gaussMap^[k] (gaussWordParam n w x))| =
      Real.log
        (((cfDenSeq (gaussWordSeq w) n : ℝ) + x * (cfDenPrev (gaussWordSeq w) n : ℝ)) ^ 2) := by
  have hpos : ∀ k ∈ Finset.range n,
      |deriv gaussMap (gaussMap^[k] (gaussWordParam n w x))| ≠ 0 := fun k _ ↦ by
    have hk_mem : gaussMap^[k] (gaussWordParam n w x) ∈ gaussFullSubshift := by
      rw [gaussFullSubshift_def]
      exact iterate_gaussMap_mem_gaussSubshift
        (gaussFullSubshift_def ▸ gaussWordParam_mem_gaussFullSubshift hw hx) k
    rw [mem_gaussFullSubshift_iff] at hk_mem
    exact (abs_deriv_gaussMap_pos_of_irrational hk_mem.1 hk_mem.2).ne'
  rw [← Real.log_prod hpos, prod_abs_deriv_gaussMap_gaussWordParam n hw hx]

/-- Lower Khintchine bound `log (q_n(w) ^ 2) ≤ ∑_{k < n} log |T'(T^k(φ_w(x)))|`. -/
theorem log_cfDenSeq_sq_le_sum_log_abs_deriv_gaussMap (n : ℕ) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    Real.log ((cfDenSeq (gaussWordSeq w) n : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.range n, Real.log |deriv gaussMap (gaussMap^[k] (gaussWordParam n w x))| := by
  rw [sum_log_abs_deriv_gaussMap_gaussWordParam n hw hx]
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hw j)
  have hx0 : 0 ≤ x := (gaussFullSubshift_subset_Ioo hx).1.le
  exact Real.log_le_log (sq_pos_of_pos hq) (pow_le_pow_left₀ hq.le
    (le_add_of_nonneg_right (mul_nonneg hx0 (Nat.cast_nonneg _))) 2)

/-- Upper Khintchine bound `∑_{k < n} log |T'(T^k(φ_w(x)))| ≤ log (4 * q_n(w) ^ 2)`. -/
theorem sum_log_abs_deriv_gaussMap_le_log_four_mul_cfDenSeq_sq (n : ℕ) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    ∑ k ∈ Finset.range n, Real.log |deriv gaussMap (gaussMap^[k] (gaussWordParam n w x))| ≤
      Real.log (4 * (cfDenSeq (gaussWordSeq w) n : ℝ) ^ 2) := by
  rw [sum_log_abs_deriv_gaussMap_gaussWordParam n hw hx]
  have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ gaussWordSeq w j := fun j _ _ ↦ one_le_gaussWordSeq hw j
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w) n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (cfDenPrev (gaussWordSeq w) n : ℝ) ≤ cfDenSeq (gaussWordSeq w) n := by
    exact_mod_cast cfDenPrev_le_cfDenSeq ha
  have hx01 := gaussFullSubshift_subset_Ioo hx
  have hden_pos := cylinderParamEval_den_pos ha hx01.1.le
  have hle : (cfDenSeq (gaussWordSeq w) n : ℝ) + x * (cfDenPrev (gaussWordSeq w) n : ℝ) ≤
      2 * (cfDenSeq (gaussWordSeq w) n : ℝ) := by nlinarith [hx01.2]
  exact Real.log_le_log (sq_pos_of_pos hden_pos)
    ((pow_le_pow_left₀ hden_pos.le hle 2).trans_eq (by ring))

end Derivative

/-! ### Section 3: Birkhoff Sums, Cylinder Variation, and Subsystem Pressure -/

section PressureDefs

/-- Level-`n` Birkhoff ergodic sum `S_n ψ(x) = ∑_{k < n} ψ(T^k(x))` under `gaussMap`. -/
noncomputable def gaussBirkhoffSum (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ψ (gaussMap^[k] x)

theorem gaussBirkhoffSum_def (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    gaussBirkhoffSum ψ n x = ∑ k ∈ Finset.range n, ψ (gaussMap^[k] x) := by rfl

@[simp, grind =] theorem gaussBirkhoffSum_zero (ψ : ℝ → ℝ) (x : ℝ) :
    gaussBirkhoffSum ψ 0 x = 0 := by simp [gaussBirkhoffSum_def]

@[simp, grind =] theorem gaussBirkhoffSum_one (ψ : ℝ → ℝ) (x : ℝ) :
    gaussBirkhoffSum ψ 1 x = ψ x := by simp [gaussBirkhoffSum_def]

/-- Birkhoff cocycle law `S_{m+k} ψ(x) = S_m ψ(x) + S_k ψ(T^m(x))`. -/
@[simp] theorem gaussBirkhoffSum_add (ψ : ℝ → ℝ) (m k : ℕ) (x : ℝ) :
    gaussBirkhoffSum ψ (m + k) x =
      gaussBirkhoffSum ψ m x + gaussBirkhoffSum ψ k (gaussMap^[m] x) := by
  rw [gaussBirkhoffSum_def ψ (m + k), Finset.sum_range_add, ← gaussBirkhoffSum_def ψ m,
    gaussBirkhoffSum_def ψ k]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_comm m j, Function.iterate_add_apply]

/-- Order-`n` cylinder variation of `ψ` on `gaussFullSubshift`, valued in `ℝ≥0∞`. -/
noncomputable def gaussCylinderVar (ψ : ℝ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (x ∈ gaussFullSubshift) (y ∈ gaussFullSubshift)
    (_ : ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = cfDigit y k), ENNReal.ofReal |ψ x - ψ y|

theorem gaussCylinderVar_def (ψ : ℝ → ℝ) (n : ℕ) :
    gaussCylinderVar ψ n =
      ⨆ (x ∈ gaussFullSubshift) (y ∈ gaussFullSubshift)
        (_ : ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = cfDigit y k),
        ENNReal.ofReal |ψ x - ψ y| := by rfl

/-- `gaussCylinderVar ψ` is antitone in the cylinder depth `n`. -/
theorem gaussCylinderVar_antitone (ψ : ℝ → ℝ) : Antitone (gaussCylinderVar ψ) := fun _ _ hmn ↦ by
  simp only [gaussCylinderVar_def]
  exact iSup₂_mono fun _ _ ↦ iSup₂_mono fun _ _ ↦ iSup_le fun h ↦
    le_iSup_of_le (fun k hk1 hkm ↦ h k hk1 (hkm.trans hmn)) le_rfl

/-- Level-`n` supremum partition sum `Z_n(A, ψ)` over `A^n` in `ℝ≥0∞`. -/
noncomputable def gaussPartitionSum (A : Set ℕ) (ψ : ℝ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
    ⨆ x ∈ gaussSubshift A,
      ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.val x)))

theorem gaussPartitionSum_def (A : Set ℕ) (ψ : ℝ → ℝ) (n : ℕ) :
    gaussPartitionSum A ψ n =
      ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
        ⨆ x ∈ gaussSubshift A,
          ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.val x))) := by rfl

/-- Level-`n` pointwise partition sum `Z_n(A, ψ, x₀)` evaluated at a base point `x₀ : ℝ`. -/
noncomputable def gaussPointwisePartitionSum (A : Set ℕ) (ψ : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ≥0∞ :=
  ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
    ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.val x₀)))

theorem gaussPointwisePartitionSum_def (A : Set ℕ) (ψ : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    gaussPointwisePartitionSum A ψ n x₀ =
      ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
        ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.val x₀))) := by rfl

/-- Guarded normalized logarithmic pressure ratio `n⁻¹ log Z` in `EReal`, sending `⊤` to `⊤` and
`0` to `⊥`. -/
noncomputable def gaussPressureRatio (Z : ℝ≥0∞) (n : ℕ) : EReal :=
  if Z = ⊤ then ⊤ else if Z = 0 then ⊥ else ((Real.log Z.toReal / (n : ℝ) : ℝ) : EReal)

theorem gaussPressureRatio_def (Z : ℝ≥0∞) (n : ℕ) :
    gaussPressureRatio Z n =
      if Z = ⊤ then ⊤ else if Z = 0 then ⊥
      else ((Real.log Z.toReal / (n : ℝ) : ℝ) : EReal) := by rfl

@[simp, grind =] theorem gaussPressureRatio_top (n : ℕ) : gaussPressureRatio ⊤ n = ⊤ := by
  simp [gaussPressureRatio_def]

@[simp, grind =] theorem gaussPressureRatio_zero (n : ℕ) : gaussPressureRatio 0 n = ⊥ := by
  simp [gaussPressureRatio_def]

/-- Subsystem topological pressure `P_A(T, ψ) ∈ EReal` of `ψ` on `(gaussSubshift A, gaussMap)`. -/
noncomputable def gaussSubsystemPressure (A : Set ℕ) (ψ : ℝ → ℝ) : EReal :=
  limsup (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n) atTop

theorem gaussSubsystemPressure_def (A : Set ℕ) (ψ : ℝ → ℝ) :
    gaussSubsystemPressure A ψ =
      limsup (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n) atTop := by rfl

/-- Full Gauss topological pressure `P(T, ψ) = P_{ℕ_{>0}}(T, ψ)` in `EReal`. -/
noncomputable def gaussPressure (ψ : ℝ → ℝ) : EReal :=
  gaussSubsystemPressure {k : ℕ | 1 ≤ k} ψ

theorem gaussPressure_def (ψ : ℝ → ℝ) :
    gaussPressure ψ = gaussSubsystemPressure {k : ℕ | 1 ≤ k} ψ := by rfl

private lemma gaussPressureRatio_mono {Z₁ Z₂ : ℝ≥0∞} (hZ : Z₁ ≤ Z₂) (n : ℕ) :
    gaussPressureRatio Z₁ n ≤ gaussPressureRatio Z₂ n := by
  rw [gaussPressureRatio_def, gaussPressureRatio_def]
  by_cases h2top : Z₂ = ⊤
  · simp [h2top]
  · have h1top : Z₁ ≠ ⊤ := (hZ.trans_lt (lt_top_iff_ne_top.mpr h2top)).ne
    by_cases h10 : Z₁ = 0
    · simp [h10]
    · have h20 : Z₂ ≠ 0 := ((pos_iff_ne_zero.mpr h10).trans_le hZ).ne'
      simp only [h1top, h2top, h10, h20, ↓reduceIte, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (ENNReal.toReal_pos h10 h1top) (ENNReal.toReal_mono h2top hZ))
        (Nat.cast_nonneg n)

private lemma gaussPartitionSum_mono {A B : Set ℕ} (hAB : A ⊆ B) (ψ : ℝ → ℝ) (n : ℕ) :
    gaussPartitionSum A ψ n ≤ gaussPartitionSum B ψ n := by
  rw [gaussPartitionSum_def, gaussPartitionSum_def]
  let ι : {u : Fin n → ℕ // ∀ i, u i ∈ A} → {u : Fin n → ℕ // ∀ i, u i ∈ B} :=
    fun w ↦ ⟨w.val, fun i ↦ hAB (w.property i)⟩
  have hinj : Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  refine (tsum_le_tsum fun w ↦ iSup₂_le fun x hx ↦
    le_iSup₂_of_le x (gaussSubshift_mono hAB hx) le_rfl).trans
    (tsum_comp_le_tsum_of_injective hinj fun w : {u : Fin n → ℕ // ∀ i, u i ∈ B} ↦
      ⨆ x ∈ gaussSubshift B,
        ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.val x))))

/-- Monotonicity of `gaussSubsystemPressure` in the digit alphabet `A`. -/
theorem gaussSubsystemPressure_mono {A B : Set ℕ} (hAB : A ⊆ B) (ψ : ℝ → ℝ) :
    gaussSubsystemPressure A ψ ≤ gaussSubsystemPressure B ψ := by
  rw [gaussSubsystemPressure_def, gaussSubsystemPressure_def]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦
    gaussPressureRatio_mono (gaussPartitionSum_mono hAB ψ n) n)

end PressureDefs

/-! ### Section 4: Li–Wang–Wu–Xu Convergence and Supremum Removal -/

section Convergence

private lemma ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 :=
  calc (∑' a, f a) * (∑' b, g b) = ∑' a, f a * (∑' b, g b) := ENNReal.tsum_mul_right.symm
    _ = ∑' a, ∑' b, f a * g b := by simp_rw [ENNReal.tsum_mul_left]
    _ = ∑' p : α × β, f p.1 * g p.2 := (tsum_prod (f := fun a b ↦ f a * g b)).symm

private def wordZeroEquiv (A : Set ℕ) : {u : Fin 0 → ℕ // ∀ i, u i ∈ A} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

private def wordAddEquiv (A : Set ℕ) (m k : ℕ) :
    {u : Fin m → ℕ // ∀ i, u i ∈ A} × {v : Fin k → ℕ // ∀ j, v j ∈ A} ≃
      {w : Fin (m + k) → ℕ // ∀ i, w i ∈ A} where
  toFun p := ⟨Fin.append p.1.val p.2.val, fun i ↦ by
    rcases lt_or_ge i.val m with hlt | hge
    · rw [show i =
      Fin.castAdd k ⟨i.val, hlt⟩ from Fin.ext rfl, Fin.append_left]; exact p.1.property _
    · rw [show i = Fin.natAdd m ⟨i.val - m, by omega⟩ by ext; simp; omega, Fin.append_right]
      exact p.2.property _⟩
  invFun w := (⟨fun i ↦ w.val (Fin.castAdd k i), fun _ ↦ w.property _⟩,
    ⟨fun j ↦ w.val (Fin.natAdd m j), fun _ ↦ w.property _⟩)
  left_inv p := by ext i <;> [exact Fin.append_left p.1.val p.2.val i;
    exact Fin.append_right p.1.val p.2.val i]
  right_inv w := by
    ext i; dsimp only
    rcases lt_or_ge i.val m with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.val, hlt⟩ from Fin.ext rfl, Fin.append_left]
    · rw [show i = Fin.natAdd m ⟨i.val - m, by omega⟩ by ext; simp; omega, Fin.append_right]

private noncomputable def cumVar (ψ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (gaussCylinderVar ψ (j + 1)).toReal

private lemma cumVar_nonneg (ψ : ℝ → ℝ) (n : ℕ) : 0 ≤ cumVar ψ n :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma abs_sub_le_toReal_gaussCylinderVar {ψ : ℝ → ℝ} {m : ℕ}
    (hm : gaussCylinderVar ψ m < ⊤) {x y : ℝ} (hx : x ∈ gaussFullSubshift)
    (hy : y ∈ gaussFullSubshift) (hd : ∀ k, 1 ≤ k → k ≤ m → cfDigit x k = cfDigit y k) :
    |ψ x - ψ y| ≤ (gaussCylinderVar ψ m).toReal := by
  have hle : ENNReal.ofReal |ψ x - ψ y| ≤ gaussCylinderVar ψ m := by
    rw [gaussCylinderVar_def]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hd le_rfl))
  have htr := ENNReal.toReal_mono hm.ne hle
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at htr

private lemma abs_gaussBirkhoffSum_sub_le_cumVar {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤)
    {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {x y : ℝ} (hx : x ∈ gaussFullSubshift)
    (hy : y ∈ gaussFullSubshift) :
    |gaussBirkhoffSum ψ n (gaussWordParam n w x) -
      gaussBirkhoffSum ψ n (gaussWordParam n w y)| ≤ cumVar ψ n := by
  rw [gaussBirkhoffSum_def, gaussBirkhoffSum_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range n,
      |ψ (gaussMap^[k] (gaussWordParam n w x)) - ψ (gaussMap^[k] (gaussWordParam n w y))| ≤
        (gaussCylinderVar ψ (n - k)).toReal := fun k hk ↦ by
    have hkn : k < n := Finset.mem_range.mp hk
    let w' : Fin (n - k) → ℕ := fun j ↦ w ⟨k + j, by omega⟩
    have hw' : ∀ j, 1 ≤ w' j := fun _ ↦ hw _
    rw [iterate_gaussMap_gaussWordParam hkn.le hw hx,
      iterate_gaussMap_gaussWordParam hkn.le hw hy]
    refine abs_sub_le_toReal_gaussCylinderVar
      ((gaussCylinderVar_antitone ψ (by omega : 1 ≤ n - k)).trans_lt hvar1)
      (gaussWordParam_mem_gaussFullSubshift hw' hx)
      (gaussWordParam_mem_gaussFullSubshift hw' hy) fun j hj1 hjn ↦ ?_
    rw [cfDigit_gaussWordParam hj1 hjn hw' hx, cfDigit_gaussWordParam hj1 hjn hw' hy]
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [cumVar, ← Finset.sum_range_reflect (fun j ↦ (gaussCylinderVar ψ (j + 1)).toReal) n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Finset.mem_range.mp hk; congr 2; omega

private lemma tendsto_cesaro_zero {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, a j) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  let S : ℝ := ∑ j ∈ Finset.range N, a j
  obtain ⟨M, hM⟩ := exists_nat_gt (S / (ε / 2))
  refine ⟨max N (M + 1), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnM : M + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun j _ ↦ ha0 j) hn_pos.le)]
  have hsplit : ∑ j ∈ Finset.range n, a j = S + ∑ k ∈ Finset.range (n - N), a (N + k) := by
    conv_lhs => rw [show n = N + (n - N) by omega]
    exact Finset.sum_range_add a N (n - N)
  have htail : ∑ k ∈ Finset.range (n - N), a (N + k) ≤ ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc ∑ k ∈ Finset.range (n - N), a (N + k)
        ≤ ∑ _ ∈ Finset.range (n - N), (ε / 2) := Finset.sum_le_sum fun k _ ↦ by
          have hk := hN (N + k) (Nat.le_add_right N k)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 _)] at hk; exact hk.le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by simp
  have hle_n : ((n - N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n N
  have hSn : S / (n : ℝ) < ε / 2 := by
    have hSM : S < (M : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp hM
    have hMn : (M : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : M < n)
    rw [div_lt_iff₀ hn_pos]; nlinarith
  calc (∑ j ∈ Finset.range n, a j) / (n : ℝ)
      ≤ (S + (n : ℝ) * (ε / 2)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by rw [hsplit]; nlinarith [half_pos hε]) hn_pos.le
    _ = S / (n : ℝ) + ε / 2 := by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma tendsto_cumVar_div_atTop {ψ : ℝ → ℝ}
    (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ cumVar ψ n / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_cesaro_zero (fun _ ↦ ENNReal.toReal_nonneg) <| by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hvar0.comp (tendsto_add_atTop_nat 1))

private lemma gaussPointwisePartitionSum_pos {A : Set ℕ} (hne : A.Nonempty) (ψ : ℝ → ℝ) (n : ℕ)
    (x₀ : ℝ) : 0 < gaussPointwisePartitionSum A ψ n x₀ := by
  obtain ⟨a₀, ha₀⟩ := hne
  let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ A} := ⟨fun _ ↦ a₀, fun _ ↦ ha₀⟩
  rw [gaussPointwisePartitionSum_def]
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    (le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A} ↦
      ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.val x₀)))) w₀)

private lemma gaussPointwisePartitionSum_le {A : Set ℕ} (ψ : ℝ → ℝ) (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ gaussSubshift A) :
    gaussPointwisePartitionSum A ψ n x₀ ≤ gaussPartitionSum A ψ n := by
  rw [gaussPointwisePartitionSum_def, gaussPartitionSum_def]
  exact tsum_le_tsum fun w ↦ le_iSup₂_of_le x₀ hx₀ le_rfl

private lemma gaussPartitionSum_le_mul_pointwise {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k})
    {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤) (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ gaussSubshift A) :
    gaussPartitionSum A ψ n ≤
      ENNReal.ofReal (Real.exp (cumVar ψ n)) * gaussPointwisePartitionSum A ψ n x₀ := by
  rw [gaussPartitionSum_def, gaussPointwisePartitionSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ iSup₂_le fun x hx ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hdist := abs_gaussBirkhoffSum_sub_le_cumVar hvar1 (fun i ↦ hA (w.property i))
    (gaussSubshift_mono hA hx) (gaussSubshift_mono hA hx₀)
  linarith [(abs_le.mp hdist).2]

private lemma gaussPartitionSum_zero {A : Set ℕ} (hne : (gaussSubshift A).Nonempty) (ψ : ℝ → ℝ) :
    gaussPartitionSum A ψ 0 = 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [gaussPartitionSum_def, ← (wordZeroEquiv A).symm.tsum_eq
    (fun w : {u : Fin 0 → ℕ // ∀ i, u i ∈ A} ↦
      ⨆ x ∈ gaussSubshift A,
        ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ 0 (gaussWordParam 0 w.val x))))]
  have hsup : (⨆ x ∈ gaussSubshift A, ENNReal.ofReal (1 : ℝ)) = 1 :=
    le_antisymm (iSup₂_le fun _ _ ↦ by simp) (le_iSup₂_of_le x₀ hx₀ (by simp))
  simpa [gaussWordParam_zero, gaussBirkhoffSum_zero] using hsup

private lemma gaussPartitionSum_add_le {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (ψ : ℝ → ℝ)
    (m k : ℕ) :
    gaussPartitionSum A ψ (m + k) ≤ gaussPartitionSum A ψ m * gaussPartitionSum A ψ k := by
  rw [gaussPartitionSum_def A ψ m, gaussPartitionSum_def A ψ k, ennreal_tsum_mul_tsum,
    gaussPartitionSum_def A ψ (m + k), ← (wordAddEquiv A m k).tsum_eq]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ iSup₂_le fun x hx ↦ ?_
  have hu1 : ∀ i, 1 ≤ u.val i := fun i ↦ hA (u.property i)
  have hv1 : ∀ j, 1 ≤ v.val j := fun j ↦ hA (v.property j)
  have hx_full : x ∈ gaussFullSubshift := gaussSubshift_mono hA hx
  have hx0 : 0 ≤ x := (gaussFullSubshift_subset_Ioo hx_full).1.le
  have hvx_sub : gaussWordParam k v.val x ∈ gaussSubshift A :=
    gaussWordParam_mem_gaussSubshift hA v.property hx
  have hvx_full : gaussWordParam k v.val x ∈ gaussFullSubshift := gaussSubshift_mono hA hvx_sub
  change ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ (m + k)
      (gaussWordParam (m + k) (Fin.append u.val v.val) x))) ≤ _
  rw [gaussWordParam_append hu1 hv1 hx0, gaussBirkhoffSum_add,
    iterate_gaussMap_gaussWordParam_self m hu1 hvx_full, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul (le_iSup₂_of_le (gaussWordParam k v.val x) hvx_sub le_rfl)
    (le_iSup₂_of_le x hx le_rfl) zero_le zero_le

private lemma le_gaussPointwisePartitionSum_add {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k})
    {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤) {x₀ : ℝ} (hx₀ : x₀ ∈ gaussSubshift A)
    (m k : ℕ) :
    ENNReal.ofReal (Real.exp (-cumVar ψ m)) *
      (gaussPointwisePartitionSum A ψ m x₀ * gaussPointwisePartitionSum A ψ k x₀) ≤
      gaussPointwisePartitionSum A ψ (m + k) x₀ := by
  rw [gaussPointwisePartitionSum_def A ψ m x₀, gaussPointwisePartitionSum_def A ψ k x₀,
    ennreal_tsum_mul_tsum, ← ENNReal.tsum_mul_left,
    gaussPointwisePartitionSum_def A ψ (m + k) x₀, ← (wordAddEquiv A m k).tsum_eq]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  have hu1 : ∀ i, 1 ≤ u.val i := fun i ↦ hA (u.property i)
  have hv1 : ∀ j, 1 ≤ v.val j := fun j ↦ hA (v.property j)
  have hx_full : x₀ ∈ gaussFullSubshift := gaussSubshift_mono hA hx₀
  have hx0 : 0 ≤ x₀ := (gaussFullSubshift_subset_Ioo hx_full).1.le
  have hvx_full : gaussWordParam k v.val x₀ ∈ gaussFullSubshift :=
    gaussWordParam_mem_gaussFullSubshift hv1 hx_full
  change _ ≤ ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ (m + k)
      (gaussWordParam (m + k) (Fin.append u.val v.val) x₀)))
  rw [gaussWordParam_append hu1 hv1 hx0, gaussBirkhoffSum_add,
    iterate_gaussMap_gaussWordParam_self m hu1 hvx_full,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hdist := abs_gaussBirkhoffSum_sub_le_cumVar hvar1 hu1 hvx_full hx_full
  linarith [(abs_le.mp hdist).1]

private lemma gaussWordParam_const_infEvalInt {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (n : ℕ) :
    gaussWordParam n (fun _ ↦ a₀) (infEvalInt 0 (fun _ ↦ a₀)) =
      infEvalInt 0 (fun _ ↦ a₀) := by
  have h1 : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ a₀) i := fun _ _ ↦ ha₀
  induction n with
  | zero => simp
  | succ m ih =>
    have htail : Fin.tail (fun _ : Fin (m + 1) ↦ a₀) = fun _ : Fin m ↦ a₀ := rfl
    rw [gaussWordParam_succ m (fun _ ↦ ha₀) (infEvalInt_zero_pos h1).le, htail, ih]
    exact (infEvalInt_zero_eq_gaussBranch h1).symm

private lemma exp_mul_le_gaussPartitionSum {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) {a₀ : ℕ}
    (ha₀ : a₀ ∈ A) (ψ : ℝ → ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp ((n : ℝ) * ψ (infEvalInt 0 (fun _ ↦ a₀)))) ≤
      gaussPartitionSum A ψ n := by
  let x₀ := infEvalInt 0 (fun _ ↦ a₀)
  have hx₀ : x₀ ∈ gaussSubshift A := infEvalInt_const_mem_gaussSubshift hA ha₀
  have h1 : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ a₀) i := fun _ _ ↦ hA ha₀
  let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ A} := ⟨fun _ ↦ a₀, fun _ ↦ ha₀⟩
  have hbirk : gaussBirkhoffSum ψ n (gaussWordParam n w₀.val x₀) = (n : ℝ) * ψ x₀ := by
    rw [gaussWordParam_const_infEvalInt (hA ha₀) n, gaussBirkhoffSum_def]
    have hiter : ∀ k, gaussMap^[k] x₀ = x₀ := fun k ↦ by
      simpa [x₀] using iterate_gaussMap_infEvalInt_zero h1 k
    calc ∑ k ∈ Finset.range n, ψ (gaussMap^[k] x₀)
        = ∑ _ ∈ Finset.range n, ψ x₀ := Finset.sum_congr rfl fun k _ ↦ by rw [hiter k]
      _ = (n : ℝ) * ψ x₀ := by simp [nsmul_eq_mul]
  refine (le_of_eq (by rw [hbirk])).trans ((le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A} ↦
    ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.val x₀)))) w₀).trans ?_)
  rw [← gaussPointwisePartitionSum_def]; exact gaussPointwisePartitionSum_le ψ n hx₀

private lemma gaussPressureRatio_le_add_of_le_mul {Z A : ℝ≥0∞} {c : ℝ} (n : ℕ)
    (hpZ : 0 < Z) (hpA : 0 < A) (hbound : Z ≤ ENNReal.ofReal (Real.exp c) * A) :
    gaussPressureRatio Z n ≤ gaussPressureRatio A n + ((c / (n : ℝ) : ℝ) : EReal) := by
  by_cases hA : A = ⊤
  · simp [hA]
  · have hZ : Z ≠ ⊤ := (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hA))).ne
    simp only [gaussPressureRatio_def, hZ, hA, hpZ.ne', hpA.ne', ↓reduceIte,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have htr : Z.toReal ≤ Real.exp c * A.toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hbound
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    have hlog := Real.log_le_log (ENNReal.toReal_pos hpZ.ne' hZ) htr
    rw [Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos hpA.ne' hA).ne', Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
    rw [add_div] at hdiv; linarith

private lemma tendsto_gaussPressureRatio_of_sandwich {Z₁ Z₂ : ℕ → ℝ≥0∞} {e₁ e₂ : ℕ → ℝ}
    {P : EReal} (hpos : ∀ᶠ n in atTop, 0 < Z₁ n ∧ 0 < Z₂ n)
    (hle₁ : ∀ᶠ n in atTop, Z₂ n ≤ ENNReal.ofReal (Real.exp (e₂ n)) * Z₁ n)
    (hle₂ : ∀ᶠ n in atTop, Z₁ n ≤ ENNReal.ofReal (Real.exp (e₁ n)) * Z₂ n)
    (he₁ : Tendsto (fun n : ℕ ↦ e₁ n / (n : ℝ)) atTop (𝓝 0))
    (he₂ : Tendsto (fun n : ℕ ↦ e₂ n / (n : ℝ)) atTop (𝓝 0))
    (hZ₁ : Tendsto (fun n : ℕ ↦ gaussPressureRatio (Z₁ n) n) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (Z₂ n) n) atTop (𝓝 P) := by
  have h_lo_lim : Tendsto (fun n : ℕ ↦
      gaussPressureRatio (Z₁ n) n + ((-(e₁ n / (n : ℝ)) : ℝ) : EReal)) atTop (𝓝 P) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((-(e₁ n / (n : ℝ)) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      simpa [Function.comp_def] using continuous_coe_real_ereal.continuousAt.tendsto.comp he₁.neg
    simpa [Function.comp_def] using (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot 0))
      (Or.inr (EReal.coe_ne_top 0))).tendsto.comp (hZ₁.prodMk_nhds h0)
  have h_hi_lim : Tendsto (fun n : ℕ ↦
      gaussPressureRatio (Z₁ n) n + ((e₂ n / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 P) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((e₂ n / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      simpa [Function.comp_def] using continuous_coe_real_ereal.continuousAt.tendsto.comp he₂
    simpa [Function.comp_def] using (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot 0))
      (Or.inr (EReal.coe_ne_top 0))).tendsto.comp (hZ₁.prodMk_nhds h0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hpos, hle₂] with n _ ⟨hp1, hp2⟩ hbound
    have hle := gaussPressureRatio_le_add_of_le_mul n hp1 hp2 hbound
    by_cases h2top : Z₂ n = ⊤
    · simp [h2top]
    · have h1top : Z₁ n ≠ ⊤ := (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr h2top))).ne
      simp only [gaussPressureRatio_def, h1top, h2top, hp1.ne', hp2.ne', ↓reduceIte,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hle ⊢
      linarith
  · filter_upwards [hpos, hle₁] with n ⟨hp1, hp2⟩ hbound
    exact gaussPressureRatio_le_add_of_le_mul n hp2 hp1 hbound

/-- **Li–Wang–Wu–Xu convergence theorem**: for any nonempty `A ⊆ {k | 1 ≤ k}` and any potential
`ψ` with `gaussCylinderVar ψ 1 < ⊤`, the normalized partition-sum sequence converges in `EReal` to
`gaussSubsystemPressure A ψ`. -/
theorem tendsto_gaussSubsystemPressure {A : Set ℕ} {ψ : ℝ → ℝ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty) (hvar1 : gaussCylinderVar ψ 1 < ⊤) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n)
      atTop (𝓝 (gaussSubsystemPressure A ψ)) := by
  obtain ⟨a₀, ha₀⟩ := hne
  let x₀ := infEvalInt 0 (fun _ ↦ a₀)
  have hx₀ : x₀ ∈ gaussSubshift A := infEvalInt_const_mem_gaussSubshift hA ha₀
  have hne_A : A.Nonempty := ⟨a₀, ha₀⟩
  by_cases h1 : gaussPartitionSum A ψ 1 = ⊤
  · have hpt1 : gaussPointwisePartitionSum A ψ 1 x₀ = ⊤ := by
      by_contra hne_top
      exact ((gaussPartitionSum_le_mul_pointwise hA hvar1 1 hx₀).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hne_top))).ne h1
    have hpt_top : ∀ n, 1 ≤ n → gaussPointwisePartitionSum A ψ n x₀ = ⊤ := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction m with
      | zero => exact hpt1
      | succ m ih =>
        have hm1 : gaussPointwisePartitionSum A ψ (m + 1) x₀ = ⊤ := ih (by omega)
        have hle := le_gaussPointwisePartitionSum_add hA hvar1 hx₀ (m + 1) 1
        have hexp_ne : ENNReal.ofReal (Real.exp (-cumVar ψ (m + 1))) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        rw [hm1, hpt1, ENNReal.mul_top ENNReal.top_ne_zero, ENNReal.mul_top hexp_ne] at hle
        exact top_le_iff.mp hle
    have htop_ev : (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n) =ᶠ[atTop]
        fun _ ↦ (⊤ : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_top : gaussPartitionSum A ψ n = ⊤ :=
        top_le_iff.mp (hpt_top n hn ▸ gaussPointwisePartitionSum_le ψ n hx₀)
      simp [gaussPressureRatio_def, hn_top]
    have htend : Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n)
        atTop (𝓝 (⊤ : EReal)) := tendsto_const_nhds.congr' htop_ev.symm
    rw [gaussSubsystemPressure_def, htend.limsup_eq]; exact htend
  · have h1lt : gaussPartitionSum A ψ 1 < ⊤ := lt_top_iff_ne_top.mpr h1
    have hfin : ∀ n : ℕ, gaussPartitionSum A ψ n < ⊤ := fun n ↦ by
      induction n with
      | zero => simp [gaussPartitionSum_zero ⟨x₀, hx₀⟩ ψ]
      | succ m ih => exact (gaussPartitionSum_add_le hA ψ m 1).trans_lt (ENNReal.mul_lt_top ih h1lt)
    have hpos : ∀ n : ℕ, 0 < gaussPartitionSum A ψ n := fun n ↦
      (gaussPointwisePartitionSum_pos hne_A ψ n x₀).trans_le
        (gaussPointwisePartitionSum_le ψ n hx₀)
    let u : ℕ → ℝ := fun n ↦ Real.log (gaussPartitionSum A ψ n).toReal
    have hu : Subadditive u := fun m k ↦ by
      have hm_pos := ENNReal.toReal_pos (hpos m).ne' (hfin m).ne
      have hk_pos := ENNReal.toReal_pos (hpos k).ne' (hfin k).ne
      have hmk_pos := ENNReal.toReal_pos (hpos (m + k)).ne' (hfin (m + k)).ne
      dsimp [u]; rw [← Real.log_mul hm_pos.ne' hk_pos.ne']
      refine Real.log_le_log hmk_pos ?_
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin m).ne (hfin k).ne)
        (gaussPartitionSum_add_le hA ψ m k)
    have hbdd : BddBelow (range fun n : ℕ ↦ u n / (n : ℝ)) := by
      refine ⟨min 0 (ψ x₀), ?_⟩; rintro _ ⟨n, rfl⟩
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hle_tr := ENNReal.toReal_mono (hfin n).ne (exp_mul_le_gaussPartitionSum hA ha₀ ψ n)
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle_tr
        have hlog := Real.log_le_log (Real.exp_pos _) hle_tr
        rw [Real.log_exp] at hlog
        exact (min_le_right _ _).trans ((le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr (by linarith))
    have hlim := hu.tendsto_lim hbdd
    have htend : Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n)
        atTop (𝓝 (hu.lim : EReal)) :=
      (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n _
        simp [gaussPressureRatio_def, (hpos n).ne', (hfin n).ne, u])
    rw [gaussSubsystemPressure_def, htend.limsup_eq]; exact htend

/-- **Li–Wang–Wu–Xu supremum-removal theorem**: under `gaussCylinderVar ψ 1 < ⊤` and
`gaussCylinderVar ψ → 0`, the pointwise partition-sum ratio at any `x₀ ∈ gaussSubshift A`
converges to `gaussSubsystemPressure A ψ`. -/
theorem tendsto_gaussPointwisePartitionSum {A : Set ℕ} {ψ : ℝ → ℝ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hvar1 : gaussCylinderVar ψ 1 < ⊤)
    (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0)) {x₀ : ℝ} (hx₀ : x₀ ∈ gaussSubshift A) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussPointwisePartitionSum A ψ n x₀) n)
      atTop (𝓝 (gaussSubsystemPressure A ψ)) := by
  have hne : A.Nonempty := ⟨cfDigit x₀ 1, (mem_gaussSubshift_iff.mp hx₀).2 1 le_rfl⟩
  exact tendsto_gaussPressureRatio_of_sandwich (e₁ := cumVar ψ) (e₂ := fun _ ↦ 0)
    (Eventually.of_forall fun n ↦
      ⟨(gaussPointwisePartitionSum_pos hne ψ n x₀).trans_le
        (gaussPointwisePartitionSum_le ψ n hx₀),
        gaussPointwisePartitionSum_pos hne ψ n x₀⟩)
    (Eventually.of_forall fun n ↦ by simpa using gaussPointwisePartitionSum_le ψ n hx₀)
    (Eventually.of_forall fun n ↦ gaussPartitionSum_le_mul_pointwise hA hvar1 n hx₀)
    (tendsto_cumVar_div_atTop hvar0) (by simp) (tendsto_gaussSubsystemPressure hA hne hvar1)

end Convergence

/-! ### Section 5: Hanus–Mauldin–Urbański Finite-Alphabet Approximation -/

section FiniteApprox

private lemma le_gaussSubsystemPressure_of_pointwise {A : Set ℕ} {ψ : ℝ → ℝ}
    (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hvar1 : gaussCylinderVar ψ 1 < ⊤)
    (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0)) {x₀ : ℝ} (hx₀ : x₀ ∈ gaussSubshift A)
    {m : ℕ} (hm : 1 ≤ m) (hfin : gaussPointwisePartitionSum A ψ m x₀ ≠ ⊤) :
    (((Real.log (gaussPointwisePartitionSum A ψ m x₀).toReal - cumVar ψ m) / (m : ℝ) : ℝ) :
      EReal) ≤ gaussSubsystemPressure A ψ := by
  have hne : A.Nonempty := ⟨cfDigit x₀ 1, (mem_gaussSubshift_iff.mp hx₀).2 1 le_rfl⟩
  have hkm : ∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal (Real.exp (-(k : ℝ) * cumVar ψ m)) *
        (gaussPointwisePartitionSum A ψ m x₀) ^ k ≤
        gaussPointwisePartitionSum A ψ (k * m) x₀ := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction j with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, neg_one_mul, pow_one, one_mul]
      have hle1 : ENNReal.ofReal (Real.exp (-cumVar ψ m)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith [cumVar_nonneg ψ m]))
      exact (mul_le_mul_of_nonneg_right hle1 zero_le).trans_eq (one_mul _)
    | succ j ih =>
      have hih := ih (by omega)
      have hexp : ENNReal.ofReal (Real.exp (-((j + 1 + 1 : ℕ) : ℝ) * cumVar ψ m)) =
          ENNReal.ofReal (Real.exp (-cumVar ψ m)) *
            ENNReal.ofReal (Real.exp (-((j + 1 : ℕ) : ℝ) * cumVar ψ m)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; push_cast; ring
      have hrew : ENNReal.ofReal (Real.exp (-((j + 1 + 1 : ℕ) : ℝ) * cumVar ψ m)) *
          gaussPointwisePartitionSum A ψ m x₀ ^ (j + 1 + 1) =
          ENNReal.ofReal (Real.exp (-cumVar ψ m)) *
            (gaussPointwisePartitionSum A ψ m x₀ *
              (ENNReal.ofReal (Real.exp (-((j + 1 : ℕ) : ℝ) * cumVar ψ m)) *
                gaussPointwisePartitionSum A ψ m x₀ ^ (j + 1))) := by rw [hexp, pow_succ']; ring
      rw [hrew, show (j + 1 + 1) * m = m + (j + 1) * m by ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih zero_le) zero_le).trans
        (le_gaussPointwisePartitionSum_add hA hvar1 hx₀ m ((j + 1) * m))
  have hsub := (tendsto_gaussPointwisePartitionSum hA hvar1 hvar0 hx₀).comp
    (tendsto_atTop_atTop_of_monotone (fun _ _ hij ↦ Nat.mul_le_mul_right m hij)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hm⟩)
  refine ge_of_tendsto hsub ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  dsimp only [Function.comp_apply]
  by_cases htop : gaussPointwisePartitionSum A ψ (k * m) x₀ = ⊤
  · simp [gaussPressureRatio_def, htop]
  · have hpos_km := gaussPointwisePartitionSum_pos hne ψ (k * m) x₀
    have hpos_m := ENNReal.toReal_pos (gaussPointwisePartitionSum_pos hne ψ m x₀).ne' hfin
    simp only [gaussPressureRatio_def, htop, hpos_km.ne', ↓reduceIte, EReal.coe_le_coe_iff]
    have htr := ENNReal.toReal_mono htop (hkm k hk)
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos hpos_m k)) htr
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hpos_m k).ne', Real.log_exp,
      Real.log_pow] at hlog
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [Nat.cast_mul, div_le_div_iff₀ hm_pos (mul_pos hk_pos hm_pos)]; nlinarith

private lemma ereal_le_of_forall_real_lt {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) < a → (r : EReal) ≤ b) : a ≤ b := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | coe x =>
    induction b using EReal.rec with
    | bot =>
      exact absurd (h (x - 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.bot_lt_coe _))
    | coe y =>
      rw [EReal.coe_le_coe_iff]; by_contra hgt; have hxy : y < x := not_le.mp hgt
      have hmid := h ((x + y) / 2) (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [EReal.coe_le_coe_iff] at hmid; linarith
    | top => exact le_top
  | top =>
    induction b using EReal.rec with
    | bot => exact absurd (h 0 (EReal.coe_lt_top 0)) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe y =>
      have hy := h (y + 1) (EReal.coe_lt_top (y + 1))
      rw [EReal.coe_le_coe_iff] at hy; linarith
    | top => exact le_rfl

/-- **Hanus–Mauldin–Urbański initial-segment approximation**: under `gaussCylinderVar ψ 1 < ⊤` and
`gaussCylinderVar ψ → 0`, full Gauss pressure is the supremum of `gaussSubsystemPressure
(Set.Icc 1 M) ψ` over `M ≥ 1`. -/
theorem gaussPressure_eq_iSup_Icc {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤)
    (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0)) :
    gaussPressure ψ = ⨆ (M : ℕ) (_ : 1 ≤ M), gaussSubsystemPressure (Set.Icc 1 M) ψ := by
  rw [gaussPressure_def]
  have hIcc_sub : ∀ M : ℕ, Set.Icc 1 M ⊆ {k : ℕ | 1 ≤ k} := fun _ _ hk ↦ (Set.mem_Icc.mp hk).1
  refine le_antisymm (ereal_le_of_forall_real_lt fun R hR ↦ ?_)
    (iSup₂_le fun M _ ↦ gaussSubsystemPressure_mono (hIcc_sub M) ψ)
  obtain ⟨R', hRR', hR'P⟩ : ∃ R' : ℝ, R < R' ∧
      (R' : EReal) < gaussSubsystemPressure {k : ℕ | 1 ≤ k} ψ := by
    generalize hP : gaussSubsystemPressure {k : ℕ | 1 ≤ k} ψ = P at hR
    induction P using EReal.rec with
    | bot => exact absurd hR not_lt_bot
    | coe L =>
      rw [EReal.coe_lt_coe_iff] at hR
      exact ⟨(R + L) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨R + 1, by linarith, EReal.coe_lt_top _⟩
  let δ : ℝ := (R' - R) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let x₁ : ℝ := infEvalInt 0 (fun _ ↦ 1)
  have hx₁_full : x₁ ∈ gaussSubshift {k : ℕ | 1 ≤ k} :=
    infEvalInt_const_mem_gaussSubshift Subset.rfl (le_rfl : 1 ≤ 1)
  have hV_ev : ∀ᶠ m : ℕ in atTop, cumVar ψ m / (m : ℝ) < δ :=
    (tendsto_cumVar_div_atTop hvar0).eventually (gt_mem_nhds hδ)
  have hP_ev : ∀ᶠ m : ℕ in atTop,
      (R' : EReal) < gaussPressureRatio (gaussPointwisePartitionSum {k : ℕ | 1 ≤ k} ψ m x₁) m :=
    (tendsto_gaussPointwisePartitionSum Subset.rfl hvar1 hvar0 hx₁_full).eventually
      (lt_mem_nhds hR'P)
  obtain ⟨m, ⟨hm1, hmV⟩, hmP⟩ := ((eventually_ge_atTop 1).and hV_ev |>.and hP_ev).exists
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hexp_lt : ENNReal.ofReal (Real.exp ((m : ℝ) * (R' - δ))) <
      gaussPointwisePartitionSum {k : ℕ | 1 ≤ k} ψ m x₁ := by
    by_cases htop : gaussPointwisePartitionSum {k : ℕ | 1 ≤ k} ψ m x₁ = ⊤
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · have hp := gaussPointwisePartitionSum_pos
        (⟨1, (le_rfl : 1 ≤ 1)⟩ : ({k : ℕ | 1 ≤ k}).Nonempty) ψ m x₁
      simp only [gaussPressureRatio_def, htop, hp.ne', ↓reduceIte, EReal.coe_lt_coe_iff] at hmP
      have hmul_lt : (m : ℝ) * (R' - δ) < Real.log
          (gaussPointwisePartitionSum {k : ℕ | 1 ≤ k} ψ m x₁).toReal := by
        have := (lt_div_iff₀ hm_pos).mp hmP; nlinarith
      have hexp_tr : Real.exp ((m : ℝ) * (R' - δ)) <
          (gaussPointwisePartitionSum {k : ℕ | 1 ≤ k} ψ m x₁).toReal := by
        rw [← Real.exp_log (ENNReal.toReal_pos hp.ne' htop)]; exact Real.exp_lt_exp.mpr hmul_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hp.ne' htop)).mpr hexp_tr |>.trans_eq
        (ENNReal.ofReal_toReal htop)
  rw [gaussPointwisePartitionSum_def, tsum_eq_iSup_sum, lt_iSup_iff] at hexp_lt
  obtain ⟨s, hs⟩ := hexp_lt
  let M : ℕ := max 1 (s.sup fun w ↦ Finset.univ.sup fun i : Fin m ↦ w.val i)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hs_mem : ∀ w ∈ s, ∀ i : Fin m, w.val i ∈ Set.Icc 1 M := fun w hw i ↦
    ⟨w.property i, le_trans (le_trans (Finset.le_sup (f :=
      fun j : Fin m ↦ w.val j) (Finset.mem_univ i))
      (Finset.le_sup (f := fun u : {u : Fin m → ℕ // ∀ j, 1 ≤ u j} ↦
        Finset.univ.sup fun j : Fin m ↦ u.val j) hw)) (le_max_right 1 _)⟩
  have hsum_le : ENNReal.ofReal (Real.exp ((m : ℝ) * (R' - δ))) ≤
      gaussPointwisePartitionSum (Set.Icc 1 M) ψ m x₁ := by
    refine hs.le.trans ?_
    classical
    let emb : {w // w ∈ s} → {u : Fin m → ℕ // ∀ i, u i ∈ Set.Icc 1 M} :=
      fun w ↦ ⟨w.val.val, hs_mem w.val w.property⟩
    have hemb_inj : Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    rw [← Finset.sum_attach s, gaussPointwisePartitionSum_def]
    calc ∑ w ∈ s.attach,
          ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ m (gaussWordParam m w.val.val x₁)))
        = ∑ u ∈ s.attach.image emb,
            ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ m (gaussWordParam m u.val x₁))) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
      _ ≤ ∑' u : {u : Fin m → ℕ // ∀ i, u i ∈ Set.Icc 1 M},
            ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ m (gaussWordParam m u.val x₁))) :=
          sum_le_tsum _
  have hfin_M : gaussPointwisePartitionSum (Set.Icc 1 M) ψ m x₁ ≠ ⊤ := by
    have : Finite {u : Fin m → ℕ // ∀ i, u i ∈ Set.Icc 1 M} := by
      have : Finite (Set.Icc 1 M) := Set.finite_Icc 1 M
      exact Finite.of_equiv (Fin m → Set.Icc 1 M)
        { toFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).property⟩
          invFun := fun w i ↦ ⟨w.val i, w.property i⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    cases nonempty_fintype {u : Fin m → ℕ // ∀ i, u i ∈ Set.Icc 1 M}
    rw [gaussPointwisePartitionSum_def, tsum_fintype]
    exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hx₁_M : x₁ ∈ gaussSubshift (Set.Icc 1 M) :=
    infEvalInt_const_mem_gaussSubshift (hIcc_sub M) ⟨le_rfl, hM1⟩
  have htr_le := ENNReal.toReal_mono hfin_M hsum_le
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr_le
  have hlog_le := Real.log_le_log (Real.exp_pos _) htr_le
  rw [Real.log_exp] at hlog_le
  have hR_le : R ≤ (Real.log (gaussPointwisePartitionSum (Set.Icc 1 M) ψ m x₁).toReal -
      cumVar ψ m) / (m : ℝ) := by
    rw [sub_div]
    have h1 : R' - δ ≤ Real.log (gaussPointwisePartitionSum (Set.Icc 1 M) ψ m x₁).toReal /
        (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by linarith)
    dsimp [δ] at h1 hmV; linarith
  exact (EReal.coe_le_coe_iff.mpr hR_le).trans
    ((le_gaussSubsystemPressure_of_pointwise (hIcc_sub M) hvar1 hvar0 hx₁_M hm1 hfin_M).trans
      (le_iSup₂ (f := fun (M : ℕ) (_ : 1 ≤ M) ↦ gaussSubsystemPressure (Set.Icc 1 M) ψ) M hM1))

/-- **Hanus–Mauldin–Urbański finite-subsystem approximation**: under `gaussCylinderVar ψ 1 < ⊤` and
`gaussCylinderVar ψ → 0`, full Gauss pressure equals the supremum of
`gaussSubsystemPressure F ψ` over all finite nonempty subsets `F ⊂ {k | 1 ≤ k}`. -/
theorem gaussPressure_eq_iSup_finset {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤)
    (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0)) :
    gaussPressure ψ =
      ⨆ (F : Finset ℕ) (_ : F.Nonempty) (_ : (F : Set ℕ) ⊆ {k : ℕ | 1 ≤ k}),
        gaussSubsystemPressure (F : Set ℕ) ψ := by
  rw [gaussPressure_eq_iSup_Icc hvar1 hvar0]
  refine le_antisymm (iSup₂_le fun M hM ↦ ?_) (iSup₂_le fun F hF ↦ iSup_le fun hF1 ↦ ?_)
  · let F : Finset ℕ := Finset.Icc 1 M
    have hFne : F.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hFcoe : (F : Set ℕ) = Set.Icc 1 M := Finset.coe_Icc 1 M
    have hFsub : (F : Set ℕ) ⊆ {k : ℕ | 1 ≤ k} := by
      rw [hFcoe]; exact fun _ hk ↦ (Set.mem_Icc.mp hk).1
    rw [← hFcoe]
    exact le_iSup_of_le F (le_iSup_of_le hFne (le_iSup_of_le hFsub le_rfl))
  · let M : ℕ := F.max' hF
    have hM1 : 1 ≤ M := hF1 (Finset.max'_mem F hF)
    have hsub : (F : Set ℕ) ⊆ Set.Icc 1 M := fun k hk ↦
      ⟨hF1 hk, Finset.le_max' F k (Finset.mem_coe.mp hk)⟩
    exact (gaussSubsystemPressure_mono hsub ψ).trans
      (le_iSup₂ (f := fun (M : ℕ) (_ : 1 ≤ M) ↦ gaussSubsystemPressure (Set.Icc 1 M) ψ) M hM1)

end FiniteApprox

/-! ### Section 6: Geometric Potentials, Continuant Sums, and Concrete Witnesses -/

section GeometricPotential

/-- Affine geometric potential `ψ_{s, c}(x) = -s * log |T'(x)| + c` of the Gauss map. -/
noncomputable def gaussGeomPotential (s c x : ℝ) : ℝ := -s * Real.log |deriv gaussMap x| + c

theorem gaussGeomPotential_def (s c x : ℝ) :
    gaussGeomPotential s c x = -s * Real.log |deriv gaussMap x| + c := by rfl

private lemma gaussGeomPotential_of_mem_gaussFullSubshift (s c : ℝ) {x : ℝ}
    (hx : x ∈ gaussFullSubshift) : gaussGeomPotential s c x = 2 * s * Real.log x + c := by
  have hirr := mem_gaussFullSubshift_iff.mp hx
  rw [gaussGeomPotential_def, abs_deriv_gaussMap_of_irrational hirr.1 hirr.2,
    Real.log_inv, Real.log_pow]; ring

private lemma abs_log_sub_le_log_two_of_cfDigit_one {x y : ℝ}
    (hx : x ∈ gaussFullSubshift) (hy : y ∈ gaussFullSubshift) (hd : cfDigit x 1 = cfDigit y 1) :
    |Real.log x - Real.log y| ≤ Real.log 2 := by
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm]; exact this hy hx hd.symm (le_of_not_ge hyx)
  let m : ℕ := cfDigit x 1
  have hx_irr := mem_gaussFullSubshift_iff.mp hx
  have hy_irr := mem_gaussFullSubshift_iff.mp hy
  have hm : 1 ≤ m := (irrational_iff_forall_one_le_cfDigit hx_irr.1).mp hx_irr.2 1 le_rfl
  have hx_mem : x ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)) :=
    mem_Ioo_cfDigit_one hx_irr.1 hx_irr.2
  have hy_mem : y ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)) := by
    rw [show m = cfDigit y 1 from hd]; exact mem_Ioo_cfDigit_one hy_irr.1 hy_irr.2
  have hx_pos := (gaussFullSubshift_subset_Ioo hx).1
  have hy_pos := (gaussFullSubshift_subset_Ioo hy).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy_pos hyx)),
    ← Real.log_div hx_pos.ne' hy_pos.ne']
  refine Real.log_le_log (div_pos hx_pos hy_pos) ?_
  have hdiv : x / y ≤ (1 / (m : ℝ)) / (1 / ((m : ℝ) + 1)) :=
    div_le_div₀ (by positivity) hx_mem.2.le (one_div_pos.mpr (by positivity)) hy_mem.1.le
  refine hdiv.trans ?_
  have hsimp : (1 / (m : ℝ)) / (1 / ((m : ℝ) + 1)) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp
  rw [hsimp, div_le_iff₀ hm_pos]
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- Level-`1` cylinder variation of `gaussGeomPotential s c` is finite (`≤ 2 |s| log 2`). -/
theorem gaussCylinderVar_gaussGeomPotential_one_lt_top (s c : ℝ) :
    gaussCylinderVar (gaussGeomPotential s c) 1 < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * |s| * Real.log 2))
  rw [gaussCylinderVar_def]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hd ↦ ENNReal.ofReal_le_ofReal ?_
  rw [gaussGeomPotential_of_mem_gaussFullSubshift s c hx,
    gaussGeomPotential_of_mem_gaussFullSubshift s c hy]
  have hsub : 2 * s * Real.log x + c - (2 * s * Real.log y + c) =
      2 * s * (Real.log x - Real.log y) := by ring
  rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left
    (abs_log_sub_le_log_two_of_cfDigit_one hx hy (hd 1 le_rfl le_rfl)) (by positivity)

private lemma abs_log_sub_le_of_cfDigit_eq {m : ℕ} (hm : 1 ≤ m) {x y : ℝ}
    (hx : x ∈ gaussFullSubshift) (hy : y ∈ gaussFullSubshift)
    (hd : ∀ k, 1 ≤ k → k ≤ m + 1 → cfDigit x k = cfDigit y k) :
    |Real.log x - Real.log y| ≤ 1 / (m : ℝ) := by
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm]; exact this hy hx (fun k hk1 hkm ↦ (hd k hk1 hkm).symm) (le_of_not_ge hyx)
  have hx_irr := mem_gaussFullSubshift_iff.mp hx
  have hy_irr := mem_gaussFullSubshift_iff.mp hy
  have hx_pos := (gaussFullSubshift_subset_Ioo hx).1
  have hy_pos := (gaussFullSubshift_subset_Ioo hy).1
  let a : ℕ → ℕ := cfDigit x
  have ha : ∀ j, 1 ≤ j → 1 ≤ a j := (irrational_iff_forall_one_le_cfDigit hx_irr.1).mp hx_irr.2
  have han : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ a j := fun j hj _ ↦ ha j hj
  let tx : ℝ := gaussMap^[m + 1] x
  let ty : ℝ := gaussMap^[m + 1] y
  have htx : tx ∈ Set.Ico (0 : ℝ) 1 := iterate_gaussMap_mem_Ico hx_irr.1 (m + 1)
  have hty : ty ∈ Set.Ico (0 : ℝ) 1 := iterate_gaussMap_mem_Ico hy_irr.1 (m + 1)
  have hx_eval : x = cylinderParamEval a (m + 1) tx := by
    rw [cylinderParamEval_eq_foldr han htx.1]; exact eq_foldr_gaussBranch_cfDigit hx_irr.1 (m + 1)
  have hy_eval : y = cylinderParamEval a (m + 1) ty := by
    rw [cylinderParamEval_eq_foldr han hty.1]
    have hmap : (List.range (m + 1)).map (fun i ↦ (a (i + 1) : ℝ)) =
        (List.range (m + 1)).map (fun i ↦ (cfDigit y (i + 1) : ℝ)) :=
      List.map_congr_left fun i hi ↦ by
        have := List.mem_range.mp hi; exact congrArg Nat.cast (hd (i + 1) (by omega) (by omega))
    rw [hmap, ← eq_foldr_gaussBranch_cfDigit hy_irr.1 (m + 1)]
  have hsub := cylinderParamEval_sub han hty.1 htx.1
  rw [← hx_eval, ← hy_eval] at hsub
  have hdx_pos := cylinderParamEval_den_pos han htx.1
  have hdy_pos := cylinderParamEval_den_pos han hty.1
  have hp_eq : cfNumSeqInt 0 a (m + 1) = (cfDenSeq (fun i ↦ a (i + 1)) m : ℤ) := by
    have h0 : a 0 = 0 := cfDigit_zero x
    rw [show (0 : ℤ) = (a 0 : ℤ) by simp [h0], cfNumSeqInt_natCast, cfNumSeq_zero_head_succ h0]
  have hp_ge : (m : ℝ) ≤ (cfNumSeqInt 0 a (m + 1) : ℝ) := by
    rw [hp_eq, Int.cast_natCast]
    exact_mod_cast le_cfDenSeq (a := fun i ↦ a (i + 1)) (n := m)
      fun j hj _ ↦ ha (j + 1) (by omega)
  have hq_ge : (1 : ℝ) ≤ (cfDenSeq a (m + 1) : ℝ) := by exact_mod_cast one_le_cfDenSeq han
  have hnumy_ge : (m : ℝ) ≤
      (cfNumSeqInt 0 a (m + 1) : ℝ) + ty * (cfNumZeroPrev a (m + 1) : ℝ) :=
    hp_ge.trans (le_add_of_nonneg_right
      (mul_nonneg hty.1 (by exact_mod_cast cfNumZeroPrev_nonneg a (m + 1))))
  have hdx_ge : (1 : ℝ) ≤ (cfDenSeq a (m + 1) : ℝ) + tx * (cfDenPrev a (m + 1) : ℝ) :=
    hq_ge.trans (le_add_of_nonneg_right (mul_nonneg htx.1 (Nat.cast_nonneg _)))
  have hnumy_pos : 0 < (cfNumSeqInt 0 a (m + 1) : ℝ) + ty * (cfNumZeroPrev a (m + 1) : ℝ) :=
    (Nat.cast_pos.mpr hm).trans_le hnumy_ge
  have hratio_eq : (x - y) / y =
      ((-1 : ℝ) ^ (m + 1) * (tx - ty)) /
        (((cfDenSeq a (m + 1) : ℝ) + tx * (cfDenPrev a (m + 1) : ℝ)) *
          ((cfNumSeqInt 0 a (m + 1) : ℝ) + ty * (cfNumZeroPrev a (m + 1) : ℝ))) := by
    rw [hsub, hy_eval, cylinderParamEval_def]
    field_simp [hdx_pos.ne', hdy_pos.ne', hnumy_pos.ne']
  have htxy : |(-1 : ℝ) ^ (m + 1) * (tx - ty)| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
    exact ⟨by linarith [htx.1, hty.2], by linarith [htx.2, hty.1]⟩
  have hratio_le : (x - y) / y ≤ 1 / (m : ℝ) := by
    have hnn : 0 ≤ (x - y) / y := div_nonneg (sub_nonneg.mpr hyx) hy_pos.le
    rw [← abs_of_nonneg hnn, hratio_eq, abs_div, abs_of_pos (mul_pos hdx_pos hnumy_pos)]
    exact (div_le_div_of_nonneg_right htxy (mul_pos hdx_pos hnumy_pos).le).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (by nlinarith))
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy_pos hyx)),
    ← Real.log_div hx_pos.ne' hy_pos.ne']
  have hexp : x / y ≤ Real.exp ((x - y) / y) := by
    calc x / y = (x - y) / y + 1 := by field_simp [hy_pos.ne']; ring
      _ ≤ Real.exp ((x - y) / y) := Real.add_one_le_exp _
  exact (Real.log_le_log (div_pos hx_pos hy_pos) hexp).trans ((Real.log_exp _).le.trans hratio_le)

/-- Cylinder variation of `gaussGeomPotential s c` converges to `0` as `n → ∞`. -/
theorem tendsto_gaussCylinderVar_gaussGeomPotential (s c : ℝ) :
    Tendsto (gaussCylinderVar (gaussGeomPotential s c)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * |s| * (1 / ((n - 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ 2 * |s| * (1 / ((n - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 2 * |s| * (1 / (m : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * |s|)).mul tendsto_one_div_atTop_nhds_zero_nat
      exact (tendsto_add_atTop_iff_nat 1).mp (by simpa using h1)
    simpa using ENNReal.tendsto_ofReal hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel, gaussCylinderVar_def]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hd ↦ ENNReal.ofReal_le_ofReal ?_
  rw [gaussGeomPotential_of_mem_gaussFullSubshift s c hx,
    gaussGeomPotential_of_mem_gaussFullSubshift s c hy]
  have hsub : 2 * s * Real.log x + c - (2 * s * Real.log y + c) =
      2 * s * (Real.log x - Real.log y) := by ring
  rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (abs_log_sub_le_of_cfDigit_eq hm hx hy hd) (by positivity)

/-- Level-`n` continuant partition sum `Q_n(A, s, c) = ∑'_{w ∈ A^n} e^{n c} (q_n(w)^2)^{-s}`. -/
noncomputable def gaussContinuantSum (A : Set ℕ) (s c : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
    ENNReal.ofReal (Real.exp ((n : ℝ) * c) * (((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) ^ (-s)))

theorem gaussContinuantSum_def (A : Set ℕ) (s c : ℝ) (n : ℕ) :
    gaussContinuantSum A s c n =
      ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ A},
        ENNReal.ofReal
          (Real.exp ((n : ℝ) * c) * (((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) ^ (-s))) := by rfl

/-- Continuant partition-sum limit formula for `gaussGeomPotential s c` (`0 ≤ s`). -/
theorem tendsto_gaussContinuantSum {A : Set ℕ} (hA : A ⊆ {k : ℕ | 1 ≤ k}) (hne : A.Nonempty)
    {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussContinuantSum A s c n) n)
      atTop (𝓝 (gaussSubsystemPressure A (gaussGeomPotential s c))) := by
  obtain ⟨x₀, hx₀⟩ := gaussSubshift_nonempty hA hne
  have hx₀_full : x₀ ∈ gaussFullSubshift := gaussSubshift_mono hA hx₀
  have hpos_Q : ∀ n : ℕ, 0 < gaussContinuantSum A s c n := fun n ↦ by
    obtain ⟨a₀, ha₀⟩ := hne
    let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ A} := ⟨fun _ ↦ a₀, fun _ ↦ ha₀⟩
    have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w₀.val) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq (fun _ ↦ hA ha₀) j)
    rw [gaussContinuantSum_def]
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (sq_pos_of_pos hq) (-s)))).trans_le
      (le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A} ↦
        ENNReal.ofReal
          (Real.exp ((n : ℝ) * c) * (((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) ^ (-s)))) w₀)
  have hbirk_eq : ∀ (n : ℕ) (w : Fin n → ℕ),
      gaussBirkhoffSum (gaussGeomPotential s c) n (gaussWordParam n w x₀) =
        -s * (∑ k ∈ Finset.range n,
          Real.log |deriv gaussMap (gaussMap^[k] (gaussWordParam n w x₀))|) + (n : ℝ) * c :=
    fun _ _ ↦ by
      simp [gaussBirkhoffSum_def, gaussGeomPotential_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hZ_le_Q : ∀ n : ℕ,
      gaussPointwisePartitionSum A (gaussGeomPotential s c) n x₀ ≤
        gaussContinuantSum A s c n := fun n ↦ by
    rw [gaussPointwisePartitionSum_def, gaussContinuantSum_def]
    refine tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal ?_
    have hw1 : ∀ i, 1 ≤ w.val i := fun i ↦ hA (w.property i)
    have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.val) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hw1 j)
    have hlog := log_cfDenSeq_sq_le_sum_log_abs_deriv_gaussMap n hw1 hx₀_full
    have hle : gaussBirkhoffSum (gaussGeomPotential s c) n (gaussWordParam n w.val x₀) ≤
        (n : ℝ) * c + Real.log ((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) * (-s) := by
      rw [hbirk_eq]; nlinarith
    calc Real.exp (gaussBirkhoffSum (gaussGeomPotential s c) n (gaussWordParam n w.val x₀))
        ≤ Real.exp ((n : ℝ) * c + Real.log ((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) * (-s)) :=
          Real.exp_le_exp.mpr hle
      _ = Real.exp ((n : ℝ) * c) * (((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) ^ (-s)) := by
          rw [Real.exp_add, ← Real.rpow_def_of_pos (sq_pos_of_pos hq)]
  have hQ_le_Z : ∀ n : ℕ,
      gaussContinuantSum A s c n ≤
        ENNReal.ofReal (Real.exp (s * Real.log 4)) *
          gaussPointwisePartitionSum A (gaussGeomPotential s c) n x₀ := fun n ↦ by
    rw [gaussContinuantSum_def, gaussPointwisePartitionSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw1 : ∀ i, 1 ≤ w.val i := fun i ↦ hA (w.property i)
    have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.val) n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hw1 j)
    have hlog := sum_log_abs_deriv_gaussMap_le_log_four_mul_cfDenSeq_sq n hw1 hx₀_full
    rw [Real.log_mul (by norm_num) (sq_pos_of_pos hq).ne'] at hlog
    have hge : (n : ℝ) * c + Real.log ((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) * (-s) ≤
        s * Real.log 4 +
          gaussBirkhoffSum (gaussGeomPotential s c) n (gaussWordParam n w.val x₀) := by
      rw [hbirk_eq]; nlinarith
    calc Real.exp ((n : ℝ) * c) * (((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) ^ (-s))
        = Real.exp ((n : ℝ) * c + Real.log ((cfDenSeq (gaussWordSeq w.val) n : ℝ) ^ 2) * (-s)) := by
          rw [Real.exp_add, ← Real.rpow_def_of_pos (sq_pos_of_pos hq)]
      _ ≤ Real.exp (s * Real.log 4 +
            gaussBirkhoffSum (gaussGeomPotential s c) n (gaussWordParam n w.val x₀)) :=
          Real.exp_le_exp.mpr hge
  exact tendsto_gaussPressureRatio_of_sandwich
    (Z₁ := fun n ↦ gaussPointwisePartitionSum A (gaussGeomPotential s c) n x₀)
    (Z₂ := gaussContinuantSum A s c) (e₁ := fun _ ↦ 0) (e₂ := fun _ ↦ s * Real.log 4)
    (Eventually.of_forall fun n ↦ ⟨gaussPointwisePartitionSum_pos hne _ n x₀, hpos_Q n⟩)
    (Eventually.of_forall hQ_le_Z) (Eventually.of_forall fun n ↦ by simpa using hZ_le_Q n)
    (by simp) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (tendsto_gaussPointwisePartitionSum hA
      (gaussCylinderVar_gaussGeomPotential_one_lt_top s c)
      (tendsto_gaussCylinderVar_gaussGeomPotential s c) hx₀)

/-- Concrete binary-subshift entropy witness:
`gaussSubsystemPressure (Set.Icc 1 2) (gaussGeomPotential 0 0) = Real.log 2`. -/
theorem gaussSubsystemPressure_Icc_one_two_zero :
    gaussSubsystemPressure (Set.Icc 1 2) (gaussGeomPotential 0 0) = (Real.log 2 : EReal) := by
  have htend := tendsto_gaussContinuantSum (A := Set.Icc 1 2)
    (fun _ hk ↦ (Set.mem_Icc.mp hk).1) ⟨1, by norm_num⟩ le_rfl 0
  have heq : (fun n : ℕ ↦ gaussPressureRatio (gaussContinuantSum (Set.Icc 1 2) 0 0 n) n) =ᶠ[atTop]
      fun _ ↦ (Real.log 2 : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcard : gaussContinuantSum (Set.Icc 1 2) 0 0 n = (2 : ℝ≥0∞) ^ n := by
      let eqv : {u : Fin n → ℕ // ∀ i, u i ∈ Set.Icc 1 2} ≃ (Fin n → Bool) :=
        { toFun := fun w i ↦ w.val i == 2
          invFun := fun f ↦ ⟨fun i ↦ if f i then 2 else 1,
            fun _ ↦ by dsimp only; split_ifs <;> norm_num⟩
          left_inv := fun w ↦ by
            ext i; dsimp only
            have hi := Set.mem_Icc.mp (w.property i)
            rcases (by omega : w.val i = 1 ∨ w.val i = 2) with h1 | h2
            · simp [h1]
            · simp [h2]
          right_inv := fun f ↦ by ext i; dsimp only; cases f i <;> simp }
      rw [gaussContinuantSum_def, ← eqv.symm.tsum_eq]; simp [tsum_fintype]
    have hne_top : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have hne_zero : ((2 : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    simp only [hcard, gaussPressureRatio_def, hne_top, hne_zero, ↓reduceIte, EReal.coe_eq_coe_iff]
    rw [ENNReal.toReal_pow, show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.log_pow,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' heq.symm)

/-- Concrete countable-alphabet entropy witness:
`gaussPressure (gaussGeomPotential 0 0) = ⊤`. -/
theorem gaussPressure_gaussGeomPotential_zero :
    gaussPressure (gaussGeomPotential 0 0) = ⊤ := by
  rw [gaussPressure_def]
  have htend := tendsto_gaussContinuantSum (A := {k : ℕ | 1 ≤ k}) Subset.rfl
    ⟨1, (le_rfl : 1 ≤ 1)⟩ le_rfl 0
  have heq : (fun n : ℕ ↦ gaussPressureRatio (gaussContinuantSum {k : ℕ | 1 ≤ k} 0 0 n) n) =ᶠ[atTop]
      fun _ ↦ (⊤ : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hinf : Infinite {u : Fin n → ℕ // ∀ i, u i ∈ {k : ℕ | 1 ≤ k}} :=
      Infinite.of_injective
        (fun m : ℕ ↦ (⟨fun _ ↦ m + 1, fun _ ↦ by dsimp; omega⟩ :
          {u : Fin n → ℕ // ∀ i, u i ∈ {k : ℕ | 1 ≤ k}}))
        fun m₁ m₂ h ↦ by
          have := congr_fun (congrArg Subtype.val h) ⟨0, hn⟩; dsimp at this; omega
    have hsum_top : gaussContinuantSum {k : ℕ | 1 ≤ k} 0 0 n = ⊤ := by
      rw [gaussContinuantSum_def]; simp
    simp [gaussPressureRatio_def, hsum_top]
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' heq.symm)

end GeometricPotential

end GenContFract
