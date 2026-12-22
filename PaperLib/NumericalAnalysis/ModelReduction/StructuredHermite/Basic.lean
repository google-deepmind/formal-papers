module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Structured Hermite Interpolation, Oblique Frequency Projectors, and Realification

Complex matrix-calculus foundations, oblique Petrov–Galerkin error factorizations, the
Beattie–Gugercin (2009) structured Hermite interpolation theorem, and realification of complex
projection bases for factored frequency-domain transfer functions `H(s) = G(s) * (K(s))⁻¹ * F(s)`.
Finite complex matrices carry Mathlib's `ℓ^∞` operator norm (`open scoped Matrix.Norms.Operator`).

## Main declarations

* `Matrix.contDiffAt_iff_apply`, `Matrix.analyticAt_iff_apply`, `Matrix.iteratedDeriv_apply`,
  `Matrix.iteratedDeriv_mul`, `Matrix.analyticAt_inv_of_isUnit`,
  `Matrix.eventually_isUnit_and_analyticAt_inv_iff`, `Matrix.iteratedDeriv_mul_eq_zero_two_sided`.
* `Matrix.structuredTransfer`, `Matrix.structuredRedStiff`, `Matrix.structuredRedTransfer`,
  `Matrix.structuredRightProj`, `Matrix.structuredLeftProj`, `Matrix.structuredRedStiffBil`,
  `Matrix.structuredRedTransferBil`,
  `Matrix.structuredTransfer_sub_structuredRedTransfer_eq_two_sided`.
* `Matrix.forall_col_mem_range_mulVecLin_iff_exists_mul`,
  `Matrix.structuredTransfer_iteratedDeriv_eq_of_right`,
  `Matrix.structuredTransfer_iteratedDeriv_eq_of_left`,
  `Matrix.iteratedDeriv_conjTranspose_dual_eq`,
  `Matrix.structuredTransfer_iteratedDeriv_eq_of_two_sided`,
  `Matrix.structuredTransferBil_iteratedDeriv_eq_of_two_sided`.
* `Matrix.realifyCols`, `Matrix.range_mulVecLin_le_realifyCols`,
  `Matrix.range_map_star_mulVecLin_le_realifyCols`,
  `Matrix.structuredTransfer_realifyCols_iteratedDeriv_eq_conjPair`.

## References

* Quirin Aumann, Steffen W. R. Werner, *Structured model order reduction for vibro-acoustic
  problems using interpolation and balancing methods*, arXiv:2201.06518 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped ContDiff Matrix Matrix.Norms.Operator Topology ComplexConjugate

namespace Matrix

/-! ### 1. Entrywise Regularity, Matrix Leibniz Rule, and Analyticity of Matrix Inverses -/

section MatrixCalculus

private noncomputable def entryCLM {I J : Type*} (i : I) (j : J) :
    Matrix I J ℂ →L[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    change Continuous (fun X : I → J → ℂ ↦ X i j)
    exact (continuous_apply j).comp (continuous_apply i)

private noncomputable def singleEntryCLM {I J : Type*}
    [DecidableEq I] [DecidableEq J] (i : I) (j : J) : ℂ →L[ℂ] Matrix I J ℂ where
  toFun c := Matrix.of fun i' j' ↦ if i = i' ∧ j = j' then c else 0
  map_add' a b := by ext i' j'; by_cases h : i = i' ∧ j = j' <;> simp [h]
  map_smul' a b := by ext i' j'; by_cases h : i = i' ∧ j = j' <;> simp [h]
  cont := by
    change Continuous (fun (c : ℂ) (i' : I) (j' : J) ↦ if i = i' ∧ j = j' then c else 0)
    refine continuous_pi fun i' ↦ continuous_pi fun j' ↦ ?_
    by_cases h : i = i' ∧ j = j'
    · simp only [h]; exact continuous_id
    · simp only [h, ↓reduceIte]; exact continuous_const

private lemma sum_singleEntryCLM {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (X : Matrix I J ℂ) :
    (∑ i : I, ∑ j : J, singleEntryCLM i j (X i j)) = X := by
  ext i' j'; simp [singleEntryCLM, Matrix.sum_apply, ite_and]

section Rectangular

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

/-- Entrywise characterization of `C^N`-smoothness over `ℂ` at `σ` for `A : ℂ → Matrix I J ℂ`. -/
theorem contDiffAt_iff_apply {N : ℕ∞ω} {A : ℂ → Matrix I J ℂ} {σ : ℂ} :
    ContDiffAt ℂ N A σ ↔ ∀ i j, ContDiffAt ℂ N (fun s ↦ A s i j) σ := by
  classical
  refine ⟨fun hA i j ↦ (entryCLM i j).contDiff.contDiffAt.comp σ hA, fun h ↦ ?_⟩
  simpa only [sum_singleEntryCLM] using
    (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (singleEntryCLM i j).contDiff.contDiffAt.comp σ (h i j) :
      ContDiffAt ℂ N (fun s ↦ ∑ i : I, ∑ j : J, singleEntryCLM i j (A s i j)) σ)

/-- Entrywise characterization of complex analyticity at `σ` for `A : ℂ → Matrix I J ℂ`. -/
theorem analyticAt_iff_apply {A : ℂ → Matrix I J ℂ} {σ : ℂ} :
    AnalyticAt ℂ A σ ↔ ∀ i j, AnalyticAt ℂ (fun s ↦ A s i j) σ := by
  classical
  refine ⟨fun hA i j ↦ ((entryCLM i j).analyticAt (A σ)).fun_comp_of_eq hA rfl, fun h ↦ ?_⟩
  simpa only [sum_singleEntryCLM] using
    (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        ((singleEntryCLM i j).analyticAt (A σ i j)).fun_comp_of_eq (h i j) rfl :
      AnalyticAt ℂ (fun s ↦ ∑ i : I, ∑ j : J, singleEntryCLM i j (A s i j)) σ)

/-- Entrywise evaluation of `iteratedDeriv k A σ` for a `C^k`-smooth matrix family `A` at `σ`. -/
theorem iteratedDeriv_apply {k : ℕ} {A : ℂ → Matrix I J ℂ} {σ : ℂ}
    (hA : ContDiffAt ℂ k A σ) (i : I) (j : J) :
    iteratedDeriv k A σ i j = iteratedDeriv k (fun s ↦ A s i j) σ :=
  (congrArg (fun p : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ ↦ p fun _ ↦ 1)
    ((entryCLM i j).iteratedFDeriv_comp_left hA (le_refl (k : ℕ∞ω)))).symm

/-- Matrix multiplication preserves `C^N`-smoothness over `ℂ` at `σ`. -/
theorem contDiffAt_mul {N : ℕ∞ω} {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J L ℂ} {σ : ℂ}
    (hA : ContDiffAt ℂ N A σ) (hB : ContDiffAt ℂ N B σ) :
    ContDiffAt ℂ N (fun s ↦ A s * B s) σ := by
  rw [contDiffAt_iff_apply] at hA hB ⊢
  intro i l; simp only [Matrix.mul_apply]; exact ContDiffAt.sum fun j _ ↦ (hA i j).mul (hB j l)

/-- Matrix multiplication preserves complex analyticity at `σ`. -/
theorem analyticAt_mul {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J L ℂ} {σ : ℂ}
    (hA : AnalyticAt ℂ A σ) (hB : AnalyticAt ℂ B σ) :
    AnalyticAt ℂ (fun s ↦ A s * B s) σ := by
  rw [analyticAt_iff_apply] at hA hB ⊢
  intro i l; simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (hA i j).fun_mul (hB j l)

/-- **Noncommutative matrix Leibniz product rule** at `σ` for `C^k`-smooth matrix families. -/
theorem iteratedDeriv_mul {k : ℕ} {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J L ℂ} {σ : ℂ}
    (hA : ContDiffAt ℂ k A σ) (hB : ContDiffAt ℂ k B σ) :
    iteratedDeriv k (fun s ↦ A s * B s) σ =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℂ) • (iteratedDeriv m A σ * iteratedDeriv (k - m) B σ) := by
  have hA' := contDiffAt_iff_apply.mp hA; have hB' := contDiffAt_iff_apply.mp hB
  ext i l; rw [iteratedDeriv_apply (contDiffAt_mul hA hB) i l]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [_root_.iteratedDeriv_fun_sum fun j _ ↦ (hA' i j).mul (hB' j l)]
  have hterm : ∀ j : J, iteratedDeriv k (fun s ↦ A s i j * B s j l) σ =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℂ) * (iteratedDeriv m A σ i j * iteratedDeriv (k - m) B σ j l) := fun j ↦ by
    rw [_root_.iteratedDeriv_fun_mul (hA' i j) (hB' j l)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [iteratedDeriv_apply (hA.of_le (Nat.cast_le.mpr hmk)) i j,
      iteratedDeriv_apply (hB.of_le (Nat.cast_le.mpr (Nat.sub_le k m))) j l, mul_assoc]
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Right vanishing-order propagation up to order `k` for `C^k`-smooth matrix products at `σ`. -/
theorem iteratedDeriv_mul_eq_zero_of_right {k : ℕ} {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J L ℂ}
    {σ : ℂ} (hA : ContDiffAt ℂ k A σ) (hB : ContDiffAt ℂ k B σ)
    (hB0 : ∀ m ≤ k, iteratedDeriv m B σ = 0) {m : ℕ} (hm : m ≤ k) :
    iteratedDeriv m (fun s ↦ A s * B s) σ = 0 := by
  rw [iteratedDeriv_mul (hA.of_le (Nat.cast_le.mpr hm)) (hB.of_le (Nat.cast_le.mpr hm))]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [hB0 (m - r) ((Nat.sub_le m r).trans hm), Matrix.mul_zero, smul_zero]

/-- Left vanishing-order propagation up to order `k` for `C^k`-smooth matrix products at `σ`. -/
theorem iteratedDeriv_mul_eq_zero_of_left {k : ℕ} {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J L ℂ}
    {σ : ℂ} (hA : ContDiffAt ℂ k A σ) (hB : ContDiffAt ℂ k B σ)
    (hA0 : ∀ m ≤ k, iteratedDeriv m A σ = 0) {m : ℕ} (hm : m ≤ k) :
    iteratedDeriv m (fun s ↦ A s * B s) σ = 0 := by
  rw [iteratedDeriv_mul (hA.of_le (Nat.cast_le.mpr hm)) (hB.of_le (Nat.cast_le.mpr hm))]
  exact Finset.sum_eq_zero fun r hr ↦ by
    rw [hA0 r ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hm), Matrix.zero_mul, smul_zero]

/-- Two-sided vanishing-order propagation up to `k + θ + 1` when `A` vanishes up to `θ` and `B`
vanishes up to `k` at `σ`. -/
theorem iteratedDeriv_mul_eq_zero_two_sided {k θ : ℕ} {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J L ℂ}
    {σ : ℂ} (hA : ContDiffAt ℂ (k + θ + 1 : ℕ) A σ) (hB : ContDiffAt ℂ (k + θ + 1 : ℕ) B σ)
    (hA0 : ∀ i ≤ θ, iteratedDeriv i A σ = 0) (hB0 : ∀ j ≤ k, iteratedDeriv j B σ = 0)
    {n : ℕ} (hn : n ≤ k + θ + 1) :
    iteratedDeriv n (fun s ↦ A s * B s) σ = 0 := by
  rw [iteratedDeriv_mul (hA.of_le (Nat.cast_le.mpr hn)) (hB.of_le (Nat.cast_le.mpr hn))]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : m ≤ θ
  · rw [hA0 m hm, Matrix.zero_mul, smul_zero]
  · rw [hB0 (n - m) (by omega), Matrix.mul_zero, smul_zero]

end Rectangular

section InverseAnalyticity

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma analyticAt_det {K : ℂ → Matrix I I ℂ} {σ : ℂ} (hK : AnalyticAt ℂ K σ) :
    AnalyticAt ℂ (fun s ↦ (K s).det) σ := by
  have hK' := analyticAt_iff_apply.mp hK; simp_rw [det_apply']
  exact Finset.analyticAt_fun_sum Finset.univ fun p _ ↦
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hK' (p i) i)

private lemma analyticAt_adjugate {K : ℂ → Matrix I I ℂ} {σ : ℂ} (hK : AnalyticAt ℂ K σ) :
    AnalyticAt ℂ (fun s ↦ (K s).adjugate) σ := by
  have hK' := analyticAt_iff_apply.mp hK
  refine analyticAt_iff_apply.mpr fun i j ↦ ?_; simp_rw [adjugate_apply]
  refine analyticAt_det (analyticAt_iff_apply.mpr fun r c ↦ ?_)
  by_cases hr : r = j <;> simp [updateRow_apply, hr, analyticAt_const, hK' r c]

/-- **Cramer-rule analyticity of nonsingular matrix inverses** at `σ`. -/
theorem analyticAt_inv_of_isUnit {K : ℂ → Matrix I I ℂ} {σ : ℂ}
    (hK : AnalyticAt ℂ K σ) (hu : IsUnit (K σ)) :
    (∀ᶠ s in 𝓝 σ, IsUnit (K s)) ∧ AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ := by
  have hdet := analyticAt_det hK; have hadj' := analyticAt_iff_apply.mp (analyticAt_adjugate hK)
  have hdet_ne : (K σ).det ≠ 0 := ((isUnit_iff_isUnit_det (K σ)).mp hu).ne_zero
  refine ⟨(hdet.continuousAt.eventually_ne hdet_ne).mono fun s hs ↦
    (isUnit_iff_isUnit_det (K s)).mpr hs.isUnit, analyticAt_iff_apply.mpr fun i j ↦ ?_⟩
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hdet.inv hdet_ne).fun_mul (hadj' i j)

/-- `K` is locally nonsingular near `σ` with analytic inverse at `σ` iff `K` agrees near `σ` with
an analytic family nonsingular at `σ`. -/
theorem eventually_isUnit_and_analyticAt_inv_iff {K : ℂ → Matrix I I ℂ} {σ : ℂ} :
    ((∀ᶠ s in 𝓝 σ, IsUnit (K s)) ∧ AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ) ↔
      ∃ K₀ : ℂ → Matrix I I ℂ, K =ᶠ[𝓝 σ] K₀ ∧ AnalyticAt ℂ K₀ σ ∧ IsUnit (K₀ σ) := by
  constructor
  · rintro ⟨hev, hinv⟩; have huσ : IsUnit (K σ) := hev.self_of_nhds
    refine ⟨fun s ↦ ((K s)⁻¹)⁻¹,
      hev.mono fun s hs ↦ (nonsing_inv_nonsing_inv (K s) ((isUnit_iff_isUnit_det _).mp hs)).symm,
      (analyticAt_inv_of_isUnit hinv (isUnit_nonsing_inv_iff.mpr huσ)).2, ?_⟩
    dsimp only; rwa [nonsing_inv_nonsing_inv (K σ) ((isUnit_iff_isUnit_det (K σ)).mp huσ)]
  · rintro ⟨K₀, hEq, hK₀, hu₀⟩; obtain ⟨hev₀, hinv₀⟩ := analyticAt_inv_of_isUnit hK₀ hu₀
    exact ⟨hev₀.mp (hEq.mono fun s hs h0 ↦ hs ▸ h0),
      hinv₀.congr (hEq.symm.mono fun s hs ↦ congrArg Inv.inv hs)⟩

end InverseAnalyticity

section ConjugateMirror

private lemma scalar_iteratedDeriv_conj_comp_conj (n : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv n (fun z ↦ star (f (star z))) = fun z ↦ star (iteratedDeriv n f (star z)) := by
  induction n with
  | zero => funext z; simp
  | succ n ih =>
    funext z; rw [iteratedDeriv_succ, ih]
    change deriv (conj ∘ iteratedDeriv n f ∘ conj) z = _
    rw [deriv_conj_conj]; simp [Function.comp_apply, iteratedDeriv_succ]

variable {P M : Type*} [Fintype P] [Fintype M]

/-- If `E` is complex-analytic at `σ`, then `z ↦ (E (star z)).map star` is analytic at `star σ`. -/
theorem analyticAt_map_star_comp_star {E : ℂ → Matrix P M ℂ} {σ : ℂ} (hE : AnalyticAt ℂ E σ) :
    AnalyticAt ℂ (fun z ↦ (E (star z)).map star) (star σ) :=
  analyticAt_iff_apply.mpr fun i j ↦ by
    simpa only [Matrix.map_apply, Complex.star_def, Function.comp_def] using
      ((analyticAt_iff_apply.mp hE) i j).conj_conj

/-- Iterated derivatives of `z ↦ (E (star z)).map star` at `star σ` equal
`(iteratedDeriv n E σ).map star`. -/
theorem iteratedDeriv_map_star_comp_star {E : ℂ → Matrix P M ℂ} {σ : ℂ}
    (hE : AnalyticAt ℂ E σ) (n : ℕ) :
    iteratedDeriv n (fun z ↦ (E (star z)).map star) (star σ) =
      (iteratedDeriv n E σ).map star := by
  ext i j
  rw [iteratedDeriv_apply (analyticAt_map_star_comp_star hE).contDiffAt i j,
    Matrix.map_apply, iteratedDeriv_apply hE.contDiffAt i j]
  simpa only [Matrix.map_apply, star_star] using
    congrFun (scalar_iteratedDeriv_conj_comp_conj n (fun s ↦ E s i j)) (star σ)

/-- If `E` is complex-analytic at `σ`, then `z ↦ (E (star z))ᴴ` is analytic at `star σ`. -/
theorem analyticAt_conjTranspose_comp_star {E : ℂ → Matrix P M ℂ} {σ : ℂ}
    (hE : AnalyticAt ℂ E σ) : AnalyticAt ℂ (fun z ↦ (E (star z))ᴴ) (star σ) :=
  analyticAt_iff_apply.mpr fun i j ↦ by
    simpa only [conjTranspose_apply, Complex.star_def, Function.comp_def] using
      ((analyticAt_iff_apply.mp hE) j i).conj_conj

/-- Iterated derivatives of `z ↦ (E (star z))ᴴ` at `star σ` equal `(iteratedDeriv n E σ)ᴴ`. -/
theorem iteratedDeriv_conjTranspose_comp_star {E : ℂ → Matrix P M ℂ} {σ : ℂ}
    (hE : AnalyticAt ℂ E σ) (n : ℕ) :
    iteratedDeriv n (fun z ↦ (E (star z))ᴴ) (star σ) = (iteratedDeriv n E σ)ᴴ := by
  ext i j
  rw [iteratedDeriv_apply (analyticAt_conjTranspose_comp_star hE).contDiffAt i j,
    conjTranspose_apply, iteratedDeriv_apply hE.contDiffAt j i]
  simpa only [conjTranspose_apply, star_star] using
    congrFun (scalar_iteratedDeriv_conj_comp_conj n (fun s ↦ E s j i)) (star σ)

end ConjugateMirror

end MatrixCalculus

/-! ### 2. Structured Transfer Functions and Oblique Frequency Projectors -/

section StructuredTransfer

private lemma mul_inv_mul_cancel_left {I J : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) (B : Matrix I J ℂ) : A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mul]

private lemma inv_mul_mul_cancel_left {I J : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) (B : Matrix I J ℂ) : A⁻¹ * (A * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mul]

private lemma conjTranspose_map_star_eq_transpose {I R : Type*} (W : Matrix I R ℂ) :
    (W.map star)ᴴ = Wᵀ := by ext r i; simp [conjTranspose_apply]

section FullTransfer

variable {P I M : Type*} [Fintype I] [DecidableEq I]

/-- Structured transfer function `H(s) := G(s) * (K(s))⁻¹ * F(s)`. -/
noncomputable def structuredTransfer
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ) (s : ℂ) :
    Matrix P M ℂ := G s * (K s)⁻¹ * F s

/-- Definitional expansion of `Matrix.structuredTransfer`. -/
theorem structuredTransfer_def
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ) (s : ℂ) :
    structuredTransfer G K F s = G s * (K s)⁻¹ * F s := by rfl

/-- Zero-output simplification for `Matrix.structuredTransfer`. -/
@[simp, grind =]
theorem structuredTransfer_zero_left (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ) (s : ℂ) :
    structuredTransfer (0 : ℂ → Matrix P I ℂ) K F s = 0 := by simp [structuredTransfer_def]

/-- Zero-input simplification for `Matrix.structuredTransfer`. -/
@[simp, grind =]
theorem structuredTransfer_zero_right (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (s : ℂ) :
    structuredTransfer G K (0 : ℂ → Matrix I M ℂ) s = 0 := by simp [structuredTransfer_def]

end FullTransfer

section StiffDefs

variable {I R : Type*} [Fintype I]

/-- Hermitian Petrov–Galerkin reduced dynamic stiffness `K̂(s) := Wᴴ * K(s) * V`. -/
def structuredRedStiff (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) : Matrix R R ℂ :=
  Wᴴ * K s * V

/-- Definitional expansion of `Matrix.structuredRedStiff`. -/
theorem structuredRedStiff_def (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedStiff K V W s = Wᴴ * K s * V := by rfl

/-- Zero-stiffness simplification for `Matrix.structuredRedStiff`. -/
@[simp, grind =]
theorem structuredRedStiff_zero_left (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedStiff (0 : ℂ → Matrix I I ℂ) V W s = 0 := by simp [structuredRedStiff_def]

/-- Bilinear Petrov–Galerkin reduced dynamic stiffness `K̂_bil(s) := Wᵀ * K(s) * V`. -/
def structuredRedStiffBil (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) : Matrix R R ℂ :=
  Wᵀ * K s * V

/-- Definitional expansion of `Matrix.structuredRedStiffBil`. -/
theorem structuredRedStiffBil_def (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedStiffBil K V W s = Wᵀ * K s * V := by rfl

/-- Bilinear stiffness projection equals Hermitian stiffness projection onto `(V, W.map star)`. -/
theorem structuredRedStiffBil_eq_structuredRedStiff_map_star
    (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedStiffBil K V W s = structuredRedStiff K V (W.map star) s := by
  rw [structuredRedStiffBil_def, structuredRedStiff_def, conjTranspose_map_star_eq_transpose]

end StiffDefs

section ReducedAndProjectors

variable {P I M R : Type*} [Fintype I] [Fintype R] [DecidableEq R]

/-- Hermitian Petrov–Galerkin reduced structured transfer function
`Ĥ(s) := (G(s) * V) * (Wᴴ * K(s) * V)⁻¹ * (Wᴴ * F(s))`. -/
noncomputable def structuredRedTransfer
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) (s : ℂ) : Matrix P M ℂ :=
  (G s * V) * (structuredRedStiff K V W s)⁻¹ * (Wᴴ * F s)

/-- Definitional expansion of `Matrix.structuredRedTransfer`. -/
theorem structuredRedTransfer_def
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedTransfer G K F V W s =
      (G s * V) * (structuredRedStiff K V W s)⁻¹ * (Wᴴ * F s) := by rfl

/-- Zero-output simplification for `Matrix.structuredRedTransfer`. -/
@[simp, grind =]
theorem structuredRedTransfer_zero_left
    (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedTransfer (0 : ℂ → Matrix P I ℂ) K F V W s = 0 := by
  simp [structuredRedTransfer_def]

/-- Frequency-dependent right oblique projector `P_r(s) := V * (Wᴴ * K(s) * V)⁻¹ * Wᴴ * K(s)`. -/
noncomputable def structuredRightProj (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    Matrix I I ℂ := V * (structuredRedStiff K V W s)⁻¹ * Wᴴ * K s

/-- Definitional expansion of `Matrix.structuredRightProj`. -/
theorem structuredRightProj_def (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRightProj K V W s = V * (structuredRedStiff K V W s)⁻¹ * Wᴴ * K s := by rfl

/-- Frequency-dependent left oblique projector `P_l(s) := K(s) * V * (Wᴴ * K(s) * V)⁻¹ * Wᴴ`. -/
noncomputable def structuredLeftProj (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    Matrix I I ℂ := K s * V * (structuredRedStiff K V W s)⁻¹ * Wᴴ

/-- Definitional expansion of `Matrix.structuredLeftProj`. -/
theorem structuredLeftProj_def (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    structuredLeftProj K V W s = K s * V * (structuredRedStiff K V W s)⁻¹ * Wᴴ := by rfl

/-- Bilinear Petrov–Galerkin reduced structured transfer function
`Ĥ_bil(s) := (G(s) * V) * (Wᵀ * K(s) * V)⁻¹ * (Wᵀ * F(s))`. -/
noncomputable def structuredRedTransferBil
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) (s : ℂ) : Matrix P M ℂ :=
  (G s * V) * (structuredRedStiffBil K V W s)⁻¹ * (Wᵀ * F s)

/-- Definitional expansion of `Matrix.structuredRedTransferBil`. -/
theorem structuredRedTransferBil_def
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedTransferBil G K F V W s =
      (G s * V) * (structuredRedStiffBil K V W s)⁻¹ * (Wᵀ * F s) := by rfl

/-- Bilinear transfer reduction equals Hermitian transfer reduction onto `(V, W.map star)`. -/
theorem structuredRedTransferBil_eq_structuredRedTransfer_map_star
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) (s : ℂ) :
    structuredRedTransferBil G K F V W s = structuredRedTransfer G K F V (W.map star) s := by
  rw [structuredRedTransferBil_def, structuredRedTransfer_def,
    structuredRedStiffBil_eq_structuredRedStiff_map_star, conjTranspose_map_star_eq_transpose]

/-- Idempotence of `structuredRightProj K V W s` when `structuredRedStiff K V W s` is a unit. -/
theorem structuredRightProj_mul_self (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) {s : ℂ}
    (hred : IsUnit (structuredRedStiff K V W s)) :
    structuredRightProj K V W s * structuredRightProj K V W s = structuredRightProj K V W s := by
  rw [structuredRightProj_def]
  have hassoc : (V * (structuredRedStiff K V W s)⁻¹ * Wᴴ * K s) *
      (V * (structuredRedStiff K V W s)⁻¹ * Wᴴ * K s) =
      V * ((structuredRedStiff K V W s)⁻¹ *
        (structuredRedStiff K V W s * (structuredRedStiff K V W s)⁻¹)) * Wᴴ * K s := by
    rw [structuredRedStiff_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, inv_mul_mul_cancel_left hred]

/-- Idempotence of `structuredLeftProj K V W s` when `structuredRedStiff K V W s` is a unit. -/
theorem structuredLeftProj_mul_self (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) {s : ℂ}
    (hred : IsUnit (structuredRedStiff K V W s)) :
    structuredLeftProj K V W s * structuredLeftProj K V W s = structuredLeftProj K V W s := by
  rw [structuredLeftProj_def]
  have hassoc : (K s * V * (structuredRedStiff K V W s)⁻¹ * Wᴴ) *
      (K s * V * (structuredRedStiff K V W s)⁻¹ * Wᴴ) =
      K s * V * ((structuredRedStiff K V W s)⁻¹ *
        (structuredRedStiff K V W s * (structuredRedStiff K V W s)⁻¹)) * Wᴴ := by
    rw [structuredRedStiff_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, inv_mul_mul_cancel_left hred]

/-- Intertwining identity `K s * P_r(s) = P_l(s) * K s` between oblique frequency projectors. -/
theorem mul_structuredRightProj_eq_structuredLeftProj_mul
    (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) (s : ℂ) :
    K s * structuredRightProj K V W s = structuredLeftProj K V W s * K s := by
  rw [structuredRightProj_def, structuredLeftProj_def]; simp only [Matrix.mul_assoc]

/-- Right projector invariance `P_r(s) * V = V` when `structuredRedStiff K V W s` is a unit. -/
theorem structuredRightProj_mul_right (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) {s : ℂ}
    (hred : IsUnit (structuredRedStiff K V W s)) : structuredRightProj K V W s * V = V := by
  rw [structuredRightProj_def]
  have hassoc : V * (structuredRedStiff K V W s)⁻¹ * Wᴴ * K s * V =
      V * ((structuredRedStiff K V W s)⁻¹ * structuredRedStiff K V W s) := by
    rw [structuredRedStiff_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hred), Matrix.mul_one]

/-- Right complementary annihilation `(1 - P_r(s)) * V = 0`. -/
theorem one_sub_structuredRightProj_mul_eq_zero [DecidableEq I]
    (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) {s : ℂ}
    (hred : IsUnit (structuredRedStiff K V W s)) : (1 - structuredRightProj K V W s) * V = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, structuredRightProj_mul_right K V W hred, sub_self]

/-- Left projector invariance `Wᴴ * P_l(s) = Wᴴ` when `structuredRedStiff K V W s` is a unit. -/
theorem conjTranspose_mul_structuredLeftProj (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) {s : ℂ}
    (hred : IsUnit (structuredRedStiff K V W s)) : Wᴴ * structuredLeftProj K V W s = Wᴴ := by
  rw [structuredLeftProj_def]
  have hassoc : Wᴴ * (K s * V * (structuredRedStiff K V W s)⁻¹ * Wᴴ) =
      (structuredRedStiff K V W s * (structuredRedStiff K V W s)⁻¹) * Wᴴ := by
    rw [structuredRedStiff_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hred), Matrix.one_mul]

/-- Left complementary annihilation `Wᴴ * (1 - P_l(s)) = 0`. -/
theorem conjTranspose_mul_one_sub_structuredLeftProj_eq_zero [DecidableEq I]
    (K : ℂ → Matrix I I ℂ) (V W : Matrix I R ℂ) {s : ℂ}
    (hred : IsUnit (structuredRedStiff K V W s)) : Wᴴ * (1 - structuredLeftProj K V W s) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, conjTranspose_mul_structuredLeftProj K V W hred, sub_self]

/-- **Right oblique-projector error factorization**
`H(s) - Ĥ(s) = G(s) * (1 - P_r(s)) * (K(s))⁻¹ * F(s)`. -/
theorem structuredTransfer_sub_structuredRedTransfer_eq_right [DecidableEq I]
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) {s : ℂ} (hK : IsUnit (K s)) :
    structuredTransfer G K F s - structuredRedTransfer G K F V W s =
      G s * (1 - structuredRightProj K V W s) * (K s)⁻¹ * F s := by
  rw [structuredTransfer_def, structuredRedTransfer_def, structuredRightProj_def,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
  congr 1
  calc (G s * V) * (structuredRedStiff K V W s)⁻¹ * (Wᴴ * F s)
      = G s * (V * (structuredRedStiff K V W s)⁻¹ * Wᴴ) * (K s * ((K s)⁻¹ * F s)) := by
        rw [mul_inv_mul_cancel_left hK (F s)]; simp only [Matrix.mul_assoc]
    _ = G s * (V * (structuredRedStiff K V W s)⁻¹ * Wᴴ * K s) * (K s)⁻¹ * F s := by
        simp only [Matrix.mul_assoc]

/-- **Left oblique-projector error factorization**
`H(s) - Ĥ(s) = G(s) * (K(s))⁻¹ * (1 - P_l(s)) * F(s)`. -/
theorem structuredTransfer_sub_structuredRedTransfer_eq_left [DecidableEq I]
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) {s : ℂ} (hK : IsUnit (K s)) :
    structuredTransfer G K F s - structuredRedTransfer G K F V W s =
      G s * (K s)⁻¹ * (1 - structuredLeftProj K V W s) * F s := by
  rw [structuredTransfer_def, structuredRedTransfer_def, structuredLeftProj_def,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  congr 1
  have hc : (G s * V) * (structuredRedStiff K V W s)⁻¹ * (Wᴴ * F s) =
      G s * ((K s)⁻¹ * (K s * (V * (structuredRedStiff K V W s)⁻¹ * Wᴴ))) * F s := by
    rw [inv_mul_mul_cancel_left hK]; simp only [Matrix.mul_assoc]
  rw [hc]; simp only [Matrix.mul_assoc]

/-- **Two-sided Petrov–Galerkin error factorization**
`H(s) - Ĥ(s) = (G(s) * (K(s))⁻¹ * (1 - P_l(s))) * K(s) * ((1 - P_r(s)) * (K(s))⁻¹ * F(s))`. -/
theorem structuredTransfer_sub_structuredRedTransfer_eq_two_sided [DecidableEq I]
    (G : ℂ → Matrix P I ℂ) (K : ℂ → Matrix I I ℂ) (F : ℂ → Matrix I M ℂ)
    (V W : Matrix I R ℂ) {s : ℂ} (hK : IsUnit (K s))
    (hred : IsUnit (structuredRedStiff K V W s)) :
    structuredTransfer G K F s - structuredRedTransfer G K F V W s =
      (G s * (K s)⁻¹ * (1 - structuredLeftProj K V W s)) * K s *
        ((1 - structuredRightProj K V W s) * (K s)⁻¹ * F s) := by
  have hinter : K s * (1 - structuredRightProj K V W s) =
      (1 - structuredLeftProj K V W s) * K s := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      mul_structuredRightProj_eq_structuredLeftProj_mul]
  have hidem : (1 - structuredLeftProj K V W s) * (1 - structuredLeftProj K V W s) =
      1 - structuredLeftProj K V W s := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      structuredLeftProj_mul_self K V W hred, sub_self, sub_zero]
  rw [structuredTransfer_sub_structuredRedTransfer_eq_left G K F V W hK]
  calc G s * (K s)⁻¹ * (1 - structuredLeftProj K V W s) * F s
      = G s * (K s)⁻¹ * ((1 - structuredLeftProj K V W s) *
          (1 - structuredLeftProj K V W s)) * (K s * ((K s)⁻¹ * F s)) := by
        rw [hidem, mul_inv_mul_cancel_left hK (F s)]
    _ = (G s * (K s)⁻¹ * (1 - structuredLeftProj K V W s)) *
          ((1 - structuredLeftProj K V W s) * K s) * ((K s)⁻¹ * F s) := by
        simp only [Matrix.mul_assoc]
    _ = (G s * (K s)⁻¹ * (1 - structuredLeftProj K V W s)) * K s *
          ((1 - structuredRightProj K V W s) * (K s)⁻¹ * F s) := by
        rw [← hinter]; simp only [Matrix.mul_assoc]

end ReducedAndProjectors

end StructuredTransfer

/-! ### 3. Beattie–Gugercin Structured Hermite Interpolation -/

section BeattieGugercin

/-- Every column of `X` lies in `LinearMap.range V.mulVecLin` iff `X = V * Z` for some `Z`. -/
theorem forall_col_mem_range_mulVecLin_iff_exists_mul
    {I R M 𝕜 : Type*} [Fintype R] [CommSemiring 𝕜] (V : Matrix I R 𝕜) (X : Matrix I M 𝕜) :
    (∀ c : M, (fun i ↦ X i c) ∈ LinearMap.range V.mulVecLin) ↔ ∃ Z : Matrix R M 𝕜, X = V * Z := by
  refine ⟨fun h ↦ ⟨Matrix.of fun r c ↦ Classical.choose (h c) r, ?_⟩, ?_⟩
  · ext i c
    simpa only [mulVecLin_apply, mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply] using
      (congrFun (Classical.choose_spec (h c)) i).symm
  · rintro ⟨Z, rfl⟩ c
    exact ⟨fun r ↦ Z r c, by ext i; simp [mulVec, dotProduct, Matrix.mul_apply]⟩

private lemma iteratedDeriv_const_matrix_eq_zero_of_pos {A B : Type*} [Fintype A] [Fintype B]
    (X : Matrix A B ℂ) (σ : ℂ) {m : ℕ} (hm : 0 < m) :
    iteratedDeriv m (fun _ : ℂ ↦ X) σ = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'; rw [iteratedDeriv_succ']; simp

private lemma iteratedDeriv_mul_const_matrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {E : ℂ → Matrix A B ℂ} {σ : ℂ} (X : Matrix B C ℂ) (m : ℕ) (hE : ContDiffAt ℂ m E σ) :
    iteratedDeriv m (fun s ↦ E s * X) σ = iteratedDeriv m E σ * X := by
  rw [iteratedDeriv_mul hE analyticAt_const.contDiffAt, Finset.sum_range_succ,
    Finset.sum_eq_zero fun r hr ↦ by
      rw [iteratedDeriv_const_matrix_eq_zero_of_pos X σ
        (Nat.sub_pos_of_lt (Finset.mem_range.mp hr)), Matrix.mul_zero, smul_zero]]
  simp

private lemma iteratedDeriv_const_matrix_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (X : Matrix A B ℂ) {E : ℂ → Matrix B C ℂ} {σ : ℂ} (m : ℕ) (hE : ContDiffAt ℂ m E σ) :
    iteratedDeriv m (fun s ↦ X * E s) σ = X * iteratedDeriv m E σ := by
  rw [iteratedDeriv_mul analyticAt_const.contDiffAt hE]
  rcases m with _ | m
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun r _ ↦ by
      rw [iteratedDeriv_const_matrix_eq_zero_of_pos X σ (Nat.succ_pos r), Matrix.zero_mul,
        smul_zero]]
    simp

/-- Para-Hermitian dual derivative identity: when `G` and `s ↦ (K s)⁻¹` are complex-analytic at
`σ`, `iteratedDeriv i (fun z ↦ ((K (star z))⁻¹)ᴴ * (G (star z))ᴴ) (star σ)` equals
`(iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ`. -/
theorem iteratedDeriv_conjTranspose_dual_eq {P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]
    {G : ℂ → Matrix P I ℂ} {K : ℂ → Matrix I I ℂ} {σ : ℂ}
    (hG : AnalyticAt ℂ G σ) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ) (i : ℕ) :
    iteratedDeriv i (fun z ↦ ((K (star z))⁻¹)ᴴ * (G (star z))ᴴ) (star σ) =
      (iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ := by
  have hfun : (fun z ↦ ((K (star z))⁻¹)ᴴ * (G (star z))ᴴ) =
      fun z ↦ (G (star z) * (K (star z))⁻¹)ᴴ :=
    funext fun z ↦ (conjTranspose_mul (G (star z)) (K (star z))⁻¹).symm
  rw [hfun]; exact iteratedDeriv_conjTranspose_comp_star (analyticAt_mul hG hK_inv) i

private lemma analyticAt_redStiff_inv {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {K : ℂ → Matrix I I ℂ} {V W : Matrix I R ℂ} {σ : ℂ}
    (hK : AnalyticAt ℂ K σ) (hred : IsUnit (structuredRedStiff K V W σ)) :
    (∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s)) ∧
      AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ :=
  analyticAt_inv_of_isUnit
    (analyticAt_mul (analyticAt_mul (analyticAt_const (v := Wᴴ)) hK) (analyticAt_const (v := V)))
    hred

section Interpolation

variable {P I M R : Type*} [Fintype P] [Fintype I] [DecidableEq I]
  [Fintype M] [Fintype R] [DecidableEq R]
  {G : ℂ → Matrix P I ℂ} {K : ℂ → Matrix I I ℂ} {F : ℂ → Matrix I M ℂ}
  {V W : Matrix I R ℂ} {σ : ℂ}

private lemma analyticAt_of_eventually_isUnit_and_analyticAt_inv
    (hev : ∀ᶠ s in 𝓝 σ, IsUnit (K s)) (hinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ) :
    AnalyticAt ℂ K σ := by
  obtain ⟨K₀, hEq, hK₀, _⟩ := eventually_isUnit_and_analyticAt_inv_iff.mp ⟨hev, hinv⟩
  exact hK₀.congr hEq.symm

private lemma analyticAt_rightResidual (hK : AnalyticAt ℂ K σ)
    (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ) (hF : AnalyticAt ℂ F σ)
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ) :
    AnalyticAt ℂ (fun s ↦ 1 - structuredRightProj K V W s) σ ∧
      AnalyticAt ℂ (fun s ↦ (1 - structuredRightProj K V W s) * ((K s)⁻¹ * F s)) σ := by
  have h1 : AnalyticAt ℂ (fun s ↦ 1 - structuredRightProj K V W s) σ :=
    analyticAt_const.fun_sub (analyticAt_mul
      (analyticAt_mul (analyticAt_mul (analyticAt_const (v := V)) hred_inv)
        (analyticAt_const (v := Wᴴ))) hK)
  exact ⟨h1, analyticAt_mul h1 (analyticAt_mul hK_inv hF)⟩

private lemma analyticAt_leftResidual (hG : AnalyticAt ℂ G σ) (hK : AnalyticAt ℂ K σ)
    (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ) :
    AnalyticAt ℂ (fun s ↦ 1 - structuredLeftProj K V W s) σ ∧
      AnalyticAt ℂ (fun s ↦ (G s * (K s)⁻¹) * (1 - structuredLeftProj K V W s)) σ := by
  have h1 : AnalyticAt ℂ (fun s ↦ 1 - structuredLeftProj K V W s) σ :=
    analyticAt_const.fun_sub (analyticAt_mul
      (analyticAt_mul (analyticAt_mul hK (analyticAt_const (v := V))) hred_inv)
      (analyticAt_const (v := Wᴴ)))
  exact ⟨h1, analyticAt_mul (analyticAt_mul hG hK_inv) h1⟩

private lemma iteratedDeriv_rightResidual_eq_zero {k : ℕ}
    (hK : AnalyticAt ℂ K σ) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ) (hF : AnalyticAt ℂ F σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (hR : ∀ j ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin) :
    ∀ j ≤ k,
      iteratedDeriv j (fun s ↦ (1 - structuredRightProj K V W s) * ((K s)⁻¹ * F s)) σ = 0 := by
  have hOneSubPr := (analyticAt_rightResidual hK hK_inv hF hred_inv).1
  have hann_ev : (fun s ↦ (1 - structuredRightProj K V W s) * V) =ᶠ[𝓝 σ] 0 :=
    hred_unit.mono fun s hs ↦ one_sub_structuredRightProj_mul_eq_zero K V W hs
  have hann_deriv : ∀ r : ℕ, iteratedDeriv r (fun s ↦ 1 - structuredRightProj K V W s) σ * V = 0 :=
    fun r ↦ by
      rw [← iteratedDeriv_mul_const_matrix V r hOneSubPr.contDiffAt, hann_ev.iteratedDeriv_eq r]
      exact r.casesOn rfl fun n ↦ iteratedDeriv_const_matrix_eq_zero_of_pos 0 σ (Nat.succ_pos n)
  intro j hj
  rw [iteratedDeriv_mul hOneSubPr.contDiffAt (analyticAt_mul hK_inv hF).contDiffAt]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  obtain ⟨Z, hZ⟩ :=
    (forall_col_mem_range_mulVecLin_iff_exists_mul V _).mp (hR (j - m) ((Nat.sub_le j m).trans hj))
  rw [hZ, ← Matrix.mul_assoc, hann_deriv m, Matrix.zero_mul, smul_zero]

private lemma iteratedDeriv_leftResidual_eq_zero {θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hK : AnalyticAt ℂ K σ) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (hL : ∀ i ≤ θ, ∀ c : P,
      (fun r ↦ ((iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) r c) ∈ LinearMap.range W.mulVecLin) :
    ∀ i ≤ θ,
      iteratedDeriv i (fun s ↦ (G s * (K s)⁻¹) * (1 - structuredLeftProj K V W s)) σ = 0 := by
  have hOneSubPl := (analyticAt_leftResidual hG hK hK_inv hred_inv).1
  have hann_ev : (fun s ↦ Wᴴ * (1 - structuredLeftProj K V W s)) =ᶠ[𝓝 σ] 0 :=
    hred_unit.mono fun s hs ↦ conjTranspose_mul_one_sub_structuredLeftProj_eq_zero K V W hs
  have hann_deriv : ∀ r : ℕ,
      Wᴴ * iteratedDeriv r (fun s ↦ 1 - structuredLeftProj K V W s) σ = 0 := fun r ↦ by
    rw [← iteratedDeriv_const_matrix_mul Wᴴ r hOneSubPl.contDiffAt, hann_ev.iteratedDeriv_eq r]
    exact r.casesOn rfl fun n ↦ iteratedDeriv_const_matrix_eq_zero_of_pos 0 σ (Nat.succ_pos n)
  intro i hi
  rw [iteratedDeriv_mul (analyticAt_mul hG hK_inv).contDiffAt hOneSubPl.contDiffAt]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨Y, hY⟩ := (forall_col_mem_range_mulVecLin_iff_exists_mul W _).mp
    (hL m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hi))
  have hY' : iteratedDeriv m (fun s ↦ G s * (K s)⁻¹) σ = Yᴴ * Wᴴ := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_mul] using congrArg conjTranspose hY
  rw [hY', Matrix.mul_assoc, hann_deriv (i - m), Matrix.mul_zero, smul_zero]

private lemma analyticAt_structuredTransfer_pair (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ)
    (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ) :
    AnalyticAt ℂ (structuredTransfer G K F) σ ∧
      AnalyticAt ℂ (structuredRedTransfer G K F V W) σ :=
  ⟨analyticAt_mul (analyticAt_mul hG hK_inv) hF,
    analyticAt_mul (analyticAt_mul (analyticAt_mul hG analyticAt_const) hred_inv)
      (analyticAt_mul analyticAt_const hF)⟩

private lemma eq_iteratedDeriv_of_sub_eventuallyEq {E : ℂ → Matrix P M ℂ} {n : ℕ}
    (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (heq : (fun s ↦ structuredTransfer G K F s - structuredRedTransfer G K F V W s) =ᶠ[𝓝 σ] E)
    (hE0 : iteratedDeriv n E σ = 0) :
    iteratedDeriv n (structuredTransfer G K F) σ =
      iteratedDeriv n (structuredRedTransfer G K F V W) σ := by
  obtain ⟨hH, hHred⟩ := analyticAt_structuredTransfer_pair hG hF hK_inv hred_inv
  have hsub := (heq.iteratedDeriv_eq n).trans hE0
  rw [iteratedDeriv_fun_sub hH.contDiffAt hHred.contDiffAt] at hsub; exact sub_eq_zero.mp hsub

/-- **Beattie–Gugercin right subspace interpolation** up to order `k` at `σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_right {k : ℕ}
    (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : ∀ᶠ s in 𝓝 σ, IsUnit (K s)) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (hR : ∀ m ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv m (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin)
    {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (structuredTransfer G K F) σ =
      iteratedDeriv j (structuredRedTransfer G K F V W) σ := by
  have hK := analyticAt_of_eventually_isUnit_and_analyticAt_inv hK_unit hK_inv
  refine eq_iteratedDeriv_of_sub_eventuallyEq hG hF hK_inv hred_inv (hK_unit.mono fun s hs ↦ ?_)
    (iteratedDeriv_mul_eq_zero_of_right hG.contDiffAt
      (analyticAt_rightResidual hK hK_inv hF hred_inv).2.contDiffAt
      (iteratedDeriv_rightResidual_eq_zero hK hK_inv hF hred_unit hred_inv hR) hj)
  dsimp only; rw [structuredTransfer_sub_structuredRedTransfer_eq_right G K F V W hs]
  simp only [Matrix.mul_assoc]

/-- **Beattie–Gugercin left subspace interpolation** up to order `θ` at `σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_left {θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : ∀ᶠ s in 𝓝 σ, IsUnit (K s)) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (hL : ∀ m ≤ θ, ∀ c : P,
      (fun r ↦ ((iteratedDeriv m (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) r c) ∈ LinearMap.range W.mulVecLin)
    {i : ℕ} (hi : i ≤ θ) :
    iteratedDeriv i (structuredTransfer G K F) σ =
      iteratedDeriv i (structuredRedTransfer G K F V W) σ := by
  have hK := analyticAt_of_eventually_isUnit_and_analyticAt_inv hK_unit hK_inv
  refine eq_iteratedDeriv_of_sub_eventuallyEq hG hF hK_inv hred_inv (hK_unit.mono fun s hs ↦ ?_)
    (iteratedDeriv_mul_eq_zero_of_left
      (analyticAt_leftResidual hG hK hK_inv hred_inv).2.contDiffAt hF.contDiffAt
      (iteratedDeriv_leftResidual_eq_zero hG hK hK_inv hred_unit hred_inv hL) hi)
  dsimp only; rw [structuredTransfer_sub_structuredRedTransfer_eq_left G K F V W hs]

/-- **Beattie–Gugercin two-sided structured Hermite interpolation** up to order `k + θ + 1` at
`σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_two_sided {k θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : ∀ᶠ s in 𝓝 σ, IsUnit (K s)) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (hR : ∀ j ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : P,
      (fun r ↦ ((iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) r c) ∈ LinearMap.range W.mulVecLin)
    {n : ℕ} (hn : n ≤ k + θ + 1) :
    iteratedDeriv n (structuredTransfer G K F) σ =
      iteratedDeriv n (structuredRedTransfer G K F V W) σ := by
  have hK := analyticAt_of_eventually_isUnit_and_analyticAt_inv hK_unit hK_inv
  have hEr := (analyticAt_rightResidual hK hK_inv hF hred_inv).2
  have hEr0 := iteratedDeriv_rightResidual_eq_zero hK hK_inv hF hred_unit hred_inv hR
  refine eq_iteratedDeriv_of_sub_eventuallyEq hG hF hK_inv hred_inv
    ((hK_unit.and hred_unit).mono fun s ⟨hsK, hsred⟩ ↦ ?_)
    (iteratedDeriv_mul_eq_zero_two_sided
      (analyticAt_leftResidual hG hK hK_inv hred_inv).2.contDiffAt
      (analyticAt_mul hK hEr).contDiffAt
      (iteratedDeriv_leftResidual_eq_zero hG hK hK_inv hred_unit hred_inv hL)
      (fun j hj ↦ iteratedDeriv_mul_eq_zero_of_right hK.contDiffAt hEr.contDiffAt hEr0 hj) hn)
  dsimp only; rw [structuredTransfer_sub_structuredRedTransfer_eq_two_sided G K F V W hsK hsred]
  simp only [Matrix.mul_assoc]

/-- **Bilinear transpose variant of Beattie–Gugercin two-sided Hermite interpolation** up to order
`k + θ + 1` at `σ`. -/
theorem structuredTransferBil_iteratedDeriv_eq_of_two_sided {k θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : ∀ᶠ s in 𝓝 σ, IsUnit (K s)) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiffBil K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiffBil K V W s)⁻¹) σ)
    (hR : ∀ j ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : P,
      (fun r ↦ iteratedDeriv i (fun s ↦ ((K s)⁻¹)ᵀ * (G s)ᵀ) σ r c) ∈ LinearMap.range W.mulVecLin)
    {n : ℕ} (hn : n ≤ k + θ + 1) :
    iteratedDeriv n (structuredTransfer G K F) σ =
      iteratedDeriv n (structuredRedTransferBil G K F V W) σ := by
  have hstiff_eq : structuredRedStiffBil K V W = structuredRedStiff K V (W.map star) :=
    funext fun s ↦ structuredRedStiffBil_eq_structuredRedStiff_map_star K V W s
  have htf_eq : structuredRedTransferBil G K F V W = structuredRedTransfer G K F V (W.map star) :=
    funext fun s ↦ structuredRedTransferBil_eq_structuredRedTransfer_map_star G K F V W s
  rw [htf_eq]; rw [hstiff_eq] at hred_unit hred_inv
  have hGK : AnalyticAt ℂ (fun s ↦ G s * (K s)⁻¹) σ := analyticAt_mul hG hK_inv
  have hKG_T : AnalyticAt ℂ (fun s ↦ ((K s)⁻¹)ᵀ * (G s)ᵀ) σ := by
    have hfun : (fun s ↦ ((K s)⁻¹)ᵀ * (G s)ᵀ) = fun s ↦ (G s * (K s)⁻¹)ᵀ :=
      funext fun s ↦ (transpose_mul (G s) (K s)⁻¹).symm
    rw [hfun]; exact analyticAt_iff_apply.mpr fun r c ↦ (analyticAt_iff_apply.mp hGK) c r
  have hL_star : ∀ i ≤ θ, ∀ c : P,
      (fun r ↦ ((iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) r c) ∈
        LinearMap.range (W.map star).mulVecLin := fun i hi c ↦ by
    obtain ⟨z, hz⟩ := hL i hi c; refine ⟨fun r ↦ star (z r), ?_⟩; ext r
    have hentry : iteratedDeriv i (fun s ↦ ((K s)⁻¹)ᵀ * (G s)ᵀ) σ r c =
        iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ c r := by
      rw [iteratedDeriv_apply hKG_T.contDiffAt r c, iteratedDeriv_apply hGK.contDiffAt c r]
      congr 1 with s
      simpa only [transpose_apply] using congrFun (congrFun (transpose_mul (G s) (K s)⁻¹).symm r) c
    rw [conjTranspose_apply, ← hentry]
    simpa [mulVecLin_apply, mulVec, dotProduct] using congrArg star (congrFun hz r)
  exact structuredTransfer_iteratedDeriv_eq_of_two_sided hG hF hK_unit hK_inv
    hred_unit hred_inv hR hL_star hn

/-- Right Hermite interpolation under `AnalyticAt ℂ K σ` and pointwise nonsingularity at `σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_right_analyticAt {k : ℕ}
    (hG : AnalyticAt ℂ G σ) (hK : AnalyticAt ℂ K σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : IsUnit (K σ)) (hred_unit : IsUnit (structuredRedStiff K V W σ))
    (hR : ∀ m ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv m (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin)
    {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (structuredTransfer G K F) σ =
      iteratedDeriv j (structuredRedTransfer G K F V W) σ :=
  structuredTransfer_iteratedDeriv_eq_of_right hG hF
    (analyticAt_inv_of_isUnit hK hK_unit).1 (analyticAt_inv_of_isUnit hK hK_unit).2
    (analyticAt_redStiff_inv hK hred_unit).1 (analyticAt_redStiff_inv hK hred_unit).2 hR hj

/-- Left Hermite interpolation under `AnalyticAt ℂ K σ` and pointwise nonsingularity at `σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_left_analyticAt {θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hK : AnalyticAt ℂ K σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : IsUnit (K σ)) (hred_unit : IsUnit (structuredRedStiff K V W σ))
    (hL : ∀ m ≤ θ, ∀ c : P,
      (fun r ↦ ((iteratedDeriv m (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) r c) ∈ LinearMap.range W.mulVecLin)
    {i : ℕ} (hi : i ≤ θ) :
    iteratedDeriv i (structuredTransfer G K F) σ =
      iteratedDeriv i (structuredRedTransfer G K F V W) σ :=
  structuredTransfer_iteratedDeriv_eq_of_left hG hF
    (analyticAt_inv_of_isUnit hK hK_unit).1 (analyticAt_inv_of_isUnit hK hK_unit).2
    (analyticAt_redStiff_inv hK hred_unit).1 (analyticAt_redStiff_inv hK hred_unit).2 hL hi

/-- Two-sided Hermite interpolation under `AnalyticAt ℂ K σ` and pointwise nonsingularity at `σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_two_sided_analyticAt {k θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hK : AnalyticAt ℂ K σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : IsUnit (K σ)) (hred_unit : IsUnit (structuredRedStiff K V W σ))
    (hR : ∀ j ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : P,
      (fun r ↦ ((iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) r c) ∈ LinearMap.range W.mulVecLin)
    {n : ℕ} (hn : n ≤ k + θ + 1) :
    iteratedDeriv n (structuredTransfer G K F) σ =
      iteratedDeriv n (structuredRedTransfer G K F V W) σ :=
  structuredTransfer_iteratedDeriv_eq_of_two_sided hG hF
    (analyticAt_inv_of_isUnit hK hK_unit).1 (analyticAt_inv_of_isUnit hK hK_unit).2
    (analyticAt_redStiff_inv hK hred_unit).1 (analyticAt_redStiff_inv hK hred_unit).2 hR hL hn

/-- Bilinear two-sided Hermite interpolation under `AnalyticAt ℂ K σ` and pointwise nonsingularity
at `σ`. -/
theorem structuredTransferBil_iteratedDeriv_eq_of_two_sided_analyticAt {k θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hK : AnalyticAt ℂ K σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : IsUnit (K σ)) (hred_unit : IsUnit (structuredRedStiffBil K V W σ))
    (hR : ∀ j ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : P,
      (fun r ↦ iteratedDeriv i (fun s ↦ ((K s)⁻¹)ᵀ * (G s)ᵀ) σ r c) ∈ LinearMap.range W.mulVecLin)
    {n : ℕ} (hn : n ≤ k + θ + 1) :
    iteratedDeriv n (structuredTransfer G K F) σ =
      iteratedDeriv n (structuredRedTransferBil G K F V W) σ := by
  obtain ⟨hred_ev, hred_inv⟩ := analyticAt_inv_of_isUnit
    (analyticAt_mul (analyticAt_mul analyticAt_const hK) analyticAt_const) hred_unit
  exact structuredTransferBil_iteratedDeriv_eq_of_two_sided hG hF
    (analyticAt_inv_of_isUnit hK hK_unit).1 (analyticAt_inv_of_isUnit hK hK_unit).2
    hred_ev hred_inv hR hL hn

end Interpolation

end BeattieGugercin

/-! ### 4. Realification of Complex Projection Bases and Conjugate-Pair Interpolation -/

section Realification

/-- Column realification `[Re V, Im V] : Matrix I (R ⊕ R) ℝ` of `V : Matrix I R ℂ`. -/
def realifyCols {I R : Type*} (V : Matrix I R ℂ) : Matrix I (R ⊕ R) ℝ :=
  Matrix.fromCols (V.map Complex.re) (V.map Complex.im)

/-- Definitional expansion of `Matrix.realifyCols`. -/
theorem realifyCols_def {I R : Type*} (V : Matrix I R ℂ) :
    V.realifyCols = Matrix.fromCols (V.map Complex.re) (V.map Complex.im) := by rfl

/-- Left-block evaluation of `Matrix.realifyCols` as the real part. -/
@[simp, grind =]
theorem realifyCols_apply_inl {I R : Type*} (V : Matrix I R ℂ) (i : I) (r : R) :
    V.realifyCols i (Sum.inl r) = (V i r).re := by rfl

/-- Right-block evaluation of `Matrix.realifyCols` as the imaginary part. -/
@[simp, grind =]
theorem realifyCols_apply_inr {I R : Type*} (V : Matrix I R ℂ) (i : I) (r : R) :
    V.realifyCols i (Sum.inr r) = (V i r).im := by rfl

/-- Realification of the zero matrix is zero. -/
@[simp, grind =]
theorem realifyCols_zero {I R : Type*} : (0 : Matrix I R ℂ).realifyCols = 0 := by
  ext i c; cases c <;> simp

/-- The complex column space of `V` lies in that of `V.realifyCols.map Complex.ofReal`. -/
theorem range_mulVecLin_le_realifyCols {I R : Type*} [Fintype R] (V : Matrix I R ℂ) :
    LinearMap.range V.mulVecLin ≤ LinearMap.range (V.realifyCols.map Complex.ofReal).mulVecLin := by
  rintro _ ⟨z, rfl⟩; refine ⟨Sum.elim z (fun r ↦ Complex.I * z r), ?_⟩; ext i
  simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
    realifyCols_apply_inl, realifyCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc ((V i r).re : ℂ) * z r + ((V i r).im : ℂ) * (Complex.I * z r)
      = (((V i r).re : ℂ) + ((V i r).im : ℂ) * Complex.I) * z r := by ring
    _ = V i r * z r := by rw [Complex.re_add_im]

/-- The complex column space of `V.map star` lies in that of `V.realifyCols.map Complex.ofReal`. -/
theorem range_map_star_mulVecLin_le_realifyCols {I R : Type*} [Fintype R] (V : Matrix I R ℂ) :
    LinearMap.range (V.map star).mulVecLin ≤
      LinearMap.range (V.realifyCols.map Complex.ofReal).mulVecLin := by
  rintro _ ⟨z, rfl⟩; refine ⟨Sum.elim z (fun r ↦ -Complex.I * z r), ?_⟩; ext i
  simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
    realifyCols_apply_inl, realifyCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hstar : ((V i r).re : ℂ) - ((V i r).im : ℂ) * Complex.I = star (V i r) := by
    apply Complex.ext <;> simp
  calc ((V i r).re : ℂ) * z r + ((V i r).im : ℂ) * (-Complex.I * z r)
      = (((V i r).re : ℂ) - ((V i r).im : ℂ) * Complex.I) * z r := by ring
    _ = star (V i r) * z r := by rw [hstar]

/-- `(W.realifyCols.map Complex.ofReal)ᴴ` equals `W.realifyColsᵀ.map Complex.ofReal`. -/
@[simp, grind =]
theorem conjTranspose_map_ofReal_realifyCols {I R : Type*} (W : Matrix I R ℂ) :
    (W.realifyCols.map Complex.ofReal)ᴴ = W.realifyColsᵀ.map Complex.ofReal := by
  ext c i; simp [conjTranspose_apply]

/-- Realness of a real square matrix projected by `(V.realifyCols, W.realifyCols)` over `ℂ`. -/
theorem realifyCols_conjTranspose_mul_map_ofReal_mul {I R : Type*} [Fintype I]
    (V W : Matrix I R ℂ) (A : Matrix I I ℝ) :
    (W.realifyCols.map Complex.ofReal)ᴴ * A.map Complex.ofReal *
        (V.realifyCols.map Complex.ofReal) =
      (W.realifyColsᵀ * A * V.realifyCols).map Complex.ofReal := by
  rw [conjTranspose_map_ofReal_realifyCols]; ext r c; simp [Matrix.mul_apply]

/-- Realness of a real input matrix projected on the left by `W.realifyCols` over `ℂ`. -/
theorem realifyCols_conjTranspose_mul_map_ofReal {I M R : Type*} [Fintype I]
    (W : Matrix I R ℂ) (F : Matrix I M ℝ) :
    (W.realifyCols.map Complex.ofReal)ᴴ * F.map Complex.ofReal =
      (W.realifyColsᵀ * F).map Complex.ofReal := by
  rw [conjTranspose_map_ofReal_realifyCols]; ext r c; simp [Matrix.mul_apply]

/-- Realness of a real output matrix projected on the right by `V.realifyCols` over `ℂ`. -/
theorem map_ofReal_mul_realifyCols {P I R : Type*} [Fintype I]
    (G : Matrix P I ℝ) (V : Matrix I R ℂ) :
    G.map Complex.ofReal * (V.realifyCols.map Complex.ofReal) =
      (G * V.realifyCols).map Complex.ofReal := by ext r c; simp [Matrix.mul_apply]

private lemma map_star_nonsing_inv {N : Type*} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) :
    (A.map star)⁻¹ = A⁻¹.map star := by
  ext i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  change (((starRingEnd ℂ).mapMatrix A).det)⁻¹ * ((starRingEnd ℂ).mapMatrix A).adjugate i j =
    star (A.det⁻¹ * A.adjugate i j)
  rw [← RingHom.map_det, ← RingHom.map_adjugate]; simp

private lemma map_star_mul_map_star {A B C : Type*} [Fintype B]
    (X : Matrix A B ℂ) (Y : Matrix B C ℂ) : X.map star * Y.map star = (X * Y).map star := by
  ext i l; simp [Matrix.mul_apply]

private lemma structuredTransfer_conjSymm {P I M : Type*} [Fintype I] [DecidableEq I]
    {G : ℂ → Matrix P I ℂ} {K : ℂ → Matrix I I ℂ} {F : ℂ → Matrix I M ℂ}
    (hG_symm : ∀ s, G (star s) = (G s).map star) (hK_symm : ∀ s, K (star s) = (K s).map star)
    (hF_symm : ∀ s, F (star s) = (F s).map star) (s : ℂ) :
    structuredTransfer G K F (star s) = (structuredTransfer G K F s).map star := by
  rw [structuredTransfer_def, structuredTransfer_def, hG_symm, hK_symm, hF_symm,
    map_star_nonsing_inv, map_star_mul_map_star, map_star_mul_map_star]

/-- **Simultaneous conjugate-pair structured Hermite interpolation via realified bases**: under
conjugate symmetry of `(G, K, F)` and right (`k`) and left (`θ`) subspace conditions for `(V, W)`
at `σ`, the realified reduced transfer function matches `structuredTransfer G K F` up to order
`k + θ + 1` at both `σ` and `star σ`. -/
theorem structuredTransfer_realifyCols_iteratedDeriv_eq_conjPair
    {P I M R : Type*} [Fintype P] [Fintype I] [DecidableEq I]
    [Fintype M] [Fintype R] [DecidableEq R]
    {G : ℂ → Matrix P I ℂ} {K : ℂ → Matrix I I ℂ} {F : ℂ → Matrix I M ℂ}
    {V W : Matrix I R ℂ} {σ : ℂ} {k θ : ℕ}
    (hG_symm : ∀ s, G (star s) = (G s).map star) (hK_symm : ∀ s, K (star s) = (K s).map star)
    (hF_symm : ∀ s, F (star s) = (F s).map star)
    (hG : AnalyticAt ℂ G σ) (hK : AnalyticAt ℂ K σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : IsUnit (K σ))
    (hred_unit : IsUnit (structuredRedStiff K
      (V.realifyCols.map Complex.ofReal) (W.realifyCols.map Complex.ofReal) σ))
    (hR : ∀ j ≤ k, ∀ c : M,
      (fun r ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ r c) ∈ LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : P,
      (fun r ↦ ((iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) r c) ∈ LinearMap.range W.mulVecLin)
    {n : ℕ} (hn : n ≤ k + θ + 1) :
    iteratedDeriv n (structuredTransfer G K F) σ =
        iteratedDeriv n (structuredRedTransfer G K F
          (V.realifyCols.map Complex.ofReal) (W.realifyCols.map Complex.ofReal)) σ ∧
      iteratedDeriv n (structuredTransfer G K F) (star σ) =
        iteratedDeriv n (structuredRedTransfer G K F
          (V.realifyCols.map Complex.ofReal) (W.realifyCols.map Complex.ofReal)) (star σ) := by
  let VR := V.realifyCols.map Complex.ofReal; let WR := W.realifyCols.map Complex.ofReal
  have hVR : VR.map star = VR := by ext i c; simp [VR]
  have hWR : WRᴴ.map star = WRᴴ := by ext c i; simp [WR, conjTranspose_apply]
  have hσ := structuredTransfer_iteratedDeriv_eq_of_two_sided_analyticAt hG hK hF hK_unit hred_unit
    (fun j hj c ↦ range_mulVecLin_le_realifyCols V (hR j hj c))
    (fun i hi c ↦ range_mulVecLin_le_realifyCols W (hL i hi c)) hn
  obtain ⟨hH_an, hHred_an⟩ := analyticAt_structuredTransfer_pair (V := VR) (W := WR) hG hF
    (analyticAt_inv_of_isUnit hK hK_unit).2 (analyticAt_redStiff_inv hK hred_unit).2
  have hH_mirror : structuredTransfer G K F =
      fun z ↦ (structuredTransfer G K F (star z)).map star :=
    funext fun z ↦ by
      simpa only [star_star] using structuredTransfer_conjSymm hG_symm hK_symm hF_symm (star z)
  have hHred_mirror : structuredRedTransfer G K F VR WR =
      fun z ↦ (structuredRedTransfer G K F VR WR (star z)).map star := funext fun z ↦ by
    have hsymm := structuredTransfer_conjSymm
      (G := fun w ↦ G w * VR) (K := structuredRedStiff K VR WR) (F := fun w ↦ WRᴴ * F w)
      (fun w ↦ by rw [hG_symm, ← map_star_mul_map_star, hVR])
      (fun w ↦ by rw [structuredRedStiff_def, structuredRedStiff_def, hK_symm,
        ← map_star_mul_map_star, ← map_star_mul_map_star, hWR, hVR])
      (fun w ↦ by rw [hF_symm, ← map_star_mul_map_star, hWR]) (star z)
    rw [star_star] at hsymm
    exact hsymm
  refine ⟨hσ, ?_⟩
  calc iteratedDeriv n (structuredTransfer G K F) (star σ)
      = iteratedDeriv n (fun z ↦ (structuredTransfer G K F (star z)).map star) (star σ) := by
        rw [← hH_mirror]
    _ = (iteratedDeriv n (structuredTransfer G K F) σ).map star :=
        iteratedDeriv_map_star_comp_star hH_an n
    _ = (iteratedDeriv n (structuredRedTransfer G K F VR WR) σ).map star := by rw [hσ]
    _ = iteratedDeriv n
          (fun z ↦ (structuredRedTransfer G K F VR WR (star z)).map star) (star σ) :=
        (iteratedDeriv_map_star_comp_star hHred_an n).symm
    _ = iteratedDeriv n (structuredRedTransfer G K F VR WR) (star σ) := by rw [← hHred_mirror]

end Realification

/-! ### 5. Concrete `Fin 2` Witnesses and Order-Bound Sharpness -/

section Witnesses

private lemma inv_diagonal_fin_two {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]

private lemma scalar_quad_recip_jet_zero {p₀ p₁ p₂ c : ℂ} (hp₀ : p₀ ≠ 0) :
    let q : ℂ → ℂ := fun s ↦ c * (p₀ + p₁ * s + p₂ * s ^ 2)⁻¹
    q 0 = c * p₀⁻¹ ∧ deriv q 0 = -(p₁ * (c * p₀⁻¹)) * p₀⁻¹ ∧
      iteratedDeriv 2 q 0 =
        -(2 * p₁ * (-(p₁ * (c * p₀⁻¹)) * p₀⁻¹) + 2 * p₂ * (c * p₀⁻¹)) * p₀⁻¹ := by
  intro q; let p : ℂ → ℂ := fun s ↦ p₀ + p₁ * s + p₂ * s ^ 2
  have hp_an : AnalyticAt ℂ p 0 := by fun_prop
  have hp0_eq : p 0 = p₀ := by simp [p]
  have hp_ne : p 0 ≠ 0 := hp0_eq ▸ hp₀
  have hq_an : AnalyticAt ℂ q 0 := analyticAt_const.fun_mul (hp_an.inv hp_ne)
  have hmul_ev : (fun s ↦ p s * q s) =ᶠ[𝓝 0] fun _ ↦ c := by
    filter_upwards [hp_an.continuousAt.eventually_ne hp_ne] with s hs
    calc p s * (c * (p s)⁻¹) = c * (p s * (p s)⁻¹) := by ring
      _ = c := by rw [mul_inv_cancel₀ hs, mul_one]
  have hq0 : q 0 = c * p₀⁻¹ := by simp [q]
  have hd1_all : ∀ s : ℂ, deriv p s = p₁ + 2 * p₂ * s := fun s ↦ by
    have hd : HasDerivAt p (0 + p₁ * 1 + p₂ * (2 * s ^ 1)) s :=
      ((hasDerivAt_const s p₀).add ((hasDerivAt_id s).const_mul p₁)).add
        ((hasDerivAt_pow 2 s).const_mul p₂)
    rw [hd.deriv]; ring
  have hp_d1 : iteratedDeriv 1 p 0 = p₁ := by rw [iteratedDeriv_one, hd1_all 0]; ring
  have hp_d2 : iteratedDeriv 2 p 0 = 2 * p₂ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, funext hd1_all]
    have hd2 : HasDerivAt (fun s : ℂ ↦ p₁ + 2 * p₂ * s) (0 + 2 * p₂ * 1) 0 :=
      (hasDerivAt_const 0 p₁).add ((hasDerivAt_id 0).const_mul (2 * p₂))
    rw [hd2.deriv]; ring
  have hleib1 : iteratedDeriv 1 (fun s ↦ p s * q s) 0 = 0 := by
    rw [hmul_ev.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_const]
  rw [_root_.iteratedDeriv_fun_mul hp_an.contDiffAt hq_an.contDiffAt] at hleib1
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero, hp0_eq, hp_d1,
    iteratedDeriv_one, one_mul, hq0] at hleib1
  have hq1 : deriv q 0 = -(p₁ * (c * p₀⁻¹)) * p₀⁻¹ :=
    mul_left_cancel₀ hp₀ (by
      calc p₀ * deriv q 0 = (p₀ * deriv q 0 + p₁ * (c * p₀⁻¹)) - p₁ * (c * p₀⁻¹) := by ring
        _ = -(p₁ * (c * p₀⁻¹)) * (p₀⁻¹ * p₀) := by
          rw [hleib1, zero_sub, inv_mul_cancel₀ hp₀, mul_one]
        _ = p₀ * (-(p₁ * (c * p₀⁻¹)) * p₀⁻¹) := by ring)
  have hleib2 : iteratedDeriv 2 (fun s ↦ p s * q s) 0 = 0 := by
    rw [hmul_ev.iteratedDeriv_eq 2]; simp [iteratedDeriv_succ]
  rw [_root_.iteratedDeriv_fun_mul hp_an.contDiffAt hq_an.contDiffAt] at hleib2
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_two, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, iteratedDeriv_zero, iteratedDeriv_one, hp0_eq, hp_d1, hp_d2, one_mul, hq0,
    hq1] at hleib2
  refine ⟨hq0, hq1, mul_left_cancel₀ hp₀ ?_⟩
  set rhs := 2 * p₁ * (-(p₁ * (c * p₀⁻¹)) * p₀⁻¹) + 2 * p₂ * (c * p₀⁻¹)
  have hrhs0 : p₀ * iteratedDeriv 2 q 0 + rhs = 0 := by simpa only [rhs, add_assoc] using hleib2
  calc p₀ * iteratedDeriv 2 q 0 = (p₀ * iteratedDeriv 2 q 0 + rhs) - rhs := by ring
    _ = -rhs * (p₀⁻¹ * p₀) := by rw [hrhs0, zero_sub, inv_mul_cancel₀ hp₀, mul_one]
    _ = p₀ * (-rhs * p₀⁻¹) := by ring

/-- **Positive `Fin 2` structured Hermite witness and sharpness of the `k + θ + 1` order bound**:
reducing `K(s) = s^2 I_2 + s diag(1, 2) + diag(1, 4)` onto `V = W = [1, 1/4]ᵀ` (`k = θ = 0`)
yields `H(0) = Ĥ(0) = 5/4` and `H'(0) = Ĥ'(0) = -9/8`, while
`iteratedDeriv 2 H 0 ≠ iteratedDeriv 2 Ĥ 0`. -/
theorem structuredTransfer_hermite_witness_fin_two :
    let K : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ diagonal ![1 + s + s ^ 2, 4 + 2 * s + s ^ 2]
    let F : ℂ → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let G : ℂ → Matrix (Fin 1) (Fin 2) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else (4 : ℂ)⁻¹
    let H := structuredTransfer G K F; let Hhat := structuredRedTransfer G K F V V
    IsUnit (K 0) ∧ IsUnit (structuredRedStiff K V V 0) ∧
      H 0 = Matrix.of (fun _ _ ↦ (5 / 4 : ℂ)) ∧ Hhat 0 = H 0 ∧
      deriv H 0 = Matrix.of (fun _ _ ↦ (-9 / 8 : ℂ)) ∧ deriv Hhat 0 = deriv H 0 ∧
      iteratedDeriv 2 H 0 ≠ iteratedDeriv 2 Hhat 0 := by
  intro K F G V H Hhat
  have hK0_eq : K 0 = diagonal ![(1 : ℂ), 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hK0_unit : IsUnit (K 0) := by
    rw [hK0_eq, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hKred_eq : ∀ s : ℂ, structuredRedStiff K V V s =
      Matrix.of fun _ _ ↦ (5 / 4 : ℂ) + (9 / 8 : ℂ) * s + (17 / 16 : ℂ) * s ^ 2 := fun s ↦ by
    ext i j; fin_cases i; fin_cases j
    simp only [structuredRedStiff_def, K, V, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, diagonal_apply_eq,
      diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_inv₀]
    norm_num; ring
  have hKred0_unit : IsUnit (structuredRedStiff K V V 0) := by
    rw [hKred_eq 0, isUnit_iff_isUnit_det]; norm_num
  have hK_an : AnalyticAt ℂ K 0 := by
    rw [analyticAt_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [K, diagonal_apply_eq, diagonal_apply_ne, ne_eq, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      fun_prop
  have hK0_inv : (K 0)⁻¹ = diagonal ![(1 : ℂ), 4⁻¹] := by
    rw [hK0_eq]; simpa using inv_diagonal_fin_two (a := 1) (b := 4) (by norm_num) (by norm_num)
  have hR : ∀ j ≤ 0, ∀ c : Fin 1,
      (fun r ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) 0 r c) ∈ LinearMap.range V.mulVecLin := by
    intro j hj c; obtain rfl := Nat.eq_zero_of_le_zero hj; fin_cases c; refine ⟨![1], ?_⟩
    ext r; fin_cases r <;> simp [iteratedDeriv_zero, hK0_inv, F, V, mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hL : ∀ i ≤ 0, ∀ c : Fin 1,
      (fun r ↦ ((iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) 0)ᴴ) r c) ∈
        LinearMap.range V.mulVecLin := by
    intro i hi c; obtain rfl := Nat.eq_zero_of_le_zero hi; fin_cases c; refine ⟨![1], ?_⟩
    ext r; fin_cases r <;> simp [iteratedDeriv_zero, hK0_inv, G, V, mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  have hm0 := structuredTransfer_iteratedDeriv_eq_of_two_sided_analyticAt
    analyticAt_const hK_an analyticAt_const hK0_unit hKred0_unit hR hL (n := 0) (by omega)
  have hm1 := structuredTransfer_iteratedDeriv_eq_of_two_sided_analyticAt
    analyticAt_const hK_an analyticAt_const hK0_unit hKred0_unit hR hL (n := 1) (by omega)
  simp only [iteratedDeriv_zero] at hm0; simp only [iteratedDeriv_one] at hm1
  have hH_ev : (fun s ↦ H s 0 0) =ᶠ[𝓝 0]
      fun s ↦ 1 * (1 + 1 * s + 1 * s ^ 2)⁻¹ + 1 * (4 + 2 * s + 1 * s ^ 2)⁻¹ := by
    have hp1 : AnalyticAt ℂ (fun s : ℂ ↦ 1 + s + s ^ 2) 0 := by fun_prop
    have hp2 : AnalyticAt ℂ (fun s : ℂ ↦ 4 + 2 * s + s ^ 2) 0 := by fun_prop
    filter_upwards [hp1.continuousAt.eventually_ne (show (1 : ℂ) + 0 + 0 ^ 2 ≠ 0 by norm_num),
      hp2.continuousAt.eventually_ne (show (4 : ℂ) + 2 * 0 + 0 ^ 2 ≠ 0 by norm_num)] with s hs1 hs2
    have hinv_s : (K s)⁻¹ = diagonal ![(1 + s + s ^ 2)⁻¹, (4 + 2 * s + s ^ 2)⁻¹] :=
      inv_diagonal_fin_two hs1 hs2
    simp [H, structuredTransfer_def, G, F, hinv_s, Matrix.mul_apply, Fin.sum_univ_two]
  have hHhat_ev : (fun s ↦ Hhat s 0 0) =ᶠ[𝓝 0]
      fun s ↦ (25 / 16 : ℂ) * ((5 / 4 : ℂ) + (9 / 8 : ℂ) * s + (17 / 16 : ℂ) * s ^ 2)⁻¹ := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have h1x1 : ∀ z : ℂ, (Matrix.of fun _ _ : Fin 1 ↦ z)⁻¹ = Matrix.of fun _ _ ↦ z⁻¹ := fun z ↦ by
      ext i j; fin_cases i; fin_cases j; simp [Ring.inverse_eq_inv']
    simp only [Hhat, structuredRedTransfer_def, hKred_eq, h1x1, G, F, V, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, conjTranspose_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, star_one]
    norm_num; ring
  have hH0_mat : H 0 = Matrix.of fun _ _ ↦ (5 / 4 : ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [H, structuredTransfer_def, hK0_inv, G, F, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  obtain ⟨_, _, hq1_2⟩ := scalar_quad_recip_jet_zero (p₀ := 1) (p₁ := 1) (p₂ := 1)
    (c := 1) (by norm_num)
  obtain ⟨_, _, hq2_2⟩ := scalar_quad_recip_jet_zero (p₀ := 4) (p₁ := 2) (p₂ := 1)
    (c := 1) (by norm_num)
  obtain ⟨_, hqr_1, hqr_2⟩ := scalar_quad_recip_jet_zero (p₀ := 5 / 4) (p₁ := 9 / 8)
    (p₂ := 17 / 16) (c := 25 / 16) (by norm_num)
  obtain ⟨hH_an, hHhat_an⟩ := analyticAt_structuredTransfer_pair
    (G := G) (K := K) (F := F) (V := V) (W := V) analyticAt_const analyticAt_const
    (analyticAt_inv_of_isUnit hK_an hK0_unit).2 (analyticAt_redStiff_inv hK_an hKred0_unit).2
  have hHhat_d1_00 : iteratedDeriv 1 Hhat 0 0 0 = -9 / 8 := by
    rw [iteratedDeriv_apply hHhat_an.contDiffAt 0 0, hHhat_ev.iteratedDeriv_eq 1,
      iteratedDeriv_one, hqr_1]; norm_num
  have hHhat_d1 : deriv Hhat 0 = Matrix.of fun _ _ ↦ (-9 / 8 : ℂ) := by
    refine (congrFun (iteratedDeriv_one (𝕜 := ℂ) (f := Hhat)) 0).symm.trans ?_
    ext i j; fin_cases i; fin_cases j; exact hHhat_d1_00
  have hneq2 : iteratedDeriv 2 H 0 ≠ iteratedDeriv 2 Hhat 0 := fun heq2 ↦ by
    have h00 := congrFun (congrFun heq2 0) 0
    rw [iteratedDeriv_apply hH_an.contDiffAt 0 0, iteratedDeriv_apply hHhat_an.contDiffAt 0 0,
      hH_ev.iteratedDeriv_eq 2, hHhat_ev.iteratedDeriv_eq 2] at h00
    have hq1_an : AnalyticAt ℂ (fun s : ℂ ↦ 1 * (1 + 1 * s + 1 * s ^ 2)⁻¹) 0 :=
      analyticAt_const.fun_mul (AnalyticAt.inv (by fun_prop) (by norm_num))
    have hq2_an : AnalyticAt ℂ (fun s : ℂ ↦ 1 * (4 + 2 * s + 1 * s ^ 2)⁻¹) 0 :=
      analyticAt_const.fun_mul (AnalyticAt.inv (by fun_prop) (by norm_num))
    rw [iteratedDeriv_fun_add hq1_an.contDiffAt hq2_an.contDiffAt, hq1_2, hq2_2, hqr_2] at h00
    norm_num at h00
  exact ⟨hK0_unit, hKred0_unit, hH0_mat, hm0.symm, hm1.trans hHhat_d1, hm1.symm, hneq2⟩

/-- **Negative `Fin 2` sharpness witness**: choosing `V = W = [1, 0]ᵀ` violates
`(K 0)⁻¹ * F 0 ∈ range V` and yields `H(0) = 5/4 ≠ 1 = Ĥ(0)`. -/
theorem not_structuredTransfer_interp_witness_fin_two :
    let K : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ diagonal ![1 + s + s ^ 2, 4 + 2 * s + s ^ 2]
    let F : ℂ → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let G : ℂ → Matrix (Fin 1) (Fin 2) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    IsUnit (K 0) ∧ IsUnit (structuredRedStiff K V V 0) ∧
      (fun r ↦ ((K 0)⁻¹ * F 0) r 0) ∉ LinearMap.range V.mulVecLin ∧
      structuredTransfer G K F 0 ≠ structuredRedTransfer G K F V V 0 := by
  intro K F G V
  have hK0_eq : K 0 = diagonal ![(1 : ℂ), 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hK0_unit : IsUnit (K 0) := by
    rw [hK0_eq, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hKred0_eq : structuredRedStiff K V V 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [structuredRedStiff_def, K, V, Matrix.mul_apply, conjTranspose_apply]
  have hKred0_unit : IsUnit (structuredRedStiff K V V 0) := hKred0_eq ▸ isUnit_one
  have hK0_inv : (K 0)⁻¹ = diagonal ![(1 : ℂ), 4⁻¹] := by
    rw [hK0_eq]; simpa using inv_diagonal_fin_two (a := 1) (b := 4) (by norm_num) (by norm_num)
  have hnot_range : (fun r ↦ ((K 0)⁻¹ * F 0) r 0) ∉ LinearMap.range V.mulVecLin := by
    rintro ⟨u, hu⟩; have h1 := congrFun hu 1
    simp [hK0_inv, F, V, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h1
  have hneq : structuredTransfer G K F 0 ≠ structuredRedTransfer G K F V V 0 := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp [structuredTransfer_def, structuredRedTransfer_def, hK0_inv, hKred0_eq, G, F, V,
      Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨hK0_unit, hKred0_unit, hnot_range, hneq⟩

end Witnesses

end Matrix
