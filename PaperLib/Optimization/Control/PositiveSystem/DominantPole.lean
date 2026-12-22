module

public import PaperLib.Optimization.Control.PositiveSystem.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Constructive Simple Dominant-Pole Positive Realization

This module establishes conic closure, finite-prefix shift grafting, finite-impulse-response (FIR)
internal positivity, and Farina and Rinaldi's constructive invariant cross-polytope cone positive
realization theorem for discrete-time causal single-input single-output (SISO) linear systems with
a strictly dominant simple real pole:

1. **Conic closure, finite-prefix shift grafting, and FIR internal positivity**:
   `PositiveSystem.IsInternallyPositive.zero`, `PositiveSystem.IsInternallyPositive.smul`,
   `PositiveSystem.IsInternallyPositive.add`, `PositiveSystem.IsInternallyPositive.sum`,
   finite-type index realization `PositiveSystem.isInternallyPositive_of_fintype_realization`,
   arbitrary delay / finite-prefix grafting `PositiveSystem.isInternallyPositive_of_shift`, and
   characterization of finitely supported (FIR) internal positivity by coordinatewise
   nonnegativity (`PositiveSystem.isInternallyPositive_of_eventually_zero`,
   `PositiveSystem.isInternallyPositive_iff_nonneg_of_eventually_zero`).
2. **Constructive cross-polytope cone positive realization for simple dominant-pole systems**:
   explicit invariant polyhedral cone construction on multi-step cross-polytope generators proving
   `PositiveSystem.isInternallyPositive_of_dominantPole_realization` for strictly dominant simple
   poles, together with a concrete sign-changing-subdominant witness
   (`PositiveSystem.subdominantAltImpulse`,
   `PositiveSystem.isInternallyPositive_subdominantAltImpulse`).

All results are proved under standard Lean axioms.

## Main declarations

- `PositiveSystem.isInternallyPositive_of_fintype_realization`,
  `PositiveSystem.IsInternallyPositive.zero`, `PositiveSystem.IsInternallyPositive.smul`,
  `PositiveSystem.IsInternallyPositive.add`, `PositiveSystem.IsInternallyPositive.sum`,
  `PositiveSystem.isInternallyPositive_of_shift`,
  `PositiveSystem.isInternallyPositive_of_eventually_zero`,
  `PositiveSystem.isInternallyPositive_iff_nonneg_of_eventually_zero`.
- `PositiveSystem.isInternallyPositive_of_dominantPole_realization`,
  `PositiveSystem.subdominantAltImpulse`,
  `PositiveSystem.isInternallyPositive_subdominantAltImpulse`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped BigOperators ENNReal

namespace PositiveSystem

/-! ### Closure, Finite-Type Realization, Shift Grafting, and FIR Internal Positivity -/

private lemma reindex_pow_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℝ) (b : α → ℝ) (t : ℕ) :
    ((Matrix.of fun i j ↦ A (e.symm i) (e.symm j)) ^ t) *ᵥ (b ∘ e.symm) =
      ((A ^ t) *ᵥ b) ∘ e.symm := by
  induction t with
  | zero =>
    ext j
    simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ', ← Matrix.mulVec_mulVec]
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
    exact e.symm.sum_comp fun k ↦ A (e.symm j) k * ((A ^ t) *ᵥ b) k

/-- Any $\ell^1(\mathbb{N})$ sequence realized by entrywise nonnegative state-space data
$(A, b, c, d)$ indexed by a nonempty finite type $\alpha$ is internally positive. -/
theorem isInternallyPositive_of_fintype_realization {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (A : Matrix α α ℝ) (b c : α → ℝ) (d : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hd : 0 ≤ d)
    {g : ℕ → ℝ} (hl1 : Memℓp g 1) (hg0 : g 0 = d)
    (hg_succ : ∀ t : ℕ, g (t + 1) = c ⬝ᵥ ((A ^ t) *ᵥ b)) :
    IsInternallyPositive g := by
  rw [isInternallyPositive_iff_exists_entrywiseNonneg]
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let S : LinearStateSpace (Fintype.card α) :=
    { A := Matrix.of fun i j ↦ A (e.symm i) (e.symm j)
      b := b ∘ e.symm
      c := c ∘ e.symm
      d := d
      hn := Fintype.card_pos }
  refine ⟨hl1, Fintype.card α, S, ?_, ?_⟩
  · rw [isEntrywiseNonneg_iff]
    exact ⟨fun i j ↦ hA _ _, fun i ↦ hb _, fun i ↦ hc _, hd⟩
  · funext t
    cases t with
    | zero => exact hg0.symm
    | succ t =>
      rw [LinearStateSpace.impulseResponse_succ, hg_succ t]
      change (c ∘ e.symm) ⬝ᵥ (((Matrix.of fun i j ↦ A (e.symm i) (e.symm j)) ^ t) *ᵥ
        (b ∘ e.symm)) = c ⬝ᵥ ((A ^ t) *ᵥ b)
      rw [reindex_pow_mulVec]
      simp only [dotProduct, Function.comp_apply]
      exact e.symm.sum_comp fun k ↦ c k * ((A ^ t) *ᵥ b) k

/-- The zero impulse response is internally positive. -/
theorem IsInternallyPositive.zero : IsInternallyPositive 0 := by
  refine isInternallyPositive_of_fintype_realization (α := Fin 1) 0 0 0 0
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) le_rfl (zero_memℓp) rfl fun t ↦ ?_
  simp

/-- Nonnegative scalar multiplication preserves internal positivity. -/
theorem IsInternallyPositive.smul {g : ℕ → ℝ} (hg : IsInternallyPositive g) {r : ℝ}
    (hr : 0 ≤ r) : IsInternallyPositive (r • g) := by
  obtain ⟨hl1, n, S, hS, rfl⟩ := (isInternallyPositive_iff_exists_entrywiseNonneg g).mp hg
  obtain ⟨hA, hb, hc, hd⟩ := (isEntrywiseNonneg_iff S).mp hS
  have : Nonempty (Fin n) := S.nonempty
  refine isInternallyPositive_of_fintype_realization S.A S.b (r • S.c) (r * S.d)
    hA hb (fun i ↦ mul_nonneg hr (hc i)) (mul_nonneg hr hd) (hl1.const_smul r) ?_ fun t ↦ ?_
  · simp
  · simp [smul_dotProduct]

private def sumBlockMatrix {α β : Type*} (A₁ : Matrix α α ℝ) (A₂ : Matrix β β ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.of fun p q ↦
    match p, q with
    | Sum.inl i, Sum.inl j => A₁ i j
    | Sum.inr i, Sum.inr j => A₂ i j
    | _, _ => 0

private lemma sumBlock_pow_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (A₁ : Matrix α α ℝ) (A₂ : Matrix β β ℝ) (b₁ : α → ℝ) (b₂ : β → ℝ) (t : ℕ) :
    ((sumBlockMatrix A₁ A₂) ^ t) *ᵥ Sum.elim b₁ b₂ =
      Sum.elim ((A₁ ^ t) *ᵥ b₁) ((A₂ ^ t) *ᵥ b₂) := by
  induction t with
  | zero =>
    ext x
    cases x <;> simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext x
    cases x with
    | inl i =>
      simp [sumBlockMatrix, Matrix.mulVec, dotProduct, pow_succ', ← Matrix.mulVec_mulVec]
    | inr i =>
      simp [sumBlockMatrix, Matrix.mulVec, dotProduct, pow_succ', ← Matrix.mulVec_mulVec]

/-- Pointwise addition of two internally positive impulse responses is internally positive. -/
theorem IsInternallyPositive.add {g₁ g₂ : ℕ → ℝ} (h₁ : IsInternallyPositive g₁)
    (h₂ : IsInternallyPositive g₂) : IsInternallyPositive (g₁ + g₂) := by
  obtain ⟨hl1, n₁, S₁, hS₁, rfl⟩ := (isInternallyPositive_iff_exists_entrywiseNonneg g₁).mp h₁
  obtain ⟨hl2, n₂, S₂, hS₂, rfl⟩ := (isInternallyPositive_iff_exists_entrywiseNonneg g₂).mp h₂
  obtain ⟨hA₁, hb₁, hc₁, hd₁⟩ := (isEntrywiseNonneg_iff S₁).mp hS₁
  obtain ⟨hA₂, hb₂, hc₂, hd₂⟩ := (isEntrywiseNonneg_iff S₂).mp hS₂
  have : Nonempty (Fin n₁ ⊕ Fin n₂) := ⟨Sum.inl ⟨0, S₁.hn⟩⟩
  refine isInternallyPositive_of_fintype_realization (sumBlockMatrix S₁.A S₂.A)
    (Sum.elim S₁.b S₂.b) (Sum.elim S₁.c S₂.c) (S₁.d + S₂.d)
    (fun p q ↦ by cases p <;> cases q <;> simp [sumBlockMatrix, hA₁, hA₂])
    (fun p ↦ by cases p <;> simp [hb₁, hb₂])
    (fun p ↦ by cases p <;> simp [hc₁, hc₂])
    (add_nonneg hd₁ hd₂) (hl1.add hl2) (by simp) fun t ↦ ?_
  rw [sumBlock_pow_mulVec]
  simp [dotProduct]

/-- Finite sums of internally positive impulse responses are internally positive. -/
theorem IsInternallyPositive.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, IsInternallyPositive (f i)) :
    IsInternallyPositive (fun t ↦ ∑ i ∈ s, f i t) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact IsInternallyPositive.zero
  | cons a s ha ih =>
    have hcons : (fun t ↦ ∑ i ∈ s.cons a ha, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_cons ha
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma memℓp_one_iff_summable_abs (g : ℕ → ℝ) :
    Memℓp g 1 ↔ Summable fun t : ℕ ↦ |g t| := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

private lemma delayOne_pow_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (k : ℕ) :
    ((Matrix.of fun (p q : Unit ⊕ Fin n) ↦
        match p, q with
        | Sum.inr i, Sum.inl () => b i
        | Sum.inr i, Sum.inr j => A i j
        | _, _ => 0) ^ (k + 1)) *ᵥ Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (0 : Fin n → ℝ) =
      Sum.elim (fun _ : Unit ↦ (0 : ℝ)) ((A ^ k) *ᵥ b) := by
  induction k with
  | zero =>
    ext x
    cases x <;> simp [Matrix.mulVec, dotProduct]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext x
    cases x with
    | inl u => simp [Matrix.mulVec, dotProduct]
    | inr i => simp [Matrix.mulVec, dotProduct, pow_succ', ← Matrix.mulVec_mulVec]

private lemma isInternallyPositive_of_shift_one {g : ℕ → ℝ} (hg0 : 0 ≤ g 0)
    (hshift : IsInternallyPositive (fun k : ℕ ↦ g (k + 1))) :
    IsInternallyPositive g := by
  obtain ⟨hl1_shift, n, S, hS, himp⟩ :=
    (isInternallyPositive_iff_exists_entrywiseNonneg (fun k ↦ g (k + 1))).mp hshift
  obtain ⟨hA, hb, hc, hd⟩ := (isEntrywiseNonneg_iff S).mp hS
  have hl1 : Memℓp g 1 := by
    rw [memℓp_one_iff_summable_abs] at hl1_shift ⊢
    exact (summable_nat_add_iff 1).mp hl1_shift
  let A' : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    Matrix.of fun p q ↦
      match p, q with
      | Sum.inr i, Sum.inl () => S.b i
      | Sum.inr i, Sum.inr j => S.A i j
      | _, _ => 0
  refine isInternallyPositive_of_fintype_realization A'
    (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (0 : Fin n → ℝ))
    (Sum.elim (fun _ : Unit ↦ S.d) S.c)
    (g 0)
    (fun p q ↦ by cases p <;> cases q <;> simp [A', hA, hb])
    (fun p ↦ by cases p <;> simp)
    (fun p ↦ by cases p <;> simp [hc, hd])
    hg0 hl1 rfl fun t ↦ ?_
  cases t with
  | zero =>
    have h0 := congr_fun himp 0
    simp only [LinearStateSpace.impulseResponse_zero] at h0
    simp [dotProduct, h0]
  | succ k =>
    rw [delayOne_pow_mulVec]
    have hk := congr_fun himp (k + 1)
    simp only [LinearStateSpace.impulseResponse_succ] at hk
    simpa [dotProduct] using hk.symm

/-- Finite-prefix shift grafting: if $g : \mathbb{N} \to \mathbb{R}$ is coordinatewise nonnegative
and some shifted tail $k \mapsto g(t_0 + k)$ is internally positive, then $g$ itself is internally
positive. -/
theorem isInternallyPositive_of_shift {g : ℕ → ℝ} (hgnonneg : ∀ t : ℕ, 0 ≤ g t) {t₀ : ℕ}
    (hshift : IsInternallyPositive (fun k : ℕ ↦ g (t₀ + k))) :
    IsInternallyPositive g := by
  induction t₀ generalizing g with
  | zero =>
    simpa using hshift
  | succ t₀ ih =>
    apply isInternallyPositive_of_shift_one (hgnonneg 0)
    apply ih (fun t ↦ hgnonneg (t + 1))
    have heq : (fun k : ℕ ↦ g (t₀ + k + 1)) = fun k : ℕ ↦ g (t₀ + 1 + k) := by
      funext k
      ring_nf
    rwa [heq]

/-- Every coordinatewise nonnegative finitely supported (FIR) sequence is internally positive. -/
theorem isInternallyPositive_of_eventually_zero {g : ℕ → ℝ} (hnonneg : ∀ t : ℕ, 0 ≤ g t)
    (hev : ∃ N : ℕ, ∀ t ≥ N, g t = 0) :
    IsInternallyPositive g := by
  obtain ⟨N, hN⟩ := hev
  refine isInternallyPositive_of_shift hnonneg (t₀ := N) ?_
  have hzero : (fun k : ℕ ↦ g (N + k)) = 0 := by
    funext k
    exact hN (N + k) (Nat.le_add_right N k)
  rw [hzero]
  exact IsInternallyPositive.zero

/-- For any finitely supported (FIR) impulse response, internal positivity is equivalent to
coordinatewise nonnegativity. -/
theorem isInternallyPositive_iff_nonneg_of_eventually_zero {g : ℕ → ℝ}
    (hev : ∃ N : ℕ, ∀ t ≥ N, g t = 0) :
    IsInternallyPositive g ↔ ∀ t : ℕ, 0 ≤ g t :=
  ⟨fun hg ↦ hg.nonneg, fun hnonneg ↦ isInternallyPositive_of_eventually_zero hnonneg hev⟩

/-! ### Constructive Polyhedral Cross-Polytope Cone Realization for Simple Dominant Poles -/

private def vecL1Norm {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |y i|

private def matEntryL1Norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |M i j|

private lemma vecL1Norm_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ vecL1Norm y :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (y i)

private lemma matEntryL1Norm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matEntryL1Norm M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma vecL1Norm_smul {n : ℕ} (r : ℝ) (y : Fin n → ℝ) :
    vecL1Norm (r • y) = |r| * vecL1Norm y := by
  simp only [vecL1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

private lemma vecL1Norm_mulVec_single_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    vecL1Norm (M *ᵥ Pi.single j 1) ≤ matEntryL1Norm M := by
  simp only [vecL1Norm, matEntryL1Norm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hij : (M *ᵥ Pi.single j 1) i = M i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hij]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (M i k)) (Finset.mem_univ j)

private lemma vecL1Norm_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecL1Norm (M *ᵥ v) ≤ matEntryL1Norm M * vecL1Norm v := by
  calc
    vecL1Norm (M *ᵥ v)
      = ∑ i : Fin n, |∑ j : Fin n, M i j * v j| := by rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ abs_mul (M i j) (v j))
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * vecL1Norm v := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j))
          (abs_nonneg (M i j))
    _ = matEntryL1Norm M * vecL1Norm v := by
        simp only [matEntryL1Norm, ← Finset.sum_mul]

private lemma abs_dotProduct_le_vecL1Norm {n : ℕ} (c y : Fin n → ℝ) :
    |c ⬝ᵥ y| ≤ vecL1Norm c * vecL1Norm y := by
  calc
    |c ⬝ᵥ y|
      = |∑ i : Fin n, c i * y i| := rfl
    _ ≤ ∑ i : Fin n, |c i| * |y i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ abs_mul (c i) (y i))
    _ ≤ ∑ i : Fin n, |c i| * vecL1Norm y := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k)) (Finset.mem_univ i))
          (abs_nonneg (c i))
    _ = vecL1Norm c * vecL1Norm y := by simp only [vecL1Norm, ← Finset.sum_mul]

private noncomputable def crossWeightPos {n : ℕ} (R : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (y i) 0 / R + (R - vecL1Norm y) / (2 * (n : ℝ) * R)

private noncomputable def crossWeightNeg {n : ℕ} (R : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (-y i) 0 / R + (R - vecL1Norm y) / (2 * (n : ℝ) * R)

private lemma max_add_max_neg_eq_abs (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]

private lemma max_sub_max_neg_eq_self (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

private lemma crossWeightPos_nonneg {n : ℕ} {R : ℝ} (hR : 0 < R) {y : Fin n → ℝ}
    (hy : vecL1Norm y ≤ R) (i : Fin n) :
    0 ≤ crossWeightPos R y i := by
  have hsub : 0 ≤ R - vecL1Norm y := sub_nonneg.mpr hy
  exact add_nonneg (div_nonneg (le_max_right _ _) hR.le)
    (div_nonneg hsub (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hR.le))

private lemma crossWeightNeg_nonneg {n : ℕ} {R : ℝ} (hR : 0 < R) {y : Fin n → ℝ}
    (hy : vecL1Norm y ≤ R) (i : Fin n) :
    0 ≤ crossWeightNeg R y i := by
  have hsub : 0 ≤ R - vecL1Norm y := sub_nonneg.mpr hy
  exact add_nonneg (div_nonneg (le_max_right _ _) hR.le)
    (div_nonneg hsub (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hR.le))

private lemma sum_crossWeights_eq_one {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (y : Fin n → ℝ) :
    ∑ i : Fin n, (crossWeightPos R y i + crossWeightNeg R y i) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hterm : ∀ i : Fin n,
      crossWeightPos R y i + crossWeightNeg R y i =
        |y i| / R + (R - vecL1Norm y) / ((n : ℝ) * R) := fun i ↦ by
    simp only [crossWeightPos, crossWeightNeg]
    have hmax := congr_arg ((2 * (n : ℝ)) * ·) (max_add_max_neg_eq_abs (y i))
    field_simp
    linarith
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change vecL1Norm y / R + (n : ℝ) * ((R - vecL1Norm y) / ((n : ℝ) * R)) = 1
  field_simp
  ring

private lemma sum_crossWeights_smul_single {n : ℕ} {R : ℝ} (hR : 0 < R) (y : Fin n → ℝ) :
    ∑ i : Fin n,
        (crossWeightPos R y i • (R • Pi.single i (1 : ℝ)) +
          crossWeightNeg R y i • ((-R) • Pi.single i (1 : ℝ))) = y := by
  have hR0 : R ≠ 0 := hR.ne'
  ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp only [Pi.single_eq_same, mul_one, crossWeightPos, crossWeightNeg]
    have hmax := max_sub_max_neg_eq_self (y k)
    field_simp
    linarith
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private abbrev ConeIdx (N n : ℕ) := Fin N × Fin n × Bool

private def coneGenScalar {N n : ℕ} (ρ : ℝ) (u : ConeIdx N n) : ℝ :=
  ρ ^ u.1.val

private def coneGenVec {N n : ℕ} (ρ R : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (u : ConeIdx N n) : Fin n → ℝ :=
  (ρ ^ u.1.val * (if u.2.2 then R else -R)) • ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1)

private noncomputable def coneMatrix {N n : ℕ} (ρ R : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (ConeIdx N n) (ConeIdx N n) ℝ :=
  Matrix.of fun u v ↦
    if hr : v.1.val + 1 < N then
      if u = (⟨v.1.val + 1, hr⟩, v.2.1, v.2.2) then 1 else 0
    else
      let z : Fin n → ℝ := (if v.2.2 then R else -R) • ((B ^ N) *ᵥ Pi.single v.2.1 1)
      if u.1.val = 0 then
        ρ ^ N * (if u.2.2 then crossWeightPos R z u.2.1 else crossWeightNeg R z u.2.1)
      else 0

private lemma coneMatrix_nonneg {N n : ℕ} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R)
    {B : Matrix (Fin n) (Fin n) ℝ} (hBN : matEntryL1Norm (B ^ N) ≤ 1)
    (u v : ConeIdx N n) :
    0 ≤ coneMatrix ρ R B u v := by
  simp only [coneMatrix, Matrix.of_apply]
  by_cases hr : v.1.val + 1 < N
  · simp only [hr, ↓reduceDIte]
    by_cases heq : u = (⟨v.1.val + 1, hr⟩, v.2.1, v.2.2) <;> simp [heq]
  · simp only [hr, ↓reduceDIte]
    by_cases hr0 : u.1.val = 0
    · simp only [hr0, ↓reduceIte]
      have hz : vecL1Norm ((if v.2.2 then R else -R) • ((B ^ N) *ᵥ Pi.single v.2.1 1)) ≤ R := by
        rw [vecL1Norm_smul]
        have habs : |if v.2.2 then R else -R| = R := by
          cases v.2.2 <;> simp [abs_of_pos hR]
        rw [habs]
        exact mul_le_of_le_one_right hR.le
          ((vecL1Norm_mulVec_single_le (B ^ N) v.2.1).trans hBN)
      cases u.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg (pow_nonneg hρ N) (crossWeightNeg_nonneg hR hz u.2.1)
      · simp only [↓reduceIte]
        exact mul_nonneg (pow_nonneg hρ N) (crossWeightPos_nonneg hR hz u.2.1)
    · simp [hr0]

private lemma coneMatrix_col_scalar {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {ρ R : ℝ}
    (hR : 0 < R) (B : Matrix (Fin n) (Fin n) ℝ) (v : ConeIdx N n) :
    ∑ u : ConeIdx N n, coneMatrix ρ R B u v * coneGenScalar ρ u = ρ * coneGenScalar ρ v := by
  simp only [coneMatrix, Matrix.of_apply]
  by_cases hr : v.1.val + 1 < N
  · simp only [hr, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨v.1.val + 1, hr⟩, v.2.1, v.2.2)]
    · simp [coneGenScalar, pow_succ']
    · intro u _ huv
      simp [huv]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hr, ↓reduceDIte]
    let m : ℕ := v.1.val
    have hvN : m + 1 = N := by omega
    let z : Fin n → ℝ := (if v.2.2 then R else -R) • ((B ^ N) *ᵥ Pi.single v.2.1 1)
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · rw [Fintype.sum_prod_type]
      simp only [↓reduceIte]
      change (∑ i : Fin n, ∑ s : Bool,
          (ρ ^ N * (if s then crossWeightPos R z i else crossWeightNeg R z i)) *
            coneGenScalar ρ (⟨0, hN⟩, i, s)) = ρ * ρ ^ m
      have hrow : ∀ i : Fin n,
          (∑ s : Bool,
              (ρ ^ N * (if s then crossWeightPos R z i else crossWeightNeg R z i)) *
                coneGenScalar ρ (⟨0, hN⟩, i, s)) =
            ρ ^ N * (crossWeightPos R z i + crossWeightNeg R z i) := fun i ↦ by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, coneGenScalar, pow_zero, mul_one]
        ring
      simp_rw [hrow]
      rw [← Finset.mul_sum, sum_crossWeights_eq_one hn hR z, mul_one, ← hvN, pow_succ']
    · intro r' _ hr'
      have hr'0 : r'.val ≠ 0 := fun h0 ↦ hr' (Fin.ext h0)
      simp [hr'0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma coneMatrix_col_vec {N n : ℕ} (hN : 0 < N) {ρ R : ℝ} (hR : 0 < R)
    (B : Matrix (Fin n) (Fin n) ℝ) (v : ConeIdx N n) :
    ∑ u : ConeIdx N n, coneMatrix ρ R B u v • coneGenVec ρ R B u =
      ρ • (B *ᵥ coneGenVec ρ R B v) := by
  simp only [coneMatrix, Matrix.of_apply]
  by_cases hr : v.1.val + 1 < N
  · simp only [hr, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨v.1.val + 1, hr⟩, v.2.1, v.2.2)]
    · simp only [↓reduceIte, one_smul, coneGenVec, pow_succ', ← Matrix.mulVec_mulVec,
        Matrix.mulVec_smul]
      ext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · intro u _ huv
      simp [huv]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hr, ↓reduceDIte]
    let m : ℕ := v.1.val
    let j : Fin n := v.2.1
    let sgn : Bool := v.2.2
    have hvN : m + 1 = N := by omega
    let z : Fin n → ℝ := (if sgn then R else -R) • ((B ^ N) *ᵥ Pi.single j 1)
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · rw [Fintype.sum_prod_type]
      simp only [↓reduceIte]
      change (∑ i : Fin n, ∑ s : Bool,
          (ρ ^ N * (if s then crossWeightPos R z i else crossWeightNeg R z i)) •
            coneGenVec ρ R B (⟨0, hN⟩, i, s)) =
        ρ • (B *ᵥ ((ρ ^ m * (if sgn then R else -R)) • ((B ^ m) *ᵥ Pi.single j 1)))
      have hrow : ∀ i : Fin n,
          (∑ s : Bool,
              (ρ ^ N * (if s then crossWeightPos R z i else crossWeightNeg R z i)) •
                coneGenVec ρ R B (⟨0, hN⟩, i, s)) =
            ρ ^ N •
              (crossWeightPos R z i • (R • Pi.single i (1 : ℝ)) +
                crossWeightNeg R z i • ((-R) • Pi.single i (1 : ℝ))) := fun i ↦ by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, coneGenVec, pow_zero, one_mul,
          Matrix.one_mulVec]
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hrow]
      rw [← Finset.smul_sum, sum_crossWeights_smul_single hR z]
      dsimp only [z]
      rw [← hvN, pow_succ' ρ m, pow_succ' B m, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      ext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · intro r' _ hr'
      have hr'0 : r'.val ≠ 0 := fun h0 ↦ hr' (Fin.ext h0)
      simp [hr'0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma coneFeature_pow_scalar {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {ρ R : ℝ}
    (hR : 0 < R) (B : Matrix (Fin n) (Fin n) ℝ) (x : ConeIdx N n → ℝ) (k : ℕ) :
    (∑ u : ConeIdx N n, ((coneMatrix ρ R B ^ k) *ᵥ x) u * coneGenScalar ρ u) =
      ρ ^ k * ∑ u : ConeIdx N n, x u * coneGenScalar ρ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep : ∀ y : ConeIdx N n → ℝ,
        (∑ u : ConeIdx N n, (coneMatrix ρ R B *ᵥ y) u * coneGenScalar ρ u) =
          ρ * ∑ v : ConeIdx N n, y v * coneGenScalar ρ v := fun y ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ v : ConeIdx N n, ∑ u : ConeIdx N n,
            coneMatrix ρ R B u v * y v * coneGenScalar ρ u
          = ∑ v : ConeIdx N n, y v * ∑ u : ConeIdx N n,
              coneMatrix ρ R B u v * coneGenScalar ρ u := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ by ring
        _ = ∑ v : ConeIdx N n, y v * (ρ * coneGenScalar ρ v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [coneMatrix_col_scalar hN hn hR B v]
        _ = ρ * ∑ v : ConeIdx N n, y v * coneGenScalar ρ v := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hstep, ih, pow_succ']
    ring

private lemma coneFeature_pow_vec {N n : ℕ} (hN : 0 < N) {ρ R : ℝ} (hR : 0 < R)
    (B : Matrix (Fin n) (Fin n) ℝ) (x : ConeIdx N n → ℝ) (k : ℕ) :
    (∑ u : ConeIdx N n, ((coneMatrix ρ R B ^ k) *ᵥ x) u • coneGenVec ρ R B u) =
      ρ ^ k • ((B ^ k) *ᵥ ∑ u : ConeIdx N n, x u • coneGenVec ρ R B u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep : ∀ y : ConeIdx N n → ℝ,
        (∑ u : ConeIdx N n, (coneMatrix ρ R B *ᵥ y) u • coneGenVec ρ R B u) =
          ρ • (B *ᵥ ∑ v : ConeIdx N n, y v • coneGenVec ρ R B v) := fun y ↦ by
      simp only [Matrix.mulVec, dotProduct]
      have hexp : ∀ u : ConeIdx N n,
          (∑ v : ConeIdx N n, coneMatrix ρ R B u v * y v) • coneGenVec ρ R B u =
            ∑ v : ConeIdx N n, y v • (coneMatrix ρ R B u v • coneGenVec ρ R B u) := fun u ↦ by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [smul_smul, mul_comm]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hcol : ∀ v : ConeIdx N n,
          ∑ u : ConeIdx N n, y v • (coneMatrix ρ R B u v • coneGenVec ρ R B u) =
            y v • (ρ • (B *ᵥ coneGenVec ρ R B v)) := fun v ↦ by
        rw [← Finset.smul_sum, coneMatrix_col_vec hN hR B v]
      simp_rw [hcol]
      have hlin : B *ᵥ ∑ v : ConeIdx N n, y v • coneGenVec ρ R B v =
          ∑ v : ConeIdx N n, y v • (B *ᵥ coneGenVec ρ R B v) := by
        rw [← Matrix.mulVecLin_apply, map_sum]
        simp
      rw [hlin, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [smul_comm]
    rw [hstep, ih, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul]
    congr 1
    · exact (pow_succ' ρ k).symm
    · rw [pow_succ']

/-- **Farina–Rinaldi Constructive Simple Dominant-Pole Realization Theorem**: if a coordinatewise
nonnegative causal impulse response $g : \mathbb{N} \to \mathbb{R}$ decomposes for $t \ge 0$ into
a strictly positive simple dominant mode $a \rho^{t+1}$ ($a > 0$, $\rho \in (0, 1)$) plus a
subdominant state-space contribution $\rho^{t+1} (c \cdot B^t b)$ whose normalized transition
powers satisfy $B^t \to 0$ entrywise as $t \to \infty$, then $g$ is internally positive. -/
theorem isInternallyPositive_of_dominantPole_realization {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha : 0 < a) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (hB : ∀ i j : Fin n, Filter.Tendsto (fun t : ℕ ↦ (B ^ t) i j) Filter.atTop (nhds 0))
    {g : ℕ → ℝ} (hgnonneg : ∀ t : ℕ, 0 ≤ g t)
    (hg : ∀ t : ℕ, g (t + 1) = a * ρ ^ (t + 1) + ρ ^ (t + 1) * (c ⬝ᵥ ((B ^ t) *ᵥ b))) :
    IsInternallyPositive g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hg_simple : ∀ t : ℕ, g (t + 1) = a * ρ ^ (t + 1) := fun t ↦ by
      rw [hg t]
      simp [dotProduct]
    have hl1 : Memℓp g 1 := by
      rw [memℓp_one_iff_summable_abs, ← summable_nat_add_iff 1]
      have hgeom : Summable fun t : ℕ ↦ (a * ρ) * ρ ^ t :=
        (summable_geometric_of_lt_one hρ0.le hρ1).mul_left (a * ρ)
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hgeom
      rw [hg_simple t, abs_of_pos (mul_pos ha (pow_pos hρ0 (t + 1))), pow_succ']
      exact le_of_eq (by ring)
    refine isInternallyPositive_of_fintype_realization (α := Fin 1)
      (Matrix.diagonal fun _ ↦ ρ) (fun _ ↦ a * ρ) (fun _ ↦ 1) (g 0)
      (fun i j ↦ by
        fin_cases i
        fin_cases j
        simpa using hρ0.le)
      (fun _ ↦ (mul_pos ha hρ0).le) (fun _ ↦ zero_le_one) (hgnonneg 0)
      hl1 rfl fun t ↦ ?_
    rw [hg_simple t]
    simp only [Matrix.diagonal_pow, Matrix.mulVec_diagonal, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, one_mul, Pi.pow_apply, pow_succ]
    ring
  · have hnorm_tendsto : Filter.Tendsto (fun r : ℕ ↦ matEntryL1Norm (B ^ r))
        Filter.atTop (nhds 0) := by
      have hsum : (0 : ℝ) = ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ) := by simp
      rw [hsum]
      refine tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      simpa using (hB i j).abs
    have hev1 : ∀ᶠ r : ℕ in Filter.atTop, matEntryL1Norm (B ^ r) < 1 :=
      (tendsto_order.mp hnorm_tendsto).2 1 zero_lt_one
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev1
    let N : ℕ := N₁ + 1
    have hN_pos : 0 < N := Nat.succ_pos N₁
    have hBN : matEntryL1Norm (B ^ N) ≤ 1 := (hN₁ N (Nat.le_succ N₁)).le
    let M_B : ℝ := 1 + ∑ r ∈ Finset.range N₁, matEntryL1Norm (B ^ r)
    have hMB_one : 1 ≤ M_B :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ matEntryL1Norm_nonneg (B ^ r))
    have hMB_pos : 0 < M_B := zero_lt_one.trans_le hMB_one
    have hMB_bound : ∀ r : ℕ, matEntryL1Norm (B ^ r) ≤ M_B := fun r ↦ by
      by_cases hr : r < N₁
      · have hle : matEntryL1Norm (B ^ r) ≤ ∑ k ∈ Finset.range N₁, matEntryL1Norm (B ^ k) :=
          Finset.single_le_sum (fun k _ ↦ matEntryL1Norm_nonneg (B ^ k)) (Finset.mem_range.mpr hr)
        linarith
      · exact (hN₁ r (Nat.not_lt.mp hr)).le.trans hMB_one
    let C_c : ℝ := vecL1Norm c + 1
    have hCc_pos : 0 < C_c := add_pos_of_nonneg_of_pos (vecL1Norm_nonneg c) zero_lt_one
    have hCc_le : vecL1Norm c ≤ C_c := le_add_of_nonneg_right zero_le_one
    let R : ℝ := a / (2 * M_B * C_c)
    have hR_pos : 0 < R := div_pos ha (mul_pos (mul_pos zero_lt_two hMB_pos) hCc_pos)
    have hb_tendsto : Filter.Tendsto (fun t : ℕ ↦ vecL1Norm ((B ^ t) *ᵥ b))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun t ↦ vecL1Norm_nonneg _) (fun t ↦ vecL1Norm_mulVec_le (B ^ t) b) ?_
      simpa using hnorm_tendsto.mul_const (vecL1Norm b)
    obtain ⟨t₀, ht₀⟩ :=
      Filter.eventually_atTop.mp ((tendsto_order.mp hb_tendsto).2 R hR_pos)
    have hy₀ : vecL1Norm ((B ^ t₀) *ᵥ b) ≤ R := (ht₀ t₀ le_rfl).le
    let y₀ : Fin n → ℝ := (B ^ t₀) *ᵥ b
    have : Nonempty (ConeIdx N n) := ⟨(⟨0, hN_pos⟩, ⟨0, hn⟩, true)⟩
    let A_cone : Matrix (ConeIdx N n) (ConeIdx N n) ℝ := coneMatrix ρ R B
    let b_cone : ConeIdx N n → ℝ := fun u ↦
      if u.1.val = 0 then
        ρ ^ (t₀ + 1) *
          (if u.2.2 then crossWeightPos R y₀ u.2.1 else crossWeightNeg R y₀ u.2.1)
      else 0
    let c_cone : ConeIdx N n → ℝ := fun u ↦
      a * coneGenScalar ρ u + c ⬝ᵥ coneGenVec ρ R B u
    have hc_cone_nonneg : ∀ u : ConeIdx N n, 0 ≤ c_cone u := fun u ↦ by
      simp only [c_cone, coneGenScalar, coneGenVec, dotProduct_smul, smul_eq_mul]
      have hexpr : a * ρ ^ u.1.val + ρ ^ u.1.val * (if u.2.2 then R else -R) *
            (c ⬝ᵥ ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1)) =
          ρ ^ u.1.val *
            (a + (if u.2.2 then R else -R) * (c ⬝ᵥ ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1))) := by
        ring
      rw [hexpr]
      refine mul_nonneg (pow_nonneg hρ0.le _) ?_
      have habs_sign : |if u.2.2 then R else -R| = R := by
        cases u.2.2 <;> simp [abs_of_pos hR_pos]
      have hdot_abs :
          |(if u.2.2 then R else -R) * (c ⬝ᵥ ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1))| ≤ a / 2 := by
        rw [abs_mul, habs_sign]
        have h1 : |c ⬝ᵥ ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1)| ≤ C_c * M_B := by
          calc
            |c ⬝ᵥ ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1)|
              ≤ vecL1Norm c * vecL1Norm ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1) :=
                abs_dotProduct_le_vecL1Norm c _
            _ ≤ C_c * matEntryL1Norm (B ^ u.1.val) :=
                mul_le_mul hCc_le (vecL1Norm_mulVec_single_le _ _)
                  (vecL1Norm_nonneg _) hCc_pos.le
            _ ≤ C_c * M_B :=
                mul_le_mul_of_nonneg_left (hMB_bound u.1.val) hCc_pos.le
        have hR_eq : R * (C_c * M_B) = a / 2 := by
          dsimp only [R]
          have hMB0 : M_B ≠ 0 := hMB_pos.ne'
          have hCc0 : C_c ≠ 0 := hCc_pos.ne'
          field_simp
        exact (mul_le_mul_of_nonneg_left h1 hR_pos.le).trans_eq hR_eq
      linarith [neg_abs_le ((if u.2.2 then R else -R) *
        (c ⬝ᵥ ((B ^ u.1.val) *ᵥ Pi.single u.2.1 1)))]
    have hb_cone_nonneg : ∀ u : ConeIdx N n, 0 ≤ b_cone u := fun u ↦ by
      dsimp only [b_cone]
      split_ifs with hr0 hs
      · exact mul_nonneg (pow_nonneg hρ0.le _) (crossWeightPos_nonneg hR_pos hy₀ u.2.1)
      · exact mul_nonneg (pow_nonneg hρ0.le _) (crossWeightNeg_nonneg hR_pos hy₀ u.2.1)
      · exact le_rfl
    have hb_scalar : (∑ u : ConeIdx N n, b_cone u * coneGenScalar ρ u) = ρ ^ (t₀ + 1) := by
      dsimp only [b_cone]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hN_pos⟩]
      · rw [Fintype.sum_prod_type]
        have hrow : ∀ i : Fin n,
            (∑ s : Bool,
                (ρ ^ (t₀ + 1) *
                  (if s then crossWeightPos R y₀ i else crossWeightNeg R y₀ i)) *
                  coneGenScalar ρ (⟨0, hN_pos⟩, i, s)) =
              ρ ^ (t₀ + 1) * (crossWeightPos R y₀ i + crossWeightNeg R y₀ i) := fun i ↦ by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coneGenScalar, pow_zero, mul_one]
          ring
        simp only [↓reduceIte, hrow, ← Finset.mul_sum, sum_crossWeights_eq_one hn hR_pos y₀,
          mul_one]
      · intro r' _ hr'
        have hr'0 : r'.val ≠ 0 := fun h0 ↦ hr' (Fin.ext h0)
        simp [hr'0]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hb_vec : (∑ u : ConeIdx N n, b_cone u • coneGenVec ρ R B u) = ρ ^ (t₀ + 1) • y₀ := by
      dsimp only [b_cone]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hN_pos⟩]
      · rw [Fintype.sum_prod_type]
        have hrow : ∀ i : Fin n,
            (∑ s : Bool,
                (ρ ^ (t₀ + 1) *
                  (if s then crossWeightPos R y₀ i else crossWeightNeg R y₀ i)) •
                  coneGenVec ρ R B (⟨0, hN_pos⟩, i, s)) =
              ρ ^ (t₀ + 1) •
                (crossWeightPos R y₀ i • (R • Pi.single i (1 : ℝ)) +
                  crossWeightNeg R y₀ i • ((-R) • Pi.single i (1 : ℝ))) := fun i ↦ by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coneGenVec, pow_zero, one_mul,
            Matrix.one_mulVec]
          ext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        simp only [↓reduceIte, hrow, ← Finset.smul_sum, sum_crossWeights_smul_single hR_pos y₀]
      · intro r' _ hr'
        have hr'0 : r'.val ≠ 0 := fun h0 ↦ hr' (Fin.ext h0)
        simp [hr'0]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hl1_shift : Memℓp (fun m : ℕ ↦ g (t₀ + m)) 1 := by
      rw [memℓp_one_iff_summable_abs, ← summable_nat_add_iff 1]
      let K : ℝ := a + C_c * (M_B * vecL1Norm b)
      have hgeom : Summable fun k : ℕ ↦ (K * ρ ^ (t₀ + 1)) * ρ ^ k :=
        (summable_geometric_of_lt_one hρ0.le hρ1).mul_left (K * ρ ^ (t₀ + 1))
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hgeom
      have hidx : t₀ + (k + 1) = (t₀ + k) + 1 := by omega
      rw [hidx, abs_of_nonneg (hgnonneg _), hg (t₀ + k)]
      have hsub : c ⬝ᵥ ((B ^ (t₀ + k)) *ᵥ b) ≤ C_c * (M_B * vecL1Norm b) := by
        calc
          c ⬝ᵥ ((B ^ (t₀ + k)) *ᵥ b)
            ≤ |c ⬝ᵥ ((B ^ (t₀ + k)) *ᵥ b)| := le_abs_self _
          _ ≤ vecL1Norm c * vecL1Norm ((B ^ (t₀ + k)) *ᵥ b) :=
              abs_dotProduct_le_vecL1Norm c _
          _ ≤ C_c * (matEntryL1Norm (B ^ (t₀ + k)) * vecL1Norm b) :=
              mul_le_mul hCc_le (vecL1Norm_mulVec_le _ _) (vecL1Norm_nonneg _) hCc_pos.le
          _ ≤ C_c * (M_B * vecL1Norm b) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hMB_bound _) (vecL1Norm_nonneg b)) hCc_pos.le
      have hpow_eq : ρ ^ (t₀ + k + 1) = ρ ^ (t₀ + 1) * ρ ^ k := by
        rw [show t₀ + k + 1 = (t₀ + 1) + k by omega, pow_add]
      rw [hpow_eq]
      dsimp only [K]
      have hρpos : 0 ≤ ρ ^ (t₀ + 1) * ρ ^ k :=
        mul_nonneg (pow_nonneg hρ0.le (t₀ + 1)) (pow_nonneg hρ0.le k)
      have hmul := mul_le_mul_of_nonneg_left hsub hρpos
      linarith
    have htail_pos : IsInternallyPositive (fun m : ℕ ↦ g (t₀ + m)) := by
      refine isInternallyPositive_of_fintype_realization A_cone b_cone c_cone (g t₀)
        (coneMatrix_nonneg hρ0.le hR_pos hBN) hb_cone_nonneg hc_cone_nonneg (hgnonneg t₀)
        hl1_shift (by simp) fun k ↦ ?_
      have hreadout : ∀ x : ConeIdx N n → ℝ,
          c_cone ⬝ᵥ x =
            a * (∑ u : ConeIdx N n, x u * coneGenScalar ρ u) +
              c ⬝ᵥ (∑ u : ConeIdx N n, x u • coneGenVec ρ R B u) := fun x ↦ by
        simp only [c_cone, dotProduct, add_mul, Finset.sum_add_distrib, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
        · simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hreadout, coneFeature_pow_scalar hN_pos hn hR_pos B b_cone k,
        coneFeature_pow_vec hN_pos hR_pos B b_cone k, hb_scalar, hb_vec]
      rw [Matrix.mulVec_smul, smul_smul, dotProduct_smul, smul_eq_mul]
      dsimp only [y₀]
      rw [Matrix.mulVec_mulVec, ← pow_add B k t₀, Nat.add_comm k t₀,
        show t₀ + (k + 1) = (t₀ + k) + 1 by omega, hg (t₀ + k)]
      have hpow_eq : ρ ^ (t₀ + k + 1) = ρ ^ k * ρ ^ (t₀ + 1) := by
        rw [show t₀ + k + 1 = k + (t₀ + 1) by omega, pow_add]
      rw [hpow_eq]
    exact isInternallyPositive_of_shift hgnonneg htail_pos

/-! ### Concrete Alternating-Subdominant Dominant-Pole Witness -/

/-- Impulse response $g_t = (1 / 2)^t + (-1 / 4)^t$ ($t \in \mathbb{N}$), combining a dominant
positive mode at $\rho = 1 / 2$ with an alternating negative-pole mode at $-1 / 4$ whose natural
diagonal realization has negative state entry $-1 / 4 < 0$. -/
noncomputable def subdominantAltImpulse (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ t + (-1 / 4 : ℝ) ^ t

private lemma diagOne_pow_apply (r : ℝ) (k : ℕ) (i j : Fin 1) :
    ((Matrix.diagonal fun _ : Fin 1 ↦ r) ^ k) i j = r ^ k := by
  rw [Matrix.diagonal_pow]
  fin_cases i
  fin_cases j
  simp

/-- By `isInternallyPositive_of_dominantPole_realization`, `subdominantAltImpulse` admits an
entrywise nonnegative finite-dimensional state-space realization despite its negative pole at
$-1 / 4$. -/
theorem isInternallyPositive_subdominantAltImpulse :
    IsInternallyPositive subdominantAltImpulse := by
  refine isInternallyPositive_of_dominantPole_realization (ρ := 1 / 2) (a := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (Matrix.diagonal fun _ : Fin 1 ↦ (-1 / 2 : ℝ))
    (fun _ : Fin 1 ↦ (-1 / 2 : ℝ))
    (fun _ : Fin 1 ↦ (1 : ℝ))
    (fun i j ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · simp_rw [diagOne_pow_apply]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  · dsimp only [subdominantAltImpulse]
    have hle : |(-1 / 4 : ℝ) ^ t| ≤ (1 / 2 : ℝ) ^ t := by
      rw [abs_pow]
      norm_num
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
    linarith [neg_abs_le ((-1 / 4 : ℝ) ^ t)]
  · dsimp only [subdominantAltImpulse]
    simp only [Matrix.diagonal_pow, Matrix.mulVec_diagonal, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, one_mul, Pi.pow_apply, ← pow_succ]
    have hmul : (1 / 2 : ℝ) ^ (t + 1) * (-1 / 2 : ℝ) ^ (t + 1) = (-1 / 4 : ℝ) ^ (t + 1) := by
      rw [← mul_pow]
      norm_num
    linarith [hmul]

end PositiveSystem
