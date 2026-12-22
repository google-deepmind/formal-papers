module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Threshold Boolean Functions, Self-Duality, and Chow's Uniqueness Theorem

This module develops the foundational theory of linear threshold Boolean functions (Boolean
halfspaces), antipodal self-duality, signed-permutation hypercube symmetry, Chow parameters, and
threshold counting bounds:

1. **Antipodal involution, Boolean dual, and self-duality**: `BooleanFunction.boolAntipode`,
   `BooleanFunction.boolAntipodeEquiv`, `BooleanFunction.boolDual`, and
   `BooleanFunction.IsSelfDualBool`, together with `BooleanFunction.not_isSelfDualBool_of_isEmpty`,
   `BooleanFunction.IsSelfDualBool.two_mul_card_true`, and
   `BooleanFunction.IsSelfDualBool.card_true_eq`.
2. **Sign-vector encoding and homogeneous strict $\pm 1$ separation**: `BooleanFunction.boolSignVec`
   embeds $\iota \to \mathrm{Bool}$ into $\{-1, +1\}^\iota \subseteq \mathbb{R}^\iota$, yielding
   `BooleanFunction.isLinearThreshold_iff_exists_signVec` for `BooleanFunction.IsLinearThreshold`
   and strict $\pm 1$ separation `BooleanFunction.isSelfDualBool_and_isLinearThreshold_iff`
   for self-dual threshold functions.
3. **Signed-permutation symmetry and Chow's uniqueness theorem**: hypercube-automorphism equivalence
   `BooleanFunction.IsSignedPermEquiv` (`BooleanFunction.signedPermSetoid`) preserves self-duality
   and thresholdness, and Chow's 1961 theorem `BooleanFunction.eq_of_isLinearThreshold_of_chow_eq`
   proves that every linear threshold function is uniquely determined among all Boolean functions by
   `BooleanFunction.chowTotal` and `BooleanFunction.chowCoordWeight`.
4. **Counting bounds and benchmark witnesses**: `BooleanFunction.thresholdCount`,
   `BooleanFunction.thresholdClassCount`, `BooleanFunction.selfDualThresholdCount`, and
   `BooleanFunction.selfDualThresholdClassCount` obey $d! \, 2^d$ symmetry bounds and $(2^d +
   1)^{d + 1}$ / $(2^d + 1)^d$ Chow upper bounds, witnessed by `BooleanFunction.boolDictator`,
   `BooleanFunction.oddMajority`, and the non-threshold witness `BooleanFunction.xorTwo`.

## Main declarations

- `BooleanFunction.boolAntipode`, `BooleanFunction.boolAntipodeEquiv`, `BooleanFunction.boolDual`,
  `BooleanFunction.IsSelfDualBool`, `BooleanFunction.not_isSelfDualBool_of_isEmpty`,
  `BooleanFunction.IsSelfDualBool.two_mul_card_true`, `BooleanFunction.IsSelfDualBool.card_true_eq`.
- `BooleanFunction.boolSignVec`, `BooleanFunction.IsLinearThreshold`,
  `BooleanFunction.isLinearThreshold_iff_exists_signVec`,
  `BooleanFunction.isSelfDualBool_and_isLinearThreshold_iff`.
- `BooleanFunction.IsSignedPermEquiv`, `BooleanFunction.signedPermSetoid`,
  `BooleanFunction.IsSignedPermEquiv.isSelfDualBool_iff`,
  `BooleanFunction.IsSignedPermEquiv.isLinearThreshold_iff`, `BooleanFunction.chowTotal`,
  `BooleanFunction.chowCoordWeight`, `BooleanFunction.eq_of_isLinearThreshold_of_chow_eq`.
- `BooleanFunction.thresholdCount`, `BooleanFunction.thresholdClassCount`,
  `BooleanFunction.selfDualThresholdCount`, `BooleanFunction.selfDualThresholdClassCount`,
  `BooleanFunction.thresholdCount_le_pow`, `BooleanFunction.selfDualThresholdCount_le_pow`.
- `BooleanFunction.boolDictator`, `BooleanFunction.oddMajority`, `BooleanFunction.xorTwo`,
  `BooleanFunction.one_le_selfDualThresholdClassCount`,
  `BooleanFunction.not_isLinearThreshold_xorTwo`.

## References

* Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
  arXiv:2210.12405 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Antipode, Boolean Dual, and Self-Duality -/

section AntipodeAndDual

/-- Coordinatewise Boolean negation (antipodal map) $\alpha(x)_i := \neg x_i$. -/
def boolAntipode {ι : Type*} (x : ι → Bool) : ι → Bool := fun i ↦ !x i

/-- Definitional unfolding of `BooleanFunction.boolAntipode`. -/
lemma boolAntipode_def {ι : Type*} (x : ι → Bool) : boolAntipode x = fun i ↦ !x i := rfl

/-- Coordinate evaluation of `BooleanFunction.boolAntipode`. -/
@[simp, grind =] lemma boolAntipode_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    boolAntipode x i = !x i := rfl

/-- Applying `BooleanFunction.boolAntipode` twice returns the original configuration. -/
@[simp] lemma boolAntipode_boolAntipode {ι : Type*} (x : ι → Bool) :
    boolAntipode (boolAntipode x) = x := by ext i; simp

/-- `BooleanFunction.boolAntipode` is an involution on $\iota \to \mathrm{Bool}$. -/
lemma boolAntipode_involutive {ι : Type*} : Function.Involutive (@boolAntipode ι) :=
  boolAntipode_boolAntipode

/-- The antipodal involution on $\iota \to \mathrm{Bool}$ bundled as a self-inverse equivalence. -/
def boolAntipodeEquiv (ι : Type*) : (ι → Bool) ≃ (ι → Bool) :=
  ⟨boolAntipode, boolAntipode, boolAntipode_boolAntipode, boolAntipode_boolAntipode⟩

/-- Definitional characterization of `BooleanFunction.boolAntipodeEquiv`. -/
lemma boolAntipodeEquiv_def (ι : Type*) :
    boolAntipodeEquiv ι = ⟨boolAntipode, boolAntipode, boolAntipode_boolAntipode,
      boolAntipode_boolAntipode⟩ := rfl

/-- Forward application of `BooleanFunction.boolAntipodeEquiv`. -/
@[simp, grind =] lemma boolAntipodeEquiv_apply {ι : Type*} (x : ι → Bool) :
    boolAntipodeEquiv ι x = boolAntipode x := rfl

/-- Inverse application of `BooleanFunction.boolAntipodeEquiv`. -/
@[simp, grind =] lemma boolAntipodeEquiv_symm_apply {ι : Type*} (x : ι → Bool) :
    (boolAntipodeEquiv ι).symm x = boolAntipode x := rfl

/-- The Boolean dual $f^*(x) := \neg f(\alpha(x))$ of $f$. -/
def boolDual {ι : Type*} (f : (ι → Bool) → Bool) : (ι → Bool) → Bool := fun x ↦ !f (boolAntipode x)

/-- Definitional unfolding of `BooleanFunction.boolDual`. -/
lemma boolDual_def {ι : Type*} (f : (ι → Bool) → Bool) :
    boolDual f = fun x ↦ !f (boolAntipode x) := rfl

/-- Pointwise evaluation of `BooleanFunction.boolDual`. -/
@[simp, grind =] lemma boolDual_apply {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    boolDual f x = !f (boolAntipode x) := rfl

/-- Taking `BooleanFunction.boolDual` twice recovers $f$. -/
@[simp] lemma boolDual_boolDual {ι : Type*} (f : (ι → Bool) → Bool) :
    boolDual (boolDual f) = f := by ext x; simp

/-- A Boolean function $f$ is self-dual if $f(\alpha(x)) = \neg f(x)$ for every $x$. -/
def IsSelfDualBool {ι : Type*} (f : (ι → Bool) → Bool) : Prop := ∀ x, f (boolAntipode x) = !f x

/-- Definitional unfolding of `BooleanFunction.IsSelfDualBool`. -/
lemma isSelfDualBool_def {ι : Type*} (f : (ι → Bool) → Bool) :
    IsSelfDualBool f = ∀ x, f (boolAntipode x) = !f x := rfl

/-- Pointwise characterization of `BooleanFunction.IsSelfDualBool`. -/
@[simp, grind =] lemma isSelfDualBool_iff {ι : Type*} {f : (ι → Bool) → Bool} :
    IsSelfDualBool f ↔ ∀ x, f (boolAntipode x) = !f x := Iff.rfl

/-- A Boolean function $f$ is self-dual if and only if its Boolean dual equals $f$. -/
theorem isSelfDualBool_iff_boolDual_eq {ι : Type*} {f : (ι → Bool) → Bool} :
    IsSelfDualBool f ↔ boolDual f = f := by
  refine ⟨fun hf ↦ ?_, fun hf x ↦ ?_⟩
  · ext x; rw [boolDual_apply, hf x, Bool.not_not]
  · have hx := congr_fun hf (boolAntipode x)
    rw [boolDual_apply, boolAntipode_boolAntipode] at hx; exact hx.symm

/-- On an empty index type $\iota$, no Boolean function is self-dual. -/
theorem not_isSelfDualBool_of_isEmpty {ι : Type*} [IsEmpty ι] (f : (ι → Bool) → Bool) :
    ¬ IsSelfDualBool f := by
  intro hf; let x₀ : ι → Bool := isEmptyElim
  have hx := hf x₀; rw [Subsingleton.elim (boolAntipode x₀) x₀] at hx
  cases f x₀ <;> simp at hx

/-- For any self-dual Boolean function $f$ on a finite index type $\iota$, twice the cardinality of
its true-set equals $2^{|\iota|}$. -/
theorem IsSelfDualBool.two_mul_card_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsSelfDualBool f) :
    2 * (Finset.univ.filter fun x ↦ f x).card = 2 ^ Fintype.card ι := by
  have hbij : (Finset.univ.filter fun x ↦ ¬ f x = true).card =
      (Finset.univ.filter fun x ↦ f x = true).card := by
    refine Finset.card_bij (fun x _ ↦ boolAntipode x) ?_ (fun _ _ _ _ h ↦
      (boolAntipodeEquiv ι).injective h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hx ⊢
      rw [hf x, hx, Bool.not_false]
    · intro y hy
      refine ⟨boolAntipode y, ?_, boolAntipode_boolAntipode y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hy ⊢
      rw [hf y, hy, Bool.not_true]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι → Bool)))
    (fun x ↦ f x = true)
  have hcard : (Finset.univ : Finset (ι → Bool)).card = 2 ^ Fintype.card ι := by simp
  omega

/-- For any self-dual Boolean function $f$ on a finite nonempty index type $\iota$, its true-set
has cardinality $2^{|\iota| - 1}$. -/
theorem IsSelfDualBool.card_true_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : (ι → Bool) → Bool} (hf : IsSelfDualBool f) :
    (Finset.univ.filter fun x ↦ f x).card = 2 ^ (Fintype.card ι - 1) := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have htwo := IsSelfDualBool.two_mul_card_true hf
  omega

end AntipodeAndDual

/-! ### Sign Vectors, Linear Threshold Functions, and Homogeneous Separation -/

section SignVecAndThreshold

/-- Sign-vector encoding $\sigma(x)_i \in \{-1, +1\} \subseteq \mathbb{R}$. -/
def boolSignVec {ι : Type*} (x : ι → Bool) : ι → ℝ := fun i ↦ if x i then 1 else -1

/-- Definitional unfolding of `BooleanFunction.boolSignVec`. -/
lemma boolSignVec_def {ι : Type*} (x : ι → Bool) :
    boolSignVec x = fun i ↦ if x i then 1 else -1 := rfl

/-- Coordinate evaluation of `BooleanFunction.boolSignVec`. -/
@[simp, grind =] lemma boolSignVec_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    boolSignVec x i = if x i then 1 else -1 := rfl

/-- `BooleanFunction.boolSignVec` intertwines `BooleanFunction.boolAntipode` with negation. -/
@[simp] lemma boolSignVec_boolAntipode {ι : Type*} (x : ι → Bool) :
    boolSignVec (boolAntipode x) = -boolSignVec x := by
  ext i; simp only [boolSignVec_apply, boolAntipode_apply, Pi.neg_apply]
  by_cases hxi : x i = true <;> simp [hxi]

/-- `BooleanFunction.boolSignVec` is injective on $\iota \to \mathrm{Bool}$. -/
lemma boolSignVec_injective {ι : Type*} : Function.Injective (@boolSignVec ι) := by
  intro x y hxy; ext i
  have hi := congr_fun hxy i; simp only [boolSignVec_apply] at hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢ <;> norm_num at hi

/-- Every coordinate of `BooleanFunction.boolSignVec` equals $1$ or $-1$. -/
lemma boolSignVec_apply_eq_one_or_neg_one {ι : Type*} (x : ι → Bool) (i : ι) :
    boolSignVec x i = 1 ∨ boolSignVec x i = -1 := by
  simp only [boolSignVec_apply]; cases hxi : x i <;> simp

/-- The range of `BooleanFunction.boolSignVec` is the sign hypercube $\{-1, +1\}^\iota$. -/
theorem mem_range_boolSignVec_iff {ι : Type*} {v : ι → ℝ} :
    v ∈ Set.range (@boolSignVec ι) ↔ ∀ i, v i = 1 ∨ v i = -1 := by
  classical
  refine ⟨fun ⟨x, hx⟩ i ↦ hx ▸ boolSignVec_apply_eq_one_or_neg_one x i,
    fun hv ↦ ⟨fun i ↦ decide (v i = 1), funext fun i ↦ ?_⟩⟩
  rcases hv i with hi | hi
  · simp [hi]
  · rw [boolSignVec_apply, decide_eq_false (by linarith), hi]; simp

/-- A Boolean function on a finite index type is a linear threshold function if its true-set is cut
out by $T \le \sum_i \mu_i \mathbf{1}_{x_i}$. -/
def IsLinearThreshold {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ (μ : ι → ℝ) (T : ℝ), ∀ x, f x = true ↔ T ≤ ∑ i, μ i * (if x i then (1 : ℝ) else 0)

/-- Definitional unfolding of `BooleanFunction.IsLinearThreshold`. -/
lemma isLinearThreshold_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    IsLinearThreshold f =
      ∃ (μ : ι → ℝ) (T : ℝ), ∀ x, f x = true ↔ T ≤ ∑ i, μ i * (if x i then (1 : ℝ) else 0) := rfl

/-- Existential halfspace characterization of `BooleanFunction.IsLinearThreshold`. -/
@[simp, grind =] lemma isLinearThreshold_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool} :
    IsLinearThreshold f ↔
      ∃ (μ : ι → ℝ) (T : ℝ), ∀ x, f x = true ↔ T ≤ ∑ i, μ i * (if x i then (1 : ℝ) else 0) :=
  Iff.rfl

/-- Affine $\pm 1$ sign-vector characterization of `BooleanFunction.IsLinearThreshold`. -/
theorem isLinearThreshold_iff_exists_signVec {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool} :
    IsLinearThreshold f ↔ ∃ (w : ι → ℝ) (c : ℝ), ∀ x, f x = true ↔ c ≤ w ⬝ᵥ boolSignVec x := by
  constructor
  · rintro ⟨μ, T, hμT⟩
    refine ⟨fun i ↦ μ i / 2, T - (∑ i, μ i) / 2, fun x ↦ ?_⟩
    have hident : ∑ i, μ i * (if x i then (1 : ℝ) else 0) =
        (∑ i, μ i) / 2 + (fun i ↦ μ i / 2) ⬝ᵥ boolSignVec x := by
      simp only [dotProduct, boolSignVec_apply, div_eq_mul_inv, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hxi : x i <;> simp; ring
    rw [hμT x, hident]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rintro ⟨w, c, hwc⟩
    refine ⟨fun i ↦ 2 * w i, c + ∑ i, w i, fun x ↦ ?_⟩
    have hident : ∑ i, 2 * w i * (if x i then (1 : ℝ) else 0) =
        w ⬝ᵥ boolSignVec x + ∑ i, w i := by
      simp only [dotProduct, boolSignVec_apply]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hxi : x i <;> simp; ring
    rw [hwc x, hident]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict homogeneous $\pm 1$ separation criterion for self-dual linear threshold functions. -/
theorem isSelfDualBool_and_isLinearThreshold_iff {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} :
    IsSelfDualBool f ∧ IsLinearThreshold f ↔
      Nonempty ι ∧ ∃ w : ι → ℝ,
        (∀ x, w ⬝ᵥ boolSignVec x ≠ 0) ∧ (∀ x, f x = true ↔ 0 < w ⬝ᵥ boolSignVec x) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨hsd, hlt⟩
    have hne : Nonempty ι := by
      by_contra hempty; rw [not_nonempty_iff] at hempty; exact not_isSelfDualBool_of_isEmpty f hsd
    rcases isLinearThreshold_iff_exists_signVec.mp hlt with ⟨w, c, hwc⟩
    have hpos_of_true : ∀ x, f x = true → 0 < w ⬝ᵥ boolSignVec x := fun x hx ↦ by
      have h1 : c ≤ w ⬝ᵥ boolSignVec x := (hwc x).mp hx
      have hanti : f (boolAntipode x) = false := by
        rw [isSelfDualBool_iff.mp hsd x, hx, Bool.not_true]
      have h2 : ¬ c ≤ w ⬝ᵥ boolSignVec (boolAntipode x) := fun hc ↦
        Bool.false_ne_true (hanti.symm.trans ((hwc (boolAntipode x)).mpr hc))
      rw [boolSignVec_boolAntipode, dotProduct_neg, not_le] at h2; linarith
    have hneg_of_false : ∀ x, f x = false → w ⬝ᵥ boolSignVec x < 0 := fun x hx ↦ by
      have hanti : f (boolAntipode x) = true := by
        rw [isSelfDualBool_iff.mp hsd x, hx, Bool.not_false]
      have hpos := hpos_of_true (boolAntipode x) hanti
      rw [boolSignVec_boolAntipode, dotProduct_neg] at hpos; linarith
    refine ⟨hne, w, fun x ↦ ?_, fun x ↦ ⟨hpos_of_true x, fun hpos ↦ ?_⟩⟩
    · cases hfx : f x
      · exact ne_of_lt (hneg_of_false x hfx)
      · exact ne_of_gt (hpos_of_true x hfx)
    · cases hfx : f x
      · exfalso; linarith [hneg_of_false x hfx]
      · rfl
  · rintro ⟨_, w, hw_ne, hw_iff⟩
    refine ⟨isSelfDualBool_iff.mpr fun x ↦ ?_, isLinearThreshold_iff_exists_signVec.mpr ?_⟩
    · cases hfx : f x
      · have hle : ¬ 0 < w ⬝ᵥ boolSignVec x := fun hp ↦
          Bool.false_ne_true (hfx.symm.trans ((hw_iff x).mpr hp))
        have hlt : w ⬝ᵥ boolSignVec x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hw_ne x)
        have hanti_pos : 0 < w ⬝ᵥ boolSignVec (boolAntipode x) := by
          rw [boolSignVec_boolAntipode, dotProduct_neg]; linarith
        simp [(hw_iff (boolAntipode x)).mpr hanti_pos]
      · have hpos : 0 < w ⬝ᵥ boolSignVec x := (hw_iff x).mp hfx
        have hanti_neg : ¬ 0 < w ⬝ᵥ boolSignVec (boolAntipode x) := by
          rw [boolSignVec_boolAntipode, dotProduct_neg]; linarith
        cases hfa : f (boolAntipode x)
        · rfl
        · exfalso; exact hanti_neg ((hw_iff (boolAntipode x)).mp hfa)
    · let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x ↦ |w ⬝ᵥ boolSignVec x|
      have hc_pos : 0 < c := by
        simp only [c, Finset.lt_inf'_iff]; exact fun x _ ↦ abs_pos.mpr (hw_ne x)
      refine ⟨w, c, fun x ↦ (hw_iff x).trans ⟨fun hpos ↦ ?_, fun _ ↦ by linarith⟩⟩
      have hle : c ≤ |w ⬝ᵥ boolSignVec x| := Finset.inf'_le _ (Finset.mem_univ x)
      rwa [abs_of_pos hpos] at hle

end SignVecAndThreshold

/-! ### Signed-Permutation Equivalence and Chow's Uniqueness Theorem -/

section SignedPermAndChow

private def signedPermAct {ι : Type*} (π : Equiv.Perm ι) (flip : ι → Bool) (x : ι → Bool) :
    ι → Bool := fun i ↦ xor (x (π i)) (flip i)

private lemma signedPermAct_id {ι : Type*} (x : ι → Bool) :
    signedPermAct (Equiv.refl ι) (fun _ ↦ false) x = x := by ext i; simp [signedPermAct]

private lemma signedPermAct_comp {ι : Type*} (π₁ π₂ : Equiv.Perm ι) (flip₁ flip₂ : ι → Bool)
    (x : ι → Bool) :
    signedPermAct π₂ flip₂ (signedPermAct π₁ flip₁ x) =
      signedPermAct (π₂.trans π₁) (fun i ↦ xor (flip₁ (π₂ i)) (flip₂ i)) x := by
  ext i; simp only [signedPermAct, Equiv.trans_apply]
  cases x (π₁ (π₂ i)) <;> cases flip₁ (π₂ i) <;> cases flip₂ i <;> rfl

private lemma signedPermAct_inv_left {ι : Type*} (π : Equiv.Perm ι) (flip : ι → Bool)
    (x : ι → Bool) :
    signedPermAct π flip (signedPermAct π.symm (fun j ↦ flip (π.symm j)) x) = x := by
  ext i; simp only [signedPermAct, Equiv.symm_apply_apply]
  cases x i <;> cases flip i <;> rfl

private lemma signedPermAct_boolAntipode {ι : Type*} (π : Equiv.Perm ι) (flip : ι → Bool)
    (x : ι → Bool) :
    signedPermAct π flip (boolAntipode x) = boolAntipode (signedPermAct π flip x) := by
  ext i; simp only [signedPermAct, boolAntipode_apply]
  cases x (π i) <;> cases flip i <;> rfl

private lemma boolSignVec_signedPermAct {ι : Type*} (π : Equiv.Perm ι) (flip : ι → Bool)
    (x : ι → Bool) (i : ι) :
    boolSignVec (signedPermAct π flip x) i =
      (if flip i then (-1 : ℝ) else 1) * boolSignVec x (π i) := by
  simp only [boolSignVec_apply, signedPermAct]
  by_cases hx : x (π i) = true <;> by_cases hf : flip i = true <;> simp [hx, hf]

/-- Signed-permutation (hypercube automorphism) equivalence of Boolean functions. -/
def IsSignedPermEquiv {ι : Type*} (f g : (ι → Bool) → Bool) : Prop :=
  ∃ (π : Equiv.Perm ι) (flip : ι → Bool), ∀ x, f x = g (fun i ↦ xor (x (π i)) (flip i))

/-- Definitional unfolding of `BooleanFunction.IsSignedPermEquiv`. -/
lemma isSignedPermEquiv_def {ι : Type*} (f g : (ι → Bool) → Bool) :
    IsSignedPermEquiv f g =
      ∃ (π : Equiv.Perm ι) (flip : ι → Bool), ∀ x, f x = g (fun i ↦ xor (x (π i)) (flip i)) := rfl

/-- Existential characterization of `BooleanFunction.IsSignedPermEquiv`. -/
@[simp, grind =] lemma isSignedPermEquiv_iff {ι : Type*} {f g : (ι → Bool) → Bool} :
    IsSignedPermEquiv f g ↔
      ∃ (π : Equiv.Perm ι) (flip : ι → Bool), ∀ x, f x = g (fun i ↦ xor (x (π i)) (flip i)) :=
  Iff.rfl

/-- Reflexivity of `BooleanFunction.IsSignedPermEquiv`. -/
lemma IsSignedPermEquiv.refl {ι : Type*} (f : (ι → Bool) → Bool) : IsSignedPermEquiv f f :=
  ⟨Equiv.refl ι, fun _ ↦ false, fun x ↦ congr_arg f (signedPermAct_id x).symm⟩

/-- Symmetry of `BooleanFunction.IsSignedPermEquiv`. -/
lemma IsSignedPermEquiv.symm {ι : Type*} {f g : (ι → Bool) → Bool}
    (h : IsSignedPermEquiv f g) : IsSignedPermEquiv g f := by
  rcases h with ⟨π, flip, hfg⟩
  exact ⟨π.symm, fun j ↦ flip (π.symm j), fun y ↦
    (congr_arg g (signedPermAct_inv_left π flip y).symm).trans
      (hfg (signedPermAct π.symm (fun j ↦ flip (π.symm j)) y)).symm⟩

/-- Transitivity of `BooleanFunction.IsSignedPermEquiv`. -/
lemma IsSignedPermEquiv.trans {ι : Type*} {f g h : (ι → Bool) → Bool}
    (hfg : IsSignedPermEquiv f g) (hgh : IsSignedPermEquiv g h) : IsSignedPermEquiv f h := by
  rcases hfg with ⟨π₁, flip₁, h₁⟩; rcases hgh with ⟨π₂, flip₂, h₂⟩
  exact ⟨π₂.trans π₁, fun i ↦ xor (flip₁ (π₂ i)) (flip₂ i), fun x ↦
    (h₁ x).trans ((h₂ (signedPermAct π₁ flip₁ x)).trans
      (congr_arg h (signedPermAct_comp π₁ π₂ flip₁ flip₂ x)))⟩

/-- The `Setoid` on $(\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ generated by
`BooleanFunction.IsSignedPermEquiv`. -/
def signedPermSetoid (ι : Type*) : Setoid ((ι → Bool) → Bool) :=
  ⟨IsSignedPermEquiv, ⟨IsSignedPermEquiv.refl, IsSignedPermEquiv.symm, IsSignedPermEquiv.trans⟩⟩

/-- Definitional characterization of `BooleanFunction.signedPermSetoid`. -/
lemma signedPermSetoid_def (ι : Type*) : signedPermSetoid ι =
    ⟨IsSignedPermEquiv, ⟨IsSignedPermEquiv.refl, IsSignedPermEquiv.symm,
      IsSignedPermEquiv.trans⟩⟩ := rfl

/-- Relation unfolding for `BooleanFunction.signedPermSetoid`. -/
@[simp, grind =] lemma signedPermSetoid_r_iff {ι : Type*} {f g : (ι → Bool) → Bool} :
    (signedPermSetoid ι).r f g ↔ IsSignedPermEquiv f g := Iff.rfl

/-- `BooleanFunction.IsSelfDualBool` is invariant under `BooleanFunction.IsSignedPermEquiv`. -/
theorem IsSignedPermEquiv.isSelfDualBool_iff {ι : Type*} {f g : (ι → Bool) → Bool}
    (h : IsSignedPermEquiv f g) : IsSelfDualBool f ↔ IsSelfDualBool g := by
  suffices ∀ {u v : (ι → Bool) → Bool}, IsSignedPermEquiv u v → IsSelfDualBool v →
      IsSelfDualBool u from ⟨fun hf ↦ this h.symm hf, fun hg ↦ this h hg⟩
  intro u v ⟨π, flip, huv⟩ hv x
  have h1 : u (boolAntipode x) = v (signedPermAct π flip (boolAntipode x)) := huv (boolAntipode x)
  have h2 : u x = v (signedPermAct π flip x) := huv x
  rw [h1, h2, signedPermAct_boolAntipode, hv (signedPermAct π flip x)]

/-- `BooleanFunction.IsLinearThreshold` is invariant under `BooleanFunction.IsSignedPermEquiv`. -/
theorem IsSignedPermEquiv.isLinearThreshold_iff {ι : Type*} [Fintype ι]
    {f g : (ι → Bool) → Bool} (h : IsSignedPermEquiv f g) :
    IsLinearThreshold f ↔ IsLinearThreshold g := by
  suffices ∀ {u v : (ι → Bool) → Bool}, IsSignedPermEquiv u v → IsLinearThreshold v →
      IsLinearThreshold u from ⟨fun hf ↦ this h.symm hf, fun hg ↦ this h hg⟩
  intro u v ⟨π, flip, huv⟩ hv
  rcases isLinearThreshold_iff_exists_signVec.mp hv with ⟨w, c, hwc⟩
  rw [isLinearThreshold_iff_exists_signVec]
  refine ⟨fun j ↦ (if flip (π.symm j) then (-1 : ℝ) else 1) * w (π.symm j), c, fun x ↦ ?_⟩
  have hx : u x = v (signedPermAct π flip x) := huv x
  rw [hx, hwc (signedPermAct π flip x)]
  have hdot : w ⬝ᵥ boolSignVec (signedPermAct π flip x) =
      (fun j ↦ (if flip (π.symm j) then (-1 : ℝ) else 1) * w (π.symm j)) ⬝ᵥ boolSignVec x := by
    simp only [dotProduct, boolSignVec_signedPermAct]
    refine (Equiv.sum_comp π fun j ↦
      (if flip (π.symm j) then (-1 : ℝ) else 1) * w (π.symm j) * boolSignVec x j).symm.trans ?_
      |>.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply, boolSignVec_apply]
    cases hx' : x (π i) <;> cases hf' : flip i <;> simp
  rw [hdot]

/-- Total Chow parameter $C_{\mathrm{tot}}(f) := |\{x \mid f(x) = \mathrm{true}\}|$ of $f$. -/
def chowTotal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) : ℕ :=
  (Finset.univ.filter fun x ↦ f x).card

/-- Definitional unfolding of `BooleanFunction.chowTotal`. -/
lemma chowTotal_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    chowTotal f = (Finset.univ.filter fun x ↦ f x).card := rfl

/-- `BooleanFunction.chowTotal` is at most $2^{|\iota|}$. -/
lemma chowTotal_le_two_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    chowTotal f ≤ 2 ^ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Coordinate Chow parameter $C_i(f) := |\{x \mid f(x) = \mathrm{true} \wedge
x_i = \mathrm{true}\}|$. -/
def chowCoordWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) (i : ι) : ℕ :=
  (Finset.univ.filter fun x ↦ f x && x i).card

/-- Definitional unfolding of `BooleanFunction.chowCoordWeight`. -/
lemma chowCoordWeight_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (i : ι) : chowCoordWeight f i = (Finset.univ.filter fun x ↦ f x && x i).card := rfl

/-- Each coordinate Chow weight is bounded above by `BooleanFunction.chowTotal`. -/
lemma chowCoordWeight_le_chowTotal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (i : ι) : chowCoordWeight f i ≤ chowTotal f := by
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hx ⊢
  exact hx.1

/-- Chow's uniqueness theorem (Chow, 1961): a linear threshold Boolean function $f$ on a finite
index type $\iota$ is uniquely determined among all Boolean functions $g$ by its Chow weights. -/
theorem eq_of_isLinearThreshold_of_chow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → Bool} (hf : IsLinearThreshold f) (htot : chowTotal f = chowTotal g)
    (hcoord : ∀ i, chowCoordWeight f i = chowCoordWeight g i) : f = g := by
  rcases hf with ⟨μ, T, hμT⟩
  let φ : (ι → Bool) → ℝ := fun x ↦ (∑ i, μ i * (if x i then (1 : ℝ) else 0)) - T
  let ind : ((ι → Bool) → Bool) → (ι → Bool) → ℝ := fun h x ↦ if h x then 1 else 0
  have hind_sum : ∀ h : (ι → Bool) → Bool, ∑ x, ind h x = (chowTotal h : ℝ) := fun h ↦ by
    simp [ind, chowTotal]
  have hind_coord : ∀ (h : (ι → Bool) → Bool) (i : ι),
      ∑ x, ind h x * (if x i then (1 : ℝ) else 0) = (chowCoordWeight h i : ℝ) := by
    intro h i
    have hmul : ∀ x : ι → Bool,
        ind h x * (if x i then (1 : ℝ) else 0) = if (h x && x i) then 1 else 0 := fun x ↦ by
      dsimp only [ind]; cases h x <;> cases x i <;> simp
    simp [hmul, chowCoordWeight]
  have hexpand : ∀ h : (ι → Bool) → Bool,
      ∑ x, ind h x * φ x = (∑ i, μ i * (chowCoordWeight h i : ℝ)) - T * (chowTotal h : ℝ) := by
    intro h
    calc ∑ x, ind h x * φ x
        = (∑ x, ind h x * ∑ i, μ i * (if x i then (1 : ℝ) else 0)) - ∑ x, ind h x * T := by
          simp only [φ, mul_sub, Finset.sum_sub_distrib]
      _ = (∑ i, μ i * ∑ x, ind h x * (if x i then (1 : ℝ) else 0)) - T * ∑ x, ind h x := by
          congr 1
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      _ = (∑ i, μ i * (chowCoordWeight h i : ℝ)) - T * (chowTotal h : ℝ) := by
          simp_rw [hind_coord, hind_sum]
  have hsum_zero : ∑ x, (ind f x - ind g x) * φ x = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hexpand, htot, hcoord, sub_self]
  have hneg_φ : ∀ x, f x = false → φ x < 0 := fun x hfx ↦ by
    simp only [φ, sub_neg]; by_contra hge
    exact Bool.false_ne_true (hfx.symm.trans ((hμT x).mpr (not_lt.mp hge)))
  have hterm_nonneg : ∀ x : ι → Bool, 0 ≤ (ind f x - ind g x) * φ x := by
    intro x; dsimp only [ind]
    cases hfx : f x <;> cases hgx : g x
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul, neg_nonneg]
      exact le_of_lt (hneg_φ x hfx)
    · simp only [↓reduceIte, Bool.false_eq_true, sub_zero, one_mul]
      exact sub_nonneg.mpr ((hμT x).mp hfx)
    · simp
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nonneg x).mp hsum_zero
  have hsub : (Finset.univ.filter fun x ↦ g x) ⊆ (Finset.univ.filter fun x ↦ f x) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    cases hfx : f x
    · exfalso
      have hz := hall_zero x (Finset.mem_univ x); dsimp only [ind] at hz
      simp only [hfx, hx, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul, neg_eq_zero] at hz
      exact (ne_of_lt (hneg_φ x hfx)) hz
    · rfl
  have heq_set : (Finset.univ.filter fun x ↦ g x) = (Finset.univ.filter fun x ↦ f x) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← chowTotal_def, ← chowTotal_def, htot])
  ext x
  have hmem := Finset.ext_iff.mp heq_set x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact Bool.eq_iff_iff.mpr hmem.symm

end SignedPermAndChow

/-! ### Counting Functions, Upper Bounds, and Benchmark Witnesses -/

section CountingAndWitnesses

/-- Number $T(d)$ of linear threshold Boolean functions on $\mathrm{Fin}\,d \to \mathrm{Bool}$. -/
noncomputable def thresholdCount (d : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦ IsLinearThreshold f).card

/-- Definitional unfolding of `BooleanFunction.thresholdCount`. -/
lemma thresholdCount_def (d : ℕ) : thresholdCount d = by
    classical exact (Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦
      IsLinearThreshold f).card := rfl

/-- Number $T_{\pm}(d)$ of signed-permutation classes of linear threshold functions. -/
noncomputable def thresholdClassCount (d : ℕ) : ℕ := by
  classical exact ((Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦ IsLinearThreshold f).image
    (Quotient.mk (signedPermSetoid (Fin d)))).card

/-- Definitional unfolding of `BooleanFunction.thresholdClassCount`. -/
lemma thresholdClassCount_def (d : ℕ) : thresholdClassCount d = by
    classical exact ((Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦ IsLinearThreshold f).image
      (Quotient.mk (signedPermSetoid (Fin d)))).card := rfl

/-- Number $M(d)$ of self-dual linear threshold Boolean functions on
$\mathrm{Fin}\,d \to \mathrm{Bool}$. -/
noncomputable def selfDualThresholdCount (d : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦
    IsSelfDualBool f ∧ IsLinearThreshold f).card

/-- Definitional unfolding of `BooleanFunction.selfDualThresholdCount`. -/
lemma selfDualThresholdCount_def (d : ℕ) : selfDualThresholdCount d = by
    classical exact (Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦
      IsSelfDualBool f ∧ IsLinearThreshold f).card := rfl

/-- Number $M_{\pm}(d)$ of signed-permutation classes of self-dual linear threshold functions. -/
noncomputable def selfDualThresholdClassCount (d : ℕ) : ℕ := by
  classical exact ((Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦
    IsSelfDualBool f ∧ IsLinearThreshold f).image
    (Quotient.mk (signedPermSetoid (Fin d)))).card

/-- Definitional unfolding of `BooleanFunction.selfDualThresholdClassCount`. -/
lemma selfDualThresholdClassCount_def (d : ℕ) : selfDualThresholdClassCount d = by
    classical exact ((Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦
      IsSelfDualBool f ∧ IsLinearThreshold f).image
      (Quotient.mk (signedPermSetoid (Fin d)))).card := rfl

/-- Filtered hypercube cardinality formula for `BooleanFunction.thresholdCount`. -/
lemma thresholdCount_eq_card_filter (d : ℕ)
    [DecidablePred fun f : (Fin d → Bool) → Bool ↦ IsLinearThreshold f] :
    thresholdCount d =
      (Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦ IsLinearThreshold f).card := by
  unfold thresholdCount; congr 2

/-- Filtered hypercube cardinality formula for `BooleanFunction.selfDualThresholdCount`. -/
lemma selfDualThresholdCount_eq_card_filter (d : ℕ)
    [DecidablePred fun f : (Fin d → Bool) → Bool ↦ IsSelfDualBool f ∧ IsLinearThreshold f] :
    selfDualThresholdCount d =
      (Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦
        IsSelfDualBool f ∧ IsLinearThreshold f).card := by
  unfold selfDualThresholdCount; congr 2

/-- Lower-bound interface for `BooleanFunction.thresholdCount` from any finite family. -/
lemma card_le_thresholdCount {d : ℕ} {S : Finset ((Fin d → Bool) → Bool)}
    (hS : ∀ f ∈ S, IsLinearThreshold f) : S.card ≤ thresholdCount d := by
  classical
  rw [thresholdCount_eq_card_filter]
  exact Finset.card_le_card fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ f, hS f hf⟩

/-- Lower-bound interface for `BooleanFunction.selfDualThresholdCount` from any finite family. -/
lemma card_le_selfDualThresholdCount {d : ℕ} {S : Finset ((Fin d → Bool) → Bool)}
    (hS : ∀ f ∈ S, IsSelfDualBool f ∧ IsLinearThreshold f) :
    S.card ≤ selfDualThresholdCount d := by
  classical
  rw [selfDualThresholdCount_eq_card_filter]
  exact Finset.card_le_card fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ f, hS f hf⟩

/-- The number of self-dual threshold symmetry classes is at most $M(d)$. -/
theorem selfDualThresholdClassCount_le_selfDualThresholdCount (d : ℕ) :
    selfDualThresholdClassCount d ≤ selfDualThresholdCount d := by
  classical
  exact Finset.card_image_le

/-- The number of threshold symmetry classes is at most $T(d)$. -/
theorem thresholdClassCount_le_thresholdCount (d : ℕ) :
    thresholdClassCount d ≤ thresholdCount d := by
  classical
  exact Finset.card_image_le

private lemma card_le_mul_card_image_signedPerm (d : ℕ)
    [DecidableEq (Quotient (signedPermSetoid (Fin d)))]
    (S : Finset ((Fin d → Bool) → Bool)) :
    S.card ≤ d.factorial * 2 ^ d *
      (S.image (Quotient.mk (signedPermSetoid (Fin d)))).card := by
  classical
  let qmk : ((Fin d → Bool) → Bool) → Quotient (signedPermSetoid (Fin d)) :=
    Quotient.mk (signedPermSetoid (Fin d))
  have hfiber : ∀ q ∈ S.image qmk,
      (S.filter fun f ↦ qmk f = q).card ≤ d.factorial * 2 ^ d := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨f₀, _, rfl⟩
    let G := Equiv.Perm (Fin d) × (Fin d → Bool)
    let orb : Finset ((Fin d → Bool) → Bool) :=
      (Finset.univ : Finset G).image fun p x ↦ f₀ (signedPermAct p.1 p.2 x)
    have hsub : (S.filter fun f ↦ qmk f = qmk f₀) ⊆ orb := by
      intro f hf
      rcases Quotient.exact (Finset.mem_filter.mp hf).2 with ⟨π, flip, hff₀⟩
      exact Finset.mem_image.mpr ⟨(π, flip), Finset.mem_univ _, funext fun x ↦ (hff₀ x).symm⟩
    calc (S.filter fun f ↦ qmk f = qmk f₀).card
        ≤ orb.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset G).card := Finset.card_image_le
      _ = d.factorial * 2 ^ d := by simp [G, Fintype.card_perm]
  rw [Finset.card_eq_sum_card_image qmk S]
  calc ∑ q ∈ S.image qmk, (S.filter fun f ↦ qmk f = q).card
      ≤ ∑ _q ∈ S.image qmk, (d.factorial * 2 ^ d) := Finset.sum_le_sum hfiber
    _ = d.factorial * 2 ^ d * (S.image qmk).card := by simp [mul_comm]

/-- Each signed-permutation class has size at most $d! \, 2^d$, so
$M(d) \le d! \, 2^d \, M_{\pm}(d)$. -/
theorem selfDualThresholdCount_le_mul_classCount (d : ℕ) :
    selfDualThresholdCount d ≤ d.factorial * 2 ^ d * selfDualThresholdClassCount d := by
  classical
  unfold selfDualThresholdCount selfDualThresholdClassCount
  convert card_le_mul_card_image_signedPerm d _

/-- Each signed-permutation class has size at most $d! \, 2^d$, so
$T(d) \le d! \, 2^d \, T_{\pm}(d)$. -/
theorem thresholdCount_le_mul_classCount (d : ℕ) :
    thresholdCount d ≤ d.factorial * 2 ^ d * thresholdClassCount d := by
  classical
  unfold thresholdCount thresholdClassCount
  convert card_le_mul_card_image_signedPerm d _

/-- Every self-dual linear threshold function is linear threshold, so $M(d) \le T(d)$. -/
theorem selfDualThresholdCount_le_thresholdCount (d : ℕ) :
    selfDualThresholdCount d ≤ thresholdCount d := by
  classical
  rw [selfDualThresholdCount_eq_card_filter, thresholdCount_eq_card_filter]
  exact Finset.card_le_card fun f hf ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2.2⟩

/-- Chow upper bound on linear threshold functions: $T(d) \le (2^d + 1)^{d + 1}$. -/
theorem thresholdCount_le_pow (d : ℕ) : thresholdCount d ≤ (2 ^ d + 1) ^ (d + 1) := by
  classical
  rw [thresholdCount_eq_card_filter]
  let S := Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦ IsLinearThreshold f
  let chowMap : ((Fin d → Bool) → Bool) → Fin (d + 1) → Fin (2 ^ d + 1) := fun f ↦
    Fin.cases ⟨chowTotal f, Nat.lt_succ_of_le (by simpa using chowTotal_le_two_pow f)⟩
      (fun i ↦ ⟨chowCoordWeight f i, Nat.lt_succ_of_le
        ((chowCoordWeight_le_chowTotal f i).trans (by simpa using chowTotal_le_two_pow f))⟩)
  have hinj : Set.InjOn chowMap (S : Set ((Fin d → Bool) → Bool)) := fun f hf g _ hfg ↦
    eq_of_isLinearThreshold_of_chow_eq (Finset.mem_filter.mp hf).2
      (by simpa [chowMap] using congr_arg Fin.val (congr_fun hfg 0))
      (fun i ↦ by simpa [chowMap] using congr_arg Fin.val (congr_fun hfg i.succ))
  calc S.card
      = (S.image chowMap).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (d + 1) → Fin (2 ^ d + 1))).card := Finset.card_le_univ _
    _ = (2 ^ d + 1) ^ (d + 1) := by simp

/-- Chow upper bound on self-dual linear threshold functions: $M(d) \le (2^d + 1)^d$. -/
theorem selfDualThresholdCount_le_pow (d : ℕ) : selfDualThresholdCount d ≤ (2 ^ d + 1) ^ d := by
  classical
  rw [selfDualThresholdCount_eq_card_filter]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Finset.filter_eq_empty_iff.mpr fun f _ hf ↦ not_isSelfDualBool_of_isEmpty f hf.1]; simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let S := Finset.univ.filter fun f : (Fin d → Bool) → Bool ↦
      IsSelfDualBool f ∧ IsLinearThreshold f
    let coordMap : ((Fin d → Bool) → Bool) → Fin d → Fin (2 ^ d + 1) := fun f i ↦
      ⟨chowCoordWeight f i, Nat.lt_succ_of_le
        ((chowCoordWeight_le_chowTotal f i).trans (by simpa using chowTotal_le_two_pow f))⟩
    have hinj : Set.InjOn coordMap (S : Set ((Fin d → Bool) → Bool)) := by
      intro f hf g hg hfg
      have hfS := (Finset.mem_filter.mp hf).2; have hgS := (Finset.mem_filter.mp hg).2
      have htot : chowTotal f = chowTotal g := by
        rw [chowTotal_def, chowTotal_def, IsSelfDualBool.card_true_eq hfS.1,
          IsSelfDualBool.card_true_eq hgS.1]
      exact eq_of_isLinearThreshold_of_chow_eq hfS.2 htot
        (fun i ↦ congr_arg Fin.val (congr_fun hfg i))
    calc S.card
        = (S.image coordMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin d → Fin (2 ^ d + 1))).card := Finset.card_le_univ _
      _ = (2 ^ d + 1) ^ d := by simp

/-- Dictatorship Boolean function $D_i(x) := x_i$ at coordinate $i \in \iota$. -/
def boolDictator {ι : Type*} (i : ι) : (ι → Bool) → Bool := fun x ↦ x i

/-- Definitional unfolding of `BooleanFunction.boolDictator`. -/
lemma boolDictator_def {ι : Type*} (i : ι) : boolDictator i = fun x ↦ x i := rfl

/-- Evaluation of `BooleanFunction.boolDictator`. -/
@[simp, grind =] lemma boolDictator_apply {ι : Type*} (i : ι) (x : ι → Bool) :
    boolDictator i x = x i := rfl

/-- Every dictatorship `BooleanFunction.boolDictator` is self-dual. -/
theorem isSelfDualBool_boolDictator {ι : Type*} (i : ι) : IsSelfDualBool (boolDictator i) :=
  fun _ ↦ rfl

/-- On a finite index type $\iota$, every dictatorship is a linear threshold function. -/
theorem isLinearThreshold_boolDictator {ι : Type*} [Fintype ι] (i : ι) :
    IsLinearThreshold (boolDictator i) := by
  classical
  refine ⟨fun j ↦ if j = i then 1 else 0, 1, fun x ↦ ?_⟩
  have hsum : ∑ j, (if j = i then (1 : ℝ) else 0) * (if x j then (1 : ℝ) else 0) =
      if x i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, boolDictator_apply]; cases x i <;> simp

/-- For $d \ge 1$, there is at least one class of self-dual linear threshold functions. -/
theorem one_le_selfDualThresholdClassCount {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ selfDualThresholdClassCount d := by
  classical
  unfold selfDualThresholdClassCount
  let i₀ : Fin d := ⟨0, hd⟩
  exact Finset.card_pos.mpr ⟨Quotient.mk (signedPermSetoid (Fin d)) (boolDictator i₀),
    Finset.mem_image.mpr ⟨boolDictator i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isSelfDualBool_boolDictator i₀, isLinearThreshold_boolDictator i₀⟩, rfl⟩⟩

/-- Odd-arity majority function $\mathrm{Maj}_{2k+1}(x)$ on $\mathrm{Fin}(2k + 1) \to
\mathrm{Bool}$. -/
def oddMajority (k : ℕ) : (Fin (2 * k + 1) → Bool) → Bool :=
  fun x ↦ decide (k + 1 ≤ (Finset.univ.filter fun i ↦ x i).card)

/-- Definitional unfolding of `BooleanFunction.oddMajority`. -/
lemma oddMajority_def (k : ℕ) :
    oddMajority k = fun x ↦ decide (k + 1 ≤ (Finset.univ.filter fun i ↦ x i).card) := rfl

/-- Evaluation of `BooleanFunction.oddMajority`. -/
@[simp, grind =] lemma oddMajority_apply (k : ℕ) (x : Fin (2 * k + 1) → Bool) :
    oddMajority k x = decide (k + 1 ≤ (Finset.univ.filter fun i ↦ x i).card) := rfl

/-- `BooleanFunction.oddMajority` is self-dual for every $k \in \mathbb{N}$. -/
theorem isSelfDualBool_oddMajority (k : ℕ) : IsSelfDualBool (oddMajority k) := by
  intro x
  have hnot : (Finset.univ.filter fun i ↦ boolAntipode x i = true) =
      (Finset.univ.filter fun i ↦ ¬ x i = true) := by ext i; simp
  have hsum : (Finset.univ.filter fun i ↦ x i = true).card +
      (Finset.univ.filter fun i ↦ boolAntipode x i = true).card = 2 * k + 1 := by
    rw [hnot, Finset.card_filter_add_card_filter_not]; simp
  rw [oddMajority_apply, oddMajority_apply]
  by_cases hk : k + 1 ≤ (Finset.univ.filter fun i ↦ x i = true).card
  · have hlt : ¬ k + 1 ≤ (Finset.univ.filter fun i ↦ boolAntipode x i = true).card := by omega
    rw [decide_eq_true hk, decide_eq_false hlt]; rfl
  · have hge : k + 1 ≤ (Finset.univ.filter fun i ↦ boolAntipode x i = true).card := by omega
    rw [decide_eq_false hk, decide_eq_true hge]; rfl

/-- `BooleanFunction.oddMajority` is a linear threshold function for every $k \in \mathbb{N}$. -/
theorem isLinearThreshold_oddMajority (k : ℕ) : IsLinearThreshold (oddMajority k) := by
  refine ⟨fun _ ↦ 1, (k + 1 : ℝ), fun x ↦ ?_⟩
  have hsum : ∑ i : Fin (2 * k + 1), (1 : ℝ) * (if x i then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i ↦ x i).card : ℝ) := by simp
  rw [hsum, oddMajority_apply, decide_eq_true_eq]; exact_mod_cast Iff.rfl

/-- Two-variable exclusive-or function $\mathrm{XOR}_2(x) := x_0 \oplus x_1$. -/
def xorTwo : (Fin 2 → Bool) → Bool := fun x ↦ xor (x 0) (x 1)

/-- Definitional unfolding of `BooleanFunction.xorTwo`. -/
lemma xorTwo_def : xorTwo = fun x ↦ xor (x 0) (x 1) := rfl

/-- Evaluation of `BooleanFunction.xorTwo`. -/
@[simp, grind =] lemma xorTwo_apply (x : Fin 2 → Bool) : xorTwo x = xor (x 0) (x 1) := rfl

/-- The two-variable exclusive-or `BooleanFunction.xorTwo` is not a linear threshold function. -/
theorem not_isLinearThreshold_xorTwo : ¬ IsLinearThreshold xorTwo := by
  rintro ⟨μ, T, hμT⟩
  let pair (b₀ b₁ : Bool) : Fin 2 → Bool := fun i ↦ if i = 0 then b₀ else b₁
  have eval2 : ∀ b₀ b₁ : Bool,
      (∑ i : Fin 2, μ i * (if pair b₀ b₁ i then (1 : ℝ) else 0)) =
        μ 0 * (if b₀ then 1 else 0) + μ 1 * (if b₁ then 1 else 0) := by
    intro b₀ b₁; rw [Fin.sum_univ_two]; simp [pair]
  have h00 := hμT (pair false false); rw [eval2] at h00; simp [xorTwo, pair] at h00
  have h11 := hμT (pair true true); rw [eval2] at h11; simp [xorTwo, pair] at h11
  have h10 := hμT (pair true false); rw [eval2] at h10; simp [xorTwo, pair] at h10
  have h01 := hμT (pair false true); rw [eval2] at h01; simp [xorTwo, pair] at h01
  linarith

end CountingAndWitnesses

end BooleanFunction
