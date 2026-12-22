/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.MeasureTheory.Integral.HomogeneousMoments
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Wick–Isserlis Moments and Canonical Pairing Arrays

This module formalizes canonical $1 \times 2m$ pairing arrays $\mathcal{P}_2(2m)$, the Kronecker
pairing sum $\Delta(\gamma)$ of an index tuple $\gamma : \mathrm{Fin}\,(2m) \to \mathrm{Fin}\,n$,
the spherical Wick moment constant $c_{n, m}$, the Othmani two-step recursion and $S^3$ closed
form for $c_{n, m}$, and the real spherical Wick–Isserlis polynomial moment formula on the unit
sphere $S^{n-1} \subset \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) against Mathlib's unnormalized
polar surface measure `volume.toSphere`.

## Main declarations

- `MeasureTheory.IsCanonicalPairingArray`, `MeasureTheory.isCanonicalPairingArray_def`,
  `MeasureTheory.isCanonicalPairingArray_iff`,
  `MeasureTheory.instDecidablePredIsCanonicalPairingArray`,
  `MeasureTheory.IsCanonicalPairingArray.surjective_entry`,
  `MeasureTheory.IsCanonicalPairingArray.bijective_entry`,
  `MeasureTheory.IsCanonicalPairingArray.injective_entry`,
  `MeasureTheory.IsCanonicalPairingArray.fst_lt_snd`,
  `MeasureTheory.IsCanonicalPairingArray.fst_ne_snd`,
  `MeasureTheory.IsCanonicalPairingArray.strictMono_fst`,
  `MeasureTheory.IsCanonicalPairingArray.fst_injective`,
  `MeasureTheory.IsCanonicalPairingArray.snd_injective`,
  `MeasureTheory.IsCanonicalPairingArray.fst_ne_snd_of_all`,
  `MeasureTheory.IsCanonicalPairingArray.fst_zero_eq_zero`,
  `MeasureTheory.isCanonicalPairingArray_zero`, `MeasureTheory.exists_isCanonicalPairingArray`,
  `MeasureTheory.exists_not_isCanonicalPairingArray`: canonical pairing arrays, partition
  bijectivity, initial anchor $a_1 = 0$, and positive/negative witnesses.
- `MeasureTheory.canonicalPairingArrays`, `MeasureTheory.canonicalPairingArrays_def`,
  `MeasureTheory.mem_canonicalPairingArrays`, `MeasureTheory.canonicalPairingArrays_nonempty`,
  `MeasureTheory.kroneckerPairingSum`, `MeasureTheory.kroneckerPairingSum_def`,
  `MeasureTheory.kroneckerPairingSum_zero`, `MeasureTheory.kroneckerPairingSum_const`:
  $\mathcal{P}_2(2m)$ and the Kronecker pairing sum $\Delta(\gamma)$.
- `MeasureTheory.sphereWickConst`, `MeasureTheory.sphereWickConst_def`,
  `MeasureTheory.sphereWickConst_pos`, `MeasureTheory.sphereWickConst_ne_zero`,
  `MeasureTheory.sphereWickConst_zero_zero`: the spherical Wick moment constant $c_{n, m}$.
- `MeasureTheory.card_canonicalPairingArrays`, `MeasureTheory.card_canonicalPairingArrays_succ`,
  `MeasureTheory.card_canonicalPairingArrays_zero`,
  `MeasureTheory.card_canonicalPairingArrays_one`,
  `MeasureTheory.kroneckerPairingSum_eq_zero_of_odd`,
  `MeasureTheory.kroneckerPairingSum_eq_prod_doubleFactorial`: double-factorial cardinality
  $|\mathcal{P}_2(2m)| = (2m - 1)!!$ and fiber-multiplicity evaluation of $\Delta(\gamma)$.
- `MeasureTheory.sphereWickConst_succ`, `MeasureTheory.sphereWickConst_eq_div_pred`,
  `MeasureTheory.sphereWickConst_four`, `MeasureTheory.sphereWickConst_four_zero`,
  `MeasureTheory.sphereWickConst_four_one`: Othmani recursion and $S^3$ closed forms.
- `MeasureTheory.integral_toSphere_prod_coord_eq_zero_of_odd`,
  `MeasureTheory.integral_toSphere_prod_coord_eq_sphereWickConst_mul`: odd-degree vanishing and
  even-degree real spherical Wick–Isserlis moment identity on $S^{n-1} \subset \mathbb{R}^n$.
- `MeasureTheory.card_canonicalPairingArrays_two`, `MeasureTheory.sphereWickConst_four_two`,
  `MeasureTheory.integral_toSphere_four_coord_zero_pow_four`,
  `MeasureTheory.integral_toSphere_four_coord_zero_sq_mul_coord_one_sq`: quartic Wick moment
  witnesses on $S^3 \subset \mathbb{R}^4$.

## References

* Arkadiusz Bochniak, *Towards modified bimetric theories within non-product spectral geometry*,
  arXiv:2202.03765 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace MeasureTheory

/-! ### Canonical pairing arrays, Kronecker pairing sums, and spherical Wick constants -/

section Definitions

/-- A canonical pairing array of semi-length $m$ (or $1 \times 2m$ pairing array) is a tuple
$T : \mathrm{Fin}\,m \to \mathrm{Fin}\,(2m) \times \mathrm{Fin}\,(2m)$ whose entries partition
$\mathrm{Fin}\,(2m)$ and satisfy $a_j < b_j$ for every $j$ together with strict monotonicity of
$j \mapsto a_j$. -/
def IsCanonicalPairingArray {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m)) : Prop :=
  Function.Surjective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1) ∧
    (∀ j : Fin m, (T j).1 < (T j).2) ∧
    StrictMono (fun j : Fin m ↦ (T j).1)

/-- Definitional unfolding of `IsCanonicalPairingArray`. -/
theorem isCanonicalPairingArray_def {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m)) :
    IsCanonicalPairingArray T =
      (Function.Surjective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1) ∧
        (∀ j : Fin m, (T j).1 < (T j).2) ∧
        StrictMono (fun j : Fin m ↦ (T j).1)) := rfl

@[simp, grind =]
theorem isCanonicalPairingArray_iff {m : ℕ} {T : Fin m → Fin (2 * m) × Fin (2 * m)} :
    IsCanonicalPairingArray T ↔
      Function.Surjective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1) ∧
        (∀ j : Fin m, (T j).1 < (T j).2) ∧
        StrictMono (fun j : Fin m ↦ (T j).1) := Iff.rfl

/-- Computable decidability instance for `IsCanonicalPairingArray`. -/
instance instDecidablePredIsCanonicalPairingArray {m : ℕ} :
    DecidablePred (IsCanonicalPairingArray (m := m)) := fun T ↦
  decidable_of_iff
    (Function.Surjective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1) ∧
      (∀ j : Fin m, (T j).1 < (T j).2) ∧
      (∀ i j : Fin m, i < j → (T i).1 < (T j).1))
    (by
      rw [isCanonicalPairingArray_iff]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ Iff.rfl)

/-- The entry enumeration of a canonical pairing array is surjective onto `Fin (2 * m)`. -/
theorem IsCanonicalPairingArray.surjective_entry {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    Function.Surjective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1) := hT.1

/-- Because `Fintype.card (Fin m × Bool) = 2 * m`, the entry enumeration of a canonical pairing
array is bijective onto `Fin (2 * m)`. -/
theorem IsCanonicalPairingArray.bijective_entry {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    Function.Bijective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨hT.surjective_entry, by simp [Nat.mul_comm]⟩

/-- The entry enumeration of a canonical pairing array is injective. -/
theorem IsCanonicalPairingArray.injective_entry {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    Function.Injective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1) :=
  hT.bijective_entry.injective

/-- Every pair in a canonical pairing array satisfies `(T j).1 < (T j).2`. -/
theorem IsCanonicalPairingArray.fst_lt_snd {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) (j : Fin m) :
    (T j).1 < (T j).2 := hT.2.1 j

/-- Every pair in a canonical pairing array has distinct endpoints `(T j).1 ≠ (T j).2`. -/
theorem IsCanonicalPairingArray.fst_ne_snd {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) (j : Fin m) :
    (T j).1 ≠ (T j).2 := (hT.fst_lt_snd j).ne

/-- Left endpoints of a canonical pairing array are strictly increasing. -/
theorem IsCanonicalPairingArray.strictMono_fst {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    StrictMono (fun j : Fin m ↦ (T j).1) := hT.2.2

/-- Left endpoints of a canonical pairing array are pairwise distinct. -/
theorem IsCanonicalPairingArray.fst_injective {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    Function.Injective (fun j : Fin m ↦ (T j).1) := hT.strictMono_fst.injective

/-- Right endpoints of a canonical pairing array are pairwise distinct. -/
theorem IsCanonicalPairingArray.snd_injective {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    Function.Injective (fun j : Fin m ↦ (T j).2) := fun i j hij ↦
  congrArg Prod.fst (hT.injective_entry (a₁ := (i, true)) (a₂ := (j, true)) hij)

/-- No left endpoint of a canonical pairing array coincides with any right endpoint. -/
theorem IsCanonicalPairingArray.fst_ne_snd_of_all {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) (i j : Fin m) :
    (T i).1 ≠ (T j).2 := fun hij ↦
  Bool.false_ne_true
    (congrArg Prod.snd (hT.injective_entry (a₁ := (i, false)) (a₂ := (j, true)) hij))

/-- For $m \ge 1$, the first left endpoint of any canonical pairing array is $0$. -/
theorem IsCanonicalPairingArray.fst_zero_eq_zero {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) (hm : 0 < m) :
    (T ⟨0, hm⟩).1 = ⟨0, by omega⟩ := by
  obtain ⟨⟨j, b⟩, hjb⟩ := hT.surjective_entry ⟨0, by omega⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hjb
    rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
    · exact (Fin.ext hj0.symm : j = ⟨0, hm⟩) ▸ hjb
    · have h0lt : (T ⟨0, hm⟩).1 < (T j).1 := hT.strictMono_fst (hjpos : (⟨0, hm⟩ : Fin m) < j)
      rw [hjb] at h0lt; exact absurd h0lt (Nat.not_lt_zero _)
  · simp only [↓reduceIte] at hjb
    have hlt := hT.fst_lt_snd j
    rw [hjb] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- At $m = 0$, the unique empty tuple is a canonical pairing array. -/
theorem isCanonicalPairingArray_zero (T : Fin 0 → Fin (2 * 0) × Fin (2 * 0)) :
    IsCanonicalPairingArray T :=
  ⟨fun y ↦ Fin.elim0 y, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩

/-- Non-vacuity witness: for every $m \in \mathbb{N}$, the adjacent pairing
$j \mapsto (2j, 2j + 1)$ is a canonical pairing array. -/
theorem exists_isCanonicalPairingArray (m : ℕ) :
    ∃ T : Fin m → Fin (2 * m) × Fin (2 * m), IsCanonicalPairingArray T := by
  refine ⟨fun j ↦ (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩), ?_,
    fun j ↦ Nat.lt_succ_self (2 * j.val), fun i j (hij : i.val < j.val) ↦ ?_⟩
  · intro y
    refine ⟨(⟨y.val / 2, by omega⟩, decide (y.val % 2 = 1)), ?_⟩
    by_cases hy : y.val % 2 = 1
    · simp only [hy, decide_true, ↓reduceIte]; apply Fin.ext; dsimp; omega
    · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]; apply Fin.ext; dsimp; omega
  · change 2 * i.val < 2 * j.val; omega

/-- Negative non-tautology witness: for every $m \ge 1$, the constant zero tuple fails
`IsCanonicalPairingArray`. -/
theorem exists_not_isCanonicalPairingArray {m : ℕ} (hm : 0 < m) :
    ∃ T : Fin m → Fin (2 * m) × Fin (2 * m), ¬ IsCanonicalPairingArray T :=
  ⟨fun _ ↦ (⟨0, by omega⟩, ⟨0, by omega⟩), fun hT ↦ hT.fst_ne_snd ⟨0, hm⟩ rfl⟩

/-- The finite set $\mathcal{P}_2(2m)$ of canonical pairing arrays of semi-length $m$. -/
def canonicalPairingArrays (m : ℕ) : Finset (Fin m → Fin (2 * m) × Fin (2 * m)) :=
  Finset.univ.filter IsCanonicalPairingArray

/-- Definitional unfolding of `canonicalPairingArrays`. -/
theorem canonicalPairingArrays_def (m : ℕ) :
    canonicalPairingArrays m = Finset.univ.filter IsCanonicalPairingArray := rfl

@[simp, grind =]
theorem mem_canonicalPairingArrays {m : ℕ} {T : Fin m → Fin (2 * m) × Fin (2 * m)} :
    T ∈ canonicalPairingArrays m ↔ IsCanonicalPairingArray T := by
  simp [canonicalPairingArrays_def]

/-- For every $m \in \mathbb{N}$, `canonicalPairingArrays m` is nonempty. -/
theorem canonicalPairingArrays_nonempty (m : ℕ) : (canonicalPairingArrays m).Nonempty :=
  let ⟨T, hT⟩ := exists_isCanonicalPairingArray m
  ⟨T, mem_canonicalPairingArrays.mpr hT⟩

/-- The Kronecker pairing sum
$\Delta(\gamma) = \sum_{T \in \mathcal{P}_2(2m)} \prod_{j=1}^m \delta_{\gamma_{a_j}, \gamma_{b_j}}$
associated to an index tuple $\gamma : \mathrm{Fin}\,(2m) \to \mathrm{Fin}\,n$. -/
def kroneckerPairingSum {m n : ℕ} (γ : Fin (2 * m) → Fin n) : ℕ :=
  ∑ T ∈ canonicalPairingArrays m, ∏ j : Fin m, if γ (T j).1 = γ (T j).2 then 1 else 0

/-- Definitional unfolding of `kroneckerPairingSum`. -/
theorem kroneckerPairingSum_def {m n : ℕ} (γ : Fin (2 * m) → Fin n) :
    kroneckerPairingSum γ =
      ∑ T ∈ canonicalPairingArrays m, ∏ j : Fin m, if γ (T j).1 = γ (T j).2 then 1 else 0 := rfl

/-- At semi-length $m = 0$, the Kronecker pairing sum equals $1$ for every index tuple. -/
@[simp]
theorem kroneckerPairingSum_zero {n : ℕ} (γ : Fin (2 * 0) → Fin n) :
    kroneckerPairingSum γ = 1 := by
  have huniv : canonicalPairingArrays 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun T ↦
      mem_canonicalPairingArrays.mpr (isCanonicalPairingArray_zero T)
  rw [kroneckerPairingSum_def, huniv]; simp

/-- For a constant index tuple $\gamma \equiv i$, every canonical pairing contributes $1$, so
$\Delta(\gamma) = |\mathcal{P}_2(2m)|$. -/
@[simp]
theorem kroneckerPairingSum_const (m : ℕ) {n : ℕ} (i : Fin n) :
    kroneckerPairingSum (fun _ : Fin (2 * m) ↦ i) = (canonicalPairingArrays m).card := by
  simp [kroneckerPairingSum_def]

/-- The spherical Wick moment constant
$c_{n, m} = \frac{2 \pi^{n / 2}}{2^m\,\Gamma(n / 2 + m)}$. -/
noncomputable def sphereWickConst (n m : ℕ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2) / (2 ^ m * Real.Gamma ((n : ℝ) / 2 + m))

/-- Definitional unfolding of `sphereWickConst`. -/
theorem sphereWickConst_def (n m : ℕ) :
    sphereWickConst n m =
      2 * Real.pi ^ ((n : ℝ) / 2) / (2 ^ m * Real.Gamma ((n : ℝ) / 2 + m)) := rfl

/-- For every dimension $n \ge 1$ and semi-length $m \in \mathbb{N}$, the spherical Wick constant
$c_{n, m}$ is strictly positive. -/
theorem sphereWickConst_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < sphereWickConst n m := by
  rw [sphereWickConst_def]
  have hΓ : 0 < Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For $n \ge 1$, `sphereWickConst n m` is nonzero. -/
theorem sphereWickConst_ne_zero {n : ℕ} (hn : 0 < n) (m : ℕ) : sphereWickConst n m ≠ 0 :=
  (sphereWickConst_pos hn m).ne'

/-- Sharpness of $n \ge 1$ in `sphereWickConst_pos`: at $n = 0$ and $m = 0$,
$\Gamma(0) = 0$ forces `sphereWickConst 0 0 = 0`. -/
@[simp]
theorem sphereWickConst_zero_zero : sphereWickConst 0 0 = 0 := by
  simp [sphereWickConst_def, Real.Gamma_zero]

end Definitions

/-! ### Bijection with fixed-point-free involutions and fiber multiplicity formula -/

section PairingCombinatorics

private def IsFpfInvolution {α : Type*} (σ : α → α) : Prop :=
  Function.Involutive σ ∧ ∀ x, σ x ≠ x

private instance instDecidablePredIsFpfInvolution {α : Type*} [Fintype α] [DecidableEq α] :
    DecidablePred (IsFpfInvolution (α := α)) := fun σ ↦
  decidable_of_iff ((∀ x, σ (σ x) = x) ∧ ∀ x, σ x ≠ x) Iff.rfl

private def fpfInvolutions (α : Type*) [Fintype α] [DecidableEq α] : Finset (α → α) :=
  Finset.univ.filter IsFpfInvolution

private lemma mem_fpfInvolutions {α : Type*} [Fintype α] [DecidableEq α] {σ : α → α} :
    σ ∈ fpfInvolutions α ↔ IsFpfInvolution σ := by simp [fpfInvolutions]

private lemma card_fpfInvolutions_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    (fpfInvolutions α).card = (fpfInvolutions β).card := by
  refine Finset.card_bij (fun σ _ ↦ e ∘ σ ∘ e.symm) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_fpfInvolutions] at hσ ⊢
    exact ⟨fun y ↦ by simp [hσ.1 (e.symm y)],
      fun y hy ↦ hσ.2 (e.symm y) (e.injective (by simpa using hy))⟩
  · intro σ₁ _ σ₂ _ h12
    ext x
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using e.injective (congrFun h12 (e x))
  · intro τ hτ
    rw [mem_fpfInvolutions] at hτ
    refine ⟨e.symm ∘ τ ∘ e, mem_fpfInvolutions.mpr ⟨fun x ↦ by simp [hτ.1 (e x)],
      fun x hx ↦ hτ.2 (e x) (e.symm.injective (by simpa using hx))⟩, by ext y; simp⟩

private lemma two_mul_card_lt_of_isFpfInvolution {k : ℕ} {σ : Fin k → Fin k}
    (hσ : IsFpfInvolution σ) :
    2 * (Finset.univ.filter (fun x : Fin k ↦ x < σ x)).card = k := by
  set S := Finset.univ.filter (fun x : Fin k ↦ x < σ x)
  set S' := Finset.univ.filter (fun x : Fin k ↦ σ x < x)
  have hdisj : Disjoint S S' := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact lt_asymm hx1 hx2
  have hunion : S ∪ S' = Finset.univ := by
    ext x
    simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hσ.2 x).symm
  have hcard_eq : S.card = S'.card := by
    refine Finset.card_bij (fun x _ ↦ σ x) ?_ (fun _ _ _ _ h12 ↦ hσ.1.injective h12) ?_
    · intro x hx
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [hσ.1 x]
    · intro y hy
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hσ.1 y]⟩, hσ.1 y⟩
  have hsum : S.card + S'.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_fpfInvolutions_eq_zero_of_odd {α : Type*} [Fintype α] [DecidableEq α]
    (hodd : Odd (Fintype.card α)) : (fpfInvolutions α).card = 0 := by
  rw [card_fpfInvolutions_congr (Fintype.equivFin α), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  refine (Nat.not_even_iff_odd.mpr hodd)
    ⟨(Finset.univ.filter (fun x : Fin (Fintype.card α) ↦ x < σ x)).card, ?_⟩
  linarith [two_mul_card_lt_of_isFpfInvolution (mem_fpfInvolutions.mp hσ)]

private noncomputable def entryEquivOfCanonical {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    Fin m × Bool ≃ Fin (2 * m) :=
  Equiv.ofBijective (fun p : Fin m × Bool ↦ if p.2 then (T p.1).2 else (T p.1).1)
    hT.bijective_entry

private noncomputable def involutionOfCanonical {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    Fin (2 * m) → Fin (2 * m) := fun x ↦
  let p := (entryEquivOfCanonical hT).symm x
  entryEquivOfCanonical hT (p.1, !p.2)

private lemma involutionOfCanonical_fst {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) (j : Fin m) :
    involutionOfCanonical hT (T j).1 = (T j).2 := by
  have hsymm : (entryEquivOfCanonical hT).symm (T j).1 = (j, false) :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [involutionOfCanonical, hsymm, Bool.not_false]; rfl

private lemma involutionOfCanonical_snd {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) (j : Fin m) :
    involutionOfCanonical hT (T j).2 = (T j).1 := by
  have hsymm : (entryEquivOfCanonical hT).symm (T j).2 = (j, true) :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [involutionOfCanonical, hsymm, Bool.not_true]; rfl

private lemma isFpfInvolution_involutionOfCanonical {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    IsFpfInvolution (involutionOfCanonical hT) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨⟨j, b⟩, rfl⟩ := (entryEquivOfCanonical hT).surjective x
    cases b
    · change involutionOfCanonical hT (involutionOfCanonical hT (T j).1) = (T j).1
      rw [involutionOfCanonical_fst, involutionOfCanonical_snd]
    · change involutionOfCanonical hT (involutionOfCanonical hT (T j).2) = (T j).2
      rw [involutionOfCanonical_snd, involutionOfCanonical_fst]
  · obtain ⟨⟨j, b⟩, rfl⟩ := (entryEquivOfCanonical hT).surjective x
    cases b
    · change involutionOfCanonical hT (T j).1 = (T j).1 at hx
      rw [involutionOfCanonical_fst] at hx; exact hT.fst_ne_snd j hx.symm
    · change involutionOfCanonical hT (T j).2 = (T j).2 at hx
      rw [involutionOfCanonical_snd] at hx; exact hT.fst_ne_snd j hx

private def canonicalOfInvolution {m : ℕ} {σ : Fin (2 * m) → Fin (2 * m)}
    (hσ : IsFpfInvolution σ) : Fin m → Fin (2 * m) × Fin (2 * m) :=
  let S := Finset.univ.filter (fun x : Fin (2 * m) ↦ x < σ x)
  let emb := S.orderEmbOfFin (by linarith [two_mul_card_lt_of_isFpfInvolution hσ])
  fun j ↦ (emb j, σ (emb j))

private lemma isCanonicalPairingArray_canonicalOfInvolution {m : ℕ}
    {σ : Fin (2 * m) → Fin (2 * m)} (hσ : IsFpfInvolution σ) :
    IsCanonicalPairingArray (canonicalOfInvolution hσ) := by
  set S := Finset.univ.filter (fun x : Fin (2 * m) ↦ x < σ x)
  have hcard : S.card = m := by linarith [two_mul_card_lt_of_isFpfInvolution hσ]
  set emb := S.orderEmbOfFin hcard
  refine ⟨?_, fun j ↦ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hcard j)).2,
    emb.strictMono⟩
  intro y
  rcases lt_or_gt_of_ne (hσ.2 y).symm with hy | hy
  · obtain ⟨j, hj⟩ : y ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    exact ⟨(j, false), hj⟩
  · obtain ⟨j, hj⟩ : σ y ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ (σ y), by rwa [hσ.1 y]⟩
    exact ⟨(j, true), by change σ (emb j) = y; rw [hj, hσ.1 y]⟩

private lemma canonicalOfInvolution_involutionOfCanonical {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hT : IsCanonicalPairingArray T) :
    canonicalOfInvolution (isFpfInvolution_involutionOfCanonical hT) = T := by
  set σ := involutionOfCanonical hT
  have hσ := isFpfInvolution_involutionOfCanonical hT
  set S := Finset.univ.filter (fun x : Fin (2 * m) ↦ x < σ x)
  have hcard : S.card = m := by linarith [two_mul_card_lt_of_isFpfInvolution hσ]
  have hfst_mem : ∀ j : Fin m, (T j).1 ∈ S := fun j ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (T j).1 < involutionOfCanonical hT (T j).1
    rw [involutionOfCanonical_fst]; exact hT.fst_lt_snd j
  have hemb : (fun j : Fin m ↦ (T j).1) = ⇑(S.orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard hfst_mem hT.strictMono_fst
  ext j
  · change (S.orderEmbOfFin hcard j).val = ((T j).1).val; rw [← congrFun hemb j]
  · change (σ (S.orderEmbOfFin hcard j)).val = ((T j).2).val
    rw [← congrFun hemb j]; exact congrArg Fin.val (involutionOfCanonical_fst hT j)

private lemma involutionOfCanonical_canonicalOfInvolution {m : ℕ}
    {σ : Fin (2 * m) → Fin (2 * m)} (hσ : IsFpfInvolution σ) :
    involutionOfCanonical (isCanonicalPairingArray_canonicalOfInvolution hσ) = σ := by
  set T := canonicalOfInvolution hσ
  have hT := isCanonicalPairingArray_canonicalOfInvolution hσ
  funext x
  obtain ⟨⟨j, b⟩, hjb⟩ := hT.surjective_entry x
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hjb
    rw [← hjb, involutionOfCanonical_fst]; rfl
  · simp only [↓reduceIte] at hjb
    rw [← hjb, involutionOfCanonical_snd]; exact (hσ.1 (T j).1).symm

private noncomputable def canonicalPairingEquivFpf (m : ℕ) :
    {T : Fin m → Fin (2 * m) × Fin (2 * m) // IsCanonicalPairingArray T} ≃
      {σ : Fin (2 * m) → Fin (2 * m) // IsFpfInvolution σ} where
  toFun T := ⟨involutionOfCanonical T.property, isFpfInvolution_involutionOfCanonical T.property⟩
  invFun σ := ⟨canonicalOfInvolution σ.property, isCanonicalPairingArray_canonicalOfInvolution
      σ.property⟩
  left_inv T := Subtype.ext (canonicalOfInvolution_involutionOfCanonical T.property)
  right_inv σ := Subtype.ext (involutionOfCanonical_canonicalOfInvolution σ.property)

private lemma card_canonicalPairingArrays_eq_card_fpfInvolutions (m : ℕ) :
    (canonicalPairingArrays m).card = (fpfInvolutions (Fin (2 * m))).card := by
  rw [canonicalPairingArrays_def, ← Fintype.card_subtype, fpfInvolutions, ← Fintype.card_subtype]
  exact Fintype.card_congr (canonicalPairingEquivFpf m)

private noncomputable def splitPairEquiv (m : ℕ) (k : Fin (2 * m + 1)) :
    Bool ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) := by
  refine Equiv.ofBijective
    (fun s ↦
      Fin.cast (by omega : 2 * m + 2 = 2 * (m + 1))
        (match s with
        | Sum.inl false => 0
        | Sum.inl true => k.succ
        | Sum.inr i => (k.succAbove i).succ)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp; omega⟩
  intro a b hab
  have hab' := Fin.cast_injective _ hab
  rcases a with b₁ | i <;> rcases b with b₂ | j
  · cases b₁ <;> cases b₂
    · rfl
    · exact absurd hab' (Fin.succ_ne_zero k).symm
    · exact absurd hab' (Fin.succ_ne_zero k)
    · rfl
  · cases b₁
    · exact absurd hab' (Fin.succ_ne_zero _).symm
    · exact absurd (Fin.succ_injective _ hab').symm (Fin.succAbove_ne k j)
  · cases b₂
    · exact absurd hab' (Fin.succ_ne_zero _)
    · exact absurd (Fin.succ_injective _ hab') (Fin.succAbove_ne k i)
  · exact congrArg Sum.inr ((Fin.strictMono_succAbove k).injective (Fin.succ_injective _ hab'))

private lemma splitPairEquiv_inl_false (m : ℕ) (k : Fin (2 * m + 1)) :
    splitPairEquiv m k (Sum.inl false) = 0 := rfl

private lemma splitPairEquiv_inl_true (m : ℕ) (k : Fin (2 * m + 1)) :
    splitPairEquiv m k (Sum.inl true) =
      Fin.cast (by omega : 2 * m + 2 = 2 * (m + 1)) k.succ := rfl

private lemma card_fpfInvolutions_fin_two_mul_succ (m : ℕ) :
    (fpfInvolutions (Fin (2 * (m + 1)))).card =
      (2 * m + 1) * (fpfInvolutions (Fin (2 * m))).card := by
  rw [← Fintype.card_fin (2 * m + 1), ← Finset.card_univ, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : Fin (2 * m + 1) × (Fin (2 * m) → Fin (2 * m))) _ ↦
      (splitPairEquiv m p.1) ∘ Sum.map Bool.not p.2 ∘ (splitPairEquiv m p.1).symm) ?_ ?_ ?_).symm
  · rintro ⟨k, σ'⟩ hp
    have hσ' : IsFpfInvolution σ' := mem_fpfInvolutions.mp (Finset.mem_product.mp hp).2
    rw [mem_fpfInvolutions]
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have hcomp : Sum.map (Bool.not ∘ Bool.not) (σ' ∘ σ') = id := by
        ext (b | i) <;> simp [hσ'.1]
      simp [Function.comp_apply, hcomp]
    · rcases hsymm : (splitPairEquiv m k).symm x with b | i
      · have hx0 : splitPairEquiv m k (Sum.inl (!b)) = x := by
          simpa only [Function.comp_apply, hsymm, Sum.map_inl] using hx
        exact Bool.not_ne_self b (Sum.inl.inj ((splitPairEquiv m k).injective
          (by rw [hx0, ← hsymm, Equiv.apply_symm_apply])))
      · have hx0 : splitPairEquiv m k (Sum.inr (σ' i)) = x := by
          simpa only [Function.comp_apply, hsymm, Sum.map_inr] using hx
        exact hσ'.2 i (Sum.inr.inj ((splitPairEquiv m k).injective
          (by rw [hx0, ← hsymm, Equiv.apply_symm_apply])))
  · rintro ⟨k₁, σ₁⟩ _ ⟨k₂, σ₂⟩ _ h12
    have hzero := congrFun h12 0
    have hsymm1 : (splitPairEquiv m k₁).symm 0 = Sum.inl false :=
      (Equiv.symm_apply_eq _).mpr (splitPairEquiv_inl_false m k₁).symm
    have hsymm2 : (splitPairEquiv m k₂).symm 0 = Sum.inl false :=
      (Equiv.symm_apply_eq _).mpr (splitPairEquiv_inl_false m k₂).symm
    simp only [Function.comp_apply, hsymm1, hsymm2, Sum.map_inl, Bool.not_false,
      splitPairEquiv_inl_true] at hzero
    obtain rfl : k₁ = k₂ := Fin.succ_injective _ (Fin.cast_injective _ hzero)
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have hi := congrFun h12 (splitPairEquiv m k₁ (Sum.inr i))
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.map_inr] at hi
    exact Sum.inr.inj ((splitPairEquiv m k₁).injective hi)
  · intro σ hσ
    have hσ' := mem_fpfInvolutions.mp hσ
    have h0ne : Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) (σ 0) ≠ 0 := fun h0 ↦
      hσ'.2 0 (Fin.ext (by simpa using congrArg Fin.val h0))
    set k : Fin (2 * m + 1) := (Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) (σ 0)).pred h0ne
    have hσ0 : σ 0 = splitPairEquiv m k (Sum.inl true) := by
      rw [splitPairEquiv_inl_true]; exact Fin.ext (by simp [k])
    set τ : Bool ⊕ Fin (2 * m) → Bool ⊕ Fin (2 * m) :=
      (splitPairEquiv m k).symm ∘ σ ∘ (splitPairEquiv m k)
    have hτ_inv : Function.Involutive τ := fun s ↦ by simp [τ, hσ'.1 (splitPairEquiv m k s)]
    have hτ_ne : ∀ s, τ s ≠ s := fun s hs ↦
      hσ'.2 (splitPairEquiv m k s)
        ((splitPairEquiv m k).symm.injective (by simpa [τ] using hs))
    have hτ_false : τ (Sum.inl false) = Sum.inl true := by
      simp only [τ, Function.comp_apply, splitPairEquiv_inl_false, hσ0, Equiv.symm_apply_apply]
    have hτ_true : τ (Sum.inl true) = Sum.inl false := by rw [← hτ_false, hτ_inv]
    have hτ_inr_isRight : ∀ i : Fin (2 * m), ∃ j : Fin (2 * m), τ (Sum.inr i) = Sum.inr j := by
      intro i; rcases hval : τ (Sum.inr i) with (_ | _) | j
      · exact (Sum.inr_ne_inl (hτ_inv.injective (hval.trans hτ_true.symm))).elim
      · exact (Sum.inr_ne_inl (hτ_inv.injective (hval.trans hτ_false.symm))).elim
      · exact ⟨j, rfl⟩
    let σ₀ : Fin (2 * m) → Fin (2 * m) := fun i ↦ (hτ_inr_isRight i).choose
    have hσ₀_spec : ∀ i : Fin (2 * m), τ (Sum.inr i) = Sum.inr (σ₀ i) :=
      fun i ↦ (hτ_inr_isRight i).choose_spec
    have hσ₀_fpf : IsFpfInvolution σ₀ :=
      ⟨fun i ↦ Sum.inr.inj (α := Bool) (by rw [← hσ₀_spec, ← hσ₀_spec, hτ_inv]),
        fun i hi ↦ hτ_ne (Sum.inr i) (by rw [hσ₀_spec, hi])⟩
    refine ⟨(k, σ₀), Finset.mem_product.mpr ⟨Finset.mem_univ k, mem_fpfInvolutions.mpr hσ₀_fpf⟩,
      ?_⟩
    have hmap : Sum.map Bool.not σ₀ = τ := funext fun s ↦ by
      rcases s with (_ | _) | i
      · exact hτ_false.symm
      · exact hτ_true.symm
      · exact (hσ₀_spec i).symm
    funext x; simp [Function.comp_apply, hmap, τ]

/-- **Pairing array cardinality formula**: for every $m \in \mathbb{N}$,
$|\mathcal{P}_2(2m)| = (2m - 1)!!$ (with $(-1)!! = 1$ at $m = 0$). -/
theorem card_canonicalPairingArrays (m : ℕ) :
    (canonicalPairingArrays m).card = Int.doubleFactorial (2 * (m : ℤ) - 1) := by
  rw [card_canonicalPairingArrays_eq_card_fpfInvolutions]
  induction m with
  | zero =>
    have huniv : fpfInvolutions (Fin (2 * 0)) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun σ ↦
        mem_fpfInvolutions.mpr ⟨fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x⟩
    rw [huniv]; simp
  | succ m ih =>
    rw [card_fpfInvolutions_fin_two_mul_succ, ih]
    have hrec := Int.doubleFactorial_add_two (n := 2 * (m : ℤ) - 1) (by omega)
    have harg : 2 * ((m + 1 : ℕ) : ℤ) - 1 = (2 * (m : ℤ) - 1) + 2 := by push_cast; ring
    have htoNat : ((2 * (m : ℤ) - 1) + 2).toNat = 2 * m + 1 := by omega
    rw [harg, hrec, htoNat]

/-- For every $m \in \mathbb{N}$, $|\mathcal{P}_2(2m + 2)| = (2m + 1)!!$. -/
theorem card_canonicalPairingArrays_succ (m : ℕ) :
    (canonicalPairingArrays (m + 1)).card = (2 * m + 1)‼ := by
  rw [card_canonicalPairingArrays, Nat.intDoubleFactorial_two_mul_sub_one,
    Nat.doubleFactorial_two_mul_succ_sub_one]

@[simp]
theorem card_canonicalPairingArrays_zero : (canonicalPairingArrays 0).card = 1 := by
  rw [card_canonicalPairingArrays]; rfl

@[simp]
theorem card_canonicalPairingArrays_one : (canonicalPairingArrays 1).card = 1 := by
  rw [card_canonicalPairingArrays_succ 0]; rfl

private def glueFiberMaps {m n : ℕ} {γ : Fin (2 * m) → Fin n}
    (τ : ∀ i : Fin n, {r : Fin (2 * m) // γ r = i} → {r : Fin (2 * m) // γ r = i})
    (r : Fin (2 * m)) : Fin (2 * m) :=
  (τ (γ r) ⟨r, rfl⟩).val

private lemma glueFiberMaps_apply {m n : ℕ} {γ : Fin (2 * m) → Fin n}
    (τ : ∀ i : Fin n, {r : Fin (2 * m) // γ r = i} → {r : Fin (2 * m) // γ r = i})
    (i : Fin n) (r : Fin (2 * m)) (hr : γ r = i) :
    glueFiberMaps τ r = (τ i ⟨r, hr⟩).val := by
  subst hr; rfl

private lemma kroneckerPairingSum_eq_prod_card_fpfInvolutions {m n : ℕ}
    (γ : Fin (2 * m) → Fin n) :
    kroneckerPairingSum γ =
      ∏ i : Fin n, (fpfInvolutions {r : Fin (2 * m) // γ r = i}).card := by
  let Fiber (i : Fin n) := {r : Fin (2 * m) // γ r = i}
  let GlobalFpf :=
    {σ : Fin (2 * m) → Fin (2 * m) // IsFpfInvolution σ ∧ ∀ r, γ (σ r) = γ r}
  let FiberFpf (i : Fin n) := {τ : Fiber i → Fiber i // IsFpfInvolution τ}
  have hboole : ∀ T ∈ canonicalPairingArrays m,
      (∏ j : Fin m, if γ (T j).1 = γ (T j).2 then (1 : ℕ) else 0) =
        if ∀ j : Fin m, γ (T j).1 = γ (T j).2 then 1 else 0 := fun _ _ ↦ by
    simp [Finset.prod_boole]
  have hglobal : kroneckerPairingSum γ = Fintype.card GlobalFpf := by
    rw [kroneckerPairingSum_def, Finset.sum_congr rfl hboole, Finset.sum_boole, Nat.cast_id,
      canonicalPairingArrays_def, Finset.filter_filter, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨T, hT, hγT⟩ ↦ ⟨involutionOfCanonical hT,
          isFpfInvolution_involutionOfCanonical hT, fun r ↦ by
            obtain ⟨⟨j, b⟩, rfl⟩ := (entryEquivOfCanonical hT).surjective r
            cases b
            · change γ (involutionOfCanonical hT (T j).1) = γ (T j).1
              rw [involutionOfCanonical_fst, hγT j]
            · change γ (involutionOfCanonical hT (T j).2) = γ (T j).2
              rw [involutionOfCanonical_snd, hγT j]⟩
        invFun := fun ⟨σ, hσ, hγσ⟩ ↦ ⟨canonicalOfInvolution hσ,
          isCanonicalPairingArray_canonicalOfInvolution hσ,
          fun j ↦ (hγσ (canonicalOfInvolution hσ j).1).symm⟩
        left_inv := fun ⟨_, hT, _⟩ ↦ Subtype.ext (canonicalOfInvolution_involutionOfCanonical hT)
        right_inv := fun ⟨_, hσ, _⟩ ↦ Subtype.ext (involutionOfCanonical_canonicalOfInvolution hσ) }
  have hequiv : GlobalFpf ≃ ∀ i : Fin n, FiberFpf i :=
    { toFun := fun σ i ↦
        ⟨fun u ↦ ⟨σ.val u.val, (σ.property.2 u.val).trans u.property⟩,
          ⟨fun u ↦ Subtype.ext (σ.property.1.1 u.val),
            fun u hu ↦ σ.property.1.2 u.val (congrArg Subtype.val hu)⟩⟩
      invFun := fun τ ↦
        ⟨glueFiberMaps (fun i ↦ (τ i).val),
          ⟨⟨fun r ↦ by
              set i := γ r
              set v := (τ i).val ⟨r, rfl⟩
              rw [glueFiberMaps_apply (fun j ↦ (τ j).val) i r rfl,
                glueFiberMaps_apply (fun j ↦ (τ j).val) i v.val v.property]
              exact congrArg Subtype.val ((τ i).property.1 ⟨r, rfl⟩),
            fun r hr ↦ (τ (γ r)).property.2 ⟨r, rfl⟩ (Subtype.ext hr)⟩,
            fun r ↦ ((τ (γ r)).val ⟨r, rfl⟩).property⟩⟩
      left_inv := fun _ ↦ by ext r; rfl
      right_inv := fun τ ↦ by
        ext i ⟨r, hr⟩
        exact congrArg Fin.val (glueFiberMaps_apply (fun j ↦ (τ j).val) i r hr) }
  rw [hglobal, Fintype.card_congr hequiv, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_subtype _

/-- **Odd-multiplicity vanishing of the Kronecker pairing sum**: if some coordinate
$i \in \mathrm{Fin}\,n$ appears an odd number of times in $\gamma$, then $\Delta(\gamma) = 0$. -/
theorem kroneckerPairingSum_eq_zero_of_odd {m n : ℕ} {γ : Fin (2 * m) → Fin n}
    (hodd : ∃ i : Fin n, Odd ((Finset.univ.filter (fun r ↦ γ r = i)).card)) :
    kroneckerPairingSum γ = 0 := by
  obtain ⟨i, hi⟩ := hodd
  rw [kroneckerPairingSum_eq_prod_card_fpfInvolutions]
  refine Finset.prod_eq_zero (Finset.mem_univ i) (card_fpfInvolutions_eq_zero_of_odd ?_)
  rwa [Fintype.card_subtype]

/-- **Fiber-multiplicity product formula for the Kronecker pairing sum**: if every coordinate
$i \in \mathrm{Fin}\,n$ appears $2 \alpha_i$ times in $\gamma$, then
$\Delta(\gamma) = \prod_{i=0}^{n-1} (2 \alpha_i - 1)!!$. -/
theorem kroneckerPairingSum_eq_prod_doubleFactorial {m n : ℕ} {γ : Fin (2 * m) → Fin n}
    {α : Fin n → ℕ}
    (hα : ∀ i : Fin n, (Finset.univ.filter (fun r ↦ γ r = i)).card = 2 * α i) :
    kroneckerPairingSum γ = ∏ i : Fin n, Int.doubleFactorial (2 * (α i : ℤ) - 1) := by
  rw [kroneckerPairingSum_eq_prod_card_fpfInvolutions]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcard : Fintype.card {r : Fin (2 * m) // γ r = i} = Fintype.card (Fin (2 * α i)) := by
    rw [Fintype.card_subtype, hα i, Fintype.card_fin]
  rw [card_fpfInvolutions_congr (Fintype.equivOfCardEq hcard),
    ← card_canonicalPairingArrays_eq_card_fpfInvolutions, card_canonicalPairingArrays]

end PairingCombinatorics

/-! ### Othmani recursion and $S^3$ closed form -/

section OthmaniRecursion

/-- **Othmani two-step recursion (successor form)**: for $n \ge 1$ and $m \in \mathbb{N}$,
$c_{n, m + 1} = \frac{c_{n, m}}{n + 2m}$. -/
theorem sphereWickConst_succ {n : ℕ} (hn : 0 < n) (m : ℕ) :
    sphereWickConst n (m + 1) = sphereWickConst n m / ((n : ℝ) + 2 * (m : ℝ)) := by
  rw [sphereWickConst_def, sphereWickConst_def, div_div]
  congr 1
  have hs_pos : 0 < (n : ℝ) / 2 + (m : ℝ) := by positivity
  have harg : (n : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) = ((n : ℝ) / 2 + (m : ℝ)) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_add_one hs_pos.ne', pow_succ]; ring

/-- **Othmani two-step recursion (predecessor form)**: for $n \ge 1$ and $m \ge 1$,
$c_{n, m} = \frac{c_{n, m - 1}}{n + 2(m - 1)}$. -/
theorem sphereWickConst_eq_div_pred {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    sphereWickConst n m = sphereWickConst n (m - 1) / ((n : ℝ) + 2 * ((m - 1 : ℕ) : ℝ)) := by
  conv_lhs => rw [← Nat.sub_add_cancel hm]
  exact sphereWickConst_succ hn (m - 1)

/-- **Closed form of the spherical Wick constant on $S^3 \subset \mathbb{R}^4$**: for all
$m \in \mathbb{N}$, $c_{4, m} = \frac{4 \pi^2}{(2m + 2)!!}$. -/
theorem sphereWickConst_four (m : ℕ) :
    sphereWickConst 4 m = 4 * Real.pi ^ 2 / (((2 * m + 2)‼ : ℕ) : ℝ) := by
  rw [sphereWickConst_def]
  have hpi : Real.pi ^ (((4 : ℕ) : ℝ) / 2) = Real.pi ^ 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
  have hgamma : Real.Gamma (((4 : ℕ) : ℝ) / 2 + (m : ℝ)) = ((m + 1).factorial : ℝ) := by
    rw [show ((4 : ℕ) : ℝ) / 2 + (m : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hdf : (((2 * m + 2)‼ : ℕ) : ℝ) = 2 * (2 ^ m * ((m + 1).factorial : ℝ)) := by
    have hnat : (2 * m + 2)‼ = 2 ^ (m + 1) * (m + 1).factorial := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul]
    rw [hnat, pow_succ]; push_cast; ring
  rw [hpi, hgamma, hdf, show (4 : ℝ) * Real.pi ^ 2 = 2 * (2 * Real.pi ^ 2) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- Base value $c_{4, 0} = 2 \pi^2$ on $S^3 \subset \mathbb{R}^4$ (surface area of $S^3$). -/
theorem sphereWickConst_four_zero : sphereWickConst 4 0 = 2 * Real.pi ^ 2 := by
  have hnat : (2 * 0 + 2)‼ = 2 := by decide
  rw [sphereWickConst_four 0, show ((2 * 0 + 2)‼ : ℝ) = 2 by exact_mod_cast hnat]; ring

/-- Quadratic Wick constant $c_{4, 1} = \pi^2 / 2$ on $S^3 \subset \mathbb{R}^4$. -/
theorem sphereWickConst_four_one : sphereWickConst 4 1 = Real.pi ^ 2 / 2 := by
  have hnat : (2 * 1 + 2)‼ = 8 := by decide
  rw [sphereWickConst_four 1, show ((2 * 1 + 2)‼ : ℝ) = 8 by exact_mod_cast hnat]; ring

end OthmaniRecursion

/-! ### Real spherical Wick–Isserlis polynomial moment identities -/

section SphericalMoments

private lemma prod_coord_eq_monomialEval {N n : ℕ} (γ : Fin N → Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∏ r : Fin N, x (γ r)) =
      monomialEval (fun i : Fin n ↦ (Finset.univ.filter (fun r : Fin N ↦ γ r = i)).card) x := by
  rw [monomialEval_apply,
    ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := γ) (fun _ _ ↦ Finset.mem_univ _) (fun r ↦ x (γ r))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc (∏ r ∈ Finset.univ with γ r = i, x (γ r))
      = ∏ _r ∈ Finset.univ with γ _r = i, x i :=
        Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    _ = x i ^ (Finset.univ.filter (fun r : Fin N ↦ γ r = i)).card := Finset.prod_const _

private lemma sum_fiber_card_eq {N n : ℕ} (γ : Fin N → Fin n) :
    (∑ i : Fin n, (Finset.univ.filter (fun r : Fin N ↦ γ r = i)).card) = N := by
  have h := Finset.card_eq_sum_card_fiberwise (f := γ) (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

private lemma lpNormPow_two_eq_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpNormPow 2 x = ‖x‖ ^ 2 := by
  rw [lpNormPow_apply, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, sq_abs, Real.norm_eq_abs, sq_abs]

private lemma integrable_monomialEval_mul_exp_neg_lpNormPow_two {n : ℕ} (k : Fin n → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialEval k x * Real.exp (-lpNormPow 2 x))
      volume := by
  rw [integrable_monomialEval_mul_exp_neg_iff_integrableOn (d := 2) zero_lt_two
    (isPositivelyHomogeneous_lpNormPow 2).isPositivelyHomogeneousOffZero
    (continuous_lpNormPow zero_le_two).measurable (lpNormPow_nonneg 2)
    (lpNormPow_zero zero_lt_two) k, ← unitLpBall_def]
  exact (continuous_monomialEval k).continuousOn.integrableOn_compact
    (isCompact_unitLpBall n zero_lt_two)

private lemma integral_toSphere_prod_coord_eq_gaussian {N n : ℕ} (hn : 0 < n)
    (γ : Fin N → Fin n) :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∏ r : Fin N, (ξ : EuclideanSpace ℝ (Fin n)) (γ r))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      (2 / Real.Gamma (((n : ℝ) + (N : ℝ)) / 2)) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          monomialEval (fun i ↦ (Finset.univ.filter (fun r ↦ γ r = i)).card) x *
            Real.exp (-lpNormPow 2 x) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  set k : Fin n → ℕ := fun i ↦ (Finset.univ.filter (fun r ↦ γ r = i)).card
  have hsum : (∑ i : Fin n, k i) = N := sum_fiber_card_eq γ
  have hpolar := TauCeti.integral_eq_integral_Ioi_integral_toSphere
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialEval k x * Real.exp (-lpNormPow 2 x))
    (integrable_monomialEval_mul_exp_neg_lpNormPow_two k)
  rw [finrank_euclideanSpace_fin] at hpolar
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (n - 1) •
        (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            monomialEval k (r • (ξ : EuclideanSpace ℝ (Fin n))) *
              Real.exp (-lpNormPow 2 (r • (ξ : EuclideanSpace ℝ (Fin n))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        (r ^ (((n - 1 + N : ℕ) : ℝ)) * Real.exp (-r ^ (2 : ℝ))) *
          ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (∏ r₀ : Fin N, (ξ : EuclideanSpace ℝ (Fin n)) (γ r₀))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    intro r (hr_pos : 0 < r)
    have hcongr : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        monomialEval k (r • (ξ : EuclideanSpace ℝ (Fin n))) *
          Real.exp (-lpNormPow 2 (r • (ξ : EuclideanSpace ℝ (Fin n)))) =
        (r ^ N * Real.exp (-r ^ (2 : ℝ))) *
          (∏ r₀ : Fin N, (ξ : EuclideanSpace ℝ (Fin n)) (γ r₀)) := fun ξ ↦ by
      rw [monomialEval_smul, hsum, lpNormPow_two_eq_norm_sq, norm_smul, norm_eq_of_mem_sphere ξ,
        mul_one, Real.norm_of_nonneg hr_pos.le, ← Real.rpow_two, prod_coord_eq_monomialEval]; ring
    simp_rw [hcongr, integral_const_mul, smul_eq_mul, ← mul_assoc, ← pow_add, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
    integral_rpow_mul_exp_neg_rpow zero_lt_two
      (by linarith [Nat.cast_nonneg (α := ℝ) (n - 1 + N)])] at hpolar
  have harg : ((((n - 1 + N : ℕ) : ℝ) + 1) / 2) = ((n : ℝ) + (N : ℝ)) / 2 :=
    by exact_mod_cast congrArg (fun m : ℕ ↦ (m : ℝ) / 2) (show n - 1 + N + 1 = n + N by omega)
  have hΓ_pos : 0 < Real.Gamma (((n : ℝ) + (N : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [harg] at hpolar; rw [hpolar, ← mul_assoc]; field_simp [hΓ_pos.ne']

private lemma gamma_add_half_eq_intDoubleFactorial (a : ℕ) :
    Real.Gamma ((a : ℝ) + 1 / 2) =
      (Int.doubleFactorial (2 * (a : ℤ) - 1) : ℝ) / 2 ^ a * √Real.pi := by
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
  | succ a ih =>
    have hpos : (0 : ℝ) < (a : ℝ) + 1 / 2 := by positivity
    have harg : ((a + 1 : ℕ) : ℝ) + 1 / 2 = ((a : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hdf : (Int.doubleFactorial (2 * ((a + 1 : ℕ) : ℤ) - 1) : ℝ) =
        (2 * (a : ℝ) + 1) * (Int.doubleFactorial (2 * (a : ℤ) - 1) : ℝ) := by
      have hrec := Int.cast_doubleFactorial_add_two (R := ℝ) (n := 2 * (a : ℤ) - 1) (by omega)
      have hidx : 2 * ((a + 1 : ℕ) : ℤ) - 1 = (2 * (a : ℤ) - 1) + 2 := by push_cast; ring
      rw [hidx, hrec]; push_cast; ring
    rw [harg, Real.Gamma_add_one hpos.ne', ih, hdf, pow_succ]; ring

/-- **Odd-degree spherical polynomial moment vanishing**: for $n \ge 1$ and any odd-length tuple
$\gamma : \mathrm{Fin}\,(2m + 1) \to \mathrm{Fin}\,n$,
$\int_{S^{n-1}} \bigl(\prod_{r=0}^{2m} \xi_{\gamma_r}\bigr)\,\mathrm{d}\sigma_{\mathbb{R}^n}(\xi)
= 0$. -/
theorem integral_toSphere_prod_coord_eq_zero_of_odd {n m : ℕ} (hn : 0 < n)
    (γ : Fin (2 * m + 1) → Fin n) :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∏ r : Fin (2 * m + 1), (ξ : EuclideanSpace ℝ (Fin n)) (γ r))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = 0 := by
  set k : Fin n → ℕ := fun i ↦ (Finset.univ.filter (fun r ↦ γ r = i)).card
  have hodd_ex : ∃ i : Fin n, Odd (k i) := by
    by_contra! hall
    have hdvd : 2 ∣ ∑ i : Fin n, k i :=
      Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp (hall i)
    rw [sum_fiber_card_eq γ] at hdvd; omega
  obtain ⟨i₀, hi₀⟩ := hodd_ex
  rw [integral_toSphere_prod_coord_eq_gaussian hn γ,
    integral_monomialEval_mul_exp_neg_lpNormPow_eq_prod,
    Finset.prod_eq_zero (Finset.mem_univ i₀)
      (integral_pow_mul_exp_neg_rpow_abs_eq_zero_of_odd hi₀ 2),
    mul_zero]

/-- **Real spherical Wick–Isserlis moment formula**: for $n \ge 1$ and any even-length tuple
$\gamma : \mathrm{Fin}\,(2m) \to \mathrm{Fin}\,n$,
$\int_{S^{n-1}} \bigl(\prod_{r=0}^{2m-1} \xi_{\gamma_r}\bigr)\,\mathrm{d}\sigma_{\mathbb{R}^n}(\xi)
= c_{n, m}\,\Delta(\gamma)$. -/
theorem integral_toSphere_prod_coord_eq_sphereWickConst_mul {n m : ℕ} (hn : 0 < n)
    (γ : Fin (2 * m) → Fin n) :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∏ r : Fin (2 * m), (ξ : EuclideanSpace ℝ (Fin n)) (γ r))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      sphereWickConst n m * (kroneckerPairingSum γ : ℝ) := by
  set k : Fin n → ℕ := fun i ↦ (Finset.univ.filter (fun r ↦ γ r = i)).card
  rw [integral_toSphere_prod_coord_eq_gaussian hn γ,
    integral_monomialEval_mul_exp_neg_lpNormPow_eq_prod]
  by_cases hodd : ∃ i : Fin n, Odd (k i)
  · obtain ⟨i₀, hi₀⟩ := hodd
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
        (integral_pow_mul_exp_neg_rpow_abs_eq_zero_of_odd hi₀ 2),
      kroneckerPairingSum_eq_zero_of_odd ⟨i₀, hi₀⟩, Nat.cast_zero, mul_zero, mul_zero]
  · have heven : ∀ i : Fin n, Even (k i) := fun i ↦
      Nat.not_odd_iff_even.mp fun hi ↦ hodd ⟨i, hi⟩
    let α : Fin n → ℕ := fun i ↦ k i / 2
    have hk_eq : ∀ i : Fin n, k i = 2 * α i := fun i ↦ by
      obtain ⟨a, ha⟩ := heven i; dsimp only [α]; omega
    have hsum_α : (∑ i : Fin n, α i) = m := by
      have h2sum : 2 * (∑ i : Fin n, α i) = 2 * m := by
        calc 2 * (∑ i : Fin n, α i)
            = ∑ i : Fin n, 2 * α i := Finset.mul_sum _ _ _
          _ = ∑ i : Fin n, k i := Finset.sum_congr rfl fun i _ ↦ (hk_eq i).symm
          _ = 2 * m := sum_fiber_card_eq γ
      omega
    have hprod_eval : (∏ i : Fin n, ∫ t : ℝ, t ^ k i * Real.exp (-|t| ^ (2 : ℝ))) =
        (kroneckerPairingSum γ : ℝ) / 2 ^ m * Real.pi ^ ((n : ℝ) / 2) := by
      have h1d : ∀ i : Fin n,
          (∫ t : ℝ, t ^ k i * Real.exp (-|t| ^ (2 : ℝ))) =
            (Int.doubleFactorial (2 * (α i : ℤ) - 1) : ℝ) / 2 ^ α i * √Real.pi := fun i ↦ by
        rw [integral_pow_mul_exp_neg_rpow_abs_eq_of_even zero_lt_two (heven i),
          div_self two_ne_zero, one_mul, hk_eq i,
          show (1 + ((2 * α i : ℕ) : ℝ)) / 2 = (α i : ℝ) + 1 / 2 by push_cast; ring,
          gamma_add_half_eq_intDoubleFactorial]
      have hsqrt_pow : (√Real.pi) ^ n = Real.pi ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
        congr 1; ring
      calc (∏ i : Fin n, ∫ t : ℝ, t ^ k i * Real.exp (-|t| ^ (2 : ℝ)))
          = ∏ i : Fin n,
              ((Int.doubleFactorial (2 * (α i : ℤ) - 1) : ℝ) / 2 ^ α i * √Real.pi) :=
            Finset.prod_congr rfl fun i _ ↦ h1d i
        _ = (∏ i : Fin n, ((Int.doubleFactorial (2 * (α i : ℤ) - 1) : ℝ) / 2 ^ α i)) *
              Real.pi ^ ((n : ℝ) / 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hsqrt_pow]
        _ = (kroneckerPairingSum γ : ℝ) / 2 ^ m * Real.pi ^ ((n : ℝ) / 2) := by
            rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum_α,
              kroneckerPairingSum_eq_prod_doubleFactorial hk_eq, Nat.cast_prod]
    have harg : (((n : ℝ) + ((2 * m : ℕ) : ℝ)) / 2) = (n : ℝ) / 2 + (m : ℝ) := by push_cast; ring
    rw [hprod_eval, harg, sphereWickConst_def]; ring

end SphericalMoments

/-! ### Quartic Wick moment witnesses on $S^3 \subset \mathbb{R}^4$ -/

section QuarticWitnesses

/-- There are $|\mathcal{P}_2(4)| = 3$ canonical pairing arrays of semi-length $2$. -/
theorem card_canonicalPairingArrays_two : (canonicalPairingArrays 2).card = 3 := by
  rw [card_canonicalPairingArrays]; rfl

/-- Quartic spherical Wick constant $c_{4, 2} = \pi^2 / 12$ on $S^3 \subset \mathbb{R}^4$. -/
theorem sphereWickConst_four_two : sphereWickConst 4 2 = Real.pi ^ 2 / 12 := by
  have hnat : (2 * 2 + 2)‼ = 48 := by decide
  rw [sphereWickConst_four 2, show ((2 * 2 + 2)‼ : ℝ) = 48 by exact_mod_cast hnat]; ring

/-- Pure quartic coordinate moment on $S^3 \subset \mathbb{R}^4$:
$\int_{S^3} \xi_0^4\,\mathrm{d}\sigma_{S^3}(\xi) = \frac{\pi^2}{4}$. -/
theorem integral_toSphere_four_coord_zero_pow_four :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ((ξ : EuclideanSpace ℝ (Fin 4)) 0) ^ 4
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      Real.pi ^ 2 / 4 := by
  have hprod : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((ξ : EuclideanSpace ℝ (Fin 4)) 0) ^ 4 =
        ∏ r : Fin (2 * 2), (ξ : EuclideanSpace ℝ (Fin 4)) ((fun _ ↦ (0 : Fin 4)) r) :=
    fun ξ ↦ by simp
  simp_rw [hprod]
  rw [integral_toSphere_prod_coord_eq_sphereWickConst_mul (by decide : 0 < 4),
    sphereWickConst_four_two, kroneckerPairingSum_const, card_canonicalPairingArrays_two]
  push_cast; ring

/-- Mixed biquadratic coordinate moment on $S^3 \subset \mathbb{R}^4$:
$\int_{S^3} \xi_0^2 \xi_1^2\,\mathrm{d}\sigma_{S^3}(\xi) = \frac{\pi^2}{12}$. -/
theorem integral_toSphere_four_coord_zero_sq_mul_coord_one_sq :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ((ξ : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 1) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      Real.pi ^ 2 / 12 := by
  let γ : Fin (2 * 2) → Fin 4 := fun r ↦ if r.val < 2 then 0 else 1
  have hprod : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((ξ : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 1) ^ 2 =
        ∏ r : Fin (2 * 2), (ξ : EuclideanSpace ℝ (Fin 4)) (γ r) := fun ξ ↦ by
    rw [Fin.prod_univ_four]; dsimp [γ]; ring
  have hα : ∀ i : Fin 4,
      (Finset.univ.filter (fun r : Fin (2 * 2) ↦ γ r = i)).card =
        2 * (if i.val < 2 then 1 else 0) := by
    intro i; fin_cases i <;> decide
  have hΔ : kroneckerPairingSum γ = 1 := by
    rw [kroneckerPairingSum_eq_prod_doubleFactorial hα, Fin.prod_univ_four]; rfl
  simp_rw [hprod]
  rw [integral_toSphere_prod_coord_eq_sphereWickConst_mul (by decide : 0 < 4),
    sphereWickConst_four_two, hΔ, Nat.cast_one, mul_one]

end QuarticWitnesses

end MeasureTheory

end
