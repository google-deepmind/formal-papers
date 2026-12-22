/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Vanishing Order, Flat Functions, Hadamard Factorization, and Borel's Lemma

One-dimensional smooth singularity and formal-jet theory for real-variable maps `f : ℝ → E` into
a real normed (or Banach) space `E`:

1. Finite vanishing order `ContDiff.HasVanishingOrderAt` and infinite-order flatness
   `ContDiff.IsFlatDerivAt`, together with their algebra under differentiation, scalar
   multiplication, multiplication, and smooth changes of variables.
2. One-dimensional smooth Hadamard vanishing-order factorization via the integral Taylor remainder
   (`ContDiff.exists_contDiffAt_eq_pow_mul` and global `ContDiff.exists_contDiff_eq_pow_mul`),
   including the superpolynomial decay bound `ContDiff.IsFlatDerivAt.exists_bound_pow` for flat
   maps.
3. Émile Borel's lemma (`ContDiff.exists_contDiff_iteratedDeriv_eq`): every sequence `a : ℕ → E`
   is realized as the sequence of iterated derivatives `(f^(k)(x₀))_{k ≥ 0}` of a globally smooth
   map `f : ℝ → E`.
4. Non-degenerate witnesses separating monomials of finite vanishing order from the nontrivial flat
   smooth transition function `expNegInvGlue`.

## Main declarations

* `ContDiff.HasVanishingOrderAt`, `ContDiff.hasVanishingOrderAt_def`,
  `ContDiff.hasVanishingOrderAt_iff`, `ContDiff.IsFlatDerivAt`, `ContDiff.isFlatDerivAt_def`,
  `ContDiff.isFlatDerivAt_iff`.
* `ContDiff.HasVanishingOrderAt.unique`, `ContDiff.HasVanishingOrderAt.congr_eventuallyEq`,
  `ContDiff.HasVanishingOrderAt.not_isFlatDerivAt`, `ContDiff.HasVanishingOrderAt.deriv`,
  `ContDiff.hasVanishingOrderAt_succ_iff_deriv`, `ContDiff.HasVanishingOrderAt.smul_left`,
  `ContDiff.HasVanishingOrderAt.mul`, `ContDiff.HasVanishingOrderAt.comp_diffeo`.
* `ContDiff.IsFlatDerivAt.congr_eventuallyEq`, `ContDiff.IsFlatDerivAt.add`,
  `ContDiff.IsFlatDerivAt.sub`, `ContDiff.IsFlatDerivAt.smul`, `ContDiff.IsFlatDerivAt.mul_left`,
  `ContDiff.IsFlatDerivAt.mul_right`, `ContDiff.IsFlatDerivAt.iteratedDeriv`,
  `ContDiff.IsFlatDerivAt.comp_diffeo`.
* `ContDiff.exists_contDiffAt_eq_pow_mul`, `ContDiff.exists_contDiffAt_eq_pow_mul_zero`,
  `ContDiff.exists_contDiffAt_eq_pow_mul_real`, `ContDiff.exists_contDiff_eq_pow_mul`,
  `ContDiff.IsFlatDerivAt.exists_bound_pow`.
* `ContDiff.exists_contDiff_iteratedDeriv_eq`, `ContDiff.exists_contDiff_real_iteratedDeriv_eq`.
* `ContDiff.hasVanishingOrderAt_pow_zero`, `ContDiff.not_isFlatDerivAt_pow_zero`,
  `ContDiff.isFlatDerivAt_zero`, `ContDiff.isFlatDerivAt_expNegInvGlue`,
  `ContDiff.exists_contDiff_isFlatDerivAt_and_ne_zero`.

## References

* Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of
  Frontal Curves in the Euclidean Plane*, arXiv:2609.14653 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff Nat unitInterval

namespace ContDiff

/-! ### 1. Vanishing order and flatness -/

section VanishingOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f : ℝ → E` has exact vanishing order `m` at `x` when all derivatives of order `< m` vanish at
`x` while the `m`-th derivative at `x` is nonzero. -/
def HasVanishingOrderAt (f : ℝ → E) (x : ℝ) (m : ℕ) : Prop :=
  (∀ k < m, iteratedDeriv k f x = 0) ∧ iteratedDeriv m f x ≠ 0

theorem hasVanishingOrderAt_def (f : ℝ → E) (x : ℝ) (m : ℕ) :
    HasVanishingOrderAt f x m ↔
      (∀ k < m, iteratedDeriv k f x = 0) ∧ iteratedDeriv m f x ≠ 0 := by
  rw [HasVanishingOrderAt]

@[simp, grind =]
theorem hasVanishingOrderAt_iff (f : ℝ → E) (x : ℝ) (m : ℕ) :
    HasVanishingOrderAt f x m ↔
      (∀ k < m, iteratedDeriv k f x = 0) ∧ iteratedDeriv m f x ≠ 0 := by
  rw [HasVanishingOrderAt]

/-- `f : ℝ → E` is flat at `x` when every iterated derivative of `f` vanishes at `x`. -/
def IsFlatDerivAt (f : ℝ → E) (x : ℝ) : Prop :=
  ∀ k : ℕ, iteratedDeriv k f x = 0

theorem isFlatDerivAt_def (f : ℝ → E) (x : ℝ) :
    IsFlatDerivAt f x ↔ ∀ k : ℕ, iteratedDeriv k f x = 0 := by
  rw [IsFlatDerivAt]

@[simp, grind =]
theorem isFlatDerivAt_iff (f : ℝ → E) (x : ℝ) :
    IsFlatDerivAt f x ↔ ∀ k : ℕ, iteratedDeriv k f x = 0 := by
  rw [IsFlatDerivAt]

/-- Lower-order derivative vanishing extracted from `HasVanishingOrderAt`. -/
theorem HasVanishingOrderAt.iteratedDeriv_eq_zero {f : ℝ → E} {x : ℝ} {m k : ℕ}
    (hf : HasVanishingOrderAt f x m) (hk : k < m) : iteratedDeriv k f x = 0 :=
  hf.1 k hk

/-- Nonvanishing of the leading derivative extracted from `HasVanishingOrderAt`. -/
theorem HasVanishingOrderAt.iteratedDeriv_ne_zero {f : ℝ → E} {x : ℝ} {m : ℕ}
    (hf : HasVanishingOrderAt f x m) : iteratedDeriv m f x ≠ 0 :=
  hf.2

/-- Uniqueness of the finite vanishing order at a point. -/
theorem HasVanishingOrderAt.unique {f : ℝ → E} {x : ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasVanishingOrderAt f x m₁) (h₂ : HasVanishingOrderAt f x m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd (h₂.1 m₁ hlt) h₁.2
  · rfl
  · exact absurd (h₁.1 m₂ hgt) h₂.2

/-- Local congruence invariance of `HasVanishingOrderAt`. -/
theorem HasVanishingOrderAt.congr_eventuallyEq {f g : ℝ → E} {x : ℝ} {m : ℕ}
    (hf : HasVanishingOrderAt f x m) (hfg : f =ᶠ[𝓝 x] g) : HasVanishingOrderAt g x m :=
  ⟨fun k hk ↦ by rw [← hfg.iteratedDeriv_eq k]; exact hf.1 k hk,
    by rw [← hfg.iteratedDeriv_eq m]; exact hf.2⟩

/-- Local congruence invariance of `IsFlatDerivAt`. -/
theorem IsFlatDerivAt.congr_eventuallyEq {f g : ℝ → E} {x : ℝ}
    (hf : IsFlatDerivAt f x) (hfg : f =ᶠ[𝓝 x] g) : IsFlatDerivAt g x := fun k ↦ by
  rw [← hfg.iteratedDeriv_eq k]; exact hf k

/-- A function with finite vanishing order at `x` is not flat at `x`. -/
theorem HasVanishingOrderAt.not_isFlatDerivAt {f : ℝ → E} {x : ℝ} {m : ℕ}
    (hf : HasVanishingOrderAt f x m) : ¬ IsFlatDerivAt f x := fun hflat ↦ hf.2 (hflat m)

/-- Differentiating lowers a positive vanishing order by one. -/
theorem HasVanishingOrderAt.deriv {f : ℝ → E} {x : ℝ} {m : ℕ}
    (hf : HasVanishingOrderAt f x (m + 1)) : HasVanishingOrderAt (deriv f) x m := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [← iteratedDeriv_succ']; exact hf.1 (k + 1) (Nat.succ_lt_succ hk)
  · rw [← iteratedDeriv_succ']; exact hf.2

/-- Converse of `HasVanishingOrderAt.deriv`: vanishing at `x` plus order `m` for `deriv f`
gives order `m + 1` for `f`. -/
theorem hasVanishingOrderAt_succ_of_deriv {f : ℝ → E} {x : ℝ} {m : ℕ}
    (h0 : f x = 0) (hd : HasVanishingOrderAt (deriv f) x m) :
    HasVanishingOrderAt f x (m + 1) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · cases k with
    | zero => simpa [iteratedDeriv_zero] using h0
    | succ j => rw [iteratedDeriv_succ']; exact hd.1 j (Nat.lt_of_succ_lt_succ hk)
  · rw [iteratedDeriv_succ']; exact hd.2

/-- Equivalence characterizing vanishing order `m + 1` via `f x = 0` and `deriv f`. -/
theorem hasVanishingOrderAt_succ_iff_deriv {f : ℝ → E} {x : ℝ} {m : ℕ} :
    HasVanishingOrderAt f x (m + 1) ↔ f x = 0 ∧ HasVanishingOrderAt (deriv f) x m :=
  ⟨fun h ↦ ⟨by simpa [iteratedDeriv_zero] using h.1 0 (Nat.zero_lt_succ m), h.deriv⟩,
    fun ⟨h0, hd⟩ ↦ hasVanishingOrderAt_succ_of_deriv h0 hd⟩

/-- Negation preserves finite vanishing order. -/
theorem HasVanishingOrderAt.neg {f : ℝ → E} {x : ℝ} {m : ℕ}
    (hf : HasVanishingOrderAt f x m) : HasVanishingOrderAt (fun t ↦ -f t) x m :=
  ⟨fun k hk ↦ by rw [iteratedDeriv_fun_neg, hf.1 k hk, neg_zero],
    by rw [iteratedDeriv_fun_neg]; exact neg_ne_zero.mpr hf.2⟩

/-- Multiplying by a nonzero scalar preserves finite vanishing order. -/
theorem HasVanishingOrderAt.const_smul {f : ℝ → E} {x c : ℝ} {m : ℕ} (hc : c ≠ 0)
    (hf : HasVanishingOrderAt f x m) : HasVanishingOrderAt (fun t ↦ c • f t) x m :=
  ⟨fun k hk ↦ by rw [iteratedDeriv_fun_const_smul_field, hf.1 k hk, smul_zero],
    by rw [iteratedDeriv_fun_const_smul_field]; exact smul_ne_zero hc hf.2⟩

/-- Scalar multiplication by a nonzero real constant preserves vanishing order of `ℝ → ℝ`. -/
theorem HasVanishingOrderAt.const_mul {f : ℝ → ℝ} {x c : ℝ} {m : ℕ} (hc : c ≠ 0)
    (hf : HasVanishingOrderAt f x m) : HasVanishingOrderAt (fun t ↦ c * f t) x m :=
  hf.const_smul hc

private lemma iteratedDeriv_smul_apply {g : ℝ → ℝ} {f : ℝ → E} {x : ℝ} {n : ℕ}
    (hg : ContDiffAt ℝ n g x) (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun t ↦ g t • f t) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) • iteratedDeriv i g x • iteratedDeriv (n - i) f x := by
  have h := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ
    hg.contDiffWithinAt hf.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at h
  change iteratedDeriv n (g • f) x = _
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul]

private lemma iteratedDeriv_smul_of_vanish {g : ℝ → ℝ} {f : ℝ → E} {x : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x)
    (hvan : ∀ k < m, iteratedDeriv k f x = 0) :
    (∀ k < m, iteratedDeriv k (fun t ↦ g t • f t) x = 0) ∧
      iteratedDeriv m (fun t ↦ g t • f t) x = g x • iteratedDeriv m f x := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [iteratedDeriv_smul_apply (hg.of_le (by simp)) (hf.of_le (by simp))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hvan (k - i) (Nat.lt_of_le_of_lt (Nat.sub_le k i) hk), smul_zero, smul_zero]
  · rw [iteratedDeriv_smul_apply (hg.of_le (by simp)) (hf.of_le (by simp)),
      Finset.sum_eq_single 0]
    · simp [iteratedDeriv_zero]
    · intro i hi h0
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      have hlt : m - i < m := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero h0)
      rw [hvan (m - i) hlt, smul_zero, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

/-- Multiplying on the left by a smooth scalar function `g` with `g x ≠ 0` preserves exact
vanishing order at `x`. -/
theorem HasVanishingOrderAt.smul_left {g : ℝ → ℝ} {f : ℝ → E} {x : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x) (hgx : g x ≠ 0) :
    HasVanishingOrderAt (fun t ↦ g t • f t) x m ↔ HasVanishingOrderAt f x m := by
  constructor
  · intro hgf
    have hinv : ContDiffAt ℝ ∞ (fun t ↦ (g t)⁻¹) x := hg.inv hgx
    have hgf_cd : ContDiffAt ℝ ∞ (fun t ↦ g t • f t) x := hg.smul hf
    have heq : (fun t ↦ (g t)⁻¹ • (g t • f t)) =ᶠ[𝓝 x] f := by
      filter_upwards [hg.continuousAt.eventually_ne hgx] with t ht
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    have h := iteratedDeriv_smul_of_vanish hinv hgf_cd hgf.1
    refine HasVanishingOrderAt.congr_eventuallyEq ?_ heq
    exact ⟨h.1, by rw [h.2]; exact smul_ne_zero (inv_ne_zero hgx) hgf.2⟩
  · intro hfm
    have h := iteratedDeriv_smul_of_vanish hg hf hfm.1
    exact ⟨h.1, by rw [h.2]; exact smul_ne_zero hgx hfm.2⟩

/-- Product rule for vanishing order of smooth real functions, together with the exact leading
derivative formula `(f * g)^(m + n)(x) = C(m + n, m) * f^(m)(x) * g^(n)(x)`. -/
theorem HasVanishingOrderAt.mul {f g : ℝ → ℝ} {x : ℝ} {m n : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hfm : HasVanishingOrderAt f x m) (hgn : HasVanishingOrderAt g x n) :
    HasVanishingOrderAt (fun t ↦ f t * g t) x (m + n) ∧
      iteratedDeriv (m + n) (fun t ↦ f t * g t) x =
        ((m + n).choose m : ℝ) * iteratedDeriv m f x * iteratedDeriv n g x := by
  have hlead : iteratedDeriv (m + n) (fun t ↦ f t * g t) x =
      ((m + n).choose m : ℝ) * iteratedDeriv m f x * iteratedDeriv n g x := by
    change iteratedDeriv (m + n) (f * g) x = _
    rw [iteratedDeriv_mul (hf.of_le (by simp)) (hg.of_le (by simp)), Finset.sum_eq_single m]
    · rw [Nat.add_sub_cancel_left]
    · intro i hi him
      have hi' : i < m + n + 1 := Finset.mem_range.mp hi
      rcases lt_or_gt_of_ne him with hlt | hgt
      · rw [hfm.1 i hlt]; ring
      · have hsub : m + n - i < n := by omega
        rw [hgn.1 (m + n - i) hsub]; ring
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  refine ⟨⟨fun k hk ↦ ?_, ?_⟩, hlead⟩
  · change iteratedDeriv k (f * g) x = 0
    rw [iteratedDeriv_mul (hf.of_le (by simp)) (hg.of_le (by simp))]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    by_cases him : i < m
    · rw [hfm.1 i him]; ring
    · have hsub : k - i < n := by omega
      rw [hgn.1 (k - i) hsub]; ring
  · rw [hlead]
    have hch : (((m + n).choose m : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m n)).ne'
    exact mul_ne_zero (mul_ne_zero hch hfm.2) hgn.2

private lemma orderedFinpartition_eq_atomic_of_length_eq {m : ℕ} (c : OrderedFinpartition m)
    (hlen : c.length = m) : c = OrderedFinpartition.atomic m := by
  have hsum : ∑ i : Fin c.length, c.partSize i = m := by
    have hcard := Fintype.card_congr (Equiv.ofBijective
      (fun p : Σ i : Fin c.length, Fin (c.partSize i) ↦ c.emb p.1 p.2)
      ⟨c.emb_injective, fun j ↦ c.exists_inverse j⟩)
    simpa [Fintype.card_sigma] using hcard
  have hsize : ∀ i : Fin c.length, c.partSize i = 1 := by
    intro i
    by_contra hne
    have hge : 2 ≤ c.partSize i := by have := c.partSize_pos i; omega
    have h1 : ∀ j : Fin c.length, 1 ≤ c.partSize j := fun j ↦ c.partSize_pos j
    have hlt : ∑ _ : Fin c.length, (1 : ℕ) < ∑ j : Fin c.length, c.partSize j :=
      Finset.sum_lt_sum (fun j _ ↦ h1 j) ⟨i, Finset.mem_univ i, hge⟩
    simp [hlen] at hlt
    omega
  have hmax : ∀ i : Fin c.length,
      c.emb i ⟨c.partSize i - 1, Nat.sub_one_lt_of_lt (c.partSize_pos i)⟩ = ⟨i.val, by omega⟩ := by
    let g : Fin c.length → Fin m :=
      fun i ↦ c.emb i ⟨c.partSize i - 1, Nat.sub_one_lt_of_lt (c.partSize_pos i)⟩
    let g' : Fin m → Fin m := fun k ↦ g (k.cast hlen.symm)
    have hstrict : StrictMono g' := fun a b hab ↦ c.parts_strictMono hab
    have hge : ∀ (n : ℕ) (hn : n < m), n ≤ (g' ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hn' : n < m := Nat.lt_of_succ_lt hn
        have hlt : (g' ⟨n, hn'⟩).val < (g' ⟨n + 1, hn⟩).val :=
          hstrict (Nat.lt_succ_self n)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') hlt)
    have hle : ∀ (d : ℕ) (j : Fin m), m - 1 - j.val = d → (g' j).val ≤ j.val := by
      intro d
      induction d with
      | zero =>
        intro j hd
        have hjlt := j.isLt
        have hgjlt := (g' j).isLt
        omega
      | succ d ih =>
        intro j hd
        have hjlt := j.isLt
        have hj1 : j.val + 1 < m := by omega
        let j' : Fin m := ⟨j.val + 1, hj1⟩
        have hstep : (g' j).val < (g' j').val := hstrict (Nat.lt_succ_self j.val)
        have hih : (g' j').val ≤ j.val + 1 := ih j' (by dsimp [j']; omega)
        omega
    intro i
    have hi_lt : i.val < m := by omega
    let k : Fin m := ⟨i.val, hi_lt⟩
    have hk_eq : g' k = k := Fin.ext (le_antisymm (hle (m - 1 - k.val) k rfl) (hge k.val hi_lt))
    have hcast_k : k.cast hlen.symm = i := rfl
    simpa only [g', hcast_k] using hk_eq
  cases c with
  | mk len ps ps_pos emb emb_mono parts_mono disj cov =>
    dsimp only at hlen hsize hmax
    subst hlen
    have hps_eq : ps = fun _ ↦ 1 := funext hsize
    subst hps_eq
    have hemb_eq : emb = fun i _ ↦ i := by
      funext i j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst hj
      exact hmax i
    subst hemb_eq
    rfl

private lemma iteratedDeriv_comp_of_vanish {f : ℝ → E} {ψ : ℝ → ℝ} {x₀ : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f (ψ x₀)) (hψ : ContDiffAt ℝ ∞ ψ x₀)
    (hvan : ∀ k < m, iteratedDeriv k f (ψ x₀) = 0) :
    (∀ k < m, iteratedDeriv k (f ∘ ψ) x₀ = 0) ∧
      iteratedDeriv m (f ∘ ψ) x₀ = (deriv ψ x₀) ^ m • iteratedDeriv m f (ψ x₀) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition (hf.of_le (by simp))
      (hψ.of_le (by simp)) le_rfl]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [hvan c.length (lt_of_le_of_lt c.length_le hk), smul_zero]
  · rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition (hf.of_le (by simp))
      (hψ.of_le (by simp)) le_rfl, Finset.sum_eq_single (OrderedFinpartition.atomic m)]
    · simp [iteratedDeriv_one]
    · intro c _ hne
      have hlt : c.length < m := lt_of_le_of_ne c.length_le fun heq ↦
        hne (orderedFinpartition_eq_atomic_of_length_eq c heq)
      rw [hvan c.length hlt, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Diffeomorphism invariance of finite vanishing order**: precomposing a smooth map `f : ℝ → E`
with a smooth `ψ : ℝ → ℝ` having `deriv ψ x₀ ≠ 0` preserves exact vanishing order `m`. -/
theorem HasVanishingOrderAt.comp_diffeo {f : ℝ → E} {ψ : ℝ → ℝ} {x₀ : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f (ψ x₀)) (hψ : ContDiffAt ℝ ∞ ψ x₀) (hψ' : _root_.deriv ψ x₀ ≠ 0) :
    HasVanishingOrderAt (f ∘ ψ) x₀ m ↔ HasVanishingOrderAt f (ψ x₀) m := by
  constructor
  · intro hcomp
    have hvan : ∀ k < m, iteratedDeriv k f (ψ x₀) = 0 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hstep := (iteratedDeriv_comp_of_vanish hf hψ
          (fun j hj ↦ ih j hj (lt_trans hj hk))).2
        have hzero : (_root_.deriv ψ x₀) ^ k • iteratedDeriv k f (ψ x₀) = 0 :=
          hstep.symm.trans (hcomp.1 k hk)
        exact (smul_eq_zero.mp hzero).resolve_left (pow_ne_zero k hψ')
    have hlead := (iteratedDeriv_comp_of_vanish hf hψ hvan).2
    refine ⟨hvan, fun h0 ↦ hcomp.2 ?_⟩
    rw [hlead, h0, smul_zero]
  · intro hfm
    have h := iteratedDeriv_comp_of_vanish hf hψ hfm.1
    exact ⟨h.1, by rw [h.2]; exact smul_ne_zero (pow_ne_zero m hψ') hfm.2⟩

/-- Flatness is closed under addition for smooth functions. -/
theorem IsFlatDerivAt.add {f g : ℝ → E} {x : ℝ}
    (hf_cd : ContDiffAt ℝ ∞ f x) (hg_cd : ContDiffAt ℝ ∞ g x)
    (hf : IsFlatDerivAt f x) (hg : IsFlatDerivAt g x) :
    IsFlatDerivAt (fun t ↦ f t + g t) x := fun k ↦ by
  change iteratedDeriv k (f + g) x = 0
  rw [iteratedDeriv_add (hf_cd.of_le (by simp)) (hg_cd.of_le (by simp)), hf k, hg k, add_zero]

/-- Flatness is closed under subtraction for smooth functions. -/
theorem IsFlatDerivAt.sub {f g : ℝ → E} {x : ℝ}
    (hf_cd : ContDiffAt ℝ ∞ f x) (hg_cd : ContDiffAt ℝ ∞ g x)
    (hf : IsFlatDerivAt f x) (hg : IsFlatDerivAt g x) :
    IsFlatDerivAt (fun t ↦ f t - g t) x := fun k ↦ by
  change iteratedDeriv k (f - g) x = 0
  rw [iteratedDeriv_sub (hf_cd.of_le (by simp)) (hg_cd.of_le (by simp)), hf k, hg k, sub_zero]

/-- Flatness is preserved under multiplication by any smooth scalar function on the left. -/
theorem IsFlatDerivAt.smul {g : ℝ → ℝ} {f : ℝ → E} {x : ℝ}
    (hg_cd : ContDiffAt ℝ ∞ g x) (hf_cd : ContDiffAt ℝ ∞ f x)
    (hf : IsFlatDerivAt f x) : IsFlatDerivAt (fun t ↦ g t • f t) x := fun k ↦ by
  rw [iteratedDeriv_smul_apply (hg_cd.of_le (by simp)) (hf_cd.of_le (by simp))]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hf (k - i), smul_zero, smul_zero]

/-- Flatness of a real-valued function is preserved under left multiplication by any smooth map. -/
theorem IsFlatDerivAt.mul_left {g f : ℝ → ℝ} {x : ℝ}
    (hg_cd : ContDiffAt ℝ ∞ g x) (hf_cd : ContDiffAt ℝ ∞ f x)
    (hf : IsFlatDerivAt f x) : IsFlatDerivAt (fun t ↦ g t * f t) x :=
  hf.smul hg_cd hf_cd

/-- Flatness of a real-valued function is preserved under right multiplication by any smooth map. -/
theorem IsFlatDerivAt.mul_right {f g : ℝ → ℝ} {x : ℝ}
    (hf_cd : ContDiffAt ℝ ∞ f x) (hg_cd : ContDiffAt ℝ ∞ g x)
    (hf : IsFlatDerivAt f x) : IsFlatDerivAt (fun t ↦ f t * g t) x := by
  have heq : (fun t ↦ f t * g t) = fun t ↦ g t * f t := funext fun t ↦ mul_comm (f t) (g t)
  rw [heq]; exact hf.mul_left hg_cd hf_cd

/-- Every iterated derivative of a flat function is again flat. -/
theorem IsFlatDerivAt.iteratedDeriv {f : ℝ → E} {x : ℝ} (hf : IsFlatDerivAt f x) (k : ℕ) :
    IsFlatDerivAt (_root_.iteratedDeriv k f) x := by
  intro j
  have hshift : _root_.iteratedDeriv j (_root_.iteratedDeriv k f) x =
      _root_.iteratedDeriv (j + k) f x := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  rw [hshift]
  exact hf (j + k)

/-- Smooth pullback preserves flatness at `x₀` (no nondegeneracy of `deriv ψ x₀` is needed). -/
theorem IsFlatDerivAt.comp_diffeo {f : ℝ → E} {ψ : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hψ : ContDiffAt ℝ ∞ ψ x₀) (hxy : ψ x₀ = y₀) (hf_cd : ContDiffAt ℝ ∞ f y₀)
    (hf : IsFlatDerivAt f y₀) : IsFlatDerivAt (f ∘ ψ) x₀ := by
  subst hxy
  intro k
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition (hf_cd.of_le (by simp))
    (hψ.of_le (by simp)) le_rfl]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [hf c.length, smul_zero]

end VanishingOrder

/-! ### 2. One-dimensional smooth Hadamard vanishing-order factorization -/

section HadamardFactorization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma contDiffOn_iteratedDeriv_of_isOpen {f : ℝ → E} {U : Set ℝ} {n : ℕ∞} {m : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ((n + m : ℕ∞) : ℕ∞ω) f U) :
    ContDiffOn ℝ n (iteratedDeriv m f) U := by
  have hfF : ContDiffOn ℝ n (iteratedFDeriv ℝ m f) U := fun x hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (m := (n : ℕ∞ω)) (i := m) (by norm_cast)).contDiffWithinAt
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) E).symm.contDiff.comp_contDiffOn
    hfF).congr fun _ _ ↦ rfl

omit [CompleteSpace E] in
private lemma hadamardQuotient_contDiffOn {f : ℝ → E} {U : Set ℝ} {x₀ : ℝ} {n : ℕ∞} {m : ℕ}
    (hU : IsOpen U) (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t * (x - x₀) ∈ U)
    (hf : ContDiffOn ℝ ((n + m : ℕ∞) : ℕ∞ω) f U) :
    ContDiffOn ℝ n (fun x ↦
      ((m - 1)! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) •
        iteratedDeriv m f (x₀ + t * (x - x₀))) U := by
  have hDm : ContDiffOn ℝ n (iteratedDeriv m f) U := contDiffOn_iteratedDeriv_of_isOpen hU hf
  let Φ : ℝ × ℝ → ℝ := fun p ↦ x₀ + p.2 * (p.1 - x₀)
  have hΦ : ContDiff ℝ ∞ Φ := by fun_prop
  have hW_open : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ.continuous
  have hF : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ iteratedDeriv m f (Φ p)) (Φ ⁻¹' U) :=
    hDm.comp (hΦ.contDiffOn.of_le (by simp)) fun _ hp ↦ hp
  have hweight : Integrable (fun t : I ↦ (1 - (t : ℝ)) ^ (m - 1)) (volume : Measure I) :=
    (by fun_prop : Continuous fun t : I ↦ (1 - (t : ℝ)) ^ (m - 1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : ContDiffOn ℝ n
      (fun x ↦ ∫ t : I, ((1 - (t : ℝ)) ^ (m - 1)) • iteratedDeriv m f (Φ (x, t))) U :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I)) hweight
      continuous_subtypeVal hW_open hF (fun x hx t ↦ hstar x hx t.val t.property)
  refine (hint.const_smul ((m - 1)! : ℝ)⁻¹).congr fun x _ ↦ ?_
  congr 1
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]

private lemma hadamard_factor_formula {f : ℝ → E} {U : Set ℝ} {x₀ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hU : IsOpen U) (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t * (x - x₀) ∈ U)
    (hf : ContDiffOn ℝ m f U) (hvan : ∀ k < m, iteratedDeriv k f x₀ = 0)
    {x : ℝ} (hx : x ∈ U) :
    f x = (x - x₀) ^ m • (((m - 1)! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ (m - 1) • iteratedDeriv m f (x₀ + t * (x - x₀))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := r) (f := f) (x := x₀) (y := x - x₀)
    fun t ht ↦ hf.contDiffAt (hU.mem_nhds (hstar x hx t ht))
  rw [add_sub_cancel] at hT
  have hsum : ∑ k ∈ Finset.range (r + 1),
      (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀ (fun _ ↦ x - x₀) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hvan k (Finset.mem_range.mp hk),
      smul_zero, smul_zero]
  rw [hsum, zero_add] at hT
  have hcongr : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) f (x₀ + t • (x - x₀)) (fun _ ↦ x - x₀)) =
      (x - x₀) ^ (r + 1) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ r • iteratedDeriv (r + 1) f (x₀ + t * (x - x₀)) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, smul_comm]
  rw [hT, hcongr, Nat.add_sub_cancel, smul_comm]

private lemma ball_star_shaped (x₀ : ℝ) {δ : ℝ} :
    ∀ x ∈ Metric.ball x₀ δ, ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t * (x - x₀) ∈ Metric.ball x₀ δ :=
  fun x hx t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
    have hsub : x₀ + t * (x - x₀) - x₀ = t * (x - x₀) := by ring
    rw [hsub, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hx

/-- **One-dimensional local smooth Hadamard factorization**: if `f : ℝ → E` (with complete `E`) is
smooth at `x₀` and all derivatives of order `< m` vanish at `x₀`, then near `x₀` one has
`f x = (x - x₀) ^ m • g x` for a smooth `g : ℝ → E` with
`g x₀ = (m!)⁻¹ • iteratedDeriv m f x₀` and `deriv g x₀ = ((m + 1)!)⁻¹ • iteratedDeriv (m + 1) f x₀`.
-/
theorem exists_contDiffAt_eq_pow_mul {f : ℝ → E} {x₀ : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f x₀) (hvan : ∀ k < m, iteratedDeriv k f x₀ = 0) :
    ∃ g : ℝ → E, ContDiffAt ℝ ∞ g x₀ ∧
      (∀ᶠ x in 𝓝 x₀, f x = (x - x₀) ^ m • g x) ∧
      g x₀ = (m ! : ℝ)⁻¹ • iteratedDeriv m f x₀ ∧
      deriv g x₀ = ((m + 1)! : ℝ)⁻¹ • iteratedDeriv (m + 1) f x₀ := by
  cases m with
  | zero =>
    refine ⟨f, hf, Eventually.of_forall fun x ↦ by simp,
      by simp [iteratedDeriv_zero], by simp [iteratedDeriv_one]⟩
  | succ r =>
    let g : ℝ → E := fun x ↦
      (r ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ r • iteratedDeriv (r + 1) f (x₀ + t * (x - x₀))
    have hg_cd : ContDiffAt ℝ ∞ g x₀ := by
      refine contDiffAt_infty.mpr fun k ↦ ?_
      obtain ⟨U, hU_nhds, hU_cd⟩ :=
        hf.contDiffOn (m := ((k + (r + 1) : ℕ) : ℕ∞ω)) (by simp) (by intro h; norm_cast at h)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
      have hB_cd : ContDiffOn ℝ (((k : ℕ∞) + (r + 1) : ℕ∞) : ℕ∞ω) f (Metric.ball x₀ δ) :=
        (hU_cd.mono hball).of_le (by norm_cast)
      have hcd := hadamardQuotient_contDiffOn (x₀ := x₀) (n := k) (m := r + 1)
        Metric.isOpen_ball (ball_star_shaped x₀) hB_cd
      simpa [g] using hcd.contDiffAt (Metric.ball_mem_nhds x₀ hδ)
    have hfac : f =ᶠ[𝓝 x₀] fun x ↦ (x - x₀) ^ (r + 1) • g x := by
      obtain ⟨U, hU_nhds, hU_cd⟩ :=
        hf.contDiffOn (m := ((r + 1 : ℕ) : ℕ∞ω)) (by simp) (by intro h; norm_cast at h)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
      simpa [g] using hadamard_factor_formula (Nat.succ_pos r) Metric.isOpen_ball
        (ball_star_shaped x₀) (hU_cd.mono hball) hvan hx
    have hg0 : g x₀ = ((r + 1)! : ℝ)⁻¹ • iteratedDeriv (r + 1) f x₀ := by
      have h := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (a := x₀) (r + 1) 0
        (hg_cd.of_le (by simp))
      rw [add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedDeriv_zero] at h
      rw [← h, hfac.iteratedDeriv_eq (r + 1)]
    have hdg0 : deriv g x₀ = ((r + 2)! : ℝ)⁻¹ • iteratedDeriv (r + 2) f x₀ := by
      have h := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (a := x₀) (r + 1) 1
        (hg_cd.of_le (by simp))
      rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one] at h
      rw [← h, hfac.iteratedDeriv_eq (r + 2)]
    exact ⟨g, hg_cd, hfac, hg0, hdg0⟩

/-- Specialization of `ContDiff.exists_contDiffAt_eq_pow_mul` at the origin `x₀ = 0`. -/
theorem exists_contDiffAt_eq_pow_mul_zero' {f : ℝ → E} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f 0) (hvan : ∀ k < m, iteratedDeriv k f 0 = 0) :
    ∃ g : ℝ → E, ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), f x = x ^ m • g x) ∧
      g 0 = (m ! : ℝ)⁻¹ • iteratedDeriv m f 0 ∧
      deriv g 0 = ((m + 1)! : ℝ)⁻¹ • iteratedDeriv (m + 1) f 0 := by
  simpa only [sub_zero] using exists_contDiffAt_eq_pow_mul hf hvan

/-- Scalar specialization of `ContDiff.exists_contDiffAt_eq_pow_mul` at `x₀ = 0`. -/
theorem exists_contDiffAt_eq_pow_mul_real {f : ℝ → ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f 0) (hvan : ∀ k < m, iteratedDeriv k f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), f x = x ^ m * g x) ∧
      g 0 = (m ! : ℝ)⁻¹ * iteratedDeriv m f 0 ∧
      deriv g 0 = ((m + 1)! : ℝ)⁻¹ * iteratedDeriv (m + 1) f 0 := by
  simpa only [smul_eq_mul] using exists_contDiffAt_eq_pow_mul_zero' hf hvan

/-- **Global one-dimensional smooth Hadamard factorization**: if `f : ℝ → E` (with complete `E`) is
globally smooth and all derivatives of order `< m` vanish at `0`, then `f x = x ^ m • g x` for all
`x : ℝ` with a globally smooth `g : ℝ → E` satisfying `g 0 = (m!)⁻¹ • iteratedDeriv m f 0`. -/
theorem exists_contDiff_eq_pow_mul {f : ℝ → E} {m : ℕ}
    (hf : ContDiff ℝ ∞ f) (hvan : ∀ k < m, iteratedDeriv k f 0 = 0) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ (∀ x : ℝ, f x = x ^ m • g x) ∧
      g 0 = (m ! : ℝ)⁻¹ • iteratedDeriv m f 0 := by
  cases m with
  | zero =>
    exact ⟨f, hf, fun x ↦ by simp, by simp [iteratedDeriv_zero]⟩
  | succ r =>
    let g : ℝ → E := fun x ↦
      (r ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ r • iteratedDeriv (r + 1) f (t * x)
    have hg_cd : ContDiff ℝ ∞ g := by
      have htop : ContDiffOn ℝ (((⊤ : ℕ∞) + (r + 1) : ℕ∞) : ℕ∞ω) f Set.univ := by
        simpa using hf.contDiffOn
      have hcd := hadamardQuotient_contDiffOn (x₀ := 0) (U := Set.univ) (n := ⊤) (m := r + 1)
        isOpen_univ (fun _ _ _ _ ↦ trivial) htop
      rw [contDiffOn_univ] at hcd
      simpa [g] using hcd
    have hfac : ∀ x : ℝ, f x = x ^ (r + 1) • g x := fun x ↦ by
      simpa [g] using hadamard_factor_formula (x₀ := 0) (U := Set.univ) (Nat.succ_pos r)
        isOpen_univ (fun _ _ _ _ ↦ trivial) (hf.contDiffOn.of_le (by simp)) hvan (Set.mem_univ x)
    have hg0 : g 0 = ((r + 1)! : ℝ)⁻¹ • iteratedDeriv (r + 1) f 0 := by
      have h := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (a := (0 : ℝ)) (r + 1) 0
        (hg_cd.contDiffAt.of_le (by simp))
      simp only [sub_zero, add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        iteratedDeriv_zero] at h
      rw [← h, show (fun z : ℝ ↦ z ^ (r + 1) • g z) = f from funext fun z ↦ (hfac z).symm]
    exact ⟨g, hg_cd, hfac, hg0⟩

/-- **Superpolynomial local decay of flat smooth maps**: if `f : ℝ → E` is smooth and flat at `x₀`,
then for every `N : ℕ` there exists `C > 0` with `‖f x‖ ≤ C * |x - x₀| ^ N` near `x₀`. -/
theorem IsFlatDerivAt.exists_bound_pow {f : ℝ → E} {x₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f x₀) (hflat : IsFlatDerivAt f x₀) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ‖f x‖ ≤ C * |x - x₀| ^ N := by
  obtain ⟨g, hg_cd, hfac, hg0, -⟩ := exists_contDiffAt_eq_pow_mul hf (fun k _ ↦ hflat k)
  refine ⟨1, zero_lt_one, ?_⟩
  have hsmall : ∀ᶠ x in 𝓝 x₀, ‖g x‖ < 1 := by
    have hcont : ContinuousAt (fun x ↦ ‖g x‖) x₀ := hg_cd.continuousAt.norm
    have hval : ‖g x₀‖ = 0 := by rw [hg0, hflat N, smul_zero, norm_zero]
    exact hcont.eventually (gt_mem_nhds (by linarith : ‖g x₀‖ < 1))
  filter_upwards [hfac, hsmall] with x hx hgx
  rw [hx, norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hgx.le (pow_nonneg (abs_nonneg _) N)

end HadamardFactorization

/-! ### 3. One-dimensional Borel's lemma -/

section BorelLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def borelBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma exists_bound_iteratedDeriv_borelBump (k : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ x : ℝ, |iteratedDeriv k borelBump x| ≤ M := by
  have hcont : Continuous (iteratedDeriv k borelBump) :=
    (borelBump.contDiff (n := ⊤)).continuous_iteratedDeriv k (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, le_max_right C 1, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ) 1
  · have hCx : |iteratedDeriv k borelBump x| ≤ C := by
      simpa [Real.norm_eq_abs] using hC x hx
    exact hCx.trans (le_max_left C 1)
  · have hzero : (borelBump : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) := by
      have hopen : IsOpen (Metric.closedBall (0 : ℝ) 1)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
      exact borelBump.zero_of_le_dist (by simpa [borelBump] using hy.le)
    rw [hzero.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero, abs_zero]
    exact zero_le_one.trans (le_max_right C 1)

private noncomputable def bumpDerivBound (k : ℕ) : ℝ :=
  (exists_bound_iteratedDeriv_borelBump k).choose

private lemma one_le_bumpDerivBound (k : ℕ) : 1 ≤ bumpDerivBound k :=
  (exists_bound_iteratedDeriv_borelBump k).choose_spec.1

private lemma abs_iteratedDeriv_borelBump_le (k : ℕ) (x : ℝ) :
    |iteratedDeriv k borelBump x| ≤ bumpDerivBound k :=
  (exists_bound_iteratedDeriv_borelBump k).choose_spec.2 x

private noncomputable def borelScale (a : ℕ → E) (n : ℕ) : ℝ :=
  max 1 (2 ^ n * ‖a n‖ * (∑ k ∈ Finset.range n,
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * bumpDerivBound (k - j)))

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma one_le_borelScale (a : ℕ → E) (n : ℕ) : 1 ≤ borelScale a n :=
  le_max_left _ _

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma borelScale_pos (a : ℕ → E) (n : ℕ) : 0 < borelScale a n :=
  lt_of_lt_of_le zero_lt_one (one_le_borelScale a n)

private noncomputable def borelScalarTerm (a : ℕ → E) (n : ℕ) (x : ℝ) : ℝ :=
  ((n ! : ℝ)⁻¹ * x ^ n) * borelBump (borelScale a n * x)

private noncomputable def borelTerm (a : ℕ → E) (n : ℕ) (x : ℝ) : E :=
  borelScalarTerm a n x • a n

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma contDiff_borelScalarTerm (a : ℕ → E) (n : ℕ) :
    ContDiff ℝ ∞ (borelScalarTerm a n) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ (n ! : ℝ)⁻¹ * x ^ n) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ borelBump (borelScale a n * x)) :=
    (borelBump.contDiff (n := ⊤)).comp (by fun_prop)
  exact h1.mul h2

omit [CompleteSpace E] in
private lemma contDiff_borelTerm (a : ℕ → E) (n : ℕ) : ContDiff ℝ ∞ (borelTerm a n) :=
  (contDiff_borelScalarTerm a n).smul contDiff_const

omit [CompleteSpace E] in
private lemma iteratedDeriv_borelTerm_zero (a : ℕ → E) (n k : ℕ) :
    iteratedDeriv k (borelTerm a n) 0 = if k = n then a n else 0 := by
  have hbump :
      (fun x : ℝ ↦ borelBump (borelScale a n * x)) =ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ borelScale a n * x) 0 := by fun_prop
    have hmem : Metric.ball (0 : ℝ) borelBump.rIn ∈ 𝓝 (borelScale a n * 0) := by
      rw [mul_zero]; exact Metric.ball_mem_nhds 0 borelBump.rIn_pos
    filter_upwards [hcont.preimage_mem_nhds hmem] with x hx
    exact borelBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have heq : borelTerm a n =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ ((n ! : ℝ)⁻¹ * x ^ n) • a n := by
    filter_upwards [hbump] with x hx
    simp only [borelTerm, borelScalarTerm, hx, mul_one]
  have hmon : ContDiff ℝ ∞ (fun x : ℝ ↦ (n ! : ℝ)⁻¹ * x ^ n) := by fun_prop
  rw [heq.iteratedDeriv_eq k, iteratedDeriv_smul_const (hmon.contDiffAt.of_le (by simp)),
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with hkn
  · subst hkn
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
  · simp

omit [CompleteSpace E] in
private lemma norm_iteratedDeriv_borelTerm_le (a : ℕ → E) {n k : ℕ} (hk : k < n) (x : ℝ) :
    ‖iteratedDeriv k (borelTerm a n) x‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  set lam := borelScale a n
  have hlam1 : 1 ≤ lam := one_le_borelScale a n
  have hlam_pos : 0 < lam := borelScale_pos a n
  by_cases hx : lam * |x| ≥ 1
  · by_cases hgt : 1 < lam * |x|
    · have hzero : borelTerm a n =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : E)) := by
        have hcont : ContinuousAt (fun y : ℝ ↦ lam * |y|) x := by fun_prop
        filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with y hy
        have hdist : borelBump.rOut ≤ Dist.dist (lam * y) 0 := by
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlam_pos]
          exact hy.le
        have hb0 : borelBump (borelScale a n * y) = 0 := borelBump.zero_of_le_dist hdist
        simp [borelTerm, borelScalarTerm, hb0]
      rw [hzero.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero, norm_zero]
      positivity
    · have hcont : Continuous (fun y ↦ ‖iteratedDeriv k (borelTerm a n) y‖) :=
        ((contDiff_borelTerm a n).continuous_iteratedDeriv k (by simp)).norm
      have hEq : lam * |x| = 1 := le_antisymm (not_lt.mp hgt) hx
      have hseq : Tendsto (fun m : ℕ ↦ (1 + ((m : ℝ) + 1)⁻¹) * x) atTop (𝓝 x) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hinv
        simpa using h1.mul tendsto_const_nhds
      have hzero_seq : ∀ m : ℕ, ‖iteratedDeriv k (borelTerm a n)
          ((1 + ((m : ℝ) + 1)⁻¹) * x)‖ = 0 := fun m ↦ by
        have hgt_m : 1 < lam * |(1 + ((m : ℝ) + 1)⁻¹) * x| := by
          have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ((m : ℝ) + 1)⁻¹),
            ← mul_assoc, mul_comm lam, mul_assoc, hEq, mul_one]
          linarith
        have hzero : borelTerm a n =ᶠ[𝓝 ((1 + ((m : ℝ) + 1)⁻¹) * x)] (fun _ : ℝ ↦ (0 : E)) := by
          have hc : ContinuousAt (fun y : ℝ ↦ lam * |y|) ((1 + ((m : ℝ) + 1)⁻¹) * x) := by fun_prop
          filter_upwards [hc.eventually (lt_mem_nhds hgt_m)] with y hy
          have hdist : borelBump.rOut ≤ Dist.dist (lam * y) 0 := by
            rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlam_pos]
            exact hy.le
          have hb0 : borelBump (borelScale a n * y) = 0 := borelBump.zero_of_le_dist hdist
          simp [borelTerm, borelScalarTerm, hb0]
        rw [hzero.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero, norm_zero]
      have hlim : Tendsto (fun m : ℕ ↦ ‖iteratedDeriv k (borelTerm a n)
          ((1 + ((m : ℝ) + 1)⁻¹) * x)‖) atTop (𝓝 ‖iteratedDeriv k (borelTerm a n) x‖) :=
        hcont.continuousAt.tendsto.comp hseq
      simp_rw [hzero_seq] at hlim
      have h0 : ‖iteratedDeriv k (borelTerm a n) x‖ = 0 :=
        tendsto_nhds_unique hlim tendsto_const_nhds
      rw [h0]; positivity
  · push Not at hx
    have hle : |x| ≤ lam⁻¹ := by
      have h1 : lam⁻¹ * (lam * |x|) ≤ lam⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hx.le (inv_nonneg.mpr hlam_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul, mul_one] at h1
    rw [show borelTerm a n = fun y ↦ borelScalarTerm a n y • a n from rfl,
      iteratedDeriv_smul_const ((contDiff_borelScalarTerm a n).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs]
    have hmul : iteratedDeriv k (borelScalarTerm a n) x =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) *
            ((n ! : ℝ)⁻¹ * (n.descFactorial j : ℝ) * x ^ (n - j)) *
            (lam ^ (k - j) * iteratedDeriv (k - j) borelBump (lam * x)) := by
      have hf1 : ContDiff ℝ ∞ (fun y : ℝ ↦ (n ! : ℝ)⁻¹ * y ^ n) := by fun_prop
      have hf2 : ContDiff ℝ ∞ (fun y : ℝ ↦ borelBump (lam * y)) :=
        (borelBump.contDiff (n := ⊤)).comp (by fun_prop)
      change iteratedDeriv k
        ((fun y : ℝ ↦ (n ! : ℝ)⁻¹ * y ^ n) * (fun y : ℝ ↦ borelBump (lam * y))) x = _
      rw [iteratedDeriv_mul (hf1.contDiffAt.of_le (by simp)) (hf2.contDiffAt.of_le (by simp))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
        iteratedDeriv_comp_const_mul ((borelBump.contDiff (n := ⊤)).of_le (by simp)) lam]
      ring
    rw [hmul]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        |(k.choose j : ℝ) * ((n ! : ℝ)⁻¹ * (n.descFactorial j : ℝ) * x ^ (n - j)) *
            (lam ^ (k - j) * iteratedDeriv (k - j) borelBump (lam * x))| ≤
          lam⁻¹ * ((k.choose j : ℝ) * bumpDerivBound (k - j)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdesc : (n.descFactorial j : ℝ) ≤ (n ! : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_div (by omega : j ≤ n) ▸ Nat.div_le_self (n !) _)
      have hfrac : (n ! : ℝ)⁻¹ * (n.descFactorial j : ℝ) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (n ! : ℝ)), mul_one]
        exact hdesc
      have hpowx : |x| ^ (n - j) ≤ (lam⁻¹) ^ (n - j) :=
        pow_le_pow_left₀ (abs_nonneg x) hle (n - j)
      have hlam_pow : (lam⁻¹) ^ (n - j) * lam ^ (k - j) ≤ lam⁻¹ := by
        have hsub : (n - j) = (k - j) + (n - k) := by omega
        rw [hsub, pow_add, mul_assoc, mul_comm ((lam⁻¹) ^ (n - k)), ← mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow, one_mul]
        have hnk : 1 ≤ n - k := by omega
        calc (lam⁻¹) ^ (n - k) ≤ (lam⁻¹) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hlam1) hnk
          _ = lam⁻¹ := pow_one _
      have habs :
          |(k.choose j : ℝ) * ((n ! : ℝ)⁻¹ * (n.descFactorial j : ℝ) * x ^ (n - j)) *
              (lam ^ (k - j) * iteratedDeriv (k - j) borelBump (lam * x))| =
            (k.choose j : ℝ) * ((n ! : ℝ)⁻¹ * (n.descFactorial j : ℝ)) *
              (|x| ^ (n - j) * lam ^ (k - j)) *
              |iteratedDeriv (k - j) borelBump (lam * x)| := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _)), abs_of_pos hlam_pos]
        ring
      rw [habs]
      have hb := abs_iteratedDeriv_borelBump_le (k - j) (lam * x)
      have hprod1 : |x| ^ (n - j) * lam ^ (k - j) ≤ lam⁻¹ :=
        (mul_le_mul_of_nonneg_right hpowx (by positivity)).trans hlam_pow
      calc (k.choose j : ℝ) * ((n ! : ℝ)⁻¹ * (n.descFactorial j : ℝ)) *
              (|x| ^ (n - j) * lam ^ (k - j)) *
              |iteratedDeriv (k - j) borelBump (lam * x)|
          ≤ (k.choose j : ℝ) * 1 * lam⁻¹ * bumpDerivBound (k - j) := by
            gcongr
        _ = lam⁻¹ * ((k.choose j : ℝ) * bumpDerivBound (k - j)) := by ring
    have hsum_le : |∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((n ! : ℝ)⁻¹ * (n.descFactorial j : ℝ) * x ^ (n - j)) *
          (lam ^ (k - j) * iteratedDeriv (k - j) borelBump (lam * x))| ≤
        lam⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * bumpDerivBound (k - j) := by
      calc |∑ j ∈ Finset.range (k + 1), _|
          ≤ ∑ j ∈ Finset.range (k + 1), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (k + 1), lam⁻¹ * ((k.choose j : ℝ) * bumpDerivBound (k - j)) :=
            Finset.sum_le_sum hterm
        _ = lam⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * bumpDerivBound (k - j) := by
            rw [← Finset.mul_sum]
    set S := ∑ k' ∈ Finset.range n,
      ∑ j ∈ Finset.range (k' + 1), (k'.choose j : ℝ) * bumpDerivBound (k' - j)
    have hSk : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * bumpDerivBound (k - j) ≤ S := by
      refine Finset.single_le_sum
        (f := fun k' ↦ ∑ j ∈ Finset.range (k' + 1), (k'.choose j : ℝ) * bumpDerivBound (k' - j))
        (fun k' _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (Finset.mem_range.mpr hk)
      exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_bumpDerivBound _))
    have hlam_ge : 2 ^ n * ‖a n‖ * S ≤ lam := le_max_right _ _
    calc |∑ j ∈ Finset.range (k + 1), _| * ‖a n‖
        ≤ (lam⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * bumpDerivBound (k - j)) *
            ‖a n‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
      _ ≤ (lam⁻¹ * S) * ‖a n‖ := by gcongr
      _ = lam⁻¹ * ((2 ^ n * ‖a n‖ * S) * ((2 : ℝ)⁻¹ ^ n)) := by
          rw [inv_pow]
          have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2ne]
      _ ≤ lam⁻¹ * (lam * ((2 : ℝ)⁻¹ ^ n)) := by gcongr
      _ = (2 : ℝ)⁻¹ ^ n := by rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]

private lemma exists_contDiff_iteratedDeriv_eq_zero (a : ℕ → E) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ ∀ k : ℕ, iteratedDeriv k f 0 = a k := by
  let f : ℝ → E := fun x ↦ ∑' n : ℕ, borelTerm a n x
  have hbound : ∀ k : ℕ, ∀ᶠ n in (Filter.cofinite : Filter ℕ),
      ∀ x : ℝ, ‖iteratedFDeriv ℝ k (borelTerm a n) x‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    intro k
    refine Filter.eventually_cofinite.mpr ((Set.finite_le_nat k).subset fun n hn ↦ ?_)
    simp only [mem_ofPred_eq, not_forall, not_le] at hn
    obtain ⟨x, hx⟩ := hn
    by_contra hgt
    have hkn : k < n := not_le.mp hgt
    have hle := norm_iteratedDeriv_borelTerm_le a hkn x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hx
    exact (not_lt_of_ge hle) hx
  have hsum_geom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_tsum_of_eventually (v := fun _ n ↦ ((2 : ℝ)⁻¹) ^ n)
      (fun n ↦ contDiff_borelTerm a n) (fun _ _ ↦ hsum_geom) (fun k _ ↦ hbound k)
  refine ⟨f, hf_cd, fun k ↦ ?_⟩
  let T : Finset ℕ := Finset.range (k + 1)
  have hsumm : ∀ x : ℝ, Summable (fun n : ℕ ↦ borelTerm a n x) := fun x ↦ by
    refine Summable.of_norm_bounded_eventually hsum_geom ?_
    filter_upwards [hbound 0] with n hn
    simpa [norm_iteratedFDeriv_zero] using hn x
  have hsplit : f = (fun x ↦ ∑ n ∈ T, borelTerm a n x) +
      (fun x ↦ ∑' n : {n : ℕ // n ∉ T}, borelTerm a n.val x) := by
    ext x
    exact ((hsumm x).sum_add_tsum_subtype_compl T).symm
  have htail_cd : ∀ (j : ℕ) (i : {n : ℕ // n ∉ T}) (x : ℝ), (j : ℕ∞) ≤ (k : ℕ∞) →
      ‖iteratedFDeriv ℝ j (borelTerm a i.val) x‖ ≤ ((2 : ℝ)⁻¹) ^ i.val := by
    intro j i x hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hjk : j ≤ k := by exact_mod_cast hj
    have hni : k + 1 ≤ i.val := by
      have hi := i.property
      simp only [T, Finset.mem_range, not_lt] at hi
      exact hi
    exact norm_iteratedDeriv_borelTerm_le a (by omega) x
  have htail_deriv : iteratedDeriv k (fun x ↦ ∑' n : {n : ℕ // n ∉ T}, borelTerm a n.val x) 0 =
      ∑' n : {n : ℕ // n ∉ T}, iteratedDeriv k (borelTerm a n.val) 0 := by
    rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply,
      iteratedFDeriv_tsum_apply (N := (k : ℕ∞))
        (v := fun _ (i : {n : ℕ // n ∉ T}) ↦ ((2 : ℝ)⁻¹) ^ i.val)
        (fun i ↦ (contDiff_borelTerm a i.val).of_le (by simp))
        (fun _ _ ↦ hsum_geom.subtype _) htail_cd le_rfl 0]
    let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.toContinuousLinearEquiv
    change e (∑' n : {n : ℕ // n ∉ T}, iteratedFDeriv ℝ k (borelTerm a n.val) 0) = _
    rw [e.map_tsum]
    simp only [e, iteratedDeriv_eq_equiv_comp, Function.comp_apply]
    rfl
  have htail_zero : iteratedDeriv k (fun x ↦ ∑' n : {n : ℕ // n ∉ T}, borelTerm a n.val x) 0 =
    0 := by
    have hterm0 : ∀ i : {n : ℕ // n ∉ T}, iteratedDeriv k (borelTerm a i.val) 0 = 0 := fun i ↦ by
      rw [iteratedDeriv_borelTerm_zero]
      have hi := i.property
      simp only [T, Finset.mem_range, not_lt] at hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    simp [htail_deriv, hterm0]
  have hfin_cd : ContDiffAt ℝ k (fun x ↦ ∑ n ∈ T, borelTerm a n x) 0 :=
    (ContDiff.sum fun n _ ↦ (contDiff_borelTerm a n).of_le (by simp)).contDiffAt
  have htail_cont : ContDiffAt ℝ k (fun x ↦ ∑' n : {n : ℕ // n ∉ T}, borelTerm a n.val x) 0 :=
    (contDiff_tsum (N := (k : ℕ∞)) (v := fun _ (i : {n : ℕ // n ∉ T}) ↦ ((2 : ℝ)⁻¹) ^ i.val)
      (fun i ↦ (contDiff_borelTerm a i.val).of_le (by simp))
      (fun _ _ ↦ hsum_geom.subtype _) htail_cd).contDiffAt
  rw [hsplit, iteratedDeriv_add hfin_cd htail_cont, htail_zero, add_zero,
    iteratedDeriv_fun_sum (fun n _ ↦ (contDiff_borelTerm a n).contDiffAt.of_le (by simp)),
    Finset.sum_eq_single k]
  · simp [iteratedDeriv_borelTerm_zero]
  · intro n _ hnk
    rw [iteratedDeriv_borelTerm_zero]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnk
  · intro hkT; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hkT

/-- **One-dimensional Borel's lemma (Émile Borel, 1895)**: for any real Banach space `E`, any
sequence `a : ℕ → E`, and any base point `x₀ : ℝ`, there exists a globally smooth function
`f : ℝ → E` with `iteratedDeriv k f x₀ = a k` for every `k : ℕ`. -/
theorem exists_contDiff_iteratedDeriv_eq (a : ℕ → E) (x₀ : ℝ) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ ∀ k : ℕ, iteratedDeriv k f x₀ = a k := by
  obtain ⟨g, hg_cd, hg_deriv⟩ := exists_contDiff_iteratedDeriv_eq_zero a
  refine ⟨fun x ↦ g (x - x₀), hg_cd.comp (by fun_prop), fun k ↦ ?_⟩
  simp [iteratedDeriv_comp_sub_const, hg_deriv k]

/-- Scalar specialization of Borel's lemma (`E = ℝ`). -/
theorem exists_contDiff_real_iteratedDeriv_eq (a : ℕ → ℝ) (x₀ : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ k : ℕ, iteratedDeriv k f x₀ = a k :=
  exists_contDiff_iteratedDeriv_eq a x₀

end BorelLemma

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- The monomial `x ↦ x ^ m` has exact vanishing order `m` at `0`. -/
theorem hasVanishingOrderAt_pow_zero (m : ℕ) :
    HasVanishingOrderAt (fun x : ℝ ↦ x ^ m) 0 m := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [iteratedDeriv_fun_pow_zero]; simp [hk.ne]
  · rw [iteratedDeriv_fun_pow_zero]; simp [Nat.factorial_ne_zero m]

/-- No monomial `x ↦ x ^ m` is flat at `0`. -/
theorem not_isFlatDerivAt_pow_zero (m : ℕ) : ¬ IsFlatDerivAt (fun x : ℝ ↦ x ^ m) 0 :=
  (hasVanishingOrderAt_pow_zero m).not_isFlatDerivAt

/-- The zero function is flat at every point `x : ℝ`. -/
theorem isFlatDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℝ) :
    IsFlatDerivAt (fun _ : ℝ ↦ (0 : E)) x := fun _ ↦ iteratedDeriv_fun_const_zero

/-- Nontrivial flat witness: `expNegInvGlue` is smooth, flat at `0`, and strictly positive on
`(0, ∞)` (in particular `expNegInvGlue 1 > 0`). -/
theorem isFlatDerivAt_expNegInvGlue : IsFlatDerivAt expNegInvGlue 0 := by
  intro k
  have hcont : Continuous (iteratedDeriv k expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedDeriv k (by simp)
  have hneg : ∀ x < (0 : ℝ), iteratedDeriv k expNegInvGlue x = 0 := fun x hx ↦ by
    have hloc : expNegInvGlue =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    rw [hloc.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero]
  have hseq : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hlim := hcont.continuousAt.tendsto.comp hseq
  have hval :
      (iteratedDeriv k expNegInvGlue ∘ fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) = fun _ ↦ 0 := by
    funext n
    exact hneg _ (neg_neg_of_pos (by positivity))
  rw [hval] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Combined separation witness: `expNegInvGlue` is smooth, flat at `0`, and nonzero at `1`. -/
theorem exists_contDiff_isFlatDerivAt_and_ne_zero :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ IsFlatDerivAt f 0 ∧ f 1 ≠ 0 :=
  ⟨expNegInvGlue, expNegInvGlue.contDiff, isFlatDerivAt_expNegInvGlue,
    (expNegInvGlue.pos_of_pos zero_lt_one).ne'⟩

end Witnesses

end ContDiff
