/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Ubriaco

/-!
# Ubriaco Fractional Order Entropy on Finite Probability Mass Functions

Ubriaco's (2009) fractional order entropy $S_q(p) = \sum_{x \in X} p(x) (-\log p(x))^q$ on a
finite probability mass function `p : PMF X`, extending `PaperLib.InformationTheory.Entropy.Ubriaco`
with the `PMF` wrapper (`pmfUbriacoEntropy`) factored through `PMF.toProbDist` and
`InformationTheory.ubriacoEntropy`, together with the reduction to `pmfShannonEntropyReal` at
$q = 1$, zero-order normalization $S_0(p) = 1$, pure-state vanishing for $q > 0$, nonnegativity,
zero characterization, bijection invariance, uniform distribution evaluation, and total
normalization bound $S_q(p) \le |X| q^q e^{-q}$.

## Main declarations

- `InformationTheory.pmfUbriacoEntropy`, `InformationTheory.pmfUbriacoEntropy_def`,
  `InformationTheory.pmfUbriacoEntropy_eq_ubriacoEntropy`,
  `InformationTheory.pmfUbriacoEntropy_one`, `InformationTheory.pmfUbriacoEntropy_zero_order`,
  `InformationTheory.pmfUbriacoEntropy_pure`, `InformationTheory.pmfUbriacoEntropy_nonneg`,
  `InformationTheory.pmfUbriacoEntropy_eq_zero_iff`,
  `InformationTheory.pmfUbriacoEntropy_map_equiv`, `InformationTheory.pmfUbriacoEntropy_uniform`,
  `InformationTheory.pmfUbriacoEntropy_le_card_mul`.

## References

- M. R. Ubriaco, *Entropies based on fractional calculus*, Physics Letters A 373 (2009),
  no. 30, 2516–2519, DOI:10.1016/j.physleta.2009.05.026.
* Poulami Paul, Chanchal Kundu, *Normalized Fractional Order Entropy-Based Decision-Making
  Models under Risk*, arXiv:2601.19715 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal

namespace InformationTheory

section PMFEntropyProperties

variable {X Y : Type*}

/-- Ubriaco's fractional order entropy $S_q(p) = \sum_{x \in X} p(x) (-\log p(x))^q$ of a
probability mass function `p : PMF X` on a finite type `X`. -/
@[expose] def pmfUbriacoEntropy [Fintype X] (q : ℝ) (p : PMF X) : ℝ :=
  ubriacoEntropy q p.toProbDist

/-- Definitional unfolding of `pmfUbriacoEntropy`. -/
lemma pmfUbriacoEntropy_def [Fintype X] (q : ℝ) (p : PMF X) :
    pmfUbriacoEntropy q p = ∑ x : X, ubriacoEntropyFn q (p x).toReal := rfl

/-- Identification of `pmfUbriacoEntropy` with `ubriacoEntropy` on the real probability vector
`fun x ↦ (p x).toReal`. -/
lemma pmfUbriacoEntropy_eq_ubriacoEntropy [Fintype X] (q : ℝ) (p : PMF X) :
    pmfUbriacoEntropy q p = ubriacoEntropy q (fun x ↦ (p x).toReal) := rfl

/-- At order $q = 1$, `pmfUbriacoEntropy` reduces to discrete Shannon entropy
`pmfShannonEntropyReal`. -/
@[simp, grind =]
theorem pmfUbriacoEntropy_one [Fintype X] (p : PMF X) :
    pmfUbriacoEntropy 1 p = pmfShannonEntropyReal p := by
  rw [pmfUbriacoEntropy, ubriacoEntropy_one, PMF.finiteShannonEntropy_toProbDist]

/-- At order $q = 0$, `pmfUbriacoEntropy` equals $1$ for every finite PMF. -/
@[simp, grind =]
theorem pmfUbriacoEntropy_zero_order [Fintype X] (p : PMF X) :
    pmfUbriacoEntropy 0 p = 1 :=
  ubriacoEntropy_zero_order_of_isProbDist (PMF.isProbDist_toProbDist p)

/-- For $q > 0$, `pmfUbriacoEntropy` vanishes on every Dirac point mass `PMF.pure a`. -/
@[simp, grind =]
theorem pmfUbriacoEntropy_pure [Fintype X] {q : ℝ} (hq : 0 < q) (a : X) :
    pmfUbriacoEntropy q (PMF.pure a) = 0 := by
  classical
  have hpure : (PMF.pure a).toProbDist = Pi.single a (1 : ℝ) := by
    ext x
    by_cases hx : x = a
    · subst hx; simp
    · simp [PMF.pure_apply, hx]
  rw [pmfUbriacoEntropy, hpure]
  exact ubriacoEntropy_pi_single hq a

/-- For any finite PMF `p` and any $q \in \mathbb{R}$, `pmfUbriacoEntropy q p` is nonnegative. -/
theorem pmfUbriacoEntropy_nonneg [Fintype X] (q : ℝ) (p : PMF X) :
    0 ≤ pmfUbriacoEntropy q p :=
  ubriacoEntropy_nonneg q (PMF.isProbDist_toProbDist p)

/-- For $q > 0$, `pmfUbriacoEntropy q p = 0` iff `p` is a Dirac point mass `PMF.pure a`. -/
theorem pmfUbriacoEntropy_eq_zero_iff [Fintype X] {q : ℝ} (hq : 0 < q) (p : PMF X) :
    pmfUbriacoEntropy q p = 0 ↔ ∃ a : X, p = PMF.pure a := by
  classical
  rw [pmfUbriacoEntropy]
  refine (ubriacoEntropy_eq_zero_iff hq (PMF.isProbDist_toProbDist p)).trans ?_
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext x
    have hax := congrFun ha x
    by_cases hx : x = a
    · subst hx
      simp only [PMF.toProbDist_apply, Pi.single_eq_same] at hax
      have hpa1 : p x = 1 := by
        rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), hax, ENNReal.ofReal_one]
      simp [hpa1]
    · simp only [PMF.toProbDist_apply, Pi.single_eq_of_ne hx] at hax
      have hpx0 : p x = 0 :=
        ((ENNReal.toReal_eq_zero_iff (p x)).mp hax).resolve_right (p.apply_ne_top x)
      simp [PMF.pure_apply, hx, hpx0]
  · rintro ⟨a, rfl⟩
    refine ⟨a, funext fun x ↦ ?_⟩
    by_cases hx : x = a
    · subst hx; simp
    · simp [PMF.pure_apply, hx]

/-- `pmfUbriacoEntropy` is invariant under pushforward by an equivalence `e : X ≃ Y`. -/
theorem pmfUbriacoEntropy_map_equiv [Fintype X] [Fintype Y] (q : ℝ) (p : PMF X) (e : X ≃ Y) :
    pmfUbriacoEntropy q (p.map e) = pmfUbriacoEntropy q p := by
  have hmap : (p.map e).toProbDist = p.toProbDist ∘ e.symm := by
    ext y
    simp only [PMF.toProbDist_apply, Function.comp_apply]
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp
    · intro x hx
      have : y ≠ e x := fun h ↦ by subst h; exact hx (by simp)
      simp [this]
  rw [pmfUbriacoEntropy, hmap]
  exact ubriacoEntropy_comp_equiv q p.toProbDist e.symm

/-- Evaluation of `pmfUbriacoEntropy` on the uniform PMF on a finite nonempty type `X`. -/
theorem pmfUbriacoEntropy_uniform (X : Type*) [Fintype X] [Nonempty X] (q : ℝ) :
    pmfUbriacoEntropy q (PMF.uniformFintype X) = (Real.log (Fintype.card X)) ^ q := by
  have hunif : (PMF.uniformFintype X).toProbDist = fun _ : X ↦ (Fintype.card X : ℝ)⁻¹ := by
    ext x
    simp
  rw [pmfUbriacoEntropy, hunif]
  exact ubriacoEntropy_uniform q

/-- Total upper bound on `pmfUbriacoEntropy`: for every finite PMF `p` on `X` and
every $q \ge 0$, $S_q(p) \le |X| q^q e^{-q}$. -/
theorem pmfUbriacoEntropy_le_card_mul [Fintype X] {q : ℝ} (hq : 0 ≤ q) (p : PMF X) :
    pmfUbriacoEntropy q p ≤ (Fintype.card X : ℝ) * (q ^ q * Real.exp (-q)) :=
  ubriacoEntropy_le_card_mul hq (PMF.isProbDist_toProbDist p)

end PMFEntropyProperties

end InformationTheory
