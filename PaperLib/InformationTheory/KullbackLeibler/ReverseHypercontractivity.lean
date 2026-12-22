/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.InformationTheory.KullbackLeibler.RelativeEntropyCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Reverse Hypercontractivity for Full-Support Product Laws

Two-function reverse hypercontractivity for finite-alphabet joint probability mass functions with
full support, together with its tensorization to arbitrary finite product spaces and event
spreading bounds via Kullback–Leibler divergence coupling and Gibbs tilting (Ahlswede and Gács,
1976; Borell, 1982; Mossel, O'Donnell, Regev, Steif, and Sudakov, 2006; Kamath and Anantharam,
2016), accompanied by a diagonal sharpness counterexample showing that full support is necessary.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.IsReverseHypercontractive`: two-function $(\alpha_0, \beta_0)$-reverse
  hypercontractivity for a joint probability mass function on a finite product alphabet, with
  characterization lemmas `PaperLib.InformationTheory.isReverseHypercontractive_def` and
  `PaperLib.InformationTheory.isReverseHypercontractive_iff`, plus projection and event-bound
  lemmas `PaperLib.InformationTheory.IsReverseHypercontractive.le` and
  `PaperLib.InformationTheory.IsReverseHypercontractive.event_le`.

## Main results

* `PaperLib.InformationTheory.reverse_hypercontractivity_pi`,
  `PaperLib.InformationTheory.reverse_hypercontractivity_prod_pi`: dimension-free $n$-fold
  product-space reverse hypercontractivity for full-support joint probability mass functions.
* `PaperLib.InformationTheory.exists_reverse_hypercontractivity_exponent`,
  `PaperLib.InformationTheory.exists_reverse_hypercontractivity_exponents`: two-point full-support
  reverse hypercontractivity in single-exponent and paired-exponent forms.
* `PaperLib.InformationTheory.reverse_hypercontractivity_event`,
  `PaperLib.InformationTheory.reverse_hypercontractivity_finset`,
  `PaperLib.InformationTheory.reverse_hypercontractivity_outerMeasure`: product-event spreading
  lower bounds in real outer-measure, `Finset`, and extended-nonnegative (`ℝ≥0∞`) outer-measure
  forms.
* `PaperLib.InformationTheory.bool_diag_not_reverse_hypercontractive`: diagonal sharpness
  counterexample showing that full support cannot be dropped.

## References

* R. Ahlswede and P. Gács, *Spreading of Sets in Product Spaces and Hypercontraction of the Markov
  Operator*, Ann. Probab. **4** (1976), 925–939, `doi:10.1214/aop/1176995937`.
* C. Borell, *Positivity improving operators and hypercontractivity*, Math. Z. **180** (1982),
  225–234, `doi:10.1007/bf01318906`.
* E. Mossel, R. O'Donnell, O. Regev, J. E. Steif, and B. Sudakov, *Non-interactive correlation
  distillation, inhomogeneous Markov chains, and the reverse Bonami–Beckner inequality*, Israel J.
  Math. **154** (2006), 299–336, `doi:10.1007/bf02773611`.
* S. Kamath and V. Anantharam, *On Non-Interactive Simulation of Joint Distributions*, IEEE Trans.
  Inform. Theory **62** (2016), 3419–3435, `doi:10.1109/tit.2016.2553672`.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014,
  `doi:10.1007/978-3-319-00227-9`.
* Shashank Vatedka, Venkat Chandar, Aslan Tchamkerten, *Local Decoding in Distributed
  Compression*, arXiv:2204.07518 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open InformationTheory
open scoped ENNReal

namespace PaperLib.InformationTheory

/-! ### Reverse hypercontractivity on finite products and events -/

section ReverseHypercontractivity

private def fstTuple {n : ℕ} {α β : Type*} (xy : Fin n → α × β) : Fin n → α := fun i ↦ (xy i).1

private def sndTuple {n : ℕ} {α β : Type*} (xy : Fin n → α × β) : Fin n → β := fun i ↦ (xy i).2

private lemma fst_pos_of_prod_pos {α β : Type*} {p : PMF (α × β)}
    (hp : ∀ x y, 0 < p (x, y)) (x : α) : 0 < p.map Prod.fst x := by
  obtain ⟨⟨_, y₀⟩, _⟩ := p.support_nonempty
  rw [PMF.map_fst_apply]
  exact lt_of_lt_of_le (hp x y₀) (le_tsum (fun y ↦ p (x, y)) y₀)

private lemma snd_pos_of_prod_pos {α β : Type*} {p : PMF (α × β)}
    (hp : ∀ x y, 0 < p (x, y)) (y : β) : 0 < p.map Prod.snd y := by
  obtain ⟨⟨x₀, _⟩, _⟩ := p.support_nonempty
  rw [PMF.map_snd_apply]
  exact lt_of_lt_of_le (hp x₀ y) (le_tsum (fun x ↦ p (x, y)) x₀)

private lemma sum_toReal_map {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (Q : PMF γ₁) (π : γ₁ → γ₂) (φ : γ₂ → ℝ) :
    ∑ y : γ₂, ((Q.map π) y).toReal * φ y = ∑ z : γ₁, (Q z).toReal * φ (π z) := by
  classical
  have hval : ∀ y : γ₂, ((Q.map π) y).toReal = ∑ z : γ₁, if y = π z then (Q z).toReal else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun z _ ↦ by split_ifs <;> simp [Q.apply_ne_top z])]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hy : y = π z <;> simp [hy]
  simp_rw [hval, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ by simp

/-- Two-function reverse hypercontractivity of a joint probability mass function `p : PMF (α × β)`
with exponents `(α₀, β₀)`: for all nonnegative `f : α → ℝ` and `g : β → ℝ`,
$(\mathbb{E}[f(X)^{1/\alpha_0}])^{\alpha_0} (\mathbb{E}[g(Y)^{1/\beta_0}])^{\beta_0} \le
\mathbb{E}[f(X) g(Y)]$. -/
@[expose] def IsReverseHypercontractive {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (α₀ β₀ : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    (∑ x : α, ((p.map Prod.fst) x).toReal * (f x) ^ (1 / α₀)) ^ α₀ *
      (∑ y : β, ((p.map Prod.snd) y).toReal * (g y) ^ (1 / β₀)) ^ β₀ ≤
      ∑ xy : α × β, (p xy).toReal * f xy.1 * g xy.2

/-- Definitional unfolding of `IsReverseHypercontractive`. -/
theorem isReverseHypercontractive_def {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (α₀ β₀ : ℝ) :
    IsReverseHypercontractive p α₀ β₀ =
      (∀ (f : α → ℝ) (g : β → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
        (∑ x : α, ((p.map Prod.fst) x).toReal * (f x) ^ (1 / α₀)) ^ α₀ *
          (∑ y : β, ((p.map Prod.snd) y).toReal * (g y) ^ (1 / β₀)) ^ β₀ ≤
          ∑ xy : α × β, (p xy).toReal * f xy.1 * g xy.2) := rfl

/-- Characterization of `IsReverseHypercontractive` by universal quantification over nonnegative
test functions. -/
theorem isReverseHypercontractive_iff {α β : Type*} [Fintype α] [Fintype β]
    {p : PMF (α × β)} {α₀ β₀ : ℝ} :
    IsReverseHypercontractive p α₀ β₀ ↔
      ∀ (f : α → ℝ) (g : β → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
        (∑ x : α, ((p.map Prod.fst) x).toReal * (f x) ^ (1 / α₀)) ^ α₀ *
          (∑ y : β, ((p.map Prod.snd) y).toReal * (g y) ^ (1 / β₀)) ^ β₀ ≤
          ∑ xy : α × β, (p xy).toReal * f xy.1 * g xy.2 := Iff.rfl

/-- Projection of `IsReverseHypercontractive` onto a pair of nonnegative test functions. -/
theorem IsReverseHypercontractive.le {α β : Type*} [Fintype α] [Fintype β]
    {p : PMF (α × β)} {α₀ β₀ : ℝ} (hp : IsReverseHypercontractive p α₀ β₀)
    {f : α → ℝ} {g : β → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    (∑ x : α, ((p.map Prod.fst) x).toReal * (f x) ^ (1 / α₀)) ^ α₀ *
      (∑ y : β, ((p.map Prod.snd) y).toReal * (g y) ^ (1 / β₀)) ^ β₀ ≤
      ∑ xy : α × β, (p xy).toReal * f xy.1 * g xy.2 :=
  hp f g hf hg

private abbrev pmfKL {γ : Type*} [Fintype γ] (q p : PMF γ) : ℝ :=
  discreteKLDiv (fun z ↦ (q z).toReal) (fun z ↦ (p z).toReal)

private lemma pmfKL_def {γ : Type*} [Fintype γ] (q p : PMF γ) :
    pmfKL q p =
      ∑ z : γ, if (q z).toReal = 0 then 0 else
        (q z).toReal * Real.log ((q z).toReal / (p z).toReal) :=
  discreteKLDiv_def _ _

private lemma pmfKL_nonneg {γ : Type*} [Fintype γ] (q : PMF γ) {p : PMF γ}
    (hp : ∀ z : γ, 0 < p z) : 0 ≤ pmfKL q p :=
  discreteKLDiv_toReal_nonneg q hp

private lemma pmfKL_tilted_gibbs {γ : Type*} [Fintype γ] [Nonempty γ]
    (P : PMF γ) (hP : ∀ x, 0 < (P x).toReal) (f : γ → ℝ) (hf : ∀ x, 0 < f x) (r : ℝ) :
    ∃ (Q : PMF γ) (Z : ℝ), 0 < Z ∧ Z = ∑ x : γ, (P x).toReal * (f x) ^ (1 / r) ∧
      pmfKL Q P = (1 / r) * (∑ x : γ, (Q x).toReal * Real.log (f x)) - Real.log Z := by
  let w : γ → ℝ := fun x ↦ (P x).toReal * (f x) ^ (1 / r)
  let Z : ℝ := ∑ x : γ, w x
  have hw_pos : ∀ x, 0 < w x := fun x ↦ mul_pos (hP x) (Real.rpow_pos_of_pos (hf x) _)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun x _ ↦ hw_pos x) Finset.univ_nonempty
  let Q : PMF γ := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (div_pos (hw_pos x) hZ_pos).le),
      ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])
  refine ⟨Q, Z, hZ_pos, rfl, ?_⟩
  rw [pmfKL_def]
  have hterm : ∀ x : γ,
      (if (Q x).toReal = 0 then 0 else (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal)) =
      (1 / r) * ((Q x).toReal * Real.log (f x)) - (Q x).toReal * Real.log Z := fun x ↦ by
    have hq_val : (Q x).toReal = w x / Z := by
      simp only [Q, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_pos (hw_pos x) hZ_pos).le]
    have hq_pos : 0 < (Q x).toReal := by rw [hq_val]; exact div_pos (hw_pos x) hZ_pos
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_pos.ne'), hq_val,
      show (w x / Z) / (P x).toReal = (f x) ^ (1 / r) / Z by
        dsimp only [w]; field_simp [(hP x).ne', hZ_pos.ne'],
      Real.log_div (Real.rpow_pos_of_pos (hf x) _).ne' hZ_pos.ne', Real.log_rpow (hf x)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q.sum_toReal_eq_one,
    one_mul]

private lemma reverse_hypercontractivity_pi_of_pos {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) {r : ℝ} (hr : 1 < r)
    (h_kl : ∀ (n : ℕ) (Q₁ : PMF (Fin n → α)) (Q₂ : PMF (Fin n → β)),
      ∃ Q : PMF (Fin n → α × β),
        Q.map fstTuple = Q₁ ∧ Q.map sndTuple = Q₂ ∧
        pmfKL Q (PMF.pi (fun _ : Fin n ↦ p)) ≤
          r * pmfKL Q₁ (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst)) +
            r * pmfKL Q₂ (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd)))
    (n : ℕ) (f : (Fin n → α) → ℝ) (g : (Fin n → β) → ℝ)
    (hf : ∀ x, 0 < f x) (hg : ∀ y, 0 < g y) :
    (∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal * (f x) ^ (1 / r)) ^ r *
      (∑ y : Fin n → β, (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) y).toReal * (g y) ^ (1 / r)) ^ r ≤
      ∑ xy : Fin n → α × β,
        (PMF.pi (fun _ : Fin n ↦ p) xy).toReal * f (fstTuple xy) * g (sndTuple xy) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  -- Step 1: Tilt marginals to Gibbs distributions `Q₁, Q₂` and apply the KL coupling.
  let P := PMF.pi (fun _ : Fin n ↦ p)
  let PX := PMF.pi (fun _ : Fin n ↦ p.map Prod.fst)
  let PY := PMF.pi (fun _ : Fin n ↦ p.map Prod.snd)
  have hP_pos : ∀ z, 0 < (P z).toReal := fun z ↦
    ENNReal.toReal_pos (PMF.pi_apply_ne_zero (fun _ xy ↦ (hp xy.1 xy.2).ne') z) (P.apply_ne_top z)
  have hPX_pos : ∀ x, 0 < (PX x).toReal := fun x ↦ ENNReal.toReal_pos
    (PMF.pi_apply_ne_zero (fun _ a ↦ (fst_pos_of_prod_pos hp a).ne') x) (PX.apply_ne_top x)
  have hPY_pos : ∀ y, 0 < (PY y).toReal := fun y ↦ ENNReal.toReal_pos
    (PMF.pi_apply_ne_zero (fun _ b ↦ (snd_pos_of_prod_pos hp b).ne') y) (PY.apply_ne_top y)
  have : Nonempty (Fin n → α) := ⟨fun _ ↦ (Classical.choose p.support_nonempty).1⟩
  have : Nonempty (Fin n → β) := ⟨fun _ ↦ (Classical.choose p.support_nonempty).2⟩
  obtain ⟨Q₁, Z₁, hZ₁_pos, hZ₁_eq, hkl₁⟩ := pmfKL_tilted_gibbs PX hPX_pos f hf r
  obtain ⟨Q₂, Z₂, hZ₂_pos, hZ₂_eq, hkl₂⟩ := pmfKL_tilted_gibbs PY hPY_pos g hg r
  obtain ⟨Q, hQ_fst, hQ_snd, hQ_kl⟩ := h_kl n Q₁ Q₂
  have hmarg₁ : ∑ z : Fin n → α × β, (Q z).toReal * Real.log (f (fstTuple z)) =
      ∑ x : Fin n → α, (Q₁ x).toReal * Real.log (f x) :=
    (sum_toReal_map Q fstTuple (fun x ↦ Real.log (f x))).symm.trans (by rw [hQ_fst])
  have hmarg₂ : ∑ z : Fin n → α × β, (Q z).toReal * Real.log (g (sndTuple z)) =
      ∑ y : Fin n → β, (Q₂ y).toReal * Real.log (g y) :=
    (sum_toReal_map Q sndTuple (fun y ↦ Real.log (g y))).symm.trans (by rw [hQ_snd])
  -- Step 2: Tilt the joint product law to `P_tilt` and apply Gibbs' inequality.
  let w : (Fin n → α × β) → ℝ := fun z ↦ (P z).toReal * f (fstTuple z) * g (sndTuple z)
  let Z : ℝ := ∑ z : Fin n → α × β, w z
  have hw_pos : ∀ z, 0 < w z := fun z ↦
    mul_pos (mul_pos (hP_pos z) (hf (fstTuple z))) (hg (sndTuple z))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun z _ ↦ hw_pos z)
    ⟨fun _ ↦ Classical.choose p.support_nonempty, Finset.mem_univ _⟩
  let P_tilt : PMF (Fin n → α × β) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ (div_pos (hw_pos z) hZ_pos).le),
      ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])
  have hkl_tilt : pmfKL Q P_tilt =
      pmfKL Q P - (∑ z : Fin n → α × β, (Q z).toReal * Real.log (f (fstTuple z))) -
        (∑ z : Fin n → α × β, (Q z).toReal * Real.log (g (sndTuple z))) + Real.log Z := by
    rw [pmfKL_def, pmfKL_def]
    have hterm : ∀ z : Fin n → α × β,
        (if (Q z).toReal = 0 then 0 else
          (Q z).toReal * Real.log ((Q z).toReal / (P_tilt z).toReal)) =
        (if (Q z).toReal = 0 then 0 else (Q z).toReal * Real.log ((Q z).toReal / (P z).toReal)) -
          (Q z).toReal * Real.log (f (fstTuple z)) -
          (Q z).toReal * Real.log (g (sndTuple z)) + (Q z).toReal * Real.log Z := fun z ↦ by
      by_cases hqz : (Q z).toReal = 0
      · simp [hqz]
      · have hqz_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqz)
        simp only [hqz, ↓reduceIte, P_tilt, PMF.ofFintype_apply,
          ENNReal.toReal_ofReal (div_pos (hw_pos z) hZ_pos).le]
        rw [show (Q z).toReal / (w z / Z) =
              ((Q z).toReal / (P z).toReal) * Z / (f (fstTuple z) * g (sndTuple z)) by
              dsimp only [w]
              field_simp [(hP_pos z).ne', (hf (fstTuple z)).ne',
                (hg (sndTuple z)).ne', hZ_pos.ne'],
          Real.log_div (mul_pos (div_pos hqz_pos (hP_pos z)) hZ_pos).ne'
            (mul_pos (hf _) (hg _)).ne',
          Real.log_mul (div_pos hqz_pos (hP_pos z)).ne' hZ_pos.ne',
          Real.log_mul (hf _).ne' (hg _).ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Q.sum_toReal_eq_one, one_mul]
  have htilt_nn := pmfKL_nonneg Q (p := P_tilt) (fun z ↦ by
    simp only [P_tilt, PMF.ofFintype_apply, ENNReal.ofReal_pos]; exact div_pos (hw_pos z) hZ_pos)
  -- Step 3: Exponentiate the resulting logarithmic bound `r * log (Z₁ * Z₂) ≤ log Z`.
  have hlog_ineq : r * Real.log (Z₁ * Z₂) ≤ Real.log Z := by
    rw [Real.log_mul hZ₁_pos.ne' hZ₂_pos.ne']
    have hr1 : r * ((1 / r) * (∑ x, (Q₁ x).toReal * Real.log (f x)) - Real.log Z₁) =
        (∑ x, (Q₁ x).toReal * Real.log (f x)) - r * Real.log Z₁ := by field_simp [hr_pos.ne']
    have hr2 : r * ((1 / r) * (∑ y, (Q₂ y).toReal * Real.log (g y)) - Real.log Z₂) =
        (∑ y, (Q₂ y).toReal * Real.log (g y)) - r * Real.log Z₂ := by field_simp [hr_pos.ne']
    change pmfKL Q P ≤ r * pmfKL Q₁ PX + r * pmfKL Q₂ PY at hQ_kl
    rw [hkl₁, hkl₂, hr1, hr2] at hQ_kl
    linarith [show r * (Real.log Z₁ + Real.log Z₂) = r * Real.log Z₁ + r * Real.log Z₂ by ring]
  have hexp_ineq := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log hZ_pos, mul_comm r, ← Real.rpow_def_of_pos (mul_pos hZ₁_pos hZ₂_pos),
    Real.mul_rpow hZ₁_pos.le hZ₂_pos.le] at hexp_ineq
  simpa only [hZ₁_eq, hZ₂_eq, Z, w, PX, PY, P] using hexp_ineq

private lemma reverse_hypercontractivity_pi_of_kl_coupling {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) {r : ℝ} (hr : 1 < r)
    (h_kl : ∀ (n : ℕ) (Q₁ : PMF (Fin n → α)) (Q₂ : PMF (Fin n → β)),
      ∃ Q : PMF (Fin n → α × β),
        Q.map (fun xy i ↦ (xy i).1) = Q₁ ∧ Q.map (fun xy i ↦ (xy i).2) = Q₂ ∧
        pmfKL Q (PMF.pi (fun _ : Fin n ↦ p)) ≤
          r * pmfKL Q₁ (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst)) +
            r * pmfKL Q₂ (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd)))
    (n : ℕ) (f : (Fin n → α) → ℝ) (g : (Fin n → β) → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    (∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal * (f x) ^ (1 / r)) ^ r *
      (∑ y : Fin n → β, (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) y).toReal * (g y) ^ (1 / r)) ^ r ≤
      ∑ xy : Fin n → α × β,
        (PMF.pi (fun _ : Fin n ↦ p) xy).toReal * f (fstTuple xy) * g (sndTuple xy) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have h1r_nn : 0 ≤ 1 / r := (one_div_pos.mpr hr_pos).le
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let L : ℝ → ℝ := fun t ↦
    (∑ x : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal * (f x + t) ^ (1 / r)) ^ r *
    (∑ y : Fin n → β,
      (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) y).toReal * (g y + t) ^ (1 / r)) ^ r
  let R : ℝ → ℝ := fun t ↦ ∑ xy : Fin n → α × β,
    (PMF.pi (fun _ : Fin n ↦ p) xy).toReal * (f (fstTuple xy) + t) * (g (sndTuple xy) + t)
  have hL_cont : Continuous L := by fun_prop
  have hR_cont : Continuous R := by fun_prop
  simpa [L, R] using le_of_tendsto_of_tendsto'
    ((hL_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    ((hR_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat) (fun k ↦
      reverse_hypercontractivity_pi_of_pos p hp hr h_kl n
        (fun x ↦ f x + eps k) (fun y ↦ g y + eps k)
        (fun x ↦ add_pos_of_nonneg_of_pos (hf x) (by dsimp only [eps]; positivity))
        (fun y ↦ add_pos_of_nonneg_of_pos (hg y) (by dsimp only [eps]; positivity)))

/-- **Product-space reverse hypercontractivity**: for any full-support `p : PMF (α × β)`, there
exists an exponent $r > 1$ (independent of $n, f, g$) such that $p^{\otimes n}$ satisfies
two-function reverse hypercontractivity on `Fin n → α` and `Fin n → β`. -/
theorem reverse_hypercontractivity_pi {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ r : ℝ, 1 < r ∧ ∀ (n : ℕ) (f : (Fin n → α) → ℝ) (g : (Fin n → β) → ℝ),
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal *
          (f x) ^ (1 / r)) ^ r *
        (∑ y : Fin n → β, (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) y).toReal *
          (g y) ^ (1 / r)) ^ r ≤
        ∑ xy : Fin n → α × β,
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal * f (fun i ↦ (xy i).1) * g (fun i ↦ (xy i).2) := by
  obtain ⟨r, hr, h_kl⟩ := exists_pmf_pi_coupling_kl_le p hp
  exact ⟨r, hr, fun n f g hf hg ↦
    reverse_hypercontractivity_pi_of_kl_coupling p hp hr h_kl n f g hf hg⟩

/-- **Paired product-space reverse hypercontractivity** for the joint distribution
`(PMF.pi (fun _ : Fin n ↦ p)).map (fun xy ↦ (fun i ↦ (xy i).1, fun i ↦ (xy i).2))` on
`(Fin n → α) × (Fin n → β)`. -/
theorem reverse_hypercontractivity_prod_pi {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ r : ℝ, 1 < r ∧ ∀ (n : ℕ) (f : (Fin n → α) → ℝ) (g : (Fin n → β) → ℝ),
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      let P := (PMF.pi (fun _ : Fin n ↦ p)).map
        (fun xy ↦ (fun i ↦ (xy i).1, fun i ↦ (xy i).2))
      (∑ x : Fin n → α, ((P.map Prod.fst) x).toReal * (f x) ^ (1 / r)) ^ r *
        (∑ y : Fin n → β, ((P.map Prod.snd) y).toReal * (g y) ^ (1 / r)) ^ r ≤
        ∑ z : (Fin n → α) × (Fin n → β), (P z).toReal * f z.1 * g z.2 := by
  obtain ⟨r, hr, hpi⟩ := reverse_hypercontractivity_pi p hp
  refine ⟨r, hr, fun n f g hf hg ↦ ?_⟩
  dsimp only
  let P := (PMF.pi (fun _ : Fin n ↦ p)).map (fun xy ↦ (fstTuple xy, sndTuple xy))
  have hfst : P.map Prod.fst = PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) :=
    (PMF.map_comp _ _ _).trans (map_coordTuple_pi p Prod.fst)
  have hsnd : P.map Prod.snd = PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) :=
    (PMF.map_comp _ _ _).trans (map_coordTuple_pi p Prod.snd)
  have hrhs : (∑ z : (Fin n → α) × (Fin n → β), (P z).toReal * f z.1 * g z.2) =
      ∑ xy : Fin n → α × β,
        (PMF.pi (fun _ : Fin n ↦ p) xy).toReal * f (fstTuple xy) * g (sndTuple xy) := by
    simpa only [mul_assoc] using sum_toReal_map (PMF.pi (fun _ : Fin n ↦ p))
      (fun xy ↦ (fstTuple xy, sndTuple xy)) (fun z ↦ f z.1 * g z.2)
  change (∑ x : Fin n → α, ((P.map Prod.fst) x).toReal * (f x) ^ (1 / r)) ^ r *
      (∑ y : Fin n → β, ((P.map Prod.snd) y).toReal * (g y) ^ (1 / r)) ^ r ≤
      ∑ z : (Fin n → α) × (Fin n → β), (P z).toReal * f z.1 * g z.2
  rw [hfst, hsnd, hrhs]; exact hpi n f g hf hg

private lemma sum_pi_one_eq {γ : Type*} [Fintype γ] (p : PMF γ) (φ : γ → ℝ) :
    (∑ x : Fin 1 → γ, (PMF.pi (fun _ : Fin 1 ↦ p) x).toReal * φ (x 0)) =
      ∑ a : γ, (p a).toReal * φ a := by
  rw [← (Equiv.funUnique (Fin 1) γ).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [PMF.pi_apply]

/-- **Two-point full-support reverse hypercontractivity (single exponent)**: every full-support
`p : PMF (α × β)` admits an exponent $r > 1$ such that
$\left(\sum_x p_X(x) f(x)^{1/r}\right)^r \left(\sum_y p_Y(y) g(y)^{1/r}\right)^r \le
\sum_{x, y} p(x, y) f(x) g(y)$ for all nonnegative $f, g$. -/
theorem exists_reverse_hypercontractivity_exponent {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ r : ℝ, 1 < r ∧ ∀ (f : α → ℝ) (g : β → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∑ x : α, ((p.map Prod.fst) x).toReal * (f x) ^ (1 / r)) ^ r *
        (∑ y : β, ((p.map Prod.snd) y).toReal * (g y) ^ (1 / r)) ^ r ≤
        ∑ xy : α × β, (p xy).toReal * f xy.1 * g xy.2 := by
  obtain ⟨r, hr, hpi⟩ := reverse_hypercontractivity_pi p hp
  refine ⟨r, hr, fun f g hf hg ↦ ?_⟩
  have h1 := hpi 1 (fun x ↦ f (x 0)) (fun y ↦ g (y 0)) (fun x ↦ hf (x 0)) (fun y ↦ hg (y 0))
  simp_rw [mul_assoc] at h1 ⊢
  rw [sum_pi_one_eq (p.map Prod.fst) (fun a ↦ (f a) ^ (1 / r)),
    sum_pi_one_eq (p.map Prod.snd) (fun b ↦ (g b) ^ (1 / r))] at h1
  rwa [← sum_pi_one_eq p (fun ab ↦ f ab.1 * g ab.2)]

/-- **Two-point full-support reverse hypercontractivity (paired exponents)**: every full-support
`p : PMF (α × β)` admits exponents $\alpha_0 > 1, \beta_0 > 1$ satisfying
`IsReverseHypercontractive p α₀ β₀`. -/
theorem exists_reverse_hypercontractivity_exponents {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ α₀ > (1 : ℝ), ∃ β₀ > (1 : ℝ), IsReverseHypercontractive p α₀ β₀ := by
  obtain ⟨r, hr, h⟩ := exists_reverse_hypercontractivity_exponent p hp
  exact ⟨r, hr, r, hr, h⟩

private lemma toReal_toOuterMeasure_eq_sum_ite {γ : Type*} [Fintype γ]
    (P : PMF γ) (A : Set γ) :
    (P.toOuterMeasure A).toReal =
      ∑ x : γ, @ite ℝ (x ∈ A) (Classical.propDecidable _) (P x).toReal 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ by
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx, P.apply_ne_top x])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> split_ifs <;> simp_all [Set.indicator]

private lemma toReal_toOuterMeasure_indicator {γ : Type*} [Fintype γ]
    (P : PMF γ) (S : Set γ) {q : ℝ} (hq : q ≠ 0) :
    (P.toOuterMeasure S).toReal =
      ∑ x : γ, (P x).toReal * (S.indicator (fun _ ↦ (1 : ℝ)) x) ^ q := by
  rw [toReal_toOuterMeasure_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> split_ifs <;> simp_all [Set.indicator, Real.zero_rpow hq]

private lemma toReal_toOuterMeasure_finset {γ : Type*} [Finite γ]
    (P : PMF γ) (S : Finset γ) :
    (P.toOuterMeasure (S : Set γ)).toReal = ∑ x ∈ S, (P x).toReal := by
  classical
  cases nonempty_fintype γ
  rw [toReal_toOuterMeasure_eq_sum_ite]; symm
  exact (Finset.sum_congr rfl fun x hx ↦ by split_ifs <;> simp_all).trans
    (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by split_ifs <;> simp_all)

/-- Event spreading lower bound for an `(α₀, β₀)`-reverse hypercontractive joint `PMF`. -/
theorem IsReverseHypercontractive.event_le {α β : Type*} [Fintype α] [Fintype β]
    {p : PMF (α × β)} {α₀ β₀ : ℝ} (hp : IsReverseHypercontractive p α₀ β₀)
    (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0) (A : Set α) (B : Set β) :
    ((p.map Prod.fst).toOuterMeasure A).toReal ^ α₀ *
      ((p.map Prod.snd).toOuterMeasure B).toReal ^ β₀ ≤
      (p.toOuterMeasure {xy : α × β | xy.1 ∈ A ∧ xy.2 ∈ B}).toReal := by
  classical
  have h1a : 1 / α₀ ≠ 0 := one_div_ne_zero hα₀
  have h1b : 1 / β₀ ≠ 0 := one_div_ne_zero hβ₀
  have hE : (p.toOuterMeasure {xy : α × β | xy.1 ∈ A ∧ xy.2 ∈ B}).toReal =
      ∑ xy : α × β, (p xy).toReal * A.indicator (fun _ ↦ 1) xy.1 *
        B.indicator (fun _ ↦ 1) xy.2 := by
    rw [toReal_toOuterMeasure_eq_sum_ite]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    by_cases hA : xy.1 ∈ A <;> by_cases hB : xy.2 ∈ B <;> simp [hA, hB]
  rw [toReal_toOuterMeasure_indicator _ A h1a, toReal_toOuterMeasure_indicator _ B h1b, hE]
  exact hp.le (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)

/-- **Product-event reverse hypercontractivity (`Set` / `toOuterMeasure` real form)**: for any
full-support `p : PMF (α × β)`, there exist exponents $\alpha_0 > 1, \beta_0 > 1$ (independent of
$n, A, B$) such that for all $n \in \mathbb{N}$ and all $A \subseteq \alpha^n$,
$B \subseteq \beta^n$, the real outer-measure probabilities satisfy
$\mathbb{P}[X^n \in A]^{\alpha_0} \mathbb{P}[Y^n \in B]^{\beta_0} \le
\mathbb{P}[X^n \in A,\, Y^n \in B]$. -/
theorem reverse_hypercontractivity_event {α β : Type*} [Finite α] [Finite β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ α₀ > (1 : ℝ), ∃ β₀ > (1 : ℝ),
      ∀ (n : ℕ) (A : Set (Fin n → α)) (B : Set (Fin n → β)),
        ((PMF.pi (fun _ : Fin n ↦ p.map Prod.fst)).toOuterMeasure A).toReal ^ α₀ *
          ((PMF.pi (fun _ : Fin n ↦ p.map Prod.snd)).toOuterMeasure B).toReal ^ β₀ ≤
          ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
            {xy : Fin n → α × β | (fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B}).toReal := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  obtain ⟨r, hr, hpi⟩ := reverse_hypercontractivity_pi p hp
  have h1r : 1 / r ≠ 0 := (one_div_pos.mpr (zero_lt_one.trans hr)).ne'
  refine ⟨r, hr, r, hr, fun n A B ↦ ?_⟩
  have hE : ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
      {xy : Fin n → α × β | (fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B}).toReal =
      ∑ xy : Fin n → α × β, (PMF.pi (fun _ : Fin n ↦ p) xy).toReal *
        A.indicator (fun _ ↦ 1) (fun i ↦ (xy i).1) *
        B.indicator (fun _ ↦ 1) (fun i ↦ (xy i).2) := by
    rw [toReal_toOuterMeasure_eq_sum_ite]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    by_cases hA' : (fun i ↦ (xy i).1) ∈ A <;> by_cases hB' : (fun i ↦ (xy i).2) ∈ B <;>
      simp [hA', hB']
  rw [toReal_toOuterMeasure_indicator _ A h1r, toReal_toOuterMeasure_indicator _ B h1r, hE]
  exact hpi n _ _ (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)

/-- **Product-event reverse hypercontractivity (`Finset` form)**: for any full-support
`p : PMF (α × β)`, there exist exponents $\alpha_0 > 1, \beta_0 > 1$ (independent of $n, A, B$)
such that for all $n \in \mathbb{N}$ and all $A \subseteq \alpha^n$, $B \subseteq \beta^n$,
$\mathbb{P}[X^n \in A]^{\alpha_0} \mathbb{P}[Y^n \in B]^{\beta_0} \le
\mathbb{P}[X^n \in A,\, Y^n \in B]$. -/
theorem reverse_hypercontractivity_finset {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ α₀ > (1 : ℝ), ∃ β₀ > (1 : ℝ),
      ∀ (n : ℕ) (A : Finset (Fin n → α)) (B : Finset (Fin n → β)),
        (∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal) ^ α₀ *
          (∑ y ∈ B, (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) y).toReal) ^ β₀ ≤
          ∑ xy : Fin n → α × β,
            @ite ℝ ((fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B)
              (Classical.propDecidable _)
              (PMF.pi (fun _ : Fin n ↦ p) xy).toReal 0 := by
  classical
  obtain ⟨α₀, hα₀, β₀, hβ₀, hev⟩ := reverse_hypercontractivity_event p hp
  refine ⟨α₀, hα₀, β₀, hβ₀, fun n A B ↦ ?_⟩
  have h1 := hev n (A : Set (Fin n → α)) (B : Set (Fin n → β))
  rwa [toReal_toOuterMeasure_finset, toReal_toOuterMeasure_finset,
    toReal_toOuterMeasure_eq_sum_ite] at h1

private lemma pmf_toOuterMeasure_ne_top {γ : Type*} (q : PMF γ) (S : Set γ) :
    q.toOuterMeasure S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (by simpa [PMF.toOuterMeasure_apply] using q.toOuterMeasure.mono (Set.subset_univ S))

/-- **Product-event reverse hypercontractivity (`ℝ≥0∞` outer-measure form)**: extended-nonnegative
real outer-measure formulation of `reverse_hypercontractivity_event`. -/
theorem reverse_hypercontractivity_outerMeasure {α β : Type*} [Finite α] [Finite β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ α₀ > (1 : ℝ), ∃ β₀ > (1 : ℝ),
      ∀ (n : ℕ) (A : Set (Fin n → α)) (B : Set (Fin n → β)),
        (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst)).toOuterMeasure A ^ α₀ *
          (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd)).toOuterMeasure B ^ β₀ ≤
          (PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
            {xy : Fin n → α × β | (fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B} := by
  obtain ⟨α₀, hα₀, β₀, hβ₀, h⟩ := reverse_hypercontractivity_event p hp
  refine ⟨α₀, hα₀, β₀, hβ₀, fun n A B ↦ ?_⟩
  have hof := ENNReal.ofReal_le_ofReal (h n A B)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_lt_one.trans hα₀).le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_lt_one.trans hβ₀).le,
    ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top _ A),
    ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top _ B),
    ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top _ _)] at hof
  exact hof

end ReverseHypercontractivity

/-! ### Benchmark witness and full-support sharpness counterexample -/

section Witnesses

private def mkBoolProdPMF (w_tt w_tf w_ft w_ff : ℝ≥0∞)
    (hsum : w_tt + w_tf + w_ft + w_ff = 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun ab : Bool × Bool ↦
    match ab.1, ab.2 with
    | true, true => w_tt | true, false => w_tf | false, true => w_ft | false, false => w_ff)
    (by rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        simpa [add_assoc] using hsum)

private lemma mkBoolProdPMF_marginals {w_tt w_tf w_ft w_ff : ℝ≥0∞}
    (hsum : w_tt + w_tf + w_ft + w_ff = 1) :
    ((mkBoolProdPMF w_tt w_tf w_ft w_ff hsum).map Prod.fst true).toReal =
      w_tt.toReal + w_tf.toReal ∧
    ((mkBoolProdPMF w_tt w_tf w_ft w_ff hsum).map Prod.snd false).toReal =
      w_tf.toReal + w_ff.toReal := by
  let p := mkBoolProdPMF w_tt w_tf w_ft w_ff hsum
  exact ⟨by rw [PMF.map_fst_apply_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)]; simp [p, mkBoolProdPMF],
    by rw [PMF.map_snd_apply_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)]; simp [p, mkBoolProdPMF]⟩

/-- **Positive benchmark witness**: the correlated full-support distribution on `Bool × Bool`
assigning probability $1/3$ to `(true, true)` and `(false, false)` and $1/6$ to `(true, false)`
and `(false, true)` satisfies reverse hypercontractivity with exponents $\alpha_0 > 1, \beta_0 > 1$
and nontrivial positive event mass on opposing singletons. -/
private theorem exists_bool_prod_reverse_hypercontractivity_witness :
    ∃ (p : PMF (Bool × Bool)) (α₀ β₀ : ℝ),
      (∀ a b : Bool, 0 < p (a, b)) ∧ (p (true, true)).toReal = 1 / 3 ∧
      (p (true, false)).toReal = 1 / 6 ∧ (p (false, true)).toReal = 1 / 6 ∧
      (p (false, false)).toReal = 1 / 3 ∧ 1 < α₀ ∧ 1 < β₀ ∧
      (∀ (n : ℕ) (A B : Finset (Fin n → Bool)),
        (∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal) ^ α₀ *
          (∑ y ∈ B, (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) y).toReal) ^ β₀ ≤
          ∑ xy : Fin n → Bool × Bool, if (fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B then
            (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) ∧
      0 < (1 / 2 : ℝ) ^ α₀ * (1 / 2 : ℝ) ^ β₀ ∧ (1 / 2 : ℝ) ^ α₀ * (1 / 2 : ℝ) ^ β₀ ≤ 1 / 6 := by
  have hw_sum : (1 / 3 : ℝ≥0∞) + 1 / 6 + 1 / 6 + 1 / 3 = 1 := by
    rw [show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by simp,
      show (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) by simp,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    congr 1; norm_num
  let p : PMF (Bool × Bool) := mkBoolProdPMF (1 / 3) (1 / 6) (1 / 6) (1 / 3) hw_sum
  have hp_pos : ∀ a b : Bool, 0 < p (a, b) :=
    fun a b ↦ by cases a <;> cases b <;> simp [p, mkBoolProdPMF]
  obtain ⟨α₀, hα₀, β₀, hβ₀, hfin⟩ := reverse_hypercontractivity_finset p hp_pos
  obtain ⟨hfst_true, hsnd_false⟩ := mkBoolProdPMF_marginals hw_sum
  let xT : Fin 1 → Bool := fun _ ↦ true; let yF : Fin 1 → Bool := fun _ ↦ false
  have h1 := hfin 1 {xT} {yF}
  have hmarg : ∀ (q : PMF Bool) (b : Bool), (q b).toReal = 1 / 2 →
      (∑ x ∈ ({fun _ ↦ b} : Finset (Fin 1 → Bool)),
        (PMF.pi (fun _ : Fin 1 ↦ q) x).toReal) = 1 / 2 := fun q b hqb ↦ by
    rw [Finset.sum_singleton, PMF.pi_apply, Fin.prod_univ_one, hqb]
  have hrhs_eq : (∑ xy : Fin 1 → Bool × Bool,
      @ite ℝ ((fun i ↦ (xy i).1) ∈ ({xT} : Finset (Fin 1 → Bool)) ∧
        (fun i ↦ (xy i).2) ∈ ({yF} : Finset (Fin 1 → Bool)))
        (Classical.propDecidable _) (PMF.pi (fun _ : Fin 1 ↦ p) xy).toReal 0) = 1 / 6 := by
    rw [Finset.sum_eq_single (fun _ ↦ (true, false))]
    · split_ifs with h
      · simp [PMF.pi_apply, p, mkBoolProdPMF]
      · exact absurd ⟨by simp [xT], by simp [yF]⟩ h
    · intro xy _ hne; split_ifs with h
      · exfalso; apply hne; ext i
        · exact congrFun (Finset.mem_singleton.mp h.1) i
        · exact congrFun (Finset.mem_singleton.mp h.2) i
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmarg _ true (by dsimp only [p]; rw [hfst_true]; norm_num),
    hmarg _ false (by dsimp only [p]; rw [hsnd_false]; norm_num), hrhs_eq] at h1
  refine ⟨p, α₀, β₀, hp_pos, by simp [p, mkBoolProdPMF], by simp [p, mkBoolProdPMF],
    by simp [p, mkBoolProdPMF], by simp [p, mkBoolProdPMF], hα₀, hβ₀, fun n A B ↦ ?_,
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _), h1⟩
  refine (hfin n A B).trans_eq (Finset.sum_congr rfl fun xy _ ↦ ?_); congr! 2

/-- **Sharpness counterexample (full support is necessary)**: for the diagonal distribution
`p_diag` on `Bool × Bool` supported on `{(true, true), (false, false)}` with mass $1/2$ each,
and for any $n \ge 1$ and $\alpha_0 > 1, \beta_0 > 1$, the singletons $A = \{\mathbf{true}\}$ and
$B = \{\mathbf{false}\}$ in `Fin n → Bool` have mass $(1/2)^{n(\alpha_0 + \beta_0)}$
while their joint event probability vanishes. -/
theorem bool_diag_not_reverse_hypercontractive :
    ∃ p_diag : PMF (Bool × Bool),
      (p_diag (true, true)).toReal = 1 / 2 ∧ (p_diag (true, false)).toReal = 0 ∧
      (p_diag (false, true)).toReal = 0 ∧ (p_diag (false, false)).toReal = 1 / 2 ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (α₀ β₀ : ℝ), 1 < α₀ → 1 < β₀ →
        let A : Finset (Fin n → Bool) := {fun _ ↦ true}
        let B : Finset (Fin n → Bool) := {fun _ ↦ false}
        (∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p_diag.map Prod.fst) x).toReal) ^ α₀ *
          (∑ y ∈ B, (PMF.pi (fun _ : Fin n ↦ p_diag.map Prod.snd) y).toReal) ^ β₀ =
          (1 / 2 : ℝ) ^ ((n : ℝ) * (α₀ + β₀)) ∧
        0 < (1 / 2 : ℝ) ^ ((n : ℝ) * (α₀ + β₀)) ∧
        (∑ xy : Fin n → Bool × Bool, if (fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B then
          (PMF.pi (fun _ : Fin n ↦ p_diag) xy).toReal else 0) = 0 ∧
        ¬ ((∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p_diag.map Prod.fst) x).toReal) ^ α₀ *
            (∑ y ∈ B, (PMF.pi (fun _ : Fin n ↦ p_diag.map Prod.snd) y).toReal) ^ β₀ ≤
            ∑ xy : Fin n → Bool × Bool, if (fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B then
              (PMF.pi (fun _ : Fin n ↦ p_diag) xy).toReal else 0) := by
  have hw_sum : (1 / 2 : ℝ≥0∞) + 0 + 0 + 1 / 2 = 1 := by
    simp only [add_zero]; exact ENNReal.add_halves 1
  let p_diag : PMF (Bool × Bool) := mkBoolProdPMF (1 / 2) 0 0 (1 / 2) hw_sum
  obtain ⟨hfst_true, hsnd_false⟩ := mkBoolProdPMF_marginals hw_sum
  refine ⟨p_diag, by simp [p_diag, mkBoolProdPMF], by simp [p_diag, mkBoolProdPMF],
    by simp [p_diag, mkBoolProdPMF], by simp [p_diag, mkBoolProdPMF],
    fun n _ α₀ β₀ _ _ ↦ ?_⟩
  dsimp only; let A : Finset (Fin n → Bool) := {fun _ ↦ true}
  let B : Finset (Fin n → Bool) := {fun _ ↦ false}
  have hconst : ∀ (q : PMF Bool) (b : Bool), (q b).toReal = 1 / 2 →
      (∑ x ∈ ({fun _ ↦ b} : Finset (Fin n → Bool)),
        (PMF.pi (fun _ : Fin n ↦ q) x).toReal) = (1 / 2 : ℝ) ^ n := fun q b hqb ↦ by
    rw [Finset.sum_singleton, PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_const,
      Finset.card_fin, hqb]
  have hlhs : (∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ p_diag.map Prod.fst) x).toReal) ^ α₀ *
      (∑ y ∈ B, (PMF.pi (fun _ : Fin n ↦ p_diag.map Prod.snd) y).toReal) ^ β₀ =
      (1 / 2 : ℝ) ^ ((n : ℝ) * (α₀ + β₀)) := by
    rw [hconst _ true (by dsimp only [p_diag]; rw [hfst_true]; norm_num),
      hconst _ false (by dsimp only [p_diag]; rw [hsnd_false]; norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; ring
  have hrhs : (∑ xy : Fin n → Bool × Bool, if (fun i ↦ (xy i).1) ∈ A ∧ (fun i ↦ (xy i).2) ∈ B then
      (PMF.pi (fun _ : Fin n ↦ p_diag) xy).toReal else 0) = 0 := by
    refine Finset.sum_eq_zero fun xy _ ↦ ?_
    split_ifs with hmem
    · obtain ⟨h1, h2⟩ := hmem; let i₀ : Fin n := ⟨0, by omega⟩
      have hcoord : p_diag (xy i₀) = 0 := by
        rw [(Prod.mk.eta (p := xy i₀)).symm, congrFun (Finset.mem_singleton.mp h1) i₀,
          congrFun (Finset.mem_singleton.mp h2) i₀]
        simp [p_diag, mkBoolProdPMF]
      simp [show PMF.pi (fun _ : Fin n ↦ p_diag) xy = 0 by
        rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) hcoord]
    · rfl
  have hlhs_pos : 0 < (1 / 2 : ℝ) ^ ((n : ℝ) * (α₀ + β₀)) := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨hlhs, hlhs_pos, hrhs, by rw [hlhs, hrhs]; linarith⟩

end Witnesses

end PaperLib.InformationTheory

end
