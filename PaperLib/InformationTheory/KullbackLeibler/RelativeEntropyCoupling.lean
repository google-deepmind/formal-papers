module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet Relative Entropy Chain Rule and Tensorized KL Coupling

Gibbs' inequality and `klFun` representation for finite-alphabet Kullback–Leibler divergence
`InformationTheory.discreteKLDiv` on probability mass functions, marginals of independent product
laws `PMF.prod`, the exact conditional chain rule
`InformationTheory.discreteKLDiv_toReal_chain_rule`, coordinatewise pushforwards of product laws
`InformationTheory.map_coordTuple_pi`, and single-coordinate and $n$-fold tensorized
relative-entropy couplings (`InformationTheory.exists_pmf_coupling_kl_le`,
`InformationTheory.exists_pmf_pi_coupling_kl_le`) for full-support bivariate probability mass
functions.

## Main declarations

- `InformationTheory.discreteKLDiv_toReal_eq_sum_klFun`,
  `InformationTheory.discreteKLDiv_toReal_nonneg`.
- `InformationTheory.map_fst_prod`, `InformationTheory.map_snd_prod`,
  `InformationTheory.discreteKLDiv_toReal_chain_rule`, `InformationTheory.map_coordTuple_pi`.
- `InformationTheory.exists_pmf_coupling_kl_le`, `InformationTheory.exists_pmf_pi_coupling_kl_le`.

## References

* Shashank Vatedka, Venkat Chandar, Aslan Tchamkerten, *Local Decoding in Distributed
  Compression*, arXiv:2204.07518 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

/-! ### Elementary `klFun` and binary Pinsker estimates -/

section ScalarBounds

private lemma klFun_one_add_le_sq {u : ℝ} (hu : -1 < u) : klFun (1 + u) ≤ u ^ 2 := by
  rw [klFun_apply]
  have hlog : Real.log (1 + u) ≤ u := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
  have hmul : (1 + u) * Real.log (1 + u) ≤ (1 + u) * u :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  linarith [show (1 + u) * u + 1 - (1 + u) = u ^ 2 by ring]

private lemma quarter_sq_le_klFun_one_add {t : ℝ} (ht_lo : -1 / 2 ≤ t) (ht_hi : t ≤ 1) :
    t ^ 2 / 4 ≤ klFun (1 + t) := by
  let g : ℝ → ℝ := fun s ↦ klFun (1 + s) - s ^ 2 / 4
  have hg_cont : Continuous g :=
    (continuous_klFun.comp (continuous_const.add continuous_id)).sub
      ((continuous_pow 2).div_const 4)
  have hg_deriv : ∀ s : ℝ, -1 < s → HasDerivAt g (Real.log (1 + s) - s / 2) s := fun s hs ↦ by
    have h1 := ((hasDerivAt_klFun (by linarith : 1 + s ≠ 0)).comp s
      ((hasDerivAt_id s).const_add (1 : ℝ))).sub ((hasDerivAt_pow 2 s).div_const 4)
    convert h1 using 1
    · ext x; simp [g, div_eq_mul_inv]
    · simp; ring
  have hg_nonneg : 0 ≤ g t := by
    rcases le_total t 0 with ht | ht
    · have hanti : AntitoneOn g (Icc (-1 / 2 : ℝ) 0) := antitoneOn_of_hasDerivWithinAt_nonpos
        (convex_Icc (-1 / 2) 0) hg_cont.continuousOn
        (fun s hs ↦ (hg_deriv s (by rw [interior_Icc] at hs; linarith [hs.1])).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          linarith [Real.log_le_sub_one_of_pos (by linarith [hs.1] : 0 < 1 + s), hs.2])
      simpa [g, klFun_one] using hanti ⟨ht_lo, ht⟩ ⟨by norm_num, le_rfl⟩ ht
    · have hmono : MonotoneOn g (Icc (0 : ℝ) 1) := monotoneOn_of_hasDerivWithinAt_nonneg
        (convex_Icc 0 1) hg_cont.continuousOn
        (fun s hs ↦ (hg_deriv s (by rw [interior_Icc] at hs; linarith [hs.1])).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have h1s : 0 < 1 + s := by linarith [hs.1]
          have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1s)
          rw [Real.log_inv] at hlog
          have h1 : s / (1 + s) ≤ Real.log (1 + s) := by
            have hrew : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp [h1s.ne']; ring
            linarith
          linarith [div_le_div_of_nonneg_left hs.1.le h1s (by linarith [hs.2] : 1 + s ≤ 2)])
      simpa [g, klFun_one] using hmono ⟨le_rfl, zero_le_one⟩ ⟨ht, ht_hi⟩ ht
  dsimp only [g] at hg_nonneg; linarith

private lemma two_mul_sq_sub_le_binary_kl {q p₀ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    2 * (q - p₀) ^ 2 ≤ p₀ * klFun (q / p₀) + (1 - p₀) * klFun ((1 - q) / (1 - p₀)) := by
  have hp0' : 0 < 1 - p₀ := by linarith
  have hrew : p₀ * klFun (q / p₀) + (1 - p₀) * klFun ((1 - q) / (1 - p₀)) =
      q * Real.log (q / p₀) + (1 - q) * Real.log ((1 - q) / (1 - p₀)) := by
    simp only [klFun_apply]; field_simp [hp0.ne', hp0'.ne']; ring
  have hrhs_nn : 0 ≤ p₀ * klFun (q / p₀) + (1 - p₀) * klFun ((1 - q) / (1 - p₀)) :=
    add_nonneg (mul_nonneg hp0.le (klFun_nonneg (div_nonneg hq0 hp0.le)))
      (mul_nonneg hp0'.le (klFun_nonneg (div_nonneg (by linarith) hp0'.le)))
  rw [hrew] at hrhs_nn ⊢
  have hpinsker := ofReal_two_mul_sq_sub_le_binaryKL ⟨q, hq0, hq1⟩ ⟨p₀, hp0.le, hp1.le⟩
  rw [binaryKL_of_pos_of_lt_one ⟨q, hq0, hq1⟩ hp0 hp1] at hpinsker
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hpinsker

end ScalarBounds

/-! ### Finite-alphabet KL divergence, product laws, and chain rule -/

section FiniteKL

private abbrev pmfKL {γ : Type*} [Fintype γ] (q p : PMF γ) : ℝ :=
  discreteKLDiv (fun z ↦ (q z).toReal) (fun z ↦ (p z).toReal)

private lemma pmfKL_def {γ : Type*} [Fintype γ] (q p : PMF γ) :
    pmfKL q p =
      ∑ z : γ, if (q z).toReal = 0 then 0 else
        (q z).toReal * Real.log ((q z).toReal / (p z).toReal) :=
  discreteKLDiv_def _ _

private lemma pmfKL_self {γ : Type*} [Fintype γ] (p : PMF γ) : pmfKL p p = 0 :=
  discreteKLDiv_self _

/-- Representation of `discreteKLDiv (fun z ↦ (q z).toReal) (fun z ↦ (p z).toReal)` in terms of
`klFun` when `p` has full support. -/
theorem discreteKLDiv_toReal_eq_sum_klFun {γ : Type*} [Fintype γ] (q : PMF γ) {p : PMF γ}
    (hp : ∀ z : γ, 0 < p z) :
    discreteKLDiv (fun z ↦ (q z).toReal) (fun z ↦ (p z).toReal) =
      ∑ z : γ, (p z).toReal * klFun ((q z).toReal / (p z).toReal) := by
  rw [discreteKLDiv_def]
  have hterm : ∀ z : γ,
      (if (q z).toReal = 0 then 0 else (q z).toReal * Real.log ((q z).toReal / (p z).toReal)) =
      (p z).toReal * klFun ((q z).toReal / (p z).toReal) + (q z).toReal - (p z).toReal :=
    fun z ↦ by
    have hpz := ENNReal.toReal_pos (hp z).ne' (p.apply_ne_top z)
    split_ifs with hqz
    · simp [hqz, klFun_zero]
    · rw [klFun_apply]; field_simp [hpz.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, q.sum_toReal_eq_one,
    p.sum_toReal_eq_one]; ring

/-- **Gibbs' inequality**: finite-alphabet Kullback–Leibler divergence relative to a full-support
reference `PMF` is nonnegative. -/
theorem discreteKLDiv_toReal_nonneg {γ : Type*} [Fintype γ] (q : PMF γ) {p : PMF γ}
    (hp : ∀ z : γ, 0 < p z) :
    0 ≤ discreteKLDiv (fun z ↦ (q z).toReal) (fun z ↦ (p z).toReal) := by
  rw [discreteKLDiv_toReal_eq_sum_klFun q hp]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

private def pmfGlue {γ₁ γ₂ : Type*} (q : PMF γ₁) (κ : γ₁ → PMF γ₂) : PMF (γ₁ × γ₂) :=
  q.bind fun x ↦ (κ x).map fun y ↦ (x, y)

private lemma pmfGlue_apply {γ₁ γ₂ : Type*} (q : PMF γ₁) (κ : γ₁ → PMF γ₂) (z : γ₁ × γ₂) :
    pmfGlue q κ z = q z.1 * κ z.1 z.2 := by
  classical
  rw [pmfGlue, PMF.bind_apply, tsum_eq_single z.1]
  · rw [PMF.map_apply, tsum_eq_single z.2]
    · simp
    · intro y hy
      split_ifs with h
      · exact absurd (congrArg Prod.snd h).symm hy
      · rfl
  · intro x hx
    have hzero : ((κ x).map fun y ↦ (x, y)) z = 0 := by
      rw [PMF.map_apply]
      refine tsum_congr (fun y ↦ ?_) |>.trans tsum_zero
      split_ifs with h
      · exact absurd (congrArg Prod.fst h).symm hx
      · rfl
    rw [hzero, mul_zero]

private lemma prod_eq_bind_map {γ₁ γ₂ : Type*} (p₁ : PMF γ₁) (p₂ : PMF γ₂) :
    p₁.prod p₂ = p₁.bind fun x ↦ p₂.map fun y ↦ (x, y) := by
  ext z; exact (PMF.prod_apply p₁ p₂ z).trans (pmfGlue_apply p₁ (fun _ ↦ p₂) z).symm

/-- The first marginal of `p₁.prod p₂` is `p₁`. -/
@[simp]
theorem map_fst_prod {γ₁ γ₂ : Type*} (p₁ : PMF γ₁) (p₂ : PMF γ₂) :
    (p₁.prod p₂).map Prod.fst = p₁ := by
  classical
  ext x
  rw [prod_eq_bind_map, PMF.map_bind, PMF.bind_apply, tsum_eq_single x]
  · simp [PMF.map_comp, Function.comp_def, PMF.map_apply, p₂.tsum_coe]
  · intro x' hx'
    have h0 : ((p₂.map (fun y ↦ (x', y))).map Prod.fst) x = 0 := by
      rw [PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_congr (fun _ ↦ show
        (if x = x' then p₂ _ else 0) = 0 from ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hx')),
        tsum_zero]
    rw [h0, mul_zero]

/-- The second marginal of `p₁.prod p₂` is `p₂`. -/
@[simp]
theorem map_snd_prod {γ₁ γ₂ : Type*} (p₁ : PMF γ₁) (p₂ : PMF γ₂) :
    (p₁.prod p₂).map Prod.snd = p₂ := by
  classical
  ext y
  rw [prod_eq_bind_map, PMF.map_bind, PMF.bind_apply]
  have h : ∀ x : γ₁, p₁ x * ((p₂.map (fun y' ↦ (x, y'))).map Prod.snd y) = p₁ x * p₂ y := fun x ↦ by
    congr 1; rw [PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'; exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hy')
  simp_rw [h, ENNReal.tsum_mul_right, p₁.tsum_coe, one_mul]

private lemma map_prod_map_prod {α₁ β₁ α₂ β₂ : Type*}
    (p : PMF α₁) (q : PMF β₁) (f : α₁ → α₂) (g : β₁ → β₂) :
    (p.prod q).map (fun z ↦ (f z.1, g z.2)) = (p.map f).prod (q.map g) := by
  simp [prod_eq_bind_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

private lemma pmfKL_map_equiv {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (e : γ₁ ≃ γ₂) (q p : PMF γ₁) :
    pmfKL (q.map e) (p.map e) = pmfKL q p := by
  classical
  have hval : ∀ (r : PMF γ₁) (z : γ₁), (r.map e) (e z) = r z := fun r z ↦ by
    rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro x hx
      split_ifs with h
      · exact absurd (e.injective h).symm hx
      · rfl
  rw [pmfKL_def, pmfKL_def, ← e.sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hval q z, hval p z]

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

private lemma map_glue_coord {δ γ₁ γ₂ γ₂' : Type*}
    (q : PMF δ) (Q_t : δ → PMF γ₁) (π₀ : δ → γ₂) (π₁ : γ₁ → γ₂')
    (q₀ : PMF γ₂) (κ : γ₂ → PMF γ₂')
    (h₀ : q.map π₀ = q₀) (h₁ : ∀ d : δ, (Q_t d).map π₁ = κ (π₀ d)) :
    (pmfGlue q Q_t).map (fun z ↦ (π₀ z.1, π₁ z.2)) = pmfGlue q₀ κ := by
  have hstep : (pmfGlue q Q_t).map (fun z ↦ (π₀ z.1, π₁ z.2)) =
      (q.map π₀).bind fun x ↦ (κ x).map fun y' ↦ (x, y') := by
    simp only [pmfGlue, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind q) (funext fun d ↦ ?_)
    rw [← h₁ d, PMF.map_comp]; rfl
  rw [hstep, h₀]; rfl

private def pmfCond {γ₁ γ₂ : Type*} [Fintype γ₂] (Q : PMF (γ₁ × γ₂)) (p₂ : PMF γ₂)
    (x : γ₁) : PMF γ₂ := by
  classical
  exact if hx : Q.map Prod.fst x = 0 then p₂
  else PMF.normalize (fun y ↦ Q (x, y))
    (by rw [tsum_fintype, ← PMF.map_fst_apply_fintype]; exact hx)
    (by rw [tsum_fintype, ← PMF.map_fst_apply_fintype]; exact (Q.map Prod.fst).apply_ne_top x)

private lemma pmfGlue_pmfCond {γ₁ γ₂ : Type*} [Fintype γ₂] (Q : PMF (γ₁ × γ₂)) (p₂ : PMF γ₂) :
    pmfGlue (Q.map Prod.fst) (pmfCond Q p₂) = Q := by
  ext ⟨x, y⟩; rw [pmfGlue_apply]; dsimp only [pmfCond]
  split_ifs with hx
  · rw [hx, zero_mul]
    have hle : Q (x, y) ≤ ∑ y' : γ₂, Q (x, y') :=
      Finset.single_le_sum (f := fun y' ↦ Q (x, y')) (fun _ _ ↦ zero_le) (Finset.mem_univ y)
    rw [← PMF.map_fst_apply_fintype, hx] at hle
    exact le_antisymm zero_le hle
  · rw [PMF.normalize_apply, tsum_fintype, ← PMF.map_fst_apply_fintype, mul_left_comm,
      ENNReal.mul_inv_cancel hx ((Q.map Prod.fst).apply_ne_top x), mul_one]

private lemma pmfKL_pmfGlue {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (q : PMF γ₁) (κ : γ₁ → PMF γ₂) {p₁ : PMF γ₁} {p₂ : PMF γ₂}
    (hp₁ : ∀ x : γ₁, 0 < p₁ x) (hp₂ : ∀ y : γ₂, 0 < p₂ y) :
    pmfKL (pmfGlue q κ) (p₁.prod p₂) =
      pmfKL q p₁ + ∑ x : γ₁, (q x).toReal * pmfKL (κ x) p₂ := by
  rw [pmfKL_def, Fintype.sum_prod_type]
  have hcell : ∀ (x : γ₁) (y : γ₂),
      (if (pmfGlue q κ (x, y)).toReal = 0 then 0 else
        (pmfGlue q κ (x, y)).toReal *
          Real.log ((pmfGlue q κ (x, y)).toReal / (p₁.prod p₂ (x, y)).toReal)) =
      (if (q x).toReal = 0 then 0 else (q x).toReal * Real.log ((q x).toReal / (p₁ x).toReal)) *
        (κ x y).toReal + (q x).toReal * (if (κ x y).toReal = 0 then 0 else
          (κ x y).toReal * Real.log ((κ x y).toReal / (p₂ y).toReal)) := fun x y ↦ by
    rw [pmfGlue_apply, PMF.prod_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hp1x := ENNReal.toReal_pos (hp₁ x).ne' (p₁.apply_ne_top x)
    have hp2y := ENNReal.toReal_pos (hp₂ y).ne' (p₂.apply_ne_top y)
    by_cases hqx : (q x).toReal = 0
    · simp [hqx]
    · by_cases hky : (κ x y).toReal = 0
      · simp [hky]
      · have hqx_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqx)
        have hky_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hky)
        simp only [hqx, hky, mul_ne_zero hqx hky, ↓reduceIte]
        rw [mul_div_mul_comm, Real.log_mul (div_pos hqx_pos hp1x).ne' (div_pos hky_pos hp2y).ne']
        ring
  simp_rw [fun x ↦ show (∑ y : γ₂, if (pmfGlue q κ (x, y)).toReal = 0 then 0 else
      (pmfGlue q κ (x, y)).toReal *
        Real.log ((pmfGlue q κ (x, y)).toReal / (p₁.prod p₂ (x, y)).toReal)) =
      (if (q x).toReal = 0 then 0 else (q x).toReal * Real.log ((q x).toReal / (p₁ x).toReal)) +
        (q x).toReal * pmfKL (κ x) p₂ by
    simp_rw [hcell x, Finset.sum_add_distrib, ← Finset.mul_sum, (κ x).sum_toReal_eq_one, mul_one,
      pmfKL_def], Finset.sum_add_distrib, pmfKL_def]

/-- **Exact chain rule for finite-alphabet KL divergence** relative to a full-support product
reference law `p₁.prod p₂`. -/
theorem discreteKLDiv_toReal_chain_rule {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (Q : PMF (γ₁ × γ₂)) {p₁ : PMF γ₁} {p₂ : PMF γ₂}
    (hp₁ : ∀ x : γ₁, 0 < p₁ x) (hp₂ : ∀ y : γ₂, 0 < p₂ y) :
    discreteKLDiv (fun z ↦ (Q z).toReal) (fun z ↦ (p₁.prod p₂ z).toReal) =
      discreteKLDiv (fun x ↦ ((Q.map Prod.fst) x).toReal) (fun x ↦ (p₁ x).toReal) +
        ∑ x : γ₁, ((Q.map Prod.fst) x).toReal *
          discreteKLDiv
            (fun y ↦ ((if hx : Q.map Prod.fst x = 0 then p₂
              else PMF.normalize (fun y ↦ Q (x, y))
                (by rw [tsum_fintype, ← PMF.map_fst_apply_fintype]; exact hx)
                (by rw [tsum_fintype, ← PMF.map_fst_apply_fintype]
                    exact (Q.map Prod.fst).apply_ne_top x)) y).toReal)
            (fun y ↦ (p₂ y).toReal) := by
  have h := pmfKL_pmfGlue (Q.map Prod.fst) (pmfCond Q p₂) hp₁ hp₂
  rwa [pmfGlue_pmfCond Q p₂] at h

end FiniteKL

/-! ### One-coordinate and $n$-fold KL coupling lemmas -/

section Coupling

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

private noncomputable def dependenceRatio {α β : Type*}
    (p : PMF (α × β)) (xy : α × β) : ℝ :=
  (p xy).toReal / (((p.map Prod.fst) xy.1).toReal * ((p.map Prod.snd) xy.2).toReal)

private noncomputable def dependenceFloor {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) : ℝ :=
  have : Nonempty (α × β) := let ⟨z, _⟩ := p.support_nonempty; ⟨z⟩
  Finset.univ.inf' Finset.univ_nonempty (dependenceRatio p)

private lemma dependenceFloor_le_ratio {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (x : α) (y : β) :
    dependenceFloor p ≤ dependenceRatio p (x, y) := by
  unfold dependenceFloor; exact Finset.inf'_le (f := dependenceRatio p) (Finset.mem_univ (x, y))

private lemma dependenceFloor_pos_and_le_one {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    0 < dependenceFloor p ∧ dependenceFloor p ≤ 1 := by
  have : Nonempty (α × β) := let ⟨z, _⟩ := p.support_nonempty; ⟨z⟩
  have hpos : 0 < dependenceFloor p := by
    unfold dependenceFloor; rw [Finset.lt_inf'_iff]; intro xy _
    exact div_pos (ENNReal.toReal_pos (hp xy.1 xy.2).ne' (p.apply_ne_top xy)) (mul_pos
      (ENNReal.toReal_pos (fst_pos_of_prod_pos hp xy.1).ne' ((p.map Prod.fst).apply_ne_top xy.1))
      (ENNReal.toReal_pos (snd_pos_of_prod_pos hp xy.2).ne' ((p.map Prod.snd).apply_ne_top xy.2)))
  refine ⟨hpos, ?_⟩
  by_contra hgt; push Not at hgt
  have hlt : ∀ xy : α × β,
      ((p.map Prod.fst) xy.1).toReal * ((p.map Prod.snd) xy.2).toReal < (p xy).toReal := fun xy ↦
    (one_lt_div (mul_pos
      (ENNReal.toReal_pos (fst_pos_of_prod_pos hp xy.1).ne' ((p.map Prod.fst).apply_ne_top xy.1))
      (ENNReal.toReal_pos (snd_pos_of_prod_pos hp xy.2).ne'
        ((p.map Prod.snd).apply_ne_top xy.2)))).mp
      (hgt.trans_le (dependenceFloor_le_ratio p xy.1 xy.2))
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun xy _ ↦ hlt xy)
  have hprod_sum : (∑ xy : α × β,
      ((p.map Prod.fst) xy.1).toReal * ((p.map Prod.snd) xy.2).toReal) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (p.map Prod.snd).sum_toReal_eq_one, mul_one,
      (p.map Prod.fst).sum_toReal_eq_one]
  rw [hprod_sum, p.sum_toReal_eq_one] at hsum_lt; exact lt_irrefl 1 hsum_lt

private noncomputable def marginalFloor {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) : ℝ :=
  have : Nonempty α := let ⟨⟨x, _⟩, _⟩ := p.support_nonempty; ⟨x⟩
  have : Nonempty β := let ⟨⟨_, y⟩, _⟩ := p.support_nonempty; ⟨y⟩
  min (Finset.univ.inf' Finset.univ_nonempty (fun x : α ↦ ((p.map Prod.fst) x).toReal))
    (Finset.univ.inf' Finset.univ_nonempty (fun y : β ↦ ((p.map Prod.snd) y).toReal))

private lemma marginalFloor_pos {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) : 0 < marginalFloor p := by
  unfold marginalFloor; rw [lt_min_iff, Finset.lt_inf'_iff, Finset.lt_inf'_iff]
  exact ⟨fun x _ ↦ ENNReal.toReal_pos (fst_pos_of_prod_pos hp x).ne'
      ((p.map Prod.fst).apply_ne_top x),
    fun y _ ↦ ENNReal.toReal_pos (snd_pos_of_prod_pos hp y).ne' ((p.map Prod.snd).apply_ne_top y)⟩

private lemma marginalFloor_le_fst {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (x : α) : marginalFloor p ≤ ((p.map Prod.fst) x).toReal :=
  (min_le_left _ _).trans (Finset.inf'_le (f := fun x : α ↦ ((p.map Prod.fst) x).toReal)
    (Finset.mem_univ x))

private lemma marginalFloor_le_snd {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (y : β) : marginalFloor p ≤ ((p.map Prod.snd) y).toReal :=
  (min_le_right _ _).trans (Finset.inf'_le (f := fun y : β ↦ ((p.map Prod.snd) y).toReal)
    (Finset.mem_univ y))

private noncomputable def couplingRate {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) : ℝ :=
  1 + 4 / dependenceFloor p +
    8 * (-Real.log (dependenceFloor p)) / (dependenceFloor p ^ 2 * marginalFloor p ^ 2)

private lemma one_lt_couplingRate {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) : 1 < couplingRate p := by
  obtain ⟨hκ_pos, hκ_le1⟩ := dependenceFloor_pos_and_le_one p hp
  have hp0_pos : 0 < marginalFloor p := marginalFloor_pos p hp
  have hlog_nn : 0 ≤ -Real.log (dependenceFloor p) :=
    neg_nonneg.mpr (Real.log_nonpos hκ_pos.le hκ_le1)
  have h1 : 0 < 4 / dependenceFloor p := div_pos (by norm_num) hκ_pos
  have h2 : 0 ≤ 8 * (-Real.log (dependenceFloor p)) /
      (dependenceFloor p ^ 2 * marginalFloor p ^ 2) := by positivity
  unfold couplingRate; linarith

private lemma two_mul_sq_marginal_sub_le_pmfKL {γ : Type*} [Fintype γ]
    (Q P : PMF γ) (hP : ∀ z : γ, 0 < P z) (z₀ : γ) :
    2 * ((Q z₀).toReal - (P z₀).toReal) ^ 2 ≤ pmfKL Q P := by
  classical
  have hpz0_pos : 0 < (P z₀).toReal := ENNReal.toReal_pos (hP z₀).ne' (P.apply_ne_top z₀)
  have hpz0_le1 : (P z₀).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one z₀)
  rcases hpz0_le1.eq_or_lt with hpz0_eq1 | hpz0_lt1
  · have hrest : ∑ z ∈ Finset.univ.erase z₀, (P z).toReal = 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ z₀), P.sum_toReal_eq_one, hpz0_eq1, sub_self]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hrest
    have huniq : ∀ z : γ, z = z₀ := fun z ↦ by
      by_contra hne
      have hz_pos : 0 < (P z).toReal := ENNReal.toReal_pos (hP z).ne' (P.apply_ne_top z)
      linarith [hall_zero z (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z⟩)]
    have hQz0 : (Q z₀).toReal = 1 := by
      have hsum := Q.sum_toReal_eq_one
      rwa [Finset.sum_eq_single z₀ (fun z _ hne ↦ absurd (huniq z) hne)
        (fun h ↦ absurd (Finset.mem_univ z₀) h)] at hsum
    rw [hQz0, hpz0_eq1, sub_self]; simpa using discreteKLDiv_toReal_nonneg Q hP
  · have hbin := two_mul_sq_sub_le_binary_kl ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one z₀)) hpz0_pos hpz0_lt1
    let s : Finset γ := Finset.univ.erase z₀
    have hsumP_s : ∑ z ∈ s, (P z).toReal = 1 - (P z₀).toReal := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ z₀), P.sum_toReal_eq_one]
    have hsumQ_s : ∑ z ∈ s, (Q z).toReal = 1 - (Q z₀).toReal := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ z₀), Q.sum_toReal_eq_one]
    have h1p_pos : 0 < 1 - (P z₀).toReal := by linarith
    let w : γ → ℝ := fun z ↦ (P z).toReal / (1 - (P z₀).toReal)
    have hjensen := convexOn_klFun.map_sum_le (w := w) (p := fun z ↦ (Q z).toReal / (P z).toReal)
      (t := s) (fun z _ ↦ div_nonneg ENNReal.toReal_nonneg h1p_pos.le)
      (by dsimp only [w]; rw [← Finset.sum_div, hsumP_s, div_self h1p_pos.ne'])
      (fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp only [smul_eq_mul] at hjensen
    have hcenter : (∑ z ∈ s, w z * ((Q z).toReal / (P z).toReal)) =
        (1 - (Q z₀).toReal) / (1 - (P z₀).toReal) := by
      rw [Finset.sum_congr rfl (fun z _ ↦ show w z * ((Q z).toReal / (P z).toReal) =
          (Q z).toReal / (1 - (P z₀).toReal) by
        have hpz := (ENNReal.toReal_pos (hP z).ne' (P.apply_ne_top z)).ne'
        dsimp only [w]; field_simp [hpz]), ← Finset.sum_div, hsumQ_s]
    rw [hcenter] at hjensen
    have hscaled : (1 - (P z₀).toReal) * klFun ((1 - (Q z₀).toReal) / (1 - (P z₀).toReal)) ≤
        ∑ z ∈ s, (P z).toReal * klFun ((Q z).toReal / (P z).toReal) := by
      have h := mul_le_mul_of_nonneg_left hjensen h1p_pos.le
      rw [Finset.mul_sum] at h
      exact h.trans_eq (Finset.sum_congr rfl fun z _ ↦ by dsimp only [w]; field_simp [h1p_pos.ne'])
    unfold pmfKL
    rw [discreteKLDiv_toReal_eq_sum_klFun Q hP,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
    linarith

private lemma far_marginal_kl_le {γ : Type*} [Fintype γ]
    {Q P : PMF γ} (hP : ∀ z : γ, 0 < P z) {κ p₀ : ℝ}
    (hκ_pos : 0 < κ) (hlog_nn : 0 ≤ -Real.log κ) (hp₀_pos : 0 < p₀)
    {z₀ : γ} (hp₀_le : p₀ ≤ (P z₀).toReal)
    (hfar : κ / 4 < |(Q z₀).toReal / (P z₀).toReal - 1|) :
    -Real.log κ ≤ 8 * (-Real.log κ) / (κ ^ 2 * p₀ ^ 2) * pmfKL Q P := by
  have hpz_pos := ENNReal.toReal_pos (hP z₀).ne' (P.apply_ne_top z₀)
  have hdiff_gt : κ * p₀ / 4 < |(Q z₀).toReal - (P z₀).toReal| := by
    have h1 := mul_lt_mul_of_pos_left hfar hpz_pos
    have h2 : (P z₀).toReal * |(Q z₀).toReal / (P z₀).toReal - 1| =
        |(Q z₀).toReal - (P z₀).toReal| := by
      rw [← abs_of_pos hpz_pos, ← abs_mul]
      congr 1; rw [abs_of_pos hpz_pos]; field_simp [hpz_pos.ne']
    nlinarith
  have hsq_gt : κ ^ 2 * p₀ ^ 2 / 8 ≤ pmfKL Q P := by
    have hpinsker := two_mul_sq_marginal_sub_le_pmfKL Q P hP z₀
    have hsq : (κ * p₀ / 4) ^ 2 ≤ ((Q z₀).toReal - (P z₀).toReal) ^ 2 := by
      rw [← sq_abs ((Q z₀).toReal - (P z₀).toReal)]
      exact sq_le_sq' (by linarith [abs_nonneg ((Q z₀).toReal - (P z₀).toReal),
        show 0 ≤ κ * p₀ / 4 by positivity]) hdiff_gt.le
    linarith [show 2 * (κ * p₀ / 4) ^ 2 = κ ^ 2 * p₀ ^ 2 / 8 by ring]
  have h1 : 1 ≤ 8 / (κ ^ 2 * p₀ ^ 2) * pmfKL Q P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (sq_pos_of_pos hκ_pos) (sq_pos_of_pos hp₀_pos))]
    linarith
  calc
    -Real.log κ = (-Real.log κ) * 1 := (mul_one _).symm
    _ ≤ (-Real.log κ) * (8 / (κ ^ 2 * p₀ ^ 2) * pmfKL Q P) := mul_le_mul_of_nonneg_left h1 hlog_nn
    _ = 8 * (-Real.log κ) / (κ ^ 2 * p₀ ^ 2) * pmfKL Q P := by ring

private lemma sum_toReal_mul_ratio_sub_one {γ : Type*} [Fintype γ]
    (Q P : PMF γ) (hP : ∀ z : γ, 0 < P z) :
    ∑ z : γ, (P z).toReal * ((Q z).toReal / (P z).toReal - 1) = 0 := by
  have hterm : ∀ z : γ, (P z).toReal * ((Q z).toReal / (P z).toReal - 1) =
      (Q z).toReal - (P z).toReal := fun z ↦ by
    have hpz := (ENNReal.toReal_pos (hP z).ne' (P.apply_ne_top z)).ne'
    field_simp [hpz]
  simp_rw [hterm, Finset.sum_sub_distrib, Q.sum_toReal_eq_one, P.sum_toReal_eq_one, sub_self]

private lemma sum_sq_ratio_sub_one_le {γ : Type*} [Fintype γ]
    (Q P : PMF γ) (hP : ∀ z : γ, 0 < P z)
    (h : ∀ z : γ, |(Q z).toReal / (P z).toReal - 1| ≤ 1 / 2) :
    ∑ z : γ, (P z).toReal * ((Q z).toReal / (P z).toReal - 1) ^ 2 ≤ 4 * pmfKL Q P := by
  unfold pmfKL
  rw [discreteKLDiv_toReal_eq_sum_klFun Q hP, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hpz_pos : 0 < (P z).toReal := ENNReal.toReal_pos (hP z).ne' (P.apply_ne_top z)
  have hq := quarter_sq_le_klFun_one_add (by linarith [(abs_le.mp (h z)).1])
    ((abs_le.mp (h z)).2.trans (by norm_num))
  rw [show 1 + ((Q z).toReal / (P z).toReal - 1) = (Q z).toReal / (P z).toReal by ring] at hq
  nlinarith

private lemma pmfKL_prod_le_of_dependenceFloor {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) (Q₁ : PMF α) (Q₂ : PMF β) :
    pmfKL (Q₁.prod Q₂) p ≤
      pmfKL Q₁ (p.map Prod.fst) + pmfKL Q₂ (p.map Prod.snd) + (-Real.log (dependenceFloor p)) := by
  let pX := p.map Prod.fst; let pY := p.map Prod.snd; let κ := dependenceFloor p
  obtain ⟨hκ_pos, _⟩ := dependenceFloor_pos_and_le_one p hp
  have hterm : ∀ (x : α) (y : β), (if (Q₁.prod Q₂ (x, y)).toReal = 0 then 0 else
        (Q₁.prod Q₂ (x, y)).toReal *
          Real.log ((Q₁.prod Q₂ (x, y)).toReal / (p (x, y)).toReal)) ≤
      (if (Q₁ x).toReal = 0 then 0 else (Q₁ x).toReal * Real.log ((Q₁ x).toReal / (pX x).toReal)) *
        (Q₂ y).toReal + (Q₁ x).toReal * (if (Q₂ y).toReal = 0 then 0 else
        (Q₂ y).toReal * Real.log ((Q₂ y).toReal / (pY y).toReal)) +
      (Q₁ x).toReal * (Q₂ y).toReal * (-Real.log κ) := fun x y ↦ by
    rw [PMF.prod_apply, ENNReal.toReal_mul]
    by_cases hq1 : (Q₁ x).toReal = 0
    · simp [hq1]
    · by_cases hq2 : (Q₂ y).toReal = 0
      · simp [hq2]
      · have hq1_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq1)
        have hq2_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq2)
        have hpx_pos := ENNReal.toReal_pos (fst_pos_of_prod_pos hp x).ne' (pX.apply_ne_top x)
        have hpy_pos := ENNReal.toReal_pos (snd_pos_of_prod_pos hp y).ne' (pY.apply_ne_top y)
        have hpxy_pos := ENNReal.toReal_pos (hp x y).ne' (p.apply_ne_top _)
        simp only [hq1, hq2, mul_ne_zero hq1 hq2, ↓reduceIte]
        have hdiv : ((Q₁ x).toReal * (Q₂ y).toReal) / (p (x, y)).toReal =
            ((Q₁ x).toReal / (pX x).toReal) * ((Q₂ y).toReal / (pY y).toReal) *
              (((pX x).toReal * (pY y).toReal) / (p (x, y)).toReal) := by
          dsimp only [pX, pY]; field_simp [hpx_pos.ne', hpy_pos.ne', hpxy_pos.ne']
        have hratio_pos := div_pos (mul_pos hpx_pos hpy_pos) hpxy_pos
        have hlog_κ : Real.log (((pX x).toReal * (pY y).toReal) / (p (x, y)).toReal) ≤
            -Real.log κ := by
          rw [show ((pX x).toReal * (pY y).toReal) / (p (x, y)).toReal =
            ((p (x, y)).toReal / ((pX x).toReal * (pY y).toReal))⁻¹ from (inv_div _ _).symm,
            Real.log_inv]
          exact neg_le_neg (Real.log_le_log hκ_pos (dependenceFloor_le_ratio p x y))
        rw [hdiv, Real.log_mul (mul_pos (div_pos hq1_pos hpx_pos) (div_pos hq2_pos hpy_pos)).ne'
          hratio_pos.ne', Real.log_mul (div_pos hq1_pos hpx_pos).ne' (div_pos hq2_pos hpy_pos).ne']
        nlinarith [mul_pos hq1_pos hq2_pos]
  rw [pmfKL_def, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm x y).trans_eq ?_
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ x : α, ∑ y : β,
      (if (Q₁ x).toReal = 0 then 0 else (Q₁ x).toReal * Real.log ((Q₁ x).toReal / (pX x).toReal)) *
        (Q₂ y).toReal) = pmfKL Q₁ pX := by
    simp_rw [← Finset.mul_sum, Q₂.sum_toReal_eq_one, mul_one, pmfKL_def]
  have h2 : (∑ x : α, ∑ y : β, (Q₁ x).toReal * (if (Q₂ y).toReal = 0 then 0 else
        (Q₂ y).toReal * Real.log ((Q₂ y).toReal / (pY y).toReal))) = pmfKL Q₂ pY := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, Q₁.sum_toReal_eq_one, one_mul, pmfKL_def]
  have h3 : (∑ x : α, ∑ y : β, (Q₁ x).toReal * (Q₂ y).toReal * (-Real.log κ)) = -Real.log κ := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Q₂.sum_toReal_eq_one, mul_one,
      Q₁.sum_toReal_eq_one, one_mul]
  rw [h1, h2, h3]

private lemma exists_coupling_kl_le_near {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) (Q₁ : PMF α) (Q₂ : PMF β)
    (ha : ∀ x : α, |(Q₁ x).toReal / ((p.map Prod.fst) x).toReal - 1| ≤ dependenceFloor p / 4)
    (hb : ∀ y : β, |(Q₂ y).toReal / ((p.map Prod.snd) y).toReal - 1| ≤ dependenceFloor p / 4) :
    ∃ Q : PMF (α × β), Q.map Prod.fst = Q₁ ∧ Q.map Prod.snd = Q₂ ∧
      pmfKL Q p ≤ couplingRate p * pmfKL Q₁ (p.map Prod.fst) +
        couplingRate p * pmfKL Q₂ (p.map Prod.snd) := by
  let pX := p.map Prod.fst; let pY := p.map Prod.snd; let κ := dependenceFloor p
  obtain ⟨hκ_pos, hκ_le1⟩ := dependenceFloor_pos_and_le_one p hp
  have hpX_pos : ∀ x, 0 < (pX x).toReal :=
    fun x ↦ ENNReal.toReal_pos (fst_pos_of_prod_pos hp x).ne' (pX.apply_ne_top x)
  have hpY_pos : ∀ y, 0 < (pY y).toReal :=
    fun y ↦ ENNReal.toReal_pos (snd_pos_of_prod_pos hp y).ne' (pY.apply_ne_top y)
  have hp_pos : ∀ xy, 0 < (p xy).toReal :=
    fun xy ↦ ENNReal.toReal_pos (hp xy.1 xy.2).ne' (p.apply_ne_top xy)
  let a : α → ℝ := fun x ↦ (Q₁ x).toReal / (pX x).toReal - 1
  let b : β → ℝ := fun y ↦ (Q₂ y).toReal / (pY y).toReal - 1
  let w : α × β → ℝ :=
    fun xy ↦ (p xy).toReal + (pX xy.1).toReal * (pY xy.2).toReal * (a xy.1 + b xy.2)
  have hw_pos : ∀ xy : α × β, 0 < w xy := fun xy ↦ by
    have hprod_pos := mul_pos (hpX_pos xy.1) (hpY_pos xy.2)
    have hp_ge : κ * ((pX xy.1).toReal * (pY xy.2).toReal) ≤ (p xy).toReal :=
      (le_div_iff₀ hprod_pos).mp (dependenceFloor_le_ratio p xy.1 xy.2)
    have hab_lo : -(κ / 2) ≤ a xy.1 + b xy.2 :=
      by linarith [(abs_le.mp (ha xy.1)).1, (abs_le.mp (hb xy.2)).1]
    nlinarith [show -(κ / 2) * ((pX xy.1).toReal * (pY xy.2).toReal) ≤
      (pX xy.1).toReal * (pY xy.2).toReal * (a xy.1 + b xy.2) by nlinarith]
  have ha_sum : ∑ x : α, (pX x).toReal * a x = 0 :=
    sum_toReal_mul_ratio_sub_one Q₁ pX (fst_pos_of_prod_pos hp)
  have hb_sum : ∑ y : β, (pY y).toReal * b y = 0 :=
    sum_toReal_mul_ratio_sub_one Q₂ pY (snd_pos_of_prod_pos hp)
  have hrow_sum : ∀ x : α, ∑ y : β, w (x, y) = (Q₁ x).toReal := fun x ↦ by
    have hp_fst : ∑ y : β, (p (x, y)).toReal = (pX x).toReal := by
      dsimp only [pX]; rw [PMF.map_fst_apply_fintype,
        ENNReal.toReal_sum (fun y _ ↦ p.apply_ne_top (x, y))]
    simp_rw [show ∀ y : β, w (x, y) = (p (x, y)).toReal + ((pX x).toReal * a x) * (pY y).toReal +
        (pX x).toReal * ((pY y).toReal * b y) from fun y ↦ by dsimp only [w]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hp_fst, pY.sum_toReal_eq_one,
      hb_sum, mul_one, mul_zero, add_zero]
    dsimp only [a]; field_simp [(hpX_pos x).ne']; ring
  have hcol_sum : ∀ y : β, ∑ x : α, w (x, y) = (Q₂ y).toReal := fun y ↦ by
    have hp_snd : ∑ x : α, (p (x, y)).toReal = (pY y).toReal := by
      dsimp only [pY]; rw [PMF.map_snd_apply_fintype,
        ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top (x, y))]
    simp_rw [show ∀ x : α, w (x, y) = (p (x, y)).toReal + (pY y).toReal * ((pX x).toReal * a x) +
        ((pY y).toReal * b y) * (pX x).toReal from fun x ↦ by dsimp only [w]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hp_snd, ha_sum,
      pX.sum_toReal_eq_one, mul_zero, add_zero, mul_one]
    dsimp only [b]; field_simp [(hpY_pos y).ne']; ring
  let Q : PMF (α × β) := PMF.ofFintype (fun xy ↦ ENNReal.ofReal (w xy)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xy _ ↦ (hw_pos xy).le), Fintype.sum_prod_type]
    simp_rw [hrow_sum, Q₁.sum_toReal_eq_one, ENNReal.ofReal_one])
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext x; rw [PMF.map_fst_apply_fintype]; simp only [Q, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ (hw_pos (x, y)).le), hrow_sum x,
      ENNReal.ofReal_toReal (Q₁.apply_ne_top x)]
  · ext y; rw [PMF.map_snd_apply_fintype]; simp only [Q, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hw_pos (x, y)).le), hcol_sum y,
      ENNReal.ofReal_toReal (Q₂.apply_ne_top y)]
  · have hkl_Q_sum := discreteKLDiv_toReal_eq_sum_klFun Q (fun xy ↦ hp xy.1 xy.2)
    change pmfKL Q p = _ at hkl_Q_sum
    rw [hkl_Q_sum]
    have hkl_le : ∀ xy : α × β, (p xy).toReal * klFun ((Q xy).toReal / (p xy).toReal) ≤
          κ⁻¹ * ((pX xy.1).toReal * (pY xy.2).toReal * (a xy.1 + b xy.2) ^ 2) := fun xy ↦ by
      let u : ℝ := (pX xy.1).toReal * (pY xy.2).toReal / (p xy).toReal * (a xy.1 + b xy.2)
      have hdiv : (Q xy).toReal / (p xy).toReal = 1 + u := by
        simp only [Q, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_pos xy).le]
        dsimp only [w, u]; field_simp [(hp_pos xy).ne']
      have hinv : (pX xy.1).toReal * (pY xy.2).toReal / (p xy).toReal ≤ κ⁻¹ := by
        rw [show (pX xy.1).toReal * (pY xy.2).toReal / (p xy).toReal =
          ((p xy).toReal / ((pX xy.1).toReal * (pY xy.2).toReal))⁻¹ from (inv_div _ _).symm]
        exact inv_anti₀ hκ_pos (dependenceFloor_le_ratio p xy.1 xy.2)
      have hu_lo : -1 / 2 ≤ u := by
        have hpos_r := div_pos (mul_pos (hpX_pos xy.1) (hpY_pos xy.2)) (hp_pos xy)
        have h_abs : |u| ≤ 1 / 2 := by
          dsimp only [u]; rw [abs_mul, abs_of_pos hpos_r]
          calc
            ((pX xy.1).toReal * (pY xy.2).toReal / (p xy).toReal) * |a xy.1 + b xy.2|
              ≤ κ⁻¹ * (κ / 2) := mul_le_mul hinv
                ((abs_add_le _ _).trans (by linarith [ha xy.1, hb xy.2]))
                (abs_nonneg _) (inv_nonneg.mpr hκ_pos.le)
            _ = 1 / 2 := by rw [← mul_div_assoc, inv_mul_cancel₀ hκ_pos.ne']
        linarith [(abs_le.mp h_abs).1]
      calc
        (p xy).toReal * klFun ((Q xy).toReal / (p xy).toReal)
          ≤ (p xy).toReal * u ^ 2 := by
            rw [hdiv]
            exact mul_le_mul_of_nonneg_left (klFun_one_add_le_sq (by linarith)) (hp_pos xy).le
        _ = ((pX xy.1).toReal * (pY xy.2).toReal / (p xy).toReal) *
              ((pX xy.1).toReal * (pY xy.2).toReal * (a xy.1 + b xy.2) ^ 2) := by
            dsimp only [u]; field_simp [(hp_pos xy).ne']
        _ ≤ κ⁻¹ * ((pX xy.1).toReal * (pY xy.2).toReal * (a xy.1 + b xy.2) ^ 2) :=
            mul_le_mul_of_nonneg_right hinv (mul_nonneg (mul_nonneg (hpX_pos xy.1).le
              (hpY_pos xy.2).le) (sq_nonneg _))
    have hsum_sq : (∑ xy : α × β, (pX xy.1).toReal * (pY xy.2).toReal * (a xy.1 + b xy.2) ^ 2) =
        (∑ x : α, (pX x).toReal * a x ^ 2) + (∑ y : β, (pY y).toReal * b y ^ 2) := by
      rw [Fintype.sum_prod_type]
      simp_rw [show ∀ (x : α) (y : β), (pX x).toReal * (pY y).toReal * (a x + b y) ^ 2 =
          ((pX x).toReal * a x ^ 2) * (pY y).toReal + 2 * ((pX x).toReal * a x) *
            ((pY y).toReal * b y) + (pX x).toReal * ((pY y).toReal * b y ^ 2)
          from fun x y ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        pY.sum_toReal_eq_one, mul_one, hb_sum, mul_zero, add_zero, pX.sum_toReal_eq_one, one_mul]
    have ha_kl : ∑ x : α, (pX x).toReal * a x ^ 2 ≤ 4 * pmfKL Q₁ pX :=
      sum_sq_ratio_sub_one_le Q₁ pX (fst_pos_of_prod_pos hp) (fun x ↦ (ha x).trans (by linarith))
    have hb_kl : ∑ y : β, (pY y).toReal * b y ^ 2 ≤ 4 * pmfKL Q₂ pY :=
      sum_sq_ratio_sub_one_le Q₂ pY (snd_pos_of_prod_pos hp) (fun y ↦ (hb y).trans (by linarith))
    have hr_ge : 4 / κ ≤ couplingRate p := by
      have hlog_nn := neg_nonneg.mpr (Real.log_nonpos hκ_pos.le hκ_le1)
      have hp0_pos := marginalFloor_pos p hp
      have h2 : 0 ≤ 8 * (-Real.log κ) / (κ ^ 2 * marginalFloor p ^ 2) := by positivity
      dsimp only [couplingRate]; linarith
    have h1 := (Finset.sum_le_sum fun xy _ ↦ hkl_le xy).trans_eq (by rw [← Finset.mul_sum, hsum_sq])
    have h2 := mul_le_mul_of_nonneg_left (add_le_add ha_kl hb_kl) (inv_nonneg.mpr hκ_pos.le)
    have h3 : ∑ xy : α × β, (p xy).toReal * klFun ((Q xy).toReal / (p xy).toReal) ≤
        (4 / κ) * pmfKL Q₁ pX + (4 / κ) * pmfKL Q₂ pY := by
      have hmul : κ⁻¹ * (4 * pmfKL Q₁ pX + 4 * pmfKL Q₂ pY) =
          (4 / κ) * pmfKL Q₁ pX + (4 / κ) * pmfKL Q₂ pY := by ring
      linarith [h1.trans h2]
    exact h3.trans (add_le_add
      (mul_le_mul_of_nonneg_right hr_ge (discreteKLDiv_toReal_nonneg Q₁ (fst_pos_of_prod_pos hp)))
      (mul_le_mul_of_nonneg_right hr_ge (discreteKLDiv_toReal_nonneg Q₂ (snd_pos_of_prod_pos hp))))

private lemma exists_coupling_kl_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) (Q₁ : PMF α) (Q₂ : PMF β) :
    ∃ Q : PMF (α × β), Q.map Prod.fst = Q₁ ∧ Q.map Prod.snd = Q₂ ∧
      pmfKL Q p ≤ couplingRate p * pmfKL Q₁ (p.map Prod.fst) +
        couplingRate p * pmfKL Q₂ (p.map Prod.snd) := by
  by_cases hnear :
      (∀ x : α, |(Q₁ x).toReal / ((p.map Prod.fst) x).toReal - 1| ≤ dependenceFloor p / 4) ∧
      (∀ y : β, |(Q₂ y).toReal / ((p.map Prod.snd) y).toReal - 1| ≤ dependenceFloor p / 4)
  · exact exists_coupling_kl_le_near p hp Q₁ Q₂ hnear.1 hnear.2
  · refine ⟨Q₁.prod Q₂, map_fst_prod Q₁ Q₂, map_snd_prod Q₁ Q₂, ?_⟩
    let κ := dependenceFloor p; let p₀ := marginalFloor p
    obtain ⟨hκ_pos, hκ_le1⟩ := dependenceFloor_pos_and_le_one p hp
    have hp₀_pos := marginalFloor_pos p hp
    have hlog_nn := neg_nonneg.mpr (Real.log_nonpos hκ_pos.le hκ_le1)
    have hkl1_nn := discreteKLDiv_toReal_nonneg Q₁ (fst_pos_of_prod_pos hp)
    have hkl2_nn := discreteKLDiv_toReal_nonneg Q₂ (snd_pos_of_prod_pos hp)
    have hr_ge1 : 1 ≤ couplingRate p := (one_lt_couplingRate p hp).le
    have hr_ge_far : 1 + 8 * (-Real.log κ) / (κ ^ 2 * p₀ ^ 2) ≤ couplingRate p := by
      have h4 : 0 ≤ 4 / κ := div_nonneg (by norm_num) hκ_pos.le
      dsimp only [couplingRate]; linarith
    refine (pmfKL_prod_le_of_dependenceFloor p hp Q₁ Q₂).trans ?_
    rw [not_and_or] at hnear
    rcases hnear with hx_far | hy_far
    · obtain ⟨x₀, hx₀⟩ := not_forall.mp hx_far
      have hlog_bound := far_marginal_kl_le (fst_pos_of_prod_pos hp) hκ_pos hlog_nn hp₀_pos
        (marginalFloor_le_fst p x₀) (not_le.mp hx₀)
      exact (by linarith : pmfKL Q₁ (p.map Prod.fst) + pmfKL Q₂ (p.map Prod.snd) + (-Real.log κ) ≤
        (1 + 8 * (-Real.log κ) / (κ ^ 2 * p₀ ^ 2)) * pmfKL Q₁ (p.map Prod.fst) +
          1 * pmfKL Q₂ (p.map Prod.snd)).trans (add_le_add
        (mul_le_mul_of_nonneg_right hr_ge_far hkl1_nn) (mul_le_mul_of_nonneg_right hr_ge1 hkl2_nn))
    · obtain ⟨y₀, hy₀⟩ := not_forall.mp hy_far
      have hlog_bound := far_marginal_kl_le (snd_pos_of_prod_pos hp) hκ_pos hlog_nn hp₀_pos
        (marginalFloor_le_snd p y₀) (not_le.mp hy₀)
      exact (by linarith : pmfKL Q₁ (p.map Prod.fst) + pmfKL Q₂ (p.map Prod.snd) + (-Real.log κ) ≤
        1 * pmfKL Q₁ (p.map Prod.fst) + (1 + 8 * (-Real.log κ) / (κ ^ 2 * p₀ ^ 2)) *
          pmfKL Q₂ (p.map Prod.snd)).trans (add_le_add
        (mul_le_mul_of_nonneg_right hr_ge1 hkl1_nn) (mul_le_mul_of_nonneg_right hr_ge_far hkl2_nn))

private def fstTuple {n : ℕ} {α β : Type*} (xy : Fin n → α × β) : Fin n → α := fun i ↦ (xy i).1

private def sndTuple {n : ℕ} {α β : Type*} (xy : Fin n → α × β) : Fin n → β := fun i ↦ (xy i).2

private lemma pmf_unique_eq {γ : Type*} [Unique γ] (q₁ q₂ : PMF γ) : q₁ = q₂ := by
  have h1 : ∀ q : PMF γ, q default = 1 := fun q ↦ by
    have h := q.tsum_coe; rwa [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h
  ext x; rw [Unique.eq_default x, h1 q₁, h1 q₂]

private lemma pi_succ_eq_map_consEquiv {n : ℕ} {γ : Type*} (p : PMF γ) :
    PMF.pi (fun _ : Fin (n + 1) ↦ p) =
      (p.prod (PMF.pi (fun _ : Fin n ↦ p))).map (Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ)) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ)
  have hsymm : (PMF.pi (fun _ : Fin (n + 1) ↦ p)).map e.symm =
      p.prod (PMF.pi (fun _ : Fin n ↦ p)) := by
    classical
    ext ⟨x₀, x'⟩; rw [PMF.map_apply, tsum_eq_single (e (x₀, x'))]
    · simp only [e.symm_apply_apply, ↓reduceIte, PMF.prod_apply, PMF.pi_apply]
      rw [Fin.prod_univ_succ]; simp [e]
    · intro f hf
      split_ifs with h
      · exact absurd (e.symm_apply_eq.mp h.symm) hf
      · rfl
  rw [← hsymm, PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]

private lemma pmfKL_pi_succ {n : ℕ} {γ : Type*} [Fintype γ]
    (Q : PMF (Fin (n + 1) → γ)) (p : PMF γ) :
    pmfKL Q (PMF.pi (fun _ : Fin (n + 1) ↦ p)) =
      pmfKL (Q.map (Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ)).symm)
        (p.prod (PMF.pi (fun _ : Fin n ↦ p))) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ)
  rw [← pmfKL_map_equiv e.symm, pi_succ_eq_map_consEquiv p, PMF.map_comp,
    Equiv.symm_comp_self, PMF.map_id]

private lemma consEquiv_comp_map {n : ℕ} {γ δ : Type*} (π : γ → δ) :
    (fun (z : Fin (n + 1) → γ) (i : Fin (n + 1)) ↦ π (z i)) ∘
        Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ) =
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ δ) ∘
        (fun z : γ × (Fin n → γ) ↦ (π z.1, fun i ↦ π (z.2 i))) := by
  ext ⟨x₀, x'⟩ i; refine Fin.cases ?_ ?_ i <;> simp

/-- Pushing an $n$-fold i.i.d. product law `PMF.pi (fun _ : Fin n ↦ p)` forward by a coordinatewise
map `fun z i ↦ π (z i)` yields `PMF.pi (fun _ : Fin n ↦ p.map π)`. -/
theorem map_coordTuple_pi {n : ℕ} {γ δ : Type*} (p : PMF γ) (π : γ → δ) :
    (PMF.pi (fun _ : Fin n ↦ p)).map (fun z i ↦ π (z i)) = PMF.pi (fun _ : Fin n ↦ p.map π) := by
  induction n with
  | zero => exact pmf_unique_eq _ _
  | succ n ih =>
    rw [pi_succ_eq_map_consEquiv p, pi_succ_eq_map_consEquiv (p.map π), PMF.map_comp,
      consEquiv_comp_map π, ← PMF.map_comp, ← ih]
    exact congrArg (PMF.map _) (map_prod_map_prod p (PMF.pi fun _ ↦ p) π (fun z i ↦ π (z i)))

private lemma map_consEquiv_pmfGlue {n : ℕ} {γ δ : Type*} (q : PMF γ) (Q_t : γ → PMF (Fin n → γ))
    (π : γ → δ) (q₀ : PMF δ) (κ : δ → PMF (Fin n → δ))
    (h₀ : q.map π = q₀) (h₁ : ∀ c : γ, (Q_t c).map (fun z i ↦ π (z i)) = κ (π c)) :
    ((pmfGlue q Q_t).map (Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ))).map (fun z i ↦ π (z i)) =
      (pmfGlue q₀ κ).map (Fin.consEquiv (fun _ : Fin (n + 1) ↦ δ)) := by
  rw [PMF.map_comp, consEquiv_comp_map π, ← PMF.map_comp,
    map_glue_coord q Q_t π (fun z i ↦ π (z i)) q₀ κ h₀ h₁]

private lemma exists_coupling_pi_kl_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) (n : ℕ)
    (Q₁ : PMF (Fin n → α)) (Q₂ : PMF (Fin n → β)) :
    ∃ Q : PMF (Fin n → α × β),
      Q.map fstTuple = Q₁ ∧ Q.map sndTuple = Q₂ ∧
      pmfKL Q (PMF.pi (fun _ : Fin n ↦ p)) ≤
        couplingRate p * pmfKL Q₁ (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst)) +
          couplingRate p * pmfKL Q₂ (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd)) := by
  let pX := p.map Prod.fst
  let pY := p.map Prod.snd
  let r := couplingRate p
  induction n with
  | zero =>
    refine ⟨PMF.pi (fun _ : Fin 0 ↦ p), pmf_unique_eq _ _, pmf_unique_eq _ _, ?_⟩
    rw [pmfKL_self, pmf_unique_eq Q₁ (PMF.pi (fun _ : Fin 0 ↦ pX)), pmfKL_self,
      pmf_unique_eq Q₂ (PMF.pi (fun _ : Fin 0 ↦ pY)), pmfKL_self]
    ring_nf; exact le_rfl
  | succ n ih =>
    let eα := Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)
    let eβ := Fin.consEquiv (fun _ : Fin (n + 1) ↦ β)
    let eαβ := Fin.consEquiv (fun _ : Fin (n + 1) ↦ α × β)
    let Q₁' := Q₁.map eα.symm; let Q₂' := Q₂.map eβ.symm
    let q₁ := Q₁'.map Prod.fst; let q₂ := Q₂'.map Prod.fst
    let P_n := PMF.pi (fun _ : Fin n ↦ p)
    let PX_n := PMF.pi (fun _ : Fin n ↦ pX); let PY_n := PMF.pi (fun _ : Fin n ↦ pY)
    have hP_pos : ∀ z, 0 < P_n z :=
      fun z ↦ (PMF.pi_apply_ne_zero (fun _ xy ↦ (hp xy.1 xy.2).ne') z).bot_lt
    have hPX_pos : ∀ x, 0 < PX_n x :=
      fun x ↦ (PMF.pi_apply_ne_zero (fun _ a ↦ (fst_pos_of_prod_pos hp a).ne') x).bot_lt
    have hPY_pos : ∀ y, 0 < PY_n y :=
      fun y ↦ (PMF.pi_apply_ne_zero (fun _ b ↦ (snd_pos_of_prod_pos hp b).ne') y).bot_lt
    let κ₁ := pmfCond Q₁' PX_n; let κ₂ := pmfCond Q₂' PY_n
    obtain ⟨q, hq_fst, hq_snd, hq_kl⟩ := exists_coupling_kl_le p hp q₁ q₂
    choose Q_t hQt_fst hQt_snd hQt_kl using fun xy : α × β ↦ ih (κ₁ xy.1) (κ₂ xy.2)
    let Q := (pmfGlue q Q_t).map eαβ
    have hQ_fst : Q.map fstTuple = Q₁ := by
      change ((pmfGlue q Q_t).map eαβ).map (fun z i ↦ Prod.fst (z i)) = Q₁
      rw [map_consEquiv_pmfGlue q Q_t Prod.fst q₁ κ₁ hq_fst hQt_fst, pmfGlue_pmfCond Q₁' PX_n,
        PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]
    have hQ_snd : Q.map sndTuple = Q₂ := by
      change ((pmfGlue q Q_t).map eαβ).map (fun z i ↦ Prod.snd (z i)) = Q₂
      rw [map_consEquiv_pmfGlue q Q_t Prod.snd q₂ κ₂ hq_snd hQt_snd, pmfGlue_pmfCond Q₂' PY_n,
        PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]
    refine ⟨Q, hQ_fst, hQ_snd, ?_⟩
    have hkl_Q : pmfKL Q (PMF.pi (fun _ : Fin (n + 1) ↦ p)) =
        pmfKL (pmfGlue q Q_t) (p.prod P_n) := by
      dsimp only [Q, P_n]; rw [pi_succ_eq_map_consEquiv p, pmfKL_map_equiv eαβ]
    have hsum_q₁ : ∑ xy : α × β, (q xy).toReal * pmfKL (κ₁ xy.1) PX_n =
        ∑ x : α, (q₁ x).toReal * pmfKL (κ₁ x) PX_n :=
      (sum_toReal_map q Prod.fst (fun x ↦ pmfKL (κ₁ x) PX_n)).symm.trans (by rw [hq_fst])
    have hsum_q₂ : ∑ xy : α × β, (q xy).toReal * pmfKL (κ₂ xy.2) PY_n =
        ∑ y : β, (q₂ y).toReal * pmfKL (κ₂ y) PY_n :=
      (sum_toReal_map q Prod.snd (fun y ↦ pmfKL (κ₂ y) PY_n)).symm.trans (by rw [hq_snd])
    have hchain₁ : pmfKL Q₁' (pX.prod PX_n) =
        pmfKL q₁ pX + ∑ x : α, (q₁ x).toReal * pmfKL (κ₁ x) PX_n :=
      discreteKLDiv_toReal_chain_rule Q₁' (fst_pos_of_prod_pos hp) hPX_pos
    have hchain₂ : pmfKL Q₂' (pY.prod PY_n) =
        pmfKL q₂ pY + ∑ y : β, (q₂ y).toReal * pmfKL (κ₂ y) PY_n :=
      discreteKLDiv_toReal_chain_rule Q₂' (snd_pos_of_prod_pos hp) hPY_pos
    rw [hkl_Q, pmfKL_pi_succ Q₁ pX, pmfKL_pi_succ Q₂ pY,
      pmfKL_pmfGlue q Q_t (fun xy ↦ hp xy.1 xy.2) hP_pos]
    change _ ≤ couplingRate p * pmfKL Q₁' (pX.prod PX_n) +
      couplingRate p * pmfKL Q₂' (pY.prod PY_n)
    rw [hchain₁, hchain₂]
    have hmul : ∀ xy : α × β, (q xy).toReal *
        (couplingRate p * pmfKL (κ₁ xy.1) PX_n + couplingRate p * pmfKL (κ₂ xy.2) PY_n) =
          couplingRate p * ((q xy).toReal * pmfKL (κ₁ xy.1) PX_n) +
            couplingRate p * ((q xy).toReal * pmfKL (κ₂ xy.2) PY_n) := fun _ ↦ by ring
    refine (add_le_add hq_kl (Finset.sum_le_sum fun xy _ ↦
      mul_le_mul_of_nonneg_left (hQt_kl xy) ENNReal.toReal_nonneg)).trans_eq ?_
    change couplingRate p * pmfKL q₁ pX + couplingRate p * pmfKL q₂ pY +
        ∑ xy : α × β, (q xy).toReal *
          (couplingRate p * pmfKL (κ₁ xy.1) PX_n + couplingRate p * pmfKL (κ₂ xy.2) PY_n) =
      couplingRate p * (pmfKL q₁ pX + ∑ x : α, (q₁ x).toReal * pmfKL (κ₁ x) PX_n) +
        couplingRate p * (pmfKL q₂ pY + ∑ y : β, (q₂ y).toReal * pmfKL (κ₂ y) PY_n)
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_q₁, hsum_q₂]; ring

/-- **Single-coordinate KL coupling theorem**: for any full-support `p : PMF (α × β)`, there exists
$r > 1$ such that every pair `(Q₁, Q₂)` of marginals on `α` and `β` admits a coupling `Q` on `α × β`
with $D_{\mathrm{KL}}(Q \Vert p) \le r \, D_{\mathrm{KL}}(Q_1 \Vert p_X) +
r \, D_{\mathrm{KL}}(Q_2 \Vert p_Y)$. -/
theorem exists_pmf_coupling_kl_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ r : ℝ, 1 < r ∧ ∀ (Q₁ : PMF α) (Q₂ : PMF β),
      ∃ Q : PMF (α × β), Q.map Prod.fst = Q₁ ∧ Q.map Prod.snd = Q₂ ∧
        discreteKLDiv (fun z ↦ (Q z).toReal) (fun z ↦ (p z).toReal) ≤
          r * discreteKLDiv (fun x ↦ (Q₁ x).toReal) (fun x ↦ ((p.map Prod.fst) x).toReal) +
            r * discreteKLDiv (fun y ↦ (Q₂ y).toReal) (fun y ↦ ((p.map Prod.snd) y).toReal) :=
  ⟨couplingRate p, one_lt_couplingRate p hp, fun Q₁ Q₂ ↦ exists_coupling_kl_le p hp Q₁ Q₂⟩

/-- **Tensorized $n$-fold KL coupling theorem**: for any full-support `p : PMF (α × β)`, there
exists $r > 1$ (independent of $n, Q_1, Q_2$) such that every pair `(Q₁, Q₂)` on `Fin n → α` and
`Fin n → β` admits a coupling `Q` on `Fin n → α × β` with
$D_{\mathrm{KL}}(Q \Vert p^{\otimes n}) \le r \, D_{\mathrm{KL}}(Q_1 \Vert p_X^{\otimes n}) +
r \, D_{\mathrm{KL}}(Q_2 \Vert p_Y^{\otimes n})$. -/
theorem exists_pmf_pi_coupling_kl_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (hp : ∀ x y, 0 < p (x, y)) :
    ∃ r : ℝ, 1 < r ∧ ∀ (n : ℕ) (Q₁ : PMF (Fin n → α)) (Q₂ : PMF (Fin n → β)),
      ∃ Q : PMF (Fin n → α × β),
        Q.map (fun xy i ↦ (xy i).1) = Q₁ ∧ Q.map (fun xy i ↦ (xy i).2) = Q₂ ∧
        discreteKLDiv (fun z ↦ (Q z).toReal) (fun z ↦ (PMF.pi (fun _ : Fin n ↦ p) z).toReal) ≤
          r * discreteKLDiv (fun x ↦ (Q₁ x).toReal)
              (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal) +
            r * discreteKLDiv (fun y ↦ (Q₂ y).toReal)
              (fun y ↦ (PMF.pi (fun _ : Fin n ↦ p.map Prod.snd) y).toReal) :=
  ⟨couplingRate p, one_lt_couplingRate p hp, fun n Q₁ Q₂ ↦ exists_coupling_pi_kl_le p hp n Q₁ Q₂⟩

end Coupling

end InformationTheory

end
