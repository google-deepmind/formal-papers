module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Continuous Duals of Dependent $\ell^p$-Direct Sums and Hölder Equality

Let $1 \le q < \infty$ and let $p$ be the Hölder conjugate exponent of $q$. Over scalars
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, for any family $\{E_i\}_{i \in \iota}$ of normed
$\mathbb{K}$-spaces, this module identifies the continuous dual $(\bigoplus_{i \in \iota} E_i)_q^*$
isometrically with the $\ell^p$-direct sum $(\bigoplus_{i \in \iota} E_i^*)_p$ via the coordinate
pairing $(g_i) \mapsto \bigl((x_i) \mapsto \sum_i g_i(x_i)\bigr)$.

When $1 < p, q < \infty$, we also establish the coordinatewise Hölder-equality and unit-duality-set
characterization for norm-one pairs $(x, g)$ attaining $\mathrm{Re}(g(x)) = 1$ (and in fact
$g_i(x_i) = \|g_i\|\,\|x_i\|$ and $\|x_i\|^p = \|g_i\|^q$ for every $i$).

## Main declarations

* `ContinuousLinearMap.norm_comp_lp_single_le`, `ContinuousLinearMap.hasSum_lp_single_comp`:
  coordinate functionals and series expansion for continuous linear functionals on `lp E q`
  (`q ≠ ∞`).
* `ContinuousLinearMap.sum_norm_comp_lp_single_rpow_le`: finite-partial-sum $\ell^p$-norm bound on
  the coordinate functionals of `f : StrongDual 𝕜 (lp E q)` for $1 < p, q < \infty$.
* `lp.sumDualEquiv`: isometric equivalence
  `lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q)`.
* `lp.sumDualEquiv_apply`, `lp.sumDualEquiv_apply_single`, `lp.sumDualEquiv_symm_apply`,
  `lp.sumDualEquiv_symm_apply_apply`, `lp.norm_rpow_eq_tsum_norm_comp_lp_single_rpow`,
  `lp.norm_eq_ciSup_norm_comp_lp_single`: evaluation and dual-norm formulas on `lp E q`.
* `lp.apply_eq_norm_mul_and_norm_rpow_eq_of_unit_pairing` and
  `lp.apply_eq_norm_mul_and_norm_rpow_eq_of_dual_unit_pairing`: Hölder equality characterization
  of unit duality pairs on `lp E p`.

## References

* Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property*, arXiv:2404.11970 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal RCLike

namespace ContinuousLinearMap

variable {𝕜 ι : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The `i`-th coordinate functional of `f : StrongDual 𝕜 (lp E q)` has norm at most `‖f‖`. -/
theorem norm_comp_lp_single_le [DecidableEq ι] (f : StrongDual 𝕜 (lp E q)) (i : ι) :
    ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ≤ ‖f‖ := by
  refine opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
  calc ‖f (lp.single q i v)‖ ≤ ‖f‖ * ‖lp.single q i v‖ := f.le_opNorm _
    _ = ‖f‖ * ‖v‖ := by rw [lp.norm_single (zero_lt_one.trans_le Fact.out)]

/-- For `q < ∞`, every continuous linear functional on `lp E q` is the sum of its coordinate
actions. -/
theorem hasSum_lp_single_comp [DecidableEq ι] (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q))
    (x : lp E q) :
    HasSum (fun i ↦ (f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) (x i)) (f x) := by
  simpa only [Function.comp_def, comp_apply, lp.singleContinuousLinearMap_apply] using
    (lp.hasSum_single hq x).map f f.continuous

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

private lemma sum_norm_comp_apply_rpow_le [DecidableEq ι] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (s : Finset ι) (u : ∀ i, E i) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) :
    ∑ i ∈ s, ‖f (lp.single q i (u i))‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp₀ : 0 < p.toReal := h.pos
  have hq₁ : 1 < q.toReal := h.symm.lt
  have hpow {t : ℝ} (ht : 0 ≤ t) : (t ^ (p.toReal - 1)) ^ q.toReal = t ^ p.toReal := by
    rw [← Real.rpow_mul ht, h.sub_one_mul_conj]
  set c : ι → 𝕜 := fun i ↦ f (lp.single q i (u i))
  have hex_rot : ∀ i, ∃ θ : 𝕜, ‖θ‖ = 1 ∧ θ * c i = (‖c i‖ : 𝕜) := by
    intro i
    rcases eq_or_ne (c i) 0 with hci | hci
    · exact ⟨1, by simp, by simp [hci]⟩
    · refine ⟨(‖c i‖ : 𝕜) / c i, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hci)]
      · rw [div_mul_cancel₀ _ hci]
  choose θ hθ_norm hθ_mul using hex_rot
  set w : ∀ i, E i := fun i ↦ (θ i * ((‖c i‖ ^ (p.toReal - 1) : ℝ) : 𝕜)) • u i
  have hcw (i : ι) : f (lp.single q i (w i)) = ((‖c i‖ ^ p.toReal : ℝ) : 𝕜) := by
    have hsmul : lp.single q i (w i) =
        (θ i * ((‖c i‖ ^ (p.toReal - 1) : ℝ) : 𝕜)) • lp.single q i (u i) := by
      simp [w, lp.single_smul]
    rw [hsmul, f.map_smul, smul_eq_mul]
    rcases eq_or_ne (c i) 0 with hci | hci
    · simp [c, hci, Real.zero_rpow hp₀.ne']
    · have hnorm_pos : 0 < ‖c i‖ := norm_pos_iff.mpr hci
      calc (θ i * ((‖c i‖ ^ (p.toReal - 1) : ℝ) : 𝕜)) * f (lp.single q i (u i))
          = ((‖c i‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * (θ i * c i) := by ring
        _ = ((‖c i‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * (‖c i‖ : 𝕜) := by rw [hθ_mul i]
        _ = ((‖c i‖ ^ (p.toReal - 1) * ‖c i‖ ^ (1 : ℝ) : ℝ) : 𝕜) := by
            rw [Real.rpow_one]; norm_cast
        _ = ((‖c i‖ ^ p.toReal : ℝ) : 𝕜) := by
            congr 1
            rw [← Real.rpow_add hnorm_pos, sub_add_cancel]
  have hw (i : ι) (hi : i ∈ s) : ‖w i‖ ^ q.toReal ≤ ‖c i‖ ^ p.toReal := by
    have hnw : ‖w i‖ ≤ ‖c i‖ ^ (p.toReal - 1) := by
      dsimp only [w]
      rw [norm_smul, norm_mul, hθ_norm i, one_mul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hu i hi)
    calc ‖w i‖ ^ q.toReal
        ≤ (‖c i‖ ^ (p.toReal - 1)) ^ q.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hnw (by linarith)
      _ = ‖c i‖ ^ p.toReal := hpow (norm_nonneg _)
  set v : lp E q := ∑ i ∈ s, lp.single q i (w i)
  set S : ℝ := ∑ i ∈ s, ‖c i‖ ^ p.toReal
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hv_le : ‖v‖ ^ q.toReal ≤ S := by
    rw [lp.norm_sum_single (zero_lt_one.trans hq₁)]
    exact Finset.sum_le_sum hw
  have hfv : f v = (S : 𝕜) := by
    simp [v, S, map_sum, hcw]
  have hfv_norm : S ≤ ‖f‖ * ‖v‖ := by
    calc S = ‖(S : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hS]
      _ = ‖f v‖ := by rw [hfv]
      _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
  rcases (norm_nonneg v).eq_or_lt with hv₀ | hv₀
  · have hS₀ : S = 0 := le_antisymm (by rw [← hv₀, mul_zero] at hfv_norm; exact hfv_norm) hS
    change S ≤ ‖f‖ ^ p.toReal
    rw [hS₀]
    positivity
  have hS_pos : 0 < S := by
    by_contra! hle
    have hS₀ : S = 0 := le_antisymm hle hS
    have hvq₀ : ‖v‖ ^ q.toReal = 0 := le_antisymm (hS₀ ▸ hv_le) (by positivity)
    have hvn : ‖v‖ = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos hv₀ q.toReal).ne' hvq₀
    exact hv₀.ne' hvn
  have hv_le_S : ‖v‖ ≤ S ^ (q.toReal)⁻¹ := by
    calc ‖v‖ = (‖v‖ ^ q.toReal) ^ (q.toReal)⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg v) (by linarith)).symm
      _ ≤ S ^ (q.toReal)⁻¹ := Real.rpow_le_rpow (by positivity) hv_le (by positivity)
  have hS_pow : S ^ (1 - (q.toReal)⁻¹) ≤ ‖f‖ := by
    have h1 : S ^ (1 - (q.toReal)⁻¹) * S ^ (q.toReal)⁻¹ = S := by
      rw [← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
    have h2 : S ^ (1 - (q.toReal)⁻¹) * S ^ (q.toReal)⁻¹ ≤ ‖f‖ * S ^ (q.toReal)⁻¹ :=
      h1.symm ▸ hfv_norm.trans (mul_le_mul_of_nonneg_left hv_le_S (norm_nonneg f))
    exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hS_pos _)
  have hqinv : (1 - (q.toReal)⁻¹) * p.toReal = 1 := by
    have hinv := h.inv_add_inv_eq_one
    have hpne : p.toReal ≠ 0 := hp₀.ne'
    calc (1 - (q.toReal)⁻¹) * p.toReal = (p.toReal)⁻¹ * p.toReal := by
          congr 1; linarith
      _ = 1 := inv_mul_cancel₀ hpne
  calc ∑ i ∈ s, ‖c i‖ ^ p.toReal
      = S := rfl
    _ = (S ^ (1 - (q.toReal)⁻¹)) ^ p.toReal := by
        rw [← Real.rpow_mul hS, hqinv, Real.rpow_one]
    _ ≤ ‖f‖ ^ p.toReal := Real.rpow_le_rpow (by positivity) hS_pow hp₀.le

/-- For Hölder conjugate exponents `1 < p, q < ∞`, the coordinate functionals of
`f : StrongDual 𝕜 (lp E q)` satisfy
`∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p ≤ ‖f‖ ^ p` on every finite set
`s`. -/
theorem sum_norm_comp_lp_single_rpow_le [DecidableEq ι] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (s : Finset ι) :
    ∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp₀ : 0 < p.toReal := h.pos
  suffices hδ : ∀ δ : ℝ, 0 < δ → δ < 1 →
      δ ^ p.toReal * ∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal ≤
        ‖f‖ ^ p.toReal by
    by_contra! hgt
    set S := ∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal
    have hS : 0 < S := lt_of_le_of_lt (by positivity) hgt
    set r : ℝ := (‖f‖ ^ p.toReal / S) ^ (p.toReal)⁻¹
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < 1 := by
      have hdiv : ‖f‖ ^ p.toReal / S < 1 := (div_lt_one hS).mpr hgt
      calc r < (1 : ℝ) ^ (p.toReal)⁻¹ := Real.rpow_lt_rpow (by positivity) hdiv (inv_pos.mpr hp₀)
        _ = 1 := Real.one_rpow _
    set δ := (r + 1) / 2 with hδ_def
    have hδ0 : 0 < δ := by linarith
    have hδ1 : δ < 1 := by linarith
    have hrδ : r < δ := by linarith
    have hpow_lt : ‖f‖ ^ p.toReal / S < δ ^ p.toReal := by
      have hreq : r ^ p.toReal = ‖f‖ ^ p.toReal / S :=
        Real.rpow_inv_rpow (by positivity) hp₀.ne'
      rw [← hreq]
      exact Real.rpow_lt_rpow hr_nn hrδ hp₀
    have hlt' : ‖f‖ ^ p.toReal < δ ^ p.toReal * S := (div_lt_iff₀ hS).mp hpow_lt
    linarith [hδ δ hδ0 hδ1]
  intro δ hδ0 hδ1
  set c : ∀ i, StrongDual 𝕜 (E i) := fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)
  have hex_u : ∀ i : ι, ∃ u : E i, ‖u‖ ≤ 1 ∧ δ * ‖c i‖ ≤ ‖(c i) u‖ := by
    intro i
    by_cases hci : c i = 0
    · exact ⟨0, by simp, by simp [hci]⟩
    · have hcpos : 0 < ‖c i‖ := norm_pos_iff.mpr hci
      have hnot : ¬ ∀ x : E i, ‖(c i) x‖ ≤ (δ * ‖c i‖) * ‖x‖ := by
        intro hb
        have := (c i).opNorm_le_bound (by positivity) hb
        nlinarith
      push Not at hnot
      obtain ⟨w, hw⟩ := hnot
      have hw_pos : 0 < ‖w‖ := by
        by_contra! hw0
        have hwz : w = 0 := norm_eq_zero.mp (le_antisymm hw0 (norm_nonneg w))
        simp [hwz] at hw
      refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, ?_, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_eq_div, le_div_iff₀ hw_pos]
        exact hw.le
  choose u hu_norm hu_val using hex_u
  calc δ ^ p.toReal * ∑ i ∈ s, ‖c i‖ ^ p.toReal
      = ∑ i ∈ s, (δ * ‖c i‖) ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.mul_rpow hδ0.le (norm_nonneg _)]
    _ ≤ ∑ i ∈ s, ‖(c i) (u i)‖ ^ p.toReal := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Real.rpow_le_rpow (by positivity) (hu_val i) hp₀.le
    _ = ∑ i ∈ s, ‖f (lp.single q i (u i))‖ ^ p.toReal := rfl
    _ ≤ ‖f‖ ^ p.toReal := sum_norm_comp_apply_rpow_le hp hq f s u (fun i _ ↦ hu_norm i)

end ContinuousLinearMap

namespace lp

section Duality

variable {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

section Coordinates

variable [DecidableEq ι]

/-- For `q < ∞`, the coordinate functionals of any `f : StrongDual 𝕜 (lp E q)` form an
`ℓ^p`-summable family. -/
theorem memℓp_comp_lp_single (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) :
    Memℓp (fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨‖f‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact f.norm_comp_lp_single_le i
  · exact memℓp_gen' (f.sum_norm_comp_lp_single_rpow_le hp hq)

/-- If the coordinates of `g : lp (StrongDual ∘ E) p` agree with the coordinate functionals of
`f : StrongDual 𝕜 (lp E q)` (`q < ∞`), then `‖g‖ ≤ ‖f‖`. -/
theorem norm_le_of_forall_eq_comp_lp_single (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q))
    (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p)
    (hg : ∀ i, g i = f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) : ‖g‖ ≤ ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact norm_le_of_forall_le (norm_nonneg f) fun i ↦ hg i ▸ f.norm_comp_lp_single_le i
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
    refine norm_le_of_forall_sum_le hp₀ (norm_nonneg f) fun s ↦ ?_
    simpa only [hg] using f.sum_norm_comp_lp_single_rpow_le hp hq s

end Coordinates

variable (𝕜 E p q)

/-- The isometric duality between the `ℓ^p`-direct sum of duals and the continuous dual of the
`ℓ^q`-direct sum `lp E q`, for Hölder conjugate exponents `p` and `q` with `q < ∞`. It sends
`g` to the functional `x ↦ ∑' i, (g i) (x i)`. -/
def sumDualEquiv (hq : q ≠ ∞) :
    lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q) := by
  classical
  have hid (i : ι) : ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))‖ ≤ ((1 : NNReal) : ℝ) := by
    simpa using ContinuousLinearMap.norm_id_le (E := StrongDual 𝕜 (E i))
  let P : lp (fun i ↦ StrongDual 𝕜 (E i)) p →L[𝕜] StrongDual 𝕜 (lp E q) :=
    dualPairing (𝕜 := 𝕜) p q (fun i ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))) hid
  have hP (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (i : ι) :
      (P g).comp (lp.singleContinuousLinearMap 𝕜 E q i) = g i := by
    ext v
    have hsum : HasSum (fun j ↦ (g j) (lp.single q i v j)) ((P g) (lp.single q i v)) := by
      change HasSum (fun j ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E j)) (g j)
        (lp.single q i v j)) (dualPairing p q _ hid g (lp.single q i v))
      have hmem : Memℓp (fun j ↦ (g j) (lp.single q i v j)) 1 :=
        (lp.holder 1 (fun j ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E j))) hid g
          (lp.single q i v)).memℓp
      exact hmem.summable_of_one.hasSum
    have hsingle : ∀ j ≠ i, (g j) (lp.single q i v j) = 0 := by
      intro j hj
      simp [lp.single_apply, hj]
    have hval : (P g) (lp.single q i v) = (g i) v := by
      rw [← hsum.tsum_eq, tsum_eq_single i hsingle]
      simp [lp.single_apply]
    simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply] using hval
  have hnorm (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p) : ‖P g‖ = ‖g‖ := by
    refine le_antisymm ((P.le_opNorm g).trans ?_)
      (norm_le_of_forall_eq_comp_lp_single hq (P g) g fun i ↦ (hP g i).symm)
    simpa using mul_le_mul_of_nonneg_right
      (norm_dualPairing (p := p) (q := q)
        (fun i ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))) hid)
      (norm_nonneg g)
  refine LinearIsometryEquiv.ofSurjective { P.toLinearMap with norm_map' := hnorm } fun f ↦ ?_
  refine ⟨⟨fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i), memℓp_comp_lp_single hq f⟩,
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  simp only [LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, P, dualPairing_apply,
    ContinuousLinearMap.id_apply]
  exact (f.hasSum_lp_single_comp hq x).tsum_eq

variable {𝕜 E p q}

/-- Evaluation of the coordinate pairing `lp.sumDualEquiv`. -/
theorem sumDualEquiv_apply (hq : q ≠ ∞) (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (x : lp E q) :
    sumDualEquiv 𝕜 E p q hq g x = ∑' i, g i (x i) := by
  rfl

/-- Evaluation of `lp.sumDualEquiv` on a single coordinate vector `lp.single q i v`. -/
@[simp]
theorem sumDualEquiv_apply_single [DecidableEq ι] (hq : q ≠ ∞)
    (g : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (i : ι) (v : E i) :
    sumDualEquiv 𝕜 E p q hq g (lp.single q i v) = g i v := by
  rw [sumDualEquiv_apply]
  have hsingle : ∀ j ≠ i, g j (lp.single q i v j) = 0 := by
    intro j hj
    simp [lp.single_apply, hj]
  rw [tsum_eq_single i hsingle]
  simp [lp.single_apply]

/-- The inverse of `lp.sumDualEquiv` recovers the `i`-th coordinate functional by composing with
`lp.singleContinuousLinearMap 𝕜 E q i`. -/
@[simp]
theorem sumDualEquiv_symm_apply [DecidableEq ι] (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) (i : ι) :
    (sumDualEquiv 𝕜 E p q hq).symm f i = f.comp (lp.singleContinuousLinearMap 𝕜 E q i) := by
  ext v
  have h := congrArg (fun φ : StrongDual 𝕜 (lp E q) ↦ φ (lp.single q i v))
    ((sumDualEquiv 𝕜 E p q hq).apply_symm_apply f)
  simpa only [sumDualEquiv_apply_single, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply] using h

/-- Pointwise evaluation of `(lp.sumDualEquiv 𝕜 E p q hq).symm f i` at `v : E i`. -/
theorem sumDualEquiv_symm_apply_apply [DecidableEq ι] (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (i : ι) (v : E i) :
    ((sumDualEquiv 𝕜 E p q hq).symm f i) v = f (lp.single q i v) := by
  simp

/-- For Hölder conjugate exponents `1 < p, q < ∞`, the `p`-th power of the norm of a functional
`f` on `lp E q` equals `∑' i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p`. -/
theorem norm_rpow_eq_tsum_norm_comp_lp_single_rpow [DecidableEq ι] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) :
    ‖f‖ ^ p.toReal = ∑' i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal := by
  rw [← (sumDualEquiv 𝕜 E p q hq).symm.norm_map f,
    lp.norm_rpow_eq_tsum (ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp)]
  simp only [sumDualEquiv_symm_apply]

/-- The norm of a functional `f` on `lp E 1` equals the supremum of the norms of its coordinate
functionals. -/
theorem norm_eq_ciSup_norm_comp_lp_single [DecidableEq ι] (f : StrongDual 𝕜 (lp E 1)) :
    ‖f‖ = ⨆ i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E 1 i)‖ := by
  rw [← (sumDualEquiv 𝕜 E ∞ 1 ENNReal.one_ne_top).symm.norm_map f, lp.norm_eq_ciSup]
  simp only [sumDualEquiv_symm_apply]

end Duality

private lemma summable_tsum_eq_tsum_of_le {ι : Type*} {a b : ι → ℝ} (ha : Summable a)
    (hb : Summable b) (hle : ∀ i, a i ≤ b i) (heq : ∑' i, a i = ∑' i, b i) :
    ∀ i, a i = b i := by
  intro i
  by_contra hne
  have hlt : a i < b i := lt_of_le_of_ne (hle i) hne
  have hnonneg : ∀ j, 0 ≤ b j - a j := fun j ↦ sub_nonneg.mpr (hle j)
  have hsum : Summable (fun j ↦ b j - a j) := hb.sub ha
  have hpos : 0 < ∑' j, (b j - a j) :=
    lt_of_lt_of_le (sub_pos.mpr hlt) (Summable.le_tsum hsum i fun j _ ↦ hnonneg j)
  rw [hb.tsum_sub ha, sub_eq_zero.mpr heq.symm] at hpos
  exact lt_irrefl 0 hpos

section HolderEquality

variable {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- **Hölder equality on unit vectors of `lp E p`.** Let `1 < p, q < ∞` be Hölder conjugate, let
`x : lp E p` and `g : lp (fun i ↦ StrongDual 𝕜 (E i)) q` have norm `1`, and suppose
`RCLike.re (∑' i, g i (x i)) = 1`. Then for every index `i`, `g i (x i) = ‖g i‖ * ‖x i‖` and
`‖x i‖ ^ p.toReal = ‖g i‖ ^ q.toReal`. -/
theorem apply_eq_norm_mul_and_norm_rpow_eq_of_unit_pairing (hp : p ≠ ∞) (hq : q ≠ ∞)
    {x : lp E p} {g : lp (fun i ↦ StrongDual 𝕜 (E i)) q} (hx : ‖x‖ = 1) (hg : ‖g‖ = 1)
    (hxg : RCLike.re (∑' i, g i (x i)) = 1) (i : ι) :
    g i (x i) = ((‖g i‖ * ‖x i‖ : ℝ) : 𝕜) ∧ ‖x i‖ ^ p.toReal = ‖g i‖ ^ q.toReal := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp₀ : 0 < p.toReal := hpq.pos
  have hq₀ : 0 < q.toReal := hpq.symm.pos
  have hp_sum : Summable (fun j ↦ ‖x j‖ ^ p.toReal) := (lp.hasSum_norm hp₀ x).summable
  have hq_sum : Summable (fun j ↦ ‖g j‖ ^ q.toReal) := (lp.hasSum_norm hq₀ g).summable
  have hmem_pair : Memℓp (fun j ↦ g j (x j)) 1 := by
    have hid (j : ι) : ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E j))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    exact (lp.holder (E := fun j ↦ StrongDual 𝕜 (E j)) (F := E) (p := q) (q := p) 1
      (fun j ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E j))) hid g x).memℓp
  have hpair_sum : Summable (fun j ↦ g j (x j)) := hmem_pair.summable_of_one
  have hre_sum : Summable (fun j ↦ RCLike.re (g j (x j))) :=
    RCLike.reCLM.summable hpair_sum
  have hnorm_mul_sum : Summable (fun j ↦ ‖g j‖ * ‖x j‖) := by
    refine .of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun j ↦ ?_)
      ((hp_sum.div_const p.toReal).add (hq_sum.div_const q.toReal))
    rw [mul_comm]
    exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq
  have hrhs_sum : Summable (fun j ↦ ‖x j‖ ^ p.toReal / p.toReal + ‖g j‖ ^ q.toReal / q.toReal) :=
    (hp_sum.div_const p.toReal).add (hq_sum.div_const q.toReal)
  have hre_le : ∀ j, RCLike.re (g j (x j)) ≤ ‖g j‖ * ‖x j‖ := fun j ↦
    (RCLike.re_le_norm _).trans ((g j).le_opNorm (x j))
  have hmul_le : ∀ j, ‖g j‖ * ‖x j‖ ≤
      ‖x j‖ ^ p.toReal / p.toReal + ‖g j‖ ^ q.toReal / q.toReal := fun j ↦ by
    rw [mul_comm]
    exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq
  have htsum_re : ∑' j, RCLike.re (g j (x j)) = 1 := by
    rw [← hxg]
    exact (RCLike.reCLM.map_tsum hpair_sum).symm
  have htsum_rhs : ∑' j, (‖x j‖ ^ p.toReal / p.toReal + ‖g j‖ ^ q.toReal / q.toReal) = 1 := by
    rw [(hp_sum.div_const p.toReal).tsum_add (hq_sum.div_const q.toReal), tsum_div_const,
      tsum_div_const, (lp.norm_rpow_eq_tsum hp₀ x).symm, (lp.norm_rpow_eq_tsum hq₀ g).symm,
      hx, hg, Real.one_rpow, Real.one_rpow, one_div, one_div, hpq.inv_add_inv_eq_one]
  have hchain1 : ∑' j, RCLike.re (g j (x j)) ≤ ∑' j, ‖g j‖ * ‖x j‖ :=
    hre_sum.tsum_le_tsum hre_le hnorm_mul_sum
  have hchain2 : ∑' j, ‖g j‖ * ‖x j‖ ≤
      ∑' j, (‖x j‖ ^ p.toReal / p.toReal + ‖g j‖ ^ q.toReal / q.toReal) :=
    hnorm_mul_sum.tsum_le_tsum hmul_le hrhs_sum
  have heq_re_mul : ∑' j, RCLike.re (g j (x j)) = ∑' j, ‖g j‖ * ‖x j‖ :=
    le_antisymm hchain1 (by linarith [hchain2])
  have heq_mul_rhs : ∑' j, ‖g j‖ * ‖x j‖ =
      ∑' j, (‖x j‖ ^ p.toReal / p.toReal + ‖g j‖ ^ q.toReal / q.toReal) :=
    le_antisymm hchain2 (by linarith [hchain1])
  have hpoint1 := summable_tsum_eq_tsum_of_le hre_sum hnorm_mul_sum hre_le heq_re_mul i
  have hpoint2 := summable_tsum_eq_tsum_of_le hnorm_mul_sum hrhs_sum hmul_le heq_mul_rhs i
  have hyoung : ‖x i‖ ^ p.toReal = ‖g i‖ ^ q.toReal :=
    (Real.young_inequality_eq_iff_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq).mp
      (by rwa [mul_comm])
  have him : RCLike.im (g i (x i)) = 0 := by
    have hnorm_eq : ‖g i (x i)‖ = ‖g i‖ * ‖x i‖ :=
      le_antisymm ((g i).le_opNorm (x i)) (hpoint1 ▸ RCLike.re_le_norm _)
    have hsq : RCLike.re (g i (x i)) ^ 2 + RCLike.im (g i (x i)) ^ 2 = ‖g i (x i)‖ ^ 2 := by
      rw [RCLike.norm_sq_eq_def, sq, sq]
    rw [hpoint1, hnorm_eq, add_eq_left] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hcomplex : g i (x i) = ((‖g i‖ * ‖x i‖ : ℝ) : 𝕜) := by
    apply RCLike.ext
    · simpa using hpoint1
    · simpa using him
  exact ⟨hcomplex, hyoung⟩

/-- Functional-side version of `lp.apply_eq_norm_mul_and_norm_rpow_eq_of_unit_pairing` using
`f : StrongDual 𝕜 (lp E p)` with `‖x‖ = 1`, `‖f‖ = 1`, and `RCLike.re (f x) = 1`. -/
theorem apply_eq_norm_mul_and_norm_rpow_eq_of_dual_unit_pairing [DecidableEq ι]
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    {x : lp E p} {f : StrongDual 𝕜 (lp E p)}
    (hx : ‖x‖ = 1) (hf : ‖f‖ = 1) (hfx : RCLike.re (f x) = 1) (i : ι) :
    f (lp.single p i (x i)) =
      ((‖f.comp (lp.singleContinuousLinearMap 𝕜 E p i)‖ * ‖x i‖ : ℝ) : 𝕜) ∧
    ‖x i‖ ^ p.toReal = ‖f.comp (lp.singleContinuousLinearMap 𝕜 E p i)‖ ^ q.toReal := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let g : lp (fun j ↦ StrongDual 𝕜 (E j)) q := (sumDualEquiv 𝕜 E q p hp).symm f
  have hg : ‖g‖ = 1 := by
    dsimp only [g]
    rw [LinearIsometryEquiv.norm_map, hf]
  have hxg : RCLike.re (∑' j, g j (x j)) = 1 := by
    have hsum : (∑' j, g j (x j)) = f x := by
      change sumDualEquiv 𝕜 E q p hp ((sumDualEquiv 𝕜 E q p hp).symm f) x = f x
      rw [LinearIsometryEquiv.apply_symm_apply]
    simpa [hsum] using hfx
  have res := apply_eq_norm_mul_and_norm_rpow_eq_of_unit_pairing hp hq hx hg hxg i
  simpa only [g, sumDualEquiv_symm_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply] using res

end HolderEquality

end lp
