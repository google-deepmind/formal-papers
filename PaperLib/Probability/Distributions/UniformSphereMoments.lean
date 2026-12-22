module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Higher Monomial Moments on the Euclidean Unit Sphere

This module establishes boundedness, $L^p$ membership, parity cancellation, exact Gamma-ratio
monomial moments, fourth- and sixth-order Wick–Isserlis coordinate pairing tensors, coordinate-free
fourth and sixth moments of linear observables on finite-dimensional real inner product spaces,
`ProbabilityTheory.HasLaw` corollaries, and concrete 3D/1D witnesses for
`TauCeti.Probability.uniformSphereMeasure`.

## Main declarations

- `ProbabilityTheory.memLp_prod_pow_uniformSphereMeasure`,
  `ProbabilityTheory.integrable_prod_pow_uniformSphereMeasure`,
  `ProbabilityTheory.integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd`,
  `ProbabilityTheory.integral_prod_pow_even_uniformSphereMeasure`,
  `ProbabilityTheory.integral_prod_pow_uniformSphereMeasure`.
- `ProbabilityTheory.pairSum4`, `ProbabilityTheory.integral_eval_mul_four_uniformSphereMeasure`,
  `ProbabilityTheory.integral_eval_pow_four_uniformSphereMeasure`,
  `ProbabilityTheory.integral_eval_sq_mul_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_inner_mul_four_uniformSphereMeasure`,
  `ProbabilityTheory.integral_inner_pow_four_uniformSphereMeasure`.
- `ProbabilityTheory.pairSum6`, `ProbabilityTheory.integral_eval_mul_six_uniformSphereMeasure`,
  `ProbabilityTheory.integral_eval_pow_six_uniformSphereMeasure`,
  `ProbabilityTheory.integral_eval_pow_four_mul_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_eval_sq_mul_sq_mul_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_inner_pow_six_uniformSphereMeasure`.
- `ProbabilityTheory.HasLaw.integral_prod_pow_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.integral_eval_mul_four_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.integral_inner_mul_four_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.integral_inner_pow_four_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.integral_eval_mul_six_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.integral_inner_pow_six_uniformSphereMeasure`.

## References

* Alexander Barvinok, Mark Rudelson, *When a system of real quadratic equations has a solution*,
  arXiv:2106.08119 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Integrability, Reflection Parity, and General Monomial Moments -/

section MonomialMoments

variable {ι : Type*} [Fintype ι]

private lemma norm_prod_pow_le_one (k : ι → ℕ) (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ‖∏ i, u.val i ^ k i‖ ≤ 1 := by
  rw [← coe_nnNorm, NNReal.coe_le_one, nnNorm_prod]
  refine Finset.prod_le_one fun i _ ↦ ?_
  rw [← NNReal.coe_le_one, coe_nnNorm, norm_pow]
  exact pow_le_one₀ (norm_nonneg _)
    (by simpa [norm_eq_of_mem_sphere u] using PiLp.norm_apply_le u.val i)

/-- Every finite coordinate monomial `u ↦ ∏ i, u.val i ^ k i` on the Euclidean unit sphere belongs
to `Lᵖ` for all `p : ℝ≥0∞` under `uniformSphereMeasure`. -/
theorem memLp_prod_pow_uniformSphereMeasure (k : ι → ℕ) (p : ℝ≥0∞) :
    MemLp (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i, u.val i ^ k i) p
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
  MemLp.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall (norm_prod_pow_le_one k))

/-- Every finite coordinate monomial `u ↦ ∏ i, u.val i ^ k i` on the Euclidean unit sphere is
integrable under `uniformSphereMeasure`. -/
theorem integrable_prod_pow_uniformSphereMeasure (k : ι → ℕ) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i, u.val i ^ k i)
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
  (memLp_prod_pow_uniformSphereMeasure k 1).integrable le_rfl

private def coordFlipEquiv [DecidableEq ι] (j : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i ↦ if i = j then -x i else x i
  invFun x := WithLp.toLp 2 fun i ↦ if i = j then -x i else x i
  left_inv x := by ext i; by_cases h : i = j <;> simp [h]
  right_inv x := by ext i; by_cases h : i = j <;> simp [h]
  map_add' x y := by ext i; by_cases h : i = j <;> simp [h]; ring
  map_smul' c x := by ext i; by_cases h : i = j <;> simp [h]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : i = j <;> simp [h]

private lemma coordFlipEquiv_apply [DecidableEq ι] (j : ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    coordFlipEquiv j x i = if i = j then -x i else x i := rfl

/-- **Parity vanishing of spherical monomials**: if at least one coordinate exponent `k j` is odd,
then the monomial `∏ i, u.val i ^ k i` integrates to `0` under `uniformSphereMeasure`. -/
theorem integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd {k : ι → ℕ} (hk : ∃ j, Odd (k j)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ k i)
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  classical
  obtain ⟨j, hj⟩ := hk
  let f := coordFlipEquiv (ι := ι) j
  let g : sphere (0 : EuclideanSpace ℝ ι) 1 → sphere (0 : EuclideanSpace ℝ ι) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hprod (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
      (∏ i, (g u).val i ^ k i) = -(∏ i, u.val i ^ k i) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ (g u).val i ^ k i) j,
      Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ u.val i ^ k i) j]
    have hgj : (g u).val j ^ k j = -(u.val j ^ k j) := by
      simpa [g, f, coordFlipEquiv_apply] using hj.neg_pow (u.val j)
    have hrest : (∏ i : {i // i ≠ j}, (g u).val i.val ^ k i.val) =
        ∏ i : {i // i ≠ j}, u.val i.val ^ k i.val :=
      Finset.prod_congr rfl fun i _ ↦ by simp [g, f, coordFlipEquiv_apply, i.property]
    rw [hgj, hrest, neg_mul]
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι)) hg.aemeasurable
    (f := fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i, u.val i ^ k i) (by fun_prop)
  rw [f.map_uniformSphereMeasure] at hmap
  simp_rw [hprod, integral_neg] at hmap
  linarith

/-- **Even monomial moment formula on the Euclidean unit sphere**: for any multi-index `m : ι → ℕ`,
the integral of `∏ i, u.val i ^ (2 * m i)` under `uniformSphereMeasure` equals the symmetric
Dirichlet `(1 / 2, ..., 1 / 2)` Gamma ratio (both sides equal `0` when `IsEmpty ι`). -/
theorem integral_prod_pow_even_uniformSphereMeasure (m : ι → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ (2 * m i))
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2 + ∑ i, (m i : ℝ)) *
      ∏ i, (Real.Gamma (1 / 2 + (m i : ℝ)) / Real.Gamma (1 / 2)) := by
  by_cases hι : Nonempty ι
  · let _ : Nonempty ι := hι
    let sqMap : sphere (0 : EuclideanSpace ℝ ι) 1 → EuclideanSpace ℝ ι :=
      fun u ↦ WithLp.toLp 2 fun i ↦ (u.val i) ^ 2
    have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι)) (φ := sqMap)
      (f := fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ m i) (by fun_prop) (by fun_prop)
    have hlhs : (∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ (2 * m i))
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) =
        ∫ u, (∏ i, (sqMap u) i ^ m i) ∂uniformSphereMeasure (EuclideanSpace ℝ ι) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦
        Finset.prod_congr rfl fun i _ ↦ by simp [sqMap, pow_mul])
    rw [hlhs, ← hmap, map_sq_uniformSphereMeasure,
      integral_prod_pow_dirichletMeasure (fun _ : ι ↦ (by norm_num : (0 : ℝ) < 1 / 2)) m]
    have hsum : (∑ _ : ι, (1 / 2 : ℝ)) = (Fintype.card ι : ℝ) / 2 := by simp [div_eq_mul_inv]
    rw [hsum]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hzero : uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := Subsingleton.elim _ _
    simp [Fintype.card_eq_zero]

/-- **Full monomial moment formula on the Euclidean unit sphere**: for any `k : ι → ℕ` and any
`[Fintype ι]`, the monomial integral `∫ u, (∏ i, u.val i ^ k i)` vanishes if some `k i` is odd and
otherwise equals `(Γ(d / 2) / Γ((d + ∑ i, k i) / 2)) * ∏ i, (Γ((k i + 1) / 2) / Γ(1 / 2))` where
`d = Fintype.card ι` (both sides equal `0` when `IsEmpty ι`). -/
theorem integral_prod_pow_uniformSphereMeasure (k : ι → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ k i)
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    if ∃ i, Odd (k i) then 0
    else
      Real.Gamma ((Fintype.card ι : ℝ) / 2) /
          Real.Gamma (((Fintype.card ι : ℝ) + ∑ i, (k i : ℝ)) / 2) *
        ∏ i, (Real.Gamma (((k i : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) := by
  split_ifs with hodd
  · exact integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd hodd
  · push Not at hodd
    have heven : ∀ i, Even (k i) := hodd
    let m : ι → ℕ := fun i ↦ k i / 2
    have hkm : ∀ i, k i = 2 * m i := fun i ↦ (Nat.two_mul_div_two_of_even (heven i)).symm
    have hm_real : ∀ i, (m i : ℝ) = (k i : ℝ) / 2 := fun i ↦ by
      have hi : (k i : ℝ) = 2 * (m i : ℝ) := by exact_mod_cast hkm i
      linarith
    have hint : (∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ k i)
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) =
        ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ (2 * m i))
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by simp_rw [← hkm]
    have hsum : (Fintype.card ι : ℝ) / 2 + ∑ i, (m i : ℝ) =
        ((Fintype.card ι : ℝ) + ∑ i, (k i : ℝ)) / 2 := by simp_rw [hm_real, ← Finset.sum_div]; ring
    have hprod : (∏ i, (Real.Gamma (1 / 2 + (m i : ℝ)) / Real.Gamma (1 / 2))) =
        ∏ i, (Real.Gamma (((k i : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hm_real i]; congr 2; ring
    rw [hint, integral_prod_pow_even_uniformSphereMeasure m, hsum, hprod]

private lemma prod_eval_eq_prod_pow_count [DecidableEq ι] {n : ℕ} (idx : Fin n → ι)
    (x : EuclideanSpace ℝ ι) :
    (∏ s : Fin n, x (idx s)) = ∏ r : ι, x r ^ (∑ s : Fin n, if r = idx s then 1 else 0) := by
  symm
  calc (∏ r : ι, x r ^ (∑ s : Fin n, if r = idx s then 1 else 0))
      = ∏ r : ι, ∏ s : Fin n, x r ^ (if r = idx s then 1 else 0) :=
        Finset.prod_congr rfl fun r _ ↦ (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ = ∏ s : Fin n, ∏ r : ι, x r ^ (if r = idx s then 1 else 0) := Finset.prod_comm
    _ = ∏ s : Fin n, x (idx s) := Finset.prod_congr rfl fun s _ ↦ by
        rw [Finset.prod_eq_single (idx s)]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ (idx s)) h

private lemma integral_mul_four_zero_of_odd [DecidableEq ι] (i₁ i₂ i₃ i₄ r : ι)
    (hr : Odd ((if r = i₁ then 1 else 0) + (if r = i₂ then 1 else 0) +
      (if r = i₃ then 1 else 0) + (if r = i₄ then 1 else 0))) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  let idx : Fin 4 → ι := fun s ↦ match s with | 0 => i₁ | 1 => i₂ | 2 => i₃ | 3 => i₄
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄) = fun u ↦ ∏ s : Fin 4, u.val (idx s) := by
    ext u; simp only [Fin.prod_univ_four, idx]
  rw [hfun]; simp_rw [prod_eval_eq_prod_pow_count idx]
  refine integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd ⟨r, ?_⟩
  simpa only [Fin.sum_univ_four, idx, ← add_assoc] using hr

private lemma integral_mul_six_zero_of_odd [DecidableEq ι] (i₁ i₂ i₃ i₄ i₅ i₆ r : ι)
    (hr : Odd ((if r = i₁ then 1 else 0) + (if r = i₂ then 1 else 0) +
      (if r = i₃ then 1 else 0) + (if r = i₄ then 1 else 0) +
      (if r = i₅ then 1 else 0) + (if r = i₆ then 1 else 0))) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  let idx : Fin 6 → ι := fun s ↦
    match s with | 0 => i₁ | 1 => i₂ | 2 => i₃ | 3 => i₄ | 4 => i₅ | 5 => i₆
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆) =
      fun u ↦ ∏ s : Fin 6, u.val (idx s) := by ext u; simp only [Fin.prod_univ_six, idx]
  rw [hfun]; simp_rw [prod_eval_eq_prod_pow_count idx]
  refine integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd ⟨r, ?_⟩
  simpa only [Fin.sum_univ_six, idx, ← add_assoc] using hr

private lemma gamma_div_add_two {z : ℝ} (hz : 0 < z) :
    Real.Gamma z / Real.Gamma (z + 2) = 1 / (z * (z + 1)) := by
  rw [show z + 2 = (z + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
    Real.Gamma_add_one hz.ne']
  have hΓ : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
  field_simp

private lemma gamma_div_add_three {z : ℝ} (hz : 0 < z) :
    Real.Gamma z / Real.Gamma (z + 3) = 1 / (z * (z + 1) * (z + 2)) := by
  rw [show z + 3 = (z + 2) + 1 by ring, Real.Gamma_add_one (by positivity),
    show z + 2 = (z + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
    Real.Gamma_add_one hz.ne']
  have hΓ : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
  field_simp

private lemma gamma_half_add_nat_div (n : ℕ) :
    Real.Gamma (1 / 2 + (n : ℝ)) / Real.Gamma (1 / 2) =
      ∏ j ∈ Finset.range n, (1 / 2 + (j : ℝ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, Finset.range_zero, Finset.prod_empty,
      div_self (Real.Gamma_pos_of_pos (by norm_num)).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih,
      show (1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) = (1 / 2 + (n : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
    ring

private lemma integral_prod_pow_even_finset (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ r, r ∉ s → m r = 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ r ∈ s, u.val r ^ (2 * m r))
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2 + ∑ r ∈ s, (m r : ℝ)) *
      ∏ r ∈ s, (∏ j ∈ Finset.range (m r), (1 / 2 + (j : ℝ))) := by
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ r ∈ s, u.val r ^ (2 * m r)) =
      fun u ↦ ∏ r, u.val r ^ (2 * m r) := by
    ext u; exact Finset.prod_subset (Finset.subset_univ s) fun r _ hrs ↦ by simp [hm r hrs]
  have hsum : (∑ r ∈ s, (m r : ℝ)) = ∑ r, (m r : ℝ) :=
    Finset.sum_subset (Finset.subset_univ s) fun r _ hrs ↦ by simp [hm r hrs]
  have hprod : (∏ r ∈ s, (∏ j ∈ Finset.range (m r), (1 / 2 + (j : ℝ)))) =
      ∏ r, (Real.Gamma (1 / 2 + (m r : ℝ)) / Real.Gamma (1 / 2)) := by
    simp_rw [← gamma_half_add_nat_div]
    refine Finset.prod_subset (Finset.subset_univ s) fun r _ hrs ↦ ?_
    rw [hm r hrs, Nat.cast_zero, add_zero]
    exact div_self (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [hfun, integral_prod_pow_even_uniformSphereMeasure m, hsum, hprod]

private lemma eval_pow_four_aux (i : ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 4
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hd : 0 < (Fintype.card ι : ℝ) / 2 := div_pos (Nat.cast_pos.mpr Fintype.card_pos) two_pos
  have h := integral_prod_pow_even_finset {i} (fun r ↦ if r = i then 2 else 0)
    (fun r hr ↦ by simp [Finset.mem_singleton.not.mp hr])
  simp only [Finset.prod_singleton, Finset.sum_singleton, ↓reduceIte, Nat.cast_ofNat] at h
  rw [show (4 : ℕ) = 2 * 2 from rfl, h, gamma_div_add_two hd]
  simp [Finset.prod_range_succ]; field_simp; ring

private lemma eval_sq_mul_sq_aux {i j : ι} (hij : i ≠ j) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 2 * u.val j ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hd : 0 < (Fintype.card ι : ℝ) / 2 := div_pos (Nat.cast_pos.mpr Fintype.card_pos) two_pos
  have h := integral_prod_pow_even_finset {i, j}
    (fun r ↦ if r = i then 1 else if r = j then 1 else 0)
    (fun r hr ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [hr])
  simp only [Finset.prod_pair hij, Finset.sum_pair hij, ↓reduceIte, hij.symm, Nat.mul_one,
    Nat.cast_one] at h
  rw [h, show (1 : ℝ) + 1 = 2 by norm_num, gamma_div_add_two hd]
  simp; field_simp

private lemma eval_pow_six_aux (i : ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 6
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    15 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hd : 0 < (Fintype.card ι : ℝ) / 2 := div_pos (Nat.cast_pos.mpr Fintype.card_pos) two_pos
  have h := integral_prod_pow_even_finset {i} (fun r ↦ if r = i then 3 else 0)
    (fun r hr ↦ by simp [Finset.mem_singleton.not.mp hr])
  simp only [Finset.prod_singleton, Finset.sum_singleton, ↓reduceIte, Nat.cast_ofNat] at h
  rw [show (6 : ℕ) = 2 * 3 from rfl, h, gamma_div_add_three hd]
  simp [Finset.prod_range_succ]; field_simp; ring

private lemma eval_pow_four_mul_sq_aux {i j : ι} (hij : i ≠ j) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 4 * u.val j ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hd : 0 < (Fintype.card ι : ℝ) / 2 := div_pos (Nat.cast_pos.mpr Fintype.card_pos) two_pos
  have h := integral_prod_pow_even_finset {i, j}
    (fun r ↦ if r = i then 2 else if r = j then 1 else 0)
    (fun r hr ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [hr])
  simp only [Finset.prod_pair hij, Finset.sum_pair hij, ↓reduceIte, hij.symm, Nat.mul_one,
    Nat.cast_ofNat, Nat.cast_one] at h
  rw [show (4 : ℕ) = 2 * 2 from rfl, h, show (2 : ℝ) + 1 = 3 by norm_num, gamma_div_add_three hd]
  simp [Finset.prod_range_succ]; field_simp; ring

private lemma eval_sq_mul_sq_mul_sq_aux {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 2 * u.val j ^ 2 * u.val l ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hd : 0 < (Fintype.card ι : ℝ) / 2 := div_pos (Nat.cast_pos.mpr Fintype.card_pos) two_pos
  have h := integral_prod_pow_even_finset {i, j, l}
    (fun r ↦ if r ∈ ({i, j, l} : Finset ι) then 1 else 0) (fun r hr ↦ by simp [hr])
  have hijl : i ∉ ({j, l} : Finset ι) := by simp [hij, hil]
  simp only [Finset.prod_insert hijl, Finset.prod_pair hjl, Finset.sum_insert hijl,
    Finset.sum_pair hjl, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
    Nat.mul_one, Nat.cast_one, Finset.range_one, Finset.prod_singleton, CharP.cast_eq_zero,
    add_zero, ← mul_assoc] at h
  rw [h, show (1 : ℝ) + (1 + 1) = 3 by norm_num, gamma_div_add_three hd]
  field_simp; ring

end MonomialMoments

/-! ### 2. Fourth-Order Wick Pairing Tensor and Intrinsic Fourth Moments -/

section FourthOrderCounter

variable {ι : Type*} [DecidableEq ι]

/-- Fourth-order Wick–Isserlis Kronecker pairing counter for four indices:
`δ_{i₁, i₂} δ_{i₃, i₄} + δ_{i₁, i₃} δ_{i₂, i₄} + δ_{i₁, i₄} δ_{i₂, i₃}`. -/
def pairSum4 (i₁ i₂ i₃ i₄ : ι) : ℝ :=
  (if i₁ = i₂ ∧ i₃ = i₄ then 1 else 0) + (if i₁ = i₃ ∧ i₂ = i₄ then 1 else 0) +
    (if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0)

/-- Unfolding lemma for `ProbabilityTheory.pairSum4`. -/
theorem pairSum4_def (i₁ i₂ i₃ i₄ : ι) :
    pairSum4 i₁ i₂ i₃ i₄ = (if i₁ = i₂ ∧ i₃ = i₄ then 1 else 0) +
      (if i₁ = i₃ ∧ i₂ = i₄ then 1 else 0) + (if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0) := by rfl

/-- At four equal indices, `pairSum4 i i i i = 3`. -/
@[simp] theorem pairSum4_self (i : ι) : pairSum4 i i i i = 3 := by rw [pairSum4_def]; norm_num

/-- At two distinct pairs `(i, i, j, j)` with `i ≠ j`, `pairSum4 i i j j = 1`. -/
@[simp] theorem pairSum4_pair_left {i j : ι} (hij : i ≠ j) : pairSum4 i i j j = 1 := by
  rw [pairSum4_def]; simp [hij]

/-- At two distinct pairs `(i, j, i, j)` with `i ≠ j`, `pairSum4 i j i j = 1`. -/
@[simp] theorem pairSum4_pair_mid {i j : ι} (hij : i ≠ j) : pairSum4 i j i j = 1 := by
  rw [pairSum4_def]; simp [hij]

/-- At two distinct pairs `(i, j, j, i)` with `i ≠ j`, `pairSum4 i j j i = 1`. -/
@[simp] theorem pairSum4_pair_right {i j : ι} (hij : i ≠ j) : pairSum4 i j j i = 1 := by
  rw [pairSum4_def]; simp [hij, hij.symm]

/-- When `i₁` is distinct from `i₂`, `i₃`, and `i₄`, `pairSum4 i₁ i₂ i₃ i₄ = 0`. -/
@[simp] theorem pairSum4_of_ne_left {i₁ i₂ i₃ i₄ : ι}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) : pairSum4 i₁ i₂ i₃ i₄ = 0 := by
  rw [pairSum4_def]; simp [h12, h13, h14]

private lemma ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := if_congr h rfl rfl

private lemma pairSum4_swap_12 (i₁ i₂ i₃ i₄ : ι) :
    pairSum4 i₂ i₁ i₃ i₄ = pairSum4 i₁ i₂ i₃ i₄ := by
  have h1 := ite_one_zero_congr (P := i₂ = i₁ ∧ i₃ = i₄) (Q := i₁ = i₂ ∧ i₃ = i₄)
    ⟨fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb⟩⟩
  have h2 := ite_one_zero_congr (P := i₂ = i₃ ∧ i₁ = i₄) (Q := i₁ = i₄ ∧ i₂ = i₃) and_comm
  have h3 := ite_one_zero_congr (P := i₂ = i₄ ∧ i₁ = i₃) (Q := i₁ = i₃ ∧ i₂ = i₄) and_comm
  rw [pairSum4_def, pairSum4_def, h1, h2, h3]; ring

private lemma pairSum4_swap_23 (i₁ i₂ i₃ i₄ : ι) :
    pairSum4 i₁ i₃ i₂ i₄ = pairSum4 i₁ i₂ i₃ i₄ := by
  have h1 := ite_one_zero_congr (P := i₁ = i₄ ∧ i₃ = i₂) (Q := i₁ = i₄ ∧ i₂ = i₃)
    ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, hb.symm⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb.symm⟩⟩
  rw [pairSum4_def, pairSum4_def, h1]; ring

private lemma pairSum4_swap_34 (i₁ i₂ i₃ i₄ : ι) :
    pairSum4 i₁ i₂ i₄ i₃ = pairSum4 i₁ i₂ i₃ i₄ := by
  have h1 := ite_one_zero_congr (P := i₁ = i₂ ∧ i₄ = i₃) (Q := i₁ = i₂ ∧ i₃ = i₄)
    ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, hb.symm⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb.symm⟩⟩
  rw [pairSum4_def, pairSum4_def, h1]; ring

private lemma pairSum4_swap_24 (i₁ i₂ i₃ i₄ : ι) :
    pairSum4 i₁ i₄ i₃ i₂ = pairSum4 i₁ i₂ i₃ i₄ := by
  rw [← pairSum4_swap_23, ← pairSum4_swap_34, pairSum4_swap_23]

private lemma pairSum4_pair_ne_zero (a : ι) {i₃ i₄ : ι} (h34 : i₃ ≠ i₄) :
    pairSum4 a a i₃ i₄ = 0 := by
  rw [pairSum4_def, ite_eq_right (fun h ↦ h34 h.2), ite_eq_right (fun h ↦ h34 (h.1.symm.trans h.2)),
    ite_eq_right (fun h ↦ h34 (h.2.symm.trans h.1))]
  norm_num

end FourthOrderCounter

section FourthMomentsCoord

variable {ι : Type*} [Fintype ι]

private lemma integral_eval_mul_four_eq_of_eq_12 [DecidableEq ι] (a i₃ i₄ : ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val a * u.val a * u.val i₃ * u.val i₄
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    pairSum4 a a i₃ i₄ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  rcases eq_or_ne i₃ i₄ with rfl | h34
  · rcases eq_or_ne a i₃ with rfl | ha3
    · have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
            u.val a * u.val a * u.val a * u.val a) = fun u ↦ u.val a ^ 4 := by ext u; ring
      rw [hpow, eval_pow_four_aux, pairSum4_self]
    · have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
            u.val a * u.val a * u.val i₃ * u.val i₃) =
          fun u ↦ u.val a ^ 2 * u.val i₃ ^ 2 := by ext u; ring
      rw [hpow, eval_sq_mul_sq_aux ha3, pairSum4_pair_left ha3]
  · have hzero : ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        u.val a * u.val a * u.val i₃ * u.val i₄
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
      refine integral_mul_four_zero_of_odd a a i₃ i₄ i₃ ?_
      rcases eq_or_ne i₃ a with rfl | hi3a
      · simp only [↓reduceIte, h34, Nat.reduceAdd]; decide
      · simp [hi3a, h34]
    rw [hzero, pairSum4_pair_ne_zero a h34, zero_div]

/-- **Coordinate fourth-moment tensor on the Euclidean unit sphere**: for all indices
`i₁ i₂ i₃ i₄ : ι` and any `[Fintype ι]` (including `Fintype.card ι = 1`, where `3 / (1 * 3) = 1`),
`E[U_{i₁} U_{i₂} U_{i₃} U_{i₄}] = pairSum4 i₁ i₂ i₃ i₄ / (d * (d + 2))` with
`d = Fintype.card ι`. -/
theorem integral_eval_mul_four_uniformSphereMeasure [DecidableEq ι] (i₁ i₂ i₃ i₄ : ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    pairSum4 i₁ i₂ i₃ i₄ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  rcases eq_or_ne i₁ i₂ with rfl | h12
  · exact integral_eval_mul_four_eq_of_eq_12 i₁ i₃ i₄
  · rcases eq_or_ne i₁ i₃ with rfl | h13
    · have hcomm : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
            u.val i₁ * u.val i₂ * u.val i₁ * u.val i₄) =
          fun u ↦ u.val i₁ * u.val i₁ * u.val i₂ * u.val i₄ := by ext u; ring
      rw [hcomm, integral_eval_mul_four_eq_of_eq_12, pairSum4_swap_23]
    · rcases eq_or_ne i₁ i₄ with rfl | h14
      · have hcomm : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
              u.val i₁ * u.val i₂ * u.val i₃ * u.val i₁) =
            fun u ↦ u.val i₁ * u.val i₁ * u.val i₃ * u.val i₂ := by ext u; ring
        rw [hcomm, integral_eval_mul_four_eq_of_eq_12, pairSum4_swap_24]
      · rw [integral_mul_four_zero_of_odd i₁ i₂ i₃ i₄ i₁ (by simp [h12, h13, h14]),
          pairSum4_of_ne_left h12 h13 h14, zero_div]

/-- **Pure fourth coordinate moment on the Euclidean unit sphere**: for every coordinate `i : ι`,
`∫ u, u.val i ^ 4 = 3 / (d * (d + 2))` where `d = Fintype.card ι`. -/
theorem integral_eval_pow_four_uniformSphereMeasure (i : ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 4
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.val i ^ 4) =
      fun u ↦ u.val i * u.val i * u.val i * u.val i := by ext u; ring
  rw [hpow, integral_eval_mul_four_uniformSphereMeasure, pairSum4_self]

/-- **Mixed `(2, 2)` fourth coordinate moment on the Euclidean unit sphere**: for distinct
coordinates `i ≠ j`, `∫ u, u.val i ^ 2 * u.val j ^ 2 = 1 / (d * (d + 2))` where
`d = Fintype.card ι`. -/
theorem integral_eval_sq_mul_sq_uniformSphereMeasure {i j : ι} (hij : i ≠ j) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 2 * u.val j ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.val i ^ 2 * u.val j ^ 2) =
      fun u ↦ u.val i * u.val i * u.val j * u.val j := by ext u; ring
  rw [hpow, integral_eval_mul_four_uniformSphereMeasure, pairSum4_pair_left hij]

end FourthMomentsCoord

section FourthMomentsInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Coordinate-free fourth-order multilinear moment on the unit sphere**: for any
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` (including
`d = 0` and `d = 1`) and any vectors `u₁ u₂ u₃ u₄ : E`,
`∫ x, ⟪u₁, x⟫ * ⟪u₂, x⟫ * ⟪u₃, x⟫ * ⟪u₄, x⟫ ∂uniformSphereMeasure E` equals
`(⟪u₁, u₂⟫ * ⟪u₃, u₄⟫ + ⟪u₁, u₃⟫ * ⟪u₂, u₄⟫ + ⟪u₁, u₄⟫ * ⟪u₂, u₃⟫) / (d * (d + 2))`. -/
theorem integral_inner_mul_four_uniformSphereMeasure (u₁ u₂ u₃ u₄ : E) :
    ∫ x : sphere (0 : E) 1, ⟪u₁, (x : E)⟫ * ⟪u₂, (x : E)⟫ * ⟪u₃, (x : E)⟫ * ⟪u₄, (x : E)⟫
      ∂uniformSphereMeasure E =
    (⟪u₁, u₂⟫ * ⟪u₃, u₄⟫ + ⟪u₁, u₃⟫ * ⟪u₂, u₄⟫ + ⟪u₁, u₄⟫ * ⟪u₂, u₃⟫) /
      ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) := by
  let d := finrank ℝ E
  let f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let g : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hinner_sum (v w : E) : ⟪v, w⟫ = ∑ i : Fin d, f v i * f w i := by
    rw [← f.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have htrans : ∫ x : sphere (0 : E) 1,
        ⟪u₁, (x : E)⟫ * ⟪u₂, (x : E)⟫ * ⟪u₃, (x : E)⟫ * ⟪u₄, (x : E)⟫ ∂uniformSphereMeasure E =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∑ i₁ : Fin d, f u₁ i₁ * y.val i₁) * (∑ i₂ : Fin d, f u₂ i₂ * y.val i₂) *
          (∑ i₃ : Fin d, f u₃ i₃ * y.val i₃) * (∑ i₄ : Fin d, f u₄ i₄ * y.val i₄)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    rw [← f.map_uniformSphereMeasure, integral_map hg.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [g, Subtype.map_coe, hinner_sum u₁, hinner_sum u₂, hinner_sum u₃, hinner_sum u₄]
  rw [htrans]
  have hexp (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (∑ i₁ : Fin d, f u₁ i₁ * y.val i₁) * (∑ i₂ : Fin d, f u₂ i₂ * y.val i₂) *
          (∑ i₃ : Fin d, f u₃ i₃ * y.val i₃) * (∑ i₄ : Fin d, f u₄ i₄ * y.val i₄) =
        ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ i₃ : Fin d, ∑ i₄ : Fin d,
          (f u₁ i₁ * f u₂ i₂ * f u₃ i₃ * f u₄ i₄) *
            (y.val i₁ * y.val i₂ * y.val i₃ * y.val i₄) := by
    rw [mul_assoc (_ * _), Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_term (i₁ i₂ i₃ i₄ : Fin d) :
      Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (f u₁ i₁ * f u₂ i₂ * f u₃ i₃ * f u₄ i₄) *
          (y.val i₁ * y.val i₂ * y.val i₃ * y.val i₄))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ ?_)
    have hb (i : Fin d) : |y.val i| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere y] using PiLp.norm_apply_le y.val i
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |y.val i₁| * |y.val i₂| * |y.val i₃| * |y.val i₄|
        ≤ 1 * 1 * 1 * 1 := by gcongr <;> exact hb _
      _ = 1 := by norm_num
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      integrable_finsetSum _ fun i₃ _ ↦ integrable_finsetSum _ fun i₄ _ ↦ hint_term i₁ i₂ i₃ i₄]
  simp_rw [integral_finsetSum _ fun i₂ _ ↦ integrable_finsetSum _ fun i₃ _ ↦
      integrable_finsetSum _ fun i₄ _ ↦ hint_term _ i₂ i₃ i₄,
    integral_finsetSum _ fun i₃ _ ↦ integrable_finsetSum _ fun i₄ _ ↦ hint_term _ _ i₃ i₄,
    integral_finsetSum _ fun i₄ _ ↦ hint_term _ _ _ i₄,
    integral_const_mul, integral_eval_mul_four_uniformSphereMeasure, Fintype.card_fin,
    ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp_rw [pairSum4_def, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, (f u₁ i₁ * f u₂ i₂ * f u₃ i₃ * f u₄ i₄) *
        (if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0)) =
      (∑ i, f u₁ i * f u₂ i) * (∑ j, f u₃ j * f u₄ j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
      rw [Finset.sum_eq_single i₃]
      · simp; ring
      · intro i₄ _ hi₄; simp [hi₄.symm]
      · intro h; exact absurd (Finset.mem_univ i₃) h
    · intro i₂ _ hi₂
      exact Finset.sum_eq_zero fun i₃ _ ↦ Finset.sum_eq_zero fun i₄ _ ↦ by simp [hi₂.symm]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  have h2 : (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, (f u₁ i₁ * f u₂ i₂ * f u₃ i₃ * f u₄ i₄) *
        (if i₁ = i₃ ∧ i₂ = i₄ then (1 : ℝ) else 0)) =
      (∑ i, f u₁ i * f u₃ i) * (∑ j, f u₂ j * f u₄ j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i₁]
    · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_eq_single i₂]
      · simp; ring
      · intro i₄ _ hi₄; simp [hi₄.symm]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · intro i₃ _ hi₃
      exact Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun i₄ _ ↦ by simp [hi₃.symm]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  have h3 : (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, (f u₁ i₁ * f u₂ i₂ * f u₃ i₃ * f u₄ i₄) *
        (if i₁ = i₄ ∧ i₂ = i₃ then (1 : ℝ) else 0)) =
      (∑ i, f u₁ i * f u₄ i) * (∑ j, f u₂ j * f u₃ j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single i₁]
      · simp; ring
      · intro i₄ _ hi₄; simp [hi₄.symm]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · intro i₃ _ hi₃; exact Finset.sum_eq_zero fun i₄ _ ↦ by simp [hi₃.symm]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  rw [h1, h2, h3, ← hinner_sum u₁ u₂, ← hinner_sum u₃ u₄, ← hinner_sum u₁ u₃, ← hinner_sum u₂ u₄,
    ← hinner_sum u₁ u₄, ← hinner_sum u₂ u₃]

/-- **Coordinate-free fourth moment of a linear observable on the unit sphere**: for any
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and any
`v : E`, `∫ x, ⟪v, x⟫ ^ 4 ∂uniformSphereMeasure E = 3 / (d * (d + 2)) * ‖v‖ ^ 4`. -/
private theorem integral_inner_pow_four_uniformSphereMeasure (v : E) :
    ∫ x : sphere (0 : E) 1, ⟪v, (x : E)⟫ ^ 4 ∂uniformSphereMeasure E =
      3 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2)) * ‖v‖ ^ 4 := by
  have hpow : (fun x : sphere (0 : E) 1 ↦ ⟪v, (x : E)⟫ ^ 4) =
      fun x : sphere (0 : E) 1 ↦ ⟪v, (x : E)⟫ * ⟪v, (x : E)⟫ * ⟪v, (x : E)⟫ * ⟪v, (x : E)⟫ := by
    ext x; ring
  rw [hpow, integral_inner_mul_four_uniformSphereMeasure, real_inner_self_eq_norm_sq]
  ring

end FourthMomentsInner

/-! ### 3. Sixth-Order Wick Pairing Tensor and Intrinsic Sixth Moments -/

section SixthOrderCounter

variable {ι : Type*} [DecidableEq ι]

/-- Sixth-order Wick–Isserlis Kronecker pairing counter for six indices, defined recursively by
pairing `i₁` with each of `i₂, i₃, i₄, i₅, i₆` and evaluating `pairSum4` on the remaining four
indices. -/
def pairSum6 (i₁ i₂ i₃ i₄ i₅ i₆ : ι) : ℝ :=
  (if i₁ = i₂ then pairSum4 i₃ i₄ i₅ i₆ else 0) + (if i₁ = i₃ then pairSum4 i₂ i₄ i₅ i₆ else 0) +
    (if i₁ = i₄ then pairSum4 i₂ i₃ i₅ i₆ else 0) + (if i₁ = i₅ then pairSum4 i₂ i₃ i₄ i₆ else 0) +
    (if i₁ = i₆ then pairSum4 i₂ i₃ i₄ i₅ else 0)

/-- Unfolding lemma for `ProbabilityTheory.pairSum6`. -/
theorem pairSum6_def (i₁ i₂ i₃ i₄ i₅ i₆ : ι) :
    pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ =
      (if i₁ = i₂ then pairSum4 i₃ i₄ i₅ i₆ else 0) +
        (if i₁ = i₃ then pairSum4 i₂ i₄ i₅ i₆ else 0) +
        (if i₁ = i₄ then pairSum4 i₂ i₃ i₅ i₆ else 0) +
        (if i₁ = i₅ then pairSum4 i₂ i₃ i₄ i₆ else 0) +
        (if i₁ = i₆ then pairSum4 i₂ i₃ i₄ i₅ else 0) := by rfl

/-- At six equal indices, `pairSum6 i i i i i i = 15`. -/
@[simp] theorem pairSum6_self (i : ι) : pairSum6 i i i i i i = 15 := by
  rw [pairSum6_def, pairSum4_self]; norm_num

/-- At partition `(4, 2)` with `i ≠ j`, `pairSum6 i i i i j j = 3`. -/
@[simp] theorem pairSum6_four_two {i j : ι} (hij : i ≠ j) : pairSum6 i i i i j j = 3 := by
  rw [pairSum6_def]; simp [hij]; norm_num

/-- At partition `(2, 4)` with `i ≠ j`, `pairSum6 i i j j j j = 3`. -/
@[simp] theorem pairSum6_two_four {i j : ι} (hij : i ≠ j) : pairSum6 i i j j j j = 3 := by
  rw [pairSum6_def]; simp [hij]

/-- At partition `(2, 2, 2)` with `i, j, l` pairwise distinct, `pairSum6 i i j j l l = 1`. -/
@[simp] theorem pairSum6_two_two_two {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    pairSum6 i i j j l l = 1 := by rw [pairSum6_def]; simp [hij, hil, hjl]

/-- When `i₁` is distinct from `i₂, i₃, i₄, i₅, i₆`, `pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ = 0`. -/
@[simp] theorem pairSum6_of_ne_left {i₁ i₂ i₃ i₄ i₅ i₆ : ι}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) (h15 : i₁ ≠ i₅) (h16 : i₁ ≠ i₆) :
    pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ = 0 := by rw [pairSum6_def]; simp [h12, h13, h14, h15, h16]

private lemma pairSum6_swap_23 (i₁ i₂ i₃ i₄ i₅ i₆ : ι) :
    pairSum6 i₁ i₃ i₂ i₄ i₅ i₆ = pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ := by
  rw [pairSum6_def, pairSum6_def, pairSum4_swap_12 i₂ i₃ i₄ i₅, pairSum4_swap_12 i₂ i₃ i₄ i₆,
    pairSum4_swap_12 i₂ i₃ i₅ i₆]; ring

private lemma pairSum6_swap_34 (i₁ i₂ i₃ i₄ i₅ i₆ : ι) :
    pairSum6 i₁ i₂ i₄ i₃ i₅ i₆ = pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ := by
  rw [pairSum6_def, pairSum6_def, pairSum4_swap_12 i₃ i₄ i₅ i₆, pairSum4_swap_23 i₂ i₃ i₄ i₆,
    pairSum4_swap_23 i₂ i₃ i₄ i₅]; ring

private lemma pairSum6_swap_45 (i₁ i₂ i₃ i₄ i₅ i₆ : ι) :
    pairSum6 i₁ i₂ i₃ i₅ i₄ i₆ = pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ := by
  rw [pairSum6_def, pairSum6_def, pairSum4_swap_23 i₃ i₄ i₅ i₆, pairSum4_swap_23 i₂ i₄ i₅ i₆,
    pairSum4_swap_34 i₂ i₃ i₄ i₅]; ring

private lemma pairSum6_swap_56 (i₁ i₂ i₃ i₄ i₅ i₆ : ι) :
    pairSum6 i₁ i₂ i₃ i₄ i₆ i₅ = pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ := by
  rw [pairSum6_def, pairSum6_def, pairSum4_swap_34 i₃ i₄ i₅ i₆, pairSum4_swap_34 i₂ i₄ i₅ i₆,
    pairSum4_swap_34 i₂ i₃ i₅ i₆]; ring

private lemma pairSum6_pair_swap_23 (a b c : ι) :
    pairSum6 a a c c b b = pairSum6 a a b b c c := by
  rw [← pairSum6_swap_45, ← pairSum6_swap_34, ← pairSum6_swap_56, ← pairSum6_swap_45]

end SixthOrderCounter

section SixthMomentsCoord

variable {ι : Type*} [Fintype ι]

private def mulSixEq [DecidableEq ι] (i₁ i₂ i₃ i₄ i₅ i₆ : ι) : Prop :=
  ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
    u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
  pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ /
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4))

private lemma mulSixEq_swap_23 [DecidableEq ι] {i₁ i₂ i₃ i₄ i₅ i₆ : ι}
    (h : mulSixEq i₁ i₃ i₂ i₄ i₅ i₆) : mulSixEq i₁ i₂ i₃ i₄ i₅ i₆ := by
  unfold mulSixEq at h ⊢
  have hc : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆) =
      fun u ↦ u.val i₁ * u.val i₃ * u.val i₂ * u.val i₄ * u.val i₅ * u.val i₆ := by ext u; ring
  rw [hc, h, pairSum6_swap_23]

private lemma mulSixEq_swap_34 [DecidableEq ι] {i₁ i₂ i₃ i₄ i₅ i₆ : ι}
    (h : mulSixEq i₁ i₂ i₄ i₃ i₅ i₆) : mulSixEq i₁ i₂ i₃ i₄ i₅ i₆ := by
  unfold mulSixEq at h ⊢
  have hc : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆) =
      fun u ↦ u.val i₁ * u.val i₂ * u.val i₄ * u.val i₃ * u.val i₅ * u.val i₆ := by ext u; ring
  rw [hc, h, pairSum6_swap_34]

private lemma mulSixEq_swap_45 [DecidableEq ι] {i₁ i₂ i₃ i₄ i₅ i₆ : ι}
    (h : mulSixEq i₁ i₂ i₃ i₅ i₄ i₆) : mulSixEq i₁ i₂ i₃ i₄ i₅ i₆ := by
  unfold mulSixEq at h ⊢
  have hc : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆) =
      fun u ↦ u.val i₁ * u.val i₂ * u.val i₃ * u.val i₅ * u.val i₄ * u.val i₆ := by ext u; ring
  rw [hc, h, pairSum6_swap_45]

private lemma mulSixEq_swap_56 [DecidableEq ι] {i₁ i₂ i₃ i₄ i₅ i₆ : ι}
    (h : mulSixEq i₁ i₂ i₃ i₄ i₆ i₅) : mulSixEq i₁ i₂ i₃ i₄ i₅ i₆ := by
  unfold mulSixEq at h ⊢
  have hc : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆) =
      fun u ↦ u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₆ * u.val i₅ := by ext u; ring
  rw [hc, h, pairSum6_swap_56]

private lemma integral_eval_mul_six_three_pairs [DecidableEq ι] (a b c : ι) :
    mulSixEq a a b b c c := by
  unfold mulSixEq
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne a c with rfl | hac
    · have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
            u.val a * u.val a * u.val a * u.val a * u.val a * u.val a) =
          fun u ↦ u.val a ^ 6 := by ext u; ring
      rw [hpow, eval_pow_six_aux, pairSum6_self]
    · have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
            u.val a * u.val a * u.val a * u.val a * u.val c * u.val c) =
          fun u ↦ u.val a ^ 4 * u.val c ^ 2 := by ext u; ring
      rw [hpow, eval_pow_four_mul_sq_aux hac, pairSum6_four_two hac]
  · rcases eq_or_ne a c with rfl | hac
    · have hcomm : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
            u.val a * u.val a * u.val b * u.val b * u.val a * u.val a) =
          fun u ↦ u.val a ^ 4 * u.val b ^ 2 := by ext u; ring
      rw [hcomm, eval_pow_four_mul_sq_aux hab, ← pairSum6_pair_swap_23 a b a, pairSum6_four_two hab]
    · rcases eq_or_ne b c with rfl | hbc
      · have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
              u.val a * u.val a * u.val b * u.val b * u.val b * u.val b) =
            fun u ↦ u.val b ^ 4 * u.val a ^ 2 := by ext u; ring
        rw [hpow, eval_pow_four_mul_sq_aux hab.symm, pairSum6_two_four hab]
      · have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
              u.val a * u.val a * u.val b * u.val b * u.val c * u.val c) =
            fun u ↦ u.val a ^ 2 * u.val b ^ 2 * u.val c ^ 2 := by ext u; ring
        rw [hpow, eval_sq_mul_sq_mul_sq_aux hab hac hbc, pairSum6_two_two_two hab hac hbc]

private lemma integral_eval_mul_six_two_pairs [DecidableEq ι] (a b i₅ i₆ : ι) :
    mulSixEq a a b b i₅ i₆ := by
  rcases eq_or_ne i₅ i₆ with rfl | h56
  · exact integral_eval_mul_six_three_pairs a b i₅
  · unfold mulSixEq
    have h65 : i₆ ≠ i₅ := h56.symm
    have hzero : ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        u.val a * u.val a * u.val b * u.val b * u.val i₅ * u.val i₆
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
      refine integral_mul_six_zero_of_odd a a b b i₅ i₆ i₅ ?_
      rcases eq_or_ne i₅ a with rfl | h5a
      · rcases eq_or_ne i₅ b with rfl | h5b
        · simp only [↓reduceIte, h56, Nat.reduceAdd]; decide
        · simp only [↓reduceIte, h5b, h56, Nat.reduceAdd]; decide
      · rcases eq_or_ne i₅ b with rfl | h5b
        · simp only [↓reduceIte, h5a, h56]; decide
        · simp [h5a, h5b, h56]
    have hp : pairSum6 a a b b i₅ i₆ = 0 := by
      rw [pairSum6_def, ite_eq_left rfl, pairSum4_pair_ne_zero b h56]
      have hmid : (if a = b then pairSum4 a b i₅ i₆ else 0) = 0 := by
        split_ifs with hab; · subst hab; exact pairSum4_pair_ne_zero a h56
        · rfl
      have h4 : (if a = i₅ then pairSum4 a b b i₆ else 0) = 0 := by
        split_ifs with ha5
        · subst ha5; rw [pairSum4_swap_12, pairSum4_swap_23]; exact pairSum4_pair_ne_zero b h56
        · rfl
      have h5 : (if a = i₆ then pairSum4 a b b i₅ else 0) = 0 := by
        split_ifs with ha6
        · subst ha6; rw [pairSum4_swap_12, pairSum4_swap_23]; exact pairSum4_pair_ne_zero b h65
        · rfl
      simp [hmid, h4, h5]
    rw [hzero, hp, zero_div]

private lemma integral_eval_mul_six_one_pair [DecidableEq ι] (a i₃ i₄ i₅ i₆ : ι) :
    mulSixEq a a i₃ i₄ i₅ i₆ := by
  rcases eq_or_ne i₃ i₄ with rfl | h34
  · exact integral_eval_mul_six_two_pairs a i₃ i₅ i₆
  · rcases eq_or_ne i₃ i₅ with rfl | h35
    · exact mulSixEq_swap_45 (integral_eval_mul_six_two_pairs a i₃ i₄ i₆)
    · rcases eq_or_ne i₃ i₆ with rfl | h36
      · exact mulSixEq_swap_56 (mulSixEq_swap_45 (integral_eval_mul_six_two_pairs a i₃ i₄ i₅))
      · unfold mulSixEq
        have hzero : ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
            u.val a * u.val a * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆
              ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
          refine integral_mul_six_zero_of_odd a a i₃ i₄ i₅ i₆ i₃ ?_
          rcases eq_or_ne i₃ a with rfl | h3a
          · simp only [↓reduceIte, h34, h35, h36, Nat.reduceAdd]; decide
          · simp [h3a, h34, h35, h36]
        have hp : pairSum6 a a i₃ i₄ i₅ i₆ = 0 := by
          rw [pairSum6_def, pairSum4_of_ne_left h34 h35 h36]
          have h2 : (if a = i₃ then pairSum4 a i₄ i₅ i₆ else 0) = 0 := by
            split_ifs with ha3; · subst ha3; exact pairSum4_of_ne_left h34 h35 h36
            · rfl
          have h3 : (if a = i₄ then pairSum4 a i₃ i₅ i₆ else 0) = 0 := by
            split_ifs with ha4
            · subst ha4; rw [pairSum4_swap_12]; exact pairSum4_of_ne_left h34 h35 h36
            · rfl
          have h4 : (if a = i₅ then pairSum4 a i₃ i₄ i₆ else 0) = 0 := by
            split_ifs with ha5
            · subst ha5; rw [pairSum4_swap_12]; exact pairSum4_of_ne_left h35 h34 h36
            · rfl
          have h5' : (if a = i₆ then pairSum4 a i₃ i₄ i₅ else 0) = 0 := by
            split_ifs with ha6
            · subst ha6; rw [pairSum4_swap_12]; exact pairSum4_of_ne_left h36 h34 h35
            · rfl
          simp [h2, h3, h4, h5']
        rw [hzero, hp, zero_div]

/-- **Coordinate sixth-moment tensor on the Euclidean unit sphere**: for all indices
`i₁ i₂ i₃ i₄ i₅ i₆ : ι` and any `[Fintype ι]` (including `Fintype.card ι = 1`, where
`15 / (1 * 3 * 5) = 1`), the six-fold coordinate product integrates to
`pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ / (d * (d + 2) * (d + 4))` with `d = Fintype.card ι`. -/
theorem integral_eval_mul_six_uniformSphereMeasure [DecidableEq ι] (i₁ i₂ i₃ i₄ i₅ i₆ : ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  change mulSixEq i₁ i₂ i₃ i₄ i₅ i₆
  rcases eq_or_ne i₁ i₂ with rfl | h12
  · exact integral_eval_mul_six_one_pair i₁ i₃ i₄ i₅ i₆
  · rcases eq_or_ne i₁ i₃ with rfl | h13
    · exact mulSixEq_swap_23 (integral_eval_mul_six_one_pair i₁ i₂ i₄ i₅ i₆)
    · rcases eq_or_ne i₁ i₄ with rfl | h14
      · exact mulSixEq_swap_34 (mulSixEq_swap_23 (integral_eval_mul_six_one_pair i₁ i₂ i₃ i₅ i₆))
      · rcases eq_or_ne i₁ i₅ with rfl | h15
        · exact mulSixEq_swap_45 (mulSixEq_swap_34 (mulSixEq_swap_23
            (integral_eval_mul_six_one_pair i₁ i₂ i₃ i₄ i₆)))
        · rcases eq_or_ne i₁ i₆ with rfl | h16
          · exact mulSixEq_swap_56 (mulSixEq_swap_45 (mulSixEq_swap_34 (mulSixEq_swap_23
              (integral_eval_mul_six_one_pair i₁ i₂ i₃ i₄ i₅))))
          · unfold mulSixEq
            have hodd : Odd ((if i₁ = i₁ then 1 else 0) + (if i₁ = i₂ then 1 else 0) +
                (if i₁ = i₃ then 1 else 0) + (if i₁ = i₄ then 1 else 0) +
                (if i₁ = i₅ then 1 else 0) + (if i₁ = i₆ then 1 else 0)) := by
              simp [h12, h13, h14, h15, h16]
            rw [integral_mul_six_zero_of_odd i₁ i₂ i₃ i₄ i₅ i₆ i₁ hodd,
              pairSum6_of_ne_left h12 h13 h14 h15 h16, zero_div]

/-- **Pure sixth coordinate moment on the Euclidean unit sphere**: for every coordinate `i : ι`,
`∫ u, u.val i ^ 6 = 15 / (d * (d + 2) * (d + 4))` where `d = Fintype.card ι`. -/
theorem integral_eval_pow_six_uniformSphereMeasure (i : ι) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 6
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    15 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  classical
  have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.val i ^ 6) =
      fun u ↦ u.val i * u.val i * u.val i * u.val i * u.val i * u.val i := by ext u; ring
  rw [hpow, integral_eval_mul_six_uniformSphereMeasure, pairSum6_self]

/-- **Mixed `(4, 2)` sixth coordinate moment on the Euclidean unit sphere**: for distinct
coordinates `i ≠ j`, `∫ u, u.val i ^ 4 * u.val j ^ 2 = 3 / (d * (d + 2) * (d + 4))` where
`d = Fintype.card ι`. -/
theorem integral_eval_pow_four_mul_sq_uniformSphereMeasure {i j : ι} (hij : i ≠ j) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 4 * u.val j ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  classical
  have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.val i ^ 4 * u.val j ^ 2) =
      fun u ↦ u.val i * u.val i * u.val i * u.val i * u.val j * u.val j := by ext u; ring
  rw [hpow, integral_eval_mul_six_uniformSphereMeasure, pairSum6_four_two hij]

/-- **Mixed `(2, 2, 2)` sixth coordinate moment on the Euclidean unit sphere**: for pairwise
distinct coordinates `i`, `j`, `l`,
`∫ u, u.val i ^ 2 * u.val j ^ 2 * u.val l ^ 2 = 1 / (d * (d + 2) * (d + 4))` where
`d = Fintype.card ι`. -/
theorem integral_eval_sq_mul_sq_mul_sq_uniformSphereMeasure {i j l : ι}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, u.val i ^ 2 * u.val j ^ 2 * u.val l ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  classical
  have hpow : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        u.val i ^ 2 * u.val j ^ 2 * u.val l ^ 2) =
      fun u ↦ u.val i * u.val i * u.val j * u.val j * u.val l * u.val l := by ext u; ring
  rw [hpow, integral_eval_mul_six_uniformSphereMeasure, pairSum6_two_two_two hij hil hjl]

end SixthMomentsCoord

section SixthMomentsInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Coordinate-free sixth moment of a linear observable on the unit sphere**: for any
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` (including
`d = 0` and `d = 1`) and any `v : E`,
`∫ x, ⟪v, x⟫ ^ 6 ∂uniformSphereMeasure E = 15 / (d * (d + 2) * (d + 4)) * ‖v‖ ^ 6`. -/
theorem integral_inner_pow_six_uniformSphereMeasure (v : E) :
    ∫ x : sphere (0 : E) 1, ⟪v, (x : E)⟫ ^ 6 ∂uniformSphereMeasure E =
      15 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * ((finrank ℝ E : ℝ) + 4)) * ‖v‖ ^ 6 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [Module.finrank_zero_of_subsingleton]
  · have hd : 0 < finrank ℝ E := Module.finrank_pos
    let i₀ : Fin (finrank ℝ E) := ⟨0, hd⟩
    obtain ⟨f, hcoord⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v i₀
    let g : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    calc
      ∫ x : sphere (0 : E) 1, ⟪v, (x : E)⟫ ^ 6 ∂uniformSphereMeasure E
          = ∫ x : sphere (0 : E) 1, ‖v‖ ^ 6 * (g x).val i₀ ^ 6 ∂uniformSphereMeasure E :=
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
              simp only [g, Subtype.map_coe, hcoord (x : E), RCLike.ofReal_real_eq_id, id_eq,
                mul_pow])
      _ = ‖v‖ ^ 6 * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1,
            y.val i₀ ^ 6 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (finrank ℝ E))) := by
          rw [integral_const_mul, ← f.map_uniformSphereMeasure,
            integral_map hg.aemeasurable (by fun_prop)]
      _ = 15 / ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * ((finrank ℝ E : ℝ) + 4)) *
            ‖v‖ ^ 6 := by rw [integral_eval_pow_six_uniformSphereMeasure, Fintype.card_fin]; ring

end SixthMomentsInner

/-! ### 4. Concrete Low-Dimensional Witnesses and Sharpness -/

section Witnesses

/-- Concrete 3D witness: on `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, `E[U_0^4] = 1 / 5`. -/
theorem integral_eval_pow_four_uniformSphereMeasure_fin3 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 4
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 5 := by
  rw [integral_eval_pow_four_uniformSphereMeasure]; norm_num

/-- Concrete 3D mixed fourth-moment witness: `E[U_0^2 U_1^2] = 1 / 15`. -/
theorem integral_eval_sq_mul_sq_uniformSphereMeasure_fin3 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 2 * u.val 1 ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 15 := by
  rw [integral_eval_sq_mul_sq_uniformSphereMeasure (by decide)]; norm_num

/-- Concrete 3D pure sixth-moment witness: `E[U_0^6] = 1 / 7`. -/
theorem integral_eval_pow_six_uniformSphereMeasure_fin3 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 6
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 7 := by
  rw [integral_eval_pow_six_uniformSphereMeasure]; norm_num

/-- Concrete 3D mixed `(4, 2)` sixth-moment witness: `E[U_0^4 U_1^2] = 1 / 35`. -/
theorem integral_eval_pow_four_mul_sq_uniformSphereMeasure_fin3 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 4 * u.val 1 ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 35 := by
  rw [integral_eval_pow_four_mul_sq_uniformSphereMeasure (by decide)]; norm_num

/-- Concrete 3D mixed `(2, 2, 2)` sixth-moment witness: `E[U_0^2 U_1^2 U_2^2] = 1 / 105`. -/
theorem integral_eval_sq_mul_sq_mul_sq_uniformSphereMeasure_fin3 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 2 * u.val 1 ^ 2 * u.val 2 ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 105 := by
  rw [integral_eval_sq_mul_sq_mul_sq_uniformSphereMeasure (by decide) (by decide) (by decide)]
  norm_num

/-- Concrete 3D parity-vanishing witness at degree `4`: `E[U_0^3 U_1] = 0`. -/
theorem integral_eval_cube_mul_uniformSphereMeasure_fin3 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 3 * u.val 1
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
  have hpow : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val 0 ^ 3 * u.val 1) =
      fun u ↦ u.val 0 * u.val 0 * u.val 0 * u.val 1 := by ext u; ring
  rw [hpow, integral_eval_mul_four_uniformSphereMeasure]; simp [pairSum4_def]

/-- Concrete 3D parity-vanishing witness at degree `5`: `E[U_0^3 U_1^2] = 0`. -/
theorem integral_eval_cube_mul_sq_uniformSphereMeasure_fin3 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 3 * u.val 1 ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
  let k : Fin 3 → ℕ := fun s ↦ match s with | 0 => 3 | 1 => 2 | 2 => 0
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val 0 ^ 3 * u.val 1 ^ 2) =
      fun u ↦ ∏ i : Fin 3, u.val i ^ k i := by ext u; simp [k, Fin.prod_univ_three]
  rw [hfun]; exact integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd ⟨0, by decide⟩

/-- Non-independence / negative-correlation witness on `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:
`E[U_0^2 U_1^2] = 1 / 15` strictly differs from `E[U_0^2] * E[U_1^2] = 1 / 9`. -/
theorem integral_eval_sq_mul_sq_ne_mul_uniformSphereMeasure_fin3 :
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 2 * u.val 1 ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≠
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) *
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 1 ^ 2
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  have hsq (i : Fin 3) :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val i ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 3 := by
    have hcoord : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val i ^ 2) =
        fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪EuclideanSpace.single i (1 : ℝ), (u : EuclideanSpace ℝ (Fin 3))⟫ *
            ⟪EuclideanSpace.single i (1 : ℝ), (u : EuclideanSpace ℝ (Fin 3))⟫ := by
      ext u; simp [EuclideanSpace.inner_single_left, sq]
    rw [hcoord, integral_inner_mul_inner_uniformSphereMeasure]; simp
  rw [integral_eval_sq_mul_sq_uniformSphereMeasure_fin3, hsq 0, hsq 1]; norm_num

/-- Concrete 1D witness: on `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`, `E[U_0^4] = 1`. -/
theorem integral_eval_pow_four_uniformSphereMeasure_fin1 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, u.val 0 ^ 4
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) = 1 := by
  rw [integral_eval_pow_four_uniformSphereMeasure]; norm_num

/-- Concrete 1D witness: on `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`, `E[U_0^6] = 1`. -/
theorem integral_eval_pow_six_uniformSphereMeasure_fin1 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, u.val 0 ^ 6
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) = 1 := by
  rw [integral_eval_pow_six_uniformSphereMeasure]; norm_num

/-- Concrete 1D parity-vanishing witness: on `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`,
`E[U_0^3] = 0`. -/
theorem integral_eval_cube_uniformSphereMeasure_fin1 :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, u.val 0 ^ 3
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) = 0 := by
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ u.val 0 ^ 3) =
      fun u ↦ ∏ i : Fin 1, u.val i ^ (fun _ ↦ 3) i := by ext u; simp
  rw [hfun]; exact integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd ⟨0, by decide⟩

/-- Dimension-sharpness witness comparing `Fin 1` (`1`) against `Fin 3` (`1 / 5`) for fourth
coordinate moments. -/
theorem integral_eval_pow_four_fin1_ne_fin3 :
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, u.val 0 ^ 4
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) ≠
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.val 0 ^ 4
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  rw [integral_eval_pow_four_uniformSphereMeasure_fin1,
    integral_eval_pow_four_uniformSphereMeasure_fin3]; norm_num

end Witnesses

section HasLawCoord

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → sphere (0 : EuclideanSpace ℝ ι) 1}

/-- Monomial moment formula for a random vector `U` with uniform sphere law. -/
theorem HasLaw.integral_prod_pow_uniformSphereMeasure
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ ι)) P) (k : ι → ℕ) :
    ∫ ω, (∏ i, (U ω).val i ^ k i) ∂P =
      if ∃ i, Odd (k i) then 0
      else
        Real.Gamma ((Fintype.card ι : ℝ) / 2) /
            Real.Gamma (((Fintype.card ι : ℝ) + ∑ i, (k i : ℝ)) / 2) *
          ∏ i, (Real.Gamma (((k i : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) := by
  rw [← ProbabilityTheory.integral_prod_pow_uniformSphereMeasure k]
  exact hU.integral_comp (f := fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i, u.val i ^ k i)
    (by fun_prop)

/-- Coordinate fourth-moment tensor for a random vector `U` with uniform sphere law. -/
theorem HasLaw.integral_eval_mul_four_uniformSphereMeasure [DecidableEq ι]
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ ι)) P) (i₁ i₂ i₃ i₄ : ι) :
    ∫ ω, (U ω).val i₁ * (U ω).val i₂ * (U ω).val i₃ * (U ω).val i₄ ∂P =
      pairSum4 i₁ i₂ i₃ i₄ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  rw [← ProbabilityTheory.integral_eval_mul_four_uniformSphereMeasure i₁ i₂ i₃ i₄]
  exact hU.integral_comp
    (f := fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄) (by fun_prop)

/-- Coordinate sixth-moment tensor for a random vector `U` with uniform sphere law. -/
theorem HasLaw.integral_eval_mul_six_uniformSphereMeasure [DecidableEq ι]
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ ι)) P) (i₁ i₂ i₃ i₄ i₅ i₆ : ι) :
    ∫ ω, (U ω).val i₁ * (U ω).val i₂ * (U ω).val i₃ * (U ω).val i₄ * (U ω).val i₅ *
        (U ω).val i₆ ∂P =
      pairSum6 i₁ i₂ i₃ i₄ i₅ i₆ /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4)) := by
  rw [← ProbabilityTheory.integral_eval_mul_six_uniformSphereMeasure i₁ i₂ i₃ i₄ i₅ i₆]
  exact hU.integral_comp
    (f := fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      u.val i₁ * u.val i₂ * u.val i₃ * u.val i₄ * u.val i₅ * u.val i₆) (by fun_prop)

end HasLawCoord

section HasLawInner

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → sphere (0 : E) 1}

/-- Multilinear fourth moment of linear observables of a random vector `X` with uniform sphere
law. -/
theorem HasLaw.integral_inner_mul_four_uniformSphereMeasure
    (hX : HasLaw X (uniformSphereMeasure E) P) (u₁ u₂ u₃ u₄ : E) :
    ∫ ω, ⟪u₁, (X ω : E)⟫ * ⟪u₂, (X ω : E)⟫ * ⟪u₃, (X ω : E)⟫ * ⟪u₄, (X ω : E)⟫ ∂P =
      (⟪u₁, u₂⟫ * ⟪u₃, u₄⟫ + ⟪u₁, u₃⟫ * ⟪u₂, u₄⟫ + ⟪u₁, u₄⟫ * ⟪u₂, u₃⟫) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  rw [← ProbabilityTheory.integral_inner_mul_four_uniformSphereMeasure u₁ u₂ u₃ u₄]
  exact hX.integral_comp
    (f := fun x : sphere (0 : E) 1 ↦ ⟪u₁, (x : E)⟫ * ⟪u₂, (x : E)⟫ * ⟪u₃, (x : E)⟫ * ⟪u₄, (x : E)⟫)
    (by fun_prop)

/-- Fourth moment of a linear observable of a random vector `X` with uniform sphere law. -/
theorem HasLaw.integral_inner_pow_four_uniformSphereMeasure
    (hX : HasLaw X (uniformSphereMeasure E) P) (v : E) :
    ∫ ω, ⟪v, (X ω : E)⟫ ^ 4 ∂P =
      3 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) * ‖v‖ ^ 4 := by
  rw [← ProbabilityTheory.integral_inner_pow_four_uniformSphereMeasure v]
  exact hX.integral_comp (f := fun x : sphere (0 : E) 1 ↦ ⟪v, (x : E)⟫ ^ 4) (by fun_prop)

/-- Sixth moment of a linear observable of a random vector `X` with uniform sphere law. -/
theorem HasLaw.integral_inner_pow_six_uniformSphereMeasure
    (hX : HasLaw X (uniformSphereMeasure E) P) (v : E) :
    ∫ ω, ⟪v, (X ω : E)⟫ ^ 6 ∂P =
      15 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        ((Module.finrank ℝ E : ℝ) + 4)) * ‖v‖ ^ 6 := by
  rw [← ProbabilityTheory.integral_inner_pow_six_uniformSphereMeasure v]
  exact hX.integral_comp (f := fun x : sphere (0 : E) 1 ↦ ⟪v, (x : E)⟫ ^ 6) (by fun_prop)

end HasLawInner

end ProbabilityTheory
