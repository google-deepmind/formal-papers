module

public import PaperLib.NumberTheory.DiophantineApproximation.DisplacementVectors.DirichletSpectrum

import PaperLib.Geometry.SpherePacking.ThueCylinder

/-!
# Diagonal Quadratic Seminorms and Dirichlet Bounds on $\mathbb{R}^2$

Diagonal quadratic seminorms $\|u\|_{a,c} := \sqrt{a u_0^2 + c u_1^2}$ on $\mathbb{R}^2$
(`TauCeti.diagQuadSeminorm`), their basic API, universal asymptotic Dirichlet upper bounds via
Ollerenshaw's elliptical-cylinder theorem, uniform bounds in the Euclidean-scaled case $a = c > 0$,
and the explicit separation witness $(a, c) = (1/100, 1)$ showing
$\gamma_{\|\cdot\|_{a,c}}^{\mathrm{asymp}} < \gamma_{\|\cdot\|_{a,c}}$.

## Main declarations

- **Diagonal quadratic seminorm**: `TauCeti.diagQuadSeminorm`, `TauCeti.diagQuadSeminorm_def`,
  `TauCeti.diagQuadSeminorm_apply`, `TauCeti.diagQuadSeminorm_sq`, `TauCeti.diagQuadSeminorm_symm`,
  `TauCeti.diagQuadSeminorm_comp_swap`, `TauCeti.diagQuadSeminorm_one_one`,
  `TauCeti.diagQuadSeminorm_congr`, `TauCeti.diagQuadSeminorm_nnreal_smul`,
  `TauCeti.diagQuadSeminorm_smul`, `TauCeti.diagQuadSeminorm_sq_mul`,
  `TauCeti.isDefinite_diagQuadSeminorm`.
- **Asymptotic upper bound**: `TauCeti.rpow_mul_minLatticeDist_diagQuadSeminorm_le`,
  `TauCeti.eventually_minLatticeDist_le_diagQuad`,
  `TauCeti.limsup_rpow_mul_minLatticeDist_diagQuadSeminorm_le`,
  `TauCeti.asympDirichletConst_diagQuadSeminorm_le`,
  `TauCeti.dirichletSpectrum_diagQuadSeminorm_subset`.
- **Uniform upper bound for $a = c > 0$**: `TauCeti.uniformDirichletConst_diagQuadSeminorm_self_le`,
  `TauCeti.uniformDirichletConst_euclidean_finTwo_le`.
- **Uniform vs. asymptotic separation witness**: `TauCeti.diagQuad_separation_lower`,
  `TauCeti.lt_uniformDirichletConst_diagQuad_separation`,
  `TauCeti.asympDirichletConst_lt_uniformDirichletConst_diagQuad_separation`.
- **Concrete `[Nontrivial]` witnesses**:
  `TauCeti.exists_isBestApproxSeq_mem_dirichletSpectrum_diagQuad`,
  `TauCeti.add_one_not_mem_dirichletSpectrum_diagQuad`,
  `TauCeti.not_isDefinite_diagQuadSeminorm_zero_right`.

## References

* Alon Agin, *Constructing Displacement Vectors*, arXiv:2308.03049 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace TauCeti

/-! ### Section 1: Diagonal Quadratic Seminorms on `Fin 2 → ℝ` -/

section DiagQuadSeminorm

/-- The diagonal quadratic seminorm $\|u\|_{a,c} := \sqrt{a u_0^2 + c u_1^2}$ on `Fin 2 → ℝ` for
parameters `0 ≤ a` and `0 ≤ c`. -/
noncomputable def diagQuadSeminorm (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Seminorm ℝ (Fin 2 → ℝ) :=
  Seminorm.of (fun u ↦ Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2))
    (fun u v ↦ by
      have hu : 0 ≤ a * u 0 ^ 2 + c * u 1 ^ 2 := by positivity
      have hv : 0 ≤ a * v 0 ^ 2 + c * v 1 ^ 2 := by positivity
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      have hcs : a * u 0 * v 0 + c * u 1 * v 1 ≤
          Real.sqrt ((a * u 0 ^ 2 + c * u 1 ^ 2) * (a * v 0 ^ 2 + c * v 1 ^ 2)) :=
        Real.le_sqrt_of_sq_le (by
          nlinarith [mul_nonneg ha hc, sq_nonneg (u 0 * v 1 - u 1 * v 0)])
      have hsq : (Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) +
            Real.sqrt (a * v 0 ^ 2 + c * v 1 ^ 2)) ^ 2 =
          (a * u 0 ^ 2 + c * u 1 ^ 2) + (a * v 0 ^ 2 + c * v 1 ^ 2) +
            2 * Real.sqrt ((a * u 0 ^ 2 + c * u 1 ^ 2) * (a * v 0 ^ 2 + c * v 1 ^ 2)) := by
        rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, mul_assoc 2, ← Real.sqrt_mul hu]; ring
      linarith [show a * (u + v) 0 ^ 2 + c * (u + v) 1 ^ 2 =
        (a * u 0 ^ 2 + c * u 1 ^ 2) + (a * v 0 ^ 2 + c * v 1 ^ 2) +
          2 * (a * u 0 * v 0 + c * u 1 * v 1) by simp only [Pi.add_apply]; ring])
    (fun r u ↦ by
      have hquad : a * (r • u) 0 ^ 2 + c * (r • u) 1 ^ 2 =
          r ^ 2 * (a * u 0 ^ 2 + c * u 1 ^ 2) := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hquad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs])

/-- Definitional unfolding of `TauCeti.diagQuadSeminorm`. -/
theorem diagQuadSeminorm_def (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ⇑(diagQuadSeminorm a c ha hc) = fun u ↦ Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) := rfl

/-- Pointwise evaluation formula for `TauCeti.diagQuadSeminorm`. -/
@[simp, grind =]
theorem diagQuadSeminorm_apply (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (u : Fin 2 → ℝ) :
    diagQuadSeminorm a c ha hc u = Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) := rfl

/-- Squared evaluation formula for `TauCeti.diagQuadSeminorm`. -/
theorem diagQuadSeminorm_sq (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (u : Fin 2 → ℝ) :
    diagQuadSeminorm a c ha hc u ^ 2 = a * u 0 ^ 2 + c * u 1 ^ 2 := by
  rw [diagQuadSeminorm_apply, Real.sq_sqrt (by positivity)]

/-- Swapping coordinates and weights preserves `TauCeti.diagQuadSeminorm`. -/
theorem diagQuadSeminorm_symm (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (u : Fin 2 → ℝ) :
    diagQuadSeminorm a c ha hc ![u 1, u 0] = diagQuadSeminorm c a hc ha u := by
  simp [add_comm]

/-- Precomposing with `Equiv.swap 0 1` swaps the weights of `TauCeti.diagQuadSeminorm`. -/
theorem diagQuadSeminorm_comp_swap (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (u : Fin 2 → ℝ) :
    diagQuadSeminorm a c ha hc (u ∘ Equiv.swap 0 1) = diagQuadSeminorm c a hc ha u := by
  simp [add_comm]

/-- Evaluation of `TauCeti.diagQuadSeminorm` with unit weights `(1, 1)`. -/
theorem diagQuadSeminorm_one_one (u : Fin 2 → ℝ) :
    diagQuadSeminorm 1 1 zero_le_one zero_le_one u = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
  simp

/-- Congruence of `TauCeti.diagQuadSeminorm` under equal weight parameters. -/
theorem diagQuadSeminorm_congr {a a' c c' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hc' : 0 ≤ c') (haa : a = a') (hcc : c = c') :
    diagQuadSeminorm a c ha hc = diagQuadSeminorm a' c' ha' hc' := by
  subst haa; subst hcc; rfl

/-- Scaling `TauCeti.diagQuadSeminorm` by `r : ℝ≥0` squares `r` in the weight parameters. -/
theorem diagQuadSeminorm_nnreal_smul (r : ℝ≥0) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    r • diagQuadSeminorm a c ha hc =
      diagQuadSeminorm ((r : ℝ) ^ 2 * a) ((r : ℝ) ^ 2 * c)
        (mul_nonneg (sq_nonneg _) ha) (mul_nonneg (sq_nonneg _) hc) := by
  ext u
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, diagQuadSeminorm_apply, diagQuadSeminorm_apply,
    show (r : ℝ) ^ 2 * a * u 0 ^ 2 + (r : ℝ) ^ 2 * c * u 1 ^ 2 =
      (r : ℝ) ^ 2 * (a * u 0 ^ 2 + c * u 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (r : ℝ)), Real.sqrt_sq r.coe_nonneg]

/-- Scaling `TauCeti.diagQuadSeminorm` by `r ≥ 0` (`r.toNNReal`) squares `r` in the weights. -/
theorem diagQuadSeminorm_smul {r : ℝ} (hr : 0 ≤ r) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    r.toNNReal • diagQuadSeminorm a c ha hc =
      diagQuadSeminorm (r ^ 2 * a) (r ^ 2 * c)
        (mul_nonneg (sq_nonneg _) ha) (mul_nonneg (sq_nonneg _) hc) := by
  rw [diagQuadSeminorm_nnreal_smul, Real.coe_toNNReal r hr]

/-- Scaling the weights `(a, c)` by `r ^ 2` scales `TauCeti.diagQuadSeminorm` by `|r|`. -/
theorem diagQuadSeminorm_sq_mul (r a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (u : Fin 2 → ℝ) :
    diagQuadSeminorm (r ^ 2 * a) (r ^ 2 * c)
        (mul_nonneg (sq_nonneg _) ha) (mul_nonneg (sq_nonneg _) hc) u =
      |r| * diagQuadSeminorm a c ha hc u := by
  rw [diagQuadSeminorm_apply, diagQuadSeminorm_apply, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg r)]
  congr 1; ring

/-- For strictly positive weights `0 < a` and `0 < c`, `TauCeti.diagQuadSeminorm` is definite. -/
theorem isDefinite_diagQuadSeminorm {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (diagQuadSeminorm a c ha.le hc.le).IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  intro u hu
  rw [diagQuadSeminorm_apply, Real.sqrt_eq_zero (by positivity)] at hu
  have h0 : a * u 0 ^ 2 = 0 := by nlinarith [mul_nonneg hc.le (sq_nonneg (u 1))]
  have h1 : c * u 1 ^ 2 = 0 := by nlinarith [mul_nonneg ha.le (sq_nonneg (u 0))]
  have hu0 : u 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left ha.ne')
  have hu1 : u 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hc.ne')
  ext i; fin_cases i <;> assumption

end DiagQuadSeminorm

/-! ### Section 2: Asymptotic Upper Bound via Elliptical Cylinder Admissibility -/

section AsymptoticBound

private lemma pow_four_rpow_one_fourth {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx]
  norm_num

private lemma pow_four_rpow_one_half {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 2 : ℝ)) ^ 4 = x ^ 2 := by
  rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hx]
  norm_num

private lemma diagQuad_shear_det (v : Fin 2 → ℝ) :
    (Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 0, 2 => -v 0
      | 1, 1 => 1 | 1, 2 => -v 1
      | 2, 2 => 1
      | _, _ => 0).det = 1 := by
  rw [Matrix.det_fin_three]
  simp

private lemma diagQuad_cylinder_step {a c T ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hT : 1 < T)
    (hε_lo : (4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) < ε)
    (hε_hi : ε < min (Real.sqrt a) (Real.sqrt c)) (v : Fin 2 → ℝ) :
    minLatticeDist (diagQuadSeminorm a c ha.le hc.le) v T < ε := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 2 => -v 0
    | 1, 1 => 1 | 1, 2 => -v 1
    | 2, 2 => 1
    | _, _ => 0
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hε0_pos : 0 < (4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by positivity
  have hε_pos : 0 < ε := hε0_pos.trans hε_lo
  have hsq_lt : 2 * Real.sqrt (a * c) / (Real.sqrt 3 * T) < ε ^ 2 := by
    have h4 : ((4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ))) ^ 4 < ε ^ 4 :=
      pow_lt_pow_left₀ hε_lo hε0_pos.le (by norm_num)
    have hT_neg : (T ^ (-(1 / 2 : ℝ))) ^ 4 = T ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (T ^ (-(1 / 2 : ℝ))) 4, ← Real.rpow_mul hT_pos.le]
      norm_num
    have hT_neg2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by
      rw [Real.rpow_neg hT_pos.le, Real.rpow_two]
    have hpow_lhs : ((4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ))) ^ 4 =
        (2 * Real.sqrt (a * c) / (Real.sqrt 3 * T)) ^ 2 := by
      rw [mul_pow, pow_four_rpow_one_fourth (by positivity), hT_neg, hT_neg2, div_pow, mul_pow,
        mul_pow, Real.sq_sqrt (mul_pos ha hc).le, Real.sq_sqrt (by norm_num)]
      ring
    rw [hpow_lhs, show ε ^ 4 = (ε ^ 2) ^ 2 by ring] at h4
    exact (pow_lt_pow_iff_left₀ (by positivity) (sq_nonneg ε) two_ne_zero).mp h4
  have hdet_lt : |B.det| < Real.sqrt 3 * ε ^ 2 * T / (2 * Real.sqrt (a * c)) := by
    rw [diagQuad_shear_det v, abs_one]
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrtac : 0 < Real.sqrt (a * c) := Real.sqrt_pos.mpr (mul_pos ha hc)
    rw [div_lt_iff₀ (by positivity)] at hsq_lt
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨z, hz, hxy, hz2_lt⟩ :=
    EuclideanGeometry.exists_nonzero_mem_ellipticalCylinder_of_det_lt ha hc hε_pos hT_pos hdet_lt
  have hw0 : (B *ᵥ fun i ↦ (z i : ℝ)) 0 = (z 0 : ℝ) - (z 2 : ℝ) * v 0 := by
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hw1 : (B *ᵥ fun i ↦ (z i : ℝ)) 1 = (z 1 : ℝ) - (z 2 : ℝ) * v 1 := by
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hw2 : (B *ᵥ fun i ↦ (z i : ℝ)) 2 = (z 2 : ℝ) := by
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hw0, hw1] at hxy
  rw [hw2] at hz2_lt
  have hz2_ne : z 2 ≠ 0 := by
    intro hz20
    simp only [hz20, Int.cast_zero, zero_mul, sub_zero] at hxy
    have hz01 : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hz (funext fun i ↦ by fin_cases i <;> [exact hnot.1; exact hnot.2; exact hz20])
    rcases hz01 with h0 | h1
    · have hge1 : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by
        rw [← sq_abs]
        have h1abs : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        nlinarith
      have hlt_a : ε ^ 2 < a := by
        have hlt := (pow_lt_pow_left₀ (hε_hi.trans_le (min_le_left _ _)) hε_pos.le two_ne_zero)
        rwa [Real.sq_sqrt ha.le] at hlt
      nlinarith [mul_nonneg hc.le (sq_nonneg (z 1 : ℝ))]
    · have hge1 : (1 : ℝ) ≤ (z 1 : ℝ) ^ 2 := by
        rw [← sq_abs]
        have h1abs : (1 : ℝ) ≤ |(z 1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
        nlinarith
      have hlt_c : ε ^ 2 < c := by
        have hlt := (pow_lt_pow_left₀ (hε_hi.trans_le (min_le_right _ _)) hε_pos.le two_ne_zero)
        rwa [Real.sq_sqrt hc.le] at hlt
      nlinarith [mul_nonneg ha.le (sq_nonneg (z 0 : ℝ))]
  have hfound : ∃ (q : ℕ) (p : Fin 2 → ℤ),
      1 ≤ q ∧ (q : ℝ) ≤ T ∧
        diagQuadSeminorm a c ha.le hc.le ((q : ℝ) • v - fun i ↦ (p i : ℝ)) < ε := by
    rcases lt_or_gt_of_ne hz2_ne with hneg | hpos
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hneg.le)
      have hq1 : 1 ≤ q := by omega
      have hqR : (q : ℝ) = -(z 2 : ℝ) := by exact_mod_cast hq.symm
      have hqT : (q : ℝ) ≤ T := by
        rw [hqR]; rw [abs_of_neg (by exact_mod_cast hneg)] at hz2_lt; exact hz2_lt.le
      refine ⟨q, ![-z 0, -z 1], hq1, hqT, ?_⟩
      rw [diagQuadSeminorm_apply, Real.sqrt_lt' hε_pos]
      have hd0 : ((q : ℝ) • v - fun i ↦ (![-z 0, -z 1] i : ℝ)) 0 =
          (z 0 : ℝ) - (z 2 : ℝ) * v 0 := by
        simp [hqR]; ring
      have hd1 : ((q : ℝ) • v - fun i ↦ (![-z 0, -z 1] i : ℝ)) 1 =
          (z 1 : ℝ) - (z 2 : ℝ) * v 1 := by
        simp [hqR]; ring
      simpa [hd0, hd1] using hxy
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hq1 : 1 ≤ q := by omega
      have hqR : (q : ℝ) = (z 2 : ℝ) := by exact_mod_cast hq.symm
      have hqT : (q : ℝ) ≤ T := by
        rw [hqR]; rw [abs_of_pos (by exact_mod_cast hpos)] at hz2_lt; exact hz2_lt.le
      refine ⟨q, ![z 0, z 1], hq1, hqT, ?_⟩
      rw [diagQuadSeminorm_apply, Real.sqrt_lt' hε_pos]
      have hd0 : ((q : ℝ) • v - fun i ↦ (![z 0, z 1] i : ℝ)) 0 ^ 2 =
          ((z 0 : ℝ) - (z 2 : ℝ) * v 0) ^ 2 := by
        simp [hqR]; ring
      have hd1 : ((q : ℝ) • v - fun i ↦ (![z 0, z 1] i : ℝ)) 1 ^ 2 =
          ((z 1 : ℝ) - (z 2 : ℝ) * v 1) ^ 2 := by
        simp [hqR]; ring
      rw [hd0, hd1]
      exact hxy
  obtain ⟨q, p, hq1, hqT, hlt⟩ := hfound
  exact (minLatticeDist_le _ v hq1 hqT).trans_lt ((latticeDist_le _ _ p).trans_lt hlt)

/-- Explicit quantitative upper bound from Ollerenshaw's cylinder theorem: for `0 < a`, `0 < c`,
any `v : Fin 2 → ℝ`, and `T > 1` sufficiently large that
`(4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) < min (Real.sqrt a) (Real.sqrt c)`,
`T ^ (1 / 2 : ℝ) * minLatticeDist (diagQuadSeminorm a c ha.le hc.le) v T ≤
(4 * a * c / 3) ^ (1 / 4 : ℝ)`. -/
theorem rpow_mul_minLatticeDist_diagQuadSeminorm_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (v : Fin 2 → ℝ) {T : ℝ} (hT : 1 < T)
    (hT_large : (4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) <
      min (Real.sqrt a) (Real.sqrt c)) :
    T ^ (1 / 2 : ℝ) * minLatticeDist (diagQuadSeminorm a c ha.le hc.le) v T ≤
      (4 * a * c / 3) ^ (1 / 4 : ℝ) := by
  have hT_pos : 0 < T := zero_lt_one.trans hT
  let N := diagQuadSeminorm a c ha.le hc.le
  let ε₀ : ℝ := (4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ))
  have hmin_le : minLatticeDist N v T ≤ ε₀ := by
    by_contra hlt
    push Not at hlt
    let M : ℝ := min (Real.sqrt a) (Real.sqrt c)
    let ε : ℝ := (ε₀ + min (minLatticeDist N v T) M) / 2
    have hlt_min : ε₀ < min (minLatticeDist N v T) M := lt_min hlt hT_large
    have hε_lo : ε₀ < ε := by dsimp [ε]; linarith
    have hε_lt_min : ε < min (minLatticeDist N v T) M := by dsimp [ε]; linarith
    exact (hε_lt_min.trans_le (min_le_left _ _)).not_gt
      (diagQuad_cylinder_step ha hc hT hε_lo (hε_lt_min.trans_le (min_le_right _ _)) v)
  have hpow_nn : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT_pos.le _
  calc T ^ (1 / 2 : ℝ) * minLatticeDist N v T
      ≤ T ^ (1 / 2 : ℝ) * ε₀ := mul_le_mul_of_nonneg_left hmin_le hpow_nn
    _ = (4 * a * c / 3) ^ (1 / 4 : ℝ) * (T ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ))) := by
        dsimp [ε₀]; ring
    _ = (4 * a * c / 3) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Eventually along `T → ∞`, `T ^ (1 / 2 : ℝ) * minLatticeDist (diagQuadSeminorm a c ...) v T ≤
(4 * a * c / 3) ^ (1 / 4 : ℝ)` for every `v : Fin 2 → ℝ`. -/
theorem eventually_minLatticeDist_le_diagQuad {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (v : Fin 2 → ℝ) :
    ∀ᶠ T : ℝ in atTop,
      T ^ (1 / 2 : ℝ) * minLatticeDist (diagQuadSeminorm a c ha.le hc.le) v T ≤
        (4 * a * c / 3) ^ (1 / 4 : ℝ) := by
  have hmin_pos : 0 < min (Real.sqrt a) (Real.sqrt c) :=
    lt_min (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hc)
  have htend0 : Tendsto (fun T : ℝ ↦ (4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_large : ∀ᶠ T : ℝ in atTop,
      (4 * a * c / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) < min (Real.sqrt a) (Real.sqrt c) :=
    htend0.eventually (gt_mem_nhds hmin_pos)
  exact ((eventually_gt_atTop (1 : ℝ)).and hev_large).mono fun T ⟨hT, hT_large⟩ ↦
    rpow_mul_minLatticeDist_diagQuadSeminorm_le ha hc v hT hT_large

/-- For `0 < a`, `0 < c`, and every `v : Fin 2 → ℝ`,
$\limsup_{T \to \infty} T^{1/2} \min_{1 \le q \le T} \langle q v \rangle_{a,c} \le
(4 a c / 3)^{1/4}$. -/
theorem limsup_rpow_mul_minLatticeDist_diagQuadSeminorm_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (v : Fin 2 → ℝ) :
    limsup (fun T : ℝ ↦
        T ^ (1 / 2 : ℝ) * minLatticeDist (diagQuadSeminorm a c ha.le hc.le) v T) atTop ≤
      (4 * a * c / 3) ^ (1 / 4 : ℝ) := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * minLatticeDist (diagQuadSeminorm a c ha.le hc.le) v T) := by
    simpa only [show (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) by norm_num] using
      isCoboundedUnder_rpow_mul_minLatticeDist (diagQuadSeminorm a c ha.le hc.le) v
  exact limsup_le_of_le hcob (eventually_minLatticeDist_le_diagQuad ha hc v)

/-- The asymptotic Dirichlet constant of `TauCeti.diagQuadSeminorm a c` (`0 < a, 0 < c`)
satisfies $\gamma_{\|\cdot\|_{a,c}}^{\mathrm{asymp}} \le (4 a c / 3)^{1/4}$. -/
theorem asympDirichletConst_diagQuadSeminorm_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    asympDirichletConst (diagQuadSeminorm a c ha.le hc.le) ≤ (4 * a * c / 3) ^ (1 / 4 : ℝ) := by
  rw [asympDirichletConst_def]
  refine Real.sSup_le ?_ (Real.rpow_nonneg (by positivity) _)
  rintro _ ⟨v, _, rfl⟩
  rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num]
  exact limsup_rpow_mul_minLatticeDist_diagQuadSeminorm_le ha hc v

/-- Every element of the Dirichlet spectrum $\mathbb{D}_{2,\|\cdot\|_{a,c}}$ (`0 < a, 0 < c`)
lies in $[0, (4 a c / 3)^{1/4}]$. -/
theorem dirichletSpectrum_diagQuadSeminorm_subset {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    dirichletSpectrum 2 (diagQuadSeminorm a c ha.le hc.le) ⊆
      Set.Icc 0 ((4 * a * c / 3) ^ (1 / 4 : ℝ)) :=
  (dirichletSpectrum_subset_Icc_asympDirichletConst 2 _).trans
    (Set.Icc_subset_Icc_right (asympDirichletConst_diagQuadSeminorm_le ha hc))

end AsymptoticBound

/-! ### Section 3: Uniform Upper Bound for Euclidean-Scaled Norms (`a = c > 0`) -/

section UniformSelfBound

private lemma half_le_abs_half_sub_int (m : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - m| := by
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [abs_of_nonpos (by linarith)]; linarith

/-- When `a = c > 0`, the uniform Dirichlet constant also satisfies
$\gamma_{\|\cdot\|_{a,a}} \le (4 a^2 / 3)^{1/4}$. -/
theorem uniformDirichletConst_diagQuadSeminorm_self_le {a : ℝ} (ha : 0 < a) :
    uniformDirichletConst (diagQuadSeminorm a a ha.le ha.le) ≤
      (4 * a ^ 2 / 3) ^ (1 / 4 : ℝ) := by
  let N := diagQuadSeminorm a a ha.le ha.le
  refine uniformDirichletConst_le_of_mem ((mem_uniformDirichletSet_iff N _).mpr
    ⟨Real.rpow_pos_of_pos (by positivity) _, fun v T hT ↦ ?_⟩)
  rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num]
  by_cases hT_gt : 2 / Real.sqrt 3 < T
  · have hT_large : (4 * a * a / 3) ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) <
        min (Real.sqrt a) (Real.sqrt a) := by
      rw [min_self, show 4 * a * a / 3 = 4 * a ^ 2 / 3 by ring]
      have hT_pos : 0 < T := zero_lt_one.trans hT
      have hr_pos : 0 < Real.sqrt a * T ^ (1 / 2 : ℝ) := by positivity
      have hdiv : (4 * a ^ 2 / 3) ^ (1 / 4 : ℝ) < Real.sqrt a * T ^ (1 / 2 : ℝ) := by
        refine (pow_lt_pow_iff_left₀ (by positivity) hr_pos.le (by norm_num : 4 ≠ 0)).mp ?_
        have hsqrt4 : (Real.sqrt a) ^ 4 = a ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha.le]
        rw [pow_four_rpow_one_fourth (by positivity), mul_pow, hsqrt4,
          pow_four_rpow_one_half hT_pos.le]
        have hsq_gt : 4 / 3 < T ^ 2 := by
          have hsq := pow_lt_pow_left₀ hT_gt (by positivity) (by norm_num : 2 ≠ 0)
          rwa [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
        nlinarith [sq_pos_of_pos ha]
      have hmul := mul_lt_mul_of_pos_right hdiv (Real.rpow_pos_of_pos hT_pos (-(1 / 2 : ℝ)))
      have hcancel : Real.sqrt a * T ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) = Real.sqrt a := by
        rw [mul_assoc, ← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      rwa [hcancel] at hmul
    obtain ⟨q, hq1, hqT, hmin_eq⟩ := exists_nat_minLatticeDist_eq N v hT.le
    refine ⟨q, hq1, hqT, ?_⟩
    rw [← hmin_eq, show (4 * a ^ 2 / 3) = 4 * a * a / 3 by ring]
    exact rpow_mul_minLatticeDist_diagQuadSeminorm_le ha ha v hT hT_large
  · push Not at hT_gt
    have hT_pos : 0 < T := zero_lt_one.trans hT
    refine ⟨1, le_rfl, by simpa using hT.le, ?_⟩
    simp only [Nat.cast_one, one_smul]
    let p : Fin 2 → ℤ := fun i ↦ round (v i)
    have hsq_round : ∀ x : ℝ, (x - (round x : ℝ)) ^ 2 ≤ 1 / 4 := fun x ↦ by
      rw [← sq_abs]
      nlinarith [abs_sub_round x, abs_nonneg (x - (round x : ℝ))]
    have hdist_le : latticeDist N v ≤ Real.sqrt (a / 2) := by
      refine (latticeDist_le N v p).trans ?_
      rw [diagQuadSeminorm_apply]
      refine Real.sqrt_le_sqrt ?_
      dsimp [p]
      nlinarith [ha.le, hsq_round (v 0), hsq_round (v 1)]
    have hpow_le : T ^ (1 / 2 : ℝ) ≤ (2 / Real.sqrt 3) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hT_pos.le hT_gt (by norm_num)
    have hprod : T ^ (1 / 2 : ℝ) * latticeDist N v ≤
        (2 / Real.sqrt 3) ^ (1 / 2 : ℝ) * Real.sqrt (a / 2) :=
      mul_le_mul hpow_le hdist_le (latticeDist_nonneg N v) (by positivity)
    refine hprod.trans ?_
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
    have hsqrt4 : (Real.sqrt (a / 2)) ^ 4 = (a / 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    rw [mul_pow, pow_four_rpow_one_half (by positivity), hsqrt4,
      pow_four_rpow_one_fourth (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg a]

/-- Specialization `a = 1`: the Euclidean norm on `Fin 2 → ℝ` satisfies
$\gamma_{\|\cdot\|_2} \le (4 / 3)^{1/4}$. -/
theorem uniformDirichletConst_euclidean_finTwo_le :
    uniformDirichletConst (diagQuadSeminorm 1 1 zero_le_one zero_le_one) ≤
      (4 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
  have h := uniformDirichletConst_diagQuadSeminorm_self_le one_pos
  simpa [show (4 * (1 : ℝ) ^ 2 / 3) = 4 / 3 by norm_num] using h

end UniformSelfBound

/-! ### Section 4: Uniform vs. Asymptotic Strict Separation Witness (`a = 1 / 100`, `c = 1`) -/

section SeparationWitness

/-- For `a = 1 / 100`, `c = 1`, `v = ![Real.sqrt 2 / 100, 1 / 2]`, and `T = 3 / 2`, every
`1 ≤ q ≤ T` satisfies `T ^ (1 / 2 : ℝ) * ⟨q v⟩_{a,c} > (4 * a * c / 3) ^ (1 / 4 : ℝ)`. -/
theorem diagQuad_separation_lower :
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (3 / 2 : ℝ) →
      (4 * (1 / 100 : ℝ) * 1 / 3) ^ (1 / 4 : ℝ) <
        (3 / 2 : ℝ) ^ (1 / 2 : ℝ) *
          latticeDist (diagQuadSeminorm (1 / 100) 1 (by norm_num) zero_le_one)
            ((q : ℝ) • ![Real.sqrt 2 / 100, 1 / 2]) := by
  intro q hq1 hqT
  have hq : q = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  subst hq
  simp only [Nat.cast_one, one_smul]
  let N := diagQuadSeminorm (1 / 100 : ℝ) 1 (by norm_num) zero_le_one
  let v : Fin 2 → ℝ := ![Real.sqrt 2 / 100, 1 / 2]
  have hv_dist : (1 / 2 : ℝ) ≤ latticeDist N v := by
    rw [latticeDist_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    dsimp only [N]
    rw [diagQuadSeminorm_apply]
    have hsqrt_half : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine hsqrt_half.trans_le (Real.sqrt_le_sqrt ?_)
    have h1 : (1 / 4 : ℝ) ≤ (1 / 2 - (p 1 : ℝ)) ^ 2 := by
      rw [← sq_abs]
      have hhalf : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - p 1| := half_le_abs_half_sub_int (p 1)
      nlinarith
    have h0 : 0 ≤ (1 / 100 : ℝ) * (v 0 - (p 0 : ℝ)) ^ 2 := by positivity
    have hv1 : v 1 = 1 / 2 := rfl
    rw [Pi.sub_apply, Pi.sub_apply, hv1, one_mul]
    linarith
  have hlt_pow : (4 * (1 / 100 : ℝ) * 1 / 3) ^ (1 / 4 : ℝ) <
      (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
    refine (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
    rw [pow_four_rpow_one_fourth (by norm_num), mul_pow,
      pow_four_rpow_one_half (by norm_num)]
    norm_num
  exact hlt_pow.trans_le (mul_le_mul_of_nonneg_left hv_dist (by positivity))

/-- Strict uniform lower bound for `diagQuadSeminorm (1 / 100) 1`:
`(4 * (1 / 100 : ℝ) * 1 / 3) ^ (1 / 4 : ℝ) < γ_N`. -/
theorem lt_uniformDirichletConst_diagQuad_separation :
    (4 * (1 / 100 : ℝ) * 1 / 3) ^ (1 / 4 : ℝ) <
      uniformDirichletConst (diagQuadSeminorm (1 / 100) 1 (by norm_num) zero_le_one) := by
  let N := diagQuadSeminorm (1 / 100 : ℝ) 1 (by norm_num) zero_le_one
  have hN : N.IsDefinite := isDefinite_diagQuadSeminorm (by norm_num) one_pos
  obtain ⟨q, hq1, hqT, hbd⟩ := exists_nat_rpow_mul_latticeDist_le hN
    ![Real.sqrt 2 / 100, 1 / 2] (by norm_num : (1 : ℝ) < 3 / 2)
  rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num] at hbd
  exact (diagQuad_separation_lower q hq1 hqT).trans_le hbd

/-- Strict separation between asymptotic and uniform Dirichlet constants for
`diagQuadSeminorm (1 / 100) 1`:
`asympDirichletConst N < uniformDirichletConst N`. -/
theorem asympDirichletConst_lt_uniformDirichletConst_diagQuad_separation :
    asympDirichletConst (diagQuadSeminorm (1 / 100) 1 (by norm_num) zero_le_one) <
      uniformDirichletConst (diagQuadSeminorm (1 / 100) 1 (by norm_num) zero_le_one) :=
  (asympDirichletConst_diagQuadSeminorm_le (by norm_num : (0 : ℝ) < 1 / 100) one_pos).trans_lt
    lt_uniformDirichletConst_diagQuad_separation

end SeparationWitness

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` positive witness: for `a = 2`, `c = 3`, and the irrational vector
`v = ![Real.sqrt 2, Real.sqrt 3]`, `diagQuadSeminorm 2 3` is definite, `v` admits a best
approximation sequence `(q, p)`, and its `limsup` of long displacement norms belongs to
`dirichletSpectrum 2 N ∩ Set.Icc 0 ((4 * 2 * 3 / 3) ^ (1 / 4 : ℝ))`. -/
theorem exists_isBestApproxSeq_mem_dirichletSpectrum_diagQuad :
    let N := diagQuadSeminorm 2 3 (by norm_num) (by norm_num)
    let v : Fin 2 → ℝ := ![Real.sqrt 2, Real.sqrt 3]
    N.IsDefinite ∧ v ∉ ratVecSet 2 ∧
      ∃ (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ), IsBestApproxSeq N v q p ∧
        limsup (fun n : ℕ ↦ N (longDisplacement 2 v q p n)) atTop ∈
          dirichletSpectrum 2 N ∩ Set.Icc 0 ((4 * (2 : ℝ) * 3 / 3) ^ (1 / 4 : ℝ)) := by
  let N := diagQuadSeminorm 2 3 (by norm_num) (by norm_num)
  let v : Fin 2 → ℝ := ![Real.sqrt 2, Real.sqrt 3]
  have hN : N.IsDefinite := isDefinite_diagQuadSeminorm (by norm_num) (by norm_num)
  have hv : v ∉ ratVecSet 2 := fun h ↦ by
    obtain ⟨r, hr⟩ := h 0
    exact irrational_sqrt_two ⟨r, hr.symm⟩
  obtain ⟨q, p, hqp⟩ := exists_isBestApproxSeq hN hv
  have hmem := hqp.limsup_norm_longDisplacement_mem_dirichletSpectrum
  exact ⟨hN, hv, q, p, hqp, hmem,
    dirichletSpectrum_diagQuadSeminorm_subset (by norm_num) (by norm_num) hmem⟩

/-- Concrete non-membership witness: `(4 * a * c / 3) ^ (1 / 4 : ℝ) + 1` does not belong to
`dirichletSpectrum 2 (diagQuadSeminorm a c ha.le hc.le)` for `0 < a` and `0 < c`. -/
theorem add_one_not_mem_dirichletSpectrum_diagQuad {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (4 * a * c / 3) ^ (1 / 4 : ℝ) + 1 ∉
      dirichletSpectrum 2 (diagQuadSeminorm a c ha.le hc.le) := by
  intro hmem
  have hle := (dirichletSpectrum_diagQuadSeminorm_subset ha hc hmem).2
  linarith

/-- Sharpness witness for definiteness: `diagQuadSeminorm 1 0 zero_le_one le_rfl` is not
definite, as witnessed by `![0, 1]`. -/
theorem not_isDefinite_diagQuadSeminorm_zero_right :
    ¬ (diagQuadSeminorm 1 0 zero_le_one le_rfl).IsDefinite := by
  intro hdef
  have h0 : diagQuadSeminorm 1 0 zero_le_one le_rfl ![0, 1] = 0 := by simp
  have hvec := hdef ![0, 1] h0
  simpa using congr_fun hvec 1

end ConcreteWitnesses

end TauCeti
