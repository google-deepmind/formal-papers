module

public import PaperLib.Analysis.Octonion.SphericalGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Twist Angle, $G_2$-Completeness, and Jacobian Rank $4$ on Imaginary Octonions

This module develops the twist angle invariant $\psi(a, b, c) \in [0, \pi]$, $G_2$-completeness of
the five spherical invariants on $(S^6)^3$, the rank-$4$ differential of the invariant map away
from associative triples, and concrete Cayley and associative witnesses:

1. **Twist angle (`Octonion.TwistAngle.twistAngle`)**:
   Defined as $\arccos(I_4(a, b, c) / \sqrt{\mathrm{gramDet}_3(a, b, c)})$ when
   $\mathrm{gramDet}_3(a, b, c) > 0$ and $0$ otherwise, obeying
   $I_4 = \sqrt{\mathrm{gramDet}_3} \cos \psi$ and
   $I_5 = 2 \sqrt{\mathrm{gramDet}_3} \sin \psi$ for all triples, uniqueness in $[0, \pi]$,
   extreme characterizations at $\psi \in \{0, \pi\}$ and $\psi = \pi / 2$, and
   $G_2$-invariance (`Octonion.TwistAngle.map_twistAngle`).
2. **$G_2$-completeness**
   (`Octonion.TwistAngle.exists_map_triple_of_invariants_eq`):
   Any two unit imaginary triples $(a, b, c)$ and $(a', b', c')$ with equal pairwise inner products
   $\langle b, c \rangle$, $\langle a, c \rangle$, $\langle a, b \rangle$ and equal twist angles
   $\psi$ lie in the same $G_2$-orbit.
3. **Jacobian rank $4$**:
   The five-invariant map `octInvariantMap` is Fr\'echet differentiable away from associative
   triples (`hasFDerivAt_octInvariantMap`), and at every non-associative unit triple its
   differential `octInvariantFDeriv` restricted to the tangent space `tripleTangentSpace` has
   rank $4$ (`finrank_range_octInvariantFDerivOnTangent_eq_four`).
4. **Concrete witnesses**:
   The orthogonal Cayley triple $(\mathbf{i}, \mathbf{j}, \ell)$ achieves
   $(I_4, I_5, \mathrm{gramDet}_3, \psi) = (0, 2, 1, \pi / 2)$ with nonvanishing associator, while
   the associative triple $(\mathbf{i}, \mathbf{j}, \mathbf{i} \times \mathbf{j})$ achieves
   $(I_4, I_5, \mathrm{gramDet}_3, \psi) = (1, 0, 1, 0)$.

## Main declarations

- `Octonion.TwistAngle.twistAngle`,
  `Octonion.TwistAngle.scalarThreeForm_eq_sqrt_gramDet₃_mul_cos_twistAngle`,
  `Octonion.TwistAngle.assocNorm_eq_two_mul_sqrt_gramDet₃_mul_sin_twistAngle`,
  `Octonion.TwistAngle.eq_twistAngle_of_mem_Icc_of_eq`,
  `Octonion.TwistAngle.assocNorm_eq_zero_iff_twistAngle_eq_zero_or_pi`,
  `Octonion.TwistAngle.twistAngle_eq_pi_div_two_iff`
- `Octonion.TwistAngle.map_twistAngle`,
  `Octonion.TwistAngle.exists_map_triple_of_gram_eq_of_twistAngle_eq`,
  `Octonion.TwistAngle.exists_map_triple_of_invariants_eq`
- `Octonion.TwistAngle.octInvariantMap`, `Octonion.TwistAngle.octInvariantFDeriv`,
  `Octonion.TwistAngle.tripleTangentSpace`,
  `Octonion.TwistAngle.hasFDerivAt_octInvariantMap`,
  `Octonion.TwistAngle.finrank_range_octInvariantFDerivOnTangent_eq_four`
- `Octonion.TwistAngle.stdImI`, `Octonion.TwistAngle.stdImJ`,
  `Octonion.TwistAngle.stdDoublingUnit`,
  `Octonion.TwistAngle.stdCayleyTriple_invariants`,
  `Octonion.TwistAngle.stdAssociativeTriple_invariants`

## References

* Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*,
  arXiv:2606.01668 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Octonion.TwistAngle

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal
open Octonion.SphericalGeometry
open scoped Quaternion InnerProductSpace

/-! ### 1. Twist angle -/

section TwistAngle

/-- The **twist angle** $\psi(a, b, c) \in [0, \pi]$ of an imaginary octonion triple, defined as
$\arccos(I_4(a, b, c) / \sqrt{\mathrm{gramDet}_3(a, b, c)})$ when
$\mathrm{gramDet}_3(a, b, c) > 0$, and $0$ otherwise. -/
noncomputable def twistAngle (a b c : imaginary ℝ) : ℝ :=
  if 0 < gramDet₃ a b c then
    Real.arccos (scalarThreeForm a b c / Real.sqrt (gramDet₃ a b c))
  else
    0

/-- Definitional unfolding of `Octonion.TwistAngle.twistAngle`. -/
theorem twistAngle_def (a b c : imaginary ℝ) :
    twistAngle a b c =
      if 0 < gramDet₃ a b c then
        Real.arccos (scalarThreeForm a b c / Real.sqrt (gramDet₃ a b c))
      else
        0 := by
  rfl

/-- Evaluation of `twistAngle` on nondegenerate triples ($\mathrm{gramDet}_3 > 0$). -/
theorem twistAngle_of_pos {a b c : imaginary ℝ} (h : 0 < gramDet₃ a b c) :
    twistAngle a b c = Real.arccos (scalarThreeForm a b c / Real.sqrt (gramDet₃ a b c)) := by
  rw [twistAngle_def, ite_eq_left_iff]; exact fun nh ↦ absurd h nh

/-- Evaluation of `twistAngle` on degenerate triples ($\mathrm{gramDet}_3 \le 0$). -/
theorem twistAngle_of_not_pos {a b c : imaginary ℝ} (h : ¬ 0 < gramDet₃ a b c) :
    twistAngle a b c = 0 := by
  rw [twistAngle_def, ite_eq_right_iff]; exact fun hp ↦ absurd hp h

/-- The twist angle always lies in $[0, \pi]$. -/
theorem twistAngle_mem_Icc (a b c : imaginary ℝ) : twistAngle a b c ∈ Set.Icc 0 Real.pi := by
  rw [twistAngle_def]
  split_ifs
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  · exact ⟨le_rfl, Real.pi_pos.le⟩

/-- Nonnegativity of `twistAngle`. -/
theorem twistAngle_nonneg (a b c : imaginary ℝ) : 0 ≤ twistAngle a b c :=
  (twistAngle_mem_Icc a b c).1

/-- Upper bound `twistAngle ≤ π`. -/
theorem twistAngle_le_pi (a b c : imaginary ℝ) : twistAngle a b c ≤ Real.pi :=
  (twistAngle_mem_Icc a b c).2

/-- Sharp Cauchy--Schwarz-type bound $|I_4(a, b, c)| \le \sqrt{\mathrm{gramDet}_3(a, b, c)}$. -/
theorem abs_scalarThreeForm_le_sqrt_gramDet₃ (a b c : imaginary ℝ) :
    |scalarThreeForm a b c| ≤ Real.sqrt (gramDet₃ a b c) := by
  have hsq : scalarThreeForm a b c ^ 2 ≤ gramDet₃ a b c := by
    rw [← octPythagorean_general a b c]
    have hnonneg : 0 ≤ (1 / 4 : ℝ) * assocNorm a b c ^ 2 := by positivity
    linarith
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

private lemma scalarThreeForm_div_mem_Icc {a b c : imaginary ℝ} (h : 0 < gramDet₃ a b c) :
    scalarThreeForm a b c / Real.sqrt (gramDet₃ a b c) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsqrt : 0 < Real.sqrt (gramDet₃ a b c) := Real.sqrt_pos.mpr h
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hsqrt, div_le_one hsqrt]
  exact abs_scalarThreeForm_le_sqrt_gramDet₃ a b c

/-- Exact cosine formula $I_4(a, b, c) = \sqrt{\mathrm{gramDet}_3(a, b, c)} \cos \psi(a, b, c)$
valid for all $a, b, c \in \mathrm{Im}\,\mathbb{O}$. -/
theorem scalarThreeForm_eq_sqrt_gramDet₃_mul_cos_twistAngle (a b c : imaginary ℝ) :
    scalarThreeForm a b c = Real.sqrt (gramDet₃ a b c) * Real.cos (twistAngle a b c) := by
  by_cases hpos : 0 < gramDet₃ a b c
  · have hmem := scalarThreeForm_div_mem_Icc hpos
    rw [twistAngle_of_pos hpos, Real.cos_arccos hmem.1 hmem.2,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
  · have hg0 : gramDet₃ a b c = 0 := le_antisymm (not_lt.mp hpos) (gramDet₃_nonneg a b c)
    have h3 : scalarThreeForm a b c = 0 := by
      have habs := abs_scalarThreeForm_le_sqrt_gramDet₃ a b c
      rw [hg0, Real.sqrt_zero] at habs
      exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    rw [h3, hg0, Real.sqrt_zero, zero_mul]

/-- Exact sine formula $I_5(a, b, c) = 2 \sqrt{\mathrm{gramDet}_3(a, b, c)} \sin \psi(a, b, c)$
valid for all $a, b, c \in \mathrm{Im}\,\mathbb{O}$. -/
theorem assocNorm_eq_two_mul_sqrt_gramDet₃_mul_sin_twistAngle (a b c : imaginary ℝ) :
    assocNorm a b c = 2 * Real.sqrt (gramDet₃ a b c) * Real.sin (twistAngle a b c) := by
  by_cases hpos : 0 < gramDet₃ a b c
  · have hsin : 0 ≤ Real.sin (twistAngle a b c) :=
      Real.sin_nonneg_of_mem_Icc (twistAngle_mem_Icc a b c)
    have hcos := scalarThreeForm_eq_sqrt_gramDet₃_mul_cos_twistAngle a b c
    have hpyth := octPythagorean_general a b c
    have hsq_sin : Real.sin (twistAngle a b c) ^ 2 = 1 - Real.cos (twistAngle a b c) ^ 2 :=
      eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _)
    have hsqrt_sq : Real.sqrt (gramDet₃ a b c) ^ 2 = gramDet₃ a b c := Real.sq_sqrt hpos.le
    have hsq : assocNorm a b c ^ 2 =
        (2 * Real.sqrt (gramDet₃ a b c) * Real.sin (twistAngle a b c)) ^ 2 := by
      calc assocNorm a b c ^ 2
          = 4 * (gramDet₃ a b c - scalarThreeForm a b c ^ 2) := by linarith
        _ = 4 * (Real.sqrt (gramDet₃ a b c) ^ 2 -
              (Real.sqrt (gramDet₃ a b c) * Real.cos (twistAngle a b c)) ^ 2) := by
            rw [hsqrt_sq, ← hcos]
        _ = 4 * Real.sqrt (gramDet₃ a b c) ^ 2 * (1 - Real.cos (twistAngle a b c) ^ 2) := by ring
        _ = (2 * Real.sqrt (gramDet₃ a b c) * Real.sin (twistAngle a b c)) ^ 2 := by
            rw [← hsq_sin]; ring
    exact (sq_eq_sq₀ (assocNorm_nonneg a b c) (by positivity)).mp hsq
  · have hg0 : gramDet₃ a b c = 0 := le_antisymm (not_lt.mp hpos) (gramDet₃_nonneg a b c)
    have hpyth := octPythagorean_general a b c
    rw [hg0] at hpyth
    have h5sq : assocNorm a b c ^ 2 = 0 := by
      have h3sq : 0 ≤ scalarThreeForm a b c ^ 2 := sq_nonneg _
      have h5nn : 0 ≤ (1 / 4 : ℝ) * assocNorm a b c ^ 2 := by positivity
      linarith
    rw [sq_eq_zero_iff.mp h5sq, hg0, Real.sqrt_zero, mul_zero, zero_mul]

/-- Uniqueness of the twist angle in $[0, \pi]$ when $\mathrm{gramDet}_3(a, b, c) > 0$. -/
theorem eq_twistAngle_of_mem_Icc_of_eq {a b c : imaginary ℝ} (h : 0 < gramDet₃ a b c)
    {ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 Real.pi)
    (hcos : scalarThreeForm a b c = Real.sqrt (gramDet₃ a b c) * Real.cos ψ) :
    ψ = twistAngle a b c := by
  have hcos_eq : scalarThreeForm a b c / Real.sqrt (gramDet₃ a b c) = Real.cos ψ := by
    rw [hcos, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr h).ne']
  rw [twistAngle_of_pos h, hcos_eq, Real.arccos_cos hψ.1 hψ.2]

/-- Extreme twist angles $\psi \in \{0, \pi\}$ characterize vanishing of the associator when
$\mathrm{gramDet}_3(a, b, c) > 0$. -/
theorem assocNorm_eq_zero_iff_twistAngle_eq_zero_or_pi {a b c : imaginary ℝ}
    (h : 0 < gramDet₃ a b c) :
    assocNorm a b c = 0 ↔ twistAngle a b c = 0 ∨ twistAngle a b c = Real.pi := by
  have h2sqrt : 2 * Real.sqrt (gramDet₃ a b c) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr h).ne'
  rw [assocNorm_eq_two_mul_sqrt_gramDet₃_mul_sin_twistAngle, mul_eq_zero, or_iff_right h2sqrt]
  have hmem := twistAngle_mem_Icc a b c
  constructor
  · intro hsin
    have hcos_sq : Real.cos (twistAngle a b c) ^ 2 = 1 := by
      have htrig := Real.sin_sq_add_cos_sq (twistAngle a b c)
      rw [hsin, zero_pow two_ne_zero, zero_add] at htrig; exact htrig
    rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcosneg1
    · left; rw [← Real.arccos_cos hmem.1 hmem.2, hcos1, Real.arccos_one]
    · right; rw [← Real.arccos_cos hmem.1 hmem.2, hcosneg1, Real.arccos_neg_one]
  · rintro (ht | ht) <;> rw [ht] <;> simp

/-- Maximal associator at fixed Gram determinant ($\psi = \pi / 2$) characterizes vanishing of
$I_4(a, b, c)$ when $\mathrm{gramDet}_3(a, b, c) > 0$. -/
theorem twistAngle_eq_pi_div_two_iff {a b c : imaginary ℝ} (h : 0 < gramDet₃ a b c) :
    twistAngle a b c = Real.pi / 2 ↔
      scalarThreeForm a b c = 0 ∧ assocNorm a b c = 2 * Real.sqrt (gramDet₃ a b c) := by
  constructor
  · intro ht
    exact ⟨by rw [scalarThreeForm_eq_sqrt_gramDet₃_mul_cos_twistAngle, ht,
        Real.cos_pi_div_two, mul_zero],
      by rw [assocNorm_eq_two_mul_sqrt_gramDet₃_mul_sin_twistAngle, ht,
        Real.sin_pi_div_two, mul_one]⟩
  · rintro ⟨h3, _⟩
    rw [twistAngle_of_pos h, h3, zero_div, Real.arccos_zero]

end TwistAngle

/-! ### 2. $G_2$-completeness of the spherical invariants -/

/-- Every automorphism preserves `twistAngle`. -/
@[simp]
theorem map_twistAngle (f : AlgAut) (a b c : imaginary ℝ) :
    twistAngle (f.restrictImag a) (f.restrictImag b) (f.restrictImag c) = twistAngle a b c := by
  simp only [twistAngle_def, map_gramDet₃ f, map_scalarThreeForm f]

/-- **$G_2$-completeness** for arbitrary imaginary triples with matching Gram matrix and twist
angle. -/
theorem exists_map_triple_of_gram_eq_of_twistAngle_eq {a b c a' b' c' : imaginary ℝ}
    (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖) (hc : ‖c‖ = ‖c'‖)
    (hbc : ⟪b, c⟫_ℝ = ⟪b', c'⟫_ℝ) (hac : ⟪a, c⟫_ℝ = ⟪a', c'⟫_ℝ) (hab : ⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ)
    (hpsi : twistAngle a b c = twistAngle a' b' c') :
    ∃ f : AlgAut, f.restrictImag a = a' ∧ f.restrictImag b = b' ∧ f.restrictImag c = c' := by
  obtain ⟨f₀, hfa, hfb⟩ := AlgAut.exists_map_pair_eq ha hb hab
  let c₁ := f₀.restrictImag c
  have hc₁ : ‖c₁‖ = ‖c'‖ := by rw [← hc]; exact f₀.restrictImag.norm_map c
  have hbc₁ : ⟪b', c₁⟫_ℝ = ⟪b', c'⟫_ℝ := by
    nth_rw 1 [← hfb]; exact (f₀.restrictImag.inner_map_map b c).trans hbc
  have hac₁ : ⟪a', c₁⟫_ℝ = ⟪a', c'⟫_ℝ := by
    nth_rw 1 [← hfa]; exact (f₀.restrictImag.inner_map_map a c).trans hac
  have hpsi₁ : twistAngle a' b' c₁ = twistAngle a' b' c' := by
    have hmap := map_twistAngle f₀ a b c; rw [hfa, hfb] at hmap; exact hmap.trans hpsi
  have hgram : gramDet₃ a' b' c₁ = gramDet₃ a' b' c' := by
    rw [gramDet₃_eq, gramDet₃_eq, hc₁, hbc₁, hac₁]
  suffices h : ∃ g : AlgAut,
      g.restrictImag a' = a' ∧ g.restrictImag b' = b' ∧ g.restrictImag c₁ = c' by
    rcases h with ⟨g, hga, hgb, hgc⟩
    refine ⟨g * f₀, ?_, ?_, ?_⟩
    · change g.restrictImag (f₀.restrictImag a) = a'; rw [hfa, hga]
    · change g.restrictImag (f₀.restrictImag b) = b'; rw [hfb, hgb]
    · change g.restrictImag (f₀.restrictImag c) = c'; exact hgc
  by_cases hcross : imaginaryCross a' b' = 0
  · by_cases ha'0 : a' = 0
    · obtain ⟨g, hgb, hgc⟩ := AlgAut.exists_map_pair_eq (a := b') (b := c₁) (a' := b') (b' := c')
        rfl hc₁ hbc₁
      exact ⟨g, by rw [ha'0, map_zero], hgb, hgc⟩
    · have hb'_eq : b' = (⟪a', b'⟫_ℝ / ‖a'‖ ^ 2) • a' :=
        eq_proj_smul_of_imaginaryCross_eq_zero ha'0 hcross
      obtain ⟨g, hga, hgc⟩ := AlgAut.exists_map_pair_eq (a := a') (b := c₁) (a' := a') (b' := c')
        rfl hc₁ hac₁
      refine ⟨g, hga, ?_, hgc⟩
      conv_lhs => rw [hb'_eq]
      rw [_root_.map_smul, hga, ← hb'_eq]
  · obtain ⟨u, v, hu, hv, huv, ha'_eq, hb'_eq, hcross_eq, hspan⟩ :=
      exists_orthonormal_pair_of_imaginaryCross_ne_zero hcross
    let e₃ := imaginaryCross u v
    let K := quatSubalgebraImag a' b'
    have hK_eq : K = quatSubalgebraImag u v := hspan
    have ha0 : ‖a'‖ ≠ 0 := fun h0 ↦ by
      apply hcross; rw [norm_eq_zero.mp h0, imaginaryCross_zero_left]
    have hcross_pos : ‖imaginaryCross a' b'‖ ≠ 0 := norm_ne_zero_iff.mpr hcross
    have hc_proj_eq : K.starProjection c₁ = K.starProjection c' := by
      have hI4_eq : scalarThreeForm a' b' c₁ = scalarThreeForm a' b' c' := by
        rw [scalarThreeForm_eq_sqrt_gramDet₃_mul_cos_twistAngle,
          scalarThreeForm_eq_sqrt_gramDet₃_mul_cos_twistAngle, hgram, hpsi₁]
      have hu_inn : ⟪u, c₁⟫_ℝ = ⟪u, c'⟫_ℝ := by
        have h : ‖a'‖ * ⟪u, c₁⟫_ℝ = ‖a'‖ * ⟪u, c'⟫_ℝ := by
          calc ‖a'‖ * ⟪u, c₁⟫_ℝ = ⟪‖a'‖ • u, c₁⟫_ℝ := by rw [real_inner_smul_left]
            _ = ⟪a', c₁⟫_ℝ := by rw [← ha'_eq]
            _ = ⟪a', c'⟫_ℝ := hac₁
            _ = ⟪‖a'‖ • u, c'⟫_ℝ := by rw [← ha'_eq]
            _ = ‖a'‖ * ⟪u, c'⟫_ℝ := by rw [real_inner_smul_left]
        exact mul_left_cancel₀ ha0 h
      have hv_inn : ⟪v, c₁⟫_ℝ = ⟪v, c'⟫_ℝ := by
        have hs0 : ‖a'‖⁻¹ * ‖imaginaryCross a' b'‖ ≠ 0 :=
          mul_ne_zero (inv_ne_zero ha0) hcross_pos
        have h1 : ⟪b', c₁⟫_ℝ = ⟪b', u⟫_ℝ * ⟪u, c₁⟫_ℝ +
            (‖a'‖⁻¹ * ‖imaginaryCross a' b'‖) * ⟪v, c₁⟫_ℝ := by
          conv_lhs => rw [hb'_eq]
          simp only [inner_add_left, real_inner_smul_left]
        have h2 : ⟪b', c'⟫_ℝ = ⟪b', u⟫_ℝ * ⟪u, c'⟫_ℝ +
            (‖a'‖⁻¹ * ‖imaginaryCross a' b'‖) * ⟪v, c'⟫_ℝ := by
          conv_lhs => rw [hb'_eq]
          simp only [inner_add_left, real_inner_smul_left]
        have hdiff : (‖a'‖⁻¹ * ‖imaginaryCross a' b'‖) * ⟪v, c₁⟫_ℝ =
            (‖a'‖⁻¹ * ‖imaginaryCross a' b'‖) * ⟪v, c'⟫_ℝ := by
          linear_combination hbc₁ - h1 + h2 - ⟪b', u⟫_ℝ * hu_inn
        exact mul_left_cancel₀ hs0 hdiff
      have he₃_inn : ⟪e₃, c₁⟫_ℝ = ⟪e₃, c'⟫_ℝ := by
        have hI4_f : ∀ z, scalarThreeForm a' b' z = ‖imaginaryCross a' b'‖ * ⟪e₃, z⟫_ℝ :=
          fun z ↦ by rw [scalarThreeForm_def]; nth_rw 1 [hcross_eq]; rw [real_inner_smul_left]
        have h : ‖imaginaryCross a' b'‖ * ⟪e₃, c₁⟫_ℝ = ‖imaginaryCross a' b'‖ * ⟪e₃, c'⟫_ℝ := by
          rw [← hI4_f c₁, ← hI4_f c', hI4_eq]
        exact mul_left_cancel₀ hcross_pos h
      have hinner_eq : ∀ w ∈ K, ⟪c₁, w⟫_ℝ = ⟪c', w⟫_ℝ := by
        intro w hw
        have hu' : ⟪c₁, u⟫_ℝ = ⟪c', u⟫_ℝ :=
          (real_inner_comm _ _).trans (hu_inn.trans (real_inner_comm _ _))
        have hv' : ⟪c₁, v⟫_ℝ = ⟪c', v⟫_ℝ :=
          (real_inner_comm _ _).trans (hv_inn.trans (real_inner_comm _ _))
        have he' : ⟪c₁, imaginaryCross u v⟫_ℝ = ⟪c', imaginaryCross u v⟫_ℝ :=
          (real_inner_comm _ _).trans (he₃_inn.trans (real_inner_comm _ _))
        change w ∈ quatSubalgebraImag a' b' at hw
        rw [quatSubalgebraImag_def] at hw
        induction hw using Submodule.span_induction with
        | mem z hz =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · conv_lhs => rw [ha'_eq]
            conv_rhs => rw [ha'_eq]
            rw [real_inner_smul_right, real_inner_smul_right, hu']
          · conv_lhs => rw [hb'_eq]
            conv_rhs => rw [hb'_eq]
            simp only [inner_add_right, real_inner_smul_right, hu', hv']
          · conv_lhs => rw [hcross_eq]
            conv_rhs => rw [hcross_eq]
            rw [real_inner_smul_right, real_inner_smul_right, he']
        | zero => simp
        | add x y _ _ hx hy => rw [inner_add_right, inner_add_right, hx, hy]
        | smul t x _ hx => rw [real_inner_smul_right, real_inner_smul_right, hx]
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.starProjection_apply_mem c')
        fun w hw ↦ ?_
      have h0 := K.starProjection_inner_eq_zero c' w hw
      rw [inner_sub_left] at h0 ⊢; rw [hinner_eq w hw]; exact h0
    let p := K.starProjection c₁
    let c₁_perp := Kᗮ.starProjection c₁
    let c'_perp := Kᗮ.starProjection c'
    have hc₁_split : c₁ = p + c₁_perp := (K.starProjection_add_starProjection_orthogonal c₁).symm
    have hc'_split : c' = p + c'_perp := by
      change c' = K.starProjection c₁ + Kᗮ.starProjection c'
      rw [hc_proj_eq]; exact (K.starProjection_add_starProjection_orthogonal c').symm
    have hperp_norm : ‖c₁_perp‖ = ‖c'_perp‖ := by
      have hI5_eq : assocNorm a' b' c₁ = assocNorm a' b' c' := by
        rw [assocNorm_eq_two_mul_sqrt_gramDet₃_mul_sin_twistAngle,
          assocNorm_eq_two_mul_sqrt_gramDet₃_mul_sin_twistAngle, hgram, hpsi₁]
      have hsq1 := norm_sq_associatorImag a' b' c₁
      have hsq2 := norm_sq_associatorImag a' b' c'
      have h4cross : 4 * ‖imaginaryCross a' b'‖ ^ 2 ≠ 0 := by positivity
      have hnorm_sq : ‖c₁_perp‖ ^ 2 = ‖c'_perp‖ ^ 2 := by
        apply mul_left_cancel₀ h4cross
        rw [← hsq1, ← hsq2, ← assocNorm_def, ← assocNorm_def, hI5_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
    by_cases hperp0 : c₁_perp = 0
    · have hc'_perp0 : c'_perp = 0 := norm_eq_zero.mp (by rw [← hperp_norm, hperp0, norm_zero])
      refine ⟨1, rfl, rfl, ?_⟩; change c₁ = c'; rw [hc₁_split, hc'_split, hperp0, hc'_perp0]
    · have hc'_perp0 : c'_perp ≠ 0 :=
        fun h ↦ hperp0 (norm_eq_zero.mp (by rw [hperp_norm, h, norm_zero]))
      let ℓ₁ := ‖c₁_perp‖⁻¹ • c₁_perp; let ℓ' := ‖c'_perp‖⁻¹ • c'_perp
      have hℓ₁ : ‖ℓ₁‖ = 1 := norm_smul_inv_norm hperp0
      have hℓ' : ‖ℓ'‖ = 1 := norm_smul_inv_norm hc'_perp0
      have hℓ₁_orth : ℓ₁ ∈ (quatSubalgebraImag u v)ᗮ := by
        rw [← hK_eq]; exact Submodule.smul_mem _ _ (Submodule.coe_mem _)
      have hℓ'_orth : ℓ' ∈ (quatSubalgebraImag u v)ᗮ := by
        rw [← hK_eq]; exact Submodule.smul_mem _ _ (Submodule.coe_mem _)
      obtain ⟨g, hgu, hgv, hgℓ⟩ :=
        AlgAut.exists_map_cayleyTriple hu hv huv hℓ₁ hℓ₁_orth hu hv huv hℓ' hℓ'_orth
      have hga' : g.restrictImag a' = a' := by
        conv_lhs => rw [ha'_eq]
        rw [_root_.map_smul, hgu, ← ha'_eq]
      have hgb' : g.restrictImag b' = b' := by
        conv_lhs => rw [hb'_eq]
        rw [_root_.map_add, _root_.map_smul, _root_.map_smul, hgu, hgv, ← hb'_eq]
      have hgp : g.restrictImag p = p := by
        have hp_mem : p ∈ quatSubalgebraImag u v := by
          rw [← hK_eq]; exact K.starProjection_apply_mem c₁
        have hfix : ∀ z ∈ quatSubalgebraImag u v, g.restrictImag z = z := by
          intro z hz; rw [quatSubalgebraImag_def] at hz
          induction hz using Submodule.span_induction with
          | mem w hw =>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl
            · exact hgu
            · exact hgv
            · rw [g.map_imaginaryCross, hgu, hgv]
          | zero => exact map_zero _
          | add x y _ _ hx hy => rw [_root_.map_add, hx, hy]
          | smul t x _ hx => rw [_root_.map_smul, hx]
        exact hfix p hp_mem
      have hgc_perp : g.restrictImag c₁_perp = c'_perp := by
        have hc₁_eq : c₁_perp = ‖c₁_perp‖ • ℓ₁ :=
          (smul_inv_smul₀ (norm_ne_zero_iff.mpr hperp0) c₁_perp).symm
        have hc'_eq : c'_perp = ‖c₁_perp‖ • ℓ' := by
          rw [hperp_norm]; exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hc'_perp0) c'_perp).symm
        rw [hc₁_eq, hc'_eq, _root_.map_smul, hgℓ]
      refine ⟨g, hga', hgb', ?_⟩
      rw [hc₁_split, hc'_split, _root_.map_add, hgp, hgc_perp]

/-- **$G_2$-completeness** on unit imaginary octonion triples $(S^6)^3$: any two triples
$(a, b, c)$ and $(a', b', c')$ with matching inner products $\langle b, c \rangle$,
$\langle a, c \rangle$, $\langle a, b \rangle$ and twist angle $\psi$ lie in the same
$G_2$-orbit. -/
theorem exists_map_triple_of_invariants_eq {a b c a' b' c' : imaginary ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ha' : ‖a'‖ = 1) (hb' : ‖b'‖ = 1) (hc' : ‖c'‖ = 1)
    (hbc : ⟪b, c⟫_ℝ = ⟪b', c'⟫_ℝ) (hac : ⟪a, c⟫_ℝ = ⟪a', c'⟫_ℝ) (hab : ⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ)
    (hpsi : twistAngle a b c = twistAngle a' b' c') :
    ∃ f : AlgAut, f.restrictImag a = a' ∧ f.restrictImag b = b' ∧ f.restrictImag c = c' :=
  exists_map_triple_of_gram_eq_of_twistAngle_eq
    (ha.trans ha'.symm) (hb.trans hb'.symm) (hc.trans hc'.symm) hbc hac hab hpsi

/-! ### 3. Jacobian rank 4 of the invariant map -/

section InvariantMapRank

private noncomputable def imaginaryCrossCLM :
    imaginary ℝ →L[ℝ] imaginary ℝ →L[ℝ] imaginary ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun b ↦ imaginaryCross a b
            map_add' := fun b₁ b₂ ↦ imaginaryCross_add_right a b₁ b₂
            map_smul' := fun r b ↦ imaginaryCross_smul_right r a b }
      map_add' := fun a₁ a₂ ↦ by ext1 b; simp [imaginaryCross_add_left]
      map_smul' := fun r a ↦ by ext1 b; simp [imaginaryCross_smul_left] }

@[simp]
private lemma imaginaryCrossCLM_apply (a b : imaginary ℝ) :
    imaginaryCrossCLM a b = imaginaryCross a b :=
  rfl

private noncomputable def associatorImagCLM :
    imaginary ℝ →L[ℝ] imaginary ℝ →L[ℝ] imaginary ℝ →L[ℝ] imaginary ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun b ↦ orderGateOp a b
            map_add' := fun b₁ b₂ ↦ orderGateOp_add_right a b₁ b₂
            map_smul' := fun r b ↦ orderGateOp_smul_right r a b }
      map_add' := fun a₁ a₂ ↦ by ext1 b; ext1 c; simp [associatorImag_add_left]
      map_smul' := fun r a ↦ by ext1 b; ext1 c; simp [associatorImag_smul_left] }

@[simp]
private lemma associatorImagCLM_apply (a b c : imaginary ℝ) :
    associatorImagCLM a b c = associatorImag a b c := by
  exact orderGateOp_apply a b c

/-- The five-$G_2$-invariant map on $(\mathrm{Im}\,\mathbb{O})^3$:
$p = (a, b, c) \mapsto (\langle b, c \rangle, \langle a, c \rangle, \langle a, b \rangle,
I_4(a, b, c), I_5(a, b, c))$. -/
noncomputable def octInvariantMap (p : imaginary ℝ × imaginary ℝ × imaginary ℝ) : Fin 5 → ℝ :=
  ![⟪p.2.1, p.2.2⟫_ℝ, ⟪p.1, p.2.2⟫_ℝ, ⟪p.1, p.2.1⟫_ℝ,
    scalarThreeForm p.1 p.2.1 p.2.2, assocNorm p.1 p.2.1 p.2.2]

/-- Definitional unfolding of `Octonion.TwistAngle.octInvariantMap`. -/
theorem octInvariantMap_def (p : imaginary ℝ × imaginary ℝ × imaginary ℝ) :
    octInvariantMap p = ![⟪p.2.1, p.2.2⟫_ℝ, ⟪p.1, p.2.2⟫_ℝ, ⟪p.1, p.2.1⟫_ℝ,
      scalarThreeForm p.1 p.2.1 p.2.2, assocNorm p.1 p.2.1 p.2.2] := by
  rfl

@[simp, grind =]
theorem octInvariantMap_apply (p : imaginary ℝ × imaginary ℝ × imaginary ℝ) :
    octInvariantMap p = ![⟪p.2.1, p.2.2⟫_ℝ, ⟪p.1, p.2.2⟫_ℝ, ⟪p.1, p.2.1⟫_ℝ,
      scalarThreeForm p.1 p.2.1 p.2.2, assocNorm p.1 p.2.1 p.2.2] := by
  rfl

/-- Fréchet derivative of `octInvariantMap` at $(a, b, c)$ (valid whenever $[a, b, c] \ne 0$). -/
noncomputable def octInvariantFDeriv (a b c : imaginary ℝ) :
    (imaginary ℝ × imaginary ℝ × imaginary ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        ![⟪b, v.2.2⟫_ℝ + ⟪v.2.1, c⟫_ℝ,
          ⟪a, v.2.2⟫_ℝ + ⟪v.1, c⟫_ℝ,
          ⟪a, v.2.1⟫_ℝ + ⟪v.1, b⟫_ℝ,
          scalarThreeForm v.1 b c + scalarThreeForm a v.2.1 c + scalarThreeForm a b v.2.2,
          (assocNorm a b c)⁻¹ *
            ⟪associatorImag a b c,
              associatorImag v.1 b c + associatorImag a v.2.1 c + associatorImag a b v.2.2⟫_ℝ]
      map_add' := fun v w ↦ by
        ext i
        fin_cases i <;>
          simp [inner_add_left, inner_add_right, scalarThreeForm_add_left,
            scalarThreeForm_add_middle, scalarThreeForm_add_right,
            associatorImag_add_left, associatorImag_add_middle, associatorImag_add_right] <;>
          ring
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;>
          simp [real_inner_smul_left, real_inner_smul_right, scalarThreeForm_smul_left,
            scalarThreeForm_smul_middle, scalarThreeForm_smul_right,
            associatorImag_smul_left, associatorImag_smul_middle, associatorImag_smul_right,
            inner_add_right] <;>
          ring }

/-- Definitional unfolding of `Octonion.TwistAngle.octInvariantFDeriv`. -/
theorem octInvariantFDeriv_def (a b c : imaginary ℝ) :
    ⇑(octInvariantFDeriv a b c) = fun v : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦
      ![⟪b, v.2.2⟫_ℝ + ⟪v.2.1, c⟫_ℝ,
        ⟪a, v.2.2⟫_ℝ + ⟪v.1, c⟫_ℝ,
        ⟪a, v.2.1⟫_ℝ + ⟪v.1, b⟫_ℝ,
        scalarThreeForm v.1 b c + scalarThreeForm a v.2.1 c + scalarThreeForm a b v.2.2,
        (assocNorm a b c)⁻¹ *
          ⟪associatorImag a b c,
            associatorImag v.1 b c + associatorImag a v.2.1 c + associatorImag a b v.2.2⟫_ℝ] := by
  rfl

@[simp, grind =]
theorem octInvariantFDeriv_apply (a b c : imaginary ℝ)
    (v : imaginary ℝ × imaginary ℝ × imaginary ℝ) :
    octInvariantFDeriv a b c v =
      ![⟪b, v.2.2⟫_ℝ + ⟪v.2.1, c⟫_ℝ,
        ⟪a, v.2.2⟫_ℝ + ⟪v.1, c⟫_ℝ,
        ⟪a, v.2.1⟫_ℝ + ⟪v.1, b⟫_ℝ,
        scalarThreeForm v.1 b c + scalarThreeForm a v.2.1 c + scalarThreeForm a b v.2.2,
        (assocNorm a b c)⁻¹ *
          ⟪associatorImag a b c,
            associatorImag v.1 b c + associatorImag a v.2.1 c + associatorImag a b v.2.2⟫_ℝ] := by
  rfl

/-- Tangent space
$T_{(a, b, c)}(S^6)^3 = \{(da, db, dc) \mid a \perp da,\; b \perp db,\; c \perp dc\}$
to the triple product of unit $6$-spheres. -/
def tripleTangentSpace (a b c : imaginary ℝ) :
    Submodule ℝ (imaginary ℝ × imaginary ℝ × imaginary ℝ) where
  carrier := {v | ⟪a, v.1⟫_ℝ = 0 ∧ ⟪b, v.2.1⟫_ℝ = 0 ∧ ⟪c, v.2.2⟫_ℝ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    exact ⟨by rw [Prod.fst_add, inner_add_right, hu.1, hv.1, add_zero],
      by rw [Prod.snd_add, Prod.fst_add, inner_add_right, hu.2.1, hv.2.1, add_zero],
      by rw [Prod.snd_add, Prod.snd_add, inner_add_right, hu.2.2, hv.2.2, add_zero]⟩
  smul_mem' := by
    intro r v hv
    exact ⟨by rw [Prod.smul_fst, real_inner_smul_right, hv.1, mul_zero],
      by rw [Prod.smul_snd, Prod.smul_fst, real_inner_smul_right, hv.2.1, mul_zero],
      by rw [Prod.smul_snd, Prod.smul_snd, real_inner_smul_right, hv.2.2, mul_zero]⟩

/-- Definitional unfolding of `Octonion.TwistAngle.tripleTangentSpace`. -/
theorem tripleTangentSpace_def (a b c : imaginary ℝ) :
    (tripleTangentSpace a b c : Set (imaginary ℝ × imaginary ℝ × imaginary ℝ)) =
      {v | ⟪a, v.1⟫_ℝ = 0 ∧ ⟪b, v.2.1⟫_ℝ = 0 ∧ ⟪c, v.2.2⟫_ℝ = 0} := by
  rfl

@[simp, grind =]
theorem mem_tripleTangentSpace_iff (a b c : imaginary ℝ)
    (v : imaginary ℝ × imaginary ℝ × imaginary ℝ) :
    v ∈ tripleTangentSpace a b c ↔ ⟪a, v.1⟫_ℝ = 0 ∧ ⟪b, v.2.1⟫_ℝ = 0 ∧ ⟪c, v.2.2⟫_ℝ = 0 := by
  exact Iff.rfl

private noncomputable def dImaginaryCross (a b : imaginary ℝ) :
    (imaginary ℝ × imaginary ℝ × imaginary ℝ) →L[ℝ] imaginary ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ imaginaryCross v.1 b + imaginaryCross a v.2.1
      map_add' := fun v w ↦ by simp [imaginaryCross_add_left, imaginaryCross_add_right]; abel
      map_smul' := fun r v ↦ by
        dsimp only [RingHom.id_apply]
        simp only [Prod.smul_fst, Prod.smul_snd, imaginaryCross_smul_left,
          imaginaryCross_smul_right, smul_add] }

private noncomputable def dAssociatorImag (a b c : imaginary ℝ) :
    (imaginary ℝ × imaginary ℝ × imaginary ℝ) →L[ℝ] imaginary ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        associatorImag v.1 b c + associatorImag a v.2.1 c + associatorImag a b v.2.2
      map_add' := fun v w ↦ by
        simp [associatorImag_add_left, associatorImag_add_middle, associatorImag_add_right]; abel
      map_smul' := fun r v ↦ by
        dsimp only [RingHom.id_apply]
        simp only [Prod.smul_fst, Prod.smul_snd, associatorImag_smul_left,
          associatorImag_smul_middle, associatorImag_smul_right, smul_add] }

private lemma hasFDerivAt_proj1 (a b c : imaginary ℝ) :
    HasFDerivAt (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦ p.1)
      (ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ)) (a, b, c) :=
  (ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ)).hasFDerivAt

private lemma hasFDerivAt_proj2 (a b c : imaginary ℝ) :
    HasFDerivAt (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ)).comp
        (ContinuousLinearMap.snd ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))) (a, b, c) :=
  ((ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ)).comp
    (ContinuousLinearMap.snd ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))).hasFDerivAt

private lemma hasFDerivAt_proj3 (a b c : imaginary ℝ) :
    HasFDerivAt (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ (imaginary ℝ) (imaginary ℝ)).comp
        (ContinuousLinearMap.snd ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))) (a, b, c) :=
  ((ContinuousLinearMap.snd ℝ (imaginary ℝ) (imaginary ℝ)).comp
    (ContinuousLinearMap.snd ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))).hasFDerivAt

private lemma hasFDerivAt_imaginaryCross (a b c : imaginary ℝ) :
    HasFDerivAt (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦ imaginaryCross p.1 p.2.1)
      (dImaginaryCross a b) (a, b, c) := by
  have h1 : HasFDerivAt
      (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦ imaginaryCrossCLM p.1)
      (imaginaryCrossCLM.comp
        (ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))) (a, b, c) :=
    (imaginaryCrossCLM.comp
      (ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))).hasFDerivAt
  have h := h1.clm_apply (hasFDerivAt_proj2 a b c)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    imaginaryCrossCLM_apply]
  change imaginaryCross a v.2.1 + imaginaryCross v.1 b =
    imaginaryCross v.1 b + imaginaryCross a v.2.1
  rw [add_comm]

private lemma hasFDerivAt_associatorImag (a b c : imaginary ℝ) :
    HasFDerivAt (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦ associatorImag p.1 p.2.1 p.2.2)
      (dAssociatorImag a b c) (a, b, c) := by
  have h1 : HasFDerivAt
      (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦ associatorImagCLM p.1)
      (associatorImagCLM.comp
        (ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))) (a, b, c) :=
    (associatorImagCLM.comp
      (ContinuousLinearMap.fst ℝ (imaginary ℝ) (imaginary ℝ × imaginary ℝ))).hasFDerivAt
  have h12 := h1.clm_apply (hasFDerivAt_proj2 a b c)
  have h123 := h12.clm_apply (hasFDerivAt_proj3 a b c)
  have hfn : (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦
      associatorImagCLM p.1 p.2.1 p.2.2) = fun p ↦ associatorImag p.1 p.2.1 p.2.2 :=
    funext fun p ↦ associatorImagCLM_apply p.1 p.2.1 p.2.2
  rw [hfn] at h123
  refine h123.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    associatorImagCLM_apply]
  change associatorImag a b v.2.2 + (associatorImag a v.2.1 c + associatorImag v.1 b c) =
    associatorImag v.1 b c + associatorImag a v.2.1 c + associatorImag a b v.2.2
  abel

/-- **Fréchet differentiability of `octInvariantMap`**: away from associative triples
($[a, b, c] \ne 0$), `octInvariantMap` is Fréchet differentiable at $(a, b, c)$ with derivative
`octInvariantFDeriv a b c`. -/
theorem hasFDerivAt_octInvariantMap {a b c : imaginary ℝ} (h : associatorImag a b c ≠ 0) :
    HasFDerivAt octInvariantMap (octInvariantFDeriv a b c) (a, b, c) := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hp1 := hasFDerivAt_proj1 a b c
  have hp2 := hasFDerivAt_proj2 a b c
  have hp3 := hasFDerivAt_proj3 a b c
  fin_cases i
  · exact (hp2.inner ℝ hp3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  · exact (hp1.inner ℝ hp3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  · exact (hp1.inner ℝ hp2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  · have h4 := (hasFDerivAt_imaginaryCross a b c).inner ℝ hp3
    have h4fn : (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦
        ⟪imaginaryCross p.1 p.2.1, p.2.2⟫_ℝ) = fun p ↦ scalarThreeForm p.1 p.2.1 p.2.2 :=
      funext fun p ↦ (scalarThreeForm_def _ _ _).symm
    rw [h4fn] at h4
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    change ⟪imaginaryCross a b, v.2.2⟫_ℝ + ⟪imaginaryCross v.1 b + imaginaryCross a v.2.1, c⟫_ℝ =
      scalarThreeForm v.1 b c + scalarThreeForm a v.2.1 c + scalarThreeForm a b v.2.2
    simp only [scalarThreeForm_def, inner_add_left]; ring
  · have ha := hasFDerivAt_associatorImag a b c
    have hnorm_sq := ha.norm_sq
    have hne : ‖associatorImag a b c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
    have hsqrt := hnorm_sq.sqrt hne
    have h5 : (fun p : imaginary ℝ × imaginary ℝ × imaginary ℝ ↦
        √(‖associatorImag p.1 p.2.1 p.2.2‖ ^ 2)) = fun p ↦ assocNorm p.1 p.2.1 p.2.2 := by
      ext p; rw [Real.sqrt_sq (norm_nonneg _), assocNorm_def]
    rw [h5] at hsqrt
    refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg _),
      nsmul_eq_mul, Nat.cast_ofNat]
    change (1 / (2 * ‖associatorImag a b c‖)) *
        (2 * ⟪associatorImag a b c, dAssociatorImag a b c v⟫_ℝ) =
      (assocNorm a b c)⁻¹ * ⟪associatorImag a b c, dAssociatorImag a b c v⟫_ℝ
    rw [assocNorm_def]; field_simp [norm_ne_zero_iff.mpr h]

private lemma hasDerivAt_linear_pt (x y : imaginary ℝ) :
    HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
  have h := HasDerivAt.add (hasDerivAt_const (0 : ℝ) x) ((hasDerivAt_id (0 : ℝ)).smul_const y)
  rw [one_smul, zero_add] at h
  exact h

private lemma octInvariantFDeriv_linear_relation {a b c : imaginary ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : associatorImag a b c ≠ 0)
    {v : imaginary ℝ × imaginary ℝ × imaginary ℝ} (hv : v ∈ tripleTangentSpace a b c) :
    let y := octInvariantFDeriv a b c v
    (2 * ⟪b, c⟫_ℝ - 2 * ⟪a, c⟫_ℝ * ⟪a, b⟫_ℝ) * y 0 +
      (2 * ⟪a, c⟫_ℝ - 2 * ⟪b, c⟫_ℝ * ⟪a, b⟫_ℝ) * y 1 +
      (2 * ⟪a, b⟫_ℝ - 2 * ⟪b, c⟫_ℝ * ⟪a, c⟫_ℝ) * y 2 +
      2 * scalarThreeForm a b c * y 3 + (1 / 2 : ℝ) * assocNorm a b c * y 4 = 0 := by
  let γ : ℝ → imaginary ℝ × imaginary ℝ × imaginary ℝ :=
    fun t ↦ (a + t • v.1, b + t • v.2.1, c + t • v.2.2)
  have hγ : HasDerivAt γ v 0 :=
    (hasDerivAt_linear_pt a v.1).prodMk
      ((hasDerivAt_linear_pt b v.2.1).prodMk (hasDerivAt_linear_pt c v.2.2))
  have hγ0 : γ 0 = (a, b, c) := by simp [γ]
  have hF : HasFDerivAt octInvariantMap (octInvariantFDeriv a b c) (γ 0) := by
    rw [hγ0]; exact hasFDerivAt_octInvariantMap h
  have hmap : HasDerivAt (fun t ↦ octInvariantMap (γ t)) (octInvariantFDeriv a b c v) 0 :=
    hF.comp_hasDerivAt 0 hγ
  have hcomp : ∀ i : Fin 5,
      HasDerivAt (fun t ↦ octInvariantMap (γ t) i) (octInvariantFDeriv a b c v i) 0 := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      0 hmap
  have hna : HasDerivAt (fun t ↦ ‖(γ t).1‖ ^ 2) 0 0 := by
    have h1 := (hasDerivAt_linear_pt a v.1).norm_sq
    simp only [zero_smul, add_zero, hv.1, mul_zero] at h1; exact h1
  have hnb : HasDerivAt (fun t ↦ ‖(γ t).2.1‖ ^ 2) 0 0 := by
    have h2 := (hasDerivAt_linear_pt b v.2.1).norm_sq
    simp only [zero_smul, add_zero, hv.2.1, mul_zero] at h2; exact h2
  have hnc : HasDerivAt (fun t ↦ ‖(γ t).2.2‖ ^ 2) 0 0 := by
    have h3 := (hasDerivAt_linear_pt c v.2.2).norm_sq
    simp only [zero_smul, add_zero, hv.2.2, mul_zero] at h3; exact h3
  have hi0 := hcomp 0; have hi1 := hcomp 1; have hi2 := hcomp 2
  have hi3 := hcomp 3; have hi4 := hcomp 4
  simp only [octInvariantMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hi0 hi1 hi2 hi3 hi4
  have hlhs : HasDerivAt
      (fun t ↦ scalarThreeForm (γ t).1 (γ t).2.1 (γ t).2.2 ^ 2 +
        (1 / 4 : ℝ) * assocNorm (γ t).1 (γ t).2.1 (γ t).2.2 ^ 2)
      (2 * scalarThreeForm a b c * octInvariantFDeriv a b c v 3 +
        (1 / 2 : ℝ) * assocNorm a b c * octInvariantFDeriv a b c v 4) 0 := by
    have hA := HasDerivAt.pow hi3 2
    have hB := HasDerivAt.const_mul (1 / 4 : ℝ) (HasDerivAt.pow hi4 2)
    refine (HasDerivAt.add hA hB).congr_deriv ?_
    simp only [γ, zero_smul, add_zero]; ring
  have hrhs : HasDerivAt (fun t ↦ gramDet₃ (γ t).1 (γ t).2.1 (γ t).2.2)
      (-(2 * ⟪b, c⟫_ℝ - 2 * ⟪a, c⟫_ℝ * ⟪a, b⟫_ℝ) * octInvariantFDeriv a b c v 0 -
        (2 * ⟪a, c⟫_ℝ - 2 * ⟪b, c⟫_ℝ * ⟪a, b⟫_ℝ) * octInvariantFDeriv a b c v 1 -
        (2 * ⟪a, b⟫_ℝ - 2 * ⟪b, c⟫_ℝ * ⟪a, c⟫_ℝ) * octInvariantFDeriv a b c v 2) 0 := by
    have hfun : (fun t ↦ gramDet₃ (γ t).1 (γ t).2.1 (γ t).2.2) = fun t ↦
        ‖(γ t).1‖ ^ 2 * ‖(γ t).2.1‖ ^ 2 * ‖(γ t).2.2‖ ^ 2
          - ‖(γ t).1‖ ^ 2 * ⟪(γ t).2.1, (γ t).2.2⟫_ℝ ^ 2
          - ‖(γ t).2.1‖ ^ 2 * ⟪(γ t).1, (γ t).2.2⟫_ℝ ^ 2
          - ‖(γ t).2.2‖ ^ 2 * ⟪(γ t).1, (γ t).2.1⟫_ℝ ^ 2
          + 2 * ⟪(γ t).2.1, (γ t).2.2⟫_ℝ * ⟪(γ t).1, (γ t).2.2⟫_ℝ *
              ⟪(γ t).1, (γ t).2.1⟫_ℝ := by
      ext t; exact gramDet₃_eq _ _ _
    rw [hfun]
    have hterm1 := HasDerivAt.mul (HasDerivAt.mul hna hnb) hnc
    have hterm2 := HasDerivAt.mul hna (HasDerivAt.pow hi0 2)
    have hterm3 := HasDerivAt.mul hnb (HasDerivAt.pow hi1 2)
    have hterm4 := HasDerivAt.mul hnc (HasDerivAt.pow hi2 2)
    have hterm5 := HasDerivAt.mul (HasDerivAt.mul (HasDerivAt.const_mul 2 hi0) hi1) hi2
    refine (HasDerivAt.add (HasDerivAt.sub (HasDerivAt.sub (HasDerivAt.sub
      hterm1 hterm2) hterm3) hterm4) hterm5).congr_deriv ?_
    simp only [γ, zero_smul, add_zero, ha, hb, hc, Pi.mul_apply]; ring
  have heq_fn : (fun t ↦ scalarThreeForm (γ t).1 (γ t).2.1 (γ t).2.2 ^ 2 +
      (1 / 4 : ℝ) * assocNorm (γ t).1 (γ t).2.1 (γ t).2.2 ^ 2) =
      fun t ↦ gramDet₃ (γ t).1 (γ t).2.1 (γ t).2.2 := by
    ext t; exact octPythagorean_general _ _ _
  rw [heq_fn] at hlhs
  linarith [hlhs.unique hrhs]

/-- **Jacobian rank $4$**: at any non-associative unit triple $(a, b, c) \in (S^6)^3$ with
$[a, b, c] \ne 0$, the differential of `octInvariantMap` restricted to `tripleTangentSpace a b c`
has rank $4$. -/
theorem finrank_range_octInvariantFDerivOnTangent_eq_four {a b c : imaginary ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : associatorImag a b c ≠ 0) :
    Module.finrank ℝ
      (LinearMap.range
        ((octInvariantFDeriv a b c).toLinearMap.domRestrict (tripleTangentSpace a b c))) = 4 := by
  let L : tripleTangentSpace a b c →ₗ[ℝ] (Fin 5 → ℝ) :=
    (octInvariantFDeriv a b c).toLinearMap.domRestrict (tripleTangentSpace a b c)
  let Λ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦
        (2 * ⟪b, c⟫_ℝ - 2 * ⟪a, c⟫_ℝ * ⟪a, b⟫_ℝ) * y 0 +
        (2 * ⟪a, c⟫_ℝ - 2 * ⟪b, c⟫_ℝ * ⟪a, b⟫_ℝ) * y 1 +
        (2 * ⟪a, b⟫_ℝ - 2 * ⟪b, c⟫_ℝ * ⟪a, c⟫_ℝ) * y 2 +
        2 * scalarThreeForm a b c * y 3 + (1 / 2 : ℝ) * assocNorm a b c * y 4
      map_add' := fun y z ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle_ker : LinearMap.range L ≤ LinearMap.ker Λ := by
    rintro y ⟨⟨v, hv⟩, rfl⟩; exact octInvariantFDeriv_linear_relation ha hb hc h hv
  have hΛ_surj : LinearMap.range Λ = ⊤ := by
    rw [Submodule.eq_top_iff']; intro r
    have hI5 : (1 / 2 : ℝ) * assocNorm a b c ≠ 0 := by
      have : assocNorm a b c ≠ 0 := by rw [assocNorm_def]; exact norm_ne_zero_iff.mpr h
      positivity
    refine ⟨Pi.single 4 (((1 / 2 : ℝ) * assocNorm a b c)⁻¹ * r), ?_⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.reduceEq, ite_false,
      mul_zero, add_zero, zero_add, ite_true]
    exact _root_.mul_inv_cancel_left₀ hI5 r
  have hker_dim : Module.finrank ℝ (LinearMap.ker Λ) = 4 := by
    have hdim := LinearMap.finrank_range_add_finrank_ker Λ
    rw [hΛ_surj, finrank_top, finrank_self, Module.finrank_fin_fun] at hdim; omega
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ 4 :=
    (Submodule.finrank_mono hle_ker).trans_eq hker_dim
  let π : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun y i ↦ y i.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let πE : (Fin 5 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y i.castSucc)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ_surj : LinearMap.range (π.comp L) = ⊤ := by
    have he_surj : LinearMap.range (πE.comp L) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro w hw
      have hdot : ∀ v (hv : v ∈ tripleTangentSpace a b c),
          w 0 * (L ⟨v, hv⟩ 0) + w 1 * (L ⟨v, hv⟩ 1) +
            w 2 * (L ⟨v, hv⟩ 2) + w 3 * (L ⟨v, hv⟩ 3) = 0 := by
        intro v hv
        have hmem : (πE.comp L) ⟨v, hv⟩ ∈ LinearMap.range (πE.comp L) := ⟨⟨v, hv⟩, rfl⟩
        have hinn := Submodule.inner_left_of_mem_orthogonal hmem hw
        have hmem_eq : ∀ i : Fin 4, ((πE.comp L) ⟨v, hv⟩).ofLp i = L ⟨v, hv⟩ i.castSucc :=
          fun _ ↦ rfl
        have hcs : Fin.castSucc (0 : Fin 4) = 0 ∧ Fin.castSucc (1 : Fin 4) = 1 ∧
            Fin.castSucc (2 : Fin 4) = 2 ∧ Fin.castSucc (3 : Fin 4) = 3 := ⟨rfl, rfl, rfl, rfl⟩
        rw [PiLp.inner_apply, Fin.sum_univ_four] at hinn
        simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, hmem_eq,
          hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2] at hinn
        linarith
      have hcross : imaginaryCross a b ≠ 0 := fun h0 ↦
        h (associatorImag_eq_zero_of_imaginaryCross_eq_zero h0)
      have hcross_norm : ‖imaginaryCross a b‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hcross)
      let uw : imaginary ℝ := w 0 • b + w 1 • a + w 3 • imaginaryCross a b
      have huw_perp : ∀ dc : imaginary ℝ, ⟪c, dc⟫_ℝ = 0 → ⟪uw, dc⟫_ℝ = 0 := by
        intro dc hdc
        have hv : (0, 0, dc) ∈ tripleTangentSpace a b c := by simp [hdc]
        have hd := hdot (0, 0, dc) hv
        have h0 : L ⟨(0, 0, dc), hv⟩ 0 = ⟪b, dc⟫_ℝ := by simp [L]
        have h1 : L ⟨(0, 0, dc), hv⟩ 1 = ⟪a, dc⟫_ℝ := by simp [L]
        have h2 : L ⟨(0, 0, dc), hv⟩ 2 = 0 := by simp [L]
        have h3 : L ⟨(0, 0, dc), hv⟩ 3 = ⟪imaginaryCross a b, dc⟫_ℝ := by
          simp [L, scalarThreeForm_def]
        rw [h0, h1, h2, h3] at hd
        simp only [uw, inner_add_left, real_inner_smul_left]; linarith
      let dc₀ : imaginary ℝ := uw - ⟪uw, c⟫_ℝ • c
      have hdc₀ : ⟪c, dc₀⟫_ℝ = 0 := by
        dsimp only [dc₀]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc, one_pow,
          mul_one, real_inner_comm uw c, sub_self]
      have hnorm_dc₀ : ‖dc₀‖ ^ 2 = 0 := by
        have h0 := huw_perp dc₀ hdc₀
        have h1 : ⟪uw, dc₀⟫_ℝ = ⟪dc₀, dc₀⟫_ℝ + ⟪uw, c⟫_ℝ * ⟪c, dc₀⟫_ℝ := by
          have hsplit : uw = dc₀ + ⟪uw, c⟫_ℝ • c := by simp [dc₀]
          conv_lhs => rw [hsplit, inner_add_left, real_inner_smul_left]
        rw [h0, hdc₀, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h1
        exact h1.symm
      have huw_eq_c : uw = ⟪uw, c⟫_ℝ • c :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_dc₀))
      have huw_mem : uw ∈ quatSubalgebraImag a b :=
        add_mem (add_mem (Submodule.smul_mem _ _ (right_mem_quatSubalgebraImag _ _))
          (Submodule.smul_mem _ _ (left_mem_quatSubalgebraImag _ _)))
          (Submodule.smul_mem _ _ (imaginaryCross_mem_quatSubalgebraImag _ _))
      have hc_coeff : ⟪uw, c⟫_ℝ = 0 := by
        by_contra hne
        have hc_mem : c ∈ quatSubalgebraImag a b := by
          have hc_eq : c = (⟪uw, c⟫_ℝ)⁻¹ • uw := by nth_rw 2 [huw_eq_c]; rw [inv_smul_smul₀ hne]
          rw [hc_eq]; exact Submodule.smul_mem _ _ huw_mem
        exact h (associatorImag_eq_zero_of_mem_quatSubalgebraImag hc_mem)
      have huw_zero : uw = 0 := by rw [huw_eq_c, hc_coeff, zero_smul]
      have hw3 : w 3 = 0 := by
        have hinn := congrArg (fun z ↦ ⟪z, imaginaryCross a b⟫_ℝ) huw_zero
        simp only [uw, inner_add_left, real_inner_smul_left, inner_zero_left] at hinn
        rw [inner_self_imaginaryCross_right, inner_self_imaginaryCross_left,
          real_inner_self_eq_norm_sq, mul_zero, mul_zero, add_zero, zero_add] at hinn
        exact (mul_eq_zero.mp hinn).resolve_right hcross_norm
      have hw01 : w 0 • b + w 1 • a = 0 := by simpa [uw, hw3] using huw_zero
      have hw0 : w 0 = 0 := by
        have hcr := congrArg (fun z ↦ imaginaryCross a z) hw01
        simp only [imaginaryCross_add_right, imaginaryCross_smul_right, imaginaryCross_self,
          smul_zero, add_zero, imaginaryCross_zero_right] at hcr
        exact (smul_eq_zero.mp hcr).resolve_right hcross
      have hw1 : w 1 = 0 := by
        have hcr := congrArg (fun z ↦ imaginaryCross z b) hw01
        simp only [imaginaryCross_add_left, imaginaryCross_smul_left, imaginaryCross_self,
          smul_zero, zero_add, imaginaryCross_zero_left] at hcr
        exact (smul_eq_zero.mp hcr).resolve_right hcross
      have hw2 : w 2 = 0 := by
        let db : imaginary ℝ := a - ⟪a, b⟫_ℝ • b
        have hdb : ⟪b, db⟫_ℝ = 0 := by
          dsimp only [db]
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow,
            mul_one, real_inner_comm a b, sub_self]
        have hv : (0, db, 0) ∈ tripleTangentSpace a b c := by simp [hdb]
        have hd := hdot (0, db, 0) hv
        have h2 : L ⟨(0, db, 0), hv⟩ 2 = 1 - ⟪a, b⟫_ℝ ^ 2 := by
          simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
            octInvariantFDeriv_apply, Matrix.cons_val, inner_zero_left, inner_zero_right, zero_add]
          dsimp only [db]
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]; ring
        have hcross_sq : 1 - ⟪a, b⟫_ℝ ^ 2 = ‖imaginaryCross a b‖ ^ 2 := by
          rw [norm_imaginaryCross_sq, ha, hb]; ring
        rw [hw0, hw1, hw3, h2, hcross_sq] at hd
        exact (mul_eq_zero.mp (by linarith)).resolve_right hcross_norm
      ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]
    rw [Submodule.eq_top_iff']
    intro y
    have hy : WithLp.toLp 2 y ∈ LinearMap.range (πE.comp L) := by rw [he_surj]; trivial
    rcases hy with ⟨x, hx⟩
    exact ⟨x, funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i) hx⟩
  have hge : 4 ≤ Module.finrank ℝ (LinearMap.range L) := by
    have hmap : LinearMap.range (π.comp L) = (LinearMap.range L).map π := LinearMap.range_comp L π
    rw [hπ_surj] at hmap
    have h4 : Module.finrank ℝ ((LinearMap.range L).map π) = 4 := by
      rw [← hmap, finrank_top, Module.finrank_fin_fun]
    rw [← h4]
    exact Submodule.finrank_map_le π (LinearMap.range L)
  exact le_antisymm hle hge

end InvariantMapRank

/-! ### 4. Concrete Cayley and associative triple witnesses -/

section Witnesses

/-- Standard imaginary quaternion unit $\mathbf{i} = \langle\langle 0, 1, 0, 0\rangle, 0\rangle$
as an element of `TauCeti.CayleyDickson.imaginary ℝ`. -/
def stdImI : imaginary ℝ := ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, mem_imaginary_iff_re.mpr rfl⟩

/-- Standard imaginary quaternion unit $\mathbf{j} = \langle\langle 0, 0, 1, 0\rangle, 0\rangle$
as an element of `TauCeti.CayleyDickson.imaginary ℝ`. -/
def stdImJ : imaginary ℝ := ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, mem_imaginary_iff_re.mpr rfl⟩

/-- Standard Cayley--Dickson doubling unit $\ell = \langle 0, 1\rangle$ as an element of
`TauCeti.CayleyDickson.imaginary ℝ`. -/
def stdDoublingUnit : imaginary ℝ := ⟨⟨0, 1⟩, mem_imaginary_iff_re.mpr rfl⟩

@[simp] theorem coe_stdImI : (stdImI : DivisionOctonionReal) = ⟨⟨0, 1, 0, 0⟩, 0⟩ := by rfl

@[simp] theorem coe_stdImJ : (stdImJ : DivisionOctonionReal) = ⟨⟨0, 0, 1, 0⟩, 0⟩ := by rfl

@[simp] theorem coe_stdDoublingUnit : (stdDoublingUnit : DivisionOctonionReal) = ⟨0, 1⟩ := by rfl

private lemma norm_eq_one_of_sq_sum_eq_one {x : imaginary ℝ}
    (h : ‖(x : DivisionOctonionReal)‖ ^ 2 = 1 ^ 2) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [← Submodule.norm_coe])

/-- Concrete witness: the orthogonal Cayley triple $(\mathbf{i}, \mathbf{j}, \ell)$ has
$I_4 = 0$, $I_5 = 2$, $\mathrm{gramDet}_3 = 1$, $\psi = \pi / 2$, and nonvanishing associator. -/
theorem stdCayleyTriple_invariants :
    ‖stdImI‖ = 1 ∧ ‖stdImJ‖ = 1 ∧ ‖stdDoublingUnit‖ = 1 ∧
    ⟪stdImI, stdImJ⟫_ℝ = 0 ∧ ⟪stdImI, stdDoublingUnit⟫_ℝ = 0 ∧
    ⟪stdImJ, stdDoublingUnit⟫_ℝ = 0 ∧
    scalarThreeForm stdImI stdImJ stdDoublingUnit = 0 ∧
    assocNorm stdImI stdImJ stdDoublingUnit = 2 ∧
    gramDet₃ stdImI stdImJ stdDoublingUnit = 1 ∧
    twistAngle stdImI stdImJ stdDoublingUnit = Real.pi / 2 ∧
    associatorImag stdImI stdImJ stdDoublingUnit ≠ 0 := by
  have hi : ‖stdImI‖ = 1 :=
    norm_eq_one_of_sq_sum_eq_one (by rw [norm_sq_eq_sum]; norm_num [coe_stdImI])
  have hj : ‖stdImJ‖ = 1 :=
    norm_eq_one_of_sq_sum_eq_one (by rw [norm_sq_eq_sum]; norm_num [coe_stdImJ])
  have hl : ‖stdDoublingUnit‖ = 1 :=
    norm_eq_one_of_sq_sum_eq_one (by rw [norm_sq_eq_sum]; norm_num [coe_stdDoublingUnit])
  have hij : ⟪stdImI, stdImJ⟫_ℝ = 0 := by
    rw [Submodule.coe_inner, inner_def, Quaternion.inner_def, Quaternion.inner_def]
    norm_num [coe_stdImI, coe_stdImJ]
  have hil : ⟪stdImI, stdDoublingUnit⟫_ℝ = 0 := by
    rw [Submodule.coe_inner, inner_def, Quaternion.inner_def, Quaternion.inner_def]
    norm_num [coe_stdImI, coe_stdDoublingUnit]
  have hjl : ⟪stdImJ, stdDoublingUnit⟫_ℝ = 0 := by
    rw [Submodule.coe_inner, inner_def, Quaternion.inner_def, Quaternion.inner_def]
    norm_num [coe_stdImJ, coe_stdDoublingUnit]
  have hI4 : scalarThreeForm stdImI stdImJ stdDoublingUnit = 0 := by
    rw [scalarThreeForm_def, Submodule.coe_inner, coe_imaginaryCross, cross_apply, invOf_eq_inv,
      inner_def, Quaternion.inner_def, Quaternion.inner_def]
    norm_num [coe_stdImI, coe_stdImJ, coe_stdDoublingUnit]
  have hassoc : associatorImag stdImI stdImJ stdDoublingUnit =
      ⟨⟨0, ⟨0, 0, 0, 2⟩⟩, mem_imaginary_iff_re.mpr rfl⟩ := by
    ext1; rw [coe_associatorImag, associator_apply]
    ext <;> simp [coe_stdImI, coe_stdImJ, coe_stdDoublingUnit]; norm_num
  have hI5 : assocNorm stdImI stdImJ stdDoublingUnit = 2 := by
    rw [assocNorm_def, hassoc, ← Submodule.norm_coe,
      ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_sum]; norm_num
  have hg : gramDet₃ stdImI stdImJ stdDoublingUnit = 1 := by
    rw [gramDet₃_eq_of_unit hi hj hl, hij, hil, hjl]; norm_num
  have hpsi : twistAngle stdImI stdImJ stdDoublingUnit = Real.pi / 2 := by
    rw [twistAngle_of_pos (by rw [hg]; norm_num), hI4, zero_div, Real.arccos_zero]
  have hne : associatorImag stdImI stdImJ stdDoublingUnit ≠ 0 := fun h0 ↦ by
    have hz : assocNorm stdImI stdImJ stdDoublingUnit = 0 := by rw [assocNorm_def, h0, norm_zero]
    linarith
  exact ⟨hi, hj, hl, hij, hil, hjl, hI4, hI5, hg, hpsi, hne⟩

/-- Concrete witness: the associative quaternion triple
$(\mathbf{i}, \mathbf{j}, \mathbf{i} \times \mathbf{j})$ has $I_4 = 1$, $I_5 = 0$,
$\mathrm{gramDet}_3 = 1$, and $\psi = 0$. -/
theorem stdAssociativeTriple_invariants :
    ‖imaginaryCross stdImI stdImJ‖ = 1 ∧
    scalarThreeForm stdImI stdImJ (imaginaryCross stdImI stdImJ) = 1 ∧
    assocNorm stdImI stdImJ (imaginaryCross stdImI stdImJ) = 0 ∧
    gramDet₃ stdImI stdImJ (imaginaryCross stdImI stdImJ) = 1 ∧
    twistAngle stdImI stdImJ (imaginaryCross stdImI stdImJ) = 0 := by
  obtain ⟨hi, hj, _, hij, _, _, _, _, _, _, _⟩ := stdCayleyTriple_invariants
  have hcross_norm : ‖imaginaryCross stdImI stdImJ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_imaginaryCross_sq, hi, hj, hij]; norm_num
  have hI4 : scalarThreeForm stdImI stdImJ (imaginaryCross stdImI stdImJ) = 1 := by
    rw [scalarThreeForm_def, real_inner_self_eq_norm_sq, hcross_norm, one_pow]
  have hI5 : assocNorm stdImI stdImJ (imaginaryCross stdImI stdImJ) = 0 := by
    rw [assocNorm_def, associatorImag_eq_zero_of_mem_quatSubalgebraImag
      (imaginaryCross_mem_quatSubalgebraImag _ _), norm_zero]
  have hg : gramDet₃ stdImI stdImJ (imaginaryCross stdImI stdImJ) = 1 := by
    rw [← octPythagorean_general, hI4, hI5]; norm_num
  have hpsi : twistAngle stdImI stdImJ (imaginaryCross stdImI stdImJ) = 0 := by
    rw [twistAngle_of_pos (by rw [hg]; norm_num), hg, Real.sqrt_one, hI4, div_one, Real.arccos_one]
  exact ⟨hcross_norm, hI4, hI5, hg, hpsi⟩

end Witnesses

end Octonion.TwistAngle
