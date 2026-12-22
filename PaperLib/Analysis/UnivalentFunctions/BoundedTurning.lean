module

public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe

/-!
# Chichra's Bounded Turning Class and Coefficient Relations

This module formalizes Chichra's (1977) bounded turning derivative class $\mathcal{R}_1$ on
`Metric.ball (0 : ℂ) 1` (`Complex.IsChichraBoundedTurning`), proves Chichra's theorem
$\mathcal{R}_1 \subseteq \mathcal{R} \subseteq \mathcal{S}$, establishes the exact Taylor
coefficient correspondences for $\mathcal{R}$ and $\mathcal{R}_1$ with the normalized
Carathéodory class $\mathcal{P}$, proves rotational invariance of both classes, and provides
positive and negative benchmark witnesses.

## Main declarations

- `Complex.IsChichraBoundedTurning`, `Complex.isChichraBoundedTurning_iff`: Chichra's class
  $\mathcal{R}_1 = \{f \in \mathcal{A} : \mathrm{Re}(f'(z) + z f''(z)) > 0 \text{ on } B(0, 1)\}$.
- `Complex.isChichraBoundedTurning_iff_isNormalizedCaratheodory`,
  `Complex.isChichraBoundedTurning_iff_isNoshiroWarschawski_mul_deriv`: Carathéodory and
  Noshiro–Warschawski characterizations of $\mathcal{R}_1$.
- `Complex.IsChichraBoundedTurning.isNoshiroWarschawski`,
  `Complex.IsChichraBoundedTurning.isSchlicht`: Chichra's inclusion theorem
  $\mathcal{R}_1 \subseteq \mathcal{R} \subseteq \mathcal{S}$.
- `Complex.taylorCoeffZero_succ_eq_deriv`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_succ_eq_deriv_add_mul`: Taylor coefficient
  identities $a_{n+1} = c_n / (n + 1)$ and $a_{n+1} = c_n / (n + 1)^2$.
- `Complex.IsNoshiroWarschawski.comp_conj_mul`, `Complex.IsChichraBoundedTurning.comp_conj_mul`:
  rotational invariance of $\mathcal{R}$ and $\mathcal{R}_1$ under $z \mapsto u^{-1} f(u z)$ for
  `‖u‖ = 1`.
- `Complex.isChichraBoundedTurning_id`, `Complex.not_isChichraBoundedTurning_koebeFun`:
  positive and negative benchmark witnesses.

## References

* Mohsan Raza, Nikola Tuneski, *The Third Hankel determinant for inverse coefficients of bounded
  turning functions*, arXiv:2506.16212 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Chichra's bounded turning derivative class $\mathcal{R}_1$ -/

section ChichraClass

/-- Chichra's (1977) bounded turning derivative class $\mathcal{R}_1$ on `Metric.ball (0 : ℂ) 1`:
normalized analytic functions `f ∈ IsNormalizedAnalytic` satisfying
`0 < (deriv f z + z * deriv (deriv f) z).re` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsChichraBoundedTurning (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z + z * deriv (deriv f) z).re

/-- Definitional characterization of `Complex.IsChichraBoundedTurning`. -/
@[simp, grind =]
theorem isChichraBoundedTurning_iff {f : ℂ → ℂ} :
    IsChichraBoundedTurning f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z + z * deriv (deriv f) z).re :=
  Iff.rfl

/-- Every function in `Complex.IsChichraBoundedTurning` belongs to `Complex.IsNormalizedAnalytic`.
-/
theorem IsChichraBoundedTurning.isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsChichraBoundedTurning f) : IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsChichraBoundedTurning` satisfies
`0 < (deriv f z + z * deriv (deriv f) z).re` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsChichraBoundedTurning.re_deriv_add_mul_pos {f : ℂ → ℂ}
    (hf : IsChichraBoundedTurning f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (deriv f z + z * deriv (deriv f) z).re := hf.2 z hz

/-- Membership in `Complex.IsChichraBoundedTurning` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsChichraBoundedTurning.congr {f₁ f₂ : ℂ → ℂ} (hf : IsChichraBoundedTurning f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsChichraBoundedTurning f₂ := by
  have hd1 : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hd2 : Set.EqOn (deriv (deriv f₁)) (deriv (deriv f₂)) (Metric.ball 0 1) :=
    fun _ hz ↦ (hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  exact ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ by
    rw [← hd1 hz, ← hd2 hz]; exact hf.re_deriv_add_mul_pos hz⟩

private lemma deriv_id_mul_deriv_eqOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (deriv (fun z ↦ z * deriv f z)) (fun z ↦ deriv f z + z * deriv (deriv f) z)
      (Metric.ball 0 1) := fun z hz ↦ by
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
  have hfd : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  simpa [one_mul] using ((hasDerivAt_id' z).fun_mul hfd).deriv

/-- Characterization of `Complex.IsChichraBoundedTurning` via the normalized Carathéodory class:
`f ∈ R₁` if and only if `IsNormalizedAnalytic f` and
`IsNormalizedCaratheodory (fun z ↦ deriv f z + z * deriv (deriv f) z)`. -/
theorem isChichraBoundedTurning_iff_isNormalizedCaratheodory {f : ℂ → ℂ} :
    IsChichraBoundedTurning f ↔
      IsNormalizedAnalytic f ∧
        IsNormalizedCaratheodory (fun z ↦ deriv f z + z * deriv (deriv f) z) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, ?_⟩, fun ⟨hfA, hcar⟩ ↦ ⟨hfA, fun z hz ↦ ?_⟩⟩
  · have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
      hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hf1.deriv isOpen_ball
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    exact ⟨⟨hf1.add (differentiableOn_id.mul hf2),
      fun z hz ↦ (hf.re_deriv_add_mul_pos hz).le⟩,
      by simp [hf.isNormalizedAnalytic.deriv_zero]⟩
  · exact hcar.re_pos hz

/-- Characterization of `Complex.IsChichraBoundedTurning` via the Noshiro–Warschawski class:
`f ∈ R₁` if and only if `IsNormalizedAnalytic f` and `z ↦ z * deriv f z` belongs to
`Complex.IsNoshiroWarschawski`. -/
theorem isChichraBoundedTurning_iff_isNoshiroWarschawski_mul_deriv {f : ℂ → ℂ} :
    IsChichraBoundedTurning f ↔
      IsNormalizedAnalytic f ∧ IsNoshiroWarschawski (fun z ↦ z * deriv f z) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, ?_⟩, fun ⟨hfA, hnw⟩ ↦ ⟨hfA, fun z hz ↦ ?_⟩⟩
  · have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
      hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have hgA : IsNormalizedAnalytic (fun z ↦ z * deriv f z) :=
      isNormalizedAnalytic_iff.mpr
        ⟨differentiableOn_id.mul hf1, by simp, by
          have h := (deriv_id_mul_deriv_eqOn hf.isNormalizedAnalytic.differentiableOn)
            (mem_ball_self one_pos)
          simpa [hf.isNormalizedAnalytic.deriv_zero] using h⟩
    rw [isNoshiroWarschawski_iff_deriv_re_pos]
    exact ⟨hgA, fun z hz ↦ by
      rw [deriv_id_mul_deriv_eqOn hf.isNormalizedAnalytic.differentiableOn hz]
      exact hf.re_deriv_add_mul_pos hz⟩
  · have hd := deriv_id_mul_deriv_eqOn hfA.differentiableOn hz
    dsimp only at hd
    rw [← hd]
    exact (isNoshiroWarschawski_iff_deriv_re_pos.mp hnw).2 z hz

/-- **Chichra's theorem (1977):** every function in `Complex.IsChichraBoundedTurning` belongs to
`Complex.IsNoshiroWarschawski` ($\mathcal{R}_1 \subseteq \mathcal{R}$). -/
theorem IsChichraBoundedTurning.isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : IsChichraBoundedTurning f) : IsNoshiroWarschawski f := by
  obtain ⟨hfA, hnw⟩ := isChichraBoundedTurning_iff_isNoshiroWarschawski_mul_deriv.mp hf
  have hp : IsNormalizedCaratheodory (dslope (fun z ↦ z * deriv f z) 0) :=
    hnw.isNormalizedCaratheodory_dslope
  have hd_eq : Set.EqOn (dslope (fun z ↦ z * deriv f z) 0) (deriv f) (Metric.ball 0 1) := by
    intro z _
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, (isNoshiroWarschawski_iff.mp hnw).1.deriv_zero, hfA.deriv_zero]
    · rw [dslope_of_ne _ hz0, slope_def_field, zero_mul, sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hz0]
  rw [isNoshiroWarschawski_iff_deriv_re_pos]
  exact ⟨hfA, fun z hz ↦ by rw [← hd_eq hz]; exact hp.re_pos hz⟩

/-- Every function in `Complex.IsChichraBoundedTurning` is univalent on `Metric.ball (0 : ℂ) 1`
and belongs to `Complex.IsSchlicht`. -/
theorem IsChichraBoundedTurning.isSchlicht {f : ℂ → ℂ} (hf : IsChichraBoundedTurning f) :
    IsSchlicht f :=
  hf.isNoshiroWarschawski.isSchlicht

end ChichraClass

/-! ### Taylor coefficient correspondences for $\mathcal{R}$ and $\mathcal{R}_1$ -/

section TaylorCoefficients

/-- For every `f : ℂ → ℂ` and `n : ℕ`, the `(n + 1)`-th Taylor coefficient of `f` at `0` equals
`taylorCoeffZero (deriv f) n / (n + 1)`. -/
theorem taylorCoeffZero_succ_eq_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero f (n + 1) = taylorCoeffZero (deriv f) n / ((n + 1 : ℕ) : ℂ) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, div_div, mul_comm ((n + 1 : ℕ) : ℂ) (n.factorial : ℂ)]

/-- For every `f ∈ IsNormalizedAnalytic` and `n : ℕ`, the `(n + 1)`-th Taylor coefficient of `f`
at `0` equals `taylorCoeffZero (fun z ↦ deriv f z + z * deriv (deriv f) z) n / (n + 1) ^ 2`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_succ_eq_deriv_add_mul {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero f (n + 1) =
      taylorCoeffZero (fun z ↦ deriv f z + z * deriv (deriv f) z) n / ((n + 1 : ℕ) : ℂ) ^ 2 := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := differentiableOn_id.mul hf1
  have hg_eq : taylorCoeffZero g (n + 1) = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
    have hsum_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1)) * z ^ (m + 1))
          (g z) := fun z hz ↦ by
      have hsum_d : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) * z ^ m)
          (deriv f z) :=
        (hasSum_taylorCoeffZero_mul_pow hf1 hz).congr_fun fun m ↦ by
          rw [taylorCoeffZero_succ_eq_deriv f m]
          field_simp [show ((m + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]
      exact (hsum_d.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring
    let a : ℕ → ℂ := fun k ↦ match k with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1)
    have hsum_a : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (g z) :=
      fun z hz ↦ (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by
        simpa [a] using hsum_g z hz)
    exact taylorCoeffZero_eq_of_hasSum_on_ball hsum_a (n + 1)
  have hderiv_g :
      taylorCoeffZero (deriv g) n =
        taylorCoeffZero (fun z ↦ deriv f z + z * deriv (deriv f) z) n := by
    have hev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv f z + z * deriv (deriv f) z :=
      (deriv_id_mul_deriv_eqOn hf.differentiableOn).eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq n]
  have hrec := taylorCoeffZero_succ_eq_deriv g n
  rw [hg_eq, hderiv_g] at hrec
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1] at hrec ⊢
  linear_combination hrec

end TaylorCoefficients

/-! ### Rotational invariance of $\mathcal{R}$ and $\mathcal{R}_1$ -/

section RotationalInvariance

/-- Rotational invariance of `Complex.IsNoshiroWarschawski`: for `‖u‖ = 1` and
`IsNoshiroWarschawski f`, the rotated function `z ↦ u⁻¹ * f (u * z)` also belongs to
`Complex.IsNoshiroWarschawski`. -/
theorem IsNoshiroWarschawski.comp_conj_mul {f : ℂ → ℂ} (hf : IsNoshiroWarschawski f) {u : ℂ}
    (hu : ‖u‖ = 1) : IsNoshiroWarschawski (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hfA := (isNoshiroWarschawski_iff.mp hf).1
  have hfp := (isNoshiroWarschawski_iff.mp hf).2
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdiff : DifferentiableOn ℂ (fun z ↦ u⁻¹ * f (u * z)) (Metric.ball 0 1) :=
    (differentiableOn_const u⁻¹).mul
      (hfA.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps)
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ u⁻¹ * f (u * w)) (deriv f (u * z)) z := fun z hz ↦ by
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    exact ((hfd.comp z hlin).const_mul u⁻¹).congr_deriv (by
      rw [mul_comm (deriv f (u * z)) u, inv_mul_cancel_left₀ hu0])
  rw [isNoshiroWarschawski_iff_deriv_re_pos]
  refine ⟨isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [hfA.map_zero],
    by simpa [hfA.deriv_zero] using (hd 0 (mem_ball_self one_pos)).deriv⟩, fun z hz ↦ ?_⟩
  rw [(hd z hz).deriv]
  exact hfp.re_pos (hmaps hz)

/-- Rotational invariance of `Complex.IsChichraBoundedTurning`: for `‖u‖ = 1` and
`IsChichraBoundedTurning f`, the rotated function `z ↦ u⁻¹ * f (u * z)` also belongs to
`Complex.IsChichraBoundedTurning`. -/
theorem IsChichraBoundedTurning.comp_conj_mul {f : ℂ → ℂ} (hf : IsChichraBoundedTurning f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsChichraBoundedTurning (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hfA := hf.isNormalizedAnalytic
  have hnw : IsNoshiroWarschawski (fun z ↦ u⁻¹ * f (u * z)) :=
    hf.isNoshiroWarschawski.comp_conj_mul hu
  have hd1 : Set.EqOn (deriv (fun w ↦ u⁻¹ * f (u * w))) (fun w ↦ deriv f (u * w))
      (Metric.ball 0 1) := fun z hz ↦ by
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    exact (((hfd.comp z hlin).const_mul u⁻¹).congr_deriv (by
      rw [mul_comm (deriv f (u * z)) u, inv_mul_cancel_left₀ hu0])).deriv
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv (fun w ↦ u⁻¹ * f (u * w))) z = u * deriv (deriv f) (u * z) := fun z hz ↦ by
    have hev : deriv (fun w ↦ u⁻¹ * f (u * w)) =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
      hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hf1d : HasDerivAt (deriv f) (deriv (deriv f) (u * z)) (u * z) :=
      ((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    have hcomp : deriv (fun w ↦ deriv f (u * w)) z = deriv (deriv f) (u * z) * u :=
      (hf1d.comp z hlin).deriv
    rw [hev.deriv_eq, hcomp, mul_comm]
  refine ⟨(isNoshiroWarschawski_iff.mp hnw).1, fun z hz ↦ ?_⟩
  rw [hd1 hz, hd2 z hz, ← mul_assoc, mul_comm z u]
  exact hf.re_deriv_add_mul_pos (hmaps hz)

end RotationalInvariance

/-! ### Benchmark witnesses -/

section Witnesses

/-- Positive witness: the identity map belongs to `Complex.IsChichraBoundedTurning`. -/
theorem isChichraBoundedTurning_id : IsChichraBoundedTurning id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd, deriv_const]; simp⟩

/-- Negative witness: the Koebe function does not belong to `Complex.IsChichraBoundedTurning`. -/
theorem not_isChichraBoundedTurning_koebeFun : ¬ IsChichraBoundedTurning koebeFun := by
  intro hf
  have h1 : (1 / 2 : ℂ) * I ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hre := (isNoshiroWarschawski_iff.mp hf.isNoshiroWarschawski).2.re_pos h1
  have hne : 1 - Complex.exp ((0 : ℝ) * I) * ((1 / 2 : ℂ) * I) ≠ 0 := by
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    intro h0
    have him := congrArg im h0
    norm_num at him
  have hd := (hasDerivAt_rotatedKoebeFun 0 hne).deriv
  rw [funext rotatedKoebeFun_zero] at hd
  rw [hd] at hre
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hre
  have hval : ((1 + (1 / 2 : ℂ) * I) / (1 - (1 / 2 : ℂ) * I) ^ 3).re = -28 / 125 := by
    have hc : (1 - (1 / 2 : ℂ) * I) ^ 3 = (2 - 11 * I) / 8 := by ring_nf; norm_num [I_sq]; ring
    rw [hc, div_re, normSq_apply]
    norm_num
  linarith

end Witnesses

end Complex
