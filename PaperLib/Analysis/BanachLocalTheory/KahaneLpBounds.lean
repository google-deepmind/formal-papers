module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.BanachLocalTheory.Hitczenko
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.SeparationQuotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.AffineSpace.Slope

/-!
# Finite-Dimensional Kahane Reduction, Latała--Oleszkiewicz `L^p` Bounds, and Norm Secant
Contraction

Building on `PaperLib.Analysis.BanachLocalTheory.Kahane`, this module develops the real-space
and contraction foundations for Rademacher averages:

1. **Finite-dimensional reduction and Pełczyński--Szarek lemma**: isometric invariance and
   bounded-equivalence distortion for `rademacherMomentKhintchine`, `(1 - δ)`-isometric embeddings
   of finite-dimensional real normed spaces into `PiLp ∞ (fun _ : Fin N ↦ ℝ)`, the
   Pełczyński--Szarek lifting theorem `rademacherMoment_le_of_forall_piLp_top`, and the universal
   Kahane constant `BanachLocalTheory.kahaneConst`.
2. **Latała--Oleszkiewicz `L^p`--`L^2` and `L^p`--`L^q` Kahane inequalities**: Lyapunov
   log-convexity `rademacherMoment_le_rpow_mul_rpow`, universal `L^p`--`L^2` bounds for `0 < p ≤ 1`
   (sharp constant `2^(1 / p - 1 / 2)`), `1 ≤ p ≤ 2` (`√2` and continuous `3^(2 / p - 1)`), and
   `1 ≤ p`, full `L^p`--`L^q` equivalence `rademacherMoment_le_kahaneLpLqConst_mul`, two-term
   sharpness `rademacherMoment_fin_two_ones`, and `kahaneConst p 2 = 2^(1 / p - 1 / 2)`
   (`0 < p ≤ 1`).
3. **Convex norm secant-slope inequality and Rademacher contraction**: secant-slope monotonicity for
   shifted norms and symmetrized `p`-th power norms (`1 ≤ p`), absolute-value monotonicity
   `sym_norm_add_smul_rpow_le_of_abs_le`, the Rademacher contraction principle
   `rademacherMoment_smul_le_of_abs_le` (`1 ≤ p`, with complex factor-`2` version and `p = 1 / 2`
   counterexample).

## Main declarations

- `BanachLocalTheory.rademacherMoment_map_linearIsometry`,
  `BanachLocalTheory.rademacherMoment_map_linearIsometryEquiv`,
  `BanachLocalTheory.rademacherMoment_comp_continuousLinearEquiv`,
  `BanachLocalTheory.exists_piLp_top_embedding_of_finiteDimensional`,
  `BanachLocalTheory.rademacherMoment_le_of_forall_piLp_top`, `BanachLocalTheory.kahaneConst`
- `BanachLocalTheory.rademacherMoment_le_rpow_mul_rpow`,
  `BanachLocalTheory.one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment`,
  `BanachLocalTheory.rademacherSecondMoment_le_two_rpow_mul_rademacherMoment`,
  `BanachLocalTheory.rademacherSecondMoment_le_three_rpow_mul_rademacherMoment`,
  `BanachLocalTheory.kahaneLpLqConst`, `BanachLocalTheory.rademacherMoment_le_kahaneLpLqConst_mul`,
  `BanachLocalTheory.latala_oleszkiewicz_kahane_bounds`,
  `BanachLocalTheory.rademacherMoment_fin_two_ones`,
  `BanachLocalTheory.kahaneConst_two_of_le_one`
- `BanachLocalTheory.norm_add_smul_secant_mono`,
  `BanachLocalTheory.norm_add_smul_secant_mono_three`,
  `BanachLocalTheory.sym_norm_add_smul_rpow_le_of_abs_le`,
  `BanachLocalTheory.sym_norm_add_smul_rpow_secant_mono`,
  `BanachLocalTheory.sym_norm_add_smul_secant_mono`,
  `BanachLocalTheory.rademacherMoment_smul_le_of_abs_le`,
  `BanachLocalTheory.rademacherMoment_le_rademacherMoment_of_smul_le_one`,
  `BanachLocalTheory.rademacherMoment_complex_smul_le_two_mul`,
  `BanachLocalTheory.not_rademacherMoment_half_contraction`

## References

* Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, *The sharp constants in
  the real anisotropic Littlewood's $\boldsymbol{4 / 3}$ inequality and applications*,
  arXiv:2407.06804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped BigOperators ENNReal NNReal Topology

namespace BanachLocalTheory

open PaperLib.BanachLocalTheory TauCeti

/-! ### 1. Finite-Dimensional Reduction and Pełczyński--Szarek Lemma -/

section PelczynskiSzarek

/-- Linear isometries preserve Rademacher `p`-th moments for every `p : ℝ`. -/
theorem rademacherMoment_map_linearIsometry {ι E F R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [SeminormedAddCommGroup E] [Module R E]
    [SeminormedAddCommGroup F] [Module R F]
    (p : ℝ) (f : E →ₗᵢ[R] F) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ f (y i)) = rademacherMomentKhintchine p y := by
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine]
  congr 1
  refine expect_congr rfl fun ε _ ↦ ?_
  have hsum : ∑ i : ι, ε i • f (y i) = f (∑ i : ι, ε i • y i) := by
    rw [map_sum]; exact sum_congr rfl fun i _ ↦ by rw [Units.smul_def, Units.smul_def, map_zsmul]
  rw [hsum, f.norm_map]

/-- Linear isometric equivalences preserve Rademacher `p`-th moments for every `p : ℝ`. -/
theorem rademacherMoment_map_linearIsometryEquiv {ι E F R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [SeminormedAddCommGroup E] [Module R E]
    [SeminormedAddCommGroup F] [Module R F]
    (p : ℝ) (e : E ≃ₗᵢ[R] F) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ e (y i)) = rademacherMomentKhintchine p y :=
  rademacherMoment_map_linearIsometry p e.toLinearIsometry y

/-- Two-sided distortion bound for Rademacher `p`-th moments (`0 < p`) under `T : E ≃L[𝕜] F`. -/
theorem rademacherMoment_comp_continuousLinearEquiv {ι 𝕜 E F : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p : ℝ} (hp : 0 < p) (T : E ≃L[𝕜] F) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ T (y i)) ≤
        ‖(T : E →L[𝕜] F)‖ * rademacherMomentKhintchine p y ∧
      rademacherMomentKhintchine p y ≤
        ‖(T.symm : F →L[𝕜] E)‖ * rademacherMomentKhintchine p (fun i ↦ T (y i)) := by
  refine ⟨rademacherMoment_map_le_khintchine hp (T : E →L[𝕜] F) (norm_nonneg _)
      (fun x ↦ (T : E →L[𝕜] F).le_opNorm x) y, ?_⟩
  simpa using rademacherMoment_map_le_khintchine hp (T.symm : F →L[𝕜] E) (norm_nonneg _)
    (fun z ↦ (T.symm : F →L[𝕜] E).le_opNorm z) (fun i ↦ T (y i))

/-- **Finite-dimensional `ℓ_∞^N` approximation.** Every finite-dimensional real normed space `E`
admits, for every `δ > 0`, a finite dimension `N : ℕ` and an injective continuous linear map
`T : E →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)` satisfying `(1 - δ) * ‖x‖ ≤ ‖T x‖ ≤ ‖x‖`. -/
theorem exists_piLp_top_embedding_of_finiteDimensional (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (T : E →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      Function.Injective T ∧ ∀ x : E, (1 - δ) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ ‖x‖ := by
  set δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨B, hB_sub, hB_fin, hB_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hδ'_pos))
  let F : Finset E := hB_fin.toFinset
  have hF_sub : (F : Set E) ⊆ Metric.sphere (0 : E) 1 := by simpa [F] using hB_sub
  have hF_cov : Metric.sphere (0 : E) 1 ⊆ ⋃ x ∈ F, Metric.ball x δ' := by simpa [F] using hB_cov
  set N : ℕ := F.card
  let e : Fin N ≃ F := F.equivFin.symm
  have hdual : ∀ j : Fin N, ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f (e j : E) = 1 := fun j ↦ by
    have he_norm : ‖(e j : E)‖ = 1 := mem_sphere_zero_iff_norm.1 (hF_sub (e j).property)
    obtain ⟨f, hf_norm, hf_val⟩ :=
      exists_dual_vector ℝ (e j : E) (by rw [he_norm]; exact one_ne_zero)
    exact ⟨f, hf_norm, by rwa [he_norm] at hf_val⟩
  choose f hf_norm hf_val using hdual
  let Tlin : E →ₗ[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
    (WithLp.linearEquiv ∞ ℝ (Fin N → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun j ↦ (f j).toLinearMap)
  have hTlin_le : ∀ x : E, ‖Tlin x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have : IsEmpty (Fin N) := by rw [hN]; infer_instance
      simp [Subsingleton.elim (Tlin x) 0]
    · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
      rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun j ↦ ((f j).le_opNorm x).trans_eq (by rw [hf_norm j, one_mul])
  let T : E →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ) := Tlin.mkContinuous 1 hTlin_le
  have hT_le : ∀ x : E, ‖T x‖ ≤ ‖x‖ := fun x ↦ by simpa [T] using hTlin_le x
  have hT_ge : ∀ x : E, (1 - δ') * ‖x‖ ≤ ‖T x‖ := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      set u : E := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.1 (hF_cov (mem_sphere_zero_iff_norm.2 hu_norm))
      let j : Fin N := F.equivFin ⟨y, hyF⟩
      have hdist : ‖u - y‖ < δ' := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      have hfy_sub_u : |f j y - f j u| ≤ ‖u - y‖ := by
        calc |f j y - f j u| = ‖f j (y - u)‖ := by rw [← map_sub, Real.norm_eq_abs]
          _ ≤ ‖f j‖ * ‖y - u‖ := (f j).le_opNorm _
          _ = ‖u - y‖ := by rw [hf_norm j, one_mul, norm_sub_rev]
      have hfy : f j y = 1 := (show (e j : E) = y by simp [e, j]) ▸ hf_val j
      have h1_sub : 1 - δ' ≤ |f j u| := by
        linarith [(abs_le.1 hfy_sub_u).2, le_abs_self (f j u)]
      have hTu : 1 - δ' ≤ ‖T u‖ := h1_sub.trans (PiLp.norm_apply_le (T u) j)
      have hx_eq : x = ‖x‖ • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      calc (1 - δ') * ‖x‖ ≤ ‖T u‖ * ‖x‖ := mul_le_mul_of_nonneg_right hTu hx_pos.le
        _ = ‖‖x‖ • T u‖ := by rw [mul_comm, norm_smul, Real.norm_of_nonneg hx_pos.le]
        _ = ‖T x‖ := by conv_rhs => rw [hx_eq, map_smul]
  refine ⟨N, T, ?_, fun x ↦ ⟨?_, hT_le x⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hle := hT_ge x
    rw [hx, norm_zero] at hle
    have h12 : (0 : ℝ) < 1 - δ' := by linarith [min_le_right δ (1 / 2)]
    exact norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg x))
  · exact (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ (1 / 2)]) (norm_nonneg x)).trans
      (hT_ge x)

/-- **Pełczyński--Szarek finite-dimensional reduction.** If `rademacherMomentKhintchine q y ≤
C * rademacherMomentKhintchine p y` (`0 < p, q`) holds for all finite families in all
`PiLp ∞ (Fin N → ℝ)`, then it holds with the exact same constant `C` in every real seminormed
space `E` and for every finite index type `ι`. -/
theorem rademacherMoment_le_of_forall_piLp_top {p q C : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ (N n : ℕ) (y : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      rademacherMomentKhintchine q y ≤ C * rademacherMomentKhintchine p y)
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ι → E) :
    rademacherMomentKhintchine q y ≤ C * rademacherMomentKhintchine p y := by
  have hC : 0 ≤ C := by
    let y₀ : Fin 1 → PiLp ∞ (fun _ : Fin 1 ↦ ℝ) := fun _ ↦ WithLp.toLp ∞ (fun _ ↦ (1 : ℝ))
    have hunit (r : ℝ) (hr : 0 < r) : rademacherMomentKhintchine r y₀ = 1 := by
      rw [rademacherMoment_def_khintchine]
      have hterm (ε : Fin 1 → ℤˣ) : ‖∑ i : Fin 1, ε i • y₀ i‖ ^ r = 1 := by
        rw [Fin.sum_univ_one]
        rcases Int.units_eq_one_or (ε 0) with h1 | h1 <;> simp [h1, y₀, PiLp.norm_eq_ciSup]
      rw [expect_congr rfl fun ε _ ↦ hterm ε, expect_const univ_nonempty, Real.one_rpow]
    have h1 := h 1 1 y₀
    rw [hunit q hq, hunit p hp, mul_one] at h1
    exact zero_le_one.trans h1
  let mkL : E →ₗᵢ[ℝ] SeparationQuotient E :=
    { toLinearMap := (SeparationQuotient.mkCLM ℝ E).toLinearMap
      norm_map' := fun x ↦ SeparationQuotient.norm_mk x }
  let y₁ : ι → SeparationQuotient E := fun i ↦ mkL (y i)
  let S : Submodule ℝ (SeparationQuotient E) := Submodule.span ℝ (Set.range y₁)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range y₁)
  let y₂ : ι → S := fun i ↦ ⟨y₁ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let z : Fin (Fintype.card ι) → S := y₂ ∘ e.symm
  have hm_eq (r : ℝ) : rademacherMomentKhintchine r z = rademacherMomentKhintchine r y := by
    calc rademacherMomentKhintchine r z
        = rademacherMomentKhintchine r y₂ := rademacherMoment_comp_equiv_khintchine r e.symm y₂
      _ = rademacherMomentKhintchine r (fun i ↦ S.subtypeₗᵢ (y₂ i)) :=
          (rademacherMoment_map_linearIsometry r S.subtypeₗᵢ y₂).symm
      _ = rademacherMomentKhintchine r y := rademacherMoment_map_linearIsometry r mkL y
  rw [← hm_eq q, ← hm_eq p]
  have hstep : ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      (1 - δ) * rademacherMomentKhintchine q z ≤ C * rademacherMomentKhintchine p z := by
    intro δ hδ0 hδ1
    obtain ⟨N, T, _, hT⟩ := exists_piLp_top_embedding_of_finiteDimensional S hδ0
    have hlow_inv : rademacherMomentKhintchine q z ≤
        (1 - δ)⁻¹ * rademacherMomentKhintchine q (fun i ↦ T (z i)) := by
      refine rademacherMoment_le_mul_khintchine hq (by positivity) fun ε ↦ ?_
      have hmap : ∑ i, ε i • T (z i) = T (∑ i, ε i • z i) := by
        rw [map_sum]
        exact sum_congr rfl fun i _ ↦ by rw [Units.smul_def, Units.smul_def, map_zsmul]
      rw [hmap, le_inv_mul_iff₀ (by linarith)]
      exact (hT (∑ i, ε i • z i)).1
    have hlow : (1 - δ) * rademacherMomentKhintchine q z ≤
        rademacherMomentKhintchine q (fun i ↦ T (z i)) := by
      rwa [← le_inv_mul_iff₀ (by linarith)]
    have hup : rademacherMomentKhintchine p (fun i ↦ T (z i)) ≤ rademacherMomentKhintchine p z := by
      simpa using rademacherMoment_map_le_khintchine hp (T : S →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
        zero_le_one (fun x ↦ by rw [one_mul]; exact (hT x).2) z
    exact hlow.trans ((h N (Fintype.card ι) (fun i ↦ T (z i))).trans
      (mul_le_mul_of_nonneg_left hup hC))
  by_contra! hgt
  set A : ℝ := rademacherMomentKhintchine q z
  set B : ℝ := C * rademacherMomentKhintchine p z
  have hA_pos : 0 < A := (mul_nonneg hC (rademacherMoment_nonneg_khintchine p z)).trans_lt hgt
  set δ : ℝ := min (1 / 2) ((A - B) / (2 * A))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.2 hgt) (by positivity))
  have h1 := hstep hδ_pos ((min_le_left _ _).trans_lt (by norm_num))
  have h2 : δ * A ≤ (A - B) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hA_pos.le).trans_eq (by field_simp [hA_pos.ne'])
  linarith

end PelczynskiSzarek

/-! ### 2. Latała--Oleszkiewicz `L^p`--`L^2` and `L^p`--`L^q` Kahane Inequalities -/

section LatalaOleszkiewiczKahane

section VectorBounds

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **Lyapunov / Hölder log-convexity of Rademacher `p`-th moments.** For `0 < p < r < q` and
`θ = (1 / r - 1 / q) / (1 / p - 1 / q)`, `rademacherMomentKhintchine r y ≤
rademacherMomentKhintchine p y ^ θ * rademacherMomentKhintchine q y ^ (1 - θ)`. -/
theorem rademacherMoment_le_rpow_mul_rpow {p r q : ℝ} (hp : 0 < p) (hpr : p < r) (hrq : r < q)
    (y : ι → E) :
    let θ := (1 / r - 1 / q) / (1 / p - 1 / q)
    rademacherMomentKhintchine r y ≤
      rademacherMomentKhintchine p y ^ θ * rademacherMomentKhintchine q y ^ (1 - θ) := by
  intro θ
  have hr : 0 < r := hp.trans hpr
  have hq : 0 < q := hr.trans hrq
  have hden_pos : 0 < 1 / p - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hp (hpr.trans hrq))
  have hnum_pos : 0 < 1 / r - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hr hrq)
  have hθ_pos : 0 < θ := div_pos hnum_pos hden_pos
  have hθ_lt : θ < 1 := (div_lt_one hden_pos).2 (by gcongr)
  set a : ℝ := r * θ / p
  set b : ℝ := r * (1 - θ) / q
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by have : 0 < 1 - θ := sub_pos.2 hθ_lt; positivity
  have hab : a + b = 1 := by
    have hθ_eq : θ * (1 / p - 1 / q) = 1 / r - 1 / q := div_mul_cancel₀ _ hden_pos.ne'
    have hinv : θ / p + (1 - θ) / q = 1 / r := by
      calc θ / p + (1 - θ) / q = 1 / q + θ * (1 / p - 1 / q) := by ring
        _ = 1 / r := by rw [hθ_eq]; ring
    calc a + b = r * (θ / p + (1 - θ) / q) := by dsimp [a, b]; ring
      _ = 1 := by rw [hinv, mul_one_div_cancel hr.ne']
  have hconj : a⁻¹.HolderConjugate b⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨one_lt_inv₀ ha_pos |>.2 (by linarith), by simpa [one_div] using hab⟩
  set S : (ι → ℤˣ) → ℝ := fun ε ↦ ‖∑ i, ε i • y i‖
  have hS_nn (ε : ι → ℤˣ) : 0 ≤ S ε := norm_nonneg _
  have hsplit (ε : ι → ℤˣ) : S ε ^ r = S ε ^ (p * a) * S ε ^ (q * b) := by
    rw [← Real.rpow_add' (hS_nn ε) (by positivity)]
    congr 1; dsimp [a, b]; field_simp [hp.ne', hq.ne']; ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset (ι → ℤˣ))) hconj
    (fun ε _ ↦ Real.rpow_nonneg (hS_nn ε) (p * a))
    (fun ε _ ↦ Real.rpow_nonneg (hS_nn ε) (q * b))
  have hlhs : ∑ ε : ι → ℤˣ, S ε ^ (p * a) * S ε ^ (q * b) = ∑ ε : ι → ℤˣ, S ε ^ r :=
    sum_congr rfl fun ε _ ↦ (hsplit ε).symm
  have hrhs1 : (∑ ε : ι → ℤˣ, (S ε ^ (p * a)) ^ a⁻¹) ^ (1 / a⁻¹) = (∑ ε, S ε ^ p) ^ a := by
    have hpow (ε : ι → ℤˣ) : (S ε ^ (p * a)) ^ a⁻¹ = S ε ^ p := by
      rw [← Real.rpow_mul (hS_nn ε), mul_assoc, mul_inv_cancel₀ ha_pos.ne', mul_one]
    simp_rw [hpow, one_div, inv_inv]
  have hrhs2 : (∑ ε : ι → ℤˣ, (S ε ^ (q * b)) ^ b⁻¹) ^ (1 / b⁻¹) = (∑ ε, S ε ^ q) ^ b := by
    have hpow (ε : ι → ℤˣ) : (S ε ^ (q * b)) ^ b⁻¹ = S ε ^ q := by
      rw [← Real.rpow_mul (hS_nn ε), mul_assoc, mul_inv_cancel₀ hb_pos.ne', mul_one]
    simp_rw [hpow, one_div, inv_inv]
  rw [hlhs, hrhs1, hrhs2] at hhold
  set N : ℝ := (Fintype.card (ι → ℤˣ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hexp_le : (𝔼 ε : ι → ℤˣ, S ε ^ r) ≤
      (𝔼 ε : ι → ℤˣ, S ε ^ p) ^ a * (𝔼 ε : ι → ℤˣ, S ε ^ q) ^ b := by
    simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [Real.mul_rpow (inv_nonneg.2 hN_pos.le) (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _),
      Real.mul_rpow (inv_nonneg.2 hN_pos.le) (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _)]
    have hN_split : N⁻¹ = N⁻¹ ^ a * N⁻¹ ^ b := by
      rw [← Real.rpow_add (inv_pos.2 hN_pos), hab, Real.rpow_one]
    calc (N⁻¹ * ∑ ε, S ε ^ r) ≤ N⁻¹ * ((∑ ε, S ε ^ p) ^ a * (∑ ε, S ε ^ q) ^ b) :=
          mul_le_mul_of_nonneg_left hhold (inv_nonneg.2 hN_pos.le)
      _ = (N⁻¹ ^ a * (∑ ε, S ε ^ p) ^ a) * (N⁻¹ ^ b * (∑ ε, S ε ^ q) ^ b) := by
          conv_lhs => rw [hN_split]
          ring
  have hpow_r := Real.rpow_le_rpow (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _)
    hexp_le (inv_nonneg.2 hr.le)
  rw [← rademacherMoment_def_khintchine, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _),
    ← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _)] at hpow_r
  refine hpow_r.trans_eq ?_
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine,
    ← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _),
    ← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _)]
  congr 1
  · congr 1; dsimp [a]; field_simp [hr.ne', hp.ne']
  · congr 1; dsimp [b]; field_simp [hr.ne', hq.ne']

/-- **Vector `L^p`--`L^2` Latała--Oleszkiewicz bound for `1 ≤ p`.** -/
theorem one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment {p : ℝ} (hp : 1 ≤ p)
    (y : ι → E) :
    (1 / √2) * rademacherSecondMoment y ≤ rademacherMomentKhintchine p y :=
  (one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one y).trans
    (rademacherMoment_mono zero_lt_one hp y)

/-- Equivalent multiplicative form `rademacherSecondMoment y ≤ √2 * rademacherMomentKhintchine p y`
(`1 ≤ p`). -/
theorem rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment {p : ℝ} (hp : 1 ≤ p)
    (y : ι → E) :
    rademacherSecondMoment y ≤ √2 * rademacherMomentKhintchine p y := by
  have h := one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment hp y
  rwa [one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.2 two_pos), mul_comm] at h

/-- **Sharp Latała--Oleszkiewicz `L^p`--`L^2` Kahane inequality for `0 < p ≤ 1`.** -/
theorem rademacherSecondMoment_le_two_rpow_mul_rademacherMoment {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (y : ι → E) :
    rademacherSecondMoment y ≤ (2 : ℝ) ^ (1 / p - 1 / 2) * rademacherMomentKhintchine p y := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · have h := rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment le_rfl y
    rwa [one_div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le (rademacherSecondMoment_nonneg y) with hR2_zero | hR2_pos
  · rw [← hR2_zero]; exact mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine p y)
  have hinterp := rademacherMoment_le_rpow_mul_rpow hp0 hp_lt one_lt_two y
  dsimp only at hinterp
  set θ : ℝ := (1 / 1 - 1 / 2) / (1 / p - 1 / 2)
  have h2mp : 0 < 2 - p := by linarith
  have hθ_eq : θ = p / (2 - p) := by dsimp [θ]; field_simp [hp0.ne', h2mp.ne']; ring
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact div_pos hp0 h2mp
  rw [rademacherMoment_two_eq_rademacherSecondMoment] at hinterp
  have hcomb : rademacherSecondMoment y ≤
      √2 * rademacherMomentKhintchine p y ^ θ * rademacherSecondMoment y ^ (1 - θ) := by
    calc rademacherSecondMoment y ≤ √2 * rademacherMomentKhintchine 1 y :=
          rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment le_rfl y
      _ ≤ √2 * (rademacherMomentKhintchine p y ^ θ * rademacherSecondMoment y ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hinterp (Real.sqrt_nonneg 2)
      _ = _ := by ring
  have hdiv : rademacherSecondMoment y ^ θ ≤ √2 * rademacherMomentKhintchine p y ^ θ := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hR2_pos (1 - θ))
    rwa [← Real.rpow_add hR2_pos, add_sub_cancel, Real.rpow_one]
  have hpow : rademacherSecondMoment y ≤ (√2) ^ θ⁻¹ * rademacherMomentKhintchine p y := by
    refine (Real.rpow_le_rpow_iff (rademacherSecondMoment_nonneg y)
      (mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine p y)) hθ_pos).1 ?_
    refine hdiv.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine p y),
      ← Real.rpow_mul (Real.sqrt_nonneg 2), inv_mul_cancel₀ hθ_pos.ne', Real.rpow_one]
  refine hpow.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
  congr 2; rw [hθ_eq]; field_simp [hp0.ne', h2mp.ne']

/-- **Continuous `L^p`--`L^2` interpolation bound for `1 ≤ p ≤ 2`.** -/
theorem rademacherSecondMoment_le_three_rpow_mul_rademacherMoment {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) (y : ι → E) :
    rademacherSecondMoment y ≤ (3 : ℝ) ^ (2 / p - 1) * rademacherMomentKhintchine p y := by
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt
  · simp [rademacherMoment_two_eq_rademacherSecondMoment]
  rcases eq_or_lt_of_le (rademacherSecondMoment_nonneg y) with hR2_zero | hR2_pos
  · rw [← hR2_zero]; exact mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine p y)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hinterp := rademacherMoment_le_rpow_mul_rpow hp0 hp_lt (by norm_num : (2 : ℝ) < 4) y
  dsimp only at hinterp
  set θ : ℝ := (1 / 2 - 1 / 4) / (1 / p - 1 / 4)
  have h4mp : 0 < 4 - p := by linarith
  have hθ_eq : θ = p / (4 - p) := by dsimp [θ]; field_simp [hp0.ne', h4mp.ne']; ring
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact div_pos hp0 h4mp
  have h2mp : 0 < 2 - p := by linarith
  have h1mθ_nn : 0 ≤ 1 - θ := by
    rw [show 1 - θ = 2 * (2 - p) / (4 - p) by rw [hθ_eq]; field_simp [h4mp.ne']; ring]
    positivity
  rw [rademacherMoment_two_eq_rademacherSecondMoment] at hinterp
  have hR4_pow : rademacherMomentKhintchine 4 y ^ (1 - θ) ≤
      (√3) ^ (1 - θ) * rademacherSecondMoment y ^ (1 - θ) := by
    calc rademacherMomentKhintchine 4 y ^ (1 - θ)
        ≤ (√3 * rademacherSecondMoment y) ^ (1 - θ) :=
          Real.rpow_le_rpow (rademacherMoment_nonneg_khintchine _ _)
            (rademacherMoment_four_le y) h1mθ_nn
      _ = (√3) ^ (1 - θ) * rademacherSecondMoment y ^ (1 - θ) :=
          Real.mul_rpow (Real.sqrt_nonneg 3) (rademacherSecondMoment_nonneg _)
  have hcomb : rademacherSecondMoment y ≤
      (√3) ^ (1 - θ) * rademacherMomentKhintchine p y ^ θ * rademacherSecondMoment y ^ (1 - θ) := by
    calc rademacherSecondMoment y
        ≤ rademacherMomentKhintchine p y ^ θ * rademacherMomentKhintchine 4 y ^ (1 - θ) := hinterp
      _ ≤ rademacherMomentKhintchine p y ^ θ *
            ((√3) ^ (1 - θ) * rademacherSecondMoment y ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hR4_pow
            (Real.rpow_nonneg (rademacherMoment_nonneg_khintchine _ _) _)
      _ = _ := by ring
  have hdiv : rademacherSecondMoment y ^ θ ≤
      (√3) ^ (1 - θ) * rademacherMomentKhintchine p y ^ θ := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hR2_pos (1 - θ))
    rwa [← Real.rpow_add hR2_pos, add_sub_cancel, Real.rpow_one]
  have hpow : rademacherSecondMoment y ≤
      ((√3) ^ (1 - θ)) ^ θ⁻¹ * rademacherMomentKhintchine p y := by
    refine (Real.rpow_le_rpow_iff (rademacherSecondMoment_nonneg y)
      (mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine p y)) hθ_pos).1 ?_
    refine hdiv.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine p y),
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ_pos.ne', Real.rpow_one]
  refine hpow.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2; rw [hθ_eq]; field_simp [hp0.ne', h4mp.ne']; ring

end VectorBounds

/-- Explicit positive `L^p`--`L^q` Kahane--Khintchine constant `K(p, q)` for `0 < p, q`. -/
def kahaneLpLqConst (p q : ℝ) : ℝ :=
  if q ≤ p then 1
  else khintchineUpperConst q *
    (if p ≤ 1 then (2 : ℝ) ^ (1 / p - 1 / 2)
     else if p ≤ 2 then min (√2) ((3 : ℝ) ^ (2 / p - 1))
     else 1)

theorem kahaneLpLqConst_def (p q : ℝ) :
    kahaneLpLqConst p q =
      if q ≤ p then 1
      else khintchineUpperConst q *
        (if p ≤ 1 then (2 : ℝ) ^ (1 / p - 1 / 2)
         else if p ≤ 2 then min (√2) ((3 : ℝ) ^ (2 / p - 1))
         else 1) := by
  rw [kahaneLpLqConst]

@[simp]
theorem kahaneLpLqConst_eq_one_of_le {p q : ℝ} (hqp : q ≤ p) : kahaneLpLqConst p q = 1 := by
  simp [kahaneLpLqConst_def, hqp]

theorem kahaneLpLqConst_self (p : ℝ) : kahaneLpLqConst p p = 1 :=
  kahaneLpLqConst_eq_one_of_le le_rfl

theorem kahaneLpLqConst_pos (p q : ℝ) : 0 < kahaneLpLqConst p q := by
  rw [kahaneLpLqConst_def]
  split_ifs with hqp hp1 hp2
  · exact one_pos
  · exact mul_pos (khintchineUpperConst_pos q) (by positivity)
  · exact mul_pos (khintchineUpperConst_pos q) (lt_min (Real.sqrt_pos.2 two_pos) (by positivity))
  · exact mul_pos (khintchineUpperConst_pos q) one_pos

theorem one_le_kahaneLpLqConst {p : ℝ} (hp : 0 < p) (q : ℝ) : 1 ≤ kahaneLpLqConst p q := by
  have hB : 1 ≤ khintchineUpperConst q := by
    rw [khintchineUpperConst_def]
    split_ifs with hq2
    · exact le_rfl
    · push Not at hq2
      have hm : (2 : ℝ) ≤ ⌈q / 2⌉₊ := by
        exact_mod_cast (show 2 ≤ ⌈q / 2⌉₊ from Nat.lt_ceil.2 (by norm_num; linarith))
      exact Real.one_le_sqrt.2 (by linarith)
  rw [kahaneLpLqConst_def]
  split_ifs with hqp hp1 hp2
  · exact le_rfl
  · have : 0 ≤ 1 / p - 1 / 2 := by have := (one_le_div hp).2 hp1; linarith
    exact one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow one_le_two this)
  · have h3 : 1 ≤ (3 : ℝ) ^ (2 / p - 1) :=
      Real.one_le_rpow (by norm_num) (sub_nonneg.2 ((one_le_div hp).2 hp2))
    exact one_le_mul_of_one_le_of_one_le hB (le_min (Real.one_le_sqrt.2 one_le_two) h3)
  · simpa using hB

private lemma rademacherMoment_le_khintchineUpperConst_mul_secondMoment
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (y : ι → E) :
    rademacherMomentKhintchine q y ≤ khintchineUpperConst q * rademacherSecondMoment y := by
  rw [khintchineUpperConst_def]
  split_ifs with hq2
  · rw [one_mul, ← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono hq hq2 y
  · push Not at hq2
    set m : ℕ := ⌈q / 2⌉₊
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith))
    have hq_le : q ≤ 2 * (m : ℝ) := by have := Nat.le_ceil (q / 2); linarith
    exact (rademacherMoment_mono hq hq_le y).trans (rademacherMoment_two_mul_le hm y)

/-- **Full `L^p`--`L^q` vector Kahane--Khintchine inequality (`0 < p, q < ∞`).** -/
theorem rademacherMoment_le_kahaneLpLqConst_mul
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (y : ι → E) :
    rademacherMomentKhintchine q y ≤ kahaneLpLqConst p q * rademacherMomentKhintchine p y := by
  rw [kahaneLpLqConst_def]
  split_ifs with hqp hp1 hp2
  · rw [one_mul]; exact rademacherMoment_mono hq hqp y
  · have h1 := (rademacherMoment_le_khintchineUpperConst_mul_secondMoment hq y).trans
      (mul_le_mul_of_nonneg_left (rademacherSecondMoment_le_two_rpow_mul_rademacherMoment hp hp1 y)
        (khintchineUpperConst_pos q).le)
    linarith [h1]
  · have hp1' : 1 ≤ p := le_of_not_ge hp1
    have hlow : rademacherSecondMoment y ≤
        min (√2) ((3 : ℝ) ^ (2 / p - 1)) * rademacherMomentKhintchine p y := by
      rw [min_mul_of_nonneg _ _ (rademacherMoment_nonneg_khintchine p y)]
      exact le_min (rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment hp1' y)
        (rademacherSecondMoment_le_three_rpow_mul_rademacherMoment hp1' hp2 y)
    have h1 := (rademacherMoment_le_khintchineUpperConst_mul_secondMoment hq y).trans
      (mul_le_mul_of_nonneg_left hlow (khintchineUpperConst_pos q).le)
    linarith [h1]
  · have hp2' : 2 ≤ p := le_of_not_ge hp2
    have hlow : rademacherSecondMoment y ≤ rademacherMomentKhintchine p y := by
      rw [← rademacherMoment_two_eq_rademacherSecondMoment]
      exact rademacherMoment_mono two_pos hp2' y
    rw [mul_one]
    exact (rademacherMoment_le_khintchineUpperConst_mul_secondMoment hq y).trans
      (mul_le_mul_of_nonneg_left hlow (khintchineUpperConst_pos q).le)

/-- **Two-sided `L^p`--`L^q` Kahane--Khintchine equivalence (`0 < p ≤ q < ∞`).** -/
theorem latala_oleszkiewicz_kahane_bounds
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (y : ι → E) :
    rademacherMomentKhintchine p y ≤ rademacherMomentKhintchine q y ∧
      rademacherMomentKhintchine q y ≤ kahaneLpLqConst p q * rademacherMomentKhintchine p y :=
  ⟨rademacherMoment_mono hp hpq y,
    rademacherMoment_le_kahaneLpLqConst_mul hp (hp.trans_le hpq) y⟩

/-- **Exact two-term Rademacher `p`-th moment (`0 < p`).**
`rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) = 2 ^ (1 - 1 / p)`. -/
theorem rademacherMoment_fin_two_ones {p : ℝ} (hp : 0 < p) :
    rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) = (2 : ℝ) ^ (1 - 1 / p) := by
  have heq : 𝔼 ε : Fin 2 → ℤˣ, ‖∑ i, ε i • (![1, 1] : Fin 2 → ℝ) i‖ ^ p = (2 : ℝ) ^ (p - 1) := by
    rw [expect_fin_succ_units (![1, 1] : Fin 2 → ℝ) (fun s : ℝ ↦ ‖s‖ ^ p)]
    have h1 (ε : Fin 1 → ℤˣ) :
        (‖∑ i, ε i • (![1, 1] : Fin 2 → ℝ) i.succ + (![1, 1] : Fin 2 → ℝ) 0‖ ^ p +
          ‖∑ i, ε i • (![1, 1] : Fin 2 → ℝ) i.succ - (![1, 1] : Fin 2 → ℝ) 0‖ ^ p) / 2 =
          (2 : ℝ) ^ (p - 1) := by
      have hterm : (‖ε 0 • (1 : ℝ) + 1‖ ^ p + ‖ε 0 • (1 : ℝ) - 1‖ ^ p) / 2 = (2 : ℝ) ^ p / 2 := by
        rcases Int.units_eq_one_or (ε 0) with h | h <;>
          · simp [h, Real.zero_rpow hp.ne']; norm_num
      calc (‖∑ i : Fin 1, ε i • (![1, 1] : Fin 2 → ℝ) i.succ + (![1, 1] : Fin 2 → ℝ) 0‖ ^ p +
            ‖∑ i : Fin 1, ε i • (![1, 1] : Fin 2 → ℝ) i.succ - (![1, 1] : Fin 2 → ℝ) 0‖ ^ p) / 2
          = (‖ε 0 • (1 : ℝ) + 1‖ ^ p + ‖ε 0 • (1 : ℝ) - 1‖ ^ p) / 2 := by simp
        _ = (2 : ℝ) ^ p / 2 := hterm
        _ = (2 : ℝ) ^ (p - 1) := by rw [Real.rpow_sub two_pos, Real.rpow_one]
    rw [expect_congr rfl fun ε _ ↦ h1 ε, expect_const univ_nonempty]
  rw [rademacherMoment_def_khintchine, heq, ← Real.rpow_mul zero_le_two]
  congr 1; field_simp [hp.ne']

/-- Sharpness identity on `Fin 2 → ℝ`: `rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) =
2 ^ (1 / p - 1 / 2) * rademacherMomentKhintchine p ![1, 1]`. -/
theorem rademacherSecondMoment_fin_two_ones_eq_two_rpow_mul {p : ℝ} (hp : 0 < p) :
    rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) =
      (2 : ℝ) ^ (1 / p - 1 / 2) * rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) := by
  rw [rademacherMoment_fin_two_ones hp, rademacherMoment_one_fin_two_ones.2,
    Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
  congr 1; ring

/-! #### Universal Infimal Kahane Constant -/

/-- The **universal Kahane--Khintchine constant** `K_{p,q}`. -/
def kahaneConst (p q : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧
    ∀ (N n : ℕ) (y : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      rademacherMomentKhintchine q y ≤ C * rademacherMomentKhintchine p y}

theorem kahaneConst_def (p q : ℝ) :
    kahaneConst p q =
      sInf {C : ℝ | 0 ≤ C ∧
        ∀ (N n : ℕ) (y : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)),
          rademacherMomentKhintchine q y ≤ C * rademacherMomentKhintchine p y} := by
  rw [kahaneConst]

private lemma kahaneConst_set_nonempty {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    {C : ℝ | 0 ≤ C ∧
      ∀ (N n : ℕ) (y : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)),
        rademacherMomentKhintchine q y ≤ C * rademacherMomentKhintchine p y}.Nonempty :=
  ⟨kahaneLpLqConst p q, (kahaneLpLqConst_pos p q).le,
    fun _ _ y ↦ rademacherMoment_le_kahaneLpLqConst_mul hp hq y⟩

/-- **Universal Kahane--Khintchine inequality with optimal constant (`0 < p, q`).** -/
theorem rademacherMoment_le_kahaneConst_mul
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (y : ι → E) :
    rademacherMomentKhintchine q y ≤ kahaneConst p q * rademacherMomentKhintchine p y := by
  refine rademacherMoment_le_of_forall_piLp_top hp hq (fun N n z ↦ ?_) y
  rcases eq_or_lt_of_le (rademacherMoment_nonneg_khintchine p z) with hRp0 | hRp_pos
  · obtain ⟨C₀, hC₀⟩ := kahaneConst_set_nonempty hp hq
    have hq0 : rademacherMomentKhintchine q z ≤ 0 := by simpa [← hRp0] using hC₀.2 N n z
    simp [← hRp0, le_antisymm hq0 (rademacherMoment_nonneg_khintchine q z)]
  · rw [← div_le_iff₀ hRp_pos]
    exact le_csInf (kahaneConst_set_nonempty hp hq) fun C hC ↦ (div_le_iff₀ hRp_pos).2 (hC.2 N n z)

theorem kahaneConst_le_of_forall_piLp_top {p q C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (N n : ℕ) (y : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      rademacherMomentKhintchine q y ≤ C * rademacherMomentKhintchine p y) :
    kahaneConst p q ≤ C :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hC, h⟩

theorem kahaneConst_le_kahaneLpLqConst {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    kahaneConst p q ≤ kahaneLpLqConst p q :=
  kahaneConst_le_of_forall_piLp_top (kahaneLpLqConst_pos p q).le
    fun _ _ y ↦ rademacherMoment_le_kahaneLpLqConst_mul hp hq y

theorem one_le_kahaneConst {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 1 ≤ kahaneConst p q := by
  let y₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hunit (r : ℝ) (hr : 0 < r) : rademacherMomentKhintchine r y₀ = 1 := by
    rw [rademacherMoment_def_khintchine]
    have hterm (ε : Fin 1 → ℤˣ) : ‖∑ i : Fin 1, ε i • y₀ i‖ ^ r = 1 := by
      rw [Fin.sum_univ_one]
      rcases Int.units_eq_one_or (ε 0) with h | h <;> simp [h, y₀]
    rw [expect_congr rfl fun ε _ ↦ hterm ε, expect_const univ_nonempty, Real.one_rpow]
  have h := rademacherMoment_le_kahaneConst_mul hp hq y₀
  rwa [hunit q hq, hunit p hp, mul_one] at h

theorem kahaneConst_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < kahaneConst p q :=
  zero_lt_one.trans_le (one_le_kahaneConst hp hq)

theorem kahaneConst_eq_one_of_le {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    kahaneConst p q = 1 :=
  le_antisymm
    ((kahaneConst_le_kahaneLpLqConst (hq.trans_le hqp) hq).trans_eq
      (kahaneLpLqConst_eq_one_of_le hqp))
    (one_le_kahaneConst (hq.trans_le hqp) hq)

/-- **Exact evaluation of `kahaneConst p 2` for `0 < p ≤ 1`**:
`kahaneConst p 2 = 2 ^ (1 / p - 1 / 2)`. -/
theorem kahaneConst_two_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    kahaneConst p 2 = (2 : ℝ) ^ (1 / p - 1 / 2) := by
  refine le_antisymm ?_ ?_
  · exact kahaneConst_le_of_forall_piLp_top (by positivity)
      fun _ _ y ↦ by simpa [rademacherMoment_two_eq_rademacherSecondMoment] using
        rademacherSecondMoment_le_two_rpow_mul_rademacherMoment hp0 hp1 y
  · have hbound := rademacherMoment_le_kahaneConst_mul hp0 two_pos (![1, 1] : Fin 2 → ℝ)
    rw [rademacherMoment_two_eq_rademacherSecondMoment,
      rademacherSecondMoment_fin_two_ones_eq_two_rpow_mul hp0] at hbound
    have hpos : 0 < rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) := by
      rw [rademacherMoment_fin_two_ones hp0]; positivity
    exact le_of_mul_le_mul_right hbound hpos

end LatalaOleszkiewiczKahane

/-! ### 3. Convex Norm Secant-Slope Inequality and Rademacher Contraction Principle -/

section SecantAndContraction

section ConvexNorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem convexOn_norm_add_smul (x y : E) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖x + t • y‖) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hcomb : x + (a * s + b * t) • y = a • (x + s • y) + b • (x + t • y) := by
    calc x + (a * s + b * t) • y = (a + b) • x + (a * s + b * t) • y := by rw [hab, one_smul]
      _ = a • (x + s • y) + b • (x + t • y) := by
          rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
  calc ‖x + (a * s + b * t) • y‖ = ‖a • (x + s • y) + b • (x + t • y)‖ := congrArg norm hcomb
    _ ≤ ‖a • (x + s • y)‖ + ‖b • (x + t • y)‖ := norm_add_le _ _
    _ = a * ‖x + s • y‖ + b * ‖x + t • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

theorem convexOn_norm_add_smul_rpow (x y : E) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖x + t • y‖ ^ p) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_norm_add_smul x y).2 (Set.mem_univ s) (Set.mem_univ t) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hrpow := Real.rpow_arith_mean_le_arith_mean_rpow ({0, 1} : Finset ℕ)
    (fun k ↦ if k = 0 then a else b) (fun k ↦ if k = 0 then ‖x + s • y‖ else ‖x + t • y‖)
    (fun k _ ↦ by split_ifs <;> assumption) (by simp [hab])
    (fun k _ ↦ by split_ifs <;> exact norm_nonneg _) hp
  simp only [sum_pair (by decide : (0 : ℕ) ≠ 1), ↓reduceIte] at hrpow
  exact (Real.rpow_le_rpow (norm_nonneg _) hconv (by linarith)).trans hrpow

theorem convexOn_sym_norm_add_smul_rpow (x y : E) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (‖x + t • y‖ ^ p + ‖x - t • y‖ ^ p) / 2) := by
  have h1 := convexOn_norm_add_smul_rpow x y hp
  have h2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖x - t • y‖ ^ p) := by
    simpa [sub_eq_add_neg, neg_smul] using convexOn_norm_add_smul_rpow x (-y) hp
  simpa [div_eq_inv_mul, smul_eq_mul] using (h1.add h2).smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)

/-- **Three-point secant-slope monotonicity for shifted norms.** -/
theorem norm_add_smul_secant_mono_three (x y : E) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (‖x + b • y‖ - ‖x + a • y‖) / (b - a) ≤ (‖x + c • y‖ - ‖x + a • y‖) / (c - a) ∧
      (‖x + c • y‖ - ‖x + a • y‖) / (c - a) ≤ (‖x + c • y‖ - ‖x + b • y‖) / (c - b) := by
  have hc := convexOn_norm_add_smul x y
  refine ⟨?_, ?_⟩
  · simpa [slope_def_field] using hc.secant_mono (Set.mem_univ a) (Set.mem_univ b)
      (Set.mem_univ c) hab.ne' (hab.trans hbc).ne' hbc.le
  · have h2 := hc.secant_mono (Set.mem_univ c) (Set.mem_univ a) (Set.mem_univ b)
      (hab.trans hbc).ne hbc.ne hab.le
    have hca : (‖x + a • y‖ - ‖x + c • y‖) / (a - c) =
        (‖x + c • y‖ - ‖x + a • y‖) / (c - a) := by
      field_simp [show a - c ≠ 0 by linarith, show c - a ≠ 0 by linarith]; ring
    have hcb : (‖x + b • y‖ - ‖x + c • y‖) / (b - c) =
        (‖x + c • y‖ - ‖x + b • y‖) / (c - b) := by
      field_simp [show b - c ≠ 0 by linarith, show c - b ≠ 0 by linarith]; ring
    change (‖x + a • y‖ - ‖x + c • y‖) / (a - c) ≤
      (‖x + b • y‖ - ‖x + c • y‖) / (b - c) at h2
    rwa [hca, hcb] at h2

/-- **Norm secant-slope inequality (`prop:blt-cnpr-secant`).** -/
theorem norm_add_smul_secant_mono (x y : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (‖x + s • y‖ - ‖x‖) / s ≤ (‖x + t • y‖ - ‖x‖) / t := by
  simpa [slope_def_field] using (convexOn_norm_add_smul x y).secant_mono (Set.mem_univ 0)
    (Set.mem_univ s) (Set.mem_univ t) hs.ne' (hs.trans_le hst).ne' hst

/-- **Symmetrized `p`-th power monotonicity (`1 ≤ p`).** Whenever `|s| ≤ |t|`,
`‖x + s • y‖ ^ p + ‖x - s • y‖ ^ p ≤ ‖x + t • y‖ ^ p + ‖x - t • y‖ ^ p`. -/
theorem sym_norm_add_smul_rpow_le_of_abs_le (x y : E) {p : ℝ} (hp : 1 ≤ p) {s t : ℝ}
    (hst : |s| ≤ |t|) :
    ‖x + s • y‖ ^ p + ‖x - s • y‖ ^ p ≤ ‖x + t • y‖ ^ p + ‖x - t • y‖ ^ p := by
  have hstep : ∀ {s' t' : ℝ}, 0 ≤ t' → |s'| ≤ t' →
      ‖x + s' • y‖ ^ p + ‖x - s' • y‖ ^ p ≤ ‖x + t' • y‖ ^ p + ‖x - t' • y‖ ^ p := by
    intro s' t' ht' hst'
    rcases eq_or_lt_of_le ht' with rfl | ht_pos
    · have hs0 : s' = 0 := abs_eq_zero.1 (le_antisymm hst' (abs_nonneg s'))
      subst hs0; rfl
    · set θ : ℝ := s' / t'
      have hθ_abs : |θ| ≤ 1 := by
        dsimp [θ]; rw [abs_div, abs_of_pos ht_pos, div_le_one ht_pos]; exact hst'
      have ha : 0 ≤ (1 + θ) / 2 := by linarith [(abs_le.1 hθ_abs).1]
      have hb : 0 ≤ (1 - θ) / 2 := by linarith [(abs_le.1 hθ_abs).2]
      have hab : (1 + θ) / 2 + (1 - θ) / 2 = 1 := by ring
      have hθt : θ * t' = s' := div_mul_cancel₀ s' ht_pos.ne'
      have h1 : x + s' • y = ((1 + θ) / 2) • (x + t' • y) + ((1 - θ) / 2) • (x - t' • y) := by
        rw [smul_add, smul_sub, smul_smul, smul_smul]
        have hx : ((1 + θ) / 2) • x + ((1 - θ) / 2) • x = x := by
          rw [← add_smul, hab, one_smul]
        have hy : ((1 + θ) / 2 * t') • y - ((1 - θ) / 2 * t') • y = s' • y := by
          rw [← sub_smul, show (1 + θ) / 2 * t' - (1 - θ) / 2 * t' = θ * t' by ring, hθt]
        conv_lhs => rw [← hx, ← hy]
        abel
      have h2 : x - s' • y = ((1 - θ) / 2) • (x + t' • y) + ((1 + θ) / 2) • (x - t' • y) := by
        rw [smul_add, smul_sub, smul_smul, smul_smul]
        have hx : ((1 - θ) / 2) • x + ((1 + θ) / 2) • x = x := by
          rw [← add_smul, add_comm ((1 - θ) / 2), hab, one_smul]
        have hy : ((1 - θ) / 2 * t') • y - ((1 + θ) / 2 * t') • y = -(s' • y) := by
          rw [← sub_smul, show (1 - θ) / 2 * t' - (1 + θ) / 2 * t' = -(θ * t') by ring, hθt,
            neg_smul]
        conv_lhs => rw [← hx, sub_eq_add_neg, ← hy]
        abel
      have hpow_mean (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab1 : a + b = 1) (u v : E) :
          ‖a • u + b • v‖ ^ p ≤ a * ‖u‖ ^ p + b * ‖v‖ ^ p := by
        have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans_eq
          (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0])
        have hrpow := Real.rpow_arith_mean_le_arith_mean_rpow ({0, 1} : Finset ℕ)
          (fun k ↦ if k = 0 then a else b) (fun k ↦ if k = 0 then ‖u‖ else ‖v‖)
          (fun k _ ↦ by split_ifs <;> assumption) (by simp [hab1])
          (fun k _ ↦ by split_ifs <;> exact norm_nonneg _) hp
        simp only [sum_pair (by decide : (0 : ℕ) ≠ 1), ↓reduceIte] at hrpow
        exact (Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)).trans hrpow
      have hp1 := hpow_mean _ _ ha hb hab (x + t' • y) (x - t' • y)
      have hp2 := hpow_mean _ _ hb ha ((add_comm ((1 - θ) / 2) ((1 + θ) / 2)).trans hab)
        (x + t' • y) (x - t' • y)
      rw [← h1] at hp1; rw [← h2] at hp2; linarith
  rcases le_total 0 t with ht | ht
  · exact hstep ht (by rwa [abs_of_nonneg ht] at hst)
  · have h' := hstep (neg_nonneg.2 ht) (by rwa [abs_of_nonpos ht] at hst)
    have hswap : ‖x + t • y‖ ^ p + ‖x - t • y‖ ^ p =
        ‖x + (-t) • y‖ ^ p + ‖x - (-t) • y‖ ^ p := by
      simp [neg_smul, sub_eq_add_neg, add_comm]
    rwa [← hswap] at h'

/-- **Symmetrized `p`-th power secant-slope inequality (`1 ≤ p`).** -/
theorem sym_norm_add_smul_rpow_secant_mono (x y : E) {p : ℝ} (hp : 1 ≤ p) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    ((‖x + s • y‖ ^ p + ‖x - s • y‖ ^ p) / 2 - ‖x‖ ^ p) / s ≤
      ((‖x + t • y‖ ^ p + ‖x - t • y‖ ^ p) / 2 - ‖x‖ ^ p) / t := by
  simpa [slope_def_field] using (convexOn_sym_norm_add_smul_rpow x y hp).secant_mono
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) hs.ne' (hs.trans_le hst).ne' hst

/-- **Symmetrized norm secant-slope inequality (`p = 1`).** -/
theorem sym_norm_add_smul_secant_mono (x y : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ((‖x + s • y‖ + ‖x - s • y‖) / 2 - ‖x‖) / s ≤
      ((‖x + t • y‖ + ‖x - t • y‖) / 2 - ‖x‖) / t := by
  simpa [Real.rpow_one] using sym_norm_add_smul_rpow_secant_mono x y le_rfl hs hst

end ConvexNorm

section ContractionPrinciple

private lemma expect_add_units_smul_rpow_le_of_abs_le_fin {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ∀ (n : ℕ) (x₀ : E) (a b : Fin n → ℝ) (y : Fin n → E),
      (∀ i, |a i| ≤ |b i|) →
      𝔼 ε : Fin n → ℤˣ, ‖x₀ + ∑ i, ε i • (a i • y i)‖ ^ p ≤
        𝔼 ε : Fin n → ℤˣ, ‖x₀ + ∑ i, ε i • (b i • y i)‖ ^ p
  | 0, _, _, _, _, _ => by simp
  | n + 1, x₀, a, b, y, hab => by
    have hsplit (c : Fin (n + 1) → ℝ) :
        (𝔼 ω : Fin (n + 1) → ℤˣ, ‖x₀ + ∑ i, ω i • (c i • y i)‖ ^ p) =
          𝔼 ε : Fin n → ℤˣ,
            (‖(x₀ + ∑ i, ε i • (c i.succ • y i.succ)) + c 0 • y 0‖ ^ p +
              ‖(x₀ + ∑ i, ε i • (c i.succ • y i.succ)) - c 0 • y 0‖ ^ p) / 2 := by
      rw [expect_fin_succ_units (fun i ↦ c i • y i) (fun v ↦ ‖x₀ + v‖ ^ p)]
      exact expect_congr rfl fun ε _ ↦ by congr 2 <;> congr 2 <;> abel
    rw [hsplit a, hsplit b]
    have hstep1 :
        𝔼 ε : Fin n → ℤˣ,
          (‖(x₀ + ∑ i, ε i • (a i.succ • y i.succ)) + a 0 • y 0‖ ^ p +
            ‖(x₀ + ∑ i, ε i • (a i.succ • y i.succ)) - a 0 • y 0‖ ^ p) / 2 ≤
        𝔼 ε : Fin n → ℤˣ,
          (‖(x₀ + ∑ i, ε i • (a i.succ • y i.succ)) + b 0 • y 0‖ ^ p +
            ‖(x₀ + ∑ i, ε i • (a i.succ • y i.succ)) - b 0 • y 0‖ ^ p) / 2 :=
      expect_le_expect fun ε _ ↦ div_le_div_of_nonneg_right
        (sym_norm_add_smul_rpow_le_of_abs_le (x₀ + ∑ i, ε i • (a i.succ • y i.succ)) (y 0)
          hp (hab 0)) zero_le_two
    have ih1 := expect_add_units_smul_rpow_le_of_abs_le_fin hp n (x₀ + b 0 • y 0)
      (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ y i.succ) (fun i ↦ hab i.succ)
    have ih2 := expect_add_units_smul_rpow_le_of_abs_le_fin hp n (x₀ - b 0 • y 0)
      (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ y i.succ) (fun i ↦ hab i.succ)
    have hrw1 (c : Fin (n + 1) → ℝ) (ε : Fin n → ℤˣ) :
        (x₀ + ∑ i, ε i • (c i.succ • y i.succ)) + b 0 • y 0 =
          (x₀ + b 0 • y 0) + ∑ i, ε i • (c i.succ • y i.succ) := by abel
    have hrw2 (c : Fin (n + 1) → ℝ) (ε : Fin n → ℤˣ) :
        (x₀ + ∑ i, ε i • (c i.succ • y i.succ)) - b 0 • y 0 =
          (x₀ - b 0 • y 0) + ∑ i, ε i • (c i.succ • y i.succ) := by abel
    refine hstep1.trans ?_
    simp_rw [← expect_div, expect_add_distrib, hrw1 a, hrw1 b, hrw2 a, hrw2 b]
    exact div_le_div_of_nonneg_right (add_le_add ih1 ih2) zero_le_two

/-- **Rademacher contraction principle (`1 ≤ p`).** -/
theorem rademacherMoment_smul_le_of_abs_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    {a b : ι → ℝ} (hab : ∀ i, |a i| ≤ |b i|) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ a i • y i) ≤
      rademacherMomentKhintchine p (fun i ↦ b i • y i) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let e := Fintype.equivFin ι
  have hfin := expect_add_units_smul_rpow_le_of_abs_le_fin hp (Fintype.card ι) (0 : E)
    (a ∘ e.symm) (b ∘ e.symm) (y ∘ e.symm) (fun i ↦ hab (e.symm i))
  simp only [zero_add] at hfin
  have ha : rademacherMomentKhintchine p (fun i ↦ a i • y i) ^ p =
      𝔼 ε : Fin (Fintype.card ι) → ℤˣ, ‖∑ i, ε i • ((a ∘ e.symm) i • (y ∘ e.symm) i)‖ ^ p := by
    rw [← rademacherMoment_comp_equiv_khintchine p e.symm (fun i ↦ a i • y i),
      rademacherMoment_rpow_khintchine hp0.ne']
    rfl
  have hb : rademacherMomentKhintchine p (fun i ↦ b i • y i) ^ p =
      𝔼 ε : Fin (Fintype.card ι) → ℤˣ, ‖∑ i, ε i • ((b ∘ e.symm) i • (y ∘ e.symm) i)‖ ^ p := by
    rw [← rademacherMoment_comp_equiv_khintchine p e.symm (fun i ↦ b i • y i),
      rademacherMoment_rpow_khintchine hp0.ne']
    rfl
  refine (Real.rpow_le_rpow_iff (rademacherMoment_nonneg_khintchine p _)
    (rademacherMoment_nonneg_khintchine p _) hp0).1 ?_
  rwa [ha, hb]

/-- **Unit-multiplier Rademacher contraction (`1 ≤ p`).** -/
theorem rademacherMoment_le_rademacherMoment_of_smul_le_one {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ a i • y i) ≤ rademacherMomentKhintchine p y := by
  simpa using rademacherMoment_smul_le_of_abs_le hp (b := fun _ ↦ (1 : ℝ))
    (fun i ↦ by simpa using ha i) y

/-- **Complex-multiplier Rademacher contraction (`1 ≤ p`, factor `2`).** -/
theorem rademacherMoment_complex_smul_le_two_mul {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ} (hp : 1 ≤ p)
    {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ c i • y i) ≤ 2 * rademacherMomentKhintchine p y := by
  let _ : NormedSpace ℝ E := RestrictScalars.normedSpace ℝ ℂ E
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsplit (i : ι) : c i • y i = (c i).re • y i + (c i).im • (Complex.I • y i) := by
    have hc_eq : c i = ((c i).re : ℂ) + ((c i).im : ℂ) * Complex.I := by
      simp [Complex.re_add_im]
    conv_lhs => rw [hc_eq]
    rw [add_smul, mul_smul]; rfl
  have htri : rademacherMomentKhintchine p (fun i ↦ c i • y i) ≤
      rademacherMomentKhintchine p (fun i ↦ (c i).re • y i) +
        rademacherMomentKhintchine p (fun i ↦ (c i).im • (Complex.I • y i)) := by
    rw [show (fun i ↦ c i • y i) = (fun i ↦ (c i).re • y i) +
      (fun i ↦ (c i).im • (Complex.I • y i)) from funext hsplit]
    exact rademacherMoment_add_le_hitczenko hp _ _
  have hre : rademacherMomentKhintchine p (fun i ↦ (c i).re • y i) ≤
      rademacherMomentKhintchine p y :=
    rademacherMoment_le_rademacherMoment_of_smul_le_one hp
      (fun i ↦ (Complex.abs_re_le_norm (c i)).trans (hc i)) y
  have him : rademacherMomentKhintchine p (fun i ↦ (c i).im • (Complex.I • y i)) ≤
      rademacherMomentKhintchine p y := by
    have h1 := rademacherMoment_le_rademacherMoment_of_smul_le_one hp
      (fun i ↦ (Complex.abs_im_le_norm (c i)).trans (hc i)) (fun i ↦ Complex.I • y i)
    rwa [rademacherMoment_smul_khintchine hp0 Complex.I y, Complex.norm_I, one_mul] at h1
  linarith

/-- **Sharpness counterexample for `p < 1` in the contraction principle.** -/
theorem not_rademacherMoment_half_contraction :
    ∃ (a b y : Fin 2 → ℝ), (∀ i, |a i| ≤ |b i|) ∧
      rademacherMomentKhintchine (1 / 2) (fun i ↦ b i • y i) <
        rademacherMomentKhintchine (1 / 2) (fun i ↦ a i • y i) := by
  refine ⟨![0, 1], ![1, 1], ![1, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hb : rademacherMomentKhintchine (1 / 2) (fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℝ) i •
      (![1, 1] : Fin 2 → ℝ) i) = 1 / 2 := by
    have heq : (fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℝ) i • (![1, 1] : Fin 2 → ℝ) i) = ![1, 1] := by
      ext i; fin_cases i <;> norm_num
    rw [heq, rademacherMoment_fin_two_ones (by norm_num)]; norm_num
  have ha : rademacherMomentKhintchine (1 / 2) (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i •
      (![1, 1] : Fin 2 → ℝ) i) = 1 := by
    have heq : (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i • (![1, 1] : Fin 2 → ℝ) i) = ![0, 1] := by
      ext i; fin_cases i <;> norm_num
    rw [heq, rademacherMoment_def_khintchine]
    have hterm (ε : Fin 2 → ℤˣ) :
        ‖∑ i : Fin 2, ε i • (![0, 1] : Fin 2 → ℝ) i‖ ^ (1 / 2 : ℝ) = 1 := by
      rw [Fin.sum_univ_two]
      rcases Int.units_eq_one_or (ε 1) with h | h <;> simp [h]
    rw [expect_congr rfl fun ε _ ↦ hterm ε, expect_const univ_nonempty, Real.one_rpow]
  rw [hb, ha]; norm_num

end ContractionPrinciple

end SecantAndContraction

end BanachLocalTheory
