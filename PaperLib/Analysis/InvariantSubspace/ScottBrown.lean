module

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.Compact.WeakSpace

/-!
# Scott Brown's Theorem on Essential Norms and Commutative Operator Algebras

This module proves Scott Brown's essential-norm functional-representation theorem for commutative
unital algebras of bounded linear operators on an infinite-dimensional complex Hilbert space `H`
via Lomonosov's compact-perturbation fixed-point method (Tychonoff's fixed-point theorem in the
weak topology on a norm ball together with weak-to-norm continuity of compact operators on bounded
sets), under standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.continuous_comp_toWeakSpace_symm_of_finiteDimensional`: every bounded linear
  operator of finite-dimensional range is weakly-to-norm continuous.
* `ContinuousLinearMap.exists_ne_zero_norm_inner_le_essentialNorm_of_commute`: **Scott Brown's
  theorem**. If `H` is an infinite-dimensional complex Hilbert space and `ℛ` is a commutative
  unital subalgebra of `H →L[ℂ] H`, then there exist nonzero vectors `x, y : H` such that
  `‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm` for all `R ∈ ℛ`.
* `ContinuousLinearMap.witness_scottBrown_lp2`,
  `ContinuousLinearMap.witness_scottBrown_finiteDim_counterexample`, and
  `ContinuousLinearMap.witness_scottBrown_nonCommutative_counterexample`: positive witness on
  `lp (fun _ : ℕ ↦ ℂ) 2` and sharpness witnesses for infinite-dimensionality and commutativity.

## References

* Rafa Espínola, Miguel Lacruz, *Applications of fixed point theorems in the theory of invariant
  subspaces*, arXiv:1210.5557 (2012) (source licensed under CC BY 3.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

section WeakContinuity

/-- A bounded linear operator with finite-dimensional range is weakly-to-norm continuous on the
entire space. -/
theorem continuous_comp_toWeakSpace_symm_of_finiteDimensional {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {R : E →L[𝕜] F} (hfin : FiniteDimensional 𝕜 (LinearMap.range R.toLinearMap)) :
    Continuous fun w : WeakSpace 𝕜 E ↦ R ((toWeakSpace 𝕜 E).symm w) := by
  let b := Module.finBasis 𝕜 (LinearMap.range R.toLinearMap)
  let Rr : E →L[𝕜] LinearMap.range R.toLinearMap :=
    R.codRestrict (LinearMap.range R.toLinearMap) fun x ↦ ⟨x, rfl⟩
  let f : Fin (Module.finrank 𝕜 (LinearMap.range R.toLinearMap)) → StrongDual 𝕜 E :=
    fun i ↦ (b.coord i).toContinuousLinearMap.comp Rr
  have hsum (x : E) : R x = ∑ i, f i x • (b i : F) := by
    have hrepr : ∑ i, b.repr (Rr x) i • b i = Rr x := b.sum_repr (Rr x)
    have hval := congrArg Subtype.val hrepr
    change (Rr x : F) = ∑ i, b.repr (Rr x) i • (b i : F)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hval.symm
  have heq : (fun w : WeakSpace 𝕜 E ↦ R ((toWeakSpace 𝕜 E).symm w)) =
      fun w : WeakSpace 𝕜 E ↦ ∑ i, f i ((toWeakSpace 𝕜 E).symm w) • (b i : F) := by
    funext w
    exact hsum _
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have heval : Continuous fun w : WeakSpace 𝕜 E ↦ f i ((toWeakSpace 𝕜 E).symm w) := by
    simpa only [WeakSpace.pairing_apply_apply] using
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) (f i)
  exact heval.smul continuous_const

end WeakContinuity

section ScottBrown

private lemma essentialNorm_sum_le {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (s : Finset ι) (f : ι → E →L[𝕜] F) :
    (∑ i ∈ s, f i).essentialNorm ≤ ∑ i ∈ s, (f i).essentialNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [essentialNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (essentialNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma exists_ne_zero_norm_inner_le_of_not_dense {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ℛ : Subalgebra ℂ (H →L[ℂ] H)} {x : H}
    (hnd : ¬ Dense {z : H | ∃ R ∈ ℛ, R.essentialNorm ≤ (1 / 16 : ℝ) ∧ R x = z}) :
    ∃ y : H, y ≠ 0 ∧ ∀ R ∈ ℛ, ‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm := by
  let : NormedSpace ℝ H := .restrictScalars ℝ ℂ H
  let : IsScalarTower ℝ ℂ H := .of_algebraMap_smul fun _ _ ↦ rfl
  let E : Set H := {z : H | ∃ R ∈ ℛ, R.essentialNorm ≤ (1 / 16 : ℝ) ∧ R x = z}
  have hE_zero : (0 : H) ∈ E := ⟨0, ℛ.zero_mem, by simp [essentialNorm_zero], rfl⟩
  have hE_conv : Convex ℝ E := by
    rintro _ ⟨R₁, hR₁, hR₁e, rfl⟩ _ ⟨R₂, hR₂, hR₂e, rfl⟩ a b ha hb hab
    refine ⟨(a : ℂ) • R₁ + (b : ℂ) • R₂,
      ℛ.add_mem (ℛ.smul_mem hR₁ _) (ℛ.smul_mem hR₂ _), ?_, ?_⟩
    · calc ((a : ℂ) • R₁ + (b : ℂ) • R₂).essentialNorm
          ≤ ((a : ℂ) • R₁).essentialNorm + ((b : ℂ) • R₂).essentialNorm :=
            essentialNorm_add_le _ _
        _ = a * R₁.essentialNorm + b * R₂.essentialNorm := by
            rw [essentialNorm_smul, essentialNorm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (1 / 16 : ℝ) + b * (1 / 16 : ℝ) := by gcongr
        _ = 1 / 16 := by linarith
    · change (algebraMap ℝ ℂ a) • R₁ x + (algebraMap ℝ ℂ b) • R₂ x = a • R₁ x + b • R₂ x
      simp only [algebraMap_smul]
  have hE_bal : ∀ (c : ℂ) (w : H), ‖c‖ ≤ 1 → w ∈ E → c • w ∈ E := by
    rintro c _ hc ⟨R, hR, hRe, rfl⟩
    refine ⟨c • R, ℛ.smul_mem hR c, ?_, rfl⟩
    calc (c • R).essentialNorm = ‖c‖ * R.essentialNorm := essentialNorm_smul c R
      _ ≤ 1 * (1 / 16 : ℝ) := mul_le_mul hc hRe (essentialNorm_nonneg R) zero_le_one
      _ = 1 / 16 := one_mul _
  have hne_univ : closure E ≠ Set.univ := by
    intro h
    exact hnd (dense_iff_closure_eq.mpr h)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : H, z₀ ∉ closure E := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨f, u, hK_lt, hu_lt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hE_conv.closure isClosed_closure hz₀
  have hu_pos : 0 < u := by
    have h0 := hK_lt 0 (subset_closure hE_zero)
    simpa only [map_zero, RCLike.zero_re] using h0
  have hf_bound : ∀ w ∈ E, ‖f w‖ ≤ u := by
    intro w hw
    by_cases hfw : f w = 0
    · simpa [hfw] using hu_pos.le
    · let c : ℂ := ((‖f w‖ : ℝ) : ℂ) / f w
      have hc_norm : ‖c‖ ≤ 1 := by
        simp only [c, norm_div, Complex.norm_real, norm_norm]
        rw [div_self (norm_ne_zero_iff.mpr hfw)]
      have hcw := hK_lt (c • w) (subset_closure (hE_bal c w hc_norm hw))
      have hfcw : f (c • w) = ((‖f w‖ : ℝ) : ℂ) := by
        simp only [map_smul, smul_eq_mul, c, div_mul_cancel₀ _ hfw]
      rw [hfcw, RCLike.re_to_complex, Complex.ofReal_re] at hcw
      exact hcw.le
  let g : StrongDual ℂ H := (((16 * u : ℝ)⁻¹ : ℝ) : ℂ) • f
  let y : H := (InnerProductSpace.toDual ℂ H).symm g
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hg0 : g = 0 := by
      have := congrArg (InnerProductSpace.toDual ℂ H) hy0
      simpa [y] using this
    have hf0 : f = 0 := by
      have hne0 : (((16 * u : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero (by positivity)
      exact (smul_eq_zero.mp hg0).resolve_left hne0
    have hz := hu_lt
    simp only [hf0, zero_apply, map_zero] at hz
    linarith
  have hy_eval : ∀ w ∈ E, ‖⟪y, w⟫_ℂ‖ ≤ 1 / 16 := by
    intro w hw
    rw [InnerProductSpace.toDual_symm_apply]
    calc ‖g w‖ = ‖(((16 * u : ℝ)⁻¹ : ℝ) : ℂ) * f w‖ := by simp [g]
      _ = (16 * u)⁻¹ * ‖f w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (16 * u)⁻¹ * u := mul_le_mul_of_nonneg_left (hf_bound w hw) (by positivity)
      _ = 1 / 16 := by field_simp
  refine ⟨y, hy_ne, fun R hR ↦ ?_⟩
  rcases eq_or_lt_of_le (essentialNorm_nonneg R) with h0 | hpos
  · rw [← h0]
    by_contra! hgt
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (16 * ‖⟪y, R x⟫_ℂ‖))
    let c : ℂ := ((N + 1 : ℕ) : ℂ)
    have hmem : c • R ∈ ℛ ∧ (c • R).essentialNorm ≤ (1 / 16 : ℝ) := by
      refine ⟨ℛ.smul_mem hR c, ?_⟩
      rw [essentialNorm_smul, ← h0, mul_zero]
      positivity
    have hle := hy_eval ((c • R) x) ⟨c • R, hmem.1, hmem.2, rfl⟩
    have hcalc : ‖⟪y, (c • R) x⟫_ℂ‖ = ((N : ℝ) + 1) * ‖⟪y, R x⟫_ℂ‖ := by
      simp only [smul_apply, inner_smul_right, norm_mul]
      congr 1
      have hc_eq : c = (((N : ℝ) + 1 : ℝ) : ℂ) := by
        simp only [c, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one]
      rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcalc] at hle
    have h1 : (1 : ℝ) / 16 < ((N : ℝ) + 1) * ‖⟪y, R x⟫_ℂ‖ := by
      have hmul := mul_lt_mul_of_pos_right (hN.trans (lt_add_one (N : ℝ))) hgt
      calc (1 : ℝ) / 16 = (1 / (16 * ‖⟪y, R x⟫_ℂ‖)) * ‖⟪y, R x⟫_ℂ‖ := by field_simp
        _ < ((N : ℝ) + 1) * ‖⟪y, R x⟫_ℂ‖ := hmul
    linarith
  · let c : ℝ := (1 / 16 : ℝ) / R.essentialNorm
    have hc_pos : 0 < c := by positivity
    have hmem : (c : ℂ) • R ∈ ℛ ∧ ((c : ℂ) • R).essentialNorm ≤ (1 / 16 : ℝ) := by
      refine ⟨ℛ.smul_mem hR _, ?_⟩
      rw [essentialNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      have hc_eq : c * R.essentialNorm = 1 / 16 := div_mul_cancel₀ _ hpos.ne'
      rw [hc_eq]
    have hle := hy_eval (((c : ℂ) • R) x) ⟨(c : ℂ) • R, hmem.1, hmem.2, rfl⟩
    have hcalc : ‖⟪y, ((c : ℂ) • R) x⟫_ℂ‖ = c * ‖⟪y, R x⟫_ℂ‖ := by
      simp only [smul_apply, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
    rw [hcalc] at hle
    calc ‖⟪y, R x⟫_ℂ‖ = (c * ‖⟪y, R x⟫_ℂ‖) / c := (mul_div_cancel_left₀ _ hc_pos.ne').symm
      _ ≤ (1 / 16 : ℝ) / c := div_le_div_of_nonneg_right hle hc_pos.le
      _ = R.essentialNorm := by simp [c]

/-- **Scott Brown's Theorem**: if `H` is an infinite-dimensional complex Hilbert space and `ℛ` is a
commutative unital subalgebra of `H →L[ℂ] H`, then there exist nonzero vectors `x, y : H` such that
`‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm` for all `R ∈ ℛ`. -/
theorem exists_ne_zero_norm_inner_le_essentialNorm_of_commute {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) {ℛ : Subalgebra ℂ (H →L[ℂ] H)}
    (hcomm : ∀ R ∈ ℛ, ∀ S ∈ ℛ, Commute R S) :
    ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ R ∈ ℛ, ‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm := by
  classical
  by_cases hnd : ∃ x : H, x ≠ 0 ∧
      ¬ Dense {z : H | ∃ R ∈ ℛ, R.essentialNorm ≤ (1 / 16 : ℝ) ∧ R x = z}
  · obtain ⟨x, hx, hnot⟩ := hnd
    obtain ⟨y, hy, hbound⟩ := exists_ne_zero_norm_inner_le_of_not_dense hnot
    exact ⟨x, y, hx, hy, hbound⟩
  · exfalso
    push Not at hnd
    have hnt : Nontrivial H := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hinf inferInstance
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
    let x₀ : H := (((2 / ‖u₀‖ : ℝ) : ℂ) • u₀)
    have hx₀_norm : ‖x₀‖ = 2 := by
      simp only [x₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg zero_le_two (norm_nonneg u₀))]
      exact div_mul_cancel₀ 2 (norm_ne_zero_iff.mpr hu₀)
    let B : Set H := Metric.closedBall x₀ 1
    have hx₀B : x₀ ∈ B := Metric.mem_closedBall_self zero_le_one
    have hB_ge_one : ∀ y ∈ B, 1 ≤ ‖y‖ := by
      intro y hy
      have hdy : ‖y - x₀‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
      have htri := norm_sub_norm_le x₀ y
      rw [norm_sub_rev, hx₀_norm] at htri
      linarith
    have hB_ne : ∀ y ∈ B, y ≠ 0 := fun y hy hy0 ↦ by
      have h1 := hB_ge_one y hy
      rw [hy0, norm_zero] at h1
      linarith
    have hB_dist : ∀ y ∈ B, ∀ z ∈ B, ‖y - z‖ ≤ 2 := by
      intro y hy z hz
      have h1 : dist y x₀ ≤ 1 := Metric.mem_closedBall.mp hy
      have h2 : dist z x₀ ≤ 1 := Metric.mem_closedBall.mp hz
      rw [← dist_eq_norm]
      calc dist y z ≤ dist y x₀ + dist z x₀ := dist_triangle_right y z x₀
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    let Bw : Set (WeakSpace ℂ H) := toWeakSpace ℂ H '' B
    have hBw_ne : Bw.Nonempty := ⟨toWeakSpace ℂ H x₀, x₀, hx₀B, rfl⟩
    have hBw_cpt : IsCompact Bw :=
      TauCeti.isCompact_toWeakSpace_closedBall
        (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := ℂ) (F := H)) x₀ 1
    let : NormedSpace ℝ H := .restrictScalars ℝ ℂ H
    let : IsScalarTower ℝ ℂ H := .of_algebraMap_smul fun _ _ ↦ rfl
    have hBw_conv : Convex ℝ Bw :=
      (convex_closedBall x₀ 1).linear_image ((toWeakSpace ℂ H).toLinearMap.restrictScalars ℝ)
    -- For every `y ∈ B`, find `R_y ∈ ℛ` with essential norm `≤ 1 / 16` mapping a weak
    -- neighborhood of `y` inside `B` into `B`.
    have hstep (y : B) : ∃ (R K : H →L[ℂ] H) (U : Set Bw),
        R ∈ ℛ ∧ R.essentialNorm ≤ (1 / 16 : ℝ) ∧ IsCompactOperator K ∧ ‖R - K‖ < (1 / 8 : ℝ) ∧
        IsOpen U ∧ (⟨toWeakSpace ℂ H y.val, y.val, y.property, rfl⟩ : Bw) ∈ U ∧
        ∀ w ∈ U, ‖R ((toWeakSpace ℂ H).symm w.val) - x₀‖ < 1 := by
      have hdy := hnd y.val (hB_ne y.val y.property)
      obtain ⟨z, hz, R, hR_mem, hRe, rfl⟩ :=
        hdy.inter_open_nonempty (Metric.ball x₀ (1 / 2)) Metric.isOpen_ball
          ⟨x₀, Metric.mem_ball_self (by norm_num)⟩
      have hRe_lt : R.essentialNorm < (1 / 8 : ℝ) := lt_of_le_of_lt hRe (by norm_num)
      obtain ⟨K, hK_cpt, hRK_lt⟩ := essentialNorm_lt_iff.mp hRe_lt
      have hK_cont : Continuous fun w : Bw ↦ K ((toWeakSpace ℂ H).symm w.val) :=
        continuousOn_iff_continuous_domRestrict.mp
          (hK_cpt.continuousOn_comp_toWeakSpace_symm_of_isBounded Metric.isBounded_closedBall)
      let U : Set Bw := {w : Bw | ‖K ((toWeakSpace ℂ H).symm w.val) - K y.val‖ < (1 / 4 : ℝ)}
      refine ⟨R, K, U, hR_mem, hRe, hK_cpt, hRK_lt,
        isOpen_lt (hK_cont.sub continuous_const).norm continuous_const,
        by simp [U], fun w hwU ↦ ?_⟩
      obtain ⟨v, hv, hv_eq⟩ := w.property
      have hv_coe : (toWeakSpace ℂ H).symm w.val = v := by
        rw [← hv_eq]
        exact (toWeakSpace ℂ H).symm_apply_apply v
      have hKv : ‖K v - K y.val‖ < (1 / 4 : ℝ) := by
        change ‖K ((toWeakSpace ℂ H).symm w.val) - K y.val‖ < (1 / 4 : ℝ) at hwU
        rwa [hv_coe] at hwU
      have hRv_y : ‖R v - R y.val‖ < (1 / 2 : ℝ) := by
        have hdiff : R v - R y.val = (R - K) (v - y.val) + (K v - K y.val) := by
          simp only [sub_apply, map_sub]
          abel_nf
        calc ‖R v - R y.val‖ = ‖(R - K) (v - y.val) + (K v - K y.val)‖ := by rw [hdiff]
          _ ≤ ‖(R - K) (v - y.val)‖ + ‖K v - K y.val‖ := norm_add_le _ _
          _ ≤ ‖R - K‖ * ‖v - y.val‖ + ‖K v - K y.val‖ := by
              gcongr
              exact (R - K).le_opNorm _
          _ < (1 / 8 : ℝ) * 2 + 1 / 4 := by
              have hle1 : ‖R - K‖ * ‖v - y.val‖ ≤ ‖R - K‖ * 2 :=
                mul_le_mul_of_nonneg_left (hB_dist v hv y.val y.property) (norm_nonneg _)
              have hlt1 : ‖R - K‖ * 2 < (1 / 8 : ℝ) * 2 := by gcongr
              linarith
          _ = 1 / 2 := by norm_num
      have hRy : ‖R y.val - x₀‖ < (1 / 2 : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [hv_coe]
      calc ‖R v - x₀‖ = ‖(R v - R y.val) + (R y.val - x₀)‖ := by abel_nf
        _ ≤ ‖R v - R y.val‖ + ‖R y.val - x₀‖ := norm_add_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hRv_y hRy
        _ = 1 := by norm_num
    choose R_of K_of U_of hR_mem hR_ess _ _ hU_open hU_mem hU_ball using hstep
    have : CompactSpace Bw := isCompact_iff_compactSpace.mp hBw_cpt
    have hcover : (Set.univ : Set Bw) ⊆ ⋃ y : B, U_of y := by
      intro w _
      obtain ⟨v, hv, hv_eq⟩ := w.property
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, by simpa [hv_eq] using hU_mem ⟨v, hv⟩⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U_of hU_open hcover
    let n : ℕ := s.card
    let e : s ≃ Fin n := s.equivFin
    let x_vec : Fin n → B := fun j ↦ (e.symm j).val
    let V_vec : Fin n → Set Bw := fun j ↦ U_of (x_vec j)
    have hV_open : ∀ j : Fin n, IsOpen (V_vec j) := fun j ↦ hU_open (x_vec j)
    have hV_cover : (Set.univ : Set Bw) ⊆ ⋃ j : Fin n, V_vec j := by
      intro w hw
      obtain ⟨y, hy_s, hy_U⟩ := Set.mem_iUnion₂.mp (hs hw)
      refine Set.mem_iUnion.mpr ⟨e ⟨y, hy_s⟩, ?_⟩
      simpa [V_vec, x_vec] using hy_U
    obtain ⟨f, hf_supp, hf_sum, hf_Icc, -⟩ :=
      exists_continuous_sum_one_of_isOpen_isCompact hV_open isCompact_univ hV_cover
    have : ContinuousSMul ℝ (WeakSpace ℂ H) := IsScalarTower.continuousSMul ℂ
    let Φ_sub : Bw → WeakSpace ℂ H := fun w ↦
      ∑ j : Fin n, (f j w : ℝ) • WeakSpace.map (R_of (x_vec j)) w.val
    have hΦ_sub_cont : Continuous Φ_sub :=
      continuous_finsetSum Finset.univ fun j _ ↦
        (f j).continuous.smul ((WeakSpace.map (R_of (x_vec j))).continuous.comp
          continuous_subtypeVal)
    let Φ : WeakSpace ℂ H → WeakSpace ℂ H := fun w ↦
      if hw : w ∈ Bw then Φ_sub ⟨w, hw⟩ else 0
    have hΦ_cont : ContinuousOn Φ Bw := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hrestrict : Bw.domRestrict Φ = Φ_sub := by
        funext w
        exact dite_eq_left w.property
      rwa [hrestrict]
    have hΦ_maps : Set.MapsTo Φ Bw Bw := by
      intro w hw
      have hΦ_eq : Φ w = Φ_sub ⟨w, hw⟩ := dite_eq_left hw
      rw [hΦ_eq]
      let y : H := (toWeakSpace ℂ H).symm w
      let Rw : H →L[ℂ] H := ∑ j : Fin n, ((f j ⟨w, hw⟩ : ℝ) : ℂ) • R_of (x_vec j)
      have hRw_eq : Φ_sub ⟨w, hw⟩ = toWeakSpace ℂ H (Rw y) := by
        simp only [Φ_sub, Rw, sum_apply, smul_apply, map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (algebraMap ℝ ℂ (f j ⟨w, hw⟩)) • toWeakSpace ℂ H (R_of (x_vec j) y) =
          (f j ⟨w, hw⟩ : ℝ) • WeakSpace.map (R_of (x_vec j)) w
        rw [algebraMap_smul]
        rfl
      rw [hRw_eq]
      refine ⟨Rw y, ?_, rfl⟩
      rw [show Rw y ∈ B ↔ ‖Rw y - x₀‖ ≤ 1 from by simp [B, Metric.mem_closedBall, dist_eq_norm]]
      have hf1 : ∑ j : Fin n, f j ⟨w, hw⟩ = 1 := by
        have := hf_sum (Set.mem_univ ⟨w, hw⟩)
        simpa using this
      have hsub : Rw y - x₀ = ∑ j : Fin n, ((f j ⟨w, hw⟩ : ℝ) : ℂ) • (R_of (x_vec j) y - x₀) := by
        have hf1c : ∑ j : Fin n, ((f j ⟨w, hw⟩ : ℝ) : ℂ) = 1 := by
          exact_mod_cast hf1
        calc Rw y - x₀ = (∑ j : Fin n, ((f j ⟨w, hw⟩ : ℝ) : ℂ) • R_of (x_vec j) y) -
              (∑ j : Fin n, ((f j ⟨w, hw⟩ : ℝ) : ℂ)) • x₀ := by simp [Rw, hf1c]
          _ = ∑ j : Fin n, ((f j ⟨w, hw⟩ : ℝ) : ℂ) • (R_of (x_vec j) y - x₀) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_sub]
      rw [hsub]
      calc ‖∑ j : Fin n, ((f j ⟨w, hw⟩ : ℝ) : ℂ) • (R_of (x_vec j) y - x₀)‖
          ≤ ∑ j : Fin n, ‖((f j ⟨w, hw⟩ : ℝ) : ℂ) • (R_of (x_vec j) y - x₀)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin n, f j ⟨w, hw⟩ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hnn : 0 ≤ f j ⟨w, hw⟩ := (hf_Icc j ⟨w, hw⟩).1
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
            by_cases hfj : f j ⟨w, hw⟩ = 0
            · simp [hfj]
            · have hsupp_mem : (⟨w, hw⟩ : Bw) ∈ V_vec j :=
                hf_supp j (subset_closure hfj)
              have hlt1 := hU_ball (x_vec j) ⟨w, hw⟩ hsupp_mem
              exact mul_le_of_le_one_right hnn hlt1.le
        _ = 1 := hf1
    let : LocallyConvexSpace ℝ (WeakSpace ℂ H) :=
      inferInstanceAs <| LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℂ H).flip)
    obtain ⟨wStar, hwStar, hfix⟩ := exists_isFixedPt_of_locallyConvexSpace
      hBw_ne hBw_cpt hBw_conv hΦ_cont hΦ_maps
    let y₀ : H := (toWeakSpace ℂ H).symm wStar
    have hy₀B : y₀ ∈ B := by
      obtain ⟨v, hv, rfl⟩ := hwStar
      simpa [y₀] using hv
    have hy₀_ne : y₀ ≠ 0 := hB_ne y₀ hy₀B
    let R : H →L[ℂ] H := ∑ j : Fin n, ((f j ⟨wStar, hwStar⟩ : ℝ) : ℂ) • R_of (x_vec j)
    have hR_in : R ∈ ℛ :=
      ℛ.sum_mem fun j _ ↦ ℛ.smul_mem (hR_mem (x_vec j)) _
    have hRy₀ : R y₀ = y₀ := by
      have hfix_val : Φ wStar = wStar := hfix.eq
      change (if hw : wStar ∈ Bw then Φ_sub ⟨wStar, hw⟩ else 0) = wStar at hfix_val
      rw [dite_eq_left hwStar] at hfix_val
      have htoW : Φ_sub ⟨wStar, hwStar⟩ = toWeakSpace ℂ H (R y₀) := by
        simp only [Φ_sub, R, sum_apply, smul_apply, map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (f j ⟨wStar, hwStar⟩ : ℝ) • WeakSpace.map (R_of (x_vec j)) wStar =
          (algebraMap ℝ ℂ (f j ⟨wStar, hwStar⟩)) • toWeakSpace ℂ H (R_of (x_vec j) y₀)
        rw [algebraMap_smul]
        rfl
      have hinj : toWeakSpace ℂ H (R y₀) = toWeakSpace ℂ H y₀ := by
        calc toWeakSpace ℂ H (R y₀) = Φ_sub ⟨wStar, hwStar⟩ := htoW.symm
          _ = wStar := hfix_val
          _ = toWeakSpace ℂ H y₀ := ((toWeakSpace ℂ H).apply_symm_apply wStar).symm
      exact (toWeakSpace ℂ H).injective hinj
    have hR_ess : R.essentialNorm ≤ (1 / 16 : ℝ) := by
      calc R.essentialNorm
          ≤ ∑ j : Fin n, (((f j ⟨wStar, hwStar⟩ : ℝ) : ℂ) • R_of (x_vec j)).essentialNorm :=
            essentialNorm_sum_le Finset.univ _
        _ = ∑ j : Fin n, f j ⟨wStar, hwStar⟩ * (R_of (x_vec j)).essentialNorm := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [essentialNorm_smul, Complex.norm_real,
              Real.norm_of_nonneg (hf_Icc j ⟨wStar, hwStar⟩).1]
        _ ≤ ∑ j : Fin n, f j ⟨wStar, hwStar⟩ * (1 / 16 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (hR_ess (x_vec j)) (hf_Icc j ⟨wStar, hwStar⟩).1
        _ = (∑ j : Fin n, f j ⟨wStar, hwStar⟩) * (1 / 16 : ℝ) := (Finset.sum_mul ..).symm
        _ = 1 / 16 := by
            have := hf_sum (Set.mem_univ ⟨wStar, hwStar⟩)
            simp only [Finset.sum_apply, Pi.one_apply] at this
            rw [this, one_mul]
    have hR_ne_id : R ≠ ContinuousLinearMap.id ℂ H := by
      intro hEq
      have hess1 : (ContinuousLinearMap.id ℂ H).essentialNorm = 1 := essentialNorm_id hinf
      rw [hEq, hess1] at hR_ess
      linarith
    let M : Submodule ℂ H := LinearMap.ker (R - ContinuousLinearMap.id ℂ H).toLinearMap
    have hM_closed : IsClosed (M : Set H) := by
      have heq : (M : Set H) = (R - ContinuousLinearMap.id ℂ H) ⁻¹' {0} := by
        ext z
        simp [M]
      rw [heq]
      exact isClosed_singleton.preimage (R - ContinuousLinearMap.id ℂ H).continuous
    have hM_top : M ≠ ⊤ := by
      intro htop
      apply hR_ne_id
      ext z
      have hzM : z ∈ M := by simp [htop]
      exact sub_eq_zero.mp (by simpa [M] using hzM)
    have hM_y₀ : y₀ ∈ M := by
      change (R - ContinuousLinearMap.id ℂ H) y₀ = 0
      simp [hRy₀]
    have hM_inv : ∀ S ∈ ℛ, ∀ z ∈ M, S z ∈ M := by
      intro S hS z hz
      have hRz : R z = z := sub_eq_zero.mp (by simpa [M] using hz)
      have hRS : R * S = S * R := (hcomm R hR_in S hS).eq
      change (R - ContinuousLinearMap.id ℂ H) (S z) = 0
      have hRSz : R (S z) = S (R z) := DFunLike.congr_fun hRS z
      simp [hRSz, hRz]
    have hE_sub : {z : H | ∃ S ∈ ℛ, S.essentialNorm ≤ (1 / 16 : ℝ) ∧ S y₀ = z} ⊆
        (M : Set H) := by
      rintro _ ⟨S, hS, _, rfl⟩
      exact hM_inv S hS y₀ hM_y₀
    have hclos_sub :
        closure {z : H | ∃ S ∈ ℛ, S.essentialNorm ≤ (1 / 16 : ℝ) ∧ S y₀ = z} ⊆ (M : Set H) :=
      closure_minimal hE_sub hM_closed
    rw [(hnd y₀ hy₀_ne).closure_eq] at hclos_sub
    exact hM_top (top_le_iff.mp (SetLike.coe_subset_coe.mp hclos_sub))

end ScottBrown

section Witnesses

private lemma not_finiteDimensional_lp2 :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective
    (Finsupp.linearCombination ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))
    lp.linearIndependent_single_one
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

/-- Positive witness for Scott Brown's theorem on `lp (fun _ : ℕ ↦ ℂ) 2`: the commutant
`Subalgebra.centralizer ℂ {T}` of the diagonal compact operator `T eₙ = 2⁻ⁿ eₙ` is commutative,
contains the non-scalar compact operator `T`, and admits nonzero vectors `x, y` satisfying
`‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm` for all `R` in the algebra. -/
theorem witness_scottBrown_lp2 :
    ∃ (ℛ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      T ∈ ℛ ∧ (∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ _) ∧
      (∀ R ∈ ℛ, ∀ S ∈ ℛ, Commute R S) ∧
      ∃ x y : lp (fun _ : ℕ ↦ ℂ) 2, x ≠ 0 ∧ y ≠ 0 ∧
        ∀ R ∈ ℛ, ‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(2⁻¹ : ℝ) ^ n, by positivity⟩
  have hc_anti : Antitone c := fun _ _ hmn ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  let d : lp (fun _ : ℕ ↦ ℂ) ∞ := lp.ofAntitone ℂ hc_anti
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  let ℛ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    Subalgebra.centralizer ℂ ({T} : Set _)
  have hT_mem : T ∈ ℛ := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rfl
  have hT_nonscalar : ∀ a : ℂ, T ≠ a • ContinuousLinearMap.id ℂ _ := by
    intro a ha
    have h0 := congrArg (fun S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      S (lp.single 2 0 1) 0) ha
    have h1 := congrArg (fun S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      S (lp.single 2 1 1) 1) ha
    simp only [T, lp.diagonalCLM_single, lp.single_apply_self, mul_one,
      smul_apply, id_apply, smul_eq_mul] at h0 h1
    rw [lp.ofAntitone_apply] at h0 h1
    change (((2⁻¹ : ℝ) ^ 0 : ℝ) : ℂ) = a at h0
    change (((2⁻¹ : ℝ) ^ 1 : ℝ) : ℂ) = a at h1
    norm_num at h0 h1
    rw [← h0] at h1
    norm_num at h1
  have hcomm : ∀ R ∈ ℛ, ∀ S ∈ ℛ, Commute R S := by
    have hdiag (R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (hR : R ∈ ℛ) (n : ℕ) :
        R (lp.single 2 n 1) = (R (lp.single 2 n 1) n) • lp.single 2 n 1 := by
      rw [Subalgebra.mem_centralizer_iff] at hR
      have hTR : T * R = R * T := hR T rfl
      ext k
      by_cases hk : k = n
      · subst hk
        simp
      · have heval := congrArg (fun S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
            S (lp.single 2 n 1) k) hTR
        have hTk : (T * R) (lp.single 2 n 1) k = d k * R (lp.single 2 n 1) k := by
          change T (R (lp.single 2 n 1)) k = d k * R (lp.single 2 n 1) k
          exact lp.diagonalCLM_apply d _ k
        have hRk : (R * T) (lp.single 2 n 1) k = d n * R (lp.single 2 n 1) k := by
          change R (T (lp.single 2 n 1)) k = d n * R (lp.single 2 n 1) k
          have hTn : T (lp.single 2 n 1) = d n • lp.single 2 n 1 := by
            ext m
            by_cases hm : m = n <;> simp [T, hm, lp.single_apply]
          rw [hTn, map_smul]
          rfl
        rw [hTk, hRk] at heval
        have hdk_ne : d k ≠ d n := by
          intro hd_eq
          apply hk
          have hreal : (2⁻¹ : ℝ) ^ k = (2⁻¹ : ℝ) ^ n := by
            have hc_eq : c k = c n := by
              simpa [d, lp.ofAntitone_apply] using congrArg Complex.re hd_eq
            exact congrArg NNReal.toReal hc_eq
          exact (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 2⁻¹)
            (by norm_num : (2⁻¹ : ℝ) < 1)).injective hreal
        have hzero : (d k - d n) * R (lp.single 2 n 1) k = 0 := by
          linear_combination heval
        have hRk0 : R (lp.single 2 n 1) k = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hdk_ne)
        simp [hRk0, lp.single_apply, hk]
    intro R hR S hS
    apply ContinuousLinearMap.ext
    intro x
    have hsingle (n : ℕ) (a : ℂ) :
        (R * S) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n a) =
          (S * R) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n a) := by
      have hha : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n a =
          a • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
        ext m
        by_cases hm : m = n <;> simp [hm, lp.single_apply]
      rw [hha, map_smul, map_smul]
      congr 1
      let r := R (lp.single 2 n 1) n
      let t := S (lp.single 2 n 1) n
      have hR1 : R (lp.single 2 n 1) = r • lp.single 2 n 1 := hdiag R hR n
      have hS1 : S (lp.single 2 n 1) = t • lp.single 2 n 1 := hdiag S hS n
      calc (R * S) (lp.single 2 n 1) = R (S (lp.single 2 n 1)) := rfl
        _ = R (t • lp.single 2 n 1) := by rw [hS1]
        _ = t • (r • lp.single 2 n 1) := by rw [map_smul, hR1]
        _ = r • (t • lp.single 2 n 1) := by rw [smul_smul, smul_smul, mul_comm]
        _ = S (r • lp.single 2 n 1) := by rw [map_smul, hS1]
        _ = (S * R) (lp.single 2 n 1) := by rw [← hR1]; rfl
    have hsum : HasSum (fun n ↦ lp.single 2 n (x n)) x :=
      lp.hasSum_single (by norm_num) x
    have hRS : HasSum (fun n ↦ (R * S) (lp.single 2 n (x n))) ((R * S) x) :=
      hsum.map (R * S) (R * S).continuous
    have hSR : HasSum (fun n ↦ (S * R) (lp.single 2 n (x n))) ((S * R) x) :=
      hsum.map (S * R) (S * R).continuous
    have hfun : (fun n ↦ (R * S) (lp.single 2 n (x n))) =
        fun n ↦ (S * R) (lp.single 2 n (x n)) := funext fun n ↦ hsingle n (x n)
    rw [hfun] at hRS
    exact hRS.unique hSR
  exact ⟨ℛ, T, not_finiteDimensional_lp2, hT_mem, hT_nonscalar, hcomm,
    exists_ne_zero_norm_inner_le_essentialNorm_of_commute not_finiteDimensional_lp2 hcomm⟩

/-- Sharpness witness for infinite-dimensionality: on the one-dimensional complex Hilbert space
`ℂ`, `⊤ : Subalgebra ℂ (ℂ →L[ℂ] ℂ)` is commutative, yet every `R ∈ ⊤` is compact (`essentialNorm`
`0`) while `‖⟪y, (1 : ℂ →L[ℂ] ℂ) x⟫_ℂ‖ = ‖y‖ * ‖x‖ > 0` for all `x, y ≠ 0`. -/
theorem witness_scottBrown_finiteDim_counterexample :
    (∀ R ∈ (⊤ : Subalgebra ℂ (ℂ →L[ℂ] ℂ)), ∀ S ∈ (⊤ : Subalgebra ℂ (ℂ →L[ℂ] ℂ)), Commute R S) ∧
      ¬ ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧
        ∀ R ∈ (⊤ : Subalgebra ℂ (ℂ →L[ℂ] ℂ)), ‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm := by
  refine ⟨fun R _ S _ ↦ ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro z
    have hlin (T : ℂ →L[ℂ] ℂ) (w : ℂ) : T w = w * T 1 := by
      calc T w = T (w • (1 : ℂ)) := by simp [smul_eq_mul]
        _ = w • T 1 := map_smul T w 1
        _ = w * T 1 := smul_eq_mul w (T 1)
    change R (S z) = S (R z)
    rw [hlin S z, hlin R (z * S 1), hlin R z, hlin S (z * R 1)]
    ring
  · rintro ⟨x, y, hx, hy, hbound⟩
    have h1_cpt : IsCompactOperator (1 : ℂ →L[ℂ] ℂ) :=
      isCompactOperator_of_locallyCompactSpace_dom _
    have h1_ess : (1 : ℂ →L[ℂ] ℂ).essentialNorm = 0 :=
      essentialNorm_eq_zero_of_isCompactOperator h1_cpt
    have hle := hbound 1 trivial
    rw [h1_ess] at hle
    change ‖⟪y, x⟫_ℂ‖ ≤ 0 at hle
    have hpos : 0 < ‖⟪y, x⟫_ℂ‖ := by
      rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj]
      exact mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    linarith

/-- Sharpness witness for commutativity: on the infinite-dimensional complex Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`, the full algebra `⊤` fails commutativity and fails the essential-norm
bound for every pair of nonzero vectors `x, y` (tested against the compact rank-one operator
`z ↦ ⟪x, z⟫_ℂ • y`). -/
theorem witness_scottBrown_nonCommutative_counterexample :
    ¬ (∀ R ∈ (⊤ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)),
        ∀ S ∈ (⊤ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)),
          Commute R S) ∧
      ¬ ∃ x y : lp (fun _ : ℕ ↦ ℂ) 2, x ≠ 0 ∧ y ≠ 0 ∧
        ∀ R ∈ (⊤ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)),
          ‖⟪y, R x⟫_ℂ‖ ≤ R.essentialNorm := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · let e₀ : H := lp.single 2 0 1
    let e₁ : H := lp.single 2 1 1
    let R : H →L[ℂ] H := (InnerProductSpace.toDualMap ℂ H e₀).smulRight e₁
    let S : H →L[ℂ] H := (InnerProductSpace.toDualMap ℂ H e₁).smulRight e₀
    have hRS := DFunLike.congr_fun (hcomm R trivial S trivial).eq e₁
    have hS1 : S e₁ = e₀ := by
      simp only [S, smulRight_apply, InnerProductSpace.toDualMap_apply_apply]
      have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
        dsimp [e₁]
        rw [lp.inner_single_left, lp.single_apply_self, RCLike.inner_apply]
        simp
      rw [h11, one_smul]
    have hR0 : R e₀ = e₁ := by
      simp only [R, smulRight_apply, InnerProductSpace.toDualMap_apply_apply]
      have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by
        dsimp [e₀]
        rw [lp.inner_single_left, lp.single_apply_self, RCLike.inner_apply]
        simp
      rw [h00, one_smul]
    have hR1 : R e₁ = 0 := by
      simp only [R, smulRight_apply, InnerProductSpace.toDualMap_apply_apply]
      have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by
        dsimp [e₀, e₁]
        rw [lp.inner_single_left, lp.single_apply]
        simp
      rw [h01, zero_smul]
    have hRS_eq : (R * S) e₁ = e₁ := by
      change R (S e₁) = e₁
      rw [hS1, hR0]
    have hSR_eq : (S * R) e₁ = 0 := by
      change S (R e₁) = 0
      rw [hR1, map_zero]
    have h0 := congrArg (fun v : H ↦ v 1) hRS
    rw [hRS_eq, hSR_eq] at h0
    simp [H, e₁] at h0
  · rintro ⟨x, y, hx, hy, hbound⟩
    let f : StrongDual ℂ H := InnerProductSpace.toDualMap ℂ H x
    let R : H →L[ℂ] H := f.smulRight y
    have hR_cpt : IsCompactOperator R := by
      have h1 : IsCompactOperator ((ContinuousLinearMap.id ℂ ℂ).smulRight y) :=
        isCompactOperator_of_locallyCompactSpace_rng _
      have hEq : R = ((ContinuousLinearMap.id ℂ ℂ).smulRight y).comp f :=
        ContinuousLinearMap.ext fun z ↦ by simp [R]
      rw [hEq]
      exact h1.comp_clm f
    have hR_ess : R.essentialNorm = 0 := essentialNorm_eq_zero_of_isCompactOperator hR_cpt
    have hle := hbound R trivial
    rw [hR_ess] at hle
    have hinner : ⟪y, R x⟫_ℂ = ⟪x, x⟫_ℂ * ⟪y, y⟫_ℂ := by
      simp [R, f, inner_smul_right]
    have hpos : 0 < ‖⟪y, R x⟫_ℂ‖ := by
      rw [hinner, norm_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      simp only [Complex.coe_algebraMap, Complex.norm_real, norm_pow, norm_norm]
      positivity
    linarith

end Witnesses

end ContinuousLinearMap
