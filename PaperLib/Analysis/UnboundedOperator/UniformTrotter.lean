/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.Finite
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Uniform Trotter–Kato Unitary Convergence on Compact Sets and Norm-Convergence Failure

Quantitative domain-orbit Lipschitz bounds for projection-valued unitary groups, the uniform
Trotter–Kato theorem on compact subsets of time and state space (Reed & Simon, *Methods of Modern
Mathematical Physics*, Vol. I, Theorem VIII.21), Duhamel convolution stability on compact time
intervals, and an explicit $\ell^2(\mathbb{N}, \mathbb{C})$ rank-one diagonal counterexample
showing that norm-resolvent convergence does not imply operator-norm unitary convergence
(Reed & Simon, Vol. I, Problem VIII.29), all proved under standard Lean axioms:

1. **PVM Unitary-Group Continuity & Second-Moment Lipschitz Bounds**: symbol-integral norm identity,
   interval integrability of retarded unitary orbits, general PVM second-moment Lipschitz bound,
   domain-orbit Lipschitz continuity `‖U_A(t) u - U_A(s) u‖ ≤ |t - s| * ‖A u‖`, and exact
   eigenvector phase evolution.
2. **Uniform Trotter–Kato Theorem on Compact Sets**: uniform convergence over compact time sets
   $K \subseteq \mathbb{R}$ and compact state sets $S \subseteq H$ from strong resolvent
   convergence at $-i$ or any common resolvent point $z_0$, guarded supremum formulations on
   $K \times S$ and $[a, b]$, and uniform Duhamel interval-integral convergence on $[0, b]$.
3. **Failure of Operator-Norm Unitary Convergence**: explicit self-adjoint diagonal operators
   $T_n, T_0$ on $\ell^2(\mathbb{N}, \mathbb{C})$ converging in norm-resolvent sense at $-i$ while
   satisfying $\|U_{T_n}(\pi) - U_{T_0}(\pi)\| = 2$ for every $n \in \mathbb{N}$.

## Main declarations

* `TauCeti.ProjValMeasure`: `norm_integral_expISymbol_apply`,
  `intervalIntegrable_pvmUnitaryGroup_neg_sub`, `norm_pvmUnitaryGroup_sub_le_of_integrable_sq`.
* `LinearPMap`: `norm_pvmUnitaryGroup_realSpectralPVM_sub_le`,
  `lipschitzWith_pvmUnitaryGroup_realSpectralPVM_apply`,
  `pvmUnitaryGroup_realSpectralPVM_apply_of_apply_eq_smul`,
  `tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent`,
  `tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent_at`,
  `tendsto_sSup_pvmUnitaryGroup_sub_of_tendsto_resolvent`,
  `tendsto_sSup_pvmUnitaryGroup_sub_of_tendsto_resolvent_at`,
  `tendsto_sSup_Icc_pvmUnitaryGroup_sub_of_tendsto_resolvent`,
  `tendsto_sSup_Icc_pvmUnitaryGroup_neg_sub_of_tendsto_resolvent`,
  `tendsto_sSup_Icc_pvmUnitaryGroup_neg_sub_of_tendsto_resolvent_at`,
  `tendsto_uniform_intervalIntegral_pvmUnitaryGroup_sub`,
  `tendsto_uniform_intervalIntegral_pvmUnitaryGroup_sub_at`,
  `tendsto_sSup_duhamel_pvmUnitaryGroup_of_tendsto_resolvent`,
  `exists_tendsto_norm_resolvent_norm_pvmUnitaryGroup_sub_eq_two`.

## References

* N. Dugandžija, A. Michelangeli, I. Vojnović, *Generalised solutions to linear and non-linear
  Schrödinger-type equations with point defect: Colombeau and non-Colombeau regimes*,
  arXiv:2209.07207 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### Section 1: PVM Unitary-Group Continuity and Domain-Orbit Lipschitz Bounds -/

namespace TauCeti.ProjValMeasure

section PVMUnitaryBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp]
theorem norm_integral_expISymbol_apply (P : ProjValMeasure ℝ H) (t : ℝ) (x : H) :
    ‖P.integral (expISymbol t) x‖ = ‖x‖ := by
  rw [← pvmUnitaryGroup_apply]
  exact (isUnitary_pvmUnitaryGroup P).norm_map t x

/-- Retarded unitary integrand `s ↦ pvmUnitaryGroup P (-(t - s)) (f s)` is interval-integrable on
`0..t` whenever `0 ≤ t` and `f` is continuous on `Set.Icc 0 t`. -/
theorem intervalIntegrable_pvmUnitaryGroup_neg_sub (P : ProjValMeasure ℝ H)
    {t : ℝ} (ht0 : 0 ≤ t) {f : ℝ → H} (hf : ContinuousOn f (Set.Icc 0 t)) :
    IntervalIntegrable (fun s : ℝ ↦ pvmUnitaryGroup P (-(t - s)) (f s)) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ht0]
  exact (pvmUnitaryGroup P).continuous_uncurry.comp_continuousOn
    (((continuous_const.sub continuous_id).neg.continuousOn).prodMk hf)

private lemma norm_expISymbol_sub_le (t s x : ℝ) :
    ‖(expISymbol t - expISymbol s) x‖ ≤ |t - s| * |x| := by
  rw [_root_.sub_apply, expISymbol_apply, expISymbol_apply]
  have hfac : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
      Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) =
      (Complex.exp (Complex.I * (((t - s) * x : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 1 <;> exact congrArg Complex.exp (by push_cast; ring)
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs, abs_mul])

/-- **Second-moment Lipschitz bound for PVM unitary groups**: if `x ↦ x ^ 2` is integrable with
respect to `P.diag ξ`, then `s ↦ pvmUnitaryGroup P s ξ` is Lipschitz with constant
`Real.sqrt (∫ x, x ^ 2 ∂(P.diag ξ))`. -/
theorem norm_pvmUnitaryGroup_sub_le_of_integrable_sq (P : ProjValMeasure ℝ H) {ξ : H}
    (hξ : Integrable (fun x : ℝ ↦ x ^ 2) (P.diag ξ)) (t s : ℝ) :
    ‖pvmUnitaryGroup P t ξ - pvmUnitaryGroup P s ξ‖ ≤
      |t - s| * Real.sqrt (∫ x : ℝ, x ^ 2 ∂(P.diag ξ)) := by
  have hsub : pvmUnitaryGroup P t ξ - pvmUnitaryGroup P s ξ =
      P.integral (expISymbol t - expISymbol s) ξ := by
    rw [pvmUnitaryGroup_apply, pvmUnitaryGroup_apply, map_sub, _root_.sub_apply]
  have hI_nonneg : 0 ≤ ∫ x : ℝ, x ^ 2 ∂(P.diag ξ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : ‖pvmUnitaryGroup P t ξ - pvmUnitaryGroup P s ξ‖ ^ 2 ≤
      (|t - s| * Real.sqrt (∫ x : ℝ, x ^ 2 ∂(P.diag ξ))) ^ 2 := by
    rw [hsub, P.norm_sq_integral_apply, mul_pow, sq_abs, Real.sq_sqrt hI_nonneg,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hξ.const_mul ((t - s) ^ 2)) (Filter.Eventually.of_forall fun x ↦ ?_)
    calc ‖(expISymbol t - expISymbol s) x‖ ^ 2
        ≤ (|t - s| * |x|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_expISymbol_sub_le t s x) 2
      _ = (t - s) ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end PVMUnitaryBounds

end TauCeti.ProjValMeasure

namespace LinearPMap

open TauCeti TauCeti.ProjValMeasure

section DomainOrbitLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Domain-orbit Lipschitz continuity of `pvmUnitaryGroup`**: for any self-adjoint operator
`A : H →ₗ.[ℂ] H`, domain vector `u : A.domain`, and times `t s : ℝ`,
`‖U_A(t) u - U_A(s) u‖ ≤ |t - s| * ‖A u‖`. -/
theorem norm_pvmUnitaryGroup_realSpectralPVM_sub_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (u : A.domain) (t s : ℝ) :
    ‖pvmUnitaryGroup (A.realSpectralPVM hA) t (u : H) -
      pvmUnitaryGroup (A.realSpectralPVM hA) s (u : H)‖ ≤ |t - s| * ‖A u‖ := by
  have hint := (mem_domain_iff_integrable_sq_realSpectralPVM hA (u : H)).mp u.property
  refine (norm_pvmUnitaryGroup_sub_le_of_integrable_sq (A.realSpectralPVM hA) hint t s).trans ?_
  rw [← norm_sq_apply_eq_integral_realSpectralPVM hA u, Real.sqrt_sq (norm_nonneg (A u))]

/-- The unitary orbit `t ↦ pvmUnitaryGroup (A.realSpectralPVM hA) t u` of a domain vector
`u : A.domain` is `‖A u‖₊`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_pvmUnitaryGroup_realSpectralPVM_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (u : A.domain) :
    LipschitzWith ‖A u‖₊ (fun t : ℝ ↦ pvmUnitaryGroup (A.realSpectralPVM hA) t (u : H)) :=
  lipschitzWith_iff_norm_sub_le.mpr fun t s ↦ by
    rw [Real.norm_eq_abs, coe_nnNorm, mul_comm]
    exact norm_pvmUnitaryGroup_realSpectralPVM_sub_le hA u t s

/-- **Eigenvector phase evolution under `pvmUnitaryGroup`**: if `A u = lam • u` for `lam : ℝ` and
`u : A.domain`, then `pvmUnitaryGroup (A.realSpectralPVM hA) t u = exp (i t lam) • u`. -/
theorem pvmUnitaryGroup_realSpectralPVM_apply_of_apply_eq_smul {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {u : A.domain} {lam : ℝ} (hu : A u = (lam : ℂ) • (u : H)) (t : ℝ) :
    pvmUnitaryGroup (A.realSpectralPVM hA) t (u : H) =
      Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) • (u : H) := by
  set B : H →ₗ.[ℂ] H := A.subScalar (lam : ℂ)
  have hB : IsSelfAdjoint B := isSelfAdjoint_subScalar_ofReal hA lam
  have huB_mem : (u : H) ∈ B.domain := by
    rw [show B.domain = A.domain from subScalar_domain A (lam : ℂ)]
    exact u.property
  have hBu_zero : B ⟨(u : H), huB_mem⟩ = 0 := by
    rw [show B ⟨(u : H), huB_mem⟩ = A u - (lam : ℂ) • (u : H) from
      subScalar_apply A (lam : ℂ) ⟨(u : H), huB_mem⟩]
    exact sub_eq_zero.mpr hu
  have hUB : pvmUnitaryGroup (B.realSpectralPVM hB) t (u : H) = (u : H) := by
    have hlip := norm_pvmUnitaryGroup_realSpectralPVM_sub_le hB ⟨(u : H), huB_mem⟩ t 0
    rw [hBu_zero, norm_zero, mul_zero, (pvmUnitaryGroup _).map_zero_apply] at hlip
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hlip (norm_nonneg _)))
  have hshift := pvmUnitaryGroup_realSpectralPVM_subScalar_ofReal hA lam t (u : H)
  change pvmUnitaryGroup (B.realSpectralPVM hB) t (u : H) = _ at hshift
  rw [hUB] at hshift
  calc pvmUnitaryGroup (A.realSpectralPVM hA) t (u : H)
      = (Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) •
          pvmUnitaryGroup (A.realSpectralPVM hA) t (u : H) := by
        rw [← Complex.exp_add, show Complex.I * (t : ℂ) * (lam : ℂ) +
          -Complex.I * (t : ℂ) * (lam : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
    _ = Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) • (u : H) := by
        rw [mul_smul, ← hshift]

end DomainOrbitLipschitz

/-! ### Section 2: Uniform Trotter–Kato Theorem on Compact Sets and Duhamel Stability -/

section UniformTrotterKato

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_uniform_pvmUnitaryGroup_point {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    {K : Set ℝ} (hK : IsCompact K) (x : H) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ K,
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x‖ < ε := by
  intro ε hε
  obtain ⟨u_val, hu_mem, hxu⟩ :=
    Metric.mem_closure_iff.mp (hT₀.dense_domain x) (ε / 8) (by positivity)
  rw [dist_eq_norm] at hxu
  let u : T₀.domain := ⟨u_val, hu_mem⟩
  let y : H := (-Complex.I) • (u : H) - T₀ u
  have hu_eq : (u : H) = T₀.resolvent (-Complex.I) y :=
    (resolvent_smul_sub_apply hT₀.neg_I_mem_continuousResolventSet u).symm
  let v : α → H := fun i ↦ (T i).resolvent (-Complex.I) y
  have hv_mem (i : α) : v i ∈ (T i).domain :=
    resolvent_mem_domain (hT i).neg_I_mem_continuousResolventSet y
  have hv_tendsto : Tendsto v l (𝓝 (u : H)) := hu_eq ▸ hres y
  have hTv_eq (i : α) : (T i) ⟨v i, hv_mem i⟩ = (-Complex.I) • v i - y :=
    apply_resolvent (hT i).neg_I_mem_continuousResolventSet y
  have hTu_eq : (-Complex.I) • (u : H) - y = T₀ u := by simp [y]
  have hTv_tendsto : Tendsto (fun i ↦ (T i) ⟨v i, hv_mem i⟩) l (𝓝 (T₀ u)) := by
    simp_rw [hTv_eq]
    exact hTu_eq ▸ ((hv_tendsto.const_smul (-Complex.I)).sub tendsto_const_nhds)
  let L : ℝ := 2 * ‖T₀ u‖ + 1
  have hL_pos : 0 < L := by positivity
  let δ : ℝ := ε / (4 * L)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨F, _, hF_cov⟩ :=
    hK.elim_nhds_subcover (fun s ↦ Metric.ball s δ) fun s _ ↦ Metric.ball_mem_nhds s hδ_pos
  have hev_v : ∀ᶠ i in l, ‖v i - (u : H)‖ < ε / 8 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hv_tendsto (ε / 8) (by positivity)
  have hev_Tv : ∀ᶠ i in l, ‖(T i) ⟨v i, hv_mem i⟩‖ < ‖T₀ u‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hTv_tendsto 1 zero_lt_one] with i hi
    rw [dist_eq_norm] at hi
    linarith [norm_sub_norm_le ((T i) ⟨v i, hv_mem i⟩) (T₀ u)]
  have hev_F : ∀ᶠ i in l, ∀ s ∈ F,
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) s (u : H) -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) s (u : H)‖ < ε / 4 := by
    refine (Filter.eventually_all_finset F).mpr fun s _ ↦ ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      (tendsto_pvmUnitaryGroup_of_tendsto_resolvent hT hT₀ hres s (u : H)) (ε / 4) (by positivity)
  filter_upwards [hev_v, hev_Tv, hev_F] with i hvi hTvi hFi t htK
  obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hF_cov htK)
  rw [Metric.mem_ball, Real.dist_eq] at hts
  let U_i := pvmUnitaryGroup ((T i).realSpectralPVM (hT i))
  let U_0 := pvmUnitaryGroup (T₀.realSpectralPVM hT₀)
  have h1 : ‖U_i t x - U_i t (v i)‖ < ε / 4 := by
    rw [← (U_i t).map_sub, (isUnitary_pvmUnitaryGroup _).norm_map]
    calc ‖x - v i‖ ≤ ‖x - (u : H)‖ + ‖(u : H) - v i‖ :=
          norm_sub_le_norm_sub_add_norm_sub x (u : H) (v i)
      _ = ‖x - (u : H)‖ + ‖v i - (u : H)‖ := by rw [norm_sub_rev (u : H)]
      _ < ε / 8 + ε / 8 := add_lt_add hxu hvi
      _ = ε / 4 := by ring
  have h2 : ‖(U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H))‖ < ε / 4 := by
    have hsplit : (U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H)) =
        (U_i t (v i) - U_i s (v i)) - (U_0 t (u : H) - U_0 s (u : H)) := by abel
    rw [hsplit]
    calc ‖(U_i t (v i) - U_i s (v i)) - (U_0 t (u : H) - U_0 s (u : H))‖
        ≤ ‖U_i t (v i) - U_i s (v i)‖ + ‖U_0 t (u : H) - U_0 s (u : H)‖ := norm_sub_le _ _
      _ ≤ |t - s| * ‖(T i) ⟨v i, hv_mem i⟩‖ + |t - s| * ‖T₀ u‖ :=
          add_le_add (norm_pvmUnitaryGroup_realSpectralPVM_sub_le (hT i) ⟨v i, hv_mem i⟩ t s)
            (norm_pvmUnitaryGroup_realSpectralPVM_sub_le hT₀ u t s)
      _ ≤ |t - s| * L := by
          have hsum : ‖(T i) ⟨v i, hv_mem i⟩‖ + ‖T₀ u‖ ≤ L := by dsimp [L]; linarith
          calc |t - s| * ‖(T i) ⟨v i, hv_mem i⟩‖ + |t - s| * ‖T₀ u‖
              = |t - s| * (‖(T i) ⟨v i, hv_mem i⟩‖ + ‖T₀ u‖) := (mul_add _ _ _).symm
            _ ≤ |t - s| * L := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ < δ * L := mul_lt_mul_of_pos_right hts hL_pos
      _ = ε / 4 := by dsimp [δ]; field_simp [hL_pos.ne']
  have h3 : ‖U_i s (v i) - U_i s (u : H)‖ < ε / 8 := by
    rw [← (U_i s).map_sub, (isUnitary_pvmUnitaryGroup _).norm_map]
    exact hvi
  have h4 : ‖U_i s (u : H) - U_0 s (u : H)‖ < ε / 4 := hFi s hsF
  have h5 : ‖U_0 t (u : H) - U_0 t x‖ < ε / 8 := by
    rw [← (U_0 t).map_sub, (isUnitary_pvmUnitaryGroup _).norm_map, norm_sub_rev]
    exact hxu
  have htel : U_i t x - U_0 t x =
      (U_i t x - U_i t (v i)) + ((U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H))) +
        (U_i s (v i) - U_i s (u : H)) + (U_i s (u : H) - U_0 s (u : H)) +
        (U_0 t (u : H) - U_0 t x) := by abel
  rw [htel]
  calc ‖(U_i t x - U_i t (v i)) +
          ((U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H))) +
          (U_i s (v i) - U_i s (u : H)) + (U_i s (u : H) - U_0 s (u : H)) +
          (U_0 t (u : H) - U_0 t x)‖
      ≤ ‖U_i t x - U_i t (v i)‖ +
          ‖(U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H))‖ +
          ‖U_i s (v i) - U_i s (u : H)‖ + ‖U_i s (u : H) - U_0 s (u : H)‖ +
          ‖U_0 t (u : H) - U_0 t x‖ := by
        linarith [norm_add_le (U_i t x - U_i t (v i) +
            ((U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H))) +
            (U_i s (v i) - U_i s (u : H)) + (U_i s (u : H) - U_0 s (u : H)))
            (U_0 t (u : H) - U_0 t x),
          norm_add_le (U_i t x - U_i t (v i) +
            ((U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H))) +
            (U_i s (v i) - U_i s (u : H))) (U_i s (u : H) - U_0 s (u : H)),
          norm_add_le (U_i t x - U_i t (v i) +
            ((U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H))))
            (U_i s (v i) - U_i s (u : H)),
          norm_add_le (U_i t x - U_i t (v i))
            ((U_i t (v i) - U_0 t (u : H)) - (U_i s (v i) - U_0 s (u : H)))]
    _ < ε := by linarith

/-- **Uniform Trotter–Kato Unitary Group Theorem on Compact Sets (at `-i`)**: if self-adjoint
operators `T i` converge strongly to `T₀` in resolvent sense at `-i` along a filter `l`, then
`pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x` converges to
`pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x` uniformly over `(t, x) ∈ K × S` for every compact
time set `K ⊆ ℝ` and compact state set `S ⊆ H`. -/
theorem tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    {K : Set ℝ} (hK : IsCompact K) {S : Set H} (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ K, ∀ x ∈ S,
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x‖ < ε := by
  intro ε hε
  obtain ⟨G, _, hG_cov⟩ := hS.elim_nhds_subcover (fun y ↦ Metric.ball y (ε / 4))
    fun y _ ↦ Metric.ball_mem_nhds y (by positivity)
  have hev : ∀ᶠ i in l, ∀ y ∈ G, ∀ t ∈ K,
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t y -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t y‖ < ε / 2 :=
    (Filter.eventually_all_finset G).mpr fun y _ ↦
      tendsto_uniform_pvmUnitaryGroup_point hT hT₀ hres hK y (ε / 2) (by positivity)
  filter_upwards [hev] with i hi t htK x hxS
  obtain ⟨y, hyG, hxy⟩ := Set.mem_iUnion₂.mp (hG_cov hxS)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  let U_i := pvmUnitaryGroup ((T i).realSpectralPVM (hT i))
  let U_0 := pvmUnitaryGroup (T₀.realSpectralPVM hT₀)
  have htel : U_i t x - U_0 t x =
      (U_i t x - U_i t y) + (U_i t y - U_0 t y) + (U_0 t y - U_0 t x) := by abel
  have h1 : ‖U_i t x - U_i t y‖ < ε / 4 := by
    rw [← (U_i t).map_sub, (isUnitary_pvmUnitaryGroup _).norm_map]; exact hxy
  have h2 : ‖U_i t y - U_0 t y‖ < ε / 2 := hi y hyG t htK
  have h3 : ‖U_0 t y - U_0 t x‖ < ε / 4 := by
    rw [← (U_0 t).map_sub, (isUnitary_pvmUnitaryGroup _).norm_map, norm_sub_rev]; exact hxy
  rw [htel]
  linarith [norm_add_le ((U_i t x - U_i t y) + (U_i t y - U_0 t y)) (U_0 t y - U_0 t x),
    norm_add_le (U_i t x - U_i t y) (U_i t y - U_0 t y)]

/-- **Uniform Trotter–Kato Unitary Group Theorem on Compact Sets (from any resolvent point `z₀`)**:
strong resolvent convergence at any common resolvent point `z₀` implies uniform convergence of
`pvmUnitaryGroup` over compact subsets `K ⊆ ℝ` and `S ⊆ H`. -/
theorem tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent_at {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z₀ x) l (𝓝 (T₀.resolvent z₀ x)))
    {K : Set ℝ} (hK : IsCompact K) {S : Set H} (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ K, ∀ x ∈ S,
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x‖ < ε :=
  tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent hT hT₀
    (fun y ↦ tendsto_resolvent_of_tendsto_resolvent_at (Filter.Eventually.of_forall hT) hT₀
      hz₀ hz₀_0 hconv (by simp : (-Complex.I).im ≠ 0) y) hK hS

private lemma tendsto_sSup_image_zero_of_eventually_lt {α β : Type*} {l : Filter α}
    {E : Set β} (hE : E.Nonempty) {φ : α → β → ℝ} (hnonneg : ∀ i p, p ∈ E → 0 ≤ φ i p)
    (hunif : ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ E, φ i p < ε) :
    Tendsto (fun i ↦ sSup (φ i '' E)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with i hi
  have ⟨p₀, hp₀⟩ := hE
  have hbdd : BddAbove (φ i '' E) := by
    refine ⟨ε / 2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (hi p hp).le
  have h0_le : 0 ≤ sSup (φ i '' E) :=
    (hnonneg i p₀ hp₀).trans (le_csSup hbdd ⟨p₀, hp₀, rfl⟩)
  have hle_half : sSup (φ i '' E) ≤ ε / 2 := by
    refine csSup_le (Set.Nonempty.image (φ i) hE) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hi p hp).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]
  linarith

/-- **Supremum formulation of Uniform Trotter–Kato on nonempty compact sets (at `-i`)**: for
nonempty compact `K ⊆ ℝ` and `S ⊆ H`, the supremum of `‖U_i(t) x - U_0(t) x‖` over `K ×ˢ S`
converges to `0` along `l`. -/
theorem tendsto_sSup_pvmUnitaryGroup_sub_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    {S : Set H} (hS : IsCompact S) (hSne : S.Nonempty) :
    Tendsto (fun i ↦ sSup ((fun p : ℝ × H ↦
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) p.1 p.2 -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) p.1 p.2‖) '' (K ×ˢ S))) l (𝓝 0) :=
  tendsto_sSup_image_zero_of_eventually_lt (hKne.prod hSne) (fun _ _ _ ↦ norm_nonneg _)
    fun ε hε ↦ (tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent hT hT₀ hres hK hS ε hε).mono
      fun _ hi p hp ↦ hi p.1 hp.1 p.2 hp.2

/-- **Supremum formulation of Uniform Trotter–Kato on nonempty compact sets (at `z₀`)**. -/
theorem tendsto_sSup_pvmUnitaryGroup_sub_of_tendsto_resolvent_at {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z₀ x) l (𝓝 (T₀.resolvent z₀ x)))
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    {S : Set H} (hS : IsCompact S) (hSne : S.Nonempty) :
    Tendsto (fun i ↦ sSup ((fun p : ℝ × H ↦
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) p.1 p.2 -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) p.1 p.2‖) '' (K ×ˢ S))) l (𝓝 0) :=
  tendsto_sSup_pvmUnitaryGroup_sub_of_tendsto_resolvent hT hT₀
    (fun y ↦ tendsto_resolvent_of_tendsto_resolvent_at (Filter.Eventually.of_forall hT) hT₀
      hz₀ hz₀_0 hconv (by simp : (-Complex.I).im ≠ 0) y) hK hKne hS hSne

/-- Uniform unitary orbit convergence on a compact interval `Set.Icc a b` (`a ≤ b`). -/
theorem tendsto_sSup_Icc_pvmUnitaryGroup_sub_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    {a b : ℝ} (hab : a ≤ b) (x : H) :
    Tendsto (fun i ↦ sSup ((fun t : ℝ ↦
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x‖) '' Set.Icc a b)) l (𝓝 0) :=
  tendsto_sSup_image_zero_of_eventually_lt (Set.nonempty_Icc.mpr hab) (fun _ _ _ ↦ norm_nonneg _)
    fun ε hε ↦ (tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent hT hT₀ hres isCompact_Icc
      (isCompact_singleton (x := x)) ε hε).mono fun _ hi t ht ↦ hi t ht x rfl

/-- Uniform Schrödinger-propagator orbit convergence `U_i(-t) x → U_0(-t) x` on `Set.Icc a b`
(`a ≤ b`) from strong resolvent convergence at `-i`. -/
theorem tendsto_sSup_Icc_pvmUnitaryGroup_neg_sub_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    {a b : ℝ} (hab : a ≤ b) (x : H) :
    Tendsto (fun i ↦ sSup ((fun t : ℝ ↦
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) (-t) x -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) (-t) x‖) '' Set.Icc a b)) l (𝓝 0) :=
  tendsto_sSup_image_zero_of_eventually_lt (Set.nonempty_Icc.mpr hab) (fun _ _ _ ↦ norm_nonneg _)
    fun ε hε ↦ (tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent hT hT₀ hres
      (isCompact_Icc (a := -b) (b := -a)) (isCompact_singleton (x := x)) ε hε).mono
      fun _ hi t ht ↦ hi (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩ x rfl

/-- Uniform Schrödinger-propagator orbit convergence `U_i(-t) x → U_0(-t) x` on `Set.Icc a b`
(`a ≤ b`) from strong resolvent convergence at any common resolvent point `z₀`. -/
theorem tendsto_sSup_Icc_pvmUnitaryGroup_neg_sub_of_tendsto_resolvent_at {α : Type*}
    {l : Filter α} {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z₀ x) l (𝓝 (T₀.resolvent z₀ x)))
    {a b : ℝ} (hab : a ≤ b) (x : H) :
    Tendsto (fun i ↦ sSup ((fun t : ℝ ↦
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) (-t) x -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) (-t) x‖) '' Set.Icc a b)) l (𝓝 0) :=
  tendsto_sSup_Icc_pvmUnitaryGroup_neg_sub_of_tendsto_resolvent hT hT₀
    (fun y ↦ tendsto_resolvent_of_tendsto_resolvent_at (Filter.Eventually.of_forall hT) hT₀
      hz₀ hz₀_0 hconv (by simp : (-Complex.I).im ≠ 0) y) hab x

/-- **Uniform Duhamel convolution stability on `[0, b]` (at `-i`)**: for `0 ≤ b` and continuous
forcing `f : ℝ → H` on `Set.Icc 0 b`, the retarded Duhamel integral error
`∫ s in 0..t, (U_i(-(t - s)) (f s) - U_0(-(t - s)) (f s))` converges to `0` uniformly in
`t ∈ Set.Icc 0 b`. -/
theorem tendsto_uniform_intervalIntegral_pvmUnitaryGroup_sub {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    {b : ℝ} (hb : 0 ≤ b) {f : ℝ → H} (hf : ContinuousOn f (Set.Icc 0 b)) :
    Tendsto (fun i ↦ sSup ((fun t : ℝ ↦
      ‖∫ s in (0 : ℝ)..t,
        (pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) (-(t - s)) (f s) -
          pvmUnitaryGroup (T₀.realSpectralPVM hT₀) (-(t - s)) (f s))‖) '' Set.Icc 0 b))
      l (𝓝 0) := by
  refine tendsto_sSup_image_zero_of_eventually_lt (Set.nonempty_Icc.mpr hb)
    (fun _ _ _ ↦ norm_nonneg _) fun ε hε ↦ ?_
  let M : ℝ := b + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hS_comp : IsCompact (f '' Set.Icc 0 b) := isCompact_Icc.image_of_continuousOn hf
  filter_upwards [tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent hT hT₀ hres
    (isCompact_Icc (a := -b) (b := 0)) hS_comp δ hδ_pos] with i hi t ht
  have hbound : ∀ s ∈ Set.uIoc 0 t,
      ‖pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) (-(t - s)) (f s) -
        pvmUnitaryGroup (T₀.realSpectralPVM hT₀) (-(t - s)) (f s)‖ ≤ δ := by
    intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    have hs_mem : s ∈ Set.Icc 0 b := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hts_mem : -(t - s) ∈ Set.Icc (-b) 0 := ⟨by linarith [ht.2, hs.1], by linarith [hs.2]⟩
    exact (hi (-(t - s)) hts_mem (f s) ⟨s, hs_mem, rfl⟩).le
  calc ‖∫ s in (0 : ℝ)..t,
        (pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) (-(t - s)) (f s) -
          pvmUnitaryGroup (T₀.realSpectralPVM hT₀) (-(t - s)) (f s))‖
      ≤ δ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = δ * t := by rw [sub_zero, abs_of_nonneg ht.1]
    _ ≤ δ * b := mul_le_mul_of_nonneg_left ht.2 hδ_pos.le
    _ < δ * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hδ_pos
    _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- **Uniform Duhamel convolution stability on `[0, b]` (from any resolvent point `z₀`)**. -/
theorem tendsto_uniform_intervalIntegral_pvmUnitaryGroup_sub_at {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z₀ x) l (𝓝 (T₀.resolvent z₀ x)))
    {b : ℝ} (hb : 0 ≤ b) {f : ℝ → H} (hf : ContinuousOn f (Set.Icc 0 b)) :
    Tendsto (fun i ↦ sSup ((fun t : ℝ ↦
      ‖∫ s in (0 : ℝ)..t,
        (pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) (-(t - s)) (f s) -
          pvmUnitaryGroup (T₀.realSpectralPVM hT₀) (-(t - s)) (f s))‖) '' Set.Icc 0 b))
      l (𝓝 0) :=
  tendsto_uniform_intervalIntegral_pvmUnitaryGroup_sub hT hT₀
    (fun y ↦ tendsto_resolvent_of_tendsto_resolvent_at (Filter.Eventually.of_forall hT) hT₀
      hz₀ hz₀_0 hconv (by simp : (-Complex.I).im ≠ 0) y) hb hf

/-- **Split Duhamel convolution convergence on `[0, b]`**: the difference between the two retarded
Duhamel integrals `(∫ s in 0..t, U_i(-(t - s)) (f s)) - (∫ s in 0..t, U_0(-(t - s)) (f s))`
converges uniformly to `0` on `Set.Icc 0 b`. -/
theorem tendsto_sSup_duhamel_pvmUnitaryGroup_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    {b : ℝ} (hb : 0 ≤ b) {f : ℝ → H} (hf : ContinuousOn f (Set.Icc 0 b)) :
    Tendsto (fun i ↦ sSup ((fun t : ℝ ↦
      ‖(∫ s in (0 : ℝ)..t,
          pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) (-(t - s)) (f s)) -
        ∫ s in (0 : ℝ)..t,
          pvmUnitaryGroup (T₀.realSpectralPVM hT₀) (-(t - s)) (f s)‖) '' Set.Icc 0 b))
      l (𝓝 0) := by
  refine (tendsto_uniform_intervalIntegral_pvmUnitaryGroup_sub hT hT₀ hres hb hf).congr fun i ↦ ?_
  congr 1
  refine Set.image_congr fun t ht ↦ congrArg norm ?_
  exact intervalIntegral.integral_sub
    (((T i).realSpectralPVM (hT i)).intervalIntegrable_pvmUnitaryGroup_neg_sub ht.1
      (hf.mono (Set.Icc_subset_Icc_right ht.2)))
    ((T₀.realSpectralPVM hT₀).intervalIntegrable_pvmUnitaryGroup_neg_sub ht.1
      (hf.mono (Set.Icc_subset_Icc_right ht.2)))

end UniformTrotterKato

/-! ### Section 3: Failure of Operator-Norm Unitary Convergence (Reed–Simon Problem VIII.29) -/

section NormConvergenceFailure

private abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℂ) 2

private def stdBasis : HilbertBasis ℕ ℂ l2Nat := default

private def baseDiagSeq (k : ℕ) : ℝ := k

private def shiftDiagSeq (n k : ℕ) : ℝ := if k = n then (k : ℝ) + 1 else k

private def baseDiagOp : l2Nat →ₗ.[ℂ] l2Nat :=
  stdBasis.diagonalPMap fun k : ℕ ↦ (baseDiagSeq k : ℂ)

private def shiftDiagOp (n : ℕ) : l2Nat →ₗ.[ℂ] l2Nat :=
  stdBasis.diagonalPMap fun k : ℕ ↦ (shiftDiagSeq n k : ℂ)

private lemma isSelfAdjoint_ofReal_fun (f : ℕ → ℝ) : IsSelfAdjoint (fun k : ℕ ↦ (f k : ℂ)) := by
  rw [isSelfAdjoint_iff]
  ext k
  exact Complex.conj_ofReal (f k)

private lemma isSelfAdjoint_baseDiagOp : IsSelfAdjoint baseDiagOp :=
  stdBasis.isSelfAdjoint_diagonalPMap (isSelfAdjoint_ofReal_fun baseDiagSeq)

private lemma isSelfAdjoint_shiftDiagOp (n : ℕ) : IsSelfAdjoint (shiftDiagOp n) :=
  stdBasis.isSelfAdjoint_diagonalPMap (isSelfAdjoint_ofReal_fun (shiftDiagSeq n))

private lemma diagonalPMap_resolvent_neg_I_apply (c : ℕ → ℝ) (f : l2Nat) (k : ℕ) :
    ((stdBasis.diagonalPMap fun j : ℕ ↦ (c j : ℂ)).resolvent (-Complex.I) f) k =
      (-Complex.I - (c k : ℂ))⁻¹ * f k := by
  set A := stdBasis.diagonalPMap fun j : ℕ ↦ (c j : ℂ)
  have hA : IsSelfAdjoint A := stdBasis.isSelfAdjoint_diagonalPMap (isSelfAdjoint_ofReal_fun c)
  have hmem : -Complex.I ∈ A.continuousResolventSet := hA.neg_I_mem_continuousResolventSet
  have hres := congrArg (inner ℂ (stdBasis k)) (apply_resolvent hmem f)
  rw [stdBasis.inner_diagonalPMap_apply _ ⟨_, resolvent_mem_domain hmem f⟩ k,
    inner_sub_right, inner_smul_right] at hres
  simp only [stdBasis, HilbertBasis.inner_default_apply] at hres
  have hne : -Complex.I - (c k : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hmul : (-Complex.I - (c k : ℂ)) * (A.resolvent (-Complex.I) f k) = f k := by
    linear_combination -hres
  rw [← hmul, inv_mul_cancel_left₀ hne]

private lemma norm_resolvent_shiftDiagOp_sub_le (n : ℕ) :
    ‖(shiftDiagOp n).resolvent (-Complex.I) - baseDiagOp.resolvent (-Complex.I)‖ ≤
      ((n : ℝ) + 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  set a : ℂ := -Complex.I - ((n : ℂ) + 1)
  set b : ℂ := -Complex.I - (n : ℂ)
  set c : ℂ := a⁻¹ - b⁻¹
  have hdiff_eq : ((shiftDiagOp n).resolvent (-Complex.I) - baseDiagOp.resolvent (-Complex.I)) f =
      c • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n) := by
    ext k
    change (((shiftDiagOp n).resolvent (-Complex.I)) f) k -
      ((baseDiagOp.resolvent (-Complex.I)) f) k =
      c * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n) k
    dsimp only [shiftDiagOp, baseDiagOp]
    rw [diagonalPMap_resolvent_neg_I_apply, diagonalPMap_resolvent_neg_I_apply, lp.single_apply]
    by_cases hkn : k = n
    · subst hkn
      simp [shiftDiagSeq, baseDiagSeq, c, a, b, sub_mul]
    · simp [shiftDiagSeq, baseDiagSeq, hkn]
  have ha_norm : (n : ℝ) + 1 ≤ ‖a‖ := by
    have hre : a.re = -((n : ℝ) + 1) := by simp [a]
    have habs := Complex.abs_re_le_norm a
    rwa [hre, abs_neg, abs_of_nonneg (by positivity)] at habs
  have hb_norm : (1 : ℝ) ≤ ‖b‖ := by
    have him : b.im = -1 := by simp [b]
    have habs := Complex.abs_im_le_norm b
    rwa [him, abs_neg, abs_one] at habs
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hc_eq : c = (a * b)⁻¹ := by
    have hba : b - a = 1 := by dsimp [a, b]; ring
    rw [show c = a⁻¹ * (b - a) * b⁻¹ from inv_sub_inv' ha_ne hb_ne, hba, mul_one, ← mul_inv]
  have hc_le : ‖c‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    rw [hc_eq, norm_inv, norm_mul]
    exact inv_anti₀ (by positivity) (by nlinarith)
  rw [hdiff_eq, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact mul_le_mul hc_le (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f n)
    (norm_nonneg _) (by positivity)

private lemma norm_pvmUnitaryGroup_shiftDiagOp_pi_single (n : ℕ) :
    ‖pvmUnitaryGroup ((shiftDiagOp n).realSpectralPVM (isSelfAdjoint_shiftDiagOp n)) Real.pi
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) -
      pvmUnitaryGroup (baseDiagOp.realSpectralPVM isSelfAdjoint_baseDiagOp) Real.pi
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1)‖ = 2 := by
  let e : l2Nat := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1
  have he_eq : stdBasis n = e := HilbertBasis.default_apply n
  have he_norm : ‖e‖ = 1 := by
    rw [← he_eq]
    exact stdBasis.orthonormal.1 n
  have hU₁_e :
      pvmUnitaryGroup ((shiftDiagOp n).realSpectralPVM (isSelfAdjoint_shiftDiagOp n)) Real.pi e =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ)) • e := by
    have hmem : e ∈ (shiftDiagOp n).domain := by
      rw [← he_eq]
      exact stdBasis.self_mem_diagonalPMap_domain _ n
    have heig : shiftDiagOp n ⟨e, hmem⟩ = (((n : ℝ) + 1 : ℝ) : ℂ) • e := by
      have hself := stdBasis.diagonalPMap_apply_self (fun k : ℕ ↦ (shiftDiagSeq n k : ℂ)) n
      simpa only [shiftDiagOp, shiftDiagSeq, ↓reduceIte, he_eq] using hself
    exact pvmUnitaryGroup_realSpectralPVM_apply_of_apply_eq_smul
      (isSelfAdjoint_shiftDiagOp n) heig Real.pi
  have hU₀_e :
      pvmUnitaryGroup (baseDiagOp.realSpectralPVM isSelfAdjoint_baseDiagOp) Real.pi e =
        Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℝ) : ℂ)) • e := by
    have hmem : e ∈ baseDiagOp.domain := by
      rw [← he_eq]
      exact stdBasis.self_mem_diagonalPMap_domain _ n
    have heig : baseDiagOp ⟨e, hmem⟩ = ((n : ℝ) : ℂ) • e := by
      have hself := stdBasis.diagonalPMap_apply_self (fun k : ℕ ↦ (baseDiagSeq k : ℂ)) n
      simpa only [baseDiagOp, baseDiagSeq, he_eq] using hself
    exact pvmUnitaryGroup_realSpectralPVM_apply_of_apply_eq_smul
      isSelfAdjoint_baseDiagOp heig Real.pi
  change ‖pvmUnitaryGroup ((shiftDiagOp n).realSpectralPVM (isSelfAdjoint_shiftDiagOp n)) Real.pi
      e - pvmUnitaryGroup (baseDiagOp.realSpectralPVM isSelfAdjoint_baseDiagOp) Real.pi e‖ = 2
  rw [hU₁_e, hU₀_e, ← sub_smul, norm_smul, he_norm, mul_one]
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ)) -
      Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi * n : ℝ) : ℂ)) *
        (Complex.exp ((Real.pi : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1 <;> exact congrArg Complex.exp (by push_cast; ring)
  rw [hexp, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.exp_pi_mul_I]
  norm_num

private lemma norm_integral_expISymbol_shiftDiagOp_pi_sub (n : ℕ) :
    ‖((shiftDiagOp n).realSpectralPVM (isSelfAdjoint_shiftDiagOp n)).integral
        (expISymbol Real.pi) -
      (baseDiagOp.realSpectralPVM isSelfAdjoint_baseDiagOp).integral
        (expISymbol Real.pi)‖ = 2 := by
  let U₁ : l2Nat →L[ℂ] l2Nat :=
    ((shiftDiagOp n).realSpectralPVM (isSelfAdjoint_shiftDiagOp n)).integral (expISymbol Real.pi)
  let U₀ : l2Nat →L[ℂ] l2Nat :=
    (baseDiagOp.realSpectralPVM isSelfAdjoint_baseDiagOp).integral (expISymbol Real.pi)
  let e : l2Nat := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1
  have he_norm : ‖e‖ = 1 := by
    simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hnorm_le (P : ProjValMeasure ℝ l2Nat) : ‖P.integral (expISymbol Real.pi)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [norm_integral_expISymbol_apply, one_mul]
  refine le_antisymm ?_ ?_
  · calc ‖U₁ - U₀‖ ≤ ‖U₁‖ + ‖U₀‖ := norm_sub_le U₁ U₀
      _ ≤ 1 + 1 := add_le_add (hnorm_le _) (hnorm_le _)
      _ = 2 := by norm_num
  · calc (2 : ℝ) = ‖(U₁ - U₀) e‖ := by
          rw [_root_.sub_apply]
          dsimp only [U₁, U₀, e]
          rw [← pvmUnitaryGroup_apply, ← pvmUnitaryGroup_apply]
          exact (norm_pvmUnitaryGroup_shiftDiagOp_pi_single n).symm
      _ ≤ ‖U₁ - U₀‖ * ‖e‖ := ContinuousLinearMap.le_opNorm (U₁ - U₀) e
      _ = ‖U₁ - U₀‖ := by rw [he_norm, mul_one]

/-- **Failure of operator-norm unitary convergence under norm-resolvent convergence**
(Reed & Simon, Vol. I, Problem VIII.29): there exist unbounded self-adjoint operators `T n` and
`T₀` on `lp (fun _ : ℕ ↦ ℂ) 2` such that `(T n).resolvent (-i) → T₀.resolvent (-i)` in operator
norm, yet for every `n : ℕ` there is a unit vector `e` with
`‖pvmUnitaryGroup ((T n).realSpectralPVM (hT n)) π e -
  pvmUnitaryGroup (T₀.realSpectralPVM hT₀) π e‖ = 2`, so the `ℂ`-linear unitary operators
`((T n).realSpectralPVM (hT n)).integral (expISymbol π)` satisfy `‖U_n(π) - U_0(π)‖ = 2` for all
`n` and do not converge in operator norm. -/
theorem exists_tendsto_norm_resolvent_norm_pvmUnitaryGroup_sub_eq_two :
    ∃ (T : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (T₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (hT : ∀ n, IsSelfAdjoint (T n)) (hT₀ : IsSelfAdjoint T₀),
      Tendsto (fun n ↦ ‖(T n).resolvent (-Complex.I) - T₀.resolvent (-Complex.I)‖) atTop (𝓝 0) ∧
      (∀ n : ℕ, ∃ e : lp (fun _ : ℕ ↦ ℂ) 2, ‖e‖ = 1 ∧
        ‖pvmUnitaryGroup ((T n).realSpectralPVM (hT n)) Real.pi e -
          pvmUnitaryGroup (T₀.realSpectralPVM hT₀) Real.pi e‖ = 2) ∧
      (∀ n : ℕ,
        ‖((T n).realSpectralPVM (hT n)).integral (expISymbol Real.pi) -
          (T₀.realSpectralPVM hT₀).integral (expISymbol Real.pi)‖ = 2) ∧
      ¬ Tendsto (fun n ↦ ((T n).realSpectralPVM (hT n)).integral (expISymbol Real.pi))
        atTop (𝓝 ((T₀.realSpectralPVM hT₀).integral (expISymbol Real.pi))) := by
  refine ⟨shiftDiagOp, baseDiagOp, isSelfAdjoint_shiftDiagOp, isSelfAdjoint_baseDiagOp, ?_,
    fun n ↦ ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1,
      by simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)],
      norm_pvmUnitaryGroup_shiftDiagOp_pi_single n⟩,
    norm_integral_expISymbol_shiftDiagOp_pi_sub, ?_⟩
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) norm_resolvent_shiftDiagOp_sub_le ?_
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using hlim
  · intro hconv
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hconv
    simp only [norm_integral_expISymbol_shiftDiagOp_pi_sub] at h0
    exact (by norm_num : (0 : ℝ) ≠ 2) (tendsto_nhds_unique h0 tendsto_const_nhds)

end NormConvergenceFailure

end LinearPMap
