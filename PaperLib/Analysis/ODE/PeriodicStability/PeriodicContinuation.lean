module

public import PaperLib.Analysis.ODE.PeriodicStability.AnalyticFlow
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Poincaré Real-Analytic Periodic Continuation and Planar Rotation Monodromy Witnesses

This module proves the Poincaré real-analytic periodic continuation theorem around a `T`-periodic
planar equilibrium with non-unit monodromy spectrum, using
`ODE.exists_analyticOnNhd_nonaut_picard_flow` and
`HasStrictFDerivAt.analyticAt_jointImplicitFunctionOfProdDomain`, together with the exact
planar rotation monodromy formula, integer nonresonance criterion, and active and resonant
witnesses.

## Main declarations

- `ODE.exists_analyticOnNhd_periodic_branch`: Poincaré real-analytic periodic continuation theorem
  for `T`-periodic planar systems around an equilibrium `zStar` when `(M₀ - 1).det ≠ 0`, with
  local uniqueness among all `T`-periodic solutions starting near `zStar`.
- `ODE.hasDerivAt_coe_rotation`: derivative identity for the planar rotation family
  `Matrix.SpecialLinearGroup.rotation`.
- `ODE.monodromyOp_rotation` and `ODE.det_monodromyOp_rotation_sub_one_ne_zero_iff`:
  period-`2π` rotation monodromy formula and nonresonance equivalence `lam ∉ ℤ`.
- `ODE.exists_periodic_branch_witnesses`: concrete nonresonant forced oscillator branch witness and
  resonant Fredholm non-existence witness.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral Metric Set Topology
open scoped ContDiff ENNReal Matrix Matrix.Norms.Operator NNReal

namespace ODE

section PoincareAnalyticContinuation

private lemma finTwoArrow_symm_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (prodMatrixCLM M p) =
      M *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, prodMatrixCLM_apply]

private lemma prodMatrixCLM_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM (M * N) = (prodMatrixCLM M).comp (prodMatrixCLM N) := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  apply (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.injective
  rw [finTwoArrow_symm_prodMatrixCLM, ContinuousLinearMap.comp_apply,
    finTwoArrow_symm_prodMatrixCLM, finTwoArrow_symm_prodMatrixCLM, Matrix.mulVec_mulVec]

private lemma prodMatrixCLM_sub (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM (M - N) = prodMatrixCLM M - prodMatrixCLM N := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
  ext <;> simp [prodMatrixCLM_apply] <;> ring

private def clmToFinTwoMatrix (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    let v := L (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then v.1 else v.2

private lemma prodMatrixCLM_clmToFinTwoMatrix (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    prodMatrixCLM (clmToFinTwoMatrix L) = L := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
  have hxy : (x, y) = x • (1, (0 : ℝ)) + y • (0, (1 : ℝ)) := by ext <;> simp
  have h1 : L (x, y) = x • L (1, 0) + y • L (0, 1) := by
    conv_lhs => rw [hxy, map_add, map_smul, map_smul]
  rw [h1]
  ext <;> simp [prodMatrixCLM_apply, clmToFinTwoMatrix] <;> ring

private lemma clmToFinTwoMatrix_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    clmToFinTwoMatrix (prodMatrixCLM M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clmToFinTwoMatrix, prodMatrixCLM_apply]

private noncomputable def prodMatrixCLM_CLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
  LinearMap.mkContinuous
    { toFun := prodMatrixCLM
      map_add' := fun M N ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
        ext <;> simp [prodMatrixCLM_apply] <;> ring
      map_smul' := fun c M ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
        ext <;> simp [prodMatrixCLM_apply] <;> ring }
    2 (fun M ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ by
      have h00 : |M 0 0| ≤ ‖M‖ := by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M 0 0
      have h01 : |M 0 1| ≤ ‖M‖ := by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M 0 1
      have h10 : |M 1 0| ≤ ‖M‖ := by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M 1 0
      have h11 : |M 1 1| ≤ ‖M‖ := by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M 1 1
      have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
      have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
      have hb0 : ‖M 0 0 * p.1 + M 0 1 * p.2‖ ≤ 2 * ‖M‖ * ‖p‖ := by
        calc ‖M 0 0 * p.1 + M 0 1 * p.2‖
            ≤ |M 0 0| * |p.1| + |M 0 1| * |p.2| := by
                simpa [Real.norm_eq_abs, abs_mul] using
                  norm_add_le (M 0 0 * p.1) (M 0 1 * p.2)
          _ ≤ ‖M‖ * ‖p‖ + ‖M‖ * ‖p‖ := by gcongr
          _ = 2 * ‖M‖ * ‖p‖ := by ring
      have hb1 : ‖M 1 0 * p.1 + M 1 1 * p.2‖ ≤ 2 * ‖M‖ * ‖p‖ := by
        calc ‖M 1 0 * p.1 + M 1 1 * p.2‖
            ≤ |M 1 0| * |p.1| + |M 1 1| * |p.2| := by
                simpa [Real.norm_eq_abs, abs_mul] using
                  norm_add_le (M 1 0 * p.1) (M 1 1 * p.2)
          _ ≤ ‖M‖ * ‖p‖ + ‖M‖ * ‖p‖ := by gcongr
          _ = 2 * ‖M‖ * ‖p‖ := by ring
      simpa [prodMatrixCLM_apply, Prod.norm_def] using max_le hb0 hb1)

private noncomputable def clmToFinTwoMatrix_CLM :
    ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.mkContinuous
    { toFun := clmToFinTwoMatrix
      map_add' := fun L₁ L₂ ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [clmToFinTwoMatrix]
      map_smul' := fun c L ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [clmToFinTwoMatrix] }
    2 (fun L ↦ by
      change (‖clmToFinTwoMatrix L‖₊ : ℝ) ≤ 2 * ‖L‖₊
      rw [Matrix.linfty_opNNNorm_def]
      norm_cast
      refine Finset.sup_le fun i _ ↦ ?_
      have h0 : ‖L ((1 : ℝ), (0 : ℝ))‖₊ ≤ ‖L‖₊ := by
        have h1 : ‖((1 : ℝ), (0 : ℝ))‖₊ = 1 := by simp [Prod.nnNorm_def]
        simpa [h1] using L.le_opNNNorm ((1 : ℝ), (0 : ℝ))
      have h1 : ‖L ((0 : ℝ), (1 : ℝ))‖₊ ≤ ‖L‖₊ := by
        have h2 : ‖((0 : ℝ), (1 : ℝ))‖₊ = 1 := by simp [Prod.nnNorm_def]
        simpa [h2] using L.le_opNNNorm ((0 : ℝ), (1 : ℝ))
      have ha0 : ‖clmToFinTwoMatrix L i 0‖₊ ≤ ‖L‖₊ := by
        fin_cases i
        · exact (le_max_left _ ‖(L (1, 0)).2‖₊).trans h0
        · exact (le_max_right ‖(L (1, 0)).1‖₊ _).trans h0
      have ha1 : ‖clmToFinTwoMatrix L i 1‖₊ ≤ ‖L‖₊ := by
        fin_cases i
        · exact (le_max_left _ ‖(L (0, 1)).2‖₊).trans h1
        · exact (le_max_right ‖(L (0, 1)).1‖₊ _).trans h1
      have hsum : ∑ j : Fin 2, ‖clmToFinTwoMatrix L i j‖₊ =
          ‖clmToFinTwoMatrix L i 0‖₊ + ‖clmToFinTwoMatrix L i 1‖₊ := Fin.sum_univ_two _
      rw [hsum, two_mul]
      exact add_le_add ha0 ha1)

private lemma clmToFinTwoMatrix_linearPropagator (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : Continuous A) (t s : ℝ) :
    TauCeti.linearPropagator (fun τ ↦ prodMatrixCLM (A τ)) t s =
      prodMatrixCLM (TauCeti.linearPropagator A t s) := by
  have hM : Continuous (fun τ ↦ prodMatrixCLM (A τ)) :=
    prodMatrixCLM_CLM.continuous.comp hA
  let Y : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun τ ↦ prodMatrixCLM (TauCeti.linearPropagator A τ s)
  have hY : ∀ τ : ℝ, HasDerivAt Y (prodMatrixCLM (A τ) * Y τ) τ := fun τ ↦ by
    have hd := TauCeti.hasDerivAt_linearPropagator_left hA τ s
    have hcomp : HasDerivAt (fun u ↦ prodMatrixCLM_CLM (TauCeti.linearPropagator A u s))
        (prodMatrixCLM_CLM (A τ * TauCeti.linearPropagator A τ s)) τ :=
      prodMatrixCLM_CLM.hasFDerivAt.comp_hasDerivAt τ hd
    refine hcomp.congr_deriv ?_
    change prodMatrixCLM (A τ * TauCeti.linearPropagator A τ s) = prodMatrixCLM (A τ) * Y τ
    exact prodMatrixCLM_mul (A τ) (TauCeti.linearPropagator A τ s)
  have heq := TauCeti.eq_linearPropagator_mul hM hY t s
  have hs0 : Y s = 1 := by
    change prodMatrixCLM (TauCeti.linearPropagator A s s) = ContinuousLinearMap.id ℝ (ℝ × ℝ)
    rw [TauCeti.linearPropagator_self hA s, prodMatrixCLM_one]
  simpa only [hs0, mul_one] using heq.symm

private lemma prodMatrixCLM_isInvertible_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (prodMatrixCLM M).IsInvertible ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩ hdet
    have hker : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = 0 := by
      have hnot : ¬ Function.Injective M.mulVec := by
        intro hinj
        have hsurj : Function.Surjective M.mulVec :=
          (LinearMap.injective_iff_surjective (f := M.mulVecLin)).mp hinj
        obtain ⟨c₀, hc₀⟩ := hsurj (Pi.single 0 1)
        obtain ⟨c₁, hc₁⟩ := hsurj (Pi.single 1 1)
        let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
          if j = 0 then c₀ i else c₁ i
        have hMN : M * N = 1 := by
          ext i j
          fin_cases j
          · have hci := congrFun hc₀ i
            fin_cases i <;>
              simpa [Matrix.mul_apply, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hci
          · have hci := congrFun hc₁ i
            fin_cases i <;>
              simpa [Matrix.mul_apply, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hci
        have hdet1 : (M * N).det = 1 := by rw [hMN, Matrix.det_one]
        rw [Matrix.det_mul, hdet, zero_mul] at hdet1
        exact zero_ne_one hdet1
      rw [Function.not_injective_iff] at hnot
      obtain ⟨u, v, huv, hne⟩ := hnot
      refine ⟨u - v, sub_ne_zero.mpr hne, ?_⟩
      rw [Matrix.mulVec_sub, huv, sub_self]
    obtain ⟨v, hv_ne, hv_zero⟩ := hker
    let p : ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ v
    have hp_ne : p ≠ 0 := fun hp ↦ hv_ne (by
      have h1 := congrArg (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm hp
      simpa only [p, ContinuousLinearEquiv.symm_apply_apply, map_zero] using h1)
    have hp_zero : prodMatrixCLM M p = 0 := by
      apply (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.injective
      rw [finTwoArrow_symm_prodMatrixCLM, map_zero]
      simpa only [p, ContinuousLinearEquiv.symm_apply_apply] using hv_zero
    have he_inj : e p = 0 := by
      have h1 : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p = 0 := by
        rw [he]; exact hp_zero
      exact h1
    exact hp_ne (e.injective (by simpa using he_inj))
  · intro hdet
    let Minv : Matrix (Fin 2) (Fin 2) ℝ := M⁻¹
    have hmul1 : M * Minv = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
    have hmul2 : Minv * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap (prodMatrixCLM M) (prodMatrixCLM Minv)
      (by rw [← prodMatrixCLM_mul, hmul1, prodMatrixCLM_one])
      (by rw [← prodMatrixCLM_mul, hmul2, prodMatrixCLM_one]), rfl⟩

/-- **Poincaré real-analytic periodic continuation theorem**:
suppose `0 < T`, `U ⊆ ℝ × (P × (ℝ × ℝ))` is open, `f : ℝ → P → ℝ × ℝ → ℝ × ℝ` has uncurried form
`(t, p, z) ↦ f t p z` real-analytic on `U` and `T`-periodic in `t`, and `(p₀, zStar)` is an
equilibrium (`f t p₀ zStar = 0` for all `t`) whose graph `Icc 0 T ×ˢ {(p₀, zStar)}` lies in `U`.
Let `M₀ = TauCeti.monodromyOp A₀ T 0` be the period-`T` monodromy matrix of the variational
linearization `A₀(t) = D_z f(t, p₀, zStar)` along `zStar`. If `(M₀ - 1).det ≠ 0`, then there
exist an open neighborhood `V ⊆ P` of `p₀`, an open neighborhood `O ⊆ ℝ × ℝ` of `zStar`, and a
real-analytic branch `z₀ : P → ℝ × ℝ` on `V` together with `T`-periodic solutions `x p : ℝ → ℝ × ℝ`
such that `z₀ p₀ = zStar`, `x p 0 = z₀ p`, `x p` solves `x'(t) = f t p (x p t)` globally as a
`T`-periodic orbit (`IsNonautPeriodicODESol T (fun t ↦ f t p) (x p)`), `(t, p, x p t) ∈ U` for
all `t ∈ Icc 0 T`, and **local uniqueness**: any `T`-periodic solution `y` of `f · p` with
`(t, p, y t) ∈ U` on `Icc 0 T` and `y 0 ∈ O` equals `x p` on `ℝ`. -/
theorem exists_analyticOnNhd_periodic_branch
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {T : ℝ} (hT : 0 < T) {U : Set (ℝ × P × (ℝ × ℝ))} (hU : IsOpen U)
    {f : ℝ → P → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf_an : AnalyticOnNhd ℝ (fun q : ℝ × P × (ℝ × ℝ) ↦ f q.1 q.2.1 q.2.2) U)
    (hf_per : ∀ t p z, f (t + T) p z = f t p z)
    (p₀ : P) (zStar : ℝ × ℝ)
    (hzStar_U : ∀ t ∈ Icc (0 : ℝ) T, (t, p₀, zStar) ∈ U)
    (hzStar_eq : ∀ t : ℝ, f t p₀ zStar = 0)
    (hdet : (TauCeti.monodromyOp
      (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let v := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p₀ z) zStar
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then v.1 else v.2) T 0 - 1).det ≠ 0) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ zStar ∈ O ∧
        ∃ z₀ : P → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ p₀ = zStar ∧
          ∃ x : P → ℝ → (ℝ × ℝ),
            (∀ p ∈ V, IsNonautPeriodicODESol T (fun t ↦ f t p) (x p) ∧
              x p 0 = z₀ p ∧ x p 0 ∈ O ∧
              (∀ t ∈ Icc (0 : ℝ) T, (t, p, x p t) ∈ U)) ∧
            (∀ p ∈ V, ∀ y : ℝ → (ℝ × ℝ),
              IsNonautPeriodicODESol T (fun t ↦ f t p) y →
              y 0 ∈ O →
              (∀ t ∈ Icc (0 : ℝ) T, (t, p, y t) ∈ U) →
              ∀ t : ℝ, y t = x p t) := by
  let F : ℝ × P × (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ f q.1 q.2.1 q.2.2
  let γ₀ : C(Icc (0 : ℝ) T, ℝ × ℝ) := ContinuousMap.const _ zStar
  have hγ₀_int : ∀ t : Icc (0 : ℝ) T,
      γ₀ t = zStar + ∫ s in (0 : ℝ)..(t : ℝ), F (s, p₀, γ₀ (projIcc 0 T hT.le s)) := fun t ↦ by
    simp [γ₀, F, hzStar_eq]
  obtain ⟨W, hW_open, hbase_W, Φ, hΦ_an, hΦ_eq_γ₀, hΦ_U, hΦ_int, hΦ_deriv, hΦ_uniq,
      hΦ_eval_an, hspatial_var, _⟩ :=
    exists_analyticOnNhd_nonaut_picard_flow hT.le (left_mem_Icc.mpr hT.le) hU hf_an
      p₀ zStar γ₀ (fun t ↦ hzStar_U t.val t.property) hγ₀_int
  let Tpt : Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT.le⟩
  let G : P × (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ Φ q Tpt - q.2
  have hG_an : AnalyticOnNhd ℝ G W :=
    (hΦ_eval_an Tpt).sub (analyticOnNhd_snd)
  have hG_at : AnalyticAt ℝ G (p₀, zStar) := hG_an (p₀, zStar) hbase_W
  have hG_strict : HasStrictFDerivAt G (fderiv ℝ G (p₀, zStar)) (p₀, zStar) :=
    hG_at.hasStrictFDerivAt
  have hG_base : G (p₀, zStar) = 0 := by
    simp [G, hΦ_eq_γ₀, γ₀]
  let A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j : Fin 2 ↦
      let v := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p₀ z) zStar
        (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then v.1 else v.2
  have hM₀_eq : (fun t ↦ fderiv ℝ (fun y ↦ F (projIcc 0 T hT.le t, p₀, y))
      (γ₀ (projIcc 0 T hT.le t))) = fun t ↦ prodMatrixCLM (A₀ t) := by
    ext t : 1
    simp only [γ₀, ContinuousMap.const_apply]
    exact (prodMatrixCLM_clmToFinTwoMatrix _).symm
  have hA₀_cont : Continuous A₀ := by
    have hF_eval : Continuous (fun t : ℝ ↦
        fderiv ℝ (fun y ↦ F (projIcc 0 T hT.le t, p₀, y)) (γ₀ (projIcc 0 T hT.le t))) := by
      have hcd : ContDiffOn ℝ ∞ F U := hf_an.contDiffOn hU.uniqueDiffOn
      have hcont_F : ContinuousOn (fun p : ℝ × P × (ℝ × ℝ) ↦ fderiv ℝ F p) U := by
        have h1 := (hcd.continuousOn_iteratedFDerivWithin (m := 1) (by simp)
          hU.uniqueDiffOn).congr fun p hp ↦ (iteratedFDerivWithin_of_isOpen 1 hU hp).symm
        have hfun : (fun p : ℝ × P × (ℝ × ℝ) ↦ fderiv ℝ F p) =
            (continuousMultilinearCurryFin1 ℝ (ℝ × P × (ℝ × ℝ)) (ℝ × ℝ)) ∘
              (fun p : ℝ × P × (ℝ × ℝ) ↦ iteratedFDeriv ℝ 1 F p) := by
          funext p
          refine ContinuousLinearMap.ext fun v ↦ ?_
          simp [continuousMultilinearCurryFin1_apply]
        rw [hfun]
        exact (continuousMultilinearCurryFin1 ℝ (ℝ × P × (ℝ × ℝ))
          (ℝ × ℝ)).continuous.comp_continuousOn h1
      let L : ((ℝ × P × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
        (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × P × (ℝ × ℝ)) (ℝ × ℝ)).flip
          ((ContinuousLinearMap.inr ℝ ℝ (P × (ℝ × ℝ))).comp (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)))
      have hcont_dz : ContinuousOn
          (fun p : ℝ × P × (ℝ × ℝ) ↦ fderiv ℝ (fun z ↦ F (p.1, p.2.1, z)) p.2.2) U := by
        refine (L.continuous.comp_continuousOn hcont_F).congr fun p hp ↦ ?_
        have hd : DifferentiableAt ℝ F p :=
          ((hcd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
        have hsub : HasFDerivAt (fun z : ℝ × ℝ ↦ F (p.1, p.2.1, z))
            ((fderiv ℝ F p).comp ((ContinuousLinearMap.inr ℝ ℝ (P × (ℝ × ℝ))).comp
              (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)))) p.2.2 :=
          HasFDerivAt.comp p.2.2 (f := fun z : ℝ × ℝ ↦ (p.1, p.2.1, z)) (g := F)
            hd.hasFDerivAt
            (HasFDerivAt.comp p.2.2 (f := fun z : ℝ × ℝ ↦ (p.2.1, z))
              (g := fun q : P × (ℝ × ℝ) ↦ (p.1, q))
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 (p.2.1, p.2.2))
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.2.1 p.2.2))
        exact hsub.fderiv
      have hpath : Continuous (fun t : ℝ ↦ ((projIcc 0 T hT.le t : ℝ), p₀, zStar)) :=
        (continuous_subtypeVal.comp (continuous_projIcc (h := hT.le))).prodMk
          (continuous_const.prodMk continuous_const)
      exact hcont_dz.comp_continuous hpath fun t ↦ hzStar_U _ (projIcc 0 T hT.le t).property
    rw [hM₀_eq] at hF_eval
    have hcomp := clmToFinTwoMatrix_CLM.continuous.comp hF_eval
    refine hcomp.congr fun t ↦ ?_
    exact clmToFinTwoMatrix_prodMatrixCLM (A₀ t)
  have hpartial_G : fderiv ℝ G (p₀, zStar) ∘L ContinuousLinearMap.inr ℝ P (ℝ × ℝ) =
      prodMatrixCLM (TauCeti.monodromyOp A₀ T 0 - 1) := by
    have hdiff_Φ : DifferentiableAt ℝ (fun z ↦ Φ (p₀, z) Tpt) zStar :=
      ((hΦ_eval_an Tpt (p₀, zStar) hbase_W).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hG_z : HasFDerivAt (fun z ↦ G (p₀, z))
        (fderiv ℝ (fun z ↦ Φ (p₀, z) Tpt) zStar - ContinuousLinearMap.id ℝ (ℝ × ℝ)) zStar :=
      hdiff_Φ.hasFDerivAt.sub (hasFDerivAt_id zStar)
    have hG_comp : HasFDerivAt (fun z ↦ G (p₀, z))
        (fderiv ℝ G (p₀, zStar) ∘L ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) zStar :=
      hG_strict.hasFDerivAt.comp zStar (hasFDerivAt_prodMk_right p₀ zStar)
    rw [hG_comp.unique hG_z]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hsv := hspatial_var Tpt v
    rw [hM₀_eq, clmToFinTwoMatrix_linearPropagator A₀ hA₀_cont T 0] at hsv
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      prodMatrixCLM_sub, prodMatrixCLM_one]
    have hmon : TauCeti.linearPropagator A₀ (Tpt : ℝ) 0 = TauCeti.monodromyOp A₀ T 0 := by
      simp [Tpt, TauCeti.monodromyOp_def]
    rw [hsv, hmon]
  have hinv_G : (fderiv ℝ G (p₀, zStar) ∘L ContinuousLinearMap.inr ℝ P (ℝ × ℝ)).IsInvertible := by
    rw [hpartial_G]
    exact (prodMatrixCLM_isInvertible_iff _).mpr hdet
  let z₀ : P → (ℝ × ℝ) := fun p ↦
    hG_strict.jointImplicitFunctionOfProdDomain hinv_G (p, 0)
  have hz₀_an0 : AnalyticAt ℝ z₀ p₀ := by
    have h1 := hG_strict.analyticAt_jointImplicitFunctionOfProdDomain hinv_G hG_at
    rw [hG_base] at h1
    exact (h1.comp (f := fun p : P ↦ (p, (0 : ℝ × ℝ)))
      (g := hG_strict.jointImplicitFunctionOfProdDomain hinv_G)
      (analyticAt_id.prod analyticAt_const))
  have hz₀_base : z₀ p₀ = zStar := by
    dsimp only [z₀]
    rw [← hG_base]
    exact hG_strict.jointImplicitFunctionOfProdDomain_apply_self hinv_G
  have hz₀_solve : ∀ᶠ p in 𝓝 p₀, G (p, z₀ p) = 0 := by
    have h1 := hG_strict.eventually_apply_jointImplicitFunctionOfProdDomain hinv_G
    rw [hG_base] at h1
    have htend : Tendsto (fun p : P ↦ (p, (0 : ℝ × ℝ))) (𝓝 p₀) (𝓝 (p₀, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    exact htend.eventually h1
  have hz₀_mem_W : ∀ᶠ p in 𝓝 p₀, (p, z₀ p) ∈ W :=
    ((continuousAt_id.prodMk hz₀_an0.continuousAt).tendsto.eventually
      (hW_open.mem_nhds (by simpa [hz₀_base] using hbase_W)))
  obtain ⟨rW, hrW, hballW⟩ := Metric.isOpen_iff.mp hW_open (p₀, zStar) hbase_W
  have hiff_G : ∀ᶠ q in 𝓝 ((p₀, zStar), (0 : ℝ × ℝ)),
      G q.1 = q.2 ↔ hG_strict.jointImplicitFunctionOfProdDomain hinv_G (q.1.1, q.2) = q.1.2 := by
    simpa only [hG_base] using
      hG_strict.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain hinv_G
  obtain ⟨rG, hrG, hballG⟩ := Metric.mem_nhds_iff.mp hiff_G
  let rO : ℝ := min rW rG
  have hrO : 0 < rO := lt_min hrW hrG
  let O : Set (ℝ × ℝ) := Metric.ball zStar rO
  have hO_open : IsOpen O := isOpen_ball
  have hzStar_O : zStar ∈ O := mem_ball_self hrO
  have hz₀_in_O : ∀ᶠ p in 𝓝 p₀, z₀ p ∈ O :=
    hz₀_an0.continuousAt.tendsto.eventually (hO_open.mem_nhds (by simpa [hz₀_base] using hzStar_O))
  have hp_rO : ∀ᶠ p in 𝓝 p₀, dist p p₀ < rO := Metric.ball_mem_nhds p₀ hrO
  obtain ⟨V, hV_sub, hV_open, hp₀_V⟩ := _root_.mem_nhds_iff.mp
    (hz₀_an0.eventually_analyticAt.and (hz₀_solve.and (hz₀_mem_W.and (hz₀_in_O.and hp_rO))))
  have hz₀_an : AnalyticOnNhd ℝ z₀ V := fun p hp ↦ (hV_sub hp).1
  have hx_exists : ∀ p : P, ∃ xp : ℝ → (ℝ × ℝ),
      (p ∈ V → IsNonautPeriodicODESol T (fun t ↦ f t p) xp ∧
        EqOn xp (fun r ↦ Φ (p, z₀ p) (projIcc 0 T hT.le r)) (Icc 0 T) ∧
        (∀ t ∈ Icc (0 : ℝ) T, (t, p, xp t) ∈ U)) := by
    intro p
    by_cases hp : p ∈ V
    · have hpW : (p, z₀ p) ∈ W := (hV_sub hp).2.2.1
      have hpG : G (p, z₀ p) = 0 := (hV_sub hp).2.1
      have hU_p : ∀ t ∈ Icc (0 : ℝ) T, (t, p, Φ (p, z₀ p) (projIcc 0 T hT.le t)) ∈ U := by
        intro t ht
        rw [projIcc_of_mem hT.le ht]
        exact hΦ_U (p, z₀ p) hpW ⟨t, ht⟩
      have hsol_p : IsNonautODESolOn (fun t ↦ f t p)
          (fun r ↦ Φ (p, z₀ p) (projIcc 0 T hT.le r)) (Icc 0 T) := by
        intro t ht
        have hd := hΦ_deriv (p, z₀ p) hpW ⟨t, ht⟩
        simpa [F, projIcc_of_mem hT.le ht] using hd
      have heq_end : Φ (p, z₀ p) (projIcc 0 T hT.le (0 + T)) =
          Φ (p, z₀ p) (projIcc 0 T hT.le 0) := by
        have h0 : Φ (p, z₀ p) (projIcc 0 T hT.le 0) = z₀ p := by
          rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
          simpa using hΦ_int (p, z₀ p) hpW ⟨0, left_mem_Icc.mpr hT.le⟩
        have hT' : Φ (p, z₀ p) (projIcc 0 T hT.le (0 + T)) = Φ (p, z₀ p) Tpt := by
          rw [zero_add, projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]
        rw [h0, hT']
        exact sub_eq_zero.mp hpG
      obtain ⟨yp, hyp_per, hyp_eq, _⟩ := exists_isNonautPeriodicODESol_of_eq_endpoint
        (t₀ := 0) (K := univ) hT (fun t y ↦ hf_per t p y) (fun _ _ ↦ mem_univ _)
        (by simpa only [zero_add] using hsol_p) (by simpa only [zero_add] using heq_end)
      refine ⟨yp, fun _ ↦ ⟨hyp_per, by simpa only [zero_add] using hyp_eq, fun t ht ↦ ?_⟩⟩
      rw [hyp_eq (by simpa only [zero_add] using ht)]
      exact hU_p t ht
    · exact ⟨fun _ ↦ zStar, fun hp' ↦ absurd hp' hp⟩
  choose x hx_spec using hx_exists
  refine ⟨V, hV_open, hp₀_V, O, hO_open, hzStar_O, z₀, hz₀_an, hz₀_base, x, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx_per, hx_eq, hx_U⟩ := hx_spec p hp
    have hx0 : x p 0 = z₀ p := by
      rw [hx_eq (left_mem_Icc.mpr hT.le)]
      dsimp only
      rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
      simpa using hΦ_int (p, z₀ p) (hV_sub hp).2.2.1 ⟨0, left_mem_Icc.mpr hT.le⟩
    exact ⟨hx_per, hx0, hx0 ▸ (hV_sub hp).2.2.2.1, hx_U⟩
  · intro p hp y hy_per hy0 hy_U t
    have hpW : (p, y 0) ∈ W := by
      refine hballW ?_
      have h1 : dist p p₀ < rO := (hV_sub hp).2.2.2.2
      have h2 : dist (y 0) zStar < rO := hy0
      exact lt_of_lt_of_le (max_lt h1 h2) (min_le_left _ _)
    have hy_eq_Φ : EqOn y (fun r ↦ Φ (p, y 0) (projIcc 0 T hT.le r)) (Icc 0 T) := by
      refine hΦ_uniq (p, y 0) hpW y hy_per.continuous.continuousOn rfl hy_U ?_
      intro s _
      exact hy_per.2 s
    have hG_y : G (p, y 0) = 0 := by
      dsimp only [G]
      have hT_eq : Φ (p, y 0) Tpt = y T := by
        have h1 := (hy_eq_Φ (right_mem_Icc.mpr hT.le)).symm
        simpa [Tpt, projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)] using h1
      rw [hT_eq, show y T = y (0 + T) by rw [zero_add], hy_per.1 0, sub_self]
    have hy0_eq_z₀ : y 0 = z₀ p := by
      have hmem : ((p, y 0), (0 : ℝ × ℝ)) ∈ Metric.ball ((p₀, zStar), (0 : ℝ × ℝ)) rG := by
        have h1 : dist p p₀ < rO := (hV_sub hp).2.2.2.2
        have h2 : dist (y 0) zStar < rO := hy0
        simpa [Prod.dist_eq, dist_self] using lt_of_lt_of_le (max_lt h1 h2) (min_le_right _ _)
      have hiff := hballG hmem
      exact (hiff.mp hG_y).symm
    have h_eq_Icc : EqOn y (x p) (Icc 0 T) := by
      obtain ⟨_, hx_eq, _⟩ := hx_spec p hp
      intro s hs
      rw [hy_eq_Φ hs, hx_eq hs, hy0_eq_z₀]
    have hper_y := hy_per.1
    have hper_x := (hx_spec p hp).1.1
    let k : ℤ := ⌊t / T⌋
    have hfl : (k : ℝ) ≤ t / T := Int.floor_le _
    have hlt : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hT] at hfl
    rw [div_lt_iff₀ hT] at hlt
    have hr_mem : t - (k : ℝ) * T ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
    have hy_shift : y t = y (t - (k : ℝ) * T) := by
      have h1 := Function.Periodic.int_mul hper_y k (t - (k : ℝ) * T)
      rw [sub_add_cancel] at h1
      exact h1
    have hx_shift : x p t = x p (t - (k : ℝ) * T) := by
      have h1 := Function.Periodic.int_mul hper_x k (t - (k : ℝ) * T)
      rw [sub_add_cancel] at h1
      exact h1
    rw [hy_shift, hx_shift]
    exact h_eq_Icc hr_mem

/-- Derivative identity for the planar rotation family `Matrix.SpecialLinearGroup.rotation`
coerced into `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem hasDerivAt_coe_rotation (θ : ℝ) :
    HasDerivAt
      (fun t ↦ (Matrix.SpecialLinearGroup.rotation t : Matrix (Fin 2) (Fin 2) ℝ))
      (Matrix.of ![![0, 1], ![-1, 0]] *
        (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) θ := by
  have h1 :
      (fun t ↦ (Matrix.SpecialLinearGroup.rotation t : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun t ↦ Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Real.sin t • Matrix.of ![![0, 1], ![-1, 0]] := by
    ext t i j
    rw [Matrix.SpecialLinearGroup.coe_rotation]
    fin_cases i <;> fin_cases j <;> simp
  rw [h1]
  refine (((Real.hasDerivAt_cos θ).smul_const _).add
    ((Real.hasDerivAt_sin θ).smul_const _)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Planar rotation monodromy formula**: the period-`2π` monodromy matrix of the constant
rotation generator `lam • [[0, -1], [1, 0]]` equals `rotation (-(2π * lam))`. -/
theorem monodromyOp_rotation (lam : ℝ) :
    TauCeti.monodromyOp (fun _ : ℝ ↦ lam • Matrix.of ![![0, -(1 : ℝ)], ![1, 0]])
      (2 * Real.pi) 0 =
      (Matrix.SpecialLinearGroup.rotation (-(2 * Real.pi * lam)) :
        Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [TauCeti.monodromyOp_zero_right]
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    (Matrix.SpecialLinearGroup.rotation (-(lam * t)) : Matrix (Fin 2) (Fin 2) ℝ)
  have hY : ∀ t : ℝ, HasDerivAt Y ((lam • Matrix.of ![![0, -(1 : ℝ)], ![1, 0]]) * Y t) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(lam * s)) (-lam) t := by
        simpa [neg_mul] using (hasDerivAt_id t).const_mul (-lam)
      have hc := (hasDerivAt_coe_rotation (-(lam * t))).scomp t hlin
      refine hc.congr_deriv ?_
      rw [← smul_mul_assoc]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have heq := (TauCeti.eq_dysonSeriesLeft_mul continuous_const hY (2 * Real.pi)).symm
  have hY0 : Y 0 = 1 := by
    simp only [Y, mul_zero, neg_zero, Matrix.SpecialLinearGroup.rotation_zero,
      Matrix.SpecialLinearGroup.coe_one]
  rw [hY0, mul_one] at heq
  simpa only [Y, mul_comm lam] using heq

/-- **Nonresonance criterion for planar rotation**: `(monodromyOp (lam • J) (2π) 0 - 1).det ≠ 0`
if and only if `lam` is not an integer (`∀ k : ℤ, lam ≠ k`). -/
theorem det_monodromyOp_rotation_sub_one_ne_zero_iff (lam : ℝ) :
    (TauCeti.monodromyOp (fun _ : ℝ ↦ lam • Matrix.of ![![0, -(1 : ℝ)], ![1, 0]])
      (2 * Real.pi) 0 - 1).det ≠ 0 ↔ ∀ k : ℤ, lam ≠ k := by
  rw [monodromyOp_rotation lam]
  have hdet :
      ((Matrix.SpecialLinearGroup.rotation (-(2 * Real.pi * lam)) :
        Matrix (Fin 2) (Fin 2) ℝ) - 1).det =
      2 - 2 * Real.cos (2 * Real.pi * lam) := by
    rw [Matrix.SpecialLinearGroup.coe_rotation, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, Real.cos_neg, Real.sin_neg]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * lam)
    nlinarith
  rw [hdet, ne_iff_lt_or_gt]
  constructor
  · intro hne k hk
    have hcos : Real.cos (2 * Real.pi * lam) = 1 := by
      rw [hk, mul_comm (2 * Real.pi) (k : ℝ)]
      exact Real.cos_int_mul_two_pi k
    rcases hne with hlt | hgt <;> linarith
  · intro hnot
    have hlt1 : Real.cos (2 * Real.pi * lam) < 1 := by
      rcases (Real.cos_le_one (2 * Real.pi * lam)).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        rw [Real.cos_eq_one_iff] at heq
        obtain ⟨k, hk⟩ := heq
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        have hlam : lam = (k : ℝ) := by
          apply mul_left_cancel₀ hpi
          linarith
        exact hnot k hlam
    right
    linarith

/-- **Active and resonant sharpness witnesses for Poincaré periodic continuation**:
1. For the forced harmonic oscillator `z' = (1/2) J z + ε (cos t, 0)` around `(ε₀, zStar) = (0, 0)`,
   `lam = 1/2 ∉ ℤ` so `(M₀ - 1).det ≠ 0` and `exists_analyticOnNhd_periodic_branch` produces a
   unique local `2π`-periodic analytic branch `z₀(ε)` with `z₀(0) = 0`.
2. When `lam = 1 ∈ ℤ` (resonant oscillator `z' = J z + ε (cos t, 0)`), `(M₀ - 1).det = 0`, and
   for every `ε ≠ 0` there is **no** `2π`-periodic solution at all (Fredholm obstruction). -/
theorem exists_periodic_branch_witnesses :
    ((∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = 0 ∧
        ∃ x : ℝ → ℝ → ℝ × ℝ,
          ∀ ε ∈ V, IsNonautPeriodicODESol (2 * Real.pi)
            (fun t (z : ℝ × ℝ) ↦ (- (1 / 2 : ℝ) * z.2 + ε * Real.cos t, (1 / 2 : ℝ) * z.1))
            (x ε) ∧ x ε 0 = z₀ ε) ∧
     (∀ ε : ℝ, ε ≠ 0 → ¬ ∃ y : ℝ → ℝ × ℝ,
       IsNonautPeriodicODESol (2 * Real.pi)
         (fun t (z : ℝ × ℝ) ↦ (-z.2 + ε * Real.cos t, z.1)) y)) := by
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t ε z ↦
      (-(1 / 2 : ℝ) * z.2 + ε * Real.cos t, (1 / 2 : ℝ) * z.1)
    have hf_an : AnalyticOnNhd ℝ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ f q.1 q.2.1 q.2.2) univ := by
      intro q _
      dsimp only [f]
      refine AnalyticAt.prod ?_ ?_
      · have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ -(1 / 2 : ℝ) * q.2.2.2) q :=
          (analyticAt_const (𝕜 := ℝ)).mul
            (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
        have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ q.2.1 * Real.cos q.1) q :=
          (analyticAt_fst.comp analyticAt_snd).mul
            (Real.analyticAt_cos.comp analyticAt_fst)
        exact h1.add h2
      · exact analyticAt_const.mul (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
    have hf_per : ∀ t ε z, f (t + 2 * Real.pi) ε z = f t ε z := fun t ε z ↦ by
      simp [f, Real.cos_add_two_pi]
    have hdet : (TauCeti.monodromyOp
        (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let v := fderiv ℝ (fun z ↦ f (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) 0
            (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then v.1 else v.2) (2 * Real.pi) 0 - 1).det ≠ 0 := by
      have hmat : (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let v := fderiv ℝ (fun z ↦ f (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) 0
            (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then v.1 else v.2) =
          fun _ : ℝ ↦ (1 / 2 : ℝ) • Matrix.of ![![0, -(1 : ℝ)], ![1, 0]] := by
        ext t i j
        have hlin : (fun z : ℝ × ℝ ↦
              f (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) =
            fun z : ℝ × ℝ ↦ (-(1 / 2 : ℝ) * z.2, (1 / 2 : ℝ) * z.1) := by
          ext z <;> simp [f]
        have hf_clm : HasFDerivAt
            (fun z : ℝ × ℝ ↦ f (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z)
            (((-(1 / 2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
              ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 := by
          rw [hlin]
          exact (((-(1 / 2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
        rw [hf_clm.fderiv]
        fin_cases i <;> fin_cases j <;> simp
      rw [hmat, det_monodromyOp_rotation_sub_one_ne_zero_iff]
      intro k hk
      have hk2 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
      omega
    obtain ⟨V, hV_open, h0_V, O, _, _, z₀, hz₀_an, hz₀_base, x, hx_spec, _⟩ :=
      exists_analyticOnNhd_periodic_branch Real.two_pi_pos isOpen_univ hf_an hf_per
        (0 : ℝ) (0 : ℝ × ℝ) (fun _ _ ↦ trivial) (fun t ↦ by simp [f]) hdet
    exact ⟨V, hV_open, h0_V, z₀, hz₀_an, hz₀_base, x, fun ε hε ↦
      ⟨(hx_spec ε hε).1, (hx_spec ε hε).2.1⟩⟩
  · intro ε hε ⟨y, hy_per, hy_deriv⟩
    let g : ℝ → ℝ := fun t ↦ Real.cos t * (y t).1 + Real.sin t * (y t).2
    have hg_per : g (2 * Real.pi) = g 0 := by
      have hy2pi : y (2 * Real.pi) = y 0 := by
        simpa only [zero_add] using hy_per 0
      simp [g, hy2pi]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (ε * (Real.cos t) ^ 2) t := fun t ↦ by
      have hy1 : HasDerivAt (fun s ↦ (y s).1) (-(y t).2 + ε * Real.cos t) t :=
        HasFDerivAt.comp_hasDerivAt t (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (hy_deriv t)
      have hy2 : HasDerivAt (fun s ↦ (y s).2) ((y t).1) t :=
        HasFDerivAt.comp_hasDerivAt t (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (hy_deriv t)
      have h1 := ((Real.hasDerivAt_cos t).mul hy1).add ((Real.hasDerivAt_sin t).mul hy2)
      refine h1.congr_deriv ?_
      ring
    have hg_int : ∫ t in (0 : ℝ)..(2 * Real.pi), ε * (Real.cos t) ^ 2 = g (2 * Real.pi) - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
        ((continuous_const.mul ((Real.continuous_cos).pow 2)).intervalIntegrable 0 (2 * Real.pi))
    have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 2 = Real.pi := by
      have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (s + Real.sin s * Real.cos s) / 2)
          ((Real.cos t) ^ 2) t := fun t ↦ by
        have hd := ((hasDerivAt_id t).add ((Real.hasDerivAt_sin t).mul
          (Real.hasDerivAt_cos t))).div_const 2
        refine hd.congr_deriv ?_
        have hcs := Real.cos_sq_add_sin_sq t
        linarith
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h1 t)
        (((Real.continuous_cos).pow 2).intervalIntegrable 0 (2 * Real.pi))]
      simp
    have hzero : ε * Real.pi = 0 := by
      calc ε * Real.pi
          = ε * ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 2 := by rw [hcos_int]
        _ = ∫ t in (0 : ℝ)..(2 * Real.pi), ε * (Real.cos t) ^ 2 :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ = g (2 * Real.pi) - g 0 := hg_int
        _ = 0 := sub_eq_zero.mpr hg_per
    exact hε ((mul_eq_zero.mp hzero).resolve_right Real.pi_ne_zero)

end PoincareAnalyticContinuation

end ODE

