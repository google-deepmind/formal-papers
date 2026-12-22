module

public import PaperLib.Probability.RandomMatrixUniversality.AiryOperator
public import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.GelfandTriple

/-!
# Spectrum, Courant--Fischer Bounds, and Strict Monotonicity of the Stochastic Airy Operator

Diagonalizes the stochastic Airy quadratic form `airyForm B hB` on `AiryFormSpace` via
`TauCeti`'s variational spectral theorem into an increasing discrete spectrum
`airyEigenvalue B hB : ℕ → ℝ` tending to `+∞`, establishes Courant--Fischer min-max and max-min
variational characterizations, proves unique continuation for eigenfunctions via du Bois--Reymond
and Grönwall's inequality on the equivalent 2D linear ODE, and deduces strict monotonicity of
every eigenvalue under positive ramp shifts `B ↦ B + δ min(·, 1)`.

## Main definitions

* `ProbabilityTheory.AiryEigenbasis`: ordered variational eigenvalues and orthonormal `AiryL2`
  eigenfunctions of `airyForm B hB`.
* `ProbabilityTheory.airyEigenvalue`: the canonical `r`-th (`0`-indexed) eigenvalue of
  `airyForm B hB`.

## Main results

* `ProbabilityTheory.exists_airyEigenbasis`: existence of an orthonormal eigenbasis with
  nondecreasing eigenvalues tending to `+∞`.
* `ProbabilityTheory.airyEigenvalue_le_of_span`, `ProbabilityTheory.le_airyEigenvalue_of_orth`:
  Courant--Fischer variational bounds.
* `ProbabilityTheory.airyEigenfunc_unique_continuation`: vanishing on `[0, 1]` forces an
  eigenfunction of `airyForm B hB` to vanish identically.
* `ProbabilityTheory.airyEigenvalue_lt_add_min_one`: strict monotonicity of every eigenvalue
  under `B ↦ B + δ min(·, 1)` for `δ > 0`.

## References

* J. A. Ramírez, B. Rider, and B. Virág, *Beta ensembles, stochastic Airy spectrum, and a
  diffusion*, J. Amer. Math. Soc. 24 (2011), 919--944.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Discrete spectrum and Courant--Fischer variational characterization -/

/-- The shifted coercive form `B_β = airyForm B hB + β ⟪J ·, J ·⟫`. -/
private def airyShiftedForm (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    AiryFormSpace →L[ℝ] AiryFormSpace →L[ℝ] ℝ :=
  airyForm B hB + airyGardingShift C • airyFormInclusion.gelfandDual.comp airyFormInclusion

private lemma isCoercive_airyShiftedForm (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    IsCoercive (airyShiftedForm B hB) :=
  airyFormInclusion.isCoercive_add_smul_gelfandDual_comp (α := 1 / 2) (by norm_num)
    fun v ↦ sub_le_iff_le_add.mpr (airyForm_garding B hB v)

private lemma airyShiftedForm_symm (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) : airyShiftedForm B hB u v = airyShiftedForm B hB v u := by
  simp only [airyShiftedForm, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    smul_eq_mul, airyForm_symm B hB u v, real_inner_comm]

/-- `AiryL2` is infinite-dimensional: indicators of `(n, n + 1]` are orthonormal. -/
private lemma not_finiteDimensional_airyL2 : ¬ FiniteDimensional ℝ AiryL2 := by
  intro _
  -- Build `N = finrank ℝ AiryL2 + 1` linearly independent (orthonormal) indicators on `(k, k+1]`.
  let N := Module.finrank ℝ AiryL2 + 1
  let efn (k : Fin N) : AiryL2 :=
    (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ)
      (Or.inr (airyMeasure_Ioc_lt_top (k.val : ℝ) (k.val + 1)).ne)).toLp _
  have horth : Orthonormal ℝ efn := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪efn i x, efn j x⟫_ℝ) =ᵐ[airyMeasure] fun x ↦
        Set.indicator (Ioc (i.val : ℝ) (i.val + 1)) (fun _ ↦ (1 : ℝ)) x *
        Set.indicator (Ioc (j.val : ℝ) (j.val + 1)) (fun _ ↦ (1 : ℝ)) x := by
      have hm (k : Fin N) := memLp_indicator_const (μ := airyMeasure) (E := ℝ) 2
        measurableSet_Ioc.nullMeasurableSet (1 : ℝ)
        (Or.inr (airyMeasure_Ioc_lt_top (k.val : ℝ) (k.val + 1)).ne)
      filter_upwards [MemLp.coeFn_toLp (hm i), MemLp.coeFn_toLp (hm j)] with x h1 h2
      dsimp only [efn]
      rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
    rw [integral_congr_ae hae]
    by_cases hij : i = j
    · subst hij
      have hmul : (fun x : ℝ ↦ Set.indicator (Ioc (i.val : ℝ) (i.val + 1)) (fun _ ↦ (1 : ℝ)) x *
          Set.indicator (Ioc (i.val : ℝ) (i.val + 1)) (fun _ ↦ (1 : ℝ)) x) =
          Set.indicator (Ioc (i.val : ℝ) (i.val + 1)) (fun _ ↦ (1 : ℝ)) := by
        funext x; by_cases hx : x ∈ Ioc (i.val : ℝ) (i.val + 1) <;> simp [hx]
      rw [ite_eq_left rfl, hmul, integral_indicator measurableSet_Ioc]
      have hmeas_eq : airyMeasure.restrict (Ioc (i.val : ℝ) (i.val + 1)) =
          volume.restrict (Ioc (i.val : ℝ) (i.val + 1)) := by
        rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (fun x (hx : x ∈ Ioc (i.val : ℝ) (i.val + 1)) ↦
            lt_of_le_of_lt (Nat.cast_nonneg _) hx.1)]
      rw [hmeas_eq, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc]
      norm_num
    · rw [ite_eq_right hij]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hi : x ∈ Ioc (i.val : ℝ) (i.val + 1)
      · have hnj : x ∉ Ioc (j.val : ℝ) (j.val + 1) := by
          intro hj
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
            linarith [hi.2, hj.1]
          · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
            linarith [hj.2, hi.1]
        simp [hi, hnj]
      · simp [hi]
  have hcard : N ≤ Module.finrank ℝ AiryL2 := by
    simpa [N] using horth.linearIndependent.fintype_card_le_finrank
  omega

/-- A complete ordered eigensystem `(ev, ef)` for the stochastic Airy form `airyForm B hB`. -/
structure AiryEigenbasis (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) where
  /-- Ordered eigenvalues `λ₀ ≤ λ₁ ≤ ⋯` tending to `+∞`. -/
  ev : ℕ → ℝ
  /-- Corresponding variational eigenfunctions in `AiryFormSpace`. -/
  ef : ℕ → AiryFormSpace
  /-- Monotonicity of eigenvalues. -/
  mono : Monotone ev
  /-- Divergence of eigenvalues to `+∞`. -/
  tendsto_atTop : Tendsto ev atTop atTop
  /-- Orthonormality of the eigenfunctions in `AiryL2`. -/
  orthonormal : Orthonormal ℝ (fun r ↦ airyFormInclusion (ef r))
  /-- Parseval identity for `airyFormInclusion u` in `AiryL2`. -/
  hasSum_norm_sq : ∀ u : AiryFormSpace,
    HasSum (fun r ↦ ⟪airyFormInclusion (ef r), airyFormInclusion u⟫_ℝ ^ 2)
      (‖airyFormInclusion u‖ ^ 2)
  /-- Variational eigenvalue equation `Q_B(ef r, v) = ev r * ⟪J(ef r), J v⟫`. -/
  eigen_eq : ∀ (r : ℕ) (v : AiryFormSpace),
    airyForm B hB (ef r) v = ev r * ⟪airyFormInclusion (ef r), airyFormInclusion v⟫_ℝ

/-- Existence of a complete ordered eigensystem for `airyForm B hB`. -/
theorem exists_airyEigenbasis (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    Nonempty (AiryEigenbasis B hB) := by
  have hcoerc := isCoercive_airyShiftedForm B hB
  obtain ⟨b, kappa, u, hmono, htend, _, hJu, heq, _, _⟩ :=
    hcoerc.exists_hilbertBasis_nat_monotone
      isCompactOperator_airyFormInclusion denseRange_airyFormInclusion
      (airyShiftedForm_symm B hB) not_finiteDimensional_airyL2
  refine ⟨⟨fun r ↦ kappa r - airyGardingShift C, u, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij; linarith [hmono hij]
  · rw [tendsto_atTop_atTop] at htend ⊢
    intro M
    obtain ⟨N, hN⟩ := htend (M + airyGardingShift C)
    exact ⟨N, fun r hr ↦ by linarith [hN r hr]⟩
  · simpa only [hJu] using b.orthonormal
  · intro w
    have hsum := b.hasSum_inner_mul_inner (airyFormInclusion w) (airyFormInclusion w)
    rw [real_inner_self_eq_norm_sq] at hsum
    refine hsum.congr_fun fun r ↦ ?_
    change ⟪airyFormInclusion (u r), airyFormInclusion w⟫_ℝ ^ 2 =
      ⟪airyFormInclusion w, b r⟫_ℝ * ⟪b r, airyFormInclusion w⟫_ℝ
    rw [hJu r, real_inner_comm (airyFormInclusion w), sq]
  · intro r v
    have hsh := heq r v
    simp only [airyShiftedForm, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
      smul_eq_mul] at hsh
    linarith

/-- The `r`-th eigenvalue (`0`-indexed, nondecreasing) of the stochastic Airy operator `H_1(B)`. -/
def airyEigenvalue (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) (r : ℕ) : ℝ :=
  (Classical.choice (exists_airyEigenbasis B hB)).ev r

/-- Each eigenfunction of an `AiryEigenbasis` has unit `AiryL2` norm. -/
@[simp]
theorem AiryEigenbasis.norm_ef {B : ℝ → ℝ} {C : ℝ} {hB : IsAdmissibleNoise B C}
    (S : AiryEigenbasis B hB) (r : ℕ) : ‖airyFormInclusion (S.ef r)‖ = 1 :=
  S.orthonormal.1 r

/-- Lower bound for any vector orthogonal to the first `r` eigenfunctions of an eigensystem. -/
theorem AiryEigenbasis.le_form_of_orth {B : ℝ → ℝ} {C : ℝ} {hB : IsAdmissibleNoise B C}
    (S : AiryEigenbasis B hB) {r : ℕ} {u : AiryFormSpace}
    (horth : ∀ j : Fin r, ⟪airyFormInclusion (S.ef j.val), airyFormInclusion u⟫_ℝ = 0) :
    S.ev r * ‖airyFormInclusion u‖ ^ 2 ≤ airyForm B hB u u := by
  set β := airyGardingShift C
  -- Bessel inequality in the shifted coercive form `B_β`:
  -- for every `M ≥ r`, `∑_{j=r}^{M-1} (ev j + β) c_j^2 ≤ B_β(u, u)`.
  have hbessel (M : ℕ) :
      ∑ j ∈ Finset.range M, (S.ev j + β) *
        ⟪airyFormInclusion (S.ef j), airyFormInclusion u⟫_ℝ ^ 2 ≤
        airyShiftedForm B hB u u := by
    let c (j : ℕ) : ℝ := ⟪airyFormInclusion (S.ef j), airyFormInclusion u⟫_ℝ
    let w : AiryFormSpace := ∑ j ∈ Finset.range M, c j • S.ef j
    have hnonneg : 0 ≤ airyShiftedForm B hB (u - w) (u - w) :=
      (isCoercive_airyShiftedForm B hB).apply_self_nonneg (u - w)
    have hsh_ev (j : ℕ) (v : AiryFormSpace) :
        airyShiftedForm B hB (S.ef j) v =
          (S.ev j + β) * ⟪airyFormInclusion (S.ef j), airyFormInclusion v⟫_ℝ := by
      simp only [airyShiftedForm, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
        smul_eq_mul, S.eigen_eq j v]; ring
    have hBuw : airyShiftedForm B hB w u =
        ∑ j ∈ Finset.range M, (S.ev j + β) * c j ^ 2 := by
      dsimp only [w]
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, hsh_ev j u]; ring
    have hBww : airyShiftedForm B hB w w =
        ∑ j ∈ Finset.range M, (S.ev j + β) * c j ^ 2 := by
      dsimp only [w]
      rw [map_sum (airyShiftedForm B hB), sum_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, hsh_ev j, map_sum,
        inner_sum]
      have hsum_j : ∑ k ∈ Finset.range M,
          ⟪airyFormInclusion (S.ef j), airyFormInclusion (c k • S.ef k)⟫_ℝ = c j := by
        rw [Finset.sum_eq_single j]
        · rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, S.orthonormal.1 j,
            one_pow, mul_one]
        · intro k _ hkj
          rw [map_smul, inner_smul_right, S.orthonormal.2 (Ne.symm hkj), mul_zero]
        · intro hnot; exact (hnot hj).elim
      rw [hsum_j]; ring
    have hexp : airyShiftedForm B hB (u - w) (u - w) =
        airyShiftedForm B hB u u - 2 * airyShiftedForm B hB w u + airyShiftedForm B hB w w := by
      rw [map_sub (airyShiftedForm B hB), sub_apply, map_sub, map_sub,
        airyShiftedForm_symm B hB u w]
      ring
    linarith
  have hpos_ev (j : ℕ) : 0 ≤ S.ev j + β := by
    have h1 := airyForm_garding B hB (S.ef j)
    have h2 := S.eigen_eq j (S.ef j)
    rw [real_inner_self_eq_norm_sq, S.orthonormal.1 j, one_pow, mul_one] at h2
    rw [S.orthonormal.1 j, one_pow, mul_one] at h1
    linarith [sq_nonneg ‖S.ef j‖]
  have hlower (M : ℕ) :
      (S.ev r + β) * ∑ j ∈ Finset.range M,
        ⟪airyFormInclusion (S.ef j), airyFormInclusion u⟫_ℝ ^ 2 ≤
        airyShiftedForm B hB u u := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hbessel M)
    by_cases hjr : j < r
    · rw [horth ⟨j, hjr⟩]; simp
    · exact mul_le_mul_of_nonneg_right (by linarith [S.mono (not_lt.mp hjr)]) (sq_nonneg _)
  have htend : Tendsto (fun M : ℕ ↦ (S.ev r + β) *
      ∑ j ∈ Finset.range M, ⟪airyFormInclusion (S.ef j), airyFormInclusion u⟫_ℝ ^ 2)
      atTop (𝓝 ((S.ev r + β) * ‖airyFormInclusion u‖ ^ 2)) :=
    (S.hasSum_norm_sq u).tendsto_sum_nat.const_mul _
  have hlim : (S.ev r + β) * ‖airyFormInclusion u‖ ^ 2 ≤ airyShiftedForm B hB u u :=
    le_of_tendsto htend (Eventually.of_forall hlower)
  simp only [airyShiftedForm, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq] at hlim
  linarith

/-- Linear algebra pigeonhole: among any `r + 1` vectors in `AiryFormSpace`, there is a nonzero
linear combination orthogonal in `AiryL2` to any given `r` vectors. -/
private lemma exists_nonzero_comb_orth {r : ℕ} (v : Fin (r + 1) → AiryFormSpace)
    (f : Fin r → AiryL2) :
    ∃ a : Fin (r + 1) → ℝ, a ≠ 0 ∧
      ∀ j : Fin r, ⟪f j, airyFormInclusion (∑ i : Fin (r + 1), a i • v i)⟫_ℝ = 0 := by
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun a j ↦ ⟪f j, airyFormInclusion (∑ i, a i • v i)⟫_ℝ
      map_add' := fun a b ↦ by
        ext j; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, inner_add_right]
      map_smul' := fun c a ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          ← Finset.smul_sum, map_smul, inner_smul_right] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨a, ha_ne, fun j ↦ congrFun (LinearMap.mem_ker.mp ha_ker) j⟩

/-- **Courant--Fischer upper bound**: if `r + 1` linearly independent vectors `v_0, ..., v_r`
satisfy `Q_B(w, w) ≤ M ‖J w‖²` on their span, then `S.ev r ≤ M`. -/
theorem AiryEigenbasis.ev_le_of_span {B : ℝ → ℝ} {C : ℝ} {hB : IsAdmissibleNoise B C}
    (S : AiryEigenbasis B hB) {r : ℕ} {M : ℝ} (v : Fin (r + 1) → AiryFormSpace)
    (hli : LinearIndependent ℝ v)
    (hbd : ∀ a : Fin (r + 1) → ℝ,
      airyForm B hB (∑ i, a i • v i) (∑ i, a i • v i) ≤
        M * ‖airyFormInclusion (∑ i, a i • v i)‖ ^ 2) :
    S.ev r ≤ M := by
  obtain ⟨a, ha_ne, horth⟩ :=
    exists_nonzero_comb_orth v (fun j : Fin r ↦ airyFormInclusion (S.ef j))
  set w : AiryFormSpace := ∑ i, a i • v i
  have hw_ne : w ≠ 0 := by
    intro h0
    have ha0 := (Fintype.linearIndependent_iff.mp hli) a h0
    exact ha_ne (funext ha0)
  have hJw_pos : 0 < ‖airyFormInclusion w‖ ^ 2 := by
    have : airyFormInclusion w ≠ 0 :=
      fun h0 ↦ hw_ne (airyFormInclusion_injective (by simpa using h0))
    exact sq_pos_of_pos (norm_pos_iff.mpr this)
  have hlow := S.le_form_of_orth horth
  have hhi := hbd a
  nlinarith

/-- **Courant--Fischer lower bound**: if `M ‖J u‖² ≤ Q_B(u, u)` holds on the `AiryL2`-orthogonal
complement of `r` vectors `f_0, ..., f_{r-1}`, then `M ≤ S.ev r`. -/
theorem AiryEigenbasis.le_ev_of_orth {B : ℝ → ℝ} {C : ℝ} {hB : IsAdmissibleNoise B C}
    (S : AiryEigenbasis B hB) {r : ℕ} {M : ℝ} (f : Fin r → AiryL2)
    (hbd : ∀ u : AiryFormSpace,
      (∀ j : Fin r, ⟪f j, airyFormInclusion u⟫_ℝ = 0) →
      M * ‖airyFormInclusion u‖ ^ 2 ≤ airyForm B hB u u) :
    M ≤ S.ev r := by
  obtain ⟨a, ha_ne, horth⟩ := exists_nonzero_comb_orth (fun i : Fin (r + 1) ↦ S.ef i.val) f
  set w : AiryFormSpace := ∑ i : Fin (r + 1), a i • S.ef i.val
  have hJw_sq : ‖airyFormInclusion w‖ ^ 2 = ∑ i : Fin (r + 1), (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
        S.orthonormal.1 i.val, one_pow, mul_one, sq]
    · intro j _ hji
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
        S.orthonormal.2 (Fin.val_ne_of_ne hji), mul_zero, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hJw_pos : 0 < ‖airyFormInclusion w‖ ^ 2 := by
    rw [hJw_sq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, a i₀ ≠ 0 := Function.ne_iff.mp ha_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i)) (Finset.mem_univ i₀))
  have hQ_eq : airyForm B hB w w = ∑ i : Fin (r + 1), S.ev i.val * (a i) ^ 2 := by
    dsimp only [w]
    rw [map_sum (airyForm B hB), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, S.eigen_eq i.val, map_sum,
      inner_sum, Finset.sum_eq_single i]
    · rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, S.orthonormal.1 i.val,
        one_pow, mul_one]; ring
    · intro j _ hji
      rw [map_smul, inner_smul_right, S.orthonormal.2 (Fin.val_ne_of_ne (Ne.symm hji)), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hQ_le : airyForm B hB w w ≤ S.ev r * ‖airyFormInclusion w‖ ^ 2 := by
    rw [hQ_eq, hJw_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (S.mono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)
  have hlow := hbd w horth
  nlinarith

/-- Any two `AiryEigenbasis`s for `airyForm B hB` have identical eigenvalue sequences. -/
theorem AiryEigenbasis.ev_eq {B : ℝ → ℝ} {C : ℝ} {hB : IsAdmissibleNoise B C}
    (S₁ S₂ : AiryEigenbasis B hB) (r : ℕ) : S₁.ev r = S₂.ev r := by
  have hle (A₁ A₂ : AiryEigenbasis B hB) : A₁.ev r ≤ A₂.ev r :=
    A₂.le_ev_of_orth (fun j : Fin r ↦ airyFormInclusion (A₁.ef j.val))
      (fun _ horth ↦ A₁.le_form_of_orth horth)
  exact le_antisymm (hle S₁ S₂) (hle S₂ S₁)

/-- `airyEigenvalue B hB r` agrees with `S.ev r` for any eigenbasis `S`. -/
theorem airyEigenvalue_eq_of_basis {B : ℝ → ℝ} {C : ℝ} {hB : IsAdmissibleNoise B C}
    (S : AiryEigenbasis B hB) (r : ℕ) : airyEigenvalue B hB r = S.ev r :=
  AiryEigenbasis.ev_eq _ S r

/-- Monotonicity of `airyEigenvalue B hB`. -/
theorem airyEigenvalue_mono (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    Monotone (airyEigenvalue B hB) :=
  (Classical.choice (exists_airyEigenbasis B hB)).mono

/-- `airyEigenvalue B hB r → +∞` as `r → ∞`. -/
theorem tendsto_airyEigenvalue_atTop (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    Tendsto (airyEigenvalue B hB) atTop atTop :=
  (Classical.choice (exists_airyEigenbasis B hB)).tendsto_atTop

/-- Courant--Fischer upper bound for `airyEigenvalue`. -/
theorem airyEigenvalue_le_of_span (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    {r : ℕ} {M : ℝ} (v : Fin (r + 1) → AiryFormSpace) (hli : LinearIndependent ℝ v)
    (hbd : ∀ a : Fin (r + 1) → ℝ,
      airyForm B hB (∑ i, a i • v i) (∑ i, a i • v i) ≤
        M * ‖airyFormInclusion (∑ i, a i • v i)‖ ^ 2) :
    airyEigenvalue B hB r ≤ M :=
  (Classical.choice (exists_airyEigenbasis B hB)).ev_le_of_span v hli hbd

/-- Courant--Fischer lower bound for `airyEigenvalue`. -/
theorem le_airyEigenvalue_of_orth (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    {r : ℕ} {M : ℝ} (f : Fin r → AiryL2)
    (hbd : ∀ u : AiryFormSpace,
      (∀ j : Fin r, ⟪f j, airyFormInclusion u⟫_ℝ = 0) →
      M * ‖airyFormInclusion u‖ ^ 2 ≤ airyForm B hB u u) :
    M ≤ airyEigenvalue B hB r :=
  (Classical.choice (exists_airyEigenbasis B hB)).le_ev_of_orth f hbd

/-- Comparison monotonicity: if `Q_{B₁}(u, u) ≤ Q_{B₂}(u, u)` for all `u`, then
`airyEigenvalue B₁ h₁ r ≤ airyEigenvalue B₂ h₂ r`. -/
theorem airyEigenvalue_le_of_form_le {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (hle : ∀ u : AiryFormSpace, airyForm B₁ h₁ u u ≤ airyForm B₂ h₂ u u) (r : ℕ) :
    airyEigenvalue B₁ h₁ r ≤ airyEigenvalue B₂ h₂ r := by
  let S₁ := Classical.choice (exists_airyEigenbasis B₁ h₁)
  exact le_airyEigenvalue_of_orth B₂ h₂ (fun j : Fin r ↦ airyFormInclusion (S₁.ef j.val))
    fun u horth ↦ (S₁.le_form_of_orth horth).trans (hle u)

/-- `airyEigenvalue` depends only on `B` on `[0, ∞)` and is independent of `C`. -/
theorem airyEigenvalue_congr_on {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (heq : ∀ x ≥ 0, B₁ x = B₂ x) (r : ℕ) :
    airyEigenvalue B₁ h₁ r = airyEigenvalue B₂ h₂ r :=
  le_antisymm
    (airyEigenvalue_le_of_form_le h₁ h₂ (fun u ↦ (airyForm_congr_on h₁ h₂ heq u u).le) r)
    (airyEigenvalue_le_of_form_le h₂ h₁ (fun u ↦ (airyForm_congr_on h₁ h₂ heq u u).ge) r)

/-- `airyEigenvalue` is independent of the admissibility constant `C`. -/
theorem airyEigenvalue_congr_C (B : ℝ → ℝ) {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B C₁) (h₂ : IsAdmissibleNoise B C₂) (r : ℕ) :
    airyEigenvalue B h₁ r = airyEigenvalue B h₂ r :=
  airyEigenvalue_congr_on h₁ h₂ (fun _ _ ↦ rfl) r

/-! ### Unique continuation and strict monotonicity under positive ramp shifts -/

private lemma memLp_Ioc_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioc a b)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound
    ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)


/-- **Unique continuation** for eigenfunctions of `airyForm B hB`: if `u` solves the variational
eigenvalue equation `Q_B(u, φ) = μ ⟪J u, J φ⟫` for all `φ : AiryFormSpace` and `airyEval u`
vanishes on `[0, 1]`, then `u = 0`. -/
theorem airyEigenfunc_unique_continuation (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    {μ : ℝ} {u : AiryFormSpace}
    (heig : ∀ φ : AiryFormSpace,
      airyForm B hB u φ = μ * ⟪airyFormInclusion u, airyFormInclusion φ⟫_ℝ)
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, airyEval u x = 0) : u = 0 := by
  -- Show `airyEval u x = 0` for all `x ∈ [1, T]` for every `T > 1`, using a 2D linear ODE!
  have hvanish (T : ℝ) (hT : 1 < T) : ∀ x ∈ Icc (1 : ℝ) T, airyEval u x = 0 := by
    let a : ℝ := 1 / 2
    have ha : 0 < a := by norm_num
    have ha_lt1 : a < 1 := by norm_num [a]
    have haT : a < T := by linarith
    -- Define `w = u' - 2 B̄ u` and `q = (x + 2 B̃' - μ) u - 2 B̄ u'` on `(a, T]`.
    let w : ℝ → ℝ := fun x ↦ airyDeriv u x - 2 * airyNoiseOsc B x * airyEval u x
    let q : ℝ → ℝ := fun x ↦ (x + 2 * airyNoiseDeriv B x - μ) * airyEval u x -
      2 * airyNoiseOsc B x * airyDeriv u x
    have hsub_aT : Ioc a T ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha.trans hx.1
    have hsub_cc : Icc a T ⊆ Ici (0 : ℝ) := fun x hx ↦ ha.le.trans hx.1
    have hu_cc : ContinuousOn (airyEval u) (Icc a T) := (continuousOn_airyEval u).mono hsub_cc
    have ho_cc : ContinuousOn (airyNoiseOsc B) (Icc a T) :=
      (continuousOn_airyNoiseOsc hB.continuousOn).mono hsub_cc
    have hd_cc : ContinuousOn (airyNoiseDeriv B) (Icc a T) :=
      (continuousOn_airyNoiseDeriv hB.continuousOn).mono hsub_cc
    have hu'_mem : MemLp (airyDeriv u : ℝ → ℝ) 2 (volume.restrict (Ioc a T)) :=
      (Lp.memLp (airyDeriv u)).mono_measure (restrict_le_airyMeasure hsub_aT)
    have hw_mem : MemLp w 2 (volume.restrict (Ioc a T)) := by
      have h2 : MemLp (fun x ↦ 2 * airyNoiseOsc B x * airyEval u x) 2 (volume.restrict (Ioc a T)) :=
        memLp_Ioc_of_continuousOn ((continuousOn_const.mul ho_cc).mul hu_cc)
      exact hu'_mem.sub h2
    have hq_int : IntegrableOn q (Ioc a T) volume := by
      have h1 : IntegrableOn (fun x ↦ (x + 2 * airyNoiseDeriv B x - μ) * airyEval u x)
          (Ioc a T) volume :=
        ((((continuous_id.continuousOn.add (continuousOn_const.mul hd_cc)).sub
          continuousOn_const).mul hu_cc)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      obtain ⟨Mo, hMo⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_const.mul ho_cc)
      have h2 : IntegrableOn (fun x ↦ 2 * airyNoiseOsc B x * airyDeriv u x) (Ioc a T) volume :=
        (integrableOn_Ioc_of_airyL2 (airyDeriv u) ha.le (b := T)).bdd_mul
          ((continuousOn_const.mul ho_cc).aestronglyMeasurable measurableSet_Icc |>.mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              exact hMo x (Ioc_subset_Icc_self hx))
      exact h1.sub h2
    let W : ℝ → ℝ := fun x ↦ ∫ t in a..x, q t
    have hW_cont : ContinuousOn W (Icc a T) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le haT.le).mpr hq_int)
        (left_mem_uIcc (a := a) (b := T))
      simpa [W, uIcc_of_le haT.le] using hprim
    have hW_mem : MemLp W 2 (volume.restrict (Ioc a T)) :=
      memLp_Ioc_of_continuousOn hW_cont
    -- Du Bois--Reymond: build test function `φ` supported on `[a, T]` with `φ' = (w - W) - c`.
    let c : ℝ := (T - a)⁻¹ * ∫ t in Ioc a T, (w t - W t)
    let gφ_fn : ℝ → ℝ := Set.indicator (Ioc a T) (fun t ↦ w t - W t - c)
    have hfin_aT : IsFiniteMeasure (volume.restrict (Ioc a T)) := ⟨by simp [Real.volume_Ioc]⟩
    have hgφ_mem : MemLp gφ_fn 2 airyMeasure := by
      have h1 : MemLp (fun t ↦ w t - W t - c) 2 (volume.restrict (Ioc a T)) :=
        (hw_mem.sub hW_mem).sub (memLp_const c)
      rw [congrArg (fun μ ↦ MemLp gφ_fn 2 μ) airyMeasure_def]
      exact (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr (by
        rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_aT]; exact h1)
    let gφ : AiryL2 := hgφ_mem.toLp gφ_fn
    have hgφ_int_zero : ∫ t in Ioc a T, (w t - W t - c) = 0 := by
      have h1 : IntegrableOn (fun t ↦ w t - W t) (Ioc a T) volume :=
        (hw_mem.sub hW_mem).integrable one_le_two
      rw [integral_sub h1 (integrableOn_const (μ := volume) (hs := by simp [Real.volume_Ioc])),
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
      dsimp only [c]; field_simp [show T - a ≠ 0 by linarith]; ring
    have hgφ_prim_zero (x : ℝ) (hx : 0 ≤ x) (hout : x ≤ a ∨ T ≤ x) :
        ∫ t in (0 : ℝ)..x, (gφ : ℝ → ℝ) t = 0 := by
      rw [intervalIntegral.integral_of_le hx]
      have hae : (gφ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] gφ_fn :=
        ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1)
          (MemLp.coeFn_toLp hgφ_mem)
      rw [integral_congr_ae hae]
      dsimp only [gφ_fn]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      rcases hout with hxa | hTx
      · have hempty : Ioc a T ∩ Ioc (0 : ℝ) x = ∅ := by
          ext t; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; linarith
        rw [hempty, Measure.restrict_empty, integral_zero_measure]
      · have hinter : Ioc a T ∩ Ioc (0 : ℝ) x = Ioc a T := by
          ext t; simp only [mem_inter_iff, mem_Ioc]
          exact ⟨And.left, fun h ↦ ⟨h, ha.trans h.1, h.2.trans hTx⟩⟩
        rw [hinter]; exact hgφ_int_zero
    have hwφ : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (gφ : ℝ → ℝ) t)
        2 airyMeasure := by
      have hcont_p : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (gφ : ℝ → ℝ) t) (Ici 0) := by
        refine Metric.continuousOn_iff.mpr fun x hx r hr ↦ ?_
        by_cases h0 : ‖gφ‖ = 0
        · exact ⟨1, zero_lt_one, fun y hy _ ↦ by
            rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_of_airyL2 gφ le_rfl hy)
              (intervalIntegrable_of_airyL2 gφ le_rfl hx)]
            have hbd := abs_intervalIntegral_airyL2_le gφ hx hy
            rw [h0, mul_zero] at hbd; exact hbd.trans_lt hr⟩
        · have hpos : 0 < ‖gφ‖ := (norm_nonneg _).lt_of_ne' h0
          refine ⟨(r / ‖gφ‖) ^ 2, by positivity, fun y hy hxy ↦ ?_⟩
          rw [Real.dist_eq] at hxy ⊢
          rw [intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_of_airyL2 gφ le_rfl hy)
            (intervalIntegrable_of_airyL2 gφ le_rfl hx)]
          have hsqrt : Real.sqrt |y - x| < r / ‖gφ‖ := by
            rw [← Real.sqrt_sq (div_nonneg hr.le hpos.le)]
            exact Real.sqrt_lt_sqrt (abs_nonneg _) hxy
          exact (abs_intervalIntegral_airyL2_le gφ hx hy).trans_lt
            ((mul_lt_mul_of_pos_right hsqrt hpos).trans_eq (div_mul_cancel₀ r hpos.ne'))
      have hdom : MemLp (Set.indicator (Ioc (0 : ℝ) T)
          (fun _ : ℝ ↦ Real.sqrt (1 + T) * (Real.sqrt T * ‖gφ‖))) 2 airyMeasure :=
        memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _
          (Or.inr (airyMeasure_Ioc_lt_top _ _).ne)
      refine hdom.mono' (aestronglyMeasurable_airyMeasure_of_continuousOn
        ((Continuous.continuousOn (by fun_prop)).mul (hcont_p.mono Ioi_subset_Ici_self))) ?_
      filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      by_cases hxT : x ≤ T
      · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) T from ⟨hx, hxT⟩)]
        have hbd := abs_integral_Ioc_airyL2_le gφ le_rfl hx.le
        rw [sub_zero] at hbd
        exact mul_le_mul (Real.sqrt_le_sqrt (by linarith))
          (hbd.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxT) (norm_nonneg _)))
          (abs_nonneg _) (Real.sqrt_nonneg _)
      · rw [Set.indicator_of_notMem (by simp [hxT]),
          hgφ_prim_zero x hx.le (Or.inr (not_le.mp hxT).le), abs_zero, mul_zero]
    let φ : AiryFormSpace := mkAiryFormSpace gφ hwφ
    have hφ_deriv_ae : (airyDeriv φ : ℝ → ℝ) =ᵐ[airyMeasure] gφ_fn := by
      rw [airyDeriv_mkAiryFormSpace]; exact MemLp.coeFn_toLp hgφ_mem
    have hφ_eval_out (x : ℝ) (hx : 0 ≤ x) (hout : x ≤ a ∨ T ≤ x) : airyEval φ x = 0 := by
      rw [airyEval_def, airyDeriv_mkAiryFormSpace]; exact hgφ_prim_zero x hx hout
    have hφ_eval_in (x : ℝ) (hx : x ∈ Ioc a T) :
        airyEval φ x = ∫ t in Ioc a x, (w t - W t - c) := by
      rw [airyEval_def, airyDeriv_mkAiryFormSpace,
        intervalIntegral.integral_of_le (ha.trans hx.1).le]
      have hae := ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1)
        (MemLp.coeFn_toLp hgφ_mem)
      rw [integral_congr_ae hae]
      dsimp only [gφ_fn]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      have hinter : Ioc a T ∩ Ioc (0 : ℝ) x = Ioc a x := by
        ext t; simp only [mem_inter_iff, mem_Ioc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1.1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx.2⟩, ha.trans h1, h2⟩⟩
      rw [hinter]
    -- Plug `φ` into the variational equation: `∫_{Ioc a T} (w * φ' + q * φ) = 0`.
    have hvar : ∫ x in Ioc a T, (w x * (w x - W x - c) + q x * airyEval φ x) = 0 := by
      have h0 := heig φ
      rw [airyForm_apply_eq_integral, L2.inner_def, ← integral_const_mul] at h0
      -- Both integrals vanish a.e. outside `Ioc a T`!
      have hsub_int : ∫ x, (airyDeriv u x * airyDeriv φ x +
          (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval φ x -
          2 * airyNoiseOsc B x * (airyDeriv u x * airyEval φ x + airyEval u x * airyDeriv φ x) -
          μ * ⟪airyFormInclusion u x, airyFormInclusion φ x⟫_ℝ) ∂airyMeasure = 0 := by
        -- Compute directly via `integral_sub` of the LHS and RHS of `h0`.
        have hLHS_int := integrable_airyForm_integrand B hB u φ
        have hRHS_int : Integrable (fun x ↦ μ * ⟪airyFormInclusion u x, airyFormInclusion φ x⟫_ℝ)
            airyMeasure := (L2.integrable_inner _ _).const_mul μ
        rw [integral_sub hLHS_int hRHS_int, h0, sub_self]
      have hcongr : ∫ x, (airyDeriv u x * airyDeriv φ x +
          (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval φ x -
          2 * airyNoiseOsc B x * (airyDeriv u x * airyEval φ x + airyEval u x * airyDeriv φ x) -
          μ * ⟪airyFormInclusion u x, airyFormInclusion φ x⟫_ℝ) ∂airyMeasure =
          ∫ x, Set.indicator (Ioc a T) (fun x ↦ w x * (w x - W x - c) + q x * airyEval φ x) x
            ∂airyMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [ae_pos_airyMeasure, hφ_deriv_ae, airyFormInclusion_ae_eq u,
          airyFormInclusion_ae_eq φ] with x (hx : 0 < x) hdφ hju hjφ
        rw [RCLike.inner_apply, conj_trivial, hju, hjφ, hdφ]
        dsimp only [gφ_fn]
        by_cases hxaT : x ∈ Ioc a T
        · rw [Set.indicator_of_mem hxaT, Set.indicator_of_mem hxaT]
          dsimp only [w, q]; ring
        · rw [Set.indicator_of_notMem hxaT, Set.indicator_of_notMem hxaT]
          have hout : x ≤ a ∨ T ≤ x := by
            by_contra hnot; push Not at hnot; exact hxaT ⟨hnot.1, hnot.2.le⟩
          rw [hφ_eval_out x hx.le hout]; ring
      have hmeas_eq : airyMeasure.restrict (Ioc a T) = volume.restrict (Ioc a T) := by
        rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_aT]
      rw [hcongr, integral_indicator measurableSet_Ioc, hmeas_eq] at hsub_int
      exact hsub_int
    -- Fubini on `∫_{Ioc a T} q(x) * φ(x) dx = -∫_{Ioc a T} W(t) * (w t - W t - c) dt`!
    have hfub : ∫ x in Ioc a T, q x * airyEval φ x =
        -∫ t in Ioc a T, W t * (w t - W t - c) := by
      let μT := volume.restrict (Ioc a T)
      have _ : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Ioc]⟩
      have hf_int : Integrable (fun t ↦ w t - W t - c) μT :=
        ((hw_mem.sub hW_mem).sub (memLp_const c)).integrable one_le_two
      have hprod : Integrable (fun p : ℝ × ℝ ↦ q p.1 * (w p.2 - W p.2 - c)) (μT.prod μT) :=
        hq_int.mul_prod hf_int
      have hset_m : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      have h1 : ∫ p in {p : ℝ × ℝ | p.2 ≤ p.1}, q p.1 * (w p.2 - W p.2 - c) ∂(μT.prod μT) =
          ∫ x in Ioc a T, q x * airyEval φ x := by
        rw [← integral_indicator hset_m, integral_prod _ (hprod.indicator hset_m)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [show (fun t ↦ Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p : ℝ × ℝ ↦ q p.1 * (w p.2 - W p.2 - c)) (x, t)) =
            Set.indicator (Iic x) (fun t ↦ q x * (w t - W t - c)) from by
          funext t; by_cases h : t ≤ x <;> simp [h]]
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Iic_inter_Ioc_of_le hx.2, integral_const_mul, ← hφ_eval_in x hx]
      have h2 : ∫ p in {p : ℝ × ℝ | p.2 ≤ p.1}, q p.1 * (w p.2 - W p.2 - c) ∂(μT.prod μT) =
          ∫ t in Ioc a T, (W T - W t) * (w t - W t - c) := by
        rw [← integral_indicator hset_m, integral_prod_symm _ (hprod.indicator hset_m)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [show (fun x ↦ Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p : ℝ × ℝ ↦ q p.1 * (w p.2 - W p.2 - c)) (x, t)) =
            Set.indicator (Ici t) (fun x ↦ q x * (w t - W t - c)) from by
          funext x; by_cases h : t ≤ x <;> simp [h]]
        have hinter : Ici t ∩ Ioc a T = Icc t T := by
          ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.1.trans_le h1, h2⟩⟩
        rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          hinter, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, integral_mul_const]
        have hWT : ∫ x in Ioc t T, q x = W T - W t := by
          dsimp only [W]
          rw [← intervalIntegral.integral_of_le ht.2]
          exact (intervalIntegral.integral_interval_sub_left
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le haT.le).mpr hq_int)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
              (hq_int.mono_set (Ioc_subset_Ioc_right ht.2)))).symm
        rw [hWT]
      have hWT_zero : ∫ t in Ioc a T, W T * (w t - W t - c) = 0 := by
        rw [integral_const_mul, hgφ_int_zero, mul_zero]
      have hW_sub : IntegrableOn (fun t ↦ W t * (w t - W t - c)) (Ioc a T) volume :=
        hW_mem.integrable_mul ((hw_mem.sub hW_mem).sub (memLp_const c))
      rw [← h1, h2]
      calc ∫ t in Ioc a T, (W T - W t) * (w t - W t - c)
          = ∫ t in Ioc a T, (W T * (w t - W t - c) - W t * (w t - W t - c)) :=
            setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ sub_mul _ _ _
        _ = (∫ t in Ioc a T, W T * (w t - W t - c)) - ∫ t in Ioc a T, W t * (w t - W t - c) :=
            integral_sub (hf_int.const_mul (W T)) hW_sub
        _ = -∫ t in Ioc a T, W t * (w t - W t - c) := by rw [hWT_zero, zero_sub]
    -- Hence `∫_{Ioc a T} (w - W - c)^2 = 0`, so `w = c + W` a.e. on `Ioc a T`!
    have hsq_zero : ∫ t in Ioc a T, (w t - W t - c) ^ 2 = 0 := by
      have h1 : IntegrableOn (fun x ↦ w x * (w x - W x - c)) (Ioc a T) volume :=
        hw_mem.integrable_mul ((hw_mem.sub hW_mem).sub (memLp_const c))
      have h2 : IntegrableOn (fun x ↦ q x * airyEval φ x) (Ioc a T) volume := by
        obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((continuousOn_airyEval φ).mono hsub_cc)
        exact hq_int.mul_bdd ((continuousOn_airyEval φ).aestronglyMeasurable measurableSet_Ici
          |>.mono_measure (Measure.restrict_mono (fun x (hx : x ∈ Ioc a T) ↦ (ha.trans hx.1).le)
            le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              exact hMφ x (Ioc_subset_Icc_self hx))
      have h3 : IntegrableOn (fun x ↦ W x * (w x - W x - c)) (Ioc a T) volume :=
        hW_mem.integrable_mul ((hw_mem.sub hW_mem).sub (memLp_const c))
      have h4 : IntegrableOn (fun x ↦ c * (w x - W x - c)) (Ioc a T) volume :=
        (((hw_mem.sub hW_mem).sub (memLp_const c)).integrable one_le_two).const_mul c
      rw [integral_add h1 h2, hfub] at hvar
      have hc0 : ∫ x in Ioc a T, c * (w x - W x - c) = 0 := by
        rw [integral_const_mul, hgφ_int_zero, mul_zero]
      have h13 : IntegrableOn (fun x ↦ w x * (w x - W x - c) - W x * (w x - W x - c))
          (Ioc a T) volume := h1.sub h3
      have hsub_eq : ∫ x in Ioc a T, (w x - W x - c) ^ 2 =
          ((∫ x in Ioc a T, w x * (w x - W x - c)) - ∫ x in Ioc a T, W x * (w x - W x - c)) -
            ∫ x in Ioc a T, c * (w x - W x - c) := by
        rw [← integral_sub h1 h3, ← integral_sub h13 h4]
        refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
      linarith
    have hw_ae : (fun t ↦ w t - W t - c) =ᵐ[volume.restrict (Ioc a T)] 0 := by
      have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (((hw_mem.sub hW_mem).sub (memLp_const c)).integrable_sq)).mp hsq_zero
      filter_upwards [hsq_ae] with t ht
      exact sq_eq_zero_iff.mp ht
    -- Let `w̃ = c + W`: `u' = 2 B̄ u + w̃` and `w̃' = (x + 2 B̃' - μ - 4 B̄²) u - 2 B̄ w̃`.
    let wtilde : ℝ → ℝ := fun x ↦ c + W x
    have hwtilde_cont : ContinuousOn wtilde (Icc a T) := continuousOn_const.add hW_cont
    have hu'_ae : (airyDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc a T)]
        fun t ↦ 2 * airyNoiseOsc B t * airyEval u t + wtilde t := by
      filter_upwards [hw_ae] with t ht
      dsimp only [w, wtilde, Pi.zero_apply] at ht ⊢; linarith
    have hu_int_eq (x : ℝ) (hx : x ∈ Icc a T) :
        airyEval u x = airyEval u a +
          ∫ t in a..x, (2 * airyNoiseOsc B t * airyEval u t + wtilde t) := by
      have h1 := intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_airyL2 (airyDeriv u) le_rfl (ha.le.trans hx.1))
        (intervalIntegrable_of_airyL2 (airyDeriv u) le_rfl ha.le)
      rw [← airyEval_def, ← airyEval_def] at h1
      have h2 : ∫ t in a..x, (airyDeriv u : ℝ → ℝ) t =
          ∫ t in a..x, (2 * airyNoiseOsc B t * airyEval u t + wtilde t) := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2)
          hu'_ae)
      linarith
    have hq_ae : q =ᵐ[volume.restrict (Ioc a T)] fun t ↦
        (t + 2 * airyNoiseDeriv B t - μ - 4 * airyNoiseOsc B t ^ 2) * airyEval u t -
          2 * airyNoiseOsc B t * wtilde t := by
      filter_upwards [hu'_ae] with t ht
      dsimp only [q]; rw [ht]; ring
    have hwtilde_int_eq (x : ℝ) (hx : x ∈ Icc a T) :
        wtilde x = c + ∫ t in a..x,
          ((t + 2 * airyNoiseDeriv B t - μ - 4 * airyNoiseOsc B t ^ 2) * airyEval u t -
            2 * airyNoiseOsc B t * wtilde t) := by
      dsimp only [wtilde, W]
      congr 1
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2)
        hq_ae)
    -- Right-hand derivatives of `y(x) = (airyEval u x, wtilde x)` on `[1, T)`!
    let f1 : ℝ → ℝ := fun t ↦ 2 * airyNoiseOsc B t * airyEval u t + wtilde t
    let f2 : ℝ → ℝ := fun t ↦
      (t + 2 * airyNoiseDeriv B t - μ - 4 * airyNoiseOsc B t ^ 2) * airyEval u t -
        2 * airyNoiseOsc B t * wtilde t
    have hf1_cont : ContinuousOn f1 (Icc a T) :=
      ((continuousOn_const.mul ho_cc).mul hu_cc).add hwtilde_cont
    have hf2_cont : ContinuousOn f2 (Icc a T) :=
      ((((continuous_id.continuousOn.add (continuousOn_const.mul hd_cc)).sub
        continuousOn_const).sub (continuousOn_const.mul (ho_cc.pow 2))).mul hu_cc).sub
        ((continuousOn_const.mul ho_cc).mul hwtilde_cont)
    -- First deduce `wtilde 1 = 0` from `airyEval u = 0` on `[a, 1]`!
    have hwtilde_one : wtilde 1 = 0 := by
      have h0_on : ∀ x ∈ Ico a 1, wtilde x = 0 := by
        intro x hx
        have hderiv0 : HasDerivWithinAt (airyEval u) 0 (Ici x) x := by
          refine (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq ?_
            (hzero x ⟨ha.le.trans hx.1, hx.2.le⟩)
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds hx.2] with y hy hyx
          exact hzero y ⟨ha.le.trans (hx.1.trans hyx), hy.le⟩
        have hderiv1 : HasDerivWithinAt (airyEval u) (f1 x) (Ici x) x := by
          have hint_ax : IntervalIntegrable f1 volume a x := by
            refine (hf1_cont.mono ?_).intervalIntegrable
            rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right (hx.2.le.trans hT.le)
          have hIcc_nhds : Icc a T ∈ 𝓝[Ioi x] x := by
            rw [mem_nhdsWithin]
            exact ⟨Iio T, isOpen_Iio, hx.2.trans hT,
              fun y ⟨hy1, hy2⟩ ↦ ⟨hx.1.trans hy2.le, hy1.le⟩⟩
          have hftc_x := intervalIntegral.integral_hasDerivWithinAt_right hint_ax
            (s := Ici x) (t := Ioi x)
            ⟨Icc a T, hIcc_nhds, hf1_cont.aestronglyMeasurable measurableSet_Icc⟩
            ((hf1_cont x ⟨hx.1, hx.2.le.trans hT.le⟩).mono_of_mem_nhdsWithin hIcc_nhds)
          refine (hftc_x.const_add (airyEval u a)).congr_of_eventuallyEq ?_
            (hu_int_eq x ⟨hx.1, hx.2.le.trans hT.le⟩)
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds (hx.2.trans hT)] with y hy hyx
          exact hu_int_eq y ⟨hx.1.trans hyx, hy.le⟩
        have hf1_eq0 : f1 x = 0 :=
          (hderiv1.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
            (hderiv0.derivWithin (uniqueDiffWithinAt_Ici x))
        dsimp only [f1] at hf1_eq0
        rw [hzero x ⟨ha.le.trans hx.1, hx.2.le⟩, mul_zero, zero_add] at hf1_eq0
        exact hf1_eq0
      have hlim : Tendsto wtilde (𝓝[<] (1 : ℝ)) (𝓝 (wtilde 1)) :=
        (hwtilde_cont 1 ⟨ha_lt1.le, hT.le⟩).mono_left (by
          rw [nhdsWithin_le_iff, mem_nhdsWithin]
          exact ⟨Ioi a, isOpen_Ioi, ha_lt1, fun z ⟨hz1, hz2⟩ ↦ ⟨hz1.le, hz2.le.trans hT.le⟩⟩)
      have hlim0 : Tendsto wtilde (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Ioi_mem_nhds ha_lt1] with z hz1 hz2
        exact (h0_on z ⟨hz1.le, hz2⟩).symm
      exact tendsto_nhds_unique hlim hlim0
    -- Now apply Grönwall's uniqueness theorem to `y(x) = (airyEval u x, wtilde x)` on `[1, T]`!
    let y : ℝ → ℝ × ℝ := fun x ↦ (airyEval u x, wtilde x)
    let y' : ℝ → ℝ × ℝ := fun x ↦ (f1 x, f2 x)
    have hy_cont : ContinuousOn y (Icc 1 T) :=
      (hu_cc.mono (Icc_subset_Icc_left ha_lt1.le)).prodMk
        (hwtilde_cont.mono (Icc_subset_Icc_left ha_lt1.le))
    have hy_deriv : ∀ x ∈ Ico (1 : ℝ) T, HasDerivWithinAt y (y' x) (Ici x) x := by
      intro x hx
      have hx_in : x ∈ Icc a T := ⟨ha_lt1.le.trans hx.1, hx.2.le⟩
      have hIcc_nhds : Icc a T ∈ 𝓝[Ioi x] x := by
        rw [mem_nhdsWithin]
        exact ⟨Iio T, isOpen_Iio, hx.2,
          fun z ⟨hz1, hz2⟩ ↦ ⟨hx_in.1.trans hz2.le, hz1.le⟩⟩
      have hd1 : HasDerivWithinAt (airyEval u) (f1 x) (Ici x) x := by
        have hint_ax : IntervalIntegrable f1 volume a x :=
          (hf1_cont.mono (by
            rw [uIcc_of_le hx_in.1]; exact Icc_subset_Icc_right hx_in.2)).intervalIntegrable
        have hftc := intervalIntegral.integral_hasDerivWithinAt_right hint_ax
          (s := Ici x) (t := Ioi x)
          ⟨Icc a T, hIcc_nhds, hf1_cont.aestronglyMeasurable measurableSet_Icc⟩
          ((hf1_cont x hx_in).mono_of_mem_nhdsWithin hIcc_nhds)
        refine (hftc.const_add (airyEval u a)).congr_of_eventuallyEq ?_ (hu_int_eq x hx_in)
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds hx.2] with z hz hzx
        exact hu_int_eq z ⟨hx_in.1.trans hzx, hz.le⟩
      have hd2 : HasDerivWithinAt wtilde (f2 x) (Ici x) x := by
        have hint_ax : IntervalIntegrable f2 volume a x :=
          (hf2_cont.mono (by
            rw [uIcc_of_le hx_in.1]; exact Icc_subset_Icc_right hx_in.2)).intervalIntegrable
        have hftc := intervalIntegral.integral_hasDerivWithinAt_right hint_ax
          (s := Ici x) (t := Ioi x)
          ⟨Icc a T, hIcc_nhds, hf2_cont.aestronglyMeasurable measurableSet_Icc⟩
          ((hf2_cont x hx_in).mono_of_mem_nhdsWithin hIcc_nhds)
        refine (hftc.const_add c).congr_of_eventuallyEq ?_ (hwtilde_int_eq x hx_in)
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds hx.2] with z hz hzx
        exact hwtilde_int_eq z ⟨hx_in.1.trans hzx, hz.le⟩
      exact hd1.prodMk hd2
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun t ↦ 2 * airyNoiseOsc B t) (continuousOn_const.mul ho_cc)
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun t ↦ t + 2 * airyNoiseDeriv B t - μ - 4 * airyNoiseOsc B t ^ 2)
      (((continuous_id.continuousOn.add (continuousOn_const.mul hd_cc)).sub
        continuousOn_const).sub (continuousOn_const.mul (ho_cc.pow 2)))
    let K : ℝ := max (|M1| + 1) (|M2| + |M1|)
    have hgron := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) hy_cont hy_deriv
      (by simp [y, hzero 1 ⟨zero_le_one, le_rfl⟩, hwtilde_one]) fun x hx ↦ by
        have hx_in : x ∈ Icc a T := ⟨by linarith [ha_lt1, hx.1], hx.2.le⟩
        have hb1 : |2 * airyNoiseOsc B x| ≤ |M1| :=
          (Real.norm_eq_abs _ ▸ hM1 x hx_in).trans (le_abs_self _)
        have hb2 : |x + 2 * airyNoiseDeriv B x - μ - 4 * airyNoiseOsc B x ^ 2| ≤ |M2| :=
          (Real.norm_eq_abs _ ▸ hM2 x hx_in).trans (le_abs_self _)
        have hy1 : |airyEval u x| ≤ ‖y x‖ := by
          rw [← Real.norm_eq_abs]; exact norm_fst_le (y x)
        have hy2 : |wtilde x| ≤ ‖y x‖ := by
          rw [← Real.norm_eq_abs]; exact norm_snd_le (y x)
        rw [Prod.norm_def, max_le_iff]
        constructor
        · rw [Real.norm_eq_abs]
          calc |f1 x| ≤ |2 * airyNoiseOsc B x * airyEval u x| + |wtilde x| := abs_add_le _ _
            _ = |2 * airyNoiseOsc B x| * |airyEval u x| + |wtilde x| := by rw [abs_mul]
            _ ≤ |M1| * ‖y x‖ + 1 * ‖y x‖ := by
                nlinarith [mul_le_mul hb1 hy1 (abs_nonneg _) (abs_nonneg _), hy2]
            _ = (|M1| + 1) * ‖y x‖ := by ring
            _ ≤ K * ‖y x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        · rw [Real.norm_eq_abs]
          calc |f2 x| ≤ |(x + 2 * airyNoiseDeriv B x - μ - 4 * airyNoiseOsc B x ^ 2) *
                  airyEval u x| + |2 * airyNoiseOsc B x * wtilde x| := abs_sub _ _
            _ = |x + 2 * airyNoiseDeriv B x - μ - 4 * airyNoiseOsc B x ^ 2| * |airyEval u x| +
                  |2 * airyNoiseOsc B x| * |wtilde x| := by rw [abs_mul, abs_mul]
            _ ≤ |M2| * ‖y x‖ + |M1| * ‖y x‖ :=
                add_le_add (mul_le_mul hb2 hy1 (abs_nonneg _) (abs_nonneg _))
                  (mul_le_mul hb1 hy2 (abs_nonneg _) (abs_nonneg _))
            _ = (|M2| + |M1|) * ‖y x‖ := by ring
            _ ≤ K * ‖y x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    intro x hx
    exact congrArg Prod.fst (hgron x hx)
  -- Hence `airyEval u x = 0` for all `x ≥ 0`, so `airyFormInclusion u = 0`, so `u = 0`!
  have hall_zero : ∀ x ≥ 0, airyEval u x = 0 := fun x hx ↦ by
    by_cases h1 : x ≤ 1
    · exact hzero x ⟨hx, h1⟩
    · exact hvanish (x + 1) (by linarith) x ⟨(not_le.mp h1).le, by linarith⟩
  have hJu0 : airyFormInclusion u = 0 := by
    apply Lp.ext
    filter_upwards [ae_pos_airyMeasure, airyFormInclusion_ae_eq u, Lp.coeFn_zero ℝ 2 airyMeasure]
      with x (hx : 0 < x) h1 h2
    rw [h1, h2, Pi.zero_apply, hall_zero x hx.le]
  exact airyFormInclusion_injective (by simpa using hJu0)

/-- **Strict monotonicity** of every stochastic Airy eigenvalue under a positive ramp shift
`B ↦ B + δ min(·, 1)` (`δ > 0`). -/
theorem airyEigenvalue_lt_add_min_one (B : ℝ → ℝ) {C δ : ℝ} (hB : IsAdmissibleNoise B C)
    (hδ : 0 < δ) (r : ℕ) :
    airyEigenvalue B hB r <
      airyEigenvalue (fun x ↦ B x + δ * min x 1) (hB.add (isAdmissibleNoise_min_one hδ.le)) r := by
  set B' : ℝ → ℝ := fun x ↦ B x + δ * min x 1
  have hB' : IsAdmissibleNoise B' (C + δ) := hB.add (isAdmissibleNoise_min_one hδ.le)
  have hle : airyEigenvalue B hB r ≤ airyEigenvalue B' hB' r := by
    refine airyEigenvalue_le_of_form_le hB hB' (fun u ↦ ?_) r
    rw [airyForm_add_min_one B hB hδ.le u u]
    have hnonneg : 0 ≤ ∫ x in Ioc (0 : ℝ) 1, airyEval u x * airyEval u x :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_self_nonneg _
    nlinarith
  refine hle.lt_of_ne fun heq ↦ ?_
  let S := Classical.choice (exists_airyEigenbasis B hB)
  let S' := Classical.choice (exists_airyEigenbasis B' hB')
  have hSev : S.ev r = airyEigenvalue B hB r := (airyEigenvalue_eq_of_basis S r).symm
  have hS'ev : S'.ev r = airyEigenvalue B' hB' r := (airyEigenvalue_eq_of_basis S' r).symm
  obtain ⟨a, ha_ne, horth⟩ := exists_nonzero_comb_orth
    (fun i : Fin (r + 1) ↦ S'.ef i.val) (fun j : Fin r ↦ airyFormInclusion (S.ef j.val))
  set w : AiryFormSpace := ∑ i : Fin (r + 1), a i • S'.ef i.val
  have hJw_sq : ‖airyFormInclusion w‖ ^ 2 = ∑ i : Fin (r + 1), (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
        S'.orthonormal.1 i.val, one_pow, mul_one, sq]
    · intro j _ hji
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
        S'.orthonormal.2 (Fin.val_ne_of_ne hji), mul_zero, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero] at hJw_sq
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, a i₀ ≠ 0 := Function.ne_iff.mp ha_ne
    have hpos : 0 < ∑ i : Fin (r + 1), (a i) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i)) (Finset.mem_univ i₀))
    linarith
  have hQ'_eq : airyForm B' hB' w w = ∑ i : Fin (r + 1), S'.ev i.val * (a i) ^ 2 := by
    dsimp only [w]
    rw [map_sum (airyForm B' hB'), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, S'.eigen_eq i.val, map_sum,
      inner_sum, Finset.sum_eq_single i]
    · rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, S'.orthonormal.1 i.val,
        one_pow, mul_one]; ring
    · intro j _ hji
      rw [map_smul, inner_smul_right, S'.orthonormal.2 (Fin.val_ne_of_ne (Ne.symm hji)), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hQ'_le : airyForm B' hB' w w ≤ S'.ev r * ‖airyFormInclusion w‖ ^ 2 := by
    rw [hQ'_eq, hJw_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (S'.mono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)
  have hQ_ge : S.ev r * ‖airyFormInclusion w‖ ^ 2 ≤ airyForm B hB w w := S.le_form_of_orth horth
  have hshift := airyForm_add_min_one B hB hδ.le w w
  have hint_nonneg : 0 ≤ ∫ x in Ioc (0 : ℝ) 1, airyEval w x * airyEval w x :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_self_nonneg _
  -- Equality forces BOTH `∫_0^1 w^2 = 0` AND `a_i ≠ 0 → S'.ev i = S'.ev r`!
  have hint_zero : ∫ x in Ioc (0 : ℝ) 1, airyEval w x ^ 2 = 0 := by
    have : ∫ x in Ioc (0 : ℝ) 1, airyEval w x * airyEval w x = 0 := by nlinarith
    simpa only [sq] using this
  have hw_zero_01 : ∀ x ∈ Icc (0 : ℝ) 1, airyEval w x = 0 := by
    have hae0 : (fun x ↦ airyEval w x ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((((continuousOn_airyEval w).pow 2).mono
          (fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦ hx.1)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)).mp hint_zero
    have hcont : ContinuousOn (fun x ↦ airyEval w x ^ 2) (Icc (0 : ℝ) 1) :=
      ((continuousOn_airyEval w).pow 2).mono (fun x hx ↦ hx.1)
    intro x hx
    by_contra hne
    have hpos : 0 < airyEval w x ^ 2 := sq_pos_of_ne_zero hne
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousOn_iff.mp hcont x hx (airyEval w x ^ 2 / 2)
      (by positivity)
    -- Find a subinterval of positive measure in `Ioc 0 1 ∩ ball x δ'`.
    let lo := max 0 (x - δ' / 2)
    let hi := min 1 (x + δ' / 2)
    have hlohi : lo < hi := by
      simp only [lo, hi, lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    have hsub : Ioc lo hi ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
    have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub hae0
    have hpos_vol : volume (Ioc lo hi) ≠ 0 := by
      rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlohi)).ne'
    have _ : (ae (volume.restrict (Ioc lo hi))).NeBot :=
      ae_neBot.mpr (by rw [Ne, Measure.restrict_eq_zero]; exact hpos_vol)
    obtain ⟨z, hz1, hz2⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Ioc)).exists
    have hz_in : z ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (hsub hz2)
    have hdist : dist z x < δ' := by
      rw [Real.dist_eq, abs_lt]
      have hlo : x - δ' / 2 < z := (le_max_right 0 (x - δ' / 2)).trans_lt hz2.1
      have hhi : z ≤ x + δ' / 2 := hz2.2.trans (min_le_right 1 (x + δ' / 2))
      constructor <;> linarith
    have hlt := hball z hz_in hdist
    dsimp only [Pi.zero_apply] at hz1
    rw [hz1, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hlt
    linarith
  -- Every component `i` with `a i ≠ 0` has `S'.ev i = S'.ev r`, so `w` is an eigenfunction of `B'`!
  have ha_eig (i : Fin (r + 1)) (hai : a i ≠ 0) : S'.ev i.val = S'.ev r := by
    by_contra hne
    have hlt : S'.ev i.val < S'.ev r := (S'.mono (Nat.lt_succ_iff.mp i.isLt)).lt_of_ne hne
    have hstrict : ∑ j : Fin (r + 1), S'.ev j.val * (a j) ^ 2 <
        ∑ j : Fin (r + 1), S'.ev r * (a j) ^ 2 :=
      Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right
        (S'.mono (Nat.lt_succ_iff.mp j.isLt)) (sq_nonneg _))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero hai)⟩
    rw [← Finset.mul_sum, ← hJw_sq, ← hQ'_eq] at hstrict
    nlinarith
  have hw_eig (φ : AiryFormSpace) :
      airyForm B' hB' w φ = S'.ev r * ⟪airyFormInclusion w, airyFormInclusion φ⟫_ℝ := by
    dsimp only [w]
    rw [map_sum, sum_apply, map_sum, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, S'.eigen_eq i.val φ, map_smul,
      inner_smul_left, conj_trivial]
    by_cases hai : a i = 0
    · simp [hai]
    · rw [ha_eig i hai]; ring
  exact hw_ne (airyEigenfunc_unique_continuation B' hB' hw_eig hw_zero_01)

end ProbabilityTheory
