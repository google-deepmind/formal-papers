module

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Local-Topology Setwise Sequential Compactness on Configuration Spaces

Setwise local-topology sequential compactness for probability measures on `PointConfig S` over a
proper metric Borel space `S`, supporting Ruelle–Georgii existence of continuum Gibbs measures:

1. **Abstract Cantor diagonalization** (`exists_strictMono_diagonal`).
2. **Dominated setwise sequential compactness** (`exists_subseq_setwise_of_le_smul`,
   `exists_subseq_setwise_of_eventually_le_smul`) on countably generated finite measure spaces via
   `Lp ℝ 2 ρ` separability, Hilbert weak compactness, and Radon–Nikodym densities.
3. **Sequential projective-limit extension** (`exists_measure_map_frestrictLe_eq`) via
   `Measure.condKernel` and Ionescu–Tulcea `ProbabilityTheory.Kernel.trajMeasure`.
4. **Concentric shell decomposition and local-topology compactness** on `PointConfig S`
   (`shellBall`, `shell`, `ShellSpinSpace`, `shellDecompEquiv`, `shellPrefix`,
   `shellPrefixReassemble`, `exists_subseq_tendsto_setwise_of_eventually_le_smul`,
   `exists_subseq_tendsto_setwise_of_eventually_le_windowPoisson`).

## Main declarations (`ProbabilityTheory.*`)

- `exists_strictMono_diagonal`, `exists_subseq_setwise_of_le_smul`,
  `exists_subseq_setwise_of_eventually_le_smul`, `exists_measure_map_frestrictLe_eq`
- `shellBall`, `shell`, `ShellSpinSpace`, `ShellSpinSpace.cfg`, `ShellSpinSpace.ext`,
  `ShellSpinSpace.empty`, `instStandardBorelSpaceShellSpinSpace`, `shellDecomp`,
  `shellReassemble`, `shellDecompEquiv`, `shellPrefix`, `shellPrefixReassemble`
- `exists_subseq_tendsto_setwise_of_eventually_le_smul`,
  `exists_subseq_tendsto_setwise_of_eventually_le_windowPoisson`,
  `exists_nontrivial_localCompactness_witness`
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Preorder Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Abstract Cantor diagonalization -/

section CantorDiagonal

private noncomputable def diagonalBuild (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ k (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ, StrictMono θ ∧ P k (ψ ∘ θ)) :
    ℕ → {f : ℕ → ℕ // StrictMono f}
  | 0 => let h := hstep 0 id strictMono_id; ⟨h.choose, h.choose_spec.1⟩
  | n + 1 =>
    let prev := diagonalBuild P hstep n
    let h := hstep (n + 1) prev.val prev.property
    ⟨prev.val ∘ h.choose, prev.property.comp h.choose_spec.1⟩

/-- **Abstract Cantor diagonalization**: if a family `P : ℕ → (ℕ → ℕ) → Prop` is closed under
passing to strictly increasing subsequences and shifting by `k`, and every strictly increasing `ψ`
admits a strictly increasing refinement `ψ ∘ θ` satisfying `P k`, then a single strictly increasing
`φ : ℕ → ℕ` satisfies `P k φ` for every `k : ℕ`. -/
theorem exists_strictMono_diagonal (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ k (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ, StrictMono θ ∧ P k (ψ ∘ θ))
    (hsub : ∀ k {ψ α : ℕ → ℕ}, StrictMono α → P k ψ → P k (ψ ∘ α))
    (hshift : ∀ k {ψ : ℕ → ℕ}, P k (fun j ↦ ψ (k + j)) → P k ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P k φ := by
  let build := diagonalBuild P hstep
  have hbuild_P : ∀ k, P k (build k).val := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 id strictMono_id).choose_spec.2
    | succ n => exact (hstep (n + 1) (build n).val (build n).property).choose_spec.2
  have hfactor : ∀ k m, k ≤ m → ∃ α, StrictMono α ∧ (build m).val = (build k).val ∘ α := by
    intro k m hkm; induction hkm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      rcases ih with ⟨α, hα, hcomp⟩
      let θ := (hstep (m + 1) (build m).val (build m).property).choose
      have hθ : StrictMono θ := (hstep (m + 1) (build m).val (build m).property).choose_spec.1
      have hsucc : (build (m + 1)).val = (build m).val ∘ θ := rfl
      exact ⟨α ∘ θ, hα.comp hθ, by rw [hsucc, hcomp, Function.comp_assoc]⟩
  let φ : ℕ → ℕ := fun n ↦ (build n).val n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    let θ := (hstep (n + 1) (build n).val (build n).property).choose
    have hθ : StrictMono θ := (hstep (n + 1) (build n).val (build n).property).choose_spec.1
    exact ((build n).property (Nat.lt_succ_self n)).trans_le ((build n).property.monotone
        (hθ.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun k ↦ hshift k ?_⟩
  let β : ℕ → ℕ := fun j ↦ (hfactor k (k + j) (Nat.le_add_right k j)).choose (k + j)
  have heq : (fun j ↦ φ (k + j)) = (build k).val ∘ β := funext fun j ↦
    congrFun (hfactor k (k + j) (Nat.le_add_right k j)).choose_spec.2 (k + j)
  have hβ_mono : StrictMono β := fun j₁ j₂ hj ↦ by
    have hlt : φ (k + j₁) < φ (k + j₂) := hφ_mono (Nat.add_lt_add_left hj k)
    rw [congrFun heq j₁, congrFun heq j₂] at hlt; exact ((build k).property.lt_iff_lt).mp hlt
  rw [heq]; exact hsub k hβ_mono (hbuild_P k)

end CantorDiagonal

/-! ### Dominated weak/setwise sequential compactness via `L²(ρ)` -/

section DominatedSetwiseCompactness

private lemma exists_subseq_weak_tendsto_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {u : ℕ → H} {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : H), StrictMono φ ∧
      ∀ g : H, Tendsto (fun j ↦ ⟪g, u (φ j)⟫) atTop (𝓝 ⟪g, v⟫) := by
  have : Nonempty H := ⟨0⟩
  obtain ⟨dseq, hdseq⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := exists_strictMono_diagonal
    (fun m ψ ↦ ∃ c : ℝ, Tendsto (fun j ↦ ⟪dseq m, u (ψ j)⟫) atTop (𝓝 c))
    (fun m ψ _ ↦ by
      have hmem : ∀ j, ⟪dseq m, u (ψ j)⟫ ∈ Set.Icc (-(‖dseq m‖ * M)) (‖dseq m‖ * M) := fun j ↦ by
        rw [Set.mem_Icc, ← abs_le]
        exact (abs_real_inner_le_norm (dseq m) (u (ψ j))).trans
          (mul_le_mul_of_nonneg_left (hu (ψ j)) (norm_nonneg _))
      obtain ⟨c, _, θ, hθ_mono, hθ_tend⟩ := isCompact_Icc.tendsto_subseq hmem
      exact ⟨θ, hθ_mono, c, hθ_tend⟩)
    (fun _ _ _ hα ⟨c, hc⟩ ↦ ⟨c, hc.comp hα.tendsto_atTop⟩)
    (fun m _ ⟨c, hc⟩ ↦ ⟨c, (tendsto_add_atTop_iff_nat m).mp (by simpa [add_comm] using hc)⟩)
  have hall_cauchy : ∀ g : H, CauchySeq (fun j ↦ ⟪g, u (φ j)⟫) := fun g ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let δ : ℝ := ε / (3 * (M + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨m, hm⟩ := hdseq.exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
    have hdist_gm : ‖g - dseq m‖ < δ := by
      rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hm
    obtain ⟨c, hc⟩ := hφ_conv m
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have h1 : |⟪g - dseq m, u (φ i)⟫| ≤ δ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hdist_gm.le (hu (φ i)) (norm_nonneg _) hδ.le)
    have h2 : |⟪g - dseq m, u (φ j)⟫| ≤ δ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hdist_gm.le (hu (φ j)) (norm_nonneg _) hδ.le)
    have hδM : δ * M < ε / 3 := by
      have : M < M + 1 := lt_add_one M
      calc δ * M = ε * M / (3 * (M + 1)) := by dsimp only [δ]; ring
        _ < ε * (M + 1) / (3 * (M + 1)) := by gcongr
        _ = ε / 3 := by field_simp
    have h3 : |⟪dseq m, u (φ i)⟫ - ⟪dseq m, u (φ j)⟫| < ε / 3 := by
      simpa [Real.dist_eq] using hN i hi j hj
    have hdiff : ⟪g, u (φ i)⟫ - ⟪g, u (φ j)⟫ =
        ⟪g - dseq m, u (φ i)⟫ + (⟪dseq m, u (φ i)⟫ - ⟪dseq m, u (φ j)⟫) -
          ⟪g - dseq m, u (φ j)⟫ := by rw [inner_sub_left, inner_sub_left]; ring
    rw [Real.dist_eq, hdiff]
    calc |⟪g - dseq m, u (φ i)⟫ + (⟪dseq m, u (φ i)⟫ - ⟪dseq m, u (φ j)⟫) -
            ⟪g - dseq m, u (φ j)⟫|
        ≤ |⟪g - dseq m, u (φ i)⟫ + (⟪dseq m, u (φ i)⟫ - ⟪dseq m, u (φ j)⟫)| +
            |⟪g - dseq m, u (φ j)⟫| := abs_sub _ _
      _ ≤ (|⟪g - dseq m, u (φ i)⟫| + |⟪dseq m, u (φ i)⟫ - ⟪dseq m, u (φ j)⟫|) +
            |⟪g - dseq m, u (φ j)⟫| := by gcongr; exact abs_add_le _ _
      _ < ε := by linarith
  have hall_tend : ∀ g : H, ∃ c : ℝ, Tendsto (fun j ↦ ⟪g, u (φ j)⟫) atTop (𝓝 c) :=
    fun g ↦ cauchySeq_tendsto_of_complete (hall_cauchy g)
  let Lfun : H → ℝ := fun g ↦ (hall_tend g).choose
  have hLfun : ∀ g : H, Tendsto (fun j ↦ ⟪g, u (φ j)⟫) atTop (𝓝 (Lfun g)) :=
    fun g ↦ (hall_tend g).choose_spec
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun := Lfun
      map_add' := fun g₁ g₂ ↦ tendsto_nhds_unique (hLfun (g₁ + g₂))
        (by simpa [inner_add_left] using (hLfun g₁).add (hLfun g₂))
      map_smul' := fun r g ↦ tendsto_nhds_unique (hLfun (r • g))
        (by simpa [inner_smul_left] using (hLfun g).const_mul r) }
  let L : StrongDual ℝ H := Llin.mkContinuous M fun g ↦ by
    have hle_lim : |Lfun g| ≤ M * ‖g‖ :=
      le_of_tendsto (hLfun g).abs (Eventually.of_forall fun j ↦
        (abs_real_inner_le_norm g (u (φ j))).trans
          ((mul_le_mul_of_nonneg_left (hu (φ j)) (norm_nonneg g)).trans_eq (mul_comm _ _)))
    simpa [Real.norm_eq_abs, Llin] using hle_lim
  let v : H := (InnerProductSpace.toDual ℝ H).symm L
  refine ⟨φ, v, hφ_mono, fun g ↦ ?_⟩
  have hriesz : ⟪g, v⟫ = L g := by rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  rw [hriesz]; exact hLfun g

private lemma tendsto_ennreal_of_tendsto_real {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
    {P : Measure Ω} [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure P] {E : Set Ω}
    (h : Tendsto (fun j ↦ (μ j).real E) atTop (𝓝 (P.real E))) :
    Tendsto (fun j ↦ μ j E) atTop (𝓝 (P E)) := by
  have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have h1 : ∀ j, ENNReal.ofReal ((μ j).real E) = μ j E := fun _ ↦
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h2 : ENNReal.ofReal (P.real E) = P E := ENNReal.ofReal_toReal (measure_ne_top _ _)
  simpa [Function.comp_def, h1, h2] using henn

private lemma ae_rnDeriv_toReal_le {Ω : Type*} [MeasurableSpace Ω] {μ ρ : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {C : ℝ≥0} (hle : μ ≤ (C : ℝ≥0∞) • ρ) :
    ∀ᵐ x ∂ρ, (μ.rnDeriv ρ x).toReal ≤ (C : ℝ) := by
  have h_ac : μ ≪ ρ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦
    nonpos_iff_eq_zero.mp ((hle s).trans_eq (by simp [hs]))
  have hint_rn : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := by
    simpa using (integrable_toReal_rnDeriv_mul_iff h_ac (f := fun _ ↦ (1 : ℝ))).mpr
      (integrable_const 1)
  refine ae_le_of_forall_setIntegral_le hint_rn (integrable_const (C : ℝ)) fun s hs _ ↦ ?_
  have hset : ∫ x in s, (μ.rnDeriv ρ x).toReal ∂ρ = μ.real s := by
    simpa [setIntegral_const, smul_eq_mul] using
      setIntegral_toReal_rnDeriv_mul h_ac (f := fun _ ↦ (1 : ℝ)) hs
  rw [hset, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, measureReal_def]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ρ s)) (hle s)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]

/-- **Dominated setwise sequential compactness on a countably generated finite measure space**:
if probability measures `μ n` are uniformly dominated by `(C : ℝ≥0∞) • ρ` for a finite measure `ρ`,
some strictly increasing subsequence `φ` converges setwise and on all bounded measurable functions
to a probability measure `ν ≤ (C : ℝ≥0∞) • ρ`. -/
theorem exists_subseq_setwise_of_le_smul {ρ : Measure Ω} [IsFiniteMeasure ρ] {C : ℝ≥0}
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] (hle : ∀ n, μ n ≤ (C : ℝ≥0∞) • ρ) :
    ∃ (φ : ℕ → ℕ) (ν : Measure Ω),
      StrictMono φ ∧ IsProbabilityMeasure ν ∧ ν ≤ (C : ℝ≥0∞) • ρ ∧
      (∀ (f : Ω → ℝ), Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
        Tendsto (fun j ↦ ∫ x, f x ∂(μ (φ j))) atTop (𝓝 (∫ x, f x ∂ν))) ∧
      (∀ (E : Set Ω), MeasurableSet E →
        Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (ν.real E)) ∧
        Tendsto (fun j ↦ μ (φ j) E) atTop (𝓝 (ν E))) := by
  have h_ac : ∀ n, μ n ≪ ρ := fun n ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦
    nonpos_iff_eq_zero.mp ((hle n s).trans_eq (by simp [hs]))
  let fRaw : ℕ → Ω → ℝ := fun n x ↦ min ((μ n).rnDeriv ρ x).toReal (C : ℝ)
  have hfRaw_meas : ∀ n, Measurable (fRaw n) := fun n ↦
    ((Measure.measurable_rnDeriv (μ n) ρ).ennreal_toReal).min measurable_const
  have hfRaw_nn : ∀ n x, 0 ≤ fRaw n x := fun _ _ ↦ le_min ENNReal.toReal_nonneg C.coe_nonneg
  have hfRaw_le : ∀ n x, fRaw n x ≤ (C : ℝ) := fun _ _ ↦ min_le_right _ _
  have hfRaw_ae : ∀ n, fRaw n =ᵐ[ρ] fun x ↦ ((μ n).rnDeriv ρ x).toReal := fun n ↦
    (ae_rnDeriv_toReal_le (hle n)).mono fun _ hx ↦ min_eq_left hx
  have hfRaw_mem : ∀ n, MemLp (fRaw n) 2 ρ := fun n ↦
    MemLp.of_bound (hfRaw_meas n).aestronglyMeasurable (C : ℝ) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfRaw_nn n x)]; exact hfRaw_le n x)
  let u : ℕ → Lp ℝ 2 ρ := fun n ↦ (hfRaw_mem n).toLp (fRaw n)
  let M : ℝ := (C : ℝ) * Real.sqrt (ρ.real univ)
  have hM_nn : 0 ≤ M := mul_nonneg C.coe_nonneg (Real.sqrt_nonneg _)
  have hu_norm : ∀ n, ‖u n‖ ≤ M := fun n ↦ by
    refine le_of_sq_le_sq ?_ hM_nn
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ x, ⟪u n x, u n x⟫ ∂ρ = ∫ x, fRaw n x * fRaw n x ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [(hfRaw_mem n).coeFn_toLp] with x hx
      change u n x * u n x = fRaw n x * fRaw n x; dsimp only [u]; rw [hx]
    have hbd : ∀ x, ‖fRaw n x * fRaw n x‖ ≤ (C : ℝ) ^ 2 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfRaw_nn n x) (hfRaw_nn n x)), sq]
      exact mul_le_mul (hfRaw_le n x) (hfRaw_le n x) (hfRaw_nn n x) C.coe_nonneg
    have hint : Integrable (fun x ↦ fRaw n x * fRaw n x) ρ :=
      Integrable.of_bound ((hfRaw_meas n).mul (hfRaw_meas n)).aestronglyMeasurable ((C : ℝ) ^ 2)
        (Eventually.of_forall hbd)
    rw [heq]
    exact (integral_mono hint (integrable_const _) fun x ↦
      (Real.norm_eq_abs _ ▸ le_abs_self _).trans (hbd x)).trans_eq (by
      rw [integral_const, smul_eq_mul, mul_comm, mul_pow, Real.sq_sqrt measureReal_nonneg])
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : IsSeparable ρ := inferInstance
  obtain ⟨φ, fLp, hφ_mono, hfLp_tend⟩ := exists_subseq_weak_tendsto_hilbert hM_nn hu_norm
  have hu_inner_eq : ∀ n (g : Ω → ℝ) (hg : MemLp g 2 ρ),
      ⟪hg.toLp g, u n⟫ = ∫ x, g x ∂(μ n) := fun n g hg_mem ↦ by
    have h1 : ⟪hg_mem.toLp g, u n⟫ = ∫ x, g x * fRaw n x ∂ρ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp, (hfRaw_mem n).coeFn_toLp] with x hx1 hx2
      change u n x * (hg_mem.toLp g x) = g x * fRaw n x; dsimp only [u]; rw [hx1, hx2, mul_comm]
    have h2 : ∫ x, g x * fRaw n x ∂ρ = ∫ x, ((μ n).rnDeriv ρ x).toReal * g x ∂ρ := by
      refine integral_congr_ae ?_; filter_upwards [hfRaw_ae n] with x hx; rw [hx, mul_comm]
    rw [h1, h2, integral_toReal_rnDeriv_mul (h_ac n)]
  have hfLp_set_bounds : ∀ E : Set Ω, MeasurableSet E →
      0 ≤ ∫ x in E, fLp x ∂ρ ∧ ∫ x in E, fLp x ∂ρ ≤ (C : ℝ) * ρ.real E := fun E hE ↦ by
    let gE : Lp ℝ 2 ρ := indicatorConstLp 2 hE (measure_ne_top ρ E) (1 : ℝ)
    have htend : Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (∫ x in E, fLp x ∂ρ)) := by
      have h_eq : ∀ j, ⟪gE, u (φ j)⟫ = (μ (φ j)).real E := fun j ↦ by
        rw [L2.inner_indicatorConstLp_one hE (measure_ne_top ρ E)]
        have hset : ∫ x in E, u (φ j) x ∂ρ = ∫ x in E, ((μ (φ j)).rnDeriv ρ x).toReal ∂ρ := by
          refine setIntegral_congr_ae hE ?_
          filter_upwards [(hfRaw_mem (φ j)).coeFn_toLp, hfRaw_ae (φ j)] with x hx1 hx2 _
          dsimp only [u]; rw [hx1, hx2]
        simpa [hset, setIntegral_const, smul_eq_mul] using
          setIntegral_toReal_rnDeriv_mul (h_ac (φ j)) (f := fun _ ↦ (1 : ℝ)) hE
      have h_lim : ⟪gE, fLp⟫ = ∫ x in E, fLp x ∂ρ :=
        L2.inner_indicatorConstLp_one hE (measure_ne_top ρ E) fLp
      simpa [h_eq, h_lim] using hfLp_tend gE
    refine ⟨ge_of_tendsto htend (Eventually.of_forall fun _ ↦ measureReal_nonneg),
      le_of_tendsto htend (Eventually.of_forall fun j ↦ ?_)⟩
    rw [measureReal_def, measureReal_def]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ρ E)) (hle (φ j) E)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  have hfLp_int : Integrable (fLp : Ω → ℝ) ρ := (Lp.memLp fLp).integrable one_le_two
  have hfLp_nn : 0 ≤ᵐ[ρ] (fLp : Ω → ℝ) :=
    ae_nonneg_of_forall_setIntegral_nonneg hfLp_int fun E hE _ ↦ (hfLp_set_bounds E hE).1
  have hfLp_leC : (fLp : Ω → ℝ) ≤ᵐ[ρ] fun _ ↦ (C : ℝ) :=
    ae_le_of_forall_setIntegral_le hfLp_int (integrable_const (C : ℝ)) fun E hE _ ↦ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]; exact (hfLp_set_bounds E hE).2
  let fMeas : Ω → ℝ := (Lp.aestronglyMeasurable fLp).mk fLp
  let f : Ω → ℝ := fun x ↦ max 0 (min (fMeas x) (C : ℝ))
  have hf_meas : Measurable f :=
    measurable_const.max (((Lp.aestronglyMeasurable fLp).stronglyMeasurable_mk.measurable).min
      measurable_const)
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ le_max_left _ _
  have hf_leC : ∀ x, f x ≤ (C : ℝ) := fun _ ↦ max_le C.coe_nonneg (min_le_right _ _)
  have hf_ae : f =ᵐ[ρ] (fLp : Ω → ℝ) := by
    filter_upwards [(Lp.aestronglyMeasurable fLp).ae_eq_mk, hfLp_nn, hfLp_leC] with x hxm hnn hleC
    dsimp only [f, fMeas]
    rw [← hxm, min_eq_left hleC, max_eq_right (show (0 : ℝ) ≤ fLp x from hnn)]
  let ν : Measure Ω := ρ.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hν_le : ν ≤ (C : ℝ≥0∞) • ρ := by
    refine le_trans (withDensity_mono (Eventually.of_forall fun x ↦ ?_)) (by rw [withDensity_const])
    exact (ENNReal.ofReal_le_ofReal (hf_leC x)).trans_eq ENNReal.ofReal_coe_nnreal
  have hν_int : ∀ (h : Ω → ℝ), Measurable h → (∃ B, ∀ x, |h x| ≤ B) →
      Tendsto (fun j ↦ ∫ x, h x ∂(μ (φ j))) atTop (𝓝 (∫ x, h x ∂ν)) := fun h hh ⟨B, hB⟩ ↦ by
    have hh_mem : MemLp h 2 ρ := MemLp.of_bound hh.aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)
    have h_lhs : ∀ j, ⟪hh_mem.toLp h, u (φ j)⟫ = ∫ x, h x ∂(μ (φ j)) := fun j ↦
      hu_inner_eq (φ j) h hh_mem
    have h_rhs : ⟪hh_mem.toLp h, fLp⟫ = ∫ x, h x ∂ν := by
      have h1 : ⟪hh_mem.toLp h, fLp⟫ = ∫ x, f x * h x ∂ρ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hh_mem.coeFn_toLp, hf_ae] with x hx1 hx2
        change fLp x * (hh_mem.toLp h x) = f x * h x; rw [hx1, hx2]
      have h2 : ∫ x, h x ∂ν = ∫ x, (ENNReal.ofReal (f x)).toReal • h x ∂ρ :=
        integral_withDensity_eq_integral_toReal_smul (hf_meas.ennreal_ofReal)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) h
      rw [h1, h2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x)])
    simpa [h_lhs, h_rhs] using hfLp_tend (hh_mem.toLp h)
  have hν_prob : IsProbabilityMeasure ν := by
    have h1 := hν_int (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
    have h_eq : ∀ j, (∫ _ : Ω, (1 : ℝ) ∂(μ (φ j))) = 1 := fun _ ↦ by simp
    exact isProbabilityMeasure_iff_real.mpr (by simpa [h_eq] using h1 : (1 : ℝ) = ν.real univ).symm
  refine ⟨φ, ν, hφ_mono, hν_prob, hν_le, hν_int, fun E hE ↦ ?_⟩
  have hreal : Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (ν.real E)) := by
    have hind := hν_int (E.indicator 1) (measurable_const.indicator hE)
      ⟨1, fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]⟩
    simpa [integral_indicator_one hE] using hind
  exact ⟨hreal, tendsto_ennreal_of_tendsto_real hreal⟩

/-- **Dominated setwise sequential compactness (eventually dominated version)**: same conclusion as
`exists_subseq_setwise_of_le_smul`, requiring domination `μ n ≤ (C : ℝ≥0∞) • ρ` only eventually. -/
theorem exists_subseq_setwise_of_eventually_le_smul {ρ : Measure Ω} [IsFiniteMeasure ρ] {C : ℝ≥0}
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    (hle : ∀ᶠ n in atTop, μ n ≤ (C : ℝ≥0∞) • ρ) :
    ∃ (φ : ℕ → ℕ) (ν : Measure Ω),
      StrictMono φ ∧ IsProbabilityMeasure ν ∧ ν ≤ (C : ℝ≥0∞) • ρ ∧
      (∀ (f : Ω → ℝ), Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
        Tendsto (fun j ↦ ∫ x, f x ∂(μ (φ j))) atTop (𝓝 (∫ x, f x ∂ν))) ∧
      (∀ (E : Set Ω), MeasurableSet E →
        Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (ν.real E)) ∧
        Tendsto (fun j ↦ μ (φ j) E) atTop (𝓝 (ν E))) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  obtain ⟨ψ, ν, hψ_mono, hν_prob, hν_le, h_int, h_set⟩ :=
    exists_subseq_setwise_of_le_smul (ρ := ρ) (C := C) (μ := fun n ↦ μ (n + N₀))
      (fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  exact ⟨fun j ↦ ψ j + N₀, ν, fun _ _ h ↦ Nat.add_lt_add_right (hψ_mono h) N₀,
    hν_prob, hν_le, h_int, h_set⟩

end DominatedSetwiseCompactness

/-! ### Sequential projective-limit extension for standard Borel spaces -/

section ProjectiveLimit

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]

private def prefixStepEquiv (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)] (n : ℕ) :
    (∀ i : Finset.Iic (n + 1), X i) ≃ᵐ ((∀ i : Finset.Iic n, X i) × X (n + 1)) where
  toFun η := (frestrictLe₂ (Nat.le_succ n) η, η ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
  invFun p i :=
    if h : i.val ≤ n then p.1 ⟨i.val, Finset.mem_Iic.mpr h⟩
    else cast (congrArg X (Nat.le_antisymm (Finset.mem_Iic.mp i.property)
      (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))).symm) p.2
  left_inv η := by
    funext i; by_cases h : i.val ≤ n
    · simp only [dite_eq_left h, frestrictLe₂_apply]
    · have hi : i.val = n + 1 := Nat.le_antisymm (Finset.mem_Iic.mp i.property)
        (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
      cases i with | mk k hk => subst hi; simp only [dite_eq_right h]; rfl
  right_inv p := by
    ext i
    · dsimp only [frestrictLe₂_apply]; rw [dite_eq_left (Finset.mem_Iic.mp i.property)]
    · dsimp only; rw [dite_eq_right (Nat.not_succ_le_self n)]; rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i : Finset.Iic n ↦
      measurable_pi_apply (a := (⟨i.val, Finset.Iic_subset_Iic.mpr (Nat.le_succ n) i.property⟩ :
        Finset.Iic (n + 1))))
      |>.prodMk (measurable_pi_apply (a := (⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ :
        Finset.Iic (n + 1))))
  measurable_invFun := by
    rw [measurable_pi_iff]; intro i; simp only [Equiv.coe_fn_symm_mk]
    by_cases h : i.val ≤ n
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (a := (⟨i.val, Finset.mem_Iic.mpr h⟩ : Finset.Iic n))).comp
        measurable_fst
    · have hi : i.val = n + 1 := Nat.le_antisymm (Finset.mem_Iic.mp i.property)
        (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
      cases i with
      | mk k hk => subst hi; simp only [dite_eq_right h, cast_eq]; exact measurable_snd

/-- **Sequential projective-limit extension** on nonempty standard Borel spaces: given a consistent
family of probability measures `ν n` on the finite prefixes `∀ i : Finset.Iic n, X i`, there exists
a probability measure `P` on `∀ n : ℕ, X n` with `P.map (frestrictLe n) = ν n` for all `n`. -/
theorem exists_measure_map_frestrictLe_eq
    (ν : (n : ℕ) → Measure (∀ i : Finset.Iic n, X i)) [∀ n, IsProbabilityMeasure (ν n)]
    (hcons : ∀ n, (ν (n + 1)).map (frestrictLe₂ (Nat.le_succ n)) = ν n) :
    ∃ P : Measure (∀ n : ℕ, X n), IsProbabilityMeasure P ∧ ∀ n, P.map (frestrictLe n) = ν n := by
  let ρPair : (n : ℕ) → Measure ((∀ i : Finset.Iic n, X i) × X (n + 1)) :=
    fun n ↦ (ν (n + 1)).map (prefixStepEquiv X n)
  let κ : (n : ℕ) → Kernel (∀ i : Finset.Iic n, X i) (X (n + 1)) := fun n ↦ (ρPair n).condKernel
  have hfst : ∀ n, (ρPair n).fst = ν n := fun n ↦ by
    rw [Measure.fst, Measure.map_map measurable_fst (prefixStepEquiv X n).measurable]
    exact hcons n
  have hdis : ∀ n, ν n ⊗ₘ κ n = ρPair n := fun n ↦ by
    rw [← hfst n]; exact Measure.IsCondKernel.disintegrate
  let μ₀ : Measure (X 0) := (ν 0).map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i))
  let P : Measure (∀ n : ℕ, X n) := Kernel.trajMeasure μ₀ κ
  refine ⟨P, inferInstance, fun n ↦ ?_⟩
  induction n with
  | zero =>
    have hm0 : μ₀.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm = ν 0 := by
      rw [Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable
        (MeasurableEquiv.piUnique _).measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
    have hP0 : P = (Kernel.traj κ 0) ∘ₘ (ν 0) := by dsimp only [P, Kernel.trajMeasure]; rw [hm0]
    rw [hP0, Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  | succ n ih =>
    have hcomp : (fun x : ∀ k : ℕ, X k ↦ (frestrictLe n x, x (n + 1))) =
        (prefixStepEquiv X n) ∘ (frestrictLe (n + 1)) := funext fun _ ↦ rfl
    have hstep := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (μ₀ := μ₀) (κ := κ)
      (a := n)
    change P.map (frestrictLe n) ⊗ₘ κ n =
      P.map (fun x : ∀ k : ℕ, X k ↦ (frestrictLe n x, x (n + 1))) at hstep
    rw [ih, hdis n, hcomp, ← Measure.map_map (prefixStepEquiv X n).measurable
      (measurable_frestrictLe (n + 1))] at hstep
    have hinj := congrArg (fun m ↦ m.map (prefixStepEquiv X n).symm) hstep.symm
    rw [Measure.map_map (prefixStepEquiv X n).symm.measurable (prefixStepEquiv X n).measurable,
      Measure.map_map (prefixStepEquiv X n).symm.measurable (prefixStepEquiv X n).measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at hinj
    exact hinj

end ProjectiveLimit

/-! ### Concentric shell decomposition of `PointConfig S` -/

section ShellBalls

variable {S : Type*} [MetricSpace S]

/-- Closed ball of integer radius `k` centered at `x₀` in `S`. -/
def shellBall (x₀ : S) (k : ℕ) : Set S := Metric.closedBall x₀ (k : ℝ)

/-- Definitional unfolding of `shellBall`. -/
theorem shellBall_def (x₀ : S) (k : ℕ) : shellBall x₀ k = Metric.closedBall x₀ (k : ℝ) := rfl

/-- Every `shellBall x₀ k` is bounded. -/
theorem isBounded_shellBall (x₀ : S) (k : ℕ) : IsBounded (shellBall x₀ k) :=
  Metric.isBounded_closedBall

/-- Monotonicity of `shellBall x₀` in the radius index `k`. -/
theorem shellBall_mono (x₀ : S) : Monotone (shellBall x₀) := fun _ _ h ↦
  Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)

/-- Every bounded set `Λ ⊆ S` is contained in `shellBall x₀ k` for some `k : ℕ`. -/
theorem exists_subset_shellBall (x₀ : S) {Λ : Set S} (hΛ : IsBounded Λ) :
    ∃ k : ℕ, Λ ⊆ shellBall x₀ k := by
  obtain ⟨R, hR⟩ := hΛ.subset_closedBall x₀
  exact ⟨Nat.ceil R, hR.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil R))⟩

/-- Concentric half-open spherical shell `shell x₀ k` partitioning `S`. -/
def shell (x₀ : S) : ℕ → Set S
  | 0 => shellBall x₀ 0
  | k + 1 => shellBall x₀ (k + 1) \ shellBall x₀ k

/-- Base shell `shell x₀ 0 = shellBall x₀ 0`. -/
@[simp, grind =] theorem shell_zero (x₀ : S) : shell x₀ 0 = shellBall x₀ 0 := rfl

/-- Successor shell `shell x₀ (k + 1) = shellBall x₀ (k + 1) \ shellBall x₀ k`. -/
@[simp, grind =] theorem shell_succ (x₀ : S) (k : ℕ) :
    shell x₀ (k + 1) = shellBall x₀ (k + 1) \ shellBall x₀ k := rfl

/-- Every shell `shell x₀ k` is contained in `shellBall x₀ k`. -/
theorem shell_subset_shellBall (x₀ : S) (k : ℕ) : shell x₀ k ⊆ shellBall x₀ k := by
  cases k with | zero => exact Subset.rfl | succ _ => exact Set.sdiff_subset

/-- Every shell `shell x₀ k` is bounded. -/
theorem isBounded_shell (x₀ : S) (k : ℕ) : IsBounded (shell x₀ k) :=
  (isBounded_shellBall x₀ k).subset (shell_subset_shellBall x₀ k)

/-- Shells at indices `> k` are disjoint from `shellBall x₀ k`. -/
theorem disjoint_shell_shellBall_of_lt (x₀ : S) {k m : ℕ} (h : k < m) :
    Disjoint (shell x₀ m) (shellBall x₀ k) := by
  cases m with
  | zero => exact (Nat.not_lt_zero k h).elim
  | succ m =>
    rw [shell_succ, Set.disjoint_left]
    exact fun _ hx hxB ↦ hx.2 (shellBall_mono x₀ (Nat.lt_succ_iff.mp h) hxB)

/-- The concentric shells `shell x₀ k` are pairwise disjoint. -/
theorem shell_pairwiseDisjoint (x₀ : S) : Pairwise (Disjoint on shell x₀) := fun m n hmn ↦ by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact ((disjoint_shell_shellBall_of_lt x₀ h).mono_right (shell_subset_shellBall x₀ m)).symm
  · exact (disjoint_shell_shellBall_of_lt x₀ h).mono_right (shell_subset_shellBall x₀ n)

/-- Finite union of the first `k + 1` shells equals `shellBall x₀ k`. -/
theorem biUnion_shell_eq_shellBall (x₀ : S) (k : ℕ) :
    (⋃ i ∈ Finset.Iic k, shell x₀ i) = shellBall x₀ k := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x; simp only [mem_iUnion, Finset.mem_Iic]
    refine ⟨fun ⟨i, hi, hxi⟩ ↦ shellBall_mono x₀ hi (shell_subset_shellBall x₀ i hxi), fun hx ↦ ?_⟩
    by_cases hxk : x ∈ shellBall x₀ k
    · rw [← ih] at hxk; simp only [mem_iUnion, Finset.mem_Iic] at hxk
      rcases hxk with ⟨i, hi, hxi⟩; exact ⟨i, hi.trans (Nat.le_succ k), hxi⟩
    · exact ⟨k + 1, le_rfl, hx, hxk⟩

/-- The concentric shells cover the entire space `S`. -/
theorem iUnion_shell_eq_univ (x₀ : S) : (⋃ k : ℕ, shell x₀ k) = univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k, hk⟩ := exists_subset_shellBall x₀ (isBounded_singleton (x := x))
  have hx : x ∈ shellBall x₀ k := hk (mem_singleton x)
  rw [← biUnion_shell_eq_shellBall x₀ k] at hx; simp only [mem_iUnion, Finset.mem_Iic] at hx
  rcases hx with ⟨i, _, hxi⟩; exact ⟨i, hxi⟩

/-- Single-shell point-configuration spin space `{η : PointConfig S // η.pts ⊆ shell x₀ k}`. -/
def ShellSpinSpace (x₀ : S) (k : ℕ) : Type _ := {η : PointConfig S // η.pts ⊆ shell x₀ k}

/-- Underlying `PointConfig S` of a shell spin. -/
def ShellSpinSpace.cfg {x₀ : S} {k : ℕ} (η : ShellSpinSpace x₀ k) : PointConfig S := η.val

/-- Definitional unfolding of `ShellSpinSpace.cfg`. -/
theorem ShellSpinSpace.cfg_def {x₀ : S} {k : ℕ} (η : ShellSpinSpace x₀ k) : η.cfg = η.val := rfl

/-- Every point of `η : ShellSpinSpace x₀ k` lies in `shell x₀ k`. -/
theorem ShellSpinSpace.pts_subset {x₀ : S} {k : ℕ} (η : ShellSpinSpace x₀ k) :
    η.cfg.pts ⊆ shell x₀ k := η.property

/-- Extensionality for `ShellSpinSpace x₀ k`. -/
@[ext] theorem ShellSpinSpace.ext {x₀ : S} {k : ℕ} {η₁ η₂ : ShellSpinSpace x₀ k}
    (h : η₁.cfg = η₂.cfg) : η₁ = η₂ := Subtype.ext h

/-- The empty configuration in `ShellSpinSpace x₀ k`. -/
def ShellSpinSpace.empty (x₀ : S) (k : ℕ) : ShellSpinSpace x₀ k := ⟨PointConfig.empty, by simp⟩

/-- Definitional unfolding of `ShellSpinSpace.empty`. -/
theorem ShellSpinSpace.empty_def (x₀ : S) (k : ℕ) :
    ShellSpinSpace.empty x₀ k = ⟨PointConfig.empty, by simp⟩ := rfl

/-- Underlying configuration of `ShellSpinSpace.empty` is `PointConfig.empty`. -/
@[simp, grind =] theorem ShellSpinSpace.cfg_empty (x₀ : S) (k : ℕ) :
    (ShellSpinSpace.empty x₀ k).cfg = PointConfig.empty := rfl

/-- `ShellSpinSpace x₀ k` is inhabited by the empty configuration. -/
instance instInhabitedShellSpinSpace (x₀ : S) (k : ℕ) : Inhabited (ShellSpinSpace x₀ k) :=
  ⟨ShellSpinSpace.empty x₀ k⟩

/-- Forward shell decomposition sending `ω : PointConfig S` to `k ↦ ω.window (shell x₀ k)`. -/
noncomputable def shellDecomp (x₀ : S) (ω : PointConfig S) (k : ℕ) : ShellSpinSpace x₀ k :=
  ⟨ω.window (shell x₀ k), by rw [PointConfig.pts_window]; exact inter_subset_right⟩

/-- Definitional unfolding of `shellDecomp`. -/
theorem shellDecomp_def (x₀ : S) (ω : PointConfig S) (k : ℕ) :
    shellDecomp x₀ ω k =
      ⟨ω.window (shell x₀ k), by rw [PointConfig.pts_window]; exact inter_subset_right⟩ := rfl

/-- Underlying configuration of `shellDecomp x₀ ω k`. -/
@[simp, grind =] theorem cfg_shellDecomp (x₀ : S) (ω : PointConfig S) (k : ℕ) :
    (shellDecomp x₀ ω k).cfg = ω.window (shell x₀ k) := rfl

private lemma iUnion_shellReassemble_inter_eq (x₀ : S) (ξ : ∀ k : ℕ, ShellSpinSpace x₀ k)
    {Λ : Set S} {N : ℕ} (hN : Λ ⊆ shellBall x₀ N) :
    (⋃ k : ℕ, (ξ k).cfg.pts) ∩ Λ = ⋃ k ∈ (Finset.Iic N : Set ℕ), ((ξ k).cfg.pts ∩ Λ) := by
  ext x; simp only [mem_inter_iff, mem_iUnion, Finset.mem_coe, Finset.mem_Iic]
  refine ⟨fun ⟨⟨k, hxk⟩, hxΛ⟩ ↦ ⟨k, ?_, hxk, hxΛ⟩, fun ⟨k, _, hxk, hxΛ⟩ ↦ ⟨⟨k, hxk⟩, hxΛ⟩⟩
  by_contra hgt
  exact Set.disjoint_left.mp (disjoint_shell_shellBall_of_lt x₀ (Nat.lt_of_not_ge hgt))
    ((ξ k).pts_subset hxk) (hN hxΛ)

/-- The union of shell configurations is locally finite. -/
theorem isLocallyFiniteSet_iUnion_shellReassemble (x₀ : S) (ξ : ∀ k : ℕ, ShellSpinSpace x₀ k) :
    IsLocallyFiniteSet (⋃ k : ℕ, (ξ k).cfg.pts) := by
  rw [isLocallyFiniteSet_iff]; intro Λ hΛ
  obtain ⟨N, hN⟩ := exists_subset_shellBall x₀ hΛ
  rw [iUnion_shellReassemble_inter_eq x₀ ξ hN]
  exact (Finset.Iic N).finite_toSet.biUnion fun k _ ↦ (ξ k).cfg.finite_inter hΛ

/-- Reassembly inverse sending `ξ : ∀ k : ℕ, ShellSpinSpace x₀ k` to `⋃ k, (ξ k).cfg`. -/
noncomputable def shellReassemble (x₀ : S) (ξ : ∀ k : ℕ, ShellSpinSpace x₀ k) : PointConfig S :=
  PointConfig.mk (⋃ k : ℕ, (ξ k).cfg.pts) (isLocallyFiniteSet_iUnion_shellReassemble x₀ ξ)

/-- Definitional unfolding of `shellReassemble`. -/
theorem shellReassemble_def (x₀ : S) (ξ : ∀ k : ℕ, ShellSpinSpace x₀ k) :
    shellReassemble x₀ ξ =
      PointConfig.mk (⋃ k : ℕ, (ξ k).cfg.pts) (isLocallyFiniteSet_iUnion_shellReassemble x₀ ξ) :=
  rfl

/-- Point set of `shellReassemble x₀ ξ`. -/
@[simp, grind =] theorem pts_shellReassemble (x₀ : S) (ξ : ∀ k : ℕ, ShellSpinSpace x₀ k) :
    (shellReassemble x₀ ξ).pts = ⋃ k : ℕ, (ξ k).cfg.pts := rfl

/-- Restricting `shellReassemble x₀ ξ` to `shell x₀ k` recovers `(ξ k).cfg`. -/
@[simp, grind =] theorem window_shell_shellReassemble (x₀ : S) (ξ : ∀ k : ℕ, ShellSpinSpace x₀ k)
    (k : ℕ) : (shellReassemble x₀ ξ).window (shell x₀ k) = (ξ k).cfg := by
  ext x; simp only [PointConfig.pts_window, pts_shellReassemble, mem_inter_iff, mem_iUnion]
  refine ⟨fun ⟨⟨m, hxm⟩, hxk⟩ ↦ ?_, fun hxk ↦ ⟨⟨k, hxk⟩, (ξ k).pts_subset hxk⟩⟩
  have hmk : m = k := by
    by_contra hne
    exact Set.disjoint_left.mp (shell_pairwiseDisjoint x₀ hne) ((ξ m).pts_subset hxm) hxk
  exact hmk ▸ hxm

end ShellBalls

section ShellMeasurable

variable {S : Type*} [MetricSpace S] [MeasurableSpace S]

/-- Subtype measurable space on `ShellSpinSpace x₀ k`. -/
noncomputable instance instMeasurableSpaceShellSpinSpace (x₀ : S) (k : ℕ) :
    MeasurableSpace (ShellSpinSpace x₀ k) := Subtype.instMeasurableSpace

/-- Coercion `ShellSpinSpace.cfg` is measurable. -/
theorem measurable_shellSpinSpace_cfg (x₀ : S) (k : ℕ) :
    Measurable (ShellSpinSpace.cfg (x₀ := x₀) (k := k)) := measurable_subtypeVal

variable [BorelSpace S]

/-- Every `shellBall x₀ k` is Borel measurable. -/
theorem measurableSet_shellBall (x₀ : S) (k : ℕ) : MeasurableSet (shellBall x₀ k) :=
  Metric.isClosed_closedBall.measurableSet

/-- Every shell `shell x₀ k` is Borel measurable. -/
theorem measurableSet_shell (x₀ : S) (k : ℕ) : MeasurableSet (shell x₀ k) := by
  cases k with
  | zero => exact measurableSet_shellBall x₀ 0
  | succ k => exact (measurableSet_shellBall x₀ (k + 1)).diff (measurableSet_shellBall x₀ k)

/-- The subset `{ω : PointConfig S | ω.pts ⊆ shell x₀ k}` is measurable. -/
theorem measurableSet_pts_subset_shell (x₀ : S) (k : ℕ) :
    MeasurableSet {ω : PointConfig S | ω.pts ⊆ shell x₀ k} := by
  have heq : {ω : PointConfig S | ω.pts ⊆ shell x₀ k} =
      ⋂ n : ℕ, (fun ω : PointConfig S ↦ (ω.pts ∩ (shellBall x₀ n \ shell x₀ k)).ncard) ⁻¹' {0} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, Set.mem_preimage, mem_singleton_iff]
    refine ⟨fun hsub n ↦ ?_, fun h0 x hxω ↦ ?_⟩
    · have hemp : ω.pts ∩ (shellBall x₀ n \ shell x₀ k) = ∅ := by
        ext x; exact ⟨fun ⟨hxω, _, hnot⟩ ↦ hnot (hsub hxω), False.elim⟩
      simp [hemp]
    · obtain ⟨n, hn⟩ := exists_subset_shellBall x₀ (isBounded_singleton (x := x))
      by_contra hnot
      have hfin : (ω.pts ∩ (shellBall x₀ n \ shell x₀ k)).Finite :=
        ω.finite_inter ((isBounded_shellBall x₀ n).subset Set.sdiff_subset)
      exact ((Set.ncard_pos hfin).mpr ⟨x, hxω, hn (mem_singleton x), hnot⟩).ne' (h0 n)
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    measurable_ncard_inter_of_isBounded ((isBounded_shellBall x₀ n).subset Set.sdiff_subset)
      ((measurableSet_shellBall x₀ n).diff (measurableSet_shell x₀ k)) (measurableSet_singleton 0)

/-- Measurable equivalence `PointConfig S ≃ᵐ (∀ k : ℕ, ShellSpinSpace x₀ k)` decomposing a
configuration into concentric spherical shells. -/
noncomputable def shellDecompEquiv (x₀ : S) : PointConfig S ≃ᵐ (∀ k : ℕ, ShellSpinSpace x₀ k) where
  toEquiv :=
    { toFun := shellDecomp x₀
      invFun := shellReassemble x₀
      left_inv := fun ω ↦ by
        ext x; simp only [pts_shellReassemble, mem_iUnion, cfg_shellDecomp, PointConfig.pts_window,
          mem_inter_iff]
        refine ⟨fun ⟨_, hxω, _⟩ ↦ hxω, fun hxω ↦ ?_⟩
        have hx : x ∈ ⋃ k : ℕ, shell x₀ k := by rw [iUnion_shell_eq_univ]; trivial
        rcases mem_iUnion.mp hx with ⟨k, hxk⟩; exact ⟨k, hxω, hxk⟩
      right_inv := fun ξ ↦ by
        funext k; apply ShellSpinSpace.ext; rw [cfg_shellDecomp, window_shell_shellReassemble] }
  measurable_toFun := measurable_pi_iff.mpr fun k ↦
    Measurable.subtype_mk (measurable_window_of_measurableSet (measurableSet_shell x₀ k))
  measurable_invFun := by
    rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
    obtain ⟨N, hN⟩ := exists_subset_shellBall x₀ hΛb
    have hncard : (fun ξ : ∀ k : ℕ, ShellSpinSpace x₀ k ↦ ((shellReassemble x₀ ξ).pts ∩ Λ).ncard) =
        fun ξ ↦ ∑ k ∈ Finset.Iic N, ((ξ k).cfg.pts ∩ Λ).ncard := by
      ext ξ; rw [pts_shellReassemble, iUnion_shellReassemble_inter_eq x₀ ξ hN]
      have hdisj : (Finset.Iic N : Set ℕ).PairwiseDisjoint fun k ↦ (ξ k).cfg.pts ∩ Λ :=
        fun k₁ _ k₂ _ hk ↦ (shell_pairwiseDisjoint x₀ hk).mono
          (fun _ hx ↦ (ξ k₁).pts_subset hx.1) (fun _ hx ↦ (ξ k₂).pts_subset hx.1)
      exact ((Finset.Iic N).finite_toSet.ncard_biUnion
        (fun k _ ↦ (ξ k).cfg.finite_inter hΛb) hdisj).trans
        (finsum_mem_coe_finset _ (Finset.Iic N))
    change Measurable (fun ξ ↦ ((shellReassemble x₀ ξ).pts ∩ Λ).ncard)
    rw [hncard]
    exact Finset.measurable_sum (Finset.Iic N) fun k _ ↦
      (measurable_ncard_inter_of_isBounded hΛb hΛm).comp
        ((measurable_shellSpinSpace_cfg x₀ k).comp (measurable_pi_apply k))

/-- Forward evaluation of `shellDecompEquiv`. -/
@[simp, grind =] theorem shellDecompEquiv_apply (x₀ : S) (ω : PointConfig S) :
    shellDecompEquiv x₀ ω = shellDecomp x₀ ω := rfl

/-- Inverse evaluation of `shellDecompEquiv`. -/
@[simp, grind =] theorem shellDecompEquiv_symm_apply (x₀ : S)
    (ξ : ∀ k : ℕ, ShellSpinSpace x₀ k) :
    (shellDecompEquiv x₀).symm ξ = shellReassemble x₀ ξ := rfl

/-- Finite-prefix projection of `ω : PointConfig S` onto the first `k + 1` concentric shells. -/
noncomputable def shellPrefix (x₀ : S) (k : ℕ) (ω : PointConfig S) :
    ∀ i : Finset.Iic k, ShellSpinSpace x₀ i := frestrictLe k (shellDecompEquiv x₀ ω)

/-- Definitional unfolding of `shellPrefix`. -/
theorem shellPrefix_def (x₀ : S) (k : ℕ) (ω : PointConfig S) :
    shellPrefix x₀ k ω = frestrictLe k (shellDecompEquiv x₀ ω) := rfl

/-- `shellPrefix x₀ k` is measurable. -/
theorem measurable_shellPrefix (x₀ : S) (k : ℕ) : Measurable (shellPrefix x₀ k) :=
  (measurable_frestrictLe k).comp (shellDecompEquiv x₀).measurable

/-- Reassembly of a finite prefix `η : ∀ i : Finset.Iic k, ShellSpinSpace x₀ i` into
`PointConfig S`, placing `ShellSpinSpace.empty` in all shells `> k`. -/
noncomputable def shellPrefixReassemble (x₀ : S) (k : ℕ)
    (η : ∀ i : Finset.Iic k, ShellSpinSpace x₀ i) : PointConfig S :=
  shellReassemble x₀ fun m ↦
    if h : m ≤ k then η ⟨m, Finset.mem_Iic.mpr h⟩ else ShellSpinSpace.empty x₀ m

/-- `shellPrefixReassemble x₀ k` is measurable. -/
theorem measurable_shellPrefixReassemble (x₀ : S) (k : ℕ) :
    Measurable (shellPrefixReassemble x₀ k) := by
  refine (shellDecompEquiv x₀).symm.measurable.comp (measurable_pi_iff.mpr fun m ↦ ?_)
  split_ifs with h
  · exact measurable_pi_apply (a := (⟨m, Finset.mem_Iic.mpr h⟩ : Finset.Iic k))
  · exact measurable_const

/-- Reassembling the prefix `shellPrefix x₀ k ω` yields `ω.window (shellBall x₀ k)`. -/
@[simp, grind =] theorem shellPrefixReassemble_shellPrefix (x₀ : S) (k : ℕ) (ω : PointConfig S) :
    shellPrefixReassemble x₀ k (shellPrefix x₀ k ω) = ω.window (shellBall x₀ k) := by
  ext x
  simp only [shellPrefixReassemble, pts_shellReassemble, PointConfig.pts_window, mem_iUnion,
    mem_inter_iff]
  constructor
  · rintro ⟨m, hxm⟩; by_cases hm : m ≤ k
    · rw [dite_eq_left hm] at hxm
      simp only [shellPrefix, frestrictLe_apply, shellDecompEquiv_apply, cfg_shellDecomp,
        PointConfig.pts_window, mem_inter_iff] at hxm
      exact ⟨hxm.1, shellBall_mono x₀ hm (shell_subset_shellBall x₀ m hxm.2)⟩
    · rw [dite_eq_right hm] at hxm; simp at hxm
  · rintro ⟨hxω, hxB⟩
    rw [← biUnion_shell_eq_shellBall x₀ k] at hxB; simp only [mem_iUnion, Finset.mem_Iic] at hxB
    rcases hxB with ⟨m, hm, hxm⟩
    exact ⟨m, by rw [dite_eq_left hm]; simp [shellPrefix, frestrictLe_apply, PointConfig.pts_window,
      hxω, hxm]⟩

/-- Restricting to `shellBall x₀ k` leaves `shellPrefix x₀ k` unchanged. -/
@[simp, grind =] theorem shellPrefix_window_shellBall (x₀ : S) (k : ℕ) (ω : PointConfig S) :
    shellPrefix x₀ k (ω.window (shellBall x₀ k)) = shellPrefix x₀ k ω := by
  funext i; apply ShellSpinSpace.ext; ext x
  simp only [shellPrefix, frestrictLe_apply, shellDecompEquiv_apply, cfg_shellDecomp,
    PointConfig.pts_window, mem_inter_iff]
  refine ⟨fun ⟨⟨hxω, _⟩, hxs⟩ ↦ ⟨hxω, hxs⟩, fun ⟨hxω, hxs⟩ ↦ ⟨⟨hxω, ?_⟩, hxs⟩⟩
  exact shellBall_mono x₀ (Finset.mem_Iic.mp i.property) (shell_subset_shellBall x₀ i.val hxs)

/-- Prefix projection after prefix reassembly recovers the prefix. -/
@[simp, grind =] theorem shellPrefix_shellPrefixReassemble (x₀ : S) (k : ℕ)
    (η : ∀ i : Finset.Iic k, ShellSpinSpace x₀ i) :
    shellPrefix x₀ k (shellPrefixReassemble x₀ k η) = η := by
  funext i; apply ShellSpinSpace.ext
  simp [shellPrefix, shellPrefixReassemble, Finset.mem_Iic.mp i.property]

/-- Consistency of `shellPrefix` with `frestrictLe₂`. -/
theorem frestrictLe₂_shellPrefix (x₀ : S) {k m : ℕ} (hkm : k ≤ m) (ω : PointConfig S) :
    frestrictLe₂ hkm (shellPrefix x₀ m ω) = shellPrefix x₀ k ω := rfl

/-- `ShellSpinSpace x₀ k` is a standard Borel space when `S` is proper. -/
instance instStandardBorelSpaceShellSpinSpace [ProperSpace S] (x₀ : S) (k : ℕ) :
    StandardBorelSpace (ShellSpinSpace x₀ k) :=
  (measurableSet_pts_subset_shell x₀ k).standardBorel

end ShellMeasurable

/-! ### Local-topology setwise sequential compactness on `PointConfig S` -/

section LocalCompactness

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Setwise local-topology sequential compactness on `PointConfig S`**: given a basepoint
`x₀ : S`, finite dominating measures `ρ k`, constants `C k : ℝ≥0`, and probability measures
`μ n` on `PointConfig S` such that eventually
`(μ n).map (PointConfig.window (shellBall x₀ k)) ≤ (C k : ℝ≥0∞) • ρ k` for every `k : ℕ`, there
exist a strictly increasing subsequence `φ : ℕ → ℕ` and a probability measure
`P : Measure (PointConfig S)` preserving all domination bounds and converging setwise on all
bounded local observables and events. -/
theorem exists_subseq_tendsto_setwise_of_eventually_le_smul (x₀ : S)
    (ρ : ℕ → Measure (PointConfig S)) [∀ k, IsFiniteMeasure (ρ k)] (C : ℕ → ℝ≥0)
    (μ : ℕ → Measure (PointConfig S)) [∀ n, IsProbabilityMeasure (μ n)]
    (hdom : ∀ k : ℕ, ∀ᶠ n in atTop,
      (μ n).map (PointConfig.window (shellBall x₀ k)) ≤ (C k : ℝ≥0∞) • ρ k) :
    ∃ (φ : ℕ → ℕ) (P : Measure (PointConfig S)),
      StrictMono φ ∧ IsProbabilityMeasure P ∧
      (∀ k : ℕ, P.map (PointConfig.window (shellBall x₀ k)) ≤ (C k : ℝ≥0∞) • ρ k) ∧
      (∀ (Λ : Set S), IsBounded Λ → ∀ (f : PointConfig S → ℝ), Measurable f →
        (∃ M, ∀ ω, |f ω| ≤ M) → (∀ ω, f (ω.window Λ) = f ω) →
        Tendsto (fun j ↦ ∫ ω, f ω ∂(μ (φ j))) atTop (𝓝 (∫ ω, f ω ∂P))) ∧
      (∀ (Λ : Set S), IsBounded Λ → ∀ (E : Set (PointConfig S)), MeasurableSet E →
        (∀ ω, ω.window Λ ∈ E ↔ ω ∈ E) →
        Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (P.real E)) ∧
        Tendsto (fun j ↦ μ (φ j) E) atTop (𝓝 (P E))) := by
  let ρPref : (k : ℕ) → Measure (∀ i : Finset.Iic k, ShellSpinSpace x₀ i) :=
    fun k ↦ (ρ k).map (shellPrefix x₀ k)
  have hdomPref : ∀ k : ℕ, ∀ᶠ n in atTop,
      (μ n).map (shellPrefix x₀ k) ≤ (C k : ℝ≥0∞) • ρPref k := fun k ↦
    (hdom k).mono fun n hn ↦ by
      have hm := measurable_shellPrefix x₀ k
      have hfac : (μ n).map (shellPrefix x₀ k) =
          ((μ n).map (PointConfig.window (shellBall x₀ k))).map (shellPrefix x₀ k) := by
        rw [Measure.map_map hm (measurable_window_of_measurableSet (measurableSet_shellBall x₀ k))]
        congr 1; funext ω; exact (shellPrefix_window_shellBall x₀ k ω).symm
      rw [hfac]
      refine (Measure.map_mono hn hm).trans_eq ?_
      ext s hs; simp [ρPref, Measure.map_apply hm hs]
  let Pred : ℕ → (ℕ → ℕ) → Prop := fun k ψ ↦
    ∃ (ν : Measure (∀ i : Finset.Iic k, ShellSpinSpace x₀ i)), IsProbabilityMeasure ν ∧
      ∀ (g : (∀ i : Finset.Iic k, ShellSpinSpace x₀ i) → ℝ), Measurable g →
        (∃ M, ∀ η, |g η| ≤ M) →
        Tendsto (fun j ↦ ∫ η, g η ∂((μ (ψ j)).map (shellPrefix x₀ k))) atTop (𝓝 (∫ η, g η ∂ν))
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ Pred k (ψ ∘ θ) := by
    intro k ψ hψ
    have hdom' : ∀ᶠ j in atTop, (μ (ψ j)).map (shellPrefix x₀ k) ≤ (C k : ℝ≥0∞) • ρPref k :=
      hψ.tendsto_atTop.eventually (hdomPref k)
    obtain ⟨θ, ν, hθ_mono, hν_prob, _, h_int, _⟩ :=
      exists_subseq_setwise_of_eventually_le_smul (ρ := ρPref k) (C := C k)
        (μ := fun j ↦ (μ (ψ j)).map (shellPrefix x₀ k)) hdom'
    exact ⟨θ, hθ_mono, ν, hν_prob, h_int⟩
  obtain ⟨φ, hφ_mono, hφ_pred⟩ := exists_strictMono_diagonal Pred hstep
    (fun _ _ _ hα ⟨ν, hν, ht⟩ ↦ ⟨ν, hν, fun g hg hb ↦ (ht g hg hb).comp hα.tendsto_atTop⟩)
    (fun k _ ⟨ν, hν, ht⟩ ↦ ⟨ν, hν, fun g hg hb ↦
      (tendsto_add_atTop_iff_nat k).mp (by simpa [add_comm] using ht g hg hb)⟩)
  let ν : (k : ℕ) → Measure (∀ i : Finset.Iic k, ShellSpinSpace x₀ i) :=
    fun k ↦ (hφ_pred k).choose
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ (hφ_pred k).choose_spec.1
  have hν_tend : ∀ k (g : (∀ i : Finset.Iic k, ShellSpinSpace x₀ i) → ℝ), Measurable g →
      (∃ M, ∀ η, |g η| ≤ M) →
      Tendsto (fun j ↦ ∫ η, g η ∂((μ (φ j)).map (shellPrefix x₀ k))) atTop (𝓝 (∫ η, g η ∂(ν k))) :=
    fun k ↦ (hφ_pred k).choose_spec.2
  have hcons : ∀ k, (ν (k + 1)).map (frestrictLe₂ (Nat.le_succ k)) = ν k := by
    intro k; ext s hs
    have hm_res : Measurable (frestrictLe₂ (π := ShellSpinSpace x₀) (Nat.le_succ k)) :=
      measurable_pi_iff.mpr fun i : Finset.Iic k ↦
        measurable_pi_apply (a := (⟨i.val, Finset.Iic_subset_Iic.mpr (Nat.le_succ k) i.property⟩ :
          Finset.Iic (k + 1)))
    let g : (∀ i : Finset.Iic k, ShellSpinSpace x₀ i) → ℝ := s.indicator 1
    have hg : Measurable g := measurable_const.indicator hs
    have h1 := hν_tend k g hg ⟨1, fun η ↦ by by_cases hη : η ∈ s <;> simp [g, hη]⟩
    have h2 := hν_tend (k + 1) (g ∘ frestrictLe₂ (Nat.le_succ k)) (hg.comp hm_res)
      ⟨1, fun η ↦ by by_cases hη : frestrictLe₂ (Nat.le_succ k) η ∈ s <;> simp [g, hη]⟩
    have h_eq : ∀ j,
        ∫ η, g (frestrictLe₂ (Nat.le_succ k) η) ∂((μ (φ j)).map (shellPrefix x₀ (k + 1))) =
        ∫ η, g η ∂((μ (φ j)).map (shellPrefix x₀ k)) := fun j ↦ by
      rw [← integral_map hm_res.aemeasurable hg.aestronglyMeasurable,
        Measure.map_map hm_res (measurable_shellPrefix x₀ (k + 1))]; rfl
    have h_int_eq := tendsto_nhds_unique (by simpa [h_eq] using h2) h1
    rw [← integral_map hm_res.aemeasurable hg.aestronglyMeasurable] at h_int_eq
    simp only [g, integral_indicator_one hs, measureReal_def] at h_int_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_int_eq
  obtain ⟨Pseq, _, hPseq_marg⟩ := exists_measure_map_frestrictLe_eq ν hcons
  let P : Measure (PointConfig S) := Pseq.map (shellDecompEquiv x₀).symm
  have hP_pref : ∀ k, P.map (shellPrefix x₀ k) = ν k := fun k ↦ by
    rw [Measure.map_map (measurable_shellPrefix x₀ k) (shellDecompEquiv x₀).symm.measurable]
    have hcomp : shellPrefix x₀ k ∘ (shellDecompEquiv x₀).symm = frestrictLe k := by
      funext ξ; simp only [Function.comp_apply, shellPrefix_def, MeasurableEquiv.apply_symm_apply]
    rw [hcomp, hPseq_marg k]
  have hlocal_int : ∀ (Λ : Set S), IsBounded Λ → ∀ (f : PointConfig S → ℝ), Measurable f →
      (∃ M, ∀ ω, |f ω| ≤ M) → (∀ ω, f (ω.window Λ) = f ω) →
      Tendsto (fun j ↦ ∫ ω, f ω ∂(μ (φ j))) atTop (𝓝 (∫ ω, f ω ∂P)) := by
    intro Λ hΛ f hf ⟨M, hM⟩ hloc
    obtain ⟨k, hk⟩ := exists_subset_shellBall x₀ hΛ
    have hloc_k : ∀ ω : PointConfig S, f (ω.window (shellBall x₀ k)) = f ω := fun ω ↦ by
      rw [← hloc (ω.window (shellBall x₀ k)), PointConfig.window_window,
        Set.inter_eq_right.mpr hk, hloc ω]
    let g : (∀ i : Finset.Iic k, ShellSpinSpace x₀ i) → ℝ := f ∘ shellPrefixReassemble x₀ k
    have hg : Measurable g := hf.comp (measurable_shellPrefixReassemble x₀ k)
    have hfg : ∀ ω, g (shellPrefix x₀ k ω) = f ω := fun ω ↦ by
      dsimp only [g, Function.comp_apply]; rw [shellPrefixReassemble_shellPrefix, hloc_k ω]
    have h_lhs : ∀ j, ∫ η, g η ∂((μ (φ j)).map (shellPrefix x₀ k)) = ∫ ω, f ω ∂(μ (φ j)) :=
      fun j ↦ by
        rw [integral_map (measurable_shellPrefix x₀ k).aemeasurable hg.aestronglyMeasurable]
        simp_rw [hfg]
    have h_rhs : ∫ η, g η ∂(ν k) = ∫ ω, f ω ∂P := by
      rw [← hP_pref k,
        integral_map (measurable_shellPrefix x₀ k).aemeasurable hg.aestronglyMeasurable]
      simp_rw [hfg]
    simpa [h_lhs, h_rhs] using hν_tend k g hg ⟨M, fun _ ↦ hM _⟩
  have hlocal_set : ∀ (Λ : Set S), IsBounded Λ → ∀ (E : Set (PointConfig S)), MeasurableSet E →
      (∀ ω, ω.window Λ ∈ E ↔ ω ∈ E) →
      Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (P.real E)) ∧
      Tendsto (fun j ↦ μ (φ j) E) atTop (𝓝 (P E)) := fun Λ hΛ E hE hlocE ↦ by
    have hreal : Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (P.real E)) := by
      have hind := hlocal_int Λ hΛ (E.indicator 1) (measurable_const.indicator hE)
        ⟨1, fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω]⟩
        (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω, (hlocE ω).not, (hlocE ω).mpr])
      simpa [integral_indicator_one hE] using hind
    exact ⟨hreal, tendsto_ennreal_of_tendsto_real hreal⟩
  have hP_dom : ∀ k : ℕ, P.map (PointConfig.window (shellBall x₀ k)) ≤ (C k : ℝ≥0∞) • ρ k :=
    fun k ↦ Measure.le_iff.mpr fun E hE ↦ by
      have hm_win := measurable_window_of_measurableSet (measurableSet_shellBall x₀ k)
      let E' : Set (PointConfig S) := PointConfig.window (shellBall x₀ k) ⁻¹' E
      have hlocE' : ∀ ω, ω.window (shellBall x₀ k) ∈ E' ↔ ω ∈ E' := fun ω ↦ by
        simp [E', PointConfig.window_window]
      have htend :=
        (hlocal_set (shellBall x₀ k) (isBounded_shellBall x₀ k) E' (hm_win hE) hlocE').2
      have hev : ∀ᶠ j in atTop, μ (φ j) E' ≤ (C k : ℝ≥0∞) * ρ k E :=
        (hφ_mono.tendsto_atTop.eventually (hdom k)).mono fun j hj ↦ by
          have hmap := hj E; rwa [Measure.map_apply hm_win hE] at hmap
      rw [Measure.map_apply hm_win hE]; exact le_of_tendsto htend hev
  exact ⟨φ, P, hφ_mono, inferInstance, hP_dom, hlocal_int, hlocal_set⟩

/-- **Poisson-dominated specialization** of `exists_subseq_tendsto_setwise_of_eventually_le_smul`,
with dominating measure `windowPoissonConfigMeasure z ν (shellBall x₀ k)` on `shellBall x₀ k`. -/
theorem exists_subseq_tendsto_setwise_of_eventually_le_windowPoisson (x₀ : S) (z : ℝ≥0)
    (ν : Measure S) [SigmaFinite ν] (C : ℕ → ℝ≥0)
    (μ : ℕ → Measure (PointConfig S)) [∀ n, IsProbabilityMeasure (μ n)]
    (hdom : ∀ k : ℕ, ∀ᶠ n in atTop,
      (μ n).map (PointConfig.window (shellBall x₀ k)) ≤
        (C k : ℝ≥0∞) • windowPoissonConfigMeasure z ν (shellBall x₀ k)) :
    ∃ (φ : ℕ → ℕ) (P : Measure (PointConfig S)),
      StrictMono φ ∧ IsProbabilityMeasure P ∧
      (∀ k : ℕ, P.map (PointConfig.window (shellBall x₀ k)) ≤
        (C k : ℝ≥0∞) • windowPoissonConfigMeasure z ν (shellBall x₀ k)) ∧
      (∀ (Λ : Set S), IsBounded Λ → ∀ (f : PointConfig S → ℝ), Measurable f →
        (∃ M, ∀ ω, |f ω| ≤ M) → (∀ ω, f (ω.window Λ) = f ω) →
        Tendsto (fun j ↦ ∫ ω, f ω ∂(μ (φ j))) atTop (𝓝 (∫ ω, f ω ∂P))) ∧
      (∀ (Λ : Set S), IsBounded Λ → ∀ (E : Set (PointConfig S)), MeasurableSet E →
        (∀ ω, ω.window Λ ∈ E ↔ ω ∈ E) →
        Tendsto (fun j ↦ (μ (φ j)).real E) atTop (𝓝 (P.real E)) ∧
        Tendsto (fun j ↦ μ (φ j) E) atTop (𝓝 (P E))) :=
  exists_subseq_tendsto_setwise_of_eventually_le_smul x₀
    (fun k ↦ windowPoissonConfigMeasure z ν (shellBall x₀ k)) C μ hdom

end LocalCompactness

/-! ### Non-vacuity witness -/

section Witness

/-- **Nontrivial witness on `ℝ`**: the alternating sequence `μ n = if Even n then δ_∅ else δ_{0}`
does not converge on `{ω | |ω ∩ {0}| = 1}`, yet is uniformly dominated by `2 • ρ` (where
`ρ = (1/2) • δ_∅ + (1/2) • δ_{0}`), witnessing non-vacuity of
`exists_subseq_tendsto_setwise_of_eventually_le_smul`. -/
theorem exists_nontrivial_localCompactness_witness :
    Nontrivial (PointConfig ℝ) ∧
      ∃ (ρ : Measure (PointConfig ℝ)) (μ : ℕ → Measure (PointConfig ℝ)),
        IsProbabilityMeasure ρ ∧ (∀ n, IsProbabilityMeasure (μ n)) ∧
        (∀ k : ℕ, ∀ᶠ n in atTop,
          (μ n).map (PointConfig.window (shellBall (0 : ℝ) k)) ≤ (2 : ℝ≥0∞) • ρ) ∧
        (∃ E : Set (PointConfig ℝ), MeasurableSet E ∧
          ¬ ∃ c : ℝ, Tendsto (fun n ↦ (μ n).real E) atTop (𝓝 c)) ∧
        (∃ (φ : ℕ → ℕ) (P : Measure (PointConfig ℝ)),
          StrictMono φ ∧ IsProbabilityMeasure P ∧
          ∀ (Λ : Set ℝ), IsBounded Λ → ∀ (E : Set (PointConfig ℝ)), MeasurableSet E →
            (∀ ω, ω.window Λ ∈ E ↔ ω ∈ E) →
            Tendsto (fun j ↦ μ (φ j) E) atTop (𝓝 (P E))) := by
  let ω₀ : PointConfig ℝ := PointConfig.empty
  let ω₁ : PointConfig ℝ := PointConfig.singleton 0
  have hne : ω₀ ≠ ω₁ := fun h ↦ by
    have := congrArg PointConfig.pts h
    simp only [ω₀, ω₁, PointConfig.pts_empty, PointConfig.pts_singleton] at this
    exact (Set.singleton_nonempty (0 : ℝ)).ne_empty this.symm
  let ρ : Measure (PointConfig ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac ω₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac ω₁
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  let μ : ℕ → Measure (PointConfig ℝ) :=
    fun n ↦ if Even n then Measure.dirac ω₀ else Measure.dirac ω₁
  have hμ_prob : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ by
    dsimp only [μ]; split_ifs <;> infer_instance
  have hwin₀ : ∀ k : ℕ, ω₀.window (shellBall (0 : ℝ) k) = ω₀ := fun _ ↦ by ext x; simp [ω₀]
  have hwin₁ : ∀ k : ℕ, ω₁.window (shellBall (0 : ℝ) k) = ω₁ := fun _ ↦ by
    ext x; simp [ω₁, shellBall_def]
  have hdom : ∀ k : ℕ, ∀ᶠ n in atTop,
      (μ n).map (PointConfig.window (shellBall (0 : ℝ) k)) ≤ (2 : ℝ≥0∞) • ρ := fun k ↦
    Eventually.of_forall fun n ↦ by
      have hm := measurable_window_of_measurableSet (measurableSet_shellBall (0 : ℝ) k)
      have hmap : (μ n).map (PointConfig.window (shellBall (0 : ℝ) k)) = μ n := by
        dsimp only [μ]; split_ifs
        · rw [Measure.map_dirac' hm, hwin₀]
        · rw [Measure.map_dirac' hm, hwin₁]
      rw [hmap]; refine Measure.le_iff.mpr fun s _ ↦ ?_
      simp only [_root_.smul_apply, ρ, _root_.add_apply, smul_eq_mul]
      rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      simp only [one_mul, μ]; split_ifs <;> [exact le_self_add; exact le_add_self]
  let E : Set (PointConfig ℝ) :=
    (fun ω : PointConfig ℝ ↦ (ω.pts ∩ shellBall (0 : ℝ) 0).ncard) ⁻¹' {1}
  have hE : MeasurableSet E :=
    measurable_ncard_inter_of_isBounded (isBounded_shellBall 0 0) (measurableSet_shellBall 0 0)
      (measurableSet_singleton 1)
  have hdiv : ¬ ∃ c : ℝ, Tendsto (fun n ↦ (μ n).real E) atTop (𝓝 c) := by
    rintro ⟨c, hc⟩
    have h0 : (fun k : ℕ ↦ (μ (2 * k)).real E) = fun _ ↦ 0 := funext fun _ ↦ by
      simp [μ, measureReal_def, Measure.dirac_apply' _ hE, show ω₀ ∉ E by simp [E, ω₀]]
    have h1 : (fun k : ℕ ↦ (μ (2 * k + 1)).real E) = fun _ ↦ 1 := funext fun k ↦ by
      have hodd : ¬ Even (2 * k + 1) := by simp
      simp [μ, hodd, measureReal_def, Measure.dirac_apply' _ hE,
        show ω₁ ∈ E by simp [E, ω₁, PointConfig.pts_singleton, shellBall_def]]
    have hc0 := tendsto_nhds_unique
      (hc.comp (strictMono_mul_left_of_pos zero_lt_two).tendsto_atTop) (h0 ▸ tendsto_const_nhds)
    have hc1 := tendsto_nhds_unique
      (hc.comp (show StrictMono (fun k : ℕ ↦ 2 * k + 1) from
        fun _ _ _ ↦ by dsimp; omega).tendsto_atTop) (h1 ▸ tendsto_const_nhds)
    linarith
  obtain ⟨φ, P, hφ, hP_prob, _, _, hset⟩ :=
    exists_subseq_tendsto_setwise_of_eventually_le_smul (0 : ℝ) (fun _ ↦ ρ) (fun _ ↦ 2) μ hdom
  exact ⟨⟨⟨ω₀, ω₁, hne⟩⟩, ρ, μ, hρ_prob, hμ_prob, hdom, ⟨E, hE, hdiv⟩,
    ⟨φ, P, hφ, hP_prob, fun Λ hΛ E hE hloc ↦ (hset Λ hΛ E hE hloc).2⟩⟩

end Witness

end ProbabilityTheory
