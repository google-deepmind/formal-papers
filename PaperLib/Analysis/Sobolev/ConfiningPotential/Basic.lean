module

public import TauCeti.Analysis.Sobolev.W1p.Density

import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Confining Potentials and Weighted Real Sobolev Spaces: Core Structure

Develops real confining potentials `V : E → ℝ`, the weighted Sobolev space
`H_V(E) = W^{1,2}(E) ∩ L²_V(E)` as a bundled separable Hilbert space `TauCeti.ConfinedH1 μ V`, its
continuous linear embeddings into `W^{1,2}(E)` and `L²(E)`, smooth compactly supported test
function inclusions, and positive/negative witnesses.

## Main declarations
- `TauCeti.ConfinedH1.restrict_top_eq`, `TauCeti.ConfinedH1.ae_of_restrict_top`,
  `TauCeti.ConfinedH1.ae_restrict_top_of_ae`, `TauCeti.ConfinedH1.memLp_of_restrict_top`,
  `TauCeti.ConfinedH1.integrable_of_restrict_top`,
  `TauCeti.ConfinedH1.aestronglyMeasurable_of_restrict_top`,
  `TauCeti.ConfinedH1.setIntegral_top_eq`, `TauCeti.ConfinedH1.lpTopₗᵢ`,
  `TauCeti.ConfinedH1.coeFn_lpTopₗᵢ`.
- `TauCeti.IsConfiningPotential`, `IsConfiningPotential.of_continuous`,
  `IsConfiningPotential.of_ae_eq`, `IsConfiningPotential.mono`, `IsConfiningPotential.add_const`,
  `isConfiningPotential_norm_sq_add_const`, `not_isConfiningPotential_const`.
- `TauCeti.MemConfinedH1`, `TauCeti.confinedH1Submodule`.
- `TauCeti.confinedH1JetSubmodule`, `TauCeti.ConfinedH1`, `ConfinedH1.equivSubmodule`,
  `ConfinedH1.inner_eq_integral`, `ConfinedH1.norm_sq_eq_integral`,
  `ConfinedH1.instCompleteSpace`.
- `ConfinedH1.toW1pL`, `ConfinedH1.toLpL`, `ConfinedH1.ofTestFunction`,
  `ConfinedH1.ofTestFunctionₗ`, `ConfinedH1.instNontrivial`,
  `TauCeti.exists_not_memConfinedH1_real`.

## References

* Yavdat Il'yasov, Juntao Sun, Nur Valeev, Shuai Yao, *Uniqueness of Ground State Solutions for
  a Defocusing Hartree Equation via Inverse Optimal Problems*, arXiv:2601.14591 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Shared measure-restriction helpers on `⊤ : Opens E` -/

namespace ConfinedH1

/-- Restricting a measure `μ` to the top open set `(⊤ : Opens E)` equals `μ`. -/
theorem restrict_top_eq {E : Type*} [MeasurableSpace E] [TopologicalSpace E] (μ : Measure E) :
    μ.restrict ((⊤ : Opens E) : Set E) = μ := by rw [Opens.coe_top, Measure.restrict_univ]

/-- Transfer an almost-everywhere predicate from `μ.restrict (⊤ : Opens E)` to `μ`. -/
theorem ae_of_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E] {μ : Measure E}
    {p : E → Prop} (h : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), p x) : ∀ᵐ x ∂μ, p x := by
  rwa [restrict_top_eq] at h

/-- Transfer an almost-everywhere predicate from `μ` to `μ.restrict (⊤ : Opens E)`. -/
theorem ae_restrict_top_of_ae {E : Type*} [MeasurableSpace E] [TopologicalSpace E] {μ : Measure E}
    {p : E → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), p x := by
  rwa [restrict_top_eq]

/-- Transfer `MemLp` from `μ.restrict (⊤ : Opens E)` to `μ`. -/
theorem memLp_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {p : ℝ≥0∞} {f : E → F}
    (h : MemLp f p (μ.restrict ((⊤ : Opens E) : Set E))) : MemLp f p μ := by
  rwa [restrict_top_eq] at h

/-- Transfer `Integrable` from `μ.restrict (⊤ : Opens E)` to `μ`. -/
theorem integrable_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {f : E → F}
    (h : Integrable f (μ.restrict ((⊤ : Opens E) : Set E))) : Integrable f μ := by
  rwa [restrict_top_eq] at h

/-- Transfer `AEStronglyMeasurable` from `μ.restrict (⊤ : Opens E)` to `μ`. -/
theorem aestronglyMeasurable_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace F] {μ : Measure E} {f : E → F}
    (h : AEStronglyMeasurable f (μ.restrict ((⊤ : Opens E) : Set E))) :
    AEStronglyMeasurable f μ := by rwa [restrict_top_eq] at h

/-- Set integration over `(⊤ : Opens E)` coincides with integration over the whole space. -/
theorem setIntegral_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {f : E → F} :
    ∫ x in ((⊤ : Opens E) : Set E), f x ∂μ = ∫ x, f x ∂μ := by rw [Opens.coe_top, setIntegral_univ]

/-- Canonical linear isometry identifying `Lp F p (μ.restrict (⊤ : Opens E))` with `Lp F p μ`. -/
def lpTopₗᵢ {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (μ.restrict ((⊤ : Opens E) : Set E)) →ₗᵢ[ℝ] Lp F p μ where
  toFun f := (memLp_of_restrict_top (Lp.memLp f)).toLp (f : E → F)
  map_add' f g := by
    rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (ae_of_restrict_top (Lp.coeFn_add f g))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_restrict_top (Lp.coeFn_smul c f))
  norm_map' f := by
    change ‖(memLp_of_restrict_top (Lp.memLp f)).toLp (f : E → F)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal
      (congrArg (fun ν ↦ eLpNorm (f : E → F) p ν) (restrict_top_eq μ).symm)

/-- Almost-everywhere evaluation formula for `ConfinedH1.lpTopₗᵢ`. -/
theorem coeFn_lpTopₗᵢ {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp F p (μ.restrict ((⊤ : Opens E) : Set E))) :
    (lpTopₗᵢ μ p f : E → F) =ᵐ[μ] (f : E → F) := (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp

end ConfinedH1

open ConfinedH1 (ae_of_restrict_top ae_restrict_top_of_ae aestronglyMeasurable_of_restrict_top
  coeFn_lpTopₗᵢ integrable_of_restrict_top lpTopₗᵢ memLp_of_restrict_top restrict_top_eq
  setIntegral_top_eq)

/-! ### Confining potentials -/

/-- A potential `V : E → ℝ` is confining with positive lower bound `a₀ > 0` with respect to `μ`
if it is strongly measurable, bounded below by `a₀` almost everywhere, essentially bounded above
on every ball, and almost everywhere coercive at infinity (`V(x) → +∞` as `‖x‖ → ∞`). -/
class IsConfiningPotential {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) (V : E → ℝ) (a₀ : outParam ℝ) : Prop where
  /-- The uniform lower bound `a₀` is strictly positive. -/
  a₀_pos : 0 < a₀
  /-- `V` is `μ`-almost everywhere strongly measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable V μ
  /-- `V(x) ≥ a₀` almost everywhere. -/
  ae_le : ∀ᵐ x ∂μ, a₀ ≤ V x
  /-- `V` is essentially bounded above on every closed ball `‖x‖ ≤ R`. -/
  locallyBounded : ∀ R : ℝ, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖x‖ ≤ R → V x ≤ C
  /-- `V` is almost everywhere coercive at infinity. -/
  coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ᵐ x ∂μ, R ≤ ‖x‖ → M ≤ V x

section ConfiningPotentialAPI

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] {μ : Measure E}

/-- A confining potential is strictly positive almost everywhere. -/
theorem IsConfiningPotential.ae_pos {V : E → ℝ} {a₀ : ℝ}
    (hV : IsConfiningPotential μ V a₀) : ∀ᵐ x ∂μ, 0 < V x :=
  hV.ae_le.mono fun _ hx ↦ hV.a₀_pos.trans_le hx

/-- A confining potential is nonnegative almost everywhere. -/
theorem IsConfiningPotential.ae_nonneg {V : E → ℝ} {a₀ : ℝ}
    (hV : IsConfiningPotential μ V a₀) : ∀ᵐ x ∂μ, 0 ≤ V x :=
  hV.ae_pos.mono fun _ hx ↦ hx.le

/-- `IsConfiningPotential` is invariant under almost-everywhere equality. -/
theorem IsConfiningPotential.of_ae_eq {V W : E → ℝ} {a₀ : ℝ}
    (hV : IsConfiningPotential μ V a₀) (h : V =ᵐ[μ] W) : IsConfiningPotential μ W a₀ where
  a₀_pos := hV.a₀_pos
  aestronglyMeasurable := hV.aestronglyMeasurable.congr h
  ae_le := by filter_upwards [hV.ae_le, h] with x hx heq; rwa [← heq]
  locallyBounded R := let ⟨C, hC⟩ := hV.locallyBounded R
    ⟨C, by filter_upwards [hC, h] with x hx heq hR; rw [← heq]; exact hx hR⟩
  coercive M := let ⟨R, hR⟩ := hV.coercive M
    ⟨R, by filter_upwards [hR, h] with x hx heq hM; rw [← heq]; exact hx hM⟩

/-- Lowering the positive lower bound preserves `IsConfiningPotential`. -/
theorem IsConfiningPotential.mono {V : E → ℝ} {a₀ b₀ : ℝ}
    (hV : IsConfiningPotential μ V a₀) (hb₀ : 0 < b₀) (hba : b₀ ≤ a₀) :
    IsConfiningPotential μ V b₀ where
  a₀_pos := hb₀
  aestronglyMeasurable := hV.aestronglyMeasurable
  ae_le := hV.ae_le.mono fun _ hx ↦ hba.trans hx
  locallyBounded := hV.locallyBounded
  coercive := hV.coercive

/-- Shifting a confining potential by a constant `c` with `0 < a₀ + c` yields a confining
potential with lower bound `a₀ + c`. -/
theorem IsConfiningPotential.add_const {V : E → ℝ} {a₀ c : ℝ}
    (hV : IsConfiningPotential μ V a₀) (hc : 0 < a₀ + c) :
    IsConfiningPotential μ (fun x ↦ V x + c) (a₀ + c) where
  a₀_pos := hc
  aestronglyMeasurable := hV.aestronglyMeasurable.add aestronglyMeasurable_const
  ae_le := hV.ae_le.mono fun _ hx ↦ by linarith
  locallyBounded R := let ⟨C, hC⟩ := hV.locallyBounded R
    ⟨C + c, hC.mono fun _ hx hR ↦ by linarith [hx hR]⟩
  coercive M := let ⟨R, hR⟩ := hV.coercive (M - c)
    ⟨R, hR.mono fun _ hx hM ↦ by linarith [hx hM]⟩

/-- Every continuous potential on a proper space bounded below by `a₀ > 0` and tending to `+∞`
along `cocompact E` is confining. -/
theorem IsConfiningPotential.of_continuous [ProperSpace E] [BorelSpace E]
    {V : E → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀) (hcont : Continuous V) (hle : ∀ x, a₀ ≤ V x)
    (hcoerc : Tendsto V (cocompact E) atTop) : IsConfiningPotential μ V a₀ where
  a₀_pos := ha₀
  aestronglyMeasurable := hcont.aestronglyMeasurable
  ae_le := Eventually.of_forall hle
  locallyBounded R := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hcont.continuousOn
    exact ⟨C, Eventually.of_forall fun x hx ↦
      hC ⟨x, by simpa [mem_closedBall, dist_zero_right] using hx, rfl⟩⟩
  coercive M := by
    obtain ⟨K, hK, hKM⟩ := Filter.mem_cocompact.1 (Filter.tendsto_atTop.1 hcoerc M)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    refine ⟨max R 0 + 1, Eventually.of_forall fun x hx ↦ hKM fun hxK ↦ ?_⟩
    have hleR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hxK
    linarith [le_max_left R 0]

/-- The harmonic-oscillator potential `V(x) = ‖x‖² + a₀` (`a₀ > 0`) is confining on any proper
normed space. -/
theorem isConfiningPotential_norm_sq_add_const [ProperSpace E] [BorelSpace E]
    {a₀ : ℝ} (ha₀ : 0 < a₀) : IsConfiningPotential μ (fun x : E ↦ ‖x‖ ^ 2 + a₀) a₀ :=
  IsConfiningPotential.of_continuous ha₀ ((continuous_norm.pow 2).add continuous_const)
    (fun x ↦ by linarith [sq_nonneg ‖x‖]) (Filter.tendsto_atTop.2 fun M ↦
      Filter.mem_cocompact.2 ⟨closedBall (0 : E) (√(max (M - a₀) 0)), isCompact_closedBall _ _,
        fun x hx ↦ by
          have hgt : √(max (M - a₀) 0) < ‖x‖ := by
            simpa [mem_closedBall, dist_zero_right, not_le] using hx
          have hsq : max (M - a₀) 0 ≤ ‖x‖ ^ 2 := by
            simpa [Real.sq_sqrt (le_max_right _ _)] using
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2
          change M ≤ ‖x‖ ^ 2 + a₀
          linarith [le_max_left (M - a₀) 0]⟩)

/-- Negative witness: no constant function on a nontrivial finite-dimensional space with a Haar
measure is confining. -/
theorem not_isConfiningPotential_const [NormedSpace ℝ E] [Nontrivial E]
    [μ.IsAddHaarMeasure] (c a₀ : ℝ) :
    ¬ IsConfiningPotential μ (fun _ : E ↦ c) a₀ := by
  intro hV
  obtain ⟨R, hR⟩ := hV.coercive (c + 1)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let x₀ : E := ((max R 0 + 2) / ‖e‖) • e
  have hx₀ : max R 0 + 2 = ‖x₀‖ := by
    have hpos : 0 < ‖e‖ := norm_pos_iff.2 he
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have hpos_meas : 0 < μ (ball x₀ 1) := isOpen_ball.measure_pos μ ⟨x₀, mem_ball_self one_pos⟩
  have hmem : ∀ᵐ x ∂μ, x ∈ ball x₀ 1 → c + 1 ≤ c := hR.mono fun x hx hball ↦ hx <| by
    have hlt : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hball
    linarith [norm_sub_norm_le x₀ x, norm_sub_rev x₀ x, le_max_left R 0]
  have hsub : ball x₀ 1 ⊆ {x | ¬ (x ∈ ball x₀ 1 → c + 1 ≤ c)} :=
    fun x hx h ↦ by linarith [h hx]
  exact hpos_meas.ne' (measure_mono_null hsub (ae_iff.1 hmem))

end ConfiningPotentialAPI

/-! ### Membership predicate `MemConfinedH1` and submodule `confinedH1Submodule` -/

section SubmoduleSection

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Membership of `u ∈ W^{1,2}(E)` in the weighted Sobolev space `H_V(E)`: the weighted quadratic
energy density `x ↦ V(x) u(x)²` is `μ`-integrable. -/
def MemConfinedH1 (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) (u : W1p μ ⊤ 2) : Prop :=
  Integrable (fun x ↦ V x * (W1p.value u x) ^ 2) μ

/-- Definitional unfolding of `MemConfinedH1`. -/
theorem memConfinedH1_def {V : E → ℝ} {u : W1p μ ⊤ 2} :
    MemConfinedH1 μ V u ↔ Integrable (fun x ↦ V x * (W1p.value u x) ^ 2) μ := Iff.rfl

/-- Extract the underlying `Integrable` witness from `MemConfinedH1 μ V u`. -/
theorem MemConfinedH1.integrable {V : E → ℝ} {u : W1p μ ⊤ 2} (hu : MemConfinedH1 μ V u) :
    Integrable (fun x ↦ V x * (W1p.value u x) ^ 2) μ := hu

private theorem sqrt_mul_realSign_eq (v t : ℝ) : √(v * t ^ 2) * realSign t = √v * t := by
  rw [Real.sqrt_mul' v (sq_nonneg t), Real.sqrt_sq_eq_abs, mul_assoc]
  congr 1; rcases lt_trichotomy t 0 with h | rfl | h
  · rw [abs_of_neg h, realSign_of_neg h, mul_neg_one, neg_neg]
  · simp
  · rw [abs_of_pos h, realSign_of_pos h, mul_one]

/-- If `u ∈ H_V(E)`, then `x ↦ √(V x) * u(x)` belongs to `L²(E, μ)`. -/
theorem MemConfinedH1.memLp_sqrt {V : E → ℝ} {u : W1p μ ⊤ 2} (hu : MemConfinedH1 μ V u) :
    MemLp (fun x ↦ √(V x) * W1p.value u x) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ √(V x) * W1p.value u x) μ :=
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      (measurable_realSign.comp_aemeasurable
        (aestronglyMeasurable_of_restrict_top
          (Lp.aestronglyMeasurable _)).aemeasurable).aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ sqrt_mul_realSign_eq (V x) (W1p.value u x))
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 (hu.norm.mono' (hmeas.norm.pow 2)
    (Eventually.of_forall fun x ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, mul_pow,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (W1p.value u x))]
  by_cases hVx : 0 ≤ V x
  · rw [Real.sq_sqrt hVx, abs_of_nonneg hVx]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hVx), zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (sq_nonneg _)

/-- For a nonnegative potential `V ≥ 0` a.e., `MemConfinedH1 μ V u` is equivalent to
`MemLp (fun x ↦ √(V x) * W1p.value u x) 2 μ`. -/
theorem memConfinedH1_iff_memLp_sqrt {V : E → ℝ} (hV : ∀ᵐ x ∂μ, 0 ≤ V x) {u : W1p μ ⊤ 2} :
    MemConfinedH1 μ V u ↔ MemLp (fun x ↦ √(V x) * W1p.value u x) 2 μ :=
  ⟨MemConfinedH1.memLp_sqrt, fun h ↦
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).congr (hV.mono fun _ hVx ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hVx])⟩

private theorem w1p_value_zero_ae :
    (W1p.value (0 : W1p μ ⊤ 2) : E → ℝ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
  have h0 : W1p.value (0 : W1p μ ⊤ 2) = 0 := map_zero _
  exact (ae_of_restrict_top (Lp.coeFn_zero ℝ 2 (μ.restrict ((⊤ : Opens E) : Set E)))).mono
    fun _ hx ↦ by rw [h0, hx]; rfl

/-- `0` belongs to `H_V(E)`. -/
theorem MemConfinedH1.zero {V : E → ℝ} : MemConfinedH1 μ V 0 :=
  (integrable_zero E ℝ μ).congr (w1p_value_zero_ae.mono fun x hx ↦ by
    change 0 = V x * (W1p.value (0 : W1p μ ⊤ 2) x) ^ 2
    rw [hx]; ring)

/-- Weighted bilinear integrability: if `u, v ∈ H_V(E)` and `V ≥ 0` a.e., then
`x ↦ V x * u x * v x` is `μ`-integrable. -/
theorem MemConfinedH1.integrable_mul {V : E → ℝ} {u v : W1p μ ⊤ 2}
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x) (hu : MemConfinedH1 μ V u) (hv : MemConfinedH1 μ V v) :
    Integrable (fun x ↦ V x * W1p.value u x * W1p.value v x) μ :=
  (hu.memLp_sqrt.integrable_mul hv.memLp_sqrt).congr (hV.mono fun x hVx ↦ by
    dsimp only
    calc (√(V x) * W1p.value u x) * (√(V x) * W1p.value v x)
        = (√(V x) * √(V x)) * W1p.value u x * W1p.value v x := by ring
      _ = V x * W1p.value u x * W1p.value v x := by rw [Real.mul_self_sqrt hVx])

/-- `MemConfinedH1` is closed under addition for `V ≥ 0` a.e. -/
theorem MemConfinedH1.add {V : E → ℝ} {u v : W1p μ ⊤ 2}
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x) (hu : MemConfinedH1 μ V u) (hv : MemConfinedH1 μ V v) :
    MemConfinedH1 μ V (u + v) :=
  (Integrable.add (Integrable.add hu ((hu.integrable_mul hV hv).const_mul 2)) hv).congr
    ((ae_of_restrict_top (W1p.value_add_ae u v)).mono fun x hx ↦ by
      dsimp only [Pi.add_apply]; rw [hx, Pi.add_apply]; ring)

/-- `MemConfinedH1` is closed under scalar multiplication. -/
theorem MemConfinedH1.smul {V : E → ℝ} {u : W1p μ ⊤ 2} (hu : MemConfinedH1 μ V u) (c : ℝ) :
    MemConfinedH1 μ V (c • u) :=
  (hu.const_mul (c ^ 2)).congr ((ae_of_restrict_top (W1p.value_smul_ae c u)).mono fun _ hx ↦ by
    dsimp only; simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring)

/-- `MemConfinedH1` is closed under negation. -/
theorem MemConfinedH1.neg {V : E → ℝ} {u : W1p μ ⊤ 2} (hu : MemConfinedH1 μ V u) :
    MemConfinedH1 μ V (-u) := by rw [← neg_one_smul ℝ u]; exact hu.smul (-1)

/-- `MemConfinedH1` is closed under subtraction for `V ≥ 0` a.e. -/
theorem MemConfinedH1.sub {V : E → ℝ} {u v : W1p μ ⊤ 2}
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x) (hu : MemConfinedH1 μ V u) (hv : MemConfinedH1 μ V v) :
    MemConfinedH1 μ V (u - v) := by rw [sub_eq_add_neg]; exact hu.add hV hv.neg

/-- The weighted Sobolev subspace `H_V(E) ⊆ W^{1,2}(E)` as an `ℝ`-submodule. -/
def confinedH1Submodule (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ)
    {a₀ : ℝ} [hV : IsConfiningPotential μ V a₀] : Submodule ℝ (W1p μ ⊤ 2) where
  carrier := {u | MemConfinedH1 μ V u}
  zero_mem' := MemConfinedH1.zero
  add_mem' hu hv := hu.add hV.ae_nonneg hv
  smul_mem' c _ hu := hu.smul c

/-- Membership in `confinedH1Submodule μ V` is equivalent to `MemConfinedH1 μ V`. -/
@[simp]
theorem mem_confinedH1Submodule_iff {V : E → ℝ} {a₀ : ℝ} [IsConfiningPotential μ V a₀]
    {u : W1p μ ⊤ 2} : u ∈ confinedH1Submodule μ V ↔ MemConfinedH1 μ V u := Iff.rfl

end SubmoduleSection

/-! ### Bundled weighted Hilbert Sobolev space `ConfinedH1 μ V` -/

section ConfinedH1Space

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The real subspace of `WithLp 2 (Lp E 2 (μ.restrict ⊤) × Lp ℝ 2 μ)` consisting of weighted
gradient-value jets `(∇u, √V · u)` with `u ∈ W^{1,2}(E)`. -/
def confinedH1JetSubmodule (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) :
    Submodule ℝ (WithLp 2 (Lp E 2 (μ.restrict ((⊤ : Opens E) : Set E)) × Lp ℝ 2 μ)) where
  carrier := {p | ∃ u : W1p μ ⊤ 2, W1p.gradient u = WithLp.fst p ∧
    ((WithLp.snd p : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ √(V x) * W1p.value u x}
  zero_mem' := ⟨0, by rw [map_zero]; rfl, by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ, w1p_value_zero_ae (μ := μ)] with x h1 h2
    change ((0 : Lp ℝ 2 μ) : E → ℝ) x = _; rw [h1, h2, Pi.zero_apply, mul_zero]⟩
  add_mem' := by
    rintro p q ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩
    refine ⟨u + v, ?_, ?_⟩
    · rw [map_add, hu1, hv1]; rfl
    · filter_upwards [Lp.coeFn_add (WithLp.snd p) (WithLp.snd q), hu2, hv2,
        ae_of_restrict_top (W1p.value_add_ae u v)] with x hadd hpu hqv huv
      change (WithLp.snd p + WithLp.snd q : Lp ℝ 2 μ) x = _
      rw [hadd, Pi.add_apply, hpu, hqv, huv, Pi.add_apply, mul_add]
  smul_mem' := by
    rintro c p ⟨u, hu1, hu2⟩
    refine ⟨c • u, ?_, ?_⟩
    · rw [map_smul, hu1]; rfl
    · filter_upwards [Lp.coeFn_smul c (WithLp.snd p), hu2,
        ae_of_restrict_top (W1p.value_smul_ae c u)] with x hsm hpu hcu
      change (c • WithLp.snd p : Lp ℝ 2 μ) x = _
      rw [hsm, Pi.smul_apply, smul_eq_mul, hpu, hcu, Pi.smul_apply, smul_eq_mul]; ring

/-- The bundled weighted Hilbert Sobolev space `H_V(E) = W^{1,2}(E) ∩ L²_V(E)` equipped with the
inner product `⟪u, v⟫ = ∫ ⟪∇u, ∇v⟫ dμ + ∫ V u v dμ`. -/
abbrev ConfinedH1 (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) :=
  confinedH1JetSubmodule μ V

/-- Membership in `confinedH1JetSubmodule μ V` characterizes weighted gradient-value jets
`(∇u, √V · u)` arising from `u : W1p μ ⊤ 2`. -/
@[simp]
theorem mem_confinedH1JetSubmodule_iff {V : E → ℝ}
    {p : WithLp 2 (Lp E 2 (μ.restrict ((⊤ : Opens E) : Set E)) × Lp ℝ 2 μ)} :
    p ∈ confinedH1JetSubmodule μ V ↔ ∃ u : W1p μ ⊤ 2, W1p.gradient u = WithLp.fst p ∧
      ((WithLp.snd p : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ √(V x) * W1p.value u x := by rfl

namespace ConfinedH1

/-- The weighted `L²` value component `x ↦ √(V x) * u(x)` of `u : ConfinedH1 μ V`. -/
def weightedValue {V : E → ℝ} (u : ConfinedH1 μ V) : Lp ℝ 2 μ := WithLp.snd u.val

/-- Underlying `W^{1,2}(E)` representative of `u : ConfinedH1 μ V`. -/
def toW1p {V : E → ℝ} (u : ConfinedH1 μ V) : W1p μ ⊤ 2 :=
  (mem_confinedH1JetSubmodule_iff.1 u.property).choose

/-- `W1p.gradient (toW1p u)` coincides with the first coordinate of `u`. -/
theorem gradient_toW1p {V : E → ℝ} (u : ConfinedH1 μ V) :
    W1p.gradient (toW1p u) = WithLp.fst u.val :=
  (mem_confinedH1JetSubmodule_iff.1 u.property).choose_spec.1

/-- Almost-everywhere formula `(weightedValue u) x = √(V x) * W1p.value (toW1p u) x`. -/
theorem weightedValue_apply_ae {V : E → ℝ} (u : ConfinedH1 μ V) :
    (weightedValue u : E → ℝ) =ᵐ[μ] fun x ↦ √(V x) * W1p.value (toW1p u) x :=
  (mem_confinedH1JetSubmodule_iff.1 u.property).choose_spec.2

/-- Construct a `ConfinedH1 μ V` element from `w ∈ W^{1,2}(E)` with `MemConfinedH1 μ V w`. -/
def ofW1p {V : E → ℝ} (w : W1p μ ⊤ 2) (hw : MemConfinedH1 μ V w) : ConfinedH1 μ V :=
  ⟨WithLp.toLp 2 (W1p.gradient w, hw.memLp_sqrt.toLp _),
    mem_confinedH1JetSubmodule_iff.2 ⟨w, rfl, hw.memLp_sqrt.coeFn_toLp⟩⟩

/-- Squared norm decomposition `‖u‖² = ‖∇u‖² + ‖√V u‖²`. -/
theorem norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq {V : E → ℝ} (u : ConfinedH1 μ V) :
    ‖u‖ ^ 2 = ‖W1p.gradient (toW1p u)‖ ^ 2 + ‖weightedValue u‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = ‖W1p.gradient (toW1p u)‖ ^ 2 + ‖weightedValue u‖ ^ 2
  rw [gradient_toW1p, weightedValue]
  exact WithLp.prod_norm_sq_eq_of_L2 u.val

/-- Gradient norm bound `‖∇u‖_{L²} ≤ ‖u‖_{H_V}`. -/
theorem norm_gradient_le {V : E → ℝ} (u : ConfinedH1 μ V) : ‖W1p.gradient (toW1p u)‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq]
  linarith [sq_nonneg ‖weightedValue u‖]

/-- Weighted value norm bound `‖√V u‖_{L²} ≤ ‖u‖_{H_V}`. -/
theorem norm_weightedValue_le {V : E → ℝ} (u : ConfinedH1 μ V) : ‖weightedValue u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq]
  linarith [sq_nonneg ‖W1p.gradient (toW1p u)‖]

section ConfiningHilbert

variable [FiniteDimensional ℝ E] {V : E → ℝ} {a₀ : ℝ} [hV : IsConfiningPotential μ V a₀]

/-- `ConfinedH1 μ V` is second-countable when `E` is finite-dimensional. -/
instance instSecondCountableTopology : SecondCountableTopology (ConfinedH1 μ V) := by
  have h2 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hprod : SecondCountableTopology
      (WithLp 2 (Lp E 2 (μ.restrict ((⊤ : Opens E) : Set E)) × Lp ℝ 2 μ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toHomeomorph.isInducing.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- `ConfinedH1 μ V` is separable when `E` is finite-dimensional. -/
instance instSeparableSpace : SeparableSpace (ConfinedH1 μ V) := inferInstance

include hV

/-- Uniqueness of the `W^{1,2}(E)` representative for any confining potential. -/
theorem toW1p_eq_of_jet {u : ConfinedH1 μ V} {w : W1p μ ⊤ 2}
    (hw : (weightedValue u : E → ℝ) =ᵐ[μ] fun x ↦ √(V x) * W1p.value w x) : toW1p u = w := by
  refine W1p.ext_value (Lp.ext (ae_restrict_top_of_ae ?_))
  filter_upwards [weightedValue_apply_ae u, hw, hV.ae_pos] with x h1 h2 hpos
  exact mul_left_cancel₀ (Real.sqrt_pos.2 hpos).ne' (h1.symm.trans h2)

omit [FiniteDimensional ℝ E] in
/-- Every `u : ConfinedH1 μ V` satisfies `MemConfinedH1 μ V (toW1p u)`. -/
theorem toW1p_mem (u : ConfinedH1 μ V) : MemConfinedH1 μ V (toW1p u) :=
  (memConfinedH1_iff_memLp_sqrt hV.ae_nonneg).2
    ((Lp.memLp (weightedValue u)).ae_eq (weightedValue_apply_ae u))

/-- Left inverse property: `toW1p (ofW1p w hw) = w`. -/
@[simp]
theorem toW1p_ofW1p (w : W1p μ ⊤ 2) (hw : MemConfinedH1 μ V w) :
    toW1p (ofW1p w hw) = w := toW1p_eq_of_jet (hV := hV) hw.memLp_sqrt.coeFn_toLp

omit [FiniteDimensional ℝ E] hV in
/-- Extensionality on `ConfinedH1 μ V` via the underlying `W^{1,2}(E)` element. -/
theorem ext_toW1p {u v : ConfinedH1 μ V} (h : toW1p u = toW1p v) : u = v := by
  refine Subtype.ext ((WithLp.ext_iff _).2 (Prod.ext ?_ (Lp.ext ?_)))
  · change WithLp.fst u.val = WithLp.fst v.val; rw [← gradient_toW1p u, ← gradient_toW1p v, h]
  · filter_upwards [weightedValue_apply_ae u, weightedValue_apply_ae v] with x hu hv
    change (weightedValue u : E → ℝ) x = (weightedValue v : E → ℝ) x; rw [hu, hv, h]

/-- Right inverse property: `ofW1p (toW1p u) (toW1p_mem u) = u`. -/
@[simp]
theorem ofW1p_toW1p (u : ConfinedH1 μ V) : ofW1p (toW1p u) (toW1p_mem u) = u :=
  ext_toW1p (toW1p_ofW1p _ _)

/-- `toW1p` maps `0 : ConfinedH1 μ V` to `0 : W1p μ ⊤ 2`. -/
@[simp]
theorem toW1p_zero : toW1p (0 : ConfinedH1 μ V) = 0 :=
  toW1p_eq_of_jet (hV := hV) (by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ, w1p_value_zero_ae (μ := μ)] with x h1 h2
    change ((0 : Lp ℝ 2 μ) : E → ℝ) x = _; rw [h1, h2, Pi.zero_apply, mul_zero])

/-- `toW1p` is additive on `ConfinedH1 μ V`. -/
@[simp]
theorem toW1p_add (u v : ConfinedH1 μ V) : toW1p (u + v) = toW1p u + toW1p v :=
  toW1p_eq_of_jet (hV := hV) (by
    filter_upwards [Lp.coeFn_add (weightedValue u) (weightedValue v), weightedValue_apply_ae u,
      weightedValue_apply_ae v, ae_of_restrict_top (W1p.value_add_ae (toW1p u) (toW1p v))]
      with x hadd hu hv huv
    change (weightedValue u + weightedValue v : Lp ℝ 2 μ) x = _
    rw [hadd, Pi.add_apply, hu, hv, huv, Pi.add_apply, mul_add])

/-- `toW1p` preserves real scalar multiplication on `ConfinedH1 μ V`. -/
@[simp]
theorem toW1p_smul (c : ℝ) (u : ConfinedH1 μ V) : toW1p (c • u) = c • toW1p u :=
  toW1p_eq_of_jet (hV := hV) (by
    filter_upwards [Lp.coeFn_smul c (weightedValue u), weightedValue_apply_ae u,
      ae_of_restrict_top (W1p.value_smul_ae c (toW1p u))] with x hsm hu hcu
    change (c • weightedValue u : Lp ℝ 2 μ) x = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, hu, hcu, Pi.smul_apply, smul_eq_mul]; ring)

/-- `toW1p` preserves negation on `ConfinedH1 μ V`. -/
@[simp]
theorem toW1p_neg (u : ConfinedH1 μ V) : toW1p (-u) = -toW1p u := by
  rw [← neg_one_smul ℝ u, ← neg_one_smul ℝ (toW1p u)]; exact toW1p_smul (-1) u

/-- `toW1p` preserves subtraction on `ConfinedH1 μ V`. -/
@[simp]
theorem toW1p_sub (u v : ConfinedH1 μ V) : toW1p (u - v) = toW1p u - toW1p v := by
  rw [sub_eq_add_neg, toW1p_add, toW1p_neg, ← sub_eq_add_neg]

/-- Canonical linear equivalence `ConfinedH1 μ V ≃ₗ[ℝ] confinedH1Submodule μ V`. -/
def equivSubmodule : ConfinedH1 μ V ≃ₗ[ℝ] confinedH1Submodule μ V where
  toFun u := ⟨toW1p u, toW1p_mem u⟩
  map_add' u v := Subtype.ext (toW1p_add u v)
  map_smul' c u := Subtype.ext (toW1p_smul c u)
  invFun w := ofW1p w.val w.property
  left_inv u := ofW1p_toW1p u
  right_inv w := Subtype.ext (toW1p_ofW1p w.val w.property)

omit [FiniteDimensional ℝ E] in
/-- Explicit integral formula for the inner product on `ConfinedH1 μ V`:
`⟪u, v⟫ = ∫ ⟪∇u, ∇v⟫ ∂μ + ∫ V u v ∂μ`. -/
theorem inner_eq_integral (u v : ConfinedH1 μ V) :
    ⟪u, v⟫_ℝ = (∫ x, ⟪W1p.gradient (toW1p u) x, W1p.gradient (toW1p v) x⟫_ℝ ∂μ) +
      ∫ x, V x * W1p.value (toW1p u) x * W1p.value (toW1p v) x ∂μ := by
  rw [Submodule.coe_inner, WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
    setIntegral_top_eq]
  congr 1
  · simp only [gradient_toW1p]; rfl
  · refine integral_congr_ae ?_
    filter_upwards [weightedValue_apply_ae u, weightedValue_apply_ae v, hV.ae_nonneg]
      with x hu hv hVx
    change ⟪(weightedValue u : E → ℝ) x, (weightedValue v : E → ℝ) x⟫_ℝ = _
    rw [hu, hv, RCLike.inner_apply, conj_trivial]
    calc (√(V x) * W1p.value (toW1p v) x) * (√(V x) * W1p.value (toW1p u) x)
        = (√(V x) * √(V x)) * W1p.value (toW1p u) x * W1p.value (toW1p v) x := by ring
      _ = V x * W1p.value (toW1p u) x * W1p.value (toW1p v) x := by rw [Real.mul_self_sqrt hVx]

omit [FiniteDimensional ℝ E] in
/-- Explicit integral formula for the squared norm on `ConfinedH1 μ V`:
`‖u‖² = ∫ ‖∇u‖² ∂μ + ∫ V u² ∂μ`. -/
theorem norm_sq_eq_integral (u : ConfinedH1 μ V) :
    ‖u‖ ^ 2 = (∫ x, ‖W1p.gradient (toW1p u) x‖ ^ 2 ∂μ) +
      ∫ x, V x * (W1p.value (toW1p u) x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  simp_rw [real_inner_self_eq_norm_sq, mul_assoc, ← sq]

omit [FiniteDimensional ℝ E] in
/-- Coercivity estimate `a₀ ‖u‖_{L²}² ≤ ‖√V u‖_{L²}²`. -/
theorem a₀_mul_norm_value_sq_le_norm_weightedValue_sq (u : ConfinedH1 μ V) :
    a₀ * ‖W1p.value (toW1p u)‖ ^ 2 ≤ ‖weightedValue u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq,
    ← integral_const_mul]
  refine integral_mono_ae
    ((memLp_of_restrict_top (Lp.memLp (W1p.value (toW1p u)))).norm.integrable_sq.const_mul a₀)
    (Lp.memLp (weightedValue u)).norm.integrable_sq ?_
  filter_upwards [weightedValue_apply_ae u, hV.ae_le] with x hwx hle
  rw [hwx, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (hV.a₀_pos.le.trans hle)]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
/-- Coercivity estimate `a₀ ‖u‖_{L²}² ≤ ‖u‖_{H_V}²`. -/
theorem a₀_mul_norm_value_sq_le (u : ConfinedH1 μ V) :
    a₀ * ‖W1p.value (toW1p u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq]
  linarith [a₀_mul_norm_value_sq_le_norm_weightedValue_sq u, sq_nonneg ‖W1p.gradient (toW1p u)‖]

omit [FiniteDimensional ℝ E] in
/-- Value norm bound `‖W1p.value (toW1p u)‖² ≤ a₀⁻¹ ‖u‖²`. -/
theorem norm_value_sq_le (u : ConfinedH1 μ V) :
    ‖W1p.value (toW1p u)‖ ^ 2 ≤ a₀⁻¹ * ‖u‖ ^ 2 := by
  have h := div_le_div_of_nonneg_right (a₀_mul_norm_value_sq_le u) hV.a₀_pos.le
  rwa [mul_div_cancel_left₀ _ hV.a₀_pos.ne', div_eq_inv_mul] at h

omit [FiniteDimensional ℝ E] in
/-- `W^{1,2}` norm bound `‖toW1p u‖² ≤ max 1 a₀⁻¹ * ‖u‖²`. -/
theorem norm_toW1p_sq_le (u : ConfinedH1 μ V) :
    ‖toW1p u‖ ^ 2 ≤ max 1 a₀⁻¹ * ‖u‖ ^ 2 := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq]
  have hv : ‖W1p.value (toW1p u)‖ ^ 2 ≤ a₀⁻¹ * ‖weightedValue u‖ ^ 2 := by
    have h := div_le_div_of_nonneg_right
      (a₀_mul_norm_value_sq_le_norm_weightedValue_sq u) hV.a₀_pos.le
    rwa [mul_div_cancel_left₀ _ hV.a₀_pos.ne', div_eq_inv_mul] at h
  nlinarith [le_max_left (1 : ℝ) a₀⁻¹, le_max_right (1 : ℝ) a₀⁻¹,
    sq_nonneg ‖W1p.gradient (toW1p u)‖, sq_nonneg ‖weightedValue u‖]

/-- `confinedH1JetSubmodule μ V` is closed in `WithLp 2 (Lp E 2 (μ.restrict ⊤) × Lp ℝ 2 μ)`. -/
theorem isClosed_confinedH1JetSubmodule :
    IsClosed (confinedH1JetSubmodule μ V :
      Set (WithLp 2 (Lp E 2 (μ.restrict ((⊤ : Opens E) : Set E)) × Lp ℝ 2 μ))) := by
  rw [← isSeqClosed_iff_isClosed]; intro pn p hmem hlim
  rw [SetLike.mem_coe, mem_confinedH1JetSubmodule_iff]
  let un : ℕ → ConfinedH1 μ V := fun n ↦ ⟨pn n, hmem n⟩
  have hgrad_lim : Tendsto (fun n ↦ W1p.gradient (toW1p (un n))) atTop (𝓝 (WithLp.fst p)) :=
    (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst.tendsto p).comp hlim).congr
      fun n ↦ (gradient_toW1p (un n)).symm
  have hwt_lim : Tendsto (fun n ↦ weightedValue (un n)) atTop (𝓝 (WithLp.snd p)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd.tendsto p).comp hlim
  have hu_cauchy : CauchySeq (fun n ↦ toW1p (un n)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let M : ℝ := √(max 1 a₀⁻¹)
    have hM_pos : 0 < M := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / M) (div_pos hε hM_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hnorm : ‖toW1p (un m) - toW1p (un n)‖ ≤ M * ‖un m - un n‖ := by
      rw [← toW1p_sub, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
      exact norm_toW1p_sq_le (un m - un n)
    calc dist (toW1p (un m)) (toW1p (un n)) = ‖toW1p (un m) - toW1p (un n)‖ := dist_eq_norm _ _
      _ ≤ M * ‖un m - un n‖ := hnorm
      _ = M * dist (pn m) (pn n) := by rw [← dist_eq_norm]; rfl
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (hN m hm n hn) hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  obtain ⟨ns, hns, hns1⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W1p.value.continuous.tendsto u).comp hu_lim)).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hwt_lim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨u, tendsto_nhds_unique (by
    simpa only [Function.comp_def] using
      (W1p.gradient.continuous.tendsto u).comp hu_lim) hgrad_lim, ?_⟩
  have hns1' : ∀ᵐ x ∂μ, Tendsto (fun i ↦ W1p.value (toW1p (un (ns i))) x) atTop
      (𝓝 (W1p.value u x)) := by
    filter_upwards [ae_of_restrict_top hns1] with x hx
    simpa only [Function.comp_apply] using hx
  filter_upwards [hns1'.mono fun x hx ↦ hx.comp hms.tendsto_atTop, hms2,
    ae_all_iff.2 fun k ↦ weightedValue_apply_ae (un (ns (ms k)))] with x hx1 hx2 hxk
  exact tendsto_nhds_unique hx2 ((hx1.const_mul (√(V x))).congr fun k ↦ (hxk k).symm)

/-- Completeness of the weighted Hilbert Sobolev space `ConfinedH1 μ V`. -/
instance instCompleteSpace : CompleteSpace (ConfinedH1 μ V) :=
  isClosed_confinedH1JetSubmodule.completeSpace_coe

end ConfiningHilbert

end ConfinedH1

end ConfinedH1Space

/-! ### Continuous linear embeddings (`toW1pL` and `toLpL`) -/

section Embeddings

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace ConfinedH1

/-- Continuous linear embedding `ConfinedH1 μ V →L[ℝ] W1p μ ⊤ 2`. -/
def toW1pL (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) {a₀ : ℝ}
    [hV : IsConfiningPotential μ V a₀] : ConfinedH1 μ V →L[ℝ] W1p μ ⊤ 2 :=
  ({ toFun := toW1p, map_add' := toW1p_add, map_smul' := toW1p_smul } :
      ConfinedH1 μ V →ₗ[ℝ] W1p μ ⊤ 2).mkContinuous (max 1 (1 / √a₀)) fun u ↦ by
    change ‖toW1p u‖ ≤ max 1 (1 / √a₀) * ‖u‖
    have hC : 0 ≤ max 1 (1 / √a₀) := le_trans zero_le_one (le_max_left _ _)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow]
    refine (norm_toW1p_sq_le u).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    refine max_le (by nlinarith [le_max_left (1 : ℝ) (1 / √a₀)]) ?_
    rw [show a₀⁻¹ = (1 / √a₀) ^ 2 by rw [one_div, inv_pow, Real.sq_sqrt hV.a₀_pos.le]]
    exact pow_le_pow_left₀ (by positivity) (le_max_right 1 (1 / √a₀)) 2

/-- The canonical continuous linear embedding `ConfinedH1 μ V →L[ℝ] Lp ℝ 2 μ`. -/
def toLpL (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] : ConfinedH1 μ V →L[ℝ] Lp ℝ 2 μ :=
  (lpTopₗᵢ μ 2).toContinuousLinearMap.comp (W1p.value.comp (toW1pL μ V))

section EmbeddingProps

variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
  [hV : IsConfiningPotential μ V a₀]

include hV

/-- Application formula for the continuous linear embedding `toW1pL`. -/
@[grind =]
theorem toW1pL_apply (u : ConfinedH1 μ V) : toW1pL μ V u = toW1p u := (rfl)

/-- The continuous embedding `ConfinedH1.toW1pL` is injective. -/
theorem toW1pL_injective : Function.Injective (toW1pL μ V) := fun _ _ h ↦ ext_toW1p h

/-- Operator norm bound `‖toW1pL μ V‖ ≤ max 1 (1 / √a₀)`. -/
theorem norm_toW1pL_le : ‖toW1pL μ V‖ ≤ max 1 (1 / √a₀) :=
  LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _

/-- Almost-everywhere identification of `ConfinedH1.toLpL μ V u` with `W1p.value (toW1p u)`. -/
theorem toLpL_apply_ae (u : ConfinedH1 μ V) :
    (toLpL μ V u : E → ℝ) =ᵐ[μ] (W1p.value (toW1p u) : E → ℝ) :=
  coeFn_lpTopₗᵢ (W1p.value (toW1p u))

/-- Norm identity `‖toLpL μ V u‖ = ‖W1p.value (toW1p u)‖`. -/
theorem norm_toLpL_eq (u : ConfinedH1 μ V) : ‖toLpL μ V u‖ = ‖W1p.value (toW1p u)‖ :=
  (lpTopₗᵢ μ 2).norm_map (W1p.value (toW1p u))

/-- The canonical embedding `ConfinedH1.toLpL` is injective. -/
theorem toLpL_injective : Function.Injective (toLpL μ V) := fun u v h ↦ by
  have h' : lpTopₗᵢ μ 2 (W1p.value (toW1p u)) = lpTopₗᵢ μ 2 (W1p.value (toW1p v)) := by
    simpa only [toLpL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearIsometry.coe_toContinuousLinearMap, toW1pL_apply] using h
  exact ext_toW1p (W1p.ext_value ((lpTopₗᵢ μ 2).injective h'))

/-- Pointwise `L²` coercivity bound `‖toLpL μ V u‖² ≤ a₀⁻¹ ‖u‖²`. -/
theorem norm_toLpL_sq_le (u : ConfinedH1 μ V) : ‖toLpL μ V u‖ ^ 2 ≤ a₀⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_toLpL_eq]; exact norm_value_sq_le u

/-- Operator norm bound `‖toLpL μ V‖ ≤ (√a₀)⁻¹`. -/
theorem norm_toLpL_le : ‖toLpL μ V‖ ≤ (√a₀)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, inv_pow, Real.sq_sqrt hV.a₀_pos.le]
    exact norm_toLpL_sq_le u

end EmbeddingProps
end ConfinedH1
end Embeddings

/-! ### Smooth test function inclusions and witnesses -/

section TestFunctions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace ConfinedH1

private theorem memConfinedH1_ofTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ)
    {a₀ : ℝ} [hV : IsConfiningPotential μ V a₀] (φ : 𝓓((⊤ : Opens E), ℝ)) :
    MemConfinedH1 μ V (W1p.ofTestFunctionₗ μ ⊤ 2 φ) := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : E)
  obtain ⟨C, hC⟩ := hV.locallyBounded R
  have hφ2 : Integrable (fun x ↦ (φ : E → ℝ) x ^ 2) μ :=
    (φ.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun r : ℝ ↦ r ^ 2) (zero_pow two_ne_zero))
  refine (hφ2.const_mul (max C 0)).mono' (hV.aestronglyMeasurable.mul
    ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).pow 2)) ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) φ, hC, hV.ae_nonneg]
    with x hxv hCx hVx
  rw [hxv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hVx, abs_of_nonneg (sq_nonneg _)]
  by_cases hφx : (φ : E → ℝ) x = 0
  · simp only [hφx, zero_pow two_ne_zero, mul_zero]; positivity
  · have hmem : ‖x‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using
        hR (subset_tsupport _ (Function.mem_support.2 hφx))
    exact mul_le_mul_of_nonneg_right ((hCx hmem).trans (le_max_left C 0)) (sq_nonneg _)

/-- Every smooth compactly supported test function `φ ∈ 𝓓(⊤, ℝ)` belongs to `ConfinedH1 μ V`. -/
def ofTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] (φ : 𝓓((⊤ : Opens E), ℝ)) : ConfinedH1 μ V :=
  ofW1p (W1p.ofTestFunctionₗ μ ⊤ 2 φ) (memConfinedH1_ofTestFunction μ V φ)

/-- The canonical linear map `𝓓(⊤, ℝ) →ₗ[ℝ] ConfinedH1 μ V`. -/
def ofTestFunctionₗ (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ConfinedH1 μ V where
  toFun := ofTestFunction μ V
  map_add' _ _ := ext_toW1p (by simp only [toW1p_add, ofTestFunction, toW1p_ofW1p, map_add])
  map_smul' _ _ := ext_toW1p (by simp only [RingHom.id_apply, toW1p_smul, ofTestFunction,
    toW1p_ofW1p, map_smul])

section TestFunctionProps

variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
  [hV : IsConfiningPotential μ V a₀]

include hV

/-- Applying `toW1p` to `ofTestFunctionₗ μ V φ` recovers `W1p.ofTestFunctionₗ μ ⊤ 2 φ`. -/
@[grind =]
theorem toW1p_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    toW1p (ofTestFunctionₗ μ V φ) = W1p.ofTestFunctionₗ μ ⊤ 2 φ :=
  toW1p_ofW1p (W1p.ofTestFunctionₗ μ ⊤ 2 φ) (memConfinedH1_ofTestFunction μ V φ)

/-- Almost-everywhere evaluation of `toLpL μ V (ofTestFunctionₗ μ V φ)`. -/
theorem toLpL_ofTestFunctionₗ_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (toLpL μ V (ofTestFunctionₗ μ V φ) : E → ℝ) =ᵐ[μ] (φ : E → ℝ) := by
  have h := toLpL_apply_ae (ofTestFunctionₗ μ V φ); rw [toW1p_ofTestFunctionₗ] at h
  exact h.trans (W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) φ)

end TestFunctionProps
end ConfinedH1

section Witnesses

variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
  [hV : IsConfiningPotential μ V a₀]

include hV in
/-- Every confining weighted Sobolev space `ConfinedH1 μ V` is nontrivial: a smooth bump function
provides a nonzero element with nonzero `L²` image. -/
instance ConfinedH1.instNontrivial : Nontrivial (ConfinedH1 μ V) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  refine ⟨⟨ConfinedH1.ofTestFunctionₗ μ V φ, 0, fun h0 ↦ ?_⟩⟩
  have hlp : ConfinedH1.toLpL μ V (ConfinedH1.ofTestFunctionₗ μ V φ) = 0 := by rw [h0, map_zero]
  have hae : (φ : E → ℝ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ConfinedH1.toLpL_ofTestFunctionₗ_ae (μ := μ) (V := V) φ,
      Lp.coeFn_zero ℝ 2 μ] with x h1 h2
    rw [hlp, h2, Pi.zero_apply] at h1; exact h1.symm
  have hall := (φ.continuous.ae_eq_iff_eq μ continuous_const).1 hae
  have h1 : (φ : E → ℝ) 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  linarith [congrFun hall 0]

end Witnesses

/-- Negative witness for `MemConfinedH1`: on `ℝ` with Lebesgue measure, the Gaussian
`u(x) = exp (-x² / 2)` lies in `W^{1,2}(ℝ)` while `V(x) = exp (x²) + 1` is a confining potential
with lower bound `1`, yet `u ∉ H_V(ℝ)`. -/
theorem exists_not_memConfinedH1_real :
    ∃ (V : ℝ → ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2),
      IsConfiningPotential (volume : Measure ℝ) V 1 ∧
      ¬ MemConfinedH1 (volume : Measure ℝ) V u := by
  let V : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2) + 1
  have hV : IsConfiningPotential (volume : Measure ℝ) V 1 :=
    IsConfiningPotential.of_continuous zero_lt_one
      ((Real.continuous_exp.comp (continuous_pow 2)).add continuous_const)
      (fun x ↦ by linarith [Real.exp_pos (x ^ 2)]) (Filter.tendsto_atTop.2 fun M ↦
        Filter.mem_cocompact.2 ⟨closedBall (0 : ℝ) (√(max M 0)), isCompact_closedBall _ _,
          fun x hx ↦ by
            have hgt : √(max M 0) < |x| := by
              simpa [mem_closedBall, Real.dist_eq, not_le] using hx
            have hsq : max M 0 ≤ x ^ 2 := by
              simpa [Real.sq_sqrt (le_max_right _ _), sq_abs] using
                pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2
            change M ≤ Real.exp (x ^ 2) + 1
            linarith [Real.add_one_le_exp (x ^ 2), le_max_left M 0]⟩)
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2))
  let g : ℝ → ℝ := fun x ↦ -x * Real.exp (-(x ^ 2 / 2))
  have hf_diff : ContDiff ℝ 1 f := Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)
  have hf_grad (x : ℝ) : ∇ f x = g x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring
    rw [gradient_eq_deriv]
    exact (by simpa [f, g, mul_comm] using h1.exp : HasDerivAt f (g x) x).deriv
  have hf_mem : MemLp f 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_eq]
    refine (memLp_two_iff_integrable_sq_norm hf_diff.continuous.aestronglyMeasurable).2
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
        (Eventually.of_forall fun x ↦ by
          change Real.exp (-1 * x ^ 2) = ‖Real.exp (-(x ^ 2 / 2))‖ ^ 2
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]; congr 1; ring))
  have hg_mem : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_eq]
    have hg_cont : Continuous g := continuous_id.neg.mul hf_diff.continuous
    refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).2
      (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
        (hg_cont.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs,
      show g x ^ 2 = x ^ 2 * Real.exp (-(x ^ 2)) by
        dsimp only [g]; rw [mul_pow, neg_sq, ← Real.exp_natCast_mul]; congr 2; ring]
    calc x ^ 2 * Real.exp (-(x ^ 2))
        ≤ 2 * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x ^ 2 / 2)])
            (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2) * x ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hweak : HasWeakFDerivOn (volume : Measure ℝ) ⊤ (hf_mem.toLp f)
      (fun x ↦ innerSL ℝ (hg_mem.toLp g x)) :=
    ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      hf_diff.contDiffOn).congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv
      (hg_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, hf_grad])
  let u : W1p (volume : Measure ℝ) ⊤ 2 := W1p.mk (hf_mem.toLp f) (hg_mem.toLp g) hweak
  refine ⟨V, u, hV, fun hmem ↦ ?_⟩
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) :=
    hmem.mono' aestronglyMeasurable_const ((ae_of_restrict_top (W1p.value_mk (hf_mem.toLp f)
      (hg_mem.toLp g) hweak ▸ hf_mem.coeFn_toLp)).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg zero_le_one, hx]
      change (1 : ℝ) ≤ (Real.exp (x ^ 2) + 1) * Real.exp (-(x ^ 2 / 2)) ^ 2
      rw [← Real.exp_natCast_mul, show (2 : ℕ) * -(x ^ 2 / 2) = -(x ^ 2) by ring, add_mul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith [Real.exp_pos (-(x ^ 2))])
  rcases integrable_const_iff.1 h1_int with h0 | hfin
  · exact one_ne_zero h0
  · exact hfin.measure_univ_lt_top.ne (by simp)

end TestFunctions

end TauCeti

end
