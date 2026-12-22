module

public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet

import PaperLib.Analysis.FractionalSobolev.UniqueContinuation

/-!
# Fractional Schrödinger Exterior Dirichlet Problem and `L²(Ω)` Runge Approximation

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
fractional order `s : ℝ`, this module develops the weak variational theory of the fractional
Schrödinger operator `(-Δ)^s + q` on bounded domains `Ω ⊆ E` with essentially bounded nonnegative
potentials `q ∈ L^∞(E; ℝ)`, the exterior Dirichlet-to-Neumann (DN) continuous linear map on
`PaperLib.FractionalSobolev.ExteriorTraceSpace`, and the `L²(Ω)` Runge approximation theorem from
smooth compactly supported exterior sources in a nonempty open set `W ⊆ (closure Ω)ᶜ`:

1. **Fractional Schrödinger bilinear form (`schrodingerForm`, `schrodingerFormCLM`)**:
   `schrodingerForm s Ω q u v = u.fracDirichletForm v + ∫ x in Ω, q x * u.toLp x * v.toLp x` is
   symmetric, real-bilinear, bounded by `(1 + (eLpNorm q ⊤ volume).toReal) * ‖u‖ * ‖v‖` when
   `MemLp q ⊤ volume`, bounded below by `u.fracSeminormSq` when `0 ≤ᵐ[volume.restrict Ω] q`, and
   coercive on `(exteriorTraceCLM E s Ω).ker = tildeSubmodule E s Ω` for `[Nontrivial E]`,
   `0 < s < 1`, bounded `Ω`, `MemLp q ⊤ volume`, and `0 ≤ᵐ[volume] q`.
2. **Exterior Dirichlet weak solution (`schrodingerSol`) and DN map (`schrodingerDNMap`)**:
   via `IsCoercive.harmonicLift` and `IsCoercive.dirichletToNeumann`, every exterior datum
   `ψ ∈ RealFracSobolev E s` admits a unique weak solution `v_ψ = schrodingerSol ... ψ` satisfying
   `v_ψ - ψ ∈ tildeSubmodule E s Ω` and `schrodingerForm s Ω q v_ψ w = 0` for all
   `w ∈ tildeSubmodule E s Ω`, depending linearly and continuously on `ψ` and inducing the
   symmetric positive-semidefinite DN map `schrodingerDNMap`.
3. **`L²(Ω)` Runge approximation (`restrictToDomainLp`, `schrodingerRungeSet`,
   `dense_schrodingerRungeSet`)**:
   for open bounded `Ω ⊆ E` and nonempty open `W ⊆ (closure Ω)ᶜ`, the Runge set of domain
   restrictions `{v_ψ|_Ω : ψ ∈ C_c^∞(W)}` forms a linear subspace of `Lp ℝ 2 (volume.restrict Ω)`
   whose orthogonal complement vanishes by Lax--Milgram duality on `tildeSubmodule E s Ω` combined
   with the fractional Sobolev unique continuation principle (`eq_zero_of_ucp`), proving density in
   `Lp ℝ 2 (volume.restrict Ω)` alongside active `[Nontrivial E]` and `W = ∅` sharpness witnesses.

## Main declarations

* `PaperLib.FractionalSobolev.schrodingerForm`,
  `PaperLib.FractionalSobolev.schrodingerForm_def`,
  `PaperLib.FractionalSobolev.schrodingerForm_symm`,
  `PaperLib.FractionalSobolev.integrableOn_pot_mul`,
  `PaperLib.FractionalSobolev.abs_schrodingerForm_le`,
  `PaperLib.FractionalSobolev.fracSeminormSq_le_schrodingerForm_self_of_restrict`,
  `PaperLib.FractionalSobolev.fracSeminormSq_le_schrodingerForm_self`,
  `PaperLib.FractionalSobolev.schrodingerFormCLM`,
  `PaperLib.FractionalSobolev.isCoercive_zeroTraceForm_schrodingerFormCLM`:
  fractional Schrödinger bilinear form, `L^∞` continuity, seminorm lower bound, and zero-trace
  coercivity on `H̃^s(Ω)`.
* `PaperLib.FractionalSobolev.schrodingerSol`,
  `PaperLib.FractionalSobolev.schrodingerSol_sub_mem_tildeSubmodule`,
  `PaperLib.FractionalSobolev.schrodingerForm_schrodingerSol_eq_zero`,
  `PaperLib.FractionalSobolev.existsUnique_schrodingerSol`,
  `PaperLib.FractionalSobolev.schrodingerDNMap`,
  `PaperLib.FractionalSobolev.schrodingerDNMap_apply_trace`,
  `PaperLib.FractionalSobolev.schrodingerDNMap_symm`,
  `PaperLib.FractionalSobolev.schrodingerDNMap_self_nonneg`:
  weak exterior Dirichlet solver, linearity, unique variational solvability, and exterior DN map.
* `PaperLib.FractionalSobolev.restrictToDomainLp`,
  `PaperLib.FractionalSobolev.schrodingerRungeSubmodule`,
  `PaperLib.FractionalSobolev.schrodingerRungeSet`,
  `PaperLib.FractionalSobolev.dense_schrodingerRungeSet`,
  `PaperLib.FractionalSobolev.exists_dense_schrodingerRungeSet_balls`,
  `PaperLib.FractionalSobolev.schrodingerRungeSet_empty`,
  `PaperLib.FractionalSobolev.not_dense_schrodingerRungeSet_empty`:
  `L²(Ω)` restriction map, Runge subspace and set, density theorem, active `[Nontrivial E]`
  ball-pair witness, and empty-exterior sharpness counterexample.

## References

* Gunther Uhlmann, Philipp Zimmermann, *Fractional Calderón problem with
  $L^{\infty}$-conductivities*, arXiv:2610.17524 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open TauCeti.RealFracSobolev
namespace PaperLib.FractionalSobolev

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Fractional Schrödinger Bilinear Form and Zero-Trace Coercivity -/

section SchrodingerForm

/-- The fractional Schrödinger bilinear form
`B_q(u, v) = u.fracDirichletForm v + ∫ x in Ω, q x * u.toLp x * v.toLp x`
on `RealFracSobolev E s` for a domain `Ω : Set E` and potential `q : E → ℝ`. -/
def schrodingerForm (s : ℝ) (Ω : Set E) (q : E → ℝ) (u v : RealFracSobolev E s) : ℝ :=
  u.fracDirichletForm v + ∫ x in Ω, q x * u.toLp x * v.toLp x

/-- Definitional formula for `schrodingerForm`. -/
theorem schrodingerForm_def (s : ℝ) (Ω : Set E) (q : E → ℝ) (u v : RealFracSobolev E s) :
    schrodingerForm s Ω q u v =
      u.fracDirichletForm v + ∫ x in Ω, q x * u.toLp x * v.toLp x := by
  rfl

@[simp]
theorem schrodingerForm_zero_left (s : ℝ) (Ω : Set E) (q : E → ℝ) (v : RealFracSobolev E s) :
    schrodingerForm s Ω q 0 v = 0 := by
  rw [schrodingerForm_def, fracDirichletForm_zero_left, zero_add, toLp_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure E))] with x hx
  rw [Pi.zero_apply] at hx
  simp only [Pi.zero_apply, hx, mul_zero, zero_mul]

@[simp]
theorem schrodingerForm_zero_right (s : ℝ) (Ω : Set E) (q : E → ℝ) (u : RealFracSobolev E s) :
    schrodingerForm s Ω q u 0 = 0 := by
  rw [schrodingerForm_def, fracDirichletForm_zero_right, zero_add, toLp_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure E))] with x hx
  rw [Pi.zero_apply] at hx
  simp only [Pi.zero_apply, hx, mul_zero]

@[simp]
theorem schrodingerForm_zero_pot (s : ℝ) (Ω : Set E) (u v : RealFracSobolev E s) :
    schrodingerForm s Ω 0 u v = u.fracDirichletForm v := by
  simp [schrodingerForm_def]

@[simp]
theorem schrodingerForm_empty (s : ℝ) (q : E → ℝ) (u v : RealFracSobolev E s) :
    schrodingerForm s ∅ q u v = u.fracDirichletForm v := by
  simp [schrodingerForm_def]

/-- Symmetry of the fractional Schrödinger bilinear form `schrodingerForm`. -/
theorem schrodingerForm_symm (s : ℝ) (Ω : Set E) (q : E → ℝ) (u v : RealFracSobolev E s) :
    schrodingerForm s Ω q u v = schrodingerForm s Ω q v u := by
  rw [schrodingerForm_def, schrodingerForm_def, fracDirichletForm_symm]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  ring

private theorem integrable_lp_mul (f g : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun x : E ↦ f x * g x) volume := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm (g _)] using
    L2.integrable_inner (𝕜 := ℝ) f g

private theorem ae_abs_le_toReal_eLpNorm_top {q : E → ℝ} (hq : MemLp q ⊤ volume) :
    ∀ᵐ x ∂(volume : Measure E), |q x| ≤ (eLpNorm q ⊤ volume).toReal := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup q volume] with x hx
  have htop : eLpNormEssSup q volume = eLpNorm q ⊤ volume :=
    (eLpNorm_exponent_top hq.aestronglyMeasurable).symm
  rw [htop] at hx
  have h1 := ENNReal.toReal_mono hq.eLpNorm_ne_top hx
  rwa [← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1

/-- For `q ∈ L^∞(E)` and `u, v ∈ H^s(E)`, the potential product `x ↦ q x * u.toLp x * v.toLp x` is
integrable on `E` (and hence on every subset `Ω ⊆ E`). -/
theorem integrable_pot_mul {s : ℝ} {q : E → ℝ} (hq : MemLp q ⊤ volume)
    (u v : RealFracSobolev E s) :
    Integrable (fun x : E ↦ q x * u.toLp x * v.toLp x) volume := by
  have huv : Integrable (fun x : E ↦ u.toLp x * v.toLp x) volume :=
    integrable_lp_mul u.toLp v.toLp
  have hmeas : AEStronglyMeasurable (fun x : E ↦ q x * u.toLp x * v.toLp x) volume :=
    (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u.toLp)).mul
      (Lp.aestronglyMeasurable v.toLp)
  refine (huv.norm.const_mul (eLpNorm q ⊤ volume).toReal).mono' hmeas ?_
  filter_upwards [ae_abs_le_toReal_eLpNorm_top hq] with x hqx
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (u.toLp x * v.toLp x)]
  exact mul_le_mul_of_nonneg_right hqx (norm_nonneg _)

/-- For `q ∈ L^∞(E)` and `u, v ∈ H^s(E)`, the potential product `x ↦ q x * u.toLp x * v.toLp x` is
integrable on any set `Ω ⊆ E`. -/
theorem integrableOn_pot_mul {s : ℝ} (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume)
    (u v : RealFracSobolev E s) :
    IntegrableOn (fun x : E ↦ q x * u.toLp x * v.toLp x) Ω volume :=
  (integrable_pot_mul hq u v).integrableOn

/-- Left additivity of `schrodingerForm` when `MemLp q ⊤ volume`. -/
theorem schrodingerForm_add_left {s : ℝ} (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume)
    (u₁ u₂ v : RealFracSobolev E s) :
    schrodingerForm s Ω q (u₁ + u₂) v =
      schrodingerForm s Ω q u₁ v + schrodingerForm s Ω q u₂ v := by
  rw [schrodingerForm_def, schrodingerForm_def, schrodingerForm_def, fracDirichletForm_add_left]
  have hint : (∫ x in Ω, q x * (u₁ + u₂).toLp x * v.toLp x) =
      (∫ x in Ω, q x * u₁.toLp x * v.toLp x) + ∫ x in Ω, q x * u₂.toLp x * v.toLp x := by
    rw [← integral_add (integrableOn_pot_mul Ω hq u₁ v) (integrableOn_pot_mul Ω hq u₂ v)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u₁.toLp u₂.toLp)] with x hx
    change q x * (u₁ + u₂).toLp x * v.toLp x =
      q x * u₁.toLp x * v.toLp x + q x * u₂.toLp x * v.toLp x
    rw [toLp_add, hx, Pi.add_apply]
    ring
  rw [hint]
  ring

/-- Right additivity of `schrodingerForm` when `MemLp q ⊤ volume`. -/
theorem schrodingerForm_add_right {s : ℝ} (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume)
    (u v₁ v₂ : RealFracSobolev E s) :
    schrodingerForm s Ω q u (v₁ + v₂) =
      schrodingerForm s Ω q u v₁ + schrodingerForm s Ω q u v₂ := by
  rw [schrodingerForm_symm, schrodingerForm_add_left Ω hq, schrodingerForm_symm s Ω q v₁ u,
    schrodingerForm_symm s Ω q v₂ u]

/-- Left scalar-multiplication homogeneity of `schrodingerForm`. -/
theorem schrodingerForm_smul_left {s : ℝ} (Ω : Set E) (q : E → ℝ) (c : ℝ)
    (u v : RealFracSobolev E s) :
    schrodingerForm s Ω q (c • u) v = c * schrodingerForm s Ω q u v := by
  rw [schrodingerForm_def, schrodingerForm_def, fracDirichletForm_smul_left]
  have hint : (∫ x in Ω, q x * (c • u).toLp x * v.toLp x) =
      c * ∫ x in Ω, q x * u.toLp x * v.toLp x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c u.toLp)] with x hx
    change q x * (c • u).toLp x * v.toLp x = c * (q x * u.toLp x * v.toLp x)
    rw [toLp_smul, hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hint, mul_add]

/-- Right scalar-multiplication homogeneity of `schrodingerForm`. -/
theorem schrodingerForm_smul_right {s : ℝ} (Ω : Set E) (q : E → ℝ) (c : ℝ)
    (u v : RealFracSobolev E s) :
    schrodingerForm s Ω q u (c • v) = c * schrodingerForm s Ω q u v := by
  rw [schrodingerForm_symm, schrodingerForm_smul_left, schrodingerForm_symm]

private theorem norm_abs_toLp_eq (f : Lp ℝ 2 (volume : Measure E)) :
    ‖(Lp.memLp f).abs.toLp _‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(Lp.memLp f).abs.coeFn_toLp] with x hx
  rw [hx, Pi.abs_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]

/-- Continuity bound for `schrodingerForm`: for `q ∈ L^∞(E)` and `u, v ∈ H^s(E)`,
`|schrodingerForm s Ω q u v| ≤ (1 + (eLpNorm q ⊤ volume).toReal) * ‖u‖ * ‖v‖`. -/
theorem abs_schrodingerForm_le {s : ℝ} (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume)
    (u v : RealFracSobolev E s) :
    |schrodingerForm s Ω q u v| ≤ (1 + (eLpNorm q ⊤ volume).toReal) * ‖u‖ * ‖v‖ := by
  have hdir : |u.fracDirichletForm v| ≤ ‖u‖ * ‖v‖ := by
    have h := abs_fracDirichletForm_le u v
    rw [fracSeminormSq_eq_norm_sq, fracSeminormSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
    exact h.trans (mul_le_mul (norm_weightedFourier_le u) (norm_weightedFourier_le v)
      (norm_nonneg _) (norm_nonneg _))
  have huv_abs : Integrable (fun x : E ↦ |u.toLp x * v.toLp x|) volume :=
    (integrable_lp_mul u.toLp v.toLp).abs
  have hcs_L2 : ∫ x : E, |u.toLp x * v.toLp x| ≤ ‖u.toLp‖ * ‖v.toLp‖ := by
    have heq : (∫ x : E, |u.toLp x * v.toLp x|) =
        ⟪(Lp.memLp u.toLp).abs.toLp _, (Lp.memLp v.toLp).abs.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp u.toLp).abs.coeFn_toLp,
        (Lp.memLp v.toLp).abs.coeFn_toLp] with x hxu hxv
      rw [RCLike.inner_apply, conj_trivial, hxu, hxv, Pi.abs_apply, Pi.abs_apply, mul_comm,
        abs_mul]
    rw [heq, ← norm_abs_toLp_eq u.toLp, ← norm_abs_toLp_eq v.toLp]
    exact real_inner_le_norm _ _
  have hpot : |∫ x in Ω, q x * u.toLp x * v.toLp x| ≤
      (eLpNorm q ⊤ volume).toReal * (‖u‖ * ‖v‖) := by
    calc |∫ x in Ω, q x * u.toLp x * v.toLp x|
        ≤ ∫ x in Ω, |q x * u.toLp x * v.toLp x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Ω, (eLpNorm q ⊤ volume).toReal * |u.toLp x * v.toLp x| := by
          refine integral_mono_ae (integrableOn_pot_mul Ω hq u v).abs
            (huv_abs.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae (ae_abs_le_toReal_eLpNorm_top hq)] with x hqx
          change |q x * u.toLp x * v.toLp x| ≤
            (eLpNorm q ⊤ volume).toReal * |u.toLp x * v.toLp x|
          rw [mul_assoc, abs_mul]
          exact mul_le_mul_of_nonneg_right hqx (abs_nonneg _)
      _ ≤ ∫ x : E, (eLpNorm q ⊤ volume).toReal * |u.toLp x * v.toLp x| :=
          setIntegral_le_integral (huv_abs.const_mul _)
            (.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      _ = (eLpNorm q ⊤ volume).toReal * ∫ x : E, |u.toLp x * v.toLp x| := integral_const_mul _ _
      _ ≤ (eLpNorm q ⊤ volume).toReal * (‖u.toLp‖ * ‖v.toLp‖) :=
          mul_le_mul_of_nonneg_left hcs_L2 ENNReal.toReal_nonneg
      _ ≤ (eLpNorm q ⊤ volume).toReal * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_toLp_le u) (norm_toLp_le v) (norm_nonneg _) (norm_nonneg _))
            ENNReal.toReal_nonneg
  rw [schrodingerForm_def]
  calc |u.fracDirichletForm v + ∫ x in Ω, q x * u.toLp x * v.toLp x|
      ≤ |u.fracDirichletForm v| + |∫ x in Ω, q x * u.toLp x * v.toLp x| := abs_add_le _ _
    _ ≤ ‖u‖ * ‖v‖ + (eLpNorm q ⊤ volume).toReal * (‖u‖ * ‖v‖) := add_le_add hdir hpot
    _ = (1 + (eLpNorm q ⊤ volume).toReal) * ‖u‖ * ‖v‖ := by ring

/-- Lower energy bound under domain-restricted nonnegativity `0 ≤ᵐ[volume.restrict Ω] q`:
`u.fracSeminormSq ≤ schrodingerForm s Ω q u u` for every `u : RealFracSobolev E s`. -/
theorem fracSeminormSq_le_schrodingerForm_self_of_restrict {s : ℝ} {Ω : Set E} {q : E → ℝ}
    (hq_nn : 0 ≤ᵐ[volume.restrict Ω] q) (u : RealFracSobolev E s) :
    u.fracSeminormSq ≤ schrodingerForm s Ω q u u := by
  rw [schrodingerForm_def, ← fracSeminormSq_def]
  suffices hnn : 0 ≤ ∫ x in Ω, q x * u.toLp x * u.toLp x by linarith
  refine integral_nonneg_of_ae (hq_nn.mono fun x hx ↦ ?_)
  change 0 ≤ q x * u.toLp x * u.toLp x
  rw [Pi.zero_apply] at hx
  rw [mul_assoc]
  exact mul_nonneg hx (mul_self_nonneg (u.toLp x))

/-- Lower energy bound under global nonnegativity `0 ≤ᵐ[volume] q`:
`u.fracSeminormSq ≤ schrodingerForm s Ω q u u` for every `u : RealFracSobolev E s`. -/
theorem fracSeminormSq_le_schrodingerForm_self {s : ℝ} (Ω : Set E) {q : E → ℝ}
    (hq_nn : 0 ≤ᵐ[volume] q) (u : RealFracSobolev E s) :
    u.fracSeminormSq ≤ schrodingerForm s Ω q u u :=
  fracSeminormSq_le_schrodingerForm_self_of_restrict (ae_restrict_of_ae hq_nn) u

/-- Nonnegativity of the diagonal `schrodingerForm s Ω q u u` when `0 ≤ᵐ[volume] q`. -/
theorem schrodingerForm_self_nonneg {s : ℝ} (Ω : Set E) {q : E → ℝ}
    (hq_nn : 0 ≤ᵐ[volume] q) (u : RealFracSobolev E s) :
    0 ≤ schrodingerForm s Ω q u u :=
  (fracSeminormSq_nonneg u).trans (fracSeminormSq_le_schrodingerForm_self Ω hq_nn u)

/-- The fractional Schrödinger bilinear form bundled as a continuous bilinear map
`RealFracSobolev E s →L[ℝ] RealFracSobolev E s →L[ℝ] ℝ` for `q ∈ L^∞(E)`. -/
def schrodingerFormCLM (s : ℝ) (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume) :
    RealFracSobolev E s →L[ℝ] RealFracSobolev E s →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ schrodingerForm s Ω q u v
          map_add' := fun v₁ v₂ ↦ schrodingerForm_add_right Ω hq u v₁ v₂
          map_smul' := fun c v ↦ by simp [schrodingerForm_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext v; exact schrodingerForm_add_left Ω hq u₁ u₂ v
      map_smul' := fun c u ↦ by ext v; simp [schrodingerForm_smul_left] }
    (1 + (eLpNorm q ⊤ volume).toReal)
    (fun u v ↦ by
      rw [Real.norm_eq_abs]
      exact abs_schrodingerForm_le Ω hq u v)

@[simp, grind =]
theorem schrodingerFormCLM_apply {s : ℝ} (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume)
    (u v : RealFracSobolev E s) :
    schrodingerFormCLM s Ω hq u v = schrodingerForm s Ω q u v := by
  rfl

/-- Symmetry of `schrodingerFormCLM`. -/
theorem schrodingerFormCLM_symm {s : ℝ} (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume)
    (u v : RealFracSobolev E s) :
    schrodingerFormCLM s Ω hq u v = schrodingerFormCLM s Ω hq v u :=
  schrodingerForm_symm s Ω q u v

/-- Operator-norm bound `‖schrodingerFormCLM s Ω hq‖ ≤ 1 + (eLpNorm q ⊤ volume).toReal`. -/
theorem norm_schrodingerFormCLM_le (s : ℝ) (Ω : Set E) {q : E → ℝ} (hq : MemLp q ⊤ volume) :
    ‖schrodingerFormCLM s Ω hq‖ ≤ 1 + (eLpNorm q ⊤ volume).toReal :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- **Zero-trace coercivity of `schrodingerFormCLM` on `H̃^s(Ω)`**: for `[Nontrivial E]`,
`0 < s < 1`, bounded `Ω ⊆ E`, `q ∈ L^∞(E)`, and `0 ≤ᵐ[volume] q`, the zero-trace restriction
`ContinuousLinearMap.zeroTraceForm (schrodingerFormCLM s Ω hq) (exteriorTraceCLM E s Ω)` is
coercive on `(exteriorTraceCLM E s Ω).ker = tildeSubmodule E s Ω`. -/
theorem isCoercive_zeroTraceForm_schrodingerFormCLM [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q) :
    IsCoercive
      (ContinuousLinearMap.zeroTraceForm (schrodingerFormCLM s Ω hq)
        (exteriorTraceCLM E s Ω)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hs₀ hs₁ hΩ
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun u₀ ↦ ?_⟩
  have hu₀_mem : u₀.val ∈ tildeSubmodule E s Ω :=
    (Submodule.ext_iff.mp (ker_exteriorTraceCLM s Ω) u₀.val).mp u₀.property
  have hP := hC u₀.val hu₀_mem
  have hlo := fracSeminormSq_le_schrodingerForm_self Ω hq_nn u₀.val
  rw [ContinuousLinearMap.zeroTraceForm_apply, schrodingerFormCLM_apply,
    show ‖u₀‖ = ‖u₀.val‖ from rfl, mul_assoc, ← sq]
  exact (inv_mul_le_iff₀ hC_pos).mpr (hP.trans (mul_le_mul_of_nonneg_left hlo hC_pos.le))

end SchrodingerForm

/-! ### Part 2: Weak Exterior Dirichlet Solver and Dirichlet-to-Neumann Map -/

section DirichletAndDNMap

/-- The unique weak solution `v_ψ ∈ H^s(E)` of the fractional Schrödinger exterior Dirichlet
problem `((-Δ)^s + q) v = 0` in `Ω` with exterior datum `ψ ∈ H^s(E)`, defined via
`IsCoercive.harmonicLift`. -/
def schrodingerSol [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ : RealFracSobolev E s) : RealFracSobolev E s :=
  (isCoercive_zeroTraceForm_schrodingerFormCLM hs₀ hs₁ hΩ hq hq_nn).harmonicLift
    (exteriorTraceCLM_surjective s Ω) (exteriorTraceCLM E s Ω ψ)

/-- Definitional expansion of `schrodingerSol`. -/
theorem schrodingerSol_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ : RealFracSobolev E s) :
    schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ =
      (isCoercive_zeroTraceForm_schrodingerFormCLM hs₀ hs₁ hΩ hq hq_nn).harmonicLift
        (exteriorTraceCLM_surjective s Ω) (exteriorTraceCLM E s Ω ψ) := by
  rfl

/-- Exterior trace matching: `schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ - ψ ∈ tildeSubmodule E s Ω`. -/
theorem schrodingerSol_sub_mem_tildeSubmodule [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ : RealFracSobolev E s) :
    schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ - ψ ∈ tildeSubmodule E s Ω := by
  rw [← exteriorTraceCLM_eq_iff, schrodingerSol_def]
  exact IsCoercive.trace_harmonicLift _ (exteriorTraceCLM_surjective s Ω)
    (exteriorTraceCLM E s Ω ψ)

/-- Weak variational equation (`schrodingerFormCLM` form): `schrodingerSol ... ψ` is orthogonal to
every test function `w ∈ tildeSubmodule E s Ω`. -/
theorem schrodingerFormCLM_schrodingerSol_eq_zero [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ : RealFracSobolev E s) {w : RealFracSobolev E s} (hw : w ∈ tildeSubmodule E s Ω) :
    schrodingerFormCLM s Ω hq (schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ) w = 0 := by
  have hker : w ∈ (exteriorTraceCLM E s Ω).ker := by rwa [ker_exteriorTraceCLM]
  rw [schrodingerSol_def]
  exact IsCoercive.apply_harmonicLift_zeroTrace _ (exteriorTraceCLM_surjective s Ω)
    (exteriorTraceCLM E s Ω ψ) ⟨w, hker⟩

/-- Weak variational equation (`schrodingerForm` form): `schrodingerForm s Ω q v_ψ w = 0` for all
`w ∈ tildeSubmodule E s Ω`. -/
theorem schrodingerForm_schrodingerSol_eq_zero [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ : RealFracSobolev E s) {w : RealFracSobolev E s} (hw : w ∈ tildeSubmodule E s Ω) :
    schrodingerForm s Ω q (schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ) w = 0 := by
  rw [← schrodingerFormCLM_apply Ω hq]
  exact schrodingerFormCLM_schrodingerSol_eq_zero hs₀ hs₁ hΩ hq hq_nn ψ hw

/-- **Unique solvability of the weak fractional Schrödinger exterior Dirichlet problem**: for every
exterior datum `ψ : RealFracSobolev E s`, `schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ` is the unique
`v : RealFracSobolev E s` satisfying `v - ψ ∈ tildeSubmodule E s Ω` and
`∀ w ∈ tildeSubmodule E s Ω, schrodingerForm s Ω q v w = 0`. -/
theorem existsUnique_schrodingerSol [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ : RealFracSobolev E s) :
    ∃! v : RealFracSobolev E s, v - ψ ∈ tildeSubmodule E s Ω ∧
      ∀ w ∈ tildeSubmodule E s Ω, schrodingerForm s Ω q v w = 0 := by
  refine ⟨schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ,
    ⟨schrodingerSol_sub_mem_tildeSubmodule hs₀ hs₁ hΩ hq hq_nn ψ,
      fun w hw ↦ schrodingerForm_schrodingerSol_eq_zero hs₀ hs₁ hΩ hq hq_nn ψ hw⟩,
    fun v ⟨hsub, hharm⟩ ↦ ?_⟩
  have hharm' : ∀ v₀ ∈ (exteriorTraceCLM E s Ω).ker,
      schrodingerFormCLM s Ω hq v v₀ = 0 := fun v₀ hv₀ ↦ by
    rw [ker_exteriorTraceCLM] at hv₀
    rw [schrodingerFormCLM_apply]
    exact hharm v₀ hv₀
  rw [schrodingerSol_def]
  exact (IsCoercive.eq_harmonicLift_iff _ (exteriorTraceCLM_surjective s Ω)).mpr
    ⟨exteriorTraceCLM_eq_iff.mpr hsub, ContinuousLinearMap.mem_harmonicSubspace_iff.mpr hharm'⟩

@[simp]
theorem schrodingerSol_zero [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q) :
    schrodingerSol hs₀ hs₁ hΩ hq hq_nn 0 = 0 := by
  rw [schrodingerSol_def, map_zero, map_zero]

/-- Additivity of `schrodingerSol` with respect to the exterior datum `ψ`. -/
theorem schrodingerSol_add [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ₁ ψ₂ : RealFracSobolev E s) :
    schrodingerSol hs₀ hs₁ hΩ hq hq_nn (ψ₁ + ψ₂) =
      schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ₁ + schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ₂ := by
  rw [schrodingerSol_def, schrodingerSol_def, schrodingerSol_def, map_add, map_add]

/-- Scalar-multiplication homogeneity of `schrodingerSol` with respect to the exterior datum `ψ`. -/
theorem schrodingerSol_smul [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (c : ℝ) (ψ : RealFracSobolev E s) :
    schrodingerSol hs₀ hs₁ hΩ hq hq_nn (c • ψ) =
      c • schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ := by
  rw [schrodingerSol_def, schrodingerSol_def, map_smul, map_smul]

/-- The fractional Schrödinger Dirichlet-to-Neumann (DN) continuous linear operator
`Λ^s_q : ExteriorTraceSpace E s Ω →L[ℝ] StrongDual ℝ (ExteriorTraceSpace E s Ω)`. -/
def schrodingerDNMap [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q) :
    ExteriorTraceSpace E s Ω →L[ℝ] StrongDual ℝ (ExteriorTraceSpace E s Ω) :=
  (isCoercive_zeroTraceForm_schrodingerFormCLM hs₀ hs₁ hΩ hq hq_nn).dirichletToNeumann
    (exteriorTraceCLM_surjective s Ω)

/-- Definitional expansion of `schrodingerDNMap`. -/
theorem schrodingerDNMap_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q) :
    schrodingerDNMap hs₀ hs₁ hΩ hq hq_nn =
      (isCoercive_zeroTraceForm_schrodingerFormCLM hs₀ hs₁ hΩ hq hq_nn).dirichletToNeumann
        (exteriorTraceCLM_surjective s Ω) := by
  rfl

/-- Weak variational characterization of `schrodingerDNMap` on exterior traces:
`⟨Λ^s_q [ψ₁], [ψ₂]⟩ = schrodingerForm s Ω q (schrodingerSol ... ψ₁) ψ₂`. -/
theorem schrodingerDNMap_apply_trace [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (ψ₁ ψ₂ : RealFracSobolev E s) :
    schrodingerDNMap hs₀ hs₁ hΩ hq hq_nn
        (exteriorTraceCLM E s Ω ψ₁) (exteriorTraceCLM E s Ω ψ₂) =
      schrodingerForm s Ω q (schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψ₁) ψ₂ := by
  rw [schrodingerDNMap_def, IsCoercive.dirichletToNeumann_apply_trace,
    ← schrodingerSol_def, schrodingerFormCLM_apply]

/-- Symmetry of the fractional Schrödinger DN map `schrodingerDNMap`. -/
theorem schrodingerDNMap_symm [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (φ₁ φ₂ : ExteriorTraceSpace E s Ω) :
    schrodingerDNMap hs₀ hs₁ hΩ hq hq_nn φ₁ φ₂ =
      schrodingerDNMap hs₀ hs₁ hΩ hq hq_nn φ₂ φ₁ := by
  rw [schrodingerDNMap_def]
  exact IsCoercive.dirichletToNeumann_symm _ (exteriorTraceCLM_surjective s Ω)
    (schrodingerFormCLM_symm Ω hq) φ₁ φ₂

/-- Positive semidefiniteness of `schrodingerDNMap`. -/
theorem schrodingerDNMap_self_nonneg [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (φ : ExteriorTraceSpace E s Ω) :
    0 ≤ schrodingerDNMap hs₀ hs₁ hΩ hq hq_nn φ φ := by
  rw [schrodingerDNMap_def]
  exact IsCoercive.dirichletToNeumann_self_nonneg _ (exteriorTraceCLM_surjective s Ω)
    (fun w ↦ by rw [schrodingerFormCLM_apply]; exact schrodingerForm_self_nonneg Ω hq_nn w) φ

end DirichletAndDNMap

/-! ### Part 3: `L²(Ω)` Restriction and Runge Approximation Theorem -/

section RungeApproximation

/-- Contractive `L²` domain-restriction continuous linear map
`Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)`, built on Mathlib's
`MeasureTheory.LpToLpRestrictCLM`. -/
def restrictToDomainLp (Ω : Set E) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 Ω

/-- Definitional formula for `restrictToDomainLp`. -/
theorem restrictToDomainLp_def (Ω : Set E) :
    restrictToDomainLp Ω = LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 Ω := by
  rfl

/-- Almost-everywhere agreement of `restrictToDomainLp Ω f` with `f` on `volume.restrict Ω`. -/
theorem coeFn_restrictToDomainLp (Ω : Set E) (f : Lp ℝ 2 (volume : Measure E)) :
    (restrictToDomainLp Ω f : E → ℝ) =ᵐ[volume.restrict Ω] f :=
  LpToLpRestrictCLM_coeFn ℝ Ω f

/-- Norm non-expansiveness `‖restrictToDomainLp Ω f‖ ≤ ‖f‖`. -/
theorem norm_restrictToDomainLp_le (Ω : Set E) (f : Lp ℝ 2 (volume : Measure E)) :
    ‖restrictToDomainLp Ω f‖ ≤ ‖f‖ :=
  norm_Lp_toLp_restrict_le Ω f

private theorem ofCompactSupport_zero' (s : ℝ) :
    ofCompactSupport (E := E) (s := s) (f := 0) contDiff_const HasCompactSupport.zero = 0 := by
  refine RealFracSobolev.ext (Lp.ext ?_)
  filter_upwards [ofCompactSupport_toLp_ae (s := s) (f := (0 : E → ℝ)) contDiff_const
    HasCompactSupport.zero, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x h1 h2
  rw [toLp_zero, h1, h2]

private theorem ofCompactSupport_add' {s : ℝ} {f g : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcg : HasCompactSupport g) :
    ofCompactSupport (s := s) (hf.add hg) (hcf.add hcg) =
      ofCompactSupport hf hcf + ofCompactSupport hg hcg := by
  refine RealFracSobolev.ext (Lp.ext ?_)
  filter_upwards [ofCompactSupport_toLp_ae (s := s) (hf.add hg) (hcf.add hcg),
    ofCompactSupport_toLp_ae (s := s) hf hcf, ofCompactSupport_toLp_ae (s := s) hg hcg,
    Lp.coeFn_add (ofCompactSupport (s := s) hf hcf).toLp
      (ofCompactSupport (s := s) hg hcg).toLp] with x h1 h2 h3 h4
  rw [toLp_add, h1, h4, Pi.add_apply, h2, h3]

private theorem ofCompactSupport_smul' {s : ℝ} (c : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    ofCompactSupport (s := s) (f := c • f) (hf.const_smul c)
        (HasCompactSupport.smul_left hcf) =
      c • ofCompactSupport hf hcf := by
  refine RealFracSobolev.ext (Lp.ext ?_)
  filter_upwards [ofCompactSupport_toLp_ae (s := s) (f := c • f) (hf.const_smul c)
      (HasCompactSupport.smul_left hcf),
    ofCompactSupport_toLp_ae (s := s) hf hcf,
    Lp.coeFn_smul c (ofCompactSupport (s := s) hf hcf).toLp] with x h1 h2 h3
  rw [toLp_smul, h1, h3, Pi.smul_apply, Pi.smul_apply, h2]

/-- The Runge approximation set in `Lp ℝ 2 (volume.restrict Ω)` consisting of domain restrictions
`v_ψ|_Ω` of weak solutions to `((-Δ)^s + q) v_ψ = 0` in `Ω` with smooth compactly supported
exterior data `ψ ∈ C_c^∞(W)`. -/
def schrodingerRungeSet [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (W : Set E) : Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {g | ∃ (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ),
    tsupport ψ ⊆ W ∧
      g = restrictToDomainLp Ω
        (schrodingerSol hs₀ hs₁ hΩ hq hq_nn (ofCompactSupport hψ hψc)).toLp}

/-- Definitional formula for `schrodingerRungeSet`. -/
theorem schrodingerRungeSet_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (W : Set E) :
    schrodingerRungeSet hs₀ hs₁ hΩ hq hq_nn W =
      {g | ∃ (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ),
        tsupport ψ ⊆ W ∧
          g = restrictToDomainLp Ω
            (schrodingerSol hs₀ hs₁ hΩ hq hq_nn (ofCompactSupport hψ hψc)).toLp} := by
  rfl

@[grind =]
theorem mem_schrodingerRungeSet_iff [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    {W : Set E} {g : Lp ℝ 2 (volume.restrict Ω)} :
    g ∈ schrodingerRungeSet hs₀ hs₁ hΩ hq hq_nn W ↔
      ∃ (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ),
        tsupport ψ ⊆ W ∧
          g = restrictToDomainLp Ω
            (schrodingerSol hs₀ hs₁ hΩ hq hq_nn (ofCompactSupport hψ hψc)).toLp := by
  rfl

/-- The linear subspace of `Lp ℝ 2 (volume.restrict Ω)` with carrier `schrodingerRungeSet`. -/
def schrodingerRungeSubmodule [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (W : Set E) : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) where
  carrier := schrodingerRungeSet hs₀ hs₁ hΩ hq hq_nn W
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by
    rw [ofCompactSupport_zero', schrodingerSol_zero, toLp_zero, map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨ψ₁, hψ₁, hc₁, hs₁', rfl⟩ ⟨ψ₂, hψ₂, hc₂, hs₂', rfl⟩
    refine ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, hc₁.add hc₂,
      (tsupport_add (f := ψ₁) (g := ψ₂)).trans (union_subset hs₁' hs₂'), ?_⟩
    rw [ofCompactSupport_add', schrodingerSol_add, toLp_add, map_add]
  smul_mem' c := by
    rintro _ ⟨ψ, hψ, hc, hs', rfl⟩
    refine ⟨c • ψ, hψ.const_smul c, HasCompactSupport.smul_left hc,
      (tsupport_smul_subset_right (fun _ : E ↦ c) ψ).trans hs', ?_⟩
    rw [ofCompactSupport_smul', schrodingerSol_smul, toLp_smul, map_smul]

@[simp]
theorem coe_schrodingerRungeSubmodule [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q)
    (W : Set E) :
    (schrodingerRungeSubmodule hs₀ hs₁ hΩ hq hq_nn W : Set (Lp ℝ 2 (volume.restrict Ω))) =
      schrodingerRungeSet hs₀ hs₁ hΩ hq hq_nn W := by
  rfl

private theorem inner_restrictToDomainLp_eq {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪F, restrictToDomainLp Ω f⟫_ℝ = ∫ x in Ω, F x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictToDomainLp Ω f] with x hx
  change inner ℝ (F x) (restrictToDomainLp Ω f x) = F x * f x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem integrableOn_lp_restrict_mul {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (f : Lp ℝ 2 (volume : Measure E)) :
    IntegrableOn (fun x : E ↦ F x * f x) Ω volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) F (restrictToDomainLp Ω f)).congr ?_
  filter_upwards [coeFn_restrictToDomainLp Ω f] with x hx
  change inner ℝ (F x) (restrictToDomainLp Ω f x) = F x * f x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private def dualPairingFunctional (s : ℝ) (Ω : Set E) (F : Lp ℝ 2 (volume.restrict Ω)) :
    (exteriorTraceCLM E s Ω).ker →L[ℝ] ℝ :=
  (innerSL ℝ F).comp
    ((restrictToDomainLp Ω).comp
      ((toLpCLM (E := E) (s := s)).comp (exteriorTraceCLM E s Ω).ker.subtypeL))

private theorem dualPairingFunctional_apply {s : ℝ} {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (w : (exteriorTraceCLM E s Ω).ker) :
    dualPairingFunctional s Ω F w = ∫ x in Ω, F x * w.val.toLp x := by
  simp only [dualPairingFunctional, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    toLpCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  exact inner_restrictToDomainLp_eq F w.val.toLp

private theorem locallyIntegrableOn_of_lp_restrict {Ω : Set E} (hΩ_open : IsOpen Ω)
    (F : Lp ℝ 2 (volume.restrict Ω)) :
    LocallyIntegrableOn F Ω volume := by
  rw [locallyIntegrableOn_iff hΩ_open.isLocallyClosed]
  intro K hKΩ hK
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hK_lt : (volume.restrict Ω) K < ⊤ := by
    rw [Measure.restrict_apply hK_meas]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top
  have hint_sub : Integrable F ((volume.restrict Ω).restrict K) :=
    integrableOn_Lp_of_measure_ne_top F one_le_two hK_lt.ne
  rwa [Measure.restrict_restrict_of_subset hKΩ] at hint_sub

/-- **`L²(Ω)` Runge approximation theorem for the fractional Schrödinger equation**:
for `[Nontrivial E]`, `0 < s < 1`, an open bounded domain `Ω ⊆ E`, a nonempty open exterior set
`W ⊆ (closure Ω)ᶜ`, and a potential `q ∈ L^∞(E)` with `0 ≤ᵐ[volume] q`, the Runge set
`schrodingerRungeSet hs₀ hs₁ hΩ hq hq_nn W` is dense in `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem dense_schrodingerRungeSet [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {W : Set E} (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q) :
    Dense (schrodingerRungeSet hs₀ hs₁ hΩ hq hq_nn W) := by
  set M := schrodingerRungeSubmodule hs₀ hs₁ hΩ hq hq_nn W
  rw [← coe_schrodingerRungeSubmodule, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF_orth
  have hΩW_disj : Disjoint Ω W :=
    Set.disjoint_left.mpr fun x hxΩ hxW ↦ hW_ext hxW (subset_closure hxΩ)
  have hcoer := isCoercive_zeroTraceForm_schrodingerFormCLM hs₀ hs₁ hΩ hq hq_nn
  let ℓ : (exteriorTraceCLM E s Ω).ker →L[ℝ] ℝ := dualPairingFunctional s Ω F
  let Φ₀ : (exteriorTraceCLM E s Ω).ker := hcoer.solutionOfFunctional ℓ
  have hΦ_tilde : Φ₀.val ∈ tildeSubmodule E s Ω :=
    (Submodule.ext_iff.mp (ker_exteriorTraceCLM s Ω) Φ₀.val).mp Φ₀.property
  have hΦ_eq : ∀ w : RealFracSobolev E s, w ∈ tildeSubmodule E s Ω →
      schrodingerForm s Ω q Φ₀.val w = ∫ x in Ω, F x * w.toLp x := fun w hw ↦ by
    have hw_ker : w ∈ (exteriorTraceCLM E s Ω).ker := by rwa [ker_exteriorTraceCLM]
    have h1 := hcoer.apply_solutionOfFunctional_eq ℓ ⟨w, hw_ker⟩
    rw [ContinuousLinearMap.zeroTraceForm_apply, schrodingerFormCLM_apply,
      dualPairingFunctional_apply] at h1
    exact h1
  have hΦ_W : ∀ᵐ x ∂volume, x ∈ W → Φ₀.val.toLp x = 0 := by
    have hzero_out := mem_zeroOutsideSubmodule_iff.mp
      (tildeSubmodule_le_zeroOutsideSubmodule s Ω hΦ_tilde)
    exact hzero_out.mono fun x hx hxW ↦ hx (Set.disjoint_right.mp hΩW_disj hxW)
  have hΦ_ucp : ∀ (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ),
      tsupport ψ ⊆ W → Φ₀.val.fracDirichletForm (ofCompactSupport hψ hψc) = 0 := by
    intro ψ hψ hψc hsupp
    let ψS : RealFracSobolev E s := ofCompactSupport hψ hψc
    let vψ : RealFracSobolev E s := schrodingerSol hs₀ hs₁ hΩ hq hq_nn ψS
    have hψ_Ω : ∀ x ∈ Ω, ψ x = 0 := fun x hxΩ ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦
        Set.disjoint_left.mp hΩW_disj hxΩ (hsupp hmem)
    have hψS_Ω : ∀ᵐ x ∂(volume.restrict Ω), ψS.toLp x = 0 := by
      filter_upwards [ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) hψ hψc),
        ae_restrict_mem hΩ_open.measurableSet] with x hx hxΩ
      rw [hx, hψ_Ω x hxΩ]
    have hFv_zero : ∫ x in Ω, F x * vψ.toLp x = 0 := by
      have hg_mem : restrictToDomainLp Ω vψ.toLp ∈ M := ⟨ψ, hψ, hψc, hsupp, rfl⟩
      have horth := (Submodule.mem_orthogonal M F).mp hF_orth _ hg_mem
      rwa [real_inner_comm, inner_restrictToDomainLp_eq] at horth
    have hFψ_zero : ∫ x in Ω, F x * ψS.toLp x = 0 :=
      integral_eq_zero_of_ae (hψS_Ω.mono fun x hx ↦ by simp only [Pi.zero_apply, hx, mul_zero])
    have hqΦψ_zero : ∫ x in Ω, q x * Φ₀.val.toLp x * ψS.toLp x = 0 :=
      integral_eq_zero_of_ae (hψS_Ω.mono fun x hx ↦ by simp only [Pi.zero_apply, hx, mul_zero])
    have hsub_tilde : vψ - ψS ∈ tildeSubmodule E s Ω :=
      schrodingerSol_sub_mem_tildeSubmodule hs₀ hs₁ hΩ hq hq_nn ψS
    have hdual := hΦ_eq (vψ - ψS) hsub_tilde
    have hF_sub : ∫ x in Ω, F x * (vψ - ψS).toLp x = 0 := by
      have hcongr : (∫ x in Ω, F x * (vψ - ψS).toLp x) =
          (∫ x in Ω, F x * vψ.toLp x) - ∫ x in Ω, F x * ψS.toLp x := by
        rw [← integral_sub (integrableOn_lp_restrict_mul F vψ.toLp)
          (integrableOn_lp_restrict_mul F ψS.toLp)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub vψ.toLp ψS.toLp)] with x hx
        change F x * (vψ - ψS).toLp x = F x * vψ.toLp x - F x * ψS.toLp x
        rw [toLp_sub, hx, Pi.sub_apply, mul_sub]
      rw [hcongr, hFv_zero, hFψ_zero, sub_zero]
    have hBvΦ : schrodingerForm s Ω q Φ₀.val vψ = 0 := by
      rw [schrodingerForm_symm]
      exact schrodingerForm_schrodingerSol_eq_zero hs₀ hs₁ hΩ hq hq_nn ψS hΦ_tilde
    have hB_sub : schrodingerForm s Ω q Φ₀.val (vψ - ψS) =
        -schrodingerForm s Ω q Φ₀.val ψS := by
      have hexp : vψ - ψS = vψ + (-1 : ℝ) • ψS := by rw [neg_one_smul, sub_eq_add_neg]
      rw [hexp, schrodingerForm_add_right Ω hq, schrodingerForm_smul_right, hBvΦ]
      ring
    have hBψ : schrodingerForm s Ω q Φ₀.val ψS = Φ₀.val.fracDirichletForm ψS := by
      rw [schrodingerForm_def, hqΦψ_zero, add_zero]
    linarith [hdual, hF_sub, hB_sub, hBψ]
  have hΦ_zero : Φ₀.val = 0 := eq_zero_of_ucp hs₀ hs₁ hW_open hW_ne hΦ_W hΦ_ucp
  have hF_test : ∀ (χ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ Ω → ∫ x : E, χ x • F x = 0 := by
    intro χ hχ hχc hsupp
    let χS : RealFracSobolev E s := ofCompactSupport hχ hχc
    have hχ_tilde : χS ∈ tildeSubmodule E s Ω :=
      ofCompactSupport_mem_tildeSubmodule hχ hχc hsupp
    have h1 := hΦ_eq χS hχ_tilde
    rw [hΦ_zero, schrodingerForm_zero_left] at h1
    have h2 : (∫ x in Ω, F x * χS.toLp x) = ∫ x in Ω, χ x * F x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) hχ hχc)] with x hx
      rw [hx, mul_comm]
    have h3 : (∫ x : E, χ x • F x) = ∫ x in Ω, χ x * F x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (hsupp hmem)
        simp [h0]]
      rfl
    linarith
  have hF_ae_Ω : ∀ᵐ x ∂volume, x ∈ Ω → F x = 0 :=
    hΩ_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_lp_restrict hΩ_open F) hF_test
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' hΩ_open.measurableSet).mpr hF_ae_Ω,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx1 hx2
  rw [hx1, hx2, Pi.zero_apply]

end RungeApproximation

/-! ### Part 4: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private theorem nontrivial_lp_restrict_ball (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Nontrivial (Lp ℝ 2 (volume.restrict (ball x₀ r))) := by
  have hmeas_lt : (volume.restrict (ball x₀ r)) univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  refine nontrivial_of_ne (indicatorConstLp 2 MeasurableSet.univ hmeas_lt.ne (1 : ℝ)) 0
    fun hzero ↦ ?_
  have hnorm : ‖indicatorConstLp 2 MeasurableSet.univ hmeas_lt.ne (1 : ℝ)‖ =
      ‖(0 : Lp ℝ 2 (volume.restrict (ball x₀ r)))‖ := by rw [hzero]
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, Lp.norm_zero,
    Real.rpow_eq_zero measureReal_nonneg (by norm_num), measureReal_eq_zero_iff,
    Measure.restrict_apply_univ] at hnorm
  exact (measure_ball_pos volume x₀ hr).ne' hnorm

/-- Active `[Nontrivial E]` witness for `dense_schrodingerRungeSet`: on any nontrivial
finite-dimensional real inner product space `E` and for any `0 < s < 1`, there exist disjoint
nonempty open bounded balls `Ω, W ⊆ E` with `W ⊆ (closure Ω)ᶜ` such that the zero-potential
Runge set `schrodingerRungeSet hs₀ hs₁ hΩ MemLp.zero ... W` is dense in
`Lp ℝ 2 (volume.restrict Ω)` and `Lp ℝ 2 (volume.restrict Ω)` is nontrivial. -/
theorem exists_dense_schrodingerRungeSet_balls [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ (Ω W : Set E) (hΩ : Bornology.IsBounded Ω),
      IsOpen Ω ∧ Ω.Nonempty ∧ IsOpen W ∧ W.Nonempty ∧ W ⊆ (closure Ω)ᶜ ∧
      Nontrivial (Lp ℝ 2 (volume.restrict Ω)) ∧
      Dense (schrodingerRungeSet hs₀ hs₁ hΩ (q := 0) MemLp.zero
        (Filter.Eventually.of_forall fun _ ↦ le_rfl) W) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e : E := ‖v₀‖⁻¹ • v₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  set Ω : Set E := ball (0 : E) 1
  set c : E := (3 : ℝ) • e
  set W : Set E := ball c 1
  have hW_ext : W ⊆ (closure Ω)ᶜ := by
    intro x hxW hxcl
    have hx1 : ‖x‖ ≤ 1 := by
      simpa [Ω, mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall hxcl
    have hx2 : ‖x - c‖ < 1 := by simpa [W, mem_ball, dist_eq_norm] using hxW
    have htri : ‖c‖ ≤ ‖c - x‖ + ‖x‖ := norm_le_norm_sub_add c x
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), he, mul_one,
      norm_sub_rev] at htri
    linarith
  exact ⟨Ω, W, isBounded_ball, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩,
    isOpen_ball, ⟨c, mem_ball_self zero_lt_one⟩, hW_ext,
    nontrivial_lp_restrict_ball (0 : E) zero_lt_one,
    dense_schrodingerRungeSet hs₀ hs₁ isOpen_ball isBounded_ball isOpen_ball
      ⟨c, mem_ball_self zero_lt_one⟩ hW_ext MemLp.zero
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)⟩

/-- When the exterior source region `W` is empty, `schrodingerRungeSet` collapses to `{0}`. -/
@[simp]
theorem schrodingerRungeSet_empty [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q) :
    schrodingerRungeSet hs₀ hs₁ hΩ hq hq_nn ∅ = {0} := by
  ext g
  simp only [mem_schrodingerRungeSet_iff, subset_empty_iff, tsupport_eq_empty_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨ψ, hψ, hψc, rfl, rfl⟩
    have hz : ofCompactSupport (s := s) hψ hψc = 0 := ofCompactSupport_zero' s
    rw [hz, schrodingerSol_zero, toLp_zero, map_zero]
  · rintro rfl
    exact ⟨0, contDiff_const, HasCompactSupport.zero, rfl, by
      rw [ofCompactSupport_zero', schrodingerSol_zero, toLp_zero, map_zero]⟩

/-- Hypothesis-sharpness witness (`W.Nonempty` is essential): on `Ω = ball 0 1`, the empty
exterior set `W = ∅` satisfies `IsOpen ∅` and `∅ ⊆ (closure Ω)ᶜ`, yet
`schrodingerRungeSet hs₀ hs₁ isBounded_ball hq hq_nn ∅` is **not** dense in
`Lp ℝ 2 (volume.restrict (ball 0 1))`. -/
theorem not_dense_schrodingerRungeSet_empty [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1)
    {q : E → ℝ} (hq : MemLp q ⊤ volume) (hq_nn : 0 ≤ᵐ[volume] q) :
    ¬ Dense (schrodingerRungeSet hs₀ hs₁ (isBounded_ball (x := (0 : E)) (r := 1)) hq hq_nn ∅) := by
  rw [schrodingerRungeSet_empty]
  intro hdense
  have hcl : closure ({0} : Set (Lp ℝ 2 (volume.restrict (ball (0 : E) 1)))) = univ :=
    hdense.closure_eq
  rw [closure_singleton] at hcl
  have hnt : Nontrivial (Lp ℝ 2 (volume.restrict (ball (0 : E) 1))) :=
    nontrivial_lp_restrict_ball (0 : E) zero_lt_one
  obtain ⟨g, hg⟩ := exists_ne (0 : Lp ℝ 2 (volume.restrict (ball (0 : E) 1)))
  have hg_mem : g ∈ ({0} : Set (Lp ℝ 2 (volume.restrict (ball (0 : E) 1)))) := by
    rw [hcl]
    exact mem_univ g
  exact hg (mem_singleton_iff.mp hg_mem)

end Witnesses

end PaperLib.FractionalSobolev
