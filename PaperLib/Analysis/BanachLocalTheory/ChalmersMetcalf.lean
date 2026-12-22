module

public import PaperLib.Analysis.BanachLocalTheory.MaximalProjection
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Chalmers–Metcalf Trace Duality and $\ell_\infty$-Isometric Projection Formulas

This module develops the Chalmers–Metcalf duality characterization of relative projection constants
in $\ell_\infty$ spaces, exact formulas identifying the absolute projection constant
$\lambda_{\mathbb{K}}(E)$ with the relative projection constant of any isometric copy of $E$ inside
$\ell_\infty(I, \mathbb{K})$ (using metric $1$-injectivity of $\ell_\infty$ from
`PaperLib.Analysis.BanachLocalTheory.MaximalProjection`), an explicit countable dual-unit-ball
isometric embedding of finite-dimensional normed spaces into $\ell_\infty(\mathbb{N}, \mathbb{K})$,
quotient trace invariance for operators annihilating a subspace, and exact planar and
three-dimensional hexagonal witnesses under standard Lean axioms.

## Main declarations

- `LinearMap.trace_liftQ_eq_trace`, `LinearMap.trace_mapQ_eq_trace_of_le_ker`: trace invariance
  $\mathrm{Tr}_{X / V}(\widetilde{E}) = \mathrm{Tr}_X(E)$ for any linear endomorphism $E$ of a
  finite-dimensional vector space $X$ vanishing on a subspace $V \subseteq \ker E$.
- `NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top`,
  `NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_top`: for every isometric
  embedding `j` of `E` into `PiLp ∞ (fun _ : ι ↦ 𝕜)` or `lp (fun _ : ι ↦ 𝕜) ∞`, the absolute
  projection constant `NormedSpace.projectionConstant 𝕜 E` equals the relative projection constant
  of `LinearMap.range j.toLinearMap`.
- `NormedSpace.exists_linearIsometry_lp_nat_top`, `NormedSpace.toLpNatTopLinearIsometry`,
  `NormedSpace.projectionConstant_eq_relativeProjectionConstant_toLpNatTop`: countable norming
  sequences in the dual unit ball of any finite-dimensional `𝕜`-normed space `E` and the induced
  isometric embedding `E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞`.
- `Submodule.norm_trace_le_relativeProjectionConstant_piLp_top`,
  `Submodule.re_trace_le_relativeProjectionConstant_piLp_top`,
  `Submodule.exists_chalmersMetcalf_piLp_top`: the Chalmers–Metcalf trace duality theorem on
  `PiLp ∞ (fun _ : ι ↦ 𝕜)` characterizing `X.relativeProjectionConstant` as the maximum of
  `LinearMap.trace 𝕜 X (E.restrict hE)` over `X`-invariant operators `E` with unit column-norm sum
  `∑ i, ‖E (e_i)‖ = 1`.
- `Submodule.norm_trace_le_relativeProjectionConstant_lp_top_of_finset`,
  `Submodule.re_trace_le_relativeProjectionConstant_lp_top_of_finset`: finite-rank nuclear series
  trace upper bound for `X`-invariant operators on `lp (fun _ : ι ↦ 𝕜) ∞`.
- `NormedSpace.relativeProjectionConstant_span_diag_piLp_top_fin_two`,
  `NormedSpace.relativeProjectionConstant_zeroSumHyperplane_piLp_top_fin_three`,
  `NormedSpace.projectionConstant_zeroSumHyperplane_piLp_top_fin_three`: exact concrete evaluations
  giving `1` on the diagonal line in `ℓ_∞^2(ℝ)` and `4 / 3` on the zero-sum hexagonal plane in
  `ℓ_∞^3(ℝ)`.

## References

* Tomasz Kobos, *Spaces with the maximal projection constant revisited*, arXiv:2505.24526 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Module Set
open scoped ENNReal NNReal

universe u v

/-! ### Quotient trace invariance and rank-one trace helper -/

namespace LinearMap

/-- Trace of a rank-one endomorphism `x ↦ f x • v` on a finite-dimensional vector space equals
`f v`. -/
private theorem trace_smulRight_comp {𝕜 M : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [FiniteDimensional 𝕜 M] (f : M →ₗ[𝕜] 𝕜) (v : M) :
    LinearMap.trace 𝕜 M ((LinearMap.id.smulRight v).comp f) = f v := by
  rw [LinearMap.trace_comp_comm']
  have hcomp : f.comp (LinearMap.id.smulRight v) = f v • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [hcomp, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- **Quotient trace invariance via `Submodule.liftQ`.** For a finite-dimensional `𝕜`-vector space
`X`, a subspace `V ⊆ X`, and a linear endomorphism `E : X →ₗ[𝕜] X` vanishing on `V`
(`V ≤ LinearMap.ker E`), the induced quotient endomorphism `V.mkQ.comp (V.liftQ E hE)` on `X ⧸ V`
has the same trace as `E` on `X`. -/
theorem trace_liftQ_eq_trace {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [FiniteDimensional 𝕜 X] (V : Submodule 𝕜 X) (E : X →ₗ[𝕜] X) (hE : V ≤ LinearMap.ker E) :
    LinearMap.trace 𝕜 (X ⧸ V) (V.mkQ.comp (V.liftQ E hE)) = LinearMap.trace 𝕜 X E := by
  rw [LinearMap.trace_comp_comm', Submodule.liftQ_mkQ]

/-- **Quotient trace invariance via `Submodule.mapQ`.** When `V ≤ LinearMap.ker E`, the quotient
endomorphism `V.mapQ V E hV` on `X ⧸ V` has the same trace as `E` on `X`. -/
theorem trace_mapQ_eq_trace_of_le_ker {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [FiniteDimensional 𝕜 X] (V : Submodule 𝕜 X) (E : X →ₗ[𝕜] X) (hE : V ≤ LinearMap.ker E)
    (hV : V ≤ V.comap E) :
    LinearMap.trace 𝕜 (X ⧸ V) (V.mapQ V E hV) = LinearMap.trace 𝕜 X E := by
  have heq : V.mapQ V E hV = V.mkQ.comp (V.liftQ E hE) := by
    ext
    rfl
  rw [heq, trace_liftQ_eq_trace V E hE]

end LinearMap

/-! ### Isometric `ℓ_∞` projection constant formulas and countable dual embedding -/

section LpTopInjectivity

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **Isometric `PiLp ∞` formula for the absolute projection constant.** If a normed `𝕜`-space `E`
embeds linearly and isometrically into a finite `ℓ_∞` space `PiLp ∞ (fun _ : ι ↦ 𝕜)`, then the
absolute projection constant of `E` equals the relative projection constant of `j(E)` inside
`PiLp ∞ (fun _ : ι ↦ 𝕜)`. -/
theorem NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top {ι : Type v}
    {E : Type (max u v)} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
    (j : E →ₗᵢ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)) :
    NormedSpace.projectionConstant 𝕜 E =
      (LinearMap.range j.toLinearMap).relativeProjectionConstant := by
  refine le_antisymm ?_ (NormedSpace.relativeProjectionConstant_range_le_projectionConstant j)
  rw [NormedSpace.projectionConstant_le_iff]
  intro Z _ _ k
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  let ej : E ≃ₗᵢ[𝕜] LinearMap.range j.toLinearMap := j.equivRange
  let ek : E ≃ₗᵢ[𝕜] LinearMap.range k.toLinearMap := k.equivRange
  let T₀ : LinearMap.range k.toLinearMap →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜) :=
    (j.comp ek.symm.toLinearIsometry).toContinuousLinearMap
  obtain ⟨T', hT', hT'norm⟩ := (LinearMap.range k.toLinearMap).exists_extension_piLp_top T₀
  let Q : Z →L[𝕜] LinearMap.range k.toLinearMap :=
    (ek.toLinearIsometry.comp ej.symm.toLinearIsometry).toContinuousLinearMap.comp (P.comp T')
  have hQ : ∀ y : LinearMap.range k.toLinearMap, Q y = y := by
    intro y
    change ek (ej.symm (P (T' y))) = y
    rw [hT' y]
    have hPy : P (j (ek.symm y)) = ej (ek.symm y) := hP (ej (ek.symm y))
    change ek (ej.symm (P (j (ek.symm y)))) = y
    rw [hPy, ej.symm_apply_apply, ek.apply_symm_apply]
  refine (Submodule.relativeProjectionConstant_le_of_retraction Q hQ).trans ?_
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hT'_le_one : ‖T'‖ ≤ 1 := by
    rw [hT'norm]
    exact (j.comp ek.symm.toLinearIsometry).norm_toContinuousLinearMap_le
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun z ↦ ?_
  calc ‖Q z‖ = ‖(ek.toLinearIsometry.comp ej.symm.toLinearIsometry) (P (T' z))‖ := rfl
    _ = ‖P (T' z)‖ := (ek.toLinearIsometry.comp ej.symm.toLinearIsometry).norm_map _
    _ ≤ ‖P‖ * ‖T' z‖ := P.le_opNorm _
    _ ≤ ‖P‖ * (‖T'‖ * ‖z‖) := by gcongr; exact T'.le_opNorm z
    _ ≤ ‖P‖ * (1 * ‖z‖) := by gcongr
    _ = ‖P‖ * ‖z‖ := by rw [one_mul]

/-- **Isometric `lp ∞` formula for the absolute projection constant.** If a normed `𝕜`-space `E`
embeds linearly and isometrically into `lp (fun _ : ι ↦ 𝕜) ∞`, then the absolute projection
constant of `E` equals the relative projection constant of `j(E)` inside `lp (fun _ : ι ↦ 𝕜) ∞`. -/
theorem NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_top {ι : Type v}
    {E : Type (max u v)} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (j : E →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) ∞) :
    NormedSpace.projectionConstant 𝕜 E =
      (LinearMap.range j.toLinearMap).relativeProjectionConstant := by
  refine le_antisymm ?_ (NormedSpace.relativeProjectionConstant_range_le_projectionConstant j)
  rw [NormedSpace.projectionConstant_le_iff]
  intro Z _ _ k
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  let ej : E ≃ₗᵢ[𝕜] LinearMap.range j.toLinearMap := j.equivRange
  let ek : E ≃ₗᵢ[𝕜] LinearMap.range k.toLinearMap := k.equivRange
  let T₀ : LinearMap.range k.toLinearMap →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞ :=
    (j.comp ek.symm.toLinearIsometry).toContinuousLinearMap
  obtain ⟨T', hT', hT'norm⟩ := (LinearMap.range k.toLinearMap).exists_extension_lp_top T₀
  let Q : Z →L[𝕜] LinearMap.range k.toLinearMap :=
    (ek.toLinearIsometry.comp ej.symm.toLinearIsometry).toContinuousLinearMap.comp (P.comp T')
  have hQ : ∀ y : LinearMap.range k.toLinearMap, Q y = y := by
    intro y
    change ek (ej.symm (P (T' y))) = y
    rw [hT' y]
    have hPy : P (j (ek.symm y)) = ej (ek.symm y) := hP (ej (ek.symm y))
    change ek (ej.symm (P (j (ek.symm y)))) = y
    rw [hPy, ej.symm_apply_apply, ek.apply_symm_apply]
  refine (Submodule.relativeProjectionConstant_le_of_retraction Q hQ).trans ?_
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hT'_le_one : ‖T'‖ ≤ 1 := by
    rw [hT'norm]
    exact (j.comp ek.symm.toLinearIsometry).norm_toContinuousLinearMap_le
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun z ↦ ?_
  calc ‖Q z‖ = ‖(ek.toLinearIsometry.comp ej.symm.toLinearIsometry) (P (T' z))‖ := rfl
    _ = ‖P (T' z)‖ := (ek.toLinearIsometry.comp ej.symm.toLinearIsometry).norm_map _
    _ ≤ ‖P‖ * ‖T' z‖ := P.le_opNorm _
    _ ≤ ‖P‖ * (‖T'‖ * ‖z‖) := by gcongr; exact T'.le_opNorm z
    _ ≤ ‖P‖ * (1 * ‖z‖) := by gcongr
    _ = ‖P‖ * ‖z‖ := by rw [one_mul]

/-- **Countable dual norming sequence on finite-dimensional normed spaces.** Every
finite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}` admits a sequence `f : ℕ → StrongDual 𝕜 E` in
the closed unit ball of `StrongDual 𝕜 E` such that `‖x‖ = ⨆ k : ℕ, ‖f k x‖` for every `x : E`. -/
theorem NormedSpace.exists_linearIsometry_lp_nat_top (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ∃ f : ℕ → StrongDual 𝕜 E, (∀ k, ‖f k‖ ≤ 1) ∧ ∀ x : E, ‖x‖ = ⨆ k : ℕ, ‖f k x‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  · have : FiniteDimensional 𝕜 (StrongDual 𝕜 E) :=
      (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := 𝕜)).finiteDimensional
    have : SecondCountableTopology (StrongDual 𝕜 E) :=
      (Module.finBasis 𝕜 (StrongDual 𝕜 E)).equivFunL.toHomeomorph.secondCountableTopology
    let B₁ : Set (StrongDual 𝕜 E) := Metric.closedBall 0 1
    have : Nonempty B₁ := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    let g : ℕ → B₁ := TopologicalSpace.denseSeq B₁
    have hg : DenseRange g := TopologicalSpace.denseRange_denseSeq B₁
    let f : ℕ → StrongDual 𝕜 E := fun k ↦ (g k).val
    have hf_le : ∀ k, ‖f k‖ ≤ 1 := fun k ↦ mem_closedBall_zero_iff.1 (g k).property
    have hfx_le : ∀ (k : ℕ) (x : E), ‖f k x‖ ≤ ‖x‖ := fun k x ↦ by
      calc ‖f k x‖ ≤ ‖f k‖ * ‖x‖ := (f k).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hf_le k) (norm_nonneg x)
        _ = ‖x‖ := one_mul ‖x‖
    refine ⟨f, hf_le, fun x ↦ ?_⟩
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖f k x‖) := by
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hfx_le k x
    refine le_antisymm ?_ (ciSup_le fun k ↦ hfx_le k x)
    by_cases hx : x = 0
    · subst hx
      exact (norm_zero.trans_le (norm_nonneg (f 0 0))).trans (le_ciSup hbdd 0)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨φ, hφ_norm, hφx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.2 hx)
      have hφ_mem : φ ∈ B₁ := mem_closedBall_zero_iff.2 hφ_norm.le
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hg ⟨φ, hφ_mem⟩ (ε / ‖x‖) (div_pos hε hx_pos)
      have hk_norm : ‖φ - f k‖ ≤ ε / ‖x‖ := by
        have hdist : dist φ (f k) < ε / ‖x‖ := hk
        rw [dist_eq_norm] at hdist
        exact hdist.le
      have hdiff : ‖x‖ - ‖f k x‖ ≤ ε := by
        have hφx_norm : ‖φ x‖ = ‖x‖ := by rw [hφx, RCLike.norm_ofReal, abs_of_nonneg hx_pos.le]
        calc ‖x‖ - ‖f k x‖ = ‖φ x‖ - ‖f k x‖ := by rw [hφx_norm]
          _ ≤ ‖φ x - f k x‖ := norm_sub_norm_le _ _
          _ = ‖(φ - f k) x‖ := rfl
          _ ≤ ‖φ - f k‖ * ‖x‖ := (φ - f k).le_opNorm x
          _ ≤ (ε / ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hk_norm (norm_nonneg x)
          _ = ε := div_mul_cancel₀ ε hx_pos.ne'
      linarith [le_ciSup hbdd k]

end LpTopInjectivity

section ToLpNatTop

/-- **Canonical linear isometric embedding of a finite-dimensional normed space into
`ℓ_∞(ℕ, 𝕜)`.** Constructed from a dense sequence in the closed unit ball of `StrongDual 𝕜 E`. -/
noncomputable def NormedSpace.toLpNatTopLinearIsometry (𝕜 : Type u) [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  let spec := NormedSpace.exists_linearIsometry_lp_nat_top (𝕜 := 𝕜) E
  let f : ℕ → StrongDual 𝕜 E := spec.choose
  have hf_le : ∀ k, ‖f k‖ ≤ 1 := spec.choose_spec.1
  have hf_norm : ∀ x : E, ‖x‖ = ⨆ k : ℕ, ‖f k x‖ := spec.choose_spec.2
  have hmem : ∀ x : E, Memℓp (fun k : ℕ ↦ f k x) ∞ := fun x ↦
    memℓp_infty ⟨‖x‖, by
      rintro _ ⟨k, rfl⟩
      calc ‖f k x‖ ≤ ‖f k‖ * ‖x‖ := (f k).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hf_le k) (norm_nonneg x)
        _ = ‖x‖ := one_mul ‖x‖⟩
  { toFun := fun x ↦ ⟨fun k ↦ f k x, hmem x⟩
    map_add' := fun x y ↦ by ext k; exact map_add (f k) x y
    map_smul' := fun c x ↦ by ext k; exact map_smul (f k) c x
    norm_map' := fun x ↦ (lp.norm_eq_ciSup _).trans (hf_norm x).symm }

/-- Coordinate evaluation of `NormedSpace.toLpNatTopLinearIsometry` against the chosen countable
dual-unit-ball sequence. -/
theorem NormedSpace.toLpNatTopLinearIsometry_apply {𝕜 : Type u} [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (x : E) (k : ℕ) :
    (NormedSpace.toLpNatTopLinearIsometry 𝕜 E x) k =
      (NormedSpace.exists_linearIsometry_lp_nat_top (𝕜 := 𝕜) E).choose k x := by
  rfl

/-- Unapplied sequence equation for `NormedSpace.toLpNatTopLinearIsometry`. -/
theorem NormedSpace.toLpNatTopLinearIsometry_def {𝕜 : Type u} [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (x : E) :
    (NormedSpace.toLpNatTopLinearIsometry 𝕜 E x : ℕ → 𝕜) =
      fun k ↦ (NormedSpace.exists_linearIsometry_lp_nat_top (𝕜 := 𝕜) E).choose k x := by
  rfl

/-- Norm preservation of `NormedSpace.toLpNatTopLinearIsometry`. -/
theorem NormedSpace.norm_toLpNatTopLinearIsometry {𝕜 : Type u} [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (x : E) :
    ‖NormedSpace.toLpNatTopLinearIsometry 𝕜 E x‖ = ‖x‖ :=
  (NormedSpace.toLpNatTopLinearIsometry 𝕜 E).norm_map x

/-- Every finite-dimensional normed space `E : Type u` over `𝕜 : Type u` has absolute projection
constant equal to the relative projection constant of its canonical isometric copy inside
`lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
theorem NormedSpace.projectionConstant_eq_relativeProjectionConstant_toLpNatTop {𝕜 : Type u}
    [RCLike 𝕜] (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    NormedSpace.projectionConstant 𝕜 E =
      (LinearMap.range
        (NormedSpace.toLpNatTopLinearIsometry 𝕜 E).toLinearMap).relativeProjectionConstant :=
  NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_top
    (NormedSpace.toLpNatTopLinearIsometry 𝕜 E)

end ToLpNatTop

/-! ### Chalmers–Metcalf trace duality on `PiLp ∞` and nuclear series bound on `lp ∞` -/

namespace Submodule

section ChalmersMetcalf

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Pointwise coordinate decomposition `z = ∑ i, z i • PiLp.single ∞ i 1` in
`PiLp ∞ (fun _ : ι ↦ 𝕜)`. -/
private theorem piLp_top_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : PiLp ∞ (fun _ : ι ↦ 𝕜)) :
    z = ∑ i : ι, z i • PiLp.single ∞ i (1 : 𝕜) := by
  ext j
  simp [Pi.single_apply]

/-- Pointwise evaluation of a finite sum in `PiLp ∞ (fun _ : ι ↦ 𝕜)`. -/
private theorem piLp_sum_apply {ι α : Type*} (s : Finset α)
    (f : α → PiLp ∞ (fun _ : ι ↦ 𝕜)) (m : ι) :
    (∑ a ∈ s, f a) m = ∑ a ∈ s, f a m := by
  change (∑ a ∈ s, f a).ofLp m = ∑ a ∈ s, (f a).ofLp m
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- **Chalmers–Metcalf trace upper bound on finite `ℓ_∞` spaces.** For any subspace `X` of
`PiLp ∞ (fun _ : ι ↦ 𝕜)` and any `X`-invariant `𝕜`-linear operator `E` satisfying
`∑ i : ι, ‖E (PiLp.single ∞ i 1)‖ ≤ 1`,
`ENNReal.ofReal ‖LinearMap.trace 𝕜 X (E.restrict hE)‖ ≤ X.relativeProjectionConstant`. -/
theorem norm_trace_le_relativeProjectionConstant_piLp_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)))
    (E : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜))
    (hE : ∀ x ∈ X, E x ∈ X)
    (hsum : ∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ ≤ 1) :
    ENNReal.ofReal ‖LinearMap.trace 𝕜 X (E.restrict hE)‖ ≤ X.relativeProjectionConstant := by
  rw [le_relativeProjectionConstant_iff]
  intro P hP
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  let coordX : ι → X →ₗ[𝕜] 𝕜 := fun i ↦
    (PiLp.proj (𝕜 := 𝕜) ∞ (fun _ : ι ↦ 𝕜) i).toLinearMap.comp X.subtype
  have hdecomp : E.restrict hE =
      ∑ i : ι, (LinearMap.id.smulRight (P (E (PiLp.single ∞ i (1 : 𝕜))))).comp (coordX i) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hEx : (⟨E x.val, hE x.val x.property⟩ : X) = P (E x.val) :=
      (hP ⟨E x.val, hE x.val x.property⟩).symm
    have hsum_x : E x.val = ∑ i : ι, x.val i • E (PiLp.single ∞ i (1 : 𝕜)) := by
      conv_lhs => rw [piLp_top_eq_sum_single x.val]
      simp [map_sum, map_smul]
    change (⟨E x.val, hE x.val x.property⟩ : X).val = _
    rw [hEx, hsum_x, map_sum]
    simp [coordX]
  have htr : LinearMap.trace 𝕜 X (E.restrict hE) =
      ∑ i : ι, (P (E (PiLp.single ∞ i (1 : 𝕜)))).val i := by
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact LinearMap.trace_smulRight_comp (coordX i) (P (E (PiLp.single ∞ i (1 : 𝕜))))
  rw [htr]
  calc ‖∑ i : ι, (P (E (PiLp.single ∞ i (1 : 𝕜)))).val i‖
      ≤ ∑ i : ι, ‖(P (E (PiLp.single ∞ i (1 : 𝕜)))).val i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ‖P (E (PiLp.single ∞ i (1 : 𝕜)))‖ := by
        gcongr with i
        exact PiLp.norm_apply_le (P (E (PiLp.single ∞ i (1 : 𝕜)))).val i
    _ ≤ ∑ i : ι, ‖P‖ * ‖E (PiLp.single ∞ i (1 : 𝕜))‖ := by
        gcongr with i
        exact P.le_opNorm _
    _ = ‖P‖ * ∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hsum (norm_nonneg P)
    _ = ‖P‖ := mul_one ‖P‖

/-- **Real-part Chalmers–Metcalf trace bound on finite `ℓ_∞` spaces.** Under the hypotheses of
`Submodule.norm_trace_le_relativeProjectionConstant_piLp_top`, the real part of the trace of
`E.restrict hE` is also bounded by `X.relativeProjectionConstant`. -/
theorem re_trace_le_relativeProjectionConstant_piLp_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)))
    (E : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜))
    (hE : ∀ x ∈ X, E x ∈ X)
    (hsum : ∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ ≤ 1) :
    ENNReal.ofReal (RCLike.re (LinearMap.trace 𝕜 X (E.restrict hE))) ≤
      X.relativeProjectionConstant :=
  (ENNReal.ofReal_le_ofReal (RCLike.re_le_norm _)).trans
    (norm_trace_le_relativeProjectionConstant_piLp_top X E hE hsum)

/-- **Chalmers–Metcalf theorem on finite `ℓ_∞` spaces.** For every nonempty finite index type `ι`
and every subspace `X` of `PiLp ∞ (fun _ : ι ↦ 𝕜)` over `𝕜 ∈ {ℝ, ℂ}`, there exists a `𝕜`-linear
operator `E` on `PiLp ∞ (fun _ : ι ↦ 𝕜)` leaving `X` invariant (`∀ x ∈ X, E x ∈ X`) such that
`∑ i : ι, ‖E (PiLp.single ∞ i 1)‖ = 1` and
`LinearMap.trace 𝕜 X (E.restrict hE) = ((X.relativeProjectionConstant.toReal : ℝ) : 𝕜)`. -/
theorem exists_chalmersMetcalf_piLp_top {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (X : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜))) :
    ∃ (E : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)) (hE : ∀ x ∈ X, E x ∈ X),
      (∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ = 1) ∧
        LinearMap.trace 𝕜 X (E.restrict hE) = ((X.relativeProjectionConstant.toReal : ℝ) : 𝕜) := by
  let Y := PiLp ∞ (fun _ : ι ↦ 𝕜)
  rcases subsingleton_or_nontrivial X with hX | hX
  · have hXbot : X = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : X) 0)
    let i₀ : ι := Classical.arbitrary ι
    let e₀ : Y := PiLp.single ∞ i₀ 1
    let coord₀ : Y →ₗ[𝕜] 𝕜 := (PiLp.proj (𝕜 := 𝕜) ∞ (fun _ : ι ↦ 𝕜) i₀).toLinearMap
    let E : Y →ₗ[𝕜] Y := (LinearMap.id.smulRight e₀).comp coord₀
    have hE : ∀ x ∈ X, E x ∈ X := by
      intro x hx
      rw [hXbot, Submodule.mem_bot] at hx
      subst hx
      simp [X.zero_mem]
    refine ⟨E, hE, ?_, ?_⟩
    · rw [Finset.sum_eq_single i₀]
      · have he : E e₀ = e₀ := by
          change e₀ i₀ • e₀ = e₀
          simp [e₀]
        rw [show (PiLp.single ∞ i₀ (1 : 𝕜) : Y) = e₀ from rfl, he]
        simp [e₀]
      · intro i _ hi
        have he : E (PiLp.single ∞ i (1 : 𝕜)) = 0 := by
          change (PiLp.single ∞ i (1 : 𝕜) : Y) i₀ • e₀ = 0
          simp [hi.symm]
        simp [he]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    · have hzero : E.restrict hE = 0 := Subsingleton.elim _ _
      simp [hzero, hXbot]
  · have h1_le : 1 ≤ X.relativeProjectionConstant := X.one_le_relativeProjectionConstant
    have hlt_top : X.relativeProjectionConstant < ⊤ :=
      X.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top
    set lam : ℝ := X.relativeProjectionConstant.toReal
    have hlam_ge_one : 1 ≤ lam := by
      have h := ENNReal.toReal_mono hlt_top.ne h1_le
      simpa [lam] using h
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge_one
    have hofReal_lam : ENNReal.ofReal lam = X.relativeProjectionConstant :=
      ENNReal.ofReal_toReal hlt_top.ne
    obtain ⟨P₀, hP₀, _⟩ := X.relativeProjectionConstant_lt_iff.1 hlt_top
    let B := Y →L[𝕜] Y
    let Q₀ : B := X.subtypeL.comp P₀
    have hQ₀_mem : ∀ z : Y, Q₀ z ∈ X := fun z ↦ (P₀ z).property
    have hQ₀_id : ∀ x ∈ X, Q₀ x = x := fun x hx ↦ congrArg Subtype.val (hP₀ ⟨x, hx⟩)
    let V₀ : Submodule 𝕜 B :=
      { carrier := {S : B | (∀ z, S z ∈ X) ∧ ∀ x ∈ X, S x = 0}
        add_mem' := fun ha hb ↦ ⟨fun z ↦ X.add_mem (ha.1 z) (hb.1 z),
          fun x hx ↦ by simp [ha.2 x hx, hb.2 x hx]⟩
        zero_mem' := ⟨fun _ ↦ X.zero_mem, fun _ _ ↦ rfl⟩
        smul_mem' := fun c _ ha ↦ ⟨fun z ↦ X.smul_mem c (ha.1 z),
          fun x hx ↦ by simp [ha.2 x hx]⟩ }
    have hlam_le_add : ∀ S : V₀, lam ≤ ‖Q₀ + S.val‖ := by
      intro S
      let P_S : Y →L[𝕜] X :=
        (Q₀ + S.val).codRestrict X fun z ↦ X.add_mem (hQ₀_mem z) (S.property.1 z)
      have hP_S : ∀ y : X, P_S y = y := by
        intro y
        apply Subtype.ext
        change Q₀ y.val + S.val y.val = y.val
        rw [hQ₀_id y.val y.property, S.property.2 y.val y.property, add_zero]
      have hle_enorm : ENNReal.ofReal lam ≤ ‖P_S‖ₑ := by
        rw [hofReal_lam]
        exact X.relativeProjectionConstant_le_of_retraction P_S hP_S
      rw [← ofReal_norm] at hle_enorm
      have hle_P : lam ≤ ‖P_S‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg P_S)).1 hle_enorm
      refine hle_P.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_)
      exact (Q₀ + S.val).le_opNorm z
    let W_lin : (𝕜 × V₀) →ₗ[𝕜] B :=
      { toFun := fun p ↦ p.1 • Q₀ + p.2.val
        map_add' := fun p q ↦ by simp [add_smul]; abel
        map_smul' := fun c p ↦ by simp [smul_add, mul_smul] }
    have hW_inj : Function.Injective W_lin := by
      intro p q hpq
      obtain ⟨y₀, hy₀⟩ := exists_ne (0 : X)
      have hy₀_val : (y₀ : Y) ≠ 0 := fun h ↦ hy₀ (Subtype.ext h)
      have heval : W_lin (p - q) y₀.val = 0 := by
        rw [map_sub, hpq, sub_self, zero_apply]
      have hsub : (p.1 - q.1) • y₀.val = 0 := by
        change (p.1 - q.1) • Q₀ y₀.val + (p.2.val y₀.val - q.2.val y₀.val) = 0 at heval
        rw [hQ₀_id y₀.val y₀.property, p.2.property.2 y₀.val y₀.property,
          q.2.property.2 y₀.val y₀.property, sub_zero, add_zero] at heval
        exact heval
      have hc : p.1 = q.1 := sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hy₀_val)
      have hS : p.2 = q.2 := by
        apply Subtype.ext
        have hW : p.1 • Q₀ + p.2.val = q.1 • Q₀ + q.2.val := hpq
        rw [hc] at hW
        exact add_left_cancel hW
      exact Prod.ext hc hS
    let eW : (𝕜 × V₀) ≃ₗ[𝕜] LinearMap.range W_lin := LinearEquiv.ofInjective W_lin hW_inj
    let ψ_lin : LinearMap.range W_lin →ₗ[𝕜] 𝕜 :=
      (LinearMap.id.smulRight (lam : 𝕜)).comp ((LinearMap.fst 𝕜 𝕜 V₀).comp eW.symm.toLinearMap)
    have hψ_bound : ∀ u : LinearMap.range W_lin, ‖ψ_lin u‖ ≤ 1 * ‖u‖ := by
      intro u
      rw [one_mul]
      set p := eW.symm u
      have hu : (u : B) = p.1 • Q₀ + p.2.val := by
        have := congrArg Subtype.val (eW.apply_symm_apply u)
        exact this.symm
      change ‖p.1 • (lam : 𝕜)‖ ≤ ‖(u : B)‖
      by_cases hp1 : p.1 = 0
      · simp [hp1]
      · calc ‖p.1 • (lam : 𝕜)‖ = ‖p.1‖ * ‖(lam : 𝕜)‖ := norm_smul _ _
          _ = ‖p.1‖ * lam := by rw [RCLike.norm_ofReal, abs_of_pos hlam_pos]
          _ ≤ ‖p.1‖ * ‖Q₀ + (p.1⁻¹ • p.2).val‖ :=
              mul_le_mul_of_nonneg_left (hlam_le_add (p.1⁻¹ • p.2)) (norm_nonneg p.1)
          _ = ‖p.1 • (Q₀ + p.1⁻¹ • p.2.val)‖ := (norm_smul p.1 _).symm
          _ = ‖p.1 • Q₀ + p.2.val‖ := by rw [smul_add, smul_inv_smul₀ hp1]
          _ = ‖(u : B)‖ := by rw [hu]
    let ψ : LinearMap.range W_lin →L[𝕜] 𝕜 := ψ_lin.mkContinuous 1 hψ_bound
    obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq (LinearMap.range W_lin) ψ
    have hΦ_le_one : ‖Φ‖ ≤ 1 := by
      rw [hΦ_norm]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hΦ_Q₀ : Φ Q₀ = (lam : 𝕜) := by
      have hmem : Q₀ ∈ LinearMap.range W_lin := ⟨(1, 0), by simp [W_lin]⟩
      have heW : eW.symm ⟨Q₀, hmem⟩ = (1, 0) :=
        eW.symm_apply_eq.2 (Subtype.ext (by simp [eW, W_lin]))
      rw [← Submodule.coe_mk Q₀ hmem, hΦ_ext ⟨Q₀, hmem⟩]
      change ψ_lin ⟨Q₀, hmem⟩ = (lam : 𝕜)
      simp [ψ_lin, heW]
    have hΦ_V₀ : ∀ S : B, (∀ z, S z ∈ X) → (∀ x ∈ X, S x = 0) → Φ S = 0 := by
      intro S hS1 hS2
      let sV : V₀ := ⟨S, hS1, hS2⟩
      have hmem : S ∈ LinearMap.range W_lin := ⟨(0, sV), by simp [W_lin, sV]⟩
      have heW : eW.symm ⟨S, hmem⟩ = (0, sV) :=
        eW.symm_apply_eq.2 (Subtype.ext (by simp [eW, W_lin, sV]))
      rw [← Submodule.coe_mk S hmem, hΦ_ext ⟨S, hmem⟩]
      change ψ_lin ⟨S, hmem⟩ = 0
      simp [ψ_lin, heW]
    let elemOp : ι → ι → B := fun a b ↦
      ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (PiLp.single ∞ a (1 : 𝕜))).comp
        (PiLp.proj ∞ (fun _ : ι ↦ 𝕜) b)
    let col : ι → Y := fun a ↦ WithLp.toLp ∞ (fun b : ι ↦ Φ (elemOp a b))
    let E : Y →ₗ[𝕜] Y :=
      ∑ a : ι, (LinearMap.id.smulRight (col a)).comp
        (PiLp.proj (𝕜 := 𝕜) ∞ (fun _ : ι ↦ 𝕜) a).toLinearMap
    have hE_apply : ∀ z : Y, E z = ∑ a : ι, z a • col a := by
      intro z
      dsimp only [E]
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hE_single : ∀ a : ι, E (PiLp.single ∞ a (1 : 𝕜)) = col a := by
      intro a
      rw [hE_apply]
      simp
    have hΦ_eval : ∀ T : B, Φ T = ∑ b : ι, (E (T (PiLp.single ∞ b (1 : 𝕜)))) b := by
      intro T
      have hT_decomp : T = ∑ a : ι, ∑ b : ι, (T (PiLp.single ∞ b (1 : 𝕜)) a) • elemOp a b := by
        ext z m
        have hz : T z = ∑ b : ι, z b • T (PiLp.single ∞ b (1 : 𝕜)) := by
          conv_lhs => rw [piLp_top_eq_sum_single z]
          simp [map_sum, map_smul]
        have hLHS : (T z) m = ∑ b : ι, z b * T (PiLp.single ∞ b (1 : 𝕜)) m := by
          rw [hz, piLp_sum_apply]
          rfl
        have hRHS : ((∑ a : ι, ∑ b : ι, (T (PiLp.single ∞ b (1 : 𝕜)) a) • elemOp a b) z) m =
            ∑ b : ι, z b * T (PiLp.single ∞ b (1 : 𝕜)) m := by
          rw [sum_apply, piLp_sum_apply]
          have hinner : ∀ a : ι,
              ((∑ b : ι, (T (PiLp.single ∞ b (1 : 𝕜)) a) • elemOp a b) z) m =
                if m = a then ∑ b : ι, T (PiLp.single ∞ b (1 : 𝕜)) a * z b else 0 := by
            intro a
            rw [sum_apply, piLp_sum_apply]
            change (∑ b : ι, (T (PiLp.single ∞ b (1 : 𝕜)) a *
                (z b * (PiLp.single ∞ a (1 : 𝕜) : Y) m))) = _
            simp only [PiLp.single_apply]
            split_ifs <;> simp
          simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
        exact hLHS.trans hRHS.symm
      conv_lhs => rw [hT_decomp]
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hE_apply, piLp_sum_apply]
      rfl
    have hE_inv : ∀ x ∈ X, E x ∈ X := by
      intro x hx
      have hEQ₀ : E x = Q₀ (E x) := by
        ext m
        let S_m : B :=
          ((ContinuousLinearMap.id 𝕜 𝕜).smulRight x).comp
            ((PiLp.proj ∞ (fun _ : ι ↦ 𝕜) m).comp (ContinuousLinearMap.id 𝕜 Y - Q₀))
        have hSm_zero : Φ S_m = 0 := by
          refine hΦ_V₀ S_m (fun z ↦ X.smul_mem _ hx) (fun u hu ↦ ?_)
          change ((u - Q₀ u) m) • x = 0
          rw [hQ₀_id u hu]
          simp
        rw [hΦ_eval S_m] at hSm_zero
        have hsum_Sm : (∑ b : ι, (E (S_m (PiLp.single ∞ b (1 : 𝕜)))) b) =
            (E x) m - (Q₀ (E x)) m := by
          have h1 : (∑ b : ι, (E (S_m (PiLp.single ∞ b (1 : 𝕜)))) b) =
              ∑ b : ι, ((PiLp.single ∞ b (1 : 𝕜) : Y) m * (E x) b) -
                ∑ b : ι, (Q₀ (PiLp.single ∞ b (1 : 𝕜)) m * (E x) b) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hSmb : S_m (PiLp.single ∞ b (1 : 𝕜)) =
                ((PiLp.single ∞ b (1 : 𝕜) : Y) m - Q₀ (PiLp.single ∞ b (1 : 𝕜)) m) • x := rfl
            rw [hSmb, map_smul]
            exact sub_mul _ _ _
          have hfirst : (∑ b : ι, ((PiLp.single ∞ b (1 : 𝕜) : Y) m * (E x) b)) = (E x) m := by
            simp
          have hsecond : (∑ b : ι, (Q₀ (PiLp.single ∞ b (1 : 𝕜)) m * (E x) b)) = (Q₀ (E x)) m := by
            have hQEx : Q₀ (E x) = ∑ b : ι, (E x) b • Q₀ (PiLp.single ∞ b (1 : 𝕜)) := by
              conv_lhs => rw [piLp_top_eq_sum_single (E x)]
              simp [map_sum, map_smul]
            rw [hQEx, piLp_sum_apply]
            exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
          rw [h1, hfirst, hsecond]
        rw [hsum_Sm] at hSm_zero
        exact sub_eq_zero.1 hSm_zero
      rw [hEQ₀]
      exact hQ₀_mem (E x)
    have htr_eq : LinearMap.trace 𝕜 X (E.restrict hE_inv) = (lam : 𝕜) := by
      let g : Y →ₗ[𝕜] X :=
        (E.comp Q₀.toLinearMap).codRestrict X fun z ↦ hE_inv (Q₀ z) (hQ₀_mem z)
      have hgf : g.comp X.subtype = E.restrict hE_inv := by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        change E (Q₀ y.val) = E y.val
        rw [hQ₀_id y.val y.property]
      have hfg : X.subtype.comp g = E.comp Q₀.toLinearMap := by
        ext z
        rfl
      rw [← hgf, LinearMap.trace_comp_comm', hfg]
      let coordY : ι → Y →ₗ[𝕜] 𝕜 := fun b ↦
        (PiLp.proj (𝕜 := 𝕜) ∞ (fun _ : ι ↦ 𝕜) b).toLinearMap
      have hEQ₀_sum : E.comp Q₀.toLinearMap =
          ∑ b : ι, (LinearMap.id.smulRight (E (Q₀ (PiLp.single ∞ b (1 : 𝕜))))).comp (coordY b) := by
        apply LinearMap.ext
        intro z
        have hz : E (Q₀ z) = ∑ b : ι, z b • E (Q₀ (PiLp.single ∞ b (1 : 𝕜))) := by
          conv_lhs => rw [piLp_top_eq_sum_single z]
          simp [map_sum, map_smul]
        change E (Q₀ z) = ((∑ b : ι,
          (LinearMap.id.smulRight (E (Q₀ (PiLp.single ∞ b (1 : 𝕜))))).comp (coordY b)) z)
        rw [hz, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hEQ₀_sum, map_sum]
      have hsum_tr : (∑ b : ι, LinearMap.trace 𝕜 Y
          ((LinearMap.id.smulRight (E (Q₀ (PiLp.single ∞ b (1 : 𝕜))))).comp (coordY b))) =
          ∑ b : ι, (E (Q₀ (PiLp.single ∞ b (1 : 𝕜)))) b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        exact LinearMap.trace_smulRight_comp (coordY b) _
      rw [hsum_tr, ← hΦ_eval Q₀, hΦ_Q₀]
    have hsum_le : ∑ a : ι, ‖E (PiLp.single ∞ a (1 : 𝕜))‖ ≤ 1 := by
      have hmax : ∀ a : ι, ∃ b : ι, ‖col a‖ = ‖col a b‖ := by
        intro a
        obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (fun b : ι ↦ ‖col a b‖)
          Finset.univ_nonempty
        refine ⟨b, le_antisymm ?_ (PiLp.norm_apply_le (col a) b)⟩
        rw [PiLp.norm_eq_ciSup]
        exact ciSup_le fun j ↦ hb j (Finset.mem_univ j)
      choose b_max hb_max using hmax
      let η : ι → 𝕜 := fun a ↦
        if col a (b_max a) = 0 then 0
        else starRingEnd 𝕜 (col a (b_max a)) / (‖col a (b_max a)‖ : 𝕜)
      have hη_norm : ∀ a : ι, ‖η a‖ ≤ 1 := by
        intro a
        dsimp [η]
        split_ifs with h0
        · simp
        · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm,
            div_self (norm_ne_zero_iff.2 h0)]
      have hη_mul : ∀ a : ι, η a * col a (b_max a) = (‖col a‖ : 𝕜) := by
        intro a
        rw [hb_max a]
        dsimp [η]
        split_ifs with h0
        · simp [h0]
        · have hn0 : (‖col a (b_max a)‖ : 𝕜) ≠ 0 :=
            RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
          rw [div_mul_eq_mul_div, RCLike.conj_mul, sq, mul_div_cancel_right₀ _ hn0]
      let T_test : B := ∑ a : ι, η a • elemOp a (b_max a)
      have hT_test_norm : ‖T_test‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        rw [one_mul, PiLp.norm_eq_ciSup]
        refine ciSup_le fun m ↦ ?_
        have hm : T_test z m = η m * z (b_max m) := by
          dsimp only [T_test]
          rw [sum_apply, piLp_sum_apply]
          have hterm : ∀ a : ι, ((η a • elemOp a (b_max a)) z) m =
              if m = a then η a * z (b_max a) else 0 := by
            intro a
            change η a * (z (b_max a) * (PiLp.single ∞ a (1 : 𝕜) : Y) m) = _
            rw [PiLp.single_apply]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
          simp
        rw [hm, norm_mul]
        calc ‖η m‖ * ‖z (b_max m)‖ ≤ 1 * ‖z‖ :=
              mul_le_mul (hη_norm m) (PiLp.norm_apply_le z (b_max m)) (norm_nonneg _) zero_le_one
          _ = ‖z‖ := one_mul ‖z‖
      have hΦ_test : Φ T_test = ((∑ a : ι, ‖col a‖ : ℝ) : 𝕜) := by
        simp only [T_test, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change η a * col a (b_max a) = (‖col a‖ : 𝕜)
        exact hη_mul a
      have hsum_col_le : ∑ a : ι, ‖col a‖ ≤ 1 := by
        have hsum_nonneg : 0 ≤ ∑ a : ι, ‖col a‖ := Finset.sum_nonneg fun a _ ↦ norm_nonneg _
        have h1 : ‖Φ T_test‖ ≤ 1 := by
          calc ‖Φ T_test‖ ≤ ‖Φ‖ * ‖T_test‖ := Φ.le_opNorm T_test
            _ ≤ 1 * 1 := mul_le_mul hΦ_le_one hT_test_norm (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        rw [hΦ_test, RCLike.norm_ofReal, abs_of_nonneg hsum_nonneg] at h1
        exact h1
      simpa only [hE_single] using hsum_col_le
    refine ⟨E, hE_inv, le_antisymm hsum_le ?_, htr_eq⟩
    set s : ℝ := ∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    by_cases hs0 : s = 0
    · have hcol0 : ∀ i : ι, col i = 0 := by
        intro i
        have hi0 : ‖E (PiLp.single ∞ i (1 : 𝕜))‖ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ norm_nonneg _).1 hs0 i (Finset.mem_univ i)
        rw [hE_single] at hi0
        exact norm_eq_zero.1 hi0
      have hE0 : E = 0 := by
        apply LinearMap.ext
        intro z
        rw [hE_apply]
        simp [hcol0]
      have htr0 : LinearMap.trace 𝕜 X (E.restrict hE_inv) = 0 := by
        have hr0 : E.restrict hE_inv = 0 := by
          apply LinearMap.ext; intro y; apply Subtype.ext; simp [hE0]
        simp [hr0]
      rw [htr_eq] at htr0
      exact absurd (RCLike.ofReal_eq_zero.1 htr0) hlam_pos.ne'
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
      let E' : Y →ₗ[𝕜] Y := ((s⁻¹ : ℝ) : 𝕜) • E
      have hE'_inv : ∀ x ∈ X, E' x ∈ X := fun x hx ↦ X.smul_mem _ (hE_inv x hx)
      have hE'_sum : ∑ i : ι, ‖E' (PiLp.single ∞ i (1 : 𝕜))‖ ≤ 1 := by
        have h1 : (∑ i : ι, ‖E' (PiLp.single ∞ i (1 : 𝕜))‖) = s⁻¹ * s := by
          calc (∑ i : ι, ‖((s⁻¹ : ℝ) : 𝕜) • E (PiLp.single ∞ i (1 : 𝕜))‖)
              = ∑ i : ι, ‖((s⁻¹ : ℝ) : 𝕜)‖ * ‖E (PiLp.single ∞ i (1 : 𝕜))‖ := by
                  refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
            _ = ‖((s⁻¹ : ℝ) : 𝕜)‖ * s := (Finset.mul_sum _ _ _).symm
            _ = s⁻¹ * s := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hs_pos)]
        rw [h1, inv_mul_cancel₀ hs_pos.ne']
      have hbound := norm_trace_le_relativeProjectionConstant_piLp_top X E' hE'_inv hE'_sum
      have hrest : E'.restrict hE'_inv = ((s⁻¹ : ℝ) : 𝕜) • E.restrict hE_inv := by
        apply LinearMap.ext; intro y; rfl
      rw [hrest, map_smul, htr_eq, smul_eq_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 hs_pos), abs_of_pos hlam_pos, ← hofReal_lam] at hbound
      have hle_real : s⁻¹ * lam ≤ lam :=
        (ENNReal.ofReal_le_ofReal_iff hlam_pos.le).1 hbound
      have hinv_le : s⁻¹ ≤ 1 := le_of_mul_le_mul_right (by linarith) hlam_pos
      exact (inv_le_one₀ hs_pos).1 hinv_le

/-- **Finite-rank coordinate-series trace bound on `lp ∞`.** For any finite-dimensional subspace
`X` of `lp (fun _ : ι ↦ 𝕜) ∞`, any finite index set `s : Finset ι`, any vector family
`y : ι → lp (fun _ : ι ↦ 𝕜) ∞` with `∑ k ∈ s, ‖y k‖ ≤ 1`, and any `X`-invariant operator `E`
acting by `E z = ∑ k ∈ s, (z : ι → 𝕜) k • y k`,
`ENNReal.ofReal ‖LinearMap.trace 𝕜 X (E.toLinearMap.restrict hEX)‖ ≤ X.relativeProjectionConstant`.
-/
theorem norm_trace_le_relativeProjectionConstant_lp_top_of_finset {ι : Type*}
    (X : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞)) [FiniteDimensional 𝕜 X] (s : Finset ι)
    (y : ι → lp (fun _ : ι ↦ 𝕜) ∞) (E : lp (fun _ : ι ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞)
    (hE_def : ∀ z, E z = ∑ k ∈ s, (z : ι → 𝕜) k • y k)
    (hEX : ∀ x ∈ X, E x ∈ X) (hsum : ∑ k ∈ s, ‖y k‖ ≤ 1) :
    ENNReal.ofReal ‖LinearMap.trace 𝕜 X (E.toLinearMap.restrict hEX)‖ ≤
      X.relativeProjectionConstant := by
  rw [le_relativeProjectionConstant_iff]
  intro P hP
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  let coordX : ι → X →ₗ[𝕜] 𝕜 := fun k ↦
    { toFun := fun x ↦ (x.val : ι → 𝕜) k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdecomp : E.toLinearMap.restrict hEX =
      ∑ k ∈ s, (LinearMap.id.smulRight (P (y k))).comp (coordX k) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hEx : (⟨E x.val, hEX x.val x.property⟩ : X) = P (E x.val) :=
      (hP ⟨E x.val, hEX x.val x.property⟩).symm
    change (⟨E x.val, hEX x.val x.property⟩ : X).val = _
    rw [hEx, hE_def x.val, map_sum, LinearMap.sum_apply]
    change (∑ k ∈ s, P ((x.val : ι → 𝕜) k • y k)).val = (∑ k ∈ s, (x.val : ι → 𝕜) k • P (y k)).val
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ map_smul P _ _
  have htr : LinearMap.trace 𝕜 X (E.toLinearMap.restrict hEX) =
      ∑ k ∈ s, ((P (y k)).val : ι → 𝕜) k := by
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact LinearMap.trace_smulRight_comp (coordX k) (P (y k))
  rw [htr]
  calc ‖∑ k ∈ s, ((P (y k)).val : ι → 𝕜) k‖
      ≤ ∑ k ∈ s, ‖((P (y k)).val : ι → 𝕜) k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, ‖P (y k)‖ := by
        gcongr with k
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero (P (y k)).val k
    _ ≤ ∑ k ∈ s, ‖P‖ * ‖y k‖ := by
        gcongr with k
        exact P.le_opNorm (y k)
    _ = ‖P‖ * ∑ k ∈ s, ‖y k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hsum (norm_nonneg P)
    _ = ‖P‖ := mul_one ‖P‖

/-- **Real-part finite-rank coordinate-series trace bound on `lp ∞`.** -/
theorem re_trace_le_relativeProjectionConstant_lp_top_of_finset {ι : Type*}
    (X : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞)) [FiniteDimensional 𝕜 X] (s : Finset ι)
    (y : ι → lp (fun _ : ι ↦ 𝕜) ∞) (E : lp (fun _ : ι ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞)
    (hE_def : ∀ z, E z = ∑ k ∈ s, (z : ι → 𝕜) k • y k)
    (hEX : ∀ x ∈ X, E x ∈ X) (hsum : ∑ k ∈ s, ‖y k‖ ≤ 1) :
    ENNReal.ofReal (RCLike.re (LinearMap.trace 𝕜 X (E.toLinearMap.restrict hEX))) ≤
      X.relativeProjectionConstant :=
  (ENNReal.ofReal_le_ofReal (RCLike.re_le_norm _)).trans
    (norm_trace_le_relativeProjectionConstant_lp_top_of_finset X s y E hE_def hEX hsum)

end ChalmersMetcalf

end Submodule

/-! ### Concrete planar and hexagonal witnesses -/

namespace NormedSpace

section Witnesses

/-- **Planar diagonal witness (`= 1`).** In `ℓ_∞^2(ℝ)` (`PiLp ∞ (fun _ : Fin 2 ↦ ℝ)`), the
one-dimensional diagonal subspace `ℝ ∙ (1, 1)` has relative projection constant `1`. -/
theorem relativeProjectionConstant_span_diag_piLp_top_fin_two :
    (ℝ ∙ (WithLp.toLp ∞ ![1, 1] : PiLp ∞ (fun _ : Fin 2 ↦ ℝ))).relativeProjectionConstant = 1 := by
  let d : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, 1]
  let M : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := ℝ ∙ d
  have hd_mem : d ∈ M := Submodule.mem_span_singleton_self d
  have hd_ne : d ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦ u 0) h
    norm_num [d] at h0
  have : Nontrivial M := ⟨⟨0, ⟨d, hd_mem⟩, fun h ↦ hd_ne (congrArg Subtype.val h.symm)⟩⟩
  refine le_antisymm ?_ M.one_le_relativeProjectionConstant
  let Q : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight d).comp (PiLp.proj ∞ (fun _ : Fin 2 ↦ ℝ) 0)
  let P : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] M :=
    Q.codRestrict M fun z ↦ Submodule.smul_mem M (z 0) hd_mem
  have hP : ∀ y : M, P y = y := by
    rintro ⟨_, hmem⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
    apply Subtype.ext
    ext i
    change ((c • d) 0 • d) i = (c • d) i
    fin_cases i <;> simp [d]
  have hd_norm : ‖d‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [d]) ?_
    have h0 : (1 : ℝ) = ‖d 0‖ := by norm_num [d]
    rw [h0]
    exact le_ciSup (f := fun i : Fin 2 ↦ ‖d i‖) (Finite.bddAbove_range _) 0
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    calc ‖P z‖ = ‖z 0 • d‖ := rfl
      _ = ‖z 0‖ * ‖d‖ := norm_smul _ _
      _ = ‖z 0‖ := by rw [hd_norm, mul_one]
      _ ≤ ‖z‖ := PiLp.norm_apply_le z 0
  refine (M.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hP_norm

/-- **Three-dimensional hexagonal hyperplane witness (`= 4 / 3`).** In `ℓ_∞^3(ℝ)`
(`PiLp ∞ (fun _ : Fin 3 ↦ ℝ)`), the two-dimensional zero-sum hyperplane `ker (z₀ + z₁ + z₂)` has
exact relative projection constant `ENNReal.ofReal (4 / 3)`, certified from above by the symmetric
averaging projection and from below by the Chalmers–Metcalf operator
`E z = ((z₀ - z₁ - z₂) / 3, (-z₀ + z₁ - z₂) / 3, (-z₀ - z₁ + z₂) / 3)`. -/
theorem relativeProjectionConstant_zeroSumHyperplane_piLp_top_fin_three :
    (LinearMap.ker
      (PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 0 +
        PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 1 +
        PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 2).toLinearMap).relativeProjectionConstant =
      ENNReal.ofReal (4 / 3) := by
  let φCLM : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 0 +
      PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 1 +
      PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 2
  let X : Submodule ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) := LinearMap.ker φCLM.toLinearMap
  change X.relativeProjectionConstant = ENNReal.ofReal (4 / 3)
  let ones : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ fun _ ↦ (1 : ℝ)
  have hφ_apply : ∀ z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ), φCLM z = z 0 + z 1 + z 2 := fun _ ↦ rfl
  have hmem : ∀ z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ), z ∈ X ↔ z 0 + z 1 + z 2 = 0 := fun _ ↦ Iff.rfl
  refine le_antisymm ?_ ?_
  · let Q : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
      ContinuousLinearMap.id ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) -
        ((1 / 3 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight ones)).comp φCLM
    have hQ_apply : ∀ (z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3),
        Q z i = z i - (1 / 3 : ℝ) * (z 0 + z 1 + z 2) := by
      intro z i
      change z.ofLp i - (1 / 3 : ℝ) * ((z.ofLp 0 + z.ofLp 1 + z.ofLp 2) * 1) =
        z.ofLp i - (1 / 3 : ℝ) * (z.ofLp 0 + z.ofLp 1 + z.ofLp 2)
      ring
    have hQ_bound : ∀ z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ), ‖Q z‖ ≤ (4 / 3 : ℝ) * ‖z‖ := by
      intro z
      have h0 : |z 0| ≤ ‖z‖ := PiLp.norm_apply_le z 0
      have h1 : |z 1| ≤ ‖z‖ := PiLp.norm_apply_le z 1
      have h2 : |z 2| ≤ ‖z‖ := PiLp.norm_apply_le z 2
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      change |Q z i| ≤ (4 / 3) * ‖z‖
      rw [hQ_apply, abs_le]
      fin_cases i <;> (dsimp; constructor <;> linarith [abs_le.1 h0, abs_le.1 h1, abs_le.1 h2])
    have hQ_mem : ∀ z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ), Q z ∈ X := by
      intro z
      rw [hmem, hQ_apply z 0, hQ_apply z 1, hQ_apply z 2]
      ring
    let P : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →L[ℝ] X := Q.codRestrict X hQ_mem
    have hP : ∀ y : X, P y = y := by
      rintro ⟨y, hy⟩
      rw [hmem] at hy
      apply Subtype.ext
      ext i
      change Q y i = y i
      rw [hQ_apply, hy]
      ring
    refine (X.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hQ_bound
  · let E : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
      (2 / 3 : ℝ) • LinearMap.id -
        ((1 / 3 : ℝ) • (LinearMap.id.smulRight ones)).comp φCLM.toLinearMap
    have hE_apply : ∀ (z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3),
        E z i = (2 / 3 : ℝ) * z i - (1 / 3 : ℝ) * (z 0 + z 1 + z 2) := by
      intro z i
      change (2 / 3 : ℝ) * z.ofLp i - (1 / 3 : ℝ) * ((z.ofLp 0 + z.ofLp 1 + z.ofLp 2) * 1) =
        (2 / 3 : ℝ) * z.ofLp i - (1 / 3 : ℝ) * (z.ofLp 0 + z.ofLp 1 + z.ofLp 2)
      ring
    have hEx_eq : ∀ x ∈ X, E x = (2 / 3 : ℝ) • x := by
      intro x hx
      rw [hmem] at hx
      ext i
      change E x i = (2 / 3 : ℝ) * x i
      rw [hE_apply, hx]
      ring
    have hE : ∀ x ∈ X, E x ∈ X := fun x hx ↦ by
      rw [hEx_eq x hx]
      exact X.smul_mem (2 / 3) hx
    have hcol : ∀ i : Fin 3, ‖E (PiLp.single ∞ i (1 : ℝ))‖ ≤ 1 / 3 := by
      intro i
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j ↦ ?_
      change |E (PiLp.single ∞ i (1 : ℝ)) j| ≤ 1 / 3
      rw [hE_apply]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hsum : ∑ i : Fin 3, ‖E (PiLp.single ∞ i (1 : ℝ))‖ ≤ 1 := by
      rw [Fin.sum_univ_three]
      linarith [hcol 0, hcol 1, hcol 2]
    have hdim : Module.finrank ℝ X = 2 := by
      have hsurj : Function.Surjective φCLM.toLinearMap := fun r ↦
        ⟨r • PiLp.single ∞ (0 : Fin 3) (1 : ℝ), by
          change φCLM (r • PiLp.single ∞ 0 1) = r
          rw [hφ_apply]
          simp⟩
      have hrange : Module.finrank ℝ (LinearMap.range φCLM.toLinearMap) = 1 := by
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self]
      have hY : Module.finrank ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) = 3 := by
        rw [(WithLp.linearEquiv ∞ ℝ (Fin 3 → ℝ)).finrank_eq, Module.finrank_fin_fun]
      have hrn := φCLM.toLinearMap.finrank_range_add_finrank_ker
      change Module.finrank ℝ (LinearMap.range φCLM.toLinearMap) + Module.finrank ℝ X =
        Module.finrank ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) at hrn
      omega
    have hrest : E.restrict hE = (2 / 3 : ℝ) • LinearMap.id := by
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      exact hEx_eq y.val y.property
    have htr : ‖LinearMap.trace ℝ X (E.restrict hE)‖ = 4 / 3 := by
      rw [hrest, map_smul, LinearMap.trace_id, hdim]
      norm_num
    rw [← htr]
    exact X.norm_trace_le_relativeProjectionConstant_piLp_top E hE hsum

/-- **Exact absolute projection constant (`= 4 / 3`) of the hexagonal plane.** Combining
`NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top` with
`NormedSpace.relativeProjectionConstant_zeroSumHyperplane_piLp_top_fin_three` shows that the
two-dimensional hexagonal subspace `ker (z₀ + z₁ + z₂) ⊆ ℓ_∞^3(ℝ)` has exact absolute projection
constant `ENNReal.ofReal (4 / 3)`. -/
theorem projectionConstant_zeroSumHyperplane_piLp_top_fin_three :
    NormedSpace.projectionConstant ℝ
      (LinearMap.ker
        (PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 0 +
          PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 1 +
          PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 2).toLinearMap) =
      ENNReal.ofReal (4 / 3) := by
  let M : Submodule ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) :=
    LinearMap.ker
      (PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 0 +
        PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 1 +
        PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin 3 ↦ ℝ) 2).toLinearMap
  change NormedSpace.projectionConstant ℝ M = ENNReal.ofReal (4 / 3)
  have hsub : LinearMap.range M.subtypeₗᵢ.toLinearMap = M := M.range_subtype
  rw [NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top M.subtypeₗᵢ, hsub]
  exact relativeProjectionConstant_zeroSumHyperplane_piLp_top_fin_three

end Witnesses

end NormedSpace
