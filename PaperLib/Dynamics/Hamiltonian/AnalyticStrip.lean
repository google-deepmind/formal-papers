module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.Complexification.Basic

/-!
# Complex Analytic Strips and Real-Analytic Complexification

This module develops the multivariable complex-strip foundations and real-analytic
complexification toolkit on horizontal strips
$\{z \in \mathbb{C}^\iota : \forall i,\, |\mathrm{Im}(z_i)| < s\}$ used in the direct
Lagrangian-graph proof of real-analytic KAM persistence:

- Open complex strips (`Dynamics.complexStrip`), real-slice embeddings (`Dynamics.ofRealVec`),
  complex $2\pi\mathbb{Z}^\iota$-periodicity (`Dynamics.IsTwoPiPeriodicOnC`), reality on the real
  slice (`Dynamics.IsRealOnReal`), and uniform Cauchy derivative estimates
  (`Dynamics.norm_fderiv_le_of_ball_subset`, `Dynamics.norm_fderiv_le_of_complexStrip`).
- Real-slice multivariable identity theorem on product domains
  (`Dynamics.eq_zero_on_pi_of_real_slice_zero`, `Dynamics.eq_zero_on_complexStrip_of_real_zero`).
- Local complexification of real-analytic functions (`Dynamics.exists_complexification_at`) and
  compact gluing of angle-periodic real-analytic functions onto a uniform complex strip times
  action ball (`Dynamics.exists_periodic_strip_complexification`).

## Main declarations

- `Dynamics.complexStrip`, `Dynamics.ofRealVec`, `Dynamics.twoPiLatticeComplex`,
  `Dynamics.IsTwoPiPeriodicOnC`, `Dynamics.IsRealOnReal`
- `Dynamics.norm_fderiv_le_of_ball_subset`, `Dynamics.norm_fderiv_le_of_complexStrip`
- `Dynamics.eq_zero_on_pi_of_real_slice_zero`, `Dynamics.eq_zero_on_complexStrip_of_real_zero`
- `Dynamics.exists_complexification_at`, `Dynamics.exists_periodic_strip_complexification`
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Part 1 — Complex strips, periodicity, reality, and Cauchy derivative estimates -/

section ComplexStripDefs

/-- The open complex horizontal strip $\{z \in \mathbb{C}^\iota : \forall i,\,
|\mathrm{Im}(z_i)| < s\}$ of half-width $s$. -/
def complexStrip (ι : Type*) (s : ℝ) : Set (ι → ℂ) :=
  {z : ι → ℂ | ∀ i, |(z i).im| < s}

/-- Definitional equation for `Dynamics.complexStrip`. -/
lemma complexStrip_def (ι : Type*) (s : ℝ) :
    complexStrip ι s = {z : ι → ℂ | ∀ i, |(z i).im| < s} := rfl

/-- Membership characterization for `Dynamics.complexStrip`. -/
@[simp, grind =]
lemma mem_complexStrip_iff {ι : Type*} {s : ℝ} {z : ι → ℂ} :
    z ∈ complexStrip ι s ↔ ∀ i, |(z i).im| < s := Iff.rfl

/-- Coordinatewise real-to-complex embedding $\mathbb{R}^\iota \to \mathbb{C}^\iota$. -/
def ofRealVec {ι : Type*} (x : ι → ℝ) : ι → ℂ := fun i ↦ (x i : ℂ)

/-- Definitional equation for `Dynamics.ofRealVec`. -/
lemma ofRealVec_def {ι : Type*} (x : ι → ℝ) :
    ofRealVec x = fun i ↦ (x i : ℂ) := rfl

/-- Coordinate evaluation of `Dynamics.ofRealVec`. -/
@[simp, grind =]
lemma ofRealVec_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    ofRealVec x i = (x i : ℂ) := rfl

/-- `Dynamics.ofRealVec` sends zero to zero. -/
@[simp]
lemma ofRealVec_zero {ι : Type*} : ofRealVec (0 : ι → ℝ) = 0 := by
  ext i; simp

/-- `Dynamics.ofRealVec` is additive. -/
@[simp]
lemma ofRealVec_add {ι : Type*} (x y : ι → ℝ) :
    ofRealVec (x + y) = ofRealVec x + ofRealVec y := by
  ext i; simp

/-- `Dynamics.ofRealVec` preserves subtraction. -/
@[simp]
lemma ofRealVec_sub {ι : Type*} (x y : ι → ℝ) :
    ofRealVec (x - y) = ofRealVec x - ofRealVec y := by
  ext i; simp

/-- `Dynamics.ofRealVec` preserves real scalar multiplication. -/
@[simp]
lemma ofRealVec_smul {ι : Type*} (c : ℝ) (x : ι → ℝ) :
    ofRealVec (c • x) = (c : ℂ) • ofRealVec x := by
  ext i; simp

/-- Every real vector lies in `Dynamics.complexStrip ι s` for $s > 0$. -/
lemma ofRealVec_mem_complexStrip {ι : Type*} {s : ℝ} (hs : 0 < s) (x : ι → ℝ) :
    ofRealVec x ∈ complexStrip ι s := fun i ↦ by
  simp [hs]

/-- The norm of `Dynamics.ofRealVec x` equals the norm of `x`. -/
@[simp]
lemma norm_ofRealVec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖ofRealVec x‖ = ‖x‖ := by
  simp only [Pi.norm_def, ofRealVec_apply, Complex.nnNorm_real]

/-- `Dynamics.ofRealVec` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def ofRealVecCLM (ι : Type*) : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-- Evaluation of `Dynamics.ofRealVecCLM`. -/
@[simp]
lemma ofRealVecCLM_apply {ι : Type*} (x : ι → ℝ) :
    ofRealVecCLM ι x = ofRealVec x := rfl

/-- Coordinatewise real part as a continuous $\mathbb{R}$-linear map. -/
noncomputable def reVecCLM (ι : Type*) : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i)

/-- Evaluation of `Dynamics.reVecCLM`. -/
@[simp]
lemma reVecCLM_apply {ι : Type*} (z : ι → ℂ) (i : ι) :
    reVecCLM ι z i = (z i).re := rfl

/-- Complex $2\pi\mathbb{Z}^\iota$-lattice shift vector in $\mathbb{C}^\iota$. -/
noncomputable def twoPiLatticeComplex {ι : Type*} (k : ι → ℤ) : ι → ℂ :=
  fun i ↦ ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)

/-- Definitional equation for `Dynamics.twoPiLatticeComplex`. -/
lemma twoPiLatticeComplex_def {ι : Type*} (k : ι → ℤ) :
    twoPiLatticeComplex k = fun i ↦ ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) := rfl

/-- Coordinate evaluation of `Dynamics.twoPiLatticeComplex`. -/
@[simp, grind =]
lemma twoPiLatticeComplex_apply {ι : Type*} (k : ι → ℤ) (i : ι) :
    twoPiLatticeComplex k i = ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) := rfl

/-- `Dynamics.twoPiLatticeComplex` is the complex image of `Dynamics.twoPiLatticeVec`. -/
lemma twoPiLatticeComplex_eq_ofRealVec {ι : Type*} (k : ι → ℤ) :
    twoPiLatticeComplex k = ofRealVec (twoPiLatticeVec k).ofLp := by
  ext i; simp [twoPiLatticeVec_ofLp]

/-- `Dynamics.twoPiLatticeComplex` is additive in the lattice index. -/
lemma twoPiLatticeComplex_add {ι : Type*} (k l : ι → ℤ) :
    twoPiLatticeComplex (k + l) = twoPiLatticeComplex k + twoPiLatticeComplex l := by
  ext i; simp only [twoPiLatticeComplex_apply, Pi.add_apply, Int.cast_add, mul_add,
    Complex.ofReal_add]

/-- `Dynamics.twoPiLatticeComplex` negates under index negation. -/
@[simp]
lemma twoPiLatticeComplex_neg {ι : Type*} (k : ι → ℤ) :
    twoPiLatticeComplex (-k) = -twoPiLatticeComplex k := by
  ext i; simp

/-- $2\pi\mathbb{Z}^\iota$-periodicity of a function on a complex domain $U \subseteq
\mathbb{C}^\iota$. -/
def IsTwoPiPeriodicOnC {ι α : Type*} (g : (ι → ℂ) → α) (U : Set (ι → ℂ)) : Prop :=
  ∀ z ∈ U, ∀ k : ι → ℤ, g (z + twoPiLatticeComplex k) = g z

/-- Definitional equation for `Dynamics.IsTwoPiPeriodicOnC`. -/
lemma isTwoPiPeriodicOnC_def {ι α : Type*} (g : (ι → ℂ) → α) (U : Set (ι → ℂ)) :
    IsTwoPiPeriodicOnC g U =
      (∀ z ∈ U, ∀ k : ι → ℤ, g (z + twoPiLatticeComplex k) = g z) := rfl

/-- Characterization of `Dynamics.IsTwoPiPeriodicOnC`. -/
@[simp, grind =]
lemma isTwoPiPeriodicOnC_iff {ι α : Type*} {g : (ι → ℂ) → α} {U : Set (ι → ℂ)} :
    IsTwoPiPeriodicOnC g U ↔
      ∀ z ∈ U, ∀ k : ι → ℤ, g (z + twoPiLatticeComplex k) = g z := Iff.rfl

/-- Reality on the real slice: `(g (ofRealVec x)).im = 0` for all real $x \in \mathbb{R}^\iota$. -/
def IsRealOnReal {ι : Type*} (g : (ι → ℂ) → ℂ) : Prop :=
  ∀ x : ι → ℝ, (g (ofRealVec x)).im = 0

/-- Definitional equation for `Dynamics.IsRealOnReal`. -/
lemma isRealOnReal_def {ι : Type*} (g : (ι → ℂ) → ℂ) :
    IsRealOnReal g = (∀ x : ι → ℝ, (g (ofRealVec x)).im = 0) := rfl

/-- Characterization of `Dynamics.IsRealOnReal`. -/
@[simp, grind =]
lemma isRealOnReal_iff {ι : Type*} {g : (ι → ℂ) → ℂ} :
    IsRealOnReal g ↔ ∀ x : ι → ℝ, (g (ofRealVec x)).im = 0 := Iff.rfl

/-- Complex strips are monotone in their half-width. -/
lemma complexStrip_mono {ι : Type*} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    complexStrip ι s₁ ⊆ complexStrip ι s₂ :=
  fun _ hz i ↦ (hz i).trans_le h

/-- `Dynamics.complexStrip` is open for any finite index type $\iota$. -/
theorem isOpen_complexStrip {ι : Type*} [Finite ι] (s : ℝ) :
    IsOpen (complexStrip ι s) := by
  have heq : complexStrip ι s = ⋂ i : ι, {z : ι → ℂ | |(z i).im| < s} := by
    ext z; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
  exact continuous_abs.comp (Complex.continuous_im.comp (continuous_apply i))

/-- `Dynamics.complexStrip` is invariant under real $2\pi\mathbb{Z}^\iota$-translations. -/
lemma add_twoPiLatticeComplex_mem_complexStrip {ι : Type*} {s : ℝ} {z : ι → ℂ}
    (hz : z ∈ complexStrip ι s) (k : ι → ℤ) :
    z + twoPiLatticeComplex k ∈ complexStrip ι s := fun i ↦ by
  simpa using hz i

/-- A ball of radius $\sigma$ around any point of `complexStrip ι (s - σ)` lies inside
`complexStrip ι s`. -/
lemma ball_subset_complexStrip {ι : Type*} [Fintype ι] {s σ : ℝ} {z : ι → ℂ}
    (hz : z ∈ complexStrip ι (s - σ)) :
    Metric.ball z σ ⊆ complexStrip ι s := by
  intro w hw i
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hi : ‖w i - z i‖ < σ := (norm_le_pi_norm (w - z) i).trans_lt hw
  have him : |(w i).im - (z i).im| < σ := by
    calc
      |(w i).im - (z i).im| = |(w i - z i).im| := by simp
      _ ≤ ‖w i - z i‖ := Complex.abs_im_le_norm _
      _ < σ := hi
  have htri : |(w i).im| ≤ |(z i).im| + |(w i).im - (z i).im| := by
    have h1 := abs_add_le (z i).im ((w i).im - (z i).im)
    simpa [add_sub_cancel] using h1
  linarith [hz i]

end ComplexStripDefs

section CauchyEstimates

/-- General complex Cauchy derivative estimate: if $g : F \to E$ is complex differentiable on $U$
with $\|g\| \le M$ and $B(z, \sigma) \subseteq U$, then $\|Dg(z)\| \le M / \sigma$. -/
theorem norm_fderiv_le_of_ball_subset {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : F → E} {U : Set F} {z : F} {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (hsub : Metric.ball z σ ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hbd : ∀ w ∈ U, ‖g w‖ ≤ M) :
    ‖fderiv ℂ g z‖ ≤ M / σ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hσ.le) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : F := ((‖v‖ : ℂ)⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, hv_pos.ne']
  let φ : ℂ → E := fun ζ ↦ g (z + ζ • u)
  have hφ_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) σ, z + ζ • u ∈ U := by
    intro ζ hζ
    refine hsub ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one]
    simpa [Metric.mem_ball, dist_eq_norm] using hζ
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) σ) := by
    intro ζ hζ
    have hg_at : DifferentiableAt ℂ g (z + ζ • u) :=
      hg.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
        (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one]
          simpa [Metric.mem_ball, dist_eq_norm] using hζ)) hsub)
    have hline : DifferentiableAt ℂ (fun w : ℂ ↦ z + w • u) ζ :=
      (differentiableAt_id.smul_const u).const_add z
    exact (hg_at.comp ζ hline).differentiableWithinAt
  have hφ_deriv : HasDerivAt φ (fderiv ℂ g z u) 0 := by
    have hg_at : DifferentiableAt ℂ g z :=
      hg.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hσ)) hsub)
    have hline : HasDerivAt (fun w : ℂ ↦ z + w • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add z
    have hgf : HasFDerivAt g (fderiv ℂ g z) (z + (0 : ℂ) • u) := by
      simpa using hg_at.hasFDerivAt
    exact hgf.comp_hasDerivAt (0 : ℂ) hline
  have hu_le : ∀ r ∈ Ioo (0 : ℝ) σ, ‖fderiv ℂ g z u‖ ≤ M / r := by
    intro r hr
    have hcl : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) σ :=
      Metric.closedBall_subset_ball hr.2
    rw [← hφ_deriv.deriv, ← Complex.cderiv_eq_deriv Metric.isOpen_ball hφ_diff hr.1 hcl]
    refine Complex.norm_cderiv_le hr.1 fun w hw ↦ ?_
    exact hbd _ (hφ_maps w (hcl (Metric.sphere_subset_closedBall hw)))
  have hu_bound : ‖fderiv ℂ g z u‖ ≤ M / σ := by
    have hlim : Tendsto (fun r : ℝ ↦ M / r) (𝓝[<] σ) (𝓝 (M / σ)) :=
      (tendsto_const_nhds.div tendsto_id hσ.ne').mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] σ, ‖fderiv ℂ g z u‖ ≤ M / r := by
      filter_upwards [Ioo_mem_nhdsLT hσ] with r hr using hu_le r hr
    exact ge_of_tendsto hlim hev
  have hv_eq : v = (‖v‖ : ℂ) • u := by
    simp [u, smul_smul, hv_pos.ne']
  calc
    ‖fderiv ℂ g z v‖ = ‖fderiv ℂ g z ((‖v‖ : ℂ) • u)‖ := by rw [← hv_eq]
    _ = ‖v‖ * ‖fderiv ℂ g z u‖ := by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
    _ ≤ ‖v‖ * (M / σ) := mul_le_mul_of_nonneg_left hu_bound (norm_nonneg v)
    _ = M / σ * ‖v‖ := mul_comm _ _

/-- Cauchy derivative estimate on `Dynamics.complexStrip`: if $g$ is complex differentiable and
bounded by $M$ on `complexStrip ι s`, then $\|Dg(z)\| \le M / \sigma$ on
`complexStrip ι (s - σ)`. -/
theorem norm_fderiv_le_of_complexStrip {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : (ι → ℂ) → E} {s σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (complexStrip ι s))
    (hbd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι (s - σ)) :
    ‖fderiv ℂ g z‖ ≤ M / σ :=
  norm_fderiv_le_of_ball_subset hσ hM (ball_subset_complexStrip hz) hg hbd

end CauchyEstimates

/-! ### Part 2 — Real-slice identity theorem and real-analytic complexification -/

section RealSliceIdentity

private lemma analyticOnNhd_eq_zero_of_real_interval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : Set ℂ} (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    {a b : ℝ} (hab : a < b) (hI : ∀ t ∈ Ioo a b, (t : ℂ) ∈ S)
    {φ : ℂ → E} (hφ : DifferentiableOn ℂ φ S)
    (hzero : ∀ t ∈ Ioo a b, φ (t : ℂ) = 0) :
    ∀ w ∈ S, φ w = 0 := by
  have hφ_an : AnalyticOnNhd ℂ φ S := hφ.analyticOnNhd hS_open
  let t₀ : ℝ := (a + b) / 2
  have ht₀_mem : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (t₀ : ℂ), φ w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, ht₀V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open (t₀ : ℂ) ht₀V
    let δ : ℝ := min (r / 2) ((b - a) / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by linarith)
    refine ⟨((t₀ + δ : ℝ) : ℂ), hVU ⟨hr_sub ?_, ?_⟩, hzero (t₀ + δ) ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : ((t₀ + δ : ℝ) : ℂ) - (t₀ : ℂ) = (δ : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    · intro heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
    · constructor
      · dsimp [t₀]; linarith [hδ_pos]
      · have hle : δ ≤ (b - a) / 4 := min_le_right _ _
        dsimp [t₀]; linarith
  exact fun w hw ↦ hφ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hS_conn
    (hI t₀ ht₀_mem) hfreq hw

private lemma eq_zero_on_fin_pi_of_real_slice_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    ∀ (n : ℕ) {S : Fin n → Set ℂ},
      (∀ i, IsOpen (S i)) → (∀ i, IsPreconnected (S i)) →
      ∀ {a b : Fin n → ℝ}, (∀ i, a i < b i) →
      (∀ i, ∀ t ∈ Ioo (a i) (b i), (t : ℂ) ∈ S i) →
      ∀ {g : (Fin n → ℂ) → E}, DifferentiableOn ℂ g (Set.univ.pi S) →
      (∀ x : Fin n → ℝ, (∀ i, x i ∈ Ioo (a i) (b i)) → g (ofRealVec x) = 0) →
      ∀ z ∈ Set.univ.pi S, g z = 0
  | 0, _, _, _, _, _, _, _, _, _, hzero, z, _ => by
      have hzeq : z = ofRealVec (fun i ↦ (z i).re) := funext fun i ↦ Fin.elim0 i
      rw [hzeq]
      exact hzero (fun i ↦ (z i).re) fun i ↦ Fin.elim0 i
  | n + 1, S, hS_open, hS_conn, a, b, hab, hI, g, hg, hzero, z, hz => by
      have hstep1 : ∀ (x' : Fin n → ℝ), (∀ j, x' j ∈ Ioo (a j.succ) (b j.succ)) →
          ∀ w ∈ S 0, g (Fin.cons w (ofRealVec x')) = 0 := by
        intro x' hx'
        let φ : ℂ → E := fun w ↦ g (Fin.cons w (ofRealVec x'))
        have hφ_diff : DifferentiableOn ℂ φ (S 0) := by
          intro w hw
          have hmap : DifferentiableAt ℂ
              (fun u : ℂ ↦ (Fin.cons u (ofRealVec x') : Fin (n + 1) → ℂ)) w := by
            rw [differentiableAt_pi]
            intro i
            refine Fin.cases ?_ ?_ i
            · exact differentiableAt_id
            · intro j; exact differentiableAt_const _
          have hmem : Fin.cons w (ofRealVec x') ∈ Set.univ.pi S := by
            intro i _
            refine Fin.cases ?_ ?_ i
            · exact hw
            · intro j; exact hI j.succ (x' j) (hx' j)
          have hopen : IsOpen (Set.univ.pi S) := isOpen_set_pi finite_univ fun i _ ↦ hS_open i
          exact ((hg.differentiableAt (hopen.mem_nhds hmem)).comp w hmap).differentiableWithinAt
        refine analyticOnNhd_eq_zero_of_real_interval (hS_open 0) (hS_conn 0) (hab 0)
          (hI 0) hφ_diff fun t ht ↦ ?_
        have heq : Fin.cons (t : ℂ) (ofRealVec x') = ofRealVec (Fin.cons t x') := by
          ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [heq]
        refine hzero (Fin.cons t x') fun i ↦ ?_
        refine Fin.cases ht (fun j ↦ hx' j) i
      let ψ : (Fin n → ℂ) → E := fun z' ↦ g (Fin.cons (z 0) z')
      have hψ_diff : DifferentiableOn ℂ ψ (Set.univ.pi (fun j : Fin n ↦ S j.succ)) := by
        intro z' hz'
        have hmap : DifferentiableAt ℂ
            (fun u : Fin n → ℂ ↦ (Fin.cons (z 0) u : Fin (n + 1) → ℂ)) z' := by
          rw [differentiableAt_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · exact differentiableAt_const _
          · intro j; exact differentiableAt_apply j z'
        have hmem : Fin.cons (z 0) z' ∈ Set.univ.pi S := by
          intro i _
          refine Fin.cases ?_ ?_ i
          · exact hz 0 (mem_univ _)
          · intro j; exact hz' j (mem_univ _)
        have hopen : IsOpen (Set.univ.pi S) := isOpen_set_pi finite_univ fun i _ ↦ hS_open i
        exact ((hg.differentiableAt (hopen.mem_nhds hmem)).comp z' hmap).differentiableWithinAt
      have hres := eq_zero_on_fin_pi_of_real_slice_zero n
        (fun j ↦ hS_open j.succ) (fun j ↦ hS_conn j.succ)
        (fun j ↦ hab j.succ) (fun j t ht ↦ hI j.succ t ht) hψ_diff
        (fun x' hx' ↦ hstep1 x' hx' (z 0) (hz 0 (mem_univ _)))
        (Fin.tail z) (fun j _ ↦ hz j.succ (mem_univ _))
      have hzeq : Fin.cons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
      simpa [ψ, hzeq] using hres

/-- Multivariable real-slice identity theorem on open connected product domains: if
$g : (\alpha \to \mathbb{C}) \to E$ is complex differentiable on $\prod_i S_i$, where each $S_i$
is open, preconnected, and contains a nonempty open real interval, and $g$ vanishes on all real
points in $\prod_i S_i$, then $g$ vanishes identically on $\prod_i S_i$. -/
theorem eq_zero_on_pi_of_real_slice_zero {α E : Type*} [Finite α]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : α → Set ℂ} (hS_open : ∀ i, IsOpen (S i)) (hS_conn : ∀ i, IsPreconnected (S i))
    {a b : α → ℝ} (hab : ∀ i, a i < b i) (hI : ∀ i, ∀ t ∈ Ioo (a i) (b i), (t : ℂ) ∈ S i)
    {g : (α → ℂ) → E} (hg : DifferentiableOn ℂ g (Set.univ.pi S))
    (hzero : ∀ x : α → ℝ, (∀ i, x i ∈ Ioo (a i) (b i)) → g (ofRealVec x) = 0) :
    ∀ z ∈ Set.univ.pi S, g z = 0 := by
  have hfin : ∀ (β : Type _) [Fintype β],
      ∀ {S : β → Set ℂ}, (∀ i, IsOpen (S i)) → (∀ i, IsPreconnected (S i)) →
      ∀ {a b : β → ℝ}, (∀ i, a i < b i) → (∀ i, ∀ t ∈ Ioo (a i) (b i), (t : ℂ) ∈ S i) →
      ∀ {g : (β → ℂ) → E}, DifferentiableOn ℂ g (Set.univ.pi S) →
      (∀ x : β → ℝ, (∀ i, x i ∈ Ioo (a i) (b i)) → g (ofRealVec x) = 0) →
      ∀ z ∈ Set.univ.pi S, g z = 0 := by
    intro β _ S hS_open hS_conn a b hab hI g hg hzero z hz
    let e : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
    let L : (Fin (Fintype.card β) → ℂ) →L[ℂ] (β → ℂ) :=
      ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℂ) (e j)
    let g' : (Fin (Fintype.card β) → ℂ) → E := fun w ↦ g (L w)
    have hg' : DifferentiableOn ℂ g' (Set.univ.pi (S ∘ e.symm)) := by
      intro w hw
      refine (hg (L w) ?_).comp w L.differentiableAt.differentiableWithinAt ?_
      · intro j _; simpa [L] using hw (e j) (mem_univ _)
      · intro u hu j _; simpa [L] using hu (e j) (mem_univ _)
    have hz' : z ∘ e.symm ∈ Set.univ.pi (S ∘ e.symm) := fun i _ ↦ hz (e.symm i) (mem_univ _)
    have hres := eq_zero_on_fin_pi_of_real_slice_zero (Fintype.card β)
      (fun i ↦ hS_open (e.symm i)) (fun i ↦ hS_conn (e.symm i)) (fun i ↦ hab (e.symm i))
      (fun i t ht ↦ hI (e.symm i) t ht) hg' (fun x hx ↦ by
        have hx' : ∀ j, (x ∘ e) j ∈ Ioo (a j) (b j) := fun j ↦ by
          simpa using hx (e j)
        have hLx : L (ofRealVec x) = ofRealVec (x ∘ e) := by ext j; rfl
        rw [show g' (ofRealVec x) = g (L (ofRealVec x)) from rfl, hLx]
        exact hzero (x ∘ e) hx')
      (z ∘ e.symm) hz'
    have hLz : L (z ∘ e.symm) = z := by ext j; simp [L]
    simpa [g', hLz] using hres
  exact @hfin α (Fintype.ofFinite α) S hS_open hS_conn a b hab hI g hg hzero

/-- Real-slice identity theorem on `Dynamics.complexStrip`: if $g$ is complex differentiable on
`complexStrip ι s` ($s > 0$) and vanishes on all real vectors, then $g$ vanishes identically on
`complexStrip ι s`. -/
theorem eq_zero_on_complexStrip_of_real_zero {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {s : ℝ} (hs : 0 < s) {g : (ι → ℂ) → E}
    (hg : DifferentiableOn ℂ g (complexStrip ι s))
    (hzero : ∀ x : ι → ℝ, g (ofRealVec x) = 0) :
    ∀ z ∈ complexStrip ι s, g z = 0 := by
  let S : ι → Set ℂ := fun _ ↦ {w : ℂ | |w.im| < s}
  have hstrip : complexStrip ι s = Set.univ.pi S := by
    ext z; simp [S]
  have hS_open : ∀ i, IsOpen (S i) := fun _ ↦
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : ∀ i, Convex ℝ (S i) := fun _ w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    simp only [S, mem_ofPred_eq] at hw₁ hw₂ ⊢
    have him : (a • w₁ + b • w₂ : ℂ).im = a * w₁.im + b * w₂.im := by
      simp [Complex.real_smul]
    rw [him]
    calc
      |a * w₁.im + b * w₂.im| ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
      _ = a * |w₁.im| + b * |w₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * s + b * s := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hw₂
          · have h1 : a * |w₁.im| < a * s := mul_lt_mul_of_pos_left hw₁ ha'
            have h2 : b * |w₂.im| ≤ b * s := mul_le_mul_of_nonneg_left (le_of_lt hw₂) hb
            linarith
      _ = s := by nlinarith
  rw [hstrip] at hg ⊢
  exact eq_zero_on_pi_of_real_slice_zero hS_open (fun i ↦ (hS_conv i).isPreconnected)
    (a := fun _ ↦ -1) (b := fun _ ↦ 1) (fun _ ↦ by norm_num)
    (fun _ t _ ↦ by simp [S, hs]) hg (fun x _ ↦ hzero x)

end RealSliceIdentity

section Complexification

/-- Local complexification of a real-analytic function $g : (\alpha \to \mathbb{R}) \to \mathbb{R}$
at $x_0$: yields a positive radius $r > 0$, a bound $M \ge 0$, and a complex-analytic function $G$
on $B_{\mathbb{C}}(x_0, r)$ bounded by $M$ that agrees with $g$ on real inputs in the ball. -/
theorem exists_complexification_at {α : Type*} [Fintype α]
    {g : (α → ℝ) → ℝ} {x₀ : α → ℝ} (hg : AnalyticAt ℝ g x₀) :
    ∃ (r M : ℝ) (G : (α → ℂ) → ℂ),
      0 < r ∧ 0 ≤ M ∧
      AnalyticOnNhd ℂ G (Metric.ball (ofRealVec x₀) r) ∧
      (∀ z ∈ Metric.ball (ofRealVec x₀) r, ‖G z‖ ≤ M) ∧
      (∀ x : α → ℝ, x ∈ Metric.ball x₀ r → G (ofRealVec x) = (g x : ℂ)) := by
  obtain ⟨r₀, hr₀, G, hG_an, hG_real, _⟩ := hg.exists_complexification
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcl_sub : Metric.closedBall (ofRealVec x₀) r ⊆ Metric.ball (ofRealVec x₀) r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (ofRealVec x₀) r).exists_bound_of_continuousOn
    (hG_an.continuousOn.mono hcl_sub)
  refine ⟨r, max B 0, G, hr, le_max_right _ _,
    hG_an.mono (Metric.ball_subset_ball (half_le_self hr₀.le)),
    fun z hz ↦ (hB z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _),
    fun x hx ↦ hG_real x (Metric.ball_subset_ball (half_le_self hr₀.le) hx)⟩

private def prodSumCLE (ι 𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ((ι ⊕ ι) → 𝕜) ≃L[𝕜] ((ι → 𝕜) × (ι → 𝕜)) :=
  { toLinearEquiv :=
      { toEquiv := Equiv.sumArrowEquivProdArrow ι ι 𝕜
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_pi fun i ↦ continuous_apply (Sum.inl i)
      · exact continuous_pi fun i ↦ continuous_apply (Sum.inr i)
    continuous_invFun := by
      refine continuous_pi fun s ↦ ?_
      cases s with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr i => exact (continuous_apply i).comp continuous_snd }

private lemma norm_prodSumCLE {ι 𝕜 : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
    (x : (ι ⊕ ι) → 𝕜) :
    ‖prodSumCLE ι 𝕜 x‖ = ‖x‖ := by
  classical
  have hfst : (prodSumCLE ι 𝕜 x).1 = fun i ↦ x (Sum.inl i) := rfl
  have hsnd : (prodSumCLE ι 𝕜 x).2 = fun i ↦ x (Sum.inr i) := rfl
  rw [Prod.norm_def, hfst, hsnd, Pi.norm_def, Pi.norm_def, Pi.norm_def, ← NNReal.coe_max]
  congr 1
  have huniv : (Finset.univ : Finset (ι ⊕ ι)) =
      Finset.univ.image Sum.inl ∪ Finset.univ.image Sum.inr := by
    ext s; cases s <;> simp
  conv_rhs => rw [huniv, Finset.sup_union, Finset.sup_image, Finset.sup_image]
  rfl

private lemma exists_complexification_prod_at {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) × (ι → ℝ) → ℝ} {θ₀ y₀ : ι → ℝ} (hf : AnalyticAt ℝ f (θ₀, y₀)) :
    ∃ (r M : ℝ) (F : (ι → ℂ) × (ι → ℂ) → ℂ),
      0 < r ∧ 0 ≤ M ∧
      AnalyticOnNhd ℂ F (Metric.ball (ofRealVec θ₀, ofRealVec y₀) r) ∧
      (∀ p ∈ Metric.ball (ofRealVec θ₀, ofRealVec y₀) r, ‖F p‖ ≤ M) ∧
      (∀ θ y : ι → ℝ, (θ, y) ∈ Metric.ball (θ₀, y₀) r →
        F (ofRealVec θ, ofRealVec y) = (f (θ, y) : ℂ)) := by
  let eR := prodSumCLE ι ℝ
  let eC := prodSumCLE ι ℂ
  have hcomp : AnalyticAt ℝ (fun x : (ι ⊕ ι) → ℝ ↦ f (eR x)) (eR.symm (θ₀, y₀)) :=
    hf.comp_of_eq (eR.analyticAt (eR.symm (θ₀, y₀))) (eR.apply_symm_apply (θ₀, y₀))
  obtain ⟨r, M, G, hr, hM, hG_an, hG_bd, hG_real⟩ := exists_complexification_at hcomp
  let F : (ι → ℂ) × (ι → ℂ) → ℂ := fun p ↦ G (eC.symm p)
  have heC_ofReal : ∀ p : (ι → ℝ) × (ι → ℝ),
      eC.symm (ofRealVec p.1, ofRealVec p.2) = ofRealVec (eR.symm p) := fun p ↦ by
    ext s; cases s <;> rfl
  have hnorm_symm : ∀ p q : (ι → ℂ) × (ι → ℂ), ‖eC.symm p - eC.symm q‖ = ‖p - q‖ := fun p q ↦ by
    rw [← map_sub, ← norm_prodSumCLE (eC.symm (p - q))]
    simp [eC]
  have hmaps : ∀ p ∈ Metric.ball (ofRealVec θ₀, ofRealVec y₀) r,
      eC.symm p ∈ Metric.ball (ofRealVec (eR.symm (θ₀, y₀))) r := fun p hp ↦ by
    rw [Metric.mem_ball, dist_eq_norm, ← heC_ofReal (θ₀, y₀), hnorm_symm]
    simpa [Metric.mem_ball, dist_eq_norm] using hp
  refine ⟨r, M, F, hr, hM, ?_, ?_, ?_⟩
  · intro p hp
    exact (hG_an (eC.symm p) (hmaps p hp)).comp (eC.symm.analyticAt p)
  · intro p hp
    exact hG_bd (eC.symm p) (hmaps p hp)
  · intro θ y hxy
    have hxy' : eR.symm (θ, y) ∈ Metric.ball (eR.symm (θ₀, y₀)) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub, ← norm_prodSumCLE (eR.symm ((θ, y) - (θ₀, y₀)))]
      simpa [eR, Metric.mem_ball, dist_eq_norm] using hxy
    have h1 := hG_real (eR.symm (θ, y)) hxy'
    simpa [F, heC_ofReal (θ, y)] using h1

private lemma eq_on_inter_real_balls {ι : Type*} [Fintype ι]
    {a₁ a₂ b₁ b₂ : ι → ℝ} {r₁ r₂ : ℝ}
    {F₁ F₂ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (Metric.ball (ofRealVec a₁, ofRealVec b₁) r₁))
    (hF₂ : DifferentiableOn ℂ F₂ (Metric.ball (ofRealVec a₂, ofRealVec b₂) r₂))
    (hreal : ∀ θ y : ι → ℝ,
      (θ, y) ∈ Metric.ball (a₁, b₁) r₁ → (θ, y) ∈ Metric.ball (a₂, b₂) r₂ →
      F₁ (ofRealVec θ, ofRealVec y) = F₂ (ofRealVec θ, ofRealVec y))
    {p : (ι → ℂ) × (ι → ℂ)}
    (hp₁ : p ∈ Metric.ball (ofRealVec a₁, ofRealVec b₁) r₁)
    (hp₂ : p ∈ Metric.ball (ofRealVec a₂, ofRealVec b₂) r₂) :
    F₁ p = F₂ p := by
  let eC := prodSumCLE ι ℂ
  let eR := prodSumCLE ι ℝ
  let c₁ : (ι ⊕ ι) → ℝ := eR.symm (a₁, b₁)
  let c₂ : (ι ⊕ ι) → ℝ := eR.symm (a₂, b₂)
  let S : (ι ⊕ ι) → Set ℂ := fun s ↦
    Metric.ball (c₁ s : ℂ) r₁ ∩ Metric.ball (c₂ s : ℂ) r₂
  let x₀ : (ι ⊕ ι) → ℝ := fun s ↦ ((eC.symm p) s).re
  have hx₀_in : ∀ s : ι ⊕ ι, ‖(x₀ s : ℂ) - (c₁ s : ℂ)‖ < r₁ ∧ ‖(x₀ s : ℂ) - (c₂ s : ℂ)‖ < r₂ := by
    intro s
    have h1 : ‖eC.symm p - ofRealVec c₁‖ < r₁ := by
      have heq : ofRealVec c₁ = eC.symm (ofRealVec a₁, ofRealVec b₁) := by
        ext t; cases t <;> rfl
      rw [heq, ← map_sub, ← norm_prodSumCLE (eC.symm _)]
      simpa [eC, Metric.mem_ball, dist_eq_norm] using hp₁
    have h2 : ‖eC.symm p - ofRealVec c₂‖ < r₂ := by
      have heq : ofRealVec c₂ = eC.symm (ofRealVec a₂, ofRealVec b₂) := by
        ext t; cases t <;> rfl
      rw [heq, ← map_sub, ← norm_prodSumCLE (eC.symm _)]
      simpa [eC, Metric.mem_ball, dist_eq_norm] using hp₂
    have h1s : ‖(eC.symm p) s - (c₁ s : ℂ)‖ < r₁ :=
      (norm_le_pi_norm (eC.symm p - ofRealVec c₁) s).trans_lt h1
    have h2s : ‖(eC.symm p) s - (c₂ s : ℂ)‖ < r₂ :=
      (norm_le_pi_norm (eC.symm p - ofRealVec c₂) s).trans_lt h2
    refine ⟨?_, ?_⟩
    · calc
        ‖(x₀ s : ℂ) - (c₁ s : ℂ)‖ = |((eC.symm p) s - (c₁ s : ℂ)).re| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; simp [x₀]
        _ ≤ ‖(eC.symm p) s - (c₁ s : ℂ)‖ := Complex.abs_re_le_norm _
        _ < r₁ := h1s
    · calc
        ‖(x₀ s : ℂ) - (c₂ s : ℂ)‖ = |((eC.symm p) s - (c₂ s : ℂ)).re| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; simp [x₀]
        _ ≤ ‖(eC.symm p) s - (c₂ s : ℂ)‖ := Complex.abs_re_le_norm _
        _ < r₂ := h2s
  let ε : (ι ⊕ ι) → ℝ := fun s ↦
    min (r₁ - ‖(x₀ s : ℂ) - (c₁ s : ℂ)‖) (r₂ - ‖(x₀ s : ℂ) - (c₂ s : ℂ)‖)
  have hε_pos : ∀ s, 0 < ε s := fun s ↦
    lt_min (sub_pos.mpr (hx₀_in s).1) (sub_pos.mpr (hx₀_in s).2)
  have hI_in : ∀ s, ∀ t ∈ Ioo (x₀ s - ε s) (x₀ s + ε s), (t : ℂ) ∈ S s := by
    intro s t ht
    have hdt : |t - x₀ s| < ε s := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hε₁ : ε s ≤ r₁ - ‖(x₀ s : ℂ) - (c₁ s : ℂ)‖ := min_le_left _ _
    have hε₂ : ε s ≤ r₂ - ‖(x₀ s : ℂ) - (c₂ s : ℂ)‖ := min_le_right _ _
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖(t : ℂ) - (c₁ s : ℂ)‖ ≤ ‖(t : ℂ) - (x₀ s : ℂ)‖ + ‖(x₀ s : ℂ) - (c₁ s : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = |t - x₀ s| + ‖(x₀ s : ℂ) - (c₁ s : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ < ε s + ‖(x₀ s : ℂ) - (c₁ s : ℂ)‖ := add_lt_add_left hdt _
        _ ≤ r₁ := by linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖(t : ℂ) - (c₂ s : ℂ)‖ ≤ ‖(t : ℂ) - (x₀ s : ℂ)‖ + ‖(x₀ s : ℂ) - (c₂ s : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = |t - x₀ s| + ‖(x₀ s : ℂ) - (c₂ s : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ < ε s + ‖(x₀ s : ℂ) - (c₂ s : ℂ)‖ := add_lt_add_left hdt _
        _ ≤ r₂ := by linarith
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hp₁)
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hp₂)
  have heC_c₁ : eC (ofRealVec c₁) = (ofRealVec a₁, ofRealVec b₁) := by
    ext i <;> rfl
  have heC_c₂ : eC (ofRealVec c₂) = (ofRealVec a₂, ofRealVec b₂) := by
    ext i <;> rfl
  have hpi_sub₁ : ∀ w ∈ Set.univ.pi S, eC w ∈ Metric.ball (ofRealVec a₁, ofRealVec b₁) r₁ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, ← heC_c₁, ← map_sub, norm_prodSumCLE,
      pi_norm_lt_iff hr₁_pos]
    intro s
    simpa [Metric.mem_ball, dist_eq_norm] using (hw s (mem_univ _)).1
  have hpi_sub₂ : ∀ w ∈ Set.univ.pi S, eC w ∈ Metric.ball (ofRealVec a₂, ofRealVec b₂) r₂ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, ← heC_c₂, ← map_sub, norm_prodSumCLE,
      pi_norm_lt_iff hr₂_pos]
    intro s
    simpa [Metric.mem_ball, dist_eq_norm] using (hw s (mem_univ _)).2
  have hS_open : ∀ s, IsOpen (S s) := fun s ↦ Metric.isOpen_ball.inter Metric.isOpen_ball
  have hS_conn : ∀ s, IsPreconnected (S s) := fun s ↦
    ((convex_ball (c₁ s : ℂ) r₁).inter (convex_ball (c₂ s : ℂ) r₂)).isPreconnected
  let g : ((ι ⊕ ι) → ℂ) → ℂ := fun w ↦ F₁ (eC w) - F₂ (eC w)
  have hg_diff : DifferentiableOn ℂ g (Set.univ.pi S) := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun u ↦ F₁ (eC u)) w :=
      (hF₁.differentiableAt (Metric.isOpen_ball.mem_nhds (hpi_sub₁ w hw))).comp w
        eC.differentiableAt
    have h2 : DifferentiableAt ℂ (fun u ↦ F₂ (eC u)) w :=
      (hF₂.differentiableAt (Metric.isOpen_ball.mem_nhds (hpi_sub₂ w hw))).comp w
        eC.differentiableAt
    exact (h1.sub h2).differentiableWithinAt
  have hg_real : ∀ x : (ι ⊕ ι) → ℝ,
      (∀ s, x s ∈ Ioo (x₀ s - ε s) (x₀ s + ε s)) → g (ofRealVec x) = 0 := by
    intro x hx
    have hx_mem : ofRealVec x ∈ Set.univ.pi S := fun s _ ↦ hI_in s (x s) (hx s)
    have h1 := hpi_sub₁ (ofRealVec x) hx_mem
    have h2 := hpi_sub₂ (ofRealVec x) hx_mem
    have heC_real : eC (ofRealVec x) = (ofRealVec (eR x).1, ofRealVec (eR x).2) := by
      ext i <;> rfl
    have hball₁ : eR x ∈ Metric.ball (a₁, b₁) r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      rw [heC_real, Metric.mem_ball, dist_eq_norm, Prod.norm_def] at h1
      simpa [← ofRealVec_sub] using h1
    have hball₂ : eR x ∈ Metric.ball (a₂, b₂) r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      rw [heC_real, Metric.mem_ball, dist_eq_norm, Prod.norm_def] at h2
      simpa [← ofRealVec_sub] using h2
    have heq := hreal (eR x).1 (eR x).2 hball₁ hball₂
    simp only [g, heC_real, heq, sub_self]
  have hp_mem : eC.symm p ∈ Set.univ.pi S := by
    intro s _
    have h1 : ‖eC.symm p - ofRealVec c₁‖ < r₁ := by
      have heq : ofRealVec c₁ = eC.symm (ofRealVec a₁, ofRealVec b₁) := by
        ext t; cases t <;> rfl
      rw [heq, ← map_sub, ← norm_prodSumCLE (eC.symm _)]
      simpa [eC, Metric.mem_ball, dist_eq_norm] using hp₁
    have h2 : ‖eC.symm p - ofRealVec c₂‖ < r₂ := by
      have heq : ofRealVec c₂ = eC.symm (ofRealVec a₂, ofRealVec b₂) := by
        ext t; cases t <;> rfl
      rw [heq, ← map_sub, ← norm_prodSumCLE (eC.symm _)]
      simpa [eC, Metric.mem_ball, dist_eq_norm] using hp₂
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_le_pi_norm (eC.symm p - ofRealVec c₁) s).trans_lt h1
    · rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_le_pi_norm (eC.symm p - ofRealVec c₂) s).trans_lt h2
  have hzero := eq_zero_on_pi_of_real_slice_zero hS_open hS_conn
    (a := fun s ↦ x₀ s - ε s) (b := fun s ↦ x₀ s + ε s)
    (fun s ↦ by linarith [hε_pos s]) hI_in hg_diff hg_real (eC.symm p) hp_mem
  have hsub : F₁ p - F₂ p = 0 := by simpa [g] using hzero
  exact sub_eq_zero.mp hsub

/-- Uniform periodic complexification of a real-analytic angle-periodic function on
$\mathbb{R}^\iota \times B(y_0, r_D)$ onto `complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r`. -/
theorem exists_periodic_strip_complexification {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) × (ι → ℝ) → ℝ} {y₀ : ι → ℝ} {rD : ℝ} (hrD : 0 < rD)
    (hf_per : ∀ θ y : ι → ℝ, y ∈ Metric.ball y₀ rD → ∀ k : ι → ℤ,
      f (θ + fun i ↦ 2 * Real.pi * (k i : ℝ), y) = f (θ, y))
    (hf_an : ∀ θ : ι → ℝ, AnalyticAt ℝ f (θ, y₀)) :
    ∃ (s r M : ℝ) (F : (ι → ℂ) × (ι → ℂ) → ℂ),
      0 < s ∧ 0 < r ∧ r ≤ rD ∧ 0 ≤ M ∧
      AnalyticOnNhd ℂ F (complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r) ∧
      (∀ p ∈ complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r, ‖F p‖ ≤ M) ∧
      (∀ θ ∈ complexStrip ι s, ∀ y ∈ Metric.ball (ofRealVec y₀) r, ∀ k : ι → ℤ,
        F (θ + twoPiLatticeComplex k, y) = F (θ, y)) ∧
      (∀ θ : ι → ℝ, ∀ y ∈ Metric.ball y₀ r,
        F (ofRealVec θ, ofRealVec y) = (f (θ, y) : ℂ)) := by
  classical
  have hloc : ∀ θ₀ : ι → ℝ, ∃ (r M : ℝ) (G : (ι → ℂ) × (ι → ℂ) → ℂ),
      0 < r ∧ 0 ≤ M ∧
      AnalyticOnNhd ℂ G (Metric.ball (ofRealVec θ₀, ofRealVec y₀) r) ∧
      (∀ p ∈ Metric.ball (ofRealVec θ₀, ofRealVec y₀) r, ‖G p‖ ≤ M) ∧
      (∀ θ y : ι → ℝ, (θ, y) ∈ Metric.ball (θ₀, y₀) r →
        G (ofRealVec θ, ofRealVec y) = (f (θ, y) : ℂ)) :=
    fun θ₀ ↦ exists_complexification_prod_at (hf_an θ₀)
  choose rLoc MLoc FLoc hrLoc hMLoc hFLoc_an hFLoc_bd hFLoc_real using hloc
  let rad : (ι → ℝ) → ℝ := fun θ₀ ↦ min (rLoc θ₀) rD
  have hrad_pos : ∀ θ₀, 0 < rad θ₀ := fun θ₀ ↦ lt_min (hrLoc θ₀) hrD
  have hrad_le_rLoc : ∀ θ₀, rad θ₀ ≤ rLoc θ₀ := fun θ₀ ↦ min_le_left _ _
  have hrad_le_rD : ∀ θ₀, rad θ₀ ≤ rD := fun θ₀ ↦ min_le_right _ _
  let K : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) (2 * Real.pi)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_cover : K ⊆ ⋃ θ₀ : ι → ℝ, Metric.ball θ₀ (rad θ₀ / 2) := fun θ _ ↦
    mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (half_pos (hrad_pos θ))⟩
  obtain ⟨T, hT_cov⟩ := hK_compact.elim_finite_subcover
    (fun θ₀ ↦ Metric.ball θ₀ (rad θ₀ / 2)) (fun _ ↦ Metric.isOpen_ball) hK_cover
  have h0K : (0 : ι → ℝ) ∈ K := fun _ _ ↦ ⟨le_rfl, by positivity⟩
  have hT_ne : T.Nonempty := by
    have h0 := hT_cov h0K
    simp only [mem_iUnion] at h0
    obtain ⟨θ₀, hθ₀T, _⟩ := h0
    exact ⟨θ₀, hθ₀T⟩
  let ρ : ℝ := min rD (T.inf' hT_ne fun θ₀ ↦ rad θ₀ / 2)
  have hρ_pos : 0 < ρ := by
    refine lt_min hrD ?_
    rw [Finset.lt_inf'_iff]
    exact fun θ₀ _ ↦ half_pos (hrad_pos θ₀)
  have hρ_le_rD : ρ ≤ rD := min_le_left _ _
  have hρ_le_rad : ∀ θ₀ ∈ T, ρ ≤ rad θ₀ / 2 := fun θ₀ hθ₀ ↦
    (min_le_right _ _).trans (Finset.inf'_le (fun θ ↦ rad θ / 2) hθ₀)
  let s : ℝ := ρ / 2
  let r : ℝ := ρ / 2
  have hs_pos : 0 < s := half_pos hρ_pos
  have hr_pos : 0 < r := half_pos hρ_pos
  have hr_le_rD : r ≤ rD := (half_le_self hρ_pos.le).trans hρ_le_rD
  let M : ℝ := ∑ θ₀ ∈ T, MLoc θ₀
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun θ₀ _ ↦ hMLoc θ₀
  have hMLoc_le : ∀ θ₀ ∈ T, MLoc θ₀ ≤ M := fun θ₀ hθ₀ ↦
    Finset.single_le_sum (fun θ _ ↦ hMLoc θ) hθ₀
  let ValidChart (p : (ι → ℂ) × (ι → ℂ)) (c : (ι → ℝ) × (ι → ℤ)) : Prop :=
    c.1 ∈ T ∧ (p.1 - twoPiLatticeComplex c.2, p.2) ∈
      Metric.ball (ofRealVec c.1, ofRealVec y₀) (rad c.1)
  have hex_chart : ∀ p ∈ complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r,
      ∃ c : (ι → ℝ) × (ι → ℤ), ValidChart p c := by
    intro ⟨θ, y⟩ ⟨hθ, hy⟩
    let k : ι → ℤ := fun i ↦ ⌊(θ i).re / (2 * Real.pi)⌋
    let θ' : ι → ℂ := θ - twoPiLatticeComplex k
    let x : ι → ℝ := fun i ↦ (θ' i).re
    have hx_mem_K : x ∈ K := by
      intro i _
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hxi : x i = (θ i).re - 2 * Real.pi * (k i : ℝ) := by
        simp [x, θ', twoPiLatticeComplex_apply]
      rw [hxi]
      have hfl_le : (k i : ℝ) ≤ (θ i).re / (2 * Real.pi) := Int.floor_le _
      have hlt_fl : (θ i).re / (2 * Real.pi) < (k i : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : 2 * Real.pi * (k i : ℝ) ≤ (θ i).re := (le_div_iff₀' h2pi).mp hfl_le
      have h2 : (θ i).re < 2 * Real.pi * ((k i : ℝ) + 1) := (div_lt_iff₀' h2pi).mp hlt_fl
      exact ⟨by linarith, by linarith⟩
    have hx_cov := hT_cov hx_mem_K
    simp only [mem_iUnion] at hx_cov
    obtain ⟨θ₀, hθ₀T, hx_ball⟩ := hx_cov
    refine ⟨(θ₀, k), hθ₀T, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, pi_norm_lt_iff (hrad_pos θ₀)]
      intro i
      have hdecomp : θ' i - (θ₀ i : ℂ) =
          (((x i - θ₀ i : ℝ) : ℂ)) + ((θ' i).im : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [x]
        · simp
      have hre_lt : |x i - θ₀ i| < rad θ₀ / 2 := by
        have hx_norm : ‖x - θ₀‖ < rad θ₀ / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
        have hi := (norm_le_pi_norm (x - θ₀) i).trans_lt hx_norm
        simpa [Real.norm_eq_abs] using hi
      have him_lt : |(θ' i).im| < s := by
        have him_eq : (θ' i).im = (θ i).im := by simp [θ', twoPiLatticeComplex_apply]
        rw [him_eq]
        exact hθ i
      have hs_le : s ≤ rad θ₀ / 4 := by
        have hρ := hρ_le_rad θ₀ hθ₀T
        dsimp [s]
        linarith
      calc
        ‖θ' i - (θ₀ i : ℂ)‖ = ‖((x i - θ₀ i : ℝ) : ℂ) + ((θ' i).im : ℂ) * Complex.I‖ := by
          rw [hdecomp]
        _ ≤ ‖((x i - θ₀ i : ℝ) : ℂ)‖ + ‖((θ' i).im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x i - θ₀ i| + |(θ' i).im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
        _ < rad θ₀ / 2 + s := add_lt_add hre_lt him_lt
        _ ≤ rad θ₀ / 2 + rad θ₀ / 4 := by linarith
        _ < rad θ₀ := by linarith [hrad_pos θ₀]
    · have hr_lt : r < rad θ₀ := by
        have hρ := hρ_le_rad θ₀ hθ₀T
        dsimp [r]
        linarith [hrad_pos θ₀]
      exact (Metric.mem_ball.mp hy).trans hr_lt
  have hagree : ∀ p : (ι → ℂ) × (ι → ℂ), ∀ c₁ c₂ : (ι → ℝ) × (ι → ℤ),
      ValidChart p c₁ → ValidChart p c₂ →
      FLoc c₁.1 (p.1 - twoPiLatticeComplex c₁.2, p.2) =
        FLoc c₂.1 (p.1 - twoPiLatticeComplex c₂.2, p.2) := by
    intro p ⟨θ₁, k₁⟩ ⟨θ₂, k₂⟩ ⟨_, h1⟩ ⟨_, h2⟩
    let sh₁ : ι → ℝ := fun i ↦ 2 * Real.pi * (k₁ i : ℝ)
    let sh₂ : ι → ℝ := fun i ↦ 2 * Real.pi * (k₂ i : ℝ)
    let G₁ : (ι → ℂ) × (ι → ℂ) → ℂ := fun q ↦ FLoc θ₁ (q.1 - twoPiLatticeComplex k₁, q.2)
    let G₂ : (ι → ℂ) × (ι → ℂ) → ℂ := fun q ↦ FLoc θ₂ (q.1 - twoPiLatticeComplex k₂, q.2)
    have hsh₁_eq : ofRealVec sh₁ = twoPiLatticeComplex k₁ := by ext i; rfl
    have hsh₂_eq : ofRealVec sh₂ = twoPiLatticeComplex k₂ := by ext i; rfl
    have hball_shift : ∀ (θc : ι → ℝ) (kc : ι → ℤ) (q : (ι → ℂ) × (ι → ℂ)),
        q ∈ Metric.ball (ofRealVec (θc + fun i ↦ 2 * Real.pi * (kc i : ℝ)), ofRealVec y₀)
            (rad θc) ↔
          (q.1 - twoPiLatticeComplex kc, q.2) ∈
            Metric.ball (ofRealVec θc, ofRealVec y₀) (rad θc) := by
      intro θc kc q
      simp only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
        ofRealVec_add]
      have hsub_eq : q.1 - (ofRealVec θc + ofRealVec (fun i ↦ 2 * Real.pi * (kc i : ℝ))) =
          (q.1 - twoPiLatticeComplex kc) - ofRealVec θc := by
        ext i; simp [twoPiLatticeComplex_apply]; ring
      rw [hsub_eq]
    have hG₁_diff : DifferentiableOn ℂ G₁
        (Metric.ball (ofRealVec (θ₁ + sh₁), ofRealVec y₀) (rad θ₁)) := by
      intro q hq
      have hq' := (hball_shift θ₁ k₁ q).mp hq
      have hq'' : (q.1 - twoPiLatticeComplex k₁, q.2) ∈
          Metric.ball (ofRealVec θ₁, ofRealVec y₀) (rLoc θ₁) :=
        Metric.ball_subset_ball (hrad_le_rLoc θ₁) hq'
      have hFdiff := (hFLoc_an θ₁ _ hq'').differentiableAt
      have hmap : DifferentiableAt ℂ (fun u : (ι → ℂ) × (ι → ℂ) ↦
          (u.1 - twoPiLatticeComplex k₁, u.2)) q :=
        (differentiableAt_fst.sub (differentiableAt_const _)).prodMk differentiableAt_snd
      exact (hFdiff.comp q hmap).differentiableWithinAt
    have hG₂_diff : DifferentiableOn ℂ G₂
        (Metric.ball (ofRealVec (θ₂ + sh₂), ofRealVec y₀) (rad θ₂)) := by
      intro q hq
      have hq' := (hball_shift θ₂ k₂ q).mp hq
      have hq'' : (q.1 - twoPiLatticeComplex k₂, q.2) ∈
          Metric.ball (ofRealVec θ₂, ofRealVec y₀) (rLoc θ₂) :=
        Metric.ball_subset_ball (hrad_le_rLoc θ₂) hq'
      have hFdiff := (hFLoc_an θ₂ _ hq'').differentiableAt
      have hmap : DifferentiableAt ℂ (fun u : (ι → ℂ) × (ι → ℂ) ↦
          (u.1 - twoPiLatticeComplex k₂, u.2)) q :=
        (differentiableAt_fst.sub (differentiableAt_const _)).prodMk differentiableAt_snd
      exact (hFdiff.comp q hmap).differentiableWithinAt
    have hreal : ∀ θ y : ι → ℝ,
        (θ, y) ∈ Metric.ball (θ₁ + sh₁, y₀) (rad θ₁) →
        (θ, y) ∈ Metric.ball (θ₂ + sh₂, y₀) (rad θ₂) →
        G₁ (ofRealVec θ, ofRealVec y) = G₂ (ofRealVec θ, ofRealVec y) := by
      intro θ y hxy₁ hxy₂
      have hy_rD : y ∈ Metric.ball y₀ rD := by
        have h1' : dist y y₀ < rad θ₁ := (max_lt_iff.mp (by
          simpa [Metric.mem_ball, Prod.dist_eq] using hxy₁)).2
        exact Metric.mem_ball.mpr (h1'.trans_le (hrad_le_rD θ₁))
      have hsub₁ : (θ - sh₁, y) ∈ Metric.ball (θ₁, y₀) (rLoc θ₁) := by
        have h1' := Metric.ball_subset_ball (hrad_le_rLoc θ₁) hxy₁
        simp only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
          at h1' ⊢
        have heq : θ - sh₁ - θ₁ = θ - (θ₁ + sh₁) := by abel
        simpa [heq] using h1'
      have hsub₂ : (θ - sh₂, y) ∈ Metric.ball (θ₂, y₀) (rLoc θ₂) := by
        have h2' := Metric.ball_subset_ball (hrad_le_rLoc θ₂) hxy₂
        simp only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
          at h2' ⊢
        have heq : θ - sh₂ - θ₂ = θ - (θ₂ + sh₂) := by abel
        simpa [heq] using h2'
      have hval₁ : G₁ (ofRealVec θ, ofRealVec y) = (f (θ, y) : ℂ) := by
        have heq : ofRealVec θ - twoPiLatticeComplex k₁ = ofRealVec (θ - sh₁) := by
          rw [← hsh₁_eq, ← ofRealVec_sub]
        dsimp [G₁]
        rw [heq, hFLoc_real θ₁ (θ - sh₁) y hsub₁]
        have hper := hf_per (θ - sh₁) y hy_rD k₁
        have hadd : (θ - sh₁) + sh₁ = θ := sub_add_cancel θ sh₁
        simpa [sh₁, hadd] using congrArg (fun a : ℝ ↦ (a : ℂ)) hper.symm
      have hval₂ : G₂ (ofRealVec θ, ofRealVec y) = (f (θ, y) : ℂ) := by
        have heq : ofRealVec θ - twoPiLatticeComplex k₂ = ofRealVec (θ - sh₂) := by
          rw [← hsh₂_eq, ← ofRealVec_sub]
        dsimp [G₂]
        rw [heq, hFLoc_real θ₂ (θ - sh₂) y hsub₂]
        have hper := hf_per (θ - sh₂) y hy_rD k₂
        have hadd : (θ - sh₂) + sh₂ = θ := sub_add_cancel θ sh₂
        simpa [sh₂, hadd] using congrArg (fun a : ℝ ↦ (a : ℂ)) hper.symm
      rw [hval₁, hval₂]
    exact eq_on_inter_real_balls hG₁_diff hG₂_diff hreal
      ((hball_shift θ₁ k₁ p).mpr h1) ((hball_shift θ₂ k₂ p).mpr h2)
  let F : (ι → ℂ) × (ι → ℂ) → ℂ := fun p ↦
    if h : ∃ c : (ι → ℝ) × (ι → ℤ), ValidChart p c then
      FLoc (Classical.choose h).1 (p.1 - twoPiLatticeComplex (Classical.choose h).2, p.2)
    else 0
  have hF_eq : ∀ p c, ValidChart p c → F p = FLoc c.1 (p.1 - twoPiLatticeComplex c.2, p.2) := by
    intro p c hc
    have hex : ∃ c', ValidChart p c' := ⟨c, hc⟩
    simp only [F, hex, ↓reduceDIte]
    exact hagree p (Classical.choose hex) c (Classical.choose_spec hex) hc
  refine ⟨s, r, M, F, hs_pos, hr_pos, hr_le_rD, hM_nonneg, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨θ₀, k⟩, hchart⟩ := hex_chart p hp
    let U : Set ((ι → ℂ) × (ι → ℂ)) :=
      {q | (q.1 - twoPiLatticeComplex k, q.2) ∈
        Metric.ball (ofRealVec θ₀, ofRealVec y₀) (rad θ₀)}
    have hU_open : IsOpen U := by
      refine Metric.isOpen_ball.preimage ?_
      exact (continuous_fst.sub continuous_const).prodMk continuous_snd
    have hpU : p ∈ U := hchart.2
    have hG_an : AnalyticAt ℂ (fun q : (ι → ℂ) × (ι → ℂ) ↦
        FLoc θ₀ (q.1 - twoPiLatticeComplex k, q.2)) p := by
      have hp_rLoc : (p.1 - twoPiLatticeComplex k, p.2) ∈
          Metric.ball (ofRealVec θ₀, ofRealVec y₀) (rLoc θ₀) :=
        Metric.ball_subset_ball (hrad_le_rLoc θ₀) hchart.2
      have hmap : AnalyticAt ℂ (fun q : (ι → ℂ) × (ι → ℂ) ↦
          (q.1 - twoPiLatticeComplex k, q.2)) p :=
        ((ContinuousLinearMap.fst ℂ (ι → ℂ) (ι → ℂ)).analyticAt p |>.sub analyticAt_const).prod
          ((ContinuousLinearMap.snd ℂ (ι → ℂ) (ι → ℂ)).analyticAt p)
      exact (hFLoc_an θ₀ _ hp_rLoc).comp_of_eq hmap rfl
    refine hG_an.congr ?_
    filter_upwards [hU_open.mem_nhds hpU] with q hq
    exact (hF_eq q (θ₀, k) ⟨hchart.1, hq⟩).symm
  · intro p hp
    obtain ⟨c, hc⟩ := hex_chart p hp
    rw [hF_eq p c hc]
    exact (hFLoc_bd c.1 _ (Metric.ball_subset_ball (hrad_le_rLoc c.1) hc.2)).trans
      (hMLoc_le c.1 hc.1)
  · intro θ hθ y hy m
    obtain ⟨⟨θ₀, k⟩, hchart⟩ := hex_chart (θ, y) ⟨hθ, hy⟩
    have hshift_eq : (θ + twoPiLatticeComplex m) - twoPiLatticeComplex (k + m) =
        θ - twoPiLatticeComplex k := by
      rw [twoPiLatticeComplex_add]; abel
    have hchart' : ValidChart (θ + twoPiLatticeComplex m, y) (θ₀, k + m) := by
      refine ⟨hchart.1, ?_⟩
      simpa [hshift_eq] using hchart.2
    rw [hF_eq (θ + twoPiLatticeComplex m, y) (θ₀, k + m) hchart',
      hF_eq (θ, y) (θ₀, k) hchart, hshift_eq]
  · intro θ y hy
    have hmem : (ofRealVec θ, ofRealVec y) ∈
        complexStrip ι s ×ˢ Metric.ball (ofRealVec y₀) r := by
      refine ⟨ofRealVec_mem_complexStrip hs_pos θ, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← ofRealVec_sub, norm_ofRealVec]
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    obtain ⟨⟨θ₀, k⟩, hchart⟩ := hex_chart (ofRealVec θ, ofRealVec y) hmem
    rw [hF_eq _ (θ₀, k) hchart]
    let sh : ι → ℝ := fun i ↦ 2 * Real.pi * (k i : ℝ)
    have heq : ofRealVec θ - twoPiLatticeComplex k = ofRealVec (θ - sh) := by
      ext i; simp [sh, twoPiLatticeComplex_apply]
    have hreal_ball : (θ - sh, y) ∈ Metric.ball (θ₀, y₀) (rLoc θ₀) := by
      have h1 := Metric.ball_subset_ball (hrad_le_rLoc θ₀) hchart.2
      rw [heq, Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm,
        ← ofRealVec_sub, ← ofRealVec_sub, norm_ofRealVec, norm_ofRealVec] at h1
      simpa [Metric.mem_ball, Prod.dist_eq, dist_eq_norm] using h1
    rw [heq, hFLoc_real θ₀ (θ - sh) y hreal_ball]
    have hy_rD : y ∈ Metric.ball y₀ rD := Metric.ball_subset_ball hr_le_rD hy
    have hper := hf_per (θ - sh) y hy_rD k
    have hadd : (θ - sh) + sh = θ := sub_add_cancel θ sh
    simpa [sh, hadd] using congrArg (fun a : ℝ ↦ (a : ℂ)) hper.symm

end Complexification

end Dynamics
