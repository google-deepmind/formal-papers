module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ContinuousRepresentative
public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorDensity
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Sharpness and Non-Vacuity Counterexamples for Elliptic Boundary Continuity

This module establishes the joint non-vacuity of the Stampacchia--De Giorgi--Nash--Moser boundary
continuity hypotheses and the independent necessity of both uniform exterior measure density and
supercritical source integrability $r > n / 2$ for global uniform bounds up to the boundary:

1. **Nontrivial positive witness ( (a))**: on the planar
   unit disk $B_1(0) \subseteq \mathbb{R}^2$ with $a \equiv I_2$, $c \equiv 1$, and $f \equiv 1 \in
   L^2(B_1(0))$ (more generally on any open ball $B_R(c_0) \subseteq \mathbb{R}^\iota$ in low
   dimensions $|\iota| < 4$), all geometric, ellipticity, reaction, and supercritical $L^2$
   integrability hypotheses hold simultaneously, the homogeneous Dirichlet problem admits a unique
   nonzero weak solution $u \in W_0^{1,2}$, and every continuous zero-boundary representative of
   $u$ has strictly positive closure supremum norm $\|u_{\mathrm{cont}}\|_{C(\overline{\Omega})} >
   0$.
2. **Necessity of exterior measure density ( (b))**: on
   the three-dimensional punctured unit ball $\Omega = B_1(0) \setminus \{0\} \subseteq
   \mathbb{R}^3$ (and in every dimension $|\iota| \ge 3$), $\Omega$ is bounded and open with $0 \in
   \partial\Omega$ failing exterior measure density, yet capacity vanishing of $\{0\}$ places the
   smooth radial bump restriction $u = \varphi|_\Omega$ inside $W_0^{1,2}(\Omega)$ as a weak
   Dirichlet solution of $-\Delta u = f$ with $f = -\Delta \varphi \in L^\infty(\Omega) \cap
   \bigcap_{r} L^r(\Omega)$ admitting no continuous zero-boundary representative on
   $\overline{\Omega}$.
3. **Necessity of supercritical integrability $r > n / 2$
   ( (c))**: in every dimension $n = |\iota| \ge 1$ and
   for every subcritical exponent $0 < r < n / 2$ (including $1 \le r < n / 2$), rescaling a smooth
   compactly supported bump $\varphi_\varepsilon(x) = \varphi_0(x / \varepsilon)$ on $B_1(0)$
   forces $\|-\Delta \varphi_\varepsilon\|_{L^r(B_1(0))} = \varepsilon^{n/r - 2}
   \|-\Delta \varphi_0\|_{L^r(\mathbb{R}^n)} \to 0$ as $\varepsilon \downarrow 0$ while
   $\|\varphi_\varepsilon\|_{C(\overline{B_1(0)})} \ge 1$, ruling out any uniform
   $L^r \to C(\overline{B_1(0)})$ a priori estimate even across smooth compactly supported Poisson
   solutions.

## Main declarations

* `TauCeti.PDE.existsUnique_dirichlet_witness_ball_of_card_lt_four`,
  `TauCeti.PDE.existsUnique_dirichlet_witness_unitDisk2D`:
  joint non-vacuity and strictly positive `closureSupNorm` witness for the homogeneous Dirichlet
  problem on low-dimensional Euclidean balls and on the planar unit disk $B_1(0) \subseteq
  \mathbb{R}^2$.
* `TauCeti.PDE.exists_puncturedBall_not_exists_isContinuousRepresentative_of_three_le_card`,
  `TauCeti.PDE.exists_puncturedBall3D_not_exists_isContinuousRepresentative`:
  punctured-ball Poisson weak Dirichlet solution in $W_0^{1,2}(B_1(0) \setminus \{0\})$ with
  $L^\infty$ (and arbitrary $L^r$) source admitting no continuous zero-boundary representative in
  dimensions $|\iota| \ge 3$ and specifically in $\mathbb{R}^3$.
* `TauCeti.PDE.not_exists_closureSupNorm_le_of_two_mul_lt_card_testFunction`,
  `TauCeti.PDE.not_exists_closureSupNorm_le_of_two_mul_lt_card`,
  `TauCeti.PDE.not_exists_closureSupNorm_le_of_one_le_of_two_mul_lt_card_testFunction`,
  `TauCeti.PDE.not_exists_closureSupNorm_le_of_one_le_of_two_mul_lt_card`:
  impossibility of uniform $L^r(B_1(0)) \to C(\overline{B_1(0)})$ bounds for smooth compactly
  supported and $W_0^{1,2}(B_1(0))$ Poisson solutions whenever $0 < r$ (or $1 \le r$) and
  $2 r < |\iota|$.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

/-! ### 1. Nontrivial Positive Witness on Low-Dimensional Balls and the Planar Unit Disk -/

section PositiveWitness

/-- On any nonempty open set, a weak Dirichlet solution against constant forcing `1` is nonzero:
testing against a nonnegative smooth bump supported in the domain yields a strictly positive right
integral. -/
private lemma ne_zero_of_forall_energyFormH1_eq_const_one
    {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {u : W1p0 mu Omega 2}
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hsol : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, (1 : ℝ) * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    u ≠ 0 := by
  intro hu0
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨g, hgs, hgc, hg, hgr, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Omega.isOpen.mem_nhds hx₀)
  let φ : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  let vφ : W1p0 mu Omega 2 :=
    ⟨W1p.ofTestFunctionₗ mu Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hv : energyFormH1 a b c (u : W1p mu Omega 2) (vφ : W1p mu Omega 2) = 0 := by
    rw [hu0, Submodule.coe_zero, energyFormH1_zero_left]
  have hint_eq : ∫ x in Omega, (1 : ℝ) * W1p.value (vφ : W1p mu Omega 2) x ∂mu =
      ∫ x, g x ∂mu := by
    calc ∫ x in Omega, (1 : ℝ) * W1p.value (vφ : W1p mu Omega 2) x ∂mu
        = ∫ x in Omega, g x ∂mu := by
          refine integral_congr_ae ?_
          filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega)
            (p := 2) φ] with x hx
          rw [one_mul]
          exact hx
      _ = ∫ x, g x ∂mu := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)
  have hcont : Continuous g := hg.continuous
  have hint : Integrable g mu := hcont.integrable_of_hasCompactSupport hgc
  have hpos : 0 < ∫ x, g x ∂mu :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ (hgr (mem_range_self x)).1) hint).2
      (hcont.isOpen_support.measure_pos mu ⟨x₀, Function.mem_support.2 (by linarith)⟩)
  have heq := hsol vφ
  rw [hv, hint_eq] at heq
  linarith

/-- On a bounded open set, every continuous zero-boundary representative of a nonzero element of
`W^{1,2}_0(Ω, μ)` has strictly positive `closureSupNorm`. -/
private lemma closureSupNorm_pos_of_ne_zero
    {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {u : W1p0 mu Omega 2} (hu : u ≠ 0)
    {uc : EuclideanSpace ℝ ι → ℝ} (huc : W1p0.IsContinuousRepresentative u uc) :
    0 < closureSupNorm (Omega : Set (EuclideanSpace ℝ ι)) uc := by
  by_contra hle
  push Not at hle
  have hnorm0 : closureSupNorm (Omega : Set (EuclideanSpace ℝ ι)) uc = 0 :=
    le_antisymm hle (closureSupNorm_nonneg _ _)
  obtain ⟨_, huc_compl, huc_ae⟩ := (W1p0.isContinuousRepresentative_iff).mp huc
  have huc0 : uc = 0 := by
    have hbdd : BddAbove ((fun x ↦ |uc x|) '' closure (Omega : Set (EuclideanSpace ℝ ι))) :=
      hb.isCompact_closure.bddAbove_image huc.continuous.abs.continuousOn
    funext x
    by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · exact abs_nonpos_iff.1 ((abs_le_closureSupNorm hbdd (subset_closure hx)).trans_eq hnorm0)
    · exact huc_compl x hx
  have hae0 : (W1p.value (u : W1p mu Omega 2) : EuclideanSpace ℝ ι → ℝ) =ᵐ[
      mu.restrict Omega] 0 := by
    have h1 := huc_ae.symm
    rw [huc0] at h1
    exact h1
  have hval0 : W1p.value (u : W1p mu Omega 2) = 0 :=
    Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 (mu.restrict Omega)).symm)
  have hu_coe0 : (u : W1p mu Omega 2) = 0 :=
    W1p.ext_value (hval0.trans (map_zero (W1p.value : W1p mu Omega 2 →L[ℝ] _)).symm)
  exact hu (Subtype.ext hu_coe0)

/-- Joint non-vacuity witness on open Euclidean balls $B_R(c_0) \subseteq \mathbb{R}^\iota$ in
dimensions $1 \le |\iota| < 4$: for $a \equiv I$, $c \equiv 1$, and $f \equiv 1$, boundedness,
uniform exterior measure density, $(1, 1)$-uniform ellipticity, reaction bounds $0 \le c \le 1$,
and supercritical integrability $f \in L^2$ with $|\iota| < 2 \cdot 2$ all hold simultaneously,
there exists a unique weak Dirichlet solution $u \in W_0^{1,2}(B_R(c_0), \mu)$, $u \ne 0$, and
every continuous zero-boundary representative of $u$ has strictly positive `closureSupNorm`. -/
theorem existsUnique_dirichlet_witness_ball_of_card_lt_four
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι) := by volume_tac) [mu.IsAddHaarMeasure]
    (c₀ : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 < R)
    (hcard : (Fintype.card ι : ℝ) < 2 * (2 : ℝ≥0)) :
    let Omega : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball c₀ R, Metric.isOpen_ball⟩
    Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) ∧
      (∃ θ₀ R₀ : ℝ,
        HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀) ∧
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι))
        (fun _ ↦ (1 : Matrix ι ι ℝ)) 1 1 ∧
      AEStronglyMeasurable (fun _ : EuclideanSpace ℝ ι ↦ (1 : Matrix ι ι ℝ))
        (mu.restrict Omega) ∧
      AEStronglyMeasurable (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
        (mu.restrict Omega) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        0 ≤ ((fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) x) ∧
          ‖((fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) x)‖ ≤ 1) ∧
      MemLp (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) 2 (mu.restrict Omega) ∧
      (Fintype.card ι : ℝ) < 2 * (2 : ℝ≥0) ∧
      ∃! u : W1p0 mu Omega 2,
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
            (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, (1 : ℝ) * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        u ≠ 0 ∧
        ∀ uc : EuclideanSpace ℝ ι → ℝ,
          W1p0.IsContinuousRepresentative u uc →
            0 < closureSupNorm (Omega : Set (EuclideanSpace ℝ ι)) uc := by
  intro Omega
  have hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) := Metric.isBounded_ball
  have hext : ∃ θ₀ R₀ : ℝ,
      HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀ :=
    exists_hasExteriorMeasureDensity_ball c₀ hR mu
  have hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι))
      (fun _ ↦ (1 : Matrix ι ι ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one_one _
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hf_mem : MemLp (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) ((2 : ℝ≥0) : ℝ≥0∞)
      (mu.restrict Omega) := memLp_const 1
  have hrn : (Fintype.card ι : ℝ) * (2 - (2 : ℝ≥0)) < 2 * (2 : ℝ≥0) := by norm_num
  obtain ⟨u, hu_sol, hu_uniq⟩ :=
    hell.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp (r := 2)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (gamma := 1) (fun _ _ ↦ by simp) (fun _ _ ↦ zero_le_one)
      hb.measure_lt_top.ne one_lt_two hrn hf_mem
  have hu_ne : u ≠ 0 :=
    ne_zero_of_forall_energyFormH1_eq_const_one ⟨c₀, Metric.mem_ball_self hR⟩ hu_sol
  exact ⟨hb, hext, hell, aestronglyMeasurable_const, aestronglyMeasurable_const,
    fun _ _ ↦ ⟨zero_le_one, by simp⟩, memLp_const 1, hcard,
    u, ⟨hu_sol, hu_ne, fun _ ↦ closureSupNorm_pos_of_ne_zero hb hu_ne⟩,
    fun w hw ↦ hu_uniq w hw.1⟩

/-- Nontrivial positive witness on the planar unit disk $\Omega = B_1(0) \subseteq \mathbb{R}^2$
with $a \equiv I_2$, $c \equiv 1$, and $f \equiv 1 \in L^2(\Omega)$: all hypotheses of the
Stampacchia--De Giorgi--Nash--Moser global boundary continuity theorem hold simultaneously, the
unique weak Dirichlet solution $u \in W_0^{1,2}(B_1(0))$ of $-\Delta u + u = 1$ is nonzero, and
every continuous zero-boundary representative $u_{\mathrm{cont}}$ of $u$ satisfies
$\|u_{\mathrm{cont}}\|_{C(\overline{B_1(0)})} > 0$. -/
theorem existsUnique_dirichlet_witness_unitDisk2D :
    let Omega : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∃ θ₀ R₀ : ℝ,
        HasExteriorMeasureDensity volume (Omega : Set (EuclideanSpace ℝ (Fin 2))) θ₀ R₀) ∧
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 ∧
      AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (volume.restrict Omega) ∧
      AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        (volume.restrict Omega) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x) ∧
          ‖((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x)‖ ≤ 1) ∧
      MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2 (volume.restrict Omega) ∧
      (Fintype.card (Fin 2) : ℝ) < 2 * (2 : ℝ≥0) ∧
      ∃! u : W1p0 volume Omega 2,
        (∀ v : W1p0 volume Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
            (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
            ∫ x in Omega, (1 : ℝ) * W1p.value (v : W1p volume Omega 2) x) ∧
        u ≠ 0 ∧
        ∀ uc : EuclideanSpace ℝ (Fin 2) → ℝ,
          W1p0.IsContinuousRepresentative u uc →
            0 < closureSupNorm (Omega : Set (EuclideanSpace ℝ (Fin 2))) uc :=
  existsUnique_dirichlet_witness_ball_of_card_lt_four (ι := Fin 2) volume 0 zero_lt_one
    (by norm_num)

end PositiveWitness

/-! ### 2. Necessity of Exterior Measure Density: Punctured-Ball Counterexample -/

section PuncturedBall

/-- Quantitative $W^{1,2}$ approximation of a smooth bump $\varphi$ supported in
$\overline{B}_{1/2}(0)$ on the punctured unit ball $\Omega = B_1(0) \setminus \{0\}$ by smooth
compactly supported functions vanishing near $0$ at scale $r > 0$. -/
private lemma exists_testFunction_punctured_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (hOmega : (Omega : Set E) = ball (0 : E) 1 \ {0})
    (φ η : ContDiffBump (0 : E)) (hφ_out : φ.rOut = 1 / 2)
    (hη_in : η.rIn = 1 / 2) (hη_out : η.rOut = 1)
    {Mφ Mη : ℝ} (hMφ0 : 0 ≤ Mφ) (hφ_le : ∀ x, |φ x| ≤ Mφ) (hgradφ_le : ∀ x, ‖∇ (φ : E → ℝ) x‖ ≤ Mφ)
    (hMη0 : 0 ≤ Mη) (hη_le : ∀ x, |η x| ≤ Mη) (hgradη_le : ∀ x, ‖∇ (η : E → ℝ) x‖ ≤ Mη)
    (U : W1p mu Omega 2)
    (hU_val : W1p.value U =ᵐ[mu.restrict Omega] (φ : E → ℝ))
    (hU_grad : W1p.gradient U =ᵐ[mu.restrict Omega] ∇ (φ : E → ℝ))
    {r : ℝ} (hr0 : 0 < r) :
    ∃ ψ : 𝓓(Omega, ℝ),
      ‖W1p.ofTestFunctionₗ mu Omega 2 ψ - U‖ ^ 2 ≤
        ((Mη * Mφ) ^ 2 + (Mη * Mφ + Mφ * Mη * r⁻¹) ^ 2) *
          r ^ Module.finrank ℝ E * mu.real (closedBall (0 : E) 1) := by
  set g : E → ℝ := fun x ↦ (1 - η (r⁻¹ • x)) * φ x
  have hg_smooth : ContDiff ℝ ∞ g :=
    (contDiff_const.sub (η.contDiff.comp (ContDiff.const_smul r⁻¹ contDiff_id))).mul φ.contDiff
  have hg_cpt : HasCompactSupport g := φ.hasCompactSupport.mul_left
  have hgs : tsupport g ⊆ (Omega : Set E) := by
    rw [hOmega]
    have hsub_ball : tsupport g ⊆ closedBall (0 : E) (1 / 2) :=
      tsupport_mul_subset_right.trans (by rw [φ.tsupport_eq, hφ_out])
    intro x hx
    refine ⟨closedBall_subset_ball (by norm_num) (hsub_ball hx), ?_⟩
    rw [mem_singleton_iff]
    rintro rfl
    have h0_not : (0 : E) ∉ tsupport g := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr0))] with y hy
      have hmem : r⁻¹ • y ∈ closedBall (0 : E) η.rIn := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), hη_in]
        rw [mem_ball_zero_iff] at hy
        rw [inv_mul_le_iff₀ hr0]
        linarith
      simp [g, η.one_of_mem_closedBall hmem]
    exact h0_not hx
  let ψ : 𝓓(Omega, ℝ) := ⟨g, hg_smooth, hg_cpt, hgs⟩
  refine ⟨ψ, ?_⟩
  set d : E → ℝ := fun x ↦ η (r⁻¹ • x) * φ x
  have hd_eq : g - (φ : E → ℝ) = -d := by
    ext x
    simp [g, d]
    ring
  have hd_ts : tsupport d ⊆ closedBall (0 : E) r := by
    refine tsupport_mul_subset_left.trans (closure_minimal ?_ isClosed_closedBall)
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    apply hx
    apply η.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), hη_out,
      one_le_inv_mul₀ hr0]
    exact hnot.le
  have hd_grad_le : ∀ x, ‖∇ d x‖ ≤ Mη * Mφ + Mφ * Mη * r⁻¹ := by
    intro x
    rw [norm_gradient_eq_norm_fderiv]
    have h1 : DifferentiableAt ℝ (fun y : E ↦ η (r⁻¹ • y)) x :=
      ((η.contDiff (n := 1)).differentiable one_ne_zero _).comp x
        (differentiableAt_id.const_smul r⁻¹)
    have h2 : DifferentiableAt ℝ (φ : E → ℝ) x :=
      (φ.contDiff (n := 1)).differentiable one_ne_zero x
    have hfd1 : fderiv ℝ (fun y : E ↦ η (r⁻¹ • y)) x = r⁻¹ • fderiv ℝ (η : E → ℝ) (r⁻¹ • x) :=
      fderiv_comp_smul (f := (η : E → ℝ)) (x := x) r⁻¹
    change ‖fderiv ℝ (fun y : E ↦ η (r⁻¹ • y) * φ y) x‖ ≤ _
    rw [fderiv_fun_mul h1 h2, hfd1]
    calc ‖η (r⁻¹ • x) • fderiv ℝ (φ : E → ℝ) x + φ x • (r⁻¹ • fderiv ℝ (η : E → ℝ) (r⁻¹ • x))‖
        ≤ ‖η (r⁻¹ • x) • fderiv ℝ (φ : E → ℝ) x‖ +
            ‖φ x • (r⁻¹ • fderiv ℝ (η : E → ℝ) (r⁻¹ • x))‖ := norm_add_le _ _
      _ ≤ Mη * Mφ + Mφ * Mη * r⁻¹ := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_eq_abs, ← norm_gradient_eq_norm_fderiv]
            exact mul_le_mul (hη_le _) (hgradφ_le _) (norm_nonneg _) hMη0
          · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 hr0.le),
              ← norm_gradient_eq_norm_fderiv]
            calc |φ x| * (r⁻¹ * ‖∇ (η : E → ℝ) (r⁻¹ • x)‖)
                = (|φ x| * ‖∇ (η : E → ℝ) (r⁻¹ • x)‖) * r⁻¹ := by ring
              _ ≤ (Mφ * Mη) * r⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (hφ_le x) (hgradη_le _) (norm_nonneg _) hMφ0)
                  (inv_nonneg.2 hr0.le)
  have hvol_r : mu.real (closedBall (0 : E) r) =
      r ^ Module.finrank ℝ E * mu.real (closedBall (0 : E) 1) := by
    have hr_eq : closedBall (0 : E) r = closedBall (0 : E) (r * 1) := by rw [mul_one]
    rw [Measure.real, hr_eq, Measure.addHaar_closedBall_mul_of_pos mu 0 hr0 1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr0.le _)]
    rfl
  have hval_sq : ‖W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ - U)‖ ^ 2 ≤
      (Mη * Mφ) ^ 2 * mu.real (closedBall (0 : E) r) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae_val : (fun x ↦ ‖W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ - U) x‖ ^ 2) =ᵐ[
        mu.restrict Omega] (fun x ↦ d x ^ 2) := by
      filter_upwards [W1p.value_sub_ae (W1p.ofTestFunctionₗ mu Omega 2 ψ) U,
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) ψ,
        hU_val] with x hsub hψ hxU
      rw [hsub, Pi.sub_apply, hψ, hxU]
      have hgx : (ψ : E → ℝ) x - φ x = -d x := congrFun hd_eq x
      rw [hgx, Real.norm_eq_abs, abs_neg, sq_abs]
    rw [integral_congr_ae hae_val]
    calc ∫ x in Omega, d x ^ 2 ∂mu
        ≤ ∫ x in Omega, (closedBall (0 : E) r).indicator (fun _ ↦ (Mη * Mφ) ^ 2) x ∂mu := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
              measurableSet_closedBall).restrict
            (Eventually.of_forall fun x ↦ ?_)
          change d x ^ 2 ≤ _
          by_cases hx : x ∈ closedBall (0 : E) r
          · rw [indicator_of_mem hx, ← sq_abs (d x)]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            rw [abs_mul]
            exact mul_le_mul (hη_le _) (hφ_le _) (abs_nonneg _) hMη0
          · rw [indicator_of_notMem hx,
              image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hd_ts h)), zero_pow two_ne_zero]
      _ ≤ (Mη * Mφ) ^ 2 * mu.real (closedBall (0 : E) r) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
          gcongr
          rw [measureReal_restrict_apply measurableSet_closedBall]
          exact measureReal_mono inter_subset_left measure_closedBall_lt_top.ne
  have hgrad_sq : ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - U)‖ ^ 2 ≤
      (Mη * Mφ + Mφ * Mη * r⁻¹) ^ 2 * mu.real (closedBall (0 : E) r) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae_grad : (fun x ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - U) x‖ ^ 2) =ᵐ[
        mu.restrict Omega] (fun x ↦ ‖∇ d x‖ ^ 2) := by
      have hψg : W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ) =ᵐ[mu.restrict Omega]
          ∇ g := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ
      have hsubg : ⇑(W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - U)) =ᵐ[mu.restrict Omega]
          ⇑(W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ)) - ⇑(W1p.gradient U) :=
        W1p.gradient_sub_ae _ _
      filter_upwards [hsubg, hψg, hU_grad] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      have hgd : ∇ g x - ∇ (φ : E → ℝ) x = -∇ d x := by
        have hgdiff : DifferentiableAt ℝ g x :=
          (hg_smooth.of_le (by simp)).differentiable one_ne_zero x
        have hφdiff : DifferentiableAt ℝ (φ : E → ℝ) x :=
          (φ.contDiff (n := 1)).differentiable one_ne_zero x
        rw [← gradient_sub hgdiff hφdiff, hd_eq, gradient_neg]
      rw [hgd, norm_neg]
    rw [integral_congr_ae hae_grad]
    exact setIntegral_norm_gradient_sq_le_of_tsupport_subset_closedBall hd_ts
      (fun x _ ↦ hd_grad_le x)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  calc ‖W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ - U)‖ ^ 2 +
          ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - U)‖ ^ 2
      ≤ (Mη * Mφ) ^ 2 * mu.real (closedBall (0 : E) r) +
          (Mη * Mφ + Mφ * Mη * r⁻¹) ^ 2 * mu.real (closedBall (0 : E) r) :=
        add_le_add hval_sq hgrad_sq
    _ = ((Mη * Mφ) ^ 2 + (Mη * Mφ + Mφ * Mη * r⁻¹) ^ 2) *
          r ^ Module.finrank ℝ E * mu.real (closedBall (0 : E) 1) := by
        rw [hvol_r]
        ring

/-- In dimension $\dim_{\mathbb{R}} E \ge 3$, a smooth bump $\varphi$ supported in
$\overline{B}_{1/2}(0)$ has vanishing $H^1$-capacity defect across $\{0\}$, so its restriction to
the punctured unit ball $\Omega = B_1(0) \setminus \{0\}$ belongs to $W_0^{1,2}(\Omega, \mu)$. -/
private lemma punctured_bump_mem_w1p0
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Omega : Opens E} (hOmega : (Omega : Set E) = ball (0 : E) 1 \ {0})
    (φ : ContDiffBump (0 : E)) (hφ_out : φ.rOut = 1 / 2)
    (U : W1p mu Omega 2)
    (hU_val : W1p.value U =ᵐ[mu.restrict Omega] (φ : E → ℝ))
    (hU_grad : W1p.gradient U =ᵐ[mu.restrict Omega] ∇ (φ : E → ℝ)) :
    U ∈ w1p0Submodule mu Omega 2 := by
  let η : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨Mφ, hMφ0, hφ_le, hgradφ_le⟩ :=
    (φ.contDiff (n := 1)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  obtain ⟨Mη, hMη0, hη_le, hgradη_le⟩ :=
    (η.contDiff (n := 1)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport
  set V₁ := mu.real (closedBall (0 : E) 1)
  rw [← SetLike.mem_coe, coe_w1p0Submodule, Metric.mem_closure_iff]
  intro ε hε
  set B : ℝ := 5 * (Mη * Mφ) ^ 2 * V₁ + 1
  have hB_pos : 0 < B := by positivity
  let r : ℝ := min 1 (ε ^ 2 / (2 * B))
  have hr_pos : 0 < r := lt_min one_pos (by positivity)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hV₁_nn : 0 ≤ V₁ := measureReal_nonneg
  obtain ⟨ψ, hψ_le⟩ := exists_testFunction_punctured_norm_sq_le hOmega φ η hφ_out rfl rfl
    hMφ0 hφ_le hgradφ_le hMη0 hη_le hgradη_le U hU_val hU_grad hr_pos
  refine ⟨W1p.ofTestFunctionₗ mu Omega 2 ψ, ⟨ψ, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hpow_le : r ^ Module.finrank ℝ E ≤ r ^ 3 :=
    pow_le_pow_of_le_one hr_pos.le hr_le_one hdim
  have halg : ((Mη * Mφ) ^ 2 + (Mη * Mφ + Mφ * Mη * r⁻¹) ^ 2) *
      r ^ Module.finrank ℝ E * V₁ ≤ B * r := by
    calc ((Mη * Mφ) ^ 2 + (Mη * Mφ + Mφ * Mη * r⁻¹) ^ 2) *
            r ^ Module.finrank ℝ E * V₁
        ≤ ((Mη * Mφ) ^ 2 + (Mη * Mφ + Mφ * Mη * r⁻¹) ^ 2) * r ^ 3 * V₁ := by
          gcongr
      _ = ((Mη * Mφ) ^ 2 * r ^ 2 + (Mη * Mφ * r + Mφ * Mη) ^ 2) * r * V₁ := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp
      _ ≤ ((Mη * Mφ) ^ 2 * 1 ^ 2 + (Mη * Mφ * 1 + Mφ * Mη) ^ 2) * r * V₁ := by
          have hMM : 0 ≤ Mη * Mφ := mul_nonneg hMη0 hMφ0
          have h1 : r ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le_one 2
          have h2 : (Mη * Mφ * r + Mφ * Mη) ^ 2 ≤ (Mη * Mφ * 1 + Mφ * Mη) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            linarith [mul_le_of_le_one_right hMM hr_le_one]
          have hsum : (Mη * Mφ) ^ 2 * r ^ 2 + (Mη * Mφ * r + Mφ * Mη) ^ 2 ≤
              (Mη * Mφ) ^ 2 * 1 ^ 2 + (Mη * Mφ * 1 + Mφ * Mη) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsum hr_pos.le) hV₁_nn
      _ = 5 * (Mη * Mφ) ^ 2 * V₁ * r := by ring
      _ ≤ B * r := by
          dsimp [B]
          nlinarith [hr_pos]
  have hBr_lt : B * r < ε ^ 2 := by
    have hr_le2 : r ≤ ε ^ 2 / (2 * B) := min_le_right _ _
    calc B * r ≤ B * (ε ^ 2 / (2 * B)) := mul_le_mul_of_nonneg_left hr_le2 hB_pos.le
      _ = ε ^ 2 / 2 := by field_simp
      _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
  have hnorm_sq_lt : ‖W1p.ofTestFunctionₗ mu Omega 2 ψ - U‖ ^ 2 < ε ^ 2 :=
    (hψ_le.trans halg).trans_lt hBr_lt
  nlinarith [norm_nonneg (W1p.ofTestFunctionₗ mu Omega 2 ψ - U)]

/-- Necessity of uniform exterior measure density in every dimension $|\iota| \ge 3$: on the
punctured open unit ball $\Omega = B_1(0) \setminus \{0\} \subseteq \mathbb{R}^\iota$, $\Omega$ is
bounded with $0 \in \partial\Omega$ failing uniform exterior measure density for all parameters
$(\theta_0, R_0)$, and there exist a bounded source $f \in L^\infty(\Omega, \mu)$ (hence
$f \in L^r(\Omega, \mu)$ for every $0 \le r \le \infty$) and a weak Dirichlet solution
$u \in W_0^{1,2}(\Omega, \mu)$ of $-\Delta u = f$ admitting no continuous zero-boundary
representative on $\overline{\Omega}$. -/
theorem exists_puncturedBall_not_exists_isContinuousRepresentative_of_three_le_card
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι)
    (mu : Measure (EuclideanSpace ℝ ι) := by volume_tac) [mu.IsAddHaarMeasure] :
    let Omega : Opens (EuclideanSpace ℝ ι) :=
      ⟨ball (0 : EuclideanSpace ℝ ι) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
    Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) ∧
      (0 : EuclideanSpace ℝ ι) ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)) ∧
      (∀ θ₀ R₀ : ℝ, ¬ HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀) ∧
      ∃ (f : EuclideanSpace ℝ ι → ℝ) (u : W1p0 mu Omega 2),
        MemLp f ⊤ (mu.restrict Omega) ∧
        (∀ r : ℝ≥0∞, MemLp f r (mu.restrict Omega)) ∧
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ¬ ∃ uc : EuclideanSpace ℝ ι → ℝ, W1p0.IsContinuousRepresentative u uc := by
  intro Omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) :=
    isBounded_ball.subset sdiff_subset
  have h0_fr : (0 : EuclideanSpace ℝ ι) ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)) :=
    zero_mem_frontier_ball_diff_singleton
  have hno_ext : ∀ θ₀ R₀ : ℝ,
      ¬ HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀ :=
    not_hasExteriorMeasureDensity_puncturedBall mu
  let φ : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : EuclideanSpace ℝ ι → ℝ := -Δ (φ : EuclideanSpace ℝ ι → ℝ)
  have hf_cont : Continuous f := (φ.contDiff (n := 2)).continuous_laplacian.neg
  have hf_cpt : HasCompactSupport f := φ.hasCompactSupport.laplacian.neg
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hf_top : MemLp f ⊤ (mu.restrict Omega) :=
    (hf_cont.memLp_of_hasCompactSupport (p := ⊤) hf_cpt).restrict _
  have hf_all : ∀ r : ℝ≥0∞, MemLp f r (mu.restrict Omega) := fun r ↦
    hf_top.mono_exponent le_top
  obtain ⟨U_top, hU_top_val, hU_top_grad, -, -⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := mu) (p := 2)
      (φ.contDiff (n := 1)) φ.hasCompactSupport
  let U : W1p mu Omega 2 := W1p.restrictL (le_top : Omega ≤ ⊤) U_top
  have hmono : ae (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) ≤ ae mu :=
    ae_mono Measure.restrict_le_self
  have hU_val : W1p.value U =ᵐ[mu.restrict Omega] (φ : EuclideanSpace ℝ ι → ℝ) :=
    (W1p.value_restrictL_ae (le_top : Omega ≤ ⊤) U_top).trans (hU_top_val.filter_mono hmono)
  have hU_grad : W1p.gradient U =ᵐ[mu.restrict Omega] ∇ (φ : EuclideanSpace ℝ ι → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : Omega ≤ ⊤) U_top).trans (hU_top_grad.filter_mono hmono)
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rwa [finrank_euclideanSpace]
  have hU_mem : U ∈ w1p0Submodule mu Omega 2 :=
    punctured_bump_mem_w1p0 hdim rfl φ rfl U hU_val hU_grad
  let u : W1p0 mu Omega 2 := ⟨U, hU_mem⟩
  have hΔ2 : MemLp (Δ (φ : EuclideanSpace ℝ ι → ℝ)) 2 (mu.restrict Omega) := by
    simpa [f] using (hf_all 2).neg
  have hu_sol : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := fun v ↦
    energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (φ.contDiff (n := 2)).contDiffOn hU_val hΔ2 v
  have hno_uc : ¬ ∃ uc : EuclideanSpace ℝ ι → ℝ, W1p0.IsContinuousRepresentative u uc := by
    rintro ⟨uc, huc⟩
    have huc0 : uc 0 = 0 := huc.eq_zero_on_frontier h0_fr
    have hae : uc =ᵐ[mu.restrict Omega] (φ : EuclideanSpace ℝ ι → ℝ) :=
      ((W1p0.isContinuousRepresentative_iff).mp huc).2.2.trans hU_val
    have heqOn : EqOn uc (φ : EuclideanSpace ℝ ι → ℝ) (Omega : Set (EuclideanSpace ℝ ι)) :=
      Measure.eqOn_open_of_ae_eq hae Omega.isOpen huc.continuous.continuousOn
        φ.continuous.continuousOn
    have hcl : (0 : EuclideanSpace ℝ ι) ∈ closure (Omega : Set (EuclideanSpace ℝ ι)) := h0_fr.1
    have hneBot : (𝓝[Omega] (0 : EuclideanSpace ℝ ι)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hcl
    have htend_uc : Tendsto uc (𝓝[Omega] 0) (𝓝 0) := by
      simpa [huc0] using (huc.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    have htend_φ : Tendsto uc (𝓝[Omega] 0) (𝓝 1) := by
      have ht : Tendsto (φ : EuclideanSpace ℝ ι → ℝ) (𝓝[Omega] 0) (𝓝 1) := by
        simpa [hφ0] using (φ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht.congr' (eventuallyEq_nhdsWithin_iff.2
        (Eventually.of_forall fun x hx ↦ (heqOn hx).symm))
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend_uc htend_φ
    norm_num at h01
  exact ⟨hb, h0_fr, hno_ext, f, u, hf_top, hf_all, hu_sol, hno_uc⟩

/-- Necessity of uniform exterior measure density on the three-dimensional punctured unit ball
$\Omega = B_1(0) \setminus \{0\} \subseteq \mathbb{R}^3$: $\Omega$ is open and bounded with
$0 \in \partial\Omega$ failing uniform exterior measure density for all $(\theta_0, R_0)$, yet
there exist $f \in L^\infty(\Omega)$ (hence $f \in L^r(\Omega)$ for every $r \in [0, \infty]$) and
a weak Dirichlet solution $u \in W_0^{1,2}(\Omega)$ of $-\Delta u = f$ admitting no continuous
zero-boundary representative on $\overline{\Omega}$. -/
theorem exists_puncturedBall3D_not_exists_isContinuousRepresentative :
    let Omega : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
    Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ θ₀ R₀ : ℝ,
        ¬ HasExteriorMeasureDensity volume (Omega : Set (EuclideanSpace ℝ (Fin 3))) θ₀ R₀) ∧
      ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (u : W1p0 volume Omega 2),
        MemLp f ⊤ (volume.restrict Omega) ∧
        (∀ r : ℝ≥0∞, MemLp f r (volume.restrict Omega)) ∧
        (∀ v : W1p0 volume Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x) ∧
        ¬ ∃ uc : EuclideanSpace ℝ (Fin 3) → ℝ, W1p0.IsContinuousRepresentative u uc :=
  exists_puncturedBall_not_exists_isContinuousRepresentative_of_three_le_card
    (ι := Fin 3) (by decide) volume

end PuncturedBall

/-! ### 3. Necessity of Supercritical Integrability $r > n / 2$ -/

section SubcriticalScaling

/-- Necessity of supercritical integrability $r > n / 2$ across smooth compactly supported test
functions on the unit ball $B_1(0) \subseteq \mathbb{R}^\iota$: for every nonempty finite index
type $\iota$ ($n = |\iota| \ge 1$) and every subcritical exponent $r > 0$ with $2 r < |\iota|$, no
constant $C \in \mathbb{R}$ satisfies $\|\varphi\|_{C(\overline{B_1(0)})} \le C
\|f\|_{L^r(B_1(0), \mu)}$ across all smooth compactly supported Poisson solutions
$-\Delta \varphi = f$ on $B_1(0)$. -/
theorem not_exists_closureSupNorm_le_of_two_mul_lt_card_testFunction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι) := by volume_tac) [mu.IsAddHaarMeasure]
    {r : ℝ≥0} (hr0 : 0 < r) (hrn : 2 * (r : ℝ) < Fintype.card ι) :
    ¬ ∃ C : ℝ, ∀ (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩, ℝ))
        (f : EuclideanSpace ℝ ι → ℝ),
        MemLp f r (mu.restrict (ball 0 1)) →
        (∀ v : W1p0 mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2,
          energyFormH1 (fun _ ↦ 1) 0 0
            (W1p.ofTestFunctionₗ mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2 φ)
            (v : W1p mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2) =
            ∫ x in ball 0 1, f x *
              W1p.value (v : W1p mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2) x ∂mu) →
        closureSupNorm (ball 0 1) φ ≤
          C * (eLpNorm f r (mu.restrict (ball 0 1))).toReal := by
  set Omega : Opens (EuclideanSpace ℝ ι) := ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩
  rintro ⟨C, hC⟩
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let G₀ : EuclideanSpace ℝ ι → ℝ := -Δ (φ₀ : EuclideanSpace ℝ ι → ℝ)
  have hG₀_cont : Continuous G₀ := (φ₀.contDiff (n := 2)).continuous_laplacian.neg
  have hG₀_cpt : HasCompactSupport G₀ := φ₀.hasCompactSupport.laplacian.neg
  set N₀ : ℝ := (eLpNorm G₀ r mu).toReal
  have hbound_eps : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      0 < C ∧ 1 ≤ C * (ε ^ ((Fintype.card ι : ℝ) / (r : ℝ) - 2) * N₀) := by
    intro ε hε0 hε1
    set gε : EuclideanSpace ℝ ι → ℝ := fun x ↦ φ₀ (ε⁻¹ • x)
    have hgε_smooth : ContDiff ℝ ∞ gε :=
      φ₀.contDiff.comp (ContDiff.const_smul ε⁻¹ contDiff_id)
    have hgε_cpt : HasCompactSupport gε :=
      φ₀.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 ε⁻¹ (inv_ne_zero hε0.ne')))
    have hgε_supp : tsupport gε ⊆ Omega := by
      have hsub : Function.support gε ⊆ ball (0 : EuclideanSpace ℝ ι) (ε * (1 / 2)) := by
        intro x hx
        rw [Function.mem_support] at hx
        have hmem : ε⁻¹ • x ∈ Function.support (φ₀ : EuclideanSpace ℝ ι → ℝ) := hx
        rw [φ₀.support_eq, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hε0.le)] at hmem
        change ε⁻¹ * ‖x‖ < 1 / 2 at hmem
        rw [inv_mul_lt_iff₀ hε0] at hmem
        rw [mem_ball_zero_iff]
        linarith
      have hcl : tsupport gε ⊆ closedBall (0 : EuclideanSpace ℝ ι) (ε * (1 / 2)) :=
        (closure_mono hsub).trans closure_ball_subset_closedBall
      exact hcl.trans (closedBall_subset_ball (by linarith))
    let φε : 𝓓(Omega, ℝ) := ⟨gε, hgε_smooth, hgε_cpt, hgε_supp⟩
    set fε : EuclideanSpace ℝ ι → ℝ := fun x ↦ ε⁻¹ ^ 2 * G₀ (ε⁻¹ • x)
    have hfε_eq : fε = -Δ gε := by
      ext x
      have hlap := congrFun (laplacian_comp_smul_right ε⁻¹ (φ₀ : EuclideanSpace ℝ ι → ℝ)) x
      dsimp [gε, fε, G₀] at hlap ⊢
      rw [hlap]
      ring
    have hfε_cont : Continuous fε :=
      continuous_const.mul (hG₀_cont.comp (continuous_id.const_smul ε⁻¹))
    have hfε_cpt : HasCompactSupport fε :=
      (hG₀_cpt.comp_homeomorph (Homeomorph.smul (Units.mk0 ε⁻¹ (inv_ne_zero hε0.ne')))).mul_left
    have hfε_mem_all : ∀ p : ℝ≥0∞, MemLp fε p (mu.restrict (ball 0 1)) := fun p ↦
      (hfε_cont.memLp_of_hasCompactSupport (p := p) hfε_cpt).restrict _
    have hΔ2 : MemLp (Δ gε) 2 (mu.restrict Omega) := by
      have h1 := (hfε_mem_all 2).neg
      rw [hfε_eq, neg_neg] at h1
      exact h1
    have hsol : ∀ v : W1p0 mu Omega 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (W1p.ofTestFunctionₗ mu Omega 2 φε) (v : W1p mu Omega 2) =
          ∫ x in ball 0 1, fε x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
      intro v
      rw [hfε_eq]
      exact energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
        (hgε_smooth.of_le (by simp)).contDiffOn
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) φε)
        hΔ2 v
    have hsup_ge : 1 ≤ closureSupNorm (ball 0 1) φε := by
      have hbdd : BddAbove ((fun x ↦ |φε x|) '' closure (ball (0 : EuclideanSpace ℝ ι) 1)) :=
        isBounded_ball.isCompact_closure.bddAbove_image φε.continuous.abs.continuousOn
      have h0_cl : (0 : EuclideanSpace ℝ ι) ∈ closure (ball 0 1) :=
        subset_closure (mem_ball_self zero_lt_one)
      have hval0 : |(φε : EuclideanSpace ℝ ι → ℝ) 0| = 1 := by
        change |φ₀ (ε⁻¹ • (0 : EuclideanSpace ℝ ι))| = 1
        rw [smul_zero, φ₀.one_of_mem_closedBall (mem_closedBall_self φ₀.rIn_pos.le), abs_one]
      exact hval0 ▸ abs_le_closureSupNorm hbdd h0_cl
    have h1 : 1 ≤ C * (eLpNorm fε r (mu.restrict (ball 0 1))).toReal :=
      hsup_ge.trans (hC φε fε (hfε_mem_all r) hsol)
    have hC_pos : 0 < C := by
      by_contra hCle
      push Not at hCle
      linarith [mul_nonpos_of_nonpos_of_nonneg hCle
        (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm fε r (mu.restrict (ball 0 1))).toReal)]
    have he_le : eLpNorm fε r (mu.restrict (ball 0 1)) ≤ eLpNorm fε r mu :=
      eLpNorm_mono_measure fε Measure.restrict_le_self
    have he_eq : eLpNorm fε r mu =
        ENNReal.ofReal (ε ^ ((Fintype.card ι : ℝ) / (r : ℝ) - 2)) * eLpNorm G₀ r mu := by
      change eLpNorm ((ε⁻¹ ^ 2) • fun x ↦ G₀ (ε⁻¹ • x)) (r : ℝ≥0∞) mu = _
      rw [eLpNorm_const_smul (ε⁻¹ ^ 2) (fun x ↦ G₀ (ε⁻¹ • x)) (r : ℝ≥0∞) mu,
        mu.eLpNorm_comp_inv_smul G₀ hε0.ne' (r : ℝ≥0∞), ← mul_assoc]
      congr 1
      rw [finrank_euclideanSpace, ENNReal.coe_toReal, abs_of_pos hε0,
        Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.rpow_sub hε0, Real.rpow_two, inv_pow, ← div_eq_inv_mul]
    have htoReal_le : (eLpNorm fε r (mu.restrict (ball 0 1))).toReal ≤
        ε ^ ((Fintype.card ι : ℝ) / (r : ℝ) - 2) * N₀ := by
      have hfin : eLpNorm fε r mu ≠ ⊤ :=
        (hfε_cont.memLp_of_hasCompactSupport (p := r) hfε_cpt).eLpNorm_ne_top
      have htr := ENNReal.toReal_mono hfin he_le
      rw [he_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hε0.le _)] at htr
      exact htr
    exact ⟨hC_pos, h1.trans (mul_le_mul_of_nonneg_left htoReal_le hC_pos.le)⟩
  set s : ℝ := (Fintype.card ι : ℝ) / (r : ℝ) - 2
  have hs_pos : 0 < s := by
    have hr_real : (0 : ℝ) < r := hr0
    dsimp [s]
    rw [sub_pos, lt_div_iff₀ hr_real]
    linarith
  obtain ⟨hC_pos, h1_one⟩ := hbound_eps one_pos le_rfl
  rw [Real.one_rpow, one_mul] at h1_one
  have hCN_pos : 0 < C * N₀ := by linarith
  have h2CN_gt_one : 1 < 2 * (C * N₀) := by linarith
  have h2CN_pos : 0 < 2 * (C * N₀) := by linarith
  let ε : ℝ := (2 * (C * N₀)) ^ (-(1 / s))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos h2CN_pos _
  have hε_le_one : ε ≤ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg h2CN_gt_one
      (neg_neg_of_pos (one_div_pos.2 hs_pos))).le
  obtain ⟨_, h1_eps⟩ := hbound_eps hε_pos hε_le_one
  have hpow : ε ^ s = (2 * (C * N₀))⁻¹ := by
    dsimp [ε]
    rw [← Real.rpow_mul h2CN_pos.le, neg_mul, one_div_mul_cancel hs_pos.ne', Real.rpow_neg_one]
  have hcalc : C * (ε ^ s * N₀) = 1 / 2 := by
    rw [hpow, mul_inv]
    calc C * ((2⁻¹ * (C * N₀)⁻¹) * N₀)
        = 2⁻¹ * ((C * N₀) * (C * N₀)⁻¹) := by ring
      _ = 1 / 2 := by
          rw [mul_inv_cancel₀ hCN_pos.ne']
          norm_num
  linarith

/-- Necessity of supercritical integrability $r > n / 2$ for continuous zero-boundary Dirichlet
representatives on $B_1(0) \subseteq \mathbb{R}^\iota$: whenever $0 < r$ and $2 r < |\iota|$, no
constant $C \in \mathbb{R}$ bounds $\|u_{\mathrm{cont}}\|_{C(\overline{B_1(0)})} \le C
\|f\|_{L^r(B_1(0), \mu)}$ across all weak Dirichlet Poisson solutions $u \in W_0^{1,2}(B_1(0),
\mu)$ admitting a continuous zero-boundary representative $u_{\mathrm{cont}}$. -/
theorem not_exists_closureSupNorm_le_of_two_mul_lt_card
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι) := by volume_tac) [mu.IsAddHaarMeasure]
    {r : ℝ≥0} (hr0 : 0 < r) (hrn : 2 * (r : ℝ) < Fintype.card ι) :
    let Omega : Opens (EuclideanSpace ℝ ι) := ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩
    ¬ ∃ C : ℝ, ∀ (u : W1p0 mu Omega 2) (uc f : EuclideanSpace ℝ ι → ℝ),
        W1p0.IsContinuousRepresentative u uc →
        MemLp f r (mu.restrict (ball 0 1)) →
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in ball 0 1, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        closureSupNorm (ball 0 1) uc ≤
          C * (eLpNorm f r (mu.restrict (ball 0 1))).toReal := by
  intro Omega
  rintro ⟨C, hC⟩
  refine not_exists_closureSupNorm_le_of_two_mul_lt_card_testFunction mu hr0 hrn ⟨C, ?_⟩
  intro φ f hf hsol
  exact hC ⟨W1p.ofTestFunctionₗ mu Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    φ f (W1p0.isContinuousRepresentative_ofTestFunction φ) hf hsol

/-- Specialization of `not_exists_closureSupNorm_le_of_two_mul_lt_card_testFunction` to Banach
exponents $1 \le r < |\iota| / 2$: no uniform $L^r(B_1(0)) \to C(\overline{B_1(0)})$ estimate holds
across smooth compactly supported Poisson solutions on $B_1(0) \subseteq \mathbb{R}^\iota$. -/
theorem not_exists_closureSupNorm_le_of_one_le_of_two_mul_lt_card_testFunction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι) := by volume_tac) [mu.IsAddHaarMeasure]
    {r : ℝ≥0} (hr1 : 1 ≤ r) (hrn : 2 * (r : ℝ) < Fintype.card ι) :
    ¬ ∃ C : ℝ, ∀ (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩, ℝ))
        (f : EuclideanSpace ℝ ι → ℝ),
        MemLp f r (mu.restrict (ball 0 1)) →
        (∀ v : W1p0 mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2,
          energyFormH1 (fun _ ↦ 1) 0 0
            (W1p.ofTestFunctionₗ mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2 φ)
            (v : W1p mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2) =
            ∫ x in ball 0 1, f x *
              W1p.value (v : W1p mu ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩ 2) x ∂mu) →
        closureSupNorm (ball 0 1) φ ≤
          C * (eLpNorm f r (mu.restrict (ball 0 1))).toReal :=
  not_exists_closureSupNorm_le_of_two_mul_lt_card_testFunction mu (zero_lt_one.trans_le hr1) hrn

/-- Specialization of `not_exists_closureSupNorm_le_of_two_mul_lt_card` to Banach exponents
$1 \le r < |\iota| / 2$: no uniform $L^r(B_1(0)) \to C(\overline{B_1(0)})$ estimate holds across
weak Dirichlet Poisson solutions in $W_0^{1,2}(B_1(0), \mu)$ admitting a continuous zero-boundary
representative. -/
theorem not_exists_closureSupNorm_le_of_one_le_of_two_mul_lt_card
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι) := by volume_tac) [mu.IsAddHaarMeasure]
    {r : ℝ≥0} (hr1 : 1 ≤ r) (hrn : 2 * (r : ℝ) < Fintype.card ι) :
    let Omega : Opens (EuclideanSpace ℝ ι) := ⟨ball (0 : EuclideanSpace ℝ ι) 1, isOpen_ball⟩
    ¬ ∃ C : ℝ, ∀ (u : W1p0 mu Omega 2) (uc f : EuclideanSpace ℝ ι → ℝ),
        W1p0.IsContinuousRepresentative u uc →
        MemLp f r (mu.restrict (ball 0 1)) →
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in ball 0 1, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        closureSupNorm (ball 0 1) uc ≤
          C * (eLpNorm f r (mu.restrict (ball 0 1))).toReal :=
  not_exists_closureSupNorm_le_of_two_mul_lt_card mu (zero_lt_one.trans_le hr1) hrn

end SubcriticalScaling

end PDE

end TauCeti

end
