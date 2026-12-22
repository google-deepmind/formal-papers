/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.GreenPotential
public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerRegularity

import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryBounds
import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryPotential
import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.OscillationUpgrade
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.GreenFunction.DistributionalLaplacian
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Equilibrium Measure of Capacitary Potentials

This module constructs the Riesz equilibrium measure $\nu$ associated with the Laplacian capacitary
potential $w_K \in W_0^{1,2}(B)$ of a compact subset $K \subseteq B$ in a finite-volume open set
$B \subseteq \mathbb{R}^\iota$. In $\mathbb{R}^n$ ($n \ge 3$) on the unit ball $B_1$, for
$K \subseteq \overline{B}_{1/4}$, it identifies the unit-ball Green potential $G_{B_1}\nu$ with
$w_K$ almost everywhere on $B_1$ via Weyl's lemma and a radial annulus barrier, deduces the
pointwise upper bound $G_{B_1}\nu \le 1$ on $B_1$ and explicit outer decay, and proves that
$G_{B_1}\nu(0) = 1$ when $K = \Omega^c \cap \overline{B}_\rho$ at a Wiener point $0$ of $\Omega$.

## Main declarations

* `PaperLib.Analysis.EllipticBoundaryContinuity.lapCapPot`: Laplacian capacitary potential of a
  compact subset $K \subseteq B$ in a finite-volume open set $B \subseteq \mathbb{R}^\iota$.
* `PaperLib.Analysis.EllipticBoundaryContinuity.energyFormH1_capPotential_cutoff`: identity equating
  the Dirichlet energy pairing of `lapCapPot` against a cutoff with `dirichletCapacity`.
* `PaperLib.Analysis.EllipticBoundaryContinuity.exists_equilibriumMeasure_of_capPotential`: Riesz
  equilibrium measure of a compact subset $K \subseteq B$ in a finite-volume open set $B$.
* `PaperLib.Analysis.EllipticBoundaryContinuity.greenPot_le_equilibriumDecayConst`: explicit outer
  decay bound for equilibrium Green potentials of compact subsets of $\overline{B}_\rho$.
* `PaperLib.Analysis.EllipticBoundaryContinuity.exists_wiener_equilibriumMeasure`: equilibrium
  measure of $\Omega^c \cap \overline{B}_\rho$ at a Wiener point $0$ of $\Omega$ satisfying
  $G_{B_1}\nu(0) = 1$, $G_{B_1}\nu \le 1$ on $B_1$, and explicit outer decay.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Laplacian
open CompactlySupportedContinuousMap
open scoped Distributions NNReal ENNReal RealInnerProductSpace ContDiff Convolution
open scoped CompactlySupported

namespace PaperLib.Analysis.EllipticBoundaryContinuity

open TauCeti TauCeti.PDE

/-! ### 1. Cutoff Approximation and Capacitary Energy Identity -/

section CutoffAndCapacity

private theorem isSymm_const_one {ι : Type*} [DecidableEq ι] (s : Set (EuclideanSpace ℝ ι)) :
    ∀ x ∈ s, ((1 : Matrix ι ι ℝ)).IsSymm := fun _ _ ↦ by
  simp [Matrix.IsSymm]

private abbrev unitBallOpens (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩

private lemma memLp_energyIntegrand_const_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Opens (EuclideanSpace ℝ ι)) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦
      energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((0 : EuclideanSpace ℝ ι → ℝ) x)) (⊤ : ℝ≥0∞)
      (volume.restrict (U : Set (EuclideanSpace ℝ ι))) := by
  simpa only [Pi.zero_apply] using
    (memLp_top_const (μ := volume.restrict (U : Set (EuclideanSpace ℝ ι)))
      (energyIntegrand (1 : Matrix ι ι ℝ) 0 0))

/-- The Laplacian capacitary potential of a compact subset `K ⊆ B` in a finite-volume open set
`B ⊆ ℝ^ι`, defined as the `a`-capacitary potential for the identity coefficient matrix. -/
public def lapCapPot {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Opens (EuclideanSpace ℝ ι)} (hB : volume (B : Set (EuclideanSpace ℝ ι)) ≠ ⊤)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _)) :
    W1p0 volume B 2 :=
  capPotential (B := B) hB hK hKB
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const (isSymm_const_one _)

private abbrev unitBallCapPot {n : ℕ} [Nonempty (Fin n)]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :
    W1p0 volume (unitBallOpens n) 2 :=
  lapCapPot (measure_ball_lt_top.ne : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤)
    hK (hK_sub.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1)))

section LapCapPotHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {B : Opens (EuclideanSpace ℝ ι)} (hB : volume (B : Set (EuclideanSpace ℝ ι)) ≠ ⊤)
  {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))

private lemma lapCapPot_mem : lapCapPot hB hK hKB ∈ capAdmissibleSet volume K B :=
  capPotential_mem _ _ _ _ _ _

private lemma lapCapPot_nonneg_ae : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ ι)),
    0 ≤ W1p.value (lapCapPot hB hK hKB : W1p volume B 2) x :=
  capPotential_nonneg_ae _ _ _ _ _ _

private lemma lapCapPot_le_one_ae : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ ι)),
    W1p.value (lapCapPot hB hK hKB : W1p volume B 2) x ≤ 1 :=
  capPotential_le_one_ae _ _ _ _ _ _

private lemma lapCapPot_ge_one_ae : ∀ᵐ x ∂volume.restrict K,
    1 ≤ W1p.value (lapCapPot hB hK hKB : W1p volume B 2) x :=
  capPotential_ge_one_ae_on_compact _ _ _ _ _ _

private lemma lapCapPot_isSupersolution (v : W1p0 volume B 2)
    (hv : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ ι)),
      0 ≤ W1p.value (v : W1p volume B 2) x) :
    0 ≤ energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
      (lapCapPot hB hK hKB : W1p volume B 2) (v : W1p volume B 2) :=
  capPotential_isSupersolution (B := B) hB hK hKB
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const (isSymm_const_one _) v hv

private lemma lapCapPot_isHarmonic_sdiff
    (v : W1p0 volume ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩ 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
      (W1p.restrictL (sdiff_subset :
        (⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩ : Opens _) ≤ B)
        (lapCapPot hB hK hKB : W1p volume B 2))
      (v : W1p volume
        ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩ 2) = 0 :=
  capPotential_isHarmonic_sdiff (B := B) hB hK hKB
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const (isSymm_const_one _) v

private lemma lapCapPot_energy_eq :
    energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
      (lapCapPot hB hK hKB : W1p volume B 2) (lapCapPot hB hK hKB : W1p volume B 2) =
      (dirichletCapacity volume K B).toReal := by
  have hcomp := capPotential_energy_comparable_dirichletCapacity (B := B) hB hK hKB
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const (isSymm_const_one _)
  dsimp only [lapCapPot]; linarith [hcomp.1, hcomp.2]

end LapCapPotHelpers

private lemma restrictL_trunc_sub_cutoff_mem_w1p0 {ι : Type*} [Fintype ι]
    {B : Opens (EuclideanSpace ℝ ι)} {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (χ : 𝓓(B, ℝ))
    (hχ_one : K ⊆ interior ((χ : EuclideanSpace ℝ ι → ℝ) ⁻¹' {1}))
    (φ : 𝓓(B, ℝ)) {V : Set (EuclideanSpace ℝ ι)}
    (hV_open : IsOpen V) (hKV : K ⊆ V)
    (hφV : ∀ x ∈ V, 1 ≤ (φ : EuclideanSpace ℝ ι → ℝ) x) :
    let U : Opens (EuclideanSpace ℝ ι) :=
      ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩
    W1p.restrictL (sdiff_subset : U ≤ B)
      (w1pTrunc zero_le_one (W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume B 2 φ)) -
        W1p.ofTestFunctionₗ volume B 2 χ) ∈ w1p0Submodule volume U 2 := by
  intro U
  have hU : U ≤ B := sdiff_subset
  let V' : Set (EuclideanSpace ℝ ι) :=
    V ∩ interior ((χ : EuclideanSpace ℝ ι → ℝ) ⁻¹' {1})
  have hV'_open : IsOpen V' := hV_open.inter isOpen_interior
  have hKV' : K ⊆ V' := fun x hx ↦ ⟨hKV hx, hχ_one hx⟩
  let L : Set (EuclideanSpace ℝ ι) :=
    (tsupport (φ : EuclideanSpace ℝ ι → ℝ) ∪
      tsupport (χ : EuclideanSpace ℝ ι → ℝ)) \ V'
  have hL_cpt : IsCompact L :=
    (φ.hasCompactSupport.isCompact.union χ.hasCompactSupport.isCompact).diff hV'_open
  have hL_sub : L ⊆ (U : Set (EuclideanSpace ℝ ι)) := fun x ⟨hx_u, hxV'⟩ ↦
    ⟨hx_u.elim (fun h ↦ φ.tsupport_subset h) (fun h ↦ χ.tsupport_subset h),
      fun hxK ↦ hxV' (hKV' hxK)⟩
  refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hL_cpt hL_sub ?_
  let φ_w : W1p volume B 2 := W1p.ofTestFunctionₗ volume B 2 φ
  let χ_w : W1p volume B 2 := W1p.ofTestFunctionₗ volume B 2 χ
  have hpos_φ : W1p.value (W1p.posPart (by norm_num) φ_w) =ᵐ[volume.restrict B]
      fun x ↦ max (W1p.value φ_w x) 0 := by
    rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
  filter_upwards [W1p.value_restrictL_ae hU (w1pTrunc zero_le_one (W1p.posPart (by norm_num) φ_w) -
      χ_w),
    ae_restrict_of_ae_restrict_of_subset hU
      (W1p.value_sub_ae (w1pTrunc zero_le_one (W1p.posPart (by norm_num) φ_w)) χ_w),
    ae_restrict_of_ae_restrict_of_subset hU
      (value_w1pTrunc_ae zero_le_one (W1p.posPart (by norm_num) φ_w)),
    ae_restrict_of_ae_restrict_of_subset hU hpos_φ,
    ae_restrict_of_ae_restrict_of_subset hU
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ),
    ae_restrict_of_ae_restrict_of_subset hU
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) χ)]
    with x hres hsub htr hpos hφv hχv hxL
  have hφv' : W1p.value φ_w x = (φ : EuclideanSpace ℝ ι → ℝ) x := hφv
  have hχv' : W1p.value χ_w x = (χ : EuclideanSpace ℝ ι → ℝ) x := hχv
  rw [hres, hsub, Pi.sub_apply, htr, hpos, hφv', hχv']
  by_cases hxV' : x ∈ V'
  · have hφ1 : 1 ≤ (φ : EuclideanSpace ℝ ι → ℝ) x := hφV x hxV'.1
    have hχ1 : (χ : EuclideanSpace ℝ ι → ℝ) x = 1 := interior_subset hxV'.2
    rw [max_eq_left (zero_le_one.trans hφ1), min_eq_right hφ1, hχ1, sub_self]
  · have hx_not : x ∉ tsupport (φ : EuclideanSpace ℝ ι → ℝ) ∪
        tsupport (χ : EuclideanSpace ℝ ι → ℝ) := fun hc ↦ hxL ⟨hc, hxV'⟩
    have hφ0 : (φ : EuclideanSpace ℝ ι → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hc ↦ hx_not (Or.inl hc)
    have hχ0 : (χ : EuclideanSpace ℝ ι → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hc ↦ hx_not (Or.inr hc)
    rw [hφ0, hχ0, max_self, min_eq_left zero_le_one, sub_self]

private lemma capPotential_sub_cutoff_mem_w1p0_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : Opens (EuclideanSpace ℝ ι)} (hB : volume (B : Set (EuclideanSpace ℝ ι)) ≠ ⊤)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    (χ : 𝓓(B, ℝ))
    (hχ_one : K ⊆ interior ((χ : EuclideanSpace ℝ ι → ℝ) ⁻¹' {1})) :
    let U : Opens (EuclideanSpace ℝ ι) :=
      ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩
    W1p.restrictL (sdiff_subset : U ≤ B)
      ((lapCapPot hB hK hKB : W1p volume B 2) - W1p.ofTestFunctionₗ volume B 2 χ) ∈
      w1p0Submodule volume U 2 := by
  intro U
  have hU : U ≤ B := sdiff_subset
  let w := lapCapPot hB hK hKB
  let χ_w : W1p volume B 2 := W1p.ofTestFunctionₗ volume B 2 χ
  have hmem_adm : w ∈ capAdmissibleSet volume K B := lapCapPot_mem hB hK hKB
  rw [capAdmissibleSet_def] at hmem_adm
  obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp hmem_adm
  let trunc : W1p volume B 2 → W1p volume B 2 :=
    fun z ↦ w1pTrunc zero_le_one (W1p.posPart (by norm_num) z)
  have htrunc_cont : Continuous trunc :=
    (continuous_w1pTrunc zero_le_one).comp (W1p.continuous_posPart (by norm_num))
  have htrunc_w : trunc (w : W1p volume B 2) = (w : W1p volume B 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hpos : W1p.value (W1p.posPart (by norm_num) (w : W1p volume B 2)) =ᵐ[volume.restrict B]
        fun x ↦ max (W1p.value (w : W1p volume B 2) x) 0 := by
      rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
    filter_upwards [value_w1pTrunc_ae zero_le_one (W1p.posPart (by norm_num) (w : W1p volume B 2)),
      hpos, lapCapPot_nonneg_ae hB hK hKB, lapCapPot_le_one_ae hB hK hKB] with x h1 h2 h0 hle1
    rw [h1, h2, max_eq_left h0, min_eq_left hle1]
  have hseq_tend : Tendsto (fun k ↦ W1p.restrictL hU (trunc (v k : W1p volume B 2) - χ_w))
      atTop (𝓝 (W1p.restrictL hU ((w : W1p volume B 2) - χ_w))) := by
    have h1 : Tendsto (fun k ↦ trunc (v k : W1p volume B 2) - χ_w)
        atTop (𝓝 ((w : W1p volume B 2) - χ_w)) := by
      rw [← htrunc_w]
      exact ((htrunc_cont.tendsto _).comp ((continuous_subtypeVal.tendsto w).comp hv_tend)).sub
        tendsto_const_nhds
    exact ((W1p.restrictL (p := 2) hU).continuous.tendsto _).comp h1
  have hseq_mem : ∀ k, W1p.restrictL hU (trunc (v k : W1p volume B 2) - χ_w) ∈
      w1p0Submodule volume U 2 := fun k ↦ by
    have hvk := hv_mem k
    rw [capSmoothSet_def] at hvk
    obtain ⟨φ, hφ_eq, V, hV_open, hKV, hφV⟩ := hvk
    exact (congrArg (fun z : W1p volume B 2 ↦
      W1p.restrictL hU (trunc z - χ_w) ∈ w1p0Submodule volume U 2) hφ_eq).mpr
      (restrictL_trunc_sub_cutoff_mem_w1p0 hK χ hχ_one φ hV_open hKV hφV)
  exact (w1p0Submodule volume U 2).isClosed.mem_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)

/-- Testing the Dirichlet energy form of the Laplacian capacitary potential `lapCapPot hB hK hKB`
against a smooth compactly supported cutoff `χ ∈ C_c^∞(B)` equal to `1` on a neighborhood of `K`
recovers the Dirichlet capacity `(dirichletCapacity volume K B).toReal`. -/
public theorem energyFormH1_capPotential_cutoff
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Opens (EuclideanSpace ℝ ι)} (hB : volume (B : Set (EuclideanSpace ℝ ι)) ≠ ⊤)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    (χ : 𝓓(B, ℝ))
    (hχ_one : K ⊆ interior ((χ : EuclideanSpace ℝ ι → ℝ) ⁻¹' {1})) :
    energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
      (lapCapPot hB hK hKB : W1p volume B 2) (W1p.ofTestFunctionₗ volume B 2 χ) =
      (dirichletCapacity volume K B).toReal := by
  let U : Opens (EuclideanSpace ℝ ι) :=
    ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩
  have hU : U ≤ B := sdiff_subset
  let w := lapCapPot hB hK hKB
  let χ_w : W1p volume B 2 := W1p.ofTestFunctionₗ volume B 2 χ
  let d : W1p0 volume U 2 :=
    ⟨W1p.restrictL hU ((w : W1p volume B 2) - χ_w),
      capPotential_sub_cutoff_mem_w1p0_sdiff hB hK hKB χ hχ_one⟩
  have hext_eq : (W1p0.extendByZeroL hU d : W1p volume B 2) = (w : W1p volume B 2) - χ_w := by
    refine W1p.ext_value (Lp.ext ?_)
    have hK_ge := (ae_restrict_iff' hK.isClosed.measurableSet).mp (lapCapPot_ge_one_ae hB hK hKB)
    have hU_res := (ae_restrict_iff' U.isOpen.measurableSet).mp
      (W1p.value_restrictL_ae hU ((w : W1p volume B 2) - χ_w))
    have hval_ext : W1p.value (W1p0.extendByZeroL hU d : W1p volume B 2) =ᵐ[volume.restrict B]
        (U : Set (EuclideanSpace ℝ ι)).indicator (W1p.value (d : W1p volume U 2)) := by
      rw [W1p0.value_extendByZeroL hU d]
      exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hU
        (W1p.value (d : W1p volume U 2))
    filter_upwards [hval_ext, ae_restrict_of_ae hU_res, ae_restrict_of_ae hK_ge,
      lapCapPot_le_one_ae hB hK hKB, W1p.value_sub_ae (w : W1p volume B 2) χ_w,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) χ,
      ae_restrict_mem B.isOpen.measurableSet] with x hext hres hge hle hsub hχv hxB
    rw [hext]
    by_cases hxK : x ∈ K
    · have hnotU : x ∉ (U : Set (EuclideanSpace ℝ ι)) := fun h ↦ h.2 hxK
      rw [indicator_of_notMem hnotU, hsub, Pi.sub_apply, hχv, le_antisymm hle (hge hxK),
        (interior_subset (hχ_one hxK) : (χ : EuclideanSpace ℝ ι → ℝ) x = 1), sub_self]
    · have hxU : x ∈ (U : Set (EuclideanSpace ℝ ι)) := ⟨hxB, hxK⟩
      rw [indicator_of_mem hxU]; exact hres hxU
  have hharm : energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
      (W1p.restrictL hU (w : W1p volume B 2)) (d : W1p volume U 2) = 0 :=
    lapCapPot_isHarmonic_sdiff hB hK hKB d
  rw [energyFormH1_restrictL, hext_eq, energyFormH1_sub_right_capacitary_potential
    (hcoeff := memLp_energyIntegrand_const_one B)] at hharm
  linarith [lapCapPot_energy_eq hB hK hKB]

end CutoffAndCapacity

/-! ### 2. Riesz Equilibrium Measure Construction -/

section RieszEquilibriumMeasure

/-- **Riesz equilibrium measure of a capacitary potential**: for every compact subset `K ⊆ B` of a
finite-volume open set `B ⊆ ℝ^ι`, there exists a finite regular Borel measure `ν` supported in `K`
with total mass `(dirichletCapacity volume K B).toReal` representing the distributional Laplacian
`-Δ w_K` on `C_c^∞(B)`. -/
public theorem exists_equilibriumMeasure_of_capPotential
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Opens (EuclideanSpace ℝ ι)} (hB : volume (B : Set (EuclideanSpace ℝ ι)) ≠ ⊤)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _)) :
    let w := lapCapPot hB hK hKB
    ∃ ν : Measure (EuclideanSpace ℝ ι),
      ν.Regular ∧ IsFiniteMeasure ν ∧ ν Kᶜ = 0 ∧
        ν.real K = (dirichletCapacity volume K B).toReal ∧
        ∀ φ : 𝓓(B, ℝ),
          ∫ y, (φ : EuclideanSpace ℝ ι → ℝ) y ∂ν =
            energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
              (w : W1p volume B 2) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  intro w
  let a₁ : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun _ ↦ 1
  let L₀ : 𝓓(B, ℝ) → ℝ := fun φ ↦
    energyFormH1 a₁ 0 0 (w : W1p volume B 2) (W1p.ofTestFunctionₗ volume B 2 φ)
  have hL₀_add : ∀ φ ψ : 𝓓(B, ℝ), L₀ (φ + ψ) = L₀ φ + L₀ ψ := fun φ ψ ↦ by
    dsimp only [L₀]
    rw [map_add, energyFormH1_add_right (hcoeff := memLp_energyIntegrand_const_one B)]
  have hL₀_smul : ∀ (c : ℝ) (φ : 𝓓(B, ℝ)), L₀ (c • φ) = c * L₀ φ := fun c φ ↦ by
    dsimp only [L₀]; rw [map_smul, energyFormH1_smul_right]
  have hL₀_sub : ∀ φ ψ : 𝓓(B, ℝ), L₀ (φ - ψ) = L₀ φ - L₀ ψ := fun φ ψ ↦ by
    dsimp only [L₀]
    rw [map_sub, energyFormH1_sub_right_capacitary_potential
      (hcoeff := memLp_energyIntegrand_const_one B)]
  have hL₀_nonneg : ∀ φ : 𝓓(B, ℝ),
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ ι → ℝ) x) → 0 ≤ L₀ φ := by
    intro φ hφ
    refine lapCapPot_isSupersolution hB hK hKB
      ⟨W1p.ofTestFunctionₗ volume B 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ] with x hx
    rw [hx]; exact hφ x
  have hL₀_zero_off_K : ∀ φ : 𝓓(B, ℝ),
      tsupport (φ : EuclideanSpace ℝ ι → ℝ) ⊆ Kᶜ → L₀ φ = 0 := by
    intro φ hφK
    let U : Opens (EuclideanSpace ℝ ι) :=
      ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩
    have hU : U ≤ B := sdiff_subset
    let φU : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
      fun x hx ↦ ⟨φ.tsupport_subset hx, hφK hx⟩⟩
    let vU : W1p0 volume U 2 :=
      ⟨W1p.ofTestFunctionₗ volume U 2 φU, W1p.ofTestFunctionₗ_mem_w1p0Submodule φU⟩
    have hext : (W1p0.extendByZeroL hU vU : W1p volume B 2) =
        W1p.ofTestFunctionₗ volume B 2 φ := by
      refine W1p.ext_value (Lp.ext ?_)
      have hval_ext : W1p.value (W1p0.extendByZeroL hU vU : W1p volume B 2) =ᵐ[volume.restrict B]
          (U : Set (EuclideanSpace ℝ ι)).indicator (W1p.value (vU : W1p volume U 2)) := by
        rw [W1p0.value_extendByZeroL hU vU]
        exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hU
          (W1p.value (vU : W1p volume U 2))
      have hφU_ae := (ae_restrict_iff' U.isOpen.measurableSet).mp
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := 2) φU)
      filter_upwards [hval_ext, ae_restrict_of_ae hφU_ae,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ] with x hx1 hx2 hx3
      rw [hx1, hx3]
      by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
      · rw [indicator_of_mem hxU]; exact hx2 hxU
      · rw [indicator_of_notMem hxU]
        exact (image_eq_zero_of_notMem_tsupport fun hc ↦ hxU (φU.tsupport_subset hc)).symm
    have hharm : energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
        (W1p.restrictL hU (w : W1p volume B 2)) (vU : W1p volume U 2) = 0 :=
      lapCapPot_isHarmonic_sdiff hB hK hKB vU
    rw [energyFormH1_restrictL, hext] at hharm
    exact hharm
  obtain ⟨χ, hχ_nhds, hχ_rng⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := B) hK hKB
  have hχ_one : K ⊆ interior ((χ : EuclideanSpace ℝ ι → ℝ) ⁻¹' {1}) :=
    subset_interior_iff_mem_nhdsSet.mpr hχ_nhds
  have hL₀_χ_eq : L₀ χ = (dirichletCapacity volume K B).toReal :=
    energyFormH1_capPotential_cutoff hB hK hKB χ hχ_one
  have hL₀_χ_nonneg : 0 ≤ L₀ χ := hL₀_nonneg χ fun x ↦ (hχ_rng x).1
  let mulχ : ∀ (g : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ (∞ : ℕ∞ω) g → 𝓓(B, ℝ) :=
    fun g hg ↦ ⟨fun x ↦ (χ : EuclideanSpace ℝ ι → ℝ) x * g x,
      χ.contDiff.mul hg, χ.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  have hL₀_mulχ_bound : ∀ {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ (∞ : ℕ∞ω) g) {M : ℝ},
      (∀ x, |g x| ≤ M) → |L₀ (mulχ g hg)| ≤ M * L₀ χ := by
    intro g hg M hM
    have hpos1 : 0 ≤ L₀ (M • χ - mulχ g hg) := hL₀_nonneg _ fun x ↦ by
      change 0 ≤ M * (χ : EuclideanSpace ℝ ι → ℝ) x -
        (χ : EuclideanSpace ℝ ι → ℝ) x * g x
      have := (abs_le.mp (hM x)).2; nlinarith [(hχ_rng x).1]
    have hpos2 : 0 ≤ L₀ (M • χ + mulχ g hg) := hL₀_nonneg _ fun x ↦ by
      change 0 ≤ M * (χ : EuclideanSpace ℝ ι → ℝ) x +
        (χ : EuclideanSpace ℝ ι → ℝ) x * g x
      have := (abs_le.mp (hM x)).1; nlinarith [(hχ_rng x).1]
    rw [hL₀_sub, hL₀_smul] at hpos1; rw [hL₀_add, hL₀_smul] at hpos2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ ι) :=
    fun k ↦ ContDiffBump.shrinking (c := 0) one_pos k
  let conv : C_c(EuclideanSpace ℝ ι, ℝ) → ℕ → EuclideanSpace ℝ ι → ℝ :=
    fun f k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : _ → ℝ)
  have hconv_cd : ∀ (f : C_c(EuclideanSpace ℝ ι, ℝ)) (k : ℕ),
      ContDiff ℝ (∞ : ℕ∞ω) (conv f k) :=
    fun f k ↦ ((ρ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).contDiff_normed f.continuous.locallyIntegrable
  have hconv_unif : ∀ f : C_c(EuclideanSpace ℝ ι, ℝ),
      TendstoUniformly (conv f) (f : EuclideanSpace ℝ ι → ℝ) atTop := fun f ↦
    ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous)
  let seq : C_c(EuclideanSpace ℝ ι, ℝ) → ℕ → ℝ :=
    fun f k ↦ L₀ (mulχ (conv f k) (hconv_cd f k))
  have hseq_cauchy : ∀ f : C_c(EuclideanSpace ℝ ι, ℝ), CauchySeq (seq f) := by
    intro f
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * (L₀ χ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp (hconv_unif f)) (δ / 2) (half_pos hδ))
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff : mulχ (conv f k) (hconv_cd f k) - mulχ (conv f m) (hconv_cd f m) =
        mulχ (fun x ↦ conv f k x - conv f m x) ((hconv_cd f k).sub (hconv_cd f m)) := by
      ext x; exact (mul_sub _ _ _).symm
    have hsub_le : ∀ x, |conv f k x - conv f m x| ≤ δ := fun x ↦ by
      have h1 : |f x - conv f k x| < δ / 2 := by simpa [Real.dist_eq] using hN k hk x
      have h2 : |f x - conv f m x| < δ / 2 := by simpa [Real.dist_eq] using hN m hm x
      have h3 := abs_sub_le (conv f k x) (f x) (conv f m x)
      rw [abs_sub_comm (conv f k x) (f x)] at h3; linarith
    have hbd : |seq f k - seq f m| ≤ δ * L₀ χ := by
      dsimp only [seq]; rw [← hL₀_sub, hdiff]
      exact hL₀_mulχ_bound ((hconv_cd f k).sub (hconv_cd f m)) hsub_le
    calc |seq f k - seq f m| ≤ δ * L₀ χ := hbd
      _ ≤ δ * (L₀ χ + 1) := by nlinarith
      _ = ε / 2 := by dsimp only [δ]; field_simp
      _ < ε := half_lt_self hε
  let Λ_fun : C_c(EuclideanSpace ℝ ι, ℝ) → ℝ := fun f ↦ limUnder atTop (seq f)
  have hΛ_tend : ∀ f : C_c(EuclideanSpace ℝ ι, ℝ), Tendsto (seq f) atTop (𝓝 (Λ_fun f)) :=
    fun f ↦ (hseq_cauchy f).tendsto_limUnder
  have hΛ_add : ∀ f g : C_c(EuclideanSpace ℝ ι, ℝ), Λ_fun (f + g) = Λ_fun f + Λ_fun g := by
    intro f g
    have heq : ∀ k, seq (f + g) k = seq f k + seq g k := fun k ↦ by
      dsimp only [seq]; rw [← hL₀_add]; congr 1; ext x
      have hf_ex := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).continuous_normed
        (f.continuous.locallyIntegrable (μ := volume))
      have hg_ex := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).continuous_normed
        (g.continuous.locallyIntegrable (μ := volume))
      have hconv_add : conv (f + g) k x = conv f k x + conv g k x := by
        simpa [conv] using congrFun (hf_ex.distrib_add hg_ex) x
      change (χ : _ → ℝ) x * conv (f + g) k x =
        (χ : _ → ℝ) x * conv f k x + (χ : _ → ℝ) x * conv g k x
      rw [hconv_add, mul_add]
    exact tendsto_nhds_unique ((hΛ_tend (f + g)).congr heq) ((hΛ_tend f).add (hΛ_tend g))
  have hΛ_smul : ∀ (c : ℝ) (f : C_c(EuclideanSpace ℝ ι, ℝ)), Λ_fun (c • f) = c * Λ_fun f := by
    intro c f
    have heq : ∀ k, seq (c • f) k = c * seq f k := fun k ↦ by
      dsimp only [seq]; rw [← hL₀_smul]; congr 1; ext x
      have hconv_smul : conv (c • f) k x = c * conv f k x := by
        have := congrFun (convolution_smul (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
          (f := (ρ k).normed volume) (g := (f : EuclideanSpace ℝ ι → ℝ)) (y := c)) x
        simpa [conv, smul_eq_mul] using this
      change (χ : _ → ℝ) x * conv (c • f) k x = c * ((χ : _ → ℝ) x * conv f k x)
      rw [hconv_smul]; ring
    exact tendsto_nhds_unique ((hΛ_tend (c • f)).congr heq) ((hΛ_tend f).const_mul c)
  have hΛ_nonneg : ∀ f : C_c(EuclideanSpace ℝ ι, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ Λ_fun f := by
    intro f hf
    refine ge_of_tendsto' (hΛ_tend f) fun k ↦ hL₀_nonneg _ fun x ↦ ?_
    change 0 ≤ (χ : EuclideanSpace ℝ ι → ℝ) x * conv f k x
    refine mul_nonneg (hχ_rng x).1 ?_
    exact integral_nonneg fun t ↦ mul_nonneg ((ρ k).nonneg_normed t) (hf (x - t))
  let Λ : C_c(EuclideanSpace ℝ ι, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ_fun
      map_add' := hΛ_add
      map_smul' := fun c f ↦ by simpa [smul_eq_mul] using hΛ_smul c f
      monotone' := fun f g hfg ↦ by
        have hpos : 0 ≤ Λ_fun (g - f) := hΛ_nonneg (g - f) fun x ↦ sub_nonneg.mpr (hfg x)
        have hsub : Λ_fun (g - f) = Λ_fun g - Λ_fun f := by
          rw [sub_eq_add_neg, hΛ_add, ← neg_one_smul ℝ f, hΛ_smul]; ring
        linarith }
  let ν : Measure (EuclideanSpace ℝ ι) := RealRMK.rieszMeasure Λ
  have hν_reg : ν.Regular := RealRMK.regular_rieszMeasure Λ
  have hΛ_zero_off_K : ∀ f : C_c(EuclideanSpace ℝ ι, ℝ),
      tsupport (f : EuclideanSpace ℝ ι → ℝ) ⊆ Kᶜ → Λ f = 0 := by
    intro f hfK
    obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open (isClosed_tsupport f).isOpen_compl
      (subset_compl_comm.mp hfK)
    have hev : ∀ᶠ k in atTop, seq f k = 0 := by
      filter_upwards [(ContDiffBump.tendsto_rOut_shrinking one_pos).eventually (gt_mem_nhds hδ)]
        with k hk
      refine hL₀_zero_off_K _ ?_
      refine (tsupport_mul_subset_right).trans ?_
      refine (ContDiffBump.tsupport_normed_convolution_subset (ρ k)).trans ?_
      intro x hx hxK
      rcases Set.mem_add.mp hx with ⟨u, hu, y, hy, rfl⟩
      have hdist : dist y (u + y) < δ := by
        rw [dist_eq_norm, sub_add_cancel_right, norm_neg]
        exact (mem_closedBall_zero_iff.mp hu).trans_lt hk
      exact hδK (mem_thickening_iff.mpr ⟨u + y, hxK, hdist⟩) hy
    exact tendsto_nhds_unique (hΛ_tend f) (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hν_compl : ν Kᶜ = 0 := by
    rw [hK.isClosed.isOpen_compl.measure_eq_iSup_isCompact ν]
    refine iSup_eq_bot.mpr fun L ↦ iSup_eq_bot.mpr fun hLK ↦ iSup_eq_bot.mpr fun hL ↦ ?_
    obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_cpt, hψ_ts⟩ :=
      hL.exists_contDiff_cutoff hK.isClosed.isOpen_compl hLK
    let f : C_c(EuclideanSpace ℝ ι, ℝ) := ⟨⟨ψ, hψ_cd.continuous⟩, hψ_cpt⟩
    have hL_fin : ν L < ⊤ := hL.measure_lt_top
    have hle : ν.real L ≤ ∫ x, f x ∂ν := by
      rw [← integral_indicator_one hL.measurableSet]
      refine integral_mono
        ((continuousOn_const.integrableOn_compact hL).integrable_indicator hL.measurableSet)
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) fun x ↦ ?_
      by_cases hx : x ∈ L
      · rw [indicator_of_mem hx]
        exact le_of_eq (interior_subset (hψ_one hx) : ψ x = 1).symm
      · simp [indicator_of_notMem hx, f, (hψ_rng (mem_range_self x)).1]
    have hf0 : ∫ x, f x ∂ν = 0 := by
      rw [RealRMK.integral_rieszMeasure Λ f]; exact hΛ_zero_off_K f hψ_ts
    have hreal0 : ν.real L = 0 := le_antisymm (hle.trans_eq hf0) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right hL_fin.ne
  have hν_fin : IsFiniteMeasure ν := ⟨by
    calc ν univ = ν (K ∪ Kᶜ) := by rw [union_compl_self]
      _ ≤ ν K + ν Kᶜ := measure_union_le K Kᶜ
      _ = ν K := by rw [hν_compl, add_zero]
      _ < ⊤ := hK.measure_lt_top⟩
  have hν_test : ∀ φ : 𝓓(B, ℝ), ∫ y, (φ : EuclideanSpace ℝ ι → ℝ) y ∂ν = L₀ φ := by
    intro φ
    let φc : C_c(EuclideanSpace ℝ ι, ℝ) := ⟨⟨φ, φ.contDiff.continuous⟩, φ.hasCompactSupport⟩
    have h1 : ∫ y, (φ : EuclideanSpace ℝ ι → ℝ) y ∂ν = Λ φc :=
      RealRMK.integral_rieszMeasure Λ φc
    have h2 : Tendsto (seq φc) atTop (𝓝 (L₀ (mulχ φ φ.contDiff))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε / (2 * (L₀ χ + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformly_iff.mp (hconv_unif φc)) δ hδ)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hdiff : mulχ (conv φc k) (hconv_cd φc k) - mulχ φ φ.contDiff =
          mulχ (fun x ↦ conv φc k x - (φ : EuclideanSpace ℝ ι → ℝ) x)
            ((hconv_cd φc k).sub φ.contDiff) := by
        ext x; exact (mul_sub _ _ _).symm
      have hbd : |seq φc k - L₀ (mulχ φ φ.contDiff)| ≤ δ * L₀ χ := by
        dsimp only [seq]; rw [← hL₀_sub, hdiff]
        exact hL₀_mulχ_bound ((hconv_cd φc k).sub φ.contDiff) fun x ↦ by
          have := hN k hk x; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
      calc |seq φc k - L₀ (mulχ φ φ.contDiff)| ≤ δ * L₀ χ := hbd
        _ ≤ δ * (L₀ χ + 1) := by nlinarith
        _ = ε / 2 := by dsimp only [δ]; field_simp
        _ < ε := half_lt_self hε
    have h3 : L₀ (mulχ φ φ.contDiff) = L₀ φ := by
      have hsub0 : L₀ (φ - mulχ φ φ.contDiff) = 0 := by
        refine hL₀_zero_off_K _ ?_
        have hcl : tsupport ((φ - mulχ φ φ.contDiff : 𝓓(B, ℝ)) :
            EuclideanSpace ℝ ι → ℝ) ⊆
            (interior ((χ : EuclideanSpace ℝ ι → ℝ) ⁻¹' {1}))ᶜ := by
          refine closure_minimal ?_ isOpen_interior.isClosed_compl
          intro x hx hxint; apply hx
          change (φ : EuclideanSpace ℝ ι → ℝ) x -
            (χ : EuclideanSpace ℝ ι → ℝ) x * (φ : EuclideanSpace ℝ ι → ℝ) x = 0
          rw [(interior_subset hxint : (χ : EuclideanSpace ℝ ι → ℝ) x = 1), one_mul, sub_self]
        exact hcl.trans (compl_subset_compl.mpr hχ_one)
      rw [hL₀_sub] at hsub0; linarith
    rw [h1, show Λ φc = Λ_fun φc from rfl, tendsto_nhds_unique (hΛ_tend φc) h2, h3]
  have hν_mass : ν.real K = (dirichletCapacity volume K B).toReal := by
    have haeK : ∀ᵐ y ∂ν, y ∈ K := mem_ae_iff.mpr hν_compl
    have hχ_eq : (χ : EuclideanSpace ℝ ι → ℝ) =ᵐ[ν]
        K.indicator (1 : EuclideanSpace ℝ ι → ℝ) := by
      filter_upwards [haeK] with y hy
      rw [indicator_of_mem hy]
      exact interior_subset (hχ_one hy)
    rw [← integral_indicator_one hK.measurableSet, ← integral_congr_ae hχ_eq,
      hν_test χ, hL₀_χ_eq]
  exact ⟨ν, hν_reg, hν_fin, hν_compl, hν_mass, hν_test⟩

end RieszEquilibriumMeasure

/-! ### 3. Identification of `greenPot n ν` with `capPotential` -/

section IdentificationWithGreenPot

private theorem weaklyHarmonicOn_sub_greenPot {n : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hνK : ν Kᶜ = 0)
    (hν_test : ∀ φ : 𝓓(unitBallOpens n, ℝ),
      ∫ y, (φ : EuclideanSpace ℝ (Fin n) → ℝ) y ∂ν =
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (unitBallCapPot hK hK_sub : W1p volume (unitBallOpens n) 2)
          (W1p.ofTestFunctionₗ volume (unitBallOpens n) 2 φ)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := unitBallOpens n
    let w := unitBallCapPot hK hK_sub
    WeaklyHarmonicOn volume B₁ (fun x ↦ W1p.value (w : W1p volume B₁ 2) x - greenPot n ν x) := by
  intro B₁ w
  have hν_ball : ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK_sub) hνK
  have hlint : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n ν x < ⊤ :=
    lintegral_ball_greenPotExt_lt_top hn hν_ball
  have hgp_meas : Measurable (greenPotExt n ν) :=
    (measurable_ballGreenKernelExt n).lintegral_prod_right'
  have hgp_int : IntegrableOn (greenPot n ν) (B₁ : Set (EuclideanSpace ℝ (Fin n))) volume :=
    integrable_toReal_of_lintegral_ne_top hgp_meas.aemeasurable hlint.ne
  have hgp_fin_ae : ∀ᵐ x ∂volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))),
      greenPotExt n ν x < ⊤ :=
    ae_lt_top hgp_meas hlint.ne
  have haeK : ∀ᵐ y ∂ν, y ∈ K := mem_ae_iff.mpr hνK
  refine weaklyHarmonicOn_iff.mpr
    ⟨(W1p.hasWeakFDerivOn (w : W1p volume B₁ 2)).locallyIntegrableOn.sub
      hgp_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hΔ_cont : Continuous (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :=
    (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔ_supp : ∀ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := fun x hx ↦ by
    rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hx)).eq_of_nhds,
      show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      laplacian_const, Pi.zero_apply]
  have hΔ_cpt : HasCompactSupport (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ by
      by_contra hxn; exact hx (hΔ_supp x hxn)
  obtain ⟨M, hM⟩ := hΔ_cont.abs.bddAbove_range_of_hasCompactSupport hΔ_cpt.abs
  have hM_bound : ∀ x, |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤ max M 0 := fun x ↦
    (hM (mem_range_self x)).trans (le_max_left _ _)
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hw_eq : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • W1p.value (w : W1p volume B₁ 2) x =
      -(∫ y, (φ : EuclideanSpace ℝ (Fin n) → ℝ) y ∂ν) := by
    rw [(W1p.hasWeakFDerivOn (w : W1p volume B₁ 2)).integral_laplacian_smul_eq_neg_integral_inner φ,
      hν_test φ, energyFormH1_zero_zero_eq_setIntegral]
    congr 1
    simp_rw [real_inner_comm (W1p.gradient (w : W1p volume B₁ 2) _)]
    rw [← φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_one_apply]
    exact EuclideanSpace.inner_eq_star_dotProduct _ _
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    if p.1 = p.2 then 0 else Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) p.1 * ballGreenKernel n p.1 p.2
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ measurable_const
      ((hΔ_cont.measurable.comp measurable_fst).mul (TauCeti.measurable_ballGreenKernel n))
    exact measurableSet_eq_fun measurable_fst measurable_snd
  have hF_int : Integrable F ((volume.restrict (B₁ : Set _)).prod ν) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    have hprod_le : ∫⁻ p, ‖F p‖ₑ ∂((volume.restrict (B₁ : Set _)).prod ν) ≤
        ENNReal.ofReal M' * ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n ν x := by
      rw [lintegral_prod _ hF_meas.eNorm.aemeasurable, ← lintegral_const_mul _ hgp_meas]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem B₁.isOpen.measurableSet] with x hxB
      have hx' : ‖x‖ < 1 := by simpa [B₁, unitBallOpens] using hxB
      have hbm : Measurable (ballGreenKernelExt n x) :=
        (measurable_ballGreenKernelExt n).comp (measurable_const.prodMk measurable_id)
      rw [greenPotExt_def, ← lintegral_const_mul _ hbm]
      refine lintegral_mono_ae ?_
      filter_upwards [haeK] with y hyK
      have hy' : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hK_sub hyK : ‖y‖ ≤ 1 / 4) (by norm_num)
      dsimp only [F]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        rw [ballGreenKernelExt_of_ne n hxy, Real.eNorm_eq_ofReal_abs, abs_mul,
          abs_of_nonneg (ballGreenKernel_pos (by omega) hx' hy' (Ne.symm hxy)).le,
          ENNReal.ofReal_mul (abs_nonneg _)]
        gcongr; exact hM_bound x
    exact hprod_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint)
  have hgp_eq : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • greenPot n ν x =
      -(∫ y, (φ : EuclideanSpace ℝ (Fin n) → ℝ) y ∂ν) := by
    have h1 : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • greenPot n ν x =
        ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
          Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * greenPot n ν x := by
      rw [← integral_indicator B₁.isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxB : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n)))
      · simp [indicator_of_mem hxB]
      · simp [indicator_of_notMem hxB, hΔ_supp x fun hc ↦ hxB (φ.tsupport_subset hc)]
    have h2 : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
          Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * greenPot n ν x =
        ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ∫ y, F (x, y) ∂ν := by
      refine setIntegral_congr_ae B₁.isOpen.measurableSet ?_
      filter_upwards [(ae_restrict_iff' B₁.isOpen.measurableSet).mp hgp_fin_ae] with x hxfin' hxB
      obtain ⟨hzero, _, hgp_int_x⟩ := greenPot_eq_integral hn hν_ball hxB (hxfin' hxB)
      rw [hgp_int_x, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hzero] with y hxy
      simp [F, Ne.symm hxy]
    rw [h1, h2, integral_integral_swap hF_int]
    have h3 : (fun y ↦ ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), F (x, y)) =ᵐ[ν]
        fun y ↦ -(φ : EuclideanSpace ℝ (Fin n) → ℝ) y := by
      filter_upwards [haeK] with y hyK
      have hy1 : ‖y‖ ≤ 1 := le_trans (by simpa using hK_sub hyK : ‖y‖ ≤ 1 / 4) (by norm_num)
      have hset : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), F (x, y) =
          ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ballGreenKernel n y x := by
        rw [← integral_indicator B₁.isOpen.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with x hxy
        have hxy' : x ≠ y := hxy
        by_cases hxB : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n)))
        · simp [indicator_of_mem hxB, F, hxy', ballGreenKernel_comm]
        · simp [indicator_of_notMem hxB, hΔ_supp x fun hc ↦ hxB (φ.tsupport_subset hc)]
      rw [hset, integral_laplacian_mul_ballGreenKernel (by omega) (by omega) hy1 φ]
    rw [integral_congr_ae h3, integral_neg]
  have hint_w : Integrable
      (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • W1p.value (w : W1p volume B₁ 2) x)
      volume := by
    have _ : IsFiniteMeasure (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hw_int : IntegrableOn (W1p.value (w : W1p volume B₁ 2)) (B₁ : Set _) volume :=
      (Lp.memLp (W1p.value (w : W1p volume B₁ 2))).integrable one_le_two
    have h1 : IntegrableOn (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        W1p.value (w : W1p volume B₁ 2) x) (B₁ : Set _) volume :=
      (hw_int.norm.const_mul M').mono'
        ((hΔ_cont.measurable.aestronglyMeasurable.restrict).mul hw_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM_bound x) (norm_nonneg _))
    rw [← integrable_indicator_iff B₁.isOpen.measurableSet] at h1
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hxB : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n)))
    · simp [indicator_of_mem hxB]
    · simp [indicator_of_notMem hxB, hΔ_supp x fun hc ↦ hxB (φ.tsupport_subset hc)]
  have hint_gp : Integrable
      (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • greenPot n ν x) volume := by
    have h1 : IntegrableOn (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * greenPot n ν x)
        (B₁ : Set (EuclideanSpace ℝ (Fin n))) volume :=
      (hgp_int.const_mul M').mono'
        ((hΔ_cont.measurable.aestronglyMeasurable.restrict).mul hgp_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (greenPot_nonneg n ν x)]
          exact mul_le_mul_of_nonneg_right (hM_bound x) (greenPot_nonneg n ν x))
    rw [← integrable_indicator_iff B₁.isOpen.measurableSet] at h1
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hxB : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n)))
    · simp [indicator_of_mem hxB]
    · simp [indicator_of_notMem hxB, hΔ_supp x fun hc ↦ hxB (φ.tsupport_subset hc)]
  simp_rw [smul_sub]
  rw [integral_sub hint_w hint_gp, hw_eq, hgp_eq, sub_self]

private theorem exists_radialBarrier_w1p {n : ℕ} :
    let A : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨ball 0 1 \ closedBall 0 (1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩
    let c_half : ℝ := newtonConst n * ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1)
    let b : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 * c_half⁻¹ * ballGreenKernel n 0 x
    ∃ b_w : W1p volume A 2,
      (∀ᵐ x ∂volume.restrict (A : Set (EuclideanSpace ℝ (Fin n))), W1p.value b_w x = b x) ∧
      ∀ v : W1p0 volume A 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 b_w
          (v : W1p volume A 2) = 0 := by
  intro A c_half b
  obtain ⟨ψ₀, hψ₀_cd, _, hψ₀_one, _, hψ₀_ts⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 3 / 8))
  obtain ⟨ψ₂, hψ₂_cd, _, hψ₂_one, hψ₂_cpt, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2))
  let b_fun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ((1 - ψ₀ x) * ψ₂ x) * b x
  have hb_fun_cd : ContDiff ℝ (∞ : ℕ∞ω) b_fun := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < 1 / 4
    · have h1 : ∀ᶠ y in 𝓝 x, ψ₀ y = 1 :=
        mem_interior_iff_mem_nhds.mp (hψ₀_one (mem_closedBall_zero_iff.mpr hx.le))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (h1.mono fun y hy ↦ by simp [b_fun, hy])
    · have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; norm_num at hx
      have hcd_b : ContDiffAt ℝ (∞ : ℕ∞ω) b x := by
        have heq : b = fun y ↦
            2 * c_half⁻¹ * (newtonConst n * (‖y‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) - newtonConst n) := by
          funext y; dsimp only [b]
          rw [ballGreenKernel_def, sub_zero, ballGreenCorrector_zero_left, newtonianKernel_def,
            ← newtonConst_eq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y),
            show ((2 : ℕ) : ℝ) * ((2 - (n : ℝ)) / 2) = 2 - (n : ℝ) by push_cast; ring]
        rw [heq]
        have hpow : ContDiffAt ℝ (∞ : ℕ∞ω)
            (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2) ^ ((2 - (n : ℝ)) / 2)) x :=
          (Real.contDiffAt_rpow_const_of_ne (n := (∞ : ℕ∞ω)) (p := (2 - (n : ℝ)) / 2)
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0))).comp x (contDiff_norm_sq ℝ).contDiffAt
        exact contDiffAt_const.mul ((contDiffAt_const.mul hpow).sub contDiffAt_const)
      exact (((contDiffAt_const.sub hψ₀_cd.contDiffAt).mul hψ₂_cd.contDiffAt).mul hcd_b)
  have hb_fun_cpt : HasCompactSupport b_fun :=
    HasCompactSupport.of_support_subset_isCompact hψ₂_cpt.isCompact fun x hx ↦ by
      by_contra hnot; exact hx (by simp [b_fun, image_eq_zero_of_notMem_tsupport hnot])
  let b_test : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    ⟨b_fun, hb_fun_cd, hb_fun_cpt, subset_univ _⟩
  let b_w : W1p volume A 2 := W1p.restrictL (le_top : A ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 b_test)
  have hb_w_val : ∀ᵐ x ∂volume.restrict (A : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value b_w x = b x := by
    have htop := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 2) b_test
    filter_upwards [W1p.value_restrictL_ae (le_top : A ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 b_test),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : A ≤ ⊤)) htop,
      ae_restrict_mem A.isOpen.measurableSet] with x hres htv hxA
    rw [hres, htv]
    have hnorm_gt : 1 / 2 < ‖x‖ := by
      have := hxA.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this
    have hnorm_lt : ‖x‖ < 1 := by simpa using hxA.1
    have hψ₀0 : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hc ↦ by
      have : ‖x‖ < 3 / 8 := by simpa using hψ₀_ts hc
      linarith
    have hψ₂1 : ψ₂ x = 1 :=
      interior_subset (hψ₂_one (mem_closedBall_zero_iff.mpr (by linarith)))
    change ((1 - ψ₀ x) * ψ₂ x) * b x = b x; rw [hψ₀0, hψ₂1]; ring
  refine ⟨b_w, hb_w_val, ?_⟩
  have hcoeff := memLp_energyIntegrand_const_one A
  have hcl : IsClosed {z : W1p volume A 2 |
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 b_w z = 0} := by
    have heq : {z : W1p volume A 2 |
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 b_w z = 0} =
        (energyFormH1L hcoeff b_w) ⁻¹' {0} := by
      ext z; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, energyFormH1L_apply]
    rw [heq]; exact isClosed_singleton.preimage (energyFormH1L hcoeff b_w).continuous
  have hsub : w1p0Submodule volume A 2 ≤
      {z : W1p volume A 2 |
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 b_w z = 0} := by
    refine w1p0Submodule_subset_of_isClosed hcl fun φ ↦ ?_
    change energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 b_w
      (W1p.ofTestFunctionₗ volume A 2 φ) = 0
    have h1 : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • W1p.value b_w x =
        -energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 b_w
          (W1p.ofTestFunctionₗ volume A 2 φ) := by
      rw [(W1p.hasWeakFDerivOn b_w).integral_laplacian_smul_eq_neg_integral_inner φ,
        energyFormH1_zero_zero_eq_setIntegral]
      congr 1
      simp_rw [real_inner_comm (W1p.gradient b_w _)]
      rw [← φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_one_apply]
      exact EuclideanSpace.inner_eq_star_dotProduct _ _
    have hb_h : HarmonicOnNhd b (A : Set (EuclideanSpace ℝ (Fin n))) := by
      have hbg : HarmonicOnNhd (ballGreenKernel n 0) (A : Set (EuclideanSpace ℝ (Fin n))) :=
        (harmonicOnNhd_ballGreenKernel (by norm_num : ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ 1)).mono
          fun x hx ↦ ⟨by simpa using hx.1, fun h0 ↦ hx.2 (by rw [h0]; simp)⟩
      exact hbg.const_smul (c := 2 * c_half⁻¹)
    have h2 : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • W1p.value b_w x =
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • b x := by
      have hΔ_supp : ∀ x ∉ (A : Set (EuclideanSpace ℝ (Fin n))),
          Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := fun x hxA ↦ by
        rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp
          fun hc ↦ hxA (φ.tsupport_subset hc))).eq_of_nhds,
          show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          laplacian_const, Pi.zero_apply]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' A.isOpen.measurableSet).mp hb_w_val] with x hx
      by_cases hxA : x ∈ (A : Set (EuclideanSpace ℝ (Fin n)))
      · rw [hx hxA]
      · rw [hΔ_supp x hxA, zero_smul, zero_smul]
    linarith [hb_h.integral_laplacian_smul_eq_zero (μ := volume) φ]
  exact fun v ↦ hsub v.property

private theorem sub_barrier_posPart_mem_w1p0 {n : ℕ}
    {w : W1p0 volume (unitBallOpens n) 2}
    (hw0 : ∀ᵐ x ∂volume.restrict (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ W1p.value (w : W1p volume (unitBallOpens n) 2) x)
    (hw1 : ∀ᵐ x ∂volume.restrict (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (w : W1p volume (unitBallOpens n) 2) x ≤ 1)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} {r₀ : ℝ} (hr₀_gt : (1 / 2 : ℝ) < r₀)
    (hb_ge_one : ∀ x : EuclideanSpace ℝ (Fin n), 1 / 2 < ‖x‖ → ‖x‖ ≤ r₀ → 1 ≤ b x)
    (hb_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2), 0 ≤ b x)
    (b_w : W1p volume ⟨ball 0 1 \ closedBall 0 (1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩ 2)
    (hb_w_val : ∀ᵐ x ∂volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2)), W1p.value b_w x = b x) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := unitBallOpens n
    let A : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨ball 0 1 \ closedBall 0 (1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩
    W1p.posPart (by norm_num)
      (W1p.restrictL (sdiff_subset : A ≤ B₁) (w : W1p volume B₁ 2) - b_w) ∈
        w1p0Submodule volume A 2 := by
  intro B₁ A
  have hA_B₁ : A ≤ B₁ := sdiff_subset
  let diff : W1p volume A 2 := W1p.restrictL hA_B₁ (w : W1p volume B₁ 2) - b_w
  obtain ⟨ψ_in, M_in, hψin_cd, hψin_rng, hψin_one, _, hψin_ts, hM_in, hψM, hgM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
      ((1 / 2 + r₀) / 2)).exists_contDiff_cutoff_with_bounds
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := r₀))
      (closedBall_subset_ball (by linarith))
  let ψ_out : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - ψ_in x
  have hψout_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ_out := contDiff_const.sub hψin_cd
  have hψout_ts : tsupport ψ_out ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ := by
    have hcl : tsupport ψ_out ⊆ (interior (ψ_in ⁻¹' {1}))ᶜ :=
      closure_minimal (fun x hx hxint ↦ by
        have h1 : ψ_in x = 1 := interior_subset hxint
        exact hx (by simp [ψ_out, h1])) isOpen_interior.isClosed_compl
    exact hcl.trans (compl_subset_compl.mpr
      ((closedBall_subset_closedBall (by linarith)).trans hψin_one))
  have hM_out : 0 ≤ M_in + 1 := by linarith
  have hψout_M : ∀ x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n))), |ψ_out x| ≤ M_in + 1 := fun x _ ↦ by
    calc |1 - ψ_in x| ≤ |1| + |ψ_in x| := abs_sub 1 (ψ_in x)
      _ ≤ 1 + M_in := by rw [abs_one]; linarith [hψM x]
      _ = M_in + 1 := add_comm _ _
  have hψout_gM : ∀ x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n))),
      ‖gradient ψ_out x‖ ≤ M_in + 1 := fun x _ ↦ by
    have hgrad : gradient ψ_out x = -(gradient ψ_in x) := by
      have h1 : fderiv ℝ ψ_out x = -(fderiv ℝ ψ_in x) := by
        change fderiv ℝ (fun y ↦ 1 - ψ_in y) x = _; rw [fderiv_const_sub]
      simp [gradient, h1]
    rw [hgrad, norm_neg]; linarith [hgM x]
  have hloc_mem := W1p.localizeL_restrictL_mem_w1p0Submodule (μ := volume) (p := 2) (Ω := B₁)
    (V := A) hψout_cd hM_out hψout_M hψout_gM (fun _ hx ↦ hA_B₁ hx.1)
    (fun _ hx ↦ ⟨hx.1, hψout_ts hx.2⟩) w.property
  have hpp_ae : ∀ᵐ x ∂volume.restrict (A : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (W1p.posPart (by norm_num) diff) x = max (W1p.value diff x) 0 := by
    have h1 := W1p.value_posPart (by norm_num) diff
    filter_upwards [congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) h1 ▸
      Lp.coeFn_posPart (W1p.value diff)] with x hx
    exact hx
  refine mem_w1p0Submodule_of_nonneg_of_le_mem
    (hpp_ae.mono fun x hx ↦ by rw [hx]; exact le_max_right _ _) ?_ hloc_mem
  have hBA_eq : ((B₁ ⊓ A : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = (A : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA_B₁ h, h⟩⟩
  have hres_BA : ∀ᵐ x ∂volume.restrict (A : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (W1p.restrictL (inf_le_left : B₁ ⊓ A ≤ B₁) (w : W1p volume B₁ 2)) x =
        W1p.value (w : W1p volume B₁ 2) x := by
    rw [← hBA_eq]
    exact W1p.value_restrictL_ae (inf_le_left : B₁ ⊓ A ≤ B₁) (w : W1p volume B₁ 2)
  have hloc_ae := W1p.value_localizeL_ae (μ := volume) (p := 2) (inf_le_right : B₁ ⊓ A ≤ A)
    hψout_cd hM_out (fun x hx ↦ hψout_M x hx.1) (fun x hx ↦ hψout_gM x hx.1)
    (fun _ hx ↦ ⟨hA_B₁ hx.1, hx.1⟩) (W1p.restrictL inf_le_left (w : W1p volume B₁ 2))
  filter_upwards [hpp_ae, W1p.value_sub_ae (W1p.restrictL hA_B₁ (w : W1p volume B₁ 2)) b_w,
    W1p.value_restrictL_ae hA_B₁ (w : W1p volume B₁ 2), hb_w_val, hloc_ae, hres_BA,
    ae_restrict_of_ae_restrict_of_subset hA_B₁ hw0, ae_restrict_of_ae_restrict_of_subset hA_B₁ hw1,
    ae_restrict_mem A.isOpen.measurableSet] with x hpp hsub hres hb_v hloc hres2 hw0x hw1x hxA
  have hL : W1p.value (W1p.posPart (by norm_num) diff) x =
      max (W1p.value (w : W1p volume B₁ 2) x - b x) 0 := by
    have hdiff_x : W1p.value diff x = W1p.value (w : W1p volume B₁ 2) x - b x := by
      change W1p.value (W1p.restrictL hA_B₁ (w : W1p volume B₁ 2) - b_w) x = _
      rw [hsub, Pi.sub_apply, hres, hb_v]
    rw [hpp, hdiff_x]
  have hR : _ = ψ_out x * W1p.value (w : W1p volume B₁ 2) x :=
    hloc.trans <| (indicator_of_mem (show x ∈ ((B₁ ⊓ A : Opens _) : Set _) from
      ⟨hA_B₁ hxA, hxA⟩) _).trans <| (smul_eq_mul _ _).trans (congrArg (ψ_out x * ·) hres2)
  refine hL.trans_le (le_trans ?_ hR.ge)
  have hψout_nn : 0 ≤ ψ_out x := sub_nonneg.mpr (hψin_rng (mem_range_self x)).2
  by_cases hxr : ‖x‖ ≤ r₀
  · have hnorm_gt : 1 / 2 < ‖x‖ := by
      have := hxA.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this
    rw [max_eq_right (by linarith [hb_ge_one x hnorm_gt hxr] :
      W1p.value (w : W1p volume B₁ 2) x - b x ≤ 0)]
    exact mul_nonneg hψout_nn hw0x
  · push Not at hxr
    have hψin0 : ψ_in x = 0 := image_eq_zero_of_notMem_tsupport fun hc ↦ by
      have : ‖x‖ < r₀ := by simpa using hψin_ts hc
      linarith
    have hψout1 : ψ_out x = 1 := by simp [ψ_out, hψin0]
    rw [hψout1, one_mul]
    exact max_le (by linarith [hb_nn x hxA]) hw0x

private theorem capPotential_ae_le_radial_barrier {n : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := unitBallOpens n
    let w := unitBallCapPot hK hK_sub
    let c_half : ℝ := newtonConst n * ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1)
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2)),
      W1p.value (w : W1p volume B₁ 2) x ≤ 2 * c_half⁻¹ * ballGreenKernel n 0 x := by
  intro B₁ w c_half
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf_gt : (1 : ℝ) < (1 / 2 : ℝ) ^ (2 - (n : ℝ)) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hc_pos : 0 < c_half := mul_pos (lsw_newtC_pos hn) (sub_pos.mpr hhalf_gt)
  let A : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨ball 0 1 \ closedBall 0 (1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩
  have hA_B₁ : A ≤ B₁ := sdiff_subset
  let b : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 * c_half⁻¹ * ballGreenKernel n 0 x
  have hb_formula : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      b x = 2 * ((‖x‖ ^ (2 - (n : ℝ)) - 1) / ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1)) := by
    intro x hx; dsimp only [b, c_half]
    rw [ballGreenKernel_def, sub_zero, newtonianKernel_def, ballGreenCorrector_zero_left]
    change 2 * (newtonConst n * ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1))⁻¹ *
        (newtonConst n * ‖x‖ ^ (2 - (n : ℝ)) - newtonConst n) = _
    have hnc : newtonConst n ≠ 0 := (lsw_newtC_pos hn).ne'
    have hden : (1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1 ≠ 0 := (sub_pos.mpr hhalf_gt).ne'
    field_simp
  have hrad_cont : ContinuousAt
      (fun t : ℝ ↦ 2 * ((t ^ (2 - (n : ℝ)) - 1) / ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1))) (1 / 2) :=
    continuousAt_const.mul (ContinuousAt.div_const
      ((ContinuousAt.rpow_const continuousAt_id (Or.inl (by norm_num))).sub continuousAt_const) _)
  have hrad_val :
      2 * (((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1) / ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1)) = 2 := by
    rw [div_self (sub_pos.mpr hhalf_gt).ne', mul_one]
  obtain ⟨δ, hδ_pos, hδ_ge⟩ := Metric.eventually_nhds_iff.mp
    (hrad_cont.eventually (lt_mem_nhds (by linarith : (1 : ℝ) < _)))
  let r₀ : ℝ := min (3 / 4) (1 / 2 + δ / 2)
  have hr₀_gt : (1 / 2 : ℝ) < r₀ := lt_min (by norm_num) (by linarith)
  have hb_ge_one : ∀ x : EuclideanSpace ℝ (Fin n), 1 / 2 < ‖x‖ → ‖x‖ ≤ r₀ → 1 ≤ b x := by
    intro x hlo hhi
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
    rw [hb_formula x hx0]
    have hdist : dist ‖x‖ (1 / 2) < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_right (3 / 4 : ℝ) (1 / 2 + δ / 2)]
    exact (hδ_ge hdist).le
  have hb_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2), 0 ≤ b x :=
    fun x hx ↦ mul_nonneg (by positivity)
      (ballGreenKernel_pos (by omega) (by simp) (by simpa using hx.1)
        (fun h ↦ hx.2 (by rw [h]; simp))).le
  obtain ⟨b_w, hb_w_val, hb_harm⟩ := exists_radialBarrier_w1p (n := n)
  let diff : W1p volume A 2 := W1p.restrictL hA_B₁ (w : W1p volume B₁ 2) - b_w
  have hdiff_harm : ∀ v : W1p0 volume A 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 diff (v : W1p volume A 2) = 0 := by
    intro v; dsimp only [diff]
    rw [energyFormH1_sub_left (hcoeff := memLp_energyIntegrand_const_one A), hb_harm v, sub_zero]
    let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1 \ K, isOpen_ball.sdiff hK.isClosed⟩
    have hAU : A ≤ U := fun x hx ↦
      ⟨hx.1, fun hxK ↦ hx.2 (hK_sub.trans (closedBall_subset_closedBall (by norm_num)) hxK)⟩
    have hUB : U ≤ B₁ := sdiff_subset
    have hcomp : W1p.restrictL hA_B₁ (w : W1p volume B₁ 2) =
        W1p.restrictL hAU (W1p.restrictL hUB (w : W1p volume B₁ 2)) := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_restrictL_ae hA_B₁ (w : W1p volume B₁ 2),
        W1p.value_restrictL_ae hAU (W1p.restrictL hUB (w : W1p volume B₁ 2)),
        ae_restrict_of_ae_restrict_of_subset hAU
          (W1p.value_restrictL_ae hUB (w : W1p volume B₁ 2))] with x h1 h2 h3
      rw [h1, h2, h3]
    rw [hcomp, energyFormH1_restrictL]
    exact lapCapPot_isHarmonic_sdiff (B := B₁) measure_ball_lt_top.ne hK
      (hK_sub.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1)))
      (W1p0.extendByZeroL hAU v)
  have hpos_mem : W1p.posPart (by norm_num) diff ∈ w1p0Submodule volume A 2 :=
    sub_barrier_posPart_mem_w1p0
      (lapCapPot_nonneg_ae (B := B₁) measure_ball_lt_top.ne hK
        (hK_sub.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1))))
      (lapCapPot_le_one_ae (B := B₁) measure_ball_lt_top.ne hK
        (hK_sub.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1))))
      hr₀_gt hb_ge_one hb_nn b_w hb_w_val
  have hA_fin : (volume : Measure (EuclideanSpace ℝ (Fin n))) (A : Set _) ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt ((measure_mono hA_B₁).trans_lt measure_ball_lt_top)
  obtain ⟨c₀, hc₀, hcoerc⟩ :=
    exists_poincare_coercive_constant (ι := Fin n) (mu := volume) (Omega := A) hA_fin one_pos
  have hnonpos := value_nonpos_of_energyFormH1_nonpos hpos_mem hc₀
    (fun v ↦ hcoerc (gamma := 0) (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v)
    (fun v _ ↦ (hdiff_harm v).le)
  filter_upwards [hnonpos, W1p.value_sub_ae (W1p.restrictL hA_B₁ (w : W1p volume B₁ 2)) b_w,
    W1p.value_restrictL_ae hA_B₁ (w : W1p volume B₁ 2), hb_w_val] with x hle hsub hres hbv
  rw [hsub, Pi.sub_apply, hres, hbv] at hle
  linarith

private theorem greenPot_ae_eq_capPotential {n : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hνK : ν Kᶜ = 0)
    (hν_test : ∀ φ : 𝓓(unitBallOpens n, ℝ),
      ∫ y, (φ : EuclideanSpace ℝ (Fin n) → ℝ) y ∂ν =
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (unitBallCapPot hK hK_sub : W1p volume (unitBallOpens n) 2)
          (W1p.ofTestFunctionₗ volume (unitBallOpens n) 2 φ)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := unitBallOpens n
    let w := unitBallCapPot hK hK_sub
    greenPot n ν =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
      W1p.value (w : W1p volume B₁ 2) := by
  intro B₁ w
  have hwh := weaklyHarmonicOn_sub_greenPot hn hK hK_sub hνK hν_test
  obtain ⟨h, hh_harm, hh_ae⟩ := hwh.exists_harmonicOnNhd_ae_eq
  have haeK : ∀ᵐ y ∂ν, y ∈ K := by
    filter_upwards [compl_mem_ae_iff.mpr hνK] with y hy
    exact not_not.mp hy
  let C_dec : ℝ := newtonConst n * ((n - 2 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 3) * 32
  have hC_dec_pos : 0 < C_dec := by
    have := lsw_newtC_pos hn
    have : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    positivity
  have hC_dec := @ballGreenKernel_le_mul_one_sub_norm_sq n hn
  set c_half : ℝ := newtonConst n * ((1 / 2 : ℝ) ^ (2 - (n : ℝ)) - 1)
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf_gt : (1 : ℝ) < (1 / 2 : ℝ) ^ (2 - (n : ℝ)) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hc_pos : 0 < c_half := mul_pos (lsw_newtC_pos hn) (sub_pos.mpr hhalf_gt)
  let C_tot : ℝ := (2 * c_half⁻¹ + ν.real univ) * C_dec
  have hC_tot_nn : 0 ≤ C_tot := mul_nonneg (add_nonneg (by positivity) measureReal_nonneg)
    hC_dec_pos.le
  have hgp_ann : ∀ x : EuclideanSpace ℝ (Fin n), 1 / 2 < ‖x‖ → ‖x‖ < 1 →
      greenPot n ν x ≤ ν.real univ * C_dec * (1 - ‖x‖ ^ 2) := by
    intro x hlo hhi
    have hbd : ∀ y ∈ K, ballGreenKernelExt n x y ≤
        ENNReal.ofReal (C_dec * (1 - ‖x‖ ^ 2)) := by
      intro y hyK
      have hy4 : ‖y‖ ≤ 1 / 4 := by simpa using hK_sub hyK
      have hxy : x ≠ y := by intro h; rw [h] at hlo; linarith
      rw [ballGreenKernelExt_of_ne n hxy]
      exact ENNReal.ofReal_le_ofReal (hC_dec hlo hhi hy4)
    have hlint : greenPotExt n ν x ≤ ENNReal.ofReal (C_dec * (1 - ‖x‖ ^ 2)) * ν univ := by
      calc greenPotExt n ν x
          ≤ ∫⁻ _y, ENNReal.ofReal (C_dec * (1 - ‖x‖ ^ 2)) ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [haeK] with y hy
            exact hbd y hy
        _ = ENNReal.ofReal (C_dec * (1 - ‖x‖ ^ 2)) * ν univ := lintegral_const _
    have hrhs_ne : ENNReal.ofReal (C_dec * (1 - ‖x‖ ^ 2)) * ν univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top ν univ).ne
    have hnn : 0 ≤ C_dec * (1 - ‖x‖ ^ 2) := mul_nonneg hC_dec_pos.le (by nlinarith)
    calc greenPot n ν x = (greenPotExt n ν x).toReal := rfl
      _ ≤ (ENNReal.ofReal (C_dec * (1 - ‖x‖ ^ 2)) * ν univ).toReal :=
          ENNReal.toReal_mono hrhs_ne hlint
      _ = ν.real univ * C_dec * (1 - ‖x‖ ^ 2) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← measureReal_def]; ring
  have hh_ann_ae : ∀ᵐ x ∂volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2)),
      |h x| ≤ C_tot * (1 - ‖x‖ ^ 2) := by
    have hsubA : (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2)) ⊆ ball 0 1 :=
      sdiff_subset
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubA hh_ae,
      capPotential_ae_le_radial_barrier hn hK hK_sub,
      ae_restrict_of_ae_restrict_of_subset hsubA
        (lapCapPot_nonneg_ae (B := B₁) measure_ball_lt_top.ne hK
          (hK_sub.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1)))),
      ae_restrict_mem (isOpen_ball.sdiff isClosed_closedBall).measurableSet]
      with x hheq hbar hw0 hxA
    have hlo : 1 / 2 < ‖x‖ := by
      have := hxA.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this
    have hhi : ‖x‖ < 1 := by simpa using hxA.1
    have hbg0 : ballGreenKernel n 0 x ≤ C_dec * (1 - ‖x‖ ^ 2) := by
      rw [ballGreenKernel_comm]
      exact hC_dec hlo hhi (by rw [norm_zero]; norm_num)
    have hbar' : W1p.value (w : W1p volume B₁ 2) x ≤
        2 * c_half⁻¹ * (C_dec * (1 - ‖x‖ ^ 2)) :=
      hbar.trans (mul_le_mul_of_nonneg_left hbg0 (by positivity))
    have hgp' : greenPot n ν x ≤ ν.real univ * C_dec * (1 - ‖x‖ ^ 2) := hgp_ann x hlo hhi
    have hgp0 : 0 ≤ greenPot n ν x := greenPot_nonneg n ν x
    rw [← hheq]
    refine abs_le.mpr ⟨?_, ?_⟩
    · dsimp only [C_tot]; nlinarith [show 0 ≤ 1 - ‖x‖ ^ 2 by nlinarith]
    · dsimp only [C_tot]; nlinarith [show 0 ≤ 1 - ‖x‖ ^ 2 by nlinarith]
  have hh_ann : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2),
      |h x| ≤ C_tot * (1 - ‖x‖ ^ 2) := by
    intro x hxA
    by_contra hgt
    push Not at hgt
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      (ball 0 1 \ closedBall 0 (1 / 2)) ∩ {y | C_tot * (1 - ‖y‖ ^ 2) < |h y|}
    have hS_open : IsOpen S := by
      have hcont : ContinuousOn (fun y ↦ |h y| - C_tot * (1 - ‖y‖ ^ 2))
          (ball 0 1 \ closedBall 0 (1 / 2)) :=
        (hh_harm.continuousOn.mono sdiff_subset).abs.sub
          (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).continuousOn
      have heq : S = (ball 0 1 \ closedBall 0 (1 / 2)) ∩
          (fun y ↦ |h y| - C_tot * (1 - ‖y‖ ^ 2)) ⁻¹' Ioi 0 := by
        ext y; simp [S, sub_pos]
      rw [heq]
      exact hcont.isOpen_inter_preimage (isOpen_ball.sdiff isClosed_closedBall) isOpen_Ioi
    have hS_pos : 0 < volume S := hS_open.measure_pos volume ⟨x, hxA, hgt⟩
    have hS_null : volume S = 0 := by
      have hle0 : volume.restrict (ball 0 1 \ closedBall 0 (1 / 2))
          {y | C_tot * (1 - ‖y‖ ^ 2) < |h y|} = 0 := by
        rw [ae_iff] at hh_ann_ae
        convert hh_ann_ae using 2
        ext y; simp
      refine le_antisymm ?_ zero_le
      calc volume S = volume (S ∩ (ball 0 1 \ closedBall 0 (1 / 2))) := by
            rw [inter_eq_left.mpr inter_subset_left]
        _ = volume.restrict (ball 0 1 \ closedBall 0 (1 / 2)) S :=
            (Measure.restrict_apply hS_open.measurableSet).symm
        _ ≤ volume.restrict (ball 0 1 \ closedBall 0 (1 / 2))
              {y | C_tot * (1 - ‖y‖ ^ 2) < |h y|} := measure_mono inter_subset_right
        _ = 0 := hle0
    exact hS_pos.ne' hS_null
  have hh_zero : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x = 0 := by
    intro x hx
    have habs0 : |h x| = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]
      let r : ℝ := max (max ((‖x‖ + 1) / 2) (3 / 4)) (1 - ε / (2 * (C_tot + 1)))
      have hx' : ‖x‖ < 1 := by simpa using hx
      have hr_gt_x : ‖x‖ < r :=
        lt_max_of_lt_left (lt_max_of_lt_left (by linarith))
      have hr_gt_half : (1 / 2 : ℝ) < r :=
        lt_max_of_lt_left (lt_max_of_lt_right (by norm_num))
      have hr_lt_one : r < 1 :=
        max_lt (max_lt (by linarith) (by norm_num))
          (by have : 0 < ε / (2 * (C_tot + 1)) := (by positivity); linarith)
      have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball 0 1 :=
        closedBall_subset_ball hr_lt_one
      have hcl_eq : closure (ball (0 : EuclideanSpace ℝ (Fin n)) r) = closedBall 0 r :=
        closure_ball 0 (by linarith : r ≠ 0)
      have hfr_sub : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) r) ⊆ sphere 0 r :=
        frontier_ball_subset_sphere
      have hbd_fr : ∀ y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) r), |h y| ≤ ε := by
        intro y hy
        have hyn : ‖y‖ = r := by simpa using hfr_sub hy
        have hyA : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 (1 / 2) :=
          ⟨by simp [hyn, hr_lt_one], by simp [hyn]; linarith⟩
        have h1 : |h y| ≤ C_tot * (1 - r ^ 2) := by
          have := hh_ann y hyA; rwa [hyn] at this
        have h2 : 1 - r ≤ ε / (2 * (C_tot + 1)) := by
          have : 1 - ε / (2 * (C_tot + 1)) ≤ r := le_max_right _ _
          linarith
        have h3 : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
        calc |h y| ≤ C_tot * (1 - r ^ 2) := h1
          _ ≤ C_tot * (2 * (1 - r)) := mul_le_mul_of_nonneg_left h3 hC_tot_nn
          _ ≤ (C_tot + 1) * (2 * (ε / (2 * (C_tot + 1)))) := by nlinarith
          _ = ε := by field_simp
      have hh_sub_r : HarmonicOnNhd h (ball 0 r) :=
        hh_harm.mono (ball_subset_ball hr_lt_one.le)
      have hh_cont_r : ContinuousOn h (closure (ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
        rw [hcl_eq]; exact hh_harm.continuousOn.mono hcb_sub
      have hpos_r := hh_sub_r.subharmonicOn.le_of_le_frontier isOpen_ball isBounded_ball
        hh_cont_r (harmonicOnNhd_const ε) continuousOn_const
        (fun y hy ↦ (le_abs_self (h y)).trans (hbd_fr y hy))
        x (subset_closure (by simp [hr_gt_x]))
      have hneg_r := hh_sub_r.neg.subharmonicOn.le_of_le_frontier isOpen_ball isBounded_ball
        hh_cont_r.neg (harmonicOnNhd_const ε) continuousOn_const
        (fun y hy ↦ (neg_le_abs (h y)).trans (hbd_fr y hy))
        x (subset_closure (by simp [hr_gt_x]))
      rw [Pi.neg_apply] at hneg_r
      exact abs_le.mpr ⟨by linarith, hpos_r⟩
    exact abs_eq_zero.mp habs0
  filter_upwards [hh_ae, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxB
  have : W1p.value (w : W1p volume B₁ 2) x - greenPot n ν x = 0 := hx.trans (hh_zero x hxB)
  linarith

end IdentificationWithGreenPot

/-! ### 4. Main Equilibrium Measure Theorems and Wiener Value at the Origin -/

section EquilibriumMeasureMain

private theorem exists_capPotential_equilibriumMeasure {n : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := unitBallOpens n
    let w := unitBallCapPot hK hK_sub
    ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
      ν.Regular ∧ IsFiniteMeasure ν ∧ ν Kᶜ = 0 ∧
        ν.real K = (dirichletCapacity volume K B₁).toReal ∧
        greenPot n ν =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
          W1p.value (w : W1p volume B₁ 2) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n ν x ≤ 1) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPot n ν x ≤ 1) := by
  intro B₁ w
  obtain ⟨ν, hν_reg, hν_fin, hνK, hν_mass, hν_test⟩ :=
    exists_equilibriumMeasure_of_capPotential (B := B₁)
      (measure_ball_lt_top.ne : volume (B₁ : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
      hK (hK_sub.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1)))
  have hae := greenPot_ae_eq_capPotential hn hK hK_sub hνK hν_test
  have hν_ball : ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK_sub) hνK
  have hlint : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n ν x < ⊤ :=
    lintegral_ball_greenPotExt_lt_top hn hν_ball
  have hgp_meas : Measurable (greenPotExt n ν) :=
    (measurable_ballGreenKernelExt n).lintegral_prod_right'
  have hfin_ae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      greenPotExt n ν x < ⊤ := ae_lt_top hgp_meas hlint.ne
  have hle_ext : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n ν x ≤ 1 := by
    intro x hx
    by_contra hgt
    push Not at hgt
    have hlsc := lowerSemicontinuousOn_greenPotExt hn hν_ball x hx 1 hgt
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hlsc
    obtain ⟨δ, hδ, hδ_gt⟩ := hlsc
    let r : ℝ := min δ ((1 - ‖x‖) / 2)
    have hr : 0 < r := lt_min hδ (by have hx1 : ‖x‖ < 1 := (by simpa using hx); linarith)
    have hball_sub : ball x r ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro y hy
      rw [mem_ball_zero_iff]
      have hxy : ‖y - x‖ < r := by simpa [dist_eq_norm] using hy
      have hx' : ‖x‖ < 1 := by simpa using hx
      have : r ≤ (1 - ‖x‖) / 2 := min_le_right _ _
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hae_gt : ∀ᵐ y ∂volume.restrict (ball x r),
        greenPotExt n ν y ≤ 1 ∧ 1 < greenPotExt n ν y := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_sub hae,
        ae_restrict_of_ae_restrict_of_subset hball_sub hfin_ae,
        ae_restrict_of_ae_restrict_of_subset hball_sub
          (lapCapPot_le_one_ae (B := B₁) measure_ball_lt_top.ne hK
            (hK_sub.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1)))),
        ae_restrict_mem isOpen_ball.measurableSet] with y hy_eq hy_fin hy_w1 hy_b
      refine ⟨?_, hδ_gt ⟨mem_ball.mpr ((mem_ball.mp hy_b).trans_le (min_le_left _ _)),
        hball_sub hy_b⟩⟩
      rw [← ENNReal.ofReal_toReal hy_fin.ne]
      calc ENNReal.ofReal (greenPot n ν y) = ENNReal.ofReal (W1p.value (w : W1p volume B₁ 2) y) :=
            by rw [hy_eq]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hy_w1
        _ = 1 := ENNReal.ofReal_one
    have hcontra : ∀ᵐ y ∂volume.restrict (ball x r), False :=
      hae_gt.mono fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2
    have hvol0 : volume (ball x r) = 0 := by
      simpa using hcontra
    exact (measure_ball_pos volume x hr).ne' hvol0
  have hle_real : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPot n ν x ≤ 1 := fun x hx ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top (hle_ext x hx)).trans_eq ENNReal.toReal_one
  exact ⟨ν, hν_reg, hν_fin, hνK, hν_mass, hae, hle_ext, hle_real⟩

/-- Explicit outer decay bound for equilibrium Green potentials of compact subsets
$K \subseteq \overline{B}_\rho$ ($0 < \rho \le 1/4$): for $2\rho \le r \le \|x\|$,
$G_{B_1}\nu(x) \le C_n (\rho / r)^{n - 2}$. -/
public theorem greenPot_le_equilibriumDecayConst {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hνK : ν Kᶜ = 0)
    (hν_mass : ν.real K =
      (dirichletCapacity volume K ⟨ball (0 : EuclideanSpace ℝ (Fin n)) 1, isOpen_ball⟩).toReal)
    {r : ℝ} (h2ρ : 2 * ρ ≤ r) {x : EuclideanSpace ℝ (Fin n)} (hxr : r ≤ ‖x‖) :
    greenPot n ν x ≤ equilibriumDecayConst n * (ρ / r) ^ (n - 2) := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr_pos : 0 < r := by linarith
  let C_ker : ℝ := newtonConst n * (2 : ℝ) ^ (n - 2) * r ^ (2 - (n : ℝ))
  have hC_ker_nn : 0 ≤ C_ker := by have := lsw_newtC_pos hn; positivity
  have hker_le : ∀ y ∈ K, ballGreenKernelExt n x y ≤ ENNReal.ofReal C_ker := by
    intro y hyK
    have hyρ : ‖y‖ ≤ ρ := by simpa using hK_sub hyK
    have hdist : r / 2 ≤ ‖y - x‖ := by
      have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by simpa [sub_sub_cancel] using norm_sub_le y (y - x)
      linarith
    have hxy : x ≠ y := by intro h; rw [h, sub_self, norm_zero] at hdist; linarith
    rw [ballGreenKernelExt_of_ne n hxy]
    refine ENNReal.ofReal_le_ofReal
      ((ballGreenKernel_le_newtonianKernel_sub (by omega) x y).trans ?_)
    rw [newtonianKernel_def]
    have hpow := Real.rpow_le_rpow_of_nonpos (half_pos hr_pos) hdist (by linarith : 2 - (n : ℝ) ≤ 0)
    have heq : (r / 2) ^ (2 - (n : ℝ)) = (2 : ℝ) ^ (n - 2) * r ^ (2 - (n : ℝ)) := by
      rw [Real.div_rpow hr_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        mul_comm]; congr 1
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]; congr 1; push_cast; ring
    exact (mul_le_mul_of_nonneg_left hpow (lsw_newtC_pos hn).le).trans_eq
      (by rw [heq]; dsimp only [C_ker]; ring)
  have hgp_le : greenPot n ν x ≤ C_ker * ν.real K := by
    have hlint : greenPotExt n ν x ≤ ENNReal.ofReal C_ker * ν K := by
      rw [greenPotExt_def, ← lintegral_add_compl _ hK.measurableSet,
        setLIntegral_measure_zero Kᶜ _ hνK, add_zero, ← setLIntegral_const]
      exact lintegral_mono_ae (ae_restrict_of_forall_mem hK.measurableSet hker_le)
    have hne : ENNReal.ofReal C_ker * ν K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top ν K).ne
    exact (ENNReal.toReal_mono hne hlint).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_ker_nn, measureReal_def])
  set cap1_enn : ℝ≥0∞ :=
    dirichletCapacity volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ⟨ball 0 2, isOpen_ball⟩
  have hcap_le : ν.real K ≤ ρ ^ (n - 2) * cap1_enn.toReal := by
    have hcap1 : dirichletCapacity volume K ⟨ball 0 1, isOpen_ball⟩ ≤
        dirichletCapacity volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
          ⟨ball 0 (2 * ρ), isOpen_ball⟩ :=
      (dirichletCapacity_mono_left volume hK_sub _).trans
        (dirichletCapacity_anti_right volume _ (ball_subset_ball (by linarith)))
    have hcap_fin : cap1_enn ≠ ⊤ :=
      (dirichletCapacity_lt_top_of_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (closedBall_subset_ball (by norm_num))).ne
    have hscale := lsw_cap_closedBall_eq_rpow_mul volume (0 : EuclideanSpace ℝ (Fin n)) hρ
    rw [finrank_euclideanSpace_fin] at hscale; rw [hscale] at hcap1
    have hrhs_ne : ENNReal.ofReal (ρ ^ ((n : ℝ) - 2)) * cap1_enn ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcap_fin
    rw [hν_mass]
    calc (dirichletCapacity volume K ⟨ball 0 1, isOpen_ball⟩).toReal
        ≤ (ENNReal.ofReal (ρ ^ ((n : ℝ) - 2)) * cap1_enn).toReal :=
          ENNReal.toReal_mono hrhs_ne hcap1
      _ = ρ ^ (n - 2) * cap1_enn.toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hρ.le _),
            ← Real.rpow_natCast, Nat.cast_sub (by omega)]; norm_num
  have hpow_combine : r ^ (2 - (n : ℝ)) * ρ ^ (n - 2) = (ρ / r) ^ (n - 2) := by
    rw [div_pow, div_eq_mul_inv, mul_comm]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr_pos.le, Nat.cast_sub (by omega)]
    congr 1; push_cast; ring
  calc greenPot n ν x ≤ C_ker * ν.real K := hgp_le
    _ ≤ C_ker * (ρ ^ (n - 2) * cap1_enn.toReal) := mul_le_mul_of_nonneg_left hcap_le hC_ker_nn
    _ = equilibriumDecayConst n * (ρ / r) ^ (n - 2) := by
        rw [equilibriumDecayConst_eq]; dsimp only [C_ker, cap1_enn]; rw [← hpow_combine]; ring

/-- **Equilibrium measure at a Wiener boundary point**: if $0$ satisfies Wiener's capacity
divergence condition for an open set $\Omega \subseteq \mathbb{R}^n$ ($n \ge 3$) and
$0 < \rho \le 1/4$, then $K = \Omega^c \cap \overline{B}_\rho$ carries a finite regular
equilibrium measure $\nu$ whose unit-ball Green potential satisfies $G_{B_1}\nu \le 1$ on $B_1$,
$G_{B_1}\nu(0) = 1$, and explicit outer decay $G_{B_1}\nu(x) \le C_n (\rho / r)^{n - 2}$ for
$2\rho \le r \le \|x\| < 1$. -/
public theorem exists_wiener_equilibriumMeasure {n : ℕ} (hn : 3 ≤ n)
    {Omega : Set (EuclideanSpace ℝ (Fin n))} (hOmega : IsOpen Omega)
    (hW : HasWienerConditionAt volume Omega 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := Omegaᶜ ∩ closedBall 0 ρ
    ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
      ν.Regular ∧ IsFiniteMeasure ν ∧ ν Kᶜ = 0 ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n ν x ≤ 1) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPot n ν x ≤ 1) ∧
        greenPot n ν 0 = 1 ∧
        ∀ {r : ℝ}, 2 * ρ ≤ r → r < 1 →
          ∀ x : EuclideanSpace ℝ (Fin n), r ≤ ‖x‖ → ‖x‖ < 1 →
            greenPot n ν x ≤ equilibriumDecayConst n * (ρ / r) ^ (n - 2) := by
  intro K
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).of_isClosed_subset
      (hOmega.isClosed_compl.inter isClosed_closedBall) inter_subset_right
  have hK_sub4 : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) :=
    inter_subset_right.trans (closedBall_subset_closedBall hρ4)
  have hK_sub1 : K ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    hK_sub4.trans (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1))
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := unitBallOpens n
  have hB₁ : volume (B₁ : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ := measure_ball_lt_top.ne
  let w := lapCapPot hB₁ hK_cpt hK_sub1
  obtain ⟨ν, hν_reg, hν_fin, hνK, hν_mass, hgp_ae, hle_ext, hle_real⟩ :=
    exists_capPotential_equilibriumMeasure hn hK_cpt hK_sub4
  have hν_ball : ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK_sub4) hνK
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1 \ K, isOpen_ball.sdiff hK_cpt.isClosed⟩
  have hU_B₁ : U ≤ B₁ := sdiff_subset
  have hU_inter : (U : Set (EuclideanSpace ℝ (Fin n))) ∩ ball 0 ρ = Omega ∩ ball 0 ρ := by
    ext x; refine ⟨fun ⟨⟨_, hxK⟩, hxρ⟩ ↦ ⟨?_, hxρ⟩,
      fun ⟨hxO, hxρ⟩ ↦ ⟨⟨ball_subset_ball (by linarith) hxρ, fun h ↦ h.1 hxO⟩, hxρ⟩⟩
    by_contra hxO; exact hxK ⟨hxO, ball_subset_closedBall hxρ⟩
  have hWU : HasWienerConditionAt volume (U : Set (EuclideanSpace ℝ (Fin n))) 0 :=
    (hasWienerConditionAt_iff_of_inter_eq volume
      (isOpen_ball.mem_nhds (mem_ball_self hρ)) hU_inter).mpr hW
  have hregU : IsDivRegularBoundaryPoint volume U (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 :=
    hasWienerConditionAt_imp_isDivRegularBoundaryPoint volume (by simpa using hn)
      (isBounded_ball.subset hU_B₁) (uniformlyEllipticOn_const_one_one _)
      aestronglyMeasurable_const (isSymm_const_one _) hWU
  obtain ⟨χ, hχ_nhds, _⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := B₁)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hχ_one : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆
      interior ((χ : EuclideanSpace ℝ (Fin n) → ℝ) ⁻¹' {1}) :=
    subset_interior_iff_mem_nhdsSet.mpr hχ_nhds
  have hK_χ : K ⊆ interior ((χ : EuclideanSpace ℝ (Fin n) → ℝ) ⁻¹' {1}) :=
    (hK_sub4.trans (closedBall_subset_closedBall (by norm_num))).trans hχ_one
  let u := W1p.restrictL hU_B₁ (w : W1p volume B₁ 2)
  let gw := W1p.restrictL hU_B₁ (W1p.ofTestFunctionₗ volume B₁ 2 χ)
  have hu_trace : u - gw ∈ w1p0Submodule volume U 2 := by
    change W1p.restrictL hU_B₁ (w : W1p volume B₁ 2) -
      W1p.restrictL hU_B₁ (W1p.ofTestFunctionₗ volume B₁ 2 χ) ∈ w1p0Submodule volume U 2
    rw [← map_sub]; exact capPotential_sub_cutoff_mem_w1p0_sdiff hB₁ hK_cpt hK_sub1 χ hK_χ
  have hgw_ae : (W1p.value gw : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      (χ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [W1p.value_restrictL_ae hU_B₁ (W1p.ofTestFunctionₗ volume B₁ 2 χ),
      ae_restrict_of_ae_restrict_of_subset hU_B₁
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B₁) (p := 2) χ)] with x h1 h2
    rw [h1, h2]
  have htend := hregU (χ : EuclideanSpace ℝ (Fin n) → ℝ) gw χ.contDiff.continuous hgw_ae.symm u
    hu_trace (fun v ↦ lapCapPot_isHarmonic_sdiff hB₁ hK_cpt hK_sub1 v)
  rw [(interior_subset (hχ_one (mem_closedBall_self (by norm_num))) :
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) 0 = 1)] at htend
  have hge_one : 1 ≤ greenPot n ν 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hδ₁_near⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
    let δ : ℝ := min δ₁ (1 / 2)
    have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
    have hcl_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ ball 0 1 :=
      closedBall_subset_ball ((min_le_right _ _).trans_lt (by norm_num))
    have hball_sub : ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ ball 0 1 :=
      ball_subset_closedBall.trans hcl_sub
    have hu_pr := TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative U.isOpen
      (W1p.hasWeakFDerivOn u).locallyIntegrableOn
    have hgp_ge_ae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) δ),
        ENNReal.ofReal (1 - ε) ≤ greenPotExt n ν x := by
      have h1 := (ae_restrict_iff' U.isOpen.measurableSet).mp hu_pr
      have h2 := (ae_restrict_iff' U.isOpen.measurableSet).mp
        (W1p.value_restrictL_ae hU_B₁ (w : W1p volume B₁ 2))
      have h3 := (ae_restrict_iff' hK_cpt.isClosed.measurableSet).mp
        (lapCapPot_ge_one_ae hB₁ hK_cpt hK_sub1)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3,
        ae_restrict_of_ae_restrict_of_subset hball_sub hgp_ae,
        ae_restrict_mem isOpen_ball.measurableSet] with x hpr hres hK_x hgp_x hxδ
      have hge_w : 1 - ε ≤ greenPot n ν x := by
        rw [hgp_x]
        by_cases hxK : x ∈ K
        · linarith [hK_x hxK]
        · have hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin n))) := ⟨hball_sub hxδ, hxK⟩
          have hnear := hδ₁_near hxU ((mem_ball.mp hxδ).trans_le (min_le_left _ _))
          rw [Real.dist_eq] at hnear; rw [← hres hxU, hpr hxU]; linarith [(abs_lt.mp hnear).1]
      rw [← ENNReal.ofReal_toReal ((hle_ext x (hball_sub hxδ)).trans_lt ENNReal.one_lt_top).ne]
      exact ENNReal.ofReal_le_ofReal hge_w
    have hlow : volume (ball (0 : EuclideanSpace ℝ (Fin n)) δ) * ENNReal.ofReal (1 - ε) ≤
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) δ) * greenPotExt n ν 0 :=
      (by rw [setLIntegral_const, mul_comm] : _ =
        ∫⁻ _x in ball (0 : EuclideanSpace ℝ (Fin n)) δ, ENNReal.ofReal (1 - ε)).trans_le
        ((lintegral_mono_ae hgp_ge_ae).trans (lintegral_ball_greenPotExt_le hn hν_ball hδ hcl_sub))
    have hle_ext0 : ENNReal.ofReal (1 - ε) ≤ greenPotExt n ν 0 :=
      (ENNReal.mul_le_mul_iff_right (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne).mp
        hlow
    have hreal0 := ENNReal.toReal_mono
      ((hle_ext 0 (mem_ball_self one_pos)).trans_lt ENNReal.one_lt_top).ne hle_ext0
    by_cases h1ε : 0 ≤ 1 - ε
    · rw [ENNReal.toReal_ofReal h1ε, ← greenPot_def] at hreal0; linarith
    · linarith [greenPot_nonneg n ν 0]
  refine ⟨ν, hν_reg, hν_fin, hνK, hle_ext, hle_real,
    le_antisymm (hle_real 0 (mem_ball_self one_pos)) hge_one, fun h2ρ _ x hxr _ ↦
      greenPot_le_equilibriumDecayConst hn hK_cpt hρ hρ4 inter_subset_right hνK hν_mass h2ρ hxr⟩

end EquilibriumMeasureMain

end PaperLib.Analysis.EllipticBoundaryContinuity

end
