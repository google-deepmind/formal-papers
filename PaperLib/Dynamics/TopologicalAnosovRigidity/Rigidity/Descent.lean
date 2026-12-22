module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Basic
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic
public import PaperLib.Dynamics.TopologicalAnosovRigidity.MonotoneCellUnion

import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Covers
import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.LinearLift
import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.IndexConstancy
import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.OneManifold
import TauCeti.Topology.Covering.Clopen

/-!
# Toral Universal-Cover Descent, Codimension-One Predicates, and Low-Dimensional Rigidity

This module establishes the unconditional, (under standard Lean axioms) descent of uniform local
product structure,
canonical coordinates, two-sided shadowing, and the topological Anosov property from Euclidean
hyperbolic linear lifts $\widetilde{F}_A$ on $E_d$ to unimodular hyperbolic toral automorphisms
$F_A$ on $\mathbb{T}^d$ and their topological conjugates; defines codimension-one uniform local
product structure and codimension-one global-product covers with unconditional positive, negative,
and nontrivial witnesses; and proves unconditional zero-dimensional toral rigidity and
one-dimensional Franks–Manning–Hiraide classification.

## Main declarations

- `Dynamics.isUniversalCoveringMap_euclideanTorusMk`,
  `Dynamics.admitsEuclideanUniversalCover_euclideanTorus`,
  `Dynamics.admitsContractibleUniversalCover_euclideanTorus`,
  `Dynamics.hasFreeAbelianFundamentalGroup_euclideanTorus`,
  `Dynamics.admitsEuclideanUniversalCover_unitAddTorus`,
  `Dynamics.admitsContractibleUniversalCover_unitAddTorus`,
  `Dynamics.hasFreeAbelianFundamentalGroup_unitAddTorus`: universal-cover and fundamental-group
  invariants of `EuclideanTorus d` and `UnitAddTorus (Fin d)`.
- `Dynamics.IsEuclideanHyperbolicMatrixWith.exists_centered_isLocalProductChart_toralAuto`,
  `Dynamics.IsEuclideanHyperbolicMatrixWith.hasUniformLocalProductSplit_toralAuto`,
  `Dynamics.IsEuclideanHyperbolicMatrixWith.hasUniformLocalProductIndex_toralAuto`,
  `Dynamics.IsEuclideanHyperbolicMatrix.hasUniformLocalProduct_toralAuto`,
  `Dynamics.IsEuclideanHyperbolicMatrix.hasCanonicalCoordinates_toralAuto`,
  `Dynamics.IsEuclideanHyperbolicMatrix.hasTwoSidedShadowing_toralAuto`,
  `Dynamics.IsEuclideanHyperbolicMatrix.isTopologicalAnosov_toralAuto`,
  `Dynamics.IsConjugateToLinearAnosov.admitsEuclideanUniversalCover`,
  `Dynamics.IsConjugateToLinearAnosov.hasFreeAbelianFundamentalGroup`,
  `Dynamics.IsConjugateToLinearAnosov.hasUniformLocalProduct`,
  `Dynamics.IsConjugateToLinearAnosov.isTopologicalAnosov`: descent of uniform local product
  structure and topological Anosov properties to hyperbolic toral automorphisms and conjugates.
- `Dynamics.HasCodimensionOneUniformLocalProduct`,
  `Dynamics.AdmitsCodimensionOneGlobalProductCover`: codimension-one uniform local product and
  global-product cover predicates with unconditional positive, negative, and nontrivial witnesses.
- `Dynamics.subsingleton_of_chartedSpace_zero`,
  `Dynamics.nonempty_homeomorph_euclideanTorus_zero`,
  `Dynamics.not_isTwoSidedExpansive_of_homeomorph_euclideanTorus_one`,
  `Dynamics.not_isTopologicalAnosov_of_homeomorph_euclideanTorus_one`,
  `Dynamics.isTopologicalAnosov_iff_isConjugateToLinearAnosov_one`: unconditional zero-dimensional
  toral rigidity and one-dimensional Franks–Manning–Hiraide classification.
-/

@[expose] public section

universe u

namespace Dynamics

open Function Metric Set Topology

/-! ### 1. Universal-cover invariants of Euclidean tori and hyperbolic toral descent -/

section ToralUniversalCoverAndDescent

/-- For every `d : ℕ`, the canonical quotient projection `euclideanTorusMk d : E_d → 𝕋^d` is a
universal covering map. -/
theorem isUniversalCoveringMap_euclideanTorusMk (d : ℕ) :
    TopologicalSpace.IsUniversalCoveringMap (euclideanTorusMk d) :=
  TopologicalSpace.isUniversalCoveringMap_iff.mpr
    ⟨isCoveringMap_euclideanTorusMk d, inferInstance, inferInstance, inferInstance⟩

/-- `EuclideanTorus d` admits a `d`-dimensional Euclidean universal cover. -/
theorem admitsEuclideanUniversalCover_euclideanTorus (d : ℕ) :
    TopologicalSpace.AdmitsEuclideanUniversalCover d (EuclideanTorus d) :=
  TopologicalSpace.admitsEuclideanUniversalCover_iff.mpr
    ⟨EuclideanSpace ℝ (Fin d), inferInstance, euclideanTorusMk d,
      ⟨Homeomorph.refl _⟩, isUniversalCoveringMap_euclideanTorusMk d⟩

/-- `EuclideanTorus d` admits a contractible universal cover. -/
theorem admitsContractibleUniversalCover_euclideanTorus (d : ℕ) :
    TopologicalSpace.AdmitsContractibleUniversalCover (EuclideanTorus d) :=
  (admitsEuclideanUniversalCover_euclideanTorus d).admitsContractibleUniversalCover

/-- `EuclideanTorus d` has free abelian fundamental group of rank `d`. -/
theorem hasFreeAbelianFundamentalGroup_euclideanTorus (d : ℕ) :
    TopologicalSpace.HasFreeAbelianFundamentalGroup d (EuclideanTorus d) :=
  TopologicalSpace.hasFreeAbelianFundamentalGroup_iff.mpr
    ⟨inferInstance, fun x ↦ ⟨euclideanTorusFundamentalGroupMulEquiv d x⟩⟩

/-- `UnitAddTorus (Fin d)` admits a `d`-dimensional Euclidean universal cover. -/
theorem admitsEuclideanUniversalCover_unitAddTorus (d : ℕ) :
    TopologicalSpace.AdmitsEuclideanUniversalCover d (UnitAddTorus (Fin d)) :=
  (admitsEuclideanUniversalCover_euclideanTorus d).of_homeomorph
    (euclideanTorusHomeomorphUnitAddTorus d)

/-- `UnitAddTorus (Fin d)` admits a contractible universal cover. -/
theorem admitsContractibleUniversalCover_unitAddTorus (d : ℕ) :
    TopologicalSpace.AdmitsContractibleUniversalCover (UnitAddTorus (Fin d)) :=
  (admitsEuclideanUniversalCover_unitAddTorus d).admitsContractibleUniversalCover

/-- `UnitAddTorus (Fin d)` has free abelian fundamental group of rank `d`. -/
theorem hasFreeAbelianFundamentalGroup_unitAddTorus (d : ℕ) :
    TopologicalSpace.HasFreeAbelianFundamentalGroup d (UnitAddTorus (Fin d)) :=
  (hasFreeAbelianFundamentalGroup_euclideanTorus d).of_homeomorph
    (euclideanTorusHomeomorphUnitAddTorus d)

private lemma toralAuto_zpow_natCast_eq_toralEndo {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (n : ℕ) (x : EuclideanTorus d) :
    (toralAuto hA ^ (n : ℤ)) x = (⇑(toralEndo A))^[n] x := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, coe_toralAuto, Function.iterate_succ_apply']

private lemma euclideanLinearHomeomorph_zpow_natCast_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (euclideanLinearHomeomorph hA ^ (n : ℤ)) v = (⇑(euclideanMatrixCLM A))^[n] v := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, euclideanLinearHomeomorph_apply,
      Function.iterate_succ_apply']

private lemma localStableSet_euclideanTorusMk_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) {ε : ℝ}
    (hscale : (1 + ‖euclideanMatrixCLM A‖) * (3 * ε) < 1)
    (hε_quarter : 3 * ε ≤ 1 / 4) {y z : EuclideanSpace ℝ (Fin d)}
    (hyz : dist y z < 3 * ε) :
    euclideanTorusMk d z ∈ localStableSet (toralAuto hA) ε (euclideanTorusMk d y) ↔
      z ∈ localStableSet (euclideanLinearHomeomorph hA) ε y := by
  rw [mem_localStableSet_iff, mem_localStableSet_iff]
  have hε_pos : 0 < ε := by
    have : 0 ≤ dist y z := dist_nonneg; linarith
  refine ⟨fun htor n ↦ ?_, fun hlin n ↦ ?_⟩
  · let η : ℝ := (3 / 2) * ε
    have h2η : 2 * η = 3 * ε := by dsimp only [η]; ring
    have hnorm_v0 : ‖z - y‖ < 2 * η := by
      rw [← dist_eq_norm, dist_comm]; dsimp only [η]; linarith
    have horb : ∀ j : ℕ, (⇑(toralEndo A))^[j] (euclideanTorusMk d (z - y)) ∈
        euclideanTorusMk d '' Metric.ball 0 (2 * η) := fun j ↦ by
      have hj := htor j
      rw [toralAuto_zpow_natCast_eq_toralEndo, toralAuto_zpow_natCast_eq_toralEndo, dist_comm,
        dist_eq_norm, ← toralEndo_pow, ← toralEndo_pow, ← map_sub, ← map_sub,
        toralEndo_pow] at hj
      obtain ⟨m, hm_eq, hm_lt⟩ :=
        QuotientAddGroup.norm_lt_iff.mp (hj.trans_lt (by linarith [hε_pos, h2η] : ε < 2 * η))
      exact ⟨m, by simpa [Metric.mem_ball, dist_zero_right] using hm_lt, hm_eq⟩
    have hscale_η : (1 + ‖euclideanMatrixCLM A‖) * (2 * η) < 1 := h2η.symm ▸ hscale
    have hn_lt :=
      norm_iterate_euclideanMatrixCLM_lt_of_forall_toralEndo_mem A hscale_η hnorm_v0 horb n
    have hn_tor := htor n
    rw [toralAuto_zpow_natCast_eq_toralEndo, toralAuto_zpow_natCast_eq_toralEndo, ← toralEndo_pow,
      ← toralEndo_pow, toralEndo_mk, toralEndo_mk] at hn_tor
    have hball_diff : euclideanMatrixCLM (A ^ n) (z - y) ∈ Metric.ball 0 (1 / 4) := by
      rw [Metric.mem_ball, dist_zero_right, ← euclideanMatrixCLM_iterate_apply]
      exact lt_of_lt_of_le hn_lt (h2η.symm ▸ hε_quarter)
    have hdist_eq : dist (euclideanTorusMk d (euclideanMatrixCLM (A ^ n) y))
        (euclideanTorusMk d (euclideanMatrixCLM (A ^ n) z)) =
        dist (euclideanMatrixCLM (A ^ n) y) (euclideanMatrixCLM (A ^ n) z) := by
      rw [dist_comm, dist_eq_norm, ← map_sub, ← map_sub, ← dist_zero_right,
        ← map_zero (euclideanTorusMk d),
        dist_euclideanTorusMk_eq_of_mem_ball le_rfl hball_diff (Metric.mem_ball_self (by norm_num)),
        dist_zero_right, map_sub, ← dist_eq_norm, dist_comm]
    rw [euclideanLinearHomeomorph_zpow_natCast_eq, euclideanLinearHomeomorph_zpow_natCast_eq,
      euclideanMatrixCLM_iterate_apply, euclideanMatrixCLM_iterate_apply, ← hdist_eq]
    exact hn_tor
  · have hn := hlin n
    rw [toralAuto_zpow_natCast_eq_toralEndo, toralAuto_zpow_natCast_eq_toralEndo, ← toralEndo_pow,
      ← toralEndo_pow, toralEndo_mk, toralEndo_mk, dist_eq_norm, ← map_sub,
      euclideanTorusMk_apply]
    rw [euclideanLinearHomeomorph_zpow_natCast_eq, euclideanLinearHomeomorph_zpow_natCast_eq,
      euclideanMatrixCLM_iterate_apply, euclideanMatrixCLM_iterate_apply, dist_eq_norm] at hn
    exact QuotientAddGroup.norm_mk_le_norm.trans hn

private lemma localUnstableSet_euclideanTorusMk_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) {ε : ℝ}
    (hscale : (1 + ‖euclideanMatrixCLM (unimodularInvMatrix A)‖) * (3 * ε) < 1)
    (hε_quarter : 3 * ε ≤ 1 / 4) {y z : EuclideanSpace ℝ (Fin d)}
    (hyz : dist y z < 3 * ε) :
    euclideanTorusMk d z ∈ localUnstableSet (toralAuto hA) ε (euclideanTorusMk d y) ↔
      z ∈ localUnstableSet (euclideanLinearHomeomorph hA) ε y := by
  have hsymm_lin : (euclideanLinearHomeomorph hA).symm =
      euclideanLinearHomeomorph (abs_det_unimodularInvMatrix hA) := Homeomorph.ext fun _ ↦ rfl
  rw [localUnstableSet_eq_localStableSet_symm, toralAuto_symm hA,
    localUnstableSet_eq_localStableSet_symm, hsymm_lin]
  exact localStableSet_euclideanTorusMk_iff (abs_det_unimodularInvMatrix hA) hscale hε_quarter hyz

/-- Descending Euclidean local product charts of `widetilde{F}_A` to `toralAuto` on
`EuclideanTorus d` at a uniform small scale `ε ∈ (0, c / 2]`. -/
theorem IsEuclideanHyperbolicMatrixWith.exists_centered_isLocalProductChart_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    ∃ (c : ℝ), IsTwoSidedExpansiveWith c (toralAuto h.abs_det_eq_one) ∧
      ∃ ε ∈ Set.Ioc 0 (c / 2), ∃ r₀ > 0, ∀ q : EuclideanTorus d,
        ∃ chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)) ×
            EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu)) → EuclideanTorus d,
          IsLocalProductChart (Module.finrank ℝ Fs) (Module.finrank ℝ Fu)
            (toralAuto h.abs_det_eq_one) ε chart ∧
            chart (0, 0) = q ∧ Metric.ball q r₀ ⊆ Set.range chart := by
  have hA_hyp : IsEuclideanHyperbolicMatrix A := ⟨Fs, Fu, C, lam, h⟩
  obtain ⟨c, hfc⟩ := hA_hyp.isTwoSidedExpansive_toralAuto
  have hc_pos : 0 < c := hfc.1
  let Mop : ℝ := 1 + ‖euclideanMatrixCLM A‖ + ‖euclideanMatrixCLM (Dynamics.unimodularInvMatrix A)‖
  have hMop_pos : 0 < Mop := by
    dsimp only [Mop]
    linarith [norm_nonneg (euclideanMatrixCLM A),
      norm_nonneg (euclideanMatrixCLM (Dynamics.unimodularInvMatrix A))]
  have hMop_ge_one : 1 ≤ Mop := by
    dsimp only [Mop]
    linarith [norm_nonneg (euclideanMatrixCLM A),
      norm_nonneg (euclideanMatrixCLM (Dynamics.unimodularInvMatrix A))]
  let ε : ℝ := min (c / 2) (1 / (32 * Mop))
  have hε_pos : 0 < ε := lt_min (half_pos hc_pos) (by positivity)
  have hε_le_Mop : ε ≤ 1 / (32 * Mop) := min_le_right _ _
  have h4ε_le_eighth : 4 * ε ≤ 1 / 8 := by
    calc 4 * ε ≤ 4 * (1 / (32 * Mop)) := mul_le_mul_of_nonneg_left hε_le_Mop (by norm_num)
      _ ≤ 4 * (1 / (32 * 1)) := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by norm_num)
            (mul_le_mul_of_nonneg_left hMop_ge_one (by norm_num))) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hscaleA : (1 + ‖euclideanMatrixCLM A‖) * (3 * ε) < 1 := by
    have hle : 1 + ‖euclideanMatrixCLM A‖ ≤ Mop := by
      dsimp only [Mop]; linarith [norm_nonneg (euclideanMatrixCLM (Dynamics.unimodularInvMatrix A))]
    calc (1 + ‖euclideanMatrixCLM A‖) * (3 * ε)
        ≤ Mop * (3 * (1 / (32 * Mop))) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_left hε_le_Mop (by norm_num)) (by positivity)
            hMop_pos.le
      _ = 3 / 32 := by field_simp [hMop_pos.ne']
      _ < 1 := by norm_num
  have hscaleB : (1 + ‖euclideanMatrixCLM (Dynamics.unimodularInvMatrix A)‖) * (3 * ε) < 1 := by
    have hle : 1 + ‖euclideanMatrixCLM (Dynamics.unimodularInvMatrix A)‖ ≤ Mop := by
      dsimp only [Mop]; linarith [norm_nonneg (euclideanMatrixCLM A)]
    calc (1 + ‖euclideanMatrixCLM (Dynamics.unimodularInvMatrix A)‖) * (3 * ε)
        ≤ Mop * (3 * (1 / (32 * Mop))) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_left hε_le_Mop (by norm_num)) (by positivity)
            hMop_pos.le
      _ = 3 / 32 := by field_simp [hMop_pos.ne']
      _ < 1 := by norm_num
  obtain ⟨r₁, hr₁_pos, hlin_charts⟩ :=
    h.exists_centered_isLocalProductChart_euclideanLinearHomeomorph (ε := ε) hε_pos
  let r₀ : ℝ := min r₁ (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (by norm_num)
  refine ⟨c, hfc, ε, ⟨hε_pos, min_le_left _ _⟩, r₀, hr₀_pos, fun q ↦ ?_⟩
  let q_lift : EuclideanSpace ℝ (Fin d) := Quotient.out q
  have hq_mk : euclideanTorusMk d q_lift = q := Quotient.out_eq q
  obtain ⟨h_euc, hh_euc, hh0_euc, hball_euc⟩ := hlin_charts q_lift
  rw [isLocalProductChart_iff] at hh_euc
  -- Every point `h_euc (a, b)` in `Set.range h_euc` satisfies `dist (h_euc (a, b)) q_lift ≤ 2 * ε`:
  have hrange_dist : ∀ p, dist (h_euc p) q_lift ≤ 2 * ε := fun ⟨a, b⟩ ↦ by
    have hs_mem : h_euc (a, 0) ∈ h_euc '' (Set.univ ×ˢ {0}) :=
      ⟨(a, 0), ⟨Set.mem_univ a, rfl⟩, rfl⟩
    rw [(hh_euc.2 0 0).1, hh0_euc] at hs_mem
    have hs0 := (mem_localStableSet_iff.mp hs_mem.1) 0
    simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] at hs0
    have hu_mem : h_euc (a, b) ∈ h_euc '' ({a} ×ˢ Set.univ) :=
      ⟨(a, b), ⟨rfl, Set.mem_univ b⟩, rfl⟩
    rw [(hh_euc.2 a 0).2] at hu_mem
    have hu0 := (mem_localUnstableSet_iff.mp hu_mem.1) 0
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply] at hu0
    linarith [dist_triangle (h_euc (a, b)) (h_euc (a, 0)) q_lift,
      dist_comm q_lift (h_euc (a, 0)), dist_comm (h_euc (a, 0)) (h_euc (a, b))]
  have hrange_quarter : Set.range h_euc ⊆ Metric.ball q_lift (1 / 4) := by
    rintro _ ⟨p, rfl⟩
    rw [Metric.mem_ball]
    linarith [hrange_dist p]
  let toBall : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu)) → Metric.ball q_lift (1 / 4) :=
    fun p ↦ ⟨h_euc p, hrange_quarter ⟨p, rfl⟩⟩
  have htoBall_open : Topology.IsOpenEmbedding toBall :=
    Topology.IsOpenEmbedding.of_comp toBall Metric.isOpen_ball.isOpenEmbedding_subtypeVal hh_euc.1
  let chart := euclideanTorusMk d ∘ h_euc
  have hchart_open : Topology.IsOpenEmbedding chart :=
    (isOpenEmbedding_euclideanTorusMk_domRestrict_quarter_ball d q_lift).comp htoBall_open
  refine ⟨chart, isLocalProductChart_iff.mpr ⟨hchart_open, fun a b ↦ ⟨?_, ?_⟩⟩,
    by dsimp only [chart, Function.comp_apply]; rw [hh0_euc, hq_mk], fun y hy ↦ ?_⟩
  · ext w; constructor
    · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at hb'; subst b'
      have hmem_euc : h_euc (a', b) ∈ localStableSet (euclideanLinearHomeomorph h.abs_det_eq_one) ε
          (h_euc (a, b)) ∩ Set.range h_euc := by
        rw [← (hh_euc.2 a b).1]; exact ⟨(a', b), ⟨Set.mem_univ a', rfl⟩, rfl⟩
      have hdist_pair : dist (h_euc (a, b)) (h_euc (a', b)) < 3 * ε := by
        have h0 := (mem_localStableSet_iff.mp hmem_euc.1) 0
        simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] at h0; linarith
      refine ⟨(localStableSet_euclideanTorusMk_iff h.abs_det_eq_one hscaleA (by linarith)
        hdist_pair).mpr hmem_euc.1, ⟨(a', b), rfl⟩⟩
    · rintro ⟨hws, ⟨a', b'⟩, rfl⟩
      have hpair_lt : dist (h_euc (a, b)) (h_euc (a', b')) < 3 * ε := by
        have h0 := (mem_localStableSet_iff.mp hws) 0
        simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] at h0
        have hdeq := dist_euclideanTorusMk_eq_of_mem_ball le_rfl
          (hrange_quarter ⟨(a, b), rfl⟩) (hrange_quarter ⟨(a', b'), rfl⟩)
        dsimp only [chart, Function.comp_apply] at h0
        linarith
      have hlin := (localStableSet_euclideanTorusMk_iff h.abs_det_eq_one hscaleA (by linarith)
        hpair_lt).mp hws
      have hmem_slice : h_euc (a', b') ∈ h_euc '' (Set.univ ×ˢ {b}) := by
        rw [(hh_euc.2 a b).1]; exact ⟨hlin, ⟨(a', b'), rfl⟩⟩
      obtain ⟨⟨a'', b''⟩, ⟨-, hb''⟩, heq_euc⟩ := hmem_slice
      exact ⟨(a'', b''), ⟨Set.mem_univ _, hb''⟩, congrArg (euclideanTorusMk d) heq_euc⟩
  · ext w; constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at ha'; subst a'
      have hmem_euc : h_euc (a, b') ∈
          localUnstableSet (euclideanLinearHomeomorph h.abs_det_eq_one) ε (h_euc (a, b)) ∩
            Set.range h_euc := by
        rw [← (hh_euc.2 a b).2]; exact ⟨(a, b'), ⟨rfl, Set.mem_univ b'⟩, rfl⟩
      have hdist_pair : dist (h_euc (a, b)) (h_euc (a, b')) < 3 * ε := by
        have h0 := (mem_localUnstableSet_iff.mp hmem_euc.1) 0
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply] at h0; linarith
      refine ⟨(localUnstableSet_euclideanTorusMk_iff h.abs_det_eq_one hscaleB (by linarith)
        hdist_pair).mpr hmem_euc.1, ⟨(a, b'), rfl⟩⟩
    · rintro ⟨hwu, ⟨a', b'⟩, rfl⟩
      have hpair_lt : dist (h_euc (a, b)) (h_euc (a', b')) < 3 * ε := by
        have h0 := (mem_localUnstableSet_iff.mp hwu) 0
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply] at h0
        have hdeq := dist_euclideanTorusMk_eq_of_mem_ball le_rfl
          (hrange_quarter ⟨(a, b), rfl⟩) (hrange_quarter ⟨(a', b'), rfl⟩)
        dsimp only [chart, Function.comp_apply] at h0
        linarith
      have hlin := (localUnstableSet_euclideanTorusMk_iff h.abs_det_eq_one hscaleB (by linarith)
        hpair_lt).mp hwu
      have hmem_slice : h_euc (a', b') ∈ h_euc '' ({a} ×ˢ Set.univ) := by
        rw [(hh_euc.2 a b).2]; exact ⟨hlin, ⟨(a', b'), rfl⟩⟩
      obtain ⟨⟨a'', b''⟩, ⟨ha'', -⟩, heq_euc⟩ := hmem_slice
      exact ⟨(a'', b''), ⟨ha'', Set.mem_univ _⟩, congrArg (euclideanTorusMk d) heq_euc⟩
  · have hy_quarter : y ∈ Metric.ball (euclideanTorusMk d q_lift) (1 / 4) := by
      rw [hq_mk]; exact Metric.ball_subset_ball (min_le_right r₁ (1 / 4)) hy
    obtain ⟨z, hz_quarter, rfl⟩ := (bijOn_euclideanTorusMk_ball q_lift (τ := 1 / 4) le_rfl).2.2
      hy_quarter
    have hz_r1 : z ∈ Metric.ball q_lift r₁ := by
      rw [Metric.mem_ball]
      have hdeq := dist_euclideanTorusMk_eq_of_mem_ball le_rfl hz_quarter
        (Metric.mem_ball_self (by norm_num))
      rw [← hdeq, hq_mk]
      exact (Metric.mem_ball.mp hy).trans_le (min_le_left r₁ (1 / 4))
    obtain ⟨p₀, hp₀⟩ := hball_euc hz_r1
    exact ⟨p₀, congrArg (euclideanTorusMk d) hp₀⟩

/-- For every Euclidean hyperbolic integer matrix `A ∈ M_d(ℤ)` with splitting `E_d = F^s ⊕ F^u`,
the unimodular toral automorphism `F_A : 𝕋^d ≃ₜ 𝕋^d` satisfies uniform local product structure of
split `(finrank ℝ F^s, finrank ℝ F^u)`. -/
theorem IsEuclideanHyperbolicMatrixWith.hasUniformLocalProductSplit_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    HasUniformLocalProductSplit (Module.finrank ℝ Fs) (Module.finrank ℝ Fu)
      (toralAuto h.abs_det_eq_one) := by
  obtain ⟨c, hfc, ε, hε, r₀, hr₀, hcharts⟩ := h.exists_centered_isLocalProductChart_toralAuto
  exact hfc.hasUniformLocalProductSplit_iff_exists_charts.mpr ⟨ε, hε, r₀, hr₀, hcharts⟩

/-- For every Euclidean hyperbolic integer matrix `A ∈ M_d(ℤ)` with splitting `E_d = F^s ⊕ F^u`,
`F_A : 𝕋^d ≃ₜ 𝕋^d` satisfies uniform local product structure of index `finrank ℝ F^s` in
dimension `d`. -/
theorem IsEuclideanHyperbolicMatrixWith.hasUniformLocalProductIndex_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    HasUniformLocalProductIndex d (Module.finrank ℝ Fs) (toralAuto h.abs_det_eq_one) := by
  have hsum := h.finrank_add_finrank
  have hsub : d - Module.finrank ℝ Fs = Module.finrank ℝ Fu := by omega
  refine ⟨by omega, ?_⟩
  rw [hsub]
  exact h.hasUniformLocalProductSplit_toralAuto

/-- For every Euclidean hyperbolic integer matrix `A ∈ M_d(ℤ)`, the unimodular toral automorphism
`F_A : 𝕋^d ≃ₜ 𝕋^d` has `d`-dimensional uniform local product structure. -/
theorem IsEuclideanHyperbolicMatrix.hasUniformLocalProduct_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A) :
    HasUniformLocalProduct d (toralAuto h.abs_det_eq_one) :=
  let ⟨_, _, _, _, hA⟩ := h; hA.hasUniformLocalProductIndex_toralAuto.hasUniformLocalProduct

/-- For every Euclidean hyperbolic integer matrix `A ∈ M_d(ℤ)`, `F_A : 𝕋^d ≃ₜ 𝕋^d` has canonical
coordinates. -/
theorem IsEuclideanHyperbolicMatrix.hasCanonicalCoordinates_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A) :
    HasCanonicalCoordinates (toralAuto h.abs_det_eq_one) :=
  let ⟨_, _, _, _, hA⟩ := h; hA.hasUniformLocalProductSplit_toralAuto.hasCanonicalCoordinates

/-- For every Euclidean hyperbolic integer matrix `A ∈ M_d(ℤ)`, `F_A : 𝕋^d ≃ₜ 𝕋^d` has the
two-sided shadowing property. -/
theorem IsEuclideanHyperbolicMatrix.hasTwoSidedShadowing_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A) :
    HasTwoSidedShadowing (toralAuto h.abs_det_eq_one) :=
  let ⟨_, _, _, _, hA⟩ := h; hA.hasUniformLocalProductSplit_toralAuto.hasTwoSidedShadowing

/-- For every Euclidean hyperbolic integer matrix `A ∈ M_d(ℤ)`, `F_A : 𝕋^d ≃ₜ 𝕋^d` is a
topological Anosov homeomorphism. -/
theorem IsEuclideanHyperbolicMatrix.isTopologicalAnosov_toralAuto {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A) :
    IsTopologicalAnosov (toralAuto h.abs_det_eq_one) :=
  let ⟨_, _, _, _, hA⟩ := h; hA.hasUniformLocalProductSplit_toralAuto.isTopologicalAnosov

/-- Every homeomorphism topologically conjugate to a linear Anosov toral automorphism in dimension
`d` forces `2 ≤ d`. -/
theorem IsConjugateToLinearAnosov.two_le_dim {d : ℕ} {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M}
    (hf : IsConjugateToLinearAnosov d f) : 2 ≤ d :=
  let ⟨_, hA, _, _⟩ := hf; hA.two_le_dim

/-- Every topological space carrying a homeomorphism topologically conjugate to a linear Anosov
toral automorphism in dimension `d` is homeomorphic to `EuclideanTorus d`. -/
theorem IsConjugateToLinearAnosov.nonempty_homeomorph_euclideanTorus {d : ℕ} {M : Type*}
    [TopologicalSpace M] {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) :
    Nonempty (M ≃ₜ EuclideanTorus d) :=
  let ⟨_, _, e, _⟩ := hf; ⟨e⟩

/-- Every topological space carrying a homeomorphism topologically conjugate to a linear Anosov
toral automorphism in dimension `d` admits a `d`-dimensional Euclidean universal cover. -/
theorem IsConjugateToLinearAnosov.admitsEuclideanUniversalCover {d : ℕ} {M : Type*}
    [TopologicalSpace M] {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) :
    TopologicalSpace.AdmitsEuclideanUniversalCover d M :=
  let ⟨_, _, e, _⟩ := hf; (admitsEuclideanUniversalCover_euclideanTorus d).of_homeomorph e.symm

/-- Every topological space carrying a homeomorphism topologically conjugate to a linear Anosov
toral automorphism admits a contractible universal cover. -/
theorem IsConjugateToLinearAnosov.admitsContractibleUniversalCover {d : ℕ} {M : Type*}
    [TopologicalSpace M] {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) :
    TopologicalSpace.AdmitsContractibleUniversalCover M :=
  hf.admitsEuclideanUniversalCover.admitsContractibleUniversalCover

/-- Every topological space carrying a homeomorphism topologically conjugate to a linear Anosov
toral automorphism in dimension `d` has free abelian fundamental group of rank `d`. -/
theorem IsConjugateToLinearAnosov.hasFreeAbelianFundamentalGroup {d : ℕ} {M : Type*}
    [TopologicalSpace M] {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) :
    TopologicalSpace.HasFreeAbelianFundamentalGroup d M :=
  let ⟨_, _, e, _⟩ := hf; (hasFreeAbelianFundamentalGroup_euclideanTorus d).of_homeomorph e.symm

/-- On a metric space `M`, if `f : M ≃ₜ M` is topologically conjugate to a linear Anosov toral
automorphism in dimension `d`, then `M` is compact and `f` satisfies uniform local product
structure of some constant interior index `1 ≤ r ≤ d - 1` in dimension `d`. -/
theorem IsConjugateToLinearAnosov.exists_hasUniformLocalProductIndex {d : ℕ} {M : Type*}
    [MetricSpace M] {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ d - 1 ∧ HasUniformLocalProductIndex d r f := by
  obtain ⟨A, ⟨Fs, Fu, C, lam, hA⟩, e, hconj⟩ := hf
  have : CompactSpace M := e.symm.compactSpace
  have hsum := hA.finrank_add_finrank
  have hr1 := hA.one_le_finrank_left
  have hu1 := hA.one_le_finrank_right
  refine ⟨Module.finrank ℝ Fs, hr1, by omega,
    (hasUniformLocalProductIndex_iff_of_homeomorph_compactSpace hconj).mpr
      hA.hasUniformLocalProductIndex_toralAuto⟩

/-- On a metric space `M`, any homeomorphism `f : M ≃ₜ M` topologically conjugate to a linear
Anosov toral automorphism in dimension `d` has `d`-dimensional uniform local product structure. -/
theorem IsConjugateToLinearAnosov.hasUniformLocalProduct {d : ℕ} {M : Type*} [MetricSpace M]
    {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) : HasUniformLocalProduct d f := by
  obtain ⟨A, hA, e, hconj⟩ := hf
  have : CompactSpace M := e.symm.compactSpace
  exact (hasUniformLocalProduct_iff_of_homeomorph_compactSpace hconj).mpr
    hA.hasUniformLocalProduct_toralAuto

/-- On a metric space `M`, any homeomorphism `f : M ≃ₜ M` topologically conjugate to a linear
Anosov toral automorphism in dimension `d` is a topological Anosov homeomorphism. -/
theorem IsConjugateToLinearAnosov.isTopologicalAnosov {d : ℕ} {M : Type*} [MetricSpace M]
    {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) : IsTopologicalAnosov f := by
  obtain ⟨A, hA, e, hconj⟩ := hf
  have : CompactSpace M := e.symm.compactSpace
  exact (isTopologicalAnosov_iff_of_homeomorph_compactSpace hconj).mpr
    hA.isTopologicalAnosov_toralAuto

/-- On a metric space `M`, any homeomorphism `f : M ≃ₜ M` topologically conjugate to a linear
Anosov toral automorphism has canonical coordinates. -/
theorem IsConjugateToLinearAnosov.hasCanonicalCoordinates {d : ℕ} {M : Type*} [MetricSpace M]
    {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) : HasCanonicalCoordinates f := by
  obtain ⟨e⟩ := hf.nonempty_homeomorph_euclideanTorus
  have : CompactSpace M := e.symm.compactSpace
  exact (isTopologicalAnosov_iff_hasCanonicalCoordinates.mp hf.isTopologicalAnosov).2

/-- On a metric space `M`, any homeomorphism `f : M ≃ₜ M` topologically conjugate to a linear
Anosov toral automorphism has the two-sided shadowing property. -/
theorem IsConjugateToLinearAnosov.hasTwoSidedShadowing {d : ℕ} {M : Type*} [MetricSpace M]
    {f : M ≃ₜ M} (hf : IsConjugateToLinearAnosov d f) : HasTwoSidedShadowing f :=
  hf.isTopologicalAnosov.hasTwoSidedShadowing

end ToralUniversalCoverAndDescent

/-! ### 2. Codimension-one uniform local product and global-product cover predicates -/

section CodimensionOneDefinitionsAndWitnesses

/-- A homeomorphism `f : M ≃ₜ M` of a pseudometric space satisfies **codimension-one uniform local
product structure in dimension `n`** if `1 ≤ n` and `f` has uniform local product structure either
of index `1` or of index `n - 1` in dimension `n`. -/
def HasCodimensionOneUniformLocalProduct (n : ℕ) {M : Type*} [PseudoMetricSpace M] (f : M ≃ₜ M) :
    Prop :=
  1 ≤ n ∧ (HasUniformLocalProductIndex n 1 f ∨ HasUniformLocalProductIndex n (n - 1) f)

/-- Definitional unfolding of `Dynamics.HasCodimensionOneUniformLocalProduct`. -/
lemma hasCodimensionOneUniformLocalProduct_def (n : ℕ) {M : Type*} [PseudoMetricSpace M]
    (f : M ≃ₜ M) :
    HasCodimensionOneUniformLocalProduct n f =
      (1 ≤ n ∧ (HasUniformLocalProductIndex n 1 f ∨ HasUniformLocalProductIndex n (n - 1) f)) := rfl

/-- Characterization of `Dynamics.HasCodimensionOneUniformLocalProduct` by `1 ≤ n` and uniform
local product structure of index `1` or `n - 1`. -/
@[simp, grind =]
lemma hasCodimensionOneUniformLocalProduct_iff {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {f : M ≃ₜ M} :
    HasCodimensionOneUniformLocalProduct n f ↔
      1 ≤ n ∧ (HasUniformLocalProductIndex n 1 f ∨ HasUniformLocalProductIndex n (n - 1) f) :=
  Iff.rfl

/-- Inversion symmetry of `Dynamics.HasCodimensionOneUniformLocalProduct`. -/
theorem HasCodimensionOneUniformLocalProduct.symm {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {f : M ≃ₜ M} (hf : HasCodimensionOneUniformLocalProduct n f) :
    HasCodimensionOneUniformLocalProduct n f.symm := by
  have hn : 1 ≤ n := hf.1
  refine ⟨hn, ?_⟩
  rcases hf.2 with h1 | hn1
  · exact Or.inr h1.symm
  · have hsub : n - (n - 1) = 1 := by omega
    have hs := hn1.symm
    rw [hsub] at hs
    exact Or.inl hs

/-- On a compact metric space, codimension-one uniform local product structure in dimension `n`
implies `n`-dimensional uniform local product structure. -/
theorem HasCodimensionOneUniformLocalProduct.hasUniformLocalProduct {n : ℕ} {M : Type*}
    [MetricSpace M] [CompactSpace M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) : HasUniformLocalProduct n f :=
  hf.2.elim HasUniformLocalProductIndex.hasUniformLocalProduct
    HasUniformLocalProductIndex.hasUniformLocalProduct

/-- On a compact metric space, codimension-one uniform local product structure implies the
topological Anosov property. -/
theorem HasCodimensionOneUniformLocalProduct.isTopologicalAnosov {n : ℕ} {M : Type*}
    [MetricSpace M] [CompactSpace M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) : IsTopologicalAnosov f :=
  hf.hasUniformLocalProduct.isTopologicalAnosov

/-- A homeomorphism `f : M ≃ₜ M` of a topological space `M : Type u` **admits a codimension-one
global-product cover of rank `n`** if there exist `r ≤ n` with `r = 1 ∨ r + 1 = n`, a nonempty
metric space `X : Type u`, a covering map `P : X → M`, and a homeomorphism `f̃ : X ≃ₜ X` satisfying
`P ∘ f̃ = f ∘ P` such that `f̃` has global product structure of split `(r, n - r)` and
`deck(P) ≃* Multiplicative (Fin n → ℤ)`. -/
def AdmitsCodimensionOneGlobalProductCover (n : ℕ) {M : Type u} [TopologicalSpace M]
    (f : M ≃ₜ M) : Prop :=
  ∃ r : ℕ, r ≤ n ∧ (r = 1 ∨ r + 1 = n) ∧
    ∃ (X : Type u) (_ : MetricSpace X) (_ : Nonempty X) (P : X → M) (ftilde : X ≃ₜ X),
      IsCoveringMap P ∧ Function.Semiconj P ftilde f ∧
      HasGlobalProductSplit r (n - r) ftilde ∧
      Nonempty (deck P ≃* Multiplicative (Fin n → ℤ))

/-- Definitional unfolding of `Dynamics.AdmitsCodimensionOneGlobalProductCover`. -/
lemma admitsCodimensionOneGlobalProductCover_def (n : ℕ) {M : Type u} [TopologicalSpace M]
    (f : M ≃ₜ M) :
    AdmitsCodimensionOneGlobalProductCover n f =
      ∃ r : ℕ, r ≤ n ∧ (r = 1 ∨ r + 1 = n) ∧
        ∃ (X : Type u) (_ : MetricSpace X) (_ : Nonempty X) (P : X → M) (ftilde : X ≃ₜ X),
          IsCoveringMap P ∧ Function.Semiconj P ftilde f ∧
          HasGlobalProductSplit r (n - r) ftilde ∧
          Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)) := rfl

/-- Characterization of `Dynamics.AdmitsCodimensionOneGlobalProductCover` by a covering lift with
codimension-one global product structure and free abelian deck group of rank `n`. -/
@[simp, grind =]
lemma admitsCodimensionOneGlobalProductCover_iff {n : ℕ} {M : Type u} [TopologicalSpace M]
    {f : M ≃ₜ M} :
    AdmitsCodimensionOneGlobalProductCover n f ↔
      ∃ r : ℕ, r ≤ n ∧ (r = 1 ∨ r + 1 = n) ∧
        ∃ (X : Type u) (_ : MetricSpace X) (_ : Nonempty X) (P : X → M) (ftilde : X ≃ₜ X),
          IsCoveringMap P ∧ Function.Semiconj P ftilde f ∧
          HasGlobalProductSplit r (n - r) ftilde ∧
          Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)) := Iff.rfl

/-- Unconditional positive witness: Arnold's cat map `toralAuto abs_det_catMap` on
`EuclideanTorus 2` satisfies codimension-one uniform local product structure in dimension `2`. -/
theorem hasCodimensionOneUniformLocalProduct_toralAuto_catMap :
    HasCodimensionOneUniformLocalProduct 2 (toralAuto abs_det_catMap) := by
  refine ⟨by norm_num, Or.inl ?_⟩
  simpa only [finrank_catStableSubmodule] using
    isEuclideanHyperbolicMatrixWith_catMap.hasUniformLocalProductIndex_toralAuto

/-- Unconditional positive witness: Arnold's cat map `toralAuto abs_det_catMap` on
`EuclideanTorus 2` admits a codimension-one global-product cover of rank `2`. -/
theorem admitsCodimensionOneGlobalProductCover_toralAuto_catMap :
    AdmitsCodimensionOneGlobalProductCover 2 (toralAuto abs_det_catMap) := by
  refine ⟨1, by norm_num, Or.inl rfl, EuclideanSpace ℝ (Fin 2), inferInstance, ⟨0⟩,
    euclideanTorusMk 2, euclideanLinearHomeomorph abs_det_catMap, isCoveringMap_euclideanTorusMk 2,
    semiconj_euclideanTorusMk_toralAuto abs_det_catMap, ?_,
    ⟨(euclideanTorusDeckMulEquiv 2).symm⟩⟩
  simpa only [finrank_catStableSubmodule, finrank_catUnstableSubmodule] using
    isEuclideanHyperbolicMatrixWith_catMap.hasGlobalProductSplit_euclideanLinearHomeomorph

/-- Unconditional negative witness: on any nontrivial connected metric space `M`,
`Homeomorph.refl M` fails codimension-one uniform local product structure in every dimension `n`. -/
theorem not_hasCodimensionOneUniformLocalProduct_refl {M : Type*} [MetricSpace M]
    [ConnectedSpace M] [Nontrivial M] (n : ℕ) :
    ¬ HasCodimensionOneUniformLocalProduct n (Homeomorph.refl M) := by
  rintro ⟨-, ⟨-, h1⟩ | ⟨-, hn1⟩⟩
  · exact not_hasUniformLocalProductSplit_refl 1 (n - 1) h1
  · exact not_hasUniformLocalProductSplit_refl (n - 1) (n - (n - 1)) hn1

/-- Unconditional negative witness: on `EuclideanTorus 1`, no homeomorphism `f` admits a
codimension-one global-product cover of rank `2` (since its fundamental group has rank `1 ≠ 2`). -/
theorem not_admitsCodimensionOneGlobalProductCover_euclideanTorus_one
    (f : EuclideanTorus 1 ≃ₜ EuclideanTorus 1) :
    ¬ AdmitsCodimensionOneGlobalProductCover 2 f := by
  rintro ⟨r, -, -, X, mX, hneX, P, ftilde, hP, -, hglob, ⟨edeck⟩⟩
  let : MetricSpace X := mX
  have : Nonempty X := hneX
  have hsurj : Function.Surjective P := IsCoveringMap.surjective hP
  have hU := hglob.isUniversalCoveringMap hP hsurj
  have hrank2 : TopologicalSpace.HasFreeAbelianFundamentalGroup 2 (EuclideanTorus 1) :=
    hU.hasFreeAbelianFundamentalGroup_iff.mpr ⟨edeck⟩
  have h12 := (hasFreeAbelianFundamentalGroup_euclideanTorus 1).eq_of_hasFreeAbelianFundamentalGroup
    hrank2
  omega

/-- `[Nontrivial]` non-vacuity witness for `HasCodimensionOneUniformLocalProduct`. -/
theorem exists_nontrivial_hasCodimensionOneUniformLocalProduct :
    ∃ (M : Type) (_ : MetricSpace M), CompactSpace M ∧ ConnectedSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, HasCodimensionOneUniformLocalProduct 2 f :=
  ⟨EuclideanTorus 2, inferInstance, inferInstance, inferInstance, inferInstance,
    toralAuto abs_det_catMap, hasCodimensionOneUniformLocalProduct_toralAuto_catMap⟩

/-- `[Nontrivial]` non-tautology witness for `HasCodimensionOneUniformLocalProduct`. -/
theorem exists_nontrivial_not_hasCodimensionOneUniformLocalProduct :
    ∃ (M : Type) (_ : MetricSpace M), CompactSpace M ∧ ConnectedSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, ¬ HasCodimensionOneUniformLocalProduct 2 f :=
  ⟨EuclideanTorus 2, inferInstance, inferInstance, inferInstance, inferInstance,
    Homeomorph.refl (EuclideanTorus 2), not_hasCodimensionOneUniformLocalProduct_refl 2⟩

/-- `[Nontrivial]` non-vacuity witness for `AdmitsCodimensionOneGlobalProductCover`. -/
theorem exists_nontrivial_admitsCodimensionOneGlobalProductCover :
    ∃ (M : Type) (_ : MetricSpace M), CompactSpace M ∧ ConnectedSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, AdmitsCodimensionOneGlobalProductCover 2 f :=
  ⟨EuclideanTorus 2, inferInstance, inferInstance, inferInstance, inferInstance,
    toralAuto abs_det_catMap, admitsCodimensionOneGlobalProductCover_toralAuto_catMap⟩

/-- `[Nontrivial]` non-tautology witness for `AdmitsCodimensionOneGlobalProductCover`. -/
theorem exists_nontrivial_not_admitsCodimensionOneGlobalProductCover :
    ∃ (M : Type) (_ : MetricSpace M), CompactSpace M ∧ ConnectedSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, ¬ AdmitsCodimensionOneGlobalProductCover 2 f :=
  ⟨EuclideanTorus 1, inferInstance, inferInstance, inferInstance, inferInstance,
    Homeomorph.refl (EuclideanTorus 1),
    not_admitsCodimensionOneGlobalProductCover_euclideanTorus_one _⟩

end CodimensionOneDefinitionsAndWitnesses

/-! ### 3. Unconditional zero-dimensional and one-dimensional rigidity -/

section LowDimensionalRigidity

/-- **Zero-Dimensional Manifold Subsingleton Lemma**: every preconnected topological `0`-manifold
modeled on `EuclideanSpace ℝ (Fin 0)` has at most one element. -/
theorem subsingleton_of_chartedSpace_zero (M : Type*) [TopologicalSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] : Subsingleton M where
  allEq x y := by
    let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
    have hx_src : x ∈ e.source := mem_chart_source _ x
    have hsrc_eq : e.source = {x} := by
      ext z; constructor
      · intro hz
        have heq_e : e z = e x := Subsingleton.elim (e z) (e x)
        exact (e.left_inv hz).symm.trans ((congrArg e.symm heq_e).trans (e.left_inv hx_src))
      · rintro rfl; exact hx_src
    have hx_open : IsOpen ({x} : Set M) := hsrc_eq ▸ e.open_source
    have hy_open : IsOpen ({x}ᶜ : Set M) := by
      rw [isOpen_iff_forall_mem_open]
      intro z hz
      let ez := chartAt (EuclideanSpace ℝ (Fin 0)) z
      have hz_src : z ∈ ez.source := mem_chart_source _ z
      have hez_eq : ez.source = {z} := by
        ext w; constructor
        · intro hw
          have heq_ez : ez w = ez z := Subsingleton.elim (ez w) (ez z)
          exact (ez.left_inv hw).symm.trans ((congrArg ez.symm heq_ez).trans (ez.left_inv hz_src))
        · rintro rfl; exact hz_src
      refine ⟨{z}, ?_, hez_eq ▸ ez.open_source, rfl⟩
      rintro w rfl; exact hz
    have hclopen : IsClopen ({x} : Set M) := ⟨isOpen_compl_iff.mp hy_open, hx_open⟩
    rcases isClopen_iff.mp hclopen with hempty | huniv
    · exact ((Set.singleton_nonempty x).ne_empty hempty).elim
    · exact (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)).symm

/-- **Unconditional Zero-Dimensional Toral Rigidity**: every connected topological `0`-manifold
without boundary is unconditionally homeomorphic to `EuclideanTorus 0`. -/
theorem nonempty_homeomorph_euclideanTorus_zero (M : Type*) [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    Nonempty (M ≃ₜ EuclideanTorus 0) := by
  have : Subsingleton M := subsingleton_of_chartedSpace_zero M
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  refine ⟨{ toFun := fun _ ↦ 0
            invFun := fun _ ↦ x₀
            left_inv := fun x ↦ Subsingleton.elim x₀ x
            right_inv := fun y ↦ Subsingleton.elim 0 y
            continuous_toFun := continuous_const
            continuous_invFun := continuous_const }⟩

/-- **One-Dimensional Non-Expansivity on Toral Homeomorphs**: for any metric space `M` homeomorphic
to `EuclideanTorus 1`, no homeomorphism `f : M ≃ₜ M` is two-sided expansive. -/
theorem not_isTwoSidedExpansive_of_homeomorph_euclideanTorus_one {M : Type*} [MetricSpace M]
    (he : Nonempty (M ≃ₜ EuclideanTorus 1)) (f : M ≃ₜ M) :
    ¬ IsTwoSidedExpansive f := by
  obtain ⟨e⟩ := he
  have : CompactSpace M := e.symm.compactSpace
  let g : EuclideanTorus 1 ≃ₜ EuclideanTorus 1 := e.symm.trans (f.trans e)
  have hconj : Function.Semiconj e f g := fun x ↦ by
    dsimp only [g, Homeomorph.trans_apply]; rw [e.symm_apply_apply]
  intro hf
  exact not_isTwoSidedExpansive_of_chartedSpace_one g
    ((isTwoSidedExpansive_iff_of_homeomorph_compactSpace hconj).mp hf)

/-- For any metric space `M` homeomorphic to `EuclideanTorus 1`, no homeomorphism `f : M ≃ₜ M` is
topological Anosov. -/
theorem not_isTopologicalAnosov_of_homeomorph_euclideanTorus_one {M : Type*} [MetricSpace M]
    (he : Nonempty (M ≃ₜ EuclideanTorus 1)) (f : M ≃ₜ M) :
    ¬ IsTopologicalAnosov f :=
  fun hf ↦ not_isTwoSidedExpansive_of_homeomorph_euclideanTorus_one he f hf.isTwoSidedExpansive

/-- **Unconditional One-Dimensional Franks–Manning–Hiraide Classification**: on any metric space `M`
homeomorphic to `EuclideanTorus 1`, `f : M ≃ₜ M` is topological Anosov if and only if `f` is
topologically conjugate to a linear Anosov toral automorphism in dimension `1` (both conditions
being unconditionally false). -/
theorem isTopologicalAnosov_iff_isConjugateToLinearAnosov_one {M : Type*} [MetricSpace M]
    (he : Nonempty (M ≃ₜ EuclideanTorus 1)) (f : M ≃ₜ M) :
    IsTopologicalAnosov f ↔ IsConjugateToLinearAnosov 1 f :=
  ⟨fun hf ↦ (not_isTopologicalAnosov_of_homeomorph_euclideanTorus_one he f hf).elim,
    fun hc ↦ (not_isConjugateToLinearAnosov_one f hc).elim⟩

end LowDimensionalRigidity

end Dynamics
