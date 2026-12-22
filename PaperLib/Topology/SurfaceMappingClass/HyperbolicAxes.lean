module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import PaperLib.Topology.SurfaceMappingClass.IdealBoundaryMap
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Hyperbolic Axes, Translation Length, and Discrete Fixed-Point Sharing

This module establishes the hyperbolic geometry of non-identity elements in discrete, cocompact,
freely acting Fuchsian groups `Γ ≤ PSL(2, ℝ)` (in particular `hyperbolicSurfaceGroup hg`):

- Every non-identity `γ ∈ Γ` is hyperbolic (`isHyperbolic_of_cocompact_free`,
  `isHyperbolic_hyperbolicSurfaceGroup`), with a unique invariant geodesic axis `hyperbolicAxis`
  and positive translation length `translationLength`.
- Two nontrivial elements of `Γ` share an ideal fixed point in `OnePoint ℝ` if and only if they
  commute, in which case they share the exact same pair of ideal fixed points and admit a common
  nontrivial integer power `γ ^ m = δ ^ n` (`commute_and_eq_fixedPoints_of_shared_fixedPoint`).
- Consequently, non-commuting elements and non-centralizing conjugates have disjoint ideal
  fixed-point pairs (`disjoint_fixedPoints_of_not_commute`,
  `disjoint_fixedPoints_conj_of_not_commute`).
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)
open Matrix.ProjectiveSpecialLinearGroup (IsParabolic upperRightHom)

section HyperbolicElements

/-- Conjugation preserves hyperbolicity in `PSL(2, ℝ)`. -/
theorem isHyperbolic_conj (h : PSL(2, ℝ)) {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    IsHyperbolic (h * g * h⁻¹) := by
  obtain ⟨σ, s, hs, rfl⟩ := (isHyperbolic_def g).1 hg
  exact (isHyperbolic_def _).2 ⟨h * σ, s, hs, by group⟩

/-- A cocompact subgroup `Γ ≤ PSL(2, ℝ)` has a bounded fundamental ball around `I`. -/
private theorem exists_pos_orbit_dist_le_of_cocompact_free (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, ∃ γ : Γ, dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) z ≤ R := by
  let q : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk (MulAction.orbitRel Γ ℍ)
  let U : ℕ → Set (MulAction.orbitRel.Quotient Γ ℍ) :=
    fun n ↦ q '' Metric.ball UpperHalfPlane.I (n : ℝ)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    rw [isOpen_coinduced]
    have hpre : q ⁻¹' U n =
        ⋃ γ : Γ, (fun z : ℍ ↦ (γ : PSL(2, ℝ)) • z) '' Metric.ball UpperHalfPlane.I (n : ℝ) := by
      ext z
      simp only [mem_preimage, mem_image, mem_iUnion, U]
      constructor
      · rintro ⟨w, hw, heq⟩
        obtain ⟨γ, hγ⟩ := Quotient.exact heq
        exact ⟨γ⁻¹, w, hw, by
          rw [Subgroup.coe_inv, inv_smul_eq_iff]; exact hγ.symm⟩
      · rintro ⟨γ, w, hw, rfl⟩
        exact ⟨w, hw, Quotient.sound ⟨γ⁻¹, by
          change ((γ⁻¹ : Γ) : PSL(2, ℝ)) • ((γ : PSL(2, ℝ)) • w) = w
          rw [Subgroup.coe_inv, inv_smul_smul]⟩⟩
    change IsOpen (q ⁻¹' U n)
    rw [hpre]
    refine isOpen_iUnion fun γ ↦ ?_
    have himg : (fun z : ℍ ↦ (γ : PSL(2, ℝ)) • z) '' Metric.ball UpperHalfPlane.I (n : ℝ) =
        (fun z : ℍ ↦ (γ : PSL(2, ℝ))⁻¹ • z) ⁻¹' Metric.ball UpperHalfPlane.I (n : ℝ) := by
      ext z; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by rwa [← h, inv_smul_smul],
        fun hz ↦ ⟨(γ : PSL(2, ℝ))⁻¹ • z, hz, smul_inv_smul _ _⟩⟩
    rw [himg]
    exact isOpen_ball.preimage (isometry_smul ℍ (γ : PSL(2, ℝ))⁻¹).continuous
  have hU_cov : (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) ⊆ ⋃ n : ℕ, U n := by
    intro p _
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    refine mem_iUnion.2 ⟨⌈dist z UpperHalfPlane.I⌉₊ + 1, z, ?_, rfl⟩
    rw [Metric.mem_ball]
    calc dist z UpperHalfPlane.I ≤ (⌈dist z UpperHalfPlane.I⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈dist z UpperHalfPlane.I⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  refine ⟨((t.sup id : ℕ) : ℝ) + 1, by positivity, fun z ↦ ?_⟩
  have hmem : q z ∈ ⋃ n ∈ t, U n := ht (mem_univ _)
  simp only [mem_iUnion, mem_image, U] at hmem
  obtain ⟨n, hnt, w, hw, heq⟩ := hmem
  obtain ⟨γ, hγ⟩ := Quotient.exact heq
  refine ⟨γ⁻¹, ?_⟩
  have hγw : (γ : PSL(2, ℝ)) • z = w := hγ
  have hle : (n : ℝ) ≤ (t.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hnt
  rw [Subgroup.coe_inv, dist_comm, ← (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, smul_inv_smul, hγw]
  linarith [Metric.mem_ball.1 hw]

/-- A discrete, cocompact, freely acting Fuchsian group contains no parabolic elements. -/
theorem not_isParabolic_of_cocompact_free (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {g : PSL(2, ℝ)} (hgΓ : g ∈ Γ) : ¬ IsParabolic g := by
  intro hpar
  obtain ⟨σ, x, hx, hgx⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.1 hpar
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le_of_cocompact_free Γ
  let z : ℕ → ℍ := fun n ↦ σ • UpperHalfPlane.mk ⟨0, (n : ℝ) + 1⟩ (by positivity)
  have hzy_ex : ∀ n : ℕ, ∃ γ : Γ, dist ((γ : PSL(2, ℝ)) • z n) UpperHalfPlane.I ≤ R := by
    intro n
    obtain ⟨γ, hγ⟩ := hcov (z n)
    exact ⟨γ⁻¹, by
      rw [Subgroup.coe_inv, ← (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, smul_inv_smul, dist_comm]
      exact hγ⟩
  choose γ hγ using hzy_ex
  let h : ℕ → Γ := fun n ↦ γ n * ⟨g, hgΓ⟩ * (γ n)⁻¹
  have hdisp : Tendsto (fun n : ℕ ↦ dist (g • z n) (z n)) atTop (𝓝 0) := by
    have hdist_le (n : ℕ) : dist (g • z n) (z n) ≤ 2 * |x| / ((n : ℝ) + 1) := by
      have hcosh : Real.cosh (dist (g • z n) (z n)) = 1 + x ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) := by
        dsimp only [z]
        rw [hgx, mul_smul, mul_smul, inv_smul_smul, (isometry_smul ℍ σ).dist_eq,
          upperRightHom_smul, UpperHalfPlane.cosh_dist']
        simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, UpperHalfPlane.mk_re,
          UpperHalfPlane.mk_im, add_zero, sub_zero]
        have hy : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have h2sinh : 2 * Real.sinh (dist (g • z n) (z n) / 2) ^ 2 =
          x ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) := by
        have hdouble : Real.cosh (dist (g • z n) (z n)) =
            1 + 2 * Real.sinh (dist (g • z n) (z n) / 2) ^ 2 := by
          have := Real.cosh_two_mul (dist (g • z n) (z n) / 2)
          rw [mul_div_cancel₀ _ two_ne_zero] at this
          have hsq := Real.cosh_sq (dist (g • z n) (z n) / 2)
          linarith
        linarith
      have hsinh_ge : dist (g • z n) (z n) / 4 ≤ Real.sinh (dist (g • z n) (z n) / 2) := by
        have hd0 : 0 ≤ dist (g • z n) (z n) / 2 := div_nonneg dist_nonneg zero_le_two
        have h1 : dist (g • z n) (z n) / 2 + 1 ≤ Real.exp (dist (g • z n) (z n) / 2) :=
          Real.add_one_le_exp _
        have h3 : Real.exp (-(dist (g • z n) (z n) / 2)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 hd0)
        rw [Real.sinh_eq]; linarith
      have hsq : (dist (g • z n) (z n) / 4) ^ 2 ≤ (|x| / (2 * ((n : ℝ) + 1))) ^ 2 := by
        have hnn : 0 ≤ dist (g • z n) (z n) / 4 := div_nonneg dist_nonneg (by norm_num)
        have hle1 : (dist (g • z n) (z n) / 4) ^ 2 ≤ Real.sinh (dist (g • z n) (z n) / 2) ^ 2 :=
          pow_le_pow_left₀ hnn hsinh_ge 2
        have hrhs : Real.sinh (dist (g • z n) (z n) / 2) ^ 2 =
            (|x| / (2 * ((n : ℝ) + 1))) ^ 2 := by
          rw [div_pow, sq_abs]
          have hy : (n : ℝ) + 1 ≠ 0 := by positivity
          have : 2 * (Real.sinh (dist (g • z n) (z n) / 2) ^ 2) =
              x ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) := h2sinh
          field_simp at this ⊢; linarith
        linarith
      have hle2 : dist (g • z n) (z n) / 4 ≤ |x| / (2 * ((n : ℝ) + 1)) := by
        have hnn : 0 ≤ |x| / (2 * ((n : ℝ) + 1)) := by positivity
        nlinarith [sq_nonneg (dist (g • z n) (z n) / 4 - |x| / (2 * ((n : ℝ) + 1)))]
      have hy : (n : ℝ) + 1 ≠ 0 := by positivity
      calc
        dist (g • z n) (z n) = 4 * (dist (g • z n) (z n) / 4) := by ring
        _ ≤ 4 * (|x| / (2 * ((n : ℝ) + 1))) := by linarith
        _ = 2 * |x| / ((n : ℝ) + 1) := by field_simp; ring
    have hlim : Tendsto (fun n : ℕ ↦ 2 * |x| / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 * |x|) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((2 * |x|) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ by ring
    exact squeeze_zero (fun _ ↦ dist_nonneg) hdist_le hlim
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hdisp).2 1 zero_lt_one)
  have hball_mem : ∀ n ≥ N₀, h n ∈ {k : Γ | dist ((k : PSL(2, ℝ)) • UpperHalfPlane.I)
      UpperHalfPlane.I ≤ 2 * R + 1} := by
    intro n hn
    change dist (((γ n : PSL(2, ℝ)) * g * (γ n : PSL(2, ℝ))⁻¹) • UpperHalfPlane.I)
      UpperHalfPlane.I ≤ 2 * R + 1
    set w := (γ n : PSL(2, ℝ)) • z n
    have hwI : dist w UpperHalfPlane.I ≤ R := hγ n
    have hhw :
        dist (((γ n : PSL(2, ℝ)) * g * (γ n : PSL(2, ℝ))⁻¹) • w) w = dist (g • z n) (z n) := by
      dsimp only [w]
      rw [mul_smul, mul_smul, inv_smul_smul, (isometry_smul ℍ (γ n : PSL(2, ℝ))).dist_eq]
    have ht := dist_triangle4 (((γ n : PSL(2, ℝ)) * g * (γ n : PSL(2, ℝ))⁻¹) • UpperHalfPlane.I)
      (((γ n : PSL(2, ℝ)) * g * (γ n : PSL(2, ℝ))⁻¹) • w) w UpperHalfPlane.I
    rw [(isometry_smul ℍ _).dist_eq, dist_comm UpperHalfPlane.I w, hhw] at ht
    linarith [hN₀ n hn]
  have hfin : ({k : Γ | dist ((k : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * R + 1} :
      Set Γ).Finite := by
    have hsub : {k : Γ | dist ((k : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * R + 1} ⊆
        {k : Γ | ((k : Γ) • closedBall UpperHalfPlane.I (2 * R + 1) ∩
          closedBall UpperHalfPlane.I (2 * R + 1)).Nonempty} := by
      intro k hk
      exact ⟨(k : PSL(2, ℝ)) • UpperHalfPlane.I,
        ⟨UpperHalfPlane.I, mem_closedBall_self (by positivity), rfl⟩, mem_closedBall.2 hk⟩
    exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_closedBall UpperHalfPlane.I (2 * R + 1))
      (isCompact_closedBall UpperHalfPlane.I (2 * R + 1))).subset hsub
  have hinf : ∃ k : Γ, Set.Infinite {n : ℕ | N₀ ≤ n ∧ h n = k} := by
    have huniv : {n : ℕ | N₀ ≤ n} ⊆
        ⋃ k ∈ {k : Γ | dist ((k : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * R + 1},
          {n : ℕ | N₀ ≤ n ∧ h n = k} := fun n hn ↦
      mem_iUnion₂.2 ⟨h n, hball_mem n hn, hn, rfl⟩
    by_contra hall
    push Not at hall
    exact (Set.Ici_infinite N₀) ((hfin.biUnion fun k _ ↦ hall k).subset huniv)
  obtain ⟨k, hk_inf⟩ := hinf
  have hpar_k : IsParabolic (k : PSL(2, ℝ)) := by
    obtain ⟨n, _, hnk⟩ := hk_inf.nonempty
    rw [← hnk]
    exact (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff _ _).2 hpar
  have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, h (φ m) = k := by
    classical
    exact ⟨Nat.nth (· ∈ {n : ℕ | N₀ ≤ n ∧ h n = k}), Nat.nth_strictMono hk_inf,
      fun m ↦ (Nat.nth_mem_of_infinite hk_inf m).2⟩
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := hex_sub
  obtain ⟨w₀, _, ψ, hψ_mono, hw₀⟩ := (isCompact_closedBall UpperHalfPlane.I R).tendsto_subseq
    (fun m ↦ mem_closedBall.2 (hγ (φ m)))
  have hkw₀ : (k : PSL(2, ℝ)) • w₀ = w₀ := by
    have hlim1 : Tendsto
        (fun m : ℕ ↦ dist ((k : PSL(2, ℝ)) • ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m))))
          ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m))))
        atTop (𝓝 (dist ((k : PSL(2, ℝ)) • w₀) w₀)) :=
      (((isometry_smul ℍ (k : PSL(2, ℝ))).continuous.continuousAt.tendsto.comp hw₀).dist hw₀)
    have hlim2 : Tendsto
        (fun m : ℕ ↦ dist ((k : PSL(2, ℝ)) • ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m))))
          ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m))))
        atTop (𝓝 0) := by
      refine (hdisp.comp (hφ_mono.comp hψ_mono).tendsto_atTop).congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [← hφ_eq (ψ m)]
      change dist (g • z (φ (ψ m))) (z (φ (ψ m))) =
        dist (((γ (φ (ψ m)) : PSL(2, ℝ)) * g * (γ (φ (ψ m)) : PSL(2, ℝ))⁻¹) •
          ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m))))
          ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m)))
      rw [mul_smul, mul_smul, inv_smul_smul, (isometry_smul ℍ (γ (φ (ψ m)) : PSL(2, ℝ))).dist_eq]
    exact dist_eq_zero.1 (tendsto_nhds_unique hlim1 hlim2)
  have hk1 : k = 1 := by
    obtain ⟨hcancel⟩ := ‹IsCancelSMul Γ ℍ›
    exact hcancel k 1 w₀ (by simpa [Subgroup.smul_def] using hkw₀)
  exact hpar_k.ne_one (by rw [hk1]; rfl)

/-- Every non-identity element of a discrete, cocompact, freely acting Fuchsian group is
hyperbolic. -/
theorem isHyperbolic_of_cocompact_free (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {γ : Γ} (hγ : γ ≠ 1) : IsHyperbolic (γ : PSL(2, ℝ)) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
  rcases lt_trichotomy |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · exfalso
    have hell : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hlt
    set w : ℍ := UpperHalfPlane.fixedPt _ hell
    have hAw : (γ : PSL(2, ℝ)) • w = w := by
      rw [← hA, UpperHalfPlane.pslMk_smul]
      exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hell).2 rfl
    obtain ⟨hcancel⟩ := ‹IsCancelSMul Γ ℍ›
    exact hγ (hcancel γ 1 w (by simpa [Subgroup.smul_def] using hAw))
  · exfalso
    have hne1 : (A : PSL(2, ℝ)) ≠ 1 := by rw [hA]; exact fun h ↦ hγ (Subtype.ext h)
    have hsq : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
      nlinarith [sq_abs (A : Matrix (Fin 2) (Fin 2) ℝ).trace, heq]
    have hpar : IsParabolic (A : PSL(2, ℝ)) :=
      (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
        hsq).resolve_left hne1
    exact not_isParabolic_of_cocompact_free Γ (hA ▸ γ.property) hpar
  · rw [← hA]
    exact isHyperbolic_of_two_lt_abs_trace hgt

/-- Every non-identity element of `hyperbolicSurfaceGroup hg` is hyperbolic. -/
theorem isHyperbolic_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g)
    {γ : hyperbolicSurfaceGroup hg} (hγ : γ ≠ 1) : IsHyperbolic (γ : PSL(2, ℝ)) :=
  isHyperbolic_of_cocompact_free (hyperbolicSurfaceGroup hg) hγ

/-- Canonical oriented geodesic axis representative of a hyperbolic element `g ∈ PSL(2, ℝ)`:
`geodesicLine (hyperbolicAxis hg)` runs from `repellingFixedPoint hg` to
`attractingFixedPoint hg`, and `g` acts along it by positive translation `translationLength hg`. -/
def hyperbolicAxis {g : PSL(2, ℝ)} (hg : IsHyperbolic g) : PSL(2, ℝ) :=
  ((isHyperbolic_def g).1 hg).choose

/-- Positive translation length of a hyperbolic element `g ∈ PSL(2, ℝ)`. -/
def translationLength {g : PSL(2, ℝ)} (hg : IsHyperbolic g) : ℝ :=
  ((isHyperbolic_def g).1 hg).choose_spec.choose

/-- Definitional unfolding of `hyperbolicAxis`. -/
theorem hyperbolicAxis_def {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    hyperbolicAxis hg = ((isHyperbolic_def g).1 hg).choose := by rfl

/-- Definitional unfolding of `translationLength`. -/
theorem translationLength_def {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    translationLength hg = ((isHyperbolic_def g).1 hg).choose_spec.choose := by rfl

/-- The translation length of every hyperbolic element is strictly positive. -/
theorem translationLength_pos {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    0 < translationLength hg :=
  ((isHyperbolic_def g).1 hg).choose_spec.choose_spec.1

/-- Canonical conjugation formula `g = axis * dilation ℓ * axis⁻¹`. -/
theorem eq_conj_dilation_translationLength {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    g = hyperbolicAxis hg * ((dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (hyperbolicAxis hg)⁻¹ :=
  ((isHyperbolic_def g).1 hg).choose_spec.choose_spec.2

/-- The backward endpoint of `hyperbolicAxis hg` is `repellingFixedPoint hg`. -/
@[simp]
theorem hyperbolicAxis_smul_zero {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    hyperbolicAxis hg • ((0 : ℝ) : OnePoint ℝ) = repellingFixedPoint hg :=
  (repellingFixedPoint_eq_of_conj_dilation (translationLength_pos hg)
    (eq_conj_dilation_translationLength hg) hg).symm

/-- The forward endpoint of `hyperbolicAxis hg` is `attractingFixedPoint hg`. -/
@[simp]
theorem hyperbolicAxis_smul_infty {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    hyperbolicAxis hg • (∞ : OnePoint ℝ) = attractingFixedPoint hg :=
  (attractingFixedPoint_eq_of_conj_dilation (translationLength_pos hg)
    (eq_conj_dilation_translationLength hg) hg).symm

/-- Action of `g` along its geodesic axis: `g • geodesicLine (axis hg) t = geodesicLine (axis hg)
(t + ℓ)`. -/
theorem smul_geodesicLine_hyperbolicAxis {g : PSL(2, ℝ)} (hg : IsHyperbolic g) (t : ℝ) :
    g • geodesicLine (hyperbolicAxis hg) t =
      geodesicLine (hyperbolicAxis hg) (t + translationLength hg) := by
  have hconj := eq_conj_dilation_translationLength hg
  set a := hyperbolicAxis hg
  set ℓ := translationLength hg
  calc
    g • geodesicLine a t = (a * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * a⁻¹) • geodesicLine a t :=
      by rw [hconj]
    _ = geodesicLine a (t + ℓ) := by
      rw [mul_smul, mul_smul, smul_geodesicLine, inv_mul_cancel, smul_geodesicLine, mul_one,
        smul_geodesicLine, geodesicLine_mul_dilation, add_comm]

/-- The axis of a hyperbolic element `g` is setwise `g`-invariant. -/
theorem smul_range_geodesicLine_hyperbolicAxis {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    g • Set.range (geodesicLine (hyperbolicAxis hg)) =
      Set.range (geodesicLine (hyperbolicAxis hg)) := by
  ext z
  simp only [Set.mem_smul_set, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + translationLength hg, (smul_geodesicLine_hyperbolicAxis hg t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨geodesicLine (hyperbolicAxis hg) (t - translationLength hg), ⟨_, rfl⟩, ?_⟩
    rw [smul_geodesicLine_hyperbolicAxis hg, sub_add_cancel]

/-- Every point on `hyperbolicAxis hg` is displaced by exactly `translationLength hg`. -/
theorem dist_smul_eq_translationLength_of_mem_axis {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {z : ℍ}
    (hz : z ∈ Set.range (geodesicLine (hyperbolicAxis hg))) :
    dist (g • z) z = translationLength hg := by
  obtain ⟨t, rfl⟩ := hz
  rw [smul_geodesicLine_hyperbolicAxis hg t, dist_geodesicLine, add_sub_cancel_left,
    abs_of_pos (translationLength_pos hg)]

/-- Every point `z ∈ ℍ` is displaced by at least `translationLength hg`. -/
theorem translationLength_le_dist_smul {g : PSL(2, ℝ)} (hg : IsHyperbolic g) (z : ℍ) :
    translationLength hg ≤ dist (g • z) z := by
  conv_rhs => rw [eq_conj_dilation_translationLength hg]
  simpa only [abs_of_pos (translationLength_pos hg)] using
    Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul (hyperbolicAxis hg)
      (translationLength hg) z

/-- The unique fixed points of a positive dilation in `OnePoint ℝ` are `0` and `∞`. -/
private theorem smul_dilation_eq_self_iff {s : ℝ} (hs : s ≠ 0) (ξ : OnePoint ℝ) :
    ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • ξ = ξ ↔
      ξ = ((0 : ℝ) : OnePoint ℝ) ∨ ξ = ∞ := by
  induction ξ using OnePoint.rec with
  | infty => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ dilation_smul_infty s⟩
  | coe x =>
    rw [dilation_smul_coe, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe]
    simp only [OnePoint.coe_ne_infty, or_false]
    constructor
    · intro h
      have h1 : (Real.exp s - 1) * x = 0 := by linarith
      rcases mul_eq_zero.1 h1 with hsub | hx
      · exact False.elim (hs ((Real.exp_eq_one_iff s).1 (sub_eq_zero.1 hsub)))
      · exact hx
    · intro hx; subst hx; ring

/-- The ideal fixed points of a hyperbolic element `g` are precisely `repellingFixedPoint hg` and
`attractingFixedPoint hg`. -/
theorem smul_eq_self_iff_of_isHyperbolic {g : PSL(2, ℝ)} (hg : IsHyperbolic g) (ξ : OnePoint ℝ) :
    g • ξ = ξ ↔ ξ = repellingFixedPoint hg ∨ ξ = attractingFixedPoint hg := by
  have hconj := eq_conj_dilation_translationLength hg
  set σ := hyperbolicAxis hg
  set ℓ := translationLength hg
  have h1 : g • ξ = ξ ↔ ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • (σ⁻¹ • ξ) = σ⁻¹ • ξ := by
    rw [hconj, mul_smul, mul_smul]
    exact ⟨fun h ↦ by simpa [smul_smul] using congrArg (σ⁻¹ • ·) h,
      fun h ↦ by simpa [smul_smul] using congrArg (σ • ·) h⟩
  rw [h1, smul_dilation_eq_self_iff (translationLength_pos hg).ne',
    inv_smul_eq_iff, inv_smul_eq_iff]
  simp [σ]

/-- Conjugation equivariance of `attractingFixedPoint`. -/
theorem attractingFixedPoint_conj (h : PSL(2, ℝ)) {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    attractingFixedPoint (isHyperbolic_conj h hg) = h • attractingFixedPoint hg := by
  have hconj : h * g * h⁻¹ = (h * hyperbolicAxis hg) *
      ((dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) * (h * hyperbolicAxis hg)⁻¹ := by
    have hc := eq_conj_dilation_translationLength hg
    set a := hyperbolicAxis hg
    set ℓ := translationLength hg
    rw [hc]; group
  rw [attractingFixedPoint_eq_of_conj_dilation (translationLength_pos hg) hconj, mul_smul,
    hyperbolicAxis_smul_infty]

/-- Conjugation equivariance of `repellingFixedPoint`. -/
theorem repellingFixedPoint_conj (h : PSL(2, ℝ)) {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    repellingFixedPoint (isHyperbolic_conj h hg) = h • repellingFixedPoint hg := by
  have hconj : h * g * h⁻¹ = (h * hyperbolicAxis hg) *
      ((dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) * (h * hyperbolicAxis hg)⁻¹ := by
    have hc := eq_conj_dilation_translationLength hg
    set a := hyperbolicAxis hg
    set ℓ := translationLength hg
    rw [hc]; group
  rw [repellingFixedPoint_eq_of_conj_dilation (translationLength_pos hg) hconj, mul_smul,
    hyperbolicAxis_smul_zero]

/-- Conjugation preserves the geodesic axis setwise. -/
theorem range_geodesicLine_hyperbolicAxis_conj (h : PSL(2, ℝ)) {g : PSL(2, ℝ)}
    (hg : IsHyperbolic g) :
    Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_conj h hg))) =
      h • Set.range (geodesicLine (hyperbolicAxis hg)) := by
  have ha : hyperbolicAxis (isHyperbolic_conj h hg) • (∞ : OnePoint ℝ) =
      (h * hyperbolicAxis hg) • (∞ : OnePoint ℝ) := by
    rw [hyperbolicAxis_smul_infty, attractingFixedPoint_conj, mul_smul, hyperbolicAxis_smul_infty]
  have hr : hyperbolicAxis (isHyperbolic_conj h hg) • ((0 : ℝ) : OnePoint ℝ) =
      (h * hyperbolicAxis hg) • ((0 : ℝ) : OnePoint ℝ) := by
    rw [hyperbolicAxis_smul_zero, repellingFixedPoint_conj, mul_smul, hyperbolicAxis_smul_zero]
  have hfix0 : ((h * hyperbolicAxis hg)⁻¹ * hyperbolicAxis (isHyperbolic_conj h hg)) •
      ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, hr, inv_smul_smul]
  have hfixi : ((h * hyperbolicAxis hg)⁻¹ * hyperbolicAxis (isHyperbolic_conj h hg)) •
      (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, ha, inv_smul_smul]
  obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty hfix0 hfixi
  have heq : hyperbolicAxis (isHyperbolic_conj h hg) =
      (h * hyperbolicAxis hg) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← hs, mul_inv_cancel_left]
  rw [heq]
  ext z
  simp only [Set.mem_range, Set.mem_smul_set]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨geodesicLine (hyperbolicAxis hg) (s + t), ⟨s + t, rfl⟩, ?_⟩
    rw [geodesicLine_mul_dilation, ← smul_geodesicLine]
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t - s, ?_⟩
    rw [geodesicLine_mul_dilation, add_sub_cancel, ← smul_geodesicLine]

/-- The axis of `g⁻¹` is the reverse of the axis of `g` (hence has the same range). -/
theorem range_geodesicLine_hyperbolicAxis_inv {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_inv_iff.2 hg))) =
      Set.range (geodesicLine (hyperbolicAxis hg)) := by
  have ha : hyperbolicAxis (isHyperbolic_inv_iff.2 hg) • (∞ : OnePoint ℝ) =
      (hyperbolicAxis hg * pslS) • (∞ : OnePoint ℝ) := by
    rw [hyperbolicAxis_smul_infty, attractingFixedPoint_inv, mul_smul, pslS_smul_infty,
      hyperbolicAxis_smul_zero]
  have hr : hyperbolicAxis (isHyperbolic_inv_iff.2 hg) • ((0 : ℝ) : OnePoint ℝ) =
      (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) := by
    rw [hyperbolicAxis_smul_zero, repellingFixedPoint_inv, mul_smul, pslS_smul_zero,
      hyperbolicAxis_smul_infty]
  have hfix0 : ((hyperbolicAxis hg * pslS)⁻¹ * hyperbolicAxis (isHyperbolic_inv_iff.2 hg)) •
      ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, hr, inv_smul_smul]
  have hfixi : ((hyperbolicAxis hg * pslS)⁻¹ * hyperbolicAxis (isHyperbolic_inv_iff.2 hg)) •
      (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, ha, inv_smul_smul]
  obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty hfix0 hfixi
  have heq : hyperbolicAxis (isHyperbolic_inv_iff.2 hg) =
      (hyperbolicAxis hg * pslS) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← hs, mul_inv_cancel_left]
  rw [heq, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]

/-- Uniqueness of the `g`-invariant geodesic axis: any geodesic line preserved by `g` has the
same range as `hyperbolicAxis hg`. -/
theorem range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq {g k : PSL(2, ℝ)}
    (hg : IsHyperbolic g) (hk : g • Set.range (geodesicLine k) = Set.range (geodesicLine k)) :
    Set.range (geodesicLine k) = Set.range (geodesicLine (hyperbolicAxis hg)) := by
  have hfix : ∀ t : ℝ, g • geodesicLine k t ∈ Set.range (geodesicLine k) := fun t ↦
    hk ▸ ⟨geodesicLine k t, ⟨t, rfl⟩, rfl⟩
  -- `g` preserves the ideal endpoints `{k • 0, k • ∞}` by continuity along `geodesicLine k`.
  have hpair : ({g • (k • ((0 : ℝ) : OnePoint ℝ)), g • (k • ∞)} : Set (OnePoint ℝ)) =
      {k • ((0 : ℝ) : OnePoint ℝ), k • ∞} := by
    have hgk : Set.range (geodesicLine (g * k)) = Set.range (geodesicLine k) := by
      ext z
      simp only [Set.mem_range]
      constructor
      · rintro ⟨t, rfl⟩; rw [← smul_geodesicLine]; exact hfix t
      · intro hz
        have hz' : z ∈ Set.range (geodesicLine k) := hz
        rw [← hk] at hz'
        obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hz'
        exact ⟨t, (smul_geodesicLine g k t).symm⟩
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hgk.symm with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · have h0 : g • (k • ((0 : ℝ) : OnePoint ℝ)) = k • ((0 : ℝ) : OnePoint ℝ) := by
        rw [← mul_smul, hs, mul_smul, dilation_smul_zero]
      have hi : g • (k • (∞ : OnePoint ℝ)) = k • (∞ : OnePoint ℝ) := by
        rw [← mul_smul, hs, mul_smul, dilation_smul_infty]
      rw [h0, hi]
    · have h0 : g • (k • ((0 : ℝ) : OnePoint ℝ)) = k • (∞ : OnePoint ℝ) := by
        rw [← mul_smul, hs, mul_smul, mul_smul, dilation_smul_zero, pslS_smul_zero]
      have hi : g • (k • (∞ : OnePoint ℝ)) = k • ((0 : ℝ) : OnePoint ℝ) := by
        rw [← mul_smul, hs, mul_smul, mul_smul, dilation_smul_infty, pslS_smul_infty]
      rw [h0, hi, Set.pair_comm]
  have hgk0 : g • (k • ((0 : ℝ) : OnePoint ℝ)) = k • ((0 : ℝ) : OnePoint ℝ) := by
    by_contra hne
    have hswap0 : g • (k • ((0 : ℝ) : OnePoint ℝ)) = k • ∞ := by
      have hm : g • (k • ((0 : ℝ) : OnePoint ℝ)) ∈
          ({k • ((0 : ℝ) : OnePoint ℝ), k • ∞} : Set (OnePoint ℝ)) := by
        rw [← hpair]; exact mem_insert _ _
      exact (mem_insert_iff.1 hm).resolve_left hne
    have hswapi : g • (k • (∞ : OnePoint ℝ)) = k • ((0 : ℝ) : OnePoint ℝ) := by
      have hm : g • (k • (∞ : OnePoint ℝ)) ∈
          ({k • ((0 : ℝ) : OnePoint ℝ), k • ∞} : Set (OnePoint ℝ)) := by
        rw [← hpair]; exact mem_insert_of_mem _ rfl
      rcases mem_insert_iff.1 hm with h0 | hi
      · exact h0
      · exfalso
        have hinj := MulAction.injective g (hswap0.trans hi.symm)
        exact OnePoint.coe_ne_infty (0 : ℝ) (MulAction.injective k hinj)
    -- Swapping two boundary points implies `g ^ 2 = 1`, contradicting `IsHyperbolic g`.
    have hg2 : g ^ 2 = 1 := by
      have h0' : (k⁻¹ * g * k) • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
        rw [mul_smul, mul_smul, hswap0, inv_smul_smul]
      have hi' : (k⁻¹ * g * k) • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
        rw [mul_smul, mul_smul, hswapi, inv_smul_smul]
      have hfix0 : (pslS * (k⁻¹ * g * k)) • ((0 : ℝ) : OnePoint ℝ) =
          ((0 : ℝ) : OnePoint ℝ) := by
        rw [mul_smul, h0', pslS_smul_infty]
      have hfixi : (pslS * (k⁻¹ * g * k)) • (∞ : OnePoint ℝ) = ∞ := by
        rw [mul_smul, hi', pslS_smul_zero]
      obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty hfix0 hfixi
      have hkgk : k⁻¹ * g * k = pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← hs, ← mul_assoc, pslS_mul_self, one_mul]
      have hsq : (k⁻¹ * g * k) ^ 2 = 1 := by
        rw [hkgk, sq]
        have hdi : (((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ))) =
            (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ := by
          rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
        calc
          pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) *
              (pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))) =
              (pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * pslS) *
              ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by group
          _ = ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by rw [pslS_mul_dilation_mul_pslS]
          _ = 1 := by rw [hdi, inv_mul_cancel]
      rw [show (k⁻¹ * g * k) ^ 2 = k⁻¹ * (g ^ 2) * k by simp [sq, mul_assoc]] at hsq
      have := congrArg (fun x ↦ k * x * k⁻¹) hsq
      simpa [mul_assoc] using this
    exact not_isOfFinOrder_of_isHyperbolic hg
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, hg2⟩)
  have hgki : g • (k • (∞ : OnePoint ℝ)) = k • (∞ : OnePoint ℝ) := by
    have hm : g • (k • (∞ : OnePoint ℝ)) ∈
        ({k • ((0 : ℝ) : OnePoint ℝ), k • ∞} : Set (OnePoint ℝ)) := by
      rw [← hpair]; exact mem_insert_of_mem _ rfl
    rcases mem_insert_iff.1 hm with h0 | hi
    · exfalso
      exact OnePoint.coe_ne_infty (0 : ℝ)
        (MulAction.injective k (MulAction.injective g (hgk0.trans h0.symm)))
    · exact hi
  have h0in := (smul_eq_self_iff_of_isHyperbolic hg _).1 hgk0
  have hiin := (smul_eq_self_iff_of_isHyperbolic hg _).1 hgki
  have hkne : k • ((0 : ℝ) : OnePoint ℝ) ≠ k • ∞ := fun h ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective k h)
  rcases h0in with h0r | h0a <;> rcases hiin with hir | hia
  · exact absurd (h0r.trans hir.symm) hkne
  · have hfix0 : ((hyperbolicAxis hg)⁻¹ * k) • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
      rw [mul_smul, h0r, ← hyperbolicAxis_smul_zero hg, inv_smul_smul]
    have hfixi : ((hyperbolicAxis hg)⁻¹ * k) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, hia, ← hyperbolicAxis_smul_infty hg, inv_smul_smul]
    obtain ⟨s, hs⟩ :=
      exists_eq_dilation_of_smul_zero_of_smul_infty hfix0 hfixi
    have hk_eq : k = hyperbolicAxis hg * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← hs, mul_inv_cancel_left]
    rw [hk_eq, range_geodesicLine_mul_dilation]
  · have hfix0 : ((hyperbolicAxis hg * pslS)⁻¹ * k) • ((0 : ℝ) : OnePoint ℝ) =
        ((0 : ℝ) : OnePoint ℝ) := by
      rw [mul_smul, h0a, inv_smul_eq_iff, mul_smul, pslS_smul_zero, hyperbolicAxis_smul_infty]
    have hfixi : ((hyperbolicAxis hg * pslS)⁻¹ * k) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, hir, inv_smul_eq_iff, mul_smul, pslS_smul_infty, hyperbolicAxis_smul_zero]
    obtain ⟨s, hs⟩ :=
      exists_eq_dilation_of_smul_zero_of_smul_infty hfix0 hfixi
    have hk_eq : k = (hyperbolicAxis hg * pslS) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← hs, mul_inv_cancel_left]
    rw [hk_eq, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
  · exact absurd (h0a.trans hia.symm) hkne

/-- The commutator of two elements of `PSL(2, ℝ)` fixing `∞` is a horizontal translation
`upperRightHom c`. -/
private theorem exists_commutator_eq_upperRightHom_of_smul_infty {g h : PSL(2, ℝ)}
    (hg : g • (∞ : OnePoint ℝ) = ∞) (hh : h • (∞ : OnePoint ℝ) = ∞) :
    ∃ c : ℝ, g * h * g⁻¹ * h⁻¹ = upperRightHom c := by
  obtain ⟨a₁, ha₁, b₁, hgf⟩ := exists_coe_smul_eq_mul_add_of_smul_infty hg
  obtain ⟨a₂, ha₂, b₂, hhf⟩ := exists_coe_smul_eq_mul_add_of_smul_infty hh
  have hginv (z : ℍ) : ((g⁻¹ • z : ℍ) : ℂ) = (a₁ : ℂ)⁻¹ * (z : ℂ) - (a₁ : ℂ)⁻¹ * b₁ := by
    have h1 := hgf (g⁻¹ • z)
    rw [smul_inv_smul] at h1
    have ha1c : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha₁.ne'
    calc
      ((g⁻¹ • z : ℍ) : ℂ) = (a₁ : ℂ)⁻¹ * ((a₁ : ℂ) * ((g⁻¹ • z : ℍ) : ℂ) + b₁ - b₁) := by
        field_simp; ring
      _ = (a₁ : ℂ)⁻¹ * (z : ℂ) - (a₁ : ℂ)⁻¹ * b₁ := by rw [← h1]; ring
  have hhinv (z : ℍ) : ((h⁻¹ • z : ℍ) : ℂ) = (a₂ : ℂ)⁻¹ * (z : ℂ) - (a₂ : ℂ)⁻¹ * b₂ := by
    have h1 := hhf (h⁻¹ • z)
    rw [smul_inv_smul] at h1
    have ha2c : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha₂.ne'
    calc
      ((h⁻¹ • z : ℍ) : ℂ) = (a₂ : ℂ)⁻¹ * ((a₂ : ℂ) * ((h⁻¹ • z : ℍ) : ℂ) + b₂ - b₂) := by
        field_simp; ring
      _ = (a₂ : ℂ)⁻¹ * (z : ℂ) - (a₂ : ℂ)⁻¹ * b₂ := by rw [← h1]; ring
  set c : ℝ := b₁ * (1 - a₂) + b₂ * (a₁ - 1)
  refine ⟨c, ?_⟩
  have hsmul (z : ℍ) : (g * h * g⁻¹ * h⁻¹) • z = upperRightHom c • z := by
    apply UpperHalfPlane.coe_injective
    rw [mul_smul, mul_smul, mul_smul, hgf, hhf, hginv, hhinv, upperRightHom_smul,
      UpperHalfPlane.coe_vadd]
    have ha1c : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha₁.ne'
    have ha2c : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha₂.ne'
    dsimp [c]; push_cast; field_simp; ring
  have h1 : ((upperRightHom c)⁻¹ * (g * h * g⁻¹ * h⁻¹)) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, hsmul, inv_smul_smul]
  have h2 : ((upperRightHom c)⁻¹ * (g * h * g⁻¹ * h⁻¹)) •
      (UpperHalfPlane.mk (2 * Complex.I) (by simp)) =
      UpperHalfPlane.mk (2 * Complex.I) (by simp) := by
    rw [mul_smul, hsmul, inv_smul_smul]
  have hne : UpperHalfPlane.I ≠ UpperHalfPlane.mk (2 * Complex.I) (by simp) := by
    intro h; have := congrArg UpperHalfPlane.im h; simp at this
  exact (eq_of_inv_mul_eq_one
    (Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
      h1 h2 hne.symm)).symm

/-- **Discrete fixed-point sharing**: in a discrete, cocompact, freely acting Fuchsian group `Γ`,
if two nontrivial elements `γ, δ : Γ` share at least one boundary fixed point in `OnePoint ℝ`,
then they commute, have the exact same pair of ideal fixed points, and admit a common nontrivial
integer power `γ ^ m = δ ^ n` (`m ≠ 0 ∨ n ≠ 0`). -/
theorem commute_and_eq_fixedPoints_of_shared_fixedPoint (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {γ δ : Γ} (hγ : γ ≠ 1) (hδ : δ ≠ 1) {ξ : OnePoint ℝ}
    (hγξ : (γ : PSL(2, ℝ)) • ξ = ξ) (hδξ : (δ : PSL(2, ℝ)) • ξ = ξ) :
    γ * δ = δ * γ ∧
    ({repellingFixedPoint (isHyperbolic_of_cocompact_free Γ hγ),
      attractingFixedPoint (isHyperbolic_of_cocompact_free Γ hγ)} : Set (OnePoint ℝ)) =
    {repellingFixedPoint (isHyperbolic_of_cocompact_free Γ hδ),
      attractingFixedPoint (isHyperbolic_of_cocompact_free Γ hδ)} ∧
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ γ ^ m = δ ^ n := by
  have hγhyp := isHyperbolic_of_cocompact_free Γ hγ
  have hδhyp := isHyperbolic_of_cocompact_free Γ hδ
  -- Choose `σ` moving `∞` to `ξ` so that `σ⁻¹ * γ * σ` and `σ⁻¹ * δ * σ` both fix `∞`.
  have hσ_ex : ∃ σ : PSL(2, ℝ), σ • (∞ : OnePoint ℝ) = ξ ∧
      ∃ s : ℝ, s ≠ 0 ∧ σ⁻¹ * (γ : PSL(2, ℝ)) * σ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rcases (smul_eq_self_iff_of_isHyperbolic hγhyp ξ).1 hγξ with rfl | rfl
    · refine ⟨hyperbolicAxis hγhyp * pslS, ?_, -translationLength hγhyp,
        neg_ne_zero.2 (translationLength_pos hγhyp).ne', ?_⟩
      · rw [mul_smul, pslS_smul_infty, hyperbolicAxis_smul_zero]
      · have hconj := eq_conj_dilation_translationLength hγhyp
        set a := hyperbolicAxis hγhyp
        set ℓ := translationLength hγhyp
        calc
          (a * pslS)⁻¹ * (γ : PSL(2, ℝ)) * (a * pslS) =
              (a * pslS)⁻¹ * (a * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * a⁻¹) * (a * pslS) := by
            rw [hconj]
          _ = pslS * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * pslS := by
            have hp : pslS⁻¹ = pslS := inv_eq_of_mul_eq_one_right pslS_mul_self
            rw [mul_inv_rev, hp]; group
          _ = ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := pslS_mul_dilation_mul_pslS ℓ
    · refine ⟨hyperbolicAxis hγhyp, hyperbolicAxis_smul_infty hγhyp, translationLength hγhyp,
        (translationLength_pos hγhyp).ne', ?_⟩
      have hconj := eq_conj_dilation_translationLength hγhyp
      set a := hyperbolicAxis hγhyp
      set ℓ := translationLength hγhyp
      calc
        a⁻¹ * (γ : PSL(2, ℝ)) * a =
            a⁻¹ * (a * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * a⁻¹) * a := by rw [hconj]
        _ = ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by group
  obtain ⟨σ, hσξ, s, hs, hγconj⟩ := hσ_ex
  have hgi : (σ⁻¹ * (γ : PSL(2, ℝ)) * σ) • (∞ : OnePoint ℝ) = ∞ := by
    rw [hγconj, dilation_smul_infty]
  have hhi : (σ⁻¹ * (δ : PSL(2, ℝ)) * σ) • (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, mul_smul, hσξ, hδξ, ← hσξ, inv_smul_smul]
  obtain ⟨c, hc⟩ := exists_commutator_eq_upperRightHom_of_smul_infty hgi hhi
  have hcomm_eq : ((γ * δ * γ⁻¹ * δ⁻¹ : Γ) : PSL(2, ℝ)) = σ * upperRightHom c * σ⁻¹ := by
    have h1 : σ⁻¹ * ((γ * δ * γ⁻¹ * δ⁻¹ : Γ) : PSL(2, ℝ)) * σ = upperRightHom c := by
      rw [← hc]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    calc
      ((γ * δ * γ⁻¹ * δ⁻¹ : Γ) : PSL(2, ℝ)) =
          σ * (σ⁻¹ * ((γ * δ * γ⁻¹ * δ⁻¹ : Γ) : PSL(2, ℝ)) * σ) * σ⁻¹ := by group
      _ = σ * upperRightHom c * σ⁻¹ := by rw [h1]
  have hc0 : c = 0 := by
    by_contra hne
    have hpar : IsParabolic ((γ * δ * γ⁻¹ * δ⁻¹ : Γ) : PSL(2, ℝ)) :=
      Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.2
        ⟨σ, c, hne, hcomm_eq⟩
    exact not_isParabolic_of_cocompact_free Γ (γ * δ * γ⁻¹ * δ⁻¹).property hpar
  have hcomm : γ * δ = δ * γ := by
    have h1 : ((γ * δ * γ⁻¹ * δ⁻¹ : Γ) : PSL(2, ℝ)) = 1 := by
      rw [hcomm_eq, hc0, AddChar.map_zero_eq_one, mul_one, mul_inv_cancel]
    have h2 : γ * δ * γ⁻¹ * δ⁻¹ = 1 := Subtype.ext h1
    calc
      γ * δ = (γ * δ * γ⁻¹ * δ⁻¹) * (δ * γ) := by group
      _ = δ * γ := by rw [h2, one_mul]
  -- Since `γ` and `δ` commute and share `ξ`, they fix the same two boundary points.
  have hδ_fix_both : (δ : PSL(2, ℝ)) • repellingFixedPoint hγhyp = repellingFixedPoint hγhyp ∧
      (δ : PSL(2, ℝ)) • attractingFixedPoint hγhyp = attractingFixedPoint hγhyp := by
    have hperm (η : OnePoint ℝ) (hη : (γ : PSL(2, ℝ)) • η = η) :
        (δ : PSL(2, ℝ)) • η = repellingFixedPoint hγhyp ∨
          (δ : PSL(2, ℝ)) • η = attractingFixedPoint hγhyp := by
      rw [← smul_eq_self_iff_of_isHyperbolic hγhyp]
      rw [← mul_smul, ← Subgroup.coe_mul, hcomm, Subgroup.coe_mul, mul_smul, hη]
    have hne := attractingFixedPoint_ne_repellingFixedPoint hγhyp
    rcases (smul_eq_self_iff_of_isHyperbolic hγhyp ξ).1 hγξ with rfl | rfl
    · refine ⟨hδξ, (hperm _ (smul_attractingFixedPoint hγhyp)).resolve_left fun h ↦ ?_⟩
      exact hne (MulAction.injective (δ : PSL(2, ℝ)) (h.trans hδξ.symm))
    · refine ⟨(hperm _ (smul_repellingFixedPoint hγhyp)).resolve_right fun h ↦ ?_, hδξ⟩
      exact hne.symm (MulAction.injective (δ : PSL(2, ℝ)) (h.trans hδξ.symm))
  have hpair_eq :
      ({repellingFixedPoint hγhyp, attractingFixedPoint hγhyp} : Set (OnePoint ℝ)) =
      {repellingFixedPoint hδhyp, attractingFixedPoint hδhyp} := by
    have hr := (smul_eq_self_iff_of_isHyperbolic hδhyp _).1 hδ_fix_both.1
    have ha := (smul_eq_self_iff_of_isHyperbolic hδhyp _).1 hδ_fix_both.2
    have hne := attractingFixedPoint_ne_repellingFixedPoint hγhyp
    rcases hr with hr1 | hr2 <;> rcases ha with ha1 | ha2
    · exact absurd (ha1.trans hr1.symm) hne
    · rw [hr1, ha2]
    · rw [hr2, ha1, Set.pair_comm]
    · exact absurd (ha2.trans hr2.symm) hne
  -- Both `σ⁻¹ * γ * σ` and `σ⁻¹ * δ * σ` fix `0` and `∞`, hence are dilations; pigeonhole gives
  -- a common nontrivial integer power.
  have hδ0 : (σ⁻¹ * (δ : PSL(2, ℝ)) * σ) • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    have h0in : σ • ((0 : ℝ) : OnePoint ℝ) = repellingFixedPoint hγhyp ∨
        σ • ((0 : ℝ) : OnePoint ℝ) = attractingFixedPoint hγhyp := by
      rw [← smul_eq_self_iff_of_isHyperbolic hγhyp]
      have h1 : (γ : PSL(2, ℝ)) = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
        rw [← hγconj]; group
      rw [h1, mul_smul, mul_smul, inv_smul_smul, dilation_smul_zero]
    rw [mul_smul, mul_smul]
    rcases h0in with h0 | h0
    · rw [h0, hδ_fix_both.1, ← h0, inv_smul_smul]
    · rw [h0, hδ_fix_both.2, ← h0, inv_smul_smul]
  obtain ⟨t, hδconj⟩ :=
    exists_eq_dilation_of_smul_zero_of_smul_infty hδ0 hhi
  have hpow_dil (u : PSL(2, ℝ)) (r : ℝ) (hu : σ⁻¹ * u * σ = ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)))
      (k : ℤ) : σ⁻¹ * (u ^ k) * σ = ((dilation ((k : ℝ) * r) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hhom : ∀ n : ℕ, σ⁻¹ * (u ^ n) * σ = ((dilation ((n : ℝ) * r) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      intro n
      induction n with
      | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
      | succ n ih =>
        rw [pow_succ, show σ⁻¹ * (u ^ n * u) * σ = (σ⁻¹ * u ^ n * σ) * (σ⁻¹ * u * σ) by group,
          ih, hu, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
        congr 2; push_cast; ring
    cases k with
    | ofNat n => simpa using hhom n
    | negSucc n =>
      have hinv : σ⁻¹ * (u ^ (n + 1))⁻¹ * σ = (σ⁻¹ * u ^ (n + 1) * σ)⁻¹ := by group
      rw [Int.negSucc_eq, zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, hinv, hhom (n + 1), ← QuotientGroup.mk_inv,
        Matrix.SpecialLinearGroup.dilation_inv]
      congr 2; push_cast; ring
  let mFun : ℕ → ℤ := fun k ↦ ⌊(k : ℝ) * (t / s)⌋
  let elem : ℕ → Γ := fun k ↦ δ ^ (k : ℤ) * γ ^ (-(mFun k))
  have hbd : ∀ k : ℕ, dist ((elem k : PSL(2, ℝ)) • (σ • UpperHalfPlane.I)) (σ • UpperHalfPlane.I) ≤
      |s| := by
    intro k
    have hconj : σ⁻¹ * (elem k : PSL(2, ℝ)) * σ =
        ((dilation ((k : ℝ) * t - (mFun k : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      dsimp only [elem]
      rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow,
        show σ⁻¹ * ((δ : PSL(2, ℝ)) ^ (k : ℤ) * (γ : PSL(2, ℝ)) ^ (-mFun k)) * σ =
          (σ⁻¹ * (δ : PSL(2, ℝ)) ^ (k : ℤ) * σ) * (σ⁻¹ * (γ : PSL(2, ℝ)) ^ (-mFun k) * σ) by
            group,
        hpow_dil _ t hδconj, hpow_dil _ s hγconj, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; push_cast; ring
    have helem : (elem k : PSL(2, ℝ)) = σ *
        ((dilation ((k : ℝ) * t - (mFun k : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
      rw [← hconj]; group
    rw [helem, Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I]
    have hfl1 : (mFun k : ℝ) ≤ (k : ℝ) * (t / s) := Int.floor_le _
    have hfl2 : (k : ℝ) * (t / s) - 1 < (mFun k : ℝ) := Int.sub_one_lt_floor _
    have heq_s : (k : ℝ) * t - (mFun k : ℝ) * s = ((k : ℝ) * (t / s) - (mFun k : ℝ)) * s := by
      field_simp
    rw [heq_s, abs_mul]
    have hfrac : |(k : ℝ) * (t / s) - (mFun k : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg s]
  have hfin_set :
      ({g : Γ | dist ((g : PSL(2, ℝ)) • (σ • UpperHalfPlane.I)) (σ • UpperHalfPlane.I) ≤ |s|} :
        Set Γ).Finite := by
    have hsub : {g : Γ | dist ((g : PSL(2, ℝ)) • (σ • UpperHalfPlane.I))
        (σ • UpperHalfPlane.I) ≤ |s|} ⊆
        {g : Γ | ((g : Γ) • closedBall (σ • UpperHalfPlane.I) |s| ∩
          closedBall (σ • UpperHalfPlane.I) |s|).Nonempty} := by
      intro g hg
      exact ⟨(g : PSL(2, ℝ)) • (σ • UpperHalfPlane.I),
        ⟨σ • UpperHalfPlane.I, mem_closedBall_self (abs_nonneg s), rfl⟩,
        mem_closedBall.2 hg⟩
    exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_closedBall (σ • UpperHalfPlane.I) |s|)
      (isCompact_closedBall (σ • UpperHalfPlane.I) |s|)).subset hsub
  have : Finite {g : Γ | dist ((g : PSL(2, ℝ)) • (σ • UpperHalfPlane.I))
      (σ • UpperHalfPlane.I) ≤ |s|} := hfin_set.to_subtype
  obtain ⟨k₁, k₂, hkne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (f := fun k : ℕ ↦ (⟨elem k, hbd k⟩ :
      {g : Γ | dist ((g : PSL(2, ℝ)) • (σ • UpperHalfPlane.I)) (σ • UpperHalfPlane.I) ≤ |s|}))
  have heq' : δ ^ (k₁ : ℤ) * γ ^ (-mFun k₁) = δ ^ (k₂ : ℤ) * γ ^ (-mFun k₂) :=
    congrArg Subtype.val heq
  have hpow_eq : γ ^ (mFun k₁ - mFun k₂) = δ ^ ((k₁ : ℤ) - (k₂ : ℤ)) := by
    have h1 := congrArg (fun x ↦ δ ^ (-(k₂ : ℤ)) * x * γ ^ (mFun k₁)) heq'
    have hL : δ ^ (-(k₂ : ℤ)) * (δ ^ (k₁ : ℤ) * γ ^ (-mFun k₁)) * γ ^ (mFun k₁) =
        δ ^ ((k₁ : ℤ) - (k₂ : ℤ)) := by
      calc
        δ ^ (-(k₂ : ℤ)) * (δ ^ (k₁ : ℤ) * γ ^ (-mFun k₁)) * γ ^ (mFun k₁) =
            (δ ^ (-(k₂ : ℤ)) * δ ^ (k₁ : ℤ)) * (γ ^ (-mFun k₁) * γ ^ (mFun k₁)) := by group
        _ = δ ^ (-(k₂ : ℤ) + (k₁ : ℤ)) * γ ^ (-mFun k₁ + mFun k₁) := by rw [← zpow_add, ← zpow_add]
        _ = δ ^ ((k₁ : ℤ) - (k₂ : ℤ)) := by rw [neg_add_cancel, zpow_zero, mul_one]; ring_nf
    have hR : δ ^ (-(k₂ : ℤ)) * (δ ^ (k₂ : ℤ) * γ ^ (-mFun k₂)) * γ ^ (mFun k₁) =
        γ ^ (mFun k₁ - mFun k₂) := by
      calc
        δ ^ (-(k₂ : ℤ)) * (δ ^ (k₂ : ℤ) * γ ^ (-mFun k₂)) * γ ^ (mFun k₁) =
            (δ ^ (-(k₂ : ℤ)) * δ ^ (k₂ : ℤ)) * (γ ^ (-mFun k₂) * γ ^ (mFun k₁)) := by group
        _ = δ ^ (-(k₂ : ℤ) + (k₂ : ℤ)) * γ ^ (-mFun k₂ + mFun k₁) := by rw [← zpow_add, ← zpow_add]
        _ = γ ^ (mFun k₁ - mFun k₂) := by rw [neg_add_cancel, zpow_zero, one_mul]; ring_nf
    exact hR.symm.trans (h1.symm.trans hL)
  refine ⟨hcomm, hpair_eq, mFun k₁ - mFun k₂, (k₁ : ℤ) - (k₂ : ℤ), Or.inr ?_, hpow_eq⟩
  intro hsub
  exact hkne (Int.ofNat.inj (sub_eq_zero.1 hsub))

/-- Contrapositive: non-commuting nontrivial elements of a discrete, cocompact, freely acting
Fuchsian group have disjoint ideal fixed-point pairs. -/
theorem disjoint_fixedPoints_of_not_commute (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {γ δ : Γ} (hγ : γ ≠ 1) (hδ : δ ≠ 1) (hnc : γ * δ ≠ δ * γ) :
    Disjoint
      ({repellingFixedPoint (isHyperbolic_of_cocompact_free Γ hγ),
        attractingFixedPoint (isHyperbolic_of_cocompact_free Γ hγ)} : Set (OnePoint ℝ))
      {repellingFixedPoint (isHyperbolic_of_cocompact_free Γ hδ),
        attractingFixedPoint (isHyperbolic_of_cocompact_free Γ hδ)} := by
  rw [Set.disjoint_left]
  intro ξ hξ1 hξ2
  have hγξ : (γ : PSL(2, ℝ)) • ξ = ξ :=
    (smul_eq_self_iff_of_isHyperbolic (isHyperbolic_of_cocompact_free Γ hγ) ξ).2 hξ1
  have hδξ : (δ : PSL(2, ℝ)) • ξ = ξ :=
    (smul_eq_self_iff_of_isHyperbolic (isHyperbolic_of_cocompact_free Γ hδ) ξ).2 hξ2
  exact hnc (commute_and_eq_fixedPoints_of_shared_fixedPoint Γ hγ hδ hγξ hδξ).1

/-- If `δ` does not commute with nontrivial `γ` in a discrete, cocompact, freely acting Fuchsian
group `Γ`, then `γ` and `δ * γ * δ⁻¹` have disjoint ideal fixed-point pairs. -/
theorem disjoint_fixedPoints_conj_of_not_commute (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {γ δ : Γ} (hγ : γ ≠ 1) (hnc : δ * γ ≠ γ * δ) :
    Disjoint
      ({repellingFixedPoint (isHyperbolic_of_cocompact_free Γ hγ),
        attractingFixedPoint (isHyperbolic_of_cocompact_free Γ hγ)} : Set (OnePoint ℝ))
      {repellingFixedPoint (isHyperbolic_of_cocompact_free Γ
          (show δ * γ * δ⁻¹ ≠ 1 from fun h ↦ hγ (by
            have := congrArg (fun x ↦ δ⁻¹ * x * δ) h; simpa [mul_assoc] using this))),
        attractingFixedPoint (isHyperbolic_of_cocompact_free Γ
          (show δ * γ * δ⁻¹ ≠ 1 from fun h ↦ hγ (by
            have := congrArg (fun x ↦ δ⁻¹ * x * δ) h; simpa [mul_assoc] using this)))} := by
  have hconj_ne : δ * γ * δ⁻¹ ≠ 1 := fun h ↦ hγ (by
    have := congrArg (fun x ↦ δ⁻¹ * x * δ) h; simpa [mul_assoc] using this)
  have hδ_ne : δ ≠ 1 := fun h ↦ hnc (by simp [h])
  refine disjoint_fixedPoints_of_not_commute Γ hγ hconj_ne fun hcomm ↦ hnc ?_
  -- If `γ` commutes with `δ * γ * δ⁻¹`, they share the same fixed-point pair, so `δ` permutes
  -- `{γ⁻, γ⁺}`; since `Γ` is torsion-free, `δ` fixes both points and hence commutes with `γ`.
  have hγhyp := isHyperbolic_of_cocompact_free Γ hγ
  have hchyp := isHyperbolic_of_cocompact_free Γ hconj_ne
  have hfix_c : (γ : PSL(2, ℝ)) • attractingFixedPoint hchyp = attractingFixedPoint hchyp := by
    have hc1 := smul_attractingFixedPoint hchyp
    have h2 : ((γ * (δ * γ * δ⁻¹) : Γ) : PSL(2, ℝ)) • attractingFixedPoint hchyp =
        ((δ * γ * δ⁻¹ : Γ) : PSL(2, ℝ)) • ((γ : PSL(2, ℝ)) • attractingFixedPoint hchyp) := by
      rw [hcomm, Subgroup.coe_mul, mul_smul]
    rw [Subgroup.coe_mul, mul_smul, hc1] at h2
    -- `γ • (δ * γ * δ⁻¹)⁺` is fixed by `δ * γ * δ⁻¹`, so equals one of its two fixed points.
    have hmem := (smul_eq_self_iff_of_isHyperbolic hchyp _).1 h2.symm
    rcases hmem with hr | ha
    · exfalso
      -- If `γ` swapped the fixed points of `δ * γ * δ⁻¹`, then `γ ^ 2` fixes both, wait:
      -- `γ • ((δ * γ * δ⁻¹)⁺) = (δ * γ * δ⁻¹)⁻` implies `γ` is not fixing any fixed point?
      -- Actually `γ` commutes with `δ * γ * δ⁻¹` directly forces `γ` to fix `(δ * γ * δ⁻¹)⁺`
      -- because `γ` preserves North-South limits!
      have hlim1 : Tendsto (fun n : ℕ ↦
          (((δ * γ * δ⁻¹ : Γ) : PSL(2, ℝ)) ^ n) • ((γ : PSL(2, ℝ)) • (δ : PSL(2, ℝ)) •
            (hyperbolicAxis hγhyp • ((1 : ℝ) : OnePoint ℝ)))) atTop
          (𝓝 (attractingFixedPoint hchyp)) := by
        apply tendsto_pow_smul_attractingFixedPoint hchyp
        intro heq
        have h3 : (γ : PSL(2, ℝ)) • ((δ : PSL(2, ℝ)) • (hyperbolicAxis hγhyp •
            ((1 : ℝ) : OnePoint ℝ))) = (γ : PSL(2, ℝ)) • attractingFixedPoint hchyp :=
          heq.trans hr.symm
        have h4 := MulAction.injective (γ : PSL(2, ℝ)) h3
        have hc_eq : attractingFixedPoint hchyp = (δ : PSL(2, ℝ)) • attractingFixedPoint hγhyp := by
          have := attractingFixedPoint_conj (δ : PSL(2, ℝ)) hγhyp
          exact this
        rw [hc_eq] at h4
        have h5 := MulAction.injective (δ : PSL(2, ℝ)) h4
        rw [← hyperbolicAxis_smul_infty hγhyp] at h5
        exact OnePoint.coe_ne_infty (1 : ℝ) (MulAction.injective (hyperbolicAxis hγhyp) h5)
      have hlim2 : Tendsto (fun n : ℕ ↦
          (γ : PSL(2, ℝ)) • ((((δ * γ * δ⁻¹ : Γ) : PSL(2, ℝ)) ^ n) • ((δ : PSL(2, ℝ)) •
            (hyperbolicAxis hγhyp • ((1 : ℝ) : OnePoint ℝ))))) atTop
          (𝓝 ((γ : PSL(2, ℝ)) • attractingFixedPoint hchyp)) := by
        refine (continuous_psl_smul_onePoint (γ : PSL(2, ℝ))).continuousAt.tendsto.comp ?_
        apply tendsto_pow_smul_attractingFixedPoint hchyp
        intro heq
        have hc_eq : repellingFixedPoint hchyp = (δ : PSL(2, ℝ)) • repellingFixedPoint hγhyp :=
          repellingFixedPoint_conj (δ : PSL(2, ℝ)) hγhyp
        rw [hc_eq] at heq
        have h5 := MulAction.injective (δ : PSL(2, ℝ)) heq
        rw [← hyperbolicAxis_smul_zero hγhyp] at h5
        exact one_ne_zero (OnePoint.coe_injective (MulAction.injective (hyperbolicAxis hγhyp) h5))
      have heq_fn : (fun n : ℕ ↦
          (((δ * γ * δ⁻¹ : Γ) : PSL(2, ℝ)) ^ n) • ((γ : PSL(2, ℝ)) • (δ : PSL(2, ℝ)) •
            (hyperbolicAxis hγhyp • ((1 : ℝ) : OnePoint ℝ)))) =
          (fun n : ℕ ↦ (γ : PSL(2, ℝ)) • ((((δ * γ * δ⁻¹ : Γ) : PSL(2, ℝ)) ^ n) •
            ((δ : PSL(2, ℝ)) • (hyperbolicAxis hγhyp • ((1 : ℝ) : OnePoint ℝ))))) := by
        funext n
        have hcp : (((δ * γ * δ⁻¹ : Γ) : PSL(2, ℝ)) ^ n) * (γ : PSL(2, ℝ)) =
            (γ : PSL(2, ℝ)) * (((δ * γ * δ⁻¹ : Γ) : PSL(2, ℝ)) ^ n) := by
          rw [← Subgroup.coe_pow, ← Subgroup.coe_mul, ← Subgroup.coe_mul,
            (Commute.pow_left hcomm.symm n).eq]
        rw [← mul_smul, hcp, mul_smul]
      rw [heq_fn] at hlim1
      exact attractingFixedPoint_ne_repellingFixedPoint hchyp
        ((tendsto_nhds_unique hlim1 hlim2).trans hr)
    · exact ha
  have hpair_eq := (commute_and_eq_fixedPoints_of_shared_fixedPoint Γ hγ hconj_ne hfix_c
    (smul_attractingFixedPoint hchyp)).2.1
  have hc_a : attractingFixedPoint hchyp = (δ : PSL(2, ℝ)) • attractingFixedPoint hγhyp :=
    attractingFixedPoint_conj (δ : PSL(2, ℝ)) hγhyp
  have hc_r : repellingFixedPoint hchyp = (δ : PSL(2, ℝ)) • repellingFixedPoint hγhyp :=
    repellingFixedPoint_conj (δ : PSL(2, ℝ)) hγhyp
  have hmem_a : (δ : PSL(2, ℝ)) • attractingFixedPoint hγhyp ∈
      ({repellingFixedPoint hγhyp, attractingFixedPoint hγhyp} : Set (OnePoint ℝ)) := by
    rw [hpair_eq, ← hc_a]; exact mem_insert_of_mem _ rfl
  rcases mem_insert_iff.1 hmem_a with hswap | hfix_a
  · -- If `δ` swaps `γ⁺` and `γ⁻`, then `δ` is an order-2 involution, contradicting `IsCancelSMul`.
    exfalso
    have hmem_r : (δ : PSL(2, ℝ)) • repellingFixedPoint hγhyp ∈
        ({repellingFixedPoint hγhyp, attractingFixedPoint hγhyp} : Set (OnePoint ℝ)) := by
      rw [hpair_eq, ← hc_r]; exact mem_insert _ _
    have hswap_r : (δ : PSL(2, ℝ)) • repellingFixedPoint hγhyp = attractingFixedPoint hγhyp :=
      (mem_insert_iff.1 hmem_r).resolve_left fun h ↦
        attractingFixedPoint_ne_repellingFixedPoint hγhyp
          (MulAction.injective (δ : PSL(2, ℝ)) (hswap.trans h.symm))
    set σ := hyperbolicAxis hγhyp
    have h0' : (σ⁻¹ * (δ : PSL(2, ℝ)) * σ) • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
      rw [mul_smul, mul_smul, hyperbolicAxis_smul_zero, hswap_r, ← hyperbolicAxis_smul_infty hγhyp,
        inv_smul_smul]
    have hi' : (σ⁻¹ * (δ : PSL(2, ℝ)) * σ) • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
      rw [mul_smul, mul_smul, hyperbolicAxis_smul_infty, hswap, ← hyperbolicAxis_smul_zero hγhyp,
        inv_smul_smul]
    have hfix0 : (pslS * (σ⁻¹ * (δ : PSL(2, ℝ)) * σ)) • ((0 : ℝ) : OnePoint ℝ) =
        ((0 : ℝ) : OnePoint ℝ) := by
      rw [mul_smul, h0', pslS_smul_infty]
    have hfixi : (pslS * (σ⁻¹ * (δ : PSL(2, ℝ)) * σ)) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, hi', pslS_smul_zero]
    obtain ⟨s, hs⟩ :=
      exists_eq_dilation_of_smul_zero_of_smul_infty hfix0 hfixi
    have hδ_eq : σ⁻¹ * (δ : PSL(2, ℝ)) * σ = pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← hs, ← mul_assoc, pslS_mul_self, one_mul]
    have hsq : (δ : PSL(2, ℝ)) ^ 2 = 1 := by
      have h1 : (σ⁻¹ * (δ : PSL(2, ℝ)) * σ) ^ 2 = 1 := by
        rw [hδ_eq, sq]
        have hdi : (((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ))) =
            (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ := by
          rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
        calc
          pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) *
              (pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))) =
              (pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * pslS) *
              ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by group
          _ = ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by rw [pslS_mul_dilation_mul_pslS]
          _ = 1 := by rw [hdi, inv_mul_cancel]
      rw [show (σ⁻¹ * (δ : PSL(2, ℝ)) * σ) ^ 2 = σ⁻¹ * ((δ : PSL(2, ℝ)) ^ 2) * σ by
        simp [sq, mul_assoc]] at h1
      have h3 := congrArg (fun x ↦ σ * x * σ⁻¹) h1
      simpa [mul_assoc] using h3
    exact not_isOfFinOrder_of_isHyperbolic (isHyperbolic_of_cocompact_free Γ hδ_ne)
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, hsq⟩)
  · exact (commute_and_eq_fixedPoints_of_shared_fixedPoint Γ hδ_ne hγ hfix_a
      (smul_attractingFixedPoint hγhyp)).1

end HyperbolicElements

end TauCeti.UpperHalfPlane
