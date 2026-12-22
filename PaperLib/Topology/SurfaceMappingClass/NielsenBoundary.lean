module

public import PaperLib.Topology.SurfaceMappingClass.IdealBoundaryMap
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Nielsen's Boundary Extension Theorem for Cocompact Fuchsian Groups

This module proves **Nielsen's Boundary Extension Theorem**: every group automorphism `φ : MulAut Γ`
of a discrete cocompact Fuchsian group `Γ ≤ PSL(2, ℝ)` induces a unique `φ`-equivariant
homeomorphism of the ideal boundary `∂ℍ = OnePoint ℝ ≃ₜ Circle`.

## Main results

1. **Cocompact Fuchsian groups**:
   - `TauCeti.UpperHalfPlane.exists_pos_orbit_dist_le_of_cocompact`: every point of `ℍ` lies within
     bounded distance of `Γ • I`.
   - `TauCeti.UpperHalfPlane.not_isParabolic_of_cocompact`: cocompact Fuchsian groups contain no
     parabolic elements.
   - `TauCeti.UpperHalfPlane.isHyperbolic_iff_not_isOfFinOrder_of_cocompact`: an element of a
     cocompact Fuchsian group is hyperbolic iff it has infinite order.
   - `TauCeti.UpperHalfPlane.dense_attractingFixedPoints_of_cocompact`: the attracting fixed points
     of hyperbolic elements of `Γ` are dense in `OnePoint ℝ`.
2. **Milnor–Švarc quasi-isometry and Nielsen's Boundary Extension Theorem**:
   - `TauCeti.UpperHalfPlane.exists_equivariant_quasiIsometry_of_cocompact`: every automorphism
     `φ : MulAut Γ` is realized by a coarsely `φ`-equivariant quasi-isometry `Φ : ℍ → ℍ`.
   - `TauCeti.UpperHalfPlane.boundaryHomeomorph` and
     `TauCeti.UpperHalfPlane.boundaryCircleHomeomorph`: canonical `φ`-equivariant homeomorphisms
     of `OnePoint ℝ` and `Circle`, with uniqueness (`boundaryHomeomorph_unique`), functoriality
     (`boundaryHomeomorph_one`, `boundaryHomeomorph_mul`, `boundaryHomeomorph_inv`), and fixed-point
     compatibility (`boundaryHomeomorph_attractingFixedPoint`,
     `boundaryHomeomorph_repellingFixedPoint`).
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)
open Matrix.ProjectiveSpecialLinearGroup (IsParabolic upperRightHom)

/-! ### 1. Cocompact Fuchsian Groups: Classification and Density of Fixed Points -/

/-- A cocompact subgroup `Γ ≤ PSL(2, ℝ)` has a bounded fundamental ball: there exists `R > 0`
such that every `z ∈ ℍ` lies within distance `R` of the orbit `Γ • I`. -/
theorem exists_pos_orbit_dist_le_of_cocompact (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, ∃ γ : Γ, dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) z ≤ R := by
  let mkQ : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk (MulAction.orbitRel Γ ℍ)
  let U : ℕ → Set (MulAction.orbitRel.Quotient Γ ℍ) :=
    fun n ↦ mkQ '' Metric.ball UpperHalfPlane.I (n : ℝ)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    rw [isOpen_coinduced]
    have hpre : mkQ ⁻¹' U n =
        ⋃ γ : Γ, (fun z : ℍ ↦ (γ : PSL(2, ℝ)) • z) '' Metric.ball UpperHalfPlane.I (n : ℝ) := by
      ext z
      simp only [mem_preimage, mem_image, mem_iUnion, U]
      constructor
      · rintro ⟨w, hw, heq⟩
        obtain ⟨γ, hγ⟩ := Quotient.exact heq
        exact ⟨γ⁻¹, w, hw, by rw [Subgroup.coe_inv, inv_smul_eq_iff]; exact hγ.symm⟩
      · rintro ⟨γ, w, hw, rfl⟩
        exact ⟨w, hw, Quotient.sound ⟨γ⁻¹, by
          change ((γ⁻¹ : Γ) : PSL(2, ℝ)) • ((γ : PSL(2, ℝ)) • w) = w
          rw [Subgroup.coe_inv, inv_smul_smul]⟩⟩
    change IsOpen (mkQ ⁻¹' U n)
    rw [hpre]
    refine isOpen_iUnion fun γ ↦ ?_
    have himg : (fun z : ℍ ↦ (γ : PSL(2, ℝ)) • z) '' Metric.ball UpperHalfPlane.I (n : ℝ) =
        (fun z : ℍ ↦ ((γ : PSL(2, ℝ))⁻¹ • z)) ⁻¹' Metric.ball UpperHalfPlane.I (n : ℝ) :=
      congrFun (image_eq_preimage_of_inverse (inv_smul_smul (γ : PSL(2, ℝ)))
        (smul_inv_smul (γ : PSL(2, ℝ)))) (Metric.ball UpperHalfPlane.I (n : ℝ))
    rw [himg]
    exact isOpen_ball.preimage (isometry_smul ℍ (γ : PSL(2, ℝ))⁻¹).continuous
  have hU_cov : (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) ⊆ ⋃ n : ℕ, U n := by
    intro q _
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    refine mem_iUnion.mpr ⟨⌈dist z UpperHalfPlane.I⌉₊ + 1, z, ?_, rfl⟩
    rw [Metric.mem_ball]
    calc dist z UpperHalfPlane.I ≤ (⌈dist z UpperHalfPlane.I⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈dist z UpperHalfPlane.I⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  refine ⟨((t.sup id : ℕ) : ℝ) + 1, by positivity, fun z ↦ ?_⟩
  have hmem : mkQ z ∈ ⋃ n ∈ t, U n := ht (mem_univ _)
  simp only [mem_iUnion, mem_image, U] at hmem
  obtain ⟨n, hnt, w, hw, heq⟩ := hmem
  obtain ⟨γ, hγ⟩ := Quotient.exact heq
  refine ⟨γ⁻¹, ?_⟩
  have hγw : (γ : PSL(2, ℝ)) • z = w := hγ
  have hle : (n : ℝ) ≤ (t.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hnt
  rw [Subgroup.coe_inv, dist_comm, ← (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, smul_inv_smul, hγw]
  linarith [Metric.mem_ball.mp hw]

/-- A discrete cocompact Fuchsian group contains no parabolic elements. -/
theorem not_isParabolic_of_cocompact (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] {g : PSL(2, ℝ)} (hgΓ : g ∈ Γ) :
    ¬ IsParabolic g := by
  intro hpar
  obtain ⟨σ, x, hx, hgx⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.mp hpar
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le_of_cocompact Γ
  have hzy_ex : ∀ n : ℕ, ∃ γ : Γ,
      dist ((γ : PSL(2, ℝ)) • (σ • UpperHalfPlane.mk ⟨0, (n : ℝ) + 1⟩ (by positivity)))
        UpperHalfPlane.I ≤ R := by
    intro n
    obtain ⟨γ, hγ⟩ := hcov (σ • UpperHalfPlane.mk ⟨0, (n : ℝ) + 1⟩ (by positivity))
    exact ⟨γ⁻¹, by
      rw [Subgroup.coe_inv, ← (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, smul_inv_smul, dist_comm]
      exact hγ⟩
  choose γ hγ using hzy_ex
  let z : ℕ → ℍ := fun n ↦ σ • UpperHalfPlane.mk ⟨0, (n : ℝ) + 1⟩ (by positivity)
  let h : ℕ → Γ := fun n ↦ γ n * ⟨g, hgΓ⟩ * (γ n)⁻¹
  have hdisp : Tendsto (fun n : ℕ ↦ dist (g • z n) (z n)) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, dist (g • z n) (z n) ≤ 2 * |x| / ((n : ℝ) + 1) := by
      intro n
      have hcosh : Real.cosh (dist (g • z n) (z n)) = 1 + x ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) := by
        dsimp only [z]
        rw [hgx, mul_smul, mul_smul, inv_smul_smul, (isometry_smul ℍ σ).dist_eq,
          upperRightHom_smul, UpperHalfPlane.cosh_dist']
        simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, UpperHalfPlane.mk_re,
          UpperHalfPlane.mk_im, add_zero, sub_zero]
        have hy : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      have hsinh_sq : 2 * Real.sinh (dist (g • z n) (z n) / 2) ^ 2 =
          x ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) := by
        have h2 := Real.cosh_two_mul (dist (g • z n) (z n) / 2)
        have h1 := Real.cosh_sq_sub_sinh_sq (dist (g • z n) (z n) / 2)
        rw [mul_div_cancel₀ _ two_ne_zero, hcosh] at h2
        linarith
      have hsinh_ge : dist (g • z n) (z n) / 4 ≤ Real.sinh (dist (g • z n) (z n) / 2) := by
        rw [Real.sinh_eq]
        have he1 := Real.add_one_le_exp (dist (g • z n) (z n) / 2)
        have he2 : Real.exp (-(dist (g • z n) (z n) / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [dist_nonneg (x := g • z n) (y := z n)])
        linarith
      have hsq : (dist (g • z n) (z n) / 4) ^ 2 ≤ (|x| / (2 * ((n : ℝ) + 1))) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hsinh_ge 2
        have h2 : Real.sinh (dist (g • z n) (z n) / 2) ^ 2 = (|x| / (2 * ((n : ℝ) + 1))) ^ 2 := by
          rw [div_pow, sq_abs, mul_pow]
          have hy : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp at hsinh_sq ⊢
          linarith
        linarith
      have hle := le_of_sq_le_sq hsq (by positivity)
      have hmul : 4 * (|x| / (2 * ((n : ℝ) + 1))) = 2 * |x| / ((n : ℝ) + 1) := by
        have hy : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      linarith
    have hlim_r : Tendsto (fun n : ℕ ↦ 2 * |x| / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hlim_r
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hdisp).2 1 zero_lt_one)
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
      refine ⟨(k : PSL(2, ℝ)) • UpperHalfPlane.I, ?_, mem_closedBall.mpr hk⟩
      exact ⟨UpperHalfPlane.I, mem_closedBall_self (by positivity), rfl⟩
    exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_closedBall UpperHalfPlane.I (2 * R + 1))
      (isCompact_closedBall UpperHalfPlane.I (2 * R + 1))).subset hsub
  have hinf : ∃ k : Γ, Set.Infinite {n : ℕ | N₀ ≤ n ∧ h n = k} := by
    have huniv : {n : ℕ | N₀ ≤ n} ⊆
        ⋃ k ∈ {k : Γ | dist ((k : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * R + 1},
          {n : ℕ | N₀ ≤ n ∧ h n = k} := by
      intro n hn
      exact mem_iUnion₂.mpr ⟨h n, hball_mem n hn, hn, rfl⟩
    by_contra hall
    push Not at hall
    have hfin_u : (⋃ k ∈ {k : Γ | dist ((k : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤
        2 * R + 1}, {n : ℕ | N₀ ≤ n ∧ h n = k}).Finite :=
      hfin.biUnion fun k _ ↦ hall k
    have hfin_nat : ({n : ℕ | N₀ ≤ n}).Finite := hfin_u.subset huniv
    exact (Set.Ici_infinite N₀) hfin_nat
  obtain ⟨k, hk_inf⟩ := hinf
  have hpar_k : IsParabolic (k : PSL(2, ℝ)) := by
    obtain ⟨n, _, hnk⟩ := hk_inf.nonempty
    rw [← hnk]
    exact (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff _ _).mpr hpar
  have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, h (φ m) = k := by
    have hnext : ∀ a : ℕ, ∃ b : ℕ, a < b ∧ h b = k := by
      intro a
      obtain ⟨b, hb, hgt⟩ := hk_inf.exists_gt a
      exact ⟨b, hgt, hb.2⟩
    let φ : ℕ → ℕ := Nat.rec (hk_inf.nonempty.choose) (fun _ prev ↦ (hnext prev).choose)
    refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ (hnext (φ m)).choose_spec.1, fun m ↦ ?_⟩
    cases m with
    | zero => exact hk_inf.nonempty.choose_spec.2
    | succ m => exact (hnext (φ m)).choose_spec.2
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := hex_sub
  have hsub_comp : ∃ w₀ ∈ closedBall UpperHalfPlane.I R, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun m : ℕ ↦ (γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m))) atTop (𝓝 w₀) :=
    (isCompact_closedBall UpperHalfPlane.I R).tendsto_subseq
      (fun m ↦ mem_closedBall.mpr (hγ (φ m)))
  obtain ⟨w₀, _, ψ, hψ_mono, hw₀⟩ := hsub_comp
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
      have hcomp := hdisp.comp ((hφ_mono.comp hψ_mono).tendsto_atTop)
      refine hcomp.congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [← hφ_eq (ψ m)]
      change dist (g • z (φ (ψ m))) (z (φ (ψ m))) =
        dist (((γ (φ (ψ m)) : PSL(2, ℝ)) * g * (γ (φ (ψ m)) : PSL(2, ℝ))⁻¹) •
          ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m))))
          ((γ (φ (ψ m)) : PSL(2, ℝ)) • z (φ (ψ m)))
      rw [mul_smul, mul_smul, inv_smul_smul, (isometry_smul ℍ (γ (φ (ψ m)) : PSL(2, ℝ))).dist_eq]
    exact dist_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)
  obtain ⟨τ, c, hc, hkτ⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.mp hpar_k
  have hfix : upperRightHom c • (τ⁻¹ • w₀) = τ⁻¹ • w₀ := by
    have h1 := congrArg (τ⁻¹ • ·) hkw₀
    rw [hkτ, mul_smul, mul_smul, inv_smul_smul] at h1
    exact h1
  rw [upperRightHom_smul] at hfix
  have hre := congrArg UpperHalfPlane.re hfix
  simp only [UpperHalfPlane.vadd_re] at hre
  exact hc (by linarith)

/-- In a discrete cocompact Fuchsian group `Γ ≤ PSL(2, ℝ)`, an element is hyperbolic if and only
if it has infinite order. -/
theorem isHyperbolic_iff_not_isOfFinOrder_of_cocompact (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {g : PSL(2, ℝ)} (hgΓ : g ∈ Γ) :
    IsHyperbolic g ↔ ¬ IsOfFinOrder g := by
  refine ⟨not_isOfFinOrder_of_isHyperbolic, fun hinf ↦ ?_⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  rcases lt_trichotomy |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · exfalso
    have hell : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hlt
    set w : ℍ := UpperHalfPlane.fixedPt _ hell
    have hAw : (A : PSL(2, ℝ)) • w = w := by
      rw [UpperHalfPlane.pslMk_smul]
      exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hell).2 rfl
    have hstab_fin : ({k : Γ | (k : PSL(2, ℝ)) • w = w}).Finite := by
      have hsub : {k : Γ | (k : PSL(2, ℝ)) • w = w} ⊆
          {k : Γ | ((k : Γ) • ({w} : Set ℍ) ∩ ({w} : Set ℍ)).Nonempty} := by
        intro k hk; exact ⟨w, ⟨w, mem_singleton w, hk⟩, mem_singleton w⟩
      exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
        isCompact_singleton isCompact_singleton).subset hsub
    have hpow_mem : ∀ n : ℕ, (⟨(A : PSL(2, ℝ)), hgΓ⟩ : Γ) ^ n ∈
        {k : Γ | (k : PSL(2, ℝ)) • w = w} := by
      intro n
      change ((A : PSL(2, ℝ)) ^ n) • w = w
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, ih, hAw]
    have hfin_sub : Finite {k : Γ | (k : PSL(2, ℝ)) • w = w} := hstab_fin.to_subtype
    obtain ⟨m, n, hmn, heq_pow⟩ :=
      Finite.exists_ne_map_eq_of_infinite (f := fun n : ℕ ↦ (⟨((⟨(A : PSL(2, ℝ)), hgΓ⟩ : Γ) ^ n),
        hpow_mem n⟩ : {k : Γ | (k : PSL(2, ℝ)) • w = w}))
    have hpow_eq : (A : PSL(2, ℝ)) ^ m = (A : PSL(2, ℝ)) ^ n :=
      congrArg (fun x ↦ (x.val : PSL(2, ℝ))) heq_pow
    apply hinf
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hmn with hlt' | hgt'
    · refine ⟨n - m, Nat.sub_pos_of_lt hlt', ?_⟩
      have hadd : m + (n - m) = n := Nat.add_sub_of_le hlt'.le
      rw [← hadd, pow_add] at hpow_eq
      exact mul_left_cancel (hpow_eq.symm.trans (mul_one _).symm)
    · refine ⟨m - n, Nat.sub_pos_of_lt hgt', ?_⟩
      have hadd : n + (m - n) = m := Nat.add_sub_of_le hgt'.le
      rw [← hadd, pow_add] at hpow_eq
      exact mul_left_cancel (hpow_eq.trans (mul_one _).symm)
  · exfalso
    have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
      rw [← sq_abs, heq]; norm_num
    rcases Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four htr with
      h1 | hpar
    · exact hinf (h1 ▸ isOfFinOrder_iff_pow_eq_one.mpr ⟨1, zero_lt_one, one_pow 1⟩)
    · exact not_isParabolic_of_cocompact Γ hgΓ hpar
  · exact isHyperbolic_of_two_lt_abs_trace hgt

private theorem exists_cocompact_cartan_approx (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    (ζ : OnePoint ℝ) {s₀ δ : ℝ} (hs₀ : 1 ≤ s₀) (hδ : 0 < δ) :
    ∃ (γ : Γ) (k₁ k₂ : PSL(2, ℝ)) (s : ℝ),
      (γ : PSL(2, ℝ)) = k₁ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * k₂ ∧
      k₁ • UpperHalfPlane.I = UpperHalfPlane.I ∧ k₂ • UpperHalfPlane.I = UpperHalfPlane.I ∧
      s₀ ≤ s ∧ ‖(cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary ζ : ℂ)‖ < δ := by
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le_of_cocompact Γ
  have hlim : Tendsto (fun t : ℝ ↦
      Real.sinh (R / 2) / Real.cosh ((t - R) / 2) + 4 * Real.exp (-(t - R))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - R) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun t : ℝ ↦ Real.sinh (R / 2) / Real.cosh ((t - R) / 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Real.tendsto_cosh_atTop.comp (hsub.atTop_div_const zero_lt_two))
    have h2 : Tendsto (fun t : ℝ ↦ 4 * Real.exp (-(t - R))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsub)).const_mul 4
    simpa using h1.add h2
  obtain ⟨t, ht_ge, ht_lt⟩ :=
    ((eventually_ge_atTop (s₀ + R)).and ((tendsto_order.mp hlim).2 δ hδ)).exists
  set z : ℍ := geodesicLine (rayToward UpperHalfPlane.I (.inr ζ)) t
  obtain ⟨γ, hγ⟩ := hcov z
  set s : ℝ := dist UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)
  have hdz : dist z UpperHalfPlane.I = t := by
    rw [← UpperHalfPlane.geodesicLine_rayToward_zero UpperHalfPlane.I (.inr ζ), dist_geodesicLine,
      sub_zero, abs_of_nonneg (by linarith)]
  have hs_lo : t - R ≤ s := by
    have htri := dist_triangle z ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I
    rw [dist_comm ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I,
      dist_comm z ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)] at htri
    linarith
  set k₁ : PSL(2, ℝ) := geodesicBetween UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)
  have hk₁I : k₁ • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero]
  set k₂ : PSL(2, ℝ) := (k₁ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ * (γ : PSL(2, ℝ))
  have hk₂I : k₂ • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp only [k₂]
    rw [mul_smul, inv_smul_eq_iff, mul_smul, UpperHalfPlane.pslMk_smul,
      ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
    exact (geodesicLine_geodesicBetween_dist _ _).symm
  have hdecomp : (γ : PSL(2, ℝ)) = k₁ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * k₂ := by
    dsimp only [k₂]; group
  have hone_sub_tanh : ∀ u : ℝ, 0 ≤ u → 1 - Real.tanh (u / 2) ≤ 2 * Real.exp (-u) := by
    intro u hu
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (u / 2) + Real.exp (-(u / 2)) := by positivity
    have hge : Real.exp (u / 2) ≤ Real.exp (u / 2) + Real.exp (-(u / 2)) := by
      linarith [Real.exp_pos (-(u / 2))]
    have hsub_eq : 1 - (Real.exp (u / 2) - Real.exp (-(u / 2))) / 2 /
        ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) =
        2 * Real.exp (-(u / 2)) / (Real.exp (u / 2) + Real.exp (-(u / 2))) := by
      field_simp; ring
    rw [hsub_eq]
    calc 2 * Real.exp (-(u / 2)) / (Real.exp (u / 2) + Real.exp (-(u / 2)))
        ≤ 2 * Real.exp (-(u / 2)) / Real.exp (u / 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hge
      _ = 2 * Real.exp (-u) := by
          rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  have hdiff_disc : ‖discCoordinate UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) -
      discCoordinate UpperHalfPlane.I z‖ ≤ Real.sinh (R / 2) / Real.cosh ((t - R) / 2) := by
    rw [norm_discCoordinate_I_sub]
    have hnum : Real.sinh (dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) z / 2) ≤ Real.sinh (R / 2) :=
      Real.sinh_le_sinh.mpr (by linarith)
    have hc1 : Real.cosh ((t - R) / 2) ≤
        Real.cosh (dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I / 2) := by
      rw [dist_comm]
      exact Real.cosh_le_cosh.mpr <| by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have hden : Real.cosh ((t - R) / 2) ≤
        Real.cosh (dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I / 2) *
          Real.cosh (dist z UpperHalfPlane.I / 2) :=
      hc1.trans (le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _))
    exact div_le_div₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hnum (Real.cosh_pos _) hden
  have hdisc_γ : discCoordinate UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) =
      (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) * ((Real.tanh (s / 2) : ℝ) : ℂ) := by
    rw [← geodesicLine_geodesicBetween_dist UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I),
      discCoordinate_I_geodesicLine_of_smul_I hk₁I]
  have hdisc_z : discCoordinate UpperHalfPlane.I z =
      (cayleyBoundary ζ : ℂ) * ((Real.tanh (t / 2) : ℝ) : ℂ) :=
    discCoordinate_I_rayToward ζ t
  have hu_err : ‖(cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) -
      discCoordinate UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ≤
      2 * Real.exp (-(t - R)) := by
    rw [hdisc_γ]
    have hfac : (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) -
        (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) * ((Real.tanh (s / 2) : ℝ) : ℂ) =
        (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) * (((1 - Real.tanh (s / 2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hfac, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.tanh_lt_one _).le)]
    exact (hone_sub_tanh s (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
  have hζ_err : ‖(cayleyBoundary ζ : ℂ) - discCoordinate UpperHalfPlane.I z‖ ≤
      2 * Real.exp (-(t - R)) := by
    rw [hdisc_z]
    have hfac : (cayleyBoundary ζ : ℂ) - (cayleyBoundary ζ : ℂ) * ((Real.tanh (t / 2) : ℝ) : ℂ) =
        (cayleyBoundary ζ : ℂ) * (((1 - Real.tanh (t / 2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hfac, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.tanh_lt_one _).le)]
    exact (hone_sub_tanh t (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
  have hclose : ‖(cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary ζ : ℂ)‖ < δ := by
    set a := (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ)
    set b := discCoordinate UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)
    set c := discCoordinate UpperHalfPlane.I z
    set d := (cayleyBoundary ζ : ℂ)
    have h1 := norm_sub_le (a - b) (d - b)
    have h2 := norm_sub_le (d - c) (b - c)
    have hr1 : (a - b) - (d - b) = a - d := by ring
    have hr2 : (d - c) - (b - c) = d - b := by ring
    rw [hr1] at h1; rw [hr2] at h2
    linarith
  exact ⟨γ, k₁, k₂, s, hdecomp, hk₁I, hk₂I, by linarith, hclose⟩

private theorem exists_attractingFixedPoint_in_ball_of_contraction (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    (h : Γ) (c : OnePoint ℝ) {r : ℝ} (hr0 : 0 < r)
    (hmaps : ∀ ξ : OnePoint ℝ,
      ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r →
      ‖(cayleyBoundary ((h : PSL(2, ℝ)) • ξ) : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r)
    (hcontr : ∀ ξ η : OnePoint ℝ,
      ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r →
      ‖(cayleyBoundary η : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r →
      ‖(cayleyBoundary ((h : PSL(2, ℝ)) • ξ) : ℂ) - (cayleyBoundary ((h : PSL(2, ℝ)) • η) : ℂ)‖ ≤
        (1 / 2) * ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ)‖) :
    ∃ hh : IsHyperbolic (h : PSL(2, ℝ)),
      ‖(cayleyBoundary (attractingFixedPoint hh) : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r := by
  set t : ℝ := r / 4
  have ht0 : 0 < t := by positivity
  set vC : ℂ := ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩
  have hvC_norm : ‖vC‖ = 1 := by
    have hns : Complex.normSq vC = 1 := by
      dsimp only [vC]
      rw [Complex.normSq_mk]
      have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [Complex.norm_def, hns, Real.sqrt_one]
  set v : Circle := ⟨vC, mem_sphere_zero_iff_norm.mpr hvC_norm⟩
  set u' : Circle := cayleyBoundary c * v
  set c' : OnePoint ℝ := cayleyBoundary.symm u'
  have hc'_ball : ‖(cayleyBoundary c' : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r := by
    rw [Homeomorph.apply_symm_apply]
    have heq : (u' : ℂ) - (cayleyBoundary c : ℂ) = (cayleyBoundary c : ℂ) * (vC - 1) := by
      dsimp only [u']; rw [Circle.coe_mul]; change (cayleyBoundary c : ℂ) * vC - _ = _; ring
    rw [heq, norm_mul, Circle.norm_coe, one_mul]
    have hns : Complex.normSq (vC - 1) ≤ r ^ 2 := by
      have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      have h1 : Complex.normSq (vC - 1) = 4 * t ^ 2 / (1 + t ^ 2) := by
        dsimp only [vC]
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
        field_simp; ring
      rw [h1]
      have h2 : 4 * t ^ 2 / (1 + t ^ 2) ≤ 4 * t ^ 2 :=
        div_le_self (by positivity) (by linarith [sq_nonneg t])
      dsimp only [t] at h2 ⊢; nlinarith
    have hsq : ‖vC - 1‖ ^ 2 ≤ r ^ 2 := by rwa [Complex.sq_norm]
    exact le_of_sq_le_sq hsq hr0.le
  have hc'_ne : c' ≠ c := by
    intro heq
    have hv1 : vC = 1 := by
      have h1 := congrArg (fun ξ ↦ (cayleyBoundary ξ : ℂ)) heq
      rw [Homeomorph.apply_symm_apply] at h1
      dsimp only [u'] at h1
      rw [Circle.coe_mul] at h1
      exact mul_left_cancel₀ (Circle.coe_ne_zero _) (h1.trans (mul_one _).symm)
    have him := congrArg Complex.im hv1
    simp only [vC, Complex.one_im] at him
    have hpos : 0 < 2 * t / (1 + t ^ 2) := by positivity
    linarith
  have hpow_ball : ∀ (n : ℕ) (ξ : OnePoint ℝ),
      ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r →
      ‖(cayleyBoundary (((h : PSL(2, ℝ)) ^ n) • ξ) : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r := by
    intro n ξ hξ
    induction n with
    | zero => simpa using hξ
    | succ n ih => rw [pow_succ', mul_smul]; exact hmaps _ ih
  have hpow_contr : ∀ (n : ℕ),
      ‖(cayleyBoundary (((h : PSL(2, ℝ)) ^ n) • c') : ℂ) -
          (cayleyBoundary (((h : PSL(2, ℝ)) ^ n) • c) : ℂ)‖ ≤
        (1 / 2) ^ n * ‖(cayleyBoundary c' : ℂ) - (cayleyBoundary c : ℂ)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, mul_smul, pow_succ']
      exact (hcontr _ _ (hpow_ball n c' hc'_ball)
        (hpow_ball n c (by simp only [sub_self, norm_zero]; exact hr0.le))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by norm_num))
  have hh_inf : ¬ IsOfFinOrder (h : PSL(2, ℝ)) := by
    intro hfin
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    obtain ⟨m, hm, hpow1⟩ := hfin
    have hle := hpow_contr m
    rw [hpow1, one_smul, one_smul] at hle
    have hpos : 0 < ‖(cayleyBoundary c' : ℂ) - (cayleyBoundary c : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hc'_ne (eq_of_cayleyBoundary_coe_eq heq))
    have hpow_lt : ((1 : ℝ) / 2) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hm.ne'
    nlinarith
  have hh : IsHyperbolic (h : PSL(2, ℝ)) :=
    (isHyperbolic_iff_not_isOfFinOrder_of_cocompact Γ h.property).mpr hh_inf
  refine ⟨hh, ?_⟩
  have hchoice : ∃ ξ : OnePoint ℝ,
      ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary c : ℂ)‖ ≤ r ∧ ξ ≠ repellingFixedPoint hh := by
    by_cases hrep : c = repellingFixedPoint hh
    · exact ⟨c', hc'_ball, hrep ▸ hc'_ne⟩
    · exact ⟨c, by simp only [sub_self, norm_zero]; exact hr0.le, hrep⟩
  obtain ⟨ξ, hξ_ball, hξ_ne⟩ := hchoice
  have hlim : Tendsto (fun n : ℕ ↦ (cayleyBoundary (((h : PSL(2, ℝ)) ^ n) • ξ) : ℂ)) atTop
      (𝓝 (cayleyBoundary (attractingFixedPoint hh) : ℂ)) :=
    (continuous_subtypeVal.comp cayleyBoundary.continuous).continuousAt.tendsto.comp
      (tendsto_pow_smul_attractingFixedPoint hh hξ_ne)
  have hclosed : IsClosed {w : ℂ | ‖w - (cayleyBoundary c : ℂ)‖ ≤ r} :=
    isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hpow_ball n ξ hξ_ball)

/-- **Density of hyperbolic attracting fixed points**: for any discrete cocompact Fuchsian group
`Γ ≤ PSL(2, ℝ)`, the set of attracting fixed points of hyperbolic elements of `Γ` is dense in
`OnePoint ℝ`. -/
theorem dense_attractingFixedPoints_of_cocompact (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    Dense {ξ : OnePoint ℝ | ∃ (γ : Γ) (hγ : IsHyperbolic (γ : PSL(2, ℝ))),
      ξ = attractingFixedPoint hγ} := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro ξ₀
  rw [mem_closure_iff_nhds]
  intro U hU
  have hopen_U : cayleyBoundary.symm ⁻¹' U ∈ 𝓝 (cayleyBoundary ξ₀) :=
    cayleyBoundary.symm.continuous.continuousAt (by simpa using hU)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hopen_U
  set r : ℝ := min (ε / 4) (1 / 8)
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le : r ≤ 1 / 8 := min_le_right _ _
  have hr_eps : 3 * r < ε := by linarith [min_le_left (ε / 4) (1 / 8)]
  set s₀ : ℝ := max 1 (max (Real.log (13 / r ^ 2) + 1) (Real.log (18 / r ^ 2) + 1))
  have hs₀_one : 1 ≤ s₀ := le_max_left _ _
  have hs₀_c1 : ∀ {s : ℝ}, s₀ ≤ s → 6 * Real.exp (-s) / r ≤ r / 2 := by
    intro s hs
    have hlog : Real.log (13 / r ^ 2) < s :=
      lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
    have hexp : 13 / r ^ 2 ≤ Real.exp s :=
      (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hlog.le)
    rw [Real.exp_neg, div_le_iff₀ hr0]
    have h1 : 12 ≤ r ^ 2 * Real.exp s := by
      have := (div_le_iff₀ (sq_pos_of_pos hr0)).mp hexp
      linarith
    have h2 : 12 * (Real.exp s)⁻¹ ≤ r ^ 2 := by
      rw [mul_comm, inv_mul_le_iff₀ (Real.exp_pos s)]; linarith
    nlinarith
  have hs₀_c2 : ∀ {s : ℝ}, s₀ ≤ s → 9 * Real.exp (-s) / r ^ 2 ≤ 1 / 2 := by
    intro s hs
    have hlog : Real.log (18 / r ^ 2) < s :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
    have hexp : 18 / r ^ 2 ≤ Real.exp s :=
      (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hlog.le)
    rw [Real.exp_neg, div_le_iff₀ (sq_pos_of_pos hr0)]
    have h1 : 18 ≤ r ^ 2 * Real.exp s := by
      have := (div_le_iff₀ (sq_pos_of_pos hr0)).mp hexp
      linarith
    have h2 : 18 * (Real.exp s)⁻¹ ≤ r ^ 2 := by
      rw [mul_comm, inv_mul_le_iff₀ (Real.exp_pos s)]; linarith
    linarith
  have hcartan_map : ∀ {g k₁ k₂ : PSL(2, ℝ)} {s : ℝ} {c_in c_out : OnePoint ℝ},
      g = k₁ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * k₂ →
      k₁ • UpperHalfPlane.I = UpperHalfPlane.I → k₂ • UpperHalfPlane.I = UpperHalfPlane.I →
      s₀ ≤ s →
      ‖(cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary c_out : ℂ)‖ ≤ r / 2 →
      2 * r ≤
        ‖(cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) - (cayleyBoundary c_in : ℂ)‖ →
      (∀ ξ : OnePoint ℝ, ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary c_in : ℂ)‖ ≤ r →
        ‖(cayleyBoundary (g • ξ) : ℂ) - (cayleyBoundary c_out : ℂ)‖ ≤ r) ∧
      (∀ ξ η : OnePoint ℝ,
        ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary c_in : ℂ)‖ ≤ r →
        ‖(cayleyBoundary η : ℂ) - (cayleyBoundary c_in : ℂ)‖ ≤ r →
        ‖(cayleyBoundary (g • ξ) : ℂ) - (cayleyBoundary (g • η) : ℂ)‖ ≤
          (1 / 2) * ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ)‖) := by
    intro g k₁ k₂ s c_in c_out hdec hk₁ hk₂ hs hclose hfar
    have hsep : ∀ ξ : OnePoint ℝ, ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary c_in : ℂ)‖ ≤ r →
        r ≤ ‖(cayleyBoundary (k₂ • ξ) : ℂ) + 1‖ := by
      intro ξ hξ
      have h0 : ‖(cayleyBoundary (k₂ • ξ) : ℂ) + 1‖ =
          ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖ := by
        rw [← norm_cayleyBoundary_smul_sub_of_smul_I hk₂ ξ (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)),
          smul_inv_smul, cayleyBoundary_zero, sub_neg_eq_add]
      rw [h0]
      have ht := norm_sub_le
        ((cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) - (cayleyBoundary ξ : ℂ))
        ((cayleyBoundary c_in : ℂ) - (cayleyBoundary ξ : ℂ))
      have hrew : ((cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
            (cayleyBoundary ξ : ℂ)) -
          ((cayleyBoundary c_in : ℂ) - (cayleyBoundary ξ : ℂ)) =
          (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) - (cayleyBoundary c_in : ℂ) := by
        ring
      rw [hrew] at ht
      linarith [norm_sub_rev (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
        (cayleyBoundary ξ : ℂ), norm_sub_rev (cayleyBoundary c_in : ℂ) (cayleyBoundary ξ : ℂ)]
    constructor
    · intro ξ hξ
      have h1 : ‖(cayleyBoundary (g • ξ) : ℂ) - (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ)‖ ≤
          r / 2 := by
        rw [hdec, mul_smul, mul_smul, norm_cayleyBoundary_smul_sub_of_smul_I hk₁,
          cayleyBoundary_infty, Circle.coe_one]
        have hm := norm_cayleyBoundary_dilation_sub_one_mul (hs₀_one.trans hs) (k₂ • ξ)
        have hpos : 0 < ‖(cayleyBoundary (k₂ • ξ) : ℂ) + 1‖ := lt_of_lt_of_le hr0 (hsep ξ hξ)
        exact ((le_div_iff₀ hpos).mpr hm).trans
          ((div_le_div_of_nonneg_left (by positivity) hr0 (hsep ξ hξ)).trans (hs₀_c1 hs))
      have ht := norm_sub_le
        ((cayleyBoundary (g • ξ) : ℂ) - (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ))
        ((cayleyBoundary c_out : ℂ) - (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ))
      have hrew : ((cayleyBoundary (g • ξ) : ℂ) - (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ)) -
          ((cayleyBoundary c_out : ℂ) - (cayleyBoundary (k₁ • (∞ : OnePoint ℝ)) : ℂ)) =
          (cayleyBoundary (g • ξ) : ℂ) - (cayleyBoundary c_out : ℂ) := by ring
      rw [hrew, norm_sub_rev (cayleyBoundary c_out : ℂ)] at ht
      linarith
    · intro ξ η hξ hη
      rw [hdec, mul_smul, mul_smul, mul_smul, mul_smul,
        norm_cayleyBoundary_smul_sub_of_smul_I hk₁]
      have hlip := norm_cayleyBoundary_dilation_sub_le (hs₀_one.trans hs) hr0
        (hsep ξ hξ) (hsep η hη)
      rw [norm_cayleyBoundary_smul_sub_of_smul_I hk₂] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_right (hs₀_c2 hs) (norm_nonneg _))
  have hmemU : ∀ {ξ : OnePoint ℝ},
      ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary ξ₀ : ℂ)‖ < ε → ξ ∈ U := by
    intro ξ hξ
    have hmem : cayleyBoundary ξ ∈ Metric.ball (cayleyBoundary ξ₀) ε := by
      rw [Metric.mem_ball]
      change dist (cayleyBoundary ξ : ℂ) (cayleyBoundary ξ₀ : ℂ) < ε
      rwa [Complex.dist_eq]
    have := hεU hmem
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using this
  obtain ⟨γ, k₁, k₂, s, hdec, hk₁, hk₂, hs, hclose⟩ :=
    exists_cocompact_cartan_approx Γ ξ₀ hs₀_one (half_pos hr0)
  by_cases hu₂ : 2 * r ≤
      ‖(cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) - (cayleyBoundary ξ₀ : ℂ)‖
  · obtain ⟨hmaps, hcontr⟩ := hcartan_map hdec hk₁ hk₂ hs hclose.le hu₂
    obtain ⟨hγ, hball⟩ := exists_attractingFixedPoint_in_ball_of_contraction Γ γ ξ₀ hr0
      hmaps hcontr
    exact ⟨attractingFixedPoint hγ, hmemU (by linarith), γ, hγ, rfl⟩
  · push Not at hu₂
    set ξ₁ : OnePoint ℝ := cayleyBoundary.symm (-(cayleyBoundary ξ₀))
    have hξ₁_coe : (cayleyBoundary ξ₁ : ℂ) = -(cayleyBoundary ξ₀ : ℂ) := by
      rw [Homeomorph.apply_symm_apply, Circle.coe_neg]
    have hdist01 : ‖(cayleyBoundary ξ₁ : ℂ) - (cayleyBoundary ξ₀ : ℂ)‖ = 2 := by
      rw [hξ₁_coe, show -(cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary ξ₀ : ℂ) =
        (-2 : ℂ) * (cayleyBoundary ξ₀ : ℂ) by ring, norm_mul, Circle.norm_coe, mul_one,
        norm_neg, Complex.norm_ofNat]
    obtain ⟨γ₁, k₁', k₂', s₁, hdec₁, hk₁', hk₂', hs₁, hclose₁⟩ :=
      exists_cocompact_cartan_approx Γ ξ₁ hs₀_one (half_pos hr0)
    by_cases hw₁ : 2 * r ≤
        ‖(cayleyBoundary (k₂'⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) - (cayleyBoundary ξ₀ : ℂ)‖
    · obtain ⟨hmaps₁, hcontr₁⟩ := hcartan_map hdec₁ hk₁' hk₂' hs₁ hclose₁.le hw₁
      have hu₂_far : 2 * r ≤
          ‖(cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) - (cayleyBoundary ξ₁ : ℂ)‖ := by
        have ht := norm_sub_le
          ((cayleyBoundary ξ₁ : ℂ) - (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
          ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
        have hrew : ((cayleyBoundary ξ₁ : ℂ) -
              (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) -
            ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) =
            (cayleyBoundary ξ₁ : ℂ) - (cayleyBoundary ξ₀ : ℂ) := by ring
        rw [hrew] at ht
        linarith [norm_sub_rev (cayleyBoundary ξ₁ : ℂ)
          (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
          norm_sub_rev (cayleyBoundary ξ₀ : ℂ)
          (cayleyBoundary (k₂⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)]
      obtain ⟨hmaps₂, hcontr₂⟩ := hcartan_map hdec hk₁ hk₂ hs hclose.le hu₂_far
      obtain ⟨hprod, hball⟩ := exists_attractingFixedPoint_in_ball_of_contraction Γ (γ * γ₁) ξ₀ hr0
        (fun ξ hξ ↦ by
          rw [Subgroup.coe_mul, mul_smul]; exact hmaps₂ _ (hmaps₁ ξ hξ))
        (fun ξ η hξ hη ↦ by
          rw [Subgroup.coe_mul, mul_smul, mul_smul]
          exact (hcontr₂ _ _ (hmaps₁ ξ hξ) (hmaps₁ η hη)).trans
            (by nlinarith [hcontr₁ ξ η hξ hη,
              norm_nonneg ((cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ))]))
      exact ⟨attractingFixedPoint hprod, hmemU (by linarith), γ * γ₁, hprod, rfl⟩
    · push Not at hw₁
      set w₁ : OnePoint ℝ := k₂'⁻¹ • ((0 : ℝ) : OnePoint ℝ)
      have hdec_inv : ((γ₁⁻¹ : Γ) : PSL(2, ℝ)) =
          (k₂'⁻¹ * pslS) * ((dilation s₁ : SL(2, ℝ)) : PSL(2, ℝ)) * (pslS⁻¹ * k₁'⁻¹) := by
        have hdi : (((dilation s₁ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
            ((dilation (-s₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
        rw [Subgroup.coe_inv, hdec₁, mul_inv_rev, mul_inv_rev, hdi,
          ← pslS_mul_dilation_mul_pslS, pslS_inv]
        group
      have hk₁_inv : (k₂'⁻¹ * pslS) • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [mul_smul, pslS_smul_I, inv_smul_eq_iff]; exact hk₂'.symm
      have hk₂_inv : (pslS⁻¹ * k₁'⁻¹) • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [mul_smul, inv_smul_eq_iff, inv_smul_eq_iff, pslS_smul_I]; exact hk₁'.symm
      have hclose_inv : ‖(cayleyBoundary ((k₂'⁻¹ * pslS) • (∞ : OnePoint ℝ)) : ℂ) -
          (cayleyBoundary w₁ : ℂ)‖ ≤ r / 2 := by
        rw [mul_smul, pslS_smul_infty]; dsimp only [w₁]; rw [sub_self, norm_zero]; linarith
      have hpole_inv : (pslS⁻¹ * k₁'⁻¹)⁻¹ • ((0 : ℝ) : OnePoint ℝ) = k₁' • (∞ : OnePoint ℝ) := by
        rw [mul_inv_rev, inv_inv, inv_inv, mul_smul, pslS_smul_zero]
      have hfar_inv : 2 * r ≤
          ‖(cayleyBoundary ((pslS⁻¹ * k₁'⁻¹)⁻¹ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
            (cayleyBoundary w₁ : ℂ)‖ := by
        rw [hpole_inv]
        have ht1 := norm_sub_le
          ((cayleyBoundary ξ₁ : ℂ) - (cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ))
          ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ))
        have hr1 : ((cayleyBoundary ξ₁ : ℂ) - (cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ)) -
            ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ)) =
            (cayleyBoundary ξ₁ : ℂ) - (cayleyBoundary ξ₀ : ℂ) := by ring
        rw [hr1] at ht1
        have ht2 := norm_sub_le
          ((cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary w₁ : ℂ))
          ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary w₁ : ℂ))
        have hr2 : ((cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary w₁ : ℂ)) -
            ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary w₁ : ℂ)) =
            (cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary ξ₀ : ℂ) := by ring
        rw [hr2] at ht2
        linarith [norm_sub_rev (cayleyBoundary ξ₁ : ℂ)
            (cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ),
          norm_sub_rev (cayleyBoundary ξ₀ : ℂ) (cayleyBoundary (k₁' • (∞ : OnePoint ℝ)) : ℂ),
          norm_sub_rev (cayleyBoundary ξ₀ : ℂ) (cayleyBoundary w₁ : ℂ)]
      obtain ⟨hmaps_inv, hcontr_inv⟩ :=
        hcartan_map hdec_inv hk₁_inv hk₂_inv hs₁ hclose_inv hfar_inv
      obtain ⟨hγinv, hball⟩ := exists_attractingFixedPoint_in_ball_of_contraction Γ γ₁⁻¹ w₁
        hr0 hmaps_inv hcontr_inv
      have hdist_ξ₀ : ‖(cayleyBoundary (attractingFixedPoint hγinv) : ℂ) -
          (cayleyBoundary ξ₀ : ℂ)‖ < ε := by
        have ht := norm_sub_le
          ((cayleyBoundary (attractingFixedPoint hγinv) : ℂ) - (cayleyBoundary w₁ : ℂ))
          ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary w₁ : ℂ))
        have hr : ((cayleyBoundary (attractingFixedPoint hγinv) : ℂ) - (cayleyBoundary w₁ : ℂ)) -
            ((cayleyBoundary ξ₀ : ℂ) - (cayleyBoundary w₁ : ℂ)) =
            (cayleyBoundary (attractingFixedPoint hγinv) : ℂ) - (cayleyBoundary ξ₀ : ℂ) := by ring
        rw [hr, norm_sub_rev (cayleyBoundary ξ₀ : ℂ)] at ht
        linarith
      exact ⟨attractingFixedPoint hγinv, hmemU hdist_ξ₀, γ₁⁻¹, hγinv, rfl⟩

/-! ### 2. Milnor–Švarc Quasi-Isometry and Nielsen's Boundary Extension Theorem -/

private theorem exists_orbit_lipschitz_of_cocompact (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : Γ →* Γ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ γ : Γ,
      dist ((φ γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤
        M * dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I + M := by
  classical
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le_of_cocompact Γ
  set S : Set Γ :=
    {s : Γ | dist ((s : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * R + 1}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ {k : Γ | ((k : Γ) • closedBall UpperHalfPlane.I (2 * R + 1) ∩
        closedBall UpperHalfPlane.I (2 * R + 1)).Nonempty} := by
      intro k hk
      exact ⟨(k : PSL(2, ℝ)) • UpperHalfPlane.I,
        ⟨UpperHalfPlane.I, mem_closedBall_self (by positivity), rfl⟩, mem_closedBall.mpr hk⟩
    exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_closedBall UpperHalfPlane.I (2 * R + 1))
      (isCompact_closedBall UpperHalfPlane.I (2 * R + 1))).subset hsub
  set M : ℝ := 1 + ∑ s ∈ hS_fin.toFinset,
    dist ((φ s : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I
  have hM1 : 1 ≤ M := by
    dsimp [M]; linarith [Finset.sum_nonneg (s := hS_fin.toFinset) fun s _ ↦
      dist_nonneg (x := (φ s : PSL(2, ℝ)) • UpperHalfPlane.I) (y := UpperHalfPlane.I)]
  have hM_mem : ∀ s ∈ S, dist ((φ s : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ M := by
    intro s hs
    have hle := Finset.single_le_sum (s := hS_fin.toFinset)
      (f := fun t : Γ ↦ dist ((φ t : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I)
      (fun t _ ↦ dist_nonneg) (hS_fin.mem_toFinset.mpr hs)
    dsimp [M]; linarith
  refine ⟨M, hM1, fun γ ↦ ?_⟩
  set d := dist UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)
  set n : ℕ := ⌊d⌋₊ + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hd_lt_n : d < (n : ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one d
  set g := geodesicBetween UpperHalfPlane.I ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)
  let p : ℕ → ℍ := fun i ↦ geodesicLine g ((i : ℝ) / (n : ℝ) * d)
  have hp0 : p 0 = UpperHalfPlane.I := by
    simp [p, g, geodesicLine_geodesicBetween_zero]
  have hpn : p n = (γ : PSL(2, ℝ)) • UpperHalfPlane.I := by
    simp only [p, div_self hn_pos.ne', one_mul]
    exact geodesicLine_geodesicBetween_dist _ _
  let q : ℕ → Γ := fun i ↦
    if i = 0 then 1
    else if i = n then γ
    else (hcov (p i)).choose
  have hq_dist : ∀ i ≤ n, dist ((q i : PSL(2, ℝ)) • UpperHalfPlane.I) (p i) ≤ R := by
    intro i _
    dsimp only [q]
    split_ifs with h0 hn
    · subst h0; rw [OneMemClass.coe_one, one_smul, hp0, dist_self]; exact hR.le
    · subst hn; rw [hpn, dist_self]; exact hR.le
    · exact (hcov (p i)).choose_spec
  have hstep : ∀ i < n,
      dist ((φ (q i) : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((φ (q (i + 1)) : PSL(2, ℝ)) • UpperHalfPlane.I) ≤ M := by
    intro i hi
    set s : Γ := (q i)⁻¹ * q (i + 1)
    have hs_mem : s ∈ S := by
      change dist (((q i : PSL(2, ℝ))⁻¹ * (q (i + 1) : PSL(2, ℝ))) • UpperHalfPlane.I)
        UpperHalfPlane.I ≤ 2 * R + 1
      rw [mul_smul, ← (isometry_smul ℍ (q i : PSL(2, ℝ))).dist_eq, smul_inv_smul]
      have hpstep : dist (p (i + 1)) (p i) ≤ 1 := by
        dsimp only [p]
        rw [dist_geodesicLine]
        have hsub : ((i + 1 : ℕ) : ℝ) / (n : ℝ) * d - (i : ℝ) / (n : ℝ) * d = d / (n : ℝ) := by
          push_cast; field_simp; ring
        rw [hsub, abs_of_nonneg (div_nonneg dist_nonneg hn_pos.le)]
        exact (div_le_one hn_pos).mpr hd_lt_n.le
      have ht := dist_triangle4 ((q (i + 1) : PSL(2, ℝ)) • UpperHalfPlane.I) (p (i + 1))
        (p i) ((q i : PSL(2, ℝ)) • UpperHalfPlane.I)
      rw [dist_comm (p i)] at ht
      linarith [hq_dist i hi.le, hq_dist (i + 1) hi]
    have heq : dist ((φ (q i) : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((φ (q (i + 1)) : PSL(2, ℝ)) • UpperHalfPlane.I) =
        dist ((φ s : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I := by
      have hs' : φ (q (i + 1)) = φ (q i) * φ s := by
        rw [← map_mul]; congr 1; dsimp [s]; group
      rw [hs', Subgroup.coe_mul, mul_smul, dist_comm,
        ← (isometry_smul ℍ (φ (q i) : PSL(2, ℝ))⁻¹).dist_eq, inv_smul_smul, inv_smul_smul]
    rw [heq]
    exact hM_mem s hs_mem
  have hchain : ∀ m ≤ n,
      dist ((φ (q 0) : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((φ (q m) : PSL(2, ℝ)) • UpperHalfPlane.I) ≤ (m : ℝ) * M := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hstep m hm
      have ht := dist_triangle ((φ (q 0) : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((φ (q m) : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((φ (q (m + 1)) : PSL(2, ℝ)) • UpperHalfPlane.I)
      push_cast; linarith
  have htot := hchain n le_rfl
  have hq0 : q 0 = 1 := by simp [q]
  have hqn : q n = γ := by simp [q, n]
  rw [hq0, hqn, map_one, OneMemClass.coe_one, one_smul, dist_comm] at htot
  have hn_le : (n : ℝ) ≤ d + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le (dist_nonneg (x := UpperHalfPlane.I)
      (y := (γ : PSL(2, ℝ)) • UpperHalfPlane.I))]
  have hcomm : d = dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I := dist_comm _ _
  nlinarith

/-- **Milnor–Švarc quasi-isometry** for an automorphism `φ : MulAut Γ` of a discrete cocompact
Fuchsian group `Γ ≤ PSL(2, ℝ)`: there exists a coarsely `φ`-equivariant quasi-isometry `Φ : ℍ → ℍ`.
-/
theorem exists_equivariant_quasiIsometry_of_cocompact (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) :
    ∃ (L C D : ℝ) (Φ : ℍ → ℍ),
      Metric.IsQuasiIsometry L C Φ ∧
      ∀ (γ : Γ) (z : ℍ), dist (Φ ((γ : PSL(2, ℝ)) • z)) ((φ γ : PSL(2, ℝ)) • Φ z) ≤ D := by
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le_of_cocompact Γ
  obtain ⟨M₁, hM₁, hlip₁⟩ := exists_orbit_lipschitz_of_cocompact Γ φ.toMonoidHom
  obtain ⟨M₂, hM₂, hlip₂⟩ := exists_orbit_lipschitz_of_cocompact Γ φ.symm.toMonoidHom
  set L := max M₁ M₂
  have hL1 : 1 ≤ L := hM₁.trans (le_max_left _ _)
  have hLpos : 0 < L := by linarith
  have hdist_pair : ∀ γ₁ γ₂ : Γ,
      L⁻¹ * dist ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) - 1 ≤
        dist ((φ γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) ((φ γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) ∧
      dist ((φ γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) ((φ γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) ≤
        L * dist ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I)
          ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) + L := by
    intro γ₁ γ₂
    have hrew1 : dist ((φ γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((φ γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) =
        dist ((φ (γ₁⁻¹ * γ₂) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I := by
      calc dist ((φ γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) ((φ γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I)
          = dist ((φ γ₁ : PSL(2, ℝ))⁻¹ • ((φ γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I))
              ((φ γ₁ : PSL(2, ℝ))⁻¹ • ((φ γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I)) :=
            ((isometry_smul ℍ (φ γ₁ : PSL(2, ℝ))⁻¹).dist_eq _ _).symm
        _ = dist ((φ (γ₁⁻¹ * γ₂) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I := by
            rw [inv_smul_smul, ← mul_smul, ← Subgroup.coe_inv, ← Subgroup.coe_mul, ← map_inv,
              ← map_mul, dist_comm]
    have hrew2 : dist ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) =
        dist (((γ₁⁻¹ * γ₂ : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I := by
      calc dist ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I)
          = dist ((γ₁ : PSL(2, ℝ))⁻¹ • ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I))
              ((γ₁ : PSL(2, ℝ))⁻¹ • ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I)) :=
            ((isometry_smul ℍ (γ₁ : PSL(2, ℝ))⁻¹).dist_eq _ _).symm
        _ = dist (((γ₁⁻¹ * γ₂ : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I := by
            rw [inv_smul_smul, ← mul_smul, ← Subgroup.coe_inv, ← Subgroup.coe_mul, dist_comm]
    rw [hrew1, hrew2]
    constructor
    · have h2 := hlip₂ (φ (γ₁⁻¹ * γ₂))
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h2
      have hnn : 0 ≤ dist ((φ (γ₁⁻¹ * γ₂) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I :=
        dist_nonneg
      have hle : dist (((γ₁⁻¹ * γ₂ : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤
          L * dist ((φ (γ₁⁻¹ * γ₂) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I + L :=
        h2.trans (by nlinarith [le_max_right M₁ M₂])
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hLpos.le)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul] at hmul
      linarith
    · have h1 := hlip₁ (γ₁⁻¹ * γ₂)
      have hnn : 0 ≤ dist (((γ₁⁻¹ * γ₂ : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I :=
        dist_nonneg
      exact h1.trans (by nlinarith [le_max_left M₁ M₂])
  let π : ℍ → Γ := fun z ↦ (hcov z).choose
  have hπ : ∀ z : ℍ, dist ((π z : PSL(2, ℝ)) • UpperHalfPlane.I) z ≤ R :=
    fun z ↦ (hcov z).choose_spec
  let Φ : ℍ → ℍ := fun z ↦ (φ (π z) : PSL(2, ℝ)) • UpperHalfPlane.I
  set C := 2 * L * R + L + R + 1
  refine ⟨L, C, 2 * L * R + L, Φ, ?_, ?_⟩
  · refine ⟨⟨hL1, by positivity, fun z₁ z₂ ↦ ⟨?_, ?_⟩⟩, fun w ↦ ?_⟩
    · have h1 := (hdist_pair (π z₁) (π z₂)).1
      have ht := dist_triangle4 z₁ ((π z₁ : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((π z₂ : PSL(2, ℝ)) • UpperHalfPlane.I) z₂
      rw [dist_comm z₁ ((π z₁ : PSL(2, ℝ)) • UpperHalfPlane.I)] at ht
      have hinv_le : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ hL1).trans hL1
      have hlinv : L⁻¹ * (dist z₁ z₂ - 2 * R) ≤
          L⁻¹ * dist ((π z₁ : PSL(2, ℝ)) • UpperHalfPlane.I)
            ((π z₂ : PSL(2, ℝ)) • UpperHalfPlane.I) :=
        mul_le_mul_of_nonneg_left (by linarith [hπ z₁, hπ z₂]) (inv_nonneg.mpr hLpos.le)
      dsimp only [Φ, C]; nlinarith
    · have h2 := (hdist_pair (π z₁) (π z₂)).2
      have ht := dist_triangle4 ((π z₁ : PSL(2, ℝ)) • UpperHalfPlane.I) z₁ z₂
        ((π z₂ : PSL(2, ℝ)) • UpperHalfPlane.I)
      rw [dist_comm z₂] at ht
      dsimp only [Φ, C]; nlinarith [hπ z₁, hπ z₂]
    · obtain ⟨δ, hδ⟩ := hcov w
      set z := ((φ.symm δ : PSL(2, ℝ)) • UpperHalfPlane.I)
      refine ⟨z, ?_⟩
      have h2 := (hdist_pair (π z) (φ.symm δ)).2
      rw [MulEquiv.apply_symm_apply] at h2
      have ht := dist_triangle (Φ z) ((δ : PSL(2, ℝ)) • UpperHalfPlane.I) w
      have hπz := hπ z
      dsimp only [Φ, C] at ht ⊢
      nlinarith
  · intro γ z
    have h2 := (hdist_pair (π ((γ : PSL(2, ℝ)) • z)) (γ * π z)).2
    rw [map_mul, Subgroup.coe_mul, mul_smul] at h2
    have hclose : dist ((π ((γ : PSL(2, ℝ)) • z) : PSL(2, ℝ)) • UpperHalfPlane.I)
        (((γ * π z : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I) ≤ 2 * R := by
      have ht := dist_triangle ((π ((γ : PSL(2, ℝ)) • z) : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((γ : PSL(2, ℝ)) • z) (((γ * π z : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I)
      rw [Subgroup.coe_mul, mul_smul] at ht ⊢
      rw [(isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq, dist_comm z] at ht
      linarith [hπ ((γ : PSL(2, ℝ)) • z), hπ z]
    dsimp only [Φ]
    nlinarith

/-- **Nielsen's Boundary Extension Theorem (`OnePoint ℝ`)**: every automorphism `φ : MulAut Γ` of a
discrete cocompact Fuchsian group `Γ ≤ PSL(2, ℝ)` induces a canonical `φ`-equivariant homeomorphism
`boundaryHomeomorph Γ φ : OnePoint ℝ ≃ₜ OnePoint ℝ`. -/
def boundaryHomeomorph (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) :
    OnePoint ℝ ≃ₜ OnePoint ℝ :=
  let h := exists_equivariant_quasiIsometry_of_cocompact Γ φ
  boundaryHomeomorphOfQI h.choose_spec.choose_spec.choose_spec.choose_spec.1

/-- `boundaryHomeomorph Γ φ` is `φ`-equivariant on `OnePoint ℝ`. -/
theorem boundaryHomeomorph_smul (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) (γ : Γ) (ξ : OnePoint ℝ) :
    boundaryHomeomorph Γ φ ((γ : PSL(2, ℝ)) • ξ) =
      (φ γ : PSL(2, ℝ)) • boundaryHomeomorph Γ φ ξ := by
  let h := exists_equivariant_quasiIsometry_of_cocompact Γ φ
  have hΦ := h.choose_spec.choose_spec.choose_spec.choose_spec.1
  have heq := h.choose_spec.choose_spec.choose_spec.choose_spec.2
  change boundaryHomeomorphOfQI hΦ ((γ : PSL(2, ℝ)) • ξ) =
    (φ γ : PSL(2, ℝ)) • boundaryHomeomorphOfQI hΦ ξ
  rw [boundaryHomeomorphOfQI_apply, boundaryHomeomorphOfQI_apply,
    ← boundaryMapOfQI_smul (γ : PSL(2, ℝ)) ξ, ← boundaryMapOfQI_comp,
    ← boundaryMapOfQI_smul (φ γ : PSL(2, ℝ)), ← boundaryMapOfQI_comp]
  exact congrFun (boundaryMapOfQI_congr_bounded
    (hΦ.1.comp (isometry_smul ℍ (γ : PSL(2, ℝ))).isQuasiIsometricEmbedding)
    ((isometry_smul ℍ (φ γ : PSL(2, ℝ))).isQuasiIsometricEmbedding.comp hΦ.1)
    (heq γ)) ξ

/-- Any automorphism of a discrete cocompact Fuchsian group preserves hyperbolicity. -/
theorem isHyperbolic_map_of_cocompact (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) {γ : Γ}
    (hγ : IsHyperbolic (γ : PSL(2, ℝ))) : IsHyperbolic (φ γ : PSL(2, ℝ)) := by
  rw [isHyperbolic_iff_not_isOfFinOrder_of_cocompact Γ (φ γ).property]
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn, hpow⟩ := hfin
  have hpow_Γ : (φ γ) ^ n = 1 := Subtype.ext (by simpa using hpow)
  have hpow_γ : γ ^ n = 1 := by
    apply φ.injective
    rw [map_pow, map_one, hpow_Γ]
  exact not_isOfFinOrder_of_isHyperbolic hγ
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg Subtype.val hpow_γ⟩)

/-- Any continuous injective `φ`-equivariant map `OnePoint ℝ → OnePoint ℝ` sends the attracting
fixed point of every hyperbolic `γ ∈ Γ` to the attracting fixed point of `φ γ`. -/
theorem eq_attractingFixedPoint_of_continuous_injective_equivariant (Γ : Subgroup PSL(2, ℝ))
    (φ : MulAut Γ) {f : OnePoint ℝ → OnePoint ℝ} (hf_cont : Continuous f)
    (hf_inj : Function.Injective f)
    (hf_eq : ∀ (γ : Γ) (ξ : OnePoint ℝ), f ((γ : PSL(2, ℝ)) • ξ) = (φ γ : PSL(2, ℝ)) • f ξ)
    {γ : Γ} (hγ : IsHyperbolic (γ : PSL(2, ℝ))) (hφγ : IsHyperbolic (φ γ : PSL(2, ℝ))) :
    f (attractingFixedPoint hγ) = attractingFixedPoint hφγ := by
  have hex : ∃ ξ : OnePoint ℝ, ξ ≠ repellingFixedPoint hγ ∧ f ξ ≠ repellingFixedPoint hφγ := by
    have hinf :
        ({repellingFixedPoint hγ} ∪ f ⁻¹' {repellingFixedPoint hφγ} : Set (OnePoint ℝ)).Finite :=
      (finite_singleton _).union ((finite_singleton _).preimage hf_inj.injOn)
    have hne : ({repellingFixedPoint hγ} ∪ f ⁻¹' {repellingFixedPoint hφγ} : Set (OnePoint ℝ)) ≠
        Set.univ := fun h ↦ Set.infinite_univ (h ▸ hinf)
    obtain ⟨ξ, hξ⟩ := Set.nonempty_compl.mpr hne
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, mem_preimage, not_or] at hξ
    exact ⟨ξ, hξ.1, hξ.2⟩
  obtain ⟨ξ, hξ1, hξ2⟩ := hex
  have hlim1 : Tendsto (fun n : ℕ ↦ f (((γ : PSL(2, ℝ)) ^ n) • ξ)) atTop
      (𝓝 (f (attractingFixedPoint hγ))) :=
    hf_cont.continuousAt.tendsto.comp (tendsto_pow_smul_attractingFixedPoint hγ hξ1)
  have hpow_eq : ∀ n : ℕ, f (((γ : PSL(2, ℝ)) ^ n) • ξ) = ((φ γ : PSL(2, ℝ)) ^ n) • f ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hf_eq, ih, pow_succ', mul_smul]
  have hlim2 : Tendsto (fun n : ℕ ↦ f (((γ : PSL(2, ℝ)) ^ n) • ξ)) atTop
      (𝓝 (attractingFixedPoint hφγ)) :=
    (tendsto_pow_smul_attractingFixedPoint hφγ hξ2).congr fun n ↦ (hpow_eq n).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Uniqueness in Nielsen's Boundary Extension Theorem**: `boundaryHomeomorph Γ φ` is the unique
continuous injective `φ`-equivariant map `OnePoint ℝ → OnePoint ℝ`. -/
theorem boundaryHomeomorph_unique (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ)
    {f : OnePoint ℝ → OnePoint ℝ} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hf_eq : ∀ (γ : Γ) (ξ : OnePoint ℝ), f ((γ : PSL(2, ℝ)) • ξ) = (φ γ : PSL(2, ℝ)) • f ξ) :
    f = boundaryHomeomorph Γ φ := by
  funext ξ
  have hcl : IsClosed {η : OnePoint ℝ | f η = boundaryHomeomorph Γ φ η} :=
    isClosed_eq hf_cont (boundaryHomeomorph Γ φ).continuous
  have hsub : {η : OnePoint ℝ | ∃ (γ : Γ) (hγ : IsHyperbolic (γ : PSL(2, ℝ))),
      η = attractingFixedPoint hγ} ⊆
      {η : OnePoint ℝ | f η = boundaryHomeomorph Γ φ η} := by
    rintro η ⟨γ, hγ, rfl⟩
    have hφγ := isHyperbolic_map_of_cocompact Γ φ hγ
    change f (attractingFixedPoint hγ) = boundaryHomeomorph Γ φ (attractingFixedPoint hγ)
    rw [eq_attractingFixedPoint_of_continuous_injective_equivariant Γ φ hf_cont hf_inj hf_eq hγ
        hφγ,
      eq_attractingFixedPoint_of_continuous_injective_equivariant Γ φ
        (boundaryHomeomorph Γ φ).continuous (boundaryHomeomorph Γ φ).injective
        (boundaryHomeomorph_smul Γ φ) hγ hφγ]
  have hmem : ξ ∈ closure {η : OnePoint ℝ | ∃ (γ : Γ) (hγ : IsHyperbolic (γ : PSL(2, ℝ))),
      η = attractingFixedPoint hγ} :=
    dense_attractingFixedPoints_of_cocompact Γ ξ
  exact hcl.closure_subset_iff.mpr hsub hmem

/-- `boundaryHomeomorph Γ φ` maps attracting fixed points of hyperbolic elements of `Γ` to
attracting fixed points of their `φ`-images. -/
theorem boundaryHomeomorph_attractingFixedPoint (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) {γ : Γ}
    (hγ : IsHyperbolic (γ : PSL(2, ℝ))) (hφγ : IsHyperbolic (φ γ : PSL(2, ℝ))) :
    boundaryHomeomorph Γ φ (attractingFixedPoint hγ) = attractingFixedPoint hφγ :=
  eq_attractingFixedPoint_of_continuous_injective_equivariant Γ φ
    (boundaryHomeomorph Γ φ).continuous (boundaryHomeomorph Γ φ).injective
    (boundaryHomeomorph_smul Γ φ) hγ hφγ

private theorem attractingFixedPoint_congr {g₁ g₂ : PSL(2, ℝ)} (heq : g₁ = g₂)
    (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂) :
    attractingFixedPoint h₁ = attractingFixedPoint h₂ := by
  subst heq; rfl

/-- `boundaryHomeomorph Γ φ` maps repelling fixed points of hyperbolic elements of `Γ` to
repelling fixed points of their `φ`-images. -/
theorem boundaryHomeomorph_repellingFixedPoint (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) {γ : Γ}
    (hγ : IsHyperbolic (γ : PSL(2, ℝ))) (hφγ : IsHyperbolic (φ γ : PSL(2, ℝ))) :
    boundaryHomeomorph Γ φ (repellingFixedPoint hγ) = repellingFixedPoint hφγ := by
  rw [← attractingFixedPoint_inv hγ, ← attractingFixedPoint_inv hφγ]
  have hγi : IsHyperbolic ((γ⁻¹ : Γ) : PSL(2, ℝ)) := by
    rw [Subgroup.coe_inv]; exact isHyperbolic_inv_iff.mpr hγ
  have hφγi : IsHyperbolic ((φ γ⁻¹ : Γ) : PSL(2, ℝ)) := by
    rw [map_inv, Subgroup.coe_inv]; exact isHyperbolic_inv_iff.mpr hφγ
  rw [attractingFixedPoint_congr (by rw [Subgroup.coe_inv]) (isHyperbolic_inv_iff.mpr hγ) hγi,
    attractingFixedPoint_congr (by rw [map_inv, Subgroup.coe_inv])
      (isHyperbolic_inv_iff.mpr hφγ) hφγi]
  exact boundaryHomeomorph_attractingFixedPoint Γ φ hγi hφγi

/-- Functoriality at the identity automorphism: `boundaryHomeomorph Γ 1 = Homeomorph.refl _`. -/
theorem boundaryHomeomorph_one (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    boundaryHomeomorph Γ 1 = Homeomorph.refl (OnePoint ℝ) := by
  ext ξ
  exact (congrFun (boundaryHomeomorph_unique Γ 1 continuous_id Function.injective_id
    fun _ _ ↦ rfl) ξ).symm

/-- Functoriality under composition of automorphisms. -/
theorem boundaryHomeomorph_mul (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ ψ : MulAut Γ) :
    boundaryHomeomorph Γ (φ * ψ) =
      (boundaryHomeomorph Γ ψ).trans (boundaryHomeomorph Γ φ) := by
  ext ξ
  have h := boundaryHomeomorph_unique Γ (φ * ψ)
    ((boundaryHomeomorph Γ ψ).trans (boundaryHomeomorph Γ φ)).continuous
    ((boundaryHomeomorph Γ ψ).trans (boundaryHomeomorph Γ φ)).injective
    (fun γ η ↦ by
      simp only [Homeomorph.trans_apply, MulAut.mul_apply, boundaryHomeomorph_smul])
  exact (congrFun h ξ).symm

/-- Functoriality under inverses of automorphisms. -/
theorem boundaryHomeomorph_inv (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) :
    boundaryHomeomorph Γ φ⁻¹ = (boundaryHomeomorph Γ φ).symm := by
  ext ξ
  have h := boundaryHomeomorph_unique Γ φ⁻¹ (boundaryHomeomorph Γ φ).symm.continuous
    (boundaryHomeomorph Γ φ).symm.injective
    (fun γ η ↦ by
      apply (boundaryHomeomorph Γ φ).injective
      rw [Homeomorph.apply_symm_apply, boundaryHomeomorph_smul, Homeomorph.apply_symm_apply,
        MulAut.apply_inv_self])
  exact (congrFun h ξ).symm

/-- **Nielsen's Boundary Extension Theorem on `Circle`**: the conjugate of `boundaryHomeomorph Γ φ`
by the canonical Cayley homeomorphism `cayleyBoundary : OnePoint ℝ ≃ₜ Circle`. -/
def boundaryCircleHomeomorph (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) :
    Circle ≃ₜ Circle :=
  cayleyBoundary.symm.trans ((boundaryHomeomorph Γ φ).trans cayleyBoundary)

/-- Definitional unfolding of `boundaryCircleHomeomorph`. -/
theorem boundaryCircleHomeomorph_def (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) :
    boundaryCircleHomeomorph Γ φ =
      cayleyBoundary.symm.trans ((boundaryHomeomorph Γ φ).trans cayleyBoundary) := (rfl)

/-- Equivariance of `boundaryCircleHomeomorph` under the Cayley-conjugated `Γ`-action on `Circle`.
-/
theorem boundaryCircleHomeomorph_cayley_smul (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) (γ : Γ) (ξ : OnePoint ℝ) :
    boundaryCircleHomeomorph Γ φ (cayleyBoundary ((γ : PSL(2, ℝ)) • ξ)) =
      cayleyBoundary ((φ γ : PSL(2, ℝ)) • boundaryHomeomorph Γ φ ξ) := by
  rw [boundaryCircleHomeomorph_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply, boundaryHomeomorph_smul]

/-- Functoriality of `boundaryCircleHomeomorph` at the identity automorphism. -/
theorem boundaryCircleHomeomorph_one (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    boundaryCircleHomeomorph Γ 1 = Homeomorph.refl Circle := by
  ext u
  simp [boundaryCircleHomeomorph_def, boundaryHomeomorph_one]

/-- Functoriality of `boundaryCircleHomeomorph` under composition of automorphisms. -/
theorem boundaryCircleHomeomorph_mul (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ ψ : MulAut Γ) :
    boundaryCircleHomeomorph Γ (φ * ψ) =
      (boundaryCircleHomeomorph Γ ψ).trans (boundaryCircleHomeomorph Γ φ) := by
  ext u
  simp [boundaryCircleHomeomorph_def, boundaryHomeomorph_mul]

/-- Functoriality of `boundaryCircleHomeomorph` under inverses of automorphisms. -/
theorem boundaryCircleHomeomorph_inv (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (φ : MulAut Γ) :
    boundaryCircleHomeomorph Γ φ⁻¹ = (boundaryCircleHomeomorph Γ φ).symm := by
  ext u
  simp [boundaryCircleHomeomorph_def, boundaryHomeomorph_inv]

end TauCeti.UpperHalfPlane

end
