module

public import PaperLib.Analysis.Matrix.LyapunovInertia
public import PaperLib.Analysis.Matrix.StrohIntegral

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Velocity-Dependent Surface Impedance Smoothness, Lyapunov Derivative, and Secular Roots

This module develops the Fu–Mielke velocity-dependent surface impedance theory for the shifted
Stroh family `(X, Y - k² v² I, Z)` under standard Lean axioms:

1. **Real-root-free pencil criterion**: for symmetric positive-definite `X` and symmetric `Y`,
   uniform positive definiteness `∀ θ, (strohFamilyT X Y Z θ).PosDef` is equivalent to
   nonvanishing of `det (r² X + r (Z + Zᵀ) + Y)` for every real `r ∈ ℝ`.
2. **Smoothness and open-neighborhood persistence**: positivity of `strohFamilyT` at velocity
   `v₀` persists on a closed neighborhood `|v - v₀| ≤ δ` (`δ > 0`), and the Barnett–Lothe
   matrices `H_v`, `S_v`, the surface impedance matrix `M_v`, and the surface decay matrix `E_v`
   are differentiable (hence continuous) functions of `v`.
3. **Lyapunov derivative and strict Loewner monotonicity**: differentiating the algebraic Riccati
   identity with respect to `v` yields Hermitian `M_v'` solving the continuous-time Lyapunov
   equation `E_vᴴ * M_v' + M_v' * E_v = -(2 k² v) I`, forcing `M_0' = 0`, `(-M_v').PosDef` for
   `v > 0` and `k ≠ 0`, and strict Loewner decrease `(M_{v₁} - M_{v₂}).PosDef` for `0 ≤ v₁ < v₂`.
4. **Three-dimensional secular-equation root theory**: combining strict Loewner decrease with
   three-dimensional positive-real-part Hermitian inertia yields uniqueness and an exact
   existence-and-uniqueness criterion for subsonic roots of `det M_v = 0`, illustrated on an
   explicit coupled `3 × 3` witness with subsonic root `v = √3 / 2 ∈ (0, 1)`.

## Main declarations

- **Real-root-free pencil criterion and real part**:
  `Matrix.strohFamilyT_posDef_iff_det_pencil_ne_zero`, `Matrix.surfaceImpedanceMatrix_map_re`,
  and `Matrix.surfaceImpedanceMatrix_map_re_posDef`.
- **Open-neighborhood persistence and differentiability**:
  `Matrix.exists_pos_strohFamilyT_posDef_sub_smul_one`,
  `Matrix.hasDerivAt_fuMielkeH_sub_smul_one`, `Matrix.hasDerivAt_fuMielkeS_sub_smul_one`,
  `Matrix.differentiableAt_surfaceImpedanceMatrix_sub_smul_one`,
  `Matrix.hasDerivAt_surfaceImpedanceMatrix_sub_smul_one`,
  `Matrix.differentiableAt_surfaceDecayMatrix_sub_smul_one`,
  `Matrix.hasDerivAt_surfaceDecayMatrix_sub_smul_one`, and
  `Matrix.continuousOn_surfaceImpedanceMatrix_sub_smul_one`.
- **Lyapunov derivative and strict Loewner monotonicity**:
  `Matrix.hasDerivAt_surfaceImpedanceMatrix_lyapunov`, `Matrix.deriv_surfaceImpedanceMatrix_zero`,
  `Matrix.deriv_surfaceImpedanceMatrix_neg_posDef`, and `Matrix.surfaceImpedanceMatrix_sub_posDef`.
- **Three-dimensional secular roots**:
  `Matrix.surfaceImpedanceMatrix_det_eq_zero_unique_fin3` and
  `Matrix.existsUnique_surfaceImpedanceMatrix_det_eq_zero_fin3`.

## References

* Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, *Rayleigh waves in
  isotropic elastic materials with micro-voids*, arXiv:2309.16147 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Matrix

/-! ### 1. Real-Root-Free Quadratic Pencil Criterion -/

section PencilCriterion

private lemma continuous_eigenvalues₀ {α n : Type*} [TopologicalSpace α] [Fintype n]
    [DecidableEq n] {M : α → Matrix n n ℝ} (hcont : Continuous M)
    (hM : ∀ a, (M a).IsHermitian) (k : Fin (Fintype.card n)) :
    Continuous (fun a ↦ (hM a).eigenvalues₀ k) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let ε : α → ℝ := fun a ↦ ∑ i : n, ∑ j : n, ‖M a i j - M a₀ i j‖
  have hε_cont : Continuous ε :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((hcont.matrix_elem i j).sub continuous_const).norm
  have hε_zero : ε a₀ = 0 := by simp [ε]
  have hbound : ∀ a, ‖(hM a).eigenvalues₀ k - (hM a₀).eigenvalues₀ k‖ ≤
      (Fintype.card n : ℝ) * ε a := fun a ↦ by
    rw [Real.norm_eq_abs]
    refine (hM a).abs_eigenvalues₀_sub_le_of_entry_le (hM a₀) (fun i₀ j₀ ↦ ?_) k
    calc ‖M a i₀ j₀ - M a₀ i₀ j₀‖
        ≤ ∑ j : n, ‖M a i₀ j - M a₀ i₀ j‖ :=
          Finset.single_le_sum (f := fun j : n ↦ ‖M a i₀ j - M a₀ i₀ j‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j₀)
      _ ≤ ε a :=
          Finset.single_le_sum (f := fun i : n ↦ ∑ j : n, ‖M a i j - M a₀ i j‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hlim : Filter.Tendsto (fun t ↦ (Fintype.card n : ℝ) * ε t) (nhds a₀)
      (nhds ((Fintype.card n : ℝ) * ε a₀)) :=
    tendsto_const_nhds.mul hε_cont.continuousAt
  simpa [hε_zero] using hlim

private lemma posDef_iff_eigenvalues₀_last_pos {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.PosDef ↔
      0 < hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let lastIdx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [hA.posDef_iff_eigenvalues_pos]
  constructor
  · intro h
    have hi := h (e lastIdx)
    simpa [Matrix.IsHermitian.eigenvalues, e] using hi
  · intro hpos i
    have hk : e.symm i ≤ lastIdx := Fin.le_def.mpr (Nat.le_sub_one_of_lt (e.symm i).isLt)
    have hle := hA.eigenvalues₀_antitone hk
    have heq : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := rfl
    linarith

private lemma det_eq_zero_of_eigenvalues₀_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {k : Fin (Fintype.card n)}
    (hk : hA.eigenvalues₀ k = 0) : A.det = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hA.det_eq_prod_eigenvalues]
  refine Finset.prod_eq_zero (Finset.mem_univ (e k)) ?_
  simp [Matrix.IsHermitian.eigenvalues, e, hk]

/-- When `X` is symmetric positive definite and `Y` is symmetric, positive definiteness of
`strohFamilyT X Y Z θ` for all `θ ∈ ℝ` is equivalent to nonvanishing of
`det (r² X + r (Z + Zᵀ) + Y)` for every real `r ∈ ℝ`. -/
theorem strohFamilyT_posDef_iff_det_pencil_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.IsSymm) :
    (∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) ↔
      ∀ r : ℝ, ((r ^ 2) • X + r • (Z + Zᵀ) + Y).det ≠ 0 := by
  rw [strohFamilyT_posDef_iff_pencil_posDef]
  constructor
  · rintro ⟨_, _, hP⟩ r
    exact (hP r).det_pos.ne'
  · intro hdet
    suffices hP : ∀ r : ℝ, ((r ^ 2) • X + r • (Z + Zᵀ) + Y).PosDef by
      refine ⟨hX, ?_, hP⟩
      simpa using hP 0
    have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
    have hZZT_symm : (Z + Zᵀ).IsSymm := by
      rw [IsSymm, transpose_add, transpose_transpose, add_comm]
    let P : ℝ → Matrix n n ℝ := fun r ↦ (r ^ 2) • X + r • (Z + Zᵀ) + Y
    have hP_herm : ∀ r, (P r).IsHermitian := fun r ↦ by
      rw [isHermitian_iff_isSymm]
      exact ((hX_symm.smul (r ^ 2)).add (hZZT_symm.smul r)).add hY
    rcases isEmpty_or_nonempty n with hEmpty | hNonempty
    · intro r
      exact PosDef.of_dotProduct_mulVec_pos (hP_herm r) fun x hx ↦
        (hx (Subsingleton.elim x 0)).elim
    · let lastIdx : Fin (Fintype.card n) :=
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let Q : ℝ → Matrix n n ℝ := fun s ↦ X + s • (Z + Zᵀ) + (s ^ 2) • Y
      have hQ_cont : Continuous Q := by fun_prop
      have hQ_herm : ∀ s, (Q s).IsHermitian := fun s ↦ by
        rw [isHermitian_iff_isSymm]
        exact (hX_symm.add (hZZT_symm.smul s)).add (hY.smul (s ^ 2))
      have hQ_eig_cont : Continuous (fun s ↦ (hQ_herm s).eigenvalues₀ lastIdx) :=
        continuous_eigenvalues₀ hQ_cont hQ_herm lastIdx
      have hQ0_pos : 0 < (hQ_herm 0).eigenvalues₀ lastIdx := by
        rw [← posDef_iff_eigenvalues₀_last_pos (hQ_herm 0)]
        simpa [Q] using hX
      have hnhds : ∀ᶠ s in nhds (0 : ℝ), 0 < (hQ_herm s).eigenvalues₀ lastIdx :=
        hQ_eig_cont.continuousAt.eventually (Ioi_mem_nhds hQ0_pos)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
      let s₀ : ℝ := δ / 2
      have hs₀_pos : 0 < s₀ := half_pos hδ_pos
      have hs₀_pd : (Q s₀).PosDef := by
        rw [posDef_iff_eigenvalues₀_last_pos (hQ_herm s₀)]
        refine hδ ?_
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
        exact half_lt_self hδ_pos
      let R : ℝ := s₀⁻¹
      have hR_pos : 0 < R := inv_pos.mpr hs₀_pos
      have hPR_eq : P R = (R ^ 2) • Q s₀ := by
        ext i j
        simp only [P, Q, R, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hsR : s₀⁻¹ * s₀ = 1 := inv_mul_cancel₀ hs₀_pos.ne'
        calc s₀⁻¹ ^ 2 * X i j + s₀⁻¹ * (Z i j + Zᵀ i j) + Y i j
            = s₀⁻¹ ^ 2 * X i j + s₀⁻¹ ^ 2 * (s₀ * (Z i j + Zᵀ i j)) +
                s₀⁻¹ ^ 2 * (s₀ ^ 2 * Y i j) := by
              congr 1
              · congr 1
                calc s₀⁻¹ * (Z i j + Zᵀ i j) = s₀⁻¹ * 1 * (Z i j + Zᵀ i j) := by ring
                  _ = s₀⁻¹ * (s₀⁻¹ * s₀) * (Z i j + Zᵀ i j) := by rw [hsR]
                  _ = s₀⁻¹ ^ 2 * (s₀ * (Z i j + Zᵀ i j)) := by ring
              · calc Y i j = (s₀⁻¹ * s₀) ^ 2 * Y i j := by rw [hsR]; ring
                  _ = s₀⁻¹ ^ 2 * (s₀ ^ 2 * Y i j) := by ring
          _ = s₀⁻¹ ^ 2 * (X i j + s₀ * (Z i j + Zᵀ i j) + s₀ ^ 2 * Y i j) := by ring
      have hPR_pd : (P R).PosDef := by
        rw [hPR_eq]
        exact hs₀_pd.smul (sq_pos_of_pos hR_pos)
      have hPR_eig_pos : 0 < (hP_herm R).eigenvalues₀ lastIdx :=
        (posDef_iff_eigenvalues₀_last_pos (hP_herm R)).mp hPR_pd
      have hP_cont : Continuous P := by fun_prop
      have hP_eig_cont : Continuous (fun r ↦ (hP_herm r).eigenvalues₀ lastIdx) :=
        continuous_eigenvalues₀ hP_cont hP_herm lastIdx
      intro r₀
      rw [posDef_iff_eigenvalues₀_last_pos (hP_herm r₀)]
      by_contra hle
      push Not at hle
      have h0_mem : (0 : ℝ) ∈ Set.uIcc ((hP_herm r₀).eigenvalues₀ lastIdx)
          ((hP_herm R).eigenvalues₀ lastIdx) :=
        Set.mem_uIcc.mpr (Or.inl ⟨hle, hPR_eig_pos.le⟩)
      obtain ⟨r₁, _, hr₁⟩ :=
        intermediate_value_uIcc hP_eig_cont.continuousOn h0_mem
      exact hdet r₁ (det_eq_zero_of_eigenvalues₀_eq_zero (hP_herm r₁) hr₁)

end PencilCriterion

/-! ### 2. Real Part, Persistence, and Smoothness of the Velocity-Shifted Family -/

section Smoothness

/-- The entrywise real part of `surfaceImpedanceMatrix X Y Z` is `(fuMielkeH X Y Z)⁻¹`. -/
@[simp]
theorem surfaceImpedanceMatrix_map_re {n : Type*} [Fintype n] [DecidableEq n]
    (X Y Z : Matrix n n ℝ) :
    (surfaceImpedanceMatrix X Y Z).map Complex.re = (fuMielkeH X Y Z)⁻¹ := by
  ext i j
  rw [surfaceImpedanceMatrix_def]
  simp

/-- When `T(θ) ≻ 0` for all `θ ∈ ℝ`, the entrywise real part of `surfaceImpedanceMatrix X Y Z`
is positive definite. -/
theorem surfaceImpedanceMatrix_map_re_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    ((surfaceImpedanceMatrix X Y Z).map Complex.re).PosDef := by
  rw [surfaceImpedanceMatrix_map_re]
  exact (fuMielkeH_posDef hT).inv

private lemma strohFamilyT_sub_smul_one {n : Type*} [DecidableEq n]
    (X Y Z : Matrix n n ℝ) (c θ : ℝ) :
    strohFamilyT X (Y - c • 1) Z θ =
      strohFamilyT X Y Z θ - (c * Real.sin θ ^ 2) • 1 := by
  ext i j
  simp only [strohFamilyT_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

private lemma strohFamilyR_sub_smul_one {n : Type*} [DecidableEq n]
    (X Y Z : Matrix n n ℝ) (c θ : ℝ) :
    strohFamilyR X (Y - c • 1) Z θ =
      strohFamilyR X Y Z θ + (c * (Real.sin θ * Real.cos θ)) • 1 := by
  ext i j
  simp only [strohFamilyR_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Uniform positive definiteness of `strohFamilyT X (Y - k² v₀² I) Z θ` persists on a closed
two-sided velocity neighborhood `|v - v₀| ≤ δ` with `δ > 0`. -/
theorem exists_pos_strohFamilyT_posDef_sub_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} {k v₀ : ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    ∃ δ > 0, ∀ v : ℝ, |v - v₀| ≤ δ →
      ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ).PosDef := by
  have := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · refine ⟨1, zero_lt_one, fun v _ θ ↦ ?_⟩
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ (hx (Subsingleton.elim x 0)).elim
    ext i
    exact (hEmpty.false i).elim
  · have hX : X.PosDef := by simpa using hT 0
    have hYv₀ : (Y - (k ^ 2 * v₀ ^ 2) • 1).PosDef := by
      simpa [strohFamilyT_def] using hT (Real.pi / 2)
    have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
    have hY_symm : Y.IsSymm := by
      have h1 : (Y - (k ^ 2 * v₀ ^ 2) • (1 : Matrix n n ℝ)).IsSymm :=
        isHermitian_iff_isSymm.mp hYv₀.isHermitian
      have h2 : Y = (Y - (k ^ 2 * v₀ ^ 2) • 1) + (k ^ 2 * v₀ ^ 2) • 1 :=
        (sub_add_cancel _ _).symm
      rw [h2]
      exact h1.add (isSymm_one.smul _)
    have hZZT_symm : (Z + Zᵀ).IsSymm := by
      rw [IsSymm, transpose_add, transpose_transpose, add_comm]
    let A : ℝ × ℝ → Matrix n n ℝ :=
      fun p ↦ strohFamilyT X (Y - (k ^ 2 * p.1 ^ 2) • 1) Z p.2
    have hA_cont : Continuous A := by
      have hA_eq : A = fun p ↦ (Real.cos p.2 ^ 2) • X - (Real.sin p.2 * Real.cos p.2) • (Z + Zᵀ) +
          (Real.sin p.2 ^ 2) • (Y - (k ^ 2 * p.1 ^ 2) • 1) := by
        ext p i j; simp [A, strohFamilyT_def]
      rw [hA_eq]
      fun_prop
    have hA_herm : ∀ p, (A p).IsHermitian := fun p ↦ by
      rw [isHermitian_iff_isSymm]
      dsimp only [A]
      rw [strohFamilyT_def]
      exact ((hX_symm.smul _).sub (hZZT_symm.smul _)).add
        ((hY_symm.sub (isSymm_one.smul _)).smul _)
    let lastIdx : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let g : ℝ × ℝ → ℝ := fun p ↦ (hA_herm p).eigenvalues₀ lastIdx
    have hg_cont : Continuous g := continuous_eigenvalues₀ hA_cont hA_herm lastIdx
    have hIcc_ne : (Set.Icc (0 : ℝ) Real.pi).Nonempty := ⟨0, Set.left_mem_Icc.mpr Real.pi_pos.le⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
      (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hm_pos : 0 < g (v₀, θ₀) :=
      (posDef_iff_eigenvalues₀_last_pos (hA_herm (v₀, θ₀))).mp (hT θ₀)
    let K : Set (ℝ × ℝ) := Set.Icc (v₀ - 1) (v₀ + 1) ×ˢ Set.Icc 0 Real.pi
    have huc : UniformContinuousOn g K :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont.continuousOn
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (g (v₀, θ₀) / 2)
      (half_pos hm_pos)
    let δ : ℝ := min (1 / 2) (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₁_pos)
    refine ⟨δ, hδ_pos, fun v hv θ ↦ ?_⟩
    have hper : Function.Periodic (strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z) Real.pi :=
      strohFamilyT_add_pi X (Y - (k ^ 2 * v ^ 2) • 1) Z
    let m : ℤ := ⌊θ / Real.pi⌋
    let θ' : ℝ := θ - m * Real.pi
    have hθ'_mem : θ' ∈ Set.Icc 0 Real.pi := by
      have h1 : (m : ℝ) * Real.pi ≤ θ :=
        (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ / Real.pi))
      have h2 : θ < ((m : ℝ) + 1) * Real.pi :=
        (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi))
      exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
    have hper_eq : strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ = A (v, θ') := by
      have hsub := hper.sub_zsmul_eq (x := θ) m
      simpa [θ', A, zsmul_eq_mul] using hsub.symm
    rw [hper_eq, posDef_iff_eigenvalues₀_last_pos (hA_herm (v, θ'))]
    have hv_mem : v ∈ Set.Icc (v₀ - 1) (v₀ + 1) := by
      have hv1 : |v - v₀| ≤ 1 / 2 := hv.trans (min_le_left _ _)
      rw [abs_le] at hv1
      exact ⟨by linarith, by linarith⟩
    have hv₀_mem : v₀ ∈ Set.Icc (v₀ - 1) (v₀ + 1) := ⟨by linarith, by linarith⟩
    have hdist_lt : dist (v, θ') (v₀, θ') < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact lt_of_le_of_lt (hv.trans (min_le_right _ _)) (half_lt_self hδ₁_pos)
    have hclose := hδ₁ (v, θ') ⟨hv_mem, hθ'_mem⟩ (v₀, θ') ⟨hv₀_mem, hθ'_mem⟩ hdist_lt
    rw [Real.dist_eq, abs_lt] at hclose
    have hmin_θ' : g (v₀, θ₀) ≤ g (v₀, θ') := hθ₀_min hθ'_mem
    change 0 < g (v, θ')
    linarith

private noncomputable def matrixEntryCLM (R : Type*) {m p : Type*} [TopologicalSpace R]
    [AddCommGroup R] [Module ℝ R] (i : m) (j : p) :
    Matrix m p R →L[ℝ] R where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem i j

private noncomputable def matrixOfPiCLM (R m p : Type*) [TopologicalSpace R]
    [AddCommGroup R] [Module ℝ R] :
    (m → p → R) →L[ℝ] Matrix m p R where
  toFun := Matrix.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_matrix fun i j ↦ continuous_apply_apply i j

private lemma hasDerivAt_matrix_iff {R m p : Type*} [TopologicalSpace R] [AddCommGroup R]
    [Module ℝ R] [ContinuousSMul ℝ R]
    {A : ℝ → Matrix m p R} {A' : Matrix m p R} {t : ℝ} :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  constructor
  · intro h i j
    refine ((matrixEntryCLM R i j).isBigOTVS_fun_comp.trans_isLittleOTVS h).congr_left
      fun q ↦ rfl
  · intro h
    have hpi : (fun q : ℝ × ℝ ↦ fun i j ↦ A q.1 i j - A q.2 i j - (q.1 - q.2) • A' i j) =o[ℝ;
        nhds t ×ˢ pure t] fun q ↦ q.1 - q.2 :=
      Asymptotics.IsLittleOTVS.pi fun i ↦ Asymptotics.IsLittleOTVS.pi fun j ↦ h i j
    refine ((matrixOfPiCLM R m p).isBigOTVS_fun_comp.trans_isLittleOTVS hpi).congr_left
      fun q ↦ ?_
    ext i j
    rfl

private lemma hasDerivAt_matrix_const {R m p : Type*} [NormedField R] [NormedSpace ℝ R]
    (t : ℝ) (C : Matrix m p R) : HasDerivAt (fun _ : ℝ ↦ C) 0 t := by
  rw [hasDerivAt_matrix_iff]; intro i j
  exact hasDerivAt_const t (C i j)

private lemma hasDerivAt_matrix_add {R m p : Type*} [NormedField R] [NormedSpace ℝ R]
    {A B : ℝ → Matrix m p R} {A' B' : Matrix m p R} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s + B s) (A' + B') t := by
  rw [hasDerivAt_matrix_iff]; intro i j
  exact (hasDerivAt_matrix_iff.mp hA i j).add (hasDerivAt_matrix_iff.mp hB i j)

private lemma hasDerivAt_matrix_sub {R m p : Type*} [NormedField R] [NormedSpace ℝ R]
    {A B : ℝ → Matrix m p R} {A' B' : Matrix m p R} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s - B s) (A' - B') t := by
  rw [hasDerivAt_matrix_iff]; intro i j
  exact (hasDerivAt_matrix_iff.mp hA i j).sub (hasDerivAt_matrix_iff.mp hB i j)

private lemma hasDerivAt_matrix_smul_const {R m p : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    {c : ℝ → R} {c' : R} {t : ℝ} (hc : HasDerivAt c c' t) (C : Matrix m p R) :
    HasDerivAt (fun s ↦ c s • C) (c' • C) t := by
  rw [hasDerivAt_matrix_iff]; intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hc.mul_const (C i j)

private lemma hasDerivAt_matrix_congr_unique {R m p : Type*} [NormedField R] [NormedSpace ℝ R]
    {A B : ℝ → Matrix m p R} {A' B' : Matrix m p R} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hev : A =ᶠ[nhds t] B) :
    A' = B' := by
  ext i j
  have hAi := hasDerivAt_matrix_iff.mp hA i j
  have hBi := hasDerivAt_matrix_iff.mp hB i j
  have hevi : (fun s ↦ B s i j) =ᶠ[nhds t] fun s ↦ A s i j :=
    hev.mono fun s hs ↦ (congr_fun (congr_fun hs i) j).symm
  exact (hAi.congr_of_eventuallyEq hevi).unique hBi

private lemma hasDerivAt_matrix_mul {R m l p : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    [Fintype l] {A : ℝ → Matrix m l R} {B : ℝ → Matrix l p R}
    {A' : Matrix m l R} {B' : Matrix l p R} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hfn : (fun s ↦ (A s * B s) i j) = fun s ↦ ∑ r : l, A s i r * B s r j := rfl
  have hval : (A' * B t + A t * B') i j =
      ∑ r : l, (A' i r * B t r j + A t i r * B' r j) := by
    simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [hfn, hval]
  refine HasDerivAt.fun_sum fun r _ ↦ ?_
  have hAi : HasDerivAt (fun s ↦ A s i r) (A' i r) t :=
    hasDerivAt_matrix_iff.mp hA i r
  have hBj : HasDerivAt (fun s ↦ B s r j) (B' r j) t :=
    hasDerivAt_matrix_iff.mp hB r j
  exact hAi.mul hBj

private lemma hasDerivAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t := by
  have hcontA : ContinuousAt A t := hA.hasFDerivAt.continuousAt
  have hcontDet : ContinuousAt (fun s ↦ (A s).det) t :=
    (continuous_id.matrix_det).continuousAt.comp hcontA
  have hcontInv : ContinuousAt (fun s ↦ (A s)⁻¹) t := by
    have heq : (fun s ↦ (A s)⁻¹) = fun s ↦ ((A s).det)⁻¹ • (A s).adjugate := by
      ext s i j
      simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact (hcontDet.inv₀ hdet).smul ((continuous_id.matrix_adjugate).continuousAt.comp hcontA)
  have hev_det : ∀ᶠ s in nhds t, (A s).det ≠ 0 := hcontDet.eventually_ne hdet
  let slA : ℝ → Matrix n n ℝ := fun s ↦ (s - t)⁻¹ • (A s - A t)
  have hsl : Filter.Tendsto slA (nhdsWithin t {t}ᶜ) (nhds A') := by
    have hpi : Filter.Tendsto (fun s a b ↦ slA s a b) (nhdsWithin t {t}ᶜ)
        (nhds fun a b ↦ A' a b) := by
      rw [tendsto_pi_nhds]; intro a; rw [tendsto_pi_nhds]; intro b
      exact hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_matrix_iff.mp hA a b)
    have hcomp := (matrixOfPiCLM ℝ n n).continuous.continuousAt.tendsto.comp hpi
    exact hcomp
  have hcontInv_nhds : Filter.Tendsto (fun s ↦ (A s)⁻¹) (nhdsWithin t {t}ᶜ) (nhds (A t)⁻¹) :=
    hcontInv.mono_left nhdsWithin_le_nhds
  have hmul_lim : Filter.Tendsto (fun s ↦ -((A s)⁻¹ * slA s * (A t)⁻¹))
      (nhdsWithin t {t}ᶜ) (nhds (-((A t)⁻¹ * A' * (A t)⁻¹))) :=
    ((Filter.Tendsto.mul hcontInv_nhds hsl).mul tendsto_const_nhds).neg
  rw [hasDerivAt_matrix_iff]; intro i j
  rw [hasDerivAt_iff_tendsto_slope]
  have hij_lim : Filter.Tendsto (fun s ↦ (-((A s)⁻¹ * slA s * (A t)⁻¹)) i j)
      (nhdsWithin t {t}ᶜ) (nhds ((-((A t)⁻¹ * A' * (A t)⁻¹)) i j)) :=
    (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hmul_lim
  refine hij_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev_det] with s hs_det
  have hAs_unit : IsUnit (A s).det := isUnit_iff_ne_zero.mpr hs_det
  have hAt_unit : IsUnit (A t).det := isUnit_iff_ne_zero.mpr hdet
  have hdiff : (A s)⁻¹ - (A t)⁻¹ = -((A s)⁻¹ * (A s - A t) * (A t)⁻¹) := by
    calc (A s)⁻¹ - (A t)⁻¹
        = (A s)⁻¹ * (A t * (A t)⁻¹) - ((A s)⁻¹ * A s) * (A t)⁻¹ := by
          rw [Matrix.mul_nonsing_inv (A t) hAt_unit, Matrix.nonsing_inv_mul (A s) hAs_unit,
            Matrix.mul_one, Matrix.one_mul]
      _ = -((A s)⁻¹ * (A s - A t) * (A t)⁻¹) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
          abel
  have hmat : (s - t)⁻¹ • ((A s)⁻¹ - (A t)⁻¹) = -((A s)⁻¹ * slA s * (A t)⁻¹) := by
    simp only [slA, hdiff, smul_neg, mul_smul_comm, smul_mul_assoc]
  exact congr_fun (congr_fun hmat.symm i) j

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℝ → ℝ → ℝ} {v₀ δ : ℝ} (hδ : 0 < δ)
    (hF_cont : ContinuousOn (Function.uncurry F)
      (Set.Icc (v₀ - δ) (v₀ + δ) ×ˢ Set.Icc 0 Real.pi))
    (hF'_cont : ContinuousOn (Function.uncurry F')
      (Set.Icc (v₀ - δ) (v₀ + δ) ×ˢ Set.Icc 0 Real.pi))
    (hderiv : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ v ∈ Set.Ioo (v₀ - δ) (v₀ + δ),
      HasDerivAt (fun w ↦ F w θ) (F' v θ) v) :
    HasDerivAt (fun v ↦ ∫ θ in (0 : ℝ)..Real.pi, F v θ)
      (∫ θ in (0 : ℝ)..Real.pi, F' v₀ θ) v₀ := by
  let s : Set ℝ := Set.Ioo (v₀ - δ) (v₀ + δ)
  have hs_nhds : s ∈ nhds v₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hv₀_Icc : v₀ ∈ Set.Icc (v₀ - δ) (v₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_slice : ∀ v ∈ Set.Icc (v₀ - δ) (v₀ + δ), ContinuousOn (F v) (Set.Icc 0 Real.pi) :=
    fun v hv ↦ hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun θ hθ ↦ ⟨hv, hθ⟩
  have hF'_slice : ContinuousOn (F' v₀) (Set.Icc 0 Real.pi) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hv₀_Icc, hθ⟩
  have huIcc : Set.uIcc (0 : ℝ) Real.pi = Set.Icc 0 Real.pi := Set.uIcc_of_le Real.pi_pos.le
  have huIoc_sub : Set.uIoc (0 : ℝ) Real.pi ⊆ Set.Icc 0 Real.pi := by
    rw [Set.uIoc_of_le Real.pi_pos.le]
    exact Set.Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    hs_nhds ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs_nhds] with v hv
    exact (intervalIntegrable_iff.mp
      (huIcc ▸ hF_slice v (Set.Ioo_subset_Icc_self hv)).intervalIntegrable).aestronglyMeasurable
  · exact (huIcc ▸ hF_slice v₀ hv₀_Icc).intervalIntegrable
  · exact (intervalIntegrable_iff.mp (huIcc ▸ hF'_slice).intervalIntegrable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun θ hθ v hv ↦
      hC (v, θ) ⟨Set.Ioo_subset_Icc_self hv, huIoc_sub hθ⟩
  · exact Filter.Eventually.of_forall fun θ hθ v hv ↦ hderiv θ (huIoc_sub hθ) v hv

/-- Explicit derivative of `v ↦ fuMielkeH X (Y - (k² v²) • 1) Z` at any subsonic velocity `v₀`
where `∀ θ, (strohFamilyT X (Y - (k² v₀²) • 1) Z θ).PosDef`. -/
theorem hasDerivAt_fuMielkeH_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} {k v₀ : ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    HasDerivAt (fun v ↦ fuMielkeH X (Y - (k ^ 2 * v ^ 2) • 1) Z)
      (Matrix.of fun i j ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (2 * k ^ 2 * v₀ * Real.sin θ ^ 2) *
          ((strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ)⁻¹ *
            (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ)⁻¹) i j) v₀ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_strohFamilyT_posDef_sub_smul_one hT
  let T : ℝ → ℝ → Matrix n n ℝ := fun v θ ↦ strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ
  let K : Set (ℝ × ℝ) := Set.Icc (v₀ - δ) (v₀ + δ) ×ˢ Set.Icc 0 Real.pi
  have hT_cont : Continuous (Function.uncurry T) := by
    have heq : Function.uncurry T = fun p ↦ (Real.cos p.2 ^ 2) • X -
        (Real.sin p.2 * Real.cos p.2) • (Z + Zᵀ) +
        (Real.sin p.2 ^ 2) • (Y - (k ^ 2 * p.1 ^ 2) • 1) := by
      ext p i j; dsimp only [Function.uncurry]; simp [T, strohFamilyT_def]
    rw [heq]; fun_prop
  have hTinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (T p.1 p.2)⁻¹) K := by
    have heq : (fun p : ℝ × ℝ ↦ (T p.1 p.2)⁻¹) =
        fun p ↦ ((Function.uncurry T p).det)⁻¹ • (Function.uncurry T p).adjugate := by
      ext p i j; dsimp only [Function.uncurry]; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    refine (ContinuousOn.inv₀ hT_cont.matrix_det.continuousOn ?_).smul
      hT_cont.matrix_adjugate.continuousOn
    rintro ⟨v, θ⟩ ⟨hv, _⟩
    have hv_abs : |v - v₀| ≤ δ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact (hδ v hv_abs θ).det_pos.ne'
  rw [hasDerivAt_matrix_iff]; intro i j
  simp only [fuMielkeH_apply, of_apply]
  refine HasDerivAt.const_mul Real.pi⁻¹ ?_
  have hF_cont : ContinuousOn (Function.uncurry fun v θ ↦ (T v θ)⁻¹ i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn hTinv_cont
  have hF'_cont : ContinuousOn (Function.uncurry fun v θ ↦
      (2 * k ^ 2 * v * Real.sin θ ^ 2) * ((T v θ)⁻¹ * (T v θ)⁻¹) i j) K := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact (continuous_id.matrix_elem i j).comp_continuousOn (hTinv_cont.mul hTinv_cont)
  refine hasDerivAt_intervalIntegral_of_continuousOn hδ_pos hF_cont hF'_cont ?_
  · intro θ _ v hv
    have hv_abs : |v - v₀| ≤ δ :=
      abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hTv_deriv : HasDerivAt (fun w ↦ T w θ)
        (-(2 * k ^ 2 * v * Real.sin θ ^ 2) • (1 : Matrix n n ℝ)) v := by
      have heq : (fun w ↦ T w θ) = fun w ↦ strohFamilyT X Y Z θ -
          ((k ^ 2 * w ^ 2) * Real.sin θ ^ 2) • (1 : Matrix n n ℝ) := by
        ext w a b; simp [T, strohFamilyT_sub_smul_one]
      rw [heq]
      have hsc : HasDerivAt (fun w : ℝ ↦ (k ^ 2 * w ^ 2) * Real.sin θ ^ 2)
          (2 * k ^ 2 * v * Real.sin θ ^ 2) v := by
        have hw : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v ^ (2 - 1)) v := hasDerivAt_pow 2 v
        simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using
          (hw.const_mul (k ^ 2)).mul_const (Real.sin θ ^ 2)
      simpa [neg_smul] using hasDerivAt_matrix_sub
        (hasDerivAt_matrix_const v (strohFamilyT X Y Z θ))
        (hasDerivAt_matrix_smul_const hsc (1 : Matrix n n ℝ))
    have hinv := hasDerivAt_matrix_inv hTv_deriv (hδ v hv_abs θ).det_pos.ne'
    have hval : (-((T v θ)⁻¹ * (-(2 * k ^ 2 * v * Real.sin θ ^ 2) • (1 : Matrix n n ℝ)) *
        (T v θ)⁻¹)) i j =
        (2 * k ^ 2 * v * Real.sin θ ^ 2) * ((T v θ)⁻¹ * (T v θ)⁻¹) i j := by
      simp [mul_neg, neg_mul]
    rw [← hval]
    exact hasDerivAt_matrix_iff.mp hinv i j

/-- Explicit derivative of `v ↦ fuMielkeS X (Y - (k² v²) • 1) Z` at any subsonic velocity `v₀`
where `∀ θ, (strohFamilyT X (Y - (k² v₀²) • 1) Z θ).PosDef`. -/
theorem hasDerivAt_fuMielkeS_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} {k v₀ : ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    HasDerivAt (fun v ↦ fuMielkeS X (Y - (k ^ 2 * v ^ 2) • 1) Z)
      (Matrix.of fun i j ↦ -(Real.pi⁻¹) * ∫ θ in (0 : ℝ)..Real.pi,
        ((2 * k ^ 2 * v₀ * Real.sin θ ^ 2) •
            ((strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ)⁻¹ *
              (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ)⁻¹ *
              (strohFamilyR X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ)ᵀ) +
          (2 * k ^ 2 * v₀ * (Real.sin θ * Real.cos θ)) •
            (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ)⁻¹) i j) v₀ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_strohFamilyT_posDef_sub_smul_one hT
  let T : ℝ → ℝ → Matrix n n ℝ := fun v θ ↦ strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ
  let RT : ℝ → ℝ → Matrix n n ℝ := fun v θ ↦ (strohFamilyR X (Y - (k ^ 2 * v ^ 2) • 1) Z θ)ᵀ
  let K : Set (ℝ × ℝ) := Set.Icc (v₀ - δ) (v₀ + δ) ×ˢ Set.Icc 0 Real.pi
  have hT_cont : Continuous (Function.uncurry T) := by
    have heq : Function.uncurry T = fun p ↦ (Real.cos p.2 ^ 2) • X -
        (Real.sin p.2 * Real.cos p.2) • (Z + Zᵀ) +
        (Real.sin p.2 ^ 2) • (Y - (k ^ 2 * p.1 ^ 2) • 1) := by
      ext p a b; dsimp only [Function.uncurry]; simp [T, strohFamilyT_def]
    rw [heq]; fun_prop
  have hRT_cont : Continuous (Function.uncurry RT) := by
    have heq : Function.uncurry RT = fun p ↦ ((Real.cos p.2 ^ 2) • Z +
        (Real.sin p.2 * Real.cos p.2) • (X - (Y - (k ^ 2 * p.1 ^ 2) • 1)) -
        (Real.sin p.2 ^ 2) • Zᵀ)ᵀ := by
      ext p a b; dsimp only [Function.uncurry]
      simp [RT, strohFamilyR_def, Matrix.one_apply, eq_comm]
    rw [heq]; fun_prop
  have hTinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (T p.1 p.2)⁻¹) K := by
    have heq : (fun p : ℝ × ℝ ↦ (T p.1 p.2)⁻¹) =
        fun p ↦ ((Function.uncurry T p).det)⁻¹ • (Function.uncurry T p).adjugate := by
      ext p a b; dsimp only [Function.uncurry]; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    refine (ContinuousOn.inv₀ hT_cont.matrix_det.continuousOn ?_).smul
      hT_cont.matrix_adjugate.continuousOn
    rintro ⟨v, θ⟩ ⟨hv, _⟩
    have hv_abs : |v - v₀| ≤ δ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact (hδ v hv_abs θ).det_pos.ne'
  rw [hasDerivAt_matrix_iff]; intro i j
  simp only [fuMielkeS_apply, of_apply]
  refine HasDerivAt.const_mul (-(Real.pi⁻¹)) ?_
  have hF_cont : ContinuousOn (Function.uncurry fun v θ ↦ ((T v θ)⁻¹ * RT v θ) i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn (hTinv_cont.mul hRT_cont.continuousOn)
  have hF'_cont : ContinuousOn (Function.uncurry fun v θ ↦
      ((2 * k ^ 2 * v * Real.sin θ ^ 2) • ((T v θ)⁻¹ * (T v θ)⁻¹ * RT v θ) +
        (2 * k ^ 2 * v * (Real.sin θ * Real.cos θ)) • (T v θ)⁻¹) i j) K := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * k ^ 2 * p.1 * Real.sin p.2 ^ 2) K := by
      fun_prop
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (2 * k ^ 2 * p.1 * Real.sin p.2 ^ 2) •
        ((T p.1 p.2)⁻¹ * (T p.1 p.2)⁻¹ * RT p.1 p.2)) K :=
      hc1.smul ((hTinv_cont.mul hTinv_cont).mul hRT_cont.continuousOn)
    have hc2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ 2 * k ^ 2 * p.1 * (Real.sin p.2 * Real.cos p.2)) K := by
      fun_prop
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (2 * k ^ 2 * p.1 * (Real.sin p.2 * Real.cos p.2)) •
        (T p.1 p.2)⁻¹) K :=
      hc2.smul hTinv_cont
    exact (continuous_id.matrix_elem i j).comp_continuousOn (h1.add h2)
  refine hasDerivAt_intervalIntegral_of_continuousOn hδ_pos hF_cont hF'_cont ?_
  · intro θ _ v hv
    have hv_abs : |v - v₀| ≤ δ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hTv_deriv : HasDerivAt (fun w ↦ T w θ)
        (-(2 * k ^ 2 * v * Real.sin θ ^ 2) • (1 : Matrix n n ℝ)) v := by
      have heq : (fun w ↦ T w θ) = fun w ↦ strohFamilyT X Y Z θ -
          ((k ^ 2 * w ^ 2) * Real.sin θ ^ 2) • (1 : Matrix n n ℝ) := by
        ext w a b; simp [T, strohFamilyT_sub_smul_one]
      rw [heq]
      have hsc : HasDerivAt (fun w : ℝ ↦ (k ^ 2 * w ^ 2) * Real.sin θ ^ 2)
          (2 * k ^ 2 * v * Real.sin θ ^ 2) v := by
        have hw : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v ^ (2 - 1)) v := hasDerivAt_pow 2 v
        simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using
          (hw.const_mul (k ^ 2)).mul_const (Real.sin θ ^ 2)
      simpa [neg_smul] using hasDerivAt_matrix_sub
        (hasDerivAt_matrix_const v (strohFamilyT X Y Z θ))
        (hasDerivAt_matrix_smul_const hsc (1 : Matrix n n ℝ))
    have hRT_deriv : HasDerivAt (fun w ↦ RT w θ)
        ((2 * k ^ 2 * v * (Real.sin θ * Real.cos θ)) • (1 : Matrix n n ℝ)) v := by
      have heq : (fun w ↦ RT w θ) = fun w ↦ (strohFamilyR X Y Z θ)ᵀ +
          ((k ^ 2 * w ^ 2) * (Real.sin θ * Real.cos θ)) • (1 : Matrix n n ℝ) := by
        ext w a b; simp [RT, strohFamilyR_sub_smul_one]
      rw [heq]
      have hsc : HasDerivAt (fun w : ℝ ↦ (k ^ 2 * w ^ 2) * (Real.sin θ * Real.cos θ))
          (2 * k ^ 2 * v * (Real.sin θ * Real.cos θ)) v := by
        have hw : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v ^ (2 - 1)) v := hasDerivAt_pow 2 v
        simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using
          (hw.const_mul (k ^ 2)).mul_const (Real.sin θ * Real.cos θ)
      simpa using hasDerivAt_matrix_add
        (hasDerivAt_matrix_const v (strohFamilyR X Y Z θ)ᵀ)
        (hasDerivAt_matrix_smul_const hsc (1 : Matrix n n ℝ))
    have hinv := hasDerivAt_matrix_inv hTv_deriv (hδ v hv_abs θ).det_pos.ne'
    have hprod := hasDerivAt_matrix_mul hinv hRT_deriv
    have hval : (-((T v θ)⁻¹ * (-(2 * k ^ 2 * v * Real.sin θ ^ 2) • 1) * (T v θ)⁻¹) * RT v θ +
        (T v θ)⁻¹ * ((2 * k ^ 2 * v * (Real.sin θ * Real.cos θ)) • 1)) =
        (2 * k ^ 2 * v * Real.sin θ ^ 2) • ((T v θ)⁻¹ * (T v θ)⁻¹ * RT v θ) +
          (2 * k ^ 2 * v * (Real.sin θ * Real.cos θ)) • (T v θ)⁻¹ := by
      simp [mul_neg, neg_mul]
    rw [hval] at hprod
    exact hasDerivAt_matrix_iff.mp hprod i j

private lemma hasDerivAt_map_ofReal {m p : Type*} {A : ℝ → Matrix m p ℝ}
    {A' : Matrix m p ℝ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s).map Complex.ofReal) (A'.map Complex.ofReal) t := by
  rw [hasDerivAt_matrix_iff]; intro i j
  simp only [Matrix.map_apply]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_iff.mp hA i j)

private lemma hasDerivAt_I_smul {m p : Type*} {A : ℝ → Matrix m p ℂ}
    {A' : Matrix m p ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ Complex.I • A s) (Complex.I • A') t := by
  rw [hasDerivAt_matrix_iff]; intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (hasDerivAt_matrix_iff.mp hA i j).const_mul Complex.I

/-- Differentiability of `v ↦ surfaceImpedanceMatrix X (Y - (k² v²) • 1) Z` at any subsonic
velocity `v₀`. -/
theorem differentiableAt_surfaceImpedanceMatrix_sub_smul_one {n : Type*} [Fintype n]
    [DecidableEq n] {X Y Z : Matrix n n ℝ} {k v₀ : ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    DifferentiableAt ℝ
      (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) v₀ := by
  have hH' := hasDerivAt_fuMielkeH_sub_smul_one hT
  have hS' := hasDerivAt_fuMielkeS_sub_smul_one hT
  have hH_det : (fuMielkeH X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z).det ≠ 0 :=
    (fuMielkeH_posDef hT).det_pos.ne'
  have hHinv := hasDerivAt_matrix_inv hH' hH_det
  have hHinvS := hasDerivAt_matrix_mul hHinv hS'
  have hM := hasDerivAt_matrix_add (hasDerivAt_map_ofReal hHinv)
    (hasDerivAt_I_smul (hasDerivAt_map_ofReal hHinvS))
  have heq : (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) =
      fun v ↦ ((fuMielkeH X (Y - (k ^ 2 * v ^ 2) • 1) Z)⁻¹).map Complex.ofReal +
        Complex.I • (((fuMielkeH X (Y - (k ^ 2 * v ^ 2) • 1) Z)⁻¹ *
          fuMielkeS X (Y - (k ^ 2 * v ^ 2) • 1) Z).map Complex.ofReal) := by
    ext v i j; rw [surfaceImpedanceMatrix_def]
  rw [heq]
  exact hM.hasFDerivAt.differentiableAt

/-- `HasDerivAt` for `v ↦ surfaceImpedanceMatrix X (Y - (k² v²) • 1) Z` at any subsonic velocity
`v₀`. -/
theorem hasDerivAt_surfaceImpedanceMatrix_sub_smul_one {n : Type*} [Fintype n]
    [DecidableEq n] {X Y Z : Matrix n n ℝ} {k v₀ : ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    HasDerivAt (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z)
      (deriv (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) v₀) v₀ :=
  (differentiableAt_surfaceImpedanceMatrix_sub_smul_one hT).hasFDerivAt.hasDerivAt

/-- Differentiability of `v ↦ surfaceDecayMatrix X (Y - (k² v²) • 1) Z` at any subsonic
velocity `v₀`. -/
theorem differentiableAt_surfaceDecayMatrix_sub_smul_one {n : Type*} [Fintype n]
    [DecidableEq n] {X Y Z : Matrix n n ℝ} {k v₀ : ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    DifferentiableAt ℝ
      (fun v ↦ surfaceDecayMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) v₀ := by
  have hM := hasDerivAt_surfaceImpedanceMatrix_sub_smul_one hT
  have hsum := hasDerivAt_matrix_add hM
    (hasDerivAt_matrix_const v₀ (Complex.I • (Zᵀ).map Complex.ofReal))
  have hprod := hasDerivAt_matrix_mul
    (hasDerivAt_matrix_const v₀ ((X⁻¹).map Complex.ofReal)) hsum
  have heq : (fun v ↦ surfaceDecayMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) =
      fun v ↦ (X⁻¹).map Complex.ofReal *
        (surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z +
          Complex.I • (Zᵀ).map Complex.ofReal) := by
    ext v i j; rw [surfaceDecayMatrix_def]
  rw [heq]
  exact hprod.hasFDerivAt.differentiableAt

/-- `HasDerivAt` for `v ↦ surfaceDecayMatrix X (Y - (k² v²) • 1) Z` at any subsonic velocity
`v₀`. -/
theorem hasDerivAt_surfaceDecayMatrix_sub_smul_one {n : Type*} [Fintype n]
    [DecidableEq n] {X Y Z : Matrix n n ℝ} {k v₀ : ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    HasDerivAt (fun v ↦ surfaceDecayMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z)
      (deriv (fun v ↦ surfaceDecayMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) v₀) v₀ :=
  (differentiableAt_surfaceDecayMatrix_sub_smul_one hT).hasFDerivAt.hasDerivAt

/-- Continuity of `v ↦ surfaceImpedanceMatrix X (Y - (k² v²) • 1) Z` on any velocity set `s`
satisfying subsonic positivity. -/
theorem continuousOn_surfaceImpedanceMatrix_sub_smul_one {n : Type*} [Fintype n]
    [DecidableEq n] {X Y Z : Matrix n n ℝ} {k : ℝ} {s : Set ℝ}
    (hT : ∀ v ∈ s, ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ).PosDef) :
    ContinuousOn (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) s :=
  fun v hv ↦ (differentiableAt_surfaceImpedanceMatrix_sub_smul_one (hT v hv)).continuousAt
    |>.continuousWithinAt

end Smoothness

/-! ### 3. Lyapunov Derivative Equation and Strict Loewner Monotonicity -/

section LyapunovDerivative

private lemma conjTranspose_surfaceDecayMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    (surfaceDecayMatrix X Y Z)ᴴ =
      (surfaceImpedanceMatrix X Y Z - Complex.I • Z.map Complex.ofReal) *
        (X⁻¹).map Complex.ofReal := by
  have hX : X.PosDef := by simpa using hT 0
  have hXinv_symm : (X⁻¹).IsSymm := isHermitian_iff_isSymm.mp hX.inv.isHermitian
  have hM_herm : (surfaceImpedanceMatrix X Y Z).IsHermitian :=
    surfaceImpedanceMatrix_isHermitian hT
  have hXinv_conj : ((X⁻¹).map Complex.ofReal)ᴴ = (X⁻¹).map Complex.ofReal := by
    ext i j
    simp [conjTranspose_apply, ← hXinv_symm.apply i j]
  have hZT_conj : (Complex.I • (Zᵀ).map Complex.ofReal)ᴴ =
      -(Complex.I • Z.map Complex.ofReal) := by
    ext i j
    simp [conjTranspose_apply]
  rw [surfaceDecayMatrix_def, conjTranspose_mul, conjTranspose_add, hM_herm.eq, hZT_conj,
    hXinv_conj, ← sub_eq_add_neg]

/-- Any derivative `M'` of `v ↦ surfaceImpedanceMatrix X (Y - (k² v²) • 1) Z` at a subsonic
velocity `v₀` is Hermitian and satisfies the continuous-time Lyapunov equation
`Eᴴ * M' + M' * E = -(2 k² v₀) • 1` with `E = surfaceDecayMatrix X (Y - (k² v₀²) • 1) Z`. -/
theorem hasDerivAt_surfaceImpedanceMatrix_lyapunov {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} {k v₀ : ℝ} {M' : Matrix n n ℂ}
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef)
    (hM' : HasDerivAt (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) M' v₀) :
    M'.IsHermitian ∧
      (surfaceDecayMatrix X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z)ᴴ * M' +
          M' * surfaceDecayMatrix X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z =
        -((2 * k ^ 2 * v₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_strohFamilyT_posDef_sub_smul_one hT
  let M : ℝ → Matrix n n ℂ := fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z
  have hs_nhds : Set.Ioo (v₀ - δ) (v₀ + δ) ∈ nhds v₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hHerm : M'.IsHermitian := by
    have hconj_deriv : HasDerivAt (fun v ↦ (M v)ᴴ) (M'ᴴ) v₀ := by
      rw [hasDerivAt_matrix_iff]; intro i j
      simp only [conjTranspose_apply]
      exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt v₀
        (hasDerivAt_matrix_iff.mp hM' j i)
    have hev : (fun v ↦ (M v)ᴴ) =ᶠ[nhds v₀] M := by
      filter_upwards [hs_nhds] with v hv
      have hv_abs : |v - v₀| ≤ δ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
      exact (surfaceImpedanceMatrix_isHermitian (hδ v hv_abs)).eq
    exact hasDerivAt_matrix_congr_unique hconj_deriv hM' hev
  refine ⟨hHerm, ?_⟩
  let Xinvℂ : Matrix n n ℂ := (X⁻¹).map Complex.ofReal
  let Zℂ : Matrix n n ℂ := Z.map Complex.ofReal
  let ZTℂ : Matrix n n ℂ := (Zᵀ).map Complex.ofReal
  let lhs : ℝ → Matrix n n ℂ :=
    fun v ↦ (M v - Complex.I • Zℂ) * Xinvℂ * (M v + Complex.I • ZTℂ)
  let rhs : ℝ → Matrix n n ℂ :=
    fun v ↦ Y.map Complex.ofReal - ((k ^ 2 * v ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)
  have hlhs_deriv : HasDerivAt lhs
      ((M' * Xinvℂ + 0) * (M v₀ + Complex.I • ZTℂ) +
        (M v₀ - Complex.I • Zℂ) * Xinvℂ * M') v₀ := by
    have h1 : HasDerivAt (fun v ↦ M v - Complex.I • Zℂ) M' v₀ := by
      simpa using hasDerivAt_matrix_sub hM' (hasDerivAt_matrix_const v₀ (Complex.I • Zℂ))
    have h2 : HasDerivAt (fun v ↦ (M v - Complex.I • Zℂ) * Xinvℂ) (M' * Xinvℂ + 0) v₀ := by
      simpa using hasDerivAt_matrix_mul h1 (hasDerivAt_matrix_const v₀ Xinvℂ)
    have h3 : HasDerivAt (fun v ↦ M v + Complex.I • ZTℂ) M' v₀ := by
      simpa using hasDerivAt_matrix_add hM' (hasDerivAt_matrix_const v₀ (Complex.I • ZTℂ))
    exact hasDerivAt_matrix_mul h2 h3
  have hrhs_deriv : HasDerivAt rhs (-((2 * k ^ 2 * v₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) v₀ := by
    have hsc : HasDerivAt (fun v : ℝ ↦ k ^ 2 * v ^ 2) (2 * k ^ 2 * v₀) v₀ := by
      have hw : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * v₀ ^ (2 - 1)) v₀ := hasDerivAt_pow 2 v₀
      simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using hw.const_mul (k ^ 2)
    have hc : HasDerivAt (fun v : ℝ ↦ ((k ^ 2 * v ^ 2 : ℝ) : ℂ))
        ((2 * k ^ 2 * v₀ : ℝ) : ℂ) v₀ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v₀ hsc
    simpa [rhs] using hasDerivAt_matrix_sub (hasDerivAt_matrix_const v₀ (Y.map Complex.ofReal))
      (hasDerivAt_matrix_smul_const hc (1 : Matrix n n ℂ))
  have hev_ric : lhs =ᶠ[nhds v₀] rhs := by
    filter_upwards [hs_nhds] with v hv
    have hv_abs : |v - v₀| ≤ δ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hric := surfaceImpedanceMatrix_riccati (hδ v hv_abs)
    have hYv : (Y - (k ^ 2 * v ^ 2) • (1 : Matrix n n ℝ)).map Complex.ofReal = rhs v := by
      ext i j
      simp [rhs, Matrix.one_apply]
      split_ifs <;> simp
    exact sub_eq_zero.mp (hYv ▸ hric)
  have heq := hasDerivAt_matrix_congr_unique hlhs_deriv hrhs_deriv hev_ric
  have hlhs_simp : (M' * Xinvℂ + 0) * (M v₀ + Complex.I • ZTℂ) +
      (M v₀ - Complex.I • Zℂ) * Xinvℂ * M' =
      (surfaceDecayMatrix X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z)ᴴ * M' +
        M' * surfaceDecayMatrix X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z := by
    rw [add_zero, Matrix.mul_assoc M' Xinvℂ _, ← surfaceDecayMatrix_def,
      conjTranspose_surfaceDecayMatrix hT, add_comm]
  rwa [← hlhs_simp]

/-- At `v = 0`, the velocity derivative of `surfaceImpedanceMatrix X (Y - (k² v²) • 1) Z`
vanishes. -/
theorem deriv_surfaceImpedanceMatrix_zero {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} (k : ℝ)
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    deriv (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) 0 = 0 := by
  have hT0 : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * (0 : ℝ) ^ 2) • 1) Z θ).PosDef := by
    simpa using hT
  have hdiff := hasDerivAt_surfaceImpedanceMatrix_sub_smul_one hT0
  obtain ⟨_, hLyap⟩ := hasDerivAt_surfaceImpedanceMatrix_lyapunov hT0 hdiff
  simp only [mul_zero, Complex.ofReal_zero, zero_smul, neg_zero] at hLyap
  exact eq_zero_of_lyapunov_eq_zero_of_spectrum_re_pos
    (fun μ hμ ↦ surfaceDecayMatrix_spectrum_re_pos hT0 hμ) hLyap

/-- For `0 < v₀` and `k ≠ 0`, minus the velocity derivative of
`surfaceImpedanceMatrix X (Y - (k² v²) • 1) Z` is positive definite. -/
theorem deriv_surfaceImpedanceMatrix_neg_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} {k v₀ : ℝ} (hk : k ≠ 0) (hv₀ : 0 < v₀)
    (hT : ∀ θ : ℝ, (strohFamilyT X (Y - (k ^ 2 * v₀ ^ 2) • 1) Z θ).PosDef) :
    (-deriv (fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) v₀).PosDef := by
  have hdiff := hasDerivAt_surfaceImpedanceMatrix_sub_smul_one hT
  obtain ⟨hHerm, hLyap⟩ := hasDerivAt_surfaceImpedanceMatrix_lyapunov hT hdiff
  have hc_pos : (0 : ℝ) < 2 * k ^ 2 * v₀ := by positivity
  have hQ_pd : (((2 * k ^ 2 * v₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
    have hsmul : ((2 * k ^ 2 * v₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        (2 * k ^ 2 * v₀) • (1 : Matrix n n ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact PosDef.one.smul hc_pos
  exact posDef_neg_of_lyapunov_neg
    (fun μ hμ ↦ surfaceDecayMatrix_spectrum_re_pos hT hμ) hHerm hQ_pd
    (by simpa [neg_smul] using hLyap)

/-- **Strict Loewner Monotonicity**: along `[0, vhat)` with `k ≠ 0` and subsonic positivity of
`strohFamilyT`, `v₁ < v₂` implies `(M_{v₁} - M_{v₂}).PosDef`. -/
theorem surfaceImpedanceMatrix_sub_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {X Y Z : Matrix n n ℝ} {k vhat : ℝ} (hk : k ≠ 0)
    (hT : ∀ v ∈ Set.Ico 0 vhat, ∀ θ : ℝ,
      (strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ).PosDef)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Ico 0 vhat) (hv₂ : v₂ ∈ Set.Ico 0 vhat) (hlt : v₁ < v₂) :
    (surfaceImpedanceMatrix X (Y - (k ^ 2 * v₁ ^ 2) • 1) Z -
      surfaceImpedanceMatrix X (Y - (k ^ 2 * v₂ ^ 2) • 1) Z).PosDef := by
  let M : ℝ → Matrix n n ℂ := fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z
  have hsub : Set.Icc v₁ v₂ ⊆ Set.Ico 0 vhat := fun v hv ↦
    ⟨hv₁.1.trans hv.1, lt_of_le_of_lt hv.2 hv₂.2⟩
  refine posDef_sub_of_hasDerivAt_neg_posDef (M' := deriv M) hlt
    ((continuousOn_surfaceImpedanceMatrix_sub_smul_one hT).mono hsub)
    (fun t ht ↦ hasDerivAt_surfaceImpedanceMatrix_sub_smul_one
      (hT t (hsub (Set.Ioo_subset_Icc_self ht))))
    (fun t ht ↦ surfaceImpedanceMatrix_isHermitian (hT t (hsub ht)))
    (fun t ht ↦ deriv_surfaceImpedanceMatrix_neg_posDef hk (hv₁.1.trans_lt ht.1)
      (hT t (hsub (Set.Ioo_subset_Icc_self ht))))

end LyapunovDerivative

/-! ### 4. Three-Dimensional Subsonic Secular Roots and Concrete Witness -/

section Fin3Secular

/-- **Subsonic Secular-Root Uniqueness**: for a `3 × 3` Stroh system on `[0, vhat)` with `k ≠ 0`,
`det M_v = 0` has at most one root in `[0, vhat)`. -/
theorem surfaceImpedanceMatrix_det_eq_zero_unique_fin3
    {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat : ℝ} (hk : k ≠ 0)
    (hT : ∀ v ∈ Set.Ico 0 vhat, ∀ θ : ℝ,
      (strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ).PosDef)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Ico 0 vhat) (hv₂ : v₂ ∈ Set.Ico 0 vhat)
    (hdet₁ : (surfaceImpedanceMatrix X (Y - (k ^ 2 * v₁ ^ 2) • 1) Z).det = 0)
    (hdet₂ : (surfaceImpedanceMatrix X (Y - (k ^ 2 * v₂ ^ 2) • 1) Z).det = 0) :
    v₁ = v₂ :=
  eq_of_det_eq_zero_of_strictAnti_realPart_posDef_fin3
    (s := Set.Ico 0 vhat)
    (fun v hv ↦ surfaceImpedanceMatrix_isHermitian (hT v hv))
    (fun v hv ↦ surfaceImpedanceMatrix_map_re_posDef (hT v hv))
    (fun _ _ ha hb hab ↦ surfaceImpedanceMatrix_sub_posDef hk hT ha hb hab)
    hv₁ hv₂ hdet₁ hdet₂

/-- **Subsonic Secular-Root Existence and Uniqueness Criterion**: for a `3 × 3` Stroh system on
`[0, vhat)` (`0 < vhat`, `k ≠ 0`), `det M_v = 0` admits a unique root in `[0, vhat)` if and only
if `0 ≤ (M_0).det.re` and either `(M_0).det.re = 0` or `(M_v).det.re < 0` for some
`v ∈ (0, vhat)`. -/
theorem existsUnique_surfaceImpedanceMatrix_det_eq_zero_fin3
    {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat : ℝ} (hk : k ≠ 0) (hvhat : 0 < vhat)
    (hT : ∀ v ∈ Set.Ico 0 vhat, ∀ θ : ℝ,
      (strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ).PosDef) :
    (∃! v, v ∈ Set.Ico 0 vhat ∧
        (surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z).det = 0) ↔
      0 ≤ (surfaceImpedanceMatrix X Y Z).det.re ∧
        ((surfaceImpedanceMatrix X Y Z).det.re = 0 ∨
          ∃ v ∈ Set.Ioo 0 vhat,
            (surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z).det.re < 0) := by
  have hiff := existsUnique_det_eq_zero_of_strictAnti_realPart_posDef_fin3
    (M := fun v ↦ surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) hvhat
    (continuousOn_surfaceImpedanceMatrix_sub_smul_one hT)
    (fun v hv ↦ surfaceImpedanceMatrix_isHermitian (hT v hv))
    (fun v hv ↦ surfaceImpedanceMatrix_map_re_posDef (hT v hv))
    (fun _ _ ha hb hab ↦ surfaceImpedanceMatrix_sub_posDef hk hT ha hb hab)
  have hM0 : surfaceImpedanceMatrix X (Y - (k ^ 2 * (0 : ℝ) ^ 2) • 1) Z =
      surfaceImpedanceMatrix X Y Z := by simp
  simpa only [hM0] using hiff

/-- Concrete coupled `3 × 3` witness on `[0, 1)`: with `X = 1`, `Y = 1`, skew-symmetric coupling
`Z` (`Z_{01} = 1/2`, `Z_{10} = -1/2`), and `k = 1`, `strohFamilyT` is positive definite for all
`v ∈ [0, 1)` and `θ ∈ ℝ`, `(surfaceImpedanceMatrix X Y Z).det.re = 3 / 4 > 0`, and the secular
equation `det M_v = 0` has the unique subsonic root `v = √3 / 2 ∈ (0, 1)`. -/
private theorem surfaceImpedanceMatrix_secular_fin3_witness :
    ∃ X Y Z : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ v ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
        (strohFamilyT X (Y - (1 ^ 2 * v ^ 2) • 1) Z θ).PosDef) ∧
      0 < (surfaceImpedanceMatrix X Y Z).det.re ∧
      (∃ v ∈ Set.Ioo (0 : ℝ) 1,
        (surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det.re < 0) ∧
      (∃! v, v ∈ Set.Ico (0 : ℝ) 1 ∧
        (surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det = 0) ∧
      (surfaceImpedanceMatrix X (Y - (1 ^ 2 * (Real.sqrt 3 / 2) ^ 2) • 1) Z).det = 0 := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := 1
  let Y : Matrix (Fin 3) (Fin 3) ℝ := 1
  let Z : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then -(1 / 2 : ℝ) else 0
  have hZ_skew : Zᵀ = -Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hZ_add : Z + Zᵀ = 0 := by rw [hZ_skew, add_neg_cancel]
  have hT : ∀ v ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      (strohFamilyT X (Y - (1 ^ 2 * v ^ 2) • 1) Z θ).PosDef := by
    intro v hv θ
    have hc_pos : 0 < Real.cos θ ^ 2 + Real.sin θ ^ 2 * (1 - v ^ 2) := by
      have hv2 : v ^ 2 < 1 := by nlinarith [hv.1, hv.2]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    have heq : strohFamilyT X (Y - (1 ^ 2 * v ^ 2) • 1) Z θ =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (1 - v ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp only [strohFamilyT_def, X, Y, hZ_add, smul_zero, sub_zero, one_pow, one_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact PosDef.one.smul hc_pos
  have hM_closed : ∀ v ∈ Set.Ico (0 : ℝ) 1,
      surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z =
        ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          Complex.I • Z.map Complex.ofReal := by
    intro v hv
    symm
    set s : ℝ := Real.sqrt (1 - v ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2])
    have hs_sq : s ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by nlinarith [hv.1, hv.2])
    have hZTℂ : (Zᵀ).map Complex.ofReal = -Z.map Complex.ofReal := by
      rw [hZ_skew]; ext i j; simp
    have hXinvℂ : (X⁻¹).map Complex.ofReal = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp [X, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    refine surfaceImpedanceMatrix_unique (hT v hv) ?_ ?_
    · rw [hXinvℂ, hZTℂ, smul_neg, ← sub_eq_add_neg, add_sub_cancel_right, Matrix.mul_one]
      ext i j
      simp only [Y, one_pow, one_mul, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have hsℂ : (s : ℂ) * (s : ℂ) = ((1 - v ^ 2 : ℝ) : ℂ) := by
          norm_cast; linarith [hs_sq]
        have hsum : ∑ x : Fin 3, ((s : ℂ) * if i = x then 1 else 0) *
            ((s : ℂ) * if x = i then 1 else 0) = (s : ℂ) * (s : ℂ) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hsum, hsℂ]
        simp
      · simp [hij]
    · rw [hXinvℂ, hZTℂ, smul_neg, ← sub_eq_add_neg, add_sub_cancel_right, Matrix.one_mul]
      intro μ hμ
      by_cases hμs : μ = (s : ℂ)
      · rw [hμs]; simpa using hs_pos
      · exfalso
        apply spectrum.mem_iff.mp hμ
        have hdiff : algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ -
            (s : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
            (μ - (s : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [Algebra.algebraMap_eq_smul_one, sub_smul]
        rw [hdiff, isUnit_iff_exists_inv]
        refine ⟨(μ - (s : ℂ))⁻¹ • 1, ?_⟩
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hμs), one_smul, Matrix.one_mul]
  have hdet_formula : ∀ v ∈ Set.Ico (0 : ℝ) 1,
      (surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det =
        ((Real.sqrt (1 - v ^ 2) * (3 / 4 - v ^ 2) : ℝ) : ℂ) := by
    intro v hv
    rw [hM_closed v hv, det_fin_three]
    have hmul_sqrt : Real.sqrt (1 - v ^ 2) * Real.sqrt (1 - v ^ 2) = 1 - v ^ 2 :=
      Real.mul_self_sqrt (by nlinarith [hv.1, hv.2])
    apply Complex.ext
    · simp only [Z, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
        of_apply, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
      rw [hmul_sqrt]
      ring
    · simp only [Z, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
        of_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
  have hM0_det : (surfaceImpedanceMatrix X Y Z).det.re = 3 / 4 := by
    have h0 := hdet_formula 0 ⟨le_rfl, zero_lt_one⟩
    simpa using congrArg Complex.re h0
  have hv1_neg : ∃ v ∈ Set.Ioo (0 : ℝ) 1,
      (surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det.re < 0 := by
    refine ⟨9 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h9 := congrArg Complex.re (hdet_formula (9 / 10) ⟨by norm_num, by norm_num⟩)
    rw [h9, Complex.ofReal_re]
    have hs_pos : 0 < Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hexistsUnique : ∃! v, v ∈ Set.Ico (0 : ℝ) 1 ∧
      (surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det = 0 :=
    (existsUnique_surfaceImpedanceMatrix_det_eq_zero_fin3 one_ne_zero zero_lt_one hT).mpr
      ⟨by linarith [hM0_det], Or.inr hv1_neg⟩
  have hroot : (surfaceImpedanceMatrix X
      (Y - (1 ^ 2 * (Real.sqrt 3 / 2) ^ 2) • 1) Z).det = 0 := by
    have hmem : Real.sqrt 3 / 2 ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have hlt : Real.sqrt 3 < 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
      linarith
    rw [hdet_formula (Real.sqrt 3 / 2) hmem]
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    simp [hsq3]
  exact ⟨X, Y, Z, hT, by linarith [hM0_det], hv1_neg, hexistsUnique, hroot⟩

end Fin3Secular

end Matrix
