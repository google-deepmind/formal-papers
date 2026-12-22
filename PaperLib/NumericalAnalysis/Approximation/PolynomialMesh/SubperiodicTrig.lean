/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.Videnskii

/-!
# Product Cube Admissible Meshes and Subperiodic Trigonometric Chebyshev Mesh Norming

This module bridges the product Chebyshev cube norming inequality and Videnskii's subperiodic
trigonometric differential inequality to the admissible polynomial mesh framework on `[-1, 1]^d`
and establishes the subperiodic trigonometric Chebyshev mesh norming inequality on compact
intervals `[a, b]` with `0 ≤ b - a ≤ 2 * π`, proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.NumericalAnalysis.isPolyNormingSet_cubeGrid`,
  `PaperLib.NumericalAnalysis.isAdmissiblePolyMesh_cubeGrid`,
  `PaperLib.NumericalAnalysis.isAdmissiblePolyMesh_cubeGrid_chebyshevZero`,
  `PaperLib.NumericalAnalysis.isAdmissiblePolyMesh_cubeGrid_chebyshevLobatto`:
  bridge from `cubeGrid d S` and Chebyshev angle nets to `IsPolyNormingSet` and
  `IsAdmissiblePolyMesh` on `unitCube d` with constant `chebyshevConstant m` and optimal
  exponent `α = d`.
* `PaperLib.NumericalAnalysis.supNormOn_Icc_le_of_isTrigPolyDegLE`:
  subperiodic trigonometric Chebyshev mesh norming inequality
  `‖f‖_{[a, b]} ≤ sec(π / (2 * m)) * ‖f‖_{σ_{[a, b]}(S)}` for any Chebyshev angle net `S`
  of order `2 * m * n` (`m ≥ 2`, `n ≥ 1`) on `[a, b]` with `0 ≤ b - a ≤ 2 * π`.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics, Springer, New York, 1995, doi:10.1007/978-1-4612-0793-1.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003, doi:10.1201/9781420036114, ISBN 978-0-8493-0355-5.
* J.-P. Calvi and N. Levenberg, "Uniform approximation by discrete least squares polynomials",
  *J. Approx. Theory* 152 (2008), 82–100, doi:10.1016/j.jat.2007.05.005.
* L. Bos and M. Vianello, "Subperiodic trigonometric interpolation and quadrature",
  *Appl. Math. Comput.* 218 (2012), 10630–10638, doi:10.1016/j.amc.2012.04.024.
* G. Da Fies and M. Vianello, "On the Lebesgue constant of subperiodic trigonometric
  interpolation", *J. Approx. Theory* 167 (2013), 59–64, doi:10.1016/j.jat.2012.11.009.
* L. Bialas-Ciez, D. J. Kenne, A. Sommariva, M. Vianello, *Evaluating Lebesgue constants by
  Chebyshev polynomial meshes on cube, simplex and ball*, arXiv:2311.18656 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open NumericalAnalysis

namespace PaperLib.NumericalAnalysis

/-! ### 1. Product Cube Polynomial Norming Sets and Admissible Meshes -/

section CubeAdmissibleMesh

/-- For $d \ge 1$, $m \ge 2$, $n \ge 1$, and any Chebyshev angle net $S$ of order $m n$, the
Cartesian product grid `cubeGrid d S` is a polynomial norming set of degree $n$ on `unitCube d`
with constant `chebyshevConstant m`. -/
theorem isPolyNormingSet_cubeGrid {d m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    {S : Finset ℝ} (hS : IsChebyshevAngleNet S (m * n)) :
    IsPolyNormingSet d n (unitCube d) (cubeGrid d S) (chebyshevConstant m) := by
  rw [isPolyNormingSet_iff, unitCube_def]
  exact ⟨cubeGrid_subset_unitCube ((isChebyshevAngleNet_def S (m * n)).mp hS).1,
    fun p hp ↦ supNormOn_unitCube_le_of_isChebyshevAngleNet hd hm hn hS hp⟩

/-- For $d \ge 1$, oversampling factor $m \ge 2$, and any family
$S : \mathbb{N} \to \mathrm{Finset}\,\mathbb{R}$ of order-$k$ Chebyshev angle nets satisfying
$\# S_k \le C_1 k$ for all $k \ge 1$, the graded product grid
$n \mapsto \mathrm{cubeGrid}\,d\,(S_{m n})$ forms an admissible polynomial mesh on `unitCube d`
with constant `chebyshevConstant m` and optimal dimension exponent $\alpha = d$. -/
theorem isAdmissiblePolyMesh_cubeGrid {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {S : ℕ → Finset ℝ} (hS : ∀ k ≥ 1, IsChebyshevAngleNet (S k) k)
    {C₁ : ℝ} (hcard : ∀ k ≥ 1, ((S k).card : ℝ) ≤ C₁ * (k : ℝ)) :
    IsAdmissiblePolyMesh d (unitCube d) (fun n ↦ cubeGrid d (S (m * n)))
      (chebyshevConstant m) d := by
  rw [isAdmissiblePolyMesh_iff]
  have hS1_ne : (S 1).Nonempty := ((isChebyshevAngleNet_def (S 1) 1).mp (hS 1 le_rfl)).2.1
  have hC₁_pos : 0 < C₁ := by
    have h1 : (1 : ℝ) ≤ ((S 1).card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hS1_ne
    have h2 := hcard 1 le_rfl
    simp only [Nat.cast_one, mul_one] at h2
    linarith
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, (C₁ * (m : ℝ)) ^ d,
    pow_pos (mul_pos hC₁_pos (by exact_mod_cast (by omega : 0 < m))) d, fun n hn ↦ ?_⟩
  · have hmn : 1 ≤ m * n := Nat.mul_pos (by omega) hn
    exact (isPolyNormingSet_cubeGrid hd hm hn (hS (m * n) hmn)).1
  · have hmn : 1 ≤ m * n := Nat.mul_pos (by omega) hn
    exact isPolyNormingSet_cubeGrid hd hm hn (hS (m * n) hmn)
  · have hmn : 1 ≤ m * n := Nat.mul_pos (by omega) hn
    rw [card_cubeGrid, Nat.cast_pow, Real.rpow_natCast]
    have hle : ((S (m * n)).card : ℝ) ≤ (C₁ * (m : ℝ)) * (n : ℝ) := by
      have hc := hcard (m * n) hmn
      push_cast at hc
      linarith
    calc (((S (m * n)).card : ℝ)) ^ d
        ≤ ((C₁ * (m : ℝ)) * (n : ℝ)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hle d
      _ = (C₁ * (m : ℝ)) ^ d * (n : ℝ) ^ d := mul_pow _ _ d

/-- Admissible polynomial mesh on `unitCube d` built from first-kind Chebyshev zero grids
`chebyshevZeroFinset (m * n)`. -/
theorem isAdmissiblePolyMesh_cubeGrid_chebyshevZero {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitCube d)
      (fun n ↦ cubeGrid d (chebyshevZeroFinset (m * n))) (chebyshevConstant m) d :=
  isAdmissiblePolyMesh_cubeGrid hd hm (fun _ hk ↦ chebyshevZeroFinset_isChebyshevAngleNet hk)
    (C₁ := 1) fun k hk ↦ by rw [card_chebyshevZeroFinset hk, one_mul]

/-- Admissible polynomial mesh on `unitCube d` built from Chebyshev–Lobatto grids
`chebyshevLobattoFinset (m * n)`. -/
theorem isAdmissiblePolyMesh_cubeGrid_chebyshevLobatto {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitCube d)
      (fun n ↦ cubeGrid d (chebyshevLobattoFinset (m * n))) (chebyshevConstant m) d :=
  isAdmissiblePolyMesh_cubeGrid hd hm
    (fun _ hk ↦ chebyshevLobattoFinset_isChebyshevAngleNet hk)
    (C₁ := 2) fun k hk ↦ by
      rw [card_chebyshevLobattoFinset k]
      exact_mod_cast (by omega : k + 1 ≤ 2 * k)

end CubeAdmissibleMesh

/-! ### 2. Subperiodic Trigonometric Chebyshev Mesh Norming Theorem and Witness -/

section SubperiodicMeshNorming

private lemma periodic_even_sq_add_deriv_sq_le {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t) (hg_even : ∀ t : ℝ, g (-t) = g t)
    {C M : ℝ} (hIcc : ∀ ω ∈ Set.Icc (0 : ℝ) Real.pi, (C * g ω) ^ 2 + (deriv g ω) ^ 2 ≤ (C * M) ^ 2)
    (t : ℝ) :
    (C * g t) ^ 2 + (deriv g t) ^ 2 ≤ (C * M) ^ 2 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hg_per_int : ∀ (k : ℤ) (s : ℝ), g (s + (k : ℝ) * (2 * Real.pi)) = g s :=
    fun k s ↦ Function.Periodic.int_mul hg_per k s
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  set r : ℝ := t - (k : ℝ) * (2 * Real.pi)
  have hk_le : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
  have hk_lt : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi_pos] at hk_le
  rw [div_lt_iff₀ h2pi_pos] at hk_lt
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
  have hr_lt_2pi : r < 2 * Real.pi := by dsimp [r]; linarith
  rcases le_total r Real.pi with hr_le | hpi_le
  · have hshift : (fun s : ℝ ↦ g (s + (k : ℝ) * (2 * Real.pi))) = g :=
      funext (hg_per_int k)
    have hgr : g t = g r := by
      have h1 := hg_per_int k r
      rw [show r + (k : ℝ) * (2 * Real.pi) = t by dsimp [r]; ring] at h1
      exact h1
    have hd1 : HasDerivAt (fun s : ℝ ↦ g (s + (k : ℝ) * (2 * Real.pi)))
        (deriv g (r + (k : ℝ) * (2 * Real.pi))) r :=
      (hg_diff (r + (k : ℝ) * (2 * Real.pi))).hasDerivAt.comp_add_const r
        ((k : ℝ) * (2 * Real.pi))
    rw [hshift, show r + (k : ℝ) * (2 * Real.pi) = t by dsimp [r]; ring] at hd1
    have hderiv_eq : deriv g t = deriv g r := ((hg_diff r).hasDerivAt.unique hd1).symm
    rw [hgr, hderiv_eq]
    exact hIcc r ⟨hr_nonneg, hr_le⟩
  · set ω : ℝ := 2 * Real.pi - r
    have hω_mem : ω ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hr_lt_2pi], by linarith⟩
    have hrefl : (fun s : ℝ ↦ g (((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - s)) = g := by
      ext s
      rw [show ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - s =
        -s + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) by ring, hg_per_int (k + 1) (-s), hg_even s]
    have ht_eq : ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - ω = t := by
      dsimp [ω, r]; push_cast; ring
    have hgw : g t = g ω := by
      have h1 := congr_fun hrefl ω
      rw [ht_eq] at h1
      exact h1
    have hlin : HasDerivAt (fun s : ℝ ↦ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - s) (-1) ω := by
      simpa using (hasDerivAt_id ω).const_sub (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))
    have hd1 : HasDerivAt (fun s : ℝ ↦ g (((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - s))
        (deriv g t * -1) ω := by
      have hcomp := (hg_diff (((k + 1 : ℤ) : ℝ) * (2 * Real.pi) - ω)).hasDerivAt.comp ω hlin
      rw [ht_eq] at hcomp
      exact hcomp
    rw [hrefl] at hd1
    have hderiv_eq : deriv g t = -deriv g ω := by
      linarith [(hg_diff ω).hasDerivAt.unique hd1]
    rw [hgw, hderiv_eq, neg_sq]
    exact hIcc ω hω_mem

private lemma supNormOn_le_chebyshevConstant_mul_of_cos_bound {m k : ℕ} (hm : 2 ≤ m)
    {M M_mesh : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ} {xStar x₁ : ℝ}
    (hode : M * Real.cos ((k : ℝ) * (x₁ - xStar)) ≤ |g x₁|)
    (hdist : (k : ℝ) * |x₁ - xStar| ≤ Real.pi / (2 * (m : ℝ)))
    (hmesh : |g x₁| ≤ M_mesh) :
    M ≤ chebyshevConstant m * M_mesh := by
  have hpi2m_pos : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have hpi2m_lt : Real.pi / (2 * (m : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity)
      (by exact_mod_cast (by omega : 2 < 2 * m))
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2m_lt⟩
  have hpi2m_le : Real.pi / (2 * (m : ℝ)) ≤ Real.pi := by linarith [Real.pi_pos]
  have hang_abs : |(k : ℝ) * (x₁ - xStar)| ≤ Real.pi / (2 * (m : ℝ)) := by
    rw [abs_mul, Nat.abs_cast]
    exact hdist
  have hcos_le : Real.cos (Real.pi / (2 * (m : ℝ))) ≤
      Real.cos ((k : ℝ) * (x₁ - xStar)) := by
    rw [← Real.cos_abs ((k : ℝ) * (x₁ - xStar))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi2m_le hang_abs
  have hcos_M_le : M * Real.cos (Real.pi / (2 * (m : ℝ))) ≤ M_mesh :=
    (mul_le_mul_of_nonneg_left hcos_le hM).trans (hode.trans hmesh)
  rw [chebyshevConstant_def]
  calc M = (M * Real.cos (Real.pi / (2 * (m : ℝ)))) *
          (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹ := by field_simp [hcos_pos.ne']
    _ ≤ M_mesh * (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹ :=
        mul_le_mul_of_nonneg_right hcos_M_le (inv_pos.mpr hcos_pos).le
    _ = (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹ * M_mesh := mul_comm _ _

/-- **Subperiodic Trigonometric Chebyshev Mesh Norming Theorem**: for oversampling factor $m \ge 2$,
trigonometric degree $n \ge 1$, interval $[a, b]$ with $a \le b$ and $b - a \le 2\pi$, any real
trigonometric polynomial $f$ of degree at most $n$, and any Chebyshev angle net $S$ of order
$2 m n$,
$$
  \sup_{\theta \in [a, b]} \lvert f(\theta) \rvert
  \le \sec\!\left(\frac{\pi}{2 m}\right)
      \sup_{\theta \in \sigma_{[a, b]}(S)} \lvert f(\theta) \rvert.
$$ -/
theorem supNormOn_Icc_le_of_isTrigPolyDegLE {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi)
    {f : ℝ → ℝ} (hf : Real.IsTrigPolyDegLE n f)
    {S : Finset ℝ} (hS : IsChebyshevAngleNet S (2 * m * n)) :
    FiniteElement.supNormOn (Set.Icc a b) f ≤
      chebyshevConstant m *
        FiniteElement.supNormOn (S.image (sigmaMap a b)) f := by
  set M : ℝ := FiniteElement.supNormOn (Set.Icc a b) f
  set M_mesh : ℝ := FiniteElement.supNormOn (S.image (sigmaMap a b)) f
  have hM_nonneg : 0 ≤ M := FiniteElement.supNormOn_nonneg f
  have hM_mesh_nonneg : 0 ≤ M_mesh := FiniteElement.supNormOn_nonneg f
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 :=
    ((isChebyshevAngleNet_def S (2 * m * n)).mp hS).1
  have hS_ne : S.Nonempty := ((isChebyshevAngleNet_def S (2 * m * n)).mp hS).2.1
  have hS_net := ((isChebyshevAngleNet_def S (2 * m * n)).mp hS).2.2
  have hbdd_mesh : BddAbove ((fun y ↦ |f y|) '' (S.image (sigmaMap a b) : Set ℝ)) :=
    ((S.image (sigmaMap a b)).finite_toSet.image _).bddAbove
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨u₀, hu₀⟩ := hS_ne
    have hσ_mem : sigmaMap a a u₀ ∈ Set.Icc a a :=
      sigmaMap_mem_Icc le_rfl hba (hS_sub hu₀)
    have hσ_eq : sigmaMap a a u₀ = a := le_antisymm hσ_mem.2 hσ_mem.1
    have ha_img : a ∈ (S.image (sigmaMap a a) : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u₀, hu₀, hσ_eq⟩)
    have ha_mem : a ∈ Set.Icc a a := ⟨le_rfl, le_rfl⟩
    have hM_eq : M = |f a| := by
      refine le_antisymm (FiniteElement.supNormOn_le_of_forall ⟨a, ha_mem⟩ fun x hx ↦ ?_)
        (FiniteElement.abs_apply_le_supNormOn
          ((isCompact_Icc.image (Real.continuous_of_isTrigPolyDegLE hf).abs).bddAbove) ha_mem)
      rw [le_antisymm hx.2 hx.1]
    have ha_le : M ≤ M_mesh := hM_eq ▸ FiniteElement.abs_apply_le_supNormOn hbdd_mesh ha_img
    have hc1 : 1 ≤ chebyshevConstant m := (one_lt_chebyshevConstant hm).le
    calc M ≤ 1 * M_mesh := by linarith
      _ ≤ chebyshevConstant m * M_mesh := mul_le_mul_of_nonneg_right hc1 hM_mesh_nonneg
  · have hf_cont : Continuous f := Real.continuous_of_isTrigPolyDegLE hf
    obtain ⟨θStar, hθStar_mem, hθStar_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hf_cont.abs.continuousOn
    have hbdd_Icc : BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) :=
      (isCompact_Icc.image hf_cont.abs).bddAbove
    have hM_eq : |f θStar| = M := le_antisymm
      (FiniteElement.abs_apply_le_supNormOn hbdd_Icc hθStar_mem)
      (FiniteElement.supNormOn_le_of_forall ⟨a, Set.left_mem_Icc.mpr hab⟩
        fun x hx ↦ hθStar_max hx)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases eq_or_lt_of_le hba with hba_eq | hba_lt
    · -- Step 1: When `b - a = 2 * π`, match `θStar` directly on the periodic circle.
      set φStar : ℝ := (a + 2 * Real.pi - θStar) / 2
      have hφStar_mem : φStar ∈ Set.Icc (0 : ℝ) Real.pi := by
        dsimp [φStar]
        exact ⟨by linarith [hθStar_mem.2], by linarith [hθStar_mem.1]⟩
      obtain ⟨u, hu_mem, hu_ang⟩ := hS_net φStar hφStar_mem
      set φ₁ : ℝ := Real.arccos u
      have hφ₁_mem : φ₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
      have hcos_φ₁ : Real.cos φ₁ = u := Real.cos_arccos (hS_sub hu_mem).1 (hS_sub hu_mem).2
      have harc_φ₁ : Real.arcsin (Real.cos φ₁) = Real.pi / 2 - φ₁ := by
        nth_rw 1 [← Real.sin_pi_div_two_sub φ₁]
        exact Real.arcsin_sin (by linarith [hφ₁_mem.2]) (by linarith [hφ₁_mem.1])
      set θ₁ : ℝ := sigmaMap a b u
      have hθ₁_eq : θ₁ = a + 2 * Real.pi - 2 * φ₁ := by
        dsimp [θ₁]
        rw [← hcos_φ₁, sigmaMap_def, show (b - a) / 4 = Real.pi / 2 by linarith,
          Real.sin_pi_div_two, one_mul, harc_φ₁]
        linarith
      have hdiff_eq : θ₁ - θStar = -2 * (φ₁ - φStar) := by
        rw [hθ₁_eq]
        dsimp [φStar]
        ring
      have hθ₁_abs : |θ₁ - θStar| ≤ 2 * (Real.pi / (2 * ((2 * m * n : ℕ) : ℝ))) := by
        rw [hdiff_eq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hu_ang (by norm_num)
      have hθ₁_dist : |θ₁ - θStar| ≤ Real.pi / (2 * (n : ℝ)) := by
        refine hθ₁_abs.trans ?_
        have h2mn : Real.pi / (2 * ((2 * m * n : ℕ) : ℝ)) ≤ Real.pi / (4 * (n : ℝ)) := by
          refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
          push_cast
          nlinarith
        calc 2 * (Real.pi / (2 * ((2 * m * n : ℕ) : ℝ)))
            ≤ 2 * (Real.pi / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_left h2mn (by norm_num)
          _ = Real.pi / (2 * (n : ℝ)) := by ring
      have hf_diff : Differentiable ℝ f := Real.differentiable_of_isTrigPolyDegLE hf
      have hf_all : ∀ t : ℝ, |f t| ≤ M := abs_le_supNormOn_Icc_of_two_pi hba_eq hf
      have hode := Real.abs_ge_mul_cos_of_isMax hn (fun t ↦ (hf_diff t).hasDerivAt)
        (Real.sq_mul_sq_add_deriv_sq_le_of_isTrigPolyDegLE hn hM_nonneg hf hf_all)
        hf_all hM_eq hθ₁_dist
      have hdist : (n : ℝ) * |θ₁ - θStar| ≤ Real.pi / (2 * (m : ℝ)) := by
        calc (n : ℝ) * |θ₁ - θStar|
            ≤ (n : ℝ) * (2 * (Real.pi / (2 * ((2 * m * n : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_left hθ₁_abs hn_pos.le
          _ = Real.pi / (2 * (m : ℝ)) := by
                push_cast
                field_simp [hm_pos.ne', hn_pos.ne']
      have hθ₁_mem : θ₁ ∈ (S.image (sigmaMap a b) : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩)
      exact supNormOn_le_chebyshevConstant_mul_of_cos_bound hm hM_nonneg hode hdist
        (FiniteElement.abs_apply_le_supNormOn hbdd_mesh hθ₁_mem)
    · -- Step 2: When `0 < b - a < 2 * π`, pull back via `σ_{[a, b]}(cos t)` and Videnskii's ODE.
      let g : ℝ → ℝ := fun t ↦ f (sigmaMap a b (Real.cos t))
      have hg_diff : Differentiable ℝ g :=
        (Real.differentiable_of_isTrigPolyDegLE hf).comp
          (differentiable_sigmaMap_comp_cos hab_lt hba_lt)
      have hg_bd : ∀ t : ℝ, |g t| ≤ M := fun t ↦
        FiniteElement.abs_apply_le_supNormOn hbdd_Icc
          (sigmaMap_mem_Icc hab hba ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩)
      have hg_ineq_all : ∀ t : ℝ,
          (((2 * n : ℕ) : ℝ) * g t) ^ 2 + (deriv g t) ^ 2 ≤ (((2 * n : ℕ) : ℝ) * M) ^ 2 := by
        refine periodic_even_sq_add_deriv_sq_le hg_diff
          (fun t ↦ by dsimp [g]; rw [Real.cos_add_two_pi])
          (fun t ↦ by dsimp [g]; rw [Real.cos_neg])
          (fun ω hω ↦ ?_)
        simpa [g, Nat.cast_mul, Nat.cast_ofNat] using
          subperiodic_trig_diff_ineq hn hab_lt hba_lt hf hω
      obtain ⟨uStar, huStar_mem, huStar_eq⟩ := sigmaMap_surjOn hab hba hθStar_mem
      set ωStar : ℝ := Real.arccos uStar
      have hωStar_mem : ωStar ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨Real.arccos_nonneg uStar, Real.arccos_le_pi uStar⟩
      have hωStar_max : |g ωStar| = M := by
        dsimp [g, ωStar]
        rw [Real.cos_arccos huStar_mem.1 huStar_mem.2, huStar_eq]
        exact hM_eq
      obtain ⟨u, hu_mem, hu_ang⟩ := hS_net ωStar hωStar_mem
      set ω₁ : ℝ := Real.arccos u
      have hcos_ω₁ : Real.cos ω₁ = u := Real.cos_arccos (hS_sub hu_mem).1 (hS_sub hu_mem).2
      have hω₁_dist : |ω₁ - ωStar| ≤ Real.pi / (2 * ((2 * n : ℕ) : ℝ)) := by
        rw [abs_sub_comm]
        refine hu_ang.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_)
        push_cast
        nlinarith
      have hode := Real.abs_ge_mul_cos_of_isMax (by omega : 1 ≤ 2 * n)
        (fun t ↦ (hg_diff t).hasDerivAt) hg_ineq_all hg_bd hωStar_max hω₁_dist
      have hdist : ((2 * n : ℕ) : ℝ) * |ω₁ - ωStar| ≤ Real.pi / (2 * (m : ℝ)) := by
        rw [abs_sub_comm]
        calc ((2 * n : ℕ) : ℝ) * |ωStar - ω₁|
            ≤ ((2 * n : ℕ) : ℝ) * (Real.pi / (2 * ((2 * m * n : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hu_ang (Nat.cast_nonneg _)
          _ = Real.pi / (2 * (m : ℝ)) := by
                push_cast
                field_simp [hm_pos.ne', hn_pos.ne']
      have hσ_mem : sigmaMap a b u ∈ (S.image (sigmaMap a b) : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩)
      have hmesh : |g ω₁| ≤ M_mesh := by
        dsimp [g]
        rw [hcos_ω₁]
        exact FiniteElement.abs_apply_le_supNormOn hbdd_mesh hσ_mem
      exact supNormOn_le_chebyshevConstant_mul_of_cos_bound hm hM_nonneg hode hdist hmesh

private lemma supNormOn_Icc_zero_pi_div_two_sin :
    FiniteElement.supNormOn (Set.Icc (0 : ℝ) (Real.pi / 2)) Real.sin = 1 := by
  have hbdd : BddAbove ((fun x ↦ |Real.sin x|) '' Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    (isCompact_Icc.image Real.continuous_sin.abs).bddAbove
  refine le_antisymm
    (FiniteElement.supNormOn_le_of_forall ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
      fun x _ ↦ Real.abs_sin_le_one x)
    ?_
  simpa using FiniteElement.abs_apply_le_supNormOn hbdd
    (Set.right_mem_Icc.mpr (by positivity : (0 : ℝ) ≤ Real.pi / 2))

private theorem exists_subperiodic_trig_mesh_witness :
    ∃ S : Finset ℝ,
      IsChebyshevAngleNet S (2 * 2 * 1) ∧
      (S.image (sigmaMap 0 (Real.pi / 2)) : Set ℝ) ⊆ Set.Icc (0 : ℝ) (Real.pi / 2) ∧
      Real.IsTrigPolyDegLE 1 Real.sin ∧
      FiniteElement.supNormOn (Set.Icc (0 : ℝ) (Real.pi / 2)) Real.sin = 1 ∧
      1 ≤ chebyshevConstant 2 *
        FiniteElement.supNormOn (S.image (sigmaMap 0 (Real.pi / 2))) Real.sin ∧
      ∀ ω ∈ Set.Icc (0 : ℝ) Real.pi,
        (2 * Real.sin (sigmaMap 0 (Real.pi / 2) (Real.cos ω))) ^ 2 +
          (deriv (fun t : ℝ ↦ Real.sin (sigmaMap 0 (Real.pi / 2) (Real.cos t))) ω) ^ 2 ≤ 4 := by
  refine ⟨chebyshevZeroFinset (2 * 2 * 1), chebyshevZeroFinset_isChebyshevAngleNet (by decide),
    ?_, ?_, supNormOn_Icc_zero_pi_div_two_sin, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u, hu, rfl⟩
    exact sigmaMap_mem_Icc (by positivity) (by linarith [Real.pi_pos])
      (chebyshevZeroFinset_subset_Icc (2 * 2 * 1) hu)
  · simpa using Real.isTrigPolyDegLE_sin (k := 1) (n := 1) le_rfl
  · have hnorm := supNormOn_Icc_le_of_isTrigPolyDegLE (by decide : 2 ≤ 2) (by decide : 1 ≤ 1)
      (by positivity : (0 : ℝ) ≤ Real.pi / 2) (by linarith [Real.pi_pos])
      (by simpa using Real.isTrigPolyDegLE_sin (k := 1) (n := 1) le_rfl)
      (chebyshevZeroFinset_isChebyshevAngleNet (by decide : 1 ≤ 2 * 2 * 1))
    rwa [supNormOn_Icc_zero_pi_div_two_sin] at hnorm
  · intro ω hω
    have hineq := subperiodic_trig_diff_ineq (by decide : 1 ≤ 1)
      (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos])
      (by simpa using Real.isTrigPolyDegLE_sin (k := 1) (n := 1) le_rfl) hω
    rw [supNormOn_Icc_zero_pi_div_two_sin] at hineq
    norm_num at hineq
    exact hineq

end SubperiodicMeshNorming

end PaperLib.NumericalAnalysis

end
