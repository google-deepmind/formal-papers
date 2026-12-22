module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum
import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

/-!
# Weak Orbits of Bounded Operators and the Badea–Müller Theorem

When the powers `L ^ j` of `L : H →L[ℂ] H` on a complex Hilbert space converge to zero in the weak
operator topology while `1 ∈ spectrum ℂ L`, individual weak orbits `j ↦ ⟪η, (L ^ j) η⟫_ℂ` can
decay arbitrarily slowly. Following Badea and Müller (*Topology Appl.* 156, 2009), we prove
uniform power boundedness, unit-disk spectral inclusion, weakly null unit approximate fixed
vectors, the Badea–Müller weak-orbit lower bound in both inner-product slots, sharpness of the
`1 / 2` exponent, and a concrete diagonal example on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Main declarations

* Uniform power boundedness and unit-disk spectral inclusion for weakly null operator powers:
  `ContinuousLinearMap.exists_pow_norm_bound_of_tendsto_inner_pow_zero`,
  `ContinuousLinearMap.spectrum_subset_closedBall_of_tendsto_inner_pow_zero`, and
`ContinuousLinearMap.exists_pow_norm_bound_and_spectrum_subset_closedBall_of_tendsto_inner_pow_zero`
* `ContinuousLinearMap.exists_unit_approx_fixed_and_small_inner_of_one_mem_spectrum`:
  simultaneously approximately fixed and finitely nearly orthogonal unit vectors.
* `ContinuousLinearMap.badea_muller_exists_weak_orbit_lower_bound`,
  `ContinuousLinearMap.badea_muller_exists_weak_orbit_lower_bound_left`:
  the Badea–Müller weak-orbit lower bound with `L ^ j` in the right or left inner-product slot.
* `ContinuousLinearMap.not_exists_norm_lt_sup_add_and_re_inner_pow_zero_gt`,
  `ContinuousLinearMap.badea_muller_sharpness_quarter_inv_succ`:
  sharpness of the `1 / 2` exponent on `⨆ j, a j` and its `1 / (4 * (j + 1))` instance.
* `ContinuousLinearMap.weakOrbitDiag`, `ContinuousLinearMap.weakOrbitDiag_def`,
  `ContinuousLinearMap.weakOrbitDiag_apply`,
  `ContinuousLinearMap.tendsto_inner_pow_weakOrbitDiag_zero`,
  `ContinuousLinearMap.one_mem_spectrum_weakOrbitDiag`,
  `ContinuousLinearMap.exists_weak_orbit_lower_bound_weakOrbitDiag`:
  concrete diagonal contraction example on `lp (fun _ : ℕ ↦ ℂ) 2`.

## References

* Moacir Aloisio, Silas L. de Carvalho, César R. de Oliveira, Edson Souza, *On spectral measures
  and convergence rates in von Neumann's Ergodic Theorem*, arXiv:2209.05290 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Uniform Power Bound, Spectral Inclusion, and Weakly Null Approximate Fixed Vectors -/

section ApproxFixed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_norm_bound_of_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) : ∃ C : ℝ, ∀ j : ℕ, ‖u j‖ ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  refine ⟨(∑ k ∈ Finset.range N, ‖u k‖) + 1, fun j ↦ ?_⟩
  by_cases hj : N ≤ j
  · have hlt : ‖u j‖ < 1 := by simpa [dist_zero_right] using hN j hj
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) ↦ norm_nonneg (u k)]
  · linarith [Finset.single_le_sum (f := fun k ↦ ‖u k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge hj))]

/-- If the powers of a bounded linear operator `L : H →L[ℂ] H` on a complex Hilbert space converge
to `0` in the weak operator topology, then `L` is uniformly power-bounded
(`∃ M ≥ 1, ∀ j, ‖L ^ j‖ ≤ M`). -/
theorem exists_pow_norm_bound_of_tendsto_inner_pow_zero
    (L : H →L[ℂ] H) (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j : ℕ, ‖L ^ j‖ ≤ M := by
  have hpt : ∀ x : H, ∃ C : ℝ, ∀ j : ℕ, ‖(L ^ j) x‖ ≤ C := fun x ↦ by
    let g : ℕ → StrongDual ℂ H := fun j ↦ InnerProductSpace.toDualMap ℂ H ((L ^ j) x)
    have hg_pt : ∀ y : H, ∃ C : ℝ, ∀ j : ℕ, ‖g j y‖ ≤ C := fun y ↦ by
      obtain ⟨C, hC⟩ := exists_norm_bound_of_tendsto_zero (hwot x y)
      refine ⟨C, fun j ↦ ?_⟩
      change ‖⟪(L ^ j) x, y⟫_ℂ‖ ≤ C
      rw [← inner_conj_symm, RCLike.norm_conj]; exact hC j
    obtain ⟨C', hC'⟩ := banach_steinhaus hg_pt
    exact ⟨C', fun j ↦ by simpa only [g, LinearIsometry.norm_map] using hC' j⟩
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := fun j : ℕ ↦ L ^ j) hpt
  exact ⟨max 1 M₀, le_max_left 1 M₀, fun j ↦ (hM₀ j).trans (le_max_right 1 M₀)⟩

/-- If the powers of a bounded linear operator `L : H →L[ℂ] H` on a complex Hilbert space converge
to `0` in the weak operator topology, then `spectrum ℂ L ⊆ Metric.closedBall 0 1`. -/
theorem spectrum_subset_closedBall_of_tendsto_inner_pow_zero
    (L : H →L[ℂ] H) (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0)) :
    spectrum ℂ L ⊆ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨M, -, hM⟩ := exists_pow_norm_bound_of_tendsto_inner_pow_zero L hwot
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  obtain ⟨j, hj⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (lt_of_not_ge hgt))
    (M + 1)).exists
  have hle : ‖z‖ ^ j ≤ M := by
    rw [← norm_pow]
    exact (spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow L j hz)).trans (hM j)
  linarith

/-- If the powers of a bounded linear operator `L : H →L[ℂ] H` on a complex Hilbert space converge
to `0` in the weak operator topology, then `L` is uniformly power-bounded
(`∃ M ≥ 1, ∀ j, ‖L ^ j‖ ≤ M`) and its complex spectrum is contained in `Metric.closedBall 0 1`. -/
theorem exists_pow_norm_bound_and_spectrum_subset_closedBall_of_tendsto_inner_pow_zero
    (L : H →L[ℂ] H) (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0)) :
    (∃ M : ℝ, 1 ≤ M ∧ ∀ j : ℕ, ‖L ^ j‖ ≤ M) ∧ spectrum ℂ L ⊆ Metric.closedBall (0 : ℂ) 1 :=
  ⟨exists_pow_norm_bound_of_tendsto_inner_pow_zero L hwot,
    spectrum_subset_closedBall_of_tendsto_inner_pow_zero L hwot⟩

private lemma adjoint_pow_eq_pow_adjoint (L : H →L[ℂ] H) (j : ℕ) :
    (L ^ j).adjoint = L.adjoint ^ j := by
  induction j with
  | zero => exact ContinuousLinearMap.adjoint_id
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ih,
      ← ContinuousLinearMap.mul_def, ← pow_succ']

omit [CompleteSpace H] in
private lemma norm_pow_apply_sub_le (L : H →L[ℂ] H) {M : ℝ}
    (hM : ∀ j : ℕ, ‖L ^ j‖ ≤ M) (x : H) (j : ℕ) :
    ‖(L ^ j) x - x‖ ≤ (j : ℝ) * M * ‖L x - x‖ := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hdecomp : (L ^ (k + 1)) x - x = (L ^ k) (L x - x) + ((L ^ k) x - x) := by
      rw [pow_succ, mul_apply_eq_comp, map_sub]; abel_nf
    have hterm : ‖(L ^ k) (L x - x)‖ ≤ M * ‖L x - x‖ :=
      ((L ^ k).le_opNorm (L x - x)).trans (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
    calc
      ‖(L ^ (k + 1)) x - x‖ ≤ ‖(L ^ k) (L x - x)‖ + ‖(L ^ k) x - x‖ := hdecomp ▸ norm_add_le _ _
      _ ≤ M * ‖L x - x‖ + (k : ℝ) * M * ‖L x - x‖ := add_le_add hterm ih
      _ = ((k + 1 : ℕ) : ℝ) * M * ‖L x - x‖ := by push_cast; ring

private lemma exists_unit_norm_apply_sub_lt (L : H →L[ℂ] H)
    (hspec_sub : spectrum ℂ L ⊆ Metric.closedBall (0 : ℂ) 1)
    (hspec : (1 : ℂ) ∈ spectrum ℂ L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : H, ‖z‖ = 1 ∧ ‖L z - z‖ < δ := by
  have h1_front : (1 : ℂ) ∈ frontier (spectrum ℂ L) := by
    refine ⟨subset_closure hspec, fun hint ↦ ?_⟩
    obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let w : ℂ := ((1 + r / 2 : ℝ) : ℂ)
    have hsub : w - 1 = ((r / 2 : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    have hw_ball : w ∈ Metric.ball (1 : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, hsub, Complex.norm_of_nonneg (by positivity)]; linarith
    have hw_le : ‖w‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hspec_sub (hball hw_ball)
    rw [Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + r / 2)] at hw_le; linarith
  obtain ⟨z, hz_norm, hz_lt⟩ := (L.mem_approximatePointSpectrum_iff_forall_pos 1).mp
    (L.frontier_spectrum_subset_approximatePointSpectrum h1_front) δ hδ
  exact ⟨z, hz_norm, by simpa only [one_smul] using hz_lt⟩

private lemma exists_convexCombination_adjoint_pow_norm_lt (L : H →L[ℂ] H)
    (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0))
    (y : H) {η : ℝ} (hη : 0 < η) :
    ∃ (J : Finset ℕ) (w : ℕ → ℝ),
      (∀ j ∈ J, 0 ≤ w j) ∧ (∑ j ∈ J, w j = 1) ∧ ‖∑ j ∈ J, w j • ((L.adjoint ^ j) y)‖ < η := by
  let v : ℕ → H := fun j ↦ (L.adjoint ^ j) y
  have hmeet : ∃ c ∈ convexHull ℝ (Set.range v), c ∈ Metric.ball (0 : H) η := by
    by_contra! hdisj
    obtain ⟨f, u, hball, hC⟩ := RCLike.geometric_hahn_banach_open (𝕜 := ℂ)
      (convex_ball (0 : H) η) Metric.isOpen_ball (convex_convexHull ℝ (Set.range v))
      (Set.disjoint_left.mpr fun a ha hc ↦ hdisj a hc ha)
    have hu_pos : 0 < u := by simpa using hball 0 (Metric.mem_ball_self hη)
    let w₀ : H := (InnerProductSpace.toDual ℂ H).symm f
    have hu_le : ∀ j : ℕ, u ≤ (⟪y, (L ^ j) w₀⟫_ℂ).re := fun j ↦ by
      have h1 : u ≤ RCLike.re (f (v j)) := hC (v j) (subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩)
      have h2 : f (v j) = ⟪w₀, v j⟫_ℂ := (InnerProductSpace.toDual_symm_apply).symm
      have h3 : ⟪w₀, v j⟫_ℂ = (starRingEnd ℂ) ⟪y, (L ^ j) w₀⟫_ℂ := by
        simp only [v, ← adjoint_pow_eq_pow_adjoint, ContinuousLinearMap.adjoint_inner_right]
        exact (inner_conj_symm _ _).symm
      rw [h2] at h1; change u ≤ (⟪w₀, v j⟫_ℂ).re at h1; rwa [h3, Complex.conj_re] at h1
    have hlim_re : Tendsto (fun j : ℕ ↦ (⟪y, (L ^ j) w₀⟫_ℂ).re) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_re.continuousAt.tendsto).comp (hwot w₀ y)
    linarith [ge_of_tendsto hlim_re (Eventually.of_forall hu_le)]
  obtain ⟨c, hcC, hc_ball⟩ := hmeet
  rw [convexHull_range_eq_exists_affineCombination] at hcC
  obtain ⟨J, w, hw_nonneg, hw_sum, hw_comb⟩ := hcC
  rw [J.affineCombination_eq_linear_combination v w hw_sum] at hw_comb
  refine ⟨J, w, hw_nonneg, hw_sum, ?_⟩
  simpa only [v, hw_comb, Metric.mem_ball, dist_zero_right] using hc_ball

/-- If `L : H →L[ℂ] H` has weakly null powers and `1 ∈ spectrum ℂ L`, then for every integer
`N : ℕ`, every finite set `F : Finset H`, and every `ε > 0`, there exists a unit vector `x : H`
such that `‖(L ^ j) x - x‖ < ε` for all `j ≤ N` and `‖⟪y, x⟫_ℂ‖ < ε` for all `y ∈ F`. -/
theorem exists_unit_approx_fixed_and_small_inner_of_one_mem_spectrum
    (L : H →L[ℂ] H) (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0))
    (hspec : (1 : ℂ) ∈ spectrum ℂ L) (N : ℕ) (F : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, ‖x‖ = 1 ∧ (∀ j ≤ N, ‖(L ^ j) x - x‖ < ε) ∧ ∀ y ∈ F, ‖⟪y, x⟫_ℂ‖ < ε := by
  classical
  obtain ⟨⟨M, hM1, hM⟩, hspec_sub⟩ :=
    exists_pow_norm_bound_and_spectrum_subset_closedBall_of_tendsto_inner_pow_zero L hwot
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hconv : ∀ y : H, ∃ p : Finset ℕ × (ℕ → ℝ),
      (∀ j ∈ p.1, 0 ≤ p.2 j) ∧ (∑ j ∈ p.1, p.2 j = 1) ∧
      ‖∑ j ∈ p.1, p.2 j • ((L.adjoint ^ j) y)‖ < ε / 2 := fun y ↦ by
    obtain ⟨J, w, hw0, hw1, hwn⟩ :=
      exists_convexCombination_adjoint_pow_norm_lt L hwot y (half_pos hε)
    exact ⟨(J, w), hw0, hw1, hwn⟩
  choose p hp_nonneg hp_sum hp_norm using hconv
  let K : ℕ := max N ((F.biUnion fun y ↦ (p y).1).sup id)
  let Y : ℝ := (∑ y ∈ F, ‖y‖) + 1
  have hY_pos : 0 < Y := by linarith [Finset.sum_nonneg fun y (_ : y ∈ F) ↦ norm_nonneg y]
  let η₁ : ℝ := min ε (ε / (2 * Y))
  have hη₁_pos : 0 < η₁ := lt_min hε (by positivity)
  let δ : ℝ := η₁ / (((K : ℝ) + 1) * M)
  obtain ⟨x, hx_norm, hx_step⟩ :=
    exists_unit_norm_apply_sub_lt L hspec_sub hspec (by positivity : 0 < δ)
  have hx_pow : ∀ j ≤ K, ‖(L ^ j) x - x‖ < η₁ := fun j hj ↦ by
    have hj_lt : (j : ℝ) < (K : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hj
    calc
      ‖(L ^ j) x - x‖ ≤ (j : ℝ) * M * ‖L x - x‖ := norm_pow_apply_sub_le L hM x j
      _ ≤ (j : ℝ) * M * δ := by gcongr
      _ < ((K : ℝ) + 1) * M * δ := by gcongr
      _ = η₁ := by dsimp only [δ]; field_simp
  refine ⟨x, hx_norm,
    fun j hj ↦ (hx_pow j (hj.trans (le_max_left N _))).trans_le (min_le_left _ _), fun y hy ↦ ?_⟩
  let J := (p y).1; let w := (p y).2
  have hdecomp : ⟪y, x⟫_ℂ = (∑ j ∈ J, (w j : ℂ) * ⟪y, x - (L ^ j) x⟫_ℂ) +
      ⟪∑ j ∈ J, w j • ((L.adjoint ^ j) y), x⟫_ℂ := by
    have hterm2 : ⟪∑ j ∈ J, w j • ((L.adjoint ^ j) y), x⟫_ℂ =
        ∑ j ∈ J, (w j : ℂ) * ⟪y, (L ^ j) x⟫_ℂ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
          ← adjoint_pow_eq_pow_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [hterm2, ← Finset.sum_add_distrib]
    have hsum_eq : (∑ j ∈ J, ((w j : ℂ) * ⟪y, x - (L ^ j) x⟫_ℂ + (w j : ℂ) * ⟪y, (L ^ j) x⟫_ℂ)) =
        (∑ j ∈ J, (w j : ℂ)) * ⟪y, x⟫_ℂ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, ← inner_add_right, sub_add_cancel]
    rw [hsum_eq, ← Complex.ofReal_sum, hp_sum y, Complex.ofReal_one, one_mul]
  have hy_le : ‖y‖ ≤ Y := by
    linarith [Finset.single_le_sum (f := fun z : H ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) hy]
  have hfirst : ‖∑ j ∈ J, (w j : ℂ) * ⟪y, x - (L ^ j) x⟫_ℂ‖ ≤ ε / 2 := by
    calc
      ‖∑ j ∈ J, (w j : ℂ) * ⟪y, x - (L ^ j) x⟫_ℂ‖ ≤ ∑ j ∈ J, w j * (ε / 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjK : j ≤ K :=
          (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨y, hy, hj⟩)).trans (le_max_right N _)
        have hpow_le : ‖x - (L ^ j) x‖ ≤ ε / (2 * Y) := by
          rw [norm_sub_rev]; exact (hx_pow j hjK).le.trans (min_le_right _ _)
        have hinner_le : ‖⟪y, x - (L ^ j) x⟫_ℂ‖ ≤ ε / 2 :=
          (norm_inner_le_norm _ _).trans
            ((mul_le_mul hy_le hpow_le (norm_nonneg _) hY_pos.le).trans_eq (by field_simp))
        rw [norm_mul, Complex.norm_of_nonneg (hp_nonneg y j hj)]
        exact mul_le_mul_of_nonneg_left hinner_le (hp_nonneg y j hj)
      _ = ε / 2 := by rw [← Finset.sum_mul, hp_sum y, one_mul]
  have hsecond : ‖⟪∑ j ∈ J, w j • ((L.adjoint ^ j) y), x⟫_ℂ‖ < ε / 2 :=
    (norm_inner_le_norm _ _).trans_lt (by rw [hx_norm, mul_one]; exact hp_norm y)
  exact ((hdecomp ▸ norm_add_le _ _).trans_lt
    (add_lt_add_of_le_of_lt hfirst hsecond)).trans_eq (add_halves ε)

end ApproxFixed

/-! ### The Badea–Müller Weak-Orbit Lower Bound and Square-Root Sharpness -/

section BadeaMuller

private lemma sum_Ico_sub {f : ℕ → ℝ} (p k : ℕ) :
    ∑ m ∈ Finset.Ico p (p + k), (f m - f (m + 1)) = f p - f (p + k) := by
  induction k with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right p n), ih]; ring

private lemma sum_Ico_half_pow_le (p q : ℕ) :
    ∑ m ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ p := by
  by_cases hpq : p ≤ q
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have hsum : ∑ m ∈ Finset.Ico p (p + k), (1 / 2 : ℝ) ^ m =
        2 * (1 / 2 : ℝ) ^ p - 2 * (1 / 2 : ℝ) ^ (p + k) := by
      rw [← sum_Ico_sub (f := fun m ↦ 2 * (1 / 2 : ℝ) ^ m) p k]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
    linarith [show 0 ≤ 2 * (1 / 2 : ℝ) ^ (p + k) by positivity]
  · rw [Finset.Ico_eq_empty (fun hlt : p < q ↦ hpq hlt.le), Finset.sum_empty]; positivity

private lemma nat_cast_div_four_pow_le (m : ℕ) :
    (m : ℝ) / (4 : ℝ) ^ (m + 2) ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    (m : ℝ) / (4 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ m / (4 : ℝ) ^ (m + 2) := by gcongr
    _ = (1 / 16 : ℝ) * ((2 : ℝ) ^ m / (4 : ℝ) ^ m) := by rw [pow_add]; ring
    _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [← div_pow]; norm_num

private lemma exists_interval_of_strictMono {N : ℕ → ℕ} (h0 : N 0 = 0) (hmono : StrictMono N)
    (j : ℕ) : ∃ r : ℕ, N r ≤ j ∧ j < N (r + 1) := by
  suffices ∀ k : ℕ, j < N k → ∃ r < k, N r ≤ j ∧ j < N (r + 1) by
    obtain ⟨r, -, hr1, hr2⟩ :=
      this (j + 1) ((Nat.lt_succ_self j).trans_le (hmono.id_le (j + 1)))
    exact ⟨r, hr1, hr2⟩
  intro k hk
  induction k with
  | zero => exact (Nat.not_lt_zero j (h0 ▸ hk)).elim
  | succ m ih =>
    by_cases hjm : j < N m
    · obtain ⟨r, hr, hr1, hr2⟩ := ih hjm; exact ⟨r, Nat.lt_succ_of_lt hr, hr1, hr2⟩
    · exact ⟨m, Nat.lt_succ_self m, le_of_not_gt hjm, hk⟩

private lemma schedule_step_bounds {B β : ℝ} (hB0 : 0 < B) (hβ : 0 < β) (r : ℕ) :
    (β * Real.sqrt B / Real.sqrt (B + r) - β * Real.sqrt B / Real.sqrt (B + (r + 1 : ℕ))) ≤
      (β * Real.sqrt B / Real.sqrt (B + (r + 1 : ℕ))) / (2 * B) ∧
    Real.sqrt (β * Real.sqrt B / Real.sqrt (B + r) -
        β * Real.sqrt B / Real.sqrt (B + (r + 1 : ℕ))) ≤
      (β * Real.sqrt B / Real.sqrt (B + (r + 1 : ℕ))) / Real.sqrt (β * B) := by
  let ur : ℝ := Real.sqrt (B + r)
  let vr : ℝ := Real.sqrt (B + (r + 1 : ℕ))
  let Tr1 : ℝ := β * Real.sqrt B / vr
  have hur_pos : 0 < ur := Real.sqrt_pos.mpr (by positivity)
  have hvr_pos : 0 < vr := Real.sqrt_pos.mpr (by positivity)
  have hur_lt_vr : ur < vr := Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith)
  have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB0.le
  have hv_sub_eq : (vr - ur) / ur = 1 / (ur * (vr + ur)) := by
    rw [div_eq_div_iff hur_pos.ne' (by positivity), one_mul, mul_comm ur, ← mul_assoc]
    calc
      (vr - ur) * (vr + ur) * ur = (vr ^ 2 - ur ^ 2) * ur := by ring
      _ = ((B + (r + 1 : ℕ)) - (B + r)) * ur := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = ur := by push_cast; ring
  have hB_le_ur : Real.sqrt B ≤ ur := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hTr1_pos : 0 < Tr1 := div_pos (by positivity) hvr_pos
  have hdiff : β * Real.sqrt B / ur - Tr1 = Tr1 * ((vr - ur) / ur) := by
    dsimp only [Tr1]; have := hur_pos.ne'; have := hvr_pos.ne'; field_simp
  have h1 : β * Real.sqrt B / ur - Tr1 ≤ Tr1 / (2 * B) := by
    have h2B_le : 2 * B ≤ ur * (vr + ur) := by
      calc
        2 * B = Real.sqrt B * (2 * Real.sqrt B) := by (conv_lhs => rw [← hsqB]); ring
        _ ≤ ur * (vr + ur) := mul_le_mul hB_le_ur (by linarith) (by positivity) hur_pos.le
    rw [hdiff, hv_sub_eq, show Tr1 / (2 * B) = Tr1 * (1 / (2 * B)) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left zero_le_one (by positivity) h2B_le) hTr1_pos.le
  refine ⟨h1, ?_⟩
  have hBv_le : Real.sqrt B * vr ≤ ur * (vr + ur) :=
    mul_le_mul hB_le_ur (by linarith) hvr_pos.le hur_pos.le
  have hT_div : Tr1 / (β * B) = 1 / (Real.sqrt B * vr) := by
    rw [div_eq_div_iff (by positivity) (by positivity), show Tr1 = β * Real.sqrt B / vr from rfl,
      div_mul_eq_mul_div, div_eq_iff hvr_pos.ne']; (conv_rhs => rw [← hsqB]); ring
  have hsq_le : β * Real.sqrt B / ur - Tr1 ≤ (Tr1 / Real.sqrt (β * B)) ^ 2 := by
    rw [hdiff, hv_sub_eq, div_pow, Real.sq_sqrt (by positivity),
      show Tr1 ^ 2 / (β * B) = Tr1 * (Tr1 / (β * B)) by ring, hT_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hBv_le) hTr1_pos.le
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

private lemma exists_badea_muller_schedule {S ε₀ M C₀ : ℝ}
    (hS : 0 < S) (hε₀ : 0 < ε₀) (hM : 0 < M) (hC₀ : 0 < C₀) :
    ∃ (T c : ℕ → ℝ), T 0 = S + 2 * ε₀ ∧ Antitone T ∧ (∀ r, 0 < T r) ∧ (∀ r, 0 < c r) ∧
      (∀ r, (c r) ^ 2 = T r - T (r + 1)) ∧ (∀ r, c r ≤ Real.sqrt (T 0)) ∧
      S + (3 / 2) * ε₀ ≤ T 1 ∧ M * (c 0) ^ 2 ≤ ε₀ / 8 ∧
      (∀ r, M * (c r) ^ 2 ≤ (1 / 8) * T (r + 1)) ∧
      (∀ r, 2 * M * C₀ * c r ≤ (1 / 8) * T (r + 1)) ∧ Tendsto T atTop (𝓝 0) := by
  let α : ℝ := S + (3 / 2) * ε₀; let β : ℝ := S + 2 * ε₀
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hdiff_pos : 0 < β ^ 2 - α ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (by dsimp [α, β]; linarith) hα_pos.le two_ne_zero)
  let B : ℝ := max (max 1 (4 * M))
    (max (max (α ^ 2 / (β ^ 2 - α ^ 2)) (4 * M * β / ε₀)) ((16 * M * C₀) ^ 2 / β))
  have hB1 : 1 ≤ B := (le_max_left 1 (4 * M)).trans (le_max_left _ _)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hB_M1 : M / (2 * B) ≤ 1 / 8 := by
    have h4M : 4 * M ≤ B := (le_max_right 1 (4 * M)).trans (le_max_left _ _)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hB_M2 : M / (2 * B) ≤ ε₀ / (8 * β) := by
    have hle : 4 * M * β / ε₀ ≤ B :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ hε₀] at hle; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hB_MC : 2 * M * C₀ / Real.sqrt (β * B) ≤ 1 / 8 := by
    have hle : (16 * M * C₀) ^ 2 / β ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hβ_pos] at hle
    have hsqrt_le : 16 * M * C₀ ≤ Real.sqrt (β * B) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 16 * M * C₀)).symm ▸ Real.sqrt_le_sqrt (by linarith)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
  let T : ℕ → ℝ := fun r ↦ β * Real.sqrt B / Real.sqrt (B + r)
  let c : ℕ → ℝ := fun r ↦ Real.sqrt (T r - T (r + 1))
  have hT_pos : ∀ r, 0 < T r := fun r ↦ by dsimp only [T]; positivity
  have hT0 : T 0 = β := by
    dsimp only [T]
    rw [Nat.cast_zero, add_zero, mul_div_cancel_right₀ β (Real.sqrt_pos.mpr hB0).ne']
  have hT_anti : Antitone T := fun r₁ r₂ hr ↦
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith [Nat.cast_le (α := ℝ).mpr hr]))
  have hT_strict : ∀ r, T (r + 1) < T r := fun r ↦
    div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith))
  have hc_pos : ∀ r, 0 < c r := fun r ↦ Real.sqrt_pos.mpr (sub_pos.mpr (hT_strict r))
  have hc_sq : ∀ r, (c r) ^ 2 = T r - T (r + 1) := fun r ↦
    Real.sq_sqrt (sub_pos.mpr (hT_strict r)).le
  have hc_le_T0 : ∀ r, c r ≤ Real.sqrt (T 0) := fun r ↦
    Real.sqrt_le_sqrt (by linarith [hT_anti (Nat.zero_le r), hT_pos (r + 1)])
  have hT1_ge : α ≤ T 1 := by
    have hle : α ^ 2 / (β ^ 2 - α ^ 2) ≤ B :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ hdiff_pos] at hle
    have hsq_le : (α * Real.sqrt (B + 1)) ^ 2 ≤ (β * Real.sqrt B) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB0.le]; linarith
    dsimp only [T]; rw [Nat.cast_one, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  have hc_bds : ∀ r, (c r) ^ 2 ≤ T (r + 1) / (2 * B) ∧ c r ≤ T (r + 1) / Real.sqrt (β * B) :=
    fun r ↦ by simpa only [hc_sq r] using schedule_step_bounds hB0 hβ_pos r
  have hMc0 : M * (c 0) ^ 2 ≤ ε₀ / 8 := by
    have hT1_le_β : T 1 ≤ β := hT0 ▸ hT_anti (Nat.zero_le 1)
    exact (mul_le_mul_of_nonneg_left (hc_bds 0).1 hM.le).trans
      ((by ring : M * (T 1 / (2 * B)) = (M / (2 * B)) * T 1).le.trans
        ((mul_le_mul hB_M2 hT1_le_β (hT_pos 1).le (by positivity)).trans_eq
          (by have := hβ_pos.ne'; field_simp)))
  have hT_zero : Tendsto T atTop (𝓝 0) := by
    have h_sqrt : Tendsto (fun q : ℕ ↦ Real.sqrt (1 / ((q : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine squeeze_zero (fun q ↦ (hT_pos q).le) (fun q ↦ ?_)
      (by simpa only [mul_zero] using h_sqrt.const_mul (β * Real.sqrt B))
    dsimp only [T]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith))
  refine ⟨T, c, hT0, hT_anti, hT_pos, hc_pos, hc_sq, hc_le_T0, hT1_ge, hMc0,
    fun r ↦ ?_, fun r ↦ ?_, hT_zero⟩
  · exact (mul_le_mul_of_nonneg_left (hc_bds r).1 hM.le).trans
      ((by ring : M * (T (r + 1) / (2 * B)) = (M / (2 * B)) * T (r + 1)).le.trans
        (mul_le_mul_of_nonneg_right hB_M1 (hT_pos (r + 1)).le))
  · exact (mul_le_mul_of_nonneg_left (hc_bds r).2 (by positivity)).trans
      ((by ring : 2 * M * C₀ * (T (r + 1) / Real.sqrt (β * B)) =
          (2 * M * C₀ / Real.sqrt (β * B)) * T (r + 1)).le.trans
        (mul_le_mul_of_nonneg_right hB_MC (hT_pos (r + 1)).le))

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma neg_mul_le_re_inner_pow (L : H →L[ℂ] H) {M U V : ℝ} (j : ℕ)
    (hM : ‖L ^ j‖ ≤ M) (hU0 : 0 ≤ U) {u v : H} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) :
    -(M * U * V) ≤ (⟪u, (L ^ j) v⟫_ℂ).re := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hn : ‖⟪u, (L ^ j) v⟫_ℂ‖ ≤ M * U * V := by
    calc
      ‖⟪u, (L ^ j) v⟫_ℂ‖ ≤ U * (‖L ^ j‖ * ‖v‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul hu ((L ^ j).le_opNorm v) (norm_nonneg _) hU0)
      _ ≤ U * (M * V) := mul_le_mul_of_nonneg_left (mul_le_mul hM hv (norm_nonneg _) hM0) hU0
      _ = M * U * V := by ring
  exact (neg_le_neg hn).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))

omit [CompleteSpace H] in
private lemma exists_next_cutoff (L : H →L[ℂ] H)
    (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0))
    (a : ℕ → ℝ) (ha_zero : Tendsto a atTop (𝓝 0)) (N_prev : ℕ) (u_cur : H) {t : ℝ} (ht : 0 < t) :
    ∃ N' : ℕ, N_prev < N' ∧
      ∀ j ≥ N', a j ≤ (1 / 8) * t ∧ ‖⟪u_cur, (L ^ j) u_cur⟫_ℂ‖ ≤ (1 / 8) * t := by
  have hpos : 0 < (1 / 8) * t := mul_pos (by norm_num) ht
  obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha_zero _ hpos
  obtain ⟨Nu, hNu⟩ := Metric.tendsto_atTop.mp (hwot u_cur u_cur) _ hpos
  refine ⟨max (N_prev + 1) (max Na Nu), Nat.lt_of_succ_le (le_max_left _ _), fun j hj ↦ ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans (by simpa [Real.dist_eq] using
      (hNa j (((le_max_left Na Nu).trans (le_max_right _ _)).trans hj)).le)
  · simpa [dist_zero_right] using
      (hNu j (((le_max_right Na Nu).trans (le_max_right _ _)).trans hj)).le

private lemma exists_step_vector (L : H →L[ℂ] H)
    (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0))
    (hspec : (1 : ℂ) ∈ spectrum ℂ L) (m N_cur : ℕ) (X : ℕ → H) (u : H) (c : ℕ → ℝ)
    {ε₀ T0 Tm : ℝ} (hc_pos : ∀ s, 0 < c s) (hc_le : ∀ s, c s ≤ Real.sqrt T0) (hT0 : 0 < T0)
    (hε₀ : 0 < ε₀) (hTm : 0 < Tm) :
    ∃ x_cur : H, ‖x_cur‖ = 1 ∧
      (∀ s < m, ‖⟪X s, x_cur⟫_ℂ‖ ≤ ε₀ / ((4 : ℝ) ^ (m + 2) * (c m + 1) * (c s + 1))) ∧
      (∀ j < N_cur, (c m) ^ 2 - (1 / 2 : ℝ) ^ (m + 4) * min ε₀ Tm ≤
        (c m) ^ 2 * (⟪x_cur, (L ^ j) x_cur⟫_ℂ).re +
          c m * (⟪u, (L ^ j) x_cur⟫_ℂ).re + c m * (⟪x_cur, (L ^ j) u⟫_ℂ).re) := by
  classical
  let τ : ℝ := (1 / 2 : ℝ) ^ (m + 4) * min ε₀ Tm
  have hτ_pos : 0 < τ := mul_pos (by positivity) (lt_min hε₀ hTm)
  have hcm_pos : 0 < c m := hc_pos m
  let ε₁ : ℝ := ε₀ / ((4 : ℝ) ^ (m + 2) * (c m + 1) * (Real.sqrt T0 + 1))
  let ε : ℝ := min ε₁ (min (τ / (3 * (c m) ^ 2)) (τ / (3 * c m)))
  let F : Finset H := (Finset.range m).image X ∪
    (Finset.range N_cur).image (fun j ↦ (L ^ j).adjoint u) ∪
    (Finset.range N_cur).image (fun j ↦ (L ^ j) u)
  obtain ⟨x_cur, hx_norm, hx_fix, hx_orth⟩ :=
    exists_unit_approx_fixed_and_small_inner_of_one_mem_spectrum L hwot hspec N_cur F
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)) : 0 < ε)
  refine ⟨x_cur, hx_norm, fun s hs ↦ ?_, fun j hj ↦ ?_⟩
  · have hs_mem : X s ∈ F := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩))
    have hcs_pos : 0 < c s := hc_pos s
    exact ((hx_orth (X s) hs_mem).le.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left hε₀.le (by positivity) (by gcongr; exact hc_le s))
  · have hfix_j : ‖(L ^ j) x_cur - x_cur‖ < τ / (3 * (c m) ^ 2) :=
      (hx_fix j hj.le).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have horth1 : ‖⟪u, (L ^ j) x_cur⟫_ℂ‖ < τ / (3 * c m) := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (hx_orth _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)))).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    have horth2 : ‖⟪x_cur, (L ^ j) u⟫_ℂ‖ < τ / (3 * c m) := by
      rw [← inner_conj_symm, RCLike.norm_conj]
      exact (hx_orth _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    have hself_re : (⟪x_cur, x_cur⟫_ℂ).re = 1 := by
      have hsq := norm_sq_eq_re_inner (𝕜 := ℂ) x_cur; rw [hx_norm, one_pow] at hsq; exact hsq.symm
    have hdiag_ge : 1 - τ / (3 * (c m) ^ 2) ≤ (⟪x_cur, (L ^ j) x_cur⟫_ℂ).re := by
      have hsplit := congrArg Complex.re (inner_sub_right x_cur ((L ^ j) x_cur) x_cur)
      simp only [Complex.sub_re, hself_re] at hsplit
      have habs : |(⟪x_cur, (L ^ j) x_cur - x_cur⟫_ℂ).re| ≤ τ / (3 * (c m) ^ 2) :=
        ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (by rw [hx_norm, one_mul]; exact hfix_j.le)
      linarith [neg_le_of_abs_le habs]
    have h1 := mul_le_mul_of_nonneg_left hdiag_ge (sq_nonneg (c m))
    have heq1 : (c m) ^ 2 * (1 - τ / (3 * (c m) ^ 2)) = (c m) ^ 2 - τ / 3 := by
      have := hcm_pos.ne'; field_simp
    have h2 := mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans horth1.le)) hcm_pos.le
    have h3 := mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans horth2.le)) hcm_pos.le
    have heq2 : c m * -(τ / (3 * c m)) = -(τ / 3) := by have := hcm_pos.ne'; field_simp
    linarith

private lemma exists_orbit_chain (L : H →L[ℂ] H)
    (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0))
    (hspec : (1 : ℂ) ∈ spectrum ℂ L) (a T c : ℕ → ℝ) (ha_zero : Tendsto a atTop (𝓝 0))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hT_pos : ∀ r, 0 < T r) (hc_pos : ∀ r, 0 < c r)
    (hc_le_T0 : ∀ r, c r ≤ Real.sqrt (T 0)) :
    ∃ (x : ℕ → H) (N : ℕ → ℕ), N 0 = 0 ∧ StrictMono N ∧
      (∀ k, ∀ j ≥ N (k + 1), a j ≤ (1 / 8) * T (k + 2) ∧
        ‖⟪∑ s ∈ Finset.range (k + 1), (c s : ℂ) • x s,
          (L ^ j) (∑ s ∈ Finset.range (k + 1), (c s : ℂ) • x s)⟫_ℂ‖ ≤ (1 / 8) * T (k + 2)) ∧
      (∀ m, ‖x m‖ = 1 ∧
        (∀ s < m, ‖⟪x s, x m⟫_ℂ‖ ≤ ε₀ / ((4 : ℝ) ^ (m + 2) * (c m + 1) * (c s + 1))) ∧
        (∀ j < N m, (c m) ^ 2 - (1 / 2 : ℝ) ^ (m + 4) * min ε₀ (T m) ≤
          (c m) ^ 2 * (⟪x m, (L ^ j) (x m)⟫_ℂ).re +
            c m * (⟪∑ s ∈ Finset.range m, (c s : ℂ) • x s, (L ^ j) (x m)⟫_ℂ).re +
            c m * (⟪x m, (L ^ j) (∑ s ∈ Finset.range m, (c s : ℂ) • x s)⟫_ℂ).re)) := by
  let nextStage : ℕ → (ℕ → H) × ℕ → (ℕ → H) × ℕ := fun m st ↦
    let u_cur : H := ∑ s ∈ Finset.range m, (c s : ℂ) • st.1 s
    let N_cur : ℕ := if m = 0 then 0
      else Classical.choose (exists_next_cutoff L hwot a ha_zero st.2 u_cur (hT_pos (m + 1)))
    let x_cur : H := Classical.choose (exists_step_vector L hwot hspec m N_cur st.1 u_cur c
      hc_pos hc_le_T0 (hT_pos 0) hε₀ (hT_pos m))
    (Function.update st.1 m x_cur, N_cur)
  let stage : ℕ → (ℕ → H) × ℕ := fun m ↦ Nat.rec ((fun _ ↦ 0), 0) nextStage m
  let x : ℕ → H := fun m ↦ (stage (m + 1)).1 m; let N : ℕ → ℕ := fun m ↦ (stage (m + 1)).2
  have hstage_eq_x : ∀ m s : ℕ, s < m → (stage m).1 s = x s := by
    intro m s hs; induction m with
    | zero => exact (Nat.not_lt_zero s hs).elim
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · change Function.update (stage k).1 k _ s = x s; rw [Function.update_of_ne hlt.ne, ih hlt]
      · rfl
  have hu_eq : ∀ m : ℕ, ∑ s ∈ Finset.range m, (c s : ℂ) • (stage m).1 s =
      ∑ s ∈ Finset.range m, (c s : ℂ) • x s := fun m ↦
    Finset.sum_congr rfl fun s hs ↦ by rw [hstage_eq_x m s (Finset.mem_range.mp hs)]
  have hN0 : N 0 = 0 := by change (nextStage 0 (stage 0)).2 = 0; simp [nextStage]
  have hN_succ : ∀ k : ℕ, N k < N (k + 1) ∧ ∀ j ≥ N (k + 1), a j ≤ (1 / 8) * T (k + 2) ∧
      ‖⟪∑ s ∈ Finset.range (k + 1), (c s : ℂ) • x s,
        (L ^ j) (∑ s ∈ Finset.range (k + 1), (c s : ℂ) • x s)⟫_ℂ‖ ≤ (1 / 8) * T (k + 2) := by
    intro k
    have hexN := exists_next_cutoff L hwot a ha_zero (stage (k + 1)).2
      (∑ s ∈ Finset.range (k + 1), (c s : ℂ) • (stage (k + 1)).1 s) (hT_pos (k + 2))
    have hdef : N (k + 1) = Classical.choose hexN := by
      change (nextStage (k + 1) (stage (k + 1))).2 = _; simp [nextStage]
    have hsp := Classical.choose_spec hexN; rwa [← hdef, hu_eq (k + 1)] at hsp
  refine ⟨x, N, hN0, strictMono_nat_of_lt_succ (fun k ↦ (hN_succ k).1),
    fun k ↦ (hN_succ k).2, fun m ↦ ?_⟩
  have hexX := exists_step_vector L hwot hspec m (N m) (stage m).1
    (∑ s ∈ Finset.range m, (c s : ℂ) • (stage m).1 s) c hc_pos hc_le_T0 (hT_pos 0) hε₀ (hT_pos m)
  have hx_def : x m = Classical.choose hexX := Function.update_self m _ (stage m).1
  have hch := Classical.choose_spec hexX; rw [← hx_def, hu_eq m] at hch
  exact ⟨hch.1, fun s hs ↦ by simpa only [hstage_eq_x m s hs] using hch.2.1 s hs, hch.2.2⟩

private lemma exists_limit_orbit_sum {T c : ℕ → ℝ} {S ε₀ : ℝ} {x : ℕ → H}
    (hε₀ : 0 < ε₀) (hT0 : T 0 = S + 2 * ε₀) (hT_pos : ∀ r, 0 < T r)
    (hc_pos : ∀ r, 0 < c r) (hc_sq : ∀ r, (c r) ^ 2 = T r - T (r + 1))
    (hT_zero : Tendsto T atTop (𝓝 0)) (hx_norm : ∀ m, ‖x m‖ = 1)
    (hx_orth : ∀ m s, s < m →
      ‖⟪x s, x m⟫_ℂ‖ ≤ ε₀ / ((4 : ℝ) ^ (m + 2) * (c m + 1) * (c s + 1))) :
    let u : ℕ → H := fun m ↦ ∑ s ∈ Finset.range m, (c s : ℂ) • x s
    ∃ η : H, Tendsto u atTop (𝓝 η) ∧ (∀ q, ‖u q‖ ≤ Real.sqrt (S + (5 / 2) * ε₀)) ∧
      ‖η‖ ≤ Real.sqrt (S + (5 / 2) * ε₀) := by
  intro u
  have hu_diff_sq : ∀ p k : ℕ, ‖u (p + k) - u p‖ ^ 2 ≤
      (T p - T (p + k)) + (ε₀ / 8) * ∑ m ∈ Finset.Ico p (p + k), (1 / 2 : ℝ) ^ m := by
    intro p k; induction k with
    | zero => simp
    | succ n ih =>
      let m := p + n
      have hu_succ : u (m + 1) - u p = (u m - u p) + (c m : ℂ) • x m := by
        dsimp only [u]; rw [Finset.sum_range_succ]; abel_nf
      have hsub_eq : u m - u p = ∑ s ∈ Finset.Ico p m, (c s : ℂ) • x s :=
        (Finset.sum_Ico_eq_sub _ (Nat.le_add_right p n)).symm
      have hnorm_cm : ‖(c m : ℂ) • x m‖ ^ 2 = T m - T (m + 1) := by
        rw [norm_smul, Complex.norm_of_nonneg (hc_pos m).le, hx_norm m, mul_one, hc_sq m]
      have hcross : 2 * (⟪u m - u p, (c m : ℂ) • x m⟫_ℂ).re ≤ (ε₀ / 8) * (1 / 2 : ℝ) ^ m := by
        have hre_le : (⟪u m - u p, (c m : ℂ) • x m⟫_ℂ).re ≤ ‖⟪u m - u p, (c m : ℂ) • x m⟫_ℂ‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        have hinner_norm : ‖⟪u m - u p, (c m : ℂ) • x m⟫_ℂ‖ ≤
            (m : ℝ) * (ε₀ / (4 : ℝ) ^ (m + 2)) := by
          rw [hsub_eq, sum_inner]
          refine ((norm_sum_le _ _).trans
            (Finset.sum_le_sum (g := fun _ ↦ ε₀ / (4 : ℝ) ^ (m + 2)) fun s hs ↦ ?_)).trans ?_
          · have hcs : 0 < c s := hc_pos s; have hcm : 0 < c m := hc_pos m
            rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul,
              Complex.norm_of_nonneg hcs.le, Complex.norm_of_nonneg hcm.le]
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hx_orth m s (Finset.mem_Ico.mp hs).2) hcm.le) hcs.le).trans ?_
            rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            have hle : c s * c m ≤ (c m + 1) * (c s + 1) :=
              (mul_le_mul (by linarith) (by linarith) hcm.le (by positivity)).trans_eq
                (mul_comm _ _)
            linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ε₀ * (4 : ℝ) ^ (m + 2))]
          · rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.Ico p m).card ≤ m := Nat.card_Ico p m ▸ Nat.sub_le m p
            gcongr
        have hmul := mul_le_mul_of_nonneg_left (nat_cast_div_four_pow_le m) hε₀.le
        linarith [show (m : ℝ) * (ε₀ / (4 : ℝ) ^ (m + 2)) =
          ε₀ * ((m : ℝ) / (4 : ℝ) ^ (m + 2)) by ring]
      change ‖u (m + 1) - u p‖ ^ 2 ≤
        (T p - T (m + 1)) + (ε₀ / 8) * ∑ r ∈ Finset.Ico p (m + 1), (1 / 2 : ℝ) ^ r
      rw [hu_succ, norm_add_sq (𝕜 := ℂ), hnorm_cm, Finset.sum_Ico_succ_top (Nat.le_add_right p n)]
      change ‖u m - u p‖ ^ 2 + 2 * (⟪u m - u p, (c m : ℂ) • x m⟫_ℂ).re + (T m - T (m + 1)) ≤ _
      linarith
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']; intro ε hε
    have hpow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmaj_zero : Tendsto (fun p : ℕ ↦ T p + (ε₀ / 4) * (1 / 2 : ℝ) ^ p) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hT_zero.add (hpow.const_mul (ε₀ / 4))
    obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp hmaj_zero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨P, fun q hq ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
    have hTP : 0 < T P := hT_pos P
    have h3 : T P + (ε₀ / 4) * (1 / 2 : ℝ) ^ P < ε ^ 2 := by
      have hdist := hP P le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    have hsum_bd := mul_le_mul_of_nonneg_left
      (sum_Ico_half_pow_le P (P + k)) (by positivity : 0 ≤ ε₀ / 8)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [hu_diff_sq P k, hT_pos (P + k)])
  have hu_norm_le : ∀ q : ℕ, ‖u q‖ ≤ Real.sqrt (S + (5 / 2) * ε₀) := fun q ↦ by
    have h0 := hu_diff_sq 0 q; rw [zero_add, show u 0 = 0 by simp [u], sub_zero] at h0
    have hsum := mul_le_mul_of_nonneg_left (sum_Ico_half_pow_le 0 q) (by positivity : 0 ≤ ε₀ / 8)
    rw [pow_zero, mul_one] at hsum; rw [← Real.sqrt_sq (norm_nonneg (u q))]
    exact Real.sqrt_le_sqrt (by linarith [hT_pos q, hT0])
  obtain ⟨η, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  exact ⟨η, hu_lim, hu_norm_le, le_of_tendsto hu_lim.norm (Eventually.of_forall hu_norm_le)⟩

omit [CompleteSpace H] in
private lemma re_inner_pow_add_smul_sub (L : H →L[ℂ] H) (j : ℕ) (u x : H) (c : ℝ) :
    (⟪u + (c : ℂ) • x, (L ^ j) (u + (c : ℂ) • x)⟫_ℂ).re - (⟪u, (L ^ j) u⟫_ℂ).re =
      c ^ 2 * (⟪x, (L ^ j) x⟫_ℂ).re + c * (⟪u, (L ^ j) x⟫_ℂ).re + c * (⟪x, (L ^ j) u⟫_ℂ).re := by
  have hexp : ⟪u + (c : ℂ) • x, (L ^ j) (u + (c : ℂ) • x)⟫_ℂ =
      ⟪u, (L ^ j) u⟫_ℂ + ((c : ℂ) ^ 2 * ⟪x, (L ^ j) x⟫_ℂ +
        (c : ℂ) * ⟪u, (L ^ j) x⟫_ℂ + (c : ℂ) * ⟪x, (L ^ j) u⟫_ℂ) := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal]
    ring
  have hre := congrArg Complex.re hexp
  simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  linarith

/-- **Badea–Müller weak-orbit lower bound**: if `L : H →L[ℂ] H` on a complex Hilbert space has
weakly null powers and `1 ∈ spectrum ℂ L`, then for every sequence `a : ℕ → ℝ` of positive real
numbers tending to `0` and every `δ > 0`, there exists `η : H` satisfying
`‖η‖ < Real.sqrt (⨆ j, a j) + δ` and `∀ j, a j < (⟪η, (L ^ j) η⟫_ℂ).re`. -/
theorem badea_muller_exists_weak_orbit_lower_bound
    (L : H →L[ℂ] H) (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0))
    (hspec : (1 : ℂ) ∈ spectrum ℂ L)
    (a : ℕ → ℝ) (ha_pos : ∀ j : ℕ, 0 < a j) (ha_zero : Tendsto a atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : H, ‖η‖ < Real.sqrt (⨆ j : ℕ, a j) + δ ∧ ∀ j : ℕ, a j < (⟪η, (L ^ j) η⟫_ℂ).re := by
  have ha_bdd : BddAbove (Set.range a) := by
    obtain ⟨C, hC⟩ := exists_norm_bound_of_tendsto_zero ha_zero
    exact ⟨C, by rintro _ ⟨j, rfl⟩; exact (le_abs_self (a j)).trans (by simpa using hC j)⟩
  let S : ℝ := ⨆ j : ℕ, a j
  have ha_le_S : ∀ j : ℕ, a j ≤ S := fun j ↦ le_ciSup ha_bdd j
  have hS_pos : 0 < S := (ha_pos 0).trans_le (ha_le_S 0)
  obtain ⟨M, hM1, hM⟩ := exists_pow_norm_bound_of_tendsto_inner_pow_zero L hwot
  let ε₀ : ℝ := δ ^ 2 / 6
  have hε₀_pos : 0 < ε₀ := by positivity
  let C₀ : ℝ := Real.sqrt (S + 3 * ε₀)
  have hC₀_pos : 0 < C₀ := Real.sqrt_pos.mpr (by positivity)
  have hC₀_lt : C₀ < Real.sqrt S + δ := by
    have hprod_pos : 0 < 2 * Real.sqrt S * δ :=
      mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hS_pos)) hδ
    have hsq_lt : S + 3 * ε₀ < (Real.sqrt S + δ) ^ 2 := by
      rw [show (Real.sqrt S + δ) ^ 2 = Real.sqrt S ^ 2 + 2 * Real.sqrt S * δ + δ ^ 2 by ring,
        Real.sq_sqrt hS_pos.le]; dsimp only [ε₀]; linarith [sq_pos_of_pos hδ]
    exact (Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq (Real.sqrt_sq (by positivity))
  obtain ⟨T, c, hT0, hT_anti, hT_pos, hc_pos, hc_sq, hc_le_T0, hT1_ge, hMc0,
      hMcr_sq, hMCcr, hT_zero⟩ :=
    exists_badea_muller_schedule hS_pos hε₀_pos (zero_lt_one.trans_le hM1) hC₀_pos
  obtain ⟨x, N, hN0, hN_mono, hN_tail, hx_spec⟩ :=
    exists_orbit_chain L hwot hspec a T c ha_zero hε₀_pos hT_pos hc_pos hc_le_T0
  let u : ℕ → H := fun m ↦ ∑ s ∈ Finset.range m, (c s : ℂ) • x s
  obtain ⟨η, hu_lim, hu_norm_le, hη_le⟩ := exists_limit_orbit_sum hε₀_pos hT0 hT_pos hc_pos hc_sq
    hT_zero (fun m ↦ (hx_spec m).1) (fun m s hs ↦ (hx_spec m).2.1 s hs)
  refine ⟨η, (hη_le.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by linarith))).trans hC₀_lt,
    fun j ↦ ?_⟩
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_interval_of_strictMono hN0 hN_mono j
  have hstep_diff : ∀ m : ℕ, (⟪u (m + 1), (L ^ j) (u (m + 1))⟫_ℂ).re - (⟪u m, (L ^ j) (u m)⟫_ℂ).re =
      (c m) ^ 2 * (⟪x m, (L ^ j) (x m)⟫_ℂ).re +
        c m * (⟪u m, (L ^ j) (x m)⟫_ℂ).re + c m * (⟪x m, (L ^ j) (u m)⟫_ℂ).re := fun m ↦ by
    simpa only [show u (m + 1) = u m + (c m : ℂ) • x m from Finset.sum_range_succ _ m] using
      re_inner_pow_add_smul_sub L j (u m) (x m) (c m)
  have htail_q : ∀ k : ℕ, (⟪u (r + 1), (L ^ j) (u (r + 1))⟫_ℂ).re + (T (r + 1) - T (r + 1 + k)) -
      (1 / 8) * min ε₀ (T (r + 1)) ≤ (⟪u (r + 1 + k), (L ^ j) (u (r + 1 + k))⟫_ℂ).re := fun k ↦ by
    have htele := sum_Ico_sub (f := fun m ↦ -(⟪u m, (L ^ j) (u m)⟫_ℂ).re) (r + 1) k
    have hsum_eq : ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k),
        (-(⟪u m, (L ^ j) (u m)⟫_ℂ).re - -(⟪u (m + 1), (L ^ j) (u (m + 1))⟫_ℂ).re) =
      ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k),
        ((⟪u (m + 1), (L ^ j) (u (m + 1))⟫_ℂ).re - (⟪u m, (L ^ j) (u m)⟫_ℂ).re) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k),
        ((c m) ^ 2 - (1 / 2 : ℝ) ^ (m + 4) * min ε₀ (T (r + 1))) ≤
      ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k),
        ((⟪u (m + 1), (L ^ j) (u (m + 1))⟫_ℂ).re - (⟪u m, (L ^ j) (u m)⟫_ℂ).re) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_ge : r + 1 ≤ m := (Finset.mem_Ico.mp hm).1; rw [hstep_diff m]
      linarith [(hx_spec m).2.2 j (hr_hi.trans_le (hN_mono.monotone hm_ge)),
        mul_le_mul_of_nonneg_left (min_le_min_left ε₀ (hT_anti hm_ge))
          (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (m + 4))]
    have h2 : ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k), (c m) ^ 2 = T (r + 1) - T (r + 1 + k) := by
      simpa only [hc_sq] using sum_Ico_sub (f := T) (r + 1) k
    have h3 : ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k), (1 / 2 : ℝ) ^ (m + 4) ≤ 1 / 8 := by
      have hrew : ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k), (1 / 2 : ℝ) ^ (m + 4) =
          (1 / 16 : ℝ) * ∑ m ∈ Finset.Ico (r + 1) (r + 1 + k), (1 / 2 : ℝ) ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
      linarith [sum_Ico_half_pow_le (r + 1) (r + 1 + k),
        pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := r + 1)]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h2] at h1
    linarith [mul_le_mul_of_nonneg_right h3 (lt_min hε₀_pos (hT_pos (r + 1))).le]
  have hu_shift : Tendsto (fun k : ℕ ↦ u (r + 1 + k)) atTop (𝓝 η) := by
    simpa only [Function.comp_def, Nat.add_comm (r + 1)] using
      hu_lim.comp (tendsto_add_atTop_nat (r + 1))
  have hT_shift : Tendsto (fun k : ℕ ↦ T (r + 1 + k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm (r + 1)] using
      hT_zero.comp (tendsto_add_atTop_nat (r + 1))
  have hη_ge : (⟪u (r + 1), (L ^ j) (u (r + 1))⟫_ℂ).re + T (r + 1) -
      (1 / 8) * min ε₀ (T (r + 1)) ≤ (⟪η, (L ^ j) η⟫_ℂ).re :=
    le_of_tendsto_of_tendsto
      (by simpa only [sub_zero] using
        (tendsto_const_nhds.add (tendsto_const_nhds.sub hT_shift)).sub tendsto_const_nhds)
      ((Complex.continuous_re.continuousAt.tendsto).comp
        (hu_shift.inner (((L ^ j).continuous.tendsto η).comp hu_shift)))
      (Eventually.of_forall htail_q)
  rcases r with _ | k
  · have hu1_norm : ‖u 1‖ ≤ c 0 := by
      rw [show u 1 = (c 0 : ℂ) • x 0 by simp [u], norm_smul,
        Complex.norm_of_nonneg (hc_pos 0).le, (hx_spec 0).1, mul_one]
    have hu1_re : -(M * (c 0) ^ 2) ≤ (⟪u 1, (L ^ j) (u 1)⟫_ℂ).re := by
      simpa [sq, mul_assoc] using
        neg_mul_le_re_inner_pow L j (hM j) (hc_pos 0).le hu1_norm hu1_norm
    linarith [min_le_left ε₀ (T 1), ha_le_S j]
  · let r := k + 1; have hNr := hN_tail k j hr_lo
    have hur_re : -((1 / 8) * T (r + 1)) ≤ (⟪u r, (L ^ j) (u r)⟫_ℂ).re :=
      (neg_le_neg hNr.2).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
    have hur_norm : ‖u r‖ ≤ C₀ := (hu_norm_le r).trans (Real.sqrt_le_sqrt (by linarith))
    have hxr_le : ‖x r‖ ≤ 1 := (hx_spec r).1.le
    have h1 := mul_le_mul_of_nonneg_left
      (neg_mul_le_re_inner_pow L j (hM j) zero_le_one hxr_le hxr_le) (sq_nonneg (c r))
    have h2 := mul_le_mul_of_nonneg_left
      (neg_mul_le_re_inner_pow L j (hM j) hC₀_pos.le hur_norm hxr_le) (hc_pos r).le
    have h3 := mul_le_mul_of_nonneg_left
      (neg_mul_le_re_inner_pow L j (hM j) zero_le_one hxr_le hur_norm) (hc_pos r).le
    linarith [hstep_diff r, hNr.1, hMcr_sq r, hMCcr r, min_le_right ε₀ (T (r + 1)), hT_pos (r + 1)]

/-- Symmetric left-slot form of `badea_muller_exists_weak_orbit_lower_bound`: if `L : H →L[ℂ] H`
satisfies `∀ x y, Tendsto (fun j ↦ ⟪(L ^ j) x, y⟫_ℂ) atTop (𝓝 0)` and `1 ∈ spectrum ℂ L`, then for
every positive sequence `a : ℕ → ℝ` tending to `0` and every `δ > 0`, there exists `η : H` with
`‖η‖ < Real.sqrt (⨆ j, a j) + δ` and `∀ j, a j < (⟪(L ^ j) η, η⟫_ℂ).re`. -/
theorem badea_muller_exists_weak_orbit_lower_bound_left
    (L : H →L[ℂ] H) (hwot : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪(L ^ j) x, y⟫_ℂ) atTop (𝓝 0))
    (hspec : (1 : ℂ) ∈ spectrum ℂ L)
    (a : ℕ → ℝ) (ha_pos : ∀ j : ℕ, 0 < a j) (ha_zero : Tendsto a atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : H, ‖η‖ < Real.sqrt (⨆ j : ℕ, a j) + δ ∧ ∀ j : ℕ, a j < (⟪(L ^ j) η, η⟫_ℂ).re := by
  have hwot_right : ∀ x y : H, Tendsto (fun j : ℕ ↦ ⟪y, (L ^ j) x⟫_ℂ) atTop (𝓝 0) := fun x y ↦ by
    have hconj : Tendsto (fun j : ℕ ↦ (starRingEnd ℂ) ⟪(L ^ j) x, y⟫_ℂ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_conj.continuousAt.tendsto).comp (hwot x y)
    exact hconj.congr fun _ ↦ inner_conj_symm _ _
  obtain ⟨η, hη_norm, hη_inner⟩ :=
    badea_muller_exists_weak_orbit_lower_bound L hwot_right hspec a ha_pos ha_zero hδ
  refine ⟨η, hη_norm, fun j ↦ ?_⟩
  rw [← inner_conj_symm, Complex.conj_re]; exact hη_inner j

end Complete

section Sharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Sharpness of the exponent `1 / 2` on `⨆ j, a j` in Badea–Müller: for any complex inner product
space `E`, any `L : E →L[ℂ] E`, any bounded-above sequence `a : ℕ → ℝ` of positive reals, and any
`δ > 0` satisfying `(⨆ j, a j) + δ ≤ Real.sqrt (a 0)`, no vector `η : E` satisfies both
`‖η‖ < (⨆ j, a j) + δ` and `a 0 < (⟪η, (L ^ 0) η⟫_ℂ).re`. -/
theorem not_exists_norm_lt_sup_add_and_re_inner_pow_zero_gt
    (L : E →L[ℂ] E) (a : ℕ → ℝ) (ha_pos : ∀ j : ℕ, 0 < a j)
    (ha_bdd : BddAbove (Set.range a)) {δ : ℝ} (hδ : 0 < δ)
    (h_le : (⨆ j : ℕ, a j) + δ ≤ Real.sqrt (a 0)) :
    ¬ ∃ η : E, ‖η‖ < (⨆ j : ℕ, a j) + δ ∧ a 0 < (⟪η, (L ^ 0) η⟫_ℂ).re := by
  rintro ⟨η, hη_norm, hη_inner⟩
  have ha0 : 0 < a 0 := ha_pos 0
  have hsum_pos : 0 < (⨆ j : ℕ, a j) + δ := add_pos (lt_of_lt_of_le ha0 (le_ciSup ha_bdd 0)) hδ
  have hsq_le : ((⨆ j : ℕ, a j) + δ) ^ 2 ≤ a 0 :=
    (pow_le_pow_left₀ hsum_pos.le h_le 2).trans_eq (Real.sq_sqrt ha0.le)
  have hnorm_sq_lt : ‖η‖ ^ 2 < ((⨆ j : ℕ, a j) + δ) ^ 2 :=
    pow_lt_pow_left₀ hη_norm (norm_nonneg η) two_ne_zero
  have hinner_eq : (⟪η, (L ^ 0) η⟫_ℂ).re = ‖η‖ ^ 2 := by
    rw [pow_zero, one_apply_eq_self]; exact (norm_sq_eq_re_inner (𝕜 := ℂ) η).symm
  exact lt_irrefl (a 0) ((hη_inner.trans_eq hinner_eq).trans_le (hnorm_sq_lt.le.trans hsq_le))

/-- Concrete sharpness witness `a j = 1 / (4 * (j + 1))` and `δ = 1 / 8`: `a` is positive and tends
to `0`, yet for every `L : E →L[ℂ] E` no vector `η : E` satisfies both
`‖η‖ < (⨆ j, a j) + 1 / 8` and `∀ j, a j < (⟪(L ^ j) η, η⟫_ℂ).re`. -/
theorem badea_muller_sharpness_quarter_inv_succ (L : E →L[ℂ] E) :
    let a : ℕ → ℝ := fun j ↦ 1 / (4 * ((j : ℝ) + 1))
    (∀ j : ℕ, 0 < a j) ∧ Tendsto a atTop (𝓝 0) ∧
      ¬ ∃ η : E, ‖η‖ < (⨆ j : ℕ, a j) + (1 / 8 : ℝ) ∧ ∀ j : ℕ, a j < (⟪(L ^ j) η, η⟫_ℂ).re := by
  intro a
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ by dsimp only [a]; positivity
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
    exact h2.congr fun j ↦ by dsimp only [a]; field_simp
  have ha_le : ∀ j : ℕ, a j ≤ 1 / 4 := fun j ↦
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have ha_bdd : BddAbove (Set.range a) := ⟨1 / 4, by rintro _ ⟨j, rfl⟩; exact ha_le j⟩
  have hsup_le : (⨆ j : ℕ, a j) ≤ 1 / 4 := ciSup_le ha_le
  have hsqrt_a0 : Real.sqrt (a 0) = 1 / 2 := by
    rw [show a 0 = 1 / 4 by dsimp [a]; norm_num,
      Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  refine ⟨ha_pos, ha_zero, fun ⟨η, hη_norm, hη_all⟩ ↦ ?_⟩
  refine not_exists_norm_lt_sup_add_and_re_inner_pow_zero_gt L a ha_pos ha_bdd
    (by norm_num : (0 : ℝ) < 1 / 8) (by rw [hsqrt_a0]; linarith) ⟨η, hη_norm, ?_⟩
  simpa only [pow_zero, one_apply_eq_self] using hη_all 0

end Sharpness

end BadeaMuller

/-! ### Concrete Diagonal Example on `ℓ²(ℕ, ℂ)` -/

section Witness

private lemma norm_one_sub_inv_add_two (k : ℕ) :
    ‖(1 - 1 / ((k : ℝ) + 2) : ℂ)‖ = 1 - 1 / ((k : ℝ) + 2) := by
  have h_eq : (1 - 1 / ((k : ℝ) + 2) : ℂ) = ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) := by
    push_cast; rfl
  have hle : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [h_eq, Complex.norm_of_nonneg (by linarith)]

private def weakOrbitDiagSeq : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp only; rw [norm_one_sub_inv_add_two k]
    linarith [show 0 < 1 / ((k : ℝ) + 2) by positivity]⟩⟩

/-- Diagonal contraction on `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`) with `k`-th eigenvalue
`1 - 1 / (k + 2)`, serving as a concrete infinite-dimensional witness for the Badea–Müller
weak-orbit theorem. -/
def weakOrbitDiag : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM weakOrbitDiagSeq

/-- Coordinate formula defining `weakOrbitDiag` on `ℓ²(ℕ, ℂ)`. -/
theorem weakOrbitDiag_def (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(weakOrbitDiag x) = fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2) : ℂ) * x k := by
  ext k; change lp.diagonalCLM weakOrbitDiagSeq x k = _; rw [lp.diagonalCLM_apply]; rfl

@[simp, grind =]
theorem weakOrbitDiag_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    weakOrbitDiag x k = (1 - 1 / ((k : ℝ) + 2) : ℂ) * x k :=
  congrFun (weakOrbitDiag_def x) k

private lemma weakOrbitDiag_pow_single (j k : ℕ) (z : ℂ) :
    (weakOrbitDiag ^ j) (lp.single 2 k z) = lp.single 2 k ((weakOrbitDiagSeq k) ^ j * z) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change lp.diagonalCLM weakOrbitDiagSeq _ = _
    rw [lp.diagonalCLM_single, ← mul_assoc, ← pow_succ']

/-- The powers of `weakOrbitDiag` on `ℓ²(ℕ, ℂ)` converge to `0` in the weak operator topology. -/
theorem tendsto_inner_pow_weakOrbitDiag_zero (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun j : ℕ ↦ ⟪y, (weakOrbitDiag ^ j) x⟫_ℂ) atTop (𝓝 0) := by
  have hnorm_le : ‖weakOrbitDiag‖ ≤ 1 := by
    change ‖lp.diagonalCLM (p := 2) weakOrbitDiagSeq‖ ≤ 1; rw [lp.norm_diagonalCLM (p := 2)]
    refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    change ‖(1 - 1 / ((k : ℝ) + 2) : ℂ)‖ ≤ 1
    rw [norm_one_sub_inv_add_two k]; linarith [show 0 < 1 / ((k : ℝ) + 2) by positivity]
  have hpow_le : ∀ j : ℕ, ‖weakOrbitDiag ^ j‖ ≤ 1 := fun j ↦ by
    induction j with
    | zero => exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    | succ n ih =>
      exact pow_succ' weakOrbitDiag n ▸ (norm_mul_le _ _).trans
        ((mul_le_mul hnorm_le ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hstrong : Tendsto (fun j : ℕ ↦ (weakOrbitDiag ^ j) x) atTop (𝓝 0) := by
    refine lp.tendsto_apply_of_tendsto_apply_single (p := 2) (by norm_num)
      (g := (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (Eventually.of_forall hpow_le) (fun k z ↦ ?_) x
    rw [zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hcoeff_lt : ‖weakOrbitDiagSeq k‖ < 1 := by
      change ‖(1 - 1 / ((k : ℝ) + 2) : ℂ)‖ < 1
      rw [norm_one_sub_inv_add_two k]; linarith [show 0 < 1 / ((k : ℝ) + 2) by positivity]
    have hpow_zero : Tendsto (fun j : ℕ ↦ ‖weakOrbitDiagSeq k‖ ^ j * ‖z‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hcoeff_lt).mul_const ‖z‖
    exact hpow_zero.congr fun j ↦ by
      rw [weakOrbitDiag_pow_single, lp.norm_single (by norm_num), norm_mul, norm_pow]
  simpa only [inner_zero_right] using tendsto_const_nhds.inner hstrong

/-- `1` lies in the complex spectrum of `weakOrbitDiag` on `ℓ²(ℕ, ℂ)`. -/
theorem one_mem_spectrum_weakOrbitDiag : (1 : ℂ) ∈ spectrum ℂ weakOrbitDiag := by
  change (1 : ℂ) ∈ spectrum ℂ (lp.diagonalCLM (p := 2) weakOrbitDiagSeq)
  rw [lp.mem_spectrum_diagonalCLM_iff]
  have h_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun k ↦ by simp; ring
  have h_cplx : Tendsto (fun k : ℕ ↦ weakOrbitDiagSeq k) atTop (𝓝 (1 : ℂ)) := by
    simpa [Function.comp_def, weakOrbitDiagSeq] using
      (Complex.continuous_ofReal.continuousAt.tendsto).comp
        (by simpa only [sub_zero] using tendsto_const_nhds.sub h_inv :
          Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1))
  exact mem_closure_of_tendsto h_cplx (Eventually.of_forall fun k ↦ ⟨k, rfl⟩)

/-- On the nontrivial infinite-dimensional Hilbert space `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`), for
every positive sequence `a : ℕ → ℝ` tending to `0` and every `δ > 0`, `weakOrbitDiag` admits
`η : lp (fun _ : ℕ ↦ ℂ) 2` satisfying `‖η‖ < Real.sqrt (⨆ j, a j) + δ` and
`∀ j, a j < (⟪η, (weakOrbitDiag ^ j) η⟫_ℂ).re`. -/
theorem exists_weak_orbit_lower_bound_weakOrbitDiag
    (a : ℕ → ℝ) (ha_pos : ∀ j : ℕ, 0 < a j) (ha_zero : Tendsto a atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) ∧ ∃ η : lp (fun _ : ℕ ↦ ℂ) 2,
      ‖η‖ < Real.sqrt (⨆ j : ℕ, a j) + δ ∧
        ∀ j : ℕ, a j < (⟪η, (weakOrbitDiag ^ j) η⟫_ℂ).re := by
  refine ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ ?_⟩,
    badea_muller_exists_weak_orbit_lower_bound weakOrbitDiag
      tendsto_inner_pow_weakOrbitDiag_zero one_mem_spectrum_weakOrbitDiag a ha_pos ha_zero hδ⟩
  have h1 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by simp [lp.norm_single]
  rw [h, norm_zero] at h1; norm_num at h1

end Witness

end ContinuousLinearMap
