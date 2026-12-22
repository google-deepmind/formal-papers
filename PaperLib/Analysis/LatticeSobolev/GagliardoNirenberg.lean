/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LatticeSobolev.Basic
public import PaperLib.Analysis.LatticeSobolev.LoomisWhitney

/-!
# Whole-Lattice Discrete Sobolev, Gagliardo–Nirenberg, and Test-Profile Scaling on `ℤ^N`

This module extends the finite-support discrete Sobolev (`N ≥ 3`) and `L²`-critical
Gagliardo–Nirenberg (`N ≥ 1`) inequalities from `LoomisWhitney.lean` to the full spaces
`Memℓp u 2` and `LatticeH1 N`, constructs mass-normalized flat cube and discrete pyramid test
sequences in `LatticeH1 N`, and establishes hypothesis-sharpness counterexamples.

## Main declarations

* `LatticeSobolev.continuous_dirichletEnergy_latticeH1`,
  `LatticeSobolev.continuous_dirichletEnergy_lp2`:
  continuity of `dirichletEnergy` on `LatticeH1 N` and `lp (fun _ : Fin N → ℤ ↦ ℝ) 2`.
* `LatticeSobolev.summable_rpow_sobolev`, `LatticeSobolev.tsum_rpow_sobolev_le_dirichletEnergy`,
  `LatticeSobolev.rpow_tsum_rpow_sobolev_le_dirichletEnergy`,
  `LatticeSobolev.memℓp_sobolev_of_memℓp_two`,
  `LatticeSobolev.norm_lp_sobolev_sq_le_dirichletEnergy`,
  `LatticeSobolev.LatticeH1.summable_rpow_sobolev`,
  `LatticeSobolev.LatticeH1.tsum_rpow_sobolev_le`, `LatticeSobolev.LatticeH1.norm_lp_sobolev_sq_le`:
  whole-lattice spatial (`3 ≤ N`) discrete Sobolev `H¹(ℤ^N) → ℓ^{2N/(N-2)}(ℤ^N)` inequality in
  both power-sum and squared-norm forms with explicit constant `sobolevSqConst N`.
* `LatticeSobolev.summable_rpow_critical`, `LatticeSobolev.tsum_rpow_critical_le_dirichletEnergy`,
  `LatticeSobolev.tsum_rpow_six_le_dirichletEnergy`, `LatticeSobolev.two_le_ofReal_critical`,
  `LatticeSobolev.LatticeH1.summable_rpow_critical`,
  `LatticeSobolev.LatticeH1.tsum_rpow_critical_le`,
  `LatticeSobolev.LatticeH1.norm_lp_critical_rpow_le`: whole-lattice `L²`-critical discrete
  Gagliardo–Nirenberg inequality across all dimensions `1 ≤ N` on `Memℓp u 2` and `LatticeH1 N` in
  series and `lp`-norm forms.
* `LatticeSobolev.normalizedCube`, `LatticeSobolev.LatticeH1.normalizedCube`,
  `LatticeSobolev.LatticeH1.finite_support_normalizedCube`,
  `LatticeSobolev.LatticeH1.norm_lp2_normalizedCube_sq`,
  `LatticeSobolev.LatticeH1.abs_normalizedCube_le`,
  `LatticeSobolev.LatticeH1.dirichletEnergy_normalizedCube`: mass-normalized flat cube test profiles
  on
  `{0, ..., k - 1}^N` with exact `ℓ²` mass `m` and exact Dirichlet energy `2 * N * m / k`.
* `LatticeSobolev.pyramidRaw`, `LatticeSobolev.normalizedPyramid`,
  `LatticeSobolev.LatticeH1.normalizedPyramid`,
  `LatticeSobolev.exists_normalizedPyramid_bounds`: mass-normalized discrete pyramid (tent) test
  profiles
  witnessing the `L²`-critical `k⁻²` scaling of both `dirichletEnergy` and the `ℓ^{2 + 4/N}` power
  sum while `‖u_k‖_{ℓ^∞} → 0`.
* `LatticeSobolev.not_summable_rpow_critical_const_one`,
  `LatticeSobolev.not_exists_tsum_sq_le_mul_dirichletEnergy`: sharpness of the `Memℓp u 2`
  hypothesis on
  the constant function `1` and nonexistence of a homogeneous `ℓ²` Poincaré inequality on `ℤ^N`.

## References

* Zhentao He, Chao Ji, Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger
  equations on lattice graphs*, arXiv:2507.01591 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal lp

namespace LatticeSobolev

/-! ### 1. Continuity of Dirichlet Energy and Cube Truncation Approximation -/

section Truncation

/-- On `LatticeH1 N`, the discrete Dirichlet energy equals `‖u‖² - ‖latticeH1EquivLp2 N u‖²`. -/
theorem LatticeH1.dirichletEnergy_eq_norm_sq_sub {N : ℕ} (u : LatticeH1 N) :
    dirichletEnergy u = ‖u‖ ^ 2 - ‖latticeH1EquivLp2 N u‖ ^ 2 := by
  rw [LatticeH1.norm_sq_eq, LatticeH1.tsum_sq_eq_norm_toLp_sq, latticeH1EquivLp2_apply]
  ring

/-- The discrete Dirichlet energy is continuous on `LatticeH1 N`. -/
theorem continuous_dirichletEnergy_latticeH1 (N : ℕ) :
    Continuous fun u : LatticeH1 N ↦ dirichletEnergy u := by
  have heq : (fun u : LatticeH1 N ↦ dirichletEnergy u) =
      fun u : LatticeH1 N ↦ ‖u‖ ^ 2 - ‖latticeH1EquivLp2 N u‖ ^ 2 :=
    funext LatticeH1.dirichletEnergy_eq_norm_sq_sub
  rw [heq]
  exact (continuous_norm.pow 2).sub
    ((continuous_norm.comp (latticeH1EquivLp2 N).continuous).pow 2)

/-- The discrete Dirichlet energy is continuous on `lp (fun _ : Fin N → ℤ ↦ ℝ) 2`. -/
theorem continuous_dirichletEnergy_lp2 (N : ℕ) :
    Continuous fun f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 ↦ dirichletEnergy ⇑f := by
  have heq : (fun f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 ↦ dirichletEnergy ⇑f) =
      (fun u : LatticeH1 N ↦ dirichletEnergy u) ∘ (latticeH1EquivLp2 N).symm :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (continuous_dirichletEnergy_latticeH1 N).comp (latticeH1EquivLp2 N).symm.continuous

private def symmBoxFinset (N R : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

private lemma mem_symmBoxFinset_iff {N R : ℕ} {x : Fin N → ℤ} :
    x ∈ symmBoxFinset N R ↔ ∀ i : Fin N, (x i).natAbs ≤ R := by
  simp only [symmBoxFinset, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i ↦ ?_
  omega

private lemma card_symmBoxFinset (N R : ℕ) :
    (symmBoxFinset N R).card = (2 * R + 1) ^ N := by
  simp only [symmBoxFinset, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private lemma tendsto_symmBoxFinset_atTop (N : ℕ) :
    Tendsto (symmBoxFinset N) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup fun x ↦ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs, fun R hR x hx ↦ ?_⟩
  rw [mem_symmBoxFinset_iff]
  intro i
  exact ((Finset.le_sup (f := fun j : Fin N ↦ (x j).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun y : Fin N → ℤ ↦ Finset.univ.sup fun j ↦ (y j).natAbs) hx)).trans hR

private def cubeTrunc (N : ℕ) (u : (Fin N → ℤ) → ℝ) (R : ℕ) : (Fin N → ℤ) → ℝ :=
  Set.indicator {x : Fin N → ℤ | ∀ i : Fin N, (x i).natAbs ≤ R} u

private lemma finite_support_cubeTrunc {N : ℕ} (u : (Fin N → ℤ) → ℝ) (R : ℕ) :
    (Function.support (cubeTrunc N u R)).Finite := by
  refine (symmBoxFinset N R).finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, mem_symmBoxFinset_iff]
  exact Set.indicator_apply_ne_zero.mp hx |>.1

private def cubeTruncLp {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) (R : ℕ) :
    lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
  ∑ x ∈ symmBoxFinset N R, lp.single 2 x (f x)

private lemma coe_cubeTruncLp {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) (R : ℕ) :
    ⇑(cubeTruncLp f R) = cubeTrunc N (⇑f) R := by
  classical
  ext y
  have hsum : (cubeTruncLp f R : (Fin N → ℤ) → ℝ) y =
      ∑ x ∈ symmBoxFinset N R, (lp.single 2 x (f x) : (Fin N → ℤ) → ℝ) y := by
    dsimp [cubeTruncLp]
    induction symmBoxFinset N R using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
      simp only [lp.coeFn_single]
  rw [hsum]
  simp only [lp.coeFn_single]
  by_cases hy : y ∈ symmBoxFinset N R
  · rw [Finset.sum_eq_single y]
    · have hy' : y ∈ {x : Fin N → ℤ | ∀ i : Fin N, (x i).natAbs ≤ R} :=
        mem_symmBoxFinset_iff.mp hy
      simp [cubeTrunc, Set.indicator_of_mem hy']
    · intro x _ hxy
      exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hxy.symm (f x)
    · exact fun h ↦ absurd hy h
  · rw [Finset.sum_eq_zero]
    · have hy' : y ∉ {x : Fin N → ℤ | ∀ i : Fin N, (x i).natAbs ≤ R} :=
        fun h ↦ hy (mem_symmBoxFinset_iff.mpr h)
      simp [cubeTrunc, Set.indicator_of_notMem hy']
    · intro x hx
      have hxy : y ≠ x := fun h ↦ hy (h ▸ hx)
      exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hxy (f x)

private lemma tendsto_cubeTruncLp {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    Tendsto (cubeTruncLp f) atTop (𝓝 f) :=
  (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) f).comp (tendsto_symmBoxFinset_atTop N)

private lemma tendsto_dirichletEnergy_cubeTrunc {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Tendsto (fun R : ℕ ↦ dirichletEnergy (cubeTrunc N u R)) atTop (𝓝 (dirichletEnergy u)) := by
  let f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 := ⟨u, hu⟩
  have hcont := ((continuous_dirichletEnergy_lp2 N).tendsto f).comp (tendsto_cubeTruncLp f)
  exact hcont.congr fun R ↦ congrArg dirichletEnergy (coe_cubeTruncLp f R)

private lemma lp2_tsum_sq_eq_norm_sq {N : ℕ} (f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    (∑' x : Fin N → ℤ, (f x) ^ 2) = ‖f‖ ^ 2 :=
  LatticeH1.tsum_sq_eq_norm_toLp_sq ⟨f⟩

private lemma tendsto_tsum_sq_cubeTrunc {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Tendsto (fun R : ℕ ↦ ∑' x : Fin N → ℤ, (cubeTrunc N u R x) ^ 2)
      atTop (𝓝 (∑' x : Fin N → ℤ, (u x) ^ 2)) := by
  let f : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 := ⟨u, hu⟩
  have hnorm : Tendsto (fun R : ℕ ↦ ‖cubeTruncLp f R‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto f).comp (tendsto_cubeTruncLp f)
  have hrhs : (∑' x : Fin N → ℤ, (u x) ^ 2) = ‖f‖ ^ 2 := lp2_tsum_sq_eq_norm_sq f
  rw [hrhs]
  refine hnorm.congr fun R ↦ ?_
  rw [← lp2_tsum_sq_eq_norm_sq (cubeTruncLp f R), coe_cubeTruncLp]
  simp only [f, lp.coe_mk]

private lemma sum_rpow_eq_sum_cubeTrunc_of_le {N : ℕ} (u : (Fin N → ℤ) → ℝ) (p : ℝ)
    (S : Finset (Fin N → ℤ)) {R : ℕ}
    (hR : S.sup (fun x ↦ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs) ≤ R) :
    ∑ x ∈ S, |u x| ^ p = ∑ x ∈ S, |cubeTrunc N u R x| ^ p := by
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_mem : x ∈ {y : Fin N → ℤ | ∀ i : Fin N, (y i).natAbs ≤ R} := fun i ↦
    ((Finset.le_sup (f := fun j : Fin N ↦ (x j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun y : Fin N → ℤ ↦ Finset.univ.sup fun j ↦ (y j).natAbs) hx)).trans hR
  simp [cubeTrunc, Set.indicator_of_mem hx_mem]

private lemma summable_abs_rpow_of_finite_support {N : ℕ} {v : (Fin N → ℤ) → ℝ}
    (hv : (Function.support v).Finite) {p : ℝ} (hp : 0 < p) :
    Summable fun x : Fin N → ℤ ↦ |v x| ^ p := by
  refine summable_of_ne_finset_zero (s := hv.toFinset) fun x hx ↦ ?_
  have hvx : v x = 0 := by
    by_contra hne
    exact hx (hv.mem_toFinset.mpr hne)
  simp [hvx, Real.zero_rpow hp.ne']

end Truncation

/-! ### 2. Whole-Lattice Discrete Sobolev (`N ≥ 3`) & `L²`-Critical Gagliardo–Nirenberg (`N ≥ 1`) -/

section WholeLatticeInequalities

private lemma finset_sum_rpow_sobolev_le {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) (S : Finset (Fin N → ℤ)) :
    ∑ x ∈ S, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) ≤
      discreteSobolevConst N * (dirichletEnergy u) ^ ((N : ℝ) / ((N : ℝ) - 2)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set p : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  set α : ℝ := (N : ℝ) / ((N : ℝ) - 2)
  have hp_pos : 0 < p := by positivity
  have hα_pos : 0 < α := by positivity
  let R₀ : ℕ := S.sup fun x ↦ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs
  have hev : ∀ᶠ R : ℕ in atTop, ∑ x ∈ S, |u x| ^ p ≤
      discreteSobolevConst N * (dirichletEnergy (cubeTrunc N u R)) ^ α := by
    refine eventually_ge_atTop R₀ |>.mono fun R hR ↦ ?_
    have hfin := finite_support_cubeTrunc u R
    have hmem2 : Memℓp (cubeTrunc N u R) 2 := (memℓp_zero hfin).of_exponent_ge bot_le
    calc
      ∑ x ∈ S, |u x| ^ p
          = ∑ x ∈ S, |cubeTrunc N u R x| ^ p := sum_rpow_eq_sum_cubeTrunc_of_le u p S hR
      _ ≤ ∑' x : Fin N → ℤ, |cubeTrunc N u R x| ^ p :=
          (summable_abs_rpow_of_finite_support hfin hp_pos).sum_le_tsum S
            fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      _ ≤ discreteSobolevConst N *
            (∑ i : Fin N, ∑' x : Fin N → ℤ,
              (cubeTrunc N u R (x + Pi.single i 1) - cubeTrunc N u R x) ^ 2) ^ α :=
          tsum_rpow_sobolev_le_of_finiteSupport hN hfin
      _ = discreteSobolevConst N * (dirichletEnergy (cubeTrunc N u R)) ^ α := by
          rw [dirichletEnergy_eq_sum_coord_diff hmem2]
  have htend : Tendsto
      (fun R : ℕ ↦ discreteSobolevConst N * (dirichletEnergy (cubeTrunc N u R)) ^ α)
      atTop (𝓝 (discreteSobolevConst N * (dirichletEnergy u) ^ α)) :=
    ((Real.continuous_rpow_const hα_pos.le).tendsto (dirichletEnergy u) |>.comp
      (tendsto_dirichletEnergy_cubeTrunc hu)).const_mul (discreteSobolevConst N)
  exact ge_of_tendsto htend hev

/-- For `N ≥ 3` and `u ∈ ℓ²(ℤ^N)`, the critical Sobolev power `x ↦ |u x| ^ (2N / (N - 2))` is
summable on `ℤ^N`. -/
theorem summable_rpow_sobolev {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Summable fun x : Fin N → ℤ ↦ |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) :=
  summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (finset_sum_rpow_sobolev_le hN hu)

/-- **Whole-Lattice Discrete Sobolev Inequality (`N ≥ 3`, Power-Sum Form)**: for `N ≥ 3` and any
`u ∈ ℓ²(ℤ^N)`,
`∑' x, |u x| ^ (2N / (N - 2)) ≤ discreteSobolevConst N * (dirichletEnergy u) ^ (N / (N - 2))`. -/
theorem tsum_rpow_sobolev_le_dirichletEnergy {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    ∑' x : Fin N → ℤ, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) ≤
      discreteSobolevConst N * (dirichletEnergy u) ^ ((N : ℝ) / ((N : ℝ) - 2)) :=
  Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (finset_sum_rpow_sobolev_le hN hu)

/-- **Whole-Lattice Discrete Sobolev Inequality (`N ≥ 3`, Squared-Norm Form)**: for `N ≥ 3` and any
`u ∈ ℓ²(ℤ^N)`,
`(∑' x, |u x| ^ (2N / (N - 2))) ^ ((N - 2) / N) ≤ sobolevSqConst N * dirichletEnergy u`. -/
theorem rpow_tsum_rpow_sobolev_le_dirichletEnergy {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    (∑' x : Fin N → ℤ, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2))) ^ (((N : ℝ) - 2) / (N : ℝ)) ≤
      sobolevSqConst N * dirichletEnergy u := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hle := Real.rpow_le_rpow
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (tsum_rpow_sobolev_le_dirichletEnergy hN hu)
    (by positivity : (0 : ℝ) ≤ ((N : ℝ) - 2) / (N : ℝ))
  refine hle.trans_eq ?_
  rw [Real.mul_rpow (discreteSobolevConst_pos hN).le
      (Real.rpow_nonneg (dirichletEnergy_nonneg u) _),
    discreteSobolevConst_def,
    ← Real.rpow_mul (sobolevSqConst_pos hN).le,
    ← Real.rpow_mul (dirichletEnergy_nonneg u)]
  have hexp : (N : ℝ) / ((N : ℝ) - 2) * (((N : ℝ) - 2) / (N : ℝ)) = 1 := by
    field_simp [hN_pos.ne', hN2_pos.ne']
  rw [hexp, Real.rpow_one, Real.rpow_one]

/-- For `N ≥ 3`, the critical Sobolev exponent `ENNReal.ofReal (2N / (N - 2))` dominates `2`. -/
theorem two_le_ofReal_sobolev {N : ℕ} (hN : 3 ≤ N) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  rw [← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hN2_pos]
  linarith

/-- For `N ≥ 3` and `u ∈ ℓ²(ℤ^N)`, `u` belongs to `ℓ^{2N/(N-2)}(ℤ^N)`. -/
theorem memℓp_sobolev_of_memℓp_two {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Memℓp u (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2))) :=
  hu.of_exponent_ge (two_le_ofReal_sobolev hN)

/-- **`lp`-Norm Squared Form of the Whole-Lattice Discrete Sobolev Inequality (`N ≥ 3`)**: for
`N ≥ 3` and every `u ∈ ℓ²(ℤ^N)`, `‖u‖_{ℓ^{2*}} ^ 2 ≤ sobolevSqConst N * dirichletEnergy u`. -/
theorem norm_lp_sobolev_sq_le_dirichletEnergy {N : ℕ} (hN : 3 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    ‖(⟨u, memℓp_sobolev_of_memℓp_two hN hu⟩ :
        lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2))))‖ ^ 2 ≤
      sobolevSqConst N * dirichletEnergy u := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set pstar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hp_pos : 0 < pstar := by positivity
  have htoReal : (ENNReal.ofReal pstar).toReal = pstar := ENNReal.toReal_ofReal hp_pos.le
  let v : lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal pstar) :=
    ⟨u, memℓp_sobolev_of_memℓp_two hN hu⟩
  have hnorm : ‖v‖ ^ 2 = (∑' x : Fin N → ℤ, |u x| ^ pstar) ^ (((N : ℝ) - 2) / (N : ℝ)) := by
    have hn := lp.norm_eq_tsum_rpow (by rw [htoReal]; exact hp_pos) v
    rw [htoReal] at hn
    have hcoe : (∑' x : Fin N → ℤ, ‖v x‖ ^ pstar) = ∑' x : Fin N → ℤ, |u x| ^ pstar := rfl
    rw [hn, hcoe, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; dsimp [pstar]; field_simp [hN_pos.ne', hN2_pos.ne']
  rw [hnorm]
  exact rpow_tsum_rpow_sobolev_le_dirichletEnergy hN hu

/-- Summability of the critical Sobolev power `|u x| ^ (2N / (N - 2))` for `u : LatticeH1 N`
when `N ≥ 3`. -/
theorem LatticeH1.summable_rpow_sobolev {N : ℕ} (hN : 3 ≤ N) (u : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) :=
  LatticeSobolev.summable_rpow_sobolev hN u.memℓp

/-- Whole-lattice discrete Sobolev inequality (power-sum form) for `u : LatticeH1 N` (`N ≥ 3`). -/
theorem LatticeH1.tsum_rpow_sobolev_le {N : ℕ} (hN : 3 ≤ N) (u : LatticeH1 N) :
    ∑' x : Fin N → ℤ, |u x| ^ (2 * (N : ℝ) / ((N : ℝ) - 2)) ≤
      discreteSobolevConst N * (dirichletEnergy u) ^ ((N : ℝ) / ((N : ℝ) - 2)) :=
  tsum_rpow_sobolev_le_dirichletEnergy hN u.memℓp

/-- Whole-lattice discrete Sobolev inequality (squared-norm form) for `u : LatticeH1 N` (`N ≥ 3`).
-/
theorem LatticeH1.norm_lp_sobolev_sq_le {N : ℕ} (hN : 3 ≤ N) (u : LatticeH1 N) :
    ‖lp.inclusionLinearMap ℝ (fun _ : Fin N → ℤ ↦ ℝ) (two_le_ofReal_sobolev hN)
        (latticeH1EquivLp2 N u)‖ ^ 2 ≤
      sobolevSqConst N * dirichletEnergy u := by
  have heq : lp.inclusionLinearMap ℝ (fun _ : Fin N → ℤ ↦ ℝ) (two_le_ofReal_sobolev hN)
      (latticeH1EquivLp2 N u) = ⟨⇑u, memℓp_sobolev_of_memℓp_two hN u.memℓp⟩ := lp.ext rfl
  rw [heq]
  exact norm_lp_sobolev_sq_le_dirichletEnergy hN u.memℓp

private lemma finset_sum_rpow_critical_le {N : ℕ} (hN : 1 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) (S : Finset (Fin N → ℤ)) :
    ∑ x ∈ S, |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤
      discreteGNConst N * dirichletEnergy u *
        (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set p : ℝ := 2 + (4 : ℝ) / (N : ℝ)
  set β : ℝ := (2 : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := by positivity
  have hβ_pos : 0 < β := by positivity
  let R₀ : ℕ := S.sup fun x ↦ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs
  have hev : ∀ᶠ R : ℕ in atTop, ∑ x ∈ S, |u x| ^ p ≤
      discreteGNConst N * dirichletEnergy (cubeTrunc N u R) *
        (∑' x : Fin N → ℤ, (cubeTrunc N u R x) ^ 2) ^ β := by
    refine eventually_ge_atTop R₀ |>.mono fun R hR ↦ ?_
    have hfin := finite_support_cubeTrunc u R
    have hmem2 : Memℓp (cubeTrunc N u R) 2 := (memℓp_zero hfin).of_exponent_ge bot_le
    calc
      ∑ x ∈ S, |u x| ^ p
          = ∑ x ∈ S, |cubeTrunc N u R x| ^ p := sum_rpow_eq_sum_cubeTrunc_of_le u p S hR
      _ ≤ ∑' x : Fin N → ℤ, |cubeTrunc N u R x| ^ p :=
          (summable_abs_rpow_of_finite_support hfin hp_pos).sum_le_tsum S
            fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      _ ≤ discreteGNConst N *
            (∑ i : Fin N, ∑' x : Fin N → ℤ,
              (cubeTrunc N u R (x + Pi.single i 1) - cubeTrunc N u R x) ^ 2) *
            (∑' x : Fin N → ℤ, (cubeTrunc N u R x) ^ 2) ^ β :=
          tsum_rpow_critical_le_of_finiteSupport hN hfin
      _ = discreteGNConst N * dirichletEnergy (cubeTrunc N u R) *
            (∑' x : Fin N → ℤ, (cubeTrunc N u R x) ^ 2) ^ β := by
          rw [dirichletEnergy_eq_sum_coord_diff hmem2]
  have htend_dir : Tendsto (fun R : ℕ ↦ discreteGNConst N * dirichletEnergy (cubeTrunc N u R))
      atTop (𝓝 (discreteGNConst N * dirichletEnergy u)) :=
    (tendsto_dirichletEnergy_cubeTrunc hu).const_mul (discreteGNConst N)
  have htend_l2 : Tendsto (fun R : ℕ ↦ (∑' x : Fin N → ℤ, (cubeTrunc N u R x) ^ 2) ^ β)
      atTop (𝓝 ((∑' x : Fin N → ℤ, (u x) ^ 2) ^ β)) :=
    ((Real.continuous_rpow_const hβ_pos.le).tendsto _).comp (tendsto_tsum_sq_cubeTrunc hu)
  exact ge_of_tendsto (htend_dir.mul htend_l2) hev

/-- For `N ≥ 1` and `u ∈ ℓ²(ℤ^N)`, the `L²`-critical power `x ↦ |u x| ^ (2 + 4 / N)` is summable
on `ℤ^N`. -/
theorem summable_rpow_critical {N : ℕ} (hN : 1 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    Summable fun x : Fin N → ℤ ↦ |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
  summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (finset_sum_rpow_critical_le hN hu)

/-- **Whole-Lattice `L²`-Critical Discrete Gagliardo–Nirenberg Inequality (`N ≥ 1`)**: for `N ≥ 1`
and every `u ∈ ℓ²(ℤ^N)`,
`∑' x, |u x| ^ (2 + 4 / N) ≤ discreteGNConst N * dirichletEnergy u * (∑' x, (u x) ^ 2) ^ (2 / N)`.
-/
theorem tsum_rpow_critical_le_dirichletEnergy {N : ℕ} (hN : 1 ≤ N)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u 2) :
    ∑' x : Fin N → ℤ, |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤
      discreteGNConst N * dirichletEnergy u *
        (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ)) :=
  Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (finset_sum_rpow_critical_le hN hu)

/-- **One-Dimensional (`N = 1`) Mass-Critical Discrete Gagliardo–Nirenberg Inequality**: for every
`u ∈ ℓ²(ℤ¹)`, `∑' x, |u x| ^ 6 ≤ dirichletEnergy u * (∑' x, (u x) ^ 2) ^ 2`. -/
theorem tsum_rpow_six_le_dirichletEnergy {u : (Fin 1 → ℤ) → ℝ} (hu : Memℓp u 2) :
    ∑' x : Fin 1 → ℤ, |u x| ^ (6 : ℝ) ≤
      dirichletEnergy u * (∑' x : Fin 1 → ℤ, (u x) ^ 2) ^ 2 := by
  have h := tsum_rpow_critical_le_dirichletEnergy (N := 1) le_rfl hu
  have hexp1 : (2 : ℝ) + (4 : ℝ) / ((1 : ℕ) : ℝ) = 6 := by norm_num
  have hexp2 : (2 : ℝ) / ((1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rwa [hexp1, hexp2, Real.rpow_natCast, discreteGNConst_one, one_mul] at h

/-- For every dimension `N : ℕ`, the `L²`-critical exponent `ENNReal.ofReal (2 + 4 / N)` dominates
`2`. -/
theorem two_le_ofReal_critical (N : ℕ) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + (4 : ℝ) / (N : ℝ)) := by
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

/-- Summability of the `L²`-critical power `x ↦ |u x| ^ (2 + 4 / N)` for `u : LatticeH1 N` when
`N ≥ 1`. -/
theorem LatticeH1.summable_rpow_critical {N : ℕ} (hN : 1 ≤ N) (u : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
  LatticeSobolev.summable_rpow_critical hN u.memℓp

/-- **`L²`-Critical Discrete Gagliardo–Nirenberg Inequality on `LatticeH1 N` (`N ≥ 1`)**: for
`N ≥ 1` and every `u : LatticeH1 N`, `∑' x, |u x| ^ (2 + 4 / N)` is at most
`discreteGNConst N * dirichletEnergy u * ‖latticeH1EquivLp2 N u‖ ^ (4 / N)`. -/
theorem LatticeH1.tsum_rpow_critical_le {N : ℕ} (hN : 1 ≤ N) (u : LatticeH1 N) :
    ∑' x : Fin N → ℤ, |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤
      discreteGNConst N * dirichletEnergy u *
        ‖latticeH1EquivLp2 N u‖ ^ ((4 : ℝ) / (N : ℝ)) := by
  have hpow : (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ)) =
      ‖latticeH1EquivLp2 N u‖ ^ ((4 : ℝ) / (N : ℝ)) := by
    rw [LatticeH1.tsum_sq_eq_norm_toLp_sq, ← latticeH1EquivLp2_apply,
      ← Real.rpow_natCast ‖latticeH1EquivLp2 N u‖ 2,
      ← Real.rpow_mul (norm_nonneg (latticeH1EquivLp2 N u))]
    congr 1
    push_cast
    ring
  rw [← hpow]
  exact tsum_rpow_critical_le_dirichletEnergy hN u.memℓp

/-- `lp`-norm form of the `L²`-critical discrete Gagliardo–Nirenberg inequality on `LatticeH1 N`
(`N ≥ 1`) for `p = ENNReal.ofReal (2 + 4 / N)`. -/
theorem LatticeH1.norm_lp_critical_rpow_le {N : ℕ} (hN : 1 ≤ N) (u : LatticeH1 N) :
    ‖lp.inclusionLinearMap ℝ (fun _ : Fin N → ℤ ↦ ℝ) (two_le_ofReal_critical N)
        (latticeH1EquivLp2 N u)‖ ^ (2 + (4 : ℝ) / (N : ℝ)) ≤
      discreteGNConst N * dirichletEnergy u *
        ‖latticeH1EquivLp2 N u‖ ^ ((4 : ℝ) / (N : ℝ)) := by
  let v := lp.inclusionLinearMap ℝ (fun _ : Fin N → ℤ ↦ ℝ) (two_le_ofReal_critical N)
    (latticeH1EquivLp2 N u)
  have hp_pos : (0 : ℝ) < 2 + (4 : ℝ) / (N : ℝ) := by positivity
  have htoReal : (ENNReal.ofReal (2 + (4 : ℝ) / (N : ℝ))).toReal = 2 + (4 : ℝ) / (N : ℝ) :=
    ENNReal.toReal_ofReal hp_pos.le
  have hp_toReal : 0 < (ENNReal.ofReal (2 + (4 : ℝ) / (N : ℝ))).toReal := by
    rw [htoReal]
    exact hp_pos
  have hnorm := lp.norm_rpow_eq_tsum hp_toReal v
  rw [htoReal] at hnorm
  have hcoe : (∑' x : Fin N → ℤ, ‖v x‖ ^ (2 + (4 : ℝ) / (N : ℝ))) =
      ∑' x : Fin N → ℤ, |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
    tsum_congr fun x ↦ by
      simp [v, Real.norm_eq_abs, lp.inclusionLinearMap_apply, lp.inclusion_apply]
  rw [hnorm, hcoe]
  exact u.tsum_rpow_critical_le hN

end WholeLatticeInequalities

/-! ### 3. Mass-Normalized Flat Cube Test Profiles on `LatticeH1 N` -/

section NormalizedCube

private def cubeBoxFinset (N k : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Ico (0 : ℤ) (k : ℤ)

private lemma mem_cubeBoxFinset_iff {N k : ℕ} {x : Fin N → ℤ} :
    x ∈ cubeBoxFinset N k ↔ ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ) := by
  simp [cubeBoxFinset, Fintype.mem_piFinset, Finset.mem_Ico]

private lemma card_cubeBoxFinset (N k : ℕ) :
    (cubeBoxFinset N k).card = k ^ N := by
  simp [cubeBoxFinset, Fintype.card_piFinset, Int.card_Ico]

/-- Mass-normalized flat discrete cube profile on `{0, ..., k - 1}^N ⊂ ℤ^N`, equal to
`√m * k ^ (-N / 2)` on `{x | ∀ i, 0 ≤ x i ∧ x i < k}` and `0` elsewhere. -/
def normalizedCube (N : ℕ) (m : ℝ) (k : ℕ) : (Fin N → ℤ) → ℝ :=
  Set.indicator {x : Fin N → ℤ | ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)}
    fun _ ↦ Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2)

theorem normalizedCube_def (N : ℕ) (m : ℝ) (k : ℕ) :
    normalizedCube N m k =
      Set.indicator {x : Fin N → ℤ | ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)}
        fun _ ↦ Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2) :=
  rfl

/-- Evaluation of `normalizedCube` inside `{0, ..., k - 1}^N`. -/
theorem normalizedCube_apply_of_mem {N : ℕ} {m : ℝ} {k : ℕ} {x : Fin N → ℤ}
    (hx : ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)) :
    normalizedCube N m k x = Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2) :=
  Set.indicator_of_mem hx _

/-- `normalizedCube N m k` vanishes outside `{0, ..., k - 1}^N`. -/
theorem normalizedCube_apply_of_notMem {N : ℕ} {m : ℝ} {k : ℕ} {x : Fin N → ℤ}
    (hx : ¬ (∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ))) :
    normalizedCube N m k x = 0 :=
  Set.indicator_of_notMem hx _

/-- Pointwise nonnegativity of `normalizedCube`. -/
theorem normalizedCube_nonneg (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) :
    0 ≤ normalizedCube N m k x := by
  by_cases hx : ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)
  · rw [normalizedCube_apply_of_mem hx]
    exact mul_nonneg (Real.sqrt_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  · rw [normalizedCube_apply_of_notMem hx]

/-- The support of `normalizedCube N m k` is contained in `{x | ∀ i, 0 ≤ x i ∧ x i < k}`. -/
theorem support_normalizedCube_subset (N : ℕ) (m : ℝ) (k : ℕ) :
    Function.support (normalizedCube N m k) ⊆
      {x : Fin N → ℤ | ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)} :=
  Set.support_indicator_subset

/-- `normalizedCube N m k` has finite support for all `N`, `m`, and `k`. -/
theorem finite_support_normalizedCube (N : ℕ) (m : ℝ) (k : ℕ) :
    (Function.support (normalizedCube N m k)).Finite := by
  refine (cubeBoxFinset N k).finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, mem_cubeBoxFinset_iff]
  exact support_normalizedCube_subset N m k hx

/-- `normalizedCube N m k` belongs to `ℓ^p(ℤ^N)` for every `p : ℝ≥0∞`. -/
theorem memℓp_normalizedCube (N : ℕ) (m : ℝ) (k : ℕ) (p : ℝ≥0∞) :
    Memℓp (normalizedCube N m k) p :=
  (memℓp_zero (finite_support_normalizedCube N m k)).of_exponent_ge bot_le

/-- Mass-normalized flat discrete cube profile lifted to `LatticeH1 N`. -/
def LatticeH1.normalizedCube (N : ℕ) (m : ℝ) (k : ℕ) : LatticeH1 N :=
  ⟨⟨LatticeSobolev.normalizedCube N m k, memℓp_normalizedCube N m k 2⟩⟩

theorem LatticeH1.normalizedCube_def (N : ℕ) (m : ℝ) (k : ℕ) :
    LatticeH1.normalizedCube N m k =
      ⟨⟨LatticeSobolev.normalizedCube N m k, memℓp_normalizedCube N m k 2⟩⟩ :=
  rfl

@[simp, grind =]
theorem LatticeH1.coe_normalizedCube (N : ℕ) (m : ℝ) (k : ℕ) :
    (LatticeH1.normalizedCube N m k : (Fin N → ℤ) → ℝ) = LatticeSobolev.normalizedCube N m k :=
  rfl

@[simp, grind =]
theorem LatticeH1.normalizedCube_apply (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) :
    LatticeH1.normalizedCube N m k x = LatticeSobolev.normalizedCube N m k x :=
  rfl

/-- `LatticeH1.normalizedCube N m k` has finite support and vanishes outside
`{x | ∀ i, 0 ≤ x i ∧ x i < k}`. -/
theorem LatticeH1.finite_support_normalizedCube (N : ℕ) (m : ℝ) (k : ℕ) :
    (Function.support (LatticeH1.normalizedCube N m k)).Finite :=
  LatticeSobolev.finite_support_normalizedCube N m k

/-- `LatticeH1.normalizedCube N m k` vanishes outside `{x | ∀ i, 0 ≤ x i ∧ x i < k}`. -/
theorem LatticeH1.normalizedCube_apply_of_notMem {N : ℕ} {m : ℝ} {k : ℕ} {x : Fin N → ℤ}
    (hx : ¬ (∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ))) :
    LatticeH1.normalizedCube N m k x = 0 :=
  LatticeSobolev.normalizedCube_apply_of_notMem hx

/-- Pointwise nonnegativity of `LatticeH1.normalizedCube`. -/
theorem LatticeH1.normalizedCube_nonneg (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) :
    0 ≤ LatticeH1.normalizedCube N m k x :=
  LatticeSobolev.normalizedCube_nonneg N m k x

/-- Uniform `ℓ^∞` bound `|LatticeH1.normalizedCube N m k x| ≤ √m * k ^ (-N / 2)`. -/
theorem LatticeH1.abs_normalizedCube_le (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) :
    |LatticeH1.normalizedCube N m k x| ≤ Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2) := by
  rw [LatticeH1.normalizedCube_apply, abs_of_nonneg (LatticeSobolev.normalizedCube_nonneg N m k x)]
  by_cases hx : ∀ i : Fin N, 0 ≤ x i ∧ x i < (k : ℤ)
  · rw [LatticeSobolev.normalizedCube_apply_of_mem hx]
  · rw [LatticeSobolev.normalizedCube_apply_of_notMem hx]
    exact mul_nonneg (Real.sqrt_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg k) _)

/-- Exact `ℓ²` mass `‖latticeH1EquivLp2 N (LatticeH1.normalizedCube N m k)‖ ^ 2 = m` for
`0 ≤ m` and `1 ≤ k`. -/
theorem LatticeH1.norm_lp2_normalizedCube_sq {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    ‖latticeH1EquivLp2 N (LatticeH1.normalizedCube N m k)‖ ^ 2 = m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [latticeH1EquivLp2_apply, ← LatticeH1.tsum_sq_eq_norm_toLp_sq, LatticeH1.coe_normalizedCube]
  rw [tsum_eq_sum (s := cubeBoxFinset N k)]
  · have hval : ∀ x ∈ cubeBoxFinset N k,
        (LatticeSobolev.normalizedCube N m k x) ^ 2 = m * (k : ℝ) ^ (-(N : ℝ)) := fun x hx ↦ by
      rw [LatticeSobolev.normalizedCube_apply_of_mem (mem_cubeBoxFinset_iff.mp hx), mul_pow,
        Real.sq_sqrt hm, ← Real.rpow_natCast ((k : ℝ) ^ (-(N : ℝ) / 2)) 2,
        ← Real.rpow_mul hk_pos.le]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hval, Finset.sum_const, card_cubeBoxFinset, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, mul_comm ((k : ℝ) ^ N) m, mul_assoc, ← Real.rpow_natCast (k : ℝ) N,
      ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  · intro x hx
    rw [mem_cubeBoxFinset_iff] at hx
    rw [LatticeSobolev.normalizedCube_apply_of_notMem hx, zero_pow two_ne_zero]

/-- Exact discrete Dirichlet energy
`dirichletEnergy (LatticeH1.normalizedCube N m k) = 2 * N * m / k` for `0 ≤ m` and `1 ≤ k`. -/
theorem LatticeH1.dirichletEnergy_normalizedCube {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletEnergy (LatticeH1.normalizedCube N m k) = 2 * (N : ℝ) * m / (k : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let u : (Fin N → ℤ) → ℝ := LatticeSobolev.normalizedCube N m k
  let c : ℝ := Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2)
  have hc_sq : c ^ 2 = m * (k : ℝ) ^ (-(N : ℝ)) := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt hm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le]
    congr 2; push_cast; ring
  rw [LatticeH1.coe_normalizedCube,
    dirichletEnergy_eq_sum_coord_diff (memℓp_normalizedCube N m k 2)]
  change (∑ i : Fin N, ∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) =
    2 * (N : ℝ) * m / (k : ℝ)
  have hcoord : ∀ i : Fin N,
      (∑' x : Fin N → ℤ, (u (x + Pi.single i 1) - u x) ^ 2) = 2 * m / (k : ℝ) := fun i ↦ by
    let e : Fin N → ℤ := Pi.single i (1 : ℤ)
    change (∑' x : Fin N → ℤ, (u (x + e) - u x) ^ 2) = 2 * m / (k : ℝ)
    let S_neg : Finset (Fin N → ℤ) :=
      Fintype.piFinset fun j : Fin N ↦ if j = i then {(-1 : ℤ)} else Finset.Ico (0 : ℤ) (k : ℤ)
    let S_pos : Finset (Fin N → ℤ) :=
      Fintype.piFinset fun j : Fin N ↦
        if j = i then {((k : ℤ) - 1)} else Finset.Ico (0 : ℤ) (k : ℤ)
    have hdisj : Disjoint S_neg S_pos := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Fintype.mem_piFinset.mp hx1) i
      have h2 := (Fintype.mem_piFinset.mp hx2) i
      simp only [↓reduceIte, Finset.mem_singleton] at h1 h2
      omega
    have hval_neg : ∀ x ∈ S_neg, (u (x + e) - u x) ^ 2 = c ^ 2 := fun x hx ↦ by
      have hx_all := Fintype.mem_piFinset.mp hx
      have hxi : x i = -1 := by simpa using hx_all i
      have hx_not : ¬ (∀ j : Fin N, 0 ≤ x j ∧ x j < (k : ℤ)) := fun h ↦ by
        have := (h i).1; omega
      have hx1_mem : ∀ j : Fin N, 0 ≤ (x + e) j ∧ (x + e) j < (k : ℤ) := by
        intro j
        rcases eq_or_ne i j with rfl | hij
        · simp only [e, Pi.add_apply, Pi.single_eq_same, hxi]
          omega
        · have hj := hx_all j
          simp only [hij.symm, ↓reduceIte, Finset.mem_Ico] at hj
          simpa [e, Pi.single_eq_of_ne hij.symm] using hj
      dsimp only [u]
      rw [LatticeSobolev.normalizedCube_apply_of_mem hx1_mem,
        LatticeSobolev.normalizedCube_apply_of_notMem hx_not, sub_zero]
    have hval_pos : ∀ x ∈ S_pos, (u (x + e) - u x) ^ 2 = c ^ 2 := fun x hx ↦ by
      have hx_all := Fintype.mem_piFinset.mp hx
      have hxi : x i = (k : ℤ) - 1 := by simpa using hx_all i
      have hx_mem : ∀ j : Fin N, 0 ≤ x j ∧ x j < (k : ℤ) := by
        intro j
        rcases eq_or_ne i j with rfl | hij
        · omega
        · have hj := hx_all j
          simpa [hij.symm] using hj
      have hx1_not : ¬ (∀ j : Fin N, 0 ≤ (x + e) j ∧ (x + e) j < (k : ℤ)) := fun h ↦ by
        have := (h i).2
        simp only [e, Pi.add_apply, Pi.single_eq_same, hxi] at this
        omega
      dsimp only [u]
      rw [LatticeSobolev.normalizedCube_apply_of_notMem hx1_not,
        LatticeSobolev.normalizedCube_apply_of_mem hx_mem]
      ring
    have hzero : ∀ x ∉ S_neg ∪ S_pos, (u (x + e) - u x) ^ 2 = 0 := fun x hx ↦ by
      rw [Finset.mem_union, not_or] at hx
      have hsame : (∀ j : Fin N, 0 ≤ (x + e) j ∧ (x + e) j < (k : ℤ)) ↔
          (∀ j : Fin N, 0 ≤ x j ∧ x j < (k : ℤ)) := by
        by_cases hother : ∀ j : Fin N, j ≠ i → 0 ≤ x j ∧ x j < (k : ℤ)
        · have hne_neg : x i ≠ -1 := fun hxi ↦ hx.1 <| Fintype.mem_piFinset.mpr fun j ↦ by
            rcases eq_or_ne i j with rfl | hij
            · simp [hxi]
            · simpa [hij.symm] using hother j hij.symm
          have hne_pos : x i ≠ (k : ℤ) - 1 := fun hxi ↦ hx.2 <| Fintype.mem_piFinset.mpr fun j ↦ by
            rcases eq_or_ne i j with rfl | hij
            · simp [hxi]
            · simpa [hij.symm] using hother j hij.symm
          constructor
          · intro h1 j
            rcases eq_or_ne i j with rfl | hij
            · have hi := h1 i
              simp only [e, Pi.add_apply, Pi.single_eq_same] at hi
              omega
            · exact hother j hij.symm
          · intro h0 j
            rcases eq_or_ne i j with rfl | hij
            · have hi := h0 i
              simp only [e, Pi.add_apply, Pi.single_eq_same]
              omega
            · simpa [e, Pi.single_eq_of_ne hij.symm] using hother j hij.symm
        · push Not at hother
          rcases hother with ⟨j, hji, hj_bad⟩
          constructor <;> intro h
          · have h' := h j
            simp only [e, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero] at h'
            omega
          · have h' := h j
            omega
      dsimp only [u]
      by_cases h0 : ∀ j : Fin N, 0 ≤ x j ∧ x j < (k : ℤ)
      · rw [LatticeSobolev.normalizedCube_apply_of_mem (hsame.mpr h0),
          LatticeSobolev.normalizedCube_apply_of_mem h0, sub_self, zero_pow two_ne_zero]
      · rw [LatticeSobolev.normalizedCube_apply_of_notMem (mt hsame.mp h0),
          LatticeSobolev.normalizedCube_apply_of_notMem h0, sub_self, zero_pow two_ne_zero]
    have hcard_neg : ((S_neg.card : ℕ) : ℝ) * (k : ℝ) = (k : ℝ) ^ N := by
      have hcard : S_neg.card = ∏ j : Fin N, if j = i then 1 else k := by
        simp only [S_neg, Fintype.card_piFinset]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [Int.card_Ico]
      rw [hcard, Nat.cast_prod]
      have hprod_erase : (∏ j : Fin N, ((if j = i then 1 else k : ℕ) : ℝ)) =
          ∏ _j ∈ Finset.univ.erase i, (k : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, Nat.cast_one, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [Finset.ne_of_mem_erase hj]
      rw [hprod_erase, mul_comm, Finset.mul_prod_erase Finset.univ (fun _ ↦ (k : ℝ))
        (Finset.mem_univ i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcard_pos : ((S_pos.card : ℕ) : ℝ) * (k : ℝ) = (k : ℝ) ^ N := by
      have hcard : S_pos.card = ∏ j : Fin N, if j = i then 1 else k := by
        simp only [S_pos, Fintype.card_piFinset]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [Int.card_Ico]
      rw [hcard, Nat.cast_prod]
      have hprod_erase : (∏ j : Fin N, ((if j = i then 1 else k : ℕ) : ℝ)) =
          ∏ _j ∈ Finset.univ.erase i, (k : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, Nat.cast_one, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [Finset.ne_of_mem_erase hj]
      rw [hprod_erase, mul_comm, Finset.mul_prod_erase Finset.univ (fun _ ↦ (k : ℝ))
        (Finset.mem_univ i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hkN_mul_c : (k : ℝ) ^ N * c ^ 2 = m := by
      rw [hc_sq, ← mul_assoc, mul_comm ((k : ℝ) ^ N) m, mul_assoc, ← Real.rpow_natCast (k : ℝ) N,
        ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [tsum_eq_sum (s := S_neg ∪ S_pos) hzero, Finset.sum_union hdisj,
      Finset.sum_congr rfl hval_neg, Finset.sum_congr rfl hval_pos,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    apply mul_right_cancel₀ hk_pos.ne'
    calc
      ((S_neg.card : ℝ) * c ^ 2 + (S_pos.card : ℝ) * c ^ 2) * (k : ℝ)
          = ((S_neg.card : ℝ) * (k : ℝ) + (S_pos.card : ℝ) * (k : ℝ)) * c ^ 2 := by ring
      _ = 2 * ((k : ℝ) ^ N * c ^ 2) := by rw [hcard_neg, hcard_pos]; ring
      _ = 2 * m := by rw [hkN_mul_c]
      _ = 2 * m / (k : ℝ) * (k : ℝ) := (div_mul_cancel₀ (2 * m) hk_pos.ne').symm
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Upper bound `dirichletEnergy (LatticeH1.normalizedCube N m k) ≤ 2 * N * m / k` for `0 ≤ m`
and `1 ≤ k`. -/
theorem LatticeH1.dirichletEnergy_normalizedCube_le {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletEnergy (LatticeH1.normalizedCube N m k) ≤ 2 * (N : ℝ) * m / (k : ℝ) :=
  (LatticeH1.dirichletEnergy_normalizedCube hm hk).le

end NormalizedCube

/-! ### 4. Mass-Normalized Discrete Pyramid Test Profiles and Critical `k⁻²` Scaling -/

section NormalizedPyramid

/-- Unnormalized discrete pyramid (tent) profile on `ℤ^N`, equal to `0` when `k = 0` and
`max 0 (1 - (sup_i |x_i|) / k)` for `k ≥ 1`. -/
def pyramidRaw (N k : ℕ) (x : Fin N → ℤ) : ℝ :=
  if k = 0 then 0
  else max 0 (1 - ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) / (k : ℝ))

theorem pyramidRaw_def (N k : ℕ) (x : Fin N → ℤ) :
    pyramidRaw N k x =
      if k = 0 then 0
      else max 0 (1 - ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) / (k : ℝ)) :=
  rfl

@[simp, grind =]
theorem pyramidRaw_zero_left (N : ℕ) (x : Fin N → ℤ) : pyramidRaw N 0 x = 0 := by
  simp [pyramidRaw_def]

/-- Formula for `pyramidRaw N k x` when `k ≠ 0`. -/
theorem pyramidRaw_of_ne_zero {N k : ℕ} (hk : k ≠ 0) (x : Fin N → ℤ) :
    pyramidRaw N k x =
      max 0 (1 - ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) / (k : ℝ)) := by
  simp [pyramidRaw_def, hk]

/-- Pointwise nonnegativity `0 ≤ pyramidRaw N k x`. -/
theorem pyramidRaw_nonneg (N k : ℕ) (x : Fin N → ℤ) : 0 ≤ pyramidRaw N k x := by
  rw [pyramidRaw_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

/-- Pointwise upper bound `pyramidRaw N k x ≤ 1`. -/
theorem pyramidRaw_le_one (N k : ℕ) (x : Fin N → ℤ) : pyramidRaw N k x ≤ 1 := by
  rw [pyramidRaw_def]
  split_ifs
  · exact zero_le_one
  · refine max_le zero_le_one ?_
    have hdiv : (0 : ℝ) ≤
        ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) / (k : ℝ) := by positivity
    linarith

private lemma pyramidRaw_eq_zero_of_le_sup {N k : ℕ} {x : Fin N → ℤ}
    (hx : k ≤ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs) :
    pyramidRaw N k x = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [pyramidRaw_of_ne_zero hk, max_eq_left_iff]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hx' : (k : ℝ) ≤ ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) := by
      exact_mod_cast hx
    have h1 : (1 : ℝ) ≤ ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) / (k : ℝ) :=
      (one_le_div hk_pos).mpr hx'
    linarith

/-- `pyramidRaw N k` has finite support for every `N` and `k`. -/
theorem finite_support_pyramidRaw (N k : ℕ) : (Function.support (pyramidRaw N k)).Finite := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Function.support]
  · refine (symmBoxFinset N (k - 1)).finite_toSet.subset fun x hx ↦ ?_
    rw [Finset.mem_coe, mem_symmBoxFinset_iff]
    by_contra hnot
    have hle : k ≤ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs := by
      by_contra hlt
      apply hnot
      intro i
      have hi : (x i).natAbs ≤ Finset.univ.sup fun j : Fin N ↦ (x j).natAbs :=
        Finset.le_sup (f := fun j : Fin N ↦ (x j).natAbs) (Finset.mem_univ i)
      omega
    exact hx (pyramidRaw_eq_zero_of_le_sup hle)

/-- `pyramidRaw N k` belongs to `ℓ^p(ℤ^N)` for every `p : ℝ≥0∞`. -/
theorem memℓp_pyramidRaw (N k : ℕ) (p : ℝ≥0∞) : Memℓp (pyramidRaw N k) p :=
  (memℓp_zero (finite_support_pyramidRaw N k)).of_exponent_ge bot_le

private lemma half_le_pyramidRaw_of_mem_halfBox {N k : ℕ} (hk : 1 ≤ k) {x : Fin N → ℤ}
    (hx : x ∈ symmBoxFinset N (k / 2)) :
    (1 / 2 : ℝ) ≤ pyramidRaw N k x := by
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [pyramidRaw_of_ne_zero hk_ne]
  refine le_trans ?_ (le_max_right 0 _)
  have hsup : (Finset.univ.sup fun i : Fin N ↦ (x i).natAbs) ≤ k / 2 := by
    rw [Finset.sup_le_iff]
    intro i _
    exact mem_symmBoxFinset_iff.mp hx i
  have h2 : 2 * (Finset.univ.sup fun i : Fin N ↦ (x i).natAbs) ≤ k := by omega
  have h2_real : 2 * ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast h2
  have hdiv : ((Finset.univ.sup fun i : Fin N ↦ (x i).natAbs : ℕ) : ℝ) / (k : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hk_pos two_pos]
    linarith
  linarith

/-- Lower `ℓ²` mass bound `(1 / 4) * k ^ N ≤ ∑' x, (pyramidRaw N k x) ^ 2` for `k ≥ 1`. -/
theorem quarter_mul_pow_le_tsum_pyramidRaw_sq {N k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) * (k : ℝ) ^ N ≤ ∑' x : Fin N → ℤ, (pyramidRaw N k x) ^ 2 := by
  have hsum : Summable fun x : Fin N → ℤ ↦ (pyramidRaw N k x) ^ 2 := by
    have h := (memℓp_pyramidRaw N k 2).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
  have hk_card : k ≤ 2 * (k / 2) + 1 := by omega
  have hpow_card : (k : ℝ) ^ N ≤ ((symmBoxFinset N (k / 2)).card : ℝ) := by
    rw [card_symmBoxFinset]
    exact_mod_cast Nat.pow_le_pow_left hk_card N
  calc
    (1 / 4 : ℝ) * (k : ℝ) ^ N
        ≤ (1 / 4 : ℝ) * ((symmBoxFinset N (k / 2)).card : ℝ) := by gcongr
    _ = ∑ _x ∈ symmBoxFinset N (k / 2), (1 / 4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ symmBoxFinset N (k / 2), (pyramidRaw N k x) ^ 2 := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hhalf := half_le_pyramidRaw_of_mem_halfBox hk hx
        nlinarith
    _ ≤ ∑' x : Fin N → ℤ, (pyramidRaw N k x) ^ 2 :=
        hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

/-- Upper `ℓ²` mass bound `∑' x, (pyramidRaw N k x) ^ 2 ≤ 2 ^ N * k ^ N` for `k ≥ 1`. -/
theorem tsum_pyramidRaw_sq_le {N k : ℕ} (hk : 1 ≤ k) :
    ∑' x : Fin N → ℤ, (pyramidRaw N k x) ^ 2 ≤ (2 : ℝ) ^ N * (k : ℝ) ^ N := by
  rw [tsum_eq_sum (s := symmBoxFinset N (k - 1))]
  · have hle1 : ∀ x ∈ symmBoxFinset N (k - 1), (pyramidRaw N k x) ^ 2 ≤ 1 := fun x _ ↦ by
      have h0 := pyramidRaw_nonneg N k x
      have h1 := pyramidRaw_le_one N k x
      nlinarith
    have hk_card : 2 * (k - 1) + 1 ≤ 2 * k := by omega
    have hpow_card : ((symmBoxFinset N (k - 1)).card : ℝ) ≤ (2 : ℝ) ^ N * (k : ℝ) ^ N := by
      rw [card_symmBoxFinset, ← mul_pow]
      exact_mod_cast Nat.pow_le_pow_left hk_card N
    calc
      ∑ x ∈ symmBoxFinset N (k - 1), (pyramidRaw N k x) ^ 2
          ≤ ∑ _x ∈ symmBoxFinset N (k - 1), (1 : ℝ) := Finset.sum_le_sum hle1
      _ = ((symmBoxFinset N (k - 1)).card : ℝ) := by simp
      _ ≤ (2 : ℝ) ^ N * (k : ℝ) ^ N := hpow_card
  · intro x hx
    rw [mem_symmBoxFinset_iff] at hx
    have hle : k ≤ Finset.univ.sup fun i : Fin N ↦ (x i).natAbs := by
      by_contra hlt
      apply hx
      intro i
      have hi : (x i).natAbs ≤ Finset.univ.sup fun j : Fin N ↦ (x j).natAbs :=
        Finset.le_sup (f := fun j : Fin N ↦ (x j).natAbs) (Finset.mem_univ i)
      omega
    simp [pyramidRaw_eq_zero_of_le_sup hle]

private lemma sup_natAbs_step_le {N : ℕ} (x : Fin N → ℤ) (i : Fin N) :
    (Finset.univ.sup fun j : Fin N ↦
      ((x + (Pi.single i (1 : ℤ) : Fin N → ℤ)) j).natAbs) ≤
        (Finset.univ.sup fun j : Fin N ↦ (x j).natAbs) + 1 ∧
    (Finset.univ.sup fun j : Fin N ↦ (x j).natAbs) ≤
      (Finset.univ.sup fun j : Fin N ↦
        ((x + (Pi.single i (1 : ℤ) : Fin N → ℤ)) j).natAbs) + 1 := by
  let e : Fin N → ℤ := Pi.single i (1 : ℤ)
  change (Finset.univ.sup fun j : Fin N ↦ ((x + e) j).natAbs) ≤
      (Finset.univ.sup fun j : Fin N ↦ (x j).natAbs) + 1 ∧
    (Finset.univ.sup fun j : Fin N ↦ (x j).natAbs) ≤
      (Finset.univ.sup fun j : Fin N ↦ ((x + e) j).natAbs) + 1
  constructor
  · rw [Finset.sup_le_iff]
    intro j _
    have hj : (x j).natAbs ≤ Finset.univ.sup fun l : Fin N ↦ (x l).natAbs :=
      Finset.le_sup (f := fun l : Fin N ↦ (x l).natAbs) (Finset.mem_univ j)
    rcases eq_or_ne i j with rfl | hij
    · simp only [e, Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [e, Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero]
      omega
  · rw [Finset.sup_le_iff]
    intro j _
    have hj : ((x + e) j).natAbs ≤ Finset.univ.sup fun l : Fin N ↦ ((x + e) l).natAbs :=
      Finset.le_sup (f := fun l : Fin N ↦ ((x + e) l).natAbs) (Finset.mem_univ j)
    rcases eq_or_ne i j with rfl | hij
    · have hxe : (x + e) i = x i + 1 := by simp [e]
      rw [hxe] at hj
      omega
    · have hxe : (x + e) j = x j := by simp [e, Pi.single_eq_of_ne hij.symm]
      rw [hxe] at hj
      omega

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- Discrete Dirichlet energy bound
`dirichletEnergy (pyramidRaw N k) ≤ N * 3 ^ N * k ^ N / k ^ 2` for `k ≥ 1`. -/
theorem dirichletEnergy_pyramidRaw_le {N k : ℕ} (hk : 1 ≤ k) :
    dirichletEnergy (pyramidRaw N k) ≤
      (N : ℝ) * (3 : ℝ) ^ N * (k : ℝ) ^ N / (k : ℝ) ^ 2 := by
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [dirichletEnergy_eq_sum_coord_diff (memℓp_pyramidRaw N k 2)]
  have hcoord : ∀ i : Fin N,
      (∑' x : Fin N → ℤ, (pyramidRaw N k (x + Pi.single i 1) - pyramidRaw N k x) ^ 2) ≤
        (3 : ℝ) ^ N * (k : ℝ) ^ N / (k : ℝ) ^ 2 := fun i ↦ by
    let e : Fin N → ℤ := Pi.single i (1 : ℤ)
    change (∑' x : Fin N → ℤ, (pyramidRaw N k (x + e) - pyramidRaw N k x) ^ 2) ≤
      (3 : ℝ) ^ N * (k : ℝ) ^ N / (k : ℝ) ^ 2
    rw [tsum_eq_sum (s := symmBoxFinset N k)]
    · have hpt : ∀ x ∈ symmBoxFinset N k,
          (pyramidRaw N k (x + e) - pyramidRaw N k x) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
        intro x _
        set s₁ : ℕ := Finset.univ.sup fun j : Fin N ↦ ((x + e) j).natAbs
        set s₀ : ℕ := Finset.univ.sup fun j : Fin N ↦ (x j).natAbs
        have hstep : s₁ ≤ s₀ + 1 ∧ s₀ ≤ s₁ + 1 := sup_natAbs_step_le x i
        have h1 : (s₁ : ℝ) - (s₀ : ℝ) ≤ 1 := by
          have : (s₁ : ℝ) ≤ (s₀ : ℝ) + 1 := by exact_mod_cast hstep.1
          linarith
        have h2 : -1 ≤ (s₁ : ℝ) - (s₀ : ℝ) := by
          have : (s₀ : ℝ) ≤ (s₁ : ℝ) + 1 := by exact_mod_cast hstep.2
          linarith
        have habs_sup : |(s₁ : ℝ) - (s₀ : ℝ)| ≤ 1 := abs_le.mpr ⟨h2, h1⟩
        have habs_diff : |pyramidRaw N k (x + e) - pyramidRaw N k x| ≤ 1 / (k : ℝ) := by
          rw [pyramidRaw_of_ne_zero hk_ne, pyramidRaw_of_ne_zero hk_ne]
          change |max 0 (1 - (s₁ : ℝ) / (k : ℝ)) - max 0 (1 - (s₀ : ℝ) / (k : ℝ))| ≤ 1 / (k : ℝ)
          calc
            |max 0 (1 - (s₁ : ℝ) / (k : ℝ)) - max 0 (1 - (s₀ : ℝ) / (k : ℝ))|
                ≤ |(1 - (s₁ : ℝ) / (k : ℝ)) - (1 - (s₀ : ℝ) / (k : ℝ))| :=
              abs_max_zero_sub_le _ _
            _ = |(s₁ : ℝ) - (s₀ : ℝ)| / (k : ℝ) := by
                rw [show (1 - (s₁ : ℝ) / (k : ℝ)) - (1 - (s₀ : ℝ) / (k : ℝ)) =
                    -(((s₁ : ℝ) - (s₀ : ℝ)) / (k : ℝ)) by ring,
                  abs_neg, abs_div, abs_of_pos hk_pos]
            _ ≤ 1 / (k : ℝ) := by gcongr
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
        simpa [sq_abs, one_pow] using hsq
      have hk_card : 2 * k + 1 ≤ 3 * k := by omega
      have hpow_card : ((symmBoxFinset N k).card : ℝ) ≤ (3 : ℝ) ^ N * (k : ℝ) ^ N := by
        rw [card_symmBoxFinset, ← mul_pow]
        exact_mod_cast Nat.pow_le_pow_left hk_card N
      calc
        ∑ x ∈ symmBoxFinset N k, (pyramidRaw N k (x + e) - pyramidRaw N k x) ^ 2
            ≤ ∑ _x ∈ symmBoxFinset N k, (1 / (k : ℝ) ^ 2) := Finset.sum_le_sum hpt
        _ = ((symmBoxFinset N k).card : ℝ) * (1 / (k : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 : ℝ) ^ N * (k : ℝ) ^ N) * (1 / (k : ℝ) ^ 2) := by gcongr
        _ = (3 : ℝ) ^ N * (k : ℝ) ^ N / (k : ℝ) ^ 2 := by ring
    · intro x hx
      rw [mem_symmBoxFinset_iff] at hx
      have hsup_x : k + 1 ≤ Finset.univ.sup fun j : Fin N ↦ (x j).natAbs := by
        by_contra hlt
        apply hx
        intro j
        have hj : (x j).natAbs ≤ Finset.univ.sup fun l : Fin N ↦ (x l).natAbs :=
          Finset.le_sup (f := fun l : Fin N ↦ (x l).natAbs) (Finset.mem_univ j)
        omega
      have hstep := (sup_natAbs_step_le x i).2
      have hsup_x1 : k ≤ Finset.univ.sup fun j : Fin N ↦ ((x + e) j).natAbs := by
        dsimp only [e]
        omega
      rw [pyramidRaw_eq_zero_of_le_sup hsup_x1,
        pyramidRaw_eq_zero_of_le_sup (by omega : k ≤ Finset.univ.sup fun j ↦ (x j).natAbs)]
      simp
  calc
    ∑ i : Fin N, ∑' x : Fin N → ℤ, (pyramidRaw N k (x + Pi.single i 1) - pyramidRaw N k x) ^ 2
        ≤ ∑ _i : Fin N, (3 : ℝ) ^ N * (k : ℝ) ^ N / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (N : ℝ) * (3 : ℝ) ^ N * (k : ℝ) ^ N / (k : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Mass-normalized discrete pyramid profile on `ℤ^N`, obtained by scaling `pyramidRaw N k` to
have `ℓ²` mass `m`. -/
def normalizedPyramid (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) : ℝ :=
  (Real.sqrt m / Real.sqrt (∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2)) * pyramidRaw N k x

theorem normalizedPyramid_def (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) :
    normalizedPyramid N m k x =
      (Real.sqrt m / Real.sqrt (∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2)) * pyramidRaw N k x :=
  rfl

/-- Mass-normalized discrete pyramid profile lifted to `LatticeH1 N`. -/
def LatticeH1.normalizedPyramid (N : ℕ) (m : ℝ) (k : ℕ) : LatticeH1 N :=
  ⟨(Real.sqrt m / Real.sqrt (∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2)) •
    ⟨pyramidRaw N k, memℓp_pyramidRaw N k 2⟩⟩

theorem LatticeH1.normalizedPyramid_def (N : ℕ) (m : ℝ) (k : ℕ) :
    LatticeH1.normalizedPyramid N m k =
      ⟨(Real.sqrt m / Real.sqrt (∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2)) •
        ⟨pyramidRaw N k, memℓp_pyramidRaw N k 2⟩⟩ :=
  rfl

@[simp, grind =]
theorem LatticeH1.coe_normalizedPyramid (N : ℕ) (m : ℝ) (k : ℕ) :
    (LatticeH1.normalizedPyramid N m k : (Fin N → ℤ) → ℝ) =
      LatticeSobolev.normalizedPyramid N m k :=
  rfl

@[simp, grind =]
theorem LatticeH1.normalizedPyramid_apply (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) :
    LatticeH1.normalizedPyramid N m k x = LatticeSobolev.normalizedPyramid N m k x :=
  rfl

/-- `LatticeH1.normalizedPyramid N m k` has finite support for all `N`, `m`, and `k`. -/
theorem LatticeH1.finite_support_normalizedPyramid (N : ℕ) (m : ℝ) (k : ℕ) :
    (Function.support (LatticeH1.normalizedPyramid N m k)).Finite :=
  (finite_support_pyramidRaw N k).subset fun x hx ↦ by
    intro h0
    exact hx (by simp [LatticeSobolev.normalizedPyramid, h0])

/-- Pointwise nonnegativity `0 ≤ LatticeH1.normalizedPyramid N m k x`. -/
theorem LatticeH1.normalizedPyramid_nonneg (N : ℕ) (m : ℝ) (k : ℕ) (x : Fin N → ℤ) :
    0 ≤ LatticeH1.normalizedPyramid N m k x :=
  mul_nonneg (div_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg _)) (pyramidRaw_nonneg N k x)

private lemma tsum_pyramidRaw_sq_pos {N k : ℕ} (hk : 1 ≤ k) :
    0 < ∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact lt_of_lt_of_le (by positivity) (quarter_mul_pow_le_tsum_pyramidRaw_sq hk)

/-- Exact `ℓ²` mass `‖latticeH1EquivLp2 N (LatticeH1.normalizedPyramid N m k)‖ ^ 2 = m` for
`0 ≤ m` and `1 ≤ k`. -/
theorem LatticeH1.norm_lp2_normalizedPyramid_sq {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖latticeH1EquivLp2 N (LatticeH1.normalizedPyramid N m k)‖ ^ 2 = m := by
  let rawLp : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 := ⟨pyramidRaw N k, memℓp_pyramidRaw N k 2⟩
  set S : ℝ := ∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2
  have hS_pos : 0 < S := tsum_pyramidRaw_sq_pos hk
  have hraw_sq : ‖rawLp‖ ^ 2 = S := (lp2_tsum_sq_eq_norm_sq rawLp).symm
  rw [latticeH1EquivLp2_apply, LatticeH1.normalizedPyramid_def, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, div_pow, Real.sq_sqrt hm, Real.sq_sqrt hS_pos.le, hraw_sq,
    div_mul_cancel₀ m hS_pos.ne']

/-- Pointwise upper bound
`|LatticeH1.normalizedPyramid N m k x| ≤ 2 * √m * k ^ (-N / 2)` for `k ≥ 1`. -/
theorem LatticeH1.abs_normalizedPyramid_le {N : ℕ} (m : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (x : Fin N → ℤ) :
    |LatticeH1.normalizedPyramid N m k x| ≤ 2 * Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [abs_of_nonneg (LatticeH1.normalizedPyramid_nonneg N m k x),
    LatticeH1.normalizedPyramid_apply, LatticeSobolev.normalizedPyramid_def]
  set S : ℝ := ∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2
  have hlow : (1 / 2 : ℝ) * (k : ℝ) ^ ((N : ℝ) / 2) ≤ Real.sqrt S := by
    have hsq : ((1 / 2 : ℝ) * (k : ℝ) ^ ((N : ℝ) / 2)) ^ 2 = (1 / 4 : ℝ) * (k : ℝ) ^ N := by
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((N : ℝ) / 2)) 2, ← Real.rpow_mul hk_pos.le]
      have hexp : (N : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((N : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
      norm_num
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ ((N : ℝ) / 2)), hsq]
    exact Real.sqrt_le_sqrt (quarter_mul_pow_le_tsum_pyramidRaw_sq hk)
  have hlow_pos : 0 < (1 / 2 : ℝ) * (k : ℝ) ^ ((N : ℝ) / 2) := by positivity
  calc
    (Real.sqrt m / Real.sqrt S) * pyramidRaw N k x
        ≤ (Real.sqrt m / Real.sqrt S) * 1 :=
          mul_le_mul_of_nonneg_left (pyramidRaw_le_one N k x) (by positivity)
    _ = Real.sqrt m / Real.sqrt S := mul_one _
    _ ≤ Real.sqrt m / ((1 / 2 : ℝ) * (k : ℝ) ^ ((N : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg m) hlow_pos hlow
    _ = 2 * Real.sqrt m * ((k : ℝ) ^ ((N : ℝ) / 2))⁻¹ := by ring
    _ = 2 * Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2) := by
        rw [← Real.rpow_neg hk_pos.le, neg_div]

/-- For `N ≥ 1`, the `ℓ^∞` norm of `LatticeH1.normalizedPyramid N m k` tends to `0` as
`k → ∞`. -/
theorem LatticeH1.tendsto_norm_lp_top_normalizedPyramid {N : ℕ} (hN : 1 ≤ N) (m : ℝ) :
    Tendsto
      (fun k : ℕ ↦ ‖lp.inclusionLinearMap ℝ (fun _ : Fin N → ℤ ↦ ℝ) le_top
        (latticeH1EquivLp2 N (LatticeH1.normalizedPyramid N m k))‖)
      atTop (𝓝 0) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hrpow : Tendsto (fun k : ℕ ↦ 2 * Real.sqrt m * (k : ℝ) ^ (-((N : ℝ) / 2)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop hN_pos).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * Real.sqrt m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
    (Eventually.of_forall fun k ↦ norm_nonneg _) ?_
  refine eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_
  rw [← neg_div]
  refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
  simpa [Real.norm_eq_abs, lp.inclusionLinearMap_apply, lp.inclusion_apply] using
    LatticeH1.abs_normalizedPyramid_le m hk x

/-- Upper bound
`dirichletEnergy (LatticeH1.normalizedPyramid N m k) ≤ 4 * N * 3 ^ N * m * (k ^ 2)⁻¹`
for `0 ≤ m` and `1 ≤ k`. -/
theorem LatticeH1.dirichletEnergy_normalizedPyramid_le {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletEnergy (LatticeH1.normalizedPyramid N m k) ≤
      (4 * (N : ℝ) * (3 : ℝ) ^ N * m) * ((k : ℝ) ^ 2)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set S : ℝ := ∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2
  have hS_low : (1 / 4 : ℝ) * (k : ℝ) ^ N ≤ S := quarter_mul_pow_le_tsum_pyramidRaw_sq hk
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_low
  have hsmul : (LatticeH1.normalizedPyramid N m k : (Fin N → ℤ) → ℝ) =
      (Real.sqrt m / Real.sqrt S) • pyramidRaw N k := rfl
  rw [hsmul, dirichletEnergy_smul, div_pow, Real.sq_sqrt hm, Real.sq_sqrt hS_pos.le]
  calc
    m / S * dirichletEnergy (pyramidRaw N k)
        ≤ m / ((1 / 4 : ℝ) * (k : ℝ) ^ N) *
            ((N : ℝ) * (3 : ℝ) ^ N * (k : ℝ) ^ N / (k : ℝ) ^ 2) := by
          refine mul_le_mul (div_le_div_of_nonneg_left hm (by positivity) hS_low)
            (dirichletEnergy_pyramidRaw_le hk) (dirichletEnergy_nonneg _) (by positivity)
    _ = (4 * (N : ℝ) * (3 : ℝ) ^ N * m) * ((k : ℝ) ^ 2)⁻¹ := by
        have hkN_ne : (k : ℝ) ^ N ≠ 0 := pow_ne_zero N hk_pos.ne'
        field_simp [hkN_ne, hk_pos.ne']

/-- Critical `ℓ^{2 + 4/N}` lower bound for `LatticeH1.normalizedPyramid N m k` when `1 ≤ N`,
`0 < m`, and `1 ≤ k`. -/
theorem LatticeH1.le_tsum_rpow_critical_normalizedPyramid {N : ℕ} (hN : 1 ≤ N)
    {m : ℝ} (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    (Real.sqrt m / (2 * (2 : ℝ) ^ ((N : ℝ) / 2))) ^ (2 + (4 : ℝ) / (N : ℝ)) *
        ((k : ℝ) ^ 2)⁻¹ ≤
      ∑' x : Fin N → ℤ, |LatticeH1.normalizedPyramid N m k x| ^ (2 + (4 : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set p : ℝ := 2 + (4 : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := by positivity
  set S : ℝ := ∑' y : Fin N → ℤ, (pyramidRaw N k y) ^ 2
  have hS_pos : 0 < S := tsum_pyramidRaw_sq_pos hk
  have hsqrt_le : Real.sqrt S ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * (k : ℝ) ^ ((N : ℝ) / 2) := by
    have hsq : ((2 : ℝ) ^ ((N : ℝ) / 2) * (k : ℝ) ^ ((N : ℝ) / 2)) ^ 2 =
        (2 : ℝ) ^ N * (k : ℝ) ^ N := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) / 2)) 2,
        ← Real.rpow_natCast ((k : ℝ) ^ ((N : ℝ) / 2)) 2,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hk_pos.le]
      have hexp : (N : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((N : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
    rw [← Real.sqrt_sq (by positivity :
      (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * (k : ℝ) ^ ((N : ℝ) / 2)), hsq]
    exact Real.sqrt_le_sqrt (tsum_pyramidRaw_sq_le hk)
  set A : ℝ := Real.sqrt m / (2 * (2 : ℝ) ^ ((N : ℝ) / 2))
  have hA_pos : 0 < A := by positivity
  have hpt : ∀ x ∈ symmBoxFinset N (k / 2),
      A * (k : ℝ) ^ (-(N : ℝ) / 2) ≤ |LatticeH1.normalizedPyramid N m k x| := by
    intro x hx
    rw [abs_of_nonneg (LatticeH1.normalizedPyramid_nonneg N m k x),
      LatticeH1.normalizedPyramid_apply, LatticeSobolev.normalizedPyramid_def]
    calc
      A * (k : ℝ) ^ (-(N : ℝ) / 2)
          = (Real.sqrt m / ((2 : ℝ) ^ ((N : ℝ) / 2) * (k : ℝ) ^ ((N : ℝ) / 2))) *
              (1 / 2 : ℝ) := by
            dsimp [A]
            rw [show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring, Real.rpow_neg hk_pos.le]
            field_simp
      _ ≤ (Real.sqrt m / Real.sqrt S) * pyramidRaw N k x :=
          mul_le_mul (div_le_div_of_nonneg_left (Real.sqrt_nonneg m) (Real.sqrt_pos.mpr hS_pos)
            hsqrt_le) (half_le_pyramidRaw_of_mem_halfBox hk hx) (by positivity) (by positivity)
  have hsum : Summable fun x : Fin N → ℤ ↦
      |LatticeH1.normalizedPyramid N m k x| ^ p :=
    summable_abs_rpow_of_finite_support
      (LatticeH1.finite_support_normalizedPyramid N m k) hp_pos
  have hk_card : k ≤ 2 * (k / 2) + 1 := by omega
  have hpow_card : (k : ℝ) ^ N ≤ ((symmBoxFinset N (k / 2)).card : ℝ) := by
    rw [card_symmBoxFinset]
    exact_mod_cast Nat.pow_le_pow_left hk_card N
  have hexp_ident : (k : ℝ) ^ N * ((k : ℝ) ^ (-(N : ℝ) / 2)) ^ p = ((k : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast (k : ℝ) N, ← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]
    have hexp : (N : ℝ) + -(N : ℝ) / 2 * p = -2 := by
      dsimp [p]; field_simp [hN_pos.ne']; ring
    rw [hexp, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
      Real.rpow_natCast]
  calc
    A ^ p * ((k : ℝ) ^ 2)⁻¹
        = (k : ℝ) ^ N * (A * (k : ℝ) ^ (-(N : ℝ) / 2)) ^ p := by
          rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hk_pos.le _), ← mul_assoc,
            mul_comm ((k : ℝ) ^ N) (A ^ p), mul_assoc, hexp_ident]
    _ ≤ ((symmBoxFinset N (k / 2)).card : ℝ) * (A * (k : ℝ) ^ (-(N : ℝ) / 2)) ^ p :=
        mul_le_mul_of_nonneg_right hpow_card (by positivity)
    _ = ∑ _x ∈ symmBoxFinset N (k / 2), (A * (k : ℝ) ^ (-(N : ℝ) / 2)) ^ p := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ symmBoxFinset N (k / 2), |LatticeH1.normalizedPyramid N m k x| ^ p :=
        Finset.sum_le_sum fun x hx ↦
          Real.rpow_le_rpow (by positivity) (hpt x hx) hp_pos.le
    _ ≤ ∑' x : Fin N → ℤ, |LatticeH1.normalizedPyramid N m k x| ^ p :=
        hsum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- **Discrete Pyramid Scaling Theorem (`1 ≤ N`, `0 < m`)**: there exist positive constants
`C₁ > 0` and `C₂ > 0` depending only on `N` and `m` such that the mass-normalized discrete pyramid
sequence `u_k := LatticeH1.normalizedPyramid N m k` satisfies:
1. `‖latticeH1EquivLp2 N u_k‖ ^ 2 = m` for all `k ≥ 1`;
2. `0 ≤ u_k x` for all `k ≥ 1` and `x`;
3. `|u_k x| ≤ 2 * √m * k ^ (-N / 2)` for all `k ≥ 1` and `x`, and `‖u_k‖_{ℓ^∞} → 0` as `k → ∞`;
4. `dirichletEnergy u_k ≤ C₁ * (k ^ 2)⁻¹` for all `k ≥ 1`;
5. `C₂ * (k ^ 2)⁻¹ ≤ ∑' x, |u_k x| ^ (2 + 4 / N)` for all `k ≥ 1`. -/
theorem exists_normalizedPyramid_bounds {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ k : ℕ, 1 ≤ k → ‖latticeH1EquivLp2 N (LatticeH1.normalizedPyramid N m k)‖ ^ 2 = m) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x, 0 ≤ LatticeH1.normalizedPyramid N m k x) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x, |LatticeH1.normalizedPyramid N m k x| ≤
        2 * Real.sqrt m * (k : ℝ) ^ (-(N : ℝ) / 2)) ∧
      Tendsto
        (fun k : ℕ ↦ ‖lp.inclusionLinearMap ℝ (fun _ : Fin N → ℤ ↦ ℝ) le_top
          (latticeH1EquivLp2 N (LatticeH1.normalizedPyramid N m k))‖)
        atTop (𝓝 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        dirichletEnergy (LatticeH1.normalizedPyramid N m k) ≤ C₁ * ((k : ℝ) ^ 2)⁻¹) ∧
      (∀ k : ℕ, 1 ≤ k →
        C₂ * ((k : ℝ) ^ 2)⁻¹ ≤
          ∑' x : Fin N → ℤ,
            |LatticeH1.normalizedPyramid N m k x| ^ (2 + (4 : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨4 * (N : ℝ) * (3 : ℝ) ^ N * m, by positivity,
    (Real.sqrt m / (2 * (2 : ℝ) ^ ((N : ℝ) / 2))) ^ (2 + (4 : ℝ) / (N : ℝ)),
    by positivity,
    fun _ hk ↦ LatticeH1.norm_lp2_normalizedPyramid_sq hm.le hk,
    fun k _ x ↦ LatticeH1.normalizedPyramid_nonneg N m k x,
    fun _ hk x ↦ LatticeH1.abs_normalizedPyramid_le m hk x,
    LatticeH1.tendsto_norm_lp_top_normalizedPyramid hN m,
    fun _ hk ↦ LatticeH1.dirichletEnergy_normalizedPyramid_le hm.le hk,
    fun _ hk ↦ LatticeH1.le_tsum_rpow_critical_normalizedPyramid hN hm hk⟩

end NormalizedPyramid

/-! ### 5. Hypothesis Sharpness & Non-Existence of Homogeneous `ℓ²` Poincaré Inequality -/

section Sharpness

/-- **Sharpness of `Memℓp u 2` in `summable_rpow_critical` and
`tsum_rpow_critical_le_dirichletEnergy`**: for `N ≥ 1`, the constant function `u = fun _ ↦ 1` has
zero discrete Dirichlet energy `dirichletEnergy u = 0`, yet `x ↦ |u x| ^ (2 + 4 / N)` is not
summable on `Fin N → ℤ`. -/
theorem not_summable_rpow_critical_const_one {N : ℕ} (hN : 1 ≤ N) :
    dirichletEnergy (fun _ : Fin N → ℤ ↦ (1 : ℝ)) = 0 ∧
      ¬ Summable fun x : Fin N → ℤ ↦
        |(fun _ : Fin N → ℤ ↦ (1 : ℝ)) x| ^ (2 + (4 : ℝ) / (N : ℝ)) := by
  refine ⟨dirichletEnergy_const 1, fun hsum ↦ ?_⟩
  have hp_pos : (0 : ℝ) < 2 + (4 : ℝ) / (N : ℝ) := by positivity
  have hp_toReal : (ENNReal.ofReal (2 + (4 : ℝ) / (N : ℝ))).toReal = 2 + (4 : ℝ) / (N : ℝ) :=
    ENNReal.toReal_ofReal hp_pos.le
  have hp_ne_top : ENNReal.ofReal (2 + (4 : ℝ) / (N : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : Memℓp (fun _ : Fin N → ℤ ↦ (1 : ℝ)) (ENNReal.ofReal (2 + (4 : ℝ) / (N : ℝ))) :=
    memℓp_gen (by simpa [Real.norm_eq_abs, hp_toReal] using hsum)
  exact not_memℓp_const_of_ne_zero hN hp_ne_top one_ne_zero hmem

/-- For every dimension `N : ℕ`, there is no homogeneous `ℓ²` Poincaré inequality on
`LatticeH1 N`: no constant `C : ℝ` satisfies `‖latticeH1EquivLp2 N u‖ ^ 2 ≤ C * dirichletEnergy u`
for all `u : LatticeH1 N` (witnessed by `LatticeH1.normalizedCube N 1 k` as `k → ∞`). -/
theorem not_exists_tsum_sq_le_mul_dirichletEnergy (N : ℕ) :
    ¬ ∃ C : ℝ, ∀ u : LatticeH1 N,
      ‖latticeH1EquivLp2 N u‖ ^ 2 ≤ C * dirichletEnergy u := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hkC⟩ := exists_nat_gt (max 1 (2 * (N : ℝ) * max C 0))
  have hk1_real : (1 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hkC
  have hk1 : 1 ≤ k := by exact_mod_cast hk1_real.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hu := hC (LatticeH1.normalizedCube N 1 k)
  rw [LatticeH1.norm_lp2_normalizedCube_sq zero_le_one hk1,
    LatticeH1.dirichletEnergy_normalizedCube zero_le_one hk1] at hu
  have hmul : (k : ℝ) ≤ C * (2 * (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hu hk_pos.le
    have h2 : C * (2 * (N : ℝ) * 1 / (k : ℝ)) * (k : ℝ) = C * (2 * (N : ℝ)) := by
      field_simp [hk_pos.ne']
    linarith
  have hN_nonneg : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  have hle : C * (2 * (N : ℝ)) ≤ 2 * (N : ℝ) * max C 0 := by
    have := mul_le_mul_of_nonneg_right (le_max_left C 0) hN_nonneg
    linarith
  have hlt : 2 * (N : ℝ) * max C 0 < (k : ℝ) := (le_max_right _ _).trans_lt hkC
  linarith

end Sharpness

end LatticeSobolev
