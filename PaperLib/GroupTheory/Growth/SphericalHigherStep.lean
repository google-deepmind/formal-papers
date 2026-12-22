module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.Growth.CarnotReverseSandwich
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical-Growth Upper Bound for Higher-Step Torsion-Free Nilpotent Groups

This module proves the Breuillard–Le Donne spherical-growth upper bound for finitely generated
torsion-free nilpotent groups $G$ of step $r \ge 3$: if $G = \langle S \rangle$ has
$\gamma_{r+1}(G) = 1$ and Bass–Guivarc'h degree $d = D_{\mathrm{BG}}(G, r) \ge 1$, then there
exists $C_2 > 0$ such that
$$
  \sigma_S(n) \le C_2 \, n^{d - 2 / (3 r)} \qquad \forall n \ge 1.
$$

The proof attaches pairwise-disjoint unit cubes $Q_g = \prod_l [c_l(g), c_l(g) + 1)$ to lattice
points $g \in B_S(n) \setminus B_S(n - 1)$ in Mal'cev coordinates, sandwiches their union inside
the Carnot shell
$B_{\mathrm{Carnot}}(R_{\mathrm{out}}) \setminus B_{\mathrm{Carnot}}(R_{\mathrm{in}})$
of thickness $O(n^{1 - 2/(3r)})$ via the forward (`HallGroup.mem_carnotBall_of_mem_wordBall`) and
reverse (`HallGroup.mem_wordBall_of_mem_carnotBall`) ball sandwiches, and applies the homogeneous
Carnot volume formula (`HallGroup.volume_carnotBall_eq`).

## Main Results

* `PaperLib.GroupTheory.Growth.sphericalGrowth_higherStep_upper`:
  spherical-growth upper bound $\sigma_S(n) \le C_2 n^{d - 2/(3r)}$ for torsion-free nilpotent
  groups of class $r \ge 3$.

## References

* E. Breuillard and E. Le Donne, "On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry", *Proc. Natl. Acad. Sci. USA* **110** (2013), no. 48,
  19220–19226, Corollary 11.
-/

public section

open scoped BigOperators

namespace PaperLib.GroupTheory.Growth

section HigherStepVolumeBound

/-- **Breuillard–Le Donne spherical-growth upper bound for finitely generated torsion-free
nilpotent groups of step $r \ge 3$**: if $G = \langle S \rangle$ is torsion-free with
$\gamma_{r+1}(G) = 1$ (`(⊤ : Subgroup G).lowerCentralSeries r = ⊥`), $3 \le r$, and
Bass–Guivarc'h degree $d = D_{\mathrm{BG}}(G, r) \ge 1$, then there exists $C_2 > 0$ such that
$\sigma_S(n) \le C_2 n^{d - 2 / (3 r)}$ for all $n \ge 1$. -/
theorem sphericalGrowth_higherStep_upper {G : Type*} [Group G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {r d : ℕ} (hr : (⊤ : Subgroup G).lowerCentralSeries r = ⊥) (hr3 : 3 ≤ r)
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hd : 1 ≤ d) (hd_eq : d = Group.bassGuivarchStepSum G r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      (Group.sphericalGrowth S n : ℝ) ≤ C₂ * (n : ℝ) ^ ((d : ℝ) - 2 / (3 * (r : ℝ))) := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfg : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  have htf' : IsMulTorsionFree G :=
    Group.isMulTorsionFree_iff_pow_eq_one.mpr fun n hn g hg ↦ htf g n hn hg
  have hnil : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨r, hr⟩
  obtain ⟨M⟩ := @exists_hallModel G _ hfg r hr htf'
  have hsum_d : ∑ l : Fin M.sys.dim, M.sys.wt l = d := M.sys.sum_wt.trans hd_eq.symm
  let k : ℕ := (Group.symmUnitFinset S).card
  let τ : Fin k ≃ Group.symmUnitFinset S :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Group.symmUnitFinset S))).symm
  let s : Fin k → G := fun i ↦ (τ i).val
  have hs_mem : ∀ i : Fin k, s i ∈ Group.symmUnitFinset S := fun i ↦ (τ i).property
  have hs_cov : ∀ a ∈ Group.symmUnitFinset S, ∃ i : Fin k, s i = a := fun a ha ↦
    ⟨τ.symm ⟨a, ha⟩, by simp [s]⟩
  have hs_sym : ∀ i : Fin k, ∃ j : Fin k, s j = (s i)⁻¹ := fun i ↦ by
    have hinv : (s i)⁻¹ ∈ Group.symmUnitFinset S := by
      have hi := hs_mem i
      rw [← Finset.mem_coe, Group.coe_symmUnitFinset, ← Group.inv_symmUnit, Set.mem_inv,
        ← Group.coe_symmUnitFinset, Finset.mem_coe]
      simpa using hi
    exact hs_cov (s i)⁻¹ hinv
  have _ : Group.IsNilpotent G := hnil
  -- Assemble forward sandwich, reverse sandwich, Carnot ball-box, coordinate bound, and volume.
  obtain ⟨A_wb, hA_wb1, hA_wb⟩ := M.wordBall_coord_bound S
  obtain ⟨C_fwd, hCfwd1, hCfwd⟩ := M.mem_carnotBall_of_mem_wordBall hr1 hS s hs_cov
  obtain ⟨C_rev, hCrev1, hCrev⟩ := M.mem_wordBall_of_mem_carnotBall hr1 hS s hs_mem
  obtain ⟨K_box, hKbox1, hKbox⟩ := M.exists_carnotBall_of_box hS s hs_cov
  obtain ⟨V₀, hV₀_nn, hV₀⟩ := M.volume_carnotBall_eq s
  let A_q : ℝ := A_wb ^ r + 1
  have hAq1 : 1 ≤ A_q := by
    have : 0 ≤ A_wb ^ r := pow_nonneg (by linarith) r
    dsimp only [A_q]; linarith
  obtain ⟨C_diff, hCdiff1, hCdiff⟩ := M.carnotMul_inv_diff_bound hAq1
  let C_cube : ℝ := K_box * C_diff
  have hCcube1 : 1 ≤ C_cube := one_le_mul_of_one_le_of_one_le hKbox1 hCdiff1
  -- Disjoint measurable unit cubes Q g = ∏ l, [coordReal g l, coordReal g l + 1).
  let Q : G → Set (Fin M.sys.dim → ℝ) := fun g ↦
    Set.univ.pi fun l : Fin M.sys.dim ↦ Set.Ico (M.coordReal g l) (M.coordReal g l + 1)
  have hQ_meas : ∀ g : G, MeasurableSet (Q g) := fun g ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hQ_vol : ∀ g : G, MeasureTheory.volume (Q g) = 1 := fun g ↦ by
    dsimp only [Q]
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ico]
  have hQ_disj : Set.PairwiseDisjoint (Set.univ : Set G) Q := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have heq_coord : M.sys.evalProd.symm g₁ = M.sys.evalProd.symm g₂ := by
      funext l
      have h1 := hy₁ l trivial
      have h2 := hy₂ l trivial
      simp only [Set.mem_Ico, HallGroup.coordReal_def] at h1 h2
      have hlt1 : (M.sys.evalProd.symm g₁ l : ℝ) < (M.sys.evalProd.symm g₂ l : ℝ) + 1 := by linarith
      have hlt2 : (M.sys.evalProd.symm g₂ l : ℝ) < (M.sys.evalProd.symm g₁ l : ℝ) + 1 := by linarith
      have hz1 : M.sys.evalProd.symm g₁ l < M.sys.evalProd.symm g₂ l + 1 := by exact_mod_cast hlt1
      have hz2 : M.sys.evalProd.symm g₂ l < M.sys.evalProd.symm g₁ l + 1 := by exact_mod_cast hlt2
      omega
    exact hne (M.sys.evalProd.symm.injective heq_coord)
  -- Key exponents β = 1 - 2/(3r) and γ = 1 - 1/r.
  let β : ℝ := 1 - 2 / (3 * (r : ℝ))
  let γ : ℝ := 1 - 1 / (r : ℝ)
  have hγ_le_β : γ ≤ β := by
    dsimp only [γ, β]
    have h1 : 2 / (3 * (r : ℝ)) ≤ 1 / (r : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hr_pos]; linarith
    linarith
  have hβ_le_one : β ≤ 1 := by
    dsimp only [β]
    have : (0 : ℝ) ≤ 2 / (3 * (r : ℝ)) := by positivity
    linarith
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]
    rw [sub_nonneg, div_le_one hr_pos]
    exact_mod_cast hr1
  have hβ_nn : 0 ≤ β := hγ_nn.trans hγ_le_β
  have hd_sub_nn : 0 ≤ (d : ℝ) - 2 / (3 * (r : ℝ)) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hle1 : 2 / (3 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      linarith
    linarith
  -- Shell width constants and threshold N₀.
  let C_out : ℝ := C_fwd + C_cube
  let C_in : ℝ := C_cube + C_rev + 4
  have hCout1 : 1 ≤ C_out := by dsimp only [C_out]; linarith
  have hCin1 : 1 ≤ C_in := by dsimp only [C_in]; linarith
  let N₀ : ℕ := max 2 ⌈(2 * C_in) ^ (3 * r)⌉₊
  let C_big : ℝ := V₀ * (d : ℝ) * (C_out + C_in) * (1 + C_out) ^ (d - 1) + 1
  let C_small : ℝ := (Group.wordGrowth S N₀ : ℝ) + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_small) (le_max_right _ _),
    fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hbig : N₀ ≤ n
  · -- Large `n ≥ N₀`: sandwich disjoint unit cubes in `carnotBall R_out \ carnotBall R_in`.
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hbig
    have hn_thr : (2 * C_in) ^ (3 * r) ≤ (n : ℝ) := by
      have h1 : ⌈(2 * C_in) ^ (3 * r)⌉₊ ≤ n := (le_max_right _ _).trans hbig
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h2Cin_le : 2 * C_in ≤ (n : ℝ) ^ (2 / (3 * (r : ℝ))) := by
      have h2Cin1 : 1 ≤ 2 * C_in := by linarith
      have hpow : ((2 * C_in) ^ (3 * r)) ^ (2 / (3 * (r : ℝ))) = (2 * C_in) ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast (2 * C_in) (3 * r), ← Real.rpow_mul (by linarith)]
        congr 1
        push_cast
        field_simp [hr_pos.ne']
      calc 2 * C_in ≤ (2 * C_in) ^ (2 : ℕ) := le_self_pow₀ h2Cin1 (by decide)
        _ = (2 * C_in) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = ((2 * C_in) ^ (3 * r)) ^ (2 / (3 * (r : ℝ))) := hpow.symm
        _ ≤ (n : ℝ) ^ (2 / (3 * (r : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hn_thr (by positivity)
    have h2Cin_mul : 2 * C_in * (n : ℝ) ^ β ≤ (n : ℝ) := by
      have hprod : (n : ℝ) ^ (2 / (3 * (r : ℝ))) * (n : ℝ) ^ β = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        dsimp only [β]
        rw [show 2 / (3 * (r : ℝ)) + (1 - 2 / (3 * (r : ℝ))) = 1 by ring, Real.rpow_one]
      calc 2 * C_in * (n : ℝ) ^ β
          ≤ (n : ℝ) ^ (2 / (3 * (r : ℝ))) * (n : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right h2Cin_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hprod
    have hγ_pow_le : (n : ℝ) ^ γ ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn1 hγ_le_β
    have hβ_pow_ge1 : 1 ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ_nn
    have hβ_pow_le_n : (n : ℝ) ^ β ≤ (n : ℝ) := by
      calc (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hβ_le_one
        _ = (n : ℝ) := Real.rpow_one _
    let R_out : ℝ := (n : ℝ) + C_out * (n : ℝ) ^ β
    let R_in : ℝ := (n : ℝ) - C_in * (n : ℝ) ^ β
    have hRin_ge1 : 1 ≤ R_in := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      dsimp only [R_in]; linarith
    have hRin_pos : 0 < R_in := by linarith
    have hRin_le_Rout : R_in ≤ R_out := by
      have : 0 ≤ (C_out + C_in) * (n : ℝ) ^ β := by positivity
      dsimp only [R_in, R_out]; linarith
    have hRout_pos : 0 < R_out := lt_of_lt_of_le hRin_pos hRin_le_Rout
    let S_n : Finset G := Group.wordBall S n \ Group.wordBall S (n - 1)
    have hcard_Sn : S_n.card = Group.sphericalGrowth S n := by
      have hsub : Group.wordBall S (n - 1) ⊆ Group.wordBall S n :=
        Group.wordBall_mono (Nat.sub_le n 1)
      have hsucc : Group.sphericalGrowth S n =
          Group.wordGrowth S n - Group.wordGrowth S (n - 1) := by
        simpa [Nat.sub_add_cancel hn] using Group.sphericalGrowth_succ_eq_sub S (n - 1)
      rw [hsucc, ← Group.card_wordBall, ← Group.card_wordBall, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsub]
    have hsub_shell : ⋃ g ∈ (S_n : Set G), Q g ⊆ M.carnotBall s R_out \ M.carnotBall s R_in := by
      rintro y hy
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hy
      obtain ⟨g, hg, hyQ⟩ := hy
      rw [Finset.mem_sdiff] at hg
      have hg_bd : ∀ l : Fin M.sys.dim, |M.coordReal g l| ≤ A_q * (n : ℝ) ^ M.sys.wt l := fun l ↦ by
        have h1 := hA_wb n g hg.1 l
        rw [mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ hA_wb1 (M.sys.wt_le l)).trans (by dsimp only [A_q]; linarith))
          (by positivity))
      have hy_diff : ∀ l : Fin M.sys.dim,
          |y l - M.coordReal g l| ≤ 1 * (n : ℝ) ^ ((M.sys.wt l : ℝ) - 1) := fun l ↦ by
        have hI := hyQ l trivial
        simp only [Set.mem_Ico] at hI
        have habs : |y l - M.coordReal g l| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hw1 : (0 : ℝ) ≤ (M.sys.wt l : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (M.sys.wt l : ℝ) := by exact_mod_cast M.sys.wt_pos l
          linarith
        calc |y l - M.coordReal g l| ≤ 1 := habs
          _ ≤ 1 * (n : ℝ) ^ ((M.sys.wt l : ℝ) - 1) := by
              rw [one_mul]; exact Real.one_le_rpow hn1 hw1
      have hy_bd : ∀ l : Fin M.sys.dim, |y l| ≤ A_q * (n : ℝ) ^ M.sys.wt l := fun l ↦ by
        have hI := hyQ l trivial
        simp only [Set.mem_Ico] at hI
        have h1 := hA_wb n g hg.1 l
        rw [mul_pow] at h1
        have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ M.sys.wt l := one_le_pow₀ hn1
        have h1' : |M.coordReal g l| ≤ A_wb ^ r * (n : ℝ) ^ M.sys.wt l :=
          h1.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hA_wb1 (M.sys.wt_le l)) (by positivity))
        have htri : |y l| ≤ |M.coordReal g l| + |y l - M.coordReal g l| := by
          have : y l = M.coordReal g l + (y l - M.coordReal g l) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        have hsub1 : |y l - M.coordReal g l| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]; linarith
        dsimp only [A_q]; linarith
      let z := M.carnotMul (M.carnotInv (M.coordReal g)) y
      have hz_box : ∀ l : Fin M.sys.dim,
          |z l| ≤ (C_diff * (n : ℝ) ^ γ) ^ M.sys.wt l := fun l ↦ by
        have h1 := hCdiff 1 zero_le_one le_rfl (n : ℝ) hn1 1 zero_le_one y (M.coordReal g)
          hy_bd hg_bd hy_diff l
        have h2 := M.rpow_sub_le_pow_rpow hr1 zero_le_one hn1 l (C := C_diff * 1)
        rw [mul_one] at h1
        rw [mul_one, max_eq_left hCdiff1] at h2
        exact h1.trans h2
      have hz_ball_γ : z ∈ M.carnotBall s (C_cube * (n : ℝ) ^ γ) := by
        have h1 := hKbox (C_diff * (n : ℝ) ^ γ) z (by positivity) hz_box
        rwa [← mul_assoc] at h1
      have hz_ball : z ∈ M.carnotBall s (C_cube * (n : ℝ) ^ β) :=
        M.carnotBall_mono s (mul_le_mul_of_nonneg_left hγ_pow_le (by linarith)) hz_ball_γ
      have hz_inv_ball : M.carnotInv z ∈ M.carnotBall s (C_cube * (n : ℝ) ^ β) :=
        M.carnotInv_mem_carnotBall hs_sym hz_ball
      refine ⟨?_, fun hy_in ↦ ?_⟩
      · -- Outer containment: `y ∈ carnotBall s R_out`.
        have hg_fwd : M.coordReal g ∈ M.carnotBall s ((n : ℝ) + C_fwd * (n : ℝ) ^ β) :=
          M.carnotBall_mono s
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hγ_pow_le (by linarith)))
            (hCfwd n hn g hg.1)
        have hy_eq : y = M.carnotMul (M.coordReal g) z := by
          dsimp only [z]; rw [← M.carnotMul_assoc, M.carnotMul_inv, M.zero_carnotMul]
        rw [hy_eq]
        have hmul := M.carnotBall_mul_subset s hg_fwd hz_ball
        have hrad : (n : ℝ) + C_fwd * (n : ℝ) ^ β + C_cube * (n : ℝ) ^ β = R_out := by
          dsimp only [R_out, C_out]; ring
        rwa [hrad] at hmul
      · -- Inner exclusion: `y ∈ carnotBall s R_in` contradicts `g ∉ wordBall S (n - 1)`.
        let R' : ℝ := R_in + C_cube * (n : ℝ) ^ β
        have hg_eq : M.coordReal g = M.carnotMul y (M.carnotInv z) := by
          dsimp only [z]
          rw [M.carnotInv_mul, M.carnotInv_inv, ← M.carnotMul_assoc, M.carnotMul_inv,
            M.zero_carnotMul]
        have hg_carnot : M.coordReal g ∈ M.carnotBall s R' := by
          rw [hg_eq]
          exact M.carnotBall_mul_subset s hy_in hz_inv_ball
        have hR'_ge1 : 1 ≤ R' := by
          have : 0 ≤ C_cube * (n : ℝ) ^ β := by positivity
          dsimp only [R']; linarith
        have hR'_le_n : R' ≤ (n : ℝ) := by
          have : 0 ≤ (C_rev + 4) * (n : ℝ) ^ β := by positivity
          dsimp only [R', R_in, C_in]; linarith
        have hg_wb := hCrev R' hR'_ge1 g hg_carnot
        have hR'_pow : R' ^ β ≤ (n : ℝ) ^ β := Real.rpow_le_rpow (by linarith) hR'_le_n hβ_nn
        have hsum_le : ⌊R'⌋₊ + ⌈C_rev * R' ^ β⌉₊ ≤ n - 1 := by
          have hfl : (⌊R'⌋₊ : ℝ) ≤ R' := Nat.floor_le (by linarith)
          have hcl : (⌈C_rev * R' ^ β⌉₊ : ℝ) < C_rev * R' ^ β + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          have hcast_le : ((⌊R'⌋₊ + ⌈C_rev * R' ^ β⌉₊ : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
            have hcr : C_rev * R' ^ β ≤ C_rev * (n : ℝ) ^ β :=
              mul_le_mul_of_nonneg_left hR'_pow (by linarith)
            dsimp only [R', R_in, C_in] at hfl ⊢
            linarith
          exact_mod_cast hcast_le
        have hg_prev : g ∈ Group.wordBall S (n - 1) := Group.wordBall_mono hsum_le hg_wb
        exact hg.2 hg_prev
    -- Volume comparison: `S_n.card ≤ V₀ * (R_out ^ d - R_in ^ d)`.
    have hvol_lhs : ENNReal.ofReal (Group.sphericalGrowth S n : ℝ) ≤
        MeasureTheory.volume (M.carnotBall s R_out \ M.carnotBall s R_in) := by
      have hbi : MeasureTheory.volume (⋃ g ∈ (S_n : Set G), Q g) =
          ∑ g ∈ S_n, MeasureTheory.volume (Q g) :=
        MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume)
          (hQ_disj.subset (Set.subset_univ (S_n : Set G))) (fun g _ ↦ hQ_meas g)
      calc ENNReal.ofReal (Group.sphericalGrowth S n : ℝ)
          = (S_n.card : ENNReal) := by rw [← hcard_Sn, ENNReal.ofReal_natCast]
        _ = ∑ g ∈ S_n, MeasureTheory.volume (Q g) := by simp [hQ_vol]
        _ = MeasureTheory.volume (⋃ g ∈ (S_n : Set G), Q g) := hbi.symm
        _ ≤ MeasureTheory.volume (M.carnotBall s R_out \ M.carnotBall s R_in) :=
            MeasureTheory.measure_mono hsub_shell
    have hvol_rhs : MeasureTheory.volume (M.carnotBall s R_out \ M.carnotBall s R_in) =
        ENNReal.ofReal (V₀ * (R_out ^ d - R_in ^ d)) := by
      have hsub_ball : M.carnotBall s R_in ⊆ M.carnotBall s R_out :=
        M.carnotBall_mono s hRin_le_Rout
      have hfin_in : MeasureTheory.volume (M.carnotBall s R_in) ≠ ⊤ := by
        rw [hV₀ R_in hRin_pos]; exact ENNReal.ofReal_ne_top
      have hmeas_in := M.measurableSet_carnotBall s R_in
      rw [MeasureTheory.measure_sdiff hsub_ball hmeas_in.nullMeasurableSet hfin_in,
        hV₀ R_out hRout_pos, hV₀ R_in hRin_pos, hsum_d, ← ENNReal.ofReal_sub _ (by positivity),
        ← mul_sub]
    have hreal_bd : (Group.sphericalGrowth S n : ℝ) ≤ V₀ * (R_out ^ d - R_in ^ d) := by
      have hle := hvol_lhs.trans hvol_rhs.le
      have hdiff_nn : 0 ≤ V₀ * (R_out ^ d - R_in ^ d) :=
        mul_nonneg hV₀_nn (sub_nonneg.mpr (pow_le_pow_left₀ hRin_pos.le hRin_le_Rout d))
      exact (ENNReal.ofReal_le_ofReal_iff hdiff_nn).mp hle
    have hpow_diff : R_out ^ d - R_in ^ d ≤
        (d : ℝ) * (R_out - R_in) * R_out ^ (d - 1) := by
      have habs := abs_pow_sub_pow_le R_out R_in d
      have h1 : R_out ^ d - R_in ^ d ≤ |R_out ^ d - R_in ^ d| := le_abs_self _
      have h2 : |R_out - R_in| = R_out - R_in := abs_of_nonneg (by linarith)
      have h3 : max |R_out| |R_in| = R_out := by
        rw [abs_of_pos hRout_pos, abs_of_pos hRin_pos, max_eq_left hRin_le_Rout]
      rw [h2, h3] at habs
      exact h1.trans habs
    have hgap_eq : R_out - R_in = (C_out + C_in) * (n : ℝ) ^ β := by
      dsimp only [R_out, R_in]; ring
    have hRout_le : R_out ≤ (1 + C_out) * (n : ℝ) := by
      have h1 : C_out * (n : ℝ) ^ β ≤ C_out * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hβ_pow_le_n (by linarith)
      dsimp only [R_out]; linarith
    have hpow_comb : (n : ℝ) ^ β * (n : ℝ) ^ (d - 1) = (n : ℝ) ^ ((d : ℝ) - 2 / (3 * (r : ℝ))) := by
      rw [← Real.rpow_natCast (n : ℝ) (d - 1), ← Real.rpow_add hn_pos,
        Nat.cast_sub hd, Nat.cast_one]
      congr 1; dsimp only [β]; ring
    have hstep : V₀ * (R_out ^ d - R_in ^ d) ≤
        V₀ * (d : ℝ) * (C_out + C_in) * (1 + C_out) ^ (d - 1) *
          (n : ℝ) ^ ((d : ℝ) - 2 / (3 * (r : ℝ))) := by
      calc V₀ * (R_out ^ d - R_in ^ d)
          ≤ V₀ * ((d : ℝ) * (R_out - R_in) * R_out ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hpow_diff hV₀_nn
        _ ≤ V₀ * ((d : ℝ) * ((C_out + C_in) * (n : ℝ) ^ β) *
              ((1 + C_out) * (n : ℝ)) ^ (d - 1)) := by
            rw [hgap_eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hRout_pos.le hRout_le (d - 1)) (by positivity)) hV₀_nn
        _ = V₀ * (d : ℝ) * (C_out + C_in) * (1 + C_out) ^ (d - 1) *
              ((n : ℝ) ^ β * (n : ℝ) ^ (d - 1)) := by rw [mul_pow]; ring
        _ = V₀ * (d : ℝ) * (C_out + C_in) * (1 + C_out) ^ (d - 1) *
              (n : ℝ) ^ ((d : ℝ) - 2 / (3 * (r : ℝ))) := by rw [hpow_comb]
    have hCbig : V₀ * (d : ℝ) * (C_out + C_in) * (1 + C_out) ^ (d - 1) ≤ max C_big C_small :=
      (by dsimp only [C_big]; linarith : _ ≤ C_big).trans (le_max_left _ _)
    exact (hreal_bd.trans hstep).trans
      (mul_le_mul_of_nonneg_right hCbig (Real.rpow_nonneg hn_pos.le _))
  · -- Small `1 ≤ n < N₀`: crude bound by `wordGrowth S N₀`.
    have hlt : n ≤ N₀ := le_of_not_ge hbig
    have h1 : Group.sphericalGrowth S n ≤ Group.wordGrowth S N₀ :=
      (Group.sphericalGrowth_le_wordGrowth S n).trans (Group.monotone_wordGrowth S hlt)
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) - 2 / (3 * (r : ℝ))) :=
      Real.one_le_rpow hn1 hd_sub_nn
    have h1r : (Group.sphericalGrowth S n : ℝ) ≤ C_small := by
      have : (Group.sphericalGrowth S n : ℝ) ≤ (Group.wordGrowth S N₀ : ℝ) := by exact_mod_cast h1
      dsimp only [C_small]; linarith
    calc (Group.sphericalGrowth S n : ℝ)
        ≤ C_small * 1 := by linarith
      _ ≤ max C_big C_small * (n : ℝ) ^ ((d : ℝ) - 2 / (3 * (r : ℝ))) :=
          mul_le_mul (le_max_right _ _) hpow_ge1 zero_le_one
            (le_trans (by positivity : (0 : ℝ) ≤ C_small) (le_max_right _ _))

end HigherStepVolumeBound

end PaperLib.GroupTheory.Growth
