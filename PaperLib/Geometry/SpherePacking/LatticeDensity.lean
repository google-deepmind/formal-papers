module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.Geometry.SpherePacking.BallEllipsoid
public import PaperLib.Geometry.SpherePacking.ContactNumber
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Keith Ball's Lattice Sphere-Packing Density Lower Bound

Formalization of Keith Ball's 1992 lower bound on lattice sphere-packing density in dimension
`n ≥ 2`: there exists a unimodular lattice `Λ = g ℤⁿ` (`g ∈ SL(n, ℝ) / SL(n, ℤ)`) and
radius `r > 0` such that `Λ` is a radius-`r` sphere packing of density
`volume.real (closedBall 0 r) ≥ 2 * (n - 1) * 2 ^ (-n) * ζ(n)`.

## Main declarations

- **Uniform Riemann-sum convergence and large Bang ellipsoids**:
  `EuclideanGeometry.tendsto_ballAllSum_div_volume_uniform`,
  `EuclideanGeometry.exists_admissible_ballEllipsoid_volume_ge`.
- **Mahler compactness and Ball's sphere-packing theorem**:
  `EuclideanGeometry.exists_unimodularLattice_systole_ge_of_admissible_ballEllipsoid`,
  `EuclideanGeometry.exists_unimodularLattice_spherePacking_ball_density`.
- **Dimension-`2` nontriviality witness**:
  `EuclideanGeometry.exists_unimodularLattice_spherePacking_two`.

## References

* William Verreault, *Plank theorems and their applications: a survey*, arXiv:2203.05540 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Filter MeasureTheory Metric Set
open scoped ArithmeticFunction.Moebius BigOperators ENNReal Interval MatrixGroups
open scoped Pointwise RealInnerProductSpace Topology

/-! ### 1. Uniform Riemann-sum convergence and Möbius asymptotics -/

section UniformAsymptotics

private lemma nat_pow_sub_pow_le (b n : ℕ) :
    (b + 2) ^ n - b ^ n ≤ 2 * n * (b + 2) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : b ^ n ≤ (b + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    have hid : (b + 2) ^ (n + 1) - b ^ (n + 1) = (b + 2) * ((b + 2) ^ n - b ^ n) + 2 * b ^ n := by
      zify [hle, Nat.pow_le_pow_left (by omega : b ≤ b + 2) (n + 1)]; ring
    rw [hid]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc (b + 2) * ((b + 2) ^ n - b ^ n) + 2 * b ^ n
          ≤ (b + 2) * (2 * n * (b + 2) ^ (n - 1)) + 2 * (b + 2) ^ n :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left 2 hle)
        _ = 2 * n * ((b + 2) * (b + 2) ^ (n - 1)) + 2 * (b + 2) ^ n := by ring
        _ = 2 * (n + 1) * (b + 2) ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]; ring

private lemma sum_ballHalfSumWeight_ball_le {n : ℕ} (hn : 2 ≤ n) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∑ z ∈ nonzeroLatticeBall n r, ballHalfSumWeight R v z ≤
      (n : ℝ) * (3 : ℝ) ^ (n - 1) * R * r ^ (n - 1) := by
  classical
  let supAbs : (Fin n → ℤ) → ℕ := fun z ↦ Finset.univ.sup fun i ↦ (z i).natAbs
  let intBox (m : ℕ) : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(m : ℤ)) m
  have hsup_le_norm (z : Fin n → ℤ) : (supAbs z : ℝ) ≤ ‖intToEuclid z‖ := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ (z i).natAbs)
    have h1 : (supAbs z : ℝ) = |(z j : ℝ)| := by
      rw [show supAbs z = (z j).natAbs from hj, ← Int.cast_natCast (z j).natAbs,
        Int.natCast_natAbs, Int.cast_abs]
    simpa [h1, Real.norm_eq_abs] using PiLp.norm_apply_le (intToEuclid z) j
  rw [← Finset.sum_fiberwise_of_maps_to (g := supAbs) (t := Finset.Icc 1 ⌊r⌋₊) (fun z hz ↦ by
    rw [mem_nonzeroLatticeBall_iff] at hz
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (intToEuclid_eq_zero_iff.not.mp (norm_pos_iff.mp hz.1))
    exact Finset.mem_Icc.mpr ⟨(Nat.succ_le_of_lt (Int.natAbs_pos.mpr hi₀)).trans
      (Finset.le_sup (f := fun i ↦ (z i).natAbs) (Finset.mem_univ i₀)),
      Nat.le_floor ((hsup_le_norm z).trans hz.2.le)⟩)]
  have hfiber (k : ℕ) (hk : k ∈ Finset.Icc 1 ⌊r⌋₊) :
      ∑ z ∈ (nonzeroLatticeBall n r).filter (fun z ↦ supAbs z = k), ballHalfSumWeight R v z ≤
        (n : ℝ) * (3 : ℝ) ^ (n - 1) * R * (k : ℝ) ^ (n - 2) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    let shell := intBox k \ intBox (k - 1)
    have hnat_abs (a : ℤ) (m : ℕ) : a.natAbs ≤ m ↔ -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ) :=
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have hsub : (nonzeroLatticeBall n r).filter (fun z ↦ supAbs z = k) ⊆ shell := fun z hz ↦ by
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Finset.mem_Icc.mpr ((hnat_abs (z i) k).mp
        ((Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ i)).trans_eq hz.2)),
        fun hprev ↦ ?_⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ (z i).natAbs)
      have := (hnat_abs (z j) (k - 1)).mpr (Finset.mem_Icc.mp (hprev j))
      have : (z j).natAbs = k := hj.symm.trans hz.2
      omega
    have hcard_box (m : ℕ) : (intBox m).card = (2 * m + 1) ^ n := by
      dsimp only [intBox]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]; congr 1; rw [Int.card_Icc]; omega
    have hbox_sub : intBox (k - 1) ⊆ intBox k := fun z hz ↦ by
      rw [Fintype.mem_piFinset] at hz ⊢; intro i
      have hi := Finset.mem_Icc.mp (hz i); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard_shell : (shell.card : ℝ) ≤ 2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (k : ℝ) ^ (n - 1) := by
      have hc : shell.card ≤ 2 * n * (3 * k) ^ (n - 1) := by
        rw [Finset.card_sdiff_of_subset hbox_sub, hcard_box k, hcard_box (k - 1),
          show 2 * (k - 1) + 1 = 2 * k - 1 by omega, show 2 * k + 1 = (2 * k - 1) + 2 by omega]
        refine (nat_pow_sub_pow_le (2 * k - 1) n).trans ?_
        rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * k + 1 ≤ 3 * k) _)
      exact_mod_cast hc.trans_eq (by rw [Nat.mul_pow]; ring)
    have hterm (z : Fin n → ℤ)
        (hz : z ∈ (nonzeroLatticeBall n r).filter (fun z ↦ supAbs z = k)) :
        ballHalfSumWeight R v z ≤ (1 / 2 : ℝ) * (R / k) := by
      rw [Finset.mem_filter, mem_nonzeroLatticeBall_iff] at hz
      have hzn : (k : ℝ) ≤ ‖intToEuclid z‖ := hz.2 ▸ hsup_le_norm z
      have hcs : |⟪intToEuclid z, v⟫| / ‖intToEuclid z‖ ≤ 1 := (div_le_one hz.1.1).mpr <| by
        simpa [hv, mul_one] using abs_real_inner_le_norm (intToEuclid z) v
      have hsq : √(R ^ 2 / ‖intToEuclid z‖ ^ 2 - 1) ≤ R / k := by
        rw [Real.sqrt_le_left (div_nonneg hR hk_pos.le)]
        calc R ^ 2 / ‖intToEuclid z‖ ^ 2 - 1 ≤ R ^ 2 / ‖intToEuclid z‖ ^ 2 := by linarith
          _ ≤ R ^ 2 / (k : ℝ) ^ 2 := by gcongr
          _ = (R / k) ^ 2 := by ring
      rw [ballHalfSumWeight_def]; calc
        _ ≤ (1 / 2 : ℝ) * 1 * (R / k) := by gcongr
        _ = (1 / 2 : ℝ) * (R / k) := by ring
    have hk_pow : (k : ℝ) ^ (n - 1) = (k : ℝ) ^ (n - 2) * k := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    calc ∑ z ∈ (nonzeroLatticeBall n r).filter (fun z ↦ supAbs z = k), ballHalfSumWeight R v z
        ≤ ∑ _z ∈ shell, ((1 / 2 : ℝ) * (R / k)) := (Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
      _ ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (k : ℝ) ^ (n - 1)) * ((1 / 2 : ℝ) * (R / k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
      _ = (n : ℝ) * (3 : ℝ) ^ (n - 1) * R * (k : ℝ) ^ (n - 2) := by
          rw [hk_pow]; field_simp [hk_pos.ne']
  have hpow : r * r ^ (n - 2) = r ^ (n - 1) := by
    conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  calc ∑ k ∈ Finset.Icc 1 ⌊r⌋₊,
        ∑ z ∈ (nonzeroLatticeBall n r).filter (fun z ↦ supAbs z = k), ballHalfSumWeight R v z
      ≤ ∑ k ∈ Finset.Icc 1 ⌊r⌋₊, (n : ℝ) * (3 : ℝ) ^ (n - 1) * R * (k : ℝ) ^ (n - 2) :=
        Finset.sum_le_sum hfiber
    _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊r⌋₊, (n : ℝ) * (3 : ℝ) ^ (n - 1) * R * r ^ (n - 2) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hkr : (k : ℝ) ≤ r :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le hr)
          gcongr
    _ = (⌊r⌋₊ : ℝ) * ((n : ℝ) * (3 : ℝ) ^ (n - 1) * R * r ^ (n - 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, show ⌊r⌋₊ + 1 - 1 = ⌊r⌋₊ by omega, nsmul_eq_mul]
    _ ≤ r * ((n : ℝ) * (3 : ℝ) ^ (n - 1) * R * r ^ (n - 2)) := by gcongr; exact Nat.floor_le hr
    _ = (n : ℝ) * (3 : ℝ) ^ (n - 1) * R * r ^ (n - 1) := by rw [← hpow]; ring

private lemma ballAllSum_le {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ballAllSum n R v ≤ (n : ℝ) * (3 : ℝ) ^ (n - 1) * R ^ n :=
  (sum_ballHalfSumWeight_ball_le hn hR hR hv).trans_eq
    (by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)])

private lemma setIntegral_ballIntegrand_ball_le {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x ≤
      ((1 / 2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ /
        ((n : ℝ) - 1)) * δ ^ (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hint_inv := integrableOn_half_inv_norm_ball hn δ
  have hle : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, (1 / 2 : ℝ) * ‖x‖⁻¹ :=
    setIntegral_mono (ballIntegrand_integrableOn_ball hn hv δ) hint_inv fun x ↦ by
      by_cases hx : x = 0
      · subst hx; simp
      · exact ballIntegrand_le_half_inv_norm hv hx
  have hpol := TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_inv
  rw [finrank_euclideanSpace_fin] at hpol; simp only [smul_eq_mul] at hpol
  have hcongr : Set.EqOn (fun s : ℝ ↦ s ^ (n - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (1 / 2 : ℝ) * ‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ ∂volume.toSphere)
      (fun s : ℝ ↦ ((1 / 2 : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) * s ^ (n - 2))
      (Set.Ioo 0 δ) := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hc : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (1 / 2 : ℝ) * ‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ = (1 / 2 : ℝ) * s⁻¹ := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
    have hsm : s ^ (n - 1) = s ^ (n - 2) * s := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    dsimp only; simp_rw [hc, integral_const, smul_eq_mul]; rw [hsm]; field_simp [hs0.ne']
  have hcast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, show n - 2 + 1 = n - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hpol, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le, integral_pow,
    zero_pow (by omega : n - 2 + 1 ≠ 0), sub_zero, hcast,
    show n - 2 + 1 = n - 1 by omega] at hle
  exact hle.trans_eq (by ring)

private def unitAnnulus (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

private lemma measurableSet_unitAnnulus (n : ℕ) (a b : ℝ) : MeasurableSet (unitAnnulus n a b) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

private lemma volume_real_unitAnnulus_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    volume.real (unitAnnulus n a b) ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) * (b ^ n - a ^ n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsub : unitAnnulus n a b ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.ball 0 a := fun x hx ↦ by
    simp only [unitAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right] at hx ⊢
    exact ⟨hx.2, not_lt.mpr hx.1⟩
  have hlt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.ball 0 a) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top
  have hle := measureReal_mono hsub hlt.ne
  have hbc : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a ⊆ Metric.closedBall 0 b :=
    ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hab)
  have hdisj : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.ball 0 a) :=
    disjoint_sdiff_self_right
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.ball 0 a) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b := by
    ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a
    · simp [hx, hbc hx]
    · simp [hx]
  have hsum : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a) +
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.ball 0 a) := by
    rw [← measure_union hdisj (measurableSet_closedBall.diff measurableSet_ball), hunion]
  have hsdiff : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.ball 0 a) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b) -
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a) := by
    have htr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add measure_ball_lt_top.ne hlt.ne] at htr
    simp only [measureReal_def]; linarith
  rw [hsdiff, Measure.addHaar_real_closedBall' volume 0 (ha.trans hab),
    finrank_euclideanSpace_fin, ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume 0 a,
    Measure.addHaar_real_closedBall' volume 0 ha, finrank_euclideanSpace_fin] at hle
  exact hle.trans_eq (by ring)

private def scaledCube (n : ℕ) (R : ℝ) (z : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (z i : ℝ) ≤ R * x i ∧ R * x i < (z i : ℝ) + 1}

private lemma measurableSet_scaledCube (n : ℕ) (R : ℝ) (z : Fin n → ℤ) :
    MeasurableSet (scaledCube n R z) := by
  have hEq : scaledCube n R z = ⋂ i : Fin n,
      {x : EuclideanSpace ℝ (Fin n) | (z i : ℝ) ≤ R * x i ∧ R * x i < (z i : ℝ) + 1} := by
    ext x; simp [scaledCube]
  rw [hEq]; refine MeasurableSet.iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ R * x.ofLp i) :=
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  exact (measurableSet_le measurable_const hcont.measurable).inter
    (measurableSet_lt hcont.measurable measurable_const)

private lemma mem_scaledCube_floor {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ scaledCube n R (fun i ↦ ⌊R * x i⌋) := fun i ↦
  ⟨Int.floor_le (R * x i), Int.lt_floor_add_one (R * x i)⟩

private lemma pairwiseDisjoint_scaledCube (n : ℕ) (R : ℝ) :
    Pairwise (Function.onFun Disjoint (scaledCube n R)) := by
  intro z₁ z₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro x hx₁ hx₂; apply hne; funext i
  exact (Int.floor_eq_iff.mpr (hx₁ i)).symm.trans (Int.floor_eq_iff.mpr (hx₂ i))

private lemma norm_sub_inv_smul_le_of_mem_scaledCube {n : ℕ} {R : ℝ} (hR : 0 < R)
    {z : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ scaledCube n R z) :
    ‖x - R⁻¹ • intToEuclid z‖ ≤ √n / R := by
  rw [EuclideanSpace.norm_eq]
  have hterm (i : Fin n) : ‖(x - R⁻¹ • intToEuclid z) i‖ ^ 2 ≤ (R⁻¹) ^ 2 := by
    have hlo : R⁻¹ * (z i : ℝ) ≤ x i := by rw [← div_eq_inv_mul, div_le_iff₀' hR]; exact (hx i).1
    have hhi : x i < R⁻¹ * (z i : ℝ) + R⁻¹ := by
      rw [← mul_add_one, mul_comm (R⁻¹), ← div_eq_mul_inv, lt_div_iff₀ hR]; linarith [(hx i).2]
    have habs : |x i - R⁻¹ * (z i : ℝ)| ≤ R⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc √(∑ i : Fin n, ‖(x - R⁻¹ • intToEuclid z) i‖ ^ 2)
      ≤ √(∑ _i : Fin n, (R⁻¹) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = √n * √((R⁻¹) ^ 2) := by simp [Real.sqrt_mul (Nat.cast_nonneg n)]
    _ = √n / R := by rw [Real.sqrt_sq (inv_nonneg.mpr hR.le), div_eq_mul_inv]

private lemma measure_scaledCube_lt_top {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    volume (scaledCube n R z) < ⊤ :=
  (measure_mono (t := Metric.closedBall (R⁻¹ • intToEuclid z) (√n / R)) fun _ hx ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      norm_sub_inv_smul_le_of_mem_scaledCube hR hx).trans_lt measure_closedBall_lt_top

private lemma volume_real_scaledCube (n : ℕ) {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    volume.real (scaledCube n R z) = R⁻¹ ^ n := by
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.pi Set.univ fun i ↦
      Set.Ico (z i : ℝ) ((z i : ℝ) + 1)
  have hpre : scaledCube n R z = (R • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))) ⁻¹' B := by
    ext x; simp only [scaledCube, B, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Ico, LinearMap.smul_apply, LinearMap.id_apply]; rfl
  have hdet : LinearMap.det (R • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))) = R ^ n := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hvolB : volume B = 1 := by
    rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
    simp
  rw [measureReal_def, hpre, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; positivity),
    hdet, hvolB, mul_one, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hR n)),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hR.le n))]

private lemma ballIntegrand_equicontinuous_on_annulus {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ η > 0, ∃ ρ > 0, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ∀ x ∈ unitAnnulus n δ 1, ∀ y ∈ unitAnnulus n δ 1, ‖x - y‖ < ρ →
        |ballIntegrand v x - ballIntegrand v y| < η := by
  intro η hη
  let A := unitAnnulus n δ 1
  have hA_cpt : IsCompact A :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ √(‖x‖ ^ (-2 : ℝ) - 1)
  have hψ_cont : ContinuousOn ψ A := ContinuousOn.sqrt ((ContinuousOn.rpow
    continuous_norm.continuousOn continuousOn_const fun _ hx ↦
      Or.inl (lt_of_lt_of_le hδ (show _ ∈ unitAnnulus n δ 1 from hx).1).ne').sub
    continuousOn_const)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hA_cpt.uniformContinuousOn_of_continuous hψ_cont) η hη
  refine ⟨min (η * δ ^ 2 / 2) ρ₁, by positivity, fun v hv x hx y hy hxy ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := hδ.trans_le hx.1
  have hy_pos : 0 < ‖y‖ := hδ.trans_le hy.1
  have hbi (w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ A) :
      ballIntegrand v w = (1 / 2 : ℝ) * (|⟪w, v⟫| / ‖w‖) * ψ w :=
    ballIntegrand_of_pos_le (hδ.trans_le hw.1) hw.2
  rw [hbi x hx, hbi y hy]
  have hay : |⟪y, v⟫| / ‖y‖ ≤ 1 := (div_le_one hy_pos).mpr <| by
    simpa [hv, mul_one] using abs_real_inner_le_norm y v
  have hψ_bd : ψ x ≤ δ⁻¹ := by
    refine Real.sqrt_le_iff.mpr ⟨inv_nonneg.mpr hδ.le, ?_⟩
    rw [Real.rpow_neg hx_pos.le, Real.rpow_two, inv_pow]
    calc (‖x‖ ^ 2)⁻¹ - 1 ≤ (‖x‖ ^ 2)⁻¹ := by linarith
      _ ≤ (δ ^ 2)⁻¹ := by gcongr; exact hx.1
  have hdir : |(|⟪x, v⟫| / ‖x‖) - (|⟪y, v⟫| / ‖y‖)| ≤ 2 / δ * ‖x - y‖ := by
    have hid : |⟪x, v⟫| / ‖x‖ - |⟪y, v⟫| / ‖y‖ =
        (|⟪x, v⟫| - |⟪y, v⟫|) / ‖x‖ + (|⟪y, v⟫| / ‖y‖) * ((‖y‖ - ‖x‖) / ‖x‖) := by
      field_simp [hx_pos.ne', hy_pos.ne']; ring
    have h1 : |(|⟪x, v⟫| - |⟪y, v⟫|) / ‖x‖| ≤ ‖x - y‖ / δ := by
      rw [abs_div, abs_of_pos hx_pos]
      refine div_le_div₀ (norm_nonneg _) ((abs_abs_sub_abs_le_abs_sub _ _).trans <| by
        rw [← inner_sub_left]; simpa [hv, mul_one] using abs_real_inner_le_norm (x - y) v) hδ hx.1
    have h2 : |(|⟪y, v⟫| / ‖y‖) * ((‖y‖ - ‖x‖) / ‖x‖)| ≤ ‖x - y‖ / δ := by
      rw [abs_mul, abs_div, abs_abs, abs_of_pos hy_pos, abs_div, abs_of_pos hx_pos]
      calc (|⟪y, v⟫| / ‖y‖) * (|‖y‖ - ‖x‖| / ‖x‖)
          ≤ 1 * (‖y - x‖ / δ) := mul_le_mul hay
            (div_le_div₀ (norm_nonneg _) (abs_norm_sub_norm_le y x) hδ hx.1)
            (by positivity) zero_le_one
        _ = ‖x - y‖ / δ := by rw [one_mul, norm_sub_rev]
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hψ_diff : |ψ x - ψ y| < η :=
    hρ₁ x hx y hy (by simpa [dist_eq_norm] using hxy.trans_le (min_le_right _ _))
  have hmain : (1 / 2 : ℝ) * (|⟪x, v⟫| / ‖x‖ * ψ x) - (1 / 2 : ℝ) * (|⟪y, v⟫| / ‖y‖ * ψ y) =
      (1 / 2 : ℝ) * ((|⟪x, v⟫| / ‖x‖ - |⟪y, v⟫| / ‖y‖) * ψ x +
        (|⟪y, v⟫| / ‖y‖) * (ψ x - ψ y)) := by ring
  rw [mul_assoc, mul_assoc, hmain, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hterm1 : |(|⟪x, v⟫| / ‖x‖ - |⟪y, v⟫| / ‖y‖) * ψ x| < η := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |(|⟪x, v⟫| / ‖x‖) - (|⟪y, v⟫| / ‖y‖)| * ψ x
        ≤ (2 / δ * ‖x - y‖) * δ⁻¹ := mul_le_mul hdir hψ_bd (Real.sqrt_nonneg _) (by positivity)
      _ = 2 / δ ^ 2 * ‖x - y‖ := by ring
      _ < 2 / δ ^ 2 * (η * δ ^ 2 / 2) := by gcongr; exact hxy.trans_le (min_le_left _ _)
      _ = η := by field_simp [hδ.ne']
  have hterm2 : |(|⟪y, v⟫| / ‖y‖) * (ψ x - ψ y)| < η := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hay).trans_lt hψ_diff
  calc (1 / 2 : ℝ) * |(|⟪x, v⟫| / ‖x‖ - |⟪y, v⟫| / ‖y‖) * ψ x + (|⟪y, v⟫| / ‖y‖) * (ψ x - ψ y)|
      ≤ (1 / 2 : ℝ) * (|(|⟪x, v⟫| / ‖x‖ - |⟪y, v⟫| / ‖y‖) * ψ x| +
          |(|⟪y, v⟫| / ‖y‖) * (ψ x - ψ y)|) := by gcongr; exact abs_add_le _ _
    _ < (1 / 2 : ℝ) * (η + η) := by gcongr
    _ = η := by ring

private lemma ballIntegrand_ball_split {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {δ : ℝ} (hδ1 : δ ≤ 1)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_meas : MeasurableSet U)
    (hU_sub : U ⊆ unitAnnulus n δ 1)
    (hbi_intOn : IntegrableOn (ballIntegrand v) (unitAnnulus n δ 1) volume) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ballIntegrand v x =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x) +
        (∫ x in U, ballIntegrand v x) + (∫ x in unitAnnulus n δ 1 \ U, ballIntegrand v x) := by
  have hsp0 : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume 0 one_ne_zero
  have hsp_int : IntegrableOn (ballIntegrand v) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      volume := by simp [IntegrableOn, Measure.restrict_eq_zero.mpr hsp0]
  have h1 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ballIntegrand v x =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ballIntegrand v x := by
    rw [← Metric.ball_union_sphere, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        ne_of_lt (Metric.mem_ball.mp h1) (Metric.mem_sphere.mp h2))
      isClosed_sphere.measurableSet (ballIntegrand_integrableOn_ball hn hv 1) hsp_int]
    simp [Measure.restrict_eq_zero.mpr hsp0]
  have hcb2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ∪ unitAnnulus n δ 1 := by
    ext x; simp only [Metric.mem_closedBall, Metric.mem_ball, Set.mem_union, unitAnnulus,
      Set.mem_ofPred, dist_zero_right]
    exact ⟨fun h ↦ (lt_or_ge ‖x‖ δ).imp_right fun hge ↦ ⟨hge, h⟩,
      fun h ↦ h.elim (fun hlt ↦ hlt.le.trans hδ1) And.right⟩
  have h2 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ballIntegrand v x =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x) +
        ∫ x in unitAnnulus n δ 1, ballIntegrand v x := by
    rw [hcb2, setIntegral_union (Set.disjoint_left.mpr fun x h1 (h2 : x ∈ unitAnnulus n δ 1) ↦
        not_le.mpr (by simpa [Metric.mem_ball, dist_zero_right] using h1) h2.1)
      (measurableSet_unitAnnulus n δ 1) (ballIntegrand_integrableOn_ball hn hv δ) hbi_intOn]
  have h3 : ∫ x in unitAnnulus n δ 1, ballIntegrand v x =
      (∫ x in U, ballIntegrand v x) + ∫ x in unitAnnulus n δ 1 \ U, ballIntegrand v x := by
    conv_lhs => rw [← Set.union_sdiff_cancel hU_sub]
    exact setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_unitAnnulus n δ 1).diff hU_meas)
      (hbi_intOn.mono_set hU_sub) (hbi_intOn.mono_set Set.sdiff_subset)
  linarith

/-- **Uniform Riemann-sum convergence** (`n ≥ 2`): `ballAllSum n R v / volume.real (closedBall 0 R)`
converges to `(2 * (n - 1))⁻¹` as `R → ∞`, uniformly over all unit vectors `‖v‖ = 1`. -/
theorem tendsto_ballAllSum_div_volume_uniform {n : ℕ} (hn : 2 ≤ n) :
    ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      |ballAllSum n R v / volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) -
        (2 * ((n : ℝ) - 1))⁻¹| < ε := by
  classical
  intro ε hε
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ω : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  have hvol_R (R : ℝ) (hR : 0 ≤ R) :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) = R ^ n * ω := by
    rw [Measure.addHaar_real_closedBall' volume 0 hR, finrank_euclideanSpace_fin]
  let C₁ : ℝ := ((n : ℝ) * (3 : ℝ) ^ (n - 1)) / ω
  let C₂ : ℝ := ((1 / 2 : ℝ) *
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ / ((n : ℝ) - 1)) / ω
  let C_tail : ℝ := max C₁ C₂ + 1
  have hC_pos : 0 < C_tail := by positivity
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (5 * C_tail))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_pow_le : δ ^ (n - 1) ≤ δ :=
    pow_le_of_le_one hδ_pos.le ((min_le_left _ _).trans (by norm_num)) (by omega)
  have htail_disc {R : ℝ} (hR : 0 < R) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
      (∑ z ∈ nonzeroLatticeBall n (δ * R), ballHalfSumWeight R v z) / (R ^ n * ω) < ε / 5 := by
    have h1 := sum_ballHalfSumWeight_ball_le hn hR.le (by positivity : 0 ≤ δ * R) hv
    calc (∑ z ∈ nonzeroLatticeBall n (δ * R), ballHalfSumWeight R v z) / (R ^ n * ω)
        ≤ ((n : ℝ) * (3 : ℝ) ^ (n - 1) * R * (δ * R) ^ (n - 1)) / (R ^ n * ω) := by gcongr
      _ = C₁ * δ ^ (n - 1) := by
          rw [mul_pow, show (n : ℝ) * 3 ^ (n - 1) * R * (δ ^ (n - 1) * R ^ (n - 1)) =
            (n : ℝ) * 3 ^ (n - 1) * δ ^ (n - 1) * (R ^ (n - 1) * R) by ring,
            ← pow_succ, Nat.sub_add_cancel (by omega)]
          dsimp only [C₁]; field_simp [hω_pos.ne', hR.ne']
      _ ≤ C₁ * δ := mul_le_mul_of_nonneg_left hδ_pow_le (by positivity)
      _ < C_tail * δ := mul_lt_mul_of_pos_right ((le_max_left C₁ C₂).trans_lt (by linarith)) hδ_pos
      _ ≤ C_tail * (ε / (5 * C_tail)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = ε / 5 := by field_simp [hC_pos.ne']
  have htail_cont {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x) / ω < ε / 5 := by
    have hC₂_nn : 0 ≤ C₂ := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (div_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by linarith))
        hω_pos.le
    have h1 := setIntegral_ballIntegrand_ball_le hn hv hδ_pos
    calc (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x) / ω
        ≤ (((1 / 2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ /
            ((n : ℝ) - 1)) * δ ^ (n - 1)) / ω := by gcongr
      _ = C₂ * δ ^ (n - 1) := by dsimp only [C₂]; ring
      _ ≤ C₂ * δ := mul_le_mul_of_nonneg_left hδ_pow_le hC₂_nn
      _ < C_tail * δ := mul_lt_mul_of_pos_right ((le_max_right C₁ C₂).trans_lt (by linarith)) hδ_pos
      _ ≤ C_tail * (ε / (5 * C_tail)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = ε / 5 := by field_simp [hC_pos.ne']
  let η : ℝ := ε * ω / (5 * (ω + 1))
  obtain ⟨ρ, hρ_pos, hρ⟩ := ballIntegrand_equicontinuous_on_annulus hδ_pos η (by positivity)
  have hshell (a : ℝ) (ha : 0 < a) : Tendsto (fun R : ℝ ↦
      ((a + 2 * √n / R) ^ n - (max 0 (a - 2 * √n / R)) ^ n) / δ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ 2 * √n / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hbot : Tendsto (fun R : ℝ ↦ max (0 : ℝ) (a - 2 * √n / R)) atTop (𝓝 a) := by
      simpa [max_eq_right ha.le] using
        (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := a)).sub h0)
    have htop : Tendsto (fun R : ℝ ↦ a + 2 * √n / R) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add h0
    simpa using ((htop.pow n).sub (hbot.pow n)).div_const δ
  have hev_R : ∀ᶠ R : ℝ in atTop, 0 < R ∧ √n / R < ρ ∧ 2 * √n / R < δ / 2 ∧
      ((δ + 2 * √n / R) ^ n - (max 0 (δ - 2 * √n / R)) ^ n) / δ < ε / 10 ∧
      ((1 + 2 * √n / R) ^ n - (max 0 (1 - 2 * √n / R)) ^ n) / δ < ε / 10 :=
    (eventually_gt_atTop 0).and <|
      ((tendsto_const_nhds.div_atTop tendsto_id).eventually (Iio_mem_nhds hρ_pos)).and <|
      ((tendsto_const_nhds.div_atTop tendsto_id).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))).and <|
      ((hshell δ hδ_pos).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 10))).and <|
      ((hshell 1 one_pos).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 10)))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev_R
  refine ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun R hR v hv ↦ ?_⟩
  obtain ⟨hR_pos, hRρ, _, hs1, hs2⟩ := hR₀ R ((le_max_left _ _).trans hR)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  rw [hvol_R R hR_pos.le]
  let Z_all := nonzeroLatticeBall n R; let Z_small := nonzeroLatticeBall n (δ * R)
  let Z_ann := Z_all.filter fun z ↦ δ * R ≤ ‖intToEuclid z‖
  let A_δ := unitAnnulus n δ 1
  let Z_good := Z_ann.filter fun z ↦ scaledCube n R z ⊆ A_δ
  let Z_bd := Z_ann \ Z_good
  have hsplit_sum : ballAllSum n R v = (∑ z ∈ Z_small, ballHalfSumWeight R v z) +
      (∑ z ∈ Z_bd, ballHalfSumWeight R v z) + (∑ z ∈ Z_good, ballHalfSumWeight R v z) := by
    have h1 : ballAllSum n R v =
        (∑ z ∈ Z_small, ballHalfSumWeight R v z) + (∑ z ∈ Z_ann, ballHalfSumWeight R v z) := by
      rw [ballAllSum_def,
        ← Finset.sum_filter_add_sum_filter_not Z_all (fun z ↦ ‖intToEuclid z‖ < δ * R)]
      congr 1
      · refine Finset.sum_congr (by ext z; simp only [Z_all, Z_small, Finset.mem_filter,
          mem_nonzeroLatticeBall_iff]; exact ⟨fun ⟨⟨hp, _⟩, hl⟩ ↦ ⟨hp, hl⟩,
          fun ⟨hp, hl⟩ ↦ ⟨⟨hp, hl.trans_le (mul_le_of_le_one_left hR_pos.le hδ_le1)⟩, hl⟩⟩)
          fun _ _ ↦ rfl
      · refine Finset.sum_congr (by ext z; simp [Z_all, Z_ann, not_lt]) fun _ _ ↦ rfl
    rw [h1, add_assoc]; congr 1
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun z ↦ scaledCube n R z ⊆ A_δ) Z_ann), add_comm]
  have hscaled_weight {z : Fin n → ℤ} (hz : z ∈ Z_ann) :
      ballHalfSumWeight R v z = ballIntegrand v (R⁻¹ • intToEuclid z) := by
    rw [Finset.mem_filter, mem_nonzeroLatticeBall_iff] at hz
    have hnorm : ‖R⁻¹ • intToEuclid z‖ = ‖intToEuclid z‖ / R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), div_eq_inv_mul]
    have hpos : 0 < ‖R⁻¹ • intToEuclid z‖ := hnorm ▸ div_pos hz.1.1 hR_pos
    have hle1 : ‖R⁻¹ • intToEuclid z‖ ≤ 1 := hnorm ▸ (div_le_one hR_pos).mpr hz.1.2.le
    have hinner : |⟪R⁻¹ • intToEuclid z, v⟫| / ‖R⁻¹ • intToEuclid z‖ =
        |⟪intToEuclid z, v⟫| / ‖intToEuclid z‖ := by
      rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hR_pos), hnorm]
      field_simp [hR_pos.ne', hz.1.1.ne']
    have hrpow : ‖R⁻¹ • intToEuclid z‖ ^ (-2 : ℝ) - 1 = R ^ 2 / ‖intToEuclid z‖ ^ 2 - 1 := by
      rw [hnorm, Real.rpow_neg (div_nonneg (norm_nonneg _) hR_pos.le),
        Real.rpow_two, div_pow, inv_div]
    rw [ballHalfSumWeight_def, ballIntegrand_of_pos_le hpos hle1, hinner, hrpow]
  have hweight_bd {z : Fin n → ℤ} (hz : z ∈ Z_ann) : ballHalfSumWeight R v z ≤ δ⁻¹ := by
    rw [hscaled_weight hz]
    have hz_norm : δ ≤ ‖R⁻¹ • intToEuclid z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_eq_div,
        le_div_iff₀ hR_pos]; exact (Finset.mem_filter.mp hz).2
    exact (ballIntegrand_le_half_inv_norm hv (norm_pos_iff.mp (hδ_pos.trans_le hz_norm))).trans
      (by nlinarith [inv_anti₀ hδ_pos hz_norm, inv_pos.mpr hδ_pos])
  let Shell := unitAnnulus n (max 0 (δ - 2 * √n / R)) (δ + 2 * √n / R) ∪
      unitAnnulus n (max 0 (1 - 2 * √n / R)) (1 + 2 * √n / R)
  have hShell_vol : δ⁻¹ * (volume.real Shell / ω) < ε / 5 := by
    have hpiece (a : ℝ) (ha : 0 ≤ a)
        (hs : ((a + 2 * √n / R) ^ n - (max 0 (a - 2 * √n / R)) ^ n) / δ < ε / 10) :
        δ⁻¹ * (volume.real (unitAnnulus n (max 0 (a - 2 * √n / R)) (a + 2 * √n / R)) / ω) <
          ε / 10 := by
      have hle := volume_real_unitAnnulus_le (by omega : 1 ≤ n)
        (a := max 0 (a - 2 * √n / R)) (b := a + 2 * √n / R) (le_max_left 0 _)
        (max_le (by positivity) (by linarith [show 0 ≤ 2 * √n / R by positivity]))
      calc δ⁻¹ * (volume.real (unitAnnulus n _ _) / ω)
          ≤ δ⁻¹ * ((ω * ((a + 2 * √n / R) ^ n - (max 0 (a - 2 * √n / R)) ^ n)) / ω) := by gcongr
        _ = ((a + 2 * √n / R) ^ n - (max 0 (a - 2 * √n / R)) ^ n) / δ := by
            field_simp [hω_pos.ne', hδ_pos.ne']
        _ < ε / 10 := hs
    have hunion : volume.real Shell ≤
        volume.real (unitAnnulus n (max 0 (δ - 2 * √n / R)) (δ + 2 * √n / R)) +
          volume.real (unitAnnulus n (max 0 (1 - 2 * √n / R)) (1 + 2 * √n / R)) :=
      measureReal_union_le _ _
    have hmul : δ⁻¹ * (volume.real Shell / ω) ≤
        δ⁻¹ * (volume.real (unitAnnulus n (max 0 (δ - 2 * √n / R)) (δ + 2 * √n / R)) / ω) +
        δ⁻¹ * (volume.real (unitAnnulus n (max 0 (1 - 2 * √n / R)) (1 + 2 * √n / R)) / ω) :=
      calc δ⁻¹ * (volume.real Shell / ω)
          ≤ δ⁻¹ * ((volume.real (unitAnnulus n (max 0 (δ - 2 * √n / R)) (δ + 2 * √n / R)) +
              volume.real (unitAnnulus n (max 0 (1 - 2 * √n / R)) (1 + 2 * √n / R))) / ω) := by
            gcongr
        _ = _ := by ring
    linarith [hpiece δ hδ_pos.le hs1, hpiece 1 zero_le_one hs2]
  have hsqrt_le2 : √n / R ≤ 2 * √n / R := by
    rw [mul_div_assoc]; linarith [show 0 ≤ √n / R by positivity]
  have h2sqrt_nn : 0 ≤ 2 * √n / R := by positivity
  have hcube_not_sub {z : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ scaledCube n R z)
      (hnot : ¬ (scaledCube n R z ⊆ A_δ)) (hx_ge : δ - 2 * √n / R ≤ ‖x‖)
      (hx_le : ‖x‖ ≤ 1 + 2 * √n / R) : x ∈ Shell := by
    obtain ⟨y, hy_cube, hy_notA⟩ := Set.not_subset.mp hnot
    have hxy : ‖x - y‖ ≤ 2 * √n / R :=
      calc ‖x - y‖ ≤ ‖x - R⁻¹ • intToEuclid z‖ + ‖R⁻¹ • intToEuclid z - y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ √n / R + √n / R := by
            rw [norm_sub_rev (R⁻¹ • intToEuclid z) y]
            exact add_le_add (norm_sub_inv_smul_le_of_mem_scaledCube hR_pos hx)
              (norm_sub_inv_smul_le_of_mem_scaledCube hR_pos hy_cube)
        _ = 2 * √n / R := by ring
    rcases (by by_contra hcon; push Not at hcon; exact hy_notA hcon : ‖y‖ < δ ∨ 1 < ‖y‖) with
        hy_lt | hy_gt
    · left; exact ⟨max_le (norm_nonneg x) hx_ge, by linarith [norm_sub_norm_le x y, hxy]⟩
    · right; have hyx := norm_sub_norm_le y x; rw [norm_sub_rev] at hyx
      exact ⟨max_le (norm_nonneg x) (by linarith), hx_le⟩
  have hbd_sub : ∀ z ∈ Z_bd, scaledCube n R z ⊆ Shell := fun z hz x hx ↦ by
    have hz_ann : z ∈ Z_ann := Finset.sdiff_subset hz
    have hnz : ‖R⁻¹ • intToEuclid z‖ = ‖intToEuclid z‖ / R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_eq_div]
    have hz_lo : δ ≤ ‖R⁻¹ • intToEuclid z‖ :=
      hnz ▸ (le_div_iff₀ hR_pos).mpr (Finset.mem_filter.mp hz_ann).2
    have hz_hi : ‖R⁻¹ • intToEuclid z‖ < 1 :=
      hnz ▸ (div_lt_one hR_pos).mpr
        (mem_nonzeroLatticeBall_iff.mp (Finset.mem_filter.mp hz_ann).1).2
    have hxz := norm_sub_inv_smul_le_of_mem_scaledCube hR_pos hx
    have h1 := norm_sub_norm_le x (R⁻¹ • intToEuclid z)
    have h2 := norm_sub_norm_le (R⁻¹ • intToEuclid z) x; rw [norm_sub_rev] at h2
    exact hcube_not_sub hx (by simpa [Z_good, hz_ann] using (Finset.mem_sdiff.mp hz).2)
      (by linarith [hsqrt_le2]) (by linarith [hsqrt_le2])
  have hrem_sub : A_δ \ (⋃ z ∈ Z_good, scaledCube n R z) ⊆ Shell := fun x ⟨hxA, hx_not⟩ ↦ by
    let z := fun i ↦ ⌊R * x i⌋
    have hx_cube : x ∈ scaledCube n R z := mem_scaledCube_floor R x
    have hxz := norm_sub_inv_smul_le_of_mem_scaledCube hR_pos hx_cube
    have hz_not_good : z ∉ Z_good := fun hzg ↦ hx_not (Set.mem_biUnion hzg hx_cube)
    by_cases hz_ann : z ∈ Z_ann
    · exact hcube_not_sub hx_cube (fun hsub ↦ hz_not_good (Finset.mem_filter.mpr ⟨hz_ann, hsub⟩))
        (by linarith [hxA.1, h2sqrt_nn]) (hxA.2.trans (by linarith [h2sqrt_nn]))
    · have hz_norm : ‖R⁻¹ • intToEuclid z‖ < δ ∨ 1 ≤ ‖R⁻¹ • intToEuclid z‖ := by
        by_contra hcon; push Not at hcon
        have hnz : ‖R⁻¹ • intToEuclid z‖ = ‖intToEuclid z‖ / R := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_eq_div]
        have hpos : 0 < ‖intToEuclid z‖ :=
          (div_pos_iff_of_pos_right hR_pos).mp (hnz ▸ hδ_pos.trans_le hcon.1)
        exact hz_ann (Finset.mem_filter.mpr ⟨mem_nonzeroLatticeBall_iff.mpr
          ⟨hpos, (div_lt_one hR_pos).mp (hnz ▸ hcon.2)⟩, (le_div_iff₀ hR_pos).mp (hnz ▸ hcon.1)⟩)
      rcases hz_norm with hz_lt | hz_ge
      · left; exact ⟨max_le (norm_nonneg x) (by linarith [hxA.1, h2sqrt_nn]),
          by linarith [norm_sub_norm_le x (R⁻¹ • intToEuclid z), hsqrt_le2]⟩
      · right; have h := norm_sub_norm_le (R⁻¹ • intToEuclid z) x; rw [norm_sub_rev] at h
        exact ⟨max_le (norm_nonneg x) (by linarith [hsqrt_le2]),
          hxA.2.trans (by linarith [h2sqrt_nn])⟩
  have hShell_lt_top : volume Shell < ⊤ :=
    (measure_mono (t := Metric.closedBall 0 (1 + 2 * √n / R)) fun x hx ↦ by
      rcases hx with hx | hx <;>
        simp only [unitAnnulus, Metric.mem_closedBall, dist_zero_right] at hx ⊢
      · exact hx.2.trans (by linarith)
      · exact hx.2).trans_lt measure_closedBall_lt_top
  have hbd_sum_le : (∑ z ∈ Z_bd, ballHalfSumWeight R v z) / (R ^ n * ω) ≤
      δ⁻¹ * (volume.real Shell / ω) := by
    have hvol_bd : (∑ z ∈ Z_bd, volume.real (scaledCube n R z)) ≤ volume.real Shell := by
      rw [← measureReal_biUnion_finset ((pairwiseDisjoint_scaledCube n R).set_pairwise _)
        (fun z _ ↦ measurableSet_scaledCube n R z)
        fun z _ ↦ (measure_scaledCube_lt_top hR_pos z).ne]
      exact measureReal_mono (Set.iUnion₂_subset hbd_sub) hShell_lt_top.ne
    calc (∑ z ∈ Z_bd, ballHalfSumWeight R v z) / (R ^ n * ω)
        = (∑ z ∈ Z_bd, volume.real (scaledCube n R z) * ballHalfSumWeight R v z) / ω := by
          rw [← div_div, Finset.sum_div]; congr 1
          exact Finset.sum_congr rfl fun z _ ↦ by
            rw [volume_real_scaledCube n hR_pos z, inv_pow, div_eq_inv_mul]
      _ ≤ (∑ z ∈ Z_bd, volume.real (scaledCube n R z) * δ⁻¹) / ω := by
          gcongr with z hz; exact hweight_bd (Finset.sdiff_subset hz)
      _ ≤ δ⁻¹ * (volume.real Shell / ω) := by
          rw [← Finset.sum_mul, mul_div_assoc', mul_comm _ δ⁻¹]; gcongr
  have hA_sub : A_δ ⊆ Metric.closedBall 0 1 := fun _ hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hA_lt_top : volume A_δ < ⊤ := (measure_mono hA_sub).trans_lt measure_closedBall_lt_top
  have hbi_intOn : IntegrableOn (ballIntegrand v) A_δ volume := by
    refine (integrableOn_const (C := δ⁻¹) hA_lt_top.ne).mono'
      (ballIntegrand_measurable v).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitAnnulus n δ 1)] with x hx
    rw [Real.norm_of_nonneg (ballIntegrand_nonneg v x)]
    exact (ballIntegrand_le_half_inv_norm hv (norm_pos_iff.mp (hδ_pos.trans_le hx.1))).trans
      (by nlinarith [inv_anti₀ hδ_pos hx.1, inv_pos.mpr hδ_pos])
  let U := ⋃ z ∈ Z_good, scaledCube n R z
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion Z_good fun z _ ↦ measurableSet_scaledCube n R z
  have hgood_union : U ⊆ A_δ := fun _ hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨z, hz, hxz⟩; exact (Finset.mem_filter.mp hz).2 hxz
  have hgood_diff : |((∑ z ∈ Z_good, ballHalfSumWeight R v z) / (R ^ n * ω)) -
      (∫ x in U, ballIntegrand v x) / ω| < ε / 5 := by
    have hint_cube : ∀ z ∈ Z_good, IntegrableOn (ballIntegrand v) (scaledCube n R z) volume :=
      fun z hz ↦ hbi_intOn.mono_set (Finset.mem_filter.mp hz).2
    rw [show U = ⋃ z ∈ Z_good, scaledCube n R z from rfl,
      integral_biUnion_finset Z_good (fun z _ ↦ measurableSet_scaledCube n R z)
        (fun z₁ _ z₂ _ h ↦ pairwiseDisjoint_scaledCube n R h) hint_cube]
    have hsum_cube : (∑ z ∈ Z_good, ballHalfSumWeight R v z) / R ^ n =
        ∑ z ∈ Z_good, ∫ x in scaledCube n R z, ballHalfSumWeight R v z := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, volume_real_scaledCube n hR_pos z, inv_pow,
        div_eq_inv_mul, mul_comm]
    have hdiff_cube : |(∑ z ∈ Z_good, ballHalfSumWeight R v z) / R ^ n -
          ∑ z ∈ Z_good, ∫ x in scaledCube n R z, ballIntegrand v x| ≤
        ∑ z ∈ Z_good, η * volume.real (scaledCube n R z) := by
      rw [hsum_cube, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
      have hz_ann : z ∈ Z_ann := (Finset.mem_filter.mp hz).1
      have hz_sub : scaledCube n R z ⊆ A_δ := (Finset.mem_filter.mp hz).2
      have hzc : R⁻¹ • intToEuclid z ∈ A_δ := by
        have hnz : ‖R⁻¹ • intToEuclid z‖ = ‖intToEuclid z‖ / R := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), div_eq_inv_mul]
        exact ⟨hnz.symm ▸ (le_div_iff₀ hR_pos).mpr (Finset.mem_filter.mp hz_ann).2,
          hnz.symm ▸ (div_le_one hR_pos).mpr
            (mem_nonzeroLatticeBall_iff.mp (Finset.mem_filter.mp hz_ann).1).2.le⟩
      rw [← integral_sub (integrableOn_const (measure_scaledCube_lt_top hR_pos z).ne)
          (hint_cube z hz), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hbound : ∫ x in scaledCube n R z, ‖ballHalfSumWeight R v z - ballIntegrand v x‖ ≤
          ∫ _x in scaledCube n R z, η :=
        setIntegral_mono_on
          ((integrableOn_const (measure_scaledCube_lt_top hR_pos z).ne).sub (hint_cube z hz)).norm
          (integrableOn_const (measure_scaledCube_lt_top hR_pos z).ne)
          (measurableSet_scaledCube n R z) fun x hx ↦ by
            rw [Real.norm_eq_abs, hscaled_weight hz_ann]
            exact (hρ v hv (R⁻¹ • intToEuclid z) hzc x (hz_sub hx)
              (by rw [norm_sub_rev]
                  exact (norm_sub_inv_smul_le_of_mem_scaledCube hR_pos hx).trans_lt hRρ)).le
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hbound
    have hvol_U : (∑ z ∈ Z_good, volume.real (scaledCube n R z)) ≤ volume.real A_δ := by
      rw [← measureReal_biUnion_finset ((pairwiseDisjoint_scaledCube n R).set_pairwise _)
        (fun z _ ↦ measurableSet_scaledCube n R z)
        fun z _ ↦ (measure_scaledCube_lt_top hR_pos z).ne]
      exact measureReal_mono hgood_union hA_lt_top.ne
    have hA_le_ω : volume.real A_δ ≤ ω := measureReal_mono hA_sub measure_closedBall_lt_top.ne
    calc |(∑ z ∈ Z_good, ballHalfSumWeight R v z) / (R ^ n * ω) -
            (∑ z ∈ Z_good, ∫ x in scaledCube n R z, ballIntegrand v x) / ω|
        = |(∑ z ∈ Z_good, ballHalfSumWeight R v z) / R ^ n -
            ∑ z ∈ Z_good, ∫ x in scaledCube n R z, ballIntegrand v x| / ω := by
          rw [show (∑ z ∈ Z_good, ballHalfSumWeight R v z) / (R ^ n * ω) -
              (∑ z ∈ Z_good, ∫ x in scaledCube n R z, ballIntegrand v x) / ω =
              ((∑ z ∈ Z_good, ballHalfSumWeight R v z) / R ^ n -
                ∑ z ∈ Z_good, ∫ x in scaledCube n R z, ballIntegrand v x) / ω by
              field_simp [hω_pos.ne', hR_pos.ne'], abs_div, abs_of_pos hω_pos]
      _ ≤ (∑ z ∈ Z_good, η * volume.real (scaledCube n R z)) / ω :=
          div_le_div_of_nonneg_right hdiff_cube hω_pos.le
      _ ≤ η * (volume.real A_δ / ω) := by rw [← Finset.mul_sum, mul_div_assoc']; gcongr
      _ ≤ η * (ω / ω) := by gcongr
      _ < ε / 5 := by
          rw [div_self hω_pos.ne', mul_one]; dsimp only [η]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hrem_int : |(∫ x in A_δ \ U, ballIntegrand v x) / ω| < ε / 5 := by
    have hnonneg : 0 ≤ ∫ x in A_δ \ U, ballIntegrand v x :=
      setIntegral_nonneg ((measurableSet_unitAnnulus n δ 1).diff hU_meas)
        fun x _ ↦ ballIntegrand_nonneg v x
    have hle : ∫ x in A_δ \ U, ballIntegrand v x ≤ volume.real (A_δ \ U) * δ⁻¹ := by
      have h1 : ∫ x in A_δ \ U, ballIntegrand v x ≤ ∫ _x in A_δ \ U, δ⁻¹ :=
        setIntegral_mono_on (hbi_intOn.mono_set Set.sdiff_subset)
          (integrableOn_const ((measure_mono (Set.sdiff_subset (t := U))).trans_lt hA_lt_top).ne)
          ((measurableSet_unitAnnulus n δ 1).diff hU_meas) fun x hx ↦
          (ballIntegrand_le_half_inv_norm hv (norm_pos_iff.mp (hδ_pos.trans_le hx.1.1))).trans
            (by nlinarith [inv_anti₀ hδ_pos hx.1.1, inv_pos.mpr hδ_pos])
      simpa [setIntegral_const, smul_eq_mul] using h1
    have hvol_rem : volume.real (A_δ \ U) ≤ volume.real Shell :=
      measureReal_mono hrem_sub hShell_lt_top.ne
    rw [abs_of_nonneg (div_nonneg hnonneg hω_pos.le)]
    calc (∫ x in A_δ \ U, ballIntegrand v x) / ω
        ≤ (volume.real (A_δ \ U) * δ⁻¹) / ω := by gcongr
      _ ≤ (volume.real Shell * δ⁻¹) / ω := by gcongr
      _ = δ⁻¹ * (volume.real Shell / ω) := by ring
      _ < ε / 5 := hShell_vol
  have hball_split := ballIntegrand_ball_split hn hv ((min_le_left _ _).trans (by norm_num))
    hU_meas hgood_union hbi_intOn
  have hexact : (2 * ((n : ℝ) - 1))⁻¹ =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ballIntegrand v x) / ω := by
    rw [setIntegral_ballIntegrand_unitBall hn hv]; field_simp [hω_pos.ne']; rfl
  have hbd_lt : |(∑ z ∈ Z_bd, ballHalfSumWeight R v z) / (R ^ n * ω)| < ε / 5 := by
    rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ ballHalfSumWeight_nonneg _ _ _)
      (by positivity))]; exact hbd_sum_le.trans_lt hShell_vol
  have hdisc_lt : |(∑ z ∈ Z_small, ballHalfSumWeight R v z) / (R ^ n * ω)| < ε / 5 := by
    rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ ballHalfSumWeight_nonneg _ _ _)
      (by positivity))]; exact htail_disc hR_pos hv
  have hcont_lt :
      |(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x) / ω| < ε / 5 := by
    rw [abs_of_nonneg (div_nonneg (setIntegral_nonneg measurableSet_ball
      fun _ _ ↦ ballIntegrand_nonneg _ _) hω_pos.le)]; exact htail_cont hv
  rw [hsplit_sum, hexact, hball_split, add_div, add_div, add_div, add_div]
  let a := (∑ z ∈ Z_small, ballHalfSumWeight R v z) / (R ^ n * ω)
  let b := (∑ z ∈ Z_bd, ballHalfSumWeight R v z) / (R ^ n * ω)
  let c := (∑ z ∈ Z_good, ballHalfSumWeight R v z) / (R ^ n * ω) -
    (∫ x in U, ballIntegrand v x) / ω
  let d := (∫ x in A_δ \ U, ballIntegrand v x) / ω
  let e := (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, ballIntegrand v x) / ω
  have hid : (a + b + (∑ z ∈ Z_good, ballHalfSumWeight R v z) / (R ^ n * ω)) -
      (e + (∫ x in U, ballIntegrand v x) / ω + d) = a + b + c - d - e := by
    dsimp [a, b, c, d, e]; ring
  rw [hid]
  have htri : |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
    have := abs_sub (a + b + c - d) e; have := abs_sub (a + b + c) d
    have := abs_add_le (a + b) c; have := abs_add_le a b; linarith
  linarith [htri, hdisc_lt, hbd_lt, hgood_diff, hrem_int, hcont_lt]

/-- **Ball's ellipsoid volume lower bound** (`n ≥ 2`): for every `ε > 0`, for all sufficiently
large `R`, there exists `u : EuclideanSpace ℝ (Fin n)` admissible for all `z ∈ ℤⁿ \ {0}` whose
ellipsoid `ballEllipsoid u R` has volume at least `2 * (n - 1) * ζ(n) - ε`. -/
theorem exists_admissible_ballEllipsoid_volume_ge {n : ℕ} (hn : 2 ≤ n) :
    ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ z : Fin n → ℤ, z ≠ 0 →
        R ^ 2 ≤ ⟪u, intToEuclid z⟫ ^ 2 + ‖intToEuclid z‖ ^ 2) ∧
      2 * ((n : ℝ) - 1) * (riemannZeta n).re - ε ≤ volume.real (ballEllipsoid u R) := by
  classical
  intro ε hε
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1_re : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn1_cx : (1 : ℝ) < ((n : ℂ)).re := by simpa using hn1_re
  let z_re : ℝ := (riemannZeta (n : ℂ)).re
  have hz_pos : 0 < z_re := riemannZeta_re_pos_of_one_lt hn1_re
  have hz_im : (riemannZeta (n : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hn1_re
  let c : ℝ := (2 * ((n : ℝ) - 1))⁻¹
  have hc_pos : 0 < c := by positivity
  let L : ℝ := 2 * ((n : ℝ) - 1) * z_re
  by_cases hLε : L - ε ≤ 0
  · refine ⟨1, one_pos, fun R hR ↦ ?_⟩
    obtain ⟨u, hadm, _⟩ := exists_admissible_primitive_ballEllipsoid n (by linarith : 0 < R)
    exact ⟨u, hadm, hLε.trans measureReal_nonneg⟩
  · let M₀ : ℝ := c / z_re
    have hM₀_pos : 0 < M₀ := div_pos hc_pos hz_pos
    have hM₀_inv : M₀⁻¹ = L := by dsimp only [M₀, L, c]; field_simp [hz_pos.ne']
    obtain ⟨η₀, hη₀_pos, hη₀_lt⟩ := Metric.continuousAt_iff.mp
      (continuousAt_inv₀ hM₀_pos.ne') (ε / 2) (by positivity)
    let η : ℝ := η₀ / 2; have hη_pos : 0 < η := half_pos hη₀_pos
    let M : ℝ := M₀ + η; have hM_pos : 0 < M := add_pos hM₀_pos hη_pos
    have hMη_inv : L - ε / 2 < M⁻¹ := by
      have h1 := hη₀_lt (x := M)
        (by simp only [M, dist_self_add_left, Real.norm_eq_abs, abs_of_pos hη_pos]
            dsimp only [η]; linarith)
      rw [Real.dist_eq, hM₀_inv] at h1; linarith [abs_lt.mp h1]
    have hL_mu : LSeries (fun k : ℕ ↦ (μ k : ℂ)) (n : ℂ) = ((z_re⁻¹ : ℝ) : ℂ) := by
      have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hn1_cx
      rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hn1_cx,
        show riemannZeta (n : ℂ) = (z_re : ℂ) from Complex.ext rfl hz_im] at hmul
      rw [eq_inv_of_mul_eq_one_right hmul, Complex.ofReal_inv]
    have hHasSum :
        HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (μ k : ℝ) / (k : ℝ) ^ n) z_re⁻¹ := by
      refine (Complex.reCLM.hasSum (hL_mu ▸
        (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hn1_cx).LSeriesHasSum)).congr_fun
        fun k ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp only [hk, ite_false, Complex.reCLM_apply, LSeries.term_of_ne_zero hk,
          Complex.cpow_natCast]
        have : (((μ k : ℤ) : ℂ) / (k : ℂ) ^ n) = (((μ k : ℝ) / (k : ℝ) ^ n : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.ofReal_re]
    obtain ⟨K₁, hK₁⟩ :=
      Metric.tendsto_atTop.mp hHasSum.tendsto_sum_nat (η / (3 * c)) (by positivity)
    let C_bd : ℝ := (n : ℝ) * (3 : ℝ) ^ (n - 1)
    let ω : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hω_pos : 0 < ω :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
        measure_closedBall_lt_top.ne
    obtain ⟨K₂, hK₂⟩ := Metric.cauchySeq_iff.mp
      (Real.summable_nat_pow_inv.mpr (by omega : 1 < n)).hasSum.tendsto_sum_nat.cauchySeq
      (η / (3 * ((C_bd / ω) + 1))) (by positivity)
    let K : ℕ := max (max K₁ K₂) 1; have hK_pos : 0 < K := by positivity
    have hK_mu : |∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / (k : ℝ) ^ n - z_re⁻¹| < η / (3 * c) := by
      have hsum_eq : ∑ k ∈ Finset.range (K + 1),
          (if k = 0 then (0 : ℝ) else (μ k : ℝ) / (k : ℝ) ^ n) =
          ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / (k : ℝ) ^ n := by
        have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by ext k; simp; omega
        rw [hrange, Finset.sum_insert (by simp)]; simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
          simp [hk0]
      simpa [Real.dist_eq, hsum_eq] using hK₁ (K + 1) (by omega)
    obtain ⟨R₁, hR₁_pos, hR₁⟩ :=
      tendsto_ballAllSum_div_volume_uniform hn (η / (3 * K)) (by positivity)
    have hR_lim : Tendsto (fun R : ℝ ↦ (R ^ n * ω) / √(1 + (M * (R ^ n * ω)) ^ 2))
        atTop (𝓝 M⁻¹) := by
      have hpow_inf : Tendsto (fun R : ℝ ↦ R ^ n * ω) atTop atTop :=
        (tendsto_pow_atTop (by omega : n ≠ 0)).atTop_mul_const hω_pos
      have hg : Tendsto (fun t : ℝ ↦ t / √(1 + (M * t) ^ 2)) atTop (𝓝 M⁻¹) := by
        have hinv : Tendsto (fun t : ℝ ↦ √((t⁻¹) ^ 2 + M ^ 2)) atTop (𝓝 M) := by
          have h0 := ((tendsto_inv_atTop_zero.pow 2).add_const (M ^ 2)).sqrt
          rwa [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hM_pos.le] at h0
        have hfg : ∀ᶠ t : ℝ in atTop,
            t / √(1 + (M * t) ^ 2) = (√((t⁻¹) ^ 2 + M ^ 2))⁻¹ := by
          filter_upwards [eventually_gt_atTop 0] with t ht
          have hsq : 1 + (M * t) ^ 2 = t ^ 2 * ((t⁻¹) ^ 2 + M ^ 2) := by field_simp [ht.ne']
          rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]; field_simp [ht.ne']
        exact (hinv.inv₀ hM_pos.ne').congr' (hfg.mono fun _ h ↦ h.symm)
      exact hg.comp hpow_inf
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hR_lim.eventually (Ioi_mem_nhds hMη_inv))
    refine ⟨max (max (K : ℝ) ((K : ℝ) * R₁)) (max R₂ 1),
      lt_of_lt_of_le one_pos ((le_max_right R₂ 1).trans (le_max_right _ _)), fun R hR ↦ ?_⟩
    have hR_K : (K : ℝ) ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hR_KR1 : (K : ℝ) * R₁ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hR_R2 : R₂ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
    have hR_pos : 0 < R :=
      lt_of_lt_of_le one_pos ((le_max_right R₂ 1).trans ((le_max_right _ _).trans hR))
    obtain ⟨u, hadm, hu_bd⟩ := exists_admissible_primitive_ballEllipsoid n hR_pos
    refine ⟨u, hadm, ?_⟩
    have hvol_R (r : ℝ) (hr : 0 ≤ r) :
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = r ^ n * ω := by
      rw [Measure.addHaar_real_closedBall' volume 0 hr, finrank_euclideanSpace_fin]
    have hvol_ell : volume.real (ballEllipsoid u R) = (√(1 + ‖u‖ ^ 2))⁻¹ * (R ^ n * ω) := by
      rw [measureReal_def, volume_ballEllipsoid u hR_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def, hvol_R R hR_pos.le]
    by_cases hu0 : u = 0
    · rw [hu0, ballEllipsoid_zero_eq_closedBall hR_pos.le, hvol_R R hR_pos.le]
      have hle : (R ^ n * ω) / √(1 + (M * (R ^ n * ω)) ^ 2) ≤ R ^ n * ω :=
        div_le_self (by positivity) (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))
      linarith [hR₂ R hR_R2]
    · set v : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have hu_prim : ‖u‖ ≤ ballPrimSum n R v := by
        simpa [v, hu0, ballPrimSum_def, ballHalfSumWeight_def, Finset.mul_sum, mul_assoc] using
          hu_bd
      have hK_fl : K ≤ ⌊R⌋₊ := Nat.le_floor hR_K
      have hsum_split : ballPrimSum n R v =
          (∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * ballAllSum n (R / k) v) +
          (∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, (μ k : ℝ) * ballAllSum n (R / k) v) := by
        have hIcc : Finset.Icc 1 ⌊R⌋₊ = Finset.Icc 1 K ∪ Finset.Icc (K + 1) ⌊R⌋₊ := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [ballPrimSum_eq_sum_moebius_ballAllSum n hR_pos.le v, hIcc, Finset.sum_union
          (Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)]
      have hhead : |(∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) * ballAllSum n (R / k) v) / (R ^ n * ω) -
          c * ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / (k : ℝ) ^ n| ≤ η / 3 := by
        have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
            |((μ k : ℝ) * ballAllSum n (R / k) v) / (R ^ n * ω) -
              c * ((μ k : ℝ) / (k : ℝ) ^ n)| ≤ η / (3 * K) := by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkK : (k : ℝ) ≤ K := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
          have hball_k := hR₁ (R / k) ((le_div_iff₀ hk_pos).mpr (by nlinarith)) v hv
          rw [hvol_R (R / k) (div_nonneg hR_pos.le hk_pos.le)] at hball_k
          have hmu_bd : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hkn_ge : (1 : ℝ) ≤ (k : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hk1)
          have hid : ((μ k : ℝ) * ballAllSum n (R / k) v) / (R ^ n * ω) -
                c * ((μ k : ℝ) / (k : ℝ) ^ n) =
              ((μ k : ℝ) / (k : ℝ) ^ n) * (ballAllSum n (R / k) v / ((R / k) ^ n * ω) - c) := by
            rw [div_pow]; field_simp [hω_pos.ne', hR_pos.ne', hk_pos.ne']
          rw [hid, abs_mul, abs_div, abs_of_pos (pow_pos hk_pos n)]
          calc (|(μ k : ℝ)| / (k : ℝ) ^ n) * |ballAllSum n (R / k) v / ((R / k) ^ n * ω) - c|
              ≤ (1 / 1) * (η / (3 * K)) := mul_le_mul
                (div_le_div₀ zero_le_one hmu_bd zero_lt_one hkn_ge)
                hball_k.le (abs_nonneg _) (by norm_num)
            _ = η / (3 * K) := by ring
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.Icc 1 K, (((μ k : ℝ) * ballAllSum n (R / k) v) / (R ^ n * ω) -
                c * ((μ k : ℝ) / (k : ℝ) ^ n))|
            ≤ ∑ k ∈ Finset.Icc 1 K, |((μ k : ℝ) * ballAllSum n (R / k) v) / (R ^ n * ω) -
                c * ((μ k : ℝ) / (k : ℝ) ^ n)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 K, η / (3 * K) := Finset.sum_le_sum hterm
          _ = η / 3 := by
              rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
              field_simp [(Nat.cast_pos.mpr hK_pos).ne']
      have htail :
          |(∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, (μ k : ℝ) * ballAllSum n (R / k) v) / (R ^ n * ω)| ≤
            η / 3 := by
        have hterm (k : ℕ) (hk : k ∈ Finset.Icc (K + 1) ⌊R⌋₊) :
            |(μ k : ℝ) * ballAllSum n (R / k) v| / (R ^ n * ω) ≤
              (C_bd / ω) * ((k : ℝ) ^ n)⁻¹ := by
          have hk_pos : (0 : ℝ) < k :=
            Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
          have hball_bd := ballAllSum_le hn (div_nonneg hR_pos.le hk_pos.le) hv
          have hmu_bd : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hnn : 0 ≤ ballAllSum n (R / k) v := by
            rw [ballAllSum_def]; exact Finset.sum_nonneg fun _ _ ↦ ballHalfSumWeight_nonneg _ _ _
          rw [abs_mul, abs_of_nonneg hnn]
          calc |(μ k : ℝ)| * ballAllSum n (R / k) v / (R ^ n * ω)
              ≤ 1 * (C_bd * (R / k) ^ n) / (R ^ n * ω) := by gcongr
            _ = (C_bd / ω) * ((k : ℝ) ^ n)⁻¹ := by
                rw [div_pow]; field_simp [hω_pos.ne', hR_pos.ne', hk_pos.ne']
        have htail_sum : ∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, ((k : ℝ) ^ n)⁻¹ <
            η / (3 * ((C_bd / ω) + 1)) := by
          have hsub_ico : Finset.Icc (K + 1) ⌊R⌋₊ ⊆ Finset.Ico K (⌊R⌋₊ + 1) := fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
          have hle_diff : ∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, ((k : ℝ) ^ n)⁻¹ ≤
              ∑ k ∈ Finset.range (⌊R⌋₊ + 1), ((k : ℝ) ^ n)⁻¹ -
                ∑ k ∈ Finset.range K, ((k : ℝ) ^ n)⁻¹ :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ by positivity).trans_eq
              (Finset.sum_Ico_eq_sub _ (by omega : K ≤ ⌊R⌋₊ + 1))
          have hk2 := hK₂ (⌊R⌋₊ + 1) (by omega) K ((le_max_right K₁ K₂).trans (le_max_left _ _))
          rw [Real.dist_eq] at hk2; linarith [(le_abs_self _).trans_lt hk2]
        have hRnω : 0 < R ^ n * ω := by positivity
        calc |(∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, (μ k : ℝ) * ballAllSum n (R / k) v) / (R ^ n * ω)|
            = |∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, (μ k : ℝ) * ballAllSum n (R / k) v| /
                (R ^ n * ω) := by rw [abs_div, abs_of_pos hRnω]
          _ ≤ (∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, |(μ k : ℝ) * ballAllSum n (R / k) v|) /
                (R ^ n * ω) :=
              div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hRnω.le
          _ = ∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, |(μ k : ℝ) * ballAllSum n (R / k) v| / (R ^ n * ω) :=
              Finset.sum_div _ _ _
          _ ≤ ∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, (C_bd / ω) * ((k : ℝ) ^ n)⁻¹ :=
              Finset.sum_le_sum hterm
          _ = (C_bd / ω) * ∑ k ∈ Finset.Icc (K + 1) ⌊R⌋₊, ((k : ℝ) ^ n)⁻¹ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((C_bd / ω) + 1) * (η / (3 * ((C_bd / ω) + 1))) := mul_le_mul (by linarith)
              htail_sum.le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = η / 3 := by
              have hne : (C_bd / ω) + 1 ≠ 0 := by positivity
              field_simp [hne]; rw [div_self (by positivity)]
      have hzeta_err : |c * ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / (k : ℝ) ^ n - M₀| ≤ η / 3 := by
        rw [show M₀ = c * z_re⁻¹ from rfl, ← mul_sub, abs_mul, abs_of_pos hc_pos]
        exact (mul_le_mul_of_nonneg_left hK_mu.le hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])
      have hu_norm_le : ‖u‖ ≤ M * (R ^ n * ω) := by
        have hdiv_le : ballPrimSum n R v / (R ^ n * ω) ≤ M := by
          rw [hsum_split, add_div]
          linarith [(le_abs_self _).trans hhead, (le_abs_self _).trans htail,
            (le_abs_self _).trans hzeta_err]
        exact hu_prim.trans ((div_le_iff₀ (by positivity : 0 < R ^ n * ω)).mp hdiv_le)
      have hsqrt_le : √(1 + ‖u‖ ^ 2) ≤ √(1 + (M * (R ^ n * ω)) ^ 2) :=
        Real.sqrt_le_sqrt (by gcongr)
      have hvol_ge : (R ^ n * ω) / √(1 + (M * (R ^ n * ω)) ^ 2) ≤
          volume.real (ballEllipsoid u R) := by
        rw [hvol_ell, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
      linarith [hR₂ R hR_R2]

end UniformAsymptotics

/-! ### 2. Mahler compactness and Ball's sphere-packing theorem -/

section MahlerAndDensity

/-- **Lattice-ellipsoid transference**: an admissible ellipsoid `ballEllipsoid u R`
(`n ≥ 1`, `R > 0`) yields a unimodular lattice coset `x : SL(n, ℝ) ⧸ SL(n, ℤ)` whose Euclidean
Minkowski systole `r = cosetMinkowskiSystole x` satisfies
`volume.real (ballEllipsoid u R) ≤ volume.real (closedBall 0 r)`. -/
theorem exists_unimodularLattice_systole_ge_of_admissible_ballEllipsoid {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hadm : ∀ z : Fin n → ℤ, z ≠ 0 → R ^ 2 ≤ ⟪u, intToEuclid z⟫ ^ 2 + ‖intToEuclid z‖ ^ 2) :
    ∃ x : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n,
      volume.real (ballEllipsoid u R) ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
          (Dynamics.cosetMinkowskiSystole x)) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let α : ℝ := √(1 + ‖u‖ ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  let s : ℝ := α ^ (-(1 / (n : ℝ)))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hα_pos _
  have hs_pow : s ^ n = α⁻¹ := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le,
      show -(1 / (n : ℝ)) * (n : ℝ) = -1 by field_simp [hn_pos.ne'], Real.rpow_neg_one]
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := s • ellipsoidTransform u
  have hT_det : T.det = 1 := by
    dsimp only [T]; rw [LinearMap.det_smul, finrank_euclideanSpace_fin, det_ellipsoidTransform,
      hs_pow, inv_mul_cancel₀ hα_pos.ne']
  let eLp : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (eLp.conj T)
  have hM_det : M.det = 1 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearMap.det_conj T eLp).trans hT_det
  let g : SL(n, ℝ) := ⟨M, hM_det⟩
  have hg_apply (z : Fin n → ℤ) :
      WithLp.toLp 2 (g.val.mulVec (fun i ↦ (z i : ℝ))) = T (intToEuclid z) := by
    have hm : g.val.mulVec (fun i ↦ (z i : ℝ)) = (eLp.conj T) (fun i ↦ (z i : ℝ)) := by
      simp [g, M]
    rw [hm, LinearEquiv.conj_apply]; rfl
  obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ :=
    Dynamics.exists_norm_eq_cosetMinkowskiSystole (QuotientGroup.mk g)
  rw [Dynamics.unimodularLatticeOfCoset_mk, Dynamics.mem_unimodularLatticeOfMatrix_iff] at hv_mem
  obtain ⟨z, rfl⟩ := hv_mem
  have hz_ne : z ≠ 0 := fun hz0 ↦ hv_ne (by subst hz0; ext i; simp [Matrix.mulVec])
  have hnorm_ge : s * R ≤ Dynamics.cosetMinkowskiSystole (QuotientGroup.mk g) := by
    rw [← hv_norm, hg_apply z]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    dsimp only [T]
    rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, mul_pow,
      ellipsoidTransform_norm_sq]
    exact mul_le_mul_of_nonneg_left (hadm z hz_ne) (sq_nonneg s)
  refine ⟨QuotientGroup.mk g, ?_⟩
  have hvol_ell : volume.real (ballEllipsoid u R) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (s * R)) := by
    rw [measureReal_def, volume_ballEllipsoid u hR.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hα_pos.le), ← measureReal_def,
      Measure.addHaar_real_closedBall' volume 0 hR.le,
      Measure.addHaar_real_closedBall' volume 0 (mul_nonneg hs_pos.le hR.le),
      finrank_euclideanSpace_fin, mul_pow, hs_pow, mul_assoc]
  exact hvol_ell.trans_le <| measureReal_mono (Metric.closedBall_subset_closedBall hnorm_ge)
    measure_closedBall_lt_top.ne

/-- **Keith Ball's 1992 Sphere-Packing Lower Bound** (`n ≥ 2`): there exists a unimodular
lattice `Λ = g ℤⁿ` (`g ∈ SL(n, ℝ) / SL(n, ℤ)`) and radius `r > 0` such that `Λ` is a
radius-`r` sphere packing in `ℝⁿ` of packing density
`volume.real (closedBall 0 r) ≥ 2 * (n - 1) * 2 ^ (-n) * ζ(n)`. -/
theorem exists_unimodularLattice_spherePacking_ball_density {n : ℕ} (hn : 2 ≤ n) :
    ∃ (x : SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n) (r : ℝ),
      0 < r ∧
      IsSpherePacking r
        (Dynamics.unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin n))) ∧
      2 * ((n : ℝ) - 1) * (2 : ℝ) ^ (-(n : ℝ)) * (riemannZeta n).re ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hn1_re : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  let L : ℝ := 2 * ((n : ℝ) - 1) * (riemannZeta n).re
  have hL_pos : 0 < L :=
    mul_pos (mul_pos (by positivity) (by linarith)) (riemannZeta_re_pos_of_one_lt hn1_re)
  let ω : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  have hvol (r : ℝ) (hr : 0 ≤ r) :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = r ^ n * ω := by
    rw [Measure.addHaar_real_closedBall' volume 0 hr, finrank_euclideanSpace_fin]
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := exists_admissible_ballEllipsoid_volume_ge hn (L / 2) (by positivity)
  obtain ⟨u₁, hadm₁, _⟩ := hR₁ R₁ le_rfl
  obtain ⟨x₁, _⟩ :=
    exists_unimodularLattice_systole_ge_of_admissible_ballEllipsoid hn1 hR₁_pos hadm₁
  let s₁ : ℝ := Dynamics.cosetMinkowskiSystole x₁
  let K : Set (SL(n, ℝ) ⧸ Dynamics.specialLinearIntSubgroup n) :=
    {x | s₁ ≤ Dynamics.cosetMinkowskiSystole x}
  have hK_cpt : IsCompact K :=
    Dynamics.isCompact_setOf_le_cosetMinkowskiSystole (Dynamics.cosetMinkowskiSystole_pos x₁)
  have hK_ne : K.Nonempty := ⟨x₁, show s₁ ≤ Dynamics.cosetMinkowskiSystole x₁ from le_rfl⟩
  obtain ⟨x_star, hx_star_mem, hx_max⟩ :=
    hK_cpt.exists_isMaxOn hK_ne (Dynamics.continuous_cosetMinkowskiSystole n).continuousOn
  have hx_star_glob :
      ∀ x, Dynamics.cosetMinkowskiSystole x ≤ Dynamics.cosetMinkowskiSystole x_star :=
    fun x ↦ (le_total (Dynamics.cosetMinkowskiSystole x) s₁).elim
      (fun hle ↦ hle.trans hx_star_mem) (fun hge ↦ hx_max hge)
  have hsys_vol_ge : L ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Dynamics.cosetMinkowskiSystole x_star)) := by
    by_contra hlt; push Not at hlt
    let ε := L - volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Dynamics.cosetMinkowskiSystole x_star))
    obtain ⟨R₂, hR₂_pos, hR₂⟩ :=
      exists_admissible_ballEllipsoid_volume_ge hn (ε / 2) (half_pos (sub_pos.mpr hlt))
    obtain ⟨u₂, hadm₂, hvol₂⟩ := hR₂ R₂ le_rfl
    obtain ⟨x₂, hx₂_vol⟩ :=
      exists_unimodularLattice_systole_ge_of_admissible_ballEllipsoid hn1 hR₂_pos hadm₂
    have hlt_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (Dynamics.cosetMinkowskiSystole x_star)) < ⊤ := measure_closedBall_lt_top
    have hvol_le := measureReal_mono (Metric.closedBall_subset_closedBall (hx_star_glob x₂))
      hlt_top.ne
    linarith
  let r : ℝ := Dynamics.cosetMinkowskiSystole x_star / 2
  have hr_pos : 0 < r := half_pos (Dynamics.cosetMinkowskiSystole_pos x_star)
  refine ⟨x_star, r, hr_pos, ⟨hr_pos, fun a ha b hb hab ↦ ?_⟩, ?_⟩
  · have hsys_le := Dynamics.minkowskiSystole_le_norm
      ((Dynamics.unimodularLatticeOfCoset x_star).sub_mem ha hb) (sub_ne_zero.mpr hab)
    rw [← Dynamics.cosetMinkowskiSystole_def] at hsys_le
    dsimp only; rw [dist_eq_norm]; dsimp only [r]; linarith
  · rw [hvol _ (Dynamics.cosetMinkowskiSystole_pos x_star).le] at hsys_vol_ge
    rw [hvol r hr_pos.le]
    have hpow2 : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [div_pow, hpow2]
    calc 2 * ((n : ℝ) - 1) * ((2 : ℝ) ^ n)⁻¹ * (riemannZeta n).re
        = ((2 : ℝ) ^ n)⁻¹ * L := by dsimp only [L]; ring
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * (Dynamics.cosetMinkowskiSystole x_star ^ n * ω) :=
          mul_le_mul_of_nonneg_left hsys_vol_ge (by positivity)
      _ = Dynamics.cosetMinkowskiSystole x_star ^ n / 2 ^ n * ω := by ring

/-- Dimension-`2` nontriviality witness: there exists a unimodular lattice in `ℝ²` forming a
radius-`r` sphere packing (`r > 0`) of packing density at least `(1 / 2) * (riemannZeta 2).re`. -/
theorem exists_unimodularLattice_spherePacking_two :
    ∃ (x : SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2) (r : ℝ),
      0 < r ∧
      IsSpherePacking r
        (Dynamics.unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (1 / 2 : ℝ) * (riemannZeta 2).re ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  obtain ⟨x, r, hr, hpack, hvol⟩ :=
    exists_unimodularLattice_spherePacking_ball_density (n := 2) (by omega)
  refine ⟨x, r, hr, hpack, ?_⟩
  rw [show (1 / 2 : ℝ) = 2 * ((2 : ℝ) - 1) * (2 : ℝ) ^ (-(2 : ℝ)) by norm_num]
  exact hvol

end MahlerAndDensity

end EuclideanGeometry
