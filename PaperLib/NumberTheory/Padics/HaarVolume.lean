/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.Pi

import TauCeti.NumberTheory.Padics.Disc

/-!
# Normalized Haar Measure and Ball-Sphere Volumes on $p$-adic Vector Spaces

For a prime $p$ and $n \in \mathbb{N}$ ($n \ge 1$), this module establishes exact Haar-measure
formulas and radial sphere decompositions on $\mathbb{Q}_p^n$ (`Fin n → ℚ_[p]`):

1. **Canonical normalized Haar measure**: the additive Haar measure on $\mathbb{Q}_p^n$ normalized
   so that the closed unit ball $B_0 = \{x : \|x\| \le 1\}$ has measure $1$.
2. **Discrete norm spectrum and ultrametric shell decomposition**: every nonzero vector
   $x \in \mathbb{Q}_p^n$ satisfies $\|x\| = p^k$ for a unique $k \in \mathbb{Z}$,
   $B_k(a) = B^\circ_{k+1}(a)$, and $S_k(a) = B_k(a) \setminus B_{k-1}(a)$.
3. **Exact ball and sphere volumes and radial `lintegral` decomposition**: for every additive Haar
   measure $\mu$ on $\mathbb{Q}_p^n$ with $\mu(B_0) = 1$, every center $a \in \mathbb{Q}_p^n$, and
   every $k \in \mathbb{Z}$, $\mu(B_k(a)) = p^{nk}$ and $\mu(S_k(a)) = p^{nk}(1 - p^{-n})$. For
   $n \ge 1$ and any additive Haar measure $\mu$, $\mu(\{0\}) = 0$ and $\int^- g\,d\mu$ decomposes
   as a sum over the spheres $S_k(0)$.

## Main definitions

* `Padic.padicUnitBallPositiveCompacts`: compact-with-nonempty-interior unit ball
  $B_0 \subset \mathbb{Q}_p^n$.
* `Padic.padicHaarMeasure`: canonical additive Haar measure on $\mathbb{Q}_p^n$ normalized so that
  $B_0$ has measure $1$.

## Main results

* `Padic.coe_padicUnitBallPositiveCompacts`, `Padic.padicHaarMeasure_closedBall_zero_one`:
  carrier and unit-ball normalization of `Padic.padicHaarMeasure`.
* `Padic.existsUnique_zpow_eq_norm_of_ne_zero`: unique $k \in \mathbb{Z}$ with $\|x\| = p^k$ for
  $x \ne 0$.
* `Padic.closedBall_zpow_eq_ball_zpow_add_one`, `Padic.sphere_zpow_eq_closedBall_diff`:
  ultrametric shell identities for $p$-adic balls and spheres.
* `Padic.addHaar_closedBall_zpow`, `Padic.padicHaarMeasure_closedBall_zpow`: exact Haar measure
  $p^{nk}$ of $B_k(a)$.
* `Padic.addHaar_sphere_zpow`, `Padic.padicHaarMeasure_sphere_zpow`: exact Haar measure
  $p^{nk}(1 - p^{-n})$ of $S_k(a)$.
* `Padic.addHaar_singleton_zero`, `Padic.lintegral_eq_tsum_sphere_zpow`: nullity of $\{0\}$ and
  countable sphere decomposition of Lebesgue integrals on $\mathbb{Q}_p^n$.

## Implementation notes

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The ball-volume formula is derived from a single congruence tiling of $B_{r + m}(0)$
into $p^{nm}$ pairwise disjoint translates of $B_r(0)$ via `PadicInt.discHomeomorph`, specialized at
$r = 0$ and $r = -m$.

## References

* J.-i. Igusa, *An Introduction to the Theory of Local Zeta Functions*, AMS/IP Studies in Advanced
  Mathematics, Vol. 14, American Mathematical Society, 2000, `doi:10.1090/amsip/014`.
* V. S. Vladimirov, I. V. Volovich, and E. I. Zelenov, *$p$-Adic Analysis and Mathematical
  Physics*, World Scientific, 1994, `doi:10.1142/1581`.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Graduate Texts in
  Mathematics, Vol. 58, Springer, 1984, `doi:10.1007/978-1-4612-1112-9`.
* Amjad Hussain, Naqash Sarfraz, Ferit Gürbüz, *Sharp Weak Bounds for p-adic Hardy operators on
  p-adic Linear Spaces*, arXiv:2002.08045 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace Padic

section NormalizedMeasure

variable (p n : ℕ) [hp : Fact (Nat.Prime p)]

/-- The closed unit ball $B_0 = \{x \in \mathbb{Q}_p^n : \|x\| \le 1\}$ packaged as a compact set
with nonempty interior (`TopologicalSpace.PositiveCompacts`). -/
noncomputable def padicUnitBallPositiveCompacts : PositiveCompacts (Fin n → ℚ_[p]) where
  carrier := closedBall (0 : Fin n → ℚ_[p]) 1
  isCompact' := isCompact_closedBall 0 1
  interior_nonempty' :=
    ⟨0, interior_mono ball_subset_closedBall (by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self zero_lt_one)⟩

/-- The underlying set of `padicUnitBallPositiveCompacts p n` is the closed unit ball $B_0$. -/
@[simp]
theorem coe_padicUnitBallPositiveCompacts :
    (padicUnitBallPositiveCompacts p n : Set (Fin n → ℚ_[p])) =
      closedBall (0 : Fin n → ℚ_[p]) 1 := by
  ext; rfl

/-- The canonical additive Haar measure on $\mathbb{Q}_p^n$ (`Fin n → ℚ_[p]`) normalized so that
the closed unit ball $B_0$ has measure $1$. -/
noncomputable def padicHaarMeasure [MeasurableSpace (Fin n → ℚ_[p])]
    [BorelSpace (Fin n → ℚ_[p])] : Measure (Fin n → ℚ_[p]) :=
  Measure.addHaarMeasure (padicUnitBallPositiveCompacts p n)

/-- The canonical $p$-adic Haar measure assigns measure $1$ to the closed unit ball $B_0$. -/
@[simp]
theorem padicHaarMeasure_closedBall_zero_one [MeasurableSpace (Fin n → ℚ_[p])]
    [BorelSpace (Fin n → ℚ_[p])] :
    padicHaarMeasure p n (closedBall (0 : Fin n → ℚ_[p]) 1) = 1 := by
  simpa [padicHaarMeasure] using
    Measure.addHaarMeasure_self (G := Fin n → ℚ_[p]) (K₀ := padicUnitBallPositiveCompacts p n)

end NormalizedMeasure

/-- `padicHaarMeasure p n` is an additive Haar measure on $\mathbb{Q}_p^n$. -/
instance {p n : ℕ} [Fact (Nat.Prime p)] [MeasurableSpace (Fin n → ℚ_[p])]
    [BorelSpace (Fin n → ℚ_[p])] : (padicHaarMeasure p n).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure (padicUnitBallPositiveCompacts p n)

section UltrametricShells

variable {p n : ℕ} [hp : Fact (Nat.Prime p)]

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans prime_one_lt_real

private lemma prime_ne_zero_real : (p : ℝ) ≠ 0 :=
  (prime_pos_real (p := p)).ne'

private lemma prime_ne_zero_padic : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

/-- Every nonzero vector $x \in \mathbb{Q}_p^n$ has sup-norm $\|x\| = p^k$ for a unique
integer $k \in \mathbb{Z}$. -/
theorem existsUnique_zpow_eq_norm_of_ne_zero {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    ∃! k : ℤ, ‖x‖ = (p : ℝ) ^ k := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_nn : ‖x‖₊ = Finset.univ.sup fun j ↦ ‖x j‖₊ := Pi.nnNorm_def x
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin n)))
    ⟨i, Finset.mem_univ i⟩ (fun j ↦ ‖x j‖₊)
  have hnorm_eq : ‖x‖ = ‖x i₀‖ := congrArg NNReal.toReal (hnorm_nn.trans hi₀)
  have hxi₀ : x i₀ ≠ 0 := by
    intro h0
    rw [hnorm_eq, h0, norm_zero] at hnorm_pos
    exact lt_irrefl 0 hnorm_pos
  refine ⟨-(x i₀).valuation, ?_, ?_⟩
  · rw [hnorm_eq, Padic.norm_eq_zpow_neg_valuation hxi₀]
  · intro k hk
    rw [hnorm_eq, Padic.norm_eq_zpow_neg_valuation hxi₀] at hk
    exact (zpow_right_strictMono₀ (prime_one_lt_real (p := p))).injective hk.symm

/-- In $\mathbb{Q}_p^n$, the closed ball $B_k(a)$ of radius $p^k$ coincides with the open ball
$B^\circ_{k+1}(a)$ of radius $p^{k+1}$. -/
theorem closedBall_zpow_eq_ball_zpow_add_one (a : Fin n → ℚ_[p]) (k : ℤ) :
    closedBall a ((p : ℝ) ^ k) = ball a ((p : ℝ) ^ (k + 1)) := by
  ext x
  simp only [mem_closedBall, mem_ball, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (zpow_nonneg (prime_pos_real (p := p)).le k),
    pi_norm_lt_iff (zpow_pos (prime_pos_real (p := p)) (k + 1))]
  simp_rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one]

/-- In $\mathbb{Q}_p^n$, the sphere $S_k(a)$ of radius $p^k$ is the set difference
$B_k(a) \setminus B_{k-1}(a)$. -/
theorem sphere_zpow_eq_closedBall_diff (a : Fin n → ℚ_[p]) (k : ℤ) :
    sphere a ((p : ℝ) ^ k) =
      closedBall a ((p : ℝ) ^ k) \ closedBall a ((p : ℝ) ^ (k - 1)) := by
  have hball : closedBall a ((p : ℝ) ^ (k - 1)) = ball a ((p : ℝ) ^ k) := by
    simpa [sub_add_cancel] using closedBall_zpow_eq_ball_zpow_add_one (p := p) a (k - 1)
  rw [hball]
  ext x
  simp only [mem_sphere, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt]
  constructor
  · intro h; exact ⟨le_of_eq h, ge_of_eq h⟩
  · rintro ⟨hle, hge⟩; exact le_antisymm hle hge

private lemma closedBall_zpow_pred_subset (a : Fin n → ℚ_[p]) (k : ℤ) :
    closedBall a ((p : ℝ) ^ (k - 1)) ⊆ closedBall a ((p : ℝ) ^ k) :=
  closedBall_subset_closedBall
    ((zpow_le_zpow_iff_right₀ (prime_one_lt_real (p := p))).mpr (by omega))

end UltrametricShells

section BallSphereVolume

variable {p n : ℕ} [hp : Fact (Nat.Prime p)]

private noncomputable def tileCenter (r : ℤ) (m : ℕ) (c : Fin n → ZMod (p ^ m)) :
    Fin n → ℚ_[p] :=
  fun i ↦ (p : ℚ_[p]) ^ (-(r + (m : ℤ))) * ((c i).val : ℚ_[p])

private lemma norm_zpow_mul_le_one {z : ℚ_[p]} {k : ℤ} (hz : ‖z‖ ≤ (p : ℝ) ^ k) :
    ‖(p : ℚ_[p]) ^ k * z‖ ≤ 1 := by
  rw [norm_mul, Padic.norm_p_zpow]
  calc (p : ℝ) ^ (-k) * ‖z‖
      ≤ (p : ℝ) ^ (-k) * (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hz (zpow_nonneg (prime_pos_real (p := p)).le _)
    _ = 1 := by rw [← zpow_add₀ (prime_ne_zero_real (p := p)), neg_add_cancel, zpow_zero]

private lemma norm_zpow_neg_mul_le {z : ℚ_[p]} {k : ℤ} (hz : ‖z‖ ≤ 1) :
    ‖(p : ℚ_[p]) ^ (-k) * z‖ ≤ (p : ℝ) ^ k := by
  rw [norm_mul, Padic.norm_p_zpow, neg_neg]
  calc (p : ℝ) ^ k * ‖z‖
      ≤ (p : ℝ) ^ k * 1 :=
        mul_le_mul_of_nonneg_left hz (zpow_nonneg (prime_pos_real (p := p)).le _)
    _ = (p : ℝ) ^ k := mul_one _

private lemma closedBall_zpow_add_eq_iUnion (r : ℤ) (m : ℕ) :
    closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (r + (m : ℤ))) =
      ⋃ c : Fin n → ZMod (p ^ m),
        (fun x ↦ tileCenter r m c + x) ''
          closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r) := by
  ext x
  simp only [mem_closedBall, dist_zero_right, mem_iUnion, mem_image]
  rw [pi_norm_le_iff_of_nonneg (zpow_nonneg (prime_pos_real (p := p)).le _)]
  simp_rw [pi_norm_le_iff_of_nonneg (zpow_nonneg (prime_pos_real (p := p)).le _)]
  constructor
  · intro hx
    let z : Fin n → ℤ_[p] :=
      fun i ↦ Padic.lift ((p : ℚ_[p]) ^ (r + (m : ℤ)) * x i) (norm_zpow_mul_le_one (hx i))
    let c : Fin n → ZMod (p ^ m) := fun i ↦ PadicInt.toZModPow m (z i)
    let w : Fin n → ℤ_[p] := fun i ↦ ((PadicInt.discHomeomorph p m).symm (z i)).2
    refine ⟨c, fun i ↦ (p : ℚ_[p]) ^ (-r) * (w i : ℚ_[p]),
      fun i ↦ norm_zpow_neg_mul_le (w i).norm_le_one, ?_⟩
    ext i
    have hdecomp := PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm m (z i)
    have hcoe :=
      congrArg (fun u : ℤ_[p] ↦ (p : ℚ_[p]) ^ (-(r + (m : ℤ))) * (u : ℚ_[p])) hdecomp
    have hrhs : (p : ℚ_[p]) ^ (-(r + (m : ℤ))) * (z i : ℚ_[p]) = x i := by
      dsimp only [z, Padic.lift]
      rw [← mul_assoc, ← zpow_add₀ (prime_ne_zero_padic (p := p)),
        neg_add_cancel, zpow_zero, one_mul]
    rw [hrhs] at hcoe
    simp only [PadicInt.coe_add, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow,
      mul_add] at hcoe
    have hpow : (p : ℚ_[p]) ^ (-(r + (m : ℤ))) * (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ (-r) := by
      rw [← zpow_natCast, ← zpow_add₀ (prime_ne_zero_padic (p := p))]
      congr 1; omega
    rw [← mul_assoc, hpow] at hcoe
    exact hcoe
  · rintro ⟨c, u, hu, rfl⟩ i
    simp only [Pi.add_apply, tileCenter]
    have hci : ‖((c i).val : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) ((c i).val : ℤ)
    have hc : ‖(p : ℚ_[p]) ^ (-(r + (m : ℤ))) * ((c i).val : ℚ_[p])‖ ≤ (p : ℝ) ^ (r + (m : ℤ)) :=
      norm_zpow_neg_mul_le hci
    have hu' : ‖u i‖ ≤ (p : ℝ) ^ (r + (m : ℤ)) :=
      (hu i).trans ((zpow_le_zpow_iff_right₀ (prime_one_lt_real (p := p))).mpr (by omega))
    exact (Padic.nonarchimedean _ _).trans (max_le hc hu')

private lemma pairwiseDisjoint_tile_translates (r : ℤ) (m : ℕ) :
    (univ : Set (Fin n → ZMod (p ^ m))).PairwiseDisjoint
      (fun c ↦ (fun x ↦ tileCenter r m c + x) ''
        closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) := by
  intro c₁ _ c₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
  apply hne
  ext i
  simp only [mem_closedBall, dist_zero_right] at hu₁ hu₂
  rw [pi_norm_le_iff_of_nonneg (zpow_nonneg (prime_pos_real (p := p)).le _)] at hu₁ hu₂
  let w₁ : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ r * u₁ i) (norm_zpow_mul_le_one (hu₁ i))
  let w₂ : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ r * u₂ i) (norm_zpow_mul_le_one (hu₂ i))
  have hmul_u (u : ℚ_[p]) (hu : ‖u‖ ≤ (p : ℝ) ^ r) :
      (p : ℚ_[p]) ^ (r + (m : ℤ)) * u =
        (p : ℚ_[p]) ^ m * (Padic.lift ((p : ℚ_[p]) ^ r * u) (norm_zpow_mul_le_one hu) : ℚ_[p]) := by
    dsimp only [Padic.lift]
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (prime_ne_zero_padic (p := p)), add_comm]
  have heqi : ((c₁ i).val : ℤ_[p]) + (p : ℤ_[p]) ^ m * w₁ =
      ((c₂ i).val : ℤ_[p]) + (p : ℤ_[p]) ^ m * w₂ := by
    apply PadicInt.ext
    have hxi := congrArg ((p : ℚ_[p]) ^ (r + (m : ℤ)) * ·) (congrFun heq i).symm
    simp only [Pi.add_apply, tileCenter, mul_add] at hxi
    rw [← mul_assoc, ← zpow_add₀ (prime_ne_zero_padic (p := p)), add_neg_cancel, zpow_zero,
      one_mul, ← mul_assoc, ← zpow_add₀ (prime_ne_zero_padic (p := p)), add_neg_cancel, zpow_zero,
      one_mul, hmul_u (u₁ i) (hu₁ i), hmul_u (u₂ i) (hu₂ i)] at hxi
    simpa only [PadicInt.coe_add, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow]
      using hxi
  have hmod := congrArg (PadicInt.toZModPow (p := p) m) heqi
  simpa only [PadicInt.toZModPow_natCast_val_add_mul] using hmod

section WithMeasurableSpace

variable [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])]

private lemma addHaar_closedBall_zpow_add (μ : Measure (Fin n → ℚ_[p]))
    [μ.IsAddHaarMeasure] (r : ℤ) (m : ℕ) :
    μ (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (r + (m : ℤ)))) =
      ((p ^ (n * m) : ℕ) : ℝ≥0∞) * μ (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) := by
  have hcover := closedBall_zpow_add_eq_iUnion (p := p) (n := n) r m
  have hdisj := pairwiseDisjoint_tile_translates (p := p) (n := n) r m
  have hmeas : ∀ c : Fin n → ZMod (p ^ m),
      MeasurableSet ((fun x ↦ tileCenter r m c + x) ''
        closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) := fun c ↦ by
    rw [image_add_left]
    exact measurableSet_closedBall.preimage (measurable_const_add _)
  have hvol : ∀ c : Fin n → ZMod (p ^ m),
      μ ((fun x ↦ tileCenter r m c + x) ''
        closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) =
      μ (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) := fun c ↦ by
    rw [image_add_left, measure_preimage_add]
  calc μ (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (r + (m : ℤ))))
      = μ (⋃ c ∈ (Finset.univ : Finset (Fin n → ZMod (p ^ m))),
          (fun x ↦ tileCenter r m c + x) ''
            closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) := by
        rw [hcover]; simp only [Finset.mem_univ, iUnion_true]
    _ = ∑ c ∈ (Finset.univ : Finset (Fin n → ZMod (p ^ m))),
          μ ((fun x ↦ tileCenter r m c + x) ''
            closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) :=
        measure_biUnion_finset (fun c _ c' _ hcc ↦ hdisj (mem_univ c) (mem_univ c') hcc)
          (fun c _ ↦ hmeas c)
    _ = ∑ _c ∈ (Finset.univ : Finset (Fin n → ZMod (p ^ m))),
          μ (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) := by
        simp_rw [hvol]
    _ = ((p ^ (n * m) : ℕ) : ℝ≥0∞) * μ (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ r)) := by
        have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
        simp [ZMod.card, ← pow_mul, mul_comm]

/-- For any additive Haar measure $\mu$ on $\mathbb{Q}_p^n$ with $\mu(B_0) = 1$, every closed ball
$B_k(a) = \{x \in \mathbb{Q}_p^n : \|x - a\| \le p^k\}$ ($k \in \mathbb{Z}$) has measure $p^{nk}$.
-/
theorem addHaar_closedBall_zpow (μ : Measure (Fin n → ℚ_[p])) [μ.IsAddHaarMeasure]
    (hμ0 : μ (closedBall (0 : Fin n → ℚ_[p]) 1) = 1) (a : Fin n → ℚ_[p]) (k : ℤ) :
    μ (closedBall a ((p : ℝ) ^ k)) = ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * k)) := by
  have hshift : closedBall a ((p : ℝ) ^ k) =
      (fun x ↦ (-a) + x) ⁻¹' closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k) := by
    ext x; simp [dist_eq_norm, sub_eq_neg_add]
  rw [hshift, measure_preimage_add]
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · have hscale := addHaar_closedBall_zpow_add (p := p) (n := n) μ 0 m
    rw [zero_add, zpow_zero, hμ0, mul_one] at hscale
    rw [hscale]
    have hcast : ((p ^ (n * m) : ℕ) : ℝ) = (p : ℝ) ^ ((n : ℤ) * (m : ℤ)) := by norm_cast
    rw [← hcast, ENNReal.ofReal_natCast]
  · have hscale := addHaar_closedBall_zpow_add (p := p) (n := n) μ (-(m : ℤ)) m
    rw [neg_add_cancel, zpow_zero, hμ0] at hscale
    have heq : μ (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ)))) =
        ((p ^ (n * m) : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← hscale])
    rw [heq, mul_neg, zpow_neg,
      ENNReal.ofReal_inv_of_pos (zpow_pos (prime_pos_real (p := p)) _)]
    congr 1
    norm_cast

/-- Under the canonical normalized $p$-adic Haar measure, $\mu(B_k(a)) = p^{nk}$. -/
@[simp]
theorem padicHaarMeasure_closedBall_zpow (a : Fin n → ℚ_[p]) (k : ℤ) :
    padicHaarMeasure p n (closedBall a ((p : ℝ) ^ k)) =
      ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * k)) :=
  addHaar_closedBall_zpow (padicHaarMeasure p n)
    (padicHaarMeasure_closedBall_zero_one p n) a k

/-- For any additive Haar measure $\mu$ on $\mathbb{Q}_p^n$ with $\mu(B_0) = 1$, every sphere
$S_k(a) = \{x \in \mathbb{Q}_p^n : \|x - a\| = p^k\}$ ($k \in \mathbb{Z}$) has measure
$p^{nk}(1 - p^{-n})$. -/
theorem addHaar_sphere_zpow (μ : Measure (Fin n → ℚ_[p])) [μ.IsAddHaarMeasure]
    (hμ0 : μ (closedBall (0 : Fin n → ℚ_[p]) 1) = 1) (a : Fin n → ℚ_[p]) (k : ℤ) :
    μ (sphere a ((p : ℝ) ^ k)) =
      ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * k) * (1 - (p : ℝ) ^ (-(n : ℤ)))) := by
  have hfin : μ (closedBall a ((p : ℝ) ^ (k - 1))) ≠ ∞ := by
    rw [addHaar_closedBall_zpow μ hμ0 a (k - 1)]
    exact ENNReal.ofReal_ne_top
  rw [sphere_zpow_eq_closedBall_diff,
    measure_sdiff (closedBall_zpow_pred_subset (p := p) a k)
      measurableSet_closedBall.nullMeasurableSet hfin,
    addHaar_closedBall_zpow μ hμ0 a k, addHaar_closedBall_zpow μ hμ0 a (k - 1),
    ← ENNReal.ofReal_sub _ (zpow_nonneg (prime_pos_real (p := p)).le _)]
  congr 1
  have hsplit : (n : ℤ) * (k - 1) = (n : ℤ) * k + -(n : ℤ) := by ring
  rw [hsplit, zpow_add₀ (prime_ne_zero_real (p := p))]
  ring

/-- Under the canonical normalized $p$-adic Haar measure, $\mu(S_k(a)) = p^{nk}(1 - p^{-n})$. -/
@[simp]
theorem padicHaarMeasure_sphere_zpow (a : Fin n → ℚ_[p]) (k : ℤ) :
    padicHaarMeasure p n (sphere a ((p : ℝ) ^ k)) =
      ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * k) * (1 - (p : ℝ) ^ (-(n : ℤ)))) :=
  addHaar_sphere_zpow (padicHaarMeasure p n)
    (padicHaarMeasure_closedBall_zero_one p n) a k

/-- For $n \ge 1$, the singleton $\{0\} \subset \mathbb{Q}_p^n$ has zero Haar measure. -/
theorem addHaar_singleton_zero [NeZero n] (μ : Measure (Fin n → ℚ_[p])) [μ.IsAddHaarMeasure] :
    μ ({0} : Set (Fin n → ℚ_[p])) = 0 := by
  have hpos : 0 < μ (closedBall (0 : Fin n → ℚ_[p]) 1) :=
    (isOpen_ball.measure_pos μ ⟨0, mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono ball_subset_closedBall)
  have htop : μ (closedBall (0 : Fin n → ℚ_[p]) 1) ≠ ∞ :=
    (isCompact_closedBall 0 1).measure_ne_top
  let μ₀ : Measure (Fin n → ℚ_[p]) := (μ (closedBall (0 : Fin n → ℚ_[p]) 1))⁻¹ • μ
  have : μ₀.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul μ
    (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hpos.ne')
  have hμ₀1 : μ₀ (closedBall (0 : Fin n → ℚ_[p]) 1) = 1 := by
    simp only [μ₀, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' htop
  suffices h0 : μ₀ ({0} : Set (Fin n → ℚ_[p])) = 0 by
    simpa only [μ₀, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero, htop, false_or]
      using h0
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_nnreal_lt fun ε hε hlt ↦ ?_
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p (ε := (ε : ℝ)) (NNReal.coe_pos.mpr hε)
  have hsub : ({0} : Set (Fin n → ℚ_[p])) ⊆ closedBall 0 ((p : ℝ) ^ (-(m : ℤ))) :=
    singleton_subset_iff.mpr (mem_closedBall_self (zpow_nonneg (prime_pos_real (p := p)).le _))
  have hle : μ₀ ({0} : Set (Fin n → ℚ_[p])) < (ε : ℝ≥0∞) := by
    calc μ₀ ({0} : Set (Fin n → ℚ_[p]))
        ≤ μ₀ (closedBall 0 ((p : ℝ) ^ (-(m : ℤ)))) := measure_mono hsub
      _ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * -(m : ℤ))) :=
          addHaar_closedBall_zpow μ₀ hμ₀1 0 (-(m : ℤ))
      _ ≤ ENNReal.ofReal ((p : ℝ) ^ (-(m : ℤ))) := by
          apply ENNReal.ofReal_le_ofReal
          exact (zpow_le_zpow_iff_right₀ (prime_one_lt_real (p := p))).mpr (by
            have hn : (1 : ℤ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
            nlinarith)
      _ < (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hε)).mpr hm
  exact absurd (hlt.trans hle) (lt_irrefl _)

/-- Countable sphere decomposition of Lebesgue integrals over $\mathbb{Q}_p^n$ ($n \ge 1$):
since $\mathbb{Q}_p^n \setminus \{0\} = \bigsqcup_{k \in \mathbb{Z}} S_k(0)$ and $\mu(\{0\}) = 0$,
for any additive Haar measure $\mu$ and any function $g : \mathbb{Q}_p^n \to [0, \infty]$,
the Lebesgue integral of $g$ equals the sum of its integrals over all spheres $S_k(0)$. -/
theorem lintegral_eq_tsum_sphere_zpow [NeZero n] (μ : Measure (Fin n → ℚ_[p]))
    [μ.IsAddHaarMeasure] (g : (Fin n → ℚ_[p]) → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ = ∑' k : ℤ, ∫⁻ x in sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k), g x ∂μ := by
  have huniv : (univ : Set (Fin n → ℚ_[p])) =
      ({0} : Set (Fin n → ℚ_[p])) ∪ ⋃ k : ℤ, sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k) := by
    ext x
    simp only [mem_univ, mem_union, mem_singleton_iff, mem_iUnion, mem_sphere, dist_zero_right,
      true_iff]
    by_cases hx : x = 0
    · exact Or.inl hx
    · obtain ⟨k, hk, _⟩ := existsUnique_zpow_eq_norm_of_ne_zero (p := p) hx
      exact Or.inr ⟨k, hk⟩
  have hdisj : Pairwise fun i j : ℤ ↦
      Disjoint (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ i))
        (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x hxi hxj
    simp only [mem_sphere, dist_zero_right] at hxi hxj
    exact hij ((zpow_right_strictMono₀ (prime_one_lt_real (p := p))).injective (hxi.symm.trans hxj))
  calc ∫⁻ x, g x ∂μ
      = ∫⁻ x in (univ : Set (Fin n → ℚ_[p])), g x ∂μ := (setLIntegral_univ g).symm
    _ = ∫⁻ x in ({0} ∪ ⋃ k : ℤ, sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k)), g x ∂μ := by
        rw [← huniv]
    _ = ∫⁻ x in ⋃ k : ℤ, sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k), g x ∂μ := by
        have hnull : ({0} : Set (Fin n → ℚ_[p])) =ᵐ[μ] (∅ : Set (Fin n → ℚ_[p])) :=
          ae_eq_empty.mpr (addHaar_singleton_zero (p := p) μ)
        rw [setLIntegral_congr (hnull.union Filter.EventuallyEqSet.rfl), empty_union]
    _ = ∑' k : ℤ, ∫⁻ x in sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k), g x ∂μ :=
        lintegral_iUnion (fun _ ↦ isClosed_sphere.measurableSet) hdisj g

end WithMeasurableSpace

end BallSphereVolume

end Padic
