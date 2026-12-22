module

public import PaperLib.MeasureTheory.OptimalTransport.FiniteProbMonad
public import PaperLib.Topology.BMetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Data.Matrix.Mul

import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Kantorovich Duality, Functoriality, $\ell^1$-Tensorization, and Total Variation Bounds

Building on `OptimalTransport.FiniteProbMeasure` and its $1$-Wasserstein `MetricSpace` instance from
`PaperLib.MeasureTheory.OptimalTransport.ArensEells` together with the monadic and coupling
calculus of `PaperLib.MeasureTheory.OptimalTransport.FiniteProbMonad` and the discrete metric
`BMetric.DiscreteMetric` from `PaperLib.Topology.BMetricSpace.Lipschitz`, this module develops:

1. **$\ell^1$-product Lipschitz calculus and Farkas' lemma**: Lipschitz bounds and isometric
   equivalences for `WithLp 1` and `PiLp 1`, plus equality and inequality forms of Farkas' lemma
   (`OptimalTransport.farkas_eq`, `OptimalTransport.farkas_le`).
2. **Strong Kantorovich and Kantorovich--Rubinstein duality with attainment**: primal coupling
   infimum characterization `dist_eq_sInf_couplings`, weak duality bounds, attainment of optimal
   couplings `exists_optimal_coupling`, nonnegative $1$-Lipschitz potentials
   `exists_optimal_short_factor`, and dual potential pairs `exists_optimal_obs`, together with
   supremum duality formulas (`dist_eq_sSup_obs`, `dist_eq_sSup_short_factor`,
   `dist_eq_sSup_lipschitz`).
3. **Lipschitz and isometric functoriality across the probability monad**: Lipschitz and isometric
   stability of `map`, `integral`, `flatten`, `bind`, `kleisliComp`, `convexComb`,
   `finsetConvexComb`, and the uniform coordinate-permutation channel `permChannel`, plus Dirac
   point-to-measure distances (`dist_dirac_left`, `dist_dirac_right`).
4. **$\ell^1$-product tensorization and i.i.d. scaling**: isometric product distribution map
   `isometry_prodWithLp`, additive tensorization `dist_prodWithLp`, and linear $K$-fold i.i.d.
   scaling `dist_piFinLp` (`lipschitzWith_piFinLp`).
5. **Maximal coupling, discrete metric identity, and diameter bounds**: explicit maximal coupling
   `tvdOptimalCoupling`, exact identification of `tvDist` with $W_1$ on `BMetric.DiscreteMetric X`
   (`tvDist_eq_dist_discreteMetric`), diameter-weighted total variation bounds
   (`dist_le_supportMaxDist_mul_tvDist`), and concrete witnesses on $\mathbb{R}$ and $\mathbb{N}$.

## Main declarations

- `OptimalTransport.lipschitzWith_fst_withLp`, `OptimalTransport.lipschitzWith_snd_withLp`,
  `OptimalTransport.lipschitzWith_prod_mk_withLp`,
  `OptimalTransport.lipschitzWith_prodMap_withLp`, `OptimalTransport.lipschitzWith_add_withLp`,
  `OptimalTransport.zipPiLpEquiv`, `OptimalTransport.appendPiLpEquiv`.
- `OptimalTransport.farkas_eq`, `OptimalTransport.farkas_le`.
- `OptimalTransport.FiniteProbMeasure.dist_eq_sInf_couplings`,
  `OptimalTransport.FiniteProbMeasure.exists_optimal_coupling`,
  `OptimalTransport.FiniteProbMeasure.exists_optimal_short_factor`,
  `OptimalTransport.FiniteProbMeasure.exists_optimal_obs`,
  `OptimalTransport.FiniteProbMeasure.dist_eq_sSup_obs`,
  `OptimalTransport.FiniteProbMeasure.dist_eq_sSup_short_factor`,
  `OptimalTransport.FiniteProbMeasure.dist_eq_sSup_lipschitz`.
- `OptimalTransport.FiniteProbMeasure.lipschitzWith_map`,
  `OptimalTransport.FiniteProbMeasure.isometry_map`,
  `OptimalTransport.FiniteProbMeasure.lipschitzWith_flatten`,
  `OptimalTransport.FiniteProbMeasure.lipschitzWith_bind`,
  `OptimalTransport.FiniteProbMeasure.lipschitzWith_kleisliComp`,
  `OptimalTransport.FiniteProbMeasure.finsetConvexComb`,
  `OptimalTransport.FiniteProbMeasure.permChannel`,
  `OptimalTransport.FiniteProbMeasure.prodWithLp`,
  `OptimalTransport.FiniteProbMeasure.isometry_prodWithLp`,
  `OptimalTransport.FiniteProbMeasure.piFinLp`,
  `OptimalTransport.FiniteProbMeasure.dist_piFinLp`.
- `OptimalTransport.FiniteProbMeasure.tvdOptimalCoupling`,
  `OptimalTransport.FiniteProbMeasure.tvDist_eq_dist_discreteMetric`,
  `OptimalTransport.FiniteProbMeasure.supportMaxDist`,
  `OptimalTransport.FiniteProbMeasure.dist_le_supportMaxDist_mul_tvDist`.

## References

* Bart Jacobs, *Drawing with Distance*, arXiv:2405.18182 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Matrix

namespace OptimalTransport

/-! ### 1. $\ell^1$-Product Geometry and Farkas' Lemma -/

section L1Product

private lemma withLp_one_dist_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p q : WithLp 1 (X × Y)) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := by
  rw [WithLp.prod_dist_eq_add (by simp)]; simp

private lemma piLp_one_dist_eq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (x y : PiLp 1 X) :
    dist x y = ∑ i, dist (x i) (y i) := by
  rw [PiLp.dist_eq_sum (by simp)]; simp

/-- The first coordinate projection on `WithLp 1 (X × Y)` is `1`-Lipschitz. -/
theorem lipschitzWith_fst_withLp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    LipschitzWith 1 (WithLp.fst : WithLp 1 (X × Y) → X) :=
  LipschitzWith.mk_one fun x y ↦ WithLp.dist_fst_le x y

/-- The second coordinate projection on `WithLp 1 (X × Y)` is `1`-Lipschitz. -/
theorem lipschitzWith_snd_withLp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    LipschitzWith 1 (WithLp.snd : WithLp 1 (X × Y) → Y) :=
  LipschitzWith.mk_one fun x y ↦ WithLp.dist_snd_le x y

/-- Pairing an `M₁`-Lipschitz map and an `M₂`-Lipschitz map into `WithLp 1 (X × Y)` is
`(M₁ + M₂)`-Lipschitz. -/
theorem lipschitzWith_prod_mk_withLp {Z X Y : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {M₁ M₂ : ℝ≥0} {f₁ : Z → X} {f₂ : Z → Y}
    (hf₁ : LipschitzWith M₁ f₁) (hf₂ : LipschitzWith M₂ f₂) :
    LipschitzWith (M₁ + M₂) (fun z ↦ WithLp.toLp 1 (f₁ z, f₂ z)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  simp only [withLp_one_dist_eq, WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 := hf₁.dist_le_mul z₁ z₂
  have h2 := hf₂.dist_le_mul z₁ z₂
  push_cast
  linarith

/-- The product map `(x₁, x₂) ↦ (f₁ x₁, f₂ x₂)` on `WithLp 1` is `max M₁ M₂`-Lipschitz whenever
`f₁` is `M₁`-Lipschitz and `f₂` is `M₂`-Lipschitz. -/
theorem lipschitzWith_prodMap_withLp {X₁ X₂ Y₁ Y₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]
    {M₁ M₂ : ℝ≥0} {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (hf₁ : LipschitzWith M₁ f₁) (hf₂ : LipschitzWith M₂ f₂) :
    LipschitzWith (max M₁ M₂)
      (fun p : WithLp 1 (X₁ × X₂) ↦ WithLp.toLp 1 (f₁ p.fst, f₂ p.snd)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simp only [withLp_one_dist_eq, WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : dist (f₁ p.fst) (f₁ q.fst) ≤ (max M₁ M₂ : ℝ≥0) * dist p.fst q.fst :=
    (hf₁.dist_le_mul p.fst q.fst).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left M₁ M₂)) dist_nonneg)
  have h2 : dist (f₂ p.snd) (f₂ q.snd) ≤ (max M₁ M₂ : ℝ≥0) * dist p.snd q.snd :=
    (hf₂.dist_le_mul p.snd q.snd).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right M₁ M₂)) dist_nonneg)
  linarith

/-- Addition on `WithLp 1 (ℝ × ℝ)` is `1`-Lipschitz. -/
theorem lipschitzWith_add_withLp :
    LipschitzWith 1 (fun p : WithLp 1 (ℝ × ℝ) ↦ p.fst + p.snd) := by
  refine LipschitzWith.mk_one fun p q ↦ ?_
  rw [withLp_one_dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  calc |p.fst + p.snd - (q.fst + q.snd)| = |(p.fst - q.fst) + (p.snd - q.snd)| := by ring_nf
    _ ≤ |p.fst - q.fst| + |p.snd - q.snd| := abs_add_le _ _

/-- Canonical isometric equivalence between the $\ell^1$-product of two `K`-fold $\ell^1$-powers
and the `K`-fold $\ell^1$-power of the $\ell^1$-product. -/
def zipPiLpEquiv (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (K : ℕ) :
    WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin K ↦ Y)) ≃ᵢ
      PiLp 1 (fun _ : Fin K ↦ WithLp 1 (X × Y)) where
  toFun p := WithLp.toLp 1 (fun i ↦ WithLp.toLp 1 (p.fst i, p.snd i))
  invFun q := WithLp.toLp 1
    (WithLp.toLp 1 (fun i ↦ (q i).fst), WithLp.toLp 1 (fun i ↦ (q i).snd))
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [piLp_one_dist_eq, withLp_one_dist_eq, piLp_one_dist_eq, piLp_one_dist_eq]
    simp_rw [withLp_one_dist_eq]
    exact Finset.sum_add_distrib

/-- Definitional unfolding of `OptimalTransport.zipPiLpEquiv`. -/
lemma zipPiLpEquiv_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (K : ℕ) :
    (zipPiLpEquiv X Y K :
      WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin K ↦ Y)) →
        PiLp 1 (fun _ : Fin K ↦ WithLp 1 (X × Y))) =
      fun p ↦ WithLp.toLp 1 (fun i ↦ WithLp.toLp 1 (p.fst i, p.snd i)) := by
  rfl

/-- Forward coordinate evaluation of `OptimalTransport.zipPiLpEquiv`. -/
@[simp, grind =]
lemma zipPiLpEquiv_apply (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (K : ℕ)
    (p : WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin K ↦ Y))) (i : Fin K) :
    zipPiLpEquiv X Y K p i = WithLp.toLp 1 (p.fst i, p.snd i) := by
  rfl

/-- Inverse evaluation of `OptimalTransport.zipPiLpEquiv`. -/
@[simp, grind =]
lemma zipPiLpEquiv_symm_apply (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (K : ℕ)
    (q : PiLp 1 (fun _ : Fin K ↦ WithLp 1 (X × Y))) :
    (zipPiLpEquiv X Y K).symm q =
      WithLp.toLp 1 (WithLp.toLp 1 (fun i ↦ (q i).fst), WithLp.toLp 1 (fun i ↦ (q i).snd)) := by
  rfl

/-- Canonical isometric equivalence concatenating `K`-fold and `L`-fold $\ell^1$-powers via
`Fin.append`. -/
def appendPiLpEquiv (X : Type*) [PseudoMetricSpace X] (K L : ℕ) :
    WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin L ↦ X)) ≃ᵢ
      PiLp 1 (fun _ : Fin (K + L) ↦ X) where
  toFun p := WithLp.toLp 1 (Fin.append p.fst p.snd)
  invFun q := WithLp.toLp 1
    (WithLp.toLp 1 (fun i : Fin K ↦ q (Fin.castAdd L i)),
     WithLp.toLp 1 (fun j : Fin L ↦ q (Fin.natAdd K j)))
  left_inv p := by rw [WithLp.ext_iff]; ext i <;> simp
  right_inv q := by ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [piLp_one_dist_eq, withLp_one_dist_eq, piLp_one_dist_eq, piLp_one_dist_eq]
    simpa [PiLp.toLp_apply] using
      Fin.sum_univ_add (fun k ↦ dist (Fin.append p.fst p.snd k) (Fin.append q.fst q.snd k))

/-- Definitional unfolding of `OptimalTransport.appendPiLpEquiv`. -/
lemma appendPiLpEquiv_def (X : Type*) [PseudoMetricSpace X] (K L : ℕ) :
    (appendPiLpEquiv X K L :
      WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin L ↦ X)) →
        PiLp 1 (fun _ : Fin (K + L) ↦ X)) =
      fun p ↦ WithLp.toLp 1 (Fin.append p.fst p.snd) := by
  rfl

/-- Forward coordinate evaluation of `OptimalTransport.appendPiLpEquiv`. -/
@[simp, grind =]
lemma appendPiLpEquiv_apply (X : Type*) [PseudoMetricSpace X] (K L : ℕ)
    (p : WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin L ↦ X)))
    (k : Fin (K + L)) :
    appendPiLpEquiv X K L p k = Fin.append p.fst p.snd k := by
  rfl

/-- Inverse evaluation of `OptimalTransport.appendPiLpEquiv`. -/
@[simp, grind =]
lemma appendPiLpEquiv_symm_apply (X : Type*) [PseudoMetricSpace X] (K L : ℕ)
    (q : PiLp 1 (fun _ : Fin (K + L) ↦ X)) :
    (appendPiLpEquiv X K L).symm q =
      WithLp.toLp 1
        (WithLp.toLp 1 (fun i : Fin K ↦ q (Fin.castAdd L i)),
         WithLp.toLp 1 (fun j : Fin L ↦ q (Fin.natAdd K j))) := by
  rfl

end L1Product

section Farkas

/-- Equality form of Farkas' lemma: a real linear system `A *ᵥ v = b` with `v ≥ 0` is feasible if
and only if no `u` satisfies `Aᵀ *ᵥ u ≥ 0` and `u ⬝ᵥ b < 0`. -/
theorem farkas_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ v : Fin n → ℝ, (∀ j, 0 ≤ v j) ∧ A *ᵥ v = b) ↔
      ¬ ∃ u : Fin m → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ u) j) ∧ u ⬝ᵥ b < 0 := by
  constructor
  · rintro ⟨v, hv, rfl⟩ ⟨u, hu, hub⟩
    have hdot : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hnonneg : 0 ≤ (Aᵀ *ᵥ u) ⬝ᵥ v :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu j) (hv j)
    linarith
  · intro hno
    let a : Fin (n + 1) → (Fin m → ℝ) := Fin.cases (-b) (fun j i ↦ A i j)
    obtain ⟨x, y, hx, hsum, hy, hpos⟩ :=
      TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℝ) a 0
    let u : Fin m → ℝ := fun i ↦ y (Pi.single i 1)
    have hy_eq : ∀ w : Fin m → ℝ, y w = u ⬝ᵥ w := fun w ↦ by
      have hw : w = ∑ i : Fin m, w i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc y w = y (∑ i : Fin m, w i • Pi.single i (1 : ℝ)) := by rw [← hw]
        _ = ∑ i : Fin m, w i * y (Pi.single i (1 : ℝ)) := by
            rw [map_sum y _ Finset.univ]; simp
        _ = u ⬝ᵥ w := by simp [u, dotProduct, mul_comm]
    have hu_mat : ∀ j, 0 ≤ (Aᵀ *ᵥ u) j := fun j ↦ by
      have hj := hy j.succ
      rw [hy_eq] at hj
      simpa [a, Matrix.mulVec, dotProduct, mul_comm] using hj
    have hub_nonneg : 0 ≤ u ⬝ᵥ b := by
      by_contra hlt; push Not at hlt; exact hno ⟨u, hu_mat, hlt⟩
    have hy0_nonpos : y (a 0) ≤ 0 := by
      have h0 : y (a 0) = -(u ⬝ᵥ b) := by rw [hy_eq]; simp [a, dotProduct]
      linarith
    have hx0_pos : 0 < x 0 := by linarith
    refine ⟨fun j ↦ x j.succ / x 0, fun j ↦ div_nonneg (hx j.succ) hx0_pos.le, ?_⟩
    ext i
    have hsum_i := congr_fun hsum i
    rw [Fin.sum_univ_succ] at hsum_i
    simp only [a, Fin.cases_zero, Fin.cases_succ, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hsum_i
    rw [Matrix.mulVec, dotProduct]
    have hmul : (∑ j : Fin n, A i j * (x j.succ / x 0)) * x 0 = b i * x 0 := by
      rw [Finset.sum_mul]
      have hcongr : ∑ j : Fin n, A i j * (x j.succ / x 0) * x 0 =
          ∑ j : Fin n, x j.succ * A i j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ hx0_pos.ne', mul_comm]
      rw [hcongr]; linarith
    exact mul_right_cancel₀ hx0_pos.ne' hmul

/-- Inequality form of Farkas' lemma: a real linear inequality system `A *ᵥ v ≤ b` with `v ≥ 0` is
feasible if and only if no `u ≥ 0` satisfies `Aᵀ *ᵥ u ≥ 0` and `u ⬝ᵥ b < 0`. -/
theorem farkas_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ v : Fin n → ℝ, (∀ j, 0 ≤ v j) ∧ A *ᵥ v ≤ b) ↔
      ¬ ∃ u : Fin m → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ (Aᵀ *ᵥ u) j) ∧ u ⬝ᵥ b < 0 := by
  let B : Matrix (Fin m) (Fin (n + m)) ℝ :=
    Matrix.of fun i ↦ Fin.addCases (fun j ↦ A i j) (fun i' ↦ if i = i' then 1 else 0)
  have hprimal : (∃ v : Fin n → ℝ, (∀ j, 0 ≤ v j) ∧ A *ᵥ v ≤ b) ↔
      ∃ w : Fin (n + m) → ℝ, (∀ k, 0 ≤ w k) ∧ B *ᵥ w = b := by
    constructor
    · rintro ⟨v, hv, hAv⟩
      refine ⟨Fin.append v (fun i ↦ b i - (A *ᵥ v) i), ?_, ?_⟩
      · refine Fin.addCases (fun j ↦ by simpa using hv j)
          (fun i ↦ by simpa using sub_nonneg.2 (hAv i))
      · ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
        simp [B, Matrix.mulVec, dotProduct]
    · rintro ⟨w, hw, hBw⟩
      refine ⟨fun j ↦ w (Fin.castAdd m j), fun j ↦ hw _, fun i ↦ ?_⟩
      have hi := congr_fun hBw i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at hi
      simp only [B, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      have hnonneg : 0 ≤ w (Fin.natAdd n i) := hw _
      rw [Matrix.mulVec, dotProduct]; linarith
  have hdual : (∃ u : Fin m → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ (Aᵀ *ᵥ u) j) ∧ u ⬝ᵥ b < 0) ↔
      ∃ u : Fin m → ℝ, (∀ k, 0 ≤ (Bᵀ *ᵥ u) k) ∧ u ⬝ᵥ b < 0 := by
    simp only [← and_assoc]
    refine exists_congr fun u ↦ and_congr_left fun _ ↦ ?_
    constructor
    · rintro ⟨hu1, hu2⟩
      refine Fin.addCases (fun j ↦ by simpa [B, Matrix.mulVec, dotProduct] using hu2 j)
        (fun i' ↦ by simpa [B, Matrix.mulVec, dotProduct, eq_comm] using hu1 i')
    · intro hBu
      exact ⟨fun i' ↦ by simpa [B, Matrix.mulVec, dotProduct, eq_comm] using hBu (Fin.natAdd n i'),
        fun j ↦ by simpa [B, Matrix.mulVec, dotProduct] using hBu (Fin.castAdd m j)⟩
  rw [hprimal, hdual]
  exact farkas_eq B b

end Farkas

/-! ### 2. Strong Kantorovich Duality and Attainment -/

namespace FiniteProbMeasure

section Duality

variable {X : Type*} [MetricSpace X]

private def ofIsCoupling {Y : Type*} {μ ν : FiniteProbMeasure Y} {π₀ : Y × Y →₀ ℝ}
    (hπ : IsCoupling μ ν π₀) : FiniteProbMeasure (Y × Y) where
  toFun := π₀
  nonneg := hπ.1
  sum_eq_one := by
    have hmap : (π₀.mapDomain Prod.fst).sum (fun _ w ↦ w) = π₀.sum (fun _ w ↦ w) :=
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [← hmap, hπ.2.1]
    exact μ.sum_eq_one

/-- Expression of the $1$-Wasserstein metric `dist μ ν` as the infimum of expected distance costs
over `μ.couplings ν`. -/
theorem dist_eq_sInf_couplings (μ ν : FiniteProbMeasure X) :
    dist μ ν =
      sInf ((fun π : FiniteProbMeasure (X × X) ↦ π.integral (fun p ↦ dist p.1 p.2)) ''
        (μ.couplings ν)) := by
  rw [dist_def, wassersteinDist_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨π₀, hπ, hr⟩
    exact ⟨ofIsCoupling hπ, mem_couplings_iff_isCoupling.2 hπ, hr⟩
  · rintro ⟨π, hπ, hr⟩
    exact ⟨π.toFun, mem_couplings_iff_isCoupling.1 hπ, hr⟩

/-- Upper bound on `dist μ ν` from any coupling `π ∈ μ.couplings ν`. -/
theorem dist_le_of_mem_couplings {μ ν : FiniteProbMeasure X} {π : FiniteProbMeasure (X × X)}
    (hπ : π ∈ μ.couplings ν) :
    dist μ ν ≤ π.integral (fun p ↦ dist p.1 p.2) :=
  dist_le_of_coupling (mem_couplings_iff_isCoupling.1 hπ)

/-- Weak Kantorovich duality: if `p x + p' y ≤ dist x y` for all `x, y : X`, then
`μ.integral p + ν.integral p' ≤ dist μ ν`. -/
theorem integral_add_integral_le_dist (μ ν : FiniteProbMeasure X) (p p' : X → ℝ)
    (hpp' : ∀ x y, p x + p' y ≤ dist x y) :
    μ.integral p + ν.integral p' ≤ dist μ ν := by
  rw [dist_eq_sInf_couplings]
  refine le_csInf ⟨_, μ.prod ν, μ.prod_mem_couplings ν, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  rcases mem_couplings_iff.1 hπ with ⟨hπ₁, hπ₂⟩
  have hp : μ.integral p = π.integral (fun q ↦ p q.1) := by rw [← hπ₁, integral_map]; rfl
  have hp' : ν.integral p' = π.integral (fun q ↦ p' q.2) := by rw [← hπ₂, integral_map]; rfl
  rw [hp, hp', ← integral_add]
  exact π.integral_mono fun q ↦ hpp' q.1 q.2

/-- Weak Kantorovich--Rubinstein bound: for any `1`-Lipschitz function `q : X → ℝ`,
`|μ.integral q - ν.integral q| ≤ dist μ ν`. -/
theorem abs_integral_sub_le_dist (μ ν : FiniteProbMeasure X) {q : X → ℝ}
    (hq : LipschitzWith 1 q) :
    |μ.integral q - ν.integral q| ≤ dist μ ν :=
  integral_sub_le_dist μ ν hq

private noncomputable def restrictToSupportPMF {Y : Type*} {S : Finset Y}
    (η : FiniteProbMeasure Y) (hη : η.support ⊆ S) : PMF S :=
  PMF.ofFintype (fun x : S ↦ ENNReal.ofReal (η.toFun x.val)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ η.nonneg x.val)]
    have hsum : ∑ x : S, η.toFun x.val = ∑ x ∈ S, η.toFun x :=
      Finset.sum_coe_sort S (fun x ↦ η.toFun x)
    rw [hsum, η.sum_eq_one_of_support_subset hη, ENNReal.ofReal_one]

private lemma toReal_restrictToSupportPMF {Y : Type*} {S : Finset Y} (η : FiniteProbMeasure Y)
    (hη : η.support ⊆ S) (x : S) :
    (restrictToSupportPMF η hη x).toReal = η.toFun x.val := by
  rw [restrictToSupportPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (η.nonneg x.val)]

private lemma lipschitzWith_max_zero_sub {Y : Type*} [PseudoMetricSpace Y] {f : Y → ℝ}
    (hf : LipschitzWith 1 f) (c : ℝ) :
    LipschitzWith 1 (fun x ↦ max (f x - c) 0) := by
  refine LipschitzWith.mk_one fun x₁ x₂ ↦ ?_
  have h1 : |f x₁ - f x₂| ≤ dist x₁ x₂ := by simpa [Real.dist_eq] using hf.dist_le_mul x₁ x₂
  have hbounds := abs_sub_le_iff.1 h1
  rw [Real.dist_eq]
  rcases le_total (f x₁ - c) 0 with ha | ha <;> rcases le_total (f x₂ - c) 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact dist_nonneg
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]; linarith
  · rw [max_eq_left ha, max_eq_left hb]; simpa [sub_sub_sub_cancel_right] using h1

private lemma lipschitzWith_inf'_dist_add {A B : Type*} [PseudoMetricSpace B]
    {s : Finset A} (hs : s.Nonempty) (f : A → B) (g : A → ℝ) :
    LipschitzWith 1 (fun b : B ↦ s.inf' hs (fun a ↦ g a + dist (f a) b)) := by
  refine LipschitzWith.mk_one fun b₁ b₂ ↦ ?_
  have hle : ∀ u v : B, s.inf' hs (fun a ↦ g a + dist (f a) u) -
      s.inf' hs (fun a ↦ g a + dist (f a) v) ≤ dist u v := fun u v ↦ by
    have hpt : ∀ a ∈ s, s.inf' hs (fun x ↦ g x + dist (f x) u) - dist u v ≤
        g a + dist (f a) v := fun a ha ↦ by
      have h1 : s.inf' hs (fun x ↦ g x + dist (f x) u) ≤ g a + dist (f a) u := Finset.inf'_le _ ha
      have h2 : dist (f a) u ≤ dist (f a) v + dist v u := dist_triangle (f a) v u
      linarith [dist_comm u v]
    linarith [Finset.le_inf' hs _ hpt]
  rw [Real.dist_eq]
  exact abs_le.2 ⟨by linarith [hle b₂ b₁, dist_comm b₁ b₂], hle b₁ b₂⟩

private lemma exists_kantorovich_duality_witness (μ ν : FiniteProbMeasure X) :
    ∃ (π : FiniteProbMeasure (X × X)) (q : X → ℝ),
      π ∈ μ.couplings ν ∧ (∀ x, 0 ≤ q x) ∧ LipschitzWith 1 q ∧
        π.integral (fun p ↦ dist p.1 p.2) ≤ μ.integral q - ν.integral q := by
  classical
  let S : Finset X := μ.support ∪ ν.support
  have hS : S.Nonempty := μ.support_nonempty.mono Finset.subset_union_left
  let μS : PMF S := restrictToSupportPMF μ Finset.subset_union_left
  let νS : PMF S := restrictToSupportPMF ν Finset.subset_union_right
  let c : S × S → ℝ := fun p ↦ dist p.1.val p.2.val
  obtain ⟨A, φ, ψ, -, hfeas, heq⟩ := TauCeti.exists_cost_eq_finiteDualValue c μS νS
  let πS : FiniteProbMeasure (S × S) :=
    { toFun := Finsupp.equivFunOnFinite.symm A.toRealFun
      nonneg := A.toRealFun_nonneg
      sum_eq_one := by
        change (Finsupp.equivFunOnFinite.symm A.toRealFun).sum (fun _ a ↦ a) = 1
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact A.sum_toRealFun }
  have hπS_apply : ∀ p : S × S, πS.toFun p = A.toRealFun p := fun _ ↦ rfl
  let π : FiniteProbMeasure (X × X) := πS.map fun p : S × S ↦ (p.1.val, p.2.val)
  have hπ_fst : π.map Prod.fst = μ := by
    ext x; rw [map_comp]; change (πS.map fun p : S × S ↦ p.1.val).toFun x = μ.toFun x
    rw [map_apply]
    by_cases hx : x ∈ S
    · let i₀ : S := ⟨x, hx⟩
      have hsum : (∑ a ∈ πS.support, if a.1.val = x then πS.toFun a else 0) =
          ∑ p : S × S, if p.1 = i₀ then A.toRealFun p else 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ by
          simp [(πS.notMem_support_iff p).1 hp])]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [Subtype.ext_iff, i₀, hπS_apply]
      have hrow : (∑ p : S × S, if p.1 = i₀ then A.toRealFun p else 0) = (μS i₀).toReal := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ a : S, (∑ b : S, if a = i₀ then A.toRealFun (a, b) else 0) =
            if a = i₀ then (μS i₀).toReal else 0 := fun a ↦ by
          by_cases ha : a = i₀
          · subst ha; simp only [↓reduceIte]; exact A.sum_toRealFun_row i₀
          · simp [ha]
        simp_rw [h1]; simp
      rw [Finset.sum_filter, hsum, hrow, toReal_restrictToSupportPMF]
    · have hfilter : (πS.support.filter fun p : S × S ↦ p.1.val = x) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun p _ hp ↦ hx (hp ▸ p.1.property)
      rw [hfilter, Finset.sum_empty,
        (μ.notMem_support_iff x).1 (fun h ↦ hx (Finset.mem_union_left _ h))]
  have hπ_snd : π.map Prod.snd = ν := by
    ext y; rw [map_comp]; change (πS.map fun p : S × S ↦ p.2.val).toFun y = ν.toFun y
    rw [map_apply]
    by_cases hy : y ∈ S
    · let j₀ : S := ⟨y, hy⟩
      have hsum : (∑ a ∈ πS.support, if a.2.val = y then πS.toFun a else 0) =
          ∑ p : S × S, if p.2 = j₀ then A.toRealFun p else 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ by
          simp [(πS.notMem_support_iff p).1 hp])]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [Subtype.ext_iff, j₀, hπS_apply]
      have hcol : (∑ p : S × S, if p.2 = j₀ then A.toRealFun p else 0) = (νS j₀).toReal := by
        rw [Fintype.sum_prod_type_right]
        have h1 : ∀ b : S, (∑ a : S, if b = j₀ then A.toRealFun (a, b) else 0) =
            if b = j₀ then (νS j₀).toReal else 0 := fun b ↦ by
          by_cases hb : b = j₀
          · subst hb; simp only [↓reduceIte]; exact A.sum_toRealFun_col j₀
          · simp [hb]
        simp_rw [h1]; simp
      rw [Finset.sum_filter, hsum, hcol, toReal_restrictToSupportPMF]
    · have hfilter : (πS.support.filter fun p : S × S ↦ p.2.val = y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun p _ hp ↦ hy (hp ▸ p.2.property)
      rw [hfilter, Finset.sum_empty,
        (ν.notMem_support_iff y).1 (fun h ↦ hy (Finset.mem_union_right _ h))]
  have hπ_cost : π.integral (fun p ↦ dist p.1 p.2) = A.cost c := by
    rw [integral_map]; change πS.integral c = A.cost c
    rw [πS.integral_eq_sum_of_support_subset (Finset.subset_univ _), A.cost_def]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hπS_apply, mul_comm]
  let ψExt : X → ℝ := fun y ↦ if hy : y ∈ S then ψ ⟨y, hy⟩ else 0
  let q₀ : X → ℝ := fun x ↦ S.inf' hS (fun y ↦ -ψExt y + dist y x)
  have hq₀_lip : LipschitzWith 1 q₀ := lipschitzWith_inf'_dist_add hS id (fun y ↦ -ψExt y)
  let m₀ : ℝ := S.inf' hS q₀
  let q : X → ℝ := fun x ↦ max (q₀ x - m₀) 0
  have hq_lip : LipschitzWith 1 q := lipschitzWith_max_zero_sub hq₀_lip m₀
  have hq_eq : ∀ x ∈ S, q x = q₀ x - m₀ := fun x hx ↦
    max_eq_left (sub_nonneg.2 (Finset.inf'_le q₀ hx))
  have hφ_le : ∀ i : S, φ i ≤ q₀ i.val := fun i ↦ Finset.le_inf' hS _ fun y hy ↦ by
    have hf := hfeas i ⟨y, hy⟩
    simp only [c] at hf; dsimp only [ψExt]; split_ifs
    linarith [dist_comm i.val y]
  have hψ_le : ∀ j : S, ψ j ≤ -q₀ j.val := fun j ↦ by
    have hle : q₀ j.val ≤ -ψExt j.val + dist j.val j.val := Finset.inf'_le _ j.property
    dsimp only [ψExt] at hle
    split_ifs at hle with h
    · simp only [dist_self, add_zero] at hle; linarith
    · exact absurd j.property h
  have hdual_le : TauCeti.finiteDualValue μS νS φ ψ ≤ μ.integral q₀ - ν.integral q₀ := by
    rw [TauCeti.finiteDualValue_def]
    have h1 : ∑ i : S, (μS i).toReal * φ i ≤ μ.integral q₀ := by
      rw [μ.integral_eq_sum_of_support_subset Finset.subset_union_left, ← Finset.sum_coe_sort S]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [toReal_restrictToSupportPMF]; exact mul_le_mul_of_nonneg_left (hφ_le i) (μ.nonneg i.val)
    have h2 : ∑ j : S, (νS j).toReal * ψ j ≤ -ν.integral q₀ := by
      rw [ν.integral_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_coe_sort S,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [toReal_restrictToSupportPMF, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (hψ_le j) (ν.nonneg j.val)
    linarith
  have hexp_shift : μ.integral q - ν.integral q = μ.integral q₀ - ν.integral q₀ := by
    have hμq : μ.integral q = μ.integral (fun x ↦ q₀ x - m₀) :=
      μ.integral_congr_of_mem_support fun x hx ↦ hq_eq x (Finset.mem_union_left _ hx)
    have hνq : ν.integral q = ν.integral (fun x ↦ q₀ x - m₀) :=
      ν.integral_congr_of_mem_support fun y hy ↦ hq_eq y (Finset.mem_union_right _ hy)
    rw [hμq, hνq, integral_sub, integral_sub, integral_const, integral_const]; ring
  refine ⟨π, q, mem_couplings_iff.2 ⟨hπ_fst, hπ_snd⟩, fun _ ↦ le_max_right _ _, hq_lip, ?_⟩
  linarith [hπ_cost, heq, hdual_le, hexp_shift]

/-- **Primal attainment**: there exists an optimal coupling `π ∈ μ.couplings ν` attaining
`π.integral (fun p ↦ dist p.1 p.2) = dist μ ν`. -/
theorem exists_optimal_coupling (μ ν : FiniteProbMeasure X) :
    ∃ π ∈ μ.couplings ν, π.integral (fun p ↦ dist p.1 p.2) = dist μ ν := by
  obtain ⟨π, q, hπ, -, hq, hle⟩ := exists_kantorovich_duality_witness μ ν
  have h1 := dist_le_of_mem_couplings hπ
  have h2 := (le_abs_self _).trans (abs_integral_sub_le_dist μ ν hq)
  exact ⟨π, hπ, le_antisymm (hle.trans h2) h1⟩

/-- **Kantorovich--Rubinstein attainment**: there exists a nonnegative `1`-Lipschitz function
`q : X → ℝ` attaining `|μ.integral q - ν.integral q| = dist μ ν`. -/
theorem exists_optimal_short_factor (μ ν : FiniteProbMeasure X) :
    ∃ q : X → ℝ, (∀ x, 0 ≤ q x) ∧ LipschitzWith 1 q ∧
      |μ.integral q - ν.integral q| = dist μ ν := by
  obtain ⟨π, q, hπ, hq0, hq, hle⟩ := exists_kantorovich_duality_witness μ ν
  have h1 := dist_le_of_mem_couplings hπ
  have h2 := abs_integral_sub_le_dist μ ν hq
  exact ⟨q, hq0, hq, le_antisymm h2 (h1.trans (hle.trans (le_abs_self _)))⟩

/-- **Kantorovich potential attainment**: there exist `p, p' : X → ℝ` satisfying
`p x + p' y ≤ dist x y` globally and `μ.integral p + ν.integral p' = dist μ ν`. -/
theorem exists_optimal_obs (μ ν : FiniteProbMeasure X) :
    ∃ p p' : X → ℝ, (∀ x y, p x + p' y ≤ dist x y) ∧
      μ.integral p + ν.integral p' = dist μ ν := by
  obtain ⟨π, q, hπ, -, hq, hle⟩ := exists_kantorovich_duality_witness μ ν
  have h1 := dist_le_of_mem_couplings hπ
  have hfeas : ∀ x y, q x + (-q y) ≤ dist x y := fun x y ↦ by
    have h := hq.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    linarith [(abs_sub_le_iff.1 h).1]
  have hup := integral_add_integral_le_dist μ ν q (fun y ↦ -q y) hfeas
  have hneg : ν.integral (fun y ↦ -q y) = -ν.integral q := by
    simpa using ν.integral_smul (-1) q
  exact ⟨q, fun y ↦ -q y, hfeas, le_antisymm hup (by linarith)⟩

/-- Strong Kantorovich duality over pairs of potentials `(p, p')` satisfying
`p x + p' y ≤ dist x y`. -/
theorem dist_eq_sSup_obs (μ ν : FiniteProbMeasure X) :
    dist μ ν =
      sSup {r : ℝ | ∃ p p' : X → ℝ, (∀ x y, p x + p' y ≤ dist x y) ∧
        μ.integral p + ν.integral p' = r} := by
  refine le_antisymm ?_
    (csSup_le ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ by simp [dist_nonneg], by simp⟩ ?_)
  · obtain ⟨p, p', hpp', heq⟩ := exists_optimal_obs μ ν
    refine le_csSup ⟨dist μ ν, ?_⟩ ⟨p, p', hpp', heq⟩
    rintro r ⟨f, g, hfg, rfl⟩
    exact integral_add_integral_le_dist μ ν f g hfg
  · rintro r ⟨p, p', hpp', rfl⟩
    exact integral_add_integral_le_dist μ ν p p' hpp'

/-- Strong Kantorovich--Rubinstein duality over nonnegative `1`-Lipschitz functions. -/
theorem dist_eq_sSup_short_factor (μ ν : FiniteProbMeasure X) :
    dist μ ν =
      sSup {r : ℝ | ∃ q : X → ℝ, (∀ x, 0 ≤ q x) ∧ LipschitzWith 1 q ∧
        |μ.integral q - ν.integral q| = r} := by
  refine le_antisymm ?_
    (csSup_le ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl,
      (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_)
  · obtain ⟨q, hq0, hq, heq⟩ := exists_optimal_short_factor μ ν
    refine le_csSup ⟨dist μ ν, ?_⟩ ⟨q, hq0, hq, heq⟩
    rintro r ⟨f, -, hf, rfl⟩
    exact abs_integral_sub_le_dist μ ν hf
  · rintro r ⟨q, -, hq, rfl⟩
    exact abs_integral_sub_le_dist μ ν hq

/-- Strong Kantorovich--Rubinstein duality over all `1`-Lipschitz functions. -/
theorem dist_eq_sSup_lipschitz (μ ν : FiniteProbMeasure X) :
    dist μ ν =
      sSup {r : ℝ | ∃ q : X → ℝ, LipschitzWith 1 q ∧ |μ.integral q - ν.integral q| = r} := by
  rw [dist_eq_krNorm_sub, ZeroMassSignedMeasure.norm_def, ZeroMassSignedMeasure.krNorm_def]
  simp_rw [ZeroMassSignedMeasure.integral_ofSub]

end Duality

/-! ### 3. Functoriality, Finite Convex Combinations, and Permutation Channels -/

section FinsetConvexComb

variable {X : Type*}

/-- Finite-sum convex combination `∑ i ∈ s, r i • μ i` for nonnegative weights summing to `1`. -/
def finsetConvexComb {ι : Type*} (s : Finset ι) (r : ι → ℝ) (μ : ι → FiniteProbMeasure X)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) : FiniteProbMeasure X where
  toFun := s.sum fun i ↦ r i • (μ i).toFun
  nonneg x := by
    rw [sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hr0 i hi) ((μ i).nonneg x)
  sum_eq_one := by
    change (s.sum fun i ↦ r i • (μ i).toFun).mass = 1
    have hcongr : ∑ i ∈ s, (r i • (μ i).toFun).mass = ∑ i ∈ s, r i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [Finsupp.mass_smul, (μ i).isProbMeasure_toFun.mass_eq_one]
    rw [Finsupp.mass_sum, hcongr, hr1]

/-- Definitional unfolding of `FiniteProbMeasure.finsetConvexComb`. -/
lemma finsetConvexComb_def {ι : Type*} (s : Finset ι) (r : ι → ℝ) (μ : ι → FiniteProbMeasure X)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    (finsetConvexComb s r μ hr0 hr1).toFun = s.sum fun i ↦ r i • (μ i).toFun := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.finsetConvexComb` at `x : X`. -/
@[simp, grind =]
lemma finsetConvexComb_apply {ι : Type*} (s : Finset ι) (r : ι → ℝ) (μ : ι → FiniteProbMeasure X)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) (x : X) :
    (finsetConvexComb s r μ hr0 hr1).toFun x = ∑ i ∈ s, r i * (μ i).toFun x := by
  change (s.sum fun i ↦ r i • (μ i).toFun) x = _
  rw [sum_apply]
  rfl

/-- Affinity of `integral` across finite-sum convex combinations `finsetConvexComb`. -/
theorem integral_finsetConvexComb {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (μ : ι → FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1)
    (f : X → ℝ) :
    (finsetConvexComb s r μ hr0 hr1).integral f = ∑ i ∈ s, r i * (μ i).integral f := by
  classical
  let u : Finset X := (finsetConvexComb s r μ hr0 hr1).support ∪ s.biUnion fun i ↦ (μ i).support
  have h0 : (finsetConvexComb s r μ hr0 hr1).support ⊆ u := Finset.subset_union_left
  have hi : ∀ i ∈ s, (μ i).support ⊆ u := fun i his ↦
    (Finset.subset_biUnion_of_mem (fun j ↦ (μ j).support) his).trans Finset.subset_union_right
  rw [integral_eq_sum_of_support_subset _ h0]
  simp_rw [finsetConvexComb_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i his ↦ by
    rw [integral_eq_sum_of_support_subset _ (hi i his), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

end FinsetConvexComb

section Functoriality

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Pushforward `μ ↦ μ.map f` along an `M`-Lipschitz map `f : X → Y` is `M`-Lipschitz for the
$1$-Wasserstein metric. -/
theorem lipschitzWith_map {M : ℝ≥0} {f : X → Y} (hf : LipschitzWith M f) :
    LipschitzWith M (fun μ : FiniteProbMeasure X ↦ μ.map f) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  obtain ⟨π, hπ, hopt⟩ := exists_optimal_coupling μ ν
  rw [← hopt]
  calc dist (μ.map f) (ν.map f)
      ≤ (π.map (Prod.map f f)).integral (fun p ↦ dist p.1 p.2) :=
        dist_le_of_mem_couplings (map_prod_mem_couplings hπ f f)
    _ = π.integral (fun p ↦ dist (f p.1) (f p.2)) := by rw [integral_map]; rfl
    _ ≤ π.integral (fun p ↦ (M : ℝ) * dist p.1 p.2) :=
        π.integral_mono fun p ↦ hf.dist_le_mul p.1 p.2
    _ = (M : ℝ) * π.integral (fun p ↦ dist p.1 p.2) := π.integral_smul (M : ℝ) _

/-- Pushforward `μ ↦ μ.map f` along an isometry `f : X → Y` is an isometry for the $1$-Wasserstein
metric. -/
theorem isometry_map {f : X → Y} (hf : Isometry f) :
    Isometry (fun μ : FiniteProbMeasure X ↦ μ.map f) := by
  classical
  refine Isometry.of_dist_eq fun μ ν ↦ le_antisymm ?_ ?_
  · simpa using (lipschitzWith_map hf.lipschitzWith).dist_le_mul μ ν
  · obtain ⟨p, -, hqp, hopt⟩ := exists_optimal_short_factor μ ν
    let S : Finset X := μ.support ∪ ν.support
    have hS : S.Nonempty := μ.support_nonempty.mono Finset.subset_union_left
    let q : Y → ℝ := fun y ↦ S.inf' hS (fun x ↦ p x + dist (f x) y)
    have hq_lip : LipschitzWith 1 q := lipschitzWith_inf'_dist_add hS f p
    have hq_ext : ∀ x ∈ S, q (f x) = p x := fun x hx ↦ by
      refine le_antisymm ?_ (Finset.le_inf' hS _ fun x' _ ↦ ?_)
      · simpa using Finset.inf'_le (fun x' ↦ p x' + dist (f x') (f x)) hx
      · have h1 : |p x - p x'| ≤ dist x x' := by simpa [Real.dist_eq] using hqp.dist_le_mul x x'
        linarith [(abs_sub_le_iff.1 h1).1, hf.dist_eq x' x, dist_comm x x']
    have hμ : (μ.map f).integral q = μ.integral p := by
      rw [integral_map]
      exact μ.integral_congr_of_mem_support fun x hx ↦
        hq_ext x (Finset.mem_union_left _ hx)
    have hν : (ν.map f).integral q = ν.integral p := by
      rw [integral_map]
      exact ν.integral_congr_of_mem_support fun x hx ↦
        hq_ext x (Finset.mem_union_right _ hx)
    rw [← hopt, ← hμ, ← hν]
    exact abs_integral_sub_le_dist (μ.map f) (ν.map f) hq_lip

/-- Expectation `μ ↦ μ.integral q` against an `M`-Lipschitz function `q : X → ℝ` is `M`-Lipschitz
on `FiniteProbMeasure X`. -/
theorem lipschitzWith_integral {M : ℝ≥0} {q : X → ℝ} (hq : LipschitzWith M q) :
    LipschitzWith M (fun μ : FiniteProbMeasure X ↦ μ.integral q) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [Real.dist_eq]
  by_cases hM : M = 0
  · subst hM
    obtain ⟨x₀⟩ := μ.nonempty
    have hfun : q = fun _ ↦ q x₀ := funext fun x ↦ by
      simpa only [NNReal.coe_zero, zero_mul, dist_le_zero] using hq.dist_le_mul x x₀
    rw [hfun, integral_const, integral_const]
    simp
  · have hMpos : (0 : ℝ) < M := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hM)
    let q' : X → ℝ := fun x ↦ (M : ℝ)⁻¹ * q x
    have hq' : LipschitzWith 1 q' := LipschitzWith.mk_one fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hMpos)]
      exact (inv_mul_le_iff₀ hMpos).2 (by simpa [Real.dist_eq] using hq.dist_le_mul x y)
    have hbound := abs_integral_sub_le_dist μ ν hq'
    rw [integral_smul, integral_smul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hMpos)] at hbound
    exact (inv_mul_le_iff₀ hMpos).1 hbound

/-- Wasserstein distance from `dirac x` to `μ`: `dist (dirac x) μ = μ.integral (fun y ↦ dist x y)`.
-/
theorem dist_dirac_left (x : X) (μ : FiniteProbMeasure X) :
    dist (dirac x) μ = μ.integral (fun y ↦ dist x y) := by
  refine le_antisymm ?_ ?_
  · calc dist (dirac x) μ ≤ ((dirac x).prod μ).integral (fun p ↦ dist p.1 p.2) :=
          dist_le_of_mem_couplings ((dirac x).prod_mem_couplings μ)
      _ = (dirac x).integral (fun a ↦ μ.integral (fun y ↦ dist a y)) := integral_prod _ _ _
      _ = μ.integral (fun y ↦ dist x y) := integral_dirac _ _
  · let q : X → ℝ := fun y ↦ dist x y
    have hq : LipschitzWith 1 q := LipschitzWith.mk_one fun y₁ y₂ ↦ by
      simpa [q, Real.dist_eq, dist_comm x] using abs_dist_sub_le y₁ y₂ x
    have hbound := abs_integral_sub_le_dist (dirac x) μ hq
    have hpure : (dirac x).integral q = 0 := by simp [q]
    rw [hpure, zero_sub, abs_neg,
      abs_of_nonneg (integral_nonneg fun _ _ ↦ dist_nonneg)] at hbound
    exact hbound

/-- Wasserstein distance from `μ` to `dirac x`: `dist μ (dirac x) = μ.integral (fun y ↦ dist y x)`.
-/
theorem dist_dirac_right (μ : FiniteProbMeasure X) (x : X) :
    dist μ (dirac x) = μ.integral (fun y ↦ dist y x) := by
  rw [dist_comm, dist_dirac_left]
  simp_rw [dist_comm]

/-- Monadic flattening `FiniteProbMeasure.flatten` is `1`-Lipschitz for the $1$-Wasserstein metric.
-/
theorem lipschitzWith_flatten : LipschitzWith 1 (flatten (X := X)) := by
  refine LipschitzWith.mk_one fun M₁ M₂ ↦ ?_
  rw [dist_eq_sSup_lipschitz]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
  rintro r ⟨q, hq, rfl⟩
  rw [integral_flatten, integral_flatten]
  exact abs_integral_sub_le_dist M₁ M₂ (lipschitzWith_integral hq)

/-- Monadic bind along an `M`-Lipschitz Markov kernel `c : X → FiniteProbMeasure Y` is
`M`-Lipschitz. -/
theorem lipschitzWith_bind {M : ℝ≥0} {c : X → FiniteProbMeasure Y} (hc : LipschitzWith M c) :
    LipschitzWith M (fun μ : FiniteProbMeasure X ↦ μ.bind c) := by
  have hfun : (fun μ : FiniteProbMeasure X ↦ μ.bind c) =
      flatten ∘ (fun μ : FiniteProbMeasure X ↦ μ.map c) := by
    funext μ
    exact bind_eq_flatten_map μ c
  rw [hfun]
  simpa using lipschitzWith_flatten.comp (lipschitzWith_map hc)

/-- Kleisli composition `kleisliComp d c` of an `L`-Lipschitz kernel `d : X → FiniteProbMeasure Y`
and an `M`-Lipschitz kernel `c : Y → FiniteProbMeasure Z` is `(M * L)`-Lipschitz. -/
theorem lipschitzWith_kleisliComp {M L : ℝ≥0} {c : Y → FiniteProbMeasure Z}
    {d : X → FiniteProbMeasure Y} (hc : LipschitzWith M c) (hd : LipschitzWith L d) :
    LipschitzWith (M * L) (kleisliComp d c) := by
  have hfun : kleisliComp d c = (fun μ : FiniteProbMeasure Y ↦ μ.bind c) ∘ d := by
    funext x
    exact kleisliComp_apply d c x
  rw [hfun]
  exact (lipschitzWith_bind hc).comp hd

/-- Convexity of the $1$-Wasserstein distance under binary convex combinations `convexComb`:
`dist ((1 - t) μ₁ + t μ₂) ((1 - t) ν₁ + t ν₂) ≤ (1 - t) * dist μ₁ ν₁ + t * dist μ₂ ν₂`. -/
theorem dist_convexComb_le (μ₁ μ₂ ν₁ ν₂ : FiniteProbMeasure X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    dist (μ₁.convexComb μ₂ ht0 ht1) (ν₁.convexComb ν₂ ht0 ht1) ≤
      (1 - t) * dist μ₁ ν₁ + t * dist μ₂ ν₂ := by
  rw [dist_eq_sSup_lipschitz]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
  rintro r ⟨q, hq, rfl⟩
  rw [integral_convexComb, integral_convexComb]
  have h1 := abs_integral_sub_le_dist μ₁ ν₁ hq
  have h2 := abs_integral_sub_le_dist μ₂ ν₂ hq
  calc |((1 - t) * μ₁.integral q + t * μ₂.integral q) -
        ((1 - t) * ν₁.integral q + t * ν₂.integral q)|
      = |(1 - t) * (μ₁.integral q - ν₁.integral q) +
          t * (μ₂.integral q - ν₂.integral q)| := by ring_nf
    _ ≤ |(1 - t) * (μ₁.integral q - ν₁.integral q)| +
          |t * (μ₂.integral q - ν₂.integral q)| := abs_add_le _ _
    _ = (1 - t) * |μ₁.integral q - ν₁.integral q| +
          t * |μ₂.integral q - ν₂.integral q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
    _ ≤ (1 - t) * dist μ₁ ν₁ + t * dist μ₂ ν₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1))
          (mul_le_mul_of_nonneg_left h2 ht0)

/-- Convexity of the $1$-Wasserstein distance under finite-sum convex combinations
`finsetConvexComb`. -/
theorem dist_finsetConvexComb_le {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (μ ν : ι → FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    dist (finsetConvexComb s r μ hr0 hr1) (finsetConvexComb s r ν hr0 hr1) ≤
      ∑ i ∈ s, r i * dist (μ i) (ν i) := by
  rw [dist_eq_sSup_lipschitz]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
  rintro c ⟨q, hq, rfl⟩
  rw [integral_finsetConvexComb, integral_finsetConvexComb, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ s, (r i * (μ i).integral q - r i * (ν i).integral q)|
      ≤ ∑ i ∈ s, |r i * (μ i).integral q - r i * (ν i).integral q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, r i * |(μ i).integral q - (ν i).integral q| :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hr0 i hi)]
    _ ≤ ∑ i ∈ s, r i * dist (μ i) (ν i) :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (abs_integral_sub_le_dist (μ i) (ν i) hq) (hr0 i hi)

end Functoriality

section PermChannel

/-- Uniform coordinate-permutation Markov channel on `PiLp 1 (fun _ : Fin K ↦ X)`, mapping `x` to
the pushforward of the uniform measure on `Equiv.Perm (Fin K)` under coordinate permutation. -/
def permChannel (X : Type*) (K : ℕ) :
    PiLp 1 (fun _ : Fin K ↦ X) → FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) :=
  fun x ↦ (uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin K)))
    Finset.univ_nonempty).map fun σ ↦ WithLp.toLp 1 (fun i ↦ x (σ i))

/-- Definitional unfolding of `FiniteProbMeasure.permChannel`. -/
lemma permChannel_def (X : Type*) (K : ℕ) (x : PiLp 1 (fun _ : Fin K ↦ X)) :
    permChannel X K x =
      (uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin K)))
        Finset.univ_nonempty).map (fun σ ↦ WithLp.toLp 1 (fun i ↦ x (σ i))) := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.permChannel X K x` at `y`. -/
@[simp, grind =]
lemma permChannel_apply (X : Type*) [DecidableEq X] (K : ℕ)
    (x y : PiLp 1 (fun _ : Fin K ↦ X)) :
    (permChannel X K x).toFun y =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ x (σ i)) = y).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) := by
  rw [permChannel_def, map_apply, support_uniformOfFinset]
  have hcongr : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ x (σ i)) = y),
      (uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin K)))
        Finset.univ_nonempty).toFun σ) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ x (σ i)) = y),
        ((Fintype.card (Equiv.Perm (Fin K)) : ℝ))⁻¹ :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [uniformOfFinset_apply_of_mem Finset.univ_nonempty (Finset.mem_univ σ)]; rfl
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Expectation against `FiniteProbMeasure.permChannel X K x`. -/
theorem integral_permChannel (X : Type*) (K : ℕ) (x : PiLp 1 (fun _ : Fin K ↦ X))
    (f : PiLp 1 (fun _ : Fin K ↦ X) → ℝ) :
    (permChannel X K x).integral f =
      (∑ σ : Equiv.Perm (Fin K), f (WithLp.toLp 1 (fun i ↦ x (σ i)))) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) := by
  rw [permChannel_def, integral_map, integral_uniformOfFinset]
  rfl

/-- The uniform permutation channel `permChannel X K` is `1`-Lipschitz on
`PiLp 1 (fun _ : Fin K ↦ X)`. -/
theorem lipschitzWith_permChannel (X : Type*) [MetricSpace X] (K : ℕ) :
    LipschitzWith 1 (permChannel X K) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  let u := uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin K))) Finset.univ_nonempty
  let π := u.map fun σ ↦
    (WithLp.toLp 1 (fun i ↦ x (σ i)), WithLp.toLp 1 (fun i ↦ y (σ i)))
  have hπ : π ∈ (permChannel X K x).couplings (permChannel X K y) :=
    mem_couplings_iff.2 ⟨by rw [map_comp]; rfl, by rw [map_comp]; rfl⟩
  calc dist (permChannel X K x) (permChannel X K y)
      ≤ π.integral (fun p ↦ dist p.1 p.2) := dist_le_of_mem_couplings hπ
    _ = u.integral (fun σ ↦
          dist (WithLp.toLp 1 (fun i ↦ x (σ i))) (WithLp.toLp 1 (fun i ↦ y (σ i)))) := by
        rw [integral_map]; rfl
    _ = u.integral (fun _ ↦ dist x y) :=
        u.integral_congr_of_mem_support fun σ _ ↦ by
          rw [piLp_one_dist_eq, piLp_one_dist_eq]
          exact Equiv.sum_comp σ (fun j ↦ dist (x j) (y j))
    _ = dist x y := integral_const u (dist x y)

end PermChannel

/-! ### 4. $\ell^1$-Product Tensorization and $K$-Fold i.i.d. Scaling -/

section TensorAndIID

/-- Independent product probability measure `μ ⊗ ν` on `WithLp 1 (X × Y)`. -/
def prodWithLp {X Y : Type*} (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    FiniteProbMeasure (WithLp 1 (X × Y)) :=
  (μ.prod ν).map (WithLp.toLp 1)

/-- Definitional unfolding of `FiniteProbMeasure.prodWithLp`. -/
lemma prodWithLp_def {X Y : Type*} (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    μ.prodWithLp ν = (μ.prod ν).map (WithLp.toLp 1) := by
  rfl

/-- Pointwise evaluation of `μ.prodWithLp ν` at `p : WithLp 1 (X × Y)`. -/
@[simp, grind =]
lemma prodWithLp_apply {X Y : Type*} (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y)
    (p : WithLp 1 (X × Y)) :
    (μ.prodWithLp ν).toFun p = μ.toFun p.fst * ν.toFun p.snd := by
  rw [prodWithLp_def, map_apply_of_injective (μ.prod ν) (WithLp.toLp_injective 1) p.ofLp]
  exact prod_apply μ ν p.ofLp

/-- Fubini expectation formula for `FiniteProbMeasure.prodWithLp`. -/
theorem integral_prodWithLp {X Y : Type*} (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y)
    (f : WithLp 1 (X × Y) → ℝ) :
    (μ.prodWithLp ν).integral f =
      μ.integral (fun x ↦ ν.integral (fun y ↦ f (WithLp.toLp 1 (x, y)))) := by
  rw [prodWithLp_def, integral_map, integral_prod]
  rfl

/-- Additivity of $1$-Wasserstein distance under $\ell^1$-product tensorization:
`dist (μ₁.prodWithLp μ₂) (ν₁.prodWithLp ν₂) = dist μ₁ ν₁ + dist μ₂ ν₂`. -/
theorem dist_prodWithLp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (μ₁ ν₁ : FiniteProbMeasure X) (μ₂ ν₂ : FiniteProbMeasure Y) :
    dist (μ₁.prodWithLp μ₂) (ν₁.prodWithLp ν₂) = dist μ₁ ν₁ + dist μ₂ ν₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π₁, hπ₁, hopt₁⟩ := exists_optimal_coupling μ₁ ν₁
    obtain ⟨π₂, hπ₂, hopt₂⟩ := exists_optimal_coupling μ₂ ν₂
    rcases mem_couplings_iff.1 hπ₁ with ⟨hπ₁_fst, hπ₁_snd⟩
    rcases mem_couplings_iff.1 hπ₂ with ⟨hπ₂_fst, hπ₂_snd⟩
    let φ : (X × X) × (Y × Y) → WithLp 1 (X × Y) × WithLp 1 (X × Y) :=
      fun z ↦ (WithLp.toLp 1 (z.1.1, z.2.1), WithLp.toLp 1 (z.1.2, z.2.2))
    let Γ := (π₁.prod π₂).map φ
    have hΓ : Γ ∈ (μ₁.prodWithLp μ₂).couplings (ν₁.prodWithLp ν₂) := by
      refine mem_couplings_iff.2 ⟨?_, ?_⟩
      · have hcomp : Prod.fst ∘ φ = (WithLp.toLp 1) ∘ Prod.map Prod.fst Prod.fst := rfl
        rw [map_comp, hcomp, ← map_comp, map_prod_map, hπ₁_fst, hπ₂_fst, prodWithLp_def]
      · have hcomp : Prod.snd ∘ φ = (WithLp.toLp 1) ∘ Prod.map Prod.snd Prod.snd := rfl
        rw [map_comp, hcomp, ← map_comp, map_prod_map, hπ₁_snd, hπ₂_snd, prodWithLp_def]
    rw [← hopt₁, ← hopt₂]
    have hcongr : (fun z : WithLp 1 (X × Y) × WithLp 1 (X × Y) ↦ dist z.1 z.2) ∘ φ =
        fun z : (X × X) × (Y × Y) ↦ dist z.1.1 z.1.2 + dist z.2.1 z.2.2 :=
      funext fun z ↦ withLp_one_dist_eq _ _
    calc dist (μ₁.prodWithLp μ₂) (ν₁.prodWithLp ν₂)
        ≤ Γ.integral (fun z ↦ dist z.1 z.2) := dist_le_of_mem_couplings hΓ
      _ = (π₁.prod π₂).integral (fun z ↦ dist z.1.1 z.1.2 + dist z.2.1 z.2.2) := by
          rw [integral_map, hcongr]
      _ = π₁.integral (fun a ↦ dist a.1 a.2) + π₂.integral (fun b ↦ dist b.1 b.2) := by
          rw [integral_prod]; simp_rw [integral_add, integral_const]
  · obtain ⟨f₁, g₁, hfg₁, hopt₁⟩ := exists_optimal_obs μ₁ ν₁
    obtain ⟨f₂, g₂, hfg₂, hopt₂⟩ := exists_optimal_obs μ₂ ν₂
    let F : WithLp 1 (X × Y) → ℝ := fun z ↦ f₁ z.fst + f₂ z.snd
    let G : WithLp 1 (X × Y) → ℝ := fun w ↦ g₁ w.fst + g₂ w.snd
    have hFG : ∀ z w : WithLp 1 (X × Y), F z + G w ≤ dist z w := fun z w ↦ by
      rw [withLp_one_dist_eq]; linarith [hfg₁ z.fst w.fst, hfg₂ z.snd w.snd]
    have hμF : (μ₁.prodWithLp μ₂).integral F = μ₁.integral f₁ + μ₂.integral f₂ := by
      rw [integral_prodWithLp]
      simp_rw [F, WithLp.toLp_fst, WithLp.toLp_snd, integral_add, integral_const]
    have hνG : (ν₁.prodWithLp ν₂).integral G = ν₁.integral g₁ + ν₂.integral g₂ := by
      rw [integral_prodWithLp]
      simp_rw [G, WithLp.toLp_fst, WithLp.toLp_snd, integral_add, integral_const]
    linarith [integral_add_integral_le_dist (μ₁.prodWithLp μ₂) (ν₁.prodWithLp ν₂) F G hFG]

/-- The product-distribution map `(μ, ν) ↦ μ.prodWithLp ν` is an isometry from
`WithLp 1 (FiniteProbMeasure X × FiniteProbMeasure Y)` into
`FiniteProbMeasure (WithLp 1 (X × Y))`. -/
theorem isometry_prodWithLp (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    Isometry (fun p : WithLp 1 (FiniteProbMeasure X × FiniteProbMeasure Y) ↦
      p.fst.prodWithLp p.snd) :=
  Isometry.of_dist_eq fun p q ↦ by
    rw [withLp_one_dist_eq]
    exact dist_prodWithLp p.fst q.fst p.snd q.snd

/-- Independent `K`-fold product measure `μ^⊗K` on `PiLp 1 (fun _ : Fin K ↦ X)`. -/
def piFinLp {X : Type*} (K : ℕ) (μ : FiniteProbMeasure X) :
    FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) :=
  (piFin (fun _ : Fin K ↦ μ)).map (WithLp.toLp 1)

/-- Definitional unfolding of `FiniteProbMeasure.piFinLp`. -/
lemma piFinLp_def {X : Type*} (K : ℕ) (μ : FiniteProbMeasure X) :
    piFinLp K μ = (piFin (fun _ : Fin K ↦ μ)).map (WithLp.toLp 1) := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.piFinLp K μ` at `x : PiLp 1 (fun _ : Fin K ↦ X)`. -/
@[simp, grind =]
lemma piFinLp_apply {X : Type*} (K : ℕ) (μ : FiniteProbMeasure X)
    (x : PiLp 1 (fun _ : Fin K ↦ X)) :
    (piFinLp K μ).toFun x = ∏ i : Fin K, μ.toFun (x i) := by
  rw [piFinLp_def, map_apply_of_injective (piFin (fun _ : Fin K ↦ μ)) (WithLp.toLp_injective 1)
    x.ofLp, piFin_apply]

private lemma map_appendPiLpEquiv_prodWithLp {X : Type*} [MetricSpace X] (K L : ℕ)
    (μ : FiniteProbMeasure X) :
    ((μ.piFinLp K).prodWithLp (μ.piFinLp L)).map (appendPiLpEquiv X K L) =
      μ.piFinLp (K + L) := by
  ext z
  obtain ⟨p, rfl⟩ := (appendPiLpEquiv X K L).surjective z
  rw [map_apply_of_injective ((μ.piFinLp K).prodWithLp (μ.piFinLp L))
    (appendPiLpEquiv X K L).injective p, prodWithLp_apply,
    piFinLp_apply, piFinLp_apply, piFinLp_apply]
  simpa using (Fin.prod_univ_add (fun k ↦ μ.toFun (Fin.append p.fst p.snd k))).symm

private def finOnePiLpEquiv (X : Type*) [PseudoMetricSpace X] :
    X ≃ᵢ PiLp 1 (fun _ : Fin 1 ↦ X) where
  toFun x := WithLp.toLp 1 (fun _ ↦ x)
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by rw [piLp_one_dist_eq]; simp

private lemma map_finOnePiLpEquiv {X : Type*} [PseudoMetricSpace X] (μ : FiniteProbMeasure X) :
    μ.map (finOnePiLpEquiv X) = μ.piFinLp 1 := by
  ext y
  obtain ⟨x, rfl⟩ := (finOnePiLpEquiv X).surjective y
  rw [map_apply_of_injective μ (finOnePiLpEquiv X).injective, piFinLp_apply]
  simp [finOnePiLpEquiv]

/-- Linear i.i.d. scaling of $1$-Wasserstein distance:
`dist (μ.piFinLp K) (ν.piFinLp K) = K * dist μ ν`. -/
theorem dist_piFinLp {X : Type*} [MetricSpace X] (K : ℕ) (μ ν : FiniteProbMeasure X) :
    dist (μ.piFinLp K) (ν.piFinLp K) = K * dist μ ν := by
  induction K with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ dist_nonneg
    have hzero : ∀ p : PiLp 1 (fun _ : Fin 0 ↦ X) × PiLp 1 (fun _ : Fin 0 ↦ X),
        dist p.1 p.2 = 0 := fun p ↦ by rw [piLp_one_dist_eq]; simp
    calc dist (μ.piFinLp 0) (ν.piFinLp 0)
        ≤ ((μ.piFinLp 0).prod (ν.piFinLp 0)).integral (fun p ↦ dist p.1 p.2) :=
          dist_le_of_mem_couplings ((μ.piFinLp 0).prod_mem_couplings (ν.piFinLp 0))
      _ = ((μ.piFinLp 0).prod (ν.piFinLp 0)).integral (fun _ ↦ 0) := by simp_rw [hzero]
      _ = 0 := integral_const _ 0
  | succ K ih =>
    have hmap : dist (μ.piFinLp (K + 1)) (ν.piFinLp (K + 1)) =
        dist ((μ.piFinLp K).prodWithLp (μ.piFinLp 1))
          ((ν.piFinLp K).prodWithLp (ν.piFinLp 1)) := by
      rw [← map_appendPiLpEquiv_prodWithLp K 1 μ, ← map_appendPiLpEquiv_prodWithLp K 1 ν]
      exact (isometry_map (appendPiLpEquiv X K 1).isometry).dist_eq _ _
    have hprod := dist_prodWithLp (μ.piFinLp K) (ν.piFinLp K) (μ.piFinLp 1) (ν.piFinLp 1)
    have hone : dist (μ.piFinLp 1) (ν.piFinLp 1) = dist μ ν := by
      rw [← map_finOnePiLpEquiv μ, ← map_finOnePiLpEquiv ν]
      exact (isometry_map (finOnePiLpEquiv X).isometry).dist_eq μ ν
    rw [hmap, hprod, ih, hone, Nat.cast_add, Nat.cast_one]
    ring

/-- The `K`-fold i.i.d. product map `μ ↦ μ.piFinLp K` is `K`-Lipschitz for the $1$-Wasserstein
metric. -/
theorem lipschitzWith_piFinLp {X : Type*} [MetricSpace X] (K : ℕ) :
    LipschitzWith K (piFinLp (X := X) K) :=
  LipschitzWith.of_dist_le_mul fun μ ν ↦ by rw [dist_piFinLp]; simp

end TensorAndIID

/-! ### 5. Maximal Coupling, Discrete Metric Identity, Diameter Bounds, and Sharpness -/

section TotalVariationComparison

private def tvdOptimalWeight {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) (p : X × X) : ℝ :=
  (if p.1 = p.2 then min (μ.toFun p.1) (ν.toFun p.1) else 0) +
    if μ.tvDist ν = 0 then 0
    else max (μ.toFun p.1 - ν.toFun p.1) 0 * max (ν.toFun p.2 - μ.toFun p.2) 0 / μ.tvDist ν

private lemma tvdOptimalWeight_comm {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) (x y : X) :
    tvdOptimalWeight μ ν (x, y) = tvdOptimalWeight ν μ (y, x) := by
  simp only [tvdOptimalWeight, tvDist_comm ν μ, eq_comm (a := x), min_comm (μ.toFun _), mul_comm]
  split_ifs with h <;> simp [h]

private lemma tvdOptimalWeight_nonneg {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) (p : X × X) :
    0 ≤ tvdOptimalWeight μ ν p := by
  refine add_nonneg ?_ ?_ <;> split_ifs
  · exact le_min (μ.nonneg p.1) (ν.nonneg p.1)
  · exact le_rfl
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (μ.tvDist_nonneg ν)

private lemma tvdOptimalWeight_mem_support {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) (p : X × X) (hp : tvdOptimalWeight μ ν p ≠ 0) :
    p ∈ (μ.support ∪ ν.support) ×ˢ (μ.support ∪ ν.support) := by
  by_contra hnot
  rw [Finset.mem_product, not_and_or, Finset.mem_union, Finset.mem_union, not_or, not_or] at hnot
  apply hp
  simp only [tvdOptimalWeight]
  rcases hnot with ⟨h1μ, h1ν⟩ | ⟨h2μ, h2ν⟩
  · simp [(μ.notMem_support_iff p.1).1 h1μ, (ν.notMem_support_iff p.1).1 h1ν]
  · have h1 := (μ.notMem_support_iff p.2).1 h2μ
    have h2 := (ν.notMem_support_iff p.2).1 h2ν
    by_cases h12 : p.1 = p.2
    · rw [← h12] at h1 h2; simp [h1, h2]
    · simp [h12, h1, h2]

private lemma sum_tvdOptimalWeight_row {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) {s : Finset X} (hs : μ.support ∪ ν.support ⊆ s) (x : X) :
    ∑ y ∈ s, tvdOptimalWeight μ ν (x, y) = μ.toFun x := by
  simp only [tvdOptimalWeight, Finset.sum_add_distrib]
  have hdiag : ∀ c : ℝ, (∑ y ∈ s, if x = y then c else 0) = if x ∈ s then c else 0 := fun c ↦ by
    simp_rw [eq_comm (a := x)]
    exact Finset.sum_ite_eq' s x (fun _ ↦ c)
  by_cases hd0 : μ.tvDist ν = 0
  · have hμν : μ = ν := (tvDist_eq_zero_iff μ ν).1 hd0
    subst hμν
    simp only [hd0, ↓reduceIte, Finset.sum_const_zero, add_zero, min_self]
    rw [hdiag (μ.toFun x)]
    by_cases hx : x ∈ s
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hx h)]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hx)]
      exact ((μ.notMem_support_iff x).1 (fun h ↦ hx (hs (Finset.mem_union_left _ h)))).symm
  · simp only [hd0, ↓reduceIte]
    have hoff : ∑ y ∈ s, max (μ.toFun x - ν.toFun x) 0 * max (ν.toFun y - μ.toFun y) 0 /
        μ.tvDist ν = max (μ.toFun x - ν.toFun x) 0 := by
      simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
      have hsum_neg : ∑ y ∈ s, max (ν.toFun y - μ.toFun y) 0 = μ.tvDist ν := by
        rw [tvDist_eq_sum_neg_diff]
        exact (Finset.sum_subset (Finset.subset_union_right.trans hs) fun y _ hy ↦ by
          rw [(ν.notMem_support_iff y).1 hy, zero_sub,
            max_eq_right (neg_nonpos.2 (μ.nonneg y))]).symm
      rw [hsum_neg, div_self hd0, mul_one]
    rw [hdiag (min (μ.toFun x) (ν.toFun x)), hoff]
    by_cases hx : x ∈ s
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hx h)]
      rcases le_total (μ.toFun x) (ν.toFun x) with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring
    · simp [hx, (μ.notMem_support_iff x).1 (fun h ↦ hx (hs (Finset.mem_union_left _ h))),
        (ν.notMem_support_iff x).1 (fun h ↦ hx (hs (Finset.mem_union_right _ h)))]

private lemma sum_tvdOptimalWeight_col {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) {s : Finset X} (hs : μ.support ∪ ν.support ⊆ s) (y : X) :
    ∑ x ∈ s, tvdOptimalWeight μ ν (x, y) = ν.toFun y := by
  have hc : ∑ x ∈ s, tvdOptimalWeight μ ν (x, y) = ∑ x ∈ s, tvdOptimalWeight ν μ (y, x) :=
    Finset.sum_congr rfl fun x _ ↦ tvdOptimalWeight_comm μ ν x y
  rw [hc]
  exact sum_tvdOptimalWeight_row ν μ (Finset.union_comm μ.support ν.support ▸ hs) y

private def tvdOptimalCouplingAux {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) : FiniteProbMeasure (X × X) where
  toFun := Finsupp.onFinset ((μ.support ∪ ν.support) ×ˢ (μ.support ∪ ν.support))
    (tvdOptimalWeight μ ν) (tvdOptimalWeight_mem_support μ ν)
  nonneg := tvdOptimalWeight_nonneg μ ν
  sum_eq_one := by
    change (Finsupp.onFinset ((μ.support ∪ ν.support) ×ˢ (μ.support ∪ ν.support))
      (tvdOptimalWeight μ ν) _).sum (fun _ a ↦ a) = 1
    rw [Finsupp.onFinset_sum _ (fun _ ↦ rfl), Finset.sum_product]
    have hrow : ∑ x ∈ μ.support ∪ ν.support, ∑ y ∈ μ.support ∪ ν.support,
        tvdOptimalWeight μ ν (x, y) = ∑ x ∈ μ.support ∪ ν.support, μ.toFun x :=
      Finset.sum_congr rfl fun x _ ↦ sum_tvdOptimalWeight_row μ ν (Finset.Subset.refl _) x
    rw [hrow, μ.sum_eq_one_of_support_subset Finset.subset_union_left]

private lemma tvdOptimalCouplingAux_apply {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) (p : X × X) :
    (tvdOptimalCouplingAux μ ν).toFun p = tvdOptimalWeight μ ν p :=
  Finsupp.onFinset_apply (hf := tvdOptimalWeight_mem_support μ ν)

private lemma tvdOptimalCouplingAux_congr {X : Type*} (d₁ d₂ : DecidableEq X)
    (μ ν : FiniteProbMeasure X) :
    @tvdOptimalCouplingAux X d₁ μ ν = @tvdOptimalCouplingAux X d₂ μ ν := by
  obtain rfl := Subsingleton.elim d₁ d₂
  rfl

/-- Explicit maximal coupling `π* ∈ μ.couplings ν` attaining off-diagonal mass `μ.tvDist ν`. -/
def tvdOptimalCoupling {X : Type*} (μ ν : FiniteProbMeasure X) : FiniteProbMeasure (X × X) :=
  @tvdOptimalCouplingAux X (Classical.decEq X) μ ν

/-- Pointwise evaluation of `FiniteProbMeasure.tvdOptimalCoupling μ ν` at `p : X × X`. -/
@[simp, grind =]
lemma tvdOptimalCoupling_apply {X : Type*} [DecidableEq X] (μ ν : FiniteProbMeasure X)
    (p : X × X) :
    (μ.tvdOptimalCoupling ν).toFun p =
      (if p.1 = p.2 then min (μ.toFun p.1) (ν.toFun p.1) else 0) +
        if μ.tvDist ν = 0 then 0
        else max (μ.toFun p.1 - ν.toFun p.1) 0 * max (ν.toFun p.2 - μ.toFun p.2) 0 /
          μ.tvDist ν := by
  rw [tvdOptimalCoupling, tvdOptimalCouplingAux_congr (Classical.decEq X) ‹_› μ ν,
    tvdOptimalCouplingAux_apply, tvdOptimalWeight]

/-- `FiniteProbMeasure.tvdOptimalCoupling μ ν` belongs to `μ.couplings ν`. -/
theorem tvdOptimalCoupling_mem_couplings {X : Type*} (μ ν : FiniteProbMeasure X) :
    μ.tvdOptimalCoupling ν ∈ μ.couplings ν := by
  classical
  let s := μ.support ∪ ν.support
  have hsub : (μ.tvdOptimalCoupling ν).support ⊆ s ×ˢ s := fun p hp ↦ by
    have h0 := (mem_support_iff _ _).1 hp
    rw [tvdOptimalCoupling_apply] at h0
    exact tvdOptimalWeight_mem_support μ ν p h0
  refine mem_couplings_iff.2 ⟨?_, ?_⟩
  · ext x
    rw [map_apply]
    have hsub_x : ((μ.tvdOptimalCoupling ν).support.filter fun p ↦ p.1 = x) ⊆
        s.image (fun y ↦ (x, y)) := by
      rintro ⟨x', y'⟩ hp
      rcases Finset.mem_filter.1 hp with ⟨hp_supp, rfl⟩
      exact Finset.mem_image.2 ⟨y', (Finset.mem_product.1 (hsub hp_supp)).2, rfl⟩
    have hc : ∑ y ∈ s, (μ.tvdOptimalCoupling ν).toFun (x, y) =
        ∑ y ∈ s, tvdOptimalWeight μ ν (x, y) :=
      Finset.sum_congr rfl fun y _ ↦ tvdOptimalCoupling_apply μ ν (x, y)
    rw [Finset.sum_subset hsub_x (fun p hp hnot ↦ by
      rcases Finset.mem_image.1 hp with ⟨y, _, rfl⟩
      exact (notMem_support_iff _ _).1 (fun hsupp ↦ hnot (Finset.mem_filter.2 ⟨hsupp, rfl⟩))),
      Finset.sum_image (fun y₁ _ y₂ _ h ↦ (Prod.mk.inj h).2), hc]
    exact sum_tvdOptimalWeight_row μ ν (Finset.Subset.refl s) x
  · ext y
    rw [map_apply]
    have hsub_y : ((μ.tvdOptimalCoupling ν).support.filter fun p ↦ p.2 = y) ⊆
        s.image (fun x ↦ (x, y)) := by
      rintro ⟨x', y'⟩ hp
      rcases Finset.mem_filter.1 hp with ⟨hp_supp, rfl⟩
      exact Finset.mem_image.2 ⟨x', (Finset.mem_product.1 (hsub hp_supp)).1, rfl⟩
    have hc : ∑ x ∈ s, (μ.tvdOptimalCoupling ν).toFun (x, y) =
        ∑ x ∈ s, tvdOptimalWeight μ ν (x, y) :=
      Finset.sum_congr rfl fun x _ ↦ tvdOptimalCoupling_apply μ ν (x, y)
    rw [Finset.sum_subset hsub_y (fun p hp hnot ↦ by
      rcases Finset.mem_image.1 hp with ⟨x, _, rfl⟩
      exact (notMem_support_iff _ _).1 (fun hsupp ↦ hnot (Finset.mem_filter.2 ⟨hsupp, rfl⟩))),
      Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1), hc]
    exact sum_tvdOptimalWeight_col μ ν (Finset.Subset.refl s) y

private lemma integral_tvdOptimalCoupling_ne {X : Type*} [DecidableEq X]
    (μ ν : FiniteProbMeasure X) :
    (μ.tvdOptimalCoupling ν).integral (fun p ↦ if p.1 = p.2 then (0 : ℝ) else 1) =
      μ.tvDist ν := by
  let s := μ.support ∪ ν.support
  have hsub : (μ.tvdOptimalCoupling ν).support ⊆ s ×ˢ s :=
    (support_subset_prod_of_mem_couplings (tvdOptimalCoupling_mem_couplings μ ν)).trans
      (Finset.product_subset_product Finset.subset_union_left Finset.subset_union_right)
  rw [integral_eq_sum_of_support_subset _ hsub, Finset.sum_product]
  have hrow : ∀ x ∈ s, ∑ y ∈ s, (μ.tvdOptimalCoupling ν).toFun (x, y) *
      (if x = y then (0 : ℝ) else 1) = max (μ.toFun x - ν.toFun x) 0 := fun x hx ↦ by
    have hsplit : ∑ y ∈ s, (μ.tvdOptimalCoupling ν).toFun (x, y) *
        (if x = y then (0 : ℝ) else 1) =
        ∑ y ∈ s, (tvdOptimalWeight μ ν (x, y) -
          (if x = y then min (μ.toFun x) (ν.toFun x) else 0)) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [tvdOptimalCoupling_apply]
        by_cases hxy : x = y
        · subst hxy
          have hzero : max (μ.toFun x - ν.toFun x) 0 * max (ν.toFun x - μ.toFun x) 0 = 0 := by
            rcases le_total (μ.toFun x) (ν.toFun x) with h | h
            · rw [max_eq_right (sub_nonpos.2 h), zero_mul]
            · rw [max_eq_right (sub_nonpos.2 h), mul_zero]
          simp [tvdOptimalWeight, hzero]
        · simp [tvdOptimalWeight, hxy]
    rw [hsplit, Finset.sum_sub_distrib, sum_tvdOptimalWeight_row μ ν (Finset.Subset.refl s) x]
    simp_rw [eq_comm (a := x)]
    rw [Finset.sum_ite_eq' s x (fun _ ↦ min (μ.toFun x) (ν.toFun x)),
      ite_eq_left_iff.2 (fun h ↦ absurd hx h)]
    rcases le_total (μ.toFun x) (ν.toFun x) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.2 h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
  rw [Finset.sum_congr rfl hrow, tvDist_eq_sum_pos_diff]
  exact (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
    rw [(μ.notMem_support_iff x).1 hx, zero_sub,
      max_eq_right (neg_nonpos.2 (ν.nonneg x))]).symm

/-- On any metric space equipped with the `{0, 1}`-valued discrete metric, total variation distance
coincides with the $1$-Wasserstein metric `dist μ ν`. -/
theorem tvDist_eq_dist_of_discrete_metric {X : Type*} [MetricSpace X] [DecidableEq X]
    (hdisc : ∀ x y : X, dist x y = if x = y then 0 else 1) (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν = dist μ ν := by
  refine le_antisymm ?_ ?_
  · let q : X → ℝ := fun x ↦ if ν.toFun x < μ.toFun x then 1 else 0
    have hq : LipschitzWith 1 q := LipschitzWith.mk_one fun x y ↦ by
      rw [Real.dist_eq, hdisc x y]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte, q]; split_ifs <;> norm_num
    have hbound := abs_integral_sub_le_dist μ ν hq
    let s := μ.support ∪ ν.support
    have hdiff : μ.integral q - ν.integral q = μ.tvDist ν := by
      have h1 : ∑ x ∈ s, (μ.toFun x * q x - ν.toFun x * q x) =
          ∑ x ∈ s, max (μ.toFun x - ν.toFun x) 0 :=
        Finset.sum_congr rfl fun x _ ↦ by
          simp only [q]; split_ifs with hlt
          · rw [max_eq_left (sub_nonneg.2 hlt.le)]; ring
          · rw [max_eq_right (sub_nonpos.2 (not_lt.1 hlt))]; ring
      rw [μ.integral_eq_sum_of_support_subset Finset.subset_union_left,
        ν.integral_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_sub_distrib,
        tvDist_eq_sum_pos_diff, h1]
      exact (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
        rw [(μ.notMem_support_iff x).1 hx, zero_sub,
          max_eq_right (neg_nonpos.2 (ν.nonneg x))]).symm
    rw [hdiff, abs_of_nonneg (μ.tvDist_nonneg ν)] at hbound
    exact hbound
  · calc dist μ ν ≤ (μ.tvdOptimalCoupling ν).integral (fun p ↦ dist p.1 p.2) :=
          dist_le_of_mem_couplings (tvdOptimalCoupling_mem_couplings μ ν)
      _ = (μ.tvdOptimalCoupling ν).integral (fun p ↦ if p.1 = p.2 then (0 : ℝ) else 1) :=
          (μ.tvdOptimalCoupling ν).integral_congr_of_mem_support fun p _ ↦ hdisc p.1 p.2
      _ = μ.tvDist ν := integral_tvdOptimalCoupling_ne μ ν

/-- Total variation distance on any type `X` equals the $1$-Wasserstein distance of pushforwards
into `BMetric.DiscreteMetric X`. -/
theorem tvDist_eq_dist_discreteMetric {X : Type*} (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν =
      dist (μ.map BMetric.DiscreteMetric.toDiscrete)
        (ν.map BMetric.DiscreteMetric.toDiscrete) := by
  classical
  let ι : X ≃ BMetric.DiscreteMetric X := BMetric.DiscreteMetric.toDiscrete
  have htv : (μ.map ι).tvDist (ν.map ι) = μ.tvDist ν := by
    rw [tvDist_eq_sum_pos_diff, tvDist_eq_sum_pos_diff, support_map,
      Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_apply_of_injective μ ι.injective, map_apply_of_injective ν ι.injective]
  have hdisc : ∀ x y : BMetric.DiscreteMetric X, dist x y = if x = y then 0 else 1 := fun x y ↦ by
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy,
        BMetric.discreteDist_of_ne (BMetric.DiscreteMetric.toDiscrete.symm.injective.ne hxy)]
  rw [← htv]
  exact tvDist_eq_dist_of_discrete_metric hdisc (μ.map ι) (ν.map ι)

/-- Maximum pairwise distance `max_{x ∈ supp(μ), y ∈ supp(ν)} dist x y` between the supports of
`μ` and `ν`. -/
def supportMaxDist {X : Type*} [PseudoMetricSpace X] (μ ν : FiniteProbMeasure X) : ℝ :=
  (μ.support ×ˢ ν.support).sup' (μ.support_nonempty.product ν.support_nonempty)
    (fun p ↦ dist p.1 p.2)

/-- Definitional unfolding of `FiniteProbMeasure.supportMaxDist`. -/
lemma supportMaxDist_def {X : Type*} [PseudoMetricSpace X] (μ ν : FiniteProbMeasure X) :
    μ.supportMaxDist ν =
      (μ.support ×ˢ ν.support).sup' (μ.support_nonempty.product ν.support_nonempty)
        (fun p ↦ dist p.1 p.2) := by
  rfl

/-- Diameter-weighted total variation upper bound: if `dist x y ≤ D` for all `x ∈ μ.support` and
`y ∈ ν.support`, then `dist μ ν ≤ D * μ.tvDist ν`. -/
theorem dist_le_of_forall_dist_le_mul_tvDist {X : Type*} [MetricSpace X]
    (μ ν : FiniteProbMeasure X) (D : ℝ)
    (hD : ∀ x ∈ μ.support, ∀ y ∈ ν.support, dist x y ≤ D) :
    dist μ ν ≤ D * μ.tvDist ν := by
  classical
  let π := μ.tvdOptimalCoupling ν
  have hπ : π ∈ μ.couplings ν := tvdOptimalCoupling_mem_couplings μ ν
  have hsub : π.support ⊆ μ.support ×ˢ ν.support := support_subset_prod_of_mem_couplings hπ
  calc dist μ ν ≤ π.integral (fun p ↦ dist p.1 p.2) := dist_le_of_mem_couplings hπ
    _ ≤ π.integral (fun p ↦ D * (if p.1 = p.2 then (0 : ℝ) else 1)) := by
        refine π.integral_mono_of_mem_support fun p hp ↦ ?_
        have hp' := Finset.mem_product.1 (hsub hp)
        by_cases h12 : p.1 = p.2
        · simp [h12]
        · simp only [h12, ↓reduceIte, mul_one]; exact hD p.1 hp'.1 p.2 hp'.2
    _ = D * π.integral (fun p ↦ if p.1 = p.2 then (0 : ℝ) else 1) := π.integral_smul D _
    _ = D * μ.tvDist ν := by rw [integral_tvdOptimalCoupling_ne μ ν]

/-- Support-diameter total variation bound: `dist μ ν ≤ μ.supportMaxDist ν * μ.tvDist ν`. -/
theorem dist_le_supportMaxDist_mul_tvDist {X : Type*} [MetricSpace X]
    (μ ν : FiniteProbMeasure X) :
    dist μ ν ≤ μ.supportMaxDist ν * μ.tvDist ν :=
  dist_le_of_forall_dist_le_mul_tvDist μ ν (μ.supportMaxDist ν) fun x hx y hy ↦
    le_of_le_of_eq (Finset.le_sup' (b := (x, y)) (fun p : X × X ↦ dist p.1 p.2)
      (Finset.mem_product.2 ⟨hx, hy⟩)) rfl

/-- Exact $1$-Wasserstein distance on `ℝ` between `(1 - t) δ_a + t δ_b` and `δ_a`, demonstrating
sharpness of `dist_convexComb_le`. -/
theorem dist_convexComb_dirac_real {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℝ) :
    dist ((dirac a).convexComb (dirac b) ht0 ht1) (dirac a) = t * |b - a| := by
  rw [dist_dirac_right, integral_convexComb, integral_dirac, integral_dirac, dist_self,
    Real.dist_eq]
  ring

/-- Concrete separation on `ℕ` showing total variation distance (`1`) is strictly smaller than the
$1$-Wasserstein distance (`2`) between `dirac 0` and `dirac 2` when cross-support diameter exceeds
`1`. -/
theorem tvDist_lt_dist_dirac_two_nat :
    (dirac (0 : ℕ)).tvDist (dirac 2) < dist (dirac (0 : ℕ)) (dirac 2) := by
  rw [tvDist_dirac_of_ne (by decide : (0 : ℕ) ≠ 2), dist_dirac_dirac, Nat.dist_eq]
  norm_num

end TotalVariationComparison

end FiniteProbMeasure
end OptimalTransport
