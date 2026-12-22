module

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.InnerProduct
public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.HodgeStar

/-!
# Self-Dual and Anti-Self-Dual Splittings of Bi-Forms and Double Forms

In an even middle degree `r + r = Module.finrank ℝ V` on an oriented finite-dimensional real inner
product space `(V, oV)`, `oV.hodgeStar hrr` is an isometric involution on `⋀[ℝ]^r V`, splitting it
orthogonally into `+1` and `-1` eigenspaces via `Orientation.selfDualPart` and
`Orientation.antiSelfDualPart`. Tensoring with `⋀[ℝ]^s W` yields the one-sided splittings
`BiForm.posLeftPart`, `BiForm.negLeftPart`, `BiForm.posRightPart`, `BiForm.negRightPart` and the
four-way orthogonal decomposition `T = T⁺₊ + T⁺₋ + T⁻₊ + T⁻₋`, together with Parseval and
wedge-square identities. On diagonal double forms `DoubleForm ℝ V r r`, factor transposition swaps
`T⁺₋` and `T⁻₊`, yielding Thorpe-type symmetries and wedge-square rigidity for curvature
structures.

## References

* Brian Klatt, *A Generalization of Thorpe's Inequality*, arXiv:2106.13848 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module exteriorPower
open scoped TensorProduct RealInnerProductSpace

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_add_of_inner_eq_zero {a b : E} (h : ⟪a, b⟫ = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hba : ⟪b, a⟫ = 0 := by rwa [real_inner_comm]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, h, hba, add_zero,
    zero_add]

private lemma eq_zero_of_add_inner_eq_zero {a b : E} (hsum : a + b = 0) (horth : ⟪a, b⟫ = 0) :
    a = 0 ∧ b = 0 := by
  have hsq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
    rw [← norm_sq_add_of_inner_eq_zero horth, hsum, norm_zero, sq, mul_zero]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖])),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))⟩

private lemma inner_four_orth {a b c d : E} (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0)
    (had : ⟪a, d⟫ = 0) (hbc : ⟪b, c⟫ = 0) (hbd : ⟪b, d⟫ = 0) (hcd : ⟪c, d⟫ = 0) :
    ‖a + b + c + d‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  have h1 : ⟪a + b, c + d⟫ = 0 := by simp [inner_add_left, inner_add_right, hac, had, hbc, hbd]
  rw [add_assoc (a + b) c d, norm_sq_add_of_inner_eq_zero h1,
    norm_sq_add_of_inner_eq_zero hab, norm_sq_add_of_inner_eq_zero hcd]; ring

private lemma inner_four_orth_sub {a b c d : E} (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0)
    (had : ⟪a, d⟫ = 0) (hbc : ⟪b, c⟫ = 0) (hbd : ⟪b, d⟫ = 0) (hcd : ⟪c, d⟫ = 0) :
    ⟪a + b + c + d, a - b - c + d⟫ = ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  have sym : ∀ {u v : E}, ⟪u, v⟫ = 0 → ⟪v, u⟫ = 0 := fun h ↦ by rwa [real_inner_comm]
  simp only [inner_add_left, inner_add_right, inner_sub_right, hab, hac, had, hbc, hbd, hcd,
    sym hab, sym hac, sym had, sym hbc, sym hbd, sym hcd, real_inner_self_eq_norm_sq]; ring

private lemma four_way_eq_self_iff {a b c d T S : E} (hT : a + b + c + d = T)
    (hS : S = a - b - c + d) (hbc : ⟪b, c⟫ = 0) : S = T ↔ b = 0 ∧ c = 0 := by
  refine ⟨fun h ↦ eq_zero_of_add_inner_eq_zero ?_ hbc,
    fun ⟨hb, hc⟩ ↦ by rw [hS, ← hT, hb, hc]; abel⟩
  have : (2 : ℝ) • (b + c) = 0 := by
    have h0 : a + b + c + d - (a - b - c + d) = 0 := by rw [hT, ← hS, h, sub_self]
    rw [← h0]; module
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

private lemma four_way_eq_neg_iff {a b c d T S : E} (hT : a + b + c + d = T)
    (hS : S = a - b - c + d) (had : ⟪a, d⟫ = 0) : S = -T ↔ a = 0 ∧ d = 0 := by
  refine ⟨fun h ↦ eq_zero_of_add_inner_eq_zero ?_ had,
    fun ⟨ha, hd⟩ ↦ by rw [hS, ← hT, ha, hd]; abel⟩
  have : (2 : ℝ) • (a + d) = 0 := by
    have h0 : a + b + c + d + (a - b - c + d) = 0 := by rw [hT, ← hS, h, add_neg_cancel]
    rw [← h0]; module
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

end PrivateHelpers

/-! ### 1. Middle-Degree Self-Dual and Anti-Self-Dual Splitting on Exterior Powers -/

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m)] (oV : Orientation ℝ V (Fin m)) {r : ℕ}
  (hrr : r + r = finrank ℝ V)

/-- The self-dual projection `x ↦ (2⁻¹ : ℝ) • (x + ⋆x)` on `⋀[ℝ]^r V`. -/
def selfDualPart : ⋀[ℝ]^r V →ₗ[ℝ] ⋀[ℝ]^r V :=
  (2⁻¹ : ℝ) • (LinearMap.id + (oV.hodgeStar hrr).toLinearMap)

/-- The anti-self-dual projection `x ↦ (2⁻¹ : ℝ) • (x - ⋆x)` on `⋀[ℝ]^r V`. -/
def antiSelfDualPart : ⋀[ℝ]^r V →ₗ[ℝ] ⋀[ℝ]^r V :=
  (2⁻¹ : ℝ) • (LinearMap.id - (oV.hodgeStar hrr).toLinearMap)

theorem selfDualPart_def :
    oV.selfDualPart hrr = (2⁻¹ : ℝ) • (LinearMap.id + (oV.hodgeStar hrr).toLinearMap) := by rfl

theorem antiSelfDualPart_def :
    oV.antiSelfDualPart hrr =
      (2⁻¹ : ℝ) • (LinearMap.id - (oV.hodgeStar hrr).toLinearMap) := by rfl

theorem selfDualPart_apply (x : ⋀[ℝ]^r V) :
    oV.selfDualPart hrr x = (2⁻¹ : ℝ) • (x + oV.hodgeStar hrr x) := by rfl

theorem antiSelfDualPart_apply (x : ⋀[ℝ]^r V) :
    oV.antiSelfDualPart hrr x = (2⁻¹ : ℝ) • (x - oV.hodgeStar hrr x) := by rfl

/-- Sum of the self-dual and anti-self-dual parts recovers `x`. -/
@[simp] theorem selfDualPart_add_antiSelfDualPart (x : ⋀[ℝ]^r V) :
    oV.selfDualPart hrr x + oV.antiSelfDualPart hrr x = x := by
  rw [selfDualPart_apply, antiSelfDualPart_apply]; module

/-- Difference of the self-dual and anti-self-dual parts equals `oV.hodgeStar hrr x`. -/
theorem selfDualPart_sub_antiSelfDualPart (x : ⋀[ℝ]^r V) :
    oV.selfDualPart hrr x - oV.antiSelfDualPart hrr x = oV.hodgeStar hrr x := by
  rw [selfDualPart_apply, antiSelfDualPart_apply]; module

/-- In an even middle degree, `Orientation.selfDualPart` is fixed by `oV.hodgeStar`. -/
@[simp] theorem hodgeStar_selfDualPart (hr : Even r) (x : ⋀[ℝ]^r V) :
    oV.hodgeStar hrr (oV.selfDualPart hrr x) = oV.selfDualPart hrr x :=
  oV.hodgeStar_smul_add_hodgeStar hr hrr x

/-- In an even middle degree, `Orientation.antiSelfDualPart` is negated by `oV.hodgeStar`. -/
@[simp] theorem hodgeStar_antiSelfDualPart (hr : Even r) (x : ⋀[ℝ]^r V) :
    oV.hodgeStar hrr (oV.antiSelfDualPart hrr x) = -oV.antiSelfDualPart hrr x :=
  oV.hodgeStar_smul_sub_hodgeStar hr hrr x

@[simp] theorem selfDualPart_neg_orientation (x : ⋀[ℝ]^r V) :
    (-oV).selfDualPart hrr x = oV.antiSelfDualPart hrr x := by
  rw [selfDualPart_apply, antiSelfDualPart_apply]; simp [sub_eq_add_neg]

@[simp] theorem antiSelfDualPart_neg_orientation (x : ⋀[ℝ]^r V) :
    (-oV).antiSelfDualPart hrr x = oV.selfDualPart hrr x := by
  rw [← selfDualPart_neg_orientation, neg_neg]

/-- In an even middle degree, the self-dual and anti-self-dual parts are orthogonal. -/
theorem inner_selfDualPart_antiSelfDualPart_eq_zero (hr : Even r) (x y : ⋀[ℝ]^r V) :
    ⟪oV.selfDualPart hrr x, oV.antiSelfDualPart hrr y⟫ = 0 := by
  have h := oV.inner_hodgeStar_hodgeStar hrr (oV.selfDualPart hrr x) (oV.antiSelfDualPart hrr y)
  simp [hr] at h; linarith

/-- Pythagorean identity for the self-dual and anti-self-dual splitting on `⋀[ℝ]^r V`. -/
theorem norm_sq_eq_add_selfDualPart_antiSelfDualPart (hr : Even r) (x : ⋀[ℝ]^r V) :
    ‖x‖ ^ 2 = ‖oV.selfDualPart hrr x‖ ^ 2 + ‖oV.antiSelfDualPart hrr x‖ ^ 2 := by
  conv_lhs => rw [← oV.selfDualPart_add_antiSelfDualPart hrr x]
  exact norm_sq_add_of_inner_eq_zero (oV.inner_selfDualPart_antiSelfDualPart_eq_zero hrr hr x x)

/-- Wedge-square identity on `⋀[ℝ]^r V`: `vol(x ∧ x) = ‖x⁺‖² - ‖x⁻‖²`. -/
theorem volumeEquiv_wedge_self (hr : Even r) (x : ⋀[ℝ]^r V) :
    oV.volumeEquiv
        (LinearEquiv.ofEq (⋀[ℝ]^(r + r) V) (⋀[ℝ]^(finrank ℝ V) V)
          (congrArg (fun d ↦ ⋀[ℝ]^d V) hrr) (exteriorPower.wedge ℝ V r r x x)) =
      ‖oV.selfDualPart hrr x‖ ^ 2 - ‖oV.antiSelfDualPart hrr x‖ ^ 2 := by
  rw [oV.volumeEquiv_ofEq_wedge hrr x x]
  nth_rw 2 [← oV.hodgeStar_hodgeStar_of_even hr hrr x]
  rw [oV.wedgePairing_hodgeStar, ← oV.selfDualPart_sub_antiSelfDualPart]
  nth_rw 1 [← oV.selfDualPart_add_antiSelfDualPart hrr x]
  have h1 := oV.inner_selfDualPart_antiSelfDualPart_eq_zero hrr hr x x
  have h2 : ⟪oV.antiSelfDualPart hrr x, oV.selfDualPart hrr x⟫ = 0 := by rwa [real_inner_comm]
  simp only [inner_add_left, inner_sub_right, h1, h2, real_inner_self_eq_norm_sq]; ring

end Orientation

namespace DifferentialGeometry

namespace BiForm

/-! ### 2. Left Self-Dual and Anti-Self-Dual Splitting on Bi-Forms -/

section LeftSplitting

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m)] [AddCommGroup W] [Module ℝ W]
  (oV : Orientation ℝ V (Fin m)) {r s : ℕ} (hrr : r + r = finrank ℝ V)

/-- Left self-dual projection `T ↦ (2⁻¹ : ℝ) • (T + ⋆₁ T)` on `BiForm ℝ V W r s`. -/
def posLeftPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (2⁻¹ : ℝ) • (LinearMap.id + (hodgeStarLeft oV hrr).toLinearMap)

/-- Left anti-self-dual projection `T ↦ (2⁻¹ : ℝ) • (T - ⋆₁ T)` on `BiForm ℝ V W r s`. -/
def negLeftPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (2⁻¹ : ℝ) • (LinearMap.id - (hodgeStarLeft oV hrr).toLinearMap)

theorem posLeftPart_def : (posLeftPart oV hrr : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (2⁻¹ : ℝ) • (LinearMap.id + (hodgeStarLeft oV hrr).toLinearMap) := by rfl

theorem negLeftPart_def : (negLeftPart oV hrr : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (2⁻¹ : ℝ) • (LinearMap.id - (hodgeStarLeft oV hrr).toLinearMap) := by rfl

theorem posLeftPart_apply (T : BiForm ℝ V W r s) :
    posLeftPart oV hrr T = (2⁻¹ : ℝ) • (T + hodgeStarLeft oV hrr T) := by rfl

theorem negLeftPart_apply (T : BiForm ℝ V W r s) :
    negLeftPart oV hrr T = (2⁻¹ : ℝ) • (T - hodgeStarLeft oV hrr T) := by rfl

@[simp, grind =] theorem posLeftPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    posLeftPart oV hrr (x ⊗ₜ[ℝ] y) = oV.selfDualPart hrr x ⊗ₜ[ℝ] y := by
  rw [posLeftPart_apply, hodgeStarLeft_tmul, oV.selfDualPart_apply, ← TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul']

@[simp, grind =] theorem negLeftPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    negLeftPart oV hrr (x ⊗ₜ[ℝ] y) = oV.antiSelfDualPart hrr x ⊗ₜ[ℝ] y := by
  rw [negLeftPart_apply, hodgeStarLeft_tmul, oV.antiSelfDualPart_apply, ← TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul']

/-- Sum of the left self-dual and anti-self-dual parts recovers `T`. -/
@[simp] theorem posLeftPart_add_negLeftPart (T : BiForm ℝ V W r s) :
    posLeftPart oV hrr T + negLeftPart oV hrr T = T := by
  rw [posLeftPart_apply, negLeftPart_apply]; module

@[simp] theorem hodgeStarLeft_posLeftPart (hr : Even r) (T : BiForm ℝ V W r s) :
    hodgeStarLeft oV hrr (posLeftPart oV hrr T) = posLeftPart oV hrr T := by
  rw [posLeftPart_apply, map_smul, map_add, hodgeStarLeft_hodgeStarLeft_of_even _ hr, add_comm]

@[simp] theorem hodgeStarLeft_negLeftPart (hr : Even r) (T : BiForm ℝ V W r s) :
    hodgeStarLeft oV hrr (negLeftPart oV hrr T) = -negLeftPart oV hrr T := by
  rw [negLeftPart_apply]; simp [hr]; module

@[simp] theorem posLeftPart_idempotent (hr : Even r) (T : BiForm ℝ V W r s) :
    posLeftPart oV hrr (posLeftPart oV hrr T) = posLeftPart oV hrr T := by
  rw [posLeftPart_apply, hodgeStarLeft_posLeftPart oV hrr hr]; module

@[simp] theorem negLeftPart_idempotent (hr : Even r) (T : BiForm ℝ V W r s) :
    negLeftPart oV hrr (negLeftPart oV hrr T) = negLeftPart oV hrr T := by
  rw [negLeftPart_apply, hodgeStarLeft_negLeftPart oV hrr hr]; module

@[simp] theorem posLeftPart_negLeftPart (hr : Even r) (T : BiForm ℝ V W r s) :
    posLeftPart oV hrr (negLeftPart oV hrr T) = 0 := by
  rw [posLeftPart_apply, hodgeStarLeft_negLeftPart oV hrr hr]; module

@[simp] theorem negLeftPart_posLeftPart (hr : Even r) (T : BiForm ℝ V W r s) :
    negLeftPart oV hrr (posLeftPart oV hrr T) = 0 := by
  rw [negLeftPart_apply, hodgeStarLeft_posLeftPart oV hrr hr]; module

@[simp] theorem posLeftPart_neg_orientation (T : BiForm ℝ V W r s) :
    posLeftPart (-oV) hrr T = negLeftPart oV hrr T := by
  rw [posLeftPart_apply, negLeftPart_apply]; simp [sub_eq_add_neg]

@[simp] theorem negLeftPart_neg_orientation (T : BiForm ℝ V W r s) :
    negLeftPart (-oV) hrr T = posLeftPart oV hrr T := by
  rw [← posLeftPart_neg_orientation, neg_neg]

end LeftSplitting

section LeftMetricAndParseval

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {m : ℕ} [Fact (finrank ℝ V = m)] (oV : Orientation ℝ V (Fin m))

/-- Right evaluation intertwines `BiForm.hodgeStarLeft` with `oV.hodgeStar`. -/
theorem evalRight_hodgeStarLeft {r₁ r₂ s : ℕ} (hr : r₁ + r₂ = finrank ℝ V)
    (T : BiForm ℝ V W r₁ s) (w : Fin s → W) :
    (hodgeStarLeft oV hr T).evalRight w = oV.hodgeStar hr (T.evalRight w) := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add T₁ T₂ h₁ h₂ => simp only [map_add, evalRight_add, h₁, h₂]

variable {r s : ℕ} (hrr : r + r = finrank ℝ V)

private lemma inner_eq_zero_of_hodgeStarLeft_eq {A B : BiForm ℝ V W r s}
    (hA : hodgeStarLeft oV hrr A = A) (hB : hodgeStarLeft oV hrr B = -B) : ⟪A, B⟫ = 0 := by
  have h := inner_hodgeStarLeft_hodgeStarLeft oV hrr A B
  rw [hA, hB, inner_neg_right] at h; linarith

/-- The left self-dual and anti-self-dual parts are orthogonal in `BiForm ℝ V W r s`. -/
theorem inner_posLeftPart_negLeftPart (hr : Even r) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪posLeftPart oV hrr T₁, negLeftPart oV hrr T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarLeft_eq oV hrr (by simp [hr]) (by simp [hr])

/-- Pythagorean identity for the left self-dual and anti-self-dual splitting on bi-forms. -/
theorem norm_sq_eq_add_posNegLeft (hr : Even r) (T : BiForm ℝ V W r s) :
    ‖T‖ ^ 2 = ‖posLeftPart oV hrr T‖ ^ 2 + ‖negLeftPart oV hrr T‖ ^ 2 := by
  conv_lhs => rw [← posLeftPart_add_negLeftPart oV hrr T]
  exact norm_sq_add_of_inner_eq_zero (inner_posLeftPart_negLeftPart oV hrr hr T T)

/-- Right evaluation intertwines `BiForm.posLeftPart` with `Orientation.selfDualPart`. -/
theorem evalRight_posLeftPart (T : BiForm ℝ V W r s) (w : Fin s → W) :
    (posLeftPart oV hrr T).evalRight w = oV.selfDualPart hrr (T.evalRight w) := by
  rw [posLeftPart_apply, evalRight_smul, evalRight_add, evalRight_hodgeStarLeft,
    oV.selfDualPart_apply]

/-- Right evaluation intertwines `BiForm.negLeftPart` with `Orientation.antiSelfDualPart`. -/
theorem evalRight_negLeftPart (T : BiForm ℝ V W r s) (w : Fin s → W) :
    (negLeftPart oV hrr T).evalRight w = oV.antiSelfDualPart hrr (T.evalRight w) := by
  rw [negLeftPart_apply, evalRight_smul, evalRight_sub, evalRight_hodgeStarLeft,
    oV.antiSelfDualPart_apply]

/-- Parseval wedge-square identity over an orthonormal basis `b` of `W`. -/
theorem sum_volumeEquiv_wedge_evalRight {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ W) (hr : Even r) (T : BiForm ℝ V W r s) :
    ∑ k : Set.powersetCard ι s,
        oV.volumeEquiv
          (LinearEquiv.ofEq (⋀[ℝ]^(r + r) V) (⋀[ℝ]^(finrank ℝ V) V)
            (congrArg (fun d ↦ ⋀[ℝ]^d V) hrr)
            (exteriorPower.wedge ℝ V r r
              (T.evalRight (b ∘ Set.powersetCard.ofFinEmbEquiv.symm k))
              (T.evalRight (b ∘ Set.powersetCard.ofFinEmbEquiv.symm k)))) =
      ‖posLeftPart oV hrr T‖ ^ 2 - ‖negLeftPart oV hrr T‖ ^ 2 := by
  simp_rw [oV.volumeEquiv_wedge_self hrr hr, ← evalRight_posLeftPart oV hrr,
    ← evalRight_negLeftPart oV hrr, Finset.sum_sub_distrib, ← real_inner_self_eq_norm_sq]
  rw [← inner_eq_sum_inner_evalRight b (posLeftPart oV hrr T) (posLeftPart oV hrr T),
    ← inner_eq_sum_inner_evalRight b (negLeftPart oV hrr T) (negLeftPart oV hrr T)]

end LeftMetricAndParseval

/-! ### 3. Right Self-Dual and Anti-Self-Dual Splitting on Bi-Forms -/

section RightSplitting

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)] (oW : Orientation ℝ W (Fin n)) {r s : ℕ}
  (hss : s + s = finrank ℝ W)

/-- Right self-dual projection `T ↦ (2⁻¹ : ℝ) • (T + ⋆₂ T)` on `BiForm ℝ V W r s`. -/
def posRightPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (2⁻¹ : ℝ) • (LinearMap.id + (hodgeStarRight oW hss).toLinearMap)

/-- Right anti-self-dual projection `T ↦ (2⁻¹ : ℝ) • (T - ⋆₂ T)` on `BiForm ℝ V W r s`. -/
def negRightPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (2⁻¹ : ℝ) • (LinearMap.id - (hodgeStarRight oW hss).toLinearMap)

theorem posRightPart_def : (posRightPart oW hss : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (2⁻¹ : ℝ) • (LinearMap.id + (hodgeStarRight oW hss).toLinearMap) := by rfl

theorem negRightPart_def : (negRightPart oW hss : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (2⁻¹ : ℝ) • (LinearMap.id - (hodgeStarRight oW hss).toLinearMap) := by rfl

theorem posRightPart_apply (T : BiForm ℝ V W r s) :
    posRightPart oW hss T = (2⁻¹ : ℝ) • (T + hodgeStarRight oW hss T) := by rfl

theorem negRightPart_apply (T : BiForm ℝ V W r s) :
    negRightPart oW hss T = (2⁻¹ : ℝ) • (T - hodgeStarRight oW hss T) := by rfl

@[simp, grind =] theorem posRightPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    posRightPart oW hss (x ⊗ₜ[ℝ] y) = x ⊗ₜ[ℝ] oW.selfDualPart hss y := by
  rw [posRightPart_apply, hodgeStarRight_tmul, oW.selfDualPart_apply, ← TensorProduct.tmul_add,
    ← TensorProduct.tmul_smul]

@[simp, grind =] theorem negRightPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    negRightPart oW hss (x ⊗ₜ[ℝ] y) = x ⊗ₜ[ℝ] oW.antiSelfDualPart hss y := by
  rw [negRightPart_apply, hodgeStarRight_tmul, oW.antiSelfDualPart_apply,
    ← TensorProduct.tmul_sub, ← TensorProduct.tmul_smul]

/-- Sum of the right self-dual and anti-self-dual parts recovers `T`. -/
@[simp] theorem posRightPart_add_negRightPart (T : BiForm ℝ V W r s) :
    posRightPart oW hss T + negRightPart oW hss T = T := by
  rw [posRightPart_apply, negRightPart_apply]; module

@[simp] theorem hodgeStarRight_posRightPart (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (posRightPart oW hss T) = posRightPart oW hss T := by
  rw [posRightPart_apply, map_smul, map_add, hodgeStarRight_hodgeStarRight_of_even _ hs,
    add_comm]

@[simp] theorem hodgeStarRight_negRightPart (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (negRightPart oW hss T) = -negRightPart oW hss T := by
  rw [negRightPart_apply]; simp [hs]; module

@[simp] theorem posRightPart_idempotent (hs : Even s) (T : BiForm ℝ V W r s) :
    posRightPart oW hss (posRightPart oW hss T) = posRightPart oW hss T := by
  rw [posRightPart_apply, hodgeStarRight_posRightPart oW hss hs]; module

@[simp] theorem negRightPart_idempotent (hs : Even s) (T : BiForm ℝ V W r s) :
    negRightPart oW hss (negRightPart oW hss T) = negRightPart oW hss T := by
  rw [negRightPart_apply, hodgeStarRight_negRightPart oW hss hs]; module

@[simp] theorem posRightPart_negRightPart (hs : Even s) (T : BiForm ℝ V W r s) :
    posRightPart oW hss (negRightPart oW hss T) = 0 := by
  rw [posRightPart_apply, hodgeStarRight_negRightPart oW hss hs]; module

@[simp] theorem negRightPart_posRightPart (hs : Even s) (T : BiForm ℝ V W r s) :
    negRightPart oW hss (posRightPart oW hss T) = 0 := by
  rw [negRightPart_apply, hodgeStarRight_posRightPart oW hss hs]; module

@[simp] theorem posRightPart_neg_orientation (T : BiForm ℝ V W r s) :
    posRightPart (-oW) hss T = negRightPart oW hss T := by
  rw [posRightPart_apply, negRightPart_apply]; simp [sub_eq_add_neg]

@[simp] theorem negRightPart_neg_orientation (T : BiForm ℝ V W r s) :
    negRightPart (-oW) hss T = posRightPart oW hss T := by
  rw [← posRightPart_neg_orientation, neg_neg]

end RightSplitting

section RightMetric

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)] (oW : Orientation ℝ W (Fin n)) {r s : ℕ}
  (hss : s + s = finrank ℝ W)

private lemma inner_eq_zero_of_hodgeStarRight_eq {A B : BiForm ℝ V W r s}
    (hA : hodgeStarRight oW hss A = A) (hB : hodgeStarRight oW hss B = -B) : ⟪A, B⟫ = 0 := by
  have h := inner_hodgeStarRight_hodgeStarRight oW hss A B
  rw [hA, hB, inner_neg_right] at h; linarith

/-- The right self-dual and anti-self-dual parts are orthogonal in `BiForm ℝ V W r s`. -/
theorem inner_posRightPart_negRightPart (hs : Even s) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪posRightPart oW hss T₁, negRightPart oW hss T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarRight_eq oW hss (by simp [hs]) (by simp [hs])

/-- Pythagorean identity for the right self-dual and anti-self-dual splitting on bi-forms. -/
theorem norm_sq_eq_add_posNegRight (hs : Even s) (T : BiForm ℝ V W r s) :
    ‖T‖ ^ 2 = ‖posRightPart oW hss T‖ ^ 2 + ‖negRightPart oW hss T‖ ^ 2 := by
  conv_lhs => rw [← posRightPart_add_negRightPart oW hss T]
  exact norm_sq_add_of_inner_eq_zero (inner_posRightPart_negRightPart oW hss hs T T)

end RightMetric

/-! ### 4. Four-Way Splitting on Bi-Forms -/

section FourWaySplitting

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {m n : ℕ} [Fact (finrank ℝ V = m)] [Fact (finrank ℝ W = n)]
  (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n)) {r s : ℕ}
  (hrr : r + r = finrank ℝ V) (hss : s + s = finrank ℝ W)

/-- The `(+, +)` component `posLeftPart (posRightPart T)` on `BiForm ℝ V W r s`. -/
def posPosPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (posLeftPart oV hrr).comp (posRightPart oW hss)

/-- The `(+, -)` component `posLeftPart (negRightPart T)` on `BiForm ℝ V W r s`. -/
def posNegPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (posLeftPart oV hrr).comp (negRightPart oW hss)

/-- The `(-, +)` component `negLeftPart (posRightPart T)` on `BiForm ℝ V W r s`. -/
def negPosPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (negLeftPart oV hrr).comp (posRightPart oW hss)

/-- The `(-, -)` component `negLeftPart (negRightPart T)` on `BiForm ℝ V W r s`. -/
def negNegPart : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s :=
  (negLeftPart oV hrr).comp (negRightPart oW hss)

theorem posPosPart_def : (posPosPart oV oW hrr hss : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (posLeftPart oV hrr).comp (posRightPart oW hss) := by rfl

theorem posNegPart_def : (posNegPart oV oW hrr hss : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (posLeftPart oV hrr).comp (negRightPart oW hss) := by rfl

theorem negPosPart_def : (negPosPart oV oW hrr hss : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (negLeftPart oV hrr).comp (posRightPart oW hss) := by rfl

theorem negNegPart_def : (negNegPart oV oW hrr hss : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s) =
    (negLeftPart oV hrr).comp (negRightPart oW hss) := by rfl

theorem posPosPart_apply (T : BiForm ℝ V W r s) :
    posPosPart oV oW hrr hss T = posLeftPart oV hrr (posRightPart oW hss T) := by rfl

theorem posNegPart_apply (T : BiForm ℝ V W r s) :
    posNegPart oV oW hrr hss T = posLeftPart oV hrr (negRightPart oW hss T) := by rfl

theorem negPosPart_apply (T : BiForm ℝ V W r s) :
    negPosPart oV oW hrr hss T = negLeftPart oV hrr (posRightPart oW hss T) := by rfl

theorem negNegPart_apply (T : BiForm ℝ V W r s) :
    negNegPart oV oW hrr hss T = negLeftPart oV hrr (negRightPart oW hss T) := by rfl

@[simp, grind =] theorem posPosPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    posPosPart oV oW hrr hss (x ⊗ₜ[ℝ] y) = oV.selfDualPart hrr x ⊗ₜ[ℝ] oW.selfDualPart hss y := by
  rw [posPosPart_apply, posRightPart_tmul, posLeftPart_tmul]

@[simp, grind =] theorem posNegPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    posNegPart oV oW hrr hss (x ⊗ₜ[ℝ] y) =
      oV.selfDualPart hrr x ⊗ₜ[ℝ] oW.antiSelfDualPart hss y := by
  rw [posNegPart_apply, negRightPart_tmul, posLeftPart_tmul]

@[simp, grind =] theorem negPosPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    negPosPart oV oW hrr hss (x ⊗ₜ[ℝ] y) =
      oV.antiSelfDualPart hrr x ⊗ₜ[ℝ] oW.selfDualPart hss y := by
  rw [negPosPart_apply, posRightPart_tmul, negLeftPart_tmul]

@[simp, grind =] theorem negNegPart_tmul (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) :
    negNegPart oV oW hrr hss (x ⊗ₜ[ℝ] y) =
      oV.antiSelfDualPart hrr x ⊗ₜ[ℝ] oW.antiSelfDualPart hss y := by
  rw [negNegPart_apply, negRightPart_tmul, negLeftPart_tmul]

theorem posPosPart_add_posNegPart (T : BiForm ℝ V W r s) :
    posPosPart oV oW hrr hss T + posNegPart oV oW hrr hss T = posLeftPart oV hrr T := by
  rw [posPosPart_apply, posNegPart_apply, ← map_add, posRightPart_add_negRightPart]

theorem negPosPart_add_negNegPart (T : BiForm ℝ V W r s) :
    negPosPart oV oW hrr hss T + negNegPart oV oW hrr hss T = negLeftPart oV hrr T := by
  rw [negPosPart_apply, negNegPart_apply, ← map_add, posRightPart_add_negRightPart]

theorem posPosPart_add_negPosPart (T : BiForm ℝ V W r s) :
    posPosPart oV oW hrr hss T + negPosPart oV oW hrr hss T = posRightPart oW hss T := by
  rw [posPosPart_apply, negPosPart_apply, posLeftPart_add_negLeftPart]

theorem posNegPart_add_negNegPart (T : BiForm ℝ V W r s) :
    posNegPart oV oW hrr hss T + negNegPart oV oW hrr hss T = negRightPart oW hss T := by
  rw [posNegPart_apply, negNegPart_apply, posLeftPart_add_negLeftPart]

/-- Four-way splitting of any middle-degree bi-form `T = T⁺₊ + T⁺₋ + T⁻₊ + T⁻₋`. -/
theorem posPosPart_add_posNegPart_add_negPosPart_add_negNegPart (T : BiForm ℝ V W r s) :
    posPosPart oV oW hrr hss T + posNegPart oV oW hrr hss T +
        negPosPart oV oW hrr hss T + negNegPart oV oW hrr hss T = T := by
  rw [add_assoc (posPosPart oV oW hrr hss T + posNegPart oV oW hrr hss T),
    posPosPart_add_posNegPart, negPosPart_add_negNegPart, posLeftPart_add_negLeftPart]

private lemma posLeftPart_hodgeStarRight_comm (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (posLeftPart oV hrr T) =
      posLeftPart oV hrr (hodgeStarRight oW hss T) := by
  simp [posLeftPart_apply, hodgeStarLeft_hodgeStarRight_comm]

private lemma negLeftPart_hodgeStarRight_comm (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (negLeftPart oV hrr T) =
      negLeftPart oV hrr (hodgeStarRight oW hss T) := by
  simp [negLeftPart_apply, hodgeStarLeft_hodgeStarRight_comm]

@[simp] theorem hodgeStarLeft_posPosPart (hr : Even r) (T : BiForm ℝ V W r s) :
    hodgeStarLeft oV hrr (posPosPart oV oW hrr hss T) = posPosPart oV oW hrr hss T :=
  hodgeStarLeft_posLeftPart oV hrr hr _

@[simp] theorem hodgeStarLeft_posNegPart (hr : Even r) (T : BiForm ℝ V W r s) :
    hodgeStarLeft oV hrr (posNegPart oV oW hrr hss T) = posNegPart oV oW hrr hss T :=
  hodgeStarLeft_posLeftPart oV hrr hr _

@[simp] theorem hodgeStarLeft_negPosPart (hr : Even r) (T : BiForm ℝ V W r s) :
    hodgeStarLeft oV hrr (negPosPart oV oW hrr hss T) = -negPosPart oV oW hrr hss T :=
  hodgeStarLeft_negLeftPart oV hrr hr _

@[simp] theorem hodgeStarLeft_negNegPart (hr : Even r) (T : BiForm ℝ V W r s) :
    hodgeStarLeft oV hrr (negNegPart oV oW hrr hss T) = -negNegPart oV oW hrr hss T :=
  hodgeStarLeft_negLeftPart oV hrr hr _

@[simp] theorem hodgeStarRight_posPosPart (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (posPosPart oV oW hrr hss T) = posPosPart oV oW hrr hss T := by
  rw [posPosPart_apply, posLeftPart_hodgeStarRight_comm]; simp [hs]

@[simp] theorem hodgeStarRight_posNegPart (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (posNegPart oV oW hrr hss T) = -posNegPart oV oW hrr hss T := by
  rw [posNegPart_apply, posLeftPart_hodgeStarRight_comm]; simp [hs]

@[simp] theorem hodgeStarRight_negPosPart (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (negPosPart oV oW hrr hss T) = negPosPart oV oW hrr hss T := by
  rw [negPosPart_apply, negLeftPart_hodgeStarRight_comm]; simp [hs]

@[simp] theorem hodgeStarRight_negNegPart (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (negNegPart oV oW hrr hss T) = -negNegPart oV oW hrr hss T := by
  rw [negNegPart_apply, negLeftPart_hodgeStarRight_comm]; simp [hs]

@[simp] theorem hodgeStar_posPosPart (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss (posPosPart oV oW hrr hss T) = posPosPart oV oW hrr hss T := by
  rw [hodgeStar_eq_hodgeStarLeft_comp_hodgeStarRight]; simp [hr, hs]

@[simp] theorem hodgeStar_posNegPart (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss (posNegPart oV oW hrr hss T) = -posNegPart oV oW hrr hss T := by
  rw [hodgeStar_eq_hodgeStarLeft_comp_hodgeStarRight]; simp [hr, hs]

@[simp] theorem hodgeStar_negPosPart (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss (negPosPart oV oW hrr hss T) = -negPosPart oV oW hrr hss T := by
  rw [hodgeStar_eq_hodgeStarLeft_comp_hodgeStarRight]; simp [hr, hs]

@[simp] theorem hodgeStar_negNegPart (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss (negNegPart oV oW hrr hss T) = negNegPart oV oW hrr hss T := by
  rw [hodgeStar_eq_hodgeStarLeft_comp_hodgeStarRight]; simp [hr, hs]

/-- Total Hodge star on the four-way decomposition: `⋆T = T⁺₊ - T⁺₋ - T⁻₊ + T⁻₋`. -/
theorem hodgeStar_eq_posPos_sub_posNeg_sub_negPos_add_negNeg (hr : Even r) (hs : Even s)
    (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss T = posPosPart oV oW hrr hss T - posNegPart oV oW hrr hss T -
      negPosPart oV oW hrr hss T + negNegPart oV oW hrr hss T := by
  conv_lhs => rw [← posPosPart_add_posNegPart_add_negPosPart_add_negNegPart oV oW hrr hss T]
  simp [hr, hs, sub_eq_add_neg]

theorem inner_posPosPart_posNegPart (hs : Even s) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪posPosPart oV oW hrr hss T₁, posNegPart oV oW hrr hss T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarRight_eq oW hss (by simp [hs]) (by simp [hs])

theorem inner_posPosPart_negPosPart (hr : Even r) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪posPosPart oV oW hrr hss T₁, negPosPart oV oW hrr hss T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarLeft_eq oV hrr (by simp [hr]) (by simp [hr])

theorem inner_posPosPart_negNegPart (hr : Even r) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪posPosPart oV oW hrr hss T₁, negNegPart oV oW hrr hss T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarLeft_eq oV hrr (by simp [hr]) (by simp [hr])

theorem inner_posNegPart_negPosPart (hr : Even r) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪posNegPart oV oW hrr hss T₁, negPosPart oV oW hrr hss T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarLeft_eq oV hrr (by simp [hr]) (by simp [hr])

theorem inner_posNegPart_negNegPart (hr : Even r) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪posNegPart oV oW hrr hss T₁, negNegPart oV oW hrr hss T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarLeft_eq oV hrr (by simp [hr]) (by simp [hr])

theorem inner_negPosPart_negNegPart (hs : Even s) (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪negPosPart oV oW hrr hss T₁, negNegPart oV oW hrr hss T₂⟫ = 0 :=
  inner_eq_zero_of_hodgeStarRight_eq oW hss (by simp [hs]) (by simp [hs])

theorem norm_sq_posLeftPart_eq_add (hs : Even s) (T : BiForm ℝ V W r s) :
    ‖posLeftPart oV hrr T‖ ^ 2 =
      ‖posPosPart oV oW hrr hss T‖ ^ 2 + ‖posNegPart oV oW hrr hss T‖ ^ 2 := by
  rw [← posPosPart_add_posNegPart oV oW hrr hss T]
  exact norm_sq_add_of_inner_eq_zero (inner_posPosPart_posNegPart _ _ _ _ hs T T)

theorem norm_sq_negLeftPart_eq_add (hs : Even s) (T : BiForm ℝ V W r s) :
    ‖negLeftPart oV hrr T‖ ^ 2 =
      ‖negPosPart oV oW hrr hss T‖ ^ 2 + ‖negNegPart oV oW hrr hss T‖ ^ 2 := by
  rw [← negPosPart_add_negNegPart oV oW hrr hss T]
  exact norm_sq_add_of_inner_eq_zero (inner_negPosPart_negNegPart _ _ _ _ hs T T)

theorem norm_sq_posRightPart_eq_add (hr : Even r) (T : BiForm ℝ V W r s) :
    ‖posRightPart oW hss T‖ ^ 2 =
      ‖posPosPart oV oW hrr hss T‖ ^ 2 + ‖negPosPart oV oW hrr hss T‖ ^ 2 := by
  rw [← posPosPart_add_negPosPart oV oW hrr hss T]
  exact norm_sq_add_of_inner_eq_zero (inner_posPosPart_negPosPart _ _ _ _ hr T T)

theorem norm_sq_negRightPart_eq_add (hr : Even r) (T : BiForm ℝ V W r s) :
    ‖negRightPart oW hss T‖ ^ 2 =
      ‖posNegPart oV oW hrr hss T‖ ^ 2 + ‖negNegPart oV oW hrr hss T‖ ^ 2 := by
  rw [← posNegPart_add_negNegPart oV oW hrr hss T]
  exact norm_sq_add_of_inner_eq_zero (inner_posNegPart_negNegPart _ _ _ _ hr T T)

/-- Four-way Pythagorean identity `‖T‖² = ‖T⁺₊‖² + ‖T⁺₋‖² + ‖T⁻₊‖² + ‖T⁻₋‖²`. -/
theorem norm_sq_eq_four_way (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    ‖T‖ ^ 2 = ‖posPosPart oV oW hrr hss T‖ ^ 2 + ‖posNegPart oV oW hrr hss T‖ ^ 2 +
      ‖negPosPart oV oW hrr hss T‖ ^ 2 + ‖negNegPart oV oW hrr hss T‖ ^ 2 := by
  conv_lhs => rw [← posPosPart_add_posNegPart_add_negPosPart_add_negNegPart oV oW hrr hss T]
  exact inner_four_orth (inner_posPosPart_posNegPart _ _ _ _ hs T T)
    (inner_posPosPart_negPosPart _ _ _ _ hr T T) (inner_posPosPart_negNegPart _ _ _ _ hr T T)
    (inner_posNegPart_negPosPart _ _ _ _ hr T T) (inner_posNegPart_negNegPart _ _ _ _ hr T T)
    (inner_negPosPart_negNegPart _ _ _ _ hs T T)

/-- `⋆T = T` if and only if both mixed components `T⁺₋` and `T⁻₊` vanish. -/
theorem hodgeStar_eq_self_iff (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss T = T ↔
      posNegPart oV oW hrr hss T = 0 ∧ negPosPart oV oW hrr hss T = 0 :=
  four_way_eq_self_iff (posPosPart_add_posNegPart_add_negPosPart_add_negNegPart oV oW hrr hss T)
    (hodgeStar_eq_posPos_sub_posNeg_sub_negPos_add_negNeg oV oW hrr hss hr hs T)
    (inner_posNegPart_negPosPart oV oW hrr hss hr T T)

/-- `⋆T = -T` if and only if both pure components `T⁺₊` and `T⁻₋` vanish. -/
theorem hodgeStar_eq_neg_iff (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss T = -T ↔
      posPosPart oV oW hrr hss T = 0 ∧ negNegPart oV oW hrr hss T = 0 :=
  four_way_eq_neg_iff (posPosPart_add_posNegPart_add_negPosPart_add_negNegPart oV oW hrr hss T)
    (hodgeStar_eq_posPos_sub_posNeg_sub_negPos_add_negNeg oV oW hrr hss hr hs T)
    (inner_posPosPart_negNegPart oV oW hrr hss hr T T)

/-- Wedge-square identity on bi-forms: `vol(T ∧ T) = ‖T⁺₊‖² - ‖T⁺₋‖² - ‖T⁻₊‖² + ‖T⁻₋‖²`. -/
theorem volumeEquiv_wedge_self (hr : Even r) (hs : Even s) (T : BiForm ℝ V W r s) :
    volumeEquiv oV oW (ofEq hrr hss (wedge ℝ V W r s r s T T)) =
      ‖posPosPart oV oW hrr hss T‖ ^ 2 - ‖posNegPart oV oW hrr hss T‖ ^ 2 -
        ‖negPosPart oV oW hrr hss T‖ ^ 2 + ‖negNegPart oV oW hrr hss T‖ ^ 2 := by
  nth_rw 2 [← hodgeStar_hodgeStar_of_even oV oW (hr.add hs) hrr hss T]
  rw [volumeEquiv_wedge_hodgeStar oV oW hrr hss T (hodgeStar oV oW hrr hss T)]
  nth_rw 1 [← posPosPart_add_posNegPart_add_negPosPart_add_negNegPart oV oW hrr hss T]
  rw [hodgeStar_eq_posPos_sub_posNeg_sub_negPos_add_negNeg oV oW hrr hss hr hs T]
  exact inner_four_orth_sub (inner_posPosPart_posNegPart _ _ _ _ hs T T)
    (inner_posPosPart_negPosPart _ _ _ _ hr T T) (inner_posPosPart_negNegPart _ _ _ _ hr T T)
    (inner_posNegPart_negPosPart _ _ _ _ hr T T) (inner_posNegPart_negNegPart _ _ _ _ hr T T)
    (inner_negPosPart_negNegPart _ _ _ _ hs T T)

end FourWaySplitting

end BiForm

/-! ### 5. Transpose Symmetry and Curvature-Structure Splittings on Double Forms -/

namespace DoubleForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m)] (o : Orientation ℝ V (Fin m))

private lemma inner_transpose_transpose {r s : ℕ} (T₁ T₂ : DoubleForm ℝ V r s) :
    ⟪transpose ℝ V r s T₁, transpose ℝ V r s T₂⟫ = ⟪T₁, T₂⟫ := by
  induction T₁ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul x₁ y₁ => induction T₂ using TensorProduct.inductionOn with
    | tmul _ _ => rw [transpose_tmul, transpose_tmul, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, mul_comm]
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]

private lemma norm_transpose {r s : ℕ} (T : DoubleForm ℝ V r s) :
    ‖transpose ℝ V r s T‖ = ‖T‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_transpose_transpose]

section TransposeComponents

variable {r s : ℕ} (hrr : r + r = finrank ℝ V) (hss : s + s = finrank ℝ V)

/-- `DoubleForm.transpose` preserves `BiForm.posPosPart`. -/
theorem posPosPart_transpose (T : DoubleForm ℝ V r s) :
    BiForm.posPosPart o o hss hrr (transpose ℝ V r s T) =
      transpose ℝ V r s (BiForm.posPosPart o o hrr hss T) := by
  induction T using TensorProduct.inductionOn with
  | tmul => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- `DoubleForm.transpose` maps `BiForm.negPosPart` to `BiForm.posNegPart`. -/
theorem posNegPart_transpose (T : DoubleForm ℝ V r s) :
    BiForm.posNegPart o o hss hrr (transpose ℝ V r s T) =
      transpose ℝ V r s (BiForm.negPosPart o o hrr hss T) := by
  induction T using TensorProduct.inductionOn with
  | tmul => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- `DoubleForm.transpose` maps `BiForm.posNegPart` to `BiForm.negPosPart`. -/
theorem negPosPart_transpose (T : DoubleForm ℝ V r s) :
    BiForm.negPosPart o o hss hrr (transpose ℝ V r s T) =
      transpose ℝ V r s (BiForm.posNegPart o o hrr hss T) := by
  induction T using TensorProduct.inductionOn with
  | tmul => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- `DoubleForm.transpose` preserves `BiForm.negNegPart`. -/
theorem negNegPart_transpose (T : DoubleForm ℝ V r s) :
    BiForm.negNegPart o o hss hrr (transpose ℝ V r s T) =
      transpose ℝ V r s (BiForm.negNegPart o o hrr hss T) := by
  induction T using TensorProduct.inductionOn with
  | tmul => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

end TransposeComponents

variable {r : ℕ} (hrr : r + r = finrank ℝ V)

/-- For a curvature structure `T`, the two mixed components `T⁺₋` and `T⁻₊` have equal norms. -/
theorem norm_posNegPart_eq_negPosPart_of_isCurvatureStructure {T : DoubleForm ℝ V r r}
    (hT : T.IsCurvatureStructure) :
    ‖BiForm.posNegPart o o hrr hrr T‖ = ‖BiForm.negPosPart o o hrr hrr T‖ := by
  conv_lhs => rw [← (isCurvatureStructure_iff T).mp hT]
  rw [posNegPart_transpose, norm_transpose]

/-- For a curvature structure `T`, `T⁺₋ = 0` if and only if `T⁻₊ = 0`. -/
theorem posNegPart_eq_zero_iff_negPosPart_eq_zero_of_isCurvatureStructure
    {T : DoubleForm ℝ V r r} (hT : T.IsCurvatureStructure) :
    BiForm.posNegPart o o hrr hrr T = 0 ↔ BiForm.negPosPart o o hrr hrr T = 0 := by
  rw [← norm_eq_zero (a := BiForm.posNegPart o o hrr hrr T),
    ← norm_eq_zero (a := BiForm.negPosPart o o hrr hrr T),
    norm_posNegPart_eq_negPosPart_of_isCurvatureStructure o hrr hT]

/-- For a curvature structure `T` in an even middle degree, `T⁺₋ = 0` if and only if
`DoubleForm.hodgeStar hrr hrr T = T`. -/
theorem posNegPart_eq_zero_iff_hodgeStar_eq_self_of_isCurvatureStructure (hr : Even r)
    {T : DoubleForm ℝ V r r} (hT : T.IsCurvatureStructure) :
    BiForm.posNegPart o o hrr hrr T = 0 ↔ DoubleForm.hodgeStar hrr hrr T = T := by
  rw [DoubleForm.hodgeStar_eq_biForm_hodgeStar o hrr hrr,
    BiForm.hodgeStar_eq_self_iff o o hrr hrr hr hr T,
    posNegPart_eq_zero_iff_negPosPart_eq_zero_of_isCurvatureStructure o hrr hT, and_self]

/-- For a curvature structure `T` in an even middle degree, `vol(T ∧ T) = ‖T‖² - 4 ‖T⁺₋‖²`. -/
theorem volumeEquiv_wedge_self_of_isCurvatureStructure (hr : Even r) {T : DoubleForm ℝ V r r}
    (hT : T.IsCurvatureStructure) :
    BiForm.volumeEquiv o o (BiForm.ofEq hrr hrr (BiForm.wedge ℝ V V r r r r T T)) =
      ‖T‖ ^ 2 - 4 * ‖BiForm.posNegPart o o hrr hrr T‖ ^ 2 := by
  rw [BiForm.volumeEquiv_wedge_self o o hrr hrr hr hr T,
    BiForm.norm_sq_eq_four_way o o hrr hrr hr hr T,
    norm_posNegPart_eq_negPosPart_of_isCurvatureStructure o hrr hT]; ring

/-- For a curvature structure `T` in an even middle degree, `vol(T ∧ T) = ‖T‖²` if and only if
`DoubleForm.hodgeStar hrr hrr T = T`. -/
theorem volumeEquiv_wedge_self_eq_norm_sq_iff_of_isCurvatureStructure (hr : Even r)
    {T : DoubleForm ℝ V r r} (hT : T.IsCurvatureStructure) :
    BiForm.volumeEquiv o o (BiForm.ofEq hrr hrr (BiForm.wedge ℝ V V r r r r T T)) = ‖T‖ ^ 2 ↔
      DoubleForm.hodgeStar hrr hrr T = T := by
  rw [volumeEquiv_wedge_self_of_isCurvatureStructure o hrr hr hT,
    ← posNegPart_eq_zero_iff_hodgeStar_eq_self_of_isCurvatureStructure o hrr hr hT]
  simp [sub_eq_self]

end DoubleForm

end DifferentialGeometry
