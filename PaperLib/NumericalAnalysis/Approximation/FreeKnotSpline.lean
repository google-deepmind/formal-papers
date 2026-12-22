module

public import PaperLib.Topology.PL.Interval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Neuromanifold.Activation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Interval.Set.Infinite

/-!
# Shallow ReLU Neural Networks and Free-Knot Linear Splines

Exact algebraic and piecewise-linear correspondence between one-dimensional one-hidden-layer ReLU
neural networks and continuous free-knot linear splines on compact intervals `[a, b]`:

1. **Scalar ReLU & Parameter Reduction**: `FreeKnotSpline.relu` (bridged to
   `TauCeti.Neuromanifold.reluActivation`), positive homogeneity and reflection identities,
   `rawShallowReLUNetworkSpace`, canonical reduced `shallowReLUNetworkSpace`, single-neuron
   reduction (`exists_eqOn_relu_neuron`), inclusion, and width monotonicity.
2. **Global ReLU Basis & Local Nodal Hat Basis**: `uniformKnots`, global ReLU basis `reluBasis`
   and `reluExpansion` (continuity, cellwise affine formulas, cumulative slopes via `HasDerivAt`
   and `deriv`), and local nodal hat basis `hatBasis` and `nodalSpline` bridged to
   `TauCeti.polygonalInterp` and `TauCeti.secantAffineMap` (`Order.IsStrictIntervalSubdivision`).
3. **ReLU-to-Nodal Linear Equivalence & Free-Knot Equivalence**: bundled `reluToNodalEquiv` with
   explicit finite-difference inverse, pointwise identity with `reluExpansion`, four-way `List.TFAE`
   free-knot spline equivalence, containment of fewer-knot nodal splines, and characterization of
   `TauCeti.IsPLOn` on `[a, b]`.
4. **Non-Vacuity & Non-Tautology Witnesses**: positive tent-function witness in
   `shallowReLUNetworkSpace 1 0 2` and quadratic negative witness outside
   `shallowReLUNetworkSpace 0 0 1`.

## References

* Zhiqiang Cai, Brooke Hejnal, *Evolving Neural Network (ENN) Method for One-Dimensional Scalar
  Hyperbolic Conservation Laws: I Linear and Quadratic Fluxes*, arXiv:2312.06919 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace FreeKnotSpline

/-! ### 1. Scalar ReLU and Parameter Reduction -/

section ReLU

/-- The scalar rectified linear unit (ReLU) activation `x ↦ max 0 x` on `ℝ`. -/
noncomputable def relu (x : ℝ) : ℝ := max 0 x

@[simp, grind =] theorem relu_def (x : ℝ) : relu x = max 0 x := by rfl

/-- `FreeKnotSpline.relu` agrees with the single-coordinate specialization of
`TauCeti.Neuromanifold.reluActivation`. -/
theorem relu_eq_reluActivation (x : ℝ) :
    relu x = TauCeti.Neuromanifold.reluActivation () (fun _ : Unit ↦ x) () := by
  rw [relu_def, TauCeti.Neuromanifold.reluActivation_apply]

/-- `relu x` vanishes whenever `x ≤ 0`. -/
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := by rw [relu_def, max_eq_left hx]

/-- `relu x` equals `x` whenever `0 ≤ x`. -/
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := by rw [relu_def, max_eq_right hx]

/-- `relu x` is globally nonnegative. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := by rw [relu_def]; exact le_max_left 0 x

/-- Global continuity of `FreeKnotSpline.relu`. -/
@[fun_prop] theorem continuous_relu : Continuous relu := by
  rw [show relu = fun x : ℝ ↦ max 0 x from funext relu_def]; fun_prop

/-- Nonnegative homogeneity of `FreeKnotSpline.relu`. -/
theorem relu_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  rw [relu_def, relu_def, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Positive homogeneity of `FreeKnotSpline.relu`. -/
theorem relu_mul_of_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : relu (c * x) = c * relu x :=
  relu_mul_of_nonneg hc.le x

/-- Reflection identity `relu (-x - b) = relu (x + b) - (x + b)` for all `x, b : ℝ`. -/
theorem relu_neg_sub (x b : ℝ) : relu (-x - b) = relu (x + b) - (x + b) := by
  rw [relu_def, relu_def]
  rcases le_total 0 (x + b) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h, sub_self]
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

/-- Unreduced `n`-neuron one-hidden-layer shallow ReLU neural network function space on `ℝ`. -/
def rawShallowReLUNetworkSpace (n : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ (c₀ : ℝ) (c ω b : Fin n → ℝ), f = fun x ↦ c₀ + ∑ i : Fin n, c i * relu (ω i * x - b i)}

theorem rawShallowReLUNetworkSpace_def (n : ℕ) : rawShallowReLUNetworkSpace n =
    {f | ∃ (c₀ : ℝ) (c ω b : Fin n → ℝ),
      f = fun x ↦ c₀ + ∑ i : Fin n, c i * relu (ω i * x - b i)} := by rfl

@[simp, grind =] theorem mem_rawShallowReLUNetworkSpace_iff {n : ℕ} {f : ℝ → ℝ} :
    f ∈ rawShallowReLUNetworkSpace n ↔ ∃ (c₀ : ℝ) (c ω b : Fin n → ℝ),
      f = fun x ↦ c₀ + ∑ i : Fin n, c i * relu (ω i * x - b i) := by rfl

/-- Canonical reduced `n`-neuron shallow ReLU neural network space on `[a, b]`: functions
agreeing on `Set.Icc a b` with `c₀ + c₁ * relu (x - a) + ∑ i : Fin n, c i * relu (x - knots i)`
for knots `knots i ∈ [a, b)`. -/
def shallowReLUNetworkSpace (n : ℕ) (a b : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ (c₀ c₁ : ℝ) (c knots : Fin n → ℝ), (∀ i : Fin n, a ≤ knots i ∧ knots i < b) ∧
    Set.EqOn f (fun x ↦ c₀ + c₁ * relu (x - a) + ∑ i : Fin n, c i * relu (x - knots i))
      (Set.Icc a b)}

theorem shallowReLUNetworkSpace_def (n : ℕ) (a b : ℝ) : shallowReLUNetworkSpace n a b =
    {f | ∃ (c₀ c₁ : ℝ) (c knots : Fin n → ℝ), (∀ i : Fin n, a ≤ knots i ∧ knots i < b) ∧
      Set.EqOn f (fun x ↦ c₀ + c₁ * relu (x - a) + ∑ i : Fin n, c i * relu (x - knots i))
        (Set.Icc a b)} := by rfl

@[simp, grind =] theorem mem_shallowReLUNetworkSpace_iff {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} :
    f ∈ shallowReLUNetworkSpace n a b ↔
      ∃ (c₀ c₁ : ℝ) (c knots : Fin n → ℝ), (∀ i : Fin n, a ≤ knots i ∧ knots i < b) ∧
        Set.EqOn f (fun x ↦ c₀ + c₁ * relu (x - a) + ∑ i : Fin n, c i * relu (x - knots i))
          (Set.Icc a b) := by rfl

/-- **Algebraic single-neuron parameter reduction**: for `a < b`, every ReLU neuron
`x ↦ c * relu (ω * x - β)` agrees on `Set.Icc a b` with an affine function
`c₀ + c₁ * relu (x - a)` plus at most one canonical neuron `c' * relu (x - b')` with
`a ≤ b' ∧ b' < b`. -/
theorem exists_eqOn_relu_neuron {a b : ℝ} (hab : a < b) (c ω β : ℝ) :
    ∃ (c₀ c₁ c' b' : ℝ), (a ≤ b' ∧ b' < b) ∧
      Set.EqOn (fun x ↦ c * relu (ω * x - β))
        (fun x ↦ c₀ + c₁ * relu (x - a) + c' * relu (x - b')) (Set.Icc a b) := by
  let t : ℝ := β / ω
  rcases lt_trichotomy ω 0 with hω | rfl | hω
  · let k : ℝ := -ω
    have hk : 0 < k := neg_pos.mpr hω
    have hmul : ∀ x : ℝ, ω * x - β = k * (-x - (-t)) := fun x ↦ by
      dsimp only [k, t]; field_simp [hω.ne]; ring
    rcases le_or_gt t a with hta | hat
    · refine ⟨0, 0, 0, a, ⟨le_rfl, hab⟩, fun x hx ↦ ?_⟩
      dsimp only; rw [hmul x, relu_mul_of_pos hk, relu_of_nonpos (by linarith [hx.1])]; ring
    · rcases lt_or_ge t b with htb | hbt
      · refine ⟨c * k * (t - a), -c * k, c * k, t, ⟨hat.le, htb⟩, fun x hx ↦ ?_⟩
        dsimp only; rw [hmul x, relu_mul_of_pos hk, relu_neg_sub x (-t),
          relu_of_nonneg (sub_nonneg.mpr hx.1), sub_eq_add_neg x t]; ring
      · refine ⟨c * k * (t - a), -c * k, 0, a, ⟨le_rfl, hab⟩, fun x hx ↦ ?_⟩
        dsimp only; rw [hmul x, relu_mul_of_pos hk, relu_of_nonneg (by linarith [hx.2, hbt]),
          relu_of_nonneg (sub_nonneg.mpr hx.1)]; ring
  · exact ⟨c * relu (-β), 0, 0, a, ⟨le_rfl, hab⟩, fun x _ ↦ by simp⟩
  · have hmul : ∀ x : ℝ, ω * x - β = ω * (x - t) := fun x ↦ by
      dsimp only [t]; field_simp [hω.ne']
    rcases le_or_gt t a with hta | hat
    · refine ⟨c * ω * (a - t), c * ω, 0, a, ⟨le_rfl, hab⟩, fun x hx ↦ ?_⟩
      dsimp only; rw [hmul x, relu_mul_of_pos hω, relu_of_nonneg (sub_nonneg.mpr (hta.trans hx.1)),
        relu_of_nonneg (sub_nonneg.mpr hx.1)]; ring
    · rcases lt_or_ge t b with htb | hbt
      · refine ⟨0, 0, c * ω, t, ⟨hat.le, htb⟩, fun x _ ↦ ?_⟩
        dsimp only; rw [hmul x, relu_mul_of_pos hω]; ring
      · refine ⟨0, 0, 0, a, ⟨le_rfl, hab⟩, fun x hx ↦ ?_⟩
        dsimp only
        rw [hmul x, relu_mul_of_pos hω, relu_of_nonpos (sub_nonpos.mpr (hx.2.trans hbt))]; ring

/-- Every function in `rawShallowReLUNetworkSpace n` belongs to `shallowReLUNetworkSpace n a b`
whenever `a < b`. -/
theorem rawShallowReLUNetworkSpace_subset_shallowReLUNetworkSpace {n : ℕ} {a b : ℝ} (hab : a < b) :
    rawShallowReLUNetworkSpace n ⊆ shallowReLUNetworkSpace n a b := by
  rintro f ⟨d₀, c, ω, β, rfl⟩
  choose α₀ α₁ c' b' hb' heq using fun i : Fin n ↦ exists_eqOn_relu_neuron hab (c i) (ω i) (β i)
  refine ⟨d₀ + ∑ i : Fin n, α₀ i, ∑ i : Fin n, α₁ i, c', b', hb', fun x hx ↦ ?_⟩
  dsimp only
  rw [Finset.sum_congr rfl fun i _ ↦ heq i hx, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul]; ring

/-- Canonical shallow ReLU spaces are nested with respect to width: `m ≤ n` implies
`shallowReLUNetworkSpace m a b ⊆ shallowReLUNetworkSpace n a b` for `a < b`. -/
theorem shallowReLUNetworkSpace_mono {m n : ℕ} {a b : ℝ} (hmn : m ≤ n) (hab : a < b) :
    shallowReLUNetworkSpace m a b ⊆ shallowReLUNetworkSpace n a b := by
  rintro f ⟨c₀, c₁, c, knots, hknots, heq⟩
  let c' : Fin n → ℝ := fun i ↦ if h : i.val < m then c ⟨i.val, h⟩ else 0
  let knots' : Fin n → ℝ := fun i ↦ if h : i.val < m then knots ⟨i.val, h⟩ else a
  refine ⟨c₀, c₁, c', knots', fun i ↦ by
      dsimp only [knots']; split_ifs with h; exacts [hknots ⟨i.val, h⟩, ⟨le_rfl, hab⟩],
    fun x hx ↦ ?_⟩
  rw [heq hx]; dsimp only; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmn)))]
  · rw [Finset.sum_image (fun _ _ _ _ hij ↦ Fin.castLE_injective hmn hij)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c', knots', i.isLt]
  · intro j _ hj
    have hjlt : ¬ j.val < m := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [c', hjlt]

end ReLU

/-! ### 2. Uniform Subdivisions, Global ReLU Basis, and Local Nodal Hat Basis -/

section Bases

/-- Uniform `(n + 2)`-node subdivision of `[a, b]` with `n` interior points. -/
noncomputable def uniformKnots (a b : ℝ) (n : ℕ) : Fin (n + 2) → ℝ :=
  fun i ↦ a + (i : ℝ) * (b - a) / (n + 1 : ℝ)

theorem uniformKnots_def (a b : ℝ) (n : ℕ) :
    uniformKnots a b n = fun i : Fin (n + 2) ↦ a + (i : ℝ) * (b - a) / (n + 1 : ℝ) := by rfl

theorem uniformKnots_apply (a b : ℝ) (n : ℕ) (i : Fin (n + 2)) :
    uniformKnots a b n i = a + (i : ℝ) * (b - a) / (n + 1 : ℝ) := by rfl

@[simp, grind =] theorem uniformKnots_zero (a b : ℝ) (n : ℕ) : uniformKnots a b n 0 = a := by
  simp [uniformKnots_apply]

@[simp, grind =] theorem uniformKnots_last (a b : ℝ) (n : ℕ) :
    uniformKnots a b n (Fin.last (n + 1)) = b := by
  rw [uniformKnots_apply, Fin.val_last, Nat.cast_add, Nat.cast_one]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Uniform knots on `[a, b]` are strictly increasing when `a < b`. -/
theorem strictMono_uniformKnots {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictMono (uniformKnots a b n) := fun _ _ hij ↦ by
  rw [uniformKnots_apply, uniformKnots_apply]
  have : 0 < b - a := sub_pos.mpr hab
  have : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have : (_ : ℝ) < _ := Nat.cast_lt.mpr hij
  gcongr

/-- Uniform knots on `[a, b]` form an `Order.IsStrictIntervalSubdivision` when `a < b`. -/
theorem isStrictIntervalSubdivision_uniformKnots {a b : ℝ} (hab : a < b) (n : ℕ) :
    Order.IsStrictIntervalSubdivision (uniformKnots a b n) a b :=
  Order.isStrictIntervalSubdivision_iff.mpr
    ⟨strictMono_uniformKnots hab n, uniformKnots_zero a b n, uniformKnots_last a b n⟩

/-- Global ReLU basis functions associated with node family `b : Fin (n + 2) → ℝ`: `1` for
index `0`, and `x ↦ relu (x - b j.castSucc)` for index `j.succ`. -/
noncomputable def reluBasis {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (x : ℝ) : ℝ :=
  Fin.cases 1 (fun j ↦ relu (x - b j.castSucc)) i

theorem reluBasis_def {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (x : ℝ) :
    reluBasis b i x = Fin.cases 1 (fun j ↦ relu (x - b j.castSucc)) i := by rfl

@[simp, grind =] theorem reluBasis_zero {n : ℕ} (b : Fin (n + 2) → ℝ) (x : ℝ) :
    reluBasis b 0 x = 1 := by rfl

@[simp, grind =] theorem reluBasis_succ {n : ℕ} (b : Fin (n + 2) → ℝ) (j : Fin (n + 1)) (x : ℝ) :
    reluBasis b j.succ x = relu (x - b j.castSucc) := by rfl

/-- Global continuity of each global ReLU basis function. -/
@[fun_prop] theorem continuous_reluBasis {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    Continuous (reluBasis b i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [show reluBasis b 0 = fun _ ↦ (1 : ℝ) from funext (reluBasis_zero b)]; exact continuous_const
  · rw [show reluBasis b j.succ = fun x ↦ relu (x - b j.castSucc) from funext (reluBasis_succ b j)]
    fun_prop

/-- Global ReLU spline expansion `∑ i, c i * reluBasis b i x`. -/
noncomputable def reluExpansion {n : ℕ} (b c : Fin (n + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 2), c i * reluBasis b i x

theorem reluExpansion_def {n : ℕ} (b c : Fin (n + 2) → ℝ) (x : ℝ) :
    reluExpansion b c x = ∑ i : Fin (n + 2), c i * reluBasis b i x := by rfl

/-- Expansion of `FreeKnotSpline.reluExpansion` separating the constant bias `c 0` from the
`n + 1` ReLU terms. -/
theorem reluExpansion_eq_add_sum {n : ℕ} (b c : Fin (n + 2) → ℝ) (x : ℝ) :
    reluExpansion b c x = c 0 + ∑ j : Fin (n + 1), c j.succ * relu (x - b j.castSucc) := by
  rw [reluExpansion_def, Fin.sum_univ_succ, reluBasis_zero, mul_one]; rfl

/-- Global continuity of `FreeKnotSpline.reluExpansion b c`. -/
@[fun_prop] theorem continuous_reluExpansion {n : ℕ} (b c : Fin (n + 2) → ℝ) :
    Continuous (reluExpansion b c) := by
  rw [show reluExpansion b c = fun x ↦ ∑ i : Fin (n + 2), c i * reluBasis b i x from
    funext (reluExpansion_def b c)]; fun_prop

/-- Additivity of `FreeKnotSpline.reluExpansion` in the coefficient vector. -/
theorem reluExpansion_add {n : ℕ} (b c₁ c₂ : Fin (n + 2) → ℝ) (x : ℝ) :
    reluExpansion b (c₁ + c₂) x = reluExpansion b c₁ x + reluExpansion b c₂ x := by
  simp only [reluExpansion_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `FreeKnotSpline.reluExpansion` in the coefficient vector. -/
theorem reluExpansion_smul {n : ℕ} (b : Fin (n + 2) → ℝ) (r : ℝ) (c : Fin (n + 2) → ℝ) (x : ℝ) :
    reluExpansion b (r • c) x = r * reluExpansion b c x := by
  simp only [reluExpansion_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- At the initial node `b 0` of a monotone knot family, `reluExpansion b c (b 0) = c 0`. -/
theorem reluExpansion_apply_zero {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : Monotone b)
    (c : Fin (n + 2) → ℝ) : reluExpansion b c (b 0) = c 0 := by
  rw [reluExpansion_eq_add_sum, Finset.sum_eq_zero fun j _ ↦ by
    rw [relu_of_nonpos (sub_nonpos.mpr (hb (Fin.zero_le _))), mul_zero], add_zero]

/-- On each closed subinterval `[b k.castSucc, b k.succ]` of a monotone knot family,
`reluExpansion b c` reduces to the affine expression
`c 0 + ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ * (x - b j.castSucc)`. -/
theorem reluExpansion_eqOn_Icc {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : Monotone b)
    (c : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    Set.EqOn (reluExpansion b c)
      (fun x ↦ c 0 + ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ * (x - b j.castSucc))
      (Set.Icc (b k.castSucc) (b k.succ)) := fun x hx ↦ by
  dsimp only; rw [reluExpansion_eq_add_sum]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
  have h1 : ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ * relu (x - b j.castSucc) =
      ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ * (x - b j.castSucc) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [relu_of_nonneg (sub_nonneg.mpr
        ((hb (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_filter.mp hj).2)).trans hx.1))]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ k), c j.succ * relu (x - b j.castSucc) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hle : k.succ ≤ j.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        exact lt_of_not_ge (Finset.mem_filter.mp hj).2
      rw [relu_of_nonpos (sub_nonpos.mpr (hx.2.trans (hb hle))), mul_zero]
  rw [h1, h2, add_zero]

/-- Increment of `reluExpansion b c` across a subinterval `[b k.castSucc, b k.succ]` equals the
cumulative slope times the cell width `b k.succ - b k.castSucc`. -/
theorem reluExpansion_sub_knot_eq {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : Monotone b)
    (c : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    reluExpansion b c (b k.succ) - reluExpansion b c (b k.castSucc) =
      (∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ) * (b k.succ - b k.castSucc) := by
  have hk_le : b k.castSucc ≤ b k.succ := hb (Fin.castSucc_le_succ k)
  rw [reluExpansion_eqOn_Icc hb c k ⟨hk_le, le_rfl⟩,
    reluExpansion_eqOn_Icc hb c k ⟨le_rfl, hk_le⟩]; dsimp only
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- On every open subinterval `(b k.castSucc, b k.succ)` of a monotone knot family,
`reluExpansion b c` is differentiable with constant derivative equal to the cumulative slope
`∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ`. -/
theorem hasDerivAt_reluExpansion_of_mem_Ioo {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : Monotone b)
    (c : Fin (n + 2) → ℝ) {k : Fin (n + 1)} {x : ℝ}
    (hx : x ∈ Set.Ioo (b k.castSucc) (b k.succ)) :
    HasDerivAt (reluExpansion b c) (∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ) x := by
  have hg : HasDerivAt
      (fun y : ℝ ↦ c 0 + ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ * (y - b j.castSucc))
      (∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ) x :=
    (HasDerivAt.fun_sum fun j _ ↦ by
      simpa [mul_one] using (((hasDerivAt_id x).sub_const (b j.castSucc)).const_mul (c j.succ))
    ).const_add (c 0)
  exact hg.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      reluExpansion_eqOn_Icc hb c k (Set.Ioo_subset_Icc_self hy)

/-- Constant-derivative formula `deriv (reluExpansion b c) x = ∑ j ≤ k, c j.succ` on open cells
`(b k.castSucc, b k.succ)`. -/
theorem deriv_reluExpansion_of_mem_Ioo {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : Monotone b)
    (c : Fin (n + 2) → ℝ) {k : Fin (n + 1)} {x : ℝ}
    (hx : x ∈ Set.Ioo (b k.castSucc) (b k.succ)) :
    deriv (reluExpansion b c) x = ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ :=
  (hasDerivAt_reluExpansion_of_mem_Ioo hb c hx).deriv

/-- Local nodal hat basis function `φ_i(x; b)` associated with node sequence `b : Fin (n + 2) → ℝ`:
on `[b 0, b (Fin.last (n + 1))]` it equals `TauCeti.polygonalInterp b (Pi.single i 1) x`, and it
vanishes outside `[b 0, b (Fin.last (n + 1))]`. -/
noncomputable def hatBasis {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (b 0) (b (Fin.last (n + 1))) then
    TauCeti.polygonalInterp b (Pi.single i (1 : ℝ)) x
  else 0

theorem hatBasis_def {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (x : ℝ) :
    hatBasis b i x =
      if x ∈ Set.Icc (b 0) (b (Fin.last (n + 1))) then
        TauCeti.polygonalInterp b (Pi.single i (1 : ℝ)) x
      else 0 := by rfl

/-- On `[b 0, b (Fin.last (n + 1))]`, `hatBasis b i` agrees with `TauCeti.polygonalInterp`. -/
theorem hatBasis_eq_polygonalInterp {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    Set.EqOn (hatBasis b i) (TauCeti.polygonalInterp b (Pi.single i (1 : ℝ)))
      (Set.Icc (b 0) (b (Fin.last (n + 1)))) := fun _ hx ↦ ite_eq_left hx

/-- Outside `[b 0, b (Fin.last (n + 1))]`, `hatBasis b i` vanishes identically. -/
theorem hatBasis_eq_zero_of_notMem {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) {x : ℝ}
    (hx : x ∉ Set.Icc (b 0) (b (Fin.last (n + 1)))) : hatBasis b i x = 0 := ite_eq_right hx

private lemma exists_cell_of_mem_Icc {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b) {x : ℝ}
    (hx : x ∈ Set.Icc (b 0) (b (Fin.last (n + 1)))) :
    ∃ k : Fin (n + 1), x ∈ Set.Icc (b k.castSucc) (b k.succ) := by
  have hsub : Order.IsIntervalSubdivision b (b 0) (b (Fin.last (n + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hb.monotone, rfl, rfl⟩
  rwa [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos n), Set.mem_iUnion] at hx

/-- On each closed cell `[b k.castSucc, b k.succ]` of a strictly monotone node family,
`hatBasis b i` equals `TauCeti.secantAffineMap b (Pi.single i 1) k`. -/
theorem hatBasis_eq_secantAffineMap {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (i : Fin (n + 2)) (k : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (b k.castSucc) (b k.succ)) :
    hatBasis b i x = TauCeti.secantAffineMap b (Pi.single i (1 : ℝ)) k x := by
  rw [hatBasis_eq_polygonalInterp b i
    (Set.Icc_subset_Icc (hb.monotone (Fin.zero_le _)) (hb.monotone (Fin.le_last _)) hx)]
  exact TauCeti.polygonalInterp_eq_secantAffineMap hb (Pi.single i (1 : ℝ)) k hx

/-- Explicit left-endpoint affine formula for `hatBasis` on `[b k.castSucc, b k.succ]`. -/
theorem hatBasis_eq_left_of_mem_Icc {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (k : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Icc (b k.castSucc) (b k.succ)) :
    hatBasis b k.castSucc x = (b k.succ - x) / (b k.succ - b k.castSucc) := by
  rw [hatBasis_eq_secantAffineMap hb k.castSucc k hx, TauCeti.secantAffineMap_apply]
  have hne : b k.succ - b k.castSucc ≠ 0 := sub_ne_zero.mpr (hb k.castSucc_lt_succ).ne'
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne Fin.castSucc_lt_succ.ne', smul_eq_mul]
  field_simp [hne]; ring

/-- Explicit right-endpoint affine formula for `hatBasis` on `[b k.castSucc, b k.succ]`. -/
theorem hatBasis_eq_right_of_mem_Icc {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (k : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Icc (b k.castSucc) (b k.succ)) :
    hatBasis b k.succ x = (x - b k.castSucc) / (b k.succ - b k.castSucc) := by
  rw [hatBasis_eq_secantAffineMap hb k.succ k hx, TauCeti.secantAffineMap_apply]
  have hne : b k.succ - b k.castSucc ≠ 0 := sub_ne_zero.mpr (hb k.castSucc_lt_succ).ne'
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne Fin.castSucc_lt_succ.ne, smul_eq_mul]
  field_simp [hne]; ring

/-- On `[b k.castSucc, b k.succ]`, `hatBasis b i x = 0` whenever `i ≠ k.castSucc` and
`i ≠ k.succ`. -/
theorem hatBasis_eq_zero_of_mem_Icc_of_ne {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    {i : Fin (n + 2)} {k : Fin (n + 1)} (hi1 : i ≠ k.castSucc) (hi2 : i ≠ k.succ)
    {x : ℝ} (hx : x ∈ Set.Icc (b k.castSucc) (b k.succ)) : hatBasis b i x = 0 := by
  rw [hatBasis_eq_secantAffineMap hb i k hx, TauCeti.secantAffineMap_apply]
  simp [Pi.single_eq_of_ne hi1.symm, Pi.single_eq_of_ne hi2.symm]

/-- Kronecker-delta nodal property `hatBasis b i (b j) = if i = j then 1 else 0` under
`StrictMono b`. -/
theorem hatBasis_knot {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b) (i j : Fin (n + 2)) :
    hatBasis b i (b j) = if i = j then 1 else 0 := by
  rw [hatBasis_eq_polygonalInterp b i ⟨hb.monotone (Fin.zero_le j), hb.monotone (Fin.le_last j)⟩,
    TauCeti.polygonalInterp_node hb, Pi.single_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

private lemma hatBasis_mem_Icc {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (i : Fin (n + 2)) (x : ℝ) : hatBasis b i x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Set.Icc (b 0) (b (Fin.last (n + 1)))
  · obtain ⟨k, hk⟩ := exists_cell_of_mem_Icc hb hx
    have hden : 0 < b k.succ - b k.castSucc := sub_pos.mpr (hb k.castSucc_lt_succ)
    by_cases h1 : i = k.castSucc
    · subst h1; rw [hatBasis_eq_left_of_mem_Icc hb k hk]
      exact ⟨div_nonneg (sub_nonneg.mpr hk.2) hden.le, (div_le_one hden).mpr (by linarith [hk.1])⟩
    · by_cases h2 : i = k.succ
      · subst h2; rw [hatBasis_eq_right_of_mem_Icc hb k hk]
        exact ⟨div_nonneg (sub_nonneg.mpr hk.1) hden.le, (div_le_one hden).mpr (by linarith [hk.2])⟩
      · rw [hatBasis_eq_zero_of_mem_Icc_of_ne hb h1 h2 hk]; exact ⟨le_rfl, zero_le_one⟩
  · rw [hatBasis_eq_zero_of_notMem b i hx]; exact ⟨le_rfl, zero_le_one⟩

/-- Global nonnegativity `0 ≤ hatBasis b i x` under `StrictMono b`. -/
theorem hatBasis_nonneg {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (i : Fin (n + 2)) (x : ℝ) : 0 ≤ hatBasis b i x := (hatBasis_mem_Icc hb i x).1

/-- Global upper bound `hatBasis b i x ≤ 1` under `StrictMono b`. -/
theorem hatBasis_le_one {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (i : Fin (n + 2)) (x : ℝ) : hatBasis b i x ≤ 1 := (hatBasis_mem_Icc hb i x).2

/-- Continuity of every nodal hat basis function on `[b 0, b (Fin.last (n + 1))]`. -/
theorem continuousOn_hatBasis {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (i : Fin (n + 2)) :
    ContinuousOn (hatBasis b i) (Set.Icc (b 0) (b (Fin.last (n + 1)))) :=
  (TauCeti.continuous_polygonalInterp hb (Pi.single i (1 : ℝ))).continuousOn.congr
    fun _ hx ↦ hatBasis_eq_polygonalInterp b i hx

/-- Global continuity on `ℝ` of every interior nodal hat basis function (`i ≠ 0` and
`i ≠ Fin.last (n + 1)`). -/
theorem continuous_hatBasis {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    {i : Fin (n + 2)} (hi0 : i ≠ 0) (hil : i ≠ Fin.last (n + 1)) :
    Continuous (hatBasis b i) := by
  have heq : hatBasis b i = TauCeti.polygonalInterp b (Pi.single i (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Icc (b 0) (b (Fin.last (n + 1)))
    · exact hatBasis_eq_polygonalInterp b i hx
    · rw [hatBasis_eq_zero_of_notMem b i hx]
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx0 | hxl
      · rw [TauCeti.polygonalInterp_of_le_first _ hx0.le, Pi.single_eq_of_ne hi0.symm]
      · rw [TauCeti.polygonalInterp_of_last_le hb _ hxl.le, Pi.single_eq_of_ne hil.symm]
  rw [heq]; exact TauCeti.continuous_polygonalInterp hb (Pi.single i (1 : ℝ))

/-- Nodal piecewise-linear spline `∑ i, u i * hatBasis b i x`. -/
noncomputable def nodalSpline {n : ℕ} (b u : Fin (n + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 2), u i * hatBasis b i x

theorem nodalSpline_def {n : ℕ} (b u : Fin (n + 2) → ℝ) (x : ℝ) :
    nodalSpline b u x = ∑ i : Fin (n + 2), u i * hatBasis b i x := by rfl

/-- Outside `[b 0, b (Fin.last (n + 1))]`, `nodalSpline b u` vanishes identically. -/
theorem nodalSpline_eq_zero_of_notMem {n : ℕ} (b u : Fin (n + 2) → ℝ) {x : ℝ}
    (hx : x ∉ Set.Icc (b 0) (b (Fin.last (n + 1)))) : nodalSpline b u x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [hatBasis_eq_zero_of_notMem b i hx, mul_zero]

/-- On each closed subinterval `[b k.castSucc, b k.succ]` of a strictly monotone node family,
`nodalSpline b u` agrees with `TauCeti.secantAffineMap b u k`. -/
theorem nodalSpline_eq_secantAffineMap {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) (k : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (b k.castSucc) (b k.succ)) :
    nodalSpline b u x = TauCeti.secantAffineMap b u k x := by
  rw [nodalSpline_def]
  have hsum : ∑ i : Fin (n + 2), u i * hatBasis b i x =
      u k.castSucc * hatBasis b k.castSucc x + u k.succ * hatBasis b k.succ x := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset (Fin (n + 2))))]
    · exact Finset.sum_pair Fin.castSucc_lt_succ.ne
    · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hatBasis_eq_zero_of_mem_Icc_of_ne hb hi.1 hi.2 hx, mul_zero]
  rw [hsum, hatBasis_eq_left_of_mem_Icc hb k hx, hatBasis_eq_right_of_mem_Icc hb k hx,
    TauCeti.secantAffineMap_apply]
  have hne : b k.succ - b k.castSucc ≠ 0 := sub_ne_zero.mpr (hb k.castSucc_lt_succ).ne'
  simp only [smul_eq_mul]; field_simp [hne]; ring

/-- Bridge between `FreeKnotSpline.nodalSpline` and `TauCeti.polygonalInterp`: under
`StrictMono b`, they coincide on `Set.Icc (b 0) (b (Fin.last (n + 1)))`. -/
theorem nodalSpline_eq_polygonalInterp {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) :
    Set.EqOn (nodalSpline b u) (TauCeti.polygonalInterp b u)
      (Set.Icc (b 0) (b (Fin.last (n + 1)))) := fun _ hx ↦ by
  obtain ⟨k, hk⟩ := exists_cell_of_mem_Icc hb hx
  rw [nodalSpline_eq_secantAffineMap hb u k hk,
    TauCeti.polygonalInterp_eq_secantAffineMap hb u k hk]

/-- Partition of unity `∑ i, hatBasis b i x = 1` on `[b 0, b (Fin.last (n + 1))]` under
`StrictMono b`. -/
theorem sum_hatBasis_eq_one {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b) {x : ℝ}
    (hx : x ∈ Set.Icc (b 0) (b (Fin.last (n + 1)))) :
    ∑ i : Fin (n + 2), hatBasis b i x = 1 := by
  obtain ⟨k, hk⟩ := exists_cell_of_mem_Icc hb hx
  rw [show ∑ i : Fin (n + 2), hatBasis b i x = nodalSpline b (fun _ ↦ 1) x by
      simp [nodalSpline_def],
    nodalSpline_eq_secantAffineMap hb (fun _ ↦ 1) k hk, TauCeti.secantAffineMap_apply]
  simp

/-- Interpolation property `nodalSpline b u (b j) = u j` under `StrictMono b`. -/
theorem nodalSpline_knot {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) (j : Fin (n + 2)) : nodalSpline b u (b j) = u j := by
  rw [nodalSpline_eq_polygonalInterp hb u
    ⟨hb.monotone (Fin.zero_le j), hb.monotone (Fin.le_last j)⟩,
    TauCeti.polygonalInterp_node hb]

/-- Continuity of `nodalSpline b u` on `[b 0, b (Fin.last (n + 1))]` under `StrictMono b`. -/
theorem continuousOn_nodalSpline {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) :
    ContinuousOn (nodalSpline b u) (Set.Icc (b 0) (b (Fin.last (n + 1)))) :=
  (TauCeti.continuous_polygonalInterp hb u).continuousOn.congr (nodalSpline_eq_polygonalInterp hb u)

/-- Piecewise linearity of `nodalSpline b u` on `[b 0, b (Fin.last (n + 1))]` under
`StrictMono b`. -/
theorem isPLOn_nodalSpline {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) :
    TauCeti.IsPLOn (nodalSpline b u) (Set.Icc (b 0) (b (Fin.last (n + 1)))) :=
  (TauCeti.isPLOn_polygonalInterp hb u _).congr (nodalSpline_eq_polygonalInterp hb u)

end Bases

/-! ### 3. ReLU-to-Nodal Linear Equivalence and Free-Knot Spline Equivalence -/

section Equivalence

private noncomputable def cellSlope {n : ℕ} (b u : Fin (n + 2) → ℝ) (k : Fin (n + 1)) : ℝ :=
  (u k.succ - u k.castSucc) / (b k.succ - b k.castSucc)

private noncomputable def nodalToReLUFun {n : ℕ} (b u : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases (u 0)
    (Fin.cases ((u 1 - u 0) / (b 1 - b 0))
      (fun i : Fin n ↦
        (u i.succ.succ - u i.succ.castSucc) / (b i.succ.succ - b i.succ.castSucc) -
        (u i.castSucc.succ - u i.castSucc.castSucc) / (b i.castSucc.succ - b i.castSucc.castSucc)))

private lemma nodalToReLUFun_succ_eq_cellSlope {n : ℕ} (b u : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    nodalToReLUFun b u k.succ =
      Fin.cases (cellSlope b u 0)
        (fun i : Fin n ↦ cellSlope b u i.succ - cellSlope b u i.castSucc) k := by
  refine Fin.cases ?_ (fun _ ↦ rfl) k
  rw [nodalToReLUFun, Fin.cases_succ, Fin.cases_zero, Fin.cases_zero, cellSlope,
    Fin.succ_zero_eq_one, Fin.castSucc_zero]

private lemma filter_le_succ_eq_insert {n : ℕ} (i : Fin n) :
    Finset.univ.filter (· ≤ i.succ) = insert i.succ (Finset.univ.filter (· ≤ i.castSucc)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [Fin.le_iff_val_le_val, Fin.val_succ]
  constructor
  · intro hj; rcases eq_or_lt_of_le hj with hj_eq | hj_lt
    · exact Or.inl (Fin.ext (by simp [hj_eq]))
    · exact Or.inr (Fin.le_iff_val_le_val.mpr (by rw [Fin.val_castSucc]; omega))
  · rintro (rfl | hj); · simp
    · rw [Fin.le_iff_val_le_val, Fin.val_castSucc] at hj; omega

private lemma sum_filter_le_nodalToReLUFun {n : ℕ} (b u : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    ∑ j ∈ Finset.univ.filter (· ≤ k), nodalToReLUFun b u j.succ = cellSlope b u k := by
  induction k using Fin.induction with
  | zero =>
    rw [show Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} by ext j; simp,
      Finset.sum_singleton, nodalToReLUFun_succ_eq_cellSlope]; rfl
  | succ i ih =>
    rw [filter_le_succ_eq_insert i,
      Finset.sum_insert (by simp [Fin.not_le.mpr i.castSucc_lt_succ]), ih,
      nodalToReLUFun_succ_eq_cellSlope, Fin.cases_succ]; ring

private lemma reluExpansion_nodalToReLUFun_knot {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    reluExpansion b (nodalToReLUFun b u) (b j) = u j := by
  induction j using Fin.induction with
  | zero => rw [reluExpansion_apply_zero hb.monotone]; rfl
  | succ k ih =>
    have hdiff := reluExpansion_sub_knot_eq hb.monotone (nodalToReLUFun b u) k
    rw [ih, sum_filter_le_nodalToReLUFun b u k] at hdiff
    have hne : b k.succ - b k.castSucc ≠ 0 := sub_ne_zero.mpr (hb k.castSucc_lt_succ).ne'
    dsimp only [cellSlope] at hdiff; rw [div_mul_cancel₀ _ hne] at hdiff; linarith

private lemma nodalToReLUFun_reluExpansion {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (c : Fin (n + 2) → ℝ) :
    nodalToReLUFun b (fun j ↦ reluExpansion b c (b j)) = c := by
  let u : Fin (n + 2) → ℝ := fun j ↦ reluExpansion b c (b j)
  have hslope : ∀ k : Fin (n + 1),
      cellSlope b u k = ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ := fun k ↦ by
    have hne : b k.succ - b k.castSucc ≠ 0 := sub_ne_zero.mpr (hb k.castSucc_lt_succ).ne'
    dsimp only [cellSlope, u]
    rw [reluExpansion_sub_knot_eq hb.monotone c k, mul_div_cancel_right₀ _ hne]
  ext idx; refine Fin.cases (reluExpansion_apply_zero hb.monotone c) (fun k ↦ ?_) idx
  rw [nodalToReLUFun_succ_eq_cellSlope]; refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [Fin.cases_zero, hslope 0, show Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} by
      ext j; simp, Finset.sum_singleton]
  · rw [Fin.cases_succ, hslope i.succ, hslope i.castSucc, filter_le_succ_eq_insert i,
      Finset.sum_insert (by simp [Fin.not_le.mpr i.castSucc_lt_succ]), add_sub_cancel_right]

/-- Bundled linear isomorphism `(Fin (n + 2) → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ)` mapping global
ReLU coefficients `c` to nodal values `j ↦ reluExpansion b c (b j)`, with explicit finite-difference
inverse. -/
noncomputable def reluToNodalEquiv {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b) :
    (Fin (n + 2) → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun c j := reluExpansion b c (b j)
  map_add' c₁ c₂ := funext fun j ↦ reluExpansion_add b c₁ c₂ (b j)
  map_smul' r c := funext fun j ↦ reluExpansion_smul b r c (b j)
  invFun := nodalToReLUFun b
  left_inv c := nodalToReLUFun_reluExpansion hb c
  right_inv u := funext fun j ↦ reluExpansion_nodalToReLUFun_knot hb u j

@[simp, grind =] theorem reluToNodalEquiv_apply {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (c : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    reluToNodalEquiv hb c j = reluExpansion b c (b j) := by rfl

@[simp, grind =] theorem reluToNodalEquiv_symm_apply {n : ℕ} {b : Fin (n + 2) → ℝ}
    (hb : StrictMono b) (u : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    (reluToNodalEquiv hb).symm u i =
      Fin.cases (u 0)
        (Fin.cases ((u 1 - u 0) / (b 1 - b 0))
          (fun k : Fin n ↦
            (u k.succ.succ - u k.succ.castSucc) / (b k.succ.succ - b k.succ.castSucc) -
            (u k.castSucc.succ - u k.castSucc.castSucc) /
              (b k.castSucc.succ - b k.castSucc.castSucc))) i := by rfl

theorem reluToNodalEquiv_symm_apply_zero {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) : (reluToNodalEquiv hb).symm u 0 = u 0 := by simp

theorem reluToNodalEquiv_symm_apply_one {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) : (reluToNodalEquiv hb).symm u 1 = (u 1 - u 0) / (b 1 - b 0) := by
  have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := (Fin.succ_zero_eq_one (n := n)).symm
  rw [h1, reluToNodalEquiv_symm_apply, Fin.cases_succ, Fin.cases_zero, ← h1]

theorem reluToNodalEquiv_symm_apply_succ_succ {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : StrictMono b)
    (u : Fin (n + 2) → ℝ) (k : Fin n) :
    (reluToNodalEquiv hb).symm u k.succ.succ =
      (u k.succ.succ - u k.succ.castSucc) / (b k.succ.succ - b k.succ.castSucc) -
      (u k.castSucc.succ - u k.castSucc.castSucc) /
        (b k.castSucc.succ - b k.castSucc.castSucc) := by simp

/-- On `Set.Icc (b 0) (b (Fin.last (n + 1)))`, `nodalSpline b (reluToNodalEquiv hb c)` agrees
pointwise with `reluExpansion b c`. -/
theorem nodalSpline_reluToNodalEquiv_eq_reluExpansion {n : ℕ} {b : Fin (n + 2) → ℝ}
    (hb : StrictMono b) (c : Fin (n + 2) → ℝ) :
    Set.EqOn (nodalSpline b (reluToNodalEquiv hb c)) (reluExpansion b c)
      (Set.Icc (b 0) (b (Fin.last (n + 1)))) := fun x hx ↦ by
  obtain ⟨k, hk⟩ := exists_cell_of_mem_Icc hb hx
  rw [nodalSpline_eq_secantAffineMap hb _ k hk, TauCeti.secantAffineMap_apply]
  have hne : b k.succ - b k.castSucc ≠ 0 := sub_ne_zero.mpr (hb k.castSucc_lt_succ).ne'
  have hslope : (reluToNodalEquiv hb c k.succ - reluToNodalEquiv hb c k.castSucc) /
      (b k.succ - b k.castSucc) = ∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ := by
    rw [reluToNodalEquiv_apply, reluToNodalEquiv_apply, reluExpansion_sub_knot_eq hb.monotone c k,
      mul_div_cancel_right₀ _ hne]
  have hsum_diff : reluExpansion b c x - reluExpansion b c (b k.castSucc) =
      (∑ j ∈ Finset.univ.filter (· ≤ k), c j.succ) * (x - b k.castSucc) := by
    rw [reluExpansion_eqOn_Icc hb.monotone c k hk,
      reluExpansion_eqOn_Icc hb.monotone c k ⟨le_rfl, (hb k.castSucc_lt_succ).le⟩]
    dsimp only; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show ((b k.succ - b k.castSucc)⁻¹ * (x - b k.castSucc)) •
      (reluToNodalEquiv hb c k.succ - reluToNodalEquiv hb c k.castSucc) =
      ((reluToNodalEquiv hb c k.succ - reluToNodalEquiv hb c k.castSucc) /
        (b k.succ - b k.castSucc)) * (x - b k.castSucc) by rw [smul_eq_mul, div_eq_mul_inv]; ring,
    hslope, ← hsum_diff, reluToNodalEquiv_apply]; ring

/-- Dual form of `nodalSpline_reluToNodalEquiv_eq_reluExpansion`: `reluExpansion` at
`(reluToNodalEquiv hb).symm u` agrees with `nodalSpline b u` on `[b 0, b (Fin.last (n + 1))]`. -/
theorem reluExpansion_reluToNodalEquiv_symm_eq_nodalSpline {n : ℕ} {b : Fin (n + 2) → ℝ}
    (hb : StrictMono b) (u : Fin (n + 2) → ℝ) :
    Set.EqOn (reluExpansion b ((reluToNodalEquiv hb).symm u)) (nodalSpline b u)
      (Set.Icc (b 0) (b (Fin.last (n + 1)))) := fun _ hx ↦ by
  have heq := nodalSpline_reluToNodalEquiv_eq_reluExpansion hb ((reluToNodalEquiv hb).symm u) hx
  rw [(reluToNodalEquiv hb).apply_symm_apply u] at heq; exact heq.symm

private lemma exists_superset_finset_Ioo_card_eq {n : ℕ} {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) (S : Finset ℝ), (∀ y ∈ S, y ∈ Set.Ioo a b) → S.card + k = n →
      ∃ T : Finset ℝ, S ⊆ T ∧ (∀ y ∈ T, y ∈ Set.Ioo a b) ∧ T.card = n
  | 0, S, hS, hcard => ⟨S, Finset.Subset.refl S, hS, by omega⟩
  | k + 1, S, hS, hcard => by
    obtain ⟨z, hzIoo, hzS⟩ := ((Set.Ioo_infinite hab).sdiff S.finite_toSet).nonempty
    obtain ⟨T, hST, hTIoo, hTcard⟩ := exists_superset_finset_Ioo_card_eq (n := n) hab k (insert z S)
      (fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hzIoo) (hS y))
      (by rw [Finset.card_insert_of_notMem hzS]; omega)
    exact ⟨T, (Finset.subset_insert z S).trans hST, hTIoo, hTcard⟩

private lemma exists_strictIntervalSubdivision_reluExpansion_of_mem {n : ℕ} {a bEnd : ℝ}
    (hab : a < bEnd) {f : ℝ → ℝ} (hf : f ∈ shallowReLUNetworkSpace n a bEnd) :
    ∃ (knots : Fin (n + 2) → ℝ) (c : Fin (n + 2) → ℝ),
      Order.IsStrictIntervalSubdivision knots a bEnd ∧
        Set.EqOn f (reluExpansion knots c) (Set.Icc a bEnd) := by
  classical
  obtain ⟨c₀, c₁, w, t, ht, heq⟩ := (mem_shallowReLUNetworkSpace_iff).mp hf
  let c₁' : ℝ := c₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ t i = a), w i
  let S : Finset ℝ := (Finset.univ.filter (fun i : Fin n ↦ a < t i)).image t
  have hS_Ioo : ∀ y ∈ S, y ∈ Set.Ioo a bEnd := by
    rintro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(Finset.mem_filter.mp hi).2, (ht i).2⟩
  have hS_card : S.card ≤ n :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Fintype.card_fin n).le)
  obtain ⟨T, hST, hT_Ioo, hT_card⟩ :=
    exists_superset_finset_Ioo_card_eq (n := n) hab (n - S.card) S hS_Ioo (by omega)
  let Q : Finset ℝ := insert a (insert bEnd T)
  have ha_notMem_T : a ∉ T := fun h ↦ (hT_Ioo a h).1.false
  have hb_notMem_T : bEnd ∉ T := fun h ↦ (hT_Ioo bEnd h).2.false
  have hQ_card : Q.card = n + 2 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, ha_notMem_T]),
      Finset.card_insert_of_notMem hb_notMem_T, hT_card]
  let knots : Fin (n + 2) → ℝ := Q.orderEmbOfFin hQ_card
  have haQ : a ∈ Q := Finset.mem_insert_self a _
  have hbQ : bEnd ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self bEnd _)
  have hQ_bounds : ∀ q ∈ Q, a ≤ q ∧ q ≤ bEnd := fun q hq ↦ by
    simp only [Q, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hqT
    exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩, ⟨(hT_Ioo q hqT).1.le, (hT_Ioo q hqT).2.le⟩]
  have h0 : knots 0 = a :=
    (Finset.orderEmbOfFin_zero hQ_card (Nat.succ_pos (n + 1))).trans
      (le_antisymm (Q.min'_le a haQ) (Q.le_min' ⟨a, haQ⟩ a fun q hq ↦ (hQ_bounds q hq).1))
  have hlast : knots (Fin.last (n + 1)) = bEnd :=
    (Finset.orderEmbOfFin_last hQ_card (Nat.succ_pos (n + 1))).trans
      (le_antisymm (Q.max'_le ⟨bEnd, hbQ⟩ bEnd fun q hq ↦ (hQ_bounds q hq).2) (Q.le_max' bEnd hbQ))
  have hsub : Order.IsStrictIntervalSubdivision knots a bEnd :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨(Q.orderEmbOfFin hQ_card).strictMono, h0, hlast⟩
  let weight : ℝ → ℝ := fun y ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ t i = y), w i
  let c : Fin (n + 2) → ℝ :=
    Fin.cases c₀ (Fin.cases c₁' (fun k : Fin n ↦ weight (knots k.succ.castSucc)))
  refine ⟨knots, c, hsub, fun x hx ↦ ?_⟩
  rw [heq hx, reluExpansion_eq_add_sum, Fin.sum_univ_succ]; dsimp only
  change _ = c₀ + (c₁' * relu (x - knots 0) + _); rw [h0]
  have hsum_relu : ∑ k : Fin n, c k.succ.succ * relu (x - knots k.succ.castSucc) =
      ∑ y ∈ T, weight y * relu (x - y) := by
    refine Finset.sum_bij (fun (k : Fin n) _ ↦ knots k.succ.castSucc) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k _
      have hmemQ : knots k.succ.castSucc ∈ Q := by
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin Q hQ_card]; exact Set.mem_range_self _
      have hne_a : knots k.succ.castSucc ≠ a := h0 ▸ (hsub.strictMono (by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]; omega)).ne'
      have hne_b : knots k.succ.castSucc ≠ bEnd := hlast ▸ (hsub.strictMono (by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega)).ne
      simp only [Q, Finset.mem_insert] at hmemQ
      rcases hmemQ with h | h | h; exacts [absurd h hne_a, absurd h hne_b, h]
    · intro k₁ _ k₂ _ hk
      have hv := congrArg Fin.val (hsub.strictMono.injective hk)
      exact Fin.ext (by simpa [Fin.val_castSucc, Fin.val_succ] using hv)
    · intro y hyT
      have hyQ : y ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyT)
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin Q hQ_card, Set.mem_range] at hyQ
      obtain ⟨m, rfl⟩ := hyQ
      have hm0 : m.val ≠ 0 := fun h ↦
        (hT_Ioo (knots m) hyT).1.ne (h0 ▸ congrArg knots (Fin.ext h).symm)
      have hml : m.val ≠ n + 1 := fun h ↦
        (hT_Ioo (knots m) hyT).2.ne' (hlast ▸ congrArg knots (Fin.ext h).symm)
      have := m.isLt
      refine ⟨⟨m.val - 1, by omega⟩, Finset.mem_univ _, congrArg knots (Fin.ext ?_)⟩
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have hsum_T : ∑ y ∈ T, weight y * relu (x - y) = ∑ y ∈ S, weight y * relu (x - y) := by
    rw [← Finset.sum_subset hST]; intro y hyT hyS
    have hzero : Finset.univ.filter (fun i : Fin n ↦ t i = y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hti ↦ hyS <| Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti ▸ (hT_Ioo y hyT).1⟩, hti⟩
    simp [weight, hzero]
  have hsplit : ∑ i : Fin n, w i * relu (x - t i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ t i = a), w i) * relu (x - a) +
        ∑ y ∈ S, weight y * relu (x - y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ t i = a)]; congr 1
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    · rw [show Finset.univ.filter (fun i : Fin n ↦ ¬ t i = a) =
          Finset.univ.filter (fun i : Fin n ↦ a < t i) by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ lt_of_le_of_ne (ht i).1 (Ne.symm h), fun h ↦ h.ne'⟩,
        ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i : Fin n ↦ a < t i))
          (t := S) (g := t) (f := fun i ↦ w i * relu (x - t i))
          (fun i hi ↦ Finset.mem_image_of_mem t hi)]
      refine Finset.sum_congr rfl fun y hyS ↦ ?_
      rw [show (Finset.univ.filter (fun i : Fin n ↦ a < t i)).filter (fun i ↦ t i = y) =
            Finset.univ.filter (fun i : Fin n ↦ t i = y) by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (hS_Ioo y hyS).1, h⟩⟩,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hsum_relu, hsum_T, hsplit]; dsimp only [c₁']; ring

/-- Four-way equivalence for `shallowReLUNetworkSpace n a bEnd` (`a < bEnd`): canonical shallow
ReLU representation, global ReLU expansion, nodal hat-basis spline, and `TauCeti.polygonalInterp`
over strict `(n + 2)`-node subdivisions of `[a, bEnd]`. -/
theorem shallowReLUNetworkSpace_tfae {n : ℕ} {a bEnd : ℝ} (hab : a < bEnd) (f : ℝ → ℝ) :
    [f ∈ shallowReLUNetworkSpace n a bEnd,
     ∃ (knots : Fin (n + 2) → ℝ) (c : Fin (n + 2) → ℝ),
       Order.IsStrictIntervalSubdivision knots a bEnd ∧
         Set.EqOn f (reluExpansion knots c) (Set.Icc a bEnd),
     ∃ (knots : Fin (n + 2) → ℝ) (u : Fin (n + 2) → ℝ),
       Order.IsStrictIntervalSubdivision knots a bEnd ∧
         Set.EqOn f (nodalSpline knots u) (Set.Icc a bEnd),
     ∃ (knots : Fin (n + 2) → ℝ) (u : Fin (n + 2) → ℝ),
       Order.IsStrictIntervalSubdivision knots a bEnd ∧
         Set.EqOn f (TauCeti.polygonalInterp knots u) (Set.Icc a bEnd)].TFAE := by
  tfae_have 1 → 2 := exists_strictIntervalSubdivision_reluExpansion_of_mem hab
  tfae_have 2 → 1 := by
    rintro ⟨knots, c, hsub, heq⟩; rw [mem_shallowReLUNetworkSpace_iff]
    refine ⟨c 0, c 1, fun i ↦ c i.succ.succ, fun i ↦ knots i.succ.castSucc, fun i ↦ ?_, ?_⟩
    · have hlt : i.succ.castSucc < Fin.last (n + 1) := by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
      exact ⟨hsub.isIntervalSubdivision.apply_zero ▸ hsub.strictMono.monotone (Fin.zero_le _),
        hsub.isIntervalSubdivision.apply_last ▸ hsub.strictMono hlt⟩
    · intro x hx
      rw [heq hx, reluExpansion_eq_add_sum, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
        Fin.castSucc_zero, hsub.isIntervalSubdivision.apply_zero]; dsimp only; ring
  tfae_have 2 → 3 := by
    rintro ⟨knots, c, hsub, heq⟩
    refine ⟨knots, reluToNodalEquiv hsub.strictMono c, hsub, fun x hx ↦
      (heq hx).trans (nodalSpline_reluToNodalEquiv_eq_reluExpansion hsub.strictMono c <| by
        rwa [hsub.isIntervalSubdivision.apply_zero, hsub.isIntervalSubdivision.apply_last]).symm⟩
  tfae_have 3 → 2 := by
    rintro ⟨knots, u, hsub, heq⟩
    refine ⟨knots, (reluToNodalEquiv hsub.strictMono).symm u, hsub, fun x hx ↦
      (heq hx).trans (reluExpansion_reluToNodalEquiv_symm_eq_nodalSpline hsub.strictMono u <| by
        rwa [hsub.isIntervalSubdivision.apply_zero, hsub.isIntervalSubdivision.apply_last]).symm⟩
  tfae_have 3 ↔ 4 := by
    constructor <;> rintro ⟨knots, u, hsub, heq⟩ <;> refine ⟨knots, u, hsub, fun x hx ↦ ?_⟩
    · exact (heq hx).trans (nodalSpline_eq_polygonalInterp hsub.strictMono u <| by
        rwa [hsub.isIntervalSubdivision.apply_zero, hsub.isIntervalSubdivision.apply_last])
    · exact (heq hx).trans (nodalSpline_eq_polygonalInterp hsub.strictMono u <| by
        rwa [hsub.isIntervalSubdivision.apply_zero, hsub.isIntervalSubdivision.apply_last]).symm
  tfae_finish

/-- **Free-Knot Spline Equivalence** (nodal hat-basis form): for `a < bEnd`, `f` belongs to
`shallowReLUNetworkSpace n a bEnd` if and only if `f` agrees on `Set.Icc a bEnd` with a nodal
linear spline over a strict `(n + 2)`-node interval subdivision of `[a, bEnd]`. -/
theorem mem_shallowReLUNetworkSpace_iff_exists_nodalSpline {n : ℕ} {a bEnd : ℝ} (hab : a < bEnd)
    {f : ℝ → ℝ} :
    f ∈ shallowReLUNetworkSpace n a bEnd ↔
      ∃ (knots : Fin (n + 2) → ℝ) (u : Fin (n + 2) → ℝ),
        Order.IsStrictIntervalSubdivision knots a bEnd ∧
          Set.EqOn f (nodalSpline knots u) (Set.Icc a bEnd) :=
  (shallowReLUNetworkSpace_tfae hab f).out 1 3

/-- **Free-Knot Spline Equivalence** (`TauCeti.polygonalInterp` form): for `a < bEnd`, `f` belongs
to `shallowReLUNetworkSpace n a bEnd` if and only if `f` agrees on `Set.Icc a bEnd` with
`TauCeti.polygonalInterp knots u` for a strict `(n + 2)`-node interval subdivision of
`[a, bEnd]`. -/
theorem mem_shallowReLUNetworkSpace_iff_exists_polygonalInterp {n : ℕ} {a bEnd : ℝ} (hab : a < bEnd)
    {f : ℝ → ℝ} :
    f ∈ shallowReLUNetworkSpace n a bEnd ↔
      ∃ (knots : Fin (n + 2) → ℝ) (u : Fin (n + 2) → ℝ),
        Order.IsStrictIntervalSubdivision knots a bEnd ∧
          Set.EqOn f (TauCeti.polygonalInterp knots u) (Set.Icc a bEnd) :=
  (shallowReLUNetworkSpace_tfae hab f).out 1 4

/-- Any nodal spline over a strict interval subdivision of `[a, bEnd]` with `m ≤ n` interior knots
belongs to `shallowReLUNetworkSpace n a bEnd`. -/
theorem nodalSpline_mem_shallowReLUNetworkSpace {m n : ℕ} {a bEnd : ℝ}
    {knots : Fin (m + 2) → ℝ} (u : Fin (m + 2) → ℝ) (hmn : m ≤ n)
    (hsub : Order.IsStrictIntervalSubdivision knots a bEnd) :
    nodalSpline knots u ∈ shallowReLUNetworkSpace n a bEnd := by
  have hab : a < bEnd := hsub.lt_of_pos (Nat.succ_pos m)
  exact shallowReLUNetworkSpace_mono hmn hab <|
    (mem_shallowReLUNetworkSpace_iff_exists_nodalSpline hab).mpr ⟨knots, u, hsub, Set.eqOn_refl _ _⟩

/-- Characterization of piecewise linearity (`TauCeti.IsPLOn`) on `[a, bEnd]` (`a < bEnd`): `f` is
piecewise linear on `Set.Icc a bEnd` if and only if `f` belongs to
`shallowReLUNetworkSpace n a bEnd` for some finite width `n : ℕ`. -/
theorem isPLOn_Icc_iff_exists_shallowReLUNetworkSpace {a bEnd : ℝ} (hab : a < bEnd) {f : ℝ → ℝ} :
    TauCeti.IsPLOn f (Set.Icc a bEnd) ↔ ∃ n : ℕ, f ∈ shallowReLUNetworkSpace n a bEnd := by
  constructor
  · intro hf
    obtain ⟨N, s, A, hsub, hA⟩ :=
      (TauCeti.isPLOn_Icc_iff_exists_isStrictIntervalSubdivision hab).mp hf
    refine ⟨N, (mem_shallowReLUNetworkSpace_iff_exists_polygonalInterp hab).mpr
      ⟨s, fun j ↦ f (s j), hsub, fun x hx ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ := exists_cell_of_mem_Icc hsub.strictMono (by
      rwa [hsub.isIntervalSubdivision.apply_zero, hsub.isIntervalSubdivision.apply_last] :
        x ∈ Set.Icc (s 0) (s (Fin.last (N + 1))))
    rw [TauCeti.polygonalInterp_eq_secantAffineMap hsub.strictMono _ k hk, hA k hk]
    have hlt : s k.castSucc < s k.succ := hsub.apply_castSucc_lt_succ k
    have hne : s k.succ - s k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hx_line : x = AffineMap.lineMap (s k.castSucc) (s k.succ)
        ((s k.succ - s k.castSucc)⁻¹ * (x - s k.castSucc)) := by
      rw [AffineMap.lineMap_apply_module']; simp only [smul_eq_mul]; field_simp [hne]; ring
    conv_lhs => rw [hx_line, (A k).apply_lineMap, AffineMap.lineMap_apply_module',
      (hA k ⟨le_rfl, hlt.le⟩).symm, (hA k ⟨hlt.le, le_rfl⟩).symm]
    rw [TauCeti.secantAffineMap_apply]; simp only [smul_eq_mul]; ring
  · rintro ⟨n, hn⟩
    obtain ⟨knots, u, hsub, heq⟩ :=
      (mem_shallowReLUNetworkSpace_iff_exists_polygonalInterp hab).mp hn
    exact (TauCeti.isPLOn_polygonalInterp hsub.strictMono u (Set.Icc a bEnd)).congr heq

end Equivalence

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness: the symmetric piecewise-linear tent function `x ↦ max 0 (1 - |x - 1|)`
on `[0, 2]` with interior knot `1` belongs to `shallowReLUNetworkSpace 1 0 2`. -/
theorem tent_mem_shallowReLUNetworkSpace :
    (fun x : ℝ ↦ max 0 (1 - |x - 1|)) ∈ shallowReLUNetworkSpace 1 0 2 := by
  refine (mem_shallowReLUNetworkSpace_iff).mpr
    ⟨0, 1, ![(-2 : ℝ)], ![(1 : ℝ)], fun i ↦ by fin_cases i; norm_num, fun x hx ↦ ?_⟩
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, relu_def, sub_zero, max_eq_right hx.1]
  rcases le_total x 1 with hx1 | hx1
  · rw [abs_of_nonpos (sub_nonpos.mpr hx1), max_eq_left (sub_nonpos.mpr hx1),
      max_eq_right (by linarith [hx.1])]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hx1), max_eq_right (sub_nonneg.mpr hx1),
      max_eq_right (by linarith [hx.2])]; ring

/-- Non-tautology witness: the strictly convex quadratic `x ↦ x ^ 2` does not belong to
`shallowReLUNetworkSpace 0 0 1` (since functions in `shallowReLUNetworkSpace 0 0 1` are affine on
`[0, 1]`). -/
theorem sq_notMem_shallowReLUNetworkSpace :
    (fun x : ℝ ↦ x ^ 2) ∉ shallowReLUNetworkSpace 0 0 1 := by
  rintro ⟨c₀, c₁, _, _, -, heq⟩
  have eval_at : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 = c₀ + c₁ * x := fun x hx ↦ by
    simpa [relu_def, max_eq_right hx.1] using heq hx
  have h0 := eval_at 0 (by norm_num)
  have h1 := eval_at 1 (by norm_num)
  have hh := eval_at (1 / 2) (by norm_num)
  norm_num at h0 h1 hh; linarith

end Witnesses

end FreeKnotSpline
