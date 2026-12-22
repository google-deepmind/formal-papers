module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Novikov–Yakovenko Hyperplane Intersection Bound for Polynomial ODEs

This module proves the Novikov–Yakovenko theorem bounding the number of isolated intersections
between a compact trajectory segment of an autonomous polynomial vector field on `ℝⁿ` and an
arbitrary affine hyperplane, derives its compact-set uniform corollary, and establishes explicit
low-degree base cases together with hypothesis-sharpness counterexamples.

## Main declarations

- `ODE.novikovYakovenko_hyperplane_intersections`: for every dimension `n : ℕ` and degree bound
  `d : ℕ`, there exists an exponent `B : ℕ` such that for every `r ≥ 0`, every polynomial vector
  field `P : Fin n → MvPolynomial (Fin n) ℝ` of degree at most `d` and coefficients bounded in
  absolute value by `r`, every trajectory `Γ` of `Γ'(t) = P(Γ(t))` on an interval `[t₀, t₁]` of
  length at most `r` remaining in the closed ball of radius `r`, and every affine hyperplane
  `{x | a ⬝ᵥ x + b = 0}` not containing the entire segment `Γ([t₀, t₁])`, the intersection time
  set `Z = {t ∈ [t₀, t₁] | a ⬝ᵥ Γ(t) + b = 0}` is finite with `Z.ncard ≤ (2 + r) ^ B`.
- `ODE.novikovYakovenko_compact_uniform_intersections`: uniform bound over all trajectories of a
  fixed polynomial vector field `P` staying inside a compact set `K` over any time horizon
  `[t₀, t₀ + T₀]` and all non-containing affine hyperplanes.
- `ODE.novikovYakovenko_hyperplane_intersections_deg_zero`: explicit intersection bound for
  constant vector fields (`d = 0`, arbitrary `n`, `B = 0`).
- `ODE.novikovYakovenko_hyperplane_intersections_dim_one_deg_one`: explicit intersection bound for
  one-dimensional affine vector fields (`n = 1, d = 1`, `B = 0`).
- `ODE.not_novikovYakovenko_without_nontrivial`: sharpness counterexample showing that dropping
  the non-containment hypothesis yields an infinite intersection set `[0, 1]`.
- `ODE.not_novikovYakovenko_without_length_bound`: sharpness counterexample (planar unit rotation)
  showing that dropping `t₁ - t₀ ≤ r` breaks every uniform polynomial bound `(2 + r) ^ B`.
- `ODE.not_novikovYakovenko_without_coeff_bound`: sharpness counterexample (fast planar rotation)
  showing that dropping the coefficient bound breaks every uniform polynomial bound `(2 + r) ^ B`.

## References

* Aleksandr Semenov, Alexander Fradkov, *A Priori Integral Persistent Excitation in Conservative
  Polynomial ODEs with Higher-Order Interactions*, arXiv:2607.00091 (2026) (source licensed
  under CC BY 4.0).
* Related companion mechanization (arXiv:2607.00091): https://github.com/Sashkasem/IPE_proof_lean.
-/

public section

noncomputable section

open Set

namespace ODE

/-! ### Section 1: Novikov–Yakovenko Hyperplane Intersection Bound -/

section MainBound

/-- Exponent multi-indices of total degree at most `d` in `n` variables. -/
private abbrev MonomialIdx (n d : ℕ) : Type :=
  {f : Fin n → Fin (d + 1) // ∑ i : Fin n, (f i).val ≤ d}

/-- Universal indeterminate set encoding state coordinates `x_i`, hyperplane parameters `(a_i, b)`,
and polynomial vector field coefficients `c_{i, m}` of degree at most `d`. -/
private abbrev UniversalVar (n d : ℕ) : Type :=
  Fin n ⊕ (Fin n ⊕ Unit ⊕ (Fin n × MonomialIdx n d))

private abbrev xVar {n d : ℕ} (i : Fin n) : UniversalVar n d :=
  Sum.inl i

private abbrev aVar {n d : ℕ} (i : Fin n) : UniversalVar n d :=
  Sum.inr (Sum.inl i)

private abbrev bVar {n d : ℕ} : UniversalVar n d :=
  Sum.inr (Sum.inr (Sum.inl ()))

private abbrev cVar {n d : ℕ} (i : Fin n) (m : MonomialIdx n d) : UniversalVar n d :=
  Sum.inr (Sum.inr (Sum.inr (i, m)))

/-- Convert a bounded multi-index `MonomialIdx n d` into a `Fin n →₀ ℕ` exponent vector. -/
private def monomialIdxToFinsupp {n d : ℕ} (m : MonomialIdx n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (m.val j).val

private lemma monomialIdxToFinsupp_apply {n d : ℕ} (m : MonomialIdx n d) (j : Fin n) :
    monomialIdxToFinsupp m j = (m.val j).val := rfl

private lemma monomialIdxToFinsupp_injective (n d : ℕ) :
    Function.Injective (@monomialIdxToFinsupp n d) := by
  intro m₁ m₂ h
  apply Subtype.ext
  funext j
  apply Fin.ext
  exact DFunLike.congr_fun h j

/-- Generic polynomial vector field of degree at most `d` over the universal polynomial ring. -/
private def polyGen (n d : ℕ) (i : Fin n) : MvPolynomial (UniversalVar n d) ℝ :=
  ∑ m : MonomialIdx n d,
    MvPolynomial.X (cVar i m) * ∏ j : Fin n, MvPolynomial.X (xVar j) ^ (m.val j).val

/-- Formal Lie derivative along the generic polynomial vector field `polyGen n d`. -/
private def lieDeriv (n d : ℕ) (q : MvPolynomial (UniversalVar n d) ℝ) :
    MvPolynomial (UniversalVar n d) ℝ :=
  ∑ i : Fin n, polyGen n d i * MvPolynomial.pderiv (xVar i) q

/-- Iterated formal Lie derivatives of the generic affine functional `a ⬝ᵥ x + b`. -/
private def iterLie (n d : ℕ) : ℕ → MvPolynomial (UniversalVar n d) ℝ
  | 0 => (∑ i : Fin n, MvPolynomial.X (aVar i) * MvPolynomial.X (xVar i)) + MvPolynomial.X bVar
  | k + 1 => lieDeriv n d (iterLie n d k)

/-- Evaluating a multivariate polynomial at any point of the unit `ℓ^∞` cube is bounded in absolute
value by the `ℓ^1` norm of its coefficients. -/
private lemma abs_eval_le_sum_abs_coeff {σ : Type*} [Finite σ]
    (p : MvPolynomial σ ℝ) {f : σ → ℝ} (hf : ∀ v, |f v| ≤ 1) :
    |MvPolynomial.eval f p| ≤ ∑ m ∈ p.support, |p.coeff m| := by
  have : Fintype σ := Fintype.ofFinite σ
  rw [MvPolynomial.eval_eq']
  calc |∑ m ∈ p.support, p.coeff m * ∏ i : σ, f i ^ m i|
      ≤ ∑ m ∈ p.support, |p.coeff m * ∏ i : σ, f i ^ m i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ p.support, |p.coeff m| := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        have hprod : ∏ i : σ, |f i ^ m i| ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ by
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (hf i)
        calc |p.coeff m| * ∏ i : σ, |f i ^ m i|
            ≤ |p.coeff m| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = |p.coeff m| := mul_one _

/-- By Hilbert's Basis Theorem in the Noetherian ring `MvPolynomial (UniversalVar n d) ℝ`, the
ascending chain of ideals generated by `iterLie n d k` stabilizes at some `N₁ ≥ 1`, producing a
universal `ℓ^1` bound `M ≥ 0` on the `N₁`-th derivative over the unit parameter/state cube. -/
private lemma exists_lieDeriv_relation (n d : ℕ) :
    ∃ (N₁ : ℕ) (M : ℝ), 0 < N₁ ∧ 0 ≤ M ∧
      ∀ (f : UniversalVar n d → ℝ), (∀ v, |f v| ≤ 1) →
        |MvPolynomial.eval f (iterLie n d N₁)| ≤
          M * ∑ j : Fin N₁, |MvPolynomial.eval f (iterLie n d j.val)| := by
  classical
  have hnoeth : IsNoetherianRing (MvPolynomial (UniversalVar n d) ℝ) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  let I : ℕ →o Ideal (MvPolynomial (UniversalVar n d) ℝ) :=
    ⟨fun k ↦ Ideal.span (iterLie n d '' Set.Iio k),
     fun _ _ h ↦ Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio h))⟩
  obtain ⟨N₀, hstab⟩ := (monotone_stabilizes_iff_noetherian.mpr hnoeth) I
  let N₁ : ℕ := N₀ + 1
  have hmem_succ : iterLie n d N₁ ∈ I (N₁ + 1) :=
    Ideal.subset_span ⟨N₁, Nat.lt_succ_self N₁, rfl⟩
  have hIeq : I N₁ = I (N₁ + 1) :=
    (hstab N₁ (Nat.le_succ N₀)).symm.trans (hstab (N₁ + 1) (by omega))
  have hmem : iterLie n d N₁ ∈ I N₁ := hIeq.symm ▸ hmem_succ
  have hrange : iterLie n d '' Set.Iio N₁ = Set.range (fun j : Fin N₁ ↦ iterLie n d j.val) := by
    ext q
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨k, hk, hq⟩ ↦ ⟨⟨k, hk⟩, hq⟩, fun ⟨j, hq⟩ ↦ ⟨j.val, j.isLt, hq⟩⟩
  have hmem_range : iterLie n d N₁ ∈ Ideal.span (Set.range fun j : Fin N₁ ↦ iterLie n d j.val) := by
    rw [← hrange]
    exact hmem
  obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem_range
  let M : ℝ := ∑ j : Fin N₁, ∑ m ∈ (h j).support, |(h j).coeff m|
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  refine ⟨N₁, M, Nat.succ_pos N₀, hM_nonneg, fun f hf ↦ ?_⟩
  have hev : MvPolynomial.eval f (iterLie n d N₁) =
      ∑ j : Fin N₁, MvPolynomial.eval f (h j) * MvPolynomial.eval f (iterLie n d j.val) := by
    rw [← hh, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_mul _ _ _
  rw [hev]
  calc |∑ j : Fin N₁, MvPolynomial.eval f (h j) * MvPolynomial.eval f (iterLie n d j.val)|
      ≤ ∑ j : Fin N₁,
          |MvPolynomial.eval f (h j) * MvPolynomial.eval f (iterLie n d j.val)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N₁, M * |MvPolynomial.eval f (iterLie n d j.val)| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hhj : |MvPolynomial.eval f (h j)| ≤ M :=
          (abs_eval_le_sum_abs_coeff (h j) hf).trans <|
            Finset.single_le_sum
              (f := fun k : Fin N₁ ↦ ∑ m ∈ (h k).support, |(h k).coeff m|)
              (fun k _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg _) (Finset.mem_univ j)
        exact mul_le_mul_of_nonneg_right hhj (abs_nonneg _)
    _ = M * ∑ j : Fin N₁, |MvPolynomial.eval f (iterLie n d j.val)| := (Finset.mul_sum ..).symm

/-- Evaluation environment plugging normalized parameters `(aN, bN, cN)` and state `x` into
the universal indeterminates `UniversalVar n d`. -/
private def evalEnv {n d : ℕ} (aN : Fin n → ℝ) (bN : ℝ)
    (cN : Fin n → MonomialIdx n d → ℝ) (x : Fin n → ℝ) : UniversalVar n d → ℝ
  | Sum.inl i => x i
  | Sum.inr (Sum.inl i) => aN i
  | Sum.inr (Sum.inr (Sum.inl ())) => bN
  | Sum.inr (Sum.inr (Sum.inr (i, m))) => cN i m

/-- Evaluating a polynomial of total degree at most `d` reduces to summing over
`MonomialIdx n d`. -/
private lemma eval_eq_sum_monomialIdx {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) :
    MvPolynomial.eval x p =
      ∑ m : MonomialIdx n d,
        p.coeff (monomialIdxToFinsupp m) * ∏ j : Fin n, x j ^ (m.val j).val := by
  classical
  rw [MvPolynomial.eval_eq']
  have hsub : p.support ⊆ Finset.univ.image (@monomialIdxToFinsupp n d) := by
    intro μ hμ
    have hdeg : μ.sum (fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hμ).trans hp
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg
    have hlt : ∀ i : Fin n, μ i < d + 1 := fun i ↦ by
      have hi : μ i ≤ ∑ j : Fin n, μ j :=
        Finset.single_le_sum (f := fun j : Fin n ↦ μ j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact Finset.mem_image.mpr ⟨⟨fun i ↦ ⟨μ i, hlt i⟩, hdeg⟩, Finset.mem_univ _, by ext i; rfl⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ monomialIdxToFinsupp_injective n d h)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · intro μ _ hμ
    rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]

/-- Chain rule for the formal Lie derivative along a trajectory `γ` solving
`γ'_i(τ) = polyGen_i(evalEnv (γ τ))`. -/
private lemma hasDerivAt_eval_lieDeriv {n d : ℕ} (aN : Fin n → ℝ) (bN : ℝ)
    (cN : Fin n → MonomialIdx n d → ℝ) {γ : ℝ → Fin n → ℝ} {τ : ℝ}
    (hγ : ∀ i : Fin n,
      HasDerivAt (fun s ↦ γ s i)
        (MvPolynomial.eval (evalEnv aN bN cN (γ τ)) (polyGen n d i)) τ)
    (q : MvPolynomial (UniversalVar n d) ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) q)
      (MvPolynomial.eval (evalEnv aN bN cN (γ τ)) (lieDeriv n d q)) τ := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have hL : lieDeriv n d (MvPolynomial.C r) = 0 := by simp [lieDeriv]
    simpa [hL] using hasDerivAt_const τ r
  | add p q hp hq =>
    have hL : lieDeriv n d (p + q) = lieDeriv n d p + lieDeriv n d q := by
      simp [lieDeriv, mul_add, Finset.sum_add_distrib]
    simpa [hL] using hp.fun_add hq
  | mul_X p v hp =>
    cases v with
    | inl j =>
      have hL : lieDeriv n d (p * MvPolynomial.X (xVar j)) =
          lieDeriv n d p * MvPolynomial.X (xVar j) + polyGen n d j * p := by
        unfold lieDeriv
        simp only [MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
          mul_assoc]
        congr 1
        rw [Finset.sum_eq_single j]
        · rw [MvPolynomial.pderiv_X_self, mul_one]
        · intro i _ hij
          have hne : (xVar j : UniversalVar n d) ≠ xVar i := fun h ↦ hij (Sum.inl.inj h).symm
          rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hfn :
          (fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) (p * MvPolynomial.X (xVar j))) =
          fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) p * γ s j := by
        funext s; simp [evalEnv, xVar]
      rw [hfn]
      refine (hp.fun_mul (hγ j)).congr_deriv ?_
      rw [hL, map_add, map_mul, map_mul, MvPolynomial.eval_X]
      dsimp only [evalEnv, xVar]; ring
    | inr w =>
      have hL : lieDeriv n d (p * MvPolynomial.X (Sum.inr w)) =
          lieDeriv n d p * MvPolynomial.X (Sum.inr w) := by
        unfold lieDeriv
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : (Sum.inr w : UniversalVar n d) ≠ xVar i := by simp [xVar]
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne, mul_zero, add_zero, mul_assoc]
      have hfn_const : ∀ s, evalEnv aN bN cN (γ s) (Sum.inr w) =
          evalEnv aN bN cN (γ τ) (Sum.inr w) := fun s ↦ by
        rcases w with i | (⟨⟩ | ⟨i, m⟩) <;> rfl
      have hfn : (fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s))
            (p * MvPolynomial.X (Sum.inr w))) =
          fun s ↦ MvPolynomial.eval (evalEnv aN bN cN (γ s)) p *
            evalEnv aN bN cN (γ τ) (Sum.inr w) := by
        funext s; rw [map_mul, MvPolynomial.eval_X, hfn_const s]
      rw [hfn]
      refine (hp.fun_mul (hasDerivAt_const τ _)).congr_deriv ?_
      rw [hL, map_mul, MvPolynomial.eval_X]; ring

/-- Energy uniqueness for a differential inequality of order `N₁`: if `φ_0, …, φ_{N₁ - 1}` satisfy
`φ_k' = φ_{k+1}` on `[0, τ_end]` with `|φ_{N₁}| ≤ M ∑_{j < N₁} |φ_j|`, and all `N₁` components
vanish simultaneously at some `τ₀ ∈ [0, τ_end]`, then `φ_0 ≡ 0` on `[0, τ_end]`. -/
private lemma energy_vanish_of_jet_zero {N₁ : ℕ} {M τ_end : ℝ} {φ : ℕ → ℝ → ℝ}
    (hN₁ : 0 < N₁)
    (hderiv : ∀ k < N₁, ∀ τ ∈ Icc 0 τ_end, HasDerivAt (φ k) (φ (k + 1) τ) τ)
    (hbound : ∀ τ ∈ Icc 0 τ_end, |φ N₁ τ| ≤ M * ∑ j : Fin N₁, |φ j.val τ|)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc 0 τ_end) (hjet : ∀ j : Fin N₁, φ j.val τ₀ = 0) :
    ∀ τ ∈ Icc 0 τ_end, φ 0 τ = 0 := by
  let E : ℝ → ℝ := fun τ ↦ ∑ j : Fin N₁, (φ j.val τ) ^ 2
  let E' : ℝ → ℝ := fun τ ↦ ∑ j : Fin N₁, 2 * φ j.val τ * φ (j.val + 1) τ
  let K : ℝ := 2 + M ^ 2 * (N₁ : ℝ)
  have hE_nonneg : ∀ τ, 0 ≤ E τ := fun τ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_zero : E τ₀ = 0 := by simp [E, hjet]
  have hE_deriv : ∀ τ ∈ Icc 0 τ_end, HasDerivAt E (E' τ) τ := fun τ hτ ↦
    HasDerivAt.fun_sum fun j _ ↦ ((hderiv j.val j.isLt τ hτ).pow 2).congr_deriv (by ring)
  have hE_bound : ∀ τ ∈ Icc 0 τ_end, |E' τ| ≤ K * E τ := by
    intro τ hτ
    have hstep1 : |E' τ| ≤ E τ + ∑ j : Fin N₁, (φ (j.val + 1) τ) ^ 2 := by
      calc |E' τ|
          ≤ ∑ j : Fin N₁, |2 * φ j.val τ * φ (j.val + 1) τ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N₁, ((φ j.val τ) ^ 2 + (φ (j.val + 1) τ) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              nlinarith [sq_nonneg (|φ j.val τ| - |φ (j.val + 1) τ|),
                sq_abs (φ j.val τ), sq_abs (φ (j.val + 1) τ)]
        _ = E τ + ∑ j : Fin N₁, (φ (j.val + 1) τ) ^ 2 := Finset.sum_add_distrib
    have hshift : ∑ j : Fin N₁, (φ (j.val + 1) τ) ^ 2 ≤ E τ + (φ N₁ τ) ^ 2 := by
      have h1 := Finset.sum_range_succ' (fun k ↦ (φ k τ) ^ 2) N₁
      have h2 := Finset.sum_range_succ (fun k ↦ (φ k τ) ^ 2) N₁
      have hfin0 := Fin.sum_univ_eq_sum_range (fun k ↦ (φ k τ) ^ 2) N₁
      have hfin1 := Fin.sum_univ_eq_sum_range (fun k ↦ (φ (k + 1) τ) ^ 2) N₁
      dsimp only [E]; linarith [sq_nonneg (φ 0 τ)]
    have hN_sq : (φ N₁ τ) ^ 2 ≤ M ^ 2 * (N₁ : ℝ) * E τ := by
      have hcs : (∑ j : Fin N₁, |φ j.val τ|) ^ 2 ≤ (N₁ : ℝ) * E τ := by
        simpa [E, sq_abs] using sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Fin N₁))) (f := fun j ↦ |φ j.val τ|)
      have hle : (φ N₁ τ) ^ 2 ≤ M ^ 2 * (∑ j : Fin N₁, |φ j.val τ|) ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hbound τ hτ) 2
      calc (φ N₁ τ) ^ 2 ≤ M ^ 2 * (∑ j : Fin N₁, |φ j.val τ|) ^ 2 := hle
        _ ≤ M ^ 2 * ((N₁ : ℝ) * E τ) := mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
        _ = M ^ 2 * (N₁ : ℝ) * E τ := by ring
    dsimp only [K]; linarith
  have hexp_deriv : ∀ (c : ℝ), ∀ s ∈ Icc 0 τ_end,
      HasDerivAt (fun t ↦ Real.exp (c * t) * E t) (Real.exp (c * s) * (E' s + c * E s)) s := by
    intro c s hs
    have hlin : HasDerivAt (fun t ↦ c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
    refine (((Real.hasDerivAt_exp (c * s)).comp s hlin).fun_mul (hE_deriv s hs)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    ring
  have hE_all_zero : ∀ τ ∈ Icc 0 τ_end, E τ = 0 := by
    intro τ hτ
    rcases le_total τ₀ τ with hle | hle
    · have hsub : Icc τ₀ τ_end ⊆ Icc 0 τ_end := fun s hs ↦ ⟨hτ₀.1.trans hs.1, hs.2⟩
      have hanti : AntitoneOn (fun t ↦ Real.exp (-K * t) * E t) (Icc τ₀ τ_end) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc τ₀ τ_end)
          (fun s hs ↦ (hexp_deriv (-K) s (hsub hs)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hexp_deriv (-K) s (hsub (interior_subset hs))).hasDerivWithinAt)
          fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le <| by
            have := (abs_le.mp (hE_bound s (hsub (interior_subset hs)))).2; linarith
      have hgτ : Real.exp (-K * τ) * E τ = 0 := le_antisymm
        ((hanti ⟨le_refl τ₀, hτ₀.2⟩ ⟨hle, hτ.2⟩ hle).trans_eq (by simp [hE_zero]))
        (mul_nonneg (Real.exp_pos _).le (hE_nonneg τ))
      exact (mul_eq_zero.mp hgτ).resolve_left (Real.exp_ne_zero _)
    · have hsub : Icc 0 τ₀ ⊆ Icc 0 τ_end := fun s hs ↦ ⟨hs.1, hs.2.trans hτ₀.2⟩
      have hmono : MonotoneOn (fun t ↦ Real.exp (K * t) * E t) (Icc 0 τ₀) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ₀)
          (fun s hs ↦ (hexp_deriv K s (hsub hs)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hexp_deriv K s (hsub (interior_subset hs))).hasDerivWithinAt)
          fun s hs ↦ mul_nonneg (Real.exp_pos _).le <| by
            have := (abs_le.mp (hE_bound s (hsub (interior_subset hs)))).1; linarith
      have hgτ : Real.exp (K * τ) * E τ = 0 := le_antisymm
        ((hmono ⟨hτ.1, hle⟩ ⟨hτ₀.1, le_refl τ₀⟩ hle).trans_eq (by simp [hE_zero]))
        (mul_nonneg (Real.exp_pos _).le (hE_nonneg τ))
      exact (mul_eq_zero.mp hgτ).resolve_left (Real.exp_ne_zero _)
  intro τ hτ
  have hsq_le : (φ 0 τ) ^ 2 ≤ E τ :=
    Finset.single_le_sum (f := fun j : Fin N₁ ↦ (φ j.val τ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hN₁⟩ : Fin N₁))
  exact sq_eq_zero_iff.mp (le_antisymm (hsq_le.trans_eq (hE_all_zero τ hτ)) (sq_nonneg _))

/-- Single Rolle step: if `f` has `m + 1` strictly increasing zeros in `[u, v]` and `f' = deriv f`
on `[u, v]`, then `f'` has `m` strictly increasing zeros in `[u, v]`. -/
private lemma rolle_strictMono_step {u v : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ τ ∈ Icc u v, HasDerivAt f (f' τ) τ)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hs_mono : StrictMono s)
    (hs_mem : ∀ i, s i ∈ Icc u v) (hs_zero : ∀ i, f (s i) = 0) :
    ∃ s' : Fin m → ℝ, StrictMono s' ∧ (∀ i, s' i ∈ Icc u v) ∧ (∀ i, f' (s' i) = 0) := by
  have hex : ∀ i : Fin m, ∃ c ∈ Ioo (s i.castSucc) (s i.succ), f' c = 0 := by
    intro i
    have hsub : Icc (s i.castSucc) (s i.succ) ⊆ Icc u v := fun x hx ↦
      ⟨(hs_mem i.castSucc).1.trans hx.1, hx.2.trans (hs_mem i.succ).2⟩
    exact exists_hasDerivAt_eq_zero (hs_mono Fin.castSucc_lt_succ)
      (fun x hx ↦ (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
      ((hs_zero i.castSucc).trans (hs_zero i.succ).symm)
      (fun x hx ↦ hderiv x (hsub ⟨hx.1.le, hx.2.le⟩))
  choose s' hs'_mem hs'_zero using hex
  refine ⟨s', fun i j hij ↦ ?_, fun i ↦ ?_, hs'_zero⟩
  · calc s' i < s i.succ := (hs'_mem i).2
      _ ≤ s j.castSucc := hs_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      _ < s' j := (hs'_mem j).1
  · exact ⟨(hs_mem i.castSucc).1.trans (hs'_mem i).1.le,
      (hs'_mem i).2.le.trans (hs_mem i.succ).2⟩

/-- Mean-value increment bound on `[u, v]`: if `|f'| ≤ L` on `[u, v]`, then
`|f b - f a| ≤ L * (v - u)` for all `a, b ∈ [u, v]`. -/
private lemma abs_sub_le_mul_of_hasDerivAt_Icc {u v L : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ τ ∈ Icc u v, HasDerivAt f (f' τ) τ)
    (hL : ∀ τ ∈ Icc u v, |f' τ| ≤ L)
    {a b : ℝ} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) :
    |f b - f a| ≤ L * (v - u) := by
  have huv : u ≤ v := ha.1.trans ha.2
  have hL_nonneg : 0 ≤ L := (abs_nonneg (f' u)).trans (hL u ⟨le_refl u, huv⟩)
  have hlt : ∀ {x y : ℝ}, x ∈ Icc u v → y ∈ Icc u v → x < y → |f y - f x| ≤ L * (v - u) := by
    intro x y hx hy hxy
    have hsub : Icc x y ⊆ Icc u v := fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (fun z hz ↦ (hderiv z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hderiv z (hsub ⟨hz.1.le, hz.2.le⟩))
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have hdiff : f y - f x = f' c * (y - x) := by
      have h := congrArg (fun z ↦ z * (y - x)) hslope
      rw [div_mul_cancel₀ _ hpos.ne'] at h
      exact h.symm
    rw [hdiff, abs_mul, abs_of_pos hpos]
    exact mul_le_mul (hL c (hsub ⟨hc.1.le, hc.2.le⟩)) (by linarith [hx.1, hy.2]) hpos.le hL_nonneg
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt ha hb hab
  · simpa using mul_nonneg hL_nonneg (sub_nonneg.mpr huv)
  · rw [abs_sub_comm]; exact hlt hb ha hba

/-- Short-interval Rolle bound: on any subinterval `[u, v] ⊆ [0, τ_end]` of length at most
`δ = 1 / (2 * (M * N₁ + 1))`, a non-identically-vanishing solution `φ_0` of the differential
inequality has finitely many zeros, at most `N₁` of them. -/
private lemma short_interval_zero_bound {N₁ : ℕ} {M τ_end u v : ℝ} {φ : ℕ → ℝ → ℝ}
    (hN₁ : 0 < N₁) (hM : 0 ≤ M) (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ τ_end)
    (hlen : v - u ≤ 1 / (2 * (M * (N₁ : ℝ) + 1)))
    (hderiv : ∀ k, ∀ τ ∈ Icc 0 τ_end, HasDerivAt (φ k) (φ (k + 1) τ) τ)
    (hbound : ∀ τ ∈ Icc 0 τ_end, |φ N₁ τ| ≤ M * ∑ j : Fin N₁, |φ j.val τ|)
    (hne : ∃ τ ∈ Icc 0 τ_end, φ 0 τ ≠ 0) :
    let Zuv : Set ℝ := {τ ∈ Icc u v | φ 0 τ = 0}
    Zuv.Finite ∧ Zuv.ncard ≤ N₁ := by
  classical
  intro Zuv
  let δ : ℝ := 1 / (2 * (M * (N₁ : ℝ) + 1))
  have hden_pos : 0 < 2 * (M * (N₁ : ℝ) + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos zero_lt_one hden_pos
  have hδ_le_one : δ ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N₁])
  have hsub_Icc : Icc u v ⊆ Icc 0 τ_end := fun τ hτ ↦ ⟨hu0.trans hτ.1, hτ.2.trans hv⟩
  have hno_seq : ¬ ∃ s : Fin N₁ → ℝ, StrictMono s ∧ ∀ i, s i ∈ Zuv := by
    rintro ⟨s, hs_mono, hs_mem⟩
    have hzeros : ∀ k < N₁,
        ∃ sk : Fin (N₁ - k) → ℝ, StrictMono sk ∧
          (∀ i, sk i ∈ Icc u v) ∧ (∀ i, φ k (sk i) = 0) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨s, hs_mono, fun i ↦ (hs_mem i).1, fun i ↦ (hs_mem i).2⟩
      | succ k ih =>
        intro hk
        obtain ⟨sk, hsk_mono, hsk_mem, hsk_zero⟩ := ih (Nat.lt_of_succ_lt hk)
        have heq : N₁ - (k + 1) + 1 = N₁ - k := by omega
        exact rolle_strictMono_step (fun τ hτ ↦ hderiv k τ (hsub_Icc hτ))
          (fun _ _ hab ↦ hsk_mono hab) (fun i ↦ hsk_mem (Fin.cast heq i))
          (fun i ↦ hsk_zero (Fin.cast heq i))
    have hmax_ex : ∀ k : ℕ, ∃ t ∈ Icc u v, ∀ τ ∈ Icc u v, |φ k τ| ≤ |φ k t| := by
      intro k
      have hcont : ContinuousOn (fun τ ↦ |φ k τ|) (Icc u v) :=
        ContinuousOn.abs fun τ hτ ↦ (hderiv k τ (hsub_Icc hτ)).continuousAt.continuousWithinAt
      obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr huv) hcont
      exact ⟨t, ht, fun τ hτ ↦ hmax hτ⟩
    choose tmax htmax_mem htmax_max using hmax_ex
    let S : ℕ → ℝ := fun k ↦ |φ k (tmax k)|
    have hS_step : ∀ k < N₁, S k ≤ δ * S (k + 1) := by
      intro k hk
      obtain ⟨sk, _, hsk_mem, hsk_zero⟩ := hzeros k hk
      have hpos : 0 < N₁ - k := Nat.sub_pos_of_lt hk
      have hmv := abs_sub_le_mul_of_hasDerivAt_Icc
        (fun τ hτ ↦ hderiv k τ (hsub_Icc hτ)) (fun τ hτ ↦ htmax_max (k + 1) τ hτ)
        (hsk_mem ⟨0, hpos⟩) (htmax_mem k)
      rw [hsk_zero ⟨0, hpos⟩, sub_zero] at hmv
      calc S k ≤ S (k + 1) * (v - u) := hmv
        _ ≤ S (k + 1) * δ := mul_le_mul_of_nonneg_left hlen (abs_nonneg _)
        _ = δ * S (k + 1) := mul_comm _ _
    have hS_le_top : ∀ m, 1 ≤ m → ∀ k, k + m = N₁ → S k ≤ δ * S N₁ := by
      intro m
      induction m with
      | zero => intro h0; omega
      | succ m ih =>
        intro _ k hkm
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa [hkm] using hS_step k (by omega)
        · have hnext := ih (Nat.one_le_iff_ne_zero.mpr hm0) (k + 1) (by omega)
          calc S k ≤ δ * S (k + 1) := hS_step k (by omega)
            _ ≤ δ * (δ * S N₁) := mul_le_mul_of_nonneg_left hnext hδ_pos.le
            _ ≤ 1 * (δ * S N₁) :=
                mul_le_mul_of_nonneg_right hδ_le_one (mul_nonneg hδ_pos.le (abs_nonneg _))
            _ = δ * S N₁ := one_mul _
    have hS_lt : ∀ k < N₁, S k ≤ δ * S N₁ := fun k hk ↦
      hS_le_top (N₁ - k) (by omega) k (by omega)
    have hMNδ : M * (N₁ : ℝ) * δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [mul_one_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hcontr : S N₁ ≤ (1 / 2) * S N₁ := by
      calc S N₁ ≤ M * ∑ j : Fin N₁, |φ j.val (tmax N₁)| :=
            hbound (tmax N₁) (hsub_Icc (htmax_mem N₁))
        _ ≤ M * ∑ j : Fin N₁, S j.val := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ htmax_max j.val (tmax N₁) (htmax_mem N₁)) hM
        _ ≤ M * ∑ _j : Fin N₁, (δ * S N₁) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ hS_lt j.val j.isLt) hM
        _ = (M * (N₁ : ℝ) * δ) * S N₁ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (1 / 2) * S N₁ := mul_le_mul_of_nonneg_right hMNδ (abs_nonneg _)
    have hSN_zero : S N₁ = 0 := by linarith [abs_nonneg (φ N₁ (tmax N₁))]
    have hjet : ∀ j : Fin N₁, φ j.val u = 0 := fun j ↦
      abs_eq_zero.mp <| le_antisymm
        ((htmax_max j.val u ⟨le_refl u, huv⟩).trans ((hS_lt j.val j.isLt).trans_eq
          (by rw [hSN_zero, mul_zero]))) (abs_nonneg _)
    obtain ⟨τ, hτ, hτ_ne⟩ := hne
    exact hτ_ne (energy_vanish_of_jet_zero hN₁ (fun k _ ↦ hderiv k) hbound
      ⟨hu0, huv.trans hv⟩ hjet τ hτ)
  have hfin : Zuv.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N₁
    exact hno_seq ⟨F.orderEmbOfFin hFcard, (F.orderEmbOfFin hFcard).strictMono,
      fun i ↦ hFsub (Finset.orderEmbOfFin_mem F hFcard i)⟩
  refine ⟨hfin, ?_⟩
  by_contra hgt
  have hge : N₁ ≤ hfin.toFinset.card := by rw [← Set.ncard_eq_toFinset_card Zuv hfin]; omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hge
  exact hno_seq ⟨F.orderEmbOfFin hFcard, (F.orderEmbOfFin hFcard).strictMono, fun i ↦
    hfin.mem_toFinset.mp (hFsub (Finset.orderEmbOfFin_mem F hFcard i))⟩

/-- Covering `[0, τ_end]` by intervals of length at most `δ = 1 / (2 * (M * N₁ + 1))` bounds the
total zero count of `φ_0` on `[0, τ_end]` by `(⌈τ_end / δ⌉ + 1) * N₁`. -/
private lemma interval_zero_bound {N₁ : ℕ} {M τ_end : ℝ} {φ : ℕ → ℝ → ℝ}
    (hN₁ : 0 < N₁) (hM : 0 ≤ M) (hτ_end : 0 ≤ τ_end)
    (hderiv : ∀ k, ∀ τ ∈ Icc 0 τ_end, HasDerivAt (φ k) (φ (k + 1) τ) τ)
    (hbound : ∀ τ ∈ Icc 0 τ_end, |φ N₁ τ| ≤ M * ∑ j : Fin N₁, |φ j.val τ|)
    (hne : ∃ τ ∈ Icc 0 τ_end, φ 0 τ ≠ 0) :
    let δ : ℝ := 1 / (2 * (M * (N₁ : ℝ) + 1))
    let Z : Set ℝ := {τ ∈ Icc 0 τ_end | φ 0 τ = 0}
    Z.Finite ∧ Z.ncard ≤ (Nat.ceil (τ_end / δ) + 1) * N₁ := by
  intro δ Z
  have hden_pos : 0 < 2 * (M * (N₁ : ℝ) + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos zero_lt_one hden_pos
  let m : ℕ := Nat.ceil (τ_end / δ) + 1
  let u : Fin m → ℝ := fun k ↦ min τ_end ((k.val : ℝ) * δ)
  let v : Fin m → ℝ := fun k ↦ min τ_end (((k.val : ℝ) + 1) * δ)
  let piece : Fin m → Set ℝ := fun k ↦ {τ ∈ Icc (u k) (v k) | φ 0 τ = 0}
  have hpiece : ∀ k : Fin m, (piece k).Finite ∧ (piece k).ncard ≤ N₁ := by
    intro k
    have hlen : v k - u k ≤ δ := by
      rcases le_total τ_end ((k.val : ℝ) * δ) with hle | hle
      · rw [show u k = τ_end from min_eq_left hle,
          show v k = τ_end from min_eq_left (by nlinarith), sub_self]
        exact hδ_pos.le
      · have hv_le : v k ≤ ((k.val : ℝ) + 1) * δ := min_le_right _ _
        have hu_eq : u k = (k.val : ℝ) * δ := min_eq_right hle
        linarith
    exact short_interval_zero_bound hN₁ hM (le_min hτ_end (by positivity))
      (min_le_min_left τ_end (by nlinarith)) (min_le_left _ _) hlen hderiv hbound hne
  have hcover : Z ⊆ ⋃ k : Fin m, piece k := by
    intro τ hτ
    let j : ℕ := Nat.floor (τ / δ)
    have hj_le_div : (j : ℝ) ≤ τ / δ := Nat.floor_le (div_nonneg hτ.1.1 hδ_pos.le)
    have hdiv_le_ceil : τ / δ ≤ (Nat.ceil (τ_end / δ) : ℝ) :=
      (div_le_div_of_nonneg_right hτ.1.2 hδ_pos.le).trans (Nat.le_ceil _)
    have hj_lt : j < m := by
      have hj_le : j ≤ Nat.ceil (τ_end / δ) := by exact_mod_cast hj_le_div.trans hdiv_le_ceil
      omega
    refine Set.mem_iUnion.mpr ⟨⟨j, hj_lt⟩, ⟨⟨?_, ?_⟩, hτ.2⟩⟩
    · exact (min_le_right _ _).trans ((le_div_iff₀ hδ_pos).mp hj_le_div)
    · exact le_min hτ.1.2 ((div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (τ / δ))).le
  have hunion_fin : (⋃ k : Fin m, piece k).Finite := Set.finite_iUnion fun k ↦ (hpiece k).1
  refine ⟨hunion_fin.subset hcover, ?_⟩
  calc Z.ncard
      ≤ (⋃ k : Fin m, piece k).ncard := Set.ncard_le_ncard hcover hunion_fin
    _ ≤ ∑ k : Fin m, (piece k).ncard := Set.ncard_iUnion_le_of_fintype piece
    _ ≤ ∑ _k : Fin m, N₁ := Finset.sum_le_sum fun k _ ↦ (hpiece k).2
    _ = m * N₁ := by simp

/-- **Novikov–Yakovenko hyperplane intersection bound for polynomial vector fields**
(D. Novikov and S. Yakovenko, *Trajectories of polynomial vector fields and ascending chains of
polynomial ideals*, Annales de l'Institut Fourier 49 (1999), no. 2, 563–609, Theorem 1).

For every dimension `n : ℕ` and degree bound `d : ℕ`, there exists an exponent `B : ℕ` such that
for any `r ≥ 0`, any polynomial vector field `P : Fin n → MvPolynomial (Fin n) ℝ` of total degree
at most `d` whose coefficients satisfy `|(P i).coeff m| ≤ r`, any trajectory `Γ : ℝ → Fin n → ℝ`
solving `Γ'(t) = P(Γ(t))` on `[t₀, t₁]` with `0 ≤ t₁ - t₀ ≤ r` and `‖Γ t‖ ≤ r` on `[t₀, t₁]`, and
any affine functional `x ↦ a ⬝ᵥ x + b` that does not vanish identically along `Γ` on `[t₀, t₁]`,
the zero set `Z = {t ∈ [t₀, t₁] | a ⬝ᵥ Γ t + b = 0}` is finite and satisfies
`(Z.ncard : ℝ) ≤ (2 + r) ^ B`. -/
theorem novikovYakovenko_hyperplane_intersections (n d : ℕ) :
    ∃ B : ℕ, ∀ {r : ℝ}, 0 ≤ r →
      ∀ (P : Fin n → MvPolynomial (Fin n) ℝ),
        (∀ i, (P i).totalDegree ≤ d) →
        (∀ i m, |(P i).coeff m| ≤ r) →
      ∀ {t₀ t₁ : ℝ} {Γ : ℝ → Fin n → ℝ},
        t₀ ≤ t₁ → t₁ - t₀ ≤ r →
        (∀ t ∈ Set.Icc t₀ t₁,
          HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) →
        (∀ t ∈ Set.Icc t₀ t₁, ‖Γ t‖ ≤ r) →
      ∀ (a : Fin n → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ t₁, dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ t₁ | dotProduct a (Γ t) + b = 0}
        Z.Finite ∧ (Z.ncard : ℝ) ≤ (2 + r) ^ B := by
  obtain ⟨N₁, M, hN₁, hM, hrel⟩ := exists_lieDeriv_relation n d
  let C : ℝ := 2 * (M * (N₁ : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := 1 / C
  have hδ_pos : 0 < δ := div_pos zero_lt_one hC_pos
  let K_nat : ℕ := Nat.ceil ((C + 2) * (N₁ : ℝ))
  let B : ℕ := d + 1 + K_nat
  refine ⟨B, ?_⟩
  intro r hr P hdeg hcoeff t₀ t₁ Γ ht₀₁ hlen hΓ hnorm a b hne Z
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht₀₁_lt
  · have hZempty : Z = ∅ := by
      ext t
      simp only [Z, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht hzero
      obtain ⟨t', ht', ht'_ne⟩ := hne
      have ht_eq : t = t₀ := le_antisymm ht.2 ht.1
      have ht'_eq : t' = t₀ := le_antisymm ht'.2 ht'.1
      exact ht'_ne (by rw [ht'_eq, ← ht_eq]; exact hzero)
    simp only [hZempty, Set.ncard_empty, Nat.cast_zero]
    exact ⟨Set.finite_empty, by positivity⟩
  · let R : ℝ := 1 + r
    have hR_ge_one : 1 ≤ R := by dsimp only [R]; linarith
    have hR_pos : 0 < R := by linarith
    let S : ℝ := R ^ d
    have hS_pos : 0 < S := pow_pos hR_pos d
    let τ_end : ℝ := S * (t₁ - t₀)
    have hτ_end_pos : 0 < τ_end := mul_pos hS_pos (sub_pos.mpr ht₀₁_lt)
    let Γs : ℝ → Fin n → ℝ := fun τ ↦ R⁻¹ • Γ (t₀ + τ / S)
    let cN : Fin n → MonomialIdx n d → ℝ := fun i m ↦
      (R * S)⁻¹ * R ^ (∑ j : Fin n, (m.val j).val) * (P i).coeff (monomialIdxToFinsupp m)
    let S_ab : ℝ := max ‖R • a‖ |b|
    have hSab_pos : 0 < S_ab := by
      by_contra hle
      push Not at hle
      have hna0 : ‖R • a‖ = 0 := le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _)
      have hb0 : b = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
      have ha0 : a = 0 := (smul_eq_zero.mp (norm_eq_zero.mp hna0)).resolve_left hR_pos.ne'
      obtain ⟨t', _, ht'_ne⟩ := hne
      exact ht'_ne (by simp [ha0, hb0, dotProduct])
    let aN : Fin n → ℝ := (S_ab⁻¹ * R) • a
    let bN : ℝ := S_ab⁻¹ * b
    have htime_mem : ∀ τ ∈ Icc 0 τ_end, t₀ + τ / S ∈ Icc t₀ t₁ := fun τ hτ ↦
      ⟨by linarith [div_nonneg hτ.1 hS_pos.le],
       by linarith [(div_le_iff₀ hS_pos).mpr (by simpa [τ_end, mul_comm] using hτ.2)]⟩
    have henv_bound :
        ∀ τ ∈ Icc 0 τ_end, ∀ v : UniversalVar n d, |evalEnv aN bN cN (Γs τ) v| ≤ 1 := by
      intro τ hτ v
      rcases v with i | (i | (⟨⟩ | ⟨i, m⟩))
      · dsimp only [evalEnv, Γs, Pi.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hR_pos)]
        have hi : |Γ (t₀ + τ / S) i| ≤ r := by
          simpa [Real.norm_eq_abs] using
            (norm_le_pi_norm (Γ (t₀ + τ / S)) i).trans (hnorm _ (htime_mem τ hτ))
        exact (mul_le_mul_of_nonneg_left (hi.trans (by dsimp only [R]; linarith))
          (inv_nonneg.mpr hR_pos.le)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
      · dsimp only [evalEnv, aN, Pi.smul_apply, smul_eq_mul]
        have hrew : S_ab⁻¹ * R * a i = S_ab⁻¹ * (R • a) i := by
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hSab_pos)]
        have hi : |(R • a) i| ≤ S_ab := by
          have h1 : ‖(R • a) i‖ ≤ ‖R • a‖ := norm_le_pi_norm (R • a) i
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (le_max_left ‖R • a‖ |b|)
        exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hSab_pos.le)).trans_eq
          (inv_mul_cancel₀ hSab_pos.ne')
      · dsimp only [evalEnv, bN]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hSab_pos)]
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hSab_pos.le)).trans_eq
          (inv_mul_cancel₀ hSab_pos.ne')
      · dsimp only [evalEnv, cN]
        have hRS_pos : 0 < R * S := mul_pos hR_pos hS_pos
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hRS_pos),
          abs_of_nonneg (pow_nonneg hR_pos.le _)]
        have hpow : R ^ (∑ j : Fin n, (m.val j).val) ≤ S := pow_le_pow_right₀ hR_ge_one m.property
        have h1 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hRS_pos.le)
        have h2 : |(P i).coeff (monomialIdxToFinsupp m)| ≤ R :=
          (hcoeff i _).trans (by dsimp only [R]; linarith)
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq
          (by field_simp [hR_pos.ne', hS_pos.ne'])
    have hΓs_deriv : ∀ τ ∈ Icc 0 τ_end, ∀ i : Fin n,
        HasDerivAt (fun s ↦ Γs s i)
          (MvPolynomial.eval (evalEnv aN bN cN (Γs τ)) (polyGen n d i)) τ := by
      intro τ hτ i
      have hcoord := (hasDerivAt_pi.mp (hΓ (t₀ + τ / S) (htime_mem τ hτ))) i
      have hlin : HasDerivAt (fun s ↦ t₀ + s / S) S⁻¹ τ := by
        simpa [one_div] using ((hasDerivAt_id τ).div_const S).const_add t₀
      have hscaled : HasDerivAt (fun s ↦ Γs s i)
          (R⁻¹ * (MvPolynomial.eval (Γ (t₀ + τ / S)) (P i) * S⁻¹)) τ := by
        simpa [Γs, Pi.smul_apply, smul_eq_mul] using (hcoord.comp τ hlin).const_mul R⁻¹
      refine hscaled.congr_deriv ?_
      have hpoly : MvPolynomial.eval (evalEnv aN bN cN (Γs τ)) (polyGen n d i) =
          (R * S)⁻¹ * MvPolynomial.eval (Γ (t₀ + τ / S)) (P i) := by
        rw [eval_eq_sum_monomialIdx (hdeg i) (Γ (t₀ + τ / S))]
        simp only [polyGen, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_X, evalEnv,
          xVar, cVar, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hprod : ∏ j : Fin n, (Γ (t₀ + τ / S) j) ^ (m.val j).val =
            R ^ (∑ j : Fin n, (m.val j).val) * ∏ j : Fin n, (Γs τ j) ^ (m.val j).val := by
          have hcoord_eq : ∀ j : Fin n, Γ (t₀ + τ / S) j = R * Γs τ j := fun j ↦ by
            simp [Γs, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hR_pos.ne']
          simp_rw [hcoord_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hprod]; dsimp only [cN]; ring
      rw [hpoly]; field_simp [hR_pos.ne', hS_pos.ne']
    let φ : ℕ → ℝ → ℝ := fun k τ ↦ MvPolynomial.eval (evalEnv aN bN cN (Γs τ)) (iterLie n d k)
    have hφ0 : ∀ τ, φ 0 τ = S_ab⁻¹ * (dotProduct a (Γ (t₀ + τ / S)) + b) := by
      intro τ
      simp only [φ, iterLie, map_add, map_sum, map_mul, MvPolynomial.eval_X, evalEnv, aVar, xVar,
        bVar, dotProduct, aN, bN, Γs, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hR_pos.ne', hSab_pos.ne']
    have hφ_ne : ∃ τ ∈ Icc 0 τ_end, φ 0 τ ≠ 0 := by
      obtain ⟨t', ht', ht'_ne⟩ := hne
      refine ⟨S * (t' - t₀),
        ⟨mul_nonneg hS_pos.le (sub_nonneg.mpr ht'.1),
         mul_le_mul_of_nonneg_left (by linarith [ht'.2]) hS_pos.le⟩, ?_⟩
      rw [hφ0, show t₀ + S * (t' - t₀) / S = t' by field_simp [hS_pos.ne']; ring]
      exact mul_ne_zero (inv_ne_zero hSab_pos.ne') ht'_ne
    obtain ⟨hZs_fin, hZs_card⟩ := interval_zero_bound hN₁ hM hτ_end_pos.le
      (fun k τ hτ ↦ hasDerivAt_eval_lieDeriv aN bN cN (hΓs_deriv τ hτ) (iterLie n d k))
      (fun τ hτ ↦ hrel (evalEnv aN bN cN (Γs τ)) (henv_bound τ hτ)) hφ_ne
    let Zs : Set ℝ := {τ ∈ Icc 0 τ_end | φ 0 τ = 0}
    let ψ : ℝ → ℝ := fun t ↦ S * (t - t₀)
    have hψ_inj : Function.Injective ψ := fun s₁ s₂ h ↦ by
      have := mul_left_cancel₀ hS_pos.ne' h; linarith
    have himg : ψ '' Z = Zs := by
      ext τ
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨mul_nonneg hS_pos.le (sub_nonneg.mpr ht.1.1),
          mul_le_mul_of_nonneg_left (by linarith [ht.1.2]) hS_pos.le⟩, ?_⟩
        rw [hφ0, show t₀ + ψ t / S = t by dsimp only [ψ]; field_simp [hS_pos.ne']; ring,
          ht.2, mul_zero]
      · intro hτ
        refine ⟨t₀ + τ / S, ⟨htime_mem τ hτ.1, ?_⟩, ?_⟩
        · have h0 := hτ.2; rw [hφ0] at h0
          exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hSab_pos.ne')
        · dsimp only [ψ]; field_simp [hS_pos.ne']; ring
    refine ⟨Set.Finite.of_finite_image (by rwa [himg]) hψ_inj.injOn, ?_⟩
    have hcard_le : (Z.ncard : ℝ) ≤ ((Nat.ceil (τ_end / δ) + 1) * N₁ : ℕ) := by
      rw [← Set.ncard_image_of_injective Z hψ_inj, himg]; exact_mod_cast hZs_card
    have hτ_le_pow : τ_end ≤ (2 + r) ^ (d + 1) := by
      calc τ_end ≤ R ^ d * R := mul_le_mul_of_nonneg_left
            (hlen.trans (by dsimp only [R]; linarith)) (pow_nonneg hR_pos.le d)
        _ = R ^ (d + 1) := (pow_succ R d).symm
        _ ≤ (2 + r) ^ (d + 1) := pow_le_pow_left₀ hR_pos.le (by dsimp only [R]; linarith) (d + 1)
    have hpow_ge_one : (1 : ℝ) ≤ (2 + r) ^ (d + 1) := one_le_pow₀ (by linarith)
    have hceil_le : (Nat.ceil (τ_end / δ) : ℝ) + 1 ≤ (2 + r) ^ (d + 1) * (C + 2) := by
      have h1 := Nat.ceil_lt_add_one (div_nonneg hτ_end_pos.le hδ_pos.le)
      have hdiv : τ_end / δ = τ_end * C := by dsimp only [δ]; field_simp [hC_pos.ne']
      nlinarith
    have hK_le : (K_nat : ℝ) ≤ (2 + r) ^ K_nat :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (K_nat : ℝ) ≤ (2 : ℝ) ^ K_nat).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) K_nat)
    calc (Z.ncard : ℝ)
        ≤ (((Nat.ceil (τ_end / δ) + 1) * N₁ : ℕ) : ℝ) := hcard_le
      _ = ((Nat.ceil (τ_end / δ) : ℝ) + 1) * (N₁ : ℝ) := by push_cast; rfl
      _ ≤ ((2 + r) ^ (d + 1) * (C + 2)) * (N₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hceil_le (Nat.cast_nonneg N₁)
      _ = (2 + r) ^ (d + 1) * ((C + 2) * (N₁ : ℝ)) := by ring
      _ ≤ (2 + r) ^ (d + 1) * (K_nat : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      _ ≤ (2 + r) ^ (d + 1) * (2 + r) ^ K_nat :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = (2 + r) ^ B := by rw [← pow_add]

end MainBound

/-! ### Section 2: Compact-Set Uniform Intersection Corollary -/

section CompactUniform

/-- **Uniform hyperplane intersection bound on a compact set.** For any fixed polynomial vector
field `P : Fin n → MvPolynomial (Fin n) ℝ`, any compact set `K ⊆ ℝⁿ`, and any horizon `T₀ ≥ 0`,
there exists a uniform constant `N : ℕ` bounding the number of isolated intersections of any
trajectory segment `Γ : [t₀, t₀ + T₀] → K` of `Γ' = P(Γ)` with any affine hyperplane not
containing the segment. -/
theorem novikovYakovenko_compact_uniform_intersections
    {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ N : ℕ, ∀ {t₀ : ℝ} {Γ : ℝ → Fin n → ℝ},
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀),
        HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) →
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀), Γ t ∈ K) →
      ∀ (a : Fin n → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (Γ t) + b = 0}
        Z.Finite ∧ Z.ncard ≤ N := by
  classical
  let d : ℕ := Finset.univ.sup fun i ↦ (P i).totalDegree
  have hdeg : ∀ i, (P i).totalDegree ≤ d := fun i ↦
    Finset.le_sup (f := fun j ↦ (P j).totalDegree) (Finset.mem_univ i)
  obtain ⟨R_K, hRK_bound⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℝ)
  have hK_norm : ∀ y ∈ K, ‖y‖ ≤ max R_K 0 := fun y hy ↦ by
    have hmem : y ∈ Metric.closedBall (0 : Fin n → ℝ) R_K := hRK_bound hy
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  let R_coeff : ℝ :=
    ∑ i : Fin n, ∑ m ∈ (P i).support, |(P i).coeff m|
  have hR_coeff_nonneg : 0 ≤ R_coeff :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  have hcoeff_bound : ∀ i m, |(P i).coeff m| ≤ R_coeff := by
    intro i m
    by_cases hm : m ∈ (P i).support
    · have hinner :
          |(P i).coeff m| ≤
            ∑ m' ∈ (P i).support, |(P i).coeff m'| :=
        Finset.single_le_sum (f := fun m' ↦ |(P i).coeff m'|)
          (fun m' _ ↦ abs_nonneg _) hm
      have houter :
          (∑ m' ∈ (P i).support, |(P i).coeff m'|) ≤ R_coeff :=
        Finset.single_le_sum
          (f := fun j ↦ ∑ m' ∈ (P j).support, |(P j).coeff m'|)
          (fun j _ ↦ Finset.sum_nonneg fun m' _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact hinner.trans houter
    · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
      exact hR_coeff_nonneg
  let r : ℝ := max T₀ (max (max R_K 0) R_coeff)
  have hr_nonneg : 0 ≤ r := hT₀.trans (le_max_left _ _)
  have hT₀_le : T₀ ≤ r := le_max_left _ _
  have hRK_le : max R_K 0 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hRcoeff_le : R_coeff ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨B, hB⟩ := novikovYakovenko_hyperplane_intersections n d
  refine ⟨Nat.floor ((2 + r) ^ B), ?_⟩
  intro t₀ Γ hΓ hΓK a b hne
  have hres := hB hr_nonneg P hdeg
    (fun i m ↦ (hcoeff_bound i m).trans hRcoeff_le)
    (by linarith : t₀ ≤ t₀ + T₀)
    (by linarith : (t₀ + T₀) - t₀ ≤ r)
    hΓ
    (fun t ht ↦ (hK_norm (Γ t) (hΓK t ht)).trans hRK_le)
    a b hne
  refine ⟨hres.1, Nat.le_floor hres.2⟩

end CompactUniform

/-! ### Section 3: Explicit Low-Degree Base Cases -/

section BaseCases

/-- If a real function `g : ℝ → ℝ` has derivative `0` at every point of `[t₀, t₁]`, then `g` is
constant on `[t₀, t₁]`. -/
private lemma eq_on_Icc_of_hasDerivAt_zero {t₀ t₁ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc t₀ t₁, HasDerivAt g 0 t) :
    ∀ t ∈ Icc t₀ t₁, g t = g t₀ := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hcont : ContinuousOn g (Icc t₀ t) := fun s hs ↦
      (hg s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Ioo t₀ t, HasDerivAt g 0 s := fun s hs ↦
      hg s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont hdiff
    have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : g t - g t₀ = 0 := by
      have h0 : (g t - g t₀) / (t - t₀) = 0 := hc.symm
      exact (div_eq_zero_iff.mp h0).resolve_right hne
    linarith

/-- If a set `Z : Set ℝ` is subsingleton (contains at most one point), then `Z` is finite and
`(Z.ncard : ℝ) ≤ (2 + r) ^ 0`. -/
private lemma finite_and_ncard_le_pow_zero_of_subsingleton {Z : Set ℝ} {r : ℝ}
    (hZ : Z.Subsingleton) : Z.Finite ∧ (Z.ncard : ℝ) ≤ (2 + r) ^ 0 := by
  have hfin : Z.Finite := hZ.finite
  have : Finite Z := hfin.to_subtype
  refine ⟨hfin, ?_⟩
  rw [pow_zero]
  have hle : Z.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hZ
  exact_mod_cast hle

/-- If `f : ℝ → ℝ` has constant derivative `c` on `[t₀, t₁]`, then `f t = f t₀ + c * (t - t₀)`
for all `t ∈ [t₀, t₁]`. -/
private lemma affine_eq_of_hasDerivAt_const {t₀ t₁ c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc t₀ t₁, HasDerivAt f c t) :
    ∀ t ∈ Icc t₀ t₁, f t = f t₀ + c * (t - t₀) := by
  let g : ℝ → ℝ := fun t ↦ f t - c * (t - t₀)
  have hg : ∀ t ∈ Icc t₀ t₁, HasDerivAt g 0 t := by
    intro t ht
    have hlin : HasDerivAt (fun s ↦ c * (s - t₀)) c t := by
      have h1 : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      simpa using h1.const_mul c
    have hsub : HasDerivAt (fun s ↦ f s - c * (s - t₀)) (c - c) t :=
      (hf t ht).fun_sub hlin
    simpa [g] using hsub
  intro t ht
  have heq := eq_on_Icc_of_hasDerivAt_zero hg t ht
  simp only [g, sub_self, mul_zero, sub_zero] at heq
  linarith

/-- Every `MvPolynomial (Fin 1) ℝ` of total degree at most `1` evaluates at `x` to
`p.coeff 0 + p.coeff (Finsupp.single 0 1) * x 0`. -/
private lemma eval_fin1_of_totalDegree_le_one {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ 1) (x : Fin 1 → ℝ) :
    MvPolynomial.eval x p =
      p.coeff 0 + p.coeff (Finsupp.single 0 1) * x 0 := by
  classical
  rw [MvPolynomial.eval_eq']
  have hsub : p.support ⊆ ({0, Finsupp.single (0 : Fin 1) 1} : Finset (Fin 1 →₀ ℕ)) := by
    intro m hm
    have hm_le : m (0 : Fin 1) ≤ 1 := by
      have hsum : m.sum (fun _ e ↦ e) ≤ p.totalDegree :=
        MvPolynomial.le_totalDegree hm
      have h0 : m (0 : Fin 1) ≤ m.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp
      exact (h0.trans hsum).trans hp
    have hcases : m (0 : Fin 1) = 0 ∨ m (0 : Fin 1) = 1 := by omega
    rcases hcases with h0 | h1
    · have hm0 : m = 0 := by
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        exact h0
      simp [hm0]
    · have hm1 : m = Finsupp.single (0 : Fin 1) 1 := by
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        simp [h1]
      simp [hm1]
  rw [Finset.sum_subset hsub]
  · have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single (0 : Fin 1) 1 := by
      intro h
      have hval := DFunLike.congr_fun h (0 : Fin 1)
      simp at hval
    rw [Finset.sum_pair hne]
    simp
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

/-- **Explicit base case `d = 0` (arbitrary dimension `n`).** A constant vector field has affine
trajectories, so every non-identically-vanishing affine functional along `Γ` has at most
`1 = (2 + r) ^ 0` zero on `[t₀, t₁]`. -/
theorem novikovYakovenko_hyperplane_intersections_deg_zero (n : ℕ) :
    ∀ {r : ℝ}, 0 ≤ r →
      ∀ (P : Fin n → MvPolynomial (Fin n) ℝ),
        (∀ i, (P i).totalDegree ≤ 0) →
        (∀ i m, |(P i).coeff m| ≤ r) →
      ∀ {t₀ t₁ : ℝ} {Γ : ℝ → Fin n → ℝ},
        t₀ ≤ t₁ → t₁ - t₀ ≤ r →
        (∀ t ∈ Set.Icc t₀ t₁,
          HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) →
        (∀ t ∈ Set.Icc t₀ t₁, ‖Γ t‖ ≤ r) →
      ∀ (a : Fin n → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ t₁, dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ t₁ | dotProduct a (Γ t) + b = 0}
        Z.Finite ∧ (Z.ncard : ℝ) ≤ (2 + r) ^ 0 := by
  intro r _ P hdeg _ t₀ t₁ Γ _ _ hΓ _ a b hne
  dsimp only
  let v : Fin n → ℝ := fun i ↦ (P i).coeff 0
  have hPconst : ∀ i y, MvPolynomial.eval y (P i) = v i := by
    intro i y
    have h0 : (P i).totalDegree = 0 := Nat.eq_zero_of_le_zero (hdeg i)
    have hC : P i = MvPolynomial.C (v i) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := P i)).mp h0
    rw [hC, MvPolynomial.eval_C]
  let f : ℝ → ℝ := fun t ↦ dotProduct a (Γ t) + b
  have hf_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt f (dotProduct a v) t := by
    intro t ht
    have hcoord : ∀ i : Fin n, HasDerivAt (fun s ↦ Γ s i) (v i) t := by
      intro i
      have hi := (hasDerivAt_pi.mp (hΓ t ht)) i
      simpa [hPconst i (Γ t)] using hi
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, a i * Γ s i)
        (∑ i : Fin n, a i * v i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hcoord i).const_mul (a i)
    simpa [f, dotProduct] using hsum.add_const b
  have hf_affine : ∀ t ∈ Icc t₀ t₁, f t = f t₀ + dotProduct a v * (t - t₀) :=
    affine_eq_of_hasDerivAt_const hf_deriv
  refine finite_and_ncard_le_pow_zero_of_subsingleton ?_
  intro s hs u hu
  rcases eq_or_ne (dotProduct a v) 0 with hc0 | hcne
  · obtain ⟨t_ne, ht_ne, hft_ne⟩ := hne
    have hs0 : f s = 0 := hs.2
    have h1 := hf_affine s hs.1
    have h2 := hf_affine t_ne ht_ne
    rw [hc0, zero_mul, add_zero] at h1 h2
    have : f t_ne = 0 := by linarith
    exact absurd this hft_ne
  · have h1 := hf_affine s hs.1
    have h2 := hf_affine u hu.1
    have hdiff : dotProduct a v * (s - u) = 0 := by
      have hs0 : f s = 0 := hs.2
      have hu0 : f u = 0 := hu.2
      linarith
    have hsu : s - u = 0 := (mul_eq_zero.mp hdiff).resolve_left hcne
    linarith

/-- **Explicit base case `n = 1, d = 1`.** Every solution of a scalar affine ODE
`x'(t) = c₁ x(t) + c₀` on `[t₀, t₁]` is either affine (when `c₁ = 0`) or of the form
`x(t) = -c₀ / c₁ + C * exp(c₁ * t)` (when `c₁ ≠ 0`), hence injective whenever non-constant;
therefore any non-identically-vanishing affine functional `a₀ x(t) + b` has at most
`1 = (2 + r) ^ 0` zero on `[t₀, t₁]`. -/
theorem novikovYakovenko_hyperplane_intersections_dim_one_deg_one :
    ∀ {r : ℝ}, 0 ≤ r →
      ∀ (P : Fin 1 → MvPolynomial (Fin 1) ℝ),
        (∀ i, (P i).totalDegree ≤ 1) →
        (∀ i m, |(P i).coeff m| ≤ r) →
      ∀ {t₀ t₁ : ℝ} {Γ : ℝ → Fin 1 → ℝ},
        t₀ ≤ t₁ → t₁ - t₀ ≤ r →
        (∀ t ∈ Set.Icc t₀ t₁,
          HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) →
        (∀ t ∈ Set.Icc t₀ t₁, ‖Γ t‖ ≤ r) →
      ∀ (a : Fin 1 → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ t₁, dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ t₁ | dotProduct a (Γ t) + b = 0}
        Z.Finite ∧ (Z.ncard : ℝ) ≤ (2 + r) ^ 0 := by
  intro r _ P hdeg _ t₀ t₁ Γ _ _ hΓ _ a b hne
  dsimp only
  let x : ℝ → ℝ := fun t ↦ Γ t 0
  let c₀ : ℝ := (P 0).coeff 0
  let c₁ : ℝ := (P 0).coeff (Finsupp.single 0 1)
  have hx_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt x (c₀ + c₁ * x t) t := by
    intro t ht
    have h0 := (hasDerivAt_pi.mp (hΓ t ht)) 0
    have hev := eval_fin1_of_totalDegree_le_one (hdeg 0) (Γ t)
    simpa [x, c₀, c₁, hev] using h0
  have hdot : ∀ t : ℝ, dotProduct a (Γ t) + b = a 0 * x t + b := by
    intro t
    simp [dotProduct, x]
  refine finite_and_ncard_le_pow_zero_of_subsingleton ?_
  intro s hs u hu
  have ha0 : a 0 ≠ 0 := by
    intro ha
    obtain ⟨t_ne, _, hft_ne⟩ := hne
    have hs0 : a 0 * x s + b = 0 := by simpa [hdot] using hs.2
    rw [ha, zero_mul, zero_add] at hs0
    have hbad : dotProduct a (Γ t_ne) + b = 0 := by rw [hdot, ha, zero_mul, zero_add, hs0]
    exact hft_ne hbad
  have hxs_eq_xu : x s = x u := by
    have hs0 : a 0 * x s + b = 0 := by simpa [hdot] using hs.2
    have hu0 : a 0 * x u + b = 0 := by simpa [hdot] using hu.2
    have hmul : a 0 * (x s - x u) = 0 := by linarith
    have hsub : x s - x u = 0 := (mul_eq_zero.mp hmul).resolve_left ha0
    linarith
  rcases eq_or_ne c₁ 0 with hc1 | hc1
  · have hx_affine : ∀ t ∈ Icc t₀ t₁, x t = x t₀ + c₀ * (t - t₀) :=
      affine_eq_of_hasDerivAt_const (fun t ht ↦ by simpa [hc1] using hx_deriv t ht)
    rcases eq_or_ne c₀ 0 with hc0 | hc0
    · obtain ⟨t_ne, ht_ne, hft_ne⟩ := hne
      have ht_eq : x t_ne = x s := by
        rw [hx_affine t_ne ht_ne, hx_affine s hs.1, hc0]
        ring
      have hs0 : a 0 * x s + b = 0 := by simpa [hdot] using hs.2
      have hbad : dotProduct a (Γ t_ne) + b = 0 := by rw [hdot, ht_eq, hs0]
      exact absurd hbad hft_ne
    · have h1 := hx_affine s hs.1
      have h2 := hx_affine u hu.1
      have hmul : c₀ * (s - u) = 0 := by linarith
      have hsub : s - u = 0 := (mul_eq_zero.mp hmul).resolve_left hc0
      linarith
  · let y : ℝ → ℝ := fun t ↦ (c₁ * x t + c₀) * Real.exp (-c₁ * t)
    have hy_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt y 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun τ ↦ c₁ * x τ + c₀) (c₁ * (c₀ + c₁ * x t)) t :=
        ((hx_deriv t ht).const_mul c₁).add_const c₀
      have h2 : HasDerivAt (fun τ ↦ Real.exp (-c₁ * τ)) (Real.exp (-c₁ * t) * (-c₁)) t := by
        have hlin : HasDerivAt (fun τ ↦ -c₁ * τ) (-c₁) t := by
          simpa using (hasDerivAt_id t).const_mul (-c₁)
        exact (Real.hasDerivAt_exp (-c₁ * t)).comp t hlin
      have hprod := h1.fun_mul h2
      have hzero :
          c₁ * (c₀ + c₁ * x t) * Real.exp (-c₁ * t) +
            (c₁ * x t + c₀) * (Real.exp (-c₁ * t) * -c₁) = 0 := by
        ring
      exact hprod.congr_deriv hzero
    have hy_const : ∀ t ∈ Icc t₀ t₁, y t = y t₀ :=
      eq_on_Icc_of_hasDerivAt_zero hy_deriv
    rcases eq_or_ne (y t₀) 0 with hC0 | hCne
    · obtain ⟨t_ne, ht_ne, hft_ne⟩ := hne
      have hyt_ne : y t_ne = 0 := (hy_const t_ne ht_ne).trans hC0
      have hys : y s = 0 := (hy_const s hs.1).trans hC0
      have ht_lin : c₁ * x t_ne + c₀ = 0 :=
        (mul_eq_zero.mp hyt_ne).resolve_right (Real.exp_ne_zero _)
      have hs_lin : c₁ * x s + c₀ = 0 :=
        (mul_eq_zero.mp hys).resolve_right (Real.exp_ne_zero _)
      have hx_eq : x t_ne = x s := by
        have hmul : c₁ * (x t_ne - x s) = 0 := by linarith
        have hsub : x t_ne - x s = 0 := (mul_eq_zero.mp hmul).resolve_left hc1
        linarith
      have hs0 : a 0 * x s + b = 0 := by simpa [hdot] using hs.2
      have hbad : dotProduct a (Γ t_ne) + b = 0 := by rw [hdot, hx_eq, hs0]
      exact absurd hbad hft_ne
    · have hys : (c₁ * x s + c₀) * Real.exp (-c₁ * s) = y t₀ := hy_const s hs.1
      have hyu : (c₁ * x u + c₀) * Real.exp (-c₁ * u) = y t₀ := hy_const u hu.1
      have hfac_ne : c₁ * x s + c₀ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hys
        exact hCne hys.symm
      have hexp_eq : Real.exp (-c₁ * s) = Real.exp (-c₁ * u) := by
        have hmul : (c₁ * x s + c₀) * Real.exp (-c₁ * s) =
            (c₁ * x s + c₀) * Real.exp (-c₁ * u) := by
          rw [hys, ← hyu, hxs_eq_xu]
        exact mul_left_cancel₀ hfac_ne hmul
      have harg_eq : -c₁ * s = -c₁ * u := Real.exp_injective hexp_eq
      have hmul : c₁ * (s - u) = 0 := by linarith
      have hsub : s - u = 0 := (mul_eq_zero.mp hmul).resolve_left hc1
      linarith

end BaseCases

/-! ### Section 4: Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

section Sharpness

/-- Planar circular rotation `t ↦ ![cos (ω * t), sin (ω * t)]` satisfies the polynomial linear ODE
`Γ'(t) = ![-ω * x₁, ω * x₀]` everywhere on `ℝ` and stays inside the unit ball of `Fin 2 → ℝ`. -/
private lemma hasDerivAt_and_norm_planarRotation (ω : ℝ) :
    let P : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![-MvPolynomial.C ω * MvPolynomial.X 1, MvPolynomial.C ω * MvPolynomial.X 0]
    let Γ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos (ω * t), Real.sin (ω * t)]
    (∀ i, (P i).totalDegree ≤ 1) ∧
    (∀ t : ℝ, HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) ∧
    (∀ t : ℝ, ‖Γ t‖ ≤ 1) := by
  intro P Γ
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [P, Fin.zero_eta, Matrix.cons_val_zero, neg_mul]
      calc (- ((MvPolynomial.C ω : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1)).totalDegree
          = ((MvPolynomial.C ω : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1).totalDegree :=
            MvPolynomial.totalDegree_neg _
        _ ≤ (MvPolynomial.C ω : MvPolynomial (Fin 2) ℝ).totalDegree +
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simp only [P, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      calc ((MvPolynomial.C ω : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0).totalDegree
          ≤ (MvPolynomial.C ω : MvPolynomial (Fin 2) ℝ).totalDegree +
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    fin_cases i
    · have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
        (Real.hasDerivAt_cos (ω * t)).comp t hlin
      simpa [P, Γ, mul_comm] using hcos
    · have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
        (Real.hasDerivAt_sin (ω * t)).comp t hlin
      simpa [P, Γ, mul_comm] using hsin
  · intro t
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · simpa [Γ, Real.norm_eq_abs] using Real.abs_cos_le_one (ω * t)
    · simpa [Γ, Real.norm_eq_abs] using Real.abs_sin_le_one (ω * t)

/-- Cosine vanishes at every odd half-integer multiple `π / 2 + k * π`. -/
private lemma cos_pi_div_two_add_mul_pi (k : ℕ) :
    Real.cos (Real.pi / 2 + (k : ℝ) * Real.pi) = 0 := by
  induction k with
  | zero => simp [Real.cos_pi_div_two]
  | succ j ih =>
    push_cast
    have hstep : Real.pi / 2 + ((j : ℝ) + 1) * Real.pi =
        (Real.pi / 2 + (j : ℝ) * Real.pi) + Real.pi := by ring
    rw [hstep, Real.cos_add_pi, ih, neg_zero]

/-- Lower bound on `Z.ncard` for zeros of `t ↦ cos (ω * t)` on `[0, T]` when `ω > 0` and
`(m : ℝ) * π ≤ ω * T`: the `m` distinct roots `(π / 2 + k * π) / ω` (`k < m`) all lie in `[0, T]`,
forcing `m ≤ Z.ncard` (when `Z` is finite). -/
private lemma le_ncard_cos_zeros {ω T : ℝ} {m : ℕ} (hω : 0 < ω)
    (hT : (m : ℝ) * Real.pi ≤ ω * T) :
    let Z : Set ℝ := {t ∈ Set.Icc 0 T | Real.cos (ω * t) = 0}
    Z.Finite → m ≤ Z.ncard := by
  intro Z hZfin
  let φ : ℕ → ℝ := fun k ↦ (Real.pi / 2 + (k : ℝ) * Real.pi) / ω
  let S : Finset ℕ := Finset.range m
  have hmap : Set.MapsTo φ (S : Set ℕ) Z := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnum_nonneg : 0 ≤ Real.pi / 2 + (k : ℝ) * Real.pi := by positivity
    have hnum_le : Real.pi / 2 + (k : ℝ) * Real.pi ≤ ω * T := by
      have h1 : Real.pi / 2 + (k : ℝ) * Real.pi ≤ ((k : ℝ) + 1) * Real.pi := by linarith
      have h2 : ((k : ℝ) + 1) * Real.pi ≤ (m : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right hk_le hpi.le
      exact (h1.trans h2).trans hT
    refine ⟨⟨div_nonneg hnum_nonneg hω.le, (div_le_iff₀ hω).mpr (by linarith)⟩, ?_⟩
    have harg : ω * φ k = Real.pi / 2 + (k : ℝ) * Real.pi := by
      dsimp only [φ]
      field_simp [hω.ne']
    rw [harg]
    exact cos_pi_div_two_add_mul_pi k
  have hinj : Function.Injective φ := by
    intro j k hjk
    have hmul_ω : φ j * ω = φ k * ω := congrArg (fun z ↦ z * ω) hjk
    dsimp only [φ] at hmul_ω
    rw [div_mul_cancel₀ _ hω.ne', div_mul_cancel₀ _ hω.ne'] at hmul_ω
    have hmul : ((j : ℝ) - (k : ℝ)) * Real.pi = 0 := by linarith
    have hreal : (j : ℝ) = (k : ℝ) := by
      have hsub := (mul_eq_zero.mp hmul).resolve_right Real.pi_ne_zero
      linarith
    exact_mod_cast hreal
  have hsub : φ '' (S : Set ℕ) ⊆ Z := hmap.image_subset
  have hcard_le : (φ '' (S : Set ℕ)).ncard ≤ Z.ncard := Set.ncard_le_ncard hsub hZfin
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range] at hcard_le
  exact hcard_le

/-- **Sharpness of the non-containment hypothesis** under standard Lean axioms. Dropping
`∃ t ∈ [t₀, t₁], a ⬝ᵥ Γ t + b ≠ 0` breaks finiteness of the intersection set: for `n = 1`, `P = 0`,
`Γ = 0`, `a = 1`, `b = 0` on `[0, 1]`, the intersection set equals `[0, 1]` and is infinite. -/
theorem not_novikovYakovenko_without_nontrivial :
    ∃ (P : Fin 1 → MvPolynomial (Fin 1) ℝ) (Γ : ℝ → Fin 1 → ℝ) (a : Fin 1 → ℝ) (b : ℝ),
      (∀ i, (P i).totalDegree ≤ 0) ∧
      (∀ i m, |(P i).coeff m| ≤ 1) ∧
      (0 : ℝ) ≤ 1 ∧ (1 : ℝ) - 0 ≤ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Γ t‖ ≤ 1) ∧
      ¬ ({t ∈ Set.Icc (0 : ℝ) 1 | dotProduct a (Γ t) + b = 0} : Set ℝ).Finite := by
  refine ⟨0, fun _ ↦ 0, fun _ ↦ 1, 0, ?_, ?_, zero_le_one, by norm_num, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i m
    simp
  · intro t _
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : Fin 1 → ℝ)) 0 t := hasDerivAt_const t _
    refine h0.congr_deriv ?_
    ext i
    simp
  · intro t _
    simp
  · have hset :
        {t ∈ Set.Icc (0 : ℝ) 1 | dotProduct (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) + 0 = 0} =
        Set.Icc (0 : ℝ) 1 := by
      ext t
      simp [dotProduct]
    rw [hset]
    exact Set.Icc_infinite zero_lt_one

/-- **Sharpness of the interval-length bound `t₁ - t₀ ≤ r`** under standard Lean axioms. For
every candidate exponent `B : ℕ`, the planar unit-speed rotation `Γ t = ![cos t, sin t]` solving
`Γ' = ![-x₁, x₀]` (`n = 2, d = 1, r = 1`) on `[0, (3 ^ B + 1) * π]` meets the hyperplane
`x₀ = 0` strictly more than `(2 + 1) ^ B = 3 ^ B` times while staying inside the unit ball with
coefficients bounded by `1`. -/
theorem not_novikovYakovenko_without_length_bound (B : ℕ) :
    ∃ (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (t₁ : ℝ) (Γ : ℝ → Fin 2 → ℝ)
      (a : Fin 2 → ℝ) (b : ℝ),
      (∀ i, (P i).totalDegree ≤ 1) ∧
      (∀ i m, |(P i).coeff m| ≤ 1) ∧
      (0 : ℝ) ≤ t₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t₁,
        HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t₁, ‖Γ t‖ ≤ 1) ∧
      (∃ t ∈ Set.Icc (0 : ℝ) t₁, dotProduct a (Γ t) + b ≠ 0) ∧
      ¬ (let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₁ | dotProduct a (Γ t) + b = 0}
        Z.Finite ∧ (Z.ncard : ℝ) ≤ (2 + (1 : ℝ)) ^ B) := by
  let P : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![-MvPolynomial.C (1 : ℝ) * MvPolynomial.X 1, MvPolynomial.C (1 : ℝ) * MvPolynomial.X 0]
  let t₁ : ℝ := ((3 ^ B + 1 : ℕ) : ℝ) * Real.pi
  let Γ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos (1 * t), Real.sin (1 * t)]
  let a : Fin 2 → ℝ := ![1, 0]
  obtain ⟨hdeg, hderiv, hnorm⟩ := hasDerivAt_and_norm_planarRotation 1
  have ht₁_nonneg : (0 : ℝ) ≤ t₁ := by positivity
  refine ⟨P, t₁, Γ, a, 0, hdeg, ?_, ht₁_nonneg, fun t _ ↦ hderiv t, fun t _ ↦ hnorm t, ?_, ?_⟩
  · intro i m
    fin_cases i
    · simp only [P, Fin.zero_eta, Matrix.cons_val_zero, map_one, neg_mul, one_mul,
        AddMonoidAlgebra.coeff_neg, FunLike.coe_neg, Pi.neg_apply, abs_neg, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · simp only [P, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_one, one_mul,
        MvPolynomial.coeff_X]
      split_ifs <;> norm_num
  · refine ⟨0, ⟨le_refl 0, ht₁_nonneg⟩, ?_⟩
    simp [Γ, a, dotProduct, Fin.sum_univ_two]
  · rintro ⟨hfin, hcard⟩
    have hZeq : {t ∈ Set.Icc (0 : ℝ) t₁ | dotProduct a (Γ t) + 0 = 0} =
        {t ∈ Set.Icc (0 : ℝ) t₁ | Real.cos (1 * t) = 0} := by
      ext t
      simp [Γ, a, dotProduct, Fin.sum_univ_two]
    rw [hZeq] at hfin hcard
    have hge : 3 ^ B + 1 ≤
        ({t ∈ Set.Icc (0 : ℝ) t₁ | Real.cos (1 * t) = 0} : Set ℝ).ncard :=
      le_ncard_cos_zeros zero_lt_one (by simp [t₁]) hfin
    have hgeR : ((3 ^ B + 1 : ℕ) : ℝ) ≤
        (({t ∈ Set.Icc (0 : ℝ) t₁ | Real.cos (1 * t) = 0} : Set ℝ).ncard : ℝ) := by
      exact_mod_cast hge
    have hpow : (2 + (1 : ℝ)) ^ B = (3 : ℝ) ^ B := by norm_num
    rw [hpow] at hcard
    push_cast at hgeR
    linarith

/-- **Sharpness of the coefficient bound `|(P i).coeff m| ≤ r`** under standard Lean axioms. For
every candidate exponent `B : ℕ`, the fast planar rotation `Γ t = ![cos (ω * t), sin (ω * t)]`
with `ω = (3 ^ B + 1) * π` solves `Γ' = ![-ω * x₁, ω * x₀]` (`n = 2, d = 1`) on `[0, 1]` while
staying inside the unit ball (`r = 1`), yet meets the hyperplane `x₀ = 0` strictly more than
`(2 + 1) ^ B = 3 ^ B` times. -/
theorem not_novikovYakovenko_without_coeff_bound (B : ℕ) :
    ∃ (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (Γ : ℝ → Fin 2 → ℝ)
      (a : Fin 2 → ℝ) (b : ℝ),
      (∀ i, (P i).totalDegree ≤ 1) ∧
      (0 : ℝ) ≤ 1 ∧ (1 : ℝ) - 0 ≤ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (P i)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Γ t‖ ≤ 1) ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, dotProduct a (Γ t) + b ≠ 0) ∧
      ¬ (let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | dotProduct a (Γ t) + b = 0}
        Z.Finite ∧ (Z.ncard : ℝ) ≤ (2 + (1 : ℝ)) ^ B) := by
  let ω : ℝ := ((3 ^ B + 1 : ℕ) : ℝ) * Real.pi
  let P : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![-MvPolynomial.C ω * MvPolynomial.X 1, MvPolynomial.C ω * MvPolynomial.X 0]
  let Γ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos (ω * t), Real.sin (ω * t)]
  let a : Fin 2 → ℝ := ![1, 0]
  obtain ⟨hdeg, hderiv, hnorm⟩ := hasDerivAt_and_norm_planarRotation ω
  have hω_pos : 0 < ω := by positivity
  refine ⟨P, Γ, a, 0, hdeg, zero_le_one, by norm_num,
    fun t _ ↦ hderiv t, fun t _ ↦ hnorm t, ?_, ?_⟩
  · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    simp [Γ, a, dotProduct, Fin.sum_univ_two]
  · rintro ⟨hfin, hcard⟩
    have hZeq : {t ∈ Set.Icc (0 : ℝ) 1 | dotProduct a (Γ t) + 0 = 0} =
        {t ∈ Set.Icc (0 : ℝ) 1 | Real.cos (ω * t) = 0} := by
      ext t
      simp [Γ, a, dotProduct, Fin.sum_univ_two]
    rw [hZeq] at hfin hcard
    have hge : 3 ^ B + 1 ≤
        ({t ∈ Set.Icc (0 : ℝ) 1 | Real.cos (ω * t) = 0} : Set ℝ).ncard :=
      le_ncard_cos_zeros hω_pos (by simp [ω]) hfin
    have hgeR : ((3 ^ B + 1 : ℕ) : ℝ) ≤
        (({t ∈ Set.Icc (0 : ℝ) 1 | Real.cos (ω * t) = 0} : Set ℝ).ncard : ℝ) := by
      exact_mod_cast hge
    have hpow : (2 + (1 : ℝ)) ^ B = (3 : ℝ) ^ B := by norm_num
    rw [hpow] at hcard
    push_cast at hgeR
    linarith

end Sharpness

end ODE
