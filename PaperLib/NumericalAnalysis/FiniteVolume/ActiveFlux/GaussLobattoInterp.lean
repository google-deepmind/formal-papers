module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor

/-!
# Symmetric Gauss–Lobatto–Legendre Interpolation and Biased Interface Derivatives

Symmetric reference Gauss–Lobatto–Legendre (GLL) nodes, weights, Lagrange shape functions, and
module-valued nodal reconstructions on $[-1/2, 1/2]$ and uniform finite-volume cells
$K_j = [x_{j-1/2}, x_{j+1/2}]$, together with arbitrary-order left- and right-biased interface
derivative operators at $x_{j+1/2}$ and closed-form specializations for degrees $r = 2, 3, 4$.

## Main declarations

* `PaperLib.NumericalAnalysis.ActiveFlux.symmGLLNode`,
  `PaperLib.NumericalAnalysis.ActiveFlux.symmGLLWeight`,
  `PaperLib.NumericalAnalysis.ActiveFlux.cellGLLNode`,
  `PaperLib.NumericalAnalysis.ActiveFlux.cellGLLWeight`,
  `PaperLib.NumericalAnalysis.ActiveFlux.cellGLLQuad`: symmetric GLL nodes in $[-1/2, 1/2]$,
  unit-sum positive weights, affine physical-cell GLL nodes and weights on $K_j$, and
  module-valued cell quadrature exact for polynomials of degree at most $2r - 1$ (`1 ≤ r`).
* `PaperLib.NumericalAnalysis.ActiveFlux.symmGLLBasis`,
  `PaperLib.NumericalAnalysis.ActiveFlux.symmGLLReconstruct`,
  `PaperLib.NumericalAnalysis.ActiveFlux.cellGLLReconstruct`: symmetric GLL Lagrange basis
  polynomials and module-valued reference and physical-cell nodal reconstructions with nodal
  interpolation, constant reproduction, and degree-$r$ polynomial reproduction.
* `PaperLib.NumericalAnalysis.ActiveFlux.leftBiasedGLLDiff`,
  `PaperLib.NumericalAnalysis.ActiveFlux.rightBiasedGLLDiff`: arbitrary-order left- and
  right-biased GLL finite-difference derivative operators at interface $x_{j+1/2}$, with
  linearity, reflection duality, exact vanishing on constants, degree-$r$ polynomial derivative
  exactness, and quantitative $O(\Delta x^r)$ consistency bounds for $C^{r+1}$ functions on
  $K_j$ and $K_{j+1}$.
* `PaperLib.NumericalAnalysis.ActiveFlux.gllLagrange3`,
  `PaperLib.NumericalAnalysis.ActiveFlux.gllLagrange4`,
  `PaperLib.NumericalAnalysis.ActiveFlux.gllLagrange5`,
  `PaperLib.NumericalAnalysis.ActiveFlux.gllDiff4Coeff1`,
  `PaperLib.NumericalAnalysis.ActiveFlux.gllDiff4Coeff2`,
  `PaperLib.NumericalAnalysis.ActiveFlux.gllDiff5Coeff3`,
  `PaperLib.NumericalAnalysis.ActiveFlux.gllDiff5Coeff4`: explicit GLL nodes, Lagrange basis
  polynomials, and one-sided interface derivative stencils for $r = 2, 3, 4$.

## References

* Yongle Liu, Wasilij Barsukow, *An Arbitrarily High-Order Fully Well-balanced Hybrid Finite
  Element-Finite Volume Method for a One-dimensional Blood Flow Model*, arXiv:2404.18124 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open NumericalAnalysis
open scoped Polynomial

namespace PaperLib.NumericalAnalysis.ActiveFlux

/-! ### Private root-uniqueness and reflection helpers -/

private theorem eq_of_strictMono_roots_of_natDegree {n : ℕ} {p : ℝ[X]}
    (hp0 : p ≠ 0) (hdeg : p.natDegree = n) {ξ η : Fin n → ℝ}
    (hξ_mono : StrictMono ξ) (hξ_root : ∀ k, p.eval (ξ k) = 0)
    (hη_mono : StrictMono η) (hη_root : ∀ k, p.eval (η k) = 0) :
    η = ξ := by
  classical
  set S : Finset ℝ := p.roots.toFinset
  have hmem : ∀ (f : Fin n → ℝ), (∀ k, p.eval (f k) = 0) → ∀ k, f k ∈ S := fun f hf k ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hf k))
  have hsub : Finset.univ.image ξ ⊆ S := fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem ξ hξ_root k
  have hcard_le : S.card ≤ n :=
    (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg.le)
  have hcard_ge : n ≤ S.card := by
    calc n = (Finset.univ.image ξ).card := by
          rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ S.card := Finset.card_le_card hsub
  have hcard : S.card = n := le_antisymm hcard_le hcard_ge
  rw [Finset.orderEmbOfFin_unique hcard (hmem η hη_root) hη_mono,
    Finset.orderEmbOfFin_unique hcard (hmem ξ hξ_root) hξ_mono]

private theorem lobattoPoly_ne_zero_and_natDegree {r : ℕ} (hr : 1 ≤ r) :
    (Polynomial.X * (1 - Polynomial.X) * (Quadrature.shiftedLegendreReal r).derivative) ≠ 0 ∧
      (Polynomial.X * (1 - Polynomial.X) *
        (Quadrature.shiftedLegendreReal r).derivative).natDegree = r + 1 := by
  have hX1_ne : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval (1 / 2 : ℝ)) h0; norm_num at hv
  have hX1_deg : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree = 2 := by
    have h1X_ne : (1 - Polynomial.X : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval (0 : ℝ)) h0; norm_num at hv
    have h1X_deg : (1 - Polynomial.X : ℝ[X]).natDegree = 1 := by
      rw [show (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 by
        simp; ring]
      exact Polynomial.natDegree_linear (by norm_num)
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h1X_ne, Polynomial.natDegree_X, h1X_deg]
  by_cases hr1 : r = 1
  · subst hr1
    have hP1 : Quadrature.shiftedLegendreReal 1 = 1 - 2 * Polynomial.X := by
      rw [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre]
      simp [Finset.sum_range_succ]; ring
    have hd1 : (Quadrature.shiftedLegendreReal 1).derivative = Polynomial.C (-2) := by
      rw [hP1]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, Polynomial.derivative_X]
      ext n; rcases n with _ | _ <;> simp
    have hc_ne : (Polynomial.C (-2 : ℝ) : ℝ[X]) ≠ 0 := by simp
    rw [hd1]
    exact ⟨mul_ne_zero hX1_ne hc_ne, by
      rw [Polynomial.natDegree_mul hX1_ne hc_ne, hX1_deg, Polynomial.natDegree_C]⟩
  · have hr2 : 2 ≤ r := by omega
    have hderiv_ne : (Quadrature.shiftedLegendreReal r).derivative ≠ 0 := fun h0 ↦ by
      have hdeg := Polynomial.natDegree_derivative (Quadrature.shiftedLegendreReal r)
      rw [h0, Polynomial.natDegree_zero, Quadrature.natDegree_shiftedLegendreReal] at hdeg
      omega
    exact ⟨mul_ne_zero hX1_ne hderiv_ne, by
      rw [Polynomial.natDegree_mul hX1_ne hderiv_ne, hX1_deg,
        Polynomial.natDegree_derivative, Quadrature.natDegree_shiftedLegendreReal]
      omega⟩

/-! ### 1. Symmetric and Physical-Cell GLL Nodes, Weights, and Quadrature -/

/-- Symmetric reference Gauss–Lobatto–Legendre node $X_k \in [-1/2, 1/2]$, obtained by shifting
the unit-interval GLL node `Quadrature.gaussLobattoUnitNodes r k` by $-1/2$. -/
noncomputable def symmGLLNode (r : ℕ) (k : Fin (r + 1)) : ℝ :=
  Quadrature.gaussLobattoUnitNodes r k - 1 / 2

theorem symmGLLNode_def (r : ℕ) (k : Fin (r + 1)) :
    symmGLLNode r k = Quadrature.gaussLobattoUnitNodes r k - 1 / 2 := by rfl

/-- Symmetric reference Gauss–Lobatto–Legendre quadrature weight on $[-1/2, 1/2]$, equal to the
unit-length weight `(Quadrature.gaussLobattoUnitRule r).weights k`. -/
noncomputable def symmGLLWeight (r : ℕ) (k : Fin (r + 1)) : ℝ :=
  (Quadrature.gaussLobattoUnitRule r).weights k

theorem symmGLLWeight_def (r : ℕ) (k : Fin (r + 1)) :
    symmGLLWeight r k = (Quadrature.gaussLobattoUnitRule r).weights k := by rfl

/-- Physical Gauss–Lobatto–Legendre node $x_{j, k} = x_j + \Delta x \, X_k$ inside the $j$-th
uniform finite-volume cell $K_j = [x_{j-1/2}, x_{j+1/2}]$ of width `dx`. -/
noncomputable def cellGLLNode (dx : ℝ) (j : ℤ) (r : ℕ) (k : Fin (r + 1)) : ℝ :=
  FiniteVolume.cellCenter dx j + dx * symmGLLNode r k

theorem cellGLLNode_def (dx : ℝ) (j : ℤ) (r : ℕ) (k : Fin (r + 1)) :
    cellGLLNode dx j r k = FiniteVolume.cellCenter dx j + dx * symmGLLNode r k := by rfl

/-- Equivalence between the cell-centered and left-edge affine parameterizations of physical GLL
nodes: $x_j + \Delta x \, X_k = x_{j-1/2} + \Delta x \, \hat{\xi}_k$. -/
theorem cellGLLNode_eq_leftEdge_add (dx : ℝ) (j : ℤ) (r : ℕ) (k : Fin (r + 1)) :
    cellGLLNode dx j r k =
      FiniteVolume.cellLeftEdge dx j + dx * Quadrature.gaussLobattoUnitNodes r k := by
  rw [cellGLLNode_def, symmGLLNode_def, FiniteVolume.cellCenter_def,
    FiniteVolume.cellLeftEdge_def]
  ring

/-- Physical Gauss–Lobatto–Legendre quadrature weight $\Delta x \, w_k$ on a uniform cell of
width `dx`. -/
noncomputable def cellGLLWeight (dx : ℝ) (r : ℕ) (k : Fin (r + 1)) : ℝ :=
  dx * symmGLLWeight r k

theorem cellGLLWeight_def (dx : ℝ) (r : ℕ) (k : Fin (r + 1)) :
    cellGLLWeight dx r k = dx * symmGLLWeight r k := by rfl

section CellGLLQuad

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Module-valued $(r + 1)$-point Gauss–Lobatto–Legendre cell quadrature
$\sum_{k=0}^r (\Delta x \, w_k) \cdot v_k$ on a uniform cell of width `dx`. -/
noncomputable def cellGLLQuad (dx : ℝ) (r : ℕ) (vals : Fin (r + 1) → E) : E :=
  ∑ k : Fin (r + 1), cellGLLWeight dx r k • vals k

theorem cellGLLQuad_def (dx : ℝ) (r : ℕ) (vals : Fin (r + 1) → E) :
    cellGLLQuad dx r vals = ∑ k : Fin (r + 1), cellGLLWeight dx r k • vals k := by rfl

@[simp, grind =]
theorem cellGLLQuad_zero_dx (r : ℕ) (vals : Fin (r + 1) → E) : cellGLLQuad 0 r vals = 0 := by
  simp [cellGLLQuad_def, cellGLLWeight_def]

theorem cellGLLQuad_add (dx : ℝ) (r : ℕ) (u v : Fin (r + 1) → E) :
    cellGLLQuad dx r (fun k ↦ u k + v k) = cellGLLQuad dx r u + cellGLLQuad dx r v := by
  simp [cellGLLQuad_def, smul_add, Finset.sum_add_distrib]

theorem cellGLLQuad_sub (dx : ℝ) (r : ℕ) (u v : Fin (r + 1) → E) :
    cellGLLQuad dx r (fun k ↦ u k - v k) = cellGLLQuad dx r u - cellGLLQuad dx r v := by
  simp [cellGLLQuad_def, smul_sub, Finset.sum_sub_distrib]

theorem cellGLLQuad_smul (dx : ℝ) (r : ℕ) (c : ℝ) (vals : Fin (r + 1) → E) :
    cellGLLQuad dx r (fun k ↦ c • vals k) = c • cellGLLQuad dx r vals := by
  simp only [cellGLLQuad_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Relationship between `cellGLLQuad` applied to nodal evaluations on $K_j$ and
`Quadrature.UnitRule.evalInterval` of `Quadrature.gaussLobattoUnitRule r`. -/
theorem cellGLLQuad_eq_evalInterval (dx : ℝ) (j : ℤ) (r : ℕ) (f : ℝ → E) :
    cellGLLQuad dx r (fun k ↦ f (cellGLLNode dx j r k)) =
      (Quadrature.gaussLobattoUnitRule r).evalInterval (FiniteVolume.cellLeftEdge dx j) dx f := by
  rw [cellGLLQuad_def, Quadrature.UnitRule.evalInterval_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cellGLLWeight_def, symmGLLWeight_def, smul_smul, cellGLLNode_eq_leftEdge_add,
    Quadrature.gaussLobattoUnitRule_nodes]

end CellGLLQuad

/-- The initial symmetric GLL node is always $-1/2$. -/
@[simp, grind =]
theorem symmGLLNode_zero (r : ℕ) : symmGLLNode r 0 = -1 / 2 := by
  rw [symmGLLNode_def, Quadrature.gaussLobattoUnitNodes_zero]; ring

/-- For $1 \le r$, the final symmetric GLL node is $1/2$. -/
theorem symmGLLNode_last {r : ℕ} (hr : 1 ≤ r) : symmGLLNode r (Fin.last r) = 1 / 2 := by
  rw [symmGLLNode_def, Quadrature.gaussLobattoUnitNodes_last hr]; ring

/-- The initial physical GLL node on cell $j$ coincides with the left interface $x_{j-1/2}$. -/
@[simp, grind =]
theorem cellGLLNode_zero (dx : ℝ) (j : ℤ) (r : ℕ) :
    cellGLLNode dx j r 0 = FiniteVolume.cellLeftEdge dx j := by
  rw [cellGLLNode_eq_leftEdge_add, Quadrature.gaussLobattoUnitNodes_zero, mul_zero, add_zero]

/-- For $1 \le r$, the final physical GLL node on cell $j$ coincides with the right interface
$x_{j+1/2}$. -/
theorem cellGLLNode_last {r : ℕ} (hr : 1 ≤ r) (dx : ℝ) (j : ℤ) :
    cellGLLNode dx j r (Fin.last r) = FiniteVolume.cellRightEdge dx j := by
  rw [cellGLLNode_eq_leftEdge_add, Quadrature.gaussLobattoUnitNodes_last hr, mul_one]
  linarith [FiniteVolume.cellRightEdge_sub_cellLeftEdge dx j]

/-- For $1 \le r$, the symmetric GLL nodes on $[-1/2, 1/2]$ are strictly increasing. -/
theorem strictMono_symmGLLNode {r : ℕ} (hr : 1 ≤ r) : StrictMono (symmGLLNode r) := fun i k hik ↦ by
  rw [symmGLLNode_def, symmGLLNode_def]
  linarith [Quadrature.strictMono_gaussLobattoUnitNodes hr hik]

/-- For every $r : \mathbb{N}$, the symmetric GLL nodes are pairwise distinct. -/
theorem injective_symmGLLNode (r : ℕ) : Function.Injective (symmGLLNode r) := fun i k h ↦ by
  rw [symmGLLNode_def, symmGLLNode_def] at h
  exact Quadrature.injective_gaussLobattoUnitNodes r (by linarith)

/-- Every symmetric GLL node belongs to $[-1/2, 1/2]$. -/
theorem symmGLLNode_mem_Icc (r : ℕ) (k : Fin (r + 1)) :
    symmGLLNode r k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hk := Quadrature.gaussLobattoUnitNodes_mem_Icc r k
  rw [Set.mem_Icc, symmGLLNode_def]
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

private theorem symmGLLNode_eq_of_strictMono_roots {r : ℕ} (hr : 1 ≤ r)
    {ζ : Fin (r + 1) → ℝ} (hmono : StrictMono ζ)
    (h0 : ζ 0 = -1 / 2) (hlast : ζ (Fin.last r) = 1 / 2)
    (hint : ∀ k : Fin (r + 1), k ≠ 0 → k ≠ Fin.last r →
      (Quadrature.shiftedLegendreReal r).derivative.eval (ζ k + 1 / 2) = 0) :
    symmGLLNode r = ζ := by
  obtain ⟨hω_ne, hω_deg⟩ := lobattoPoly_ne_zero_and_natDegree hr
  let η : Fin (r + 1) → ℝ := fun k ↦ ζ k + 1 / 2
  have hη_mono : StrictMono η := fun i k hik ↦ by dsimp only [η]; linarith [hmono hik]
  have hη_root : ∀ k : Fin (r + 1),
      (Polynomial.X * (1 - Polynomial.X) *
        (Quadrature.shiftedLegendreReal r).derivative).eval (η k) = 0 := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp [show η 0 = 0 by dsimp only [η]; linarith [h0]]
    · by_cases hkl : k = Fin.last r
      · subst hkl; simp [show η (Fin.last r) = 1 by dsimp only [η]; linarith [hlast]]
      · rw [Polynomial.eval_mul, hint k hk0 hkl, mul_zero]
  have hEq : η = Quadrature.gaussLobattoUnitNodes r :=
    eq_of_strictMono_roots_of_natDegree hω_ne hω_deg
      (Quadrature.strictMono_gaussLobattoUnitNodes hr)
      (Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hr) hη_mono hη_root
  ext k
  have hk := (congrFun hEq k).symm
  dsimp only [η] at hk
  rw [symmGLLNode_def, hk]; ring

private theorem eval_derivative_shiftedLegendreReal_one_sub (r : ℕ) (t : ℝ) :
    (Quadrature.shiftedLegendreReal r).derivative.eval (1 - t) =
      (-1 : ℝ) ^ (r + 1) * (Quadrature.shiftedLegendreReal r).derivative.eval t := by
  have hsymm := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq r)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    ← Quadrature.shiftedLegendreReal_def] at hsymm
  have hderiv := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (1 - t)) hsymm.symm
  simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_neg,
    Polynomial.derivative_one, neg_zero, mul_zero, zero_mul, zero_add, Polynomial.derivative_comp,
    Polynomial.derivative_sub, Polynomial.derivative_X, zero_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, sub_sub_cancel] at hderiv
  rw [hderiv, pow_succ]; ring

/-- Reflection symmetry of symmetric GLL nodes: $X_{r - k} = -X_k$ for $1 \le r$. -/
theorem symmGLLNode_rev {r : ℕ} (hr : 1 ≤ r) (k : Fin (r + 1)) :
    symmGLLNode r (Fin.rev k) = -symmGLLNode r k := by
  let ζ : Fin (r + 1) → ℝ := fun m ↦ -symmGLLNode r (Fin.rev m)
  have hmono : StrictMono ζ := fun i m him ↦
    neg_lt_neg (strictMono_symmGLLNode hr (Fin.rev_lt_rev.mpr him))
  have h0 : ζ 0 = -1 / 2 := by simp only [ζ, Fin.rev_zero, symmGLLNode_last hr]; ring
  have hlast : ζ (Fin.last r) = 1 / 2 := by simp only [ζ, Fin.rev_last, symmGLLNode_zero]; ring
  have hint : ∀ m : Fin (r + 1), m ≠ 0 → m ≠ Fin.last r →
      (Quadrature.shiftedLegendreReal r).derivative.eval (ζ m + 1 / 2) = 0 := by
    intro m hm0 hml
    have hrev_gt0 : (0 : Fin (r + 1)) < Fin.rev m := by
      rw [← Fin.rev_last]; exact Fin.rev_lt_rev.mpr (lt_of_le_of_ne (Fin.le_last m) hml)
    have hrev_lt : Fin.rev m < Fin.last r := by
      rw [← Fin.rev_zero]; exact Fin.rev_lt_rev.mpr (Fin.pos_of_ne_zero hm0)
    have ht0 : 0 < Quadrature.gaussLobattoUnitNodes r (Fin.rev m) := by
      rw [← Quadrature.gaussLobattoUnitNodes_zero r]
      exact Quadrature.strictMono_gaussLobattoUnitNodes hr hrev_gt0
    have ht1 : Quadrature.gaussLobattoUnitNodes r (Fin.rev m) < 1 := by
      rw [← Quadrature.gaussLobattoUnitNodes_last hr]
      exact Quadrature.strictMono_gaussLobattoUnitNodes hr hrev_lt
    have hlob := Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hr (Fin.rev m)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X] at hlob
    have hroot : (Quadrature.shiftedLegendreReal r).derivative.eval
        (Quadrature.gaussLobattoUnitNodes r (Fin.rev m)) = 0 :=
      (mul_eq_zero.mp hlob).resolve_left (mul_ne_zero ht0.ne' (sub_ne_zero.mpr ht1.ne'))
    have harg : ζ m + 1 / 2 = 1 - Quadrature.gaussLobattoUnitNodes r (Fin.rev m) := by
      simp only [ζ, symmGLLNode_def]; ring
    rw [harg, eval_derivative_shiftedLegendreReal_one_sub, hroot, mul_zero]
  simpa only [ζ, Fin.rev_rev] using
    congrFun (symmGLLNode_eq_of_strictMono_roots hr hmono h0 hlast hint) (Fin.rev k)

/-- For positive mesh width $\Delta x > 0$ and $1 \le r$, the physical GLL nodes on cell $j$ are
strictly increasing. -/
theorem strictMono_cellGLLNode {dx : ℝ} (hdx : 0 < dx) {r : ℕ} (hr : 1 ≤ r) (j : ℤ) :
    StrictMono (cellGLLNode dx j r) := fun i k hik ↦ by
  rw [cellGLLNode_def, cellGLLNode_def]
  linarith [mul_lt_mul_of_pos_left (strictMono_symmGLLNode hr hik) hdx]

/-- For nonzero mesh width $\Delta x \neq 0$, the physical GLL nodes on cell $j$ are pairwise
distinct. -/
theorem injective_cellGLLNode {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ) :
    Function.Injective (cellGLLNode dx j r) := fun i k h ↦ by
  rw [cellGLLNode_def, cellGLLNode_def, add_right_inj, mul_right_inj' hdx] at h
  exact injective_symmGLLNode r h

/-- For nonnegative mesh width $\Delta x \ge 0$, every physical GLL node on cell $j$ lies in the
closed cell interval $[x_{j-1/2}, x_{j+1/2}]$. -/
theorem cellGLLNode_mem_Icc {dx : ℝ} (hdx : 0 ≤ dx) (j : ℤ) (r : ℕ) (k : Fin (r + 1)) :
    cellGLLNode dx j r k ∈
      Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j) := by
  have hk := Quadrature.gaussLobattoUnitNodes_mem_Icc r k
  have hwidth := FiniteVolume.cellRightEdge_sub_cellLeftEdge dx j
  rw [Set.mem_Icc, cellGLLNode_eq_leftEdge_add]
  exact ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩

/-- For $1 \le r$, every symmetric GLL quadrature weight is strictly positive. -/
theorem symmGLLWeight_pos {r : ℕ} (hr : 1 ≤ r) (k : Fin (r + 1)) : 0 < symmGLLWeight r k :=
  Quadrature.isPositive_gaussLobattoUnitRule hr k

/-- For $\Delta x > 0$ and $1 \le r$, every physical GLL cell quadrature weight is strictly
positive. -/
theorem cellGLLWeight_pos {dx : ℝ} (hdx : 0 < dx) {r : ℕ} (hr : 1 ≤ r) (k : Fin (r + 1)) :
    0 < cellGLLWeight dx r k := by
  rw [cellGLLWeight_def]; exact mul_pos hdx (symmGLLWeight_pos hr k)

/-- For $1 \le r$, the symmetric GLL weights sum to $1$. -/
theorem sum_symmGLLWeight {r : ℕ} (hr : 1 ≤ r) : ∑ k, symmGLLWeight r k = 1 :=
  (Quadrature.isExactOfDegree_gaussLobattoUnitRule hr).sum_weights

/-- For $1 \le r$, the physical GLL weights on a cell of width `dx` sum to `dx`. -/
theorem sum_cellGLLWeight {r : ℕ} (hr : 1 ≤ r) (dx : ℝ) : ∑ k, cellGLLWeight dx r k = dx := by
  simp_rw [cellGLLWeight_def]; rw [← Finset.mul_sum, sum_symmGLLWeight hr, mul_one]

/-- For $1 \le r$, `cellGLLQuad` integrates constant module states to `dx • c`. -/
theorem cellGLLQuad_const {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ} (hr : 1 ≤ r)
    (dx : ℝ) (c : E) : cellGLLQuad dx r (fun _ ↦ c) = dx • c := by
  rw [cellGLLQuad_def, ← Finset.sum_smul, sum_cellGLLWeight hr]

/-- **Physical-cell GLL polynomial quadrature exactness**: for $1 \le r$, the $(r + 1)$-point
cell GLL quadrature rule integrates every real polynomial $p$ of degree at most $2r - 1$
exactly over $[x_{j-1/2}, x_{j+1/2}]$. -/
theorem cellGLLQuad_eval_poly_eq_integral {r : ℕ} (hr : 1 ≤ r) (dx : ℝ) (j : ℤ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * r - 1) :
    cellGLLQuad dx r (fun k ↦ p.eval (cellGLLNode dx j r k)) =
      ∫ x in FiniteVolume.cellLeftEdge dx j..FiniteVolume.cellRightEdge dx j, p.eval x := by
  rw [cellGLLQuad_eq_evalInterval dx j r (fun x ↦ p.eval x),
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule hr).evalInterval_poly
      (FiniteVolume.cellLeftEdge dx j) dx hp,
    show FiniteVolume.cellLeftEdge dx j + dx = FiniteVolume.cellRightEdge dx j by
      linarith [FiniteVolume.cellRightEdge_sub_cellLeftEdge dx j]]

/-- **Symmetric GLL polynomial quadrature exactness**: for $1 \le r$, the $(r + 1)$-point
symmetric GLL quadrature rule integrates every real polynomial $p$ of degree at most $2r - 1$
exactly over $[-1/2, 1/2]$. -/
theorem sum_symmGLLWeight_mul_eval_eq_integral {r : ℕ} (hr : 1 ≤ r) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * r - 1) :
    ∑ k : Fin (r + 1), symmGLLWeight r k * p.eval (symmGLLNode r k) =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), p.eval ξ := by
  have hcell := cellGLLQuad_eval_poly_eq_integral hr 1 0 hp
  have hl : FiniteVolume.cellLeftEdge 1 0 = -1 / 2 := by
    rw [FiniteVolume.cellLeftEdge_def]; norm_num
  have hr_edge : FiniteVolume.cellRightEdge 1 0 = 1 / 2 := by
    rw [FiniteVolume.cellRightEdge_def]; norm_num
  have hnode : ∀ k : Fin (r + 1), cellGLLNode 1 0 r k = symmGLLNode r k := fun k ↦ by
    rw [cellGLLNode_def, FiniteVolume.cellCenter_zero, zero_add, one_mul]
  rw [cellGLLQuad_def, hl, hr_edge] at hcell
  simpa [cellGLLWeight_def, hnode, smul_eq_mul] using hcell

/-! ### 2. Symmetric GLL Lagrange Basis and Module-Valued Reconstruction -/

/-- The $k$-th Lagrange basis polynomial on $[-1/2, 1/2]$ associated with the symmetric GLL nodes
`symmGLLNode r`. -/
noncomputable def symmGLLBasis (r : ℕ) (k : Fin (r + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (symmGLLNode r) k

theorem symmGLLBasis_def (r : ℕ) (k : Fin (r + 1)) :
    symmGLLBasis r k = Lagrange.basis Finset.univ (symmGLLNode r) k := by rfl

@[simp, grind =]
theorem eval_symmGLLBasis_self (r : ℕ) (k : Fin (r + 1)) :
    (symmGLLBasis r k).eval (symmGLLNode r k) = 1 :=
  Lagrange.eval_basis_self (injective_symmGLLNode r).injOn (Finset.mem_univ k)

/-- Evaluating `symmGLLBasis r k` at any distinct symmetric GLL node `symmGLLNode r m` gives
zero. -/
theorem eval_symmGLLBasis_of_ne {r : ℕ} {k m : Fin (r + 1)} (h : k ≠ m) :
    (symmGLLBasis r k).eval (symmGLLNode r m) = 0 :=
  Lagrange.eval_basis_of_ne h (Finset.mem_univ m)

@[simp, grind =]
theorem natDegree_symmGLLBasis (r : ℕ) (k : Fin (r + 1)) :
    (symmGLLBasis r k).natDegree = r := by
  rw [symmGLLBasis_def, Lagrange.natDegree_basis (injective_symmGLLNode r).injOn
    (Finset.mem_univ k)]
  simp

/-- Partition of unity for the symmetric GLL Lagrange basis polynomials:
$\sum_{k=0}^r L_k(\xi) = 1$ in $\mathbb{R}[X]$. -/
theorem sum_symmGLLBasis (r : ℕ) : ∑ k : Fin (r + 1), symmGLLBasis r k = 1 :=
  Lagrange.sum_basis (injective_symmGLLNode r).injOn Finset.univ_nonempty

/-- Each symmetric GLL weight equals the integral of the corresponding symmetric GLL Lagrange
basis polynomial over $[-1/2, 1/2]$. -/
theorem integral_symmGLLBasis (r : ℕ) (k : Fin (r + 1)) :
    ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (symmGLLBasis r k).eval ξ = symmGLLWeight r k := by
  rw [symmGLLWeight_def, Quadrature.gaussLobattoUnitRule_weights]
  have hnodes : Quadrature.gaussLobattoUnitNodes r =
      fun m ↦ (1 / 2 : ℝ) + 1 * symmGLLNode r m := by ext m; rw [symmGLLNode_def]; ring
  have hfun : ∀ t : ℝ,
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes r) k).eval t =
        (symmGLLBasis r k).eval (t - 1 / 2) := fun t ↦ by
    rw [hnodes, show t = (1 / 2 : ℝ) + 1 * (t - 1 / 2) by ring,
      Lagrange.eval_basis_affine one_ne_zero k (t - 1 / 2), symmGLLBasis_def]
    ring_nf
  simp_rw [hfun]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (f := fun ξ ↦ (symmGLLBasis r k).eval ξ) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1)
  norm_num at hcomp
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring]
  exact hcomp.symm

private theorem eq_symmGLLBasis_of_eval {r : ℕ} {k : Fin (r + 1)} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ r)
    (heval : ∀ m : Fin (r + 1), p.eval (symmGLLNode r m) = if k = m then 1 else 0) :
    p = symmGLLBasis r k := by
  have hlt : p.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
  rw [Lagrange.eq_interpolate (injective_symmGLLNode r).injOn hlt (f := p),
    Lagrange.interpolate_apply]
  simp_rw [heval, ← symmGLLBasis_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, map_one, one_mul]
  have hzero : ∑ x ∈ Finset.univ.erase k,
      Polynomial.C (if k = x then (1 : ℝ) else 0) * symmGLLBasis r x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hne : k ≠ x := (Finset.mem_erase.mp hx).1.symm
      simp [hne]
  rw [hzero, add_zero]

/-- Reflection identity for symmetric GLL Lagrange basis polynomials (`1 ≤ r`):
$L_{r - k}(X) = L_k(-X)$. -/
theorem symmGLLBasis_rev_eq_comp_neg {r : ℕ} (hr : 1 ≤ r) (k : Fin (r + 1)) :
    symmGLLBasis r (Fin.rev k) = (symmGLLBasis r k).comp (-Polynomial.X) := by
  symm
  refine eq_symmGLLBasis_of_eval ?_ fun m ↦ ?_
  · refine Polynomial.natDegree_comp_le.trans ?_
    rw [natDegree_symmGLLBasis, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  · rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← symmGLLNode_rev hr m]
    by_cases hkm : Fin.rev k = m
    · subst hkm; simp
    · have hk_ne : k ≠ Fin.rev m := fun h ↦ hkm (by rw [h, Fin.rev_rev])
      simp [hkm, eval_symmGLLBasis_of_ne hk_ne]

/-- Reflection identity for derivatives of symmetric GLL Lagrange basis polynomials (`1 ≤ r`):
$L_{r - k}'(-\xi) = -L_k'(\xi)$. -/
theorem eval_derivative_symmGLLBasis_rev {r : ℕ} (hr : 1 ≤ r) (k : Fin (r + 1)) (ξ : ℝ) :
    (symmGLLBasis r (Fin.rev k)).derivative.eval (-ξ) = -(symmGLLBasis r k).derivative.eval ξ := by
  rw [symmGLLBasis_rev_eq_comp_neg hr k, Polynomial.derivative_comp]; simp

section Reconstruct

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Module-valued Lagrange reconstruction $\sum_{k=0}^r L_k(\xi) \cdot v_k$ on the symmetric
reference interval $[-1/2, 1/2]$. -/
noncomputable def symmGLLReconstruct (r : ℕ) (vals : Fin (r + 1) → E) (ξ : ℝ) : E :=
  ∑ k : Fin (r + 1), (symmGLLBasis r k).eval ξ • vals k

theorem symmGLLReconstruct_def (r : ℕ) (vals : Fin (r + 1) → E) (ξ : ℝ) :
    symmGLLReconstruct r vals ξ = ∑ k : Fin (r + 1), (symmGLLBasis r k).eval ξ • vals k := by rfl

/-- `symmGLLReconstruct` coincides with `Lagrange.nodalReconstruct` on `symmGLLNode r`. -/
theorem symmGLLReconstruct_eq_nodalReconstruct (r : ℕ) (vals : Fin (r + 1) → E) (ξ : ℝ) :
    symmGLLReconstruct r vals ξ = Lagrange.nodalReconstruct (symmGLLNode r) vals ξ := by rfl

theorem symmGLLReconstruct_add (r : ℕ) (u v : Fin (r + 1) → E) (ξ : ℝ) :
    symmGLLReconstruct r (fun k ↦ u k + v k) ξ =
      symmGLLReconstruct r u ξ + symmGLLReconstruct r v ξ := by
  simp [symmGLLReconstruct_def, smul_add, Finset.sum_add_distrib]

theorem symmGLLReconstruct_sub (r : ℕ) (u v : Fin (r + 1) → E) (ξ : ℝ) :
    symmGLLReconstruct r (fun k ↦ u k - v k) ξ =
      symmGLLReconstruct r u ξ - symmGLLReconstruct r v ξ := by
  simp [symmGLLReconstruct_def, smul_sub, Finset.sum_sub_distrib]

theorem symmGLLReconstruct_smul (r : ℕ) (c : ℝ) (vals : Fin (r + 1) → E) (ξ : ℝ) :
    symmGLLReconstruct r (fun k ↦ c • vals k) ξ = c • symmGLLReconstruct r vals ξ := by
  simp only [symmGLLReconstruct_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Nodal interpolation property of `symmGLLReconstruct`: evaluating at `symmGLLNode r k`
recovers `vals k`. -/
@[simp, grind =]
theorem symmGLLReconstruct_node (r : ℕ) (vals : Fin (r + 1) → E) (k : Fin (r + 1)) :
    symmGLLReconstruct r vals (symmGLLNode r k) = vals k :=
  Lagrange.nodalReconstruct_node (injective_symmGLLNode r) vals k

/-- Constant reproduction of `symmGLLReconstruct`. -/
@[simp]
theorem symmGLLReconstruct_const (r : ℕ) (c : E) (ξ : ℝ) :
    symmGLLReconstruct r (fun _ ↦ c) ξ = c :=
  Lagrange.nodalReconstruct_const (injective_symmGLLNode r) c ξ

/-- Module-valued physical-cell GLL Lagrange reconstruction on cell $K_j$, defined via the
cell-centered local coordinate $\xi = (x - x_j) / \Delta x$. -/
noncomputable def cellGLLReconstruct (dx : ℝ) (j : ℤ) (r : ℕ) (vals : Fin (r + 1) → E)
    (x : ℝ) : E :=
  symmGLLReconstruct r vals ((x - FiniteVolume.cellCenter dx j) / dx)

theorem cellGLLReconstruct_def (dx : ℝ) (j : ℤ) (r : ℕ) (vals : Fin (r + 1) → E) (x : ℝ) :
    cellGLLReconstruct dx j r vals x =
      symmGLLReconstruct r vals ((x - FiniteVolume.cellCenter dx j) / dx) := by rfl

/-- For $\Delta x \neq 0$, `cellGLLReconstruct` coincides with `Lagrange.nodalReconstruct` at
the physical cell GLL nodes `cellGLLNode dx j r`. -/
theorem cellGLLReconstruct_eq_nodalReconstruct {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (vals : Fin (r + 1) → E) (x : ℝ) :
    cellGLLReconstruct dx j r vals x =
      Lagrange.nodalReconstruct (cellGLLNode dx j r) vals x := by
  rw [cellGLLReconstruct_def, symmGLLReconstruct_eq_nodalReconstruct]
  have hx : FiniteVolume.cellCenter dx j + dx * ((x - FiniteVolume.cellCenter dx j) / dx) = x := by
    rw [mul_div_cancel₀ _ hdx, add_sub_cancel]
  change Lagrange.nodalReconstruct (symmGLLNode r) vals _ =
    Lagrange.nodalReconstruct (fun k ↦ FiniteVolume.cellCenter dx j + dx * symmGLLNode r k) vals x
  rw [← Lagrange.nodalReconstruct_affine hdx vals ((x - FiniteVolume.cellCenter dx j) / dx), hx]

theorem cellGLLReconstruct_add (dx : ℝ) (j : ℤ) (r : ℕ) (u v : Fin (r + 1) → E) (x : ℝ) :
    cellGLLReconstruct dx j r (fun k ↦ u k + v k) x =
      cellGLLReconstruct dx j r u x + cellGLLReconstruct dx j r v x :=
  symmGLLReconstruct_add r u v _

theorem cellGLLReconstruct_sub (dx : ℝ) (j : ℤ) (r : ℕ) (u v : Fin (r + 1) → E) (x : ℝ) :
    cellGLLReconstruct dx j r (fun k ↦ u k - v k) x =
      cellGLLReconstruct dx j r u x - cellGLLReconstruct dx j r v x :=
  symmGLLReconstruct_sub r u v _

theorem cellGLLReconstruct_smul (dx : ℝ) (j : ℤ) (r : ℕ) (c : ℝ) (vals : Fin (r + 1) → E)
    (x : ℝ) :
    cellGLLReconstruct dx j r (fun k ↦ c • vals k) x = c • cellGLLReconstruct dx j r vals x :=
  symmGLLReconstruct_smul r c vals _

/-- For $\Delta x \neq 0$, evaluating `cellGLLReconstruct` at the physical node
`cellGLLNode dx j r k` recovers `vals k`. -/
theorem cellGLLReconstruct_node {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (vals : Fin (r + 1) → E) (k : Fin (r + 1)) :
    cellGLLReconstruct dx j r vals (cellGLLNode dx j r k) = vals k := by
  rw [cellGLLReconstruct_def, cellGLLNode_def, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hdx, symmGLLReconstruct_node]

/-- For $\Delta x \neq 0$, evaluating `cellGLLReconstruct` at the left cell interface $x_{j-1/2}$
recovers `vals 0`. -/
theorem cellGLLReconstruct_leftEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (vals : Fin (r + 1) → E) :
    cellGLLReconstruct dx j r vals (FiniteVolume.cellLeftEdge dx j) = vals 0 := by
  rw [← cellGLLNode_zero dx j r, cellGLLReconstruct_node hdx]

/-- For $\Delta x \neq 0$ and $1 \le r$, evaluating `cellGLLReconstruct` at the right cell
interface $x_{j+1/2}$ recovers `vals (Fin.last r)`. -/
theorem cellGLLReconstruct_rightEdge {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} (hr : 1 ≤ r) (j : ℤ)
    (vals : Fin (r + 1) → E) :
    cellGLLReconstruct dx j r vals (FiniteVolume.cellRightEdge dx j) = vals (Fin.last r) := by
  rw [← cellGLLNode_last hr dx j, cellGLLReconstruct_node hdx]

/-- Constant reproduction of `cellGLLReconstruct`. -/
@[simp]
theorem cellGLLReconstruct_const (dx : ℝ) (j : ℤ) (r : ℕ) (c : E) (x : ℝ) :
    cellGLLReconstruct dx j r (fun _ ↦ c) x = c := by
  rw [cellGLLReconstruct_def, symmGLLReconstruct_const]

end Reconstruct

/-- **Reference GLL polynomial reproduction**: `symmGLLReconstruct r` reproduces every real
polynomial $p$ of degree at most $r$ on $[-1/2, 1/2]$ (and on all of $\mathbb{R}$). -/
theorem symmGLLReconstruct_eval_poly {r : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ r) (ξ : ℝ) :
    symmGLLReconstruct r (fun k ↦ p.eval (symmGLLNode r k)) ξ = p.eval ξ :=
  Lagrange.nodalReconstruct_eval_poly (injective_symmGLLNode r) hp ξ

/-- **Physical-cell GLL polynomial reproduction**: for $\Delta x \neq 0$, `cellGLLReconstruct`
reproduces every real polynomial $p$ of degree at most $r$. -/
theorem cellGLLReconstruct_eval_poly {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ r) (x : ℝ) :
    cellGLLReconstruct dx j r (fun k ↦ p.eval (cellGLLNode dx j r k)) x = p.eval x := by
  rw [cellGLLReconstruct_eq_nodalReconstruct hdx]
  exact Lagrange.nodalReconstruct_eval_poly (injective_cellGLLNode hdx j r) hp x

/-! ### 3. Arbitrary-Order Left- and Right-Biased GLL Interface Derivative Operators -/

section InterfaceDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Left-biased $(r + 1)$-point GLL interface derivative operator at $x_{j+1/2}$, obtained by
differentiating the GLL Lagrange interpolant on the left cell $K_j$ at local coordinate
$\xi = 1/2$. -/
noncomputable def leftBiasedGLLDiff (dx : ℝ) (r : ℕ) (eLeftCell : Fin (r + 1) → E) : E :=
  dx⁻¹ • ∑ k : Fin (r + 1), (symmGLLBasis r k).derivative.eval (1 / 2) • eLeftCell k

theorem leftBiasedGLLDiff_def (dx : ℝ) (r : ℕ) (eLeftCell : Fin (r + 1) → E) :
    leftBiasedGLLDiff dx r eLeftCell =
      dx⁻¹ • ∑ k : Fin (r + 1), (symmGLLBasis r k).derivative.eval (1 / 2) • eLeftCell k := by rfl

/-- Right-biased $(r + 1)$-point GLL interface derivative operator at $x_{j+1/2}$, obtained by
differentiating the GLL Lagrange interpolant on the right cell $K_{j+1}$ at local coordinate
$\xi = -1/2$. -/
noncomputable def rightBiasedGLLDiff (dx : ℝ) (r : ℕ) (eRightCell : Fin (r + 1) → E) : E :=
  dx⁻¹ • ∑ k : Fin (r + 1), (symmGLLBasis r k).derivative.eval (-1 / 2) • eRightCell k

theorem rightBiasedGLLDiff_def (dx : ℝ) (r : ℕ) (eRightCell : Fin (r + 1) → E) :
    rightBiasedGLLDiff dx r eRightCell =
      dx⁻¹ • ∑ k : Fin (r + 1), (symmGLLBasis r k).derivative.eval (-1 / 2) • eRightCell k := by rfl

theorem leftBiasedGLLDiff_add (dx : ℝ) (r : ℕ) (u v : Fin (r + 1) → E) :
    leftBiasedGLLDiff dx r (fun k ↦ u k + v k) =
      leftBiasedGLLDiff dx r u + leftBiasedGLLDiff dx r v := by
  simp [leftBiasedGLLDiff_def, smul_add, Finset.sum_add_distrib]

theorem rightBiasedGLLDiff_add (dx : ℝ) (r : ℕ) (u v : Fin (r + 1) → E) :
    rightBiasedGLLDiff dx r (fun k ↦ u k + v k) =
      rightBiasedGLLDiff dx r u + rightBiasedGLLDiff dx r v := by
  simp [rightBiasedGLLDiff_def, smul_add, Finset.sum_add_distrib]

theorem leftBiasedGLLDiff_sub (dx : ℝ) (r : ℕ) (u v : Fin (r + 1) → E) :
    leftBiasedGLLDiff dx r (fun k ↦ u k - v k) =
      leftBiasedGLLDiff dx r u - leftBiasedGLLDiff dx r v := by
  simp [leftBiasedGLLDiff_def, smul_sub, Finset.sum_sub_distrib]

theorem rightBiasedGLLDiff_sub (dx : ℝ) (r : ℕ) (u v : Fin (r + 1) → E) :
    rightBiasedGLLDiff dx r (fun k ↦ u k - v k) =
      rightBiasedGLLDiff dx r u - rightBiasedGLLDiff dx r v := by
  simp [rightBiasedGLLDiff_def, smul_sub, Finset.sum_sub_distrib]

theorem leftBiasedGLLDiff_neg (dx : ℝ) (r : ℕ) (u : Fin (r + 1) → E) :
    leftBiasedGLLDiff dx r (fun k ↦ -u k) = -leftBiasedGLLDiff dx r u := by
  simp [leftBiasedGLLDiff_def]

theorem rightBiasedGLLDiff_neg (dx : ℝ) (r : ℕ) (u : Fin (r + 1) → E) :
    rightBiasedGLLDiff dx r (fun k ↦ -u k) = -rightBiasedGLLDiff dx r u := by
  simp [rightBiasedGLLDiff_def]

theorem leftBiasedGLLDiff_smul (dx : ℝ) (r : ℕ) (c : ℝ) (u : Fin (r + 1) → E) :
    leftBiasedGLLDiff dx r (fun k ↦ c • u k) = c • leftBiasedGLLDiff dx r u := by
  rw [leftBiasedGLLDiff_def, leftBiasedGLLDiff_def, smul_comm c dx⁻¹]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    smul_comm ((symmGLLBasis r k).derivative.eval (1 / 2)) c (u k)

theorem rightBiasedGLLDiff_smul (dx : ℝ) (r : ℕ) (c : ℝ) (u : Fin (r + 1) → E) :
    rightBiasedGLLDiff dx r (fun k ↦ c • u k) = c • rightBiasedGLLDiff dx r u := by
  rw [rightBiasedGLLDiff_def, rightBiasedGLLDiff_def, smul_comm c dx⁻¹]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    smul_comm ((symmGLLBasis r k).derivative.eval (-1 / 2)) c (u k)

/-- **Reflection duality between left- and right-biased GLL derivative operators**: for $1 \le r$,
reversing the nodal order maps `leftBiasedGLLDiff` to `-rightBiasedGLLDiff`. -/
theorem rightBiasedGLLDiff_eq_neg_leftBiasedGLLDiff_rev {r : ℕ} (hr : 1 ≤ r) (dx : ℝ)
    (e : Fin (r + 1) → E) :
    rightBiasedGLLDiff dx r e = -leftBiasedGLLDiff dx r (fun k ↦ e (Fin.rev k)) := by
  rw [rightBiasedGLLDiff_def, leftBiasedGLLDiff_def, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [← Fin.revPerm.sum_comp _ _ (by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (symmGLLBasis r (Fin.rev k)).derivative.eval (-1 / 2) • e (Fin.rev k) =
    -((symmGLLBasis r k).derivative.eval (1 / 2) • e (Fin.rev k))
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    eval_derivative_symmGLLBasis_rev hr k (1 / 2), neg_smul]

private theorem sum_eval_derivative_symmGLLBasis (r : ℕ) (ξ : ℝ) :
    ∑ k : Fin (r + 1), (symmGLLBasis r k).derivative.eval ξ = 0 := by
  have hderiv := congrArg (fun p : ℝ[X] ↦ p.derivative.eval ξ) (sum_symmGLLBasis r)
  rwa [map_sum, Polynomial.eval_finsetSum, Polynomial.derivative_one, Polynomial.eval_zero]
    at hderiv

/-- **Constant vanishing of `leftBiasedGLLDiff`**: any spatially constant nodal vector is mapped
to zero, ensuring exact preservation of constant equilibrium states. -/
@[simp]
theorem leftBiasedGLLDiff_const (dx : ℝ) (r : ℕ) (c : E) :
    leftBiasedGLLDiff dx r (fun _ ↦ c) = 0 := by
  rw [leftBiasedGLLDiff_def, ← Finset.sum_smul, sum_eval_derivative_symmGLLBasis, zero_smul,
    smul_zero]

/-- **Constant vanishing of `rightBiasedGLLDiff`**: any spatially constant nodal vector is mapped
to zero, ensuring exact preservation of constant equilibrium states. -/
@[simp]
theorem rightBiasedGLLDiff_const (dx : ℝ) (r : ℕ) (c : E) :
    rightBiasedGLLDiff dx r (fun _ ↦ c) = 0 := by
  rw [rightBiasedGLLDiff_def, ← Finset.sum_smul, sum_eval_derivative_symmGLLBasis, zero_smul,
    smul_zero]

end InterfaceDiff

section InterfaceDiffNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $\Delta x \neq 0$, `leftBiasedGLLDiff` is the exact spatial derivative of the left-cell
GLL interpolant `cellGLLReconstruct dx j r eLeftCell` at $x_{j+1/2}$. -/
theorem hasDerivAt_cellGLLReconstruct_rightEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (eLeftCell : Fin (r + 1) → E) :
    HasDerivAt (cellGLLReconstruct dx j r eLeftCell) (leftBiasedGLLDiff dx r eLeftCell)
      (FiniteVolume.cellRightEdge dx j) := by
  set ξ₀ : ℝ := (FiniteVolume.cellRightEdge dx j - FiniteVolume.cellCenter dx j) / dx
  have hval : ξ₀ = 1 / 2 := by
    dsimp only [ξ₀]; rw [FiniteVolume.cellRightEdge_def, FiniteVolume.cellCenter_def]
    field_simp [hdx]; ring
  have hcoord : HasDerivAt (fun x : ℝ ↦ (x - FiniteVolume.cellCenter dx j) / dx) dx⁻¹
      (FiniteVolume.cellRightEdge dx j) := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id _).sub_const _).div_const dx
  have hcomp := (Lagrange.hasDerivAt_nodalReconstruct (symmGLLNode r) eLeftCell ξ₀).scomp
    (FiniteVolume.cellRightEdge dx j) hcoord
  rwa [hval] at hcomp

/-- For $\Delta x \neq 0$, `rightBiasedGLLDiff` is the exact spatial derivative of the right-cell
GLL interpolant `cellGLLReconstruct dx (j + 1) r eRightCell` at $x_{j+1/2}$. -/
theorem hasDerivAt_cellGLLReconstruct_succ_leftEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (eRightCell : Fin (r + 1) → E) :
    HasDerivAt (cellGLLReconstruct dx (j + 1) r eRightCell) (rightBiasedGLLDiff dx r eRightCell)
      (FiniteVolume.cellRightEdge dx j) := by
  set ξ₀ : ℝ := (FiniteVolume.cellRightEdge dx j - FiniteVolume.cellCenter dx (j + 1)) / dx
  have hval : ξ₀ = -1 / 2 := by
    dsimp only [ξ₀]
    rw [FiniteVolume.cellRightEdge_def, FiniteVolume.cellCenter_def, Int.cast_add, Int.cast_one]
    field_simp [hdx]; ring
  have hcoord : HasDerivAt (fun x : ℝ ↦ (x - FiniteVolume.cellCenter dx (j + 1)) / dx) dx⁻¹
      (FiniteVolume.cellRightEdge dx j) := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id _).sub_const _).div_const dx
  have hcomp := (Lagrange.hasDerivAt_nodalReconstruct (symmGLLNode r) eRightCell ξ₀).scomp
    (FiniteVolume.cellRightEdge dx j) hcoord
  rwa [hval] at hcomp

end InterfaceDiffNormed

private theorem sum_eval_derivative_symmGLLBasis_mul_eval_poly {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ)
    {r : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ r) (ξ : ℝ) :
    dx⁻¹ * ∑ k : Fin (r + 1),
        (symmGLLBasis r k).derivative.eval ξ * p.eval (cellGLLNode dx j r k) =
      p.derivative.eval (FiniteVolume.cellCenter dx j + dx * ξ) := by
  let aff : ℝ[X] := Polynomial.C (FiniteVolume.cellCenter dx j) + Polynomial.C dx * Polynomial.X
  let q : ℝ[X] := p.comp aff
  have haff_deg : aff.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact (Polynomial.natDegree_C_mul_le dx Polynomial.X).trans Polynomial.natDegree_X_le)
  have hq_deg : q.natDegree ≤ r :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans (by simpa using hp)
  have hlt : q.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq_deg))
  have hinterp := Lagrange.eq_interpolate (injective_symmGLLNode r).injOn hlt (f := q)
  have hderiv := congrArg (fun u : ℝ[X] ↦ u.derivative.eval ξ) hinterp
  simp only [q, aff, Lagrange.interpolate_apply, Polynomial.derivative_comp,
    Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
    Polynomial.derivative_X, zero_add, zero_mul, mul_one, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    map_sum, Polynomial.eval_finsetSum] at hderiv
  have hrhs : ∑ k : Fin (r + 1),
      p.eval (FiniteVolume.cellCenter dx j + dx * symmGLLNode r k) *
        (Lagrange.basis Finset.univ (symmGLLNode r) k).derivative.eval ξ =
      ∑ k : Fin (r + 1),
        (symmGLLBasis r k).derivative.eval ξ * p.eval (cellGLLNode dx j r k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← symmGLLBasis_def, ← cellGLLNode_def, mul_comm]
  rw [hrhs] at hderiv
  rw [← hderiv, ← mul_assoc, inv_mul_cancel₀ hdx, one_mul]

/-- **Degree-$r$ polynomial exactness of `leftBiasedGLLDiff`**: for $\Delta x \neq 0$ and any
polynomial $p \in \mathbb{R}[X]$ of degree at most $r$, `leftBiasedGLLDiff` evaluated on cell
$K_j$ recovers $p'(x_{j+1/2})$ exactly. -/
theorem leftBiasedGLLDiff_eval_poly {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ r) :
    leftBiasedGLLDiff dx r (fun k ↦ p.eval (cellGLLNode dx j r k)) =
      p.derivative.eval (FiniteVolume.cellRightEdge dx j) := by
  have h := sum_eval_derivative_symmGLLBasis_mul_eval_poly hdx j hp (1 / 2)
  have hedge : FiniteVolume.cellCenter dx j + dx * (1 / 2) = FiniteVolume.cellRightEdge dx j := by
    rw [FiniteVolume.cellCenter_def, FiniteVolume.cellRightEdge_def]; ring
  rw [hedge] at h
  simpa [leftBiasedGLLDiff_def, smul_eq_mul] using h

/-- **Degree-$r$ polynomial exactness of `rightBiasedGLLDiff`**: for $\Delta x \neq 0$ and any
polynomial $p \in \mathbb{R}[X]$ of degree at most $r$, `rightBiasedGLLDiff` evaluated on cell
$K_{j+1}$ recovers $p'(x_{j+1/2})$ exactly. -/
theorem rightBiasedGLLDiff_eval_poly {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ r) :
    rightBiasedGLLDiff dx r (fun k ↦ p.eval (cellGLLNode dx (j + 1) r k)) =
      p.derivative.eval (FiniteVolume.cellRightEdge dx j) := by
  have h := sum_eval_derivative_symmGLLBasis_mul_eval_poly hdx (j + 1) hp (-1 / 2)
  have hedge : FiniteVolume.cellCenter dx (j + 1) + dx * (-1 / 2) =
      FiniteVolume.cellRightEdge dx j := by
    rw [FiniteVolume.cellCenter_def, FiniteVolume.cellRightEdge_def, Int.cast_add, Int.cast_one]
    ring
  rw [hedge] at h
  simpa [rightBiasedGLLDiff_def, smul_eq_mul] using h

/-! #### Smooth $O(\Delta x^r)$ consistency of biased interface derivatives -/

private theorem abs_sub_taylorWithinEval_le_on_Icc {r : ℕ} {a b M : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (r + 1) f (Set.Icc a b))
    (hM : ∀ s ∈ Set.Icc a b, |iteratedDerivWithin (r + 1) f (Set.Icc a b) s| ≤ M)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    |f x - taylorWithinEval f r (Set.Icc a b) x₀ x| ≤
      M / ((r + 1).factorial : ℝ) * |x - x₀| ^ (r + 1) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  by_cases hne : x₀ = x
  · subst hne; simp [taylorWithinEval_self]
  · have hsub : Set.uIcc x₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ hx
    have hu_u : UniqueDiffOn ℝ (Set.uIcc x₀ x) := uniqueDiffOn_uIcc hne
    have hderiv_sub : ∀ m ≤ r + 1, ∀ s ∈ Set.uIcc x₀ x,
        iteratedDerivWithin m f (Set.uIcc x₀ x) s =
          iteratedDerivWithin m f (Set.Icc a b) s := fun m hm s hs ↦
      congrArg (fun L ↦ L (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub hu_u (uniqueDiffOn_Icc hab)
          (hf.of_le (by exact_mod_cast hm)) hs)
    have htaylor_eq : taylorWithinEval f r (Set.Icc a b) x₀ x =
        taylorWithinEval f r (Set.uIcc x₀ x) x₀ x := by
      rw [taylor_within_apply, taylor_within_apply]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [hderiv_sub m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Nat.le_succ r))
          x₀ Set.left_mem_uIcc]
    have hf_u : ContDiffOn ℝ (r + 1) f (Set.uIcc x₀ x) := hf.mono hsub
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange hne hf_u.of_succ
      ((hf_u.differentiableOn_iteratedDerivWithin (mod_cast Nat.lt_succ_self r) hu_u).mono
        Set.uIoo_subset_uIcc_self)
    have hc_u : c ∈ Set.uIcc x₀ x := Set.uIoo_subset_uIcc_self hc_mem
    have hfac_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [htaylor_eq, hc_eq, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos, mul_div_right_comm]
    gcongr
    rw [hderiv_sub (r + 1) le_rfl c hc_u]
    exact hM c (hsub hc_u)

private noncomputable def taylorPolyWithin (f : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ : ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range (r + 1),
    Polynomial.C ((m.factorial : ℝ)⁻¹ * iteratedDerivWithin m f s x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ m

private theorem natDegree_taylorPolyWithin_le (f : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    (taylorPolyWithin f r s x₀).natDegree ≤ r := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)

private theorem eval_taylorPolyWithin (f : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ x : ℝ) :
    (taylorPolyWithin f r s x₀).eval x = taylorWithinEval f r s x₀ x := by
  rw [taylorPolyWithin, taylor_within_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul]; ring

private theorem eval_derivative_taylorPolyWithin {r : ℕ} (hr : 1 ≤ r) (f : ℝ → ℝ) (s : Set ℝ)
    (x₀ : ℝ) : (taylorPolyWithin f r s x₀).derivative.eval x₀ = derivWithin f s x₀ := by
  rw [taylorPolyWithin, map_sum, Polynomial.eval_finsetSum,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))]
  have hterm1 : (Polynomial.C (((1 : ℕ).factorial : ℝ)⁻¹ * iteratedDerivWithin 1 f s x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ 1).derivative.eval x₀ = derivWithin f s x₀ := by
    simp [iteratedDerivWithin_one]
  have hrest : ∑ m ∈ (Finset.range (r + 1)).erase 1,
      (Polynomial.C ((m.factorial : ℝ)⁻¹ * iteratedDerivWithin m f s x₀) *
        (Polynomial.X - Polynomial.C x₀) ^ m).derivative.eval x₀ = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rcases m with _ | _ | m'
      · simp
      · exact absurd rfl (Finset.mem_erase.mp hm).1
      · rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow,
          Polynomial.derivative_X_sub_C, mul_one]
        simp [zero_pow (Nat.succ_ne_zero m')]
  rw [hterm1, hrest, add_zero]

private theorem abs_weighted_taylor_err_le {r : ℕ} {dx M : ℝ} (hdx : 0 < dx) (m : ℤ) (ξ : ℝ)
    {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (FiniteVolume.cellLeftEdge dx m) (FiniteVolume.cellRightEdge dx m))
    {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r + 1) f
      (Set.Icc (FiniteVolume.cellLeftEdge dx m) (FiniteVolume.cellRightEdge dx m)))
    (hM : ∀ x ∈ Set.Icc (FiniteVolume.cellLeftEdge dx m) (FiniteVolume.cellRightEdge dx m),
      |iteratedDerivWithin (r + 1) f
        (Set.Icc (FiniteVolume.cellLeftEdge dx m) (FiniteVolume.cellRightEdge dx m)) x| ≤ M) :
    |dx⁻¹ * ∑ k : Fin (r + 1), (symmGLLBasis r k).derivative.eval ξ *
        (f (cellGLLNode dx m r k) -
          (taylorPolyWithin f r
            (Set.Icc (FiniteVolume.cellLeftEdge dx m) (FiniteVolume.cellRightEdge dx m))
            x₀).eval (cellGLLNode dx m r k))| ≤
      (∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval ξ|) * M /
        ((r + 1).factorial : ℝ) * dx ^ r := by
  set K : Set ℝ := Set.Icc (FiniteVolume.cellLeftEdge dx m) (FiniteVolume.cellRightEdge dx m)
  have hab := FiniteVolume.cellLeftEdge_lt_cellRightEdge hdx m
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM _ (Set.left_mem_Icc.mpr hab.le))
  rw [abs_mul, abs_inv, abs_of_pos hdx]
  have hrem : ∀ k : Fin (r + 1),
      |f (cellGLLNode dx m r k) - (taylorPolyWithin f r K x₀).eval (cellGLLNode dx m r k)| ≤
        M / ((r + 1).factorial : ℝ) * dx ^ (r + 1) := fun k ↦ by
    have hk_mem : cellGLLNode dx m r k ∈ K := cellGLLNode_mem_Icc hdx.le m r k
    have hdist : |cellGLLNode dx m r k - x₀| ≤ dx := by
      rw [abs_sub_le_iff]
      have hwidth := FiniteVolume.cellRightEdge_sub_cellLeftEdge dx m
      exact ⟨by linarith [hk_mem.2, hx₀.1], by linarith [hk_mem.1, hx₀.2]⟩
    rw [eval_taylorPolyWithin]
    exact (abs_sub_taylorWithinEval_le_on_Icc hab hf hM hx₀ hk_mem).trans (by gcongr)
  calc dx⁻¹ * |∑ k : Fin (r + 1), (symmGLLBasis r k).derivative.eval ξ *
          (f (cellGLLNode dx m r k) - (taylorPolyWithin f r K x₀).eval (cellGLLNode dx m r k))|
      ≤ dx⁻¹ * ∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval ξ| *
          |f (cellGLLNode dx m r k) - (taylorPolyWithin f r K x₀).eval (cellGLLNode dx m r k)| := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ dx⁻¹ * ∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval ξ| *
          (M / ((r + 1).factorial : ℝ) * dx ^ (r + 1)) := by gcongr with k; exact hrem k
    _ = (∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval ξ|) * M /
          ((r + 1).factorial : ℝ) * dx ^ r := by
        rw [← Finset.sum_mul, pow_succ]; field_simp [hdx.ne']

/-- **Quantitative $O(\Delta x^r)$ consistency of `leftBiasedGLLDiff` on $K_j$**: for $1 \le r$,
$\Delta x > 0$, and $f \in C^{r+1}(K_j)$ with $|f^{(r+1)}| \le M$ on
$K_j = [x_{j-1/2}, x_{j+1/2}]$, the left-biased GLL derivative at $x_{j+1/2}$ approximates
`derivWithin f K_j (cellRightEdge dx j)` within
$(\sum_k |L_k'(1/2)|) \, M / (r + 1)! \cdot \Delta x^r$. -/
theorem abs_leftBiasedGLLDiff_sub_derivWithin_le {r : ℕ} (hr : 1 ≤ r) {dx M : ℝ} (hdx : 0 < dx)
    (j : ℤ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r + 1) f
      (Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j)))
    (hM : ∀ x ∈ Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j),
      |iteratedDerivWithin (r + 1) f
        (Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j)) x| ≤ M) :
    |leftBiasedGLLDiff dx r (fun k ↦ f (cellGLLNode dx j r k)) -
        derivWithin f
          (Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j))
          (FiniteVolume.cellRightEdge dx j)| ≤
      (∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (1 / 2)|) * M /
        ((r + 1).factorial : ℝ) * dx ^ r := by
  set K : Set ℝ := Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j)
  have hxR : FiniteVolume.cellRightEdge dx j ∈ K :=
    Set.right_mem_Icc.mpr (FiniteVolume.cellLeftEdge_lt_cellRightEdge hdx j).le
  have hp_exact : leftBiasedGLLDiff dx r
      (fun k ↦ (taylorPolyWithin f r K (FiniteVolume.cellRightEdge dx j)).eval
        (cellGLLNode dx j r k)) = derivWithin f K (FiniteVolume.cellRightEdge dx j) := by
    rw [leftBiasedGLLDiff_eval_poly hdx.ne' j (natDegree_taylorPolyWithin_le _ _ _ _),
      eval_derivative_taylorPolyWithin hr]
  rw [← hp_exact, ← leftBiasedGLLDiff_sub, leftBiasedGLLDiff_def]
  simpa only [smul_eq_mul] using abs_weighted_taylor_err_le hdx j (1 / 2) hxR hf hM

/-- **Quantitative $O(\Delta x^r)$ consistency of `rightBiasedGLLDiff` on $K_{j+1}$**: for
$1 \le r$, $\Delta x > 0$, and $f \in C^{r+1}(K_{j+1})$ with $|f^{(r+1)}| \le M$ on
$K_{j+1} = [x_{j+1/2}, x_{j+3/2}]$, the right-biased GLL derivative at $x_{j+1/2}$ approximates
`derivWithin f K_{j+1} (cellRightEdge dx j)` within
$(\sum_k |L_k'(-1/2)|) \, M / (r + 1)! \cdot \Delta x^r$. -/
theorem abs_rightBiasedGLLDiff_sub_derivWithin_le {r : ℕ} (hr : 1 ≤ r) {dx M : ℝ} (hdx : 0 < dx)
    (j : ℤ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r + 1) f
      (Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1)) (FiniteVolume.cellRightEdge dx (j + 1))))
    (hM : ∀ x ∈ Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1))
        (FiniteVolume.cellRightEdge dx (j + 1)),
      |iteratedDerivWithin (r + 1) f
        (Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1))
          (FiniteVolume.cellRightEdge dx (j + 1))) x| ≤ M) :
    |rightBiasedGLLDiff dx r (fun k ↦ f (cellGLLNode dx (j + 1) r k)) -
        derivWithin f
          (Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1))
            (FiniteVolume.cellRightEdge dx (j + 1)))
          (FiniteVolume.cellRightEdge dx j)| ≤
      (∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (-1 / 2)|) * M /
        ((r + 1).factorial : ℝ) * dx ^ r := by
  set K : Set ℝ :=
    Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1)) (FiniteVolume.cellRightEdge dx (j + 1))
  have hxL : FiniteVolume.cellRightEdge dx j ∈ K := by
    rw [FiniteVolume.cellRightEdge_eq_succ_cellLeftEdge dx j]
    exact Set.left_mem_Icc.mpr (FiniteVolume.cellLeftEdge_lt_cellRightEdge hdx (j + 1)).le
  have hp_exact : rightBiasedGLLDiff dx r
      (fun k ↦ (taylorPolyWithin f r K (FiniteVolume.cellRightEdge dx j)).eval
        (cellGLLNode dx (j + 1) r k)) = derivWithin f K (FiniteVolume.cellRightEdge dx j) := by
    rw [rightBiasedGLLDiff_eval_poly hdx.ne' j (natDegree_taylorPolyWithin_le _ _ _ _),
      eval_derivative_taylorPolyWithin hr]
  rw [← hp_exact, ← rightBiasedGLLDiff_sub, rightBiasedGLLDiff_def]
  simpa only [smul_eq_mul] using abs_weighted_taylor_err_le hdx (j + 1) (-1 / 2) hxL hf hM

/-- Global-derivative specialization of `abs_leftBiasedGLLDiff_sub_derivWithin_le` when $f$ is
differentiable at $x_{j+1/2}$ (for example $f \in C^{r+1}(\mathbb{R})$). -/
theorem abs_leftBiasedGLLDiff_sub_deriv_le {r : ℕ} (hr : 1 ≤ r) {dx M : ℝ} (hdx : 0 < dx)
    (j : ℤ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r + 1) f
      (Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j)))
    (hdf : DifferentiableAt ℝ f (FiniteVolume.cellRightEdge dx j))
    (hM : ∀ x ∈ Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j),
      |iteratedDerivWithin (r + 1) f
        (Set.Icc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j)) x| ≤ M) :
    |leftBiasedGLLDiff dx r (fun k ↦ f (cellGLLNode dx j r k)) -
        deriv f (FiniteVolume.cellRightEdge dx j)| ≤
      (∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (1 / 2)|) * M /
        ((r + 1).factorial : ℝ) * dx ^ r := by
  have hab := FiniteVolume.cellLeftEdge_lt_cellRightEdge hdx j
  rw [← hdf.derivWithin (uniqueDiffOn_Icc hab _ (Set.right_mem_Icc.mpr hab.le))]
  exact abs_leftBiasedGLLDiff_sub_derivWithin_le hr hdx j hf hM

/-- Global-derivative specialization of `abs_rightBiasedGLLDiff_sub_derivWithin_le` when $f$ is
differentiable at $x_{j+1/2}$ (for example $f \in C^{r+1}(\mathbb{R})$). -/
theorem abs_rightBiasedGLLDiff_sub_deriv_le {r : ℕ} (hr : 1 ≤ r) {dx M : ℝ} (hdx : 0 < dx)
    (j : ℤ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r + 1) f
      (Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1)) (FiniteVolume.cellRightEdge dx (j + 1))))
    (hdf : DifferentiableAt ℝ f (FiniteVolume.cellRightEdge dx j))
    (hM : ∀ x ∈ Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1))
        (FiniteVolume.cellRightEdge dx (j + 1)),
      |iteratedDerivWithin (r + 1) f
        (Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1))
          (FiniteVolume.cellRightEdge dx (j + 1))) x| ≤ M) :
    |rightBiasedGLLDiff dx r (fun k ↦ f (cellGLLNode dx (j + 1) r k)) -
        deriv f (FiniteVolume.cellRightEdge dx j)| ≤
      (∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (-1 / 2)|) * M /
        ((r + 1).factorial : ℝ) * dx ^ r := by
  have hab := FiniteVolume.cellLeftEdge_lt_cellRightEdge hdx (j + 1)
  have hmem : FiniteVolume.cellRightEdge dx j ∈
      Set.Icc (FiniteVolume.cellLeftEdge dx (j + 1)) (FiniteVolume.cellRightEdge dx (j + 1)) := by
    rw [FiniteVolume.cellRightEdge_eq_succ_cellLeftEdge dx j]
    exact Set.left_mem_Icc.mpr hab.le
  rw [← hdf.derivWithin (uniqueDiffOn_Icc hab _ hmem)]
  exact abs_rightBiasedGLLDiff_sub_derivWithin_le hr hdx j hf hM

/-! ### 4. Explicit Nodes, Lagrange Bases, and One-Sided Stencils for `r = 2, 3, 4` -/

private theorem eval_derivative_shiftedLegendreReal_eq_sum (n : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal n).derivative.eval x =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose n : ℝ)) *
          ((k : ℝ) * x ^ (k - 1)) := by
  rw [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre, Polynomial.map_sum,
    map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases k with _ | k'
  · simp
  · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X]
    simp

private theorem eval_derivative_shiftedLegendreReal_two (x : ℝ) :
    (Quadrature.shiftedLegendreReal 2).derivative.eval x = -6 + 12 * x := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  rw [eval_derivative_shiftedLegendreReal_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hc42]; ring

private theorem eval_derivative_shiftedLegendreReal_three (x : ℝ) :
    (Quadrature.shiftedLegendreReal 3).derivative.eval x = -12 + 60 * x - 60 * x ^ 2 := by
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc63 : Nat.choose 6 3 = 20 := by decide
  rw [eval_derivative_shiftedLegendreReal_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hc53, hc63]; ring

private theorem eval_derivative_shiftedLegendreReal_four (x : ℝ) :
    (Quadrature.shiftedLegendreReal 4).derivative.eval x =
      -20 + 180 * x - 420 * x ^ 2 + 280 * x ^ 3 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc64 : Nat.choose 6 4 = 15 := by decide
  have hc74 : Nat.choose 7 4 = 35 := by decide
  have hc84 : Nat.choose 8 4 = 70 := by decide
  rw [eval_derivative_shiftedLegendreReal_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hc42, hc64, hc74, hc84]; ring

/-- Closed-form vector of symmetric 3-point GLL nodes (`r = 2`): `![-1/2, 0, 1/2]`. -/
theorem symmGLLNode_two_eq : symmGLLNode 2 = ![-1 / 2, 0, 1 / 2] := by
  refine symmGLLNode_eq_of_strictMono_roots (by decide) ?_ rfl rfl ?_
  · intro i k hik
    fin_cases i <;> fin_cases k <;> first | exact absurd hik (by decide) | (dsimp; norm_num)
  · intro k hk0 hkl
    fin_cases k
    · exact absurd rfl hk0
    · rw [eval_derivative_shiftedLegendreReal_two]; dsimp; norm_num
    · exact absurd rfl hkl

theorem symmGLLNode_two_zero : symmGLLNode 2 0 = -1 / 2 := symmGLLNode_zero 2

@[simp, grind =] theorem symmGLLNode_two_one : symmGLLNode 2 1 = 0 := by
  rw [symmGLLNode_two_eq]; rfl

@[simp, grind =] theorem symmGLLNode_two_two : symmGLLNode 2 2 = 1 / 2 := by
  rw [symmGLLNode_two_eq]; rfl

/-- Closed-form vector of symmetric 4-point GLL nodes (`r = 3`):
`![-1/2, -√(1/20), √(1/20), 1/2]`. -/
theorem symmGLLNode_three_eq :
    symmGLLNode 3 = ![-1 / 2, -Real.sqrt (1 / 20), Real.sqrt (1 / 20), 1 / 2] := by
  have hpos : (0 : ℝ) < Real.sqrt (1 / 20) := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt (1 / 20) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq : Real.sqrt (1 / 20) ^ 2 = 1 / 20 := Real.sq_sqrt (by norm_num)
  refine symmGLLNode_eq_of_strictMono_roots (by decide) ?_ rfl rfl ?_
  · intro i k hik
    fin_cases i <;> fin_cases k <;> first | exact absurd hik (by decide) | (dsimp; linarith)
  · intro k hk0 hkl
    fin_cases k
    · exact absurd rfl hk0
    · rw [eval_derivative_shiftedLegendreReal_three]; dsimp; nlinarith [hsq]
    · rw [eval_derivative_shiftedLegendreReal_three]; dsimp; nlinarith [hsq]
    · exact absurd rfl hkl

theorem symmGLLNode_three_zero : symmGLLNode 3 0 = -1 / 2 := symmGLLNode_zero 3

@[simp, grind =] theorem symmGLLNode_three_one : symmGLLNode 3 1 = -Real.sqrt (1 / 20) := by
  rw [symmGLLNode_three_eq]; rfl

@[simp, grind =] theorem symmGLLNode_three_two : symmGLLNode 3 2 = Real.sqrt (1 / 20) := by
  rw [symmGLLNode_three_eq]; rfl

@[simp, grind =] theorem symmGLLNode_three_three : symmGLLNode 3 3 = 1 / 2 := by
  rw [symmGLLNode_three_eq]; rfl

/-- Closed-form vector of symmetric 5-point GLL nodes (`r = 4`):
`![-1/2, -√(3/28), 0, √(3/28), 1/2]`. -/
theorem symmGLLNode_four_eq :
    symmGLLNode 4 = ![-1 / 2, -Real.sqrt (3 / 28), 0, Real.sqrt (3 / 28), 1 / 2] := by
  have hpos : (0 : ℝ) < Real.sqrt (3 / 28) := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt (3 / 28) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq : Real.sqrt (3 / 28) ^ 2 = 3 / 28 := Real.sq_sqrt (by norm_num)
  refine symmGLLNode_eq_of_strictMono_roots (by decide) ?_ rfl rfl ?_
  · intro i k hik
    fin_cases i <;> fin_cases k <;> first | exact absurd hik (by decide) | (dsimp; linarith)
  · intro k hk0 hkl
    fin_cases k
    · exact absurd rfl hk0
    · rw [eval_derivative_shiftedLegendreReal_four]; dsimp
      linear_combination -280 * Real.sqrt (3 / 28) * hsq
    · rw [eval_derivative_shiftedLegendreReal_four]; dsimp; norm_num
    · rw [eval_derivative_shiftedLegendreReal_four]; dsimp
      linear_combination 280 * Real.sqrt (3 / 28) * hsq
    · exact absurd rfl hkl

theorem symmGLLNode_four_zero : symmGLLNode 4 0 = -1 / 2 := symmGLLNode_zero 4

@[simp, grind =] theorem symmGLLNode_four_one : symmGLLNode 4 1 = -Real.sqrt (3 / 28) := by
  rw [symmGLLNode_four_eq]; rfl

@[simp, grind =] theorem symmGLLNode_four_two : symmGLLNode 4 2 = 0 := by
  rw [symmGLLNode_four_eq]; rfl

@[simp, grind =] theorem symmGLLNode_four_three : symmGLLNode 4 3 = Real.sqrt (3 / 28) := by
  rw [symmGLLNode_four_eq]; rfl

@[simp, grind =] theorem symmGLLNode_four_four : symmGLLNode 4 4 = 1 / 2 := by
  rw [symmGLLNode_four_eq]; rfl

/-! #### Explicit Lagrange bases for `r = 2, 3, 4` -/

/-- Explicit quadratic Lagrange basis polynomials on $[-1/2, 1/2]$ at the 3-point GLL nodes
`{-1/2, 0, 1/2}`:
$L_0(\xi) = \xi(2\xi - 1)$, $L_1(\xi) = (1 + 2\xi)(1 - 2\xi)$, $L_2(\xi) = \xi(2\xi + 1)$. -/
noncomputable def gllLagrange3 : Fin 3 → ℝ[X]
  | 0 => Polynomial.X * (2 * Polynomial.X - 1)
  | 1 => (1 + 2 * Polynomial.X) * (1 - 2 * Polynomial.X)
  | 2 => Polynomial.X * (2 * Polynomial.X + 1)

theorem gllLagrange3_def : gllLagrange3 =
    ![Polynomial.X * (2 * Polynomial.X - 1), (1 + 2 * Polynomial.X) * (1 - 2 * Polynomial.X),
      Polynomial.X * (2 * Polynomial.X + 1)] := by ext k : 1; fin_cases k <;> rfl

@[simp, grind =] theorem gllLagrange3_zero :
    gllLagrange3 0 = Polynomial.X * (2 * Polynomial.X - 1) := by rfl

@[simp, grind =] theorem gllLagrange3_one :
    gllLagrange3 1 = (1 + 2 * Polynomial.X) * (1 - 2 * Polynomial.X) := by rfl

@[simp, grind =] theorem gllLagrange3_two :
    gllLagrange3 2 = Polynomial.X * (2 * Polynomial.X + 1) := by rfl

/-- Explicit cubic Lagrange basis polynomials on $[-1/2, 1/2]$ at the 4-point GLL nodes
`{-1/2, -√(1/20), √(1/20), 1/2}`. -/
noncomputable def gllLagrange4 : Fin 4 → ℝ[X]
  | 0 => -5 * Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 4) * Polynomial.X - Polynomial.C (1 / 8)
  | 1 => Polynomial.C (5 * Real.sqrt 5) * Polynomial.X ^ 3 -
      Polynomial.C (5 / 2) * Polynomial.X ^ 2 -
      Polynomial.C (5 * Real.sqrt 5 / 4) * Polynomial.X + Polynomial.C (5 / 8)
  | 2 => -Polynomial.C (5 * Real.sqrt 5) * Polynomial.X ^ 3 -
      Polynomial.C (5 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (5 * Real.sqrt 5 / 4) * Polynomial.X + Polynomial.C (5 / 8)
  | 3 => 5 * Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 4) * Polynomial.X - Polynomial.C (1 / 8)

theorem gllLagrange4_def : gllLagrange4 =
    ![-5 * Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 4) * Polynomial.X - Polynomial.C (1 / 8),
      Polynomial.C (5 * Real.sqrt 5) * Polynomial.X ^ 3 -
        Polynomial.C (5 / 2) * Polynomial.X ^ 2 -
        Polynomial.C (5 * Real.sqrt 5 / 4) * Polynomial.X + Polynomial.C (5 / 8),
      -Polynomial.C (5 * Real.sqrt 5) * Polynomial.X ^ 3 -
        Polynomial.C (5 / 2) * Polynomial.X ^ 2 +
        Polynomial.C (5 * Real.sqrt 5 / 4) * Polynomial.X + Polynomial.C (5 / 8),
      5 * Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2 -
        Polynomial.C (1 / 4) * Polynomial.X - Polynomial.C (1 / 8)] := by
  ext k : 1; fin_cases k <;> rfl

@[simp, grind =] theorem gllLagrange4_zero : gllLagrange4 0 =
    -5 * Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 4) * Polynomial.X - Polynomial.C (1 / 8) := by rfl

@[simp, grind =] theorem gllLagrange4_one : gllLagrange4 1 =
    Polynomial.C (5 * Real.sqrt 5) * Polynomial.X ^ 3 - Polynomial.C (5 / 2) * Polynomial.X ^ 2 -
      Polynomial.C (5 * Real.sqrt 5 / 4) * Polynomial.X + Polynomial.C (5 / 8) := by rfl

@[simp, grind =] theorem gllLagrange4_two : gllLagrange4 2 =
    -Polynomial.C (5 * Real.sqrt 5) * Polynomial.X ^ 3 - Polynomial.C (5 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (5 * Real.sqrt 5 / 4) * Polynomial.X + Polynomial.C (5 / 8) := by rfl

@[simp, grind =] theorem gllLagrange4_three : gllLagrange4 3 =
    5 * Polynomial.X ^ 3 + Polynomial.C (5 / 2) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 4) * Polynomial.X - Polynomial.C (1 / 8) := by rfl

/-- Explicit quartic Lagrange basis polynomials on $[-1/2, 1/2]$ at the 5-point GLL nodes
`{-1/2, -√(3/28), 0, √(3/28), 1/2}`. -/
noncomputable def gllLagrange5 : Fin 5 → ℝ[X]
  | 0 => Polynomial.X * (Polynomial.C (3 / 4) - Polynomial.C (3 / 2) * Polynomial.X -
      7 * Polynomial.X ^ 2 + 14 * Polynomial.X ^ 3)
  | 1 => Polynomial.C (7 / 3) * Polynomial.X * (-Polynomial.C (Real.sqrt 21 / 4) +
      Polynomial.C (7 / 2) * Polynomial.X + Polynomial.C (Real.sqrt 21) * Polynomial.X ^ 2 -
      14 * Polynomial.X ^ 3)
  | 2 => 1 - Polynomial.C (40 / 3) * Polynomial.X ^ 2 +
      Polynomial.C (112 / 3) * Polynomial.X ^ 4
  | 3 => Polynomial.C (7 / 3) * Polynomial.X * (Polynomial.C (Real.sqrt 21 / 4) +
      Polynomial.C (7 / 2) * Polynomial.X - Polynomial.C (Real.sqrt 21) * Polynomial.X ^ 2 -
      14 * Polynomial.X ^ 3)
  | 4 => Polynomial.X * (-Polynomial.C (3 / 4) - Polynomial.C (3 / 2) * Polynomial.X +
      7 * Polynomial.X ^ 2 + 14 * Polynomial.X ^ 3)

theorem gllLagrange5_def : gllLagrange5 =
    ![Polynomial.X * (Polynomial.C (3 / 4) - Polynomial.C (3 / 2) * Polynomial.X -
        7 * Polynomial.X ^ 2 + 14 * Polynomial.X ^ 3),
      Polynomial.C (7 / 3) * Polynomial.X * (-Polynomial.C (Real.sqrt 21 / 4) +
        Polynomial.C (7 / 2) * Polynomial.X + Polynomial.C (Real.sqrt 21) * Polynomial.X ^ 2 -
        14 * Polynomial.X ^ 3),
      1 - Polynomial.C (40 / 3) * Polynomial.X ^ 2 + Polynomial.C (112 / 3) * Polynomial.X ^ 4,
      Polynomial.C (7 / 3) * Polynomial.X * (Polynomial.C (Real.sqrt 21 / 4) +
        Polynomial.C (7 / 2) * Polynomial.X - Polynomial.C (Real.sqrt 21) * Polynomial.X ^ 2 -
        14 * Polynomial.X ^ 3),
      Polynomial.X * (-Polynomial.C (3 / 4) - Polynomial.C (3 / 2) * Polynomial.X +
        7 * Polynomial.X ^ 2 + 14 * Polynomial.X ^ 3)] := by
  ext k : 1; fin_cases k <;> rfl

@[simp, grind =] theorem gllLagrange5_zero : gllLagrange5 0 =
    Polynomial.X * (Polynomial.C (3 / 4) - Polynomial.C (3 / 2) * Polynomial.X -
      7 * Polynomial.X ^ 2 + 14 * Polynomial.X ^ 3) := by rfl

@[simp, grind =] theorem gllLagrange5_one : gllLagrange5 1 =
    Polynomial.C (7 / 3) * Polynomial.X * (-Polynomial.C (Real.sqrt 21 / 4) +
      Polynomial.C (7 / 2) * Polynomial.X + Polynomial.C (Real.sqrt 21) * Polynomial.X ^ 2 -
      14 * Polynomial.X ^ 3) := by rfl

@[simp, grind =] theorem gllLagrange5_two : gllLagrange5 2 =
    1 - Polynomial.C (40 / 3) * Polynomial.X ^ 2 + Polynomial.C (112 / 3) * Polynomial.X ^ 4 := by
  rfl

@[simp, grind =] theorem gllLagrange5_three : gllLagrange5 3 =
    Polynomial.C (7 / 3) * Polynomial.X * (Polynomial.C (Real.sqrt 21 / 4) +
      Polynomial.C (7 / 2) * Polynomial.X - Polynomial.C (Real.sqrt 21) * Polynomial.X ^ 2 -
      14 * Polynomial.X ^ 3) := by rfl

@[simp, grind =] theorem gllLagrange5_four : gllLagrange5 4 =
    Polynomial.X * (-Polynomial.C (3 / 4) - Polynomial.C (3 / 2) * Polynomial.X +
      7 * Polynomial.X ^ 2 + 14 * Polynomial.X ^ 3) := by rfl

/-- Exact identification of the 3-point symmetric GLL Lagrange basis (`r = 2`) with
`gllLagrange3`. -/
theorem symmGLLBasis_two_eq_gllLagrange3 : symmGLLBasis 2 = gllLagrange3 := by
  ext k : 1; symm
  refine eq_symmGLLBasis_of_eval ?_ fun m ↦ ?_
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gllLagrange3_zero,
      gllLagrange3_one, gllLagrange3_two] <;> compute_degree!
  · rw [symmGLLNode_two_eq]
    fin_cases k <;> fin_cases m <;> dsimp [gllLagrange3] <;> norm_num

/-- Exact identification of the 4-point symmetric GLL Lagrange basis (`r = 3`) with
`gllLagrange4`. -/
theorem symmGLLBasis_three_eq_gllLagrange4 : symmGLLBasis 3 = gllLagrange4 := by
  have hs : Real.sqrt (1 / 20) = Real.sqrt 5 / 10 := by
    rw [show (1 / 20 : ℝ) = 5 / 10 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq5]
  have h4 : Real.sqrt 5 ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hsq5]; norm_num
  ext k : 1; symm
  refine eq_symmGLLBasis_of_eval ?_ fun m ↦ ?_
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gllLagrange4_zero,
      gllLagrange4_one, gllLagrange4_two, gllLagrange4_three] <;> compute_degree!
  · rw [symmGLLNode_three_eq, hs]
    fin_cases k <;> fin_cases m <;>
      dsimp [gllLagrange4] <;>
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat]
    all_goals
      first | ring1 | (ring_nf; (try rw [h4]); (try rw [h3]); rw [hsq5]; ring1)

/-- Exact identification of the 5-point symmetric GLL Lagrange basis (`r = 4`) with
`gllLagrange5`. -/
theorem symmGLLBasis_four_eq_gllLagrange5 : symmGLLBasis 4 = gllLagrange5 := by
  have hs : Real.sqrt (3 / 28) = Real.sqrt 21 / 14 := by
    rw [show (3 / 28 : ℝ) = 21 / 14 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 21 ^ 3 = 21 * Real.sqrt 21 := by rw [pow_succ, hsq21]
  have h4 : Real.sqrt 21 ^ 4 = 441 := by
    calc Real.sqrt 21 ^ 4 = (Real.sqrt 21 ^ 2) ^ 2 := by ring
      _ = 441 := by rw [hsq21]; norm_num
  ext k : 1; symm
  refine eq_symmGLLBasis_of_eval ?_ fun m ↦ ?_
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gllLagrange5_zero,
      gllLagrange5_one, gllLagrange5_two, gllLagrange5_three, gllLagrange5_four] <;>
      compute_degree!
  · rw [symmGLLNode_four_eq, hs]
    fin_cases k <;> fin_cases m <;>
      dsimp [gllLagrange5] <;>
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
    all_goals
      first | ring1 | (ring_nf; rw [h4]; (try rw [h3]); rw [hsq21]; ring1)

/-! #### Explicit one-sided GLL interface derivative stencils for `r = 2, 3, 4` -/

/-- Interior stencil coefficient $c_1 = \frac{5(\sqrt{5} - 1)}{2}$ for the fourth-order (`r = 3`)
biased GLL interface derivative operators. -/
noncomputable def gllDiff4Coeff1 : ℝ := 5 * (Real.sqrt 5 - 1) / 2

theorem gllDiff4Coeff1_def : gllDiff4Coeff1 = 5 * (Real.sqrt 5 - 1) / 2 := by rfl

/-- Interior stencil coefficient $c_2 = \frac{5(\sqrt{5} + 1)}{2}$ for the fourth-order (`r = 3`)
biased GLL interface derivative operators. -/
noncomputable def gllDiff4Coeff2 : ℝ := 5 * (Real.sqrt 5 + 1) / 2

theorem gllDiff4Coeff2_def : gllDiff4Coeff2 = 5 * (Real.sqrt 5 + 1) / 2 := by rfl

/-- Interior stencil coefficient $c_3 = \frac{7(\sqrt{21} - 7)}{6}$ for the fifth-order (`r = 4`)
biased GLL interface derivative operators. -/
noncomputable def gllDiff5Coeff3 : ℝ := 7 * (Real.sqrt 21 - 7) / 6

theorem gllDiff5Coeff3_def : gllDiff5Coeff3 = 7 * (Real.sqrt 21 - 7) / 6 := by rfl

/-- Interior stencil coefficient $c_4 = \frac{7(\sqrt{21} + 7)}{6}$ for the fifth-order (`r = 4`)
biased GLL interface derivative operators. -/
noncomputable def gllDiff5Coeff4 : ℝ := 7 * (Real.sqrt 21 + 7) / 6

theorem gllDiff5Coeff4_def : gllDiff5Coeff4 = 7 * (Real.sqrt 21 + 7) / 6 := by rfl

private theorem eval_derivative_symmGLLBasis_two_half :
    (fun k : Fin 3 ↦ (symmGLLBasis 2 k).derivative.eval (1 / 2)) = ![1, -4, 3] := by
  ext k; rw [symmGLLBasis_two_eq_gllLagrange3]
  fin_cases k <;> dsimp [gllLagrange3] <;>
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat] <;>
    norm_num

private theorem eval_derivative_symmGLLBasis_three_half :
    (fun k : Fin 4 ↦ (symmGLLBasis 3 k).derivative.eval (1 / 2)) =
      ![-1, gllDiff4Coeff1, -gllDiff4Coeff2, 6] := by
  ext k; rw [symmGLLBasis_three_eq_gllLagrange4]
  fin_cases k <;> dsimp [gllLagrange4, gllDiff4Coeff1, gllDiff4Coeff2] <;>
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_neg,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
      Polynomial.eval_ofNat] <;>
    ring

private theorem eval_derivative_symmGLLBasis_four_half :
    (fun k : Fin 5 ↦ (symmGLLBasis 4 k).derivative.eval (1 / 2)) =
      ![1, gllDiff5Coeff3, 16 / 3, -gllDiff5Coeff4, 10] := by
  ext k; rw [symmGLLBasis_four_eq_gllLagrange5]
  fin_cases k <;> dsimp [gllLagrange5, gllDiff5Coeff3, gllDiff5Coeff4] <;>
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_neg,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero, Polynomial.eval_ofNat] <;>
    ring

section ExplicitStencils

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Explicit third-order (`r = 2`) left-biased GLL interface derivative stencil:
$\frac{1}{\Delta x}(e_0 - 4 e_1 + 3 e_2)$. -/
theorem leftBiasedGLLDiff_two (dx : ℝ) (e : Fin 3 → E) :
    leftBiasedGLLDiff dx 2 e = dx⁻¹ • (e 0 - (4 : ℝ) • e 1 + (3 : ℝ) • e 2) := by
  have hd := congrFun eval_derivative_symmGLLBasis_two_half
  rw [leftBiasedGLLDiff_def]; congr 1
  rw [Fin.sum_univ_three, hd 0, hd 1, hd 2]; dsimp
  rw [one_smul, neg_smul]; abel

/-- Explicit third-order (`r = 2`) right-biased GLL interface derivative stencil:
$\frac{1}{\Delta x}(-3 e_0 + 4 e_1 - e_2)$. -/
theorem rightBiasedGLLDiff_two (dx : ℝ) (e : Fin 3 → E) :
    rightBiasedGLLDiff dx 2 e = dx⁻¹ • (-(3 : ℝ) • e 0 + (4 : ℝ) • e 1 - e 2) := by
  rw [rightBiasedGLLDiff_eq_neg_leftBiasedGLLDiff_rev (by decide), leftBiasedGLLDiff_two,
    ← smul_neg]
  congr 1
  change -(e 2 - (4 : ℝ) • e 1 + (3 : ℝ) • e 0) = (-(3 : ℝ)) • e 0 + (4 : ℝ) • e 1 - e 2
  rw [neg_smul]; abel

/-- Explicit fourth-order (`r = 3`) left-biased GLL interface derivative stencil:
$\frac{1}{\Delta x}(-e_0 + c_1 e_1 - c_2 e_2 + 6 e_3)$. -/
theorem leftBiasedGLLDiff_three (dx : ℝ) (e : Fin 4 → E) :
    leftBiasedGLLDiff dx 3 e =
      dx⁻¹ • (-e 0 + gllDiff4Coeff1 • e 1 - gllDiff4Coeff2 • e 2 + (6 : ℝ) • e 3) := by
  have hd := congrFun eval_derivative_symmGLLBasis_three_half
  rw [leftBiasedGLLDiff_def]; congr 1
  rw [Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3]; dsimp
  rw [neg_smul, one_smul, neg_smul]; abel

/-- Explicit fourth-order (`r = 3`) right-biased GLL interface derivative stencil:
$\frac{1}{\Delta x}(-6 e_0 + c_2 e_1 - c_1 e_2 + e_3)$. -/
theorem rightBiasedGLLDiff_three (dx : ℝ) (e : Fin 4 → E) :
    rightBiasedGLLDiff dx 3 e =
      dx⁻¹ • (-(6 : ℝ) • e 0 + gllDiff4Coeff2 • e 1 - gllDiff4Coeff1 • e 2 + e 3) := by
  rw [rightBiasedGLLDiff_eq_neg_leftBiasedGLLDiff_rev (by decide), leftBiasedGLLDiff_three,
    ← smul_neg]
  congr 1
  change -(-e 3 + gllDiff4Coeff1 • e 2 - gllDiff4Coeff2 • e 1 + (6 : ℝ) • e 0) =
    (-(6 : ℝ)) • e 0 + gllDiff4Coeff2 • e 1 - gllDiff4Coeff1 • e 2 + e 3
  rw [neg_smul]; abel

/-- Explicit fifth-order (`r = 4`) left-biased GLL interface derivative stencil:
$\frac{1}{\Delta x}(e_0 + c_3 e_1 + \frac{16}{3} e_2 - c_4 e_3 + 10 e_4)$. -/
theorem leftBiasedGLLDiff_four (dx : ℝ) (e : Fin 5 → E) :
    leftBiasedGLLDiff dx 4 e =
      dx⁻¹ • (e 0 + gllDiff5Coeff3 • e 1 + (16 / 3 : ℝ) • e 2 -
        gllDiff5Coeff4 • e 3 + (10 : ℝ) • e 4) := by
  have hd := congrFun eval_derivative_symmGLLBasis_four_half
  rw [leftBiasedGLLDiff_def]; congr 1
  rw [Fin.sum_univ_five, hd 0, hd 1, hd 2, hd 3, hd 4]; dsimp
  rw [one_smul, neg_smul]; abel

/-- Explicit fifth-order (`r = 4`) right-biased GLL interface derivative stencil:
$\frac{1}{\Delta x}(-10 e_0 + c_4 e_1 - \frac{16}{3} e_2 - c_3 e_3 - e_4)$. -/
theorem rightBiasedGLLDiff_four (dx : ℝ) (e : Fin 5 → E) :
    rightBiasedGLLDiff dx 4 e =
      dx⁻¹ • (-(10 : ℝ) • e 0 + gllDiff5Coeff4 • e 1 - (16 / 3 : ℝ) • e 2 -
        gllDiff5Coeff3 • e 3 - e 4) := by
  rw [rightBiasedGLLDiff_eq_neg_leftBiasedGLLDiff_rev (by decide), leftBiasedGLLDiff_four,
    ← smul_neg]
  congr 1
  change -(e 4 + gllDiff5Coeff3 • e 3 + (16 / 3 : ℝ) • e 2 -
      gllDiff5Coeff4 • e 1 + (10 : ℝ) • e 0) =
    (-(10 : ℝ)) • e 0 + gllDiff5Coeff4 • e 1 - (16 / 3 : ℝ) • e 2 - gllDiff5Coeff3 • e 3 - e 4
  rw [neg_smul]; abel

end ExplicitStencils

end PaperLib.NumericalAnalysis.ActiveFlux
