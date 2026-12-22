/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.Analysis.Calculus.HigherOrderMonotone.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Popoviciu's Regularity and Derivative Characterizations of Higher-Order Monotone Functions

This module establishes the pinned-node secant reduction for Lagrange divided differences, the
iterated-Rolle divided-difference reduction and Cauchy--Rolle mean-value identity on open intervals,
Popoviciu's characterizations of `n`-increasing and `n`-decreasing functions on open intervals at
the $C^n$, $C^{n-1}$, and unconditional ($n \ge 2$) regularity levels, and the sharpness of the
automatic $C^{n-2}$ regularity threshold via unit step functions and normalized truncated power
splines:

1. **Pinned-node secant reduction (`PaperLib.Lagrange`, `PaperLib.Function`)**:
   exact algebraic identification of the divided difference of `u ↦ (f d₀ - f u) / (d₀ - u)` at
   `x : Fin (m + 1) → F` with `Lagrange.dividedDiff (Fin.snoc x d₀) f`, together with order-lowering
   secant preservation `PaperLib.Function.IsNIncreasingOn.secant` and
   `PaperLib.Function.IsNDecreasingOn.secant`.
2. **Iterated Rolle reduction, Cauchy--Rolle mean-value theorem, and Hermite--Genocchi bridge**:
   intermediate $C^j$ Rolle reduction (`PaperLib.Lagrange.exists_dividedDiff_eq_mul_iteratedDeriv`)
   relating `Lagrange.dividedDiff x f` on an open interval to
   `Lagrange.dividedDiff z (iteratedDeriv j f)` at strictly increasing intermediate nodes
   `z : Fin (n - j + 1) → ℝ`, the Cauchy--Rolle mean-value identity
   `PaperLib.Lagrange.exists_dividedDiff_eq_iteratedDeriv_div_factorial`, and the open-interval
   Hermite--Genocchi bridge `PaperLib.Lagrange.dividedDiff_eq_hermiteGenocchi_of_ordConnected`.
3. **Popoviciu's three characterizations (`PaperLib.Function`)**:
   equivalence on open intervals `I : Set ℝ` (`OrdConnected I`, `IsOpen I`) between
   `PaperLib.Function.IsNIncreasingOn n I f` and nonnegativity of `iteratedDeriv n f` under
   $C^n(I)$, monotonicity of `iteratedDeriv (n - 1) f` under $C^{n-1}(I)$ ($n \ge 1$), and
   automatic `ContDiffOn ℝ (n - 2) f I` regularity together with
   `ConvexOn ℝ I (iteratedDeriv (n - 2) f)` for arbitrary functions when $n \ge 2$.
4. **Dual characterizations for `n`-decreasing functions**:
   exact sign, antitonicity, and automatic $C^{n-2}$ concavity characterizations for
   `PaperLib.Function.IsNDecreasingOn`.
5. **Truncated power splines and sharpness of Popoviciu regularity**:
   the right-continuous step function `PaperLib.Function.unitStepAt` ($1$-increasing yet
   discontinuous at its knot) and normalized truncated power splines
   `PaperLib.Function.truncatedPowerSpline` ($n$-increasing on `ℝ` and belonging to
   $C^{n-2}(I) \setminus C^{n-1}(I)$ on every open interval containing the knot when $n \ge 2$).

## Main definitions

* `PaperLib.Function.unitStepAt`: right-continuous unit step function `(Set.Ici τ).indicator 1`.
* `PaperLib.Function.truncatedPowerSpline`: normalized degree-`(n - 1)` truncated power spline
  `max (t - τ) 0 ^ (n - 1) / (n - 1)!`.

## Main results

* `PaperLib.Lagrange.dividedDiff_secant_right`,
  `PaperLib.Lagrange.dividedDiff_secant_sub_right`,
  `PaperLib.Lagrange.dividedDiff_secant_left`: pinned-node secant reduction for
  `Lagrange.dividedDiff`.
* `PaperLib.Lagrange.exists_dividedDiff_eq_mul_iteratedDeriv_of_differentiableOn`,
  `PaperLib.Lagrange.exists_dividedDiff_eq_mul_iteratedDeriv`,
  `PaperLib.Lagrange.exists_dividedDiff_eq_iteratedDeriv_div_factorial_of_differentiableOn`,
  `PaperLib.Lagrange.exists_dividedDiff_eq_iteratedDeriv_div_factorial`,
  `PaperLib.Lagrange.dividedDiff_eq_hermiteGenocchi_of_ordConnected`: iterated-Rolle
  divided-difference reduction, Cauchy--Rolle mean-value identity, and open-interval
  Hermite--Genocchi identity.
* `PaperLib.Function.IsNIncreasingOn.secant`, `PaperLib.Function.IsNDecreasingOn.secant`: secant
  order reduction on punctured domains `I \ {d₀}`.
* `PaperLib.Function.isNIncreasingOn_iff_iteratedDeriv_nonneg`,
  `PaperLib.Function.isNIncreasingOn_iff_monotoneOn_iteratedDeriv`,
  `PaperLib.Function.isNIncreasingOn_succ_iff_monotoneOn_iteratedDeriv`,
  `PaperLib.Function.isNIncreasingOn_iff_contDiffOn_and_convexOn`,
  `PaperLib.Function.isNIncreasingOn_add_two_iff_contDiffOn_and_convexOn`,
  `PaperLib.Function.IsNIncreasingOn.contDiffOn`,
  `PaperLib.Function.IsNIncreasingOn.continuousOn`,
  `PaperLib.Function.IsNIncreasingOn.convexOn_iteratedDeriv`: Popoviciu's smooth, $(n - 1)$-smooth,
  and unconditional regularity/convexity characterizations of `n`-increasing functions.
* `PaperLib.Function.isNDecreasingOn_iff_iteratedDeriv_nonpos`,
  `PaperLib.Function.isNDecreasingOn_iff_antitoneOn_iteratedDeriv`,
  `PaperLib.Function.isNDecreasingOn_iff_contDiffOn_and_concaveOn`,
  `PaperLib.Function.IsNDecreasingOn.contDiffOn`,
  `PaperLib.Function.IsNDecreasingOn.continuousOn`,
  `PaperLib.Function.IsNDecreasingOn.concaveOn_iteratedDeriv`: dual characterizations for
  `n`-decreasing functions.
* `PaperLib.Function.contDiff_truncatedPowerSpline`,
  `PaperLib.Function.isNIncreasingOn_truncatedPowerSpline`,
  `PaperLib.Function.not_contDiffOn_sub_one_truncatedPowerSpline`,
  `PaperLib.Function.exists_isNIncreasingOn_not_contDiffOn_sub_one`: step-function and
  truncated-power-spline witnesses establishing sharpness of the $C^{n-2}$ threshold.

## References

* Constantin P. Niculescu and Lars-Erik Persson, *Convex Functions and Their Applications*,
  Springer, Cham, 2018, DOI: 10.1007/978-3-319-78337-6.
* Josip E. Pečarić, Frank Proschan, and Yung Liang Tong, *Convex Functions, Partial Orderings,
  and Statistical Applications*, Academic Press, 1992, DOI: 10.1016/s0076-5392(08)x6162-4.
* Peter Bullen, *A criterion for n-convexity*, Pacific Journal of Mathematics 36 (1971), 81–98,
  DOI: 10.2140/pjm.1971.36.81.
* Tiberiu Trif, *On the stability of a functional equation deriving from an inequality of Popoviciu
  for convex functions*, Journal of Mathematical Analysis and Applications 272 (2002), 604–616,
  DOI: 10.1016/s0022-247x(02)00181-6.
* Dragoslav S. Mitrinović, *Analytic Inequalities*, Springer-Verlag, Berlin, 1970,
  DOI: 10.1007/978-3-642-99970-3.
* Zsolt Páles, Tomasz Szostok, *Orderings on measures induced by higher-order monotone
  functions*, arXiv:2503.21678 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter Polynomial Set
open scoped ContDiff Topology

private lemma injective_snoc {α : Type*} {m : ℕ} {x : Fin (m + 1) → α} {d₀ : α}
    (hx : Function.Injective x) (hd₀ : ∀ i, x i ≠ d₀) :
    Function.Injective (Fin.snoc x d₀) := by
  intro i j hij
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact False.elim (hd₀ _ hij.symm)
  · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
    exact False.elim (hd₀ _ hij)
  · simp only [Fin.snoc_castSucc] at hij
    exact congrArg Fin.castSucc (hx hij)

private lemma contDiffOn_nat_iff_iteratedDeriv_of_isOpen {n : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} :
    ContDiffOn ℝ n f U ↔
      (∀ m ≤ n, ContinuousOn (iteratedDeriv m f) U) ∧
        ∀ m < n, DifferentiableOn ℝ (iteratedDeriv m f) U := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU.uniqueDiffOn]
  refine and_congr (forall₂_congr fun m _ ↦ ?_) (forall₂_congr fun m _ ↦ ?_)
  · exact continuousOn_congr (iteratedDerivWithin_of_isOpen hU)
  · exact differentiableOn_congr (iteratedDerivWithin_of_isOpen hU)

private lemma contDiffOn_succ_of_differentiableOn_deriv {n : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f U) (hderiv : ContDiffOn ℝ n (deriv f) U) :
    ContDiffOn ℝ (n + 1 : ℕ) f U := by
  obtain ⟨hc, hd⟩ := (contDiffOn_nat_iff_iteratedDeriv_of_isOpen hU).mp hderiv
  refine (contDiffOn_nat_iff_iteratedDeriv_of_isOpen hU).mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rcases m with _ | m
    · simpa using hdiff.continuousOn
    · rw [iteratedDeriv_succ']
      exact hc m (Nat.le_of_succ_le_succ hm)
  · rcases m with _ | m
    · simpa using hdiff
    · rw [iteratedDeriv_succ']
      exact hd m (Nat.lt_of_succ_lt_succ hm)

namespace PaperLib.Lagrange

open _root_.Lagrange

section SecantReduction

variable {F : Type*} [Field F]

/-- **Pinned-node secant reduction (right-appended node):** for an injective tuple
`x : Fin (m + 1) → F` avoiding `d₀ : F`, the divided difference of the pinned secant quotient
`u ↦ (f d₀ - f u) / (d₀ - u)` at `x` equals `Lagrange.dividedDiff (Fin.snoc x d₀) f`. -/
theorem dividedDiff_secant_right {m : ℕ} {x : Fin (m + 1) → F} {d₀ : F}
    (hx : _root_.Function.Injective x) (hd₀ : ∀ i, x i ≠ d₀) (f : F → F) :
    dividedDiff x (fun u ↦ (f d₀ - f u) / (d₀ - u)) = dividedDiff (Fin.snoc x d₀) f := by
  induction m with
  | zero =>
    let y : Fin 2 → F := Fin.snoc x d₀
    have hs0 : y 0 = x 0 := by simp [y]
    have hs1 : y 1 = d₀ := Fin.snoc_last (α := fun _ ↦ F) d₀ x
    have h01 : y 0 ≠ y 1 := by rw [hs0, hs1]; exact hd₀ 0
    change dividedDiff x (fun u ↦ (f d₀ - f u) / (d₀ - u)) = dividedDiff y f
    rw [dividedDiff_fin_one, dividedDiff_fin_two h01, hs0, hs1]
  | succ m ih =>
    let g : F → F := fun u ↦ (f d₀ - f u) / (d₀ - u)
    have hne : x (Fin.last (m + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne Fin.last_pos.ne')
    have hrec_g := sub_mul_dividedDiff_tail_init hx g
    dsimp only [g] at hrec_g
    rw [ih (x := Fin.tail x) (hx.comp (Fin.succ_injective _)) (fun i ↦ hd₀ i.succ),
      ih (x := Fin.init x) (hx.comp (Fin.castSucc_injective _)) (fun i ↦ hd₀ i.castSucc)] at hrec_g
    let z : Fin (m + 3) → F := Fin.snoc x d₀
    have hz : _root_.Function.Injective z := injective_snoc hx hd₀
    have hrec_f := sub_mul_dividedDiff_succAbove hz 0 (Fin.last (m + 1)).castSucc f
    have hz0 : z 0 = x 0 := by simp [z]
    have hzb : z (Fin.last (m + 1)).castSucc = x (Fin.last (m + 1)) := by simp [z]
    have hza_comp : z ∘ (0 : Fin (m + 3)).succAbove = Fin.snoc (Fin.tail x) d₀ := by
      ext k
      cases k using Fin.lastCases with
      | last =>
        dsimp only [_root_.Function.comp_apply, z]
        rw [Fin.succAbove_zero, Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      | cast j =>
        dsimp only [_root_.Function.comp_apply, z]
        rw [Fin.succAbove_zero, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.tail]
    have hzb_comp :
        z ∘ ((Fin.last (m + 1)).castSucc : Fin (m + 3)).succAbove = Fin.snoc (Fin.init x) d₀ := by
      ext k
      cases k using Fin.lastCases with
      | last =>
        have hge : (Fin.last (m + 1)).castSucc ≤ (Fin.last (m + 1)).castSucc := le_rfl
        dsimp only [_root_.Function.comp_apply, z]
        rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      | cast j =>
        have hlt : j.castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
          Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last j)
        dsimp only [_root_.Function.comp_apply, z]
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.init]
    rw [hzb, hz0, hza_comp, hzb_comp] at hrec_f
    exact mul_left_cancel₀ hne (hrec_g.trans hrec_f.symm)

/-- Symmetric sign variant of `PaperLib.Lagrange.dividedDiff_secant_right` for
`u ↦ (f u - f d₀) / (u - d₀)`. -/
theorem dividedDiff_secant_sub_right {m : ℕ} {x : Fin (m + 1) → F} {d₀ : F}
    (hx : _root_.Function.Injective x) (hd₀ : ∀ i, x i ≠ d₀) (f : F → F) :
    dividedDiff x (fun u ↦ (f u - f d₀) / (u - d₀)) = dividedDiff (Fin.snoc x d₀) f := by
  rw [← dividedDiff_secant_right hx hd₀ f]
  exact dividedDiff_congr fun i ↦ by
    rw [← neg_sub (f d₀) (f (x i)), ← neg_sub d₀ (x i), neg_div_neg_eq]

/-- Left-prepended node variant of `PaperLib.Lagrange.dividedDiff_secant_right`: the divided
difference of `u ↦ (f d₀ - f u) / (d₀ - u)` at `x` also equals
`Lagrange.dividedDiff (Fin.cons d₀ x) f`. -/
theorem dividedDiff_secant_left {m : ℕ} {x : Fin (m + 1) → F} {d₀ : F}
    (hx : _root_.Function.Injective x) (hd₀ : ∀ i, x i ≠ d₀) (f : F → F) :
    dividedDiff x (fun u ↦ (f d₀ - f u) / (d₀ - u)) = dividedDiff (Fin.cons d₀ x) f := by
  rw [dividedDiff_secant_right hx hd₀ f]
  have hperm : Fin.snoc x d₀ = Fin.cons d₀ x ∘ finRotate (m + 2) := by
    ext k
    cases k using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [hperm, dividedDiff_comp_equiv]

end SecantReduction

section RolleAndHermiteGenocchi

private lemma iteratedDeriv_sub_of_differentiableOn_isOpen {m : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {f g : ℝ → ℝ} (hf : ∀ r < m, DifferentiableOn ℝ (iteratedDeriv r f) U)
    (hg : ∀ r < m, DifferentiableOn ℝ (iteratedDeriv r g) U) :
    ∀ k ≤ m, ∀ t ∈ U,
      iteratedDeriv k (fun s ↦ f s - g s) t = iteratedDeriv k f t - iteratedDeriv k g t := by
  intro k hk
  induction k with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    have hev : iteratedDeriv k (fun s ↦ f s - g s) =ᶠ[𝓝 t]
        fun s ↦ iteratedDeriv k f s - iteratedDeriv k g s := by
      filter_upwards [hU.mem_nhds ht] with s hs
      exact ih (Nat.le_of_lt hk_lt) s hs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
    exact deriv_sub ((hf k hk_lt).differentiableAt (hU.mem_nhds ht))
      ((hg k hk_lt).differentiableAt (hU.mem_nhds ht))

private lemma exists_rolle_chain_aux :
    ∀ (j r : ℕ) {g : ℝ → ℝ} {x : Fin (r + j + 1) → ℝ},
      StrictMono x →
      (∀ k < j, ContinuousOn (iteratedDeriv k g) (Set.Icc (x 0) (x (Fin.last (r + j))))) →
      (∀ i, g (x i) = 0) →
      ∃ z : Fin (r + 1) → ℝ,
        StrictMono z ∧
        (∀ i, z i ∈ Set.Icc (x 0) (x (Fin.last (r + j)))) ∧
        (1 ≤ j → ∀ i, z i ∈ Set.Ioo (x 0) (x (Fin.last (r + j)))) ∧
        ∀ i, iteratedDeriv j g (z i) = 0 := by
  intro j
  induction j with
  | zero =>
    intro r g x hx _ hroots
    refine ⟨x, hx, fun i ↦ ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩,
      fun h ↦ False.elim (by omega), fun i ↦ ?_⟩
    simpa using hroots i
  | succ j ih =>
    intro r g x hx hcont hroots
    have heq : r + (j + 1) = (r + j) + 1 := by omega
    have hg_cont : ContinuousOn g (Set.Icc (x 0) (x (Fin.last (r + (j + 1))))) := by
      simpa using hcont 0 (Nat.zero_lt_succ j)
    have hstep : ∀ i : Fin (r + j + 1),
        ∃ c ∈ Set.Ioo (x (i.castSucc.cast (congrArg (· + 1) heq.symm)))
          (x (i.succ.cast (congrArg (· + 1) heq.symm))), deriv g c = 0 := by
      intro i
      let a := i.castSucc.cast (congrArg (· + 1) heq.symm)
      let b := i.succ.cast (congrArg (· + 1) heq.symm)
      have hab : a < b := by simp [a, b, Fin.lt_def]
      have hsub : Set.Icc (x a) (x b) ⊆ Set.Icc (x 0) (x (Fin.last (r + (j + 1)))) :=
        fun u hu ↦ ⟨(hx.monotone (Fin.zero_le a)).trans hu.1,
          hu.2.trans (hx.monotone (Fin.le_last b))⟩
      exact exists_deriv_eq_zero (hx hab) (hg_cont.mono hsub) ((hroots a).trans (hroots b).symm)
    choose y hy using hstep
    have hy_mono : StrictMono y := by
      intro i₁ i₂ hi
      have hmid : (i₁.succ.cast (congrArg (· + 1) heq.symm)) ≤
          (i₂.castSucc.cast (congrArg (· + 1) heq.symm)) := by
        simp only [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_succ, Fin.val_castSucc]
        exact Fin.lt_def.mp hi
      exact ((hy i₁).1.2.trans_le (hx.monotone hmid)).trans (hy i₂).1.1
    have hy0_gt : x 0 < y 0 := by
      have h0 : ((0 : Fin (r + j + 1)).castSucc.cast (congrArg (· + 1) heq.symm)) = 0 := by
        ext; simp
      have hlt := (hy 0).1.1
      rwa [h0] at hlt
    have hylast_lt : y (Fin.last (r + j)) < x (Fin.last (r + (j + 1))) := by
      have hl : ((Fin.last (r + j)).succ.cast (congrArg (· + 1) heq.symm)) =
          Fin.last (r + (j + 1)) := by
        ext; simp; omega
      have hlt := (hy (Fin.last (r + j))).1.2
      rwa [hl] at hlt
    have hy_sub_Ioo : Set.Icc (y 0) (y (Fin.last (r + j))) ⊆
        Set.Ioo (x 0) (x (Fin.last (r + (j + 1)))) :=
      fun u hu ↦ ⟨hy0_gt.trans_le hu.1, hu.2.trans_lt hylast_lt⟩
    have hcont' : ∀ k < j,
        ContinuousOn (iteratedDeriv k (deriv g)) (Set.Icc (y 0) (y (Fin.last (r + j)))) := by
      intro k hk
      rw [← iteratedDeriv_succ']
      exact (hcont (k + 1) (Nat.succ_lt_succ hk)).mono (hy_sub_Ioo.trans Set.Ioo_subset_Icc_self)
    obtain ⟨z, hz_mono, hz_Icc, _, hz_zero⟩ := ih r hy_mono hcont' (fun i ↦ (hy i).2)
    refine ⟨z, hz_mono, fun i ↦ Set.Ioo_subset_Icc_self (hy_sub_Ioo (hz_Icc i)),
      fun _ i ↦ hy_sub_Ioo (hz_Icc i), fun i ↦ ?_⟩
    rw [iteratedDeriv_succ']
    exact hz_zero i

/-- On a single node `x : Fin 1 → ℝ`, `Lagrange.dividedDiff x f` equals
`iteratedDeriv 0 f (x 0) / 0!`. -/
theorem dividedDiff_fin_one_eq_div_factorial (x : Fin 1 → ℝ) (f : ℝ → ℝ) :
    dividedDiff x f = iteratedDeriv 0 f (x 0) / (Nat.factorial 0 : ℝ) := by
  simp

/-- **Intermediate Rolle reduction for divided differences (differentiability form):** on an open
order-connected set `U : Set ℝ`, if `j ≤ n`, `x : Fin (n + 1) → ℝ` is strictly increasing in `U`,
and `iteratedDeriv k f` is differentiable on `U` for every `k < j`, then there exists a strictly
increasing tuple `z : Fin (n - j + 1) → ℝ` in `[x 0, x n] ⊆ U` (and in `(x 0, x n)` whenever
`1 ≤ j`) such that `(n - j)! * dividedDiff z (iteratedDeriv j f) = n! * dividedDiff x f`,
equivalently `dividedDiff x f = ((n - j)! / n!) * dividedDiff z (iteratedDeriv j f)`. -/
theorem exists_dividedDiff_eq_mul_iteratedDeriv_of_differentiableOn {n j : ℕ} (hj : j ≤ n)
    {U : Set ℝ} (hU_ord : OrdConnected U) (hU_open : IsOpen U) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (hxU : ∀ i, x i ∈ U) {f : ℝ → ℝ}
    (hf : ∀ k < j, DifferentiableOn ℝ (iteratedDeriv k f) U) :
    ∃ z : Fin (n - j + 1) → ℝ,
      StrictMono z ∧
      (∀ i, z i ∈ Set.Icc (x 0) (x (Fin.last n))) ∧
      (1 ≤ j → ∀ i, z i ∈ Set.Ioo (x 0) (x (Fin.last n))) ∧
      (∀ i, z i ∈ U) ∧
      ((n - j).factorial : ℝ) * dividedDiff z (iteratedDeriv j f) =
        (n.factorial : ℝ) * dividedDiff x f ∧
      dividedDiff x f =
        ((n - j).factorial : ℝ) / (n.factorial : ℝ) * dividedDiff z (iteratedDeriv j f) := by
  classical
  have hIcc_sub : Set.Icc (x 0) (x (Fin.last n)) ⊆ U := hU_ord.out (hxU 0) (hxU (Fin.last n))
  have hvs : Set.InjOn x (Finset.univ : Finset (Fin (n + 1))) := hx.injective.injOn
  let P : Polynomial ℝ := interpolate Finset.univ x (f ∘ x)
  have hP_deg_lt : P.degree < ↑(#(Finset.univ : Finset (Fin (n + 1)))) :=
    degree_interpolate_lt _ hvs
  have hP_natDeg : P.natDegree ≤ n := by
    rcases eq_or_ne P 0 with hP0 | hP0
    · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0, Finset.card_univ, Fintype.card_fin,
        Nat.cast_lt] at hP_deg_lt
      exact Nat.le_of_lt_succ hP_deg_lt
  have hP_coeff : P.coeff n = dividedDiff x f :=
    (dividedDiff_eq_coeff_interpolate hx.injective f).symm
  let Q : Polynomial ℝ := Polynomial.derivative^[j] P
  have hQ_natDeg : Q.natDegree ≤ n - j :=
    (Polynomial.natDegree_iterate_derivative P j).trans (Nat.sub_le_sub_right hP_natDeg j)
  have hQ_coeff : ((n - j).factorial : ℝ) * Q.coeff (n - j) =
      (n.factorial : ℝ) * dividedDiff x f := by
    dsimp only [Q]
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hj, nsmul_eq_mul, ← mul_assoc,
      ← Nat.cast_mul, Nat.factorial_mul_descFactorial hj, hP_coeff]
  let R : ℝ → ℝ := fun t ↦ f t - P.eval t
  have hP_diff : ∀ k < j, DifferentiableOn ℝ (iteratedDeriv k (fun t : ℝ ↦ P.eval t)) U := by
    intro k _
    exact ((contDiff_polynomial_eval P (k + 1 : ℕ)).differentiable_iteratedDeriv' k
      ).differentiableOn
  have hR_sub : ∀ k ≤ j, ∀ t ∈ U,
      iteratedDeriv k R t = iteratedDeriv k f t - (Polynomial.derivative^[k] P).eval t := by
    intro k hk t ht
    rw [iteratedDeriv_sub_of_differentiableOn_isOpen hU_open hf hP_diff k hk t ht,
      congrFun (iteratedDeriv_polynomial_eval P k) t]
  have hR_cont : ∀ k < j, ContinuousOn (iteratedDeriv k R) (Set.Icc (x 0) (x (Fin.last n))) := by
    intro k hk
    have hdiff_on : DifferentiableOn ℝ (fun t ↦ iteratedDeriv k f t -
        (Polynomial.derivative^[k] P).eval t) U :=
      (hf k hk).sub (by rw [← iteratedDeriv_polynomial_eval P k]; exact hP_diff k hk)
    exact (hdiff_on.continuousOn.congr fun t ht ↦ hR_sub k hk.le t ht).mono hIcc_sub
  have hn_eq : n - j + j = n := Nat.sub_add_cancel hj
  let x' : Fin (n - j + j + 1) → ℝ := x ∘ Fin.cast (congrArg (· + 1) hn_eq)
  have hx'_mono : StrictMono x' := hx.comp (Fin.castOrderIso (congrArg (· + 1) hn_eq)).strictMono
  have hx'0 : x' 0 = x 0 := rfl
  have hx'last : x' (Fin.last (n - j + j)) = x (Fin.last n) := by
    dsimp [x']; congr 1; ext; simp
  have hR_roots : ∀ i : Fin (n - j + j + 1), R (x' i) = 0 := by
    intro i
    dsimp only [R, P, x', _root_.Function.comp_apply]
    rw [eval_interpolate_at_node (f ∘ x) hvs (Finset.mem_univ _), _root_.Function.comp_apply,
      sub_self]
  obtain ⟨z, hz_mono, hz_Icc', hz_Ioo', hz_zero⟩ :=
    exists_rolle_chain_aux j (n - j) hx'_mono
      (by rwa [hx'0, hx'last]) hR_roots
  rw [hx'0, hx'last] at hz_Icc' hz_Ioo'
  have hzU : ∀ i, z i ∈ U := fun i ↦ hIcc_sub (hz_Icc' i)
  have hz_eval : ∀ i, iteratedDeriv j f (z i) = Q.eval (z i) := by
    intro i
    have h0 := hz_zero i
    rw [hR_sub j le_rfl (z i) (hzU i), sub_eq_zero] at h0
    exact h0
  have hdd_z : dividedDiff z (iteratedDeriv j f) = Q.coeff (n - j) := by
    rw [dividedDiff_congr (g := fun t ↦ Q.eval t) hz_eval,
      dividedDiff_polynomial_eval hz_mono.injective hQ_natDeg]
  have hfac_eq : ((n - j).factorial : ℝ) * dividedDiff z (iteratedDeriv j f) =
      (n.factorial : ℝ) * dividedDiff x f := by
    rw [hdd_z, hQ_coeff]
  have hn_fac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine ⟨z, hz_mono, hz_Icc', hz_Ioo', hzU, hfac_eq, ?_⟩
  rw [div_mul_eq_mul_div, hfac_eq, mul_div_cancel_left₀ _ hn_fac_ne]

/-- **Intermediate $C^j$ Rolle reduction for divided differences:** specialization of
`PaperLib.Lagrange.exists_dividedDiff_eq_mul_iteratedDeriv_of_differentiableOn` to
`ContDiffOn ℝ j f U`. -/
theorem exists_dividedDiff_eq_mul_iteratedDeriv {n j : ℕ} (hj : j ≤ n) {U : Set ℝ}
    (hU_ord : OrdConnected U) (hU_open : IsOpen U) {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (hxU : ∀ i, x i ∈ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ j f U) :
    ∃ z : Fin (n - j + 1) → ℝ,
      StrictMono z ∧
      (∀ i, z i ∈ Set.Icc (x 0) (x (Fin.last n))) ∧
      (∀ i, z i ∈ U) ∧
      ((n - j).factorial : ℝ) * dividedDiff z (iteratedDeriv j f) =
        (n.factorial : ℝ) * dividedDiff x f ∧
      dividedDiff x f =
        ((n - j).factorial : ℝ) / (n.factorial : ℝ) * dividedDiff z (iteratedDeriv j f) := by
  have hdiff := ((contDiffOn_nat_iff_iteratedDeriv_of_isOpen hU_open).mp hf).2
  obtain ⟨z, hz_mono, hz_Icc, _, hzU, hmul, hdiv⟩ :=
    exists_dividedDiff_eq_mul_iteratedDeriv_of_differentiableOn hj hU_ord hU_open hx hxU hdiff
  exact ⟨z, hz_mono, hz_Icc, hzU, hmul, hdiv⟩

/-- **Cauchy--Rolle mean-value identity for divided differences (differentiability form):** for
`1 ≤ n`, an open order-connected set `U : Set ℝ`, an injective tuple `x : Fin (n + 1) → ℝ` in `U`,
and `f : ℝ → ℝ` with `iteratedDeriv k f` differentiable on `U` for all `k < n`, there exists `ξ`
strictly between the minimum and maximum entries of `x` (hence `ξ ∈ U`) such that
`dividedDiff x f = iteratedDeriv n f ξ / n!`. -/
theorem exists_dividedDiff_eq_iteratedDeriv_div_factorial_of_differentiableOn {n : ℕ} (hn : 1 ≤ n)
    {U : Set ℝ} (hU_ord : OrdConnected U) (hU_open : IsOpen U) {x : Fin (n + 1) → ℝ}
    (hx : _root_.Function.Injective x) (hxU : ∀ i, x i ∈ U) {f : ℝ → ℝ}
    (hf : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) U) :
    ∃ ξ ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.sup' Finset.univ_nonempty x),
      ξ ∈ U ∧ dividedDiff x f = iteratedDeriv n f ξ / (n.factorial : ℝ) := by
  let y : Fin (n + 1) → ℝ := x ∘ Tuple.sort x
  have hy_mono : StrictMono y := Tuple.strictMono_comp_sort hx
  have hyU : ∀ i, y i ∈ U := fun i ↦ hxU (Tuple.sort x i)
  obtain ⟨z, _, _, hz_Ioo, hzU, _, hdiv⟩ :=
    exists_dividedDiff_eq_mul_iteratedDeriv_of_differentiableOn le_rfl hU_ord hU_open hy_mono hyU hf
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = y 0 := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (Tuple.sort x 0))) ?_
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hi : x i = y ((Tuple.sort x).symm i) := by simp [y]
    rw [hi]
    exact hy_mono.monotone (Fin.zero_le _)
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = y (Fin.last n) := by
    refine le_antisymm ?_ (Finset.le_sup' x (Finset.mem_univ (Tuple.sort x (Fin.last n))))
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi : x i = y ((Tuple.sort x).symm i) := by simp [y]
    rw [hi]
    exact hy_mono.monotone (Fin.le_last _)
  refine ⟨z 0, ?_, hzU 0, ?_⟩
  · rw [hinf, hsup]
    exact hz_Ioo hn 0
  · have hfac0 : ((n - n).factorial : ℝ) = 1 := by simp
    have hz_eq : dividedDiff z (iteratedDeriv n f) = iteratedDeriv n f (z 0) := by
      let e : Fin 1 ≃ Fin (n - n + 1) := finCongr (by omega)
      rw [← dividedDiff_comp_equiv z e (iteratedDeriv n f), dividedDiff_fin_one]
      rfl
    rw [← dividedDiff_comp_equiv x (Tuple.sort x) f, hdiv, hfac0, one_div, hz_eq, inv_mul_eq_div]

/-- **Cauchy--Rolle mean-value identity for divided differences ($C^n$ form):** for `1 ≤ n`, an
open order-connected set `U : Set ℝ`, an injective tuple `x : Fin (n + 1) → ℝ` in `U`, and
`ContDiffOn ℝ n f U`, there exists `ξ` strictly between `min_i x_i` and `max_i x_i` (with `ξ ∈ U`)
such that `dividedDiff x f = iteratedDeriv n f ξ / n!`. -/
theorem exists_dividedDiff_eq_iteratedDeriv_div_factorial {n : ℕ} (hn : 1 ≤ n) {U : Set ℝ}
    (hU_ord : OrdConnected U) (hU_open : IsOpen U) {x : Fin (n + 1) → ℝ}
    (hx : _root_.Function.Injective x) (hxU : ∀ i, x i ∈ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f U) :
    ∃ ξ ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.sup' Finset.univ_nonempty x),
      ξ ∈ U ∧ dividedDiff x f = iteratedDeriv n f ξ / (n.factorial : ℝ) :=
  exists_dividedDiff_eq_iteratedDeriv_div_factorial_of_differentiableOn hn hU_ord hU_open hx hxU
    ((contDiffOn_nat_iff_iteratedDeriv_of_isOpen hU_open).mp hf).2

/-- **Hermite--Genocchi simplex integral representation on open intervals:** for any open
order-connected set `U : Set ℝ`, `ContDiffOn ℝ n f U`, and pairwise distinct nodes
`x : Fin (n + 1) → ℝ` in `U`, `Lagrange.dividedDiff x f` equals `Lagrange.hermiteGenocchi n f x`. -/
theorem dividedDiff_eq_hermiteGenocchi_of_ordConnected {n : ℕ} {U : Set ℝ}
    (hU_ord : OrdConnected U) (hU_open : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f U)
    {x : Fin (n + 1) → ℝ} (hxU : ∀ i, x i ∈ U) (hx : _root_.Function.Injective x) :
    dividedDiff x f = hermiteGenocchi n f x :=
  dividedDiff_eq_hermiteGenocchi hU_open hU_ord.convex hf hxU hx

end RolleAndHermiteGenocchi

end PaperLib.Lagrange

namespace PaperLib.Function

section SecantReduction

/-- **Pinned-node secant reduction for `IsNIncreasingOn`:** if `f` is `(m + 1)`-increasing on `I`
and `d₀ ∈ I`, then `u ↦ (f d₀ - f u) / (d₀ - u)` is `m`-increasing on `I \ {d₀}`. -/
theorem IsNIncreasingOn.secant {m : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn (m + 1) I f)
    {d₀ : ℝ} (hd₀ : d₀ ∈ I) :
    IsNIncreasingOn m (I \ {d₀}) (fun u ↦ (f d₀ - f u) / (d₀ - u)) := by
  intro x hx hxI
  have hne : ∀ i, x i ≠ d₀ := fun i ↦ (hxI i).2
  rw [Lagrange.dividedDiff_secant_right hx hne f]
  refine hf (Fin.snoc x d₀) (injective_snoc hx hne) fun k ↦ ?_
  cases k using Fin.lastCases with
  | last => simpa using hd₀
  | cast i => simpa using (hxI i).1

/-- Symmetric secant variant of `PaperLib.Function.IsNIncreasingOn.secant` for
`u ↦ (f u - f d₀) / (u - d₀)`. -/
theorem IsNIncreasingOn.secant_sub {m : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn (m + 1) I f) {d₀ : ℝ} (hd₀ : d₀ ∈ I) :
    IsNIncreasingOn m (I \ {d₀}) (fun u ↦ (f u - f d₀) / (u - d₀)) :=
  (hf.secant hd₀).congr fun u _ ↦ by rw [← neg_sub (f d₀) (f u), ← neg_sub d₀ u, neg_div_neg_eq]

/-- **Pinned-node secant reduction for `IsNDecreasingOn`:** if `f` is `(m + 1)`-decreasing on `I`
and `d₀ ∈ I`, then `u ↦ (f d₀ - f u) / (d₀ - u)` is `m`-decreasing on `I \ {d₀}`. -/
theorem IsNDecreasingOn.secant {m : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn (m + 1) I f)
    {d₀ : ℝ} (hd₀ : d₀ ∈ I) :
    IsNDecreasingOn m (I \ {d₀}) (fun u ↦ (f d₀ - f u) / (d₀ - u)) :=
  (IsNIncreasingOn.secant hf hd₀).congr fun u _ ↦ by
    change (-f d₀ - -f u) / (d₀ - u) = -((f d₀ - f u) / (d₀ - u))
    ring

/-- Symmetric secant variant of `PaperLib.Function.IsNDecreasingOn.secant` for
`u ↦ (f u - f d₀) / (u - d₀)`. -/
theorem IsNDecreasingOn.secant_sub {m : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn (m + 1) I f) {d₀ : ℝ} (hd₀ : d₀ ∈ I) :
    IsNDecreasingOn m (I \ {d₀}) (fun u ↦ (f u - f d₀) / (u - d₀)) :=
  (hf.secant hd₀).congr fun u _ ↦ by rw [← neg_sub (f d₀) (f u), ← neg_sub d₀ u, neg_div_neg_eq]

end SecantReduction

section PopoviciuIncreasing

/-- **Popoviciu's derivative-sign characterization (differentiability form):** on an open
order-connected set `I : Set ℝ`, if `iteratedDeriv k f` is differentiable on `I` for every `k < n`,
then `f` is `n`-increasing on `I` if and only if `0 ≤ iteratedDeriv n f t` for all `t ∈ I`. -/
theorem isNIncreasingOn_iff_iteratedDeriv_nonneg_of_differentiableOn {n : ℕ} {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ}
    (hf : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) I) :
    IsNIncreasingOn n I f ↔ ∀ t ∈ I, 0 ≤ iteratedDeriv n f t := by
  refine ⟨fun hinc ↦ ?_, fun hnonneg ↦ ?_⟩
  · have hinc0 : IsNIncreasingOn (0 + n) I f := by simpa using hinc
    exact isNIncreasingOn_zero_iff.mp (hinc0.iteratedDeriv hI_open hf)
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact isNIncreasingOn_zero_iff.mpr (by simpa using hnonneg)
    · intro x hx hxI
      obtain ⟨ξ, _, hξI, hdd⟩ :=
        Lagrange.exists_dividedDiff_eq_iteratedDeriv_div_factorial_of_differentiableOn
          (Nat.pos_of_ne_zero hn0) hI_ord hI_open hx hxI hf
      rw [hdd]
      exact div_nonneg (hnonneg ξ hξI) (Nat.cast_nonneg _)

/-- **Popoviciu's smooth characterization (`C^n` criterion):** on an open interval `I : Set ℝ`
(`OrdConnected I`, `IsOpen I`), a function `f : ℝ → ℝ` satisfying `ContDiffOn ℝ n f I` is
`n`-increasing on `I` if and only if `0 ≤ iteratedDeriv n f t` for all `t ∈ I`. -/
theorem isNIncreasingOn_iff_iteratedDeriv_nonneg {n : ℕ} {I : Set ℝ} (hI_ord : OrdConnected I)
    (hI_open : IsOpen I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f I) :
    IsNIncreasingOn n I f ↔ ∀ t ∈ I, 0 ≤ iteratedDeriv n f t :=
  isNIncreasingOn_iff_iteratedDeriv_nonneg_of_differentiableOn hI_ord hI_open
    ((contDiffOn_nat_iff_iteratedDeriv_of_isOpen hI_open).mp hf).2

/-- **Popoviciu's `C^n` monotonicity characterization (`n + 1` form):** on an open interval
`I : Set ℝ`, a function `f : ℝ → ℝ` satisfying `ContDiffOn ℝ n f I` is `(n + 1)`-increasing on `I`
if and only if `iteratedDeriv n f` is `MonotoneOn` on `I`. -/
theorem isNIncreasingOn_succ_iff_monotoneOn_iteratedDeriv {n : ℕ} {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f I) :
    IsNIncreasingOn (n + 1) I f ↔ MonotoneOn (iteratedDeriv n f) I := by
  have hdiff := ((contDiffOn_nat_iff_iteratedDeriv_of_isOpen hI_open).mp hf).2
  refine ⟨fun hinc ↦ ?_, fun hmono ↦ ?_⟩
  · have hinc1 : IsNIncreasingOn (1 + n) I f := by rwa [Nat.add_comm]
    exact isNIncreasingOn_one_iff.mp (hinc1.iteratedDeriv hI_open hdiff)
  · rw [isNIncreasingOn_iff_strictMono]
    intro x hx hxI
    obtain ⟨z, hz_mono, _, hzI, _, hdiv⟩ :=
      Lagrange.exists_dividedDiff_eq_mul_iteratedDeriv (Nat.le_succ n) hI_ord hI_open hx hxI hf
    rw [hdiv]
    have hz' : IsNIncreasingOn 1 I (iteratedDeriv n f) := isNIncreasingOn_one_iff.mpr hmono
    let e : Fin (n + 1 - n + 1) ≃ Fin 2 := finCongr (by omega)
    have hdd_eq : _root_.Lagrange.dividedDiff z (iteratedDeriv n f) =
        _root_.Lagrange.dividedDiff (z ∘ e.symm) (iteratedDeriv n f) :=
      (_root_.Lagrange.dividedDiff_comp_equiv z e.symm _).symm
    rw [hdd_eq]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hz' (z ∘ e.symm) (hz_mono.injective.comp e.symm.injective) fun i ↦ hzI (e.symm i))

/-- **Popoviciu's `(n - 1)`-smooth characterization:** for `1 ≤ n` and an open interval `I : Set ℝ`
(`OrdConnected I`, `IsOpen I`), a function `f : ℝ → ℝ` satisfying `ContDiffOn ℝ (n - 1 : ℕ) f I` is
`n`-increasing on `I` if and only if `iteratedDeriv (n - 1) f` is `MonotoneOn` on `I`. -/
theorem isNIncreasingOn_iff_monotoneOn_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f I) :
    IsNIncreasingOn n I f ↔ MonotoneOn (iteratedDeriv (n - 1) f) I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m] at hf ⊢
  simpa using isNIncreasingOn_succ_iff_monotoneOn_iteratedDeriv hI_ord hI_open hf

private lemma secant_le_secant_of_isNIncreasingOn_two {S : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsNIncreasingOn 2 S φ) {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a < b) (hbc : b < c) :
    (φ b - φ a) / (b - a) ≤ (φ c - φ b) / (c - b) := by
  let x : Fin 3 → ℝ := ![a, b, c]
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · exact hab
    · exact hbc
  have hxS : ∀ i, x i ∈ S := fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hdd := hφ x hx.injective hxS
  rw [Lagrange.dividedDiff_fin_three hx.injective φ] at hdd
  change 0 ≤ ((φ c - φ b) / (c - b) - (φ b - φ a) / (b - a)) / (c - a) at hdd
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  rw [div_nonneg_iff] at hdd
  rcases hdd with ⟨hnum, _⟩ | ⟨_, hden⟩
  · exact sub_nonneg.mp hnum
  · linarith

private lemma differentiableAt_of_isNIncreasingOn_three {I : Set ℝ} (hI_ord : OrdConnected I)
    (hI_open : IsOpen I) {f : ℝ → ℝ} (hf : IsNIncreasingOn 3 I f) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    DifferentiableAt ℝ f x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open x₀ hx₀
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hleft_mem : x₀ - 3 * δ ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ - 3 * δ - x₀ = -(3 * δ) by ring, abs_neg,
      abs_of_pos (by positivity)]
    dsimp [δ]; linarith)
  have hright_mem : x₀ + 3 * δ ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ + 3 * δ - x₀ = 3 * δ by ring,
      abs_of_pos (by positivity)]
    dsimp [δ]; linarith)
  have hIcc_sub : Set.Icc (x₀ - 3 * δ) (x₀ + 3 * δ) ⊆ I := hI_ord.out hleft_mem hright_mem
  let φ : ℝ → ℝ := fun u ↦ (f u - f x₀) / (u - x₀)
  have hφ : IsNIncreasingOn 2 (I \ {x₀}) φ := hf.secant_sub hx₀
  let p₂ : ℝ := x₀ - 3 * δ
  let p₁ : ℝ := x₀ - 2 * δ
  let q₁ : ℝ := x₀ + 2 * δ
  let q₂ : ℝ := x₀ + 3 * δ
  have hp₂S : p₂ ∈ I \ {x₀} :=
    ⟨hIcc_sub ⟨le_rfl, by dsimp [p₂]; linarith⟩, ne_of_lt (by dsimp [p₂]; linarith)⟩
  have hp₁S : p₁ ∈ I \ {x₀} :=
    ⟨hIcc_sub ⟨by dsimp [p₁]; linarith, by dsimp [p₁]; linarith⟩,
      ne_of_lt (by dsimp [p₁]; linarith)⟩
  have hq₁S : q₁ ∈ I \ {x₀} :=
    ⟨hIcc_sub ⟨by dsimp [q₁]; linarith, by dsimp [q₁]; linarith⟩,
      ne_of_gt (by dsimp [q₁]; linarith)⟩
  have hq₂S : q₂ ∈ I \ {x₀} :=
    ⟨hIcc_sub ⟨by dsimp [q₂]; linarith, le_rfl⟩, ne_of_gt (by dsimp [q₂]; linarith)⟩
  let L : ℝ := max (|(φ p₁ - φ p₂) / (p₁ - p₂)|) (|(φ q₂ - φ q₁) / (q₂ - q₁)|)
  have hlip_lt : ∀ {u v : ℝ}, u ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} →
      v ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} → u < v → |φ v - φ u| ≤ L * (v - u) := by
    intro u v hu hv huv
    have huS : u ∈ I \ {x₀} :=
      ⟨hIcc_sub ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩
    have hvS : v ∈ I \ {x₀} :=
      ⟨hIcc_sub ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, hv.2⟩
    have h1 := secant_le_secant_of_isNIncreasingOn_two hφ hp₂S hp₁S huS
      (by dsimp [p₂, p₁]; linarith) (by dsimp [p₁]; linarith [hu.1.1])
    have h2 := secant_le_secant_of_isNIncreasingOn_two hφ hp₁S huS hvS
      (by dsimp [p₁]; linarith [hu.1.1]) huv
    have h3 := secant_le_secant_of_isNIncreasingOn_two hφ huS hvS hq₁S
      huv (by dsimp [q₁]; linarith [hv.1.2])
    have h4 := secant_le_secant_of_isNIncreasingOn_two hφ hvS hq₁S hq₂S
      (by dsimp [q₁]; linarith [hv.1.2]) (by dsimp [q₁, q₂]; linarith)
    have hlow : -L ≤ (φ v - φ u) / (v - u) := by
      have habs : -|(φ p₁ - φ p₂) / (p₁ - p₂)| ≤ (φ p₁ - φ p₂) / (p₁ - p₂) := neg_abs_le _
      exact (neg_le_neg (le_max_left _ _)).trans (habs.trans (h1.trans h2))
    have hhigh : (φ v - φ u) / (v - u) ≤ L :=
      (h3.trans h4).trans ((le_abs_self _).trans (le_max_right _ _))
    have habs_div : |(φ v - φ u) / (v - u)| ≤ L := abs_le.mpr ⟨hlow, hhigh⟩
    have hvu_pos : 0 < v - u := sub_pos.mpr huv
    rwa [abs_div, abs_of_pos hvu_pos, div_le_iff₀ hvu_pos] at habs_div
  have hlip : ∀ {u v : ℝ}, u ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} →
      v ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} → dist (φ u) (φ v) ≤ L * dist u v := by
    intro u v hu hv
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [Real.dist_eq, abs_sub_comm (φ u), Real.dist_eq, abs_sub_comm u,
        abs_of_pos (sub_pos.mpr huv)]
      exact hlip_lt hu hv huv
    · simp
    · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hvu)]
      exact hlip_lt hv hu hvu
  have hne : (𝓝[≠] x₀).NeBot := by
    refine ⟨fun hempty ↦ ?_⟩
    have hmem : (∅ : Set ℝ) ∈ 𝓝[≠] x₀ := Filter.empty_mem_iff_bot.mpr hempty
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨ρ, hρ, hsub⟩ := hmem
    have hx_mem : x₀ + ρ / 2 ∈ Metric.ball x₀ ρ ∩ ({x₀} : Set ℝ)ᶜ := by
      refine ⟨?_, ne_of_gt (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, show x₀ + ρ / 2 - x₀ = ρ / 2 by ring,
        abs_of_pos (by positivity)]
      linarith
    exact hsub hx_mem
  have hcauchy : Cauchy (Filter.map φ (𝓝[≠] x₀)) := by
    have hL_nonneg : 0 ≤ L := le_max_of_le_left (abs_nonneg _)
    refine Metric.cauchy_iff.mpr ⟨@Filter.map_neBot _ _ _ φ hne, fun ε' hε' ↦ ?_⟩
    have hL1 : 0 < L + 1 := by linarith
    set r : ℝ := min δ (ε' / (2 * (L + 1)))
    have hr : 0 < r := lt_min hδ (by positivity)
    let s : Set ℝ := Metric.ball x₀ r \ {x₀}
    have hs_nhds : s ∈ 𝓝[≠] x₀ :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr)) self_mem_nhdsWithin
    refine ⟨φ '' s, Filter.image_mem_map hs_nhds, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hr_le_δ : r ≤ δ := min_le_left _ _
    have hr_le_ε : 2 * r ≤ ε' / (L + 1) := by
      have hm : r ≤ ε' / (2 * (L + 1)) := min_le_right _ _
      calc 2 * r ≤ 2 * (ε' / (2 * (L + 1))) := by linarith
        _ = ε' / (L + 1) := by field_simp [hL1.ne']
    have hu_mem : u ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} := by
      have hub := Metric.mem_ball.mp hu.1
      rw [Real.dist_eq, abs_lt] at hub
      exact ⟨⟨by linarith, by linarith⟩, hu.2⟩
    have hv_mem : v ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} := by
      have hvb := Metric.mem_ball.mp hv.1
      rw [Real.dist_eq, abs_lt] at hvb
      exact ⟨⟨by linarith, by linarith⟩, hv.2⟩
    have hduv : dist u v < 2 * r := by
      calc dist u v ≤ dist u x₀ + dist x₀ v := dist_triangle u x₀ v
        _ = dist u x₀ + dist v x₀ := by rw [dist_comm x₀ v]
        _ < r + r := add_lt_add (Metric.mem_ball.mp hu.1) (Metric.mem_ball.mp hv.1)
        _ = 2 * r := by ring
    calc dist (φ u) (φ v)
      _ ≤ L * dist u v := hlip hu_mem hv_mem
      _ ≤ (L + 1) * dist u v :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (2 * r) := mul_lt_mul_of_pos_left hduv hL1
      _ ≤ (L + 1) * (ε' / (L + 1)) := mul_le_mul_of_nonneg_left hr_le_ε hL1.le
      _ = ε' := mul_div_cancel₀ ε' hL1.ne'
  obtain ⟨d, hd⟩ := CompleteSpace.complete hcauchy
  have hd_tendsto : Tendsto φ (𝓝[≠] x₀) (𝓝 d) := hd
  have hslope : Tendsto (slope f x₀) (𝓝[≠] x₀) (𝓝 d) :=
    hd_tendsto.congr fun u ↦ by simp [φ, slope_def_field]
  exact (hasDerivAt_iff_tendsto_slope.mpr hslope).differentiableAt

private lemma contDiffOn_and_convexOn_of_isNIncreasingOn_add_two :
    ∀ (m : ℕ) {I : Set ℝ}, OrdConnected I → IsOpen I → ∀ {f : ℝ → ℝ},
      IsNIncreasingOn (m + 2) I f → ContDiffOn ℝ m f I ∧ ConvexOn ℝ I (iteratedDeriv m f)
  | 0, I, hI_ord, hI_open, f, hf => by
      have hconv : ConvexOn ℝ I f := (isNIncreasingOn_two_iff_convexOn hI_ord.convex).mp hf
      have hcont : ContinuousOn f I := by
        simpa [hI_open.interior_eq] using hconv.continuousOn_interior
      exact ⟨contDiffOn_zero.mpr hcont, by simpa using hconv⟩
  | 1, I, hI_ord, hI_open, f, hf => by
      have hdiff : DifferentiableOn ℝ f I := fun x hx ↦
        (differentiableAt_of_isNIncreasingOn_three hI_ord hI_open hf hx).differentiableWithinAt
      have hf' : IsNIncreasingOn 2 I (deriv f) := hf.deriv hI_open hdiff
      obtain ⟨hc', hconv'⟩ :=
        contDiffOn_and_convexOn_of_isNIncreasingOn_add_two 0 hI_ord hI_open hf'
      exact ⟨contDiffOn_succ_of_differentiableOn_deriv hI_open hdiff hc',
        by simpa [iteratedDeriv_one] using hconv'⟩
  | k + 2, I, hI_ord, hI_open, f, hf => by
      have hdiff : DifferentiableOn ℝ f I := by
        intro x₀ hx₀
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open x₀ hx₀
        let d₀ : ℝ := x₀ + ε / 2
        have hd₀_gt : x₀ < d₀ := by dsimp [d₀]; linarith
        have hd₀I : d₀ ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show d₀ - x₀ = ε / 2 by dsimp [d₀]; ring,
            abs_of_pos (by positivity)]
          linarith)
        let J : Set ℝ := I ∩ Set.Iio d₀
        have hJ_ord : OrdConnected J := hI_ord.inter ordConnected_Iio
        have hJ_open : IsOpen J := hI_open.inter isOpen_Iio
        have hx₀J : x₀ ∈ J := ⟨hx₀, hd₀_gt⟩
        have hJ_sub : J ⊆ I \ {d₀} := fun u hu ↦ ⟨hu.1, hu.2.ne⟩
        let g : ℝ → ℝ := fun u ↦ (f d₀ - f u) / (d₀ - u)
        have hg_inc : IsNIncreasingOn (k + 1 + 2) J g := (hf.secant hd₀I).mono hJ_sub
        obtain ⟨hg_cd, _⟩ :=
          contDiffOn_and_convexOn_of_isNIncreasingOn_add_two (k + 1) hJ_ord hJ_open hg_inc
        have hg_diffOn : DifferentiableOn ℝ g J := by
          simpa using ((contDiffOn_nat_iff_iteratedDeriv_of_isOpen hJ_open).mp hg_cd).2 0
            (Nat.zero_lt_succ k)
        have hg_diffAt : DifferentiableAt ℝ g x₀ :=
          hg_diffOn.differentiableAt (hJ_open.mem_nhds hx₀J)
        have heq : (fun u ↦ f d₀ - (d₀ - u) * g u) =ᶠ[𝓝 x₀] f := by
          filter_upwards [hJ_open.mem_nhds hx₀J] with u hu
          have hne : d₀ - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
          dsimp only [g]
          rw [mul_div_cancel₀ _ hne, sub_sub_cancel]
        have hcomb : DifferentiableAt ℝ (fun u ↦ f d₀ - (d₀ - u) * g u) x₀ :=
          (differentiableAt_const (f d₀)).sub
            (((differentiableAt_const d₀).sub differentiableAt_id).mul hg_diffAt)
        exact (hcomb.congr_of_eventuallyEq heq.symm).differentiableWithinAt
      have hf' : IsNIncreasingOn (k + 1 + 2) I (deriv f) := hf.deriv hI_open hdiff
      obtain ⟨hc', hconv'⟩ :=
        contDiffOn_and_convexOn_of_isNIncreasingOn_add_two (k + 1) hI_ord hI_open hf'
      refine ⟨contDiffOn_succ_of_differentiableOn_deriv hI_open hdiff hc', ?_⟩
      rwa [iteratedDeriv_succ']

/-- **Popoviciu's automatic regularity and convexity characterization (`n + 2` form):** on any open
interval `I : Set ℝ` (`OrdConnected I`, `IsOpen I`), an arbitrary function `f : ℝ → ℝ` (with no
prior continuity or measurability assumption) is `(n + 2)`-increasing on `I` if and only if
`ContDiffOn ℝ n f I` and `ConvexOn ℝ I (iteratedDeriv n f)`. -/
theorem isNIncreasingOn_add_two_iff_contDiffOn_and_convexOn {n : ℕ} {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ} :
    IsNIncreasingOn (n + 2) I f ↔ ContDiffOn ℝ n f I ∧ ConvexOn ℝ I (iteratedDeriv n f) := by
  refine ⟨contDiffOn_and_convexOn_of_isNIncreasingOn_add_two n hI_ord hI_open, ?_⟩
  rintro ⟨hf_cd, hf_conv⟩
  rw [isNIncreasingOn_iff_strictMono]
  intro x hx hxI
  obtain ⟨z, hz_mono, _, hzI, _, hdiv⟩ :=
    Lagrange.exists_dividedDiff_eq_mul_iteratedDeriv (Nat.le_add_right n 2) hI_ord hI_open hx hxI
      hf_cd
  rw [hdiv]
  have hz' : IsNIncreasingOn 2 I (iteratedDeriv n f) :=
    (isNIncreasingOn_two_iff_convexOn hI_ord.convex).mpr hf_conv
  let e : Fin (n + 2 - n + 1) ≃ Fin 3 := finCongr (by omega)
  have hdd_eq : _root_.Lagrange.dividedDiff z (iteratedDeriv n f) =
      _root_.Lagrange.dividedDiff (z ∘ e.symm) (iteratedDeriv n f) :=
    (_root_.Lagrange.dividedDiff_comp_equiv z e.symm _).symm
  rw [hdd_eq]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (hz' (z ∘ e.symm) (hz_mono.injective.comp e.symm.injective) fun i ↦ hzI (e.symm i))

/-- **Popoviciu's automatic regularity and convexity characterization:** for `2 ≤ n` and any open
interval `I : Set ℝ` (`OrdConnected I`, `IsOpen I`), an arbitrary function `f : ℝ → ℝ` (with no
prior continuity or measurability assumption) is `n`-increasing on `I` if and only if
`ContDiffOn ℝ (n - 2 : ℕ) f I` and `ConvexOn ℝ I (iteratedDeriv (n - 2) f)`. -/
theorem isNIncreasingOn_iff_contDiffOn_and_convexOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ} :
    IsNIncreasingOn n I f ↔
      ContDiffOn ℝ (n - 2 : ℕ) f I ∧ ConvexOn ℝ I (iteratedDeriv (n - 2) f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  simpa using isNIncreasingOn_add_two_iff_contDiffOn_and_convexOn (n := m) hI_ord hI_open (f := f)

/-- Every `n`-increasing function (`2 ≤ n`) on an open interval `I : Set ℝ` automatically belongs
to `C^{n - 2}(I)`. -/
theorem IsNIncreasingOn.contDiffOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    (hn : 2 ≤ n) (hI_ord : OrdConnected I) (hI_open : IsOpen I) :
    ContDiffOn ℝ (n - 2 : ℕ) f I :=
  ((isNIncreasingOn_iff_contDiffOn_and_convexOn hn hI_ord hI_open).mp hf).1

/-- Every `n`-increasing function (`2 ≤ n`) on an open interval `I : Set ℝ` is automatically
continuous on `I`. -/
theorem IsNIncreasingOn.continuousOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNIncreasingOn n I f)
    (hn : 2 ≤ n) (hI_ord : OrdConnected I) (hI_open : IsOpen I) :
    ContinuousOn f I :=
  (hf.contDiffOn hn hI_ord hI_open).continuousOn

/-- Every `n`-increasing function (`2 ≤ n`) on an open interval `I : Set ℝ` has convex `(n - 2)`-nd
derivative on `I`. -/
theorem IsNIncreasingOn.convexOn_iteratedDeriv {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNIncreasingOn n I f) (hn : 2 ≤ n) (hI_ord : OrdConnected I) (hI_open : IsOpen I) :
    ConvexOn ℝ I (_root_.iteratedDeriv (n - 2) f) :=
  ((isNIncreasingOn_iff_contDiffOn_and_convexOn hn hI_ord hI_open).mp hf).2

end PopoviciuIncreasing

section PopoviciuDecreasing

/-- **Derivative-sign characterization of `IsNDecreasingOn` (differentiability form):** on an open
order-connected set `I : Set ℝ`, if `iteratedDeriv k f` is differentiable on `I` for every `k < n`,
then `f` is `n`-decreasing on `I` if and only if `iteratedDeriv n f t ≤ 0` for all `t ∈ I`. -/
theorem isNDecreasingOn_iff_iteratedDeriv_nonpos_of_differentiableOn {n : ℕ} {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ}
    (hf : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) I) :
    IsNDecreasingOn n I f ↔ ∀ t ∈ I, iteratedDeriv n f t ≤ 0 := by
  have hf_neg : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k (-f)) I := by
    intro k hk
    have heq : iteratedDeriv k (-f) = -iteratedDeriv k f := funext (iteratedDeriv_neg k f)
    rw [heq]
    exact (hf k hk).neg
  rw [isNDecreasingOn_def,
    isNIncreasingOn_iff_iteratedDeriv_nonneg_of_differentiableOn hI_ord hI_open hf_neg]
  refine forall₂_congr fun t _ ↦ ?_
  rw [iteratedDeriv_neg, Left.nonneg_neg_iff]

/-- **Popoviciu's smooth characterization for `IsNDecreasingOn`:** on an open interval `I : Set ℝ`
(`OrdConnected I`, `IsOpen I`), a function `f : ℝ → ℝ` satisfying `ContDiffOn ℝ n f I` is
`n`-decreasing on `I` if and only if `iteratedDeriv n f t ≤ 0` for all `t ∈ I`. -/
theorem isNDecreasingOn_iff_iteratedDeriv_nonpos {n : ℕ} {I : Set ℝ} (hI_ord : OrdConnected I)
    (hI_open : IsOpen I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f I) :
    IsNDecreasingOn n I f ↔ ∀ t ∈ I, iteratedDeriv n f t ≤ 0 :=
  isNDecreasingOn_iff_iteratedDeriv_nonpos_of_differentiableOn hI_ord hI_open
    ((contDiffOn_nat_iff_iteratedDeriv_of_isOpen hI_open).mp hf).2

/-- **`C^n` antitonicity characterization of `IsNDecreasingOn` (`n + 1` form):** on an open
interval `I : Set ℝ`, a function `f : ℝ → ℝ` satisfying `ContDiffOn ℝ n f I` is `(n + 1)`-decreasing
on `I` if and only if `iteratedDeriv n f` is `AntitoneOn` on `I`. -/
theorem isNDecreasingOn_succ_iff_antitoneOn_iteratedDeriv {n : ℕ} {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f I) :
    IsNDecreasingOn (n + 1) I f ↔ AntitoneOn (iteratedDeriv n f) I := by
  rw [← isNIncreasingOn_neg_fun_iff,
    isNIncreasingOn_succ_iff_monotoneOn_iteratedDeriv hI_ord hI_open hf.neg]
  have heq : iteratedDeriv n (fun x ↦ -f x) = -iteratedDeriv n f :=
    funext (iteratedDeriv_fun_neg n f)
  rw [heq]
  exact ⟨fun h a ha b hb hab ↦ neg_le_neg_iff.mp (h ha hb hab),
    fun h a ha b hb hab ↦ neg_le_neg (h ha hb hab)⟩

/-- **Popoviciu's `(n - 1)`-smooth characterization for `IsNDecreasingOn`:** for `1 ≤ n` and an open
interval `I : Set ℝ`, a function `f : ℝ → ℝ` satisfying `ContDiffOn ℝ (n - 1 : ℕ) f I` is
`n`-decreasing on `I` if and only if `iteratedDeriv (n - 1) f` is `AntitoneOn` on `I`. -/
theorem isNDecreasingOn_iff_antitoneOn_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f I) :
    IsNDecreasingOn n I f ↔ AntitoneOn (iteratedDeriv (n - 1) f) I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m] at hf ⊢
  simpa using isNDecreasingOn_succ_iff_antitoneOn_iteratedDeriv hI_ord hI_open hf

/-- **Popoviciu's automatic regularity and concavity characterization for `IsNDecreasingOn`
(`n + 2` form):** on any open interval `I : Set ℝ` (`OrdConnected I`, `IsOpen I`), an arbitrary
function `f : ℝ → ℝ` is `(n + 2)`-decreasing on `I` if and only if `ContDiffOn ℝ n f I` and
`ConcaveOn ℝ I (iteratedDeriv n f)`. -/
theorem isNDecreasingOn_add_two_iff_contDiffOn_and_concaveOn {n : ℕ} {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ} :
    IsNDecreasingOn (n + 2) I f ↔ ContDiffOn ℝ n f I ∧ ConcaveOn ℝ I (iteratedDeriv n f) := by
  rw [← isNIncreasingOn_neg_fun_iff,
    isNIncreasingOn_add_two_iff_contDiffOn_and_convexOn hI_ord hI_open]
  have heq : iteratedDeriv n (fun x ↦ -f x) = -iteratedDeriv n f :=
    funext (iteratedDeriv_fun_neg n f)
  rw [heq, neg_convexOn_iff]
  exact and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩ Iff.rfl

/-- **Popoviciu's automatic regularity and concavity characterization for `IsNDecreasingOn`:** for
`2 ≤ n` and any open interval `I : Set ℝ` (`OrdConnected I`, `IsOpen I`), an arbitrary function
`f : ℝ → ℝ` is `n`-decreasing on `I` if and only if `ContDiffOn ℝ (n - 2 : ℕ) f I` and
`ConcaveOn ℝ I (iteratedDeriv (n - 2) f)`. -/
theorem isNDecreasingOn_iff_contDiffOn_and_concaveOn {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {f : ℝ → ℝ} :
    IsNDecreasingOn n I f ↔
      ContDiffOn ℝ (n - 2 : ℕ) f I ∧ ConcaveOn ℝ I (iteratedDeriv (n - 2) f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  simpa using isNDecreasingOn_add_two_iff_contDiffOn_and_concaveOn (n := m) hI_ord hI_open (f := f)

/-- Every `n`-decreasing function (`2 ≤ n`) on an open interval `I : Set ℝ` automatically belongs
to `C^{n - 2}(I)`. -/
theorem IsNDecreasingOn.contDiffOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    (hn : 2 ≤ n) (hI_ord : OrdConnected I) (hI_open : IsOpen I) :
    ContDiffOn ℝ (n - 2 : ℕ) f I :=
  ((isNDecreasingOn_iff_contDiffOn_and_concaveOn hn hI_ord hI_open).mp hf).1

/-- Every `n`-decreasing function (`2 ≤ n`) on an open interval `I : Set ℝ` is automatically
continuous on `I`. -/
theorem IsNDecreasingOn.continuousOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsNDecreasingOn n I f)
    (hn : 2 ≤ n) (hI_ord : OrdConnected I) (hI_open : IsOpen I) :
    ContinuousOn f I :=
  (hf.contDiffOn hn hI_ord hI_open).continuousOn

/-- Every `n`-decreasing function (`2 ≤ n`) on an open interval `I : Set ℝ` has concave `(n - 2)`-nd
derivative on `I`. -/
theorem IsNDecreasingOn.concaveOn_iteratedDeriv {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNDecreasingOn n I f) (hn : 2 ≤ n) (hI_ord : OrdConnected I) (hI_open : IsOpen I) :
    ConcaveOn ℝ I (_root_.iteratedDeriv (n - 2) f) :=
  ((isNDecreasingOn_iff_contDiffOn_and_concaveOn hn hI_ord hI_open).mp hf).2

end PopoviciuDecreasing

section TruncatedPowerSplines

/-- The right-continuous unit step function `(Set.Ici τ).indicator 1` with knot `τ : ℝ`, taking
value `1` on `[τ, ∞)` and `0` on `(-∞, τ)`. -/
@[expose] noncomputable def unitStepAt (τ : ℝ) (t : ℝ) : ℝ :=
  (Set.Ici τ).indicator 1 t

/-- Unapplied definitional unfolding of `PaperLib.Function.unitStepAt`. -/
theorem unitStepAt_def (τ : ℝ) :
    unitStepAt τ = (Set.Ici τ).indicator 1 :=
  rfl

/-- Pointwise evaluation of `PaperLib.Function.unitStepAt` via `Set.indicator`. -/
@[grind =]
theorem unitStepAt_apply (τ t : ℝ) :
    unitStepAt τ t = (Set.Ici τ).indicator 1 t :=
  rfl

/-- For `τ ≤ t`, `PaperLib.Function.unitStepAt τ t = 1`. -/
theorem unitStepAt_of_le {τ t : ℝ} (h : τ ≤ t) : unitStepAt τ t = 1 :=
  Set.indicator_of_mem h 1

/-- For `t < τ`, `PaperLib.Function.unitStepAt τ t = 0`. -/
theorem unitStepAt_of_lt {τ t : ℝ} (h : t < τ) : unitStepAt τ t = 0 :=
  Set.indicator_of_notMem h.not_ge 1

/-- The step function `PaperLib.Function.unitStepAt τ` is nondecreasing on `ℝ`. -/
theorem monotone_unitStepAt (τ : ℝ) : Monotone (unitStepAt τ) := by
  intro a b hab
  by_cases ha : τ ≤ a
  · rw [unitStepAt_of_le ha, unitStepAt_of_le (ha.trans hab)]
  · rw [unitStepAt_of_lt (lt_of_not_ge ha), unitStepAt_apply]
    exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one

/-- On any subset `I : Set ℝ`, `PaperLib.Function.unitStepAt τ` is `1`-increasing. -/
theorem isNIncreasingOn_one_unitStepAt (τ : ℝ) (I : Set ℝ) :
    IsNIncreasingOn 1 I (unitStepAt τ) :=
  isNIncreasingOn_one_iff.mpr ((monotone_unitStepAt τ).monotoneOn I)

/-- The step function `PaperLib.Function.unitStepAt τ` is discontinuous at its knot `τ`. -/
theorem not_continuousAt_unitStepAt (τ : ℝ) : ¬ ContinuousAt (unitStepAt τ) τ := by
  intro hc
  have hu : Tendsto (fun k : ℕ ↦ τ - 1 / ((k : ℝ) + 1)) atTop (𝓝 τ) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  have hlim1 : Tendsto (fun k : ℕ ↦ unitStepAt τ (τ - 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (unitStepAt τ τ)) := hc.tendsto.comp hu
  have heq0 : (fun k : ℕ ↦ unitStepAt τ (τ - 1 / ((k : ℝ) + 1))) = fun _ ↦ (0 : ℝ) := by
    ext k
    refine unitStepAt_of_lt ?_
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  rw [heq0, unitStepAt_of_le le_rfl] at hlim1
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h01

/-- On any open interval `I : Set ℝ` (`OrdConnected I`, `IsOpen I`) containing `τ`, the step
function `PaperLib.Function.unitStepAt τ` is not `n`-increasing for any `2 ≤ n`. -/
theorem not_isNIncreasingOn_unitStepAt_of_two_le {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI_open : IsOpen I) {τ : ℝ} (hτ : τ ∈ I) :
    ¬ IsNIncreasingOn n I (unitStepAt τ) := by
  intro hf
  exact not_continuousAt_unitStepAt τ
    ((hf.continuousOn hn hI_ord hI_open).continuousAt (hI_open.mem_nhds hτ))

/-- Sharpness at `n = 1`: on every nonempty open set `I : Set ℝ`, there exists a `1`-increasing
function on `I` that is not continuous on `I`. -/
theorem exists_isNIncreasingOn_one_not_continuousOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_ne : I.Nonempty) :
    ∃ f : ℝ → ℝ, IsNIncreasingOn 1 I f ∧ ¬ ContinuousOn f I := by
  obtain ⟨τ, hτ⟩ := hI_ne
  exact ⟨unitStepAt τ, isNIncreasingOn_one_unitStepAt τ I, fun hc ↦
    not_continuousAt_unitStepAt τ (hc.continuousAt (hI_open.mem_nhds hτ))⟩

/-- The normalized degree-`(n - 1)` truncated power spline
`max (t - τ) 0 ^ (n - 1) / (n - 1)!` with knot `τ : ℝ`. -/
@[expose] noncomputable def truncatedPowerSpline (n : ℕ) (τ : ℝ) (t : ℝ) : ℝ :=
  max (t - τ) 0 ^ (n - 1) / ((n - 1).factorial : ℝ)

/-- Unapplied definitional unfolding of `PaperLib.Function.truncatedPowerSpline`. -/
theorem truncatedPowerSpline_def (n : ℕ) (τ : ℝ) :
    truncatedPowerSpline n τ = fun t ↦ max (t - τ) 0 ^ (n - 1) / ((n - 1).factorial : ℝ) :=
  rfl

/-- Pointwise formula for `PaperLib.Function.truncatedPowerSpline`. -/
@[grind =]
theorem truncatedPowerSpline_apply (n : ℕ) (τ t : ℝ) :
    truncatedPowerSpline n τ t = max (t - τ) 0 ^ (n - 1) / ((n - 1).factorial : ℝ) :=
  rfl

/-- At order `n = 2`, `PaperLib.Function.truncatedPowerSpline 2 τ` reduces to the positive-part ramp
`t ↦ max (t - τ) 0`. -/
theorem truncatedPowerSpline_two (τ : ℝ) :
    truncatedPowerSpline 2 τ = fun t ↦ max (t - τ) 0 := by
  ext t
  simp [truncatedPowerSpline_apply]

/-- For `3 ≤ m`, `PaperLib.Function.truncatedPowerSpline m τ` is everywhere differentiable on `ℝ`
with derivative `PaperLib.Function.truncatedPowerSpline (m - 1) τ`. -/
theorem hasDerivAt_truncatedPowerSpline_of_three_le {m : ℕ} (hm : 3 ≤ m) (τ t : ℝ) :
    HasDerivAt (truncatedPowerSpline m τ) (truncatedPowerSpline (m - 1) τ t) t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hm1 : 3 + r - 1 = r + 2 := by omega
  have hm2 : 3 + r - 1 - 1 = r + 1 := by omega
  rcases lt_trichotomy t τ with hlt | rfl | hgt
  · have heq : truncatedPowerSpline (3 + r) τ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have hmax : max (s - τ) 0 = 0 := max_eq_right (by linarith [ Set.mem_Iio.mp hs ])
      simp [truncatedPowerSpline_apply, hm1, hmax]
    have hval : truncatedPowerSpline (3 + r - 1) τ t = 0 := by
      have hmax : max (t - τ) 0 = 0 := max_eq_right (by linarith)
      rw [truncatedPowerSpline_apply, hm2, hmax, zero_pow (Nat.succ_ne_zero r), zero_div]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · have hval : truncatedPowerSpline (3 + r - 1) t t = 0 := by
      rw [truncatedPowerSpline_apply, hm2, sub_self, max_self, zero_pow (Nat.succ_ne_zero r),
        zero_div]
    have hval0 : truncatedPowerSpline (3 + r) t t = 0 := by
      rw [truncatedPowerSpline_apply, hm1, sub_self, max_self, zero_pow (Nat.succ_ne_zero _),
        zero_div]
    rw [hval, hasDerivAt_iff_tendsto_slope]
    let B : ℝ → ℝ := fun s ↦ |s - t| ^ (r + 1) / ((r + 2).factorial : ℝ)
    have hB_cont : ContinuousAt B t := by
      dsimp only [B]
      fun_prop
    have hB0 : B t = 0 := by simp [B]
    have hB_lim : Tendsto B (𝓝[≠] t) (𝓝 0) :=
      (hB0 ▸ hB_cont.tendsto).mono_left nhdsWithin_le_nhds
    have hnorm_le : ∀ s : ℝ, ‖slope (truncatedPowerSpline (3 + r) t) t s‖ ≤ B s := by
      intro s
      rw [Real.norm_eq_abs, slope_def_field, hval0, sub_zero]
      rcases le_or_gt s t with hst | hst
      · have hmax : max (s - t) 0 = 0 := max_eq_right (sub_nonpos.mpr hst)
        have hzero : truncatedPowerSpline (3 + r) t s = 0 := by
          rw [truncatedPowerSpline_apply, hm1, hmax, zero_pow (Nat.succ_ne_zero _), zero_div]
        rw [hzero, zero_div, abs_zero]
        dsimp only [B]
        positivity
      · have hpos : 0 < s - t := sub_pos.mpr hst
        have hmax : max (s - t) 0 = s - t := max_eq_left hpos.le
        have heq_s : truncatedPowerSpline (3 + r) t s / (s - t) =
            (s - t) ^ (r + 1) / ((r + 2).factorial : ℝ) := by
          rw [truncatedPowerSpline_apply, hm1, hmax, pow_succ (s - t) (r + 1), div_div,
            mul_div_mul_right _ _ hpos.ne']
        rw [heq_s, abs_div, abs_pow,
          abs_of_pos (a := ((r + 2).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hB_lim)
  · have heq : truncatedPowerSpline (3 + r) τ =ᶠ[𝓝 t]
        fun s ↦ (s - τ) ^ (r + 2) / ((r + 2).factorial : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      have hmax : max (s - τ) 0 = s - τ := max_eq_left (by linarith [Set.mem_Ioi.mp hs])
      simp [truncatedPowerSpline_apply, hm1, hmax]
    have hd_poly : HasDerivAt (fun s ↦ (s - τ) ^ (r + 2) / ((r + 2).factorial : ℝ))
        (((r + 2 : ℕ) * (t - τ) ^ (r + 1) * 1) / ((r + 2).factorial : ℝ)) t :=
      (((hasDerivAt_id t).sub_const τ).pow (r + 2)).div_const ((r + 2).factorial : ℝ)
    have hval : (((r + 2 : ℕ) * (t - τ) ^ (r + 1) * 1) / ((r + 2).factorial : ℝ)) =
        truncatedPowerSpline (3 + r - 1) τ t := by
      have hmax : max (t - τ) 0 = t - τ := max_eq_left (by linarith)
      have hr2_ne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [truncatedPowerSpline_apply, hm2, hmax, mul_one, Nat.factorial_succ (r + 1),
        Nat.cast_mul, mul_div_mul_left _ _ hr2_ne]
    rw [← hval]
    exact hd_poly.congr_of_eventuallyEq heq

/-- Pointwise derivative identity
`deriv (truncatedPowerSpline m τ) = truncatedPowerSpline (m - 1) τ` for `3 ≤ m`. -/
theorem deriv_truncatedPowerSpline_of_three_le {m : ℕ} (hm : 3 ≤ m) (τ : ℝ) :
    deriv (truncatedPowerSpline m τ) = truncatedPowerSpline (m - 1) τ :=
  funext fun t ↦ (hasDerivAt_truncatedPowerSpline_of_three_le hm τ t).deriv

/-- For `2 ≤ n` and `k ≤ n - 2`, the `k`-th iterated derivative of
`PaperLib.Function.truncatedPowerSpline n τ` equals
`PaperLib.Function.truncatedPowerSpline (n - k) τ`. -/
theorem iteratedDeriv_truncatedPowerSpline {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 2) (τ : ℝ) :
    iteratedDeriv k (truncatedPowerSpline n τ) = truncatedPowerSpline (n - k) τ := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_truncatedPowerSpline_of_three_le (by omega),
      ih (n := n - 1) (by omega) (by omega), Nat.sub_sub]
    rw [Nat.add_comm 1 k]

/-- Pointwise formula for the `k`-th iterated derivative (`k ≤ n - 2`) of
`PaperLib.Function.truncatedPowerSpline n τ`: `max (t - τ) 0 ^ (n - 1 - k) / (n - 1 - k)!`. -/
theorem iteratedDeriv_truncatedPowerSpline_apply {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 2)
    (τ t : ℝ) :
    iteratedDeriv k (truncatedPowerSpline n τ) t =
      max (t - τ) 0 ^ (n - 1 - k) / ((n - 1 - k).factorial : ℝ) := by
  rw [iteratedDeriv_truncatedPowerSpline hn hk τ, truncatedPowerSpline_apply,
    show n - k - 1 = n - 1 - k by omega]

/-- For `2 ≤ n`, the `(n - 2)`-nd iterated derivative of
`PaperLib.Function.truncatedPowerSpline n τ` is the convex ramp `t ↦ max (t - τ) 0`. -/
theorem iteratedDeriv_sub_two_truncatedPowerSpline {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) :
    iteratedDeriv (n - 2) (truncatedPowerSpline n τ) = fun t ↦ max (t - τ) 0 := by
  rw [iteratedDeriv_truncatedPowerSpline hn le_rfl τ, show n - (n - 2) = 2 by omega,
    truncatedPowerSpline_two]

/-- For `2 ≤ n`, `PaperLib.Function.truncatedPowerSpline n τ` belongs to `C^{n - 2}(ℝ)`. -/
theorem contDiff_truncatedPowerSpline {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) :
    ContDiff ℝ (n - 2 : ℕ) (truncatedPowerSpline n τ) := by
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [iteratedDeriv_truncatedPowerSpline hn hm τ, truncatedPowerSpline_def]
    fun_prop
  · rw [iteratedDeriv_truncatedPowerSpline hn hm.le τ]
    exact fun t ↦ (hasDerivAt_truncatedPowerSpline_of_three_le (by omega) τ t).differentiableAt

private lemma convexOn_max_sub_zero (τ : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ max (t - τ) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine max_le ?_ ?_
  · calc a * x + b * y - τ
      _ = a * (x - τ) + b * (y - τ) := by linear_combination τ * hab
      _ ≤ a * max (x - τ) 0 + b * max (y - τ) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

/-- For `2 ≤ n`, `PaperLib.Function.truncatedPowerSpline n τ` is `n`-increasing globally on
`Set.univ`. -/
theorem isNIncreasingOn_truncatedPowerSpline {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) :
    IsNIncreasingOn n Set.univ (truncatedPowerSpline n τ) := by
  refine (isNIncreasingOn_iff_contDiffOn_and_convexOn hn ordConnected_univ isOpen_univ).mpr
    ⟨(contDiff_truncatedPowerSpline hn τ).contDiffOn, ?_⟩
  rw [iteratedDeriv_sub_two_truncatedPowerSpline hn τ]
  exact convexOn_max_sub_zero τ

/-- For `2 ≤ n`, `PaperLib.Function.truncatedPowerSpline n τ` is `n`-increasing on every subset
`I : Set ℝ`. -/
theorem isNIncreasingOn_truncatedPowerSpline_on {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) (I : Set ℝ) :
    IsNIncreasingOn n I (truncatedPowerSpline n τ) :=
  (isNIncreasingOn_truncatedPowerSpline hn τ).mono (Set.subset_univ I)

private lemma not_differentiableAt_max_sub_zero (τ : ℝ) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max (t - τ) 0) τ := by
  intro hd
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  have heq_left : slope (fun t : ℝ ↦ max (t - τ) 0) τ =ᶠ[𝓝[<] τ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < τ)
    rw [slope_def_field, max_eq_right (sub_nonpos.mpr hs.le), sub_self, max_self, sub_zero,
      zero_div]
  have heq_right : slope (fun t : ℝ ↦ max (t - τ) 0) τ =ᶠ[𝓝[>] τ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : τ < s)
    have hpos : 0 < s - τ := sub_pos.mpr hs
    rw [slope_def_field, max_eq_left hpos.le, sub_self, max_self, sub_zero, div_self hpos.ne']
  have hd0 : deriv (fun t : ℝ ↦ max (t - τ) 0) τ = 0 :=
    tendsto_nhds_unique (hleft.congr' heq_left) tendsto_const_nhds
  have hd1 : deriv (fun t : ℝ ↦ max (t - τ) 0) τ = 1 :=
    tendsto_nhds_unique (hright.congr' heq_right) tendsto_const_nhds
  linarith

/-- For `2 ≤ n`, the `(n - 2)`-nd iterated derivative of
`PaperLib.Function.truncatedPowerSpline n τ` is not differentiable at the knot `τ`. -/
theorem not_differentiableAt_iteratedDeriv_sub_two_truncatedPowerSpline {n : ℕ} (hn : 2 ≤ n)
    (τ : ℝ) :
    ¬ DifferentiableAt ℝ (iteratedDeriv (n - 2) (truncatedPowerSpline n τ)) τ := by
  rw [iteratedDeriv_sub_two_truncatedPowerSpline hn τ]
  exact not_differentiableAt_max_sub_zero τ

/-- **Sharpness of Popoviciu regularity:** for `2 ≤ n` and any open set `I : Set ℝ` containing the
knot `τ`, `PaperLib.Function.truncatedPowerSpline n τ` does **not** belong to `C^{n - 1}(I)`. -/
theorem not_contDiffOn_sub_one_truncatedPowerSpline {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    (hI_open : IsOpen I) {τ : ℝ} (hτ : τ ∈ I) :
    ¬ ContDiffOn ℝ (n - 1 : ℕ) (truncatedPowerSpline n τ) I := by
  intro hc
  have hdiff := ((contDiffOn_nat_iff_iteratedDeriv_of_isOpen hI_open).mp hc).2 (n - 2) (by omega)
  exact not_differentiableAt_iteratedDeriv_sub_two_truncatedPowerSpline hn τ
    (hdiff.differentiableAt (hI_open.mem_nhds hτ))

/-- Existential sharpness witness: for `2 ≤ n` and every nonempty open set `I : Set ℝ`, there
exists an `n`-increasing function `f` on `I` belonging to `C^{n - 2}(I) \ C^{n - 1}(I)`. -/
theorem exists_isNIncreasingOn_not_contDiffOn_sub_one {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty) :
    ∃ f : ℝ → ℝ,
      IsNIncreasingOn n I f ∧ ContDiffOn ℝ (n - 2 : ℕ) f I ∧ ¬ ContDiffOn ℝ (n - 1 : ℕ) f I := by
  obtain ⟨τ, hτ⟩ := hI_ne
  exact ⟨truncatedPowerSpline n τ, isNIncreasingOn_truncatedPowerSpline_on hn τ I,
    (contDiff_truncatedPowerSpline hn τ).contDiffOn,
    not_contDiffOn_sub_one_truncatedPowerSpline hn hI_open hτ⟩

end TruncatedPowerSplines

end PaperLib.Function
