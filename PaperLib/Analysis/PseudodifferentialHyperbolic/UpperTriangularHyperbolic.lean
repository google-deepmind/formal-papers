/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import PaperLib.Analysis.PseudodifferentialHyperbolic.FriedrichsMollifier

import PaperLib.Analysis.Pseudodifferential.DiagonalHyperbolicSystem
import PaperLib.Analysis.Pseudodifferential.UniformSobolevBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Anisotropic Sobolev Well-Posedness for Upper-Triangular Hyperbolic Pseudodifferential Systems

Formalizes the canonical system hypotheses, anisotropic Sobolev (`H^{s + k}`) and smooth (`H^∞`)
solution predicates, the Garetto–Jäh–Ruzhansky (2018) anisotropic Sobolev well-posedness theorem
for first-order upper-triangular hyperbolic pseudodifferential systems on `[0, T] × ℝⁿ`, smooth
`H^∞` gluing and uniqueness corollaries, and base-case and sharpness theorems. All results are
proved unconditionally under standard Lean axioms via Bessel-potential conjugation reducing
`IsAnisotropicUpperTriangularSys` to
`PaperLib.PseudodifferentialHyperbolic.diagonalHyperbolic_wellPosed`.

## Main declarations

* `PseudodifferentialHyperbolic.IsAnisotropicUpperTriangularSys`: admissibility predicate for an
  `m × m` first-order pseudodifferential system `D_t V = P(t, x, D_x) V + L(t, x, D_x) V + F` on
  `[0, T] × ℝⁿ` (`0 < T`, `1 ≤ n`, `2 ≤ m`), requiring upper-triangular first-order principal part
  `P`, real diagonal entries `(P_{kk}(t)(x, ξ)(1)).im = 0`, uniform time continuity of `P_{ij}` in
  `S^1` and `L_{ij}` in `S^0`, and subdiagonal Levi order `L_{ij}(t) ∈ S^{j - i}` for `j < i`.
* `PseudodifferentialHyperbolic.IsAnisotropicUpperTriangularSol`: anisotropic Sobolev solution
  predicate (`V_k ∈ C([0, T], H^{s + k}(ℝⁿ, ℂ)) ∩ C¹([0, T], H^{s + k - 1}(ℝⁿ, ℂ))`) satisfying
  `V_k(0) = V_{0,k}` and `(-i ∂_t V_i)(t) = ∑_j Op(P_{ij}(t)) V_j(t) + ∑_j Op(L_{ij}(t)) V_j(t)
  + F_i(t)` in `𝓢'(ℝⁿ, ℂ)`.
* `PseudodifferentialHyperbolic.IsSmoothUpperTriangularSol`: smooth `H^∞(ℝⁿ, ℂ)` solution predicate
  on `[0, T]` requiring `IsAnisotropicUpperTriangularSol` simultaneously at every Sobolev scale
  `s ∈ ℝ`.
* `PseudodifferentialHyperbolic.garettoJahRuzhansky_upperTriangular_wellPosed`: anisotropic Sobolev
  well-posedness theorem (Garetto, Jäh, Ruzhansky 2018, *Math. Ann.* 372(3–4), 1597–1629) giving
  existence and uniqueness of anisotropic Sobolev solutions for every `s ∈ ℝ`, proved under
  standard Lean axioms via Bessel-potential conjugation and `diagonalHyperbolic_wellPosed`.
* `PseudodifferentialHyperbolic.garettoJahRuzhansky_exists_anisotropicSol`,
  `PseudodifferentialHyperbolic.garettoJahRuzhansky_unique_anisotropicSol`,
  `PseudodifferentialHyperbolic.garettoJahRuzhansky_eq_zero_of_zero_data`,
  `PseudodifferentialHyperbolic.garettoJahRuzhansky_smooth_wellPosed`: existence, uniqueness,
  zero-data uniqueness, and `H^∞` gluing corollaries proved under standard Lean axioms.
* `PseudodifferentialHyperbolic.zeroSys_wellPosed`,
  `PseudodifferentialHyperbolic.dampedSys_wellPosed`: explicit base-case well-posedness theorems
  proved directly from the Fundamental Theorem of Calculus under standard Lean axioms.
* `PseudodifferentialHyperbolic.not_isAnisotropicUpperTriangularSys_imagDiag`,
  `PseudodifferentialHyperbolic.not_isAnisotropicUpperTriangularSys_badSubdiag`:
  hypothesis-sharpness counterexamples proved under standard Lean axioms.

## References

* Claudia Garetto, Bolys Sabitbek, *$C^\infty$ well-posedness of higher order hyperbolic
  pseudo-differential equations with multiplicities*, arXiv:2405.04927 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace PseudodifferentialHyperbolic

/-! ### System admissibility and anisotropic Sobolev / smooth solution predicates -/

section Definitions

/-- Admissibility predicate for an `m × m` upper-triangular first-order hyperbolic
pseudodifferential system `D_t V = P(t, x, D_x) V + L(t, x, D_x) V + F(t, x)` on `[0, T] × ℝⁿ`
in the sense of Garetto–Jäh–Ruzhansky (2018):
* `0 < T`, `1 ≤ n`, and `2 ≤ m`;
* `P_{ij}(t) = 0` strictly below the diagonal (`j < i`);
* every diagonal symbol `P_{kk}(t)` is real-valued on `[0, T] × ℝ²ⁿ` (hyperbolicity);
* `P_{ij} ∈ C_{\mathrm{unif}}([0, T], S^1)` and `L_{ij} ∈ C_{\mathrm{unif}}([0, T], S^0)`;
* Levi condition below the diagonal: whenever `j < i`, `L_{ij}` lifts a family in
  `C_{\mathrm{unif}}([0, T], S^{(j : ℝ) - (i : ℝ)})` via the symbol-order inclusion into `S^0`. -/
def IsAnisotropicUpperTriangularSys {n m : ℕ} (T : ℝ)
    (P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1)
    (L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0) : Prop :=
  0 < T ∧
  1 ≤ n ∧
  2 ≤ m ∧
  (∀ i j : Fin m, j.val < i.val → ∀ t ∈ Icc 0 T, P i j t = 0) ∧
  (∀ k : Fin m, ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace n,
    (((P k k t).coefficient (x, ξ)) 1).im = 0) ∧
  (∀ i j : Fin m, ContinuousOnUniform (Icc 0 T) (P i j)) ∧
  (∀ i j : Fin m, ContinuousOnUniform (Icc 0 T) (L i j)) ∧
  ∀ i j : Fin m, ∀ hji : j.val < i.val,
    ∃ ℓ : ℝ → Symbol n ℂ ℂ ((j.val : ℝ) - (i.val : ℝ)),
      ContinuousOnUniform (Icc 0 T) ℓ ∧
      ∀ t ∈ Icc 0 T,
        L i j t = Symbol.inclusion (by
          have hlt : (j.val : ℝ) < (i.val : ℝ) := Nat.cast_lt.mpr hji
          linarith) (ℓ t)

@[simp, grind =]
theorem isAnisotropicUpperTriangularSys_iff {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0} :
    IsAnisotropicUpperTriangularSys T P L ↔
      0 < T ∧
      1 ≤ n ∧
      2 ≤ m ∧
      (∀ i j : Fin m, j.val < i.val → ∀ t ∈ Icc 0 T, P i j t = 0) ∧
      (∀ k : Fin m, ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace n,
        (((P k k t).coefficient (x, ξ)) 1).im = 0) ∧
      (∀ i j : Fin m, ContinuousOnUniform (Icc 0 T) (P i j)) ∧
      (∀ i j : Fin m, ContinuousOnUniform (Icc 0 T) (L i j)) ∧
      ∀ i j : Fin m, ∀ hji : j.val < i.val,
        ∃ ℓ : ℝ → Symbol n ℂ ℂ ((j.val : ℝ) - (i.val : ℝ)),
          ContinuousOnUniform (Icc 0 T) ℓ ∧
          ∀ t ∈ Icc 0 T,
            L i j t = Symbol.inclusion (by
              have hlt : (j.val : ℝ) < (i.val : ℝ) := Nat.cast_lt.mpr hji
              linarith) (ℓ t) :=
  Iff.rfl

/-- Pointwise uniformity of `P i j t` extracted from `IsAnisotropicUpperTriangularSys`. -/
theorem IsAnisotropicUpperTriangularSys.isUniform_P {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsAnisotropicUpperTriangularSys T P L) (i j : Fin m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (P i j t).IsUniform :=
  (hSys.2.2.2.2.2.1 i j).isUniform ht

/-- Pointwise uniformity of `L i j t` extracted from `IsAnisotropicUpperTriangularSys`. -/
theorem IsAnisotropicUpperTriangularSys.isUniform_L {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsAnisotropicUpperTriangularSys T P L) (i j : Fin m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (L i j t).IsUniform :=
  (hSys.2.2.2.2.2.2.1 i j).isUniform ht

/-- Anisotropic Sobolev solution predicate at base regularity `s ∈ ℝ` for the first-order Cauchy
problem `D_t V = P(t, x, D_x) V + L(t, x, D_x) V + F(t, x)`, `V(0) = V₀` on `[0, T]`:
* for every `k : Fin m`, `V k ∈ C([0, T], H^{s + k}(ℝⁿ, ℂ))` with initial value `V k 0 = V₀ k`;
* there exists a continuous time-derivative family `dtV k ∈ C([0, T], H^{s + k - 1}(ℝⁿ, ℂ))` of
  `t ↦ inclusion (V k t)` within `[0, T]`, and for every `t ∈ [0, T]` and `i : Fin m` the equality
  `(-I) • dtV_i(t) = ∑_j Op(P_{ij}(t)) V_j(t) + ∑_j Op(L_{ij}(t)) V_j(t) + F_i(t)` holds in
  `𝓢'(ℝⁿ, ℂ)` (where `D_t = -i ∂_t`). -/
def IsAnisotropicUpperTriangularSol {n m : ℕ} (T s : ℝ)
    (P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1)
    (L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0)
    (V₀ : ∀ k : Fin m, H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (F : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (V : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)) : Prop :=
  (∀ k : Fin m, ContinuousOn (V k) (Icc 0 T)) ∧
  (∀ k : Fin m, V k 0 = V₀ k) ∧
  ∃ dtV : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ),
    (∀ k : Fin m, ContinuousOn (dtV k) (Icc 0 T)) ∧
    (∀ k : Fin m, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (fun τ ↦ BesselPotentialSpace.inclusion
          (by linarith : s + (k.val : ℝ) - 1 ≤ s + (k.val : ℝ)) (V k τ))
        (dtV k t) (Icc 0 T) t) ∧
    ∀ t ∈ Icc 0 T, ∀ hP : ∀ i j, (P i j t).IsUniform, ∀ hL : ∀ i j, (L i j t).IsUniform,
      ∀ i : Fin m,
        ((-I : ℂ) • (dtV i t).toDistr) =
          (∑ j : Fin m, (sobolevMap (s + (j.val : ℝ)) (P i j t) (hP i j) (V j t)).toDistr) +
          (∑ j : Fin m, (sobolevMap (s + (j.val : ℝ)) (L i j t) (hL i j) (V j t)).toDistr) +
          (F i t).toDistr

@[simp, grind =]
theorem isAnisotropicUpperTriangularSol_iff {n m : ℕ} {T s : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    {V₀ : ∀ k : Fin m, H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    {F : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    {V : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)} :
    IsAnisotropicUpperTriangularSol T s P L V₀ F V ↔
      (∀ k : Fin m, ContinuousOn (V k) (Icc 0 T)) ∧
      (∀ k : Fin m, V k 0 = V₀ k) ∧
      ∃ dtV : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ),
        (∀ k : Fin m, ContinuousOn (dtV k) (Icc 0 T)) ∧
        (∀ k : Fin m, ∀ t ∈ Icc 0 T,
          HasDerivWithinAt
            (fun τ ↦ BesselPotentialSpace.inclusion
              (by linarith : s + (k.val : ℝ) - 1 ≤ s + (k.val : ℝ)) (V k τ))
            (dtV k t) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, ∀ hP : ∀ i j, (P i j t).IsUniform, ∀ hL : ∀ i j, (L i j t).IsUniform,
          ∀ i : Fin m,
            ((-I : ℂ) • (dtV i t).toDistr) =
              (∑ j : Fin m, (sobolevMap (s + (j.val : ℝ)) (P i j t) (hP i j) (V j t)).toDistr) +
              (∑ j : Fin m, (sobolevMap (s + (j.val : ℝ)) (L i j t) (hL i j) (V j t)).toDistr) +
              (F i t).toDistr :=
  Iff.rfl

/-- Smooth Sobolev (`H^∞(ℝⁿ, ℂ) = ⋂_{s ∈ ℝ} H^s(ℝⁿ, ℂ)`) solution predicate on `[0, T]` for an
upper-triangular hyperbolic system: `V k t ∈ H^∞(ℝⁿ, ℂ)` for all `k` and `t ∈ [0, T]`, and at every
base Sobolev regularity `s ∈ ℝ` the lifted family solves the anisotropic Sobolev Cauchy problem. -/
def IsSmoothUpperTriangularSol {n m : ℕ} (T : ℝ)
    (P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1)
    (L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0)
    (V₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ))
    (hV₀ : ∀ k, MemSmoothSobolev (V₀ k))
    (F : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ))
    (hF : ∀ k t, MemSmoothSobolev (F k t))
    (V : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)) : Prop :=
  ∃ hV : ∀ k t, MemSmoothSobolev (V k t),
    ∀ s : ℝ,
      IsAnisotropicUpperTriangularSol T s P L
        (fun k ↦ (hV₀ k).toBessel (s + (k.val : ℝ)))
        (fun k t ↦ (hF k t).toBessel (s + (k.val : ℝ)))
        (fun k t ↦ (hV k t).toBessel (s + (k.val : ℝ)))

@[simp, grind =]
theorem isSmoothUpperTriangularSol_iff {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    {V₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ)}
    {hV₀ : ∀ k, MemSmoothSobolev (V₀ k)}
    {F : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)}
    {hF : ∀ k t, MemSmoothSobolev (F k t)}
    {V : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)} :
    IsSmoothUpperTriangularSol T P L V₀ hV₀ F hF V ↔
      ∃ hV : ∀ k t, MemSmoothSobolev (V k t),
        ∀ s : ℝ,
          IsAnisotropicUpperTriangularSol T s P L
            (fun k ↦ (hV₀ k).toBessel (s + (k.val : ℝ)))
            (fun k t ↦ (hF k t).toBessel (s + (k.val : ℝ)))
            (fun k t ↦ (hV k t).toBessel (s + (k.val : ℝ))) :=
  Iff.rfl

end Definitions

/-! ### Unmarked base cases and sharpness counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Private mean-value constancy helper on `[0, T]` (`0 < T`): any function `g : ℝ → X` into a real
normed space with `HasDerivWithinAt g 0 (Icc 0 T) t` for all `t ∈ [0, T]` and `g 0 = 0` vanishes
on `[0, T]`. -/
private theorem eq_zero_on_Icc_of_hasDerivWithinAt_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} {g : ℝ → X} (hg0 : g 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt g 0 (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, g t = 0 := by
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ ↦ by simp) (convex_Icc 0 T) h0_mem ht
  rw [hg0, sub_zero, zero_mul, norm_le_zero_iff] at hle
  exact hle

/-- **Base case 1 (Pure integration system `P = 0`, `L = 0`)**: the zero coefficient matrices form
an admissible upper-triangular hyperbolic system whenever `0 < T`, `1 ≤ n`, and `2 ≤ m`. -/
theorem isAnisotropicUpperTriangularSys_zero {n m : ℕ} {T : ℝ}
    (hT : 0 < T) (hn : 1 ≤ n) (hm : 2 ≤ m) :
    IsAnisotropicUpperTriangularSys T
      (fun (_ _ : Fin m) (_ : ℝ) ↦ (0 : Symbol n ℂ ℂ 1))
      (fun (_ _ : Fin m) (_ : ℝ) ↦ (0 : Symbol n ℂ ℂ 0)) := by
  refine ⟨hT, hn, hm, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ by simp,
    fun _ _ ↦ continuousOnUniform_zero _, fun _ _ ↦ continuousOnUniform_zero _,
    fun i j hji ↦ ⟨fun _ ↦ 0, continuousOnUniform_zero _, fun _ _ ↦ by simp⟩⟩

/-- **Under standard Lean axioms well-posedness of the zero-operator system `D_t V = F(t)`**: for `P
  = 0` and
`L = 0`, the explicit Duhamel formula `V_k(t) = V_{0,k} + i ∫_0^t F_k(τ) dτ` is the unique
anisotropic Sobolev solution on `[0, T]` for every `s ∈ ℝ`. -/
theorem zeroSys_wellPosed {n m : ℕ} {T : ℝ} (s : ℝ)
    (V₀ : ∀ k : Fin m, H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (F : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (hF : ∀ k : Fin m, ContinuousOn (F k) (Icc 0 T)) :
    (∃ V : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ),
      IsAnisotropicUpperTriangularSol T s
        (fun _ _ _ ↦ (0 : Symbol n ℂ ℂ 1))
        (fun _ _ _ ↦ (0 : Symbol n ℂ ℂ 0)) V₀ F V) ∧
    (∀ V₁ V₂ : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ),
      IsAnisotropicUpperTriangularSol T s
        (fun _ _ _ ↦ (0 : Symbol n ℂ ℂ 1))
        (fun _ _ _ ↦ (0 : Symbol n ℂ ℂ 0)) V₀ F V₁ →
      IsAnisotropicUpperTriangularSol T s
        (fun _ _ _ ↦ (0 : Symbol n ℂ ℂ 1))
        (fun _ _ _ ↦ (0 : Symbol n ℂ ℂ 0)) V₀ F V₂ →
      ∀ k : Fin m, ∀ t ∈ Icc 0 T, V₁ k t = V₂ k t) := by
  let Vsol : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ) :=
    fun k t ↦ V₀ k + I • ∫ τ in (0 : ℝ)..t, F k τ
  have hderiv_k : ∀ k : Fin m, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (Vsol k) (I • F k t) (Icc 0 T) t := fun k t ht ↦ by
    have hint := TauCeti.hasDerivWithinAt_integral_Icc (hF k) ht
    have hsum := (hasDerivWithinAt_const t (Icc 0 T) (V₀ k)).add (hint.const_smul I)
    rw [zero_add] at hsum
    exact hsum
  refine ⟨⟨Vsol, ?_⟩, ?_⟩
  · refine ⟨fun k t ht ↦ (hderiv_k k t ht).continuousWithinAt,
      fun k ↦ by simp [Vsol],
      fun k t ↦ BesselPotentialSpace.inclusion (by linarith) (I • F k t),
      fun k ↦ BesselPotentialSpace.inclusion (by linarith) |>.continuous.comp_continuousOn
        ((continuousOn_const (c := I)).smul (hF k)),
      fun k t ht ↦ ?_, fun t ht hP hL i ↦ ?_⟩
    · exact ((BesselPotentialSpace.inclusion
        (by linarith : s + (k.val : ℝ) - 1 ≤ s + (k.val : ℝ))).restrictScalars ℝ).hasFDerivAt
          |>.comp_hasDerivWithinAt t (hderiv_k k t ht)
    · have h0P : ∀ j, sobolevMap (s + (j.val : ℝ)) (0 : Symbol n ℂ ℂ 1) (hP i j) (Vsol j t) = 0 :=
        fun j ↦ by rw [sobolevMap_congr_proof _ _ _ Symbol.isUniform_zero, sobolevMap_zero]; rfl
      have h0L : ∀ j, sobolevMap (s + (j.val : ℝ)) (0 : Symbol n ℂ ℂ 0) (hL i j) (Vsol j t) = 0 :=
        fun j ↦ by rw [sobolevMap_congr_proof _ _ _ Symbol.isUniform_zero, sobolevMap_zero]; rfl
      simp only [h0P, h0L, BesselPotentialSpace.toDistr_zero, Finset.sum_const_zero, add_zero,
        zero_add, map_smul, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_smul, smul_smul]
      have hI : (-I : ℂ) * I = 1 := by simp
      rw [hI, one_smul]
  · intro V₁ V₂ h₁ h₂ k t ht
    rcases h₁ with ⟨_, h₁0, dtV₁, _, hd₁, heq₁⟩
    rcases h₂ with ⟨_, h₂0, dtV₂, _, hd₂, heq₂⟩
    let inc : H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ) :=
      BesselPotentialSpace.inclusion (by linarith : s + (k.val : ℝ) - 1 ≤ s + (k.val : ℝ))
    have hdt_eq : ∀ τ ∈ Icc 0 T, dtV₁ k τ = dtV₂ k τ := fun τ hτ ↦ by
      have e₁ := heq₁ τ hτ (fun _ _ ↦ Symbol.isUniform_zero) (fun _ _ ↦ Symbol.isUniform_zero) k
      have e₂ := heq₂ τ hτ (fun _ _ ↦ Symbol.isUniform_zero) (fun _ _ ↦ Symbol.isUniform_zero) k
      simp only [sobolevMap_zero, zero_apply,
        BesselPotentialSpace.toDistr_zero, Finset.sum_const_zero, add_zero, zero_add] at e₁ e₂
      apply BesselPotentialSpace.ext
      have hsub : (-I : ℂ) • ((dtV₁ k τ).toDistr - (dtV₂ k τ).toDistr) = 0 := by
        rw [smul_sub, e₁, e₂, sub_self]
      have hne : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hne)
    have hdiff_deriv : ∀ τ ∈ Icc 0 T,
        HasDerivWithinAt
          ((fun r ↦ inc (V₁ k r)) - fun r ↦ inc (V₂ k r))
          (0 : H^{s + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ)) (Icc 0 T) τ := fun τ hτ ↦ by
      have hsub := (hd₁ k τ hτ).sub (hd₂ k τ hτ)
      rwa [hdt_eq τ hτ, sub_self] at hsub
    have hzero := eq_zero_on_Icc_of_hasDerivWithinAt_zero
      (by simp [h₁0 k, h₂0 k]) hdiff_deriv t ht
    have hinc_eq : inc (V₁ k t) = inc (V₂ k t) := sub_eq_zero.mp hzero
    apply BesselPotentialSpace.ext
    simpa only [inc, BesselPotentialSpace.toDistr_inclusion] using
      congrArg BesselPotentialSpace.toDistr hinc_eq

/-- **Base case 2 (Diagonal zero-order oscillatory system `P = 0`, `L = -I_m`)**: the diagonal
system `D_t V_k = -V_k` (i.e., `∂_t V_k = -i V_k`) is admissible on `[0, T]` (`0 < T`, `1 ≤ n`,
`2 ≤ m`) because off-diagonal entries vanish identically. -/
theorem isAnisotropicUpperTriangularSys_damped {n m : ℕ} {T : ℝ}
    (hT : 0 < T) (hn : 1 ≤ n) (hm : 2 ≤ m) :
    IsAnisotropicUpperTriangularSys T
      (fun (_ _ : Fin m) (_ : ℝ) ↦ (0 : Symbol n ℂ ℂ 1))
      (fun (i j : Fin m) (_ : ℝ) ↦
        if i = j then Symbol.const (-ContinuousLinearMap.id ℂ ℂ) else 0) := by
  refine ⟨hT, hn, hm, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ by simp,
    fun _ _ ↦ continuousOnUniform_zero _, fun i j ↦ ?_, fun i j hji ↦ ?_⟩
  · by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact continuousOnUniform_const _ (Symbol.isUniform_const _)
    · simp only [hij, ↓reduceIte]
      exact continuousOnUniform_zero _
  · have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hji
    refine ⟨fun _ ↦ 0, continuousOnUniform_zero _, fun _ _ ↦ ?_⟩
    simp [hij]

/-- **Under standard Lean axioms exponential oscillatory solution of `D_t V = -V` (`∂_t V = -i
  V`)**:
for any initial data `V₀`, `V_k(t) = e^{-i t} V_{0,k}` solves the homogeneous diagonal system on
`[0, T]` under standard Lean axioms. -/
theorem dampedSys_wellPosed {n m : ℕ} {T : ℝ} (s : ℝ)
    (V₀ : ∀ k : Fin m, H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)) :
    IsAnisotropicUpperTriangularSol T s
      (fun (_ _ : Fin m) (_ : ℝ) ↦ (0 : Symbol n ℂ ℂ 1))
      (fun (i j : Fin m) (_ : ℝ) ↦
        if i = j then Symbol.const (-ContinuousLinearMap.id ℂ ℂ) else 0)
      V₀ (fun _ _ ↦ 0) (fun k t ↦ cexp (-(I : ℂ) * t) • V₀ k) := by
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ cexp (-(I : ℂ) * τ))
      ((-(I : ℂ)) * cexp (-(I : ℂ) * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -(I : ℂ) * (τ : ℂ)) (-(I : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(I : ℂ))
    simpa [mul_comm] using hlin.cexp
  let inc : ∀ k : Fin m,
      H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    fun k ↦ BesselPotentialSpace.inclusion (by linarith)
  have hexp_cont : Continuous (fun τ : ℝ ↦ cexp (-(I : ℂ) * τ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine ⟨fun k ↦ (hexp_cont.smul continuous_const).continuousOn,
    fun k ↦ by simp,
    fun k t ↦ ((-(I : ℂ)) * cexp (-(I : ℂ) * t)) • inc k (V₀ k),
    fun k ↦ ((continuous_const.mul hexp_cont).smul continuous_const).continuousOn,
    fun k t _ ↦ ?_, fun t _ hP hL i ↦ ?_⟩
  · simpa only [map_smul] using
      ((hexp_deriv t).hasDerivWithinAt).smul_const (inc k (V₀ k))
  · have h0P : ∀ j, (sobolevMap (s + (j.val : ℝ)) (0 : Symbol n ℂ ℂ 1) (hP i j)
        (cexp (-(I : ℂ) * t) • V₀ j)).toDistr = 0 := fun j ↦ by
      rw [sobolevMap_congr_proof _ _ _ Symbol.isUniform_zero, sobolevMap_zero]
      simp
    have hL_off : ∀ j : Fin m, j ≠ i →
        (sobolevMap (s + (j.val : ℝ))
          (if i = j then Symbol.const (-ContinuousLinearMap.id ℂ ℂ) else 0)
          (hL i j) (cexp (-(I : ℂ) * t) • V₀ j)).toDistr = 0 := fun j hj ↦ by
      have hij : i ≠ j := hj.symm
      simp only [hij, ↓reduceIte]
      rw [sobolevMap_congr_proof _ _ _ Symbol.isUniform_zero, sobolevMap_zero]
      simp
    have hL_diag : (sobolevMap (s + (i.val : ℝ))
        (if i = i then Symbol.const (-ContinuousLinearMap.id ℂ ℂ) else 0)
        (hL i i) (cexp (-(I : ℂ) * t) • V₀ i)).toDistr =
        -(cexp (-(I : ℂ) * t) • (V₀ i).toDistr) := by
      simp only [↓reduceIte]
      rw [sobolevMap_congr_proof _ _ _ (Symbol.isUniform_const _), sobolevMap_const,
        ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
      have hclm : BesselPotentialSpace.postcomp (CoordinateSpace n) (s + (i.val : ℝ)) 2
          (-ContinuousLinearMap.id ℂ ℂ) = -ContinuousLinearMap.id ℂ _ := by
        refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
        rw [← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
        have hφ : φ.postcompCLM (-ContinuousLinearMap.id ℂ ℂ) = -φ := by
          ext x
          simp
        rw [hφ, map_neg, neg_apply, ContinuousLinearMap.id_apply]
      rw [hclm, neg_apply, ContinuousLinearMap.id_apply,
        BesselPotentialSpace.toDistr_neg, BesselPotentialSpace.toDistr_smul]
    have hsum_P : (∑ j : Fin m,
        (sobolevMap (s + (j.val : ℝ)) (0 : Symbol n ℂ ℂ 1) (hP i j)
          (cexp (-(I : ℂ) * t) • V₀ j)).toDistr) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ h0P j
    have hsum_L : (∑ j : Fin m,
        (sobolevMap (s + (j.val : ℝ))
          (if i = j then Symbol.const (-ContinuousLinearMap.id ℂ ℂ) else 0)
          (hL i j) (cexp (-(I : ℂ) * t) • V₀ j)).toDistr) =
        -(cexp (-(I : ℂ) * t) • (V₀ i).toDistr) := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ hL_off j hj)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact hL_diag
    rw [hsum_P, hsum_L, zero_add, BesselPotentialSpace.toDistr_zero, add_zero,
      BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_inclusion, smul_smul]
    have hI2 : (-I : ℂ) * (-(I : ℂ) * cexp (-(I : ℂ) * t)) = -cexp (-(I : ℂ) * t) := by
      rw [← mul_assoc]
      simp
    rw [hI2, neg_smul]

/-- **Sharpness counterexample 1 (Dropping real diagonal hyperbolicity)**: the upper-triangular
first-order operator with purely imaginary elliptic diagonal entry `P_{00}(t, ξ) = -i ⟨ξ⟩`
(corresponding to the backward-heat/Cauchy–Riemann equation `D_t u = -i ⟨D_x⟩ u`, i.e.,
`∂_t u = ⟨D_x⟩ u`, which exhibits Hadamard high-frequency blowup `e^{t ⟨ξ⟩}`) violates the real
diagonal hypothesis of `IsAnisotropicUpperTriangularSys` for all `0 < T` and `2 ≤ m`. -/
theorem not_isAnisotropicUpperTriangularSys_imagDiag {n m : ℕ} {T : ℝ}
    (hT : 0 < T) (hm : 2 ≤ m) :
    ¬ IsAnisotropicUpperTriangularSys T
      (fun (i j : Fin m) (_ : ℝ) ↦
        if i.val = 0 ∧ j.val = 0 then (-I : ℂ) • japaneseBracket n ℂ 1 else 0)
      (fun (_ _ : Fin m) (_ : ℝ) ↦ (0 : Symbol n ℂ ℂ 0)) := by
  intro hSys
  let z₀ : Fin m := ⟨0, by omega⟩
  have him := hSys.2.2.2.2.1 z₀ 0 ⟨le_rfl, hT.le⟩ 0 0
  have heval : (((if z₀.val = 0 ∧ z₀.val = 0 then (-I : ℂ) • japaneseBracket n ℂ 1
      else 0).coefficient (0, 0)) 1).im = -1 := by
    simp [z₀, coefficient_japaneseBracket]
  rw [heval] at him
  norm_num at him

/-- **Sharpness counterexample 2 (Dropping the subdiagonal Levi condition `L_{ij} ∈ S^{j - i}`)**:
for `m = 2`, the upper-triangular principal part `P = [[0, ⟨ξ⟩], [0, 0]]` paired with the constant
subdiagonal entry `L_{10} = -1 ∈ S^0 \ S^{-1}` (representing the non-Levi-admissible double-root
equation `D_t^2 u + ⟨D_x⟩ u = 0`) violates `IsAnisotropicUpperTriangularSys` for every `0 < T` and
`1 ≤ n` (`n ≥ 1` gives unbounded frequencies `‖ξ‖ → ∞`, contradicting `1 ≤ C ⟨ξ⟩⁻¹`). -/
theorem not_isAnisotropicUpperTriangularSys_badSubdiag {n : ℕ} {T : ℝ}
    (hT : 0 < T) (hn : 1 ≤ n) :
    ¬ IsAnisotropicUpperTriangularSys (n := n) (m := 2) T
      (fun i j _ ↦ if i = 0 ∧ j = 1 then japaneseBracket n ℂ 1 else 0)
      (fun i j _ ↦ if i = 1 ∧ j = 0 then Symbol.const (-ContinuousLinearMap.id ℂ ℂ) else 0) := by
  intro hSys
  have h10 : (0 : Fin 2).val < (1 : Fin 2).val := by decide
  obtain ⟨ℓ, hℓ_cont, hℓ_eq⟩ := hSys.2.2.2.2.2.2.2 1 0 h10
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hℓU : (ℓ 0).IsUniform := hℓ_cont.isUniform h0T
  have heq0 := hℓ_eq 0 h0T
  simp only [Fin.isValue, and_self, ↓reduceIte] at heq0
  let e₀ : CoordinateSpace n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let C : ℝ := uniformSeminorm [] [] (ℓ 0)
  have hC0 : 0 ≤ C := uniformSeminorm_nonneg [] [] hℓU
  let R : ℝ := C + 1
  have hR_pos : 0 < R := by linarith
  let ξ : CoordinateSpace n := R • e₀
  have hξ_norm : ‖ξ‖ = R := by simp [ξ, norm_smul, he₀_norm, abs_of_pos hR_pos]
  have hbd := le_uniformSeminorm [] [] hℓU 0 ξ
  rw [mixedDeriv_nil_nil] at hbd
  have hcoeff : (ℓ 0).coefficient (0, ξ) = -ContinuousLinearMap.id ℂ ℂ := by
    have hc := congrArg (fun S : Symbol n ℂ ℂ 0 ↦ S.coefficient (0, ξ)) heq0
    simpa only [Symbol.coefficient_const, Symbol.coefficient_inclusion] using hc.symm
  have hnorm_id : ‖(-ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ)‖ = 1 := by
    rw [norm_neg, ContinuousLinearMap.norm_id]
  rw [hcoeff, hnorm_id] at hbd
  have hexp : (((0 : Fin 2).val : ℝ) - ((1 : Fin 2).val : ℝ) - ([] : List (Fin n)).length) / 2 =
      -(1 / 2 : ℝ) := by norm_num
  change 1 ≤ C * (1 + ‖ξ‖ ^ 2) ^
    ((((0 : Fin 2).val : ℝ) - ((1 : Fin 2).val : ℝ) - ([] : List (Fin n)).length) / 2) at hbd
  rw [hexp, hξ_norm] at hbd
  have hw_pos : 0 < (1 + R ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hw_inv : (1 + R ^ 2) ^ (-(1 / 2 : ℝ)) = ((1 + R ^ 2) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg (by positivity) (1 / 2)
  rw [hw_inv] at hbd
  have hmul : (1 + R ^ 2) ^ (1 / 2 : ℝ) ≤ C := by
    have := mul_le_mul_of_nonneg_right hbd hw_pos.le
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one] at this
  have hR_lt : R < (1 + R ^ 2) ^ (1 / 2 : ℝ) := by
    have hsq : R ^ 2 < 1 + R ^ 2 := by linarith
    have h1 := Real.rpow_lt_rpow (sq_nonneg R) hsq (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : (R ^ 2) ^ (1 / 2 : ℝ) = R := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hR_pos.le]
    rwa [h2] at h1
  linarith

end BaseCasesAndSharpness

/-! ### Garetto–Jäh–Ruzhansky (2018) Anisotropic Sobolev Well-Posedness Theorem -/

section GarettoJahRuzhanskyWellPosedness

open PaperLib.PseudodifferentialHyperbolic

private lemma continuousOnUniform_extendZero {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {ord : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] {a : ℝ → Symbol n V W ord} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ if t ∈ S then a t else 0) := by
  rw [continuousOnUniform_iff] at ha ⊢
  refine ⟨fun t ht ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact ha.1 t ht,
    fun α β t₀ ht₀ ↦ (ha.2 α β t₀ ht₀).congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd ht₀ h]

private lemma isUniform_extendZero {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {ord : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] {a : ℝ → Symbol n V W ord} (ha : ContinuousOnUniform S a) :
    ∀ t : ℝ, (if t ∈ S then a t else (0 : Symbol n V W ord)).IsUniform := fun t ↦ by
  by_cases ht : t ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact ha.isUniform ht
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]; exact Symbol.isUniform_zero

private lemma sobolevMap_congr_symbol {n : ℕ} {s ord : ℝ} {a₁ a₂ : Symbol n ℂ ℂ ord}
    (h : a₁ = a₂) (h₁ : a₁.IsUniform) (h₂ : a₂.IsUniform) :
    sobolevMap s a₁ h₁ = sobolevMap s a₂ h₂ := by
  subst h; exact sobolevMap_congr_proof s a₁ h₁ h₂

private lemma besselPotential_cancel {n : ℕ} (r : ℝ) (d : 𝓢'(CoordinateSpace n, ℂ)) :
    TemperedDistribution.besselPotential (CoordinateSpace n) ℂ (-r)
      (TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r d) = d := by
  have h := congrArg (fun L ↦ L d)
    (TemperedDistribution.besselPotential_compL_besselPotential
      (E := CoordinateSpace n) (F := ℂ) r (-r))
  simpa only [ContinuousLinearMap.comp_apply, add_neg_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using h

private lemma besselPotential_cancel' {n : ℕ} (r : ℝ) (d : 𝓢'(CoordinateSpace n, ℂ)) :
    TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r
      (TemperedDistribution.besselPotential (CoordinateSpace n) ℂ (-r) d) = d := by
  simpa only [neg_neg] using besselPotential_cancel (-r) d

private lemma besselPotential_injective {n : ℕ} (r : ℝ) {d₁ d₂ : 𝓢'(CoordinateSpace n, ℂ)}
    (h : TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r d₁ =
      TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r d₂) : d₁ = d₂ := by
  rw [← besselPotential_cancel r d₁, ← besselPotential_cancel r d₂, h]

private noncomputable def fwdCLM {n : ℕ} (r : ℝ) :
    H^{r}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
  BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ r - r) ∘L TauCeti.besselShiftCLM r r

private noncomputable def bwdCLM {n : ℕ} (r : ℝ) :
    H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{r}(CoordinateSpace n, ℂ) :=
  BesselPotentialSpace.inclusion (by linarith : r ≤ (0 : ℝ) - (-r)) ∘L
    TauCeti.besselShiftCLM 0 (-r)

private noncomputable def fwdDtCLM {n : ℕ} (r : ℝ) :
    H^{r - 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{-1}(CoordinateSpace n, ℂ) :=
  BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ (r - 1) - r) ∘L
    TauCeti.besselShiftCLM (r - 1) r

private noncomputable def bwdDtCLM {n : ℕ} (r : ℝ) :
    H^{-1}(CoordinateSpace n, ℂ) →L[ℂ] H^{r - 1}(CoordinateSpace n, ℂ) :=
  BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ (-1 : ℝ) - (-r)) ∘L
    TauCeti.besselShiftCLM (-1) (-r)

private lemma toDistr_fwdCLM {n : ℕ} (r : ℝ) (v : H^{r}(CoordinateSpace n, ℂ)) :
    (fwdCLM r v).toDistr =
      TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r v.toDistr := by
  simp only [fwdCLM, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    TauCeti.toDistr_besselShiftCLM]

private lemma toDistr_bwdCLM {n : ℕ} (r : ℝ) (u : H^{0}(CoordinateSpace n, ℂ)) :
    (bwdCLM r u).toDistr =
      TemperedDistribution.besselPotential (CoordinateSpace n) ℂ (-r) u.toDistr := by
  simp only [bwdCLM, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    TauCeti.toDistr_besselShiftCLM]

private lemma toDistr_fwdDtCLM {n : ℕ} (r : ℝ) (w : H^{r - 1}(CoordinateSpace n, ℂ)) :
    (fwdDtCLM r w).toDistr =
      TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r w.toDistr := by
  simp only [fwdDtCLM, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    TauCeti.toDistr_besselShiftCLM]

private lemma toDistr_bwdDtCLM {n : ℕ} (r : ℝ) (w : H^{-1}(CoordinateSpace n, ℂ)) :
    (bwdDtCLM r w).toDistr =
      TemperedDistribution.besselPotential (CoordinateSpace n) ℂ (-r) w.toDistr := by
  simp only [bwdDtCLM, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    TauCeti.toDistr_besselShiftCLM]

private lemma bwdCLM_fwdCLM {n : ℕ} (r : ℝ) (v : H^{r}(CoordinateSpace n, ℂ)) :
    bwdCLM r (fwdCLM r v) = v := by
  apply BesselPotentialSpace.ext
  rw [toDistr_bwdCLM, toDistr_fwdCLM, besselPotential_cancel]

private lemma inclusion_fwdCLM {n : ℕ} (r : ℝ) (v : H^{r}(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (fwdCLM r v) =
      fwdDtCLM r (BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r) v) := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_inclusion, toDistr_fwdCLM, toDistr_fwdDtCLM,
    BesselPotentialSpace.toDistr_inclusion]

private lemma inclusion_bwdCLM {n : ℕ} (r : ℝ) (u : H^{0}(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r) (bwdCLM r u) =
      bwdDtCLM r (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) u) := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_inclusion, toDistr_bwdCLM, toDistr_bwdDtCLM,
    BesselPotentialSpace.toDistr_inclusion]

private lemma toDistr_sobolevMap_copy_bessel {n : ℕ} {s₁ s₂ ord : ℝ} (hs : s₁ = s₂)
    (a : Symbol n ℂ ℂ ord) (ha : a.IsUniform) (u : H^{s₁}(CoordinateSpace n, ℂ)) :
    (sobolevMap s₂ a ha (u.copy s₂ hs)).toDistr = (sobolevMap s₁ a ha u).toDistr := by
  subst hs
  have hcopy : u.copy s₁ rfl = u :=
    BesselPotentialSpace.ext (BesselPotentialSpace.toDistr_copy u rfl)
  rw [hcopy]

private lemma besselPotential_sobolevMap_bwdCLM {n : ℕ} (r₁ r₂ : ℝ) {ord : ℝ}
    (a : Symbol n ℂ ℂ ord) (ha : a.IsUniform) (u : H^{0}(CoordinateSpace n, ℂ)) :
    TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r₁
        (sobolevMap r₂ a ha (bwdCLM r₂ u)).toDistr =
      (sobolevMap 0 (besselConjSymbol r₁ r₂ a ha)
        (isUniform_besselConjSymbol r₁ r₂ ha) u).toDistr := by
  let u' : H^{r₂ - r₂}(CoordinateSpace n, ℂ) := u.copy (r₂ - r₂) (by ring)
  have hbwd : bwdCLM r₂ u = (TauCeti.besselShiftCLM (r₂ - r₂) (-r₂) u').copy r₂ (by ring) := by
    apply BesselPotentialSpace.ext
    rw [toDistr_bwdCLM, BesselPotentialSpace.toDistr_copy _ (by ring),
      TauCeti.toDistr_besselShiftCLM, BesselPotentialSpace.toDistr_copy u (by ring)]
  rw [← TauCeti.toDistr_besselShiftCLM (r₂ - ord) r₁, hbwd,
    toDistr_besselShiftCLM_sobolevMap r₂ r₁ r₂ a ha u',
    toDistr_sobolevMap_copy_bessel (by ring : (0 : ℝ) = r₂ - r₂)]

private lemma besselPotential_sobolevMap_bwdCLM_same {n : ℕ} (r : ℝ) {ord : ℝ}
    (a : Symbol n ℂ ℂ ord) (ha : a.IsUniform) (u : H^{0}(CoordinateSpace n, ℂ)) :
    TemperedDistribution.besselPotential (CoordinateSpace n) ℂ r
        (sobolevMap r a ha (bwdCLM r u)).toDistr =
      (sobolevMap 0 a ha u).toDistr +
        (sobolevMap 0 (besselConjRemainder r a ha)
          (isUniform_besselConjRemainder r ha) u).toDistr := by
  let u' : H^{r - r}(CoordinateSpace n, ℂ) := u.copy (r - r) (by ring)
  have hbwd : bwdCLM r u = (TauCeti.besselShiftCLM (r - r) (-r) u').copy r (by ring) := by
    apply BesselPotentialSpace.ext
    rw [toDistr_bwdCLM, BesselPotentialSpace.toDistr_copy _ (by ring),
      TauCeti.toDistr_besselShiftCLM, BesselPotentialSpace.toDistr_copy u (by ring)]
  rw [← TauCeti.toDistr_besselShiftCLM (r - ord) r, hbwd,
    toDistr_besselShiftCLM_sobolevMap_same_order r r a ha u',
    toDistr_sobolevMap_copy_bessel (by ring : (0 : ℝ) = r - r),
    toDistr_sobolevMap_copy_bessel (by ring : (0 : ℝ) = r - r)]

/-- **Garetto–Jäh–Ruzhansky anisotropic Sobolev well-posedness theorem** (Garetto, Jäh, Ruzhansky
2018, *Math. Ann.* 372(3–4), 1597–1629): for every admissible `m × m` upper-triangular first-order
hyperbolic pseudodifferential system `D_t V = P(t, x, D_x) V + L(t, x, D_x) V + F(t, x)` on
`[0, T] × ℝⁿ` (`0 < T`, `1 ≤ n`, `2 ≤ m`, real diagonal `P_{kk}`, uniform time continuity, and
subdiagonal Levi order `L_{ij} ∈ C([0, T], S^{j - i})` for `j < i`), every real Sobolev base index
`s ∈ ℝ`, every initial datum `V₀` with `V_{0,k} ∈ H^{s + k}(ℝⁿ, ℂ)`, and every right-hand side `F`
with `F_k ∈ C([0, T], H^{s + k}(ℝⁿ, ℂ))`, there exists a unique anisotropic Sobolev solution
`V` on `[0, T]`. -/
theorem garettoJahRuzhansky_upperTriangular_wellPosed {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsAnisotropicUpperTriangularSys T P L) (s : ℝ)
    (V₀ : ∀ k : Fin m, H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (F : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (hF : ∀ k : Fin m, ContinuousOn (F k) (Icc 0 T)) :
    (∃ V : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ),
      IsAnisotropicUpperTriangularSol T s P L V₀ F V) ∧
    (∀ V₁ V₂ : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ),
      IsAnisotropicUpperTriangularSol T s P L V₀ F V₁ →
      IsAnisotropicUpperTriangularSol T s P L V₀ F V₂ →
      ∀ k : Fin m, ∀ t ∈ Icc 0 T, V₁ k t = V₂ k t) := by
  classical
  rcases hSys with ⟨hT, _hn, _hm, hP_upper, hP_real, hP_cont, hL_cont, hL_sub⟩
  let P' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1 :=
    fun i j t ↦ if t ∈ Icc 0 T then P i j t else 0
  let L' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0 :=
    fun i j t ↦ if t ∈ Icc 0 T then L i j t else 0
  have hP'_eq : ∀ i j, ∀ t ∈ Icc 0 T, P' i j t = P i j t := fun i j t ht ↦ by
    dsimp only [P']; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hL'_eq : ∀ i j, ∀ t ∈ Icc 0 T, L' i j t = L i j t := fun i j t ht ↦ by
    dsimp only [L']; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hP'_cont : ∀ i j, ContinuousOnUniform (Icc 0 T) (P' i j) :=
    fun i j ↦ continuousOnUniform_extendZero (hP_cont i j)
  have hP'U : ∀ i j t, (P' i j t).IsUniform :=
    fun i j ↦ isUniform_extendZero (hP_cont i j)
  have hL'_cont : ∀ i j, ContinuousOnUniform (Icc 0 T) (L' i j) :=
    fun i j ↦ continuousOnUniform_extendZero (hL_cont i j)
  have hL'U : ∀ i j t, (L' i j t).IsUniform :=
    fun i j ↦ isUniform_extendZero (hL_cont i j)
  choose ℓ hℓ_cont hℓ_eq using hL_sub
  let ℓ' : ∀ (i j : Fin m), j.val < i.val → ℝ → Symbol n ℂ ℂ ((j.val : ℝ) - (i.val : ℝ)) :=
    fun i j hji t ↦ if t ∈ Icc 0 T then ℓ i j hji t else 0
  have hℓ'_eq : ∀ (i j : Fin m) (hji : j.val < i.val), ∀ t ∈ Icc 0 T,
      ℓ' i j hji t = ℓ i j hji t := fun i j hji t ht ↦ by
    dsimp only [ℓ']; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hℓ'_cont : ∀ (i j : Fin m) (hji : j.val < i.val),
      ContinuousOnUniform (Icc 0 T) (ℓ' i j hji) :=
    fun i j hji ↦ continuousOnUniform_extendZero (hℓ_cont i j hji)
  have hℓ'U : ∀ (i j : Fin m) (hji : j.val < i.val) (t : ℝ), (ℓ' i j hji t).IsUniform :=
    fun i j hji ↦ isUniform_extendZero (hℓ_cont i j hji)
  let a : Fin m → ℝ → Symbol n ℂ ℂ 1 := fun i t ↦ P' i i t
  let bP : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0 := fun i j t ↦
    if hji : j.val < i.val then 0
    else if hij : i = j then
      Symbol.inclusion (by norm_num : (1 : ℝ) - 1 ≤ 0)
        (besselConjRemainder (s + (i.val : ℝ)) (P' i i t) (hP'U i i t))
    else
      Symbol.inclusion (by
        have hlt : i.val < j.val := by
          have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          omega
        have hlt' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith)
        (besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ)) (P' i j t) (hP'U i j t))
  let bL : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0 := fun i j t ↦
    if hji : j.val < i.val then
      Symbol.inclusion (by linarith)
        (besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ)) (ℓ' i j hji t) (hℓ'U i j hji t))
    else
      Symbol.inclusion (by
        have hle : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hji
        linarith)
        (besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ)) (L' i j t) (hL'U i j t))
  let b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0 := fun i j t ↦ bP i j t + bL i j t
  have hbP_cont : ∀ i j, ContinuousOnUniform (Icc 0 T) (bP i j) := fun i j ↦ by
    dsimp only [bP]
    split_ifs with hji hij
    · exact continuousOnUniform_zero _
    · exact (ContinuousOnUniform.besselConjRemainder (s + (i.val : ℝ))
        (hP'_cont i i) (hP'U i i)).inclusion _
    · exact (ContinuousOnUniform.besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ))
        (hP'_cont i j) (hP'U i j)).inclusion _
  have hbL_cont : ∀ i j, ContinuousOnUniform (Icc 0 T) (bL i j) := fun i j ↦ by
    dsimp only [bL]
    split_ifs with hji
    · exact (ContinuousOnUniform.besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ))
        (hℓ'_cont i j hji) (hℓ'U i j hji)).inclusion _
    · exact (ContinuousOnUniform.besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ))
        (hL'_cont i j) (hL'U i j)).inclusion _
  have hb_cont : ∀ i j, ContinuousOnUniform (Icc 0 T) (b i j) :=
    fun i j ↦ (hbP_cont i j).add (hbL_cont i j)
  have hDiagSys : IsDiagonalHyperbolicSys T a b := by
    rw [isDiagonalHyperbolicSys_iff]
    refine ⟨hT, fun i t ht x ξ ↦ ?_, fun i ↦ hP'_cont i i, hb_cont⟩
    dsimp only [a]; rw [hP'_eq i i t ht]; exact hP_real i t ht x ξ
  have hconj_rhs : ∀ (t : ℝ) (ht : t ∈ Icc 0 T)
      (hP : ∀ i j, (P i j t).IsUniform) (hL : ∀ i j, (L i j t).IsUniform)
      (ha : ∀ i, (a i t).IsUniform) (hb : ∀ i j, (b i j t).IsUniform)
      (u : Fin m → H^{0}(CoordinateSpace n, ℂ)) (i : Fin m),
      TemperedDistribution.besselPotential (CoordinateSpace n) ℂ (s + (i.val : ℝ))
          ((∑ j : Fin m, (sobolevMap (s + (j.val : ℝ)) (P i j t) (hP i j)
              (bwdCLM (s + (j.val : ℝ)) (u j))).toDistr) +
            (∑ j : Fin m, (sobolevMap (s + (j.val : ℝ)) (L i j t) (hL i j)
              (bwdCLM (s + (j.val : ℝ)) (u j))).toDistr) +
            (F i t).toDistr) =
        (sobolevMap 0 (a i t) (ha i) (u i)).toDistr +
          (∑ j : Fin m, (sobolevMap 0 (b i j t) (hb i j) (u j)).toDistr) +
          (fwdCLM (s + (i.val : ℝ)) (F i t)).toDistr := by
    intro t ht hP hL ha hb u i
    have hbPU : ∀ j, (bP i j t).IsUniform := fun j ↦ (hbP_cont i j).isUniform ht
    have hbLU : ∀ j, (bL i j t).IsUniform := fun j ↦ (hbL_cont i j).isUniform ht
    have hP_term : ∀ j : Fin m,
        TemperedDistribution.besselPotential (CoordinateSpace n) ℂ (s + (i.val : ℝ))
            (sobolevMap (s + (j.val : ℝ)) (P i j t) (hP i j)
              (bwdCLM (s + (j.val : ℝ)) (u j))).toDistr =
          (if j = i then (sobolevMap 0 (a i t) (ha i) (u i)).toDistr else 0) +
            (sobolevMap 0 (bP i j t) (hbPU j) (u j)).toDistr := fun j ↦ by
      by_cases hji : j.val < i.val
      · have hne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hji
        have hP0 : P i j t = 0 := hP_upper i j hji t ht
        have hbP0 : bP i j t = 0 := by simp only [bP, hji, ↓reduceDIte]
        simp only [hne, ↓reduceIte, zero_add]
        rw [sobolevMap_congr_symbol hP0 (hP i j) Symbol.isUniform_zero,
          sobolevMap_congr_symbol hbP0 (hbPU j) Symbol.isUniform_zero,
          sobolevMap_zero, sobolevMap_zero]
        simp
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [sobolevMap_congr_symbol (hP'_eq i i t ht).symm (hP i i) (hP'U i i t),
            besselPotential_sobolevMap_bwdCLM_same (s + (i.val : ℝ)) (P' i i t) (hP'U i i t) (u i)]
          have hbP_diag : bP i i t =
              Symbol.inclusion (by norm_num : (1 : ℝ) - 1 ≤ 0)
                (besselConjRemainder (s + (i.val : ℝ)) (P' i i t) (hP'U i i t)) := by
            simp only [bP, hji, ↓reduceDIte]
          rw [sobolevMap_congr_symbol (s := 0) (rfl : a i t = P' i i t) (ha i) (hP'U i i t),
            sobolevMap_congr_symbol (s := 0) hbP_diag (hbPU i)
              ((isUniform_besselConjRemainder (s + (i.val : ℝ)) (hP'U i i t)).inclusion _),
            toDistr_sobolevMap_inclusion]
        · have hne : j ≠ i := fun h ↦ hij h.symm
          simp only [hne, ↓reduceIte, zero_add]
          rw [sobolevMap_congr_symbol (hP'_eq i j t ht).symm (hP i j) (hP'U i j t),
            besselPotential_sobolevMap_bwdCLM (s + (i.val : ℝ)) (s + (j.val : ℝ))
              (P' i j t) (hP'U i j t) (u j)]
          have hlt : i.val < j.val := by
            have hne' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
            omega
          have hord : (s + (i.val : ℝ)) + (1 + -(s + (j.val : ℝ))) ≤ 0 := by
            have hlt' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith
          have hbP_sup : bP i j t =
              Symbol.inclusion hord
                (besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ)) (P' i j t) (hP'U i j t)) := by
            simp only [bP, hji, hij, ↓reduceDIte]
          rw [sobolevMap_congr_symbol (s := 0) hbP_sup (hbPU j)
              ((isUniform_besselConjSymbol _ _ (hP'U i j t)).inclusion hord),
            toDistr_sobolevMap_inclusion]
    have hL_term : ∀ j : Fin m,
        TemperedDistribution.besselPotential (CoordinateSpace n) ℂ (s + (i.val : ℝ))
            (sobolevMap (s + (j.val : ℝ)) (L i j t) (hL i j)
              (bwdCLM (s + (j.val : ℝ)) (u j))).toDistr =
          (sobolevMap 0 (bL i j t) (hbLU j) (u j)).toDistr := fun j ↦ by
      by_cases hji : j.val < i.val
      · have hL_inc : L i j t = Symbol.inclusion (by
            have hlt : (j.val : ℝ) < (i.val : ℝ) := Nat.cast_lt.mpr hji
            linarith) (ℓ' i j hji t) := by
          rw [hℓ'_eq i j hji t ht]; exact hℓ_eq i j hji t ht
        rw [sobolevMap_congr_symbol hL_inc (hL i j) ((hℓ'U i j hji t).inclusion _),
          toDistr_sobolevMap_inclusion (s + (j.val : ℝ)) _ (ℓ' i j hji t) (hℓ'U i j hji t),
          besselPotential_sobolevMap_bwdCLM (s + (i.val : ℝ)) (s + (j.val : ℝ))
            (ℓ' i j hji t) (hℓ'U i j hji t) (u j)]
        have hbL_sub : bL i j t = Symbol.inclusion (by linarith)
            (besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ))
              (ℓ' i j hji t) (hℓ'U i j hji t)) := by
          simp only [bL, hji, ↓reduceDIte]
        rw [sobolevMap_congr_symbol (s := 0) hbL_sub (hbLU j)
            ((isUniform_besselConjSymbol _ _ (hℓ'U i j hji t)).inclusion _),
          toDistr_sobolevMap_inclusion]
      · rw [sobolevMap_congr_symbol (hL'_eq i j t ht).symm (hL i j) (hL'U i j t),
          besselPotential_sobolevMap_bwdCLM (s + (i.val : ℝ)) (s + (j.val : ℝ))
            (L' i j t) (hL'U i j t) (u j)]
        have hord : (s + (i.val : ℝ)) + ((0 : ℝ) + -(s + (j.val : ℝ))) ≤ 0 := by
          have hle : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hji
          linarith
        have hbL_sup : bL i j t = Symbol.inclusion hord
            (besselConjSymbol (s + (i.val : ℝ)) (s + (j.val : ℝ)) (L' i j t) (hL'U i j t)) := by
          simp only [bL, hji, ↓reduceDIte]
        rw [sobolevMap_congr_symbol (s := 0) hbL_sup (hbLU j)
            ((isUniform_besselConjSymbol _ _ (hL'U i j t)).inclusion hord),
          toDistr_sobolevMap_inclusion]
    rw [map_add, map_add, map_sum, map_sum, toDistr_fwdCLM]
    simp_rw [hP_term, hL_term]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
    have hsum : (∑ j : Fin m, (sobolevMap 0 (bP i j t) (hbPU j) (u j)).toDistr) +
        (∑ j : Fin m, (sobolevMap 0 (bL i j t) (hbLU j) (u j)).toDistr) =
        ∑ j : Fin m, (sobolevMap 0 (b i j t) (hb i j) (u j)).toDistr := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sobolevMap_congr_proof 0 (b i j t) (hb i j) ((hbPU j).add (hbLU j)),
        sobolevMap_add 0 (hbPU j) (hbLU j), add_apply,
        BesselPotentialSpace.toDistr_add]
    rw [add_assoc (sobolevMap 0 (a i t) (ha i) (u i)).toDistr, hsum]
  have hG_cont : ∀ k : Fin m, ContinuousOn (fun t ↦ fwdCLM (s + (k.val : ℝ)) (F k t)) (Icc 0 T) :=
    fun k ↦ (fwdCLM (s + (k.val : ℝ))).continuous.comp_continuousOn (hF k)
  obtain ⟨hWP_ex, hWP_un⟩ := diagonalHyperbolic_wellPosed hDiagSys
    (fun k ↦ fwdCLM (s + (k.val : ℝ)) (V₀ k)) (fun k t ↦ fwdCLM (s + (k.val : ℝ)) (F k t)) hG_cont
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU_sol⟩ := hWP_ex
    rcases (isDiagonalHyperbolicSol_iff T a b _ _ U).mp hU_sol with
      ⟨hU_cont, hU_0, dtU, hdtU_cont, hdtU_deriv, hU_pde⟩
    refine ⟨fun k t ↦ bwdCLM (s + (k.val : ℝ)) (U k t),
      fun k ↦ (bwdCLM (s + (k.val : ℝ))).continuous.comp_continuousOn (hU_cont k),
      fun k ↦ by dsimp only; rw [hU_0 k, bwdCLM_fwdCLM],
      fun k t ↦ bwdDtCLM (s + (k.val : ℝ)) (dtU k t),
      fun k ↦ (bwdDtCLM (s + (k.val : ℝ))).continuous.comp_continuousOn (hdtU_cont k),
      fun k t ht ↦ ?_, fun t ht hP hL i ↦ ?_⟩
    · have hcomm : (fun τ ↦ BesselPotentialSpace.inclusion
          (by linarith : s + (k.val : ℝ) - 1 ≤ s + (k.val : ℝ))
          (bwdCLM (s + (k.val : ℝ)) (U k τ))) =
          fun τ ↦ bwdDtCLM (s + (k.val : ℝ))
            (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U k τ)) :=
        funext fun τ ↦ inclusion_bwdCLM (s + (k.val : ℝ)) (U k τ)
      rw [hcomm]
      exact ((bwdDtCLM (s + (k.val : ℝ))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hdtU_deriv k t ht)
    · apply besselPotential_injective (s + (i.val : ℝ))
      have haU : ∀ r, (a r t).IsUniform := fun r ↦ hP'U r r t
      have hbU : ∀ r q, (b r q t).IsUniform := fun r q ↦ (hb_cont r q).isUniform ht
      rw [map_smul, toDistr_bwdDtCLM, besselPotential_cancel',
        hconj_rhs t ht hP hL haU hbU (fun j ↦ U j t) i]
      exact hU_pde t ht haU hbU i
  · intro V₁ V₂ h₁ h₂
    have htoDiag : ∀ {V : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)},
        IsAnisotropicUpperTriangularSol T s P L V₀ F V →
        IsDiagonalHyperbolicSol T a b (fun k ↦ fwdCLM (s + (k.val : ℝ)) (V₀ k))
          (fun k t ↦ fwdCLM (s + (k.val : ℝ)) (F k t))
          (fun k t ↦ fwdCLM (s + (k.val : ℝ)) (V k t)) := by
      intro V ⟨hV_cont, hV_0, dtV, hdtV_cont, hdtV_deriv, hV_pde⟩
      rw [isDiagonalHyperbolicSol_iff]
      refine ⟨fun k ↦ (fwdCLM (s + (k.val : ℝ))).continuous.comp_continuousOn (hV_cont k),
        fun k ↦ by rw [hV_0 k],
        fun k t ↦ fwdDtCLM (s + (k.val : ℝ)) (dtV k t),
        fun k ↦ (fwdDtCLM (s + (k.val : ℝ))).continuous.comp_continuousOn (hdtV_cont k),
        fun k t ht ↦ ?_, fun t ht haU hbU i ↦ ?_⟩
      · have hcomm : (fun τ ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
            (fwdCLM (s + (k.val : ℝ)) (V k τ))) =
            fun τ ↦ fwdDtCLM (s + (k.val : ℝ))
              (BesselPotentialSpace.inclusion
                (by linarith : s + (k.val : ℝ) - 1 ≤ s + (k.val : ℝ)) (V k τ)) :=
          funext fun τ ↦ inclusion_fwdCLM (s + (k.val : ℝ)) (V k τ)
        rw [hcomm]
        exact ((fwdDtCLM (s + (k.val : ℝ))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hdtV_deriv k t ht)
      · have hPU : ∀ r q, (P r q t).IsUniform := fun r q ↦ (hP_cont r q).isUniform ht
        have hLU : ∀ r q, (L r q t).IsUniform := fun r q ↦ (hL_cont r q).isUniform ht
        rw [toDistr_fwdDtCLM, ← map_smul, hV_pde t ht hPU hLU i]
        have hback : ∀ j : Fin m,
            V j t = bwdCLM (s + (j.val : ℝ)) (fwdCLM (s + (j.val : ℝ)) (V j t)) :=
          fun j ↦ (bwdCLM_fwdCLM (s + (j.val : ℝ)) (V j t)).symm
        conv_lhs =>
          arg 2; arg 1; arg 1; arg 2; ext j; rw [hback j]
        conv_lhs =>
          arg 2; arg 1; arg 2; arg 2; ext j; rw [hback j]
        exact hconj_rhs t ht hPU hLU haU hbU (fun j ↦ fwdCLM (s + (j.val : ℝ)) (V j t)) i
    have hun := hWP_un _ _ (htoDiag h₁) (htoDiag h₂)
    intro k t ht
    have h := congrArg (bwdCLM (s + (k.val : ℝ))) (hun k t ht)
    simpa only [bwdCLM_fwdCLM] using h

/-- Existence of an anisotropic Sobolev solution `V_k ∈ C([0, T], H^{s + k}(ℝⁿ, ℂ))` for an
admissible upper-triangular hyperbolic pseudodifferential system. -/
theorem garettoJahRuzhansky_exists_anisotropicSol {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsAnisotropicUpperTriangularSys T P L) (s : ℝ)
    (V₀ : ∀ k : Fin m, H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (F : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ))
    (hF : ∀ k : Fin m, ContinuousOn (F k) (Icc 0 T)) :
    ∃ V : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ),
      IsAnisotropicUpperTriangularSol T s P L V₀ F V :=
  (garettoJahRuzhansky_upperTriangular_wellPosed hSys s V₀ F hF).1

/-- Uniqueness on `[0, T]` of anisotropic Sobolev solutions to an admissible upper-triangular
hyperbolic pseudodifferential system. -/
theorem garettoJahRuzhansky_unique_anisotropicSol {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsAnisotropicUpperTriangularSys T P L) {s : ℝ}
    {V₀ : ∀ k : Fin m, H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    {F : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    (hF : ∀ k : Fin m, ContinuousOn (F k) (Icc 0 T))
    {V₁ V₂ : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    (h₁ : IsAnisotropicUpperTriangularSol T s P L V₀ F V₁)
    (h₂ : IsAnisotropicUpperTriangularSol T s P L V₀ F V₂) :
    ∀ k : Fin m, ∀ t ∈ Icc 0 T, V₁ k t = V₂ k t :=
  (garettoJahRuzhansky_upperTriangular_wellPosed hSys s V₀ F hF).2 V₁ V₂ h₁ h₂

/-- Zero initial data and zero forcing produce only the trivial solution `V ≡ 0` on `[0, T]`. -/
theorem garettoJahRuzhansky_eq_zero_of_zero_data {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsAnisotropicUpperTriangularSys T P L) {s : ℝ}
    {V : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    (hV : IsAnisotropicUpperTriangularSol T s P L (fun _ ↦ 0) (fun _ _ ↦ 0) V) :
    ∀ k : Fin m, ∀ t ∈ Icc 0 T, V k t = 0 := by
  have hzero : IsAnisotropicUpperTriangularSol T s P L (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) :=
    ⟨fun _ ↦ continuousOn_const, fun _ ↦ rfl, fun _ _ ↦ 0, fun _ ↦ continuousOn_const,
      fun k t _ ↦ by
        simpa only [map_zero] using hasDerivWithinAt_const t (Icc 0 T)
          (0 : H^{s + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ)),
      fun _ _ _ _ _ ↦ by simp⟩
  exact garettoJahRuzhansky_unique_anisotropicSol hSys (fun _ ↦ continuousOn_const) hV hzero

/-- Private downward-compatibility helper: an anisotropic Sobolev solution at regularity `s₂`
embeds via `BesselPotentialSpace.inclusion` to an anisotropic Sobolev solution at any lower
regularity `s₁ ≤ s₂`. -/
private theorem isAnisotropicUpperTriangularSol_mono {n m : ℕ} {T s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    {V₀ : ∀ k : Fin m, H^{s₂ + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    {F : ∀ k : Fin m, ℝ → H^{s₂ + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    {V : ∀ k : Fin m, ℝ → H^{s₂ + (k.val : ℝ)}(CoordinateSpace n, ℂ)}
    (hSol : IsAnisotropicUpperTriangularSol T s₂ P L V₀ F V) :
    IsAnisotropicUpperTriangularSol T s₁ P L
      (fun k ↦ BesselPotentialSpace.inclusion (by linarith) (V₀ k))
      (fun k t ↦ BesselPotentialSpace.inclusion (by linarith) (F k t))
      (fun k t ↦ BesselPotentialSpace.inclusion (by linarith) (V k t)) := by
  rcases hSol with ⟨hV_cont, hV0, dtV, hdtV_cont, hdtV_deriv, heq⟩
  let incK : ∀ k : Fin m,
      H^{s₂ + (k.val : ℝ)}(CoordinateSpace n, ℂ) →L[ℂ] H^{s₁ + (k.val : ℝ)}(CoordinateSpace n, ℂ) :=
    fun k ↦ BesselPotentialSpace.inclusion (by linarith)
  let incD : ∀ k : Fin m,
      H^{s₂ + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s₁ + (k.val : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    fun k ↦ BesselPotentialSpace.inclusion (by linarith)
  refine ⟨fun k ↦ (incK k).continuous.comp_continuousOn (hV_cont k),
    fun k ↦ by simp [hV0 k],
    fun k t ↦ incD k (dtV k t),
    fun k ↦ (incD k).continuous.comp_continuousOn (hdtV_cont k),
    fun k t ht ↦ ?_, fun t ht hP hL i ↦ ?_⟩
  · have hcomm : (fun τ ↦ BesselPotentialSpace.inclusion
        (by linarith : s₁ + (k.val : ℝ) - 1 ≤ s₁ + (k.val : ℝ)) (incK k (V k τ))) =
        fun τ ↦ incD k (BesselPotentialSpace.inclusion
          (by linarith : s₂ + (k.val : ℝ) - 1 ≤ s₂ + (k.val : ℝ)) (V k τ)) := by
      funext τ
      apply BesselPotentialSpace.ext
      simp only [incK, incD, BesselPotentialSpace.toDistr_inclusion]
    rw [hcomm]
    exact ((incD k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hdtV_deriv k t ht)
  · have hP_eq : ∀ j : Fin m,
        (sobolevMap (s₁ + (j.val : ℝ)) (P i j t) (hP i j) (incK j (V j t))).toDistr =
        (sobolevMap (s₂ + (j.val : ℝ)) (P i j t) (hP i j) (V j t)).toDistr := fun j ↦ by
      have hc := congrArg (fun M ↦ (M (V j t)).toDistr)
        (inclusion_comp_sobolevMap (by linarith : s₁ + (j.val : ℝ) ≤ s₂ + (j.val : ℝ))
          (P i j t) (hP i j))
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        incK] using hc.symm
    have hL_eq : ∀ j : Fin m,
        (sobolevMap (s₁ + (j.val : ℝ)) (L i j t) (hL i j) (incK j (V j t))).toDistr =
        (sobolevMap (s₂ + (j.val : ℝ)) (L i j t) (hL i j) (V j t)).toDistr := fun j ↦ by
      have hc := congrArg (fun M ↦ (M (V j t)).toDistr)
        (inclusion_comp_sobolevMap (by linarith : s₁ + (j.val : ℝ) ≤ s₂ + (j.val : ℝ))
          (L i j t) (hL i j))
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        incK] using hc.symm
    simp only [incD, incK, BesselPotentialSpace.toDistr_inclusion, hP_eq, hL_eq]
    exact heq t ht hP hL i

/-- **`H^∞` / `C^∞` well-posedness corollary for upper-triangular hyperbolic systems**: when the
initial data `V₀` belong to `H^∞(ℝⁿ, ℂ)` and the forcing `F` is continuous into every `H^r(ℝⁿ, ℂ)`
on `[0, T]`, uniqueness across Sobolev scales `s ∈ ℝ` glues the scale-wise anisotropic Sobolev
solutions into a unique global `H^∞(ℝⁿ, ℂ)` solution on `[0, T]` (which is spatially `C^∞` at
every `t ∈ [0, T]` by `MemSmoothSobolev.exists_contDiff_infty_ae_eq`). -/
theorem garettoJahRuzhansky_smooth_wellPosed {n m : ℕ} {T : ℝ}
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1}
    {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsAnisotropicUpperTriangularSys T P L)
    (V₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ))
    (hV₀ : ∀ k, MemSmoothSobolev (V₀ k))
    (F : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ))
    (hF : ∀ k t, MemSmoothSobolev (F k t))
    (hF_cont : ∀ s : ℝ, ∀ k : Fin m,
      ContinuousOn (fun t ↦ (hF k t).toBessel (s + (k.val : ℝ))) (Icc 0 T)) :
    (∃ V : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsSmoothUpperTriangularSol T P L V₀ hV₀ F hF V) ∧
    (∀ V₁ V₂ : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsSmoothUpperTriangularSol T P L V₀ hV₀ F hF V₁ →
      IsSmoothUpperTriangularSol T P L V₀ hV₀ F hF V₂ →
      ∀ k : Fin m, ∀ t ∈ Icc 0 T, V₁ k t = V₂ k t) := by
  have hex : ∀ s : ℝ, ∃ Vs : ∀ k : Fin m, ℝ → H^{s + (k.val : ℝ)}(CoordinateSpace n, ℂ),
      IsAnisotropicUpperTriangularSol T s P L
        (fun k ↦ (hV₀ k).toBessel (s + (k.val : ℝ)))
        (fun k t ↦ (hF k t).toBessel (s + (k.val : ℝ))) Vs :=
    fun s ↦ garettoJahRuzhansky_exists_anisotropicSol hSys s _ _ (hF_cont s)
  choose Vfam hVfam using hex
  have hcompat : ∀ {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (k : Fin m), ∀ t ∈ Icc 0 T,
      (Vfam s₁ k t).toDistr = (Vfam s₂ k t).toDistr := by
    intro s₁ s₂ hs k t ht
    have hmono := isAnisotropicUpperTriangularSol_mono hs (hVfam s₂)
    have hV₀_eq : (fun j : Fin m ↦ BesselPotentialSpace.inclusion
        (by linarith : s₁ + (j.val : ℝ) ≤ s₂ + (j.val : ℝ)) ((hV₀ j).toBessel (s₂ + (j.val : ℝ)))) =
        fun j ↦ (hV₀ j).toBessel (s₁ + (j.val : ℝ)) :=
      funext fun j ↦ (hV₀ j).inclusion_toBessel (by linarith)
    have hF_eq : (fun (j : Fin m) (τ : ℝ) ↦ BesselPotentialSpace.inclusion
        (by linarith : s₁ + (j.val : ℝ) ≤ s₂ + (j.val : ℝ))
        ((hF j τ).toBessel (s₂ + (j.val : ℝ)))) =
        fun j τ ↦ (hF j τ).toBessel (s₁ + (j.val : ℝ)) :=
      funext fun j ↦ funext fun τ ↦ (hF j τ).inclusion_toBessel (by linarith)
    rw [hV₀_eq, hF_eq] at hmono
    have hun := garettoJahRuzhansky_unique_anisotropicSol hSys (hF_cont s₁) (hVfam s₁) hmono k t ht
    simpa only [BesselPotentialSpace.toDistr_inclusion] using
      congrArg BesselPotentialSpace.toDistr hun
  let V : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun k t ↦
    if t ∈ Icc 0 T then (Vfam 0 k t).toDistr else 0
  have hV_smooth : ∀ k t, MemSmoothSobolev (V k t) := by
    intro k t
    rw [memSmoothSobolev_iff]
    intro r
    by_cases ht : t ∈ Icc 0 T
    · simp only [V, ht, ↓reduceIte]
      let s := max 0 r
      have h0s : (0 : ℝ) ≤ s := le_max_left 0 r
      have hrs : r ≤ s + (k.val : ℝ) :=
        (le_max_right 0 r).trans (le_add_of_nonneg_right (Nat.cast_nonneg k.val))
      rw [hcompat h0s k t ht]
      exact (Vfam s k t).memSobolev_toDistr.mono hrs
    · simp only [V, ht, ↓reduceIte]
      exact memSmoothSobolev_iff.mp memSmoothSobolev_zero r
  refine ⟨⟨V, hV_smooth, fun s ↦ ?_⟩, ?_⟩
  · have heq_on : ∀ k : Fin m, ∀ t ∈ Icc 0 T,
        (hV_smooth k t).toBessel (s + (k.val : ℝ)) = Vfam s k t := by
      intro k t ht
      apply BesselPotentialSpace.ext
      rw [(hV_smooth k t).toDistr_toBessel]
      simp only [V, ht, ↓reduceIte]
      rw [hcompat (le_max_left 0 s) k t ht, ← hcompat (le_max_right 0 s) k t ht]
    rcases hVfam s with ⟨hcont, h0, dtV, hdt_cont, hdt_deriv, hpde⟩
    refine ⟨fun k ↦ (hcont k).congr (fun t ht ↦ heq_on k t ht),
      fun k ↦ (heq_on k 0 ⟨le_rfl, hSys.1.le⟩).trans (h0 k),
      dtV, hdt_cont, fun k t ht ↦ ?_, fun t ht hP hL i ↦ ?_⟩
    · have hmem : ∀ᶠ τ in 𝓝[Icc 0 T] t, τ ∈ Icc 0 T := eventually_mem_nhdsWithin
      exact (hdt_deriv k t ht).congr_of_eventuallyEq
        (hmem.mono fun τ hτ ↦ by dsimp only; rw [heq_on k τ hτ])
        (by dsimp only; rw [heq_on k t ht])
    · dsimp only
      simp_rw [heq_on _ t ht]
      exact hpde t ht hP hL i
  · intro V₁ V₂ ⟨hV₁, hSol₁⟩ ⟨hV₂, hSol₂⟩ k t ht
    have hun := garettoJahRuzhansky_unique_anisotropicSol hSys (hF_cont 0) (hSol₁ 0) (hSol₂ 0)
      k t ht
    have h₁ := (hV₁ k t).toDistr_toBessel (0 + (k.val : ℝ))
    have h₂ := (hV₂ k t).toDistr_toBessel (0 + (k.val : ℝ))
    rw [← h₁, ← h₂]
    exact congrArg BesselPotentialSpace.toDistr hun

end GarettoJahRuzhanskyWellPosedness

end PseudodifferentialHyperbolic
