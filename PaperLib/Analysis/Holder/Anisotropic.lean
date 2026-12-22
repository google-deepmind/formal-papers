module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.MetricSpace.Holder

/-!
# Anisotropic Hölder–Nikol'skii Classes on Euclidean Space

This module develops the multivariate anisotropic Hölder–Nikol'skii smoothness classes
$\mathbb{H}_m(\boldsymbol{\beta}, L)$ on `EuclideanSpace ℝ (Fin m)` for arbitrary positive
smoothness vectors $\boldsymbol{\beta} = (\beta_1, \dots, \beta_m) \in (0, \infty)^m$ and
radius $L > 0$.

For each coordinate $k \in \mathrm{Fin}\,m$, let $\lfloor \beta_k \rfloor_{<} :=
\lceil \beta_k \rceil_+ - 1$ denote the largest integer strictly smaller than $\beta_k$ (formalized
as `Real.strictFloorNat (β k)`), so that $\beta_k - \lfloor \beta_k \rfloor_{<} \in (0, 1]$.
A function $g : \mathbb{R}^m \to \mathbb{R}$ belongs to $\mathbb{H}_m(\boldsymbol{\beta}, L)$
if for every coordinate $k$, the pure directional partial derivatives $D_k^l g$ exist everywhere
and are continuous for $0 \le l \le \lfloor \beta_k \rfloor_{<}$, satisfy
$\|D_k^l g\|_\infty \le L$, and satisfy the directional Hölder condition
$$|D_k^{\lfloor \beta_k \rfloor_{<}} g(z + \tau e_k) - D_k^{\lfloor \beta_k \rfloor_{<}} g(z)|
  \le L \, |\tau|^{\beta_k - \lfloor \beta_k \rfloor_{<}}$$
for all $z \in \mathbb{R}^m$ and $\tau \in \mathbb{R}$.

## Main declarations

- `Real.strictFloorNat`, `Real.strictFloorNat_lt`, `Real.le_strictFloorNat_iff`,
  `Real.sub_strictFloorNat_pos`, `Real.sub_strictFloorNat_le_one`,
  `Real.strictFloorNat_eq_zero_iff`: largest integer strictly below a positive real $\beta$.
- `EuclideanSpace.coordIterDeriv`, `EuclideanSpace.coordIterDeriv_zero`,
  `EuclideanSpace.coordIterDeriv_succ`: pure $l$-th partial derivative $D_k^l g$ along the $k$-th
  canonical basis vector `EuclideanSpace.single k 1`.
- `EuclideanSpace.IsAnisotropicHolder`, `EuclideanSpace.anisotropicHolderClass`: the anisotropic
  Hölder–Nikol'skii predicate and function class $\mathbb{H}_m(\boldsymbol{\beta}, L)$.
- `EuclideanSpace.IsAnisotropicHolder.comp_anisotropicScale_shift`,
  `EuclideanSpace.IsAnisotropicHolder.comp_perm`: anisotropic rescaling-and-translation and
  coordinate-permutation invariance.
- `EuclideanSpace.exists_pos_product_bump_isAnisotropicHolder`: smooth compactly supported
  tensor-product bump function $W(z) = c_w \prod_k w(z_k)$ inside
  $\mathbb{H}_m(\boldsymbol{\beta}, 1)$ with $W(0) > 0$.
- `EuclideanSpace.IsAnisotropicHolder.abs_sub_le_rpow_norm_of_le_one`,
  `EuclideanSpace.IsAnisotropicHolder.comp_orthogonalGroup_of_le_one`: Euclidean Hölder bound with
  sharp factor $m^{1 - \beta/2}$ and quantitative orthogonal-invariance for $0 < \beta \le 1$.
- `EuclideanSpace.anisotropicSplitWitness`,
  `EuclideanSpace.isAnisotropicHolder_anisotropicSplitWitness`,
  `EuclideanSpace.not_isAnisotropicHolder_anisotropicSplitWitness_isotropic_two`: positive
  non-vacuity and anisotropic-versus-isotropic separation witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Nora Serdyukova, *Pointwise minimax lower bounds under a multi-index constraint: the price of
  an unknown orientation*, arXiv:2610.19208 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Real Topology

/-! ### 1. Strict floor integer `⌊β⌋_<` for positive real smoothness -/

namespace Real

/-- Largest nonnegative integer strictly smaller than $\beta$ (for $\beta > 0$), implemented as
`Nat.ceil β - 1`. -/
noncomputable def strictFloorNat (β : ℝ) : ℕ := Nat.ceil β - 1

/-- Definitional unfolding of `Real.strictFloorNat`. -/
lemma strictFloorNat_def (β : ℝ) : strictFloorNat β = Nat.ceil β - 1 := rfl

/-- At `β = 1`, the largest integer strictly smaller than `1` is `0`. -/
@[simp, grind =] lemma strictFloorNat_one : strictFloorNat 1 = 0 := by
  simp [strictFloorNat_def]

/-- For `β ≤ 0`, `Real.strictFloorNat β = 0`. -/
@[simp, grind =] lemma strictFloorNat_of_nonpos {β : ℝ} (hβ : β ≤ 0) : strictFloorNat β = 0 := by
  rw [strictFloorNat_def, Nat.ceil_eq_zero.mpr hβ]

/-- For `β > 0`, `Real.strictFloorNat β` is strictly smaller than `β`. -/
theorem strictFloorNat_lt {β : ℝ} (hβ : 0 < β) : (strictFloorNat β : ℝ) < β := by
  have hpos : 0 < Nat.ceil β := Nat.ceil_pos.mpr hβ
  rw [strictFloorNat_def, ← Nat.lt_ceil]
  omega

/-- For `β > 0` and `l : ℕ`, `l ≤ Real.strictFloorNat β` iff `(l : ℝ) < β`. -/
theorem le_strictFloorNat_iff {β : ℝ} (hβ : 0 < β) {l : ℕ} :
    l ≤ strictFloorNat β ↔ (l : ℝ) < β := by
  have hpos : 0 < Nat.ceil β := Nat.ceil_pos.mpr hβ
  rw [strictFloorNat_def, ← Nat.lt_ceil]
  omega

/-- For `β > 0`, the fractional remainder `β - Real.strictFloorNat β` is strictly positive. -/
theorem sub_strictFloorNat_pos {β : ℝ} (hβ : 0 < β) : 0 < β - strictFloorNat β :=
  sub_pos.mpr (strictFloorNat_lt hβ)

/-- For `β > 0`, the fractional remainder `β - Real.strictFloorNat β` is at most `1`. -/
theorem sub_strictFloorNat_le_one {β : ℝ} (hβ : 0 < β) : β - strictFloorNat β ≤ 1 := by
  have hceil : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
  have hpos : 1 ≤ Nat.ceil β := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hβ)
  have hcast : (Nat.ceil β : ℝ) = (strictFloorNat β : ℝ) + 1 := by
    rw [strictFloorNat_def]
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  linarith

/-- For `β : ℝ`, `Real.strictFloorNat β = 0` iff `β ≤ 1`. -/
theorem strictFloorNat_eq_zero_iff {β : ℝ} : strictFloorNat β = 0 ↔ β ≤ 1 := by
  rw [strictFloorNat_def, Nat.sub_eq_zero_iff_le, Nat.ceil_le]
  norm_num

end Real

/-! ### 2. Pure directional partial derivatives and anisotropic Hölder classes -/

namespace EuclideanSpace

section CoordIterDeriv

variable {m : ℕ}

/-- Pure $l$-th partial derivative $D_k^l g(z)$ of $g : \mathbb{R}^m \to \mathbb{R}$ along the
$k$-th canonical basis vector `EuclideanSpace.single k 1`. -/
noncomputable def coordIterDeriv (k : Fin m) (l : ℕ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  iteratedDeriv l (fun t : ℝ ↦ g (z + t • EuclideanSpace.single k 1)) 0

/-- Definitional unfolding of `EuclideanSpace.coordIterDeriv`. -/
lemma coordIterDeriv_def (k : Fin m) (l : ℕ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    coordIterDeriv k l g z =
      iteratedDeriv l (fun t : ℝ ↦ g (z + t • EuclideanSpace.single k 1)) 0 := rfl

/-- Zeroth-order partial derivative equals evaluation. -/
@[simp, grind =]
lemma coordIterDeriv_zero (k : Fin m) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    coordIterDeriv k 0 g z = g z := by
  simp [coordIterDeriv_def]

/-- The line slice `t ↦ coordIterDeriv k l g (z + t • e_k)` equals the `l`-th iterated derivative
of `t ↦ g (z + t • e_k)`. -/
lemma coordIterDeriv_add_smul_single (k : Fin m) (l : ℕ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    coordIterDeriv k l g (z + t • EuclideanSpace.single k 1) =
      iteratedDeriv l (fun s : ℝ ↦ g (z + s • EuclideanSpace.single k 1)) t := by
  rw [coordIterDeriv_def]
  have hshift :
      (fun s : ℝ ↦ g (z + t • EuclideanSpace.single k 1 + s • EuclideanSpace.single k 1)) =
        fun s : ℝ ↦ g (z + (t + s) • EuclideanSpace.single k 1) := by
    ext s; rw [add_assoc, ← add_smul]
  have hadd := congrFun (iteratedDeriv_comp_const_add l
    (fun s : ℝ ↦ g (z + s • EuclideanSpace.single k 1)) t) 0
  rw [add_zero] at hadd
  rw [hshift, hadd]

/-- Inductive step: `D_k^{l + 1} g(z) = d/dt|_{t = 0} D_k^l g(z + t e_k)`. -/
lemma coordIterDeriv_succ (k : Fin m) (l : ℕ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    coordIterDeriv k (l + 1) g z =
      deriv (fun t : ℝ ↦ coordIterDeriv k l g (z + t • EuclideanSpace.single k 1)) 0 := by
  rw [coordIterDeriv_def, iteratedDeriv_succ]
  congr 1
  ext t
  exact (coordIterDeriv_add_smul_single k l g z t).symm

/-- Scalar multiplication commutes with `coordIterDeriv`. -/
lemma coordIterDeriv_const_mul (k : Fin m) (l : ℕ) (c : ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    coordIterDeriv k l (fun x ↦ c * g x) z = c * coordIterDeriv k l g z := by
  simp only [coordIterDeriv_def]
  exact iteratedDeriv_const_mul_field c (fun t : ℝ ↦ g (z + t • EuclideanSpace.single k 1))

private lemma iteratedDeriv_comp_const_mul_aux {l : ℕ} {u : ℝ → ℝ} {a : ℝ} :
    ∀ t : ℝ, iteratedDeriv l (fun s : ℝ ↦ u (a * s)) t = a ^ l * iteratedDeriv l u (a * t) := by
  induction l with
  | zero => intro t; simp
  | succ l ih =>
    intro t
    have hfun : iteratedDeriv l (fun s : ℝ ↦ u (a * s)) =
        fun s : ℝ ↦ a ^ l * iteratedDeriv l u (a * s) := funext ih
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    have hderiv : deriv (fun s : ℝ ↦ a ^ l * iteratedDeriv l u (a * s)) t =
        a ^ l * deriv (fun s : ℝ ↦ iteratedDeriv l u (a * s)) t :=
      deriv_const_mul_field (a ^ l) (v := fun s : ℝ ↦ iteratedDeriv l u (a * s))
    rw [hderiv, deriv_comp_mul_left a, pow_succ', mul_assoc]
    ring

/-- Coordinatewise anisotropic dilation and translation rule for `coordIterDeriv`. -/
theorem coordIterDeriv_comp_anisotropicScale_shift (k : Fin m) (l : ℕ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (c : ℝ) (h : Fin m → ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin m)) :
    coordIterDeriv k l
      (fun x ↦ c * g (WithLp.toLp 2 fun i ↦ (x i - z₀ i) / h i)) z =
        c * (h k)⁻¹ ^ l *
          coordIterDeriv k l g (WithLp.toLp 2 fun i ↦ (z i - z₀ i) / h i) := by
  rw [coordIterDeriv_const_mul, coordIterDeriv_def, coordIterDeriv_def]
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ (z i - z₀ i) / h i
  have harg : (fun t : ℝ ↦
      g (WithLp.toLp 2 fun i ↦
        ((z + t • EuclideanSpace.single k (1 : ℝ)).ofLp i - z₀.ofLp i) / h i)) =
      fun t : ℝ ↦ g (w + ((h k)⁻¹ * t) • EuclideanSpace.single k 1) := by
    ext t
    congr 1
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, w]
    split_ifs with hik
    · subst hik; ring
    · ring
  rw [harg, iteratedDeriv_comp_const_mul_aux
    (u := fun s ↦ g (w + s • EuclideanSpace.single k 1)), mul_zero, mul_assoc]

/-- Coordinate permutation rule for `coordIterDeriv`. -/
theorem coordIterDeriv_comp_perm (σ : Equiv.Perm (Fin m)) (k : Fin m) (l : ℕ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    coordIterDeriv k l (fun x ↦ g (WithLp.toLp 2 (fun i ↦ x (σ i)))) z =
      coordIterDeriv (σ.symm k) l g (WithLp.toLp 2 (fun i ↦ z (σ i))) := by
  rw [coordIterDeriv_def, coordIterDeriv_def]
  have harg : (fun t : ℝ ↦
      g (WithLp.toLp 2 fun i ↦ (z + t • EuclideanSpace.single k (1 : ℝ)).ofLp (σ i))) =
      fun t : ℝ ↦
        g (WithLp.toLp 2 (fun i ↦ z (σ i)) + t • EuclideanSpace.single (σ.symm k) 1) := by
    ext t
    congr 1
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    have hiff : σ i = k ↔ i = σ.symm k := (Equiv.eq_symm_apply σ).symm
    simp_rw [← hiff]
  rw [harg]

end CoordIterDeriv

/-! ### 3. The anisotropic Hölder–Nikol'skii class `IsAnisotropicHolder` -/

section IsAnisotropicHolderDefs

variable {m : ℕ}

/-- A function $g : \mathbb{R}^m \to \mathbb{R}$ belongs to the anisotropic Hölder–Nikol'skii class
$\mathbb{H}_m(\boldsymbol{\beta}, L)$ if for every coordinate $k \in \mathrm{Fin}\,m$, all pure
partial derivatives $D_k^l g$ of order $0 \le l \le \lfloor \beta_k \rfloor_{<}$ exist everywhere,
are continuous, satisfy $\|D_k^l g\|_\infty \le L$, and $D_k^{\lfloor \beta_k \rfloor_{<}} g$ is
globally $(\beta_k - \lfloor \beta_k \rfloor_{<})$-Hölder continuous with constant $L$ along the
$k$-th coordinate axis. -/
def IsAnisotropicHolder (β : Fin m → ℝ) (L : ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ k : Fin m,
    (∀ l < Real.strictFloorNat (β k), ∀ z : EuclideanSpace ℝ (Fin m),
      DifferentiableAt ℝ (fun t : ℝ ↦ coordIterDeriv k l g (z + t • EuclideanSpace.single k 1)) 0) ∧
    (∀ l ≤ Real.strictFloorNat (β k), Continuous (coordIterDeriv k l g)) ∧
    (∀ l ≤ Real.strictFloorNat (β k), ∀ z : EuclideanSpace ℝ (Fin m),
      |coordIterDeriv k l g z| ≤ L) ∧
    (∀ (z : EuclideanSpace ℝ (Fin m)) (τ : ℝ),
      |coordIterDeriv k (Real.strictFloorNat (β k)) g (z + τ • EuclideanSpace.single k 1) -
        coordIterDeriv k (Real.strictFloorNat (β k)) g z| ≤
          L * |τ| ^ (β k - Real.strictFloorNat (β k)))

/-- Definitional unfolding of `EuclideanSpace.IsAnisotropicHolder`. -/
lemma isAnisotropicHolder_def (β : Fin m → ℝ) (L : ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsAnisotropicHolder β L g =
      (∀ k : Fin m,
        (∀ l < Real.strictFloorNat (β k), ∀ z : EuclideanSpace ℝ (Fin m),
          DifferentiableAt ℝ
            (fun t : ℝ ↦ coordIterDeriv k l g (z + t • EuclideanSpace.single k 1)) 0) ∧
        (∀ l ≤ Real.strictFloorNat (β k), Continuous (coordIterDeriv k l g)) ∧
        (∀ l ≤ Real.strictFloorNat (β k), ∀ z : EuclideanSpace ℝ (Fin m),
          |coordIterDeriv k l g z| ≤ L) ∧
        (∀ (z : EuclideanSpace ℝ (Fin m)) (τ : ℝ),
          |coordIterDeriv k (Real.strictFloorNat (β k)) g (z + τ • EuclideanSpace.single k 1) -
            coordIterDeriv k (Real.strictFloorNat (β k)) g z| ≤
              L * |τ| ^ (β k - Real.strictFloorNat (β k)))) := rfl

/-- Characterization of `EuclideanSpace.IsAnisotropicHolder`. -/
@[simp, grind =]
lemma isAnisotropicHolder_iff {β : Fin m → ℝ} {L : ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsAnisotropicHolder β L g ↔
      ∀ k : Fin m,
        (∀ l < Real.strictFloorNat (β k), ∀ z : EuclideanSpace ℝ (Fin m),
          DifferentiableAt ℝ
            (fun t : ℝ ↦ coordIterDeriv k l g (z + t • EuclideanSpace.single k 1)) 0) ∧
        (∀ l ≤ Real.strictFloorNat (β k), Continuous (coordIterDeriv k l g)) ∧
        (∀ l ≤ Real.strictFloorNat (β k), ∀ z : EuclideanSpace ℝ (Fin m),
          |coordIterDeriv k l g z| ≤ L) ∧
        (∀ (z : EuclideanSpace ℝ (Fin m)) (τ : ℝ),
          |coordIterDeriv k (Real.strictFloorNat (β k)) g (z + τ • EuclideanSpace.single k 1) -
            coordIterDeriv k (Real.strictFloorNat (β k)) g z| ≤
              L * |τ| ^ (β k - Real.strictFloorNat (β k))) := Iff.rfl

/-- The anisotropic Hölder–Nikol'skii class $\mathbb{H}_m(\boldsymbol{\beta}, L)$ as a set of
functions $\mathbb{R}^m \to \mathbb{R}$. -/
def anisotropicHolderClass (β : Fin m → ℝ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin m) → ℝ) :=
  {g | IsAnisotropicHolder β L g}

/-- Membership characterization for `EuclideanSpace.anisotropicHolderClass`. -/
@[simp, grind =]
lemma mem_anisotropicHolderClass_iff {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} :
    g ∈ anisotropicHolderClass β L ↔ IsAnisotropicHolder β L g := Iff.rfl

/-- Directional differentiability of partial derivatives below order `⌊β_k⌋_<`. -/
lemma IsAnisotropicHolder.differentiableAt {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder β L g) {k : Fin m} {l : ℕ}
    (hl : l < Real.strictFloorNat (β k)) (z : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ (fun t : ℝ ↦ coordIterDeriv k l g (z + t • EuclideanSpace.single k 1)) 0 :=
  (hg k).1 l hl z

/-- Continuity of partial derivatives up to order `⌊β_k⌋_<`. -/
lemma IsAnisotropicHolder.continuous_coordIterDeriv {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder β L g) {k : Fin m} {l : ℕ}
    (hl : l ≤ Real.strictFloorNat (β k)) : Continuous (coordIterDeriv k l g) :=
  (hg k).2.1 l hl

/-- Zeroth-order partial derivative function equals `g`. -/
lemma coordIterDeriv_zero_eq (k : Fin m) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    coordIterDeriv k 0 g = g := by
  ext z; exact coordIterDeriv_zero k g z

/-- Continuity of `g` when `1 ≤ m`. -/
lemma IsAnisotropicHolder.continuous [NeZero m] {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder β L g) : Continuous g := by
  simpa only [coordIterDeriv_zero_eq] using hg.continuous_coordIterDeriv (k := 0) (Nat.zero_le _)

/-- Uniform $L^\infty$ bound on partial derivatives up to order `⌊β_k⌋_<`. -/
lemma IsAnisotropicHolder.abs_coordIterDeriv_le {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder β L g) {k : Fin m} {l : ℕ}
    (hl : l ≤ Real.strictFloorNat (β k)) (z : EuclideanSpace ℝ (Fin m)) :
    |coordIterDeriv k l g z| ≤ L :=
  (hg k).2.2.1 l hl z

/-- Uniform $L^\infty$ bound on `g` when `1 ≤ m`. -/
lemma IsAnisotropicHolder.abs_le [NeZero m] {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder β L g)
    (z : EuclideanSpace ℝ (Fin m)) : |g z| ≤ L := by
  simpa using hg.abs_coordIterDeriv_le (k := 0) (Nat.zero_le _) z

/-- Top-order directional Hölder bound for `D_k^{⌊β_k⌋_<} g`. -/
lemma IsAnisotropicHolder.holder_coordIterDeriv {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder β L g) (k : Fin m)
    (z : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    |coordIterDeriv k (Real.strictFloorNat (β k)) g (z + τ • EuclideanSpace.single k 1) -
      coordIterDeriv k (Real.strictFloorNat (β k)) g z| ≤
        L * |τ| ^ (β k - Real.strictFloorNat (β k)) :=
  (hg k).2.2.2 z τ

/-- The zero function belongs to `anisotropicHolderClass β L` for all `L ≥ 0`. -/
theorem isAnisotropicHolder_zero {β : Fin m → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    IsAnisotropicHolder β L (0 : EuclideanSpace ℝ (Fin m) → ℝ) := by
  intro k
  refine ⟨fun l _ z ↦ ?_, fun l _ ↦ ?_, fun l _ z ↦ ?_, fun z τ ↦ ?_⟩
  · have : (fun t : ℝ ↦ coordIterDeriv k l (0 : EuclideanSpace ℝ (Fin m) → ℝ)
        (z + t • EuclideanSpace.single k 1)) = 0 := by
      ext t; simp [coordIterDeriv_def]
    rw [this]; exact differentiableAt_const 0
  · have : coordIterDeriv k l (0 : EuclideanSpace ℝ (Fin m) → ℝ) = 0 := by
      ext z; simp [coordIterDeriv_def]
    rw [this]; exact continuous_zero
  · have : coordIterDeriv k l (0 : EuclideanSpace ℝ (Fin m) → ℝ) z = 0 := by
      simp [coordIterDeriv_def]
    rw [this, abs_zero]; exact hL
  · have h0 : ∀ x, coordIterDeriv k (Real.strictFloorNat (β k))
        (0 : EuclideanSpace ℝ (Fin m) → ℝ) x = 0 := fun x ↦ by simp [coordIterDeriv_def]
    rw [h0, h0, sub_self, abs_zero]
    exact mul_nonneg hL (Real.rpow_nonneg (abs_nonneg τ) _)

/-- Monotonicity of `IsAnisotropicHolder` in the radius `L`. -/
theorem IsAnisotropicHolder.mono_const {β : Fin m → ℝ} {L L' : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hLL' : L ≤ L') (hg : IsAnisotropicHolder β L g) :
    IsAnisotropicHolder β L' g := fun k ↦
  ⟨(hg k).1, (hg k).2.1, fun _ hl z ↦ (hg.abs_coordIterDeriv_le hl z).trans hLL',
    fun z τ ↦ (hg.holder_coordIterDeriv k z τ).trans
      (mul_le_mul_of_nonneg_right hLL' (Real.rpow_nonneg (abs_nonneg τ) _))⟩

/-- Scalar multiplication law for `IsAnisotropicHolder`. -/
theorem IsAnisotropicHolder.const_mul {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder β L g) (c : ℝ) :
    IsAnisotropicHolder β (|c| * L) (fun z ↦ c * g z) := by
  intro k
  refine ⟨fun l hl z ↦ ?_, fun l hl ↦ ?_, fun l hl z ↦ ?_, fun z τ ↦ ?_⟩
  · have hfun : (fun t : ℝ ↦ coordIterDeriv k l (fun x ↦ c * g x)
        (z + t • EuclideanSpace.single k 1)) =
        fun t : ℝ ↦ c * coordIterDeriv k l g (z + t • EuclideanSpace.single k 1) := by
      ext t; exact coordIterDeriv_const_mul k l c g _
    rw [hfun]
    exact (hg.differentiableAt hl z).const_mul c
  · have hfun : coordIterDeriv k l (fun x ↦ c * g x) = fun z ↦ c * coordIterDeriv k l g z := by
      ext z; exact coordIterDeriv_const_mul k l c g z
    rw [hfun]
    exact continuous_const.mul (hg.continuous_coordIterDeriv hl)
  · rw [coordIterDeriv_const_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.abs_coordIterDeriv_le hl z) (abs_nonneg c)
  · rw [coordIterDeriv_const_mul, coordIterDeriv_const_mul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.holder_coordIterDeriv k z τ) (abs_nonneg c)

/-- Coordinate permutation invariance of `IsAnisotropicHolder`. -/
theorem IsAnisotropicHolder.comp_perm {β : Fin m → ℝ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (σ : Equiv.Perm (Fin m))
    (hg : IsAnisotropicHolder (β ∘ σ) L g) :
    IsAnisotropicHolder β L (fun z ↦ g (WithLp.toLp 2 (fun i ↦ z (σ i)))) := by
  intro k
  have hβk : β k = (β ∘ σ) (σ.symm k) := by simp
  refine ⟨fun l hl z ↦ ?_, fun l hl ↦ ?_, fun l hl z ↦ ?_, fun z τ ↦ ?_⟩
  · have hfun : (fun t : ℝ ↦ coordIterDeriv k l (fun x ↦ g (WithLp.toLp 2 fun i ↦ x (σ i)))
        (z + t • EuclideanSpace.single k 1)) =
        fun t : ℝ ↦ coordIterDeriv (σ.symm k) l g
          (WithLp.toLp 2 (fun i ↦ z (σ i)) + t • EuclideanSpace.single (σ.symm k) 1) := by
      ext t
      rw [coordIterDeriv_comp_perm]
      congr 1
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply]
      have hiff : σ i = k ↔ i = σ.symm k := (Equiv.eq_symm_apply σ).symm
      simp_rw [← hiff]
    rw [hfun]
    rw [hβk] at hl
    exact (hg (σ.symm k)).1 l hl (WithLp.toLp 2 fun i ↦ z (σ i))
  · have hfun : coordIterDeriv k l (fun x ↦ g (WithLp.toLp 2 fun i ↦ x (σ i))) =
        fun z ↦ coordIterDeriv (σ.symm k) l g (WithLp.toLp 2 fun i ↦ z (σ i)) := by
      ext z; exact coordIterDeriv_comp_perm σ k l g z
    rw [hfun]
    rw [hβk] at hl
    have hcont_perm : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
        WithLp.toLp 2 (fun i ↦ z (σ i))) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) (σ i))
    exact ((hg (σ.symm k)).2.1 l hl).comp hcont_perm
  · rw [coordIterDeriv_comp_perm]
    rw [hβk] at hl
    exact (hg (σ.symm k)).2.2.1 l hl (WithLp.toLp 2 fun i ↦ z (σ i))
  · rw [coordIterDeriv_comp_perm, coordIterDeriv_comp_perm]
    have harg : (WithLp.toLp 2 fun i ↦ (z + τ • EuclideanSpace.single k (1 : ℝ)).ofLp (σ i)) =
        WithLp.toLp 2 (fun i ↦ z (σ i)) + τ • EuclideanSpace.single (σ.symm k) 1 := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply]
      have hiff : σ i = k ↔ i = σ.symm k := (Equiv.eq_symm_apply σ).symm
      simp_rw [← hiff]
    rw [harg, hβk]
    exact (hg (σ.symm k)).2.2.2 (WithLp.toLp 2 fun i ↦ z (σ i)) τ

/-- Anisotropic scaling and translation theorem: if $W \in \mathbb{H}_m(\boldsymbol{\beta}, 1)$,
$L > 0$, $0 < \delta \le 1$, $a > 0$, $A = \delta^a$, and $h_k = \delta^{a / \beta_k}$, then
$f(z) = L A W(h^{-1}(z - z_0))$ lies in $\mathbb{H}_m(\boldsymbol{\beta}, L)$. -/
theorem IsAnisotropicHolder.comp_anisotropicScale_shift {β : Fin m → ℝ}
    (hβ : ∀ k, 0 < β k) {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : IsAnisotropicHolder β 1 W)
    {L δ a : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 < a)
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    let A := δ ^ a
    let h : Fin m → ℝ := fun k ↦ δ ^ (a / β k)
    IsAnisotropicHolder β L (fun z ↦ L * A * W (WithLp.toLp 2 fun k ↦ (z k - z₀ k) / h k)) := by
  intro A h k
  have hh_pos : ∀ i, 0 < h i := fun i ↦ Real.rpow_pos_of_pos hδ0 _
  let mapz : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ WithLp.toLp 2 fun i ↦ (z i - z₀ i) / h i
  have hmapz_cont : Continuous mapz :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).sub continuous_const).div_const (h i)
  refine ⟨fun l hl z ↦ ?_, fun l hl ↦ ?_, fun l hl z ↦ ?_, fun z τ ↦ ?_⟩
  · have hfun : (fun t : ℝ ↦ coordIterDeriv k l
        (fun x ↦ L * A * W (mapz x)) (z + t • EuclideanSpace.single k 1)) =
        fun t : ℝ ↦ L * A * (h k)⁻¹ ^ l *
          coordIterDeriv k l W (mapz z + ((h k)⁻¹ * t) • EuclideanSpace.single k 1) := by
      ext t
      rw [coordIterDeriv_comp_anisotropicScale_shift k l W (L * A) h z₀]
      congr 2
      ext i
      simp only [mapz, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply]
      split_ifs with hik
      · subst hik; ring
      · ring
    rw [hfun]
    refine DifferentiableAt.const_mul ?_ (L * A * (h k)⁻¹ ^ l)
    change DifferentiableAt ℝ
      ((fun s : ℝ ↦ coordIterDeriv k l W (mapz z + s • EuclideanSpace.single k 1)) ∘
        fun t : ℝ ↦ (h k)⁻¹ * t) 0
    have hcomp : DifferentiableAt ℝ
        (fun s : ℝ ↦ coordIterDeriv k l W (mapz z + s • EuclideanSpace.single k 1))
        ((h k)⁻¹ * 0) := by
      rw [mul_zero]
      exact hW.differentiableAt hl (mapz z)
    exact hcomp.comp 0 (differentiableAt_id.const_mul (h k)⁻¹)
  · have hfun : coordIterDeriv k l (fun x ↦ L * A * W (mapz x)) =
        fun z ↦ L * A * (h k)⁻¹ ^ l * coordIterDeriv k l W (mapz z) := by
      ext z; exact coordIterDeriv_comp_anisotropicScale_shift k l W (L * A) h z₀ z
    rw [hfun]
    exact continuous_const.mul ((hW.continuous_coordIterDeriv hl).comp hmapz_cont)
  · rw [coordIterDeriv_comp_anisotropicScale_shift k l W (L * A) h z₀ z]
    have hA_pos : 0 ≤ A := (Real.rpow_pos_of_pos hδ0 a).le
    have hk_pos : 0 ≤ (h k)⁻¹ ^ l := pow_nonneg (inv_nonneg.mpr (hh_pos k).le) l
    have hexp_eq : A * (h k)⁻¹ ^ l = δ ^ ((a / β k) * (β k - l)) := by
      have hhk : (h k)⁻¹ ^ l = δ ^ (-(a / β k) * l) := by
        simp only [h]
        rw [← Real.rpow_natCast, ← Real.rpow_neg hδ0.le, ← Real.rpow_mul hδ0.le]
      rw [hhk, ← Real.rpow_add hδ0]
      congr 1
      field_simp [(hβ k).ne']
      ring
    have hexp_nonneg : 0 ≤ (a / β k) * (β k - l) := by
      have hl_lt : (l : ℝ) < β k := (Real.le_strictFloorNat_iff (hβ k)).mp hl
      exact mul_nonneg (div_nonneg ha.le (hβ k).le) (sub_nonneg.mpr hl_lt.le)
    have hδ_le : A * (h k)⁻¹ ^ l ≤ 1 := by
      rw [hexp_eq]
      exact Real.rpow_le_one hδ0.le hδ1 hexp_nonneg
    calc |L * A * (h k)⁻¹ ^ l * coordIterDeriv k l W (mapz z)|
        = L * (A * (h k)⁻¹ ^ l) * |coordIterDeriv k l W (mapz z)| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hL.le hA_pos) hk_pos)]; ring
      _ ≤ L * (A * (h k)⁻¹ ^ l) * 1 := by
          gcongr; exact hW.abs_coordIterDeriv_le hl (mapz z)
      _ = L * (A * (h k)⁻¹ ^ l) := mul_one _
      _ ≤ L := mul_le_of_le_one_right hL.le hδ_le
  · rw [coordIterDeriv_comp_anisotropicScale_shift k _ W (L * A) h z₀,
      coordIterDeriv_comp_anisotropicScale_shift k _ W (L * A) h z₀]
    have hmap_add : (WithLp.toLp 2 fun i ↦
        ((z + τ • EuclideanSpace.single k (1 : ℝ)).ofLp i - z₀.ofLp i) / h i) =
        mapz z + (τ / h k) • EuclideanSpace.single k 1 := by
      ext i
      simp only [mapz, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply]
      split_ifs with hik
      · subst hik; ring
      · ring
    dsimp only at hmap_add ⊢
    rw [hmap_add, ← mul_sub, abs_mul]
    have hpref_nonneg : 0 ≤ L * A * (h k)⁻¹ ^ (Real.strictFloorNat (β k)) := by positivity
    rw [abs_of_nonneg hpref_nonneg]
    have hWbound := hW.holder_coordIterDeriv k (mapz z) (τ / h k)
    have hα_nonneg : 0 ≤ β k - Real.strictFloorNat (β k) :=
      (Real.sub_strictFloorNat_pos (hβ k)).le
    have hdiv_rpow : |τ / h k| ^ (β k - Real.strictFloorNat (β k)) =
        (h k)⁻¹ ^ (β k - Real.strictFloorNat (β k)) * |τ| ^ (β k - Real.strictFloorNat (β k)) := by
      rw [abs_div, abs_of_pos (hh_pos k), div_eq_mul_inv, mul_comm,
        Real.mul_rpow (inv_nonneg.mpr (hh_pos k).le) (abs_nonneg τ)]
    have hcancel : A * (h k)⁻¹ ^ (Real.strictFloorNat (β k)) *
        (h k)⁻¹ ^ (β k - Real.strictFloorNat (β k)) = 1 := by
      have hl1 : (h k)⁻¹ ^ (Real.strictFloorNat (β k)) =
          (h k)⁻¹ ^ ((Real.strictFloorNat (β k) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      rw [mul_assoc, hl1, ← Real.rpow_add (inv_pos.mpr (hh_pos k)), add_sub_cancel]
      simp only [h]
      rw [← Real.rpow_neg hδ0.le, ← Real.rpow_mul hδ0.le, ← Real.rpow_add hδ0]
      have hexp0 : a + -(a / β k) * β k = 0 := by field_simp [(hβ k).ne']; ring
      rw [hexp0, Real.rpow_zero]
    calc L * A * (h k)⁻¹ ^ (Real.strictFloorNat (β k)) *
          |coordIterDeriv k (Real.strictFloorNat (β k)) W
              (mapz z + (τ / h k) • EuclideanSpace.single k 1) -
            coordIterDeriv k (Real.strictFloorNat (β k)) W (mapz z)|
        ≤ L * A * (h k)⁻¹ ^ (Real.strictFloorNat (β k)) *
            (1 * |τ / h k| ^ (β k - Real.strictFloorNat (β k))) := by
          gcongr
      _ = L * (A * (h k)⁻¹ ^ (Real.strictFloorNat (β k)) *
            (h k)⁻¹ ^ (β k - Real.strictFloorNat (β k))) *
            |τ| ^ (β k - Real.strictFloorNat (β k)) := by
          rw [one_mul, hdiv_rpow]; ring
      _ = L * |τ| ^ (β k - Real.strictFloorNat (β k)) := by rw [hcancel, mul_one]

end IsAnisotropicHolderDefs

/-! ### 4. Smooth tensor-product bump functions in `anisotropicHolderClass β 1` -/

section ProductBump

variable {m : ℕ}

private lemma differentiableAt_prod_fin {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (k : Fin m)
    (l : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ (fun t : ℝ ↦
      coordIterDeriv k l (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ i : Fin m, w (x i))
        (z + t • EuclideanSpace.single k 1)) 0 := by
  have hcont : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ ∏ i : Fin m, w ((z + t • EuclideanSpace.single k (1 : ℝ)).ofLp i)) :=
    contDiff_prod fun i _ ↦ hw.comp <| by
      have hline : (fun t : ℝ ↦ (z + t • EuclideanSpace.single k (1 : ℝ)).ofLp i) =
          fun t : ℝ ↦ z.ofLp i + t * (EuclideanSpace.single k (1 : ℝ)).ofLp i := by
        ext t; simp
      rw [hline]
      exact contDiff_const.add (contDiff_id.mul contDiff_const)
  have hfun : (fun t : ℝ ↦
      coordIterDeriv k l (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ i : Fin m, w (x i))
        (z + t • EuclideanSpace.single k 1)) =
      iteratedDeriv l
        (fun t : ℝ ↦ ∏ i : Fin m, w ((z + t • EuclideanSpace.single k (1 : ℝ)).ofLp i)) := by
    ext t; exact coordIterDeriv_add_smul_single k l _ z t
  rw [hfun, iteratedDeriv_eq_iterate]
  have h1 : ContDiff ℝ (1 : ℕ)
      (deriv^[l] fun t : ℝ ↦ ∏ i : Fin m, w ((z + t • EuclideanSpace.single k (1 : ℝ)).ofLp i)) :=
    (hcont.of_le (mod_cast le_top)).iterate_deriv' 1 l
  exact h1.differentiable (by simp) 0

private lemma coordIterDeriv_prod_fin {w : ℝ → ℝ} (k : Fin m)
    (l : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    coordIterDeriv k l (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ i : Fin m, w (x i)) z =
      iteratedDeriv l w (z k) * ∏ i ∈ Finset.univ.erase k, w (z i) := by
  rw [coordIterDeriv_def]
  have hsplit :
      (fun t : ℝ ↦ ∏ i : Fin m, w ((z + t • EuclideanSpace.single k (1 : ℝ)).ofLp i)) =
        fun t : ℝ ↦ w (z k + t) * ∏ i ∈ Finset.univ.erase k, w (z i) := by
    ext t
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ w ((z + t • EuclideanSpace.single k (1 : ℝ)).ofLp i)) (Finset.mem_univ k)]
    congr 1
    · simp [EuclideanSpace.single]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      simp [EuclideanSpace.single, hik]
  rw [hsplit, iteratedDeriv_mul_const_field]
  have hadd : iteratedDeriv l (fun t : ℝ ↦ w (z k + t)) 0 = iteratedDeriv l w (z k) := by
    have h1 := congrFun (iteratedDeriv_comp_const_add l w (z k)) 0
    rw [add_zero] at h1
    exact h1
  rw [hadd]

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (l : ℕ) :
    HasCompactSupport (iteratedDeriv l f) := by
  induction l with
  | zero => simpa using hf
  | succ l ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Smooth tensor-product bump function construction in $\mathbb{H}_m(\boldsymbol{\beta}, 1)$:
given a smooth compactly supported bump function `w : ContDiffBump (0 : ℝ)` and smoothness vector
`β : Fin m → ℝ` with `∀ k, 0 < β k`, there exists a scaling constant `c_w > 0` such that
`W z := c_w * ∏ k, w (z k)` is infinitely differentiable (`ContDiff ℝ (⊤ : ℕ∞) W`), satisfies
`W 0 = c_w > 0`, and belongs to `anisotropicHolderClass β 1`. -/
theorem exists_pos_product_bump_isAnisotropicHolder (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k)
    (w : ContDiffBump (0 : ℝ)) :
    ∃ c_w > 0,
      let W : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ c_w * ∏ k : Fin m, (⇑w) (z k)
      ContDiff ℝ (⊤ : ℕ∞) W ∧ IsAnisotropicHolder β 1 W := by
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) (w : ℝ → ℝ) := w.contDiff (n := ⊤)
  have hbdd : ∀ l : ℕ, ∃ M > 0, ∀ u : ℝ, |iteratedDeriv l (w : ℝ → ℝ) u| ≤ M := fun l ↦ by
    have hcont : Continuous (iteratedDeriv l (w : ℝ → ℝ)) :=
      hw_smooth.continuous_iteratedDeriv l (mod_cast le_top)
    have hcs : HasCompactSupport (iteratedDeriv l (w : ℝ → ℝ)) :=
      hasCompactSupport_iteratedDeriv w.hasCompactSupport l
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcont
    exact ⟨max C 1, by positivity, fun u ↦ (hC u).trans (le_max_left C 1)⟩
  have hfin_bound : ∃ M ≥ 1, ∀ (k : Fin m) (l : ℕ), l ≤ Real.strictFloorNat (β k) + 1 →
      ∀ u : ℝ, |iteratedDeriv l (w : ℝ → ℝ) u| ≤ M := by
    classical
    let N : ℕ := Finset.univ.sup (fun k : Fin m ↦ Real.strictFloorNat (β k) + 1)
    choose B hB_pos hB using hbdd
    refine ⟨max 1 (∑ l ∈ Finset.range (N + 1), B l), le_max_left _ _, fun k l hl u ↦ ?_⟩
    have hleN : Real.strictFloorNat (β k) + 1 ≤ N :=
      Finset.le_sup (f := fun k : Fin m ↦ Real.strictFloorNat (β k) + 1) (Finset.mem_univ k)
    have hlN : l ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hleN))
    calc |iteratedDeriv l (w : ℝ → ℝ) u| ≤ B l := hB l u
      _ ≤ ∑ j ∈ Finset.range (N + 1), B j :=
          Finset.single_le_sum (fun j _ ↦ (hB_pos j).le) hlN
      _ ≤ max 1 (∑ j ∈ Finset.range (N + 1), B j) := le_max_right _ _
  obtain ⟨M, hM1, hM⟩ := hfin_bound
  have hMpos : 0 < M := by positivity
  let c_w : ℝ := (2 * M)⁻¹
  have hcw_pos : 0 < c_w := by positivity
  refine ⟨c_w, hcw_pos, ?_, ?_⟩
  · refine contDiff_const.mul (contDiff_prod fun k _ ↦ ?_)
    exact hw_smooth.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff)
  · intro k
    have hprod_le_one : ∀ z : EuclideanSpace ℝ (Fin m),
        |∏ i ∈ Finset.univ.erase k, w (z i)| ≤ 1 := fun z ↦ by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ w.nonneg)]
      exact Finset.prod_le_one₀ (fun i _ ↦ w.nonneg) (fun i _ ↦ w.le_one)
    have hcont_prod : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∏ i ∈ Finset.univ.erase k, w (z i)) := by
      have hc := w.continuous
      fun_prop
    refine ⟨fun l _ z ↦ ?_, fun l _ ↦ ?_, fun l hl z ↦ ?_, fun z τ ↦ ?_⟩
    · have hfun : (fun t : ℝ ↦ coordIterDeriv k l
          (fun x ↦ c_w * ∏ i : Fin m, w (x i)) (z + t • EuclideanSpace.single k 1)) =
          fun t : ℝ ↦ c_w * coordIterDeriv k l
            (fun x ↦ ∏ i : Fin m, w (x i))
            (z + t • EuclideanSpace.single k 1) := by
        ext t; exact coordIterDeriv_const_mul k l c_w _ _
      rw [hfun]
      exact (differentiableAt_prod_fin hw_smooth k l z).const_mul c_w
    · have hfun : coordIterDeriv k l (fun x ↦ c_w * ∏ i : Fin m, w (x i)) =
          fun z ↦ c_w * (iteratedDeriv l w (z k) * ∏ i ∈ Finset.univ.erase k, w (z i)) := by
        ext z; rw [coordIterDeriv_const_mul, coordIterDeriv_prod_fin]
      rw [hfun]
      have hlcont : Continuous (iteratedDeriv l (w : ℝ → ℝ)) :=
        hw_smooth.continuous_iteratedDeriv l (mod_cast le_top)
      exact continuous_const.mul
        ((hlcont.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k)).mul hcont_prod)
    · rw [coordIterDeriv_const_mul, coordIterDeriv_prod_fin, abs_mul, abs_mul,
        abs_of_pos hcw_pos]
      have hderiv_le : |iteratedDeriv l (w : ℝ → ℝ) (z k)| ≤ M :=
        hM k l (hl.trans (Nat.le_succ _)) (z k)
      calc c_w * (|iteratedDeriv l (w : ℝ → ℝ) (z k)| * |∏ i ∈ Finset.univ.erase k, w (z i)|)
          ≤ c_w * (M * 1) := by gcongr; exact hprod_le_one z
        _ = 1 / 2 := by simp only [c_w]; field_simp [hMpos.ne']
        _ ≤ 1 := by norm_num
    · set lk := Real.strictFloorNat (β k)
      set αk := β k - lk
      have hα_pos : 0 < αk := Real.sub_strictFloorNat_pos (hβ k)
      have hα_le1 : αk ≤ 1 := Real.sub_strictFloorNat_le_one (hβ k)
      rw [coordIterDeriv_const_mul, coordIterDeriv_const_mul, ← mul_sub, abs_mul,
        abs_of_pos hcw_pos, coordIterDeriv_prod_fin, coordIterDeriv_prod_fin]
      have hsame_prod : (∏ i ∈ Finset.univ.erase k,
          w ((z + τ • EuclideanSpace.single k (1 : ℝ)).ofLp i)) =
          ∏ i ∈ Finset.univ.erase k, w (z i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          simp [EuclideanSpace.single, hik]
      have hcoordk : (z + τ • EuclideanSpace.single k (1 : ℝ)).ofLp k = z k + τ := by
        simp [EuclideanSpace.single]
      rw [hsame_prod, hcoordk, ← sub_mul, abs_mul]
      have hdiff_le : |iteratedDeriv lk (w : ℝ → ℝ) (z k + τ) -
          iteratedDeriv lk (w : ℝ → ℝ) (z k)| ≤ 2 * M * |τ| ^ αk := by
        rcases le_or_gt |τ| 1 with hτ1 | hτ1
        · have hdiff1 : ∀ u : ℝ, HasDerivAt (iteratedDeriv lk (w : ℝ → ℝ))
              (iteratedDeriv (lk + 1) (w : ℝ → ℝ) u) u := fun u ↦ by
            rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
            have h1 : ContDiff ℝ (1 : ℕ) (deriv^[lk] (w : ℝ → ℝ)) :=
              (hw_smooth.of_le (mod_cast le_top)).iterate_deriv' 1 lk
            exact (h1.differentiable (by simp) u).hasDerivAt
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := iteratedDeriv lk (w : ℝ → ℝ)) (f' := iteratedDeriv (lk + 1) (w : ℝ → ℝ))
            (s := Set.univ) (x := z k) (y := z k + τ)
            (fun u _ ↦ (hdiff1 u).hasDerivWithinAt)
            (fun u _ ↦ by simpa [Real.norm_eq_abs] using hM k (lk + 1) le_rfl u)
            convex_univ (Set.mem_univ _) (Set.mem_univ _)
          simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
          have hpow : |τ| ≤ |τ| ^ αk := by
            rcases (abs_nonneg τ).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hα_pos.ne']
            · calc |τ| = |τ| ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ |τ| ^ αk := Real.rpow_le_rpow_of_exponent_ge hpos hτ1 hα_le1
          calc |iteratedDeriv lk (w : ℝ → ℝ) (z k + τ) - iteratedDeriv lk (w : ℝ → ℝ) (z k)|
              ≤ M * |τ| := hmvt
            _ ≤ M * |τ| ^ αk := mul_le_mul_of_nonneg_left hpow hMpos.le
            _ ≤ 2 * M * |τ| ^ αk := by
              nlinarith [Real.rpow_nonneg (abs_nonneg τ) αk, hMpos]
        · have h1_le : 1 ≤ |τ| ^ αk := Real.one_le_rpow hτ1.le hα_pos.le
          calc |iteratedDeriv lk (w : ℝ → ℝ) (z k + τ) - iteratedDeriv lk (w : ℝ → ℝ) (z k)|
              ≤ |iteratedDeriv lk (w : ℝ → ℝ) (z k + τ)| +
                  |iteratedDeriv lk (w : ℝ → ℝ) (z k)| := abs_sub _ _
            _ ≤ M + M := add_le_add (hM k lk (Nat.le_succ _) _) (hM k lk (Nat.le_succ _) _)
            _ = 2 * M * 1 := by ring
            _ ≤ 2 * M * |τ| ^ αk := by gcongr
      calc c_w * (|iteratedDeriv lk (w : ℝ → ℝ) (z k + τ) -
              iteratedDeriv lk (w : ℝ → ℝ) (z k)| *
            |∏ i ∈ Finset.univ.erase k, w (z i)|)
          ≤ c_w * (2 * M * |τ| ^ αk * 1) := by gcongr; exact hprod_le_one z
        _ = 1 * |τ| ^ αk := by simp only [c_w]; field_simp [hMpos.ne']

end ProductBump

/-! ### 5. Isotropic case `0 < β ≤ 1` and Euclidean/orthogonal-group Hölder regularity -/

section IsotropicLeOne

/-- When $\beta \le 1$ and $g \in \mathbb{H}_m(\beta, L)$, telescoping coordinatewise along
the canonical basis yields $|g(z + u) - g(z)| \le L \sum_{k=0}^{m-1} |u_k|^\beta$. -/
theorem IsAnisotropicHolder.abs_sub_le_sum_rpow {m : ℕ} {β L : ℝ} (hβ1 : β ≤ 1)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsAnisotropicHolder (fun _ ↦ β) L g)
    (z u : EuclideanSpace ℝ (Fin m)) :
    |g (z + u) - g z| ≤ L * ∑ k : Fin m, |u k| ^ β := by
  have hfloor : Real.strictFloorNat β = 0 := Real.strictFloorNat_eq_zero_iff.mpr hβ1
  have hstep : ∀ (n : ℕ) (hn : n ≤ m),
      |g (z + ∑ k : Fin m with k.val < n, u k • EuclideanSpace.single k 1) - g z| ≤
        L * ∑ k : Fin m with k.val < n, |u k| ^ β := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, sub_self,
        abs_zero, mul_zero, le_refl]
    | succ n ih =>
      intro hn
      have hn_lt : n < m := hn
      let k₀ : Fin m := ⟨n, hn_lt⟩
      have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin m ↦ k.val < n) := by simp [k₀]
      have hfilter : Finset.univ.filter (fun k : Fin m ↦ k.val < n + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin m ↦ k.val < n)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]
        omega
      rw [hfilter, Finset.sum_insert hk₀_not, Finset.sum_insert hk₀_not, mul_add]
      let S : EuclideanSpace ℝ (Fin m) :=
        ∑ k : Fin m with k.val < n, u k • EuclideanSpace.single k 1
      have hinc : |g (z + (u k₀ • EuclideanSpace.single k₀ 1 + S)) - g (z + S)| ≤
          L * |u k₀| ^ β := by
        rw [add_comm (u k₀ • EuclideanSpace.single k₀ 1) S, ← add_assoc]
        have hh := hg.holder_coordIterDeriv k₀ (z + S) (u k₀)
        simpa [hfloor] using hh
      have htri : |g (z + (u k₀ • EuclideanSpace.single k₀ 1 + S)) - g z| ≤
          |g (z + (u k₀ • EuclideanSpace.single k₀ 1 + S)) - g (z + S)| + |g (z + S) - g z| :=
        abs_sub_le _ _ _
      linarith [ih (Nat.le_of_lt hn_lt)]
  have hfull : (∑ k : Fin m with k.val < m, u k • EuclideanSpace.single k 1) = u := by
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ k.val < m) = Finset.univ := by
      ext k; simp
    rw [hfilt]
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsum_full : (∑ k : Fin m with k.val < m, |u k| ^ β) = ∑ k : Fin m, |u k| ^ β := by
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ k.val < m) = Finset.univ := by
      ext k; simp
    rw [hfilt]
  have hfinal := hstep m le_rfl
  rwa [hfull, hsum_full] at hfinal

/-- Jensen / Hölder coordinate power bound on `EuclideanSpace ℝ (Fin m)` for $0 < \beta \le 2$ and
$1 \le m$: $\sum_{k=0}^{m-1} |u_k|^\beta \le m^{1 - \beta/2} \|u\|^\beta$. -/
theorem sum_abs_rpow_le_card_rpow_mul_norm {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ0 : 0 < β) (hβ2 : β ≤ 2) (u : EuclideanSpace ℝ (Fin m)) :
    ∑ k : Fin m, |u k| ^ β ≤ (m : ℝ) ^ (1 - β / 2) * ‖u‖ ^ β := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp : 1 ≤ 2 / β := (one_le_div hβ0).mpr hβ2
  have hw : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (m : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw_sum : ∑ _k : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp [Finset.card_univ, hmpos.ne']
  have hz : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ |u k| ^ β := fun k _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ ↦ (m : ℝ)⁻¹) (fun k ↦ |u k| ^ β) hw hw_sum hz hp
  have hrhs_eq : ∑ k : Fin m, (m : ℝ)⁻¹ * (|u k| ^ β) ^ (2 / β) = (m : ℝ)⁻¹ * ‖u‖ ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hβ0.ne', Real.rpow_two, sq_abs]
  rw [← Finset.mul_sum, hrhs_eq] at hjensen
  have hmean_nonneg : 0 ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, |u k| ^ β := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmean_nonneg _) hjensen
    (by positivity : 0 ≤ β / 2)
  have hexp1 : (2 / β) * (β / 2) = 1 := by field_simp [hβ0.ne']
  rw [← Real.rpow_mul hmean_nonneg, hexp1, Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hmpos.le) (sq_nonneg _),
    ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u),
    show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring] at hpow
  have hmul : ∑ k : Fin m, |u k| ^ β ≤ (m : ℝ) * ((m : ℝ)⁻¹ ^ (β / 2) * ‖u‖ ^ β) := by
    calc ∑ k : Fin m, |u k| ^ β
        = (m : ℝ) * ((m : ℝ)⁻¹ * ∑ k : Fin m, |u k| ^ β) := by
          rw [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
      _ ≤ (m : ℝ) * ((m : ℝ)⁻¹ ^ (β / 2) * ‖u‖ ^ β) := mul_le_mul_of_nonneg_left hpow hmpos.le
  have hm_pow : (m : ℝ) * (m : ℝ)⁻¹ ^ (β / 2) = (m : ℝ) ^ (1 - β / 2) := by
    rw [Real.inv_rpow hmpos.le, ← Real.rpow_neg hmpos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add hmpos, ← sub_eq_add_neg]
  rwa [← mul_assoc, hm_pow] at hmul

/-- For $1 \le m$, $0 < \beta \le 1$, and $g \in \mathbb{H}_m(\beta, L)$,
$|g(z + u) - g(z)| \le m^{1 - \beta/2} L \|u\|^\beta$. -/
theorem IsAnisotropicHolder.abs_sub_le_rpow_norm_of_le_one {m : ℕ} (hm : 1 ≤ m) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : IsAnisotropicHolder (fun _ ↦ β) L g) (hL : 0 ≤ L) (z u : EuclideanSpace ℝ (Fin m)) :
    |g (z + u) - g z| ≤ (m : ℝ) ^ (1 - β / 2) * L * ‖u‖ ^ β := by
  calc |g (z + u) - g z|
      ≤ L * ∑ k : Fin m, |u k| ^ β := hg.abs_sub_le_sum_rpow hβ1 z u
    _ ≤ L * ((m : ℝ) ^ (1 - β / 2) * ‖u‖ ^ β) :=
        mul_le_mul_of_nonneg_left (sum_abs_rpow_le_card_rpow_mul_norm hm hβ0 (by linarith) u) hL
    _ = (m : ℝ) ^ (1 - β / 2) * L * ‖u‖ ^ β := by ring

/-- For $1 \le m$, $0 < \beta \le 1$, $L > 0$, $f \in \mathbb{H}_m(\beta, L)$, and an orthogonal
matrix $\Theta \in O(m)$, the composition $F(x) = f(\Theta x)$ lies in
$\mathbb{H}_m(\beta, m^{1 - \beta/2} L)$. -/
theorem IsAnisotropicHolder.comp_orthogonalGroup_of_le_one {m : ℕ} (hm : 1 ≤ m) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsAnisotropicHolder (fun _ ↦ β) L f)
    {Θ : Matrix (Fin m) (Fin m) ℝ} (hΘ : Θ ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    IsAnisotropicHolder (fun _ ↦ β) ((m : ℝ) ^ (1 - β / 2) * L)
      (fun x ↦ f (Matrix.toEuclideanLin Θ x)) := by
  have : NeZero m := ⟨by omega⟩
  have hfloor : Real.strictFloorNat β = 0 := Real.strictFloorNat_eq_zero_iff.mpr hβ1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 - β / 2) :=
    Real.one_le_rpow (by exact_mod_cast hm) (by linarith)
  have hΘtΘ : Θ.transpose * Θ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hΘ
  have hnorm_isom : ∀ v : EuclideanSpace ℝ (Fin m), ‖Matrix.toEuclideanLin Θ v‖ = ‖v‖ := by
    intro v
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have happly : ∀ i, (Matrix.toEuclideanLin Θ v).ofLp i = (Θ.mulVec v.ofLp) i := fun _ ↦ rfl
    simp_rw [happly]
    have hdot : ∑ i : Fin m, (Θ.mulVec v.ofLp) i ^ 2 =
        dotProduct (Θ.mulVec v.ofLp) (Θ.mulVec v.ofLp) := by
      simp [dotProduct, sq]
    have hvdot : ∑ i : Fin m, (v.ofLp i) ^ 2 = dotProduct v.ofLp v.ofLp := by
      simp [dotProduct, sq]
    rw [hdot, hvdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hΘtΘ, Matrix.one_mulVec]
  intro k
  refine ⟨fun l hl _ ↦ ?_, fun l hl ↦ ?_, fun l hl x ↦ ?_, fun x τ ↦ ?_⟩
  · exfalso; rw [hfloor] at hl; exact Nat.not_lt_zero l hl
  · have hl0 : l = 0 := by rw [hfloor] at hl; exact Nat.le_zero.mp hl
    subst hl0
    have hfun : coordIterDeriv k 0 (fun x ↦ f (Matrix.toEuclideanLin Θ x)) =
        fun x ↦ f (Matrix.toEuclideanLin Θ x) := by
      ext x; simp
    rw [hfun]
    exact hf.continuous.comp (LinearMap.continuous_of_finiteDimensional _)
  · have hl0 : l = 0 := by rw [hfloor] at hl; exact Nat.le_zero.mp hl
    subst hl0
    rw [coordIterDeriv_zero]
    exact (hf.abs_le _).trans (le_mul_of_one_le_left hL.le hm_ge1)
  · rw [hfloor, coordIterDeriv_zero, coordIterDeriv_zero, map_add, map_smul]
    have hstep := hf.abs_sub_le_rpow_norm_of_le_one hm hβ0 hβ1 hL.le
      (Matrix.toEuclideanLin Θ x) (τ • Matrix.toEuclideanLin Θ (EuclideanSpace.single k 1))
    have hnorm_u : ‖τ • Matrix.toEuclideanLin Θ (EuclideanSpace.single k 1)‖ = |τ| := by
      rw [norm_smul, Real.norm_eq_abs, hnorm_isom, EuclideanSpace.single,
        PiLp.norm_single, norm_one, mul_one]
    rw [hnorm_u] at hstep
    simpa [sub_zero] using hstep

end IsotropicLeOne

/-! ### 6. Non-vacuity and anisotropic separation witnesses on `ℝ²` -/

section Witnesses

/-- Concrete anisotropic profile on $\mathbb{R}^2$: $g(x_0, x_1) = \min(|x_0|^{1/2}, 1) \cdot
\sin(x_1)$ belongs to $\mathbb{H}_2((1/2, 2), 2)$. -/
noncomputable def anisotropicSplitWitness (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (|z 0| ^ (1 / 2 : ℝ)) 1 * Real.sin (z 1)

/-- Positive witness: `anisotropicSplitWitness` lies in $\mathbb{H}_2((1/2, 2), 2)$. -/
theorem isAnisotropicHolder_anisotropicSplitWitness :
    IsAnisotropicHolder (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 2) 2
      anisotropicSplitWitness := by
  have hmin_nn : ∀ u : ℝ, 0 ≤ min (|u| ^ (1 / 2 : ℝ)) 1 := fun u ↦
    le_min (Real.rpow_nonneg (abs_nonneg u) _) zero_le_one
  have hmin_le1 : ∀ u : ℝ, min (|u| ^ (1 / 2 : ℝ)) 1 ≤ 1 := fun _ ↦ min_le_right _ _
  have hmin_abs : ∀ u : ℝ, |min (|u| ^ (1 / 2 : ℝ)) 1| ≤ 1 := fun u ↦
    abs_le.mpr ⟨by linarith [hmin_nn u], hmin_le1 u⟩
  have hmin_lip : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb),
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
      linarith
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
      exact abs_nonneg _
  have hrpow_holder : ∀ u τ : ℝ,
      |(|u + τ| ^ (1 / 2 : ℝ)) - |u| ^ (1 / 2 : ℝ)| ≤ |τ| ^ (1 / 2 : ℝ) := fun u τ ↦ by
    have hsub : ∀ x y : ℝ, |x + y| ^ (1 / 2 : ℝ) ≤ |x| ^ (1 / 2 : ℝ) + |y| ^ (1 / 2 : ℝ) :=
      fun x y ↦ (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) (by norm_num)).trans
        (Real.rpow_add_le_add_rpow (abs_nonneg x) (abs_nonneg y) (by norm_num) (by norm_num))
    have h1 := hsub u τ
    have h2 : |u| ^ (1 / 2 : ℝ) ≤ |u + τ| ^ (1 / 2 : ℝ) + |τ| ^ (1 / 2 : ℝ) := by
      simpa [add_sub_cancel_right, abs_neg] using hsub (u + τ) (-τ)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmin_holder : ∀ u τ : ℝ,
      |min (|u + τ| ^ (1 / 2 : ℝ)) 1 - min (|u| ^ (1 / 2 : ℝ)) 1| ≤ |τ| ^ (1 / 2 : ℝ) :=
    fun u τ ↦ (hmin_lip _ _).trans (hrpow_holder u τ)
  have hcont_w : Continuous anisotropicSplitWitness :=
    (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).min continuous_const).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul
      (Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hcoord_zero : coordIterDeriv (m := 2) 0 0 anisotropicSplitWitness =
      anisotropicSplitWitness := by
    ext z; simp
  have hcoord_one0 : coordIterDeriv (m := 2) 1 0 anisotropicSplitWitness =
      anisotropicSplitWitness := by
    ext z; simp
  have hcoord_one1 : coordIterDeriv (m := 2) 1 1 anisotropicSplitWitness =
      fun z ↦ min (|z 0| ^ (1 / 2 : ℝ)) 1 * Real.cos (z 1) := by
    ext z
    rw [coordIterDeriv_def, iteratedDeriv_one]
    have harg : (fun t : ℝ ↦ anisotropicSplitWitness (z + t • EuclideanSpace.single 1 1)) =
        fun t : ℝ ↦ min (|z 0| ^ (1 / 2 : ℝ)) 1 * Real.sin (z 1 + t) := by
      ext t; simp [anisotropicSplitWitness, EuclideanSpace.single]
    rw [harg]
    have hsin := (Real.hasDerivAt_sin (z 1 + 0)).comp 0 ((hasDerivAt_id 0).const_add (z 1))
    have hd := hsin.const_mul (min (|z 0| ^ (1 / 2 : ℝ)) 1)
    simpa [Function.comp_def, add_zero, mul_one] using hd.deriv
  intro k
  fin_cases k
  · have hfl : Real.strictFloorNat (1 / 2 : ℝ) = 0 :=
      Real.strictFloorNat_eq_zero_iff.mpr (by norm_num)
    simp only [Fin.zero_eta, ↓reduceIte, hfl]
    refine ⟨fun l hl _ ↦ (Nat.not_lt_zero l hl).elim, fun l hl ↦ ?_, fun l hl z ↦ ?_,
      fun z τ ↦ ?_⟩
    · cases Nat.le_zero.mp hl
      rwa [hcoord_zero]
    · cases Nat.le_zero.mp hl
      rw [coordIterDeriv_zero, anisotropicSplitWitness, abs_mul]
      calc |min (|z 0| ^ (1 / 2 : ℝ)) 1| * |Real.sin (z 1)| ≤ 1 * 1 :=
            mul_le_mul (hmin_abs _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ ≤ 2 := by norm_num
    · rw [coordIterDeriv_zero, coordIterDeriv_zero]
      rw [Nat.cast_zero, sub_zero, anisotropicSplitWitness, anisotropicSplitWitness]
      have h0 : (z + τ • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 = z 0 + τ := by
        simp [EuclideanSpace.single]
      have h1 : (z + τ • EuclideanSpace.single 0 (1 : ℝ)).ofLp 1 = z 1 := by
        simp [EuclideanSpace.single]
      rw [h0, h1, ← sub_mul, abs_mul]
      calc |min (|z 0 + τ| ^ (1 / 2 : ℝ)) 1 - min (|z 0| ^ (1 / 2 : ℝ)) 1| * |Real.sin (z 1)|
          ≤ |τ| ^ (1 / 2 : ℝ) * 1 := mul_le_mul (hmin_holder _ _) (Real.abs_sin_le_one _)
            (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ 2 * |τ| ^ (1 / 2 : ℝ) := by linarith [Real.rpow_nonneg (abs_nonneg τ) (1 / 2 : ℝ)]
  · have hfl : Real.strictFloorNat (2 : ℝ) = 1 := by simp [Real.strictFloorNat_def]
    have hif : (if (1 : Fin 2) = 0 then (1 / 2 : ℝ) else 2) = 2 := ite_eq_right_iff.mpr (by decide)
    simp only [Fin.mk_one, Fin.isValue, hif, hfl]
    refine ⟨fun l hl z ↦ ?_, fun l hl ↦ ?_, fun l hl z ↦ ?_, fun z τ ↦ ?_⟩
    · cases Nat.lt_one_iff.mp hl
      have harg : (fun t : ℝ ↦ coordIterDeriv (m := 2) 1 0 anisotropicSplitWitness
          (z + t • EuclideanSpace.single 1 1)) =
          fun t : ℝ ↦ min (|z 0| ^ (1 / 2 : ℝ)) 1 * Real.sin (z 1 + t) := by
        ext t; simp [anisotropicSplitWitness, EuclideanSpace.single]
      rw [harg]
      exact ((Real.differentiableAt_sin).comp 0 (differentiableAt_id.const_add (z 1))).const_mul _
    · rcases Nat.le_add_one_iff.mp hl with h0 | rfl
      · cases Nat.le_zero.mp h0; rwa [hcoord_one0]
      · rw [hcoord_one1]
        exact (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).min
          continuous_const).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul
          (Real.continuous_cos.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    · rcases Nat.le_add_one_iff.mp hl with h0 | rfl
      · cases Nat.le_zero.mp h0
        rw [coordIterDeriv_zero, anisotropicSplitWitness, abs_mul]
        calc |min (|z 0| ^ (1 / 2 : ℝ)) 1| * |Real.sin (z 1)| ≤ 1 * 1 :=
              mul_le_mul (hmin_abs _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
          _ ≤ 2 := by norm_num
      · rw [hcoord_one1, abs_mul]
        calc |min (|z 0| ^ (1 / 2 : ℝ)) 1| * |Real.cos (z 1)| ≤ 1 * 1 :=
              mul_le_mul (hmin_abs _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ ≤ 2 := by norm_num
    · rw [hcoord_one1]
      dsimp only
      have h0 : (z + τ • EuclideanSpace.single 1 (1 : ℝ)).ofLp 0 = z 0 := by
        simp [EuclideanSpace.single]
      have h1 : (z + τ • EuclideanSpace.single 1 (1 : ℝ)).ofLp 1 = z 1 + τ := by
        simp [EuclideanSpace.single]
      rw [h0, h1, ← mul_sub, abs_mul]
      have hcos_lip : |Real.cos (z 1 + τ) - Real.cos (z 1)| ≤ |τ| := by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.cos) (f' := fun u ↦ -Real.sin u) (s := Set.univ) (x := z 1) (y := z 1 + τ)
          (fun u _ ↦ (Real.hasDerivAt_cos u).hasDerivWithinAt)
          (fun u _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one u)
          convex_univ (Set.mem_univ _) (Set.mem_univ _)
        simpa [Real.norm_eq_abs] using hmvt
      rw [show (2 : ℝ) - ((1 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      calc |min (|z 0| ^ (1 / 2 : ℝ)) 1| * |Real.cos (z 1 + τ) - Real.cos (z 1)|
          ≤ 1 * |τ| := mul_le_mul (hmin_abs _) hcos_lip (abs_nonneg _) zero_le_one
        _ ≤ 2 * |τ| := by linarith [abs_nonneg τ]

/-- Negative separation witness: `anisotropicSplitWitness` does not belong to the isotropic
class $\mathbb{H}_2(2, L)$ for any $L \in \mathbb{R}$, because its zero-th coordinate slice at
$z = (0, \pi / 2)$ fails differentiability at the origin. -/
theorem not_isAnisotropicHolder_anisotropicSplitWitness_isotropic_two (L : ℝ) :
    ¬ IsAnisotropicHolder (fun _ : Fin 2 ↦ (2 : ℝ)) L anisotropicSplitWitness := by
  intro h
  have hfl : Real.strictFloorNat (2 : ℝ) = 1 := by simp [Real.strictFloorNat_def]
  have hd := (h 0).1 0 (by rw [hfl]; exact zero_lt_one) (WithLp.toLp 2 ![0, Real.pi / 2])
  have harg : (fun t : ℝ ↦ coordIterDeriv (m := 2) 0 0 anisotropicSplitWitness
      (WithLp.toLp 2 ![0, Real.pi / 2] + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ min (|t| ^ (1 / 2 : ℝ)) 1 := by
    ext t
    simp [coordIterDeriv_zero, anisotropicSplitWitness, EuclideanSpace.single]
  rw [harg] at hd
  have hlim : Tendsto
      (fun t : ℝ ↦ (min (|t| ^ (1 / 2 : ℝ)) 1 - min (|(0 : ℝ)| ^ (1 / 2 : ℝ)) 1) / t)
      (𝓝[>] 0) (𝓝 (deriv (fun t : ℝ ↦ min (|t| ^ (1 / 2 : ℝ)) 1) 0)) := by
    have hs := hd.hasDerivAt.tendsto_slope_zero_right
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using hs
  have hlim_pos : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ ↦ min (|t| ^ (1 / 2 : ℝ)) 1) 0)) := by
    have hev : (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (min (|t| ^ (1 / 2 : ℝ)) 1 - min (|(0 : ℝ)| ^ (1 / 2 : ℝ)) 1) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hrt : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1.le (by norm_num)
      rw [abs_zero, Real.zero_rpow (by norm_num), min_eq_left zero_le_one, sub_zero,
        abs_of_pos ht0, min_eq_left hrt, ← Real.rpow_sub_one ht0.ne']
      norm_num
    exact hlim.congr' hev.symm
  have htop : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
    have hev : (fun t : ℝ ↦ (t⁻¹) ^ (1 / 2 : ℝ)) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.inv_rpow (le_of_lt ht), ← Real.rpow_neg (le_of_lt ht)]
    exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_inv_nhdsGT_zero).congr' hev
  exact not_tendsto_atTop_of_tendsto_nhds hlim_pos htop

end Witnesses

end EuclideanSpace
