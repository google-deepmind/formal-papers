/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WienerAlgebra

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Banach-Algebra-Valued Discrete $\ell^1(G, B)$ Convolution Algebra

This module constructs `DiscreteConvolution.BanachAddLpOneAlgebra G B`, the discrete
$\ell^1(G, B)$ convolution Banach algebra over an additive group `G` valued in a complex Banach
algebra `B`, together with the scalar Wiener convolution action `convAct` and continuous point
evaluation `banachFourierEval` for $G = \mathbb{Z}$.

## Main declarations

* `DiscreteConvolution.BanachAddLpOneAlgebra`: wrapper around `lp (fun _ : G ↦ B) 1` equipped
  with `NormedRing` and `NormedAlgebra ℂ` convolution structure.
* `DiscreteConvolution.BanachAddLpOneAlgebra.single`, `convAct`, `convActCLM`,
  `convAct_single_sub_single`: point masses and bounded convolution action of `AddLpOneAlgebra ℤ`.
* `DiscreteConvolution.BanachAddLpOneAlgebra.banachFourierEval`,
  `banachFourierEval_convAct`, `continuous_banachFourierEval`: continuous `AlgHom` point evaluation
  on `UnitAddCircle`.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ENNReal

namespace DiscreteConvolution

/-! ### Banach-algebra-valued discrete $\ell^1(G, B)$ convolution algebra -/

/-- The discrete $\ell^1(G, B)$ convolution Banach algebra on an additive group `G` valued in a
complex Banach algebra `B`, wrapping `lp (fun _ : G ↦ B) 1` via `toConv` and `ofConv`. -/
@[ext]
structure BanachAddLpOneAlgebra (G B : Type*) [AddGroup G] [NormedAddCommGroup B] where
  /-- Regard an absolutely summable `B`-valued family on `G` as an element of the algebra. -/
  toConv ::
  /-- The underlying `ℓ¹(G, B)` family. -/
  ofConv : lp (fun _ : G ↦ B) 1

namespace BanachAddLpOneAlgebra

section Basic
variable {G B : Type*} [AddGroup G] [NormedAddCommGroup B]

@[simp] theorem ofConv_toConv (f : lp (fun _ : G ↦ B) 1) : (toConv f).ofConv = f := (rfl)

@[simp] theorem toConv_ofConv (a : BanachAddLpOneAlgebra G B) : toConv a.ofConv = a := (rfl)

variable (G B) in
/-- Equivalence between `BanachAddLpOneAlgebra G B` and `lp (fun _ : G ↦ B) 1`. -/
def equiv : BanachAddLpOneAlgebra G B ≃ lp (fun _ : G ↦ B) 1 :=
  ⟨ofConv, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup (BanachAddLpOneAlgebra G B) := (equiv G B).addCommGroup

variable (G B) in
/-- Additive equivalence between `BanachAddLpOneAlgebra G B` and `lp (fun _ : G ↦ B) 1`. -/
def addEquiv : BanachAddLpOneAlgebra G B ≃+ lp (fun _ : G ↦ B) 1 :=
  { equiv G B with map_add' _ _ := rfl }

instance instModule [NormedSpace ℂ B] : Module ℂ (BanachAddLpOneAlgebra G B) :=
  (addEquiv G B).module ℂ

@[simp] theorem ofConv_zero_apply (g : G) : (0 : BanachAddLpOneAlgebra G B).ofConv g = 0 := (rfl)

@[simp] theorem ofConv_add_apply (a b : BanachAddLpOneAlgebra G B) (g : G) :
    (a + b).ofConv g = a.ofConv g + b.ofConv g := (rfl)

@[simp] theorem ofConv_neg_apply (a : BanachAddLpOneAlgebra G B) (g : G) :
    (-a).ofConv g = -a.ofConv g := (rfl)

@[simp] theorem ofConv_sub_apply (a b : BanachAddLpOneAlgebra G B) (g : G) :
    (a - b).ofConv g = a.ofConv g - b.ofConv g := (rfl)

@[simp] theorem ofConv_smul_apply [NormedSpace ℂ B] (c : ℂ) (a : BanachAddLpOneAlgebra G B)
    (g : G) : (c • a).ofConv g = c • a.ofConv g := (rfl)

variable (G B) in
/-- Complex linear equivalence between `BanachAddLpOneAlgebra G B` and `lp (fun _ : G ↦ B) 1`. -/
def linearEquiv [NormedSpace ℂ B] : BanachAddLpOneAlgebra G B ≃ₗ[ℂ] lp (fun _ : G ↦ B) 1 :=
  { addEquiv G B with map_smul' _ _ := rfl }

instance instNormedAddCommGroup [NormedSpace ℂ B] :
    NormedAddCommGroup (BanachAddLpOneAlgebra G B) :=
  NormedAddCommGroup.induced _ _ (linearEquiv G B : BanachAddLpOneAlgebra G B ≃ₗ[ℂ] _)
    (linearEquiv G B).injective

instance instNormedSpace [NormedSpace ℂ B] : NormedSpace ℂ (BanachAddLpOneAlgebra G B) :=
  NormedSpace.induced ℂ _ _ (linearEquiv G B : BanachAddLpOneAlgebra G B ≃ₗ[ℂ] _)

@[simp] theorem norm_ofConv [NormedSpace ℂ B] (a : BanachAddLpOneAlgebra G B) :
    ‖a.ofConv‖ = ‖a‖ := (rfl)

variable (G B) in
/-- Linear isometric equivalence between `BanachAddLpOneAlgebra G B` and `lp (fun _ : G ↦ B) 1`. -/
def linearIsometryEquiv [NormedSpace ℂ B] :
    BanachAddLpOneAlgebra G B ≃ₗᵢ[ℂ] lp (fun _ : G ↦ B) 1 :=
  { linearEquiv G B with norm_map' := norm_ofConv }

instance instCompleteSpace [NormedSpace ℂ B] [CompleteSpace B] :
    CompleteSpace (BanachAddLpOneAlgebra G B) :=
  (linearIsometryEquiv G B).toIsometryEquiv.completeSpace_iff.2 inferInstance

theorem hasSum_norm [NormedSpace ℂ B] (a : BanachAddLpOneAlgebra G B) :
    HasSum (fun g : G ↦ ‖a.ofConv g‖) ‖a‖ := lp.hasSum_norm_one a.ofConv

theorem tsum_norm_ofConv [NormedSpace ℂ B] (a : BanachAddLpOneAlgebra G B) :
    (∑' g : G, ‖a.ofConv g‖) = ‖a‖ := (hasSum_norm a).tsum_eq

theorem summable_norm_ofConv [NormedSpace ℂ B] (a : BanachAddLpOneAlgebra G B) :
    Summable fun g : G ↦ ‖a.ofConv g‖ := (hasSum_norm a).summable

theorem norm_ofConv_apply_le [NormedSpace ℂ B] (a : BanachAddLpOneAlgebra G B) (g : G) :
    ‖a.ofConv g‖ ≤ ‖a‖ := lp.norm_apply_le_norm one_ne_zero a.ofConv g

/-- The point mass `b δ_g` in `BanachAddLpOneAlgebra G B`. -/
def single (g : G) (b : B) : BanachAddLpOneAlgebra G B :=
  let := Classical.decEq G; toConv (lp.single 1 g b)

theorem single_def [DecidableEq G] (g : G) (b : B) : single g b = toConv (lp.single 1 g b) := by
  ext h; simp only [single, ofConv_toConv, lp.single_apply, Pi.single_apply]; congr 1

@[simp] theorem ofConv_single [DecidableEq G] (g : G) (b : B) :
    (single g b).ofConv = lp.single 1 g b := by rw [single_def, ofConv_toConv]

@[simp] theorem ofConv_single_self (g : G) (b : B) : (single g b).ofConv g = b := by classical simp

theorem ofConv_single_of_ne {g h : G} (b : B) (hne : h ≠ g) : (single g b).ofConv h = 0 := by
  classical rw [ofConv_single, lp.single_apply, Pi.single_eq_of_ne hne]

@[simp] theorem norm_single [NormedSpace ℂ B] (g : G) (b : B) : ‖single g b‖ = ‖b‖ := by
  classical rw [← norm_ofConv, ofConv_single, lp.norm_single zero_lt_one]

theorem smul_single [NormedSpace ℂ B] (c : ℂ) (g : G) (b : B) :
    c • single g b = single g (c • b) := by
  ext h; by_cases hh : h = g <;> simp [hh, ofConv_single_of_ne]

theorem hasSum_single [NormedSpace ℂ B] (a : BanachAddLpOneAlgebra G B) :
    HasSum (fun g : G ↦ single g (a.ofConv g)) a := by
  classical
  let eL : lp (fun _ : G ↦ B) 1 →L[ℂ] BanachAddLpOneAlgebra G B :=
    (linearIsometryEquiv G B).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact ((lp.hasSum_single (p := 1) ENNReal.one_ne_top a.ofConv).mapL eL).congr_fun fun g ↦ by
    rw [single_def]; rfl
end Basic

section Algebra
variable {G B : Type*} [AddGroup G] [NormedRing B] [NormedAlgebra ℂ B]

private theorem summable_norm_mul_norm_apply (a b : BanachAddLpOneAlgebra G B) (g : G) :
    Summable fun h : G ↦ ‖a.ofConv h‖ * ‖b.ofConv (g - h)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun h ↦ mul_le_mul_of_nonneg_left (norm_ofConv_apply_le b (g - h)) (norm_nonneg _))
    ((summable_norm_ofConv a).mul_right ‖b‖)

theorem summable_norm_ofConv_mul_sub (a b : BanachAddLpOneAlgebra G B) (g : G) :
    Summable fun h : G ↦ ‖a.ofConv h * b.ofConv (g - h)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ _root_.norm_mul_le _ _) (summable_norm_mul_norm_apply a b g)

theorem summable_ofConv_mul_sub [CompleteSpace B] (a b : BanachAddLpOneAlgebra G B) (g : G) :
    Summable fun h : G ↦ a.ofConv h * b.ofConv (g - h) :=
  Summable.of_norm (summable_norm_ofConv_mul_sub a b g)

private theorem hasSum_tsum_norm_mul_sub (a b : BanachAddLpOneAlgebra G B) :
    HasSum (fun g : G ↦ ∑' h : G, ‖a.ofConv h‖ * ‖b.ofConv (g - h)‖) (‖a‖ * ‖b‖) := by
  simpa only [tsum_norm_ofConv] using DiscreteConvolution.hasSum_tsum_mul_sub
    (by simpa using summable_norm_ofConv a : Summable fun h : G ↦ ‖‖a.ofConv h‖‖)
    (by simpa using summable_norm_ofConv b : Summable fun h : G ↦ ‖‖b.ofConv h‖‖)

private theorem memℓp_conv (a b : BanachAddLpOneAlgebra G B) :
    Memℓp (fun g : G ↦ ∑' h : G, a.ofConv h * b.ofConv (g - h)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun g ↦ (norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_sub a b g)).trans
      (Summable.tsum_le_tsum (fun _ ↦ _root_.norm_mul_le _ _)
        (summable_norm_ofConv_mul_sub a b g) (summable_norm_mul_norm_apply a b g)))
    (hasSum_tsum_norm_mul_sub a b).summable

instance instMul : Mul (BanachAddLpOneAlgebra G B) where
  mul a b := toConv ⟨fun g ↦ ∑' h : G, a.ofConv h * b.ofConv (g - h), by exact memℓp_conv a b⟩

@[simp, grind =] theorem ofConv_mul_apply (a b : BanachAddLpOneAlgebra G B) (g : G) :
    (a * b).ofConv g = ∑' h : G, a.ofConv h * b.ofConv (g - h) := (rfl)

theorem norm_mul_le (a b : BanachAddLpOneAlgebra G B) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  hasSum_le (fun g ↦ (norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_sub a b g)).trans <|
    Summable.tsum_le_tsum (fun _ ↦ _root_.norm_mul_le _ _) (summable_norm_ofConv_mul_sub a b g)
      (summable_norm_mul_norm_apply a b g)) (hasSum_norm (a * b)) (hasSum_tsum_norm_mul_sub a b)

instance instOne : One (BanachAddLpOneAlgebra G B) := ⟨single 0 1⟩

omit [NormedAlgebra ℂ B] in theorem one_def : (1 : BanachAddLpOneAlgebra G B) = single 0 1 := (rfl)

omit [NormedAlgebra ℂ B] in @[simp] theorem ofConv_one_zero :
    (1 : BanachAddLpOneAlgebra G B).ofConv 0 = 1 := ofConv_single_self 0 1

omit [NormedAlgebra ℂ B] in theorem ofConv_one_of_ne {g : G} (hg : g ≠ 0) :
    (1 : BanachAddLpOneAlgebra G B).ofConv g = 0 := ofConv_single_of_ne 1 hg

@[simp] theorem single_zero_mul (u v : B) :
    (single (0 : G) u) * (single (0 : G) v) = single (0 : G) (u * v) := by
  ext g; rw [ofConv_mul_apply, tsum_eq_single 0
    (fun h hh ↦ by rw [ofConv_single_of_ne u hh, zero_mul])]
  by_cases hg : g = 0 <;> simp [hg, ofConv_single_of_ne]

private theorem mul_assoc_aux [CompleteSpace B] (a b c : BanachAddLpOneAlgebra G B) :
    a * b * c = a * (b * c) := by
  ext g
  let F : G × G → B := fun p ↦ a.ofConv p.1 * b.ofConv p.2 * c.ofConv (g - p.1 - p.2)
  have hF : Summable F := Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ ((_root_.norm_mul_le (a.ofConv p.1 * b.ofConv p.2) _).trans
      (mul_le_mul_of_nonneg_right (_root_.norm_mul_le _ _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (norm_ofConv_apply_le c _) (by positivity)))
    (((summable_norm_ofConv a).mul_of_nonneg (summable_norm_ofConv b)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right ‖c‖)
  have hrhs : (∑' p : G × G, F p) = (a * (b * c)).ofConv g := hF.tsum_prod.trans <| tsum_congr
    fun u ↦ (tsum_congr fun v ↦ mul_assoc _ _ _).trans
      ((summable_ofConv_mul_sub b c (g - u)).tsum_mul_left (a.ofConv u))
  let e : G × G ≃ G × G :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun p ↦ (p.2 + p.1, p.1), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hsub (w u : G) : g - u - (w - u) = g - w := by simp [sub_eq_add_neg, neg_add_rev, add_assoc]
  have hlhs : (∑' p : G × G, F p) = (a * b * c).ofConv g :=
    (e.tsum_eq F).symm.trans <| (e.summable_iff.2 hF).tsum_prod.trans <| tsum_congr fun w ↦
      (tsum_congr fun u ↦ congrArg (fun x ↦ a.ofConv u * b.ofConv (w - u) * c.ofConv x)
        (hsub w u)).trans ((summable_ofConv_mul_sub a b w).tsum_mul_right (c.ofConv (g - w)))
  exact hlhs.symm.trans hrhs

instance instNormedRing [CompleteSpace B] : NormedRing (BanachAddLpOneAlgebra G B) where
  __ := instNormedAddCommGroup; __ := instMul; __ := instOne
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by
    ext g; rw [ofConv_mul_apply, tsum_eq_single 0
      (fun h hh ↦ by rw [ofConv_one_of_ne hh, zero_mul])]; simp
  mul_one a := by
    ext g; rw [ofConv_mul_apply, tsum_eq_single g
      (fun h hh ↦ by rw [ofConv_one_of_ne (sub_ne_zero.2 hh.symm), mul_zero])]; simp
  left_distrib a b c := by
    ext g; simp only [ofConv_mul_apply, ofConv_add_apply, mul_add]
    exact (summable_ofConv_mul_sub a b g).tsum_add (summable_ofConv_mul_sub a c g)
  right_distrib a b c := by
    ext g; simp only [ofConv_mul_apply, ofConv_add_apply, add_mul]
    exact (summable_ofConv_mul_sub a c g).tsum_add (summable_ofConv_mul_sub b c g)
  zero_mul a := by ext g; simp
  mul_zero a := by ext g; simp
  dist_eq := dist_eq_norm_neg_add; norm_mul_le := norm_mul_le

instance instNormedAlgebra [CompleteSpace B] : NormedAlgebra ℂ (BanachAddLpOneAlgebra G B) :=
  { Algebra.ofModule
      (fun c a b ↦ by
        ext g; simp only [ofConv_mul_apply, ofConv_smul_apply, smul_mul_assoc]
        exact (summable_ofConv_mul_sub a b g).tsum_const_smul c)
      (fun c a b ↦ by
        ext g; simp only [ofConv_mul_apply, ofConv_smul_apply, mul_smul_comm]
        exact (summable_ofConv_mul_sub a b g).tsum_const_smul c) with
    norm_smul_le := norm_smul_le }
end Algebra

section ConvAct
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem summable_norm_convAct_term (φ : AddLpOneAlgebra ℤ) (x : BanachAddLpOneAlgebra ℤ B)
    (n : ℤ) : Summable fun m : ℤ ↦ ‖φ.ofConv m • x.ofConv (n - m)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ (norm_smul _ _).le.trans
    (mul_le_mul_of_nonneg_left (norm_ofConv_apply_le x (n - m)) (norm_nonneg _)))
    (φ.summable_norm_ofConv.mul_right ‖x‖)

theorem summable_convAct_term (φ : AddLpOneAlgebra ℤ) (x : BanachAddLpOneAlgebra ℤ B) (n : ℤ) :
    Summable fun m : ℤ ↦ φ.ofConv m • x.ofConv (n - m) :=
  Summable.of_norm (summable_norm_convAct_term φ x n)

private theorem hasSum_tsum_norm_convAct (φ : AddLpOneAlgebra ℤ)
    (x : BanachAddLpOneAlgebra ℤ B) :
    HasSum (fun n : ℤ ↦ ∑' m : ℤ, ‖φ.ofConv m‖ * ‖x.ofConv (n - m)‖) (‖φ‖ * ‖x‖) := by
  simpa only [AddLpOneAlgebra.tsum_norm_ofConv, tsum_norm_ofConv] using
    DiscreteConvolution.hasSum_tsum_mul_sub
      (by simpa using φ.summable_norm_ofConv : Summable fun m : ℤ ↦ ‖‖φ.ofConv m‖‖)
      (by simpa using x.summable_norm_ofConv : Summable fun m : ℤ ↦ ‖‖x.ofConv m‖‖)

private theorem memℓp_convAct (φ : AddLpOneAlgebra ℤ) (x : BanachAddLpOneAlgebra ℤ B) :
    Memℓp (fun n : ℤ ↦ ∑' m : ℤ, φ.ofConv m • x.ofConv (n - m)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_tsum_le_tsum_norm (summable_norm_convAct_term φ x n)).trans_eq
      (tsum_congr fun _ ↦ norm_smul _ _)) (hasSum_tsum_norm_convAct φ x).summable

/-- Convolution action of scalar $\ell^1(\mathbb{Z}, \mathbb{C})$ on
`BanachAddLpOneAlgebra ℤ B`. -/
def convAct (φ : AddLpOneAlgebra ℤ) (x : BanachAddLpOneAlgebra ℤ B) :
    BanachAddLpOneAlgebra ℤ B :=
  toConv ⟨fun n ↦ ∑' m : ℤ, φ.ofConv m • x.ofConv (n - m), memℓp_convAct φ x⟩

@[simp] theorem ofConv_convAct_apply (φ : AddLpOneAlgebra ℤ)
    (x : BanachAddLpOneAlgebra ℤ B) (n : ℤ) :
    (convAct φ x).ofConv n = ∑' m : ℤ, φ.ofConv m • x.ofConv (n - m) := (rfl)

theorem norm_convAct_le (φ : AddLpOneAlgebra ℤ) (x : BanachAddLpOneAlgebra ℤ B) :
    ‖convAct φ x‖ ≤ ‖φ‖ * ‖x‖ :=
  hasSum_le (fun n ↦ (norm_tsum_le_tsum_norm (summable_norm_convAct_term φ x n)).trans_eq
    (tsum_congr fun _ ↦ norm_smul _ _)) (hasSum_norm (convAct φ x))
    (hasSum_tsum_norm_convAct φ x)

/-- Continuous linear map `x ↦ convAct φ x` on `BanachAddLpOneAlgebra ℤ B`. -/
def convActCLM (φ : AddLpOneAlgebra ℤ) :
    BanachAddLpOneAlgebra ℤ B →L[ℂ] BanachAddLpOneAlgebra ℤ B :=
  LinearMap.mkContinuous
    { toFun := convAct φ
      map_add' x y := by
        ext n; simp only [ofConv_convAct_apply, ofConv_add_apply, smul_add]
        exact (summable_convAct_term φ x n).tsum_add (summable_convAct_term φ y n)
      map_smul' c x := by
        ext n; simp only [ofConv_convAct_apply, ofConv_smul_apply, smul_comm _ c]
        exact (summable_convAct_term φ x n).tsum_const_smul c }
    ‖φ‖ (norm_convAct_le φ)

@[simp] theorem convActCLM_apply (φ : AddLpOneAlgebra ℤ) (x : BanachAddLpOneAlgebra ℤ B) :
    convActCLM φ x = convAct φ x := (rfl)

theorem convAct_single_sub_single (φ : AddLpOneAlgebra ℤ) (m : ℤ) (θ₀ : UnitAddCircle) (b : B) :
    ∀ n : ℤ, (convAct φ (single m b - single 0 (AddCircle.fourier m θ₀ • b))).ofConv n =
      (φ * (AddLpOneAlgebra.single m 1 -
        AddLpOneAlgebra.single 0 (AddCircle.fourier m θ₀))).ofConv n • b := fun n ↦ by
  have hsub : (convAct φ (single m b - single 0 (AddCircle.fourier m θ₀ • b))).ofConv n =
      (convAct φ (single m b)).ofConv n -
          (convAct φ (single 0 (AddCircle.fourier m θ₀ • b))).ofConv n := by
    simp only [ofConv_convAct_apply, ofConv_sub_apply, smul_sub]
    exact (summable_convAct_term φ (single m b) n).tsum_sub
      (summable_convAct_term φ (single 0 (AddCircle.fourier m θ₀ • b)) n)
  have h1 : (convAct φ (single m b)).ofConv n = φ.ofConv (n - m) • b := by
    rw [ofConv_convAct_apply, tsum_eq_single (n - m)
      (fun _ hk ↦ by rw [ofConv_single_of_ne b (by omega), smul_zero])]; simp
  have h2 : (convAct φ (single 0 (AddCircle.fourier m θ₀ • b))).ofConv n =
      (φ.ofConv n * AddCircle.fourier m θ₀) • b := by
    rw [ofConv_convAct_apply, tsum_eq_single n
      (fun _ hk ↦ by rw [ofConv_single_of_ne _ (sub_ne_zero.2 hk.symm), smul_zero])]
    simp [mul_smul]
  have h3 : (φ * AddLpOneAlgebra.single m (1 : ℂ)).ofConv n = φ.ofConv (n - m) := by
    rw [AddLpOneAlgebra.ofConv_mul_apply, tsum_eq_single (n - m)
      (fun _ hk ↦ by rw [AddLpOneAlgebra.ofConv_single_of_ne (1 : ℂ) (by omega), mul_zero])]; simp
  have h4 : (φ * AddLpOneAlgebra.single 0 (AddCircle.fourier m θ₀)).ofConv n =
      φ.ofConv n * AddCircle.fourier m θ₀ := by
    rw [AddLpOneAlgebra.ofConv_mul_apply, tsum_eq_single n
      (fun _ hk ↦ by rw [AddLpOneAlgebra.ofConv_single_of_ne _ (sub_ne_zero.2 hk.symm), mul_zero])]
    simp
  rw [hsub, h1, h2, mul_sub, AddLpOneAlgebra.ofConv_sub_apply, h3, h4, sub_smul]

/-- Point evaluation `banachFourierEval θ x = ∑' m : ℤ, fourier m θ • x.ofConv m` in `B`. -/
def banachFourierEval (θ : UnitAddCircle) : BanachAddLpOneAlgebra ℤ B →ₐ[ℂ] B where
  toFun x := ∑' m : ℤ, AddCircle.fourier m θ • x.ofConv m
  map_one' := by rw [tsum_eq_single 0 (fun m hm ↦ by rw [ofConv_one_of_ne hm, smul_zero])]; simp
  map_mul' x y := by
    let F₁ : ℤ → B := fun m ↦ AddCircle.fourier m θ • x.ofConv m
    let F₂ : ℤ → B := fun k ↦ AddCircle.fourier k θ • y.ofConv k
    refine Eq.trans (tsum_congr fun n ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub
      (by simpa [F₁, norm_smul, AddCircle.fourier_apply] using x.summable_norm_ofConv)
      (by simpa [F₂, norm_smul, AddCircle.fourier_apply] using y.summable_norm_ofConv)).tsum_eq
    refine ((summable_ofConv_mul_sub x y n).tsum_const_smul (AddCircle.fourier n θ)).symm.trans
      (tsum_congr fun m ↦ ?_)
    have hf : AddCircle.fourier (n - m) θ * AddCircle.fourier m θ = AddCircle.fourier n θ := by
        rw [← AddCircle.fourier_add, sub_add_cancel]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hf]
  map_zero' := by simp
  map_add' x y := by
    have hx : Summable fun m : ℤ ↦ AddCircle.fourier m θ • x.ofConv m := Summable.of_norm <| by
      simpa [norm_smul, AddCircle.fourier_apply] using x.summable_norm_ofConv
    have hy : Summable fun m : ℤ ↦ AddCircle.fourier m θ • y.ofConv m := Summable.of_norm <| by
      simpa [norm_smul, AddCircle.fourier_apply] using y.summable_norm_ofConv
    simp only [ofConv_add_apply, smul_add]; exact hx.tsum_add hy
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h2 : ∑' m : ℤ, AddCircle.fourier m θ • (c • (1 : BanachAddLpOneAlgebra ℤ B)).ofConv m =
        ∑' m : ℤ, AddCircle.fourier m θ • (single 0 (c • (1 : B))).ofConv m :=
      tsum_congr fun m ↦ by by_cases hm : m = 0 <;> simp [hm, ofConv_one_of_ne]
    rw [h2, tsum_eq_single 0 (fun m hm ↦ by rw [ofConv_single_of_ne _ hm, smul_zero])]; simp

theorem banachFourierEval_apply (θ : UnitAddCircle)
    (x : BanachAddLpOneAlgebra ℤ B) :
    banachFourierEval θ x = ∑' m : ℤ, AddCircle.fourier m θ • x.ofConv m := (rfl)

@[simp] theorem banachFourierEval_single (θ : UnitAddCircle) (m : ℤ) (b : B) :
    banachFourierEval θ (single m b) = AddCircle.fourier m θ • b := by
  rw [banachFourierEval_apply,
    tsum_eq_single m (fun k hk ↦ by rw [ofConv_single_of_ne _ hk, smul_zero])]; simp

theorem banachFourierEval_convAct (θ : UnitAddCircle) (φ : AddLpOneAlgebra ℤ)
    (x : BanachAddLpOneAlgebra ℤ B) :
    banachFourierEval θ (convAct φ x) =
      AddCircle.fourierSynthesis 1 φ θ • banachFourierEval θ x := by
  let f₁ : ℤ → ℂ := fun m ↦ φ.ofConv m * AddCircle.fourier m θ
  let f₂ : ℤ → B := fun k ↦ AddCircle.fourier k θ • x.ofConv k
  have hf₁ : Summable fun m ↦ ‖f₁ m‖ := by
    simpa [f₁, norm_mul, AddCircle.fourier_apply] using φ.summable_norm_ofConv
  have hf₂ : Summable fun k ↦ ‖f₂ k‖ := by
    simpa [f₂, norm_smul, AddCircle.fourier_apply] using x.summable_norm_ofConv
  have hprod : Summable fun p : ℤ × ℤ ↦ f₁ p.1 • f₂ p.2 := Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ (norm_smul _ _).le)
      (hf₁.mul_of_nonneg hf₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1 + p.2, p.1), fun q ↦ (q.2, q.1 - q.2), fun _ ↦ by ext <;> simp,
      fun _ ↦ by ext <;> simp⟩
  have hsum_e : Summable fun q : ℤ × ℤ ↦ f₁ q.2 • f₂ (q.1 - q.2) := e.symm.summable_iff.2 hprod
  have htsum_eq : (∑' n : ℤ, ∑' m : ℤ, f₁ m • f₂ (n - m)) =
      (∑' m : ℤ, f₁ m) • (∑' k : ℤ, f₂ k) := by
    have h1 := (hsum_e.tsum_prod' fun n ↦ hsum_e.comp_injective (Prod.mk_right_injective n)).symm
    have h2 : (∑' q : ℤ × ℤ, f₁ q.2 • f₂ (q.1 - q.2)) = ∑' p : ℤ × ℤ, f₁ p.1 • f₂ p.2 :=
      e.symm.tsum_eq (fun p : ℤ × ℤ ↦ f₁ p.1 • f₂ p.2)
    have h3 : (∑' p : ℤ × ℤ, f₁ p.1 • f₂ p.2) = (∑' m : ℤ, f₁ m) • (∑' k : ℤ, f₂ k) := by
      rw [hprod.tsum_prod' fun m ↦ hprod.comp_injective (Prod.mk_right_injective m)]
      simp_rw [(Summable.of_norm hf₂).tsum_const_smul]
      exact (Summable.of_norm hf₁).tsum_smul_const _
    exact h1.trans (h2.trans h3)
  rw [banachFourierEval_apply, AddCircle.fourierSynthesis_apply, banachFourierEval_apply]
  refine (tsum_congr fun n ↦ ((summable_convAct_term φ x n).tsum_const_smul
    (AddCircle.fourier n θ)).symm.trans (tsum_congr fun m ↦ ?_)).trans htsum_eq
  have hf : AddCircle.fourier m θ * AddCircle.fourier (n - m) θ = AddCircle.fourier n θ := by
      rw [← AddCircle.fourier_add, add_sub_cancel]
  simp only [f₁, f₂, smul_smul]; congr 1; rw [← hf]; ring

theorem continuous_banachFourierEval (x : BanachAddLpOneAlgebra ℤ B) :
    Continuous fun θ : UnitAddCircle ↦ banachFourierEval θ x :=
  continuous_tsum (fun m ↦ ((AddCircle.fourier m).continuous.smul continuous_const))
    x.summable_norm_ofConv fun _ _ ↦ by rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe,
        one_mul]
end ConvAct

end BanachAddLpOneAlgebra
end DiscreteConvolution
