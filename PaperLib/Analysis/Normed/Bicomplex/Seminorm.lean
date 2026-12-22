/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Bicomplex.Modulus

/-!
# Hyperbolic Seminorms and Hyperbolic Normed Bicomplex Modules

This module develops $\mathbb{D}^+$-valued hyperbolic seminorms (`HyperbolicSeminorm`) and
hyperbolic normed $\mathbb{BC}$-modules (`HyperbolicNormedModule`) over `Bicomplex ℝ` and
`SplitComplex ℝ`, together with:

1. **Hyperbolic seminorms (`IsHyperbolicSeminorm`, `HyperbolicSeminorm`)**:
   $\mathbb{BC}$-homogeneity `p (μ • x) = Bicomplex.hmod μ * p x` and hyperbolic triangle
   inequality `p (x + y) ≤ p x + p y`, automatically yielding nonnegativity `0 ≤ p x`,
   idempotent coordinate projections `idempPlus`/`idempMinus`, pullback along
   $\mathbb{BC}$-linear maps (`compLinearMap`), and pointwise Dedekind suprema (`hSup`).
2. **Hyperbolic normed $\mathbb{BC}$-modules (`HyperbolicNormedModule`)**: compatibility
   `‖x‖ = ‖hnorm x‖` with the Euclidean norm on `SplitComplex ℝ` (`‖μ • x‖ ≤ √2 * ‖μ‖ * ‖x‖`,
   jointly continuous $\mathbb{BC}$-scalar multiplication `continuous_smul_bicomplex`,
   idempotent pseudoinverse normalization `coeHyperbolic_hnorm_mul_pseudoInv_smul`), hyperbolic
   open and closed balls (`hyperbolicOpenBall`, `hyperbolicClosedBall`), Euclidean ball
   comparisons, convergence and Cauchy characterizations (`completeSpace_iff_hyperbolicCauchy`),
   and $\mathbb{D}$-absolute summability (`hasSum_of_summable_hnorm`).
3. **Continuity and countable subadditivity**: `HyperbolicSeminorm.continuous_iff_exists_bound`
   and `HyperbolicSeminorm.countable_subadditive_of_continuous`.
4. **Core instances**: `HyperbolicNormedModule (Bicomplex ℝ)` (`hnorm Z = Z.hmod`) and
   `HyperbolicNormedModule S` for every `Submodule (Bicomplex ℝ) X`.

## Main declarations

* `PaperLib.IsHyperbolicSeminorm`, `PaperLib.HyperbolicSeminorm`,
  `PaperLib.HyperbolicSeminorm.of`, `PaperLib.HyperbolicSeminorm.idempPlus`,
  `PaperLib.HyperbolicSeminorm.idempMinus`, `PaperLib.HyperbolicSeminorm.compLinearMap`,
  `PaperLib.HyperbolicSeminorm.hSup`.
* `PaperLib.HyperbolicNormedModule`, `PaperLib.HyperbolicNormedModule.hnormSeminorm`,
  `PaperLib.HyperbolicNormedModule.hnorm₁`, `PaperLib.HyperbolicNormedModule.hnorm₂`,
  `PaperLib.HyperbolicNormedModule.idempMaxNorm`,
  `PaperLib.HyperbolicNormedModule.norm_smul_bicomplex_le`,
  `PaperLib.HyperbolicNormedModule.continuous_smul_bicomplex`,
  `PaperLib.HyperbolicNormedModule.normedAddCommGroupOfHNorm`,
  `PaperLib.HyperbolicNormedModule.ofHNorm`,
  `PaperLib.HyperbolicNormedModule.coeHyperbolic_hnorm_mul_pseudoInv_smul`.
* `PaperLib.HyperbolicNormedModule.hyperbolicOpenBall`,
  `PaperLib.HyperbolicNormedModule.hyperbolicClosedBall`,
  `PaperLib.HyperbolicNormedModule.nhds_basis_hyperbolicOpenBall`,
  `PaperLib.HyperbolicNormedModule.cauchySeq_iff_forall_strictPos`,
  `PaperLib.HyperbolicNormedModule.completeSpace_iff_hyperbolicCauchy`,
  `PaperLib.HyperbolicNormedModule.hasSum_of_summable_hnorm`.
* `PaperLib.HyperbolicSeminorm.continuous_iff_exists_bound`,
  `PaperLib.HyperbolicSeminorm.countable_subadditive_of_continuous`,
  `PaperLib.Bicomplex.hnorm_eq_hmod`.

## References

* Akshay S. Rane, Mandar Thatte, *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its
  applications*, arXiv:2402.06631 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped PaperLib.SplitComplexOrder

namespace PaperLib

/-! ### 1. Hyperbolic seminorms and idempotent coordinate projections -/

/-- Predicate for a $\mathbb{D}^+$-valued hyperbolic seminorm $p_{\mathbb{D}} : X \to
\mathbb{D}$ on a `Bicomplex ℝ`-module: $\mathbb{BC}$-homogeneity
`p (μ • x) = Bicomplex.hmod μ * p x` and hyperbolic triangle inequality
`p (x + y) ≤ p x + p y` (nonnegativity `0 ≤ p x` follows automatically). -/
def IsHyperbolicSeminorm {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]
    (p : X → SplitComplex ℝ) : Prop :=
  (∀ (μ : Bicomplex ℝ) (x : X), p (μ • x) = Bicomplex.hmod μ * p x) ∧
    (∀ x y : X, p (x + y) ≤ p x + p y)

lemma isHyperbolicSeminorm_def {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]
    (p : X → SplitComplex ℝ) :
    IsHyperbolicSeminorm p ↔
      (∀ (μ : Bicomplex ℝ) (x : X), p (μ • x) = Bicomplex.hmod μ * p x) ∧
        (∀ x y : X, p (x + y) ≤ p x + p y) :=
  Iff.rfl

namespace IsHyperbolicSeminorm

variable {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X] {p : X → SplitComplex ℝ}

protected theorem map_zero (hp : IsHyperbolicSeminorm p) : p 0 = 0 := by
  have h := hp.1 (0 : Bicomplex ℝ) 0
  rwa [zero_smul, Bicomplex.hmod_zero, zero_mul] at h

protected theorem map_neg (hp : IsHyperbolicSeminorm p) (x : X) : p (-x) = p x := by
  have h := hp.1 (-1 : Bicomplex ℝ) x
  rwa [neg_one_smul, Bicomplex.hmod_neg, Bicomplex.hmod_one, one_mul] at h

protected theorem nonneg (hp : IsHyperbolicSeminorm p) (x : X) : 0 ≤ p x := by
  have h : 0 ≤ p x + p x := by
    calc
      (0 : SplitComplex ℝ) = p 0 := hp.map_zero.symm
      _ = p (x + (-x)) := by rw [add_neg_cancel]
      _ ≤ p x + p (-x) := hp.2 x (-x)
      _ = p x + p x := by rw [hp.map_neg x]
  rw [SplitComplex.le_def] at h
  simp only [SplitComplex.idempPlus_zero, SplitComplex.idempMinus_zero,
    SplitComplex.idempPlus_add, SplitComplex.idempMinus_add] at h
  rw [SplitComplex.nonneg_iff]
  exact ⟨by linarith, by linarith⟩

protected theorem habs_sub_le (hp : IsHyperbolicSeminorm p) (x y : X) :
    SplitComplex.habs (p x - p y) ≤ p (x - y) := by
  rw [SplitComplex.habs_le_iff]
  refine ⟨?_, ?_⟩
  · have h : p y ≤ p (y - x) + p x := by simpa [sub_add_cancel] using hp.2 (y - x) x
    have h' : p y - p x ≤ p (x - y) := by
      rw [sub_le_iff_le_add]
      rw [← neg_sub x y, hp.map_neg] at h
      exact h
    rw [neg_le, neg_sub]
    exact h'
  · have h : p x ≤ p (x - y) + p y := by simpa [sub_add_cancel] using hp.2 (x - y) y
    exact sub_le_iff_le_add.mpr h

protected theorem map_sum_le {ι : Type*} (hp : IsHyperbolicSeminorm p) (s : Finset ι)
    (f : ι → X) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hp.2 _ _).trans (add_le_add le_rfl ih)

end IsHyperbolicSeminorm

/-- Bundled $\mathbb{D}^+$-valued hyperbolic seminorm $p_{\mathbb{D}} : X \to \mathbb{D}$ on a
`Bicomplex ℝ`-module. -/
structure HyperbolicSeminorm (X : Type*) [AddCommGroup X] [Module (Bicomplex ℝ) X] where
  /-- Underlying `SplitComplex ℝ`-valued function. -/
  toFun : X → SplitComplex ℝ
  /-- $\mathbb{BC}$-homogeneity: `toFun (μ • x) = Bicomplex.hmod μ * toFun x`. -/
  map_smul_hmod' : ∀ (μ : Bicomplex ℝ) (x : X), toFun (μ • x) = Bicomplex.hmod μ * toFun x
  /-- Hyperbolic triangle inequality: `toFun (x + y) ≤ toFun x + toFun y`. -/
  map_add_le' : ∀ x y : X, toFun (x + y) ≤ toFun x + toFun y

namespace HyperbolicSeminorm

section Basic

variable {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]

instance : FunLike (HyperbolicSeminorm X) X (SplitComplex ℝ) where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

@[ext]
theorem ext {p q : HyperbolicSeminorm X} (h : ∀ x : X, p x = q x) : p = q :=
  DFunLike.ext p q h

lemma toIsHyperbolicSeminorm (p : HyperbolicSeminorm X) : IsHyperbolicSeminorm p :=
  ⟨p.map_smul_hmod', p.map_add_le'⟩

/-- Construct a `HyperbolicSeminorm` from a function satisfying homogeneity and subadditivity. -/
def of (p : X → SplitComplex ℝ)
    (hsmul : ∀ (μ : Bicomplex ℝ) (x : X), p (μ • x) = Bicomplex.hmod μ * p x)
    (hadd : ∀ x y : X, p (x + y) ≤ p x + p y) : HyperbolicSeminorm X :=
  ⟨p, hsmul, hadd⟩

lemma of_def (p : X → SplitComplex ℝ)
    (hsmul : ∀ (μ : Bicomplex ℝ) (x : X), p (μ • x) = Bicomplex.hmod μ * p x)
    (hadd : ∀ x y : X, p (x + y) ≤ p x + p y) :
    (of p hsmul hadd : X → SplitComplex ℝ) = p := by
  rfl

@[simp]
lemma of_apply (p : X → SplitComplex ℝ)
    (hsmul : ∀ (μ : Bicomplex ℝ) (x : X), p (μ • x) = Bicomplex.hmod μ * p x)
    (hadd : ∀ x y : X, p (x + y) ≤ p x + p y) (x : X) :
    of p hsmul hadd x = p x := by
  rfl

/-- First real idempotent coordinate seminorm $p_+(x) \in [0, \infty)$ of $p_{\mathbb{D}}$. -/
def idempPlus (p : HyperbolicSeminorm X) (x : X) : ℝ :=
  SplitComplex.idempPlus (p x)

/-- Second real idempotent coordinate seminorm $p_-(x) \in [0, \infty)$ of $p_{\mathbb{D}}$. -/
def idempMinus (p : HyperbolicSeminorm X) (x : X) : ℝ :=
  SplitComplex.idempMinus (p x)

lemma idempPlus_def (p : HyperbolicSeminorm X) (x : X) :
    p.idempPlus x = SplitComplex.idempPlus (p x) := by
  rfl

lemma idempMinus_def (p : HyperbolicSeminorm X) (x : X) :
    p.idempMinus x = SplitComplex.idempMinus (p x) := by
  rfl

@[simp] theorem map_zero (p : HyperbolicSeminorm X) : p 0 = 0 :=
  p.toIsHyperbolicSeminorm.map_zero

@[simp]
theorem map_smul_hmod (p : HyperbolicSeminorm X) (μ : Bicomplex ℝ) (x : X) :
    p (μ • x) = Bicomplex.hmod μ * p x :=
  p.map_smul_hmod' μ x

@[simp] theorem map_neg (p : HyperbolicSeminorm X) (x : X) : p (-x) = p x :=
  p.toIsHyperbolicSeminorm.map_neg x

@[simp] theorem apply_nonneg (p : HyperbolicSeminorm X) (x : X) : 0 ≤ p x :=
  p.toIsHyperbolicSeminorm.nonneg x

theorem map_add_le (p : HyperbolicSeminorm X) (x y : X) : p (x + y) ≤ p x + p y :=
  p.map_add_le' x y

theorem map_sub_le (p : HyperbolicSeminorm X) (x y : X) : p (x - y) ≤ p x + p y := by
  simpa [sub_eq_add_neg] using p.map_add_le x (-y)

theorem habs_sub_le (p : HyperbolicSeminorm X) (x y : X) :
    SplitComplex.habs (p x - p y) ≤ p (x - y) :=
  p.toIsHyperbolicSeminorm.habs_sub_le x y

theorem map_sum_le {ι : Type*} (p : HyperbolicSeminorm X) (s : Finset ι) (f : ι → X) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) :=
  p.toIsHyperbolicSeminorm.map_sum_le s f

@[simp]
theorem idempPlus_nonneg (p : HyperbolicSeminorm X) (x : X) : 0 ≤ p.idempPlus x :=
  (SplitComplex.nonneg_iff.mp (p.apply_nonneg x)).1

@[simp]
theorem idempMinus_nonneg (p : HyperbolicSeminorm X) (x : X) : 0 ≤ p.idempMinus x :=
  (SplitComplex.nonneg_iff.mp (p.apply_nonneg x)).2

theorem eq_idempPlus_smul_ePlus_add_idempMinus_smul_eMinus (p : HyperbolicSeminorm X) (x : X) :
    p x = p.idempPlus x • SplitComplex.ePlus + p.idempMinus x • SplitComplex.eMinus :=
  SplitComplex.eq_idempPlus_smul_ePlus_add_idempMinus_smul_eMinus (p x)

@[simp]
theorem idempPlus_smul_bicomplex (p : HyperbolicSeminorm X) (μ : Bicomplex ℝ) (x : X) :
    p.idempPlus (μ • x) = ‖μ.peircePlus‖ * p.idempPlus x := by
  simp [idempPlus_def]

@[simp]
theorem idempMinus_smul_bicomplex (p : HyperbolicSeminorm X) (μ : Bicomplex ℝ) (x : X) :
    p.idempMinus (μ • x) = ‖μ.peirceMinus‖ * p.idempMinus x := by
  simp [idempMinus_def]

theorem idempPlus_add_le (p : HyperbolicSeminorm X) (x y : X) :
    p.idempPlus (x + y) ≤ p.idempPlus x + p.idempPlus y := by
  simpa [idempPlus_def] using (SplitComplex.le_def.mp (p.map_add_le x y)).1

theorem idempMinus_add_le (p : HyperbolicSeminorm X) (x y : X) :
    p.idempMinus (x + y) ≤ p.idempMinus x + p.idempMinus y := by
  simpa [idempMinus_def] using (SplitComplex.le_def.mp (p.map_add_le x y)).2

theorem map_ePlus_smul (p : HyperbolicSeminorm X) (x : X) :
    p ((Bicomplex.ePlus : Bicomplex ℝ) • x) = p.idempPlus x • SplitComplex.ePlus := by
  rw [p.map_smul_hmod, Bicomplex.hmod_ePlus]
  exact SplitComplex.ext_idempotent (by simp [idempPlus_def]) (by simp)

theorem map_eMinus_smul (p : HyperbolicSeminorm X) (x : X) :
    p ((Bicomplex.eMinus : Bicomplex ℝ) • x) = p.idempMinus x • SplitComplex.eMinus := by
  rw [p.map_smul_hmod, Bicomplex.hmod_eMinus]
  exact SplitComplex.ext_idempotent (by simp) (by simp [idempMinus_def])

theorem idempPlus_ePlus_smul (p : HyperbolicSeminorm X) (x : X) :
    p.idempPlus ((Bicomplex.ePlus : Bicomplex ℝ) • x) = p.idempPlus x := by
  simp [idempPlus_def]

theorem idempPlus_eMinus_smul (p : HyperbolicSeminorm X) (x : X) :
    p.idempPlus ((Bicomplex.eMinus : Bicomplex ℝ) • x) = 0 := by
  simp [idempPlus_def]

theorem idempMinus_eMinus_smul (p : HyperbolicSeminorm X) (x : X) :
    p.idempMinus ((Bicomplex.eMinus : Bicomplex ℝ) • x) = p.idempMinus x := by
  simp [idempMinus_def]

theorem idempMinus_ePlus_smul (p : HyperbolicSeminorm X) (x : X) :
    p.idempMinus ((Bicomplex.ePlus : Bicomplex ℝ) • x) = 0 := by
  simp [idempMinus_def]

theorem idempPlus_smul_ofComplexIReal (p : HyperbolicSeminorm X) (c : ℂ) (x : X) :
    p.idempPlus (Bicomplex.ofComplexIReal c • x) = ‖c‖ * p.idempPlus x := by
  simp

theorem idempMinus_smul_ofComplexIReal (p : HyperbolicSeminorm X) (c : ℂ) (x : X) :
    p.idempMinus (Bicomplex.ofComplexIReal c • x) = ‖c‖ * p.idempMinus x := by
  simp

instance : Zero (HyperbolicSeminorm X) :=
  ⟨of (fun _ ↦ 0) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)⟩

instance : Add (HyperbolicSeminorm X) :=
  ⟨fun p q ↦ of (fun x ↦ p x + q x)
    (fun μ x ↦ by simp [mul_add])
    (fun x y ↦ (add_le_add (p.map_add_le x y) (q.map_add_le x y)).trans_eq (by ring))⟩

@[simp] lemma zero_apply (x : X) : (0 : HyperbolicSeminorm X) x = 0 := by rfl

@[simp] lemma add_apply (p q : HyperbolicSeminorm X) (x : X) : (p + q) x = p x + q x := by rfl

/-- Pullback of a hyperbolic seminorm along a `Bicomplex ℝ`-linear map $T : X \to Y$. -/
def compLinearMap {Y : Type*} [AddCommGroup Y] [Module (Bicomplex ℝ) Y]
    (p : HyperbolicSeminorm Y) (T : X →ₗ[Bicomplex ℝ] Y) : HyperbolicSeminorm X :=
  of (fun x ↦ p (T x)) (fun μ x ↦ by simp) (fun x y ↦ by simpa using p.map_add_le (T x) (T y))

@[simp]
lemma compLinearMap_apply {Y : Type*} [AddCommGroup Y] [Module (Bicomplex ℝ) Y]
    (p : HyperbolicSeminorm Y) (T : X →ₗ[Bicomplex ℝ] Y) (x : X) :
    p.compLinearMap T x = p (T x) := by
  rfl

/-- Pointwise $\mathbb{D}$-supremum of a pointwise $\mathbb{D}$-bounded family of hyperbolic
seminorms is again a hyperbolic seminorm (returning $0$ on empty families). -/
theorem isHyperbolicSeminorm_hSup (P : Set (HyperbolicSeminorm X))
    (hb : ∀ x : X, BddAbove ((fun p : HyperbolicSeminorm X ↦ p x) '' P)) :
    IsHyperbolicSeminorm
      (fun x ↦ SplitComplex.hSup ((fun p : HyperbolicSeminorm X ↦ p x) '' P)) := by
  by_cases hne : P.Nonempty
  · constructor
    · intro μ x
      have himg : (fun p : HyperbolicSeminorm X ↦ p (μ • x)) '' P =
          (fun α : SplitComplex ℝ ↦ Bicomplex.hmod μ * α) ''
            ((fun p : HyperbolicSeminorm X ↦ p x) '' P) := by
        ext γ
        simp only [Set.mem_image, exists_exists_and_eq_and]
        exact exists_congr fun p ↦ and_congr_right fun _ ↦ by rw [p.map_smul_hmod]
      dsimp only
      rw [himg]
      exact SplitComplex.hSup_smul_of_nonneg (Bicomplex.hmod_nonneg μ) (hne.image _) (hb x)
    · intro x y
      refine SplitComplex.hSup_le (hne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (p.map_add_le x y).trans
        (add_le_add (SplitComplex.le_hSup (hb x) ⟨p, hp, rfl⟩)
          (SplitComplex.le_hSup (hb y) ⟨p, hp, rfl⟩))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hempty : ∀ x : X, (fun p : HyperbolicSeminorm X ↦ p x) '' ∅ = ∅ :=
      fun _ ↦ Set.image_empty _
    have h0 : SplitComplex.hSup (∅ : Set (SplitComplex ℝ)) = 0 :=
      SplitComplex.ext_idempotent (by simp) (by simp)
    simp only [hempty, h0]
    exact (0 : HyperbolicSeminorm X).toIsHyperbolicSeminorm

/-- Pointwise $\mathbb{D}$-supremum $p^*(x) = \sup_{\mathbb{D}} \{p(x) \mid p \in P\}$ of a
pointwise $\mathbb{D}$-bounded family of hyperbolic seminorms. -/
def hSup (P : Set (HyperbolicSeminorm X))
    (hb : ∀ x : X, BddAbove ((fun p : HyperbolicSeminorm X ↦ p x) '' P)) :
    HyperbolicSeminorm X :=
  let hs := isHyperbolicSeminorm_hSup P hb
  ⟨fun x ↦ SplitComplex.hSup ((fun p : HyperbolicSeminorm X ↦ p x) '' P), hs.1, hs.2⟩

@[simp]
lemma hSup_apply (P : Set (HyperbolicSeminorm X))
    (hb : ∀ x : X, BddAbove ((fun p : HyperbolicSeminorm X ↦ p x) '' P)) (x : X) :
    hSup P hb x = SplitComplex.hSup ((fun p : HyperbolicSeminorm X ↦ p x) '' P) := by
  rfl

theorem le_hSup_apply {P : Set (HyperbolicSeminorm X)}
    (hb : ∀ x : X, BddAbove ((fun p : HyperbolicSeminorm X ↦ p x) '' P))
    {p : HyperbolicSeminorm X} (hp : p ∈ P) (x : X) :
    p x ≤ hSup P hb x :=
  SplitComplex.le_hSup (hb x) ⟨p, hp, rfl⟩

theorem hSup_apply_le {P : Set (HyperbolicSeminorm X)} (hne : P.Nonempty)
    (hb : ∀ x : X, BddAbove ((fun p : HyperbolicSeminorm X ↦ p x) '' P))
    {x : X} {u : SplitComplex ℝ} (hu : ∀ p ∈ P, p x ≤ u) :
    hSup P hb x ≤ u :=
  SplitComplex.hSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hu p hp)

end Basic

end HyperbolicSeminorm

/-! ### 2. Hyperbolic normed modules, hyperbolic balls, and convergence -/

/-- A hyperbolic normed $\mathbb{BC}$-module: a normed abelian group $X$ with a unital
`Bicomplex ℝ`-module structure and a $\mathbb{D}^+$-valued hyperbolic norm
$\|\cdot\|_{\mathbb{D}} : X \to \mathbb{D}^+$ whose `SplitComplex ℝ` Euclidean norm agrees
identically with $\|x\|$: `‖x‖ = ‖hnorm x‖`. -/
class HyperbolicNormedModule (X : Type*) [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] where
  /-- The $\mathbb{D}^+$-valued hyperbolic norm $\|x\|_{\mathbb{D}}$. -/
  hnorm : X → SplitComplex ℝ
  /-- $\mathbb{BC}$-homogeneity: $\|\mu x\|_{\mathbb{D}} = |\mu|_k \|x\|_{\mathbb{D}}$. -/
  hnorm_smul (μ : Bicomplex ℝ) (x : X) : hnorm (μ • x) = Bicomplex.hmod μ * hnorm x
  /-- Hyperbolic triangle inequality: $\|x + y\|_{\mathbb{D}} \le \|x\|_{\mathbb{D}} +
  \|y\|_{\mathbb{D}}$. -/
  hnorm_add_le (x y : X) : hnorm (x + y) ≤ hnorm x + hnorm y
  /-- Exact Euclidean compatibility: `‖x‖ = ‖hnorm x‖`. -/
  norm_eq_norm_hnorm (x : X) : ‖x‖ = ‖hnorm x‖

namespace HyperbolicNormedModule

/-- The hyperbolic norm viewed as a `HyperbolicSeminorm`. -/
def hnormSeminorm (X : Type*) [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] : HyperbolicSeminorm X :=
  HyperbolicSeminorm.of hnorm hnorm_smul hnorm_add_le

section Core

variable {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]

@[simp]
lemma hnormSeminorm_apply (x : X) : hnormSeminorm X x = hnorm x := by rfl

/-- First real idempotent coordinate norm $\|x\|_+ = (\|x\|_{\mathbb{D}})_+$. -/
def hnorm₁ (x : X) : ℝ :=
  SplitComplex.idempPlus (hnorm x)

/-- Second real idempotent coordinate norm $\|x\|_- = (\|x\|_{\mathbb{D}})_-$. -/
def hnorm₂ (x : X) : ℝ :=
  SplitComplex.idempMinus (hnorm x)

lemma hnorm₁_def (x : X) : hnorm₁ x = SplitComplex.idempPlus (hnorm x) := by rfl

lemma hnorm₂_def (x : X) : hnorm₂ x = SplitComplex.idempMinus (hnorm x) := by rfl

@[simp] lemma hnormSeminorm_idempPlus (x : X) :
    (hnormSeminorm X).idempPlus x = hnorm₁ x := by rfl

@[simp] lemma hnormSeminorm_idempMinus (x : X) :
    (hnormSeminorm X).idempMinus x = hnorm₂ x := by rfl

@[simp] theorem hnorm_nonneg (x : X) : 0 ≤ hnorm x := (hnormSeminorm X).apply_nonneg x

@[simp] theorem hnorm_zero : hnorm (0 : X) = 0 := (hnormSeminorm X).map_zero

@[simp] theorem hnorm_neg (x : X) : hnorm (-x) = hnorm x := (hnormSeminorm X).map_neg x

@[simp] theorem hnorm₁_nonneg (x : X) : 0 ≤ hnorm₁ x := (hnormSeminorm X).idempPlus_nonneg x

@[simp] theorem hnorm₂_nonneg (x : X) : 0 ≤ hnorm₂ x := (hnormSeminorm X).idempMinus_nonneg x

@[simp]
theorem hnorm_eq_zero_iff {x : X} : hnorm x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero (a := x), norm_eq_norm_hnorm x, norm_eq_zero]

theorem habs_hnorm_sub_hnorm_le (x y : X) :
    SplitComplex.habs (hnorm x - hnorm y) ≤ hnorm (x - y) :=
  (hnormSeminorm X).habs_sub_le x y

theorem hnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → X) :
    hnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hnorm (f i) :=
  (hnormSeminorm X).map_sum_le s f

theorem hnorm_eq_hnorm₁_add_hnorm₂ (x : X) :
    hnorm x = hnorm₁ x • SplitComplex.ePlus + hnorm₂ x • SplitComplex.eMinus :=
  (hnormSeminorm X).eq_idempPlus_smul_ePlus_add_idempMinus_smul_eMinus x

/-- Induced idempotent supremum norm `max (hnorm₁ x) (hnorm₂ x)` on `X`. -/
def idempMaxNorm (x : X) : ℝ :=
  SplitComplex.idempMaxNorm (hnorm x)

lemma idempMaxNorm_def (x : X) : idempMaxNorm x = SplitComplex.idempMaxNorm (hnorm x) := by rfl

theorem idempMaxNorm_eq_max (x : X) : idempMaxNorm x = max (hnorm₁ x) (hnorm₂ x) := by
  rw [idempMaxNorm_def, SplitComplex.idempMaxNorm_def, ← hnorm₁_def, ← hnorm₂_def,
    abs_of_nonneg (hnorm₁_nonneg x), abs_of_nonneg (hnorm₂_nonneg x)]

theorem norm_sq_eq_hnorm (x : X) : ‖x‖ ^ 2 = (hnorm₁ x ^ 2 + hnorm₂ x ^ 2) / 2 := by
  rw [norm_eq_norm_hnorm x, SplitComplex.norm_sq_eq_idemp, hnorm₁_def, hnorm₂_def]

theorem norm_eq_sqrt_hnorm (x : X) : ‖x‖ = √((hnorm₁ x ^ 2 + hnorm₂ x ^ 2) / 2) := by
  rw [norm_eq_norm_hnorm x, SplitComplex.norm_eq_idemp, hnorm₁_def, hnorm₂_def]

theorem norm_le_idempMaxNorm (x : X) : ‖x‖ ≤ idempMaxNorm x := by
  rw [norm_eq_norm_hnorm x, idempMaxNorm_def]
  exact SplitComplex.norm_le_idempMaxNorm (hnorm x)

theorem idempMaxNorm_le_sqrt_two_mul_norm (x : X) : idempMaxNorm x ≤ √2 * ‖x‖ := by
  rw [idempMaxNorm_def, norm_eq_norm_hnorm x]
  exact SplitComplex.idempMaxNorm_le_sqrt_two_mul_norm (hnorm x)

theorem hnorm₁_le_sqrt_two_mul_norm (x : X) : hnorm₁ x ≤ √2 * ‖x‖ := by
  rw [← abs_of_nonneg (hnorm₁_nonneg x), hnorm₁_def, norm_eq_norm_hnorm x]
  exact SplitComplex.abs_idempPlus_le_sqrt_two_mul_norm (hnorm x)

theorem hnorm₂_le_sqrt_two_mul_norm (x : X) : hnorm₂ x ≤ √2 * ‖x‖ := by
  rw [← abs_of_nonneg (hnorm₂_nonneg x), hnorm₂_def, norm_eq_norm_hnorm x]
  exact SplitComplex.abs_idempMinus_le_sqrt_two_mul_norm (hnorm x)

theorem hnorm_le_algebraMap_idempMaxNorm (x : X) :
    hnorm x ≤ algebraMap ℝ (SplitComplex ℝ) (idempMaxNorm x) := by
  rw [idempMaxNorm_def]
  have h := SplitComplex.le_algebraMap_idempMaxNorm (hnorm x)
  rwa [SplitComplex.habs_of_nonneg (hnorm_nonneg x)] at h

theorem hnorm_le_algebraMap_sqrt_two_mul_norm (x : X) :
    hnorm x ≤ algebraMap ℝ (SplitComplex ℝ) (√2 * ‖x‖) :=
  (hnorm_le_algebraMap_idempMaxNorm x).trans
    (SplitComplex.algebraMap_mono (idempMaxNorm_le_sqrt_two_mul_norm x))

theorem norm_le_hnorm₁_add_hnorm₂ (x : X) : ‖x‖ ≤ hnorm₁ x + hnorm₂ x := by
  refine (norm_le_idempMaxNorm x).trans ?_
  rw [idempMaxNorm_eq_max]
  exact max_le (le_add_of_nonneg_right (hnorm₂_nonneg x))
    (le_add_of_nonneg_left (hnorm₁_nonneg x))

/-- Sharp `√2`-boundedness of bicomplex scalar multiplication in any `HyperbolicNormedModule`:
`‖μ • x‖ ≤ √2 * ‖μ‖ * ‖x‖`. -/
theorem norm_smul_bicomplex_le (μ : Bicomplex ℝ) (x : X) :
    ‖μ • x‖ ≤ √2 * ‖μ‖ * ‖x‖ := by
  rw [norm_eq_norm_hnorm, hnorm_smul, ← Bicomplex.norm_hmod μ, norm_eq_norm_hnorm x]
  exact SplitComplex.norm_mul_le _ _

/-- Joint continuity of `(μ, x) ↦ μ • x` for `Bicomplex ℝ × X → X`. -/
theorem continuous_smul_bicomplex : Continuous fun p : Bicomplex ℝ × X ↦ p.1 • p.2 := by
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  let M : ℝ := √2 * (‖p₀.1‖ + ‖p₀.2‖ + 1)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (div_pos hε (by positivity)), fun p hp ↦ ?_⟩
  have hp1 : ‖p.1 - p₀.1‖ < min 1 (ε / (2 * M)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hp
  have hp2 : ‖p.2 - p₀.2‖ < min 1 (ε / (2 * M)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hp
  have hp1_le : ‖p.1 - p₀.1‖ ≤ ε / (2 * M) := hp1.le.trans (min_le_right _ _)
  have hp2_le1 : ‖p.2 - p₀.2‖ ≤ 1 := hp2.le.trans (min_le_left _ _)
  have hp2_le : ‖p.2 - p₀.2‖ ≤ ε / (2 * M) := hp2.le.trans (min_le_right _ _)
  have hdiff : p.1 • p.2 - p₀.1 • p₀.2 =
      (p.1 - p₀.1) • (p.2 - p₀.2) + (p.1 - p₀.1) • p₀.2 + p₀.1 • (p.2 - p₀.2) := by
    rw [sub_smul, smul_sub, sub_smul]
    abel
  have h1 : ‖(p.1 - p₀.1) • (p.2 - p₀.2)‖ ≤ √2 * (ε / (2 * M)) := by
    calc
      ‖(p.1 - p₀.1) • (p.2 - p₀.2)‖ ≤ √2 * ‖p.1 - p₀.1‖ * ‖p.2 - p₀.2‖ :=
        norm_smul_bicomplex_le _ _
      _ ≤ √2 * (ε / (2 * M)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1_le (by positivity)) hp2_le1
          (norm_nonneg _) (by positivity)
      _ = √2 * (ε / (2 * M)) := mul_one _
  have h2 : ‖(p.1 - p₀.1) • p₀.2‖ ≤ √2 * (ε / (2 * M)) * ‖p₀.2‖ :=
    (norm_smul_bicomplex_le _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_le (by positivity))
        (norm_nonneg _))
  have h3 : ‖p₀.1 • (p.2 - p₀.2)‖ ≤ √2 * ‖p₀.1‖ * (ε / (2 * M)) :=
    (norm_smul_bicomplex_le _ _).trans (mul_le_mul_of_nonneg_left hp2_le (by positivity))
  rw [dist_eq_norm, hdiff]
  calc
    ‖(p.1 - p₀.1) • (p.2 - p₀.2) + (p.1 - p₀.1) • p₀.2 + p₀.1 • (p.2 - p₀.2)‖
        ≤ ‖(p.1 - p₀.1) • (p.2 - p₀.2)‖ + ‖(p.1 - p₀.1) • p₀.2‖ + ‖p₀.1 • (p.2 - p₀.2)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ √2 * (ε / (2 * M)) + √2 * (ε / (2 * M)) * ‖p₀.2‖ + √2 * ‖p₀.1‖ * (ε / (2 * M)) :=
      add_le_add (add_le_add h1 h2) h3
    _ = M * (ε / (2 * M)) := by dsimp [M]; ring
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

theorem continuous_const_smul_bicomplex (μ : Bicomplex ℝ) : Continuous fun x : X ↦ μ • x :=
  continuous_smul_bicomplex.comp (continuous_const.prodMk continuous_id)

theorem lipschitz_hnorm : LipschitzWith 1 (hnorm : X → SplitComplex ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← SplitComplex.norm_habs (hnorm x - hnorm y), norm_eq_norm_hnorm (x - y)]
  exact SplitComplex.norm_le_norm_of_nonneg_of_le (SplitComplex.habs_nonneg _)
    (habs_hnorm_sub_hnorm_le x y)

@[continuity, fun_prop]
theorem continuous_hnorm : Continuous (hnorm : X → SplitComplex ℝ) :=
  lipschitz_hnorm.continuous

/-- Construct a `NormedAddCommGroup` on a `Bicomplex ℝ`-module from a definite hyperbolic norm
$n : Y \to \mathbb{D}^+$ via `‖y‖ := ‖n y‖`. -/
@[expose, instance_reducible]
def normedAddCommGroupOfHNorm {Y : Type*} [AddCommGroup Y] [Module (Bicomplex ℝ) Y]
    (n : Y → SplitComplex ℝ) (hdef : ∀ y : Y, n y = 0 → y = 0)
    (hsmul : ∀ (μ : Bicomplex ℝ) (y : Y), n (μ • y) = Bicomplex.hmod μ * n y)
    (hadd : ∀ y z : Y, n (y + z) ≤ n y + n z) : NormedAddCommGroup Y :=
  let hs : HyperbolicSeminorm Y := ⟨n, hsmul, hadd⟩
  AddGroupNorm.toNormedAddCommGroup
    { toFun y := ‖n y‖
      map_zero' := by have h0 : n 0 = 0 := hs.map_zero; simp [h0]
      add_le' y z :=
        (SplitComplex.norm_le_norm_of_nonneg_of_le (hs.apply_nonneg _) (hadd y z)).trans
          (norm_add_le _ _)
      neg' y := by have hn : n (-y) = n y := hs.map_neg y; simp [hn]
      eq_zero_of_map_eq_zero' y hy := hdef y (norm_eq_zero.mp hy) }

/-- Construct a `HyperbolicNormedModule` instance matching `normedAddCommGroupOfHNorm`. -/
@[expose, instance_reducible]
def ofHNorm {Y : Type*} [AddCommGroup Y] [instM : Module (Bicomplex ℝ) Y]
    (n : Y → SplitComplex ℝ) (hdef : ∀ y : Y, n y = 0 → y = 0)
    (hsmul : ∀ (μ : Bicomplex ℝ) (y : Y), n (μ • y) = Bicomplex.hmod μ * n y)
    (hadd : ∀ y z : Y, n (y + z) ≤ n y + n z) :
    @HyperbolicNormedModule Y (normedAddCommGroupOfHNorm n hdef hsmul hadd) instM :=
  @HyperbolicNormedModule.mk Y (normedAddCommGroupOfHNorm n hdef hsmul hadd) instM n hsmul hadd
    (fun _ ↦ rfl)

/-- Idempotent pseudoinverse normalization recovers $x$:
$\iota_{\mathbb{D}}(\|x\|_{\mathbb{D}}\,\|x\|_{\mathbb{D}}^\dagger)\cdot x = x$ for every $x \in X$
(including zero-divisor norms). -/
theorem coeHyperbolic_hnorm_mul_pseudoInv_smul (x : X) :
    Bicomplex.coeHyperbolic (hnorm x * SplitComplex.pseudoInv (hnorm x)) • x = x := by
  set γ := hnorm x * SplitComplex.pseudoInv (hnorm x)
  have he₁ : (Bicomplex.coeHyperbolic γ * (Bicomplex.ePlus : Bicomplex ℝ)) • x =
      (Bicomplex.ePlus : Bicomplex ℝ) • x := by
    by_cases h1 : 0 < hnorm₁ x
    · have hγ : SplitComplex.idempPlus γ = 1 := by
        simpa [γ, mul_comm, hnorm₁_def] using SplitComplex.idempPlus_pseudoInv_mul_of_pos h1
      have hmul : Bicomplex.coeHyperbolic γ * (Bicomplex.ePlus : Bicomplex ℝ) = Bicomplex.ePlus :=
        Bicomplex.ext_peirce (by simp [hγ]) (by simp)
      rw [hmul]
    · have h10 : hnorm₁ x = 0 := le_antisymm (not_lt.mp h1) (hnorm₁_nonneg x)
      have he0 : (Bicomplex.ePlus : Bicomplex ℝ) • x = 0 := by
        rw [← hnorm_eq_zero_iff, hnorm_smul, Bicomplex.hmod_ePlus]
        exact SplitComplex.ext_idempotent (by simp [← hnorm₁_def, h10]) (by simp)
      rw [mul_smul, he0, smul_zero]
  have he₂ : (Bicomplex.coeHyperbolic γ * (Bicomplex.eMinus : Bicomplex ℝ)) • x =
      (Bicomplex.eMinus : Bicomplex ℝ) • x := by
    by_cases h2 : 0 < hnorm₂ x
    · have hγ : SplitComplex.idempMinus γ = 1 := by
        simpa [γ, mul_comm, hnorm₂_def] using SplitComplex.idempMinus_pseudoInv_mul_of_pos h2
      have hmul :
          Bicomplex.coeHyperbolic γ * (Bicomplex.eMinus : Bicomplex ℝ) = Bicomplex.eMinus :=
        Bicomplex.ext_peirce (by simp) (by simp [hγ])
      rw [hmul]
    · have h20 : hnorm₂ x = 0 := le_antisymm (not_lt.mp h2) (hnorm₂_nonneg x)
      have he0 : (Bicomplex.eMinus : Bicomplex ℝ) • x = 0 := by
        rw [← hnorm_eq_zero_iff, hnorm_smul, Bicomplex.hmod_eMinus]
        exact SplitComplex.ext_idempotent (by simp) (by simp [← hnorm₂_def, h20])
      rw [mul_smul, he0, smul_zero]
  calc
    Bicomplex.coeHyperbolic γ • x
        = (Bicomplex.coeHyperbolic γ * ((Bicomplex.ePlus : Bicomplex ℝ) + Bicomplex.eMinus)) •
            x := by rw [Bicomplex.ePlus_add_eMinus, mul_one]
    _ = (Bicomplex.coeHyperbolic γ * (Bicomplex.ePlus : Bicomplex ℝ)) • x +
          (Bicomplex.coeHyperbolic γ * (Bicomplex.eMinus : Bicomplex ℝ)) • x := by
          rw [mul_add, add_smul]
    _ = (Bicomplex.ePlus : Bicomplex ℝ) • x + (Bicomplex.eMinus : Bicomplex ℝ) • x := by
          rw [he₁, he₂]
    _ = x := by rw [← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]

/-! #### Hyperbolic open and closed balls -/

/-- Hyperbolic open ball $B_{\mathbb{D}}(x_0, \delta) = \{x \in X \mid \|x - x_0\|_{\mathbb{D}}
\prec \delta\}$. -/
def hyperbolicOpenBall (x₀ : X) (δ : SplitComplex ℝ) : Set X :=
  {x : X | hnorm (x - x₀) ≺ δ}

/-- Hyperbolic closed ball $B_{\mathbb{D}}[x_0, \rho] = \{x \in X \mid \|x - x_0\|_{\mathbb{D}}
\le \rho\}$. -/
def hyperbolicClosedBall (x₀ : X) (ρ : SplitComplex ℝ) : Set X :=
  {x : X | hnorm (x - x₀) ≤ ρ}

lemma hyperbolicOpenBall_def (x₀ : X) (δ : SplitComplex ℝ) :
    hyperbolicOpenBall x₀ δ = {x : X | hnorm (x - x₀) ≺ δ} := by rfl

lemma hyperbolicClosedBall_def (x₀ : X) (ρ : SplitComplex ℝ) :
    hyperbolicClosedBall x₀ ρ = {x : X | hnorm (x - x₀) ≤ ρ} := by rfl

theorem mem_hyperbolicOpenBall {x₀ x : X} {δ : SplitComplex ℝ} :
    x ∈ hyperbolicOpenBall x₀ δ ↔ hnorm (x - x₀) ≺ δ := Iff.rfl

theorem mem_hyperbolicClosedBall {x₀ x : X} {ρ : SplitComplex ℝ} :
    x ∈ hyperbolicClosedBall x₀ ρ ↔ hnorm (x - x₀) ≤ ρ := Iff.rfl

theorem mem_hyperbolicClosedBall_self {x₀ : X} {ρ : SplitComplex ℝ} (hρ : 0 ≤ ρ) :
    x₀ ∈ hyperbolicClosedBall x₀ ρ := by
  simpa [mem_hyperbolicClosedBall] using hρ

theorem isOpen_hyperbolicOpenBall (x₀ : X) (δ : SplitComplex ℝ) :
    IsOpen (hyperbolicOpenBall x₀ δ) := by
  have hpre : hyperbolicOpenBall x₀ δ =
      (fun x : X ↦ hnorm (x - x₀)) ⁻¹'
        (SplitComplex.idempEquivCLE ⁻¹'
          (Set.Iio (SplitComplex.idempPlus δ) ×ˢ Set.Iio (SplitComplex.idempMinus δ))) := by
    ext x
    simp [mem_hyperbolicOpenBall, SplitComplex.strictLt_iff]
  rw [hpre]
  exact ((isOpen_Iio.prod isOpen_Iio).preimage SplitComplex.idempEquivCLE.continuous).preimage
    (continuous_hnorm.comp (continuous_id.sub continuous_const))

theorem isClosed_hyperbolicClosedBall (x₀ : X) (ρ : SplitComplex ℝ) :
    IsClosed (hyperbolicClosedBall x₀ ρ) := by
  have hpre : hyperbolicClosedBall x₀ ρ =
      (fun x : X ↦ hnorm (x - x₀)) ⁻¹'
        (SplitComplex.idempEquivCLE ⁻¹'
          (Set.Iic (SplitComplex.idempPlus ρ) ×ˢ Set.Iic (SplitComplex.idempMinus ρ))) := by
    ext x
    simp [mem_hyperbolicClosedBall, SplitComplex.le_def]
  rw [hpre]
  exact ((isClosed_Iic.prod isClosed_Iic).preimage SplitComplex.idempEquivCLE.continuous).preimage
    (continuous_hnorm.comp (continuous_id.sub continuous_const))

theorem hyperbolicOpenBall_algebraMap_subset_ball (x₀ : X) (r : ℝ) :
    hyperbolicOpenBall x₀ (algebraMap ℝ (SplitComplex ℝ) r) ⊆ Metric.ball x₀ r := by
  intro x hx
  rw [mem_hyperbolicOpenBall, SplitComplex.strictLt_iff, SplitComplex.idempPlus_algebraMap,
    SplitComplex.idempMinus_algebraMap] at hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_idempMaxNorm (x - x₀)).trans_lt
    (by rw [idempMaxNorm_eq_max, max_lt_iff]; exact ⟨hx.1, hx.2⟩)

theorem hyperbolicClosedBall_algebraMap_subset_closedBall (x₀ : X) (r : ℝ) :
    hyperbolicClosedBall x₀ (algebraMap ℝ (SplitComplex ℝ) r) ⊆ Metric.closedBall x₀ r := by
  intro x hx
  rw [mem_hyperbolicClosedBall, SplitComplex.le_def, SplitComplex.idempPlus_algebraMap,
    SplitComplex.idempMinus_algebraMap] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_idempMaxNorm (x - x₀)).trans
    (by rw [idempMaxNorm_eq_max, max_le_iff]; exact ⟨hx.1, hx.2⟩)

theorem ball_subset_hyperbolicOpenBall (x₀ : X) (δ : SplitComplex ℝ) :
    Metric.ball x₀ (min (SplitComplex.idempPlus δ) (SplitComplex.idempMinus δ) / √2) ⊆
      hyperbolicOpenBall x₀ δ := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hsqrt : √2 * ‖x - x₀‖ < min (SplitComplex.idempPlus δ) (SplitComplex.idempMinus δ) :=
    (lt_div_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp hx
  have hmax := (idempMaxNorm_le_sqrt_two_mul_norm (x - x₀)).trans_lt hsqrt
  rw [idempMaxNorm_eq_max, max_lt_iff] at hmax
  exact SplitComplex.strictLt_iff.mpr
    ⟨hmax.1.trans_le (min_le_left _ _), hmax.2.trans_le (min_le_right _ _)⟩

theorem closedBall_subset_hyperbolicClosedBall (x₀ : X) (ρ : SplitComplex ℝ) :
    Metric.closedBall x₀ (min (SplitComplex.idempPlus ρ) (SplitComplex.idempMinus ρ) / √2) ⊆
      hyperbolicClosedBall x₀ ρ := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hsqrt : √2 * ‖x - x₀‖ ≤ min (SplitComplex.idempPlus ρ) (SplitComplex.idempMinus ρ) :=
    (le_div_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp hx
  have hmax := (idempMaxNorm_le_sqrt_two_mul_norm (x - x₀)).trans hsqrt
  rw [idempMaxNorm_eq_max, max_le_iff] at hmax
  exact SplitComplex.le_def.mpr ⟨hmax.1.trans (min_le_left _ _), hmax.2.trans (min_le_right _ _)⟩

theorem hyperbolicOpenBall_subset_ball (x₀ : X) (δ : SplitComplex ℝ) :
    hyperbolicOpenBall x₀ δ ⊆ Metric.ball x₀ ‖δ‖ := by
  intro x hx
  rw [mem_hyperbolicOpenBall, SplitComplex.strictLt_iff] at hx
  rw [Metric.mem_ball, dist_eq_norm, norm_eq_sqrt_hnorm, SplitComplex.norm_eq_idemp]
  have h1 : hnorm₁ (x - x₀) ^ 2 < SplitComplex.idempPlus δ ^ 2 :=
    pow_lt_pow_left₀ hx.1 (hnorm₁_nonneg _) two_ne_zero
  have h2 : hnorm₂ (x - x₀) ^ 2 < SplitComplex.idempMinus δ ^ 2 :=
    pow_lt_pow_left₀ hx.2 (hnorm₂_nonneg _) two_ne_zero
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (add_lt_add h1 h2) zero_lt_two)

theorem nhds_basis_hyperbolicOpenBall (x₀ : X) :
    (𝓝 x₀).HasBasis (fun δ : SplitComplex ℝ ↦ (0 : SplitComplex ℝ) ≺ δ)
      (hyperbolicOpenBall x₀) := by
  refine (Metric.nhds_basis_ball).to_hasBasis ?_ ?_
  · intro r hr
    exact ⟨algebraMap ℝ (SplitComplex ℝ) r, SplitComplex.strictPos_algebraMap_iff.mpr hr,
      hyperbolicOpenBall_algebraMap_subset_ball x₀ r⟩
  · intro δ hδ
    rw [SplitComplex.strictLt_iff, SplitComplex.idempPlus_zero, SplitComplex.idempMinus_zero]
      at hδ
    exact ⟨min (SplitComplex.idempPlus δ) (SplitComplex.idempMinus δ) / √2,
      div_pos (lt_min hδ.1 hδ.2) (Real.sqrt_pos.mpr zero_lt_two),
      ball_subset_hyperbolicOpenBall x₀ δ⟩

/-! #### Convergence, Cauchy sequences, and absolute summability -/

theorem tendsto_iff_tendsto_hnorm {ι : Type*} {F : Filter ι} {u : ι → X} {x : X} :
    Tendsto u F (𝓝 x) ↔ Tendsto (fun n ↦ hnorm (u n - x)) F (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [norm_eq_norm_hnorm, ← dist_zero_right (hnorm _), ← tendsto_iff_dist_tendsto_zero]

theorem tendsto_iff_hnorm₁_hnorm₂ {ι : Type*} {F : Filter ι} {u : ι → X} {x : X} :
    Tendsto u F (𝓝 x) ↔
      Tendsto (fun n ↦ hnorm₁ (u n - x)) F (𝓝 0) ∧
        Tendsto (fun n ↦ hnorm₂ (u n - x)) F (𝓝 0) := by
  rw [tendsto_iff_tendsto_hnorm, SplitComplex.tendsto_iff_idemp]
  simp [hnorm₁_def, hnorm₂_def]

theorem tendsto_iff_forall_strictPos {ι : Type*} {F : Filter ι} {u : ι → X} {x : X} :
    Tendsto u F (𝓝 x) ↔
      ∀ ε : SplitComplex ℝ, (0 : SplitComplex ℝ) ≺ ε → ∀ᶠ n in F, hnorm (u n - x) ≺ ε := by
  rw [(nhds_basis_hyperbolicOpenBall x).tendsto_right_iff]
  rfl

theorem cauchySeq_iff_hnorm₁_hnorm₂ {u : ℕ → X} :
    CauchySeq u ↔
      (∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, hnorm₁ (u m - u n) < η) ∧
        (∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, hnorm₂ (u m - u n) < η) := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h
    refine ⟨fun η hη ↦ ?_, fun η hη ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h (η / √2) (div_pos hη (Real.sqrt_pos.mpr zero_lt_two))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlt : √2 * ‖u m - u n‖ < η :=
        (lt_div_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp (dist_eq_norm (u m) (u n) ▸ hN m hm n hn)
      exact (hnorm₁_le_sqrt_two_mul_norm _).trans_lt hlt
    · obtain ⟨N, hN⟩ := h (η / √2) (div_pos hη (Real.sqrt_pos.mpr zero_lt_two))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlt : √2 * ‖u m - u n‖ < η :=
        (lt_div_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp (dist_eq_norm (u m) (u n) ▸ hN m hm n hn)
      exact (hnorm₂_le_sqrt_two_mul_norm _).trans_lt hlt
  · rintro ⟨h₁, h₂⟩ η hη
    obtain ⟨N₁, hN₁⟩ := h₁ η hη
    obtain ⟨N₂, hN₂⟩ := h₂ η hη
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (norm_le_idempMaxNorm (u m - u n)).trans_lt ?_
    rw [idempMaxNorm_eq_max, max_lt_iff]
    exact ⟨hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn),
      hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)⟩

theorem cauchySeq_iff_forall_strictPos {u : ℕ → X} :
    CauchySeq u ↔
      ∀ ε : SplitComplex ℝ, (0 : SplitComplex ℝ) ≺ ε →
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, hnorm (u m - u n) ≺ ε := by
  constructor
  · intro hu ε hε
    rw [SplitComplex.strictLt_iff, SplitComplex.idempPlus_zero,
      SplitComplex.idempMinus_zero] at hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu
      (min (SplitComplex.idempPlus ε) (SplitComplex.idempMinus ε) / √2)
      (div_pos (lt_min hε.1 hε.2) (Real.sqrt_pos.mpr zero_lt_two))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : √2 * ‖u m - u n‖ < min (SplitComplex.idempPlus ε) (SplitComplex.idempMinus ε) :=
      (lt_div_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp (dist_eq_norm (u m) (u n) ▸ hN m hm n hn)
    have hmax := (idempMaxNorm_le_sqrt_two_mul_norm (u m - u n)).trans_lt hlt
    rw [idempMaxNorm_eq_max, max_lt_iff] at hmax
    exact SplitComplex.strictLt_iff.mpr
      ⟨hmax.1.trans_le (min_le_left _ _), hmax.2.trans_le (min_le_right _ _)⟩
  · intro h
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := h (algebraMap ℝ (SplitComplex ℝ) η)
      (SplitComplex.strictPos_algebraMap_iff.mpr hη)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [SplitComplex.strictLt_iff, SplitComplex.idempPlus_algebraMap,
      SplitComplex.idempMinus_algebraMap] at hlt
    rw [dist_eq_norm]
    exact (norm_le_idempMaxNorm (u m - u n)).trans_lt
      (by rw [idempMaxNorm_eq_max, max_lt_iff]; exact ⟨hlt.1, hlt.2⟩)

/-- A hyperbolic normed $\mathbb{BC}$-module is complete in its metric topology if and only if
every hyperbolic-Cauchy sequence converges with respect to `hnorm`. -/
theorem completeSpace_iff_hyperbolicCauchy :
    CompleteSpace X ↔
      ∀ u : ℕ → X,
        (∀ ε : SplitComplex ℝ, (0 : SplitComplex ℝ) ≺ ε →
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, hnorm (u m - u n) ≺ ε) →
        ∃ x : X, ∀ ε : SplitComplex ℝ, (0 : SplitComplex ℝ) ≺ ε →
          ∀ᶠ n in atTop, hnorm (u n - x) ≺ ε := by
  constructor
  · intro _ u hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_iff_forall_strictPos.mpr hu)
    exact ⟨x, tendsto_iff_forall_strictPos.mp hx⟩
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨x, hx⟩ := h u (cauchySeq_iff_forall_strictPos.mp hu)
    exact ⟨x, tendsto_iff_forall_strictPos.mpr hx⟩

/-- In an $\mathrm{F}$-$\mathbb{BC}$ module, every $\mathbb{D}$-absolutely summable series
converges and satisfies the countable triangle inequality. -/
theorem hasSum_of_summable_hnorm [CompleteSpace X] {x : ℕ → X}
    (hx : Summable (fun n ↦ hnorm (x n))) :
    ∃ s : X, HasSum x s ∧ hnorm s ≤ ∑' n, hnorm (x n) := by
  have hreal : Summable (fun n ↦ ‖x n‖) := by
    obtain ⟨h1, h2⟩ := SplitComplex.summable_iff_idemp.mp hx
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_le_hnorm₁_add_hnorm₂ (x n)) (h1.add h2)
  have hsum : Summable x := hreal.of_norm
  refine ⟨∑' n, x n, hsum.hasSum, ?_⟩
  have hlim₁ : Tendsto (fun N ↦ hnorm (∑ n ∈ Finset.range N, x n)) atTop
      (𝓝 (hnorm (∑' n, x n))) :=
    continuous_hnorm.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat
  have hlim₂ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, hnorm (x n)) atTop
      (𝓝 (∑' n, hnorm (x n))) :=
    hx.hasSum.tendsto_sum_nat
  exact SplitComplex.le_of_tendsto_le hlim₁ hlim₂
    (Eventually.of_forall fun N ↦ hnorm_sum_le (Finset.range N) x)

end Core

end HyperbolicNormedModule

namespace HyperbolicSeminorm

open HyperbolicNormedModule

section Continuity

variable {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]

/-- Continuity characterization for hyperbolic seminorms: $p_{\mathbb{D}}$ is continuous iff
$\exists \alpha \in \mathbb{D}^+$ such that $p_{\mathbb{D}}(x) \le \alpha \|x\|_{\mathbb{D}}$ for
all $x \in X$. -/
theorem continuous_iff_exists_bound (p : HyperbolicSeminorm X) :
    Continuous p ↔ ∃ α : SplitComplex ℝ, 0 ≤ α ∧ ∀ x : X, p x ≤ α * hnorm x := by
  constructor
  · intro hp
    have hnhds : Metric.ball (p (0 : X)) (1 / √2) ∈ 𝓝 (p (0 : X)) :=
      Metric.ball_mem_nhds _ (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hnhds)
    let r₀ : ℝ := r / 2
    have hr₀ : 0 < r₀ := half_pos hr
    refine ⟨algebraMap ℝ (SplitComplex ℝ) r₀⁻¹,
      SplitComplex.algebraMap_nonneg_iff.mpr (by positivity), fun x ↦ ?_⟩
    let lam : SplitComplex ℝ := SplitComplex.pseudoInv (hnorm x)
    let v : X := Bicomplex.coeHyperbolic lam • x
    let u : X := Bicomplex.coeHyperbolic (algebraMap ℝ (SplitComplex ℝ) r₀) • v
    have hv_le : hnorm v ≤ 1 := by
      dsimp only [v]
      rw [hnorm_smul, Bicomplex.hmod_coeHyperbolic_of_nonneg (SplitComplex.pseudoInv_nonneg _)]
      exact SplitComplex.pseudoInv_mul_le_one (hnorm_nonneg x)
    have hu_hnorm : hnorm u ≤ algebraMap ℝ (SplitComplex ℝ) r₀ := by
      have h0 : (0 : SplitComplex ℝ) ≤ algebraMap ℝ (SplitComplex ℝ) r₀ :=
        SplitComplex.algebraMap_nonneg_iff.mpr hr₀.le
      rw [hnorm_smul, Bicomplex.hmod_coeHyperbolic_of_nonneg h0]
      simpa using mul_le_mul_of_nonneg_left hv_le h0
    have hu_norm : ‖u‖ ≤ r₀ := by
      rw [norm_eq_norm_hnorm]
      have hn := SplitComplex.norm_le_norm_of_nonneg_of_le (hnorm_nonneg u) hu_hnorm
      simpa [SplitComplex.norm_ofReal, abs_of_nonneg hr₀.le] using hn
    have hu_mem : u ∈ Metric.ball (0 : X) r := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [r₀] at hu_norm
      linarith
    have hpu_norm : ‖p u‖ < 1 / √2 := by
      have := hball hu_mem
      simpa [p.map_zero, Metric.mem_ball, dist_eq_norm] using this
    have hpu_le : p u ≤ 1 := by
      have hmax : SplitComplex.idempMaxNorm (p u) ≤ 1 := by
        have hm := (SplitComplex.idempMaxNorm_le_sqrt_two_mul_norm (p u)).trans
          (mul_le_mul_of_nonneg_left hpu_norm.le (by positivity))
        rwa [mul_one_div_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two)] at hm
      have h1 := SplitComplex.le_algebraMap_idempMaxNorm (p u)
      rw [SplitComplex.habs_of_nonneg (p.apply_nonneg u)] at h1
      exact h1.trans ((SplitComplex.algebraMap_mono hmax).trans (by simp))
    have hpu_eq : p u = algebraMap ℝ (SplitComplex ℝ) r₀ * p v := by
      have h0 : (0 : SplitComplex ℝ) ≤ algebraMap ℝ (SplitComplex ℝ) r₀ :=
        SplitComplex.algebraMap_nonneg_iff.mpr hr₀.le
      rw [map_smul_hmod, Bicomplex.hmod_coeHyperbolic_of_nonneg h0]
    have hpv_le : p v ≤ algebraMap ℝ (SplitComplex ℝ) r₀⁻¹ := by
      have hpos : (0 : SplitComplex ℝ) ≤ algebraMap ℝ (SplitComplex ℝ) r₀⁻¹ :=
        SplitComplex.algebraMap_nonneg_iff.mpr (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (hpu_eq ▸ hpu_le) hpos
      have hinv :
          algebraMap ℝ (SplitComplex ℝ) r₀⁻¹ * algebraMap ℝ (SplitComplex ℝ) r₀ = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hr₀.ne', map_one]
      simpa [← mul_assoc, hinv] using hmul
    have hx_eq : Bicomplex.coeHyperbolic (hnorm x) • v = x := by
      dsimp [v]
      rw [← mul_smul, ← map_mul]
      exact coeHyperbolic_hnorm_mul_pseudoInv_smul x
    calc
      p x = p (Bicomplex.coeHyperbolic (hnorm x) • v) := by rw [hx_eq]
      _ = hnorm x * p v := by
        rw [map_smul_hmod, Bicomplex.hmod_coeHyperbolic_of_nonneg (hnorm_nonneg x)]
      _ ≤ hnorm x * algebraMap ℝ (SplitComplex ℝ) r₀⁻¹ :=
        mul_le_mul_of_nonneg_left hpv_le (hnorm_nonneg x)
      _ = algebraMap ℝ (SplitComplex ℝ) r₀⁻¹ * hnorm x := mul_comm _ _
  · rintro ⟨α, _, hbound⟩
    refine LipschitzWith.continuous (K := ⟨√2 * ‖α‖, by positivity⟩)
      (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    change dist (p x) (p y) ≤ (√2 * ‖α‖) * dist x y
    rw [dist_eq_norm, dist_eq_norm, ← SplitComplex.norm_habs (p x - p y)]
    have h1 := SplitComplex.norm_le_norm_of_nonneg_of_le (SplitComplex.habs_nonneg _)
      ((p.habs_sub_le x y).trans (hbound (x - y)))
    exact h1.trans ((SplitComplex.norm_mul_le α (hnorm (x - y))).trans_eq
      (by rw [← norm_eq_norm_hnorm (x - y)]))

end Continuity

section CountableSubadditive

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module (Bicomplex ℝ) X]

/-- Continuous hyperbolic seminorms are countably subadditive. -/
theorem countable_subadditive_of_continuous {p : HyperbolicSeminorm X} (hp : Continuous p)
    {x : ℕ → X} {s : X} (hs : HasSum x s) (hsum : Summable (fun n ↦ p (x n))) :
    p s ≤ ∑' n, p (x n) := by
  have hlim₁ : Tendsto (fun N ↦ p (∑ n ∈ Finset.range N, x n)) atTop (𝓝 (p s)) :=
    hp.continuousAt.tendsto.comp hs.tendsto_sum_nat
  have hlim₂ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, p (x n)) atTop (𝓝 (∑' n, p (x n))) :=
    hsum.hasSum.tendsto_sum_nat
  exact SplitComplex.le_of_tendsto_le hlim₁ hlim₂
    (Eventually.of_forall fun N ↦ p.map_sum_le (Finset.range N) x)

end CountableSubadditive

end HyperbolicSeminorm

/-! ### 3. Core `HyperbolicNormedModule` instances (`Bicomplex ℝ` and `Submodule`) -/

instance : HyperbolicNormedModule (Bicomplex ℝ) where
  hnorm := Bicomplex.hmod
  hnorm_smul μ Z := by simp [smul_eq_mul]
  hnorm_add_le := Bicomplex.hmod_add_le
  norm_eq_norm_hnorm Z := (Bicomplex.norm_hmod Z).symm

@[simp]
lemma Bicomplex.hnorm_eq_hmod (Z : Bicomplex ℝ) : HyperbolicNormedModule.hnorm Z = Z.hmod := by
  rfl

instance {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] (S : Submodule (Bicomplex ℝ) X) :
    HyperbolicNormedModule S where
  hnorm s := HyperbolicNormedModule.hnorm (s : X)
  hnorm_smul μ s := HyperbolicNormedModule.hnorm_smul μ (s : X)
  hnorm_add_le s t := HyperbolicNormedModule.hnorm_add_le (s : X) (t : X)
  norm_eq_norm_hnorm s := HyperbolicNormedModule.norm_eq_norm_hnorm (s : X)

end PaperLib

end
