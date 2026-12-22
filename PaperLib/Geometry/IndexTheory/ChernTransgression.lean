/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Form
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Chern's Intrinsic Transgression Form

This module constructs Chern's intrinsic `(2r - 1)`-form `chernTransgressionForm o hr s`
associated to a vector field `s` on an oriented smooth Riemannian `2r`-manifold (`r ≥ 1`), and
develops the iterated wedge-product algebra and `SO(2r)` frame invariance underlying Chern's
transgression identity.

* Section 1: Iterated wedge products `wedgeOneList` and `wedgeTwoList`, their permutation-sum
  evaluation formulas, smoothness, and exterior derivatives.
* Section 2: Positively oriented orthonormal frames, `SO(2r)`-invariance, and the intrinsic
  definitions of `chernPhi`, `chernCoeff`, and `chernTransgressionForm`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

/-! ### Section 1: Iterated Wedge Products of 1-Forms and 2-Forms -/

section IteratedWedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Transport a rough differential form across a propositional equality of degrees. -/
def castForm {m₁ m₂ : ℕ} (h : m₁ = m₂) (φ : RoughForm I M ℝ m₁) : RoughForm I M ℝ m₂ :=
  h ▸ φ

/-- Evaluating `castForm` reindexes the tangent vector tuple by `Fin.cast`. -/
@[simp]
theorem castForm_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (φ : RoughForm I M ℝ m₁) (x : M)
    (v : Fin m₂ → TangentSpace I x) :
    castForm h φ x v = φ x (v ∘ Fin.cast h) := by
  subst h; rfl

/-- `castForm` preserves `ContMDiffAt`. -/
theorem contMDiffAt_castForm [IsManifold I 1 M] {m₁ m₂ : ℕ} (h : m₁ = m₂) {n : WithTop ℕ∞}
    {φ : RoughForm I M ℝ m₁} {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin m₁]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin m₁]→L[ℝ] ℝ) y (φ y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin m₂]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin m₂]→L[ℝ] ℝ) y (castForm h φ y)) x := by
  subst h; exact hφ

/-- Exterior derivative commutes with `castForm`. -/
theorem mextDeriv_castForm {m₁ m₂ : ℕ} (h : m₁ = m₂) (φ : RoughForm I M ℝ m₁) (x : M)
    (v : Fin (m₂ + 1) → TangentSpace I x) :
    mextDeriv (castForm h φ) x v = mextDeriv φ x (v ∘ Fin.cast (congrArg (· + 1) h)) := by
  subst h; rfl

/-- Block-diagonal permutation on `Fin (m + n)` combining `τ₁` on `Fin m` and `τ₂` on `Fin n`. -/
private def blockPerm {m n : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr τ₁ τ₂)).trans finSumFinEquiv

private theorem blockPerm_castAdd {m n : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin n))
    (i : Fin m) : blockPerm τ₁ τ₂ (Fin.castAdd n i) = Fin.castAdd n (τ₁ i) := by
  simp [blockPerm, ← finSumFinEquiv_apply_left]

private theorem blockPerm_natAdd {m n : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin n))
    (j : Fin n) : blockPerm τ₁ τ₂ (Fin.natAdd m j) = Fin.natAdd m (τ₂ j) := by
  simp [blockPerm, ← finSumFinEquiv_apply_right]

private theorem sign_blockPerm {m n : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (blockPerm τ₁ τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  rw [blockPerm, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr]

/-- Collapsing nested signed permutation sums inside a Lee-normalized wedge product. -/
private theorem wedge_sum_perm {m n : ℕ} {α : Type*} (v : Fin (m + n) → α)
    (f : (Fin m → α) → ℝ) (g : (Fin n → α) → ℝ)
    (F : (Fin m → α) → ℝ) (G : (Fin n → α) → ℝ)
    (hf : ∀ u, f u = ∑ τ₁ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ₁ : ℝ) * F (u ∘ τ₁))
    (hg : ∀ w, g w = ∑ τ₂ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ₂ : ℝ) * G (w ∘ τ₂)) :
    (((m.factorial : ℝ) * (n.factorial : ℝ))⁻¹) *
      ∑ σ : Equiv.Perm (Fin (m + n)), (Equiv.Perm.sign σ : ℝ) *
        (f (fun i ↦ v (σ (Fin.castAdd n i))) * g (fun j ↦ v (σ (Fin.natAdd m j)))) =
      ∑ ρ : Equiv.Perm (Fin (m + n)), (Equiv.Perm.sign ρ : ℝ) *
        (F (fun i ↦ v (ρ (Fin.castAdd n i))) * G (fun j ↦ v (ρ (Fin.natAdd m j)))) := by
  have hexp :
      ∑ σ : Equiv.Perm (Fin (m + n)), (Equiv.Perm.sign σ : ℝ) *
        (f (fun i ↦ v (σ (Fin.castAdd n i))) * g (fun j ↦ v (σ (Fin.natAdd m j)))) =
      ∑ τ₁ : Equiv.Perm (Fin m), ∑ τ₂ : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (Fin (m + n)), (Equiv.Perm.sign (σ * blockPerm τ₁ τ₂) : ℝ) *
          (F (fun i ↦ v ((σ * blockPerm τ₁ τ₂) (Fin.castAdd n i))) *
            G (fun j ↦ v ((σ * blockPerm τ₁ τ₂) (Fin.natAdd m j)))) := by
    simp_rw [hf, hg, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsign : (Equiv.Perm.sign (σ * blockPerm τ₁ τ₂) : ℝ) =
        (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ) := by
      rw [map_mul, sign_blockPerm, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul,
        mul_assoc]
    have h1 : (fun i ↦ v (σ (Fin.castAdd n (τ₁ i)))) =
        fun i ↦ v ((σ * blockPerm τ₁ τ₂) (Fin.castAdd n i)) := by
      funext i; rw [Equiv.Perm.mul_apply, blockPerm_castAdd]
    have h2 : (fun j ↦ v (σ (Fin.natAdd m (τ₂ j)))) =
        fun j ↦ v ((σ * blockPerm τ₁ τ₂) (Fin.natAdd m j)) := by
      funext j; rw [Equiv.Perm.mul_apply, blockPerm_natAdd]
    rw [hsign, ← h1, ← h2]
    change (Equiv.Perm.sign σ : ℝ) *
        ((Equiv.Perm.sign τ₁ : ℝ) * F (fun i ↦ v (σ (Fin.castAdd n (τ₁ i)))) *
          ((Equiv.Perm.sign τ₂ : ℝ) * G (fun j ↦ v (σ (Fin.natAdd m (τ₂ j)))))) = _
    ring
  rw [hexp]
  have hinner : ∀ (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin n)),
      ∑ σ : Equiv.Perm (Fin (m + n)), (Equiv.Perm.sign (σ * blockPerm τ₁ τ₂) : ℝ) *
        (F (fun i ↦ v ((σ * blockPerm τ₁ τ₂) (Fin.castAdd n i))) *
          G (fun j ↦ v ((σ * blockPerm τ₁ τ₂) (Fin.natAdd m j)))) =
      ∑ ρ : Equiv.Perm (Fin (m + n)), (Equiv.Perm.sign ρ : ℝ) *
        (F (fun i ↦ v (ρ (Fin.castAdd n i))) * G (fun j ↦ v (ρ (Fin.natAdd m j)))) :=
    fun τ₁ τ₂ ↦ Equiv.sum_comp (Equiv.mulRight (blockPerm τ₁ τ₂)) (fun ρ ↦
      (Equiv.Perm.sign ρ : ℝ) *
        (F (fun i ↦ v (ρ (Fin.castAdd n i))) * G (fun j ↦ v (ρ (Fin.natAdd m j)))))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hm, hn]

/-- Iterated wedge product `α 0 ∧ α 1 ∧ ⋯ ∧ α (a - 1)` of a family of 1-forms. -/
def wedgeOneList : ∀ a : ℕ, (Fin a → RoughForm I M ℝ 1) → RoughForm I M ℝ a
  | 0, _ => RoughForm.ofFunction I (fun _ ↦ (1 : ℝ))
  | a + 1, α => (wedgeOneList a (fun i ↦ α i.castSucc)).wedge (α (Fin.last a))

/-- Iterated wedge product `β 0 ∧ β 1 ∧ ⋯ ∧ β (b - 1)` of a family of 2-forms. -/
def wedgeTwoList : ∀ b : ℕ, (Fin b → RoughForm I M ℝ 2) → RoughForm I M ℝ (2 * b)
  | 0, _ => RoughForm.ofFunction I (fun _ ↦ (1 : ℝ))
  | b + 1, β => (wedgeTwoList b (fun i ↦ β i.castSucc)).wedge (β (Fin.last b))

@[simp]
theorem wedgeOneList_zero (α : Fin 0 → RoughForm I M ℝ 1) :
    wedgeOneList 0 α = RoughForm.ofFunction I (fun _ ↦ (1 : ℝ)) := by rfl

theorem wedgeOneList_succ (a : ℕ) (α : Fin (a + 1) → RoughForm I M ℝ 1) :
    wedgeOneList (a + 1) α = (wedgeOneList a (fun i ↦ α i.castSucc)).wedge (α (Fin.last a)) := by
  rfl

@[simp]
theorem wedgeTwoList_zero (β : Fin 0 → RoughForm I M ℝ 2) :
    wedgeTwoList 0 β = RoughForm.ofFunction I (fun _ ↦ (1 : ℝ)) := by rfl

theorem wedgeTwoList_succ (b : ℕ) (β : Fin (b + 1) → RoughForm I M ℝ 2) :
    wedgeTwoList (b + 1) β = (wedgeTwoList b (fun i ↦ β i.castSucc)).wedge (β (Fin.last b)) := by
  rfl

/-- Explicit signed permutation sum for `wedgeOneList`. -/
theorem wedgeOneList_apply (a : ℕ) (α : Fin a → RoughForm I M ℝ 1) (x : M)
    (v : Fin a → TangentSpace I x) :
    wedgeOneList a α x v =
      ∑ τ : Equiv.Perm (Fin a), (Equiv.Perm.sign τ : ℝ) *
        ∏ j : Fin a, α j x ![v (τ j)] := by
  induction a with
  | zero =>
    simp [wedgeOneList, RoughForm.ofFunction_apply]
  | succ a ih =>
    rw [wedgeOneList, RoughForm.wedge_apply, smul_eq_mul]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    have h1 : ∀ u : Fin a → TangentSpace I x,
        wedgeOneList a (fun i ↦ α i.castSucc) x u =
          ∑ τ₁ : Equiv.Perm (Fin a), (Equiv.Perm.sign τ₁ : ℝ) *
            ∏ j : Fin a, α j.castSucc x ![u (τ₁ j)] := fun u ↦ ih _ u
    have h2 : ∀ w : Fin 1 → TangentSpace I x,
        α (Fin.last a) x w =
          ∑ τ₂ : Equiv.Perm (Fin 1), (Equiv.Perm.sign τ₂ : ℝ) *
            α (Fin.last a) x ![w (τ₂ 0)] := fun w ↦ by
      have hsub : ∀ τ₂ : Equiv.Perm (Fin 1), τ₂ = 1 := fun τ₂ ↦ Subsingleton.elim τ₂ 1
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1)) (fun τ₂ _ hne ↦ absurd (hsub τ₂) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq]
      exact congrArg (α (Fin.last a) x) (funext fun i ↦ by fin_cases i; rfl)
    have hsum := wedge_sum_perm v
      (fun u ↦ wedgeOneList a (fun i ↦ α i.castSucc) x u)
      (fun w ↦ α (Fin.last a) x w)
      (fun u ↦ ∏ j : Fin a, α j.castSucc x ![u j])
      (fun w ↦ α (Fin.last a) x ![w 0]) h1 h2
    rw [hsum]
    refine Finset.sum_congr rfl fun ρ _ ↦ congrArg _ ?_
    rw [Fin.prod_univ_castSucc]
    rfl

/-- Explicit signed permutation sum for `wedgeTwoList`. -/
theorem wedgeTwoList_apply (b : ℕ) (β : Fin b → RoughForm I M ℝ 2) (x : M)
    (v : Fin (2 * b) → TangentSpace I x) :
    wedgeTwoList b β x v =
      (1 / (2 : ℝ) ^ b) * ∑ τ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ : ℝ) *
        ∏ c : Fin b, β c x ![v (τ ⟨2 * c.val, by omega⟩), v (τ ⟨2 * c.val + 1, by omega⟩)] := by
  induction b with
  | zero =>
    simp [wedgeTwoList, RoughForm.ofFunction_apply]
  | succ b ih =>
    rw [wedgeTwoList, RoughForm.wedge_apply, smul_eq_mul]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    have h2 : ∀ w : Fin 2 → TangentSpace I x,
        β (Fin.last b) x w =
          (1 / (2 : ℝ)) * ∑ τ₂ : Equiv.Perm (Fin 2), (Equiv.Perm.sign τ₂ : ℝ) *
            β (Fin.last b) x ![w (τ₂ 0), w (τ₂ 1)] := fun w ↦ by
      have hswap_ne : Equiv.swap (0 : Fin 2) 1 ≠ 1 :=
        Equiv.swap_eq_one_iff.not.mpr Fin.zero_ne_one
      rw [Equiv.Perm.univ_fin_two, Finset.sum_pair hswap_ne.symm]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg,
        neg_mul, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
      have hswap : β (Fin.last b) x ![w 1, w 0] = -β (Fin.last b) x ![w 0, w 1] := by
        have h := (β (Fin.last b) x).map_swap ![w 0, w 1] (by decide : (0 : Fin 2) ≠ 1)
        have hupd : Function.update (Function.update ![w 0, w 1] 0 (w 1)) 1 (w 0) =
            ![w 1, w 0] := funext fun i ↦ by fin_cases i <;> rfl
        simpa [hupd] using h
      conv_lhs => rw [hw]
      rw [hswap]
      ring
    have hpull :
        ∑ σ : Equiv.Perm (Fin (2 * b + 2)), (Equiv.Perm.sign σ : ℝ) *
          (wedgeTwoList b (fun i ↦ β i.castSucc) x (fun i ↦ v (σ (Fin.castAdd 2 i))) *
            β (Fin.last b) x (fun j ↦ v (σ (Fin.natAdd (2 * b) j)))) =
        (1 / (2 : ℝ) ^ b) * (1 / 2) *
          ∑ σ : Equiv.Perm (Fin (2 * b + 2)), (Equiv.Perm.sign σ : ℝ) *
            ((∑ τ₁ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ₁ : ℝ) *
                ∏ c : Fin b, β c.castSucc x
                  ![v (σ (Fin.castAdd 2 (τ₁ ⟨2 * c.val, by omega⟩))),
                    v (σ (Fin.castAdd 2 (τ₁ ⟨2 * c.val + 1, by omega⟩)))]) *
              (∑ τ₂ : Equiv.Perm (Fin 2), (Equiv.Perm.sign τ₂ : ℝ) *
                β (Fin.last b) x
                  ![v (σ (Fin.natAdd (2 * b) (τ₂ 0))), v (σ (Fin.natAdd (2 * b) (τ₂ 1)))])) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [ih (fun i ↦ β i.castSucc) (fun i ↦ v (σ (Fin.castAdd 2 i))),
        h2 (fun j ↦ v (σ (Fin.natAdd (2 * b) j)))]
      ring
    rw [hpull]
    have hsum := wedge_sum_perm (m := 2 * b) (n := 2) v
      (fun u : Fin (2 * b) → TangentSpace I x ↦
        ∑ τ₁ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ₁ : ℝ) *
          ∏ c : Fin b, β c.castSucc x
            ![u (τ₁ ⟨2 * c.val, by have := c.isLt; omega⟩),
              u (τ₁ ⟨2 * c.val + 1, by have := c.isLt; omega⟩)])
      (fun w : Fin 2 → TangentSpace I x ↦
        ∑ τ₂ : Equiv.Perm (Fin 2), (Equiv.Perm.sign τ₂ : ℝ) *
          β (Fin.last b) x ![w (τ₂ 0), w (τ₂ 1)])
      (fun u : Fin (2 * b) → TangentSpace I x ↦ ∏ c : Fin b, β c.castSucc x
        ![u ⟨2 * c.val, by have := c.isLt; omega⟩, u ⟨2 * c.val + 1, by have := c.isLt; omega⟩])
      (fun w : Fin 2 → TangentSpace I x ↦ β (Fin.last b) x ![w 0, w 1])
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hrearr :
        ((((2 * b).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))⁻¹) *
          ((1 / (2 : ℝ) ^ b) * (1 / 2) *
            ∑ σ : Equiv.Perm (Fin (2 * b + 2)), (Equiv.Perm.sign σ : ℝ) *
              ((∑ τ₁ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ₁ : ℝ) *
                  ∏ c : Fin b, β c.castSucc x
                    ![v (σ (Fin.castAdd 2 (τ₁ ⟨2 * c.val, by have := c.isLt; omega⟩))),
                      v (σ (Fin.castAdd 2 (τ₁ ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))]) *
                (∑ τ₂ : Equiv.Perm (Fin 2), (Equiv.Perm.sign τ₂ : ℝ) *
                  β (Fin.last b) x
                    ![v (σ (Fin.natAdd (2 * b) (τ₂ 0))),
                      v (σ (Fin.natAdd (2 * b) (τ₂ 1)))]))) =
        (1 / (2 : ℝ) ^ (b + 1)) *
          ((((2 * b).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin (2 * b + 2)), (Equiv.Perm.sign σ : ℝ) *
              ((∑ τ₁ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ₁ : ℝ) *
                  ∏ c : Fin b, β c.castSucc x
                    ![v (σ (Fin.castAdd 2 (τ₁ ⟨2 * c.val, by have := c.isLt; omega⟩))),
                      v (σ (Fin.castAdd 2 (τ₁ ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))]) *
                (∑ τ₂ : Equiv.Perm (Fin 2), (Equiv.Perm.sign τ₂ : ℝ) *
                  β (Fin.last b) x
                    ![v (σ (Fin.natAdd (2 * b) (τ₂ 0))),
                      v (σ (Fin.natAdd (2 * b) (τ₂ 1)))]))) := by
      rw [pow_succ]; ring
    rw [hrearr, hsum]
    refine congrArg ((1 / (2 : ℝ) ^ (b + 1)) * ·) (Finset.sum_congr rfl fun ρ _ ↦ congrArg _ ?_)
    rw [Fin.prod_univ_castSucc]
    rfl

/-- Master pointwise permutation-sum formula for `(wedgeOneList a α) ∧ (wedgeTwoList b β)`. -/
theorem wedgeOneList_wedge_wedgeTwoList_apply (a b : ℕ)
    (α : Fin a → RoughForm I M ℝ 1) (β : Fin b → RoughForm I M ℝ 2) (x : M)
    (v : Fin (a + 2 * b) → TangentSpace I x) :
    ((wedgeOneList a α).wedge (wedgeTwoList b β)) x v =
      (1 / (2 : ℝ) ^ b) * ∑ τ : Equiv.Perm (Fin (a + 2 * b)), (Equiv.Perm.sign τ : ℝ) *
        ((∏ j : Fin a, α j x ![v (τ (Fin.castAdd (2 * b) j))]) *
          ∏ c : Fin b, β c x
            ![v (τ (Fin.natAdd a ⟨2 * c.val, by omega⟩)),
              v (τ (Fin.natAdd a ⟨2 * c.val + 1, by omega⟩))]) := by
  rw [RoughForm.wedge_apply, smul_eq_mul]
  simp_rw [Units.smul_def, zsmul_eq_mul, wedgeOneList_apply, wedgeTwoList_apply]
  have hpull :
      (((a.factorial : ℝ) * ((2 * b).factorial : ℝ))⁻¹) *
        ∑ σ : Equiv.Perm (Fin (a + 2 * b)), (Equiv.Perm.sign σ : ℝ) *
          ((∑ τ₁ : Equiv.Perm (Fin a), (Equiv.Perm.sign τ₁ : ℝ) *
              ∏ j : Fin a, α j x ![v (σ (Fin.castAdd (2 * b) (τ₁ j)))]) *
            ((1 / (2 : ℝ) ^ b) *
              ∑ τ₂ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ₂ : ℝ) *
                ∏ c : Fin b, β c x
                  ![v (σ (Fin.natAdd a (τ₂ ⟨2 * c.val, by omega⟩))),
                    v (σ (Fin.natAdd a (τ₂ ⟨2 * c.val + 1, by omega⟩)))])) =
      (1 / (2 : ℝ) ^ b) *
        ((((a.factorial : ℝ) * ((2 * b).factorial : ℝ))⁻¹) *
          ∑ σ : Equiv.Perm (Fin (a + 2 * b)), (Equiv.Perm.sign σ : ℝ) *
            ((∑ τ₁ : Equiv.Perm (Fin a), (Equiv.Perm.sign τ₁ : ℝ) *
                ∏ j : Fin a, α j x ![v (σ (Fin.castAdd (2 * b) (τ₁ j)))]) *
              (∑ τ₂ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ₂ : ℝ) *
                ∏ c : Fin b, β c x
                  ![v (σ (Fin.natAdd a (τ₂ ⟨2 * c.val, by omega⟩))),
                    v (σ (Fin.natAdd a (τ₂ ⟨2 * c.val + 1, by omega⟩)))]))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hpull]
  exact congrArg ((1 / (2 : ℝ) ^ b) * ·)
    (wedge_sum_perm v
      (fun u ↦ ∑ τ₁ : Equiv.Perm (Fin a), (Equiv.Perm.sign τ₁ : ℝ) *
        ∏ j : Fin a, α j x ![u (τ₁ j)])
      (fun w ↦ ∑ τ₂ : Equiv.Perm (Fin (2 * b)), (Equiv.Perm.sign τ₂ : ℝ) *
        ∏ c : Fin b, β c x ![w (τ₂ ⟨2 * c.val, by omega⟩), w (τ₂ ⟨2 * c.val + 1, by omega⟩)])
      (fun u ↦ ∏ j : Fin a, α j x ![u j])
      (fun w ↦ ∏ c : Fin b, β c x ![w ⟨2 * c.val, by omega⟩, w ⟨2 * c.val + 1, by omega⟩])
      (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- Pointwise `C^n` regularity of `wedgeOneList`. -/
theorem contMDiffAt_wedgeOneList [IsManifold I 1 M] {n : WithTop ℕ∞} {x : M} :
    ∀ (a : ℕ) (α : Fin a → RoughForm I M ℝ 1),
      (∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α i y)) x) →
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin a]→L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin a]→L[ℝ] ℝ) y (wedgeOneList a α y)) x
  | 0, _, _ => contMDiffAt_ofFunction_iff.mpr contMDiffAt_const
  | a + 1, α, hα => by
    simpa only [wedgeOneList, RoughForm.wedge_def] using
      (contMDiffAt_wedgeOneList a (fun i ↦ α i.castSucc) (fun i ↦ hα i.castSucc)).wedgeWith_form
        (ContinuousLinearMap.mul ℝ ℝ) (hα (Fin.last a))

/-- Pointwise `C^n` regularity of `wedgeTwoList`. -/
theorem contMDiffAt_wedgeTwoList [IsManifold I 1 M] {n : WithTop ℕ∞} {x : M} :
    ∀ (b : ℕ) (β : Fin b → RoughForm I M ℝ 2),
      (∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (β i y)) x) →
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (2 * b)]→L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin (2 * b)]→L[ℝ] ℝ) y (wedgeTwoList b β y)) x
  | 0, _, _ => contMDiffAt_ofFunction_iff.mpr contMDiffAt_const
  | b + 1, β, hβ => by
    rw [wedgeTwoList, RoughForm.wedge_def]
    exact (contMDiffAt_wedgeTwoList b (fun i ↦ β i.castSucc) (fun i ↦ hβ i.castSucc)
      ).wedgeWith_form (ContinuousLinearMap.mul ℝ ℝ) (hβ (Fin.last b))

/-- Pointwise vanishing of `φ ∧ ψ` when either factor vanishes at `x`. -/
private theorem wedge_apply_eq_zero_of_left {k l : ℕ} {φ : RoughForm I M ℝ k}
    {ψ : RoughForm I M ℝ l} {x : M} (hφ : φ x = 0) (v : Fin (k + l) → TangentSpace I x) :
    φ.wedge ψ x v = 0 := by
  rw [RoughForm.wedge_apply, hφ]
  simp

private theorem wedge_apply_eq_zero_of_right {k l : ℕ} {φ : RoughForm I M ℝ k}
    {ψ : RoughForm I M ℝ l} {x : M} (hψ : ψ x = 0) (v : Fin (k + l) → TangentSpace I x) :
    φ.wedge ψ x v = 0 := by
  rw [RoughForm.wedge_apply, hψ]
  simp

/-- If every 2-form in `β` has vanishing exterior derivative at `x`, then so does `wedgeTwoList`. -/
theorem mextDeriv_wedgeTwoList_eq_zero [IsManifold I 1 M] {x : M} :
    ∀ (b : ℕ) (β : Fin b → RoughForm I M ℝ 2),
      (∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (β i y)) x) →
      (∀ i, mextDeriv (β i) x = 0) →
      mextDeriv (wedgeTwoList b β) x = 0
  | 0, _, _, _ => by
    ext v
    have h := mextDeriv_ofFunction_apply (I := I) (fun _ : M ↦ (1 : ℝ)) x (v 0)
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [wedgeTwoList, hv, h]
    simp only [mfderiv_const]
    rfl
  | b + 1, β, hβ, hd => by
    ext v
    have hleft := (contMDiffAt_wedgeTwoList b (fun i ↦ β i.castSucc)
      (fun i ↦ hβ i.castSucc)).mdifferentiableAt one_ne_zero
    have hright := (hβ (Fin.last b)).mdifferentiableAt one_ne_zero
    rw [wedgeTwoList, mextDeriv_wedge hleft hright,
      wedge_apply_eq_zero_of_left (mextDeriv_wedgeTwoList_eq_zero b _ (fun i ↦ hβ i.castSucc)
        (fun i ↦ hd i.castSucc)),
      wedge_apply_eq_zero_of_right (hd (Fin.last b))]
    simp

/-- Leibniz rule for `mextDeriv (wedgeOneList (a + 1) α)`: since `d(α i)` has even degree `2`,
it moves past the remaining 1-forms to the right with no additional sign. -/
theorem mextDeriv_wedgeOneList_succ [IsManifold I 1 M] {x : M} :
    ∀ (a : ℕ) (α : Fin (a + 1) → RoughForm I M ℝ 1),
      (∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α i y)) x) →
      ∀ v : Fin (a + 2) → TangentSpace I x,
        mextDeriv (wedgeOneList (a + 1) α) x v =
          ∑ i : Fin (a + 1), (-1 : ℝ) ^ i.val *
            ((wedgeOneList a (fun j ↦ α (i.succAbove j))).wedge (mextDeriv (α i))) x v
  | 0, α, hα, v => by
    have hleft : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] ℝ) y
          (RoughForm.ofFunction I (fun _ ↦ (1 : ℝ)) y)) x :=
      (contMDiffAt_ofFunction_iff (n := 1) |>.mpr contMDiffAt_const).mdifferentiableAt one_ne_zero
    have hright := (hα (Fin.last 0)).mdifferentiableAt one_ne_zero
    have hd0 : mextDeriv (RoughForm.ofFunction I (fun _ : M ↦ (1 : ℝ))) x = 0 := by
      ext u
      have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hu, mextDeriv_ofFunction_apply]
      simp only [mfderiv_const]
      rfl
    rw [wedgeOneList, wedgeOneList, mextDeriv_wedge hleft hright,
      wedge_apply_eq_zero_of_left hd0, zero_add, pow_zero, one_smul, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, wedgeOneList, RoughForm.ofFunction_wedge_apply]
    simp [Fin.last]
  | a + 1, α, hα, v => by
    let α' : Fin (a + 1) → RoughForm I M ℝ 1 := fun i ↦ α i.castSucc
    have hα' : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α' i y)) x := fun i ↦ hα i.castSucc
    have hleft := (contMDiffAt_wedgeOneList (a + 1) α' hα').mdifferentiableAt one_ne_zero
    have hright := (hα (Fin.last (a + 1))).mdifferentiableAt one_ne_zero
    rw [wedgeOneList, mextDeriv_wedge hleft hright, Fin.sum_univ_castSucc]
    have hlast :
        (-1 : ℝ) ^ (a + 1) • (wedgeOneList (a + 1) α').wedge (mextDeriv (α (Fin.last (a + 1)))) x
            (v ∘ Fin.cast (show a + 1 + (1 + 1) = a + 1 + 1 + 1 by omega)) =
          (-1 : ℝ) ^ (Fin.last (a + 1) : Fin (a + 2)).val *
            ((wedgeOneList (a + 1) (fun j ↦ α ((Fin.last (a + 1)).succAbove j))).wedge
              (mextDeriv (α (Fin.last (a + 1))))) x v := by
      simp only [Fin.val_last, smul_eq_mul, Fin.succAbove_last]
      rfl
    rw [hlast]
    refine congrArg (· + _) ?_
    have hfirst :
        (mextDeriv (wedgeOneList (a + 1) α')).wedge (α (Fin.last (a + 1))) x
            (v ∘ Fin.cast (show a + 1 + 1 + 1 = a + 1 + 1 + 1 by omega)) =
          ∑ i : Fin (a + 1), (-1 : ℝ) ^ i.val *
            (((wedgeOneList a (fun j ↦ α' (i.succAbove j))).wedge (mextDeriv (α' i))).wedge
              (α (Fin.last (a + 1)))) x v := by
      rw [RoughForm.wedge_apply, smul_eq_mul]
      simp_rw [Units.smul_def, zsmul_eq_mul, mextDeriv_wedgeOneList_succ a α' hα',
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RoughForm.wedge_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul, Function.comp_apply, Fin.cast_refl, id_eq]
      ring
    rw [hfirst]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : ℝ) ^ i.val * ·) ?_
    -- Commute the 2-form `mextDeriv (α' i)` past the 1-form `α (Fin.last (a + 1))`.
    rw [RoughForm.wedge_assoc]
    have hcomm : ∀ u : Fin (a + (2 + 1)) → TangentSpace I x,
        (wedgeOneList a (fun j ↦ α' (i.succAbove j))).wedge
            ((mextDeriv (α' i)).wedge (α (Fin.last (a + 1)))) x u =
          (wedgeOneList a (fun j ↦ α' (i.succAbove j))).wedge
            ((α (Fin.last (a + 1))).wedge (mextDeriv (α' i))) x
            (u ∘ Fin.cast (show a + (1 + 2) = a + (2 + 1) by omega)) := fun u ↦ by
      rw [RoughForm.wedge_apply, RoughForm.wedge_apply]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) (congrArg _ ?_)
      rw [RoughForm.wedge_def, RoughForm.wedge_def,
        RoughForm.wedgeWith_comm _ (fun r s ↦ mul_comm r s)]
      simp only [show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num, one_smul]
      rfl
    rw [hcomm, ← RoughForm.wedge_assoc]
    have hwl : wedgeOneList (a + 1) (fun j ↦ α (i.castSucc.succAbove j)) =
        (wedgeOneList a (fun j ↦ α' (i.succAbove j))).wedge (α (Fin.last (a + 1))) := by
      rw [wedgeOneList]
      have h1 : (fun j : Fin a ↦ α (i.castSucc.succAbove j.castSucc)) =
          fun j : Fin a ↦ α' (i.succAbove j) := by
        funext j
        congr 1
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs <;> simp
      have h2 : α (i.castSucc.succAbove (Fin.last a)) = α (Fin.last (a + 1)) := by
        congr 1
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
        have hi := i.isLt
        split_ifs
        · omega
        · simp
      rw [h1, h2]
    rw [hwl]
    rfl

end IteratedWedge

/-! ### Section 2: Oriented Orthonormal Frames and Chern's Intrinsic Transgression Form -/

section ChernTransgressionDef

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M] [T2Space M]
  [IsManifold (𝓡 (2 * r)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

omit [T2Space M] [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
  (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)] in
/-- Every tangent space of an oriented smooth Riemannian `2r`-manifold (`r ≥ 1`) admits a
positively oriented orthonormal basis. -/
theorem exists_orthonormalBasis_orientation
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r) (x : M) :
    ∃ b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x),
      b.toBasis.orientation = Manifold.Orientation.orientationAt o x := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (2 * r)) x) = 2 * r := by
    rw [TauCeti.finrank_tangentSpace (I := 𝓡 (2 * r)) x, finrank_euclideanSpace_fin]
  let b0 : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (2 * r)) x)).reindex (finCongr hdim)
  by_cases ho : b0.toBasis.orientation = Manifold.Orientation.orientationAt o x
  · exact ⟨b0, ho⟩
  · let i0 : Fin (2 * r) := ⟨0, by omega⟩
    let u : Fin (2 * r) → ℝˣ := Function.update 1 i0 (-1)
    let b1B : Module.Basis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
      b0.toBasis.unitsSMul u
    have hb1_orth : Orthonormal ℝ b1B := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [b1B, Module.Basis.unitsSMul_apply, OrthonormalBasis.coe_toBasis,
        Units.smul_def, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp b0.orthonormal]
      split_ifs with h
      · subst h
        have hu : ((u i : ℝˣ) : ℝ) * ((u i : ℝˣ) : ℝ) = 1 := by
          simp only [u, Function.update]
          split_ifs <;> norm_num
        linarith
      · simp
    let b1 : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
      b1B.toOrthonormalBasis hb1_orth
    refine ⟨b1, ?_⟩
    have htoB : b1.toBasis = b1B := Module.Basis.toBasis_toOrthonormalBasis b1B hb1_orth
    rw [htoB]
    change (b0.toBasis.unitsSMul (Function.update 1 i0 (-1))).orientation = _
    rw [b0.toBasis.orientation_neg_single i0, eq_comm, ← Module.Basis.orientation_ne_iff_eq_neg,
      ne_comm]
    exact ho

omit [T2Space M] [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
  (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)] in
/-- Any unit tangent vector on an oriented Riemannian `2r`-manifold (`r ≥ 1`) extends to a
positively oriented orthonormal basis with `b ⟨0, _⟩ = v`. -/
theorem exists_orthonormalBasis_orientation_zero
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r) (x : M)
    {v : TangentSpace (𝓡 (2 * r)) x} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x),
      b.toBasis.orientation = Manifold.Orientation.orientationAt o x ∧
        b ⟨0, by omega⟩ = v := by
  let _ : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (2 * r)) x) = 2 * r := by
    rw [TauCeti.finrank_tangentSpace (I := 𝓡 (2 * r)) x, finrank_euclideanSpace_fin]
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  let S : Submodule ℝ (TangentSpace (𝓡 (2 * r)) x) := Submodule.span ℝ {v}
  have hS_dim : Module.finrank ℝ S = 1 := finrank_span_singleton hv0
  have hK_dim : Module.finrank ℝ Sᗮ = 2 * r - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    omega
  let bK : OrthonormalBasis (Fin (2 * r - 1)) ℝ Sᗮ :=
    (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hK_dim)
  let f : Fin (2 * r) → TangentSpace (𝓡 (2 * r)) x := fun i ↦
    if h : i.val = 0 then v else (bK ⟨i.val - 1, by omega⟩ : TangentSpace (𝓡 (2 * r)) x)
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [f, hj, hij, hv]
    · have hij : i ≠ j := fun h ↦ hj (by rw [← h]; exact hi)
      simp only [f, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bK ⟨j.val - 1, by omega⟩ : TangentSpace (𝓡 (2 * r)) x) ∈ Sᗮ :=
        (bK ⟨j.val - 1, by omega⟩).property
      exact (Submodule.mem_orthogonal S _).mp hmem v (Submodule.subset_span (Set.mem_singleton v))
    · have hij : i ≠ j := fun h ↦ hi (by rw [h]; exact hj)
      simp only [f, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bK ⟨i.val - 1, by omega⟩ : TangentSpace (𝓡 (2 * r)) x) ∈ Sᗮ :=
        (bK ⟨i.val - 1, by omega⟩).property
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S _).mp hmem v (Submodule.subset_span (Set.mem_singleton v))
    · simp only [f, hi, hj, ↓reduceDIte]
      have hinner :
          ⟪(bK ⟨i.val - 1, by omega⟩ : TangentSpace (𝓡 (2 * r)) x),
            (bK ⟨j.val - 1, by omega⟩ : TangentSpace (𝓡 (2 * r)) x)⟫_ℝ =
          ⟪bK ⟨i.val - 1, by omega⟩, bK ⟨j.val - 1, by omega⟩⟫_ℝ := rfl
      rw [hinner, orthonormal_iff_ite.mp bK.orthonormal]
      have hiff : (⟨i.val - 1, by omega⟩ : Fin (2 * r - 1)) = ⟨j.val - 1, by omega⟩ ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro h; subst h; rfl
      by_cases hij : i = j
      · simp [hij]
      · have hne : (⟨i.val - 1, by omega⟩ : Fin (2 * r - 1)) ≠ ⟨j.val - 1, by omega⟩ :=
          fun h ↦ hij (hiff.mp h)
        simp [hij, hne]
  let b0B : Module.Basis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
    basisOfLinearIndependentOfCardEqFinrank hf_orth.linearIndependent
      (by rw [Fintype.card_fin, hdim])
  have hb0_coe : (b0B : Fin (2 * r) → TangentSpace (𝓡 (2 * r)) x) = f :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hb0_orth : Orthonormal ℝ b0B := by rwa [hb0_coe]
  let b0 : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
    b0B.toOrthonormalBasis hb0_orth
  have hb0_zero : b0 ⟨0, by omega⟩ = v := by
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis, hb0_coe]
    simp [f]
  by_cases ho : b0.toBasis.orientation = Manifold.Orientation.orientationAt o x
  · exact ⟨b0, ho, hb0_zero⟩
  · let i1 : Fin (2 * r) := ⟨1, by omega⟩
    let u : Fin (2 * r) → ℝˣ := Function.update 1 i1 (-1)
    let b1B : Module.Basis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
      b0.toBasis.unitsSMul u
    have hb1_orth : Orthonormal ℝ b1B := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [b1B, Module.Basis.unitsSMul_apply, OrthonormalBasis.coe_toBasis,
        Units.smul_def, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp b0.orthonormal]
      split_ifs with h
      · subst h
        have hu : ((u i : ℝˣ) : ℝ) * ((u i : ℝˣ) : ℝ) = 1 := by
          simp only [u, Function.update]
          split_ifs <;> norm_num
        linarith
      · simp
    let b1 : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x) :=
      b1B.toOrthonormalBasis hb1_orth
    refine ⟨b1, ?_, ?_⟩
    · have htoB : b1.toBasis = b1B := Module.Basis.toBasis_toOrthonormalBasis b1B hb1_orth
      rw [htoB]
      change (b0.toBasis.unitsSMul (Function.update 1 i1 (-1))).orientation = _
      rw [b0.toBasis.orientation_neg_single i1, eq_comm, ← Module.Basis.orientation_ne_iff_eq_neg,
        ne_comm]
      exact ho
    · rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
      have hne : (⟨0, by omega⟩ : Fin (2 * r)) ≠ i1 := by
        intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
      simp [b1B, Module.Basis.unitsSMul_apply, u, hne, hb0_zero]

omit [T2Space M] [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
  (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)] in
/-- For two positively oriented orthonormal bases at `x`, the transition determinant is `1`. -/
private theorem det_eq_one_of_same_orientation
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (x : M)
    (e₀ e : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x))
    (he₀ : e₀.toBasis.orientation = Manifold.Orientation.orientationAt o x)
    (he : e.toBasis.orientation = Manifold.Orientation.orientationAt o x) :
    e₀.toBasis.det e = 1 := by
  have h := ContinuousAlternatingMap.apply_eq_det_mul (riemannianVolumeForm o x) e₀.toBasis e
  rw [OrthonormalBasis.coe_toBasis, riemannianVolumeForm_apply_orthonormal o x e he,
    riemannianVolumeForm_apply_orthonormal o x e₀ he₀, mul_one] at h
  exact h.symm

/-- A normal orthonormal frame built from a positively oriented basis at `p` remains positively
oriented everywhere on a normal ball `exp_p '' ball 0 R`. -/
theorem orientation_normalOrthonormalFrame
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) {p : M} {R : ℝ} (_hR : 0 < R)
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hb : b.toBasis.orientation = Manifold.Orientation.orientationAt o p)
    {q : M} (hq : q ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R) :
    ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hq).orientation =
      Manifold.Orientation.orientationAt o q := by
  have : IsManifold (𝓡 (2 * r)) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  let V := riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R
  let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (Metric.ball 0 R) b
  let g : M → ℝ := fun y ↦ riemannianVolumeForm o y (fun i ↦ e i y)
  have hg_cont : ContinuousOn g V := by
    intro y hy
    have hvol := (isSmoothForm_riemannianVolumeForm (n := ∞) o).contMDiff y
    let tr := trivializationAt (EuclideanSpace ℝ (Fin (2 * r))) (TangentSpace (𝓡 (2 * r))) y
    have htr : y ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ y
    have hnhds : V ∩ tr.baseSet ∈ 𝓝 y :=
      (hN.isOpen_image.inter tr.open_baseSet).mem_nhds ⟨hy, htr⟩
    have hcoeff : ∀ i : Fin (2 * r), ContMDiffAt (𝓡 (2 * r))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r))) ∞
        (fun z ↦ tr.continuousLinearMapAt ℝ z (e i z)) y := fun i ↦ by
      have he_at := (hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
        (hN.isOpen_image.mem_nhds hy)
      rw [contMDiffAt_totalSpace_iff] at he_at
      exact he_at.2.congr_of_eventuallyEq (by
        filter_upwards [tr.open_baseSet.mem_nhds htr] with z hz
        simp only [tr, Trivialization.continuousLinearMapAt_apply,
          congrFun (tr.coe_linearMapAt_of_mem hz) _]
        rfl)
    have hvol_at : ContMDiffAt (𝓡 (2 * r))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r)]→L[ℝ] ℝ) ∞
        (fun z ↦ show (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r)]→L[ℝ] ℝ from
          (riemannianVolumeForm o z).compContinuousLinearMap (tr.symmL ℝ z)) y := by
      have hv := (contMDiffAt_continuousAlternatingMap_bundle _).mp hvol
      exact hv.2.congr_of_eventuallyEq (by
        filter_upwards [tr.open_baseSet.mem_nhds htr] with z _
        ext v
        simp [ContinuousAlternatingMap.inCoordinates, tr])
    have hg_at : ContinuousAt g y := by
      have hcont_ev : ContinuousAt
          (fun z ↦ (show (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r)]→L[ℝ] ℝ from
            (riemannianVolumeForm o z).compContinuousLinearMap (tr.symmL ℝ z))
            (fun i ↦ tr.continuousLinearMapAt ℝ z (e i z))) y := by
        have h1 : ContinuousAt
            (fun z ↦ (show (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r)]→L[ℝ] ℝ from
              (riemannianVolumeForm o z).compContinuousLinearMap (tr.symmL ℝ z)
              ).toContinuousMultilinearMap) y :=
          ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).continuous.continuousAt).comp
            hvol_at.continuousAt
        have h2 : ContinuousAt (fun z ↦ fun i : Fin (2 * r) ↦
            tr.continuousLinearMapAt ℝ z (e i z)) y :=
          continuousAt_pi.mpr fun i ↦ (hcoeff i).continuousAt
        exact (continuous_eval.continuousAt.comp (h1.prodMk h2)).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      refine hcont_ev.congr ?_
      filter_upwards [hnhds] with z hz
      simp only [g, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      funext i
      exact tr.symmL_continuousLinearMapAt hz.2 (e i z)
    exact hg_at.continuousWithinAt
  have hV_conn : IsPreconnected V :=
    (convex_ball (0 : TangentSpace (𝓡 (2 * r)) p) R).isPreconnected.image _
      (((contMDiffOn_riemannianExp (I := 𝓡 (2 * r)) p).mono hN.subset_expDomain).continuousOn)
  have hg_abs : ∀ y ∈ V, |g y| = 1 := fun y hy ↦ by
    let b_y := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hy).toOrthonormalBasis
      (by
        convert hN.orthonormal_normalOrthonormalFrame b hy using 1
        funext i
        exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hy i)
    have hcoe : (fun i ↦ e i y) = b_y := by
      funext i
      rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
      exact ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hy i).symm
    change |riemannianVolumeForm o y (fun i ↦ e i y)| = 1
    rw [hcoe]
    exact abs_riemannianVolumeForm_apply_orthonormal o y b_y
  have hg_p : g p = 1 := by
    have hpe : (fun i ↦ e i p) = b := funext fun i ↦ hN.normalOrthonormalFrame_self b i
    change riemannianVolumeForm o p (fun i ↦ e i p) = 1
    rw [hpe]
    exact riemannianVolumeForm_apply_orthonormal o p b hb
  have hg_q : g q = 1 := by
    have himg : IsPreconnected (g '' V) := hV_conn.image g hg_cont
    have hsub : g '' V ⊆ ({-1, 1} : Set ℝ) := by
      rintro _ ⟨y, hy, rfl⟩
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hg_abs y hy) with h1 | h1 <;> simp [h1]
    by_contra hne
    have hq_neg : g q = -1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hg_abs q hq) with h1 | h1
      · exact absurd h1 hne
      · exact h1
    have h0 : (0 : ℝ) ∈ g '' V := by
      have hIcc := himg.Icc_subset (Set.mem_image_of_mem g hq)
        (Set.mem_image_of_mem g hN.self_mem_image)
      rw [hq_neg, hg_p] at hIcc
      exact hIcc ⟨by norm_num, by norm_num⟩
    have := hsub h0
    norm_num at this
  by_contra hneq
  let b_q := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hq).toOrthonormalBasis
    (by
      convert hN.orthonormal_normalOrthonormalFrame b hq using 1
      funext i
      exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hq i)
  have htoB : b_q.toBasis = (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hq :=
    Module.Basis.toBasis_toOrthonormalBasis _ _
  have hcoe : (fun i ↦ e i q) = b_q := by
    funext i
    rw [← OrthonormalBasis.coe_toBasis, htoB]
    exact ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hq i).symm
  have hneg := riemannianVolumeForm_apply_orthonormal_of_opposite o q b_q (by rwa [htoB])
  change riemannianVolumeForm o q (fun i ↦ e i q) = 1 at hg_q
  rw [hcoe, hneg] at hg_q
  norm_num at hg_q

/-- Frame component function `u_i(y) = ⟪s(y), e_i(y)⟫_ℝ`. -/
def chernU (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (i : Fin (2 * r)) (y : M) : ℝ :=
  ⟪s y, e i y⟫_ℝ

omit [T2Space M] [IsManifold (𝓡 (2 * r)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)] in
/-- Definitional evaluation of `chernU`. -/
@[simp]
theorem chernU_apply (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (i : Fin (2 * r)) (y : M) :
    chernU s e i y = ⟪s y, e i y⟫_ℝ := by rfl

/-- Frame covariant-derivative 1-form `θ_i(y)(v) = ⟪∇_v s, e_i(y)⟫_ℝ`. -/
def chernTheta (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (i : Fin (2 * r)) :
    RoughForm (𝓡 (2 * r)) M ℝ 1 := fun y ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 (2 * r)) y) ℝ (0 : Fin 1)
    (((innerSL ℝ (e i y)).comp ((leviCivitaConnection (𝓡 (2 * r)) M) s y)))

omit [T2Space M] in
@[simp]
theorem chernTheta_apply (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (i : Fin (2 * r)) (y : M)
    (v : Fin 1 → TangentSpace (𝓡 (2 * r)) y) :
    chernTheta s e i y v = ⟪(leviCivitaConnection (𝓡 (2 * r)) M) s y (v 0), e i y⟫_ℝ := by
  simp [chernTheta, real_inner_comm]

/-- Frame curvature 2-form `Ω_{i j}(y)(v, w) = ⟪R(v, w) (e_j y), e_i y⟫_ℝ`. -/
def chernOmega (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (i j : Fin (2 * r)) : RoughForm (𝓡 (2 * r)) M ℝ 2 := fun y ↦
  AlternatingMap.toContinuousAlternatingMap
    (LinearMap.IsAlt.toAlternatingMap
      (show (((leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor y).compr₂
        ((innerSL ℝ (e i y)).toLinearMap.comp
          (LinearMap.applyₗ (e j y)))).IsAlt from fun u ↦ by
        simp [CovariantDerivative.curvatureTensor_self]))

@[simp]
theorem chernOmega_apply (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (i j : Fin (2 * r)) (y : M) (v : Fin 2 → TangentSpace (𝓡 (2 * r)) y) :
    chernOmega e i j y v =
      ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor y (v 0) (v 1) (e j y), e i y⟫_ℝ := by
  simp [chernOmega, real_inner_comm]

/-- Curvature 2-forms in any frame are skew-symmetric in `(i, j)`. -/
theorem chernOmega_swap (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (i j : Fin (2 * r)) (y : M) (v : Fin 2 → TangentSpace (𝓡 (2 * r)) y) :
    chernOmega e j i y v = -chernOmega e i j y v := by
  simp only [chernOmega_apply]
  have h := (isMetricCompatible_leviCivitaConnection (I := 𝓡 (2 * r)) (M := M)
    ).inner_curvatureTensor_eq_neg y (v 0) (v 1) (e i y) (e j y)
  rw [← real_inner_comm (e i y)] at h
  exact h

/-- The frame-based Chern `(2r - 1)`-form `Φ_k` for `0 ≤ k < r`. -/
def chernPhiFrame (hr : 1 ≤ r) (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (k : Fin r) :
    RoughForm (𝓡 (2 * r)) M ℝ (2 * r - 1) :=
  let a := 2 * (r - 1 - k.val) + 1
  have ha : a + 2 * k.val = 2 * r - 1 := by have := k.isLt; omega
  ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) •
    fun y ↦ chernU s e (σ ⟨0, by omega⟩) y •
      castForm ha
        ((wedgeOneList a (fun j ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩))).wedge
          (wedgeTwoList k.val (fun c ↦
            chernOmega e (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩)
              (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩)))) y

/-- Definitional unfolding of `chernPhiFrame`. -/
theorem chernPhiFrame_def (hr : 1 ≤ r) (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (k : Fin r) :
    let a := 2 * (r - 1 - k.val) + 1
    let ha : a + 2 * k.val = 2 * r - 1 := by have := k.isLt; omega
    chernPhiFrame hr s e k =
      ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) •
        fun y ↦ chernU s e (σ ⟨0, by omega⟩) y •
          castForm ha
            ((wedgeOneList a
                (fun j ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩))).wedge
              (wedgeTwoList k.val (fun c ↦
                chernOmega e (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩)
                  (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩)))) y := by rfl

/-- Pointwise evaluation formula for `chernPhiFrame` as a double permutation sum. -/
theorem chernPhiFrame_apply (hr : 1 ≤ r) (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (k : Fin r) (x : M)
    (v : Fin (2 * r - 1) → TangentSpace (𝓡 (2 * r)) x) :
    let a := 2 * (r - 1 - k.val) + 1
    let ha : a + 2 * k.val = 2 * r - 1 := by have := k.isLt; omega
    let v' : Fin (a + 2 * k.val) → TangentSpace (𝓡 (2 * r)) x := v ∘ Fin.cast ha
    chernPhiFrame hr s e k x v =
      (1 / (2 : ℝ) ^ k.val) *
        ∑ τ : Equiv.Perm (Fin (a + 2 * k.val)), (Equiv.Perm.sign τ : ℝ) *
          ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
            (⟪s x, e (σ ⟨0, by omega⟩) x⟫_ℝ *
              (∏ j : Fin a,
                ⟪(leviCivitaConnection (𝓡 (2 * r)) M) s x
                  (v' (τ (Fin.castAdd (2 * k.val) j))),
                  e (σ ⟨j.val + 1, by have := j.isLt; omega⟩) x⟫_ℝ) *
              (∏ c : Fin k.val,
                ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor x
                  (v' (τ (Fin.natAdd a ⟨2 * c.val, by have := c.isLt; omega⟩)))
                  (v' (τ (Fin.natAdd a ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))
                  (e (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩) x),
                  e (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩) x⟫_ℝ)) := by
  intro a ha v'
  simp only [chernPhiFrame, Finset.sum_apply, Pi.smul_apply, sum_apply,
    smul_apply, smul_eq_mul, castForm_apply,
    wedgeOneList_wedge_wedgeTwoList_apply, chernU, chernTheta_apply, chernOmega_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Pointwise product of two real-valued multilinear maps on disjoint `Fin` blocks. -/
private def mulMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ}
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ V) ℝ)
    (G : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + n) ↦ V) ℝ where
  toFun w := F (fun i ↦ w (Fin.castAdd n i)) * G (fun j ↦ w (Fin.natAdd m j))
  map_update_add' w p x y := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · have h1 : ∀ z : V, (fun k : Fin m ↦ Function.update w (Fin.castAdd n i) z (Fin.castAdd n k)) =
          Function.update (fun k ↦ w (Fin.castAdd n k)) i z := fun z ↦ funext fun k ↦ by
        by_cases h : k = i
        · subst h; simp
        · rw [Function.update_of_ne (fun heq ↦ h (Fin.castAdd_injective m n heq)),
            Function.update_of_ne h]
      have h2 : ∀ z : V, (fun k : Fin n ↦ Function.update w (Fin.castAdd n i) z (Fin.natAdd m k)) =
          fun k ↦ w (Fin.natAdd m k) := fun z ↦ funext fun k ↦
        Function.update_of_ne (by
          intro heq; have := congrArg Fin.val heq; simp at this; omega) z w
      simp only [h1, h2, F.map_update_add, add_mul]
    · have h1 : ∀ z : V, (fun k : Fin m ↦ Function.update w (Fin.natAdd m j) z (Fin.castAdd n k)) =
          fun k ↦ w (Fin.castAdd n k) := fun z ↦ funext fun k ↦
        Function.update_of_ne (by
          intro heq; have := congrArg Fin.val heq; simp at this; omega) z w
      have h2 : ∀ z : V, (fun k : Fin n ↦ Function.update w (Fin.natAdd m j) z (Fin.natAdd m k)) =
          Function.update (fun k ↦ w (Fin.natAdd m k)) j z := fun z ↦ funext fun k ↦ by
        by_cases h : k = j
        · subst h; simp
        · rw [Function.update_of_ne (fun heq ↦ h (Fin.natAdd_injective n m heq)),
            Function.update_of_ne h]
      simp only [h1, h2, G.map_update_add, mul_add]
  map_update_smul' w p c x := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · have h1 : ∀ z : V, (fun k : Fin m ↦ Function.update w (Fin.castAdd n i) z (Fin.castAdd n k)) =
          Function.update (fun k ↦ w (Fin.castAdd n k)) i z := fun z ↦ funext fun k ↦ by
        by_cases h : k = i
        · subst h; simp
        · rw [Function.update_of_ne (fun heq ↦ h (Fin.castAdd_injective m n heq)),
            Function.update_of_ne h]
      have h2 : ∀ z : V, (fun k : Fin n ↦ Function.update w (Fin.castAdd n i) z (Fin.natAdd m k)) =
          fun k ↦ w (Fin.natAdd m k) := fun z ↦ funext fun k ↦
        Function.update_of_ne (by
          intro heq; have := congrArg Fin.val heq; simp at this; omega) z w
      simp only [h1, h2, F.map_update_smul, smul_eq_mul, mul_assoc]
    · have h1 : ∀ z : V, (fun k : Fin m ↦ Function.update w (Fin.natAdd m j) z (Fin.castAdd n k)) =
          fun k ↦ w (Fin.castAdd n k) := fun z ↦ funext fun k ↦
        Function.update_of_ne (by
          intro heq; have := congrArg Fin.val heq; simp at this; omega) z w
      have h2 : ∀ z : V, (fun k : Fin n ↦ Function.update w (Fin.natAdd m j) z (Fin.natAdd m k)) =
          Function.update (fun k ↦ w (Fin.natAdd m k)) j z := fun z ↦ funext fun k ↦ by
        by_cases h : k = j
        · subst h; simp
        · rw [Function.update_of_ne (fun heq ↦ h (Fin.natAdd_injective n m heq)),
            Function.update_of_ne h]
      simp only [h1, h2, G.map_update_smul, smul_eq_mul]
      ring

private def linOneMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ V) ℝ where
  toFun w := L (w 0)
  map_update_add' w i x y := by fin_cases i; simp [map_add]
  map_update_smul' w i c x := by fin_cases i; simp [map_smul]

private def bilinTwoMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ V) ℝ where
  toFun w := B (w 0) (w 1)
  map_update_add' w i x y := by fin_cases i <;> simp [map_add]
  map_update_smul' w i c x := by fin_cases i <;> simp [map_smul]

private def linProdMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ a : ℕ, (Fin a → V →ₗ[ℝ] ℝ) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin a ↦ V) ℝ
  | 0, _ => MultilinearMap.constOfIsEmpty (RingHom.id ℝ) _ (1 : ℝ)
  | a + 1, L => mulMultilinear (linProdMultilinear a (fun i ↦ L i.castSucc))
      (linOneMultilinear (L (Fin.last a)))

private theorem linProdMultilinear_apply {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ (a : ℕ) (L : Fin a → V →ₗ[ℝ] ℝ) (w : Fin a → V),
      linProdMultilinear a L w = ∏ i : Fin a, L i (w i)
  | 0, _, _ => by simp [linProdMultilinear]
  | a + 1, L, w => by
    rw [linProdMultilinear, mulMultilinear, MultilinearMap.coe_mk, linProdMultilinear_apply,
      linOneMultilinear, MultilinearMap.coe_mk, Fin.prod_univ_castSucc]
    rfl

private def bilinProdMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ b : ℕ, (Fin b → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * b) ↦ V) ℝ
  | 0, _ =>
    { toFun := fun _ ↦ 1
      map_update_add' := fun _ p _ _ ↦ (Nat.not_lt_zero _ p.isLt).elim
      map_update_smul' := fun _ p _ _ ↦ (Nat.not_lt_zero _ p.isLt).elim }
  | b + 1, B => mulMultilinear (bilinProdMultilinear b (fun i ↦ B i.castSucc))
      (bilinTwoMultilinear (B (Fin.last b)))

private theorem bilinProdMultilinear_apply {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ (b : ℕ) (B : Fin b → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : Fin (2 * b) → V),
      bilinProdMultilinear b B w =
        ∏ c : Fin b, B c (w ⟨2 * c.val, by have := c.isLt; omega⟩)
          (w ⟨2 * c.val + 1, by have := c.isLt; omega⟩)
  | 0, _, _ => by simp [bilinProdMultilinear]
  | b + 1, B, w => by
    rw [bilinProdMultilinear, mulMultilinear, MultilinearMap.coe_mk, bilinProdMultilinear_apply,
      bilinTwoMultilinear, MultilinearMap.coe_mk, Fin.prod_univ_castSucc]
    rfl

/-- `SO(2r)`-invariance of `chernPhiFrame`: at any point `x`, any two positively oriented
orthonormal frames give the exact same value of `chernPhiFrame`. -/
theorem chernPhiFrame_eq_of_orthonormalBasis
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e₁ e₂ : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (k : Fin r) (x : M)
    (b₁ b₂ : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x))
    (hb₁ : b₁.toBasis.orientation = Manifold.Orientation.orientationAt o x)
    (hb₂ : b₂.toBasis.orientation = Manifold.Orientation.orientationAt o x)
    (he₁ : ∀ i, e₁ i x = b₁ i) (he₂ : ∀ i, e₂ i x = b₂ i) :
    chernPhiFrame hr s e₁ k x = chernPhiFrame hr s e₂ k x := by
  ext v
  let a := 2 * (r - 1 - k.val) + 1
  have ha : a + 2 * k.val = 2 * r - 1 := by have := k.isLt; omega
  have h2r : (1 + a) + 2 * k.val = 2 * r := by have := k.isLt; omega
  let v' : Fin (a + 2 * k.val) → TangentSpace (𝓡 (2 * r)) x := v ∘ Fin.cast ha
  rw [chernPhiFrame_apply hr s e₁ k x v, chernPhiFrame_apply hr s e₂ k x v]
  refine congrArg ((1 / (2 : ℝ) ^ k.val) * ·)
    (Finset.sum_congr rfl fun τ _ ↦ congrArg ((Equiv.Perm.sign τ : ℝ) * ·) ?_)
  let L0 : TangentSpace (𝓡 (2 * r)) x →ₗ[ℝ] ℝ := (innerSL ℝ (s x)).toLinearMap
  let La : Fin a → TangentSpace (𝓡 (2 * r)) x →ₗ[ℝ] ℝ := fun j ↦
    (innerSL ℝ ((leviCivitaConnection (𝓡 (2 * r)) M) s x (v' (τ (Fin.castAdd (2 * k.val) j))))
      ).toLinearMap
  let Bk : Fin k.val → TangentSpace (𝓡 (2 * r)) x →ₗ[ℝ] TangentSpace (𝓡 (2 * r)) x →ₗ[ℝ] ℝ :=
    fun c ↦ LinearMap.mk₂ ℝ
      (fun z w ↦ ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor x
        (v' (τ (Fin.natAdd a ⟨2 * c.val, by have := c.isLt; omega⟩)))
        (v' (τ (Fin.natAdd a ⟨2 * c.val + 1, by have := c.isLt; omega⟩))) w, z⟫_ℝ)
      (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])
      (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
  let F : (Fin (2 * r) → TangentSpace (𝓡 (2 * r)) x) →ₘₗ[ℝ] ℝ :=
    (mulMultilinear (mulMultilinear (linOneMultilinear L0) (linProdMultilinear a La))
      (bilinProdMultilinear k.val Bk)).domDomCongr (finCongr h2r)
  have hF_apply (w : Fin (2 * r) → TangentSpace (𝓡 (2 * r)) x) :
      F w = ⟪s x, w ⟨0, by omega⟩⟫_ℝ *
        (∏ j : Fin a,
          ⟪(leviCivitaConnection (𝓡 (2 * r)) M) s x (v' (τ (Fin.castAdd (2 * k.val) j))),
            w ⟨j.val + 1, by have := j.isLt; omega⟩⟫_ℝ) *
        (∏ c : Fin k.val,
          ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor x
            (v' (τ (Fin.natAdd a ⟨2 * c.val, by have := c.isLt; omega⟩)))
            (v' (τ (Fin.natAdd a ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))
            (w ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩),
            w ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩⟫_ℝ) := by
    simp only [F, MultilinearMap.domDomCongr_apply, mulMultilinear, MultilinearMap.coe_mk,
      linOneMultilinear, linProdMultilinear_apply, bilinProdMultilinear_apply, L0, La, Bk,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.mk₂_apply]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · exact congrArg (⟪s x, ·⟫_ℝ) (congrArg w (Fin.ext (by simp)))
    · refine Finset.prod_congr rfl fun j _ ↦ congrArg (⟪_, ·⟫_ℝ) (congrArg w (Fin.ext (by
        simp; omega)))
    · refine Finset.prod_congr rfl fun c _ ↦ by
        congr 2
        · congr 1; ext; simp; omega
        · ext; simp; omega
  have halt (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x)) :
      (∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) * F (b ∘ σ)) =
        F.alternatization b := by
    rw [MultilinearMap.alternatization_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, MultilinearMap.domDomCongr_apply]
    rfl
  have h1 : (∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
      (⟪s x, e₁ (σ ⟨0, by omega⟩) x⟫_ℝ *
        (∏ j : Fin a,
          ⟪(leviCivitaConnection (𝓡 (2 * r)) M) s x (v' (τ (Fin.castAdd (2 * k.val) j))),
            e₁ (σ ⟨j.val + 1, by have := j.isLt; omega⟩) x⟫_ℝ) *
        (∏ c : Fin k.val,
          ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor x
            (v' (τ (Fin.natAdd a ⟨2 * c.val, by have := c.isLt; omega⟩)))
            (v' (τ (Fin.natAdd a ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))
            (e₁ (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩) x),
            e₁ (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩) x⟫_ℝ))) =
      F.alternatization b₁ := by
    rw [← halt b₁]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
    rw [hF_apply]
    simp only [Function.comp_apply, he₁]
  have h2 : (∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
      (⟪s x, e₂ (σ ⟨0, by omega⟩) x⟫_ℝ *
        (∏ j : Fin a,
          ⟪(leviCivitaConnection (𝓡 (2 * r)) M) s x (v' (τ (Fin.castAdd (2 * k.val) j))),
            e₂ (σ ⟨j.val + 1, by have := j.isLt; omega⟩) x⟫_ℝ) *
        (∏ c : Fin k.val,
          ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor x
            (v' (τ (Fin.natAdd a ⟨2 * c.val, by have := c.isLt; omega⟩)))
            (v' (τ (Fin.natAdd a ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))
            (e₂ (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩) x),
            e₂ (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩) x⟫_ℝ))) =
      F.alternatization b₂ := by
    rw [← halt b₂]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
    rw [hF_apply]
    simp only [Function.comp_apply, he₂]
  rw [h1, h2]
  have hdet := congrArg (fun f : (TangentSpace (𝓡 (2 * r)) x) [⋀^Fin (2 * r)]→ₗ[ℝ] ℝ ↦ f b₁)
    (F.alternatization.eq_smul_basis_det b₂.toBasis)
  change F.alternatization b₁ = F.alternatization b₂ * b₂.toBasis.det b₁ at hdet
  rw [hdet, det_eq_one_of_same_orientation o x b₂ b₁ hb₂ hb₁, mul_one]

/-- The Chern transgression coefficients `c_k` (`0 ≤ k < r`) normalizing `d η = - e_CGB • vol`. -/
def chernCoeff (r : ℕ) (k : Fin r) : ℝ :=
  ((r - 1 - k.val).factorial : ℝ) /
    ((2 : ℝ) ^ (2 * k.val + 1) * Real.pi ^ r * (k.val.factorial : ℝ) *
      ((2 * r - 2 * k.val - 1).factorial : ℝ))

/-- Definitional unfolding of `chernCoeff`. -/
theorem chernCoeff_def (r : ℕ) (k : Fin r) :
    chernCoeff r k =
      ((r - 1 - k.val).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * k.val + 1) * Real.pi ^ r * (k.val.factorial : ℝ) *
          ((2 * r - 2 * k.val - 1).factorial : ℝ)) := by rfl

/-- The leading transgression coefficient `c_0 = (r - 1)! / (2 π^r (2r - 1)!)`. -/
@[simp]
theorem chernCoeff_zero (hr : 1 ≤ r) :
    chernCoeff r ⟨0, hr⟩ =
      ((r - 1).factorial : ℝ) / (2 * Real.pi ^ r * ((2 * r - 1).factorial : ℝ)) := by
  simp [chernCoeff]

/-- Intrinsic (frame-independent) Chern `(2r - 1)`-form `Φ_k` associated to a vector field `s`. -/
def chernPhi (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) (k : Fin r) :
    RoughForm (𝓡 (2 * r)) M ℝ (2 * r - 1) :=
  chernPhiFrame hr s (fun i y ↦ (exists_orthonormalBasis_orientation o hr y).choose i) k

/-- `chernPhi` agrees at `x` with `chernPhiFrame` in any positively oriented orthonormal frame. -/
theorem chernPhi_eq_chernPhiFrame_at
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y) (k : Fin r) (x : M)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x))
    (hb : b.toBasis.orientation = Manifold.Orientation.orientationAt o x)
    (he : ∀ i, e i x = b i) :
    chernPhi o hr s k x = chernPhiFrame hr s e k x :=
  chernPhiFrame_eq_of_orthonormalBasis o hr s _ e k x
    (exists_orthonormalBasis_orientation o hr x).choose b
    (exists_orthonormalBasis_orientation o hr x).choose_spec hb (fun _ ↦ rfl) he

/-- **Chern's intrinsic transgression `(2r - 1)`-form** `η = ∑_{k=0}^{r-1} c_k Φ_k`. -/
def chernTransgressionForm (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) :
    RoughForm (𝓡 (2 * r)) M ℝ (2 * r - 1) :=
  ∑ k : Fin r, chernCoeff r k • chernPhi o hr s k

/-- Definitional unfolding of `chernTransgressionForm`. -/
theorem chernTransgressionForm_def
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) :
    chernTransgressionForm o hr s = ∑ k : Fin r, chernCoeff r k • chernPhi o hr s k := by rfl

/-- Pointwise evaluation of `chernTransgressionForm` as a weighted sum of `chernPhi`. -/
@[simp]
theorem chernTransgressionForm_apply
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) (x : M)
    (v : Fin (2 * r - 1) → TangentSpace (𝓡 (2 * r)) x) :
    chernTransgressionForm o hr s x v =
      ∑ k : Fin r, chernCoeff r k * chernPhi o hr s k x v := by
  simp [chernTransgressionForm]

end ChernTransgressionDef

end TauCeti
