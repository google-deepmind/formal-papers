/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential

import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Multilinear Wedge Products and Rank-1 `(1, 1)`-Form Positivity

Under standard Lean axioms, exterior-algebraic core for the Bando–Mabuchi continuity method:
1. Ordered multilinear wedge products `altWedgeProd` of real alternating `2`-forms on a real normed
   space `E`, together with pullback and multilinear expansion lemmas.
2. Explicit pointwise evaluation `formAt` of smooth forms on `E`-modeled manifolds into
   `E [⋀^Fin k]→L[ℝ] ℝ` to avoid `TangentSpace`/`Trivial` transparency mismatches.
3. Rank-1 `(1, 1)`-forms `rankOneForm f`, their determinant formula
   `altWedgeProd_rankOneForm_apply_eq_normSq_mul` via `LinearMap.det_restrictScalars_eq_normSq`,
   normalization `altWedgeProd_rankOneForm_basis = 1` on `unitaryRealBasis c`, positivity
   `altWedgeProd_rankOneForm_nonneg`, and diagonal wedge/trace formulas.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Multilinear wedge products of real alternating `2`-forms -/

section AltWedgeProd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered pointwise wedge product `η 0 ∧ ⋯ ∧ η (k - 1)` of real alternating `2`-forms on `E`. -/
def altWedgeProd : {k : ℕ} → (Fin k → (E [⋀^Fin 2]→L[ℝ] ℝ)) → (E [⋀^Fin (2 * k)]→L[ℝ] ℝ)
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | _ + 1, η => ContinuousAlternatingMap.wedge (altWedgeProd (Fin.init η)) (η (Fin.last _))

@[simp]
theorem altWedgeProd_zero (η : Fin 0 → (E [⋀^Fin 2]→L[ℝ] ℝ)) :
    altWedgeProd η = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := rfl

@[simp]
theorem altWedgeProd_succ {k : ℕ} (η : Fin (k + 1) → (E [⋀^Fin 2]→L[ℝ] ℝ)) :
    altWedgeProd η = ContinuousAlternatingMap.wedge (altWedgeProd (Fin.init η)) (η (Fin.last k)) :=
  rfl

theorem altWedgeProd_compContinuousLinearMap {k : ℕ} (L : E →L[ℝ] E)
    (η : Fin k → (E [⋀^Fin 2]→L[ℝ] ℝ)) :
    altWedgeProd (fun i ↦ (η i).compContinuousLinearMap L) =
      (altWedgeProd η).compContinuousLinearMap L := by
  induction k with
  | zero => ext v; simp [altWedgeProd]
  | succ k ih =>
    rw [altWedgeProd_succ, altWedgeProd_succ,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
    congr 1
    exact ih (Fin.init η)

theorem altWedgeProd_update_add {k : ℕ} (η : Fin k → (E [⋀^Fin 2]→L[ℝ] ℝ)) (i : Fin k)
    (α β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    altWedgeProd (Function.update η i (α + β)) =
      altWedgeProd (Function.update η i α) + altWedgeProd (Function.update η i β) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hinit (γ : E [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update η j.castSucc γ) = Function.update (Fin.init η) j γ :=
        funext fun l ↦ by
          by_cases hlj : l = j
          · subst hlj; simp [Fin.init]
          · simp [Fin.init, hlj, Fin.castSucc_inj]
      have hlast (γ : E [⋀^Fin 2]→L[ℝ] ℝ) :
          Function.update η j.castSucc γ (Fin.last k) = η (Fin.last k) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _
      simp only [altWedgeProd_succ, hinit, hlast, ih, ContinuousAlternatingMap.wedge_add_left]
    · have hinit (γ : E [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update η (Fin.last k) γ) = Fin.init η :=
        funext fun l ↦ Function.update_of_ne (Fin.castSucc_lt_last l).ne _ _
      simp only [altWedgeProd_succ, hinit, Function.update_self,
        ContinuousAlternatingMap.wedge_add_right]

theorem altWedgeProd_update_smul {k : ℕ} (η : Fin k → (E [⋀^Fin 2]→L[ℝ] ℝ)) (i : Fin k)
    (r : ℝ) (α : E [⋀^Fin 2]→L[ℝ] ℝ) :
    altWedgeProd (Function.update η i (r • α)) = r • altWedgeProd (Function.update η i α) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hinit (γ : E [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update η j.castSucc γ) = Function.update (Fin.init η) j γ :=
        funext fun l ↦ by
          by_cases hlj : l = j
          · subst hlj; simp [Fin.init]
          · simp [Fin.init, hlj, Fin.castSucc_inj]
      have hlast (γ : E [⋀^Fin 2]→L[ℝ] ℝ) :
          Function.update η j.castSucc γ (Fin.last k) = η (Fin.last k) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _
      simp only [altWedgeProd_succ, hinit, hlast, ih, ContinuousAlternatingMap.wedge_smul_left]
    · have hinit (γ : E [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update η (Fin.last k) γ) = Fin.init η :=
        funext fun l ↦ Function.update_of_ne (Fin.castSucc_lt_last l).ne _ _
      simp only [altWedgeProd_succ, hinit, Function.update_self,
        ContinuousAlternatingMap.wedge_smul_right]

/-- Multilinear expansion of `altWedgeProd (fun i ↦ ∑ j, w i j • η i j)` over all choice
functions `g : Fin k → ι`. -/
theorem altWedgeProd_sum {k : ℕ} {ι : Type*} [Fintype ι]
    (w : Fin k → ι → ℝ) (η : Fin k → ι → (E [⋀^Fin 2]→L[ℝ] ℝ)) :
    altWedgeProd (fun i ↦ ∑ j : ι, w i j • η i j) =
      ∑ g : Fin k → ι, (∏ i : Fin k, w i (g i)) • altWedgeProd (fun i ↦ η i (g i)) := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp [altWedgeProd]
  | succ k ih =>
    rw [altWedgeProd_succ, show Fin.init (fun i : Fin (k + 1) ↦ ∑ j : ι, w i j • η i j) =
        fun i : Fin k ↦ ∑ j : ι, w i.castSucc j • η i.castSucc j from rfl, ih,
      ContinuousAlternatingMap.wedge_sum_left]
    simp_rw [ContinuousAlternatingMap.wedge_sum_right, ContinuousAlternatingMap.wedge_smul_left,
      ContinuousAlternatingMap.wedge_smul_right, smul_smul]
    let e : (Fin k → ι) × ι ≃ (Fin (k + 1) → ι) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun g ↦ (Fin.init g, g (Fin.last k))
        left_inv := fun ⟨g, x⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := fun g ↦ Fin.snoc_init_self g }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : ∏ i : Fin (k + 1), w i (Fin.snoc (α := fun _ ↦ ι) g j i) =
        (∏ i : Fin k, w i.castSucc (g i)) * w (Fin.last k) j := by
      rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ η i (Fin.snoc (α := fun _ ↦ ι) g j i)) =
        fun i : Fin k ↦ η i.castSucc (g i) :=
      funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc]
    rw [show e (g, j) = Fin.snoc (α := fun _ ↦ ι) g j from rfl, hprod, mul_comm (∏ i : Fin k, _),
      altWedgeProd_succ, hinit, Fin.snoc_last]

end AltWedgeProd

/-! ### Part 2: Explicit model-space pointwise evaluation `formAt` -/

section FormAt

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- View the fiberwise value `φ.1 x` of a real smooth `k`-form on an `E`-modeled manifold
explicitly as an alternating map `E [⋀^Fin k]→L[ℝ] ℝ`. -/
def formAt {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℝ k) (x : M) : E [⋀^Fin k]→L[ℝ] ℝ :=
  φ.val x

theorem formAt_apply {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℝ k) (x : M) (v : Fin k → E) :
    formAt φ x v = φ.val x v := rfl

theorem formAt_const {k : ℕ} (A : E [⋀^Fin k]→L[ℝ] ℝ) (x : E) :
    formAt (SmoothForm.const A) x = A := by
  ext v
  exact SmoothForm.const_apply A x v

theorem formAt_eval₂ (τ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (u v : E) :
    formAt τ x ![u, v] = τ.eval₂ x u v :=
  (SmoothBundleForm.eval₂_apply τ x u v).symm

theorem formAt_wedge {k l : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ l)
    (x : M) :
    formAt (SmoothForm.wedge α β) x =
      ContinuousAlternatingMap.wedge (formAt α x) (formAt β x) := by
  have h := congrFun (SmoothForm.coe_wedge α β) x
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply'] at h
  exact h.trans (ContinuousAlternatingMap.wedge_def (formAt α x) (formAt β x)).symm

theorem formAt_cast_apply {k l : ℕ} (h : k = l) (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (x : M)
    (v : Fin l → E) :
    formAt (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h α) x v =
      formAt α x (v ∘ Fin.cast h) :=
  SmoothForm.cast_apply h α x v

theorem formAt_funSMul {k : ℕ} (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (x : M) :
    formAt (SmoothForm.funSMulₗ g α) x = g x • formAt α x :=
  congrFun (SmoothForm.coe_funSMulₗ g α) x

theorem formAt_volumeForm (τ : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) (x : M) :
    formAt (τ.volumeForm k) x = ((k.factorial : ℝ)⁻¹) • formAt (τ.wedgePow k) x := by
  have h1 : formAt (τ.volumeForm k) x = ((k.factorial : ℝ)⁻¹) • (formAt τ x).wedgePow k :=
    SmoothTwoForm.volumeForm_apply τ k x
  have h2 : formAt (τ.wedgePow k) x = (formAt τ x).wedgePow k :=
    SmoothForm.wedgePow_apply τ k x
  rw [h1, h2]

theorem formAt_wedgeProd {k : ℕ} (τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    formAt (SmoothTwoForm.wedgeProd τ) x = altWedgeProd (fun i ↦ formAt (τ i) x) := by
  induction k with
  | zero =>
    rw [SmoothTwoForm.wedgeProd_zero]
    have h0 : formAt ((0 : SmoothTwoForm 𝓘(ℝ, E) M).wedgePow 0) x =
        (formAt (0 : SmoothTwoForm 𝓘(ℝ, E) M) x).wedgePow 0 :=
      SmoothForm.wedgePow_apply _ 0 x
    rw [h0]
    ext v
    rw [ContinuousAlternatingMap.wedgePow_zero_apply, altWedgeProd_zero,
      ContinuousAlternatingMap.constOfIsEmpty_apply]
  | succ k ih =>
    rw [SmoothTwoForm.wedgeProd_succ, formAt_wedge, altWedgeProd_succ, ih (Fin.init τ)]
    rfl

theorem formAt_wedgePow (τ : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) (x : M) :
    formAt (τ.wedgePow k) x = altWedgeProd (fun _ : Fin k ↦ formAt τ x) := by
  rw [← SmoothTwoForm.wedgeProd_const τ k, formAt_wedgeProd]

end FormAt

/-! ### Part 3: Pointwise rank-1 `(1, 1)`-form positivity and diagonal wedge formulas -/

section RankOneWedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Pointwise rank-1 positive real `(1, 1)`-form `(u, v) ↦ (f u).re (f v).im - (f v).re (f u).im`
associated to a complex linear functional `f : E →ₗ[ℂ] ℂ`. -/
def rankOneForm (f : E →ₗ[ℂ] ℂ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let fL : E →L[ℝ] ℂ := (f.restrictScalars ℝ).toContinuousLinearMap
  ContinuousAlternatingMap.wedge
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (Complex.reCLM.comp fL))
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (Complex.imCLM.comp fL))

theorem rankOneForm_apply (f : E →ₗ[ℂ] ℂ) (u v : E) :
    rankOneForm f ![u, v] = (f u).re * (f v).im - (f v).re * (f u).im := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  simp [rankOneForm, ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]

theorem rankOneForm_comp (f : E →ₗ[ℂ] ℂ) (T : E →ₗ[ℂ] E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    rankOneForm (f.comp T) =
      (rankOneForm f).compContinuousLinearMap (T.restrictScalars ℝ).toContinuousLinearMap := by
  intro _
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hcomp :
      ((T.restrictScalars ℝ).toContinuousLinearMap ∘ ![v 0, v 1]) = ![T (v 0), T (v 1)] := by
    funext i; fin_cases i <;> rfl
  rw [hcomp, rankOneForm_apply, rankOneForm_apply]; rfl

/-- Determinant formula for the wedge product of `n` rank-1 `(1, 1)`-forms relative to any
complex basis `c : Module.Basis (Fin n) ℂ E`. -/
theorem altWedgeProd_rankOneForm_apply_eq_normSq_mul {n : ℕ}
    (c : Module.Basis (Fin n) ℂ E) (f : Fin n → (E →ₗ[ℂ] ℂ)) :
    let T : E →ₗ[ℂ] E := ∑ j : Fin n, (f j).smulRight (c j)
    altWedgeProd (fun j ↦ rankOneForm (f j)) (unitaryRealBasis c) =
      Complex.normSq (LinearMap.det T) *
        altWedgeProd (fun j ↦ rankOneForm (c.coord j)) (unitaryRealBasis c) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  intro T
  have hcomp (j : Fin n) : f j = (c.coord j).comp T := by
    ext v
    simp only [LinearMap.comp_apply, T, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum,
      map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp
  have hr (j : Fin n) : rankOneForm (f j) =
      (rankOneForm (c.coord j)).compContinuousLinearMap
        (T.restrictScalars ℝ).toContinuousLinearMap := by
    rw [hcomp j]; exact rankOneForm_comp (c.coord j) T
  have hall : altWedgeProd (fun j ↦ rankOneForm (f j)) =
      (altWedgeProd (fun j ↦ rankOneForm (c.coord j))).compContinuousLinearMap
        (T.restrictScalars ℝ).toContinuousLinearMap := by
    simp_rw [hr]; exact altWedgeProd_compContinuousLinearMap _ _
  rw [hall, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let b := unitaryRealBasis c
  have heq := (altWedgeProd (fun j ↦ rankOneForm (c.coord j))).toAlternatingMap.eq_smul_basis_det b
  have hv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦
      A ((T.restrictScalars ℝ).toContinuousLinearMap ∘ b)) heq
  change altWedgeProd (fun j ↦ rankOneForm (c.coord j))
      ((T.restrictScalars ℝ).toContinuousLinearMap ∘ b) =
    altWedgeProd (fun j ↦ rankOneForm (c.coord j)) b *
      b.det ((T.restrictScalars ℝ).toContinuousLinearMap ∘ b) at hv
  rw [hv, mul_comm]
  congr 1
  have hdet : b.det ((T.restrictScalars ℝ).toContinuousLinearMap ∘ b) =
      LinearMap.det (T.restrictScalars ℝ) := by
    change b.det ((T.restrictScalars ℝ) ∘ b) = LinearMap.det (T.restrictScalars ℝ)
    rw [b.det_comp (T.restrictScalars ℝ) b, b.det_self, mul_one]
  rw [hdet, LinearMap.det_restrictScalars_eq_normSq]

omit [FiniteDimensional ℂ E] in
private lemma det_coordMap_normSq {n : ℕ} (c : Module.Basis (Fin n) ℂ E) (g : Fin n → Fin n) :
    let T : E →ₗ[ℂ] E := ∑ j : Fin n, (c.coord (g j)).smulRight (c j)
    Complex.normSq (LinearMap.det T) = if Function.Bijective g then 1 else 0 := by
  intro T
  have hmat : LinearMap.toMatrix c c T = Matrix.of (fun i k ↦ if g i = k then (1 : ℂ) else 0) := by
    ext i k
    rw [LinearMap.toMatrix_apply, Matrix.of_apply]
    simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
      Module.Basis.repr_self, Module.Basis.coord_apply, sum_apply, smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    simp
  by_cases hbij : Function.Bijective g
  · simp only [hbij, ↓reduceIte]
    let perm : Equiv.Perm (Fin n) := Equiv.ofBijective g hbij
    have hmat' : LinearMap.toMatrix c c T = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix perm id := by
      rw [hmat]; ext i k; simp [Matrix.submatrix_apply, Matrix.one_apply, perm]
    rw [← LinearMap.det_toMatrix c, hmat', Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with hs | hs <;> simp [hs]
  · simp only [hbij, ↓reduceIte]
    have hnotinj : ¬ Function.Injective g := fun hinj ↦
      hbij (Finite.injective_iff_bijective.mp hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i₁, i₂, hge, hne⟩ := hnotinj
    have hrow : (LinearMap.toMatrix c c T) i₁ = (LinearMap.toMatrix c c T) i₂ := by
      rw [hmat]; ext k; simp [hge]
    rw [← LinearMap.det_toMatrix c, Matrix.det_zero_of_row_eq hne hrow, map_zero]

private lemma card_filter_bijective (n : ℕ) :
    (Finset.univ.filter (fun g : Fin n → Fin n ↦ Function.Bijective g)).card = n.factorial := by
  have hcard : (Finset.univ.filter (fun g : Fin n → Fin n ↦ Function.Bijective g)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    refine Finset.card_bij (fun g hg ↦ Equiv.ofBijective g (Finset.mem_filter.mp hg).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun g₁ _ g₂ _ h ↦ funext fun i ↦ congrArg (fun p : Equiv.Perm (Fin n) ↦ p i) h)
      (fun p _ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.bijective⟩,
        Equiv.ext fun _ ↦ rfl⟩)
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

/-- Normalization: on `unitaryRealBasis c`, the wedge product `e_0 ∧ ⋯ ∧ e_{n-1}` of the coordinate
rank-1 forms evaluates to `1`. -/
theorem altWedgeProd_rankOneForm_basis {n : ℕ} (c : Module.Basis (Fin n) ℂ E) :
    altWedgeProd (fun j ↦ rankOneForm (c.coord j)) (unitaryRealBasis c) = 1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let e : Fin n → (E [⋀^Fin 2]→L[ℝ] ℝ) := fun j ↦ rankOneForm (c.coord j)
  let σ₀_alt : E [⋀^Fin 2]→L[ℝ] ℝ := ∑ j : Fin n, e j
  have hpow_expand : altWedgeProd (fun _ : Fin n ↦ σ₀_alt) (unitaryRealBasis c) =
      (n.factorial : ℝ) * altWedgeProd e (unitaryRealBasis c) := by
    have hexp := congrArg (fun A : E [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A (unitaryRealBasis c))
      (altWedgeProd_sum (w := fun (_ : Fin n) (_ : Fin n) ↦ (1 : ℝ)) (η := fun _ j ↦ e j))
    simp only [one_smul, Finset.prod_const_one] at hexp
    rw [sum_apply] at hexp
    rw [show σ₀_alt = ∑ j : Fin n, e j from rfl, hexp]
    have hterm (g : Fin n → Fin n) :
        altWedgeProd (fun i ↦ e (g i)) (unitaryRealBasis c) =
          if Function.Bijective g then altWedgeProd e (unitaryRealBasis c) else 0 := by
      rw [altWedgeProd_rankOneForm_apply_eq_normSq_mul c (fun i ↦ c.coord (g i)),
        det_coordMap_normSq c g]
      by_cases hbij : Function.Bijective g
      · simp only [hbij, ↓reduceIte]; exact one_mul _
      · simp only [hbij, ↓reduceIte]; exact zero_mul _
    rw [Finset.sum_congr rfl fun g _ ↦ hterm g]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_filter_bijective]
  have hpair (i j : Fin n) :
      σ₀_alt ![c i, c j] = 0 ∧
      σ₀_alt ![Complex.I • c i, Complex.I • c j] = 0 ∧
      σ₀_alt ![c i, Complex.I • c j] = if i = j then 1 else 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [σ₀_alt, e, sum_apply, rankOneForm_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp
    · simp only [σ₀_alt, e, sum_apply, rankOneForm_apply,
        map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp
    · simp only [σ₀_alt, e, sum_apply, rankOneForm_apply,
        map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      have hterm (k : Fin n) :
          ((if k = i then (1 : ℂ) else 0).re *
              (Complex.I * if k = j then (1 : ℂ) else 0).im -
            (Complex.I * if k = j then (1 : ℂ) else 0).re *
              (if k = i then (1 : ℂ) else 0).im) =
            if k = i ∧ k = j then 1 else 0 := by
        by_cases hki : k = i
        · subst hki
          by_cases hkj : k = j
          · subst hkj; simp
          · simp only [hkj, ↓reduceIte, mul_zero, Complex.zero_im, Complex.zero_re,
              zero_mul, sub_self, and_false]
        · simp only [hki, ↓reduceIte, Complex.zero_re, Complex.zero_im, zero_mul,
            mul_zero, sub_self, false_and]
      simp_rw [hterm]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by
          have hne : ¬ (k = i ∧ k = j) := by rintro ⟨rfl, rfl⟩; exact hij rfl
          simp [hne]
  let σ_const : SmoothTwoForm 𝓘(ℝ, E) E := SmoothForm.const σ₀_alt
  have hconst_eval (x : E) (u w : E) : σ_const.eval₂ x u w = σ₀_alt ![u, w] := by
    rw [← formAt_eval₂, formAt_const]
  have hnondeg : σ_const.IsNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x v hv
    let v' : E := v
    have hv_zero : ∀ w : E, σ₀_alt ![v', w] = 0 := fun w ↦ by
      have h : σ_const.eval₂ x v' w = 0 := hv w
      rwa [hconst_eval] at h
    change v' = 0
    rw [← c.sum_repr v']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hre : (c.repr v' j).re = 0 := by
      have h := hv_zero (Complex.I • c j)
      have hexp : σ₀_alt ![v', Complex.I • c j] = (c.repr v' j).re := by
        simp only [σ₀_alt, e, sum_apply, rankOneForm_apply,
          map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        have hterm (k : Fin n) :
            ((c.repr v' k).re * (Complex.I * if k = j then (1 : ℂ) else 0).im -
              (Complex.I * if k = j then (1 : ℂ) else 0).re * (c.repr v' k).im) =
              if k = j then (c.repr v' k).re else 0 := by
          by_cases hkj : k = j
          · subst hkj; simp
          · simp only [hkj, ↓reduceIte, mul_zero, Complex.zero_im, Complex.zero_re,
              zero_mul, sub_self]
        simp_rw [hterm]; simp
      linarith
    have him : (c.repr v' j).im = 0 := by
      have h := hv_zero (c j)
      have hexp : σ₀_alt ![v', c j] = -(c.repr v' j).im := by
        simp only [σ₀_alt, e, sum_apply, rankOneForm_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        have hterm (k : Fin n) :
            ((c.repr v' k).re * (if k = j then (1 : ℂ) else 0).im -
              (if k = j then (1 : ℂ) else 0).re * (c.repr v' k).im) =
              if k = j then -(c.repr v' k).im else 0 := by
          by_cases hkj : k = j
          · subst hkj; simp
          · simp only [hkj, ↓reduceIte, Complex.zero_im, Complex.zero_re,
              mul_zero, zero_mul, sub_self]
        simp_rw [hterm]; simp
      linarith
    have hz : c.repr v' j = 0 := Complex.ext hre him
    rw [hz, zero_smul]
  have hdarb : (hnondeg.symplecticFormAt (0 : E)).IsDarbouxBasis c.complexToReal := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
      have h0 : c.complexToReal (i, 0) = c i := by simp
      have h0' : c.complexToReal (j, 0) = c j := by simp
      change σ_const.eval₂ (0 : E) (c.complexToReal (i, 0)) (c.complexToReal (j, 0)) = 0
      rw [h0, h0', hconst_eval]; exact (hpair i j).1
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
      have h1 : c.complexToReal (i, 1) = Complex.I • c i := by simp
      have h1' : c.complexToReal (j, 1) = Complex.I • c j := by simp
      change σ_const.eval₂ (0 : E) (c.complexToReal (i, 1)) (c.complexToReal (j, 1)) = 0
      rw [h1, h1', hconst_eval]; exact (hpair i j).2.1
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
      have h0 : c.complexToReal (i, 0) = c i := by simp
      have h1 : c.complexToReal (j, 1) = Complex.I • c j := by simp
      change σ_const.eval₂ (0 : E) (c.complexToReal (i, 0)) (c.complexToReal (j, 1)) =
        if i = j then 1 else 0
      rw [h0, h1, hconst_eval]; exact (hpair i j).2.2
  have hvol1 : formAt (σ_const.volumeForm n) (0 : E) (unitaryRealBasis (E := E) c) = 1 := by
    have heq_idx :
        finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) = complexRealIndexEquiv n := by
      ext ⟨i, k⟩; simp; omega
    have h := hnondeg.volumeForm_apply_reindex (x := (0 : E)) hdarb
    rw [heq_idx] at h
    exact h
  rw [formAt_volumeForm, smul_apply, smul_eq_mul,
    formAt_wedgePow, formAt_const, hpow_expand] at hvol1
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac] at hvol1
  linarith

/-- **Rank-1 algebraic positivity**: for any complex basis `c` and any `n`-tuple of `ℂ`-linear
functionals `f : Fin n → (E →ₗ[ℂ] ℂ)`, the wedge product of `rankOneForm (f j)` evaluates to a
nonnegative real number `Complex.normSq (det T) ≥ 0` on `unitaryRealBasis c`. -/
theorem altWedgeProd_rankOneForm_nonneg {n : ℕ} (c : Module.Basis (Fin n) ℂ E)
    (f : Fin n → (E →ₗ[ℂ] ℂ)) :
    0 ≤ altWedgeProd (fun j ↦ rankOneForm (f j)) (unitaryRealBasis c) := by
  rw [altWedgeProd_rankOneForm_apply_eq_normSq_mul c f, altWedgeProd_rankOneForm_basis c, mul_one]
  exact Complex.normSq_nonneg _

/-- Diagonal rank-1 expansion of a `J`-invariant real `2`-form in a simultaneous unitary basis. -/
theorem eq_sum_rankOneForm_of_diagonal {n : ℕ} (c : Module.Basis (Fin n) ℂ E)
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) (lam : Fin n → ℝ)
    (h00 : ∀ i j, α ![c i, c j] = 0)
    (h11 : ∀ i j, α ![Complex.I • c i, Complex.I • c j] = 0)
    (h01 : ∀ i j, α ![c i, Complex.I • c j] = if i = j then lam i else 0) :
    α = ∑ j : Fin n, lam j • rankOneForm (c.coord j) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := unitaryRealBasis c
  have hpair (p q : Fin (2 * n)) :
      α ![b p, b q] = (∑ j : Fin n, lam j • rankOneForm (c.coord j)) ![b p, b q] := by
    have hrhs (u v : E) :
        (∑ j : Fin n, lam j • rankOneForm (c.coord j)) ![u, v] =
          ∑ j : Fin n, lam j * ((c.coord j u).re * (c.coord j v).im -
            (c.coord j v).re * (c.coord j u).im) := by
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul, rankOneForm_apply]
    rw [hrhs]
    simp only [b, unitaryRealBasis_symm_eq]
    set a : Fin n := ⟨p.val / 2, by omega⟩
    set b' : Fin n := ⟨q.val / 2, by omega⟩
    by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0
    · simp only [hp, hq, ↓reduceIte, h00]
      symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    · simp only [hp, hq, ↓reduceIte, h01]
      symm
      have hterm (j : Fin n) :
          lam j * ((c.coord j (c a)).re * (c.coord j (Complex.I • c b')).im -
            (c.coord j (Complex.I • c b')).re * (c.coord j (c a)).im) =
            if j = a ∧ j = b' then lam j else 0 := by
        simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        by_cases h1 : j = a
        · subst h1
          by_cases h2 : a = b'
          · rw [h2]; simp
          · simp only [h2, ↓reduceIte, mul_zero, Complex.zero_im, Complex.zero_re,
              zero_mul, sub_self, and_false]
        · simp only [h1, ↓reduceIte, Complex.zero_re, Complex.zero_im, zero_mul,
            mul_zero, sub_self, false_and]
      simp_rw [hterm]
      by_cases hab : a = b'
      · rw [hab]; simp
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hne : ¬ (j = a ∧ j = b') := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
          simp [hne]
    · simp only [hp, hq, ↓reduceIte]
      have hswap : α ![Complex.I • c a, c b'] = -α ![c b', Complex.I • c a] := by
        have h := α.toAlternatingMap.map_swap ![Complex.I • c a, c b']
          (show (0 : Fin 2) ≠ 1 by decide)
        have hfin : ![Complex.I • c a, c b'] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2) =
            ![c b', Complex.I • c a] := by
          funext i; fin_cases i <;> simp
        rw [hfin] at h
        change α ![c b', Complex.I • c a] = -α ![Complex.I • c a, c b'] at h
        linarith
      rw [hswap, h01]
      symm
      have hterm (j : Fin n) :
          lam j * ((c.coord j (Complex.I • c a)).re * (c.coord j (c b')).im -
            (c.coord j (c b')).re * (c.coord j (Complex.I • c a)).im) =
            if j = b' ∧ j = a then -lam j else 0 := by
        simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        by_cases h1 : j = b'
        · subst h1
          by_cases h2 : b' = a
          · rw [h2]; simp
          · simp only [h2, ↓reduceIte, mul_zero, Complex.zero_im, Complex.zero_re,
              zero_mul, sub_self, and_false]
        · simp only [h1, ↓reduceIte, Complex.zero_re, Complex.zero_im, zero_mul,
            mul_zero, sub_self, false_and]
      simp_rw [hterm]
      by_cases hab : b' = a
      · rw [hab]; simp
      · simp only [hab, ↓reduceIte, neg_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hne : ¬ (j = b' ∧ j = a) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
          simp [hne]
    · simp only [hp, hq, ↓reduceIte, h11]
      symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  have hbilin (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u w : E) :
      β ![u, w] = ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
        b.repr u p * b.repr w q * β ![b p, b q] := by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr w]
    have h1 : ![∑ p, b.repr u p • b p, ∑ q, b.repr w q • b q] =
        Function.update ![0, ∑ q, b.repr w q • b q] 0 (∑ p, b.repr u p • b p) := by
      funext i; fin_cases i <;> rfl
    change β.toAlternatingMap ![∑ p, b.repr u p • b p, ∑ q, b.repr w q • b q] = _
    rw [h1, β.toAlternatingMap.map_update_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [β.toAlternatingMap.map_update_smul]
    have h2 : Function.update ![0, ∑ q, b.repr w q • b q] (0 : Fin 2) (b p) =
        Function.update ![b p, 0] 1 (∑ q, b.repr w q • b q) := by
      funext i; fin_cases i <;> rfl
    rw [h2, β.toAlternatingMap.map_update_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [β.toAlternatingMap.map_update_smul, smul_eq_mul, mul_assoc]
    have h3 : Function.update ![b p, 0] (1 : Fin 2) (b q) = ![b p, b q] := by
      funext i; fin_cases i <;> rfl
    rw [h3]; rfl
  rw [hbilin α, hbilin (∑ j : Fin n, lam j • rankOneForm (c.coord j))]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hpair p q]

/-- Diagonal wedge-product formula: the `n`-th wedge power of `∑ j, lam j • rankOneForm (c.coord j)`
evaluates to `n! * ∏ j, lam j` on `unitaryRealBasis c`. -/
theorem altWedgeProd_const_sum_rankOneForm {n : ℕ} (c : Module.Basis (Fin n) ℂ E)
    (lam : Fin n → ℝ) :
    altWedgeProd (fun _ : Fin n ↦ ∑ j : Fin n, lam j • rankOneForm (c.coord j))
        (unitaryRealBasis c) =
      (n.factorial : ℝ) * ∏ j : Fin n, lam j := by
  have hexp := congrArg (fun A : E [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A (unitaryRealBasis c))
    (altWedgeProd_sum (w := fun (_ : Fin n) j ↦ lam j)
      (η := fun _ j ↦ rankOneForm (c.coord j)))
  rw [sum_apply] at hexp
  simp_rw [smul_apply, smul_eq_mul] at hexp
  rw [hexp]
  have hterm (g : Fin n → Fin n) :
      (∏ i : Fin n, lam (g i)) *
          altWedgeProd (fun i ↦ rankOneForm (c.coord (g i))) (unitaryRealBasis c) =
        if Function.Bijective g then ∏ j : Fin n, lam j else 0 := by
    rw [altWedgeProd_rankOneForm_apply_eq_normSq_mul c (fun i ↦ c.coord (g i)),
      altWedgeProd_rankOneForm_basis c, mul_one, det_coordMap_normSq c g]
    by_cases hbij : Function.Bijective g
    · simp only [hbij, ↓reduceIte, mul_one]
      exact Equiv.prod_comp (Equiv.ofBijective g hbij) lam
    · simp only [hbij, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_filter_bijective]

/-- Wedge of a diagonal `(1, 1)`-form with `(n - 1)` copies of the unit form:
on `unitaryRealBasis c`, `((∑ j, lam j • e_j) ∧ (∑ j, e_j)^{n-1})` evaluates to
`(n - 1)! * ∑ j, lam j`. -/
theorem altWedgeProd_diag_wedge_unit_pow {m : ℕ} (c : Module.Basis (Fin (m + 1)) ℂ E)
    (lam : Fin (m + 1) → ℝ) :
    ContinuousAlternatingMap.wedge (∑ j : Fin (m + 1), lam j • rankOneForm (c.coord j))
        (altWedgeProd (fun _ : Fin m ↦ ∑ j : Fin (m + 1), rankOneForm (c.coord j)))
        (unitaryRealBasis c ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) =
      (m.factorial : ℝ) * ∑ j : Fin (m + 1), lam j := by
  let σ₀ : E [⋀^Fin 2]→L[ℝ] ℝ := ∑ j : Fin (m + 1), rankOneForm (c.coord j)
  let η : E [⋀^Fin 2]→L[ℝ] ℝ := ∑ j : Fin (m + 1), lam j • rankOneForm (c.coord j)
  have hcomm : ContinuousAlternatingMap.wedge η (altWedgeProd (fun _ : Fin m ↦ σ₀))
      (unitaryRealBasis c ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) =
      altWedgeProd (Fin.snoc (fun _ : Fin m ↦ σ₀) η) (unitaryRealBasis c) := by
    rw [altWedgeProd_succ, Fin.init_snoc, Fin.snoc_last, ContinuousAlternatingMap.wedge_comm]
    have hpow : (-1 : ℝ) ^ (2 * (2 * m)) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_smul]
    congr 1
  rw [hcomm]
  have hsnoc : Fin.snoc (fun _ : Fin m ↦ σ₀) η =
      fun i : Fin (m + 1) ↦ ∑ j : Fin (m + 1),
        (if i = Fin.last m then lam j else 1) • rankOneForm (c.coord j) := by
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · simp [Fin.snoc_castSucc, (Fin.castSucc_lt_last k).ne, σ₀]
    · simp [Fin.snoc_last, η]
  rw [hsnoc]
  have hexp := congrArg (fun A : E [⋀^Fin (2 * (m + 1))]→L[ℝ] ℝ ↦ A (unitaryRealBasis c))
    (altWedgeProd_sum (w := fun (i : Fin (m + 1)) (j : Fin (m + 1)) ↦
        if i = Fin.last m then lam j else 1)
      (η := fun _ j ↦ rankOneForm (c.coord j)))
  rw [sum_apply] at hexp
  simp_rw [smul_apply, smul_eq_mul] at hexp
  rw [hexp]
  have hterm (g : Fin (m + 1) → Fin (m + 1)) :
      (∏ i : Fin (m + 1), (if i = Fin.last m then lam (g i) else 1)) *
          altWedgeProd (fun i ↦ rankOneForm (c.coord (g i))) (unitaryRealBasis c) =
        if Function.Bijective g then lam (g (Fin.last m)) else 0 := by
    have hprod : ∏ i : Fin (m + 1), (if i = Fin.last m then lam (g i) else 1) =
        lam (g (Fin.last m)) := by
      rw [Fin.prod_univ_castSucc]
      simp [(Fin.castSucc_lt_last _).ne]
    rw [hprod, altWedgeProd_rankOneForm_apply_eq_normSq_mul c (fun i ↦ c.coord (g i)),
      altWedgeProd_rankOneForm_basis c, mul_one, det_coordMap_normSq c g]
    by_cases hbij : Function.Bijective g
    · simp only [hbij, ↓reduceIte, mul_one]
    · simp only [hbij, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hbij_sum : ∑ g ∈ Finset.univ.filter (fun g : Fin (m + 1) → Fin (m + 1) ↦
      Function.Bijective g), lam (g (Fin.last m)) =
      ∑ p : Equiv.Perm (Fin (m + 1)), lam (p (Fin.last m)) := by
    refine Finset.sum_bij (fun g hg ↦ Equiv.ofBijective g (Finset.mem_filter.mp hg).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun g₁ _ g₂ _ h ↦ funext fun i ↦ congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ p i) h)
      (fun p _ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.bijective⟩,
        Equiv.ext fun _ ↦ rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun p : Equiv.Perm (Fin (m + 1)) ↦ p (Fin.last m)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin (m + 1)) ↦ p (Fin.last m) = j),
        lam (p (Fin.last m)) =
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin (m + 1)) ↦ p (Fin.last m) = j)).card : ℝ) *
        lam j := by
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  congr 1
  let s_j := Finset.univ.filter (fun p : Equiv.Perm (Fin (m + 1)) ↦ p (Fin.last m) = j)
  let s_0 := Finset.univ.filter (fun p : Equiv.Perm (Fin (m + 1)) ↦ p 0 = 0)
  have hcard_eq : s_j.card = s_0.card := by
    refine Finset.card_bij
      (fun p _ ↦ Equiv.swap (0 : Fin (m + 1)) j * p * Equiv.swap (0 : Fin (m + 1)) (Fin.last m))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hp).2]⟩)
      (fun p₁ _ p₂ _ h ↦ mul_left_cancel (mul_right_cancel h))
      (fun p hp ↦ ⟨Equiv.swap (0 : Fin (m + 1)) j * p * Equiv.swap (0 : Fin (m + 1)) (Fin.last m),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [(Finset.mem_filter.mp hp).2]⟩, by
          simp [mul_assoc]⟩)
  have hfst (p : Equiv.Perm (Fin (m + 1))) : (Equiv.Perm.decomposeFin p).1 = p 0 := by
    have h := Equiv.Perm.decomposeFin_symm_apply_zero
      (Equiv.Perm.decomposeFin p).1 (Equiv.Perm.decomposeFin p).2
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h.symm
  have hcard_0 : s_0.card = m.factorial := by
    have hcard_perm : s_0.card = Fintype.card (Equiv.Perm (Fin m)) := by
      refine Finset.card_bij (fun p _ ↦ (Equiv.Perm.decomposeFin p).2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ h₁ p₂ h₂ h ↦ Equiv.Perm.decomposeFin.injective
          (Prod.ext ((hfst p₁).trans ((Finset.mem_filter.mp h₁).2.trans
            ((Finset.mem_filter.mp h₂).2.symm.trans (hfst p₂).symm))) h))
        (fun ρ _ ↦ ⟨Equiv.Perm.decomposeFin.symm (0, ρ),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Equiv.Perm.decomposeFin_symm_apply_zero 0 ρ⟩,
          by rw [Equiv.apply_symm_apply]⟩)
    exact hcard_perm.trans (by rw [Fintype.card_perm, Fintype.card_fin])
  rw [hcard_eq, hcard_0]

end RankOneWedge

end BandoMabuchi
end TauCeti

end
