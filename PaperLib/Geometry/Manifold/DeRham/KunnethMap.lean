/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DeRham.Map
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# The De Rham Künneth Map and Graded Algebra Homomorphism

This module constructs the cross-wedge product, the degree-`k` de Rham Künneth map, the graded
Koszul symmetry under swapping product factors, the pullback homomorphism on the graded de Rham
algebra, and the graded-tensor Künneth algebra homomorphism `kunnethAlgHom`, and reduces
bijectivity of `kunnethAlgHom` to degreewise bijectivity of `kunnethDegreeMap`. All results hold
for arbitrary `C^∞` manifolds (possibly with boundary or corners) under standard Lean axioms.

## Main declarations

* `Manifold.DeRham.deRhamCohomology_map_congr`, `Manifold.DeRham.deRhamCohomology_map_cast`,
  `Manifold.DeRham.deRhamCohomology_map_wedge`, `Manifold.DeRham.deRhamCohomology_map_const`:
  congruence, degree-cast commutation, wedge preservation, and constant preservation for smooth
  pullback on de Rham cohomology.
* `Manifold.DeRham.crossWedge`, `Manifold.DeRham.crossWedge_apply`,
  `Manifold.DeRham.map_prodMap_crossWedge`: cross-wedge product on de Rham cohomology and its
  naturality under products of smooth maps.
* `Manifold.DeRham.kunnethDegreeMap`, `Manifold.DeRham.kunnethDegreeMap_lof_tmul`,
  `Manifold.DeRham.map_prodMap_kunnethDegreeMap`: degree-`k` de Rham Künneth map and its
  naturality under products of smooth maps.
* `Manifold.DeRham.kunnethSwapEquiv`, `Manifold.DeRham.kunnethSwapEquiv_lof_tmul`,
  `Manifold.DeRham.equivOfDiffeomorph_prodComm_kunnethDegreeMap`: Koszul-signed factor-swap
  equivalence on the degree-`k` Künneth domain and compatibility with `Diffeomorph.prodComm`.
* `Manifold.DeRham.deRhamAlgebraMap`, `Manifold.DeRham.deRhamAlgebraMap_of`,
  `Manifold.DeRham.deRhamAlgebraMap_apply_degree`,
  `Manifold.DeRham.deRhamAlgebraEquivOfDiffeomorph`, `Manifold.DeRham.deRhamSubmodule`:
  functoriality of the graded de Rham algebra and its canonical degree submodules.
* `Manifold.DeRham.kunnethAlgHom`, `Manifold.DeRham.kunnethAlgHom_tmul`,
  `Manifold.DeRham.kunnethAlgHom_bijective_of_degreewise`: graded-tensor Künneth algebra
  homomorphism and reduction of its bijectivity to degreewise bijectivity.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open scoped ContDiff Manifold DirectSum TensorProduct

namespace Manifold.DeRham

open TauCeti

/-! ### Pullback-wedge and degree-cast lemmas -/

section PullbackWedge

variable {E H E' H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']

private theorem linearEquiv_cast_trans {R : Type*} [Semiring R] {ι : Type*}
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {a b c : ι} (h1 : a = b) (h2 : b = c) (x : M a) :
    LinearEquiv.cast (R := R) (M := M) h2 (LinearEquiv.cast (R := R) (M := M) h1 x) =
      LinearEquiv.cast (R := R) (M := M) (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem directSum_lof_eq_of_heq {ι : Type*} [DecidableEq ι] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℝ (F i)] {i j : ι} (h : i = j)
    {x : F i} {y : F j} (hxy : HEq x y) :
    DirectSum.lof ℝ ι F i x = DirectSum.lof ℝ ι F j y := by
  subst h; cases eq_of_heq hxy; rfl

private theorem tmul_cast_heq {A B : ℕ → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module ℝ (B i)]
    {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (a : A p₁) (b : B q₁) :
    HEq (LinearEquiv.cast (R := ℝ) (M := A) hp a ⊗ₜ[ℝ]
        LinearEquiv.cast (R := ℝ) (M := B) hq b)
      (a ⊗ₜ[ℝ] b) := by
  subst hp; subst hq; rfl

/-- Smooth pullback on de Rham cohomology depends only on the underlying map. -/
theorem deRhamCohomology_map_congr {f g : M → M'} (h : f = g)
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g) (k : ℕ) :
    deRhamCohomology.map f hf k = deRhamCohomology.map g hg k := by
  subst h; rfl

/-- Smooth pullback on de Rham cohomology commutes with degree casts `LinearEquiv.cast`. -/
theorem deRhamCohomology_map_cast (f : M → M') (hf : ContMDiff I I' ∞ f)
    {p q : ℕ} (h : p = q) (a : deRhamCohomology I' M' p) :
    deRhamCohomology.map f hf q
        (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I' M') h a) =
      LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I M) h
        (deRhamCohomology.map f hf p a) := by
  subst h; rfl

/-- Smooth pullback on de Rham cohomology preserves the wedge product. -/
theorem deRhamCohomology_map_wedge (f : M → M') (hf : ContMDiff I I' ∞ f) (p q : ℕ)
    (a : deRhamCohomology I' M' p) (b : deRhamCohomology I' M' q) :
    deRhamCohomology.map f hf (p + q) (deRhamCohomology.wedge I' M' p q a b) =
      deRhamCohomology.wedge I M p q
        (deRhamCohomology.map f hf p a) (deRhamCohomology.map f hf q b) := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I' p a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I' q b
  rw [deRhamCohomology.wedge_mk, deRhamCohomology.map_mk, deRhamCohomology.map_mk,
    deRhamCohomology.map_mk, deRhamCohomology.wedge_mk]
  congr 1; apply Subtype.ext
  rw [closedForms.coe_mpullback, SmoothForm.mpullback_wedge,
    ← closedForms.coe_mpullback f hf p φ, ← closedForms.coe_mpullback f hf q ψ]

/-- Smooth pullback on degree-zero de Rham cohomology preserves constant classes. -/
@[simp]
theorem deRhamCohomology_map_const (f : M → M') (hf : ContMDiff I I' ∞ f) (r : ℝ) :
    deRhamCohomology.map f hf 0 (deRhamCohomology.const I' M' r) =
      deRhamCohomology.const I M r := by
  rw [deRhamCohomology.const_eq_mk, deRhamCohomology.map_mk, deRhamCohomology.const_eq_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext x; ext v
  rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
    coe_closedFormsZeroEquiv_symm_apply, coe_closedFormsZeroEquiv_symm_apply,
    RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
  rfl

private theorem deRhamCohomology_wedge_comm_cast {p q : ℕ} (a : deRhamCohomology I M p)
    (b : deRhamCohomology I M q) :
    deRhamCohomology.wedge I M p q a b =
      LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I M) (Nat.add_comm q p)
        ((-1 : ℝ) ^ (p * q) • deRhamCohomology.wedge I M q p b a) := by
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : deRhamCohomology I M n₁),
      HEq x (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I M) h x) := by
    rintro _ _ rfl _; rfl
  exact eq_of_heq (((Sigma.ext_iff.mp (deRhamCohomology.wedge_comm a b)).2).trans
    (hcast (Nat.add_comm q p) _))

end PullbackWedge

/-! ### Cross-wedge product and degree-`k` de Rham Künneth map -/

section CrossWedge

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- **Cross-wedge product on de Rham cohomology.** Given classes `a ∈ H^p_dR(M)` and
`b ∈ H^q_dR(N)`, returns `π₁^* a ∧ π₂^* b ∈ H^(p+q)_dR(M × N)`. -/
def crossWedge (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (p q : ℕ) :
    deRhamCohomology I M p →ₗ[ℝ] deRhamCohomology J N q →ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) (p + q) :=
  LinearMap.compl₂
    ((deRhamCohomology.wedge (I.prod J) (M × N) p q).comp
      (deRhamCohomology.map (I := I.prod J) (I' := I) Prod.fst contMDiff_fst p))
    (deRhamCohomology.map (I := I.prod J) (I' := J) Prod.snd contMDiff_snd q)

/-- Evaluation of `crossWedge` as the wedge of pulled-back projections. -/
@[simp]
theorem crossWedge_apply (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (p q : ℕ)
    (a : deRhamCohomology I M p) (b : deRhamCohomology J N q) :
    crossWedge I J M N p q a b =
      deRhamCohomology.wedge (I.prod J) (M × N) p q
        (deRhamCohomology.map Prod.fst contMDiff_fst p a)
        (deRhamCohomology.map Prod.snd contMDiff_snd q b) := by
  rw [crossWedge]; rfl

/-- Naturality of the cross-wedge product under a product of smooth maps. -/
theorem map_prodMap_crossWedge {E₁ H₁ E₂ H₂ E₃ H₃ E₄ H₄ M₁ M₂ N₁ N₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂}
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {J₁ : ModelWithCorners ℝ E₃ H₃}
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [TopologicalSpace H₄]
    {J₂ : ModelWithCorners ℝ E₄ H₄}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
    [TopologicalSpace N₁] [ChartedSpace H₃ N₁] [IsManifold J₁ 2 N₁]
    [TopologicalSpace N₂] [ChartedSpace H₄ N₂] [IsManifold J₂ 2 N₂]
    (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f) (g : N₁ → N₂) (hg : ContMDiff J₁ J₂ ∞ g)
    (p q : ℕ) (a : deRhamCohomology I₂ M₂ p) (b : deRhamCohomology J₂ N₂ q) :
    deRhamCohomology.map (Prod.map f g) (hf.prodMap hg) (p + q)
        (crossWedge I₂ J₂ M₂ N₂ p q a b) =
      crossWedge I₁ J₁ M₁ N₁ p q
        (deRhamCohomology.map f hf p a) (deRhamCohomology.map g hg q b) := by
  rw [crossWedge_apply, crossWedge_apply, deRhamCohomology_map_wedge]
  have h1 : deRhamCohomology.map (Prod.map f g) (hf.prodMap hg) p
        (deRhamCohomology.map Prod.fst contMDiff_fst p a) =
      deRhamCohomology.map Prod.fst contMDiff_fst p (deRhamCohomology.map f hf p a) := by
    rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp,
      ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
    exact congrFun (congrArg DFunLike.coe
      (deRhamCohomology_map_congr (I := I₁.prod J₁) (I' := I₂) rfl _ _ p)) a
  have h2 : deRhamCohomology.map (Prod.map f g) (hf.prodMap hg) q
        (deRhamCohomology.map Prod.snd contMDiff_snd q b) =
      deRhamCohomology.map Prod.snd contMDiff_snd q (deRhamCohomology.map g hg q b) := by
    rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp,
      ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
    exact congrFun (congrArg DFunLike.coe
      (deRhamCohomology_map_congr (I := I₁.prod J₁) (I' := J₂) rfl _ _ q)) b
  rw [h1, h2]

/-- **Degree-`k` de Rham Künneth map.** Assembles the cross-wedge products on
`H^p_dR(M) ⊗_ℝ H^(k-p)_dR(N)` for `0 ≤ p ≤ k` into an `ℝ`-linear map to `H^k_dR(M × N)`. -/
def kunnethDegreeMap (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) →ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  DirectSum.toModule ℝ (Fin (k + 1)) _ fun p ↦
    (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (M × N))
      (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).toLinearMap.comp
      (TensorProduct.lift (crossWedge I J M N p.val (k - p.val)))

/-- Action of `kunnethDegreeMap` on a pure tensor in the `p`-th direct summand. -/
@[simp]
theorem kunnethDegreeMap_lof_tmul (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (k : ℕ) (p : Fin (k + 1))
    (a : deRhamCohomology I M p.val) (b : deRhamCohomology J N (k - p.val)) :
    kunnethDegreeMap I J M N k (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b)) =
      LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (M × N))
        (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) (crossWedge I J M N p.val (k -
          p.val) a b) := by
  rw [kunnethDegreeMap, DirectSum.toModule_lof, LinearMap.comp_apply,
    TensorProduct.lift.tmul, LinearEquiv.coe_toLinearMap]

/-- Naturality of the degree-`k` Künneth map under products of smooth maps. -/
theorem map_prodMap_kunnethDegreeMap {E₁ H₁ E₂ H₂ E₃ H₃ E₄ H₄ M₁ M₂ N₁ N₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂}
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {J₁ : ModelWithCorners ℝ E₃ H₃}
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [TopologicalSpace H₄]
    {J₂ : ModelWithCorners ℝ E₄ H₄}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
    [TopologicalSpace N₁] [ChartedSpace H₃ N₁] [IsManifold J₁ 2 N₁]
    [TopologicalSpace N₂] [ChartedSpace H₄ N₂] [IsManifold J₂ 2 N₂]
    (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f) (g : N₁ → N₂) (hg : ContMDiff J₁ J₂ ∞ g) (k : ℕ)
    (x : ⨁ p : Fin (k + 1),
      deRhamCohomology I₂ M₂ p.val ⊗[ℝ] deRhamCohomology J₂ N₂ (k - p.val)) :
    deRhamCohomology.map (Prod.map f g) (hf.prodMap hg) k (kunnethDegreeMap I₂ J₂ M₂ N₂ k x) =
      kunnethDegreeMap I₁ J₁ M₁ N₁ k
        (DirectSum.lmap (fun p : Fin (k + 1) ↦
          TensorProduct.map (deRhamCohomology.map f hf p.val)
            (deRhamCohomology.map g hg (k - p.val))) x) := by
  have hcomp :
      (deRhamCohomology.map (Prod.map f g) (hf.prodMap hg) k).comp
          (kunnethDegreeMap I₂ J₂ M₂ N₂ k) =
        (kunnethDegreeMap I₁ J₁ M₁ N₁ k).comp
          (DirectSum.lmap fun p : Fin (k + 1) ↦
            TensorProduct.map (deRhamCohomology.map f hf p.val)
              (deRhamCohomology.map g hg (k - p.val))) := by
    refine DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, DirectSum.lmap_lof, TensorProduct.map_tmul,
      kunnethDegreeMap_lof_tmul, deRhamCohomology_map_cast]
    rw [map_prodMap_crossWedge]
  exact LinearMap.congr_fun hcomp x

private def kunnethSwapMap (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) →ₗ[ℝ]
      (⨁ q : Fin (k + 1), deRhamCohomology J N q.val ⊗[ℝ] deRhamCohomology I M (k - q.val)) :=
  DirectSum.toModule ℝ (Fin (k + 1)) _ fun p ↦
    ((-1 : ℝ) ^ (p.val * (k - p.val))) •
      (DirectSum.lof ℝ (Fin (k + 1)) _ p.rev).comp
        ((TensorProduct.map
            (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology J N)
              (show k - p.val = p.rev.val by simp [Fin.val_rev])).toLinearMap
            (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I M)
              (show p.val = k - p.rev.val by simp [Fin.val_rev]; omega)).toLinearMap).comp
          (TensorProduct.comm ℝ _ _).toLinearMap)

private theorem kunnethSwapMap_comp_swapMap (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E' H') (M N : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (k : ℕ) :
    (kunnethSwapMap J I N M k).comp (kunnethSwapMap I J M N k) = LinearMap.id := by
  refine DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun a b ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, kunnethSwapMap, DirectSum.toModule_lof,
    LinearMap.smul_apply, map_smul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, smul_smul, linearEquiv_cast_trans]
  have hsign : (-1 : ℝ) ^ (p.val * (k - p.val)) * (-1 : ℝ) ^ (p.rev.val * (k - p.rev.val)) = 1 := by
    have hp : p.rev.val = k - p.val := by simp [Fin.val_rev]
    have hp' : k - p.rev.val = p.val := by omega
    rw [← pow_add, show p.val * (k - p.val) + p.rev.val * (k - p.rev.val) =
      2 * (p.val * (k - p.val)) by
      rw [hp', hp]; ring, pow_mul]
    norm_num
  rw [hsign, one_smul]
  exact directSum_lof_eq_of_heq (Fin.rev_rev p)
    (tmul_cast_heq (A := deRhamCohomology I M) (B := deRhamCohomology J N) _ _ a b)

/-- Graded swap equivalence on the degree-`k` Künneth domain with Koszul signs
`(-1)^(p (k - p))`, matching `Diffeomorph.prodComm` on `N × M ≃ₘ M × N`. -/
def kunnethSwapEquiv (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (k : ℕ) :
    (⨁ p : Fin (k + 1), deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) ≃ₗ[ℝ]
      (⨁ q : Fin (k + 1), deRhamCohomology J N q.val ⊗[ℝ] deRhamCohomology I M (k - q.val)) :=
  LinearEquiv.ofLinearMap (kunnethSwapMap I J M N k) (kunnethSwapMap J I N M k)
    (kunnethSwapMap_comp_swapMap J I N M k) (kunnethSwapMap_comp_swapMap I J M N k)

/-- Action of `kunnethSwapEquiv` on a pure tensor in the `p`-th direct summand. -/
@[simp]
theorem kunnethSwapEquiv_lof_tmul (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (k : ℕ) (p : Fin (k + 1))
    (a : deRhamCohomology I M p.val) (b : deRhamCohomology J N (k - p.val)) :
    kunnethSwapEquiv I J M N k (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b)) =
      ((-1 : ℝ) ^ (p.val * (k - p.val))) •
        DirectSum.lof ℝ (Fin (k + 1)) _ p.rev
          (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology J N)
              (show k - p.val = p.rev.val by simp [Fin.val_rev]) b ⊗ₜ[ℝ]
            LinearEquiv.cast (R := ℝ) (M := deRhamCohomology I M)
              (show p.val = k - p.rev.val by simp [Fin.val_rev]; omega) a) := by
  rw [kunnethSwapEquiv, LinearEquiv.coe_ofLinearMap, kunnethSwapMap, DirectSum.toModule_lof]
  simp

/-- Pulling back the degree-`k` Künneth map along `Diffeomorph.prodComm` agrees with precomposing
by `kunnethSwapEquiv`. -/
theorem equivOfDiffeomorph_prodComm_kunnethDegreeMap (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E' H') (M N : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (k : ℕ)
    (x : ⨁ p : Fin (k + 1), deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) :
    deRhamCohomology.equivOfDiffeomorph (Diffeomorph.prodComm J I N M ∞) k
        (kunnethDegreeMap I J M N k x) =
      kunnethDegreeMap J I N M k (kunnethSwapEquiv I J M N k x) := by
  have hcomp :
      (deRhamCohomology.equivOfDiffeomorph (Diffeomorph.prodComm J I N M ∞) k).toLinearMap.comp
          (kunnethDegreeMap I J M N k) =
        (kunnethDegreeMap J I N M k).comp (kunnethSwapEquiv I J M N k).toLinearMap := by
    refine DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, kunnethDegreeMap_lof_tmul,
      kunnethSwapEquiv_lof_tmul, map_smul, deRhamCohomology.equivOfDiffeomorph_apply,
      deRhamCohomology_map_cast, crossWedge_apply, deRhamCohomology_map_wedge]
    have h1 : deRhamCohomology.map (Diffeomorph.prodComm J I N M ∞)
          (Diffeomorph.prodComm J I N M ∞).contMDiff p.val
          (deRhamCohomology.map Prod.fst contMDiff_fst p.val a) =
        deRhamCohomology.map Prod.snd contMDiff_snd p.val a := by
      rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
      exact congrFun (congrArg DFunLike.coe
        (deRhamCohomology_map_congr (I := J.prod I) (I' := I) rfl _ _ p.val)) a
    have h2 : deRhamCohomology.map (Diffeomorph.prodComm J I N M ∞)
          (Diffeomorph.prodComm J I N M ∞).contMDiff (k - p.val)
          (deRhamCohomology.map Prod.snd contMDiff_snd (k - p.val) b) =
        deRhamCohomology.map Prod.fst contMDiff_fst (k - p.val) b := by
      rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
      exact congrFun (congrArg DFunLike.coe
        (deRhamCohomology_map_congr (I := J.prod I) (I' := J) rfl _ _ (k - p.val))) b
    have hcastW : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (u : deRhamCohomology (J.prod I) (N × M) a₁)
        (v : deRhamCohomology (J.prod I) (N × M) b₁),
        deRhamCohomology.wedge (J.prod I) (N × M) a₂ b₂
          (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (J.prod I) (N × M)) ha u)
          (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (J.prod I) (N × M)) hb v) =
        LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (J.prod I) (N × M))
          (congrArg₂ (· + ·) ha hb) (deRhamCohomology.wedge (J.prod I) (N × M) a₁ b₁ u v) := by
      rintro _ _ _ _ rfl rfl u v; rfl
    rw [h1, h2, deRhamCohomology_wedge_comm_cast, linearEquiv_cast_trans, map_smul,
      hcastW, linearEquiv_cast_trans]
  exact LinearMap.congr_fun hcomp x

end CrossWedge

/-! ### Graded algebra pullback and the Künneth algebra homomorphism -/

section GradedAlgebra

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- **Pullback homomorphism on the graded de Rham algebra.** A smooth map `f : M → M'` induces
a unital graded `ℝ`-algebra homomorphism `H^*_dR(M') →ₐ[ℝ] H^*_dR(M)`. -/
def deRhamAlgebraMap {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    (f : M → M') (hf : ContMDiff I I' ∞ f) :
    deRhamAlgebra I' M' →ₐ[ℝ] deRhamAlgebra I M :=
  AlgHom.ofLinearMap (DirectSum.lmap fun k ↦ deRhamCohomology.map f hf k)
    (by
      change DirectSum.lmap (fun k ↦ deRhamCohomology.map f hf k)
        (DirectSum.lof ℝ ℕ (deRhamCohomology I' M') 0 (deRhamCohomology.const I' M' 1)) =
        DirectSum.lof ℝ ℕ (deRhamCohomology I M) 0 (deRhamCohomology.const I M 1)
      rw [DirectSum.lmap_lof, deRhamCohomology_map_const])
    (fun x y ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
      | of p a =>
        induction y using DirectSum.induction_on with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
        | of q b =>
          rw [DirectSum.of_mul_of, deRhamAlgebra.gMul_mul]
          change DirectSum.lmap (fun k ↦ deRhamCohomology.map f hf k)
              (DirectSum.lof ℝ ℕ (deRhamCohomology I' M') (p + q)
                (deRhamCohomology.wedge I' M' p q a b)) =
            DirectSum.lmap (fun k ↦ deRhamCohomology.map f hf k)
              (DirectSum.lof ℝ ℕ (deRhamCohomology I' M') p a) *
            DirectSum.lmap (fun k ↦ deRhamCohomology.map f hf k)
              (DirectSum.lof ℝ ℕ (deRhamCohomology I' M') q b)
          rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof,
            deRhamCohomology_map_wedge]
          exact (DirectSum.of_mul_of _ _).symm)

/-- Action of `deRhamAlgebraMap` on a homogeneous degree-`k` element `DirectSum.of`. -/
@[simp]
theorem deRhamAlgebraMap_of {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    (f : M → M') (hf : ContMDiff I I' ∞ f) (k : ℕ) (a : deRhamCohomology I' M' k) :
    deRhamAlgebraMap f hf (DirectSum.of (deRhamCohomology I' M') k a) =
      DirectSum.of (deRhamCohomology I M) k (deRhamCohomology.map f hf k a) := by
  change DirectSum.lmap (fun j ↦ deRhamCohomology.map f hf j)
    (DirectSum.lof ℝ ℕ (deRhamCohomology I' M') k a) = _
  rw [DirectSum.lmap_lof]; rfl

/-- Degree-`k` component of `deRhamAlgebraMap f hf x`. -/
@[simp]
theorem deRhamAlgebraMap_apply_degree {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    (f : M → M') (hf : ContMDiff I I' ∞ f) (x : deRhamAlgebra I' M') (k : ℕ) :
    deRhamAlgebraMap f hf x k = deRhamCohomology.map f hf k (x k) := by
  change DirectSum.lmap (fun j ↦ deRhamCohomology.map f hf j) x k = _
  rw [DirectSum.lmap_apply]

/-- A diffeomorphism induces an `ℝ`-algebra isomorphism on the graded de Rham algebra. -/
def deRhamAlgebraEquivOfDiffeomorph {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    (Φ : M ≃ₘ⟮I, I'⟯ M') :
    deRhamAlgebra I' M' ≃ₐ[ℝ] deRhamAlgebra I M :=
  AlgEquiv.ofAlgHom (deRhamAlgebraMap Φ Φ.contMDiff) (deRhamAlgebraMap Φ.symm Φ.symm.contMDiff)
    (AlgHom.ext fun x ↦ DFinsupp.ext fun k ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, deRhamAlgebraMap_apply_degree,
        ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
      rw [deRhamCohomology_map_congr (show (Φ.symm : M' → M) ∘ Φ = id from
            funext Φ.symm_apply_apply) _ contMDiff_id k,
        deRhamCohomology.map_id, LinearMap.id_apply])
    (AlgHom.ext fun x ↦ DFinsupp.ext fun k ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, deRhamAlgebraMap_apply_degree,
        ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
      rw [deRhamCohomology_map_congr (show (Φ : M → M') ∘ Φ.symm = id from
            funext Φ.apply_symm_apply) _ contMDiff_id k,
        deRhamCohomology.map_id, LinearMap.id_apply])

/-- The homogeneous degree-`k` submodule of `deRhamAlgebra I M`, matching the canonical
internal grading `DirectSum.summand ℝ (deRhamCohomology I M)` with its `GradedAlgebra`
instance. -/
abbrev deRhamSubmodule (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] (k : ℕ) : Submodule ℝ (deRhamAlgebra I M) :=
  DirectSum.summand ℝ (deRhamCohomology I M) k

/-- **The graded-algebra de Rham Künneth homomorphism.** Lifts the pullbacks along `Prod.fst` and
`Prod.snd` to an `ℝ`-algebra homomorphism from the Koszul-signed `GradedTensorProduct` of the
de Rham algebras of `M` and `N` to the de Rham algebra of `M × N`. -/
def kunnethAlgHom (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) →ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  GradedTensorProduct.lift (deRhamSubmodule I M) (deRhamSubmodule J N)
    (deRhamAlgebraMap (I := I.prod J) (I' := I) Prod.fst contMDiff_fst)
    (deRhamAlgebraMap (I := I.prod J) (I' := J) Prod.snd contMDiff_snd)
    fun i j a b ↦ by
      obtain ⟨a₀, ha₀⟩ := DirectSum.mem_summand.mp a.property
      obtain ⟨b₀, hb₀⟩ := DirectSum.mem_summand.mp b.property
      rw [← ha₀, ← hb₀, deRhamAlgebraMap_of, deRhamAlgebraMap_of,
        deRhamAlgebra.of_mul_of_comm, mul_comm i j, Units.smul_def,
        ← Int.cast_smul_eq_zsmul ℝ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Action of `kunnethAlgHom` on a pure tensor `a ⊗ₜ b` in `GradedTensorProduct`. -/
@[simp]
theorem kunnethAlgHom_tmul (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    (a : deRhamAlgebra I M) (b : deRhamAlgebra J N) :
    kunnethAlgHom I J M N (GradedTensorProduct.tmul (R := ℝ) (𝒜 := deRhamSubmodule I M)
        (ℬ := deRhamSubmodule J N) a b) =
      deRhamAlgebraMap (I := I.prod J) (I' := I) Prod.fst contMDiff_fst a *
        deRhamAlgebraMap (I := I.prod J) (I' := J) Prod.snd contMDiff_snd b :=
  GradedTensorProduct.lift_tmul _ _ _ _ _ a b

private def directSumProdEquivSigmaFin (A B : ℕ → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module ℝ (B i)] :
    (⨁ pq : ℕ × ℕ, A pq.1 ⊗[ℝ] B pq.2) ≃ₗ[ℝ]
      ⨁ k : ℕ, ⨁ p : Fin (k + 1), A p.val ⊗[ℝ] B (k - p.val) :=
  let toSum : (⨁ pq : ℕ × ℕ, A pq.1 ⊗[ℝ] B pq.2) →ₗ[ℝ]
      ⨁ k : ℕ, ⨁ p : Fin (k + 1), A p.val ⊗[ℝ] B (k - p.val) :=
    DirectSum.toModule ℝ (ℕ × ℕ) _ fun pq ↦
      (DirectSum.lof ℝ ℕ (fun k ↦ ⨁ p : Fin (k + 1), A p.val ⊗[ℝ] B (k - p.val))
          (pq.1 + pq.2)).comp <|
        (DirectSum.lof ℝ (Fin (pq.1 + pq.2 + 1))
          (fun p : Fin (pq.1 + pq.2 + 1) ↦ A p.val ⊗[ℝ] B (pq.1 + pq.2 - p.val))
          ⟨pq.1, Nat.lt_succ_of_le (Nat.le_add_right pq.1 pq.2)⟩).comp
          ((LinearEquiv.cast (R := ℝ) (M := B)
            (Nat.add_sub_cancel_left pq.1 pq.2).symm).toLinearMap.lTensor (A pq.1))
  let fromSum : (⨁ k : ℕ, ⨁ p : Fin (k + 1), A p.val ⊗[ℝ] B (k - p.val)) →ₗ[ℝ]
      ⨁ pq : ℕ × ℕ, A pq.1 ⊗[ℝ] B pq.2 :=
    DirectSum.toModule ℝ ℕ _ fun k ↦
      DirectSum.toModule ℝ (Fin (k + 1)) _ fun p ↦
        DirectSum.lof ℝ (ℕ × ℕ) (fun pq : ℕ × ℕ ↦ A pq.1 ⊗[ℝ] B pq.2) (p.val, k - p.val)
  LinearEquiv.ofLinearMap toSum fromSum
    (DirectSum.linearMap_ext ℝ fun k ↦ DirectSum.linearMap_ext ℝ fun p ↦
      TensorProduct.ext' fun a b ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toSum, fromSum,
          DirectSum.toModule_lof, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
        have hadd : p.val + (k - p.val) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)
        refine directSum_lof_eq_of_heq hadd ?_
        have hinner : ∀ {m : ℕ} (hm : p.val + (k - p.val) = m) (q : Fin (m + 1))
            (hq : p.val = q.val) (hsub : k - p.val = m - q.val),
            HEq (DirectSum.lof ℝ (Fin (p.val + (k - p.val) + 1))
                  (fun i ↦ A i.val ⊗[ℝ] B (p.val + (k - p.val) - i.val))
                  ⟨p.val, Nat.lt_succ_of_le (Nat.le_add_right p.val (k - p.val))⟩
                  (a ⊗ₜ[ℝ] LinearEquiv.cast (R := ℝ) (M := B)
                    (Nat.add_sub_cancel_left p.val (k - p.val)).symm b))
              (DirectSum.lof ℝ (Fin (m + 1)) (fun i ↦ A i.val ⊗[ℝ] B (m - i.val)) q
                (LinearEquiv.cast (R := ℝ) (M := A) hq a ⊗ₜ[ℝ]
                  LinearEquiv.cast (R := ℝ) (M := B) hsub b)) := by
          rintro m rfl q hq hsub
          have hqe : (⟨p.val, Nat.lt_succ_of_le (Nat.le_add_right p.val (k - p.val))⟩ :
              Fin (p.val + (k - p.val) + 1)) = q := Fin.ext hq
          subst hqe
          exact heq_of_eq (congrArg _ (by rfl))
        simpa using hinner hadd p rfl rfl)
    (DirectSum.linearMap_ext ℝ fun ⟨p, q⟩ ↦ TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toSum, fromSum,
        DirectSum.toModule_lof, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
      refine directSum_lof_eq_of_heq (Prod.ext (rfl : p = p) (Nat.add_sub_cancel_left p q)) ?_
      exact tmul_cast_heq (A := A) (B := B) rfl (Nat.add_sub_cancel_left p q).symm a b)

private theorem directSumProdEquivSigmaFin_symm_lof (A B : ℕ → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module ℝ (B i)]
    (k : ℕ) (p : Fin (k + 1)) (x : A p.val ⊗[ℝ] B (k - p.val)) :
    (directSumProdEquivSigmaFin A B).symm
        (DirectSum.lof ℝ ℕ _ k (DirectSum.lof ℝ (Fin (k + 1)) _ p x)) =
      DirectSum.lof ℝ (ℕ × ℕ) (fun pq : ℕ × ℕ ↦ A pq.1 ⊗[ℝ] B pq.2) (p.val, k - p.val) x := by
  change DirectSum.toModule ℝ ℕ _ (fun k ↦ DirectSum.toModule ℝ (Fin (k + 1)) _ fun p ↦
      DirectSum.lof ℝ (ℕ × ℕ) (fun pq : ℕ × ℕ ↦ A pq.1 ⊗[ℝ] B pq.2) (p.val, k - p.val))
    (DirectSum.lof ℝ ℕ _ k (DirectSum.lof ℝ (Fin (k + 1)) _ p x)) = _
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]

private def gradedTensorEquivDirectSum (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₗ[ℝ]
      ⨁ k : ℕ, ⨁ p : Fin (k + 1),
        deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val) :=
  (GradedTensorProduct.of ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)).symm.trans <|
    (TensorProduct.directSum ℝ ℝ (deRhamCohomology I M) (deRhamCohomology J N)).trans
      (directSumProdEquivSigmaFin (deRhamCohomology I M) (deRhamCohomology J N))

private theorem kunnethAlgHom_comp_gradedTensorEquivDirectSum_symm
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] :
    (kunnethAlgHom I J M N).toLinearMap.comp
        (gradedTensorEquivDirectSum I J M N).symm.toLinearMap =
      DirectSum.lmap fun k ↦ kunnethDegreeMap I J M N k := by
  refine DirectSum.linearMap_ext ℝ fun k ↦ DirectSum.linearMap_ext ℝ fun p ↦
    TensorProduct.ext' fun a b ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap,
    AlgHom.toLinearMap_apply]
  have hsymm : (gradedTensorEquivDirectSum I J M N).symm
        (DirectSum.lof ℝ ℕ _ k (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b))) =
      GradedTensorProduct.tmul (R := ℝ) (𝒜 := deRhamSubmodule I M) (ℬ := deRhamSubmodule J N)
        (DirectSum.of (deRhamCohomology I M) p.val a)
        (DirectSum.of (deRhamCohomology J N) (k - p.val) b) := by
    rw [gradedTensorEquivDirectSum, LinearEquiv.trans_symm, LinearEquiv.trans_symm,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, directSumProdEquivSigmaFin_symm_lof,
      TensorProduct.directSum_symm_lof_tmul, LinearEquiv.symm_symm]
    rfl
  rw [hsymm, kunnethAlgHom_tmul, deRhamAlgebraMap_of, deRhamAlgebraMap_of, DirectSum.of_mul_of,
    deRhamAlgebra.gMul_mul, kunnethDegreeMap_lof_tmul, crossWedge_apply]
  have hadd : p.val + (k - p.val) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : deRhamCohomology (I.prod J) (M × N) n₁),
      HEq x (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (M × N)) h x) := by
    rintro _ _ rfl _; rfl
  exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext hadd (hcast hadd _))

/-- The graded-tensor Künneth algebra homomorphism `kunnethAlgHom I J M N` is bijective whenever
every degree-`k` Künneth map `kunnethDegreeMap I J M N k` is bijective. -/
theorem kunnethAlgHom_bijective_of_degreewise {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    (hdeg : ∀ k, Function.Bijective (kunnethDegreeMap I J M N k)) :
    Function.Bijective (kunnethAlgHom I J M N) :=
  (Function.Bijective.of_comp_iff _ (gradedTensorEquivDirectSum I J M N).symm.bijective).mp <| by
    rw [show (kunnethAlgHom I J M N) ∘ (gradedTensorEquivDirectSum I J M N).symm =
        DirectSum.lmap fun k ↦ kunnethDegreeMap I J M N k from
      funext fun x ↦ LinearMap.congr_fun
        (kunnethAlgHom_comp_gradedTensorEquivDirectSum_symm I J M N) x]
    have hbi :=
      (DirectSum.congrLinearEquiv fun k ↦ LinearEquiv.ofBijective _ (hdeg k)).bijective
    rwa [DirectSum.coe_congrLinearEquiv] at hbi

end GradedAlgebra

end Manifold.DeRham
