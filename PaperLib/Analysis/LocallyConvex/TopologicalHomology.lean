/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ArensMichael
public import PaperLib.Analysis.LocallyConvex.BalancedTensorModule
public import Mathlib.Analysis.Complex.Basic

/-!
# Topological Homology for Locally Convex and Fréchet Algebras

Locally convex chain complexes `LCChainComplex`, `A`-module chain complexes `AModuleChainComplex`,
balanced tensor product complexes `tensorComplex`, admissible free resolutions
`AdmissibleFreeResolution`, the comparison theorem, the bar resolution `barResolution`, and
topological `Tor` groups `tor` with independence of admissible free resolution
`torEquivOfAdmissibleFree`.

## Main declarations

- `LocallyConvex.LCChainComplex`, `LocallyConvex.LCChainMap`, `LocallyConvex.LCChainHomotopy`,
  `LocallyConvex.LCChainHomotopyEquiv`: topological chain complexes, chain maps, homotopies, and
  homotopy invariance of topological homology `LCChainComplex.H`.
- `LocallyConvex.AModuleChainComplex`, `LocallyConvex.tensorComplex`,
  `LocallyConvex.tensorHomotopyEquiv`: `A`-linear chain complexes and balanced completed tensor
  product functoriality on complexes and homotopies.
- `LocallyConvex.AdmissibleFreeResolution`, `LocallyConvex.AdmissibleFreeResolution.comparisonMap`,
  `LocallyConvex.AdmissibleFreeResolution.comparisonHomotopy`,
  `LocallyConvex.AdmissibleFreeResolution.comparisonHomotopyEquiv`: comparison theorem for
  admissible free resolutions.
- `LocallyConvex.BarFactor`, `LocallyConvex.barResolution`, `LocallyConvex.tor`,
  `LocallyConvex.torEquivOfAdmissibleFree`: bar resolution and topological `Tor`.

## References

* Anar Dosi, *Taylor spectrum of a Banach module over the quantum plane*, arXiv:2412.04824
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology UniformSpace
open scoped NNReal TensorProduct

namespace LocallyConvex

section

/-- A chain complex of topological `𝕜`-vector spaces indexed by `ℕ`, `P₀ ← P₁ ← P₂ ← ⋯`. -/
structure LCChainComplex (𝕜 : Type*) [Ring 𝕜] (P : ℕ → Type*)
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)] where
  /-- Differential `d n : P (n + 1) →L[𝕜] P n`. -/
  d : ∀ n : ℕ, P (n + 1) →L[𝕜] P n
  /-- Chain complex identity `d n ∘ d (n + 1) = 0`. -/
  d_comp_d : ∀ n : ℕ, (d n).comp (d (n + 1)) = 0

namespace LCChainComplex

variable {𝕜 : Type*} [Ring 𝕜] {P : ℕ → Type*}
  [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]

/-- Pointwise vanishing of consecutive differentials `C.d n (C.d (n + 1) x) = 0`. -/
theorem d_d (C : LCChainComplex 𝕜 P) (n : ℕ) (x : P (n + 2)) :
    C.d n (C.d (n + 1) x) = 0 :=
  DFunLike.congr_fun (C.d_comp_d n) x

/-- `0`-th homology `P 0 ⧸ im(d 0)` of `C`. -/
abbrev H0 (C : LCChainComplex 𝕜 P) : Type _ :=
  P 0 ⧸ LinearMap.range (C.d 0).toLinearMap

/-- `(n + 1)`-th homology `ker(d n) ⧸ im(d (n + 1))` of `C`. -/
abbrev HSucc (C : LCChainComplex 𝕜 P) (n : ℕ) : Type _ :=
  LinearMap.ker (C.d n).toLinearMap ⧸
    Submodule.comap (LinearMap.ker (C.d n).toLinearMap).subtype
      (LinearMap.range (C.d (n + 1)).toLinearMap)

/-- `k`-th homology group `H_k(C)` of a locally convex chain complex `C`. -/
@[expose] def H (C : LCChainComplex 𝕜 P) : ℕ → Type _
  | 0 => C.H0
  | n + 1 => C.HSucc n

instance instAddCommGroupH (C : LCChainComplex 𝕜 P) : ∀ k : ℕ, AddCommGroup (C.H k)
  | 0 => (inferInstance : AddCommGroup C.H0)
  | n + 1 => (inferInstance : AddCommGroup (C.HSucc n))

instance instModuleH (C : LCChainComplex 𝕜 P) : ∀ k : ℕ, Module 𝕜 (C.H k)
  | 0 => (inferInstance : Module 𝕜 C.H0)
  | n + 1 => (inferInstance : Module 𝕜 (C.HSucc n))

instance instTopologicalSpaceH (C : LCChainComplex 𝕜 P) : ∀ k : ℕ, TopologicalSpace (C.H k)
  | 0 => (inferInstance : TopologicalSpace C.H0)
  | n + 1 => (inferInstance : TopologicalSpace (C.HSucc n))

@[simp] theorem H_zero (C : LCChainComplex 𝕜 P) : C.H 0 = C.H0 := by rfl

@[simp] theorem H_succ (C : LCChainComplex 𝕜 P) (n : ℕ) : C.H (n + 1) = C.HSucc n := by rfl

end LCChainComplex

/-- Continuous chain map between two locally convex chain complexes. -/
structure LCChainMap {𝕜 : Type*} [Ring 𝕜] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    (C : LCChainComplex 𝕜 P) (D : LCChainComplex 𝕜 Q) where
  /-- Degree-wise continuous `𝕜`-linear maps. -/
  f : ∀ n : ℕ, P n →L[𝕜] Q n
  /-- Chain map commutation `d_D ∘ f_{n+1} = f_n ∘ d_C`. -/
  comm : ∀ n : ℕ, (D.d n).comp (f (n + 1)) = (f n).comp (C.d n)

namespace LCChainMap

section

variable {𝕜 : Type*} [Ring 𝕜] {P Q R : ℕ → Type*}
  [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
  [∀ n, AddCommGroup (R n)] [∀ n, Module 𝕜 (R n)] [∀ n, TopologicalSpace (R n)]

/-- Identity chain map. -/
def id (C : LCChainComplex 𝕜 P) : LCChainMap C C where
  f n := ContinuousLinearMap.id 𝕜 (P n)
  comm _ := rfl

@[simp] theorem id_f (C : LCChainComplex 𝕜 P) (n : ℕ) :
    (LCChainMap.id C).f n = ContinuousLinearMap.id 𝕜 (P n) := by rfl

/-- Composition of chain maps. -/
def comp {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q} {E : LCChainComplex 𝕜 R}
    (g : LCChainMap D E) (f : LCChainMap C D) : LCChainMap C E where
  f n := (g.f n).comp (f.f n)
  comm n := by
    rw [← ContinuousLinearMap.comp_assoc, g.comm, ContinuousLinearMap.comp_assoc, f.comm,
      ← ContinuousLinearMap.comp_assoc]

@[simp] theorem comp_f {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    {E : LCChainComplex 𝕜 R} (g : LCChainMap D E) (f : LCChainMap C D) (n : ℕ) :
    (g.comp f).f n = (g.f n).comp (f.f n) := by rfl

end

end LCChainMap

/-- Continuous chain homotopy between two chain maps `f, g : C ⟶ D`. -/
structure LCChainHomotopy {𝕜 : Type*} [Ring 𝕜] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, IsTopologicalAddGroup (Q n)]
    {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    (f g : LCChainMap C D) where
  /-- Homotopy maps `h n : P n →L[𝕜] Q (n + 1)`. -/
  h : ∀ n : ℕ, P n →L[𝕜] Q (n + 1)
  /-- Degree-0 homotopy identity `d_0 ∘ h_0 = f_0 - g_0`. -/
  zero : (D.d 0).comp (h 0) = f.f 0 - g.f 0
  /-- Positive-degree homotopy identity `d_{n+1} ∘ h_{n+1} + h_n ∘ d_n = f_{n+1} - g_{n+1}`. -/
  succ : ∀ n : ℕ, (D.d (n + 1)).comp (h (n + 1)) + (h n).comp (C.d n) =
    f.f (n + 1) - g.f (n + 1)

/-- Continuous chain homotopy equivalence between two locally convex chain complexes. -/
structure LCChainHomotopyEquiv {𝕜 : Type*} [Ring 𝕜] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, IsTopologicalAddGroup (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, IsTopologicalAddGroup (Q n)]
    (C : LCChainComplex 𝕜 P) (D : LCChainComplex 𝕜 Q) where
  /-- Forward chain map. -/
  toFun : LCChainMap C D
  /-- Inverse chain map. -/
  invFun : LCChainMap D C
  /-- Left homotopy `invFun ∘ toFun ~ id_C`. -/
  leftInv : LCChainHomotopy (invFun.comp toFun) (LCChainMap.id C)
  /-- Right homotopy `toFun ∘ invFun ~ id_D`. -/
  rightInv : LCChainHomotopy (toFun.comp invFun) (LCChainMap.id D)

namespace LCChainMap

variable {𝕜 : Type*} [Ring 𝕜] {P Q : ℕ → Type*}
  [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]

/-- Induced continuous `𝕜`-linear map on `H0`. -/
def mapH0 {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q} (φ : LCChainMap C D) :
    C.H0 →L[𝕜] D.H0 where
  toLinearMap :=
    Submodule.liftQ (LinearMap.range (C.d 0).toLinearMap)
      ((LinearMap.range (D.d 0).toLinearMap).mkQ.comp (φ.f 0).toLinearMap) <| by
        rintro _ ⟨x, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, ContinuousLinearMap.coe_coe]
        have hc := DFunLike.congr_fun (φ.comm 0) x
        exact ⟨φ.f 1 x, by simpa using hc⟩
  cont :=
    (Topology.IsQuotientMap.continuous_iff
      (⟨⟨rfl⟩, Submodule.Quotient.mk_surjective _⟩ :
        Topology.IsQuotientMap (Submodule.Quotient.mk : P 0 → C.H0))).mpr
      (continuous_quot_mk.comp (φ.f 0).continuous)

/-- Action of `mapH0` on quotient classes. -/
@[grind =] theorem mapH0_mk {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    (φ : LCChainMap C D) (x : P 0) :
    φ.mapH0 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ.f 0 x) := by
  unfold mapH0; exact Submodule.liftQ_apply _ _ x

private theorem mapHKerMem {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    (φ : LCChainMap C D) (n : ℕ) (x : LinearMap.ker (C.d n).toLinearMap) :
    φ.f (n + 1) x.val ∈ LinearMap.ker (D.d n).toLinearMap := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hc := DFunLike.congr_fun (φ.comm n) x.val
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [hc, show C.d n x.val = 0 from x.property, map_zero]

/-- Induced continuous `𝕜`-linear map on `HSucc n`. -/
def mapHSucc {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q} (φ : LCChainMap C D) (n : ℕ) :
    C.HSucc n →L[𝕜] D.HSucc n where
  toLinearMap :=
    Submodule.liftQ _
      ((Submodule.mkQ _).comp
        ({ toFun := fun x ↦ ⟨φ.f (n + 1) x.val, mapHKerMem φ n x⟩
           map_add' := fun x y ↦ Subtype.ext ((φ.f (n + 1)).map_add x.val y.val)
           map_smul' := fun c x ↦ Subtype.ext ((φ.f (n + 1)).map_smul c x.val) } :
          LinearMap.ker (C.d n).toLinearMap →ₗ[𝕜] LinearMap.ker (D.d n).toLinearMap))
      (by
        rintro x ⟨y, hy⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
        refine ⟨φ.f (n + 2) y, ?_⟩
        have hc := DFunLike.congr_fun (φ.comm (n + 1)) y
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc, show C.d (n + 1) y = x.val from hy])
  cont :=
    (Topology.IsQuotientMap.continuous_iff
      (⟨⟨rfl⟩, Submodule.Quotient.mk_surjective _⟩ :
        Topology.IsQuotientMap
          (Submodule.Quotient.mk : LinearMap.ker (C.d n).toLinearMap → C.HSucc n))).mpr
      (continuous_quot_mk.comp
        (((φ.f (n + 1)).continuous.comp continuous_subtypeVal).subtype_mk _))

/-- Action of `mapHSucc` on quotient classes. -/
@[grind =] theorem mapHSucc_mk {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    (φ : LCChainMap C D) (n : ℕ) (x : LinearMap.ker (C.d n).toLinearMap) :
    φ.mapHSucc n (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      ⟨φ.f (n + 1) x.val, by
        have hx : C.d n x.val = 0 := x.property
        have hc := DFunLike.congr_fun (φ.comm n) x.val
        simpa [hx] using hc⟩ := by
  unfold mapHSucc; exact Submodule.liftQ_apply _ _ x

/-- Induced continuous `𝕜`-linear map on `H k`. -/
def mapH {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q} (φ : LCChainMap C D) :
    ∀ k : ℕ, C.H k →L[𝕜] D.H k
  | 0 =>
    { toFun := φ.mapH0
      map_add' := φ.mapH0.map_add
      map_smul' := φ.mapH0.map_smul
      cont := φ.mapH0.continuous }
  | n + 1 =>
    { toFun := φ.mapHSucc n
      map_add' := (φ.mapHSucc n).map_add
      map_smul' := (φ.mapHSucc n).map_smul
      cont := (φ.mapHSucc n).continuous }

@[simp] theorem mapH_zero_apply {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    (φ : LCChainMap C D) (q : C.H 0) : φ.mapH 0 q = φ.mapH0 q := by rfl

@[simp] theorem mapH_succ_apply {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    (φ : LCChainMap C D) (n : ℕ) (q : C.H (n + 1)) :
    φ.mapH (n + 1) q = φ.mapHSucc n q := by rfl

/-- Functoriality of `mapH` on the identity chain map. -/
theorem mapH_id (C : LCChainComplex 𝕜 P) (k : ℕ) :
    (LCChainMap.id C).mapH k = ContinuousLinearMap.id 𝕜 (C.H k) := by
  cases k with
  | zero =>
    ext q; rw [mapH_zero_apply]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mapH0_mk]; rfl
  | succ n =>
    ext q; rw [mapH_succ_apply]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mapHSucc_mk]; rfl

/-- Functoriality of `mapH` on composition of chain maps. -/
theorem mapH_comp {R : ℕ → Type*}
    [∀ n, AddCommGroup (R n)] [∀ n, Module 𝕜 (R n)] [∀ n, TopologicalSpace (R n)]
    {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q} {E : LCChainComplex 𝕜 R}
    (ψ : LCChainMap D E) (φ : LCChainMap C D) (k : ℕ) :
    (ψ.comp φ).mapH k = (ψ.mapH k).comp (φ.mapH k) := by
  cases k with
  | zero =>
    ext q
    rw [mapH_zero_apply, ContinuousLinearMap.comp_apply, mapH_zero_apply, mapH_zero_apply]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mapH0_mk, mapH0_mk, mapH0_mk]; rfl
  | succ n =>
    ext q
    rw [mapH_succ_apply, ContinuousLinearMap.comp_apply, mapH_succ_apply, mapH_succ_apply]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mapHSucc_mk, mapHSucc_mk, mapHSucc_mk]; rfl

/-- Homotopic continuous chain maps induce identical maps on every homology group `H k`. -/
theorem mapH_eq_of_homotopy [∀ n, IsTopologicalAddGroup (Q n)]
    {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    {φ ψ : LCChainMap C D} (ht : LCChainHomotopy φ ψ) (k : ℕ) :
    φ.mapH k = ψ.mapH k := by
  cases k with
  | zero =>
    ext q
    rw [mapH_zero_apply, mapH_zero_apply]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mapH0_mk, mapH0_mk]
    refine (Submodule.Quotient.eq _).mpr ⟨ht.h 0 x, ?_⟩
    have hz := DFunLike.congr_fun ht.zero x
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, sub_apply] using hz
  | succ n =>
    ext q
    rw [mapH_succ_apply, mapH_succ_apply]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mapHSucc_mk, mapHSucc_mk]
    refine (Submodule.Quotient.eq _).mpr ?_
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨ht.h (n + 1) x.val, ?_⟩
    have hx : C.d n x.val = 0 := x.property
    have hs := DFunLike.congr_fun (ht.succ n) x.val
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, hx, map_zero, add_zero] at hs
    simpa [ContinuousLinearMap.coe_coe] using hs

end LCChainMap

/-- Homotopy equivalence induces topological `𝕜`-linear isomorphisms on all homology groups. -/
def LCChainHomotopyEquiv.equivH {𝕜 : Type*} [Ring 𝕜] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, IsTopologicalAddGroup (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, IsTopologicalAddGroup (Q n)]
    {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    (e : LCChainHomotopyEquiv C D) (k : ℕ) : C.H k ≃L[𝕜] D.H k where
  toFun := e.toFun.mapH k
  invFun := e.invFun.mapH k
  map_add' := (e.toFun.mapH k).map_add
  map_smul' := (e.toFun.mapH k).map_smul
  continuous_toFun := (e.toFun.mapH k).continuous
  continuous_invFun := (e.invFun.mapH k).continuous
  left_inv x := by
    have h := DFunLike.congr_fun
      ((LCChainMap.mapH_comp e.invFun e.toFun k).symm.trans
        ((LCChainMap.mapH_eq_of_homotopy e.leftInv k).trans (LCChainMap.mapH_id C k))) x
    simpa using h
  right_inv y := by
    have h := DFunLike.congr_fun
      ((LCChainMap.mapH_comp e.toFun e.invFun k).symm.trans
        ((LCChainMap.mapH_eq_of_homotopy e.rightInv k).trans (LCChainMap.mapH_id D k))) y
    simpa using h

end

section

/-- A chain complex of left topological `A`-modules over `𝕜`. -/
structure AModuleChainComplex (𝕜 A : Type*) [Ring 𝕜] [Semiring A] (P : ℕ → Type*)
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)] extends LCChainComplex 𝕜 P where
  /-- Left `A`-linearity of differentials. -/
  d_smul : ∀ (n : ℕ) (a : A) (x : P (n + 1)), d n (a • x) = a • d n x

/-- An `A`-linear continuous chain map between `A`-module chain complexes. -/
structure AModuleChainMap {𝕜 A : Type*} [Ring 𝕜] [Semiring A] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, Module A (Q n)]
    (C : AModuleChainComplex 𝕜 A P) (D : AModuleChainComplex 𝕜 A Q)
    extends LCChainMap C.toLCChainComplex D.toLCChainComplex where
  /-- Left `A`-linearity of chain map components. -/
  f_smul : ∀ (n : ℕ) (a : A) (x : P n), f n (a • x) = a • f n x

namespace AModuleChainMap

variable {𝕜 A : Type*} [Ring 𝕜] [Semiring A] {P Q R : ℕ → Type*}
  [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
  [∀ n, Module A (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
  [∀ n, Module A (Q n)]
  [∀ n, AddCommGroup (R n)] [∀ n, Module 𝕜 (R n)] [∀ n, TopologicalSpace (R n)]
  [∀ n, Module A (R n)]

/-- Identity `A`-linear chain map. -/
def id (C : AModuleChainComplex 𝕜 A P) : AModuleChainMap C C where
  toLCChainMap := LCChainMap.id C.toLCChainComplex
  f_smul _ _ _ := rfl

/-- Composition of `A`-linear chain maps. -/
def comp {C : AModuleChainComplex 𝕜 A P} {D : AModuleChainComplex 𝕜 A Q}
    {E : AModuleChainComplex 𝕜 A R}
    (g : AModuleChainMap D E) (f : AModuleChainMap C D) : AModuleChainMap C E where
  toLCChainMap := g.toLCChainMap.comp f.toLCChainMap
  f_smul n a x := by
    simp only [LCChainMap.comp_f, ContinuousLinearMap.comp_apply, f.f_smul, g.f_smul]

end AModuleChainMap

/-- An `A`-linear continuous chain homotopy between `A`-linear chain maps. -/
structure AModuleChainHomotopy {𝕜 A : Type*} [Ring 𝕜] [Semiring A] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, IsTopologicalAddGroup (Q n)] [∀ n, Module A (Q n)]
    {C : AModuleChainComplex 𝕜 A P} {D : AModuleChainComplex 𝕜 A Q}
    (f g : AModuleChainMap C D)
    extends LCChainHomotopy f.toLCChainMap g.toLCChainMap where
  /-- Left `A`-linearity of homotopy operators. -/
  h_smul : ∀ (n : ℕ) (a : A) (x : P n), h n (a • x) = a • h n x

/-- An `A`-linear continuous chain homotopy equivalence between `A`-module chain complexes. -/
structure AModuleChainHomotopyEquiv {𝕜 A : Type*} [Ring 𝕜] [Semiring A] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, IsTopologicalAddGroup (P n)] [∀ n, Module A (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, IsTopologicalAddGroup (Q n)] [∀ n, Module A (Q n)]
    (C : AModuleChainComplex 𝕜 A P) (D : AModuleChainComplex 𝕜 A Q) where
  /-- Forward `A`-linear chain map. -/
  toFun : AModuleChainMap C D
  /-- Inverse `A`-linear chain map. -/
  invFun : AModuleChainMap D C
  /-- Left `A`-linear homotopy `invFun ∘ toFun ~ id_C`. -/
  leftInv : AModuleChainHomotopy (invFun.comp toFun) (AModuleChainMap.id C)
  /-- Right `A`-linear homotopy `toFun ∘ invFun ~ id_D`. -/
  rightInv : AModuleChainHomotopy (toFun.comp invFun) (AModuleChainMap.id D)

private theorem map_id_tmul {𝕜 A M N₁ N₂ : Type*} [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N₁] [Module 𝕜 N₁] [TopologicalSpace N₁] [Module A N₁]
    [AddCommGroup N₂] [Module 𝕜 N₂] [TopologicalSpace N₂] [Module A N₂]
    (g : N₁ →L[𝕜] N₂) (hg : ∀ (a : A) (n : N₁), g (a • n) = a • g n) (m : M) (n : N₁) :
    BalancedCompletedTensor.map (ContinuousLinearMap.id 𝕜 M) g (fun _ _ ↦ rfl) hg
      (BalancedCompletedTensor.tmul 𝕜 A M N₁ m n) =
      BalancedCompletedTensor.tmul 𝕜 A M N₂ m (g n) :=
  (BalancedCompletedTensor.map_tmul (ContinuousLinearMap.id 𝕜 M) g (fun _ _ ↦ rfl) hg m n).trans
    (by rw [ContinuousLinearMap.id_apply])

/-- Balanced completed tensor product complex `M ⊗̂_A C` of a right topological `A`-module `M`
with an `A`-module chain complex `C`. -/
noncomputable def tensorComplex {𝕜 A : Type*} [NormedField 𝕜] [Semiring A]
    (M : Type*) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    {P : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    (C : AModuleChainComplex 𝕜 A P) :
    LCChainComplex 𝕜 (fun n ↦ BalancedCompletedTensor 𝕜 A M (P n)) where
  d n := BalancedCompletedTensor.map (ContinuousLinearMap.id 𝕜 M) (C.d n)
    (fun _ _ ↦ rfl) (C.d_smul n)
  d_comp_d n := BalancedCompletedTensor.continuousLinearMap_ext fun m x ↦ by
    rw [ContinuousLinearMap.comp_apply, zero_apply, map_id_tmul, map_id_tmul,
      C.d_d n x, BalancedCompletedTensor.tmul_zero_right]

@[simp] theorem tensorComplex_d_tmul {𝕜 A : Type*} [NormedField 𝕜] [Semiring A]
    (M : Type*) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    {P : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    (C : AModuleChainComplex 𝕜 A P) (n : ℕ) (m : M) (x : P (n + 1)) :
    (tensorComplex M C).d n (BalancedCompletedTensor.tmul 𝕜 A M (P (n + 1)) m x) =
      BalancedCompletedTensor.tmul 𝕜 A M (P n) m (C.d n x) :=
  map_id_tmul (C.d n) (C.d_smul n) m x

/-- Functorial induced chain map `id_M ⊗̂_A φ` on balanced tensor complexes. -/
noncomputable def tensorChainMap {𝕜 A : Type*} [NormedField 𝕜] [Semiring A]
    (M : Type*) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, Module A (Q n)]
    {C : AModuleChainComplex 𝕜 A P} {D : AModuleChainComplex 𝕜 A Q}
    (φ : AModuleChainMap C D) :
    LCChainMap (tensorComplex M C) (tensorComplex M D) where
  f n := BalancedCompletedTensor.map (ContinuousLinearMap.id 𝕜 M) (φ.f n)
    (fun _ _ ↦ rfl) (φ.f_smul n)
  comm n := BalancedCompletedTensor.continuousLinearMap_ext fun m x ↦ by
    have hc := DFunLike.congr_fun (φ.comm n) x
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_id_tmul,
      tensorComplex_d_tmul, tensorComplex_d_tmul, map_id_tmul, hc]

/-- Functorial induced chain homotopy `id_M ⊗̂_A ht` on balanced tensor complexes. -/
noncomputable def tensorChainHomotopy {𝕜 A : Type*} [NormedField 𝕜] [Semiring A]
    (M : Type*) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, IsTopologicalAddGroup (Q n)] [∀ n, Module A (Q n)]
    {C : AModuleChainComplex 𝕜 A P} {D : AModuleChainComplex 𝕜 A Q}
    {φ ψ : AModuleChainMap C D} (ht : AModuleChainHomotopy φ ψ) :
    LCChainHomotopy (tensorChainMap M φ) (tensorChainMap M ψ) where
  h n := BalancedCompletedTensor.map (ContinuousLinearMap.id 𝕜 M) (ht.h n)
    (fun _ _ ↦ rfl) (ht.h_smul n)
  zero := BalancedCompletedTensor.continuousLinearMap_ext fun m x ↦ by
    have hz := DFunLike.congr_fun ht.zero x
    simp only [ContinuousLinearMap.comp_apply, sub_apply] at hz
    dsimp only [tensorChainMap]
    rw [ContinuousLinearMap.comp_apply, map_id_tmul, tensorComplex_d_tmul, hz, sub_apply,
      map_id_tmul, map_id_tmul, BalancedCompletedTensor.tmul_sub_right]
  succ n := BalancedCompletedTensor.continuousLinearMap_ext fun m x ↦ by
    have hs := DFunLike.congr_fun (ht.succ n) x
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply] at hs
    dsimp only [tensorChainMap]
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      map_id_tmul, tensorComplex_d_tmul, tensorComplex_d_tmul, map_id_tmul,
      ← BalancedCompletedTensor.tmul_add_right, hs, sub_apply, map_id_tmul, map_id_tmul,
      BalancedCompletedTensor.tmul_sub_right]

private theorem lcChainMap_ext {𝕜 : Type*} [Ring 𝕜] {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    {C : LCChainComplex 𝕜 P} {D : LCChainComplex 𝕜 Q}
    {f g : LCChainMap C D} (h : ∀ n, f.f n = g.f n) : f = g := by
  cases f; cases g; congr; exact funext h

private theorem tensorChainMap_id {𝕜 A : Type*} [NormedField 𝕜] [Semiring A]
    (M : Type*) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    {P : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    (C : AModuleChainComplex 𝕜 A P) :
    tensorChainMap M (AModuleChainMap.id C) = LCChainMap.id (tensorComplex M C) :=
  lcChainMap_ext fun _ ↦ BalancedCompletedTensor.map_id

private theorem tensorChainMap_comp {𝕜 A : Type*} [NormedField 𝕜] [Semiring A]
    (M : Type*) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    {P Q R : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, Module A (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, Module A (Q n)]
    [∀ n, AddCommGroup (R n)] [∀ n, Module 𝕜 (R n)] [∀ n, TopologicalSpace (R n)]
    [∀ n, Module A (R n)]
    {C : AModuleChainComplex 𝕜 A P} {D : AModuleChainComplex 𝕜 A Q}
    {E : AModuleChainComplex 𝕜 A R}
    (ψ : AModuleChainMap D E) (φ : AModuleChainMap C D) :
    tensorChainMap M (ψ.comp φ) = (tensorChainMap M ψ).comp (tensorChainMap M φ) :=
  lcChainMap_ext fun n ↦ BalancedCompletedTensor.continuousLinearMap_ext fun m x ↦ by
    dsimp only [tensorChainMap, AModuleChainMap.comp, LCChainMap.comp]
    rw [ContinuousLinearMap.comp_apply, map_id_tmul, map_id_tmul, map_id_tmul,
      ContinuousLinearMap.comp_apply]

/-- Functorial induced chain homotopy equivalence `id_M ⊗̂_A e` on balanced tensor complexes. -/
noncomputable def tensorHomotopyEquiv {𝕜 A : Type*} [NormedField 𝕜] [Semiring A]
    (M : Type*) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    {P Q : ℕ → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module 𝕜 (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, IsTopologicalAddGroup (P n)] [∀ n, Module A (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module 𝕜 (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, IsTopologicalAddGroup (Q n)] [∀ n, Module A (Q n)]
    {C : AModuleChainComplex 𝕜 A P} {D : AModuleChainComplex 𝕜 A Q}
    (e : AModuleChainHomotopyEquiv C D) :
    LCChainHomotopyEquiv (tensorComplex M C) (tensorComplex M D) where
  toFun := tensorChainMap M e.toFun
  invFun := tensorChainMap M e.invFun
  leftInv := by
    rw [← tensorChainMap_comp, ← tensorChainMap_id]
    exact tensorChainHomotopy M e.leftInv
  rightInv := by
    rw [← tensorChainMap_comp, ← tensorChainMap_id]
    exact tensorChainHomotopy M e.rightInv

end

section

/-- An admissible free left topological `A`-module resolution `Pₙ = A ⊗̂ Eₙ` of a left
topological `A`-module `X`, equipped with `A`-linear continuous differentials and a continuous
`𝕜`-linear contracting homotopy. -/
structure AdmissibleFreeResolution {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalRing A]
    (X : Type*) [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [Module A X]
    (E : ℕ → Type*)
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)] where
  /-- Differential `d n : A ⊗̂ E (n + 1) →L[𝕜] A ⊗̂ E n`. -/
  d : ∀ n : ℕ, FreeLeftModule 𝕜 A (E (n + 1)) →L[𝕜] FreeLeftModule 𝕜 A (E n)
  /-- `A`-linearity of differentials. -/
  d_smul : ∀ (n : ℕ) (a : A) (u : FreeLeftModule 𝕜 A (E (n + 1))), d n (a • u) = a • d n u
  /-- Complex condition `d n ∘ d (n + 1) = 0`. -/
  d_comp_d : ∀ n : ℕ, (d n).comp (d (n + 1)) = 0
  /-- Augmentation `ε : A ⊗̂ E 0 →L[𝕜] X`. -/
  ε : FreeLeftModule 𝕜 A (E 0) →L[𝕜] X
  /-- `A`-linearity of augmentation. -/
  ε_smul : ∀ (a : A) (u : FreeLeftModule 𝕜 A (E 0)), ε (a • u) = a • ε u
  /-- Augmentation-differential relation `ε ∘ d 0 = 0`. -/
  ε_comp_d0 : ε.comp (d 0) = 0
  /-- Contracting homotopy at augmentation `s₀ : X →L[𝕜] A ⊗̂ E 0`. -/
  s0 : X →L[𝕜] FreeLeftModule 𝕜 A (E 0)
  /-- Contracting homotopy maps `s n : A ⊗̂ E n →L[𝕜] A ⊗̂ E (n + 1)`. -/
  s : ∀ n : ℕ, FreeLeftModule 𝕜 A (E n) →L[𝕜] FreeLeftModule 𝕜 A (E (n + 1))
  /-- Section property `ε ∘ s₀ = id_X`. -/
  ε_comp_s0 : ε.comp s0 = ContinuousLinearMap.id 𝕜 X
  /-- Degree-0 homotopy identity `d 0 ∘ s 0 + s₀ ∘ ε = id`. -/
  homotopy_zero : (d 0).comp (s 0) + s0.comp ε = ContinuousLinearMap.id 𝕜 _
  /-- Higher-degree homotopy identity `d (n + 1) ∘ s (n + 1) + s n ∘ d n = id`. -/
  homotopy_succ : ∀ n : ℕ, (d (n + 1)).comp (s (n + 1)) + (s n).comp (d n) =
    ContinuousLinearMap.id 𝕜 _

/-- Forgetful projection of an `AdmissibleFreeResolution` to an `LCChainComplex`. -/
def AdmissibleFreeResolution.toChainComplex {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalRing A]
    {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [Module A X]
    {E : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
    (R : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E) :
    LCChainComplex 𝕜 (fun n ↦ FreeLeftModule 𝕜 A (E n)) where
  d := R.d
  d_comp_d := R.d_comp_d

/-- Forgetful projection of an `AdmissibleFreeResolution` to an `AModuleChainComplex`. -/
def AdmissibleFreeResolution.toAModuleChainComplex {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalRing A]
    {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [Module A X]
    {E : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
    (R : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E) :
    AModuleChainComplex 𝕜 A (fun n ↦ FreeLeftModule 𝕜 A (E n)) where
  toLCChainComplex := R.toChainComplex
  d_smul := R.d_smul

/-- Differential accessor for `AdmissibleFreeResolution.toChainComplex`. -/
@[simp] theorem AdmissibleFreeResolution.toChainComplex_d {𝕜 A : Type*}
    [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A] [TopologicalSpace A]
    [IsTopologicalRing A] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [Module A X] {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)]
    [∀ n, TopologicalSpace (E n)]
    (R : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E) (n : ℕ) :
    R.toChainComplex.d n = R.d n := by rfl

/-- Differential accessor for `AdmissibleFreeResolution.toAModuleChainComplex`. -/
@[simp] theorem AdmissibleFreeResolution.toAModuleChainComplex_d {𝕜 A : Type*}
    [NontriviallyNormedField 𝕜] [Ring A] [Algebra 𝕜 A] [TopologicalSpace A]
    [IsTopologicalRing A] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [Module A X] {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)]
    [∀ n, TopologicalSpace (E n)]
    (R : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E) (n : ℕ) :
    R.toAModuleChainComplex.d n = R.d n := by rfl

section

variable {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [UniformSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [Module A X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [T2Space Y] [Module A Y]
  {E : ℕ → Type*} {F : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, PolynormableSpace 𝕜 (E n)] [∀ n, ContinuousSub (E n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)] [∀ n, UniformSpace (F n)]

private noncomputable def comparisonMapAux
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F) (f : X →L[𝕜] Y) :
    ∀ n : ℕ, FreeLeftModule 𝕜 A (E n) →L[𝕜] FreeLeftModule 𝕜 A (F n)
  | 0 => FreeLeftModule.lift (R₂.s0.comp (f.comp (R₁.ε.comp (FreeLeftModule.unitCLM 𝕜 A (E 0)))))
  | n + 1 =>
    let prev := comparisonMapAux R₁ R₂ f n
    FreeLeftModule.lift ((R₂.s n).comp (prev.comp ((R₁.d n).comp
      (FreeLeftModule.unitCLM 𝕜 A (E (n + 1))))))

omit [T2Space Y] in
private theorem comparisonMapAux_smul
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F) (f : X →L[𝕜] Y) (n : ℕ) (a : A)
    (u : FreeLeftModule 𝕜 A (E n)) :
    comparisonMapAux R₁ R₂ f n (a • u) = a • comparisonMapAux R₁ R₂ f n u := by
  cases n with
  | zero => exact FreeLeftModule.lift_smul _ a u
  | succ _ => exact FreeLeftModule.lift_smul _ a u

private theorem comparisonMapAux_ε
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F)
    (f : X →L[𝕜] Y) (hf : ∀ (a : A) (x : X), f (a • x) = a • f x) :
    R₂.ε.comp (comparisonMapAux R₁ R₂ f 0) = f.comp R₁.ε := by
  refine FreeLeftModule.continuousLinearMap_ext fun a e ↦ ?_
  have ha : FreeLeftModule.tmul 𝕜 A (E 0) a e = a • FreeLeftModule.unitCLM 𝕜 A (E 0) e := by simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ha,
    comparisonMapAux_smul, R₂.ε_smul, R₁.ε_smul, hf a _]
  congr 1
  change R₂.ε (FreeLeftModule.lift _ (FreeLeftModule.unitCLM 𝕜 A (E 0) e)) =
    f (R₁.ε (FreeLeftModule.unitCLM 𝕜 A (E 0) e))
  rw [FreeLeftModule.lift_unitCLM]
  exact DFunLike.congr_fun R₂.ε_comp_s0 _

private theorem comparisonMapAux_comm
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F)
    (f : X →L[𝕜] Y) (hf : ∀ (a : A) (x : X), f (a • x) = a • f x) :
    ∀ n : ℕ, (R₂.d n).comp (comparisonMapAux R₁ R₂ f (n + 1)) =
      (comparisonMapAux R₁ R₂ f n).comp (R₁.d n) := by
  intro n
  induction n with
  | zero =>
    refine FreeLeftModule.continuousLinearMap_ext fun a e ↦ ?_
    have ha : FreeLeftModule.tmul 𝕜 A (E 1) a e = a • FreeLeftModule.unitCLM 𝕜 A (E 1) e := by simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ha,
      comparisonMapAux_smul, R₂.d_smul, R₁.d_smul, comparisonMapAux_smul]
    congr 1
    change R₂.d 0 (FreeLeftModule.lift _ (FreeLeftModule.unitCLM 𝕜 A (E 1) e)) = _
    rw [FreeLeftModule.lift_unitCLM]
    simp only [ContinuousLinearMap.comp_apply]
    have hhz := DFunLike.congr_fun R₂.homotopy_zero
      (comparisonMapAux R₁ R₂ f 0 (R₁.d 0 (FreeLeftModule.unitCLM 𝕜 A (E 1) e)))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhz
    have hε : R₂.ε (comparisonMapAux R₁ R₂ f 0 (R₁.d 0 (FreeLeftModule.unitCLM 𝕜 A (E 1) e))) =
        0 := by
      have hc := DFunLike.congr_fun (comparisonMapAux_ε R₁ R₂ f hf)
        (R₁.d 0 (FreeLeftModule.unitCLM 𝕜 A (E 1) e))
      have hd := DFunLike.congr_fun R₁.ε_comp_d0 (FreeLeftModule.unitCLM 𝕜 A (E 1) e)
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hc hd
      rw [hc, hd, map_zero]
    rw [hε, map_zero, add_zero] at hhz
    exact hhz
  | succ m ih =>
    refine FreeLeftModule.continuousLinearMap_ext fun a e ↦ ?_
    have ha : FreeLeftModule.tmul 𝕜 A (E (m + 2)) a e =
        a • FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e := by simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ha,
      comparisonMapAux_smul, R₂.d_smul, R₁.d_smul, comparisonMapAux_smul]
    congr 1
    change R₂.d (m + 1) (FreeLeftModule.lift _ (FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e)) = _
    rw [FreeLeftModule.lift_unitCLM]
    simp only [ContinuousLinearMap.comp_apply]
    have hhs := DFunLike.congr_fun (R₂.homotopy_succ m)
      (comparisonMapAux R₁ R₂ f (m + 1) (R₁.d (m + 1) (FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e)))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhs
    have hd : R₂.d m (comparisonMapAux R₁ R₂ f (m + 1)
        (R₁.d (m + 1) (FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e))) = 0 := by
      have hc := DFunLike.congr_fun ih (R₁.d (m + 1) (FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e))
      have hdd := DFunLike.congr_fun (R₁.d_comp_d m) (FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e)
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hc hdd
      rw [hc, hdd, map_zero]
    rw [hd, map_zero, add_zero] at hhs
    exact hhs

/-- Comparison lift of an `A`-linear continuous map `f : X →L[𝕜] Y` to an `A`-linear chain
map `R₁ → R₂` between admissible free resolutions. -/
noncomputable def AdmissibleFreeResolution.comparisonMap
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F) (f : X →L[𝕜] Y)
    (hf : ∀ (a : A) (x : X), f (a • x) = a • f x) :
    AModuleChainMap R₁.toAModuleChainComplex R₂.toAModuleChainComplex where
  f := comparisonMapAux R₁ R₂ f
  comm := comparisonMapAux_comm R₁ R₂ f hf
  f_smul := comparisonMapAux_smul R₁ R₂ f

/-- Augmentation compatibility of `AdmissibleFreeResolution.comparisonMap`. -/
theorem AdmissibleFreeResolution.comparisonMap_ε
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F) (f : X →L[𝕜] Y)
    (hf : ∀ (a : A) (x : X), f (a • x) = a • f x) :
    R₂.ε.comp ((R₁.comparisonMap R₂ f hf).f 0) = f.comp R₁.ε :=
  comparisonMapAux_ε R₁ R₂ f hf

private noncomputable def comparisonHomotopyAux
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F)
    (φ ψ : AModuleChainMap R₁.toAModuleChainComplex R₂.toAModuleChainComplex) :
    ∀ n : ℕ, FreeLeftModule 𝕜 A (E n) →L[𝕜] FreeLeftModule 𝕜 A (F (n + 1))
  | 0 => FreeLeftModule.lift ((R₂.s 0).comp ((φ.f 0 - ψ.f 0).comp
      (FreeLeftModule.unitCLM 𝕜 A (E 0))))
  | n + 1 =>
    let prev := comparisonHomotopyAux R₁ R₂ φ ψ n
    FreeLeftModule.lift ((R₂.s (n + 1)).comp (((φ.f (n + 1) - ψ.f (n + 1)) -
      prev.comp (R₁.d n)).comp (FreeLeftModule.unitCLM 𝕜 A (E (n + 1)))))

omit [T2Space Y] in
private theorem comparisonHomotopyAux_smul
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F)
    (φ ψ : AModuleChainMap R₁.toAModuleChainComplex R₂.toAModuleChainComplex) (n : ℕ) (a : A)
    (u : FreeLeftModule 𝕜 A (E n)) :
    comparisonHomotopyAux R₁ R₂ φ ψ n (a • u) =
      a • comparisonHomotopyAux R₁ R₂ φ ψ n u := by
  cases n with
  | zero => exact FreeLeftModule.lift_smul _ a u
  | succ _ => exact FreeLeftModule.lift_smul _ a u

omit [T2Space Y] in
private theorem comparisonHomotopyAux_zero
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F)
    (φ ψ : AModuleChainMap R₁.toAModuleChainComplex R₂.toAModuleChainComplex)
    (hε : R₂.ε.comp (φ.f 0) = R₂.ε.comp (ψ.f 0)) :
    (R₂.d 0).comp (comparisonHomotopyAux R₁ R₂ φ ψ 0) = φ.f 0 - ψ.f 0 := by
  refine FreeLeftModule.continuousLinearMap_ext fun a e ↦ ?_
  have ha : FreeLeftModule.tmul 𝕜 A (E 0) a e = a • FreeLeftModule.unitCLM 𝕜 A (E 0) e := by simp
  rw [ContinuousLinearMap.comp_apply, sub_apply, ha,
    comparisonHomotopyAux_smul, R₂.d_smul, φ.f_smul, ψ.f_smul, ← smul_sub]
  congr 1
  change R₂.d 0 (FreeLeftModule.lift _ (FreeLeftModule.unitCLM 𝕜 A (E 0) e)) = _
  rw [FreeLeftModule.lift_unitCLM]
  simp only [ContinuousLinearMap.comp_apply]
  have hhz := DFunLike.congr_fun R₂.homotopy_zero
    ((φ.f 0 - ψ.f 0) (FreeLeftModule.unitCLM 𝕜 A (E 0) e))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhz
  have hε0 : R₂.ε ((φ.f 0 - ψ.f 0) (FreeLeftModule.unitCLM 𝕜 A (E 0) e)) = 0 := by
    have hc1 := DFunLike.congr_fun hε (FreeLeftModule.unitCLM 𝕜 A (E 0) e)
    simp only [sub_apply, map_sub, ContinuousLinearMap.comp_apply] at hc1 ⊢
    exact sub_eq_zero.mpr hc1
  rw [hε0, map_zero, add_zero] at hhz
  exact hhz

omit [T2Space Y] in
private theorem comparisonHomotopyAux_succ
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F)
    (φ ψ : AModuleChainMap R₁.toAModuleChainComplex R₂.toAModuleChainComplex)
    (hε : R₂.ε.comp (φ.f 0) = R₂.ε.comp (ψ.f 0)) (n : ℕ) :
    (R₂.d (n + 1)).comp (comparisonHomotopyAux R₁ R₂ φ ψ (n + 1)) +
      (comparisonHomotopyAux R₁ R₂ φ ψ n).comp (R₁.d n) =
      φ.f (n + 1) - ψ.f (n + 1) := by
  induction n with
  | zero =>
    refine FreeLeftModule.continuousLinearMap_ext fun a e ↦ ?_
    have ha : FreeLeftModule.tmul 𝕜 A (E 1) a e = a • FreeLeftModule.unitCLM 𝕜 A (E 1) e := by
      simp
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply]
    rw [ha, comparisonHomotopyAux_smul, R₂.d_smul, R₁.d_smul,
      comparisonHomotopyAux_smul, φ.f_smul, ψ.f_smul, ← smul_sub, ← smul_add]
    congr 1
    let u := FreeLeftModule.unitCLM 𝕜 A (E 1) e
    change R₂.d 1 (FreeLeftModule.lift _ u) + comparisonHomotopyAux R₁ R₂ φ ψ 0 (R₁.d 0 u) =
      φ.f 1 u - ψ.f 1 u
    rw [FreeLeftModule.lift_unitCLM]
    simp only [ContinuousLinearMap.comp_apply, sub_apply]
    let w := (φ.f 1 u - ψ.f 1 u) - comparisonHomotopyAux R₁ R₂ φ ψ 0 (R₁.d 0 u)
    have hhs := DFunLike.congr_fun (R₂.homotopy_succ 0) w
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhs
    have hzero : R₂.d 0 w = 0 := by
      have h1 := DFunLike.congr_fun (φ.comm 0) u
      have h2 := DFunLike.congr_fun (ψ.comm 0) u
      have h3 := DFunLike.congr_fun (comparisonHomotopyAux_zero R₁ R₂ φ ψ hε) (R₁.d 0 u)
      dsimp only [AdmissibleFreeResolution.toAModuleChainComplex,
        AdmissibleFreeResolution.toChainComplex] at h1 h2
      simp only [ContinuousLinearMap.comp_apply, sub_apply] at h1 h2 h3
      dsimp only [w]
      rw [map_sub, map_sub, h1, h2, h3, sub_self]
    rw [hzero, map_zero, add_zero] at hhs
    change (R₂.d (0 + 1)) ((R₂.s (0 + 1)) w) + comparisonHomotopyAux R₁ R₂ φ ψ 0 (R₁.d 0 u) =
      φ.f 1 u - ψ.f 1 u
    rw [hhs]
    exact sub_add_cancel _ _
  | succ m ih =>
    refine FreeLeftModule.continuousLinearMap_ext fun a e ↦ ?_
    have ha : FreeLeftModule.tmul 𝕜 A (E (m + 2)) a e =
        a • FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e := by simp
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply]
    rw [ha, comparisonHomotopyAux_smul, R₂.d_smul, R₁.d_smul,
      comparisonHomotopyAux_smul, φ.f_smul, ψ.f_smul, ← smul_sub, ← smul_add]
    congr 1
    let u := FreeLeftModule.unitCLM 𝕜 A (E (m + 2)) e
    change R₂.d (m + 2) (FreeLeftModule.lift _ u) +
        comparisonHomotopyAux R₁ R₂ φ ψ (m + 1) (R₁.d (m + 1) u) =
      φ.f (m + 2) u - ψ.f (m + 2) u
    rw [FreeLeftModule.lift_unitCLM]
    simp only [ContinuousLinearMap.comp_apply, sub_apply]
    let w := (φ.f (m + 2) u - ψ.f (m + 2) u) -
      comparisonHomotopyAux R₁ R₂ φ ψ (m + 1) (R₁.d (m + 1) u)
    have hhs := DFunLike.congr_fun (R₂.homotopy_succ (m + 1)) w
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhs
    have hzero : R₂.d (m + 1) w = 0 := by
      have h1 := DFunLike.congr_fun (φ.comm (m + 1)) u
      have h2 := DFunLike.congr_fun (ψ.comm (m + 1)) u
      have h3 := DFunLike.congr_fun ih (R₁.d (m + 1) u)
      have hdd : R₁.d m (R₁.d (m + 1) u) = 0 := DFunLike.congr_fun (R₁.d_comp_d m) u
      dsimp only [AdmissibleFreeResolution.toAModuleChainComplex,
        AdmissibleFreeResolution.toChainComplex] at h1 h2
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        sub_apply, hdd, map_zero, add_zero] at h1 h2 h3
      dsimp only [w]
      rw [map_sub, map_sub, h1, h2, h3, sub_self]
    rw [hzero, map_zero, add_zero] at hhs
    change (R₂.d (m + 1 + 1)) ((R₂.s (m + 1 + 1)) w) +
        comparisonHomotopyAux R₁ R₂ φ ψ (m + 1) (R₁.d (m + 1) u) =
      φ.f (m + 2) u - ψ.f (m + 2) u
    rw [hhs]
    exact sub_add_cancel _ _

/-- Any two `A`-linear continuous chain maps between admissible free resolutions lifting the
same augmentation map are connected by an `A`-linear continuous chain homotopy. -/
noncomputable def AdmissibleFreeResolution.comparisonHomotopy
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) Y F)
    (φ ψ : AModuleChainMap R₁.toAModuleChainComplex R₂.toAModuleChainComplex)
    (hε : R₂.ε.comp (φ.f 0) = R₂.ε.comp (ψ.f 0)) :
    AModuleChainHomotopy φ ψ where
  h := comparisonHomotopyAux R₁ R₂ φ ψ
  zero := comparisonHomotopyAux_zero R₁ R₂ φ ψ hε
  succ := comparisonHomotopyAux_succ R₁ R₂ φ ψ hε
  h_smul := comparisonHomotopyAux_smul R₁ R₂ φ ψ

end

section

variable {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [UniformSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T2Space X] [Module A X]
  {E : ℕ → Type*} {F : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, UniformSpace (E n)]
  [∀ n, PolynormableSpace 𝕜 (E n)] [∀ n, ContinuousSub (E n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)] [∀ n, UniformSpace (F n)]
  [∀ n, PolynormableSpace 𝕜 (F n)] [∀ n, ContinuousSub (F n)]

/-- Any two admissible free resolutions of the same left topological `A`-module `X` are
`A`-linearly chain homotopy equivalent. -/
noncomputable def AdmissibleFreeResolution.comparisonHomotopyEquiv
    (R₁ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E)
    (R₂ : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X F) :
    AModuleChainHomotopyEquiv R₁.toAModuleChainComplex R₂.toAModuleChainComplex :=
  let φ := R₁.comparisonMap R₂ (ContinuousLinearMap.id 𝕜 X) (fun _ _ ↦ rfl)
  let ψ := R₂.comparisonMap R₁ (ContinuousLinearMap.id 𝕜 X) (fun _ _ ↦ rfl)
  { toFun := φ
    invFun := ψ
    leftInv := R₁.comparisonHomotopy R₁ (ψ.comp φ) (AModuleChainMap.id R₁.toAModuleChainComplex) <|
      by
        change R₁.ε.comp ((ψ.f 0).comp (φ.f 0)) = R₁.ε.comp (ContinuousLinearMap.id 𝕜 _)
        rw [← ContinuousLinearMap.comp_assoc,
          R₂.comparisonMap_ε R₁ (ContinuousLinearMap.id 𝕜 X) (fun _ _ ↦ rfl),
          ContinuousLinearMap.id_comp,
          R₁.comparisonMap_ε R₂ (ContinuousLinearMap.id 𝕜 X) (fun _ _ ↦ rfl)]
        rfl
    rightInv := R₂.comparisonHomotopy R₂ (φ.comp ψ)
        (AModuleChainMap.id R₂.toAModuleChainComplex) <| by
      change R₂.ε.comp ((φ.f 0).comp (ψ.f 0)) = R₂.ε.comp (ContinuousLinearMap.id 𝕜 _)
      rw [← ContinuousLinearMap.comp_assoc,
        R₁.comparisonMap_ε R₂ (ContinuousLinearMap.id 𝕜 X) (fun _ _ ↦ rfl),
        ContinuousLinearMap.id_comp,
        R₂.comparisonMap_ε R₁ (ContinuousLinearMap.id 𝕜 X) (fun _ _ ↦ rfl)]
      rfl }

end

end

section

universe u₁ u₂ u₃ u₄

/-- Bundled recursive data for the bar resolution factor `BarFactor 𝕜 A X n`. -/
@[expose] noncomputable def BarFactor.level (𝕜 : Type u₁) (A : Type u₂) (X : Type u₃)
    [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] :
    ℕ → Σ' (T : Type (max u₂ u₃)) (_ : AddCommGroup T) (_ : Module 𝕜 T), UniformSpace T
  | 0 => ⟨ULift.{u₂, u₃} X, inferInstance, inferInstance,
      UniformSpace.comap ULift.down inferInstance⟩
  | n + 1 =>
    let p := BarFactor.level 𝕜 A X n
    let _ := p.2.1; let _ := p.2.2.1; let _ := p.2.2.2.toTopologicalSpace
    ⟨FreeLeftModule 𝕜 A p.1, inferInstance, inferInstance, inferInstance⟩

/-- `n`-th iterated generating factor `A^{⊗̂ n} ⊗̂ X` of the bar resolution, with
`BarFactor 𝕜 A X 0 = ULift X` and
`BarFactor 𝕜 A X (n + 1) = FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n)`. -/
@[expose] def BarFactor (𝕜 : Type u₁) (A : Type u₂) (X : Type u₃)
    [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] (n : ℕ) : Type (max u₂ u₃) :=
  (BarFactor.level 𝕜 A X n).1

namespace BarFactor

private theorem isUniformInducing_down {X : Type u₃} [UniformSpace X] :
    @IsUniformInducing (ULift.{u₂, u₃} X) X (UniformSpace.comap ULift.down inferInstance) _
      ULift.down := ⟨rfl⟩

private theorem isInducing_down {X : Type u₃} [UniformSpace X] :
    @Topology.IsInducing (ULift.{u₂, u₃} X) X
      (UniformSpace.comap ULift.down inferInstance).toTopologicalSpace _ ULift.down :=
  (isUniformInducing_down.{u₂, u₃} (X := X)).isInducing

section

variable (𝕜 : Type u₁) (A : Type u₂) (X : Type u₃) [NontriviallyNormedField 𝕜]
  [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
  [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]

/-- Additive group structure on `BarFactor 𝕜 A X n`. -/
noncomputable instance instAddCommGroup (n : ℕ) : AddCommGroup (BarFactor 𝕜 A X n) :=
  (BarFactor.level 𝕜 A X n).2.1

/-- `𝕜`-module structure on `BarFactor 𝕜 A X n`. -/
noncomputable instance instModule (n : ℕ) : Module 𝕜 (BarFactor 𝕜 A X n) :=
  (BarFactor.level 𝕜 A X n).2.2.1

/-- Uniform structure on `BarFactor 𝕜 A X n`. -/
noncomputable instance instUniformSpace (n : ℕ) : UniformSpace (BarFactor 𝕜 A X n) :=
  (BarFactor.level 𝕜 A X n).2.2.2

/-- Uniform additive group structure on `BarFactor 𝕜 A X n`. -/
instance instIsUniformAddGroup [IsUniformAddGroup X] (n : ℕ) :
    IsUniformAddGroup (BarFactor 𝕜 A X n) :=
  match n with
  | 0 => (isUniformInducing_down.{u₂, u₃} (X := X)).isUniformAddGroup
      (AddMonoidHom.mk' (ULift.down : BarFactor 𝕜 A X 0 → X) fun _ _ ↦ rfl)
  | n + 1 => let _ := instIsUniformAddGroup n
    show IsUniformAddGroup (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n)) from inferInstance

/-- Hausdorff separation on `BarFactor 𝕜 A X n`. -/
instance instT2Space [T2Space X] (n : ℕ) : T2Space (BarFactor 𝕜 A X n) :=
  match n with
  | 0 => Topology.IsEmbedding.t2Space ⟨isInducing_down.{u₂, u₃} (X := X), ULift.down_injective⟩
  | n + 1 => let _ := instT2Space n
    show T2Space (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n)) from inferInstance

/-- Completeness of `BarFactor 𝕜 A X n`. -/
instance instCompleteSpace [CompleteSpace X] (n : ℕ) : CompleteSpace (BarFactor 𝕜 A X n) :=
  match n with
  | 0 =>
    have hcomp : IsComplete (Set.range (ULift.down : ULift.{u₂, u₃} X → X)) := by
      rw [Set.range_eq_univ.mpr ULift.down_surjective]
      exact isComplete_univ
    (@completeSpace_iff_isComplete_range (BarFactor 𝕜 A X 0) X
      (instUniformSpace 𝕜 A X 0) _ ULift.down
      (isUniformInducing_down.{u₂, u₃} (X := X))).mpr hcomp
  | n + 1 => let _ := instCompleteSpace n
    show CompleteSpace (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n)) from inferInstance

/-- Continuous `𝕜`-scalar multiplication on `BarFactor 𝕜 A X n`. -/
instance instContinuousSMul [ContinuousSMul 𝕜 X] (n : ℕ) :
    ContinuousSMul 𝕜 (BarFactor 𝕜 A X n) :=
  match n with
  | 0 => ⟨(isInducing_down.{u₂, u₃} (X := X)).continuous_iff.mpr
      (continuous_smul.comp (continuous_fst.prodMk
        ((isInducing_down.{u₂, u₃} (X := X)).continuous.comp continuous_snd)))⟩
  | n + 1 => let _ := instContinuousSMul n
    show ContinuousSMul 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n)) from inferInstance

/-- Canonical topological `𝕜`-linear identification `BarFactor 𝕜 A X 0 ≃L[𝕜] X`. -/
def zeroEquiv : BarFactor 𝕜 A X 0 ≃L[𝕜] X where
  toFun := ULift.down; invFun := ULift.up
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (isInducing_down.{u₂, u₃} (X := X)).continuous
  continuous_invFun := (isInducing_down.{u₂, u₃} (X := X)).continuous_iff.mpr continuous_id

/-- Polynormable locally convex structure on `BarFactor 𝕜 A X n`. -/
instance instPolynormableSpace [PolynormableSpace 𝕜 X] (n : ℕ) :
    PolynormableSpace 𝕜 (BarFactor 𝕜 A X n) :=
  match n with
  | 0 => let e := zeroEquiv 𝕜 A X
    (e.toHomeomorph.isInducing.withSeminorms (f := e.toLinearMap)
      (PolynormableSpace.withSeminorms 𝕜 X)).toPolynormableSpace
  | n + 1 => let _ := instPolynormableSpace n
    show PolynormableSpace 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n)) from inferInstance

/-- Definitional bridge `FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n) ≃L[𝕜] BarFactor 𝕜 A X (n + 1)`. -/
def succEquiv (n : ℕ) :
    FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n) ≃L[𝕜] BarFactor 𝕜 A X (n + 1) where
  toFun := id; invFun := id
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

end

end BarFactor

section

section

variable (𝕜 : Type u₁) (A : Type u₂) (X : Type u₃) [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [UniformSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
  [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [T2Space X]
  [CompleteSpace X] [PolynormableSpace 𝕜 X]
  [Module A X] [IsScalarTower 𝕜 A X] [ContinuousSMul A X]

private noncomputable def barAugmentation :
    FreeLeftModule 𝕜 A (BarFactor 𝕜 A X 0) →L[𝕜] X :=
  FreeLeftModule.lift (BarFactor.zeroEquiv 𝕜 A X).toContinuousLinearMap

private noncomputable def barSection0 :
    X →L[𝕜] FreeLeftModule 𝕜 A (BarFactor 𝕜 A X 0) :=
  (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 0)).comp
    (BarFactor.zeroEquiv 𝕜 A X).symm.toContinuousLinearMap

private noncomputable def barHomotopy (n : ℕ) :
    FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n) →L[𝕜] FreeLeftModule 𝕜 A (BarFactor 𝕜 A X (n + 1)) :=
  (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X (n + 1))).comp
    (BarFactor.succEquiv 𝕜 A X n).toContinuousLinearMap

private noncomputable def barDiff :
    ∀ n : ℕ, FreeLeftModule 𝕜 A (BarFactor 𝕜 A X (n + 1)) →L[𝕜]
      FreeLeftModule 𝕜 A (BarFactor 𝕜 A X n)
  | 0 => FreeLeftModule.lift
      ((ContinuousLinearMap.id 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X 0)) -
        (barSection0 𝕜 A X).comp (barAugmentation 𝕜 A X)).comp
        (BarFactor.succEquiv 𝕜 A X 0).symm.toContinuousLinearMap)
  | n + 1 =>
    let dn := barDiff n
    FreeLeftModule.lift
      ((ContinuousLinearMap.id 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X (n + 1))) -
        (barHomotopy 𝕜 A X n).comp dn).comp
        (BarFactor.succEquiv 𝕜 A X (n + 1)).symm.toContinuousLinearMap)

end

section

variable (𝕜 : Type u₁) (A : Type u₂) (X : Type u₃) [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [UniformSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
  [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [T2Space X]
  [CompleteSpace X] [PolynormableSpace 𝕜 X]
  [Module A X] [IsScalarTower 𝕜 A X] [ContinuousSMul A X]

private theorem barAugmentation_comp_barSection0 :
    (barAugmentation 𝕜 A X).comp (barSection0 𝕜 A X) = ContinuousLinearMap.id 𝕜 X := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, barAugmentation, barSection0,
    ContinuousLinearEquiv.coe_coe, FreeLeftModule.lift_unitCLM,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]

private theorem barDiff_smul (n : ℕ) (a : A)
    (u : FreeLeftModule 𝕜 A (BarFactor 𝕜 A X (n + 1))) :
    barDiff 𝕜 A X n (a • u) = a • barDiff 𝕜 A X n u := by
  cases n with
  | zero => exact FreeLeftModule.lift_smul _ a u
  | succ _ => exact FreeLeftModule.lift_smul _ a u

private theorem barHomotopy_zero :
    (barDiff 𝕜 A X 0).comp (barHomotopy 𝕜 A X 0) +
      (barSection0 𝕜 A X).comp (barAugmentation 𝕜 A X) =
      ContinuousLinearMap.id 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X 0)) := by
  apply ContinuousLinearMap.ext; intro u
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  change barDiff 𝕜 A X 0
      (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 1) (BarFactor.succEquiv 𝕜 A X 0 u)) +
      barSection0 𝕜 A X (barAugmentation 𝕜 A X u) = u
  have h0 : barDiff 𝕜 A X 0 = FreeLeftModule.lift
      ((ContinuousLinearMap.id 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X 0)) -
        (barSection0 𝕜 A X).comp (barAugmentation 𝕜 A X)).comp
        (BarFactor.succEquiv 𝕜 A X 0).symm.toContinuousLinearMap) := rfl
  rw [h0, FreeLeftModule.lift_unitCLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, sub_apply, ContinuousLinearMap.id_apply]
  exact sub_add_cancel u _

private theorem barHomotopy_succ (n : ℕ) :
    (barDiff 𝕜 A X (n + 1)).comp (barHomotopy 𝕜 A X (n + 1)) +
      (barHomotopy 𝕜 A X n).comp (barDiff 𝕜 A X n) =
      ContinuousLinearMap.id 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X (n + 1))) := by
  apply ContinuousLinearMap.ext; intro u
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  change barDiff 𝕜 A X (n + 1)
      (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X (n + 2))
        (BarFactor.succEquiv 𝕜 A X (n + 1) u)) +
      barHomotopy 𝕜 A X n (barDiff 𝕜 A X n u) = u
  have hdiff : barDiff 𝕜 A X (n + 1) =
      FreeLeftModule.lift
        ((ContinuousLinearMap.id 𝕜 (FreeLeftModule 𝕜 A (BarFactor 𝕜 A X (n + 1))) -
          (barHomotopy 𝕜 A X n).comp (barDiff 𝕜 A X n)).comp
          (BarFactor.succEquiv 𝕜 A X (n + 1)).symm.toContinuousLinearMap) := rfl
  rw [hdiff, FreeLeftModule.lift_unitCLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, sub_apply, ContinuousLinearMap.id_apply]
  exact sub_add_cancel u _

private theorem barAugmentation_comp_barDiff0 :
    (barAugmentation 𝕜 A X).comp (barDiff 𝕜 A X 0) = 0 := by
  refine FreeLeftModule.continuousLinearMap_ext fun a b ↦ ?_
  have ha : FreeLeftModule.tmul 𝕜 A (BarFactor 𝕜 A X 1) a b =
      a • FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 1) b := by simp
  rw [ContinuousLinearMap.comp_apply, ha, barDiff_smul, zero_apply]
  rw [show barAugmentation 𝕜 A X (a • barDiff 𝕜 A X 0
      (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 1) b)) =
      a • barAugmentation 𝕜 A X (barDiff 𝕜 A X 0
        (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 1) b)) from
    FreeLeftModule.lift_smul _ a _]
  rw [show barDiff 𝕜 A X 0 (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 1) b) =
      (barDiff 𝕜 A X 0) (barHomotopy 𝕜 A X 0 ((BarFactor.succEquiv 𝕜 A X 0).symm b)) by
    simp [barHomotopy]]
  have hhz := DFunLike.congr_fun (barHomotopy_zero 𝕜 A X)
    ((BarFactor.succEquiv 𝕜 A X 0).symm b)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhz
  have hsub : (barDiff 𝕜 A X 0) (barHomotopy 𝕜 A X 0 ((BarFactor.succEquiv 𝕜 A X 0).symm b)) =
      (BarFactor.succEquiv 𝕜 A X 0).symm b -
        barSection0 𝕜 A X (barAugmentation 𝕜 A X ((BarFactor.succEquiv 𝕜 A X 0).symm b)) :=
    eq_sub_of_add_eq hhz
  rw [hsub, map_sub]
  have hsec := DFunLike.congr_fun (barAugmentation_comp_barSection0 𝕜 A X)
    (barAugmentation 𝕜 A X ((BarFactor.succEquiv 𝕜 A X 0).symm b))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hsec
  rw [hsec, sub_self, smul_zero]

private theorem barDiff_comp_barDiff (n : ℕ) :
    (barDiff 𝕜 A X n).comp (barDiff 𝕜 A X (n + 1)) = 0 := by
  induction n with
  | zero =>
    refine FreeLeftModule.continuousLinearMap_ext fun a b ↦ ?_
    have ha : FreeLeftModule.tmul 𝕜 A (BarFactor 𝕜 A X 2) a b =
        a • FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 2) b := by simp
    rw [ContinuousLinearMap.comp_apply, ha, barDiff_smul, barDiff_smul, zero_apply]
    have hstep : barDiff 𝕜 A X 1 (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X 2) b) =
        barDiff 𝕜 A X 1 (barHomotopy 𝕜 A X 1 ((BarFactor.succEquiv 𝕜 A X 1).symm b)) := by
      simp [barHomotopy]
    rw [hstep]
    have hhs := DFunLike.congr_fun (barHomotopy_succ 𝕜 A X 0)
      ((BarFactor.succEquiv 𝕜 A X 1).symm b)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhs
    rw [eq_sub_of_add_eq hhs, map_sub]
    have hhz := DFunLike.congr_fun (barHomotopy_zero 𝕜 A X)
      (barDiff 𝕜 A X 0 ((BarFactor.succEquiv 𝕜 A X 1).symm b))
    have he0 := DFunLike.congr_fun (barAugmentation_comp_barDiff0 𝕜 A X)
      ((BarFactor.succEquiv 𝕜 A X 1).symm b)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      zero_apply] at hhz he0
    rw [he0, map_zero, add_zero] at hhz
    rw [hhz, sub_self, smul_zero]
  | succ m ih =>
    refine FreeLeftModule.continuousLinearMap_ext fun a b ↦ ?_
    have ha : FreeLeftModule.tmul 𝕜 A (BarFactor 𝕜 A X (m + 3)) a b =
        a • FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X (m + 3)) b := by simp
    rw [ContinuousLinearMap.comp_apply, ha, barDiff_smul, barDiff_smul, zero_apply]
    have hstep : barDiff 𝕜 A X (m + 2)
        (FreeLeftModule.unitCLM 𝕜 A (BarFactor 𝕜 A X (m + 3)) b) =
        barDiff 𝕜 A X (m + 2)
          (barHomotopy 𝕜 A X (m + 2) ((BarFactor.succEquiv 𝕜 A X (m + 2)).symm b)) := by
      simp [barHomotopy]
    rw [hstep]
    have hhs := DFunLike.congr_fun (barHomotopy_succ 𝕜 A X (m + 1))
      ((BarFactor.succEquiv 𝕜 A X (m + 2)).symm b)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hhs
    rw [eq_sub_of_add_eq hhs, map_sub]
    have hhs' := DFunLike.congr_fun (barHomotopy_succ 𝕜 A X m)
      (barDiff 𝕜 A X (m + 1) ((BarFactor.succEquiv 𝕜 A X (m + 2)).symm b))
    have hdd := DFunLike.congr_fun ih ((BarFactor.succEquiv 𝕜 A X (m + 2)).symm b)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      zero_apply] at hhs' hdd
    rw [hdd, map_zero, add_zero] at hhs'
    rw [hhs', sub_self, smul_zero]

/-- Canonical admissible free resolution (bar resolution) of a left topological `A`-module `X`. -/
noncomputable def barResolution :
    AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X (BarFactor 𝕜 A X) where
  d := barDiff 𝕜 A X
  d_smul := barDiff_smul 𝕜 A X
  d_comp_d := barDiff_comp_barDiff 𝕜 A X
  ε := barAugmentation 𝕜 A X
  ε_smul := fun a u ↦ FreeLeftModule.lift_smul _ a u
  ε_comp_d0 := barAugmentation_comp_barDiff0 𝕜 A X
  s0 := barSection0 𝕜 A X
  s := barHomotopy 𝕜 A X
  ε_comp_s0 := barAugmentation_comp_barSection0 𝕜 A X
  homotopy_zero := barHomotopy_zero 𝕜 A X
  homotopy_succ := barHomotopy_succ 𝕜 A X

end

end

section

/-- Topological `Tor` homology `Tor_k^A(M, X)` defined using the canonical bar resolution
`barResolution 𝕜 A X`. -/
abbrev tor (𝕜 : Type u₁) (A : Type u₂)
    [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [UniformSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
    (M : Type u₄) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    (X : Type u₃) [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X]
    [T2Space X] [CompleteSpace X] [PolynormableSpace 𝕜 X]
    [Module A X] [IsScalarTower 𝕜 A X] [ContinuousSMul A X]
    (k : ℕ) : Type _ :=
  (tensorComplex M (barResolution 𝕜 A X).toAModuleChainComplex).H k

/-- Independence of admissible free resolution for topological `Tor`: for any admissible free
resolution `R` of `X`, `Tor_k^A(M, X)` is topologically `𝕜`-linearly isomorphic to the `k`-th
homology of `M ⊗̂_A R`. -/
noncomputable def torEquivOfAdmissibleFree
    {𝕜 : Type u₁} {A : Type u₂} {X : Type u₃} {E : ℕ → Type*}
    [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [UniformSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
    (M : Type u₄) [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [T2Space X]
    [CompleteSpace X] [PolynormableSpace 𝕜 X]
    [Module A X] [IsScalarTower 𝕜 A X] [ContinuousSMul A X]
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, UniformSpace (E n)]
    [∀ n, PolynormableSpace 𝕜 (E n)] [∀ n, ContinuousSub (E n)]
    (R : AdmissibleFreeResolution (𝕜 := 𝕜) (A := A) X E) (k : ℕ) :
    tor 𝕜 A M X k ≃L[𝕜] (tensorComplex M R.toAModuleChainComplex).H k :=
  (tensorHomotopyEquiv M ((barResolution 𝕜 A X).comparisonHomotopyEquiv R)).equivH k

end

end

section

/-- Nontrivial complex witness for the bar resolution of `A = Fin 2 → ℂ`: degree-0 term is
nontrivial and `ε ∘ d 0 = 0`, `ε ∘ s₀ = id`. -/
theorem barResolution_complex_witness :
    let A := Fin 2 → ℂ
    let R := barResolution ℂ A A
    Nontrivial (FreeLeftModule ℂ A (BarFactor ℂ A A 0)) ∧
      R.ε.comp (R.d 0) = 0 ∧ R.ε.comp R.s0 = ContinuousLinearMap.id ℂ A := by
  intro A R
  have hne : Nontrivial (FreeLeftModule ℂ A (BarFactor ℂ A A 0)) := by
    refine ⟨⟨R.s0 (fun _ ↦ 1), 0, fun h0 ↦ ?_⟩⟩
    have h1 := DFunLike.congr_fun R.ε_comp_s0 (fun _ ↦ 1 : A)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h0, map_zero] at h1
    exact one_ne_zero (congrFun h1.symm 0)
  exact ⟨hne, R.ε_comp_d0, R.ε_comp_s0⟩

/-- Triviality and nontriviality witness for `tor` over `A = Fin 2 → ℂ` with right character
module `M = CharacterModule (eval 0)` and free rank-1 left module `X = A`:
`Tor_{k+1}^A(M, A) = {0}` while `Tor_0^A(M, A)` is nontrivial. -/
theorem tor_complex_succ_subsingleton_witness (k : ℕ) :
    let A := Fin 2 → ℂ
    let γ : A →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ : Fin 2 ↦ ℂ) 0
    let M := ArensMichael.CharacterModule γ
    Subsingleton (tor ℂ A M A (k + 1)) ∧ Nontrivial (tor ℂ A M A 0) := by
  intro A γ M
  let _ : ContinuousSMul Aᵐᵒᵖ M :=
    ArensMichael.CharacterModule.continuousSMul_op (continuous_apply 0)
  let E : ℕ → Type := fun n ↦ match n with | 0 => ℂ | _ + 1 => Fin 0 → ℂ
  let _ : ∀ n, AddCommGroup (E n) := fun n ↦ match n with
    | 0 => inferInstance | _ + 1 => inferInstance
  let _ : ∀ n, Module ℂ (E n) := fun n ↦ match n with
    | 0 => inferInstance | _ + 1 => inferInstance
  let _ : ∀ n, UniformSpace (E n) := fun n ↦ match n with
    | 0 => inferInstance | _ + 1 => inferInstance
  let _ : ∀ n, IsUniformAddGroup (E n) := fun n ↦ match n with
    | 0 => inferInstance | _ + 1 => inferInstance
  let _ : ∀ n, T2Space (E n) := fun n ↦ match n with | 0 => inferInstance | _ + 1 => inferInstance
  let _ : ∀ n, CompleteSpace (E n) := fun n ↦ match n with
    | 0 => inferInstance | _ + 1 => inferInstance
  let _ : ∀ n, ContinuousSMul ℂ (E n) := fun n ↦ match n with
    | 0 => inferInstance | _ + 1 => inferInstance
  let _ : ∀ n, PolynormableSpace ℂ (E n) := fun n ↦ match n with
    | 0 => inferInstance | _ + 1 => inferInstance
  have h1 : ∀ n (x : FreeLeftModule ℂ A (E (n + 1))), x = 0 := fun n x ↦ by
    have hsubT : Subsingleton (CompletedProjectiveTensor ℂ A (E (n + 1))) := by
      have hid : ContinuousLinearMap.id ℂ (CompletedProjectiveTensor ℂ A (E (n + 1))) = 0 :=
        CompletedProjectiveTensor.continuousLinearMap_ext fun a v ↦ by
          have hv : v = 0 := Subsingleton.elim v 0
          simp [hv]
      refine ⟨fun u w ↦ ?_⟩
      have hu : u = 0 := by simpa using DFunLike.congr_fun hid u
      have hw : w = 0 := by simpa using DFunLike.congr_fun hid w
      exact hu.trans hw.symm
    have hsub : Subsingleton (FreeLeftModule ℂ A (E (n + 1))) :=
      (FreeLeftModule.equivTensor ℂ A (E (n + 1))).toEquiv.subsingleton
    exact Subsingleton.elim x 0
  let ι : ℂ →L[ℂ] A :=
    { toLinearMap := (Algebra.linearMap ℂ A)
      cont := continuous_pi fun _ ↦ continuous_id }
  let s0Map : A →L[ℂ] FreeLeftModule ℂ A ℂ :=
    { toLinearMap :=
        { toFun := fun a ↦ FreeLeftModule.tmul ℂ A ℂ a 1
          map_add' := fun a₁ a₂ ↦ DFunLike.congr_fun ((FreeLeftModule.tmul ℂ A ℂ).map_add a₁ a₂) 1
          map_smul' := fun c a ↦ by
            simp only [RingHom.id_apply]
            change FreeLeftModule.tmul ℂ A ℂ (c • a) 1 = c • FreeLeftModule.tmul ℂ A ℂ a 1
            rw [(FreeLeftModule.tmul ℂ A ℂ).map_smul, LinearMap.smul_apply] }
      cont := FreeLeftModule.continuous_tmul.comp (continuous_id.prodMk continuous_const) }
  let R : AdmissibleFreeResolution (𝕜 := ℂ) (A := A) A E :=
    { d := fun _ ↦ 0
      d_smul := fun _ _ _ ↦ by simp
      d_comp_d := fun _ ↦ rfl
      ε := FreeLeftModule.lift ι
      ε_smul := fun a u ↦ FreeLeftModule.lift_smul _ a u
      ε_comp_d0 := by ext u; simp
      s0 := s0Map
      s := fun _ ↦ 0
      ε_comp_s0 := by
        ext a i
        change (FreeLeftModule.lift ι (FreeLeftModule.tmul ℂ A ℂ a 1)) i = a i
        rw [FreeLeftModule.lift_tmul]
        simp [ι]
      homotopy_zero := by
        refine FreeLeftModule.continuousLinearMap_ext fun a c ↦ ?_
        simp only [add_apply, zero_apply, zero_add, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, FreeLeftModule.lift_tmul]
        change s0Map (a • ι c) = FreeLeftModule.tmul ℂ A ℂ a c
        simp only [s0Map, ι, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          Algebra.linearMap_apply]
        rw [smul_eq_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          (FreeLeftModule.tmul ℂ A ℂ).map_smul, LinearMap.smul_apply,
          ← (FreeLeftModule.tmul ℂ A ℂ a).map_smul, smul_eq_mul, mul_one]
      homotopy_succ := fun n ↦ by ext x; simp [h1 n x] }
  let eqv := torEquivOfAdmissibleFree (𝕜 := ℂ) (A := A) M R
  refine ⟨(eqv (k + 1)).toEquiv.subsingleton_congr.mpr ?_, ?_⟩
  · refine ⟨fun a b ↦ ?_⟩
    obtain ⟨⟨a', _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨⟨b', _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hsub : Subsingleton (BalancedCompletedTensor ℂ A M (FreeLeftModule ℂ A (E (k + 1)))) := by
      let f := (BalancedCompletedTensor.freeLeftEquiv ℂ A M (E (k + 1))).trans
        (CompletedProjectiveTensor.congr (ArensMichael.CharacterModule.equiv γ)
          (ContinuousLinearEquiv.refl ℂ (E (k + 1))))
      have : Subsingleton (CompletedProjectiveTensor ℂ ℂ (E (k + 1))) :=
        (CompletedProjectiveTensor.baseLeftEquiv ℂ (E (k + 1))).toEquiv.subsingleton
      exact f.toEquiv.subsingleton
    congr 1; exact Subtype.ext (Subsingleton.elim a' b')
  · have hnontriv : Nontrivial ((tensorComplex M R.toAModuleChainComplex).H 0) := by
      let f0 : BalancedCompletedTensor ℂ A M (FreeLeftModule ℂ A ℂ) ≃L[ℂ] ℂ :=
        (BalancedCompletedTensor.freeLeftEquiv ℂ A M ℂ).trans
          ((CompletedProjectiveTensor.baseRightEquiv ℂ M).trans
            (ArensMichael.CharacterModule.equiv γ))
      have h0 : (tensorComplex M R.toAModuleChainComplex).d 0 = 0 := by
        apply BalancedCompletedTensor.continuousLinearMap_ext; intro m x
        rw [tensorComplex_d_tmul]; change BalancedCompletedTensor.tmul ℂ A M _ m 0 = 0
        simp
      refine ⟨⟨Submodule.Quotient.mk (f0.symm 1), 0, fun h ↦ ?_⟩⟩
      change (Submodule.Quotient.mk (f0.symm 1) :
          (tensorComplex M R.toAModuleChainComplex).H0) = Submodule.Quotient.mk 0 at h
      rw [Submodule.Quotient.eq, h0] at h
      simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, Submodule.mem_bot,
        sub_zero] at h
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg f0 h)
    exact (eqv 0).toEquiv.nontrivial

end

end LocallyConvex
