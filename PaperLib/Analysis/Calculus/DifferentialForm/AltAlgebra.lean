module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Trace

/-!
# Graded Exterior Algebra of Continuous Alternating Forms

This module constructs the $\mathbb{N}$-graded associative real algebra `AltAlgebra E` of
continuous real-valued alternating forms on a real seminormed space `E`, with multiplication
given by the wedge product `ContinuousAlternatingMap.wedge`, together with its commutative
even-degree subalgebra `EvenAltAlgebra E` and the truncated exterior derivative on algebra-valued
and matrix-valued differential forms.

## Main declarations

* `ContinuousAlternatingMap.domDomCongr`: reindexing the argument tuple of a continuous
  alternating map along an equivalence of index types.
* `ContinuousAlternatingMap.heq_of_apply_cast`: heterogeneous equality of continuous alternating
  forms on `Fin a` and `Fin b` with `a = b` from pointwise agreement up to `Fin.cast`.
* `AltAlgebra`: the graded associative `ℝ`-algebra `⨁ k : ℕ, E [⋀^Fin k]→L[ℝ] ℝ` with
  multiplication induced by `ContinuousAlternatingMap.wedge`, equipped with `Ring`, `Algebra ℝ`,
  and `Nontrivial` instances, homogeneous inclusions `AltAlgebra.of`, degree projections
  `AltAlgebra.proj`, graded commutativity `AltAlgebra.of_mul_comm`, and extensionality
  `AltAlgebra.ext_iff`.
* `EvenAltAlgebra`: the commutative `ℝ`-algebra `⨁ k : ℕ, E [⋀^Fin (2 * k)]→L[ℝ] ℝ` of
  even-degree alternating forms, equipped with `CommRing`, `Algebra ℝ`, and `Nontrivial`
  instances, `EvenAltAlgebra.of`, `EvenAltAlgebra.proj`, wedge-power compatibility
  `EvenAltAlgebra.of_one_pow`, and the injective algebra embedding `EvenAltAlgebra.toAltAlgebra`.
* `extDerivWithin_wedge`: the graded Leibniz rule for the real wedge product of differential forms.
* `altExtDerivWithin`: the degree-truncated exterior derivative on `AltAlgebra E`-valued forms,
  with linearity, constant annihilation, homogeneous evaluation `altExtDerivWithin_of`, graded
  Leibniz rule `altExtDerivWithin_mul`, and even-degree Leibniz rule `altExtDerivWithin_even`.
* `matExtDerivWithin`: the entrywise exterior derivative on matrices over `AltAlgebra E`, with
  trace compatibility `matExtDerivWithin_trace`, graded matrix Leibniz rule
  `matExtDerivWithin_mul_of_degree`, and even-degree matrix Leibniz rule
  `matExtDerivWithin_even_mul`.
* `AltAlgebra.exists_anticomm_ne_zero_prod`, `EvenAltAlgebra.exists_of_one_ne_zero_prod`, and
  `altExtDerivWithin_nontrivial_witness`: non-vacuity and graded non-commutativity witnesses on
  `ℝ × ℝ`.

## References

* Piotr Hajłasz, Armin Schikorra, *On the Gromov non-embedding theorem*, arXiv:2303.12960 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

/-! ### Reindexing of continuous alternating maps -/

namespace ContinuousAlternatingMap

section DomDomCongr

variable {R M N ι ι' ι'' : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- Reindex the argument tuple of a continuous alternating map along `e : ι ≃ ι'`. -/
def domDomCongr (e : ι ≃ ι') (f : M [⋀^ι]→L[R] N) : M [⋀^ι']→L[R] N where
  toContinuousMultilinearMap := f.toContinuousMultilinearMap.domDomCongr e
  map_eq_zero_of_eq' v i j hv hne :=
    f.map_eq_zero_of_eq (v ∘ e) (i := e.symm i) (j := e.symm j)
      (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hv)
      (e.symm.injective.ne hne)

/-- Evaluation of `domDomCongr` precomposes the input tuple with `e`. -/
@[simp, grind =]
theorem domDomCongr_apply (e : ι ≃ ι') (f : M [⋀^ι]→L[R] N) (v : ι' → M) :
    f.domDomCongr e v = f (v ∘ e) := rfl

/-- Evaluation of `domDomCongr (finCongr h)` precomposes the input tuple with `Fin.cast h`. -/
theorem domDomCongr_finCongr_apply {a b : ℕ} (h : a = b) (f : M [⋀^Fin a]→L[R] N)
    (v : Fin b → M) : f.domDomCongr (finCongr h) v = f (v ∘ Fin.cast h) := rfl

/-- Two continuous alternating maps on `Fin a` and `Fin b` with `a = b` are heterogeneously equal
if they agree pointwise up to `Fin.cast`. -/
theorem heq_of_apply_cast {a b : ℕ} (h : a = b)
    {φ : M [⋀^Fin a]→L[R] N} {ψ : M [⋀^Fin b]→L[R] N}
    (hv : ∀ v : Fin a → M, φ v = ψ (v ∘ Fin.cast h.symm)) : HEq φ ψ := by
  subst h
  exact heq_of_eq (ext hv)

@[simp]
theorem domDomCongr_refl (f : M [⋀^ι]→L[R] N) : f.domDomCongr (Equiv.refl ι) = f := rfl

theorem domDomCongr_trans (e₁ : ι ≃ ι') (e₂ : ι' ≃ ι'') (f : M [⋀^ι]→L[R] N) :
    f.domDomCongr (e₁.trans e₂) = (f.domDomCongr e₁).domDomCongr e₂ := rfl

@[simp]
theorem domDomCongr_zero (e : ι ≃ ι') : (0 : M [⋀^ι]→L[R] N).domDomCongr e = 0 := rfl

@[simp]
theorem domDomCongr_add [ContinuousAdd N] (e : ι ≃ ι') (f g : M [⋀^ι]→L[R] N) :
    (f + g).domDomCongr e = f.domDomCongr e + g.domDomCongr e := rfl

@[simp]
theorem domDomCongr_smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [ContinuousConstSMul S N]
    (e : ι ≃ ι') (c : S) (f : M [⋀^ι]→L[R] N) :
    (c • f).domDomCongr e = c • f.domDomCongr e := rfl

end DomDomCongr

end ContinuousAlternatingMap

/-! ### Graded exterior form algebra `AltAlgebra` -/

/-- The $\mathbb{N}$-graded associative exterior algebra of continuous real-valued alternating
forms on `E`, with degree-`k` component `E [⋀^Fin k]→L[ℝ] ℝ` and multiplication given by the
wedge product. -/
def AltAlgebra (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  DirectSum ℕ (fun k : ℕ ↦ E [⋀^Fin k]→L[ℝ] ℝ)

section AltAlgebraSection

open ContinuousAlternatingMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local graded unit for `k ↦ E [⋀^Fin k]→L[ℝ] ℝ`. -/
local instance instAltGOne : GradedMonoid.GOne (fun k : ℕ ↦ E [⋀^Fin k]→L[ℝ] ℝ) where
  one := constOfIsEmpty ℝ E (Fin 0) 1

/-- Local graded wedge multiplication for `k ↦ E [⋀^Fin k]→L[ℝ] ℝ`. -/
local instance instAltGMul : GradedMonoid.GMul (fun k : ℕ ↦ E [⋀^Fin k]→L[ℝ] ℝ) where
  mul φ ψ := φ.wedge ψ

/-- Local graded ring structure on `k ↦ E [⋀^Fin k]→L[ℝ] ℝ` via the wedge product. -/
local instance instAltGRing : DirectSum.GRing (fun k : ℕ ↦ E [⋀^Fin k]→L[ℝ] ℝ) where
  mul_zero φ := by
    change φ.wedge 0 = 0
    rw [wedge_def]
    exact pairedWedge_zero_right _ _ φ
  zero_mul ψ := by
    change (0 : E [⋀^Fin _]→L[ℝ] ℝ).wedge ψ = 0
    rw [wedge_def]
    exact pairedWedge_zero_left _ _ ψ
  mul_add := wedge_add_right
  add_mul := wedge_add_left
  one_mul a := Sigma.ext (Nat.zero_add a.1) <|
    heq_of_apply_cast (Nat.zero_add a.1) fun v ↦ by
      change (constOfIsEmpty ℝ E (Fin 0) 1).wedge a.2 v = _
      simp [wedge_def]
  mul_one a := Sigma.ext (Nat.add_zero a.1) <|
    heq_of_apply_cast (Nat.add_zero a.1) fun v ↦ by
      change a.2.wedge (constOfIsEmpty ℝ E (Fin 0) 1) v = _
      simp [wedge_def]
  mul_assoc a b c := Sigma.ext (Nat.add_assoc a.1 b.1 c.1) <|
    heq_of_apply_cast (Nat.add_assoc a.1 b.1 c.1) fun v ↦ wedge_assoc a.2 b.2 c.2 v
  natCast n := constOfIsEmpty ℝ E (Fin 0) (n : ℝ)
  natCast_zero := by ext v; simp
  natCast_succ n := by ext v; simp [GradedMonoid.GOne.one]
  intCast z := constOfIsEmpty ℝ E (Fin 0) (z : ℝ)
  intCast_ofNat n := by ext v; simp
  intCast_negSucc_ofNat n := by ext v; simp [Int.negSucc_eq]

/-- Local graded `ℝ`-algebra structure on `k ↦ E [⋀^Fin k]→L[ℝ] ℝ`. -/
local instance instAltGAlgebra :
    DirectSum.GAlgebra ℝ (fun k : ℕ ↦ E [⋀^Fin k]→L[ℝ] ℝ) where
  toFun :=
    { toFun := fun c ↦ constOfIsEmpty ℝ E (Fin 0) c
      map_zero' := by ext v; simp
      map_add' := fun a b ↦ by ext v; simp }
  map_one := rfl
  map_mul r s := Sigma.ext (Nat.zero_add 0).symm <|
    heq_of_apply_cast (Nat.zero_add 0).symm fun v ↦ by
      change constOfIsEmpty ℝ E (Fin 0) (r * s) v =
        (constOfIsEmpty ℝ E (Fin 0) r).wedge (constOfIsEmpty ℝ E (Fin 0) s) _
      simp [wedge_def]
  commutes r x := Sigma.ext ((Nat.zero_add x.1).trans (Nat.add_zero x.1).symm) <|
    heq_of_apply_cast ((Nat.zero_add x.1).trans (Nat.add_zero x.1).symm) fun v ↦ by
      change (constOfIsEmpty ℝ E (Fin 0) r).wedge x.2 v =
        x.2.wedge (constOfIsEmpty ℝ E (Fin 0) r) _
      simp [wedge_def, mul_comm]
  smul_def r x := Sigma.ext (Nat.zero_add x.1).symm <|
    heq_of_apply_cast (Nat.zero_add x.1).symm fun v ↦ by
      change (r • x.2) v = (constOfIsEmpty ℝ E (Fin 0) r).wedge x.2 _
      simp [wedge_def, Function.comp_def]

namespace AltAlgebra

/-- The ring structure on `AltAlgebra E` with multiplication induced by the wedge product. -/
instance instRing : Ring (AltAlgebra E) :=
  DirectSum.ring (fun k : ℕ ↦ E [⋀^Fin k]→L[ℝ] ℝ)

/-- The `ℝ`-algebra structure on `AltAlgebra E` embedding scalars as constant `0`-forms. -/
instance instAlgebra : Algebra ℝ (AltAlgebra E) :=
  DirectSum.instAlgebra ℝ (fun k : ℕ ↦ E [⋀^Fin k]→L[ℝ] ℝ)

/-- Inclusion of homogeneous continuous `k`-forms into `AltAlgebra E`. -/
def of (k : ℕ) : (E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] AltAlgebra E :=
  DirectSum.lof ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin n]→L[ℝ] ℝ) k

/-- Projection of an element of `AltAlgebra E` onto its homogeneous degree-`k` component. -/
def proj (k : ℕ) : AltAlgebra E →ₗ[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
  DirectSum.component ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin n]→L[ℝ] ℝ) k

/-- Projecting a homogeneous `k`-form onto degree `k` recovers the form. -/
@[simp, grind =]
theorem proj_of (k : ℕ) (φ : E [⋀^Fin k]→L[ℝ] ℝ) : proj k (of k φ) = φ :=
  DirectSum.component.lof_self (M := fun n : ℕ ↦ E [⋀^Fin n]→L[ℝ] ℝ) ℝ k φ

/-- Projecting a homogeneous `l`-form onto a distinct degree `k ≠ l` yields zero. -/
@[simp, grind =]
theorem proj_of_ne {k l : ℕ} (h : k ≠ l) (φ : E [⋀^Fin l]→L[ℝ] ℝ) :
    proj k (of l φ) = 0 := by
  change DirectSum.component ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin n]→L[ℝ] ℝ) k
    (DirectSum.lof ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin n]→L[ℝ] ℝ) l φ) = 0
  rw [DirectSum.component.of]
  simp [h.symm]

/-- Two elements of `AltAlgebra E` are equal iff all their homogeneous projections agree. -/
theorem ext_iff {x y : AltAlgebra E} : x = y ↔ ∀ k, proj k x = proj k y :=
  DirectSum.ext_component_iff (M := fun n : ℕ ↦ E [⋀^Fin n]→L[ℝ] ℝ) ℝ

/-- Extensionality for `AltAlgebra E` by homogeneous degree projections. -/
@[ext]
theorem ext {x y : AltAlgebra E} (h : ∀ k, proj k x = proj k y) : x = y :=
  ext_iff.mpr h

/-- The homogeneous inclusion `AltAlgebra.of k` is injective. -/
theorem of_injective (k : ℕ) : Function.Injective (of (E := E) k) := by
  intro φ ψ h
  simpa using congrArg (proj k) h

/-- Characterization of elements supported purely in degree `k`. -/
theorem eq_of_proj_iff (x : AltAlgebra E) (k : ℕ) :
    x = of k (proj k x) ↔ ∀ m ≠ k, proj m x = 0 := by
  refine ⟨fun hx m hm ↦ by rw [hx, proj_of_ne hm], fun h ↦ ?_⟩
  ext m
  by_cases hm : m = k
  · subst hm; simp
  · rw [h m hm, proj_of_ne hm]

/-- Reindexing a homogeneous form along a degree equality `a = b` leaves its image in
`AltAlgebra E` unchanged. -/
theorem of_domDomCongr {a b : ℕ} (h : a = b) (φ : E [⋀^Fin a]→L[ℝ] ℝ) :
    of b (φ.domDomCongr (finCongr h)) = of a φ := by
  subst h
  rfl

/-- Multiplication of homogeneous elements in `AltAlgebra E` is the wedge product. -/
@[simp]
theorem of_mul_of {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    of k φ * of l ψ = of (k + l) (φ.wedge ψ) :=
  DirectSum.of_mul_of (A := fun n : ℕ ↦ E [⋀^Fin n]→L[ℝ] ℝ) φ ψ

/-- The multiplicative identity of `AltAlgebra E` is the constant `0`-form `1`. -/
theorem one_eq_of_zero :
    (1 : AltAlgebra E) = of 0 (constOfIsEmpty ℝ E (Fin 0) 1) := rfl

/-- Embedding a real scalar via `algebraMap` equals the homogeneous `0`-form with that constant
value. -/
theorem of_zero_eq_algebraMap (c : ℝ) :
    of 0 (constOfIsEmpty ℝ E (Fin 0) c) = algebraMap ℝ (AltAlgebra E) c := rfl

@[simp]
theorem proj_zero_algebraMap (c : ℝ) :
    proj 0 (algebraMap ℝ (AltAlgebra E) c) = constOfIsEmpty ℝ E (Fin 0) c := by
  rw [← of_zero_eq_algebraMap, proj_of]

@[simp]
theorem proj_algebraMap_ne {k : ℕ} (hk : k ≠ 0) (c : ℝ) :
    proj k (algebraMap ℝ (AltAlgebra E) c) = 0 := by
  rw [← of_zero_eq_algebraMap, proj_of_ne hk]

/-- `AltAlgebra E` is nontrivial for every seminormed space `E`, since `1 ≠ 0` in degree `0`. -/
instance instNontrivial : Nontrivial (AltAlgebra E) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h0 : (proj 0 (1 : AltAlgebra E)) 0 = (proj 0 (0 : AltAlgebra E)) 0 := by rw [h]
  simp [one_eq_of_zero] at h0

/-- Graded commutativity of `AltAlgebra E` on homogeneous forms:
`of k φ * of l ψ = (-1) ^ (k * l) • (of l ψ * of k φ)`. -/
theorem of_mul_comm {k l : ℕ}
    (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    of k φ * of l ψ = (-1 : ℝ) ^ (k * l) • (of l ψ * of k φ) := by
  rw [of_mul_of, of_mul_of, ← map_smul, ← of_domDomCongr (Nat.add_comm l k)]
  congr 1
  ext v
  rw [domDomCongr_finCongr_apply]
  exact wedge_comm φ ψ v

end AltAlgebra

end AltAlgebraSection

/-! ### Commutative even-degree subalgebra `EvenAltAlgebra` -/

/-- The commutative $\mathbb{N}$-graded `ℝ`-algebra of even-degree continuous real-valued
alternating forms on `E`, with index-`k` summand `E [⋀^Fin (2 * k)]→L[ℝ] ℝ`. -/
def EvenAltAlgebra (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  DirectSum ℕ (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ)

section EvenAltAlgebraSection

open ContinuousAlternatingMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local graded unit for `k ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ`. -/
local instance instEvenAltGOne :
    GradedMonoid.GOne (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ) where
  one := constOfIsEmpty ℝ E (Fin 0) 1

/-- Local graded wedge multiplication for `k ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ`. -/
local instance instEvenAltGMul :
    GradedMonoid.GMul (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ) where
  mul {k l} φ ψ := (φ.wedge ψ).domDomCongr (finCongr (Nat.mul_add 2 k l).symm)

/-- Local commutative graded ring structure on `k ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ`. -/
local instance instEvenAltGCommRing :
    DirectSum.GCommRing (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ) where
  mul_zero {k l} φ := by
    change (φ.wedge 0).domDomCongr _ = 0
    rw [wedge_def, pairedWedge_zero_right, domDomCongr_zero]
  zero_mul {k l} ψ := by
    change ((0 : E [⋀^Fin (2 * k)]→L[ℝ] ℝ).wedge ψ).domDomCongr _ = 0
    rw [wedge_def, pairedWedge_zero_left, domDomCongr_zero]
  mul_add {k l} φ ψ₁ ψ₂ := by
    change (φ.wedge (ψ₁ + ψ₂)).domDomCongr _ =
      (φ.wedge ψ₁).domDomCongr _ + (φ.wedge ψ₂).domDomCongr _
    rw [wedge_add_right, domDomCongr_add]
  add_mul {k l} φ₁ φ₂ ψ := by
    change ((φ₁ + φ₂).wedge ψ).domDomCongr _ =
      (φ₁.wedge ψ).domDomCongr _ + (φ₂.wedge ψ).domDomCongr _
    rw [wedge_add_left, domDomCongr_add]
  one_mul a := Sigma.ext (Nat.zero_add a.1) <|
    heq_of_apply_cast (congrArg (2 * ·) (Nat.zero_add a.1)) fun v ↦ by
      change ((constOfIsEmpty ℝ E (Fin 0) 1).wedge a.2).domDomCongr
          (finCongr (Nat.mul_add 2 0 a.1).symm) v = _
      rw [domDomCongr_finCongr_apply, wedge_def, pairedWedge_apply_zero_left]
      simp [Function.comp_def]
  mul_one a := Sigma.ext (Nat.add_zero a.1) <|
    heq_of_apply_cast (congrArg (2 * ·) (Nat.add_zero a.1)) fun v ↦ by
      change (a.2.wedge (constOfIsEmpty ℝ E (Fin 0) 1)).domDomCongr
          (finCongr (Nat.mul_add 2 a.1 0).symm) v = _
      rw [domDomCongr_finCongr_apply, wedge_def, pairedWedge_apply_zero_right]
      simp
  mul_assoc a b c := Sigma.ext (Nat.add_assoc a.1 b.1 c.1) <|
    heq_of_apply_cast (congrArg (2 * ·) (Nat.add_assoc a.1 b.1 c.1)) fun v ↦ by
      change (((a.2.wedge b.2).domDomCongr
            (finCongr (Nat.mul_add 2 a.1 b.1).symm)).wedge c.2).domDomCongr
          (finCongr (Nat.mul_add 2 (a.1 + b.1) c.1).symm) v =
        (a.2.wedge ((b.2.wedge c.2).domDomCongr
            (finCongr (Nat.mul_add 2 b.1 c.1).symm))).domDomCongr
          (finCongr (Nat.mul_add 2 a.1 (b.1 + c.1)).symm) _
      have hL :
          ((a.2.wedge b.2).domDomCongr (finCongr (Nat.mul_add 2 a.1 b.1).symm)).wedge c.2
            (v ∘ Fin.cast (Nat.mul_add 2 (a.1 + b.1) c.1).symm) =
          (a.2.wedge b.2).wedge c.2
            (v ∘ Fin.cast
              (show 2 * a.1 + 2 * b.1 + 2 * c.1 = 2 * (a.1 + b.1 + c.1) by omega)) := by
        simp only [wedge_def]
        simpa only [Function.comp_def, Fin.cast_cast, one_smul] using
          pairedWedge_apply_of_left_eq_smul_cast
            (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (Nat.mul_add 2 a.1 b.1).symm (1 : ℝ)
            (fun w ↦ by rw [one_smul, domDomCongr_finCongr_apply])
            c.2 (v ∘ Fin.cast (Nat.mul_add 2 (a.1 + b.1) c.1).symm)
      have hR :
          a.2.wedge ((b.2.wedge c.2).domDomCongr (finCongr (Nat.mul_add 2 b.1 c.1).symm))
            (v ∘ Fin.cast
              (show 2 * a.1 + 2 * (b.1 + c.1) = 2 * (a.1 + b.1 + c.1) by omega)) =
          a.2.wedge (b.2.wedge c.2)
            (v ∘ Fin.cast
              (show 2 * a.1 + (2 * b.1 + 2 * c.1) = 2 * (a.1 + b.1 + c.1) by omega)) := by
        have hcomm1 := wedge_comm a.2
          ((b.2.wedge c.2).domDomCongr (finCongr (Nat.mul_add 2 b.1 c.1).symm))
          (v ∘ Fin.cast (show 2 * a.1 + 2 * (b.1 + c.1) = 2 * (a.1 + b.1 + c.1) by omega))
        have hcomm2 := wedge_comm a.2 (b.2.wedge c.2)
          (v ∘ Fin.cast (show 2 * a.1 + (2 * b.1 + 2 * c.1) = 2 * (a.1 + b.1 + c.1) by omega))
        have hs1 : (-1 : ℝ) ^ (2 * a.1 * (2 * (b.1 + c.1))) = 1 :=
          Even.neg_one_pow ⟨2 * a.1 * (b.1 + c.1), by ring⟩
        have hs2 : (-1 : ℝ) ^ (2 * a.1 * (2 * b.1 + 2 * c.1)) = 1 :=
          Even.neg_one_pow ⟨a.1 * (2 * b.1 + 2 * c.1), by ring⟩
        rw [hcomm1, hcomm2, hs1, hs2, one_smul, one_smul]
        simp only [wedge_def]
        rw [pairedWedge_apply_of_left_eq_smul_cast
            (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (Nat.mul_add 2 b.1 c.1).symm (1 : ℝ)
            (fun w ↦ by rw [one_smul, domDomCongr_finCongr_apply]) a.2 _]
        simp [Function.comp_def]
      rw [domDomCongr_finCongr_apply, domDomCongr_finCongr_apply, hL, wedge_assoc]
      simpa only [Function.comp_def, Fin.cast_cast] using hR.symm
  mul_comm a b := Sigma.ext (Nat.add_comm a.1 b.1) <|
    heq_of_apply_cast (congrArg (2 * ·) (Nat.add_comm a.1 b.1)) fun v ↦ by
      change (a.2.wedge b.2).domDomCongr (finCongr (Nat.mul_add 2 a.1 b.1).symm) v =
        (b.2.wedge a.2).domDomCongr (finCongr (Nat.mul_add 2 b.1 a.1).symm) _
      have hs : (-1 : ℝ) ^ ((2 * a.1) * (2 * b.1)) = 1 :=
        Even.neg_one_pow ⟨2 * a.1 * b.1, by ring⟩
      rw [domDomCongr_finCongr_apply, domDomCongr_finCongr_apply, wedge_comm, hs, one_smul]
      congr 1
  natCast n := constOfIsEmpty ℝ E (Fin 0) (n : ℝ)
  natCast_zero := by ext v; simp
  natCast_succ n := by ext v; simp [GradedMonoid.GOne.one]
  intCast z := constOfIsEmpty ℝ E (Fin 0) (z : ℝ)
  intCast_ofNat n := by ext v; simp
  intCast_negSucc_ofNat n := by ext v; simp [Int.negSucc_eq]

/-- Local graded `ℝ`-algebra structure on even-degree alternating forms. -/
local instance instEvenAltGAlgebra :
    DirectSum.GAlgebra ℝ (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ) where
  toFun :=
    { toFun := fun c ↦ constOfIsEmpty ℝ E (Fin 0) c
      map_zero' := by ext v; simp
      map_add' := fun a b ↦ by ext v; simp }
  map_one := rfl
  map_mul r s := Sigma.ext (Nat.zero_add 0).symm <|
    heq_of_apply_cast (congrArg (2 * ·) (Nat.zero_add 0).symm) fun v ↦ by
      change constOfIsEmpty ℝ E (Fin 0) (r * s) v =
        ((constOfIsEmpty ℝ E (Fin 0) r).wedge (constOfIsEmpty ℝ E (Fin 0) s)).domDomCongr
          (finCongr (Nat.mul_add 2 0 0).symm) _
      simp [wedge_def]
  commutes r x := Sigma.ext ((Nat.zero_add x.1).trans (Nat.add_zero x.1).symm) <|
    heq_of_apply_cast
      (congrArg (2 * ·) ((Nat.zero_add x.1).trans (Nat.add_zero x.1).symm)) fun v ↦ by
        change ((constOfIsEmpty ℝ E (Fin 0) r).wedge x.2).domDomCongr
            (finCongr (Nat.mul_add 2 0 x.1).symm) v =
          (x.2.wedge (constOfIsEmpty ℝ E (Fin 0) r)).domDomCongr
            (finCongr (Nat.mul_add 2 x.1 0).symm) _
        rw [domDomCongr_finCongr_apply, domDomCongr_finCongr_apply, wedge_def, wedge_def,
          pairedWedge_apply_zero_left, pairedWedge_apply_zero_right]
        simp [mul_comm, Function.comp_def]
  smul_def r x := Sigma.ext (Nat.zero_add x.1).symm <|
    heq_of_apply_cast (congrArg (2 * ·) (Nat.zero_add x.1).symm) fun v ↦ by
      change (r • x.2) v =
        ((constOfIsEmpty ℝ E (Fin 0) r).wedge x.2).domDomCongr
          (finCongr (Nat.mul_add 2 0 x.1).symm) _
      rw [domDomCongr_finCongr_apply, wedge_def, pairedWedge_apply_zero_left]
      simp [Function.comp_def]

namespace EvenAltAlgebra

/-- The commutative ring structure on `EvenAltAlgebra E`. -/
instance instCommRing : CommRing (EvenAltAlgebra E) :=
  DirectSum.commRing (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ)

/-- The `ℝ`-algebra structure on `EvenAltAlgebra E`. -/
instance instAlgebra : Algebra ℝ (EvenAltAlgebra E) :=
  DirectSum.instAlgebra ℝ (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ)

/-- Inclusion of homogeneous continuous `(2 * k)`-forms into `EvenAltAlgebra E`. -/
def of (k : ℕ) : (E [⋀^Fin (2 * k)]→L[ℝ] ℝ) →ₗ[ℝ] EvenAltAlgebra E :=
  DirectSum.lof ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin (2 * n)]→L[ℝ] ℝ) k

/-- Projection of an element of `EvenAltAlgebra E` onto its degree-`2 * k` component. -/
def proj (k : ℕ) : EvenAltAlgebra E →ₗ[ℝ] (E [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
  DirectSum.component ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin (2 * n)]→L[ℝ] ℝ) k

/-- Projecting a homogeneous `(2 * k)`-form onto index `k` recovers the form. -/
@[simp, grind =]
theorem proj_of (k : ℕ) (φ : E [⋀^Fin (2 * k)]→L[ℝ] ℝ) : proj k (of k φ) = φ :=
  DirectSum.component.lof_self (M := fun n : ℕ ↦ E [⋀^Fin (2 * n)]→L[ℝ] ℝ) ℝ k φ

/-- Projecting a homogeneous `(2 * l)`-form onto a distinct index `k ≠ l` yields zero. -/
@[simp, grind =]
theorem proj_of_ne {k l : ℕ} (h : k ≠ l) (φ : E [⋀^Fin (2 * l)]→L[ℝ] ℝ) :
    proj k (of l φ) = 0 := by
  change DirectSum.component ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin (2 * n)]→L[ℝ] ℝ) k
    (DirectSum.lof ℝ ℕ (fun n : ℕ ↦ E [⋀^Fin (2 * n)]→L[ℝ] ℝ) l φ) = 0
  rw [DirectSum.component.of]
  simp [h.symm]

/-- Two elements of `EvenAltAlgebra E` are equal iff all their even-degree projections agree. -/
theorem ext_iff {x y : EvenAltAlgebra E} : x = y ↔ ∀ k, proj k x = proj k y :=
  DirectSum.ext_component_iff (M := fun n : ℕ ↦ E [⋀^Fin (2 * n)]→L[ℝ] ℝ) ℝ

/-- Extensionality for `EvenAltAlgebra E` by even-degree projections. -/
@[ext]
theorem ext {x y : EvenAltAlgebra E} (h : ∀ k, proj k x = proj k y) : x = y :=
  ext_iff.mpr h

/-- The homogeneous inclusion `EvenAltAlgebra.of k` is injective. -/
theorem of_injective (k : ℕ) : Function.Injective (of (E := E) k) := by
  intro φ ψ h
  simpa using congrArg (proj k) h

/-- Multiplication of homogeneous even-degree forms in `EvenAltAlgebra E` is their reindexed
wedge product. -/
@[simp]
theorem of_mul_of {k l : ℕ}
    (φ : E [⋀^Fin (2 * k)]→L[ℝ] ℝ) (ψ : E [⋀^Fin (2 * l)]→L[ℝ] ℝ) :
    of k φ * of l ψ = of (k + l) ((φ.wedge ψ).domDomCongr (finCongr (by ring))) :=
  DirectSum.of_mul_of (A := fun n : ℕ ↦ E [⋀^Fin (2 * n)]→L[ℝ] ℝ) φ ψ

/-- The multiplicative identity of `EvenAltAlgebra E` is the constant `0`-form `1`. -/
theorem one_eq_of_zero :
    (1 : EvenAltAlgebra E) = of 0 (constOfIsEmpty ℝ E (Fin 0) 1) := rfl

/-- Embedding a real scalar via `algebraMap` equals the homogeneous `0`-form with that constant
value. -/
theorem of_zero_eq_algebraMap (c : ℝ) :
    of 0 (constOfIsEmpty ℝ E (Fin 0) c) = algebraMap ℝ (EvenAltAlgebra E) c := rfl

/-- `EvenAltAlgebra E` is nontrivial for every seminormed space `E`, since `1 ≠ 0` in degree
`0`. -/
instance instNontrivial : Nontrivial (EvenAltAlgebra E) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h0 : (proj 0 (1 : EvenAltAlgebra E)) 0 = (proj 0 (0 : EvenAltAlgebra E)) 0 := by rw [h]
  rw [one_eq_of_zero, proj_of 0, _root_.map_zero (proj 0)] at h0
  simp at h0

/-- The `m`-th power of a `2`-form in `EvenAltAlgebra E` equals its `m`-th wedge power
`ContinuousAlternatingMap.wedgePow ω m`. -/
theorem of_one_pow (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) :
    of 1 ω ^ m = of m (ω.wedgePow m) := by
  induction m with
  | zero =>
    rw [pow_zero, one_eq_of_zero]
    congr 1; ext v; simp [wedgePow_zero_apply]
  | succ m ih =>
    rw [pow_succ, ih, of_mul_of]
    congr 1; ext v; simp [wedgePow_succ, wedge_def]

/-- The canonical `ℝ`-algebra embedding of the even-degree subalgebra `EvenAltAlgebra E` into
`AltAlgebra E`. -/
def toAltAlgebra : EvenAltAlgebra E →ₐ[ℝ] AltAlgebra E :=
  DirectSum.toAlgebra ℝ (fun k : ℕ ↦ E [⋀^Fin (2 * k)]→L[ℝ] ℝ)
    (fun k ↦ AltAlgebra.of (2 * k))
    (by
      change AltAlgebra.of 0 (constOfIsEmpty ℝ E (Fin 0) 1) = 1
      exact AltAlgebra.one_eq_of_zero.symm)
    (fun {k l} φ ψ ↦ by
      change AltAlgebra.of (2 * (k + l))
          ((φ.wedge ψ).domDomCongr (finCongr (Nat.mul_add 2 k l).symm)) =
        AltAlgebra.of (2 * k) φ * AltAlgebra.of (2 * l) ψ
      rw [AltAlgebra.of_mul_of, AltAlgebra.of_domDomCongr])

/-- On homogeneous `(2 * k)`-forms, `toAltAlgebra` maps `EvenAltAlgebra.of k φ` to
`AltAlgebra.of (2 * k) φ`. -/
@[simp]
theorem toAltAlgebra_of (k : ℕ) (φ : E [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    toAltAlgebra (of k φ) = AltAlgebra.of (2 * k) φ :=
  DirectSum.toAddMonoid_of
    (fun n ↦ (AltAlgebra.of (E := E) (2 * n)).toAddMonoidHom) k φ

/-- Projecting `toAltAlgebra x` onto even degree `2 * k` recovers `EvenAltAlgebra.proj k x`. -/
@[simp]
theorem proj_toAltAlgebra_two_mul (k : ℕ) (x : EvenAltAlgebra E) :
    AltAlgebra.proj (2 * k) (toAltAlgebra x) = proj k x := by
  let f : EvenAltAlgebra E →ₗ[ℝ] E [⋀^Fin (2 * k)]→L[ℝ] ℝ :=
    (AltAlgebra.proj (2 * k)).comp toAltAlgebra.toLinearMap
  change f x = proj k x
  suffices f = proj k by rw [this]
  apply DirectSum.linearMap_ext
  intro l
  ext φ v
  change (AltAlgebra.proj (2 * k) (toAltAlgebra (of l φ))) v = (proj k (of l φ)) v
  rw [toAltAlgebra_of]
  by_cases h : k = l
  · subst h; simp
  · rw [AltAlgebra.proj_of_ne (by omega), proj_of_ne h]

/-- Projecting `toAltAlgebra x` onto any odd degree `2 * k + 1` yields zero. -/
@[simp]
theorem proj_toAltAlgebra_odd (k : ℕ) (x : EvenAltAlgebra E) :
    AltAlgebra.proj (2 * k + 1) (toAltAlgebra x) = 0 := by
  let f : EvenAltAlgebra E →ₗ[ℝ] E [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ :=
    (AltAlgebra.proj (2 * k + 1)).comp toAltAlgebra.toLinearMap
  change f x = (0 : EvenAltAlgebra E →ₗ[ℝ] E [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) x
  suffices f = 0 by rw [this]
  apply DirectSum.linearMap_ext
  intro l
  ext φ v
  change (AltAlgebra.proj (2 * k + 1) (toAltAlgebra (of l φ))) v = 0
  rw [toAltAlgebra_of, AltAlgebra.proj_of_ne (by omega)]
  rfl

/-- The canonical embedding `EvenAltAlgebra.toAltAlgebra` is injective. -/
theorem toAltAlgebra_injective : Function.Injective (toAltAlgebra (E := E)) := by
  intro x y h
  refine EvenAltAlgebra.ext fun k ↦ ?_
  simpa only [proj_toAltAlgebra_two_mul] using congrArg (AltAlgebra.proj (2 * k)) h

end EvenAltAlgebra

end EvenAltAlgebraSection

/-! ### Exterior derivative on `AltAlgebra E` and matrix-valued forms -/

section ExtDerivSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graded Leibniz rule for the exterior derivative within a set of the real wedge product of
two differential forms: `d(φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • (φ ∧ dψ)`. -/
theorem extDerivWithin_wedge {k l : ℕ} {s : Set E} {x : E}
    {φ : E → E [⋀^Fin k]→L[ℝ] ℝ} {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ}
    (hs : UniqueDiffWithinAt ℝ s x)
    (hφ : DifferentiableWithinAt ℝ φ s x) (hψ : DifferentiableWithinAt ℝ ψ s x)
    (v : Fin (k + l + 1) → E) :
    extDerivWithin (fun y ↦ (φ y).wedge (ψ y)) s x v =
      (extDerivWithin φ s x).wedge (ψ x)
          (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • (φ x).wedge (extDerivWithin ψ s x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  simpa only [ContinuousAlternatingMap.wedge_def] using
    TauCeti.extDerivWithin_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) hs hφ hψ v

/-- The truncated exterior derivative of an `AltAlgebra E`-valued differential form within a set
`s` at `x`, differentiating all homogeneous components of degree `< N`. -/
def altExtDerivWithin (N : ℕ) (s : Set E) (ω : E → AltAlgebra E) (x : E) : AltAlgebra E :=
  ∑ k ∈ Finset.range N,
    AltAlgebra.of (k + 1) (extDerivWithin (fun y ↦ AltAlgebra.proj k (ω y)) s x)

/-- Definitional unfolding of `altExtDerivWithin`. -/
theorem altExtDerivWithin_def (N : ℕ) (s : Set E) (ω : E → AltAlgebra E) (x : E) :
    altExtDerivWithin N s ω x =
      ∑ k ∈ Finset.range N,
        AltAlgebra.of (k + 1) (extDerivWithin (fun y ↦ AltAlgebra.proj k (ω y)) s x) := rfl

/-- The degree-`0` component of `altExtDerivWithin` always vanishes. -/
@[simp]
theorem proj_zero_altExtDerivWithin (N : ℕ) (s : Set E) (ω : E → AltAlgebra E) (x : E) :
    AltAlgebra.proj 0 (altExtDerivWithin N s ω x) = 0 := by
  rw [altExtDerivWithin_def, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ AltAlgebra.proj_of_ne (Nat.zero_ne_add_one k) _

/-- Projecting `altExtDerivWithin` onto degree `k + 1` extracts the exterior derivative of the
degree-`k` component whenever `k < N`, and `0` otherwise. -/
theorem proj_succ_altExtDerivWithin (N k : ℕ) (s : Set E) (ω : E → AltAlgebra E) (x : E) :
    AltAlgebra.proj (k + 1) (altExtDerivWithin N s ω x) =
      if k < N then extDerivWithin (fun y ↦ AltAlgebra.proj k (ω y)) s x else 0 := by
  rw [altExtDerivWithin_def, map_sum]
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · exact AltAlgebra.proj_of (k + 1) _
    · intro j _ hjk
      exact AltAlgebra.proj_of_ne (by omega) _
    · intro hk'
      exact absurd (Finset.mem_range.mpr hk) hk'
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    exact AltAlgebra.proj_of_ne (by omega) _

/-- The exterior derivative of a constant form vanishes. -/
private lemma extDerivWithin_const_zero {k : ℕ}
    (s : Set E) (c : E [⋀^Fin k]→L[ℝ] ℝ) (x : E) :
    extDerivWithin (fun _ : E ↦ c) s x = 0 := by
  rw [extDerivWithin]
  have hf : fderivWithin ℝ (fun _ : E ↦ c) s x = 0 := fderivWithin_const_apply c
  rw [hf]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The truncated exterior derivative of a constant `AltAlgebra E`-valued form vanishes. -/
@[simp]
theorem altExtDerivWithin_const (N : ℕ) (s : Set E) (c : AltAlgebra E) (x : E) :
    altExtDerivWithin N s (fun _ ↦ c) x = 0 := by
  rw [altExtDerivWithin_def]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [extDerivWithin_const_zero, map_zero]

/-- The truncated exterior derivative of the zero form vanishes. -/
@[simp]
theorem altExtDerivWithin_zero (N : ℕ) (s : Set E) (x : E) :
    altExtDerivWithin N s (0 : E → AltAlgebra E) x = 0 :=
  altExtDerivWithin_const N s 0 x

/-- Additivity of `altExtDerivWithin` when all homogeneous components of degree `< N` are
differentiable within `s` at `x`. -/
theorem altExtDerivWithin_add {N : ℕ} {s : Set E} {x : E} {ω₁ ω₂ : E → AltAlgebra E}
    (hs : UniqueDiffWithinAt ℝ s x)
    (hω₁ : ∀ k < N, DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (ω₁ y)) s x)
    (hω₂ : ∀ k < N, DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (ω₂ y)) s x) :
    altExtDerivWithin N s (fun y ↦ ω₁ y + ω₂ y) x =
      altExtDerivWithin N s ω₁ x + altExtDerivWithin N s ω₂ x := by
  simp only [altExtDerivWithin_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  simp only [map_add]
  rw [extDerivWithin_fun_add hs (hω₁ k hkN) (hω₂ k hkN), map_add]

/-- Real scalar homogeneity of `altExtDerivWithin` at a point of unique differentiability. -/
theorem altExtDerivWithin_smul {N : ℕ} {s : Set E} {x : E} (c : ℝ) (ω : E → AltAlgebra E)
    (hs : UniqueDiffWithinAt ℝ s x) :
    altExtDerivWithin N s (fun y ↦ c • ω y) x = c • altExtDerivWithin N s ω x := by
  simp only [altExtDerivWithin_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_smul]
  rw [extDerivWithin_fun_smul c (fun y ↦ AltAlgebra.proj k (ω y)) hs, map_smul]

/-- Negation commutes with `altExtDerivWithin` at a point of unique differentiability. -/
theorem altExtDerivWithin_neg {N : ℕ} {s : Set E} {x : E} (ω : E → AltAlgebra E)
    (hs : UniqueDiffWithinAt ℝ s x) :
    altExtDerivWithin N s (fun y ↦ -ω y) x = -altExtDerivWithin N s ω x := by
  have h : (fun y ↦ -ω y) = (fun y ↦ (-1 : ℝ) • ω y) := by ext y; simp
  rw [h, altExtDerivWithin_smul (-1 : ℝ) ω hs, Algebra.smul_def, map_neg, map_one, neg_one_mul]

/-- `altExtDerivWithin` commutes with finite sums of forms whose degree-`< N` components are
differentiable within `s` at `x`. -/
theorem altExtDerivWithin_sum {ι : Type*} {N : ℕ} {s : Set E} {x : E} (t : Finset ι)
    (ω : ι → E → AltAlgebra E) (hs : UniqueDiffWithinAt ℝ s x)
    (hω : ∀ i ∈ t, ∀ k < N,
      DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (ω i y)) s x) :
    altExtDerivWithin N s (fun y ↦ ∑ i ∈ t, ω i y) x =
      ∑ i ∈ t, altExtDerivWithin N s (ω i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [altExtDerivWithin_const]
  | insert a t ha ih =>
    have ha_diff := hω a (Finset.mem_insert_self a t)
    have ht_diff : ∀ i ∈ t, ∀ k < N,
        DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (ω i y)) s x :=
      fun i hi ↦ hω i (Finset.mem_insert_of_mem hi)
    have hsum_diff : ∀ k < N,
        DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (∑ i ∈ t, ω i y)) s x := by
      intro k hk
      simp_rw [map_sum]
      exact DifferentiableWithinAt.fun_sum fun i hi ↦ ht_diff i hi k hk
    simp_rw [Finset.sum_insert ha]
    rw [altExtDerivWithin_add hs ha_diff hsum_diff, ih ht_diff]

/-- On a homogeneous degree-`k` form with `k < N`, `altExtDerivWithin` agrees with
`AltAlgebra.of (k + 1) (extDerivWithin φ s x)`. -/
theorem altExtDerivWithin_of {N k : ℕ} {s : Set E} {x : E}
    (hk : k < N) (φ : E → E [⋀^Fin k]→L[ℝ] ℝ) :
    altExtDerivWithin N s (fun y ↦ AltAlgebra.of k (φ y)) x =
      AltAlgebra.of (k + 1) (extDerivWithin φ s x) := by
  rw [altExtDerivWithin_def, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hproj : (fun y ↦ AltAlgebra.proj j (AltAlgebra.of k (φ y))) = fun _ ↦ 0 :=
      funext fun y ↦ AltAlgebra.proj_of_ne hjk (φ y)
    rw [hproj, extDerivWithin_const_zero, map_zero]
  · intro hk'
    exact absurd (Finset.mem_range.mpr hk) hk'

/-- Graded Leibniz rule for `altExtDerivWithin` on products of homogeneous forms of degrees
`k` and `l` with `k + l < N`. -/
theorem altExtDerivWithin_mul {N k l : ℕ} {s : Set E} {x : E}
    {φ : E → E [⋀^Fin k]→L[ℝ] ℝ} {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ}
    (hkl : k + l < N) (hs : UniqueDiffWithinAt ℝ s x)
    (hφ : DifferentiableWithinAt ℝ φ s x) (hψ : DifferentiableWithinAt ℝ ψ s x) :
    altExtDerivWithin N s (fun y ↦ AltAlgebra.of k (φ y) * AltAlgebra.of l (ψ y)) x =
      altExtDerivWithin N s (fun y ↦ AltAlgebra.of k (φ y)) x * AltAlgebra.of l (ψ x) +
        (-1 : ℝ) ^ k • (AltAlgebra.of k (φ x) *
          altExtDerivWithin N s (fun y ↦ AltAlgebra.of l (ψ y)) x) := by
  simp_rw [AltAlgebra.of_mul_of]
  rw [altExtDerivWithin_of hkl, altExtDerivWithin_of (by omega), altExtDerivWithin_of (by omega),
    AltAlgebra.of_mul_of, AltAlgebra.of_mul_of, ← map_smul,
    ← AltAlgebra.of_domDomCongr (show k + 1 + l = k + l + 1 by omega),
    ← AltAlgebra.of_domDomCongr (show k + (l + 1) = k + l + 1 by omega), ← map_add]
  congr 1
  ext v
  rw [add_apply, ContinuousAlternatingMap.domDomCongr_finCongr_apply,
    ContinuousAlternatingMap.domDomCongr_finCongr_apply]
  exact extDerivWithin_wedge hs hφ hψ v

/-- Even-degree Leibniz rule for `altExtDerivWithin`: when the left factor has even degree `k`
with `k + l < N`, the graded sign is `+1`. -/
theorem altExtDerivWithin_even {N k l : ℕ} {s : Set E} {x : E}
    {φ : E → E [⋀^Fin k]→L[ℝ] ℝ} {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ}
    (hk : Even k) (hkl : k + l < N) (hs : UniqueDiffWithinAt ℝ s x)
    (hφ : DifferentiableWithinAt ℝ φ s x) (hψ : DifferentiableWithinAt ℝ ψ s x) :
    altExtDerivWithin N s (fun y ↦ AltAlgebra.of k (φ y) * AltAlgebra.of l (ψ y)) x =
      altExtDerivWithin N s (fun y ↦ AltAlgebra.of k (φ y)) x * AltAlgebra.of l (ψ x) +
        AltAlgebra.of k (φ x) * altExtDerivWithin N s (fun y ↦ AltAlgebra.of l (ψ y)) x := by
  rw [altExtDerivWithin_mul hkl hs hφ hψ, hk.neg_one_pow, one_smul]

/-! ### Entrywise exterior derivative on matrices over `AltAlgebra E` -/

/-- Entrywise truncated exterior derivative of a matrix-valued differential form over
`AltAlgebra E`. -/
def matExtDerivWithin {ι κ : Type*} (N : ℕ) (s : Set E)
    (M : E → Matrix ι κ (AltAlgebra E)) (x : E) : Matrix ι κ (AltAlgebra E) :=
  Matrix.of fun i j ↦ altExtDerivWithin N s (fun y ↦ M y i j) x

/-- Definitional unfolding of `matExtDerivWithin`. -/
theorem matExtDerivWithin_def {ι κ : Type*} (N : ℕ) (s : Set E)
    (M : E → Matrix ι κ (AltAlgebra E)) (x : E) :
    matExtDerivWithin N s M x =
      Matrix.of fun i j ↦ altExtDerivWithin N s (fun y ↦ M y i j) x := rfl

/-- Evaluation of `matExtDerivWithin` at entry `(i, j)`. -/
@[simp, grind =]
theorem matExtDerivWithin_apply {ι κ : Type*} (N : ℕ) (s : Set E)
    (M : E → Matrix ι κ (AltAlgebra E)) (x : E) (i : ι) (j : κ) :
    matExtDerivWithin N s M x i j = altExtDerivWithin N s (fun y ↦ M y i j) x := rfl

/-- The entrywise exterior derivative of a constant matrix over `AltAlgebra E` is zero. -/
@[simp]
theorem matExtDerivWithin_const {ι κ : Type*} (N : ℕ) (s : Set E)
    (C : Matrix ι κ (AltAlgebra E)) (x : E) :
    matExtDerivWithin N s (fun _ ↦ C) x = 0 :=
  Matrix.ext fun i j ↦ altExtDerivWithin_const N s (C i j) x

/-- Additivity of `matExtDerivWithin` on matrix forms whose degree-`< N` entry components are
differentiable within `s` at `x`. -/
theorem matExtDerivWithin_add {ι κ : Type*} {N : ℕ} {s : Set E} {x : E}
    {A B : E → Matrix ι κ (AltAlgebra E)} (hs : UniqueDiffWithinAt ℝ s x)
    (hA : ∀ i j, ∀ k < N,
      DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (A y i j)) s x)
    (hB : ∀ i j, ∀ k < N,
      DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (B y i j)) s x) :
    matExtDerivWithin N s (fun y ↦ A y + B y) x =
      matExtDerivWithin N s A x + matExtDerivWithin N s B x :=
  Matrix.ext fun i j ↦ altExtDerivWithin_add hs (hA i j) (hB i j)

/-- Real scalar homogeneity of `matExtDerivWithin` at a point of unique differentiability. -/
theorem matExtDerivWithin_smul {ι κ : Type*} {N : ℕ} {s : Set E} {x : E}
    (c : ℝ) (M : E → Matrix ι κ (AltAlgebra E)) (hs : UniqueDiffWithinAt ℝ s x) :
    matExtDerivWithin N s (fun y ↦ c • M y) x = c • matExtDerivWithin N s M x :=
  Matrix.ext fun i j ↦ altExtDerivWithin_smul c (fun y ↦ M y i j) hs

/-- The truncated exterior derivative commutes with the matrix trace when all degree-`< N`
components of the diagonal entries are differentiable within `s` at `x`. -/
theorem matExtDerivWithin_trace {ι : Type*} [Fintype ι] {N : ℕ} {s : Set E} {x : E}
    (M : E → Matrix ι ι (AltAlgebra E)) (hs : UniqueDiffWithinAt ℝ s x)
    (hM : ∀ i, ∀ k < N,
      DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (M y i i)) s x) :
    Matrix.trace (matExtDerivWithin N s M x) =
      altExtDerivWithin N s (fun y ↦ Matrix.trace (M y)) x := by
  simp only [Matrix.trace, Matrix.diag_apply, matExtDerivWithin_apply]
  exact (altExtDerivWithin_sum Finset.univ (fun i y ↦ M y i i) hs (fun i _ ↦ hM i)).symm

/-- Graded Leibniz rule for the matrix product of homogeneous-degree matrix forms over
`AltAlgebra E`: if every entry of `A` has homogeneous degree `k` and every entry of `B` has
homogeneous degree `l` with `k + l < N`, then
`d(A * B) = dA * B + (-1) ^ k • (A * dB)`. -/
theorem matExtDerivWithin_mul_of_degree {ι κ μ : Type*} [Fintype κ] {N k l : ℕ}
    {s : Set E} {x : E}
    {A : E → Matrix ι κ (AltAlgebra E)} {B : E → Matrix κ μ (AltAlgebra E)}
    (hA_deg : ∀ y i r, A y i r = AltAlgebra.of k (AltAlgebra.proj k (A y i r)))
    (hB_deg : ∀ y r j, B y r j = AltAlgebra.of l (AltAlgebra.proj l (B y r j)))
    (hkl : k + l < N) (hs : UniqueDiffWithinAt ℝ s x)
    (hA : ∀ i r, DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (A y i r)) s x)
    (hB : ∀ r j, DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj l (B y r j)) s x) :
    matExtDerivWithin N s (fun y ↦ A y * B y) x =
      matExtDerivWithin N s A x * B x + (-1 : ℝ) ^ k • (A x * matExtDerivWithin N s B x) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [matExtDerivWithin_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Finset.smul_sum]
  have hprod_diff : ∀ r ∈ (Finset.univ : Finset κ), ∀ m < N,
      DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj m (A y i r * B y r j)) s x := by
    intro r _ m _
    have hfun : (fun y ↦ AltAlgebra.proj m (A y i r * B y r j)) =
        fun y ↦ AltAlgebra.proj m (AltAlgebra.of (k + l)
          ((AltAlgebra.proj k (A y i r)).wedge (AltAlgebra.proj l (B y r j)))) :=
      funext fun y ↦ by conv_lhs => rw [hA_deg y i r, hB_deg y r j, AltAlgebra.of_mul_of]
    rw [hfun]
    by_cases hm : m = k + l
    · subst hm
      simp only [AltAlgebra.proj_of, ContinuousAlternatingMap.wedge_def]
      exact (differentiableWithinAt_const (ContinuousLinearMap.mul ℝ ℝ)).pairedWedge
        (hA i r) (hB r j)
    · simp only [AltAlgebra.proj_of_ne hm]
      exact differentiableWithinAt_const 0
  rw [altExtDerivWithin_sum Finset.univ (fun r y ↦ A y i r * B y r j) hs hprod_diff,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm := altExtDerivWithin_mul hkl hs (hA i r) (hB r j)
  have hA_eq : (fun y ↦ AltAlgebra.of k (AltAlgebra.proj k (A y i r))) = fun y ↦ A y i r :=
    funext fun y ↦ (hA_deg y i r).symm
  have hB_eq : (fun y ↦ AltAlgebra.of l (AltAlgebra.proj l (B y r j))) = fun y ↦ B y r j :=
    funext fun y ↦ (hB_deg y r j).symm
  have hprod_eq : (fun y ↦ AltAlgebra.of k (AltAlgebra.proj k (A y i r)) *
      AltAlgebra.of l (AltAlgebra.proj l (B y r j))) = fun y ↦ A y i r * B y r j :=
    funext fun y ↦ by rw [← hA_deg y i r, ← hB_deg y r j]
  rw [hprod_eq, hA_eq, hB_eq, ← hA_deg x i r, ← hB_deg x r j] at hterm
  exact hterm

/-- Even-degree matrix product Leibniz rule: when every entry of `A` has homogeneous even degree
`k` and every entry of `B` has homogeneous degree `l` with `k + l < N`, then
`d(A * B) = dA * B + A * dB`. -/
theorem matExtDerivWithin_even_mul {ι κ μ : Type*} [Fintype κ] {N k l : ℕ}
    {s : Set E} {x : E}
    {A : E → Matrix ι κ (AltAlgebra E)} {B : E → Matrix κ μ (AltAlgebra E)}
    (hk : Even k)
    (hA_deg : ∀ y i r, A y i r = AltAlgebra.of k (AltAlgebra.proj k (A y i r)))
    (hB_deg : ∀ y r j, B y r j = AltAlgebra.of l (AltAlgebra.proj l (B y r j)))
    (hkl : k + l < N) (hs : UniqueDiffWithinAt ℝ s x)
    (hA : ∀ i r, DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj k (A y i r)) s x)
    (hB : ∀ r j, DifferentiableWithinAt ℝ (fun y ↦ AltAlgebra.proj l (B y r j)) s x) :
    matExtDerivWithin N s (fun y ↦ A y * B y) x =
      matExtDerivWithin N s A x * B x + A x * matExtDerivWithin N s B x := by
  rw [matExtDerivWithin_mul_of_degree hA_deg hB_deg hkl hs hA hB, hk.neg_one_pow, one_smul]

end ExtDerivSection

/-! ### Non-vacuity and graded non-commutativity witnesses -/

section Witnesses

/-- On `ℝ × ℝ`, the coordinate one-forms `dx` and `dy` anticommute in `AltAlgebra (ℝ × ℝ)`
and have nonzero wedge product, witnessing that `AltAlgebra (ℝ × ℝ)` is non-commutative in
contrast with `EvenAltAlgebra (ℝ × ℝ)`. -/
theorem AltAlgebra.exists_anticomm_ne_zero_prod :
    ∃ α β : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ,
      AltAlgebra.of 1 α * AltAlgebra.of 1 β = -(AltAlgebra.of 1 β * AltAlgebra.of 1 α) ∧
        AltAlgebra.of 1 α * AltAlgebra.of 1 β ≠ 0 ∧
        AltAlgebra.of 1 α * AltAlgebra.of 1 β ≠ AltAlgebra.of 1 β * AltAlgebra.of 1 α := by
  let α : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let β : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨α, β, ?_, ?_, ?_⟩
  · have h := AltAlgebra.of_mul_comm α β
    rw [mul_one, pow_one, Algebra.smul_def, map_neg, map_one, neg_one_mul] at h
    exact h
  · intro h
    have hval := congrArg (fun x ↦ AltAlgebra.proj 2 x ![(1, 0), (0, 1)]) h
    simp [α, β, AltAlgebra.of_mul_of] at hval
  · intro h
    have hval := congrArg (fun x ↦ AltAlgebra.proj 2 x ![(1, 0), (0, 1)]) h
    rw [AltAlgebra.of_mul_of, AltAlgebra.of_mul_of, AltAlgebra.proj_of, AltAlgebra.proj_of,
      ContinuousAlternatingMap.wedge_apply_one_one,
      ContinuousAlternatingMap.wedge_apply_one_one] at hval
    simp only [α, β, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Matrix.cons_val_zero] at hval
    norm_num at hval

/-- On `ℝ × ℝ`, the area two-form `dx ∧ dy` gives a nonzero degree-`2` element in the
commutative subalgebra `EvenAltAlgebra (ℝ × ℝ)`. -/
theorem EvenAltAlgebra.exists_of_one_ne_zero_prod :
    ∃ ω : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ, EvenAltAlgebra.of 1 ω ≠ 0 := by
  let α : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let β : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨α.wedge β, fun h ↦ ?_⟩
  have hval := congrArg (fun x ↦ EvenAltAlgebra.proj 1 x ![(1, 0), (0, 1)]) h
  rw [EvenAltAlgebra.proj_of 1, _root_.map_zero (EvenAltAlgebra.proj 1)] at hval
  simp [α, β] at hval

/-- Non-vacuity witness for `altExtDerivWithin`: the exterior derivative of the first coordinate
function viewed as a `0`-form on `ℝ × ℝ` is nonzero. -/
theorem altExtDerivWithin_nontrivial_witness (p : ℝ × ℝ) :
    altExtDerivWithin 2 Set.univ
        (fun y : ℝ × ℝ ↦ AltAlgebra.of 0
          (ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) y.1)) p ≠ 0 := by
  intro h
  rw [altExtDerivWithin_of (by omega)] at h
  have hval := congrArg (fun x ↦ AltAlgebra.proj 1 x ![(1, 0)]) h
  rw [AltAlgebra.proj_of, _root_.map_zero (AltAlgebra.proj 1)] at hval
  rw [extDerivWithin_constOfIsEmpty (fun y : ℝ × ℝ ↦ y.1) uniqueDiffWithinAt_univ] at hval
  have hfderiv : fderivWithin ℝ (fun y : ℝ × ℝ ↦ y.1) Set.univ p =
      ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [fderivWithin_univ]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
  simp [hfderiv] at hval

end Witnesses

end
