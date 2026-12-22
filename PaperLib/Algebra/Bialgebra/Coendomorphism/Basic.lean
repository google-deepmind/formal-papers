module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tambara's Coendomorphism Algebra $a(A, B)$ and Universal Unit

For a finite-dimensional associative unital algebra $A$ over a field $k$ and an arbitrary
associative unital $k$-algebra $B$, this module constructs Tambara's universal coendomorphism
algebra `Algebra.CoendAlg k A B` ($a(A, B)$) as a basis-independent generators-and-relations
quotient of `FreeAlgebra k (Module.Dual k A × B)` (Manin 1988, Tambara 1990), and equips it with
the canonical unit homomorphism `Algebra.CoendAlg.unit` ($\eta_B : B \to A \otimes a(A, B)$).

## Main declarations

- `Algebra.CoendAlg.dualEvalEquiv`: canonical $k$-linear equivalence
  `A ⊗[k] C ≃ₗ[k] (Module.Dual k A →ₗ[k] C)` for a finite-dimensional $k$-vector space `A`,
  together with naturality (`Algebra.CoendAlg.dualEvalEquiv_lTensor`,
  `Algebra.CoendAlg.dualEvalEquiv_map_id_left`), basis expansion
  (`Algebra.CoendAlg.dualEvalEquiv_symm_eq_sum`), and multiplicative evaluation
  (`Algebra.CoendAlg.dualEvalEquiv_mul_apply`).
- `Algebra.CoendAlg.exists_dual_mul_decomp`: existence of a finite dual decomposition of
  $\varphi \circ \mu_A$ for any linear functional $\varphi : A^*$.
- `Algebra.CoendRel`, `Algebra.CoendAlg`: defining relations and universal algebra `a(A, B)`.
- `Algebra.CoendAlg.gen`, `Algebra.CoendAlg.basisGen`: canonical generators $x_{\varphi, b}$ and
  coordinate generators $x_{s, i}$ with respect to bases of `A` and `B`, together with defining
  relations and extensionality (`Algebra.CoendAlg.hom_ext`, `Algebra.CoendAlg.hom_ext_basis`).
- `Algebra.CoendAlg.unit`: universal algebra homomorphism
  $\eta_B : B \to A \otimes a(A, B)$ with evaluation and basis expansion formulas
  (`Algebra.CoendAlg.dualEvalEquiv_unit`, `Algebra.CoendAlg.unit_apply_eq_sum`,
  `Algebra.CoendAlg.unit_basis_apply`).

## References

* G. Militaru, *The automorphisms group and the classification of gradings of finite dimensional
  associative algebras*, arXiv:2105.12669 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace Algebra

universe u v w

section DualEvalModule

variable (k : Type u) (A : Type v) (C : Type w) [Field k]
  [AddCommGroup A] [Module k A] [FiniteDimensional k A]

/-- Canonical `k`-linear equivalence `A ⊗[k] C ≃ₗ[k] (Module.Dual k A →ₗ[k] C)` for a
finite-dimensional `k`-vector space `A`, sending `a ⊗ₜ c` to `φ ↦ φ a • c`. -/
noncomputable def CoendAlg.dualEvalEquiv [AddCommMonoid C] [Module k C] :
    A ⊗[k] C ≃ₗ[k] (Module.Dual k A →ₗ[k] C) :=
  (_root_.TensorProduct.congr (Module.evalEquiv k A) (LinearEquiv.refl k C)).trans
    (dualTensorHomEquiv k (Module.Dual k A) C)

variable {k A C}

@[simp, grind =]
theorem CoendAlg.dualEvalEquiv_tmul_apply [AddCommMonoid C] [Module k C]
    (a : A) (c : C) (φ : Module.Dual k A) :
    CoendAlg.dualEvalEquiv k A C (a ⊗ₜ[k] c) φ = φ a • c := by
  simp [CoendAlg.dualEvalEquiv]

/-- Naturality of `CoendAlg.dualEvalEquiv` with respect to `k`-linear maps `g : C →ₗ[k] D`. -/
theorem CoendAlg.dualEvalEquiv_lTensor {D : Type*} [AddCommMonoid C] [Module k C]
    [AddCommMonoid D] [Module k D] (g : C →ₗ[k] D) (z : A ⊗[k] C) (φ : Module.Dual k A) :
    CoendAlg.dualEvalEquiv k A D (g.lTensor A z) φ =
      g (CoendAlg.dualEvalEquiv k A C z φ) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a c => simp
  | add x y hx hy => simp [hx, hy]

/-- Over a finite basis `bA` of `A`, the inverse of `CoendAlg.dualEvalEquiv` expands any
`k`-linear map `Φ : Module.Dual k A →ₗ[k] C` as `∑ s, bA s ⊗ₜ[k] Φ (bA.coord s)`. -/
theorem CoendAlg.dualEvalEquiv_symm_eq_sum {ι : Type*} [Fintype ι] [AddCommMonoid C] [Module k C]
    (bA : Module.Basis ι k A) (Φ : Module.Dual k A →ₗ[k] C) :
    (CoendAlg.dualEvalEquiv k A C).symm Φ = ∑ s : ι, bA s ⊗ₜ[k] Φ (bA.coord s) := by
  classical
  apply (CoendAlg.dualEvalEquiv k A C).injective
  rw [LinearEquiv.apply_symm_apply]
  ext φ
  rw [map_sum, LinearMap.sum_apply]
  simp_rw [CoendAlg.dualEvalEquiv_tmul_apply, ← map_smul, ← map_sum]
  congr 1
  apply bA.ext
  intro t
  simp

end DualEvalModule

section DualEvalAlgebra

variable {k : Type u} {A : Type v} {C : Type w} [Field k]
  [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring C] [Algebra k C]

/-- Evaluating `CoendAlg.dualEvalEquiv` on `(1 : A ⊗[k] C)` gives `φ 1 • (1 : C)`. -/
@[simp, grind =]
theorem CoendAlg.dualEvalEquiv_one_apply (φ : Module.Dual k A) :
    CoendAlg.dualEvalEquiv k A C (1 : A ⊗[k] C) φ = φ 1 • (1 : C) := by
  simp [Algebra.TensorProduct.one_def]

/-- Naturality of `CoendAlg.dualEvalEquiv` with respect to `Algebra.TensorProduct.map id g`. -/
@[simp, grind =]
theorem CoendAlg.dualEvalEquiv_map_id_left {D : Type*} [Ring D] [Algebra k D]
    (g : C →ₐ[k] D) (z : A ⊗[k] C) (φ : Module.Dual k A) :
    CoendAlg.dualEvalEquiv k A D (Algebra.TensorProduct.map (AlgHom.id k A) g z) φ =
      g (CoendAlg.dualEvalEquiv k A C z φ) := by
  have hmap : Algebra.TensorProduct.map (AlgHom.id k A) g z =
      g.toLinearMap.lTensor A z := rfl
  rw [hmap]
  exact CoendAlg.dualEvalEquiv_lTensor g.toLinearMap z φ

/-- Multiplying two elements of `A ⊗[k] C` evaluates via any dual decomposition of `φ ∘ μ_A`. -/
theorem CoendAlg.dualEvalEquiv_mul_apply (z₁ z₂ : A ⊗[k] C) (φ : Module.Dual k A)
    {m : ℕ} (s t : Fin m → Module.Dual k A)
    (hφ : ∀ x y : A, φ (x * y) = ∑ i, s i x * t i y) :
    CoendAlg.dualEvalEquiv k A C (z₁ * z₂) φ =
      ∑ i, CoendAlg.dualEvalEquiv k A C z₁ (s i) * CoendAlg.dualEvalEquiv k A C z₂ (t i) := by
  induction z₁ using _root_.TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [add_mul, map_add, LinearMap.add_apply, hu, hv, Finset.sum_add_distrib]
  | tmul a₁ c₁ =>
    induction z₂ using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [mul_add, map_add, LinearMap.add_apply, hu, hv, Finset.sum_add_distrib]
    | tmul a₂ c₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, CoendAlg.dualEvalEquiv_tmul_apply,
        hφ a₁ a₂, Finset.sum_smul, smul_mul_smul_comm]

end DualEvalAlgebra

/-- Any `k`-linear functional on a finite-dimensional `k`-algebra `A` admits a finite dual
decomposition of `φ ∘ μ_A`. -/
theorem CoendAlg.exists_dual_mul_decomp (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (φ : Module.Dual k A) :
    ∃ (m : ℕ) (s t : Fin m → Module.Dual k A),
      ∀ x y : A, φ (x * y) = ∑ i, s i x * t i y := by
  classical
  let b := Module.finBasis k A
  let ι := Fin (Module.finrank k A)
  let e := Fintype.equivFin (ι × ι)
  refine ⟨Fintype.card (ι × ι),
    fun idx ↦ φ (b (e.symm idx).1 * b (e.symm idx).2) • b.coord (e.symm idx).1,
    fun idx ↦ b.coord (e.symm idx).2, fun x y ↦ ?_⟩
  have heq :
      (∑ idx : Fin (Fintype.card (ι × ι)),
        (φ (b (e.symm idx).1 * b (e.symm idx).2) • b.coord (e.symm idx).1) x *
          b.coord (e.symm idx).2 y) =
      ∑ p : ι × ι, (φ (b p.1 * b p.2) • b.coord p.1) x * b.coord p.2 y :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [heq, Fintype.sum_prod_type]
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  ring

/-- Defining relations for Tambara's universal coendomorphism algebra `a(A, B)` as a quotient of
`FreeAlgebra k (Module.Dual k A × B)`. -/
inductive CoendRel (k : Type u) (A : Type v) (B : Type w)
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    FreeAlgebra k (Module.Dual k A × B) → FreeAlgebra k (Module.Dual k A × B) → Prop
  /-- Additivity in the linear functional slot. -/
  | add_left (φ₁ φ₂ : Module.Dual k A) (b : B) :
      CoendRel k A B (FreeAlgebra.ι k (φ₁ + φ₂, b))
        (FreeAlgebra.ι k (φ₁, b) + FreeAlgebra.ι k (φ₂, b))
  /-- Scalar compatibility in the linear functional slot. -/
  | smul_left (c : k) (φ : Module.Dual k A) (b : B) :
      CoendRel k A B (FreeAlgebra.ι k (c • φ, b))
        (c • FreeAlgebra.ι k (φ, b))
  /-- Additivity in the algebra slot `B`. -/
  | add_right (φ : Module.Dual k A) (b₁ b₂ : B) :
      CoendRel k A B (FreeAlgebra.ι k (φ, b₁ + b₂))
        (FreeAlgebra.ι k (φ, b₁) + FreeAlgebra.ι k (φ, b₂))
  /-- Scalar compatibility in the algebra slot `B`. -/
  | smul_right (φ : Module.Dual k A) (c : k) (b : B) :
      CoendRel k A B (FreeAlgebra.ι k (φ, c • b))
        (c • FreeAlgebra.ι k (φ, b))
  /-- Unit compatibility `x_{φ, 1_B} = φ(1_A) • 1`. -/
  | one_right (φ : Module.Dual k A) :
      CoendRel k A B (FreeAlgebra.ι k (φ, 1))
        (φ 1 • 1)
  /-- Multiplicativity `x_{φ, b₁ * b₂} = ∑ i, x_{s i, b₁} * x_{t i, b₂}` for every dual
  decomposition `φ(x * y) = ∑ i, s i x * t i y`. -/
  | mul_right (φ : Module.Dual k A) (b₁ b₂ : B) (m : ℕ) (s t : Fin m → Module.Dual k A)
      (hφ : ∀ x y : A, φ (x * y) = ∑ i, s i x * t i y) :
      CoendRel k A B (FreeAlgebra.ι k (φ, b₁ * b₂))
        (∑ i, FreeAlgebra.ι k (s i, b₁) * FreeAlgebra.ι k (t i, b₂))

/-- Tambara's coendomorphism algebra `a(A, B)` associated with a finite-dimensional `k`-algebra `A`
and an arbitrary `k`-algebra `B`. -/
abbrev CoendAlg (k : Type u) (A : Type v) (B : Type w)
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] : Type (max u v w) :=
  RingQuot (CoendRel k A B)

namespace CoendAlg

section Basic

variable {k : Type u} {A : Type v} {B : Type w}
  [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

variable (k A B) in
/-- Canonical generator `x_{φ, b}` in `CoendAlg k A B` for `φ : Module.Dual k A` and `b : B`. -/
@[expose] def gen (φ : Module.Dual k A) (b : B) : CoendAlg k A B :=
  RingQuot.mkAlgHom k (CoendRel k A B) (FreeAlgebra.ι k (φ, b))

@[simp]
theorem gen_add_left (φ₁ φ₂ : Module.Dual k A) (b : B) :
    gen k A B (φ₁ + φ₂) b = gen k A B φ₁ b + gen k A B φ₂ b := by
  simpa only [gen, map_add] using RingQuot.mkAlgHom_rel k (CoendRel.add_left φ₁ φ₂ b)

@[simp]
theorem gen_smul_left (c : k) (φ : Module.Dual k A) (b : B) :
    gen k A B (c • φ) b = c • gen k A B φ b := by
  simpa only [gen, map_smul] using RingQuot.mkAlgHom_rel k (CoendRel.smul_left c φ b)

@[simp]
theorem gen_zero_left (b : B) : gen k A B 0 b = 0 := by
  have h := gen_smul_left (k := k) (A := A) (B := B) 0 0 b
  simpa only [zero_smul] using h

@[simp]
theorem gen_add_right (φ : Module.Dual k A) (b₁ b₂ : B) :
    gen k A B φ (b₁ + b₂) = gen k A B φ b₁ + gen k A B φ b₂ := by
  simpa only [gen, map_add] using RingQuot.mkAlgHom_rel k (CoendRel.add_right φ b₁ b₂)

@[simp]
theorem gen_smul_right (φ : Module.Dual k A) (c : k) (b : B) :
    gen k A B φ (c • b) = c • gen k A B φ b := by
  simpa only [gen, map_smul] using RingQuot.mkAlgHom_rel k (CoendRel.smul_right φ c b)

@[simp]
theorem gen_zero_right (φ : Module.Dual k A) : gen k A B φ 0 = 0 := by
  have h := gen_smul_right (k := k) (A := A) (B := B) φ 0 0
  simpa only [zero_smul] using h

@[simp]
theorem gen_one_right (φ : Module.Dual k A) :
    gen k A B φ 1 = φ 1 • (1 : CoendAlg k A B) := by
  simpa only [gen, map_smul, map_one] using
    RingQuot.mkAlgHom_rel k (CoendRel.one_right (B := B) φ)

/-- Multiplicativity relation `gen k A B φ (b₁ * b₂) = ∑ i, gen k A B (s i) b₁ * gen k A B (t i) b₂`
for any dual decomposition of `φ ∘ μ_A`. -/
theorem gen_mul_right (φ : Module.Dual k A) (b₁ b₂ : B) {m : ℕ}
    (s t : Fin m → Module.Dual k A) (hφ : ∀ x y : A, φ (x * y) = ∑ i, s i x * t i y) :
    gen k A B φ (b₁ * b₂) = ∑ i, gen k A B (s i) b₁ * gen k A B (t i) b₂ := by
  simpa only [gen, map_sum, map_mul] using
    RingQuot.mkAlgHom_rel k (CoendRel.mul_right φ b₁ b₂ m s t hφ)

/-- Extensionality for `k`-algebra homomorphisms out of `CoendAlg k A B` on all generators
`gen k A B φ b`. -/
@[ext]
theorem hom_ext {C : Type*} [Semiring C] [Algebra k C]
    {f g : CoendAlg k A B →ₐ[k] C}
    (h : ∀ (φ : Module.Dual k A) (b : B), f (gen k A B φ b) = g (gen k A B φ b)) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext p
  exact h p.1 p.2

section BasisGen

variable (k) in
/-- Coordinate generator `x_{s, i} := gen k A B (bA.coord s) (bB i)` in `CoendAlg k A B`
associated with bases `bA` of `A` and `bB` of `B`. -/
@[expose] noncomputable def basisGen {ι κ : Type*} (bA : Module.Basis ι k A)
    (bB : Module.Basis κ k B) (s : ι) (i : κ) : CoendAlg k A B :=
  gen k A B (bA.coord s) (bB i)

/-- Definitional unfolding of `CoendAlg.basisGen`. -/
theorem basisGen_def {ι κ : Type*} (bA : Module.Basis ι k A) (bB : Module.Basis κ k B)
    (s : ι) (i : κ) :
    basisGen k bA bB s i = gen k A B (bA.coord s) (bB i) := rfl

/-- Extensionality for `k`-algebra homomorphisms out of `CoendAlg k A B` on basis generators
`basisGen k bA bB s i`. -/
theorem hom_ext_basis {ι κ : Type*} [Finite ι] (bA : Module.Basis ι k A)
    (bB : Module.Basis κ k B) {C : Type*} [Semiring C] [Algebra k C]
    {f g : CoendAlg k A B →ₐ[k] C}
    (h : ∀ s i, f (basisGen k bA bB s i) = g (basisGen k bA bB s i)) : f = g := by
  classical
  let _ := Fintype.ofFinite ι
  apply hom_ext
  intro φ b
  have hφ : φ = ∑ s : ι, φ (bA s) • bA.coord s := by
    apply bA.ext
    intro t
    simp
  have hb : b = ∑ i ∈ (bB.repr b).support, (bB.repr b) i • bB i := by
    conv_lhs => rw [← bB.linearCombination_repr b, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hφ, hb]
  have hgen : ∀ y : B,
      gen k A B (∑ s : ι, φ (bA s) • bA.coord s) y =
        ∑ s : ι, φ (bA s) • gen k A B (bA.coord s) y := by
    intro y
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha, gen_add_left, gen_smul_left, ih]
  rw [hgen]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hgenR : gen k A B (bA.coord s) (∑ i ∈ (bB.repr b).support, (bB.repr b) i • bB i) =
      ∑ i ∈ (bB.repr b).support, (bB.repr b) i • basisGen k bA bB s i := by
    induction (bB.repr b).support using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi, gen_add_right, gen_smul_right, ih, basisGen_def]
  rw [hgenR, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, h s i]

end BasisGen

end Basic

section AdjunctionCore

variable (k : Type u) (A : Type v) (B : Type w)
  [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]

/-- The canonical unit algebra homomorphism `η_B : B →ₐ[k] A ⊗[k] CoendAlg k A B`. -/
@[expose] noncomputable def unit : B →ₐ[k] A ⊗[k] CoendAlg k A B :=
  let genLM (b : B) : Module.Dual k A →ₗ[k] CoendAlg k A B :=
    { toFun := fun φ ↦ gen k A B φ b
      map_add' := fun φ₁ φ₂ ↦ gen_add_left φ₁ φ₂ b
      map_smul' := fun c φ ↦ gen_smul_left c φ b }
  let unitLM : B →ₗ[k] A ⊗[k] CoendAlg k A B :=
    { toFun := fun b ↦ (dualEvalEquiv k A (CoendAlg k A B)).symm (genLM b)
      map_add' := fun b₁ b₂ ↦ by
        rw [← map_add]
        congr 1
        ext φ
        exact gen_add_right φ b₁ b₂
      map_smul' := fun c b ↦ by
        rw [← map_smul]
        congr 1
        ext φ
        exact gen_smul_right φ c b }
  AlgHom.ofLinearMap unitLM
    (by
      apply (dualEvalEquiv k A (CoendAlg k A B)).injective
      dsimp only [unitLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply]
      ext φ
      exact gen_one_right φ)
    (by
      intro b₁ b₂
      apply (dualEvalEquiv k A (CoendAlg k A B)).injective
      dsimp only [unitLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply]
      ext φ
      obtain ⟨m, s, t, hφ⟩ := exists_dual_mul_decomp k A φ
      change gen k A B φ (b₁ * b₂) = _
      rw [gen_mul_right φ b₁ b₂ s t hφ, dualEvalEquiv_mul_apply _ _ φ s t hφ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rfl)

/-- Definitional formula for `unit k A B b` via `(dualEvalEquiv k A (CoendAlg k A B)).symm`. -/
theorem unit_def (b : B) :
    unit k A B b =
      (dualEvalEquiv k A (CoendAlg k A B)).symm
        { toFun := fun φ ↦ gen k A B φ b
          map_add' := fun φ₁ φ₂ ↦ gen_add_left φ₁ φ₂ b
          map_smul' := fun c φ ↦ gen_smul_left c φ b } := rfl

/-- Evaluating `dualEvalEquiv` on `unit k A B b` recovers `gen k A B φ b`. -/
@[simp, grind =]
theorem dualEvalEquiv_unit (b : B) (φ : Module.Dual k A) :
    dualEvalEquiv k A (CoendAlg k A B) (unit k A B b) φ = gen k A B φ b := by
  change dualEvalEquiv k A (CoendAlg k A B)
    ((dualEvalEquiv k A (CoendAlg k A B)).symm _) φ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Basis expansion formula `η_B b = ∑ s, bA s ⊗ₜ[k] gen (bA.coord s) b`. -/
theorem unit_apply_eq_sum {ι : Type*} [Fintype ι] (bA : Module.Basis ι k A) (b : B) :
    unit k A B b = ∑ s : ι, bA s ⊗ₜ[k] gen k A B (bA.coord s) b := by
  change (dualEvalEquiv k A (CoendAlg k A B)).symm _ = _
  rw [dualEvalEquiv_symm_eq_sum (ι := ι) bA]
  rfl

/-- Basis expansion formula evaluated at `bB i`:
`η_B (bB i) = ∑ s, bA s ⊗ₜ[k] basisGen k bA bB s i`. -/
theorem unit_basis_apply {ι κ : Type*} [Fintype ι] (bA : Module.Basis ι k A)
    (bB : Module.Basis κ k B) (i : κ) :
    unit k A B (bB i) = ∑ s : ι, bA s ⊗ₜ[k] basisGen k bA bB s i :=
  unit_apply_eq_sum k A B bA (bB i)

end AdjunctionCore

end CoendAlg

end Algebra
