module

public import PaperLib.Algebra.Bialgebra.Coendomorphism.Adjunction

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Generators-and-Relations Presentation of Tambara's Coendomorphism Algebra $a(A, B)$

Given a finite-dimensional associative unital $k$-algebra $A$ with basis $\{e_s\}_{s \in \iota}$
containing $e_{s_0} = 1_A$ and an arbitrary associative unital $k$-algebra $B$ with basis
$\{f_i\}_{i \in \kappa}$ containing $f_{i_0} = 1_B$, this module constructs the explicit
structure-constant presentation `Algebra.CoendBasisAlg` of Tambara's universal coendomorphism
algebra $a(A, B)$ (Manin 1988, Tambara 1990) and `Algebra.SelfBasisAlg` of the quantum symmetry
semigroup $a(A) = a(A, A)$, establishes the canonical $k$-algebra isomorphism
`Algebra.CoendBasisAlg.equivCoendAlg` onto `Algebra.CoendAlg k A B`, proves compatibility with
the universal unit homomorphism $\eta_B : B \to A \otimes_k a(A, B)$, and constructs a finite
basis of $A$ whose initial vector is $1_A$ whenever $A$ is nontrivial.

## Main declarations

- `Algebra.CoendBasisRel`, `Algebra.CoendBasisAlg`: explicit generators-and-relations presentation
  of $a(A, B)$ via the structure constants of $A$ and $B$.
- `Algebra.CoendBasisAlg.gen`, `Algebra.CoendBasisAlg.gen_mul_rel`,
  `Algebra.CoendBasisAlg.gen_one_index`, `Algebra.CoendBasisAlg.hom_ext`: coordinate generators,
  defining structure-constant and unit relations, and extensionality on `CoendBasisAlg`.
- `Algebra.CoendBasisAlg.unit`, `Algebra.CoendBasisAlg.unit_basis`: explicit unit homomorphism
  $\eta_B^{\mathrm{basis}} : B \to A \otimes_k \mathrm{CoendBasisAlg}$ on basis vectors.
- `Algebra.CoendBasisAlg.toCoendAlg`, `Algebra.CoendBasisAlg.ofCoendAlg`,
  `Algebra.CoendBasisAlg.equivCoendAlg`, `Algebra.CoendBasisAlg.map_equivCoendAlg_comp_unit`:
  canonical $k$-algebra isomorphism `CoendBasisAlg k bA bB s₀ i₀ ≃ₐ[k] CoendAlg k A B` and unit
  compatibility $(\mathrm{id}_A \otimes \Phi) \circ \eta_B^{\mathrm{basis}} = \eta_B$.
- `Algebra.SelfBasisAlg`, `Algebra.SelfBasisAlg.equivCoendAlg`,
  `Algebra.SelfBasisAlg.map_equivCoendAlg_comp_unit`: self-algebra specialization $a(A) = a(A, A)$.
- `Algebra.CoendAlg.exists_basis_one`: existence of a `Fin (Module.finrank k A)`-indexed basis of
  any nontrivial finite-dimensional $k$-algebra $A$ whose `0`-th vector is $1_A$.

## References

* G. Militaru, *The automorphisms group and the classification of gradings of finite dimensional
  associative algebras*, arXiv:2105.12669 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace Algebra

universe u v w z₁ z₂

section Presentation

/-- Structure-constant defining relations for the basis presentation of `a(A, B)` with respect
to a finite basis `bA` of `A` (with basepoint `s₀` for `1_A`) and a basis `bB` of `B` (with
basepoint `i₀` for `1_B`). -/
inductive CoendBasisRel {k : Type u} {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ) :
    FreeAlgebra k (ι × κ) → FreeAlgebra k (ι × κ) → Prop
  /-- Structure-constant multiplicativity:
  `∑ u ∈ supp(bB.repr (bB i * bB j)), β_{i,j}^u x_{a,u} = ∑ s t, τ_{s,t}^a x_{s,i} x_{t,j}`. -/
  | mul (a : ι) (i j : κ) :
      CoendBasisRel bA bB s₀ i₀
        (∑ u ∈ (bB.repr (bB i * bB j)).support,
          bB.repr (bB i * bB j) u • FreeAlgebra.ι k (a, u))
        (∑ s : ι, ∑ t : ι,
          bA.repr (bA s * bA t) a • (FreeAlgebra.ι k (s, i) * FreeAlgebra.ι k (t, j)))
  /-- Unit normalization `x_{a, i₀} = δ_{a, s₀}`. -/
  | one (a : ι) :
      CoendBasisRel bA bB s₀ i₀
        (FreeAlgebra.ι k (a, i₀))
        (if a = s₀ then 1 else 0)

/-- Explicit generators-and-relations presentation of `a(A, B)` over bases `bA` of `A` and `bB` of
`B`. -/
abbrev CoendBasisAlg (k : Type u) {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ) :=
  RingQuot (CoendBasisRel bA bB s₀ i₀)

namespace CoendBasisAlg

section Basic

variable {k : Type u} {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
  [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Fintype ι] [DecidableEq ι]
  (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ)

/-- Coordinate generator `x_{s, i}` in `CoendBasisAlg k bA bB s₀ i₀`. -/
@[expose] def gen (s : ι) (i : κ) : CoendBasisAlg k bA bB s₀ i₀ :=
  RingQuot.mkAlgHom k (CoendBasisRel bA bB s₀ i₀) (FreeAlgebra.ι k (s, i))

/-- Multiplicativity relation in `CoendBasisAlg k bA bB s₀ i₀` expressed via the structure
constants of `bA` and `bB`. -/
theorem gen_mul_rel (a : ι) (i j : κ) :
    (∑ u ∈ (bB.repr (bB i * bB j)).support,
        bB.repr (bB i * bB j) u • gen bA bB s₀ i₀ a u) =
      ∑ s : ι, ∑ t : ι,
        bA.repr (bA s * bA t) a • (gen bA bB s₀ i₀ s i * gen bA bB s₀ i₀ t j) := by
  have h := RingQuot.mkAlgHom_rel k
    (CoendBasisRel.mul (bA := bA) (bB := bB) (s₀ := s₀) (i₀ := i₀) a i j)
  simpa only [gen, map_sum, map_smul, map_mul] using h

/-- Unit relation `x_{a, i₀} = δ_{a, s₀}` in `CoendBasisAlg k bA bB s₀ i₀`. -/
@[simp, grind =]
theorem gen_one_index (a : ι) :
    gen bA bB s₀ i₀ a i₀ = if a = s₀ then 1 else 0 := by
  have h := RingQuot.mkAlgHom_rel k
    (CoendBasisRel.one (bA := bA) (bB := bB) (s₀ := s₀) (i₀ := i₀) a)
  simpa only [gen, apply_ite (RingQuot.mkAlgHom k (CoendBasisRel bA bB s₀ i₀)), map_one,
    map_zero] using h

/-- Extensionality for `k`-algebra homomorphisms out of `CoendBasisAlg k bA bB s₀ i₀`. -/
@[ext]
theorem hom_ext {C : Type*} [Semiring C] [Algebra k C]
    {f g : CoendBasisAlg k bA bB s₀ i₀ →ₐ[k] C}
    (h : ∀ s i, f (gen bA bB s₀ i₀ s i) = g (gen bA bB s₀ i₀ s i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext p
  exact h p.1 p.2

variable {bA bB s₀ i₀}

/-- Explicit unit homomorphism `η_B : B →ₐ[k] A ⊗[k] CoendBasisAlg k bA bB s₀ i₀` defined on basis
vectors by `bB i ↦ ∑ s, bA s ⊗ₜ gen bA bB s₀ i₀ s i`. -/
noncomputable def unit (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) :
    B →ₐ[k] A ⊗[k] CoendBasisAlg k bA bB s₀ i₀ :=
  let unitLM : B →ₗ[k] A ⊗[k] CoendBasisAlg k bA bB s₀ i₀ :=
    bB.constr k fun i ↦ ∑ s : ι, bA s ⊗ₜ[k] gen bA bB s₀ i₀ s i
  AlgHom.ofLinearMap unitLM
    (by
      rw [← hbB]
      dsimp only [unitLM]
      rw [Module.Basis.constr_basis]
      simp_rw [gen_one_index]
      rw [Finset.sum_eq_single s₀]
      · simp [hbA, Algebra.TensorProduct.one_def]
      · intro s _ hs
        simp [hs]
      · intro hs
        exact absurd (Finset.mem_univ s₀) hs)
    (by
      intro x y
      conv_lhs => rw [← bB.linearCombination_repr x, ← bB.linearCombination_repr y,
        Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.linearCombination_apply,
        Finsupp.sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul]
      conv_rhs => rw [← bB.linearCombination_repr x, ← bB.linearCombination_repr y,
        Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      dsimp only [unitLM]
      rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
      conv_lhs =>
        rw [← bB.linearCombination_repr (bB i * bB j), Finsupp.linearCombination_apply,
          Finsupp.sum, map_sum]
      simp_rw [map_smul, Module.Basis.constr_basis, Finset.smul_sum, ← TensorProduct.tmul_smul]
      rw [Finset.sum_comm]
      simp_rw [← TensorProduct.tmul_sum, gen_mul_rel bA bB s₀ i₀]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
      calc
        ∑ a : ι, bA a ⊗ₜ[k]
            ∑ s : ι, ∑ t : ι,
              bA.repr (bA s * bA t) a • (gen bA bB s₀ i₀ s i * gen bA bB s₀ i₀ t j)
            = ∑ a : ι, ∑ s : ι, ∑ t : ι,
                (bA.repr (bA s * bA t) a • bA a) ⊗ₜ[k]
                  (gen bA bB s₀ i₀ s i * gen bA bB s₀ i₀ t j) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = ∑ s : ι, ∑ t : ι, ∑ a : ι,
              (bA.repr (bA s * bA t) a • bA a) ⊗ₜ[k]
                (gen bA bB s₀ i₀ s i * gen bA bB s₀ i₀ t j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        _ = ∑ s : ι, ∑ t : ι,
              (bA s * bA t) ⊗ₜ[k] (gen bA bB s₀ i₀ s i * gen bA bB s₀ i₀ t j) := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← TensorProduct.sum_tmul, bA.sum_repr]
        _ = ∑ t : ι, ∑ s : ι,
              (bA s * bA t) ⊗ₜ[k] (gen bA bB s₀ i₀ s i * gen bA bB s₀ i₀ t j) := Finset.sum_comm)

/-- Evaluation of `CoendBasisAlg.unit` on a basis element `bB i`. -/
@[simp, grind =]
theorem unit_basis (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (i : κ) :
    unit hbA hbB (bB i) = ∑ s : ι, bA s ⊗ₜ[k] gen bA bB s₀ i₀ s i := by
  change (bB.constr k fun j ↦ ∑ s : ι, bA s ⊗ₜ[k] gen bA bB s₀ i₀ s j) (bB i) = _
  exact bB.constr_basis k _ i

end Basic

section Equivalence

variable {k : Type u} {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
  [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
  [Fintype ι] [DecidableEq ι]
  (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ)

omit [FiniteDimensional k A] [DecidableEq ι] in
private lemma coord_mul_decomp (a : ι) :
    ∀ x y : A,
      bA.coord a (x * y) =
        ∑ p : ι × ι, (bA.repr (bA p.1 * bA p.2) a • bA.coord p.1) x * bA.coord p.2 y := by
  classical
  intro x y
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [← bA.sum_repr x, ← bA.sum_repr y, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  ring

/-- Canonical `k`-algebra homomorphism from the basis presentation `CoendBasisAlg` to `CoendAlg`,
mapping `x_{s, i}` to `CoendAlg.basisGen k bA bB s i`. -/
noncomputable def toCoendAlg (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) :
    CoendBasisAlg k bA bB s₀ i₀ →ₐ[k] CoendAlg k A B :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun p : ι × κ ↦ CoendAlg.basisGen k bA bB p.1 p.2), by
      classical
      intro x y hxy
      cases hxy with
      | one a =>
        simp only [FreeAlgebra.lift_ι_apply, apply_ite, map_one, map_zero, CoendAlg.basisGen_def,
          hbB, CoendAlg.gen_one_right, ← hbA, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, eq_comm]
        split_ifs <;> simp
      | mul a i j =>
        simp only [map_sum, map_smul, map_mul, FreeAlgebra.lift_ι_apply, CoendAlg.basisGen_def]
        have hLHS :
            (∑ u ∈ (bB.repr (bB i * bB j)).support,
              bB.repr (bB i * bB j) u • CoendAlg.gen k A B (bA.coord a) (bB u)) =
              CoendAlg.gen k A B (bA.coord a) (bB i * bB j) := by
          conv_rhs =>
            rw [← bB.linearCombination_repr (bB i * bB j), Finsupp.linearCombination_apply,
              Finsupp.sum]
          induction (bB.repr (bB i * bB j)).support using Finset.induction_on with
          | empty => simp
          | insert u S hu ih =>
            simp only [Finset.sum_insert hu, CoendAlg.gen_add_right, CoendAlg.gen_smul_right, ih]
        rw [hLHS]
        let e := Fintype.equivFin (ι × ι)
        have hmul := CoendAlg.gen_mul_right (B := B) (bA.coord a) (bB i) (bB j)
          (fun idx ↦ bA.repr (bA (e.symm idx).1 * bA (e.symm idx).2) a • bA.coord (e.symm idx).1)
          (fun idx ↦ bA.coord (e.symm idx).2)
          (fun x y ↦ by
            have hd := coord_mul_decomp bA a x y
            have heq :
                (∑ idx : Fin (Fintype.card (ι × ι)),
                  (bA.repr (bA (e.symm idx).1 * bA (e.symm idx).2) a •
                    bA.coord (e.symm idx).1) x * bA.coord (e.symm idx).2 y) =
                  ∑ p : ι × ι,
                    (bA.repr (bA p.1 * bA p.2) a • bA.coord p.1) x * bA.coord p.2 y :=
              Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
            exact hd.trans heq.symm)
        rw [hmul]
        have hsum :
            (∑ idx : Fin (Fintype.card (ι × ι)),
              CoendAlg.gen k A B
                (bA.repr (bA (e.symm idx).1 * bA (e.symm idx).2) a • bA.coord (e.symm idx).1)
                (bB i) *
                CoendAlg.gen k A B (bA.coord (e.symm idx).2) (bB j)) =
              ∑ p : ι × ι,
                bA.repr (bA p.1 * bA p.2) a •
                  (CoendAlg.gen k A B (bA.coord p.1) (bB i) *
                    CoendAlg.gen k A B (bA.coord p.2) (bB j)) := by
          refine Fintype.sum_equiv e.symm _ _ fun idx ↦ ?_
          simp only [CoendAlg.gen_smul_left, smul_mul_assoc]
        rw [hsum, Fintype.sum_prod_type]⟩

omit [FiniteDimensional k A] in
@[simp, grind =]
theorem toCoendAlg_gen (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (s : ι) (i : κ) :
    toCoendAlg bA bB s₀ i₀ hbA hbB (gen bA bB s₀ i₀ s i) = CoendAlg.basisGen k bA bB s i := by
  change RingQuot.liftAlgHom k _
    (RingQuot.mkAlgHom k (CoendBasisRel bA bB s₀ i₀) (FreeAlgebra.ι k (s, i))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Canonical `k`-algebra homomorphism from `CoendAlg k A B` to `CoendBasisAlg k bA bB s₀ i₀`,
induced by the universal property of `(CoendAlg k A B, η_B)`. -/
noncomputable def ofCoendAlg (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) :
    CoendAlg k A B →ₐ[k] CoendBasisAlg k bA bB s₀ i₀ :=
  CoendAlg.lift (unit hbA hbB)

@[simp, grind =]
theorem ofCoendAlg_basisGen (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (s : ι) (i : κ) :
    ofCoendAlg bA bB s₀ i₀ hbA hbB (CoendAlg.basisGen k bA bB s i) = gen bA bB s₀ i₀ s i := by
  rw [ofCoendAlg, CoendAlg.lift_basisGen, unit_basis, map_sum, LinearMap.sum_apply]
  simp only [CoendAlg.dualEvalEquiv_tmul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Canonical `k`-algebra isomorphism `CoendBasisAlg k bA bB s₀ i₀ ≃ₐ[k] CoendAlg k A B` between
the explicit structure-constant presentation and `CoendAlg k A B`. -/
noncomputable def equivCoendAlg (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) :
    CoendBasisAlg k bA bB s₀ i₀ ≃ₐ[k] CoendAlg k A B :=
  AlgEquiv.ofAlgHom (toCoendAlg bA bB s₀ i₀ hbA hbB) (ofCoendAlg bA bB s₀ i₀ hbA hbB)
    (CoendAlg.hom_ext_basis bA bB fun s i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ofCoendAlg_basisGen, toCoendAlg_gen])
    (hom_ext bA bB s₀ i₀ fun s i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toCoendAlg_gen, ofCoendAlg_basisGen])

@[simp, grind =]
theorem equivCoendAlg_apply_gen (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (s : ι) (i : κ) :
    equivCoendAlg bA bB s₀ i₀ hbA hbB (gen bA bB s₀ i₀ s i) = CoendAlg.basisGen k bA bB s i := by
  exact toCoendAlg_gen bA bB s₀ i₀ hbA hbB s i

@[simp, grind =]
theorem equivCoendAlg_symm_basisGen (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (s : ι) (i : κ) :
    (equivCoendAlg bA bB s₀ i₀ hbA hbB).symm (CoendAlg.basisGen k bA bB s i) =
      gen bA bB s₀ i₀ s i :=
  ofCoendAlg_basisGen bA bB s₀ i₀ hbA hbB s i

/-- Unit compatibility `(Id_A ⊗ equivCoendAlg) ∘ η_basis = η_B`. -/
theorem map_equivCoendAlg_comp_unit (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) :
    (Algebra.TensorProduct.map (AlgHom.id k A)
        (equivCoendAlg bA bB s₀ i₀ hbA hbB).toAlgHom).comp (unit hbA hbB) =
      CoendAlg.unit k A B := by
  apply AlgHom.toLinearMap_injective
  apply bB.ext
  intro i
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, unit_basis, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hsum : (∑ x : ι, bA x ⊗ₜ[k] equivCoendAlg bA bB s₀ i₀ hbA hbB (gen bA bB s₀ i₀ x i)) =
      ∑ x : ι, bA x ⊗ₜ[k] CoendAlg.basisGen k bA bB x i := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [equivCoendAlg_apply_gen]
  exact hsum.trans (CoendAlg.unit_basis_apply k A B bA bB i).symm

end Equivalence

end CoendBasisAlg

/-- Explicit generators-and-relations presentation of the quantum symmetry semigroup
`a(A) = a(A, A)` relative to a finite basis `bA` of `A` with `bA s₀ = 1`. -/
abbrev SelfBasisAlg (k : Type u) {A : Type v} {ι : Type z₁}
    [Field k] [Ring A] [Algebra k A] [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (s₀ : ι) :=
  CoendBasisAlg k bA bA s₀ s₀

namespace SelfBasisAlg

variable {k : Type u} {A : Type v} {ι : Type z₁}
  [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Fintype ι] [DecidableEq ι]
  (bA : Module.Basis ι k A) (s₀ : ι)

/-- Canonical `k`-algebra isomorphism `SelfBasisAlg k bA s₀ ≃ₐ[k] CoendAlg k A A`. -/
noncomputable def equivCoendAlg (hbA : bA s₀ = 1) :
    SelfBasisAlg k bA s₀ ≃ₐ[k] CoendAlg k A A :=
  CoendBasisAlg.equivCoendAlg bA bA s₀ s₀ hbA hbA

@[simp, grind =]
theorem equivCoendAlg_apply_gen (hbA : bA s₀ = 1) (s i : ι) :
    equivCoendAlg bA s₀ hbA (CoendBasisAlg.gen bA bA s₀ s₀ s i) = CoendAlg.basisGen k bA bA s i :=
  CoendBasisAlg.equivCoendAlg_apply_gen bA bA s₀ s₀ hbA hbA s i

@[simp, grind =]
theorem equivCoendAlg_symm_basisGen (hbA : bA s₀ = 1) (s i : ι) :
    (equivCoendAlg bA s₀ hbA).symm (CoendAlg.basisGen k bA bA s i) =
      CoendBasisAlg.gen bA bA s₀ s₀ s i :=
  CoendBasisAlg.equivCoendAlg_symm_basisGen bA bA s₀ s₀ hbA hbA s i

/-- Unit compatibility `(Id_A ⊗ equivCoendAlg) ∘ η_basis = η_A` for `SelfBasisAlg k bA s₀`. -/
theorem map_equivCoendAlg_comp_unit (hbA : bA s₀ = 1) :
    (Algebra.TensorProduct.map (AlgHom.id k A)
        (equivCoendAlg bA s₀ hbA).toAlgHom).comp (CoendBasisAlg.unit hbA hbA) =
      CoendAlg.unit k A A :=
  CoendBasisAlg.map_equivCoendAlg_comp_unit bA bA s₀ s₀ hbA hbA

end SelfBasisAlg

end Presentation

section BasisExistence

/-- Any nontrivial finite-dimensional algebra `A` over a field `k` has positive `k`-dimension and
admits a basis `{e₀, ..., e_{n-1}}` with `e₀ = 1_A`. -/
theorem CoendAlg.exists_basis_one (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Nontrivial A] :
    ∃ (hpos : 0 < Module.finrank k A)
      (bA : Module.Basis (Fin (Module.finrank k A)) k A), bA ⟨0, hpos⟩ = 1 := by
  classical
  have hli : LinearIndependent k (fun _ : Unit ↦ (1 : A)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg0 : g () • (1 : A) = 0 := by simpa using hg
    exact (smul_eq_zero.mp hg0).resolve_right one_ne_zero
  have hrange : Set.range (fun _ : Unit ↦ (1 : A)) = ({(1 : A)} : Set A) := by
    ext x
    simp
  have hs : LinearIndepOn k _root_.id ({(1 : A)} : Set A) := by
    rw [← hrange]
    exact hli.linearIndepOn_id
  let bExt := Module.Basis.extend hs
  let _ : Fintype (hs.extend (Set.subset_univ _)) := FiniteDimensional.fintypeBasisIndex bExt
  have hcard : Module.finrank k A = Fintype.card (hs.extend (Set.subset_univ _)) :=
    Module.finrank_eq_card_basis bExt
  let e1 : hs.extend (Set.subset_univ _) ≃ Fin (Module.finrank k A) :=
    (Fintype.equivFinOfCardEq hcard.symm)
  let x1 : hs.extend (Set.subset_univ _) := ⟨1, hs.subset_extend _ (Set.mem_singleton 1)⟩
  have hpos : 0 < Module.finrank k A := by
    rw [hcard]
    exact Fintype.card_pos_iff.mpr ⟨x1⟩
  let j0 : Fin (Module.finrank k A) := ⟨0, hpos⟩
  let e : hs.extend (Set.subset_univ _) ≃ Fin (Module.finrank k A) :=
    e1.trans (Equiv.swap (e1 x1) j0)
  refine ⟨hpos, bExt.reindex e, ?_⟩
  rw [Module.Basis.reindex_apply]
  have hesymm : e.symm j0 = x1 := by
    simp [e, Equiv.swap_apply_right]
  rw [hesymm, Module.Basis.extend_apply_self]

end BasisExistence

end Algebra
