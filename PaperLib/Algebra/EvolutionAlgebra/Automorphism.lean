module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Combinatorics.Digraph.Twin
public import Mathlib.Algebra.Lie.Abelian
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Automorphism Groups, Derivations, and Natural-Basis Rigidity of Evolution Algebras

Rigidity of natural bases, monomial automorphisms, the Elduque–Labra exact-sequence homomorphisms,
the diagonal automorphism group (functorial over commutative rings), and the diagonal/abelian
derivation Lie algebra (vanishing in characteristic `0` or `2`) for perfect finite-dimensional
evolution algebras, together with explicit descriptions for diagonal and cyclic matrix evolution
algebras.

## Main declarations

- **Natural-basis uniqueness and digraph invariance** (`EvolutionAlgebra`):
  `linearIndependent_mul_self_of_isPerfect`, `exists_perm_units_of_isNaturalBasis_of_isPerfect`,
  `existsUnique_perm_units_of_isNaturalBasis_of_isPerfect`, `structureMatrix_eq_of_monomial_basis`,
  `assocDigraphIsoOfNaturalBasis`, `nonempty_iso_assocDigraph_of_isPerfect`
- **Monomial automorphisms and the Elduque–Labra homomorphisms** (`EvolutionAlgebra`):
  `monomialAut`, `exists_unique_monomial_of_aut`, `autToPerm`, `autScale`, `aut_basis_eq`,
  `aut_structureMatrix_eq`, `autToDigraphAut`, `toPermHom_autToDigraphAut`
- **Diagonal automorphism group and root-of-unity bounds** (`EvolutionAlgebra`):
  `diagAut`, `diagAutMap`, `diagAutCongr`, `diagAutToAut`, `diagAutEquivKer`,
  `diagAutEquivKerDigraph`, `exists_odd_pow_eq_one_diagAut_of_exists_in_adj`,
  `finite_diagAut_of_exists_in_adj`, `odd_natCard_diagAut_of_exists_in_adj`,
  `subsingleton_diagAut_of_no_odd_roots`, `finite_aut_of_isPerfect`, `odd_natCard_ker_autToPerm`,
  `injective_autToPerm_of_no_odd_roots`, `injective_autToPerm_of_isStrictOrderedRing`,
  `injective_autToPerm_real`, `injective_autToPerm_rat`
- **Derivations of perfect evolution algebras** (`EvolutionAlgebra`):
  `diagDerSubmodule`, `der_apply_basis_eq_smul_of_isPerfect`, `der_diag_edge_eq_of_isPerfect`,
  `derivationLieAlgebraEquivDiagDer`, `isLieAbelian_derivationLieAlgebra_of_isPerfect`,
  `subsingleton_derivationLieAlgebra_of_isPerfect`,
  `subsingleton_derivationLieAlgebra_of_isPerfect_charZero`,
  `subsingleton_derivationLieAlgebra_of_isPerfect_charTwo`,
  `derivationLieAlgebra_eq_bot_of_isPerfect`
- **Canonical diagonal and cyclic evolution algebra automorphisms** (`EvolutionAlgebra`):
  `isPerfect_ofMatrix_diagMatrix`, `diagMatrixPermAut`, `diagMatrixAutEquivPerm`,
  `isPerfect_ofMatrix_cyclicMatrix`, `diagAutCyclicEquivRootsOfUnity`, `natCard_aut_cyclicMatrix`

## References

* Yangjiang Wei, Yi Ming Zou, *Isomorphism Classes of Idempotent Evolution Algebras*,
  arXiv:2310.12368 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace EvolutionAlgebra

/-! ### 1. Natural-basis uniqueness and digraph invariance for perfect evolution algebras -/

section NaturalBasisUniqueness
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma perm_units_unique_of_basis_eq {b : Module.Basis ι K A}
    {σ₁ σ₂ : Equiv.Perm ι} {t₁ t₂ : ι → Kˣ}
    (h₁ : ∀ i, (t₁ i : K) • b (σ₁ i) = (t₂ i : K) • b (σ₂ i)) :
    σ₁ = σ₂ ∧ t₁ = t₂ := by
  classical
  have hσ : σ₁ = σ₂ := by
    ext i; by_contra hne
    have hrepr := congrArg (fun z ↦ b.repr z (σ₁ i)) (h₁ i)
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hrepr
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hrepr
    exact (t₁ i).ne_zero hrepr
  subst hσ
  refine ⟨rfl, funext fun i ↦ Units.ext ?_⟩
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] using congrArg (fun z ↦ b.repr z (σ₁ i)) (h₁ i)

variable [Finite ι] [IsScalarTower K A A] [SMulCommClass K A A]

/-- In a finite-dimensional perfect evolution algebra over a field, the squares `b i * b i` of any
natural basis `b` are linearly independent. -/
theorem linearIndependent_mul_self_of_isPerfect (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    LinearIndependent K (fun i ↦ b i * b i) := by
  have : FiniteDimensional K A := Module.Finite.of_basis b
  have htop : NonAssocAlgebra.squareSubmodule K A = ⊤ :=
    (NonAssocAlgebra.isPerfect_iff K A).mp hperf
  have hsurj : Function.Surjective (evolutionOp b) :=
    LinearMap.range_eq_top.mp ((range_evolutionOp_eq_squareSubmodule b hb).trans htop)
  simpa [Function.comp_def, evolutionOp_basis] using b.linearIndependent.map' (evolutionOp b)
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hsurj))

/-- **Elduque–Labra uniqueness of natural bases**: any two natural bases `b, c` of a
finite-dimensional perfect evolution algebra over a field differ by a permutation of the indices
and nonzero scalar multiples. -/
theorem exists_perm_units_of_isNaturalBasis_of_isPerfect
    (b c : Module.Basis ι K A) (hb : IsNaturalBasis b) (hc : IsNaturalBasis c)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    ∃ (σ : Equiv.Perm ι) (t : ι → Kˣ), ∀ i, c i = (t i : K) • b (σ i) := by
  classical
  have := Fintype.ofFinite ι
  have hli := linearIndependent_mul_self_of_isPerfect b hb hperf
  have hcol_sub : ∀ i k j : ι, i ≠ k → b.repr (c i) j * b.repr (c k) j = 0 := fun i k j hik ↦ by
    have hmul : c i * c k = ∑ m : ι, (b.repr (c i) m * b.repr (c k) m) • (b m * b m) := by
      rw [hb.mul_eq_sum_repr]
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hnm ↦ ?_
      simp [show b.repr (c i) m = 0 by simpa [Finsupp.mem_support_iff] using hnm]
    rw [hc i k hik] at hmul
    exact Fintype.linearIndependent_iff.mp hli
      (fun m ↦ b.repr (c i) m * b.repr (c k) m) hmul.symm j
  have hex_row : ∀ i : ι, ∃ j : ι, b.repr (c i) j ≠ 0 := fun i ↦ by
    by_contra hall; push Not at hall
    exact c.ne_zero i (b.repr.injective <| Finsupp.ext fun j ↦ by simp [hall j])
  choose σ₀ hσ₀ using hex_row
  have hinj : Function.Injective σ₀ := fun i k hik ↦ by
    by_contra hne
    exact mul_ne_zero (hσ₀ i) (hik ▸ hσ₀ k) (hcol_sub i k (σ₀ i) hne)
  let σ : Equiv.Perm ι := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj)
  have hsupp : ∀ i j : ι, j ≠ σ i → b.repr (c i) j = 0 := fun i j hj ↦ by
    obtain ⟨k, rfl⟩ := σ.surjective j
    exact (mul_eq_zero.mp (hcol_sub i k (σ k) fun h ↦ hj (congrArg σ h.symm))).resolve_right
      (hσ₀ k)
  let t : ι → Kˣ := fun i ↦ Units.mk0 (b.repr (c i) (σ i)) (hσ₀ i)
  refine ⟨σ, t, fun i ↦ b.repr.injective <| Finsupp.ext fun j ↦ ?_⟩
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hj : j = σ i
  · subst hj; rw [Finsupp.single_eq_same]; exact (Units.val_mk0 (hσ₀ i)).symm
  · rw [Finsupp.single_eq_of_ne hj, hsupp i j hj]

/-- **Unique monomial transition between natural bases**: for any two natural bases `b, c` of a
finite-dimensional perfect evolution algebra over a field, there exists a unique pair
`(σ, t) : Equiv.Perm ι × (ι → Kˣ)` satisfying `∀ i, c i = (t i : K) • b (σ i)`. -/
theorem existsUnique_perm_units_of_isNaturalBasis_of_isPerfect
    (b c : Module.Basis ι K A) (hb : IsNaturalBasis b) (hc : IsNaturalBasis c)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    ∃! p : Equiv.Perm ι × (ι → Kˣ), ∀ i, c i = (p.2 i : K) • b (p.1 i) := by
  obtain ⟨σ, t, h⟩ := exists_perm_units_of_isNaturalBasis_of_isPerfect b c hb hc hperf
  refine ⟨(σ, t), h, fun ⟨σ', t'⟩ h' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := perm_units_unique_of_basis_eq (fun i ↦ (h' i).symm.trans (h i)); rfl

/-- Structure-matrix transformation under a monomial relation `c i = (t i : K) • b (σ i)` between
bases. -/
theorem structureMatrix_eq_of_monomial_basis {b c : Module.Basis ι K A}
    {σ : Equiv.Perm ι} {t : ι → Kˣ} (hc : ∀ i, c i = (t i : K) • b (σ i)) (i j : ι) :
    (t j : K) * structureMatrix c i j = (t i : K) ^ 2 * structureMatrix b (σ i) (σ j) := by
  classical
  have := Fintype.ofFinite ι
  have hsq1 : c i * c i = ((t i : K) ^ 2) • (b (σ i) * b (σ i)) := by
    rw [hc i, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  have hsq2 : c i * c i = ∑ k : ι, (structureMatrix c i k * (t k : K)) • b (σ k) := by
    rw [mul_self_eq_sum_structureMatrix c i]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k, smul_smul]
  have hrepr : b.repr (c i * c i) (σ j) = (t i : K) ^ 2 * structureMatrix b (σ i) (σ j) := by
    rw [hsq1, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, structureMatrix_apply]
  have hrepr2 : b.repr (c i * c i) (σ j) = structureMatrix c i j * (t j : K) := by
    rw [hsq2, map_sum]
    change FunLike.evalAddMonoidHom (ι →₀ K) (σ j)
      (∑ k : ι, b.repr ((structureMatrix c i k * (t k : K)) • b (σ k))) = _
    rw [map_sum, Finset.sum_eq_single j]
    · simp [Module.Basis.repr_self]
    · intro k _ hkj
      simp only [FunLike.evalAddMonoidHom_apply, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.single_eq_of_ne (σ.injective.ne hkj.symm)
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [mul_comm, ← hrepr2, hrepr]

/-- Explicit digraph isomorphism `assocDigraph c ≃r assocDigraph b` between the associated digraphs
of two natural bases `b, c` of a perfect finite-dimensional evolution algebra, induced by the
unique permutation relating `c` to `b`. -/
noncomputable def assocDigraphIsoOfNaturalBasis
    (b c : Module.Basis ι K A) (hb : IsNaturalBasis b) (hc : IsNaturalBasis c)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    (assocDigraph c).Iso (assocDigraph b) :=
  let p := (existsUnique_perm_units_of_isNaturalBasis_of_isPerfect b c hb hc hperf).choose
  have hp : ∀ i, c i = (p.2 i : K) • b (p.1 i) :=
    (existsUnique_perm_units_of_isNaturalBasis_of_isPerfect b c hb hc hperf).choose_spec.1
  { toEquiv := p.1
    map_rel_iff' := fun {i j} ↦ by
      simp only [assocDigraph_adj]
      have hmat := structureMatrix_eq_of_monomial_basis hp i j
      exact ⟨fun hbij hc0 ↦ mul_ne_zero (pow_ne_zero 2 (p.2 i).ne_zero) hbij
          (by rw [hc0, mul_zero] at hmat; exact hmat.symm),
        fun hcij hb0 ↦ mul_ne_zero (p.2 j).ne_zero hcij
          (by rw [hb0, mul_zero] at hmat; exact hmat)⟩ }

/-- The associated digraph of a finite-dimensional perfect evolution algebra is independent of the
choice of natural basis up to digraph isomorphism. -/
theorem nonempty_iso_assocDigraph_of_isPerfect
    (b c : Module.Basis ι K A) (hb : IsNaturalBasis b) (hc : IsNaturalBasis c)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    Nonempty ((assocDigraph b).Iso (assocDigraph c)) :=
  ⟨assocDigraphIsoOfNaturalBasis c b hc hb hperf⟩

end NaturalBasisUniqueness

/-! ### 2. Monomial automorphisms and the Elduque–Labra homomorphisms -/

section MonomialOfMatrix
variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The monomial non-unital algebra automorphism of `OfMatrix ω` attached to a permutation
`σ : Equiv.Perm ι` and unit scalars `t : ι → Rˣ` satisfying the monomial structure equation
`∀ x y, (t x : R) ^ 2 * ω (σ x) (σ y) = (t y : R) * ω x y`. It maps `stdBasis ω i` to
`(t i : R) • stdBasis ω (σ i)`. -/
def monomialAut (ω : Matrix ι ι R) (σ : Equiv.Perm ι) (t : ι → Rˣ)
    (h : ∀ x y : ι, (t x : R) ^ 2 * ω (σ x) (σ y) = (t y : R) * ω x y) :
    OfMatrix ω ≃ₙₐ[R] OfMatrix ω :=
  let f : OfMatrix ω → OfMatrix ω := fun x ↦
    (ofMatrixEquiv ω).symm fun j ↦ (t (σ.symm j) : R) * ofMatrixEquiv ω x (σ.symm j)
  let g : OfMatrix ω → OfMatrix ω := fun y ↦
    (ofMatrixEquiv ω).symm fun i ↦ ((t i)⁻¹ : Rˣ) * ofMatrixEquiv ω y (σ i)
  { toFun := f, invFun := g
    left_inv := fun x ↦ (ofMatrixEquiv ω).injective <| funext fun i ↦ by
      simp only [f, g, LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply, ← mul_assoc,
        Units.inv_mul, one_mul]
    right_inv := fun y ↦ (ofMatrixEquiv ω).injective <| funext fun j ↦ by
      simp only [f, g, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply, ← mul_assoc,
        Units.mul_inv, one_mul]
    map_add' := fun x y ↦ (ofMatrixEquiv ω).injective <| funext fun j ↦ by
      simp only [f, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, mul_add]
    map_smul' := fun r x ↦ (ofMatrixEquiv ω).injective <| funext fun j ↦ by
      simp only [f, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]; ring
    map_mul' := fun x y ↦ (ofMatrixEquiv ω).injective <| funext fun j ↦ by
      change (t (σ.symm j) : R) * ((x * y) (σ.symm j)) = (f x * f y) j
      rw [ofMatrix_mul_apply, ofMatrix_mul_apply, Finset.mul_sum]; symm
      rw [← Equiv.sum_comp σ (fun k ↦ ω k j * (f x k * f y k))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij := h i (σ.symm j); rw [Equiv.apply_symm_apply] at hij
      have hfx : f x (σ i) = (t i : R) * x i := by
        change (t (σ.symm (σ i)) : R) * x (σ.symm (σ i)) = _; rw [σ.symm_apply_apply]
      have hfy : f y (σ i) = (t i : R) * y i := by
        change (t (σ.symm (σ i)) : R) * y (σ.symm (σ i)) = _; rw [σ.symm_apply_apply]
      change ω (σ i) j * (f x (σ i) * f y (σ i)) = _; rw [hfx, hfy]
      linear_combination (x i * y i) * hij }

@[simp, grind =] theorem monomialAut_apply (ω : Matrix ι ι R) (σ : Equiv.Perm ι) (t : ι → Rˣ)
    (h : ∀ x y : ι, (t x : R) ^ 2 * ω (σ x) (σ y) = (t y : R) * ω x y)
    (x : OfMatrix ω) (j : ι) : monomialAut ω σ t h x j = (t (σ.symm j) : R) * x (σ.symm j) := rfl

@[simp, grind =] theorem monomialAut_symm_apply (ω : Matrix ι ι R) (σ : Equiv.Perm ι) (t : ι → Rˣ)
    (h : ∀ x y : ι, (t x : R) ^ 2 * ω (σ x) (σ y) = (t y : R) * ω x y)
    (y : OfMatrix ω) (i : ι) : (monomialAut ω σ t h).symm y i = ((t i)⁻¹ : Rˣ) * y (σ i) := rfl

@[simp, grind =] theorem monomialAut_stdBasis (ω : Matrix ι ι R) (σ : Equiv.Perm ι) (t : ι → Rˣ)
    (h : ∀ x y : ι, (t x : R) ^ 2 * ω (σ x) (σ y) = (t y : R) * ω x y) (i : ι) :
    monomialAut ω σ t h (stdBasis ω i) = (t i : R) • stdBasis ω (σ i) := by
  classical
  refine funext fun j ↦ ?_
  change (t (σ.symm j) : R) * stdBasis ω i (σ.symm j) = (t i : R) * stdBasis ω (σ i) j
  rw [stdBasis_apply, stdBasis_apply]
  by_cases hj : j = σ i
  · subst hj; simp
  · simp [hj, show σ.symm j ≠ i from fun heq ↦ hj (by rw [← heq, Equiv.apply_symm_apply])]

@[simp, grind =] theorem monomialAut_symm_stdBasis (ω : Matrix ι ι R) (σ : Equiv.Perm ι)
    (t : ι → Rˣ) (h : ∀ x y : ι, (t x : R) ^ 2 * ω (σ x) (σ y) = (t y : R) * ω x y) (i : ι) :
    (monomialAut ω σ t h).symm (stdBasis ω i) =
      (((t (σ.symm i))⁻¹ : Rˣ) : R) • stdBasis ω (σ.symm i) := by
  classical
  refine funext fun j ↦ ?_
  change ((t j)⁻¹ : Rˣ) * stdBasis ω i (σ j) =
    (((t (σ.symm i))⁻¹ : Rˣ) : R) * stdBasis ω (σ.symm i) j
  rw [stdBasis_apply, stdBasis_apply]
  by_cases hj : j = σ.symm i
  · subst hj; simp
  · simp [hj, show σ j ≠ i from fun heq ↦ hj (by rw [← heq, Equiv.symm_apply_apply])]

@[simp] theorem monomialAut_one (ω : Matrix ι ι R) :
    monomialAut ω 1 1 (fun _ _ ↦ by simp) = 1 :=
  NonUnitalAlgEquiv.ext fun x ↦ funext fun j ↦ by change ((1 : Rˣ) : R) * x j = x j; simp

/-- Composition law for monomial automorphisms of `OfMatrix ω`. -/
theorem monomialAut_mul (ω : Matrix ι ι R) (σ₁ σ₂ : Equiv.Perm ι) (t₁ t₂ : ι → Rˣ)
    (h₁ : ∀ x y : ι, (t₁ x : R) ^ 2 * ω (σ₁ x) (σ₁ y) = (t₁ y : R) * ω x y)
    (h₂ : ∀ x y : ι, (t₂ x : R) ^ 2 * ω (σ₂ x) (σ₂ y) = (t₂ y : R) * ω x y) :
    monomialAut ω σ₁ t₁ h₁ * monomialAut ω σ₂ t₂ h₂ =
      monomialAut ω (σ₁ * σ₂) (fun i ↦ t₂ i * t₁ (σ₂ i)) (fun x y ↦ by
        simp only [Equiv.Perm.mul_apply, Units.val_mul]
        linear_combination (t₂ x : R) ^ 2 * h₁ (σ₂ x) (σ₂ y) + (t₁ (σ₂ y) : R) * h₂ x y) :=
  NonUnitalAlgEquiv.ext fun x ↦ funext fun j ↦ by
    change (t₁ (σ₁.symm j) : R) * ((t₂ (σ₂.symm (σ₁.symm j)) : R) * x (σ₂.symm (σ₁.symm j))) =
      ((t₂ ((σ₁ * σ₂).symm j) : R) * (t₁ (σ₂ ((σ₁ * σ₂).symm j)) : R)) * x ((σ₁ * σ₂).symm j)
    have hsymm : (σ₁ * σ₂).symm j = σ₂.symm (σ₁.symm j) := rfl
    rw [hsymm, Equiv.apply_symm_apply]; ring

end MonomialOfMatrix

section ElduqueLabraHom
variable {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every automorphism `φ` of a finite-dimensional perfect evolution algebra over a field is
uniquely monomial with respect to any natural basis `b`. -/
theorem exists_unique_monomial_of_aut (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ : A ≃ₙₐ[K] A) :
    ∃! p : Equiv.Perm ι × (ι → Kˣ), ∀ i, φ (b i) = (p.2 i : K) • b (p.1 i) :=
  existsUnique_perm_units_of_isNaturalBasis_of_isPerfect
    b (b.map (NonAssocAlgebra.toLinearEquiv φ)) hb (hb.map φ) hperf

/-- The nonzero scalar multipliers of an automorphism `φ` along a natural basis `b` of a perfect
evolution algebra, satisfying
`φ (b i) = (autScale b hb hperf φ i : K) • b (autToPerm b hb hperf φ i)`. -/
noncomputable def autScale (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ : A ≃ₙₐ[K] A) : ι → Kˣ :=
  (exists_unique_monomial_of_aut b hb hperf φ).choose.2

/-- **Elduque–Labra permutation homomorphism**: the canonical group homomorphism sending each
automorphism of a finite-dimensional perfect evolution algebra to the permutation it induces on a
natural basis `b`. -/
noncomputable def autToPerm (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) : (A ≃ₙₐ[K] A) →* Equiv.Perm ι where
  toFun φ := (exists_unique_monomial_of_aut b hb hperf φ).choose.1
  map_one' := (congrArg Prod.fst <|
    (exists_unique_monomial_of_aut b hb hperf 1).choose_spec.2 (1, 1) fun _ ↦ by simp).symm
  map_mul' φ ψ := by
    let σφ := (exists_unique_monomial_of_aut b hb hperf φ).choose.1
    let σψ := (exists_unique_monomial_of_aut b hb hperf ψ).choose.1
    have hφ : ∀ i, φ (b i) = (autScale b hb hperf φ i : K) • b (σφ i) :=
      (exists_unique_monomial_of_aut b hb hperf φ).choose_spec.1
    have hψ : ∀ i, ψ (b i) = (autScale b hb hperf ψ i : K) • b (σψ i) :=
      (exists_unique_monomial_of_aut b hb hperf ψ).choose_spec.1
    exact (congrArg Prod.fst <| (exists_unique_monomial_of_aut b hb hperf (φ * ψ)).choose_spec.2
      (σφ * σψ, fun i ↦ autScale b hb hperf ψ i * autScale b hb hperf φ (σψ i)) fun i ↦ by
        rw [NonUnitalAlgEquiv.mul_apply, hψ i, map_smul, hφ (σψ i), smul_smul, Units.val_mul,
          Equiv.Perm.mul_apply]).symm

@[grind =] theorem aut_basis_eq (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ : A ≃ₙₐ[K] A) (i : ι) :
    φ (b i) = (autScale b hb hperf φ i : K) • b (autToPerm b hb hperf φ i) :=
  (exists_unique_monomial_of_aut b hb hperf φ).choose_spec.1 i

/-- Uniqueness characterization of `(autToPerm b hb hperf φ, autScale b hb hperf φ)`. -/
theorem eq_autToPerm_and_autScale_of_basis_eq {b : Module.Basis ι K A} {hb : IsNaturalBasis b}
    {hperf : NonAssocAlgebra.IsPerfect K A} {φ : A ≃ₙₐ[K] A}
    {σ : Equiv.Perm ι} {t : ι → Kˣ} (h : ∀ i, φ (b i) = (t i : K) • b (σ i)) :
    autToPerm b hb hperf φ = σ ∧ autScale b hb hperf φ = t := by
  have heq := (exists_unique_monomial_of_aut b hb hperf φ).choose_spec.2 (σ, t) h
  exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩

@[simp] theorem autScale_one (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) : autScale b hb hperf 1 = 1 :=
  (eq_autToPerm_and_autScale_of_basis_eq (σ := 1) (t := 1) fun _ ↦ by simp).2

/-- Twisted 1-cocycle law for `autScale` under composition of automorphisms. -/
theorem autScale_mul (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ ψ : A ≃ₙₐ[K] A) (i : ι) :
    autScale b hb hperf (φ * ψ) i =
      autScale b hb hperf ψ i * autScale b hb hperf φ (autToPerm b hb hperf ψ i) :=
  congrFun (eq_autToPerm_and_autScale_of_basis_eq (b := b) (hb := hb) (hperf := hperf) (φ := φ * ψ)
    (σ := autToPerm b hb hperf φ * autToPerm b hb hperf ψ)
    (t := fun j ↦ autScale b hb hperf ψ j * autScale b hb hperf φ (autToPerm b hb hperf ψ j))
    fun j ↦ by
      rw [NonUnitalAlgEquiv.mul_apply, aut_basis_eq b hb hperf ψ j, map_smul,
        aut_basis_eq b hb hperf φ, smul_smul, Units.val_mul, Equiv.Perm.mul_apply]).2 i

/-- **Monomial automorphism equation** for a perfect evolution algebra: if `φ` has permutation
`σ = autToPerm b hb hperf φ` and scalars `t = autScale b hb hperf φ`, then
`t x ^ 2 * ω (σ x) (σ y) = t y * ω x y` for all `x, y : ι`. -/
theorem aut_structureMatrix_eq (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ : A ≃ₙₐ[K] A) (x y : ι) :
    (autScale b hb hperf φ x : K) ^ 2 *
        structureMatrix b (autToPerm b hb hperf φ x) (autToPerm b hb hperf φ y) =
      (autScale b hb hperf φ y : K) * structureMatrix b x y := by
  let c : Module.Basis ι K A := b.map (NonAssocAlgebra.toLinearEquiv φ)
  have hc_mat : structureMatrix c x y = structureMatrix b x y := by
    simp only [structureMatrix_apply, c, Module.Basis.map_apply,
      NonAssocAlgebra.toLinearEquiv_apply, ← map_mul φ, Module.Basis.map_repr,
      LinearEquiv.trans_apply, NonAssocAlgebra.toLinearEquiv_symm_apply,
      NonUnitalAlgEquiv.symm_apply_apply]
  have hmon := structureMatrix_eq_of_monomial_basis (b := b) (c := c)
    (fun i ↦ aut_basis_eq b hb hperf φ i) x y
  rw [hc_mat] at hmon; exact hmon.symm

/-- **Elduque–Labra digraph automorphism homomorphism**: every automorphism of a perfect
finite-dimensional evolution algebra acts on the natural basis indices as an automorphism of
`assocDigraph b`. -/
noncomputable def autToDigraphAut (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    (A ≃ₙₐ[K] A) →* ((assocDigraph b).Iso (assocDigraph b)) where
  toFun φ :=
    { toEquiv := autToPerm b hb hperf φ
      map_rel_iff' := fun {x y} ↦ by
        simp only [assocDigraph_adj]
        have hmat := aut_structureMatrix_eq b hb hperf φ x y
        exact ⟨fun hσxy hxy0 ↦ mul_ne_zero (pow_ne_zero 2 (autScale b hb hperf φ x).ne_zero) hσxy
            (by rw [hxy0, mul_zero] at hmat; exact hmat),
          fun hxy hσ0 ↦ mul_ne_zero (autScale b hb hperf φ y).ne_zero hxy
            (by rw [hσ0, mul_zero] at hmat; exact hmat.symm)⟩ }
  map_one' := RelIso.ext fun i ↦ by change (autToPerm b hb hperf 1) i = i; simp
  map_mul' φ ψ := RelIso.ext fun i ↦ by
    change (autToPerm b hb hperf (φ * ψ)) i =
      (autToPerm b hb hperf φ) ((autToPerm b hb hperf ψ) i)
    rw [map_mul, Equiv.Perm.mul_apply]

@[simp, grind =] theorem autToDigraphAut_apply (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ : A ≃ₙₐ[K] A) (i : ι) :
    autToDigraphAut b hb hperf φ i = autToPerm b hb hperf φ i := rfl

@[simp] theorem toPermHom_autToDigraphAut (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ : A ≃ₙₐ[K] A) :
    Digraph.Iso.toPermHom (assocDigraph b) (autToDigraphAut b hb hperf φ) =
      autToPerm b hb hperf φ := rfl

end ElduqueLabraHom

/-! ### 3. Diagonal automorphism group, root-of-unity bounds, and finiteness of `Aut(A)` -/

section DiagAutGeneral
variable {ι : Type*} (D : Digraph ι) (R : Type*) [CommMonoid R]

/-- The diagonal automorphism subgroup `diagAut D R ≤ (ι → Rˣ)` of a digraph `D` over a
commutative monoid (in particular any commutative ring or field) `R`, consisting of unit tuples
`t : ι → Rˣ` satisfying `t y = t x ^ 2` along every arc `D.Adj x y`. -/
def diagAut : Subgroup (ι → Rˣ) where
  carrier := {t | ∀ x y, D.Adj x y → t y = t x ^ 2}
  one_mem' _ _ _ := by simp
  mul_mem' {s t} hs ht x y hxy := by simp only [Pi.mul_apply]; rw [hs x y hxy, ht x y hxy, mul_pow]
  inv_mem' {t} ht x y hxy := by simp only [Pi.inv_apply]; rw [ht x y hxy, inv_pow]

theorem diagAut_def : (diagAut D R : Set (ι → Rˣ)) = {t | ∀ x y, D.Adj x y → t y = t x ^ 2} := rfl

variable {D R} in
@[simp, grind =] theorem mem_diagAut_iff {t : ι → Rˣ} :
    t ∈ diagAut D R ↔ ∀ x y, D.Adj x y → t y = t x ^ 2 := Iff.rfl

/-- Functoriality of the diagonal automorphism group functor `R ↦ diagAut D R` along any
multiplicative monoid homomorphism (in particular any ring or `K`-algebra homomorphism)
`f : R →* S`. -/
def diagAutMap {S : Type*} [CommMonoid S] (f : R →* S) : diagAut D R →* diagAut D S where
  toFun t := ⟨fun i ↦ Units.map f
      (t.val i), fun x y hxy ↦ by dsimp only; rw [t.property x y hxy, map_pow]⟩
  map_one' := Subtype.ext <| funext fun _ ↦ by simp
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ by simp

@[simp, grind =] theorem diagAutMap_apply {S : Type*} [CommMonoid S] (f : R →* S)
    (t : diagAut D R) (i : ι) : (diagAutMap D R f t).val i = Units.map f (t.val i) := rfl

/-- Transport of `diagAut` along a digraph isomorphism `φ : D₁.Iso D₂`. -/
def diagAutCongr {ι₁ ι₂ : Type*} {D₁ : Digraph ι₁} {D₂ : Digraph ι₂} (φ : D₁.Iso D₂) :
    diagAut D₁ R ≃* diagAut D₂ R where
  toFun t := ⟨fun y ↦ t.val (φ.symm y), fun x y hxy ↦ t.property _ _ <| by
    simpa [φ.apply_symm_apply] using φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hxy)⟩
  invFun s := ⟨fun x ↦ s.val (φ x), fun x y hxy ↦ s.property (φ x) (φ y) (φ.map_rel_iff.mpr hxy)⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ rfl

@[simp, grind =] theorem diagAutCongr_apply {ι₁ ι₂ : Type*} {D₁ : Digraph ι₁} {D₂ : Digraph ι₂}
    (φ : D₁.Iso D₂) (t : diagAut D₁ R) (y : ι₂) : (diagAutCongr R φ t).val y =
        t.val (φ.symm y) := rfl

@[simp, grind =] theorem diagAutCongr_symm_apply {ι₁ ι₂ : Type*} {D₁ : Digraph ι₁}
    {D₂ : Digraph ι₂} (φ : D₁.Iso D₂) (s : diagAut D₂ R) (x : ι₁) :
    ((diagAutCongr R φ).symm s).val x = s.val (φ x) := rfl

end DiagAutGeneral

section DiagAutEquivKer
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Membership in `diagAut (assocDigraph b) K` yields the identity-permutation monomial equation
for `structureMatrix b`. -/
theorem monomial_eq_of_mem_diagAut (b : Module.Basis ι K A) (t : diagAut (assocDigraph b) K)
    (x y : ι) :
    (t.val x : K) ^ 2 * structureMatrix b ((1 : Equiv.Perm ι) x) ((1 : Equiv.Perm ι) y) =
      (t.val y : K) * structureMatrix b x y := by
  simp only [Equiv.Perm.one_apply]
  by_cases hxy : structureMatrix b x y = 0
  · rw [hxy, mul_zero, mul_zero]
  · rw [t.property x y hxy, Units.val_pow_eq_pow_val]

variable [Finite ι] [IsScalarTower K A A] [SMulCommClass K A A]

/-- Diagonal automorphism of `A` attached to `t : diagAut (assocDigraph b) K`, mapping each natural
basis vector `b i` to `(t.1 i : K) • b i`. -/
noncomputable def diagAutToAut (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (t : diagAut (assocDigraph b) K) : A ≃ₙₐ[K] A :=
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := equivOfMatrix b hb
  e.trans ((monomialAut (structureMatrix b) 1 t.val (monomial_eq_of_mem_diagAut b t)).trans e.symm)

@[simp, grind =] theorem diagAutToAut_basis (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (t : diagAut (assocDigraph b) K) (i : ι) :
    diagAutToAut b hb t (b i) = (t.val i : K) • b i := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := equivOfMatrix b hb
  have happ : e (diagAutToAut b hb t (b i)) = e ((t.val i : K) • b i) := by
    change e (e.symm ((monomialAut (structureMatrix b) 1 t.val
      (monomial_eq_of_mem_diagAut b t)) (e (b i)))) = _
    rw [e.apply_symm_apply, map_smul, equivOfMatrix_basis, monomialAut_stdBasis,
      Equiv.Perm.one_apply]
  exact e.injective happ

/-- **Kernel of the Elduque–Labra homomorphism**: the diagonal automorphism group
`diagAut (assocDigraph b) K` is canonically isomorphic to `(autToPerm b hb hperf).ker`. -/
noncomputable def diagAutEquivKer (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    diagAut (assocDigraph b) K ≃* (autToPerm b hb hperf).ker :=
  let inv : (autToPerm b hb hperf).ker → diagAut (assocDigraph b) K := fun φ ↦
    ⟨autScale b hb hperf φ.val, fun x y hxy ↦ Units.ext <| by
      have hmat := aut_structureMatrix_eq b hb hperf φ.val x y
      rw [show autToPerm b hb hperf φ.val =
          1 from φ.property, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
        ← Units.val_pow_eq_pow_val] at hmat
      exact mul_right_cancel₀ hxy hmat.symm⟩
  { toFun := fun t ↦ ⟨diagAutToAut b hb t, (eq_autToPerm_and_autScale_of_basis_eq (hb := hb)
      (hperf := hperf) (σ := 1) (t := t.val) fun i ↦ by simp [diagAutToAut_basis]).1⟩
    invFun := inv
    left_inv := fun t ↦ Subtype.ext <| (eq_autToPerm_and_autScale_of_basis_eq (hb := hb)
      (hperf := hperf) (φ := diagAutToAut b hb t) (σ := 1) (t := t.val)
      fun i ↦ by simp [diagAutToAut_basis]).2
    right_inv := fun φ ↦ Subtype.ext <| NonUnitalAlgEquiv.ext fun x ↦ LinearMap.congr_fun
      (f := (NonAssocAlgebra.toLinearEquiv (diagAutToAut b hb (inv φ))).toLinearMap)
      (g := (NonAssocAlgebra.toLinearEquiv φ.val).toLinearMap) (b.ext fun i ↦ by
        change diagAutToAut b hb (inv φ) (b i) = φ.val (b i)
        rw [diagAutToAut_basis, aut_basis_eq b hb hperf φ.val i,
          show autToPerm b hb hperf φ.val = 1 from φ.property, Equiv.Perm.one_apply]) x
    map_mul' := fun s t ↦ Subtype.ext <| NonUnitalAlgEquiv.ext fun x ↦ LinearMap.congr_fun
      (f := (NonAssocAlgebra.toLinearEquiv (diagAutToAut b hb (s * t))).toLinearMap)
      (g := (NonAssocAlgebra.toLinearEquiv (diagAutToAut b hb s * diagAutToAut b hb t)).toLinearMap)
      (b.ext fun i ↦ by
        change diagAutToAut b hb (s * t) (b i) = diagAutToAut b hb s (diagAutToAut b hb t (b i))
        rw [diagAutToAut_basis, diagAutToAut_basis, map_smul, diagAutToAut_basis, smul_smul,
          Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, mul_comm]) x }

@[simp, grind =] theorem diagAutEquivKer_symm_coe (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (φ : (autToPerm b hb hperf).ker) :
    ((diagAutEquivKer b hb hperf).symm φ).val = autScale b hb hperf φ.val := rfl

@[simp, grind =] theorem diagAutEquivKer_basis (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (t : diagAut (assocDigraph b) K) (i : ι) :
    (diagAutEquivKer b hb hperf t).val (b i) = (t.val i : K) • b i := diagAutToAut_basis b hb t i

/-- Canonical isomorphism between `diagAut (assocDigraph b) K` and the kernel of
`autToDigraphAut b hb hperf`. -/
noncomputable def diagAutEquivKerDigraph (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    diagAut (assocDigraph b) K ≃* (autToDigraphAut b hb hperf).ker :=
  (diagAutEquivKer b hb hperf).trans <| MulEquiv.subgroupCongr <| by
    ext φ; simp only [MonoidHom.mem_ker]
    exact ⟨fun h ↦ Digraph.Iso.injective_toPermHom (assocDigraph b)
        (by rw [toPermHom_autToDigraphAut, h, map_one]),
      fun h ↦ by rw [← toPermHom_autToDigraphAut, h, map_one]⟩

end DiagAutEquivKer

section DiagAutBounds
variable {ι : Type*} [Finite ι] {D : Digraph ι} (K : Type*) [Field K]

private lemma odd_prod_finset {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, Odd (f a)) : Odd (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma odd_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : Odd (2 ^ k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  exact ⟨2 ^ m - 1, by omega⟩

/-- **Universal odd-exponent root-of-unity bound**: on any finite digraph `D` in which every vertex
has in-degree at least `1`, there is an odd integer `M` (namely `∏ k ∈ Icc 1 |ι|, (2^k - 1)`) such
that `(t.1 x) ^ M = 1` for every `t ∈ diagAut D K` and every vertex `x : ι`. -/
theorem exists_odd_pow_eq_one_diagAut_of_exists_in_adj (hin : ∀ x : ι, ∃ y : ι, D.Adj y x) :
    ∃ M : ℕ, Odd M ∧ ∀ (t : diagAut D K) (x : ι), (t.val x) ^ M = 1 := by
  have := Fintype.ofFinite ι
  let M : ℕ := ∏ k ∈ Finset.Icc 1 (Fintype.card ι), (2 ^ k - 1)
  refine ⟨M, odd_prod_finset _ _ fun k hk ↦ odd_two_pow_sub_one (Finset.mem_Icc.mp hk).1,
    fun t x ↦ ?_⟩
  choose pred hpred using hin
  have hstep : ∀ (n : ℕ) (v : ι), t.val v = (t.val (pred^[n] v)) ^ (2 ^ n) := fun n ↦ by
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [ih v, Function.iterate_succ_apply', t.property (pred (pred^[n] v)) (pred^[n] v) (hpred _),
        ← pow_mul, mul_comm 2 (2 ^ n), ← pow_succ]
  obtain ⟨i, j, hij, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card ι + 1) ↦ pred^[i.val] x) (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hseq.symm
      (Nat.lt_of_le_of_ne (le_of_not_gt hlt) fun heq ↦ hij (Fin.ext heq.symm))
  let k : ℕ := j.val - i.val
  have hk_mem : k ∈ Finset.Icc 1 (Fintype.card ι) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let y : ι := pred^[i.val] x
  have hy_cycle : pred^[k] y = y := by
    dsimp [y]; rw [← Function.iterate_add_apply, show k + i.val = j.val by omega]; exact hseq.symm
  have hy_pow : (t.val y) ^ (2 ^ k - 1) = 1 := by
    have h := hstep k y; rw [hy_cycle] at h
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    apply mul_left_cancel (a := t.val y)
    rw [mul_one, ← pow_succ', show 2 ^ k - 1 + 1 = 2 ^ k by omega]; exact h.symm
  have hx_pow : (t.val x) ^ (2 ^ k - 1) = 1 := by
    rw [hstep i.val x, ← pow_mul, mul_comm (2 ^ i.val), pow_mul, hy_pow, one_pow]
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun m ↦ 2 ^ m - 1) hk_mem
  dsimp only [M]; rw [hq, pow_mul, hx_pow, one_pow]

/-- If every vertex of a finite digraph `D` has at least one incoming arc, then `diagAut D K` is
finite over any field `K`. -/
theorem finite_diagAut_of_exists_in_adj (hin : ∀ x : ι, ∃ y : ι, D.Adj y x) :
    Finite (diagAut D K) := by
  obtain ⟨M, hOdd, hM⟩ := exists_odd_pow_eq_one_diagAut_of_exists_in_adj K hin
  have : NeZero M := ⟨hOdd.pos.ne'⟩
  refine Finite.of_injective (β := ι → rootsOfUnity M K)
    (fun t x ↦ ⟨t.val x, (mem_rootsOfUnity M (t.val x)).mpr (hM t x)⟩)
    fun s t hst ↦ Subtype.ext <| funext fun x ↦ by simpa using congrFun hst x

/-- **Elduque–Labra odd-order theorem for diagonal automorphisms**: if every vertex of a finite
digraph `D` has in-degree at least `1`, then `Nat.card (diagAut D K)` is odd. -/
theorem odd_natCard_diagAut_of_exists_in_adj (hin : ∀ x : ι, ∃ y : ι, D.Adj y x) :
    Odd (Nat.card (diagAut D K)) := by
  have : Finite (diagAut D K) := finite_diagAut_of_exists_in_adj K hin
  obtain ⟨M, hOddM, hM⟩ := exists_odd_pow_eq_one_diagAut_of_exists_in_adj K hin
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; intro hdvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := diagAut D K) 2 hdvd
  have htM : t ^ M = 1 := Subtype.ext <| funext fun x ↦ hM t x
  exact (Nat.not_even_iff_odd.mpr hOddM)
    (even_iff_two_dvd.mpr (ht ▸ orderOf_dvd_of_pow_eq_one htM))

variable {K} in
/-- If `Kˣ` contains no nontrivial roots of unity of odd order, and every vertex of `D` has
in-degree at least `1`, then `diagAut D K` is trivial (`Subsingleton`). -/
theorem subsingleton_diagAut_of_no_odd_roots (hin : ∀ x : ι, ∃ y : ι, D.Adj y x)
    (hodd : ∀ (ζ : Kˣ) (m : ℕ), Odd m → ζ ^ m = 1 → ζ = 1) :
    Subsingleton (diagAut D K) := by
  obtain ⟨M, hOddM, hM⟩ := exists_odd_pow_eq_one_diagAut_of_exists_in_adj K hin
  exact ⟨fun s t ↦ Subtype.ext <| funext fun x ↦ by
    rw [hodd (s.val x) M hOddM (hM s x), hodd (t.val x) M hOddM (hM t x)]⟩

end DiagAutBounds

section PerfectAutCorollaries
variable {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Elduque–Labra finiteness theorem**: the automorphism group `A ≃ₙₐ[K] A` of any
finite-dimensional perfect evolution algebra over a field is finite. -/
theorem finite_aut_of_isPerfect (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) : Finite (A ≃ₙₐ[K] A) := by
  rw [(autToPerm b hb hperf).finite_iff_finite_ker_range]
  have : Finite (diagAut (assocDigraph b) K) :=
    finite_diagAut_of_exists_in_adj K (IsPerfect.exists_in_adj b hb hperf)
  exact ⟨Finite.of_equiv _ (diagAutEquivKer b hb hperf).toEquiv, inferInstance⟩

/-- The kernel `(autToPerm b hb hperf).ker` (the diagonal automorphism subgroup) of a
finite-dimensional perfect evolution algebra has odd order. -/
theorem odd_natCard_ker_autToPerm (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) : Odd (Nat.card (autToPerm b hb hperf).ker) := by
  rw [← Nat.card_congr (diagAutEquivKer b hb hperf).toEquiv]
  exact odd_natCard_diagAut_of_exists_in_adj K (IsPerfect.exists_in_adj b hb hperf)

/-- Over any field `K` containing no nontrivial odd-order roots of unity, the Elduque–Labra
homomorphism `autToPerm b hb hperf : (A ≃ₙₐ[K] A) →* Equiv.Perm ι` is injective. -/
theorem injective_autToPerm_of_no_odd_roots (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A)
    (hodd : ∀ (ζ : Kˣ) (m : ℕ), Odd m → ζ ^ m = 1 → ζ = 1) :
    Function.Injective (autToPerm b hb hperf) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  have : Subsingleton (diagAut (assocDigraph b) K) :=
    subsingleton_diagAut_of_no_odd_roots (IsPerfect.exists_in_adj b hb hperf) hodd
  have : Subsingleton (autToPerm b hb hperf).ker :=
    (diagAutEquivKer b hb hperf).toEquiv.symm.subsingleton
  exact fun φ hφ ↦ congrArg Subtype.val (Subsingleton.elim (⟨φ, hφ⟩ : (autToPerm b hb hperf).ker) 1)

/-- Over any linearly ordered field `K`, `autToPerm b hb hperf` is injective (since `1` is the
only odd root of unity in an ordered field). -/
theorem injective_autToPerm_of_isStrictOrderedRing [LinearOrder K] [IsStrictOrderedRing K]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    Function.Injective (autToPerm b hb hperf) := by
  refine injective_autToPerm_of_no_odd_roots b hb hperf fun ζ m hm hζ ↦ Units.ext ?_
  have hval : (ζ : K) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
  exact ((pow_eq_one_iff_of_ne_zero hm.pos.ne').mp hval).resolve_right fun h ↦
    (Nat.not_even_iff_odd.mpr hm) h.2

end PerfectAutCorollaries

section OrderedFieldSpecializations
variable {ι A : Type*} [Finite ι] [NonUnitalNonAssocRing A]

/-- Over `ℝ`, the Elduque–Labra homomorphism `autToPerm` of any finite-dimensional perfect
evolution algebra is injective. -/
theorem injective_autToPerm_real [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (b : Module.Basis ι ℝ A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect ℝ A) :
    Function.Injective (autToPerm b hb hperf) :=
  injective_autToPerm_of_isStrictOrderedRing b hb hperf

/-- Over `ℚ`, the Elduque–Labra homomorphism `autToPerm` of any finite-dimensional perfect
evolution algebra is injective. -/
theorem injective_autToPerm_rat [Module ℚ A] [IsScalarTower ℚ A A] [SMulCommClass ℚ A A]
    (b : Module.Basis ι ℚ A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect ℚ A) :
    Function.Injective (autToPerm b hb hperf) :=
  injective_autToPerm_of_isStrictOrderedRing b hb hperf

end OrderedFieldSpecializations

/-! ### 4. Derivations of finite-dimensional perfect evolution algebras -/

section PerfectDerivations
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `R`-submodule of diagonal derivation weights `d : ι → R` attached to a digraph `D`,
satisfying `d y = 2 * d x` along every arc `D.Adj x y`. -/
def diagDerSubmodule {ι : Type*} (D : Digraph ι) (R : Type*) [CommRing R] :
    Submodule R (ι → R) where
  carrier := {d | ∀ x y, D.Adj x y → d y = 2 * d x}
  add_mem' {d₁ d₂} h₁ h₂ x y hxy := by simp only [Pi.add_apply]; rw [h₁ x y hxy, h₂ x y hxy]; ring
  zero_mem' _ _ _ := by simp
  smul_mem' r {d} hd x y hxy := by simp only [Pi.smul_apply, smul_eq_mul]; rw [hd x y hxy]; ring

@[simp, grind =] theorem mem_diagDerSubmodule_iff {ι R : Type*} [CommRing R] {D : Digraph ι}
    {d : ι → R} : d ∈ diagDerSubmodule D R ↔ ∀ x y, D.Adj x y → d y = 2 * d x := Iff.rfl

variable {ι K A : Type*} [Field K] [Finite ι] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma der_repr_offDiag_eq_zero (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (D : TauCeti.derivationLieAlgebra K A)
    {i j : ι} (hij : i ≠ j) : b.repr ((D : Module.End K A) (b i)) j = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hli := linearIndependent_mul_self_of_isPerfect b hb hperf
  have hleib := TauCeti.derivationLieAlgebra.leibniz D (b i) (b j)
  rw [hb i j hij, map_zero] at hleib
  have hmul1 : (D : Module.End K A) (b i) * b j =
      (b.repr ((D : Module.End K A) (b i)) j) • (b j * b j) := by
    rw [hb.mul_eq_sum_repr]
    by_cases hj : j ∈ (b.repr ((D : Module.End K A) (b i))).support
    · rw [Finset.sum_eq_single j
        (fun m _ hmj ↦ by rw [b.repr_self, Finsupp.single_eq_of_ne hmj, mul_zero, zero_smul])
        (fun hnj ↦ (hnj hj).elim)]
      simp [b.repr_self]
    · rw [Finset.sum_eq_zero fun m hm ↦ by
        have hmj : m ≠ j := fun h ↦ hj (h ▸ hm)
        rw [b.repr_self, Finsupp.single_eq_of_ne hmj, mul_zero, zero_smul]]
      have h0 : b.repr ((D : Module.End K A) (b i)) j = 0 := by
        simpa [Finsupp.mem_support_iff] using hj
      rw [h0, zero_smul]
  have hmul2 : b i * (D : Module.End K A) (b j) =
      (b.repr ((D : Module.End K A) (b j)) i) • (b i * b i) := by
    rw [hb.comm, hb.mul_eq_sum_repr]
    by_cases hi : i ∈ (b.repr ((D : Module.End K A) (b j))).support
    · rw [Finset.sum_eq_single i
        (fun m _ hmi ↦ by rw [b.repr_self, Finsupp.single_eq_of_ne hmi, mul_zero, zero_smul])
        (fun hni ↦ (hni hi).elim)]
      simp [b.repr_self]
    · rw [Finset.sum_eq_zero fun m hm ↦ by
        have hmi : m ≠ i := fun h ↦ hi (h ▸ hm)
        rw [b.repr_self, Finsupp.single_eq_of_ne hmi, mul_zero, zero_smul]]
      have h0 : b.repr ((D : Module.End K A) (b j)) i = 0 := by
        simpa [Finsupp.mem_support_iff] using hi
      rw [h0, zero_smul]
  rw [hmul1, hmul2] at hleib
  let f : ι → K := fun m ↦
    if m = j then b.repr ((D : Module.End K A) (b i)) j
    else if m = i then b.repr ((D : Module.End K A) (b j)) i else 0
  have hsum : ∑ m : ι, f m • (b m * b m) = 0 := by
    have hpair : ({j, i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair (fun m _ hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [f, hm.1, hm.2]), Finset.sum_pair hij.symm]
    simpa [f, hij, hij.symm] using hleib.symm
  simpa [f] using Fintype.linearIndependent_iff.mp hli f hsum j

/-- Every derivation `D` of a finite-dimensional perfect evolution algebra acts diagonally on any
natural basis `b`. -/
theorem der_apply_basis_eq_smul_of_isPerfect (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (D : TauCeti.derivationLieAlgebra K A) (i : ι) :
    (D : Module.End K A) (b i) = (b.repr ((D : Module.End K A) (b i)) i) • b i := by
  classical
  have := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr ((D : Module.End K A) (b i))]
  exact Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [der_repr_offDiag_eq_zero b hb hperf D hji.symm, zero_smul])
    (fun hni ↦ (hni (Finset.mem_univ i)).elim)

/-- Along every arc `x → y` in `assocDigraph b` of a finite-dimensional perfect evolution algebra,
the diagonal eigenvalues of any derivation `D` satisfy `d_y = 2 * d_x`. -/
theorem der_diag_edge_eq_of_isPerfect (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (D : TauCeti.derivationLieAlgebra K A)
    {x y : ι} (hxy : (assocDigraph b).Adj x y) :
    b.repr ((D : Module.End K A) (b y)) y = 2 * b.repr ((D : Module.End K A) (b x)) x := by
  classical
  have := Fintype.ofFinite ι
  let d : ι → K := fun i ↦ b.repr ((D : Module.End K A) (b i)) i
  have hlhs : b.repr ((D : Module.End K A) (b x * b x)) y = d y * structureMatrix b x y := by
    have hsum_apply : ∀ (s : Finset ι) (f : ι → (ι →₀ K)),
        (∑ m ∈ s, f m) y = ∑ m ∈ s, f m y := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [mul_self_eq_sum_structureMatrix b x, map_sum, map_sum, hsum_apply]
    rw [Finset.sum_eq_single y (fun m _ hmy ↦ by
        rw [map_smul, der_apply_basis_eq_smul_of_isPerfect b hb hperf D m, map_smul, map_smul,
          b.repr_self, smul_apply, smul_apply, Finsupp.single_eq_of_ne hmy.symm,
          smul_zero, smul_zero])
      (fun hny ↦ (hny (Finset.mem_univ y)).elim)]
    rw [map_smul, der_apply_basis_eq_smul_of_isPerfect b hb hperf D y, map_smul, map_smul,
      b.repr_self, smul_apply, smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have hrhs : b.repr ((D : Module.End K A) (b x) * b x + b x * (D : Module.End K A) (b x)) y =
      (2 * d x) * structureMatrix b x y := by
    rw [der_apply_basis_eq_smul_of_isPerfect b hb hperf D x, smul_mul_assoc, mul_smul_comm,
      ← two_smul K, smul_smul, map_smul, smul_apply, smul_eq_mul, ← structureMatrix_apply]
  have heq : d y * structureMatrix b x y = (2 * d x) * structureMatrix b x y := by
    rw [← hlhs, ← hrhs, TauCeti.derivationLieAlgebra.leibniz D (b x) (b x)]
  exact mul_right_cancel₀ ((assocDigraph_adj b x y).mp hxy) heq

/-- **Graph determination of derivations of perfect evolution algebras**: for any finite-dimensional
perfect evolution algebra `A` over a field `K` (of arbitrary characteristic), `Der(A)` is
`K`-linearly isomorphic to the graph-determined subspace `diagDerSubmodule (assocDigraph b) K`. -/
noncomputable def derivationLieAlgebraEquivDiagDer (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    TauCeti.derivationLieAlgebra K A ≃ₗ[K] diagDerSubmodule (assocDigraph b) K where
  toFun D :=
    ⟨fun i ↦ b.repr ((D : Module.End K A) (b i)) i,
      fun _ _ hxy ↦ der_diag_edge_eq_of_isPerfect b hb hperf D hxy⟩
  map_add' D₁ D₂ := Subtype.ext <| funext fun i ↦ by simp
  map_smul' r D := Subtype.ext <| funext fun i ↦ by simp
  invFun d :=
    ⟨b.constr K fun i ↦ d.val i • b i, TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by
      classical
      have := Fintype.ofFinite ι
      let L : Module.End K A := b.constr K fun m ↦ d.val m • b m
      have hbasis (i j : ι) : L (b i * b j) = L (b i) * b j + b i * L (b j) := by
        by_cases hij : i = j
        · subst hij
          rw [mul_self_eq_sum_structureMatrix b i, map_sum,
            show L (b i) = d.val i • b i from Module.Basis.constr_basis b K _ i,
            smul_mul_assoc, mul_smul_comm, ← two_smul K, smul_smul,
            mul_self_eq_sum_structureMatrix b i, Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_smul, show L (b m) = d.val m • b m from Module.Basis.constr_basis b K _ m,
            smul_smul, smul_smul]
          by_cases him : structureMatrix b i m = 0
          · rw [structureMatrix_apply] at him; simp [him]
          · have hdm := d.property i m ((assocDigraph_adj b i m).mpr him)
            rw [hdm]; congr 1; ring
        · rw [hb i j hij, map_zero,
            show L (b i) = d.val i • b i from Module.Basis.constr_basis b K _ i,
            show L (b j) = d.val j • b j from Module.Basis.constr_basis b K _ j,
            smul_mul_assoc, mul_smul_comm, hb i j hij, smul_zero, smul_zero, add_zero]
      change L (x * y) = L x * y + x * L y
      rw [← b.sum_repr x, ← b.sum_repr y]
      rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hbasis i j]⟩
  left_inv D := TauCeti.derivationLieAlgebra.ext fun x ↦ LinearMap.congr_fun
    (b.ext fun i ↦ by
      change (b.constr K fun m ↦ (b.repr ((D : Module.End K A) (b m)) m) • b m) (b i) =
        (D : Module.End K A) (b i)
      rw [Module.Basis.constr_basis, ← der_apply_basis_eq_smul_of_isPerfect b hb hperf D i]) x
  right_inv d := Subtype.ext <| funext fun i ↦ by
    change b.repr ((b.constr K fun m ↦ d.val m • b m) (b i)) i = d.val i
    rw [Module.Basis.constr_basis, map_smul, b.repr_self, smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]

@[simp, grind =] theorem derivationLieAlgebraEquivDiagDer_apply (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (D : TauCeti.derivationLieAlgebra K A) (i : ι) :
    (derivationLieAlgebraEquivDiagDer b hb hperf D).val i = b.repr ((D : Module.End K A) (b i)) i :=
  rfl

/-- **Abelianity of derivations of perfect evolution algebras**: in arbitrary characteristic, the
derivation Lie algebra of a finite-dimensional perfect evolution algebra is abelian. -/
theorem isLieAbelian_derivationLieAlgebra_of_isPerfect (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    IsLieAbelian (TauCeti.derivationLieAlgebra K A) := by
  refine ⟨fun D₁ D₂ ↦ TauCeti.derivationLieAlgebra.ext fun x ↦ LinearMap.congr_fun
    (b.ext fun i ↦ ?_) x⟩
  change (D₁ : Module.End K A) ((D₂ : Module.End K A) (b i)) -
    (D₂ : Module.End K A) ((D₁ : Module.End K A) (b i)) = 0
  set d₁ : K := b.repr ((D₁ : Module.End K A) (b i)) i
  set d₂ : K := b.repr ((D₂ : Module.End K A) (b i)) i
  have h1 : (D₁ : Module.End K A) (b i) = d₁ • b i :=
    der_apply_basis_eq_smul_of_isPerfect b hb hperf D₁ i
  have h2 : (D₂ : Module.End K A) (b i) = d₂ • b i :=
    der_apply_basis_eq_smul_of_isPerfect b hb hperf D₂ i
  rw [h2, map_smul, h1, map_smul, h2, smul_smul, smul_smul, mul_comm, sub_self]

/-- **Elduque–Labra derivation vanishing theorem**: for any
finite-dimensional perfect evolution algebra `A` over a field `K` with `char K = 0` or
`char K = 2`, the derivation Lie algebra `TauCeti.derivationLieAlgebra K A` is trivial
(`Subsingleton`). -/
theorem subsingleton_derivationLieAlgebra_of_isPerfect (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (hchar : ringChar K = 0 ∨ ringChar K = 2) :
    Subsingleton (TauCeti.derivationLieAlgebra K A) := by
  have := Fintype.ofFinite ι
  refine ⟨fun D₁ D₂ ↦ ?_⟩
  suffices hzero : ∀ D : TauCeti.derivationLieAlgebra K A, D = 0 by rw [hzero D₁, hzero D₂]
  intro D
  refine TauCeti.derivationLieAlgebra.ext fun x ↦ LinearMap.congr_fun (b.ext fun i ↦ ?_) x
  change (D : Module.End K A) (b i) = 0
  rw [der_apply_basis_eq_smul_of_isPerfect b hb hperf D i]
  suffices hd : b.repr ((D : Module.End K A) (b i)) i = 0 by rw [hd, zero_smul]
  choose pred hpred using IsPerfect.exists_in_adj b hb hperf
  rcases hchar with h0 | h2
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    have hstep : ∀ (n : ℕ) (v : ι), b.repr ((D : Module.End K A) (b v)) v =
        (2 : K) ^ n * b.repr ((D : Module.End K A) (b (pred^[n] v))) (pred^[n] v) := fun n ↦ by
      induction n with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [ih v, Function.iterate_succ_apply',
          der_diag_edge_eq_of_isPerfect b hb hperf D (hpred (pred^[n] v)), ← mul_assoc, ← pow_succ]
    obtain ⟨m₁, m₂, hmne, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun m : Fin (Fintype.card ι + 1) ↦ pred^[m.val] i) (by simp)
    have hcycle : ∃ r k : ℕ, 1 ≤ k ∧ pred^[k] (pred^[r] i) = pred^[r] i := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmne) with hlt | hgt
      · refine ⟨m₁.val, m₂.val - m₁.val, by omega, ?_⟩
        rw [← Function.iterate_add_apply, show m₂.val - m₁.val + m₁.val = m₂.val by omega]
        exact hseq.symm
      · refine ⟨m₂.val, m₁.val - m₂.val, by omega, ?_⟩
        rw [← Function.iterate_add_apply, show m₁.val - m₂.val + m₂.val = m₁.val by omega]
        exact hseq
    rcases hcycle with ⟨r, k, hk, hy_cyc⟩
    let y : ι := pred^[r] i
    have hy : b.repr ((D : Module.End K A) (b y)) y = 0 := by
      have hky := hstep k y
      rw [hy_cyc] at hky
      have hsub : ((2 : K) ^ k - 1) * b.repr ((D : Module.End K A) (b y)) y = 0 := by
        linear_combination -hky
      have hne : (2 : K) ^ k - 1 ≠ 0 := by
        have hk0 : k ≠ 0 := by omega
        have hgt : (1 : ℕ) < 2 ^ k := Nat.one_lt_pow hk0 (by omega)
        exact sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
      exact (mul_eq_zero.mp hsub).resolve_left hne
    rw [hstep r i, hy, mul_zero]
  · have htwo : (2 : K) = 0 := by
      have h2' : ((2 : ℕ) : K) = 0 := (ringChar.spec K 2).mpr (by rw [h2])
      simpa using h2'
    rw [der_diag_edge_eq_of_isPerfect b hb hperf D (hpred i), htwo, zero_mul]

/-- In characteristic zero, every finite-dimensional perfect evolution algebra has trivial
derivation Lie algebra (`Subsingleton`). -/
theorem subsingleton_derivationLieAlgebra_of_isPerfect_charZero [CharZero K]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    Subsingleton (TauCeti.derivationLieAlgebra K A) :=
  subsingleton_derivationLieAlgebra_of_isPerfect b hb hperf (Or.inl ringChar.eq_zero)

/-- In characteristic two, every finite-dimensional perfect evolution algebra has trivial
derivation Lie algebra (`Subsingleton`). -/
theorem subsingleton_derivationLieAlgebra_of_isPerfect_charTwo [CharP K 2]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    Subsingleton (TauCeti.derivationLieAlgebra K A) :=
  subsingleton_derivationLieAlgebra_of_isPerfect b hb hperf (Or.inr (ringChar.eq K 2))

/-- Lattice form of the Elduque–Labra derivation vanishing theorem: `derivationLieAlgebra K A = ⊥`
whenever `char K = 0` or `char K = 2`. -/
theorem derivationLieAlgebra_eq_bot_of_isPerfect (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (hchar : ringChar K = 0 ∨ ringChar K = 2) :
    TauCeti.derivationLieAlgebra K A = ⊥ := by
  have := subsingleton_derivationLieAlgebra_of_isPerfect b hb hperf hchar
  rw [eq_bot_iff]
  intro D hD
  have h0 : (⟨D, hD⟩ : TauCeti.derivationLieAlgebra K A) = 0 := Subsingleton.elim _ _
  rw [LieSubalgebra.mem_bot]
  exact congrArg Subtype.val h0

end PerfectDerivations

/-! ### 5. Canonical diagonal and cyclic evolution algebra automorphisms -/

section DiagMatrixAut
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- `OfMatrix (diagMatrix ι K)` is perfect over any field `K`. -/
theorem isPerfect_ofMatrix_diagMatrix : NonAssocAlgebra.IsPerfect K (OfMatrix (diagMatrix ι K)) :=
  (isPerfect_ofMatrix_iff_det_ne_zero _).mpr <| by
    rw [diagMatrix_def, Matrix.det_one]; exact one_ne_zero

/-- The monomial permutation automorphism of `OfMatrix (diagMatrix ι K)` attached to
`σ : Equiv.Perm ι`, mapping `stdBasis (diagMatrix ι K) i` to `stdBasis (diagMatrix ι K) (σ i)`. -/
def diagMatrixPermAut (σ : Equiv.Perm ι) :
    OfMatrix (diagMatrix ι K) ≃ₙₐ[K] OfMatrix (diagMatrix ι K) :=
  monomialAut (diagMatrix ι K) σ 1 fun x y ↦ by
    simp only [Pi.one_apply, Units.val_one, one_pow, one_mul, diagMatrix_apply, σ.injective.eq_iff]

@[simp, grind =] theorem diagMatrixPermAut_stdBasis (σ : Equiv.Perm ι) (i : ι) :
    diagMatrixPermAut σ (stdBasis (diagMatrix ι K) i) = stdBasis (diagMatrix ι K) (σ i) := by
  simp [diagMatrixPermAut]

/-- Explicit group isomorphism `(OfMatrix (diagMatrix ι K) ≃ₙₐ[K] OfMatrix (diagMatrix ι K)) ≃*
Equiv.Perm ι` identifying the automorphism group of the diagonal evolution algebra `e_i^2 = e_i`
with the symmetric group on `ι`. -/
noncomputable def diagMatrixAutEquivPerm :
    (OfMatrix (diagMatrix ι K) ≃ₙₐ[K] OfMatrix (diagMatrix ι K)) ≃* Equiv.Perm ι where
  toFun := autToPerm (stdBasis (diagMatrix ι K)) (isNaturalBasis_stdBasis _)
    isPerfect_ofMatrix_diagMatrix
  invFun := diagMatrixPermAut
  right_inv σ := (eq_autToPerm_and_autScale_of_basis_eq (b := stdBasis (diagMatrix ι K))
    (hb := isNaturalBasis_stdBasis _) (hperf := isPerfect_ofMatrix_diagMatrix)
    (φ := diagMatrixPermAut σ) (σ := σ) (t := 1) fun _ ↦ by simp).1
  left_inv φ := by
    let b := stdBasis (diagMatrix ι K); let hb := isNaturalBasis_stdBasis (diagMatrix ι K)
    let hperf := isPerfect_ofMatrix_diagMatrix (ι := ι) (K := K)
    have hscale : ∀ i : ι, (autScale b hb hperf φ i : K) = 1 := fun i ↦ by
      have hmat := aut_structureMatrix_eq b hb hperf φ i i
      rw [structureMatrix_stdBasis, diagMatrix_apply, diagMatrix_apply] at hmat
      simp only [↓reduceIte, mul_one, sq] at hmat
      exact mul_right_cancel₀ (autScale b hb hperf φ i).ne_zero (hmat.trans (one_mul _).symm)
    exact NonUnitalAlgEquiv.ext fun x ↦ LinearMap.congr_fun
      (f := (NonAssocAlgebra.toLinearEquiv
        (diagMatrixPermAut (autToPerm b hb hperf φ))).toLinearMap)
      (g := (NonAssocAlgebra.toLinearEquiv φ).toLinearMap) (b.ext fun i ↦ by
        change diagMatrixPermAut (autToPerm b hb hperf φ) (b i) = φ (b i)
        rw [diagMatrixPermAut_stdBasis, aut_basis_eq b hb hperf φ i, hscale i, one_smul]) x
  map_mul' := (autToPerm (stdBasis (diagMatrix ι K)) (isNaturalBasis_stdBasis _)
    isPerfect_ofMatrix_diagMatrix).map_mul

@[simp, grind =] theorem diagMatrixAutEquivPerm_apply
    (φ : OfMatrix (diagMatrix ι K) ≃ₙₐ[K] OfMatrix (diagMatrix ι K)) :
    diagMatrixAutEquivPerm φ = autToPerm (stdBasis (diagMatrix ι K)) (isNaturalBasis_stdBasis _)
      isPerfect_ofMatrix_diagMatrix φ := rfl

@[simp, grind =] theorem diagMatrixAutEquivPerm_symm_stdBasis (σ : Equiv.Perm ι) (i : ι) :
    diagMatrixAutEquivPerm.symm σ (stdBasis (diagMatrix ι K) i) =
      stdBasis (diagMatrix ι K) (σ i) := diagMatrixPermAut_stdBasis σ i

end DiagMatrixAut

section CyclicMatrixAut
variable {K : Type*} [Field K]

/-- For positive `n` (`[NeZero n]`), `OfMatrix (cyclicMatrix n K)` is a perfect evolution algebra
over `K`. -/
theorem isPerfect_ofMatrix_cyclicMatrix (n : ℕ) [NeZero n] :
    NonAssocAlgebra.IsPerfect K (OfMatrix (cyclicMatrix n K)) := by
  refine (isPerfect_iff_isUnit_structureMatrix (stdBasis (cyclicMatrix n K))
    (isNaturalBasis_stdBasis _)).mpr ?_
  rw [structureMatrix_stdBasis]
  refine ⟨⟨cyclicMatrix n K, (cyclicMatrix n K).transpose, ?_, ?_⟩, rfl⟩
  · ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i + 1)]
    · simp only [Matrix.transpose_apply, cyclicMatrix_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show i + 1 ≠ j + 1 from fun h ↦ hij (add_right_cancel h)]
    · intro k _ hk; simp [Matrix.transpose_apply, cyclicMatrix_apply, hk]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i - 1)]
    · have h1 : i = i - 1 + 1 := by ring
      simp only [Matrix.transpose_apply, cyclicMatrix_apply, ← h1, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      simp [Matrix.transpose_apply, cyclicMatrix_apply,
        show i ≠ k + 1 from fun h ↦ hk (by rw [h]; ring)]
    · intro hi; exact (hi (Finset.mem_univ _)).elim

private lemma cyclic_diagAut_coord {n : ℕ}
    (t : diagAut (matrixDigraph (cyclicMatrix n K)) K) (m : ℕ) :
    t.val (m : ZMod n) = (t.val 0) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hadj : (matrixDigraph (cyclicMatrix n K)).Adj (m : ZMod n) ((m + 1 : ℕ) : ZMod n) := by
      rw [matrixDigraph_adj, cyclicMatrix_apply, Nat.cast_add, Nat.cast_one]; simp
    rw [t.property _ _ hadj, ih, ← pow_mul, ← pow_succ]

/-- In `matrixDigraph (cyclicMatrix n K)` (`n ≥ 1`), the tuple `i ↦ ζ ^ (2 ^ i.val)` belongs to
`diagAut` whenever `ζ ^ (2 ^ n - 1) = 1`. -/
theorem pow_two_pow_mem_diagAut_cyclicMatrix {n : ℕ} [NeZero n] {ζ : Kˣ}
    (hζ : ζ ^ (2 ^ n - 1) = 1) :
    (fun i : ZMod n ↦ ζ ^ (2 ^ i.val)) ∈ diagAut (matrixDigraph (cyclicMatrix n K)) K := by
  rw [mem_diagAut_iff]; intro x y hxy; rw [matrixDigraph_adj, cyclicMatrix_apply] at hxy
  have hy : y = x + 1 := by by_contra hne; simp [hne] at hxy
  subst hy; rw [← pow_mul, ← pow_succ]
  have hlt : x.val < n := ZMod.val_lt x
  by_cases hx : x.val + 1 < n
  · rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt hx]
  · have hx_eq : x.val + 1 = n := by omega
    have hcast : (x + 1 : ZMod n) = (n : ZMod n) := by
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one, ← Nat.cast_add, hx_eq]
    rw [hcast, ZMod.natCast_self, ZMod.val_zero, pow_zero, pow_one, hx_eq]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    calc ζ = ζ * ζ ^ (2 ^ n - 1) := by rw [hζ, mul_one]
      _ = ζ ^ (2 ^ n) := by rw [← pow_succ', Nat.sub_add_cancel hpos]

/-- For `n ≥ 1` (`[NeZero n]`), the diagonal automorphism group
`diagAut (matrixDigraph (cyclicMatrix n K)) K` is canonically isomorphic via evaluation at `0` to
`rootsOfUnity (2 ^ n - 1) K` (whose underlying subtype is `{ζ : Kˣ // ζ ^ (2 ^ n - 1) = 1}`). -/
def diagAutCyclicEquivRootsOfUnity (n : ℕ) [NeZero n] :
    diagAut (matrixDigraph (cyclicMatrix n K)) K ≃* rootsOfUnity (2 ^ n - 1) K where
  toFun t := ⟨t.val 0, (mem_rootsOfUnity _ _).mpr <| by
    have h := cyclic_diagAut_coord t n; rw [ZMod.natCast_self] at h
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    apply mul_left_cancel (a := t.val 0)
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel hpos]; exact h.symm⟩
  invFun ζ := ⟨fun i ↦ ζ.val ^ (2 ^ i.val),
    pow_two_pow_mem_diagAut_cyclicMatrix ((mem_rootsOfUnity _ _).mp ζ.property)⟩
  left_inv t := Subtype.ext <| funext fun i ↦ by
    have hi := cyclic_diagAut_coord t i.val; rw [ZMod.natCast_zmod_val] at hi; exact hi.symm
  right_inv _ := Subtype.ext <| by simp
  map_mul' _ _ := Subtype.ext rfl

@[simp, grind =] theorem diagAutCyclicEquivRootsOfUnity_apply (n : ℕ) [NeZero n]
    (t : diagAut (matrixDigraph (cyclicMatrix n K)) K) :
    ((diagAutCyclicEquivRootsOfUnity n t : rootsOfUnity (2 ^ n - 1) K) : Kˣ) = t.val 0 := rfl

@[simp, grind =] theorem diagAutCyclicEquivRootsOfUnity_symm_apply (n : ℕ) [NeZero n]
    (ζ : rootsOfUnity (2 ^ n - 1) K) (i : ZMod n) :
    ((diagAutCyclicEquivRootsOfUnity n).symm ζ).val i = ζ.val ^ (2 ^ i.val) := rfl

private def cyclicShiftAut (n : ℕ) [NeZero n] (a : ZMod n) :
    OfMatrix (cyclicMatrix n K) ≃ₙₐ[K] OfMatrix (cyclicMatrix n K) :=
  monomialAut (cyclicMatrix n K) (Equiv.addRight a) 1 fun x y ↦ by
    simp only [Pi.one_apply, Units.val_one, one_pow, one_mul, Equiv.coe_addRight,
      cyclicMatrix_apply]
    simp [show (y + a = x + a + 1) ↔ (y = x + 1) from
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩]

private lemma cyclic_perm_eq_addRight {n : ℕ} [NeZero n]
    {σ : (matrixDigraph (cyclicMatrix n K)).Iso (matrixDigraph (cyclicMatrix n K))} :
    ∀ x : ZMod n, σ x = x + σ 0 := by
  have hstep : ∀ x : ZMod n, σ (x + 1) = σ x + 1 := fun x ↦ by
    have hadj : (matrixDigraph (cyclicMatrix n K)).Adj x (x + 1) := by
      rw [matrixDigraph_adj, cyclicMatrix_apply]; simp
    have hmap := σ.map_rel_iff.mpr hadj
    rw [matrixDigraph_adj, cyclicMatrix_apply] at hmap
    by_contra hne; simp [hne] at hmap
  have hnat : ∀ m : ℕ, σ (m : ZMod n) = (m : ZMod n) + σ 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]; ring
  intro x; simpa only [ZMod.natCast_zmod_val] using hnat x.val

/-- **Cardinality of the automorphism group of the cyclic evolution algebra**: for `n ≥ 1`
(`[NeZero n]`), `Nat.card (OfMatrix (cyclicMatrix n K) ≃ₙₐ[K] OfMatrix (cyclicMatrix n K))` equals
`n * Nat.card {ζ : Kˣ // ζ ^ (2 ^ n - 1) = 1}`. -/
theorem natCard_aut_cyclicMatrix (n : ℕ) [NeZero n] :
    Nat.card (OfMatrix (cyclicMatrix n K) ≃ₙₐ[K] OfMatrix (cyclicMatrix n K)) =
      n * Nat.card {ζ : Kˣ // ζ ^ (2 ^ n - 1) = 1} := by
  let ω := cyclicMatrix n K; let b := stdBasis ω
  let hb := isNaturalBasis_stdBasis ω; let hperf := isPerfect_ofMatrix_cyclicMatrix (K := K) n
  let ρ := autToDigraphAut b hb hperf
  have : Finite (OfMatrix ω ≃ₙₐ[K] OfMatrix ω) := finite_aut_of_isPerfect b hb hperf
  have hker_card : Nat.card ρ.ker = Nat.card {ζ : Kˣ // ζ ^ (2 ^ n - 1) = 1} := calc
    Nat.card ρ.ker = Nat.card (diagAut (assocDigraph b) K) :=
      Nat.card_congr (diagAutEquivKerDigraph b hb hperf).symm.toEquiv
    _ = Nat.card (diagAut (matrixDigraph ω) K) := by rw [assocDigraph_stdBasis ω]
    _ = Nat.card (rootsOfUnity (2 ^ n - 1) K) :=
      Nat.card_congr (diagAutCyclicEquivRootsOfUnity (K := K) n).toEquiv
    _ = Nat.card {ζ : Kˣ // ζ ^ (2 ^ n - 1) = 1} := rfl
  have hindex : ρ.ker.index = Nat.card ρ.range := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv]
  have hshift : ∀ a : ZMod n, autToPerm b hb hperf (cyclicShiftAut n a) = Equiv.addRight a :=
    fun a ↦ (eq_autToPerm_and_autScale_of_basis_eq (b := b) (hb := hb) (hperf := hperf)
      (φ := cyclicShiftAut n a) (σ := Equiv.addRight a) (t := 1) fun _ ↦ by
        simp [cyclicShiftAut, b, ω]).1
  have hrange_equiv : ρ.range ≃ ZMod n :=
    { toFun := fun σ ↦ σ.val 0
      invFun := fun a ↦ ⟨ρ (cyclicShiftAut n a), cyclicShiftAut n a, rfl⟩
      left_inv := fun σ ↦ Subtype.ext <| RelIso.ext fun x ↦ by
        change autToPerm b hb hperf (cyclicShiftAut n (σ.val 0)) x = σ.val x
        rw [hshift, Equiv.coe_addRight]
        exact (cyclic_perm_eq_addRight (K := K) (n := n)
          (σ := { toEquiv := σ.val.toEquiv
                  map_rel_iff' := fun {u v} ↦ by
                    change (matrixDigraph ω).Adj (σ.val u) (σ.val v) ↔ (matrixDigraph ω).Adj u v
                    rw [← assocDigraph_stdBasis ω]; exact σ.val.map_rel_iff }) x).symm
      right_inv := fun a ↦ by
        change autToPerm b hb hperf (cyclicShiftAut n a) 0 = a; simp [hshift] }
  rw [← Subgroup.card_mul_index ρ.ker, hker_card, hindex, Nat.card_congr hrange_equiv,
    Nat.card_zmod, mul_comm]

end CyclicMatrixAut

end EvolutionAlgebra
