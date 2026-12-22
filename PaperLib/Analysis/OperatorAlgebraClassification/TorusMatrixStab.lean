module

public import PaperLib.Analysis.OperatorAlgebraClassification.ConeSuspension
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixStability
public import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

import PaperLib.Analysis.OperatorAlgebraClassification.CompactStability
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Matrix Stability and Intrinsic Polar Unitary Approximation

Establishes two core building blocks for inductive limits and compact stabilization in nonunital
$C^*$-algebra $K$-theory (`NK0`, `NK1`):
1. **Matrix stability** (`nk0_nonUnitalMatrixTopLeft_bijective`,
   `nk1_nonUnitalMatrixTopLeft_bijective`): for every $N \ge 1$ and nonunital $C^*$-algebra $A$,
   the top-left embedding $e_{00} : A \to \mathrm{M}_N^{\mathrm{nu}}(A)$ induces isomorphisms on
   $NK_0$ and $NK_1$, factored through `MatrixStability` and `CompactStability`.
2. **Intrinsic polar unitary approximation** (`polarUnitary`, `norm_polarUnitary_sub_le`): any
   element $b$ of a unital $C^*$-algebra with $\|b^* b - 1\| < 1$ and $\|b b^* - 1\| < 1$ has a
   natural polar unitary $b (b^* b)^{-1/2}$, within distance $5 \|b - u\|$ of any unitary $u$
   satisfying $\|b - u\| < 1/4$.

## Main declarations

- `CStarAlgebra.NonUnitalMatrix`, `CStarAlgebra.nonUnitalMatrixSubalgebra`: the nonunital
  $N \times N$ matrix $C^*$-algebra $\mathrm{M}_N^{\mathrm{nu}}(A)$ as a closed $*$-subalgebra of
  $\mathrm{M}_N(A^+)$, together with its canonical identification
  `CStarAlgebra.cstarMatrixToNonUnitalMatrix` / `CStarAlgebra.nonUnitalMatrixToCStarMatrix` with
  `CStarMatrix (Fin N) (Fin N) A`.
- `CStarAlgebra.cstarMatrixTopLeft`, `CStarAlgebra.nonUnitalMatrixTopLeft`: top-left corner
  embeddings $a \mapsto e_{00} \otimes a$ factored onto `CStarAlgebra.cornerInclusion`.
- `CStarAlgebra.nk0EquivNonUnitalK0`, `CStarAlgebra.nk1EquivNonUnitalK1`: natural isomorphisms
  between `NK0`/`NK1` and `NonUnitalK0`/`NonUnitalK1`.
- `CStarAlgebra.flattenCStarMatrixEquiv`, `CStarAlgebra.flattenProjMonoid`,
  `CStarAlgebra.flattenEquivOf`: block-flattening equivalences and projection-monoid maps.
- `CStarAlgebra.orderedK0_cstarMatrixTopLeft_bijective`,
  `CStarAlgebra.nk0_cstarMatrixTopLeft_bijective`,
  `CStarAlgebra.nk0_nonUnitalMatrixTopLeft_bijective`,
  `CStarAlgebra.nk1_cstarMatrixTopLeft_bijective`,
  `CStarAlgebra.nk1_nonUnitalMatrixTopLeft_bijective`: matrix stability on `OrderedK0`, `NK0`, and
  `NK1`.
- `CStarAlgebra.polarUnitary`, `CStarAlgebra.norm_polarUnitary_sub_le`: intrinsic polar unitary
  retraction and quantitative distance bound.
-/

public section

open scoped CStarAlgebra ComplexOrder Topology

namespace CStarAlgebra

/-! ### Section 1: Nonunital Matrix Algebras and Matrix Stability -/

section MatrixStability

/-- The closed nonunital $*$-subalgebra of $N \times N$ matrices over `Unitization ℂ A` whose
scalar parts vanish entrywise. -/
@[expose] def nonUnitalMatrixSubalgebra (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A)) where
  carrier := {X | ∀ i j, unitizationFstHom A (X i j) = 0}
  mul_mem' {a b} ha hb i j := by
    rw [CStarMatrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_mul, ha i k, hb k j, mul_zero]
  add_mem' {a b} ha hb i j := by
    rw [CStarMatrix.add_apply, map_add, ha i j, hb i j, add_zero]
  zero_mem' _ _ := by rw [CStarMatrix.zero_apply, map_zero]
  smul_mem' c {a} ha i j := by
    rw [CStarMatrix.smul_apply, map_smul, ha i j, smul_zero]
  star_mem' {a} ha i j := by
    rw [CStarMatrix.star_apply, map_star, ha j i, star_zero]

/-- The scalar-free matrix subalgebra `nonUnitalMatrixSubalgebra N A` is closed. -/
instance isClosed_nonUnitalMatrixSubalgebra (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    IsClosed (nonUnitalMatrixSubalgebra N A :
      Set (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))) := by
  have hcar : (nonUnitalMatrixSubalgebra N A :
      Set (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))) =
      ⋂ i : Fin N, ⋂ j : Fin N, {X | unitizationFstHom A (X i j) = 0} := by
    ext X
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [hcar]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hev : Continuous (fun X : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) ↦ X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact isClosed_eq ((map_continuous (unitizationFstHom A)).comp hev) continuous_const

/-- The nonunital matrix $C^*$-algebra $\mathrm{M}_N^{\mathrm{nu}}(A)$. -/
@[expose] def NonUnitalMatrix (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  nonUnitalMatrixSubalgebra N A

/-- Nonunital $C^*$-algebra structure on `NonUnitalMatrix N A`. -/
noncomputable instance instNonUnitalCStarAlgebraNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra (NonUnitalMatrix N A) :=
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  inferInstanceAs <| NonUnitalCStarAlgebra (nonUnitalMatrixSubalgebra N A)

/-- Spectral partial order on `NonUnitalMatrix N A`. -/
noncomputable instance instPartialOrderNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] : PartialOrder (NonUnitalMatrix N A) :=
  CStarAlgebra.spectralOrder _

/-- Spectral `StarOrderedRing` structure on `NonUnitalMatrix N A`. -/
noncomputable instance instStarOrderedRingNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] : StarOrderedRing (NonUnitalMatrix N A) :=
  CStarAlgebra.spectralOrderedRing _

/-- Subtype inclusion $\mathrm{M}_N^{\mathrm{nu}}(A) \hookrightarrow \mathrm{M}_N(A^+)$. -/
@[expose] def nonUnitalMatrixVal (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalMatrix N A →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) :=
  NonUnitalStarSubalgebraClass.subtype (nonUnitalMatrixSubalgebra N A)

/-- The subtype inclusion `nonUnitalMatrixVal N A` is injective. -/
lemma nonUnitalMatrixVal_injective (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (nonUnitalMatrixVal N A) :=
  Subtype.val_injective

/-- Entrywise scalar-part projection $\mathrm{M}_N(A^+) \to \mathrm{M}_N(\mathbb{C})$. -/
@[expose] noncomputable def cstarMatrixFst (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin N) (Fin N) ℂ :=
  (matrixMapStarAlgHom N (unitizationFstHom A)).toNonUnitalStarAlgHom

/-- Entrywise scalar inclusion $\mathrm{M}_N(\mathbb{C}) \to \mathrm{M}_N(A^+)$. -/
@[expose] noncomputable def cstarMatrixInl (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    CStarMatrix (Fin N) (Fin N) ℂ →⋆ₙₐ[ℂ]
      CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) :=
  (matrixMapStarAlgHom N (unitizationInlHom A)).toNonUnitalStarAlgHom

/-- The scalar-part projection `cstarMatrixFst N A` is a left inverse to `cstarMatrixInl N A`. -/
lemma cstarMatrixFst_comp_inl (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    ∀ X, cstarMatrixFst N A (cstarMatrixInl N A X) = X := fun X ↦ by
  ext i j
  change unitizationFstHom A (unitizationInlHom A (X i j)) = X i j
  simp

/-- The range of `nonUnitalMatrixVal N A` is the kernel of the entrywise scalar projection
`cstarMatrixFst N A`. -/
lemma nonUnitalMatrix_exact (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    Set.range (nonUnitalMatrixVal N A) = {X | cstarMatrixFst N A X = 0} := by
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    ext i j
    change unitizationFstHom A (Y.val i j) = 0
    exact Y.property i j
  · intro hX
    refine ⟨⟨X, fun i j ↦ ?_⟩, rfl⟩
    exact congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hX) i) j

/-- Canonical embedding `CStarMatrix (Fin N) (Fin N) A →⋆ₙₐ[ℂ] NonUnitalMatrix N A` via
entrywise `Unitization.inr`. -/
@[expose] noncomputable def cstarMatrixToNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] :
    CStarMatrix (Fin N) (Fin N) A →⋆ₙₐ[ℂ] NonUnitalMatrix N A where
  toFun M :=
    ⟨CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ Unitization.inr (M i j),
      fun i j ↦ by change unitizationFstHom A (Unitization.inr (M i j)) = 0; simp⟩
  map_zero' := nonUnitalMatrixVal_injective N A (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (0 : A) : Unitization ℂ A) = 0; simp)
  map_add' M₁ M₂ := nonUnitalMatrixVal_injective N A (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (M₁ i j + M₂ i j) : Unitization ℂ A) =
      Unitization.inr (M₁ i j) + Unitization.inr (M₂ i j)
    simp)
  map_smul' c M := nonUnitalMatrixVal_injective N A (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (c • M i j) : Unitization ℂ A) = c • Unitization.inr (M i j)
    simp)
  map_mul' M₁ M₂ := nonUnitalMatrixVal_injective N A (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (∑ k : Fin N, M₁ i k * M₂ k j) : Unitization ℂ A) =
      ∑ k : Fin N, Unitization.inr (M₁ i k) * Unitization.inr (M₂ k j)
    refine (map_sum (Unitization.inrNonUnitalStarAlgHom ℂ A)
      (fun k : Fin N ↦ M₁ i k * M₂ k j) Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Unitization.inrNonUnitalStarAlgHom_apply, Unitization.inr_mul])
  map_star' M := nonUnitalMatrixVal_injective N A (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (star (M j i)) : Unitization ℂ A) = star (Unitization.inr (M j i))
    simp)

/-- Entrywise formula for `cstarMatrixToNonUnitalMatrix`. -/
lemma nonUnitalMatrixVal_cstarMatrixToNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] (M : CStarMatrix (Fin N) (Fin N) A) (i j : Fin N) :
    nonUnitalMatrixVal N A (cstarMatrixToNonUnitalMatrix N A M) i j = Unitization.inr (M i j) :=
  rfl

/-- Canonical inverse `NonUnitalMatrix N A →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) A` extracting
entrywise `Prod.snd`. -/
@[expose] noncomputable def nonUnitalMatrixToCStarMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] :
    NonUnitalMatrix N A →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) A where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ (nonUnitalMatrixVal N A M i j).snd
  map_zero' := CStarMatrix.ext fun i j ↦ by
    change ((0 : Unitization ℂ A)).snd = 0; simp
  map_add' M₁ M₂ := CStarMatrix.ext fun i j ↦ by
    change (nonUnitalMatrixVal N A M₁ i j + nonUnitalMatrixVal N A M₂ i j).snd =
      (nonUnitalMatrixVal N A M₁ i j).snd + (nonUnitalMatrixVal N A M₂ i j).snd
    simp
  map_smul' c M := CStarMatrix.ext fun i j ↦ by
    change (c • nonUnitalMatrixVal N A M i j).snd = c • (nonUnitalMatrixVal N A M i j).snd
    simp
  map_mul' M₁ M₂ := CStarMatrix.ext fun i j ↦ by
    change (∑ k : Fin N, nonUnitalMatrixVal N A M₁ i k * nonUnitalMatrixVal N A M₂ k j).snd =
      ∑ k : Fin N, (nonUnitalMatrixVal N A M₁ i k).snd * (nonUnitalMatrixVal N A M₂ k j).snd
    have hinr : ∀ (M : NonUnitalMatrix N A) (r s : Fin N),
        nonUnitalMatrixVal N A M r s =
          Unitization.inr (nonUnitalMatrixVal N A M r s).snd := fun M r s ↦ by
      have h := Unitization.inl_fst_add_inr_snd_eq (nonUnitalMatrixVal N A M r s)
      have hfst : (nonUnitalMatrixVal N A M r s).fst = 0 :=
        (unitizationFstHom_apply A _).symm.trans (M.property r s)
      rw [hfst, Unitization.inl_zero, zero_add] at h
      exact h.symm
    have hsum : ∑ k : Fin N, nonUnitalMatrixVal N A M₁ i k * nonUnitalMatrixVal N A M₂ k j =
        Unitization.inr (∑ k : Fin N,
          (nonUnitalMatrixVal N A M₁ i k).snd * (nonUnitalMatrixVal N A M₂ k j).snd) := by
      refine Eq.trans ?_ (map_sum (Unitization.inrNonUnitalStarAlgHom ℂ A)
        (fun k : Fin N ↦
          (nonUnitalMatrixVal N A M₁ i k).snd * (nonUnitalMatrixVal N A M₂ k j).snd)
        Finset.univ).symm
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [hinr M₁ i k, hinr M₂ k j]
      rw [← Unitization.inr_mul, Unitization.inrNonUnitalStarAlgHom_apply]
    rw [hsum, Unitization.snd_inr]
  map_star' M := CStarMatrix.ext fun i j ↦ by
    change (star (nonUnitalMatrixVal N A M j i)).snd = star (nonUnitalMatrixVal N A M j i).snd
    simp

/-- Entrywise formula for `nonUnitalMatrixToCStarMatrix`. -/
lemma nonUnitalMatrixToCStarMatrix_apply (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] (M : NonUnitalMatrix N A) (i j : Fin N) :
    nonUnitalMatrixToCStarMatrix N A M i j = (nonUnitalMatrixVal N A M i j).snd := rfl

/-- Left inverse identity `nonUnitalMatrixToCStarMatrix ∘ cstarMatrixToNonUnitalMatrix = id`. -/
lemma nonUnitalMatrixToCStarMatrix_comp_cstarMatrixToNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] :
    (nonUnitalMatrixToCStarMatrix N A).comp (cstarMatrixToNonUnitalMatrix N A) =
      NonUnitalStarAlgHom.id ℂ (CStarMatrix (Fin N) (Fin N) A) :=
  NonUnitalStarAlgHom.ext fun M ↦ CStarMatrix.ext fun i j ↦ by
    rw [NonUnitalStarAlgHom.comp_apply, nonUnitalMatrixToCStarMatrix_apply,
      nonUnitalMatrixVal_cstarMatrixToNonUnitalMatrix, Unitization.snd_inr]
    rfl

/-- Right inverse identity `cstarMatrixToNonUnitalMatrix ∘ nonUnitalMatrixToCStarMatrix = id`. -/
lemma cstarMatrixToNonUnitalMatrix_comp_nonUnitalMatrixToCStarMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] :
    (cstarMatrixToNonUnitalMatrix N A).comp (nonUnitalMatrixToCStarMatrix N A) =
      NonUnitalStarAlgHom.id ℂ (NonUnitalMatrix N A) :=
  NonUnitalStarAlgHom.ext fun M ↦ nonUnitalMatrixVal_injective N A (CStarMatrix.ext fun i j ↦ by
    rw [NonUnitalStarAlgHom.comp_apply, nonUnitalMatrixVal_cstarMatrixToNonUnitalMatrix,
      nonUnitalMatrixToCStarMatrix_apply]
    have h := Unitization.inl_fst_add_inr_snd_eq (nonUnitalMatrixVal N A M i j)
    have hfst : (nonUnitalMatrixVal N A M i j).fst = 0 :=
      (unitizationFstHom_apply A _).symm.trans (M.property i j)
    rw [hfst, Unitization.inl_zero, zero_add] at h
    exact h)

/-- `cstarMatrixToNonUnitalMatrix N A` is bijective. -/
lemma cstarMatrixToNonUnitalMatrix_bijective (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Bijective (cstarMatrixToNonUnitalMatrix N A) :=
  Function.bijective_iff_has_inverse.mpr ⟨nonUnitalMatrixToCStarMatrix N A,
    fun M ↦ DFunLike.congr_fun
      (nonUnitalMatrixToCStarMatrix_comp_cstarMatrixToNonUnitalMatrix N A) M,
    fun M ↦ DFunLike.congr_fun
      (cstarMatrixToNonUnitalMatrix_comp_nonUnitalMatrixToCStarMatrix N A) M⟩

/-- Top-left corner embedding $r \mapsto e_{00} \otimes r$ into $\mathrm{M}_N(R)$ for unital $R$,
factored directly onto `CStarAlgebra.cornerInclusion`. -/
@[expose, nolint unusedArguments]
noncomputable def cstarMatrixTopLeft (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    R →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) R :=
  cornerInclusion R N

/-- Top-left corner embedding $a \mapsto e_{00} \otimes a$ into $\mathrm{M}_N^{\mathrm{nu}}(A)$,
factored onto `CStarAlgebra.cornerInclusion`. -/
@[expose] noncomputable def nonUnitalMatrixTopLeft (N : ℕ) [NeZero N] (A : Type*)
    [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] NonUnitalMatrix N A :=
  (cstarMatrixToNonUnitalMatrix N A).comp (cornerInclusion A N)

/-- Entrywise formula for `nonUnitalMatrixTopLeft`. -/
lemma nonUnitalMatrixVal_nonUnitalMatrixTopLeft (N : ℕ) [NeZero N] (A : Type*)
    [NonUnitalCStarAlgebra A] (a : A) (i j : Fin N) :
    nonUnitalMatrixVal N A (nonUnitalMatrixTopLeft N A a) i j =
      if i = 0 ∧ j = 0 then Unitization.inr a else 0 := by
  rw [nonUnitalMatrixTopLeft, NonUnitalStarAlgHom.comp_apply,
    nonUnitalMatrixVal_cstarMatrixToNonUnitalMatrix, cornerInclusion_apply]
  split_ifs <;> simp

/-- Canonical additive isomorphism `NK0 A ≃+ NonUnitalK0 A`. -/
@[expose] noncomputable def nk0EquivNonUnitalK0 (A : Type*) [NonUnitalCStarAlgebra A] :
    NK0 A ≃+ NonUnitalK0 A where
  toFun g := ⟨g.val, g.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := NonUnitalK0.ext rfl
  map_add' _ _ := NonUnitalK0.ext rfl

/-- Naturality of `nk0EquivNonUnitalK0` with respect to nonunital $*$-homomorphisms. -/
lemma nk0EquivNonUnitalK0_map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (g : NK0 A) :
    nk0EquivNonUnitalK0 B (NK0.map φ g) = NonUnitalK0.map φ (nk0EquivNonUnitalK0 A g) := by
  apply NonUnitalK0.ext
  rw [NonUnitalK0.val_map]
  exact NK0.coe_map φ g

/-- Bijectivity equivalence between `NK0.map φ` and `NonUnitalK0.map φ`. -/
theorem nk0_map_bijective_iff_nonUnitalK0 {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    Function.Bijective (NK0.map φ) ↔ Function.Bijective (NonUnitalK0.map φ) := by
  have hfac : (NonUnitalK0.map φ : NonUnitalK0 A → NonUnitalK0 B) =
      nk0EquivNonUnitalK0 B ∘ NK0.map φ ∘ (nk0EquivNonUnitalK0 A).symm := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, nk0EquivNonUnitalK0_map,
      AddEquiv.apply_symm_apply]
  constructor
  · intro h
    rw [hfac]
    exact (nk0EquivNonUnitalK0 B).bijective.comp (h.comp (nk0EquivNonUnitalK0 A).symm.bijective)
  · intro h
    have hfac' : (NK0.map φ : NK0 A → NK0 B) =
        (nk0EquivNonUnitalK0 B).symm ∘ NonUnitalK0.map φ ∘ nk0EquivNonUnitalK0 A := by
      funext g
      rw [Function.comp_apply, Function.comp_apply, ← nk0EquivNonUnitalK0_map,
        AddEquiv.symm_apply_apply]
    rw [hfac']
    exact (nk0EquivNonUnitalK0 B).symm.bijective.comp (h.comp (nk0EquivNonUnitalK0 A).bijective)

/-- Canonical additive isomorphism `NK1 A ≃+ NonUnitalK1 A`. -/
@[expose] noncomputable def nk1EquivNonUnitalK1 (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NK1 A ≃+ NonUnitalK1 A :=
  let pA : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let sA : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  let f : NK1 A →+ NonUnitalK1 A :=
    @K1Group.map (Unitization ℂ A) (Unitization ℂ A) _ _ _ _ pA sA
      (StarAlgHom.id ℂ (Unitization ℂ A))
  let g : NonUnitalK1 A →+ NK1 A :=
    @K1Group.map (Unitization ℂ A) (Unitization ℂ A) _ pA sA _ _ _
      (StarAlgHom.id ℂ (Unitization ℂ A))
  { toFun := f
    invFun := g
    left_inv := fun x ↦ by
      have h := @K1Group.map_comp (Unitization ℂ A) (Unitization ℂ A) (Unitization ℂ A)
        _ _ _ _ pA sA _ _ _
        (StarAlgHom.id ℂ (Unitization ℂ A)) (StarAlgHom.id ℂ (Unitization ℂ A))
      rw [StarAlgHom.id_comp] at h
      have hid := @K1Group.map_id (Unitization ℂ A) _ _ _
      exact (DFunLike.congr_fun h.symm x).trans (DFunLike.congr_fun hid x)
    right_inv := fun x ↦ by
      have h := @K1Group.map_comp (Unitization ℂ A) (Unitization ℂ A) (Unitization ℂ A)
        _ pA sA _ _ _ _ pA sA
        (StarAlgHom.id ℂ (Unitization ℂ A)) (StarAlgHom.id ℂ (Unitization ℂ A))
      rw [StarAlgHom.id_comp] at h
      have hid := @K1Group.map_id (Unitization ℂ A) _ pA sA
      exact (DFunLike.congr_fun h.symm x).trans (DFunLike.congr_fun hid x)
    map_add' := fun x y ↦ map_add f x y }

/-- Naturality of `nk1EquivNonUnitalK1` with respect to nonunital $*$-homomorphisms. -/
lemma nk1EquivNonUnitalK1_map {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →⋆ₙₐ[ℂ] B) (x : NK1 A) :
    nk1EquivNonUnitalK1 B (NK1.map φ x) = NonUnitalK1.map φ (nk1EquivNonUnitalK1 A x) := by
  let pA : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let sA : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  let pB : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder (Unitization ℂ B)
  let sB : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  have hlhs :
      (@K1Group.map (Unitization ℂ B) (Unitization ℂ B) _ _ _ _ pB sB
          (StarAlgHom.id ℂ (Unitization ℂ B))).comp
        (@K1Group.map (Unitization ℂ A) (Unitization ℂ B) _ _ _ _ _ _ (Unitization.starMap φ)) =
      @K1Group.map (Unitization ℂ A) (Unitization ℂ B) _ _ _ _ pB sB (Unitization.starMap φ) := by
    rw [← @K1Group.map_comp, StarAlgHom.id_comp]
  have hrhs :
      (@K1Group.map (Unitization ℂ A) (Unitization ℂ B) _ pA sA _ pB sB
          (Unitization.starMap φ)).comp
        (@K1Group.map (Unitization ℂ A) (Unitization ℂ A) _ _ _ _ pA sA
          (StarAlgHom.id ℂ (Unitization ℂ A))) =
      @K1Group.map (Unitization ℂ A) (Unitization ℂ B) _ _ _ _ pB sB (Unitization.starMap φ) := by
    rw [← @K1Group.map_comp, StarAlgHom.comp_id]
  exact (DFunLike.congr_fun hlhs x).trans (DFunLike.congr_fun hrhs x).symm

/-- Bijectivity equivalence between `NK1.map φ` and `NonUnitalK1.map φ`. -/
theorem nk1_map_bijective_iff_nonUnitalK1 {A B : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (φ : A →⋆ₙₐ[ℂ] B) :
    Function.Bijective (NK1.map φ) ↔ Function.Bijective (NonUnitalK1.map φ) := by
  have hfac : (NonUnitalK1.map φ : NonUnitalK1 A → NonUnitalK1 B) =
      nk1EquivNonUnitalK1 B ∘ NK1.map φ ∘ (nk1EquivNonUnitalK1 A).symm := by
    funext x
    simp [nk1EquivNonUnitalK1_map]
  constructor
  · intro h
    rw [hfac]
    exact (nk1EquivNonUnitalK1 B).bijective.comp (h.comp (nk1EquivNonUnitalK1 A).symm.bijective)
  · intro h
    have hfac' : (NK1.map φ : NK1 A → NK1 B) =
        (nk1EquivNonUnitalK1 B).symm ∘ NonUnitalK1.map φ ∘ nk1EquivNonUnitalK1 A := by
      funext g
      rw [Function.comp_apply, Function.comp_apply, ← nk1EquivNonUnitalK1_map,
        AddEquiv.symm_apply_apply]
    rw [hfac']
    exact (nk1EquivNonUnitalK1 B).symm.bijective.comp (h.comp (nk1EquivNonUnitalK1 A).bijective)

private lemma orderedK0_map_comp_apply {R S T : Type*}
    [NonUnitalSemiring R] [StarRing R] [Module ℂ R]
    [NonUnitalSemiring S] [StarRing S] [Module ℂ S]
    [NonUnitalSemiring T] [StarRing T] [Module ℂ T]
    (g : S →⋆ₙₐ[ℂ] T) (f : R →⋆ₙₐ[ℂ] S) (x : StarProjection.OrderedK0 R) :
    StarProjection.OrderedK0.map g (StarProjection.OrderedK0.map f x) =
      StarProjection.OrderedK0.map (g.comp f) x := by
  have h := StarProjection.OrderedK0.map_comp
    (NonUnitalStarRingHom.ofClass g) (NonUnitalStarRingHom.ofClass f)
  exact (DFunLike.congr_fun h x).symm

/-- Naturality of `NK0.unitalEquiv` holds for ALL nonunital $*$-homomorphisms between unital
$C^*$-algebras. -/
theorem NK0.unitalEquiv_map_nonUnital {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (φ : R →⋆ₙₐ[ℂ] S) (g : NK0 R) :
    NK0.unitalEquiv S (NK0.map φ g) = StarProjection.OrderedK0.map φ (NK0.unitalEquiv R g) := by
  obtain ⟨x, rfl⟩ := (NK0.unitalEquiv R).symm.surjective g
  rw [(NK0.unitalEquiv R).apply_symm_apply]
  apply (NK0.unitalEquiv S).symm.injective
  rw [(NK0.unitalEquiv S).symm_apply_apply]
  apply Subtype.ext
  rw [NK0.coe_map, NK0.coe_unitalEquiv_symm, NK0.coe_unitalEquiv_symm]
  let f1 : Unitization ℂ R →⋆ₙₐ[ℂ] Unitization ℂ S :=
    (Unitization.starMap φ).toNonUnitalStarAlgHom
  change StarProjection.OrderedK0.map f1
      (StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ R) x) =
    StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ S)
      (StarProjection.OrderedK0.map φ x)
  rw [orderedK0_map_comp_apply, orderedK0_map_comp_apply]
  exact DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun r ↦ by
    change Unitization.starMap φ (Unitization.inr r) = Unitization.inr (φ r)
    simp) x

/-- Block flattening equivalence $\mathrm{M}_n(\mathrm{M}_N(R)) \simeq_\star \mathrm{M}_{n N}(R)$
for any $*$-algebra $R$ over $\mathbb{C}$. -/
@[expose] def flattenCStarMatrixEquiv (n N : ℕ) (R : Type*) [Ring R] [StarRing R] [Algebra ℂ R] :
    CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin N) (Fin N) R) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (n * N)) (Fin (n * N)) R :=
  CStarMatrix.blockNonUnitalStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ R finProdFinEquiv)

/-- Entrywise evaluation formula for `flattenCStarMatrixEquiv`. -/
@[simp] lemma flattenCStarMatrixEquiv_apply {n N : ℕ} {R : Type*}
    [Ring R] [StarRing R] [Algebra ℂ R]
    (X : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin N) (Fin N) R))
    (a b : Fin (n * N)) :
    flattenCStarMatrixEquiv n N R X a b =
      X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := rfl

private lemma finProdFinEquiv_symm_val {m N : ℕ} (a : Fin (m * N)) :
    a.val = (finProdFinEquiv.symm a).1.val * N + (finProdFinEquiv.symm a).2.val := by
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply a)
  change (finProdFinEquiv.symm a).2.val + N * (finProdFinEquiv.symm a).1.val = a.val at h
  linarith [Nat.mul_comm (finProdFinEquiv.symm a).1.val N]

private lemma flattenRect_finBlockDiag {m n N : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (X : Matrix (Fin m) (Fin m) (CStarMatrix (Fin N) (Fin N) R))
    (Y : Matrix (Fin n) (Fin n) (CStarMatrix (Fin N) (Fin N) R)) :
    CStarMatrix.flattenRect (Matrix.finBlockDiag X Y) =
      (Matrix.finBlockDiag (CStarMatrix.flattenRect X) (CStarMatrix.flattenRect Y)).submatrix
        (finCongr (Nat.add_mul m n N)) (finCongr (Nat.add_mul m n N)) := by
  ext a b
  simp only [CStarMatrix.flattenRect_apply, Matrix.submatrix_apply, finCongr_apply]
  have ha_eq := finProdFinEquiv_symm_val a
  have hb_eq := finProdFinEquiv_symm_val b
  have hmul : (m + n) * N = m * N + n * N := Nat.add_mul m n N
  have ha_bd : a.val < m * N + n * N := hmul ▸ a.isLt
  have hb_bd : b.val < m * N + n * N := hmul ▸ b.isLt
  generalize hpa1 : (finProdFinEquiv.symm a).1 = xa
  generalize hpb1 : (finProdFinEquiv.symm b).1 = xb
  rw [hpa1] at ha_eq
  rw [hpb1] at hb_eq
  revert ha_eq hb_eq
  refine Fin.addCases (fun ia ↦ ?_) (fun ia ↦ ?_) xa <;>
    refine Fin.addCases (fun jb ↦ ?_) (fun jb ↦ ?_) xb <;>
    intro ha_eq hb_eq
  · have ha_lt : a.val < m * N := by
      have hia : (Fin.castAdd n ia).val < m := ia.isLt
      nlinarith [(finProdFinEquiv.symm a).2.isLt]
    have hb_lt : b.val < m * N := by
      have hjb : (Fin.castAdd n jb).val < m := jb.isLt
      nlinarith [(finProdFinEquiv.symm b).2.isLt]
    have ha_cast : a.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨a.val, ha_lt⟩ := Fin.ext rfl
    have hb_cast : b.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨b.val, hb_lt⟩ := Fin.ext rfl
    rw [Matrix.finBlockDiag_castAdd_castAdd, ha_cast, hb_cast,
      Matrix.finBlockDiag_castAdd_castAdd, CStarMatrix.flattenRect_apply]
    have hpa' : finProdFinEquiv.symm (⟨a.val, ha_lt⟩ : Fin (m * N)) =
        (ia, (finProdFinEquiv.symm a).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change a.val = (finProdFinEquiv.symm a).2.val + N * ia.val
      have hia : (Fin.castAdd n ia).val = ia.val := rfl
      have hcm : (Fin.castAdd n ia).val * N = N * ia.val := by rw [hia, Nat.mul_comm]
      omega
    have hpb' : finProdFinEquiv.symm (⟨b.val, hb_lt⟩ : Fin (m * N)) =
        (jb, (finProdFinEquiv.symm b).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change b.val = (finProdFinEquiv.symm b).2.val + N * jb.val
      have hjb : (Fin.castAdd n jb).val = jb.val := rfl
      have hcm : (Fin.castAdd n jb).val * N = N * jb.val := by rw [hjb, Nat.mul_comm]
      omega
    rw [hpa', hpb']
  · have ha_lt : a.val < m * N := by
      have hia : (Fin.castAdd n ia).val < m := ia.isLt
      nlinarith [(finProdFinEquiv.symm a).2.isLt]
    have hb_ge : m * N ≤ b.val := by
      have hjb : m ≤ (Fin.natAdd m jb).val := Nat.le_add_right m jb.val
      nlinarith [(finProdFinEquiv.symm b).2.isLt]
    have ha_cast : a.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨a.val, ha_lt⟩ := Fin.ext rfl
    have hb_nat : b.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨b.val - m * N, by omega⟩ := Fin.ext (by simp; omega)
    rw [Matrix.finBlockDiag_castAdd_natAdd, ha_cast, hb_nat, Matrix.finBlockDiag_castAdd_natAdd]
    rfl
  · have ha_ge : m * N ≤ a.val := by
      have hia : m ≤ (Fin.natAdd m ia).val := Nat.le_add_right m ia.val
      nlinarith [(finProdFinEquiv.symm a).2.isLt]
    have hb_lt : b.val < m * N := by
      have hjb : (Fin.castAdd n jb).val < m := jb.isLt
      nlinarith [(finProdFinEquiv.symm b).2.isLt]
    have ha_nat : a.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨a.val - m * N, by omega⟩ := Fin.ext (by simp; omega)
    have hb_cast : b.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨b.val, hb_lt⟩ := Fin.ext rfl
    rw [Matrix.finBlockDiag_natAdd_castAdd, ha_nat, hb_cast, Matrix.finBlockDiag_natAdd_castAdd]
    rfl
  · have ha_ge : m * N ≤ a.val := by
      have hia : m ≤ (Fin.natAdd m ia).val := Nat.le_add_right m ia.val
      nlinarith [(finProdFinEquiv.symm a).2.isLt]
    have hb_ge : m * N ≤ b.val := by
      have hjb : m ≤ (Fin.natAdd m jb).val := Nat.le_add_right m jb.val
      nlinarith [(finProdFinEquiv.symm b).2.isLt]
    have ha_nat : a.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨a.val - m * N, by omega⟩ := Fin.ext (by simp; omega)
    have hb_nat : b.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨b.val - m * N, by omega⟩ := Fin.ext (by simp; omega)
    rw [Matrix.finBlockDiag_natAdd_natAdd, ha_nat, hb_nat,
      Matrix.finBlockDiag_natAdd_natAdd, CStarMatrix.flattenRect_apply]
    have hpa' : finProdFinEquiv.symm (⟨a.val - m * N, by omega⟩ : Fin (n * N)) =
        (ia, (finProdFinEquiv.symm a).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change a.val - m * N = (finProdFinEquiv.symm a).2.val + N * ia.val
      have h1 : (Fin.natAdd m ia).val = m + ia.val := rfl
      have h2 : a.val = m * N + N * ia.val + (finProdFinEquiv.symm a).2.val := by
        nlinarith [Nat.mul_comm ia.val N]
      omega
    have hpb' : finProdFinEquiv.symm (⟨b.val - m * N, by omega⟩ : Fin (n * N)) =
        (jb, (finProdFinEquiv.symm b).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change b.val - m * N = (finProdFinEquiv.symm b).2.val + N * jb.val
      have h1 : (Fin.natAdd m jb).val = m + jb.val := rfl
      have h2 : b.val = m * N + N * jb.val + (finProdFinEquiv.symm b).2.val := by
        nlinarith [Nat.mul_comm jb.val N]
      omega
    rw [hpa', hpb']

/-- Block-flattening additive monoid homomorphism
$\mathcal{V}(\mathrm{M}_N(R)) \to \mathcal{V}(R)$. -/
@[expose] def flattenProjMonoid (N : ℕ) (R : Type*) [NonUnitalSemiring R] [StarRing R] :
    StarProjection.ProjectionMonoid (CStarMatrix (Fin N) (Fin N) R) →+
      StarProjection.ProjectionMonoid R where
  toFun := Quotient.lift
    (fun P ↦ StarProjection.ProjectionMonoid.mk (CStarMatrix.flattenMatrixProjection N P))
    fun _ _ h ↦ StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr
      (CStarMatrix.stablyEquiv_flattenMatrixProjection_iff.mpr h)
  map_zero' := by
    have hz : (CStarMatrix.flattenMatrixProjection N
        (StarProjection.MatrixProjection.zero :
          StarProjection.MatrixProjection (CStarMatrix (Fin N) (Fin N) R))).proj = 0 :=
      Matrix.ext fun i _ ↦ (finCongr (Nat.zero_mul N) i).elim0
    exact StarProjection.ProjectionMonoid.mk_eq_zero_iff.mpr hz
  map_add' x y := Quotient.inductionOn₂ x y fun P Q ↦ by
    change StarProjection.ProjectionMonoid.mk
        (CStarMatrix.flattenMatrixProjection N (P.blockSum Q)) =
      StarProjection.ProjectionMonoid.mk (CStarMatrix.flattenMatrixProjection N P) +
        StarProjection.ProjectionMonoid.mk (CStarMatrix.flattenMatrixProjection N Q)
    refine StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr ?_
    let e : Fin ((P.size + Q.size) * N) ≃ Fin (P.size * N + Q.size * N) :=
      finCongr (Nat.add_mul P.size Q.size N)
    let B := Matrix.finBlockDiag (CStarMatrix.flattenRect P.proj) (CStarMatrix.flattenRect Q.proj)
    have hB : IsStarProjection B :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (CStarMatrix.isStarProjection_flattenRect P.isStarProjection)
        (CStarMatrix.isStarProjection_flattenRect Q.isStarProjection)
    have hBstar : ∀ r s, star (B s r) = B r s := fun r s ↦ by
      have h := congrFun (congrFun hB.isSelfAdjoint.star_eq r) s
      change B.conjTranspose r s = B r s at h
      rwa [Matrix.conjTranspose_apply] at h
    let V : Matrix (Fin (P.size * N + Q.size * N)) (Fin ((P.size + Q.size) * N)) R :=
      Matrix.of fun i j ↦ B i (e j)
    refine ⟨V, ?_, ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      change (∑ k, star (B k (e i)) * B k (e j)) =
        CStarMatrix.flattenRect (Matrix.finBlockDiag P.proj Q.proj) i j
      rw [flattenRect_finBlockDiag]
      change (∑ k, star (B k (e i)) * B k (e j)) = B (e i) (e j)
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hBstar (e i) k]]
      exact congrFun (congrFun hB.isIdempotentElem.eq (e i)) (e j)
    · refine Matrix.ext fun i j ↦ ?_
      change (∑ k, B i (e k) * star (B j (e k))) = B i j
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hBstar (e k) j]]
      rw [Fintype.sum_equiv e (fun k ↦ B i (e k) * B (e k) j) (fun k ↦ B i k * B k j)
        fun _ ↦ rfl]
      exact congrFun (congrFun hB.isIdempotentElem.eq i) j

/-- Block flattening on projection monoids `flattenProjMonoid N R` is injective. -/
lemma flattenProjMonoid_injective (N : ℕ) (R : Type*) [NonUnitalSemiring R] [StarRing R] :
    Function.Injective (flattenProjMonoid N R) := fun x y hxy ↦
  StarProjection.ProjectionMonoid.ind (fun _ ↦ StarProjection.ProjectionMonoid.ind (fun _ hPQ ↦
    StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr
      (CStarMatrix.stablyEquiv_flattenMatrixProjection_iff.mp
        (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mp hPQ))) y) x hxy

/-- Unital matrix stability on `OrderedK0`: top-left corner embedding induces a bijection
$K_0(R) \xrightarrow{\sim} K_0(\mathrm{M}_N(R))$ for every $N \ge 1$. -/
@[nolint unusedArguments]
theorem orderedK0_cstarMatrixTopLeft_bijective (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    Function.Bijective (StarProjection.OrderedK0.map (cstarMatrixTopLeft N R)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨flattenOrderedK0 R N, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact DFunLike.congr_fun (flattenOrderedK0_comp_cornerInclusion R N) x
  · exact DFunLike.congr_fun (cornerInclusion_comp_flattenOrderedK0 R N) y

/-- Unital matrix stability on `NK0`. -/
@[nolint unusedArguments]
theorem nk0_cstarMatrixTopLeft_bijective (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    Function.Bijective (NK0.map (cstarMatrixTopLeft N R)) :=
  (nk0_map_bijective_iff_nonUnitalK0 (cornerInclusion R N)).mpr
    (NonUnitalK0.map_cornerInclusion_bijective_nonunital R N)

/-- Nonunital matrix stability on `NK0`: for every $N \ge 1$, the top-left embedding
$A \to \mathrm{M}_N^{\mathrm{nu}}(A)$ induces a bijection on $NK_0$. -/
theorem nk0_nonUnitalMatrixTopLeft_bijective (N : ℕ) [NeZero N] (A : Type*)
    [NonUnitalCStarAlgebra A] :
    Function.Bijective (NK0.map (nonUnitalMatrixTopLeft N A)) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hbridge : Function.Bijective (NK0.map (cstarMatrixToNonUnitalMatrix N A)) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨NK0.map (nonUnitalMatrixToCStarMatrix N A),
        fun x ↦ by
          rw [← AddMonoidHom.comp_apply, ← NK0.map_comp,
            nonUnitalMatrixToCStarMatrix_comp_cstarMatrixToNonUnitalMatrix, NK0.map_id,
            AddMonoidHom.id_apply],
        fun y ↦ by
          rw [← AddMonoidHom.comp_apply, ← NK0.map_comp,
            cstarMatrixToNonUnitalMatrix_comp_nonUnitalMatrixToCStarMatrix, NK0.map_id,
            AddMonoidHom.id_apply]⟩
  have hcorn : Function.Bijective (NK0.map (cornerInclusion A N)) :=
    (nk0_map_bijective_iff_nonUnitalK0 (cornerInclusion A N)).mpr
      (NonUnitalK0.map_cornerInclusion_bijective_nonunital A N)
  change Function.Bijective
    (NK0.map ((cstarMatrixToNonUnitalMatrix N A).comp (cornerInclusion A N)))
  rw [NK0.map_comp]
  exact hbridge.comp hcorn

/-- Block flattening equivalence $\mathrm{M}_n(B) \simeq_\star \mathrm{M}_{n N}(R)$ induced by an
identification $e_B : B \simeq_\star \mathrm{M}_N(R)$, avoiding nested `CStarMatrix` typeclass
unfolding. -/
@[expose] def flattenEquivOf {N : ℕ} {B R : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring R] [StarRing R] [Algebra ℂ R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) B ≃⋆ₐ[ℂ] CStarMatrix (Fin (n * N)) (Fin (n * N)) R where
  toFun X := CStarMatrix.ofMatrix fun a b ↦
    eB (X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
  invFun Y := CStarMatrix.ofMatrix fun i j ↦
    eB.symm (CStarMatrix.ofMatrix fun p q ↦
      Y (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)))
  left_inv X := CStarMatrix.ext fun i j ↦ by
    change eB.symm (CStarMatrix.ofMatrix fun p q ↦
      eB (X (finProdFinEquiv.symm (finProdFinEquiv (i, p))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, q))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, p))).2
        (finProdFinEquiv.symm (finProdFinEquiv (j, q))).2) = X i j
    simp only [Equiv.symm_apply_apply]
    have hmat : (CStarMatrix.ofMatrix fun p q ↦ eB (X i j) p q) = eB (X i j) :=
      CStarMatrix.ext fun _ _ ↦ rfl
    rw [hmat, eB.symm_apply_apply]
  right_inv Y := CStarMatrix.ext fun a b ↦ by
    change eB (eB.symm (CStarMatrix.ofMatrix fun p q ↦
      Y (finProdFinEquiv ((finProdFinEquiv.symm a).1, p))
        (finProdFinEquiv ((finProdFinEquiv.symm b).1, q))))
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = Y a b
    rw [eB.apply_symm_apply]
    change Y (finProdFinEquiv (finProdFinEquiv.symm a))
      (finProdFinEquiv (finProdFinEquiv.symm b)) = Y a b
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_mul' X Y := CStarMatrix.ext fun a b ↦ by
    change eB ((X * Y) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 =
      ((CStarMatrix.ofMatrix fun a' b' ↦
          eB (X (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
            (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2) *
        (CStarMatrix.ofMatrix fun a' b' ↦
          eB (Y (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
            (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2)) a b
    have hlhs : eB ((X * Y) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
          (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 =
        ∑ k : Fin n, ∑ r : Fin N,
          eB (X (finProdFinEquiv.symm a).1 k) (finProdFinEquiv.symm a).2 r *
            eB (Y k (finProdFinEquiv.symm b).1) r (finProdFinEquiv.symm b).2 := by
      rw [CStarMatrix.mul_apply, map_sum, CStarMatrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, CStarMatrix.mul_apply]
    let g : Fin n × Fin N → R := fun p ↦
      eB (X (finProdFinEquiv.symm a).1 p.1) (finProdFinEquiv.symm a).2 p.2 *
        eB (Y p.1 (finProdFinEquiv.symm b).1) p.2 (finProdFinEquiv.symm b).2
    rw [hlhs, CStarMatrix.mul_apply]
    exact (Fintype.sum_prod_type g).symm.trans
      (Fintype.sum_equiv finProdFinEquiv.symm
        (fun c : Fin (n * N) ↦
          (CStarMatrix.ofMatrix fun a' b' ↦
            eB (X (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
              (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2) a c *
          (CStarMatrix.ofMatrix fun a' b' ↦
            eB (Y (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
              (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2) c b)
        g (fun _ ↦ rfl)).symm
  map_add' X Y := CStarMatrix.ext fun a b ↦ by
    change eB (X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 +
        Y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = _
    rw [map_add]; rfl
  map_smul' c X := CStarMatrix.ext fun a b ↦ by
    change eB (c • X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = _
    rw [map_smul]; rfl
  map_star' X := CStarMatrix.ext fun a b ↦ by
    change eB (star (X (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).1))
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = _
    rw [map_star]; rfl

/-- Unital matrix stability on `NK1`: for every $N \ge 1$ and unital $C^*$-algebra $R$, the
top-left corner embedding $R \to \mathrm{M}_N(R)$ induces a bijection on `NK1`. -/
theorem nk1_cstarMatrixTopLeft_bijective (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    Function.Bijective (NK1.map (cstarMatrixTopLeft N R)) :=
  (nk1_map_bijective_iff_nonUnitalK1 (cornerInclusion R N)).mpr
    (NonUnitalK1.map_cornerInclusion_bijective_nonunital R N)

/-- Nonunital matrix stability on `NK1`: for every $N \ge 1$, the top-left embedding
$A \to \mathrm{M}_N^{\mathrm{nu}}(A)$ induces a bijection on $NK_1$. -/
theorem nk1_nonUnitalMatrixTopLeft_bijective (N : ℕ) [NeZero N] (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Function.Bijective (NK1.map (nonUnitalMatrixTopLeft N A)) := by
  have hbridge : Function.Bijective (NK1.map (cstarMatrixToNonUnitalMatrix N A)) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨NK1.map (nonUnitalMatrixToCStarMatrix N A),
        fun x ↦ by
          rw [← AddMonoidHom.comp_apply, ← NK1.map_comp,
            nonUnitalMatrixToCStarMatrix_comp_cstarMatrixToNonUnitalMatrix, NK1.map_id,
            AddMonoidHom.id_apply],
        fun y ↦ by
          rw [← AddMonoidHom.comp_apply, ← NK1.map_comp,
            cstarMatrixToNonUnitalMatrix_comp_nonUnitalMatrixToCStarMatrix, NK1.map_id,
            AddMonoidHom.id_apply]⟩
  have hcorn : Function.Bijective (NK1.map (cornerInclusion A N)) :=
    (nk1_map_bijective_iff_nonUnitalK1 (cornerInclusion A N)).mpr
      (NonUnitalK1.map_cornerInclusion_bijective_nonunital A N)
  change Function.Bijective
    (NK1.map ((cstarMatrixToNonUnitalMatrix N A).comp (cornerInclusion A N)))
  rw [NK1.map_comp]
  exact hbridge.comp hcorn

end MatrixStability

/-! ### Section 2: Intrinsic Polar Unitary Approximation -/

section PolarUnitary

variable {R : Type*} [CStarAlgebra R]

/-- Every real spectral value of a self-adjoint element $s$ with $\|s - 1\| < 1$ is positive. -/
lemma spectrum_pos_of_norm_sub_one_lt_one {s : R} (hs : IsSelfAdjoint s)
    (h1 : ‖s - 1‖ < 1) {t : ℝ} (ht : t ∈ spectrum ℝ s) : 0 < t := by
  have hsub : s - 1 = cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s := by
    rw [cfc_sub (fun x : ℝ ↦ x) (1 : ℝ → ℝ) s continuousOn_id continuousOn_const,
      cfc_id' ℝ s hs, cfc_one ℝ s]
  have hle : |t - 1| ≤ ‖s - 1‖ := by
    rw [← Real.norm_eq_abs, hsub]
    exact norm_apply_le_norm_cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s ht
      (continuousOn_id.sub continuousOn_const) hs
  linarith [(abs_le.mp hle).1]

/-- The map $t \mapsto t^{-1/2}$ is continuous on the real spectrum of a self-adjoint element $s$
with $\|s - 1\| < 1$. -/
lemma inv_sqrt_continuousOn_spectrum {s : R} (hs : IsSelfAdjoint s) (h1 : ‖s - 1‖ < 1) :
    ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ s) :=
  ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun _ ht ↦
    ne_of_gt (Real.sqrt_pos.mpr (spectrum_pos_of_norm_sub_one_lt_one hs h1 ht))

/-- Any element $a$ of a unital $C^*$-algebra with $\|a - 1\| < 1$ is a unit. -/
lemma isUnit_of_norm_sub_one_lt_one {a : R} (ha : ‖a - 1‖ < 1) : IsUnit a := by
  have h : ‖(1 : R) - a‖ < 1 := by rwa [norm_sub_rev]
  have hu : IsUnit (1 - (1 - a)) := isUnit_one_sub_of_norm_lt_one h
  rwa [sub_sub_cancel] at hu

/-- Intrinsic polar unitary $b (b^* b)^{-1/2} \in \mathcal{U}(R)$ for any element $b$ with
$\|b^* b - 1\| < 1$ and $\|b b^* - 1\| < 1$. -/
@[expose] noncomputable def polarUnitary (b : R)
    (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1) : unitary R :=
  ⟨b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b), by
    set s : R := star b * b
    have hs : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self b
    set h : R := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s
    have hcont := inv_sqrt_continuousOn_spectrum hs h1
    have hh_sa : IsSelfAdjoint h :=
      IsSelfAdjoint.cfc (f := fun t : ℝ ↦ (Real.sqrt t)⁻¹) (a := s)
    have hcomm : Commute h s := Commute.cfc_real (Commute.refl s) _
    have hhs : h * s * h = 1 := by
      rw [mul_assoc, hcomm.symm.eq, ← mul_assoc]
      have hsq : h * h * s =
          cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t) s := by
        have hhh : h * h = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) s :=
          (cfc_mul (fun t : ℝ ↦ (Real.sqrt t)⁻¹)
            (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s hcont hcont).symm
        calc h * h * s
            = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) s *
                cfc (fun t : ℝ ↦ t) s := by rw [hhh, cfc_id' ℝ s hs]
          _ = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t) s :=
                (cfc_mul (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹)
                  (fun t : ℝ ↦ t) s (hcont.mul hcont) continuousOn_id).symm
      rw [hsq]
      have heq : Set.EqOn
          (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t) (1 : ℝ → ℝ)
          (spectrum ℝ s) := fun t ht ↦ by
        have ht0 : 0 < t := spectrum_pos_of_norm_sub_one_lt_one hs h1 ht
        have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
        have hne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
        change (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1
        field_simp [hne]; rw [sq, hsqt]
      rw [cfc_congr heq, cfc_one ℝ s]
    have hisom : star (b * h) * (b * h) = 1 := by
      rw [star_mul, hh_sa.star_eq, mul_assoc, ← mul_assoc (star b), ← mul_assoc h]
      exact hhs
    have hb_unit : IsUnit b := by
      obtain ⟨u1, hu1⟩ := isUnit_of_norm_sub_one_lt_one h1
      obtain ⟨u2, hu2⟩ := isUnit_of_norm_sub_one_lt_one h2
      refine ⟨⟨b, star b * (↑u2⁻¹ : R), ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, ← hu2]; exact u2.mul_inv
      · have hl : ((↑u1⁻¹ : R) * star b) * b = 1 := by
          rw [mul_assoc]; change (↑u1⁻¹ : R) * s = 1; rw [← hu1]; exact u1.inv_mul
        calc star b * (↑u2⁻¹ : R) * b = 1 * (star b * (↑u2⁻¹ : R) * b) := (one_mul _).symm
          _ = ((↑u1⁻¹ : R) * star b * b) * (star b * (↑u2⁻¹ : R) * b) := by rw [hl]
          _ = (↑u1⁻¹ : R) * star b * (b * (star b * (↑u2⁻¹ : R))) * b := by
                simp [mul_assoc]
          _ = (↑u1⁻¹ : R) * star b * 1 * b := by
              rw [← mul_assoc b, ← hu2, Units.mul_inv]
          _ = 1 := by rw [mul_one, hl]
    have hh_unit : IsUnit h := by
      refine ⟨⟨h, h * s, ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, mul_assoc h h s, hcomm.eq, ← mul_assoc, hhs]
      · exact hhs
    have hbh_unit : IsUnit (b * h) := hb_unit.mul hh_unit
    rw [Unitary.mem_iff]
    refine ⟨hisom, ?_⟩
    obtain ⟨w, hw⟩ := hbh_unit
    have hstar_eq : star (b * h) = (↑w⁻¹ : R) := by
      calc star (b * h) = star (b * h) * (b * h * (↑w⁻¹ : R)) := by
            rw [← hw, Units.mul_inv, mul_one]
        _ = (star (b * h) * (b * h)) * (↑w⁻¹ : R) := (mul_assoc _ _ _).symm
        _ = (↑w⁻¹ : R) := by rw [hisom, one_mul]
    rw [hstar_eq, ← hw]; exact w.mul_inv⟩

/-- Underlying element formula for `polarUnitary`. -/
lemma coe_polarUnitary (b : R) (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1) :
    (polarUnitary b h1 h2 : R) = b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b) := rfl

/-- Unital $*$-homomorphisms commute with `polarUnitary`. -/
lemma map_polarUnitary {S : Type*} [CStarAlgebra S]
    (φ : R →⋆ₐ[ℂ] S) (b : R)
    (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1)
    (h1' : ‖star (φ b) * φ b - 1‖ < 1) (h2' : ‖φ b * star (φ b) - 1‖ < 1) :
    Unitary.mapStarAlgHom φ (polarUnitary b h1 h2) = polarUnitary (φ b) h1' h2' := by
  apply Subtype.ext
  change φ (b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b)) =
    φ b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star (φ b) * φ b)
  rw [map_mul, StarAlgHom.map_cfc φ (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b)
    (hf := inv_sqrt_continuousOn_spectrum (IsSelfAdjoint.star_mul_self b) h1)
    (hφa := by rw [map_mul, map_star]; exact IsSelfAdjoint.star_mul_self (φ b)),
    map_mul, map_star]

/-- If $\|b - u\| < 1/4$ for a unitary $u$, then both $\|b^* b - 1\|$ and $\|b b^* - 1\|$ are
strictly less than $9/16$. -/
lemma norm_star_mul_sub_one_lt_of_close_unitary (b : R) (u : unitary R)
    (hbu : ‖b - (u : R)‖ < 1 / 4) :
    ‖star b * b - 1‖ < 9 / 16 ∧ ‖b * star b - 1‖ < 9 / 16 := by
  have hu_le : ‖(u : R)‖ ≤ 1 := by
    by_cases hnt : Nontrivial R
    · exact le_of_eq (CStarRing.norm_coe_unitary u)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim (u : R) 0, norm_zero]; norm_num
  have hb_le : ‖b‖ ≤ 5 / 4 := by
    calc ‖b‖ = ‖(u : R) + (b - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(u : R)‖ + ‖b - (u : R)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 4 := by linarith
      _ = 5 / 4 := by norm_num
  constructor
  · have heq : star b * b - 1 = star (b - (u : R)) * b + star (u : R) * (b - (u : R)) := by
      rw [star_sub, sub_mul, mul_sub, sub_add_sub_cancel, u.property.1]
    rw [heq]
    calc ‖star (b - (u : R)) * b + star (u : R) * (b - (u : R))‖
        ≤ ‖star (b - (u : R)) * b‖ + ‖star (u : R) * (b - (u : R))‖ := norm_add_le _ _
      _ ≤ ‖star (b - (u : R))‖ * ‖b‖ + ‖star (u : R)‖ * ‖b - (u : R)‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ = ‖b - (u : R)‖ * ‖b‖ + ‖(u : R)‖ * ‖b - (u : R)‖ := by
            rw [norm_star, norm_star]
      _ < (1 / 4) * (5 / 4) + 1 * (1 / 4) := by
            nlinarith [norm_nonneg (b - (u : R)), norm_nonneg b]
      _ = 9 / 16 := by norm_num
  · have heq : b * star b - 1 = (b - (u : R)) * star b + (u : R) * star (b - (u : R)) := by
      rw [star_sub, sub_mul, mul_sub, sub_add_sub_cancel, u.property.2]
    rw [heq]
    calc ‖(b - (u : R)) * star b + (u : R) * star (b - (u : R))‖
        ≤ ‖(b - (u : R)) * star b‖ + ‖(u : R) * star (b - (u : R))‖ := norm_add_le _ _
      _ ≤ ‖b - (u : R)‖ * ‖star b‖ + ‖(u : R)‖ * ‖star (b - (u : R))‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ = ‖b - (u : R)‖ * ‖b‖ + ‖(u : R)‖ * ‖b - (u : R)‖ := by
            rw [norm_star, norm_star]
      _ < (1 / 4) * (5 / 4) + 1 * (1 / 4) := by
            nlinarith [norm_nonneg (b - (u : R)), norm_nonneg b]
      _ = 9 / 16 := by norm_num

/-- Quantitative distance estimate for `polarUnitary`: if `‖b - u‖ < 1 / 4`, then
`‖polarUnitary b - u‖ ≤ 5 * ‖b - u‖`. -/
theorem norm_polarUnitary_sub_le (b : R) (u : unitary R) (hbu : ‖b - (u : R)‖ < 1 / 4)
    (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1) :
    ‖(polarUnitary b h1 h2 : R) - (u : R)‖ ≤ 5 * ‖b - (u : R)‖ := by
  set r := ‖b - (u : R)‖
  have hu_le : ‖(u : R)‖ ≤ 1 := by
    by_cases hnt : Nontrivial R
    · exact le_of_eq (CStarRing.norm_coe_unitary u)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim (u : R) 0, norm_zero]; norm_num
  have hb_le : ‖b‖ ≤ 5 / 4 := by
    calc ‖b‖ = ‖(u : R) + (b - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(u : R)‖ + r := norm_add_le _ _
      _ ≤ 5 / 4 := by linarith
  set s : R := star b * b
  have hs : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self b
  have hs_le : ‖s - 1‖ ≤ (9 / 4) * r := by
    have heq : s - 1 = star (b - (u : R)) * b + star (u : R) * (b - (u : R)) := by
      rw [star_sub, sub_mul, mul_sub, sub_add_sub_cancel, u.property.1]
    rw [heq]
    calc ‖star (b - (u : R)) * b + star (u : R) * (b - (u : R))‖
        ≤ ‖star (b - (u : R))‖ * ‖b‖ + ‖star (u : R)‖ * r :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = r * ‖b‖ + ‖(u : R)‖ * r := by rw [norm_star, norm_star]
      _ ≤ r * (5 / 4) + 1 * r := by nlinarith [norm_nonneg (b - (u : R))]
      _ = (9 / 4) * r := by ring
  have hs_lt : ‖s - 1‖ < 9 / 16 := by linarith
  set h : R := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s
  have hcont := inv_sqrt_continuousOn_spectrum hs h1
  have hh_sub : ‖h - 1‖ ≤ 3 * r := by
    rw [show h - 1 = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ - (1 : ℝ → ℝ) t) s by
      rw [cfc_sub _ (1 : ℝ → ℝ) s hcont continuousOn_const, cfc_one ℝ s]]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht_bound : |t - 1| ≤ ‖s - 1‖ := by
      have hsub : s - 1 = cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s := by
        rw [cfc_sub (fun x : ℝ ↦ x) (1 : ℝ → ℝ) s continuousOn_id continuousOn_const,
          cfc_id' ℝ s hs, cfc_one ℝ s]
      rw [← Real.norm_eq_abs, hsub]
      exact norm_apply_le_norm_cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s ht
        (continuousOn_id.sub continuousOn_const) hs
    have ht_gt : (1 / 4 : ℝ) < t := by linarith [(abs_le.mp ht_bound).1]
    have hsq_gt : (1 / 2 : ℝ) < Real.sqrt t := by
      have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h14]
      exact Real.sqrt_lt_sqrt (by norm_num) ht_gt
    have hsq_pos : 0 < Real.sqrt t := by linarith
    have hdenom_gt : (3 / 4 : ℝ) < Real.sqrt t * (1 + Real.sqrt t) := by nlinarith
    have hident : ((Real.sqrt t)⁻¹ - 1) * (Real.sqrt t * (1 + Real.sqrt t)) = 1 - t := by
      have hne : Real.sqrt t ≠ 0 := hsq_pos.ne'
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
      field_simp [hne]; nlinarith
    have habs : |(Real.sqrt t)⁻¹ - 1| * (Real.sqrt t * (1 + Real.sqrt t)) = |t - 1| := by
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt t * (1 + Real.sqrt t)),
        ← abs_mul, hident, abs_sub_comm]
    rw [Real.norm_eq_abs]
    change |(Real.sqrt t)⁻¹ - 1| ≤ 3 * r
    nlinarith [abs_nonneg ((Real.sqrt t)⁻¹ - 1)]
  rw [coe_polarUnitary]
  calc ‖b * h - (u : R)‖ = ‖b * (h - 1) + (b - (u : R))‖ := by
        rw [mul_sub, mul_one, sub_add_sub_cancel]
    _ ≤ ‖b * (h - 1)‖ + r := norm_add_le _ _
    _ ≤ ‖b‖ * ‖h - 1‖ + r := by gcongr; exact norm_mul_le _ _
    _ ≤ (5 / 4) * (3 * r) + r := by nlinarith [norm_nonneg (h - 1)]
    _ ≤ 5 * r := by linarith [norm_nonneg (b - (u : R))]

end PolarUnitary

end CStarAlgebra
