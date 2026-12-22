module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import PaperLib.Analysis.CStarModelTheory.Bidual
public import PaperLib.Analysis.CStarModelTheory.LpProduct

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Weak Conditional Expectations, WEP, QWEP, Arveson Extension, and Injectivity of $\mathcal{B}(H)$

This module formalizes weak conditional expectations, relative weak injectivity, Lance's weak
expectation property (WEP), and Kirchberg's QWEP for unital C*-algebras, together with three
unconditional injectivity theorems:

1. **Arveson's Extension Theorem for $M_k(\mathbb{C})$**
   (`CStarAlgebra.arveson_extension_cstarMatrix`), proved via the Choi state and Hahn–Banach.
2. **WEP of $\ell^\infty$-products of matrix algebras**
   (`CStarAlgebra.hasWEP_cstarLpProduct_cstarMatrix_complex`).
3. **Injectivity and WEP of $\mathcal{B}(H)$** (`CStarAlgebra.hasWEP_boundedOperators`), proved by
   finite-dimensional compressions, Arveson extension, and weak-operator ultralimits.

## Main declarations

- `CStarAlgebra.IsWeakConditionalExpectation`, `CStarAlgebra.IsRelativelyWeaklyInjective`,
  `CStarAlgebra.HasWEP`, `CStarAlgebra.HasQWEP`: core predicates and functorial API.
- `CStarAlgebra.arveson_extension_cstarMatrix`, `CStarAlgebra.hasWEP_cstarMatrix_complex`,
  `CStarAlgebra.hasQWEP_cstarMatrix_complex`, `CStarAlgebra.hasWEP_complex`,
  `CStarAlgebra.hasQWEP_complex`, `CStarAlgebra.hasWEP_punit`.
- `CStarAlgebra.cstarLpProduct_nonneg_iff`, `CStarAlgebra.cstarMatrix_cstarLpProduct_nonneg_iff`,
  `CStarAlgebra.hasWEP_cstarLpProduct_cstarMatrix_complex`.
- `CStarAlgebra.hasWEP_boundedOperators`, `CStarAlgebra.hasQWEP_boundedOperators`.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra NNReal Matrix InnerProductSpace
open Filter Topology

namespace CStarAlgebra

/-! ### 1. Weak conditional expectations, relative weak injectivity, WEP, and QWEP -/

section WEPDefinitions

variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- A unital completely positive map $\Phi : B \to A^{**}$ is a weak conditional expectation for
$\iota : A \to B$ if $\Phi(\iota(a)) = \widehat{a}$ for every $a \in A$. -/
def IsWeakConditionalExpectation (ι : A →⋆ₐ[ℂ] B) (Φ : UCPBidualMap B A) : Prop :=
  ∀ a : A, Φ (ι a) = evalBidual A a

@[simp]
lemma isWeakConditionalExpectation_iff {ι : A →⋆ₐ[ℂ] B} {Φ : UCPBidualMap B A} :
    IsWeakConditionalExpectation ι Φ ↔ ∀ a : A, Φ (ι a) = evalBidual A a := Iff.rfl

lemma IsWeakConditionalExpectation.apply {ι : A →⋆ₐ[ℂ] B} {Φ : UCPBidualMap B A}
    (h : IsWeakConditionalExpectation ι Φ) (a : A) : Φ (ι a) = evalBidual A a := h a

lemma IsWeakConditionalExpectation.apply_apply {ι : A →⋆ₐ[ℂ] B} {Φ : UCPBidualMap B A}
    (h : IsWeakConditionalExpectation ι Φ) (a : A) (f : StrongDual ℂ A) :
    Φ (ι a) f = f a := by rw [h a, evalBidual_apply]

/-- Every unital $*$-homomorphism admitting a weak conditional expectation is injective. -/
lemma IsWeakConditionalExpectation.injective {ι : A →⋆ₐ[ℂ] B} {Φ : UCPBidualMap B A}
    (h : IsWeakConditionalExpectation ι Φ) : Function.Injective ι := fun a₁ a₂ h12 ↦
  evalBidual_injective <| by rw [← h a₁, ← h a₂, h12]

/-- A u.c.p. retraction $E : B \to A$ of $\iota : A \to B$ gives a weak conditional expectation. -/
lemma IsWeakConditionalExpectation.of_ucpRetraction {ι : A →⋆ₐ[ℂ] B} (E : UCPMap B A)
    (hE : ∀ a : A, E (ι a) = a) :
    IsWeakConditionalExpectation ι (UCPBidualMap.ofUCPMap E) := fun a ↦ by simp [hE a]

/-- A $*$-homomorphic left inverse $\pi : B \to A$ gives a weak conditional expectation. -/
lemma IsWeakConditionalExpectation.of_leftInverse {ι : A →⋆ₐ[ℂ] B} {π : B →⋆ₐ[ℂ] A}
    (hπ : Function.LeftInverse π ι) :
    IsWeakConditionalExpectation ι (UCPBidualMap.ofStarAlgHom π) := fun a ↦ by simp [hπ a]

/-- Normal composition of weak conditional expectations for $j : B \to C$ and $\iota : A \to B$
yields a weak conditional expectation for $j \circ \iota : A \to C$. -/
lemma IsWeakConditionalExpectation.compUCP {ι : A →⋆ₐ[ℂ] B} {j : B →⋆ₐ[ℂ] C}
    {Φ : UCPBidualMap C B} {Ψ : UCPBidualMap B A}
    (hΦ : IsWeakConditionalExpectation j Φ) (hΨ : IsWeakConditionalExpectation ι Ψ) :
    IsWeakConditionalExpectation (j.comp ι) (Ψ.compUCP Φ) := fun a ↦ by
  rw [StarAlgHom.comp_apply, Ψ.compUCP_eq_of_eq_evalBidual Φ (j (ι a)) (ι a) (hΦ (ι a))]
  exact hΨ a

/-- A unital $*$-homomorphism $\iota : A \to B$ is relatively weakly injective if it admits a weak
conditional expectation $\Phi : B \to A^{**}$. -/
def IsRelativelyWeaklyInjective (ι : A →⋆ₐ[ℂ] B) : Prop :=
  ∃ Φ : UCPBidualMap B A, IsWeakConditionalExpectation ι Φ

@[simp]
lemma isRelativelyWeaklyInjective_iff {ι : A →⋆ₐ[ℂ] B} :
    IsRelativelyWeaklyInjective ι ↔ ∃ Φ : UCPBidualMap B A, IsWeakConditionalExpectation ι Φ :=
  Iff.rfl

/-- Every relatively weakly injective $*$-homomorphism is injective. -/
lemma IsRelativelyWeaklyInjective.injective {ι : A →⋆ₐ[ℂ] B}
    (h : IsRelativelyWeaklyInjective ι) : Function.Injective ι := let ⟨_, hΦ⟩ := h; hΦ.injective

/-- Any unital $*$-homomorphism admitting a u.c.p. retraction is relatively weakly injective. -/
lemma IsRelativelyWeaklyInjective.of_ucpRetraction {ι : A →⋆ₐ[ℂ] B} (E : UCPMap B A)
    (hE : ∀ a : A, E (ι a) = a) : IsRelativelyWeaklyInjective ι :=
  ⟨UCPBidualMap.ofUCPMap E, .of_ucpRetraction E hE⟩

/-- Any unital $*$-homomorphism with a $*$-homomorphic left inverse is relatively weakly
injective. -/
lemma IsRelativelyWeaklyInjective.of_leftInverse {ι : A →⋆ₐ[ℂ] B} {π : B →⋆ₐ[ℂ] A}
    (hπ : Function.LeftInverse π ι) : IsRelativelyWeaklyInjective ι :=
  ⟨UCPBidualMap.ofStarAlgHom π, .of_leftInverse hπ⟩

variable (A) in
/-- The identity $*$-homomorphism on a unital C*-algebra is relatively weakly injective. -/
lemma IsRelativelyWeaklyInjective.id : IsRelativelyWeaklyInjective (StarAlgHom.id ℂ A) :=
  .of_leftInverse (π := StarAlgHom.id ℂ A) fun _ ↦ rfl

/-- Every unital $*$-algebra isomorphism is relatively weakly injective. -/
lemma IsRelativelyWeaklyInjective.of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    IsRelativelyWeaklyInjective e.toStarAlgHom :=
  .of_leftInverse (π := e.symm.toStarAlgHom) e.left_inv

/-- Relative weak injectivity is transitive under composition of unital $*$-homomorphisms. -/
lemma IsRelativelyWeaklyInjective.trans {ι : A →⋆ₐ[ℂ] B} {j : B →⋆ₐ[ℂ] C}
    (hι : IsRelativelyWeaklyInjective ι) (hj : IsRelativelyWeaklyInjective j) :
    IsRelativelyWeaklyInjective (j.comp ι) :=
  let ⟨Ψ, hΨ⟩ := hι; let ⟨Φ, hΦ⟩ := hj; ⟨Ψ.compUCP Φ, hΦ.compUCP hΨ⟩

/-- If $j \circ \iota : A \to C$ is relatively weakly injective, then so is $\iota : A \to B$. -/
lemma IsRelativelyWeaklyInjective.of_comp {ι : A →⋆ₐ[ℂ] B} {j : B →⋆ₐ[ℂ] C}
    (h : IsRelativelyWeaklyInjective (j.comp ι)) : IsRelativelyWeaklyInjective ι :=
  let ⟨Φ, hΦ⟩ := h; ⟨Φ.compUCPMap (UCPMap.ofStarAlgHom j), fun a ↦ hΦ a⟩

end WEPDefinitions

section WEPAndQWEP

universe u

/-- A unital C*-algebra $A$ has Lance's weak expectation property (WEP) if every injective unital
$*$-algebra homomorphism $\iota : A \to B$ is relatively weakly injective. -/
def HasWEP (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ ⦃B : Type u⦄ [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B),
    Function.Injective ι → IsRelativelyWeaklyInjective ι

@[simp]
lemma hasWEP_iff {A : Type u} [CStarAlgebra A] :
    HasWEP A ↔ ∀ ⦃B : Type u⦄ [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B),
      Function.Injective ι → IsRelativelyWeaklyInjective ι := Iff.rfl

/-- A unital C*-algebra $A$ has Kirchberg's QWEP if it is the image of a unital C*-algebra with
the WEP under a surjective unital $*$-algebra homomorphism. -/
def HasQWEP (A : Type u) [CStarAlgebra A] : Prop :=
  ∃ (B : Type u) (_ : CStarAlgebra B) (π : B →⋆ₐ[ℂ] A), HasWEP B ∧ Function.Surjective π

@[simp]
lemma hasQWEP_iff {A : Type u} [CStarAlgebra A] :
    HasQWEP A ↔ ∃ (B : Type u) (_ : CStarAlgebra B) (π : B →⋆ₐ[ℂ] A),
      HasWEP B ∧ Function.Surjective π := Iff.rfl

/-- Every unital C*-algebra with the WEP also has the QWEP. -/
lemma HasWEP.hasQWEP {A : Type u} [CStarAlgebra A] (hA : HasWEP A) : HasQWEP A :=
  ⟨A, inferInstance, StarAlgHom.id ℂ A, hA, Function.surjective_id⟩

/-- `HasWEP` is preserved under unital $*$-algebra isomorphisms. -/
lemma HasWEP.of_starAlgEquiv {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hA : HasWEP A) (e : A ≃⋆ₐ[ℂ] B) : HasWEP B := by
  intro C _ ι hι
  obtain ⟨Φ, hΦ⟩ := hA (ι.comp e.toStarAlgHom) (hι.comp e.injective)
  refine ⟨(UCPBidualMap.ofStarAlgHom e.toStarAlgHom).compUCP Φ, fun b ↦ ?_⟩
  have hb : Φ (ι b) = evalBidual A (e.symm b) := by
    rw [show ι b = (ι.comp e.toStarAlgHom) (e.symm b) by simp, hΦ (e.symm b)]
  rw [UCPBidualMap.compUCP_eq_of_eq_evalBidual _ Φ (ι b) (e.symm b) hb]; simp

/-- `HasWEP` is invariant under unital $*$-algebra isomorphisms. -/
lemma hasWEP_congr {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    HasWEP A ↔ HasWEP B := ⟨fun h ↦ h.of_starAlgEquiv e, fun h ↦ h.of_starAlgEquiv e.symm⟩

/-- Quotients of QWEP C*-algebras by surjective unital $*$-homomorphisms have QWEP. -/
lemma HasQWEP.of_surjective {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hA : HasQWEP A) {π : A →⋆ₐ[ℂ] B} (hπ : Function.Surjective π) : HasQWEP B :=
  let ⟨W, _, q, hW, hq⟩ := hA; ⟨W, inferInstance, π.comp q, hW, hπ.comp hq⟩

/-- `HasQWEP` is preserved under unital $*$-algebra isomorphisms. -/
lemma HasQWEP.of_starAlgEquiv {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hA : HasQWEP A) (e : A ≃⋆ₐ[ℂ] B) : HasQWEP B :=
  hA.of_surjective (π := e.toStarAlgHom) e.surjective

/-- `HasQWEP` is invariant under unital $*$-algebra isomorphisms. -/
lemma hasQWEP_congr {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    HasQWEP A ↔ HasQWEP B := ⟨fun h ↦ h.of_starAlgEquiv e, fun h ↦ h.of_starAlgEquiv e.symm⟩

/-- Every subsingleton unital C*-algebra has the WEP. -/
theorem hasWEP_of_subsingleton (A : Type u) [CStarAlgebra A] [Subsingleton A] : HasWEP A := by
  intro B _ ι _
  exact .of_ucpRetraction
    ⟨0, Subsingleton.elim _ _, fun k M _ ↦ by
      rw [show M.map (0 : B →ₗ[ℂ] A) = 0 from by ext i j; exact Subsingleton.elim _ _]⟩
    fun _ ↦ Subsingleton.elim _ _

/-- `PUnit` equipped with any unital C*-algebra structure has the WEP. -/
theorem hasWEP_punit [CStarAlgebra PUnit.{u + 1}] : HasWEP PUnit.{u + 1} :=
  hasWEP_of_subsingleton PUnit.{u + 1}

end WEPAndQWEP

end CStarAlgebra

end

public section

open scoped ComplexOrder CStarAlgebra NNReal Matrix InnerProductSpace
open Filter Topology

namespace CStarAlgebra

universe u

private lemma partialOrder_eq_of_starOrderedRing {R : Type*} [NonUnitalRing R] [StarRing R]
    (o₁ o₂ : PartialOrder R) (h₁ : @StarOrderedRing R _ o₁ _) (h₂ : @StarOrderedRing R _ o₂ _) :
    o₁ = o₂ :=
  PartialOrder.ext fun x y ↦ by
    rw [@StarOrderedRing.le_iff R _ o₁ _ h₁, @StarOrderedRing.le_iff R _ o₂ _ h₂]

/-! ### 2. Arveson's Extension Theorem for $M_k(\mathbb{C})$ -/

section ArvesonExtension

private lemma sum_diag_cstarMatrix_cstarMatrix_nonneg {k : ℕ}
    {N : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin k) (Fin k) ℂ)} (hN : 0 ≤ N) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, N i j i j := by
  rw [StarOrderedRing.nonneg_iff] at hN
  induction hN using AddSubmonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨S, rfl⟩
    have hentry (i j : Fin k) :
        (star S * S) i j i j = ∑ r : Fin k, ∑ t : Fin k, star (S r i t i) * S r j t j := by
      let evalIJ : CStarMatrix (Fin k) (Fin k) ℂ →+ ℂ :=
        { toFun := fun M ↦ M i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      rw [show (star S * S) i j = ∑ r : Fin k, star (S r i) * S r j by
            simp [CStarMatrix.mul_apply, CStarMatrix.star_apply],
          show (∑ r : Fin k, star (S r i) * S r j) i j =
            ∑ r : Fin k, (star (S r i) * S r j) i j from
              map_sum evalIJ (fun r ↦ star (S r i) * S r j) Finset.univ]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    have hident : (∑ i : Fin k, ∑ j : Fin k, (star S * S) i j i j) =
        ∑ r : Fin k, ∑ t : Fin k,
          star (∑ i : Fin k, S r i t i) * (∑ j : Fin k, S r j t j) := by
      simp_rw [hentry, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hident]
    exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun t _ ↦
      star_mul_self_nonneg (∑ i : Fin k, S r i t i)
  | zero => simp
  | add _ _ _ _ hX hY =>
    simp only [CStarMatrix.add_apply, Finset.sum_add_distrib]
    exact add_nonneg hX hY

private def cstarMatrixBlockEquiv (m k : ℕ) :
    CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin k) (Fin k) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (m * k)) (Fin (m * k)) ℂ where
  toFun N := CStarMatrix.ofMatrix (Matrix.of fun p q ↦
    N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)
  invFun P := CStarMatrix.ofMatrix (Matrix.of fun a b ↦
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ P (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j))))
  left_inv N := by
    ext a b i j; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  right_inv P := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  map_mul' N₁ N₂ := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply]
    let evalIJ : CStarMatrix (Fin k) (Fin k) ℂ →+ ℂ :=
      { toFun := fun M ↦ M (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    rw [show (∑ b : Fin m, N₁ (finProdFinEquiv.symm p).1 b * N₂ b (finProdFinEquiv.symm q).1)
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 =
        ∑ b : Fin m, (N₁ (finProdFinEquiv.symm p).1 b * N₂ b (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 from
          map_sum evalIJ (fun b ↦ N₁ (finProdFinEquiv.symm p).1 b * N₂ b (finProdFinEquiv.symm q).1)
            Finset.univ]
    simp_rw [CStarMatrix.mul_apply]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by simp only [Equiv.symm_apply_apply]
  map_add' _ _ := by ext p q; rfl
  map_smul' _ _ := by ext p q; rfl
  map_star' _ := by ext p q; simp [CStarMatrix.star_apply]

private lemma cstarMatrix_block_nonneg_of_quad_nonneg {m k : ℕ}
    {N : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin k) (Fin k) ℂ)}
    (hHerm : ∀ (p q : Fin m) (i j : Fin k), star (N q p j i) = N p q i j)
    (hQuad : ∀ w : Fin m × Fin k → ℂ,
      0 ≤ ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin k, ∑ j : Fin k,
        star (w (p, i)) * N p q i j * w (q, j)) : 0 ≤ N := by
  have hle : 0 ≤ cstarMatrixBlockEquiv m k N := by
    rw [cstarMatrix_complex_nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext p q; exact hHerm _ _ _ _, fun v ↦ ?_⟩
    let w : Fin m × Fin k → ℂ := fun x ↦ v (finProdFinEquiv x)
    have houter : star v ⬝ᵥ (CStarMatrix.ofMatrix.symm (cstarMatrixBlockEquiv m k N) *ᵥ v) =
        ∑ x : Fin m × Fin k, ∑ y : Fin m × Fin k, star (w x) * N x.1 y.1 x.2 y.2 * w y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine (Fintype.sum_equiv finProdFinEquiv
        (fun x : Fin m × Fin k ↦ ∑ y : Fin m × Fin k, star (w x) * N x.1 y.1 x.2 y.2 * w y)
        (fun x : Fin (m * k) ↦ ∑ y : Fin (m * k),
          star (v x) * (CStarMatrix.ofMatrix.symm (cstarMatrixBlockEquiv m k N) x y * v y))
        fun x ↦ Fintype.sum_equiv finProdFinEquiv _ _ fun y ↦ by
          simp only [w, cstarMatrixBlockEquiv, CStarMatrix.ofMatrix_symm_apply,
            StarAlgEquiv.coe_mk, StarRingEquiv.coe_mk, RingEquiv.coe_mk, Equiv.coe_fn_mk,
            CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply, mul_assoc]).symm
    rw [houter, Fintype.sum_prod_type]
    have hdot : (∑ p : Fin m, ∑ i : Fin k, ∑ y : Fin m × Fin k,
        star (w (p, i)) * N p y.1 i y.2 * w y) =
        ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin k, ∑ j : Fin k,
          star (w (p, i)) * N p q i j * w (q, j) :=
      Finset.sum_congr rfl fun p _ ↦ by simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [hdot]; exact hQuad w
  exact (NonUnitalStarAlgHom.map_le_map_iff (cstarMatrixBlockEquiv m k)
    (cstarMatrixBlockEquiv m k).injective).mp (by simpa using hle)

private lemma arveson_choiState_extend {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (ι : A →⋆ₐ[ℂ] B) (hι : Function.Injective ι) (n : ℕ)
    (ψ : UCPMap A (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    ∃ sExt : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) B →ₚ[ℂ] ℂ,
      (∀ M : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) A,
        sExt (CStarMatrix.mapₗ ι.toLinearMap M) =
          ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ψ (M i j) i j) ∧
      (∀ N : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) B, sExt (star N) = star (sExt N)) := by
  let k : ℕ := n + 1
  have hk_nonneg : (0 : ℂ) ≤ (k : ℂ) := by exact_mod_cast Nat.zero_le k
  let sLin : CStarMatrix (Fin k) (Fin k) A →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ (k : ℂ)⁻¹ * ∑ i : Fin k, ∑ j : Fin k, ψ (M i j) i j
      map_add' := fun M N ↦ by
        simp only [CStarMatrix.add_apply, map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c M ↦ by
        simp only [CStarMatrix.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }
  let sPos : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ sLin fun M hM ↦
      mul_nonneg (inv_nonneg.mpr hk_nonneg)
        (sum_diag_cstarMatrix_cstarMatrix_nonneg (ψ.map_cstarMatrix_nonneg k M hM))
  have hs_one : sPos 1 = 1 := by
    change (k : ℂ)⁻¹ * ∑ i : Fin k, ∑ j : Fin k, ψ ((1 : CStarMatrix (Fin k) (Fin k) A) i j) i j = 1
    have hinner (i : Fin k) :
        (∑ j : Fin k, ψ ((1 : CStarMatrix (Fin k) (Fin k) A) i j) i j) = 1 := by
      rw [Fintype.sum_eq_single i]
      · rw [CStarMatrix.one_apply_eq, ψ.map_one, CStarMatrix.one_apply_eq]
      · intro j hj; rw [CStarMatrix.one_apply_ne (Ne.symm hj), map_zero, CStarMatrix.zero_apply]
    simp [hinner]
  let sPC : CStarMatrix (Fin k) (Fin k) A →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass sPos
  let s : StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A) := sPC.toContinuousLinearMap
  have hs_norm : ‖s‖ = 1 := Complex.ofReal_eq_one.mp <| by
    simpa [s, sPC, hs_one] using sPC.ofReal_opNorm_eq_map_one
  let ιK : CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B :=
    CStarMatrix.mapₙₐ ι.toNonUnitalStarAlgHom
  let ιKLin : CStarMatrix (Fin k) (Fin k) A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) B :=
    CStarMatrix.mapₗ ι.toLinearMap
  have hιK_inj : Function.Injective ιKLin := CStarMatrix.map_injective hι
  let P : Submodule ℂ (CStarMatrix (Fin k) (Fin k) B) := LinearMap.range ιKLin
  let eP : CStarMatrix (Fin k) (Fin k) A ≃ₗᵢ[ℂ] P :=
    { LinearEquiv.ofInjective ιKLin hιK_inj with
      norm_map' := NonUnitalStarAlgHom.norm_map ιK hιK_inj }
  let fP : StrongDual ℂ P := s.comp eP.symm.toLinearIsometry.toContinuousLinearMap
  have hfP_norm : ‖fP‖ = 1 := le_antisymm
    (fP.opNorm_le_bound zero_le_one fun x ↦ by
      simpa [fP, hs_norm, eP.symm.norm_map x] using s.le_opNorm (eP.symm x))
    (by
      rw [← hs_norm]
      refine s.opNorm_le_bound (norm_nonneg fP) fun M ↦ ?_
      rw [show s M = fP (eP M) by simp [fP], ← eP.norm_map M]
      exact fP.le_opNorm (eP M))
  obtain ⟨sExt, hsExt_ext, hsExt_norm⟩ := exists_extension_norm_eq P fP
  have hsExt_map (M : CStarMatrix (Fin k) (Fin k) A) : sExt (ιKLin M) = s M := by
    have hsymm : eP.symm ⟨ιKLin M, ⟨M, rfl⟩⟩ = M := eP.symm_apply_apply M
    simpa [fP, hsymm] using hsExt_ext ⟨ιKLin M, ⟨M, rfl⟩⟩
  have hιK_one : ιKLin 1 = 1 := by
    ext i j
    change ι ((1 : CStarMatrix (Fin k) (Fin k) A) i j) = (1 : CStarMatrix (Fin k) (Fin k) B) i j
    simp only [CStarMatrix.one_apply]; split_ifs <;> simp
  have hsExt_mono : Monotone sExt := by
    rw [ContinuousLinearMap.monotone_iff_opNorm_eq_map_one, hsExt_norm, hfP_norm,
      ← hιK_one, hsExt_map 1, show s 1 = sPos 1 from rfl, hs_one, Complex.ofReal_one]
  let sExtPos : CStarMatrix (Fin k) (Fin k) B →ₚ[ℂ] ℂ := ⟨sExt.toLinearMap, hsExt_mono⟩
  refine ⟨sExtPos, hsExt_map, fun N ↦ ?_⟩
  obtain ⟨y, hy_nonneg, -, hy⟩ := CStarAlgebra.exists_sum_four_nonneg N
  have hreal (i : Fin 4) : star (sExt (y i)) = sExt (y i) :=
    (sExtPos.map_nonneg (hy_nonneg i)).isSelfAdjoint.star_eq
  have hy_sa (i : Fin 4) : star (y i) = y i := (hy_nonneg i).isSelfAdjoint.star_eq
  change sExt (star N) = star (sExt N)
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  simp only [map_sum, map_smul, star_sum, star_smul, star_pow, Complex.star_def, Complex.conj_I,
    hy_sa, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, map_pow, Complex.conj_I, ← Complex.star_def, hreal i]

private lemma arveson_choiMap_cp {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (n : ℕ) (sExtPos : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) B →ₚ[ℂ] ℂ)
    (hsExt_star : ∀ N : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) B,
      sExtPos (star N) = star (sExtPos N))
    (ΨLin : B →ₗ[ℂ] CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hΨ_apply : ∀ b i j, ΨLin b i j = ((n + 1 : ℕ) : ℂ) * sExtPos (cstarMatrixSingle (n + 1) i j b))
    (m : ℕ) (M : CStarMatrix (Fin m) (Fin m) B) (hM : 0 ≤ M) :
    0 ≤ M.map ΨLin := by
  let k : ℕ := n + 1
  have hk_nonneg : (0 : ℂ) ≤ (k : ℂ) := by exact_mod_cast Nat.zero_le k
  rw [StarOrderedRing.nonneg_iff] at hM
  change 0 ≤ CStarMatrix.mapₗ ΨLin M
  induction hM using AddSubmonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨S, rfl⟩
    refine cstarMatrix_block_nonneg_of_quad_nonneg ?_ fun w ↦ ?_
    · intro p q i j
      change star (ΨLin ((star S * S) q p) j i) = ΨLin ((star S * S) p q) i j
      rw [hΨ_apply, hΨ_apply]
      have hstarSingle :
          star (cstarMatrixSingle k j i ((star S * S) q p)) =
            cstarMatrixSingle k i j ((star S * S) p q) := by
        ext r t; simp only [CStarMatrix.star_apply, cstarMatrixSingle_apply]
        split_ifs with h1 h2 h2
        · rw [← CStarMatrix.star_apply, (IsSelfAdjoint.star_mul_self S).star_eq]
        · exact absurd ⟨h1.2, h1.1⟩ h2
        · exact absurd ⟨h2.2, h2.1⟩ h1
        · exact star_zero B
      rw [star_mul', show star (k : ℂ) = (k : ℂ) by simp, ← hsExt_star, hstarSingle]
    · let x : Fin m → Fin k → B := fun r i ↦ ∑ p : Fin m, w (p, i) • S r p
      let T : Fin m → CStarMatrix (Fin k) (Fin k) B := fun r ↦
        CStarMatrix.ofMatrix (Matrix.of fun t j ↦ if t = (0 : Fin (n + 1)) then x r j else 0)
      have hgram (r : Fin m) (i j : Fin k) : (star (T r) * T r) i j = star (x r i) * x r j := by
        simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, T, CStarMatrix.ofMatrix_apply,
          Matrix.of_apply]
        rw [Fintype.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro t ht; simp [ht]
      let f (p q : Fin m) (i j : Fin k) (r : Fin m) : ℂ :=
        sExtPos (cstarMatrixSingle k i j ((star (w (p, i)) * w (q, j)) • (star (S r p) * S r q)))
      have hentry (p q : Fin m) (i j : Fin k) :
          star (w (p, i)) * (CStarMatrix.mapₗ ΨLin (star S * S)) p q i j * w (q, j) =
            (k : ℂ) * ∑ r : Fin m, f p q i j r := by
        change star (w (p, i)) * ΨLin (∑ r : Fin m, star (S r p) * S r q) i j * w (q, j) = _
        rw [hΨ_apply]
        simp only [f, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hterm (r : Fin m) :
          sExtPos (star (T r) * T r) =
            ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin m, ∑ q : Fin m, f p q i j r := by
        conv_lhs => rw [← sum_cstarMatrixSingle k (star (T r) * T r)]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hgram r i j]
        have hprod : star (x r i) * x r j =
            ∑ p : Fin m, ∑ q : Fin m, (star (w (p, i)) * w (q, j)) • (star (S r p) * S r q) := by
          simp only [x, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
            mul_smul_comm, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]
        rw [hprod, map_sum, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [map_sum, map_sum]
      have hquad_eq :
          (∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin k, ∑ j : Fin k,
            star (w (p, i)) * (CStarMatrix.mapₗ ΨLin (star S * S)) p q i j * w (q, j)) =
          (k : ℂ) * ∑ r : Fin m, sExtPos (star (T r) * T r) := by
        simp_rw [hentry, ← Finset.mul_sum]
        congr 1; simp_rw [hterm]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hquad_eq]
      exact mul_nonneg hk_nonneg <|
        Finset.sum_nonneg fun r _ ↦ sExtPos.map_nonneg (star_mul_self_nonneg (T r))
  | zero => rw [map_zero]
  | add _ _ _ _ hX hY => rw [map_add]; exact add_nonneg hX hY

private lemma arveson_extension_cstarMatrix_succ {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (hι : Function.Injective ι) (n : ℕ)
    (ψ : UCPMap A (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    ∃ Ψ : UCPMap B (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ), ∀ a : A, Ψ (ι a) = ψ a := by
  let k : ℕ := n + 1
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  let oM0 : PartialOrder (CStarMatrix (Fin k) (Fin k) ℂ) := inferInstance
  let sM0 : StarOrderedRing (CStarMatrix (Fin k) (Fin k) ℂ) := inferInstance
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  obtain ⟨sExtPos, hsExt_map, hsExt_star⟩ := arveson_choiState_extend ι hι n ψ
  let ΨLin : B →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
    { toFun := fun b ↦
        CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (k : ℂ) * sExtPos (cstarMatrixSingle k i j b))
      map_add' := fun _ _ ↦ by ext i j; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i j; simp [mul_left_comm] }
  have hΨ_ext (a : A) : ΨLin (ι a) = ψ a := by
    ext i j
    have hsingle :
        cstarMatrixSingle k i j (ι a) =
          CStarMatrix.mapₗ ι.toLinearMap (cstarMatrixSingle k i j a) := by
      ext r t
      change cstarMatrixSingle k i j (ι a) r t = ι (cstarMatrixSingle k i j a r t)
      simp only [cstarMatrixSingle_apply]; split_ifs <;> simp
    change (k : ℂ) * sExtPos (cstarMatrixSingle k i j (ι a)) = ψ a i j
    rw [hsingle, hsExt_map]
    have hsum : (∑ r : Fin k, ∑ t : Fin k, ψ (cstarMatrixSingle k i j a r t) r t) = ψ a i j := by
      rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
      · simp
      · intro t ht; simp [ht]
      · intro r hr; simp [hr]
    rw [hsum, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
  refine ⟨⟨ΨLin, by rw [← map_one ι, hΨ_ext 1, ψ.map_one], fun {oB sB oM sM} m M hM ↦ ?_⟩, hΨ_ext⟩
  obtain rfl := partialOrder_eq_of_starOrderedRing (CStarAlgebra.spectralOrder B) oB
    (CStarAlgebra.spectralOrderedRing B) sB
  obtain rfl := partialOrder_eq_of_starOrderedRing oM0 oM sM0 sM
  exact arveson_choiMap_cp n sExtPos hsExt_star ΨLin (fun _ _ _ ↦ rfl) m M hM

/-- **Arveson's Extension Theorem for $M_k(\mathbb{C})$**: every unital completely positive map
$\psi : A \to M_k(\mathbb{C})$ extends along any injective unital $*$-homomorphism
$\iota : A \hookrightarrow B$ to a unital completely positive map $\Psi : B \to M_k(\mathbb{C})$. -/
theorem arveson_extension_cstarMatrix {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (hι : Function.Injective ι) (k : ℕ)
    (ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ)) :
    ∃ Ψ : UCPMap B (CStarMatrix (Fin k) (Fin k) ℂ), ∀ a : A, Ψ (ι a) = ψ a := by
  cases k with
  | zero =>
    refine ⟨⟨0, by ext i; exact i.elim0, fun m M _ ↦ ?_⟩, fun a ↦ by ext i; exact i.elim0⟩
    rw [show M.map (0 : B →ₗ[ℂ] CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 from by
      ext p q i; exact i.elim0]
  | succ n => exact arveson_extension_cstarMatrix_succ ι hι n ψ

/-- Every finite-dimensional complex matrix C*-algebra $M_k(\mathbb{C})$ has the WEP. -/
theorem hasWEP_cstarMatrix_complex (k : ℕ) : HasWEP (CStarMatrix (Fin k) (Fin k) ℂ) := by
  intro B _ ι hι
  obtain ⟨Ψ, hΨ⟩ := arveson_extension_cstarMatrix ι hι k (UCPMap.id _)
  exact .of_ucpRetraction Ψ hΨ

/-- Every finite-dimensional complex matrix C*-algebra $M_k(\mathbb{C})$ has the QWEP. -/
theorem hasQWEP_cstarMatrix_complex (k : ℕ) : HasQWEP (CStarMatrix (Fin k) (Fin k) ℂ) :=
  (hasWEP_cstarMatrix_complex k).hasQWEP

/-- $\mathbb{C}$ has the weak expectation property (WEP). -/
theorem hasWEP_complex : HasWEP ℂ :=
  (hasWEP_cstarMatrix_complex 1).of_starAlgEquiv (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm

/-- $\mathbb{C}$ has Kirchberg's QWEP. -/
theorem hasQWEP_complex : HasQWEP ℂ := hasWEP_complex.hasQWEP

end ArvesonExtension

/-! ### 3. Unconditional WEP of $\ell^\infty$-products of matrix algebras -/

section LpProductMatrixWEP

/-- An element of `CStarLpProduct A` is nonnegative iff every coordinate is nonnegative. -/
theorem cstarLpProduct_nonneg_iff {I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)]
    [PartialOrder (CStarLpProduct A)] [StarOrderedRing (CStarLpProduct A)]
    [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)] (x : CStarLpProduct A) :
    0 ≤ x ↔ ∀ i : I, 0 ≤ x i := by
  refine ⟨fun hx i ↦ by simpa using OrderHomClass.mono (CStarLpProduct.projStarAlgHom i) hx,
    fun hx ↦ ?_⟩
  have hsqrt : ∀ i : I, ∃ s : A i, IsSelfAdjoint s ∧ s * s = x i ∧ ‖s‖ ≤ Real.sqrt ‖x‖ := fun i ↦ by
    obtain ⟨s, hs_sa, -, hs_mul⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
      (.of_nonneg (hx i)) (.nnreal_of_nonneg (hx i))
    refine ⟨s, hs_sa, hs_mul, Real.le_sqrt_of_sq_le ?_⟩
    rw [sq, ← CStarRing.norm_star_mul_self, hs_sa.star_eq, hs_mul]
    exact CStarLpProduct.norm_apply_le x i
  choose s hs_sa hs_mul hs_norm using hsqrt
  let S : CStarLpProduct A := CStarLpProduct.ofFun s ⟨Real.sqrt ‖x‖, hs_norm⟩
  rw [show x = star S * S from by ext i; simp [S, (hs_sa i).star_eq, hs_mul i]]
  exact star_mul_self_nonneg S

/-- A matrix over `CStarLpProduct A` is positive iff every coordinate matrix is positive. -/
theorem cstarMatrix_cstarLpProduct_nonneg_iff {I : Type*} {A : I → Type*}
    [∀ i, CStarAlgebra (A i)] [PartialOrder (CStarLpProduct A)]
    [StarOrderedRing (CStarLpProduct A)] [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]
    {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) (CStarLpProduct A)) :
    0 ≤ M ↔ ∀ i : I, 0 ≤ M.map (CStarLpProduct.projStarAlgHom i) := by
  refine ⟨fun hM i ↦ CompletelyPositiveMapClass.map_cstarMatrix_nonneg'
      (CStarLpProduct.projStarAlgHom i) k M hM, fun hM ↦ ?_⟩
  let _ := CStarAlgebra.spectralOrder (CStarLpProduct fun i : I ↦ CStarMatrix (Fin k) (Fin k) (A i))
  let _ := CStarAlgebra.spectralOrderedRing
    (CStarLpProduct fun i : I ↦ CStarMatrix (Fin k) (Fin k) (A i))
  let evalMat : CStarMatrix (Fin k) (Fin k) (CStarLpProduct A) →⋆ₐ[ℂ]
      CStarLpProduct (fun i : I ↦ CStarMatrix (Fin k) (Fin k) (A i)) :=
    { toFun := fun N ↦ CStarLpProduct.ofFun (fun i ↦ N.map (CStarLpProduct.projStarAlgHom i))
        ⟨‖N‖, fun i ↦ NonUnitalStarAlgHom.norm_apply_le
          (CStarMatrix.mapₙₐ (CStarLpProduct.projStarAlgHom i).toNonUnitalStarAlgHom) N⟩
      map_one' := by
        ext i r t; simp only [CStarLpProduct.ofFun_apply, CStarMatrix.map_apply,
          CStarLpProduct.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl
      map_mul' := fun N₁ N₂ ↦ by
        ext i r t; change (∑ j : Fin k, N₁ r j * N₂ j t) i = ∑ j : Fin k, N₁ r j i * N₂ j t i
        rw [← CStarLpProduct.projStarAlgHom_apply i, map_sum]
        simp [CStarLpProduct.projStarAlgHom_apply]
      map_zero' := by ext i r t; rfl
      map_add' := fun _ _ ↦ by ext i r t; rfl
      commutes' := fun c ↦ by
        ext i r t
        change (algebraMap ℂ (CStarMatrix (Fin k) (Fin k) (CStarLpProduct A)) c r t) i =
          (algebraMap ℂ (CStarMatrix (Fin k) (Fin k) (A i)) c) r t
        simp only [CStarMatrix.algebraMap_apply]; split_ifs <;> rfl
      map_star' := fun _ ↦ by ext i r t; simp [CStarMatrix.star_apply] }
  have heval_inj : Function.Injective evalMat := fun _ _ hN ↦ by
    ext r t i; exact congr_fun (congr_fun (congr_arg (fun x ↦ x i) hN) r) t
  exact (NonUnitalStarAlgHom.map_le_map_iff evalMat heval_inj).mp <| by
    simpa using (cstarLpProduct_nonneg_iff (evalMat M)).mpr hM

/-- Every $\ell^\infty$-product of finite-dimensional complex matrix algebras has the WEP. -/
theorem hasWEP_cstarLpProduct_cstarMatrix_complex {I : Type u} (d : I → ℕ) :
    HasWEP (CStarLpProduct fun i : I ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) := by
  intro B _ ι hι
  choose Ψ hΨ using fun i : I ↦ arveson_extension_cstarMatrix ι hι (d i)
    (UCPMap.ofStarAlgHom (CStarLpProduct.projStarAlgHom i))
  let EL : B →ₗ[ℂ] CStarLpProduct (fun i : I ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :=
    { toFun := fun b ↦ CStarLpProduct.ofFun (fun i ↦ Ψ i b) ⟨‖b‖, fun i ↦ (Ψ i).norm_apply_le b⟩
      map_add' := fun b₁ b₂ ↦ CStarLpProduct.ext fun i ↦ map_add (Ψ i) b₁ b₂
      map_smul' := fun c b ↦ CStarLpProduct.ext fun i ↦ map_smul (Ψ i) c b }
  refine .of_ucpRetraction
    ⟨EL, CStarLpProduct.ext fun i ↦ (Ψ i).map_one, fun k M hM ↦ ?_⟩
    fun x ↦ CStarLpProduct.ext fun i ↦ hΨ i x
  rw [cstarMatrix_cstarLpProduct_nonneg_iff]
  intro i
  rw [show (M.map EL).map (CStarLpProduct.projStarAlgHom i) = M.map (Ψ i) by ext r t; rfl]
  exact (Ψ i).map_cstarMatrix_nonneg k M hM

/-- Every $\ell^\infty$-product of finite-dimensional complex matrix algebras has the QWEP. -/
theorem hasQWEP_cstarLpProduct_cstarMatrix_complex {I : Type u} (d : I → ℕ) :
    HasQWEP (CStarLpProduct fun i : I ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :=
  (hasWEP_cstarLpProduct_cstarMatrix_complex d).hasQWEP

end LpProductMatrixWEP

/-! ### 4. Unconditional injectivity and WEP of $\mathcal{B}(H)$ -/

section BoundedOperatorsWEP

private noncomputable def cstarMatrixToCLM {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) :
    PiLp 2 (fun _ : Fin k ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K) :=
  let eLp := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ K)
  ∑ i : Fin k, ∑ j : Fin k,
    (eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : Fin k ↦ K) i)).comp
      ((M i j).comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ K) j).comp
        eLp.toContinuousLinearMap))

private lemma cstarMatrixToCLM_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K))
    (v : PiLp 2 (fun _ : Fin k ↦ K)) (r : Fin k) :
    cstarMatrixToCLM M v r = ∑ j : Fin k, M r j (v j) := by
  let eLp := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ K)
  let ev : PiLp 2 (fun _ : Fin k ↦ K) →+ K :=
    { toFun := fun u ↦ u r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum : cstarMatrixToCLM M v r =
      ∑ i : Fin k, ∑ j : Fin k, Pi.single (M := fun _ : Fin k ↦ K) i (M i j (v j)) r := by
    simp only [cstarMatrixToCLM, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply]
    change ev (∑ i : Fin k, ∑ j : Fin k,
      (eLp.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℂ (fun _ : Fin k ↦ K) i)) (M i j (v j))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_sum ev _ _
  rw [hsum, Fintype.sum_eq_single r]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · intro i hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hi)]

private noncomputable def cstarMatrixCLMEquiv (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K) ≃⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin k ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K)) :=
  let eLp := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ K)
  let singleCLM (j : Fin k) : K →L[ℂ] PiLp 2 (fun _ : Fin k ↦ K) :=
    eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : Fin k ↦ K) j)
  let projCLM (i : Fin k) : PiLp 2 (fun _ : Fin k ↦ K) →L[ℂ] K :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ K) i).comp eLp.toContinuousLinearMap
  let ev (r : Fin k) : PiLp 2 (fun _ : Fin k ↦ K) →+ K :=
    { toFun := fun u ↦ u r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  { toFun := cstarMatrixToCLM
    invFun := fun T ↦
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (projCLM i).comp (T.comp (singleCLM j)))
    left_inv := fun M ↦ by
      ext i j x
      change cstarMatrixToCLM M (singleCLM j x) i = M i j x
      rw [cstarMatrixToCLM_apply, Fintype.sum_eq_single j]
      · change M i j (Pi.single (M := fun _ : Fin k ↦ K) j x j) = M i j x; simp
      · intro r hr; change M i r (Pi.single (M := fun _ : Fin k ↦ K) j x r) = 0
        simp [Pi.single_eq_of_ne hr]
    right_inv := fun T ↦ by
      ext v r; rw [cstarMatrixToCLM_apply]
      have hv : v = ∑ j : Fin k, singleCLM j (v j) := by
        ext i; change v i = ev i (∑ j : Fin k, singleCLM j (v j))
        rw [map_sum, Fintype.sum_eq_single i]
        · change v i = Pi.single (M := fun _ : Fin k ↦ K) i (v i) i; simp
        · intro j hj; change Pi.single (M := fun _ : Fin k ↦ K) j (v j) i = 0
          simp [Pi.single_eq_of_ne (Ne.symm hj)]
      change ∑ j : Fin k, (T (singleCLM j (v j))) r = T v r
      conv_rhs => rw [hv, map_sum]
      exact (map_sum (ev r) (fun j ↦ T (singleCLM j (v j))) Finset.univ).symm
    map_mul' := fun M N ↦ by
      ext v i
      change cstarMatrixToCLM (M * N) v i = cstarMatrixToCLM M (cstarMatrixToCLM N v) i
      rw [cstarMatrixToCLM_apply, cstarMatrixToCLM_apply]
      simp_rw [cstarMatrixToCLM_apply, CStarMatrix.mul_apply, FunLike.coe_sum, Finset.sum_apply,
        map_sum]; exact Finset.sum_comm
    map_add' := fun _ _ ↦ by
      ext v i; simp only [cstarMatrixToCLM_apply, CStarMatrix.add_apply, add_apply, PiLp.add_apply,
        Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by
      ext v i; simp only [cstarMatrixToCLM_apply, CStarMatrix.smul_apply, smul_apply,
        PiLp.smul_apply, Finset.smul_sum]
    map_star' := fun M ↦ by
      change cstarMatrixToCLM (star M) = ContinuousLinearMap.adjoint (cstarMatrixToCLM M)
      rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
      simp only [PiLp.inner_apply, cstarMatrixToCLM_apply, CStarMatrix.star_apply, sum_inner,
        inner_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        ContinuousLinearMap.adjoint_inner_left (M j i) (v i) (u j)).trans Finset.sum_comm }

private lemma cstarMatrixCLMEquiv_inner {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) (v : Fin k → K) :
    ⟪WithLp.toLp 2 v, cstarMatrixCLMEquiv K k M (WithLp.toLp 2 v)⟫_ℂ =
      ∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪v i, cstarMatrixToCLM M (WithLp.toLp 2 v) i⟫_ℂ = ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ
  rw [cstarMatrixToCLM_apply, inner_sum]

private lemma cstarMatrix_clm_nonneg_iff {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [oK : PartialOrder (K →L[ℂ] K)]
    [sK : StarOrderedRing (K →L[ℂ] K)] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) :
    0 ≤ M ↔ ∀ v : Fin k → K, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ := by
  obtain rfl := partialOrder_eq_of_starOrderedRing ContinuousLinearMap.instLoewnerPartialOrder oK
    inferInstance sK
  rw [← NonUnitalStarAlgHom.map_le_map_iff (cstarMatrixCLMEquiv K k)
      (cstarMatrixCLMEquiv K k).injective, map_zero,
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hcompl (z : ℂ) : (z.re : ℂ) = z ∧ 0 ≤ z.re ↔ 0 ≤ starRingEnd ℂ z := by
    rw [Complex.le_def, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im]
    exact ⟨fun ⟨hre, h0⟩ ↦ ⟨h0, by
        have him : z.im = 0 := by simpa using (congr_arg Complex.im hre).symm
        simp [him]⟩,
      fun ⟨h0, him⟩ ↦ ⟨Complex.ext rfl (by simp [neg_eq_zero.mp him.symm]), h0⟩⟩
  refine ⟨fun h v ↦ ?_, fun h u ↦ ?_⟩
  · have hv := (hcompl _).mp (h (WithLp.toLp 2 v))
    rwa [inner_conj_symm, cstarMatrixCLMEquiv_inner] at hv
  · have hu := h (WithLp.ofLp u)
    rw [← cstarMatrixCLMEquiv_inner, ← inner_conj_symm] at hu
    exact (hcompl _).mpr hu

private noncomputable def finiteDimCLMEquivCStarMatrix (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] :
    (F →L[ℂ] F) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ :=
  let toLinEquiv : (F →L[ℂ] F) ≃⋆ₐ[ℂ] (F →ₗ[ℂ] F) :=
    { LinearMap.toContinuousLinearMap.symm with
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun T ↦ congr_arg ContinuousLinearMap.toLinearMap
        (LinearMap.adjoint_toContinuousLinearMap (T : F →ₗ[ℂ] F)).symm }
  (toLinEquiv.trans (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ F))).trans
    CStarMatrix.ofMatrixStarAlgEquiv

private abbrev FinSub (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  { F : Submodule ℂ H // FiniteDimensional ℂ F }

private noncomputable def compressUCP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Submodule ℂ H) [CompleteSpace F] :
    UCPMap (H →L[ℂ] H) (F →L[ℂ] F) where
  toLinearMap :=
    { toFun := fun T ↦ F.orthogonalProjectionOnto.comp (T.comp F.subtypeL)
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  map_one' := ContinuousLinearMap.ext fun x ↦
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  map_cstarMatrix_nonneg' k M hM := by
    rw [cstarMatrix_clm_nonneg_iff]; intro v
    have hEq : (∑ i : Fin k, ∑ j : Fin k, ⟪v i, F.orthogonalProjectionOnto (M i j (v j : H))⟫_ℂ) =
        ∑ i : Fin k, ∑ j : Fin k, ⟪(v i : H), M i j (v j : H)⟫_ℂ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (v i) (M i j (v j : H))
    simpa [hEq] using (cstarMatrix_clm_nonneg_iff M).mp hM (fun i ↦ (v i : H))

/-- Every bounded operator C*-algebra $\mathcal{B}(H) = (H \toL[\mathbb{C}] H)$ on a complex
Hilbert space $H$ is injective in the category of operator systems, and in particular has Lance's
weak expectation property (WEP). -/
theorem hasWEP_boundedOperators (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : HasWEP (H →L[ℂ] H) := by
  intro B _ ι hι
  have hex : ∀ F : FinSub H,
      let _ := F.property; let _ := FiniteDimensional.completeSpace ℂ F.val
      ∃ Φ : UCPMap B (F.val →L[ℂ] F.val), ∀ T : H →L[ℂ] H, Φ (ι T) = compressUCP F.val T :=
          fun F ↦ by
    have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
    let eF := finiteDimCLMEquivCStarMatrix F.val
    obtain ⟨Ψ, hΨ⟩ := arveson_extension_cstarMatrix ι hι (Module.finrank ℂ F.val)
      ((UCPMap.ofStarAlgHom eF.toStarAlgHom).comp (compressUCP F.val))
    exact ⟨(UCPMap.ofStarAlgHom eF.symm.toStarAlgHom).comp Ψ, fun T ↦ by simp [hΨ T]⟩
  choose Φ hΦ using hex
  have _ : Nonempty (FinSub H) := ⟨⟨⊥, inferInstance⟩⟩
  have _ : IsDirectedOrder (FinSub H) := ⟨fun F₁ F₂ ↦ by
    have _ := F₁.property; have _ := F₂.property
    exact ⟨⟨F₁.val ⊔ F₂.val, inferInstance⟩,
      (le_sup_left : F₁.val ≤ F₁.val ⊔ F₂.val), (le_sup_right : F₂.val ≤ F₁.val ⊔ F₂.val)⟩⟩
  let 𝒰 : Ultrafilter (FinSub H) := Ultrafilter.of Filter.atTop
  let g : B → H → H → FinSub H → ℂ := fun b x y F ↦
    let _ := F.property; let _ := FiniteDimensional.completeSpace ℂ F.val
    ⟪F.val.orthogonalProjectionOnto x, Φ F b (F.val.orthogonalProjectionOnto y)⟫_ℂ
  have hg_bound (b : B) (x y : H) (F : FinSub H) : ‖g b x y F‖ ≤ ‖b‖ * ‖x‖ * ‖y‖ := by
    have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (F.val.orthogonalProjectionOnto x)
      (Φ F b (F.val.orthogonalProjectionOnto y))
    have h2 : ‖Φ F b (F.val.orthogonalProjectionOnto y)‖ ≤ ‖b‖ * ‖y‖ := ((Φ F b).le_opNorm _).trans
      (mul_le_mul ((Φ F).norm_apply_le b) (F.val.norm_orthogonalProjectionOnto_apply_le y)
        (norm_nonneg _) (norm_nonneg _))
    calc ‖g b x y F‖ ≤ ‖x‖ * (‖b‖ * ‖y‖) := h1.trans (mul_le_mul
        (F.val.norm_orthogonalProjectionOnto_apply_le x) h2 (norm_nonneg _) (norm_nonneg _))
      _ = ‖b‖ * ‖x‖ * ‖y‖ := by ring
  let q : B → H → H → ℂ := fun b x y ↦ limUnder (𝒰 : Filter (FinSub H)) (g b x y)
  have hq_tendsto (b : B) (x y : H) : Tendsto (g b x y) (𝒰 : Filter (FinSub H)) (𝓝 (q b x y)) := by
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (‖b‖ * ‖x‖ * ‖y‖)).ultrafilter_le_nhds'
      (𝒰.map (g b x y)) (Filter.mem_map.mpr (Filter.Eventually.of_forall fun F ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hg_bound b x y F))
    exact tendsto_nhds_limUnder ⟨z, hz⟩
  have hq_norm (b : B) (x y : H) : ‖q b x y‖ ≤ ‖b‖ * ‖x‖ * ‖y‖ :=
    le_of_tendsto (hq_tendsto b x y).norm (Filter.Eventually.of_forall (hg_bound b x y))
  have hq_add {b b₁ b₂ : B} {x x₁ x₂ y y₁ y₂ : H}
      (h : ∀ F : FinSub H, g b x y F = g b₁ x₁ y₁ F + g b₂ x₂ y₂ F) :
      q b x y = q b₁ x₁ y₁ + q b₂ x₂ y₂ := tendsto_nhds_unique (hq_tendsto b x y) <| by
    convert (hq_tendsto b₁ x₁ y₁).add (hq_tendsto b₂ x₂ y₂) using 1; exact funext h
  have hq_smul {b b' : B} {x x' y y' : H} {c : ℂ}
      (h : ∀ F : FinSub H, g b x y F = c * g b' x' y' F) : q b x y = c * q b' x' y' :=
    tendsto_nhds_unique (hq_tendsto b x y) <| by
      convert (hq_tendsto b' x' y').const_mul c using 1; exact funext h
  let formDualLin (b : B) (y : H) : H →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ star (q b x y)
      map_add' := fun x₁ x₂ ↦ by
        rw [show q b (x₁ + x₂) y = q b x₁ y + q b x₂ y from hq_add fun F ↦ by
          have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
          simp only [g, map_add, inner_add_left], star_add]
      map_smul' := fun c x ↦ by
        rw [show q b (c • x) y = star c * q b x y from hq_smul fun F ↦ by
          have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
          simp only [g, map_smul, inner_smul_left, starRingEnd_apply]]
        simp only [star_mul', star_star, RingHom.id_apply, smul_eq_mul] }
  let formDual (b : B) (y : H) : StrongDual ℂ H :=
    (formDualLin b y).mkContinuous (‖b‖ * ‖y‖) fun x ↦ by
      change ‖star (q b x y)‖ ≤ ‖b‖ * ‖y‖ * ‖x‖; rw [norm_star]; linarith [hq_norm b x y]
  let EFun (b : B) (y : H) : H := (InnerProductSpace.toDual ℂ H).symm (formDual b y)
  have hEFun_inner (b : B) (x y : H) : ⟪x, EFun b y⟫_ℂ = q b x y := by
    have h1 : ⟪EFun b y, x⟫_ℂ = star (q b x y) := InnerProductSpace.toDual_symm_apply
    simpa [inner_conj_symm] using congr_arg star h1
  let EOpLin (b : B) : H →ₗ[ℂ] H :=
    { toFun := EFun b
      map_add' := fun y₁ y₂ ↦ ext_inner_left ℂ fun x ↦ by
        rw [hEFun_inner, inner_add_right, hEFun_inner, hEFun_inner]
        exact hq_add fun F ↦ by
          have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
          simp only [g, map_add, inner_add_right]
      map_smul' := fun c y ↦ ext_inner_left ℂ fun x ↦ by
        rw [hEFun_inner, RingHom.id_apply, inner_smul_right, hEFun_inner]
        exact hq_smul fun F ↦ by
          have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
          simp only [g, map_smul, inner_smul_right] }
  let EOp (b : B) : H →L[ℂ] H :=
    (EOpLin b).mkContinuous ‖b‖ fun y ↦ by
      change ‖EFun b y‖ ≤ ‖b‖ * ‖y‖
      rw [show ‖EFun b y‖ = ‖formDual b y‖ from (InnerProductSpace.toDual ℂ H).symm.norm_map _]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg b) (norm_nonneg y)) _
  have hEOp_inner (b : B) (x y : H) : ⟪x, EOp b y⟫_ℂ = q b x y := hEFun_inner b x y
  have hEOp_ext (T : H →L[ℂ] H) : EOp (ι T) = T := by
    ext y; refine ext_inner_left ℂ fun x ↦ ?_; rw [hEOp_inner]
    let F₀ : FinSub H :=
      ⟨Submodule.span ℂ ({x, y} : Set H),
        FiniteDimensional.span_of_finite ℂ (Set.toFinite ({x, y} : Set H))⟩
    have hev : ∀ᶠ F in (𝒰 : Filter (FinSub H)), g (ι T) x y F = ⟪x, T y⟫_ℂ := by
      refine (Ultrafilter.of_le (Filter.atTop : Filter (FinSub H)))
        (Filter.eventually_atTop.mpr ⟨F₀, fun F hF ↦ ?_⟩)
      have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
      have hxF : x ∈ F.val := hF (Submodule.subset_span (by simp))
      have hyF : y ∈ F.val := hF (Submodule.subset_span (by simp))
      change ⟪F.val.orthogonalProjectionOnto x, Φ F (ι T) (F.val.orthogonalProjectionOnto y)⟫_ℂ = _
      rw [hΦ F T]
      change ⟪F.val.orthogonalProjectionOnto x,
        F.val.orthogonalProjectionOnto (T (F.val.orthogonalProjectionOnto y : H))⟫_ℂ = ⟪x, T y⟫_ℂ
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        congr_arg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxF⟩),
        congr_arg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hyF⟩)]
    exact tendsto_nhds_unique (hq_tendsto (ι T) x y)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  let EL : B →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := EOp
      map_add' := fun b₁ b₂ ↦ by
        ext y; exact ext_inner_left ℂ fun x ↦ by
          rw [hEOp_inner, add_apply, inner_add_right, hEOp_inner, hEOp_inner]
          exact hq_add fun F ↦ by
            have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
            simp only [g, map_add, add_apply, inner_add_right]
      map_smul' := fun c b ↦ by
        ext y; exact ext_inner_left ℂ fun x ↦ by
          rw [hEOp_inner, RingHom.id_apply, smul_apply, inner_smul_right, hEOp_inner]
          exact hq_smul fun F ↦ by
            have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
            simp only [g, map_smul, smul_apply, inner_smul_right] }
  refine .of_ucpRetraction
    ⟨EL, by change EOp 1 = 1; rw [← map_one ι, hEOp_ext 1], fun k M hM ↦ ?_⟩ hEOp_ext
  rw [cstarMatrix_clm_nonneg_iff]; intro v
  rw [show (∑ i : Fin k, ∑ j : Fin k, ⟪v i, (M.map EL) i j (v j)⟫_ℂ) =
      ∑ i : Fin k, ∑ j : Fin k, q (M i j) (v i) (v j) from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      hEOp_inner (M i j) (v i) (v j)]
  have ht : Tendsto (fun F : FinSub H ↦ ∑ i : Fin k, ∑ j : Fin k, g (M i j) (v i) (v j) F)
      (𝒰 : Filter (FinSub H)) (𝓝 (∑ i : Fin k, ∑ j : Fin k, q (M i j) (v i) (v j))) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ hq_tendsto (M i j) (v i) (v j)
  refine ge_of_tendsto ht (Filter.Eventually.of_forall fun F ↦ ?_)
  have _ := F.property; have _ := FiniteDimensional.completeSpace ℂ F.val
  exact (cstarMatrix_clm_nonneg_iff (M.map (Φ F))).mp
    ((Φ F).map_cstarMatrix_nonneg k M hM) (fun i ↦ F.val.orthogonalProjectionOnto (v i))

/-- Every bounded operator C*-algebra $\mathcal{B}(H) = (H \toL[\mathbb{C}] H)$ on a complex
Hilbert space $H$ has Kirchberg's QWEP. -/
theorem hasQWEP_boundedOperators (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : HasQWEP (H →L[ℂ] H) :=
  (hasWEP_boundedOperators H).hasQWEP

end BoundedOperatorsWEP

/-! ### 5. Non-vacuity and non-tautology witnesses -/

section NonVacuity

/-- Concrete non-vacuity of `IsRelativelyWeaklyInjective`: the diagonal inclusion
$\mathbb{C} \hookrightarrow \mathbb{C} \times \mathbb{C}$ is relatively weakly injective. -/
lemma isRelativelyWeaklyInjective_diag_prod_complex :
    IsRelativelyWeaklyInjective ((StarAlgHom.id ℂ ℂ).prod (StarAlgHom.id ℂ ℂ)) :=
  .of_leftInverse (π := StarAlgHom.fst ℂ ℂ ℂ) fun _ ↦ rfl

/-- Concrete non-tautology of `IsRelativelyWeaklyInjective`: the first projection
$\mathbb{C} \times \mathbb{C} \to \mathbb{C}$ is not relatively weakly injective. -/
lemma not_isRelativelyWeaklyInjective_fst_complex :
    ¬ IsRelativelyWeaklyInjective (StarAlgHom.fst ℂ ℂ ℂ) := by
  intro h
  have h01 : ((0 : ℂ), (1 : ℂ)) = ((0 : ℂ), (0 : ℂ)) := h.injective rfl
  exact one_ne_zero (congr_arg Prod.snd h01)

end NonVacuity

end CStarAlgebra
