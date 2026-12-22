module

public import PaperLib.Combinatorics.SimpleGraph.ProperRegularSet
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Regular Sets in Cayley Graphs, Group-Algebra Identities, and Abelian Characters

This module develops the group-algebra, character-theoretic, and parity theory of proper
`(a, b)`-regular sets in Cayley graphs (`SimpleGraph.mulCayley`) and circulant graphs
(`SimpleGraph.circulantGraph`), continuing `PaperLib.Combinatorics.SimpleGraph.ProperRegularSet`:

1. **Indicator sums in group algebras**: `MonoidAlgebra.indicatorSum`, its evaluation and
   homomorphism-lift API, and centrality under conjugation closure.
2. **Cayley graph regularity, group-algebra characterization, and circulant bridge**: degree
   regularity and neighbor finsets of `SimpleGraph.mulCayley`, the `ℤ[G]` characterizations of
   proper `(a, b)`-regular sets (right and conjugation-closed left forms), and graph isomorphisms to
   `SimpleGraph.addCayley` and `SimpleGraph.circulantGraph`.
3. **Abelian character separation and Cayley eigenvalues**: Fourier character separation on finite
   abelian groups (`Finset.eq_of_sum_addChar_eq`, `Finset.eq_of_sum_monoidHom_eq`), adjacency
   eigenvectors, real eigenvalues, and existence of nontrivial characters with eigenvalue `a - b`.
4. **Cayley nonexistence and cyclic parity characterizations**: nonexistence of proper `(1, |S|)`-
   and proper `(0, |S| - 1)`-regular sets under conjugation closure and `3 ≤ |S|`, parity
   obstructions for proper `(0, |S|)`-regular sets on `Multiplicative (ZMod n)`, and classification
   when all generators are odd.
5. **Non-commutative sharpness witness**: a proper `(1, 0)`-regular set on `Equiv.Perm (Fin 3)` with
   `S = {Equiv.swap 0 1}` demonstrating failure of left-multiplication equivalence.

## Main declarations

* `MonoidAlgebra.indicatorSum`, `MonoidAlgebra.indicatorSum_def`,
  `MonoidAlgebra.coeff_indicatorSum`, `MonoidAlgebra.lift_indicatorSum`,
  `MonoidAlgebra.indicatorSum_mul_comm_of_conj_closed`
* `SimpleGraph.mulCayley_adj_iff_mem_of_symm`, `SimpleGraph.mulCayley_neighborFinset`,
  `SimpleGraph.mulCayley_isRegularOfDegree`,
  `SimpleGraph.mulCayley_isProperRegularSet_iff_monoidAlgebra`,
  `SimpleGraph.mulCayley_isProperRegularSet_iff_monoidAlgebra_left`
* `SimpleGraph.mulCayleyAddCayleyIso`, `SimpleGraph.mulCayleyCirculantIso`
* `Finset.eq_of_sum_addChar_eq`, `Finset.eq_of_sum_monoidHom_eq`
* `SimpleGraph.mulCayley_adjMatrix_mulVec_monoidHom`, `SimpleGraph.mulCayley_charEig_im_eq_zero`,
  `SimpleGraph.IsProperRegularSet.exists_nontrivial_monoidHom_sum_ne_zero`,
  `SimpleGraph.IsProperRegularSet.mulCayley_charEig_eq_of_sum_ne_zero`
* `SimpleGraph.not_hasProperRegularSet_one_card_mulCayley`,
  `SimpleGraph.not_hasProperRegularSet_zero_card_sub_one_mulCayley`,
  `SimpleGraph.not_isBipartite_mulCayley_zmod_of_odd_even`,
  `SimpleGraph.not_hasProperRegularSet_zero_card_mulCayley_zmod_of_odd_even`,
  `SimpleGraph.hasProperRegularSet_zero_card_mulCayley_zmod_of_odd`,
  `SimpleGraph.isProperRegularSet_zero_card_mulCayley_zmod_iff`
* `SimpleGraph.isProperRegularSet_mulCayley_perm_three_swap_one_zero`,
  `SimpleGraph.indicatorSum_perm_three_swap_mul_add_eq_zero`,
  `SimpleGraph.indicatorSum_perm_three_swap_mul_ne_mul`,
  `SimpleGraph.indicatorSum_perm_three_swap_left_mul_add_ne_zero`

## References

* A. Abdollahi, J. Bagherian, F. Jafari, M. Khatami, Z. Shokoohi, et al., *Existence of regular
  sets in circulant quartic graphs: a complete characterization*, arXiv:2609.09414 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Group-Algebra Indicator Sums and Conjugation Centrality -/

namespace MonoidAlgebra

section IndicatorSum

variable (R : Type*) [Semiring R] {G : Type*}

/-- The indicator sum `∑ g ∈ A, single g 1` of a finite subset `A : Finset G` in the monoid
algebra `MonoidAlgebra R G`. -/
noncomputable def indicatorSum (A : Finset G) : MonoidAlgebra R G :=
  ∑ g ∈ A, single g 1

/-- Definitional unfolding of `MonoidAlgebra.indicatorSum`. -/
theorem indicatorSum_def (A : Finset G) :
    indicatorSum R A = ∑ g ∈ A, single g 1 := rfl

@[simp]
theorem indicatorSum_empty : indicatorSum R (∅ : Finset G) = 0 := by
  simp [indicatorSum]

@[simp]
theorem indicatorSum_singleton (g : G) : indicatorSum R ({g} : Finset G) = single g 1 := by
  simp [indicatorSum]

@[simp]
theorem coeff_indicatorSum [DecidableEq G] (A : Finset G) (g : G) :
    (indicatorSum R A).coeff g = if g ∈ A then 1 else 0 := by
  rw [indicatorSum_def, coeff_sum]
  simp_rw [sum_apply, coeff_single, Finsupp.single_apply]
  exact Finset.sum_ite_eq A g (fun _ ↦ (1 : R))

/-- Evaluating the `g`-coefficient of `indicatorSum R A` when `g ∈ A`. -/
theorem coeff_indicatorSum_of_mem {A : Finset G} {g : G} (hg : g ∈ A) :
    (indicatorSum R A).coeff g = 1 := by
  classical
  simp [hg]

/-- Evaluating the `g`-coefficient of `indicatorSum R A` when `g ∉ A`. -/
theorem coeff_indicatorSum_of_notMem {A : Finset G} {g : G} (hg : g ∉ A) :
    (indicatorSum R A).coeff g = 0 := by
  classical
  simp [hg]

/-- If `S : Finset G` is closed under conjugation (`∀ g s, s ∈ S → g * s * g⁻¹ ∈ S`), then its
indicator sum `indicatorSum R S` is central in `MonoidAlgebra R G`. -/
theorem indicatorSum_mul_comm_of_conj_closed [Group G] {S : Finset G}
    (hS : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (x : MonoidAlgebra R G) :
    indicatorSum R S * x = x * indicatorSum R S := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single g r =>
    rw [indicatorSum_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ g⁻¹ * s * g) ?_ ?_ ?_ ?_
    · intro s hs
      simpa using hS g⁻¹ s hs
    · intro s₁ _ s₂ _ h
      have h' := congrArg (fun z ↦ g * z * g⁻¹) h
      simpa [mul_assoc] using h'
    · intro s' hs'
      exact ⟨g * s' * g⁻¹, hS g s' hs', by simp [mul_assoc]⟩
    · intro s _
      simp [single_mul_single, mul_assoc]

end IndicatorSum

@[simp]
theorem lift_indicatorSum {R B G : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Monoid G]
    (f : G →* B) (A : Finset G) :
    lift R B G f (indicatorSum R A) = ∑ a ∈ A, f a := by
  rw [indicatorSum_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lift_single, one_smul]

end MonoidAlgebra

/-! ### 2. Abelian Character Separation -/

namespace Finset

section CharacterSeparation

private lemma sum_addChar_mul_neg_eq_ite {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (U : Finset A) (x : A) :
    ∑ ψ : AddChar A ℂ, (∑ u ∈ U, ψ u) * ψ (-x) =
      if x ∈ U then (Fintype.card A : ℂ) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, AddChar.sum_apply_eq_ite, sub_eq_zero,
    Finset.sum_ite_eq']

private noncomputable def addCharToUnitHom {G : Type*} [Group G]
    (ψ : AddChar (Additive G) ℂ) : G →* ℂˣ where
  toFun g := (ψ.val_isUnit (Additive.ofMul g)).unit
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [AddChar.map_add_eq_mul])

/-- **Abelian character separation** (additive form): two finite subsets of a finite additive
abelian group with identical sums over all complex additive characters are equal. -/
theorem eq_of_sum_addChar_eq {A : Type*} [AddCommGroup A] [Finite A]
    {S T : Finset A} (h : ∀ ψ : AddChar A ℂ, ∑ a ∈ S, ψ a = ∑ b ∈ T, ψ b) :
    S = T := by
  classical
  cases nonempty_fintype A
  ext x
  have hsum : ∑ ψ : AddChar A ℂ, (∑ a ∈ S, ψ a) * ψ (-x) =
      ∑ ψ : AddChar A ℂ, (∑ b ∈ T, ψ b) * ψ (-x) :=
    Finset.sum_congr rfl fun ψ _ ↦ by rw [h ψ]
  rw [sum_addChar_mul_neg_eq_ite, sum_addChar_mul_neg_eq_ite] at hsum
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · simp [hxS, hxT]
  · simp only [hxS, hxT, ↓reduceIte] at hsum; exact absurd hsum hcard
  · simp only [hxS, hxT, ↓reduceIte] at hsum; exact absurd hsum.symm hcard
  · simp [hxS, hxT]

/-- **Abelian character separation** (multiplicative form): two finite subsets of a finite abelian
group with identical sums over all characters `χ : G →* ℂˣ` are equal. -/
theorem eq_of_sum_monoidHom_eq {G : Type*} [CommGroup G] [Finite G]
    {A B : Finset G} (h : ∀ χ : G →* ℂˣ, ∑ a ∈ A, (χ a : ℂ) = ∑ b ∈ B, (χ b : ℂ)) :
    A = B := by
  have hadd : ∀ ψ : AddChar (Additive G) ℂ,
      ∑ a ∈ A.map Additive.ofMul.toEmbedding, ψ a =
        ∑ b ∈ B.map Additive.ofMul.toEmbedding, ψ b := fun ψ ↦ by
    simpa [addCharToUnitHom, Finset.sum_map] using h (addCharToUnitHom ψ)
  exact Finset.map_inj.mp (eq_of_sum_addChar_eq hadd)

end CharacterSeparation

end Finset

/-! ### 3. Cayley Graph Regularity, Circulant Bridge, and Group-Algebra Characterization -/

namespace SimpleGraph

section CayleyBasics

/-- In a Cayley graph `mulCayley S` on a group `G` with `1 ∉ S = S⁻¹`, adjacency `u ~ v` is
equivalent to `u⁻¹ * v ∈ S`. -/
theorem mulCayley_adj_iff_mem_of_symm {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) {u v : G} :
    (mulCayley S).Adj u v ↔ u⁻¹ * v ∈ S := by
  rw [mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa using hsymm _ h
  · intro huv
    refine ⟨?_, Or.inl huv⟩
    rintro rfl
    simp [h1] at huv

/-- For a symmetric finite generating set `S` not containing `1`, the neighbor finset of `u` in
`mulCayley (S : Set G)` is `S.image (u * ·)`. -/
theorem mulCayley_neighborFinset {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (u : G)
    [Fintype ((mulCayley (S : Set G)).neighborSet u)] :
    (mulCayley (S : Set G)).neighborFinset u = S.image (u * ·) := by
  ext w
  rw [mem_neighborFinset, mulCayley_adj_iff_mem_of_symm h1 hsymm, Finset.mem_image]
  exact ⟨fun h ↦ ⟨u⁻¹ * w, h, mul_inv_cancel_left u w⟩,
    fun ⟨s, hs, hsw⟩ ↦ by simpa [← hsw] using hs⟩

/-- A Cayley graph `mulCayley (S : Set G)` on a finite generating set `S` with `1 ∉ S = S⁻¹` is
regular of degree `S.card`. -/
theorem mulCayley_isRegularOfDegree {G : Type*} [Group G] {S : Finset G}
    [(mulCayley (S : Set G)).LocallyFinite]
    (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) :
    (mulCayley (S : Set G)).IsRegularOfDegree S.card := by
  classical
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hnf : (mulCayley (S : Set G)).neighborFinset v = S.image (v * ·) := by
    convert mulCayley_neighborFinset (S := S) h1 hsymm v
  rw [hnf, Finset.card_image_of_injective S (mul_right_injective v)]

/-- Graph isomorphism identifying `mulCayley S` on `Multiplicative A` with `addCayley` of the
image of `S` under `Multiplicative.toAdd`. -/
def mulCayleyAddCayleyIso {A : Type*} [Add A] (S : Set (Multiplicative A)) :
    mulCayley S ≃g addCayley (Multiplicative.toAdd '' S) where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' := by
    intro u v
    simp only [mulCayley_adj', addCayley_adj', Set.mem_image, Multiplicative.exists,
      toAdd_ofAdd, exists_eq_right]
    rfl

@[simp]
theorem mulCayleyAddCayleyIso_apply {A : Type*} [Add A] (S : Set (Multiplicative A))
    (x : Multiplicative A) : mulCayleyAddCayleyIso S x = x.toAdd := rfl

@[simp]
theorem mulCayleyAddCayleyIso_symm_apply {A : Type*} [Add A] (S : Set (Multiplicative A))
    (x : A) : (mulCayleyAddCayleyIso S).symm x = Multiplicative.ofAdd x := rfl

/-- Graph isomorphism identifying `mulCayley S` on `Multiplicative A` with `circulantGraph` of the
image of `S` under `Multiplicative.toAdd` for any additive commutative group `A`. -/
def mulCayleyCirculantIso {A : Type*} [AddCommGroup A] (S : Set (Multiplicative A)) :
    mulCayley S ≃g circulantGraph (Multiplicative.toAdd '' S) where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' := by
    intro u v
    have h : (addCayley (Multiplicative.toAdd '' S)).Adj u.toAdd v.toAdd ↔
        (circulantGraph (Multiplicative.toAdd '' S)).Adj u.toAdd v.toAdd := by
      simp only [addCayley_adj, circulantGraph_adj, neg_add_eq_sub]
      rw [or_comm]
    exact h.symm.trans (mulCayleyAddCayleyIso S).map_rel_iff

@[simp]
theorem mulCayleyCirculantIso_apply {A : Type*} [AddCommGroup A] (S : Set (Multiplicative A))
    (x : Multiplicative A) : mulCayleyCirculantIso S x = x.toAdd := rfl

@[simp]
theorem mulCayleyCirculantIso_symm_apply {A : Type*} [AddCommGroup A] (S : Set (Multiplicative A))
    (x : A) : (mulCayleyCirculantIso S).symm x = Multiplicative.ofAdd x := rfl

end CayleyBasics

section GroupAlgebraEquation

private lemma coeff_indicatorSum_mul_indicatorSum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S C : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (v : G) :
    (MonoidAlgebra.indicatorSum ℤ C * MonoidAlgebra.indicatorSum ℤ S).coeff v =
      (#((mulCayley (S : Set G)).neighborFinset v ∩ C) : ℤ) := by
  rw [MonoidAlgebra.indicatorSum_def ℤ S, Finset.mul_sum, MonoidAlgebra.coeff_sum]
  simp_rw [sum_apply, MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_indicatorSum, mul_one]
  have hfilter :
      ∑ s ∈ S, (if v * s⁻¹ ∈ C then (1 : ℤ) else 0) =
        (#(S.filter fun s ↦ v * s⁻¹ ∈ C) : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hfilter, Nat.cast_inj]
  refine Finset.card_bij (fun s _ ↦ v * s⁻¹) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter] at hs
    rw [Finset.mem_inter, mulCayley_neighborFinset h1 hsymm, Finset.mem_image]
    exact ⟨⟨s⁻¹, hsymm s hs.1, rfl⟩, hs.2⟩
  · intro s₁ _ s₂ _ h
    exact inv_injective (mul_left_cancel h)
  · intro w hw
    rw [Finset.mem_inter, mulCayley_neighborFinset h1 hsymm, Finset.mem_image] at hw
    rcases hw with ⟨⟨t, ht, rfl⟩, hmem⟩
    refine ⟨t⁻¹, Finset.mem_filter.mpr ⟨hsymm t ht, ?_⟩, by simp⟩
    simpa using hmem

/-- **Group-algebra characterization of regular sets in finite Cayley graphs**: for `1 ∉ S = S⁻¹`,
a finite subset `C : Finset G` is proper `(a, b)`-regular in `mulCayley (S : Set G)` if and only if
`C` is nonempty and proper and
`indicatorSum ℤ C * indicatorSum ℤ S + ((b : ℤ) - a) • indicatorSum ℤ C = b • indicatorSum ℤ univ`
in `MonoidAlgebra ℤ G`. -/
theorem mulCayley_isProperRegularSet_iff_monoidAlgebra {G : Type*} [Group G] [Fintype G]
    {S C : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (a b : ℕ) :
    (mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      C.Nonempty ∧ C ≠ Finset.univ ∧
        MonoidAlgebra.indicatorSum ℤ C * MonoidAlgebra.indicatorSum ℤ S +
          ((b : ℤ) - (a : ℤ)) • MonoidAlgebra.indicatorSum ℤ C =
          (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ : Finset G) := by
  classical
  rw [isProperRegularSet_iff_finset]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [MonoidAlgebra.ext_iff]
  simp_rw [Finsupp.ext_iff]
  constructor
  · rintro ⟨hmem, hnmem⟩ v
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, add_apply,
      smul_apply, smul_eq_mul, coeff_indicatorSum_mul_indicatorSum h1 hsymm v,
      MonoidAlgebra.coeff_indicatorSum, Finset.mem_univ, ↓reduceIte, mul_one]
    by_cases hv : v ∈ C
    · simp only [hv, ↓reduceIte, mul_one]; rw [hmem v hv]; omega
    · simp only [hv, ↓reduceIte, mul_zero, add_zero]; exact congrArg Nat.cast (hnmem v hv)
  · intro hcoeff
    constructor
    · intro v hv
      have hv_eq := hcoeff v
      simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, add_apply,
        smul_apply, smul_eq_mul, coeff_indicatorSum_mul_indicatorSum h1 hsymm v,
        MonoidAlgebra.coeff_indicatorSum, hv, Finset.mem_univ, ↓reduceIte, mul_one] at hv_eq
      omega
    · intro v hv
      have hv_eq := hcoeff v
      simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, add_apply,
        smul_apply, smul_eq_mul, coeff_indicatorSum_mul_indicatorSum h1 hsymm v,
        MonoidAlgebra.coeff_indicatorSum, hv, Finset.mem_univ, ↓reduceIte, mul_zero,
        add_zero, mul_one] at hv_eq
      omega

/-- **Left-multiplication group-algebra characterization** under conjugation closure: if `S` is
closed under conjugation (`∀ g s, s ∈ S → g * s * g⁻¹ ∈ S`), then proper `(a, b)`-regularity of
`C` in `mulCayley (S : Set G)` is equivalent to nonemptiness, properness, and
`indicatorSum ℤ S * indicatorSum ℤ C + ((b : ℤ) - a) • indicatorSum ℤ C =`
`b • indicatorSum ℤ univ`. -/
theorem mulCayley_isProperRegularSet_iff_monoidAlgebra_left {G : Type*} [Group G] [Fintype G]
    {S C : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (a b : ℕ) :
    (mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      C.Nonempty ∧ C ≠ Finset.univ ∧
        MonoidAlgebra.indicatorSum ℤ S * MonoidAlgebra.indicatorSum ℤ C +
          ((b : ℤ) - (a : ℤ)) • MonoidAlgebra.indicatorSum ℤ C =
          (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ : Finset G) := by
  rw [mulCayley_isProperRegularSet_iff_monoidAlgebra h1 hsymm a b,
    MonoidAlgebra.indicatorSum_mul_comm_of_conj_closed ℤ hconj]

end GroupAlgebraEquation

/-! ### 4. Cayley Adjacency Eigenvectors and Character Eigenvalues -/

section CharacterEigenvalues

open Matrix

/-- Every character `χ : G →* ℂˣ` yields an eigenvector `(χ g : ℂ)_{g ∈ G}` of the adjacency
matrix of `mulCayley (S : Set G)` with eigenvalue `∑ s ∈ S, (χ s : ℂ)`. -/
theorem mulCayley_adjMatrix_mulVec_monoidHom {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (χ : G →* ℂˣ) :
    (mulCayley (S : Set G)).adjMatrix ℂ *ᵥ (fun g ↦ (χ g : ℂ)) =
      (∑ s ∈ S, (χ s : ℂ)) • (fun g ↦ (χ g : ℂ)) := by
  ext u
  rw [adjMatrix_mulVec_apply, mulCayley_neighborFinset h1 hsymm u,
    Finset.sum_image (fun x _ y _ h ↦ mul_left_cancel h), Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [map_mul, Units.val_mul, mul_comm]

/-- For a symmetric generating set `S` in a finite group `G`, the character eigenvalue
`∑ s ∈ S, (χ s : ℂ)` is real (has zero imaginary part). -/
theorem mulCayley_charEig_im_eq_zero {G : Type*} [Group G] [Finite G]
    {S : Finset G} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (χ : G →* ℂˣ) :
    (∑ s ∈ S, (χ s : ℂ)).im = 0 := by
  cases nonempty_fintype G
  have hunit (s : G) : starRingEnd ℂ (χ s : ℂ) = (χ s⁻¹ : ℂ) := by
    have hpow : (χ s : ℂ) ^ Fintype.card G = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    have hnorm : ‖(χ s : ℂ)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
        (by rw [← norm_pow, hpow, norm_one])
    have hmul_conj : (χ s : ℂ) * starRingEnd ℂ (χ s : ℂ) = 1 := by
      simp [Complex.mul_conj', hnorm]
    have hmul_inv : (χ s : ℂ) * (χ s⁻¹ : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    exact mul_left_cancel₀ (χ s).ne_zero (hmul_conj.trans hmul_inv.symm)
  have hconj : starRingEnd ℂ (∑ s ∈ S, (χ s : ℂ)) = ∑ s ∈ S, (χ s : ℂ) := by
    rw [map_sum]
    calc ∑ s ∈ S, starRingEnd ℂ (χ s : ℂ)
        = ∑ s ∈ S, (χ s⁻¹ : ℂ) := Finset.sum_congr rfl fun s _ ↦ hunit s
      _ = ∑ s ∈ S, (χ s : ℂ) :=
        Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hsymm s hs)
          (fun _ _ _ _ h ↦ inv_injective h)
          (fun s hs ↦ ⟨s⁻¹, hsymm s hs, inv_inv s⟩) (fun _ _ ↦ rfl)
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

/-- Any proper `(a, b)`-regular set `C : Finset G` in a graph on a finite abelian group `G` has a
nontrivial character `χ : G →* ℂˣ` with `∑ c ∈ C, (χ c : ℂ) ≠ 0`. -/
theorem IsProperRegularSet.exists_nontrivial_monoidHom_sum_ne_zero {G : Type*} [CommGroup G]
    [Finite G] {Γ : SimpleGraph G} {a b : ℕ} {C : Finset G}
    (hC : Γ.IsProperRegularSet a b (C : Set G)) :
    ∃ χ : G →* ℂˣ, χ ≠ 1 ∧ ∑ c ∈ C, (χ c : ℂ) ≠ 0 := by
  classical
  cases nonempty_fintype G
  have hC_fin := isProperRegularSet_iff_finset.mp hC
  obtain ⟨u, hu⟩ := hC_fin.1
  obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp (by simpa using hC_fin.2.1 : Cᶜ ≠ ∅)
  rw [Finset.mem_compl] at hv
  by_contra hnone
  push Not at hnone
  have hzero :
      ∑ ψ : AddChar (Additive G) ℂ,
        (∑ c ∈ C, ψ (Additive.ofMul c)) * (ψ (-Additive.ofMul u) - ψ (-Additive.ofMul v)) = 0 := by
    refine Finset.sum_eq_zero fun ψ _ ↦ ?_
    by_cases hψ : ψ = 0
    · subst hψ; simp
    · have hχ1 : Finset.addCharToUnitHom ψ ≠ 1 := fun heq ↦ hψ <| AddChar.ext _ _ fun a ↦ by
        simpa [Finset.addCharToUnitHom] using
          congrArg (fun (f : G →* ℂˣ) ↦ (f a.toMul : ℂ)) heq
      have hsum_eq : ∑ c ∈ C, ψ (Additive.ofMul c) = 0 := by
        simpa [Finset.addCharToUnitHom] using hnone (Finset.addCharToUnitHom ψ) hχ1
      rw [hsum_eq, zero_mul]
  have eval_pt (x : G) :
      ∑ ψ : AddChar (Additive G) ℂ,
        (∑ c ∈ C, ψ (Additive.ofMul c)) * ψ (-Additive.ofMul x) =
        if x ∈ C then (Fintype.card G : ℂ) else 0 := by
    simpa [Finset.sum_map, Fintype.card_additive] using
      Finset.sum_addChar_mul_neg_eq_ite (C.map Additive.ofMul.toEmbedding) (Additive.ofMul x)
  have hdiff :
      ∑ ψ : AddChar (Additive G) ℂ,
        (∑ c ∈ C, ψ (Additive.ofMul c)) * (ψ (-Additive.ofMul u) - ψ (-Additive.ofMul v)) =
        (Fintype.card G : ℂ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, eval_pt]
    simp [hu, hv]
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (hdiff.symm.trans hzero)

/-- If `C : Finset G` is proper `(a, b)`-regular in `mulCayley (S : Set G)`, then every nontrivial
character `χ : G →* ℂˣ` with `∑ c ∈ C, (χ c : ℂ) ≠ 0` satisfies `∑ s ∈ S, (χ s : ℂ) = a - b`. -/
theorem IsProperRegularSet.mulCayley_charEig_eq_of_sum_ne_zero {G : Type*} [Group G] [Finite G]
    {S C : Finset G} {a b : ℕ}
    (hC : (mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G))
    (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {χ : G →* ℂˣ} (hχ1 : χ ≠ 1) (hχC : ∑ c ∈ C, (χ c : ℂ) ≠ 0) :
    ∑ s ∈ S, (χ s : ℂ) = (a : ℂ) - (b : ℂ) := by
  cases nonempty_fintype G
  have heq := ((mulCayley_isProperRegularSet_iff_monoidAlgebra h1 hsymm a b).mp hC).2.2
  let f : G →* ℂ := (Units.coeHom ℂ).comp χ
  let φ : MonoidAlgebra ℤ G →ₐ[ℤ] ℂ := MonoidAlgebra.lift ℤ ℂ G f
  have hφ := congrArg φ heq
  have hsumG : ∑ g : G, (χ g : ℂ) = 0 := by
    obtain ⟨x, hx⟩ : ∃ x : G, χ x ≠ 1 := by
      by_contra h
      push Not at h
      exact hχ1 (MonoidHom.ext h)
    have hmul : (χ x : ℂ) * ∑ g : G, (χ g : ℂ) = ∑ g : G, (χ g : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g ↦ by simp [map_mul]
    have hsub : ((χ x : ℂ) - 1) * ∑ g : G, (χ g : ℂ) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left fun hx0 ↦ hx (Units.ext (sub_eq_zero.mp hx0))
  simp only [map_add, map_mul, map_zsmul, φ, MonoidAlgebra.lift_indicatorSum, f,
    MonoidHom.coe_comp, Units.coeHom_apply, Function.comp_apply] at hφ
  have hφ' : (∑ c ∈ C, (χ c : ℂ)) * (∑ s ∈ S, (χ s : ℂ)) +
      ((b : ℤ) - (a : ℤ)) • (∑ c ∈ C, (χ c : ℂ)) = 0 := by
    simpa [hsumG] using hφ
  rw [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hφ'
  have hlin : (∑ c ∈ C, (χ c : ℂ)) * (∑ s ∈ S, (χ s : ℂ) + ((b : ℂ) - (a : ℂ))) = 0 := by
    linear_combination hφ'
  have hfac := (mul_eq_zero.mp hlin).resolve_left hχC
  linear_combination hfac

end CharacterEigenvalues

/-! ### 5. Cayley Nonexistence and Cyclic Parity Characterizations -/

section NonexistenceAndCyclic

/-- A finite Cayley graph `mulCayley (S : Set G)` with `1 ∉ S = S⁻¹`, `3 ≤ S.card`, and
conjugation-closed `S` admits no `(1, S.card)`-regular set. -/
theorem not_hasProperRegularSet_one_card_mulCayley {G : Type*} [Group G] [Finite G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hcard : 3 ≤ S.card) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) :
    ¬ (mulCayley (S : Set G)).HasProperRegularSet 1 S.card := by
  classical
  cases nonempty_fintype G
  rintro ⟨C, hC⟩
  have hreg : (mulCayley (S : Set G)).IsRegularOfDegree S.card :=
    mulCayley_isRegularOfDegree h1 hsymm
  obtain ⟨u, hu⟩ := hC.nonempty
  obtain ⟨v₀, hv₀_eq⟩ := Set.ncard_eq_one.mp (hC.ncard_inter_mem hu)
  have hv₀_mem : v₀ ∈ (mulCayley (S : Set G)).neighborSet u ∩ C := hv₀_eq ▸ Set.mem_singleton v₀
  let s₀ : G := u⁻¹ * v₀
  have hs₀ : s₀ ∈ S := (mulCayley_adj_iff_mem_of_symm h1 hsymm).mp hv₀_mem.1
  have hus₀_eq : u * s₀ = v₀ := mul_inv_cancel_left u v₀
  have hu_notMem : ∀ s' ∈ S, s' ≠ s₀ → u * s' ∉ C := fun s' hs' hs'_ne hmem ↦ by
    have hadj : (mulCayley (S : Set G)).Adj u (u * s') :=
      (mulCayley_adj_iff_mem_of_symm h1 hsymm).mpr (by simpa using hs')
    have hinter : u * s' ∈ (mulCayley (S : Set G)).neighborSet u ∩ C := ⟨hadj, hmem⟩
    rw [hv₀_eq, Set.mem_singleton_iff, ← hus₀_eq] at hinter
    exact hs'_ne (mul_left_cancel hinter)
  obtain ⟨w₀, hw₀_eq⟩ := Set.ncard_eq_one.mp (hC.ncard_inter_mem (hus₀_eq ▸ hv₀_mem.2))
  have hu_inter : u ∈ (mulCayley (S : Set G)).neighborSet (u * s₀) ∩ C :=
    ⟨(mulCayley_adj_iff_mem_of_symm h1 hsymm).mpr (by simpa [mul_assoc] using hsymm s₀ hs₀), hu⟩
  have hw₀_u : u = w₀ := by simpa [hw₀_eq] using hu_inter
  have hus₀_notMem : ∀ t ∈ S, t ≠ s₀⁻¹ → (u * s₀) * t ∉ C := fun t ht ht_ne hmem ↦ by
    have hadj : (mulCayley (S : Set G)).Adj (u * s₀) ((u * s₀) * t) :=
      (mulCayley_adj_iff_mem_of_symm h1 hsymm).mpr (by rw [inv_mul_cancel_left]; exact ht)
    have hinter : (u * s₀) * t ∈ (mulCayley (S : Set G)).neighborSet (u * s₀) ∩ C := ⟨hadj, hmem⟩
    rw [hw₀_eq, ← hw₀_u, Set.mem_singleton_iff] at hinter
    exact ht_ne (mul_left_cancel (by simpa [mul_assoc] using hinter :
      (u * s₀) * t = (u * s₀) * s₀⁻¹))
  have hsdiff_pos : 0 < (S \ {s₀, s₀⁻¹}).card := by
    have hle : S.card ≤ (S \ {s₀, s₀⁻¹}).card + ({s₀, s₀⁻¹} : Finset G).card :=
      Finset.card_le_card_sdiff_add_card
    have htwo : ({s₀, s₀⁻¹} : Finset G).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht_mem
  rcases ht_mem with ⟨htS, hts₀, hts₀_inv⟩
  let t' : G := s₀ * t * s₀⁻¹
  have ht'_ne : t' ≠ s₀ := fun heq ↦ by
    have heq' := congrArg (fun z ↦ s₀⁻¹ * z * s₀) heq
    simp only [t', mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] at heq'
    exact hts₀ heq'
  have hut'_notMem : u * t' ∉ C := hu_notMem t' (hconj s₀ t htS) ht'_ne
  have hsub_eq : (mulCayley (S : Set G)).neighborSet (u * t') ∩ C =
      (mulCayley (S : Set G)).neighborSet (u * t') :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [hC.ncard_inter_notMem hut'_notMem, (mulCayley (S : Set G)).ncard_neighborSet, hreg])
      (Set.toFinite _)
  have hmem_nb : (u * t') * s₀ ∈ (mulCayley (S : Set G)).neighborSet (u * t') :=
    (mulCayley_adj_iff_mem_of_symm h1 hsymm).mpr (by rw [inv_mul_cancel_left]; exact hs₀)
  have hmem_C : (u * t') * s₀ ∈ C := (hsub_eq ▸ hmem_nb).2
  have hassoc : (u * t') * s₀ = (u * s₀) * t := by simp [t', mul_assoc]
  exact hus₀_notMem t htS hts₀_inv (hassoc ▸ hmem_C)

/-- By complement duality, a finite Cayley graph `mulCayley (S : Set G)` with `1 ∉ S = S⁻¹`,
`3 ≤ S.card`, and conjugation-closed `S` admits no `(0, S.card - 1)`-regular set. -/
theorem not_hasProperRegularSet_zero_card_sub_one_mulCayley {G : Type*} [Group G] [Finite G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hcard : 3 ≤ S.card) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) :
    ¬ (mulCayley (S : Set G)).HasProperRegularSet 0 (S.card - 1) := by
  classical
  cases nonempty_fintype G
  have hreg : (mulCayley (S : Set G)).IsRegularOfDegree S.card :=
    mulCayley_isRegularOfDegree h1 hsymm
  rw [hreg.hasProperRegularSet_iff_compl (Nat.zero_le _) (Nat.sub_le _ _), Nat.sub_zero,
    show S.card - (S.card - 1) = 1 by omega]
  exact not_hasProperRegularSet_one_card_mulCayley h1 hsymm hcard hconj

private def mulCayleyPowWalk {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {s : G} (hs : s ∈ S) : ∀ (k : ℕ) (u : G), (mulCayley S).Walk u (u * s ^ k)
  | 0, u => Walk.nil.copy rfl (by simp)
  | k + 1, u =>
    have hadj : (mulCayley S).Adj u (u * s) :=
      (mulCayley_adj_iff_mem_of_symm h1 hsymm).mpr (by simpa using hs)
    (Walk.cons hadj (mulCayleyPowWalk h1 hsymm hs k (u * s))).copy rfl
      (by rw [mul_assoc, pow_succ'])

private lemma mulCayleyPowWalk_length {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {s : G} (hs : s ∈ S) (k : ℕ) (u : G) :
    (mulCayleyPowWalk h1 hsymm hs k u).length = k := by
  induction k generalizing u with
  | zero => simp [mulCayleyPowWalk]
  | succ k ih => simp [mulCayleyPowWalk, ih]

/-- **Cyclic parity obstruction**: if a symmetric generating set `S` on `Multiplicative (ZMod n)`
with `1 ∉ S` contains both an odd power and an even power of the standard generator, then
`mulCayley (S : Set (Multiplicative (ZMod n)))` contains an odd closed walk and hence is not
bipartite. -/
theorem not_isBipartite_mulCayley_zmod_of_odd_even {n : ℕ}
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t r : ℤ} (ht : Odd t) (hr : Even r)
    (htS : Multiplicative.ofAdd (t : ZMod n) ∈ S)
    (hrS : Multiplicative.ofAdd (r : ZMod n) ∈ S) :
    ¬ (mulCayley (S : Set (Multiplicative (ZMod n)))).IsBipartite := by
  let a : Multiplicative (ZMod n) := Multiplicative.ofAdd (t : ZMod n)
  let b : Multiplicative (ZMod n) := Multiplicative.ofAdd (r : ZMod n)
  let s₁ : Multiplicative (ZMod n) := if 0 ≤ r then a else a⁻¹
  let s₂ : Multiplicative (ZMod n) := if 0 ≤ t then b⁻¹ else b
  have hs₁ : s₁ ∈ S := by dsimp only [s₁]; split_ifs <;> [exact htS; exact hsymm a htS]
  have hs₂ : s₂ ∈ S := by dsimp only [s₂]; split_ifs <;> [exact hsymm b hrS; exact hrS]
  have hpow_zmod (m x : ℤ) :
      (Multiplicative.ofAdd (x : ZMod n)) ^ m.natAbs =
        Multiplicative.ofAdd (((m.natAbs : ℤ) * x : ℤ) : ZMod n) := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hs₁_pow : s₁ ^ r.natAbs = Multiplicative.ofAdd ((r * t : ℤ) : ZMod n) := by
    by_cases hr0 : 0 ≤ r
    · simp only [s₁, hr0, ↓reduceIte, a]; rw [hpow_zmod, Int.natAbs_of_nonneg hr0]
    · simp only [s₁, hr0, ↓reduceIte, a, ← ofAdd_neg, ← Int.cast_neg]
      rw [hpow_zmod, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hr0), neg_mul_neg]
  have hs₂_pow : s₂ ^ t.natAbs = Multiplicative.ofAdd ((-(t * r) : ℤ) : ZMod n) := by
    by_cases ht0 : 0 ≤ t
    · simp only [s₂, ht0, ↓reduceIte, b, ← ofAdd_neg, ← Int.cast_neg]
      rw [hpow_zmod, Int.natAbs_of_nonneg ht0, mul_neg]
    · simp only [s₂, ht0, ↓reduceIte, b]
      rw [hpow_zmod, Int.ofNat_natAbs_of_nonpos (le_of_not_ge ht0), neg_mul]
  have hprod : (1 : Multiplicative (ZMod n)) * s₁ ^ r.natAbs * s₂ ^ t.natAbs = 1 := by
    rw [one_mul, hs₁_pow, hs₂_pow, ← ofAdd_add, ← Int.cast_add, mul_comm r t, add_neg_cancel,
      Int.cast_zero, ofAdd_zero]
  let w₁ := mulCayleyPowWalk (S := (S : Set (Multiplicative (ZMod n))))
    h1 hsymm hs₁ r.natAbs (1 : Multiplicative (ZMod n))
  let w₂ := mulCayleyPowWalk (S := (S : Set (Multiplicative (ZMod n))))
    h1 hsymm hs₂ t.natAbs ((1 : Multiplicative (ZMod n)) * s₁ ^ r.natAbs)
  let w : (mulCayley (S : Set (Multiplicative (ZMod n)))).Walk 1 1 :=
    (w₁.append w₂).copy rfl hprod
  have hw_odd : Odd w.length := by
    rw [show w.length = r.natAbs + t.natAbs by simp [w, w₁, w₂, mulCayleyPowWalk_length]]
    exact hr.natAbs.add_odd ht.natAbs
  intro hbip
  have hle := chromaticNumber_le_two_iff_isBipartite.mpr hbip
  exact absurd ((Walk.three_le_chromaticNumber_of_odd_loop w hw_odd).trans hle) (by decide)

/-- Under the hypotheses of `not_isBipartite_mulCayley_zmod_of_odd_even`,
`mulCayley (S : Set (Multiplicative (ZMod n)))` admits no `(0, S.card)`-regular set. -/
theorem not_hasProperRegularSet_zero_card_mulCayley_zmod_of_odd_even {n : ℕ} [NeZero n]
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {t r : ℤ} (ht : Odd t) (hr : Even r)
    (htS : Multiplicative.ofAdd (t : ZMod n) ∈ S)
    (hrS : Multiplicative.ofAdd (r : ZMod n) ∈ S) :
    ¬ (mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet 0 S.card :=
  (mulCayley_isRegularOfDegree h1 hsymm).not_hasProperRegularSet_zero_self_of_not_isBipartite
    (not_isBipartite_mulCayley_zmod_of_odd_even h1 hsymm ht hr htS hrS)

private lemma not_mem_of_odd_zmod_even {n : ℕ} (hn_even : Even n)
    {S : Finset (Multiplicative (ZMod n))}
    (hodd : ∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = Multiplicative.ofAdd (k : ZMod n)) :
    (1 : Multiplicative (ZMod n)) ∉ S := fun h1 ↦ by
  obtain ⟨k, hk_odd, hk_eq⟩ := hodd 1 h1
  have hzero : (k : ZMod n) = 0 := by simpa using (congrArg Multiplicative.toAdd hk_eq).symm
  have hmod2 : (k : ZMod 2) = 0 := by
    simpa using congrArg (ZMod.castHom (even_iff_two_dvd.mp hn_even) (ZMod 2)) hzero
  exact (Int.not_even_iff_odd.mpr hk_odd) (ZMod.intCast_eq_zero_iff_even.mp hmod2)

private lemma zmod_isBipartiteWith_evenSet {n : ℕ} (hn_even : Even n)
    {S : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hodd : ∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = Multiplicative.ofAdd (k : ZMod n)) :
    (mulCayley (S : Set (Multiplicative (ZMod n)))).IsBipartiteWith
      {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)}
      {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)}ᶜ where
  disjoint := disjoint_compl_right
  mem_of_adj := by
    let E : Set (Multiplicative (ZMod n)) :=
      {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)}
    let π : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp hn_even) (ZMod 2)
    have hE_iff (x : Multiplicative (ZMod n)) : x ∈ E ↔ π x.toAdd = 0 :=
      ⟨fun ⟨k, hk, hkx⟩ ↦ by subst hkx; simpa [π] using ZMod.intCast_eq_zero_iff_even.mpr hk,
        fun hx ↦ let ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
          ⟨k, ZMod.intCast_eq_zero_iff_even.mp (by simpa [π] using (congrArg π hk).trans hx),
            by rw [hk, ofAdd_toAdd]⟩⟩
    intro u v hadj
    obtain ⟨k, hk_odd, hk_eq⟩ := hodd (u⁻¹ * v) ((mulCayley_adj_iff_mem_of_symm h1 hsymm).mp hadj)
    have hv_eq : v.toAdd = u.toAdd + (k : ZMod n) := by
      simpa [mul_inv_cancel_left] using congrArg Multiplicative.toAdd (congrArg (u * ·) hk_eq)
    have hπ : π v.toAdd = π u.toAdd + 1 := by
      rw [hv_eq, map_add, map_intCast, ZMod.intCast_eq_one_iff_odd.mpr hk_odd]
    have hzmod2 (z : ZMod 2) : z = 0 ∨ z = 1 := by
      have hlt := ZMod.val_lt z; have hval : (z.val : ZMod 2) = z := ZMod.natCast_zmod_val z
      rcases show z.val = 0 ∨ z.val = 1 by omega with h0 | h1'
      · left; rw [← hval, h0, Nat.cast_zero]
      · right; rw [← hval, h1', Nat.cast_one]
    rcases hzmod2 (π u.toAdd) with hu0 | hu1
    · exact Or.inl ⟨(hE_iff u).mpr hu0, fun hv ↦
        one_ne_zero (((hu0 ▸ zero_add 1) ▸ hπ).symm.trans ((hE_iff v).mp hv))⟩
    · exact Or.inr ⟨fun hu ↦ one_ne_zero (hu1.symm.trans ((hE_iff u).mp hu)),
        (hE_iff v).mpr ((hu1 ▸ hπ).trans (by decide))⟩

private lemma zmod_evenSet_ne_univ {n : ℕ} (hn2 : 2 ≤ n) (hn_even : Even n) :
    {x : Multiplicative (ZMod n) | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)} ≠
      Set.univ := by
  let E : Set (Multiplicative (ZMod n)) :=
    {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)}
  refine Set.ne_univ_iff_exists_notMem E |>.mpr ⟨Multiplicative.ofAdd (1 : ZMod n), ?_⟩
  rintro ⟨k, hk_even, hk_eq⟩
  have h10 : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hk1 : (k : ZMod n) = 1 := by simpa using (congrArg Multiplicative.toAdd hk_eq).symm
  have hmod2 : (k : ZMod 2) = 1 := by
    have hc := congrArg (ZMod.castHom (even_iff_two_dvd.mp hn_even) (ZMod 2)) hk1
    rw [map_intCast, map_one] at hc; exact hc
  exact (Int.not_even_iff_odd.mpr (ZMod.intCast_eq_one_iff_odd.mp hmod2)) hk_even

private lemma zmod_oddSet_eq_compl_evenSet {n : ℕ} (hn_even : Even n) :
    {x : Multiplicative (ZMod n) | ∃ k : ℤ, Odd k ∧ x = Multiplicative.ofAdd (k : ZMod n)} =
      ({x : Multiplicative (ZMod n) |
        ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)})ᶜ := by
  let π : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp hn_even) (ZMod 2)
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk_odd, rfl⟩ ⟨m, hm_even, hm_eq⟩
    have hkm : (k : ZMod n) = (m : ZMod n) := by simpa using congrArg Multiplicative.toAdd hm_eq
    have hc := congrArg π hkm
    simp only [π, map_intCast, ZMod.intCast_eq_one_iff_odd.mpr hk_odd,
      ZMod.intCast_eq_zero_iff_even.mpr hm_even] at hc
    exact one_ne_zero hc
  · intro hnot
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    exact ⟨k, Int.not_even_iff_odd.mp fun hk_even ↦ hnot ⟨k, hk_even, by rw [hk, ofAdd_toAdd]⟩,
      by rw [hk, ofAdd_toAdd]⟩

private lemma zmod_evenSet_isProperRegularSet {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn_even : Even n)
    {S : Finset (Multiplicative (ZMod n))} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hodd : ∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = Multiplicative.ofAdd (k : ZMod n)) :
    (mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet 0 S.card
      {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)} := by
  let E : Set (Multiplicative (ZMod n)) :=
    {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)}
  have h1 : (1 : Multiplicative (ZMod n)) ∉ S := not_mem_of_odd_zmod_even hn_even hodd
  have hreg : (mulCayley (S : Set (Multiplicative (ZMod n)))).IsRegularOfDegree S.card :=
    mulCayley_isRegularOfDegree h1 hsymm
  by_cases hS : 0 < S.card
  · exact (hreg.isProperRegularSet_zero_self_iff_isBipartiteWith hS E).mpr
      (zmod_isBipartiteWith_evenSet hn_even h1 hsymm hodd)
  · have hS0 : S.card = 0 := Nat.eq_zero_of_not_pos hS
    have hnb_empty (v : Multiplicative (ZMod n)) :
        ((mulCayley (S : Set (Multiplicative (ZMod n)))).neighborSet v ∩ E).ncard = 0 := by
      have hnb : (mulCayley (S : Set (Multiplicative (ZMod n)))).neighborSet v = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          have hpos := Adj.degree_pos_left ((mem_neighborSet _ _ _).mp hw)
          rw [hreg v, hS0] at hpos; omega
      rw [hnb, Set.empty_inter, Set.ncard_empty]
    rw [hS0, isProperRegularSet_iff_ncard]
    exact ⟨⟨1, 0, Even.zero, by simp⟩, zmod_evenSet_ne_univ hn2 hn_even,
      fun v _ ↦ hnb_empty v, fun v _ ↦ hnb_empty v⟩

/-- For even `n ≥ 2` and a symmetric generating set `S` of odd powers in `Multiplicative (ZMod n)`,
`mulCayley (S : Set (Multiplicative (ZMod n)))` admits a `(0, S.card)`-regular set. -/
theorem hasProperRegularSet_zero_card_mulCayley_zmod_of_odd {n : ℕ} [NeZero n]
    (hn2 : 2 ≤ n) (hn_even : Even n)
    {S : Finset (Multiplicative (ZMod n))} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hodd : ∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = Multiplicative.ofAdd (k : ZMod n)) :
    (mulCayley (S : Set (Multiplicative (ZMod n)))).HasProperRegularSet 0 S.card :=
  ⟨_, zmod_evenSet_isProperRegularSet hn2 hn_even hsymm hodd⟩

private lemma isBipartiteWith_mem_iff_notMem_of_adj {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hbip : G.IsBipartiteWith C Cᶜ) {u v : V} (hadj : G.Adj u v) : u ∈ C ↔ v ∉ C :=
  ⟨fun hu hv ↦ (Set.disjoint_left.mp hbip.disjoint hv) (hbip.mem_of_mem_adj hu hadj),
    fun hu ↦ by by_contra hv; exact hu (hbip.mem_of_mem_adj' hv hadj.symm)⟩

/-- **Cyclic characterization for odd generators**: if `n ≥ 2` is even, `S` is a symmetric
generating set of odd powers in `Multiplicative (ZMod n)`, and
`mulCayley (S : Set (Multiplicative (ZMod n)))` is connected, then a subset `C` is
`(0, S.card)`-regular if and only if `C` is the set of even powers or the set of odd powers. -/
theorem isProperRegularSet_zero_card_mulCayley_zmod_iff {n : ℕ} [NeZero n]
    (hn2 : 2 ≤ n) (hn_even : Even n)
    {S : Finset (Multiplicative (ZMod n))} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconn : (mulCayley (S : Set (Multiplicative (ZMod n)))).Connected)
    (hodd : ∀ s ∈ S, ∃ k : ℤ, Odd k ∧ s = Multiplicative.ofAdd (k : ZMod n))
    (C : Set (Multiplicative (ZMod n))) :
    (mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet 0 S.card C ↔
      C = {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)} ∨
        C = {x | ∃ k : ℤ, Odd k ∧ x = Multiplicative.ofAdd (k : ZMod n)} := by
  let E : Set (Multiplicative (ZMod n)) :=
    {x | ∃ k : ℤ, Even k ∧ x = Multiplicative.ofAdd (k : ZMod n)}
  let O : Set (Multiplicative (ZMod n)) :=
    {x | ∃ k : ℤ, Odd k ∧ x = Multiplicative.ofAdd (k : ZMod n)}
  have hO_eq : O = Eᶜ := zmod_oddSet_eq_compl_evenSet hn_even
  have h1 : (1 : Multiplicative (ZMod n)) ∉ S := not_mem_of_odd_zmod_even hn_even hodd
  have hreg : (mulCayley (S : Set (Multiplicative (ZMod n)))).IsRegularOfDegree S.card :=
    mulCayley_isRegularOfDegree h1 hsymm
  have hE_reg : (mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet 0 S.card E :=
    zmod_evenSet_isProperRegularSet hn2 hn_even hsymm hodd
  have hO_reg : (mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet 0 S.card O := by
    rw [hO_eq]; simpa using hreg.isProperRegularSet_compl hE_reg
  constructor
  · intro hC
    have hbipC := hC.isBipartiteWith hreg
    have hbipE := zmod_isBipartiteWith_evenSet hn_even h1 hsymm hodd
    have hwalk (a x : Multiplicative (ZMod n))
        (p : (mulCayley (S : Set (Multiplicative (ZMod n)))).Walk a x) :
        (a ∈ C ↔ x ∈ C) ↔ (a ∈ E ↔ x ∈ E) := by
      induction p with
      | nil => simp
      | @cons u v w hadj _ ih =>
        have hC_step := isBipartiteWith_mem_iff_notMem_of_adj hbipC hadj
        have hE_step := isBipartiteWith_mem_iff_notMem_of_adj hbipE hadj
        tauto
    have h1E : (1 : Multiplicative (ZMod n)) ∈ E := ⟨0, Even.zero, by simp⟩
    by_cases h1C : (1 : Multiplicative (ZMod n)) ∈ C
    · left; ext x; obtain ⟨p⟩ := hconn 1 x; have := hwalk 1 x p; tauto
    · right; change C = O; rw [hO_eq]; ext x; obtain ⟨p⟩ := hconn 1 x
      have := hwalk 1 x p; simp only [Set.mem_compl_iff]; tauto
  · rintro (rfl | rfl)
    · exact hE_reg
    · exact hO_reg

end NonexistenceAndCyclic

/-! ### 6. Non-Commutative Sharpness Witness on `Equiv.Perm (Fin 3)` -/

section PermThreeWitness

private def permThreeS : Finset (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1}

private def permThreeC : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1}

private lemma permThree_swap01_ne_one : Equiv.swap (0 : Fin 3) 1 ≠ 1 := fun h ↦ by
  have := DFunLike.congr_fun h 0; simp at this

private lemma permThree_c1_ne_c2 :
    Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 0 2 * Equiv.swap 0 1 := fun h ↦ by
  have h' := congrArg (fun x ↦ (Equiv.swap (0 : Fin 3) 2)⁻¹ * x) h
  simp only [inv_mul_cancel, inv_mul_cancel_left] at h'
  exact permThree_swap01_ne_one h'.symm

private lemma permThree_swap01_mul_c1_notMem :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 ∉ permThreeC := by
  simp only [permThreeC, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h ↦ by have := DFunLike.congr_fun h 1; simp [Equiv.swap_apply_def] at this,
    fun h ↦ by have := DFunLike.congr_fun h 0; simp [Equiv.swap_apply_def] at this⟩

private lemma permThree_c_ne_univ : permThreeC ≠ Finset.univ := fun h ↦ by
  have hmem : (1 : Equiv.Perm (Fin 3)) ∈ permThreeC := h ▸ Finset.mem_univ _
  simp only [permThreeC, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · have := DFunLike.congr_fun h1 0; simp at this
  · have := DFunLike.congr_fun h2 0; simp [Equiv.swap_apply_def] at this

private lemma permThree_indicator_S :
    MonoidAlgebra.indicatorSum ℤ permThreeS =
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℤ) := by simp [permThreeS]

private lemma permThree_indicator_C :
    MonoidAlgebra.indicatorSum ℤ permThreeC =
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 2) (1 : ℤ) +
        MonoidAlgebra.single (Equiv.swap 0 2 * Equiv.swap 0 1) (1 : ℤ) := by
  rw [permThreeC, MonoidAlgebra.indicatorSum_def, Finset.sum_pair permThree_c1_ne_c2]

private lemma permThree_indicator_right_eq :
    MonoidAlgebra.indicatorSum ℤ permThreeC * MonoidAlgebra.indicatorSum ℤ permThreeS =
      MonoidAlgebra.indicatorSum ℤ permThreeC := by
  rw [permThree_indicator_S, permThree_indicator_C, add_mul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, mul_one, mul_assoc, Equiv.swap_mul_self, mul_one, add_comm]

/-- In `Equiv.Perm (Fin 3)` with `S = {Equiv.swap 0 1}`, the set
`C = {Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1}` is proper `(1, 0)`-regular in
`mulCayley (S : Set (Equiv.Perm (Fin 3)))`. -/
theorem isProperRegularSet_mulCayley_perm_three_swap_one_zero :
    (mulCayley (({Equiv.swap (0 : Fin 3) 1} : Finset (Equiv.Perm (Fin 3))) :
        Set (Equiv.Perm (Fin 3)))).IsProperRegularSet 1 0
      (({Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 2 * Equiv.swap 0 1} :
        Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
  change (mulCayley (permThreeS : Set (Equiv.Perm (Fin 3)))).IsProperRegularSet 1 0
    (permThreeC : Set (Equiv.Perm (Fin 3)))
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉ permThreeS := by
    simp only [permThreeS, Finset.mem_singleton]; exact permThree_swap01_ne_one.symm
  have hsymm : ∀ s ∈ permThreeS, s⁻¹ ∈ permThreeS := fun s hs ↦ by
    simp only [permThreeS, Finset.mem_singleton] at hs ⊢; subst hs; exact Equiv.swap_inv 0 1
  rw [mulCayley_isProperRegularSet_iff_monoidAlgebra h1 hsymm 1 0]
  refine ⟨⟨Equiv.swap 0 2, by simp [permThreeC]⟩, permThree_c_ne_univ, ?_⟩
  rw [permThree_indicator_right_eq]; simp

/-- In `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`, the right-multiplication identity
`indicatorSum ℤ C * indicatorSum ℤ S + (-1 : ℤ) • indicatorSum ℤ C = 0` holds for
`S = {Equiv.swap 0 1}` and `C = {Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1}`. -/
theorem indicatorSum_perm_three_swap_mul_add_eq_zero :
    MonoidAlgebra.indicatorSum ℤ
        ({Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 2 * Equiv.swap 0 1} :
          Finset (Equiv.Perm (Fin 3))) *
        MonoidAlgebra.indicatorSum ℤ ({Equiv.swap (0 : Fin 3) 1} : Finset (Equiv.Perm (Fin 3))) +
      (-1 : ℤ) • MonoidAlgebra.indicatorSum ℤ
        ({Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 2 * Equiv.swap 0 1} :
          Finset (Equiv.Perm (Fin 3))) = 0 := by
  change MonoidAlgebra.indicatorSum ℤ permThreeC * MonoidAlgebra.indicatorSum ℤ permThreeS +
      (-1 : ℤ) • MonoidAlgebra.indicatorSum ℤ permThreeC = 0
  rw [permThree_indicator_right_eq]; simp

/-- In `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`, left and right multiplication by
`indicatorSum ℤ {Equiv.swap 0 1}` on
`indicatorSum ℤ {Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1}` do not commute. -/
theorem indicatorSum_perm_three_swap_mul_ne_mul :
    MonoidAlgebra.indicatorSum ℤ ({Equiv.swap (0 : Fin 3) 1} : Finset (Equiv.Perm (Fin 3))) *
        MonoidAlgebra.indicatorSum ℤ
          ({Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 2 * Equiv.swap 0 1} :
            Finset (Equiv.Perm (Fin 3))) ≠
      MonoidAlgebra.indicatorSum ℤ
          ({Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 2 * Equiv.swap 0 1} :
            Finset (Equiv.Perm (Fin 3))) *
        MonoidAlgebra.indicatorSum ℤ
          ({Equiv.swap (0 : Fin 3) 1} : Finset (Equiv.Perm (Fin 3))) := by
  change MonoidAlgebra.indicatorSum ℤ permThreeS * MonoidAlgebra.indicatorSum ℤ permThreeC ≠
      MonoidAlgebra.indicatorSum ℤ permThreeC * MonoidAlgebra.indicatorSum ℤ permThreeS
  rw [permThree_indicator_right_eq]
  intro heq
  let w : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) ↦ x.coeff w) heq
  have hrhs : (MonoidAlgebra.indicatorSum ℤ permThreeC).coeff w = 0 :=
    MonoidAlgebra.coeff_indicatorSum_of_notMem ℤ permThree_swap01_mul_c1_notMem
  have hlhs : (MonoidAlgebra.indicatorSum ℤ permThreeS *
      MonoidAlgebra.indicatorSum ℤ permThreeC).coeff w = 1 := by
    rw [permThree_indicator_S, permThree_indicator_C, mul_add, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add, add_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    simp [w]
  rw [hlhs, hrhs] at hcoeff; exact one_ne_zero hcoeff

/-- In `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))`, the left-multiplication counterpart
`indicatorSum ℤ S * indicatorSum ℤ C + (-1 : ℤ) • indicatorSum ℤ C ≠ 0` fails when `S` is not
conjugation-closed. -/
theorem indicatorSum_perm_three_swap_left_mul_add_ne_zero :
    MonoidAlgebra.indicatorSum ℤ ({Equiv.swap (0 : Fin 3) 1} : Finset (Equiv.Perm (Fin 3))) *
        MonoidAlgebra.indicatorSum ℤ
          ({Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 2 * Equiv.swap 0 1} :
            Finset (Equiv.Perm (Fin 3))) +
      (-1 : ℤ) • MonoidAlgebra.indicatorSum ℤ
        ({Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 2 * Equiv.swap 0 1} :
          Finset (Equiv.Perm (Fin 3))) ≠ 0 := by
  intro hzero
  have hzero' : MonoidAlgebra.indicatorSum ℤ permThreeS *
      MonoidAlgebra.indicatorSum ℤ permThreeC +
      (-1 : ℤ) • MonoidAlgebra.indicatorSum ℤ permThreeC = 0 := hzero
  have heq : MonoidAlgebra.indicatorSum ℤ permThreeS * MonoidAlgebra.indicatorSum ℤ permThreeC =
      MonoidAlgebra.indicatorSum ℤ permThreeC := by
    simpa [add_assoc, neg_smul, one_smul] using
      congrArg (· + MonoidAlgebra.indicatorSum ℤ permThreeC) hzero'
  exact indicatorSum_perm_three_swap_mul_ne_mul
    (by
      change MonoidAlgebra.indicatorSum ℤ permThreeS * MonoidAlgebra.indicatorSum ℤ permThreeC =
        MonoidAlgebra.indicatorSum ℤ permThreeC * MonoidAlgebra.indicatorSum ℤ permThreeS
      rw [permThree_indicator_right_eq]
      exact heq)

end PermThreeWitness

end SimpleGraph
