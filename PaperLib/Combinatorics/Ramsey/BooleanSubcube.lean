module

public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Order.Chain.SymmetricChain
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FinCases

/-!
# $\mathcal{X}$-Good Boolean Subcubes, Central Binomial Upper Bounds, and Induced Subcube Density

This module develops the structural theory of $\mathcal{X}$-good Boolean embeddings in powerset
lattices, elementary central binomial square-root bounds, and the induced Boolean-subcube density
bound ($La^*(N, P) = o(2^N)$) via symmetric chain decompositions and a Kővári–Sós–Turán grid
argument:

1. **$\mathcal{X}$-good embeddings and copies (`Order.IsXGoodEmbedding`, `Order.IsXGoodCopy`)**:
   an order embedding $\psi : \mathcal{P}(X) \hookrightarrow_o \mathcal{P}(\iota)$ is $X$-good when
   $\psi(S) \cap X = S$ for every $S \subseteq X$, and a family $Q \subseteq \mathcal{P}(\iota)$ is
   an $X$-good copy if it is the range of a (necessarily unique) $X$-good embedding. We provide full
   `_def`/`_iff`/congruence/uniqueness APIs, shift constructions, and `Equiv` transport.
2. **Axenovich–Walzer Lemma (`Order.exists_isXGoodEmbedding_of_orderEmbedding`,
   `Order.exists_isXGoodCopy_of_isPosetPatternSubposet`)**: every induced copy of
   $\mathrm{Finset}\,(\mathrm{Fin}\,n)$ (or $\mathrm{Finset}\,\alpha$) in a powerset lattice is
   $X$-good for some $n$-element defining subset $X$ (contained in the top element of the copy).
3. **Central binomial upper bounds (`Nat.choose_half_sq_mul_le`,
   `Real.choose_half_le_two_pow_div_sqrt`)**: elementary inductive proof of
   $\binom{n}{\lfloor n/2 \rfloor}^2 (n + 1) \le 4^n$ and its real square-root corollary for
   $1 \le n$.
4. **Induced $Q_m$-free subcube density bound (`Finset.exists_subcube_grid_of_le_mul_card`,
   `Finset.exists_card_lt_two_pow_sub_of_isPosetPatternFree_finset`,
   `Finset.exists_card_lt_two_pow_sub_of_isPosetPatternFree`)**: combining a multidimensional
   Kővári–Sós–Turán grid lemma on $(\mathrm{Fin}\,t)^m$ with the symmetric chain decomposition
   (`Order.exists_isSymmetricChainDecomp_chainProd`) and the central binomial bound proves that for
   every finite partial order $P$ and $n \in \mathbb{N}$, every induced $P$-free family
   $\mathcal{F} \subseteq \mathrm{Finset}\,(\mathrm{Fin}\,N)$ satisfies $|\mathcal{F}| < 2^{N - n}$
   for all sufficiently large $N$.
5. **Nontrivial positive and negative witnesses**: separating `Order.IsXGoodEmbedding` from
   `Order.IsXGoodCopy` on `{0, 1} : Finset (Fin 4)` and demonstrating defining-set dependence on
   `Finset (Fin 4)`.

## Main declarations

- `Order.IsXGoodEmbedding`, `Order.isXGoodEmbedding_def`, `Order.isXGoodEmbedding_iff`,
  `Order.IsXGoodEmbedding.inter_eq`, `Order.IsXGoodEmbedding.subset_apply`,
  `Order.IsXGoodEmbedding.mem_apply_iff_of_mem`, `Order.isXGoodEmbedding_congr`,
  `Order.IsXGoodEmbedding.eq_of_range_eq`, `Order.orderEmbeddingOfXGood`,
  `Order.xGoodShiftEmbedding`, `Order.isXGoodEmbedding_xGoodShiftEmbedding`.
- `Order.IsXGoodCopy`, `Order.isXGoodCopy_def`, `Order.isXGoodCopy_iff`,
  `Order.IsXGoodEmbedding.isXGoodCopy`, `Order.IsXGoodCopy.isPosetPatternSubposet`,
  `Order.IsXGoodCopy.isPosetPatternSubposet_finset`,
  `Order.IsXGoodCopy.existsUnique_mem_inter_eq`, `Order.isXGoodCopy_xGoodShift`,
  `Order.powersetMapOrderIso`, `Order.isXGoodCopy_map_equiv_iff`.
- `Order.exists_isXGoodEmbedding_of_orderEmbedding_finset`,
  `Order.exists_isXGoodEmbedding_of_orderEmbedding`,
  `Order.exists_isXGoodEmbedding_subset_of_orderEmbedding`,
  `Order.exists_isXGoodCopy_of_isPosetPatternSubposet`,
  `Order.exists_isXGoodCopy_subset_of_isPosetPatternSubposet`.
- `Nat.choose_half_sq_mul_succ_le`, `Nat.choose_half_sq_mul_le`,
  `Real.choose_half_le_two_pow_div_sqrt`, `Real.choose_half_le_two_pow_div_sqrt_add_one`,
  `Real.not_choose_half_le_two_pow_div_sqrt_zero`.
- `Finset.exists_subcube_grid_of_le_mul_card`, `Finset.subcubeGridEmbedding`,
  `Finset.exists_card_lt_two_pow_sub_of_isPosetPatternFree_finset`,
  `Finset.exists_card_lt_two_pow_sub_of_isPosetPatternFree`.
- `Order.exists_isXGoodEmbedding_and_not`, `Order.exists_isXGoodCopy_and_not`.

## References

* Maria Axenovich, Christian Winter, *Poset Ramsey number $R(P,Q_n)$. II. N-shaped poset*,
  arXiv:2211.02440 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Order

/-! ### 1. X-Good Embeddings and X-Good Copies -/

section XGoodSubcubes

variable {ι : Type*} [DecidableEq ι]

/-- An order embedding `ψ : ↥X.powerset ↪o Finset ι` is `X`-good if every `S : ↥X.powerset`
satisfies `ψ S ∩ X = S.1`. -/
def IsXGoodEmbedding (X : Finset ι) (ψ : ↥X.powerset ↪o Finset ι) : Prop :=
  ∀ S : ↥X.powerset, ψ S ∩ X = S.val

/-- Definitional unfolding of `Order.IsXGoodEmbedding`. -/
theorem isXGoodEmbedding_def (X : Finset ι) (ψ : ↥X.powerset ↪o Finset ι) :
    IsXGoodEmbedding X ψ = (∀ S : ↥X.powerset, ψ S ∩ X = S.val) := rfl

/-- Characterization of `Order.IsXGoodEmbedding`. -/
@[simp, grind =]
theorem isXGoodEmbedding_iff {X : Finset ι} {ψ : ↥X.powerset ↪o Finset ι} :
    IsXGoodEmbedding X ψ ↔ ∀ S : ↥X.powerset, ψ S ∩ X = S.val := Iff.rfl

/-- Evaluation of an `X`-good embedding intersected with `X` recovers `S.1`. -/
theorem IsXGoodEmbedding.inter_eq {X : Finset ι} {ψ : ↥X.powerset ↪o Finset ι}
    (hψ : IsXGoodEmbedding X ψ) (S : ↥X.powerset) : ψ S ∩ X = S.val := hψ S

/-- Every value `ψ S` of an `X`-good embedding contains `S.1`. -/
theorem IsXGoodEmbedding.subset_apply {X : Finset ι} {ψ : ↥X.powerset ↪o Finset ι}
    (hψ : IsXGoodEmbedding X ψ) (S : ↥X.powerset) : S.val ⊆ ψ S := by
  rw [← hψ S]; exact Finset.inter_subset_left

/-- Inside `X`, membership in `ψ S` coincides with membership in `S.1`. -/
theorem IsXGoodEmbedding.mem_apply_iff_of_mem {X : Finset ι} {ψ : ↥X.powerset ↪o Finset ι}
    (hψ : IsXGoodEmbedding X ψ) (S : ↥X.powerset) {x : ι} (hx : x ∈ X) :
    x ∈ ψ S ↔ x ∈ S.val := by
  have h := congrArg (x ∈ ·) (hψ S)
  simpa [Finset.mem_inter, hx] using h

/-- Pointwise congruence for `Order.IsXGoodEmbedding`. -/
theorem isXGoodEmbedding_congr {X : Finset ι} {ψ₁ ψ₂ : ↥X.powerset ↪o Finset ι}
    (h : ∀ S, ψ₁ S = ψ₂ S) : IsXGoodEmbedding X ψ₁ ↔ IsXGoodEmbedding X ψ₂ := by
  simp [isXGoodEmbedding_iff, h]

/-- An `X`-good embedding is uniquely determined by its range. -/
theorem IsXGoodEmbedding.eq_of_range_eq {X : Finset ι} {ψ₁ ψ₂ : ↥X.powerset ↪o Finset ι}
    (h₁ : IsXGoodEmbedding X ψ₁) (h₂ : IsXGoodEmbedding X ψ₂)
    (hrange : Set.range ψ₁ = Set.range ψ₂) : ψ₁ = ψ₂ := by
  ext1 S
  have hmem : ψ₁ S ∈ Set.range ψ₂ := hrange ▸ ⟨S, rfl⟩
  obtain ⟨S', hS'⟩ := hmem
  have hS : S' = S := Subtype.ext <| by
    rw [← h₂ S', hS', h₁ S]
  rw [← hS', hS]

/-- Any monotone map `f : ↥X.powerset → Finset ι` satisfying `∀ S, f S ∩ X = S.1` is
automatically an `X`-good order embedding. -/
def orderEmbeddingOfXGood (X : Finset ι) (f : ↥X.powerset → Finset ι) (hmono : Monotone f)
    (hgood : ∀ S : ↥X.powerset, f S ∩ X = S.val) : ↥X.powerset ↪o Finset ι :=
  OrderEmbedding.ofMapLEIff f fun S T ↦
    ⟨fun h ↦ by
      change S.val ⊆ T.val
      rw [← hgood S, ← hgood T]
      exact Finset.inter_subset_inter h Finset.Subset.rfl,
     fun h ↦ hmono h⟩

@[simp, grind =]
theorem orderEmbeddingOfXGood_apply (X : Finset ι) (f : ↥X.powerset → Finset ι)
    (hmono : Monotone f) (hgood : ∀ S : ↥X.powerset, f S ∩ X = S.val) (S : ↥X.powerset) :
    orderEmbeddingOfXGood X f hmono hgood S = f S := rfl

/-- The embedding constructed by `Order.orderEmbeddingOfXGood` is `X`-good. -/
theorem isXGoodEmbedding_orderEmbeddingOfXGood (X : Finset ι) (f : ↥X.powerset → Finset ι)
    (hmono : Monotone f) (hgood : ∀ S : ↥X.powerset, f S ∩ X = S.val) :
    IsXGoodEmbedding X (orderEmbeddingOfXGood X f hmono hgood) := hgood

/-- The `Y`-shift embedding `S ↦ S.1 ∪ Y` for `Disjoint X Y`. -/
def xGoodShiftEmbedding (X Y : Finset ι) (hXY : Disjoint X Y) :
    ↥X.powerset ↪o Finset ι :=
  orderEmbeddingOfXGood X (fun S ↦ S.val ∪ Y)
    (fun _ _ h ↦ Finset.union_subset_union_left h)
    fun S ↦ by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hXY.symm,
        Finset.union_empty]
      exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp S.property)

@[simp, grind =]
theorem xGoodShiftEmbedding_apply (X Y : Finset ι) (hXY : Disjoint X Y) (S : ↥X.powerset) :
    xGoodShiftEmbedding X Y hXY S = S.val ∪ Y := rfl

/-- Every disjoint shift embedding `xGoodShiftEmbedding` is `X`-good. -/
theorem isXGoodEmbedding_xGoodShiftEmbedding (X Y : Finset ι) (hXY : Disjoint X Y) :
    IsXGoodEmbedding X (xGoodShiftEmbedding X Y hXY) :=
  isXGoodEmbedding_orderEmbeddingOfXGood X _ _ _

/-- A set `Q : Set (Finset ι)` is an `X`-good copy of `X.powerset` if there exists an `X`-good
embedding `ψ : ↥X.powerset ↪o Finset ι` with `Set.range ψ = Q`. -/
def IsXGoodCopy (X : Finset ι) (Q : Set (Finset ι)) : Prop :=
  ∃ ψ : ↥X.powerset ↪o Finset ι, IsXGoodEmbedding X ψ ∧ Set.range ψ = Q

/-- Definitional unfolding of `Order.IsXGoodCopy`. -/
theorem isXGoodCopy_def (X : Finset ι) (Q : Set (Finset ι)) :
    IsXGoodCopy X Q =
      (∃ ψ : ↥X.powerset ↪o Finset ι, IsXGoodEmbedding X ψ ∧ Set.range ψ = Q) := rfl

/-- Characterization of `Order.IsXGoodCopy`. -/
@[simp, grind =]
theorem isXGoodCopy_iff {X : Finset ι} {Q : Set (Finset ι)} :
    IsXGoodCopy X Q ↔
      ∃ ψ : ↥X.powerset ↪o Finset ι, IsXGoodEmbedding X ψ ∧ Set.range ψ = Q := Iff.rfl

/-- The range of any `X`-good embedding is an `X`-good copy. -/
theorem IsXGoodEmbedding.isXGoodCopy {X : Finset ι} {ψ : ↥X.powerset ↪o Finset ι}
    (hψ : IsXGoodEmbedding X ψ) : IsXGoodCopy X (Set.range ψ) :=
  ⟨ψ, hψ, rfl⟩

/-- An `X`-good copy is an induced subposet order-isomorphic to `↥X.powerset`. -/
theorem IsXGoodCopy.isPosetPatternSubposet {X : Finset ι} {Q : Set (Finset ι)}
    (hQ : IsXGoodCopy X Q) : IsPosetPatternSubposet (↥X.powerset) Q := by
  rcases hQ with ⟨ψ, _, rfl⟩
  exact isPosetPatternSubposet_range_of_orderEmbedding ψ

private def powersetOrderIsoFinsetSubtype (X : Finset ι) :
    ↥X.powerset ≃o Finset ↥X where
  toFun S := X.attach.filter fun x ↦ x.val ∈ S.val
  invFun T := ⟨T.image Subtype.val, Finset.mem_powerset.mpr fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact x.property⟩
  left_inv S := Subtype.ext <| by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨x, hxS, hxy⟩ ↦ hxy ▸ hxS,
      fun hyS ↦ ⟨⟨y, Finset.mem_powerset.mp S.property hyS⟩, hyS, rfl⟩⟩
  right_inv T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_image]
    exact ⟨fun ⟨y, hyT, hyx⟩ ↦ Subtype.ext hyx ▸ hyT, fun hxT ↦ ⟨x, hxT, rfl⟩⟩
  map_rel_iff' := by
    intro S₁ S₂
    change (X.attach.filter fun x ↦ x.val ∈ S₁.val) ⊆ (X.attach.filter fun x ↦ x.val ∈ S₂.val) ↔
      S₁.val ⊆ S₂.val
    refine ⟨fun h y hy₁ ↦ ?_, fun h x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
      ⟨Finset.mem_attach X ⟨y, Finset.mem_powerset.mp S₁.property hy₁⟩, hy₁⟩))).2

/-- An `X`-good copy is an induced copy of `Finset (Fin X.card)`. -/
theorem IsXGoodCopy.isPosetPatternSubposet_finset {X : Finset ι} {Q : Set (Finset ι)}
    (hQ : IsXGoodCopy X Q) : IsPosetPatternSubposet (Finset (Fin X.card)) Q := by
  have e : ↥X.powerset ≃o Finset (Fin X.card) :=
    (powersetOrderIsoFinsetSubtype X).trans
      (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq (Fintype.card_coe X)))
  exact (e.isPosetPatternSubposet_left_iff).mp hQ.isPosetPatternSubposet

/-- Every `X`-good copy is nonempty. -/
theorem IsXGoodCopy.nonempty {X : Finset ι} {Q : Set (Finset ι)} (hQ : IsXGoodCopy X Q) :
    Q.Nonempty := by
  rcases hQ with ⟨ψ, _, rfl⟩
  exact ⟨ψ ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset X)⟩, ⟨_, rfl⟩⟩

/-- In any `X`-good copy `Q`, every subset `S ⊆ X` is realized as `A ∩ X` by a unique element
`A ∈ Q`. -/
theorem IsXGoodCopy.existsUnique_mem_inter_eq {X : Finset ι} {Q : Set (Finset ι)}
    (hQ : IsXGoodCopy X Q) {S : Finset ι} (hSX : S ⊆ X) :
    ∃! A, A ∈ Q ∧ A ∩ X = S := by
  rcases hQ with ⟨ψ, hψ, rfl⟩
  refine ⟨ψ ⟨S, Finset.mem_powerset.mpr hSX⟩, ⟨⟨_, rfl⟩, hψ _⟩, ?_⟩
  rintro A ⟨⟨T, rfl⟩, hT⟩
  have hTS : T = ⟨S, Finset.mem_powerset.mpr hSX⟩ := Subtype.ext <| by
    rw [← hψ T, hT]
  rw [hTS]

/-- Every disjoint shift image is an `X`-good copy. -/
theorem isXGoodCopy_xGoodShift (X Y : Finset ι) (hXY : Disjoint X Y) :
    IsXGoodCopy X (Set.range (xGoodShiftEmbedding X Y hXY)) :=
  (isXGoodEmbedding_xGoodShiftEmbedding X Y hXY).isXGoodCopy

end XGoodSubcubes

section XGoodMap

/-- Canonical order isomorphism `↥X.powerset ≃o ↥(X.map e.toEmbedding).powerset` induced by an
equivalence `e : ι ≃ ι'`. -/
def powersetMapOrderIso {ι ι' : Type*} (e : ι ≃ ι') (X : Finset ι) :
    ↥X.powerset ≃o ↥(X.map e.toEmbedding).powerset where
  toFun S := ⟨S.val.map e.toEmbedding,
    Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp S.property))⟩
  invFun T := ⟨T.val.map e.symm.toEmbedding, Finset.mem_powerset.mpr fun x hx ↦ by
    rw [Finset.mem_map] at hx
    rcases hx with ⟨y, hyT, rfl⟩
    have hyX := Finset.mem_powerset.mp T.property hyT
    rw [Finset.mem_map] at hyX
    rcases hyX with ⟨x', hx'X, hx'y⟩
    simpa [← hx'y] using hx'X⟩
  left_inv S := Subtype.ext <| by ext x; simp
  right_inv T := Subtype.ext <| by ext y; simp
  map_rel_iff' := Finset.map_subset_map

@[simp, grind =]
theorem powersetMapOrderIso_apply {ι ι' : Type*} (e : ι ≃ ι')
    (X : Finset ι) (S : ↥X.powerset) :
    (powersetMapOrderIso e X S).val = S.val.map e.toEmbedding := rfl

@[simp, grind =]
theorem powersetMapOrderIso_symm_apply {ι ι' : Type*} (e : ι ≃ ι')
    (X : Finset ι) (T : ↥(X.map e.toEmbedding).powerset) :
    ((powersetMapOrderIso e X).symm T).val = T.val.map e.symm.toEmbedding := rfl

private lemma map_inter_map {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (A B : Finset ι) :
    A.map e.toEmbedding ∩ B.map e.toEmbedding = (A ∩ B).map e.toEmbedding :=
  (Finset.map_inter (f := e.toEmbedding) A B).symm

private lemma isXGoodCopy_map_equiv {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') {X : Finset ι} {Q : Set (Finset ι)} (hQ : IsXGoodCopy X Q) :
    IsXGoodCopy (X.map e.toEmbedding) (finsetOrderIsoOfEquiv e '' Q) := by
  rcases hQ with ⟨ψ, hψ, rfl⟩
  let ψ' : ↥(X.map e.toEmbedding).powerset ↪o Finset ι' :=
    ((powersetMapOrderIso e X).symm.toOrderEmbedding.trans ψ).trans
      (finsetOrderIsoOfEquiv e).toOrderEmbedding
  refine ⟨ψ', fun T ↦ ?_, ?_⟩
  · have hinter := hψ ((powersetMapOrderIso e X).symm T)
    have hcongr := congrArg (fun s ↦ s.map e.toEmbedding) hinter
    rw [← map_inter_map, powersetMapOrderIso_symm_apply] at hcongr
    have hT : (T.val.map e.symm.toEmbedding).map e.toEmbedding = T.val := by ext y; simp
    rw [hT] at hcongr
    simpa [ψ', finsetOrderIsoOfEquiv_apply] using hcongr
  · ext B
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨T, rfl⟩
      exact ⟨ψ ((powersetMapOrderIso e X).symm T), ⟨(powersetMapOrderIso e X).symm T, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
      refine ⟨powersetMapOrderIso e X S, ?_⟩
      change finsetOrderIsoOfEquiv e (ψ ((powersetMapOrderIso e X).symm
        (powersetMapOrderIso e X S))) = finsetOrderIsoOfEquiv e (ψ S)
      rw [(powersetMapOrderIso e X).symm_apply_apply]

/-- Equivalence invariance of `Order.IsXGoodCopy` under ambient ground-set equivalences. -/
theorem isXGoodCopy_map_equiv_iff {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (X : Finset ι) (Q : Set (Finset ι)) :
    IsXGoodCopy (X.map e.toEmbedding) (finsetOrderIsoOfEquiv e '' Q) ↔ IsXGoodCopy X Q := by
  refine ⟨fun h ↦ ?_, isXGoodCopy_map_equiv e⟩
  have hback := isXGoodCopy_map_equiv e.symm h
  have hX : (X.map e.toEmbedding).map e.symm.toEmbedding = X := by ext x; simp
  have hQ : finsetOrderIsoOfEquiv e.symm '' (finsetOrderIsoOfEquiv e '' Q) = Q := by
    ext A
    simp only [Set.mem_image, finsetOrderIsoOfEquiv_apply]
    exact ⟨fun ⟨_, ⟨B, hBQ, rfl⟩, hBA⟩ ↦ by
      have : B = A := by ext x; simpa using Finset.ext_iff.mp hBA (e.symm (e x))
      exact this ▸ hBQ,
      fun hAQ ↦ ⟨A.map e.toEmbedding, ⟨A, hAQ, rfl⟩, by ext x; simp⟩⟩
  rwa [hX, hQ] at hback

end XGoodMap

/-! ### 2. Axenovich–Walzer Lemma -/

section AxenovichWalzer

private theorem exists_isXGoodEmbedding_aux {α ι : Type*} [Fintype α] [DecidableEq ι]
    (ψ : Finset α ↪o Finset ι) :
    ∃ (X : Finset ι) (ψ' : ↥X.powerset ↪o Finset ι),
      X.card = Fintype.card α ∧ X ⊆ ψ Finset.univ ∧
        IsXGoodEmbedding X ψ' ∧ Set.range ψ' = Set.range ψ := by
  classical
  have hex : ∀ i : α, ∃ y : ι, y ∈ ψ {i} \ ψ (Finset.univ.erase i) := fun i ↦
    Finset.sdiff_nonempty.mpr fun hsub ↦
      (Finset.notMem_erase i Finset.univ)
        ((ψ.le_iff_le.mp hsub) (Finset.mem_singleton_self i))
  choose x hx using hex
  have hx_mem : ∀ i : α, x i ∈ ψ {i} := fun i ↦ (Finset.mem_sdiff.mp (hx i)).1
  have hx_not : ∀ i : α, x i ∉ ψ (Finset.univ.erase i) := fun i ↦ (Finset.mem_sdiff.mp (hx i)).2
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    have hsub : ({i} : Finset α) ⊆ Finset.univ.erase j :=
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    have hmem : x i ∈ ψ (Finset.univ.erase j) := ψ.monotone hsub (hx_mem i)
    exact hx_not j (hij ▸ hmem)
  let X : Finset ι := Finset.univ.image x
  have hX_card : X.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ]
  have hX_sub : X ⊆ ψ Finset.univ := fun y hy ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ψ.monotone (Finset.subset_univ {i}) (hx_mem i)
  let φ : ↥X.powerset ≃o Finset α :=
    { toFun := fun S ↦ Finset.univ.filter fun i : α ↦ x i ∈ S.val
      invFun := fun A ↦ ⟨A.image x, Finset.mem_powerset.mpr
        (Finset.image_subset_image (Finset.subset_univ A))⟩
      left_inv := fun S ↦ Subtype.ext <| by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hiS, hiy⟩ ↦ hiy ▸ hiS, fun hyS ↦ ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp S.property hyS)
        exact ⟨i, hyS, rfl⟩
      right_inv := fun A ↦ by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
        exact ⟨fun ⟨j, hjA, hji⟩ ↦ hx_inj hji ▸ hjA, fun hiA ↦ ⟨i, hiA, rfl⟩⟩
      map_rel_iff' := by
        intro S₁ S₂
        change (Finset.univ.filter fun i : α ↦ x i ∈ S₁.val) ⊆
            (Finset.univ.filter fun i : α ↦ x i ∈ S₂.val) ↔ S₁.val ⊆ S₂.val
        refine ⟨fun h y hy₁ ↦ ?_, fun h i hi ↦ ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp S₁.property hy₁)
          exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy₁⟩))).2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact h hi }
  let ψ' : ↥X.powerset ↪o Finset ι := φ.toOrderEmbedding.trans ψ
  have hgood : IsXGoodEmbedding X ψ' := fun S ↦ by
    ext y
    simp only [Finset.mem_inter]
    change (y ∈ ψ (φ S) ∧ y ∈ X) ↔ y ∈ S.val
    refine ⟨fun ⟨hyψ, hyX⟩ ↦ ?_, fun hyS ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyX
      by_contra hnotS
      have hsub : φ S ⊆ Finset.univ.erase i := fun j hj ↦
        Finset.mem_erase.mpr
          ⟨fun hij ↦ hnotS (hij ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
      exact hx_not i (ψ.monotone hsub hyψ)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp S.property hyS)
      have hiφ : i ∈ φ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyS⟩
      have hsub : ({i} : Finset α) ⊆ φ S := Finset.singleton_subset_iff.mpr hiφ
      exact ⟨ψ.monotone hsub (hx_mem i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hrange : Set.range ψ' = Set.range ψ := by
    ext A
    exact ⟨fun ⟨S, hS⟩ ↦ ⟨φ S, hS⟩, fun ⟨B, hB⟩ ↦ ⟨φ.symm B, by simp [ψ', hB]⟩⟩
  exact ⟨X, ψ', hX_card, hX_sub, hgood, hrange⟩

/-- **Axenovich–Walzer Lemma** (finite index type): every order embedding
`ψ : Finset α ↪o Finset ι` admits a defining subset `X : Finset ι` of size `Fintype.card α`
and an `X`-good embedding `ψ' : ↥X.powerset ↪o Finset ι` with the same range as `ψ`. -/
theorem exists_isXGoodEmbedding_of_orderEmbedding_finset {α ι : Type*} [Fintype α] [DecidableEq ι]
    (ψ : Finset α ↪o Finset ι) :
    ∃ (X : Finset ι) (ψ' : ↥X.powerset ↪o Finset ι),
      X.card = Fintype.card α ∧ IsXGoodEmbedding X ψ' ∧ Set.range ψ' = Set.range ψ :=
  let ⟨X, ψ', hcard, _, hgood, hrange⟩ := exists_isXGoodEmbedding_aux ψ
  ⟨X, ψ', hcard, hgood, hrange⟩

/-- **Axenovich–Walzer Lemma**: every order embedding `ψ : Finset (Fin n) ↪o Finset ι` admits a
defining subset `X : Finset ι` of cardinality `n` and an `X`-good embedding
`ψ' : ↥X.powerset ↪o Finset ι` with `Set.range ψ' = Set.range ψ`. -/
theorem exists_isXGoodEmbedding_of_orderEmbedding {ι : Type*} [DecidableEq ι] {n : ℕ}
    (ψ : Finset (Fin n) ↪o Finset ι) :
    ∃ (X : Finset ι) (ψ' : ↥X.powerset ↪o Finset ι),
      X.card = n ∧ IsXGoodEmbedding X ψ' ∧ Set.range ψ' = Set.range ψ := by
  simpa using exists_isXGoodEmbedding_of_orderEmbedding_finset ψ

/-- Variant of the Axenovich–Walzer Lemma tracking ambient containment: if every set in the image
of `ψ : Finset (Fin n) ↪o Finset ι` lies in `Z`, then the defining set `X` also satisfies
`X ⊆ Z`. -/
theorem exists_isXGoodEmbedding_subset_of_orderEmbedding {ι : Type*} [DecidableEq ι] {n : ℕ}
    {Z : Finset ι} (ψ : Finset (Fin n) ↪o Finset ι) (hZ : ∀ S : Finset (Fin n), ψ S ⊆ Z) :
    ∃ (X : Finset ι) (ψ' : ↥X.powerset ↪o Finset ι),
      X ⊆ Z ∧ X.card = n ∧ IsXGoodEmbedding X ψ' ∧ Set.range ψ' = Set.range ψ := by
  obtain ⟨X, ψ', hcard, hsub, hgood, hrange⟩ := exists_isXGoodEmbedding_aux ψ
  exact ⟨X, ψ', hsub.trans (hZ Finset.univ), by simpa using hcard, hgood, hrange⟩

/-- Every induced `Finset (Fin n)`-subposet `Q` in `Finset ι` is an `X`-good copy for some
`n`-element defining subset `X : Finset ι`. -/
theorem exists_isXGoodCopy_of_isPosetPatternSubposet {ι : Type*} [DecidableEq ι] {n : ℕ}
    {Q : Set (Finset ι)} (hQ : IsPosetPatternSubposet (Finset (Fin n)) Q) :
    ∃ X : Finset ι, X.card = n ∧ IsXGoodCopy X Q := by
  rw [isPosetPatternSubposet_iff] at hQ
  obtain ⟨e⟩ := hQ
  let ψ : Finset (Fin n) ↪o Finset ι :=
    ⟨⟨fun S ↦ (e.symm S : Finset ι), fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩,
      fun {_ _} ↦ e.symm.map_rel_iff⟩
  have hrange : Set.range ψ = Q := by
    ext A
    exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ (e.symm S).property,
      fun hAQ ↦ ⟨e ⟨A, hAQ⟩, congrArg Subtype.val (e.symm_apply_apply ⟨A, hAQ⟩)⟩⟩
  obtain ⟨X, ψ', hcard, hgood, hrange'⟩ := exists_isXGoodEmbedding_of_orderEmbedding ψ
  exact ⟨X, hcard, ψ', hgood, hrange'.trans hrange⟩

/-- Ambient-contained variant of `Order.exists_isXGoodCopy_of_isPosetPatternSubposet`: if
`Q ⊆ Z.powerset` is order-isomorphic to `Finset (Fin n)`, then `Q` is `X`-good for some
`X ⊆ Z` of cardinality `n`. -/
theorem exists_isXGoodCopy_subset_of_isPosetPatternSubposet {ι : Type*} [DecidableEq ι] {n : ℕ}
    {Z : Finset ι} {Q : Set (Finset ι)} (hQZ : ∀ A ∈ Q, A ⊆ Z)
    (hQ : IsPosetPatternSubposet (Finset (Fin n)) Q) :
    ∃ X : Finset ι, X ⊆ Z ∧ X.card = n ∧ IsXGoodCopy X Q := by
  rw [isPosetPatternSubposet_iff] at hQ
  obtain ⟨e⟩ := hQ
  let ψ : Finset (Fin n) ↪o Finset ι :=
    ⟨⟨fun S ↦ (e.symm S : Finset ι), fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩,
      fun {_ _} ↦ e.symm.map_rel_iff⟩
  have hrange : Set.range ψ = Q := by
    ext A
    exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ (e.symm S).property,
      fun hAQ ↦ ⟨e ⟨A, hAQ⟩, congrArg Subtype.val (e.symm_apply_apply ⟨A, hAQ⟩)⟩⟩
  obtain ⟨X, ψ', hXZ, hcard, hgood, hrange'⟩ :=
    exists_isXGoodEmbedding_subset_of_orderEmbedding ψ fun S ↦ hQZ _ (e.symm S).property
  exact ⟨X, hXZ, hcard, ψ', hgood, hrange'.trans hrange⟩

end AxenovichWalzer

end Order

/-! ### 3. Central Binomial Upper Bound -/

section CentralBinomialBound

namespace Nat

private lemma choose_two_mul_sq_mul_le (k : ℕ) :
    ((2 * k).choose k) ^ 2 * (2 * k + 1) ≤ (4 ^ k) ^ 2 := by
  induction k with
  | zero => simp
  | @succ k ih =>
    have hrec : (2 * k + 2).choose (k + 1) * (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      have h := Nat.succ_mul_centralBinom_succ k
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
      rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h
      linarith
    have hmul : (k + 1) ^ 2 * (((2 * (k + 1)).choose (k + 1)) ^ 2 * (2 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
      calc (k + 1) ^ 2 * (((2 * (k + 1)).choose (k + 1)) ^ 2 * (2 * (k + 1) + 1))
          = ((2 * k + 2).choose (k + 1) * (k + 1)) ^ 2 * (2 * k + 3) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring]; ring
        _ = 4 * (2 * k + 1) * (2 * k + 3) * (((2 * k).choose k) ^ 2 * (2 * k + 1)) := by
            rw [hrec]; ring
        _ ≤ 4 * (2 * k + 1) * (2 * k + 3) * (4 ^ k) ^ 2 := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (k + 1) ^ 2 * (4 ^ k) ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
        _ = (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
            rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Sharper central binomial square bound: for every `n : ℕ`,
`(n.choose (n / 2)) ^ 2 * (n + 1) ≤ (2 ^ n) ^ 2`. -/
theorem choose_half_sq_mul_succ_le (n : ℕ) :
    (n.choose (n / 2)) ^ 2 * (n + 1) ≤ (2 ^ n) ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Nat.mul_div_right k (by decide)]
    have h4 : (4 ^ k) ^ 2 = (2 ^ (2 * k)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_mul]
      ring
    exact (choose_two_mul_sq_mul_le k).trans_eq h4
  · rw [show (2 * k + 1) / 2 = k by omega]
    have hrec : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
      have h := Nat.add_one_mul_choose_eq (2 * k) k
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [show k + 1 = (2 * k + 1) - k by omega, Nat.choose_symm (by omega)]
      rw [hsymm] at h
      linarith
    have hmul : (k + 1) ^ 2 * (((2 * k + 1).choose k) ^ 2 * (2 * k + 1 + 1)) ≤
        (k + 1) ^ 2 * (2 ^ (2 * k + 1)) ^ 2 := by
      calc (k + 1) ^ 2 * (((2 * k + 1).choose k) ^ 2 * (2 * k + 1 + 1))
          = ((2 * k + 1).choose k * (k + 1)) ^ 2 * (2 * k + 2) := by ring
        _ = (2 * k + 1) * (2 * k + 2) * (((2 * k).choose k) ^ 2 * (2 * k + 1)) := by
            rw [hrec]; ring
        _ ≤ (2 * k + 1) * (2 * k + 2) * (4 ^ k) ^ 2 :=
            Nat.mul_le_mul_left _ (choose_two_mul_sq_mul_le k)
        _ ≤ 4 * (k + 1) ^ 2 * (4 ^ k) ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
        _ = (k + 1) ^ 2 * (2 ^ (2 * k + 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, pow_succ]
            ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Central binomial upper bound in `ℕ`: `(n.choose (n / 2)) ^ 2 * n ≤ (2 ^ n) ^ 2`. -/
theorem choose_half_sq_mul_le (n : ℕ) :
    (n.choose (n / 2)) ^ 2 * n ≤ (2 ^ n) ^ 2 :=
  (Nat.mul_le_mul_left _ (Nat.le_succ n)).trans (choose_half_sq_mul_succ_le n)

end Nat

namespace Real

/-- Central binomial square-root upper bound: for `1 ≤ n`,
`(n.choose (n / 2) : ℝ) ≤ 2 ^ n / Real.sqrt n`. -/
theorem choose_half_le_two_pow_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
    exact_mod_cast Nat.choose_half_sq_mul_le n
  exact le_of_sq_le_sq hsq (by positivity)

/-- Unconditional central binomial square-root upper bound with `Real.sqrt (n + 1)`:
`(n.choose (n / 2) : ℝ) ≤ 2 ^ n / Real.sqrt (n + 1)`. -/
theorem choose_half_le_two_pow_div_sqrt_add_one (n : ℕ) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt (n + 1)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
    exact_mod_cast Nat.choose_half_sq_mul_succ_le n
  exact le_of_sq_le_sq hsq (by positivity)

/-- Sharpness witness for `Real.choose_half_le_two_pow_div_sqrt`: the `1 ≤ n` hypothesis is
necessary because at `n = 0`, `Real.sqrt 0 = 0` and `(2 : ℝ) ^ 0 / 0 = 0 < 1 = 0.choose 0`. -/
theorem not_choose_half_le_two_pow_div_sqrt_zero :
    ¬ ((Nat.choose 0 (0 / 2) : ℝ) ≤ (2 : ℝ) ^ 0 / Real.sqrt (0 : ℕ)) := by
  norm_num

end Real

end CentralBinomialBound

/-! ### 4. Induced $Q_m$-Free Subcube Density Bound -/

namespace Finset

section SubcubeDensityBound

/-- Order embedding `Finset (Fin m) ↪o (Fin m → Fin t)` sending `S` to the grid point whose
`i`-th coordinate is `b i` if `i ∈ S` and `a i` otherwise, whenever `∀ i, a i < b i`. -/
def subcubeGridEmbedding {m t : ℕ} (a b : Fin m → Fin t) (hab : ∀ i, a i < b i) :
    Finset (Fin m) ↪o (Fin m → Fin t) :=
  OrderEmbedding.ofMapLEIff (fun S i ↦ if i ∈ S then b i else a i) fun S₁ S₂ ↦ by
    constructor
    · intro h i hi₁
      have hi := h i
      by_contra hi₂
      simp only [hi₁, hi₂, ↓reduceIte] at hi
      exact (hab i).not_ge hi
    · intro h i
      by_cases hi₁ : i ∈ S₁ <;> by_cases hi₂ : i ∈ S₂
      · simp [hi₁, hi₂]
      · exact absurd (h hi₁) hi₂
      · simp [hi₁, hi₂, (hab i).le]
      · simp [hi₁, hi₂]

@[simp, grind =]
theorem subcubeGridEmbedding_apply {m t : ℕ} (a b : Fin m → Fin t) (hab : ∀ i, a i < b i)
    (S : Finset (Fin m)) (i : Fin m) :
    subcubeGridEmbedding a b hab S i = if i ∈ S then b i else a i := rfl

private lemma grid_block_pigeonhole {m q t₀ d' : ℕ} (hq : 1 ≤ q) (ht₀ : 1 ≤ t₀)
    {A : Finset (Fin m → Fin (q * t₀))} (hA : (q * t₀) ^ m ≤ d' * #A) :
    ∃ (g : Fin m → Fin q) (B : Finset (Fin m → Fin t₀)),
      t₀ ^ m ≤ d' * #B ∧
        ∀ x ∈ B, (fun i ↦ (⟨(g i).val * t₀ + (x i).val, by
          have hg : (g i).val + 1 ≤ q := (g i).isLt
          have hx : (x i).val < t₀ := (x i).isLt
          nlinarith⟩ : Fin (q * t₀))) ∈ A := by
  let block : (Fin m → Fin q) → (Fin m → Fin t₀) → (Fin m → Fin (q * t₀)) := fun g x i ↦
    ⟨(g i).val * t₀ + (x i).val, by
      have hg : (g i).val + 1 ≤ q := (g i).isLt
      have hx : (x i).val < t₀ := (x i).isLt
      nlinarith⟩
  let B : (Fin m → Fin q) → Finset (Fin m → Fin t₀) :=
    fun g ↦ Finset.univ.filter fun x ↦ block g x ∈ A
  have hcardA : #A = ∑ g : Fin m → Fin q, #(B g) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun z _ ↦ ⟨fun i ↦ ⟨(z i).val / t₀,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (z i).isLt (mul_comm q t₀))⟩,
        fun i ↦ ⟨(z i).val % t₀, Nat.mod_lt _ ht₀⟩⟩)
      ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      convert hz using 1
      funext i
      exact Fin.ext (Nat.div_add_mod' (z i).val t₀)
    · intro z₁ _ z₂ _ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      funext i
      have hdiv : (z₁ i).val / t₀ = (z₂ i).val / t₀ := congrArg Fin.val (congrFun h1 i)
      have hmod : (z₁ i).val % t₀ = (z₂ i).val % t₀ := congrArg Fin.val (congrFun h2 i)
      exact Fin.ext (by
        rw [← Nat.div_add_mod' (z₁ i).val t₀, ← Nat.div_add_mod' (z₂ i).val t₀, hdiv, hmod])
    · rintro ⟨g, x⟩ hgx
      rw [Finset.mem_sigma] at hgx
      refine ⟨block g x, (Finset.mem_filter.mp hgx.2).2, ?_⟩
      refine Sigma.ext (funext fun i ↦ Fin.ext ?_) (heq_of_eq (funext fun i ↦ Fin.ext ?_))
      · dsimp [block]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht₀, Nat.div_eq_of_lt (x i).isLt,
          Nat.zero_add]
      · dsimp [block]
        rw [Nat.mul_add_mod_of_lt (x i).isLt]
  have hsum : ∑ _g : Fin m → Fin q, t₀ ^ m ≤ ∑ g : Fin m → Fin q, d' * #(B g) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul, ← mul_pow, ← Finset.mul_sum, ← hcardA]
    exact hA
  have hex : ∃ g : Fin m → Fin q, t₀ ^ m ≤ d' * #(B g) := by
    by_contra hnone
    push Not at hnone
    let g₀ : Fin m → Fin q := fun _ ↦ ⟨0, hq⟩
    have hlt := Finset.sum_lt_sum (fun g _ ↦ (hnone g).le)
      ⟨g₀, Finset.mem_univ g₀, hnone g₀⟩
    exact hlt.not_ge hsum
  obtain ⟨g, hg⟩ := hex
  exact ⟨g, B g, hg, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩

private lemma kst_pair_fiber_sum {m t : ℕ} (A : Finset (Fin (m + 1) → Fin t)) :
    let P : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let Apair : Fin t × Fin t → Finset (Fin m → Fin t) :=
      fun p ↦ Finset.univ.filter fun x ↦ Fin.snoc x p.1 ∈ A ∧ Fin.snoc x p.2 ∈ A
    let deg : (Fin m → Fin t) → ℕ :=
      fun x ↦ #(Finset.univ.filter fun y : Fin t ↦ Fin.snoc x y ∈ A)
    ∑ p ∈ P, #(Apair p) = ∑ x : Fin m → Fin t, deg x * (deg x - 1) := by
  intro P Apair deg
  calc ∑ p ∈ P, #(Apair p)
      = ∑ p ∈ P, ∑ x : Fin m → Fin t,
          if Fin.snoc x p.1 ∈ A ∧ Fin.snoc x p.2 ∈ A then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ x : Fin m → Fin t, ∑ p ∈ P,
          if Fin.snoc x p.1 ∈ A ∧ Fin.snoc x p.2 ∈ A then 1 else 0 := Finset.sum_comm
    _ = ∑ x : Fin m → Fin t, deg x * (deg x - 1) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          let Sx : Finset (Fin t) := Finset.univ.filter fun y : Fin t ↦ Fin.snoc x y ∈ A
          have hpair :
              (∑ p ∈ P, if Fin.snoc x p.1 ∈ A ∧ Fin.snoc x p.2 ∈ A then 1 else 0) =
                ∑ y₁ ∈ Sx, #(Sx.erase y₁) := by
            rw [← Finset.card_filter]
            have hbi : #(P.filter fun p ↦ Fin.snoc x p.1 ∈ A ∧ Fin.snoc x p.2 ∈ A) =
                #(Sx.sigma fun y₁ ↦ Sx.erase y₁) := by
              refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
              · rintro ⟨y₁, y₂⟩ hp
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
                  Finset.mem_erase.mpr
                    ⟨hp.1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩⟩
              · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
                exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
              · rintro ⟨y₁, y₂⟩ hy
                rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter] at hy
                refine ⟨(y₁, y₂), ?_, rfl⟩
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hy.2.1.symm, hy.1.2, hy.2.2.2⟩
            rw [hbi, Finset.card_sigma]
          rw [hpair]
          calc ∑ y₁ ∈ Sx, #(Sx.erase y₁)
              = ∑ _y₁ ∈ Sx, (#Sx - 1) :=
                  Finset.sum_congr rfl fun y₁ hy₁ ↦ Finset.card_erase_of_mem hy₁
            _ = #Sx * (#Sx - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma exists_pair_dense_fiber {m d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) (h2dt : 2 * d ≤ t)
    (A : Finset (Fin (m + 1) → Fin t)) (hA : t ^ (m + 1) ≤ d * #A) :
    ∃ y₀ y₁ : Fin t, y₀ < y₁ ∧
      t ^ m ≤ (2 * d ^ 2) *
        #(Finset.univ.filter fun x : Fin m → Fin t ↦ Fin.snoc x y₀ ∈ A ∧ Fin.snoc x y₁ ∈ A) := by
  let deg : (Fin m → Fin t) → ℕ :=
    fun x ↦ #(Finset.univ.filter fun y : Fin t ↦ Fin.snoc x y ∈ A)
  have hsum_deg : #A = ∑ x : Fin m → Fin t, deg x := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun z _ ↦ ⟨Fin.init z, z (Fin.last m)⟩) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      convert hz using 1
      funext i
      exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
    · intro z₁ _ z₂ _ heq
      have hi : Fin.init z₁ = Fin.init z₂ := congrArg Sigma.fst heq
      have hl : z₁ (Fin.last m) = z₂ (Fin.last m) := congrArg Sigma.snd heq
      funext i
      refine Fin.lastCases hl (fun j ↦ congrFun hi j) i
    · rintro ⟨x, y⟩ hxy
      rw [Finset.mem_sigma, Finset.mem_filter] at hxy
      refine ⟨Fin.snoc x y, hxy.2.2,
        Sigma.ext (funext fun j ↦ by simp [Fin.init]) (heq_of_eq (by simp))⟩
  have hcs : (#A) ^ 2 ≤ t ^ m * ∑ x : Fin m → Fin t, (deg x) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → Fin t))) (f := deg)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsq
    rwa [hsum_deg]
  have hsum_sq : (∑ x : Fin m → Fin t, (deg x) ^ 2) =
      (∑ x : Fin m → Fin t, deg x * (deg x - 1)) + #A := by
    rw [hsum_deg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases deg x with
    | zero => simp
    | succ k => simp; ring
  have h2tm : 2 * t ^ m ≤ #A := by
    have hle : d * (2 * t ^ m) ≤ d * #A := calc
      d * (2 * t ^ m) = (2 * d) * t ^ m := by ring
      _ ≤ t * t ^ m := Nat.mul_le_mul_right _ h2dt
      _ = t ^ (m + 1) := by rw [pow_succ']
      _ ≤ d * #A := hA
    exact Nat.le_of_mul_le_mul_left hle hd
  have hsq_le : (#A) ^ 2 ≤ 2 * t ^ m * ∑ x : Fin m → Fin t, deg x * (deg x - 1) := by
    have hmul2 : 2 * (#A) ^ 2 ≤
        2 * t ^ m * ∑ x : Fin m → Fin t, deg x * (deg x - 1) + 2 * t ^ m * #A := calc
      2 * (#A) ^ 2 ≤ 2 * (t ^ m * ∑ x : Fin m → Fin t, (deg x) ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = 2 * t ^ m * ∑ x : Fin m → Fin t, deg x * (deg x - 1) + 2 * t ^ m * #A := by
          rw [hsum_sq]; ring
    have h2tmA : 2 * t ^ m * #A ≤ (#A) ^ 2 :=
      (Nat.mul_le_mul_right _ h2tm).trans_eq (by ring)
    omega
  have hpair_bound : t ^ (m + 2) ≤ (2 * d ^ 2) * ∑ x : Fin m → Fin t, deg x * (deg x - 1) := by
    have htm_pos : 0 < t ^ m := pow_pos (by omega) m
    have hmul_tm : t ^ m * t ^ (m + 2) ≤
        t ^ m * ((2 * d ^ 2) * ∑ x : Fin m → Fin t, deg x * (deg x - 1)) := calc
      t ^ m * t ^ (m + 2) = (t ^ (m + 1)) ^ 2 := by ring
      _ ≤ (d * #A) ^ 2 := Nat.pow_le_pow_left hA 2
      _ = d ^ 2 * (#A) ^ 2 := by ring
      _ ≤ d ^ 2 * (2 * t ^ m * ∑ x : Fin m → Fin t, deg x * (deg x - 1)) :=
          Nat.mul_le_mul_left _ hsq_le
      _ = t ^ m * ((2 * d ^ 2) * ∑ x : Fin m → Fin t, deg x * (deg x - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_tm htm_pos
  let P : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let Apair : Fin t × Fin t → Finset (Fin m → Fin t) :=
    fun p ↦ Finset.univ.filter fun x ↦ Fin.snoc x p.1 ∈ A ∧ Fin.snoc x p.2 ∈ A
  have hpair_sum : ∑ p ∈ P, #(Apair p) = ∑ x : Fin m → Fin t, deg x * (deg x - 1) :=
    kst_pair_fiber_sum A
  have hP_le : #P ≤ t ^ 2 := calc
    #P ≤ #(Finset.univ : Finset (Fin t × Fin t)) := Finset.card_filter_le _ _
    _ = t ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have hsumP : ∑ _p ∈ P, t ^ m ≤ ∑ p ∈ P, (2 * d ^ 2) * #(Apair p) := calc
    ∑ _p ∈ P, t ^ m = #P * t ^ m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ t ^ 2 * t ^ m := Nat.mul_le_mul_right _ hP_le
    _ = t ^ (m + 2) := by ring
    _ ≤ (2 * d ^ 2) * ∑ x : Fin m → Fin t, deg x * (deg x - 1) := hpair_bound
    _ = ∑ p ∈ P, (2 * d ^ 2) * #(Apair p) := by rw [← hpair_sum, Finset.mul_sum]
  have hP_ne : P.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hex_pair : ∃ p ∈ P, t ^ m ≤ (2 * d ^ 2) * #(Apair p) := by
    by_contra hnone; push Not at hnone
    obtain ⟨p₀, hp₀⟩ := hP_ne
    exact (Finset.sum_lt_sum (fun p hp ↦ (hnone p hp).le) ⟨p₀, hp₀, hnone p₀ hp₀⟩).not_ge hsumP
  obtain ⟨⟨z₀, z₁⟩, hz_mem, hz_dense⟩ := hex_pair
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hz_mem).2 with hlt | hgt
  · exact ⟨z₀, z₁, hlt, hz_dense⟩
  · refine ⟨z₁, z₀, hgt, ?_⟩
    have heqA : Apair (z₁, z₀) = Apair (z₀, z₁) := by
      ext x; simp only [Apair, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    change t ^ m ≤ (2 * d ^ 2) * #(Apair (z₁, z₀))
    rwa [heqA]

/-- Multidimensional Kővári–Sós–Turán subcube grid lemma: for every `m` and `d ≥ 1`, there exists
`t ≥ 2` such that every subset `A ⊆ (Fin m → Fin t)` with `t ^ m ≤ d * #A` contains a full
combinatorial subcube `fun i ↦ if i ∈ S then b i else a i` for some `a, b : Fin m → Fin t` with
`∀ i, a i < b i`. -/
theorem exists_subcube_grid_of_le_mul_card (m d : ℕ) (hd : 1 ≤ d) :
    ∃ t ≥ 2, ∀ (A : Finset (Fin m → Fin t)),
      t ^ m ≤ d * #A →
        ∃ a b : Fin m → Fin t,
          (∀ i, a i < b i) ∧ ∀ S : Finset (Fin m), (fun i ↦ if i ∈ S then b i else a i) ∈ A := by
  induction m generalizing d with
  | zero =>
    refine ⟨2, le_rfl, fun A hA ↦ ?_⟩
    simp only [pow_zero] at hA
    obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (Nat.pos_of_mul_pos_left (lt_of_lt_of_le Nat.zero_lt_one hA))
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
    convert hz
  | @succ m ih =>
    obtain ⟨t₀, ht₀, hIH⟩ := ih (2 * d ^ 2) (by nlinarith)
    let q : ℕ := d
    let t : ℕ := q * t₀
    have ht : 2 ≤ t := by change 2 ≤ d * t₀; nlinarith
    have h2dt : 2 * d ≤ t := by change 2 * d ≤ d * t₀; nlinarith
    refine ⟨t, ht, fun A hA ↦ ?_⟩
    obtain ⟨y₀, y₁, hy_lt, hy_dense⟩ := exists_pair_dense_fiber hd ht h2dt A hA
    obtain ⟨g, B, hB_dense, hB_sub⟩ :=
      grid_block_pigeonhole (q := q) (t₀ := t₀) hd (by omega) hy_dense
    obtain ⟨a₀, b₀, hab₀, hS₀⟩ := hIH B hB_dense
    let lift : (Fin m → Fin t₀) → (Fin m → Fin t) := fun x i ↦
      ⟨(g i).val * t₀ + (x i).val, by
        have hg : (g i).val + 1 ≤ q := (g i).isLt
        have hx : (x i).val < t₀ := (x i).isLt
        dsimp only [t]
        nlinarith⟩
    let a : Fin (m + 1) → Fin t := Fin.snoc (lift a₀) y₀
    let b : Fin (m + 1) → Fin t := Fin.snoc (lift b₀) y₁
    refine ⟨a, b, ?_, fun S ↦ ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [a, b, Fin.snoc_last] using hy_lt
      · simpa only [a, b, Fin.snoc_castSucc, Fin.lt_def, lift] using
          Nat.add_lt_add_left (hab₀ j) ((g j).val * t₀)
    · let S' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.castSucc ∈ S
      let v : Fin m → Fin t₀ := fun j ↦ if j ∈ S' then b₀ j else a₀ j
      have hvB : v ∈ B := hS₀ S'
      have hvlift := hB_sub v hvB
      have hv_mem := (Finset.mem_filter.mp hvlift).2
      let w : Fin (m + 1) → Fin t := Fin.snoc (lift v) (if Fin.last m ∈ S then y₁ else y₀)
      have hcoord : (fun i : Fin (m + 1) ↦ if i ∈ S then b i else a i) = w := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · by_cases hmS : Fin.last m ∈ S <;> simp [a, b, w, hmS]
        · by_cases hjS : j.castSucc ∈ S
          · have hjS' : j ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩
            simp [a, b, w, hjS, hjS', v, lift]
          · have hjS' : j ∉ S' := fun h ↦ hjS (Finset.mem_filter.mp h).2
            simp [a, b, w, hjS, hjS', v, lift]
      rw [hcoord]
      dsimp only [w]
      by_cases hmS : Fin.last m ∈ S
      · simp only [hmS, ↓reduceIte]; exact hv_mem.2
      · simp only [hmS, ↓reduceIte]; exact hv_mem.1

private lemma card_rankLayer_chainProd_const_one (L : ℕ) :
    #(Order.rankLayer (Order.chainProdRank (fun _ : Fin L ↦ 1)) (L / 2)) = L.choose (L / 2) := by
  rw [Order.card_rankLayer_chainProdRank_eq_card_boundedWeakCompositions,
    Combinatorics.card_boundedWeakCompositions_const_one, Fintype.card_fin]

private def boolFunOrderIsoFinset (α : Type*) [Fintype α] [DecidableEq α] :
    (α → Fin 2) ≃o Finset α where
  toFun z := Finset.univ.filter fun a ↦ z a = 1
  invFun S a := if a ∈ S then 1 else 0
  left_inv z := funext fun a ↦ by
    dsimp only
    match h : z a with
    | ⟨0, _⟩ => simp [h]
    | ⟨1, _⟩ => simp [h]
  right_inv S := Finset.ext fun a ↦ by simp
  map_rel_iff' {z₁ z₂} := by
    change (Finset.univ.filter fun a ↦ z₁ a = 1) ⊆ (Finset.univ.filter fun a ↦ z₂ a = 1) ↔
      ∀ a, z₁ a ≤ z₂ a
    refine ⟨fun h a ↦ ?_, fun h a ha ↦ ?_⟩
    · match h1 : z₁ a, h2 : z₂ a with
      | ⟨0, _⟩, ⟨0, _⟩ => exact le_rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact Fin.zero_le _
      | ⟨1, _⟩, ⟨0, _⟩ =>
        have hmem := Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        have hval := congrArg Fin.val hmem.2
        rw [h2, Fin.val_mk] at hval
        exact absurd hval (by decide)
      | ⟨1, _⟩, ⟨1, _⟩ => exact le_rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have hle : (z₁ a : ℕ) ≤ (z₂ a : ℕ) := Fin.val_le_of_le (h a)
      have hlt : (z₂ a : ℕ) < 2 := (z₂ a).isLt
      have hv1 : (z₁ a : ℕ) = 1 := congrArg Fin.val ha
      exact Fin.ext (by omega)

private def finsetProdOrderIsoSum (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    (Finset α × Finset β) ≃o Finset (α ⊕ β) where
  toFun p := p.1.map Function.Embedding.inl ∪ p.2.map Function.Embedding.inr
  invFun S :=
    (Finset.univ.filter fun a ↦ Sum.inl a ∈ S, Finset.univ.filter fun b ↦ Sum.inr b ∈ S)
  left_inv p := Prod.ext (Finset.ext fun a ↦ by simp) (Finset.ext fun b ↦ by simp)
  right_inv S := Finset.ext fun u ↦ by rcases u with a | b <;> simp
  map_rel_iff' {p q} := by
    change (p.1.map Function.Embedding.inl ∪ p.2.map Function.Embedding.inr) ⊆
        (q.1.map Function.Embedding.inl ∪ q.2.map Function.Embedding.inr) ↔
      p.1 ⊆ q.1 ∧ p.2 ⊆ q.2
    refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun h u hu ↦ ?_⟩
    · have hmem := h (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      simpa using hmem
    · have hmem := h (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
      simpa using hmem
    · rcases u with a | b
      · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
          Sum.inl.injEq, Function.Embedding.inr_apply, reduceCtorEq, and_false,
          exists_false, or_false] at hu ⊢
        obtain ⟨a', ha', rfl⟩ := hu
        exact ⟨a', h.1 ha', rfl⟩
      · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
          reduceCtorEq, and_false, exists_false, Function.Embedding.inr_apply,
          Sum.inr.injEq, false_or] at hu ⊢
        obtain ⟨b', hb', rfl⟩ := hu
        exact ⟨b', h.2 hb', rfl⟩

private def boolMatrixProdOrderIso {m L r N : ℕ} (hN : m * L + r = N) :
    ((Fin m → Fin L → Fin 2) × Finset (Fin r)) ≃o Finset (Fin N) :=
  let eCurry : (Fin m → Fin L → Fin 2) ≃o (Fin m × Fin L → Fin 2) :=
    { toFun := Function.uncurry
      invFun := Function.curry
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := ⟨fun h i j ↦ h (i, j), fun h ⟨i, j⟩ ↦ h i j⟩ }
  let eProd : (Fin m → Fin L → Fin 2) ≃o Finset (Fin m × Fin L) :=
    eCurry.trans (boolFunOrderIsoFinset (Fin m × Fin L))
  let eProdPair :
      ((Fin m → Fin L → Fin 2) × Finset (Fin r)) ≃o (Finset (Fin m × Fin L) × Finset (Fin r)) :=
    { toFun := fun p ↦ (eProd p.1, p.2)
      invFun := fun q ↦ (eProd.symm q.1, q.2)
      left_inv := fun p ↦ Prod.ext (eProd.symm_apply_apply p.1) rfl
      right_inv := fun q ↦ Prod.ext (eProd.apply_symm_apply q.1) rfl
      map_rel_iff' := and_congr_left' eProd.le_iff_le }
  let eCoord : (Fin m × Fin L) ⊕ Fin r ≃ Fin N :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hN))
  (eProdPair.trans (finsetProdOrderIsoSum _ _)).trans (Order.finsetOrderIsoOfEquiv eCoord)

private lemma exists_disjoint_chain_chunks (L t : ℕ) (ht : 1 ≤ t) :
    ∃ (I : Type) (_ : Fintype I) (emb : I → Fin t ↪o (Fin L → Fin 2)),
      Function.Injective (fun p : I × Fin t ↦ emb p.1 p.2) ∧
        Fintype.card I * t ≤ 2 ^ L ∧
        #(Finset.univ \ Finset.univ.image (fun p : I × Fin t ↦ emb p.1 p.2)) ≤
          L.choose (L / 2) * t := by
  classical
  obtain ⟨𝒞, h𝒞⟩ := Order.exists_isSymmetricChainDecomp_chainProd (fun _ : Fin L ↦ 1)
  have hsumL : (∑ _i : Fin L, (1 : ℕ)) = L := by simp
  rw [hsumL] at h𝒞
  have hcard𝒞 : #𝒞 = L.choose (L / 2) := by
    rw [h𝒞.card_eq_card_rankLayer_half, card_rankLayer_chainProd_const_one]
  let Chunks := Σ C : ↥𝒞, Fin (#C.val / t)
  let embChainSub : ∀ C : ↥𝒞, Fin #C.val ↪o ↥C.val := fun C ↦
    let hchain : IsChain (· ≤ ·) (C.val : Set (Fin L → Fin 2)) :=
      (h𝒞.isSymmetricChain C.property).isChain
    let instLin : LinearOrder ↥C.val :=
      { le := fun x y ↦ x.val ≤ y.val
        lt := fun x y ↦ x.val < y.val
        le_refl := fun _ ↦ le_rfl
        le_trans := fun _ _ _ ↦ le_trans
        le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₁ h₂)
        le_total := fun x y ↦ (eq_or_ne x.val y.val).elim (fun h ↦ Or.inl h.le)
            (hchain x.property y.property)
        lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
        toDecidableLE := fun _ _ ↦ Classical.propDecidable _
        toDecidableEq := fun _ _ ↦ Classical.propDecidable _
        toDecidableLT := fun _ _ ↦ Classical.propDecidable _ }
    let iso : Fin #C.val ≃o ↥(Finset.univ : Finset ↥C.val) :=
      @Finset.orderIsoOfFin ↥C.val instLin (Finset.univ : Finset ↥C.val) #C.val (by simp)
    OrderEmbedding.ofMapLEIff (fun k ↦ (iso k).val) fun k₁ k₂ ↦
      ⟨fun h ↦ iso.le_iff_le.mp h, fun h ↦ iso.monotone h⟩
  let embChain : ∀ C : ↥𝒞, Fin #C.val ↪o (Fin L → Fin 2) :=
    fun C ↦ (embChainSub C).trans (OrderEmbedding.subtype _)
  let embChunk : Chunks → Fin t ↪o (Fin L → Fin 2) := fun ⟨C, j⟩ ↦
    let subEmb : Fin t ↪o Fin #C.val :=
      OrderEmbedding.ofMapLEIff (fun k ↦ ⟨j.val * t + k.val, by
        have hj : j.val + 1 ≤ #C.val / t := j.isLt
        have hk : k.val < t := k.isLt
        have hmul : (#C.val / t) * t ≤ #C.val := Nat.div_mul_le_self #C.val t
        nlinarith⟩) fun k₁ k₂ ↦ by
        simp only [Fin.le_def, Nat.add_le_add_iff_left]
    subEmb.trans (embChain C)
  have hemb_mem : ∀ (γ : Chunks) (k : Fin t), embChunk γ k ∈ γ.1.val := by
    rintro ⟨C, j⟩ k
    exact (embChainSub C ⟨j.val * t + k.val, _⟩).property
  have hemb_inj : Function.Injective (fun p : Chunks × Fin t ↦ embChunk p.1 p.2) := by
    rintro ⟨⟨⟨C₁, hC₁⟩, j₁⟩, k₁⟩ ⟨⟨⟨C₂, hC₂⟩, j₂⟩, k₂⟩ heq
    have hmem₁ : embChunk ⟨⟨C₁, hC₁⟩, j₁⟩ k₁ ∈ C₁ := hemb_mem ⟨⟨C₁, hC₁⟩, j₁⟩ k₁
    have hmem₂ : embChunk ⟨⟨C₂, hC₂⟩, j₂⟩ k₂ ∈ C₂ := hemb_mem ⟨⟨C₂, hC₂⟩, j₂⟩ k₂
    have hCeq : C₁ = C₂ := by
      by_contra hne
      have heq' : embChunk ⟨⟨C₁, hC₁⟩, j₁⟩ k₁ = embChunk ⟨⟨C₂, hC₂⟩, j₂⟩ k₂ := heq
      exact Finset.disjoint_left.mp (h𝒞.pairwiseDisjoint hC₁ hC₂ hne) hmem₁ (heq' ▸ hmem₂)
    subst hCeq
    have hidx := (embChain ⟨C₁, hC₁⟩).injective heq
    have hval : j₁.val * t + k₁.val = j₂.val * t + k₂.val := congrArg Fin.val hidx
    have hk₁ : k₁.val < t := k₁.isLt
    have hk₂ : k₂.val < t := k₂.isLt
    have hj_eq : j₁.val = j₂.val := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | he | hgt
      · have : j₁.val + 1 ≤ j₂.val := hlt; nlinarith
      · exact he
      · have : j₂.val + 1 ≤ j₁.val := hgt; nlinarith
    exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))) (Fin.ext (by nlinarith))
  let good₁ : Finset (Fin L → Fin 2) :=
    Finset.univ.image fun p : Chunks × Fin t ↦ embChunk p.1 p.2
  have hgood₁_card : #good₁ = Fintype.card Chunks * t := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hgood₁_le : Fintype.card Chunks * t ≤ 2 ^ L := by
    rw [← hgood₁_card]
    calc #good₁ ≤ #(Finset.univ : Finset (Fin L → Fin 2)) := Finset.card_le_univ _
      _ = 2 ^ L := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hchunks_sum : Fintype.card Chunks * t + ∑ C ∈ 𝒞, (#C % t) = 2 ^ L := by
    have hcard_chunks : Fintype.card Chunks = ∑ C ∈ 𝒞, (#C / t) := by
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort 𝒞 (fun C ↦ #C / t)]
      refine Finset.sum_congr rfl fun C _ ↦ Fintype.card_fin _
    have huniv_eq : (∑ C ∈ 𝒞, #C) = 2 ^ L := by
      have hbi : (Finset.univ : Finset (Fin L → Fin 2)) = 𝒞.biUnion id := h𝒞.biUnion_eq_univ.symm
      have hcard := congrArg Finset.card hbi
      rw [Finset.card_biUnion h𝒞.pairwiseDisjoint, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin] at hcard
      simpa using hcard.symm
    calc Fintype.card Chunks * t + ∑ C ∈ 𝒞, (#C % t)
        = (∑ C ∈ 𝒞, #C / t) * t + ∑ C ∈ 𝒞, (#C % t) := by rw [hcard_chunks]
      _ = ∑ C ∈ 𝒞, (#C / t * t + #C % t) := by rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      _ = ∑ C ∈ 𝒞, #C := Finset.sum_congr rfl fun C _ ↦ Nat.div_add_mod' #C t
      _ = 2 ^ L := huniv_eq
  have hbad₁_le : #(Finset.univ \ good₁) ≤ L.choose (L / 2) * t := by
    have hsdiff : #(Finset.univ \ good₁) = 2 ^ L - #good₁ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hmod_le : ∑ C ∈ 𝒞, (#C % t) ≤ #𝒞 * t := by
      calc ∑ C ∈ 𝒞, (#C % t) ≤ ∑ _C ∈ 𝒞, t :=
              Finset.sum_le_sum fun C _ ↦ (Nat.mod_lt #C ht).le
        _ = #𝒞 * t := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsdiff, hgood₁_card, ← hchunks_sum, Nat.add_sub_cancel_left]
    exact hmod_le.trans_eq (by rw [hcard𝒞])
  exact ⟨Chunks, inferInstance, embChunk, hemb_inj, hgood₁_le, hbad₁_le⟩

private lemma card_le_of_isPosetPatternFree_grid_slice {m L d t : ℕ}
    (ht : 2 ≤ t)
    (hKST : ∀ A : Finset (Fin m → Fin t), t ^ m ≤ d * #A →
      ∃ a b : Fin m → Fin t, (∀ i, a i < b i) ∧
        ∀ S : Finset (Fin m), (fun i ↦ if i ∈ S then b i else a i) ∈ A)
    {A₀ : Finset (Fin m → Fin L → Fin 2)}
    (hfree : IsPosetPatternFree (Finset (Fin m)) ↥A₀) :
    d * #A₀ ≤ 2 ^ (m * L) + d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L) := by
  classical
  obtain ⟨Chunks, instFin, embChunk, hemb_inj, hgood₁_le, hbad₁_le⟩ :=
    exists_disjoint_chain_chunks L t (by omega)
  let good₁ : Finset (Fin L → Fin 2) :=
    Finset.univ.image fun p : Chunks × Fin t ↦ embChunk p.1 p.2
  let good : Finset (Fin m → Fin L → Fin 2) := Finset.univ.filter fun z ↦ ∀ i, z i ∈ good₁
  let gridMap : (Fin m → Chunks) → (Fin m → Fin t) ↪o (Fin m → Fin L → Fin 2) := fun Γ ↦
    OrderEmbedding.ofMapLEIff (fun v i ↦ embChunk (Γ i) (v i)) fun u v ↦
      ⟨fun h i ↦ (embChunk (Γ i)).le_iff_le.mp (h i), fun h i ↦ (embChunk (Γ i)).monotone (h i)⟩
  let F : (Fin m → Chunks) → Finset (Fin m → Fin t) :=
    fun Γ ↦ Finset.univ.filter fun v ↦ gridMap Γ v ∈ A₀
  have hgood_part : #(A₀ ∩ good) = ∑ Γ : Fin m → Chunks, #(F Γ) := by
    rw [← Finset.card_sigma]
    have hex_pair : ∀ z ∈ A₀ ∩ good, ∀ i : Fin m, ∃ p : Chunks × Fin t, embChunk p.1 p.2 = z i :=
      fun z hz i ↦ by
        have hzi : z i ∈ good₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2 i
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hzi
        exact ⟨p, hp⟩
    refine Finset.card_bij
      (fun z hz ↦ ⟨fun i ↦ (hex_pair z hz i).choose.1, fun i ↦ (hex_pair z hz i).choose.2⟩)
      ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hzA := (Finset.mem_inter.mp hz).1
      convert hzA using 1
      funext i
      exact (hex_pair z hz i).choose_spec
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      funext i
      have hspec₁ := (hex_pair z₁ hz₁ i).choose_spec
      have hspec₂ := (hex_pair z₂ hz₂ i).choose_spec
      have hΓ : (hex_pair z₁ hz₁ i).choose.1 = (hex_pair z₂ hz₂ i).choose.1 := congrFun h1 i
      have hv : (hex_pair z₁ hz₁ i).choose.2 = (hex_pair z₂ hz₂ i).choose.2 := congrFun h2 i
      rw [← hspec₁, ← hspec₂, hΓ, hv]
    · rintro ⟨Γ, v⟩ hΓv
      rw [Finset.mem_sigma, Finset.mem_filter] at hΓv
      have hmem_inter : gridMap Γ v ∈ A₀ ∩ good := Finset.mem_inter.mpr ⟨hΓv.2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
          Finset.mem_image.mpr ⟨(Γ i, v i), Finset.mem_univ _, rfl⟩⟩⟩
      refine ⟨gridMap Γ v, hmem_inter, ?_⟩
      have hpair : ∀ i, (hex_pair (gridMap Γ v) hmem_inter i).choose = (Γ i, v i) := fun i ↦
        hemb_inj ((hex_pair (gridMap Γ v) hmem_inter i).choose_spec)
      refine Sigma.ext (funext fun i ↦ congrArg Prod.fst (hpair i))
        (heq_of_eq (funext fun i ↦ congrArg Prod.snd (hpair i)))
  have hF_lt : ∀ Γ : Fin m → Chunks, d * #(F Γ) ≤ t ^ m := fun Γ ↦ by
    by_contra hgt
    obtain ⟨a, b, hab, hS⟩ := hKST (F Γ) (Nat.lt_of_not_ge hgt).le
    let emb : Finset (Fin m) ↪o ↥A₀ :=
      { toFun := fun S ↦ ⟨gridMap Γ (subcubeGridEmbedding a b hab S),
          (Finset.mem_filter.mp (hS S)).2⟩
        inj' := fun S₁ S₂ heq ↦
          (subcubeGridEmbedding a b hab).injective
            ((gridMap Γ).injective (congrArg Subtype.val heq))
        map_rel_iff' := fun {S₁ S₂} ↦ by
          change gridMap Γ (subcubeGridEmbedding a b hab S₁) ≤
              gridMap Γ (subcubeGridEmbedding a b hab S₂) ↔ S₁ ≤ S₂
          rw [(gridMap Γ).le_iff_le, (subcubeGridEmbedding a b hab).le_iff_le] }
    exact hfree (hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨emb⟩)
  have hgood_bound : d * #(A₀ ∩ good) ≤ 2 ^ (m * L) := by
    calc d * #(A₀ ∩ good)
        = ∑ Γ : Fin m → Chunks, d * #(F Γ) := by rw [hgood_part, Finset.mul_sum]
      _ ≤ ∑ _Γ : Fin m → Chunks, t ^ m := Finset.sum_le_sum fun Γ _ ↦ hF_lt Γ
      _ = (Fintype.card Chunks) ^ m * t ^ m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      _ = (Fintype.card Chunks * t) ^ m := (mul_pow _ _ _).symm
      _ ≤ (2 ^ L) ^ m := Nat.pow_le_pow_left hgood₁_le m
      _ = 2 ^ (m * L) := by rw [← pow_mul, mul_comm]
  have hbad_coord : ∀ i : Fin m,
      #(Finset.univ.filter fun z : Fin m → Fin L → Fin 2 ↦ z i ∈ Finset.univ \ good₁) =
        #(Finset.univ \ good₁) * 2 ^ ((m - 1) * L) := fun i ↦ by
    have hbij :
        #(Finset.univ.filter fun z : Fin m → Fin L → Fin 2 ↦ z i ∈ Finset.univ \ good₁) =
          #((Finset.univ \ good₁) ×ˢ
            (Finset.univ : Finset ({j : Fin m // j ≠ i} → (Fin L → Fin 2)))) := by
      refine Finset.card_bij
        (fun z _ ↦ (z i, fun j ↦ z j.val)) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_product]
        exact ⟨(Finset.mem_filter.mp hz).2, Finset.mem_univ _⟩
      · intro z₁ _ z₂ _ heq
        funext k
        by_cases hk : k = i
        · subst hk; exact congrArg Prod.fst heq
        · exact congrFun (congrArg Prod.snd heq) ⟨k, hk⟩
      · rintro ⟨w, g⟩ hw
        rw [Finset.mem_product] at hw
        refine ⟨fun k ↦ if hk : k = i then w else g ⟨k, hk⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, ↓reduceDIte, true_and]
          exact hw.1
        · refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have hcard_ne : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
      rw [Fintype.card_subtype_compl]
      simp
    rw [hcard_ne, ← pow_mul, mul_comm L (m - 1)]
  have hbad_bound : #(Finset.univ \ good) ≤ m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L) := by
    have hsub : Finset.univ \ good ⊆ (Finset.univ : Finset (Fin m)).biUnion
        fun i ↦ Finset.univ.filter fun z : Fin m → Fin L → Fin 2 ↦ z i ∈ Finset.univ \ good₁ := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hnot : ¬ ∀ i, z i ∈ good₁ := fun h ↦ hz.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩
    calc #(Finset.univ \ good)
        ≤ #((Finset.univ : Finset (Fin m)).biUnion fun i ↦
            Finset.univ.filter fun z : Fin m → Fin L → Fin 2 ↦ z i ∈ Finset.univ \ good₁) :=
            Finset.card_le_card hsub
      _ ≤ ∑ i : Fin m, #(Finset.univ.filter fun z : Fin m → Fin L → Fin 2 ↦
            z i ∈ Finset.univ \ good₁) := Finset.card_biUnion_le
      _ = ∑ _i : Fin m, #(Finset.univ \ good₁) * 2 ^ ((m - 1) * L) :=
            Finset.sum_congr rfl fun i _ ↦ hbad_coord i
      _ = m * (#(Finset.univ \ good₁) * 2 ^ ((m - 1) * L)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ m * ((L.choose (L / 2) * t) * 2 ^ ((m - 1) * L)) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hbad₁_le)
      _ = m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L) := by ring
  have hsplit : #A₀ ≤ #(A₀ ∩ good) + #(Finset.univ \ good) := by
    have hsub : A₀ ⊆ (A₀ ∩ good) ∪ (Finset.univ \ good) := fun z hz ↦ by
      by_cases hzg : z ∈ good
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzg⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzg⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc d * #A₀ ≤ d * (#(A₀ ∩ good) + #(Finset.univ \ good)) := Nat.mul_le_mul_left d hsplit
    _ = d * #(A₀ ∩ good) + d * #(Finset.univ \ good) := Nat.mul_add _ _ _
    _ ≤ 2 ^ (m * L) + d * (m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L)) :=
          Nat.add_le_add hgood_bound (Nat.mul_le_mul_left d hbad_bound)
    _ = 2 ^ (m * L) + d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L) := by ring

/-- Induced $Q_m$-free Boolean subcube density bound: for every `m, n : ℕ`, there exists `N₀ : ℕ`
such that for all `N ≥ N₀`, every `Finset (Fin m)`-free family `ℱ : Finset (Finset (Fin N))`
satisfies `#ℱ < 2 ^ (N - n)`. -/
theorem exists_card_lt_two_pow_sub_of_isPosetPatternFree_finset (m n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ℱ : Finset (Finset (Fin N)),
      IsPosetPatternFree (Finset (Fin m)) ↥ℱ → #ℱ < 2 ^ (N - n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun N _ ℱ hfree ↦ ?_⟩
    have hempty : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      let emb : Finset (Fin 0) ↪o ↥ℱ :=
        ⟨⟨fun _ ↦ ⟨A, hA⟩, fun S T _ ↦ Subsingleton.elim S T⟩,
          fun {S T} ↦ by simp [Subsingleton.elim S T]⟩
      exact hfree (hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨emb⟩)
    rw [hempty, Finset.card_empty]
    exact Nat.pow_pos (by decide)
  · let d : ℕ := 2 ^ (n + 1)
    have hd : 1 ≤ d := Nat.one_le_pow _ _ (by decide)
    obtain ⟨t, ht, hKST⟩ := exists_subcube_grid_of_le_mul_card m d hd
    let L₀ : ℕ := (d * m * t) ^ 2 + 1
    refine ⟨max n (m * L₀), fun N hN ℱ hfree ↦ ?_⟩
    have hnN : n ≤ N := (le_max_left n (m * L₀)).trans hN
    have hmL₀ : m * L₀ ≤ N := (le_max_right n (m * L₀)).trans hN
    let L : ℕ := N / m
    let r : ℕ := N % m
    have hL₀ : L₀ ≤ L := (Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm])
    have hN_eq : m * L + r = N := Nat.div_add_mod N m
    have hLN : L ≤ N := by
      have hm1 : 1 * L ≤ m * L := Nat.mul_le_mul_right L hm
      omega
    let iso := boolMatrixProdOrderIso hN_eq
    let slice : Finset (Fin r) → Finset (Fin m → Fin L → Fin 2) :=
      fun R₀ ↦ Finset.univ.filter fun z ↦ iso (z, R₀) ∈ ℱ
    have hcardℱ : #ℱ = ∑ R₀ : Finset (Fin r), #(slice R₀) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun A _ ↦ ⟨(iso.symm A).2, (iso.symm A).1⟩) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hA
      · intro A₁ _ A₂ _ heq
        have h1 := congrArg Sigma.fst heq
        have h2 := congrArg Sigma.snd heq
        apply iso.symm.injective
        exact Prod.ext h2 h1
      · rintro ⟨R₀, z⟩ hRz
        rw [Finset.mem_sigma, Finset.mem_filter] at hRz
        refine ⟨iso (z, R₀), hRz.2.2, ?_⟩
        refine Sigma.ext (by simp) (heq_of_eq (by simp))
    have hslice_bound : ∀ R₀ : Finset (Fin r),
        d * #(slice R₀) ≤ 2 ^ (m * L) + d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L) := by
      intro R₀
      have hslice_free : IsPosetPatternFree (Finset (Fin m)) ↥(slice R₀) := by
        intro hpat
        rw [hasPosetPattern_iff_nonempty_orderEmbedding] at hpat
        obtain ⟨f⟩ := hpat
        let emb : Finset (Fin m) ↪o ↥ℱ :=
          ⟨⟨fun S ↦ ⟨iso ((f S).val, R₀), (Finset.mem_filter.mp (f S).property).2⟩,
            fun S₁ S₂ heq ↦ by
              have h1 := iso.injective (congrArg Subtype.val heq)
              exact f.injective (Subtype.ext (congrArg Prod.fst h1))⟩,
            fun {S₁ S₂} ↦ by
              change iso ((f S₁).val, R₀) ≤ iso ((f S₂).val, R₀) ↔ S₁ ≤ S₂
              rw [iso.le_iff_le]
              exact ⟨fun h ↦ f.le_iff_le.mp h.1, fun h ↦ ⟨f.monotone h, le_rfl⟩⟩⟩
        exact hfree (hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨emb⟩)
      exact card_le_of_isPosetPatternFree_grid_slice ht hKST hslice_free
    have hchoose_lt : d * m * t * L.choose (L / 2) < 2 ^ L := by
      have hc_pos : 0 < L.choose (L / 2) := Nat.choose_pos (Nat.div_le_self L 2)
      have hsq_lt : (d * m * t * L.choose (L / 2)) ^ 2 < (2 ^ L) ^ 2 := by
        calc (d * m * t * L.choose (L / 2)) ^ 2
            = (d * m * t) ^ 2 * (L.choose (L / 2)) ^ 2 := by ring
          _ < L * (L.choose (L / 2)) ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (by omega : (d * m * t) ^ 2 < L) (pow_pos hc_pos 2)
          _ = (L.choose (L / 2)) ^ 2 * L := by ring
          _ ≤ (2 ^ L) ^ 2 := Nat.choose_half_sq_mul_le L
      exact lt_of_pow_lt_pow_left 2 hsq_lt
    have hpow_r_mL : 2 ^ r * 2 ^ (m * L) = 2 ^ N := by
      rw [← pow_add, add_comm, hN_eq]
    have hpow_r_m1L : 2 ^ r * 2 ^ ((m - 1) * L) = 2 ^ (N - L) := by
      rw [← pow_add]
      congr 1
      have hsplit_m : m * L = L + (m - 1) * L := by
        rcases m with _ | m'
        · omega
        · simp only [Nat.succ_sub_one]; ring
      omega
    have herr_lt : 2 ^ r * (d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L)) < 2 ^ N := by
      calc 2 ^ r * (d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L))
          = (d * m * t * L.choose (L / 2)) * (2 ^ r * 2 ^ ((m - 1) * L)) := by ring
        _ = (d * m * t * L.choose (L / 2)) * 2 ^ (N - L) := by rw [hpow_r_m1L]
        _ < 2 ^ L * 2 ^ (N - L) :=
            Nat.mul_lt_mul_of_pos_right hchoose_lt (Nat.pow_pos (by decide))
        _ = 2 ^ N := by rw [← pow_add, Nat.add_sub_cancel' hLN]
    have hℱ_lt : d * #ℱ < 2 ^ N + 2 ^ N := by
      calc d * #ℱ = ∑ R₀ : Finset (Fin r), d * #(slice R₀) := by rw [hcardℱ, Finset.mul_sum]
        _ ≤ ∑ _R₀ : Finset (Fin r),
              (2 ^ (m * L) + d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L)) :=
              Finset.sum_le_sum fun R₀ _ ↦ hslice_bound R₀
        _ = 2 ^ r * (2 ^ (m * L) + d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                smul_eq_mul]
        _ = 2 ^ r * 2 ^ (m * L) + 2 ^ r * (d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L)) := by
              ring
        _ = 2 ^ N + 2 ^ r * (d * m * t * L.choose (L / 2) * 2 ^ ((m - 1) * L)) := by
              rw [hpow_r_mL]
        _ < 2 ^ N + 2 ^ N := Nat.add_lt_add_left herr_lt (2 ^ N)
    have hrhs : 2 ^ N + 2 ^ N = d * 2 ^ (N - n) := by
      calc 2 ^ N + 2 ^ N = 2 ^ (N + 1) := by rw [pow_succ]; ring
        _ = 2 ^ ((n + 1) + (N - n)) := by congr 1; omega
        _ = d * 2 ^ (N - n) := by rw [pow_add]
    rw [hrhs] at hℱ_lt
    exact Nat.lt_of_mul_lt_mul_left hℱ_lt

/-- Induced $P$-free Boolean subcube density bound ($La^*(N, P) = o(2^N)$): for every finite
partial order `P` and every `n : ℕ`, there exists `N₀ : ℕ` such that for all `N ≥ N₀`, every
induced `P`-free family `ℱ : Finset (Finset (Fin N))` satisfies `#ℱ < 2 ^ (N - n)`. -/
theorem exists_card_lt_two_pow_sub_of_isPosetPatternFree
    (P : Type*) [PartialOrder P] [Finite P] (n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ℱ : Finset (Finset (Fin N)),
      IsPosetPatternFree P ↥ℱ → #ℱ < 2 ^ (N - n) := by
  classical
  let _ := Fintype.ofFinite P
  obtain ⟨N₀, hN₀⟩ := exists_card_lt_two_pow_sub_of_isPosetPatternFree_finset (Fintype.card P) n
  refine ⟨N₀, fun N hN ℱ hfree ↦ hN₀ N hN ℱ fun hpat ↦ ?_⟩
  rw [hasPosetPattern_iff_nonempty_orderEmbedding] at hpat
  obtain ⟨f⟩ := hpat
  let embP : P ↪o Finset (Fin (Fintype.card P)) :=
    (Order.principalIdealEmbedding P).trans
      (Order.finsetOrderIsoOfEquiv (Fintype.equivFin P)).toOrderEmbedding
  exact hfree (hasPosetPattern_iff_nonempty_orderEmbedding.mpr ⟨embP.trans f⟩)

end SubcubeDensityBound

end Finset

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

namespace Order

section Witnesses

private def witnessSwap01 : ↥(({0, 1} : Finset (Fin 4)).powerset) ↪o Finset (Fin 4) :=
  OrderEmbedding.ofMapLEIff
    (fun S ↦ S.val.map (Equiv.swap (0 : Fin 4) 1).toEmbedding)
    fun S₁ S₂ ↦ by
      change S₁.val.map (Equiv.swap (0 : Fin 4) 1).toEmbedding ⊆
          S₂.val.map (Equiv.swap (0 : Fin 4) 1).toEmbedding ↔ S₁.val ⊆ S₂.val
      exact Finset.map_subset_map

/-- Nontrivial positive and negative witnesses for `Order.IsXGoodEmbedding` on `{0, 1} : Finset
(Fin 4)`: the `{2}`-shift embedding is `{0, 1}`-good, whereas the coordinate-swap embedding `0 ↔ 1`
fails to be `{0, 1}`-good even though its range equals `({0, 1} : Finset (Fin 4)).powerset`. -/
theorem exists_isXGoodEmbedding_and_not :
    (∃ ψ : ↥(({0, 1} : Finset (Fin 4)).powerset) ↪o Finset (Fin 4),
        IsXGoodEmbedding {0, 1} ψ) ∧
      ∃ ψ' : ↥(({0, 1} : Finset (Fin 4)).powerset) ↪o Finset (Fin 4),
        Set.range ψ' = (({0, 1} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) ∧
          ¬ IsXGoodEmbedding {0, 1} ψ' := by
  refine ⟨⟨xGoodShiftEmbedding {0, 1} {2} (by decide),
      isXGoodEmbedding_xGoodShiftEmbedding {0, 1} {2} (by decide)⟩,
    ⟨witnessSwap01, ?_, ?_⟩⟩
  · ext A
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_powerset]
    constructor
    · rintro ⟨S, rfl⟩ x hx
      change x ∈ S.val.map (Equiv.swap (0 : Fin 4) 1).toEmbedding at hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hy01 : y ∈ ({0, 1} : Finset (Fin 4)) := Finset.mem_powerset.mp S.property hy
      fin_cases y <;> simp_all
    · intro hA
      refine ⟨⟨A.map (Equiv.swap (0 : Fin 4) 1).toEmbedding,
          Finset.mem_powerset.mpr fun x hx ↦ ?_⟩, ?_⟩
      · rw [Finset.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hy01 := hA hy
        fin_cases y <;> simp_all
      · ext x
        simp [witnessSwap01]
  · intro hgood
    have h0 := hgood ⟨{0}, by decide⟩
    have h0' : witnessSwap01 ⟨{0}, by decide⟩ ∩ {0, 1} = {1} := by decide
    rw [h0'] at h0
    exact absurd h0 (by decide)

/-- Nontrivial positive and negative witnesses for `Order.IsXGoodCopy`: the 2-cube
`Q₀ = ({1, 2} : Finset (Fin 4)).powerset` is an induced `Finset (Fin 2)`-subposet of
`Finset (Fin 4)` that is `{1, 2}`-good, yet fails to be `{0, 1}`-good. -/
theorem exists_isXGoodCopy_and_not :
    IsPosetPatternSubposet (Finset (Fin 2))
        (({1, 2} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) ∧
      IsXGoodCopy ({1, 2} : Finset (Fin 4))
        (({1, 2} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) ∧
      ¬ IsXGoodCopy ({0, 1} : Finset (Fin 4))
        (({1, 2} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) := by
  have hrange : Set.range (xGoodShiftEmbedding ({1, 2} : Finset (Fin 4)) ∅
      (Finset.disjoint_empty_right _)) =
      (({1, 2} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) := by
    ext A
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_powerset]
    constructor
    · rintro ⟨S, rfl⟩
      simp [Finset.mem_powerset.mp S.property]
    · intro hA
      exact ⟨⟨A, Finset.mem_powerset.mpr hA⟩, by simp⟩
  have hgood12 : IsXGoodCopy ({1, 2} : Finset (Fin 4))
      (({1, 2} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) := by
    rw [← hrange]
    exact isXGoodCopy_xGoodShift ({1, 2} : Finset (Fin 4)) ∅ (Finset.disjoint_empty_right _)
  have hpat : IsPosetPatternSubposet (Finset (Fin 2))
      (({1, 2} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) := by
    have hcard : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    exact (OrderIso.isPosetPatternSubposet_left_iff
      (finsetOrderIsoOfEquiv (finCongr hcard))).mp hgood12.isPosetPatternSubposet_finset
  refine ⟨hpat, hgood12, ?_⟩
  intro h01
  obtain ⟨A, ⟨hAQ, hAinter⟩, -⟩ := h01.existsUnique_mem_inter_eq (S := {0}) (by decide)
  have hAsub : A ⊆ {1, 2} := Finset.mem_powerset.mp hAQ
  have h0A : (0 : Fin 4) ∈ A := (Finset.mem_inter.mp (hAinter ▸ by simp :
    (0 : Fin 4) ∈ A ∩ {0, 1})).1
  have h012 := hAsub h0A
  revert h012
  decide

end Witnesses

end Order
