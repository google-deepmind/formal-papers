module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Set-Partition Equivariance, Derivation Calculus, and Faà di Bruno Formula for Bell Polynomials

This module establishes the bijection between `OrderedFinpartition n` and unordered finite set
partitions `Finpartition (Finset.univ : Finset (Fin n))`, the set-partition and ordered-partition
expansions of `Combinatorics.incompleteBellPoly`, the truncated binomial recurrence, weighted
recursion, $2$-associated Stirling link when $x_1 = 0$, general derivation and analytic chain
rules for incomplete Bell polynomials, the formal power series Faà di Bruno composition formula
`PowerSeries.coeff_subst_expGenSeries`, and the $1$-dimensional iterated-derivative Faà di Bruno
formulas `Calculus.iteratedDerivWithin_comp_eq_sum_incompleteBellPoly` and
`Calculus.iteratedDeriv_comp_eq_sum_incompleteBellPoly`.

## Main declarations

- `OrderedFinpartition.equivFinpartition`, `OrderedFinpartition.equivFinpartition_parts`,
  `OrderedFinpartition.equivFinpartition_card_parts`,
  `OrderedFinpartition.equivFinpartition_prod_card`,
  `OrderedFinpartition.equivFinpartition_symm_length`: equivalence between ordered finpartitions
  of `Fin n` and `Finpartition (Finset.univ : Finset (Fin n))` ordered by increasing block maxima.
- `Combinatorics.incompleteBellPoly_eq_sum_finpartition`,
  `Combinatorics.incompleteBellPoly_eq_sum_orderedFinpartition`: unordered and ordered
  set-partition expansions of `Combinatorics.incompleteBellPoly`.
- `Combinatorics.incompleteBellPoly_succ_succ_Icc`,
  `Combinatorics.nsmul_incompleteBellPoly_eq_sum_choose`,
  `Combinatorics.nsmul_incompleteBellPoly_eq_sum_choose_sub`: truncated binomial recurrence and
  index-weighted recurrences.
- `Combinatorics.incompleteBellPoly_eq_zero_of_first_eq_zero`,
  `Combinatorics.incompleteBellPoly_zero_first_eq_stirlingSecondAssoc2`: vanishing below $n = 2k$
  and $2$-associated Stirling evaluation when $x_1 = 0$.
- `Combinatorics.derivation_incompleteBellPoly`, `Combinatorics.derivation_incompleteBellPoly_eq`,
  `Combinatorics.mvPolynomial_pderiv_incompleteBellPoly`,
  `Combinatorics.polynomial_derivative_incompleteBellPoly`,
  `Combinatorics.incompleteBellPoly_coeff_shift`, `Combinatorics.hasDerivAt_incompleteBellPoly`:
  general $R$-derivation chain rules, multivariate and univariate polynomial partial derivatives,
  and analytic derivative chain rule for `Combinatorics.incompleteBellPoly`.
- `PowerSeries.coeff_subst_expGenSeries`: formal Faà di Bruno composition formula for
  `G.subst (expGenSeries x)`.
- `Calculus.iteratedDerivWithin_comp_eq_sum_incompleteBellPoly`,
  `Calculus.iteratedDerivWithin_comp_eq_sum_incompleteBellPoly_Icc`,
  `Calculus.iteratedDeriv_comp_eq_sum_incompleteBellPoly`,
  `Calculus.iteratedDeriv_comp_eq_sum_incompleteBellPoly_Icc`: analytic Faà di Bruno formulas in
  terms of incomplete Bell polynomials.

## References

- L. Comtet, *Advanced Combinatorics*, Springer, 1974.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999.
- E. T. Bell, *Exponential polynomials*, Ann. of Math. **35** (1934), no. 2, 258–277.
- G. Constantine and T. Savits, *A multivariate Faa di Bruno formula with applications*, Trans.
  Amer. Math. Soc. **348** (1996), 503–520.
- W. P. Johnson, *The curious history of Faà di Bruno's formula*, Amer. Math. Monthly **109**
  (2002), 217–234.
-/

public section

open Finset
open scoped PowerSeries

/-! ### Equivalence between ordered finpartitions and unordered set partitions -/

namespace OrderedFinpartition

private lemma emb_image_injective {n : ℕ} (c : OrderedFinpartition n) :
    Function.Injective (fun m : Fin c.length ↦ Finset.univ.image (c.emb m)) := by
  intro m₁ m₂ h
  dsimp only at h
  have hmem : c.emb m₁ ⟨0, c.partSize_pos m₁⟩ ∈ Finset.univ.image (c.emb m₂) := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
  exact (congrArg Sigma.fst
    (c.emb_injective (a₁ := ⟨m₂, r⟩) (a₂ := ⟨m₁, ⟨0, _⟩⟩) hr)).symm

private def toFinpartitionParts {n : ℕ} (c : OrderedFinpartition n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (fun m : Fin c.length ↦ Finset.univ.image (c.emb m))

private noncomputable def toFinpartition (n : ℕ) (c : OrderedFinpartition n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique (toFinpartitionParts c)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      refine ⟨Finset.univ.image (c.emb (c.index a)),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨c.invEmbedding a, Finset.mem_univ _, c.emb_invEmbedding a⟩
      · rintro t ⟨ht, hat⟩
        rcases Finset.mem_image.mp ht with ⟨m, _, rfl⟩
        rcases Finset.mem_image.mp hat with ⟨r, _, hre⟩
        have hm : m = c.index a :=
          congrArg Sigma.fst (c.emb_injective (a₁ := ⟨m, r⟩)
            (a₂ := ⟨c.index a, c.invEmbedding a⟩) (hre.trans (c.emb_invEmbedding a).symm))
        subst hm
        rfl)
    (fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
      have h0 : c.emb m ⟨0, c.partSize_pos m⟩ ∈ (∅ : Finset (Fin n)) := by
        rw [← hm]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact Finset.notMem_empty _ h0)

private lemma toFinpartition_parts {n : ℕ} (c : OrderedFinpartition n) :
    (toFinpartition n c).parts = toFinpartitionParts c := by
  unfold toFinpartition
  exact Finpartition.ofExistsUnique_parts _ _ _ _

private def ofFinpartitionMax {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  P.parts.attach.image (fun B ↦ B.val.max' (P.nonempty_of_mem_parts B.property))

private lemma ofFinpartitionMax_card {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (ofFinpartitionMax P).card = P.parts.card := by
  rw [ofFinpartitionMax, Finset.card_image_of_injective, Finset.card_attach]
  intro B₁ B₂ h
  dsimp only at h
  have hmem₁ : B₁.val.max' (P.nonempty_of_mem_parts B₁.property) ∈ B₁.val := Finset.max'_mem _ _
  have hmem₂ : B₁.val.max' (P.nonempty_of_mem_parts B₁.property) ∈ B₂.val := by
    rw [h]
    exact Finset.max'_mem _ _
  exact Subtype.ext (P.eq_of_mem_parts B₁.property B₂.property hmem₁ hmem₂)

private def maxEmb {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Fin P.parts.card ↪o Fin n :=
  (ofFinpartitionMax P).orderEmbOfFin (ofFinpartitionMax_card P)

private lemma part_maxEmb_mem {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (m : Fin P.parts.card) :
    P.part (maxEmb P m) ∈ P.parts :=
  P.part_mem.mpr (Finset.mem_univ _)

private lemma part_maxEmb_max' {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (m : Fin P.parts.card) :
    (P.part (maxEmb P m)).max' (P.nonempty_of_mem_parts (part_maxEmb_mem P m)) = maxEmb P m := by
  have hmem : maxEmb P m ∈ ofFinpartitionMax P := Finset.orderEmbOfFin_mem _ _ m
  rcases Finset.mem_image.mp hmem with ⟨B, _, hB⟩
  have hBmem : maxEmb P m ∈ B.val := by
    rw [← hB]
    exact Finset.max'_mem _ _
  have hpart : P.part (maxEmb P m) = B.val := P.part_eq_of_mem B.property hBmem
  have hmax : ∀ {S T : Finset (Fin n)} (_ : S = T) (h₁ : S.Nonempty) (h₂ : T.Nonempty),
      S.max' h₁ = T.max' h₂ := by
    rintro S _ rfl _ _
    rfl
  exact (hmax hpart _ _).trans hB

private def ofFinpartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : OrderedFinpartition n where
  length := P.parts.card
  partSize m := (P.part (maxEmb P m)).card
  partSize_pos m := Finset.card_pos.mpr (P.nonempty_of_mem_parts (part_maxEmb_mem P m))
  emb m := (P.part (maxEmb P m)).orderEmbOfFin rfl
  emb_strictMono m := ((P.part (maxEmb P m)).orderEmbOfFin rfl).strictMono
  parts_strictMono m₁ m₂ hm := by
    have h1 := Finset.orderEmbOfFin_last (s := P.part (maxEmb P m₁)) rfl
      (Finset.card_pos.mpr (P.nonempty_of_mem_parts (part_maxEmb_mem P m₁)))
    have h2 := Finset.orderEmbOfFin_last (s := P.part (maxEmb P m₂)) rfl
      (Finset.card_pos.mpr (P.nonempty_of_mem_parts (part_maxEmb_mem P m₂)))
    change (P.part (maxEmb P m₁)).orderEmbOfFin rfl ⟨_, _⟩ <
      (P.part (maxEmb P m₂)).orderEmbOfFin rfl ⟨_, _⟩
    rw [h1, h2, part_maxEmb_max', part_maxEmb_max']
    exact (maxEmb P).strictMono hm
  disjoint m₁ _ m₂ _ hm := by
    change Disjoint (Set.range ((P.part (maxEmb P m₁)).orderEmbOfFin rfl))
      (Set.range ((P.part (maxEmb P m₂)).orderEmbOfFin rfl))
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin]
    have hne : P.part (maxEmb P m₁) ≠ P.part (maxEmb P m₂) := by
      intro heq
      have hmax : (P.part (maxEmb P m₁)).max'
          (P.nonempty_of_mem_parts (part_maxEmb_mem P m₁)) =
          (P.part (maxEmb P m₂)).max'
            (P.nonempty_of_mem_parts (part_maxEmb_mem P m₂)) := by
        congr 1
      rw [part_maxEmb_max', part_maxEmb_max'] at hmax
      exact hm ((maxEmb P).injective hmax)
    exact Finset.disjoint_coe.mpr (P.disjoint (part_maxEmb_mem P m₁) (part_maxEmb_mem P m₂) hne)
  cover x := by
    let hx := (P.part x).max' (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ x)))
    have hx_mem : hx ∈ ofFinpartitionMax P :=
      Finset.mem_image.mpr ⟨⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩,
        Finset.mem_attach _ _, rfl⟩
    have hx_range : hx ∈ Set.range (maxEmb P) := by
      simpa [maxEmb, Finset.range_orderEmbOfFin] using hx_mem
    rcases hx_range with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
    have hpart : P.part (maxEmb P m) = P.part x := by
      rw [hm]
      exact P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) (Finset.max'_mem _ _)
    rw [hpart]
    exact P.mem_part (Finset.mem_univ x)

private lemma orderedFinpartition_ext {n : ℕ} {c₁ c₂ : OrderedFinpartition n}
    (hlen : c₁.length = c₂.length)
    (hsize : ∀ i : Fin c₁.length, c₁.partSize i = c₂.partSize (Fin.cast hlen i))
    (hemb : ∀ (i : Fin c₁.length) (r : Fin (c₁.partSize i)),
      c₁.emb i r = c₂.emb (Fin.cast hlen i) (Fin.cast (hsize i) r)) :
    c₁ = c₂ := by
  rcases c₁ with ⟨l₁, s₁, _, e₁, _, _, _, _⟩
  rcases c₂ with ⟨l₂, s₂, _, e₂, _, _, _, _⟩
  dsimp only at hlen
  subst hlen
  obtain rfl : s₁ = s₂ := funext hsize
  obtain rfl : e₁ = e₂ := funext fun i ↦ funext (hemb i)
  rfl

private lemma ofFinpartition_toFinpartition {n : ℕ} (c : OrderedFinpartition n) :
    ofFinpartition (toFinpartition n c) = c := by
  let P := toFinpartition n c
  have hlen : (ofFinpartition P).length = c.length := by
    change P.parts.card = c.length
    rw [toFinpartition_parts, toFinpartitionParts,
      Finset.card_image_of_injective _ (emb_image_injective c),
      Finset.card_univ, Fintype.card_fin]
  let lastMax : Fin c.length → Fin n :=
    fun m ↦ c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩
  have hmax_part : ∀ m : Fin c.length,
      (Finset.univ.image (c.emb m)).max'
        ⟨c.emb m ⟨0, c.partSize_pos m⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ =
        lastMax m := by
    intro m
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem (c.emb m)
        (Finset.mem_univ ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩)))
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact (c.emb_strictMono m).monotone (Nat.le_pred_of_lt r.isLt)
  have hPparts : P.parts =
      Finset.univ.image (fun m : Fin c.length ↦ Finset.univ.image (c.emb m)) :=
    toFinpartition_parts c
  have hmax_set : ofFinpartitionMax P = Finset.univ.image lastMax := by
    ext x
    simp only [ofFinpartitionMax, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨B, hB, rfl⟩
      rw [hPparts, Finset.mem_image] at hB
      rcases hB with ⟨m, _, rfl⟩
      exact ⟨m, Finset.mem_univ _, (hmax_part m).symm⟩
    · rintro ⟨m, _, rfl⟩
      refine ⟨Finset.univ.image (c.emb m), ?_, hmax_part m⟩
      rw [hPparts]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard_max : (ofFinpartitionMax P).card = c.length :=
    (ofFinpartitionMax_card P).trans hlen
  have hmax_eq : ⇑((ofFinpartitionMax P).orderEmbOfFin hcard_max) = lastMax :=
    (Finset.orderEmbOfFin_unique hcard_max
      (fun m ↦ by rw [hmax_set]; exact Finset.mem_image_of_mem lastMax (Finset.mem_univ m))
      c.parts_strictMono).symm
  have hmax_cast : ∀ i : Fin (ofFinpartition P).length,
      maxEmb P i = lastMax (Fin.cast hlen i) := fun i ↦ by
    have h1 := Finset.orderEmbOfFin_apply (ofFinpartitionMax P) (ofFinpartitionMax_card P) i
    have h2 := Finset.orderEmbOfFin_apply (ofFinpartitionMax P) hcard_max (Fin.cast hlen i)
    rw [← congrFun hmax_eq (Fin.cast hlen i)]
    exact h1.trans h2.symm
  have hpart_eq : ∀ i : Fin (ofFinpartition P).length,
      P.part (maxEmb P i) = Finset.univ.image (c.emb (Fin.cast hlen i)) := fun i ↦ by
    rw [hmax_cast i]
    refine P.part_eq_of_mem ?_ ?_
    · rw [hPparts]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hpart_card : ∀ i : Fin (ofFinpartition P).length,
      (Finset.univ.image (c.emb (Fin.cast hlen i))).card = (ofFinpartition P).partSize i :=
    fun i ↦ by rw [← hpart_eq i]; rfl
  have hsize : ∀ i : Fin (ofFinpartition P).length,
      (ofFinpartition P).partSize i = c.partSize (Fin.cast hlen i) := fun i ↦ by
    change (P.part (maxEmb P i)).card = c.partSize (Fin.cast hlen i)
    rw [hpart_eq i, Finset.card_image_of_injective _ (c.emb_strictMono _).injective,
      Finset.card_univ, Fintype.card_fin]
  refine orderedFinpartition_ext hlen hsize fun i r ↦ ?_
  have hemb_fn : (ofFinpartition P).emb i =
      ⇑((Finset.univ.image (c.emb (Fin.cast hlen i))).orderEmbOfFin (hpart_card i)) := by
    funext j
    have haux : ∀ {s t : Finset (Fin n)} (_ : s = t)
        (hs : s.card = (ofFinpartition P).partSize i)
        (ht : t.card = (ofFinpartition P).partSize i),
        s.orderEmbOfFin hs j = t.orderEmbOfFin ht j := by
      intro s t hst hs ht
      subst hst
      rfl
    exact haux (hpart_eq i) rfl (hpart_card i)
  have huniq : c.emb (Fin.cast hlen i) ∘ Fin.cast (hsize i) =
      ⇑((Finset.univ.image (c.emb (Fin.cast hlen i))).orderEmbOfFin (hpart_card i)) :=
    Finset.orderEmbOfFin_unique (hpart_card i)
      (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      ((c.emb_strictMono _).comp (Fin.cast_strictMono _))
  exact (congrFun hemb_fn r).trans (congrFun huniq.symm r)

private lemma toFinpartition_ofFinpartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    toFinpartition n (ofFinpartition P) = P := by
  ext B
  rw [toFinpartition_parts, toFinpartitionParts, Finset.mem_image]
  constructor
  · rintro ⟨m, _, rfl⟩
    have hlen : (ofFinpartition P).length = P.parts.card := rfl
    have hsub : Finset.univ.image ((ofFinpartition P).emb m) =
        Finset.univ.image ((P.part (maxEmb P (Fin.cast hlen m))).orderEmbOfFin rfl) := rfl
    rw [hsub, Finset.image_orderEmbOfFin_univ]
    exact part_maxEmb_mem P (Fin.cast hlen m)
  · intro hB
    have hBne := P.nonempty_of_mem_parts hB
    have hmem : B.max' hBne ∈ ofFinpartitionMax P :=
      Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩
    have hrange : B.max' hBne ∈ Set.range (maxEmb P) := by
      simpa [maxEmb, Finset.range_orderEmbOfFin] using hmem
    rcases hrange with ⟨m, hm⟩
    refine ⟨m, Finset.mem_univ _, ?_⟩
    change Finset.univ.image ((P.part (maxEmb P m)).orderEmbOfFin rfl) = B
    rw [Finset.image_orderEmbOfFin_univ, hm]
    exact P.part_eq_of_mem hB (Finset.max'_mem _ _)

/-- Equivalence between `OrderedFinpartition n` and `Finpartition (Finset.univ : Finset (Fin n))`,
sending `c` to `{Finset.univ.image (c.emb m) | m : Fin c.length}` and ordering the parts of a set
partition by increasing block maxima. -/
noncomputable def equivFinpartition (n : ℕ) :
    OrderedFinpartition n ≃ Finpartition (Finset.univ : Finset (Fin n)) where
  toFun := toFinpartition n
  invFun := ofFinpartition
  left_inv := ofFinpartition_toFinpartition
  right_inv := toFinpartition_ofFinpartition

/-- The parts of `equivFinpartition n c` are the images of the embeddings `c.emb m`. -/
theorem equivFinpartition_parts (n : ℕ) (c : OrderedFinpartition n) :
    (equivFinpartition n c).parts =
      Finset.univ.image (fun m : Fin c.length ↦ Finset.univ.image (c.emb m)) := by
  change (toFinpartition n c).parts = toFinpartitionParts c
  exact toFinpartition_parts c

/-- `equivFinpartition n c` has exactly `c.length` parts. -/
@[simp]
theorem equivFinpartition_card_parts (n : ℕ) (c : OrderedFinpartition n) :
    (equivFinpartition n c).parts.card = c.length := by
  rw [equivFinpartition_parts, Finset.card_image_of_injective _ (emb_image_injective c),
    Finset.card_univ, Fintype.card_fin]

/-- The inverse of `equivFinpartition n` maps a set partition `P` to an ordered finpartition of
length `P.parts.card`. -/
@[simp]
theorem equivFinpartition_symm_length (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ((equivFinpartition n).symm P).length = P.parts.card := by
  rfl

/-- Product of `f B.card` over the parts of `equivFinpartition n c` equals the product of
`f (c.partSize j)` over `j : Fin c.length`. -/
theorem equivFinpartition_prod_card {α : Type*} [CommMonoid α] (n : ℕ)
    (c : OrderedFinpartition n) (f : ℕ → α) :
    ∏ B ∈ (equivFinpartition n c).parts, f B.card = ∏ j : Fin c.length, f (c.partSize j) := by
  rw [equivFinpartition_parts, Finset.prod_image (fun i _ j _ h ↦ emb_image_injective c h)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.card_image_of_injective _ (c.emb_strictMono j).injective,
    Finset.card_univ, Fintype.card_fin]

end OrderedFinpartition

/-! ### Set-partition, ordered-partition, and recurrence identities for `incompleteBellPoly` -/

namespace Combinatorics

section PartitionsAndRecurrences

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma expGenSeries_eq_egf (x : ℕ → R) :
    PowerSeries.expGenSeries x = PowerSeries.egf (fun m ↦ if m = 0 then 0 else x m) := by
  ext m
  cases m with
  | zero => simp
  | succ m => simp [PowerSeries.coeff_egf, one_div]

private lemma factorial_mul_inv_factorial_rat (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) = 1 := by
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk, map_one]

/-- Set-partition expansion of the incomplete exponential Bell polynomial:
$B_{n, k}(x) = \sum_{\substack{P \in \Pi(\mathrm{Fin}\, n) \\ |P| = k}}
\prod_{B \in P} x_{|B|}$. -/
theorem incompleteBellPoly_eq_sum_finpartition (n k : ℕ) (x : ℕ → R) :
    incompleteBellPoly n k x =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        P.parts.card = k), ∏ B ∈ P.parts, x B.card := by
  classical
  let g : ℕ → R := fun j ↦ if j = k then (k.factorial : R) else 0
  let f : ℕ → R := fun m ↦ if m = 0 then 0 else x m
  have hg : PowerSeries.egf g = (PowerSeries.X : R⟦X⟧) ^ k := by
    ext m
    rw [PowerSeries.coeff_egf, PowerSeries.coeff_X_pow]
    by_cases hm : m = k
    · subst hm
      simp only [g, ↓reduceIte]
      rw [one_div, mul_comm, factorial_mul_inv_factorial_rat]
    · simp [g, hm]
  have hsubst : (PowerSeries.egf g).subst (PowerSeries.egf f) =
      (PowerSeries.expGenSeries x) ^ k := by
    rw [hg, ← expGenSeries_eq_egf,
      ← PowerSeries.coe_substAlgHom (PowerSeries.hasSubst_expGenSeries x),
      map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X (PowerSeries.hasSubst_expGenSeries x)]
  have hcomp := PowerSeries.factorial_mul_coeff_egf_subst_egf g (f := f) rfl n
  have hLHS :
      (n.factorial : R) * PowerSeries.coeff n ((PowerSeries.egf g).subst (PowerSeries.egf f)) =
        (k.factorial : R) * incompleteBellPoly n k x := by
    have hcoeff := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k x
    rw [PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
    rw [hsubst]
    calc
      (n.factorial : R) * PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k)
        = (n.factorial : R) *
            ((k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
              PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k)) := by
            rw [factorial_mul_inv_factorial_rat, one_mul]
      _ = (k.factorial : R) * ((n.factorial : R) *
            (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
              PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k))) := by ring
      _ = (k.factorial : R) * ((n.factorial : R) *
            (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * incompleteBellPoly n k x)) := by rw [hcoeff]
      _ = (k.factorial : R) * incompleteBellPoly n k x := by
            rw [← mul_assoc (n.factorial : R), factorial_mul_inv_factorial_rat, one_mul]
  have hRHS :
      (∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          g P.parts.card * ∏ B ∈ P.parts, f B.card) =
        (k.factorial : R) *
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
            P.parts.card = k), ∏ B ∈ P.parts, x B.card := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hP : P.parts.card = k
    · simp only [g, hP, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun B hB ↦ ?_
      simp [f, (Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)).ne']
    · simp [g, hP]
  rw [hLHS, hRHS] at hcomp
  have hmul := congrArg (fun a : R ↦ algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * a) hcomp
  simpa [← mul_assoc, mul_comm (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) (k.factorial : R),
    factorial_mul_inv_factorial_rat] using hmul

/-- Ordered-finpartition expansion of the incomplete exponential Bell polynomial:
$B_{n, k}(x) = \sum_{\substack{c \in \mathrm{OrderedFinpartition}(n) \\ |c| = k}}
\prod_{j} x_{|c_j|}$. -/
theorem incompleteBellPoly_eq_sum_orderedFinpartition (n k : ℕ) (x : ℕ → R) :
    incompleteBellPoly n k x =
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition n ↦ c.length = k),
        ∏ j : Fin c.length, x (c.partSize j) := by
  classical
  rw [incompleteBellPoly_eq_sum_finpartition]
  symm
  refine Finset.sum_equiv (OrderedFinpartition.equivFinpartition n) ?_ ?_
  · intro c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      OrderedFinpartition.equivFinpartition_card_parts]
  · intro c _
    exact (OrderedFinpartition.equivFinpartition_prod_card n c x).symm

omit [Algebra ℚ R] in
/-- Truncated binomial triangular recurrence for incomplete Bell polynomials:
for $k \le n$,
$B_{n + 1, k + 1}(x) = \sum_{j = 0}^{n - k} \binom{n}{j} x_{j + 1} B_{n - j, k}(x)$. -/
theorem incompleteBellPoly_succ_succ_Icc {n k : ℕ} (hkn : k ≤ n) (x : ℕ → R) :
    incompleteBellPoly (n + 1) (k + 1) x =
      ∑ j ∈ Finset.Icc 0 (n - k),
        (n.choose j : R) * x (j + 1) * incompleteBellPoly (n - j) k x := by
  rw [incompleteBellPoly_succ_succ]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc] at hnot
    rw [incompleteBellPoly_eq_zero_of_lt (by omega) x, mul_zero]

private lemma factorial_mul_coeff_expGenSeries_mul_inv_factorial_smul_pow
    {A : Type*} [CommRing A] [Algebra ℚ A] (y x : ℕ → A) (n k : ℕ) :
    (n.factorial : A) * PowerSeries.coeff n
      (PowerSeries.expGenSeries y *
        (algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x) ^ k)) =
      ∑ r ∈ Finset.Icc 1 (n - k),
        (n.choose r : A) * y r * incompleteBellPoly (n - r) k x := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', PowerSeries.coeff_expGenSeries_zero, zero_mul, add_zero,
    Finset.mul_sum]
  have hshift :
      (∑ r ∈ Finset.range n,
          (n.factorial : A) * (PowerSeries.coeff (r + 1) (PowerSeries.expGenSeries y) *
            PowerSeries.coeff (n - (r + 1))
              (algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x) ^ k))) =
        ∑ r ∈ Finset.Icc 1 n, (n.choose r : A) * y r * incompleteBellPoly (n - r) k x := by
    refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos r, hr⟩
    · intro r₁ _ r₂ _ h
      exact Nat.succ.inj h
    · intro r hr
      rw [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [PowerSeries.coeff_expGenSeries_succ,
        PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow]
      have hch_q : (n.factorial : ℚ) * ((r + 1).factorial : ℚ)⁻¹ *
          ((n - (r + 1)).factorial : ℚ)⁻¹ = (n.choose (r + 1) : ℚ) := by
        have hch : (n.choose (r + 1) : ℚ) * ((r + 1).factorial : ℚ) *
            ((n - (r + 1)).factorial : ℚ) = (n.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : r + 1 ≤ n)
        have h1 : ((r + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
        have h2 : ((n - (r + 1)).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (r + 1)))
        field_simp
        linarith
      calc
        (n.factorial : A) * (algebraMap ℚ A (((r + 1).factorial : ℚ)⁻¹) * y (r + 1) *
            (algebraMap ℚ A (((n - (r + 1)).factorial : ℚ)⁻¹) *
              incompleteBellPoly (n - (r + 1)) k x))
          = algebraMap ℚ A ((n.factorial : ℚ) * ((r + 1).factorial : ℚ)⁻¹ *
              ((n - (r + 1)).factorial : ℚ)⁻¹) *
              (y (r + 1) * incompleteBellPoly (n - (r + 1)) k x) := by
              rw [show (n.factorial : A) = algebraMap ℚ A (n.factorial : ℚ) by simp,
                map_mul, map_mul]
              ring
        _ = (n.choose (r + 1) : A) * y (r + 1) * incompleteBellPoly (n - (r + 1)) k x := by
              rw [hch_q, map_natCast, mul_assoc]
  rw [hshift]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n k)) fun r hr hnot ↦ ?_
  rw [Finset.mem_Icc] at hr hnot
  rw [incompleteBellPoly_eq_zero_of_lt (by omega) x, mul_zero]

/-- Index-weighted binomial recurrence for incomplete Bell polynomials:
$(k + 1) B_{n, k + 1}(x) = \sum_{l = 1}^{n - k} \binom{n}{l} x_l B_{n - l, k}(x)$. -/
theorem nsmul_incompleteBellPoly_eq_sum_choose (n k : ℕ) (x : ℕ → R) :
    (k + 1 : R) * incompleteBellPoly n (k + 1) x =
      ∑ l ∈ Finset.Icc 1 (n - k),
        (n.choose l : R) * x l * incompleteBellPoly (n - l) k x := by
  have hps :
      ((k + 1 : ℕ) : R) • (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) •
          (PowerSeries.expGenSeries x) ^ (k + 1)) =
        PowerSeries.expGenSeries x *
          (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x) ^ k) := by
    have hq : ((k + 1 : ℕ) : R) * algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) =
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    ext m
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc ((k + 1 : ℕ) : R), hq, pow_succ', ← smul_eq_mul,
      ← PowerSeries.coeff_smul, mul_smul_comm]
  have hcoeff := congrArg (fun F ↦ (n.factorial : R) * PowerSeries.coeff n F) hps
  rw [factorial_mul_coeff_expGenSeries_mul_inv_factorial_smul_pow] at hcoeff
  rw [PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow] at hcoeff
  have hL :
      (n.factorial : R) * (((k + 1 : ℕ) : R) *
          (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * incompleteBellPoly n (k + 1) x)) =
        (k + 1 : R) * incompleteBellPoly n (k + 1) x := by
    calc
      (n.factorial : R) * (((k + 1 : ℕ) : R) *
          (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * incompleteBellPoly n (k + 1) x))
        = ((k + 1 : ℕ) : R) * ((n.factorial : R) *
            algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * incompleteBellPoly n (k + 1) x) := by ring
      _ = (k + 1 : R) * incompleteBellPoly n (k + 1) x := by
            rw [factorial_mul_inv_factorial_rat, one_mul]; push_cast; rfl
  exact hL.symm.trans hcoeff

/-- Reversed-index weighted binomial recurrence for incomplete Bell polynomials: for $1 \le n$,
$(k + 1) B_{n, k + 1}(x) = \sum_{l = k}^{n - 1} \binom{n}{l} x_{n - l} B_{l, k}(x)$. -/
theorem nsmul_incompleteBellPoly_eq_sum_choose_sub {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : ℕ → R) :
    (k + 1 : R) * incompleteBellPoly n (k + 1) x =
      ∑ l ∈ Finset.Icc k (n - 1),
        (n.choose l : R) * x (n - l) * incompleteBellPoly l k x := by
  rw [nsmul_incompleteBellPoly_eq_sum_choose]
  refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl ⊢
    omega
  · intro l₁ hl₁ l₂ hl₂ h
    rw [Finset.mem_Icc] at hl₁ hl₂
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨n - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro l hl
    rw [Finset.mem_Icc] at hl
    rw [Nat.sub_sub_self (by omega : l ≤ n), Nat.choose_symm (by omega : l ≤ n)]

/-- Vanishing when $x_1 = 0$ and $n < 2 k$: $B_{n, k}(x) = 0$. -/
theorem incompleteBellPoly_eq_zero_of_first_eq_zero {n k : ℕ} {x : ℕ → R}
    (hx : x 1 = 0) (h : n < 2 * k) :
    incompleteBellPoly n k x = 0 := by
  rw [incompleteBellPoly_eq_sum_finpartition]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  have hcard : P.parts.card = k := (Finset.mem_filter.mp hP).2
  have hlt : ∃ B ∈ P.parts, B.card < 2 := by
    by_contra hge
    push Not at hge
    have hsum : 2 * k ≤ ∑ B ∈ P.parts, B.card := by
      calc
        2 * k = ∑ _B ∈ P.parts, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
        _ ≤ ∑ B ∈ P.parts, B.card := Finset.sum_le_sum fun B hB ↦ hge B hB
    rw [P.sum_card_parts, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rcases hlt with ⟨B, hB, hBlt⟩
  have hB1 : B.card = 1 := by
    have hpos := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
    omega
  exact Finset.prod_eq_zero hB (by rw [hB1, hx])

/-- $2$-associated Stirling evaluation of incomplete Bell polynomials when $x_1 = 0$ and
$x_m = 1$ for $m \ge 2$:
$B_{n, k}(0, 1, 1, \dots) = S_2(n, k)$. -/
theorem incompleteBellPoly_zero_first_eq_stirlingSecondAssoc2 (n k : ℕ) :
    incompleteBellPoly n k (fun m ↦ if m ≤ 1 then 0 else (1 : R)) =
      (Nat.stirlingSecondAssoc2 n k : R) := by
  let x₀ : ℕ → R := fun m ↦ if m ≤ 1 then 0 else (1 : R)
  have hE : PowerSeries.expGenSeries x₀ = PowerSeries.exp R - 1 - PowerSeries.X := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp [x₀]
    · simp [x₀, PowerSeries.coeff_X]
  have hdE : PowerSeries.derivative (R := R) (PowerSeries.expGenSeries x₀) =
      PowerSeries.expGenSeries x₀ + PowerSeries.X := by
    rw [hE, map_sub, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one,
      PowerSeries.derivative_X, sub_zero]
    ring
  have hrec : ∀ m j : ℕ,
      incompleteBellPoly (m + 2) (j + 1) x₀ =
        ((j + 1 : ℕ) : R) * incompleteBellPoly (m + 1) (j + 1) x₀ +
          ((m + 1 : ℕ) : R) * incompleteBellPoly m j x₀ := by
    intro m j
    have hderiv :
        PowerSeries.derivative (R := R)
            (algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹) •
              (PowerSeries.expGenSeries x₀) ^ (j + 1)) =
          ((j + 1 : ℕ) : R) •
              (algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹) •
                (PowerSeries.expGenSeries x₀) ^ (j + 1)) +
            PowerSeries.X *
              (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x₀) ^ j) := by
      have hjq : algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹) * ((j + 1 : ℕ) : R) =
          algebraMap ℚ R ((j.factorial : ℚ)⁻¹) := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul]
        congr 1
        have hj0 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      rw [Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel, hdE,
        PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
        PowerSeries.smul_eq_C_mul, ← map_natCast (PowerSeries.C (R := R))]
      calc
        PowerSeries.C (algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹)) *
            (PowerSeries.C ((j + 1 : ℕ) : R) * (PowerSeries.expGenSeries x₀) ^ j *
              (PowerSeries.expGenSeries x₀ + PowerSeries.X))
          = PowerSeries.C ((j + 1 : ℕ) : R) *
              (PowerSeries.C (algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹)) *
                (PowerSeries.expGenSeries x₀) ^ (j + 1)) +
              PowerSeries.X *
                ((PowerSeries.C (algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹)) *
                  PowerSeries.C ((j + 1 : ℕ) : R)) * (PowerSeries.expGenSeries x₀) ^ j) := by
              rw [pow_succ]; ring
        _ = _ := by rw [← map_mul, hjq]
    have hcoeff := congrArg (fun F ↦ ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) F) hderiv
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow,
      map_add, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow,
      show m + 1 + 1 = m + 2 by omega] at hcoeff
    have hLHS :
        ((m + 1).factorial : R) *
            (algebraMap ℚ R (((m + 2).factorial : ℚ)⁻¹) *
              incompleteBellPoly (m + 2) (j + 1) x₀ * (((m + 1 : ℕ) : R) + 1)) =
          incompleteBellPoly (m + 2) (j + 1) x₀ := by
      have hm_q :
          ((m + 1).factorial : ℚ) * ((m + 2).factorial : ℚ)⁻¹ * (((m + 1 : ℕ) : ℚ) + 1) =
            1 := by
        have hm0 : ((m + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
        have hm2 : (((m + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
        rw [Nat.factorial_succ (m + 1)]
        push_cast
        field_simp
      calc
        ((m + 1).factorial : R) *
            (algebraMap ℚ R (((m + 2).factorial : ℚ)⁻¹) *
              incompleteBellPoly (m + 2) (j + 1) x₀ * (((m + 1 : ℕ) : R) + 1))
          = algebraMap ℚ R
              (((m + 1).factorial : ℚ) * ((m + 2).factorial : ℚ)⁻¹ * (((m + 1 : ℕ) : ℚ) + 1)) *
              incompleteBellPoly (m + 2) (j + 1) x₀ := by
              rw [show ((m + 1).factorial : R) = algebraMap ℚ R ((m + 1).factorial : ℚ) by simp,
                show (((m + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((m + 1 : ℕ) : ℚ) + 1) by simp,
                map_mul, map_mul]
              ring
        _ = incompleteBellPoly (m + 2) (j + 1) x₀ := by rw [hm_q, map_one, one_mul]
    have hRHS :
        ((m + 1).factorial : R) *
            (((j + 1 : ℕ) : R) * (algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
              incompleteBellPoly (m + 1) (j + 1) x₀) +
              algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * incompleteBellPoly m j x₀) =
          ((j + 1 : ℕ) : R) * incompleteBellPoly (m + 1) (j + 1) x₀ +
            ((m + 1 : ℕ) : R) * incompleteBellPoly m j x₀ := by
      have hm_q : ((m + 1).factorial : ℚ) * (m.factorial : ℚ)⁻¹ = ((m + 1 : ℕ) : ℚ) := by
        have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      rw [mul_add]
      congr 1
      · calc
          ((m + 1).factorial : R) * (((j + 1 : ℕ) : R) *
              (algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
                incompleteBellPoly (m + 1) (j + 1) x₀))
            = ((j + 1 : ℕ) : R) * (((m + 1).factorial : R) *
                algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
                incompleteBellPoly (m + 1) (j + 1) x₀) := by ring
          _ = ((j + 1 : ℕ) : R) * incompleteBellPoly (m + 1) (j + 1) x₀ := by
                rw [factorial_mul_inv_factorial_rat, one_mul]
      · calc
          ((m + 1).factorial : R) *
              (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * incompleteBellPoly m j x₀)
            = algebraMap ℚ R (((m + 1).factorial : ℚ) * (m.factorial : ℚ)⁻¹) *
                incompleteBellPoly m j x₀ := by
                rw [show ((m + 1).factorial : R) = algebraMap ℚ R ((m + 1).factorial : ℚ) by simp,
                  map_mul, mul_assoc]
          _ = ((m + 1 : ℕ) : R) * incompleteBellPoly m j x₀ := by rw [hm_q, map_natCast]
    exact hLHS.symm.trans (hcoeff.trans hRHS)
  clear hE hdE
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | _ | m
    · cases k with
      | zero => simp
      | succ k => simp
    · cases k with
      | zero => simp
      | succ k =>
        rw [Nat.stirlingSecondAssoc2_one_succ, Nat.cast_zero]
        exact incompleteBellPoly_eq_zero_of_first_eq_zero (by simp) (by omega)
    · cases k with
      | zero => simp
      | succ j =>
        rw [hrec m j, ih (m + 1) (by omega) (j + 1), ih m (by omega) j,
          Nat.stirlingSecondAssoc2_add_two_succ]
        push_cast
        rfl

end PartitionsAndRecurrences

/-! ### Derivation calculus and analytic chain rule on `incompleteBellPoly` -/

section Derivations

private noncomputable def liftSeriesLinearMap {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) : A⟦X⟧ →ₗ[R] A⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ D (PowerSeries.coeff n F)
  map_add' F G := PowerSeries.ext fun n ↦ by simp only [PowerSeries.coeff_mk, map_add]
  map_smul' r F := PowerSeries.ext fun n ↦ by
    simp only [RingHom.id_apply, PowerSeries.coeff_mk, PowerSeries.coeff_smul,
      Derivation.map_smul]

private lemma liftSeriesLinearMap_coeff {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (F : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (liftSeriesLinearMap D F) = D (PowerSeries.coeff n F) := by
  simp [liftSeriesLinearMap, PowerSeries.coeff_mk]

private noncomputable def liftSeriesDerivation {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) : Derivation R (A⟦X⟧) (A⟦X⟧) :=
  Derivation.mk' (liftSeriesLinearMap D) fun F G ↦ PowerSeries.ext fun n ↦ by
    rw [liftSeriesLinearMap_coeff, PowerSeries.coeff_mul, map_sum, map_add, smul_eq_mul,
      smul_eq_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp_rw [Derivation.leibniz, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ ↦ by rw [liftSeriesLinearMap_coeff]
    · rw [← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun ij _ ↦ by
        rw [liftSeriesLinearMap_coeff, Prod.fst_swap, Prod.snd_swap]

private lemma liftSeriesDerivation_coeff {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (F : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (liftSeriesDerivation D F) = D (PowerSeries.coeff n F) := by
  rw [liftSeriesDerivation, Derivation.coe_mk', liftSeriesLinearMap_coeff]

private lemma derivation_algebraMap_rat {R A : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (D : Derivation R A A) (q : ℚ) : D (algebraMap ℚ A q) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ R A, Derivation.map_algebraMap]

private lemma derivation_algebraMap_rat_mul {R A : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (D : Derivation R A A) (q : ℚ) (a : A) :
    D (algebraMap ℚ A q * a) = algebraMap ℚ A q * D a := by
  rw [Derivation.leibniz, derivation_algebraMap_rat, smul_eq_mul, smul_eq_mul, mul_zero,
    add_zero]

private lemma liftSeriesDerivation_expGenSeries {R A : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (D : Derivation R A A) (x : ℕ → A) :
    liftSeriesDerivation D (PowerSeries.expGenSeries x) =
      PowerSeries.expGenSeries (fun m ↦ D (x m)) := by
  ext n
  rw [liftSeriesDerivation_coeff]
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_expGenSeries_succ]
    exact derivation_algebraMap_rat_mul D _ _

/-- **Derivation chain rule for incomplete Bell polynomials.** For any $R$-derivation
$D : A \to A$ over a $\mathbb{Q}$-algebra tower $\mathbb{Q} \to R \to A$,
$D\bigl(B_{n, k + 1}(x)\bigr) = \sum_{r = 1}^{n - k} \binom{n}{r} D(x_r)\, B_{n - r, k}(x)$. -/
theorem derivation_incompleteBellPoly {R A : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (D : Derivation R A A) (n k : ℕ) (x : ℕ → A) :
    D (incompleteBellPoly n (k + 1) x) =
      ∑ r ∈ Finset.Icc 1 (n - k),
        (n.choose r : A) * D (x r) * incompleteBellPoly (n - r) k x := by
  let Ds := liftSeriesDerivation D
  have hDs :
      Ds (algebraMap ℚ A (((k + 1).factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x) ^ (k + 1)) =
        PowerSeries.expGenSeries (fun m ↦ D (x m)) *
          (algebraMap ℚ A ((k.factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x) ^ k) := by
    have hq : algebraMap ℚ A (((k + 1).factorial : ℚ)⁻¹) * ((k + 1 : ℕ) : A) =
        algebraMap ℚ A ((k.factorial : ℚ)⁻¹) := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul]
      congr 1
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hC_zero : Ds (PowerSeries.C (algebraMap ℚ A (((k + 1).factorial : ℚ)⁻¹))) = 0 := by
      ext m
      dsimp only [Ds]
      rw [liftSeriesDerivation_coeff, map_zero]
      cases m with
      | zero => rw [PowerSeries.coeff_zero_C, derivation_algebraMap_rat]
      | succ m => rw [PowerSeries.coeff_succ_C, map_zero]
    rw [PowerSeries.smul_eq_C_mul, Derivation.leibniz, hC_zero, smul_zero, add_zero,
      Derivation.leibniz_pow, Nat.add_sub_cancel, liftSeriesDerivation_expGenSeries,
      PowerSeries.smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul,
      ← map_natCast (PowerSeries.C (R := A))]
    calc
      PowerSeries.C (algebraMap ℚ A (((k + 1).factorial : ℚ)⁻¹)) *
          (PowerSeries.C ((k + 1 : ℕ) : A) *
            ((PowerSeries.expGenSeries x) ^ k * PowerSeries.expGenSeries (fun m ↦ D (x m))))
        = PowerSeries.expGenSeries (fun m ↦ D (x m)) *
            ((PowerSeries.C (algebraMap ℚ A (((k + 1).factorial : ℚ)⁻¹)) *
              PowerSeries.C ((k + 1 : ℕ) : A)) * (PowerSeries.expGenSeries x) ^ k) := by ring
      _ = _ := by rw [← map_mul, hq]
  have hcoeff := congrArg (fun F ↦ (n.factorial : A) * PowerSeries.coeff n F) hDs
  rw [factorial_mul_coeff_expGenSeries_mul_inv_factorial_smul_pow] at hcoeff
  have hLHS :
      (n.factorial : A) * PowerSeries.coeff n
        (Ds (algebraMap ℚ A (((k + 1).factorial : ℚ)⁻¹) •
          (PowerSeries.expGenSeries x) ^ (k + 1))) =
        D (incompleteBellPoly n (k + 1) x) := by
    dsimp only [Ds]
    rw [liftSeriesDerivation_coeff, PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow,
      derivation_algebraMap_rat_mul, ← mul_assoc, factorial_mul_inv_factorial_rat, one_mul]
  exact hLHS.symm.trans hcoeff

/-- A derivation annihilates the zero-block incomplete Bell polynomial $B_{n, 0}(x)$. -/
theorem derivation_incompleteBellPoly_zero {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (x : ℕ → A) :
    D (incompleteBellPoly n 0 x) = 0 := by
  cases n with
  | zero => rw [incompleteBellPoly_zero_zero, Derivation.map_one_eq_zero]
  | succ n => rw [incompleteBellPoly_succ_zero, map_zero]

/-- Positive-$k$ form of the derivation chain rule for incomplete Bell polynomials. -/
theorem derivation_incompleteBellPoly_of_pos {R A : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (D : Derivation R A A) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : ℕ → A) :
    D (incompleteBellPoly n k x) =
      ∑ r ∈ Finset.Icc 1 (n - (k - 1)),
        (n.choose r : A) * D (x r) * incompleteBellPoly (n - r) (k - 1) x := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using derivation_incompleteBellPoly D n k' x

/-- General derivation chain rule for `Combinatorics.incompleteBellPoly` valid for all
$n, k \in \mathbb{N}$. -/
theorem derivation_incompleteBellPoly_eq {R A : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (D : Derivation R A A) (n k : ℕ) (x : ℕ → A) :
    D (incompleteBellPoly n k x) =
      if k = 0 then 0
      else ∑ r ∈ Finset.Icc 1 (n - (k - 1)),
        (n.choose r : A) * D (x r) * incompleteBellPoly (n - r) (k - 1) x := by
  cases k with
  | zero => simp [derivation_incompleteBellPoly_zero]
  | succ k => simp [derivation_incompleteBellPoly]

/-- Partial derivative specialization of `derivation_incompleteBellPoly` for
`MvPolynomial.pderiv i`. -/
theorem mvPolynomial_pderiv_incompleteBellPoly {R σ : Type*} [CommRing R] [Algebra ℚ R]
    (i : σ) (n k : ℕ) (x : ℕ → MvPolynomial σ R) :
    MvPolynomial.pderiv i (incompleteBellPoly n (k + 1) x) =
      ∑ r ∈ Finset.Icc 1 (n - k),
        (n.choose r : MvPolynomial σ R) * MvPolynomial.pderiv i (x r) *
          incompleteBellPoly (n - r) k x :=
  derivation_incompleteBellPoly (MvPolynomial.pderiv i) n k x

/-- Partial derivative of $B_{n, k + 1}(X_1, X_2, \dots)$ with respect to the $i$-th
indeterminate $X_i$. -/
theorem mvPolynomial_pderiv_X_incompleteBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (i n k : ℕ) :
    MvPolynomial.pderiv i (incompleteBellPoly n (k + 1) (MvPolynomial.X : ℕ → MvPolynomial ℕ R)) =
      if 1 ≤ i then
        (n.choose i : MvPolynomial ℕ R) *
          incompleteBellPoly (n - i) k (MvPolynomial.X : ℕ → MvPolynomial ℕ R)
      else 0 := by
  rw [mvPolynomial_pderiv_incompleteBellPoly]
  have hterm :
      (∑ r ∈ Finset.Icc 1 (n - k),
          (n.choose r : MvPolynomial ℕ R) * MvPolynomial.pderiv i (MvPolynomial.X r) *
            incompleteBellPoly (n - r) k (MvPolynomial.X : ℕ → MvPolynomial ℕ R)) =
        ∑ r ∈ Finset.Icc 1 (n - k),
          if r = i then
            (n.choose i : MvPolynomial ℕ R) *
              incompleteBellPoly (n - i) k (MvPolynomial.X : ℕ → MvPolynomial ℕ R)
          else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  rw [hterm, Finset.sum_ite_eq']
  by_cases hi1 : 1 ≤ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)]
    by_cases hi2 : i ≤ n - k
    · exact ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hi1, hi2⟩) h)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp h).2 hi2)]
      by_cases hin : i ≤ n
      · have hlt : n - i < k := by omega
        rw [incompleteBellPoly_eq_zero_of_lt hlt, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp h).1 hi1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)]

/-- Univariate polynomial derivative specialization of `derivation_incompleteBellPoly` for
`Polynomial.derivative`. -/
theorem polynomial_derivative_incompleteBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (x : ℕ → Polynomial R) :
    Polynomial.derivative (incompleteBellPoly n (k + 1) x) =
      ∑ r ∈ Finset.Icc 1 (n - k),
        (n.choose r : Polynomial R) * Polynomial.derivative (x r) *
          incompleteBellPoly (n - r) k x :=
  derivation_incompleteBellPoly (Polynomial.derivative' (R := R)) n k x

/-- Coefficient-shift partial derivative of $B_{n, k + 1}(x)$ along the $r$-th coordinate
($1 \le r$): $[T^1] B_{n, k + 1}(x + T \delta_r) = \binom{n}{r} B_{n - r, k}(x)$. -/
theorem incompleteBellPoly_coeff_shift {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) {r : ℕ} (hr : 1 ≤ r) (x : ℕ → R) :
    (incompleteBellPoly n (k + 1)
        (fun m ↦ Polynomial.C (x m) + if m = r then Polynomial.X else 0)).coeff 1 =
      (n.choose r : R) * incompleteBellPoly (n - r) k x := by
  let y : ℕ → Polynomial R := fun m ↦ Polynomial.C (x m) + if m = r then Polynomial.X else 0
  have hy_deriv : ∀ m, Polynomial.derivative (y m) = if m = r then (1 : Polynomial R) else 0 := by
    intro m
    by_cases hm : m = r
    · simp [y, hm]
    · simp [y, hm]
  have hy_eval : ∀ m, (Polynomial.evalRingHom (0 : R)) (y m) = x m := fun m ↦ by
    by_cases hm : m = r <;> simp [y, hm]
  have hderiv := congrArg (Polynomial.eval 0) (polynomial_derivative_incompleteBellPoly n k y)
  have hLHS :
      (Polynomial.derivative (incompleteBellPoly n (k + 1) y)).eval 0 =
        (incompleteBellPoly n (k + 1) y).coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  have hRHS :
      (∑ s ∈ Finset.Icc 1 (n - k),
          (n.choose s : Polynomial R) * Polynomial.derivative (y s) *
            incompleteBellPoly (n - s) k y).eval 0 =
        ∑ s ∈ Finset.Icc 1 (n - k),
          if s = r then (n.choose r : R) * incompleteBellPoly (n - r) k x else 0 := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, map_mul, hy_deriv s, map_natCast,
      map_incompleteBellPoly (Polynomial.evalRingHom (0 : R)),
      show (fun m ↦ (Polynomial.evalRingHom (0 : R)) (y m)) = x from funext hy_eval]
    by_cases hsr : s = r
    · subst hsr; simp
    · simp [hsr]
  rw [hLHS, hRHS, Finset.sum_ite_eq'] at hderiv
  rw [hderiv]
  by_cases hmem : r ∈ Finset.Icc 1 (n - k)
  · exact ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
    simp only [Finset.mem_Icc, not_and, not_le] at hmem
    by_cases hrn : r ≤ n
    · have hlt : n - r < k := by have := hmem hr; omega
      rw [incompleteBellPoly_eq_zero_of_lt hlt x, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- **Analytic chain rule for incomplete Bell polynomials.** If each coordinate function
$x_m : \mathbb{k} \to \mathbb{k}$ ($1 \le m \le n - k$) is differentiable at $t$ with derivative
$x'_m$, then $s \mapsto B_{n, k + 1}(x(s))$ has derivative
$\sum_{r = 1}^{n - k} \binom{n}{r} x'_r \, B_{n - r, k}(x(t))$ at $t$. -/
theorem hasDerivAt_incompleteBellPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜]
    {n k : ℕ} {x : ℕ → 𝕜 → 𝕜} {x' : ℕ → 𝕜} {t : 𝕜}
    (hx : ∀ m ∈ Finset.Icc 1 (n - k), HasDerivAt (x m) (x' m) t) :
    HasDerivAt (fun s ↦ incompleteBellPoly n (k + 1) (fun m ↦ x m s))
      (∑ r ∈ Finset.Icc 1 (n - k),
        (n.choose r : 𝕜) * x' r * incompleteBellPoly (n - r) k (fun m ↦ x m t)) t := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simpa using hasDerivAt_const t (0 : 𝕜)
    | succ m =>
      have hfun : (fun s ↦ incompleteBellPoly (m + 1) 1 (fun r ↦ x r s)) = x (m + 1) := by
        ext s
        exact incompleteBellPoly_one (Nat.succ_pos m) _
      have hderiv :
          (∑ r ∈ Finset.Icc 1 (m + 1 - 0),
              ((m + 1).choose r : 𝕜) * x' r *
                incompleteBellPoly (m + 1 - r) 0 (fun l ↦ x l t)) = x' (m + 1) := by
        rw [Nat.sub_zero, Finset.sum_eq_single (m + 1)]
        · simp
        · intro r hr hne
          rw [Finset.mem_Icc] at hr
          have hpos : 1 ≤ m + 1 - r := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hpos
          rw [hd, incompleteBellPoly_succ_zero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩) hmem
      rw [hfun, hderiv]
      exact hx (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
  | succ k ih =>
    by_cases hnk : n < k + 2
    · have hfun : (fun s ↦ incompleteBellPoly n (k + 2) (fun m ↦ x m s)) = fun _ ↦ 0 := by
        ext s
        exact incompleteBellPoly_eq_zero_of_lt hnk _
      have hsum :
          (∑ r ∈ Finset.Icc 1 (n - (k + 1)),
              (n.choose r : 𝕜) * x' r * incompleteBellPoly (n - r) (k + 1) (fun m ↦ x m t)) =
            0 := by
        have h0 : n - (k + 1) = 0 := by omega
        simp [h0]
      rw [hfun, hsum]
      exact hasDerivAt_const t (0 : 𝕜)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have hkm : k + 1 ≤ m := by omega
      have hfun :
          (fun s ↦ incompleteBellPoly (m + 1) (k + 2) (fun l ↦ x l s)) =
            fun s ↦ ∑ j ∈ Finset.Icc 0 (m - (k + 1)),
              (m.choose j : 𝕜) * x (j + 1) s *
                incompleteBellPoly (m - j) (k + 1) (fun l ↦ x l s) := by
        ext s
        exact incompleteBellPoly_succ_succ_Icc hkm _
      have hterm : ∀ j ∈ Finset.Icc 0 (m - (k + 1)),
          HasDerivAt
            (fun s ↦ (m.choose j : 𝕜) * x (j + 1) s *
              incompleteBellPoly (m - j) (k + 1) (fun l ↦ x l s))
            ((m.choose j : 𝕜) * x' (j + 1) *
                incompleteBellPoly (m - j) (k + 1) (fun l ↦ x l t) +
              (m.choose j : 𝕜) * x (j + 1) t *
                ∑ r ∈ Finset.Icc 1 (m - j - k),
                  ((m - j).choose r : 𝕜) * x' r *
                    incompleteBellPoly (m - j - r) k (fun l ↦ x l t)) t := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hx1 : HasDerivAt (fun s ↦ (m.choose j : 𝕜) * x (j + 1) s)
            ((m.choose j : 𝕜) * x' (j + 1)) t :=
          (hx (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩)).const_mul _
        have hx2 := ih (n := m - j) fun l hl ↦
          hx l (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, by
            have := (Finset.mem_Icc.mp hl).2; omega⟩)
        exact hx1.mul hx2
      have hsum_deriv := HasDerivAt.sum hterm
      have halg :
          (∑ j ∈ Finset.Icc 0 (m - (k + 1)),
              ((m.choose j : 𝕜) * x' (j + 1) *
                  incompleteBellPoly (m - j) (k + 1) (fun l ↦ x l t) +
                (m.choose j : 𝕜) * x (j + 1) t *
                  ∑ r ∈ Finset.Icc 1 (m - j - k),
                    ((m - j).choose r : 𝕜) * x' r *
                      incompleteBellPoly (m - j - r) k (fun l ↦ x l t))) =
            ∑ r ∈ Finset.Icc 1 (m + 1 - (k + 1)),
              ((m + 1).choose r : 𝕜) * x' r *
                incompleteBellPoly (m + 1 - r) (k + 1) (fun l ↦ x l t) := by
        let X0 : ℕ → MvPolynomial (Bool × ℕ) 𝕜 := fun l ↦ MvPolynomial.X (false, l)
        let X1 : ℕ → MvPolynomial (Bool × ℕ) 𝕜 := fun l ↦ MvPolynomial.X (true, l)
        let D : Derivation 𝕜 (MvPolynomial (Bool × ℕ) 𝕜) (MvPolynomial (Bool × ℕ) 𝕜) :=
          MvPolynomial.mkDerivation 𝕜
            (fun p ↦ if p.1 then 0 else MvPolynomial.X (true, p.2))
        have hDX0 : ∀ l, D (X0 l) = X1 l := fun l ↦ by
          simp [D, X0, X1]
        have hid : incompleteBellPoly (m + 1) (k + 2) X0 =
            ∑ j ∈ Finset.Icc 0 (m - (k + 1)),
              (m.choose j : MvPolynomial (Bool × ℕ) 𝕜) * X0 (j + 1) *
                incompleteBellPoly (m - j) (k + 1) X0 :=
          incompleteBellPoly_succ_succ_Icc hkm X0
        have hDid := congrArg D hid
        rw [derivation_incompleteBellPoly D (m + 1) (k + 1) X0, map_sum] at hDid
        simp_rw [hDX0] at hDid
        have hDidR :
            (∑ j ∈ Finset.Icc 0 (m - (k + 1)),
                D ((m.choose j : MvPolynomial (Bool × ℕ) 𝕜) * X0 (j + 1) *
                  incompleteBellPoly (m - j) (k + 1) X0)) =
              ∑ j ∈ Finset.Icc 0 (m - (k + 1)),
                ((m.choose j : MvPolynomial (Bool × ℕ) 𝕜) * X1 (j + 1) *
                    incompleteBellPoly (m - j) (k + 1) X0 +
                  (m.choose j : MvPolynomial (Bool × ℕ) 𝕜) * X0 (j + 1) *
                    ∑ r ∈ Finset.Icc 1 (m - j - k),
                      ((m - j).choose r : MvPolynomial (Bool × ℕ) 𝕜) * X1 r *
                        incompleteBellPoly (m - j - r) k X0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hm_zero : D (m.choose j : MvPolynomial (Bool × ℕ) 𝕜) = 0 := by
            rw [← map_natCast (algebraMap 𝕜 (MvPolynomial (Bool × ℕ) 𝕜)),
              Derivation.map_algebraMap]
          rw [mul_assoc, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            Derivation.leibniz, hm_zero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
            hDX0, derivation_incompleteBellPoly D (m - j) k X0]
          simp_rw [hDX0]
          ring
        rw [hDidR] at hDid
        let φ : MvPolynomial (Bool × ℕ) 𝕜 →+* 𝕜 :=
          MvPolynomial.eval (fun p ↦ if p.1 then x' p.2 else x p.2 t)
        have hev := congrArg φ hDid
        have hφ0_pt : ∀ l, φ (X0 l) = x l t := fun l ↦ by simp [φ, X0]
        have hφ1_pt : ∀ l, φ (X1 l) = x' l := fun l ↦ by simp [φ, X1]
        simp only [map_sum, map_add, map_mul, map_natCast, map_incompleteBellPoly,
          hφ0_pt, hφ1_pt] at hev
        exact hev.symm
      rw [hfun]
      convert hsum_deriv.congr_deriv halg using 1
      ext s
      simp

end Derivations

end Combinatorics

/-! ### Formal power series Faà di Bruno composition formula -/

namespace PowerSeries

/-- **Formal Faà di Bruno composition formula.** Over any commutative $\mathbb{Q}$-algebra $R$,
for every $G \in R\llbracket X \rrbracket$ and sequence $x : \mathbb{N} \to R$,
$$n!\, [X^n] G\bigl(E_x(X)\bigr) = \sum_{k = 0}^{n} k!\, ([X^k] G)\, B_{n, k}(x).$$ -/
theorem coeff_subst_expGenSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (G : R⟦X⟧) (x : ℕ → R) (n : ℕ) :
    (n.factorial : R) * coeff n (G.subst (expGenSeries x)) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : R) * coeff k G * Combinatorics.incompleteBellPoly n k x := by
  rw [coeff_subst_eq_sum_range G (constantCoeff_expGenSeries x) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_q : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn_q : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_inv : (k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk_q, map_one]
  have hn_inv : (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hn_q, map_one]
  have hbell := coeff_inv_factorial_smul_expGenSeries_pow n k x
  rw [coeff_smul, smul_eq_mul] at hbell
  rw [smul_eq_mul]
  calc
    (n.factorial : R) * (coeff k G * coeff n ((expGenSeries x) ^ k))
      = (n.factorial : R) * (coeff k G *
          ((k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            coeff n ((expGenSeries x) ^ k))) := by rw [hk_inv, one_mul]
    _ = (k.factorial : R) * coeff k G * ((n.factorial : R) *
          (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * coeff n ((expGenSeries x) ^ k))) := by ring
    _ = (k.factorial : R) * coeff k G * ((n.factorial : R) *
          (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.incompleteBellPoly n k x)) := by
          rw [hbell]
    _ = (k.factorial : R) * coeff k G * Combinatorics.incompleteBellPoly n k x := by
          rw [← mul_assoc (n.factorial : R), hn_inv, one_mul]

end PowerSeries

/-! ### Analytic Faà di Bruno iterated-derivative formulas -/

namespace Calculus

section IteratedDerivBell

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜]
  {g f : 𝕜 → 𝕜} {s t : Set 𝕜} {x : 𝕜} {n : ℕ∞ω} {i : ℕ}

/-- **Faà di Bruno's formula on a domain in terms of incomplete Bell polynomials.** -/
theorem iteratedDerivWithin_comp_eq_sum_incompleteBellPoly
    (hg : ContDiffWithinAt 𝕜 n g t (f x)) (hf : ContDiffWithinAt 𝕜 n f s x)
    (ht : UniqueDiffOn 𝕜 t) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) (hst : Set.MapsTo f s t)
    (hi : i ≤ n) :
    iteratedDerivWithin i (g ∘ f) s x =
      ∑ k ∈ Finset.range (i + 1),
        iteratedDerivWithin k g t (f x) *
          Combinatorics.incompleteBellPoly i k (fun m ↦ iteratedDerivWithin m f s x) := by
  classical
  rw [iteratedDerivWithin_comp_eq_sum_orderedFinpartition hg hf ht hs hx hst hi]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (i + 1))
    (g := fun c : OrderedFinpartition i ↦ c.length)
    (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_eq_sum_orderedFinpartition, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hlen : c.length = k := (Finset.mem_filter.mp hc).2
  rw [show iteratedDerivWithin c.length g t (f x) = iteratedDerivWithin k g t (f x) by
    rw [hlen]]

/-- Positive-order `Finset.Icc 1 i` variant of
`Calculus.iteratedDerivWithin_comp_eq_sum_incompleteBellPoly`. -/
theorem iteratedDerivWithin_comp_eq_sum_incompleteBellPoly_Icc
    (hg : ContDiffWithinAt 𝕜 n g t (f x)) (hf : ContDiffWithinAt 𝕜 n f s x)
    (ht : UniqueDiffOn 𝕜 t) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) (hst : Set.MapsTo f s t)
    (hi : i ≤ n) (hi1 : 1 ≤ i) :
    iteratedDerivWithin i (g ∘ f) s x =
      ∑ k ∈ Finset.Icc 1 i,
        iteratedDerivWithin k g t (f x) *
          Combinatorics.incompleteBellPoly i k (fun m ↦ iteratedDerivWithin m f s x) := by
  rw [iteratedDerivWithin_comp_eq_sum_incompleteBellPoly hg hf ht hs hx hst hi]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)),
    Combinatorics.incompleteBellPoly_succ_zero, mul_zero, zero_add,
    show Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) by ext; simp]

/-- **Faà di Bruno's formula in terms of incomplete Bell polynomials:**
$(g \circ f)^{(i)}(x) = \sum_{k = 0}^{i} g^{(k)}(f(x)) \,
B_{i, k}\bigl(f'(x), f''(x), \dots, f^{(i)}(x)\bigr)$. -/
theorem iteratedDeriv_comp_eq_sum_incompleteBellPoly
    (hg : ContDiffAt 𝕜 n g (f x)) (hf : ContDiffAt 𝕜 n f x) (hi : i ≤ n) :
    iteratedDeriv i (g ∘ f) x =
      ∑ k ∈ Finset.range (i + 1),
        iteratedDeriv k g (f x) *
          Combinatorics.incompleteBellPoly i k (fun m ↦ iteratedDeriv m f x) := by
  simp only [← iteratedDerivWithin_univ]
  exact iteratedDerivWithin_comp_eq_sum_incompleteBellPoly hg hf uniqueDiffOn_univ
    uniqueDiffOn_univ (Set.mem_univ x) (Set.mapsTo_univ f _) hi

/-- Positive-order `Finset.Icc 1 i` variant of
`Calculus.iteratedDeriv_comp_eq_sum_incompleteBellPoly`. -/
theorem iteratedDeriv_comp_eq_sum_incompleteBellPoly_Icc
    (hg : ContDiffAt 𝕜 n g (f x)) (hf : ContDiffAt 𝕜 n f x) (hi : i ≤ n) (hi1 : 1 ≤ i) :
    iteratedDeriv i (g ∘ f) x =
      ∑ k ∈ Finset.Icc 1 i,
        iteratedDeriv k g (f x) *
          Combinatorics.incompleteBellPoly i k (fun m ↦ iteratedDeriv m f x) := by
  simp only [← iteratedDerivWithin_univ]
  exact iteratedDerivWithin_comp_eq_sum_incompleteBellPoly_Icc hg hf uniqueDiffOn_univ
    uniqueDiffOn_univ (Set.mem_univ x) (Set.mapsTo_univ f _) hi hi1

end IteratedDerivBell

end Calculus

/-! ### Non-vacuity and separation witness -/

namespace Combinatorics

open scoped ContDiff

private lemma iteratedDeriv_exp_add_sq_three :
    iteratedDeriv 3 (Real.exp ∘ (fun t : ℝ ↦ t ^ 2 + t)) 0 = 7 := by
  have hg : ContDiffAt ℝ (3 : ℕ∞ω) Real.exp ((fun t : ℝ ↦ t ^ 2 + t) 0) :=
    Real.contDiff_exp.contDiffAt.of_le le_top
  have hf : ContDiffAt ℝ (3 : ℕ∞ω) (fun t : ℝ ↦ t ^ 2 + t) 0 := by fun_prop
  rw [Calculus.iteratedDeriv_comp_eq_sum_incompleteBellPoly_Icc (g := Real.exp)
    (f := fun t : ℝ ↦ t ^ 2 + t) (x := (0 : ℝ)) hg hf le_rfl (by decide)]
  have hexp : ∀ k, iteratedDeriv k Real.exp (0 ^ 2 + 0) = 1 := fun k ↦ by
    rw [show (0 : ℝ) ^ 2 + 0 = 0 by norm_num]
    simpa using congrFun (iteratedDeriv_exp_const_mul k 1) 0
  have hf1 : iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2 + t) 0 = 1 := by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t) (2 * (0 : ℝ) + 1) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
    exact hd.deriv.trans (by norm_num)
  have hf2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 + t) 0 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv : deriv (fun t : ℝ ↦ t ^ 2 + t) = fun t : ℝ ↦ 2 * t + 1 := by
      ext t
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * t + 1) t := by
        simpa using (hasDerivAt_pow 2 t).fun_add (hasDerivAt_id t)
      exact hd.deriv
    rw [hderiv]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).add_const 1
    exact hd2.deriv
  have hf3 : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2 + t) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv : deriv (fun t : ℝ ↦ t ^ 2 + t) = fun t : ℝ ↦ 2 * t + 1 := by
      ext t
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * t + 1) t := by
        simpa using (hasDerivAt_pow 2 t).fun_add (hasDerivAt_id t)
      exact hd.deriv
    have hderiv2 : deriv (fun t : ℝ ↦ 2 * t + 1) = fun _ : ℝ ↦ 2 := by
      ext t
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
      exact hd.deriv
    rw [hderiv, hderiv2]
    simp
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hexp 1, hexp 2, hexp 3, incompleteBellPoly_three_one, incompleteBellPoly_three_two,
    incompleteBellPoly_three_three, hf1, hf2, hf3]
  norm_num

-- Non-vacuity witness combining:
-- 1. the multivariate polynomial partial derivative identity for `B_{4, 2}(X)`,
-- 2. vanishing of $B_{3, 2}$ and $2$-associated Stirling agreement
--    $B_{4, 2}(0, 1, 1, \dots) = S_2(4, 2) = 3$ when $x_1 = 0$, and
-- 3. the smooth real Faà di Bruno composition derivative $(\exp(t^2 + t))'''(0) = 7$.
example :
    MvPolynomial.pderiv 2
        (incompleteBellPoly 4 2 (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)) =
      6 * MvPolynomial.X 2 ∧
      incompleteBellPoly 3 2 (fun m ↦ if m ≤ 1 then (0 : ℚ) else (m : ℚ)) = 0 ∧
      incompleteBellPoly 4 2 (fun m ↦ if m ≤ 1 then (0 : ℚ) else (1 : ℚ)) =
        (Nat.stirlingSecondAssoc2 4 2 : ℚ) ∧
      incompleteBellPoly 4 2 (fun m ↦ if m ≤ 1 then (0 : ℚ) else (1 : ℚ)) = 3 ∧
      iteratedDeriv 3 (Real.exp ∘ (fun t : ℝ ↦ t ^ 2 + t)) 0 = 7 := by
  refine ⟨?_, ?_, incompleteBellPoly_zero_first_eq_stirlingSecondAssoc2 4 2, ?_,
    iteratedDeriv_exp_add_sq_three⟩
  · rw [mvPolynomial_pderiv_X_incompleteBellPoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ 2) h),
      show (4 - 2 : ℕ) = 2 by decide, incompleteBellPoly_two_one,
      show (Nat.choose 4 2 : MvPolynomial ℕ ℚ) = 6 by norm_num [Nat.choose]]
  · exact incompleteBellPoly_eq_zero_of_first_eq_zero (by norm_num) (by decide)
  · rw [incompleteBellPoly_zero_first_eq_stirlingSecondAssoc2]
    decide

end Combinatorics
