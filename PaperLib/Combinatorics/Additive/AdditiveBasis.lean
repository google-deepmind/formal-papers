module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Additive Bases of Vector Spaces over Prime Fields (Alon–Linial–Meshulam Theorem)

This module develops multiset additive bases in commutative additive monoids, the
Alon–Linial–Meshulam additive basis number $f(p, d)$ for vector spaces over prime fields
$\mathbb{F}_p$, and a complete proof under standard Lean axioms of the Alon–Linial–Meshulam
(1991) logarithmic upper bound via polynomial reduction modulo $X_i^p - X_i$ and iterated
finite-difference degree drop:

1. **Multiset additive bases (`Additive.IsAdditiveBasis`)**: a multiset `B : Multiset M` in an
   `AddCommMonoid M` is an additive basis if every `x : M` equals `S.sum` for some submultiset
   `S ≤ B`. Includes monotonicity, `AddEquiv` invariance, characterization for `Fintype`-indexed
   families, and the fact that every linear basis over `ZMod 2` is an additive basis.
2. **Alon–Linial–Meshulam additive basis number (`Additive.HasAdditiveBasisProperty`,
   `Additive.additiveBasisNum`)**: `additiveBasisNum p d` is the least positive integer `m` such
   that the multiset union of any `m` linear bases of `Fin d → ZMod p` is an additive basis, with
   monotonicity in `m` and `d`, transfer to arbitrary `d`-dimensional vector spaces over `ZMod p`,
   exact evaluation `additiveBasisNum 2 d = 1`, and the sharp lower bound
   `p - 1 ≤ additiveBasisNum p d` for `1 ≤ d`.
3. **Polynomial reduction, finite differences, and degree drop (`Additive.reducePoly`,
   `Additive.polyDiff`, `Additive.almStep`, `Additive.exists_poly_degree_drop`)**:
   monomial-exponent reduction modulo $X_i^p - X_i$, multivariate forward-difference operators
   $\Delta_I$, degree-preserving linear substitutions (via `MvPolynomial.linearSubst`), and the
   key degree-drop step showing that removing one basis reduces the total degree of a vanishing
   polynomial from $k$ to at most `almStep p k = k - (k + p - 2) / (p - 1)`.
4. **Alon–Linial–Meshulam theorem and concrete witnesses (`Additive.additiveBasisNum_le_alm_nat`,
   `Additive.additiveBasisNum_le_alm_real`, `Additive.additiveBasisNum_three_one`,
   `Additive.additiveBasisNum_two_three`)**: iterating `almStep p` from `(p - 1) * d` to `0` yields
   `additiveBasisNum p d ≤ ⌊(p - 1) log d⌋ + (p - 1)` for every prime `p` and `1 ≤ d`, together
   with concrete exact values and sharpness witnesses.

## Main declarations

* `Additive.IsAdditiveBasis`, `Additive.isAdditiveBasis_def`, `Additive.isAdditiveBasis_iff`,
  `Additive.IsAdditiveBasis.mono`, `Additive.isAdditiveBasis_map_addEquiv_iff`,
  `Additive.isAdditiveBasis_univ_map_iff`, `Additive.isAdditiveBasis_basis_zmod_two`: multiset
  additive bases and `ZMod 2` linear bases.
* `Additive.HasAdditiveBasisProperty`, `Additive.hasAdditiveBasisProperty_def`,
  `Additive.hasAdditiveBasisProperty_iff`, `Additive.HasAdditiveBasisProperty.mono`,
  `Additive.additiveBasisNum`, `Additive.additiveBasisNum_def`, `Additive.additiveBasisNum_pos`,
  `Additive.hasAdditiveBasisProperty_additiveBasisNum`, `Additive.additiveBasisNum_le`,
  `Additive.isAdditiveBasis_of_basis_family`, `Additive.additiveBasisNum_mono`,
  `Additive.additiveBasisNum_two`, `Additive.pred_le_additiveBasisNum`: the additive basis number
  $f(p, d)$ and its basic properties.
* `Additive.reduceExp`, `Additive.reducePoly`, `Additive.polyDiff`, `Additive.almStep`,
  `Additive.exists_poly_degree_drop`: polynomial reduction, finite differences, and the ALM
  degree-drop lemma.
* `Additive.additiveBasisNum_le_alm_nat`, `Additive.additiveBasisNum_le_alm_real`: the
  Alon–Linial–Meshulam (1991) theorem.
* `Additive.additiveBasisNum_three_one`, `Additive.additiveBasisNum_two_three`,
  `Additive.not_hasAdditiveBasisProperty_three_one_one`: concrete exact values and sharpness
  witnesses.

## References

* Micha Christoph, Charlotte Knierim, Anders Martinsson, Raphael Steiner, *Improved bounds for
  zero-sum cycles in $\mathbb{Z}_p^d$*, arXiv:2407.07644 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive

/-! ### 1. Multiset additive bases -/

section MultisetBasis

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- A multiset `B : Multiset M` in an additive commutative monoid is an additive basis if every
element `x : M` can be represented as the sum of some submultiset `S ≤ B`. -/
def IsAdditiveBasis (B : Multiset M) : Prop :=
  ∀ x : M, ∃ S : Multiset M, S ≤ B ∧ S.sum = x

/-- Definitional unfolding of `Additive.IsAdditiveBasis`. -/
lemma isAdditiveBasis_def (B : Multiset M) :
    IsAdditiveBasis B = (∀ x : M, ∃ S : Multiset M, S ≤ B ∧ S.sum = x) := rfl

@[simp, grind =]
lemma isAdditiveBasis_iff (B : Multiset M) :
    IsAdditiveBasis B ↔ ∀ x : M, ∃ S : Multiset M, S ≤ B ∧ S.sum = x := Iff.rfl

/-- Any super-multiset of an additive basis is an additive basis. -/
lemma IsAdditiveBasis.mono {B₁ B₂ : Multiset M} (h : B₁ ≤ B₂) (hB : IsAdditiveBasis B₁) :
    IsAdditiveBasis B₂ := fun x ↦
  let ⟨S, hS, hsum⟩ := hB x
  ⟨S, hS.trans h, hsum⟩

/-- Every submultiset of a mapped multiset `m.map f` is the image of some submultiset of `m`. -/
private lemma exists_le_map_eq {α β : Type*} (f : α → β) :
    ∀ (m : Multiset α) {S : Multiset β}, S ≤ m.map f → ∃ t : Multiset α, t ≤ m ∧ t.map f = S := by
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro S hS
    rw [Multiset.map_zero, Multiset.le_zero] at hS
    exact ⟨0, le_rfl, by simp [hS]⟩
  | cons a s ih =>
    intro S hS
    classical
    rw [Multiset.map_cons] at hS
    by_cases ha : f a ∈ S
    · have hcons : f a ::ₘ S.erase (f a) = S := Multiset.cons_erase ha
      rw [← hcons, Multiset.cons_le_cons_iff] at hS
      obtain ⟨t, ht, hmap⟩ := ih hS
      exact ⟨a ::ₘ t, Multiset.cons_le_cons a ht, by rw [Multiset.map_cons, hmap, hcons]⟩
    · have hle : S ≤ s.map f := by
        rw [Multiset.le_iff_count] at hS ⊢
        intro y
        by_cases hy : y = f a
        · subst hy
          rw [Multiset.count_eq_zero.mpr ha]
          exact Nat.zero_le _
        · simpa [Multiset.count_cons_of_ne hy] using hS y
      obtain ⟨t, ht, hmap⟩ := ih hle
      exact ⟨t, ht.trans (Multiset.le_cons_self s a), hmap⟩

/-- `Additive.IsAdditiveBasis` is invariant under additive equivalences. -/
lemma isAdditiveBasis_map_addEquiv_iff (e : M ≃+ N) {B : Multiset M} :
    IsAdditiveBasis (B.map e) ↔ IsAdditiveBasis B := by
  constructor
  · intro h x
    obtain ⟨S, hS, hsum⟩ := h (e x)
    obtain ⟨T, hT, rfl⟩ := exists_le_map_eq e B hS
    refine ⟨T, hT, e.injective ?_⟩
    rw [← hsum, map_multiset_sum]
  · intro h y
    obtain ⟨S, hS, hsum⟩ := h (e.symm y)
    refine ⟨S.map e, Multiset.map_le_map hS, ?_⟩
    rw [← map_multiset_sum, hsum, e.apply_symm_apply]

/-- Characterization of `Additive.IsAdditiveBasis` for a `Fintype`-indexed family. -/
lemma isAdditiveBasis_univ_map_iff {ι : Type*} [Fintype ι] (v : ι → M) :
    IsAdditiveBasis (Finset.univ.val.map v) ↔ ∀ x : M, ∃ s : Finset ι, ∑ i ∈ s, v i = x := by
  constructor
  · intro h x
    obtain ⟨S, hS, hsum⟩ := h x
    obtain ⟨t, ht, rfl⟩ := exists_le_map_eq v Finset.univ.val hS
    refine ⟨⟨t, Multiset.nodup_of_le ht Finset.univ.nodup⟩, ?_⟩
    exact hsum
  · intro h x
    obtain ⟨s, hsum⟩ := h x
    refine ⟨s.val.map v, Multiset.map_le_map ?_, hsum⟩
    exact Finset.val_le_iff.mpr (Finset.subset_univ s)

/-- Every multiset in a subsingleton additive monoid is an additive basis. -/
lemma isAdditiveBasis_of_subsingleton [Subsingleton M] (B : Multiset M) :
    IsAdditiveBasis B := fun x ↦
  ⟨0, Multiset.zero_le B, Subsingleton.elim _ x⟩

/-- Every finite linear basis of a vector space over `ZMod 2` is an additive basis. -/
theorem isAdditiveBasis_basis_zmod_two {ι V : Type*} [Fintype ι] [AddCommMonoid V]
    [Module (ZMod 2) V] (b : Module.Basis ι (ZMod 2) V) :
    IsAdditiveBasis (Finset.univ.val.map b) := by
  classical
  rw [isAdditiveBasis_univ_map_iff]
  intro x
  refine ⟨Finset.univ.filter fun i ↦ b.equivFun x i = 1, ?_⟩
  rw [Finset.sum_filter]
  conv_rhs => rw [← b.sum_equivFun x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h01 : b.equivFun x i = 0 ∨ b.equivFun x i = 1 := by
    generalize b.equivFun x i = c
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h01 with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte, zero_smul]
  · simp only [h1, ↓reduceIte, one_smul]

end MultisetBasis

/-! ### 2. The Alon–Linial–Meshulam additive basis number -/

section BasisNumber

/-- `HasAdditiveBasisProperty p d m` asserts that the multiset union of any `m` linear bases of
`Fin d → ZMod p` forms an additive basis of `Fin d → ZMod p`. -/
def HasAdditiveBasisProperty (p d m : ℕ) : Prop :=
  ∀ (B : Fin m → Module.Basis (Fin d) (ZMod p) (Fin d → ZMod p)),
    IsAdditiveBasis (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i))

/-- Definitional unfolding of `Additive.HasAdditiveBasisProperty`. -/
lemma hasAdditiveBasisProperty_def (p d m : ℕ) :
    HasAdditiveBasisProperty p d m =
      (∀ (B : Fin m → Module.Basis (Fin d) (ZMod p) (Fin d → ZMod p)),
        IsAdditiveBasis (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i))) := rfl

private lemma univ_val_bind_map_eq {m d : ℕ} {M : Type*} (f : Fin m → Fin d → M) :
    (Finset.univ.val.bind fun i : Fin m ↦ Finset.univ.val.map (f i)) =
      (Finset.univ : Finset (Fin m × Fin d)).val.map (fun j ↦ f j.1 j.2) := by
  have hprod : (Finset.univ : Finset (Fin m × Fin d)).val =
      Finset.univ.val.bind fun i : Fin m ↦ Finset.univ.val.map (Prod.mk i) := by
    rw [← Finset.univ_product_univ]
    rfl
  rw [hprod, Multiset.map_bind]
  congr 1
  ext i
  rw [Multiset.map_map]
  rfl

/-- Subset-sum characterization of `Additive.HasAdditiveBasisProperty`. -/
@[simp, grind =]
lemma hasAdditiveBasisProperty_iff (p d m : ℕ) :
    HasAdditiveBasisProperty p d m ↔
      ∀ (B : Fin m → Module.Basis (Fin d) (ZMod p) (Fin d → ZMod p)) (x : Fin d → ZMod p),
        ∃ s : Finset (Fin m × Fin d), ∑ j ∈ s, B j.1 j.2 = x := by
  rw [hasAdditiveBasisProperty_def]
  refine forall_congr' fun B ↦ ?_
  rw [univ_val_bind_map_eq (fun i j ↦ B i j), isAdditiveBasis_univ_map_iff]

/-- Adding more bases preserves `Additive.HasAdditiveBasisProperty`. -/
lemma HasAdditiveBasisProperty.mono {p d m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (hm : HasAdditiveBasisProperty p d m₁) : HasAdditiveBasisProperty p d m₂ := by
  rw [hasAdditiveBasisProperty_iff] at hm ⊢
  intro B x
  obtain ⟨s, hs⟩ := hm (fun i ↦ B (Fin.castLE h i)) x
  let emb : Fin m₁ × Fin d ↪ Fin m₂ × Fin d :=
    ⟨Prod.map (Fin.castLE h) id,
      Function.Injective.prodMap (Fin.castLE_injective h) Function.injective_id⟩
  refine ⟨s.map emb, ?_⟩
  rw [Finset.sum_map]
  exact hs

/-- Every `m` bases of the zero-dimensional space `Fin 0 → ZMod p` form an additive basis. -/
lemma hasAdditiveBasisProperty_zero_dim (p m : ℕ) : HasAdditiveBasisProperty p 0 m :=
  fun _ ↦ isAdditiveBasis_of_subsingleton _

/-- Over `ZMod 2`, a single basis always forms an additive basis. -/
lemma hasAdditiveBasisProperty_two (d : ℕ) : HasAdditiveBasisProperty 2 d 1 := by
  rw [hasAdditiveBasisProperty_iff]
  intro B x
  have h0 := (isAdditiveBasis_univ_map_iff (B 0)).mp (isAdditiveBasis_basis_zmod_two (B 0)) x
  obtain ⟨s, hs⟩ := h0
  let emb : Fin d ↪ Fin 1 × Fin d := ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  refine ⟨s.map emb, ?_⟩
  rw [Finset.sum_map]
  exact hs

/-- `HasAdditiveBasisProperty p d m` is downward closed in the dimension `d`. -/
lemma HasAdditiveBasisProperty.of_le_dim {p d₁ d₂ m : ℕ} (h : d₁ ≤ d₂)
    (hd₂ : HasAdditiveBasisProperty p d₂ m) : HasAdditiveBasisProperty p d₁ m := by
  classical
  rw [hasAdditiveBasisProperty_iff] at hd₂ ⊢
  intro B x
  let eIdx : Fin d₁ ⊕ Fin (d₂ - d₁) ≃ Fin d₂ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let eVec : ((Fin d₁ → ZMod p) × (Fin (d₂ - d₁) → ZMod p)) ≃ₗ[ZMod p] (Fin d₂ → ZMod p) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin d₁) (Fin (d₂ - d₁)) (ZMod p) (ZMod p)).symm.trans
      (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) eIdx.symm)
  let B' : Fin m → Module.Basis (Fin d₂) (ZMod p) (Fin d₂ → ZMod p) := fun i ↦
    ((B i).prod (Pi.basisFun (ZMod p) (Fin (d₂ - d₁)))).reindex eIdx |>.map eVec
  obtain ⟨s, hs⟩ := hd₂ B' (eVec (x, 0))
  have hs_prod : ∑ k ∈ s, eVec.symm (B' k.1 k.2) = (x, 0) := by
    rw [← map_sum, hs, eVec.symm_apply_apply]
  have hfst : ∑ k ∈ s, (eVec.symm (B' k.1 k.2)).1 = x := by
    have := congrArg Prod.fst hs_prod
    simpa [Prod.fst_sum] using this
  let s₁ : Finset (Fin m × Fin d₁) :=
    Finset.univ.filter fun p ↦ (p.1, eIdx (Sum.inl p.2)) ∈ s
  refine ⟨s₁, ?_⟩
  rw [← hfst]
  have hterm : ∀ k : Fin m × Fin d₂,
      (eVec.symm (B' k.1 k.2)).1 =
        match eIdx.symm k.2 with
        | Sum.inl j₁ => B k.1 j₁
        | Sum.inr _ => 0 := fun k ↦ by
    dsimp only [B']
    rw [Module.Basis.map_apply, eVec.symm_apply_apply, Module.Basis.reindex_apply]
    cases hj : eIdx.symm k.2 with
    | inl j₁ => simp [Module.Basis.prod_apply]
    | inr j₂ => simp [Module.Basis.prod_apply]
  have hsum_eq :
      ∑ k ∈ s, (eVec.symm (B' k.1 k.2)).1 =
        ∑ k ∈ s.filter (fun k ↦ (eIdx.symm k.2).isLeft), (eVec.symm (B' k.1 k.2)).1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    rw [hterm]
    cases hj : eIdx.symm k.2 with
    | inl j₁ => exfalso; exact hk (Finset.mem_filter.mpr ⟨‹k ∈ s›, by simp [hj]⟩)
    | inr j₂ => rfl
  rw [hsum_eq]
  refine Finset.sum_bij (fun p _ ↦ (p.1, eIdx (Sum.inl p.2))) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.2, by simp⟩
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := Sum.inl.inj (eIdx.injective (congrArg Prod.snd heq))
    exact Prod.ext h1 h2
  · intro k hk
    rw [Finset.mem_filter] at hk
    cases hj : eIdx.symm k.2 with
    | inl j₁ =>
      refine ⟨(k.1, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have : eIdx (Sum.inl j₁) = k.2 := by rw [← hj, eIdx.apply_symm_apply]
        rw [this]; exact hk.1
      · exact Prod.ext rfl (by rw [← hj, eIdx.apply_symm_apply])
    | inr j₂ =>
      simp [hj] at hk
  · intro p _
    rw [hterm]
    simp

/-- The **Alon–Linial–Meshulam additive basis number** $f(p, d)$: the least positive integer `m`
such that the multiset union of any `m` linear bases of `Fin d → ZMod p` is an additive basis. -/
noncomputable def additiveBasisNum (p d : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ HasAdditiveBasisProperty p d m}

/-- Definitional unfolding of `Additive.additiveBasisNum`. -/
lemma additiveBasisNum_def (p d : ℕ) :
    additiveBasisNum p d = sInf {m : ℕ | 0 < m ∧ HasAdditiveBasisProperty p d m} := rfl

/-- Any positive `m` satisfying `HasAdditiveBasisProperty p d m` bounds `additiveBasisNum p d`
from above. -/
lemma additiveBasisNum_le {p d m : ℕ} (hm : 0 < m) (h : HasAdditiveBasisProperty p d m) :
    additiveBasisNum p d ≤ m :=
  Nat.sInf_le ⟨hm, h⟩

/-- Exact value over `ZMod 2`: `additiveBasisNum 2 d = 1` for every dimension `d`. -/
theorem additiveBasisNum_two (d : ℕ) : additiveBasisNum 2 d = 1 := by
  have hle : additiveBasisNum 2 d ≤ 1 :=
    additiveBasisNum_le Nat.one_pos (hasAdditiveBasisProperty_two d)
  have hne : {m : ℕ | 0 < m ∧ HasAdditiveBasisProperty 2 d m}.Nonempty :=
    ⟨1, Nat.one_pos, hasAdditiveBasisProperty_two d⟩
  have hpos : 0 < additiveBasisNum 2 d := (Nat.sInf_mem hne).1
  omega

/-- In dimension `0`, `additiveBasisNum p 0 = 1` for every `p`. -/
theorem additiveBasisNum_zero_dim (p : ℕ) : additiveBasisNum p 0 = 1 := by
  have hle : additiveBasisNum p 0 ≤ 1 :=
    additiveBasisNum_le Nat.one_pos (hasAdditiveBasisProperty_zero_dim p 1)
  have hne : {m : ℕ | 0 < m ∧ HasAdditiveBasisProperty p 0 m}.Nonempty :=
    ⟨1, Nat.one_pos, hasAdditiveBasisProperty_zero_dim p 1⟩
  have hpos : 0 < additiveBasisNum p 0 := (Nat.sInf_mem hne).1
  omega

end BasisNumber

/-! ### 3. Polynomial reduction, finite differences, and degree drop -/

section PolynomialMethod

open MvPolynomial

/-- Exponent reduction modulo `X ^ p - X`: sends `0 ↦ 0` and positive `e` to
`1 + (e - 1) % (p - 1)`. -/
def reduceExp (p e : ℕ) : ℕ :=
  if e = 0 then 0 else 1 + (e - 1) % (p - 1)

/-- Definitional unfolding of `Additive.reduceExp`. -/
lemma reduceExp_def (p e : ℕ) :
    reduceExp p e = if e = 0 then 0 else 1 + (e - 1) % (p - 1) := rfl

@[simp, grind =]
lemma reduceExp_zero (p : ℕ) : reduceExp p 0 = 0 := rfl

/-- Exponent reduction never increases an exponent. -/
lemma reduceExp_le (p e : ℕ) : reduceExp p e ≤ e := by
  rw [reduceExp_def]
  split_ifs with h
  · exact Nat.zero_le e
  · have hmod : (e - 1) % (p - 1) ≤ e - 1 := Nat.mod_le _ _
    omega

/-- For `2 ≤ p`, every reduced exponent is at most `p - 1`. -/
lemma reduceExp_le_pred {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : reduceExp p e ≤ p - 1 := by
  rw [reduceExp_def]
  split_ifs with h
  · exact Nat.zero_le _
  · have hmod : (e - 1) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    omega

/-- In `ZMod p` for prime `p`, raising to the reduced exponent agrees with raising to `e`. -/
lemma pow_reduceExp_eq {p : ℕ} [Fact p.Prime] (a : ZMod p) (e : ℕ) :
    a ^ reduceExp p e = a ^ e := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [reduceExp_def]
  split_ifs with he
  · simp [he]
  · by_cases ha : a = 0
    · subst ha
      rw [zero_pow (by omega), zero_pow he]
    · have hdiv : e = 1 + (e - 1) % (p - 1) + (p - 1) * ((e - 1) / (p - 1)) := by
        have hdm := Nat.mod_add_div (e - 1) (p - 1)
        omega
      conv_rhs =>
        rw [hdiv, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, mul_one]

/-- Polynomial reduction modulo the Frobenius ideal `(X_i ^ p - X_i)`: replaces every monomial
exponent coordinatewise by `Additive.reduceExp p`. -/
noncomputable def reducePoly {σ : Type*} (p : ℕ) (P : MvPolynomial σ (ZMod p)) :
    MvPolynomial σ (ZMod p) :=
  ∑ s ∈ P.support, monomial (s.mapRange (reduceExp p) (reduceExp_zero p)) (P.coeff s)

/-- Definitional unfolding of `Additive.reducePoly`. -/
lemma reducePoly_def {σ : Type*} (p : ℕ) (P : MvPolynomial σ (ZMod p)) :
    reducePoly p P =
      ∑ s ∈ P.support, monomial (s.mapRange (reduceExp p) (reduceExp_zero p)) (P.coeff s) := rfl

/-- Reduction modulo `X_i ^ p - X_i` preserves evaluation at every point of `σ → ZMod p`. -/
@[simp, grind =]
lemma eval_reducePoly {σ : Type*} {p : ℕ} [Fact p.Prime] (x : σ → ZMod p)
    (P : MvPolynomial σ (ZMod p)) :
    eval x (reducePoly p P) = eval x P := by
  rw [reducePoly_def, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  have hsub : (s.mapRange (reduceExp p) (reduceExp_zero p)).support ⊆ s.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h0
    rw [Finsupp.mapRange_apply, h0, reduceExp_zero] at hi
    exact hi rfl
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ ↦ pow_zero _)]
  change ∏ i ∈ s.support, x i ^ (s.mapRange (reduceExp p) (reduceExp_zero p) i) =
    ∏ i ∈ s.support, x i ^ s i
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.mapRange_apply, pow_reduceExp_eq]

/-- Every individual variable degree of `Additive.reducePoly p P` is at most `p - 1`. -/
lemma degreeOf_reducePoly_le {σ : Type*} {p : ℕ} [Fact p.Prime] (P : MvPolynomial σ (ZMod p))
    (i : σ) : (reducePoly p P).degreeOf i ≤ p - 1 := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [reducePoly_def]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  have hm_eq : m = s.mapRange (reduceExp p) (reduceExp_zero p) :=
    Finset.mem_singleton.mp (support_monomial_subset hm)
  rw [hm_eq, Finsupp.mapRange_apply]
  exact reduceExp_le_pred hp (s i)

/-- Reduction modulo `X_i ^ p - X_i` does not increase `MvPolynomial.totalDegree`. -/
lemma totalDegree_reducePoly_le {σ : Type*} (p : ℕ) (P : MvPolynomial σ (ZMod p)) :
    (reducePoly p P).totalDegree ≤ P.totalDegree := by
  rw [reducePoly_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have hsub : (s.mapRange (reduceExp p) (reduceExp_zero p)).support ⊆ s.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h0
    rw [Finsupp.mapRange_apply, h0, reduceExp_zero] at hi
    exact hi rfl
  have hsum_le :
      (s.mapRange (reduceExp p) (reduceExp_zero p)).sum (fun _ e ↦ e) ≤ s.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl), Finsupp.sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Finsupp.mapRange_apply]; exact reduceExp_le p (s i)
  exact hsum_le.trans (le_totalDegree hs)

/-- Single-variable forward-difference operator `Δ_i P = P(X + e_i) - P(X)`. -/
private noncomputable def polyDiffVar {σ R : Type*} [CommRing R] [DecidableEq σ] (i : σ)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  aeval (fun j ↦ if j = i then X i + 1 else X j) P - P

/-- Multivariate forward-difference operator $\Delta_I P = \sum_{J \subseteq I}
(-1)^{|I \setminus J|} P(X + \mathbf{1}_J)$ on `MvPolynomial σ R`. -/
noncomputable def polyDiff {σ R : Type*} [CommRing R] (I : Finset σ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  by classical
  exact ∑ J ∈ I.powerset,
    C ((-1 : R) ^ #(I \ J)) * aeval (fun j ↦ if j ∈ J then X j + 1 else X j) P

/-- Definitional unfolding of `Additive.polyDiff`. -/
lemma polyDiff_def {σ R : Type*} [CommRing R] [DecidableEq σ] (I : Finset σ)
    (P : MvPolynomial σ R) :
    polyDiff I P =
      ∑ J ∈ I.powerset,
        C ((-1 : R) ^ #(I \ J)) * aeval (fun j ↦ if j ∈ J then X j + 1 else X j) P := by
  unfold polyDiff
  convert rfl

/-- Evaluation formula for `Additive.polyDiff`:
`(Δ_I P)(x) = ∑_{J ⊆ I} (-1)^{|I \ J|} P(x + 1_J)`. -/
lemma eval_polyDiff {σ R : Type*} [CommRing R] [DecidableEq σ] (I : Finset σ)
    (P : MvPolynomial σ R) (x : σ → R) :
    eval x (polyDiff I P) =
      ∑ J ∈ I.powerset,
        (-1 : R) ^ #(I \ J) * eval (fun j ↦ if j ∈ J then x j + 1 else x j) P := by
  rw [polyDiff_def, map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [map_mul, eval_C]
  congr 1
  change eval₂Hom (RingHom.id R) x (aeval _ P) = eval₂Hom (RingHom.id R) _ P
  rw [map_aeval]
  congr 2
  · ext r; simp
  · funext j; split_ifs <;> simp

@[simp]
lemma polyDiff_empty {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    polyDiff (∅ : Finset σ) P = P := by
  classical
  rw [polyDiff_def]
  simp [aeval_X_left]

lemma polyDiff_sum {σ R ι : Type*} [CommRing R] (I : Finset σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    polyDiff I (∑ a ∈ s, f a) = ∑ a ∈ s, polyDiff I (f a) := by
  classical
  simp only [polyDiff_def, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private lemma polyDiff_insert {σ R : Type*} [CommRing R] [DecidableEq σ] {i : σ} {I : Finset σ}
    (hi : i ∉ I) (P : MvPolynomial σ R) :
    polyDiff (insert i I) P = polyDiff I (polyDiffVar i P) := by
  rw [polyDiff_def, polyDiff_def]
  simp only [polyDiffVar, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
      have hi₁ : i ∉ J₁ := fun h ↦ hi (Finset.mem_powerset.mp hJ₁ h)
      have hi₂ : i ∉ J₂ := fun h ↦ hi (Finset.mem_powerset.mp hJ₂ h)
      have := congrArg (fun S ↦ S.erase i) heq
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using this)]
    rw [add_comm, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_powerset.mp hJ h)
      have hsdiff : insert i I \ insert i J = I \ J := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hkI, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hkI, fun hkJ ↦ hnot (Or.inr hkJ)⟩
        · rintro ⟨hkI, hkJ⟩
          exact ⟨Or.inr hkI, fun h ↦ h.elim (fun h' ↦ hi (h' ▸ hkI)) hkJ⟩
      rw [hsdiff]
      congr 1
      rw [comp_aeval_apply]
      congr 2
      funext j
      by_cases hji : j = i
      · subst hji
        simp [aeval_X, hiJ]
      · by_cases hjJ : j ∈ J
        · simp [hji, hjJ, aeval_X]
        · simp [hji, hjJ, aeval_X]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_powerset.mp hJ h)
      have hsdiff : insert i I \ J = insert i (I \ J) := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hkI, hkJ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hkI, hkJ⟩
        · rintro (rfl | ⟨hkI, hkJ⟩)
          · exact ⟨Or.inl rfl, hiJ⟩
          · exact ⟨Or.inr hkI, hkJ⟩
      have hi_not_sdiff : i ∉ I \ J := fun h ↦ hi (Finset.mem_sdiff.mp h).1
      rw [hsdiff, Finset.card_insert_of_notMem hi_not_sdiff, pow_succ, map_mul, C_neg, C_1]
      ring
  · rw [Finset.disjoint_left]
    intro J hJ hIm
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hIm
    exact hi (Finset.mem_powerset.mp hJ (Finset.mem_insert_self i K))

/-- Expansion of `polyDiffVar i (monomial t c)` as a sum of lower-degree monomials. -/
private lemma polyDiffVar_monomial {σ R : Type*} [CommRing R] [DecidableEq σ] (i : σ)
    (t : σ →₀ ℕ) (c : R) :
    polyDiffVar i (monomial t c) =
      ∑ r ∈ Finset.range (t i),
        monomial (t.update i r) (c * ((t i).choose r : R)) := by
  have hmon : monomial t c = monomial (t.erase i) c * X i ^ (t i) := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  have hshift_erase :
      aeval (fun j ↦ if j = i then X i + 1 else X j) (monomial (t.erase i) c) =
        monomial (t.erase i) c := by
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, map_finsuppProd]
    congr 1
    refine Finsupp.prod_congr fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ by
      rw [h, Finsupp.mem_support_iff, Finsupp.erase_same] at hj; exact hj rfl
    simp [aeval_X, hji]
  have hpow_sub : (X i + 1 : MvPolynomial σ R) ^ (t i) - X i ^ (t i) =
      ∑ r ∈ Finset.range (t i), C (((t i).choose r : R)) * X i ^ r := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one,
      add_sub_cancel_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [one_pow, mul_comm]
  unfold polyDiffVar
  have hbind : aeval (fun j ↦ if j = i then X i + 1 else X j) (monomial t c) =
      monomial (t.erase i) c * (X i + 1) ^ (t i) := by
    conv_lhs => rw [hmon]
    rw [map_mul, hshift_erase, map_pow, aeval_X, ite_eq_left rfl]
  rw [hbind]
  conv_lhs => rw [hmon]
  rw [← mul_sub, hpow_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, ← monomial_zero', monomial_mul_monomial, add_zero,
    X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hupd : Finsupp.erase i t + Finsupp.single i r = t.update i r := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Finsupp.update_apply, hji, Finsupp.erase_ne]
  rw [hupd]

/-- Exact coefficient formula for `Additive.polyDiff I` applied to a single monomial. -/
private lemma coeff_polyDiff_monomial_aux {σ R : Type*} [CommRing R]
    (I : Finset σ) (t u : σ →₀ ℕ) (c : R) :
    ((∀ i ∈ I, u i < t i) ∧ (∀ j ∉ I, u j = t j) →
      (polyDiff I (monomial t c)).coeff u = c * ∏ i ∈ I, ((t i).choose (u i) : R)) ∧
    (¬ ((∀ i ∈ I, u i < t i) ∧ (∀ j ∉ I, u j = t j)) →
      (polyDiff I (monomial t c)).coeff u = 0) := by
  classical
  induction I using Finset.induction_on generalizing t c with
  | empty =>
    rw [polyDiff_empty, coeff_monomial]
    have heq :
        (u = t) ↔ ((∀ i ∈ (∅ : Finset σ), u i < t i) ∧ (∀ j ∉ (∅ : Finset σ), u j = t j)) := by
      constructor
      · rintro rfl; exact ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ _ ↦ rfl⟩
      · rintro ⟨_, h⟩; ext j; exact h j (notMem_empty _)
    constructor
    · intro hcond
      rw [ite_eq_left (heq.mpr hcond), Finset.prod_empty, mul_one]
    · intro hnot
      rw [ite_eq_right (fun h ↦ hnot (heq.mp h))]
  | @insert i I hi ih =>
    have hcond : ∀ r : ℕ,
        ((∀ k ∈ I, u k < (t.update i r) k) ∧ (∀ j ∉ I, u j = (t.update i r) j)) ↔
          (r = u i ∧ (∀ k ∈ I, u k < t k) ∧ (∀ j ∉ insert i I, u j = t j)) := fun r ↦ by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_, ?_⟩
        · have := h2 i hi
          simpa using this.symm
        · intro k hk
          have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
          simpa [Finsupp.update_apply, hki] using h1 k hk
        · intro j hj
          have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i I)
          have hjI : j ∉ I := fun h ↦ hj (Finset.mem_insert_of_mem h)
          simpa [Finsupp.update_apply, hji] using h2 j hjI
      · rintro ⟨rfl, h1, h2⟩
        refine ⟨?_, ?_⟩
        · intro k hk
          have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
          simpa [Finsupp.update_apply, hki] using h1 k hk
        · intro j hj
          by_cases hji : j = i
          · subst hji; simp
          · have hjins : j ∉ insert i I := by simp [hji, hj]
            simpa [Finsupp.update_apply, hji] using h2 j hjins
    constructor
    · intro hmain
      rw [polyDiff_insert hi, polyDiffVar_monomial, polyDiff_sum, coeff_sum]
      have hui : u i < t i := hmain.1 i (Finset.mem_insert_self i I)
      rw [Finset.sum_eq_single (u i)]
      · have htrue : (∀ k ∈ I, u k < (t.update i (u i)) k) ∧
            (∀ j ∉ I, u j = (t.update i (u i)) j) :=
          (hcond (u i)).mpr ⟨rfl, fun k hk ↦ hmain.1 k (Finset.mem_insert_of_mem hk), hmain.2⟩
        rw [(ih (t.update i (u i)) (c * ((t i).choose (u i) : R))).1 htrue,
          Finset.prod_insert hi, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
        simp [Finsupp.update_apply, hki]
      · intro r _ hne
        exact (ih (t.update i r) _).2 (fun h ↦ hne ((hcond r).mp h).1)
      · intro hnot
        exact absurd (Finset.mem_range.mpr hui) hnot
    · intro hnot
      rw [polyDiff_insert hi, polyDiffVar_monomial, polyDiff_sum, coeff_sum]
      refine Finset.sum_eq_zero fun r hr ↦ (ih (t.update i r) _).2 fun h ↦ ?_
      obtain ⟨rfl, h1, h2⟩ := (hcond r).mp h
      apply hnot
      refine ⟨fun k hk ↦ ?_, h2⟩
      rcases Finset.mem_insert.mp hk with rfl | hkI
      · exact Finset.mem_range.mp hr
      · exact h1 k hkI

/-- Exact coefficient formula for `Additive.polyDiff I` on a monomial when the coordinate
inequalities hold. -/
lemma coeff_polyDiff_monomial_of_lt {σ R : Type*} [CommRing R] (I : Finset σ)
    {t u : σ →₀ ℕ} (c : R) (hlt : ∀ i ∈ I, u i < t i) (heq : ∀ j ∉ I, u j = t j) :
    (polyDiff I (monomial t c)).coeff u = c * ∏ i ∈ I, ((t i).choose (u i) : R) := by
  classical
  exact (coeff_polyDiff_monomial_aux I t u c).1 ⟨hlt, heq⟩

/-- Vanishing of a coefficient of `Additive.polyDiff I` on a monomial outside the dropped region. -/
lemma coeff_polyDiff_monomial_eq_zero {σ R : Type*} [CommRing R] (I : Finset σ)
    {t u : σ →₀ ℕ} (c : R) (hnot : ¬ ((∀ i ∈ I, u i < t i) ∧ (∀ j ∉ I, u j = t j))) :
    (polyDiff I (monomial t c)).coeff u = 0 := by
  classical
  exact (coeff_polyDiff_monomial_aux I t u c).2 hnot

/-- If `u` lies in the support of `polyDiff I P`, there exists `t ∈ P.support` strictly larger
on `I` and equal off `I`. -/
private lemma exists_support_of_mem_support_polyDiff {σ R : Type*} [CommRing R] {I : Finset σ}
    {P : MvPolynomial σ R} {u : σ →₀ ℕ} (hu : u ∈ (polyDiff I P).support) :
    ∃ t ∈ P.support, (∀ i ∈ I, u i < t i) ∧ (∀ j ∉ I, u j = t j) := by
  classical
  rw [mem_support_iff] at hu
  have hexp : P = ∑ t ∈ P.support, monomial t (P.coeff t) := P.as_sum
  rw [hexp, polyDiff_sum, coeff_sum] at hu
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  refine ⟨t, ht, ?_⟩
  by_contra hnot
  exact hne (coeff_polyDiff_monomial_eq_zero I (P.coeff t) hnot)

/-- `Additive.polyDiff` never increases individual variable degrees. -/
lemma degreeOf_polyDiff_le {σ R : Type*} [CommRing R] (I : Finset σ) (P : MvPolynomial σ R)
    (j : σ) : (polyDiff I P).degreeOf j ≤ P.degreeOf j := by
  classical
  refine degreeOf_le_iff.mpr fun u hu ↦ ?_
  obtain ⟨t, ht, hlt, heq⟩ := exists_support_of_mem_support_polyDiff hu
  have huj : u j ≤ t j := by
    by_cases hj : j ∈ I
    · exact (hlt j hj).le
    · exact (heq j hj).le
  exact huj.trans (monomial_le_degreeOf j ht)

/-- `Additive.polyDiff I` drops `MvPolynomial.totalDegree` by at least `#I`. -/
lemma totalDegree_polyDiff_le {σ R : Type*} [CommRing R] (I : Finset σ) (P : MvPolynomial σ R) :
    (polyDiff I P).totalDegree ≤ P.totalDegree - #I := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun u hu ↦ ?_
  obtain ⟨t, ht, hlt, heq⟩ := exists_support_of_mem_support_polyDiff hu
  have hI_sub : I ⊆ t.support := fun i hi ↦ by
    rw [Finsupp.mem_support_iff]
    have := hlt i hi
    omega
  have hu_sub : u.support ⊆ t.support := fun j hj ↦ by
    rw [Finsupp.mem_support_iff] at hj ⊢
    by_cases h : j ∈ I
    · have := hlt j h; omega
    · rw [← heq j h]; exact hj
  have hsum_add : u.sum (fun _ e ↦ e) + #I ≤ t.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_of_support_subset u hu_sub _ (fun _ _ ↦ rfl), Finsupp.sum]
    rw [← Finset.sum_sdiff hI_sub (f := fun j ↦ u j),
      ← Finset.sum_sdiff hI_sub (f := fun j ↦ t j)]
    have h1 : ∑ j ∈ t.support \ I, u j = ∑ j ∈ t.support \ I, t j :=
      Finset.sum_congr rfl fun j hj ↦ heq j (Finset.mem_sdiff.mp hj).2
    have h2 : ∑ i ∈ I, u i + #I ≤ ∑ i ∈ I, t i := by
      have : ∑ i ∈ I, (u i + 1) ≤ ∑ i ∈ I, t i :=
        Finset.sum_le_sum fun i hi ↦ Nat.succ_le_of_lt (hlt i hi)
      simpa [Finset.sum_add_distrib] using this
    omega
  have ht_le : t.sum (fun _ e ↦ e) ≤ P.totalDegree := le_totalDegree ht
  omega

/-- Top-degree coefficient formula for `Additive.polyDiff s.support P` when `s ∈ P.support`
attains `P.totalDegree`. -/
lemma coeff_polyDiff_max_monomial {σ R : Type*} [CommRing R] {P : MvPolynomial σ R}
    {s : σ →₀ ℕ} (hs : s ∈ P.support) (hdeg : s.sum (fun _ e ↦ e) = P.totalDegree) :
    (polyDiff s.support P).coeff (s.mapRange (· - 1) rfl) =
      P.coeff s * ∏ i ∈ s.support, (s i : R) := by
  classical
  let s' : σ →₀ ℕ := s.mapRange (· - 1) rfl
  have hexp : P = ∑ t ∈ P.support, monomial t (P.coeff t) := P.as_sum
  conv_lhs => rw [hexp, polyDiff_sum, coeff_sum]
  rw [Finset.sum_eq_single s]
  · have hlt : ∀ i ∈ s.support, s' i < s i := fun i hi ↦ by
      have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      simp only [s', Finsupp.mapRange_apply]
      omega
    have heq : ∀ j ∉ s.support, s' j = s j := fun j hj ↦ by
      have h0 : s j = 0 := Finsupp.notMem_support_iff.mp hj
      simp [s', Finsupp.mapRange_apply, h0]
    rw [coeff_polyDiff_monomial_of_lt s.support (P.coeff s) hlt heq]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpos : 1 ≤ s i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hch : (s i).choose (s i - 1) = s i := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos]
      rw [Nat.add_sub_cancel, Nat.choose_succ_self_right, Nat.sub_add_cancel hpos]
    simp [s', Finsupp.mapRange_apply, hch]
  · intro t ht hts
    refine coeff_polyDiff_monomial_eq_zero s.support (P.coeff t) ?_
    rintro ⟨hlt, _⟩
    have hle : ∀ j : σ, s j ≤ t j := fun j ↦ by
      by_cases hj : j ∈ s.support
      · have hpos : 1 ≤ s j :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
        have := hlt j hj
        simp only [Finsupp.mapRange_apply] at this
        omega
      · have h0 : s j = 0 := Finsupp.notMem_support_iff.mp hj
        omega
    have hsub : s.support ⊆ t.support := fun j hj ↦ by
      rw [Finsupp.mem_support_iff] at hj ⊢
      have := hle j; omega
    have hsum_eq : ∑ j ∈ t.support, s j = ∑ j ∈ t.support, t j := by
      have hs_eq : ∑ j ∈ t.support, s j = s.sum (fun _ e ↦ e) :=
        (Finsupp.sum_of_support_subset s hsub (fun _ e ↦ e) (fun _ _ ↦ rfl)).symm
      have hle_sum : ∑ j ∈ t.support, s j ≤ ∑ j ∈ t.support, t j :=
        Finset.sum_le_sum fun j _ ↦ hle j
      have hge_sum : ∑ j ∈ t.support, t j ≤ ∑ j ∈ t.support, s j := by
        rw [hs_eq, hdeg]; exact le_totalDegree ht
      omega
    have heq_all : ∀ j : σ, s j = t j := fun j ↦ by
      by_cases hj : j ∈ t.support
      · by_contra hne
        have hlt_j : s j < t j := lt_of_le_of_ne (hle j) hne
        have hstrict : ∑ k ∈ t.support, s k < ∑ k ∈ t.support, t k :=
          Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨j, hj, hlt_j⟩
        omega
      · have ht0 : t j = 0 := Finsupp.notMem_support_iff.mp hj
        have := hle j; omega
    exact hts (Finsupp.ext fun j ↦ (heq_all j).symm)
  · intro hnot; exact absurd hs hnot

/-- The Alon–Linial–Meshulam degree-drop recurrence
`k ↦ k - ⌈k / (p - 1)⌉ = k - (k + p - 2) / (p - 1)`. -/
def almStep (p k : ℕ) : ℕ :=
  k - (k + p - 2) / (p - 1)

/-- Definitional unfolding of `Additive.almStep`. -/
lemma almStep_def (p k : ℕ) : almStep p k = k - (k + p - 2) / (p - 1) := rfl

@[simp]
lemma almStep_zero (p : ℕ) : almStep p 0 = 0 := by
  rw [almStep_def, Nat.zero_sub]

/-- For `2 ≤ p`, `Additive.almStep p` is monotone in `k`. -/
lemma almStep_mono {p : ℕ} (hp : 2 ≤ p) : Monotone (almStep p) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [almStep_def, almStep_def]
  have hdiv : (k + 1 + p - 2) / (p - 1) ≤ (k + p - 2) / (p - 1) + 1 := by
    have hq : 0 < p - 1 := by omega
    have hle : k + 1 + p - 2 ≤ (k + p - 2) + (p - 1) := by omega
    calc (k + 1 + p - 2) / (p - 1)
        ≤ ((k + p - 2) + (p - 1)) / (p - 1) := Nat.div_le_div_right hle
      _ = (k + p - 2) / (p - 1) + 1 := Nat.add_div_right _ hq
  omega

/-- For `k ≤ p - 1`, `Additive.almStep p k = k - 1`. -/
lemma almStep_eq_sub_one_of_le {p k : ℕ} (hp : 2 ≤ p) (hk : k ≤ p - 1) :
    almStep p k = k - 1 := by
  rw [almStep_def]
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  · have hdiv : (k + p - 2) / (p - 1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv]

/-- Starting from `k ≤ p - 1`, `j` iterations of `Additive.almStep p` equal `k - j`. -/
lemma almStep_iterate_eq_sub_of_le {p k : ℕ} (hp : 2 ≤ p) (hk : k ≤ p - 1) (j : ℕ) :
    (almStep p)^[j] k = k - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, almStep_eq_sub_one_of_le hp (by omega)]
    omega

/-- **Alon–Linial–Meshulam key degree-drop lemma**: if `P : MvPolynomial (Fin d) (ZMod p)`
vanishes on `T + {∑ j ∈ J, b j | J ⊆ Fin d}` for a basis `b` of `Fin d → ZMod p` and does not
vanish identically on `Fin d → ZMod p`, then there exists `Q : MvPolynomial (Fin d) (ZMod p)`
vanishing on `T`, not vanishing identically on `Fin d → ZMod p`, with
`Q.totalDegree ≤ almStep p P.totalDegree`. -/
theorem exists_poly_degree_drop {p d : ℕ} [Fact p.Prime]
    (b : Module.Basis (Fin d) (ZMod p) (Fin d → ZMod p)) (T : Set (Fin d → ZMod p))
    (P : MvPolynomial (Fin d) (ZMod p))
    (hvan : ∀ u ∈ T, ∀ J : Finset (Fin d), eval (u + ∑ j ∈ J, b j) P = 0)
    (hne : ∃ x : Fin d → ZMod p, eval x P ≠ 0) :
    ∃ Q : MvPolynomial (Fin d) (ZMod p),
      (∀ u ∈ T, eval u Q = 0) ∧
      (∃ x : Fin d → ZMod p, eval x Q ≠ 0) ∧
      Q.totalDegree ≤ almStep p P.totalDegree := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  let L : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p) := b.equivFun.symm
  let F : MvPolynomial (Fin d) (ZMod p) := linearSubst (LinearMap.toMatrix' L.toLinearMap) P
  let R : MvPolynomial (Fin d) (ZMod p) := reducePoly p F
  have hR_deg : R.totalDegree ≤ P.totalDegree :=
    (totalDegree_reducePoly_le p F).trans (totalDegree_linearSubst_le _ P)
  have hR_eval : ∀ y : Fin d → ZMod p, eval y R = eval (L y) P := fun y ↦ by
    simp [R, F, eval_linearSubst, LinearMap.toMatrix'_mulVec]
  have hR_ne_zero : R ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne
    have := hR_eval (L.symm x)
    rw [h0, map_zero, L.apply_symm_apply] at this
    exact hx this.symm
  have hsupp_ne : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR_ne_zero
  obtain ⟨s, hs, hs_max⟩ := Finset.exists_mem_eq_sup R.support hsupp_ne
    (fun m : Fin d →₀ ℕ ↦ m.sum fun _ e ↦ e)
  have hs_deg : s.sum (fun _ e ↦ e) = R.totalDegree := hs_max.symm
  let D : MvPolynomial (Fin d) (ZMod p) := polyDiff s.support R
  have hD_degOf : ∀ j : Fin d, D.degreeOf j ≤ p - 1 := fun j ↦
    (degreeOf_polyDiff_le s.support R j).trans (degreeOf_reducePoly_le F j)
  have hD_ne_zero : D ≠ 0 := by
    intro h0
    have hcoeff := coeff_polyDiff_max_monomial hs hs_deg
    have h0' : (polyDiff s.support R).coeff (s.mapRange (· - 1) rfl) = 0 := by
      rw [show polyDiff s.support R = D from rfl, h0]
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
    rw [h0'] at hcoeff
    have hRs : R.coeff s ≠ 0 := mem_support_iff.mp hs
    have hprod : ∏ i ∈ s.support, (s i : ZMod p) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hlt : s i < p := by
        have hle := (monomial_le_degreeOf i hs).trans (degreeOf_reducePoly_le F i)
        omega
      intro hzero
      have hdvd : p ∣ s i := (ZMod.natCast_eq_zero_iff (s i) p).mp hzero
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    exact mul_ne_zero hRs hprod hcoeff.symm
  have hD_eval_ne : ∃ y : Fin d → ZMod p, eval y D ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : D = 0 :=
      MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D (fun _ ↦ Finset.univ)
        (fun i ↦ by
          rw [Finset.card_univ, ZMod.card]
          have := hD_degOf i
          omega)
        (fun y _ ↦ hall y)
    exact hD_ne_zero hzero
  have hcard_bound : (R.totalDegree + p - 2) / (p - 1) ≤ #s.support := by
    have hsum_le : R.totalDegree ≤ #s.support * (p - 1) := by
      rw [← hs_deg, Finsupp.sum]
      calc ∑ i ∈ s.support, s i
          ≤ ∑ _i ∈ s.support, (p - 1) :=
            Finset.sum_le_sum fun i _ ↦
              (monomial_le_degreeOf i hs).trans (degreeOf_reducePoly_le F i)
        _ = #s.support * (p - 1) := by simp
    have hlt : R.totalDegree + p - 2 < (#s.support + 1) * (p - 1) := by
      have : (#s.support + 1) * (p - 1) = #s.support * (p - 1) + (p - 1) := by ring
      omega
    have hdiv_lt : (R.totalDegree + p - 2) / (p - 1) < #s.support + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    omega
  have hD_tot : D.totalDegree ≤ almStep p P.totalDegree := by
    calc D.totalDegree
        ≤ R.totalDegree - #s.support := totalDegree_polyDiff_le s.support R
      _ ≤ R.totalDegree - (R.totalDegree + p - 2) / (p - 1) := Nat.sub_le_sub_left hcard_bound _
      _ = almStep p R.totalDegree := rfl
      _ ≤ almStep p P.totalDegree := almStep_mono hp hR_deg
  refine ⟨linearSubst (LinearMap.toMatrix' L.symm.toLinearMap) D, ?_, ?_, ?_⟩
  · intro u hu
    rw [eval_linearSubst, LinearMap.toMatrix'_mulVec, eval_polyDiff]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    rw [hR_eval]
    have hvec :
        (fun j : Fin d ↦
            if j ∈ J then (L.symm.toLinearMap u) j + 1 else (L.symm.toLinearMap u) j) =
          L.symm u + fun j : Fin d ↦ if j ∈ J then (1 : ZMod p) else 0 := by
      funext j
      by_cases hj : j ∈ J
      · simp [hj]
      · simp [hj]
    rw [hvec, map_add, L.apply_symm_apply]
    have hLχ : L (fun j : Fin d ↦ if j ∈ J then (1 : ZMod p) else 0) = ∑ j ∈ J, b j := by
      simp only [L, Module.Basis.equivFun_symm_apply, ite_smul, one_smul, zero_smul]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : Fin d ↦ j ∈ J) = J := by ext j; simp
      rw [hfilt]
    rw [hLχ, hvan u hu J, mul_zero]
  · obtain ⟨y, hy⟩ := hD_eval_ne
    refine ⟨L y, ?_⟩
    rw [eval_linearSubst, LinearMap.toMatrix'_mulVec]
    simpa using hy
  · exact (totalDegree_linearSubst_le _ D).trans hD_tot

end PolynomialMethod

/-! ### 4. The Alon–Linial–Meshulam theorem and consequences -/

section AlonLinialMeshulam

open MvPolynomial

/-- Log-step inequality for `Additive.almStep`: whenever `p ≥ 3` and `k ≥ p`,
`1 / (p - 1) < log k - log (almStep p k)`. -/
private lemma one_div_lt_log_sub_log_almStep {p k : ℕ} (hp : 3 ≤ p) (hk : p ≤ k) :
    (1 : ℝ) / ((p - 1 : ℕ) : ℝ) < Real.log (k : ℝ) - Real.log ((almStep p k : ℕ) : ℝ) := by
  have hq2 : 2 ≤ p - 1 := by omega
  have hq_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  set j : ℕ := (k + p - 2) / (p - 1)
  have hk_le_jq : k ≤ j * (p - 1) := by
    have hdm : (p - 1) * j + (k + p - 2) % (p - 1) = k + p - 2 :=
      Nat.div_add_mod (k + p - 2) (p - 1)
    have hmod : (k + p - 2) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    have hmul : (p - 1) * j = j * (p - 1) := mul_comm _ _
    omega
  have halm_ge : p - 2 ≤ almStep p k := by
    have hmono := almStep_mono (show 2 ≤ p by omega) hk
    have hstep_p : almStep p p = p - 2 := by
      rw [almStep_def]
      have hdiv : (p + p - 2) / (p - 1) = 2 := by
        have : p + p - 2 = 2 * (p - 1) := by omega
        rw [this, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv]
    omega
  have hj_le_k : j ≤ k := by
    have h1 : 1 ≤ almStep p k := by omega
    rw [almStep_def] at h1
    change 1 ≤ k - j at h1
    omega
  have halm_pos : (0 : ℝ) < ((almStep p k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < almStep p k by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hratio_le : ((almStep p k : ℕ) : ℝ) / (k : ℝ) ≤ 1 - (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    have hcast : ((almStep p k : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
      rw [almStep_def]
      change ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ)
      exact Nat.cast_sub hj_le_k
    rw [hcast, sub_div, div_self hk_pos.ne']
    have hj_ge : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ (j : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hq_pos hk_pos, one_mul]
      exact_mod_cast hk_le_jq
    linarith
  have hexp : 1 - (1 : ℝ) / ((p - 1 : ℕ) : ℝ) < Real.exp (-((1 : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
    have hne : -((1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≠ 0 :=
      neg_ne_zero.mpr (one_div_ne_zero hq_pos.ne')
    have hlt := Real.add_one_lt_exp hne
    linarith
  have hlog_lt :
      Real.log (((almStep p k : ℕ) : ℝ) / (k : ℝ)) < -((1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [← Real.log_exp (-((1 : ℝ) / ((p - 1 : ℕ) : ℝ)))]
    exact Real.log_lt_log (div_pos halm_pos hk_pos) (hratio_le.trans_lt hexp)
  rw [Real.log_div halm_pos.ne' hk_pos.ne'] at hlog_lt
  linarith

/-- Iterating `Additive.almStep p` for `⌊(p - 1) log d⌋ + (p - 1)` steps reduces `(p - 1) * d` to
`0` for every prime `p` and `1 ≤ d`. -/
theorem almStep_iterate_eq_zero_alm {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    (almStep p)^[Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1)] ((p - 1) * d) = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set D : ℕ → ℕ := fun t ↦ (almStep p)^[t] ((p - 1) * d)
  have hD_succ : ∀ t, D (t + 1) = almStep p (D t) := fun t ↦ Function.iterate_succ_apply' _ _ _
  have hD_anti : Antitone D := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    rw [hD_succ, almStep_def]
    exact Nat.sub_le _ _
  by_cases hp_two : p = 2
  · subst hp_two
    have hm1 : 1 ≤ Nat.floor ((2 - 1 : ℝ) * Real.log d) + (2 - 1) := by omega
    have hD1 : D 1 = 0 := by
      simp [D, almStep_def]
    exact Nat.eq_zero_of_le_zero ((hD_anti hm1).trans_eq hD1)
  · have hp3 : 3 ≤ p := by omega
    have hq_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hcast_q : ((p - 1 : ℕ) : ℝ) = (p - 1 : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    have hex_le : ∃ t, D t ≤ p - 1 := by
      have hdrop : ∀ n, D n ≤ (p - 1) * d - n := by
        intro n
        induction n with
        | zero => simp [D]
        | succ n ih =>
          rw [hD_succ]
          rcases Nat.eq_zero_or_pos (D n) with h0 | hpos
          · rw [h0, almStep_zero]; exact Nat.zero_le _
          · have hdiv_pos : 1 ≤ (D n + p - 2) / (p - 1) :=
              Nat.div_pos (by omega) (by omega)
            rw [almStep_def]; omega
      exact ⟨(p - 1) * d, (hdrop ((p - 1) * d)).trans (by omega)⟩
    classical
    let r : ℕ := Nat.find hex_le
    have hr_le : D r ≤ p - 1 := Nat.find_spec hex_le
    have hr_min : ∀ t < r, p ≤ D t := fun t ht ↦ by
      have hnot : ¬ D t ≤ p - 1 := Nat.find_min hex_le ht
      omega
    have hzero_at : D (r + D r) = 0 := by
      change (almStep p)^[r + D r] ((p - 1) * d) = 0
      rw [add_comm, Function.iterate_add_apply]
      change (almStep p)^[D r] (D r) = 0
      rw [almStep_iterate_eq_sub_of_le hp2 hr_le, Nat.sub_self]
    suffices hbound : r + D r ≤ Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1) by
      exact Nat.eq_zero_of_le_zero ((hD_anti hbound).trans_eq hzero_at)
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · rw [hr0] at hr_le ⊢
      rw [zero_add]
      exact hr_le.trans (Nat.le_add_left (p - 1) _)
    · rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
      · have hsum_lt :
            ∑ _t ∈ Finset.range r, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) <
              ∑ t ∈ Finset.range r, (Real.log (D t : ℝ) - Real.log (D (t + 1) : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hr_pos.ne') fun t ht ↦ by
            rw [hD_succ]
            exact one_div_lt_log_sub_log_almStep hp3 (hr_min t (Finset.mem_range.mp ht))
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_sub' (fun t ↦ Real.log (D t : ℝ)) r] at hsum_lt
        have hD0 : Real.log (D 0 : ℝ) - Real.log (D r : ℝ) = Real.log d := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          rw [show D 0 = (p - 1) * d from rfl, hr_eq, Nat.cast_mul,
            Real.log_mul hq_pos.ne' hd_pos.ne']
          ring
        rw [hD0] at hsum_lt
        have hr_real : (r : ℝ) ≤ (p - 1 : ℝ) * Real.log d := by
          rw [← hcast_q]
          have hmul := mul_lt_mul_of_pos_left hsum_lt hq_pos
          have hlhs : ((p - 1 : ℕ) : ℝ) * ((r : ℝ) * (1 / ((p - 1 : ℕ) : ℝ))) = (r : ℝ) := by
            field_simp
          linarith
        have hr_floor : r ≤ Nat.floor ((p - 1 : ℝ) * Real.log d) := Nat.le_floor hr_real
        omega
      · have hsum_le :
            ∑ _t ∈ Finset.range (r - 1), (1 : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
              ∑ t ∈ Finset.range (r - 1), (Real.log (D t : ℝ) - Real.log (D (t + 1) : ℝ)) :=
          Finset.sum_le_sum fun t ht ↦ by
            rw [hD_succ]
            exact (one_div_lt_log_sub_log_almStep hp3
              (hr_min t (lt_trans (Finset.mem_range.mp ht) (Nat.sub_lt hr_pos Nat.one_pos)))).le
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_sub' (fun t ↦ Real.log (D t : ℝ)) (r - 1)] at hsum_le
        have hDr1_gt : ((p - 1 : ℕ) : ℝ) < (D (r - 1) : ℝ) := by
          have := hr_min (r - 1) (Nat.sub_lt hr_pos Nat.one_pos)
          exact_mod_cast (show p - 1 < D (r - 1) by omega)
        have hlog_lt : Real.log ((p - 1 : ℕ) : ℝ) < Real.log (D (r - 1) : ℝ) :=
          Real.log_lt_log hq_pos hDr1_gt
        have hD0 : Real.log (D 0 : ℝ) - Real.log ((p - 1 : ℕ) : ℝ) = Real.log d := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          rw [show D 0 = (p - 1) * d from rfl, Nat.cast_mul, Real.log_mul hq_pos.ne' hd_pos.ne']
          ring
        have hr1_real : ((r - 1 : ℕ) : ℝ) ≤ (p - 1 : ℝ) * Real.log d := by
          rw [← hcast_q]
          have hlt : ((r - 1 : ℕ) : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) < Real.log d := by linarith
          have hmul := mul_lt_mul_of_pos_left hlt hq_pos
          have hlhs :
              ((p - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) * (1 / ((p - 1 : ℕ) : ℝ))) =
                ((r - 1 : ℕ) : ℝ) := by
            field_simp
          linarith
        have hr1_floor : r - 1 ≤ Nat.floor ((p - 1 : ℝ) * Real.log d) := Nat.le_floor hr1_real
        omega

/-- Backward induction along `k` bases using `Additive.exists_poly_degree_drop`: if a polynomial
`P` vanishes on all subset sums of `B : Fin k → Basis (Fin d) (ZMod p) (Fin d → ZMod p)` yet does
not vanish identically on `Fin d → ZMod p`, then `(almStep p)^[k] P.totalDegree ≠ 0`. -/
private lemma almStep_iterate_ne_zero_of_vanishing {p d : ℕ} [Fact p.Prime] :
    ∀ (k : ℕ) (B : Fin k → Module.Basis (Fin d) (ZMod p) (Fin d → ZMod p))
      (P : MvPolynomial (Fin d) (ZMod p)),
      (∀ s : Finset (Fin k × Fin d), eval (∑ j ∈ s, B j.1 j.2) P = 0) →
      (∃ x : Fin d → ZMod p, eval x P ≠ 0) →
      (almStep p)^[k] P.totalDegree ≠ 0
  | 0, _, P, hvan, hne => by
    intro h0
    simp only [Function.iterate_zero, id_eq] at h0
    have hC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
    have hzero : P.coeff 0 = 0 := by
      have h := hvan ∅
      rw [Finset.sum_empty, hC, eval_C] at h
      exact h
    obtain ⟨x, hx⟩ := hne
    rw [hC, hzero, C_0, map_zero] at hx
    exact hx rfl
  | k + 1, B, P, hvan, hne => by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    let B' : Fin k → Module.Basis (Fin d) (ZMod p) (Fin d → ZMod p) := fun i ↦ B i.castSucc
    let T : Set (Fin d → ZMod p) :=
      {u | ∃ s : Finset (Fin k × Fin d), ∑ j ∈ s, B' j.1 j.2 = u}
    have hvan_step :
        ∀ u ∈ T, ∀ J : Finset (Fin d), eval (u + ∑ j ∈ J, B (Fin.last k) j) P = 0 := by
      rintro u ⟨s, rfl⟩ J
      classical
      let emb₁ : Fin k × Fin d ↪ Fin (k + 1) × Fin d :=
        ⟨Prod.map Fin.castSucc id,
          Function.Injective.prodMap (Fin.castSucc_injective k) Function.injective_id⟩
      let emb₂ : Fin d ↪ Fin (k + 1) × Fin d :=
        ⟨fun j ↦ (Fin.last k, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hdisj : Disjoint (s.map emb₁) (J.map emb₂) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨b, _, hEq⟩ := Finset.mem_map.mp hx₂
        exact Fin.castSucc_ne_last a.1 (congrArg Prod.fst hEq).symm
      have hsum :
          (∑ j ∈ s, B' j.1 j.2) + ∑ j ∈ J, B (Fin.last k) j =
            ∑ x ∈ s.map emb₁ ∪ J.map emb₂, B x.1 x.2 := by
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        rfl
      rw [hsum]
      exact hvan _
    obtain ⟨Q, hQ_van, hQ_ne, hQ_deg⟩ :=
      exists_poly_degree_drop (B (Fin.last k)) T P hvan_step hne
    have hQ_van' : ∀ s : Finset (Fin k × Fin d), eval (∑ j ∈ s, B' j.1 j.2) Q = 0 :=
      fun s ↦ hQ_van _ ⟨s, rfl⟩
    have hih : (almStep p)^[k] Q.totalDegree ≠ 0 :=
      almStep_iterate_ne_zero_of_vanishing k B' Q hQ_van' hQ_ne
    have hmono : (almStep p)^[k] Q.totalDegree ≤ (almStep p)^[k + 1] P.totalDegree := by
      rw [Function.iterate_succ_apply]
      exact Monotone.iterate (almStep_mono hp2) k hQ_deg
    omega

/-- Any `m` for which `m` iterations of `Additive.almStep p` send `(p - 1) * d` to `0`
satisfies `Additive.HasAdditiveBasisProperty p d m`. -/
theorem hasAdditiveBasisProperty_of_almStep_iterate_eq_zero {p d m : ℕ} [Fact p.Prime]
    (hm : (almStep p)^[m] ((p - 1) * d) = 0) : HasAdditiveBasisProperty p d m := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [hasAdditiveBasisProperty_iff]
  intro B x₀
  by_contra hmiss
  push Not at hmiss
  let P : MvPolynomial (Fin d) (ZMod p) :=
    ∏ i : Fin d, (1 - (X i - C (x₀ i)) ^ (p - 1))
  have hP_x₀ : eval x₀ P = 1 := by
    simp only [P, map_prod, map_sub, map_one, map_pow, eval_X, eval_C, sub_self,
      zero_pow (show p - 1 ≠ 0 by omega), sub_zero, Finset.prod_const_one]
  have hP_other : ∀ x : Fin d → ZMod p, x ≠ x₀ → eval x P = 0 := fun x hne ↦ by
    have hex : ∃ i : Fin d, x i ≠ x₀ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    simp only [P, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [map_sub, map_one, map_pow, eval_X, eval_C]
    rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hi), sub_self]
  have hP_deg : P.totalDegree ≤ (p - 1) * d := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin d, (1 - (X i - C (x₀ i)) ^ (p - 1)).totalDegree
        ≤ ∑ _i : Fin d, (p - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_one]; exact Nat.zero_le _
          · calc ((X i - C (x₀ i)) ^ (p - 1)).totalDegree
                ≤ (p - 1) * (X i - C (x₀ i)).totalDegree := totalDegree_pow _ _
              _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _
                  ((totalDegree_sub_C_le _ _).trans (totalDegree_X i).le)
              _ = p - 1 := mul_one _
      _ = (p - 1) * d := by simp [mul_comm]
  have hne_zero : (almStep p)^[m] P.totalDegree ≠ 0 :=
    almStep_iterate_ne_zero_of_vanishing m B P
      (fun s ↦ hP_other _ (hmiss s)) ⟨x₀, by rw [hP_x₀]; exact one_ne_zero⟩
  have hle_zero : (almStep p)^[m] P.totalDegree ≤ 0 :=
    (Monotone.iterate (almStep_mono hp2) m hP_deg).trans_eq hm
  omega

/-- Existence of a positive `m` satisfying `Additive.HasAdditiveBasisProperty p d m` for any prime
`p` and any dimension `d`. -/
private lemma exists_hasAdditiveBasisProperty {p : ℕ} [Fact p.Prime] (d : ℕ) :
    {m : ℕ | 0 < m ∧ HasAdditiveBasisProperty p d m}.Nonempty := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, Nat.one_pos, hasAdditiveBasisProperty_zero_dim p 1⟩
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    refine ⟨Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1), by omega, ?_⟩
    exact hasAdditiveBasisProperty_of_almStep_iterate_eq_zero (almStep_iterate_eq_zero_alm hd)

/-- For every prime `p` and dimension `d`, `0 < additiveBasisNum p d`. -/
theorem additiveBasisNum_pos {p : ℕ} [Fact p.Prime] (d : ℕ) : 0 < additiveBasisNum p d :=
  (Nat.sInf_mem (exists_hasAdditiveBasisProperty (p := p) d)).1

/-- `additiveBasisNum p d` satisfies `Additive.HasAdditiveBasisProperty`. -/
theorem hasAdditiveBasisProperty_additiveBasisNum {p : ℕ} [Fact p.Prime] (d : ℕ) :
    HasAdditiveBasisProperty p d (additiveBasisNum p d) :=
  (Nat.sInf_mem (exists_hasAdditiveBasisProperty (p := p) d)).2

/-- Transfer to an arbitrary `d`-dimensional vector space `V` over `ZMod p`: the multiset union
of any `m ≥ additiveBasisNum p d` bases of `V` is an additive basis of `V`. -/
theorem isAdditiveBasis_of_basis_family {p d m : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommMonoid V] [Module (ZMod p) V]
    (B : Fin m → Module.Basis (Fin d) (ZMod p) V) (hm : additiveBasisNum p d ≤ m) :
    IsAdditiveBasis (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i)) := by
  have hm_pos : 0 < m := lt_of_lt_of_le (additiveBasisNum_pos (p := p) d) hm
  let e : V ≃ₗ[ZMod p] (Fin d → ZMod p) := (B ⟨0, hm_pos⟩).equivFun
  have hprop : HasAdditiveBasisProperty p d m :=
    (hasAdditiveBasisProperty_additiveBasisNum (p := p) d).mono hm
  have hB' := hprop (fun i ↦ (B i).map e)
  have hmap :
      (Finset.univ.val.bind fun i ↦ Finset.univ.val.map ((B i).map e)) =
        (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i)).map e.toAddEquiv := by
    rw [Multiset.map_bind]
    congr 1; ext i
    rw [Multiset.map_map]
    rfl
  rw [hmap, isAdditiveBasis_map_addEquiv_iff e.toAddEquiv] at hB'
  exact hB'

/-- Monotonicity of `Additive.additiveBasisNum p d` in the dimension `d`. -/
theorem additiveBasisNum_mono {p : ℕ} [Fact p.Prime] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    additiveBasisNum p d₁ ≤ additiveBasisNum p d₂ :=
  additiveBasisNum_le (additiveBasisNum_pos (p := p) d₂)
    ((hasAdditiveBasisProperty_additiveBasisNum (p := p) d₂).of_le_dim h)

/-- Lower bound `p - 1 ≤ m` whenever `HasAdditiveBasisProperty p 1 m` holds. -/
private lemma pred_le_of_hasAdditiveBasisProperty_one {p m : ℕ} [Fact p.Prime]
    (h : HasAdditiveBasisProperty p 1 m) : p - 1 ≤ m := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [hasAdditiveBasisProperty_iff] at h
  obtain ⟨s, hs⟩ := h (fun _ ↦ Pi.basisFun (ZMod p) (Fin 1)) (fun _ ↦ ((p - 1 : ℕ) : ZMod p))
  have hev : (#s : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    have h0 := congrFun hs 0
    simp only [Finset.sum_apply, Pi.basisFun_apply] at h0
    have hones :
        ∑ c ∈ s, (Pi.single c.2 (1 : ZMod p) : Fin 1 → ZMod p) 0 = (#s : ZMod p) := by
      calc ∑ c ∈ s, (Pi.single c.2 (1 : ZMod p) : Fin 1 → ZMod p) 0
          = ∑ _c ∈ s, (1 : ZMod p) :=
            Finset.sum_congr rfl fun c _ ↦ by rw [Fin.eq_zero c.2, Pi.single_eq_same]
        _ = (#s : ZMod p) := by simp
    exact hones.symm.trans h0
  have hcard_le : #s ≤ m := by
    calc #s ≤ #(Finset.univ : Finset (Fin m × Fin 1)) := Finset.card_le_univ s
      _ = m := by simp
  by_contra hlt
  have hcard_lt : #s < p := by omega
  have hval := congrArg ZMod.val hev
  rw [ZMod.val_natCast_of_lt hcard_lt, ZMod.val_natCast_of_lt (by omega)] at hval
  omega

/-- Sharp linear lower bound `p - 1 ≤ additiveBasisNum p d` for every prime `p` and `1 ≤ d`. -/
theorem pred_le_additiveBasisNum {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    p - 1 ≤ additiveBasisNum p d :=
  (pred_le_of_hasAdditiveBasisProperty_one
    (hasAdditiveBasisProperty_additiveBasisNum (p := p) 1)).trans (additiveBasisNum_mono hd)

/-- **Alon–Linial–Meshulam (1991) Theorem (natural-number form)**: for every prime `p` and every
dimension `d ≥ 1`, `additiveBasisNum p d ≤ ⌊(p - 1) log d⌋ + (p - 1)`. -/
theorem additiveBasisNum_le_alm_nat {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    additiveBasisNum p d ≤ Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact additiveBasisNum_le (by omega)
    (hasAdditiveBasisProperty_of_almStep_iterate_eq_zero (almStep_iterate_eq_zero_alm hd))

/-- **Alon–Linial–Meshulam (1991) Theorem (real-valued form)**: for every prime `p` and every
dimension `d ≥ 1`, `(additiveBasisNum p d : ℝ) ≤ (p - 1) log d + (p - 1)`. -/
theorem additiveBasisNum_le_alm_real {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (additiveBasisNum p d : ℝ) ≤ (p - 1 : ℝ) * Real.log d + (p - 1 : ℝ) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hnonneg : 0 ≤ (p - 1 : ℝ) * Real.log d :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hp1)) (Real.log_nonneg (by exact_mod_cast hd))
  have hnat : additiveBasisNum p d ≤ Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1) :=
    additiveBasisNum_le_alm_nat hd
  calc (additiveBasisNum p d : ℝ)
      ≤ ((Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (Nat.floor ((p - 1 : ℝ) * Real.log d) : ℝ) + ((p - 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (p - 1 : ℝ) * Real.log d + (p - 1 : ℝ) := by
        rw [Nat.cast_sub hp1, Nat.cast_one]
        gcongr
        exact Nat.floor_le hnonneg

end AlonLinialMeshulam

/-! ### 5. Concrete witnesses and sharpness -/

section Witnesses

/-- Exact value for `p = 3, d = 1`: `additiveBasisNum 3 1 = 2`. -/
theorem additiveBasisNum_three_one : additiveBasisNum 3 1 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlo : 2 ≤ additiveBasisNum 3 1 := pred_le_additiveBasisNum (p := 3) (d := 1) le_rfl
  have hhi : additiveBasisNum 3 1 ≤ 2 := by
    have h := additiveBasisNum_le_alm_nat (p := 3) (d := 1) le_rfl
    simpa [Real.log_one] using h
  omega

/-- Exact value for `p = 2, d = 3`: `additiveBasisNum 2 3 = 1`. -/
theorem additiveBasisNum_two_three : additiveBasisNum 2 3 = 1 :=
  additiveBasisNum_two 3

/-- Negative sharpness witness: a single basis of `Fin 1 → ZMod 3` need not form an additive
basis (`¬ HasAdditiveBasisProperty 3 1 1`). -/
theorem not_hasAdditiveBasisProperty_three_one_one : ¬ HasAdditiveBasisProperty 3 1 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h
  have := pred_le_of_hasAdditiveBasisProperty_one h
  omega

end Witnesses

end Additive
