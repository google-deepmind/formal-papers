module

public import PaperLib.Combinatorics.Ramsey.BooleanSubcube
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Order-Duality and the Axenovich–Winter Non-Trivial Poset Ramsey Lower Bound

This module develops order-duality for multicolor Boolean-lattice poset Ramsey numbers, the class
of non-trivial posets containing either the three-element downward fan $F_2$ ($\Lambda$) or its
order dual $F_2^{\mathrm{op}}$ ($\mathcal{V}$), and the Axenovich–Winter logarithmic lower bound
$R(P, Q_n) \ge n + \frac{n}{15 \log_2 n}$ for every finite non-trivial poset $P$ and all $n \ge 2$:

1. **Order-duality of poset Ramsey numbers (`Order.HasMonoPosetCopy.orderDual`,
   `Order.posetRamsey_orderDual`, `Order.posetRamsey_bool_fanPoset_two_dual_eq`)**:
   complementation on the Boolean lattice `OrderIso.compl (Finset (Fin n))` and general dualizing
   order isomorphisms $Q_1 \simeq_o Q_2^{\mathrm{op}}$ invert monochromatic copies and preserve
   multicolor poset Ramsey numbers.
2. **Non-trivial posets (`Order.IsNonTrivialPoset`)**: a relational type $P$ is non-trivial if it
   contains an induced copy of `Order.FanPoset 2` or `(Order.FanPoset 2)ᵒᵈ`. We establish
   `_def`/`_iff`, order-isomorphism and order-duality invariance, monotonicity under
   `Order.HasPosetPattern`, `LinearOrder` triviality, and `Order.isNonTrivialPoset_nPoset`.
3. **Axenovich–Winter non-trivial poset Ramsey lower bound**:
   - `Order.add_div_log_le_posetRamsey_fanPoset_two`: $n + n / (15 \log_2 n) \le R(F_2, B_n)$ for
     all $n \ge 2$ (via a single-point coloring for $2 \le n \le 99$ and the Axenovich–Winter
     disjoint-shrub construction coupled with `Order.exists_isXGoodEmbedding_of_orderEmbedding`
     for $n \ge 100$).
   - `Order.add_div_log_le_posetRamsey_fanPoset_two_dual`: dual bound for $F_2^{\mathrm{op}}$.
   - `Order.add_div_log_le_posetRamsey_of_isNonTrivial`: general bound for every finite
     non-trivial partial order $P$.
4. **Nontrivial positive, negative, and sharpness witnesses**: separating non-trivial posets
   (`PaperLib.Order.NPoset`) from trivial posets (`Fin 4`, `Σ _ : Fin 2, Fin 4`), instantiating the
   lower bound on `PaperLib.Order.NPoset`, and proving sharpness counterexamples on `Fin 1` and
   `Fin 2`.

## Main declarations

- `Order.HasMonoPosetCopy.orderDual`, `Order.IsPosetRamseyOn.orderDual_iff`,
  `Order.isPosetRamsey_orderDual_iff`, `Order.posetRamsey_orderDual`,
  `Order.posetRamsey_bool_fanPoset_two_dual_eq`.
- `Order.posetRamseyPair`, `Order.posetRamseyPair_def`, `Order.posetRamseyPair_eq_posetRamsey`,
  `Order.posetRamseyPair_congr`, `Order.posetRamseyPair_orderDual`,
  `Order.posetRamseyPair_fanPoset_two_dual_eq`, `Order.nonempty_posetRamseyPair_set`,
  `Order.posetRamseyPair_le_iff`, `Order.le_posetRamseyPair_iff`,
  `Order.posetRamseyPair_le_of_orderEmbedding`.
- `Order.IsNonTrivialPoset`, `Order.isNonTrivialPoset_def`, `Order.isNonTrivialPoset_iff`,
  `Order.IsNonTrivialPoset.of_orderEmbedding`, `Order.IsNonTrivialPoset.mono`,
  `OrderIso.isNonTrivialPoset_iff`, `Order.isNonTrivialPoset_orderDual_iff`,
  `Order.isNonTrivialPoset_of_hasPosetPattern_nPoset`, `Order.isNonTrivialPoset_nPoset`,
  `Order.not_isNonTrivialPoset_of_linearOrder`.
- `Order.add_div_log_le_posetRamsey_fanPoset_two`,
  `Order.add_div_log_le_posetRamsey_fanPoset_two_dual`,
  `Order.add_div_log_le_posetRamsey_of_isNonTrivial`.
- `Order.exists_isNonTrivialPoset_and_not`, `Order.add_div_log_le_posetRamsey_nPoset`,
  `Order.not_add_div_log_le_posetRamsey_fin_one`,
  `Order.not_add_div_log_le_posetRamsey_fin_two`.

## References

* Maria Axenovich, Christian Winter, *Poset Ramsey number $R(P,Q_n)$. II. N-shaped poset*,
  arXiv:2211.02440 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset
open PaperLib.Order (NPoset)

namespace Order

section BoolIteInstances

universe u

/-- Scoped piecewise `LE` instance on `if b then α else β` for `b : Bool`. -/
scoped instance instLEBoolIte {α β : Type u} [LE α] [LE β] (b : Bool) :
    LE (if b then α else β) :=
  match b with | true => ‹LE α› | false => ‹LE β›

/-- Scoped piecewise `PartialOrder` instance on `if b then α else β` for `b : Bool`,
definitionally compatible with `Order.instLEBoolIte`. -/
scoped instance instPartialOrderBoolIte {α β : Type u} [PartialOrder α] [PartialOrder β]
    (b : Bool) : PartialOrder (if b then α else β) where
  toLE := instLEBoolIte b
  lt := match b with | true => (· < · : α → α → Prop) | false => (· < · : β → β → Prop)
  le_refl x := match b with | true => @le_refl α _ x | false => @le_refl β _ x
  le_trans x y z := match b with | true => @le_trans α _ x y z | false => @le_trans β _ x y z
  le_antisymm x y := match b with | true => @le_antisymm α _ x y | false => @le_antisymm β _ x y
  lt_iff_le_not_ge x y := match b with
    | true => @lt_iff_le_not_ge α _ x y | false => @lt_iff_le_not_ge β _ x y

/-- Scoped piecewise `Finite` instance on `if b then α else β` for `b : Bool`. -/
scoped instance instFiniteBoolIte {α β : Type u} [Finite α] [Finite β] (b : Bool) :
    Finite (if b then α else β) :=
  match b with | true => ‹Finite α› | false => ‹Finite β›

end BoolIteInstances

/-! ### 1. Order-Duality and Two-Color Poset Ramsey Numbers -/

section OrderDualRamsey

universe u v w z

/-- Dualizing order embeddings along an arbitrary order isomorphism `e : Q₁ ≃o Q₂ᵒᵈ` preserves
and reflects monochromatic induced poset copies. -/
theorem HasMonoPosetCopy.orderDual {P Q₁ Q₂ κ : Type*} [LE P] [LE Q₁] [LE Q₂]
    (e : Q₁ ≃o Q₂ᵒᵈ) (χ : Q₂ → κ) (c : κ) :
    HasMonoPosetCopy Pᵒᵈ (χ ∘ OrderDual.ofDual ∘ e) c ↔ HasMonoPosetCopy P χ c := by
  rw [hasMonoPosetCopy_iff, hasMonoPosetCopy_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨⟨fun x ↦ OrderDual.ofDual (e (g (OrderDual.toDual x))),
      fun _ _ h ↦ OrderDual.toDual.injective (g.injective (e.injective
        (OrderDual.ofDual.injective h)))⟩, fun {x y} ↦ ?_⟩, fun x ↦ hg (OrderDual.toDual x)⟩
    change e (g (OrderDual.toDual y)) ≤ e (g (OrderDual.toDual x)) ↔ x ≤ y
    rw [e.map_rel_iff, g.map_rel_iff]; rfl
  · rintro ⟨f, hf⟩
    let g : Pᵒᵈ ↪o Q₁ := ⟨⟨fun x ↦ e.symm (OrderDual.toDual (f (OrderDual.ofDual x))),
      fun _ _ h ↦ OrderDual.ofDual.injective (f.injective (OrderDual.toDual.injective
        (e.symm.injective h)))⟩, fun {x y} ↦ by
      change e.symm (OrderDual.toDual (f (OrderDual.ofDual x))) ≤
          e.symm (OrderDual.toDual (f (OrderDual.ofDual y))) ↔ x ≤ y
      rw [e.symm.map_rel_iff]
      change f (OrderDual.ofDual y) ≤ f (OrderDual.ofDual x) ↔ x ≤ y
      rw [f.map_rel_iff]; rfl⟩
    refine ⟨g, fun x ↦ ?_⟩
    have hg : g x = e.symm (OrderDual.toDual (f (OrderDual.ofDual x))) := rfl
    dsimp only [Function.comp_apply]
    rw [hg, e.apply_symm_apply, OrderDual.ofDual_toDual]
    exact hf (OrderDual.ofDual x)

/-- Host posets admitting an order isomorphism `e : Q₁ ≃o Q₂ᵒᵈ` satisfy the same poset Ramsey
property after dualizing every target poset. -/
theorem IsPosetRamseyOn.orderDual_iff {Q₁ Q₂ κ : Type*} [LE Q₁] [LE Q₂]
    (e : Q₁ ≃o Q₂ᵒᵈ) (P : κ → Type*) [∀ c, LE (P c)] :
    IsPosetRamseyOn Q₁ (fun c ↦ (P c)ᵒᵈ) ↔ IsPosetRamseyOn Q₂ P := by
  rw [isPosetRamseyOn_iff, isPosetRamseyOn_iff]
  constructor
  · intro h χ
    obtain ⟨c, hc⟩ := h (χ ∘ OrderDual.ofDual ∘ e)
    exact ⟨c, (HasMonoPosetCopy.orderDual e χ c).mp hc⟩
  · intro h χ
    let χ' : Q₂ → κ := fun q ↦ χ (e.symm (OrderDual.toDual q))
    obtain ⟨c, hc⟩ := h χ'
    have hcomp : χ' ∘ OrderDual.ofDual ∘ e = χ := by ext q; simp [χ']
    exact ⟨c, hcomp ▸ (HasMonoPosetCopy.orderDual e χ' c).mpr hc⟩

/-- Dualizing every target poset preserves the Boolean-lattice poset Ramsey property `IsPosetRamsey`
for every dimension `n`. -/
theorem isPosetRamsey_orderDual_iff (n : ℕ) {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    IsPosetRamsey n (fun c ↦ (P c)ᵒᵈ) ↔ IsPosetRamsey n P :=
  IsPosetRamseyOn.orderDual_iff (OrderIso.compl (Finset (Fin n))) P

/-- Multicolor Boolean-lattice poset Ramsey numbers are invariant under replacing every target
poset `P c` by its order dual `(P c)ᵒᵈ`. -/
theorem posetRamsey_orderDual {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    posetRamsey (fun c ↦ (P c)ᵒᵈ) = posetRamsey (fun c ↦ P c) := by
  simp only [posetRamsey_def]; congr 1; ext n; exact isPosetRamsey_orderDual_iff n P

/-- The 2-color poset Ramsey number of `(FanPoset 2)ᵒᵈ` against `Finset (Fin n)` equals that of
`FanPoset 2` against `Finset (Fin n)`. -/
theorem posetRamsey_bool_fanPoset_two_dual_eq (n : ℕ) :
    posetRamsey (fun b : Bool ↦ if b then (FanPoset 2)ᵒᵈ else Finset (Fin n)) =
      posetRamsey (fun b : Bool ↦ if b then FanPoset 2 else Finset (Fin n)) := by
  let e : ∀ b : Bool,
      (if b then (FanPoset 2)ᵒᵈ else Finset (Fin n)) ≃o
        (if b then FanPoset 2 else Finset (Fin n))ᵒᵈ := fun b ↦
    match b with | true => OrderIso.refl (FanPoset 2)ᵒᵈ | false => OrderIso.compl (Finset (Fin n))
  rw [posetRamsey_congr_poset e]
  exact posetRamsey_orderDual (fun b : Bool ↦ if b then FanPoset 2 else Finset (Fin n))

/-- The universe-polymorphic two-color poset Ramsey number $R(P, Q)$: the least $N \in \mathbb{N}$
such that every `Bool`-coloring (`true`/`false`) of `Finset (Fin N)` contains either a `true`
induced copy of `P` or a `false` induced copy of `Q`. -/
noncomputable def posetRamseyPair (P : Type u) (Q : Type v) [LE P] [LE Q] : ℕ :=
  sInf {N : ℕ | ∀ χ : Finset (Fin N) → Bool,
    HasMonoPosetCopy P χ true ∨ HasMonoPosetCopy Q χ false}

/-- Definitional unfolding of `Order.posetRamseyPair`. -/
theorem posetRamseyPair_def (P : Type u) (Q : Type v) [LE P] [LE Q] :
    posetRamseyPair P Q = sInf {N : ℕ | ∀ χ : Finset (Fin N) → Bool,
      HasMonoPosetCopy P χ true ∨ HasMonoPosetCopy Q χ false} := by rfl

private lemma isPosetRamsey_pair_iff_same_univ {P Q : Type u} [LE P] [LE Q] {N : ℕ} :
    IsPosetRamsey N (fun b : Bool ↦ if b then P else Q) ↔
      ∀ χ : Finset (Fin N) → Bool,
        HasMonoPosetCopy P χ true ∨ HasMonoPosetCopy Q χ false := by
  rw [isPosetRamsey_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · rcases h χ with ⟨false | true, hc⟩
    · exact Or.inr hc
    · exact Or.inl hc
  · rcases h χ with hc | hc
    · exact ⟨true, hc⟩
    · exact ⟨false, hc⟩

/-- Agreement of `Order.posetRamseyPair P Q` with `Order.posetRamsey` when `P` and `Q` share a
universe. -/
theorem posetRamseyPair_eq_posetRamsey (P Q : Type u) [LE P] [LE Q] :
    posetRamseyPair P Q = posetRamsey (fun b : Bool ↦ if b then P else Q) := by
  rw [posetRamseyPair_def, posetRamsey_def]; congr 1; ext N
  exact isPosetRamsey_pair_iff_same_univ.symm

/-- Order-isomorphism invariance of `Order.posetRamseyPair` across arbitrary universes. -/
theorem posetRamseyPair_congr {P₁ : Type u} {Q₁ : Type v} {P₂ : Type w} {Q₂ : Type z}
    [LE P₁] [LE Q₁] [LE P₂] [LE Q₂] (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) :
    posetRamseyPair P₁ Q₁ = posetRamseyPair P₂ Q₂ := by
  simp only [posetRamseyPair_def]; congr 1; ext n
  simp only [HasMonoPosetCopy.congr_left eP, HasMonoPosetCopy.congr_left eQ]

/-- Order-duality invariance $R(P^{\mathrm{op}}, Q^{\mathrm{op}}) = R(P, Q)$ for two-color poset
Ramsey numbers across arbitrary universes. -/
theorem posetRamseyPair_orderDual (P : Type u) (Q : Type v) [LE P] [LE Q] :
    posetRamseyPair Pᵒᵈ Qᵒᵈ = posetRamseyPair P Q := by
  simp only [posetRamseyPair_def]; congr 1; ext N
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · rcases h (χ ∘ OrderDual.ofDual ∘ OrderIso.compl (Finset (Fin N))) with hP | hQ
    · exact Or.inl ((HasMonoPosetCopy.orderDual (OrderIso.compl _) χ true).mp hP)
    · exact Or.inr ((HasMonoPosetCopy.orderDual (OrderIso.compl _) χ false).mp hQ)
  · let e := OrderIso.compl (Finset (Fin N))
    let χ' : Finset (Fin N) → Bool := fun S ↦ χ (e.symm (OrderDual.toDual S))
    have hcomp : χ' ∘ OrderDual.ofDual ∘ e = χ := by ext S; simp [χ']
    rcases h χ' with hP | hQ
    · exact Or.inl (hcomp ▸ (HasMonoPosetCopy.orderDual e χ' true).mpr hP)
    · exact Or.inr (hcomp ▸ (HasMonoPosetCopy.orderDual e χ' false).mpr hQ)

/-- Equality $R(F_2^{\mathrm{op}}, B_n) = R(F_2, B_n)$ for `Order.posetRamseyPair`. -/
theorem posetRamseyPair_fanPoset_two_dual_eq (n : ℕ) :
    posetRamseyPair (FanPoset 2)ᵒᵈ (Finset (Fin n)) =
      posetRamseyPair (FanPoset 2) (Finset (Fin n)) := by
  rw [posetRamseyPair_eq_posetRamsey, posetRamseyPair_eq_posetRamsey,
    posetRamsey_bool_fanPoset_two_dual_eq]

private lemma exists_type_zero_orderIso (P : Type u) [PartialOrder P] [Finite P] :
    ∃ (P₀ : Type) (_ : PartialOrder P₀) (_ : Finite P₀), Nonempty (P ≃o P₀) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  let instPO : PartialOrder (Fin m) := PartialOrder.lift e.symm e.symm.injective
  refine ⟨Fin m, instPO, inferInstance, ⟨{
    toEquiv := e
    map_rel_iff' := @fun x y ↦ by
      change @LE.le (Fin m) instPO.toLE (e x) (e y) ↔ x ≤ y
      change e.symm (e x) ≤ e.symm (e y) ↔ x ≤ y; simp }⟩⟩

/-- Every finite pair of partial orders admits a Ramsey-forcing dimension `N`. -/
theorem nonempty_posetRamseyPair_set (P : Type u) (Q : Type v)
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] :
    {N : ℕ | ∀ χ : Finset (Fin N) → Bool,
      HasMonoPosetCopy P χ true ∨ HasMonoPosetCopy Q χ false}.Nonempty := by
  obtain ⟨P₀, instP₀, hfinP₀, ⟨eP⟩⟩ := exists_type_zero_orderIso P
  obtain ⟨Q₀, instQ₀, hfinQ₀, ⟨eQ⟩⟩ := exists_type_zero_orderIso Q
  have hram := isPosetRamsey_posetRamsey (fun b : Bool ↦ if b then P₀ else Q₀)
  rw [isPosetRamsey_pair_iff_same_univ] at hram
  exact ⟨_, fun χ ↦ (hram χ).imp (HasMonoPosetCopy.congr_left eP).mpr
    (HasMonoPosetCopy.congr_left eQ).mpr⟩

/-- Upper-bound threshold characterization for `Order.posetRamseyPair`. -/
theorem posetRamseyPair_le_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] {N : ℕ} :
    posetRamseyPair P Q ≤ N ↔
      ∀ χ : Finset (Fin N) → Bool,
        HasMonoPosetCopy P χ true ∨ HasMonoPosetCopy Q χ false := by
  obtain ⟨P₀, instP₀, hfinP₀, ⟨eP⟩⟩ := exists_type_zero_orderIso P
  obtain ⟨Q₀, instQ₀, hfinQ₀, ⟨eQ⟩⟩ := exists_type_zero_orderIso Q
  rw [posetRamseyPair_congr eP eQ, posetRamseyPair_eq_posetRamsey, posetRamsey_le_iff,
    isPosetRamsey_pair_iff_same_univ]
  simp only [HasMonoPosetCopy.congr_left eP, HasMonoPosetCopy.congr_left eQ]

/-- Lower-bound threshold characterization for `Order.posetRamseyPair`. -/
theorem le_posetRamseyPair_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] {N : ℕ} :
    N ≤ posetRamseyPair P Q ↔
      ∀ m < N, ∃ χ : Finset (Fin m) → Bool,
        ¬ HasMonoPosetCopy P χ true ∧ ¬ HasMonoPosetCopy Q χ false := by
  obtain ⟨P₀, instP₀, hfinP₀, ⟨eP⟩⟩ := exists_type_zero_orderIso P
  obtain ⟨Q₀, instQ₀, hfinQ₀, ⟨eQ⟩⟩ := exists_type_zero_orderIso Q
  rw [posetRamseyPair_congr eP eQ, posetRamseyPair_eq_posetRamsey, le_posetRamsey_iff]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hnot := mt isPosetRamsey_pair_iff_same_univ.mpr (h m hm)
    push Not at hnot
    exact ⟨hnot.choose, mt (HasMonoPosetCopy.congr_left eP).mp hnot.choose_spec.1,
      mt (HasMonoPosetCopy.congr_left eQ).mp hnot.choose_spec.2⟩
  · rw [isPosetRamsey_pair_iff_same_univ]; push Not
    obtain ⟨χ, hP, hQ⟩ := h m hm
    exact ⟨χ, mt (HasMonoPosetCopy.congr_left eP).mpr hP,
      mt (HasMonoPosetCopy.congr_left eQ).mpr hQ⟩

/-- Monotonicity of `Order.posetRamseyPair` under target poset embeddings. -/
theorem posetRamseyPair_le_of_orderEmbedding {P₁ : Type u} {Q₁ : Type v}
    {P₂ : Type w} {Q₂ : Type z}
    [LE P₁] [LE Q₁] [PartialOrder P₂] [Finite P₂] [PartialOrder Q₂] [Finite Q₂]
    (fP : P₁ ↪o P₂) (fQ : Q₁ ↪o Q₂) :
    posetRamseyPair P₁ Q₁ ≤ posetRamseyPair P₂ Q₂ := by
  have hmem := Nat.sInf_mem (nonempty_posetRamseyPair_set P₂ Q₂)
  exact Nat.sInf_le fun χ ↦ (hmem χ).imp (·.of_orderEmbedding_left fP)
    (·.of_orderEmbedding_left fQ)

end OrderDualRamsey

/-! ### 2. Non-Trivial Posets -/

section NonTrivialPoset

private lemma hasPosetPattern_orderDual_iff {Q P : Type*} [LE Q] [LE P] :
    HasPosetPattern Qᵒᵈ Pᵒᵈ ↔ HasPosetPattern Q P := by
  rw [hasPosetPattern_iff_nonempty_orderEmbedding, hasPosetPattern_iff_nonempty_orderEmbedding]
  refine ⟨fun ⟨f⟩ ↦ ⟨⟨⟨fun x ↦ OrderDual.ofDual (f (OrderDual.toDual x)),
      fun _ _ h ↦ OrderDual.toDual.injective (f.injective (OrderDual.ofDual.injective h))⟩,
      fun {x y} ↦ ?_⟩⟩,
    fun ⟨f⟩ ↦ ⟨⟨⟨fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x)),
      fun _ _ h ↦ OrderDual.ofDual.injective (f.injective (OrderDual.toDual.injective h))⟩,
      fun {x y} ↦ ?_⟩⟩⟩
  · change f (OrderDual.toDual y) ≤ f (OrderDual.toDual x) ↔ x ≤ y; rw [f.map_rel_iff]; rfl
  · change f (OrderDual.ofDual y) ≤ f (OrderDual.ofDual x) ↔ x ≤ y; rw [f.map_rel_iff]; rfl

private lemma hasPosetPattern_orderDual_left_iff {Q P : Type*} [LE Q] [LE P] :
    HasPosetPattern Qᵒᵈ P ↔ HasPosetPattern Q Pᵒᵈ :=
  ((OrderIso.dualDual P).hasPosetPattern_iff).trans hasPosetPattern_orderDual_iff

/-- A relational type `P` is *non-trivial* (in the sense of Axenovich–Winter) if it contains an
induced copy of either the downward fan `FanPoset 2` or its order dual `(FanPoset 2)ᵒᵈ`. -/
def IsNonTrivialPoset (P : Type*) [LE P] : Prop :=
  HasPosetPattern (FanPoset 2) P ∨ HasPosetPattern (FanPoset 2)ᵒᵈ P

/-- Definitional unfolding of `Order.IsNonTrivialPoset`. -/
theorem isNonTrivialPoset_def (P : Type*) [LE P] :
    IsNonTrivialPoset P =
      (HasPosetPattern (FanPoset 2) P ∨ HasPosetPattern (FanPoset 2)ᵒᵈ P) := rfl

/-- Characterization of `Order.IsNonTrivialPoset`. -/
@[simp, grind =]
theorem isNonTrivialPoset_iff {P : Type*} [LE P] :
    IsNonTrivialPoset P ↔
      HasPosetPattern (FanPoset 2) P ∨ HasPosetPattern (FanPoset 2)ᵒᵈ P := Iff.rfl

/-- `Order.IsNonTrivialPoset` is covariant under order embeddings. -/
theorem IsNonTrivialPoset.of_orderEmbedding {P Q : Type*} [LE P] [LE Q]
    (f : P ↪o Q) (hP : IsNonTrivialPoset P) : IsNonTrivialPoset Q :=
  hP.imp (HasPosetPattern.of_orderEmbedding f) (HasPosetPattern.of_orderEmbedding f)

/-- `Order.IsNonTrivialPoset` is monotone under `Order.HasPosetPattern`. -/
theorem IsNonTrivialPoset.mono {P Q : Type*} [LE P] [LE Q]
    (hPQ : HasPosetPattern P Q) (hP : IsNonTrivialPoset P) : IsNonTrivialPoset Q :=
  hP.imp (fun h ↦ h.trans hPQ) (fun h ↦ h.trans hPQ)

end NonTrivialPoset

end Order

namespace OrderIso

/-- `Order.IsNonTrivialPoset` is invariant under order isomorphism. -/
theorem isNonTrivialPoset_iff {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    Order.IsNonTrivialPoset P ↔ Order.IsNonTrivialPoset Q :=
  or_congr e.hasPosetPattern_iff e.hasPosetPattern_iff

end OrderIso

namespace Order

section NonTrivialPoset

/-- `Order.IsNonTrivialPoset` is invariant under passing to the order dual `Pᵒᵈ`. -/
theorem isNonTrivialPoset_orderDual_iff {P : Type*} [LE P] :
    IsNonTrivialPoset Pᵒᵈ ↔ IsNonTrivialPoset P := by
  rw [isNonTrivialPoset_iff, isNonTrivialPoset_iff, or_comm]
  exact or_congr hasPosetPattern_orderDual_iff hasPosetPattern_orderDual_left_iff.symm

/-- Every relational type containing an induced `Order.NPoset` pattern is non-trivial. -/
theorem isNonTrivialPoset_of_hasPosetPattern_nPoset {P : Type*} [LE P]
    (hP : HasPosetPattern NPoset P) : IsNonTrivialPoset P := by
  left
  refine HasPosetPattern.trans ?_ hP
  rw [hasPosetPattern_iff_nonempty_orderEmbedding]
  let f : FanPoset 2 → NPoset
    | .leaf 0 => NPoset.of 0
    | .leaf 1 => NPoset.of 1
    | .top => NPoset.of 2
  refine ⟨⟨⟨f, fun x y hxy ↦ ?_⟩, fun {x y} ↦ ?_⟩⟩
  · cases x with
    | leaf i =>
      cases y with
      | leaf j => fin_cases i <;> fin_cases j <;> simp_all [f]
      | top => fin_cases i <;> simp_all [f]
    | top =>
      cases y with
      | leaf j => fin_cases j <;> simp_all [f]
      | top => rfl
  · change f x ≤ f y ↔ x ≤ y
    cases x with
    | leaf i =>
      cases y with
      | leaf j => fin_cases i <;> fin_cases j <;> simp [f, NPoset.le_iff]
      | top => fin_cases i <;> simp [f, NPoset.le_iff]
    | top =>
      cases y with
      | leaf j => fin_cases j <;> simp [f, NPoset.le_iff]
      | top => simp

/-- The four-element $N$-poset `Order.NPoset` is non-trivial. -/
theorem isNonTrivialPoset_nPoset : IsNonTrivialPoset NPoset :=
  isNonTrivialPoset_of_hasPosetPattern_nPoset (HasPosetPattern.refl NPoset)

/-- Every linear order fails `Order.IsNonTrivialPoset`. -/
theorem not_isNonTrivialPoset_of_linearOrder {P : Type*} [LinearOrder P] :
    ¬ IsNonTrivialPoset P := by
  rw [isNonTrivialPoset_iff, hasPosetPattern_orderDual_left_iff]
  rintro (h | h)
  · exact isPosetPatternFree_fanPoset_of_linearOrder (P := P) (by decide) h
  · exact isPosetPatternFree_fanPoset_of_linearOrder (P := Pᵒᵈ) (by decide) h

end NonTrivialPoset

/-! ### 3. Axenovich–Winter Non-Trivial Poset Ramsey Lower Bound -/

section LowerBoundNumerical

private lemma not_isPosetRamsey_fanPoset_two_self (n : ℕ) :
    ¬ IsPosetRamsey n (fun b : Bool ↦ if b then FanPoset 2 else Finset (Fin n)) := by
  intro hRam
  let χ : Finset (Fin n) → Bool := fun S ↦ decide (S = Finset.univ)
  obtain ⟨b, f, hf⟩ := hRam χ
  cases b
  · let f' : Finset (Fin n) ↪o Finset (Fin n) := f
    have hf' : ∀ S : Finset (Fin n), χ (f' S) = false := hf
    have himg : (Finset.univ : Finset (Finset (Fin n))).image f' ⊆
        (Finset.univ : Finset (Finset (Fin n))).erase Finset.univ := fun A hA ↦ by
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hA
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have hcol := hf' S
      simp only [χ, heq, decide_true] at hcol
      exact Bool.false_ne_true hcol.symm
    have hcard := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ f'.injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin] at hcard
    have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  · let f' : FanPoset 2 ↪o Finset (Fin n) := f
    have hf' : ∀ x : FanPoset 2, χ (f' x) = true := hf
    have h0 := hf' (.leaf 0)
    have h1 := hf' (.leaf 1)
    simp only [χ, decide_eq_true_eq] at h0 h1
    cases f'.injective (h0.trans h1.symm)

private lemma div_logb_le_one_of_pow_le {n : ℕ} (hn : 2 ≤ n) (a d : ℕ) (hd : 1 ≤ d)
    (hpow : 2 ^ a ≤ n ^ d) (hmul : d * n ≤ 15 * a) :
    (n : ℝ) / (15 * Real.logb 2 n) ≤ 1 := by
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hn_gt
  rw [div_le_one (by positivity)]
  have hpowR : (2 : ℝ) ^ (a : ℝ) ≤ ((n : ℝ) ^ d) := by exact_mod_cast hpow
  have ha_le : (a : ℝ) ≤ (d : ℝ) * Real.logb 2 n := by
    have h := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (n : ℝ) ^ d)).mpr hpowR
    rwa [Real.logb_pow] at h
  have hdn : (d : ℝ) * (n : ℝ) ≤ 15 * (a : ℝ) := by exact_mod_cast hmul
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  nlinarith

private lemma div_logb_le_one_of_le_99 {n : ℕ} (hn2 : 2 ≤ n) (hn99 : n ≤ 99) :
    (n : ℝ) / (15 * Real.logb 2 n) ≤ 1 := by
  by_cases h15 : n ≤ 15
  · exact div_logb_le_one_of_pow_le hn2 1 1 (by omega) (by rw [pow_one, pow_one]; exact hn2)
      (by omega)
  · by_cases h60 : n ≤ 60
    · exact div_logb_le_one_of_pow_le hn2 4 1 (by omega) (by rw [pow_one]; norm_num; omega)
        (by omega)
    · by_cases h75 : n ≤ 75
      · exact div_logb_le_one_of_pow_le hn2 5 1 (by omega) (by rw [pow_one]; norm_num; omega)
          (by omega)
      · by_cases h90 : n ≤ 90
        · exact div_logb_le_one_of_pow_le hn2 6 1 (by omega) (by rw [pow_one]; norm_num; omega)
            (by omega)
        · by_cases h97 : n ≤ 97
          · have h91 : 91 ≤ n := by omega
            exact div_logb_le_one_of_pow_le hn2 13 2 (by omega) (by nlinarith) (by omega)
          · have h98 : 98 ≤ n := by omega
            have h98_5 : 2 ^ 33 ≤ 98 ^ 5 := by norm_num
            exact div_logb_le_one_of_pow_le hn2 33 5 (by omega)
              (h98_5.trans (Nat.pow_le_pow_left h98 5)) (by omega)

private lemma pow_15_le_two_pow_of_100_le {n : ℕ} (hn : 100 ≤ n) : n ^ 15 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hbase : 100 ^ 3 ≤ 2 ^ 20 := by norm_num
    calc 100 ^ 15 = (100 ^ 3) ^ 5 := by ring
      _ ≤ (2 ^ 20) ^ 5 := Nat.pow_le_pow_left hbase 5
      _ = 2 ^ 100 := by ring
  | @succ m hm ih =>
    have h101 : 101 ^ 15 ≤ 2 * 100 ^ 15 := by norm_num
    have hpow : (100 * (m + 1)) ^ 15 ≤ (101 * m) ^ 15 := Nat.pow_le_pow_left (by omega) 15
    have hmul : 100 ^ 15 * (m + 1) ^ 15 ≤ 100 ^ 15 * (2 * m ^ 15) := by
      calc 100 ^ 15 * (m + 1) ^ 15 = (100 * (m + 1)) ^ 15 := by ring
        _ ≤ (101 * m) ^ 15 := hpow
        _ = 101 ^ 15 * m ^ 15 := by ring
        _ ≤ (2 * 100 ^ 15) * m ^ 15 := Nat.mul_le_mul_right _ h101
        _ = 100 ^ 15 * (2 * m ^ 15) := by ring
    calc (m + 1) ^ 15 ≤ 2 * m ^ 15 := Nat.le_of_mul_le_mul_left hmul (by positivity)
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma fifteen_mul_logb_le_of_100_le {n : ℕ} (hn : 100 ≤ n) :
    15 * Real.logb 2 n ≤ n := by
  have hpow : (n : ℝ) ^ 15 ≤ (2 : ℝ) ^ (n : ℝ) := by
    exact_mod_cast pow_15_le_two_pow_of_100_le hn
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow
  rwa [Real.logb_pow] at h

private lemma ninetyNine_lt_fifteen_mul_logb {n : ℕ} (hn : 100 ≤ n) :
    (99 : ℝ) < 15 * Real.logb 2 n := by
  have hpow : (2 : ℝ) ^ (33 : ℝ) < (n : ℝ) ^ 5 := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 2 ^ 33 < 100 ^ 5) (Nat.pow_le_pow_left hn 5)
  have h := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow
  rw [Real.logb_pow] at h
  norm_num at h
  linarith

private lemma one_le_floor_div_logb {n : ℕ} (hn : 100 ≤ n) :
    1 ≤ Nat.floor ((n : ℝ) / (15 * Real.logb 2 n)) := by
  have hlog : 0 < 15 * Real.logb 2 n := lt_trans (by norm_num) (ninetyNine_lt_fifteen_mul_logb hn)
  exact (Nat.le_floor_iff (div_nonneg (by positivity) hlog.le)).mpr
    (by simpa using (one_le_div hlog).mpr (fifteen_mul_logb_le_of_100_le hn))

private lemma k_le_choose_half_b (k : ℕ) :
    k ≤ (2 * Nat.clog 2 k + 2).choose ((2 * Nat.clog 2 k + 2) / 2) := by
  let c : ℕ := Nat.clog 2 k
  have hk_pow : k ≤ 2 ^ c := Nat.le_pow_clog (by decide) k
  have htwo : 2 * c + 3 ≤ 4 * 2 ^ c := by
    induction c with
    | zero => norm_num
    | succ m ih =>
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega
  have hpow_eq : (4 * 2 ^ c) * 2 ^ c = 2 ^ (2 * c + 2) := by
    rw [show 2 * c + 2 = (c + c) + 2 by omega, pow_add, pow_add]
    norm_num
    ring
  have hmul : (2 * c + 3) * 2 ^ c ≤ (2 * c + 3) * (2 * c + 2).choose ((2 * c + 2) / 2) :=
    calc (2 * c + 3) * 2 ^ c ≤ (4 * 2 ^ c) * 2 ^ c := Nat.mul_le_mul_right _ htwo
      _ = 2 ^ (2 * c + 2) := hpow_eq
      _ ≤ (2 * c + 2 + 1) * (2 * c + 2).choose ((2 * c + 2) / 2) :=
          Finset.two_pow_le_succ_mul_choose_half (2 * c + 2)
      _ = (2 * c + 3) * (2 * c + 2).choose ((2 * c + 2) / 2) := by ring
  exact hk_pow.trans (Nat.le_of_mul_le_mul_left hmul (by omega))

private lemma k_mul_one_add_b_le {n k : ℕ} (hn : 100 ≤ n)
    (hk_le : (k : ℝ) ≤ (n : ℝ) / (15 * Real.logb 2 n)) :
    k * (1 + (2 * Nat.clog 2 k + 2)) ≤ 14 * n / 100 := by
  rcases le_or_gt k 1 with hk1 | hk2
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> [simp; (norm_num; omega)]
  · let c : ℕ := Nat.clog 2 k
    have hc1 : 1 ≤ c := Nat.clog_pos (by decide) hk2
    have hpow_lt : 2 ^ (c - 1) < k :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : c - 1 < c)
    have h99 : (99 : ℝ) < 15 * Real.logb 2 n := ninetyNine_lt_fifteen_mul_logb hn
    have hpowR : (2 : ℝ) ^ (c - 1 : ℕ) < (n : ℝ) / 99 := by
      have hdiv : (n : ℝ) / (15 * Real.logb 2 n) < (n : ℝ) / 99 :=
        div_lt_div_of_pos_left (by positivity) (by norm_num) h99
      have hpow_k : ((2 ^ (c - 1) : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hpow_lt
      simpa using lt_trans hpow_k (lt_of_le_of_lt hk_le hdiv)
    have hpow_c5 : (2 : ℝ) ^ ((c + 5 : ℕ) : ℝ) < (n : ℝ) := by
      have hexp : (c + 5 : ℕ) = 6 + (c - 1) := by omega
      calc (2 : ℝ) ^ ((c + 5 : ℕ) : ℝ) = ((2 ^ (c + 5) : ℕ) : ℝ) := by norm_cast
        _ = (64 : ℝ) * (2 : ℝ) ^ (c - 1 : ℕ) := by rw [hexp, pow_add]; norm_num
        _ < (99 : ℝ) * (2 : ℝ) ^ (c - 1 : ℕ) := by
            have : (0 : ℝ) < (2 : ℝ) ^ (c - 1 : ℕ) := by positivity
            linarith
        _ < (n : ℝ) := by linarith
    have hc5_log : (c : ℝ) + 5 < Real.logb 2 n := by
      have h := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow_c5
      push_cast at h
      exact h
    have hk_prod : (k : ℝ) * (15 * Real.logb 2 n) ≤ (n : ℝ) :=
      (le_div_iff₀ (lt_trans (by norm_num) h99)).mp hk_le
    have hlin : 100 * (1 + (2 * (c : ℝ) + 2)) ≤ 14 * (15 * Real.logb 2 n) := by linarith
    have hmul_R : ((k * (1 + (2 * c + 2)) * 100 : ℕ) : ℝ) ≤ ((14 * n : ℕ) : ℝ) := by
      push_cast
      calc (k : ℝ) * (1 + (2 * (c : ℝ) + 2)) * 100
          = (k : ℝ) * (100 * (1 + (2 * (c : ℝ) + 2))) := by ring
        _ ≤ (k : ℝ) * (14 * (15 * Real.logb 2 n)) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = 14 * ((k : ℝ) * (15 * Real.logb 2 n)) := by ring
        _ ≤ 14 * (n : ℝ) := mul_le_mul_of_nonneg_left hk_prod (by norm_num)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by exact_mod_cast hmul_R)

private lemma choose_mul_pow_le_choose_mul_pow {a b m : ℕ} (hab : a ≤ b) :
    a.choose m * b ^ m ≤ b.choose m * a ^ m := by
  by_cases hma : a < m
  · rw [Nat.choose_eq_zero_of_lt hma, zero_mul]; exact Nat.zero_le _
  · have hdesc : a.descFactorial m * b ^ m ≤ b.descFactorial m * a ^ m := by
      induction m with
      | zero => simp
      | @succ m ih =>
        have hsub : (a - m) * b ≤ (b - m) * a := by
          zify [show m ≤ a by omega, show m ≤ b by omega]; nlinarith
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
        calc (a - m) * a.descFactorial m * (b ^ m * b)
            = (a.descFactorial m * b ^ m) * ((a - m) * b) := by ring
          _ ≤ (b.descFactorial m * a ^ m) * ((b - m) * a) := Nat.mul_le_mul (ih (by omega)) hsub
          _ = (b - m) * b.descFactorial m * (a ^ m * a) := by ring
    have hmul : Nat.factorial m * (a.choose m * b ^ m) ≤
        Nat.factorial m * (b.choose m * a ^ m) := by
      calc Nat.factorial m * (a.choose m * b ^ m)
          = (Nat.factorial m * a.choose m) * b ^ m := by ring
        _ = a.descFactorial m * b ^ m := by rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ b.descFactorial m * a ^ m := hdesc
        _ = (Nat.factorial m * b.choose m) * a ^ m := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = Nat.factorial m * (b.choose m * a ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos m)

private lemma pow_half_m0_mul_choose_le {n u : ℕ} (hn : 100 ≤ n) (hu : 86 * n / 100 ≤ u) :
    2 ^ ((42 * n / 100) / 2) * (56 * n / 100).choose (42 * n / 100) ≤
      u.choose (42 * n / 100) := by
  let a : ℕ := 56 * n / 100
  let b' : ℕ := 86 * n / 100
  let m₀ : ℕ := 42 * n / 100
  have ha_le_b' : a ≤ b' := Nat.div_le_div_right (by omega)
  have ha_pos : 0 < a := by
    have : 56 ≤ a := (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by omega)
    omega
  have hsq : 2 * a ^ 2 ≤ b' ^ 2 := by
    have ha_mul : 100 * a ≤ 56 * n :=
      (mul_comm 100 a).trans_le (Nat.div_mul_le_self (56 * n) 100)
    have hb'_mul : 86 * n ≤ 100 * b' + 99 := by
      have := Nat.div_add_mod (86 * n) 100
      have := Nat.mod_lt (86 * n) (by decide : 0 < 100)
      omega
    have h85 : 85 * n ≤ 100 * b' := by omega
    have hmul : 100 ^ 2 * (2 * a ^ 2) ≤ 100 ^ 2 * b' ^ 2 := by
      calc 100 ^ 2 * (2 * a ^ 2) = 2 * (100 * a) ^ 2 := by ring
        _ ≤ 2 * (56 * n) ^ 2 := by nlinarith
        _ = 6272 * n ^ 2 := by ring
        _ ≤ 7225 * n ^ 2 := by nlinarith
        _ = (85 * n) ^ 2 := by ring
        _ ≤ (100 * b') ^ 2 := Nat.pow_le_pow_left h85 2
        _ = 100 ^ 2 * b' ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  have hpow : 2 ^ (m₀ / 2) * a ^ m₀ ≤ b' ^ m₀ := by
    have hhalf := Nat.pow_le_pow_left hsq (m₀ / 2)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hhalf
    have hrem : a ^ (m₀ % 2) ≤ b' ^ (m₀ % 2) := Nat.pow_le_pow_left ha_le_b' (m₀ % 2)
    have hm_split : 2 * (m₀ / 2) + m₀ % 2 = m₀ := Nat.div_add_mod m₀ 2
    calc 2 ^ (m₀ / 2) * a ^ m₀
        = (2 ^ (m₀ / 2) * a ^ (2 * (m₀ / 2))) * a ^ (m₀ % 2) := by
          rw [mul_assoc, ← pow_add, hm_split]
      _ ≤ b' ^ (2 * (m₀ / 2)) * b' ^ (m₀ % 2) := Nat.mul_le_mul hhalf hrem
      _ = b' ^ m₀ := by rw [← pow_add, hm_split]
  have hmul : a ^ m₀ * (2 ^ (m₀ / 2) * a.choose m₀) ≤ a ^ m₀ * b'.choose m₀ := by
    calc a ^ m₀ * (2 ^ (m₀ / 2) * a.choose m₀) = a.choose m₀ * (2 ^ (m₀ / 2) * a ^ m₀) := by ring
      _ ≤ a.choose m₀ * b' ^ m₀ := Nat.mul_le_mul_left _ hpow
      _ ≤ b'.choose m₀ * a ^ m₀ := choose_mul_pow_le_choose_mul_pow ha_le_b'
      _ = a ^ m₀ * b'.choose m₀ := by ring
  exact (Nat.le_of_mul_le_mul_left hmul (pow_pos ha_pos m₀)).trans (Nat.choose_le_choose m₀ hu)

private lemma choose_sq_lt_two_pow_half_m0 {n k : ℕ} (hn : 100 ≤ n)
    (hk_le : (k : ℝ) ≤ (n : ℝ) / (15 * Real.logb 2 n)) :
    ((n + k).choose k) ^ 2 < 2 ^ ((42 * n / 100) / 2) := by
  have hk_lt_n : k ≤ n := by
    have h99 := ninetyNine_lt_fifteen_mul_logb hn
    exact_mod_cast hk_le.trans (div_le_self (by positivity) (by linarith))
  have hchoose_le : ((n + k).choose k) ^ 2 ≤ (n + k) ^ (2 * k) := by
    calc ((n + k).choose k) ^ 2 ≤ ((n + k) ^ k) ^ 2 :=
          Nat.pow_le_pow_left (Nat.choose_le_pow (n + k) k) 2
      _ = (n + k) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hm0_half : (n : ℝ) / 5 ≤ (((42 * n / 100) / 2 : ℕ) : ℝ) := by
    have heq : (42 * n / 100) / 2 = 21 * n / 100 := by
      rw [Nat.div_div_eq_div_mul, show 42 * n = 2 * (21 * n) by ring,
        show 100 * 2 = 2 * 100 by ring, Nat.mul_div_mul_left _ _ (by decide)]
    rw [heq]
    have hdiv : 21 * n ≤ 100 * (21 * n / 100) + 99 := by
      have := Nat.div_add_mod (21 * n) 100
      have := Nat.mod_lt (21 * n) (by decide : 0 < 100)
      omega
    have h20R : 20 * (n : ℝ) ≤ 100 * ((21 * n / 100 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 20 * n ≤ 100 * (21 * n / 100))
    linarith
  have hlog_n6 : (6 : ℝ) < Real.logb 2 n :=
    (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
      (by exact_mod_cast (by omega : 2 ^ 6 < n))
  have hlog_N : Real.logb 2 ((n + k : ℕ) : ℝ) ≤ (7 / 6) * Real.logb 2 n := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (by exact_mod_cast (by omega : n + k ≤ 2 * n) : ((n + k : ℕ) : ℝ) ≤ 2 * (n : ℝ))
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hk_log : (2 * (k : ℝ)) * Real.logb 2 ((n + k : ℕ) : ℝ) < (n : ℝ) / 5 := by
    have hprod : (k : ℝ) * Real.logb 2 n ≤ (n : ℝ) / 15 := by
      have h99 := ninetyNine_lt_fifteen_mul_logb hn
      have h1 := (le_div_iff₀ (by linarith : 0 < 15 * Real.logb 2 n)).mp hk_le
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 15)]
      linarith
    have hbound := mul_le_mul_of_nonneg_left hlog_N (by positivity : 0 ≤ 2 * (k : ℝ))
    have h745 : (2 * (k : ℝ)) * ((7 / 6) * Real.logb 2 n) ≤ (7 / 45) * (n : ℝ) := by
      calc (2 * (k : ℝ)) * ((7 / 6) * Real.logb 2 n)
          = (7 / 3) * ((k : ℝ) * Real.logb 2 n) := by ring
        _ ≤ (7 / 3) * ((n : ℝ) / 15) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = (7 / 45) * (n : ℝ) := by ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  have hlog_pow : Real.logb 2 (((n + k : ℕ) : ℝ) ^ (2 * k)) < (((42 * n / 100) / 2 : ℕ) : ℝ) := by
    rw [Real.logb_pow]
    push_cast at hk_log ⊢
    exact lt_of_lt_of_le hk_log hm0_half
  have hpowR : (((n + k) ^ (2 * k) : ℕ) : ℝ) < ((2 ^ ((42 * n / 100) / 2) : ℕ) : ℝ) := by
    have h1 := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < ((n + k : ℕ) : ℝ) ^ (2 * k))).mp hlog_pow
    simpa [← Real.rpow_natCast] using h1
  exact lt_of_le_of_lt hchoose_le (by exact_mod_cast hpowR)

end LowerBoundNumerical

section ShrubConstruction

private def groundCompl {N k : ℕ} (Y : {Y : Finset (Fin N) // Y.card = k}) : Finset (Fin N) :=
  Y.valᶜ

private lemma card_groundCompl {n k : ℕ} (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) :
    (groundCompl Y).card = n := by
  rw [groundCompl, Finset.card_compl, Fintype.card_fin, Y.property]; omega

private noncomputable def blockSub {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (i : Fin k) : Finset (Fin (n + k)) :=
  let e : Fin n ≃ groundCompl Y := ((groundCompl Y).equivFinOfCardEq (card_groundCompl Y)).symm
  Finset.univ.image fun j : Fin b ↦ (e ⟨i.val * b + j.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hj : j.val < b := j.isLt
    nlinarith⟩).val

private lemma blockSub_subset {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (i : Fin k) :
    blockSub hkb Y i ⊆ groundCompl Y := by
  intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact Subtype.coe_prop _

private lemma blockSub_card {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (i : Fin k) :
    (blockSub hkb Y i).card = b := by
  dsimp only [blockSub]
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro j₁ j₂ hj
  let e : Fin n ≃ groundCompl Y := ((groundCompl Y).equivFinOfCardEq (card_groundCompl Y)).symm
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.injective (Subtype.ext hj))))

private lemma blockSub_disjoint {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    Disjoint (blockSub hkb Y i₁) (blockSub hkb Y i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hx₂
  let e : Fin n ≃ groundCompl Y := ((groundCompl Y).equivFinOfCardEq (card_groundCompl Y)).symm
  have hval := congrArg Fin.val (e.injective (Subtype.ext hj₂))
  have hj₁lt : j₁.val < b := j₁.isLt; have hj₂lt : j₂.val < b := j₂.isLt
  refine hne (Fin.ext ?_)
  rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · have : i₁.val + 1 ≤ i₂.val := hlt; nlinarith
  · exact heq
  · have : i₂.val + 1 ≤ i₁.val := hgt; nlinarith

private noncomputable def blockUnion {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) : Finset (Fin (n + k)) :=
  Finset.univ.biUnion (blockSub hkb Y)

private lemma blockUnion_subset {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) :
    blockUnion hkb Y ⊆ groundCompl Y :=
  Finset.biUnion_subset.mpr fun i _ ↦ blockSub_subset hkb Y i

private lemma blockUnion_card {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) :
    (blockUnion hkb Y).card = k * b := by
  rw [blockUnion, Finset.card_biUnion (fun _ _ _ _ hne ↦ blockSub_disjoint hkb Y hne)]
  simp [blockSub_card]

private noncomputable def alphaMap {n k b : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (i : Fin k) :
    Fin k ↪ ↥((blockSub hkb Y i).powersetCard (b / 2)) :=
  let s := (blockSub hkb Y i).powersetCard (b / 2)
  have hs_ge : k ≤ s.card := by rw [Finset.card_powersetCard, blockSub_card]; exact hk_choose
  (Fin.castLEEmb hs_ge).trans (s.equivFinOfCardEq rfl).symm.toEmbedding

private noncomputable def unitReservoir {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) : Finset (Fin (n + k)) :=
  groundCompl Y \ blockUnion hkb Y

private lemma card_unitReservoir {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) :
    (unitReservoir hkb Y).card = n - k * b := by
  rw [unitReservoir, Finset.card_sdiff_of_subset (blockUnion_subset hkb Y),
    card_groundCompl, blockUnion_card]

private noncomputable def badMask {n k b : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (X₂ : Finset (Fin (n + k))) :
    Finset (Fin (n + k)) :=
  X₂ ∪ Y.val ∪ blockUnion hkb Y

private lemma card_badMask_le {n k b m₀ : ℕ} (hkb : k * b ≤ n)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) {X₂ : Finset (Fin (n + k))}
    (hX₂ : X₂ ∈ (unitReservoir hkb Y).powersetCard m₀) :
    (badMask hkb Y X₂).card ≤ m₀ + k * (1 + b) := by
  calc (badMask hkb Y X₂).card
      ≤ (X₂ ∪ Y.val).card + (blockUnion hkb Y).card := Finset.card_union_le _ _
    _ ≤ X₂.card + Y.val.card + (blockUnion hkb Y).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = m₀ + k + k * b := by
        rw [(Finset.mem_powersetCard.mp hX₂).2, Y.property, blockUnion_card]
    _ = m₀ + k * (1 + b) := by ring

private lemma list_nodup_length_le {N k : ℕ} {Y : {Y : Finset (Fin N) // Y.card = k}}
    {L : List Y.val} (hL : L.Nodup) : L.length ≤ k := by
  calc L.length = (L.map Subtype.val).toFinset.card := by
        rw [List.toFinset_card_of_nodup (hL.map Subtype.val_injective), List.length_map]
    _ ≤ Y.val.card := Finset.card_le_card fun z hz ↦ by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz); exact w.property
    _ = k := Y.property

private noncomputable def shrubXPart {n k b : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (X₂ : Finset (Fin (n + k)))
    (L : List Y.val) (hL : L.Nodup) : Finset (Fin (n + k)) :=
  let eY : Y.val ≃ Fin k := Y.val.equivFinOfCardEq Y.property
  have hLen : L.length ≤ k := list_nodup_length_le hL
  X₂ ∪ Finset.univ.biUnion fun i : Fin L.length ↦
    (alphaMap hkb hk_choose Y ⟨i.val, lt_of_lt_of_le i.isLt hLen⟩ (eY (L[i.val]'i.isLt))).val

private noncomputable def shrubElem {n k b : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (X₂ : Finset (Fin (n + k)))
    (L : List Y.val) (hL : L.Nodup) : Finset (Fin (n + k)) :=
  shrubXPart hkb hk_choose Y X₂ L hL ∪ (L.map Subtype.val).toFinset

private lemma shrubXPart_subset_groundCompl {n k b m₀ : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) {X₂ : Finset (Fin (n + k))}
    (hX₂ : X₂ ∈ (unitReservoir hkb Y).powersetCard m₀) (L : List Y.val) (hL : L.Nodup) :
    shrubXPart hkb hk_choose Y X₂ L hL ⊆ groundCompl Y := by
  refine Finset.union_subset ((Finset.mem_powersetCard.mp hX₂).1.trans Finset.sdiff_subset) ?_
  refine Finset.biUnion_subset.mpr fun i _ ↦ ?_
  exact (Finset.mem_powersetCard.mp (Subtype.coe_prop _)).1.trans (blockSub_subset hkb Y _)

private lemma shrubElem_subset_badMask {n k b : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (X₂ : Finset (Fin (n + k)))
    (L : List Y.val) (hL : L.Nodup) :
    shrubElem hkb hk_choose Y X₂ L hL ⊆ badMask hkb Y X₂ := by
  refine Finset.union_subset (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_left) ?_) ?_
  · refine Finset.biUnion_subset.mpr fun i _ ↦ ?_
    exact (Finset.mem_powersetCard.mp (Subtype.coe_prop _)).1.trans
      ((Finset.subset_biUnion_of_mem (blockSub hkb Y) (Finset.mem_univ _)).trans
        Finset.subset_union_right)
  · intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact Finset.subset_union_left (Finset.subset_union_right z.property)

private lemma x₂_subset_shrubElem {n k b : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (X₂ : Finset (Fin (n + k)))
    (L : List Y.val) (hL : L.Nodup) :
    X₂ ⊆ shrubElem hkb hk_choose Y X₂ L hL :=
  Finset.subset_union_left.trans Finset.subset_union_left

private lemma shrubElem_inter_blockSub {n k b m₀ : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) {X₂ : Finset (Fin (n + k))}
    (hX₂ : X₂ ∈ (unitReservoir hkb Y).powersetCard m₀)
    (L : List Y.val) (hL : L.Nodup) (i : Fin k) :
    shrubElem hkb hk_choose Y X₂ L hL ∩ blockSub hkb Y i =
      if hi : i.val < L.length then
        (alphaMap hkb hk_choose Y i (Y.val.equivFinOfCardEq Y.property (L[i.val]'hi))).val
      else ∅ := by
  ext x
  simp only [Finset.mem_inter, shrubElem, shrubXPart, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hx | ⟨z, _, rfl⟩, hxb⟩
    · rcases hx with hx₂ | ⟨j, hj⟩
      · exfalso
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hX₂).1 hx₂)).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxb⟩)
      · have hxj := (Finset.mem_powersetCard.mp (Subtype.coe_prop _)).1 hj
        have hLen : L.length ≤ k := list_nodup_length_le hL
        have hij : (⟨j.val, lt_of_lt_of_le j.isLt hLen⟩ : Fin k) = i := by
          by_contra hne; exact Finset.disjoint_left.mp (blockSub_disjoint hkb Y hne) hxj hxb
        have hiL : i.val < L.length := by have := congrArg Fin.val hij; dsimp at this; omega
        have hj_eq : j = ⟨i.val, hiL⟩ := Fin.ext (by
          simpa using (congrArg Fin.val hij :
              (⟨j.val, lt_of_lt_of_le j.isLt hLen⟩ : Fin k).val = i.val))
        subst hj_eq
        simp only [hiL, ↓reduceDIte]
        exact hj
    · exact ((Finset.mem_compl.mp (blockSub_subset hkb Y i hxb)) z.property).elim
  · intro hx
    split_ifs at hx with hiL
    · refine ⟨Or.inl (Or.inr ⟨⟨i.val, hiL⟩, hx⟩), ?_⟩
      exact (Finset.mem_powersetCard.mp (Subtype.coe_prop _)).1 hx
    · exact (Finset.notMem_empty x hx).elim

private lemma shrubElem_subset_iff_prefix {n k b m₀ : ℕ} (hkb : k * b ≤ n)
    (hb : 2 ≤ b) (hk_choose : k ≤ b.choose (b / 2))
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) {X₂ : Finset (Fin (n + k))}
    (hX₂ : X₂ ∈ (unitReservoir hkb Y).powersetCard m₀)
    {L₁ L₂ : List Y.val} (hL₁ : L₁.Nodup) (hL₂ : L₂.Nodup) :
    shrubElem hkb hk_choose Y X₂ L₁ hL₁ ⊆ shrubElem hkb hk_choose Y X₂ L₂ hL₂ ↔
      ∃ _ : L₁.length ≤ L₂.length, ∀ (i : ℕ) (hi : i < L₁.length), L₁[i] = L₂[i] := by
  have hLen₁ : L₁.length ≤ k := list_nodup_length_le hL₁
  constructor
  · intro hsub
    have hagree : ∀ i (_hi : i < L₁.length), ∃ hi₂ : i < L₂.length, L₁[i] = L₂[i] :=
      fun i hi ↦ by
        let fi : Fin k := ⟨i, lt_of_lt_of_le hi hLen₁⟩
        have hinter := Finset.inter_subset_inter hsub
          (Finset.Subset.rfl : blockSub hkb Y fi ⊆ blockSub hkb Y fi)
        rw [shrubElem_inter_blockSub hkb hk_choose Y hX₂ L₁ hL₁ fi,
          shrubElem_inter_blockSub hkb hk_choose Y hX₂ L₂ hL₂ fi] at hinter
        have hfi₁ : fi.val < L₁.length := hi
        simp only [hfi₁, ↓reduceDIte] at hinter
        have hcard₁ :
            ((alphaMap hkb hk_choose Y fi (Y.val.equivFinOfCardEq Y.property
                (L₁[i]'hi))).val).card =
              b / 2 := (Finset.mem_powersetCard.mp (Subtype.coe_prop _)).2
        by_cases hi₂ : i < L₂.length
        · have hfi₂ : fi.val < L₂.length := hi₂
          simp only [hfi₂, ↓reduceDIte] at hinter
          have hcard₂ :
              ((alphaMap hkb hk_choose Y fi (Y.val.equivFinOfCardEq Y.property
                  (L₂[i]'hi₂))).val).card =
                b / 2 := (Finset.mem_powersetCard.mp (Subtype.coe_prop _)).2
          have heq := Finset.eq_of_subset_of_card_le hinter (by rw [hcard₁, hcard₂])
          exact ⟨hi₂, (Y.val.equivFinOfCardEq Y.property).injective
            ((alphaMap hkb hk_choose Y fi).injective (Subtype.ext heq))⟩
        · have hfi₂ : ¬ fi.val < L₂.length := hi₂
          simp only [hfi₂, ↓reduceDIte] at hinter
          have hcard0 := Finset.card_le_card hinter
          rw [hcard₁, Finset.card_empty] at hcard0
          omega
    have hlen : L₁.length ≤ L₂.length := by
      by_contra hlt
      exact absurd (hagree L₂.length (Nat.lt_of_not_ge hlt)).1 (Nat.lt_irrefl _)
    exact ⟨hlen, fun i hi ↦ (hagree i hi).2⟩
  · rintro ⟨hlen, hagree⟩ x hx
    simp only [shrubElem, shrubXPart, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset, List.mem_map] at hx ⊢
    rcases hx with (hx₂ | ⟨i, hxi⟩) | ⟨y, hy, rfl⟩
    · exact Or.inl (Or.inl hx₂)
    · refine Or.inl (Or.inr ⟨⟨i.val, lt_of_lt_of_le i.isLt hlen⟩, ?_⟩)
      simpa [hagree i.val i.isLt] using hxi
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      exact Or.inr ⟨L₂[i]'(lt_of_lt_of_le hi hlen), List.getElem_mem _,
        congrArg Subtype.val (hagree i hi).symm⟩

private lemma shrub_hits_walk {n k b m₀ : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    {X : Finset (Fin (n + k))} (ψ : ↥X.powerset ↪o Finset (Fin (n + k)))
    (hgood : IsXGoodEmbedding X ψ)
    (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (hYX : Y.val = Xᶜ)
    {X₂ : Finset (Fin (n + k))} (hX₂ : X₂ ∈ (unitReservoir hkb Y).powersetCard m₀)
    (r : ℕ) (L : List Y.val) (hL : L.Nodup) (hlen : k - L.length ≤ r)
    (hmem_pow : ∀ (L₀ : List Y.val) (hL₀ : L₀.Nodup),
      shrubXPart hkb hk_choose Y X₂ L₀ hL₀ ∈ X.powerset)
    (hsub : (L.map Subtype.val).toFinset ⊆
      ψ ⟨shrubXPart hkb hk_choose Y X₂ L hL, hmem_pow L hL⟩ ∩ Y.val) :
    ∃ (L' : List Y.val) (hL' : L'.Nodup),
      shrubElem hkb hk_choose Y X₂ L' hL' ∈ Set.range ψ := by
  have hXY : groundCompl Y = X := by rw [groundCompl, hYX, compl_compl]
  have hfinish : ∀ (L₀ : List Y.val) (hL₀ : L₀.Nodup),
      ψ ⟨shrubXPart hkb hk_choose Y X₂ L₀ hL₀, hmem_pow L₀ hL₀⟩ ∩ Y.val =
        (L₀.map Subtype.val).toFinset →
      shrubElem hkb hk_choose Y X₂ L₀ hL₀ ∈ Set.range ψ := by
    intro L₀ hL₀ heq_inter
    refine ⟨⟨shrubXPart hkb hk_choose Y X₂ L₀ hL₀, hmem_pow L₀ hL₀⟩, Finset.ext fun z ↦ ?_⟩
    by_cases hzX : z ∈ X
    · have hzY : z ∉ Y.val := by rw [hYX]; exact Finset.notMem_compl.mpr hzX
      have hzL : z ∉ (L₀.map Subtype.val).toFinset := fun hz ↦ by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz); exact hzY w.property
      rw [shrubElem, Finset.mem_union,
        hgood.mem_apply_iff_of_mem ⟨shrubXPart hkb hk_choose Y X₂ L₀ hL₀, hmem_pow L₀ hL₀⟩ hzX]
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id (fun hz ↦ (hzL hz).elim)⟩
    · have hzY : z ∈ Y.val := by rw [hYX]; exact Finset.mem_compl.mpr hzX
      have hxp : z ∉ shrubXPart hkb hk_choose Y X₂ L₀ hL₀ := fun hz ↦
        hzX (hXY ▸ shrubXPart_subset_groundCompl hkb hk_choose Y hX₂ L₀ hL₀ hz)
      have hmem : z ∈ ψ ⟨shrubXPart hkb hk_choose Y X₂ L₀ hL₀, hmem_pow L₀ hL₀⟩ ↔
          z ∈ (L₀.map Subtype.val).toFinset := by
        rw [← heq_inter, Finset.mem_inter]; exact ⟨fun h ↦ ⟨h, hzY⟩, fun h ↦ h.1⟩
      rw [shrubElem, Finset.mem_union, hmem]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun hz ↦ (hxp hz).elim) id⟩
  induction r generalizing L with
  | zero =>
    refine ⟨L, hL, hfinish L hL (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
    have hcardL : (L.map Subtype.val).toFinset.card = L.length := by
      rw [List.toFinset_card_of_nodup (hL.map Subtype.val_injective), List.length_map]
    have hcard_inter :
        (ψ ⟨shrubXPart hkb hk_choose Y X₂ L hL, hmem_pow L hL⟩ ∩ Y.val).card ≤ Y.val.card :=
      Finset.card_le_card Finset.inter_subset_right
    have := Y.property
    omega
  | succ r' ih =>
    let W := ψ ⟨shrubXPart hkb hk_choose Y X₂ L hL, hmem_pow L hL⟩
    by_cases heq_inter : W ∩ Y.val = (L.map Subtype.val).toFinset
    · exact ⟨L, hL, hfinish L hL heq_inter⟩
    · obtain ⟨y, hyW, hyL⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub (Ne.symm heq_inter))
      have hyY : y ∈ Y.val := (Finset.mem_inter.mp hyW).2
      let y' : Y.val := ⟨y, hyY⟩
      have hy'_not : y' ∉ L := fun hmem ↦
        hyL (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y', hmem, rfl⟩))
      let L' : List Y.val := L ++ [y']
      have hL' : L'.Nodup := List.nodup_append.mpr ⟨hL, List.nodup_singleton y',
        fun a ha b hb hab ↦ by
          rw [List.mem_singleton] at hb; exact absurd (hb ▸ hab ▸ ha) hy'_not⟩
      have hL'_len : L'.length = L.length + 1 := List.length_append.trans rfl
      have hxPart_sub : shrubXPart hkb hk_choose Y X₂ L hL ⊆
          shrubXPart hkb hk_choose Y X₂ L' hL' := by
        intro x hx
        simp only [shrubXPart, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hx ⊢
        rcases hx with hx₂ | ⟨i, hxi⟩
        · exact Or.inl hx₂
        · refine Or.inr ⟨⟨i.val, hL'_len ▸ Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
          have hget : L'[i.val]'(hL'_len ▸ Nat.lt_succ_of_lt i.isLt) = L[i.val]'i.isLt :=
            List.getElem_append_left i.isLt
          rw [hget]
          exact hxi
      have hW_sub : W ⊆ ψ ⟨shrubXPart hkb hk_choose Y X₂ L' hL', hmem_pow L' hL'⟩ :=
        ψ.monotone hxPart_sub
      have hsub' : (L'.map Subtype.val).toFinset ⊆
          ψ ⟨shrubXPart hkb hk_choose Y X₂ L' hL', hmem_pow L' hL'⟩ ∩ Y.val := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        rcases List.mem_append.mp hw with hwL | hw1
        · exact Finset.inter_subset_inter hW_sub Finset.Subset.rfl
            (hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hwL, rfl⟩)))
        · rw [List.mem_singleton.mp hw1]
          exact Finset.inter_subset_inter hW_sub Finset.Subset.rfl hyW
      exact ih L' hL' (by omega) hsub'

private lemma shrub_hits_orderEmbedding {n k b m₀ : ℕ} (hkb : k * b ≤ n)
    (hk_choose : k ≤ b.choose (b / 2))
    (X₀ : ∀ Y : {Y : Finset (Fin (n + k)) // Y.card = k},
      ↥((unitReservoir hkb Y).powersetCard m₀))
    (φ : Finset (Fin n) ↪o Finset (Fin (n + k))) :
    ∃ (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (L : List Y.val) (hL : L.Nodup),
      shrubElem hkb hk_choose Y (X₀ Y).val L hL ∈ Set.range φ := by
  obtain ⟨X, ψ, hcardX, hgood, hrange⟩ := exists_isXGoodEmbedding_of_orderEmbedding φ
  let Y : {Y : Finset (Fin (n + k)) // Y.card = k} := ⟨Xᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, hcardX]; omega⟩
  have hXY : groundCompl Y = X := compl_compl X
  have hmem_pow : ∀ (L : List Y.val) (hL : L.Nodup),
      shrubXPart hkb hk_choose Y (X₀ Y).val L hL ∈ X.powerset := fun L hL ↦
    Finset.mem_powerset.mpr ((shrubXPart_subset_groundCompl hkb hk_choose Y
        (X₀ Y).property L hL).trans
      hXY.le)
  have hinit_sub : (([] : List Y.val).map Subtype.val).toFinset ⊆
      ψ ⟨shrubXPart hkb hk_choose Y (X₀ Y).val [] List.nodup_nil, hmem_pow [] List.nodup_nil⟩ ∩
        Y.val := by
    rw [List.map_nil, List.toFinset_nil]
    exact Finset.empty_subset _
  obtain ⟨L', hL', hmem⟩ :=
    shrub_hits_walk hkb hk_choose ψ hgood Y rfl (X₀ Y).property k [] List.nodup_nil (by simp)
      hmem_pow hinit_sub
  rw [hrange] at hmem
  exact ⟨Y, L', hL', hmem⟩

private lemma exists_good_base_family {n k b : ℕ} (hn : 100 ≤ n)
    (hk_le : (k : ℝ) ≤ (n : ℝ) / (15 * Real.logb 2 n))
    (hkb_sum : k * (1 + b) ≤ 14 * n / 100) :
    let hkb : k * b ≤ n := by
      have hkb' : k * b ≤ k * (1 + b) := Nat.mul_le_mul_left k (Nat.le_add_left b 1)
      exact (hkb'.trans hkb_sum).trans (Nat.div_le_of_le_mul (by omega))
    ∃ X₀ : ∀ Y : {Y : Finset (Fin (n + k)) // Y.card = k},
      ↥((unitReservoir hkb Y).powersetCard (42 * n / 100)),
      ∀ Y₁ Y₂ : {Y : Finset (Fin (n + k)) // Y.card = k},
        Y₁ ≠ Y₂ → ¬ (X₀ Y₁).val ⊆ badMask hkb Y₂ (X₀ Y₂).val := by
  classical
  intro hkb
  let m₀ : ℕ := 42 * n / 100
  let Idx := {Y : Finset (Fin (n + k)) // Y.card = k}
  let Res : Idx → Finset (Finset (Fin (n + k))) := fun Y ↦ (unitReservoir hkb Y).powersetCard m₀
  let u : ℕ := n - k * b
  have hu_eq : ∀ Y : Idx, (unitReservoir hkb Y).card = u := card_unitReservoir hkb
  have hu_ge : 86 * n / 100 ≤ u := by
    have h1 := Nat.div_mul_le_self (14 * n) 100
    have h2 := Nat.div_mul_le_self (86 * n) 100
    have hkbu : k * b ≤ 14 * n / 100 :=
      (Nat.mul_le_mul_left k (Nat.le_add_left b 1)).trans hkb_sum
    omega
  have hm0_le_u : m₀ ≤ u := (Nat.div_le_div_right (by omega) : m₀ ≤ 86 * n / 100).trans hu_ge
  have hcard_Idx : Fintype.card Idx = (n + k).choose k := by
    let e : Idx ≃ ↥((Finset.univ : Finset (Fin (n + k))).powersetCard k) :=
      ⟨fun Y ↦ ⟨Y.val, Finset.mem_powersetCard_univ.mpr Y.property⟩,
       fun Y ↦ ⟨Y.val, Finset.mem_powersetCard_univ.mp Y.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hIdx_pos : 1 ≤ Fintype.card Idx := by rw [hcard_Idx]; exact Nat.choose_pos (by omega)
  have hu_choose_pos : 1 ≤ u.choose m₀ := Nat.choose_pos hm0_le_u
  have hconst_Res : ∀ Y : Idx, Fintype.card ↥(Res Y) = u.choose m₀ := fun Y ↦ by
    rw [Fintype.card_coe, Finset.card_powersetCard, hu_eq Y]
  have hcard_total : Fintype.card (∀ Y : Idx, ↥(Res Y)) = (u.choose m₀) ^ Fintype.card Idx := by
    rw [Fintype.card_pi]
    simp only [hconst_Res, Finset.prod_const, Finset.card_univ]
  let bad : Idx → Idx → Finset (∀ Y : Idx, ↥(Res Y)) := fun Y₁ Y₂ ↦
    Finset.univ.filter fun X₀ ↦ (X₀ Y₁).val ⊆ badMask hkb Y₂ (X₀ Y₂).val
  have hbad_card : ∀ Y₁ Y₂ : Idx, Y₁ ≠ Y₂ →
      #(bad Y₁ Y₂) ≤ (u.choose m₀) ^ (Fintype.card Idx - 1) * (56 * n / 100).choose m₀ := by
    intro Y₁ Y₂ hne
    let Idx' := {Y : Idx // Y ≠ Y₁}
    let proj : (∀ Y : Idx, ↥(Res Y)) → (∀ Y : Idx', ↥(Res Y.val)) := fun X₀ Y ↦ X₀ Y.val
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfiber : ∀ g : ∀ Y : Idx', ↥(Res Y.val),
        #(Finset.filter (fun X₀ ↦ proj X₀ = g) (bad Y₁ Y₂)) ≤ (56 * n / 100).choose m₀ := by
      intro g
      let X₂ : Finset (Fin (n + k)) := (g ⟨Y₂, hne.symm⟩).val
      let tgt := (badMask hkb Y₂ X₂).powersetCard m₀
      have hcard_fib : #(Finset.filter (fun X₀ ↦ proj X₀ = g) (bad Y₁ Y₂)) ≤ #tgt := by
        refine Finset.card_le_card_of_injOn (fun X₀ ↦ (X₀ Y₁).val) (fun X₀ hX₀ ↦ ?_)
          (fun X₀ hX₀ X₀' hX₀' heq ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hX₀
          refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp (X₀ Y₁).property).2⟩
          simpa [X₂, ← congrFun hX₀.2 ⟨Y₂, hne.symm⟩] using hX₀.1.2
        · rw [Finset.mem_coe, Finset.mem_filter] at hX₀ hX₀'
          funext Y
          by_cases hY : Y = Y₁
          · subst hY; exact Subtype.ext heq
          · exact (congrFun hX₀.2 ⟨Y, hY⟩).trans (congrFun hX₀'.2 ⟨Y, hY⟩).symm
      refine hcard_fib.trans ?_
      rw [Finset.card_powersetCard]
      have hmask : (badMask hkb Y₂ X₂).card ≤ 56 * n / 100 := by
        have hm0_le := Nat.div_mul_le_self (42 * n) 100
        have h14 := Nat.div_mul_le_self (14 * n) 100
        have h100_sum := Nat.mul_le_mul_left 100 hkb_sum
        exact (card_badMask_le hkb Y₂ (g ⟨Y₂, hne.symm⟩).property).trans
          ((Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by omega))
      exact Nat.choose_le_choose m₀ hmask
    have hcard_Idx' : Fintype.card Idx' = Fintype.card Idx - 1 := by
      rw [Fintype.card_subtype_compl]; simp
    calc ∑ g : (∀ Y : Idx', ↥(Res Y.val)), #(Finset.filter (fun X₀ ↦ proj X₀ = g) (bad Y₁ Y₂))
        ≤ ∑ _g : (∀ Y : Idx', ↥(Res Y.val)), (56 * n / 100).choose m₀ :=
          Finset.sum_le_sum fun g _ ↦ hfiber g
      _ = Fintype.card (∀ Y : Idx', ↥(Res Y.val)) * (56 * n / 100).choose m₀ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (u.choose m₀) ^ (Fintype.card Idx - 1) * (56 * n / 100).choose m₀ := by
          congr 1; rw [Fintype.card_pi]
          have hconst' : ∀ Y : Idx', Fintype.card ↥(Res Y.val) = u.choose m₀ :=
              fun Y ↦ hconst_Res Y.val
          simp only [hconst', Finset.prod_const, Finset.card_univ, hcard_Idx']
  let pairs := (Finset.univ : Finset (Idx × Idx)).filter fun p ↦ p.1 ≠ p.2
  let allBad := pairs.biUnion fun p ↦ bad p.1 p.2
  have hallBad_lt : #allBad < Fintype.card (∀ Y : Idx, ↥(Res Y)) := by
    have hpairs_le : #pairs ≤ (Fintype.card Idx) ^ 2 := by
      calc #pairs ≤ #(Finset.univ : Finset (Idx × Idx)) := Finset.card_filter_le _ _
        _ = (Fintype.card Idx) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod]; ring
    have hcount_lt : (Fintype.card Idx) ^ 2 * (56 * n / 100).choose m₀ < u.choose m₀ := by
      have hsq : (Fintype.card Idx) ^ 2 < 2 ^ (m₀ / 2) := by
        rw [hcard_Idx]; exact choose_sq_lt_two_pow_half_m0 hn hk_le
      have h56_pos : 0 < (56 * n / 100).choose m₀ :=
        Nat.choose_pos (Nat.div_le_div_right (by omega))
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsq h56_pos)
        (pow_half_m0_mul_choose_le hn hu_ge)
    calc #allBad ≤ ∑ p ∈ pairs, #(bad p.1 p.2) := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (u.choose m₀) ^ (Fintype.card Idx - 1) * (56 * n / 100).choose m₀ :=
          Finset.sum_le_sum fun p hp ↦ hbad_card p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = #pairs * ((u.choose m₀) ^ (Fintype.card Idx - 1) * (56 * n / 100).choose m₀) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Fintype.card Idx) ^ 2 *
            ((u.choose m₀) ^ (Fintype.card Idx - 1) * (56 * n / 100).choose m₀) :=
          Nat.mul_le_mul_right _ hpairs_le
      _ = (u.choose m₀) ^ (Fintype.card Idx - 1) *
            ((Fintype.card Idx) ^ 2 * (56 * n / 100).choose m₀) := by ring
      _ < (u.choose m₀) ^ (Fintype.card Idx - 1) * u.choose m₀ :=
          Nat.mul_lt_mul_of_pos_left hcount_lt (pow_pos hu_choose_pos _)
      _ = (u.choose m₀) ^ Fintype.card Idx := by rw [← pow_succ, Nat.sub_add_cancel hIdx_pos]
      _ = Fintype.card (∀ Y : Idx, ↥(Res Y)) := hcard_total.symm
  obtain ⟨X₀, -, hX₀_not⟩ := Finset.not_subset.mp fun hsub : Finset.univ ⊆ allBad ↦
    hallBad_lt.not_ge (by rw [← Finset.card_univ]; exact Finset.card_le_card hsub)
  refine ⟨X₀, fun Y₁ Y₂ hne hsub ↦ hX₀_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨(Y₁, Y₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩

private lemma not_isPosetRamsey_fanPoset_two_of_100_le {n : ℕ} (hn : 100 ≤ n) :
    let k : ℕ := Nat.floor ((n : ℝ) / (15 * Real.logb 2 n))
    ¬ IsPosetRamsey (n + k) (fun b : Bool ↦ if b then FanPoset 2 else Finset (Fin n)) := by
  classical
  intro k hRam
  let hk_le : (k : ℝ) ≤ (n : ℝ) / (15 * Real.logb 2 n) :=
    Nat.floor_le (div_nonneg (by positivity) (by
      have := ninetyNine_lt_fifteen_mul_logb hn; linarith))
  let b : ℕ := 2 * Nat.clog 2 k + 2
  have hb2 : 2 ≤ b := by omega
  have hkb_sum : k * (1 + b) ≤ 14 * n / 100 := k_mul_one_add_b_le hn hk_le
  have hkb : k * b ≤ n := by
    have hkb' : k * b ≤ k * (1 + b) := Nat.mul_le_mul_left k (Nat.le_add_left b 1)
    exact (hkb'.trans hkb_sum).trans (Nat.div_le_of_le_mul (by omega))
  have hk_choose : k ≤ b.choose (b / 2) := k_le_choose_half_b k
  obtain ⟨X₀, hX₀_good⟩ := exists_good_base_family hn hk_le hkb_sum
  let ℱ : Set (Finset (Fin (n + k))) :=
    {A | ∃ (Y : {Y : Finset (Fin (n + k)) // Y.card = k}) (L : List Y.val) (hL : L.Nodup),
      A = shrubElem hkb hk_choose Y (X₀ Y).val L hL}
  let χ : Finset (Fin (n + k)) → Bool := fun A ↦ decide (A ∈ ℱ)
  obtain ⟨col, f, hf⟩ := hRam χ
  cases col
  · let f' : Finset (Fin n) ↪o Finset (Fin (n + k)) := f
    have hf' : ∀ S : Finset (Fin n), χ (f' S) = false := hf
    obtain ⟨Y, L, hL, S, hS⟩ := shrub_hits_orderEmbedding hkb hk_choose X₀ f'
    have hmem : f' S ∈ ℱ := ⟨Y, L, hL, hS⟩
    have hcol := hf' S
    simp only [χ, hmem, decide_true] at hcol
    exact Bool.false_ne_true hcol.symm
  · let f' : FanPoset 2 ↪o Finset (Fin (n + k)) := f
    have hf' : ∀ x : FanPoset 2, χ (f' x) = true := hf
    have hA_mem : f' (.leaf 0) ∈ ℱ := by simpa [χ] using hf' (.leaf 0)
    have hB_mem : f' (.leaf 1) ∈ ℱ := by simpa [χ] using hf' (.leaf 1)
    have hC_mem : f' .top ∈ ℱ := by simpa [χ] using hf' .top
    obtain ⟨Y₁, L₁, hL₁, hA_eq⟩ := hA_mem
    obtain ⟨Y₂, L₂, hL₂, hB_eq⟩ := hB_mem
    obtain ⟨Y₃, L₃, hL₃, hC_eq⟩ := hC_mem
    have hAC : f' (.leaf 0) ≤ f' .top := f'.monotone (FanPoset.le_top_ctor _)
    have hBC : f' (.leaf 1) ≤ f' .top := f'.monotone (FanPoset.le_top_ctor _)
    have hnotAB : ¬ f' (.leaf 0) ≤ f' (.leaf 1) := fun h ↦
      absurd (FanPoset.leaf_le_leaf_iff.mp (f'.le_iff_le.mp h)) (by decide)
    have hnotBA : ¬ f' (.leaf 1) ≤ f' (.leaf 0) := fun h ↦
      absurd (FanPoset.leaf_le_leaf_iff.mp (f'.le_iff_le.mp h)) (by decide)
    have hY_eq : ∀ {Z : {Y : Finset (Fin (n + k)) // Y.card = k}} {L : List Z.val} {hL : L.Nodup}
        {x : FanPoset 2}, f' x = shrubElem hkb hk_choose Z (X₀ Z).val L hL →
        f' x ≤ f' .top → Z = Y₃ := fun {Z L hL x} hx hle ↦ by
      by_contra hne
      exact hX₀_good Z Y₃ hne ((x₂_subset_shrubElem hkb hk_choose Z (X₀ Z).val L hL).trans
        (hx.symm.le.trans (hle.trans (hC_eq.le.trans
          (shrubElem_subset_badMask hkb hk_choose Y₃ _ L₃ hL₃)))))
    have hY₁ : Y₃ = Y₁ := (hY_eq hA_eq hAC).symm
    have hY₂ : Y₂ = Y₁ := (hY_eq hB_eq hBC).trans hY₁
    cases hY₁; cases hY₂
    obtain ⟨hlen₁, hagree₁⟩ :=
      (shrubElem_subset_iff_prefix hkb hb2 hk_choose Y₁ (X₀ Y₁).property hL₁ hL₃).mp
        (by rw [← hA_eq, ← hC_eq]; exact hAC)
    obtain ⟨hlen₂, hagree₂⟩ :=
      (shrubElem_subset_iff_prefix hkb hb2 hk_choose Y₁ (X₀ Y₁).property hL₂ hL₃).mp
        (by rw [← hB_eq, ← hC_eq]; exact hBC)
    rcases le_total L₁.length L₂.length with h12 | h21
    · exact hnotAB (hA_eq.trans_le (hB_eq.symm.le.trans'
        ((shrubElem_subset_iff_prefix hkb hb2 hk_choose Y₁ (X₀ Y₁).property hL₁ hL₂).mpr
          ⟨h12, fun i hi ↦ (hagree₁ i hi).trans (hagree₂ i (lt_of_lt_of_le hi h12)).symm⟩)))
    · exact hnotBA (hB_eq.trans_le (hA_eq.symm.le.trans'
        ((shrubElem_subset_iff_prefix hkb hb2 hk_choose Y₁ (X₀ Y₁).property hL₂ hL₁).mpr
          ⟨h21, fun i hi ↦ (hagree₂ i hi).trans (hagree₁ i (lt_of_lt_of_le hi h21)).symm⟩)))

end ShrubConstruction

section LowerBoundTheorems

/-- **Axenovich–Winter Non-Trivial Poset Ramsey Lower Bound (downward fan $F_2$)**:
for every $n \ge 2$,
$$n + \frac{n}{15 \log_2 n} \le R(F_2, B_n).$$ -/
theorem add_div_log_le_posetRamsey_fanPoset_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) + (n : ℝ) / (15 * Real.logb 2 n) ≤
      (posetRamseyPair (FanPoset 2) (Finset (Fin n)) : ℝ) := by
  rw [posetRamseyPair_eq_posetRamsey]
  by_cases hn99 : n ≤ 99
  · have hle_nat := lt_posetRamsey_of_not_isPosetRamsey _ (not_isPosetRamsey_fanPoset_two_self n)
    have hle_real : (n : ℝ) + 1 ≤
        (posetRamsey (fun b : Bool ↦ if b then FanPoset 2 else Finset (Fin n)) : ℝ) := by
      exact_mod_cast hle_nat
    have hdiv := div_logb_le_one_of_le_99 hn hn99
    linarith
  · have hn100 : 100 ≤ n := by omega
    let k : ℕ := Nat.floor ((n : ℝ) / (15 * Real.logb 2 n))
    have hle_nat : n + k + 1 ≤
        posetRamsey (fun b : Bool ↦ if b then FanPoset 2 else Finset (Fin n)) :=
      lt_posetRamsey_of_not_isPosetRamsey _ (not_isPosetRamsey_fanPoset_two_of_100_le hn100)
    have hle_real : ((n + k + 1 : ℕ) : ℝ) ≤
        (posetRamsey (fun b : Bool ↦ if b then FanPoset 2 else Finset (Fin n)) : ℝ) := by
      exact_mod_cast hle_nat
    push_cast at hle_real
    have hfloor : (n : ℝ) / (15 * Real.logb 2 n) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith

/-- **Axenovich–Winter Non-Trivial Poset Ramsey Lower Bound (upward fan $F_2^{\mathrm{op}}$)**:
for every $n \ge 2$,
$$n + \frac{n}{15 \log_2 n} \le R(F_2^{\mathrm{op}}, B_n).$$ -/
theorem add_div_log_le_posetRamsey_fanPoset_two_dual {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) + (n : ℝ) / (15 * Real.logb 2 n) ≤
      (posetRamseyPair (FanPoset 2)ᵒᵈ (Finset (Fin n)) : ℝ) := by
  rw [posetRamseyPair_fanPoset_two_dual_eq]
  exact add_div_log_le_posetRamsey_fanPoset_two hn

/-- **Axenovich–Winter Non-Trivial Poset Ramsey Lower Bound**: for every finite non-trivial partial
order `P` and every $n \ge 2$,
$$n + \frac{n}{15 \log_2 n} \le R(P, B_n).$$ -/
theorem add_div_log_le_posetRamsey_of_isNonTrivial {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsNonTrivialPoset P) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) + (n : ℝ) / (15 * Real.logb 2 n) ≤
      (posetRamseyPair P (Finset (Fin n)) : ℝ) := by
  rcases hP with hfan | hdual
  · obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hfan
    have hle := posetRamseyPair_le_of_orderEmbedding f (OrderEmbedding.id (Finset (Fin n)))
    exact (add_div_log_le_posetRamsey_fanPoset_two hn).trans (by exact_mod_cast hle)
  · obtain ⟨f⟩ := hasPosetPattern_iff_nonempty_orderEmbedding.mp hdual
    have hle := posetRamseyPair_le_of_orderEmbedding f (OrderEmbedding.id (Finset (Fin n)))
    exact (add_div_log_le_posetRamsey_fanPoset_two_dual hn).trans (by exact_mod_cast hle)

end LowerBoundTheorems

/-! ### 4. Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses

private lemma not_hasPosetPattern_fanPoset_sigma_fin {ι : Type*}
    (β : ι → Type*) [∀ i, LinearOrder (β i)] :
    ¬ HasPosetPattern (FanPoset 2) (Σ i : ι, β i) := by
  rw [hasPosetPattern_iff_nonempty_orderEmbedding]
  rintro ⟨f⟩
  have h0t := f.monotone (FanPoset.le_top_ctor (.leaf 0))
  have h1t := f.monotone (FanPoset.le_top_ctor (.leaf 1))
  rcases h0 : f (.leaf 0) with ⟨i, a₀⟩
  rcases h1 : f (.leaf 1) with ⟨j, a₁⟩
  rcases ht : f .top with ⟨k, t⟩
  rw [h0, ht] at h0t; rw [h1, ht] at h1t
  have hik : i = k := (Sigma.le_def.mp h0t).1
  have hjk : j = k := (Sigma.le_def.mp h1t).1
  subst hik hjk
  rcases le_total a₀ a₁ with h01 | h10
  · have hle : f (.leaf 0) ≤ f (.leaf 1) := by rw [h0, h1]; exact Sigma.mk_le_mk_iff.mpr h01
    exact absurd (FanPoset.leaf_le_leaf_iff.mp (f.le_iff_le.mp hle)) (by decide)
  · have hle : f (.leaf 1) ≤ f (.leaf 0) := by rw [h0, h1]; exact Sigma.mk_le_mk_iff.mpr h10
    exact absurd (FanPoset.leaf_le_leaf_iff.mp (f.le_iff_le.mp hle)) (by decide)

/-- Nontrivial positive and negative witnesses for `Order.IsNonTrivialPoset`: `Order.NPoset` is
non-trivial, whereas the four-element chain `Fin 4` and the disconnected poset
`Σ _ : Fin 2, Fin 4` are trivial. -/
theorem exists_isNonTrivialPoset_and_not :
    IsNonTrivialPoset NPoset ∧ ¬ IsNonTrivialPoset (Fin 4) ∧
      ¬ IsNonTrivialPoset (Σ _ : Fin 2, Fin 4) := by
  refine ⟨isNonTrivialPoset_nPoset, not_isNonTrivialPoset_of_linearOrder, ?_⟩
  rw [isNonTrivialPoset_iff, hasPosetPattern_orderDual_left_iff]
  rintro (h | h)
  · exact not_hasPosetPattern_fanPoset_sigma_fin _ h
  · rw [hasPosetPattern_iff_nonempty_orderEmbedding] at h
    obtain ⟨f⟩ := h
    have h0t : OrderDual.ofDual (f .top) ≤ OrderDual.ofDual (f (.leaf 0)) :=
      f.monotone (FanPoset.le_top_ctor (.leaf 0))
    have h1t : OrderDual.ofDual (f .top) ≤ OrderDual.ofDual (f (.leaf 1)) :=
      f.monotone (FanPoset.le_top_ctor (.leaf 1))
    rcases h0 : OrderDual.ofDual (f (.leaf 0)) with ⟨i, a₀⟩
    rcases h1 : OrderDual.ofDual (f (.leaf 1)) with ⟨j, a₁⟩
    rcases ht : OrderDual.ofDual (f .top) with ⟨k, t⟩
    rw [ht, h0] at h0t; rw [ht, h1] at h1t
    have hki : k = i := (Sigma.le_def.mp h0t).1
    have hkj : k = j := (Sigma.le_def.mp h1t).1
    subst hki hkj
    rcases le_total a₀ a₁ with h01 | h10
    · have hle : f (.leaf 1) ≤ f (.leaf 0) := by
        change OrderDual.ofDual (f (.leaf 0)) ≤ OrderDual.ofDual (f (.leaf 1))
        rw [h0, h1]; exact Sigma.mk_le_mk_iff.mpr h01
      exact absurd (FanPoset.leaf_le_leaf_iff.mp (f.le_iff_le.mp hle)) (by decide)
    · have hle : f (.leaf 0) ≤ f (.leaf 1) := by
        change OrderDual.ofDual (f (.leaf 1)) ≤ OrderDual.ofDual (f (.leaf 0))
        rw [h0, h1]; exact Sigma.mk_le_mk_iff.mpr h10
      exact absurd (FanPoset.leaf_le_leaf_iff.mp (f.le_iff_le.mp hle)) (by decide)

/-- Instantiation of the Axenovich–Winter lower bound on `Order.NPoset` for all $n \ge 2$. -/
theorem add_div_log_le_posetRamsey_nPoset {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) + (n : ℝ) / (15 * Real.logb 2 n) ≤
      (posetRamseyPair NPoset (Finset (Fin n)) : ℝ) :=
  add_div_log_le_posetRamsey_of_isNonTrivial isNonTrivialPoset_nPoset hn

/-- Sharpness witness for `Order.add_div_log_le_posetRamsey_of_isNonTrivial`: for the trivial
singleton poset `Fin 1`, `posetRamseyPair` against `Finset (Fin n)` is at most `n`, so the lower
bound strictly fails for every $n \ge 2$. -/
theorem not_add_div_log_le_posetRamsey_fin_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((n : ℝ) + (n : ℝ) / (15 * Real.logb 2 n) ≤
      (posetRamseyPair (Fin 1) (Finset (Fin n)) : ℝ)) := by
  have hle : posetRamseyPair (Fin 1) (Finset (Fin n)) ≤ n := by
    rw [posetRamseyPair_le_iff]; intro χ
    by_cases hex : ∃ S : Finset (Fin n), χ S = true
    · obtain ⟨S, hS⟩ := hex
      exact Or.inl ⟨⟨⟨fun _ ↦ S, fun x y _ ↦ Subsingleton.elim x y⟩,
        fun {x y} ↦ by simp [Subsingleton.elim x y]⟩, fun _ ↦ hS⟩
    · push Not at hex
      exact Or.inr ⟨OrderEmbedding.id (Finset (Fin n)), fun S ↦ Bool.eq_false_iff.mpr (hex S)⟩
  have hleR : (posetRamseyPair (Fin 1) (Finset (Fin n)) : ℝ) ≤ n := by exact_mod_cast hle
  have hlog : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hpos : 0 < (n : ℝ) / (15 * Real.logb 2 n) := by positivity
  linarith

/-- Nontrivial sharpness witness for `Order.add_div_log_le_posetRamsey_of_isNonTrivial`: for the
trivial two-element chain `Fin 2`, `posetRamseyPair` against `Finset (Fin 100)` is at most `101`,
whereas `100 + 100 / (15 * Real.logb 2 100) > 101`. -/
theorem not_add_div_log_le_posetRamsey_fin_two :
    Nontrivial (Fin 2) ∧ ¬ IsNonTrivialPoset (Fin 2) ∧
      ¬ ((100 : ℝ) + (100 : ℝ) / (15 * Real.logb 2 100) ≤
        (posetRamseyPair (Fin 2) (Finset (Fin 100)) : ℝ)) := by
  refine ⟨inferInstance, not_isNonTrivialPoset_of_linearOrder, ?_⟩
  have hle : posetRamseyPair (Fin 2) (Finset (Fin 100)) ≤ 101 := by
    rw [posetRamseyPair_le_iff]; intro χ
    by_cases htwo : ∃ a b : Finset (Fin 101), a < b ∧ χ a = true ∧ χ b = true
    · obtain ⟨a, b, hab, ha, hb⟩ := htwo
      let f : Fin 2 → Finset (Fin 101) := fun i ↦ if i = 0 then a else b
      refine Or.inl ⟨OrderEmbedding.ofMapLEIff f fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [f, hab.le, hab.not_ge], fun i ↦ ?_⟩
      fin_cases i <;> simp [f, ha, hb]
    · push Not at htwo
      let castEmb : Finset (Fin 100) ↪o Finset (Fin 101) := finsetFinCastLE (by omega)
      let ψFun : Finset (Fin 100) → Finset (Fin 101) := fun S ↦
        @ite _ (∃ T : Finset (Fin 101), χ T = true ∧ T ⊆ castEmb S) (Classical.propDecidable _)
          (insert (Fin.last 100) (castEmb S)) (castEmb S)
      have hψ_inter : ∀ S : Finset (Fin 100),
          ψFun S ∩ (Finset.univ.image Fin.castSucc) = castEmb S := fun S ↦ by
        ext x
        by_cases h1 : ∃ T : Finset (Fin 101), χ T = true ∧ T ⊆ castEmb S
        · simp only [ψFun, h1, ↓reduceIte, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hx, y, hy⟩ ↦ hx.elim (fun hlast ↦ ?_) id, fun hx ↦ ⟨Or.inr hx, ?_⟩⟩
          · have hval := congrArg Fin.val (hy.trans hlast); simp at hval; omega
          · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact ⟨y, rfl⟩
        · simp only [ψFun, h1, ↓reduceIte, Finset.mem_inter, Finset.mem_image,
            Finset.mem_univ, true_and]
          refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact ⟨y, rfl⟩
      have hψ_mono : Monotone ψFun := fun S₁ S₂ hS₁₂ ↦ by
        by_cases h1 : ∃ T : Finset (Fin 101), χ T = true ∧ T ⊆ castEmb S₁
        · have h2 : ∃ T : Finset (Fin 101), χ T = true ∧ T ⊆ castEmb S₂ :=
            let ⟨T, hT, hsub⟩ := h1; ⟨T, hT, hsub.trans (castEmb.monotone hS₁₂)⟩
          simp only [ψFun, h1, h2, ↓reduceIte]
          exact Finset.insert_subset_insert _ (castEmb.monotone hS₁₂)
        · by_cases h2 : ∃ T : Finset (Fin 101), χ T = true ∧ T ⊆ castEmb S₂ <;>
            simp only [ψFun, h1, h2, ↓reduceIte]
          · exact (castEmb.monotone hS₁₂).trans (Finset.subset_insert _ _)
          · exact castEmb.monotone hS₁₂
      refine Or.inr ⟨OrderEmbedding.ofMapLEIff ψFun fun S₁ S₂ ↦
        ⟨fun h ↦ by
          have := Finset.inter_subset_inter h (Finset.Subset.rfl :
            Finset.univ.image Fin.castSucc ⊆ Finset.univ.image Fin.castSucc)
          rw [hψ_inter S₁, hψ_inter S₂] at this
          exact castEmb.le_iff_le.mp this, fun h ↦ hψ_mono h⟩, fun S ↦ ?_⟩
      change χ (ψFun S) = false
      by_cases h1 : ∃ T : Finset (Fin 101), χ T = true ∧ T ⊆ castEmb S
      · simp only [ψFun, h1, ↓reduceIte]
        obtain ⟨T, hT, hTsub⟩ := h1
        refine Bool.eq_false_iff.mpr (htwo T _ (lt_of_le_of_lt hTsub
          (Finset.ssubset_insert fun hmem ↦ ?_)) hT)
        obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hmem
        have hval := congrArg Fin.val hy; have hy' := y.isLt; simp at hval; omega
      · simp only [ψFun, h1, ↓reduceIte]
        exact Bool.eq_false_iff.mpr fun hcol ↦ h1 ⟨castEmb S, hcol, Finset.Subset.rfl⟩
  have hleR : (posetRamseyPair (Fin 2) (Finset (Fin 100)) : ℝ) ≤ 101 := by exact_mod_cast hle
  have hlt_log : 15 * Real.logb 2 100 < 100 := by
    have hpow : (100 : ℝ) ^ 3 < (2 : ℝ) ^ (20 : ℝ) := by
      exact_mod_cast (by norm_num : 100 ^ 3 < 2 ^ 20)
    have h1 := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow
    rw [Real.logb_pow] at h1; norm_num at h1; linarith
  have hlog_pos : 0 < 15 * Real.logb 2 100 :=
    lt_trans (by norm_num) (ninetyNine_lt_fifteen_mul_logb (by omega : 100 ≤ 100))
  have hgt_one : 1 < (100 : ℝ) / (15 * Real.logb 2 100) := (one_lt_div hlog_pos).mpr hlt_log
  linarith

end Witnesses

end Order
