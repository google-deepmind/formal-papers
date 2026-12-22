module

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import PaperLib.ModelTheory.BackAndForth.UnnestedFormula
public import TauCeti.ModelTheory.BackAndForth.Karp

import TauCeti.ModelTheory.BackAndForth.Finite

/-!
# Unnested Ehrenfeucht–Fraïssé Equivalence and General Karp Relationalization

This module completes the relationalization bridge between arbitrary first-order languages (with
function symbols and constants of any arity and cardinality) and `TauCeti`'s relational graph
language (`FirstOrder.Language.graphLanguage`):

1. **Elementary Equivalence and Unnested Ehrenfeucht–Fraïssé Theorem**: invariance of first-order
   elementary equivalence under graph expansion
   (`FirstOrder.Language.elementarilyEquivalent_graphExpanded_iff`), finiteness of
   `L.graphLanguage.Relations` for finite signatures
   (`FirstOrder.Language.instFiniteRelationsGraphLanguage`), unnested rank-`k` tuple equivalence
   (`FirstOrder.Language.UnnestedBoundedRankEquiv`), the three-way unnested Ehrenfeucht–Fraïssé
   theorem (`FirstOrder.Language.unnested_ehrenfeucht_fraisse_tfae`), and the level-`ω`
   characterization of elementary equivalence over finite functional signatures
   (`FirstOrder.Language.elementarilyEquivalent_iff_bfEquiv_graphExpanded_omega0`).
2. **Necessity of Unnestedness at Fixed Finite Rank**: the finite unary-successor counterexample on
   `SuccModFour` (`ℤ/4ℤ`) versus `SuccModTwoPair` (`(ℤ/2ℤ) × Fin 2`), whose base `1`-tuples agree
   on all unnested rank-`0` formulas
   (`FirstOrder.Language.unnestedBoundedRankEquiv_zero_succModFour_succModTwoPair`) yet are
   separated by the nested rank-`0` equation `succ(succ(x₀)) = x₀`
   (`FirstOrder.Language.not_boundedRankEquiv_zero_succModFour_succModTwoPair`).
3. **Relationalization of Potential Isomorphism and General Karp Equivalence**: invariance of
   `TauCeti.PotentialIso` under graph expansion
   (`FirstOrder.Language.potentialIso_iff_graphExpanded`), carrier-polymorphic infinitary graph
   translation (`FirstOrder.Language.BoundedFormulaInf.toGraphFormulaInf`,
   `FirstOrder.Language.infEquivAt_iff_graphExpanded`), and Karp's theorem together with elementary
   equivalence, countable `L_{ω₁ω}` rigidity, and finite-structure potential-isomorphism rigidity
   for arbitrary languages with function symbols
   (`FirstOrder.Language.potentialIso_iff_infEquivAt`,
   `FirstOrder.Language.potentialIso_iff_infEquivW`,
   `TauCeti.PotentialIso.elementarilyEquivalent`,
   `FirstOrder.Language.countable_infEquivAt_nat_iff_nonempty_equiv`,
   `TauCeti.PotentialIso.finite_of_finite`,
   `FirstOrder.Language.finite_potentialIso_iff_nonempty_equiv`).

## Main declarations

- `FirstOrder.Language.elementarilyEquivalent_graphExpanded_iff`,
  `FirstOrder.Language.instFiniteRelationsGraphLanguage`,
  `FirstOrder.Language.UnnestedBoundedRankEquiv`,
  `FirstOrder.Language.unnested_ehrenfeucht_fraisse_tfae`,
  `FirstOrder.Language.bfEquiv_graphExpanded_natCast_iff_unnestedBoundedRankEquiv`,
  `FirstOrder.Language.nonempty_efStrategy_graphExpanded_iff_unnestedBoundedRankEquiv`,
  `FirstOrder.Language.elementarilyEquivalent_iff_bfEquiv_graphExpanded_omega0`,
  `FirstOrder.Language.elementarilyEquivalent_iff_nonempty_efStrategy_graphExpanded_family`
- `FirstOrder.Language.SuccModTwoPair`,
  `FirstOrder.Language.bfEquiv_zero_graphExpanded_succModFour_succModTwoPair`,
  `FirstOrder.Language.unnestedBoundedRankEquiv_zero_succModFour_succModTwoPair`,
  `FirstOrder.Language.not_boundedRankEquiv_zero_succModFour_succModTwoPair`,
  `FirstOrder.Language.not_unnestedBoundedRankEquiv_one_succModFour_succModTwoPair`
- `FirstOrder.Language.potentialIso_iff_graphExpanded`,
  `FirstOrder.Language.BoundedFormulaInf.toGraphFormulaInf`,
  `FirstOrder.Language.infEquivAt_iff_graphExpanded`,
  `FirstOrder.Language.infEquivW_iff_graphExpanded`,
  `FirstOrder.Language.potentialIso_iff_infEquivAt`,
  `FirstOrder.Language.potentialIso_iff_infEquivW`,
  `TauCeti.PotentialIso.elementarilyEquivalent`,
  `FirstOrder.Language.countable_infEquivAt_nat_iff_nonempty_equiv`,
  `TauCeti.PotentialIso.finite_of_finite`,
  `FirstOrder.Language.finite_potentialIso_iff_nonempty_equiv`

## References

* Juvenal Murwanashyaka, *A non-sequential arithmetical theory with pairing*, arXiv:2509.15191
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

/-! ### Elementary equivalence and unnested Ehrenfeucht–Fraïssé theorem -/

section UnnestedEhrenfeuchtFraisse

universe u v w w' w'' o
variable {L : Language.{u, v}}

/-- Two `L`-structures are elementarily equivalent if and only if their graph expansions are
elementarily equivalent over `L.graphLanguage`. -/
theorem elementarilyEquivalent_graphExpanded_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    (L.GraphExpanded M ≅[L.graphLanguage] L.GraphExpanded N) ↔ (M ≅[L] N) := by
  simp only [elementarilyEquivalent_iff]
  constructor
  · intro h φ
    have hgr := h φ.toGraphFormula
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Empty → N) Empty.elim,
      Subsingleton.elim (default : Empty → L.GraphExpanded M) (L.toGraphExpanded ∘ Empty.elim),
      Subsingleton.elim (default : Empty → L.GraphExpanded N) (L.toGraphExpanded ∘ Empty.elim),
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → L.GraphExpanded M) (L.toGraphExpanded ∘ Fin.elim0),
      Subsingleton.elim (default : Fin 0 → L.GraphExpanded N) (L.toGraphExpanded ∘ Fin.elim0),
      BoundedFormula.realize_toGraphFormula] using hgr
  · intro h ψ
    have hL := h ψ.fromGraphFormula
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Empty → N) Empty.elim,
      Subsingleton.elim (default : Empty → L.GraphExpanded M) (L.toGraphExpanded ∘ Empty.elim),
      Subsingleton.elim (default : Empty → L.GraphExpanded N) (L.toGraphExpanded ∘ Empty.elim),
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → L.GraphExpanded M) (L.toGraphExpanded ∘ Fin.elim0),
      Subsingleton.elim (default : Fin 0 → L.GraphExpanded N) (L.toGraphExpanded ∘ Fin.elim0),
      BoundedFormula.realize_fromGraphFormula] using hL

/-- When `L` has finitely many function symbols and finitely many relation symbols across all
arities, `L.graphLanguage` has finitely many relation symbols across all arities. -/
@[expose]
instance instFiniteRelationsGraphLanguage [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] : Finite (Σ l, L.graphLanguage.Relations l) := by
  refine Finite.of_surjective (Sum.elim (baseRelSym (L := L)) graphRelSym) fun S ↦ ?_
  obtain ⟨R, hR⟩ | ⟨f, hf⟩ := baseRelSym_or_graphRelSym S
  · exact ⟨Sum.inl R, hR⟩
  · exact ⟨Sum.inr f, hf⟩

/-- Unnested rank-`k` equivalence of `n`-tuples `a` in `M` and `b` in `N`: agreement on every
unnested bounded `L`-formula with no free variables, `n` bound-variable slots, and quantifier rank
at most `k`. -/
@[expose]
def UnnestedBoundedRankEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormula Empty n, φ.IsUnnested → φ.quantifierRank ≤ k →
    (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

/-- Definitional unfolding of `FirstOrder.Language.UnnestedBoundedRankEquiv`. -/
theorem unnestedBoundedRankEquiv_def {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    L.UnnestedBoundedRankEquiv k a b =
      ∀ φ : L.BoundedFormula Empty n, φ.IsUnnested → φ.quantifierRank ≤ k →
        (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := rfl

/-- Unfolding characterization of `FirstOrder.Language.UnnestedBoundedRankEquiv`. -/
@[simp, grind =] theorem unnestedBoundedRankEquiv_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.UnnestedBoundedRankEquiv k a b ↔
      ∀ φ : L.BoundedFormula Empty n, φ.IsUnnested → φ.quantifierRank ≤ k →
        (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := Iff.rfl

namespace UnnestedBoundedRankEquiv

/-- `UnnestedBoundedRankEquiv` is reflexive. -/
theorem refl {M : Type w} [L.Structure M] (k : ℕ) {n : ℕ} (a : Fin n → M) :
    L.UnnestedBoundedRankEquiv k a a :=
  fun _ _ _ ↦ Iff.rfl

/-- `UnnestedBoundedRankEquiv` is symmetric. -/
theorem symm {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.UnnestedBoundedRankEquiv k a b) :
    L.UnnestedBoundedRankEquiv k b a :=
  fun φ hφ hr ↦ (h φ hφ hr).symm

/-- `UnnestedBoundedRankEquiv` is transitive across arbitrary structure universes. -/
theorem trans {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (h₁ : L.UnnestedBoundedRankEquiv k a b) (h₂ : L.UnnestedBoundedRankEquiv k b c) :
    L.UnnestedBoundedRankEquiv k a c :=
  fun φ hφ hr ↦ (h₁ φ hφ hr).trans (h₂ φ hφ hr)

/-- `UnnestedBoundedRankEquiv` is downward monotone in the quantifier-rank bound `k`. -/
theorem mono {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {a : Fin n → M} {b : Fin n → N}
    (h : L.UnnestedBoundedRankEquiv k₂ a b) :
    L.UnnestedBoundedRankEquiv k₁ a b :=
  fun φ hφ hr ↦ h φ hφ (hr.trans hk)

end UnnestedBoundedRankEquiv

/-- Full `BoundedRankEquiv` at rank `k` implies `UnnestedBoundedRankEquiv` at rank `k`. -/
theorem BoundedRankEquiv.unnestedBoundedRankEquiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BoundedRankEquiv k a b) : L.UnnestedBoundedRankEquiv k a b :=
  fun φ _ hr ↦ h φ hr

/-- Over any first-order language `L`, unnested rank-`k` equivalence of `(a, b)` in `(M, N)`
coincides with full rank-`k` equivalence in `(L.GraphExpanded M, L.GraphExpanded N)` over
`L.graphLanguage`. -/
theorem unnestedBoundedRankEquiv_iff_boundedRankEquiv_graphExpanded {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.UnnestedBoundedRankEquiv k a b ↔
      L.graphLanguage.BoundedRankEquiv k (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b) := by
  simp only [unnestedBoundedRankEquiv_iff, boundedRankEquiv_iff]
  constructor
  · intro h ψ hψ
    have hL := h ψ.fromGraphFormula ψ.fromGraphFormula_isUnnested
      (by rwa [BoundedFormula.quantifierRank_fromGraphFormula])
    simpa only [BoundedFormula.realize_fromGraphFormula,
      Subsingleton.elim (L.toGraphExpanded ∘ (Empty.elim : Empty → M)) Empty.elim,
      Subsingleton.elim (L.toGraphExpanded ∘ (Empty.elim : Empty → N)) Empty.elim] using hL
  · intro h φ hφ hr
    have hgr := h φ.toGraphFormula (by rwa [hφ.quantifierRank_toGraphFormula])
    simpa only [Subsingleton.elim (Empty.elim : Empty → L.GraphExpanded M)
        (L.toGraphExpanded ∘ Empty.elim),
      Subsingleton.elim (Empty.elim : Empty → L.GraphExpanded N)
        (L.toGraphExpanded ∘ Empty.elim),
      BoundedFormula.realize_toGraphFormula] using hgr

/-- **Unnested Ehrenfeucht–Fraïssé Theorem**: over any first-order language `L` with finitely many
function symbols and finitely many relation symbols across all arities, depth-`k` back-and-forth
equivalence of `(a, b)` in `(L.GraphExpanded M, L.GraphExpanded N)`, existence of a winning
`k`-round Ehrenfeucht–Fraïssé strategy between the graph expansions, and unnested rank-`k`
equivalence in `(M, N)` are equivalent. -/
theorem unnested_ehrenfeucht_fraisse_tfae [Finite (Σ l, L.Functions l)]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    List.TFAE
      [TauCeti.BFEquiv (L := L.graphLanguage) (k : Ordinal.{o}) n
        (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b),
       Nonempty (TauCeti.EFStrategy L.graphLanguage k
        (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b)),
       L.UnnestedBoundedRankEquiv k a b] := by
  have ht := ehrenfeucht_fraisse_tfae.{u, max u v, w, w', o} (L := L.graphLanguage) k
    (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b)
  tfae_have 1 ↔ 2 := ht.out 1 2
  tfae_have 2 ↔ 3 :=
    (ht.out 2 3).trans unnestedBoundedRankEquiv_iff_boundedRankEquiv_graphExpanded.symm
  tfae_finish

/-- Over a finite first-order signature, depth-`k` back-and-forth equivalence in `L.graphLanguage`
coincides with unnested rank-`k` equivalence in `L`. -/
theorem bfEquiv_graphExpanded_natCast_iff_unnestedBoundedRankEquiv
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    TauCeti.BFEquiv (L := L.graphLanguage) (k : Ordinal.{o}) n
      (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b) ↔
      L.UnnestedBoundedRankEquiv k a b :=
  (unnested_ehrenfeucht_fraisse_tfae k a b).out 1 3

/-- Over a finite first-order signature, Duplicator has a winning `k`-round Ehrenfeucht–Fraïssé
strategy between `L.GraphExpanded M` and `L.GraphExpanded N` from `(a, b)` if and only if `(a, b)`
satisfy `UnnestedBoundedRankEquiv k`. -/
theorem nonempty_efStrategy_graphExpanded_iff_unnestedBoundedRankEquiv
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    Nonempty (TauCeti.EFStrategy L.graphLanguage k
      (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b)) ↔
      L.UnnestedBoundedRankEquiv k a b :=
  (unnested_ehrenfeucht_fraisse_tfae.{u, v, w, w', 0} k a b).out 2 3

/-- Over a finite first-order signature (with function symbols and constants permitted),
first-order elementary equivalence `M ≅[L] N` is equivalent to level-`ω` back-and-forth equivalence
of the empty tuples in `L.GraphExpanded M` and `L.GraphExpanded N`. -/
theorem elementarilyEquivalent_iff_bfEquiv_graphExpanded_omega0
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    (M ≅[L] N) ↔
      TauCeti.BFEquiv (L := L.graphLanguage) (Ordinal.omega0 : Ordinal.{o}) 0
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N) := by
  rw [← elementarilyEquivalent_graphExpanded_iff,
    elementarilyEquivalent_iff_bfEquiv_omega0 (L := L.graphLanguage)]

/-- Over a finite first-order signature (with function symbols and constants permitted),
first-order elementary equivalence `M ≅[L] N` is equivalent to the existence of a winning `k`-round
Ehrenfeucht–Fraïssé strategy between `L.GraphExpanded M` and `L.GraphExpanded N` for every
`k : ℕ`. -/
theorem elementarilyEquivalent_iff_nonempty_efStrategy_graphExpanded_family
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    (M ≅[L] N) ↔
      Nonempty (∀ k : ℕ, TauCeti.EFStrategy L.graphLanguage k
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N)) := by
  rw [← elementarilyEquivalent_graphExpanded_iff,
    elementarilyEquivalent_iff_nonempty_efStrategy_family (L := L.graphLanguage)]

end UnnestedEhrenfeuchtFraisse

/-! ### Finite-cycle counterexample separating nested and unnested rank `0` -/

section SuccCycleCounterexample

universe o

/-- `succLanguage` has finitely many function symbols across all arities. -/
@[expose]
instance instFiniteFunctionsSuccLanguage : Finite (Σ l, succLanguage.Functions l) := by
  refine Finite.of_surjective (fun e : Unit ↦
    Function.const Unit (⟨1, SuccFunc.succ⟩ : Σ l, succLanguage.Functions l) e) fun ⟨_, f⟩ ↦ ?_
  cases f
  exact ⟨(), rfl⟩

/-- `succLanguage` has finitely many relation symbols across all arities. -/
@[expose]
instance instFiniteRelationsSuccLanguage : Finite (Σ l, succLanguage.Relations l) := by
  have : IsEmpty (Σ l, succLanguage.Relations l) := ⟨fun ⟨_, r⟩ ↦ r.elim⟩
  infer_instance

/-- Nontrivial disjoint-two-`2`-cycles carrier `(ℤ/2ℤ) × Fin 2` equipped with
`succ(x, b) = (x + 1, b)`. -/
@[expose]
def SuccModTwoPair : Type := ZMod 2 × Fin 2

namespace SuccModTwoPair

/-- Canonical bijection from `SuccModTwoPair` onto `ZMod 2 × Fin 2`. -/
@[expose]
def toPair : SuccModTwoPair ≃ ZMod 2 × Fin 2 := _root_.Equiv.refl (ZMod 2 × Fin 2)

/-- Canonical bijection from `ZMod 2 × Fin 2` onto `SuccModTwoPair`. -/
@[expose]
def ofPair : ZMod 2 × Fin 2 ≃ SuccModTwoPair := _root_.Equiv.refl (ZMod 2 × Fin 2)

/-- Base element `(0, 0)` of `SuccModTwoPair`. -/
@[expose]
def base : SuccModTwoPair := ofPair (0, 0)

/-- Decidable equality on `SuccModTwoPair`. -/
instance instDecidableEq : DecidableEq SuccModTwoPair :=
  inferInstanceAs (DecidableEq (ZMod 2 × Fin 2))

/-- `SuccModTwoPair` is nontrivial (`(0, 0) ≠ (1, 0)`). -/
@[expose]
instance instNontrivial : Nontrivial SuccModTwoPair := ⟨ofPair (0, 0), ofPair (1, 0), by decide⟩

/-- `SuccModTwoPair` is finite. -/
@[expose]
instance instFinite : Finite SuccModTwoPair := inferInstanceAs (Finite (ZMod 2 × Fin 2))

/-- Canonical `succLanguage`-structure on `SuccModTwoPair` acting on the first coordinate. -/
instance instStructureSuccLanguage : succLanguage.Structure SuccModTwoPair where
  funMap | .succ, xs => ofPair ((toPair (xs 0)).1 + 1, (toPair (xs 0)).2)
  RelMap r := r.elim

/-- In `SuccModTwoPair`, the successor function symbol `SuccFunc.succ` increments the first
coordinate modulo `2`. -/
@[simp, grind =] theorem funMap_succ (xs : Fin 1 → SuccModTwoPair) :
    Structure.funMap (L := succLanguage) SuccFunc.succ xs =
      ofPair ((toPair (xs 0)).1 + 1, (toPair (xs 0)).2) := rfl

end SuccModTwoPair

/-- In `SuccModFour` (`ℤ/4ℤ`), `succ(succ(0)) = 2 ≠ 0`, so `(0)` refutes `succTwiceEqFormula`. -/
theorem not_realize_succTwiceEqFormula_succModFour :
    ¬ succTwiceEqFormula.Realize Empty.elim (Function.const (Fin 1) SuccModFour.zero) := by
  rw [realize_succTwiceEqFormula]
  simp only [SuccModFour.funMap_succ, Function.const_apply]
  decide

/-- In `SuccModTwoPair` (`(ℤ/2ℤ) × Fin 2`), `succ(succ(0, 0)) = (0, 0)`, so `((0, 0))` realizes
`succTwiceEqFormula`. -/
theorem realize_succTwiceEqFormula_succModTwoPair :
    succTwiceEqFormula.Realize Empty.elim (Function.const (Fin 1) SuccModTwoPair.base) := by
  rw [realize_succTwiceEqFormula]
  simp only [SuccModTwoPair.funMap_succ, Function.const_apply]
  decide

/-- The `1`-tuples `(0)` in `SuccModFour` and `((0, 0))` in `SuccModTwoPair` are depth-`0`
back-and-forth equivalent in `succLanguage.graphLanguage`. -/
theorem bfEquiv_zero_graphExpanded_succModFour_succModTwoPair :
    TauCeti.BFEquiv (L := succLanguage.graphLanguage) (0 : Ordinal.{o}) 1
      (succLanguage.toGraphExpanded ∘ Function.const (Fin 1) SuccModFour.zero)
      (succLanguage.toGraphExpanded ∘ Function.const (Fin 1) SuccModTwoPair.base) := by
  rw [TauCeti.BFEquiv.zero, sameAtomicType_graphExpanded_iff]
  refine ⟨fun _ _ ↦ by simp, fun {k} f g _ ↦ ?_, fun {l} R _ ↦ R.elim⟩
  cases f
  have hL : Structure.funMap (L := succLanguage) SuccFunc.succ
      (Function.const (Fin 1) SuccModFour.zero ∘ g) ≠ SuccModFour.zero := by
    simp only [SuccModFour.funMap_succ, Function.comp_apply, Function.const_apply]
    decide
  have hR : Structure.funMap (L := succLanguage) SuccFunc.succ
      (Function.const (Fin 1) SuccModTwoPair.base ∘ g) ≠ SuccModTwoPair.base := by
    simp only [SuccModTwoPair.funMap_succ, Function.comp_apply, Function.const_apply]
    decide
  exact iff_of_false hL hR

/-- **Necessity of Unnestedness (Agreement on Unnested Rank `0`)**: the `1`-tuples `(0)` in
`SuccModFour` and `((0, 0))` in `SuccModTwoPair` satisfy the exact same unnested
`succLanguage`-formulas of quantifier rank `0`. -/
theorem unnestedBoundedRankEquiv_zero_succModFour_succModTwoPair :
    succLanguage.UnnestedBoundedRankEquiv 0
      (Function.const (Fin 1) SuccModFour.zero) (Function.const (Fin 1) SuccModTwoPair.base) :=
  (bfEquiv_graphExpanded_natCast_iff_unnestedBoundedRankEquiv.{0, 0, 0, 0, 0} (k := 0)).mp
    bfEquiv_zero_graphExpanded_succModFour_succModTwoPair

/-- **Necessity of Unnestedness (Separation at Nested Rank `0`)**: the `1`-tuples `(0)` in
`SuccModFour` and `((0, 0))` in `SuccModTwoPair` fail full `BoundedRankEquiv 0`, separated by the
nested rank-`0` equation `succ(succ(x₀)) = x₀`. -/
theorem not_boundedRankEquiv_zero_succModFour_succModTwoPair :
    ¬ succLanguage.BoundedRankEquiv 0
      (Function.const (Fin 1) SuccModFour.zero) (Function.const (Fin 1) SuccModTwoPair.base) := by
  intro h
  have hiff := h succTwiceEqFormula (by simp)
  exact not_realize_succTwiceEqFormula_succModFour
    (hiff.mpr realize_succTwiceEqFormula_succModTwoPair)

/-- Negative `[Nontrivial]` witness for `UnnestedBoundedRankEquiv`: at unnested quantifier rank
`1`, `(0)` in `SuccModFour` and `((0, 0))` in `SuccModTwoPair` are separated by the unnested
rank-`1` formula `∃ x₁, (succ(x₀) = x₁ ∧ succ(x₁) = x₀)`. -/
theorem not_unnestedBoundedRankEquiv_one_succModFour_succModTwoPair :
    ¬ succLanguage.UnnestedBoundedRankEquiv 1
      (Function.const (Fin 1) SuccModFour.zero) (Function.const (Fin 1) SuccModTwoPair.base) := by
  intro h
  let φ : succLanguage.BoundedFormula Empty 1 :=
    (((Term.func (L := succLanguage) SuccFunc.succ
        (Function.const (Fin 1) (Term.var (Sum.inr 0)))).bdEqual (Term.var (Sum.inr 1))) ⊓
      ((Term.func (L := succLanguage) SuccFunc.succ
        (Function.const (Fin 1) (Term.var (Sum.inr 1)))).bdEqual (Term.var (Sum.inr 0)))).ex
  have hφ_un : φ.IsUnnested :=
    ((BoundedFormula.IsUnnestedAtomic.funcEqual (L := succLanguage) SuccFunc.succ
        (Function.const (Fin 1) (Sum.inr 0)) (Sum.inr 1)).isUnnested.inf
      (BoundedFormula.IsUnnestedAtomic.funcEqual (L := succLanguage) SuccFunc.succ
        (Function.const (Fin 1) (Sum.inr 1)) (Sum.inr 0)).isUnnested).ex
  have hφ_qr : φ.quantifierRank ≤ 1 := by simp [φ]
  have hiff := h φ hφ_un hφ_qr
  have hR : φ.Realize Empty.elim (Function.const (Fin 1) SuccModTwoPair.base) := by
    dsimp only [φ]
    rw [BoundedFormula.realize_ex]
    simp only [BoundedFormula.realize_inf, Term.bdEqual, BoundedFormula.Realize]
    refine ⟨SuccModTwoPair.ofPair (1, 0), ?_, ?_⟩
    · simp only [Term.realize_func, Term.realize_var, Sum.elim_inr, SuccModTwoPair.funMap_succ,
        Function.const_apply]
      decide
    · simp only [Term.realize_func, Term.realize_var, Sum.elim_inr, SuccModTwoPair.funMap_succ,
        Function.const_apply]
      decide
  have hL := hiff.mpr hR
  dsimp only [φ] at hL
  rw [BoundedFormula.realize_ex] at hL
  simp only [BoundedFormula.realize_inf, Term.bdEqual, BoundedFormula.Realize] at hL
  obtain ⟨y, hy₁, hy₂⟩ := hL
  have h0 : Fin.snoc (α := fun _ ↦ SuccModFour) (Function.const (Fin 1) SuccModFour.zero) y 0 =
      SuccModFour.zero := rfl
  have h1 : Fin.snoc (α := fun _ ↦ SuccModFour) (Function.const (Fin 1) SuccModFour.zero) y 1 =
      y := rfl
  simp only [Term.realize_func, Term.realize_var, Sum.elim_inr, SuccModFour.funMap_succ,
    Function.const_apply, h0, h1] at hy₁ hy₂
  subst hy₁
  revert hy₂
  decide

/- Positive and negative `[Nontrivial]` witnesses for `UnnestedBoundedRankEquiv`. -/
example :
    ∃ (L : Language.{0, 0}) (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : L.Structure M) (_ : L.Structure N) (a : Fin 1 → M) (b : Fin 1 → N),
      L.UnnestedBoundedRankEquiv 0 a b ∧ ¬ L.UnnestedBoundedRankEquiv 1 a b :=
  ⟨succLanguage, SuccModFour, SuccModTwoPair, inferInstance, inferInstance, inferInstance,
    inferInstance, Function.const (Fin 1) SuccModFour.zero,
    Function.const (Fin 1) SuccModTwoPair.base,
    unnestedBoundedRankEquiv_zero_succModFour_succModTwoPair,
    not_unnestedBoundedRankEquiv_one_succModFour_succModTwoPair⟩

end SuccCycleCounterexample

/-! ### Relationalization of potential isomorphism and general Karp equivalence -/

section GeneralKarp

universe u v u' uκ w w'
variable {L : Language.{u, v}}

private theorem mem_closure_range_iff_exists_fin_term {M : Type w} [L.Structure M] {n : ℕ}
    {a : Fin n → M} {x : M} :
    x ∈ Substructure.closure L (Set.range a) ↔ ∃ t : L.Term (Fin n), t.realize a = x := by
  classical
  rw [Substructure.mem_closure_iff_exists_term]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t.relabel (Set.rangeSplitting a), ?_⟩
    rw [Term.realize_relabel]
    congr 1
    funext z
    exact Set.apply_rangeSplitting a z
  · rintro ⟨t, rfl⟩
    have hind : ∀ s : L.Term (Fin n), s.realize a ∈ Substructure.closure L (Set.range a) := by
      intro s
      induction s with
      | var i => exact Substructure.subset_closure (Set.mem_range_self i)
      | func f ts ih => exact Substructure.fun_mem _ f _ ih
    exact Substructure.mem_closure_iff_exists_term.mp (hind t)

private noncomputable def tupleClosureEmbedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (heq : ∀ t₁ t₂ : L.Term (Fin n), t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b)
    (hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
      Structure.RelMap R (fun i ↦ (ts i).realize a) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize b)) :
    Substructure.closure L (Set.range a) ↪[L] N := by
  let witnessTerm (z : Substructure.closure L (Set.range a)) : L.Term (Fin n) :=
    (mem_closure_range_iff_exists_fin_term.mp z.property).choose
  have hwit (z : Substructure.closure L (Set.range a)) : (witnessTerm z).realize a = z.val :=
    (mem_closure_range_iff_exists_fin_term.mp z.property).choose_spec
  have hval (z : Substructure.closure L (Set.range a)) (t : L.Term (Fin n))
      (ht : t.realize a = z.val) : (witnessTerm z).realize b = t.realize b :=
    (heq (witnessTerm z) t).mp ((hwit z).trans ht.symm)
  refine
    { toFun := fun z ↦ (witnessTerm z).realize b
      inj' := fun z₁ z₂ h ↦ Subtype.ext ((hwit z₁).symm.trans (((heq _ _).mpr h).trans (hwit z₂)))
      map_fun' := fun {k} f zs ↦ ?_
      map_rel' := fun {l} R zs ↦ ?_ }
  · have hfa :
        (Term.func f fun i ↦ witnessTerm (zs i)).realize a =
          (Structure.funMap f zs : Substructure.closure L (Set.range a)).val := by
      simp only [Term.realize_func, hwit]
      exact ((Substructure.closure L (Set.range a)).subtype.map_fun f zs).symm
    exact (hval (Structure.funMap f zs) (Term.func f fun i ↦ witnessTerm (zs i)) hfa).trans
      (Term.realize_func b f fun i ↦ witnessTerm (zs i))
  · have hzs : (fun i ↦ (zs i : M)) = fun i ↦ (witnessTerm (zs i)).realize a :=
      funext fun i ↦ (hwit (zs i)).symm
    exact ((hrel R fun i ↦ witnessTerm (zs i)).symm.trans
      (by rw [← hzs]; exact (Substructure.closure L (Set.range a)).subtype.map_rel R zs))

private theorem tupleClosureEmbedding_apply_term {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (heq : ∀ t₁ t₂ : L.Term (Fin n), t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b)
    (hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
      Structure.RelMap R (fun i ↦ (ts i).realize a) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize b))
    (t : L.Term (Fin n)) (z : Substructure.closure L (Set.range a)) (ht : t.realize a = z.val) :
    tupleClosureEmbedding heq hrel z = t.realize b := by
  change ((mem_closure_range_iff_exists_fin_term.mp z.property).choose).realize b = t.realize b
  exact (heq _ t).mp (((mem_closure_range_iff_exists_fin_term.mp z.property).choose_spec).trans
      ht.symm)

private theorem range_tupleClosureEmbedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (heq : ∀ t₁ t₂ : L.Term (Fin n), t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b)
    (hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
      Structure.RelMap R (fun i ↦ (ts i).realize a) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize b)) :
    (tupleClosureEmbedding heq hrel).toHom.range = Substructure.closure L (Set.range b) := by
  ext y
  rw [Hom.mem_range, mem_closure_range_iff_exists_fin_term]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := mem_closure_range_iff_exists_fin_term.mp z.property
    exact ⟨t, (tupleClosureEmbedding_apply_term heq hrel t z ht).symm⟩
  · rintro ⟨t, rfl⟩
    have hz : t.realize a ∈ Substructure.closure L (Set.range a) :=
      mem_closure_range_iff_exists_fin_term.mpr ⟨t, rfl⟩
    exact ⟨⟨t.realize a, hz⟩, tupleClosureEmbedding_apply_term heq hrel t ⟨t.realize a, hz⟩ rfl⟩

private noncomputable def tupleFGEquiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (heq : ∀ t₁ t₂ : L.Term (Fin n), t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b)
    (hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
      Structure.RelMap R (fun i ↦ (ts i).realize a) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize b)) : L.FGEquiv M N :=
  ⟨⟨Substructure.closure L (Set.range a), (tupleClosureEmbedding heq hrel).toHom.range,
      (tupleClosureEmbedding heq hrel).equivRange⟩,
    Substructure.fg_iff_exists_fin_generating_family.mpr ⟨n, a, rfl⟩⟩

private theorem tupleFGEquiv_le_of_comp {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n m : ℕ} {a : Fin n → M} {b : Fin n → N}
    {a' : Fin m → M} {b' : Fin m → N} (g : Fin n → Fin m)
    (ha : a' ∘ g = a) (hb : b' ∘ g = b)
    (heq : ∀ t₁ t₂ : L.Term (Fin n), t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b)
    (hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
      Structure.RelMap R (fun i ↦ (ts i).realize a) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize b))
    (heq' : ∀ t₁ t₂ : L.Term (Fin m),
      t₁.realize a' = t₂.realize a' ↔ t₁.realize b' = t₂.realize b')
    (hrel' : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin m)),
      Structure.RelMap R (fun i ↦ (ts i).realize a') ↔
        Structure.RelMap R (fun i ↦ (ts i).realize b')) :
    tupleFGEquiv heq hrel ≤ tupleFGEquiv heq' hrel' := by
  have hsub : Set.range a ⊆ Set.range a' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, congr_fun ha i⟩
  have hle : (tupleFGEquiv heq hrel).val.dom ≤ (tupleFGEquiv heq' hrel').val.dom :=
    Substructure.closure_mono hsub
  refine (PartialEquiv.le_def _ _).mpr ⟨hle, ?_⟩
  ext z
  obtain ⟨t, ht⟩ := mem_closure_range_iff_exists_fin_term.mp z.property
  have ht_a' : (t.relabel g).realize a' = z.val := by rw [Term.realize_relabel, ha, ht]
  have ht_b' : (t.relabel g).realize b' = t.realize b := by rw [Term.realize_relabel, hb]
  change (tupleClosureEmbedding heq' hrel' (Substructure.inclusion hle z) : N) =
    (tupleClosureEmbedding heq hrel z : N)
  rw [tupleClosureEmbedding_apply_term heq' hrel' (t.relabel g)
      (Substructure.inclusion hle z) ht_a',
    tupleClosureEmbedding_apply_term heq hrel t z ht, ht_b']

private theorem atomic_agree_of_isTupleBFSystem_graphExpanded {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    {S : Set (Σ n, (Fin n → L.GraphExpanded M) × (Fin n → L.GraphExpanded N))}
    (hS : TauCeti.IsTupleBFSystem (L := L.graphLanguage) S)
    {n : ℕ} {a : Fin n → L.GraphExpanded M} {b : Fin n → L.GraphExpanded N}
    (hab : ⟨n, a, b⟩ ∈ S) (φ : L.BoundedFormula Empty n) :
    φ.Realize Empty.elim (L.ofGraphExpanded ∘ a) ↔
      φ.Realize Empty.elim (L.ofGraphExpanded ∘ b) := by
  have hinf := hS.realize_iff (BoundedFormula.toInf (ι := Empty) φ.toGraphFormula) hab
    Empty.elim Empty.elim
  have hL :
      (BoundedFormula.toInf (ι := Empty) φ.toGraphFormula).Realize Empty.elim a ↔
        φ.Realize Empty.elim (L.ofGraphExpanded ∘ a) := by
    rw [BoundedFormula.realize_toInf]
    exact BoundedFormula.realize_toGraphFormula φ Empty.elim (L.ofGraphExpanded ∘ a)
  have hR :
      (BoundedFormula.toInf (ι := Empty) φ.toGraphFormula).Realize Empty.elim b ↔
        φ.Realize Empty.elim (L.ofGraphExpanded ∘ b) := by
    rw [BoundedFormula.realize_toInf]
    exact BoundedFormula.realize_toGraphFormula φ Empty.elim (L.ofGraphExpanded ∘ b)
  exact hL.symm.trans (hinf.trans hR)

/-- **Relationalization Invariance of Potential Isomorphism**: over any first-order language `L`
(with function symbols and constants of arbitrary arity and cardinality) and across independent
structure universes (empty carriers included), `M` and `N` are potentially isomorphic as
`L`-structures if and only if `L.GraphExpanded M` and `L.GraphExpanded N` are potentially
isomorphic as `L.graphLanguage`-structures. -/
theorem potentialIso_iff_graphExpanded {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    TauCeti.PotentialIso (L := L) M N ↔
      TauCeti.PotentialIso (L := L.graphLanguage) (L.GraphExpanded M) (L.GraphExpanded N) := by
  constructor
  · intro h
    obtain ⟨T, ⟨f₀, hf₀⟩, hforth, hback⟩ := TauCeti.potentialIso_def.mp h
    let S : Set (Σ n, (Fin n → L.GraphExpanded M) × (Fin n → L.GraphExpanded N)) :=
      {p | ∃ f ∈ T, ∃ a' : Fin p.1 → f.val.dom,
        (∀ i, L.toGraphExpanded (a' i : M) = p.2.1 i) ∧
          (∀ i, L.toGraphExpanded (f.val.toEmbedding (a' i)) = p.2.2 i)}
    have extend {f g : L.FGEquiv M N} (hfg : f ≤ g) {n : ℕ}
        (a' : Fin n → f.val.dom) {b : Fin n → L.GraphExpanded N}
        (hb : ∀ i, L.toGraphExpanded (f.val.toEmbedding (a' i)) = b i) (i : Fin n) :
        L.toGraphExpanded
          (g.val.toEmbedding
            (Substructure.inclusion (PartialEquiv.dom_le_dom hfg) (a' i))) = b i := by
      rw [← hb i]
      exact congrArg L.toGraphExpanded
        (congrArg Subtype.val (PartialEquiv.toEquiv_inclusion_apply hfg (a' i)))
    have hS : TauCeti.IsTupleBFSystem (L := L.graphLanguage) S :=
      { empty_mem := ⟨f₀, hf₀, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        sameAtomicType := by
          rintro n a b ⟨f, _, a', ha, hb⟩
          have ha_eq : a = L.toGraphExpanded ∘ fun i ↦ (a' i : M) :=
            funext fun i ↦ (ha i).symm
          have hb_eq : b = L.toGraphExpanded ∘ fun i ↦ f.val.toEmbedding (a' i) :=
            funext fun i ↦ (hb i).symm
          rw [ha_eq, hb_eq, sameAtomicType_graphExpanded_iff]
          refine ⟨fun i j ↦ ?_, fun {k} fn g r ↦ ?_, fun {l} R g ↦ ?_⟩
          · exact ⟨fun hij ↦ congrArg f.val.toEmbedding (Subtype.ext hij),
              fun hij ↦ congrArg Subtype.val (f.val.toEmbedding.injective hij)⟩
          · have hsub :
                Structure.funMap (L := L) fn ((fun i ↦ (a' i : M)) ∘ g) =
                  (Structure.funMap fn (a' ∘ g) : f.val.dom) :=
              (f.val.dom.subtype.map_fun fn (a' ∘ g)).symm
            have hemb :
                Structure.funMap (L := L) fn ((fun i ↦ f.val.toEmbedding (a' i)) ∘ g) =
                  f.val.toEmbedding (Structure.funMap fn (a' ∘ g)) :=
              (f.val.toEmbedding.map_fun fn (a' ∘ g)).symm
            rw [hsub, hemb]
            exact Subtype.ext_iff.symm.trans f.val.toEmbedding.injective.eq_iff.symm
          · exact (f.val.dom.subtype.map_rel R (a' ∘ g)).trans
              (f.val.toEmbedding.map_rel R (a' ∘ g)).symm
        forth := by
          rintro n a b ⟨f, hf, a', ha, hb⟩ x
          obtain ⟨g, hg, hx, hfg⟩ := hforth f hf (L.ofGraphExpanded x)
          let c := Substructure.inclusion (PartialEquiv.dom_le_dom hfg) ∘ a'
          refine ⟨L.toGraphExpanded (g.val.toEmbedding ⟨L.ofGraphExpanded x, hx⟩),
            g, hg, Fin.snoc c ⟨L.ofGraphExpanded x, hx⟩, ?_, ?_⟩
          · exact fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simpa [c] using ha j) i
          · exact fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simpa [c] using extend hfg a' hb j) i
        back := by
          rintro n a b ⟨f, hf, a', ha, hb⟩ y
          obtain ⟨g, hg, hy, hfg⟩ := hback f hf (L.ofGraphExpanded y)
          let c := Substructure.inclusion (PartialEquiv.dom_le_dom hfg) ∘ a'
          let x := g.val.toEquiv.symm ⟨L.ofGraphExpanded y, hy⟩
          refine ⟨L.toGraphExpanded (x : M), g, hg, Fin.snoc c x, ?_, ?_⟩
          · exact fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simpa [c] using ha j) i
          · exact fun i ↦ Fin.lastCases (by simp [x])
              (fun j ↦ by simpa [c] using extend hfg a' hb j) i }
    exact hS.potentialIso
  · intro h
    obtain ⟨S, hS⟩ := h.exists_isTupleBFSystem
    have heq_of {n : ℕ} {a : Fin n → L.GraphExpanded M} {b : Fin n → L.GraphExpanded N}
        (hab : ⟨n, a, b⟩ ∈ S) (t₁ t₂ : L.Term (Fin n)) :
        t₁.realize (L.ofGraphExpanded ∘ a) = t₂.realize (L.ofGraphExpanded ∘ a) ↔
          t₁.realize (L.ofGraphExpanded ∘ b) = t₂.realize (L.ofGraphExpanded ∘ b) := by
      have hφ := atomic_agree_of_isTupleBFSystem_graphExpanded hS hab
        ((t₁.relabel Sum.inr).bdEqual (t₂.relabel Sum.inr))
      simpa only [Term.bdEqual, BoundedFormula.Realize, Term.realize_relabel,
        show Sum.elim (Empty.elim : Empty → M) (L.ofGraphExpanded ∘ a) ∘ Sum.inr =
          L.ofGraphExpanded ∘ a from rfl,
        show Sum.elim (Empty.elim : Empty → N) (L.ofGraphExpanded ∘ b) ∘ Sum.inr =
          L.ofGraphExpanded ∘ b from rfl] using hφ
    have hrel_of {n : ℕ} {a : Fin n → L.GraphExpanded M} {b : Fin n → L.GraphExpanded N}
        (hab : ⟨n, a, b⟩ ∈ S) {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)) :
        Structure.RelMap R (fun i ↦ (ts i).realize (L.ofGraphExpanded ∘ a)) ↔
          Structure.RelMap R (fun i ↦ (ts i).realize (L.ofGraphExpanded ∘ b)) := by
      have hφ := atomic_agree_of_isTupleBFSystem_graphExpanded hS hab
        (R.boundedFormula fun i ↦ (ts i).relabel Sum.inr)
      simpa only [Relations.boundedFormula, BoundedFormula.Realize, Term.realize_relabel,
        show Sum.elim (Empty.elim : Empty → M) (L.ofGraphExpanded ∘ a) ∘ Sum.inr =
          L.ofGraphExpanded ∘ a from rfl,
        show Sum.elim (Empty.elim : Empty → N) (L.ofGraphExpanded ∘ b) ∘ Sum.inr =
          L.ofGraphExpanded ∘ b from rfl] using hφ
    let T : Set (L.FGEquiv M N) :=
      {f | ∃ (n : ℕ) (a : Fin n → L.GraphExpanded M) (b : Fin n → L.GraphExpanded N)
        (hab : ⟨n, a, b⟩ ∈ S), f = tupleFGEquiv (heq_of hab) (hrel_of hab)}
    refine TauCeti.potentialIso_def.mpr ⟨T, ?_, ?_, ?_⟩
    · exact ⟨tupleFGEquiv (heq_of hS.empty_mem) (hrel_of hS.empty_mem),
        0, Fin.elim0, Fin.elim0, hS.empty_mem, rfl⟩
    · rintro _ ⟨n, a, b, hab, rfl⟩ m
      obtain ⟨y, hxy⟩ := hS.forth hab (L.toGraphExpanded m)
      refine ⟨tupleFGEquiv (heq_of hxy) (hrel_of hxy),
        ⟨n + 1, Fin.snoc a (L.toGraphExpanded m), Fin.snoc b y, hxy, rfl⟩, ?_, ?_⟩
      · change m ∈ Substructure.closure L
          (Set.range (L.ofGraphExpanded ∘ Fin.snoc a (L.toGraphExpanded m)))
        exact Substructure.subset_closure ⟨Fin.last n, by simp⟩
      · exact tupleFGEquiv_le_of_comp Fin.castSucc
          (funext fun i ↦ by simp) (funext fun i ↦ by simp)
          (heq_of hab) (hrel_of hab) (heq_of hxy) (hrel_of hxy)
    · rintro _ ⟨n, a, b, hab, rfl⟩ y
      obtain ⟨x, hxy⟩ := hS.back hab (L.toGraphExpanded y)
      refine ⟨tupleFGEquiv (heq_of hxy) (hrel_of hxy),
        ⟨n + 1, Fin.snoc a x, Fin.snoc b (L.toGraphExpanded y), hxy, rfl⟩, ?_, ?_⟩
      · change y ∈ (tupleClosureEmbedding (heq_of hxy) (hrel_of hxy)).toHom.range
        rw [range_tupleClosureEmbedding]
        exact Substructure.subset_closure ⟨Fin.last n, by simp⟩
      · exact tupleFGEquiv_le_of_comp Fin.castSucc
          (funext fun i ↦ by simp) (funext fun i ↦ by simp)
          (heq_of hab) (hrel_of hab) (heq_of hxy) (hrel_of hxy)

namespace BoundedFormulaInf

/-- Carrier-polymorphic translation of an `L_{∞ω}` bounded formula at an arbitrary branching
carrier `κ` into `(L.graphLanguage)_{∞ω}` at the exact same branching carrier `κ`. -/
@[expose]
def toGraphFormulaInf {κ : Type uκ} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormulaInf κ α n → L.graphLanguage.BoundedFormulaInf κ α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => BoundedFormula.toInf ((BoundedFormula.equal t₁ t₂).toGraphFormula)
  | _, .rel R ts => BoundedFormula.toInf ((BoundedFormula.rel R ts).toGraphFormula)
  | _, .imp φ ψ => φ.toGraphFormulaInf.imp ψ.toGraphFormulaInf
  | _, .all φ => φ.toGraphFormulaInf.all
  | _, .iSup φs => .iSup fun i ↦ (φs i).toGraphFormulaInf
  | _, .iInf φs => .iInf fun i ↦ (φs i).toGraphFormulaInf

/-- `toGraphFormulaInf` preserves `falsum`. -/
@[simp, grind =] theorem toGraphFormulaInf_falsum {κ : Type uκ} {α : Type u'} {n : ℕ} :
    (falsum : L.BoundedFormulaInf κ α n).toGraphFormulaInf = falsum := rfl

/-- `toGraphFormulaInf` distributes over implication. -/
@[simp, grind =] theorem toGraphFormulaInf_imp {κ : Type uκ} {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormulaInf κ α n) :
    (φ.imp ψ).toGraphFormulaInf = φ.toGraphFormulaInf.imp ψ.toGraphFormulaInf := rfl

/-- `toGraphFormulaInf` commutes with universal quantification. -/
@[simp, grind =] theorem toGraphFormulaInf_all {κ : Type uκ} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormulaInf κ α (n + 1)) :
    φ.all.toGraphFormulaInf = φ.toGraphFormulaInf.all := rfl

/-- `toGraphFormulaInf` distributes over indexed disjunctions. -/
@[simp, grind =] theorem toGraphFormulaInf_iSup {κ : Type uκ} {α : Type u'} {n : ℕ}
    (φs : κ → L.BoundedFormulaInf κ α n) :
    (iSup φs).toGraphFormulaInf = iSup fun i ↦ (φs i).toGraphFormulaInf := rfl

/-- `toGraphFormulaInf` distributes over indexed conjunctions. -/
@[simp, grind =] theorem toGraphFormulaInf_iInf {κ : Type uκ} {α : Type u'} {n : ℕ}
    (φs : κ → L.BoundedFormulaInf κ α n) :
    (iInf φs).toGraphFormulaInf = iInf fun i ↦ (φs i).toGraphFormulaInf := rfl

/-- Over `L.GraphExpanded M`, `φ.toGraphFormulaInf` has the exact same realization as `φ` in `M`
at every branching carrier `κ` (including `Empty`, `ℕ`, and uncountable carriers) and on every
carrier `M` (empty carriers included). -/
@[simp, grind =] theorem realize_toGraphFormulaInf {κ : Type uκ} {α : Type u'} {M : Type w}
    [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf κ α n) (v : α → M) (xs : Fin n → M),
      φ.toGraphFormulaInf.Realize (L.toGraphExpanded ∘ v) (L.toGraphExpanded ∘ xs) ↔
        φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [toGraphFormulaInf, BoundedFormula.realize_toInf,
      BoundedFormula.realize_toGraphFormula, BoundedFormula.Realize, realize_equal]
  | _, .rel R ts, v, xs => by
    simp only [toGraphFormulaInf, BoundedFormula.realize_toInf,
      BoundedFormula.realize_toGraphFormula, BoundedFormula.Realize, realize_rel]
  | _, .imp φ ψ, v, xs => by
    simp [realize_toGraphFormulaInf φ v xs, realize_toGraphFormulaInf ψ v xs]
  | _, .all φ, v, xs => by
    simp only [toGraphFormulaInf_all, realize_all]
    exact forall_congr' fun x ↦ realize_toGraphFormulaInf φ v (Fin.snoc xs x)
  | _, .iSup φs, v, xs => by simp [fun i ↦ realize_toGraphFormulaInf (φs i) v xs]
  | _, .iInf φs, v, xs => by simp [fun i ↦ realize_toGraphFormulaInf (φs i) v xs]

end BoundedFormulaInf

/-- **Carrier-Polymorphic Infinitary Graph Equivalence**: at every branching carrier `κ`, two
`L`-structures `M` and `N` satisfy the same `L_{∞ω}`-sentences with branching carrier `κ` if and
only if `L.GraphExpanded M` and `L.GraphExpanded N` satisfy the same
`(L.graphLanguage)_{∞ω}`-sentences with branching carrier `κ`. -/
theorem infEquivAt_iff_graphExpanded (κ : Type uκ) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    TauCeti.InfEquivAt (L := L) κ M N ↔
      TauCeti.InfEquivAt (L := L.graphLanguage) κ (L.GraphExpanded M) (L.GraphExpanded N) := by
  simp only [TauCeti.infEquivAt_iff_forall_realize]
  constructor
  · intro h ψ
    have hL := h ψ.backTranslate
    have hM := BoundedFormulaInf.realize_backTranslate (M := M) ψ Empty.elim Fin.elim0
    have hN := BoundedFormulaInf.realize_backTranslate (M := N) ψ Empty.elim Fin.elim0
    exact hM.symm.trans (hL.trans hN)
  · intro h φ
    have hgr := h φ.toGraphFormulaInf
    simpa only [Subsingleton.elim (Empty.elim : Empty → L.GraphExpanded M)
        (L.toGraphExpanded ∘ Empty.elim),
      Subsingleton.elim (Empty.elim : Empty → L.GraphExpanded N)
        (L.toGraphExpanded ∘ Empty.elim),
      Subsingleton.elim (Fin.elim0 : Fin 0 → L.GraphExpanded M)
        (L.toGraphExpanded ∘ Fin.elim0),
      Subsingleton.elim (Fin.elim0 : Fin 0 → L.GraphExpanded N)
        (L.toGraphExpanded ∘ Fin.elim0),
      BoundedFormulaInf.realize_toGraphFormulaInf] using hgr

/-- Full infinitary equivalence `TauCeti.InfEquivW` is invariant under passing to
`L.GraphExpanded`. -/
theorem infEquivW_iff_graphExpanded {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    TauCeti.InfEquivW (L := L) M N ↔
      TauCeti.InfEquivW (L := L.graphLanguage) (L.GraphExpanded M) (L.GraphExpanded N) := by
  rw [TauCeti.infEquivW_iff, TauCeti.infEquivW_iff]
  exact forall_congr' fun κ ↦ infEquivAt_iff_graphExpanded κ

/-- **General Karp Theorem (Forward Direction)**: over any first-order language `L` (with function
symbols permitted), potentially isomorphic structures satisfy the same `L_{∞ω}`-sentences at every
branching carrier `κ`. -/
theorem _root_.TauCeti.PotentialIso.infEquivAt_any {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : TauCeti.PotentialIso (L := L) M N) (κ : Type uκ) :
    TauCeti.InfEquivAt (L := L) κ M N :=
  (infEquivAt_iff_graphExpanded κ).mpr ((potentialIso_iff_graphExpanded.mp h).infEquivAt κ)

/-- **General Karp Theorem (Converse Direction)**: over any first-order language `L` (with function
symbols permitted), if `N` admits an `IndexCoding` into `κ` and `M, N` satisfy the same
`L_{∞ω}`-sentences at carrier `κ`, then `M` and `N` are potentially isomorphic. -/
theorem _root_.TauCeti.InfEquivAt.potentialIso_any {M : Type w} {N : Type w'} {κ : Type uκ}
    [L.Structure M] [L.Structure N] (cN : TauCeti.IndexCoding N κ)
    (h : TauCeti.InfEquivAt (L := L) κ M N) :
    TauCeti.PotentialIso (L := L) M N :=
  potentialIso_iff_graphExpanded.mpr
    (((infEquivAt_iff_graphExpanded κ).mp h).potentialIso (L.indexCodingGraphExpanded cN))

/-- **General Karp Theorem at a Coded Carrier**: over any first-order language `L`, when `N` is
coded into `κ`, `M` and `N` are potentially isomorphic if and only if they satisfy the same
`L_{∞ω}`-sentences at carrier `κ`. -/
theorem potentialIso_iff_infEquivAt {M : Type w} {N : Type w'} {κ : Type uκ}
    [L.Structure M] [L.Structure N] (cN : TauCeti.IndexCoding N κ) :
    TauCeti.PotentialIso (L := L) M N ↔ TauCeti.InfEquivAt (L := L) κ M N :=
  ⟨fun h ↦ h.infEquivAt_any κ, fun h ↦ h.potentialIso_any cN⟩

/-- **General Karp Theorem**: over any first-order language `L`, two structures `M` and `N` (in
independent universes, empty carriers included) are potentially isomorphic if and only if they
satisfy the same `L_{∞ω}`-sentences across all carriers in the joint universe `Type (max w w')`. -/
theorem potentialIso_iff_infEquivW {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    TauCeti.PotentialIso (L := L) M N ↔ TauCeti.InfEquivW (L := L) M N :=
  potentialIso_iff_graphExpanded.trans
    (TauCeti.karp_theorem.trans infEquivW_iff_graphExpanded.symm)

/-- Over any first-order language `L` (with function symbols and constants permitted), potential
isomorphism implies first-order elementary equivalence `M ≅[L] N`. -/
theorem _root_.TauCeti.PotentialIso.elementarilyEquivalent {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : TauCeti.PotentialIso (L := L) M N) : M ≅[L] N :=
  (h.infEquivAt_any Empty).elementarilyEquivalent

/-- **General Countable Karp Theorem**: over any first-order language `L` (of arbitrary
cardinality, with function symbols permitted), countable structures `M` and `N` satisfy the same
`L_{ω₁ω}`-sentences if and only if they are `L`-isomorphic. -/
theorem countable_infEquivAt_nat_iff_nonempty_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N] :
    TauCeti.InfEquivAt (L := L) ℕ M N ↔ Nonempty (M ≃[L] N) :=
  (infEquivAt_iff_graphExpanded ℕ).trans
    (TauCeti.countable_infEquivAt_nat_iff_iso.trans nonempty_equiv_graphExpanded_iff)

/-- Over any first-order language `L` (with function symbols permitted), any structure potentially
isomorphic to a finite structure `M` is itself finite. -/
theorem _root_.TauCeti.PotentialIso.finite_of_finite {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Finite M] (h : TauCeti.PotentialIso (L := L) M N) :
    Finite N :=
  L.ofGraphExpanded.finite_iff.mp (potentialIso_iff_graphExpanded.mp h).finite

/-- Over any first-order language `L` (with function symbols permitted), a structure `N` (with no
prior cardinality assumption) is potentially isomorphic to a finite structure `M` if and only if
`M` and `N` are `L`-isomorphic. -/
theorem finite_potentialIso_iff_nonempty_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Finite M] :
    TauCeti.PotentialIso (L := L) M N ↔ Nonempty (M ≃[L] N) :=
  potentialIso_iff_graphExpanded.trans
    (TauCeti.finite_potentialIso_iff_iso.trans nonempty_equiv_graphExpanded_iff)

end GeneralKarp

end FirstOrder.Language
