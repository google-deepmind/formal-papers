module

public import TauCeti.Combinatorics.SimpleGraph.RelationalConfiguration
public import TauCeti.ModelTheory.RelationalConfiguration.BackAndForth
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf
public import TauCeti.ModelTheory.Scott.CharacteristicSentence
public import TauCeti.ModelTheory.Scott.Rank
public import TauCeti.SetTheory.Descriptive.EZero

import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.ModelTheory.Scott.Finite
import TauCeti.ModelTheory.Scott.Height
import TauCeti.ModelTheory.Scott.Isomorphism
import TauCeti.SetTheory.Descriptive.ClosedEquivalence
import TauCeti.SetTheory.Descriptive.GenericErgodicity

/-!
# Coded Scott Sentences, Borel Individual Orbits, Generic Ergodicity, and Smoothness

This module develops the Scott analysis and invariant descriptive set theory of relational
configurations `TauCeti.RelationalConfiguration L V`:

1. **Coded Scott ranks, canonical Scott sentences, and Borel individual orbits.**
   Each configuration `c` carries its internal stabilization ordinal `selfStabilizationOrdinal c`
   and internal Scott rank `internalScottRank c` decoded via `c.toStructure`. Both are invariant
   under `isoSetoid L V`, satisfy `1 ≤ internalScottRank c` and
   `selfStabilizationOrdinal c ≤ internalScottRank c ≤ selfStabilizationOrdinal c + 1` (with strict
   inequality on finite carriers), lie below `ω₁` on countable carriers, and isolate isomorphism at
   depth `internalScottRank c + ω`. In countable relational vocabularies on countable carriers,
   `scottSentence c : L.Sentenceω` cuts out `{d | isoSetoid L V c d}` — equivalently the orbit
   `MulAction.orbit (Equiv.Perm V) c` — as an `L_{ω₁ω}` model class, making every individual orbit
   Borel and standard Borel. On finite carriers `scottSentence c` characterizes `c` across all
   cardinalities, and in finite relational vocabularies `characteristicSentence c` does so in
   first-order logic.

2. **Generic ergodicity and comeagre-orbit dichotomy on invariant subspaces.**
   On an isomorphism-invariant subset `K` of configurations over a countable carrier `V` with a
   dense `Equiv.Perm.finitary V`-orbit, the restricted finitary action is topologically transitive,
   forcing every invariant Baire-measurable subset of `K` (and hence every isomorphism trace in `K`
   for countable vocabularies) to be meagre or comeagre in `K`. When `K` is closed and nonempty, at
   most one isomorphism class has comeagre trace in `K`; if every isomorphism trace in `K` is
   meagre, neither `(isoSetoid L V).comap Subtype.val` nor `isoSetoid L V` is smooth.

3. **Smoothness vs. non-smoothness dichotomy via `E₀`.**
   `isoSetoid L V` is smooth on finite carriers and whenever the (global or restricted) quotient is
   countable, witnessed on `[Nontrivial]` carriers by `isoSetoid Language.empty ℕ` and
   `isoSetoid Language.graph (Fin 2)`. Conversely, the continuous looped-ray family
   `eZeroGraphCode` on `Finset ℕ × ℕ`, transported to `ℕ` along a bijection, continuously reduces
   `TauCeti.eZero` (`E₀`) to `isoSetoid Language.graph ℕ`, proving non-smoothness and failure of
   countable quotient separation for countable graphs.

## Main definitions

* `PaperLib.RelationalConfiguration.orbitRank`,
  `PaperLib.RelationalConfiguration.selfStabilizationOrdinal`, and
  `PaperLib.RelationalConfiguration.internalScottRank`: coded tuple orbit rank, internal
  stabilization ordinal, and internal Scott rank of a relational configuration.
* `PaperLib.RelationalConfiguration.scottSentenceAt`,
  `PaperLib.RelationalConfiguration.scottSentence`, and
  `PaperLib.RelationalConfiguration.characteristicSentence`: level-`α` and canonical coded Scott
  sentences in `L_{ω₁ω}` and first-order characteristic sentences on finite carriers.
* `PaperLib.RelationalConfiguration.eZeroGraphCode`: continuous looped-ray encoding of `E₀` into
  `RelationalConfiguration Language.graph (Finset ℕ × ℕ)`.

## Main results

* `PaperLib.RelationalConfiguration.selfStabilizationOrdinal_eq_of_isoSetoid`,
  `PaperLib.RelationalConfiguration.internalScottRank_eq_of_isoSetoid`, and
  `PaperLib.RelationalConfiguration.bfEquivSetoid_internalScottRank_add_omega0_iff_isoSetoid`:
  isomorphism invariance and `ω`-step isolation of coded Scott ranks.
* `PaperLib.RelationalConfiguration.realize_scottSentence`,
  `PaperLib.RelationalConfiguration.modelsOf_scottSentence`,
  `PaperLib.RelationalConfiguration.modelsOf_scottSentence_eq_orbit`,
  `PaperLib.RelationalConfiguration.measurableSet_setOf_isoSetoid_left`,
  `PaperLib.RelationalConfiguration.measurableSet_orbit_perm`, and
  `PaperLib.RelationalConfiguration.standardBorelSpace_isoClass`: Scott's isomorphism theorem and
  Borelness and standard Borelness of individual isomorphism classes and orbits.
* `PaperLib.RelationalConfiguration.realize_scottSentence_of_finite`,
  `PaperLib.RelationalConfiguration.modelsOf_scottSentence_of_finite`,
  `PaperLib.RelationalConfiguration.modelsOf_scottSentence_eq_empty_of_finite_of_infinite`, and
  `PaperLib.RelationalConfiguration.modelsOf_characteristicSentence`: finite-carrier unconditional
  categoricity and first-order definability.
* `PaperLib.RelationalConfiguration.isMeagre_or_mem_residual_of_finitary_dense`,
  `PaperLib.RelationalConfiguration.isMeagre_or_mem_residual_isoClass_on`,
  `PaperLib.RelationalConfiguration.isoSetoid_of_mem_residual_on`, and
  `PaperLib.RelationalConfiguration.not_isSmooth_isoSetoid_of_forall_isMeagre_on`: generic
  ergodicity, comeagre-orbit uniqueness, and non-smoothness from meagre traces.
* `PaperLib.RelationalConfiguration.isSmooth_isoSetoid_of_finite`,
  `PaperLib.RelationalConfiguration.isSmooth_comap_isoSetoid_of_countable_quotient`, and
  `PaperLib.RelationalConfiguration.isSmooth_isoSetoid_of_countable_quotient`: smoothness on finite
  carriers and countable quotients.
* `PaperLib.RelationalConfiguration.continuous_eZeroGraphCode`,
  `PaperLib.RelationalConfiguration.eZero_iff_isoSetoid_eZeroGraphCode`,
  `PaperLib.RelationalConfiguration.borelReducible_eZero_isoSetoid_graph_nat`,
  `PaperLib.RelationalConfiguration.not_isSmooth_isoSetoid_graph_nat`, and
  `PaperLib.RelationalConfiguration.not_countablySeparated_quotient_isoSetoid_graph_nat`:
  continuous Borel reduction of `E₀` to countable graph isomorphism and non-smoothness.

## References

* Dana Scott, *Logic with denumerably long formulas and finite strings of quantifiers*, in
  *The Theory of Models* (1965), Elsevier eBooks, DOI `10.1016/b978-0-7204-2233-7.50036-8`.
* H. Jerome Keisler, *Model Theory for Infinitary Logic*, Studies in Logic and the Foundations of
  Mathematics 62, North-Holland, Amsterdam, 1971, ISBN `0-7204-2258-2`.
* Jon Barwise, *Admissible Sets and Structures*, Perspectives in Mathematical Logic, Springer,
  1975, DOI `10.1007/978-3-662-11035-5`.
* Leo A. Harrington, Alexander S. Kechris, and Alain Louveau, *A Glimm–Effros dichotomy for Borel
  equivalence relations*, Journal of the American Mathematical Society, 1990,
  DOI `10.1090/s0894-0347-1990-1057041-5`.
* Wilfrid Hodges, *Model Theory*, Cambridge University Press, 1993, ISBN `978-0-521-30442-9`,
  DOI `10.1017/cbo9780511551574`.
* Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, 1995, ISBN `0-387-94374-9`, DOI `10.1007/978-1-4612-4190-4`,
  MR1321597.
* Howard S. Becker and Alexander S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
  Cambridge University Press, 1996, DOI `10.1017/cbo9780511735264`.
* Greg Hjorth, *Classification and Orbit Equivalence Relations*, Mathematical Surveys and
  Monographs, American Mathematical Society, 1999, DOI `10.1090/surv/075`.
* Su Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008,
  DOI `10.1201/9781584887942`.
* Antonio Montalbán, *A robuster Scott rank*, Proceedings of the American Mathematical Society,
  2015, DOI `10.1090/proc/12669`.
-/

public section

universe u v w w' o uι

open FirstOrder FirstOrder.Language Filter MeasureTheory Set Topology
open scoped Ordinal Pointwise

namespace PaperLib.RelationalConfiguration

open TauCeti TauCeti.RelationalConfiguration

/-! ### Section 1: Coded Scott sentences, characteristic sentences, and internal ranks -/

section InternalRanks

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w}

private theorem bfEquiv_comp_equiv_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (α : Ordinal.{o}) {n : ℕ} (a b : Fin n → M) :
    BFEquiv (L := L) α n (e ∘ a) (e ∘ b) ↔ BFEquiv (L := L) α n a b :=
  ⟨fun h ↦ (e.bfEquiv α a).trans (h.trans (e.bfEquiv α b).symm),
    fun h ↦ (e.bfEquiv α a).symm.trans (h.trans (e.bfEquiv α b))⟩

private theorem selfStabilizesCompletely_of_equiv {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {α : Ordinal.{o}}
    (h : TauCeti.SelfStabilizesCompletely (L := L) M α) :
    TauCeti.SelfStabilizesCompletely (L := L) N α := by
  rw [TauCeti.selfStabilizesCompletely_def] at h ⊢
  intro n a b
  have ha : e ∘ (e.symm ∘ a) = a := funext fun i ↦ e.apply_symm_apply (a i)
  have hb : e ∘ (e.symm ∘ b) = b := funext fun i ↦ e.apply_symm_apply (b i)
  conv_lhs => rw [← ha, ← hb, bfEquiv_comp_equiv_iff e α]
  conv_rhs => rw [← ha, ← hb, bfEquiv_comp_equiv_iff e (α + 1)]
  exact h n (e.symm ∘ a) (e.symm ∘ b)

private theorem mem_orbitStable_comp_equiv {M N : Type w} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {n : ℕ} (a : Fin n → M) {α : Ordinal.{w}}
    (h : α ∈ TauCeti.orbitStable (L := L) a) :
    α ∈ TauCeti.orbitStable (L := L) (e ∘ a) := by
  rw [TauCeti.mem_orbitStable_iff] at h ⊢
  intro b hab β
  have hb : e ∘ (e.symm ∘ b) = b := funext fun i ↦ e.apply_symm_apply (b i)
  rw [← hb] at hab ⊢
  rw [bfEquiv_comp_equiv_iff e] at hab ⊢
  exact h (e.symm ∘ b) hab β

private theorem orbitRank_comp_equiv {M N : Type w} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {n : ℕ} (a : Fin n → M) :
    TauCeti.orbitRank (L := L) (e ∘ a) = TauCeti.orbitRank (L := L) a := by
  apply le_antisymm
  · exact TauCeti.orbitRank_le (e ∘ a)
      (mem_orbitStable_comp_equiv e a (TauCeti.orbitRank_mem_orbitStable a))
  · have ha : e.symm ∘ (e ∘ a) = a := funext fun i ↦ e.symm_apply_apply (a i)
    have hle := TauCeti.orbitRank_le (e.symm ∘ (e ∘ a))
      (mem_orbitStable_comp_equiv e.symm (e ∘ a) (TauCeti.orbitRank_mem_orbitStable (e ∘ a)))
    rwa [ha] at hle

/-- The **coded tuple orbit rank** of a finite tuple `a : Fin n → V` in `c`: the least ordinal `α`
in the universe of `V` at which internal depth-`α` back-and-forth equivalence with `a` implies
equivalence at every ordinal depth. -/
noncomputable def orbitRank (c : RelationalConfiguration L V) {n : ℕ} (a : Fin n → V) :
    Ordinal.{w} :=
  @TauCeti.orbitRank L _ V c.toStructure n a

/-- Unfolding identity for `orbitRank` in terms of `c.toStructure`. -/
theorem orbitRank_def (c : RelationalConfiguration L V) {n : ℕ} (a : Fin n → V) :
    orbitRank c a = @TauCeti.orbitRank L _ V c.toStructure n a := (rfl)

/-- The coded tuple orbit rank of `ofStructure L V` agrees with `TauCeti.orbitRank`. -/
@[simp, grind =]
theorem orbitRank_ofStructure [S : L.Structure V] {n : ℕ} (a : Fin n → V) :
    orbitRank (ofStructure L V) a = TauCeti.orbitRank (L := L) a :=
  (orbitRank_def _ a).trans
    (congrArg (fun T ↦ @TauCeti.orbitRank L _ V T n a) (toStructure_ofStructure S))

/-- The **internal stabilization ordinal** of a relational configuration `c`: the least ordinal in
the universe of `V` at which all finite tuples of `c.toStructure` stabilize simultaneously under
back-and-forth equivalence. -/
noncomputable def selfStabilizationOrdinal (c : RelationalConfiguration L V) : Ordinal.{w} :=
  @TauCeti.selfStabilizationOrdinal L _ V c.toStructure

/-- Unfolding identity for `selfStabilizationOrdinal` in terms of `c.toStructure`. -/
theorem selfStabilizationOrdinal_def (c : RelationalConfiguration L V) :
    selfStabilizationOrdinal c = @TauCeti.selfStabilizationOrdinal L _ V c.toStructure :=
  (rfl)

/-- The internal stabilization ordinal of `ofStructure L V` agrees with
`TauCeti.selfStabilizationOrdinal`. -/
@[simp, grind =]
theorem selfStabilizationOrdinal_ofStructure [S : L.Structure V] :
    selfStabilizationOrdinal (ofStructure L V) = TauCeti.selfStabilizationOrdinal (L := L) V :=
  (selfStabilizationOrdinal_def _).trans
    (congrArg (fun T ↦ @TauCeti.selfStabilizationOrdinal L _ V T) (toStructure_ofStructure S))

/-- The **internal Scott rank** of a relational configuration `c`: the supremum, over all finite
tuples of `c.toStructure`, of the successor of the tuple's orbit rank. -/
noncomputable def internalScottRank (c : RelationalConfiguration L V) : Ordinal.{w} :=
  @TauCeti.internalScottRank L _ V c.toStructure

/-- Unfolding identity for `internalScottRank` in terms of `c.toStructure`. -/
theorem internalScottRank_def (c : RelationalConfiguration L V) :
    internalScottRank c = @TauCeti.internalScottRank L _ V c.toStructure :=
  (rfl)

/-- The internal Scott rank of `ofStructure L V` agrees with `TauCeti.internalScottRank`. -/
@[simp, grind =]
theorem internalScottRank_ofStructure [S : L.Structure V] :
    internalScottRank (ofStructure L V) = TauCeti.internalScottRank (L := L) V :=
  (internalScottRank_def _).trans
    (congrArg (fun T ↦ @TauCeti.internalScottRank L _ V T) (toStructure_ofStructure S))

/-- `selfStabilizationOrdinal c` equals the supremum of `orbitRank c` over all finite tuples. -/
theorem selfStabilizationOrdinal_eq_iSup_orbitRank (c : RelationalConfiguration L V) :
    selfStabilizationOrdinal c = ⨆ p : Σ n, Fin n → V, orbitRank c p.2 :=
  @TauCeti.selfStabilizationOrdinal_eq_iSup_orbitRank L _ V c.toStructure

/-- `internalScottRank c` equals the supremum of `orbitRank c + 1` over all finite tuples. -/
theorem internalScottRank_eq_iSup_orbitRank_add_one (c : RelationalConfiguration L V) :
    internalScottRank c = ⨆ p : Σ n, Fin n → V, (orbitRank c p.2 + 1) :=
  @TauCeti.internalScottRank_def L _ V c.toStructure

/-- Isomorphic relational configurations have the same internal stabilization ordinal. -/
theorem selfStabilizationOrdinal_eq_of_isoSetoid {c d : RelationalConfiguration L V}
    (h : isoSetoid L V c d) :
    selfStabilizationOrdinal c = selfStabilizationOrdinal d := by
  obtain ⟨e⟩ := isoSetoid_apply.mp h
  let esym := @Language.Equiv.symm L V V c.toStructure d.toStructure e
  rw [selfStabilizationOrdinal_def, selfStabilizationOrdinal_def]
  exact le_antisymm
    (@TauCeti.selfStabilizationOrdinal_le L _ V c.toStructure _
      (@selfStabilizesCompletely_of_equiv L _ V V d.toStructure c.toStructure esym _
        (@TauCeti.selfStabilizesCompletely_selfStabilizationOrdinal L _ V d.toStructure)))
    (@TauCeti.selfStabilizationOrdinal_le L _ V d.toStructure _
      (@selfStabilizesCompletely_of_equiv L _ V V c.toStructure d.toStructure e _
        (@TauCeti.selfStabilizesCompletely_selfStabilizationOrdinal L _ V c.toStructure)))

/-- Isomorphic relational configurations have the same internal Scott rank. -/
theorem internalScottRank_eq_of_isoSetoid {c d : RelationalConfiguration L V}
    (h : isoSetoid L V c d) :
    internalScottRank c = internalScottRank d := by
  obtain ⟨e⟩ := isoSetoid_apply.mp h
  rw [internalScottRank_def, internalScottRank_def]
  apply le_antisymm
  · rw [@TauCeti.internalScottRank_le_iff L _ V c.toStructure]
    intro n a
    rw [← @orbitRank_comp_equiv L _ V V c.toStructure d.toStructure e n a]
    exact @TauCeti.orbitRank_lt_internalScottRank L _ V d.toStructure n (e ∘ a)
  · rw [@TauCeti.internalScottRank_le_iff L _ V d.toStructure]
    intro n b
    let esym := @Language.Equiv.symm L V V c.toStructure d.toStructure e
    rw [← @orbitRank_comp_equiv L _ V V d.toStructure c.toStructure esym n b]
    exact @TauCeti.orbitRank_lt_internalScottRank L _ V c.toStructure n (esym ∘ b)

/-- The sublevel set `{c | internalScottRank c ≤ α}` is isomorphism-invariant. -/
theorem isomorphismInvariant_setOf_internalScottRank_le (α : Ordinal.{w}) :
    IsomorphismInvariant {c : RelationalConfiguration L V | internalScottRank c ≤ α} :=
  isomorphismInvariant_iff.mpr fun _ _ hcd hc ↦
    (internalScottRank_eq_of_isoSetoid hcd).symm.trans_le hc

/-- The sublevel set `{c | selfStabilizationOrdinal c ≤ α}` is isomorphism-invariant. -/
theorem isomorphismInvariant_setOf_selfStabilizationOrdinal_le (α : Ordinal.{w}) :
    IsomorphismInvariant {c : RelationalConfiguration L V | selfStabilizationOrdinal c ≤ α} :=
  isomorphismInvariant_iff.mpr fun _ _ hcd hc ↦
    (selfStabilizationOrdinal_eq_of_isoSetoid hcd).symm.trans_le hc

/-- Every relational configuration has internal Scott rank at least `1`. -/
theorem one_le_internalScottRank (c : RelationalConfiguration L V) :
    1 ≤ internalScottRank c :=
  @TauCeti.one_le_internalScottRank L _ V c.toStructure

/-- The internal stabilization ordinal of a configuration is at most its internal Scott rank. -/
theorem selfStabilizationOrdinal_le_internalScottRank (c : RelationalConfiguration L V) :
    selfStabilizationOrdinal c ≤ internalScottRank c :=
  @TauCeti.selfStabilizationOrdinal_le_internalScottRank L _ V c.toStructure

/-- The internal Scott rank of a configuration is at most the successor of its internal
stabilization ordinal. -/
theorem internalScottRank_le_selfStabilizationOrdinal_add_one (c : RelationalConfiguration L V) :
    internalScottRank c ≤ selfStabilizationOrdinal c + 1 :=
  @TauCeti.internalScottRank_le_succ_selfStabilizationOrdinal L _ V c.toStructure

/-- For any relational configuration, `internalScottRank c` equals either
`selfStabilizationOrdinal c` or `selfStabilizationOrdinal c + 1`. -/
theorem internalScottRank_eq_selfStabilizationOrdinal_or_add_one
    (c : RelationalConfiguration L V) :
    internalScottRank c = selfStabilizationOrdinal c ∨
      internalScottRank c = selfStabilizationOrdinal c + 1 := by
  rcases eq_or_lt_of_le (selfStabilizationOrdinal_le_internalScottRank c) with heq | hlt
  · exact .inl heq.symm
  · exact .inr (le_antisymm (internalScottRank_le_selfStabilizationOrdinal_add_one c)
      (Order.add_one_le_iff.mpr hlt))

end InternalRanks

section FiniteCarrierRanks

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w} [Finite V]

/-- On a finite carrier, `selfStabilizationOrdinal c` is bounded by `Nat.card V`. -/
theorem selfStabilizationOrdinal_le_natCard (c : RelationalConfiguration L V) :
    selfStabilizationOrdinal c ≤ Nat.card V :=
  @TauCeti.selfStabilizationOrdinal_le_natCard L _ V c.toStructure _

/-- On a finite carrier, every configuration has finite internal Scott rank (`< ω`). -/
theorem internalScottRank_lt_omega0 (c : RelationalConfiguration L V) :
    internalScottRank c < ω :=
  @TauCeti.internalScottRank_lt_omega0 L _ V c.toStructure _

/-- On a finite carrier, the internal Scott rank is the exact successor of the internal
stabilization ordinal. -/
theorem internalScottRank_eq_selfStabilizationOrdinal_add_one (c : RelationalConfiguration L V) :
    internalScottRank c = selfStabilizationOrdinal c + 1 := by
  let _ : L.Structure V := c.toStructure
  apply le_antisymm (internalScottRank_le_selfStabilizationOrdinal_add_one c)
  have hlt : selfStabilizationOrdinal c < ω :=
    (selfStabilizationOrdinal_le_natCard c).trans_lt
      (by exact_mod_cast Ordinal.natCast_lt_omega0 (Nat.card V))
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt
  rcases k with _ | k
  · rw [hk, Nat.cast_zero, zero_add]
    exact one_le_internalScottRank c
  · rw [hk, Nat.cast_succ, Order.add_one_le_iff]
    refine lt_of_not_ge fun hle ↦ ?_
    rw [internalScottRank_def, TauCeti.internalScottRank_le_iff] at hle
    have hsup : selfStabilizationOrdinal c ≤ (k : Ordinal.{w}) := by
      rw [selfStabilizationOrdinal_def, TauCeti.selfStabilizationOrdinal_eq_iSup_orbitRank]
      exact Ordinal.iSup_le fun p ↦ Order.le_of_lt_succ (hle p.1 p.2)
    rw [hk, Nat.cast_succ] at hsup
    exact (lt_add_one (k : Ordinal.{w})).not_ge hsup

/-- On a finite carrier, `selfStabilizationOrdinal c < internalScottRank c`. -/
theorem selfStabilizationOrdinal_lt_internalScottRank_of_finite
    (c : RelationalConfiguration L V) :
    selfStabilizationOrdinal c < internalScottRank c := by
  rw [internalScottRank_eq_selfStabilizationOrdinal_add_one c]
  exact lt_add_one (selfStabilizationOrdinal c)

end FiniteCarrierRanks

section CountableCarrierRanks

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w} [Countable V]

/-- On a countable carrier, `selfStabilizationOrdinal c < ω₁`, unconditionally on `L`. -/
theorem selfStabilizationOrdinal_lt_omega_one (c : RelationalConfiguration L V) :
    selfStabilizationOrdinal c < ω₁ :=
  @TauCeti.selfStabilizationOrdinal_lt_omega_one L _ V c.toStructure _

/-- On a countable carrier, `internalScottRank c < ω₁`, unconditionally on `L`. -/
theorem internalScottRank_lt_omega_one (c : RelationalConfiguration L V) :
    internalScottRank c < ω₁ :=
  @TauCeti.internalScottRank_lt_omega_one L _ V c.toStructure _

/-- **Isolation at `selfStabilizationOrdinal + ω`.** On a countable carrier `V`, back-and-forth
equivalence at depth `selfStabilizationOrdinal c + ω` characterizes isomorphism with `c`. -/
theorem bfEquivSetoid_selfStabilizationOrdinal_add_omega0_iff_isoSetoid
    {c d : RelationalConfiguration L V} :
    bfEquivSetoid L V (selfStabilizationOrdinal c + ω) c d ↔ isoSetoid L V c d :=
  ⟨fun h ↦ isoSetoid_apply.mpr
    (@TauCeti.nonempty_equiv_of_bfEquiv_of_scottHeight_le L _ V c.toStructure _ V
      d.toStructure _ (selfStabilizationOrdinal c + ω)
      (@TauCeti.scottHeight_le_selfStabilizationOrdinal_add_omega0 L _ V c.toStructure)
      (bfEquivSetoid_apply.mp h)),
    fun h ↦ isoSetoid_le_bfEquivSetoid _ h⟩

/-- **Isolation at `internalScottRank + ω`.** On a countable carrier `V`, back-and-forth
equivalence at depth `internalScottRank c + ω` characterizes isomorphism with `c`. -/
theorem bfEquivSetoid_internalScottRank_add_omega0_iff_isoSetoid
    {c d : RelationalConfiguration L V} :
    bfEquivSetoid L V (internalScottRank c + ω) c d ↔ isoSetoid L V c d :=
  ⟨fun h ↦ isoSetoid_apply.mpr
    (@TauCeti.nonempty_equiv_of_bfEquiv_of_scottHeight_le L _ V c.toStructure _ V
      d.toStructure _ (internalScottRank c + ω)
      (@TauCeti.scottHeight_le_internalScottRank_add_omega0 L _ V c.toStructure)
      (bfEquivSetoid_apply.mp h)),
    fun h ↦ isoSetoid_le_bfEquivSetoid _ h⟩

end CountableCarrierRanks

section CodedScottSentences

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
variable {V : Type w} [Countable V]

/-- The **coded Scott sentence at level `α`** of `c` on a countable carrier: the empty-tuple Scott
approximation of `c.toStructure` at level `α` conjoined with universal tuple-upgrade clauses. -/
noncomputable def scottSentenceAt (c : RelationalConfiguration L V) (α : Ordinal.{o}) :
    L.Sentenceω :=
  @TauCeti.scottSentenceAt L _ V c.toStructure _ α

/-- Unfolding identity for `scottSentenceAt` in terms of `c.toStructure`. -/
theorem scottSentenceAt_def (c : RelationalConfiguration L V) (α : Ordinal.{o}) :
    scottSentenceAt c α = @TauCeti.scottSentenceAt L _ V c.toStructure _ α :=
  (rfl)

/-- Below `ω₁`, a structure `N` of any cardinality realizes `scottSentenceAt c α` iff empty tuples
agree at depth `α` and every matching finite tuple upgrades from `α` to `α + 1`. -/
@[grind =]
theorem realize_scottSentenceAt (c : RelationalConfiguration L V) {α : Ordinal.{o}} (hα : α < ω₁)
    (N : Type w') [L.Structure N] :
    SentenceInf.Realize (scottSentenceAt c α) N ↔
      @BFEquiv L _ V N c.toStructure _ α 0 Fin.elim0 Fin.elim0 ∧
        ∀ (n : ℕ) (a : Fin n → V) (b : Fin n → N),
          @BFEquiv L _ V N c.toStructure _ α n a b →
            @BFEquiv L _ V N c.toStructure _ (α + 1) n a b := by
  rw [scottSentenceAt_def]
  exact @TauCeti.realize_scottSentenceAt L _ V c.toStructure _ _ N _ α hα

/-- The **canonical coded Scott sentence** of `c` on a countable carrier, taken at
`selfStabilizationOrdinal c`. -/
noncomputable def scottSentence (c : RelationalConfiguration L V) : L.Sentenceω :=
  @TauCeti.scottSentence L _ V c.toStructure _ _

/-- Unfolding identity for `scottSentence` in terms of `c.toStructure`. -/
theorem scottSentence_def (c : RelationalConfiguration L V) :
    scottSentence c = @TauCeti.scottSentence L _ V c.toStructure _ _ :=
  (rfl)

/-- `scottSentence c` equals `scottSentenceAt c (selfStabilizationOrdinal c)`. -/
theorem scottSentence_eq_scottSentenceAt (c : RelationalConfiguration L V) :
    scottSentence c = scottSentenceAt c (selfStabilizationOrdinal c) := by
  rw [scottSentence_def, scottSentenceAt_def, selfStabilizationOrdinal_def]
  exact @TauCeti.scottSentence_def L _ V c.toStructure _ _

/-- **Scott's isomorphism theorem for coded configurations.** A countable `L`-structure `N`, in any
universe, satisfies `scottSentence c` if and only if `N` is isomorphic to `c.toStructure`. -/
@[simp, grind =]
theorem realize_scottSentence (c : RelationalConfiguration L V) (N : Type w') [L.Structure N]
    [Countable N] :
    SentenceInf.Realize (scottSentence c) N ↔
      Nonempty (@Language.Equiv L V N c.toStructure _) := by
  rw [scottSentence_def]
  exact @TauCeti.realize_scottSentence_iff L _ _ V c.toStructure _ N _ _

/-- A configuration `d` on a countable carrier `W` lies in `modelsOf (scottSentence c)` if and only
if `c.toStructure` and `d.toStructure` are isomorphic. -/
theorem mem_modelsOf_scottSentence_iff {c : RelationalConfiguration L V} {W : Type w'}
    [Countable W] {d : RelationalConfiguration L W} :
    d ∈ modelsOf (scottSentence c) ↔
      Nonempty (@Language.Equiv L V W c.toStructure d.toStructure) :=
  mem_modelsOf.trans (@realize_scottSentence L _ _ V _ c W d.toStructure _)

/-- On any countable carrier `W`, `modelsOf (V := W) (scottSentence c)` is the set of
configurations whose decoded `L`-structure is isomorphic to `c.toStructure`. -/
theorem modelsOf_scottSentence_carrier (c : RelationalConfiguration L V) (W : Type w')
    [Countable W] :
    modelsOf (V := W) (scottSentence c) =
      {d : RelationalConfiguration L W |
        Nonempty (@Language.Equiv L V W c.toStructure d.toStructure)} :=
  Set.ext fun _ ↦ mem_modelsOf_scottSentence_iff

/-- **Individual isomorphism classes are model classes.** On `V`, `modelsOf (scottSentence c)` is
the `isoSetoid L V`-class of `c`. -/
theorem modelsOf_scottSentence (c : RelationalConfiguration L V) :
    modelsOf (scottSentence c) = {d | isoSetoid L V c d} := by
  ext d
  exact mem_modelsOf_scottSentence_iff.trans isoSetoid_apply.symm

/-- **Individual logic-action orbits are model classes.** On `V`, `modelsOf (scottSentence c)` is
the `Equiv.Perm V`-orbit of `c`. -/
theorem modelsOf_scottSentence_eq_orbit (c : RelationalConfiguration L V) :
    modelsOf (scottSentence c) = MulAction.orbit (Equiv.Perm V) c := by
  ext d
  rw [modelsOf_scottSentence, mem_ofPred_eq, isoSetoid_iff_exists_perm_smul_eq,
    MulAction.mem_orbit_iff]

/-- Every configuration `c` belongs to the model class of its own coded Scott sentence. -/
theorem self_mem_modelsOf_scottSentence (c : RelationalConfiguration L V) :
    c ∈ modelsOf (scottSentence c) := by
  rw [modelsOf_scottSentence]
  exact (isoSetoid L V).refl c

/-- Two configurations on `V` have the same `scottSentence` model class on `V` iff isomorphic. -/
theorem modelsOf_scottSentence_eq_iff {c d : RelationalConfiguration L V} :
    modelsOf (V := V) (scottSentence c) = modelsOf (scottSentence d) ↔ isoSetoid L V c d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd : d ∈ modelsOf (scottSentence d) := self_mem_modelsOf_scottSentence d
    rw [← h, modelsOf_scottSentence] at hd
    exact hd
  · ext e
    rw [modelsOf_scottSentence, modelsOf_scottSentence, mem_ofPred_eq, mem_ofPred_eq]
    exact ⟨(isoSetoid L V).trans ((isoSetoid L V).symm h), (isoSetoid L V).trans h⟩

/-- **Individual isomorphism classes are Borel.** -/
theorem measurableSet_setOf_isoSetoid_left (c : RelationalConfiguration L V) :
    MeasurableSet {d | isoSetoid L V c d} := by
  rw [← modelsOf_scottSentence]
  exact measurableSet_modelsOf (scottSentence c)

/-- The right-side isomorphism class `{d | isoSetoid L V d c}` is Borel. -/
theorem measurableSet_setOf_isoSetoid_right (c : RelationalConfiguration L V) :
    MeasurableSet {d | isoSetoid L V d c} := by
  have hsymm : {d | isoSetoid L V d c} = {d | isoSetoid L V c d} :=
    Set.ext fun _ ↦ Setoid.comm' _
  rw [hsymm]
  exact measurableSet_setOf_isoSetoid_left c

/-- **Individual orbits of the logic action are Borel.** -/
theorem measurableSet_orbit_perm (c : RelationalConfiguration L V) :
    MeasurableSet (MulAction.orbit (Equiv.Perm V) c) := by
  rw [← modelsOf_scottSentence_eq_orbit]
  exact measurableSet_modelsOf (scottSentence c)

/-- **Every individual isomorphism class is a standard Borel space.** -/
scoped instance standardBorelSpace_isoClass (c : RelationalConfiguration L V) :
    StandardBorelSpace {d // isoSetoid L V c d} :=
  (measurableSet_setOf_isoSetoid_left c).standardBorel

end CodedScottSentences

section FiniteScottSpecialization

variable {L : Language.{u, v}} [L.IsRelational]

/-- On a finite carrier `V` in a countable relational vocabulary, `scottSentence c` holds in an
`L`-structure `N` of **arbitrary** cardinality iff `N` is isomorphic to `c.toStructure`. -/
theorem realize_scottSentence_of_finite [∀ n, Countable (L.Relations n)] {V : Type w} [Finite V]
    (c : RelationalConfiguration L V) (N : Type w') [L.Structure N] :
    SentenceInf.Realize (scottSentence c) N ↔
      Nonempty (@Language.Equiv L V N c.toStructure _) := by
  rw [scottSentence_def]
  exact @TauCeti.realize_scottSentence_iff_of_finite L _ _ V c.toStructure _ N _

/-- On a finite carrier `V` in a countable relational vocabulary, `modelsOf (V := W)
(scottSentence c)` on **every** carrier `W` (without countability assumptions on `W`) is the set
of configurations whose decoded `L`-structure is isomorphic to `c.toStructure`. -/
theorem modelsOf_scottSentence_of_finite [∀ n, Countable (L.Relations n)] {V : Type w} [Finite V]
    (c : RelationalConfiguration L V) (W : Type w') :
    modelsOf (V := W) (scottSentence c) =
      {d : RelationalConfiguration L W |
        Nonempty (@Language.Equiv L V W c.toStructure d.toStructure)} :=
  Set.ext fun d ↦ mem_modelsOf.trans (@realize_scottSentence_of_finite L _ _ V _ c W d.toStructure)

/-- The coded Scott sentence of a configuration on a finite carrier `V` has empty model class on
every infinite carrier `W`. -/
theorem modelsOf_scottSentence_eq_empty_of_finite_of_infinite [∀ n, Countable (L.Relations n)]
    {V : Type w} [Finite V] (W : Type w') [Infinite W] (c : RelationalConfiguration L V) :
    modelsOf (V := W) (scottSentence c) = ∅ := by
  ext d
  simp only [mem_modelsOf, mem_empty_iff_false, iff_false]
  rw [@realize_scottSentence_of_finite L _ _ V _ c W d.toStructure]
  rintro ⟨e⟩
  have : Finite W := Finite.of_equiv V
    (@Language.Equiv.toEquiv L V W c.toStructure d.toStructure e)
  exact not_finite W

section CharacteristicSentence

variable [Finite (Σ k, L.Relations k)] {V : Type w} [Finite V]

/-- The **first-order characteristic sentence** of a relational configuration `c` on a finite
carrier `V` in a finite relational vocabulary. -/
noncomputable def characteristicSentence (c : RelationalConfiguration L V) : L.Sentence :=
  @TauCeti.characteristicSentence L _ V c.toStructure _

/-- Unfolding identity for `characteristicSentence` in terms of `c.toStructure`. -/
theorem characteristicSentence_def (c : RelationalConfiguration L V) :
    characteristicSentence c = @TauCeti.characteristicSentence L _ V c.toStructure _ :=
  (rfl)

/-- `characteristicSentence c` holds in `N` of any cardinality iff `N` is isomorphic to
`c.toStructure`. -/
@[simp, grind =]
theorem realize_characteristicSentence (c : RelationalConfiguration L V) (N : Type w')
    [L.Structure N] :
    N ⊨ characteristicSentence c ↔ Nonempty (@Language.Equiv L V N c.toStructure _) := by
  rw [characteristicSentence_def]
  exact @TauCeti.realize_characteristicSentence_iff L _ V c.toStructure _ N _ _

/-- In a finite relational vocabulary and on a finite carrier `V`, the model class of
`(characteristicSentence c).toInf` on `V` is `{d | isoSetoid L V c d}`. -/
theorem modelsOf_characteristicSentence {ι : Type uι} (c : RelationalConfiguration L V) :
    modelsOf (V := V) ((characteristicSentence c).toInf (ι := ι)) =
      {d | isoSetoid L V c d} := by
  ext d
  rw [mem_modelsOf, @Sentence.realize_toInf L ι (characteristicSentence c) V d.toStructure,
    @realize_characteristicSentence L _ _ V _ c V d.toStructure, mem_ofPred_eq, isoSetoid_apply]

/-- Every finite configuration `c` belongs to the model class of
`(characteristicSentence c).toInf`. -/
theorem self_mem_modelsOf_characteristicSentence {ι : Type uι} (c : RelationalConfiguration L V) :
    c ∈ modelsOf (V := V) ((characteristicSentence c).toInf (ι := ι)) := by
  rw [modelsOf_characteristicSentence]
  exact (isoSetoid L V).refl c

end CharacteristicSentence

end FiniteScottSpecialization

/-! ### Section 2: Generic ergodicity and comeagre-orbit dichotomy on invariant subspaces -/

section GenericErgodicity

private theorem isTopologicallyTransitive_of_dense_orbit {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] {x₀ : X} (hdense : Dense (MulAction.orbit G x₀)) :
    MulAction.IsTopologicallyTransitive G X where
  exists_smul_inter {U V} hUo hUne hVo hVne := by
    obtain ⟨_, hU, g₁, rfl⟩ := hdense.inter_open_nonempty U hUo hUne
    obtain ⟨_, hV, g₂, rfl⟩ := hdense.inter_open_nonempty V hVo hVne
    exact ⟨g₂ * g₁⁻¹, g₂ • x₀, ⟨g₁ • x₀, hU, by simp [mul_smul]⟩, hV⟩

@[instance_reducible]
private def finitarySubMulAction {L : Language.{u, v}} [L.IsRelational] {V : Type w}
    {K : Set (RelationalConfiguration L V)} (hKinv : IsomorphismInvariant K) :
    MulAction (Equiv.Perm.finitary V) K where
  smul g x :=
    ⟨(g : Equiv.Perm V) • x.val,
      isomorphismInvariant_iff.mp hKinv (isoSetoid_perm_smul (g : Equiv.Perm V) x.val) x.property⟩
  one_smul x := Subtype.ext (one_smul (Equiv.Perm V) x.val)
  mul_smul g h x := Subtype.ext (mul_smul (g : Equiv.Perm V) (h : Equiv.Perm V) x.val)

/-- **Generic ergodicity from a dense finitary orbit.** Let `K` be an isomorphism-invariant set of
configurations on a countable carrier `V` containing a configuration whose
`Equiv.Perm.finitary V`-orbit is dense in `K`. Then every Baire-measurable subset `B : Set K`
invariant under restricted isomorphism is either meagre or comeagre in `K`. -/
theorem isMeagre_or_mem_residual_of_finitary_dense {L : Language.{u, v}} [L.IsRelational]
    {V : Type w} [Countable V] {K : Set (RelationalConfiguration L V)}
    (hKinv : IsomorphismInvariant K)
    (hdense : ∃ c ∈ K, K ⊆ closure (MulAction.orbit (Equiv.Perm.finitary V) c))
    {B : Set K} (hB : BaireMeasurableSet B)
    (hBinv : ∀ ⦃x y : K⦄, isoSetoid L V x.val y.val → x ∈ B → y ∈ B) :
    IsMeagre B ∨ B ∈ residual K := by
  let _ : MulAction (Equiv.Perm.finitary V) K := finitarySubMulAction hKinv
  have : ContinuousConstSMul (Equiv.Perm.finitary V) K :=
    ⟨fun g ↦ Continuous.subtype_mk
      ((continuous_const_smul (g : Equiv.Perm V)).comp continuous_subtypeVal) _⟩
  obtain ⟨c, hc, hc_dense⟩ := hdense
  let x₀ : K := ⟨c, hc⟩
  have hcoe (g : Equiv.Perm.finitary V) (x : K) :
      ((g • x : K) : RelationalConfiguration L V) = g • x.val :=
    (Submonoid.smul_def g x.val).symm
  have himg : Subtype.val '' MulAction.orbit (Equiv.Perm.finitary V) x₀ =
      MulAction.orbit (Equiv.Perm.finitary V) c := by
    ext z
    simp only [mem_image, MulAction.mem_orbit_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hcoe g x₀).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • x₀, ⟨g, rfl⟩, hcoe g x₀⟩
  have horb_dense : Dense (MulAction.orbit (Equiv.Perm.finitary V) x₀) := fun y ↦ by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
    exact hc_dense y.property
  have : MulAction.IsTopologicallyTransitive (Equiv.Perm.finitary V) K :=
    isTopologicallyTransitive_of_dense_orbit horb_dense
  apply MulAction.isMeagre_or_mem_residual_of_orbitRel_invariant (G := Equiv.Perm.finitary V) hB
  refine (subset_preimage_image _ _).antisymm' ?_
  rintro y ⟨x, hxB, hxy⟩
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hxy)
  have hval : (g : Equiv.Perm V) • y.val = x.val := congrArg Subtype.val hg
  have hiso : isoSetoid L V x.val y.val :=
    (isoSetoid L V).symm (isoSetoid_iff_exists_perm_smul_eq.mpr ⟨(g : Equiv.Perm V), hval⟩)
  exact hBinv hiso hxB

/-- **Comeagre-orbit dichotomy on invariant subspaces.** In a countable relational vocabulary on a
countable carrier `V`, if an isomorphism-invariant subspace `K` contains a dense
`Equiv.Perm.finitary V`-orbit, then for every `d`, the isomorphism trace
`{x : K | isoSetoid L V d x.1}` is Borel in `K` and hence either meagre or comeagre in `K`. -/
theorem isMeagre_or_mem_residual_isoClass_on {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    {K : Set (RelationalConfiguration L V)} (hKinv : IsomorphismInvariant K)
    (hdense : ∃ c ∈ K, K ⊆ closure (MulAction.orbit (Equiv.Perm.finitary V) c))
    (d : RelationalConfiguration L V) :
    IsMeagre {x : K | isoSetoid L V d x.val} ∨ {x : K | isoSetoid L V d x.val} ∈ residual K := by
  have hmeas : MeasurableSet {x : K | isoSetoid L V d x.val} :=
    (measurableSet_setOf_isoSetoid_left d).preimage measurable_subtypeVal
  exact isMeagre_or_mem_residual_of_finitary_dense hKinv hdense hmeas.baireMeasurableSet
    fun _ _ hxy hdx ↦ (isoSetoid L V).trans hdx hxy

/-- **Uniqueness of a comeagre orbit.** On a nonempty closed subset `K` of configurations (for any
relational language `L` and carrier `V`), at most one isomorphism class has comeagre trace in
`K`. -/
theorem isoSetoid_of_mem_residual_on {L : Language.{u, v}} [L.IsRelational] {V : Type w}
    {K : Set (RelationalConfiguration L V)} (hK : IsClosed K) (hne : K.Nonempty)
    {d₁ d₂ : RelationalConfiguration L V}
    (h₁ : {x : K | isoSetoid L V d₁ x.val} ∈ residual K)
    (h₂ : {x : K | isoSetoid L V d₂ x.val} ∈ residual K) :
    isoSetoid L V d₁ d₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : Nonempty K := hne.to_subtype
  obtain ⟨x, hx₁, hx₂⟩ := (dense_of_mem_residual (inter_mem h₁ h₂)).nonempty
  exact (isoSetoid L V).trans hx₁ ((isoSetoid L V).symm hx₂)

/-- **Non-countable separation of the quotient from meagre traces.** If `K` is a nonempty closed
isomorphism-invariant set of configurations on a countable carrier `V` in a countable relational
vocabulary, `K` has a dense `Equiv.Perm.finitary V`-orbit, and every isomorphism trace in `K` is
meagre, then `Quotient ((isoSetoid L V).comap Subtype.val)` is not countably separated. -/
theorem not_countablySeparated_quotient_comap_isoSetoid_of_forall_isMeagre_on
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    {V : Type w} [Countable V] {K : Set (RelationalConfiguration L V)}
    (hK : IsClosed K) (hKinv : IsomorphismInvariant K) (hne : K.Nonempty)
    (hdense : ∃ c ∈ K, K ⊆ closure (MulAction.orbit (Equiv.Perm.finitary V) c))
    (hmeagre : ∀ d ∈ K, IsMeagre {x : K | isoSetoid L V d x.val}) :
    ¬ MeasurableSpace.CountablySeparated
      (Quotient ((isoSetoid L V).comap (Subtype.val : K → _))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : Nonempty K := hne.to_subtype
  let E : Setoid K := (isoSetoid L V).comap Subtype.val
  refine E.not_countablySeparated_quotient_of_isMeagre_or_mem_residual
    (fun x ↦ hmeagre x.val x.property) fun s hs ↦ ?_
  exact isMeagre_or_mem_residual_of_finitary_dense hKinv hdense
    (measurableSet_quotient.mp hs).baireMeasurableSet
    fun x y hxy hx ↦ by
      change Quotient.mk E y ∈ s
      rwa [← Quotient.sound (s := E) hxy]

/-- Under the hypotheses of
`not_countablySeparated_quotient_comap_isoSetoid_of_forall_isMeagre_on`, restricted isomorphism
`(isoSetoid L V).comap Subtype.val` on `K` is not smooth. -/
theorem not_isSmooth_comap_isoSetoid_of_forall_isMeagre_on
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    {V : Type w} [Countable V] {K : Set (RelationalConfiguration L V)}
    (hK : IsClosed K) (hKinv : IsomorphismInvariant K) (hne : K.Nonempty)
    (hdense : ∃ c ∈ K, K ⊆ closure (MulAction.orbit (Equiv.Perm.finitary V) c))
    (hmeagre : ∀ d ∈ K, IsMeagre {x : K | isoSetoid L V d x.val}) :
    ¬ ((isoSetoid L V).comap (Subtype.val : K → _)).IsSmooth :=
  Setoid.isSmooth_iff_countablySeparated.not.mpr
    (not_countablySeparated_quotient_comap_isoSetoid_of_forall_isMeagre_on
      hK hKinv hne hdense hmeagre)

/-- **Non-smoothness of global isomorphism from a closed generically ergodic meagre-trace
subspace.** If a nonempty closed isomorphism-invariant subset `K` has a dense
`Equiv.Perm.finitary V`-orbit and every isomorphism class trace in `K` is meagre, then
`isoSetoid L V` is not smooth. -/
theorem not_isSmooth_isoSetoid_of_forall_isMeagre_on
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    {V : Type w} [Countable V] {K : Set (RelationalConfiguration L V)}
    (hK : IsClosed K) (hKinv : IsomorphismInvariant K) (hne : K.Nonempty)
    (hdense : ∃ c ∈ K, K ⊆ closure (MulAction.orbit (Equiv.Perm.finitary V) c))
    (hmeagre : ∀ d ∈ K, IsMeagre {x : K | isoSetoid L V d x.val}) :
    ¬ (isoSetoid L V).IsSmooth :=
  fun hsmooth ↦
    not_isSmooth_comap_isoSetoid_of_forall_isMeagre_on hK hKinv hne hdense hmeagre
      ((Setoid.borelReducible_comap measurable_subtypeVal (isoSetoid L V)).isSmooth hsmooth)

end GenericErgodicity

/-! ### Section 3: Smoothness vs. non-smoothness dichotomy via `E₀` -/

section SmoothnessCriteria

/-- On a finite carrier in a countable relational vocabulary, `Quotient (isoSetoid L V)` is
countably separated. -/
theorem countablySeparated_quotient_isoSetoid_of_finite {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} [Finite V] :
    MeasurableSpace.CountablySeparated (Quotient (isoSetoid L V)) :=
  (isoSetoid L V).countablySeparated_quotient_of_isClosed isClosed_setOf_isoSetoid

/-- **Smoothness on finite carriers.** On a finite carrier `V` in a countable relational
vocabulary, `isoSetoid L V` is smooth. -/
theorem isSmooth_isoSetoid_of_finite {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} [Finite V] :
    (isoSetoid L V).IsSmooth :=
  (isoSetoid L V).isSmooth_of_isClosed isClosed_setOf_isoSetoid

/-- **Smoothness on subsets with countably many isomorphism classes.** On a countable carrier `V`
in a countable relational vocabulary, for any subset `K` meeting only countably many isomorphism
classes, restricted isomorphism on `K` is smooth. -/
theorem isSmooth_comap_isoSetoid_of_countable_quotient {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    {K : Set (RelationalConfiguration L V)}
    [Countable (Quotient ((isoSetoid L V).comap (Subtype.val : K → _)))] :
    ((isoSetoid L V).comap (Subtype.val : K → _)).IsSmooth :=
  Setoid.isSmooth_of_countable_quotient fun x ↦
    (measurableSet_setOf_isoSetoid_left x.val).preimage measurable_subtypeVal

/-- Under the hypotheses of `isSmooth_comap_isoSetoid_of_countable_quotient`, the restricted
quotient `Quotient ((isoSetoid L V).comap Subtype.val)` is countably separated. -/
theorem countablySeparated_quotient_comap_isoSetoid_of_countable_quotient
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    {V : Type w} [Countable V] {K : Set (RelationalConfiguration L V)}
    [Countable (Quotient ((isoSetoid L V).comap (Subtype.val : K → _)))] :
    MeasurableSpace.CountablySeparated
      (Quotient ((isoSetoid L V).comap (Subtype.val : K → _))) :=
  Setoid.isSmooth_iff_countablySeparated.mp isSmooth_comap_isoSetoid_of_countable_quotient

/-- **Smoothness from a countable global quotient.** On a countable carrier `V` in a countable
relational vocabulary, if `Quotient (isoSetoid L V)` is countable, then `isoSetoid L V` is
smooth. -/
theorem isSmooth_isoSetoid_of_countable_quotient {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    [Countable (Quotient (isoSetoid L V))] :
    (isoSetoid L V).IsSmooth :=
  (isoSetoid L V).isSmooth_of_countable_quotient measurableSet_setOf_isoSetoid_left

/-- Over the empty language `Language.empty`, configuration isomorphism on every carrier `V` has a
single equivalence class and is therefore smooth. -/
theorem isSmooth_isoSetoid_empty (V : Type w) : (isoSetoid Language.empty V).IsSmooth :=
  Setoid.isSmooth_iff.mpr ⟨fun _ _ ↦ false, measurable_const, fun c d ↦
    ⟨fun _ ↦ rfl, fun _ ↦ isoSetoid_apply.mpr
      ((@Language.empty.nonempty_equiv_iff V V c.toStructure d.toStructure).mpr rfl)⟩⟩

/-- Concrete smooth witness on the countably infinite `[Nontrivial]` carrier `ℕ`: isomorphism of
configurations in the empty language `Language.empty` on `ℕ` is smooth. -/
theorem isSmooth_isoSetoid_empty_nat : (isoSetoid Language.empty ℕ).IsSmooth :=
  isSmooth_isoSetoid_empty ℕ

/-- Concrete smooth witness in `Language.graph` on the `[Nontrivial]` carrier `Fin 2`. -/
theorem isSmooth_isoSetoid_graph_fin_two : (isoSetoid Language.graph (Fin 2)).IsSmooth :=
  isSmooth_isoSetoid_of_finite

end SmoothnessCriteria

section EZeroReduction

/-- Restriction along a bijection of carriers `e : V ≃ W` preserves and reflects isomorphism of
relational configurations. -/
theorem isoSetoid_restrict_equiv_iff {L : Language.{u, v}} [L.IsRelational]
    {V : Type w} {W : Type w'} (e : V ≃ W) {c d : RelationalConfiguration L W} :
    isoSetoid L V (c.restrict e) (d.restrict e) ↔ isoSetoid L W c d := by
  rw [isoSetoid_iff_exists_perm_smul_eq, isoSetoid_iff_exists_perm_smul_eq]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨e.permCongr σ, ?_⟩
    have hinv : (⇑e ∘ ⇑σ⁻¹) ∘ ⇑e.symm = ⇑(e.permCongr σ)⁻¹ := by
      funext w
      simp [Equiv.permCongr_def]
    calc
      (e.permCongr σ) • c = c.restrict ⇑(e.permCongr σ)⁻¹ := perm_smul_def _ _
      _ = ((c.restrict e).restrict ⇑σ⁻¹).restrict e.symm := by
        rw [← hinv, restrict_comp, restrict_comp]
      _ = (d.restrict e).restrict e.symm := by rw [← perm_smul_def, hσ]
      _ = d := by rw [← restrict_comp, e.self_comp_symm, RelationalConfiguration.restrict_id]
  · rintro ⟨τ, rfl⟩
    refine ⟨e.symm.permCongr τ, ?_⟩
    have hinv : ⇑τ⁻¹ ∘ ⇑e = ⇑e ∘ ⇑(e.symm.permCongr τ)⁻¹ := by
      funext v
      simp [Equiv.permCongr_def]
    calc
      (e.symm.permCongr τ) • (c.restrict e)
          = c.restrict (⇑e ∘ ⇑(e.symm.permCongr τ)⁻¹) := by rw [perm_smul_def, ← restrict_comp]
      _ = c.restrict (⇑τ⁻¹ ∘ ⇑e) := by rw [hinv]
      _ = (τ • c).restrict e := by rw [perm_smul_def, restrict_comp]

/-- **Looped-ray graph encoding of `E₀`.** On `Finset ℕ × ℕ`, `eZeroGraphCode x` consists of one
directed ray `(s, 0) → (s, 1) → (s, 2) → ⋯` for each `s : Finset ℕ`, with a loop at `(s, m)`
recording `if m ∈ s then !x m else x m`. -/
noncomputable def eZeroGraphCode (x : ℕ → Bool) :
    RelationalConfiguration Language.graph (Finset ℕ × ℕ) :=
  adjArrayEquiv.symm fun p ↦
    if p.1 = p.2 then
      if p.1.2 ∈ p.1.1 then !x p.1.2 else x p.1.2
    else
      decide (p.1.1 = p.2.1 ∧ p.2.2 = p.1.2 + 1)

/-- Unfolding identity for `eZeroGraphCode`. -/
theorem eZeroGraphCode_def (x : ℕ → Bool) :
    eZeroGraphCode x = adjArrayEquiv.symm fun p ↦
      if p.1 = p.2 then
        if p.1.2 ∈ p.1.1 then !x p.1.2 else x p.1.2
      else
        decide (p.1.1 = p.2.1 ∧ p.2.2 = p.1.2 + 1) :=
  (rfl)

/-- Evaluation of `eZeroGraphCode x` on an arbitrary adjacency atom `adjAtom u v`. -/
theorem eval_eZeroGraphCode_adjAtom (x : ℕ → Bool) (u v : Finset ℕ × ℕ) :
    (eZeroGraphCode x).eval (adjAtom u v) =
      if u = v then
        if u.2 ∈ u.1 then !x u.2 else x u.2
      else
        decide (u.1 = v.1 ∧ v.2 = u.2 + 1) := by
  rw [eZeroGraphCode_def, eval_adjArrayEquiv_symm_adjAtom]

/-- Evaluation of `eZeroGraphCode x` on a diagonal loop atom `adjAtom (s, m) (s, m)`. -/
@[simp, grind =]
theorem eval_eZeroGraphCode_adjAtom_self (x : ℕ → Bool) (s : Finset ℕ) (m : ℕ) :
    (eZeroGraphCode x).eval (adjAtom (s, m) (s, m)) = if m ∈ s then !x m else x m := by
  simp [eval_eZeroGraphCode_adjAtom]

/-- Evaluation of `eZeroGraphCode x` on an off-diagonal adjacency atom `adjAtom u v` (`u ≠ v`). -/
theorem eval_eZeroGraphCode_adjAtom_of_ne (x : ℕ → Bool) {u v : Finset ℕ × ℕ} (h : u ≠ v) :
    (eZeroGraphCode x).eval (adjAtom u v) = decide (u.1 = v.1 ∧ v.2 = u.2 + 1) := by
  simp [eval_eZeroGraphCode_adjAtom, h]

/-- Each atom of `eZeroGraphCode x` depends continuously on at most one coordinate of `x`, so
`eZeroGraphCode` is continuous. -/
theorem continuous_eZeroGraphCode : Continuous eZeroGraphCode := by
  refine continuous_iff.mpr fun a ↦ ?_
  induction a using Atom.induction_adjAtom with
  | h u v =>
    simp only [eval_eZeroGraphCode_adjAtom]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]
      by_cases hm : v.2 ∈ v.1
      · simp only [hm, ↓reduceIte]
        exact (continuous_of_discreteTopology (f := Bool.not)).comp
          (continuous_apply (A := fun _ : ℕ ↦ Bool) v.2)
      · simp only [hm, ↓reduceIte]
        exact continuous_apply (A := fun _ : ℕ ↦ Bool) v.2
    · simpa only [huv, ↓reduceIte] using continuous_const

private theorem isoSetoid_eZeroGraphCode_of_eZero {x y : ℕ → Bool} (h : TauCeti.eZero x y) :
    isoSetoid Language.graph (Finset ℕ × ℕ) (eZeroGraphCode x) (eZeroGraphCode y) := by
  classical
  let t₀ : Finset ℕ := (TauCeti.eZero_iff_finite.mp h).toFinset
  have ht₀ (m : ℕ) : m ∈ t₀ ↔ x m ≠ y m := Set.Finite.mem_toFinset _
  let σ : Equiv.Perm (Finset ℕ × ℕ) :=
    { toFun := fun p ↦ (symmDiff p.1 t₀, p.2)
      invFun := fun p ↦ (symmDiff p.1 t₀, p.2)
      left_inv := fun ⟨s, m⟩ ↦ Prod.ext (symmDiff_symmDiff_cancel_right t₀ s) rfl
      right_inv := fun ⟨s, m⟩ ↦ Prod.ext (symmDiff_symmDiff_cancel_right t₀ s) rfl }
  have hsymm : σ.symm = σ := rfl
  refine isoSetoid_iff_exists_perm_smul_eq.mpr ⟨σ, ?_⟩
  ext a
  induction a using Atom.induction_adjAtom with
  | h u v =>
    rw [eval_perm_smul, hsymm, adjAtom_map]
    rcases u with ⟨s, m⟩
    rcases v with ⟨s', m'⟩
    by_cases huv : (s, m) = (s', m')
    · cases huv
      change (eZeroGraphCode x).eval (adjAtom (symmDiff s t₀, m) (symmDiff s t₀, m)) =
        (eZeroGraphCode y).eval (adjAtom (s, m) (s, m))
      rw [eval_eZeroGraphCode_adjAtom_self, eval_eZeroGraphCode_adjAtom_self]
      simp only [Finset.mem_symmDiff, ht₀]
      by_cases hms : m ∈ s <;> cases x m <;> cases y m <;> simp [hms]
    · have hσuv : σ (s, m) ≠ σ (s', m') := fun heq ↦ huv (σ.injective heq)
      rw [eval_eZeroGraphCode_adjAtom_of_ne x hσuv, eval_eZeroGraphCode_adjAtom_of_ne y huv]
      have hinj : symmDiff s t₀ = symmDiff s' t₀ ↔ s = s' :=
        ⟨fun hss ↦ by
          have := congrArg (fun q ↦ symmDiff q t₀) hss
          simpa only [symmDiff_symmDiff_cancel_right] using this,
          fun hss ↦ hss ▸ rfl⟩
      simp only [σ, Equiv.coe_fn_mk, hinj]

/-- **Continuous Borel reduction of `E₀` on `Finset ℕ × ℕ`.** Two binary sequences `x, y : ℕ → Bool`
are `E₀`-equivalent iff `eZeroGraphCode x` and `eZeroGraphCode y` are isomorphic. -/
theorem eZero_iff_isoSetoid_eZeroGraphCode {x y : ℕ → Bool} :
    TauCeti.eZero x y ↔
      isoSetoid Language.graph (Finset ℕ × ℕ) (eZeroGraphCode x) (eZeroGraphCode y) := by
  refine ⟨isoSetoid_eZeroGraphCode_of_eZero, fun h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp ((isoSetoid _ _).symm h)
  let f : Finset ℕ × ℕ ≃ Finset ℕ × ℕ := σ.symm
  have hedge (u v : Finset ℕ × ℕ) :
      (eZeroGraphCode y).eval (adjAtom (f u) (f v)) = (eZeroGraphCode x).eval (adjAtom u v) := by
    have := congrArg (fun c ↦ c.eval (adjAtom u v)) hσ
    simpa only [eval_perm_smul, adjAtom_map, f] using this
  set s₀ : Finset ℕ := (f (∅, 0)).1
  have hzero : (f (∅, 0)).2 = 0 := by
    rcases hfx : f (∅, 0) with ⟨s', k⟩
    rcases k with _ | k
    · rfl
    · have hne_y : (s', k) ≠ (s', k + 1) := fun heq ↦ by injection heq; omega
      have hy_edge : (eZeroGraphCode y).eval (adjAtom (s', k) (s', k + 1)) = true := by
        rw [eval_eZeroGraphCode_adjAtom_of_ne y hne_y]
        simp
      let u₀ : Finset ℕ × ℕ := f.symm (s', k)
      have hfu₀ : f u₀ = (s', k) := f.apply_symm_apply _
      have hu₀_ne : u₀ ≠ (∅, 0) := fun heq ↦ hne_y (by rw [← hfu₀, heq, hfx])
      have hx_edge : (eZeroGraphCode x).eval (adjAtom u₀ (∅, 0)) = true := by
        rw [← hedge u₀ (∅, 0), hfu₀, hfx]
        exact hy_edge
      rw [eval_eZeroGraphCode_adjAtom_of_ne x hu₀_ne] at hx_edge
      simp at hx_edge
  have hray : ∀ m : ℕ, f (∅, m) = (s₀, m) := by
    intro m
    induction m with
    | zero => exact Prod.ext rfl hzero
    | succ m ih =>
      have hne_x : ((∅ : Finset ℕ), m) ≠ (∅, m + 1) := fun heq ↦ by injection heq; omega
      have hx_step : (eZeroGraphCode x).eval (adjAtom (∅, m) (∅, m + 1)) = true := by
        rw [eval_eZeroGraphCode_adjAtom_of_ne x hne_x]
        simp
      have hne_y : f (∅, m) ≠ f (∅, m + 1) := fun heq ↦ hne_x (f.injective heq)
      have hy_step : (eZeroGraphCode y).eval (adjAtom (f (∅, m)) (f (∅, m + 1))) = true :=
        (hedge (∅, m) (∅, m + 1)).trans hx_step
      rw [eval_eZeroGraphCode_adjAtom_of_ne y hne_y, ih] at hy_step
      simp only [decide_eq_true_eq] at hy_step
      exact Prod.ext hy_step.1.symm hy_step.2
  refine TauCeti.eZero_iff_finite.mpr (s₀.finite_toSet.subset fun m hm ↦ ?_)
  by_contra hms₀
  have hloop := hedge (∅, m) (∅, m)
  rw [hray m, eval_eZeroGraphCode_adjAtom_self, eval_eZeroGraphCode_adjAtom_self] at hloop
  simp only [Finset.mem_coe.not.mp hms₀, ↓reduceIte, Finset.notMem_empty] at hloop
  exact hm hloop.symm

/-- **Continuous reduction of `E₀` to graph isomorphism on `ℕ`.** -/
theorem exists_continuous_eZero_iff_isoSetoid_graph_nat :
    ∃ F : (ℕ → Bool) → RelationalConfiguration Language.graph ℕ,
      Continuous F ∧ ∀ x y, TauCeti.eZero x y ↔ isoSetoid Language.graph ℕ (F x) (F y) := by
  let e : (Finset ℕ × ℕ) ≃ ℕ := nonempty_equiv_of_countable.some
  refine ⟨fun x ↦ (eZeroGraphCode x).restrict e.symm,
    (continuous_restrict e.symm).comp continuous_eZeroGraphCode, fun x y ↦ ?_⟩
  exact eZero_iff_isoSetoid_eZeroGraphCode.trans (isoSetoid_restrict_equiv_iff e.symm).symm

/-- **`E₀` is Borel reducible to graph isomorphism on `ℕ`.** -/
theorem borelReducible_eZero_isoSetoid_graph_nat :
    TauCeti.eZero.BorelReducible (isoSetoid Language.graph ℕ) := by
  obtain ⟨F, hFcont, hF⟩ := exists_continuous_eZero_iff_isoSetoid_graph_nat
  exact Setoid.borelReducible_iff.mpr ⟨F, hFcont.measurable, hF⟩

/-- **Graph isomorphism on `ℕ` is not smooth.** -/
theorem not_isSmooth_isoSetoid_graph_nat : ¬ (isoSetoid Language.graph ℕ).IsSmooth :=
  TauCeti.not_isSmooth_of_borelReducible_eZero borelReducible_eZero_isoSetoid_graph_nat

/-- **The Borel quotient of `isoSetoid Language.graph ℕ` is not countably separated.** -/
theorem not_countablySeparated_quotient_isoSetoid_graph_nat :
    ¬ MeasurableSpace.CountablySeparated (Quotient (isoSetoid Language.graph ℕ)) :=
  Setoid.isSmooth_iff_countablySeparated.not.mp not_isSmooth_isoSetoid_graph_nat

end EZeroReduction

end PaperLib.RelationalConfiguration
