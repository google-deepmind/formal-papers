/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.Order.Filter.Bases.Finite

/-!
# $\lambda$-Strongly Compact and Strongly Compact Cardinals via Fine Measures

Develops (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) the
fine-ultrafilter characterization of $\lambda$-strongly compact and strongly compact cardinals
over $\mathcal{P}_\kappa(\lambda)$ (`Cardinal.FineSubsets`), proving that $\aleph_0$ is
strongly compact, establishing restriction monotonicity in the upper cardinal parameter $\lambda$,
and recording basic cardinality bounds and sharpness properties.

## Main definitions

- `Cardinal.FineSubsets`: the type $\{x \subseteq \lambda \mid |x| < \kappa\}$ of `κ`-small
  subsets of `lam.ord.ToType`.
- `Cardinal.IsLambdaStronglyCompact`: $\kappa$ is $\lambda$-strongly compact ($\aleph_0 \le \kappa
  \le \lambda$ and `FineSubsets κ lam` carries a $\kappa$-complete fine ultrafilter), with
  `Cardinal.isLambdaStronglyCompact_def` and `Cardinal.isLambdaStronglyCompact_iff`.
- `Cardinal.IsStronglyCompact`: $\kappa$ is strongly compact ($\aleph_0 \le \kappa$ and $\kappa$ is
  $\lambda$-strongly compact for every $\lambda \ge \kappa$), with `Cardinal.isStronglyCompact_def`
  and `Cardinal.isStronglyCompact_iff`.

## Main results

- `Cardinal.isLambdaStronglyCompact_aleph0` and `Cardinal.isStronglyCompact_aleph0`: $\aleph_0$ is
  $\lambda$-strongly compact for every $\lambda \ge \aleph_0$, hence strongly compact.
- `Cardinal.IsLambdaStronglyCompact.aleph0_le`, `Cardinal.IsLambdaStronglyCompact.le`, and
  `Cardinal.not_isLambdaStronglyCompact_of_lt`: basic cardinality bounds and sharpness.
- `Cardinal.fineSubsets_principalCone_injective`: injectivity of principal fine cones for `1 < κ`.
- `Cardinal.IsLambdaStronglyCompact.mono_right`: downward restriction monotonicity in $\lambda$.

## References

- Akihiro Kanamori, *The Higher Infinite*, Perspectives in Mathematical Logic, Springer-Verlag,
  Berlin, 1997, Section 22, `doi:10.1007/978-3-662-13167-1`.
- Jussi Ketonen, *Strong compactness and other cardinal sins*, Ann. Math. Logic **5** (1972),
  47–76, `doi:10.1016/0003-4843(72)90018-6`.
- Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
* Edgar A. Valenzuela Nuncio, *Compactness via Consistency Properties*, arXiv:2609.26509 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Cardinal

open Filter

/-- The type of subsets of `lam.ord.ToType` of cardinality strictly less than `κ`, modeling
$\mathcal{P}_\kappa(\lambda)$. -/
abbrev FineSubsets (κ lam : Cardinal.{u}) : Type u :=
  {x : Set lam.ord.ToType // #x < κ}

/-- A cardinal `κ` is `lam`-strongly compact when `ℵ₀ ≤ κ ≤ lam` and there exists a `κ`-complete
fine ultrafilter on `FineSubsets κ lam`. -/
def IsLambdaStronglyCompact (κ lam : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ κ ≤ lam ∧
    ∃ U : Ultrafilter (FineSubsets κ lam),
      CardinalInterFilter (U : Filter (FineSubsets κ lam)) κ ∧
        ∀ a : lam.ord.ToType, {x : FineSubsets κ lam | a ∈ x.val} ∈ U

/-- Definitional unfolding of `Cardinal.IsLambdaStronglyCompact`. -/
theorem isLambdaStronglyCompact_def (κ lam : Cardinal.{u}) :
    IsLambdaStronglyCompact κ lam ↔
      ℵ₀ ≤ κ ∧ κ ≤ lam ∧
        ∃ U : Ultrafilter (FineSubsets κ lam),
          CardinalInterFilter (U : Filter (FineSubsets κ lam)) κ ∧
            ∀ a : lam.ord.ToType, {x : FineSubsets κ lam | a ∈ x.val} ∈ U :=
  Iff.rfl

/-- Characterization of `Cardinal.IsLambdaStronglyCompact` in terms of `κ`-complete fine
ultrafilters on `FineSubsets κ lam`. -/
theorem isLambdaStronglyCompact_iff (κ lam : Cardinal.{u}) :
    IsLambdaStronglyCompact κ lam ↔
      ℵ₀ ≤ κ ∧ κ ≤ lam ∧
        ∃ U : Ultrafilter (FineSubsets κ lam),
          CardinalInterFilter (U : Filter (FineSubsets κ lam)) κ ∧
            ∀ a : lam.ord.ToType, {x : FineSubsets κ lam | a ∈ x.val} ∈ U :=
  Iff.rfl

/-- A cardinal `κ` is strongly compact when `ℵ₀ ≤ κ` and `κ` is `lam`-strongly compact for every
cardinal `lam ≥ κ`. -/
def IsStronglyCompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaStronglyCompact κ lam

/-- Definitional unfolding of `Cardinal.IsStronglyCompact`. -/
theorem isStronglyCompact_def (κ : Cardinal.{u}) :
    IsStronglyCompact κ ↔
      ℵ₀ ≤ κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaStronglyCompact κ lam :=
  Iff.rfl

/-- Characterization of `Cardinal.IsStronglyCompact` in terms of `λ`-strong compactness for all
`λ ≥ κ`. -/
theorem isStronglyCompact_iff (κ : Cardinal.{u}) :
    IsStronglyCompact κ ↔
      ℵ₀ ≤ κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaStronglyCompact κ lam :=
  Iff.rfl

/-- Every `lam`-strongly compact cardinal is infinite (`ℵ₀ ≤ κ`). -/
theorem IsLambdaStronglyCompact.aleph0_le {κ lam : Cardinal.{u}}
    (h : IsLambdaStronglyCompact κ lam) : ℵ₀ ≤ κ :=
  h.1

/-- If `κ` is `lam`-strongly compact, then `κ ≤ lam`. -/
theorem IsLambdaStronglyCompact.le {κ lam : Cardinal.{u}}
    (h : IsLambdaStronglyCompact κ lam) : κ ≤ lam :=
  h.2.1

/-- If `lam < κ`, then `κ` is not `lam`-strongly compact. -/
theorem not_isLambdaStronglyCompact_of_lt {κ lam : Cardinal.{u}} (hlt : lam < κ) :
    ¬ IsLambdaStronglyCompact κ lam :=
  fun h ↦ not_le_of_gt hlt h.le

/-- Principal fine cones `{x ∈ FineSubsets κ lam | a ∈ x}` distinguish points of `lam.ord.ToType`
whenever `1 < κ`. -/
theorem fineSubsets_principalCone_injective {κ lam : Cardinal.{u}} (hκ : (1 : Cardinal.{u}) < κ) :
    Function.Injective (fun a : lam.ord.ToType ↦ {x : FineSubsets κ lam | a ∈ x.val}) := by
  intro a b hab
  let xa : FineSubsets κ lam := ⟨{a}, by rwa [Cardinal.mk_singleton]⟩
  have hb : xa ∈ {x : FineSubsets κ lam | b ∈ x.val} :=
    (Set.ext_iff.mp hab xa).mp (Set.mem_singleton a)
  exact (Set.mem_singleton_iff.mp hb).symm

/-- `ℵ₀` is `lam`-strongly compact for every infinite cardinal `lam ≥ ℵ₀`. -/
theorem isLambdaStronglyCompact_aleph0 {lam : Cardinal.{u}} (hlam : (ℵ₀ : Cardinal.{u}) ≤ lam) :
    IsLambdaStronglyCompact (ℵ₀ : Cardinal.{u}) lam := by
  classical
  refine ⟨le_rfl, hlam, ?_⟩
  let g : Set (Set (FineSubsets (ℵ₀ : Cardinal.{u}) lam)) :=
    {s | ∃ a : lam.ord.ToType, s = {x : FineSubsets (ℵ₀ : Cardinal.{u}) lam | a ∈ x.val}}
  have hne : (Filter.generate g).NeBot := by
    refine Filter.generate_neBot_iff.mpr fun t ht_sub ht_fin ↦ ?_
    have : Finite t := ht_fin.to_subtype
    let f : t → lam.ord.ToType := fun s ↦ Classical.choose (ht_sub s.property)
    let x₀ : FineSubsets (ℵ₀ : Cardinal.{u}) lam :=
      ⟨Set.range f, (Set.finite_range f).mk_lt_aleph0⟩
    refine ⟨x₀, fun s hs ↦ ?_⟩
    have hs_eq : s = {x : FineSubsets (ℵ₀ : Cardinal.{u}) lam | f ⟨s, hs⟩ ∈ x.val} :=
      Classical.choose_spec (ht_sub hs)
    rw [hs_eq]
    exact ⟨⟨s, hs⟩, rfl⟩
  let U : Ultrafilter (FineSubsets (ℵ₀ : Cardinal.{u}) lam) := Ultrafilter.of (Filter.generate g)
  refine ⟨U, Filter.cardinalInterFilter_aleph0 (U : Filter (FineSubsets (ℵ₀ : Cardinal.{u}) lam)),
    fun a ↦ Ultrafilter.of_le (Filter.generate g) (Filter.mem_generate_of_mem ⟨a, rfl⟩)⟩

/-- `ℵ₀` is a strongly compact cardinal. -/
theorem isStronglyCompact_aleph0 : IsStronglyCompact (ℵ₀ : Cardinal.{u}) :=
  ⟨le_rfl, fun _ hlam ↦ isLambdaStronglyCompact_aleph0 hlam⟩

/-- Restriction monotonicity of `lam`-strong compactness in the upper cardinal bound `lam`: if `κ`
is `lam₂`-strongly compact and `κ ≤ lam₁ ≤ lam₂`, then `κ` is `lam₁`-strongly compact. -/
theorem IsLambdaStronglyCompact.mono_right {κ lam₁ lam₂ : Cardinal.{u}}
    (hsc : IsLambdaStronglyCompact κ lam₂) (hκlam : κ ≤ lam₁) (hlam : lam₁ ≤ lam₂) :
    IsLambdaStronglyCompact κ lam₁ := by
  rcases hsc.2.2 with ⟨U, hU_inter, hU_fine⟩
  obtain ⟨e⟩ := (Cardinal.le_def lam₁.ord.ToType lam₂.ord.ToType).mp (by
    simpa only [Cardinal.mk_ord_toType] using hlam)
  let m : FineSubsets κ lam₂ → FineSubsets κ lam₁ := fun x ↦ ⟨e ⁻¹' x.val, by
    have hinj : Function.Injective (fun y : e ⁻¹' x.val ↦ (⟨e y.val, y.property⟩ : x.val)) :=
      fun _ _ h ↦ Subtype.ext (e.injective (congrArg (Subtype.val : x.val → _) h))
    exact (Cardinal.mk_le_of_injective hinj).trans_lt x.property⟩
  have : CardinalInterFilter (U : Filter (FineSubsets κ lam₂)) κ := hU_inter
  refine (isLambdaStronglyCompact_iff κ lam₁).mpr ⟨hsc.aleph0_le, hκlam, U.map m, ?_, fun a ↦ ?_⟩
  · rw [Ultrafilter.coe_map]
    infer_instance
  · rw [Ultrafilter.mem_map]
    exact hU_fine (e a)

end Cardinal
