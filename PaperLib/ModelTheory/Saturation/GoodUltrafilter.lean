/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Saturation.CountablyIncomplete
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Data.Finset.Preimage

/-!
# Good Ultrafilters, Kunen's Existence Theorem, and Saturation over Arbitrary Languages

This module formalizes Keisler's notion of $\kappa$-good ultrafilters (`Ultrafilter.IsGood`),
proves Kunen's unconditional construction of countably incomplete $\kappa^+$-good ultrafilters via
Hausdorff independent families (`Ultrafilter.exists_isCountablyIncomplete_isGood`), proves the
Chang--Keisler saturation theorem for countably incomplete good ultrapowers
(`Ultrafilter.IsGood.isDirectedSaturated`, `Ultrafilter.IsGood.isKappaSaturated`,
`Ultrafilter.IsGood.isLambdaSaturated_ultrapower`), and constructs a canonical $\omega$-saturating
ultrafilter `FirstOrder.Language.omegaSaturatingUltrafilter` for every first-order language
(possibly uncountable) and every structure in any universe. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Ultrafilter.IsGood`: Keisler's $\kappa$-goodness predicate for an ultrafilter `U : Ultrafilter I`
  via multiplicative refinements of antitone maps `Finset α → Set I` with `#α < κ`.
- `Ultrafilter.GoodIndex`: Hausdorff index carrier of cardinality `#κ` consisting of pairs
  `(F, f)` with `F : Finset κ` and `f : F.powerset → κ`.
- `Ultrafilter.goodIndexEquivSigma`: canonical equivalence between `GoodIndex κ` and
  `Σ F : Finset κ, (F.powerset → κ)`.
- `Ultrafilter.hausdorffFun`: Hausdorff function `f_A : GoodIndex κ → κ` sending `(F, g)` to
  `g (F ∩ A)`.
- `Ultrafilter.IsIndependentMod`: independence of a family `H : Set (Set κ)` of Hausdorff
  functions modulo a filter `G : Filter (GoodIndex κ)`.
- `FirstOrder.Language.omegaSaturatingIndex`, `FirstOrder.Language.omegaSaturatingUltrafilter`:
  canonical Hausdorff index type and countably incomplete good ultrafilter producing
  $\omega$-saturated ultrapowers for an arbitrary first-order language `L`.

## Main results

- `Ultrafilter.IsGood.mono`, `Ultrafilter.isGood_aleph_one`, `Ultrafilter.IsGood.of_le_aleph0`,
  `Ultrafilter.isGood_aleph0`, `Ultrafilter.isGood_pure`: monotonicity in $\kappa$, automatic
  $\aleph_1$-goodness of every ultrafilter, and universal goodness of principal ultrafilters.
- `Ultrafilter.mk_goodIndex`, `Ultrafilter.exists_hausdorffFun_eq`,
  `Ultrafilter.isIndependentMod_top`, `Ultrafilter.IsIndependentMod.dichotomy`,
  `Ultrafilter.IsIndependentMod.one_step_refinement`: cardinality of `GoodIndex κ`, Hausdorff's
  independence lemma, Kunen's dichotomy lemma, and Kunen's one-step multiplicative refinement.
- `Ultrafilter.exists_isCountablyIncomplete_isGood_goodIndex`,
  `Ultrafilter.exists_isCountablyIncomplete_isGood`: Kunen's unconditional existence theorem for
  countably incomplete $(\#\kappa)^+$-good ultrafilters.
- `Ultrafilter.IsGood.isDirectedSaturated`, `Ultrafilter.IsGood.isKappaSaturated`,
  `Ultrafilter.IsGood.isKappaSaturated_lift`, `Ultrafilter.IsGood.isLambdaSaturated_ultrapower`,
  `Ultrafilter.IsGood.isOmegaSaturated_ultrapower`: Chang--Keisler internal and first-order
  saturation theorems for countably incomplete good ultrapowers.
- `FirstOrder.Language.isCountablyIncomplete_omegaSaturatingUltrafilter`,
  `FirstOrder.Language.isGood_omegaSaturatingUltrafilter`,
  `FirstOrder.Language.isLambdaSaturated_ultrapower_omegaSaturatingUltrafilter_succ`,
  `FirstOrder.Language.isLambdaSaturated_ultrapower_omegaSaturatingUltrafilter`,
  `FirstOrder.Language.isOmegaSaturated_ultrapower_omegaSaturatingUltrafilter`: saturation of
  ultrapowers along `L.omegaSaturatingUltrafilter` over arbitrary languages.
- `Ultrafilter.not_isDirectedSaturated_germ_nat`,
  `Ultrafilter.not_isGood_of_isCountablyIncomplete`, `Ultrafilter.not_isGood_hyperfilter_nat`,
  `Ultrafilter.exists_nontrivial_isGood`, `Ultrafilter.exists_nontrivial_not_isGood`,
  `Ultrafilter.exists_isGood_not_isOmegaSaturated_ultrapower`,
  `FirstOrder.Language.isOmegaSaturated_ultrapower_constantsOn_set_nat`,
  `FirstOrder.Language.exists_uncountable_isOmegaSaturated_ultrapower`: diagonalization bounds,
  existence of good and non-good nonprincipal ultrafilters, uncountable-language examples, and
  necessity of countable incompleteness.

## References

- H. J. Keisler, *Good ideals in fields of sets*, Annals of Mathematics **79** (1964), 338–359,
  `doi:10.2307/1970549`.
- K. Kunen, *Ultrafilters and independent sets*, Transactions of the American Mathematical Society
  **172** (1972), 299–306, `doi:10.1090/s0002-9947-1972-0314619-7`.
- F. Hausdorff, *Über zwei Sätze von G. Fichtenholz und L. Kantorovitch*, Studia Mathematica **6**
  (1936), 18–19; reprinted in *Gesammelte Werke*, Band III, Springer, 2008,
  `doi:10.1007/978-3-540-76807-4_14`.
- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations of
  Mathematics **73**, North-Holland, Amsterdam, 1990.
- W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Die Grundlehren der
  mathematischen Wissenschaften **211**, Springer, Berlin, 1974,
  `doi:10.1007/978-3-642-65780-1`.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**, Cambridge
  University Press, 1993, `doi:10.1017/cbo9780511551574`, ISBN `978-0-521-30442-9`.
* Raul Fervari, Santiago Figueira, Gabriel Goren-Roig, Leonardo Torres, *Basic Model Theory for
  Path Predicate Modal Logic*, arXiv:2607.20183 (2026) (source licensed under CC BY 4.0).

## Tags

model theory, ultrafilter, good ultrafilter, Kunen's theorem, Hausdorff independent family,
Chang-Keisler saturation, ultrapower, omega-saturation
-/

public section

/-! ### 1. Good ultrafilters and basic properties -/

section GoodUltrafilterDefs

universe u

namespace Ultrafilter

open Filter Cardinal

/-- An ultrafilter $\mathcal{U}$ on $I$ is *$\kappa$-good* (Keisler) if for every type $\alpha$
with $\#\alpha < \kappa$ and every antitone map $h : \mathrm{Finset}\,\alpha \to \mathcal{P}(I)$
taking values in $\mathcal{U}$, there exists a multiplicative refinement
$g : \mathrm{Finset}\,\alpha \to \mathcal{P}(I)$ taking values in $\mathcal{U}$ with
$g(F) \subseteq h(F)$ and $g(F_1 \cup F_2) = g(F_1) \cap g(F_2)$. -/
@[expose] def IsGood {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∀ (α : Type u) [DecidableEq α], #α < κ →
    ∀ h : Finset α → Set I, Antitone h → (∀ F, h F ∈ (U : Filter I)) →
      ∃ g : Finset α → Set I,
        (∀ F, g F ⊆ h F) ∧
        (∀ F₁ F₂, g (F₁ ∪ F₂) = g F₁ ∩ g F₂) ∧
        (∀ F, g F ∈ (U : Filter I))

/-- Definitional equality for `Ultrafilter.IsGood`. -/
lemma isGood_def {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) :
    U.IsGood κ =
      (∀ (α : Type u) [DecidableEq α], #α < κ →
        ∀ h : Finset α → Set I, Antitone h → (∀ F, h F ∈ (U : Filter I)) →
          ∃ g : Finset α → Set I,
            (∀ F, g F ⊆ h F) ∧
            (∀ F₁ F₂, g (F₁ ∪ F₂) = g F₁ ∩ g F₂) ∧
            (∀ F, g F ∈ (U : Filter I))) :=
  rfl

/-- Unfolding characterization of `Ultrafilter.IsGood`. -/
theorem isGood_iff {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} :
    U.IsGood κ ↔
      ∀ (α : Type u) [DecidableEq α], #α < κ →
        ∀ h : Finset α → Set I, Antitone h → (∀ F, h F ∈ (U : Filter I)) →
          ∃ g : Finset α → Set I,
            (∀ F, g F ⊆ h F) ∧
            (∀ F₁ F₂, g (F₁ ∪ F₂) = g F₁ ∩ g F₂) ∧
            (∀ F, g F ∈ (U : Filter I)) :=
  Iff.rfl

/-- Monotonicity of $\kappa$-goodness: if $\kappa_1 \le \kappa_2$ and $\mathcal{U}$ is
$\kappa_2$-good, then $\mathcal{U}$ is $\kappa_1$-good. -/
theorem IsGood.mono {I : Type u} {U : Ultrafilter I} {κ₁ κ₂ : Cardinal.{u}}
    (hκ : κ₁ ≤ κ₂) (hU : U.IsGood κ₂) : U.IsGood κ₁ :=
  fun α _ hα ↦ hU α (hα.trans_le hκ)

/-- Every ultrafilter is $\aleph_1$-good. -/
theorem isGood_aleph_one {I : Type u} (U : Ultrafilter I) : U.IsGood (ℵ_ 1) := by
  intro α _ hα h hanti hmem
  have hcnt : Countable α := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hα)
  obtain ⟨e, he⟩ := exists_injective_nat α
  let level : Finset α → ℕ := fun F ↦ F.sup fun a ↦ e a + 1
  let B : ℕ → Finset α := fun n ↦ (Finset.range n).preimage e he.injOn
  have hB_mono : Monotone B := fun m n hmn a ha ↦
    Finset.mem_preimage.mpr (Finset.range_mono hmn (Finset.mem_preimage.mp ha))
  have hsub : ∀ F : Finset α, F ⊆ B (level F) := fun F a ha ↦
    Finset.mem_preimage.mpr <| Finset.mem_range.mpr <|
      Nat.lt_of_succ_le (Finset.le_sup (f := fun b ↦ e b + 1) ha)
  refine ⟨fun F ↦ h (B (level F)), fun F ↦ hanti (hsub F), fun F₁ F₂ ↦ ?_, fun F ↦ hmem _⟩
  have hmax : level (F₁ ∪ F₂) = max (level F₁) (level F₂) := Finset.sup_union
  change h (B (level (F₁ ∪ F₂))) = h (B (level F₁)) ∩ h (B (level F₂))
  rcases le_total (level F₁) (level F₂) with hle | hle
  · rw [hmax.trans (max_eq_right hle)]
    exact (Set.inter_eq_right.mpr (hanti (hB_mono hle))).symm
  · rw [hmax.trans (max_eq_left hle)]
    exact (Set.inter_eq_left.mpr (hanti (hB_mono hle))).symm

/-- Every ultrafilter is $\kappa$-good for every cardinal $\kappa \le \aleph_0$. -/
theorem IsGood.of_le_aleph0 {I : Type u} {κ : Cardinal.{u}} (hκ : κ ≤ ℵ₀) (U : Ultrafilter I) :
    U.IsGood κ :=
  (isGood_aleph_one U).mono (hκ.trans aleph0_lt_aleph_one.le)

/-- Every ultrafilter is $\aleph_0$-good. -/
theorem isGood_aleph0 {I : Type u} (U : Ultrafilter I) : U.IsGood ℵ₀ :=
  IsGood.of_le_aleph0 le_rfl U

/-- Every principal ultrafilter `pure i₀` is $\kappa$-good for every cardinal $\kappa$. -/
theorem isGood_pure {I : Type u} (i₀ : I) (κ : Cardinal.{u}) :
    (pure i₀ : Ultrafilter I).IsGood κ := by
  intro α _ _ h _ hmem
  refine ⟨fun _ ↦ {i₀}, fun F ↦ Set.singleton_subset_iff.mpr (hmem F),
    fun _ _ ↦ (Set.inter_self _).symm, fun _ ↦ Set.mem_singleton i₀⟩

end Ultrafilter

end GoodUltrafilterDefs

/-! ### 2. Hausdorff independent families and Kunen's existence theorem -/

section KunenExistence

universe u

namespace Ultrafilter

open Filter Cardinal Ordinal

/-- The Hausdorff index carrier for an infinite type $\kappa$: pairs $(F, f)$ consisting of a
finite subset $F \subseteq \kappa$ together with a function $f : \mathcal{P}(F) \to \kappa$. -/
@[ext]
structure GoodIndex (κ : Type u) where
  /-- The finite support $F \subseteq \kappa$. -/
  support : Finset κ
  /-- The evaluation map $f : \mathcal{P}(F) \to \kappa$. -/
  map : support.powerset → κ

/-- Canonical equivalence between `Ultrafilter.GoodIndex κ` and the sigma type
$\Sigma_{F \in \mathrm{Finset}\,\kappa} (\mathcal{P}(F) \to \kappa)$. -/
@[expose] def goodIndexEquivSigma (κ : Type u) :
    GoodIndex κ ≃ Σ F : Finset κ, (F.powerset → κ) where
  toFun x := ⟨x.support, x.map⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Ultrafilter.goodIndexEquivSigma`. -/
@[simp, grind =]
theorem goodIndexEquivSigma_apply {κ : Type u} (x : GoodIndex κ) :
    goodIndexEquivSigma κ x = ⟨x.support, x.map⟩ :=
  rfl

/-- Inverse evaluation of `Ultrafilter.goodIndexEquivSigma`. -/
@[simp, grind =]
theorem goodIndexEquivSigma_symm_apply {κ : Type u} (p : Σ F : Finset κ, (F.powerset → κ)) :
    (goodIndexEquivSigma κ).symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- For any infinite type $\kappa$, the Hausdorff index carrier `GoodIndex κ` has cardinality
$\#\kappa$. -/
theorem mk_goodIndex (κ : Type u) [Infinite κ] : #(GoodIndex κ) = #κ := by
  rw [mk_congr (goodIndexEquivSigma κ), mk_sigma]
  have hfiber : ∀ F : Finset κ, #(F.powerset → κ) = #κ := fun F ↦ by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_fintype ↥F.powerset,
      Fintype.card_coe, Finset.card_powerset]
    exact power_nat_eq (aleph0_le_mk κ) (Nat.one_le_two_pow)
  simp_rw [hfiber, sum_const', mk_finset_of_infinite]
  exact mul_eq_self (aleph0_le_mk κ)

/-- The Hausdorff family of functions $f_A : \mathrm{GoodIndex}\,\kappa \to \kappa$ indexed by
$A \subseteq \kappa$, sending $(F, g)$ to $g(F \cap A)$. -/
@[expose] noncomputable def hausdorffFun (κ : Type u) (A : Set κ) (x : GoodIndex κ) : κ :=
  x.map ⟨@Finset.filter κ (· ∈ A) (Classical.decPred (· ∈ A)) x.support,
    Finset.mem_powerset.mpr (@Finset.filter_subset κ (· ∈ A) (Classical.decPred (· ∈ A)) _)⟩

/-- Definitional unfolding of `Ultrafilter.hausdorffFun`. -/
lemma hausdorffFun_def (κ : Type u) (A : Set κ) (x : GoodIndex κ) :
    hausdorffFun κ A x =
      x.map ⟨@Finset.filter κ (· ∈ A) (Classical.decPred (· ∈ A)) x.support,
        Finset.mem_powerset.mpr (@Finset.filter_subset κ (· ∈ A) (Classical.decPred (· ∈ A)) _)⟩ :=
  rfl

/-- Evaluation of `Ultrafilter.hausdorffFun` on `⟨F, g⟩`. -/
@[simp, grind =]
theorem hausdorffFun_mk {κ : Type u} (A : Set κ) (F : Finset κ) (g : F.powerset → κ) :
    hausdorffFun κ A ⟨F, g⟩ =
      g ⟨@Finset.filter κ (· ∈ A) (Classical.decPred (· ∈ A)) F,
        Finset.mem_powerset.mpr (@Finset.filter_subset κ (· ∈ A) (Classical.decPred (· ∈ A)) _)⟩ :=
  rfl

/-- The Hausdorff index carrier `GoodIndex κ` is nontrivial whenever $\kappa$ is nontrivial. -/
instance instNontrivialGoodIndex (κ : Type u) [Nontrivial κ] : Nontrivial (GoodIndex κ) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne κ
  exact ⟨⟨⟨∅, fun _ ↦ a⟩, ⟨∅, fun _ ↦ b⟩, fun h ↦ hab (congrArg (hausdorffFun κ ∅) h)⟩⟩

/-- The Hausdorff index carrier `GoodIndex κ` is infinite whenever $\kappa$ is infinite. -/
instance instInfiniteGoodIndex (κ : Type u) [Infinite κ] : Infinite (GoodIndex κ) :=
  Cardinal.infinite_iff.mpr (by rw [mk_goodIndex]; exact aleph0_le_mk κ)

/-- **Hausdorff's Independence Lemma**: for any nonempty type $\kappa$, any finite family
$S \subseteq \mathcal{P}(\kappa)$, and any target assignment $\mathrm{val} : \mathcal{P}(\kappa)
\to \kappa$, there exists $x \in \mathrm{GoodIndex}\,\kappa$ such that
$f_A(x) = \mathrm{val}(A)$ for every $A \in S$. -/
theorem exists_hausdorffFun_eq {κ : Type u} [Nonempty κ] (S : Finset (Set κ))
    (val : Set κ → κ) :
    ∃ x : GoodIndex κ, ∀ A ∈ S, hausdorffFun κ A x = val A := by
  classical
  let sep : Set κ × Set κ → Finset κ := fun p ↦
    if h : ∃ a : κ, (a ∈ p.1 ↔ a ∉ p.2) then {Classical.choose h} else ∅
  let F : Finset κ := (S ×ˢ S).biUnion sep
  let filt : Set κ → Finset κ := fun A ↦ @Finset.filter κ (· ∈ A) (Classical.decPred (· ∈ A)) F
  have hinj : ∀ A ∈ S, ∀ B ∈ S, filt A = filt B → A = B := by
    intro A hA B hB hEq
    by_contra hne
    have hdiff : ∃ a : κ, (a ∈ A ↔ a ∉ B) := by
      by_contra hall
      push Not at hall
      exact hne (Set.ext fun a ↦ by have ha := hall a; tauto)
    let a₀ : κ := Classical.choose hdiff
    have ha₀_spec : a₀ ∈ A ↔ a₀ ∉ B := Classical.choose_spec hdiff
    have ha₀_mem : a₀ ∈ F := by
      refine Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, ?_⟩
      simp [sep, hdiff, a₀]
    have h1 : a₀ ∈ filt A ↔ a₀ ∈ A := by simp [filt, ha₀_mem]
    have h2 : a₀ ∈ filt B ↔ a₀ ∈ B := by simp [filt, ha₀_mem]
    rw [hEq] at h1
    tauto
  let g : F.powerset → κ := fun G ↦
    if h : ∃ A ∈ S, filt A = G.val then val (Classical.choose h) else Classical.arbitrary κ
  refine ⟨⟨F, g⟩, fun A hA ↦ ?_⟩
  rw [hausdorffFun_mk]
  have hex : ∃ B ∈ S, filt B = filt A := ⟨A, hA, rfl⟩
  change (if h : ∃ B ∈ S, filt B = filt A then val (Classical.choose h)
    else Classical.arbitrary κ) = val A
  rw [dite_eq_left hex]
  obtain ⟨hBS, hBeq⟩ := Classical.choose_spec hex
  rw [hinj _ hBS A hA hBeq]

/-- A family $H \subseteq \mathcal{P}(\kappa)$ of Hausdorff functions is *independent modulo a
filter $G$ on `GoodIndex κ`* if for every $D \in G$, every finite $S \subseteq H$, and every
target assignment $\mathrm{val} : \mathcal{P}(\kappa) \to \kappa$, there exists $x \in D$ such
that $f_A(x) = \mathrm{val}(A)$ for all $A \in S$. -/
@[expose] def IsIndependentMod {κ : Type u} (G : Filter (GoodIndex κ)) (H : Set (Set κ)) : Prop :=
  ∀ D ∈ G, ∀ S : Finset (Set κ), (S : Set (Set κ)) ⊆ H → ∀ val : Set κ → κ,
    ∃ x ∈ D, ∀ A ∈ S, hausdorffFun κ A x = val A

/-- Definitional equality for `Ultrafilter.IsIndependentMod`. -/
lemma isIndependentMod_def {κ : Type u} (G : Filter (GoodIndex κ)) (H : Set (Set κ)) :
    IsIndependentMod G H =
      (∀ D ∈ G, ∀ S : Finset (Set κ), (S : Set (Set κ)) ⊆ H → ∀ val : Set κ → κ,
        ∃ x ∈ D, ∀ A ∈ S, hausdorffFun κ A x = val A) :=
  rfl

/-- Unfolding characterization of `Ultrafilter.IsIndependentMod`. -/
theorem isIndependentMod_iff {κ : Type u} {G : Filter (GoodIndex κ)} {H : Set (Set κ)} :
    IsIndependentMod G H ↔
      ∀ D ∈ G, ∀ S : Finset (Set κ), (S : Set (Set κ)) ⊆ H → ∀ val : Set κ → κ,
        ∃ x ∈ D, ∀ A ∈ S, hausdorffFun κ A x = val A :=
  Iff.rfl

/-- Any filter admitting an independent family over a nonempty type $\kappa$ is proper
(`Filter.NeBot`). -/
theorem IsIndependentMod.neBot {κ : Type u} [Nonempty κ] {G : Filter (GoodIndex κ)}
    {H : Set (Set κ)} (h : IsIndependentMod G H) : G.NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set (GoodIndex κ)) ∈ G := by rw [hbot]; exact trivial
  obtain ⟨_, hx, _⟩ := h ∅ hmem ∅ (by simp) (fun _ ↦ Classical.arbitrary κ)
  exact hx

/-- Monotonicity of independence modulo a filter: enlarging the filter in the Lean `Filter` order
(taking fewer sets) or shrinking the independent family preserves `IsIndependentMod`. -/
theorem IsIndependentMod.mono {κ : Type u} {G₁ G₂ : Filter (GoodIndex κ)} {H₁ H₂ : Set (Set κ)}
    (hG : G₁ ≤ G₂) (hH : H₁ ⊆ H₂) (h : IsIndependentMod G₁ H₂) :
    IsIndependentMod G₂ H₁ :=
  fun D hD S hS val ↦ h D (hG hD) S (hS.trans hH) val

/-- Every subset of $\mathcal{P}(\kappa)$ is independent modulo the trivial filter `⊤`. -/
theorem isIndependentMod_top (κ : Type u) [Nonempty κ] :
    IsIndependentMod (⊤ : Filter (GoodIndex κ)) Set.univ := by
  intro D hD S _ val
  rw [Filter.mem_top.mp hD]
  obtain ⟨x, hx⟩ := exists_hausdorffFun_eq S val
  exact ⟨x, Set.mem_univ x, hx⟩

private lemma exists_subset_of_mem_generate_range {X β : Type*}
    [SemilatticeSup β] [OrderBot β] {f : β → Set X} (hf : Antitone f)
    {E : Set X} (hE : E ∈ Filter.generate (Set.range f)) :
    ∃ b : β, f b ⊆ E := by
  classical
  obtain ⟨t, ht_range, ht_fin, ht_sub⟩ := Filter.mem_generate_iff.mp hE
  let K : Finset β :=
    ht_fin.toFinset.image fun u ↦ if hu : ∃ b : β, f b = u then Classical.choose hu else ⊥
  refine ⟨K.sup id, fun x hx ↦ ht_sub fun u hu ↦ ?_⟩
  have hu_range : ∃ b : β, f b = u := ht_range hu
  let b : β := Classical.choose hu_range
  have hb_mem : b ∈ K :=
    Finset.mem_image.mpr ⟨u, ht_fin.mem_toFinset.mpr hu, by simp [hu_range, b]⟩
  rw [← Classical.choose_spec hu_range]
  exact hf (Finset.le_sup (f := id) hb_mem) hx

/-- **Kunen's Dichotomy Lemma**: if $H$ is independent modulo $G$ and $T \subseteq
\mathrm{GoodIndex}\,\kappa$, then either $H$ remains independent modulo $G \sqcap \mathcal{P}(T)$,
or there exists a finite subset $F \subseteq H$ such that $H \setminus F$ is independent modulo
$G \sqcap \mathcal{P}(T^c)$. -/
theorem IsIndependentMod.dichotomy {κ : Type u} {G : Filter (GoodIndex κ)} {H : Set (Set κ)}
    (hGH : IsIndependentMod G H) (T : Set (GoodIndex κ)) :
    IsIndependentMod (G ⊓ Filter.principal T) H ∨
      ∃ F : Finset (Set κ), (F : Set (Set κ)) ⊆ H ∧
        IsIndependentMod (G ⊓ Filter.principal Tᶜ) (H \ (F : Set (Set κ))) := by
  classical
  by_cases hT : IsIndependentMod (G ⊓ Filter.principal T) H
  · exact Or.inl hT
  · refine Or.inr ?_
    rw [isIndependentMod_iff] at hT
    push Not at hT
    obtain ⟨D₁, hD₁, F, hFH, val₀, hno⟩ := hT
    have hD₀ : {x : GoodIndex κ | x ∈ T → x ∈ D₁} ∈ G := Filter.mem_inf_principal.mp hD₁
    refine ⟨F, hFH, fun D₂ hD₂ S hSH val ↦ ?_⟩
    have hD₂' : {x : GoodIndex κ | x ∈ Tᶜ → x ∈ D₂} ∈ G := Filter.mem_inf_principal.mp hD₂
    have hFS : ((F ∪ S : Finset (Set κ)) : Set (Set κ)) ⊆ H := by
      rw [Finset.coe_union]
      exact Set.union_subset hFH (hSH.trans Set.sdiff_subset)
    let val' : Set κ → κ := fun A ↦ if A ∈ F then val₀ A else val A
    obtain ⟨x, hx, hfx⟩ := hGH _ (Filter.inter_mem hD₀ hD₂') (F ∪ S) hFS val'
    have hxTc : x ∈ Tᶜ := by
      intro hxT
      obtain ⟨A, hAF, hAne⟩ := hno x (hx.1 hxT)
      have hEq := hfx A (Finset.mem_union_left S hAF)
      simp only [val', ite_eq_left hAF] at hEq
      exact hAne hEq
    refine ⟨x, hx.2 hxTc, fun A hAS ↦ ?_⟩
    have hAnF : A ∉ F := (hSH hAS).2
    have hEq := hfx A (Finset.mem_union_right F hAS)
    simpa only [val', ite_eq_right hAnF] using hEq

/-- **Kunen's One-Step Multiplicative Refinement Lemma**: given an independent family $H$ modulo
$G$ over an infinite type $\kappa$, an element $A_* \in H$, and an antitone map
$h : \mathrm{Finset}\,\kappa \to \mathcal{P}(\mathrm{GoodIndex}\,\kappa)$, either
(a) some $(h(s))^c$ can be adjoined to $G$ after removing a finite subset $F \subseteq H$, or
(b) there exists a multiplicative refinement $g \le h$ whose generated filter can be adjoined to
$G$ while keeping $H \setminus \{A_*\}$ independent. -/
theorem IsIndependentMod.one_step_refinement {κ : Type u} [Infinite κ] [DecidableEq κ]
    {G : Filter (GoodIndex κ)} {H : Set (Set κ)} (hGH : IsIndependentMod G H)
    {A_star : Set κ} (hA_star : A_star ∈ H)
    {h : Finset κ → Set (GoodIndex κ)} (hanti : Antitone h) :
    (∃ (s : Finset κ) (F : Finset (Set κ)),
        (F : Set (Set κ)) ⊆ H ∧
        IsIndependentMod (G ⊓ Filter.principal (h s)ᶜ) (H \ (F : Set (Set κ)))) ∨
      (∃ g : Finset κ → Set (GoodIndex κ),
        (∀ s, g s ⊆ h s) ∧
        (∀ s₁ s₂, g (s₁ ∪ s₂) = g s₁ ∩ g s₂) ∧
        IsIndependentMod (G ⊓ Filter.generate (Set.range g)) (H \ {A_star})) := by
  classical
  by_cases hall : ∀ s : Finset κ, IsIndependentMod (G ⊓ Filter.principal (h s)) H
  · -- Step 1: When every `G ⊓ principal (h s)` preserves independence of `H`, encode finite subsets
    -- of `κ` through `ψ : κ ≃ Finset κ` and the reserved function `hausdorffFun κ A_star`.
    refine Or.inr ?_
    obtain ⟨ψ⟩ : Nonempty (κ ≃ Finset κ) :=
      Cardinal.eq.mp (Cardinal.mk_finset_of_infinite κ).symm
    let g : Finset κ → Set (GoodIndex κ) := fun s ↦
      {x : GoodIndex κ | s ⊆ ψ (hausdorffFun κ A_star x) ∧ x ∈ h (ψ (hausdorffFun κ A_star x))}
    have hg_mul : ∀ s₁ s₂, g (s₁ ∪ s₂) = g s₁ ∩ g s₂ := fun s₁ s₂ ↦ by
      ext x
      simp only [g, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.union_subset_iff]
      tauto
    have hg_anti : Antitone g := fun s₁ s₂ hs ↦ by
      rw [← Finset.union_eq_right.mpr hs, hg_mul]
      exact Set.inter_subset_left
    -- Step 2: Verify `g s ⊆ h s`, multiplicativity, and independence of `H \ {A_star}`.
    refine ⟨g, fun _ _ hx ↦ hanti hx.1 hx.2, hg_mul, fun D hD S hSH val ↦ ?_⟩
    obtain ⟨D₁, hD₁, D₂, hD₂, hsub⟩ := Filter.mem_inf_iff.mp hD
    obtain ⟨s₀, hg_sub_D₂⟩ := exists_subset_of_mem_generate_range hg_anti hD₂
    have hD₁_mem : D₁ ∩ h s₀ ∈ G ⊓ Filter.principal (h s₀) :=
      Filter.inter_mem (Filter.mem_inf_of_left hD₁)
        (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    have hS' : ((insert A_star S : Finset (Set κ)) : Set (Set κ)) ⊆ H := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hA_star (hSH.trans Set.sdiff_subset)
    let val' : Set κ → κ := fun A ↦ if A = A_star then ψ.symm s₀ else val A
    obtain ⟨x, hx, hfx⟩ := hall s₀ (D₁ ∩ h s₀) hD₁_mem (insert A_star S) hS' val'
    have hx_star : hausdorffFun κ A_star x = ψ.symm s₀ := by
      have hEq := hfx A_star (Finset.mem_insert_self A_star S)
      simpa only [val', ite_eq_left rfl] using hEq
    have hx_g : x ∈ g s₀ := by
      refine ⟨?_, ?_⟩
      · rw [hx_star, ψ.apply_symm_apply]
      · rw [hx_star, ψ.apply_symm_apply]
        exact hx.2
    refine ⟨x, hsub ▸ ⟨hx.1, hg_sub_D₂ hx_g⟩, fun A hAS ↦ ?_⟩
    have hAne : A ≠ A_star := (hSH hAS).2
    have hEq := hfx A (Finset.mem_insert_of_mem hAS)
    simpa only [val', ite_eq_right hAne] using hEq
  · push Not at hall
    obtain ⟨s, hs⟩ := hall
    rcases hGH.dichotomy (h s) with hok | ⟨F, hFH, hcompl⟩
    · exact (hs hok).elim
    · exact Or.inl ⟨s, F, hFH, hcompl⟩

private structure KunenState (κ : Type u) where
  filt : Filter (GoodIndex κ)
  family : Set (Set κ)

private lemma mk_antitoneFun_le (κ : Type u) [Infinite κ] :
    #{h : Finset κ → Set (GoodIndex κ) // Antitone h} ≤ (2 : Cardinal.{u}) ^ #κ := by
  calc
    #{h : Finset κ → Set (GoodIndex κ) // Antitone h}
        ≤ #(Finset κ → Set (GoodIndex κ)) := mk_subtype_le _
    _ = (#(Set (GoodIndex κ))) ^ #(Finset κ) := by
          rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = ((2 : Cardinal.{u}) ^ #(GoodIndex κ)) ^ #κ := by
          rw [mk_set, mk_finset_of_infinite]
    _ = ((2 : Cardinal.{u}) ^ #κ) ^ #κ := by rw [mk_goodIndex]
    _ = (2 : Cardinal.{u}) ^ (#κ * #κ) := (power_mul).symm
    _ = (2 : Cardinal.{u}) ^ #κ := by rw [mul_eq_self (aleph0_le_mk κ)]

private lemma exists_initial_independent (κ : Type u) [Infinite κ] :
    ∃ (G₀ : Filter (GoodIndex κ)) (D : ℕ → Set (GoodIndex κ)),
      (∀ n, D n ∈ G₀) ∧ (⋂ n, D n = ∅) ∧ IsIndependentMod G₀ (Set.univ \ {∅}) := by
  classical
  let e : ℕ ↪ κ := Infinite.natEmbedding κ
  let q : κ → ℕ := Function.invFun e
  have hqe : ∀ n : ℕ, q (e n) = n := Function.leftInverse_invFun e.injective
  let D : ℕ → Set (GoodIndex κ) := fun n ↦ {x : GoodIndex κ | n ≤ q (hausdorffFun κ ∅ x)}
  have hD_anti : Antitone D := fun _ _ hmn _ hx ↦ hmn.trans hx
  let G₀ : Filter (GoodIndex κ) := Filter.generate (Set.range D)
  refine ⟨G₀, D, fun n ↦ Filter.mem_generate_of_mem ⟨n, rfl⟩, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    exact Nat.not_succ_le_self _ (hall (q (hausdorffFun κ ∅ x) + 1))
  · intro E hE S hSH val
    obtain ⟨N, hDN_sub⟩ := exists_subset_of_mem_generate_range hD_anti hE
    let val' : Set κ → κ := fun A ↦ if A = ∅ then e N else val A
    obtain ⟨x, hx⟩ := exists_hausdorffFun_eq (insert ∅ S) val'
    have hx0 : hausdorffFun κ ∅ x = e N := by
      have hEq := hx ∅ (Finset.mem_insert_self ∅ S)
      simpa only [val', ite_eq_left rfl] using hEq
    have hxDN : x ∈ D N := by
      change N ≤ q (hausdorffFun κ ∅ x)
      rw [hx0, hqe N]
    refine ⟨x, hDN_sub hxDN, fun A hAS ↦ ?_⟩
    have hAne : A ≠ ∅ := (hSH hAS).2
    have hEq := hx A (Finset.mem_insert_of_mem hAS)
    simpa only [val', ite_eq_right hAne] using hEq

private lemma kunenStep_exists {κ : Type u} [Infinite κ] [DecidableEq κ]
    (st : KunenState κ) (h : Finset κ → Set (GoodIndex κ)) (hanti : Antitone h)
    (hind : IsIndependentMod st.filt st.family) (hne : st.family.Nonempty) :
    ∃ st' : KunenState κ,
      st'.filt ≤ st.filt ∧
      st'.family ⊆ st.family ∧
      (st.family \ st'.family).Finite ∧
      IsIndependentMod st'.filt st'.family ∧
      ((∃ s : Finset κ, (h s)ᶜ ∈ st'.filt) ∨
        (∃ g : Finset κ → Set (GoodIndex κ),
          (∀ s, g s ⊆ h s) ∧
          (∀ s₁ s₂, g (s₁ ∪ s₂) = g s₁ ∩ g s₂) ∧
          (∀ s, g s ∈ st'.filt))) := by
  obtain ⟨A_star, hA_star⟩ := hne
  rcases hind.one_step_refinement hA_star hanti with
    ⟨s, F, _, hind'⟩ | ⟨g, hg_sub, hg_mul, hind'⟩
  · refine ⟨⟨st.filt ⊓ Filter.principal (h s)ᶜ, st.family \ (F : Set (Set κ))⟩,
      inf_le_left, Set.sdiff_subset, ?_, hind',
      Or.inl ⟨s, Filter.mem_inf_of_right (Filter.mem_principal_self _)⟩⟩
    exact F.finite_toSet.subset fun _ ⟨h1, h2⟩ ↦ by_contra fun hnot ↦ h2 ⟨h1, hnot⟩
  · refine ⟨⟨st.filt ⊓ Filter.generate (Set.range g), st.family \ {A_star}⟩,
      inf_le_left, Set.sdiff_subset, ?_, hind',
      Or.inr ⟨g, hg_sub, hg_mul, fun s ↦
        Filter.mem_inf_of_right (Filter.mem_generate_of_mem ⟨s, rfl⟩)⟩⟩
    exact (Set.finite_singleton A_star).subset fun _ ⟨h1, h2⟩ ↦ by_contra fun hnot ↦ h2 ⟨h1, hnot⟩

private noncomputable def kunenStep {κ : Type u} [Infinite κ] [DecidableEq κ]
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h})
    (α : Ordinal.{u}) (st : KunenState κ) : KunenState κ :=
  @dite _ (IsIndependentMod st.filt st.family ∧ st.family.Nonempty) (Classical.propDecidable _)
    (fun hok ↦ Classical.choose (kunenStep_exists st (seq α).val (seq α).property hok.1 hok.2))
    (fun _ ↦ st)

private lemma kunenStep_eq {κ : Type u} [Infinite κ] [DecidableEq κ]
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h})
    (α : Ordinal.{u}) (st : KunenState κ)
    (hind : IsIndependentMod st.filt st.family) (hne : st.family.Nonempty) :
    kunenStep seq α st =
      Classical.choose (kunenStep_exists st (seq α).val (seq α).property hind hne) :=
  dite_eq_left (And.intro hind hne)

private lemma kunenStep_le {κ : Type u} [Infinite κ] [DecidableEq κ]
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h})
    (α : Ordinal.{u}) (st : KunenState κ) :
    (kunenStep seq α st).filt ≤ st.filt ∧ (kunenStep seq α st).family ⊆ st.family := by
  by_cases hok : IsIndependentMod st.filt st.family ∧ st.family.Nonempty
  · rw [kunenStep_eq seq α st hok.1 hok.2]
    have hspec := Classical.choose_spec (kunenStep_exists st (seq α).val
        (seq α).property hok.1 hok.2)
    exact ⟨hspec.1, hspec.2.1⟩
  · have hEq : kunenStep seq α st = st := dite_eq_right hok
    rw [hEq]
    exact ⟨le_rfl, subset_rfl⟩

private noncomputable def kunenStage {κ : Type u} [Infinite κ] [DecidableEq κ]
    (G₀ : Filter (GoodIndex κ))
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h})
    (α : Ordinal.{u}) : KunenState κ :=
  Ordinal.limitRecOn α ⟨G₀, Set.univ \ {∅}⟩ (fun β st ↦ kunenStep seq β st)
    (fun lam _ f ↦ ⟨⨅ β : Set.Iio lam, (f β.val β.property).filt, ⋂ β : Set.Iio lam,
        (f β.val β.property).family⟩)

private lemma kunenStage_zero {κ : Type u} [Infinite κ] [DecidableEq κ]
    (G₀ : Filter (GoodIndex κ))
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h}) :
    kunenStage G₀ seq 0 = ⟨G₀, Set.univ \ {∅}⟩ :=
  Ordinal.limitRecOn_zero _ _ _

private lemma kunenStage_add_one {κ : Type u} [Infinite κ] [DecidableEq κ]
    (G₀ : Filter (GoodIndex κ))
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h}) (α : Ordinal.{u}) :
    kunenStage G₀ seq (α + 1) = kunenStep seq α (kunenStage G₀ seq α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private lemma kunenStage_limit {κ : Type u} [Infinite κ] [DecidableEq κ]
    (G₀ : Filter (GoodIndex κ))
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h})
    {lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam) :
    kunenStage G₀ seq lam =
      ⟨⨅ β : Set.Iio lam, (kunenStage G₀ seq β.val).filt,
        ⋂ β : Set.Iio lam, (kunenStage G₀ seq β.val).family⟩ :=
  Ordinal.limitRecOn_limit lam _ _ _ hlam

private lemma kunenStage_mono {κ : Type u} [Infinite κ] [DecidableEq κ]
    (G₀ : Filter (GoodIndex κ))
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h}) :
    ∀ {α β : Ordinal.{u}}, β ≤ α →
      (kunenStage G₀ seq α).filt ≤ (kunenStage G₀ seq β).filt ∧
      (kunenStage G₀ seq α).family ⊆ (kunenStage G₀ seq β).family := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro β hβ
    obtain rfl : β = 0 := nonpos_iff_eq_zero.mp hβ
    exact ⟨le_rfl, subset_rfl⟩
  | add_one α ih =>
    intro β hβ
    rcases lt_or_eq_of_le hβ with hlt | rfl
    · have hle : β ≤ α := Order.le_of_lt_succ hlt
      rw [kunenStage_add_one]
      exact ⟨(kunenStep_le seq α _).1.trans (ih hle).1, (kunenStep_le seq α _).2.trans (ih hle).2⟩
    · exact ⟨le_rfl, subset_rfl⟩
  | limit lam hlam _ =>
    intro β hβ
    rcases lt_or_eq_of_le hβ with hlt | rfl
    · rw [kunenStage_limit G₀ seq hlam]
      exact ⟨iInf_le (fun γ : Set.Iio lam ↦ (kunenStage G₀ seq γ.val).filt) ⟨β, hlt⟩,
        Set.iInter_subset (fun γ : Set.Iio lam ↦ (kunenStage G₀ seq γ.val).family) ⟨β, hlt⟩⟩
    · exact ⟨le_rfl, subset_rfl⟩

private lemma kunenFamily_nonempty_of_bound {κ : Type u} [Infinite κ]
    {α : Ordinal.{u}} (hαo : α < ((2 : Cardinal.{u}) ^ #κ).ord)
    {H : Set (Set κ)} (hcard : #(Hᶜ : Set (Set κ)) ≤ max ℵ₀ α.card) : H.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hlt_pow : max ℵ₀ α.card < (2 : Cardinal.{u}) ^ #κ :=
    max_lt ((aleph0_le_mk κ).trans_lt (cantor #κ)) (Cardinal.lt_ord.mp hαo)
  have hcompl_eq : (Hᶜ : Set (Set κ)) = Set.univ := by simp [hemp]
  rw [hcompl_eq, mk_univ, mk_set] at hcard
  exact not_le_of_gt hlt_pow hcard

private lemma kunenStage_inv {κ : Type u} [Infinite κ] [DecidableEq κ]
    {G₀ : Filter (GoodIndex κ)} (hG₀_ind : IsIndependentMod G₀ (Set.univ \ {∅}))
    (seq : Ordinal.{u} → {h : Finset κ → Set (GoodIndex κ) // Antitone h}) :
    ∀ α ≤ ((2 : Cardinal.{u}) ^ #κ).ord,
      IsIndependentMod (kunenStage G₀ seq α).filt (kunenStage G₀ seq α).family ∧
        #((kunenStage G₀ seq α).familyᶜ : Set (Set κ)) ≤ max ℵ₀ α.card := by
  classical
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    -- Step 1: Base stage `α = 0` preserves initial independence and deletes only `∅`.
    intro _
    rw [kunenStage_zero]
    refine ⟨hG₀_ind, ?_⟩
    have hcompl : ((Set.univ \ {(∅ : Set κ)})ᶜ : Set (Set κ)) = {∅} := by
      rw [Set.compl_sdiff, Set.compl_univ, Set.union_empty]
    rw [hcompl, mk_singleton]
    exact le_trans one_le_aleph0 (le_max_left ℵ₀ _)
  | add_one α ih =>
    -- Step 2: Successor stage `α + 1` removes at most finitely many functions from `family`.
    intro hαo
    have hα_lt : α < ((2 : Cardinal.{u}) ^ #κ).ord := lt_of_lt_of_le (Order.lt_succ α) hαo
    obtain ⟨hind, hcard⟩ := ih hα_lt.le
    have hne : (kunenStage G₀ seq α).family.Nonempty := kunenFamily_nonempty_of_bound hα_lt hcard
    let hex := kunenStep_exists (kunenStage G₀ seq α) (seq α).val (seq α).property hind hne
    let st' : KunenState κ := Classical.choose hex
    have hspec := Classical.choose_spec hex
    rw [kunenStage_add_one, kunenStep_eq seq α _ hind hne]
    refine ⟨hspec.2.2.2.1, ?_⟩
    have hcompl_sub : (st'.familyᶜ : Set (Set κ)) ⊆
        (kunenStage G₀ seq α).familyᶜ ∪ ((kunenStage G₀ seq α).family \ st'.family) := fun A hA ↦
      if hA' : A ∈ (kunenStage G₀ seq α).family then Or.inr ⟨hA', hA⟩ else Or.inl hA'
    have hfin_le : #((kunenStage G₀ seq α).family \ st'.family : Set (Set κ)) ≤ ℵ₀ := by
      have : Finite ((kunenStage G₀ seq α).family \ st'.family : Set (Set κ)) :=
        hspec.2.2.1.to_subtype
      exact (mk_lt_aleph0 _).le
    calc
      #(st'.familyᶜ : Set (Set κ))
          ≤ #((kunenStage G₀ seq α).familyᶜ ∪
              ((kunenStage G₀ seq α).family \ st'.family) : Set (Set κ)) :=
            mk_le_mk_of_subset hcompl_sub
      _ ≤ #((kunenStage G₀ seq α).familyᶜ : Set (Set κ)) +
            #((kunenStage G₀ seq α).family \ st'.family : Set (Set κ)) := mk_union_le _ _
      _ ≤ max ℵ₀ α.card + ℵ₀ := add_le_add hcard hfin_le
      _ = max (max ℵ₀ α.card) ℵ₀ := add_eq_max (le_max_left ℵ₀ α.card)
      _ = max ℵ₀ α.card := max_eq_left (le_max_left ℵ₀ α.card)
      _ ≤ max ℵ₀ (α + 1).card := max_le_max_left ℵ₀ (Ordinal.card_le_card (Order.le_succ α))
  | limit lam hlam ih =>
    -- Step 3: Limit stage `lam` takes the directed filter infimum and intersection of families.
    intro hlamo
    rw [kunenStage_limit G₀ seq hlam]
    have hne_Iio : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.pos⟩⟩
    have hdir : Directed (· ≥ ·) (fun β : Set.Iio lam ↦ (kunenStage G₀ seq β.val).filt) :=
      fun β₁ β₂ ↦ ⟨⟨max β₁.val β₂.val, Set.mem_Iio.mpr (max_lt β₁.property β₂.property)⟩,
        (kunenStage_mono G₀ seq (le_max_left _ _)).1,
        (kunenStage_mono G₀ seq (le_max_right _ _)).1⟩
    refine ⟨?_, ?_⟩
    · intro E hE S hSH val
      obtain ⟨β, hEβ⟩ := (Filter.mem_iInf_of_directed hdir E).mp hE
      have hSβ : (S : Set (Set κ)) ⊆ (kunenStage G₀ seq β.val).family :=
        hSH.trans (Set.iInter_subset (fun γ : Set.Iio lam ↦ (kunenStage G₀ seq γ.val).family) β)
      exact (ih β.val β.property (β.property.le.trans hlamo)).1 E hEβ S hSβ val
    · have hcompl_eq : ((⋂ β : Set.Iio lam, (kunenStage G₀ seq β.val).family)ᶜ : Set (Set κ)) =
          ⋃ b : lam.ToType, ((kunenStage G₀ seq (Ordinal.ToType.toOrd b).val).familyᶜ :
            Set (Set κ)) := by
        ext A
        simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion, not_forall]
        exact ⟨fun ⟨β, hβ⟩ ↦ ⟨Ordinal.ToType.mk β, by
          simpa only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hβ⟩,
          fun ⟨b, hb⟩ ↦ ⟨Ordinal.ToType.toOrd b, hb⟩⟩
      change #((⋂ β : Set.Iio lam, (kunenStage G₀ seq β.val).family)ᶜ : Set (Set κ)) ≤ _
      rw [hcompl_eq]
      calc
        #(⋃ b : lam.ToType, ((kunenStage G₀ seq (Ordinal.ToType.toOrd b).val).familyᶜ :
            Set (Set κ)))
            ≤ Cardinal.sum fun b : lam.ToType ↦
                #((kunenStage G₀ seq (Ordinal.ToType.toOrd b).val).familyᶜ : Set (Set κ)) :=
              mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : lam.ToType ↦ max ℵ₀ lam.card := by
              refine Cardinal.sum_le_sum _ _ fun b ↦ ?_
              have hb_lt : (Ordinal.ToType.toOrd b).val < lam := (Ordinal.ToType.toOrd b).property
              exact (ih _ hb_lt (hb_lt.le.trans hlamo)).2.trans
                (max_le_max_left ℵ₀ (Ordinal.card_le_card hb_lt.le))
        _ = #lam.ToType * max ℵ₀ lam.card := sum_const' _ _
        _ = lam.card * max ℵ₀ lam.card := by rw [mk_toType]
        _ ≤ max ℵ₀ lam.card * max ℵ₀ lam.card := mul_le_mul_left (le_max_right ℵ₀ _) _
        _ = max ℵ₀ lam.card := mul_eq_self (le_max_left ℵ₀ _)

/-- **Kunen's Existence Theorem (on `GoodIndex κ`)**: for every infinite type $\kappa$, there
exists a countably incomplete $(\#\kappa)^+$-good ultrafilter on `GoodIndex κ`. -/
theorem exists_isCountablyIncomplete_isGood_goodIndex (κ : Type u) [Infinite κ] :
    ∃ U : Ultrafilter (GoodIndex κ),
      U.toFilter.IsCountablyIncomplete ∧ U.IsGood (Order.succ #κ) := by
  classical
  -- Step 1: Enumerate all antitone maps `Finset κ → Set (GoodIndex κ)` below `o = (2^#κ).ord`
  -- and extend the initial countably incomplete independent filter `G₀` through stage `o`.
  obtain ⟨G₀, D, hD_mem, hD_empty, hG₀_ind⟩ := exists_initial_independent κ
  let o : Ordinal.{u} := ((2 : Cardinal.{u}) ^ #κ).ord
  let Anti := {h : Finset κ → Set (GoodIndex κ) // Antitone h}
  have hAnti_ne : Nonempty Anti := ⟨⟨fun _ ↦ Set.univ, fun _ _ _ ↦ subset_rfl⟩⟩
  have hcard_Anti : #Anti ≤ #o.ToType := by rw [mk_toType, card_ord]; exact mk_antitoneFun_le κ
  obtain ⟨inj⟩ := (Cardinal.le_def _ _).mp hcard_Anti
  let enumToType : o.ToType → Anti := Function.invFun inj
  have henum_surj : Function.Surjective enumToType :=
    (Function.leftInverse_invFun inj.injective).surjective
  let seq : Ordinal.{u} → Anti := fun α ↦
    if hα : α < o then enumToType (Ordinal.ToType.mk ⟨α, hα⟩)
    else ⟨fun _ ↦ Set.univ, fun _ _ _ ↦ subset_rfl⟩
  have hseq_surj : ∀ f : Anti, ∃ α < o, seq α = f := fun f ↦ by
    obtain ⟨t, ht⟩ := henum_surj f
    let p : Set.Iio o := Ordinal.ToType.mk.symm t
    have hp : p.val < o := p.property
    refine ⟨p.val, hp, ?_⟩
    change (if hα : p.val < o then enumToType (Ordinal.ToType.mk ⟨p.val, hα⟩)
      else ⟨fun _ ↦ Set.univ, fun _ _ _ ↦ subset_rfl⟩) = f
    rw [dite_eq_left hp]
    exact (congrArg enumToType (Ordinal.ToType.mk.apply_symm_apply t)).trans ht
  have ho_ind : IsIndependentMod (kunenStage G₀ seq o).filt (kunenStage G₀ seq o).family :=
    (kunenStage_inv hG₀_ind seq o le_rfl).1
  have ho_neBot : ((kunenStage G₀ seq o).filt).NeBot := ho_ind.neBot
  let U : Ultrafilter (GoodIndex κ) := Ultrafilter.of (kunenStage G₀ seq o).filt
  have hU_le : (U : Filter (GoodIndex κ)) ≤ (kunenStage G₀ seq o).filt := Ultrafilter.of_le _
  -- Step 2: Verify countable incompleteness from `G₀ ≤ U` and `(#κ)⁺`-goodness from stage `β + 1`.
  refine ⟨U, ?_, ?_⟩
  · rw [isCountablyIncomplete_iff_exists_seq_iInter_eq_empty]
    refine ⟨D, fun n ↦ hU_le ((kunenStage_mono G₀ seq zero_le).1 ?_), hD_empty⟩
    rw [kunenStage_zero]
    exact hD_mem n
  · intro α _ hα h hanti hmem
    obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp (Order.lt_succ_iff.mp hα)
    let h' : Finset κ → Set (GoodIndex κ) := fun K ↦ h (K.preimage ι ι.injective.injOn)
    have h'_anti : Antitone h' := fun _ _ hK ↦
      hanti fun _ ha ↦ Finset.mem_preimage.mpr (hK (Finset.mem_preimage.mp ha))
    obtain ⟨β, hβo, hβeq⟩ := hseq_surj ⟨h', h'_anti⟩
    obtain ⟨hindβ, hcardβ⟩ := kunenStage_inv hG₀_ind seq β hβo.le
    have hneβ : (kunenStage G₀ seq β).family.Nonempty := kunenFamily_nonempty_of_bound hβo hcardβ
    let hexβ := kunenStep_exists (kunenStage G₀ seq β) (seq β).val (seq β).property hindβ hneβ
    have hspec := Classical.choose_spec hexβ
    have hstep_eq : kunenStage G₀ seq (β + 1) = Classical.choose hexβ := by
      rw [kunenStage_add_one, kunenStep_eq seq β _ hindβ hneβ]
    have hU_le_β : (U : Filter (GoodIndex κ)) ≤ (kunenStage G₀ seq (β + 1)).filt :=
      hU_le.trans (kunenStage_mono G₀ seq (Order.succ_le_of_lt hβo)).1
    rcases hspec.2.2.2.2 with ⟨s, hsc⟩ | ⟨g', hg'_sub, hg'_mul, hg'_mem⟩
    · rw [← hstep_eq] at hsc
      rw [hβeq] at hsc
      exact (U.compl_mem_iff_notMem.mp (hU_le_β hsc) (hmem _)).elim
    · rw [hβeq] at hg'_sub
      refine ⟨fun F ↦ g' (F.map ι), fun F ↦ ?_, fun F₁ F₂ ↦ ?_, fun F ↦ ?_⟩
      · have hpre : (F.map ι).preimage ι ι.injective.injOn = F := by ext a; simp
        simpa only [h', hpre] using hg'_sub (F.map ι)
      · change g' ((F₁ ∪ F₂).map ι) = g' (F₁.map ι) ∩ g' (F₂.map ι)
        rw [Finset.map_union, hg'_mul]
      · rw [← hstep_eq] at hg'_mem
        exact hU_le_β (hg'_mem (F.map ι))

/-- **Kunen's Existence Theorem**: for every infinite type $\kappa$, there exist an index type
$I$ in the same universe and a countably incomplete $(\#\kappa)^+$-good ultrafilter
$\mathcal{U}$ on $I$. -/
theorem exists_isCountablyIncomplete_isGood {κ : Type u} [Infinite κ] :
    ∃ (I : Type u) (U : Ultrafilter I),
      U.toFilter.IsCountablyIncomplete ∧ U.IsGood (Order.succ #κ) :=
  let ⟨U, hinc, hgood⟩ := exists_isCountablyIncomplete_isGood_goodIndex κ
  ⟨GoodIndex κ, U, hinc, hgood⟩

end Ultrafilter

end KunenExistence

/-! ### 3. Chang--Keisler saturation and canonical $\omega$-saturating ultrafilters -/

section GoodUltrafilterSaturation

universe u v w u₁ u₂

namespace Ultrafilter

open Filter Cardinal FirstOrder FirstOrder.Language

private lemma mem_of_multiplicative {I : Type u} {γ : Type u} [DecidableEq γ]
    {g : Finset γ → Set I} (hg_mul : ∀ F₁ F₂, g (F₁ ∪ F₂) = g F₁ ∩ g F₂) {K : Finset γ}
    (hKne : K.Nonempty) {i : I} (hi : ∀ c ∈ K, i ∈ g {c}) : i ∈ g K := by
  induction K using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hKne).elim
  | insert c s hcs ih =>
    by_cases hs : s.Nonempty
    · rw [← Finset.singleton_union, hg_mul]
      exact ⟨hi c (Finset.mem_insert_self c s),
        ih hs (fun d hd ↦ hi d (Finset.mem_insert_of_mem hd))⟩
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      exact hi c (Finset.mem_insert_self c ∅)

/-- **Chang--Keisler Saturation Theorem (internal directed saturation)**: if $\mathcal{U}$ is a
countably incomplete $(\#\gamma)^+$-good ultrafilter on $I$, then the ultraproduct over
$\mathcal{U}$ is directed-saturated for $(\gamma, \alpha)$ for any carrier $\alpha$. -/
theorem IsGood.isDirectedSaturated {I : Type u} {U : Ultrafilter I}
    (hinc : U.toFilter.IsCountablyIncomplete) {γ : Type u}
    (hgood : U.IsGood (Order.succ #γ)) (α : Type v) :
    IsDirectedSaturated U γ α := by
  classical
  -- Step 1: Extract a decreasing witnessing sequence `D` in `U` with empty intersection and let
  -- `N i` be the first index with `i ∉ D (N i)`; build the antitone map `h` into `U`.
  obtain ⟨D, hDanti, hDmem, hDempty⟩ :=
    isCountablyIncomplete_iff_exists_antitone_seq.mp hinc
  have hnot : ∀ i : I, ∃ n : ℕ, i ∉ D n := fun i ↦ by
    by_contra hall
    push Not at hall
    exact hDempty.subset (Set.mem_iInter.mpr hall)
  let N : I → ℕ := fun i ↦ Nat.find (hnot i)
  intro A hA
  obtain ⟨x₀, -⟩ := hA ∅
  obtain ⟨f₀⟩ : Nonempty (I → α) := Germ.inductionOn x₀ fun f ↦ ⟨f⟩
  obtain ⟨i₀, -⟩ := U.nonempty_of_mem univ_mem
  have : Nonempty α := ⟨f₀ i₀⟩
  let S : γ → I → Set α := fun c ↦ Quotient.out (A c)
  have hS_eq : ∀ c, (Germ.ofFun (S c) : InternalSet U α) = A c := fun c ↦ Quotient.out_eq (A c)
  let h : Finset γ → Set I := fun F ↦ D F.card ∩ {i : I | (⋂ c ∈ F, S c i).Nonempty}
  have hh_anti : Antitone h := by
    intro F₁ F₂ hF i ⟨hiD, hiS⟩
    refine ⟨hDanti (Finset.card_le_card hF) hiD, ?_⟩
    obtain ⟨a, ha⟩ := hiS
    exact ⟨a, Set.mem_iInter₂.mpr fun c hc ↦ Set.mem_iInter₂.mp ha c (hF hc)⟩
  have hh_mem : ∀ F : Finset γ, h F ∈ (U : Filter I) := by
    intro F
    obtain ⟨xF, hxF⟩ := hA F
    obtain ⟨t, rfl⟩ : ∃ t : I → α, (Germ.ofFun t : Germ U.toFilter α) = xF :=
      Germ.inductionOn xF fun t ↦ ⟨t, rfl⟩
    have ht : ⋂ c ∈ F, {i : I | t i ∈ S c i} ∈ (U : Filter I) :=
      (Filter.biInter_finset_mem F).mpr fun c hc ↦ by
        have hmem := hxF c hc
        rw [← hS_eq c] at hmem
        exact internalMem_coe.mp hmem
    refine Filter.inter_mem (hDmem F.card) (Filter.mem_of_superset ht fun i hi ↦ ?_)
    exact ⟨t i, Set.mem_iInter₂.mpr fun c hc ↦ Set.mem_iInter₂.mp hi c hc⟩
  -- Step 2: Apply `(#γ)⁺`-goodness to obtain a multiplicative refinement `g ≤ h` and prove that
  -- at every `i : I` only finitely many indices `c : γ` satisfy `i ∈ g {c}`.
  obtain ⟨g, hg_sub, hg_mul, hg_mem⟩ := hgood γ (Order.lt_succ #γ) h hh_anti hh_mem
  have hfin : ∀ i : I, ({c : γ | i ∈ g {c}}).Finite := by
    intro i
    by_contra hinf
    obtain ⟨K, hKsub, hKcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N i + 1)
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    have hiK : i ∈ g K := mem_of_multiplicative hg_mul hKne fun c hc ↦ hKsub hc
    have hiD : i ∈ D (N i + 1) := by
      rw [← hKcard]
      exact (hg_sub K hiK).1
    exact Nat.find_spec (hnot i) (hDanti (Nat.le_succ (N i)) hiD)
  -- Step 3: Select `f i ∈ ⋂ c ∈ Fset i, S c i` for each `i`, realizing every `A c`.
  let Fset : I → Finset γ := fun i ↦ (hfin i).toFinset
  have hch : ∀ i : I, ∃ a : α, ∀ c ∈ Fset i, a ∈ S c i := by
    intro i
    by_cases hne : (Fset i).Nonempty
    · have hiF : i ∈ g (Fset i) :=
        mem_of_multiplicative hg_mul hne fun c hc ↦ (hfin i).mem_toFinset.mp hc
      obtain ⟨a, ha⟩ := (hg_sub (Fset i) hiF).2
      exact ⟨a, fun c hc ↦ Set.mem_iInter₂.mp ha c hc⟩
    · exact ⟨Classical.arbitrary α, fun c hc ↦ (hne ⟨c, hc⟩).elim⟩
  choose f hf using hch
  refine ⟨Germ.ofFun f, fun c ↦ ?_⟩
  rw [← hS_eq c, internalMem_coe]
  exact Filter.mem_of_superset (hg_mem {c}) fun i hi ↦ hf i c ((hfin i).mem_toFinset.mpr hi)

/-- **Chang--Keisler Saturation Theorem (internal $\kappa$-saturation)**: if $\mathcal{U}$ is a
countably incomplete $\kappa$-good ultrafilter on $I$, then the ultraproduct over $\mathcal{U}$
is internally $\kappa$-saturated on any carrier $\alpha$. -/
theorem IsGood.isKappaSaturated {I : Type u} {U : Ultrafilter I}
    (hinc : U.toFilter.IsCountablyIncomplete) {κ : Cardinal.{u}}
    (hgood : U.IsGood κ) (α : Type v) :
    IsKappaSaturated U κ α :=
  fun _ hδ ↦ (hgood.mono (Order.succ_le_of_lt hδ)).isDirectedSaturated hinc α

/-- Universe-lifted internal saturation: if $\mathcal{U}$ is a countably incomplete $\kappa$-good
ultrafilter on $I$, then the ultraproduct over $\mathcal{U}$ is internally
$(\mathrm{lift}\,\kappa)$-saturated on any carrier $\alpha$ across any index universe. -/
theorem IsGood.isKappaSaturated_lift {I : Type u} {U : Ultrafilter I}
    (hinc : U.toFilter.IsCountablyIncomplete) {κ : Cardinal.{u}}
    (hgood : U.IsGood κ) (α : Type v) :
    IsKappaSaturated U (Cardinal.lift.{w} κ) α := by
  intro δ hδ
  obtain ⟨c, hc, hlift⟩ := Cardinal.lt_lift_iff.mp hδ
  have hmk : #(ULift.{w} c.out) = #δ := by
    rw [mk_uLift, mk_out, hlift]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  have he : Function.Surjective (fun x : c.out ↦ e (ULift.up x)) := fun d ↦
    ⟨(e.symm d).down, e.apply_symm_apply d⟩
  exact (hgood.isKappaSaturated hinc α c.out (by rw [mk_out]; exact hc)).of_surjective he

/-- **Chang--Keisler Saturation Theorem (first-order ultrapowers)**: if $\mathcal{U}$ is a
countably incomplete $\kappa$-good ultrafilter on $I$ with $\aleph_0 < \kappa$ and
$\#L < \kappa$ (after universe lifting), then for every $L$-structure $M$ in any universe, the
ultrapower $M^{\mathcal{U}}$ is $(\mathrm{lift}\,\kappa)$-saturated. -/
theorem IsGood.isLambdaSaturated_ultrapower {L : Language.{u₁, u₂}} {M : Type v} [L.Structure M]
    {I : Type u} {U : Ultrafilter I} (hinc : U.toFilter.IsCountablyIncomplete)
    {κ : Cardinal.{u}} (hgood : U.IsGood κ)
    (hκ_inf : ℵ₀ < κ) (hL : Cardinal.lift.{max u v} L.card < Cardinal.lift.{max u₁ u₂ v} κ) :
    L.IsLambdaSaturated (Ultrapower U M) (Cardinal.lift.{v} κ) := by
  refine isLambdaSaturated_ultrapower_of_isKappaSaturated
    (hgood.isKappaSaturated_lift.{u, v, max u₁ u₂ v} hinc M) fun J hJ ↦ ?_
  have hκ_lift_inf : (ℵ₀ : Cardinal.{max u₁ u₂ u v}) < Cardinal.lift.{max u₁ u₂ v} κ := by
    have h1 : Cardinal.lift.{max u₁ u₂ v} (ℵ₀ : Cardinal.{u}) < Cardinal.lift.{max u₁ u₂ v} κ :=
      lift_lt.mpr hκ_inf
    simpa only [lift_aleph0] using h1
  have hJ_lt : Cardinal.lift.{max u₁ u₂} #J < Cardinal.lift.{max u₁ u₂ v} κ := by
    have h1 : Cardinal.lift.{max u₁ u₂} #J < Cardinal.lift.{max u₁ u₂} (Cardinal.lift.{v} κ) :=
      lift_lt.mpr hJ
    simpa only [lift_lift] using h1
  have hJ1_lt : Cardinal.lift.{max u₁ u₂} #(J ⊕ Unit) < Cardinal.lift.{max u₁ u₂ v} κ := by
    simp only [mk_sum, mk_punit, lift_add, lift_one, lift_id']
    exact add_lt_of_lt hκ_lift_inf.le hJ_lt (one_lt_aleph0.trans hκ_lift_inf)
  have hform_le : #(L.Formula (J ⊕ Unit)) ≤ #(Σ n, L.BoundedFormula (J ⊕ Unit) n) :=
    mk_le_of_injective (f := fun φ : L.Formula (J ⊕ Unit) ↦ (⟨0, φ⟩ : Σ n, _))
      (sigma_mk_injective (i := 0))
  have hbound : #(Σ n, L.BoundedFormula (J ⊕ Unit) n) ≤
      max ℵ₀ (Cardinal.lift.{max u₁ u₂} #(J ⊕ Unit) + Cardinal.lift.{max u v} L.card) :=
    BoundedFormula.card_le
  exact (hform_le.trans hbound).trans_lt
    (max_lt hκ_lift_inf (add_lt_of_lt hκ_lift_inf.le hJ1_lt hL))

/-- If $\mathcal{U}$ is a countably incomplete $\kappa$-good ultrafilter with $\aleph_0 < \kappa$
and $\#L < \kappa$, then every ultrapower $M^{\mathcal{U}}$ is $\omega$-saturated. -/
theorem IsGood.isOmegaSaturated_ultrapower {L : Language.{u₁, u₂}} {M : Type v} [L.Structure M]
    {I : Type u} {U : Ultrafilter I} (hinc : U.toFilter.IsCountablyIncomplete)
    {κ : Cardinal.{u}} (hgood : U.IsGood κ)
    (hκ_inf : ℵ₀ < κ) (hL : Cardinal.lift.{max u v} L.card < Cardinal.lift.{max u₁ u₂ v} κ) :
    L.IsOmegaSaturated (Ultrapower U M) := by
  rw [isOmegaSaturated_iff_isLambdaSaturated_aleph0]
  have hle : (ℵ₀ : Cardinal.{max u v}) ≤ Cardinal.lift.{v} κ := by
    have h1 : Cardinal.lift.{v} (ℵ₀ : Cardinal.{u}) ≤ Cardinal.lift.{v} κ := lift_le.mpr hκ_inf.le
    simpa only [lift_aleph0] using h1
  exact (hgood.isLambdaSaturated_ultrapower hinc hκ_inf hL).mono hle

end Ultrafilter

namespace FirstOrder.Language

open Filter Cardinal Ultrafilter

/-- The canonical index type `GoodIndex (L.Symbols ⊕ ULift ℕ)` supporting an $\omega$-saturating
good ultrafilter for an arbitrary (possibly uncountable) first-order language $L$. -/
@[expose] def omegaSaturatingIndex (L : Language.{u₁, u₂}) : Type (max u₁ u₂) :=
  GoodIndex (L.Symbols ⊕ ULift.{max u₁ u₂} ℕ)

/-- Definitional equality for `FirstOrder.Language.omegaSaturatingIndex`. -/
lemma omegaSaturatingIndex_def (L : Language.{u₁, u₂}) :
    L.omegaSaturatingIndex = GoodIndex (L.Symbols ⊕ ULift.{max u₁ u₂} ℕ) :=
  rfl

/-- `L.omegaSaturatingIndex` is infinite for every first-order language $L$. -/
instance instInfiniteOmegaSaturatingIndex (L : Language.{u₁, u₂}) :
    Infinite L.omegaSaturatingIndex :=
  instInfiniteGoodIndex _

/-- A canonical countably incomplete $(\#(L.\mathrm{Symbols} \oplus \mathbb{N}))^+$-good
ultrafilter on `L.omegaSaturatingIndex` for an arbitrary first-order language $L$. -/
@[expose] noncomputable def omegaSaturatingUltrafilter (L : Language.{u₁, u₂}) :
    Ultrafilter L.omegaSaturatingIndex :=
  Classical.choose
    (exists_isCountablyIncomplete_isGood_goodIndex (L.Symbols ⊕ ULift.{max u₁ u₂} ℕ))

/-- `L.omegaSaturatingUltrafilter` is countably incomplete. -/
theorem isCountablyIncomplete_omegaSaturatingUltrafilter (L : Language.{u₁, u₂}) :
    (L.omegaSaturatingUltrafilter : Filter L.omegaSaturatingIndex).IsCountablyIncomplete :=
  (Classical.choose_spec
    (exists_isCountablyIncomplete_isGood_goodIndex (L.Symbols ⊕ ULift.{max u₁ u₂} ℕ))).1

/-- `L.omegaSaturatingUltrafilter` is $(\#(L.\mathrm{Symbols} \oplus \mathbb{N}))^+$-good. -/
theorem isGood_omegaSaturatingUltrafilter (L : Language.{u₁, u₂}) :
    L.omegaSaturatingUltrafilter.IsGood (Order.succ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ)) :=
  (Classical.choose_spec
    (exists_isCountablyIncomplete_isGood_goodIndex (L.Symbols ⊕ ULift.{max u₁ u₂} ℕ))).2

private lemma aleph0_le_mk_symbols_sum_ulift_nat (L : Language.{u₁, u₂}) :
    (ℵ₀ : Cardinal.{max u₁ u₂}) ≤ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ) := by
  have h1 : #(ULift.{max u₁ u₂} ℕ) ≤ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ) :=
    mk_le_of_injective Sum.inr_injective
  simpa only [mk_uLift, mk_nat, lift_aleph0] using h1

/-- For any first-order language $L$ (possibly uncountable) and any $L$-structure $M$ in any
universe, the ultrapower of $M$ along `L.omegaSaturatingUltrafilter` is
$(\mathrm{lift}\,(\#(L.\mathrm{Symbols} \oplus \mathbb{N}))^+)$-saturated. -/
theorem isLambdaSaturated_ultrapower_omegaSaturatingUltrafilter_succ
    (L : Language.{u₁, u₂}) (M : Type v) [L.Structure M] :
    L.IsLambdaSaturated (Ultrapower L.omegaSaturatingUltrafilter M)
      (Cardinal.lift.{v} (Order.succ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ))) := by
  have hκ_inf : (ℵ₀ : Cardinal.{max u₁ u₂}) < Order.succ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ) :=
    (aleph0_le_mk_symbols_sum_ulift_nat L).trans_lt (Order.lt_succ _)
  have hL_lt : Cardinal.lift.{max (max u₁ u₂) v} L.card <
      Cardinal.lift.{max u₁ u₂ v} (Order.succ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ)) :=
    lift_lt.mpr ((mk_le_of_injective Sum.inl_injective).trans_lt (Order.lt_succ _))
  exact (isGood_omegaSaturatingUltrafilter L).isLambdaSaturated_ultrapower
    (isCountablyIncomplete_omegaSaturatingUltrafilter L) hκ_inf hL_lt

/-- **Arbitrary-Language $\aleph_0$-Saturation**: for any first-order language $L$ (with no
countability hypothesis) and any $L$-structure $M$ in any universe, the ultrapower of $M$ along
`L.omegaSaturatingUltrafilter` is $\aleph_0$-saturated. -/
theorem isLambdaSaturated_ultrapower_omegaSaturatingUltrafilter
    (L : Language.{u₁, u₂}) (M : Type v) [L.Structure M] :
    L.IsLambdaSaturated (Ultrapower L.omegaSaturatingUltrafilter M) ℵ₀ := by
  have hle : (ℵ₀ : Cardinal.{max u₁ u₂ v}) ≤
      Cardinal.lift.{v, max u₁ u₂} (Order.succ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ)) := by
    have h1 : (ℵ₀ : Cardinal.{max u₁ u₂}) ≤ Order.succ #(L.Symbols ⊕ ULift.{max u₁ u₂} ℕ) :=
      (aleph0_le_mk_symbols_sum_ulift_nat L).trans (Order.le_succ _)
    simpa only [lift_aleph0] using (lift_le.{v, max u₁ u₂}).mpr h1
  exact (isLambdaSaturated_ultrapower_omegaSaturatingUltrafilter_succ L M).mono hle

/-- **Arbitrary-Language $\omega$-Saturation**: for any first-order language $L$ (with no
countability hypothesis) and any $L$-structure $M$ in any universe, the ultrapower of $M$ along
`L.omegaSaturatingUltrafilter` is $\omega$-saturated. -/
theorem isOmegaSaturated_ultrapower_omegaSaturatingUltrafilter
    (L : Language.{u₁, u₂}) (M : Type v) [L.Structure M] :
    L.IsOmegaSaturated (Ultrapower L.omegaSaturatingUltrafilter M) :=
  isOmegaSaturated_iff_isLambdaSaturated_aleph0.mpr
    (isLambdaSaturated_ultrapower_omegaSaturatingUltrafilter L M)

end FirstOrder.Language

end GoodUltrafilterSaturation

/-! ### 4. Separation and sharpness witnesses -/

section GoodUltrafilterWitnesses

universe u

namespace Ultrafilter

open Filter Cardinal FirstOrder FirstOrder.Language

/-- No ultrafilter $\mathcal{U}$ on $I$ is directed-saturated for $(\mathbb{N}^I / \mathcal{U},
\mathbb{N})$, via diagonalization against all germs in $\mathbb{N}^I / \mathcal{U}$. -/
theorem not_isDirectedSaturated_germ_nat {I : Type u} (U : Ultrafilter I) :
    ¬ IsDirectedSaturated U (Germ U.toFilter ℕ) ℕ := by
  intro hsat
  let rep : Germ U.toFilter ℕ → I → ℕ := fun c ↦ Quotient.out c
  have hrep : ∀ c, (Germ.ofFun (rep c) : Germ U.toFilter ℕ) = c := fun c ↦ Quotient.out_eq c
  let A : Germ U.toFilter ℕ → InternalSet U ℕ := fun c ↦
    Germ.ofFun fun i ↦ ({rep c i}ᶜ : Set ℕ)
  have hFIP : HasInternalFIP U A := by
    intro F
    refine ⟨Germ.ofFun fun i ↦ (F.sup fun c ↦ rep c i) + 1, fun c hc ↦ ?_⟩
    rw [internalMem_coe]
    refine Filter.Eventually.of_forall fun i ↦ ?_
    change (F.sup fun d ↦ rep d i) + 1 ≠ rep c i
    exact Nat.ne_of_gt (Nat.lt_succ_of_le (Finset.le_sup (f := fun d ↦ rep d i) hc))
  obtain ⟨x, hx⟩ := hsat A hFIP
  have hxx : InternalMem U (Germ.ofFun (rep x)) (A x) := by
    rw [hrep x]
    exact hx x
  rw [internalMem_coe] at hxx
  have hempty : (∅ : Set I) ∈ (U : Filter I) :=
    Filter.mem_of_superset hxx fun _ hi ↦ hi rfl
  exact U.empty_notMem hempty

/-- No countably incomplete ultrafilter $\mathcal{U}$ on $I$ is $(\#(I \to \mathbb{N}))^+$-good. -/
theorem not_isGood_of_isCountablyIncomplete {I : Type u} {U : Ultrafilter I}
    (hinc : U.toFilter.IsCountablyIncomplete) :
    ¬ U.IsGood (Order.succ #(I → ℕ)) := by
  intro hgood
  have hle : #(Germ U.toFilter ℕ) ≤ #(I → ℕ) :=
    mk_le_of_surjective (f := (Germ.ofFun : (I → ℕ) → Germ U.toFilter ℕ)) fun x ↦
      Germ.inductionOn x fun f ↦ ⟨f, rfl⟩
  exact not_isDirectedSaturated_germ_nat U
    ((hgood.mono (Order.succ_le_succ hle)).isDirectedSaturated hinc ℕ)

/-- `Filter.hyperfilter ℕ` is not $(\#(\mathbb{N} \to \mathbb{N}))^+$-good. -/
theorem not_isGood_hyperfilter_nat :
    ¬ (hyperfilter ℕ).IsGood (Order.succ #(ℕ → ℕ)) :=
  not_isGood_of_isCountablyIncomplete
    (isCountablyIncomplete_of_le_cofinite hyperfilter_le_cofinite)

/-- Non-vacuity witness: there exists a countably incomplete ultrafilter on a nontrivial index
type that is $(\#\mathcal{P}(\mathbb{N}))^+$-good (strictly beyond automatic
$\aleph_1$-goodness). -/
theorem exists_nontrivial_isGood :
    ∃ (I : Type) (_ : Nontrivial I) (U : Ultrafilter I),
      U.toFilter.IsCountablyIncomplete ∧ U.IsGood (Order.succ #(Set ℕ)) :=
  let ⟨U, hinc, hgood⟩ := exists_isCountablyIncomplete_isGood_goodIndex (Set ℕ)
  ⟨GoodIndex (Set ℕ), inferInstance, U, hinc, hgood⟩

/-- Non-tautology witness: there exists a nontrivial index type, an ultrafilter on it, and a
cardinal $\kappa$ for which the ultrafilter is not $\kappa$-good. -/
theorem exists_nontrivial_not_isGood :
    ∃ (I : Type) (_ : Nontrivial I) (U : Ultrafilter I) (κ : Cardinal.{0}), ¬ U.IsGood κ :=
  ⟨ℕ, inferInstance, hyperfilter ℕ, Order.succ #(ℕ → ℕ), not_isGood_hyperfilter_nat⟩

/-- Sharpness of countable incompleteness in the Chang--Keisler saturation theorem: `pure 0` is
$\kappa$-good for every cardinal $\kappa$, yet $\mathbb{N}^{\mathrm{pure}(0)}$ over
`Language.constantsOn ℕ` is not $\omega$-saturated. -/
theorem exists_isGood_not_isOmegaSaturated_ultrapower :
    ∃ (I : Type) (U : Ultrafilter I),
      (∀ κ : Cardinal.{0}, U.IsGood κ) ∧
        ¬ (Language.constantsOn ℕ).IsOmegaSaturated (Ultrapower U ℕ) :=
  ⟨ℕ, pure 0, isGood_pure 0, not_isOmegaSaturated_ultrapower_pure_constantsOn_nat⟩

end Ultrafilter

namespace FirstOrder.Language

open Cardinal

/-- Concrete uncountable-language witness: over the uncountable constant language
`Language.constantsOn (Set ℕ)`, the ultrapower of `Set ℕ` along its canonical $\omega$-saturating
ultrafilter is $\omega$-saturated. -/
theorem isOmegaSaturated_ultrapower_constantsOn_set_nat :
    (Language.constantsOn (Set ℕ)).IsOmegaSaturated
      (Ultrapower (Language.constantsOn (Set ℕ)).omegaSaturatingUltrafilter (Set ℕ)) :=
  isOmegaSaturated_ultrapower_omegaSaturatingUltrafilter (Language.constantsOn (Set ℕ)) (Set ℕ)

/-- Concrete uncountable-language separation witness: there exist a first-order language $L$ of
uncountable cardinality ($\aleph_0 < \#L$), an $L$-structure $M$ that is not $\omega$-saturated,
and an ultrafilter $\mathcal{U}$ such that the ultrapower $M^{\mathcal{U}}$ is
$\omega$-saturated. -/
theorem exists_uncountable_isOmegaSaturated_ultrapower :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M)
      (I : Type) (U : Ultrafilter I),
      ℵ₀ < L.card ∧ ¬ L.IsOmegaSaturated M ∧ L.IsOmegaSaturated (Ultrapower U M) := by
  refine ⟨Language.constantsOn (Set ℕ), Set ℕ, inferInstance,
    (Language.constantsOn (Set ℕ)).omegaSaturatingIndex,
    (Language.constantsOn (Set ℕ)).omegaSaturatingUltrafilter, ?_,
    not_isOmegaSaturated_constantsOn_of_infinite,
    isOmegaSaturated_ultrapower_constantsOn_set_nat⟩
  rw [card_constantsOn, mk_set, mk_nat]
  exact cantor ℵ₀

end FirstOrder.Language

end GoodUltrafilterWitnesses
