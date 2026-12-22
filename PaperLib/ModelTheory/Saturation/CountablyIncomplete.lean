module

public import PaperLib.ModelTheory.Saturation.NonstandardExtension

import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
import Mathlib.Order.Filter.Ultrafilter.Basic
import TauCeti.Data.Set.Lattice

/-!
# Countably Incomplete Ultrafilters, Ultraproduct Saturation, and Classical $\omega$-Saturation

This module formalizes countably incomplete filters and ultrafilters, extends internal
$\aleph_1$-saturation from cofinite ultrafilters on $\mathbb{N}$ to arbitrary countably incomplete
ultrafilters on any index type, proves the Chang–Keisler saturation theorem ($\aleph_1$- and
$\aleph_0$-saturation) for countably incomplete ultraproducts and ultrapowers over countable
languages, and bridges `FirstOrder.Language.IsLambdaSaturated` at $\aleph_0$ to the classical
expanded-model definition of $\omega$-saturation (`FirstOrder.Language.IsOmegaSaturated`).

## Main declarations

- `Filter.IsCountablyIncomplete`, `Filter.isCountablyIncomplete_def`,
  `Filter.isCountablyIncomplete_iff`, `Filter.not_isCountablyIncomplete_pure`,
  `Filter.IsCountablyIncomplete.neBot`: countable incompleteness of filters and failure on
  principal filters.
- `Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty`,
  `Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq`,
  `Ultrafilter.isCountablyIncomplete_of_le_cofinite`,
  `Ultrafilter.exists_isCountablyIncomplete_nat`,
  `Ultrafilter.exists_nontrivial_isCountablyIncomplete`,
  `Ultrafilter.exists_nontrivial_not_isCountablyIncomplete`: sequential and decreasing-chain
  characterizations of countably incomplete ultrafilters, cofinite ultrafilters on countable
  types, and positive/negative witnesses.
- `Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem`,
  `Ultrafilter.IsCountablyIncomplete.isDirectedSaturated_nat`,
  `Ultrafilter.IsCountablyIncomplete.isKappaSaturated_aleph_one`: dependent diagonal choice and
  internal $\aleph_1$-saturation for arbitrary countably incomplete ultrafilters.
- `FirstOrder.Language.Ultraproduct.realize_formula_sumElim_iff`,
  `FirstOrder.Language.Ultraproduct.isLambdaSaturated_aleph_one_of_isCountablyIncomplete`,
  `FirstOrder.Language.Ultraproduct.isLambdaSaturated_aleph0_of_isCountablyIncomplete`,
  `Ultrafilter.isLambdaSaturated_ultrapower_aleph_one_of_isCountablyIncomplete`,
  `Ultrafilter.isLambdaSaturated_ultrapower_aleph0_of_isCountablyIncomplete`: Chang–Keisler
  $\aleph_1$- and $\aleph_0$-saturation of countably incomplete ultraproducts and ultrapowers over
  languages with countably many symbols.
- `FirstOrder.Language.IsOmegaSaturated`, `FirstOrder.Language.isOmegaSaturated_def`,
  `FirstOrder.Language.isOmegaSaturated_iff`,
  `FirstOrder.Language.isOmegaSaturated_iff_isLambdaSaturated_aleph0`,
  `FirstOrder.Language.Equiv.isOmegaSaturated_iff`,
  `FirstOrder.Language.IsOmegaSaturated.of_finite`,
  `FirstOrder.Language.Ultraproduct.isOmegaSaturated_of_isCountablyIncomplete`,
  `Ultrafilter.isOmegaSaturated_ultrapower_of_isCountablyIncomplete`: classical $\omega$-saturation
  via finite parameter expansions and its exact equivalence with $\aleph_0$-saturation.
- `Ultrafilter.isOmegaSaturated_ultrapower_constantsOn_nat`,
  `FirstOrder.Language.exists_nontrivial_isOmegaSaturated`,
  `FirstOrder.Language.not_isOmegaSaturated_constantsOn_of_infinite`,
  `FirstOrder.Language.not_isOmegaSaturated_constantsOn_nat`,
  `FirstOrder.Language.exists_nontrivial_not_isOmegaSaturated`,
  `Ultrafilter.not_isOmegaSaturated_ultrapower_pure_constantsOn_nat`,
  `Ultrafilter.not_isLambdaSaturated_ultrapower_pure_constantsOn_nat_aleph0`: non-vacuity and
  sharpness witnesses for $\omega$-saturation and countable incompleteness.

## References

* Raul Fervari, Santiago Figueira, Gabriel Goren-Roig, Leonardo Torres, *Basic Model Theory for
  Path Predicate Modal Logic*, arXiv:2607.20183 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section CountablyIncompleteFilters

universe u

namespace Filter

/-- A filter $\mathcal{F}$ on $I$ is *countably incomplete* if there exists a countable family
$\mathcal{E} \subseteq \mathcal{F}$ whose intersection $\bigcap \mathcal{E}$ does not belong to
$\mathcal{F}$. -/
def IsCountablyIncomplete {I : Type u} (F : Filter I) : Prop :=
  ∃ E : Set (Set I), E.Countable ∧ (∀ s ∈ E, s ∈ F) ∧ ⋂₀ E ∉ F

/-- Definitional equality for `Filter.IsCountablyIncomplete`. -/
lemma isCountablyIncomplete_def {I : Type u} (F : Filter I) :
    F.IsCountablyIncomplete =
      (∃ E : Set (Set I), E.Countable ∧ (∀ s ∈ E, s ∈ F) ∧ ⋂₀ E ∉ F) :=
  rfl

/-- Unfolding characterization of `Filter.IsCountablyIncomplete`. -/
@[grind =]
theorem isCountablyIncomplete_iff {I : Type u} {F : Filter I} :
    F.IsCountablyIncomplete ↔
      ∃ E : Set (Set I), E.Countable ∧ (∀ s ∈ E, s ∈ F) ∧ ⋂₀ E ∉ F :=
  Iff.rfl

/-- Every countably incomplete filter is proper (`Filter.NeBot`). -/
theorem IsCountablyIncomplete.neBot {I : Type u} {F : Filter I} (hF : F.IsCountablyIncomplete) :
    F.NeBot := by
  rw [neBot_iff]
  rintro rfl
  rcases hF with ⟨_, _, _, hinter⟩
  exact hinter trivial

/-- No principal filter `pure i` is countably incomplete. -/
@[simp]
theorem not_isCountablyIncomplete_pure {I : Type u} (i : I) :
    ¬ (pure i : Filter I).IsCountablyIncomplete := by
  rintro ⟨E, _, hmem, hinter⟩
  exact hinter (Set.mem_sInter.mpr fun s hs ↦ mem_pure.mp (hmem s hs))

end Filter

namespace Ultrafilter

open Filter

/-- An ultrafilter $\mathcal{U}$ on $I$ is countably incomplete if and only if there exists a
sequence $(S_n)_{n \in \mathbb{N}}$ of sets in $\mathcal{U}$ with empty intersection
$\bigcap_{n \in \mathbb{N}} S_n = \emptyset$. -/
theorem isCountablyIncomplete_iff_exists_seq_iInter_eq_empty {I : Type u} {U : Ultrafilter I} :
    U.toFilter.IsCountablyIncomplete ↔
      ∃ S : ℕ → Set I, (∀ n, S n ∈ (U : Filter I)) ∧ ⋂ n, S n = ∅ := by
  constructor
  · rintro ⟨E, hEcnt, hEmem, hEinter⟩
    have hEne : E.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      subst h
      exact hEinter (by simp)
    obtain ⟨f, hf⟩ := hEcnt.exists_eq_range hEne
    have hcompl : (⋂₀ E)ᶜ ∈ (U : Filter I) := U.compl_mem_iff_notMem.mpr hEinter
    refine ⟨fun n ↦ f n ∩ (⋂₀ E)ᶜ, fun n ↦ inter_mem (hEmem (f n) (hf ▸ ⟨n, rfl⟩)) hcompl, ?_⟩
    ext i
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false]
    intro hall
    exact (hall 0).2 (Set.mem_sInter.mpr fun s hs ↦ by
      rw [hf] at hs
      rcases hs with ⟨n, rfl⟩
      exact (hall n).1)
  · rintro ⟨S, hSmem, hSinter⟩
    refine ⟨Set.range S, Set.countable_range S, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hSmem n
    · rw [Set.sInter_range, hSinter]
      exact empty_notMem

/-- An ultrafilter $\mathcal{U}$ on $I$ is countably incomplete if and only if there exists an
antitone (decreasing) sequence $(S_n)_{n \in \mathbb{N}}$ of sets in $\mathcal{U}$ with empty
intersection $\bigcap_{n \in \mathbb{N}} S_n = \emptyset$. -/
theorem isCountablyIncomplete_iff_exists_antitone_seq {I : Type u} {U : Ultrafilter I} :
    U.toFilter.IsCountablyIncomplete ↔
      ∃ S : ℕ → Set I, Antitone S ∧ (∀ n, S n ∈ (U : Filter I)) ∧ ⋂ n, S n = ∅ := by
  rw [isCountablyIncomplete_iff_exists_seq_iInter_eq_empty]
  constructor
  · rintro ⟨T, hTmem, hTinter⟩
    refine ⟨fun n ↦ ⋂ k ≤ n, T k, ?_, ?_, ?_⟩
    · intro m n hmn i hi
      exact Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hi k (hk.trans hmn)
    · intro n
      exact (biInter_mem (Set.finite_le_nat n)).mpr fun k _ ↦ hTmem k
    · ext i
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hi
      have hiT : i ∈ ⋂ n, T n := Set.mem_iInter.mpr fun n ↦ hi n n le_rfl
      rwa [hTinter] at hiT
  · rintro ⟨S, _, hSmem, hSinter⟩
    exact ⟨S, hSmem, hSinter⟩

/-- Every ultrafilter on a countable type extending `Filter.cofinite` is countably incomplete. -/
theorem isCountablyIncomplete_of_le_cofinite {I : Type u} [Countable I] {U : Ultrafilter I}
    (hU : U.toFilter ≤ Filter.cofinite) :
    U.toFilter.IsCountablyIncomplete := by
  refine ⟨Set.range (fun i : I ↦ ({i}ᶜ : Set I)), Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hU (Set.finite_singleton i).compl_mem_cofinite
  · have hinter : ⋂₀ Set.range (fun i : I ↦ ({i}ᶜ : Set I)) = ∅ := by
      ext i
      simp
    rw [hinter]
    exact empty_notMem

/-- There exists a countably incomplete ultrafilter on $\mathbb{N}$. -/
theorem exists_isCountablyIncomplete_nat :
    ∃ U : Ultrafilter ℕ, U.toFilter.IsCountablyIncomplete :=
  ⟨hyperfilter ℕ, isCountablyIncomplete_of_le_cofinite hyperfilter_le_cofinite⟩

/-- Non-vacuity witness: there exists a countably incomplete ultrafilter on a nontrivial type. -/
theorem exists_nontrivial_isCountablyIncomplete :
    ∃ (I : Type) (_ : Nontrivial I) (U : Ultrafilter I), U.toFilter.IsCountablyIncomplete :=
  ⟨ℕ, inferInstance, hyperfilter ℕ, isCountablyIncomplete_of_le_cofinite hyperfilter_le_cofinite⟩

/-- Non-tautology witness: there exists a principal ultrafilter on a nontrivial type that is not
countably incomplete. -/
theorem exists_nontrivial_not_isCountablyIncomplete :
    ∃ (I : Type) (_ : Nontrivial I) (U : Ultrafilter I), ¬ U.toFilter.IsCountablyIncomplete :=
  ⟨ℕ, inferInstance, pure 0, Filter.not_isCountablyIncomplete_pure 0⟩

end Ultrafilter

end CountablyIncompleteFilters

section CountablyIncompleteInternalSaturation

namespace Ultrafilter.IsCountablyIncomplete

open Filter Cardinal

universe u v w

/-- **Dependent diagonal choice along a countably incomplete ultrafilter**: if $\mathcal{U}$ is a
countably incomplete ultrafilter on $I$, $(M_i)_{i \in I}$ is a family of nonempty types, and
$(R_n(i))_{n \in \mathbb{N},\, i \in I}$ satisfies that for every $k \in \mathbb{N}$ there is
$\mathcal{U}$-almost surely an element $m \in \bigcap_{n \le k} R_n(i)$, then there exists a
section $g : \prod_{i \in I} M_i$ such that $g(i) \in R_n(i)$ $\mathcal{U}$-almost surely for
every $n \in \mathbb{N}$. -/
theorem exists_forall_eventually_mem {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) {M : I → Type v} [∀ i, Nonempty (M i)]
    (R : ℕ → ∀ i, Set (M i))
    (hR : ∀ k : ℕ, ∀ᶠ i in U.toFilter, ∃ m : M i, ∀ n ≤ k, m ∈ R n i) :
    ∃ g : ∀ i, M i, ∀ n : ℕ, ∀ᶠ i in U.toFilter, g i ∈ R n i := by
  obtain ⟨S, hSanti, hSmem, hSinter⟩ :=
    Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp hU
  obtain ⟨g, hg⟩ := TauCeti.exists_forall_of_antitone hSanti hSinter (fun n i m ↦ m ∈ R n i)
  exact ⟨g, fun n ↦ ((Filter.eventually_mem_set.mpr (hSmem n)).and (hR n)).mono fun i hi ↦
    hg n i hi.1 hi.2⟩

/-- Over any countably incomplete ultrafilter $\mathcal{U}$ on an arbitrary index type $I$, the
ultraproduct is directed-saturated for $(\mathbb{N}, \alpha)$ for any carrier $\alpha$. -/
theorem isDirectedSaturated_nat {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (α : Type v) :
    IsDirectedSaturated U ℕ α := by
  classical
  intro A hA
  obtain ⟨x₀, -⟩ := hA ∅
  obtain ⟨f₀⟩ : Nonempty (I → α) := Germ.inductionOn x₀ fun f ↦ ⟨f⟩
  obtain ⟨i₀, -⟩ := U.nonempty_of_mem univ_mem
  have : Nonempty α := ⟨f₀ i₀⟩
  let R : ℕ → I → Set α := fun n ↦ Quotient.out (A n)
  have hR_eq : ∀ n, (Germ.ofFun (R n) : InternalSet U α) = A n := fun n ↦ Quotient.out_eq (A n)
  have hR : ∀ k : ℕ, ∀ᶠ i in U.toFilter, ∃ a : α, ∀ n ≤ k, a ∈ R n i := by
    intro k
    obtain ⟨xk, hxk⟩ := hA (Finset.range (k + 1))
    obtain ⟨g, rfl⟩ : ∃ g : I → α, (Germ.ofFun g : Germ U.toFilter α) = xk :=
      Germ.inductionOn xk fun g ↦ ⟨g, rfl⟩
    have hgR : ∀ᶠ i in U.toFilter, ∀ n < k + 1, g i ∈ R n i :=
      eventually_forall_lt_mem_of_forall_mem U R g (k + 1) fun n hn ↦ by
        have hmem := hxk n (Finset.mem_range.mpr hn)
        rw [← hR_eq n] at hmem
        exact internalMem_coe.mp hmem
    exact hgR.mono fun i hi ↦ ⟨g i, fun n hn ↦ hi n (Nat.lt_succ_of_le hn)⟩
  obtain ⟨g, hg⟩ := exists_forall_eventually_mem hU R hR
  refine ⟨Germ.ofFun g, fun n ↦ ?_⟩
  rw [← hR_eq n, internalMem_coe]
  exact hg n

/-- Over any countably incomplete ultrafilter $\mathcal{U}$ on an arbitrary index type $I$, the
ultraproduct is internally $\aleph_1$-saturated on any carrier $\alpha$. -/
theorem isKappaSaturated_aleph_one {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (α : Type v) :
    IsKappaSaturated U (ℵ_ 1 : Cardinal.{w}) α := by
  intro δ hδ
  have hcnt : Countable δ := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hδ)
  by_cases hne : Nonempty δ
  · obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp hcnt
    exact (isDirectedSaturated_nat hU α).of_surjective he
  · rw [not_nonempty_iff] at hne
    exact isDirectedSaturated_of_finite U δ α

end Ultrafilter.IsCountablyIncomplete

end CountablyIncompleteInternalSaturation

section CountablyIncompleteUltraproductSaturation

universe u₁ u₂ u v

namespace FirstOrder.Language.Ultraproduct

open Filter Cardinal

/-- Łoś bridge for a $1$-variable formula over a $J$-indexed parameter tuple in a dependent
ultraproduct $\prod_{i \in I} M_i / \mathcal{U}$. -/
theorem realize_formula_sumElim_iff {L : Language.{u₁, u₂}} {I : Type u} (U : Ultrafilter I)
    (M : I → Type v) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {J : Type*}
    (φ : L.Formula (J ⊕ Unit)) (f : J → ∀ i, M i) (g : ∀ i, M i) :
    φ.Realize (Sum.elim (fun j ↦ (f j : (U : Filter I).Product M))
        (fun _ : Unit ↦ (g : (U : Filter I).Product M))) ↔
      ∀ᶠ i in U.toFilter, φ.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i)) := by
  let x : J ⊕ Unit → ∀ i, M i := fun s i ↦ Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i) s
  have hv : Sum.elim (fun j ↦ (f j : (U : Filter I).Product M))
      (fun _ : Unit ↦ (g : (U : Filter I).Product M)) =
      fun s ↦ (x s : (U : Filter I).Product M) := by
    ext (j | _) <;> rfl
  rw [hv, Ultraproduct.realize_formula_cast (L := L) (M := M) (u := U) φ x]

/-- **Chang–Keisler Saturation Theorem ($\aleph_1$-saturation of ultraproducts)**: for any
first-order language with countably many symbols, any countably incomplete ultrafilter
$\mathcal{U}$ on an arbitrary index type $I$, and any family $(M_i)_{i \in I}$ of nonempty
$\mathcal{L}$-structures, the ultraproduct $\prod_{i \in I} M_i / \mathcal{U}$ is
$\aleph_1$-saturated. -/
theorem isLambdaSaturated_aleph_one_of_isCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : I → Type v)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] :
    L.IsLambdaSaturated ((U : Filter I).Product M) (ℵ_ 1) := by
  rw [isLambdaSaturated_iff_forall_directed_one_type]
  intro J hJ a p h_top h_inf h_sat
  classical
  have : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hJ)
  have : Nonempty ↥p := ⟨⟨⊤, h_top⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ↥p
  let φ : ℕ → L.Formula (J ⊕ Unit) := fun n ↦ (e n).val
  have hφ_mem : ∀ n : ℕ, φ n ∈ p := fun n ↦ (e n).property
  let f : J → ∀ i, M i := fun j ↦ Quotient.out (a j)
  have ha_eq : (fun j ↦ (f j : (U : Filter I).Product M)) = a :=
    funext fun j ↦ Quotient.out_eq (a j)
  let R : ℕ → ∀ i, Set (M i) := fun n i ↦
    { m : M i | (φ n).Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ m)) }
  let conj : ℕ → L.Formula (J ⊕ Unit) := Nat.rec (φ 0) fun k ih ↦ ih ⊓ φ (k + 1)
  have hconj_mem : ∀ k : ℕ, conj k ∈ p := by
    intro k
    induction k with
    | zero => exact hφ_mem 0
    | succ k ih => exact h_inf _ ih _ (hφ_mem (k + 1))
  have hconj_real : ∀ {k : ℕ} {i : I} {m : M i},
      (conj k).Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ m)) →
        ∀ n ≤ k, m ∈ R n i := by
    intro k i m hm n hn
    induction k with
    | zero =>
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
      exact hm
    | succ k ih =>
      have hm' := Formula.realize_inf.mp hm
      rcases Nat.le_succ_iff.mp hn with hnk | rfl
      · exact ih hm'.1 hnk
      · exact hm'.2
  have hR : ∀ k : ℕ, ∀ᶠ i in U.toFilter, ∃ m : M i, ∀ n ≤ k, m ∈ R n i := by
    intro k
    obtain ⟨xk, hxk⟩ := h_sat (conj k) (hconj_mem k)
    obtain ⟨gk, rfl⟩ : ∃ gk : ∀ i, M i, (gk : (U : Filter I).Product M) = xk :=
      ⟨Quotient.out xk, Quotient.out_eq xk⟩
    have hxk' := (realize_formula_sumElim_iff U M (conj k) f gk).mp (ha_eq.symm ▸ hxk)
    exact hxk'.mono fun i hi ↦ ⟨gk i, hconj_real hi⟩
  obtain ⟨g, hg⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hU R hR
  refine ⟨(g : (U : Filter I).Product M), fun χ hχ ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨χ, hχ⟩
  have hφn : φ n = χ := congrArg Subtype.val hn
  rw [← hφn, ← ha_eq]
  exact (realize_formula_sumElim_iff U M (φ n) f g).mpr (hg n)

/-- **Chang–Keisler Saturation Theorem ($\aleph_0$-saturation of ultraproducts)**: for any
first-order language with countably many symbols, any countably incomplete ultrafilter
$\mathcal{U}$ on an arbitrary index type $I$, and any family $(M_i)_{i \in I}$ of nonempty
$\mathcal{L}$-structures, the ultraproduct $\prod_{i \in I} M_i / \mathcal{U}$ is
$\aleph_0$-saturated. -/
theorem isLambdaSaturated_aleph0_of_isCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : I → Type v)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] :
    L.IsLambdaSaturated ((U : Filter I).Product M) ℵ₀ :=
  (isLambdaSaturated_aleph_one_of_isCountablyIncomplete hU M).mono aleph0_lt_aleph_one.le

end FirstOrder.Language.Ultraproduct

namespace Ultrafilter

open Cardinal FirstOrder FirstOrder.Language

/-- For any first-order language with countably many symbols and any countably incomplete
ultrafilter $\mathcal{U}$ on an arbitrary index type $I$, the ultrapower $M^{\mathcal{U}}$ of any
$\mathcal{L}$-structure $M$ (empty or nonempty) is $\aleph_1$-saturated. -/
theorem isLambdaSaturated_ultrapower_aleph_one_of_isCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : Type v) [L.Structure M] :
    L.IsLambdaSaturated (Ultrapower U M) (ℵ_ 1) := by
  refine isLambdaSaturated_ultrapower_of_isKappaSaturated
    (IsCountablyIncomplete.isKappaSaturated_aleph_one hU M) fun J hJ ↦ ?_
  have : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hJ)
  exact (mk_le_aleph0_iff.mpr inferInstance).trans_lt aleph0_lt_aleph_one

/-- For any first-order language with countably many symbols and any countably incomplete
ultrafilter $\mathcal{U}$ on an arbitrary index type $I$, the ultrapower $M^{\mathcal{U}}$ of any
$\mathcal{L}$-structure $M$ (empty or nonempty) is $\aleph_0$-saturated. -/
theorem isLambdaSaturated_ultrapower_aleph0_of_isCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : Type v) [L.Structure M] :
    L.IsLambdaSaturated (Ultrapower U M) ℵ₀ :=
  (isLambdaSaturated_ultrapower_aleph_one_of_isCountablyIncomplete hU M).mono
    aleph0_lt_aleph_one.le

end Ultrafilter

end CountablyIncompleteUltraproductSaturation

section OmegaSaturation

universe u v w u₁ u₂

namespace FirstOrder.Language

open Cardinal FirstOrder

/-- An $\mathcal{L}$-structure $M$ is *$\omega$-saturated* in the classical expanded-model sense
(`FirstOrder.Language.IsOmegaSaturated`) if for every finite subset $Y \subseteq M$ and every set
$\Gamma$ of $1$-variable formulas in the constant-expanded language $\mathcal{L}(Y)$ that is
consistent with the complete theory $\mathrm{Th}(M_Y)$ (i.e. satisfiable in a nonempty model of
$\mathrm{Th}(M_Y)$ with an added constant realizing $\Gamma$), there exists $a \in M$ realizing
every formula in $\Gamma$. When $M$ is empty, $\mathrm{Th}(M_Y)$ has no nonempty model, so the
satisfiability hypothesis is false and `IsOmegaSaturated` holds vacuously. -/
def IsOmegaSaturated (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (Y : Set M), Y.Finite → ∀ (Γ : Set (L[[↥Y]].Formula Unit)),
    Theory.IsSatisfiable
      ((L[[↥Y]].lhomWithConstants Unit).onTheory (L[[↥Y]].completeTheory M) ∪
        Formula.equivSentence '' Γ) →
    ∃ a : M, ∀ φ ∈ Γ, φ.Realize (fun _ : Unit ↦ a)

/-- Definitional equality for `FirstOrder.Language.IsOmegaSaturated`. -/
lemma isOmegaSaturated_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.IsOmegaSaturated M =
      (∀ (Y : Set M), Y.Finite → ∀ (Γ : Set (L[[↥Y]].Formula Unit)),
        Theory.IsSatisfiable
          ((L[[↥Y]].lhomWithConstants Unit).onTheory (L[[↥Y]].completeTheory M) ∪
            Formula.equivSentence '' Γ) →
        ∃ a : M, ∀ φ ∈ Γ, φ.Realize (fun _ : Unit ↦ a)) :=
  rfl

/-- Unfolding characterization of `FirstOrder.Language.IsOmegaSaturated`. -/
@[grind =]
theorem isOmegaSaturated_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    L.IsOmegaSaturated M ↔
      ∀ (Y : Set M), Y.Finite → ∀ (Γ : Set (L[[↥Y]].Formula Unit)),
        Theory.IsSatisfiable
          ((L[[↥Y]].lhomWithConstants Unit).onTheory (L[[↥Y]].completeTheory M) ∪
            Formula.equivSentence '' Γ) →
        ∃ a : M, ∀ φ ∈ Γ, φ.Realize (fun _ : Unit ↦ a) :=
  Iff.rfl

/-- An $\mathcal{L}$-structure $M$ (empty or nonempty) is $\omega$-saturated in the classical
expanded-model sense (`FirstOrder.Language.IsOmegaSaturated`) if and only if it is
$\aleph_0$-saturated (`FirstOrder.Language.IsLambdaSaturated M ℵ₀`). Note that when $M$ is empty,
both sides hold (on the left vacuously because `Theory.IsSatisfiable` requires a nonempty model
whereas $\mathrm{Th}(M_Y)$ entails emptiness; on the right because every finite structure is
$\aleph_0$-saturated). -/
theorem isOmegaSaturated_iff_isLambdaSaturated_aleph0
    {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    L.IsOmegaSaturated M ↔ L.IsLambdaSaturated M ℵ₀ := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · have : Finite M := Finite.of_subsingleton
    refine ⟨fun _ ↦ IsLambdaSaturated.of_finite ℵ₀, fun _ Y _ Γ hSat ↦ ?_⟩
    obtain ⟨N⟩ := hSat
    let _ : L[[↥Y]].Structure N := (L[[↥Y]].lhomWithConstants Unit).reduct N
    have hN_th : N ⊨ L[[↥Y]].completeTheory M :=
      (LHom.onTheory_model _ _).mp (N.is_model.mono Set.subset_union_left)
    have hN_ne : N ⊨ Sentence.cardGe L[[↥Y]] 1 :=
      (model_nonemptyTheory_iff L[[↥Y]]).mpr inferInstance |>.realize_of_mem _ (Set.mem_singleton _)
    have hM_ne : M ⊨ Sentence.cardGe L[[↥Y]] 1 :=
      (realize_iff_of_model_completeTheory M N _).mp hN_ne
    have hcard : (1 : Cardinal) ≤ #M := by
      simpa using (Sentence.realize_cardGe L[[↥Y]] 1).mp hM_ne
    exact False.elim
      ((Cardinal.mk_ne_zero_iff.mp (Cardinal.one_le_iff_ne_zero.mp hcard)).elim hE.false)
  · constructor
    · intro hω
      rw [isLambdaSaturated_iff]
      intro N _ e I hI a b
      have : Finite I := mk_lt_aleph0_iff.mp hI
      let Y : Set M := Set.range a
      have hY : Y.Finite := Set.finite_range a
      let NY := e.toEmbedding.withConstants Y
      let bNY : NY := b
      let _ : (constantsOn Unit).Structure NY := constantsOn.structure (fun _ ↦ bNY)
      have hNY_th : NY ⊨ L[[↥Y]].completeTheory M :=
        ((e.liftWithConstants Y).theory_model_iff (L[[↥Y]].completeTheory M)).mp inferInstance
      let Γ : Set (L[[↥Y]].Formula Unit) :=
        { φ | φ.Realize (fun _ : Unit ↦ bNY) }
      have hNY_Γ : NY ⊨ Formula.equivSentence '' Γ := by
        rw [Theory.model_iff]
        rintro _ ⟨φ, hφ, rfl⟩
        exact (Formula.realize_equivSentence NY φ).mpr hφ
      have hNY_all :
          NY ⊨ (L[[↥Y]].lhomWithConstants Unit).onTheory (L[[↥Y]].completeTheory M) ∪
            Formula.equivSentence '' Γ :=
        ((LHom.onTheory_model _ _).mpr hNY_th).union hNY_Γ
      have : Nonempty NY := ⟨e (Classical.arbitrary M)⟩
      have hSat : Theory.IsSatisfiable
          ((L[[↥Y]].lhomWithConstants Unit).onTheory (L[[↥Y]].completeTheory M) ∪
            Formula.equivSentence '' Γ) :=
        Theory.Model.isSatisfiable NY
      obtain ⟨c, hc⟩ := hω Y hY Γ hSat
      refine ⟨c, elementarilyEquivalentOnTuples_iff.mpr fun ψ ↦ ?_⟩
      let a' : I → ↥Y := fun i ↦ ⟨a i, i, rfl⟩
      let ψ₁ : L.Formula (↥Y ⊕ Unit) := ψ.relabel (Sum.map a' id)
      let φ : L[[↥Y]].Formula Unit := BoundedFormula.constantsVarsEquiv.symm ψ₁
      have hφM : φ.Realize (fun _ : Unit ↦ c) ↔ ψ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
        have h1 := (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ↥Y) (M := M)
          (φ := φ) (v := fun _ : Unit ↦ c) (xs := default)).symm
        have h2 : (BoundedFormula.constantsVarsEquiv φ).Realize
            (Sum.elim (fun y : ↥Y ↦ (L.con y : M)) (fun _ : Unit ↦ c)) default ↔
            ψ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
          dsimp only [φ]
          rw [_root_.Equiv.apply_symm_apply]
          change ψ₁.Realize (Sum.elim (fun y : ↥Y ↦ (L.con y : M)) (fun _ : Unit ↦ c)) ↔ _
          rw [Formula.realize_relabel]
          refine Iff.of_eq (congrArg ψ.Realize ?_)
          ext (i | _) <;> rfl
        exact h1.trans h2
      have hφN : φ.Realize (fun _ : Unit ↦ bNY) ↔
          ψ.Realize (Sum.elim (e ∘ a) (fun _ : Unit ↦ b)) := by
        have h1 := (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ↥Y) (M := NY)
          (φ := φ) (v := fun _ : Unit ↦ bNY) (xs := default)).symm
        have h2 : (BoundedFormula.constantsVarsEquiv φ).Realize
            (Sum.elim (fun y : ↥Y ↦ (L.con y : NY)) (fun _ : Unit ↦ bNY)) default ↔
            ψ.Realize (Sum.elim (e ∘ a) (fun _ : Unit ↦ b)) := by
          dsimp only [φ]
          rw [_root_.Equiv.apply_symm_apply]
          change ψ₁.Realize (Sum.elim (fun y : ↥Y ↦ (L.con y : NY)) (fun _ : Unit ↦ bNY)) ↔ _
          rw [Formula.realize_relabel]
          refine Iff.of_eq (congrArg ψ.Realize ?_)
          ext (i | _) <;> rfl
        exact h1.trans h2
      constructor
      · intro hM
        by_contra hN
        have hnotN : φ.not.Realize (fun _ : Unit ↦ bNY) :=
          Formula.realize_not.mpr (mt hφN.mp hN)
        exact Formula.realize_not.mp (hc φ.not hnotN) (hφM.mpr hM)
      · intro hN
        exact hφM.mp (hc φ (hφN.mpr hN))
    · intro hsat Y hY Γ hSat
      obtain ⟨N⟩ := hSat
      let _ : L[[↥Y]].Structure N := (L[[↥Y]].lhomWithConstants Unit).reduct N
      let _ : L.Structure N := (L.lhomWithConstants ↥Y).reduct N
      have hN_th : N ⊨ L[[↥Y]].completeTheory M :=
        (LHom.onTheory_model _ _).mp (N.is_model.mono Set.subset_union_left)
      have hN_Γ : N ⊨ Formula.equivSentence '' Γ := N.is_model.mono Set.subset_union_right
      let a : ↥Y → M := Subtype.val
      let b : ↥Y → N := fun y ↦ (L.con y : N)
      let d : N := (L[[↥Y]].con () : N)
      have hab : L.ElementarilyEquivalentOnTuples a b := by
        rw [elementarilyEquivalentOnTuples_iff]
        intro ψ
        have hM : (Formula.equivSentence ψ).Realize M ↔ ψ.Realize a :=
          Formula.realize_equivSentence M ψ
        have hN : (Formula.equivSentence ψ).Realize N ↔ ψ.Realize b :=
          Formula.realize_equivSentence N ψ
        exact hM.symm.trans ((realize_iff_of_model_completeTheory M N _).symm.trans hN)
      have : Finite ↥Y := hY.to_subtype
      obtain ⟨c, hc⟩ := hsat.exists_elementarilyEquivalentOnTuples_extend (κ := Unit)
        (mk_lt_aleph0 ↥Y) a b hab d
      refine ⟨c, fun φ hφ ↦ ?_⟩
      have hsent : N ⊨ Formula.equivSentence φ := hN_Γ.realize_of_mem _ ⟨φ, hφ, rfl⟩
      have hφN : φ.Realize (fun _ : Unit ↦ d) := by
        simpa [d] using (Formula.realize_equivSentence N φ).mp hsent
      have hφN_L : Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
          (Sum.elim b (fun _ : Unit ↦ d)) :=
        (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ↥Y) (M := N)
          (φ := φ) (v := fun _ : Unit ↦ d) (xs := default)).mpr hφN
      have hφM_L : Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
          (Sum.elim a (fun _ : Unit ↦ c)) :=
        (elementarilyEquivalentOnTuples_iff.mp hc _).mpr hφN_L
      exact (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ↥Y) (M := M)
        (φ := φ) (v := fun _ : Unit ↦ c) (xs := default)).mp hφM_L

/-- Isomorphism invariance of `FirstOrder.Language.IsOmegaSaturated`: if $M \simeq_L P$, then $M$
is $\omega$-saturated if and only if $P$ is $\omega$-saturated. -/
theorem Equiv.isOmegaSaturated_iff {L : Language.{u, v}} {M P : Type w}
    [L.Structure M] [L.Structure P] (e : M ≃[L] P) :
    L.IsOmegaSaturated M ↔ L.IsOmegaSaturated P :=
  isOmegaSaturated_iff_isLambdaSaturated_aleph0.trans
    (e.isLambdaSaturated_iff.trans isOmegaSaturated_iff_isLambdaSaturated_aleph0.symm)

/-- Every finite $\mathcal{L}$-structure is $\omega$-saturated. -/
theorem IsOmegaSaturated.of_finite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Finite M] :
    L.IsOmegaSaturated M :=
  isOmegaSaturated_iff_isLambdaSaturated_aleph0.mpr (IsLambdaSaturated.of_finite ℵ₀)

/-- Every countably incomplete ultraproduct of nonempty structures over a language with countably
many symbols is $\omega$-saturated. -/
theorem Ultraproduct.isOmegaSaturated_of_isCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : I → Type v)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] :
    L.IsOmegaSaturated ((U : Filter I).Product M) :=
  isOmegaSaturated_iff_isLambdaSaturated_aleph0.mpr
    (Ultraproduct.isLambdaSaturated_aleph0_of_isCountablyIncomplete hU M)

end FirstOrder.Language

namespace Ultrafilter

open FirstOrder FirstOrder.Language

/-- Every countably incomplete ultrapower of any structure over a language with countably many
symbols is $\omega$-saturated. -/
theorem isOmegaSaturated_ultrapower_of_isCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : Type v) [L.Structure M] :
    L.IsOmegaSaturated (Ultrapower U M) :=
  isOmegaSaturated_iff_isLambdaSaturated_aleph0.mpr
    (isLambdaSaturated_ultrapower_aleph0_of_isCountablyIncomplete hU M)

end Ultrafilter

section OmegaSaturationWitnesses

namespace Ultrafilter

open FirstOrder FirstOrder.Language

/-- For any countably incomplete ultrafilter $\mathcal{U}$ on an index type $I$, the ultrapower
$\mathbb{N}^{\mathcal{U}}$ over `Language.constantsOn ℕ` is $\omega$-saturated. -/
theorem isOmegaSaturated_ultrapower_constantsOn_nat {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) :
    (Language.constantsOn ℕ).IsOmegaSaturated (Ultrapower U ℕ) :=
  isOmegaSaturated_ultrapower_of_isCountablyIncomplete hU ℕ

end Ultrafilter

namespace FirstOrder.Language

open FirstOrder

/-- Non-vacuity witness: there exists an infinite structure over a countably infinite language
(the ultrapower of $\mathbb{N}$ over `Language.constantsOn ℕ` along `Ultrafilter.hyperfilter ℕ`)
that is $\omega$-saturated. -/
theorem exists_nontrivial_isOmegaSaturated :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Infinite M) (_ : L.Structure M),
      L.IsOmegaSaturated M := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hinf : Infinite (Ultrapower U ℕ) :=
    Infinite.of_injective (Ultrapower.const U) (Ultrapower.const_injective U)
  exact ⟨Language.constantsOn ℕ, Ultrapower U ℕ, hinf, inferInstance,
    Ultrafilter.isOmegaSaturated_ultrapower_constantsOn_nat
      (Ultrafilter.isCountablyIncomplete_of_le_cofinite Filter.hyperfilter_le_cofinite)⟩

/-- Any infinite type $K$ equipped with its canonical constant-symbol language
`FirstOrder.Language.constantsOn K` is not $\omega$-saturated. -/
theorem not_isOmegaSaturated_constantsOn_of_infinite {K : Type u} [Infinite K] :
    ¬ (Language.constantsOn K).IsOmegaSaturated K := by
  intro hω
  let L := Language.constantsOn K
  let Y : Set K := ∅
  let φk : K → L[[↥Y]].Formula Unit := fun k ↦
    ∼((Term.var (Sum.inl ())).bdEqual (Constants.term (Sum.inl k)))
  have hφk_real : ∀ (k x : K), (φk k).Realize (fun _ : Unit ↦ x) ↔ x ≠ k := fun k x ↦ by
    simp only [φk, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inl]
    rfl
  let Γ : Set (L[[↥Y]].Formula Unit) := Set.range φk
  have hfinSat :
      ((L[[↥Y]].lhomWithConstants Unit).onTheory (L[[↥Y]].completeTheory K) ∪
        Formula.equivSentence '' Γ).IsFinitelySatisfiable := by
    intro T0 hT0
    classical
    let S : Finset K := T0.biUnion fun σ ↦
      if h : ∃ k : K, Formula.equivSentence (φk k) = σ then {Classical.choose h} else ∅
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
    let _ : (constantsOn Unit).Structure K := constantsOn.structure (fun _ ↦ a)
    have hK_mod : K ⊨ (T0 : L[[↥Y]][[Unit]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσ
      rcases hT0 hσ with hleft | hright
      · exact ((LHom.onTheory_model _ _).mpr inferInstance).realize_of_mem σ hleft
      · rcases hright with ⟨_, ⟨k, rfl⟩, rfl⟩
        have hka : k ≠ a := by
          rintro rfl
          apply ha
          refine Finset.mem_biUnion.mpr ⟨Formula.equivSentence (φk k), hσ, ?_⟩
          have hex : ∃ k' : K, Formula.equivSentence (φk k') = Formula.equivSentence (φk k) :=
            ⟨k, rfl⟩
          rw [dite_eq_left hex, Finset.mem_singleton]
          have hspec := Formula.equivSentence.injective (Classical.choose_spec hex)
          have hreal : (φk (Classical.choose hex)).Realize (fun _ : Unit ↦ k) ↔
              (φk k).Realize (fun _ : Unit ↦ k) := by rw [hspec]
          rw [hφk_real, hφk_real] at hreal
          by_contra hne
          exact hreal.mp hne rfl
        rw [Formula.realize_equivSentence]
        exact (hφk_real k a).mpr hka.symm
    exact Theory.Model.isSatisfiable K
  have hSat := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfinSat
  obtain ⟨a, ha⟩ := hω Y Set.finite_empty Γ hSat
  exact (hφk_real a a).mp (ha (φk a) ⟨a, rfl⟩) rfl

/-- Over `Language.constantsOn ℕ`, the canonical structure on $\mathbb{N}$ is not
$\omega$-saturated. -/
theorem not_isOmegaSaturated_constantsOn_nat :
    ¬ (Language.constantsOn ℕ).IsOmegaSaturated ℕ :=
  not_isOmegaSaturated_constantsOn_of_infinite

/-- Non-tautology witness: there exists a nontrivial structure ($\mathbb{N}$ over
`Language.constantsOn ℕ`) that is not $\omega$-saturated. -/
theorem exists_nontrivial_not_isOmegaSaturated :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M),
      ¬ L.IsOmegaSaturated M :=
  ⟨Language.constantsOn ℕ, ℕ, inferInstance, inferInstance, not_isOmegaSaturated_constantsOn_nat⟩

end FirstOrder.Language

namespace Ultrafilter

open Cardinal FirstOrder FirstOrder.Language

private def ultrapowerPureEquiv {L : Language.{u₁, u₂}} {I : Type u} (i₀ : I) (M : Type v)
    [L.Structure M] : M ≃[L] Ultrapower (pure i₀ : Ultrafilter I) M where
  toFun := Ultrapower.const (pure i₀)
  invFun := Quotient.lift (fun f : I → M ↦ f i₀) fun _ _ h ↦ Filter.eventually_pure.mp h
  left_inv _ := rfl
  right_inv x := Quotient.inductionOn x fun f ↦
    Quotient.sound' (show ∀ᶠ i in (pure i₀ : Ultrafilter I).toFilter, f i₀ = f i from
      Filter.eventually_pure.mpr rfl)
  map_fun' {_} f xs := by
    have h := (Ultrapower.elementaryEmbedding L M (pure i₀)).map_fun f xs
    simpa only [Ultrapower.coe_elementaryEmbedding, Ultrapower.elementaryEmbedding_apply] using h
  map_rel' {_} r xs := by
    have h := Ultrapower.formula_realize_const (L := L) (pure i₀)
      (Relations.formula r fun k ↦ Term.var k) xs
    simpa [Formula.realize_rel, Function.comp_def] using h

/-- Sharpness of countable incompleteness: for the principal ultrafilter `pure 0` on $\mathbb{N}$
(which is not countably incomplete), the ultrapower $\mathbb{N}^{\mathrm{pure}(0)}$ over
`Language.constantsOn ℕ` is not $\omega$-saturated. -/
theorem not_isOmegaSaturated_ultrapower_pure_constantsOn_nat :
    ¬ (Language.constantsOn ℕ).IsOmegaSaturated (Ultrapower (pure 0 : Ultrafilter ℕ) ℕ) :=
  fun h ↦ not_isOmegaSaturated_constantsOn_nat
    (((ultrapowerPureEquiv (L := Language.constantsOn ℕ) (0 : ℕ) ℕ).isOmegaSaturated_iff).mpr h)

/-- Sharpness of countable incompleteness for $\aleph_0$-saturation: for the principal ultrafilter
`pure 0` on $\mathbb{N}$, the ultrapower $\mathbb{N}^{\mathrm{pure}(0)}$ over
`Language.constantsOn ℕ` is not $\aleph_0$-saturated. -/
theorem not_isLambdaSaturated_ultrapower_pure_constantsOn_nat_aleph0 :
    ¬ (Language.constantsOn ℕ).IsLambdaSaturated (Ultrapower (pure 0 : Ultrafilter ℕ) ℕ) ℵ₀ :=
  fun h ↦ not_isOmegaSaturated_ultrapower_pure_constantsOn_nat
    (isOmegaSaturated_iff_isLambdaSaturated_aleph0.mpr h)

end Ultrafilter

end OmegaSaturationWitnesses

end OmegaSaturation
