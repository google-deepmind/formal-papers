module

public import PaperLib.ModelTheory.Saturation.KappaOneStep
public import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
public import PaperLib.Order.Filter.GoodUltrafilter.Basic

/-!
# Possibility Functions, Actualizations, and Keisler's Good Ultraproduct Saturation Theorem

This module develops the combinatorial framework of possibility functions and actualizations over
ultrafilters (`Filter.IsPossibility`, `Filter.IsConsistentPossibility`,
`Filter.IsLocallyFinitePossibility`, `Filter.IsActualization`, `Filter.IsStrictActualization`)
and applies it to prove Keisler's saturation theorem for ultraproducts modulo countably incomplete
good ultrafilters (`Ultrafilter.isLambdaSaturated_ultraproduct`):

1. **Possibility functions and actualization (`namespace Filter`)**:
   - A possibility function `p : Finset X → Set I` for an ultrafilter `U : Ultrafilter I` is an
     antitone map landing in `U`. It is *consistent* if `p Θ₁ ∩ p Θ₂ ⊆ p (Θ₁ ∪ Θ₂)` and
     *locally finite* if at each `i : I` the cardinalities of sets `Θ` with `i ∈ p Θ` are bounded.
   - **Truncation lemma** (`Filter.exists_locallyFinite_possibility_of_isSeqCountablyIncomplete`):
     every possibility function for a countably incomplete ultrafilter admits a locally finite
     sub-possibility agreeing with `p` on `∅`.
   - **Consistency from goodness** (`Filter.exists_consistent_possibility_of_isGood`): every
     possibility function for a `PaperLib.Filter.toSublattice (Filter.cofinite : Filter X)`-good
     ultrafilter admits a consistent sub-possibility via `PaperLib.Filter.powcofEquivFinset`.
   - **Actualization theorem** (`Filter.exists_actualization_of_consistent_locallyFinite` and
     `Filter.exists_strictActualization_of_consistent_locallyFinite`): every consistent, locally
     finite possibility function admits an actualization (obtained by choosing a maximal-cardinality
     `Θ` with `i ∈ p Θ`), and even a strict actualization when `p ∅ = Set.univ`; a counterexample
     over `Filter.hyperfilter ℕ` shows strict actualizability can fail when `p ∅ ≠ Set.univ`.
2. **Keisler's good ultrafilter saturation theorem (`FirstOrder.Language.Ultraproduct`,
   `Ultrafilter`)**:
   - **Type possibilities** (`FirstOrder.Language.Ultraproduct.typePossibility`): for a partial
     $1$-type `p` finitely satisfiable over parameter representatives `f` in an ultraproduct,
     `typePossibility f p` is a possibility function with `typePossibility f p ∅ = Set.univ`, and
     any actualization yields a realization of `p` in the ultraproduct.
   - **Keisler's theorem** (`Ultrafilter.isLambdaSaturated_ultraproduct`): if `κ ≥ ℵ₀`, `U` is
     countably incomplete and
     `PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)`-good (equivalently
     `(Order.succ κ)`-good), and `L.card < (κ)⁺` (lifted), then the ultraproduct
     `(U : Filter I).Product A` is `(Order.succ κ)`-saturated.
   - Specializations to `(Order.succ κ)`-goodness, ultrapowers `FirstOrder.Language.Ultrapower`,
     unconditional `ℵ₁`-saturation for arbitrary countably incomplete ultrafilters and countable
     languages via `PaperLib.Filter.isKappaGood_aleph_one`, a positive `Filter.hyperfilter ℕ`
     witness, and a sharpness witness using `pure 0` showing that countable incompleteness cannot
     be omitted.

## Main declarations

- `Filter.IsPossibility`, `Filter.IsConsistentPossibility`, `Filter.IsLocallyFinitePossibility`,
  `Filter.IsActualization`, `Filter.IsStrictActualization`: possibility functions and
  actualizations over ultrafilters.
- `Filter.exists_locallyFinite_possibility_of_isSeqCountablyIncomplete`,
  `Filter.exists_consistent_possibility_of_isGood`,
  `Filter.exists_actualization_of_consistent_locallyFinite`,
  `Filter.exists_strictActualization_of_consistent_locallyFinite`,
  `Filter.exists_actualization_of_isSeqCountablyIncomplete_isGood`,
  `Filter.exists_consistent_locallyFinite_not_strictActualizable`: truncation, consistency from
  goodness, actualization theorems, and strict-actualization sharpness counterexample.
- `FirstOrder.Language.Ultraproduct.typePossibility`,
  `FirstOrder.Language.Ultraproduct.isPossibility_typePossibility`,
  `FirstOrder.Language.Ultraproduct.exists_realize_of_isActualization`: type-possibility bridge
  between finite satisfiability and realization in ultraproducts.
- `Ultrafilter.isLambdaSaturated_ultraproduct`, `Ultrafilter.isLambdaSaturated_ultraproduct_of_le`,
  `Ultrafilter.isLambdaSaturated_ultraproduct_of_isKappaGood`,
  `Ultrafilter.isLambdaSaturated_ultrapower_of_isGood`,
  `Ultrafilter.isLambdaSaturated_ultraproduct_aleph_one_of_isSeqCountablyIncomplete`,
  `Ultrafilter.isLambdaSaturated_ultraproduct_hyperfilter_nat_aleph_one`,
  `Ultrafilter.not_isLambdaSaturated_ultraproduct_pure_nat`: Keisler's saturation theorem for
  ultraproducts and ultrapowers, unconditional `ℵ₁`-saturation, and positive/negative witnesses.

## References

* Paul E. Lammert, *Good ultrafilters and highly saturated models: a friendly explanation*,
  arXiv:1512.01827 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w u₁ u₂

/-! ### Possibility Functions and Actualizations -/

namespace Filter

section Possibility

variable {I : Type u} {X : Type w}

/-- A map `p : Finset X → Set I` is a *possibility function* for an ultrafilter `U : Ultrafilter I`
if `p Θ ∈ U` for every finite subset `Θ : Finset X` and `p` is antitone under inclusion
(`Θ₁ ⊆ Θ₂ → p Θ₂ ⊆ p Θ₁`). -/
def IsPossibility (U : Ultrafilter I) (p : Finset X → Set I) : Prop :=
  (∀ Θ, p Θ ∈ U) ∧ ∀ ⦃Θ₁ Θ₂⦄, Θ₁ ⊆ Θ₂ → p Θ₂ ⊆ p Θ₁

/-- Definitional unfolding of `Filter.IsPossibility`. -/
theorem isPossibility_def (U : Ultrafilter I) (p : Finset X → Set I) :
    IsPossibility U p = ((∀ Θ, p Θ ∈ U) ∧ ∀ ⦃Θ₁ Θ₂⦄, Θ₁ ⊆ Θ₂ → p Θ₂ ⊆ p Θ₁) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsPossibility`. -/
@[simp, grind =]
theorem isPossibility_iff {U : Ultrafilter I} {p : Finset X → Set I} :
    IsPossibility U p ↔ (∀ Θ, p Θ ∈ U) ∧ ∀ ⦃Θ₁ Θ₂⦄, Θ₁ ⊆ Θ₂ → p Θ₂ ⊆ p Θ₁ :=
  Iff.rfl

/-- Every value `p Θ` of a possibility function for `U` belongs to `U`. -/
theorem IsPossibility.mem {U : Ultrafilter I} {p : Finset X → Set I} (hp : IsPossibility U p)
    (Θ : Finset X) : p Θ ∈ U :=
  hp.1 Θ

/-- A possibility function is antitone under finite-set inclusion. -/
theorem IsPossibility.antitone {U : Ultrafilter I} {p : Finset X → Set I} (hp : IsPossibility U p) :
    Antitone p :=
  hp.2

/-- A map `p : Finset X → Set I` is a *consistent possibility* if `p Θ₁ ∩ p Θ₂ ⊆ p (Θ₁ ∪ Θ₂)` for
all finite subsets `Θ₁, Θ₂ : Finset X`. -/
def IsConsistentPossibility (p : Finset X → Set I) : Prop :=
  by classical exact ∀ ⦃Θ₁ Θ₂⦄, p Θ₁ ∩ p Θ₂ ⊆ p (Θ₁ ∪ Θ₂)

/-- Definitional unfolding of `Filter.IsConsistentPossibility`. -/
theorem isConsistentPossibility_def (p : Finset X → Set I) :
    IsConsistentPossibility p = by classical exact ∀ ⦃Θ₁ Θ₂⦄, p Θ₁ ∩ p Θ₂ ⊆ p (Θ₁ ∪ Θ₂) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsConsistentPossibility` for any `[DecidableEq X]`
instance. -/
@[simp, grind =]
theorem isConsistentPossibility_iff [inst : DecidableEq X] {p : Finset X → Set I} :
    IsConsistentPossibility p ↔ ∀ ⦃Θ₁ Θ₂⦄, p Θ₁ ∩ p Θ₂ ⊆ p (Θ₁ ∪ Θ₂) := by
  rw [isConsistentPossibility_def]
  have hdec : Classical.decEq X = inst := Subsingleton.elim _ _
  rw [← hdec]

/-- A map `p : Finset X → Set I` is a *locally finite possibility* if at each index `i : I` there
is a uniform bound `N : ℕ` on `Θ.card` over all `Θ : Finset X` satisfying `i ∈ p Θ`. -/
def IsLocallyFinitePossibility (p : Finset X → Set I) : Prop :=
  ∀ i : I, ∃ N : ℕ, ∀ Θ : Finset X, i ∈ p Θ → Θ.card ≤ N

/-- Definitional unfolding of `Filter.IsLocallyFinitePossibility`. -/
theorem isLocallyFinitePossibility_def (p : Finset X → Set I) :
    IsLocallyFinitePossibility p = ∀ i : I, ∃ N : ℕ, ∀ Θ : Finset X, i ∈ p Θ → Θ.card ≤ N :=
  rfl

/-- Logical equivalence unfolding `Filter.IsLocallyFinitePossibility`. -/
@[simp, grind =]
theorem isLocallyFinitePossibility_iff {p : Finset X → Set I} :
    IsLocallyFinitePossibility p ↔ ∀ i : I, ∃ N : ℕ, ∀ Θ : Finset X, i ∈ p Θ → Θ.card ≤ N :=
  Iff.rfl

/-- Local finiteness passes downward to pointwise sub-possibilities (`∀ Θ, q Θ ⊆ p Θ`). -/
theorem IsLocallyFinitePossibility.mono {p q : Finset X → Set I}
    (hp : IsLocallyFinitePossibility p) (hqp : ∀ Θ, q Θ ⊆ p Θ) :
    IsLocallyFinitePossibility q := by
  intro i
  obtain ⟨N, hN⟩ := hp i
  exact ⟨N, fun Θ hΘ ↦ hN Θ (hqp Θ hΘ)⟩

/-- A map `Φ : I → Finset X` is an *actualization* of `p : Finset X → Set I` modulo
`U : Ultrafilter I` if `i ∈ p (Φ i)` holds `U`-almost everywhere and every `x : X` lies in `Φ i`
`U`-almost everywhere. -/
def IsActualization (U : Ultrafilter I) (p : Finset X → Set I) (Φ : I → Finset X) : Prop :=
  (∀ᶠ i in (U : Filter I), i ∈ p (Φ i)) ∧ ∀ x : X, ∀ᶠ i in (U : Filter I), x ∈ Φ i

/-- Definitional unfolding of `Filter.IsActualization`. -/
theorem isActualization_def (U : Ultrafilter I) (p : Finset X → Set I) (Φ : I → Finset X) :
    IsActualization U p Φ =
      ((∀ᶠ i in (U : Filter I), i ∈ p (Φ i)) ∧ ∀ x : X, ∀ᶠ i in (U : Filter I), x ∈ Φ i) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsActualization`. -/
@[simp, grind =]
theorem isActualization_iff {U : Ultrafilter I} {p : Finset X → Set I} {Φ : I → Finset X} :
    IsActualization U p Φ ↔
      (∀ᶠ i in (U : Filter I), i ∈ p (Φ i)) ∧ ∀ x : X, ∀ᶠ i in (U : Filter I), x ∈ Φ i :=
  Iff.rfl

/-- Any actualization of a sub-possibility `q` (`∀ Θ, q Θ ⊆ p Θ`) is an actualization of `p`. -/
theorem IsActualization.mono {U : Ultrafilter I} {p q : Finset X → Set I} {Φ : I → Finset X}
    (hq : IsActualization U q Φ) (hqp : ∀ Θ, q Θ ⊆ p Θ) : IsActualization U p Φ :=
  ⟨hq.1.mono fun i hi ↦ hqp (Φ i) hi, hq.2⟩

/-- A map `Φ : I → Finset X` is a *strict actualization* of `p : Finset X → Set I` modulo
`U : Ultrafilter I` if `i ∈ p (Φ i)` holds for every `i : I` and every `x : X` lies in `Φ i`
`U`-almost everywhere. -/
def IsStrictActualization (U : Ultrafilter I) (p : Finset X → Set I) (Φ : I → Finset X) : Prop :=
  (∀ i : I, i ∈ p (Φ i)) ∧ ∀ x : X, ∀ᶠ i in (U : Filter I), x ∈ Φ i

/-- Definitional unfolding of `Filter.IsStrictActualization`. -/
theorem isStrictActualization_def (U : Ultrafilter I) (p : Finset X → Set I) (Φ : I → Finset X) :
    IsStrictActualization U p Φ =
      ((∀ i : I, i ∈ p (Φ i)) ∧ ∀ x : X, ∀ᶠ i in (U : Filter I), x ∈ Φ i) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsStrictActualization`. -/
@[simp, grind =]
theorem isStrictActualization_iff {U : Ultrafilter I} {p : Finset X → Set I} {Φ : I → Finset X} :
    IsStrictActualization U p Φ ↔
      (∀ i : I, i ∈ p (Φ i)) ∧ ∀ x : X, ∀ᶠ i in (U : Filter I), x ∈ Φ i :=
  Iff.rfl

/-- Every strict actualization is in particular an actualization (`Filter.IsActualization`). -/
theorem IsStrictActualization.isActualization {U : Ultrafilter I} {p : Finset X → Set I}
    {Φ : I → Finset X} (h : IsStrictActualization U p Φ) : IsActualization U p Φ :=
  ⟨Filter.Eventually.of_forall h.1, h.2⟩

/-- Any strict actualization of a sub-possibility `q` (`∀ Θ, q Θ ⊆ p Θ`) is a strict
actualization of `p`. -/
theorem IsStrictActualization.mono {U : Ultrafilter I} {p q : Finset X → Set I} {Φ : I → Finset X}
    (hq : IsStrictActualization U q Φ) (hqp : ∀ Θ, q Θ ⊆ p Θ) : IsStrictActualization U p Φ :=
  ⟨fun i ↦ hqp (Φ i) (hq.1 i), hq.2⟩

/-- **Truncation Lemma**: If `U : Ultrafilter I` is countably incomplete and `p : Finset X → Set I`
is a possibility function for `U`, then there exists a locally finite possibility function `q` for
`U` satisfying `∀ Θ, q Θ ⊆ p Θ` and `q ∅ = p ∅`. -/
theorem exists_locallyFinite_possibility_of_isSeqCountablyIncomplete {U : Ultrafilter I}
    (hU : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    {p : Finset X → Set I} (hp : IsPossibility U p) :
    ∃ q : Finset X → Set I,
      (∀ Θ, q Θ ⊆ p Θ) ∧ q ∅ = p ∅ ∧ IsPossibility U q ∧ IsLocallyFinitePossibility q := by
  classical
  obtain ⟨A, hA_anti, hA_mem, hA_inter⟩ := hU.exists_antitone
  have hnot : ∀ i : I, ∃ n : ℕ, i ∉ A n := fun i ↦ by
    by_contra! hall
    have hi : i ∈ ⋂ n, A n := Set.mem_iInter.mpr hall
    rw [hA_inter] at hi
    exact hi
  let N : I → ℕ := fun i ↦ Nat.find (hnot i)
  let q : Finset X → Set I := fun Θ ↦ {i : I | i ∈ p Θ ∧ Θ.card ≤ N i}
  refine ⟨q, fun _ _ hi ↦ hi.1, ?_, ⟨fun Θ ↦ ?_, fun Θ₁ Θ₂ h₁₂ i hi ↦ ?_⟩,
    fun i ↦ ⟨N i, fun Θ hΘ ↦ hΘ.2⟩⟩
  · ext i
    simp [q]
  · cases hcard : Θ.card with
    | zero =>
      have hq_eq : q Θ = p Θ := by
        ext i
        simp [q, hcard]
      rw [hq_eq]
      exact hp.mem Θ
    | succ m =>
      have hsub : p Θ ∩ A m ⊆ q Θ := by
        rintro i ⟨hip, hiA⟩
        refine ⟨hip, ?_⟩
        rw [hcard]
        by_contra! hlt
        have hle : N i ≤ m := Nat.lt_succ_iff.mp hlt
        exact Nat.find_spec (hnot i) (hA_anti hle hiA)
      exact Filter.mem_of_superset (Filter.inter_mem (hp.mem Θ) (hA_mem m)) hsub
  · exact ⟨hp.antitone h₁₂ hi.1, (Finset.card_le_card h₁₂).trans hi.2⟩

/-- **Consistency from Goodness**: If `U : Ultrafilter I` is good for
`PaperLib.Filter.toSublattice (Filter.cofinite : Filter X)` and `p : Finset X → Set I` is a
possibility function for `U`, then there exists a consistent possibility function `q` for `U`
satisfying `∀ Θ, q Θ ⊆ p Θ`. -/
theorem exists_consistent_possibility_of_isGood {U : Ultrafilter I}
    (hU : PaperLib.Filter.IsGood (U : Filter I)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter X)))
    {p : Finset X → Set I} (hp : IsPossibility U p) :
    ∃ q : Finset X → Set I,
      (∀ Θ, q Θ ⊆ p Θ) ∧ IsPossibility U q ∧ IsConsistentPossibility q := by
  classical
  let e := PaperLib.Filter.powcofEquivFinset X
  have he_anti :
      ∀ ⦃s₁ s₂ : PaperLib.Filter.toSublattice (Filter.cofinite : Filter X)⦄,
        s₁ ≤ s₂ → e s₂ ⊆ e s₁ := by
    intro s₁ s₂ hle x hx
    rw [PaperLib.Filter.powcofEquivFinset_apply, Set.Finite.mem_toFinset,
      Set.mem_compl_iff] at hx ⊢
    exact fun h₁ ↦ hx (hle h₁)
  let f :
      PaperLib.Filter.toSublattice (Filter.cofinite : Filter X) →o
        PaperLib.Filter.toSublattice (U : Filter I) :=
    { toFun := fun s ↦ ⟨p (e s), PaperLib.Filter.mem_toSublattice.mpr (hp.mem (e s))⟩
      monotone' := fun _ _ hle ↦
        PaperLib.Filter.toSublattice_le_iff.mpr (hp.antitone (he_anti hle)) }
  obtain ⟨g, hg⟩ := PaperLib.Order.isGoodMap_iff.mp ((PaperLib.Filter.isGood_iff.mp hU) f)
  let q : Finset X → Set I := fun Θ ↦ (g (e.symm Θ) : Set I)
  have hsymm_anti : ∀ ⦃Θ₁ Θ₂ : Finset X⦄, Θ₁ ⊆ Θ₂ → e.symm Θ₂ ≤ e.symm Θ₁ := by
    intro Θ₁ Θ₂ h₁₂ x hx
    rw [PaperLib.Filter.powcofEquivFinset_symm_apply] at hx ⊢
    exact fun hmem ↦ hx (h₁₂ hmem)
  have hsymm_union : ∀ Θ₁ Θ₂ : Finset X, e.symm (Θ₁ ∪ Θ₂) = e.symm Θ₁ ⊓ e.symm Θ₂ := by
    intro Θ₁ Θ₂
    apply Subtype.ext
    change (((Θ₁ ∪ Θ₂ : Finset X) : Set X)ᶜ) = (Θ₁ : Set X)ᶜ ∩ (Θ₂ : Set X)ᶜ
    rw [Finset.coe_union, Set.compl_union]
  refine ⟨q, fun Θ ↦ ?_, ⟨fun Θ ↦ (g (e.symm Θ)).prop, fun Θ₁ Θ₂ h₁₂ ↦ ?_⟩, ?_⟩
  · have hle : (g (e.symm Θ) : Set I) ⊆ (f (e.symm Θ) : Set I) :=
      PaperLib.Filter.toSublattice_le_iff.mp (hg (e.symm Θ))
    simpa [q, f, e] using hle
  · exact PaperLib.Filter.toSublattice_le_iff.mp (OrderHomClass.mono g (hsymm_anti h₁₂))
  · rw [isConsistentPossibility_iff]
    intro Θ₁ Θ₂
    change ((g (e.symm Θ₁) : Set I) ∩ (g (e.symm Θ₂) : Set I)) ⊆ (g (e.symm (Θ₁ ∪ Θ₂)) : Set I)
    rw [hsymm_union, InfHomClass.map_inf, PaperLib.Filter.toSublattice_inf_coe]

private lemma exists_maximal_choice_of_consistent_locallyFinite {I : Type u} {X : Type w}
    {p : Finset X → Set I} (hp_anti : Antitone p) (hp_cons : IsConsistentPossibility p)
    (hp_loc : IsLocallyFinitePossibility p) :
    ∃ Φ : I → Finset X, (∀ i ∈ p ∅, i ∈ p (Φ i)) ∧ ∀ (x : X) (i : I), i ∈ p {x} → x ∈ Φ i := by
  classical
  have hmax : ∀ i : I, i ∈ p ∅ →
      ∃ Θ : Finset X, i ∈ p Θ ∧ ∀ Θ' : Finset X, i ∈ p Θ' → Θ'.card ≤ Θ.card := by
    intro i hi0
    obtain ⟨N, hN⟩ := hp_loc i
    let F : Finset ℕ := (Finset.range (N + 1)).filter
      (fun n ↦ ∃ Θ : Finset X, i ∈ p Θ ∧ Θ.card = n)
    have h0F : 0 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), ∅, hi0, Finset.card_empty⟩
    have hn_mem : F.max' ⟨0, h0F⟩ ∈ F := Finset.max'_mem F ⟨0, h0F⟩
    obtain ⟨Θ, hiΘ, hcard⟩ := (Finset.mem_filter.mp hn_mem).2
    refine ⟨Θ, hiΘ, fun Θ' hiΘ' ↦ ?_⟩
    have hΘ'F : Θ'.card ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN Θ' hiΘ')), Θ', hiΘ', rfl⟩
    exact hcard ▸ Finset.le_max' F Θ'.card hΘ'F
  let Φ : I → Finset X := fun i ↦ if hi : i ∈ p ∅ then Classical.choose (hmax i hi) else ∅
  refine ⟨Φ, fun i hi0 ↦ ?_, fun x i hix ↦ ?_⟩
  · simpa [Φ, hi0] using (Classical.choose_spec (hmax i hi0)).1
  · have hi0 : i ∈ p ∅ := hp_anti (Finset.empty_subset {x}) hix
    have hspec := Classical.choose_spec (hmax i hi0)
    have hiΦ : i ∈ p (Φ i) := by simpa [Φ, hi0] using hspec.1
    have hmaxΦ : ∀ Θ' : Finset X, i ∈ p Θ' → Θ'.card ≤ (Φ i).card := by
      simpa [Φ, hi0] using hspec.2
    have hi_union : i ∈ p (Φ i ∪ {x}) := (isConsistentPossibility_iff.mp hp_cons) ⟨hiΦ, hix⟩
    have hcard_le : (Φ i ∪ {x}).card ≤ (Φ i).card := hmaxΦ (Φ i ∪ {x}) hi_union
    have hunion_eq : Φ i = Φ i ∪ {x} :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard_le
    rw [hunion_eq]
    exact Finset.mem_union_right (Φ i) (Finset.mem_singleton_self x)

/-- **Actualization Theorem**: Every consistent, locally finite possibility function `p` for an
ultrafilter `U : Ultrafilter I` admits an actualization `Φ : I → Finset X`. -/
theorem exists_actualization_of_consistent_locallyFinite {U : Ultrafilter I}
    {p : Finset X → Set I} (hp : IsPossibility U p) (hp_cons : IsConsistentPossibility p)
    (hp_loc : IsLocallyFinitePossibility p) :
    ∃ Φ : I → Finset X, IsActualization U p Φ := by
  obtain ⟨Φ, hΦ_mem, hΦ_cov⟩ :=
    exists_maximal_choice_of_consistent_locallyFinite hp.antitone hp_cons hp_loc
  exact ⟨Φ, Filter.mem_of_superset (hp.mem ∅) hΦ_mem,
    fun x ↦ Filter.mem_of_superset (hp.mem {x}) (fun i hi ↦ hΦ_cov x i hi)⟩

/-- **Strict Actualization Theorem**: Every consistent, locally finite possibility function `p` for
`U : Ultrafilter I` satisfying `p ∅ = Set.univ` admits a strict actualization `Φ : I → Finset X`. -/
theorem exists_strictActualization_of_consistent_locallyFinite {U : Ultrafilter I}
    {p : Finset X → Set I} (hp : IsPossibility U p) (hp_cons : IsConsistentPossibility p)
    (hp_loc : IsLocallyFinitePossibility p) (hp0 : p ∅ = Set.univ) :
    ∃ Φ : I → Finset X, IsStrictActualization U p Φ := by
  obtain ⟨Φ, hΦ_mem, hΦ_cov⟩ :=
    exists_maximal_choice_of_consistent_locallyFinite hp.antitone hp_cons hp_loc
  refine ⟨Φ, fun i ↦ hΦ_mem i (hp0 ▸ Set.mem_univ i),
    fun x ↦ Filter.mem_of_superset (hp.mem {x}) (fun i hi ↦ hΦ_cov x i hi)⟩

/-- Combined actualization theorem: every possibility function `p : Finset X → Set I` for a
countably incomplete `PaperLib.Filter.toSublattice (Filter.cofinite : Filter X)`-good ultrafilter
`U` admits an actualization `Φ : I → Finset X`. -/
theorem exists_actualization_of_isSeqCountablyIncomplete_isGood {U : Ultrafilter I}
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsGood (U : Filter I)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter X)))
    {p : Finset X → Set I} (hp : IsPossibility U p) :
    ∃ Φ : I → Finset X, IsActualization U p Φ := by
  obtain ⟨q₁, hq₁_sub, -, hq₁_poss, hq₁_loc⟩ :=
    exists_locallyFinite_possibility_of_isSeqCountablyIncomplete hU_inc hp
  obtain ⟨q₂, hq₂_sub, hq₂_poss, hq₂_cons⟩ :=
    exists_consistent_possibility_of_isGood hU_good hq₁_poss
  obtain ⟨Φ, hΦ⟩ := exists_actualization_of_consistent_locallyFinite hq₂_poss hq₂_cons
    (hq₁_loc.mono hq₂_sub)
  exact ⟨Φ, hΦ.mono fun Θ ↦ (hq₂_sub Θ).trans (hq₁_sub Θ)⟩

private lemma range_mem_hyperfilter_nat (Θ : Finset ℕ) :
    {k : ℕ | ∀ x ∈ Θ, x < k} ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
  refine Filter.hyperfilter_le_cofinite (Filter.mem_cofinite.mpr ?_)
  refine (Set.finite_le_nat (Θ.sup id)).subset ?_
  intro k hk
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hk
  obtain ⟨x, hxΘ, hkx⟩ := hk
  exact hkx.trans (Finset.le_sup (f := id) hxΘ)

/-- Positive nontrivial witness: over `Filter.hyperfilter ℕ`, the possibility function
`p Θ = {k : ℕ | ∀ x ∈ Θ, x < k}` is consistent, locally finite, satisfies `p ∅ = Set.univ`, and
admits a strict actualization `Φ k = Finset.range k`. -/
theorem exists_nontrivial_strictActualization :
    ∃ (I X : Type) (U : Ultrafilter I) (p : Finset X → Set I) (Φ : I → Finset X),
      Nontrivial I ∧ Nontrivial X ∧ PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I) ∧
        IsPossibility U p ∧ IsConsistentPossibility p ∧ IsLocallyFinitePossibility p ∧
        p ∅ = Set.univ ∧ IsStrictActualization U p Φ := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let p : Finset ℕ → Set ℕ := fun Θ ↦ {k : ℕ | ∀ x ∈ Θ, x < k}
  have hp_poss : IsPossibility U p :=
    ⟨range_mem_hyperfilter_nat, fun Θ₁ Θ₂ h₁₂ k hk x hx ↦ hk x (h₁₂ hx)⟩
  have hp_cons : IsConsistentPossibility p :=
    isConsistentPossibility_iff.mpr fun Θ₁ Θ₂ k ⟨hk₁, hk₂⟩ x hx ↦ by
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact hk₁ x hx₁
      · exact hk₂ x hx₂
  have hp_loc : IsLocallyFinitePossibility p := fun k ↦ ⟨k, fun Θ hΘ ↦ by
    have hsub : Θ ⊆ Finset.range k := fun x hx ↦ Finset.mem_range.mpr (hΘ x hx)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range k)⟩
  have hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter ℕ) :=
    PaperLib.Filter.isSeqCountablyIncomplete_cofinite_of_infinite_countable.mono
      Filter.hyperfilter_le_cofinite
  refine ⟨ℕ, ℕ, U, p, Finset.range, inferInstance, inferInstance, hU_inc, hp_poss, hp_cons, hp_loc,
    by ext k; simp [p], fun k x hx ↦ Finset.mem_range.mp hx, fun x ↦ ?_⟩
  refine Filter.mem_of_superset (range_mem_hyperfilter_nat {x}) fun k hk ↦ ?_
  exact Finset.mem_range.mpr (hk x (Finset.mem_singleton_self x))

/-- Counterexample showing sharpness of `p ∅ = Set.univ` in
`Filter.exists_strictActualization_of_consistent_locallyFinite`: over `Filter.hyperfilter ℕ`, the
consistent, locally finite possibility function `p Θ = {k : ℕ | 1 ≤ k ∧ ∀ x ∈ Θ, x < k}` admits
no strict actualization. -/
theorem exists_consistent_locallyFinite_not_strictActualizable :
    ∃ (I X : Type) (U : Ultrafilter I) (p : Finset X → Set I),
      Nontrivial I ∧ Nontrivial X ∧ PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I) ∧
        IsPossibility U p ∧ IsConsistentPossibility p ∧ IsLocallyFinitePossibility p ∧
        p ∅ ≠ Set.univ ∧ ¬ ∃ Φ, IsStrictActualization U p Φ := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let p : Finset ℕ → Set ℕ := fun Θ ↦ {k : ℕ | 1 ≤ k ∧ ∀ x ∈ Θ, x < k}
  have hge1 : {k : ℕ | 1 ≤ k} ∈ U := by
    refine Filter.hyperfilter_le_cofinite (Filter.mem_cofinite.mpr ?_)
    have hcompl : {k : ℕ | 1 ≤ k}ᶜ = {k : ℕ | k < 1} := by
      ext k
      simp
    rw [hcompl]
    exact Set.finite_lt_nat 1
  have hp_mem : ∀ Θ, p Θ ∈ U := fun Θ ↦ Filter.inter_mem hge1 (range_mem_hyperfilter_nat Θ)
  have hp_poss : IsPossibility U p :=
    ⟨hp_mem, fun Θ₁ Θ₂ h₁₂ k ⟨hk₁, hk⟩ ↦ ⟨hk₁, fun x hx ↦ hk x (h₁₂ hx)⟩⟩
  have hp_cons : IsConsistentPossibility p :=
    isConsistentPossibility_iff.mpr fun Θ₁ Θ₂ k ⟨⟨hk₁, h₁⟩, ⟨_, h₂⟩⟩ ↦
      ⟨hk₁, fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact h₁ x hx₁
        · exact h₂ x hx₂⟩
  have hp_loc : IsLocallyFinitePossibility p := fun k ↦ ⟨k, fun Θ ⟨_, hΘ⟩ ↦ by
    have hsub : Θ ⊆ Finset.range k := fun x hx ↦ Finset.mem_range.mpr (hΘ x hx)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range k)⟩
  have hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter ℕ) :=
    PaperLib.Filter.isSeqCountablyIncomplete_cofinite_of_infinite_countable.mono
      Filter.hyperfilter_le_cofinite
  have hp0_ne : p ∅ ≠ Set.univ := fun h ↦ by
    have h0 : (0 : ℕ) ∈ p ∅ := h ▸ Set.mem_univ 0
    exact Nat.not_succ_le_zero 0 h0.1
  refine ⟨ℕ, ℕ, U, p, inferInstance, inferInstance, hU_inc, hp_poss, hp_cons, hp_loc, hp0_ne,
    ?_⟩
  rintro ⟨Φ, hΦ⟩
  exact Nat.not_succ_le_zero 0 (hΦ.1 0).1

end Possibility

end Filter

/-! ### Type Possibilities and Keisler's Good Ultraproduct Saturation Theorem -/

namespace FirstOrder.Language.Ultraproduct

section TypePossibility

variable {L : Language.{u₁, u₂}} {I : Type u} {A : I → Type v} [∀ i, L.Structure (A i)]

/-- Given parameter representatives `f : J → ∀ i, A i` and a partial $1$-type
`p : Set (L.Formula (J ⊕ Unit))`, `FirstOrder.Language.Ultraproduct.typePossibility f p` maps
each finite subset `Θ : Finset p` to the set of coordinates `i : I` where `Θ` is simultaneously
realizable in `A i` over `fun j ↦ f j i`. -/
def typePossibility {J : Type w} (f : J → ∀ i, A i) (p : Set (L.Formula (J ⊕ Unit))) :
    Finset p → Set I :=
  fun Θ ↦ {i : I | ∃ m : A i, ∀ φ ∈ Θ, φ.val.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ m))}

/-- Definitional unfolding of `FirstOrder.Language.Ultraproduct.typePossibility`. -/
theorem typePossibility_def {J : Type w} (f : J → ∀ i, A i) (p : Set (L.Formula (J ⊕ Unit))) :
    typePossibility f p =
      fun Θ ↦ {i : I | ∃ m : A i, ∀ φ ∈ Θ,
        φ.val.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ m))} :=
  rfl

/-- Membership characterization for `FirstOrder.Language.Ultraproduct.typePossibility`. -/
@[simp, grind =]
theorem mem_typePossibility_iff {J : Type w} {f : J → ∀ i, A i}
    {p : Set (L.Formula (J ⊕ Unit))} {Θ : Finset p} {i : I} :
    i ∈ typePossibility f p Θ ↔
      ∃ m : A i, ∀ φ ∈ Θ, φ.val.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ m)) :=
  Iff.rfl

/-- At the empty finite subset `∅`, `FirstOrder.Language.Ultraproduct.typePossibility` equals
`Set.univ` whenever every fiber `A i` is nonempty. -/
@[simp]
theorem typePossibility_empty [∀ i, Nonempty (A i)] {J : Type w} (f : J → ∀ i, A i)
    (p : Set (L.Formula (J ⊕ Unit))) :
    typePossibility f p ∅ = Set.univ := by
  ext i
  simp only [mem_typePossibility_iff, Finset.notMem_empty, false_implies, Set.mem_univ, iff_true]
  exact ⟨Classical.arbitrary (A i), fun _ ↦ trivial⟩

/-- If a partial $1$-type `p` is finitely satisfiable over the parameter tuple
`j ↦ (f j : (U : Filter I).Product A)` in the ultraproduct, then
`FirstOrder.Language.Ultraproduct.typePossibility f p` is a possibility function for `U`. -/
theorem isPossibility_typePossibility [∀ i, Nonempty (A i)] (U : Ultrafilter I)
    {J : Type w} {f : J → ∀ i, A i} {p : Set (L.Formula (J ⊕ Unit))}
    (hp : L.IsFinitelySatisfiableOver (fun j ↦ (f j : (U : Filter I).Product A)) p) :
    Filter.IsPossibility U (typePossibility f p) := by
  classical
  refine ⟨fun Θ ↦ ?_, fun Θ₁ Θ₂ h₁₂ i hi ↦ ?_⟩
  · let s : Finset (L.Formula (J ⊕ Unit)) := Θ.image Subtype.val
    have hs : (↑s : Set (L.Formula (J ⊕ Unit))) ⊆ p := by
      intro ψ hψ
      rcases Finset.mem_image.mp hψ with ⟨φ, _, rfl⟩
      exact φ.property
    obtain ⟨x, hx⟩ := hp s hs
    obtain ⟨g, hg⟩ := Quotient.exists_rep (x ())
    have hx_eq : x = fun _ : Unit ↦ (g : (U : Filter I).Product A) :=
      funext fun _ ↦ hg.symm
    let fg : J ⊕ Unit → ∀ i, A i := Sum.elim f (fun _ : Unit ↦ g)
    have h_ev : ∀ φ ∈ Θ, ∀ᶠ i in (U : Filter I),
        φ.val.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i)) := by
      intro φ hφ
      have hreal : φ.val.Realize (Sum.elim (fun j ↦ (f j : (U : Filter I).Product A))
          (fun _ : Unit ↦ (g : (U : Filter I).Product A))) := by
        have hmem : φ.val ∈ s := Finset.mem_image.mpr ⟨φ, hφ, rfl⟩
        simpa [hx_eq] using hx φ.val hmem
      have hcast :
          (fun v : J ⊕ Unit ↦ (fg v : (U : Filter I).Product A)) =
            Sum.elim (fun j ↦ (f j : (U : Filter I).Product A))
              (fun _ : Unit ↦ (g : (U : Filter I).Product A)) := by
        ext (j | _) <;> rfl
      rw [← hcast, Ultraproduct.realize_formula_cast (M := A) (u := U)] at hreal
      refine hreal.mono fun i hi ↦ ?_
      have hi_eq : (fun v : J ⊕ Unit ↦ fg v i) =
          Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i) := by
        ext (j | _) <;> rfl
      rwa [hi_eq] at hi
    have hall : ∀ᶠ i in (U : Filter I),
        ∀ φ ∈ Θ, φ.val.Realize (Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i)) :=
      (Filter.eventually_all_finset Θ).mpr h_ev
    exact hall.mono fun i hi ↦ ⟨g i, hi⟩
  · obtain ⟨m, hm⟩ := mem_typePossibility_iff.mp hi
    exact mem_typePossibility_iff.mpr ⟨m, fun φ hφ ↦ hm φ (h₁₂ hφ)⟩

/-- Every actualization `Φ` of `FirstOrder.Language.Ultraproduct.typePossibility f p` modulo `U`
produces an element `c : (U : Filter I).Product A` simultaneously realizing all formulas of `p` over
`j ↦ (f j : (U : Filter I).Product A)`. -/
theorem exists_realize_of_isActualization [∀ i, Nonempty (A i)] {U : Ultrafilter I}
    {J : Type w} {f : J → ∀ i, A i} {p : Set (L.Formula (J ⊕ Unit))} {Φ : I → Finset p}
    (hΦ : Filter.IsActualization U (typePossibility f p) Φ) :
    ∃ c : (U : Filter I).Product A,
      ∀ φ ∈ p, φ.Realize
        (Sum.elim (fun j ↦ (f j : (U : Filter I).Product A)) (fun _ : Unit ↦ c)) := by
  classical
  let g : ∀ i, A i := fun i ↦
    if hi : i ∈ typePossibility f p (Φ i) then Classical.choose hi
    else Classical.arbitrary (A i)
  let fg : J ⊕ Unit → ∀ i, A i := Sum.elim f (fun _ : Unit ↦ g)
  refine ⟨(g : (U : Filter I).Product A), fun φ hφ ↦ ?_⟩
  have hcast :
      (fun v : J ⊕ Unit ↦ (fg v : (U : Filter I).Product A)) =
        Sum.elim (fun j ↦ (f j : (U : Filter I).Product A))
          (fun _ : Unit ↦ (g : (U : Filter I).Product A)) := by
    ext (j | _) <;> rfl
  rw [← hcast, Ultraproduct.realize_formula_cast (M := A) (u := U)]
  refine (hΦ.1.and (hΦ.2 ⟨φ, hφ⟩)).mono fun i ⟨hi_poss, hφ_mem⟩ ↦ ?_
  have hg_spec := Classical.choose_spec hi_poss
  have hi_eq : (fun v : J ⊕ Unit ↦ fg v i) =
      Sum.elim (fun j ↦ f j i) (fun _ : Unit ↦ g i) := by
    ext (j | _) <;> rfl
  have hg_eq : g i = Classical.choose hi_poss := dite_eq_left hi_poss
  rw [hi_eq, hg_eq]
  exact hg_spec ⟨φ, hφ⟩ hφ_mem

end TypePossibility

end FirstOrder.Language.Ultraproduct

namespace Ultrafilter

open Cardinal FirstOrder FirstOrder.Language

section KeislerSaturation

private lemma formula_card_le_lift_of_le {L : Language.{u₁, u₂}}
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u₁ u₂} κ)
    {J : Type w} (hJ : #J ≤ κ) (p : Set (L.Formula (J ⊕ Unit))) :
    Nonempty (↥p ↪ κ.ord.ToType) := by
  have hJUnit : #(J ⊕ Unit) ≤ κ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_uzero, Cardinal.mk_fintype, Fintype.card_unique,
      Nat.cast_one, Cardinal.lift_one]
    exact Cardinal.add_le_of_le hκ hJ (Cardinal.one_le_aleph0.trans hκ)
  have h_sub_le : #↥p ≤ #(Σ n, L.BoundedFormula (J ⊕ Unit) n) :=
    (Cardinal.mk_subtype_le (· ∈ p)).trans
      (Cardinal.mk_le_of_injective
        (f := fun φ : L.Formula (J ⊕ Unit) ↦ (⟨0, φ⟩ : Σ n, L.BoundedFormula (J ⊕ Unit) n))
        fun _ _ h ↦ by cases h; rfl)
  have h_bf_le : #(Σ n, L.BoundedFormula (J ⊕ Unit) n) ≤
      max ℵ₀ (Cardinal.lift.{max u₁ u₂} #(J ⊕ Unit) + Cardinal.lift.{w} L.card) :=
    BoundedFormula.card_le
  have h_lift_κ : (ℵ₀ : Cardinal.{max u₁ u₂ w}) ≤ Cardinal.lift.{max u₁ u₂} κ := by
    simpa using Cardinal.lift_le.{max u₁ u₂}.mpr hκ
  have h_sum_le :
      Cardinal.lift.{max u₁ u₂} #(J ⊕ Unit) + Cardinal.lift.{w} L.card ≤
        Cardinal.lift.{max u₁ u₂} κ :=
    Cardinal.add_le_of_le h_lift_κ (Cardinal.lift_le.mpr hJUnit) hL
  have h_p_le : #↥p ≤ #(ULift.{max u₁ u₂} κ.ord.ToType) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_ord_toType]
    exact h_sub_le.trans (h_bf_le.trans (max_le h_lift_κ h_sum_le))
  obtain ⟨e⟩ := (Cardinal.le_def ↥p (ULift.{max u₁ u₂} κ.ord.ToType)).mp h_p_le
  exact ⟨e.trans Equiv.ulift.toEmbedding⟩

/-- **Keisler's Good Ultrafilter Saturation Theorem (Cardinal-Bound Form)**: Let `κ ≥ ℵ₀` be an
infinite cardinal in the ultraproduct universe, let `U : Ultrafilter I` be countably incomplete
and good for `PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)`, and suppose
`Cardinal.lift.{max u v} L.card ≤ Cardinal.lift.{max u₁ u₂} κ`. Then for any family
`A : I → Type v` of nonempty `L`-structures, the ultraproduct `(U : Filter I).Product A` is
`(Order.succ κ)`-saturated. -/
theorem isLambdaSaturated_ultraproduct_of_le {L : Language.{u₁, u₂}} {I : Type u}
    {U : Ultrafilter I} (A : I → Type v) [∀ i, Nonempty (A i)] [∀ i, L.Structure (A i)]
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsGood (U : Filter I)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)))
    (hL : Cardinal.lift.{max u v} L.card ≤ Cardinal.lift.{max u₁ u₂} κ) :
    L.IsLambdaSaturated ((U : Filter I).Product A) (Order.succ κ) := by
  rw [isLambdaSaturated_iff_forall_isFinitelySatisfiableOver]
  intro J hJ a p hp
  classical
  let f : J → ∀ i, A i := fun j ↦ Quotient.out (a j)
  have hf_eq : (fun j ↦ (f j : (U : Filter I).Product A)) = a :=
    funext fun j ↦ Quotient.out_eq (a j)
  have hp_f : L.IsFinitelySatisfiableOver (fun j ↦ (f j : (U : Filter I).Product A)) p :=
    hf_eq.symm ▸ hp
  have hp_poss := Ultraproduct.isPossibility_typePossibility U hp_f
  obtain ⟨e⟩ := formula_card_le_lift_of_le hκ hL (Order.lt_succ_iff.mp hJ) p
  have hU_p :
      PaperLib.Filter.IsGood (U : Filter I)
        (PaperLib.Filter.toSublattice (Filter.cofinite : Filter ↥p)) :=
    PaperLib.Filter.isGood_iff.mpr
      ((PaperLib.Filter.isGood_iff.mp hU_good).powcof_of_embedding e)
  obtain ⟨Φ, hΦ⟩ :=
    Filter.exists_actualization_of_isSeqCountablyIncomplete_isGood hU_inc hU_p hp_poss
  obtain ⟨c, hc⟩ := Ultraproduct.exists_realize_of_isActualization hΦ
  exact ⟨c, fun φ hφ ↦ hf_eq ▸ hc φ hφ⟩

/-- **Keisler's Good Ultrafilter Saturation Theorem**: Let `κ ≥ ℵ₀` be an infinite cardinal in the
ultraproduct universe, let `U : Ultrafilter I` be countably incomplete and good for
`PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)`, and suppose
`Cardinal.lift.{max u v} L.card < Order.succ (Cardinal.lift.{max u₁ u₂} κ)`. Then for any family
`A : I → Type v` of nonempty `L`-structures, the ultraproduct `(U : Filter I).Product A` is
`(Order.succ κ)`-saturated. -/
theorem isLambdaSaturated_ultraproduct {L : Language.{u₁, u₂}} {I : Type u}
    {U : Ultrafilter I} (A : I → Type v) [∀ i, Nonempty (A i)] [∀ i, L.Structure (A i)]
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsGood (U : Filter I)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)))
    (hL : Cardinal.lift.{max u v} L.card < Order.succ (Cardinal.lift.{max u₁ u₂} κ)) :
    L.IsLambdaSaturated ((U : Filter I).Product A) (Order.succ κ) :=
  isLambdaSaturated_ultraproduct_of_le A hκ hU_inc hU_good (Order.lt_succ_iff.mp hL)

/-- **Keisler's Good Ultrafilter Saturation Theorem (`IsKappaGood` Form)**: Any ultraproduct of
nonempty `L`-structures along a countably incomplete `(Order.succ κ)`-good ultrafilter (with
`κ ≥ ℵ₀` and `|L| < (κ)⁺`) is `(Order.succ κ)`-saturated. -/
theorem isLambdaSaturated_ultraproduct_of_isKappaGood {L : Language.{u₁, u₂}} {I : Type u}
    {U : Ultrafilter I} (A : I → Type v) [∀ i, Nonempty (A i)] [∀ i, L.Structure (A i)]
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ))
    (hL : Cardinal.lift.{max u v} L.card < Order.succ (Cardinal.lift.{max u₁ u₂} κ)) :
    L.IsLambdaSaturated ((U : Filter I).Product A) (Order.succ κ) :=
  isLambdaSaturated_ultraproduct A hκ hU_inc (PaperLib.Filter.isKappaGood_succ_iff.mp hU_good) hL

/-- Cardinal-bound (`≤`) variant of `Ultrafilter.isLambdaSaturated_ultraproduct_of_isKappaGood`. -/
theorem isLambdaSaturated_ultraproduct_of_isKappaGood_of_le {L : Language.{u₁, u₂}} {I : Type u}
    {U : Ultrafilter I} (A : I → Type v) [∀ i, Nonempty (A i)] [∀ i, L.Structure (A i)]
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ))
    (hL : Cardinal.lift.{max u v} L.card ≤ Cardinal.lift.{max u₁ u₂} κ) :
    L.IsLambdaSaturated ((U : Filter I).Product A) (Order.succ κ) :=
  isLambdaSaturated_ultraproduct_of_le A hκ hU_inc
    (PaperLib.Filter.isKappaGood_succ_iff.mp hU_good) hL

/-- **Keisler's Saturation Theorem for Ultrapowers (`IsGood` Form)**: For any `L`-structure `M`
(possibly empty), countably incomplete
`PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)`-good ultrafilter `U`, and
`κ ≥ ℵ₀` with `|L| < (κ)⁺`, the ultrapower `FirstOrder.Language.Ultrapower U M` is
`(Order.succ κ)`-saturated. -/
theorem isLambdaSaturated_ultrapower_of_isGood {L : Language.{u₁, u₂}} {I : Type u}
    {U : Ultrafilter I} (M : Type v) [L.Structure M]
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsGood (U : Filter I)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)))
    (hL : Cardinal.lift.{max u v} L.card < Order.succ (Cardinal.lift.{max u₁ u₂} κ)) :
    L.IsLambdaSaturated (Ultrapower U M) (Order.succ κ) := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · have : IsEmpty (Ultrapower U M) :=
      ⟨fun x ↦ Quotient.inductionOn x fun f ↦
        hE.false (f (U.nonempty_of_mem Filter.univ_mem).some)⟩
    exact IsLambdaSaturated.of_finite (Order.succ κ)
  · exact isLambdaSaturated_ultraproduct (fun _ : I ↦ M) hκ hU_inc hU_good hL

/-- **Keisler's Saturation Theorem for Ultrapowers (`IsKappaGood` Form)**: For any `L`-structure `M`
(possibly empty), countably incomplete `(Order.succ κ)`-good ultrafilter `U`, and `κ ≥ ℵ₀` with
`|L| < (κ)⁺`, the ultrapower `FirstOrder.Language.Ultrapower U M` is `(Order.succ κ)`-saturated. -/
theorem isLambdaSaturated_ultrapower_of_isKappaGood {L : Language.{u₁, u₂}} {I : Type u}
    {U : Ultrafilter I} (M : Type v) [L.Structure M]
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ)
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I))
    (hU_good : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ))
    (hL : Cardinal.lift.{max u v} L.card < Order.succ (Cardinal.lift.{max u₁ u₂} κ)) :
    L.IsLambdaSaturated (Ultrapower U M) (Order.succ κ) :=
  isLambdaSaturated_ultrapower_of_isGood M hκ hU_inc
    (PaperLib.Filter.isKappaGood_succ_iff.mp hU_good) hL

/-- **Unconditional `ℵ₁`-Saturation of Countably Incomplete Ultraproducts**: For any language `L`
with countably many symbols, any countably incomplete ultrafilter `U : Ultrafilter I`, and any
family `A : I → Type v` of nonempty `L`-structures, the ultraproduct `(U : Filter I).Product A` is
`ℵ₁`-saturated. -/
theorem isLambdaSaturated_ultraproduct_aleph_one_of_isSeqCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (A : I → Type v) [∀ i, Nonempty (A i)] [∀ i, L.Structure (A i)]
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I)) :
    L.IsLambdaSaturated ((U : Filter I).Product A) ℵ₁ := by
  have hL : Cardinal.lift.{max u v} L.card ≤
      Cardinal.lift.{max u₁ u₂} (ℵ₀ : Cardinal.{max u v}) := by
    have hL_le : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
    simpa using Cardinal.lift_le.{max u v}.mpr hL_le
  rw [← Cardinal.succ_aleph0]
  exact isLambdaSaturated_ultraproduct_of_isKappaGood_of_le A le_rfl hU_inc
    (PaperLib.Filter.isKappaGood_aleph_one (U : Filter I)) hL

/-- **Unconditional `ℵ₁`-Saturation of Countably Incomplete Ultrapowers**: For any language `L`
with countably many symbols, any countably incomplete ultrafilter `U : Ultrafilter I`, and any
`L`-structure `M` (possibly empty), the ultrapower `FirstOrder.Language.Ultrapower U M` is
`ℵ₁`-saturated. -/
theorem isLambdaSaturated_ultrapower_aleph_one_of_isSeqCountablyIncomplete
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (M : Type v) [L.Structure M]
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I)) :
    L.IsLambdaSaturated (Ultrapower U M) ℵ₁ := by
  have hL : Cardinal.lift.{max u v} L.card <
      Order.succ (Cardinal.lift.{max u₁ u₂} (ℵ₀ : Cardinal.{max u v})) := by
    have hL_le : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
    have h_lift : Cardinal.lift.{max u v} L.card ≤
        Cardinal.lift.{max u₁ u₂} (ℵ₀ : Cardinal.{max u v}) := by
      simpa using Cardinal.lift_le.{max u v}.mpr hL_le
    exact Order.lt_succ_iff.mpr h_lift
  rw [← Cardinal.succ_aleph0]
  exact isLambdaSaturated_ultrapower_of_isKappaGood M le_rfl hU_inc
    (PaperLib.Filter.isKappaGood_aleph_one (U : Filter I)) hL

end KeislerSaturation

section Witnesses

/-- Empty-language structure on `ℕ` used for the positive and sharpness witnesses below. -/
local instance instEmptyStructureNat : Language.empty.Structure ℕ :=
  Language.emptyStructure

/-- Positive witness: over `Language.empty`, the ultraproduct of `ℕ` modulo `Filter.hyperfilter ℕ`
is `ℵ₁`-saturated. -/
theorem isLambdaSaturated_ultraproduct_hyperfilter_nat_aleph_one :
    Language.empty.IsLambdaSaturated
      ((Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) ℵ₁ :=
  isLambdaSaturated_ultraproduct_aleph_one_of_isSeqCountablyIncomplete (fun _ : ℕ ↦ ℕ)
    (PaperLib.Filter.isSeqCountablyIncomplete_cofinite_of_infinite_countable.mono
      Filter.hyperfilter_le_cofinite)

/-- Positive nontrivial witness for Keisler's saturation theorem: there exists a nontrivial
countably incomplete ultrafilter `U` on a nontrivial index set and a nontrivial structure family `A`
whose ultraproduct is `ℵ₁`-saturated over `Language.empty`. -/
theorem exists_nontrivial_isLambdaSaturated_ultraproduct :
    ∃ (I : Type) (U : Ultrafilter I) (A : I → Type) (_ : ∀ i, Language.empty.Structure (A i)),
      Nontrivial I ∧ (∀ i, Nontrivial (A i)) ∧
        PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I) ∧
        Language.empty.IsLambdaSaturated ((U : Filter I).Product A) ℵ₁ :=
  ⟨ℕ, Filter.hyperfilter ℕ, fun _ ↦ ℕ, fun _ ↦ Language.emptyStructure, inferInstance,
    fun _ ↦ inferInstance,
    PaperLib.Filter.isSeqCountablyIncomplete_cofinite_of_infinite_countable.mono
      Filter.hyperfilter_le_cofinite,
    isLambdaSaturated_ultraproduct_hyperfilter_nat_aleph_one⟩

/-- Sharpness witness for countable incompleteness: for every cardinal `κ ≥ ℵ₀`, the principal
ultrafilter `pure 0 : Ultrafilter ℕ` is good for
`PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)` (and `(Order.succ κ)`-good)
and satisfies `L.card < (κ)⁺` over `Language.empty`, yet its ultraproduct of `ℕ` fails to be
`(Order.succ κ)`-saturated. -/
theorem not_isLambdaSaturated_ultraproduct_pure_nat (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    PaperLib.Filter.IsGood ((pure 0 : Ultrafilter ℕ) : Filter ℕ)
        (PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)) ∧
      PaperLib.Filter.IsKappaGood ((pure 0 : Ultrafilter ℕ) : Filter ℕ) (Order.succ κ) ∧
      Cardinal.lift.{0} Language.empty.card < Order.succ (Cardinal.lift.{0} κ) ∧
      ¬ Language.empty.IsLambdaSaturated
        (((pure 0 : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) (Order.succ κ) := by
  refine ⟨PaperLib.Filter.isGood_pure 0 _, PaperLib.Filter.isKappaGood_pure 0 _, ?_,
    fun hsat ↦ ?_⟩
  · rw [Language.card_empty, Cardinal.lift_zero, Order.lt_succ_iff]
    exact zero_le
  · let P := ((pure 0 : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)
    let e₀ : P ≃ ℕ :=
      { toFun := Quotient.lift (fun f ↦ f 0) fun f g h ↦ by
          simpa using (Filter.eventually_pure.mp h)
        invFun := fun n ↦ (fun _ : ℕ ↦ n : P)
        left_inv := fun x ↦ Quotient.inductionOn x fun _ ↦
          Quotient.sound' (Filter.eventually_pure.mpr rfl)
        right_inv := fun _ ↦ rfl }
    let e : P ≃[Language.empty] ℕ := { toEquiv := e₀ }
    have hsat_nat : Language.empty.IsLambdaSaturated ℕ (Order.succ κ) :=
      e.isLambdaSaturated_iff.mp hsat
    exact not_isLambdaSaturated_empty_nat_succ_aleph0
      (hsat_nat.mono (Order.succ_le_succ hκ))

/-- Existential sharpness witness showing that countable incompleteness cannot be omitted from
Keisler's good ultrafilter saturation theorem. -/
theorem exists_isGood_pure_not_isLambdaSaturated_ultraproduct :
    ∃ (I : Type) (U : Ultrafilter I) (A : I → Type) (_ : ∀ i, Language.empty.Structure (A i))
      (κ : Cardinal.{0}),
      Nontrivial I ∧ (∀ i, Nontrivial (A i)) ∧ ℵ₀ ≤ κ ∧
        PaperLib.Filter.IsGood (U : Filter I)
          (PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)) ∧
        ¬ Language.empty.IsLambdaSaturated ((U : Filter I).Product A) (Order.succ κ) := by
  obtain ⟨hgood, -, -, hnot⟩ := not_isLambdaSaturated_ultraproduct_pure_nat ℵ₀ le_rfl
  exact ⟨ℕ, pure 0, fun _ ↦ ℕ, fun _ ↦ Language.emptyStructure, ℵ₀, inferInstance,
    fun _ ↦ inferInstance, le_rfl, hgood, hnot⟩

end Witnesses

end Ultrafilter
