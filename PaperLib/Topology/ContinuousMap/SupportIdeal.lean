module

public import PaperLib.Topology.Separation.PSpace
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Ideals of Closed Sets, Support Ideals, and Vanishing Subrings

General theory of ideals of closed sets (`TopologicalSpace.ClosedSetIdeal`), local $\mathcal{P}$
spaces (`TopologicalSpace.IsLocallyIn`), bounded subsets (`TopologicalSpace.IsBoundedSubset`),
locally pseudocompact spaces (`TopologicalSpace.IsLocallyPseudocompact`), the real support ideal
`ContinuousMap.supportIdeal` ($C_{\mathcal{P}}(X)$), and the vanishing-at-$\mathcal{P}$ subring
`ContinuousMap.vanishingSubring` ($C_\infty^{\mathcal{P}}(X)$), together with:
- Acharyya--Chattopadhyay--Rooj characterization of Noetherian/Artinian support ideals and
  vanishing subrings (`ContinuousMap.supportIdeal_noetherian_tfae`),
- Gillman--Jerison primality criterion for $z$-ideals and primality of $C_{\mathcal{P}}(X)$
  (`ContinuousMap.isPrime_of_isZIdeal_iff`, `ContinuousMap.isPrime_supportIdeal_iff`),
- Mandelker's theorem (`ContinuousMap.isBoundedSubset_tsupport_iff_isPseudocompact`,
  `TopologicalSpace.isLocallyPseudocompact_iff_isLocallyIn_bounded`), and
- Azarpanah--Soundararajan / Acharyya--Ghosh ideal characterization of $C_\infty(X)$
  (`ContinuousMap.isIdeal_vanishingCompact_iff_isPseudocompact`).

## Main declarations

- `TopologicalSpace.ClosedSetIdeal`, `ClosedSetIdeal.compact`, `ClosedSetIdeal.bounded`,
  `TopologicalSpace.IsBoundedSubset`, `TopologicalSpace.IsLocallyIn`,
  `TopologicalSpace.isLocallyIn_compact_iff_locallyCompactSpace`,
  `TopologicalSpace.IsLocallyPseudocompact`.
- `ContinuousMap.tsupport_eq_closure_compl_zeroSet`, `ContinuousMap.supportIdeal`,
  `ContinuousMap.isZIdeal_supportIdeal`, `ContinuousMap.isZeroSetZIdeal_supportIdeal`,
  `ContinuousMap.vanishingSubring`, `ContinuousMap.supportIdeal_le_vanishingSubring`,
  `ContinuousMap.mem_vanishingSubring_compact_iff_forall_nat`,
  `ContinuousMap.mem_vanishingSubring_compact_iff_tendsto_cocompact`.
- `ContinuousMap.supportIdeal_noetherian_tfae`, `ContinuousMap.isNoetherianRing_iff_finite`,
  `ContinuousMap.isArtinianRing_iff_finite`.
- `ContinuousMap.isPrime_of_isZIdeal_iff`, `ContinuousMap.isPrime_supportIdeal_iff`,
  `ContinuousMap.isPrime_supportIdeal_bounded_iff`.
- `ContinuousMap.isBoundedSubset_tsupport_iff_isPseudocompact`,
  `ContinuousMap.mem_supportIdeal_bounded_iff_isPseudocompact`,
  `TopologicalSpace.isLocallyPseudocompact_iff_isLocallyIn_bounded`,
  `Real.isBoundedSubset_Ioo_zero_one`, `Real.not_isPseudocompact_Ioo_zero_one`.
- `ContinuousMap.isIdeal_vanishingCompact_iff_isPseudocompact`,
  `ContinuousMap.exists_ideal_eq_vanishingSubring_compact_iff_isPseudocompact`.

## References

* Sagarmoy Bag, Sudip Kumar Acharyya, Dhananjoy Mandal, *$z^\circ$-ideals in intermediate rings
  of ordered field valued continuous functions*, arXiv:1712.08312 (2017) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. Ideals of closed sets, bounded subsets, and local conditions -/

namespace TopologicalSpace

section ClosedSetIdealDef

/-- An *ideal of closed sets* $\mathcal{P}$ on a topological space $X$ is a family of closed subsets
of $X$ containing $\emptyset$ and closed under finite unions and closed subsets. -/
@[ext]
structure ClosedSetIdeal (X : Type*) [TopologicalSpace X] where
  /-- The underlying family of closed subsets of $X$. -/
  carrier : Set (Set X)
  /-- Every member of $\mathcal{P}$ is closed in $X$. -/
  isClosed_of_mem' : ∀ ⦃A : Set X⦄, A ∈ carrier → IsClosed A
  /-- The empty set belongs to $\mathcal{P}$. -/
  empty_mem' : (∅ : Set X) ∈ carrier
  /-- $\mathcal{P}$ is closed under binary unions. -/
  union_mem' : ∀ ⦃A B : Set X⦄, A ∈ carrier → B ∈ carrier → A ∪ B ∈ carrier
  /-- $\mathcal{P}$ is closed under taking closed subsets. -/
  subset_mem' : ∀ ⦃A B : Set X⦄, A ∈ carrier → IsClosed B → B ⊆ A → B ∈ carrier

namespace ClosedSetIdeal

variable {X : Type*} [TopologicalSpace X]

/-- `SetLike` instance viewing a `ClosedSetIdeal X` as a family of subsets of $X$. -/
instance instSetLike : SetLike (ClosedSetIdeal X) (Set X) where
  coe := carrier
  coe_injective _ _ := ClosedSetIdeal.ext

/-- Partial order on `ClosedSetIdeal X` by inclusion of underlying families. -/
instance instPartialOrder : PartialOrder (ClosedSetIdeal X) :=
  PartialOrder.ofSetLike (ClosedSetIdeal X)

@[simp, grind =] lemma coe_mk (c : Set (Set X)) (hc : ∀ ⦃A⦄, A ∈ c → IsClosed A) (he : ∅ ∈ c)
    (hu : ∀ ⦃A B⦄, A ∈ c → B ∈ c → A ∪ B ∈ c)
    (hs : ∀ ⦃A B⦄, A ∈ c → IsClosed B → B ⊆ A → B ∈ c) :
    ((⟨c, hc, he, hu, hs⟩ : ClosedSetIdeal X) : Set (Set X)) = c := rfl

@[simp, grind =] lemma mem_mk {c : Set (Set X)} {hc : ∀ ⦃A⦄, A ∈ c → IsClosed A} {he : ∅ ∈ c}
    {hu : ∀ ⦃A B⦄, A ∈ c → B ∈ c → A ∪ B ∈ c}
    {hs : ∀ ⦃A B⦄, A ∈ c → IsClosed B → B ⊆ A → B ∈ c} {A : Set X} :
    A ∈ (⟨c, hc, he, hu, hs⟩ : ClosedSetIdeal X) ↔ A ∈ c := Iff.rfl

lemma mem_def {P : ClosedSetIdeal X} {A : Set X} : A ∈ P ↔ A ∈ P.carrier := Iff.rfl

/-- Every set belonging to an ideal of closed sets is closed. -/
theorem isClosed_of_mem (P : ClosedSetIdeal X) {A : Set X} (hA : A ∈ P) : IsClosed A :=
  P.isClosed_of_mem' hA

@[simp] theorem empty_mem (P : ClosedSetIdeal X) : (∅ : Set X) ∈ P := P.empty_mem'

/-- Ideals of closed sets are closed under binary unions. -/
theorem union_mem (P : ClosedSetIdeal X) {A B : Set X} (hA : A ∈ P) (hB : B ∈ P) : A ∪ B ∈ P :=
  P.union_mem' hA hB

/-- A closed subset of a member of $\mathcal{P}$ again belongs to $\mathcal{P}$. -/
theorem subset_mem (P : ClosedSetIdeal X) {A B : Set X} (hA : A ∈ P) (hB : IsClosed B)
    (hBA : B ⊆ A) : B ∈ P := P.subset_mem' hA hB hBA

/-- Ideals of closed sets are closed under finite indexed unions. -/
theorem biUnion_finset_mem (P : ClosedSetIdeal X) {ι : Type*} (s : Finset ι) {F : ι → Set X}
    (hF : ∀ i ∈ s, F i ∈ P) : (⋃ i ∈ s, F i) ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact P.union_mem (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- The top ideal of closed sets, consisting of all closed subsets of $X$. -/
instance instTop : Top (ClosedSetIdeal X) where
  top := ⟨{A : Set X | IsClosed A}, fun _ h ↦ h, isClosed_empty,
    fun _ _ hA hB ↦ hA.union hB, fun _ _ _ hB _ ↦ hB⟩

/-- `ClosedSetIdeal X` has a greatest element `⊤` consisting of all closed sets. -/
instance instOrderTop : OrderTop (ClosedSetIdeal X) where
  le_top P _ hA := P.isClosed_of_mem hA

@[simp, grind =]
theorem mem_top_iff {A : Set X} : A ∈ (⊤ : ClosedSetIdeal X) ↔ IsClosed A := Iff.rfl

/-- The bottom ideal of closed sets, consisting solely of $\emptyset$. -/
instance instBot : Bot (ClosedSetIdeal X) where
  bot := ⟨{∅}, fun _ h ↦ h ▸ isClosed_empty, rfl,
    fun _ _ hA hB ↦ by simp [Set.mem_singleton_iff.mp hA, Set.mem_singleton_iff.mp hB],
    fun _ _ hA _ hBA ↦ Set.subset_empty_iff.mp (Set.mem_singleton_iff.mp hA ▸ hBA)⟩

/-- `ClosedSetIdeal X` has a least element `⊥` consisting solely of $\emptyset$. -/
instance instOrderBot : OrderBot (ClosedSetIdeal X) where
  bot_le P _ hA := (Set.mem_singleton_iff.mp hA) ▸ P.empty_mem

@[simp, grind =] theorem mem_bot_iff {A : Set X} : A ∈ (⊥ : ClosedSetIdeal X) ↔ A = ∅ := Iff.rfl

variable (X) in
/-- The ideal of closed compact subsets of $X$. -/
def compact : ClosedSetIdeal X :=
  ⟨{A : Set X | IsClosed A ∧ IsCompact A}, fun _ h ↦ h.1, ⟨isClosed_empty, isCompact_empty⟩,
    fun _ _ hA hB ↦ ⟨hA.1.union hB.1, hA.2.union hB.2⟩,
    fun _ _ hA hB hBA ↦ ⟨hB, hA.2.of_isClosed_subset hB hBA⟩⟩

lemma compact_def : (compact X : Set (Set X)) = {A : Set X | IsClosed A ∧ IsCompact A} := rfl

@[simp, grind =]
theorem mem_compact_iff {A : Set X} : A ∈ compact X ↔ IsClosed A ∧ IsCompact A := Iff.rfl

/-- On a Hausdorff space, a subset belongs to `ClosedSetIdeal.compact X` iff it is compact. -/
theorem mem_compact_iff_isCompact [T2Space X] {A : Set X} : A ∈ compact X ↔ IsCompact A :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.isClosed, h⟩⟩

end ClosedSetIdeal

end ClosedSetIdealDef

section BoundedAndLocal

variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is *bounded* (in the function-ring sense) if every continuous real
function $f \in C(X, \mathbb{R})$ maps $S$ to a bounded subset of $\mathbb{R}$. -/
def IsBoundedSubset (S : Set X) : Prop :=
  ∀ f : C(X, ℝ), Bornology.IsBounded (f '' S)

lemma isBoundedSubset_def (S : Set X) :
    IsBoundedSubset S = ∀ f : C(X, ℝ), Bornology.IsBounded (f '' S) := rfl

@[grind =] theorem isBoundedSubset_iff {S : Set X} :
    IsBoundedSubset S ↔ ∀ f : C(X, ℝ), Bornology.IsBounded (f '' S) := Iff.rfl

@[simp] theorem isBoundedSubset_empty : IsBoundedSubset (∅ : Set X) := fun _ ↦ by simp

/-- Any subset of a bounded subset is bounded. -/
theorem IsBoundedSubset.mono {A B : Set X} (hA : IsBoundedSubset A) (hBA : B ⊆ A) :
    IsBoundedSubset B := fun f ↦ (hA f).subset (Set.image_mono hBA)

/-- Binary unions of bounded subsets are bounded. -/
theorem IsBoundedSubset.union {A B : Set X} (hA : IsBoundedSubset A) (hB : IsBoundedSubset B) :
    IsBoundedSubset (A ∪ B) := fun f ↦ by rw [Set.image_union]; exact (hA f).union (hB f)

/-- Every pseudocompact subspace of $X$ is a bounded subset of $X$. -/
theorem IsBoundedSubset.of_isPseudocompact {S : Set X} (hS : IsPseudocompact S) :
    IsBoundedSubset S := fun f ↦ by
  let ι : C(S, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hrange : Set.range (f.comp ι) = f '' S := by ext r; simp [ι]
  rw [← hrange]; exact hS.isBounded_range (f.comp ι)

/-- Every compact subset of $X$ is a bounded subset of $X$. -/
theorem IsBoundedSubset.of_isCompact {S : Set X} (hS : IsCompact S) : IsBoundedSubset S :=
  fun f ↦ (hS.image f.continuous).isBounded

/-- The whole space `Set.univ` is a bounded subset of $X$ iff $X$ is pseudocompact. -/
theorem isBoundedSubset_univ_iff_isPseudocompact :
    IsBoundedSubset (Set.univ : Set X) ↔ IsPseudocompact X := by
  rw [isBoundedSubset_iff, isPseudocompact_iff]
  exact forall_congr' fun f ↦ by rw [Set.image_univ]

namespace ClosedSetIdeal

variable (X) in
/-- The ideal $\beta$ of closed bounded subsets of $X$. -/
def bounded : ClosedSetIdeal X :=
  ⟨{A : Set X | IsClosed A ∧ IsBoundedSubset A}, fun _ h ↦ h.1,
    ⟨isClosed_empty, isBoundedSubset_empty⟩,
    fun _ _ hA hB ↦ ⟨hA.1.union hB.1, hA.2.union hB.2⟩,
    fun _ _ hA hB hBA ↦ ⟨hB, hA.2.mono hBA⟩⟩

lemma bounded_def : (bounded X : Set (Set X)) = {A : Set X | IsClosed A ∧ IsBoundedSubset A} := rfl

@[simp, grind =]
theorem mem_bounded_iff {A : Set X} : A ∈ bounded X ↔ IsClosed A ∧ IsBoundedSubset A := Iff.rfl

/-- Every closed compact subset is a closed bounded subset. -/
theorem compact_le_bounded : compact X ≤ bounded X := fun _ hA ↦
  ⟨hA.1, IsBoundedSubset.of_isCompact hA.2⟩

end ClosedSetIdeal

/-- A topological space $X$ is *locally $\mathcal{P}$* for an ideal of closed sets $\mathcal{P}$
if every point $x \in X$ admits an open neighborhood $W$ whose closure lies in $\mathcal{P}$. -/
def IsLocallyIn (P : ClosedSetIdeal X) : Prop :=
  ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ∈ P

lemma isLocallyIn_def (P : ClosedSetIdeal X) :
    IsLocallyIn P = ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ∈ P := rfl

@[grind =] theorem isLocallyIn_iff {P : ClosedSetIdeal X} :
    IsLocallyIn P ↔ ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ∈ P := Iff.rfl

/-- Every topological space is locally `⊤` (with respect to the ideal of all closed sets). -/
theorem isLocallyIn_top : IsLocallyIn (⊤ : ClosedSetIdeal X) := fun x ↦
  ⟨Set.univ, isOpen_univ, Set.mem_univ x, isClosed_closure⟩

/-- On an $R_1$ (in particular, Hausdorff or regular) topological space $X$, being locally compact
is equivalent to being locally in `ClosedSetIdeal.compact X`. -/
theorem isLocallyIn_compact_iff_locallyCompactSpace [R1Space X] :
    IsLocallyIn (ClosedSetIdeal.compact X) ↔ LocallyCompactSpace X := by
  refine ⟨fun h ↦ ?_, fun _ x ↦ ?_⟩
  · have : WeaklyLocallyCompactSpace X := ⟨fun x ↦ by
      obtain ⟨W, hWo, hxW, hW⟩ := h x
      exact ⟨closure W, hW.2, Filter.mem_of_superset (hWo.mem_nhds hxW) subset_closure⟩⟩
    exact WeaklyLocallyCompactSpace.locallyCompactSpace
  · obtain ⟨W, hWo, hxW, hWc⟩ := exists_isOpen_mem_isCompact_closure x
    exact ⟨W, hWo, hxW, isClosed_closure, hWc⟩

variable (X) in
/-- A topological space $X$ is *locally pseudocompact* if every point $x \in X$ has an open
neighborhood $W$ whose closure is a pseudocompact subspace of $X$. -/
def IsLocallyPseudocompact : Prop :=
  ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPseudocompact (closure W)

lemma isLocallyPseudocompact_def :
    IsLocallyPseudocompact X =
      ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPseudocompact (closure W) := rfl

@[grind =] theorem isLocallyPseudocompact_iff :
    IsLocallyPseudocompact X ↔
      ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPseudocompact (closure W) := Iff.rfl

end BoundedAndLocal

end TopologicalSpace

/-! ### 2. Support ideal $C_{\mathcal{P}}(X)$ and vanishing subring $C_\infty^{\mathcal{P}}(X)$ -/

namespace ContinuousMap

open TopologicalSpace

section SupportAndVanishing

variable {X : Type*} [TopologicalSpace X]

/-- The topological support `tsupport f` of $f \in C(X, \mathbb{R})$ equals the closure of its
cozero set $X \setminus Z(f)$. -/
theorem tsupport_eq_closure_compl_zeroSet (f : C(X, ℝ)) : tsupport f = closure f.zeroSetᶜ := by
  have hsupp : Function.support f = f.zeroSetᶜ := by ext x; simp
  rw [tsupport, hsupp]

/-- The *support ideal* $C_{\mathcal{P}}(X) := \{f \in C(X, \mathbb{R}) \mid
\overline{X \setminus Z(f)} \in \mathcal{P}\}$ associated with an ideal of closed sets
$\mathcal{P}$ on $X$. -/
def supportIdeal (P : ClosedSetIdeal X) : Ideal C(X, ℝ) where
  carrier := {f : C(X, ℝ) | closure f.zeroSetᶜ ∈ P}
  zero_mem' := by
    have h0 : (0 : C(X, ℝ)).zeroSetᶜ = ∅ := by ext x; simp
    change closure (0 : C(X, ℝ)).zeroSetᶜ ∈ P; rw [h0, closure_empty]; exact P.empty_mem
  add_mem' {f g} hf hg := by
    refine P.subset_mem (P.union_mem hf hg) isClosed_closure ?_
    rw [← closure_union]
    refine closure_mono fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, mem_zeroSet_iff, add_apply] at hx
    simp only [Set.mem_union, Set.mem_compl_iff, mem_zeroSet_iff]
    by_contra! hfg; exact hx (by rw [hfg.1, hfg.2, add_zero])
  smul_mem' c {f} hf := by
    refine P.subset_mem hf isClosed_closure (closure_mono fun x hx ↦ ?_)
    simp only [Set.mem_compl_iff, mem_zeroSet_iff, smul_eq_mul, mul_apply] at hx ⊢
    exact right_ne_zero_of_mul hx

lemma supportIdeal_def (P : ClosedSetIdeal X) :
    (supportIdeal P : Set C(X, ℝ)) = {f : C(X, ℝ) | closure f.zeroSetᶜ ∈ P} := rfl

@[simp, grind =] theorem mem_supportIdeal_iff {P : ClosedSetIdeal X} {f : C(X, ℝ)} :
    f ∈ supportIdeal P ↔ closure f.zeroSetᶜ ∈ P := Iff.rfl

theorem mem_supportIdeal_iff_tsupport {P : ClosedSetIdeal X} {f : C(X, ℝ)} :
    f ∈ supportIdeal P ↔ tsupport f ∈ P := by
  rw [mem_supportIdeal_iff, tsupport_eq_closure_compl_zeroSet]

/-- `supportIdeal` is monotone in the ideal of closed sets $\mathcal{P}$. -/
@[mono, gcongr] theorem supportIdeal_mono {P Q : ClosedSetIdeal X} (h : P ≤ Q) :
    supportIdeal P ≤ supportIdeal Q := fun _ hf ↦ h hf

@[simp] theorem supportIdeal_top : supportIdeal (⊤ : ClosedSetIdeal X) = ⊤ := by ext f; simp

@[simp] theorem supportIdeal_bot : supportIdeal (⊥ : ClosedSetIdeal X) = ⊥ := by
  ext f; simp only [mem_supportIdeal_iff, ClosedSetIdeal.mem_bot_iff, Ideal.mem_bot]
  refine ⟨fun h ↦ by
      ext x; by_contra hfx
      exact (h ▸ subset_closure (show x ∈ f.zeroSetᶜ from hfx) : x ∈ (∅ : Set X)),
    fun h ↦ by
      subst h; have h0 : (0 : C(X, ℝ)).zeroSetᶜ = ∅ := by ext x; simp
      rw [h0, closure_empty]⟩

/-- $C_{\mathcal{P}}(X) = C(X, \mathbb{R})$ if and only if $X \in \mathcal{P}$. -/
theorem supportIdeal_eq_top_iff {P : ClosedSetIdeal X} :
    supportIdeal P = ⊤ ↔ (Set.univ : Set X) ∈ P := by
  refine ⟨fun h ↦ ?_, fun huniv ↦ ?_⟩
  · have h1 : closure (1 : C(X, ℝ)).zeroSetᶜ ∈ P :=
      mem_supportIdeal_iff.mp (h ▸ Submodule.mem_top)
    have huniv : (1 : C(X, ℝ)).zeroSetᶜ = Set.univ := by ext x; simp
    rwa [huniv, closure_univ] at h1
  · ext f; simp only [mem_supportIdeal_iff, Submodule.mem_top, iff_true]
    exact P.subset_mem huniv isClosed_closure (Set.subset_univ _)

/-- For every ideal of closed sets $\mathcal{P}$, $C_{\mathcal{P}}(X)$ is a zero-set $z$-ideal of
$C(X, \mathbb{R})$. -/
theorem isZeroSetZIdeal_supportIdeal (P : ClosedSetIdeal X) :
    IsZeroSetZIdeal (supportIdeal P) := fun _ _ hsub hf ↦
  P.subset_mem hf isClosed_closure (closure_mono (Set.compl_subset_compl.mpr hsub))

/-- For every ideal of closed sets $\mathcal{P}$, $C_{\mathcal{P}}(X)$ is a ring $z$-ideal of
$C(X, \mathbb{R})$. -/
theorem isZIdeal_supportIdeal (P : ClosedSetIdeal X) : (supportIdeal P).IsZIdeal :=
  isZIdeal_iff_isZeroSetZIdeal.mpr (isZeroSetZIdeal_supportIdeal P)

/-- The *vanishing-at-$\mathcal{P}$ subring* $C_\infty^{\mathcal{P}}(X) :=
\{f \in C(X, \mathbb{R}) \mid \forall \varepsilon > 0,\ \{x \in X \mid \varepsilon \le |f(x)|\}
\in \mathcal{P}\}$, viewed as a `NonUnitalSubring` of $C(X, \mathbb{R})$. -/
def vanishingSubring (P : ClosedSetIdeal X) : NonUnitalSubring C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∀ ε : ℝ, 0 < ε → {x : X | ε ≤ |f x|} ∈ P}
  zero_mem' ε hε := by
    have hempty : {x : X | ε ≤ |(0 : C(X, ℝ)) x|} = ∅ := by ext x; simp [not_le.mpr hε]
    rw [hempty]; exact P.empty_mem
  add_mem' {f g} hf hg ε hε := by
    have hsub : {x : X | ε ≤ |(f + g) x|} ⊆
        {x : X | ε / 2 ≤ |f x|} ∪ {x : X | ε / 2 ≤ |g x|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, add_apply] at hx
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra! hfg; linarith [abs_add_le (f x) (g x)]
    exact P.subset_mem (P.union_mem (hf (ε / 2) (half_pos hε)) (hg (ε / 2) (half_pos hε)))
      (isClosed_le continuous_const (f + g).continuous.abs) hsub
  neg_mem' {f} hf ε hε := by simpa [abs_neg] using hf ε hε
  mul_mem' {f g} hf hg ε hε := by
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hsub : {x : X | ε ≤ |(f * g) x|} ⊆
        {x : X | Real.sqrt ε ≤ |f x|} ∪ {x : X | Real.sqrt ε ≤ |g x|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, mul_apply, abs_mul] at hx
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra! hfg
      have hlt := mul_lt_mul'' hfg.1 hfg.2 (abs_nonneg _) (abs_nonneg _)
      rw [Real.mul_self_sqrt hε.le] at hlt; exact not_lt.mpr hx hlt
    exact P.subset_mem (P.union_mem (hf (Real.sqrt ε) hsqrt_pos) (hg (Real.sqrt ε) hsqrt_pos))
      (isClosed_le continuous_const (f * g).continuous.abs) hsub

lemma vanishingSubring_def (P : ClosedSetIdeal X) :
    (vanishingSubring P : Set C(X, ℝ)) =
      {f : C(X, ℝ) | ∀ ε : ℝ, 0 < ε → {x : X | ε ≤ |f x|} ∈ P} := rfl

@[simp, grind =] theorem mem_vanishingSubring_iff {P : ClosedSetIdeal X} {f : C(X, ℝ)} :
    f ∈ vanishingSubring P ↔ ∀ ε : ℝ, 0 < ε → {x : X | ε ≤ |f x|} ∈ P := Iff.rfl

/-- `vanishingSubring` is monotone in the ideal of closed sets $\mathcal{P}$. -/
@[mono, gcongr] theorem vanishingSubring_mono {P Q : ClosedSetIdeal X} (h : P ≤ Q) :
    vanishingSubring P ≤ vanishingSubring Q := fun _ hf ε hε ↦ h (hf ε hε)

/-- Every function in $C_{\mathcal{P}}(X)$ belongs to $C_\infty^{\mathcal{P}}(X)$. -/
theorem mem_vanishingSubring_of_mem_supportIdeal {P : ClosedSetIdeal X} {f : C(X, ℝ)}
    (hf : f ∈ supportIdeal P) : f ∈ vanishingSubring P := fun ε hε ↦
  P.subset_mem hf (isClosed_le continuous_const f.continuous.abs) fun x hx ↦
    subset_closure fun hfx ↦ by
      have hle : ε ≤ |f x| := hx; rw [mem_zeroSet_iff.mp hfx, abs_zero] at hle
      exact not_lt.mpr hle hε

/-- Set-level inclusion $C_{\mathcal{P}}(X) \subseteq C_\infty^{\mathcal{P}}(X)$. -/
theorem supportIdeal_le_vanishingSubring (P : ClosedSetIdeal X) :
    (supportIdeal P : Set C(X, ℝ)) ⊆ vanishingSubring P := fun _ hf ↦
  mem_vanishingSubring_of_mem_supportIdeal hf

@[simp] theorem vanishingSubring_top : vanishingSubring (⊤ : ClosedSetIdeal X) = ⊤ := by
  ext f; simp only [mem_vanishingSubring_iff, ClosedSetIdeal.mem_top_iff, NonUnitalSubring.mem_top,
    iff_true]
  exact fun _ _ ↦ isClosed_le continuous_const f.continuous.abs

@[simp] theorem vanishingSubring_bot : vanishingSubring (⊥ : ClosedSetIdeal X) = ⊥ := by
  ext f; simp only [mem_vanishingSubring_iff, ClosedSetIdeal.mem_bot_iff, NonUnitalSubring.mem_bot]
  refine ⟨fun hf ↦ ?_, fun h ε hε ↦ by subst h; ext x; simp [not_le.mpr hε]⟩
  ext x; by_contra hfx
  have hmem : x ∈ {y : X | |f x| ≤ |f y|} := show |f x| ≤ |f x| from le_rfl
  rw [hf |f x| (abs_pos.mpr hfx)] at hmem; exact hmem

/-- $C_\infty^{\mathcal{P}}(X) = C(X, \mathbb{R})$ if and only if $X \in \mathcal{P}$. -/
theorem vanishingSubring_eq_top_iff {P : ClosedSetIdeal X} :
    vanishingSubring P = ⊤ ↔ (Set.univ : Set X) ∈ P := by
  refine ⟨fun h ↦ ?_, fun huniv ↦ ?_⟩
  · have h1 : (1 : C(X, ℝ)) ∈ vanishingSubring P := h ▸ NonUnitalSubring.mem_top _
    have huniv : {x : X | (1 : ℝ) ≤ |(1 : C(X, ℝ)) x|} = Set.univ := by ext x; simp
    simpa [huniv] using h1 1 one_pos
  · ext f; simp only [mem_vanishingSubring_iff, NonUnitalSubring.mem_top, iff_true]
    exact fun _ _ ↦ P.subset_mem huniv (isClosed_le continuous_const f.continuous.abs)
      (Set.subset_univ _)

/-- Sequential characterization of $C_\infty(X)$: $f$ belongs to
`vanishingSubring (ClosedSetIdeal.compact X)` iff every superlevel set
$\{x \in X \mid 1/(n+1) \le |f(x)|\}$ ($n \in \mathbb{N}$) is compact. -/
theorem mem_vanishingSubring_compact_iff_forall_nat {f : C(X, ℝ)} :
    f ∈ vanishingSubring (ClosedSetIdeal.compact X) ↔
      ∀ n : ℕ, IsCompact {x : X | (1 : ℝ) / ((n : ℝ) + 1) ≤ |f x|} := by
  refine ⟨fun hf n ↦ (hf _ (by positivity)).2, fun h ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨isClosed_le continuous_const f.continuous.abs, (h n).of_isClosed_subset
    (isClosed_le continuous_const f.continuous.abs) fun _ hx ↦ le_trans hn.le hx⟩

/-- Cocompact-filter characterization of $C_\infty(X)$: $f$ belongs to
`vanishingSubring (ClosedSetIdeal.compact X)` iff $f(x) \to 0$ along `Filter.cocompact X`. -/
theorem mem_vanishingSubring_compact_iff_tendsto_cocompact {f : C(X, ℝ)} :
    f ∈ vanishingSubring (ClosedSetIdeal.compact X) ↔
      Filter.Tendsto f (Filter.cocompact X) (𝓝 0) := by
  refine ⟨fun hf ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · have hK : IsCompact {x : X | ε / 2 ≤ |f x|} := (hf (ε / 2) (half_pos hε)).2
    refine Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨_, hK, Set.Subset.rfl⟩) fun x hx ↦ ?_
    have hlt : |f x| < ε / 2 := not_le.mp hx
    change dist (f x) 0 < ε; rw [Real.dist_eq, sub_zero]; linarith
  · obtain ⟨K, hKc, hKsub⟩ := Filter.mem_cocompact'.mp (hf (Metric.ball_mem_nhds 0 hε))
    refine ⟨isClosed_le continuous_const f.continuous.abs, hKc.of_isClosed_subset
      (isClosed_le continuous_const f.continuous.abs) fun x hx ↦ hKsub fun hb ↦ ?_⟩
    exact not_lt.mpr (show ε ≤ |f x| from hx) (by simpa [Metric.mem_ball, Real.dist_eq] using hb)

end SupportAndVanishing

/-! ### 3. Shared bump helper and Acharyya--Chattopadhyay--Rooj chain conditions -/

private lemma exists_bump_of_isOpen {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    {x : X} {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) {c : ℝ} (hc : 0 ≤ c) :
    ∃ h : C(X, ℝ), h x = c ∧ (∀ y, 0 ≤ h y ∧ h y ≤ c) ∧ ∀ y, y ∉ U → h y = 0 := by
  obtain ⟨φ, hφc, hφx, hφ_compl⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
  refine ⟨⟨fun y ↦ c * (1 - (φ y : ℝ)),
    continuous_const.mul (continuous_const.sub (continuous_subtypeVal.comp hφc))⟩,
    by change c * (1 - (φ x : ℝ)) = c; rw [hφx]; simp,
    fun y ↦ ⟨mul_nonneg hc (sub_nonneg.mpr (φ y).property.2),
      mul_le_of_le_one_right hc (sub_le_self 1 (φ y).property.1)⟩,
    fun y hy ↦ by
      have h1 : (φ y : ℝ) = 1 := congrArg Subtype.val (hφ_compl hy)
      change c * (1 - (φ y : ℝ)) = 0; rw [h1, sub_self, mul_zero]⟩

section AcharyyaChattopadhyayRooj

private lemma exists_split_open_of_infinite {X : Type*} [TopologicalSpace X] [T2Space X]
    {V : Set X} (hVo : IsOpen V) (hVinf : V.Infinite) :
    ∃ U V' : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧ IsOpen V' ∧ V'.Infinite ∧ V' ⊆ V ∧
      Disjoint U V' := by
  obtain ⟨a, haV⟩ := hVinf.nonempty
  obtain ⟨b, hbV, hba⟩ := (hVinf.sdiff (Set.finite_singleton a)).nonempty
  obtain ⟨W₁, W₂, hW₁o, hW₂o, haW₁, hbW₂, hWdisj⟩ := t2_separation (Ne.symm hba)
  let A : Set X := V ∩ W₁
  have hAB : Disjoint A (V ∩ W₂) := hWdisj.mono Set.inter_subset_right Set.inter_subset_right
  by_cases hAinf : A.Infinite
  · exact ⟨V ∩ W₂, A, hVo.inter hW₂o, ⟨b, hbV, hbW₂⟩, Set.inter_subset_left, hVo.inter hW₁o,
      hAinf, Set.inter_subset_left, hAB.symm⟩
  · have hAfin : A.Finite := Set.not_infinite.mp hAinf
    exact ⟨A, V \ A, hVo.inter hW₁o, ⟨a, haV, haW₁⟩, Set.inter_subset_left,
      hVo.sdiff hAfin.isClosed, hVinf.sdiff hAfin, Set.sdiff_subset, disjoint_sdiff_self_right⟩

private lemma exists_pairwise_disjoint_isOpen_of_infinite {X : Type*} [TopologicalSpace X]
    [T2Space X] [Infinite X] :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, (U n).Nonempty) ∧
      Pairwise (fun m n ↦ Disjoint (U m) (U n)) := by
  classical
  let State : Type _ := {V : Set X // IsOpen V ∧ V.Infinite}
  let step (st : State) :
      {p : Set X × Set X // IsOpen p.1 ∧ p.1.Nonempty ∧ p.1 ⊆ st.val ∧ IsOpen p.2 ∧
        p.2.Infinite ∧ p.2 ⊆ st.val ∧ Disjoint p.1 p.2} :=
    let h := exists_split_open_of_infinite st.property.1 st.property.2
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      Classical.choose_spec (Classical.choose_spec h)⟩
  let recState : ℕ → State :=
    Nat.rec ⟨Set.univ, isOpen_univ, Set.infinite_univ⟩ fun _ st ↦
      ⟨(step st).val.2, (step st).property.2.2.2.1, (step st).property.2.2.2.2.1⟩
  let U : ℕ → Set X := fun n ↦ (step (recState n)).val.1
  have hrec_anti : Antitone (fun n ↦ (recState n).val) :=
    antitone_nat_of_succ_le fun n ↦ (step (recState n)).property.2.2.2.2.2.1
  refine ⟨U, fun n ↦ (step (recState n)).property.1, fun n ↦ (step (recState n)).property.2.1, ?_⟩
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (U m) (U n) := fun {m n} hmn ↦
    (step (recState m)).property.2.2.2.2.2.2.mono_right
      ((step (recState n)).property.2.2.1.trans (hrec_anti (Nat.succ_le_of_lt hmn)))
  exact fun m n hmn ↦ (lt_or_gt_of_ne hmn).elim hlt fun h ↦ (hlt h).symm

private def vanishingOnIdeal {X S : Type*} [TopologicalSpace X] [SetLike S C(X, ℝ)]
    [NonUnitalSubringClass S C(X, ℝ)] (A : S) (x : ℕ → X) (Q : ℕ → Prop) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {g : A | ∀ m, Q m → (g : C(X, ℝ)) (x m) = 0} (fun _ _ ↦ rfl)
    (fun {g₁ g₂} h₁ h₂ m hm ↦ by
      change (g₁ : C(X, ℝ)) (x m) + (g₂ : C(X, ℝ)) (x m) = 0; rw [h₁ m hm, h₂ m hm, add_zero])
    (fun {g} hg m hm ↦ by change -((g : C(X, ℝ)) (x m)) = 0; rw [hg m hm, neg_zero])
    (fun {g₁ g₂} h₂ m hm ↦ by
      change (g₁ : C(X, ℝ)) (x m) * (g₂ : C(X, ℝ)) (x m) = 0; rw [h₂ m hm, mul_zero])
    (fun {g₁ g₂} h₁ m hm ↦ by
      change (g₁ : C(X, ℝ)) (x m) * (g₂ : C(X, ℝ)) (x m) = 0; rw [h₁ m hm, zero_mul])

private lemma not_wellFounded_of_bump_seq {X S : Type*} [TopologicalSpace X] [SetLike S C(X, ℝ)]
    [NonUnitalSubringClass S C(X, ℝ)] (A : S) {x : ℕ → X} {f : ℕ → C(X, ℝ)}
    (hfA : ∀ n, f n ∈ A) (hfx : ∀ n, f n (x n) = 1) (hf0 : ∀ m n, m ≠ n → f n (x m) = 0) :
    ¬ WellFoundedGT (TwoSidedIdeal A) ∧ ¬ WellFoundedLT (TwoSidedIdeal A) := by
  let asc (k : ℕ) : TwoSidedIdeal A := vanishingOnIdeal A x (fun m ↦ k ≤ m)
  let desc (k : ℕ) : TwoSidedIdeal A := vanishingOnIdeal A x (fun m ↦ m < k)
  have hasc : Monotone asc := fun _ _ hk g hg ↦
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ g).mpr fun m hm ↦
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ g).mp hg m (hk.trans hm)
  have hdesc : Antitone desc := fun _ _ hk g hg ↦
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ g).mpr fun m hm ↦
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ g).mp hg m (hm.trans_le hk)
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hgt.monotone_chain_condition ⟨asc, hasc⟩
    have heq : asc k = asc (k + 1) := hk (k + 1) (Nat.le_succ k)
    have hmem : (⟨f k, hfA k⟩ : A) ∈ asc (k + 1) :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun m hm ↦ hf0 m k (Nat.ne_of_gt hm)
    rw [← heq] at hmem
    exact one_ne_zero ((hfx k).symm.trans ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hmem k le_rfl))
  · obtain ⟨k, hk⟩ := hlt.antitone_chain_condition hdesc
    have heq : desc k = desc (k + 1) := hk (k + 1) (Nat.le_succ k)
    have hmem : (⟨f k, hfA k⟩ : A) ∈ desc k :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun m hm ↦ hf0 m k (Nat.ne_of_lt hm)
    rw [heq] at hmem
    exact one_ne_zero
      ((hfx k).symm.trans ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hmem k (Nat.lt_succ_self k)))

private lemma finite_ideal_pi_real {X : Type*} [Finite X] : Finite (Ideal (X → ℝ)) := by
  classical
  cases nonempty_fintype X
  refine Finite.of_injective (fun I : Ideal (X → ℝ) ↦ {x : X | ∀ f ∈ I, f x = 0}) fun I J hIJ ↦ ?_
  have hle : ∀ {A B : Ideal (X → ℝ)},
      {x : X | ∀ f ∈ A, f x = 0} = {x : X | ∀ f ∈ B, f x = 0} → A ≤ B := fun {A B} hAB f hfA ↦ by
    have hpt : ∀ x : X, Function.update (0 : X → ℝ) x (f x) ∈ B := fun x ↦ by
      by_cases hfx : f x = 0
      · have h0 : Function.update (0 : X → ℝ) x (f x) = 0 := by ext y; simp [Function.update, hfx]
        rw [h0]; exact B.zero_mem
      · have hx_not : x ∉ {y : X | ∀ g ∈ B, g y = 0} := by
          rw [← hAB]; exact fun h ↦ hfx (h f hfA)
        simp only [Set.mem_ofPred_eq, not_forall] at hx_not
        obtain ⟨g, hgB, hgx⟩ := hx_not
        have hmul : Function.update (0 : X → ℝ) x (f x) =
            Function.update (0 : X → ℝ) x (f x * (g x)⁻¹) * g := by
          ext y; by_cases hyx : y = x
          · subst hyx; simp [mul_assoc, inv_mul_cancel₀ hgx]
          · simp [Function.update_of_ne hyx]
        rw [hmul]; exact B.mul_mem_left _ hgB
    have hsum : f = ∑ x : X, Function.update (0 : X → ℝ) x (f x) := by
      ext y; rw [Finset.sum_apply, Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [Function.update_of_ne hxy.symm]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    rw [hsum]; exact B.sum_mem fun x _ ↦ hpt x
  exact le_antisymm (hle hIJ) (hle hIJ.symm)

private def twoSidedIdealOrderIsoOfRingEquiv {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]
    (e : A ≃+* B) : TwoSidedIdeal A ≃o TwoSidedIdeal B where
  toFun I := I.comap e.symm.toNonUnitalRingHom
  invFun J := J.comap e.toNonUnitalRingHom
  left_inv I := by ext x; simp [TwoSidedIdeal.mem_comap]
  right_inv J := by ext y; simp [TwoSidedIdeal.mem_comap]
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ TwoSidedIdeal.comap_le_comap e.symm.toNonUnitalRingHom h⟩
    have hmem : e x ∈ I₁.comap e.symm.toNonUnitalRingHom := by
      rw [TwoSidedIdeal.mem_comap]; change e.symm (e x) ∈ I₁; rwa [e.symm_apply_apply]
    have hmem' : e x ∈ I₂.comap e.symm.toNonUnitalRingHom := h hmem
    rw [TwoSidedIdeal.mem_comap] at hmem'
    change e.symm (e x) ∈ I₂ at hmem'; rwa [e.symm_apply_apply] at hmem'

private lemma finite_twoSidedIdeal_of_top_of_finite {X S : Type*} [TopologicalSpace X] [T1Space X]
    [Finite X] [SetLike S C(X, ℝ)] [NonUnitalSubringClass S C(X, ℝ)] {A : S}
    (hA : ∀ f : C(X, ℝ), f ∈ A) : Finite (TwoSidedIdeal A) := by
  have : DiscreteTopology X := Finite.instDiscreteTopology
  let e₁ : A ≃+* C(X, ℝ) :=
    ⟨⟨fun g ↦ g.val, fun f ↦ ⟨f, hA f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let e₂ : C(X, ℝ) ≃+* (X → ℝ) :=
    ⟨⟨fun f ↦ f, fun f ↦ ⟨f, continuous_of_discreteTopology⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have : Finite (Ideal (X → ℝ)) := finite_ideal_pi_real
  have : Finite (TwoSidedIdeal (X → ℝ)) :=
    Finite.of_equiv _ TwoSidedIdeal.orderIsoIdeal.symm.toEquiv
  exact Finite.of_equiv _ (twoSidedIdealOrderIsoOfRingEquiv (e₁.trans e₂)).symm.toEquiv

variable {X : Type*} [TopologicalSpace X]

/-- **Acharyya--Chattopadhyay--Rooj characterization**: for a Tychonoff ($T_{3\frac{1}{2}}$)
space $X$ and an ideal of closed sets $\mathcal{P}$ such that $X$ is locally $\mathcal{P}$, the
following five conditions are equivalent:
1. $C_{\mathcal{P}}(X)$ satisfies ACC on two-sided ideals (`WellFoundedGT`);
2. $C_{\mathcal{P}}(X)$ satisfies DCC on two-sided ideals (`WellFoundedLT`);
3. $C_\infty^{\mathcal{P}}(X)$ satisfies ACC on two-sided ideals (`WellFoundedGT`);
4. $C_\infty^{\mathcal{P}}(X)$ satisfies DCC on two-sided ideals (`WellFoundedLT`);
5. $X$ is finite. -/
theorem supportIdeal_noetherian_tfae [T35Space X] {P : ClosedSetIdeal X} (hloc : IsLocallyIn P) :
    List.TFAE [
      WellFoundedGT (TwoSidedIdeal (supportIdeal P)),
      WellFoundedLT (TwoSidedIdeal (supportIdeal P)),
      WellFoundedGT (TwoSidedIdeal (vanishingSubring P)),
      WellFoundedLT (TwoSidedIdeal (vanishingSubring P)),
      Finite X
    ] := by
  have h_not_of_inf : Infinite X →
      (¬ WellFoundedGT (TwoSidedIdeal (supportIdeal P)) ∧
        ¬ WellFoundedLT (TwoSidedIdeal (supportIdeal P))) ∧
      (¬ WellFoundedGT (TwoSidedIdeal (vanishingSubring P)) ∧
        ¬ WellFoundedLT (TwoSidedIdeal (vanishingSubring P))) := fun _ ↦ by
    obtain ⟨U, hUo, hUne, hUdisj⟩ := exists_pairwise_disjoint_isOpen_of_infinite (X := X)
    choose x hxU using hUne
    choose W hWo hxW hWcl using fun n ↦ hloc (x n)
    choose f hfx _ hf_out using fun n ↦
      exists_bump_of_isOpen ((hUo n).inter (hWo n)) ⟨hxU n, hxW n⟩ zero_le_one
    have hf_supp : ∀ n, (f n).zeroSetᶜ ⊆ U n ∩ W n := fun n y hy ↦ by
      by_contra hyV; exact hy (hf_out n y hyV)
    have hf_mem : ∀ n, f n ∈ supportIdeal P := fun n ↦
      P.subset_mem (hWcl n) isClosed_closure
        (closure_mono ((hf_supp n).trans Set.inter_subset_right))
    have hf0 : ∀ m n, m ≠ n → f n (x m) = 0 := fun m n hmn ↦
      hf_out n (x m) fun h ↦ Set.disjoint_left.mp (hUdisj hmn) (hxU m) h.1
    exact ⟨not_wellFounded_of_bump_seq (supportIdeal P) hf_mem hfx hf0,
      not_wellFounded_of_bump_seq (vanishingSubring P)
        (fun n ↦ mem_vanishingSubring_of_mem_supportIdeal (hf_mem n)) hfx hf0⟩
  have hfin_univ : Finite X → (Set.univ : Set X) ∈ P := fun _ ↦ by
    classical
    cases nonempty_fintype X
    rw [show (Set.univ : Set X) = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) by ext; simp]
    refine P.biUnion_finset_mem Finset.univ fun x _ ↦ ?_
    obtain ⟨W, _, hxW, hWcl⟩ := hloc x
    exact P.subset_mem hWcl isClosed_singleton (Set.singleton_subset_iff.mpr (subset_closure hxW))
  tfae_have 1 → 5 := fun h ↦ by
    by_contra hinf; exact (h_not_of_inf (not_finite_iff_infinite.mp hinf)).1.1 h
  tfae_have 2 → 5 := fun h ↦ by
    by_contra hinf; exact (h_not_of_inf (not_finite_iff_infinite.mp hinf)).1.2 h
  tfae_have 3 → 5 := fun h ↦ by
    by_contra hinf; exact (h_not_of_inf (not_finite_iff_infinite.mp hinf)).2.1 h
  tfae_have 4 → 5 := fun h ↦ by
    by_contra hinf; exact (h_not_of_inf (not_finite_iff_infinite.mp hinf)).2.2 h
  tfae_have 5 → 1 := fun hfin ↦
    have : Finite (TwoSidedIdeal (supportIdeal P)) := finite_twoSidedIdeal_of_top_of_finite
      fun f ↦ (supportIdeal_eq_top_iff.mpr (hfin_univ hfin)) ▸ Submodule.mem_top
    inferInstance
  tfae_have 5 → 2 := fun hfin ↦
    have : Finite (TwoSidedIdeal (supportIdeal P)) := finite_twoSidedIdeal_of_top_of_finite
      fun f ↦ (supportIdeal_eq_top_iff.mpr (hfin_univ hfin)) ▸ Submodule.mem_top
    inferInstance
  tfae_have 5 → 3 := fun hfin ↦
    have : Finite (TwoSidedIdeal (vanishingSubring P)) := finite_twoSidedIdeal_of_top_of_finite
      fun f ↦ (vanishingSubring_eq_top_iff.mpr (hfin_univ hfin)) ▸ NonUnitalSubring.mem_top _
    inferInstance
  tfae_have 5 → 4 := fun hfin ↦
    have : Finite (TwoSidedIdeal (vanishingSubring P)) := finite_twoSidedIdeal_of_top_of_finite
      fun f ↦ (vanishingSubring_eq_top_iff.mpr (hfin_univ hfin)) ▸ NonUnitalSubring.mem_top _
    inferInstance
  tfae_finish

variable (X) in
private def supportIdealTopOrderIso :
    TwoSidedIdeal (supportIdeal (⊤ : ClosedSetIdeal X)) ≃o Ideal C(X, ℝ) :=
  (twoSidedIdealOrderIsoOfRingEquiv
    ⟨⟨fun g ↦ g.val, fun f ↦ ⟨f, supportIdeal_top (X := X) ▸ Submodule.mem_top⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩).trans TwoSidedIdeal.orderIsoIdeal

/-- For a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the ring $C(X, \mathbb{R})$ is Noetherian if
and only if $X$ is finite. -/
theorem isNoetherianRing_iff_finite [T35Space X] : IsNoetherianRing C(X, ℝ) ↔ Finite X := by
  let e := supportIdealTopOrderIso X
  rw [isNoetherianRing_iff, isNoetherian_iff,
    ← (supportIdeal_noetherian_tfae (X := X) isLocallyIn_top).out 1 5 rfl rfl]
  exact ⟨fun h ↦ Subrelation.wf (fun hlt ↦ e.lt_iff_lt.mpr hlt) (InvImage.wf e h),
    fun h ↦ Subrelation.wf (fun hlt ↦ e.symm.lt_iff_lt.mpr hlt) (InvImage.wf e.symm h)⟩

/-- For a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the ring $C(X, \mathbb{R})$ is Artinian if
and only if $X$ is finite. -/
theorem isArtinianRing_iff_finite [T35Space X] : IsArtinianRing C(X, ℝ) ↔ Finite X := by
  let e := supportIdealTopOrderIso X
  rw [isArtinianRing_iff,
    ← (supportIdeal_noetherian_tfae (X := X) isLocallyIn_top).out 2 5 rfl rfl]
  change WellFoundedLT (Ideal C(X, ℝ)) ↔ _
  exact ⟨fun h ↦ Subrelation.wf (fun hlt ↦ e.lt_iff_lt.mpr hlt) (InvImage.wf e h),
    fun h ↦ Subrelation.wf (fun hlt ↦ e.symm.lt_iff_lt.mpr hlt) (InvImage.wf e.symm h)⟩

end AcharyyaChattopadhyayRooj

/-! ### 4. Gillman--Jerison primality criterion for $z$-ideals and $C_{\mathcal{P}}(X)$ -/

section PrimeZIdeal

variable {X : Type*} [TopologicalSpace X]

/-- **Gillman--Jerison primality criterion for $z$-ideals**: a proper ring $z$-ideal $I$ of
$C(X, \mathbb{R})$ is prime if and only if $f g = 0$ implies $f \in I$ or $g \in I$ for all
$f, g \in C(X, \mathbb{R})$. -/
theorem isPrime_of_isZIdeal_iff {I : Ideal C(X, ℝ)} (hI_ne : I ≠ ⊤) (hI : I.IsZIdeal) :
    I.IsPrime ↔ ∀ f g : C(X, ℝ), f * g = 0 → f ∈ I ∨ g ∈ I := by
  refine ⟨fun hp f g hfg ↦ hp.mem_or_mem (hfg.symm ▸ I.zero_mem), fun h0 ↦ ?_⟩
  have hI_zero : IsZeroSetZIdeal I := isZIdeal_iff_isZeroSetZIdeal.mp hI
  rw [Ideal.isPrime_iff]
  refine ⟨hI_ne, fun {f g} hfg ↦ ?_⟩
  let u : C(X, ℝ) :=
    ⟨fun x ↦ max (|f x| - |g x|) 0, (f.continuous.abs.sub g.continuous.abs).max continuous_const⟩
  let v : C(X, ℝ) :=
    ⟨fun x ↦ max (|g x| - |f x|) 0, (g.continuous.abs.sub f.continuous.abs).max continuous_const⟩
  have huv : u * v = 0 := by
    ext x; change max (|f x| - |g x|) 0 * max (|g x| - |f x|) 0 = 0
    rcases le_total |f x| |g x| with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
  have hmem_of : ∀ {a b w : C(X, ℝ)}, a * b ∈ I → w ∈ I →
      (∀ x, w x = 0 → |a x| ≤ |b x|) → a ∈ I := fun {a b w} hab hw hle ↦ by
    have hsq : w ^ 2 + (a * b) ^ 2 ∈ I :=
      I.add_mem (by simpa [sq] using I.mul_mem_left w hw)
        (by simpa [sq] using I.mul_mem_left (a * b) hab)
    refine hI_zero (fun x hx ↦ ?_) hsq
    have ⟨hw0, hab0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      (hx : (w x) ^ 2 + (a x * b x) ^ 2 = 0)
    have hab_le := hle x (sq_eq_zero_iff.mp hw0)
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hab0) with ha0 | hb0
    · exact ha0
    · rw [hb0, abs_zero] at hab_le; exact abs_eq_zero.mp (le_antisymm hab_le (abs_nonneg _))
  rcases h0 u v huv with hu | hv
  · exact Or.inl (hmem_of hfg hu fun x hx ↦ sub_nonpos.mp ((le_max_left _ _).trans_eq hx))
  · exact Or.inr (hmem_of (mul_comm f g ▸ hfg) hv fun x hx ↦
      sub_nonpos.mp ((le_max_left _ _).trans_eq hx))

/-- Primality criterion for the support ideal $C_{\mathcal{P}}(X)$: $C_{\mathcal{P}}(X)$ is a prime
ideal of $C(X, \mathbb{R})$ iff $X \notin \mathcal{P}$ and of any two disjoint cozero sets in $X$,
at least one has its closure in $\mathcal{P}$. -/
theorem isPrime_supportIdeal_iff (P : ClosedSetIdeal X) :
    (supportIdeal P).IsPrime ↔
      (Set.univ : Set X) ∉ P ∧
        ∀ f g : C(X, ℝ), Disjoint f.zeroSetᶜ g.zeroSetᶜ →
          closure f.zeroSetᶜ ∈ P ∨ closure g.zeroSetᶜ ∈ P := by
  have hmul_disj : ∀ f g : C(X, ℝ), f * g = 0 ↔ Disjoint f.zeroSetᶜ g.zeroSetᶜ := fun f g ↦ by
    rw [Set.disjoint_left]
    refine ⟨fun h x hf hg ↦ (mul_eq_zero.mp (DFunLike.congr_fun h x)).elim hf hg, fun h ↦ ?_⟩
    ext x; change f x * g x = 0
    by_cases hf : f x = 0
    · rw [hf, zero_mul]
    · rw [(by by_contra hg; exact h hf hg : g x = 0), mul_zero]
  refine ⟨fun hp ↦ ⟨mt supportIdeal_eq_top_iff.mpr hp.ne_top, fun f g hdisj ↦
      hp.mem_or_mem (((hmul_disj f g).mpr hdisj).symm ▸ (supportIdeal P).zero_mem)⟩,
    fun ⟨huniv, hdisj⟩ ↦ (isPrime_of_isZIdeal_iff (mt supportIdeal_eq_top_iff.mp huniv)
      (isZIdeal_supportIdeal P)).mpr fun f g hfg ↦ hdisj f g ((hmul_disj f g).mp hfg)⟩

end PrimeZIdeal

/-! ### 5. Locally finite sums, Mandelker's theorem (1971), and Azarpanah--Soundararajan -/

section LocallyFiniteAndMandelker

variable {X : Type*} [TopologicalSpace X]

private lemma continuous_tsum_of_locallyFinite {U : ℕ → Set X} (hU : LocallyFinite U)
    {h : ℕ → C(X, ℝ)} (hsupp : ∀ n y, y ∉ U n → h n y = 0) :
    Continuous (fun y ↦ ∑' n, h n y) := by
  classical
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨V, hVnhds, hVfin⟩ := hU x
  let F : Finset ℕ := hVfin.toFinset
  have hFcont : Continuous (fun y ↦ ∑ n ∈ F, h n y) := by
    induction F using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).continuous.add ih
  refine hFcont.continuousAt.congr (Filter.eventuallyEq_of_mem hVnhds fun y hyV ↦ ?_)
  exact (tsum_eq_sum fun n hnF ↦
    hsupp n y fun hyU ↦ hnF (hVfin.mem_toFinset.mpr ⟨y, hyU, hyV⟩)).symm

private lemma tsum_apply_eq_single_of_pairwise_disjoint {U : ℕ → Set X}
    (hdisj : Pairwise (fun m n ↦ Disjoint (U m) (U n)))
    {h : ℕ → C(X, ℝ)} (hsupp : ∀ n y, y ∉ U n → h n y = 0) {k : ℕ} {y : X} (hy : y ∈ U k) :
    (∑' n, h n y) = h k y :=
  tsum_eq_single k fun n hnk ↦ hsupp n y fun hyn ↦ Set.disjoint_left.mp (hdisj hnk) hyn hy

private lemma gap_of_step {a : ℕ → ℝ} (hstep : ∀ n : ℕ, a n + 2 < a (n + 1)) :
    ∀ m n : ℕ, m ≠ n → 2 ≤ |a m - a n| := by
  have hlt : ∀ {m n : ℕ}, m < n → a m + 2 ≤ a n := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact (hstep m).le
    | @step k _ ih => linarith [hstep k]
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [hlt h])]; linarith [hlt h]
  · rw [abs_of_nonneg (by linarith [hlt h])]; linarith [hlt h]

private lemma abs_sub_le_four {a b c d p : ℝ} :
    |a - b| ≤ |c - a| + |c - p| + |d - p| + |d - b| := by
  have h1 : |a - p| ≤ |c - a| + |c - p| := by
    rw [show a - p = -(c - a) + (c - p) by ring]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h2 : |p - b| ≤ |d - p| + |d - b| := by
    rw [show p - b = -(d - p) + (d - b) by ring]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h3 : |a - b| ≤ |a - p| + |p - b| := by
    rw [show a - b = (a - p) + (p - b) by ring]; exact abs_add_le _ _
  linarith

private lemma pairwise_disjoint_and_locallyFinite_abs_sub_lt_half {Y : Type*} [TopologicalSpace Y]
    (u : C(Y, ℝ)) {a : ℕ → ℝ} (hgap : ∀ m n : ℕ, m ≠ n → 2 ≤ |a m - a n|) :
    let W : ℕ → Set Y := fun n ↦ {y : Y | |u y - a n| < 1 / 2}
    (∀ n, IsOpen (W n)) ∧ Pairwise (fun m n ↦ Disjoint (W m) (W n)) ∧ LocallyFinite W := by
  intro W
  refine ⟨fun _ ↦ isOpen_lt (u.continuous.sub continuous_const).abs continuous_const,
    fun m n hmn ↦ Set.disjoint_left.mpr fun y hym hyn ↦ ?_, fun p ↦ ?_⟩
  · have hm' : |u y - a m| < 1 / 2 := hym; have hn' : |u y - a n| < 1 / 2 := hyn
    have hle := abs_sub_le_four (a := a m) (b := a n) (c := u y) (d := u y) (p := u y)
    rw [sub_self, abs_zero] at hle; linarith [hgap m n hmn]
  · let V : Set Y := {y : Y | |u y - u p| < 1 / 2}
    have hVo : IsOpen V := isOpen_lt (u.continuous.sub continuous_const).abs continuous_const
    refine ⟨V, hVo.mem_nhds (by simp [V]),
      Set.Subsingleton.finite fun m ⟨y₁, hy₁W, hy₁V⟩ n ⟨y₂, hy₂W, hy₂V⟩ ↦ ?_⟩
    by_contra hmn
    have h1 : |u y₁ - a m| < 1 / 2 := hy₁W; have h2 : |u y₁ - u p| < 1 / 2 := hy₁V
    have h3 : |u y₂ - u p| < 1 / 2 := hy₂V; have h4 : |u y₂ - a n| < 1 / 2 := hy₂W
    linarith [hgap m n hmn,
      abs_sub_le_four (a := a m) (b := a n) (c := u y₁) (d := u y₂) (p := u p)]

private lemma exists_abs_unbounded_of_not_isPseudocompact {Y : Type*} [TopologicalSpace Y]
    (h : ¬ IsPseudocompact Y) : ∃ g : C(Y, ℝ), (∀ y, 0 ≤ g y) ∧ ∀ R : ℝ, ∃ y : Y, R < g y := by
  rw [isPseudocompact_iff] at h; push Not at h
  obtain ⟨g₀, hg₀⟩ := h
  refine ⟨⟨fun y ↦ |g₀ y|, g₀.continuous.abs⟩, fun _ ↦ abs_nonneg _, fun R ↦ ?_⟩
  by_contra! hle
  refine hg₀ (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨max R 0, ?_⟩)
  rintro _ ⟨y, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact (hle y).trans (le_max_left R 0)

/-- **Mandelker's theorem (1971)**: on a completely regular space $X$, the topological support
`tsupport f` ($= \overline{X \setminus Z(f)}$) of any $f \in C(X, \mathbb{R})$ is a bounded subset
of $X$ if and only if it is a pseudocompact subspace of $X$. -/
theorem isBoundedSubset_tsupport_iff_isPseudocompact [CompletelyRegularSpace X] (f : C(X, ℝ)) :
    IsBoundedSubset (tsupport f) ↔ IsPseudocompact (tsupport f) := by
  classical
  refine ⟨fun hbdd ↦ ?_, IsBoundedSubset.of_isPseudocompact⟩
  rw [tsupport_eq_closure_compl_zeroSet] at hbdd ⊢
  set S : Set X := closure f.zeroSetᶜ
  by_contra hnot_pc
  obtain ⟨g, _, hg_unbdd⟩ := exists_abs_unbounded_of_not_isPseudocompact hnot_pc
  have hex_cozero : ∀ R : ℝ, ∃ x : X, ∃ hx : x ∈ f.zeroSetᶜ, R < g ⟨x, subset_closure hx⟩ :=
    fun R ↦ by
      obtain ⟨y, hy⟩ := hg_unbdd R
      obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp (isOpen_lt continuous_const g.continuous)
      obtain ⟨x, hxO, hxf⟩ := mem_closure_iff.mp y.property O hOo
        (show y ∈ (Subtype.val ⁻¹' O : Set S) by rw [hOeq]; exact hy)
      refine ⟨x, hxf, ?_⟩
      change (⟨x, subset_closure hxf⟩ : S) ∈ {z : S | R < g z}; rw [← hOeq]; exact hxO
  let step (r : ℝ) : {x : X // ∃ hx : x ∈ f.zeroSetᶜ, r + 2 < g ⟨x, subset_closure hx⟩} :=
    let h := hex_cozero (r + 2); ⟨Classical.choose h, Classical.choose_spec h⟩
  let seq : ℕ → {x : X // x ∈ f.zeroSetᶜ} :=
    Nat.rec ⟨(step 0).val, (step 0).property.1⟩ fun _ prev ↦
      ⟨(step (g ⟨prev.val, subset_closure prev.property⟩)).val, (step
          (g ⟨prev.val, subset_closure prev.property⟩)).property.1⟩
  let x : ℕ → X := fun n ↦ (seq n).val
  have hx_supp : ∀ n, x n ∈ f.zeroSetᶜ := fun n ↦ (seq n).property
  obtain ⟨hWS_open, hWS_disj, hWS_lf⟩ := pairwise_disjoint_and_locallyFinite_abs_sub_lt_half g
    (gap_of_step fun n ↦ (step (g ⟨(seq n).val, subset_closure (seq n).property⟩)).property.2)
  choose O hOo hOeq using fun n ↦ isOpen_induced_iff.mp (hWS_open n)
  let U : ℕ → Set X := fun n ↦ f.zeroSetᶜ ∩ O n
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ f.isClosed_zeroSet.isOpen_compl.inter (hOo n)
  have hxU : ∀ n, x n ∈ U n := fun n ↦ ⟨hx_supp n, by
    change (⟨x n, subset_closure (hx_supp n)⟩ : S) ∈ (Subtype.val ⁻¹' O n : Set S)
    rw [hOeq n]; simp [x]⟩
  have hU_disj : Pairwise (fun m n ↦ Disjoint (U m) (U n)) := fun m n hmn ↦
    Set.disjoint_left.mpr fun y hym hyn ↦ Set.disjoint_left.mp (hWS_disj hmn)
      (hOeq m ▸ hym.2 : (⟨y, subset_closure hym.1⟩ : S) ∈ _)
      (hOeq n ▸ hyn.2 : (⟨y, subset_closure hyn.1⟩ : S) ∈ _)
  have hU_lf : LocallyFinite U := fun p ↦ by
    by_cases hpS : p ∈ S
    · obtain ⟨W₀, hW₀nhds, hW₀fin⟩ := hWS_lf ⟨p, hpS⟩
      obtain ⟨V₀, hV₀sub, hV₀o, hpV₀⟩ := mem_nhds_iff.mp hW₀nhds
      obtain ⟨W, hWo, hWeq⟩ := isOpen_induced_iff.mp hV₀o
      have hpW : p ∈ W := by change (⟨p, hpS⟩ : S) ∈ (Subtype.val ⁻¹' W : Set S); rwa [hWeq]
      refine ⟨W, hWo.mem_nhds hpW, hW₀fin.subset fun n ⟨y, hyU, hyW⟩ ↦
        ⟨⟨y, subset_closure hyU.1⟩, hOeq n ▸ hyU.2, hV₀sub (hWeq ▸ hyW)⟩⟩
    · refine ⟨Sᶜ, isClosed_closure.isOpen_compl.mem_nhds hpS, ?_⟩
      have hempty : {n : ℕ | (U n ∩ Sᶜ).Nonempty} = ∅ := by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          Set.not_nonempty_iff_eq_empty]
        exact Set.disjoint_iff_inter_eq_empty.mp
          (disjoint_compl_right.mono_left (Set.inter_subset_left.trans subset_closure))
      rw [hempty]; exact Set.finite_empty
  choose h hhx _ hh_supp using fun n ↦
    exists_bump_of_isOpen (hUo n) (hxU n) (Nat.cast_nonneg n)
  let H : C(X, ℝ) := ⟨fun y ↦ ∑' n, h n y, continuous_tsum_of_locallyFinite hU_lf hh_supp⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (hbdd H)
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  have hHn : H (x n) = (n : ℝ) := by
    change (∑' k, h k (x n)) = (n : ℝ)
    rw [tsum_apply_eq_single_of_pairwise_disjoint hU_disj hh_supp (hxU n), hhx n]
  have hle : dist (n : ℝ) 0 ≤ R :=
    Metric.mem_closedBall.mp (hR ⟨x n, subset_closure (hx_supp n), hHn⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith [le_max_left R 0]

/-- On a completely regular space $X$, $f \in C(X, \mathbb{R})$ has bounded support iff it has
pseudocompact support, i.e., $C_\beta(X) = C_\psi(X)$. -/
theorem mem_supportIdeal_bounded_iff_isPseudocompact [CompletelyRegularSpace X] {f : C(X, ℝ)} :
    f ∈ supportIdeal (ClosedSetIdeal.bounded X) ↔ IsPseudocompact (tsupport f) := by
  rw [mem_supportIdeal_iff_tsupport, ClosedSetIdeal.mem_bounded_iff,
    isBoundedSubset_tsupport_iff_isPseudocompact]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isClosed_tsupport f, h⟩⟩

/-- On a completely regular space $X$, the support ideal $C_\beta(X) = C_\psi(X)$ of functions with
bounded (equivalently pseudocompact) support is prime iff $X$ is not pseudocompact and of any two
disjoint cozero sets, one has pseudocompact closure. -/
theorem isPrime_supportIdeal_bounded_iff [CompletelyRegularSpace X] :
    (supportIdeal (ClosedSetIdeal.bounded X)).IsPrime ↔
      ¬ IsPseudocompact X ∧
        ∀ f g : C(X, ℝ), Disjoint f.zeroSetᶜ g.zeroSetᶜ →
          IsPseudocompact (closure f.zeroSetᶜ) ∨ IsPseudocompact (closure g.zeroSetᶜ) := by
  rw [isPrime_supportIdeal_iff, ClosedSetIdeal.mem_bounded_iff,
    and_iff_right isClosed_univ, isBoundedSubset_univ_iff_isPseudocompact]
  refine and_congr_right fun _ ↦ forall₂_congr fun f g ↦ imp_congr_right fun _ ↦ ?_
  rw [ClosedSetIdeal.mem_bounded_iff, ClosedSetIdeal.mem_bounded_iff,
    and_iff_right isClosed_closure, and_iff_right isClosed_closure,
    ← tsupport_eq_closure_compl_zeroSet f, ← tsupport_eq_closure_compl_zeroSet g,
    isBoundedSubset_tsupport_iff_isPseudocompact f, isBoundedSubset_tsupport_iff_isPseudocompact g]

/-- **Azarpanah--Soundararajan (2001) / Acharyya--Ghosh (2003)**: on a locally compact completely
regular space $X$, the vanishing subring $C_\infty(X)$ is closed under multiplication by all
$g \in C(X, \mathbb{R})$ (i.e., forms an ideal of $C(X, \mathbb{R})$) if and only if $X$ is
pseudocompact. -/
theorem isIdeal_vanishingCompact_iff_isPseudocompact [CompletelyRegularSpace X]
    [LocallyCompactSpace X] :
    (∀ g : C(X, ℝ), ∀ f ∈ vanishingSubring (ClosedSetIdeal.compact X),
      g * f ∈ vanishingSubring (ClosedSetIdeal.compact X)) ↔ IsPseudocompact X := by
  classical
  refine ⟨fun hideal ↦ ?_, fun hpc g f hf ε hε ↦ ?_⟩
  · by_contra hnot_pc
    obtain ⟨u, hu_nn, hu_unbdd⟩ := exists_abs_unbounded_of_not_isPseudocompact hnot_pc
    let step (n : ℕ) (r : ℝ) : {x : X // max (r + 2) (((n : ℝ) + 1) ^ 2) < u x} :=
      let h := hu_unbdd (max (r + 2) (((n : ℝ) + 1) ^ 2))
      ⟨Classical.choose h, Classical.choose_spec h⟩
    let x : ℕ → X := Nat.rec (step 0 0).val fun n prev ↦ (step (n + 1) (u prev)).val
    have hx_sq : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 < u (x n) := fun n ↦ by
      cases n with
      | zero => exact lt_of_le_of_lt (le_max_right _ _) (step 0 0).property
      | succ n => exact lt_of_le_of_lt (le_max_right _ _) (step (n + 1) (u (x n))).property
    obtain ⟨hWo, hW_disj, hW_lf⟩ := pairwise_disjoint_and_locallyFinite_abs_sub_lt_half u
      (gap_of_step fun n ↦ lt_of_le_of_lt (le_max_left _ _) (step (n + 1) (u (x n))).property)
    choose K hKnhds hKW hKc using fun n ↦
      LocallyCompactSpace.local_compact_nhds (x n) _ ((hWo n).mem_nhds (by simp))
    let U : ℕ → Set X := fun n ↦ interior (K n)
    have hxU : ∀ n, x n ∈ U n := fun n ↦ mem_interior_iff_mem_nhds.mpr (hKnhds n)
    have hUW : ∀ n, U n ⊆ {y : X | |u y - u (x n)| < 1 / 2} := fun n ↦ interior_subset.trans (hKW n)
    have hU_disj : Pairwise (fun m n ↦ Disjoint (U m) (U n)) := fun m n hmn ↦
      (hW_disj hmn).mono (hUW m) (hUW n)
    choose h hhx hh_rng hh_supp using fun n ↦
      exists_bump_of_isOpen isOpen_interior (hxU n) (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
    let f : C(X, ℝ) :=
      ⟨fun y ↦ ∑' n, h n y, continuous_tsum_of_locallyFinite (hW_lf.subset hUW) hh_supp⟩
    have hf_van : f ∈ vanishingSubring (ClosedSetIdeal.compact X) := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hsub : {y : X | ε ≤ |f y|} ⊆ ⋃ n ∈ Finset.range N, K n := fun y hy ↦ by
        have hy' : ε ≤ |f y| := hy
        have hfy_ne : f y ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hy'; linarith
        obtain ⟨n, hyn⟩ : ∃ n, y ∈ U n := by
          by_contra! hnot
          exact hfy_ne (by change (∑' n, h n y) = 0; simp [fun n ↦ hh_supp n y (hnot n)])
        have hfyeq : f y = h n y := tsum_apply_eq_single_of_pairwise_disjoint hU_disj hh_supp hyn
        have hlt_N : n < N := by
          by_contra! hge
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
          have h2 : |f y| ≤ 1 / ((n : ℝ) + 1) := by
            rw [hfyeq, abs_of_nonneg (hh_rng n y).1]; exact (hh_rng n y).2
          linarith
        exact Set.mem_biUnion (Finset.mem_range.mpr hlt_N) (interior_subset hyn)
      exact ⟨isClosed_le continuous_const f.continuous.abs,
        (Finset.isCompact_biUnion (Finset.range N) fun n _ ↦ hKc n).of_isClosed_subset
          (isClosed_le continuous_const f.continuous.abs) hsub⟩
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      ((hideal u f hf_van 1 one_pos).2.image u.continuous).isBounded
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
    have hfxn : f (x n) = 1 / ((n : ℝ) + 1) := by
      change (∑' k, h k (x n)) = 1 / ((n : ℝ) + 1)
      rw [tsum_apply_eq_single_of_pairwise_disjoint hU_disj hh_supp (hxU n), hhx n]
    have hxn_mem : x n ∈ {y : X | (1 : ℝ) ≤ |(u * f) y|} := by
      change 1 ≤ |u (x n) * f (x n)|; rw [hfxn]
      rw [abs_of_nonneg (mul_nonneg (hu_nn (x n)) (by positivity)), mul_one_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), one_mul]
      nlinarith [hx_sq n]
    have hle : dist (u (x n)) 0 ≤ R := Metric.mem_closedBall.mp (hR ⟨x n, hxn_mem, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn (x n))] at hle
    have hR0 : R ≤ max R 0 := le_max_left R 0
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hx_sq n]
  · obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (hpc.isBounded_range g)
    let B : ℝ := max M 0 + 1
    have hB_pos : 0 < B := by positivity
    have hsub : {x : X | ε ≤ |(g * f) x|} ⊆ {x : X | ε / B ≤ |f x|} := fun x hx ↦ by
      have hgx : |g x| ≤ B := by
        have hd : dist (g x) 0 ≤ M := Metric.mem_closedBall.mp (hM ⟨x, rfl⟩)
        rw [Real.dist_eq, sub_zero] at hd; linarith [le_max_left M 0]
      have hle : ε ≤ |g x| * |f x| := by simpa [mul_apply, abs_mul] using hx
      have hle' := hle.trans (mul_le_mul_of_nonneg_right hgx (abs_nonneg _))
      exact (div_le_iff₀ hB_pos).mpr (by linarith)
    exact (ClosedSetIdeal.compact X).subset_mem (hf (ε / B) (div_pos hε hB_pos))
      (isClosed_le continuous_const (g * f).continuous.abs) hsub

/-- Equivalent ideal-existence formulation of the Azarpanah--Soundararajan / Acharyya--Ghosh
theorem: on a locally compact completely regular space $X$,
`vanishingSubring (ClosedSetIdeal.compact X)` is the carrier of an ideal of $C(X, \mathbb{R})$ iff
$X$ is pseudocompact. -/
theorem exists_ideal_eq_vanishingSubring_compact_iff_isPseudocompact [CompletelyRegularSpace X]
    [LocallyCompactSpace X] :
    (∃ I : Ideal C(X, ℝ), (I : Set C(X, ℝ)) = vanishingSubring (ClosedSetIdeal.compact X)) ↔
      IsPseudocompact X := by
  rw [← isIdeal_vanishingCompact_iff_isPseudocompact]
  refine ⟨fun ⟨I, hI⟩ g f hf ↦ ?_, fun hmul ↦ ⟨{
    carrier := vanishingSubring (ClosedSetIdeal.compact X)
    add_mem' := (vanishingSubring _).add_mem
    zero_mem' := (vanishingSubring _).zero_mem
    smul_mem' := fun g _ hf ↦ hmul g _ hf }, rfl⟩⟩
  rw [← SetLike.mem_coe, ← hI] at hf ⊢; exact I.mul_mem_left g hf

end LocallyFiniteAndMandelker

end ContinuousMap

namespace TopologicalSpace

/-- On a completely regular space $X$, being locally pseudocompact is equivalent to being locally
bounded (`IsLocallyIn (ClosedSetIdeal.bounded X)`). -/
theorem isLocallyPseudocompact_iff_isLocallyIn_bounded {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] :
    IsLocallyPseudocompact X ↔ IsLocallyIn (ClosedSetIdeal.bounded X) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨W, hWo, hxW, hWpc⟩ := h x
    exact ⟨W, hWo, hxW, isClosed_closure, IsBoundedSubset.of_isPseudocompact hWpc⟩
  · obtain ⟨W, hWo, hxW, _, hWbdd⟩ := h x
    obtain ⟨f, hfx, _, hf_out⟩ := ContinuousMap.exists_bump_of_isOpen hWo hxW zero_le_one
    have hsub : f.zeroSetᶜ ⊆ W := fun y hy ↦ by by_contra hyW; exact hy (hf_out y hyW)
    refine ⟨f.zeroSetᶜ, f.isClosed_zeroSet.isOpen_compl, by change f x ≠ 0; simp [hfx], ?_⟩
    rw [← ContinuousMap.tsupport_eq_closure_compl_zeroSet]
    exact (ContinuousMap.isBoundedSubset_tsupport_iff_isPseudocompact f).mp
      (by rw [ContinuousMap.tsupport_eq_closure_compl_zeroSet]
          exact hWbdd.mono (closure_mono hsub))

end TopologicalSpace

/-! ### 6. Nontrivial positive, negative, and sharpness witnesses -/

section Witnesses

open TopologicalSpace

/-- The open interval $(0, 1) \subseteq \mathbb{R}$ is a bounded subset of $\mathbb{R}$. -/
theorem Real.isBoundedSubset_Ioo_zero_one : IsBoundedSubset (Set.Ioo (0 : ℝ) 1) :=
  (IsBoundedSubset.of_isCompact isCompact_Icc).mono Set.Ioo_subset_Icc_self

/-- The open interval $(0, 1) \subseteq \mathbb{R}$ is not pseudocompact (via $x \mapsto x^{-1}$),
demonstrating that Mandelker's equivalence fails for general bounded subsets. -/
theorem Real.not_isPseudocompact_Ioo_zero_one : ¬ IsPseudocompact (Set.Ioo (0 : ℝ) 1) := by
  intro hpc
  let g : C(Set.Ioo (0 : ℝ) 1, ℝ) :=
    ⟨fun y ↦ (y.val)⁻¹, continuous_subtypeVal.inv₀ fun y ↦ y.property.1.ne'⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (hpc.isBounded_range g)
  let M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by positivity
  have hmem : M⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hM_pos, inv_lt_one_of_one_lt₀ (by dsimp only [M]; linarith [le_max_right R 1])⟩
  have hle : dist (M⁻¹)⁻¹ 0 ≤ R := Metric.mem_closedBall.mp (hR ⟨⟨M⁻¹, hmem⟩, rfl⟩)
  rw [inv_inv, Real.dist_eq, sub_zero, abs_of_pos hM_pos] at hle; linarith [le_max_left R 1]

/-- The real line $\mathbb{R}$ is not a bounded subset of itself. -/
theorem Real.not_isBoundedSubset_univ : ¬ IsBoundedSubset (Set.univ : Set ℝ) := by
  rw [isBoundedSubset_univ_iff_isPseudocompact]; exact Real.not_isPseudocompact

/-- The real line $\mathbb{R}$ is locally compact, hence locally in `ClosedSetIdeal.compact ℝ`. -/
theorem Real.isLocallyIn_compact : IsLocallyIn (ClosedSetIdeal.compact ℝ) :=
  isLocallyIn_compact_iff_locallyCompactSpace.mpr inferInstance

/-- The real line $\mathbb{R}$ is not locally in `⊥ : ClosedSetIdeal ℝ`. -/
theorem Real.not_isLocallyIn_bot : ¬ IsLocallyIn (⊥ : ClosedSetIdeal ℝ) := fun h ↦ by
  obtain ⟨W, _, h0W, hcl⟩ := h 0
  exact ((ClosedSetIdeal.mem_bot_iff.mp hcl) ▸ subset_closure h0W : (0 : ℝ) ∈ (∅ : Set ℝ))

/-- The real line $\mathbb{R}$ is locally pseudocompact. -/
theorem Real.isLocallyPseudocompact : IsLocallyPseudocompact ℝ := by
  rw [isLocallyPseudocompact_iff_isLocallyIn_bounded]
  intro x; obtain ⟨W, hWo, hxW, hWc⟩ := Real.isLocallyIn_compact x
  exact ⟨W, hWo, hxW, ClosedSetIdeal.compact_le_bounded hWc⟩

/-- Positive `[Nontrivial]` witness: $C(\mathrm{Fin}\ 2, \mathbb{R})$ is Noetherian. -/
theorem ContinuousMap.isNoetherianRing_fin_two : IsNoetherianRing C(Fin 2, ℝ) :=
  isNoetherianRing_iff_finite.mpr inferInstance

/-- Negative `[Nontrivial]` witness: $C(\mathbb{R}, \mathbb{R})$ is not Noetherian. -/
theorem ContinuousMap.not_isNoetherianRing_real : ¬ IsNoetherianRing C(ℝ, ℝ) := by
  rw [isNoetherianRing_iff_finite]; exact not_finite_iff_infinite.mpr inferInstance

/-- Negative `[Nontrivial]` witness: $C_\infty(\mathbb{R})$ is not closed under multiplication by
$C(\mathbb{R}, \mathbb{R})$. -/
theorem ContinuousMap.not_isIdeal_vanishingCompact_real :
    ¬ (∀ g : C(ℝ, ℝ), ∀ f ∈ vanishingSubring (ClosedSetIdeal.compact ℝ),
      g * f ∈ vanishingSubring (ClosedSetIdeal.compact ℝ)) := by
  rw [isIdeal_vanishingCompact_iff_isPseudocompact]; exact Real.not_isPseudocompact

/-- Positive `[Nontrivial]` witness: $C_\infty(\mathrm{Fin}\ 2)$ is closed under multiplication by
$C(\mathrm{Fin}\ 2, \mathbb{R})$. -/
theorem ContinuousMap.isIdeal_vanishingCompact_fin_two :
    ∀ g : C(Fin 2, ℝ), ∀ f ∈ vanishingSubring (ClosedSetIdeal.compact (Fin 2)),
      g * f ∈ vanishingSubring (ClosedSetIdeal.compact (Fin 2)) :=
  isIdeal_vanishingCompact_iff_isPseudocompact.mpr inferInstance

/-- Negative `[Nontrivial]` witness: the compactly supported ideal $C_K(\mathbb{R})$ is not prime
in $C(\mathbb{R}, \mathbb{R})$. -/
theorem ContinuousMap.not_isPrime_supportIdeal_compact_real :
    ¬ (supportIdeal (ClosedSetIdeal.compact ℝ)).IsPrime := by
  rw [isPrime_supportIdeal_iff]; rintro ⟨_, hdisj⟩
  let f : C(ℝ, ℝ) := ⟨fun x ↦ max x 0, continuous_id.max continuous_const⟩
  let g : C(ℝ, ℝ) := ⟨fun x ↦ max (-x) 0, continuous_neg.max continuous_const⟩
  have hfg : Disjoint f.zeroSetᶜ g.zeroSetᶜ := Set.disjoint_left.mpr fun x hf hg ↦ by
    have hx1 : 0 < x := lt_of_not_ge fun h ↦ hf (max_eq_right h)
    have hx2 : 0 < -x := lt_of_not_ge fun h ↦ hg (max_eq_right h); linarith
  have hnot_bdd : ∀ {s : ℝ} {φ : C(ℝ, ℝ)}, (s = 1 ∨ s = -1) →
      (∀ t : ℝ, 0 < t → φ (s * t) = t) → ¬ IsCompact (closure φ.zeroSetᶜ) :=
    fun {s φ} hs hφ hc ↦ by
      obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hc.isBounded
      let t : ℝ := max R 0 + 1
      have ht : 0 < t := by positivity
      have hmem : s * t ∈ closure φ.zeroSetᶜ :=
        subset_closure (by change φ (s * t) ≠ 0; rw [hφ t ht]; exact ht.ne')
      have hle : dist (s * t) 0 ≤ R := Metric.mem_closedBall.mp (hR hmem)
      rw [Real.dist_eq, sub_zero, abs_mul, (by rcases hs with rfl | rfl <;> norm_num : |s| = 1),
        one_mul, abs_of_pos ht] at hle
      linarith [le_max_left R 0]
  rcases hdisj f g hfg with hf_c | hg_c
  · exact hnot_bdd (Or.inl rfl)
      (fun t ht ↦ by change max (1 * t) 0 = t; rw [one_mul, max_eq_left ht.le]) hf_c.2
  · exact hnot_bdd (Or.inr rfl)
      (fun t ht ↦ by change max (-(-1 * t)) 0 = t; simp [max_eq_left ht.le]) hg_c.2

/-- Positive `[Nontrivial]` witness: on `Fin 2`, the ideal of subsets avoiding `1` yields a prime
support ideal in $C(\mathrm{Fin}\ 2, \mathbb{R})$. -/
theorem ContinuousMap.exists_isPrime_supportIdeal_fin_two :
    ∃ P : ClosedSetIdeal (Fin 2), (supportIdeal P).IsPrime := by
  let P : ClosedSetIdeal (Fin 2) :=
    ⟨{A : Set (Fin 2) | (1 : Fin 2) ∉ A}, fun _ _ ↦ isClosed_discrete _, Set.notMem_empty 1,
      fun _ _ hA hB h ↦ h.elim hA hB, fun _ _ hA _ hBA h ↦ hA (hBA h)⟩
  refine ⟨P, (isPrime_supportIdeal_iff P).mpr ⟨fun h ↦ h (Set.mem_univ 1), fun f g hdisj ↦ ?_⟩⟩
  change (1 : Fin 2) ∉ closure f.zeroSetᶜ ∨ (1 : Fin 2) ∉ closure g.zeroSetᶜ
  rw [closure_discrete, closure_discrete]
  by_cases hf : (1 : Fin 2) ∈ f.zeroSetᶜ
  · exact Or.inr fun hg ↦ Set.disjoint_left.mp hdisj hf hg
  · exact Or.inl hf

end Witnesses
