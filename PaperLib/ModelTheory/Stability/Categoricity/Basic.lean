module

public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.ModelTheory.Order

/-!
# The Łoś–Vaught Criterion, Finite-Model Rigidity, and Canonical Instantiations

This module develops the semantic completeness and elementary equivalence theory surrounding
categoricity in power (`Cardinal.Categorical`) and total categoricity
(`PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical`):

1. **The Łoś–Vaught Criterion**: elementary equivalence and sentence-realization agreement for
   models of cardinality $\kappa$ (including across independent universes via `Cardinal.lift`),
   Łoś–Vaught elementary equivalence and complete-theory equality for arbitrary infinite models in
   independent universes when $\kappa \ge \max(\aleph_0, |\mathcal{L}|)$, and unbundled
   Łoś–Vaught completeness criteria for $\kappa$-categorical and totally categorical theories with
   no finite models.
2. **Finite-Structure Rigidity and Completeness Obstructions**: preservation of finiteness,
   `ENat.card`, `Nat.card`, and lifted cardinalities under elementary equivalence over arbitrary
   (possibly uncountable) languages, first-order isomorphism rigidity of elementarily equivalent
   finite structures
   (`PaperLib.FirstOrder.Language.ElementarilyEquivalent.nonempty_equiv_of_finite`),
   automatic finite-power categoricity of complete theories
   (`PaperLib.FirstOrder.Language.Theory.IsComplete.categorical_of_lt_aleph0`), and finite-model
   obstructions to completeness (witnessed in particular by `(∅ : Language.empty.Theory)`).
3. **Canonical Instantiations**: elementary equivalence and complete-theory equality across
   independent universes for pure infinite sets over `FirstOrder.Language.empty` (specializing to
   $\mathbb{N}$ and $\mathbb{Z}$), nonempty models of dense linear orders without endpoints
   `FirstOrder.Language.dlo` (specializing to densely ordered linear orders without endpoints and
   concretely $\mathbb{Q}$ and $\mathbb{R}$), and models of `FirstOrder.Language.Theory.ACF p`
   for arbitrary $p \in \mathbb{N}$ (specializing to algebraically closed fields of characteristic
   $p$).

## Main declarations

- `PaperLib.Cardinal.Categorical.elementarilyEquivalent`,
  `PaperLib.Cardinal.Categorical.realize_sentence_iff`,
  `PaperLib.Cardinal.Categorical.elementarilyEquivalent_of_lift`,
  `PaperLib.Cardinal.Categorical.realize_sentence_iff_of_lift`: elementary equivalence and sentence
  agreement at a categorical power $\kappa$ within a single universe and across independent
  universes.
- `PaperLib.Cardinal.Categorical.elementarilyEquivalent_of_infinite`,
  `PaperLib.Cardinal.Categorical.realize_sentence_iff_of_infinite`,
  `PaperLib.Cardinal.Categorical.completeTheory_eq_of_infinite`,
  `PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical.elementarilyEquivalent_of_infinite`,
  `PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical.completeTheory_eq_of_infinite`:
  Łoś–Vaught elementary equivalence and complete-theory equality for arbitrary infinite models
  across independent universes.
- `PaperLib.Cardinal.Categorical.isComplete_of_infinite_models`,
  `PaperLib.Cardinal.Categorical.isComplete_of_model_of_infinite_models`,
  `PaperLib.Cardinal.Categorical.isComplete_of_infinite_model_of_infinite_models`,
  `PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical.isComplete_of_infinite_models`,
  `PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical.isComplete_of_model_of_infinite_models`:
  unbundled Łoś–Vaught completeness criteria.
- `PaperLib.FirstOrder.Language.ElementarilyEquivalent.finite_iff`,
  `PaperLib.FirstOrder.Language.ElementarilyEquivalent.enatCard_eq`,
  `PaperLib.FirstOrder.Language.ElementarilyEquivalent.natCard_eq`,
  `PaperLib.FirstOrder.Language.ElementarilyEquivalent.lift_card_eq_of_finite`,
  `PaperLib.FirstOrder.Language.ElementarilyEquivalent.nonempty_equiv_of_finite`: cardinality
  preservation and isomorphism rigidity of elementarily equivalent finite structures over arbitrary
  languages.
- `PaperLib.FirstOrder.Language.Theory.IsComplete.categorical_of_lt_aleph0`,
  `PaperLib.FirstOrder.Language.Theory.IsComplete.isomorphismSpectrum_le_one_of_lt_aleph0`,
  `PaperLib.FirstOrder.Language.Theory.not_isComplete_of_finite_of_infinite`,
  `PaperLib.FirstOrder.Language.Theory.not_isComplete_of_enatCard_ne`,
  `PaperLib.FirstOrder.Language.Theory.not_isComplete_of_finite_of_lift_card_ne`,
  `PaperLib.FirstOrder.Language.Theory.not_isComplete_empty_empty`: automatic finite-power
  categoricity of complete theories and finite-model obstructions to completeness.
- `PaperLib.FirstOrder.Language.elementarilyEquivalent_empty_of_infinite`,
  `PaperLib.FirstOrder.Language.completeTheory_empty_eq_of_infinite`,
  `PaperLib.FirstOrder.Language.elementarilyEquivalent_empty_nat_int`,
  `PaperLib.FirstOrder.Language.completeTheory_empty_nat_eq_int`,
  `PaperLib.FirstOrder.Language.elementarilyEquivalent_dlo`,
  `PaperLib.FirstOrder.Language.completeTheory_dlo_eq`,
  `PaperLib.FirstOrder.Language.elementarilyEquivalent_order_of_denselyOrdered`,
  `PaperLib.FirstOrder.Language.elementarilyEquivalent_order_rat_real`,
  `PaperLib.FirstOrder.Language.completeTheory_order_rat_eq_real`,
  `PaperLib.FirstOrder.Field.elementarilyEquivalent_ACF`,
  `PaperLib.FirstOrder.Field.completeTheory_ACF_eq`,
  `PaperLib.FirstOrder.Field.elementarilyEquivalent_ring_of_isAlgClosed`: canonical Łoś–Vaught
  instantiations to pure infinite sets, dense linear orders without endpoints, and algebraically
  closed fields.

## References

- J. Łoś, *On the categoricity in power of elementary deductive systems and some related problems*,
  Colloq. Math. **3** (1954), 58–62, `doi:10.4064/cm-3-1-58-62`.
- R. L. Vaught, *Applications of the Löwenheim–Skolem–Tarski Theorem to Problems of Completeness
  and Decidability*, Indag. Math. (1954), `doi:10.1016/s1385-7258(54)50058-2`.
- D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, Springer-Verlag,
  New York, 2002, `doi:10.1007/b98860`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`,
  ISBN `978-0-521-30442-9`.
-/

public section

open Cardinal FirstOrder FirstOrder.Language

namespace PaperLib

section LosVaughtCriterion

universe u v w w₁ w₂

variable {L : Language.{u, v}}

/-- Any two nonempty models $M, N \models T$ in universe $w$ of cardinality $\kappa$ of a
$\kappa$-categorical theory $T$ are elementarily equivalent ($M \equiv_{\mathcal{L}} N$). -/
theorem Cardinal.Categorical.elementarilyEquivalent {T : L.Theory} {κ : _root_.Cardinal.{w}}
    (hcat : κ.Categorical T) (M N : Type w) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N] (hM : #M = κ) (hN : #N = κ) :
    M ≅[L] N := by
  obtain ⟨f⟩ := Cardinal.Categorical.nonempty_equiv hcat M N hM hN
  exact StrongHomClass.elementarilyEquivalent f

/-- Any two nonempty models $M, N \models T$ in universe $w$ of cardinality $\kappa$ of a
$\kappa$-categorical theory $T$ satisfy the same $\mathcal{L}$-sentences. -/
theorem Cardinal.Categorical.realize_sentence_iff {T : L.Theory} {κ : _root_.Cardinal.{w}}
    (hcat : κ.Categorical T) (M N : Type w) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N] (hM : #M = κ) (hN : #N = κ) (φ : L.Sentence) :
    M ⊨ φ ↔ N ⊨ φ :=
  (Cardinal.Categorical.elementarilyEquivalent hcat M N hM hN).realize_sentence φ

/-- Cross-universe elementary equivalence at a categorical power: if $T$ is $\kappa$-categorical
and $M, N \models T$ are nonempty models in independent universes whose lifted cardinalities match
$\kappa$, then $M \equiv_{\mathcal{L}} N$. -/
theorem Cardinal.Categorical.elementarilyEquivalent_of_lift {T : L.Theory}
    {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T) (M : Type w₁) (N : Type w₂)
    [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N]
    (hM : _root_.Cardinal.lift.{w} #M = _root_.Cardinal.lift.{w₁} κ)
    (hN : _root_.Cardinal.lift.{w} #N = _root_.Cardinal.lift.{w₂} κ) :
    M ≅[L] N := by
  obtain ⟨f⟩ := Cardinal.Categorical.nonempty_equiv_of_lift hcat M N hM hN
  exact StrongHomClass.elementarilyEquivalent f

/-- Cross-universe sentence-realization agreement at a categorical power: if $T$ is
$\kappa$-categorical and $M, N \models T$ are nonempty models in independent universes whose
lifted cardinalities match $\kappa$, then $M \models \varphi \iff N \models \varphi$ for every
$\mathcal{L}$-sentence $\varphi$. -/
theorem Cardinal.Categorical.realize_sentence_iff_of_lift {T : L.Theory}
    {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T) (M : Type w₁) (N : Type w₂)
    [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N]
    (hM : _root_.Cardinal.lift.{w} #M = _root_.Cardinal.lift.{w₁} κ)
    (hN : _root_.Cardinal.lift.{w} #N = _root_.Cardinal.lift.{w₂} κ) (φ : L.Sentence) :
    M ⊨ φ ↔ N ⊨ φ :=
  (Cardinal.Categorical.elementarilyEquivalent_of_lift hcat M N hM hN).realize_sentence φ

/-- **Łoś–Vaught Elementary Equivalence Criterion**: if $T$ is $\kappa$-categorical for an infinite
cardinal $\kappa \ge |\mathcal{L}|$ (after lifting), then any two infinite models $M, N \models T$
in arbitrary independent universes are elementarily equivalent ($M \equiv_{\mathcal{L}} N$). -/
theorem Cardinal.Categorical.elementarilyEquivalent_of_infinite
    {T : L.Theory} {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T)
    (h1 : ℵ₀ ≤ κ) (h2 : _root_.Cardinal.lift.{w} L.card ≤ _root_.Cardinal.lift.{max u v} κ)
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Infinite M] [Infinite N] :
    M ≅[L] N := by
  obtain ⟨M', hMM', hM'⟩ := exists_elementarilyEquivalent_card_eq L M κ h1 h2
  obtain ⟨N', hNN', hN'⟩ := exists_elementarilyEquivalent_card_eq L N κ h1 h2
  have hMM'_mod : (_root_.FirstOrder.Language.Theory.ModelType.of T M : Type w₁) ≅[L] M' := hMM'
  have hNN'_mod : (_root_.FirstOrder.Language.Theory.ModelType.of T N : Type w₂) ≅[L] N' := hNN'
  obtain ⟨f⟩ := hcat (hMM'_mod.toModel T) (hNN'_mod.toModel T) hM' hN'
  exact hMM'.trans ((StrongHomClass.elementarilyEquivalent f).trans hNN'.symm)

/-- If an $\mathcal{L}$-theory $T$ is $\kappa$-categorical for an infinite cardinal
$\kappa \ge |\mathcal{L}|$ (after lifting), then any two infinite models $M, N \models T$ in
arbitrary independent universes satisfy the same $\mathcal{L}$-sentences. -/
theorem Cardinal.Categorical.realize_sentence_iff_of_infinite
    {T : L.Theory} {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T)
    (h1 : ℵ₀ ≤ κ) (h2 : _root_.Cardinal.lift.{w} L.card ≤ _root_.Cardinal.lift.{max u v} κ)
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Infinite M] [Infinite N] (φ : L.Sentence) :
    M ⊨ φ ↔ N ⊨ φ :=
  (Cardinal.Categorical.elementarilyEquivalent_of_infinite hcat h1 h2 M N).realize_sentence φ

/-- If an $\mathcal{L}$-theory $T$ is $\kappa$-categorical for an infinite cardinal
$\kappa \ge |\mathcal{L}|$ (after lifting), then any two infinite models $M, N \models T$ in
arbitrary independent universes have equal complete theories
($\mathrm{Th}_{\mathcal{L}}(M) = \mathrm{Th}_{\mathcal{L}}(N)$). -/
theorem Cardinal.Categorical.completeTheory_eq_of_infinite
    {T : L.Theory} {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T)
    (h1 : ℵ₀ ≤ κ) (h2 : _root_.Cardinal.lift.{w} L.card ≤ _root_.Cardinal.lift.{max u v} κ)
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Infinite M] [Infinite N] :
    L.completeTheory M = L.completeTheory N :=
  Cardinal.Categorical.elementarilyEquivalent_of_infinite hcat h1 h2 M N

/-- Any two infinite models $M, N \models T$ in arbitrary independent universes of a totally
categorical theory $T$ are elementarily equivalent ($M \equiv_{\mathcal{L}} N$). -/
theorem FirstOrder.Language.Theory.IsTotallyCategorical.elementarilyEquivalent_of_infinite
    {T : L.Theory} [hT : FirstOrder.Language.Theory.IsTotallyCategorical T]
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Infinite M] [Infinite N] :
    M ≅[L] N := by
  refine Cardinal.Categorical.elementarilyEquivalent_of_infinite
    (hT.categorical (max ℵ₀ L.card) (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _) ?_ M N
  simp

/-- Any two infinite models $M, N \models T$ in arbitrary independent universes of a totally
categorical theory $T$ have equal complete theories
($\mathrm{Th}_{\mathcal{L}}(M) = \mathrm{Th}_{\mathcal{L}}(N)$). -/
theorem FirstOrder.Language.Theory.IsTotallyCategorical.completeTheory_eq_of_infinite
    {T : L.Theory} [FirstOrder.Language.Theory.IsTotallyCategorical T]
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Infinite M] [Infinite N] :
    L.completeTheory M = L.completeTheory N :=
  FirstOrder.Language.Theory.IsTotallyCategorical.elementarilyEquivalent_of_infinite
    (T := T) M N

/-- **Unbundled Łoś–Vaught Completeness Criterion**: if a satisfiable $\mathcal{L}$-theory $T$ has
no finite nonempty models and is $\kappa$-categorical for some infinite cardinal
$\kappa \ge |\mathcal{L}|$, then $T$ is complete. -/
theorem Cardinal.Categorical.isComplete_of_infinite_models
    {T : L.Theory} {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T)
    (h1 : ℵ₀ ≤ κ) (h2 : _root_.Cardinal.lift.{w} L.card ≤ _root_.Cardinal.lift.{max u v} κ)
    (hS : T.IsSatisfiable)
    (hT : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Infinite M) :
    T.IsComplete :=
  hcat.isComplete κ T h1 h2 hS fun M ↦ hT M

/-- **Łoś–Vaught Completeness Criterion from a Nonempty Model**: if $T$ admits a nonempty model
$M_0 \models T$ in any universe, every nonempty model of $T$ is infinite, and $T$ is
$\kappa$-categorical for some infinite cardinal $\kappa \ge |\mathcal{L}|$, then $T$ is
complete. -/
theorem Cardinal.Categorical.isComplete_of_model_of_infinite_models
    {T : L.Theory} {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T)
    (h1 : ℵ₀ ≤ κ) (h2 : _root_.Cardinal.lift.{w} L.card ≤ _root_.Cardinal.lift.{max u v} κ)
    (M₀ : Type w₁) [L.Structure M₀] [M₀ ⊨ T] [Nonempty M₀]
    (hT : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Infinite M) :
    T.IsComplete :=
  Cardinal.Categorical.isComplete_of_infinite_models hcat h1 h2
    (_root_.FirstOrder.Language.Theory.Model.isSatisfiable M₀) hT

/-- **Łoś–Vaught Completeness Criterion from an Infinite Model**: if $T$ admits an infinite model
$M_0 \models T$ in any universe, every nonempty model of $T$ is infinite, and $T$ is
$\kappa$-categorical for some infinite cardinal $\kappa \ge |\mathcal{L}|$, then $T$ is
complete. -/
theorem Cardinal.Categorical.isComplete_of_infinite_model_of_infinite_models
    {T : L.Theory} {κ : _root_.Cardinal.{w}} (hcat : κ.Categorical T)
    (h1 : ℵ₀ ≤ κ) (h2 : _root_.Cardinal.lift.{w} L.card ≤ _root_.Cardinal.lift.{max u v} κ)
    (M₀ : Type w₁) [L.Structure M₀] [M₀ ⊨ T] [Infinite M₀]
    (hT : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Infinite M) :
    T.IsComplete :=
  Cardinal.Categorical.isComplete_of_model_of_infinite_models hcat h1 h2 M₀ hT

/-- Every satisfiable totally categorical theory with no finite nonempty models is complete. -/
theorem FirstOrder.Language.Theory.IsTotallyCategorical.isComplete_of_infinite_models
    {T : L.Theory} [hcat : FirstOrder.Language.Theory.IsTotallyCategorical T]
    (hS : T.IsSatisfiable)
    (hT : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Infinite M) :
    T.IsComplete := by
  refine Cardinal.Categorical.isComplete_of_infinite_models
    (hcat.categorical (max ℵ₀ L.card) (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _) ?_ hS hT
  simp

/-- Every totally categorical theory admitting a nonempty model $M_0 \models T$ and having no
finite nonempty models is complete. -/
theorem FirstOrder.Language.Theory.IsTotallyCategorical.isComplete_of_model_of_infinite_models
    {T : L.Theory} [FirstOrder.Language.Theory.IsTotallyCategorical T]
    (M₀ : Type w₁) [L.Structure M₀] [M₀ ⊨ T] [Nonempty M₀]
    (hT : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Infinite M) :
    T.IsComplete :=
  FirstOrder.Language.Theory.IsTotallyCategorical.isComplete_of_infinite_models
    (_root_.FirstOrder.Language.Theory.Model.isSatisfiable M₀) hT

end LosVaughtCriterion

section FiniteRigidityAndObstructions

universe u v w w₁ w₂

variable {L : Language.{u, v}}

namespace FirstOrder.Language.ElementarilyEquivalent

section CardinalityAndRigidity

variable {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]

/-- Elementary equivalence preserves and reflects finiteness of $\mathcal{L}$-structures. -/
theorem finite_iff (h : M ≅[L] N) : Finite M ↔ Finite N := by
  rw [← not_infinite_iff_finite, ← not_infinite_iff_finite, h.infinite_iff]

/-- Elementarily equivalent $\mathcal{L}$-structures have equal natural cardinalities `Nat.card`
(exact on finite structures and both $0$ on infinite structures). -/
theorem natCard_eq (h : M ≅[L] N) : Nat.card M = Nat.card N := by
  rcases finite_or_infinite M with hM | hM
  · have hN : Finite N := (finite_iff h).mp hM
    apply le_antisymm
    · have hge : M ⊨ Sentence.cardGe L (Nat.card M) := by
        rw [Sentence.realize_cardGe, Nat.cast_card]
      have hgeN : (Nat.card M : _root_.Cardinal.{w₂}) ≤ #N :=
        (Sentence.realize_cardGe L (Nat.card M)).mp ((h.realize_sentence _).mp hge)
      rw [← Nat.cast_card (α := N), Nat.cast_le] at hgeN
      exact hgeN
    · have hge : N ⊨ Sentence.cardGe L (Nat.card N) := by
        rw [Sentence.realize_cardGe, Nat.cast_card]
      have hgeM : (Nat.card N : _root_.Cardinal.{w₁}) ≤ #M :=
        (Sentence.realize_cardGe L (Nat.card N)).mp ((h.realize_sentence _).mpr hge)
      rw [← Nat.cast_card (α := M), Nat.cast_le] at hgeM
      exact hgeM
  · have : Infinite N := h.infinite
    simp

/-- Elementarily equivalent $\mathcal{L}$-structures have equal extended natural cardinalities
`ENat.card` in $\mathbb{N} \cup \{\infty\}$ (`⊤` when infinite, finite size otherwise). -/
theorem enatCard_eq (h : M ≅[L] N) : ENat.card M = ENat.card N := by
  rcases finite_or_infinite M with hM | hM
  · have : Finite N := (finite_iff h).mp hM
    cases nonempty_fintype M
    cases nonempty_fintype N
    simp only [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, natCard_eq h]
  · have : Infinite N := h.infinite
    simp

/-- Elementarily equivalent finite $\mathcal{L}$-structures have equal lifted cardinalities. -/
theorem lift_card_eq_of_finite [Finite M] (h : M ≅[L] N) :
    _root_.Cardinal.lift.{w₂} #M = _root_.Cardinal.lift.{w₁} #N := by
  have : Finite N := (finite_iff h).mp ‹_›
  rw [← Nat.cast_card (α := M), ← Nat.cast_card (α := N), natCard_eq h,
    _root_.Cardinal.lift_natCast, _root_.Cardinal.lift_natCast]

private noncomputable def distinctTupleFormula (L : Language.{u, v}) (n : ℕ) :
    L.BoundedFormula Empty n :=
  BoundedFormula.iInf fun ij : { p : Fin n × Fin n // p.1 ≠ p.2 } ↦
    ∼((&ij.val.1).bdEqual &ij.val.2)

private lemma realize_distinctTupleFormula {n : ℕ} {A : Type*} [L.Structure A]
    {v : Empty → A} {xs : Fin n → A} :
    (distinctTupleFormula L n).Realize v xs ↔ Function.Injective xs := by
  simp only [distinctTupleFormula, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Subtype.forall, Prod.forall]
  refine ⟨fun h i j hxeq ↦ ?_, fun hinj i j hij hxeq ↦ hij (hinj hxeq)⟩
  by_contra hij
  exact h i j hij hxeq

private lemma exists_witnessFormula_of_not_iso {n : ℕ} (eM : Fin n ≃ M) (e : M ≃ N)
    (hne : ¬ ((∀ {k : ℕ} (f : L.Functions k) (x : Fin k → M),
        e (Structure.funMap f x) = Structure.funMap f (e ∘ x)) ∧
      (∀ {k : ℕ} (r : L.Relations k) (x : Fin k → M),
        Structure.RelMap r (e ∘ x) ↔ Structure.RelMap r x))) :
    ∃ ψ : L.BoundedFormula Empty n,
      ψ.Realize default eM ∧ ¬ ψ.Realize default (e ∘ eM) := by
  push Not at hne
  by_cases hfun : ∀ {k : ℕ} (f : L.Functions k) (x : Fin k → M),
      e (Structure.funMap f x) = Structure.funMap f (e ∘ x)
  · obtain ⟨k, r, x, hrel⟩ := hne hfun
    let idx : Fin k → Fin n := eM.symm ∘ x
    let atom : L.BoundedFormula Empty n :=
      Relations.boundedFormula r fun t ↦ &(idx t)
    have hM_atom : atom.Realize default eM ↔ Structure.RelMap r x := by
      simp only [atom, Relations.boundedFormula, Function.comp_apply]
      exact Eq.to_iff (congrArg (Structure.RelMap r) (funext fun t ↦ eM.apply_symm_apply (x t)))
    have hN_atom : atom.Realize default (e ∘ eM) ↔ Structure.RelMap r (e ∘ x) := by
      simp only [atom, Relations.boundedFormula, Function.comp_apply]
      exact Eq.to_iff (congrArg (Structure.RelMap r)
        (funext fun t ↦ congrArg e (eM.apply_symm_apply (x t))))
    rcases hrel with ⟨hNx, hMx⟩ | ⟨hNx, hMx⟩
    · exact ⟨∼atom, BoundedFormula.realize_not.mpr (hM_atom.not.mpr hMx),
        by rw [BoundedFormula.realize_not, not_not]; exact hN_atom.mpr hNx⟩
    · exact ⟨atom, hM_atom.mpr hMx, hN_atom.not.mpr hNx⟩
  · push Not at hfun
    obtain ⟨k, f, x, hf⟩ := hfun
    let idx : Fin k → Fin n := eM.symm ∘ x
    let j : Fin n := eM.symm (Structure.funMap f x)
    let ψ : L.BoundedFormula Empty n :=
      (&j).bdEqual (Term.func f fun t ↦ &(idx t))
    refine ⟨ψ, ?_, ?_⟩
    · simp only [ψ, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
        Term.realize_func, j, idx, Function.comp_apply, _root_.Equiv.apply_symm_apply]
    · simp only [ψ, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
        Term.realize_func, j, idx, Function.comp_apply, _root_.Equiv.apply_symm_apply]
      exact hf

/-- **Finite-Structure Isomorphism Rigidity**: over any first-order language $\mathcal{L}$ (without
any cardinality restriction on $\mathcal{L}$), if $M$ and $N$ are elementarily equivalent
$\mathcal{L}$-structures and $M$ is finite, then there exists a first-order
$\mathcal{L}$-isomorphism $M \simeq_{\mathcal{L}} N$. -/
theorem nonempty_equiv_of_finite [Finite M] (h : M ≅[L] N) : Nonempty (M ≃[L] N) := by
  classical
  by_contra hno
  have : Finite N := (finite_iff h).mp ‹_›
  cases nonempty_fintype M
  cases nonempty_fintype N
  let n := Fintype.card M
  have hcardN : Fintype.card N = n := by
    rw [Fintype.card_eq_nat_card, ← natCard_eq h, ← Fintype.card_eq_nat_card]
  let eM : Fin n ≃ M := (Fintype.equivFin M).symm
  have hnot_iso : ∀ e : M ≃ N,
      ∃ ψ : L.BoundedFormula Empty n,
        ψ.Realize default eM ∧ ¬ ψ.Realize default (e ∘ eM) := by
    intro e
    apply exists_witnessFormula_of_not_iso eM e
    rintro ⟨hfun, hrel⟩
    exact hno ⟨{ toEquiv := e, map_fun' := hfun, map_rel' := hrel }⟩
  choose ψ hψM hψN using hnot_iso
  let θ : L.Sentence :=
    (distinctTupleFormula L n ⊓ BoundedFormula.iInf ψ).exs
  have hθM : M ⊨ θ := by
    rw [Sentence.Realize, BoundedFormula.realize_exs]
    refine ⟨eM, ?_⟩
    rw [BoundedFormula.realize_inf, realize_distinctTupleFormula, BoundedFormula.realize_iInf]
    exact ⟨eM.injective, hψM⟩
  have hθN : N ⊨ θ := (h.realize_sentence θ).mp hθM
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hθN
  obtain ⟨v, hv⟩ := hθN
  rw [BoundedFormula.realize_inf, realize_distinctTupleFormula, BoundedFormula.realize_iInf] at hv
  obtain ⟨hvinj, hvψ⟩ := hv
  have hv_bij : Function.Bijective v := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, hcardN]
    exact ⟨hvinj, rfl⟩
  let e : M ≃ N := eM.symm.trans (Equiv.ofBijective v hv_bij)
  have he : e ∘ eM = v := by ext i; simp [e]
  exact hψN e (he ▸ hvψ e)

end CardinalityAndRigidity

end FirstOrder.Language.ElementarilyEquivalent

namespace FirstOrder.Language.Theory

/-- Every complete first-order theory $T$ is $\kappa$-categorical for every finite cardinal
$\kappa < \aleph_0$. -/
theorem IsComplete.categorical_of_lt_aleph0 {T : L.Theory} (hT : T.IsComplete)
    {κ : _root_.Cardinal.{w}} (hκ : κ < ℵ₀) :
    κ.Categorical T := by
  intro M N hM _
  have : Finite M := mk_lt_aleph0_iff.mp (hM.trans_lt hκ)
  exact ElementarilyEquivalent.nonempty_equiv_of_finite (hT.models_elementarily_equivalent M N)

/-- Every complete first-order theory $T$ has isomorphism spectrum $I(T, \kappa) \le 1$ at every
finite cardinal $\kappa < \aleph_0$. -/
theorem IsComplete.isomorphismSpectrum_le_one_of_lt_aleph0 {T : L.Theory} (hT : T.IsComplete)
    {κ : _root_.Cardinal.{w}} (hκ : κ < ℵ₀) :
    isomorphismSpectrum T κ ≤ 1 :=
  Cardinal.categorical_iff_isomorphismSpectrum_le_one.mp
    (IsComplete.categorical_of_lt_aleph0 hT hκ)

/-- If an $\mathcal{L}$-theory $T$ admits both a finite nonempty model $M \models T$ and an
infinite model $N \models T$ (in arbitrary universes), then $T$ is not complete. -/
theorem not_isComplete_of_finite_of_infinite {T : L.Theory}
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Finite M] [Nonempty M] [Infinite N] :
    ¬ T.IsComplete := by
  intro hcomp
  have hfinN : Finite N :=
    (ElementarilyEquivalent.finite_iff (hcomp.models_elementarily_equivalent M N)).mp ‹Finite M›
  exact not_infinite_iff_finite.mpr hfinN ‹Infinite N›

/-- If an $\mathcal{L}$-theory $T$ admits two nonempty models $M, N \models T$ (in arbitrary
universes) with distinct extended natural cardinalities (`ENat.card M ≠ ENat.card N`, covering both
finite-versus-infinite pairs and finite models of distinct sizes), then $T$ is not complete. -/
theorem not_isComplete_of_enatCard_ne {T : L.Theory}
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N]
    (hne : ENat.card M ≠ ENat.card N) :
    ¬ T.IsComplete := fun hcomp ↦
  hne (ElementarilyEquivalent.enatCard_eq (hcomp.models_elementarily_equivalent M N))

/-- If an $\mathcal{L}$-theory $T$ admits a finite nonempty model $M \models T$ and another
nonempty model $N \models T$ (in arbitrary universes) whose lifted cardinalities differ, then $T$
is not complete. -/
theorem not_isComplete_of_finite_of_lift_card_ne {T : L.Theory}
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Finite M] [Nonempty M] [Nonempty N]
    (hne : _root_.Cardinal.lift.{w₂} #M ≠ _root_.Cardinal.lift.{w₁} #N) :
    ¬ T.IsComplete := fun hcomp ↦
  hne (ElementarilyEquivalent.lift_card_eq_of_finite (hcomp.models_elementarily_equivalent M N))

/-- Sharpness witness for the no-finite-models hypothesis in the Łoś–Vaught completeness criterion:
over `FirstOrder.Language.empty`, the empty theory `∅` is satisfiable and $\kappa$-categorical for
every cardinal $\kappa$ (hence totally categorical), yet is not complete because it admits both
finite nonempty models (such as `Fin 2`) and infinite models (such as `ℕ`). -/
theorem not_isComplete_empty_empty : ¬ (∅ : Language.empty.Theory).IsComplete := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  exact not_isComplete_of_finite_of_infinite (Fin 2) ℕ

end FirstOrder.Language.Theory

end FiniteRigidityAndObstructions

section CanonicalInstantiations

universe w₁ w₂

section EmptyLanguage

/-- Over `FirstOrder.Language.empty`, any two infinite structures $M$ and $N$ in arbitrary
independent universes are elementarily equivalent ($M \equiv_{\mathcal{L}_{\emptyset}} N$). -/
theorem FirstOrder.Language.elementarilyEquivalent_empty_of_infinite
    (M : Type w₁) (N : Type w₂) [Language.empty.Structure M] [Language.empty.Structure N]
    [Infinite M] [Infinite N] :
    M ≅[Language.empty] N := by
  have : M ⊨ Language.empty.infiniteTheory := inferInstance
  have : N ⊨ Language.empty.infiniteTheory := inferInstance
  exact FirstOrder.Language.Theory.IsTotallyCategorical.elementarilyEquivalent_of_infinite
    (T := Language.empty.infiniteTheory) M N

/-- Over `FirstOrder.Language.empty`, any two infinite structures $M$ and $N$ in arbitrary
independent universes have equal complete first-order theories
($\mathrm{Th}_{\mathcal{L}_{\emptyset}}(M) = \mathrm{Th}_{\mathcal{L}_{\emptyset}}(N)$). -/
theorem FirstOrder.Language.completeTheory_empty_eq_of_infinite
    (M : Type w₁) (N : Type w₂) [Language.empty.Structure M] [Language.empty.Structure N]
    [Infinite M] [Infinite N] :
    Language.empty.completeTheory M = Language.empty.completeTheory N :=
  FirstOrder.Language.elementarilyEquivalent_empty_of_infinite M N

attribute [local instance] _root_.FirstOrder.Language.emptyStructure

/-- Concrete instantiation on $\mathbb{N}$ and $\mathbb{Z}$: equipped with
`FirstOrder.Language.emptyStructure`, $\mathbb{N} \equiv_{\mathcal{L}_{\emptyset}} \mathbb{Z}$. -/
theorem FirstOrder.Language.elementarilyEquivalent_empty_nat_int :
    ℕ ≅[Language.empty] ℤ :=
  FirstOrder.Language.elementarilyEquivalent_empty_of_infinite ℕ ℤ

/-- Concrete instantiation on $\mathbb{N}$ and $\mathbb{Z}$: equipped with
`FirstOrder.Language.emptyStructure`,
$\mathrm{Th}_{\mathcal{L}_{\emptyset}}(\mathbb{N}) =
\mathrm{Th}_{\mathcal{L}_{\emptyset}}(\mathbb{Z})$. -/
theorem FirstOrder.Language.completeTheory_empty_nat_eq_int :
    Language.empty.completeTheory ℕ = Language.empty.completeTheory ℤ :=
  FirstOrder.Language.completeTheory_empty_eq_of_infinite ℕ ℤ

end EmptyLanguage

section DenseLinearOrders

/-- Any two nonempty models $M, N \models \mathrm{DLO}$ of `FirstOrder.Language.order.dlo` in
arbitrary independent universes are elementarily equivalent over `FirstOrder.Language.order`. -/
theorem FirstOrder.Language.elementarilyEquivalent_dlo
    (M : Type w₁) (N : Type w₂) [Language.order.Structure M] [Language.order.Structure N]
    [M ⊨ Language.order.dlo] [N ⊨ Language.order.dlo] [Nonempty M] [Nonempty N] :
    M ≅[Language.order] N :=
  Cardinal.Categorical.elementarilyEquivalent_of_infinite Language.aleph0_categorical_dlo.{0}
    le_rfl (by simp [_root_.Cardinal.one_le_aleph0]) M N

/-- Any two nonempty models $M, N \models \mathrm{DLO}$ of `FirstOrder.Language.order.dlo` in
arbitrary independent universes have equal complete theories over `FirstOrder.Language.order`. -/
theorem FirstOrder.Language.completeTheory_dlo_eq
    (M : Type w₁) (N : Type w₂) [Language.order.Structure M] [Language.order.Structure N]
    [M ⊨ Language.order.dlo] [N ⊨ Language.order.dlo] [Nonempty M] [Nonempty N] :
    Language.order.completeTheory M = Language.order.completeTheory N :=
  FirstOrder.Language.elementarilyEquivalent_dlo M N

/-- Any two nonempty densely ordered linear orders without top or bottom elements (in arbitrary
independent universes) equipped with compatible `FirstOrder.Language.order`-structures are
elementarily equivalent. -/
theorem FirstOrder.Language.elementarilyEquivalent_order_of_denselyOrdered
    (M : Type w₁) (N : Type w₂) [LinearOrder M] [LinearOrder N]
    [DenselyOrdered M] [NoTopOrder M] [NoBotOrder M] [Nonempty M]
    [DenselyOrdered N] [NoTopOrder N] [NoBotOrder N] [Nonempty N]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    [Language.order.Structure N] [Language.order.OrderedStructure N] :
    M ≅[Language.order] N :=
  FirstOrder.Language.elementarilyEquivalent_dlo M N

attribute [local instance] _root_.FirstOrder.Language.orderStructure

private lemma orderedStructure_of_orderStructure (α : Type*) [LE α] :
    Language.order.OrderedStructure α :=
  ⟨fun _ ↦ Iff.rfl⟩

/-- Concrete instantiation on $\mathbb{Q}$ and $\mathbb{R}$: equipped with their canonical order
structures `FirstOrder.Language.orderStructure`, $\mathbb{Q}$ and $\mathbb{R}$ are elementarily
equivalent over `FirstOrder.Language.order` (despite having distinct cardinalities). -/
theorem FirstOrder.Language.elementarilyEquivalent_order_rat_real :
    ℚ ≅[Language.order] ℝ := by
  have := orderedStructure_of_orderStructure ℚ
  have := orderedStructure_of_orderStructure ℝ
  exact FirstOrder.Language.elementarilyEquivalent_order_of_denselyOrdered ℚ ℝ

/-- Concrete instantiation on $\mathbb{Q}$ and $\mathbb{R}$: equipped with
`FirstOrder.Language.orderStructure`, $\mathbb{Q}$ and $\mathbb{R}$ have equal complete theories
over `FirstOrder.Language.order`. -/
theorem FirstOrder.Language.completeTheory_order_rat_eq_real :
    Language.order.completeTheory ℚ = Language.order.completeTheory ℝ :=
  FirstOrder.Language.elementarilyEquivalent_order_rat_real

end DenseLinearOrders

section AlgebraicallyClosedFields

open _root_.FirstOrder.Field _root_.FirstOrder.Ring

/-- For any $p \in \mathbb{N}$, any two models $K, F \models \mathrm{ACF}_p$ of
`FirstOrder.Language.Theory.ACF p` in arbitrary independent universes are elementarily equivalent
over `FirstOrder.Language.ring`. -/
theorem FirstOrder.Field.elementarilyEquivalent_ACF (p : ℕ)
    (K : Type w₁) (F : Type w₂) [Language.ring.Structure K] [Language.ring.Structure F]
    [K ⊨ _root_.FirstOrder.Language.Theory.ACF p]
    [F ⊨ _root_.FirstOrder.Language.Theory.ACF p] :
    K ≅[Language.ring] F := by
  let _ : _root_.Field K := fieldOfModelACF p K
  have := modelField_of_modelACF p K
  let _ := compatibleRingOfModelField K
  have : IsAlgClosed K := isAlgClosed_of_model_ACF p K
  let _ : _root_.Field F := fieldOfModelACF p F
  have := modelField_of_modelACF p F
  let _ := compatibleRingOfModelField F
  have : IsAlgClosed F := isAlgClosed_of_model_ACF p F
  refine Cardinal.Categorical.elementarilyEquivalent_of_infinite
    (ACF_categorical.{0} (p := p) (Order.succ ℵ₀) (Order.lt_succ ℵ₀))
    (Order.le_succ ℵ₀) ?_ K F
  simp only [card_ring, _root_.Cardinal.lift_id']
  exact (mk_lt_aleph0 _).le.trans (Order.le_succ ℵ₀)

/-- For any $p \in \mathbb{N}$, any two models $K, F \models \mathrm{ACF}_p$ of
`FirstOrder.Language.Theory.ACF p` in arbitrary independent universes have equal complete theories
over `FirstOrder.Language.ring`. -/
theorem FirstOrder.Field.completeTheory_ACF_eq (p : ℕ)
    (K : Type w₁) (F : Type w₂) [Language.ring.Structure K] [Language.ring.Structure F]
    [K ⊨ _root_.FirstOrder.Language.Theory.ACF p]
    [F ⊨ _root_.FirstOrder.Language.Theory.ACF p] :
    Language.ring.completeTheory K = Language.ring.completeTheory F :=
  FirstOrder.Field.elementarilyEquivalent_ACF p K F

/-- Any two algebraically closed fields $K$ and $F$ of the same characteristic $p \in \mathbb{N}$
(in arbitrary independent universes) equipped with compatible `FirstOrder.Language.ring`-structures
are elementarily equivalent over `FirstOrder.Language.ring`. -/
theorem FirstOrder.Field.elementarilyEquivalent_ring_of_isAlgClosed (p : ℕ)
    (K : Type w₁) (F : Type w₂) [_root_.Field K] [_root_.Field F]
    [CharP K p] [CharP F p] [IsAlgClosed K] [IsAlgClosed F]
    [CompatibleRing K] [CompatibleRing F] :
    K ≅[Language.ring] F :=
  FirstOrder.Field.elementarilyEquivalent_ACF p K F

end AlgebraicallyClosedFields

end CanonicalInstantiations

end PaperLib
