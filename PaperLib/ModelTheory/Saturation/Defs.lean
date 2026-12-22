module

public import PaperLib.ModelTheory.Saturation.TupleEquivalence

import Mathlib.ModelTheory.Skolem

/-!
# Saturation, Strong Elementary Homogeneity, and Parameter Definability

This module formalizes the foundational definitions and basic characterization lemmas for
saturation, homogeneity, parameter definability of elements, and equality of complete types over
parameter subsets in first-order model theory:
- $\lambda$-saturated (`FirstOrder.Language.IsLambdaSaturated`) and saturated
  (`FirstOrder.Language.IsSaturated`) first-order structures, monotonicity, isomorphism invariance,
  saturation of finite structures, and non-saturation of infinite structures when all elements are
  named by constants (`FirstOrder.Language.not_isSaturated_constantsOn_of_infinite`).
- Strong elementary $\lambda$-homogeneity (`FirstOrder.Language.IsStronglyElementarilyHomogeneous`)
  and $\lambda$-homogeneity (`FirstOrder.Language.IsLambdaHomogeneous`), monotonicity, isomorphism
  invariance, and the implication from $\lambda$-homogeneity to strong elementary
  $\lambda$-homogeneity.
- Parameter definability of elements (`FirstOrder.Language.IsDefinableElementOver`), its equivalence
  with unary set definability of singletons (`Set.Definable₁`), and equality of complete types over
  parameter sets (`FirstOrder.Language.SameTypeOver`, `FirstOrder.Language.sameTypeOverSetoid`).

## Main declarations

- `FirstOrder.Language.IsLambdaSaturated`, `FirstOrder.Language.IsSaturated`:
  $\lambda$-saturated and saturated ($\#M$-saturated) first-order structures.
- `FirstOrder.Language.IsLambdaSaturated.of_finite`,
  `FirstOrder.Language.IsSaturated.isLambdaSaturated_aleph0`,
  `FirstOrder.Language.not_isSaturated_constantsOn_of_infinite`: $\lambda$-saturation of finite
  structures, $\aleph_0$-saturation of saturated structures, and non-saturation of infinite
  structures over `FirstOrder.Language.constantsOn`.
- `FirstOrder.Language.IsStronglyElementarilyHomogeneous`,
  `FirstOrder.Language.IsLambdaHomogeneous`: strong elementary $\lambda$-homogeneity and
  $\lambda$-homogeneity of first-order structures.
- `FirstOrder.Language.IsDefinableElementOver`,
  `FirstOrder.Language.isDefinableElementOver_iff_definable₁_singleton`: parameter definability of
  an element $a \in M$ over $X \subseteq M$ and its equivalence with `Set.Definable₁` on $\{a\}$.
- `FirstOrder.Language.SameTypeOver`, `FirstOrder.Language.sameTypeOverSetoid`: equality of complete
  types over $X \subseteq M$ and the induced setoid on $M$.

## References

* Sergey V. Sudoplatov, *Variations of rigidity*, arXiv:2307.13228 (2023) (source licensed under
  CC0 1.0).
-/

@[expose] public section

section SaturationHomogeneity

open Cardinal

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/- `M`, `N`, `I`, and `lam` share universe `w` because quantifying over elementary extensions
`N : Type w` and index types `I : Type w` inside a `Prop` requires fixing their universe level, and
`#I < lam` compares cardinals in `Cardinal.{w}`. -/
variable (L M) in
/-- An $L$-structure $M$ is $\lambda$-saturated (`FirstOrder.Language.IsLambdaSaturated`) if for
every elementary extension $e : M \hookrightarrow_e N$ (with $N$ in the same universe $w$), every
index type $I$ in universe $w$ with $\#I < \lambda$, every tuple $a : I \to M$, and every $b \in N$,
there exists $c \in M$ such that $(M, a, c) \equiv (N, e \circ a, b)$. -/
def IsLambdaSaturated (lam : Cardinal.{w}) : Prop :=
  ∀ ⦃N : Type w⦄ [L.Structure N] (e : M ↪ₑ[L] N) {I : Type w}, #I < lam →
    ∀ (a : I → M) (b : N),
      ∃ c : M, L.ElementarilyEquivalentOnTuples
        (Sum.elim a (fun _ : Unit ↦ c))
        (Sum.elim (e ∘ a) (fun _ : Unit ↦ b))

/-- Definitional equality for `FirstOrder.Language.IsLambdaSaturated`. -/
lemma isLambdaSaturated_def (lam : Cardinal.{w}) :
    L.IsLambdaSaturated M lam =
      (∀ ⦃N : Type w⦄ [L.Structure N] (e : M ↪ₑ[L] N) {I : Type w}, #I < lam →
        ∀ (a : I → M) (b : N),
          ∃ c : M, L.ElementarilyEquivalentOnTuples
            (Sum.elim a (fun _ : Unit ↦ c))
            (Sum.elim (e ∘ a) (fun _ : Unit ↦ b))) :=
  rfl

/-- Unfolding lemma for `FirstOrder.Language.IsLambdaSaturated`. -/
@[grind =]
theorem isLambdaSaturated_iff {lam : Cardinal.{w}} :
    L.IsLambdaSaturated M lam ↔
      ∀ ⦃N : Type w⦄ [L.Structure N] (e : M ↪ₑ[L] N) {I : Type w}, #I < lam →
        ∀ (a : I → M) (b : N),
          ∃ c : M, L.ElementarilyEquivalentOnTuples
            (Sum.elim a (fun _ : Unit ↦ c))
            (Sum.elim (e ∘ a) (fun _ : Unit ↦ b)) :=
  Iff.rfl

variable (L M) in
/-- An $L$-structure $M$ is saturated (`FirstOrder.Language.IsSaturated`) if it is
$\#M$-saturated. -/
def IsSaturated : Prop :=
  L.IsLambdaSaturated M (#M)

/-- Definitional equality for `FirstOrder.Language.IsSaturated`. -/
lemma isSaturated_def :
    L.IsSaturated M = L.IsLambdaSaturated M (#M) :=
  rfl

/-- Unfolding lemma for `FirstOrder.Language.IsSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff :
    L.IsSaturated M ↔ L.IsLambdaSaturated M (#M) :=
  Iff.rfl

/-- Monotonicity of $\lambda$-saturation in the cardinal bound $\lambda$. -/
theorem IsLambdaSaturated.mono {lam₁ lam₂ : Cardinal.{w}} (h : L.IsLambdaSaturated M lam₂)
    (hle : lam₁ ≤ lam₂) : L.IsLambdaSaturated M lam₁ :=
  fun _ _ e _ hI a b ↦ h e (lt_of_lt_of_le hI hle) a b

/- `M` and `P` share universe `w` because `IsLambdaSaturated` quantifies over index types and
elementary extensions in the carrier universe `w` paired with `lam : Cardinal.{w}`. -/
/-- Isomorphism invariance of `FirstOrder.Language.IsLambdaSaturated`: if $M \simeq_L P$, then $M$
is $\lambda$-saturated if and only if $P$ is $\lambda$-saturated. -/
theorem Equiv.isLambdaSaturated_iff {P : Type w} [L.Structure P]
    (e : M ≃[L] P) {lam : Cardinal.{w}} :
    L.IsLambdaSaturated M lam ↔ L.IsLambdaSaturated P lam := by
  have aux : ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂] (f : M₁ ≃[L] M₂),
      L.IsLambdaSaturated M₁ lam → L.IsLambdaSaturated M₂ lam := by
    intro M₁ M₂ _ _ f hsat Q _ g I hI a b
    obtain ⟨c, hc⟩ := hsat (g.comp f.toElementaryEmbedding) hI (f.symm ∘ a) b
    refine ⟨f c, ?_⟩
    have h1 : Sum.elim a (fun _ : Unit ↦ f c) =
        f.toElementaryEmbedding ∘ Sum.elim (f.symm ∘ a) (fun _ : Unit ↦ c) := by
      ext (i | _) <;> simp
    have h2 : Sum.elim (g ∘ a) (fun _ : Unit ↦ b) =
        Sum.elim ((g.comp f.toElementaryEmbedding) ∘ (f.symm ∘ a)) (fun _ : Unit ↦ b) := by
      ext (i | _) <;> simp
    rw [h1, h2]
    exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding f.toElementaryEmbedding _).trans hc
  exact ⟨aux e, aux e.symm⟩

/- `M` and `P` share universe `w` because `IsSaturated` is defined via `IsLambdaSaturated` at
cardinal `#M : Cardinal.{w}`. -/
/-- Isomorphism invariance of `FirstOrder.Language.IsSaturated`: if $M \simeq_L P$, then $M$ is
saturated if and only if $P$ is saturated. -/
theorem Equiv.isSaturated_iff {P : Type w} [L.Structure P] (e : M ≃[L] P) :
    L.IsSaturated M ↔ L.IsSaturated P := by
  rw [Language.isSaturated_iff, Language.isSaturated_iff, Cardinal.mk_congr e.toEquiv]
  exact e.isLambdaSaturated_iff

/-- Every finite $L$-structure is $\lambda$-saturated for every cardinal $\lambda$. -/
theorem IsLambdaSaturated.of_finite [Finite M] (lam : Cardinal.{w}) :
    L.IsLambdaSaturated M lam := by
  intro N _ e I _ a b
  obtain ⟨c, rfl⟩ := e.surjective_of_finite b
  refine ⟨c, ?_⟩
  have h_eq : Sum.elim (e ∘ a) (fun _ : Unit ↦ e c) = e ∘ Sum.elim a (fun _ : Unit ↦ c) := by
    ext (i | _) <;> rfl
  rw [h_eq]
  exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding e _).symm

/-- Every saturated $L$-structure is $\aleph_0$-saturated (whether $M$ is finite or infinite). -/
theorem IsSaturated.isLambdaSaturated_aleph0 (h : L.IsSaturated M) :
    L.IsLambdaSaturated M ℵ₀ := by
  rcases finite_or_infinite M with hfin | hinf
  · exact IsLambdaSaturated.of_finite ℵ₀
  · exact h.mono (Cardinal.aleph0_le_mk M)

/- `M`, `I`, and `lam` share universe `w` because quantifying over index types `I : Type w` inside
a `Prop` requires a fixed universe level and `#I < lam` compares cardinals in `Cardinal.{w}`. -/
variable (L M) in
/-- An $L$-structure $M$ is *strongly elementarily $\lambda$-homogeneous*
(`FirstOrder.Language.IsStronglyElementarilyHomogeneous`) if for every index type $I$ in universe
$w$ with $\#I < \lambda$ and all tuples $a, b : I \to M$ satisfying $(M, a) \equiv (M, b)$, there
exists an $L$-automorphism $\sigma \in \mathrm{Aut}_L(M)$ such that $\sigma \circ a = b$. -/
def IsStronglyElementarilyHomogeneous (lam : Cardinal.{w}) : Prop :=
  ∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M,
    L.ElementarilyEquivalentOnTuples a b →
    ∃ σ : M ≃[L] M, σ ∘ a = b

/-- Definitional equality for `FirstOrder.Language.IsStronglyElementarilyHomogeneous`. -/
lemma isStronglyElementarilyHomogeneous_def (lam : Cardinal.{w}) :
    L.IsStronglyElementarilyHomogeneous M lam =
      (∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M,
        L.ElementarilyEquivalentOnTuples a b →
        ∃ σ : M ≃[L] M, σ ∘ a = b) :=
  rfl

/-- Unfolding lemma for `FirstOrder.Language.IsStronglyElementarilyHomogeneous`. -/
@[grind =]
theorem isStronglyElementarilyHomogeneous_iff {lam : Cardinal.{w}} :
    L.IsStronglyElementarilyHomogeneous M lam ↔
      ∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M,
        L.ElementarilyEquivalentOnTuples a b →
        ∃ σ : M ≃[L] M, σ ∘ a = b :=
  Iff.rfl

/-- Monotonicity of `FirstOrder.Language.IsStronglyElementarilyHomogeneous` in the cardinal bound
$\lambda$. -/
theorem IsStronglyElementarilyHomogeneous.mono {lam₁ lam₂ : Cardinal.{w}}
    (h : L.IsStronglyElementarilyHomogeneous M lam₂) (hle : lam₁ ≤ lam₂) :
    L.IsStronglyElementarilyHomogeneous M lam₁ :=
  fun _ hI a b hab ↦ h (lt_of_lt_of_le hI hle) a b hab

private lemma forall_exists_aut_iff_of_equiv {P : Type w} [L.Structure P]
    (e : M ≃[L] P) {lam : Cardinal.{w}}
    (R : ∀ {Q : Type w} [L.Structure Q] {I : Type w}, (I → Q) → (I → Q) → Prop)
    (hR : ∀ {M₁ M₂ I : Type w} [L.Structure M₁] [L.Structure M₂] {a b : I → M₂}
      (f : M₁ ≃[L] M₂), R a b → R (f.symm ∘ a) (f.symm ∘ b)) :
    (∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M, R a b → ∃ σ : M ≃[L] M, σ ∘ a = b) ↔
      (∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → P, R a b → ∃ σ : P ≃[L] P, σ ∘ a = b) := by
  have aux : ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂] (f : M₁ ≃[L] M₂),
      (∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M₁, R a b → ∃ σ : M₁ ≃[L] M₁, σ ∘ a = b) →
        ∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M₂, R a b → ∃ σ : M₂ ≃[L] M₂, σ ∘ a = b := by
    intro M₁ M₂ _ _ f hhom I hI a b hab
    obtain ⟨σ, hσ⟩ := hhom hI (f.symm ∘ a) (f.symm ∘ b) (hR f hab)
    refine ⟨(f.comp σ).comp f.symm, funext fun i ↦ ?_⟩
    simpa using congr_arg f (congr_fun hσ i)
  exact ⟨aux e, aux e.symm⟩

/- `M` and `P` share universe `w` because `IsStronglyElementarilyHomogeneous` quantifies over index
types in `Type w` paired with `lam : Cardinal.{w}`. -/
/-- Isomorphism invariance of `FirstOrder.Language.IsStronglyElementarilyHomogeneous`: if
$M \simeq_L P$, then $M$ is strongly elementarily $\lambda$-homogeneous if and only if $P$ is
strongly elementarily $\lambda$-homogeneous. -/
theorem Equiv.isStronglyElementarilyHomogeneous_iff {P : Type w} [L.Structure P]
    (e : M ≃[L] P) {lam : Cardinal.{w}} :
    L.IsStronglyElementarilyHomogeneous M lam ↔ L.IsStronglyElementarilyHomogeneous P lam :=
  forall_exists_aut_iff_of_equiv e (fun a b ↦ L.ElementarilyEquivalentOnTuples a b)
    fun f hab ↦ (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
      f.symm.toElementaryEmbedding _).trans
      (hab.trans (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
        f.symm.toElementaryEmbedding _).symm)

/- `M`, `I`, and `lam` share universe `w` because quantifying over index types `I : Type w` inside
a `Prop` requires a fixed universe level and `#I < lam` compares cardinals in `Cardinal.{w}`. -/
variable (L M) in
/-- An $L$-structure $M$ is *$\lambda$-homogeneous* (`FirstOrder.Language.IsLambdaHomogeneous`) if
for every index type $I$ in universe $w$ with $\#I < \lambda$ and all tuples $a, b : I \to M$
satisfying $(M, a) \equiv_0 (M, b)$, there exists an $L$-automorphism $\sigma \in \mathrm{Aut}_L(M)$
such that $\sigma \circ a = b$. -/
def IsLambdaHomogeneous (lam : Cardinal.{w}) : Prop :=
  ∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M,
    L.QFEquivalentOnTuples a b →
    ∃ σ : M ≃[L] M, σ ∘ a = b

/-- Definitional equality for `FirstOrder.Language.IsLambdaHomogeneous`. -/
lemma isLambdaHomogeneous_def (lam : Cardinal.{w}) :
    L.IsLambdaHomogeneous M lam =
      (∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M,
        L.QFEquivalentOnTuples a b →
        ∃ σ : M ≃[L] M, σ ∘ a = b) :=
  rfl

/-- Unfolding lemma for `FirstOrder.Language.IsLambdaHomogeneous`. -/
@[grind =]
theorem isLambdaHomogeneous_iff {lam : Cardinal.{w}} :
    L.IsLambdaHomogeneous M lam ↔
      ∀ ⦃I : Type w⦄, #I < lam → ∀ a b : I → M,
        L.QFEquivalentOnTuples a b →
        ∃ σ : M ≃[L] M, σ ∘ a = b :=
  Iff.rfl

/-- Monotonicity of `FirstOrder.Language.IsLambdaHomogeneous` in the cardinal bound $\lambda$. -/
theorem IsLambdaHomogeneous.mono {lam₁ lam₂ : Cardinal.{w}}
    (h : L.IsLambdaHomogeneous M lam₂) (hle : lam₁ ≤ lam₂) :
    L.IsLambdaHomogeneous M lam₁ :=
  fun _ hI a b hab ↦ h (lt_of_lt_of_le hI hle) a b hab

/- `M` and `P` share universe `w` because `IsLambdaHomogeneous` quantifies over index types in
`Type w` paired with `lam : Cardinal.{w}`. -/
/-- Isomorphism invariance of `FirstOrder.Language.IsLambdaHomogeneous`: if $M \simeq_L P$, then
$M$ is $\lambda$-homogeneous if and only if $P$ is $\lambda$-homogeneous. -/
theorem Equiv.isLambdaHomogeneous_iff {P : Type w} [L.Structure P]
    (e : M ≃[L] P) {lam : Cardinal.{w}} :
    L.IsLambdaHomogeneous M lam ↔ L.IsLambdaHomogeneous P lam :=
  forall_exists_aut_iff_of_equiv e (fun a b ↦ L.QFEquivalentOnTuples a b)
    fun f hab ↦ (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
      f.symm.toElementaryEmbedding _).qfEquivalentOnTuples.trans
      (hab.trans (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
        f.symm.toElementaryEmbedding _).symm.qfEquivalentOnTuples)

/-- Every $\lambda$-homogeneous structure is strongly elementarily $\lambda$-homogeneous. -/
theorem IsLambdaHomogeneous.isStronglyElementarilyHomogeneous {lam : Cardinal.{w}}
    (h : L.IsLambdaHomogeneous M lam) :
    L.IsStronglyElementarilyHomogeneous M lam :=
  fun _ hI a b hab ↦ h hI a b hab.qfEquivalentOnTuples

variable (L) in
/-- An element $a \in M$ is *definable in $M$ over a parameter set $X \subseteq M$*
(`FirstOrder.Language.IsDefinableElementOver`) if there exists a formula $\varphi$ in free
variables indexed by $X \sqcup \{*\}$ such that $M \models \varphi(X, a)$ and $a$ is the unique
element of $M$ realizing $\varphi(X, \cdot)$. -/
def IsDefinableElementOver (X : Set M) (a : M) : Prop :=
  ∃ φ : L.Formula (↥X ⊕ Unit),
    Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ a)) ∧
    ∀ b : M, Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ b)) → b = a

/-- Definitional equality for `FirstOrder.Language.IsDefinableElementOver`. -/
lemma isDefinableElementOver_def (X : Set M) (a : M) :
    L.IsDefinableElementOver X a =
      (∃ φ : L.Formula (↥X ⊕ Unit),
        Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ a)) ∧
        ∀ b : M, Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ b)) → b = a) :=
  rfl

/-- Unfolding lemma for `FirstOrder.Language.IsDefinableElementOver`. -/
@[grind =]
theorem isDefinableElementOver_iff {X : Set M} {a : M} :
    L.IsDefinableElementOver X a ↔
      ∃ φ : L.Formula (↥X ⊕ Unit),
        Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ a)) ∧
        ∀ b : M, Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ b)) → b = a :=
  Iff.rfl

/-- An element $a \in M$ is definable over $X \subseteq M$ in the sense of
`FirstOrder.Language.IsDefinableElementOver` if and only if the singleton $\{a\}$ is
unary-definable over $X$ (`Set.Definable₁`). -/
theorem isDefinableElementOver_iff_definable₁_singleton {X : Set M} {a : M} :
    L.IsDefinableElementOver X a ↔ X.Definable₁ L ({a} : Set M) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum, isDefinableElementOver_iff]
  constructor
  · rintro ⟨φ, ha, huniq⟩
    refine ⟨φ.relabel (Sum.map id (fun _ : Unit ↦ (0 : Fin 1))), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_relabel,
      Sum.elim_comp_map, Function.comp_id]
    exact ⟨by rintro rfl; exact ha, huniq (v 0)⟩
  · rintro ⟨ψ, hψ⟩
    have hmem : ∀ c : M,
        (ψ.relabel (Sum.map id (fun _ : Fin 1 ↦ ()))).Realize
          (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ c)) ↔ c = a := fun c ↦ by
      have hc := (Set.ext_iff.mp hψ (fun _ : Fin 1 ↦ c)).symm
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hc
      simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
      exact hc
    exact ⟨ψ.relabel (Sum.map id (fun _ : Fin 1 ↦ ())), (hmem a).mpr rfl,
      fun b hb ↦ (hmem b).mp hb⟩

/-- Every element $a \in X$ is definable over $X$. -/
theorem isDefinableElementOver_of_mem {X : Set M} {a : M} (ha : a ∈ X) :
    L.IsDefinableElementOver X a :=
  isDefinableElementOver_iff_definable₁_singleton.mpr (Set.Definable.singleton_of_mem L ha)

/-- Parameter-set monotonicity of `FirstOrder.Language.IsDefinableElementOver`: if $a$ is definable
over $X$ and $X \subseteq Y$, then $a$ is definable over $Y$. -/
theorem IsDefinableElementOver.mono {X Y : Set M} {a : M}
    (h : L.IsDefinableElementOver X a) (hXY : X ⊆ Y) :
    L.IsDefinableElementOver Y a :=
  isDefinableElementOver_iff_definable₁_singleton.mpr
    (Set.Definable.mono (isDefinableElementOver_iff_definable₁_singleton.mp h) hXY)

variable (L) in
/-- Two elements $a, b \in M$ have the *same complete type over a parameter set $X \subseteq M$*
(`FirstOrder.Language.SameTypeOver`, written $\mathrm{tp}_M(a / X) = \mathrm{tp}_M(b / X)$) if
$(M, X, a) \equiv (M, X, b)$. -/
def SameTypeOver (X : Set M) (a b : M) : Prop :=
  L.ElementarilyEquivalentOnTuples
    (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ a))
    (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ b))

/-- Definitional equality for `FirstOrder.Language.SameTypeOver`. -/
lemma sameTypeOver_def (X : Set M) (a b : M) :
    L.SameTypeOver X a b =
      L.ElementarilyEquivalentOnTuples
        (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ a))
        (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ b)) :=
  rfl

/-- Unfolding lemma for `FirstOrder.Language.SameTypeOver`. -/
@[grind =]
theorem sameTypeOver_iff {X : Set M} {a b : M} :
    L.SameTypeOver X a b ↔
      L.ElementarilyEquivalentOnTuples
        (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ a))
        (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ b)) :=
  Iff.rfl

/-- Reflexivity of `FirstOrder.Language.SameTypeOver`. -/
@[refl]
theorem SameTypeOver.refl (X : Set M) (a : M) :
    L.SameTypeOver X a a :=
  ElementarilyEquivalentOnTuples.refl _

/-- Symmetry of `FirstOrder.Language.SameTypeOver`. -/
@[symm]
theorem SameTypeOver.symm {X : Set M} {a b : M} (h : L.SameTypeOver X a b) :
    L.SameTypeOver X b a :=
  ElementarilyEquivalentOnTuples.symm h

/-- Transitivity of `FirstOrder.Language.SameTypeOver`. -/
@[trans]
theorem SameTypeOver.trans {X : Set M} {a b c : M}
    (hab : L.SameTypeOver X a b) (hbc : L.SameTypeOver X b c) :
    L.SameTypeOver X a c :=
  ElementarilyEquivalentOnTuples.trans hab hbc

/-- Having the same complete type over $X \subseteq M$ (`FirstOrder.Language.SameTypeOver`) is an
equivalence relation on $M$. -/
theorem equivalence_sameTypeOver (X : Set M) :
    Equivalence (L.SameTypeOver X) :=
  ⟨SameTypeOver.refl X, SameTypeOver.symm, SameTypeOver.trans⟩

variable (L) in
/-- The setoid on $M$ induced by equality of complete types over a parameter set $X \subseteq M$
(`FirstOrder.Language.SameTypeOver`). -/
def sameTypeOverSetoid (X : Set M) : Setoid M where
  r := L.SameTypeOver X
  iseqv := L.equivalence_sameTypeOver X

/-- Two elements $a, b \in M$ are related by `FirstOrder.Language.sameTypeOverSetoid` over $X$ if
and only if they satisfy `FirstOrder.Language.SameTypeOver` over $X$. -/
@[simp, grind =_]
theorem sameTypeOverSetoid_rel (X : Set M) (a b : M) :
    (L.sameTypeOverSetoid X) a b ↔ L.SameTypeOver X a b :=
  Iff.rfl

/-- Parameter-set contravariance of `FirstOrder.Language.SameTypeOver`: if $X \subseteq Y$ and
$a, b \in M$ have the same complete type over $Y$, then $a$ and $b$ have the same complete type
over $X$. -/
theorem SameTypeOver.anti {X Y : Set M} {a b : M}
    (hXY : X ⊆ Y) (h : L.SameTypeOver Y a b) :
    L.SameTypeOver X a b := by
  rw [sameTypeOver_iff, elementarilyEquivalentOnTuples_iff] at h ⊢
  intro φ
  have h1 := h (φ.relabel (Sum.map (Set.inclusion hXY) id))
  simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at h1
  exact h1

/-- If $a \in M$ is definable over $X \subseteq M$ and
$\mathrm{tp}_M(a / X) = \mathrm{tp}_M(b / X)$, then $b = a$. -/
theorem IsDefinableElementOver.eq_of_sameTypeOver {X : Set M} {a b : M}
    (hdef : L.IsDefinableElementOver X a) (htp : L.SameTypeOver X a b) :
    b = a := by
  obtain ⟨φ, ha, huniq⟩ := hdef
  rw [sameTypeOver_iff, elementarilyEquivalentOnTuples_iff] at htp
  exact huniq b ((htp φ).mp ha)

private lemma exists_not_mem_of_card_lt {α : Type*} {s : Set α} (h : #s < #α) :
    ∃ x : α, x ∉ s := by
  by_contra! hall
  exact h.ne (by rw [Set.eq_univ_of_forall hall, Cardinal.mk_univ])

private lemma exists_elementaryEmbedding_not_mem_range.{u₀, v₀, w₀}
    {L₀ : Language.{u₀, v₀}} (K : Type w₀) [L₀.Structure K] [Infinite K]
    (hcard : Cardinal.lift.{w₀} L₀.card ≤ Cardinal.lift.{max u₀ v₀} (Order.succ #K)) :
    ∃ (N : Type w₀) (_ : L₀.Structure N) (e : K ↪ₑ[L₀] N) (b : N), b ∉ Set.range e := by
  obtain ⟨N, ⟨e⟩, hN⟩ := exists_elementaryEmbedding_card_eq_of_ge L₀ K (Order.succ #K)
    hcard (by simp [Order.le_succ])
  have hrange : #(Set.range e) = #K := by
    simpa using Cardinal.mk_range_eq_of_injective e.injective
  obtain ⟨b, hb⟩ := exists_not_mem_of_card_lt (hrange.trans_lt (hN ▸ Order.lt_succ #K))
  exact ⟨N, inferInstance, e, b, hb⟩

/-- Any infinite carrier $K$ equipped with its canonical constant-symbol language
`FirstOrder.Language.constantsOn` (interpreting each constant symbol $c_k$ as $k$) is not
saturated. -/
theorem not_isSaturated_constantsOn_of_infinite {K : Type*} [Infinite K] :
    ¬ (Language.constantsOn K).IsSaturated K := by
  intro hsat
  obtain ⟨N, _, e, b, hb⟩ := exists_elementaryEmbedding_not_mem_range K
    (L₀ := Language.constantsOn K) (by simp [Language.card_constantsOn, Order.le_succ])
  have hI : #PEmpty < #K := by
    simpa using Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk K)
  obtain ⟨c, hc⟩ := hsat e hI PEmpty.elim b
  rw [elementarilyEquivalentOnTuples_iff] at hc
  let c' : (Language.constantsOn K).Constants := c
  let φ : (Language.constantsOn K).Formula (PEmpty ⊕ Unit) :=
    (Term.var (Sum.inl (Sum.inr ()))).bdEqual (Constants.term c')
  have hb_real : φ.Realize (Sum.elim (e ∘ PEmpty.elim) (fun _ : Unit ↦ b)) :=
    (hc φ).mp (by simp [φ, Formula.Realize]; rfl)
  have h_ec : e c = (c' : N) := e.toHom.map_constants c'
  simp only [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Term.realize_constants] at hb_real
  exact hb ⟨c, h_ec.trans hb_real.symm⟩

/-- Over the constant language `FirstOrder.Language.constantsOn` on $\mathbb{N}$, the canonical
structure on $\mathbb{N}$ is not saturated. -/
theorem not_isSaturated_constantsOn_nat :
    ¬ (Language.constantsOn ℕ).IsSaturated ℕ :=
  not_isSaturated_constantsOn_of_infinite

/-- Non-tautology witness: there exists a nontrivial structure ($\mathbb{N}$ over its constant
language) that is not saturated. -/
theorem exists_nontrivial_not_isSaturated :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M),
      ¬ L.IsSaturated M :=
  ⟨Language.constantsOn ℕ, ℕ, inferInstance, inferInstance, not_isSaturated_constantsOn_nat⟩

section EmptyWitnesses

attribute [local instance] Language.emptyStructure

/-- Non-vacuity witness: there exists a nontrivial finite structure that is saturated. -/
theorem exists_nontrivial_isSaturated :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M),
      L.IsSaturated M :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, IsLambdaSaturated.of_finite (#(Fin 2))⟩

/-- Non-vacuity witness: there exists a nontrivial structure that is $\lambda$-saturated for a
positive cardinal $\lambda > 0$. -/
theorem exists_nontrivial_isLambdaSaturated :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (lam : Cardinal.{0}), 0 < lam ∧ L.IsLambdaSaturated M lam :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, ℵ₀, Cardinal.aleph0_pos,
    IsLambdaSaturated.of_finite ℵ₀⟩

/-- Over the empty language, $\mathbb{N}$ is not $(\aleph_0)^+$-saturated. -/
theorem not_isLambdaSaturated_empty_nat_succ_aleph0 :
    ¬ Language.empty.IsLambdaSaturated ℕ (Order.succ ℵ₀) := by
  intro hsat
  obtain ⟨N, _, e, b, hb⟩ := exists_elementaryEmbedding_not_mem_range ℕ
    (L₀ := Language.empty) (by simp)
  have hI : #ℕ < Order.succ ℵ₀ := by simp
  obtain ⟨c, hc⟩ := hsat e hI id b
  rw [elementarilyEquivalentOnTuples_iff] at hc
  let φ : Language.empty.Formula (ℕ ⊕ Unit) :=
    (Term.var (Sum.inl (Sum.inr ()))).bdEqual (Term.var (Sum.inl (Sum.inl c)))
  have hb_real : φ.Realize (Sum.elim (e ∘ id) (fun _ : Unit ↦ b)) := (hc φ).mp rfl
  exact hb ⟨c, hb_real.symm⟩

/-- Non-tautology witness: over the empty language, $\mathbb{N}$ is not
$(\aleph_0)^+$-saturated. -/
theorem exists_nontrivial_not_isLambdaSaturated :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (lam : Cardinal.{0}), 0 < lam ∧ ¬ L.IsLambdaSaturated M lam :=
  ⟨Language.empty, ℕ, inferInstance, inferInstance, Order.succ ℵ₀,
    Cardinal.aleph0_pos.trans_le (Order.le_succ ℵ₀),
    not_isLambdaSaturated_empty_nat_succ_aleph0⟩

/-- Over the empty language, a two-element structure is $\lambda$-homogeneous for every cardinal
$\lambda$. -/
theorem isLambdaHomogeneous_empty_fin_two (lam : Cardinal.{0}) :
    Language.empty.IsLambdaHomogeneous (Fin 2) lam := by
  intro I _ a b hab
  rw [qfEquivalentOnTuples_iff] at hab
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    have heq : ∀ i : I, (a i = a i₀ ↔ b i = b i₀) := fun i ↦ by
      let φ : Language.empty.Formula I := (Term.var (Sum.inl i)).bdEqual (Term.var (Sum.inl i₀))
      exact hab φ (BoundedFormula.IsAtomic.equal _ _).isQF
    by_cases h0 : a i₀ = b i₀
    · refine ⟨Language.Equiv.refl Language.empty (Fin 2), funext fun i ↦ ?_⟩
      have hi := heq i
      simp only [Language.Equiv.refl_apply, Function.comp_apply]
      omega
    · refine ⟨{ toEquiv := _root_.Equiv.swap 0 1 }, funext fun i ↦ ?_⟩
      have hswap : ∀ x y u v : Fin 2, u ≠ v → (x = u ↔ y = v) →
          _root_.Equiv.swap (0 : Fin 2) 1 x = y := by decide
      exact hswap (a i) (b i) (a i₀) (b i₀) h0 (heq i)
  · exact ⟨Language.Equiv.refl Language.empty (Fin 2), funext fun i ↦ (hI ⟨i⟩).elim⟩

/-- Over the empty language, a two-element structure is strongly elementarily
$\lambda$-homogeneous for every cardinal $\lambda$. -/
theorem isStronglyElementarilyHomogeneous_empty_fin_two (lam : Cardinal.{0}) :
    Language.empty.IsStronglyElementarilyHomogeneous (Fin 2) lam :=
  (isLambdaHomogeneous_empty_fin_two lam).isStronglyElementarilyHomogeneous

/-- Non-vacuity witness: there exists a nontrivial structure that is $\lambda$-homogeneous for a
positive cardinal $\lambda > 0$. -/
theorem exists_nontrivial_isLambdaHomogeneous :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (lam : Cardinal.{0}), 0 < lam ∧ L.IsLambdaHomogeneous M lam :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, ℵ₀, Cardinal.aleph0_pos,
    isLambdaHomogeneous_empty_fin_two ℵ₀⟩

/-- Non-vacuity witness: there exists a nontrivial structure that is strongly elementarily
$\lambda$-homogeneous for a positive cardinal $\lambda > 0$. -/
theorem exists_nontrivial_isStronglyElementarilyHomogeneous :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (lam : Cardinal.{0}), 0 < lam ∧ L.IsStronglyElementarilyHomogeneous M lam :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, ℵ₀, Cardinal.aleph0_pos,
    isStronglyElementarilyHomogeneous_empty_fin_two ℵ₀⟩

end EmptyWitnesses

/-- Non-tautology witness: a countably infinite structure over the empty language is not strongly
elementarily $(\aleph_0)^+$-homogeneous because a non-surjective elementary self-embedding cannot
extend to a surjective automorphism. -/
theorem exists_nontrivial_not_isStronglyElementarilyHomogeneous :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (lam : Cardinal.{0}), 0 < lam ∧ ¬ L.IsStronglyElementarilyHomogeneous M lam := by
  let _ : Language.empty.Structure (Set ℕ) := Language.emptyStructure
  have hcardL : Cardinal.lift.{0} Language.empty.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
    simp
  have hleM : Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #(Set ℕ) := by
    simp only [Cardinal.lift_id, Cardinal.mk_set, Cardinal.mk_nat]
    exact (Cardinal.cantor ℵ₀).le
  obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq Language.empty
    (∅ : Set (Set ℕ)) ℵ₀ le_rfl (by simp) hcardL hleM
  simp only [Cardinal.lift_id] at hS
  have hSlt : #(S : Set (Set ℕ)) < #(Set ℕ) := by
    simpa [hS] using Cardinal.cantor ℵ₀
  obtain ⟨x₀, hx₀⟩ := exists_not_mem_of_card_lt hSlt
  have hins : Cardinal.lift.{0} #(insert x₀ (S : Set (Set ℕ)) : Set (Set ℕ)) ≤
      Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
    simp only [Cardinal.lift_id]
    have hcnt : (S : Set (Set ℕ)).Countable := Cardinal.mk_le_aleph0_iff.mp hS.le
    exact Cardinal.mk_le_aleph0_iff.mpr (hcnt.insert x₀)
  obtain ⟨T, hST, hT⟩ := exists_elementarySubstructure_card_eq Language.empty
    (insert x₀ (S : Set (Set ℕ))) ℵ₀ le_rfl hins hcardL hleM
  simp only [Cardinal.lift_id] at hT
  let incl : S ↪ₑ[Language.empty] T :=
    { toFun := fun z ↦ ⟨z.val, hST (Set.mem_insert_of_mem x₀ z.property)⟩
      map_formula' := fun n φ x ↦ by
        rw [← T.subtype.map_formula, ← S.subtype.map_formula]
        rfl }
  obtain ⟨φ⟩ : Nonempty (T ≃[Language.empty] S) :=
    Language.empty.nonempty_equiv_iff.mpr (by simp [hT, hS])
  let e : S ↪ₑ[Language.empty] S := φ.toElementaryEmbedding.comp incl
  have hnt : Nontrivial S := by
    have : Infinite S := Cardinal.infinite_iff.mpr (by rw [hS])
    infer_instance
  refine ⟨Language.empty, S, hnt, inferInstance, Order.succ ℵ₀,
    Cardinal.aleph0_pos.trans_le (Order.le_succ ℵ₀), fun hhom ↦ ?_⟩
  have hI : #S < Order.succ ℵ₀ := hS ▸ Order.lt_succ ℵ₀
  obtain ⟨σ, hσ⟩ := hhom hI id e
    (ElementarilyEquivalentOnTuples.of_elementaryEmbedding e id).symm
  obtain ⟨z, hz⟩ := σ.surjective (φ ⟨x₀, hST (Set.mem_insert x₀ _)⟩)
  have hze : σ z = φ (incl z) := congr_fun hσ z
  rw [hz] at hze
  have hincl : (incl z : Set ℕ) = x₀ := congr_arg Subtype.val (φ.injective hze.symm)
  exact hx₀ (hincl ▸ z.property)

/-- Non-tautology witness: there exists a nontrivial structure that is not $\lambda$-homogeneous
for $\lambda = (\aleph_0)^+$. -/
theorem exists_nontrivial_not_isLambdaHomogeneous :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (lam : Cardinal.{0}), 0 < lam ∧ ¬ L.IsLambdaHomogeneous M lam := by
  obtain ⟨L, M, hnt, s, lam, hpos, hnot⟩ := exists_nontrivial_not_isStronglyElementarilyHomogeneous
  exact ⟨L, M, hnt, s, lam, hpos, fun h ↦ hnot h.isStronglyElementarilyHomogeneous⟩

section EmptyDefinabilityWitnesses

attribute [local instance] Language.emptyStructure

/-- Non-vacuity witness: over the empty language on a two-element carrier, $0$ is definable over
$\{0\}$. -/
theorem exists_nontrivial_isDefinableElementOver :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (X : Set M) (a : M), L.IsDefinableElementOver X a :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, {0}, 0,
    isDefinableElementOver_of_mem (Set.mem_singleton 0)⟩

/-- Over the empty language on a two-element carrier, the distinct elements $0$ and $1$ have the
same complete type over $\emptyset$. -/
theorem sameTypeOver_empty_fin_two_empty_zero_one :
    Language.empty.SameTypeOver (∅ : Set (Fin 2)) (0 : Fin 2) (1 : Fin 2) := by
  let sw : Fin 2 ≃[Language.empty] Fin 2 := { toEquiv := _root_.Equiv.swap 0 1 }
  have hcomp : sw.toElementaryEmbedding ∘
      Sum.elim (Subtype.val : ↥(∅ : Set (Fin 2)) → Fin 2) (fun _ : Unit ↦ (0 : Fin 2)) =
      Sum.elim (Subtype.val : ↥(∅ : Set (Fin 2)) → Fin 2) (fun _ : Unit ↦ (1 : Fin 2)) := by
    ext (x | _)
    · exact x.property.elim
    · rfl
  rw [sameTypeOver_iff, ← hcomp]
  exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding sw.toElementaryEmbedding _).symm

/-- Over the empty language on a two-element carrier, $0$ is not definable over $\emptyset$. -/
theorem not_isDefinableElementOver_empty_fin_two_empty :
    ¬ Language.empty.IsDefinableElementOver (∅ : Set (Fin 2)) (0 : Fin 2) :=
  fun hdef ↦ Fin.zero_ne_one
    (hdef.eq_of_sameTypeOver sameTypeOver_empty_fin_two_empty_zero_one).symm

/-- Non-tautology witness: over the empty language on a two-element carrier, $0$ is not definable
over $\emptyset$. -/
theorem exists_nontrivial_not_isDefinableElementOver :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (X : Set M) (a : M), ¬ L.IsDefinableElementOver X a :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, ∅, 0,
    not_isDefinableElementOver_empty_fin_two_empty⟩

/-- Non-vacuity witness: over the empty language on a two-element carrier, the distinct elements
$0$ and $1$ have the same complete type over $\emptyset$. -/
theorem exists_nontrivial_sameTypeOver :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (X : Set M) (a b : M), a ≠ b ∧ L.SameTypeOver X a b :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, ∅, 0, 1, Fin.zero_ne_one,
    sameTypeOver_empty_fin_two_empty_zero_one⟩

/-- Over the empty language on a two-element carrier, $0$ and $1$ do not have the same complete
type over $\{0\}$. -/
theorem not_sameTypeOver_empty_fin_two_singleton_zero_one :
    ¬ Language.empty.SameTypeOver ({0} : Set (Fin 2)) (0 : Fin 2) (1 : Fin 2) :=
  fun hsame ↦ Fin.zero_ne_one
    ((isDefinableElementOver_of_mem (Set.mem_singleton (0 : Fin 2))).eq_of_sameTypeOver hsame).symm

/-- Non-tautology witness: over the empty language on a two-element carrier, $0$ and $1$ do not
have the same complete type over $\{0\}$. -/
theorem exists_nontrivial_not_sameTypeOver :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (X : Set M) (a b : M), ¬ L.SameTypeOver X a b :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, {0}, 0, 1,
    not_sameTypeOver_empty_fin_two_singleton_zero_one⟩

end EmptyDefinabilityWitnesses

end FirstOrder.Language

end SaturationHomogeneity
