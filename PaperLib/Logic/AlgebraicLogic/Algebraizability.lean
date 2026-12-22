module

public import PaperLib.Logic.AlgebraicLogic.Basic
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis

/-!
# Equivalent Algebraic Semantics, Syntactic Algebraizability, and Implicative Logics

This module proves the Blok–Pigozzi characterization theorems for algebraizable sentential logics
over an arbitrary first-order language `L : FirstOrder.Language.{u, v}`: invariance of equational
consequence across all algebraizing classes, the canonical equivalent algebraic semantics
`equivAlgSemantics K` and its closure properties (`I`, `S`, `P`), uniqueness of any algebraizing
equational variety, the intrinsic syntactic characterization of algebraizability via congruence
formulas and `(ALG3)` over `syntacticAlgClass S Δ`, and finite algebraizability of
Rasiowa–Sikorski implicative logics.

## Main declarations

- `FirstOrder.Language.HasAlgebraizingPair.isCongruenceFormulas`,
  `FirstOrder.Language.HasAlgebraizingPair.interderivable_applyFormTrans`,
  `FirstOrder.Language.HasAlgebraizingPair.eqConseq_iff_eqConseq`,
  `FirstOrder.Language.HasAlgebraizingPair.eqConseqSet_iff_eqConseqSet`,
  `FirstOrder.Language.HasAlgebraizingPair.eqInterderivable_iff_eqInterderivable`:
  congruence-formula necessity and invariance of equational consequence across arbitrary
  algebraizing classes.
- `FirstOrder.Language.equivAlgSemantics`, `FirstOrder.Language.equivAlgSemantics.mem_of_injective`,
  `FirstOrder.Language.equivAlgSemantics.mem_of_equiv`,
  `FirstOrder.Language.equivAlgSemantics.mem_of_embedding`,
  `FirstOrder.Language.equivAlgSemantics.mem_substructure`,
  `FirstOrder.Language.equivAlgSemantics.mem_pi`,
  `FirstOrder.Language.HasAlgebraizingPair.equivAlgSemantics`,
  `FirstOrder.Language.HasAlgebraizingPair.isEquivAlgSemantics_equivAlgSemantics`: the equivalent
  algebraic semantics of an algebraizable logic and its closure under `I`, `S`, and `P`.
- `FirstOrder.Language.IsEquationalVariety.isEquivAlgSemantics_of_hasAlgebraizingPair`,
  `FirstOrder.Language.IsEquationalVariety.isEquivAlgSemantics_of_isAlgebraizableWrt`,
  `FirstOrder.Language.IsEquationalVariety.eq_of_isAlgebraizableWrt`: uniqueness of an algebraizing
  equational variety.
- `FirstOrder.Language.syntacticAlgClass`, `FirstOrder.Language.syntacticEqCongruence`,
  `FirstOrder.Language.hasAlgebraizingPair_syntacticAlgClass`,
  `FirstOrder.Language.isAlgebraizableWrt_syntacticAlgClass`,
  `FirstOrder.Language.isEquivAlgSemantics_syntacticAlgClass`,
  `FirstOrder.Language.isAlgebraizable_iff_exists_congruenceFormulas_alg3`: intrinsic syntactic
  characterization of algebraizable logics.
- `FirstOrder.Language.IsImplicative.hasAlgebraizingPair`,
  `FirstOrder.Language.IsImplicative.isFinitelyAlgebraizable`: finite algebraizability of
  implicative logics.

## References

* Willem J. Blok and Don Pigozzi, *Algebraizable Logics*, Memoirs of the AMS 77(396) (1989).
* Josep Maria Font, *Abstract Algebraic Logic: An Introductory Textbook*, College Publications
  (2016).
* Jonte Deakin and Ian Shillito, *Bi-intuitionistic logics through the abstract algebraic logic
  lens*, arXiv:2503.17159 (2025; CC BY 4.0; prior Rocq mechanization:
  https://github.com/ianshil/algbiint).
-/

@[expose] public section

universe u v w w' w₁ w₂

open CategoryTheory (Bundled)

namespace FirstOrder.Language

section Helpers

variable {L : Language.{u, v}}

/-- Inserting an equation into `applyFormTransSet Δ` yields a union with `applyFormTrans`. -/
@[simp] theorem applyFormTransSet_insert (Δ : Set (L.Term (Fin 2)))
    (e : L.Term ℕ × L.Term ℕ) (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    applyFormTransSet Δ (insert e Θ) = applyFormTrans Δ e.1 e.2 ∪ applyFormTransSet Δ Θ := by
  rw [applyFormTransSet_def, applyFormTransSet_def, Set.biUnion_insert]

/-- `applyFormTransSet Δ` distributes over arbitrary indexed unions. -/
theorem applyFormTransSet_iUnion {ι : Sort*} (Δ : Set (L.Term (Fin 2)))
    (f : ι → Set (L.Term ℕ × L.Term ℕ)) :
    applyFormTransSet Δ (⋃ i, f i) = ⋃ i, applyFormTransSet Δ (f i) := by
  ext χ
  simp only [mem_applyFormTransSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨e, ⟨i, hi⟩, hχ⟩ ↦ ⟨i, e, hi, hχ⟩, fun ⟨i, e, hi, hχ⟩ ↦ ⟨e, ⟨i, hi⟩, hχ⟩⟩

/-- Equational consequence over a singleton class `{A}` unpacked to valuations `ℕ → A`. -/
@[grind =] theorem eqConseq_singleton_iff {A : Bundled.{w} L.Structure}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    EqConseq {A} Θ e ↔
      ∀ v : ℕ → A, (∀ p ∈ Θ, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v := by
  simp [eqConseq_iff]

/-- Singleton equational consequence pulls back along any injective `L`-homomorphism. -/
theorem EqConseq.singleton_of_injective {A : Bundled.{w₁} L.Structure}
    {B : Bundled.{w₂} L.Structure} {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ}
    (f : A →[L] B) (hf : Function.Injective f) (hB : EqConseq {B} Θ e) : EqConseq {A} Θ e := by
  rw [eqConseq_singleton_iff] at hB ⊢
  intro v hv
  apply hf
  rw [← HomClass.realize_term f, ← HomClass.realize_term f]
  refine hB (f ∘ v) fun p hp ↦ ?_
  rw [HomClass.realize_term f, HomClass.realize_term f, hv p hp]

/-- Singleton equational consequence is invariant under `L`-isomorphisms across universes. -/
theorem Equiv.eqConseq_singleton_iff {A : Bundled.{w₁} L.Structure}
    {B : Bundled.{w₂} L.Structure} (iso : A ≃[L] B)
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    EqConseq {A} Θ e ↔ EqConseq {B} Θ e :=
  ⟨EqConseq.singleton_of_injective iso.symm.toHom iso.symm.injective,
   EqConseq.singleton_of_injective iso.toHom iso.injective⟩

/-- Set-level `(ALG2)` equivalence for any algebraizing pair `(τ, Δ)`. -/
theorem HasAlgebraizingPair.alg2_set {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ)
    (Θ Ξ : Set (L.Term ℕ × L.Term ℕ)) :
    EqConseqSet K Θ Ξ ↔ S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTransSet Δ Ξ) := by
  simp only [eqConseqSet_iff, h.alg2, SententialLogic.entailsSet_iff, mem_applyFormTransSet_iff]
  exact ⟨fun h' _ ⟨e, he, hχ⟩ ↦ h' e he _ hχ, fun h' e he χ hχ ↦ h' χ ⟨e, he, hχ⟩⟩

private lemma realize_subst_fin1 {A : Type*} [L.Structure A] (t : L.Term (Fin 1))
    (φ : L.Term ℕ) (v : ℕ → A) :
    (t.subst (fun _ ↦ φ)).realize v = t.realize (fun _ ↦ φ.realize v) := by
  rw [Term.realize_subst]

end Helpers

/-! ### Part 1: Invariance, Equivalent Algebraic Semantics, and Variety Uniqueness -/

section InvarianceAndEAS

variable {L : Language.{u, v}}

/-- If `(τ, Δ)` is an algebraizing pair for `S` over `K`, then `Δ` is a set of congruence
formulas for `S`. -/
theorem HasAlgebraizingPair.isCongruenceFormulas {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ) :
    IsCongruenceFormulas S Δ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have href : S.EntailsSet (applyFormTransSet Δ ∅) (applyFormTrans Δ (.var 0) (.var 0)) :=
      (h.alg2 ∅ (.var 0, .var 0)).mp (EqConseq.refl_eq K ∅ (.var 0))
    simpa only [applyFormTransSet_empty_right] using href
  · let Θ : Set (L.Term ℕ × L.Term ℕ) := insert (.var 0, .var 1) (applyEqTrans τ (.var 0))
    have hK : EqConseqSet K Θ (applyEqTrans τ (.var 1)) := by
      rintro _ ⟨p, hp, rfl⟩ A hA v hv
      have hv01 : v 0 = v 1 := hv (.var 0, .var 1) (Set.mem_insert _ _)
      have hp0 := hv (substEq1 p (.var 0)) (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
      simpa only [substEq1_fst, substEq1_snd, realize_subst_fin1, Term.realize_var, hv01] using hp0
    have hS : S.EntailsSet (applyFormTransSet Δ Θ)
        (applyFormTransSet Δ (applyEqTrans τ (.var 1))) :=
      (h.alg2_set Θ (applyEqTrans τ (.var 1))).mp hK
    have hprem : S.EntailsSet (insert (.var 0) (applyFormTrans Δ (.var 0) (.var 1)))
        (applyFormTransSet Δ Θ) := by
      rw [show applyFormTransSet Δ Θ =
          applyFormTrans Δ (.var 0) (.var 1) ∪ applyFormTransSet Δ (applyEqTrans τ (.var 0)) from
        applyFormTransSet_insert Δ _ _]
      rintro χ (hχ | hχ)
      · exact S.id (Set.mem_insert_of_mem _ hχ)
      · exact S.mono ((h.alg3 (.var 0)).1 χ hχ)
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    exact (hprem.trans hS).trans (h.alg3 (.var 1)).2 (.var 1) (Set.mem_singleton _)
  · intro n f xs ys
    let Θ : Set (L.Term ℕ × L.Term ℕ) := ⋃ i : Fin n, {(xs i, ys i)}
    have hΔΘ : applyFormTransSet Δ Θ = ⋃ i : Fin n, applyFormTrans Δ (xs i) (ys i) := by
      simp only [Θ, applyFormTransSet_iUnion, applyFormTransSet_singleton]
    rw [← hΔΘ, ← h.alg2 Θ (.func f xs, .func f ys), eqConseq_iff]
    intro A _ v hv
    simp only [Term.realize_func]
    exact congrArg (Structure.funMap f)
      (funext fun i ↦ hv (xs i, ys i) (Set.mem_iUnion.mpr ⟨i, Set.mem_singleton _⟩))

/-- Any two algebraizing pairs for `S` (over possibly distinct classes and universes) have
pointwise interderivable equivalence formulas `Δ₁(φ, ψ) ⊣⊢_S Δ₂(φ, ψ)`. -/
theorem HasAlgebraizingPair.interderivable_applyFormTrans {S : SententialLogic L}
    {K₁ : Set (Bundled.{w} L.Structure)} {K₂ : Set (Bundled.{w'} L.Structure)}
    {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : HasAlgebraizingPair S K₁ τ₁ Δ₁) (h₂ : HasAlgebraizingPair S K₂ τ₂ Δ₂)
    (φ ψ : L.Term ℕ) :
    S.Interderivable (applyFormTrans Δ₁ φ ψ) (applyFormTrans Δ₂ φ ψ) :=
  h₁.isCongruenceFormulas.interderivable h₂.isCongruenceFormulas φ ψ

/-- Set-level interderivability `Δ₁(Θ) ⊣⊢_S Δ₂(Θ)` for any two algebraizing pairs of `S`. -/
theorem HasAlgebraizingPair.interderivable_applyFormTransSet {S : SententialLogic L}
    {K₁ : Set (Bundled.{w} L.Structure)} {K₂ : Set (Bundled.{w'} L.Structure)}
    {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : HasAlgebraizingPair S K₁ τ₁ Δ₁) (h₂ : HasAlgebraizingPair S K₂ τ₂ Δ₂)
    (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    S.Interderivable (applyFormTransSet Δ₁ Θ) (applyFormTransSet Δ₂ Θ) := by
  have hdir : ∀ {E₁ E₂ : Set (L.Term (Fin 2))},
      (∀ φ ψ, S.Interderivable (applyFormTrans E₁ φ ψ) (applyFormTrans E₂ φ ψ)) →
      S.EntailsSet (applyFormTransSet E₁ Θ) (applyFormTransSet E₂ Θ) := by
    intro E₁ E₂ hE χ hχ
    rcases mem_applyFormTransSet_iff.mp hχ with ⟨e, he, hχe⟩
    exact S.mono ((hE e.1 e.2).1 χ hχe) fun _ hξ ↦ mem_applyFormTransSet_iff.mpr ⟨e, he, hξ⟩
  exact ⟨hdir fun φ ψ ↦ h₁.interderivable_applyFormTrans h₂ φ ψ,
    hdir fun φ ψ ↦ (h₁.interderivable_applyFormTrans h₂ φ ψ).symm⟩

/-- **Invariance of equational consequence**: any two classes algebraizing `S` (across arbitrary
universes `w` and `w'`) induce the exact same equational consequence relation. -/
theorem HasAlgebraizingPair.eqConseq_iff_eqConseq {S : SententialLogic L}
    {K₁ : Set (Bundled.{w} L.Structure)} {K₂ : Set (Bundled.{w'} L.Structure)}
    {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : HasAlgebraizingPair S K₁ τ₁ Δ₁) (h₂ : HasAlgebraizingPair S K₂ τ₂ Δ₂)
    (Θ : Set (L.Term ℕ × L.Term ℕ)) (e : L.Term ℕ × L.Term ℕ) :
    EqConseq K₁ Θ e ↔ EqConseq K₂ Θ e := by
  rw [h₁.alg2, h₂.alg2]
  have hΘ := h₁.interderivable_applyFormTransSet h₂ Θ
  have he := h₁.interderivable_applyFormTrans h₂ e.1 e.2
  exact ⟨fun h ↦ (hΘ.2.trans h).trans he.1, fun h ↦ (hΘ.1.trans h).trans he.2⟩

/-- Set-level equational consequence coincides across any two classes algebraizing `S`. -/
theorem HasAlgebraizingPair.eqConseqSet_iff_eqConseqSet {S : SententialLogic L}
    {K₁ : Set (Bundled.{w} L.Structure)} {K₂ : Set (Bundled.{w'} L.Structure)}
    {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : HasAlgebraizingPair S K₁ τ₁ Δ₁) (h₂ : HasAlgebraizingPair S K₂ τ₂ Δ₂)
    (Θ Ξ : Set (L.Term ℕ × L.Term ℕ)) :
    EqConseqSet K₁ Θ Ξ ↔ EqConseqSet K₂ Θ Ξ := by
  simp only [eqConseqSet_iff, h₁.eqConseq_iff_eqConseq h₂]

/-- Equational interderivability coincides across any two classes algebraizing `S`. -/
theorem HasAlgebraizingPair.eqInterderivable_iff_eqInterderivable {S : SententialLogic L}
    {K₁ : Set (Bundled.{w} L.Structure)} {K₂ : Set (Bundled.{w'} L.Structure)}
    {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : HasAlgebraizingPair S K₁ τ₁ Δ₁) (h₂ : HasAlgebraizingPair S K₂ τ₂ Δ₂)
    (Θ Ξ : Set (L.Term ℕ × L.Term ℕ)) :
    EqInterderivable K₁ Θ Ξ ↔ EqInterderivable K₂ Θ Ξ := by
  simp only [eqInterderivable_iff, h₁.eqConseqSet_iff_eqConseqSet h₂]

/-- An algebraizing pair transfers directly across any two classes sharing the same equational
consequence relation. -/
theorem HasAlgebraizingPair.of_eqConseq_iff {S : SententialLogic L}
    {K₁ : Set (Bundled.{w} L.Structure)} {K₂ : Set (Bundled.{w'} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hEq : ∀ Θ e, EqConseq K₁ Θ e ↔ EqConseq K₂ Θ e)
    (h : HasAlgebraizingPair S K₁ τ Δ) : HasAlgebraizingPair S K₂ τ Δ := by
  have hSet : ∀ Θ Ξ, EqConseqSet K₁ Θ Ξ ↔ EqConseqSet K₂ Θ Ξ := fun Θ Ξ ↦ by
    simp only [eqConseqSet_iff, hEq]
  have hInter : ∀ Θ Ξ, EqInterderivable K₁ Θ Ξ ↔ EqInterderivable K₂ Θ Ξ := fun Θ Ξ ↦ by
    simp only [eqInterderivable_iff, hSet]
  refine ⟨fun Γ φ ↦ ?_, fun Θ e ↦ ?_, h.alg3, fun e ↦ ?_⟩
  · rw [← hSet]; exact h.alg1 Γ φ
  · rw [← hEq]; exact h.alg2 Θ e
  · rw [← hInter]; exact h.alg4 e

/-- If `K₂` algebraizes `S` via some pair, then `K₂` algebraizes `S` via every pair `(τ₁, Δ₁)`
algebraizing `S` over any `K₁`. -/
theorem HasAlgebraizingPair.transfer {S : SententialLogic L}
    {K₁ : Set (Bundled.{w} L.Structure)} {K₂ : Set (Bundled.{w'} L.Structure)}
    {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : HasAlgebraizingPair S K₁ τ₁ Δ₁) (h₂ : HasAlgebraizingPair S K₂ τ₂ Δ₂) :
    HasAlgebraizingPair S K₂ τ₁ Δ₁ :=
  h₁.of_eqConseq_iff (h₁.eqConseq_iff_eqConseq h₂)

/-- The canonical equivalent algebraic semantics `K*` in universe `w'` generated by `K`,
consisting of all `L`-structures validating every equational Horn implication `Θ ⊨_K e`. -/
def equivAlgSemantics (K : Set (Bundled.{w} L.Structure)) :
    Set (Bundled.{w'} L.Structure) :=
  {A | ∀ Θ e, EqConseq K Θ e → EqConseq {A} Θ e}

/-- Definitional equality for `equivAlgSemantics`. -/
theorem equivAlgSemantics_def (K : Set (Bundled.{w} L.Structure)) :
    equivAlgSemantics.{u, v, w, w'} K =
      {A : Bundled.{w'} L.Structure | ∀ Θ e, EqConseq K Θ e → EqConseq {A} Θ e} := rfl

@[simp, grind =] theorem mem_equivAlgSemantics_iff {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w'} L.Structure} :
    A ∈ equivAlgSemantics.{u, v, w, w'} K ↔ ∀ Θ e, EqConseq K Θ e → EqConseq {A} Θ e := Iff.rfl

/-- Every structure in `K` belongs to `equivAlgSemantics K` in the same universe. -/
theorem subset_equivAlgSemantics (K : Set (Bundled.{w} L.Structure)) :
    K ⊆ equivAlgSemantics.{u, v, w, w} K :=
  fun _ hA _ _ hK ↦ hK.anti_class (Set.singleton_subset_iff.mpr hA)

/-- `equivAlgSemantics K` is closed backwards along arbitrary injective `L`-homomorphisms (without
assuming `[L.IsAlgebraic]`). -/
theorem equivAlgSemantics.mem_of_injective {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w₁} L.Structure} {B : Bundled.{w₂} L.Structure}
    (hB : B ∈ equivAlgSemantics.{u, v, w, w₂} K) (f : A →[L] B) (hf : Function.Injective f) :
    A ∈ equivAlgSemantics.{u, v, w, w₁} K :=
  fun Θ e hK ↦ EqConseq.singleton_of_injective f hf (hB Θ e hK)

/-- `equivAlgSemantics K` is closed under `L`-isomorphisms across universes. -/
theorem equivAlgSemantics.mem_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w₁} L.Structure} {B : Bundled.{w₂} L.Structure}
    (hA : A ∈ equivAlgSemantics.{u, v, w, w₁} K) (e : A ≃[L] B) :
    B ∈ equivAlgSemantics.{u, v, w, w₂} K :=
  equivAlgSemantics.mem_of_injective hA e.symm.toHom e.symm.injective

/-- `equivAlgSemantics K` is closed under `L`-embeddings across universes. -/
theorem equivAlgSemantics.mem_of_embedding {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w₁} L.Structure} {B : Bundled.{w₂} L.Structure}
    (hB : B ∈ equivAlgSemantics.{u, v, w, w₂} K) (e : A ↪[L] B) :
    A ∈ equivAlgSemantics.{u, v, w, w₁} K :=
  equivAlgSemantics.mem_of_injective hB e.toHom e.injective

/-- `equivAlgSemantics K` is closed under taking arbitrary `L`-substructures. -/
theorem equivAlgSemantics.mem_substructure {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w'} L.Structure} (hA : A ∈ equivAlgSemantics.{u, v, w, w'} K)
    (T : L.Substructure A) :
    Bundled.of (c := L.Structure) T ∈ equivAlgSemantics.{u, v, w, w'} K :=
  equivAlgSemantics.mem_of_embedding hA T.subtype

/-- `equivAlgSemantics K` is closed under indexed direct products over arbitrary index types `ι`
(including empty products `PUnit`). -/
theorem equivAlgSemantics.mem_pi {K : Set (Bundled.{w} L.Structure)}
    {ι : Type w₁} {A : ι → Bundled.{w'} L.Structure}
    (hA : ∀ i, A i ∈ equivAlgSemantics.{u, v, w, w'} K) :
    Bundled.of (c := L.Structure) (∀ i, A i) ∈ equivAlgSemantics.{u, v, w, max w₁ w'} K := by
  intro Θ e hK
  rw [eqConseq_singleton_iff]
  intro v hv
  funext i
  rw [Term.realize_pi_apply, Term.realize_pi_apply]
  refine (eqConseq_singleton_iff.mp (hA i Θ e hK)) (fun a ↦ v a i) fun p hp ↦ ?_
  have hpi := congr_fun (hv p hp) i
  rwa [Term.realize_pi_apply, Term.realize_pi_apply] at hpi

/-- The terminal structure `PUnit` always belongs to `equivAlgSemantics K`. -/
theorem equivAlgSemantics.punit_mem (K : Set (Bundled.{w} L.Structure)) :
    Bundled.of (c := L.Structure) PUnit.{w' + 1} ∈ equivAlgSemantics.{u, v, w, w'} K :=
  fun _ _ _ ↦ eqConseq_singleton_iff.mpr fun _ _ ↦ Subsingleton.elim (α := PUnit.{w' + 1}) _ _

/-- `equivAlgSemantics K` is closed under binary direct products across universes. -/
theorem equivAlgSemantics.mem_prod {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w₁} L.Structure} {B : Bundled.{w₂} L.Structure}
    (hA : A ∈ equivAlgSemantics.{u, v, w, w₁} K)
    (hB : B ∈ equivAlgSemantics.{u, v, w, w₂} K) :
    Bundled.of (c := L.Structure) (A × B) ∈ equivAlgSemantics.{u, v, w, max w₁ w₂} K := by
  intro Θ e hK
  rw [eqConseq_singleton_iff]
  intro v hv
  let v' : ℕ → A × B := v
  apply Prod.ext
  · change (e.1.realize v').1 = (e.2.realize v').1
    rw [Term.fst_realize_prod, Term.fst_realize_prod]
    refine (eqConseq_singleton_iff.mp (hA Θ e hK)) (Prod.fst ∘ v') fun p hp ↦ ?_
    rw [← Term.fst_realize_prod, ← Term.fst_realize_prod]
    exact congrArg Prod.fst (hv p hp)
  · change (e.1.realize v').2 = (e.2.realize v').2
    rw [Term.snd_realize_prod, Term.snd_realize_prod]
    refine (eqConseq_singleton_iff.mp (hB Θ e hK)) (Prod.snd ∘ v') fun p hp ↦ ?_
    rw [← Term.snd_realize_prod, ← Term.snd_realize_prod]
    exact congrArg Prod.snd (hv p hp)

/-- `equivAlgSemantics K` is closed under the substructure-embedding operator `classS`. -/
theorem classS_equivAlgSemantics_subset (K : Set (Bundled.{w} L.Structure)) :
    classS (equivAlgSemantics.{u, v, w, w'} K) ⊆ equivAlgSemantics.{u, v, w, w'} K :=
  fun _ ⟨_, hA, ⟨e⟩⟩ ↦ equivAlgSemantics.mem_of_embedding hA e

/-- `equivAlgSemantics K` is closed under the indexed-product operator `classP`. -/
theorem classP_equivAlgSemantics_subset (K : Set (Bundled.{w} L.Structure)) :
    classP (equivAlgSemantics.{u, v, w, w'} K) ⊆ equivAlgSemantics.{u, v, w, w'} K :=
  fun _ ⟨_, _, hA, ⟨e⟩⟩ ↦
    equivAlgSemantics.mem_of_equiv (equivAlgSemantics.mem_pi fun i ↦ hA i) e.symm

private lemma eqConseq_equivAlgSemantics_of_eqConseq {K : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} (h : EqConseq K Θ e) :
    EqConseq (equivAlgSemantics.{u, v, w, w'} K) Θ e := by
  intro A hA v hv
  exact (eqConseq_singleton_iff.mp (hA Θ e h)) v hv

/-- `equivAlgSemantics K` at universe `w` induces the same equational consequence as `K`. -/
theorem eqConseq_equivAlgSemantics_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    EqConseq (equivAlgSemantics.{u, v, w, w} K) Θ e ↔ EqConseq K Θ e :=
  ⟨fun h ↦ h.anti_class (subset_equivAlgSemantics K), eqConseq_equivAlgSemantics_of_eqConseq⟩

/-- Set-level equational consequence of `equivAlgSemantics K` at universe `w` agrees with `K`. -/
theorem eqConseqSet_equivAlgSemantics_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} :
    EqConseqSet (equivAlgSemantics.{u, v, w, w} K) Θ Ξ ↔ EqConseqSet K Θ Ξ := by
  simp only [eqConseqSet_iff, eqConseq_equivAlgSemantics_iff]

/-- Equational interderivability of `equivAlgSemantics K` at universe `w` agrees with `K`. -/
theorem eqInterderivable_equivAlgSemantics_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} :
    EqInterderivable (equivAlgSemantics.{u, v, w, w} K) Θ Ξ ↔ EqInterderivable K Θ Ξ := by
  simp only [eqInterderivable_iff, eqConseqSet_equivAlgSemantics_iff]

/-- In universe `max w w'`, `equivAlgSemantics K` agrees with `K` on equational consequence via
`ULift.{w'}`. -/
theorem eqConseq_equivAlgSemantics_ulift_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    EqConseq (equivAlgSemantics.{u, v, w, max w w'} K) Θ e ↔ EqConseq K Θ e := by
  refine ⟨fun h A hA ↦ ?_, eqConseq_equivAlgSemantics_of_eqConseq⟩
  let AU : Bundled.{max w w'} L.Structure := Bundled.of (c := L.Structure) (ULift.{w'} A)
  have hAU : AU ∈ equivAlgSemantics.{u, v, w, max w w'} K :=
    equivAlgSemantics.mem_of_equiv (subset_equivAlgSemantics K hA) (Equiv.ulift L A).symm
  exact eqConseq_singleton_iff.mp
    ((Equiv.ulift L A).eqConseq_singleton_iff.mp
      (h.anti_class (Set.singleton_subset_iff.mpr hAU)))

/-- In universe `max u w'`, `equivAlgSemantics K` agrees with `K` on equational consequence by
lifting the term-generated quotient `(ker (Term.evalHom v)).Quotient`. -/
theorem eqConseq_equivAlgSemantics_max_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    EqConseq (equivAlgSemantics.{u, v, w, max u w'} K) Θ e ↔ EqConseq K Θ e := by
  refine ⟨fun h A hA v hv ↦ ?_, eqConseq_equivAlgSemantics_of_eqConseq⟩
  let φ : L.Term ℕ →[L] A := Term.evalHom v
  let c : L.Congruence (L.Term ℕ) := Congruence.ker φ
  let Q : Bundled.{u} L.Structure := Bundled.of (c := L.Structure) c.Quotient
  let QU : Bundled.{max u w'} L.Structure := Bundled.of (c := L.Structure) (ULift.{w'} c.Quotient)
  have hQ : Q ∈ equivAlgSemantics.{u, v, w, u} K :=
    equivAlgSemantics.mem_of_injective (subset_equivAlgSemantics K hA) (Congruence.kerLift φ)
      (Congruence.kerLift_injective φ)
  have hQU : QU ∈ equivAlgSemantics.{u, v, w, max u w'} K :=
    equivAlgSemantics.mem_of_equiv hQ (Equiv.ulift L c.Quotient).symm
  let f : QU →[L] A := (Congruence.kerLift φ).comp (Equiv.ulift L c.Quotient).toHom
  have hf : Function.Injective f :=
    (Congruence.kerLift_injective φ).comp (Equiv.ulift L c.Quotient).injective
  let u₀ : ℕ → QU := fun n ↦ ULift.up (c.quotMk (.var n))
  have hfu : f ∘ u₀ = v := funext fun n ↦ rfl
  have heq := h QU hQU u₀ fun p hp ↦ by
    apply hf
    rw [← HomClass.realize_term f, ← HomClass.realize_term f, hfu]
    exact hv p hp
  have hfe := congrArg f heq
  rwa [← HomClass.realize_term f, ← HomClass.realize_term f, hfu] at hfe

/-- Over a small-operation language `L₀ : Language.{0, v}`, `equivAlgSemantics K` in any universe
`w'` agrees with `K` on equational consequence. -/
theorem eqConseq_equivAlgSemantics_zero_iff {L₀ : Language.{0, v}}
    {K : Set (Bundled.{w} L₀.Structure)} {Θ : Set (L₀.Term ℕ × L₀.Term ℕ)}
    {e : L₀.Term ℕ × L₀.Term ℕ} :
    EqConseq (equivAlgSemantics.{0, v, w, w'} K) Θ e ↔ EqConseq K Θ e :=
  eqConseq_equivAlgSemantics_max_iff.{0, v, w, w'}

/-- Any algebraizing pair for `S` over `K : Set (Bundled.{w} L.Structure)` also algebraizes `S`
over `equivAlgSemantics K` in universe `w`. -/
theorem HasAlgebraizingPair.equivAlgSemantics {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ) :
    HasAlgebraizingPair S (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K) τ Δ :=
  h.of_eqConseq_iff fun _ _ ↦ eqConseq_equivAlgSemantics_iff.symm

/-- Any algebraizing pair for `S` over `K` algebraizes `S` over `equivAlgSemantics K` in universe
`max u w'`. -/
theorem HasAlgebraizingPair.equivAlgSemantics_max {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ) :
    HasAlgebraizingPair S
      (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, max u w'} K) τ Δ :=
  h.of_eqConseq_iff fun _ _ ↦ eqConseq_equivAlgSemantics_max_iff.symm

/-- Any algebraizing pair for `S` over `K` algebraizes `S` over `equivAlgSemantics K` in universe
`max w w'`. -/
theorem HasAlgebraizingPair.equivAlgSemantics_ulift {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ) :
    HasAlgebraizingPair S
      (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, max w w'} K) τ Δ :=
  h.of_eqConseq_iff fun _ _ ↦ eqConseq_equivAlgSemantics_ulift_iff.symm

/-- Over `L₀ : Language.{0, v}`, any algebraizing pair for `S` over `K` algebraizes `S` over
`equivAlgSemantics K` in any universe `w'`. -/
theorem HasAlgebraizingPair.equivAlgSemantics_zero {L₀ : Language.{0, v}}
    {S : SententialLogic L₀} {K : Set (Bundled.{w} L₀.Structure)}
    {τ : Set (L₀.Term (Fin 1) × L₀.Term (Fin 1))} {Δ : Set (L₀.Term (Fin 2))}
    (h : HasAlgebraizingPair S K τ Δ) :
    HasAlgebraizingPair S (_root_.FirstOrder.Language.equivAlgSemantics.{0, v, w, w'} K) τ Δ :=
  h.equivAlgSemantics_max

/-- If `HasAlgebraizingPair S K τ Δ`, then `equivAlgSemantics.{u, v, w, w} K` is the equivalent
algebraic semantics of `S` in universe `w`. -/
theorem HasAlgebraizingPair.isEquivAlgSemantics_equivAlgSemantics {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ) :
    IsEquivAlgSemantics S (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K) := by
  refine ⟨⟨τ, Δ, h.equivAlgSemantics⟩, fun K' ⟨τ', Δ', h'⟩ A hA Θ e hK ↦ ?_⟩
  exact ((h.eqConseq_iff_eqConseq h' Θ e).mp hK).anti_class (Set.singleton_subset_iff.mpr hA)

/-- If `HasAlgebraizingPair S K τ Δ`, then `equivAlgSemantics.{u, v, w, max u w'} K` is the
equivalent algebraic semantics of `S` in universe `max u w'`. -/
theorem HasAlgebraizingPair.isEquivAlgSemantics_equivAlgSemantics_max {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ) :
    IsEquivAlgSemantics S
      (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, max u w'} K) := by
  refine ⟨⟨τ, Δ, h.equivAlgSemantics_max⟩, fun K' ⟨τ', Δ', h'⟩ A hA Θ e hK ↦ ?_⟩
  exact ((h.eqConseq_iff_eqConseq h' Θ e).mp hK).anti_class (Set.singleton_subset_iff.mpr hA)

/-- Over `L₀ : Language.{0, v}`, if `HasAlgebraizingPair S K τ Δ`, then
`equivAlgSemantics.{0, v, w, w'} K` is the equivalent algebraic semantics of `S` in `w'`. -/
theorem HasAlgebraizingPair.isEquivAlgSemantics_equivAlgSemantics_zero {L₀ : Language.{0, v}}
    {S : SententialLogic L₀} {K : Set (Bundled.{w} L₀.Structure)}
    {τ : Set (L₀.Term (Fin 1) × L₀.Term (Fin 1))} {Δ : Set (L₀.Term (Fin 2))}
    (h : HasAlgebraizingPair S K τ Δ) :
    IsEquivAlgSemantics S (_root_.FirstOrder.Language.equivAlgSemantics.{0, v, w, w'} K) :=
  h.isEquivAlgSemantics_equivAlgSemantics_max

/-- If an equational variety `V` algebraizes `S` via `(τ, Δ)`, then `V` is the equivalent
algebraic semantics of `S`. -/
theorem IsEquationalVariety.isEquivAlgSemantics_of_hasAlgebraizingPair {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hV : IsEquationalVariety V)
    (hpair : HasAlgebraizingPair S V τ Δ) :
    IsEquivAlgSemantics S V := by
  rcases isEquationalVariety_iff.mp hV with ⟨E, rfl⟩
  refine ⟨⟨τ, Δ, hpair⟩, fun K' ⟨τ', Δ', hK'⟩ A hA ↦ ?_⟩
  rw [mem_modelsFinEquations_iff]
  rintro ⟨n, s₁, s₂⟩ he
  let t₁ : L.Term ℕ := s₁.relabel Fin.val
  let t₂ : L.Term ℕ := s₂.relabel Fin.val
  have hV_eq : EqConseq (modelsFinEquations E) ∅ (t₁, t₂) := by
    rw [eqConseq_empty_iff]
    intro B hB
    exact ((mem_modelsFinEquations_iff.mp hB) ⟨n, s₁, s₂⟩ he).relabel Fin.val
  have hK'_eq : EqConseq K' ∅ (t₁, t₂) := (hpair.eqConseq_iff_eqConseq hK' ∅ (t₁, t₂)).mp hV_eq
  have hA_sat : SatisfiesEquation A t₁ t₂ := (eqConseq_empty_iff.mp hK'_eq) A hA
  rw [satisfiesEquation_iff] at hA_sat ⊢
  intro u
  let v : ℕ → A := fun k ↦ if hk : k < n then u ⟨k, hk⟩ else s₁.realize u
  have hvu : v ∘ Fin.val = u := funext fun i ↦ by simp [v, i.isLt]
  simpa only [t₁, t₂, Term.realize_relabel, hvu] using hA_sat v

/-- If an equational variety `V` algebraizes `S`, then `V` is the equivalent algebraic semantics of
`S`. -/
theorem IsEquationalVariety.isEquivAlgSemantics_of_isAlgebraizableWrt {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hS : IsAlgebraizableWrt S V) :
    IsEquivAlgSemantics S V :=
  let ⟨_, _, hpair⟩ := hS
  hV.isEquivAlgSemantics_of_hasAlgebraizingPair hpair

/-- If an equational variety `V` algebraizes `S`, then `V = equivAlgSemantics V`. -/
theorem IsEquationalVariety.eq_equivAlgSemantics_of_isAlgebraizableWrt {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hS : IsAlgebraizableWrt S V) :
    V = equivAlgSemantics.{u, v, w, w} V :=
  let ⟨_, _, hpair⟩ := hS
  (hV.isEquivAlgSemantics_of_hasAlgebraizingPair hpair).unique
    hpair.isEquivAlgSemantics_equivAlgSemantics

/-- **Uniqueness of algebraizing varieties**: at most one equational variety in universe `w` can
algebraize a given sentential logic `S`. -/
theorem IsEquationalVariety.eq_of_isAlgebraizableWrt {S : SententialLogic L}
    {V₁ V₂ : Set (Bundled.{w} L.Structure)}
    (hV₁ : IsEquationalVariety V₁) (hV₂ : IsEquationalVariety V₂)
    (h₁ : IsAlgebraizableWrt S V₁) (h₂ : IsAlgebraizableWrt S V₂) :
    V₁ = V₂ :=
  (hV₁.isEquivAlgSemantics_of_isAlgebraizableWrt h₁).unique
    (hV₂.isEquivAlgSemantics_of_isAlgebraizableWrt h₂)

end InvarianceAndEAS

/-! ### Part 2: Syntactic Characterization and Implicative Logics -/

section SyntacticAndImplicative

variable {L : Language.{u, v}}

/-- The syntactic algebraic class of `(S, Δ)` in universe `w`, consisting of all `L`-structures `A`
validating the `(ALG2)` implication `Δ(Θ) ⊢_S Δ(e.1, e.2) → Θ ⊨_{A} e`. -/
def syntacticAlgClass (S : SententialLogic L) (Δ : Set (L.Term (Fin 2))) :
    Set (Bundled.{w} L.Structure) :=
  {A | ∀ Θ e, S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ e.1 e.2) → EqConseq {A} Θ e}

/-- Definitional equality for `syntacticAlgClass`. -/
theorem syntacticAlgClass_def (S : SententialLogic L) (Δ : Set (L.Term (Fin 2))) :
    syntacticAlgClass.{u, v, w} S Δ =
      {A : Bundled.{w} L.Structure | ∀ Θ e,
        S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ e.1 e.2) → EqConseq {A} Θ e} := rfl

@[simp, grind =] theorem mem_syntacticAlgClass_iff {S : SententialLogic L}
    {Δ : Set (L.Term (Fin 2))} {A : Bundled.{w} L.Structure} :
    A ∈ syntacticAlgClass.{u, v, w} S Δ ↔
      ∀ Θ e, S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ e.1 e.2) →
        EqConseq {A} Θ e := Iff.rfl

/-- Condition `(ALG3)` at the single variable `.var 0` extends by structurality to all formulas
`φ : L.Term ℕ`. -/
theorem interderivable_applyFormTransSet_of_var_zero {S : SententialLogic L}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (h0 : S.Interderivable {.var 0} (applyFormTransSet Δ (applyEqTrans τ (.var 0))))
    (φ : L.Term ℕ) :
    S.Interderivable {φ} (applyFormTransSet Δ (applyEqTrans τ φ)) := by
  have h := h0.subst (fun _ ↦ φ)
  simpa only [Set.image_singleton, Term.subst, subst_image_applyFormTransSet,
    subst_image_applyEqTrans] using h

/-- The syntactic `L`-congruence `Ω_Θ` on `L.Term ℕ` defined by
`Δ(Θ) ⊢_S Δ(α, β)` for congruence formulas `Δ`. -/
def syntacticEqCongruence (S : SententialLogic L) {Δ : Set (L.Term (Fin 2))}
    (hcong : IsCongruenceFormulas S Δ) (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    L.Congruence (L.Term ℕ) where
  toSetoid :=
    { r := fun α β ↦ S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ α β)
      iseqv :=
        ⟨fun α ↦ (hcong.refl α).mono_left (Set.empty_subset _),
         fun h ↦ h.trans (hcong.symm _ _),
         fun h₁ h₂ ↦ SententialLogic.EntailsSet.trans
           (fun χ hχ ↦ Or.elim hχ (fun h ↦ h₁ χ h) (fun h ↦ h₂ χ h))
           (hcong.trans _ _ _)⟩ }
  fun_equiv' := fun {_} f {_ _} h ↦
    SententialLogic.EntailsSet.trans
      (fun _ hχ ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hχ; h i _ hi)
      (hcong.2 f _ _)

/-- Definitional equality for the underlying relation of `syntacticEqCongruence`. -/
theorem syntacticEqCongruence_def (S : SententialLogic L) {Δ : Set (L.Term (Fin 2))}
    (hcong : IsCongruenceFormulas S Δ) (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    (syntacticEqCongruence S hcong Θ : L.Term ℕ → L.Term ℕ → Prop) =
      fun α β ↦ S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ α β) := rfl

@[simp, grind =] theorem syntacticEqCongruence_rel (S : SententialLogic L)
    {Δ : Set (L.Term (Fin 2))} (hcong : IsCongruenceFormulas S Δ)
    (Θ : Set (L.Term ℕ × L.Term ℕ)) {α β : L.Term ℕ} :
    syntacticEqCongruence S hcong Θ α β ↔
      S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ α β) := Iff.rfl

private lemma syntacticEqCongruence_quotient_mem (S : SententialLogic L)
    {Δ : Set (L.Term (Fin 2))} (hcong : IsCongruenceFormulas S Δ)
    (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    Bundled.of (c := L.Structure) (ULift.{max u w} (syntacticEqCongruence S hcong Θ).Quotient) ∈
      syntacticAlgClass.{u, v, max u w} S Δ := by
  classical
  let c := syntacticEqCongruence S hcong Θ
  let B : Bundled.{u} L.Structure := Bundled.of (c := L.Structure) c.Quotient
  have hB : B ∈ syntacticAlgClass.{u, v, u} S Δ := by
    intro Ξ e₀ hΞ
    rw [eqConseq_singleton_iff]
    intro vbar hvbar
    choose σ hσ using fun n ↦ c.quotMk_surjective (vbar n)
    have hcomp : c.quotMk ∘ σ = vbar := funext hσ
    have hprem : S.EntailsSet (applyFormTransSet Δ Θ)
        ((fun t ↦ t.subst σ) '' applyFormTransSet Δ Ξ) := by
      rintro _ ⟨χ, hχ, rfl⟩
      rcases mem_applyFormTransSet_iff.mp hχ with ⟨p, hp, hχp⟩
      have hp_eq := hvbar p hp
      rw [← hcomp, c.realize_term_quotMk, c.realize_term_quotMk,
        Term.realize_term_eq_subst, Term.realize_term_eq_subst, c.quotMk_eq_iff,
        syntacticEqCongruence_rel] at hp_eq
      exact hp_eq (χ.subst σ) (subst_image_applyFormTrans Δ p.1 p.2 σ ▸ ⟨χ, hχp, rfl⟩)
    have hconcl : S.EntailsSet (applyFormTransSet Δ Θ)
        (applyFormTrans Δ (e₀.1.subst σ) (e₀.2.subst σ)) := by
      rw [← subst_image_applyFormTrans]
      exact hprem.trans (hΞ.subst σ)
    rw [← hcomp, c.realize_term_quotMk, c.realize_term_quotMk,
      Term.realize_term_eq_subst, Term.realize_term_eq_subst, c.quotMk_eq_iff]
    exact hconcl
  intro Ξ e₀ hΞ
  exact (Equiv.ulift L c.Quotient).eqConseq_singleton_iff.mpr (hB Ξ e₀ hΞ)

/-- Given congruence formulas `Δ` and defining equations `τ` satisfying `(ALG3)`, `(τ, Δ)` is an
algebraizing pair for `S` over `syntacticAlgClass.{u, v, max u w} S Δ`. -/
theorem hasAlgebraizingPair_syntacticAlgClass {S : SententialLogic L}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hcong : IsCongruenceFormulas S Δ)
    (halg3 : ∀ φ, S.Interderivable {φ} (applyFormTransSet Δ (applyEqTrans τ φ))) :
    HasAlgebraizingPair S (syntacticAlgClass.{u, v, max u w} S Δ) τ Δ := by
  refine HasAlgebraizingPair.of_alg2_alg3
    (fun Θ e ↦ ⟨fun hEq ↦ ?_, fun hS A hA ↦ eqConseq_singleton_iff.mp (hA Θ e hS)⟩) halg3
  let c := syntacticEqCongruence S hcong Θ
  let BU : Bundled.{max u w} L.Structure :=
    Bundled.of (c := L.Structure) (ULift.{max u w} c.Quotient)
  have hBU := syntacticEqCongruence_quotient_mem.{u, v, w} S hcong Θ
  let iso : ULift.{max u w} c.Quotient ≃[L] c.Quotient := Equiv.ulift L c.Quotient
  let v₀ : ℕ → BU := fun n ↦ ULift.up (c.quotMk (.var n))
  have hv₀ : ∀ t : L.Term ℕ, iso (t.realize v₀) = c.quotMk t := fun t ↦ by
    rw [← HomClass.realize_term iso]
    have hcomp : iso ∘ v₀ = c.quotMk ∘ Term.var := rfl
    rw [hcomp, c.realize_term_quotMk, Term.realize_var_id]
  have heq := hEq BU hBU v₀ fun p hp ↦ by
    apply iso.injective
    rw [hv₀, hv₀, c.quotMk_eq_iff, syntacticEqCongruence_rel]
    exact SententialLogic.EntailsSet.of_subset fun χ hχ ↦
      mem_applyFormTransSet_iff.mpr ⟨p, hp, hχ⟩
  have heqc := congrArg iso heq
  rwa [hv₀, hv₀, c.quotMk_eq_iff, syntacticEqCongruence_rel] at heqc

/-- Given congruence formulas `Δ` and defining equations `τ` satisfying `(ALG3)`, `S` is
algebraizable with respect to `syntacticAlgClass.{u, v, max u w} S Δ`. -/
theorem isAlgebraizableWrt_syntacticAlgClass {S : SententialLogic L}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hcong : IsCongruenceFormulas S Δ)
    (halg3 : ∀ φ, S.Interderivable {φ} (applyFormTransSet Δ (applyEqTrans τ φ))) :
    IsAlgebraizableWrt S (syntacticAlgClass.{u, v, max u w} S Δ) :=
  ⟨τ, Δ, hasAlgebraizingPair_syntacticAlgClass hcong halg3⟩

/-- Given congruence formulas `Δ` and defining equations `τ` satisfying `(ALG3)`,
`syntacticAlgClass.{u, v, max u w} S Δ` is the equivalent algebraic semantics of `S`. -/
theorem isEquivAlgSemantics_syntacticAlgClass {S : SententialLogic L}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hcong : IsCongruenceFormulas S Δ)
    (halg3 : ∀ φ, S.Interderivable {φ} (applyFormTransSet Δ (applyEqTrans τ φ))) :
    IsEquivAlgSemantics S (syntacticAlgClass.{u, v, max u w} S Δ) := by
  have hpair := hasAlgebraizingPair_syntacticAlgClass.{u, v, w} hcong halg3
  refine ⟨⟨τ, Δ, hpair⟩, fun K' ⟨τ', Δ', h'⟩ A hA Θ e hS ↦ ?_⟩
  have hEq : EqConseq (syntacticAlgClass.{u, v, max u w} S Δ) Θ e := (hpair.alg2 Θ e).mpr hS
  exact ((hpair.eqConseq_iff_eqConseq h' Θ e).mp hEq).anti_class (Set.singleton_subset_iff.mpr hA)

/-- Over `L₀ : Language.{0, v}`, congruence formulas `Δ` and defining equations `τ` satisfying
`(ALG3)` yield an algebraizing pair over `syntacticAlgClass.{0, v, w} S Δ` in any universe `w`. -/
theorem hasAlgebraizingPair_syntacticAlgClass_zero {L₀ : Language.{0, v}}
    {S : SententialLogic L₀} {τ : Set (L₀.Term (Fin 1) × L₀.Term (Fin 1))}
    {Δ : Set (L₀.Term (Fin 2))} (hcong : IsCongruenceFormulas S Δ)
    (halg3 : ∀ φ, S.Interderivable {φ} (applyFormTransSet Δ (applyEqTrans τ φ))) :
    HasAlgebraizingPair S (syntacticAlgClass.{0, v, w} S Δ) τ Δ :=
  hasAlgebraizingPair_syntacticAlgClass.{0, v, w} hcong halg3

/-- **Syntactic characterization of algebraizability**: `S` is algebraizable in universe `max u w`
if and only if there exist unary equations `τ` and binary congruence formulas `Δ` satisfying
`(ALG3)` at `.var 0`. -/
theorem isAlgebraizable_iff_exists_congruenceFormulas_alg3 {S : SententialLogic L} :
    IsAlgebraizable.{u, v, max u w} S ↔
      ∃ (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Δ : Set (L.Term (Fin 2))),
        IsCongruenceFormulas S Δ ∧
          S.Interderivable {.var 0} (applyFormTransSet Δ (applyEqTrans τ (.var 0))) := by
  refine ⟨fun ⟨_, τ, Δ, h⟩ ↦ ⟨τ, Δ, h.isCongruenceFormulas, h.alg3 (.var 0)⟩,
    fun ⟨τ, Δ, hcong, halg3⟩ ↦ ⟨syntacticAlgClass.{u, v, max u w} S Δ,
      isAlgebraizableWrt_syntacticAlgClass hcong
        (interderivable_applyFormTransSet_of_var_zero halg3)⟩⟩

/-- **Syntactic characterization of finite algebraizability**: `S` is finitely algebraizable in
universe `max u w` iff there exist finite `τ` and finite congruence formulas `Δ` satisfying `(ALG3)`
at `.var 0`. -/
theorem isFinitelyAlgebraizable_iff_exists_finite_congruenceFormulas_alg3
    {S : SententialLogic L} :
    IsFinitelyAlgebraizable.{u, v, max u w} S ↔
      ∃ (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Δ : Set (L.Term (Fin 2))),
        τ.Finite ∧ Δ.Finite ∧ IsCongruenceFormulas S Δ ∧
          S.Interderivable {.var 0} (applyFormTransSet Δ (applyEqTrans τ (.var 0))) :=
  ⟨fun ⟨_, τ, Δ, hτ, hΔ, h⟩ ↦ ⟨τ, Δ, hτ, hΔ, h.isCongruenceFormulas, h.alg3 (.var 0)⟩,
   fun ⟨τ, Δ, hτ, hΔ, hcong, halg3⟩ ↦
     ⟨syntacticAlgClass.{u, v, max u w} S Δ, τ, Δ, hτ, hΔ,
       hasAlgebraizingPair_syntacticAlgClass hcong
         (interderivable_applyFormTransSet_of_var_zero halg3)⟩⟩

/-- Syntactic characterization of algebraizability over `L₀ : Language.{0, v}` in any universe
`w`. -/
theorem isAlgebraizable_zero_iff_exists_congruenceFormulas_alg3 {L₀ : Language.{0, v}}
    {S : SententialLogic L₀} :
    IsAlgebraizable.{0, v, w} S ↔
      ∃ (τ : Set (L₀.Term (Fin 1) × L₀.Term (Fin 1))) (Δ : Set (L₀.Term (Fin 2))),
        IsCongruenceFormulas S Δ ∧
          S.Interderivable {.var 0} (applyFormTransSet Δ (applyEqTrans τ (.var 0))) :=
  isAlgebraizable_iff_exists_congruenceFormulas_alg3.{0, v, w}

/-- Every implicative logic `(S, imp)` is algebraized over `syntacticAlgClass` by
`τ(x) = {(x, x → x)}` and `Δ(x, y) = {x → y, y → x}`. -/
theorem IsImplicative.hasAlgebraizingPair {S : SententialLogic L} {imp : L.Functions 2}
    (himp : IsImplicative S imp) :
    HasAlgebraizingPair S
      (syntacticAlgClass.{u, v, max u w} S
        {.func imp (fun i ↦ if i.val = 0 then .var 0 else .var 1),
         .func imp (fun i ↦ if i.val = 0 then .var 1 else .var 0)})
      {(.var 0, .func imp (fun _ ↦ .var 0))}
      {.func imp (fun i ↦ if i.val = 0 then .var 0 else .var 1),
       .func imp (fun i ↦ if i.val = 0 then .var 1 else .var 0)} := by
  let δ₁ : L.Term (Fin 2) := .func imp (fun i ↦ if i.val = 0 then .var 0 else .var 1)
  let δ₂ : L.Term (Fin 2) := .func imp (fun i ↦ if i.val = 0 then .var 1 else .var 0)
  let τ₀ : L.Term (Fin 1) × L.Term (Fin 1) := (.var 0, .func imp (fun _ ↦ .var 0))
  have hsubst : substEq1 τ₀ (.var 0) = (.var 0, impTerm imp (.var 0) (.var 0)) := by
    apply Prod.ext
    · rfl
    · simp only [τ₀, substEq1_snd, impTerm_def, Term.subst]
      congr 1
      funext i
      fin_cases i <;> rfl
  have happly : ∀ φ ψ : L.Term ℕ,
      applyFormTrans {δ₁, δ₂} φ ψ = {impTerm imp φ ψ, impTerm imp ψ φ} := fun φ ψ ↦ by
    ext χ
    simp only [mem_applyFormTrans_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h1 : δ₁.subst (pairSubst φ ψ) = impTerm imp φ ψ := by
      simp only [δ₁, impTerm_def, Term.subst]
      congr 1
      funext i
      fin_cases i <;> rfl
    have h2 : δ₂.subst (pairSubst φ ψ) = impTerm imp ψ φ := by
      simp only [δ₂, impTerm_def, Term.subst]
      congr 1
      funext i
      fin_cases i <;> rfl
    exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩; exacts [Or.inl h1, Or.inr h2],
      by rintro (rfl | rfl); exacts [⟨δ₁, Or.inl rfl, h1⟩, ⟨δ₂, Or.inr rfl, h2⟩]⟩
  have halg3_0 : S.Interderivable {.var 0}
      (applyFormTransSet {δ₁, δ₂} (applyEqTrans {τ₀} (.var 0))) := by
    rw [applyEqTrans_singleton, hsubst, applyFormTransSet_singleton, happly]
    refine ⟨?_, ?_⟩
    · rintro χ hχ
      rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
      · have h1 : S.entails ∅ (impTerm imp (.var 0) (.var 0)) := himp.il1 (.var 0)
        have h2 := himp.il5 (impTerm imp (.var 0) (.var 0)) (.var 0)
        exact S.mono (S.cut h2 fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ h1)
          (Set.empty_subset _)
      · rw [Set.mem_singleton_iff.mp hχ']
        exact himp.il5 (.var 0) (impTerm imp (.var 0) (.var 0))
    · intro χ hχ
      rw [Set.mem_singleton_iff.mp hχ]
      refine S.cut (himp.il4 (impTerm imp (.var 0) (.var 0)) (.var 0)) fun ξ hξ ↦ ?_
      rcases Set.mem_insert_iff.mp hξ with rfl | hξ'
      · exact S.mono (himp.il1 (.var 0)) (Set.empty_subset _)
      · rw [Set.mem_singleton_iff.mp hξ']
        exact S.id (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact hasAlgebraizingPair_syntacticAlgClass himp.isCongruenceFormulas
    (interderivable_applyFormTransSet_of_var_zero halg3_0)

/-- The syntactic algebraic class of `{x₀ → x₁, x₁ → x₀}` is the equivalent algebraic semantics of
any implicative logic `(S, imp)` in universe `max u w`. -/
theorem IsImplicative.isEquivAlgSemantics_syntacticAlgClass {S : SententialLogic L}
    {imp : L.Functions 2} (himp : IsImplicative S imp) :
    IsEquivAlgSemantics S
      (syntacticAlgClass.{u, v, max u w} S
        {.func imp (fun i ↦ if i.val = 0 then .var 0 else .var 1),
         .func imp (fun i ↦ if i.val = 0 then .var 1 else .var 0)}) :=
  let h := himp.hasAlgebraizingPair.{u, v, w}
  _root_.FirstOrder.Language.isEquivAlgSemantics_syntacticAlgClass himp.isCongruenceFormulas h.alg3

/-- **Finite algebraizability of implicative logics**: every implicative logic is finitely
algebraizable (in universe `max u w`). -/
theorem IsImplicative.isFinitelyAlgebraizable {S : SententialLogic L} {imp : L.Functions 2}
    (himp : IsImplicative S imp) : IsFinitelyAlgebraizable.{u, v, max u w} S :=
  ⟨_, _, _, Set.finite_singleton _, (Set.finite_singleton _).insert _,
    himp.hasAlgebraizingPair.{u, v, w}⟩

/-- Over `L₀ : Language.{0, v}`, every implicative logic is finitely algebraizable in any universe
`w`. -/
theorem IsImplicative.isFinitelyAlgebraizable_zero {L₀ : Language.{0, v}}
    {S : SententialLogic L₀} {imp : L₀.Functions 2} (himp : IsImplicative S imp) :
    IsFinitelyAlgebraizable.{0, v, w} S :=
  himp.isFinitelyAlgebraizable.{0, v, w}

end SyntacticAndImplicative

end FirstOrder.Language
