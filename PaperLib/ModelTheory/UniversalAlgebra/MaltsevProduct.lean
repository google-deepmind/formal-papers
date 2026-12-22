module

public import PaperLib.Algebra.Universal.CongruencePermutability.Regular
public import PaperLib.Algebra.Universal.ReesCongruence
public import PaperLib.ModelTheory.Semantics.Locality
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety

import TauCeti.ModelTheory.Term.Substitution

/-!
# Mal'tsev Products of Varieties, Replica Congruences, Term Idempotents, and Regularizations

This module develops foundational universal-algebraic machinery for Mal'tsev products of
equational varieties over an arbitrary first-order language `L : Language.{u, v}`:

- **Equational entailment and variety nontriviality**: syntactic derivability `Variety.Entails`,
  equational model classes `Variety.modelClass`, and nontriviality `Variety.IsNontrivial`
  characterized via non-equivalence of two variables.
- **Idempotent elements, replica congruences, and Mal'tsev products**: `IsIdempotentElem`,
  equivalence between congruence classes being subuniverses and quotient idempotence, the
  `W`-replica congruence `Variety.replicaCong W A`, the Mal'tsev product `Variety.maltsevProduct`,
  Mal'tsev's congruence characterization, closure under `classS` and `classP`, and Birkhoff
  reduction of varietyhood to `classH`-closure (`isEquationalVariety_maltsevProduct_iff_classH`).
- **Term idempotents, constant terms, and regularizations**: `Variety.IsIdempotent`,
  `Variety.IsTermIdempotent`, `Variety.IsConstantTerm`, `IsRegularEquation`, `IsPlural`,
  `Variety.IsRegular`, `Variety.IsStronglyIrregular`, the $\tau$-semilattice variety
  `Variety.tauSemilattice`, and Płonka regularization `Variety.regularization`.
- **Separation and non-vacuity witnesses**: explicit models over `binLanguage` separating
  regularity, strong irregularity, idempotence, and nontriviality.

## Main declarations

- `FirstOrder.Language.Variety.Entails`, `FirstOrder.Language.Variety.modelClass`,
  `FirstOrder.Language.Variety.IsNontrivial`.
- `FirstOrder.Language.IsIdempotentElem`, `FirstOrder.Language.Variety.replicaCong`,
  `FirstOrder.Language.Variety.maltsevProduct`,
  `FirstOrder.Language.Variety.mem_maltsevProduct_iff_exists_congruence`,
  `FirstOrder.Language.Variety.classS_maltsevProduct_subset`,
  `FirstOrder.Language.Variety.classP_maltsevProduct_subset`,
  `FirstOrder.Language.Variety.classH_maltsevProduct_eq_classHSP`,
  `FirstOrder.Language.Variety.isEquationalVariety_maltsevProduct_iff_classH`.
- `FirstOrder.Language.Variety.IsIdempotent`, `FirstOrder.Language.Variety.IsTermIdempotent`,
  `FirstOrder.Language.Variety.IsConstantTerm`, `FirstOrder.Language.IsRegularEquation`,
  `FirstOrder.Language.IsPlural`, `FirstOrder.Language.Variety.IsRegular`,
  `FirstOrder.Language.Variety.IsStronglyIrregular`,
  `FirstOrder.Language.Variety.tauSemilattice`, `FirstOrder.Language.Variety.regularization`,
  `FirstOrder.Language.Variety.derives_regularEquations_varFinset_eq`,
  `FirstOrder.Language.Variety.tauSemilattice_isIdempotent`,
  `FirstOrder.Language.Variety.tauSemilattice_isNontrivial`,
  `FirstOrder.Language.Variety.regularization_entails_iff`.
- `FirstOrder.Language.boolXor_models_stronglyIrregular`,
  `FirstOrder.Language.boolAnd_models_tauSemilattice`.

## References

* Tomasz Penza, Anna B. Romanowska, *Mal'tsev products of varieties, II*, arXiv:2404.08843
  (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w w' u'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Equational Entailment, Model Classes, and Nontriviality -/

namespace Variety

section EntailsAndNontrivial

variable {L : Language.{u, v}}

/-- Syntactic equational entailment `V ⊨ t₁ ≈ t₂`, defined as Birkhoff derivability from
`V.equations`. -/
def Entails (V : L.Variety) {α : Type u'} (t₁ t₂ : L.Term α) : Prop :=
  Derives V.equations t₁ t₂

/-- Definitional equality for `Variety.Entails`. -/
theorem entails_def (V : L.Variety) {α : Type u'} (t₁ t₂ : L.Term α) :
    V.Entails t₁ t₂ = Derives V.equations t₁ t₂ := by rfl

/-- Characterization of `Variety.Entails` via `Derives`. -/
@[grind =] theorem entails_iff {V : L.Variety} {α : Type u'} {t₁ t₂ : L.Term α} :
    V.Entails t₁ t₂ ↔ Derives V.equations t₁ t₂ := by rfl

/-- Reflexivity of equational entailment. -/
theorem Entails.refl (V : L.Variety) {α : Type u'} (t : L.Term α) : V.Entails t t := by
  rw [entails_iff]
  exact Derives.refl t

/-- Symmetry of equational entailment. -/
theorem Entails.symm {V : L.Variety} {α : Type u'} {t₁ t₂ : L.Term α}
    (h : V.Entails t₁ t₂) : V.Entails t₂ t₁ := by
  rw [entails_iff] at h ⊢
  exact Derives.symm h

/-- Transitivity of equational entailment. -/
theorem Entails.trans {V : L.Variety} {α : Type u'} {t₁ t₂ t₃ : L.Term α}
    (h₁ : V.Entails t₁ t₂) (h₂ : V.Entails t₂ t₃) : V.Entails t₁ t₃ := by
  rw [entails_iff] at h₁ h₂ ⊢
  exact Derives.trans h₁ h₂

/-- Substitution closure of equational entailment. -/
theorem Entails.subst {V : L.Variety} {α : Type u'} {β : Type w'} {t₁ t₂ : L.Term α}
    (h : V.Entails t₁ t₂) (σ : α → L.Term β) :
    V.Entails (t₁.subst σ) (t₂.subst σ) := by
  rw [entails_iff] at h ⊢
  exact Derives.subst h σ

/-- Variable relabelling closure of equational entailment. -/
theorem Entails.relabel {V : L.Variety} {α : Type u'} {β : Type w'} {t₁ t₂ : L.Term α}
    (h : V.Entails t₁ t₂) (g : α → β) :
    V.Entails (t₁.relabel g) (t₂.relabel g) := by
  rw [entails_iff] at h ⊢
  exact Derives.relabel h g

/-- Function-symbol congruence for equational entailment. -/
theorem Entails.func {V : L.Variety} {α : Type u'} {n : ℕ} (f : L.Functions n)
    {ts₁ ts₂ : Fin n → L.Term α} (h : ∀ i, V.Entails (ts₁ i) (ts₂ i)) :
    V.Entails (Term.func f ts₁) (Term.func f ts₂) := by
  rw [entails_iff]
  exact Derives.func f fun i ↦ entails_iff.mp (h i)

/-- Soundness of `V.Entails`: every model of `V` in any universe satisfies entailed equations. -/
theorem Entails.satisfiesEquation {V : L.Variety} {α : Type u'} {t₁ t₂ : L.Term α}
    (h : V.Entails t₁ t₂) {M : Type w} [L.Structure M] (hM : V.Models M) :
    SatisfiesEquation M t₁ t₂ :=
  Derives.sound (fun _ he ↦ hM _ he) (entails_iff.mp h)

/-- Every defining axiom `e ∈ V.equations` is entailed by `V`. -/
theorem entails_of_mem {V : L.Variety} {e : L.FinEquation} (he : e ∈ V.equations) :
    V.Entails e.2.1 e.2.2 := by
  rw [entails_iff]
  exact Derives.of_mem_self he

/-- Every finitary equation in `finEquationalTheory` of `V`'s models is entailed by `V`. -/
theorem entails_of_mem_finEquationalTheory {V : L.Variety} {e : L.FinEquation}
    (he : e ∈ finEquationalTheory (modelsFinEquations.{u, v, max u w} V.equations)) :
    V.Entails e.2.1 e.2.2 := by
  rw [entails_iff]
  exact derives_fin_iff_forall_modelsFinEquations.{u, v, w}.mpr
    (mem_finEquationalTheory_iff.mp he)

/-- Semantic completeness of `V.Entails` over models in universe `max u u' w`. -/
theorem entails_iff_forall_models {V : L.Variety} {α : Type u'} {t₁ t₂ : L.Term α} :
    V.Entails t₁ t₂ ↔
      ∀ (M : Type (max u u' w)) [L.Structure M], V.Models M → SatisfiesEquation M t₁ t₂ := by
  rw [entails_iff, derives_iff_forall_modelsFinEquations.{u, v, w, u'}]
  refine ⟨fun h M _ hM ↦ h (Bundled.of (c := L.Structure) M) (mem_modelsFinEquations_iff.mpr hM),
    fun h ⟨M, str⟩ hM ↦ ?_⟩
  exact h M (mem_modelsFinEquations_iff.mp hM)

/-- Semantic completeness of `V.Entails` on finitary terms over `Fin n`. -/
theorem entails_fin_iff_forall_models {V : L.Variety} {n : ℕ} {t₁ t₂ : L.Term (Fin n)} :
    V.Entails t₁ t₂ ↔
      ∀ (M : Type (max u w)) [L.Structure M], V.Models M → SatisfiesEquation M t₁ t₂ :=
  entails_iff_forall_models.{u, v, w, 0}

/-- The bundled class `Mod(V)` of all `L`-structures in universe `w` modelling `V`. -/
def modelClass (V : L.Variety) : Set (Bundled.{w} L.Structure) :=
  modelsFinEquations.{u, v, w} V.equations

/-- Definitional equality for `Variety.modelClass`. -/
theorem modelClass_def (V : L.Variety) :
    modelClass.{u, v, w} V = modelsFinEquations.{u, v, w} V.equations := by rfl

/-- Membership in `V.modelClass` is equivalent to `V.Models A`. -/
@[simp, grind =] theorem mem_modelClass_iff {V : L.Variety} {A : Bundled.{w} L.Structure} :
    A ∈ modelClass.{u, v, w} V ↔ V.Models A := by
  rw [modelClass_def, mem_modelsFinEquations_iff, models_iff]

/-- Every `V.modelClass` is an equational variety. -/
theorem isEquationalVariety_modelClass (V : L.Variety) :
    IsEquationalVariety (modelClass.{u, v, w} V) := by
  rw [modelClass_def]
  exact isEquationalVariety_modelsFinEquations V.equations

/-- A variety `V` is *nontrivial* if it does not entail `x₀ ≈ x₁`. -/
def IsNontrivial (V : L.Variety) : Prop :=
  ¬ V.Entails (Term.var (0 : Fin 2)) (Term.var 1)

/-- Definitional equality for `Variety.IsNontrivial`. -/
theorem isNontrivial_def (V : L.Variety) :
    V.IsNontrivial = (¬ V.Entails (Term.var (0 : Fin 2)) (Term.var 1)) := by rfl

/-- Unfolding characterization of `Variety.IsNontrivial`. -/
@[simp, grind =] theorem isNontrivial_iff {V : L.Variety} :
    V.IsNontrivial ↔ ¬ V.Entails (Term.var (0 : Fin 2)) (Term.var 1) := by rfl

/-- A variety `V` is nontrivial if and only if it admits a nontrivial model in universe
`max u w`. -/
theorem isNontrivial_iff_exists_nontrivial_model {V : L.Variety} :
    V.IsNontrivial ↔
      ∃ (M : Type (max u w)) (_ : L.Structure M), V.Models M ∧ Nontrivial M := by
  rw [isNontrivial_iff, entails_fin_iff_forall_models.{u, v, w}]
  refine ⟨fun h ↦ ?_, fun ⟨M, _, hM, ⟨x, y, hne⟩⟩ hAll ↦ ?_⟩
  · push Not at h
    obtain ⟨M, str, hM, hnot⟩ := h
    rw [satisfiesEquation_iff] at hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    exact ⟨M, str, hM, ⟨⟨v 0, v 1, hv⟩⟩⟩
  · exact hne (satisfiesEquation_iff.mp (hAll M hM) ![x, y])

/-- Any single nontrivial model in any universe witnesses `V.IsNontrivial`. -/
theorem isNontrivial_of_model {V : L.Variety} {M : Type w} [L.Structure M]
    (hM : V.Models M) [hnt : Nontrivial M] : V.IsNontrivial := by
  obtain ⟨x, y, hne⟩ := hnt
  intro hent
  exact hne (satisfiesEquation_iff.mp (hent.satisfiesEquation hM) ![x, y])

end EntailsAndNontrivial

end Variety

/-! ### Idempotent Elements, Subuniverse Classes, Replica Congruences, and Mal'tsev Products -/

section IdempotentAndMaltsevProduct

open PaperLib.FirstOrder.Language.Congruence
  (equivClass mem_equivClass_iff self_mem_equivClass equivClass_mono)

variable {L : Language.{u, v}}

/-- An element `a : M` of an `L`-structure `M` is *idempotent* if `f(a, ..., a) = a` for every
function symbol `f` of `L`. -/
def IsIdempotentElem (L : Language.{u, v}) {M : Type w} [L.Structure M] (a : M) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n), Structure.funMap f (fun _ : Fin n ↦ a) = a

/-- Definitional equality for `IsIdempotentElem`. -/
theorem isIdempotentElem_def (L : Language.{u, v}) {M : Type w} [L.Structure M] (a : M) :
    IsIdempotentElem L a =
      ∀ {n : ℕ} (f : L.Functions n), Structure.funMap f (fun _ : Fin n ↦ a) = a := by rfl

/-- Unfolding characterization of `IsIdempotentElem`. -/
@[simp, grind =] theorem isIdempotentElem_iff {M : Type w} [L.Structure M] {a : M} :
    IsIdempotentElem L a ↔
      ∀ {n : ℕ} (f : L.Functions n), Structure.funMap f (fun _ : Fin n ↦ a) = a := by rfl

/-- An `L`-structure `M` is idempotent iff every element of `M` is idempotent. -/
theorem isIdempotentStructure_iff_forall_isIdempotentElem {M : Type w} [L.Structure M] :
    IsIdempotentStructure L M ↔ ∀ a : M, IsIdempotentElem L a := by
  rw [isIdempotentStructure_iff]
  exact ⟨fun h a _ f ↦ h f a, fun h _ f a ↦ h a f⟩

/-- An idempotent element `a : M` is fixed by every term evaluated constantly at `a`. -/
theorem IsIdempotentElem.realize_const {M : Type w} [L.Structure M] {a : M}
    (ha : IsIdempotentElem L a) {α : Type*} (t : L.Term α) :
    t.realize (fun _ ↦ a) = a := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rw [Term.realize_func]
    have hfun : (fun i ↦ (ts i).realize (fun _ ↦ a)) = fun _ ↦ a := funext ih
    rw [hfun]
    exact ha f

/-- First-order homomorphisms preserve idempotent elements. -/
theorem IsIdempotentElem.map {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {a : M} (ha : IsIdempotentElem L a) (φ : M →[L] N) :
    IsIdempotentElem L (φ a) := by
  intro n f
  have hcomp : (fun _ : Fin n ↦ φ a) = φ ∘ (fun _ : Fin n ↦ a) := rfl
  rw [hcomp, ← φ.map_fun, ha f]

/-- `IsSubuniverse L M (equivClass θ a)` holds iff `θ.quotMk a` is idempotent in `θ.Quotient`. -/
theorem isSubuniverse_equivClass_iff_isIdempotentElem_quotMk {M : Type w} [L.Structure M]
    {θ : L.Congruence M} {a : M} :
    IsSubuniverse L M (equivClass θ a) ↔ IsIdempotentElem L (θ.quotMk a) := by
  rw [isSubuniverse_iff, isIdempotentElem_iff]
  refine ⟨fun hsub n f ↦ ?_, fun hidem n f x hx ↦ ?_⟩
  · have hmem : Structure.funMap f (fun _ : Fin n ↦ a) ∈ equivClass θ a :=
      hsub f (fun _ ↦ a) fun _ ↦ self_mem_equivClass θ a
    rw [mem_equivClass_iff] at hmem
    have hcomp : (fun _ : Fin n ↦ θ.quotMk a) = θ.quotMk ∘ (fun _ : Fin n ↦ a) := rfl
    rw [hcomp, ← θ.quotMk.map_fun]
    exact θ.quotMk_eq_iff.mpr hmem
  · rw [mem_equivClass_iff, ← θ.quotMk_eq_iff, θ.quotMk.map_fun]
    have hcomp : θ.quotMk ∘ x = fun _ : Fin n ↦ θ.quotMk a :=
      funext fun i ↦ θ.quotMk_eq_iff.mpr (mem_equivClass_iff.mp (hx i))
    rw [hcomp]
    exact hidem f

/-- Compatibility bridge between `Congruence.equivClass` and `Congruence.classOf`. -/
theorem Congruence.equivClass_eq_classOf {M : Type w} [L.Structure M]
    (θ : L.Congruence M) (a : M) : equivClass θ a = θ.classOf a := by
  ext x
  simp [mem_equivClass_iff, Congruence.mem_classOf_iff]

namespace Variety

/-- The `W`-replica congruence `ϱ_W(M)` on `M`, the smallest congruence whose quotient models
`W`. -/
def replicaCong (W : L.Variety) (M : Type w) [L.Structure M] : L.Congruence M :=
  W.toQuasivariety.qCong ⊥

/-- Definitional equality for `Variety.replicaCong`. -/
theorem replicaCong_def (W : L.Variety) (M : Type w) [L.Structure M] :
    W.replicaCong M = W.toQuasivariety.qCong ⊥ := by rfl

/-- The quotient `M / replicaCong W M` always models `W`. -/
theorem replicaCong_models (W : L.Variety) (M : Type w) [L.Structure M] :
    W.Models (W.replicaCong M).Quotient := by
  rw [replicaCong_def]
  exact (W.toQuasivariety_models_iff _).mp (Quasivariety.qCong_models W.toQuasivariety ⊥)

/-- Minimality of `replicaCong W M`: `replicaCong W M ≤ θ` iff `θ.Quotient` models `W`. -/
@[simp, grind =] theorem replicaCong_le_iff {W : L.Variety} {M : Type w} [L.Structure M]
    {θ : L.Congruence M} : W.replicaCong M ≤ θ ↔ W.Models θ.Quotient := by
  refine ⟨fun hle ↦ ?_, fun hθ ↦ ?_⟩
  · let hq : (W.replicaCong M).Quotient →[L] θ.Quotient :=
      Congruence.lift (W.replicaCong M) θ.quotMk (hle.trans_eq θ.ker_quotMk.symm)
    have hsurj : Function.Surjective hq :=
      (Congruence.surjective_lift_iff (hle.trans_eq θ.ker_quotMk.symm)).mpr θ.quotMk_surjective
    exact (W.replicaCong_models M).of_surjective hq hsurj
  · rw [replicaCong_def]
    exact (Quasivariety.qCong_le_iff ((W.toQuasivariety_models_iff _).mpr hθ)).mpr bot_le

/-- Every homomorphism from `M` into a `W`-model factors through `W.replicaCong M`. -/
theorem replicaCong_le_ker {W : L.Variety} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {φ : M →[L] N} (hN : W.Models N) :
    W.replicaCong M ≤ Congruence.ker φ := by
  rw [replicaCong_def]
  exact Quasivariety.qCong_le_ker_of_models ((W.toQuasivariety_models_iff _).mpr hN) bot_le

/-- The Mal'tsev product `V ∘ W` of two varieties `V` and `W` over `L` in universe `w`,
consisting of all `L`-structures `A` every subalgebra class of whose `W`-replica congruence models
`V`. -/
def maltsevProduct (V W : L.Variety) : Set (Bundled.{w} L.Structure) :=
  {A : Bundled.{w} L.Structure |
    ∀ (a : A) (hsub : IsSubuniverse L A (equivClass (W.replicaCong A) a)),
      V.Models hsub.substructure}

/-- Definitional equality for `Variety.maltsevProduct`. -/
theorem maltsevProduct_def (V W : L.Variety) :
    maltsevProduct.{u, v, w} V W =
      {A : Bundled.{w} L.Structure |
        ∀ (a : A) (hsub : IsSubuniverse L A (equivClass (W.replicaCong A) a)),
          V.Models hsub.substructure} := by rfl

/-- Membership characterization for `Variety.maltsevProduct`. -/
@[simp, grind =] theorem mem_maltsevProduct_iff {V W : L.Variety}
    {A : Bundled.{w} L.Structure} :
    A ∈ maltsevProduct.{u, v, w} V W ↔
      ∀ (a : A) (hsub : IsSubuniverse L A (equivClass (W.replicaCong A) a)),
        V.Models hsub.substructure := by
  rw [maltsevProduct_def]; exact Iff.rfl

/-- Mal'tsev's congruence characterization: `A ∈ V ∘ W` iff there exists a congruence `θ` on `A`
with `A / θ ∈ W` such that every `θ`-class that is a subuniverse of `A` models `V`. -/
theorem mem_maltsevProduct_iff_exists_congruence {V W : L.Variety}
    {A : Bundled.{w} L.Structure} :
    A ∈ maltsevProduct.{u, v, w} V W ↔
      ∃ θ : L.Congruence A, W.Models θ.Quotient ∧
        ∀ (a : A) (hsub : IsSubuniverse L A (equivClass θ a)), V.Models hsub.substructure := by
  refine ⟨fun hA ↦ ⟨W.replicaCong A, W.replicaCong_models A,
    fun a hsub ↦ (mem_maltsevProduct_iff.mp hA) a hsub⟩, ?_⟩
  rintro ⟨θ, hθW, hθV⟩
  rw [mem_maltsevProduct_iff]
  intro a hsub_rep
  have hle : W.replicaCong A ≤ θ := replicaCong_le_iff.mpr hθW
  let qMap : (W.replicaCong A).Quotient →[L] θ.Quotient :=
    (W.replicaCong A).lift θ.quotMk (hle.trans_eq θ.ker_quotMk.symm)
  have hidem_rep : IsIdempotentElem L ((W.replicaCong A).quotMk a) :=
    isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mp hsub_rep
  have hidem_theta : IsIdempotentElem L (θ.quotMk a) := hidem_rep.map qMap
  have hsub_theta : IsSubuniverse L A (equivClass θ a) :=
    isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mpr hidem_theta
  let incl : hsub_rep.substructure →[L] hsub_theta.substructure :=
    { toFun := fun x ↦ ⟨x.val, by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure]
        have hx : x.val ∈ equivClass (W.replicaCong A) a := by
          simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using x.property
        exact equivClass_mono hle a hx⟩
      map_fun' := fun _ _ ↦ rfl
      map_rel' := fun _ _ h ↦ h }
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : hsub_theta.substructure ↦ z.val) h)
  exact (hθV a hsub_theta).of_injective incl hinj

/-- Closure of `maltsevProduct V W` under `L`-embeddings (and hence substructures). -/
theorem mem_maltsevProduct_of_embedding {V W : L.Variety} {A B : Bundled.{w} L.Structure}
    (hA : A ∈ maltsevProduct.{u, v, w} V W) (e : B ↪[L] A) :
    B ∈ maltsevProduct.{u, v, w} V W := by
  let θ : L.Congruence B := (W.replicaCong A).comap e.toHom
  have hθW : W.Models θ.Quotient := by
    let ψ : B →[L] (W.replicaCong A).Quotient := (W.replicaCong A).quotMk.comp e.toHom
    have hker : θ = Congruence.ker ψ := by
      ext x y
      simp [ψ, θ]
    let liftMap : θ.Quotient →[L] (W.replicaCong A).Quotient := θ.lift ψ hker.le
    have hinj : Function.Injective liftMap := (Congruence.injective_lift_iff hker.le).mpr hker
    exact (W.replicaCong_models A).of_injective liftMap hinj
  refine mem_maltsevProduct_iff_exists_congruence.mpr ⟨θ, hθW, fun b hsub_b ↦ ?_⟩
  have hidem_b : IsIdempotentElem L (θ.quotMk b) :=
    isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mp hsub_b
  have hidem_eb : IsIdempotentElem L ((W.replicaCong A).quotMk (e b)) := by
    rw [isIdempotentElem_iff]
    intro n f
    have h1 := (isIdempotentElem_iff.mp hidem_b) f
    have h2 : (W.replicaCong A).quotMk (Structure.funMap f (fun _ ↦ e b)) =
        (W.replicaCong A).quotMk (e b) := by
      have hcomp0 : (fun _ : Fin n ↦ e b) = e.toHom ∘ (fun _ ↦ b) := rfl
      rw [hcomp0, ← e.toHom.map_fun]
      have hrel : θ (Structure.funMap f (fun _ ↦ b)) b := by
        rw [← θ.quotMk_eq_iff, θ.quotMk.map_fun]
        exact h1
      exact (W.replicaCong A).quotMk_eq_iff.mpr hrel
    have hcomp : (fun _ : Fin n ↦ (W.replicaCong A).quotMk (e b)) =
        (W.replicaCong A).quotMk ∘ (fun _ ↦ e b) := rfl
    rw [hcomp, ← (W.replicaCong A).quotMk.map_fun, h2]
  have hsub_eb : IsSubuniverse L A (equivClass (W.replicaCong A) (e b)) :=
    isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mpr hidem_eb
  let embSub : hsub_b.substructure →[L] hsub_eb.substructure :=
    { toFun := fun x ↦ ⟨e x.val, by
        rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, mem_equivClass_iff]
        have hx : x.val ∈ equivClass θ b := by
          simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using x.property
        exact (Congruence.comap_rel e.toHom (W.replicaCong A)).mp
          (mem_equivClass_iff.mp hx)⟩
      map_fun' := fun f x ↦ Subtype.ext (e.toHom.map_fun f (fun i ↦ (x i).val))
      map_rel' := fun r x h ↦ (e.map_rel' r (fun i ↦ (x i).val)).mpr h }
  have hinj : Function.Injective embSub := fun _ _ h ↦
    Subtype.ext (e.injective (congrArg (fun z : hsub_eb.substructure ↦ z.val) h))
  exact ((mem_maltsevProduct_iff.mp hA) (e b) hsub_eb).of_injective embSub hinj

/-- **Mal'tsev (1967, Th. 1)**: `maltsevProduct V W` is closed under `classS`. -/
theorem classS_maltsevProduct_subset (V W : L.Variety) :
    classS (maltsevProduct.{u, v, w} V W) ⊆ maltsevProduct.{u, v, w} V W := by
  rintro B ⟨A, hA, ⟨e⟩⟩
  exact mem_maltsevProduct_of_embedding hA e

/-- Closure of `maltsevProduct V W` under indexed direct products over `ι : Type w`. -/
theorem pi_mem_maltsevProduct {V W : L.Variety} {ι : Type w}
    {A : ι → Bundled.{w} L.Structure} (hA : ∀ i, A i ∈ maltsevProduct.{u, v, w} V W) :
    Bundled.of (c := L.Structure) (∀ i, A i) ∈ maltsevProduct.{u, v, w} V W := by
  classical
  let θ : L.Congruence (∀ i, A i) :=
    ⨅ i, (W.replicaCong (A i)).comap (Hom.proj L (fun j ↦ (A j : Type w)) i)
  have hθ_rel : ∀ {x y : ∀ i, A i}, θ x y ↔ ∀ i, W.replicaCong (A i) (x i) (y i) := by
    intro x y
    simp only [θ, Congruence.iInf_rel, Congruence.comap_rel, Hom.proj_apply]
  have hθW : W.Models θ.Quotient := by
    let ψ : (∀ i, A i) →[L] ∀ i, (W.replicaCong (A i)).Quotient :=
      Hom.pi fun i ↦ ((W.replicaCong (A i)).quotMk).comp (Hom.proj L (fun j ↦ (A j : Type w)) i)
    have hker : θ = Congruence.ker ψ := by
      ext x y
      simp only [Congruence.ker_rel, funext_iff, ψ, Hom.pi_apply, Hom.comp_apply,
        Hom.proj_apply, Congruence.quotMk_eq_iff, hθ_rel]
    have hprodW : W.Models (∀ i, (W.replicaCong (A i)).Quotient) :=
      Models.pi fun i ↦ W.replicaCong_models (A i)
    let liftMap : θ.Quotient →[L] ∀ i, (W.replicaCong (A i)).Quotient := θ.lift ψ hker.le
    have hinj : Function.Injective liftMap := (Congruence.injective_lift_iff hker.le).mpr hker
    exact hprodW.of_injective liftMap hinj
  refine mem_maltsevProduct_iff_exists_congruence.mpr ⟨θ, hθW, fun x hsub_x ↦ ?_⟩
  have hsub_i : ∀ i : ι, IsSubuniverse L (A i) (equivClass (W.replicaCong (A i)) (x i)) := by
    intro i
    rw [isSubuniverse_iff]
    intro n f u hu
    let y : Fin n → ∀ i, A i := fun j ↦ Function.update x i (u j)
    have hy : ∀ j : Fin n, y j ∈ equivClass θ x := fun j ↦ by
      rw [mem_equivClass_iff, hθ_rel]
      intro k
      by_cases hki : k = i
      · subst hki
        simpa [y] using mem_equivClass_iff.mp (hu j)
      · simp [y, hki, (W.replicaCong (A k)).refl]
    have hfun := (isSubuniverse_iff.mp hsub_x) f y hy
    rw [mem_equivClass_iff, hθ_rel] at hfun
    have hfi : (Structure.funMap f y) i = Structure.funMap f u := by
      change Structure.funMap f (fun j ↦ y j i) = Structure.funMap f u
      congr 1
      ext j
      simp [y]
    rw [mem_equivClass_iff, ← hfi]
    exact hfun i
  let πSub : hsub_x.substructure →[L] ∀ i : ι, (hsub_i i).substructure :=
    Hom.pi fun i ↦
      { toFun := fun z ↦ ⟨z.val i, by
          rw [← SetLike.mem_coe, IsSubuniverse.coe_substructure, mem_equivClass_iff]
          have hz0 : z.val ∈ equivClass θ x := by
            simpa only [← SetLike.mem_coe, IsSubuniverse.coe_substructure] using z.property
          have hz := mem_equivClass_iff.mp hz0
          exact (hθ_rel.mp hz) i⟩
        map_fun' := fun _ _ ↦ rfl
        map_rel' := fun _ _ h ↦ h i }
  have hinj : Function.Injective πSub := by
    intro z₁ z₂ h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  exact (Models.pi fun i ↦ (mem_maltsevProduct_iff.mp (hA i)) (x i) (hsub_i i)).of_injective
    πSub hinj

/-- **Mal'tsev (1967, Th. 2)**: `maltsevProduct V W` is closed under `classP`. -/
theorem classP_maltsevProduct_subset (V W : L.Variety) :
    classP (maltsevProduct.{u, v, w} V W) ⊆ maltsevProduct.{u, v, w} V W := by
  rintro B ⟨ι, A, hA, ⟨e⟩⟩
  exact mem_maltsevProduct_of_embedding (pi_mem_maltsevProduct hA) e.toEmbedding

/-- `HSP(V ∘ W) = H(V ∘ W)` because `V ∘ W` is closed under `S` and `P`. -/
theorem classH_maltsevProduct_eq_classHSP (V W : L.Variety) :
    classH (maltsevProduct.{u, v, w} V W) = classHSP (maltsevProduct.{u, v, w} V W) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact classH_mono ((subset_classP _).trans (subset_classS _))
  · rw [classHSP_def]
    exact classH_mono ((classS_mono (classP_maltsevProduct_subset V W)).trans
      (classS_maltsevProduct_subset V W))

/-- **Mal'tsev closure criterion**: over an algebraic language `L`, `maltsevProduct V W` is an
equational variety iff it is closed under `classH`. -/
theorem isEquationalVariety_maltsevProduct_iff_classH [L.IsAlgebraic] (V W : L.Variety) :
    IsEquationalVariety (maltsevProduct.{u, v, max u w} V W) ↔
      classH (maltsevProduct.{u, v, max u w} V W) ⊆ maltsevProduct.{u, v, max u w} V W := by
  rw [isEquationalVariety_iff_closed]
  exact ⟨fun h ↦ h.1, fun hH ↦
    ⟨hH, classS_maltsevProduct_subset V W, classP_maltsevProduct_subset V W⟩⟩

/-- Quotient characterization of `classH`-closure for `maltsevProduct V W`. -/
theorem classH_maltsevProduct_subset_iff_quotient [L.IsAlgebraic] (V W : L.Variety) :
    classH (maltsevProduct.{u, v, w} V W) ⊆ maltsevProduct.{u, v, w} V W ↔
      ∀ A ∈ maltsevProduct.{u, v, w} V W, ∀ θ : L.Congruence A,
        Bundled.of (c := L.Structure) θ.Quotient ∈ maltsevProduct.{u, v, w} V W := by
  refine ⟨fun hH A hA θ ↦ hH (mem_classH_of_surjective hA θ.quotMk θ.quotMk_surjective), ?_⟩
  rintro hq B ⟨A, hA, φ, hφ⟩
  let e : (Congruence.ker φ).Quotient ≃[L] B := Congruence.quotientKerEquivOfSurjective φ hφ
  exact mem_maltsevProduct_of_embedding (hq A hA (Congruence.ker φ)) e.symm.toEmbedding

end Variety

end IdempotentAndMaltsevProduct

/-! ### Idempotent Varieties, Term Idempotents, Constant Terms, and Regularizations -/

namespace Variety

section TermIdempotentAndRegular

variable {L : Language.{u, v}}

/-- A variety `V` is *idempotent* if it entails `ω(x₀, ..., x₀) ≈ x₀` for every operation symbol
`ω`. -/
def IsIdempotent (V : L.Variety) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n),
    V.Entails (Term.func f (fun _ : Fin n ↦ Term.var (0 : Fin 1))) (Term.var 0)

/-- Definitional equality for `Variety.IsIdempotent`. -/
theorem isIdempotent_def (V : L.Variety) :
    V.IsIdempotent =
      ∀ {n : ℕ} (f : L.Functions n),
        V.Entails (Term.func f (fun _ : Fin n ↦ Term.var (0 : Fin 1))) (Term.var 0) := by rfl

/-- Unfolding characterization of `Variety.IsIdempotent`. -/
@[simp, grind =] theorem isIdempotent_iff {V : L.Variety} :
    V.IsIdempotent ↔
      ∀ {n : ℕ} (f : L.Functions n),
        V.Entails (Term.func f (fun _ : Fin n ↦ Term.var (0 : Fin 1))) (Term.var 0) := by rfl

/-- Every model of an idempotent variety is an idempotent structure. -/
theorem IsIdempotent.isIdempotentStructure {V : L.Variety} (hV : V.IsIdempotent)
    {M : Type w} [L.Structure M] (hM : V.Models M) : IsIdempotentStructure L M := by
  rw [isIdempotentStructure_iff]
  intro n f x
  have hsat := ((isIdempotent_iff.mp hV) f).satisfiesEquation hM
  simpa using satisfiesEquation_iff.mp hsat ![x]

/-- Characterization of idempotent varieties via idempotence of all models in universe
`max u w`. -/
theorem isIdempotent_iff_forall_models {V : L.Variety} :
    V.IsIdempotent ↔
      ∀ (M : Type (max u w)) [L.Structure M], V.Models M → IsIdempotentStructure L M := by
  refine ⟨fun hV M _ hM ↦ hV.isIdempotentStructure hM, fun hAll ↦ ?_⟩
  rw [isIdempotent_iff]
  intro n f
  rw [entails_fin_iff_forall_models.{u, v, w}]
  intro M _ hM
  rw [satisfiesEquation_iff]
  intro v
  simpa using (isIdempotentStructure_iff.mp (hAll M hM)) f (v 0)

/-- A term `t : L.Term α` is a *term idempotent* of `V` if `V` entails `ω(t, ..., t) ≈ t` for
every operation symbol `ω`. -/
def IsTermIdempotent (V : L.Variety) {α : Type u'} (t : L.Term α) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n), V.Entails (Term.func f (fun _ : Fin n ↦ t)) t

/-- Definitional equality for `Variety.IsTermIdempotent`. -/
theorem isTermIdempotent_def (V : L.Variety) {α : Type u'} (t : L.Term α) :
    V.IsTermIdempotent t =
      ∀ {n : ℕ} (f : L.Functions n), V.Entails (Term.func f (fun _ : Fin n ↦ t)) t := by rfl

/-- Unfolding characterization of `Variety.IsTermIdempotent`. -/
@[simp, grind =] theorem isTermIdempotent_iff {V : L.Variety} {α : Type u'} {t : L.Term α} :
    V.IsTermIdempotent t ↔
      ∀ {n : ℕ} (f : L.Functions n), V.Entails (Term.func f (fun _ : Fin n ↦ t)) t := by rfl

/-- Substitution closure: if `t` is a term idempotent of `V`, then so is `t.subst σ`. -/
theorem IsTermIdempotent.subst {V : L.Variety} {α : Type u'} {β : Type w'} {t : L.Term α}
    (ht : V.IsTermIdempotent t) (σ : α → L.Term β) : V.IsTermIdempotent (t.subst σ) := by
  rw [isTermIdempotent_iff]
  intro n f
  simpa [Term.subst] using ((isTermIdempotent_iff.mp ht) f).subst σ

/-- Variable relabelling preserves term idempotents. -/
theorem IsTermIdempotent.relabel {V : L.Variety} {α : Type u'} {β : Type w'} {t : L.Term α}
    (ht : V.IsTermIdempotent t) (g : α → β) : V.IsTermIdempotent (t.relabel g) := by
  rw [Term.relabel_eq_subst]
  exact ht.subst (Term.var ∘ g)

/-- Term idempotence is preserved under `V`-entailed equivalence. -/
theorem IsTermIdempotent.of_entails {V : L.Variety} {α : Type u'} {t₁ t₂ : L.Term α}
    (ht : V.IsTermIdempotent t₁) (heq : V.Entails t₁ t₂) : V.IsTermIdempotent t₂ := by
  rw [isTermIdempotent_iff]
  intro n f
  exact (Entails.func f fun _ ↦ heq.symm).trans (((isTermIdempotent_iff.mp ht) f).trans heq)

/-- Every realization of a term idempotent of `V` in a model of `V` is an idempotent element. -/
theorem IsTermIdempotent.isIdempotentElem_realize {V : L.Variety} {α : Type u'} {t : L.Term α}
    (ht : V.IsTermIdempotent t) {M : Type w} [L.Structure M] (hM : V.Models M) (v : α → M) :
    IsIdempotentElem L (t.realize v) := by
  rw [isIdempotentElem_iff]
  intro n f
  have hsat := ((isTermIdempotent_iff.mp ht) f).satisfiesEquation hM
  simpa using satisfiesEquation_iff.mp hsat v

/-- Semantic characterization of term idempotents in `max u u' w`. -/
theorem isTermIdempotent_iff_forall_models {V : L.Variety} {α : Type u'} {t : L.Term α} :
    V.IsTermIdempotent t ↔
      ∀ (M : Type (max u u' w)) [L.Structure M],
        V.Models M → ∀ v : α → M, IsIdempotentElem L (t.realize v) := by
  refine ⟨fun ht M _ hM v ↦ ht.isIdempotentElem_realize hM v, fun hAll ↦ ?_⟩
  rw [isTermIdempotent_iff]
  intro n f
  rw [entails_iff_forall_models.{u, v, w, u'}]
  intro M _ hM
  rw [satisfiesEquation_iff]
  intro v
  simpa using isIdempotentElem_iff.mp (hAll M hM v) f

/-- On `FreeAlgebra V.modelClass α`, `quotMk _ _ t` is idempotent iff `t` is a term idempotent
of `V`. -/
theorem isTermIdempotent_iff_freeAlgebra_quotMk {V : L.Variety}
    {α : Type (max u w)} {t : L.Term α} :
    V.IsTermIdempotent t ↔
      IsIdempotentElem L (FreeAlgebra.quotMk (modelClass.{u, v, max u w} V) α t) := by
  refine ⟨fun ht ↦ ?_, fun hidem ↦ ?_⟩
  · rw [isIdempotentElem_iff]
    intro n f
    have hmod : V.Models (FreeAlgebra (modelClass.{u, v, max u w} V) α) := fun e he ↦
      FreeAlgebra.satisfiesEquation_of_equationalCongruence α
        (equationalCongruence_rel.mpr fun _ hA ↦ (mem_modelClass_iff.mp hA) e he)
    have hsat := ((isTermIdempotent_iff.mp ht) f).satisfiesEquation hmod
    have hv := satisfiesEquation_iff.mp hsat (FreeAlgebra.iot (modelClass.{u, v, max u w} V) α)
    rw [Term.realize_func, FreeAlgebra.realize_iot] at hv
    exact hv
  · rw [isTermIdempotent_iff]
    intro n f
    rw [entails_iff_forall_models.{u, v, w, max u w}]
    intro M _ hM
    have hrel : equationalCongruence (modelClass.{u, v, max u w} V) α
        (Term.func f fun _ ↦ t) t := by
      rw [← FreeAlgebra.quotMk_eq_iff, ← FreeAlgebra.funMap_quotMk]
      exact (isIdempotentElem_iff.mp hidem) f
    exact equationalCongruence_rel.mp hrel (Bundled.of (c := L.Structure) M)
      (mem_modelClass_iff.mpr hM)

/-- Every term of an idempotent variety is a term idempotent. -/
theorem IsIdempotent.isTermIdempotent {V : L.Variety} (hV : V.IsIdempotent) {α : Type u'}
    (t : L.Term α) : V.IsTermIdempotent t := by
  rw [isTermIdempotent_iff]
  intro n f
  simpa using ((isIdempotent_iff.mp hV) f).subst (fun _ ↦ t)

/-- A variety is idempotent iff every variable is a term idempotent. -/
theorem isIdempotent_iff_isTermIdempotent_var {V : L.Variety} {α : Type u'} [Nonempty α] :
    V.IsIdempotent ↔ ∃ a : α, V.IsTermIdempotent (Term.var a : L.Term α) := by
  refine ⟨fun hV ↦ let ⟨a⟩ := ‹Nonempty α›; ⟨a, hV.isTermIdempotent _⟩, ?_⟩
  rintro ⟨a, ha⟩
  rw [isIdempotent_iff]
  intro n f
  simpa using ((isTermIdempotent_iff.mp ha) f).subst (fun _ ↦ Term.var (0 : Fin 1))

/-- A term `t : L.Term α` is *constant* in `V` if `V` entails `t(x) ≈ t(y)` for disjoint
renamings of its variables. -/
def IsConstantTerm (V : L.Variety) {α : Type u'} (t : L.Term α) : Prop :=
  V.Entails (t.relabel Sum.inl) (t.relabel Sum.inr)

/-- Definitional equality for `Variety.IsConstantTerm`. -/
theorem isConstantTerm_def (V : L.Variety) {α : Type u'} (t : L.Term α) :
    V.IsConstantTerm t = V.Entails (t.relabel Sum.inl) (t.relabel Sum.inr) := by rfl

/-- Unfolding characterization of `Variety.IsConstantTerm`. -/
@[simp, grind =] theorem isConstantTerm_iff {V : L.Variety} {α : Type u'} {t : L.Term α} :
    V.IsConstantTerm t ↔ V.Entails (t.relabel Sum.inl) (t.relabel Sum.inr) := by rfl

/-- Substituting two arbitrary assignments into a constant term yields `V`-entailed terms. -/
theorem IsConstantTerm.subst {V : L.Variety} {α : Type u'} {β : Type w'} {t : L.Term α}
    (ht : V.IsConstantTerm t) (σ₁ σ₂ : α → L.Term β) :
    V.Entails (t.subst σ₁) (t.subst σ₂) := by
  have hs := (isConstantTerm_iff.mp ht).subst (Sum.elim σ₁ σ₂)
  simpa only [Term.relabel_eq_subst, Term.subst_subst, Term.subst, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr] using hs

/-- Substitution characterization of constant terms across all `α`-term assignments into `L.Term β`
(`β : Type u'`). -/
theorem isConstantTerm_iff_forall_subst {V : L.Variety} {α : Type u'} {t : L.Term α} :
    V.IsConstantTerm t ↔
      ∀ {β : Type u'} (σ₁ σ₂ : α → L.Term β), V.Entails (t.subst σ₁) (t.subst σ₂) := by
  refine ⟨fun ht _ σ₁ σ₂ ↦ ht.subst σ₁ σ₂, fun h ↦ ?_⟩
  rw [isConstantTerm_iff, Term.relabel_eq_subst, Term.relabel_eq_subst]
  exact h (Term.var ∘ Sum.inl) (Term.var ∘ Sum.inr)

/-- Semantic characterization of constant terms over models in universe `max u u' w`. -/
theorem isConstantTerm_iff_forall_models {V : L.Variety} {α : Type u'} {t : L.Term α} :
    V.IsConstantTerm t ↔
      ∀ (M : Type (max u u' w)) [L.Structure M],
        V.Models M → ∀ u v : α → M, t.realize u = t.realize v := by
  rw [isConstantTerm_iff, entails_iff_forall_models.{u, v, w, u'}]
  refine ⟨fun h M _ hM u v ↦ ?_, fun h M _ hM ↦ ?_⟩
  · have hsat := satisfiesEquation_iff.mp (h M hM) (Sum.elim u v)
    simpa only [Term.realize_relabel, Function.comp_def, Sum.elim_inl, Sum.elim_inr] using hsat
  · rw [satisfiesEquation_iff]
    intro s
    simpa only [Term.realize_relabel] using h M hM (s ∘ Sum.inl) (s ∘ Sum.inr)

/-- A constant term evaluated in any model of `V` takes the same value on all valuations. -/
theorem IsConstantTerm.realize_eq {V : L.Variety} {α : Type u'} {t : L.Term α}
    (ht : V.IsConstantTerm t) {M : Type w} [L.Structure M] (hM : V.Models M) (u v : α → M) :
    t.realize u = t.realize v := by
  have hsat := satisfiesEquation_iff.mp ((isConstantTerm_iff.mp ht).satisfiesEquation hM)
    (Sum.elim u v)
  simpa only [Term.realize_relabel, Function.comp_def, Sum.elim_inl, Sum.elim_inr] using hsat

/-- Being a constant term is preserved under `V`-entailed equivalence. -/
theorem IsConstantTerm.of_entails {V : L.Variety} {α : Type u'} {t₁ t₂ : L.Term α}
    (ht : V.IsConstantTerm t₁) (heq : V.Entails t₁ t₂) : V.IsConstantTerm t₂ :=
  (heq.relabel Sum.inl).symm.trans ((isConstantTerm_iff.mp ht).trans (heq.relabel Sum.inr))

/-- Variable relabelling preserves constant terms. -/
theorem IsConstantTerm.relabel {V : L.Variety} {α : Type u'} {β : Type w'} {t : L.Term α}
    (ht : V.IsConstantTerm t) (g : α → β) : V.IsConstantTerm (t.relabel g) := by
  rw [isConstantTerm_iff, Term.relabel_relabel, Term.relabel_relabel,
    Term.relabel_eq_subst, Term.relabel_eq_subst]
  exact ht.subst (Term.var ∘ Sum.inl ∘ g) (Term.var ∘ Sum.inr ∘ g)

/-- Syntactic substitution preserves constant terms. -/
theorem IsConstantTerm.subst_term {V : L.Variety} {α : Type u'} {β : Type w'} {t : L.Term α}
    (ht : V.IsConstantTerm t) (σ : α → L.Term β) : V.IsConstantTerm (t.subst σ) := by
  rw [isConstantTerm_iff, Term.relabel_eq_subst, Term.relabel_eq_subst,
    Term.subst_subst, Term.subst_subst]
  exact ht.subst _ _

end TermIdempotentAndRegular

end Variety

/-! ### Regular Equations, Plural Signatures, and Regularizations -/

section RegularAndPlural

variable {L : Language.{u, v}}

/-- An equation `t₁ ≈ t₂` is *regular* if `t₁` and `t₂` contain the exact same set of variables. -/
def IsRegularEquation {α : Type u'} (t₁ t₂ : L.Term α) : Prop :=
  t₁.varSet = t₂.varSet

/-- Definitional equality for `IsRegularEquation`. -/
theorem isRegularEquation_def {α : Type u'} (t₁ t₂ : L.Term α) :
    IsRegularEquation t₁ t₂ = (t₁.varSet = t₂.varSet) := by rfl

/-- Unfolding characterization of `IsRegularEquation`. -/
@[simp, grind =] theorem isRegularEquation_iff {α : Type u'} {t₁ t₂ : L.Term α} :
    IsRegularEquation t₁ t₂ ↔ t₁.varSet = t₂.varSet := by rfl

/-- Decidable `Finset` characterization of `IsRegularEquation`. -/
theorem isRegularEquation_iff_varFinset_eq {α : Type u'} [DecidableEq α] {t₁ t₂ : L.Term α} :
    IsRegularEquation t₁ t₂ ↔ t₁.varFinset = t₂.varFinset := by
  rw [isRegularEquation_iff, ← Term.coe_varFinset, ← Term.coe_varFinset, Finset.coe_inj]

/-- Reflexivity of `IsRegularEquation`. -/
theorem IsRegularEquation.refl {α : Type u'} (t : L.Term α) : IsRegularEquation t t := by
  rw [isRegularEquation_iff]

/-- Symmetry of `IsRegularEquation`. -/
theorem IsRegularEquation.symm {α : Type u'} {t₁ t₂ : L.Term α} (h : IsRegularEquation t₁ t₂) :
    IsRegularEquation t₂ t₁ :=
  isRegularEquation_iff.mpr (isRegularEquation_iff.mp h).symm

/-- Transitivity of `IsRegularEquation`. -/
theorem IsRegularEquation.trans {α : Type u'} {t₁ t₂ t₃ : L.Term α}
    (h₁ : IsRegularEquation t₁ t₂) (h₂ : IsRegularEquation t₂ t₃) : IsRegularEquation t₁ t₃ :=
  isRegularEquation_iff.mpr ((isRegularEquation_iff.mp h₁).trans (isRegularEquation_iff.mp h₂))

/-- Regularity of equations is preserved under variable relabelling. -/
theorem IsRegularEquation.relabel {α : Type u'} {β : Type w'} {t₁ t₂ : L.Term α}
    (h : IsRegularEquation t₁ t₂) (g : α → β) :
    IsRegularEquation (t₁.relabel g) (t₂.relabel g) := by
  rw [isRegularEquation_iff, Term.varSet_relabel, Term.varSet_relabel,
    isRegularEquation_iff.mp h]

/-- Regularity of equations is preserved under syntactic term substitution. -/
theorem IsRegularEquation.subst {α : Type u'} {β : Type w'} {t₁ t₂ : L.Term α}
    (h : IsRegularEquation t₁ t₂) (σ : α → L.Term β) :
    IsRegularEquation (t₁.subst σ) (t₂.subst σ) := by
  rw [isRegularEquation_iff, Term.varSet_subst, Term.varSet_subst,
    isRegularEquation_iff.mp h]

/-- A language `L` is *plural* if it has no nullary function symbols and has at least one
function symbol of arity `≥ 2`. -/
def IsPlural (L : Language.{u, v}) : Prop :=
  IsEmpty (L.Functions 0) ∧ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (L.Functions n)

/-- Definitional equality for `IsPlural`. -/
theorem isPlural_def (L : Language.{u, v}) :
    IsPlural L = (IsEmpty (L.Functions 0) ∧ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (L.Functions n)) := by
  rfl

/-- Unfolding characterization of `IsPlural`. -/
@[simp, grind =] theorem isPlural_iff {L : Language.{u, v}} :
    IsPlural L ↔ IsEmpty (L.Functions 0) ∧ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (L.Functions n) := by rfl

/-- Every plural language has no nullary function symbols. -/
theorem IsPlural.isEmpty_zero (hL : IsPlural L) : IsEmpty (L.Functions 0) :=
  (isPlural_iff.mp hL).1

/-- Every plural language admits a binary term containing both variables `0` and `1`. -/
theorem IsPlural.exists_binary_term (hL : IsPlural L) :
    ∃ t : L.Term (Fin 2), (0 : Fin 2) ∈ t.varSet ∧ (1 : Fin 2) ∈ t.varSet := by
  obtain ⟨_, n, hn, ⟨f⟩⟩ := isPlural_iff.mp hL
  let t : L.Term (Fin 2) :=
    Term.func f fun i : Fin n ↦ if i.val = 0 then Term.var 0 else Term.var 1
  refine ⟨t, ?_, ?_⟩
  · rw [Term.varSet_func, Set.mem_iUnion]
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [Term.varSet_var]
  · rw [Term.varSet_func, Set.mem_iUnion]
    refine ⟨⟨1, by omega⟩, ?_⟩
    simp [Term.varSet_var]

namespace Variety

/-- A variety `V` is *regular* if every finitary identity entailed by `V` is regular. -/
def IsRegular (V : L.Variety) : Prop :=
  ∀ {n : ℕ} (t₁ t₂ : L.Term (Fin n)), V.Entails t₁ t₂ → IsRegularEquation t₁ t₂

/-- Definitional equality for `Variety.IsRegular`. -/
theorem isRegular_def (V : L.Variety) :
    V.IsRegular =
      ∀ {n : ℕ} (t₁ t₂ : L.Term (Fin n)), V.Entails t₁ t₂ → IsRegularEquation t₁ t₂ := by rfl

/-- Unfolding characterization of `Variety.IsRegular`. -/
@[simp, grind =] theorem isRegular_iff {V : L.Variety} :
    V.IsRegular ↔
      ∀ {n : ℕ} (t₁ t₂ : L.Term (Fin n)), V.Entails t₁ t₂ → IsRegularEquation t₁ t₂ := by rfl

/-- Every identity (over an arbitrary variable type `α`) entailed by a regular variety is
regular. -/
theorem IsRegular.entails {V : L.Variety} (hV : V.IsRegular) {α : Type u'} {t₁ t₂ : L.Term α}
    (h : V.Entails t₁ t₂) : IsRegularEquation t₁ t₂ := by
  classical
  by_contra hne
  rw [isRegularEquation_iff] at hne
  have hex : (∃ a ∈ t₁.varSet, a ∉ t₂.varSet) ∨ (∃ a ∈ t₂.varSet, a ∉ t₁.varSet) := by
    by_contra hnot
    push Not at hnot
    exact hne (Set.Subset.antisymm hnot.1 hnot.2)
  have drop : ∀ {s₁ s₂ : L.Term α}, V.Entails s₁ s₂ →
      (∃ a ∈ s₁.varSet, a ∉ s₂.varSet) → False := by
    intro s₁ s₂ hs ⟨a₀, ha₁, ha₂⟩
    let g : α → Fin 2 := fun a ↦ if a = a₀ then 0 else 1
    have hreg := (isRegular_iff.mp hV) (s₁.relabel g) (s₂.relabel g) (hs.relabel g)
    rw [isRegularEquation_iff, Term.varSet_relabel, Term.varSet_relabel] at hreg
    have hmem : (0 : Fin 2) ∈ g '' s₁.varSet := ⟨a₀, ha₁, by simp [g]⟩
    rw [hreg] at hmem
    obtain ⟨b, hb, hgb⟩ := hmem
    simp only [g] at hgb
    split_ifs at hgb with hba
    · exact ha₂ (hba ▸ hb)
    · exact absurd hgb (by decide)
  rcases hex with h1 | h2
  · exact drop h h1
  · exact drop h.symm h2

/-- A variety `V` is *strongly irregular* if it entails a binary identity `t(x₀, x₁) ≈ x₀` where
both `x₀` and `x₁` occur in `t`. -/
def IsStronglyIrregular (V : L.Variety) : Prop :=
  ∃ t : L.Term (Fin 2), (0 : Fin 2) ∈ t.varSet ∧ (1 : Fin 2) ∈ t.varSet ∧
    V.Entails t (Term.var 0)

/-- Definitional equality for `Variety.IsStronglyIrregular`. -/
theorem isStronglyIrregular_def (V : L.Variety) :
    V.IsStronglyIrregular =
      (∃ t : L.Term (Fin 2), (0 : Fin 2) ∈ t.varSet ∧ (1 : Fin 2) ∈ t.varSet ∧
        V.Entails t (Term.var 0)) := by rfl

/-- Unfolding characterization of `Variety.IsStronglyIrregular`. -/
@[simp, grind =] theorem isStronglyIrregular_iff {V : L.Variety} :
    V.IsStronglyIrregular ↔
      ∃ t : L.Term (Fin 2), (0 : Fin 2) ∈ t.varSet ∧ (1 : Fin 2) ∈ t.varSet ∧
        V.Entails t (Term.var 0) := by rfl

/-- No strongly irregular variety is regular. -/
theorem IsStronglyIrregular.not_isRegular {V : L.Variety} (hV : V.IsStronglyIrregular) :
    ¬ V.IsRegular := by
  obtain ⟨t, _, h1, ht⟩ := isStronglyIrregular_iff.mp hV
  intro hreg
  have heq := isRegularEquation_iff.mp ((isRegular_iff.mp hreg) t (Term.var 0) ht)
  rw [heq, Term.varSet_var, Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

/-- Every equational derivation from a set of regular equations preserves `Term.varSet`. -/
theorem derives_regularEquations_varSet_eq {E : Set L.FinEquation}
    (hE : ∀ e ∈ E, IsRegularEquation e.2.1 e.2.2) {α : Type u'} {t₁ t₂ : L.Term α}
    (hd : Derives E t₁ t₂) : t₁.varSet = t₂.varSet := by
  induction hd with
  | of_mem he σ => exact isRegularEquation_iff.mp ((hE _ he).subst σ)
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | func f _ ih => simp only [Term.varSet_func]; congr 1; funext i; exact ih i

/-- Every equational derivation from a set of regular equations preserves `Term.varFinset`. -/
theorem derives_regularEquations_varFinset_eq {E : Set L.FinEquation} {α : Type u'}
    [DecidableEq α] (hE : ∀ e ∈ E, IsRegularEquation e.2.1 e.2.2) {t₁ t₂ : L.Term α}
    (hd : Derives E t₁ t₂) : t₁.varFinset = t₂.varFinset := by
  apply Finset.coe_injective
  rw [Term.coe_varFinset, Term.coe_varFinset]
  exact derives_regularEquations_varSet_eq hE hd

/-- The variety `tauSemilattice L` defined by all regular finitary equations of language `L`. -/
def tauSemilattice (L : Language.{u, v}) : L.Variety :=
  ⟨{e : L.FinEquation | IsRegularEquation e.2.1 e.2.2}⟩

/-- Definitional equality for `Variety.tauSemilattice`. -/
theorem tauSemilattice_def (L : Language.{u, v}) :
    tauSemilattice L = ⟨{e : L.FinEquation | IsRegularEquation e.2.1 e.2.2}⟩ := by rfl

/-- Membership in the defining axioms of `tauSemilattice L`. -/
@[simp, grind =] theorem mem_tauSemilattice_equations_iff {e : L.FinEquation} :
    e ∈ (tauSemilattice L).equations ↔ IsRegularEquation e.2.1 e.2.2 := by
  rw [tauSemilattice_def]; exact Iff.rfl

private def closedDescend {α : Type u'} :
    ∀ (t : L.Term α), t.varSet = ∅ → L.Term (Fin 0)
  | Term.var a, ht => False.elim <| by
      have ha : a ∈ (Term.var a : L.Term α).varSet := by simp [Term.varSet_var]
      rw [ht] at ha
      exact ha
  | Term.func f ts, ht =>
      Term.func f fun i ↦ closedDescend (ts i) (by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hmem : x ∈ (Term.func f ts).varSet := by
          rw [Term.varSet_func]
          exact Set.mem_iUnion.mpr ⟨i, hx⟩
        rw [ht] at hmem
        exact hmem)

private lemma subst_closedDescend {α : Type u'} (t : L.Term α) (ht : t.varSet = ∅)
    (σ : α → L.Term (Fin 0)) : t.subst σ = closedDescend t ht := by
  induction t with
  | var a =>
      exfalso
      have ha : a ∈ (Term.var a : L.Term α).varSet := by simp [Term.varSet_var]
      rw [ht] at ha
      exact ha
  | func f ts ih =>
      simp only [Term.subst, closedDescend]
      exact congrArg (Term.func f) (funext fun i ↦ ih i _)

private lemma relabel_elim0_closedDescend {α : Type u'} (t : L.Term α) (ht : t.varSet = ∅) :
    (closedDescend t ht).relabel Fin.elim0 = t := by
  induction t with
  | var a =>
      exfalso
      have ha : a ∈ (Term.var a : L.Term α).varSet := by simp [Term.varSet_var]
      rw [ht] at ha
      exact ha
  | func f ts ih =>
      simp only [closedDescend, Term.relabel]
      exact congrArg (Term.func f) (funext fun i ↦ ih i _)

private lemma relabel_relabel_eq_self {α β : Type*} (t : L.Term α) {g : α → β} {h : β → α}
    (hinv : ∀ a ∈ t.varSet, h (g a) = a) : (t.relabel g).relabel h = t := by
  induction t with
  | var a =>
      simp only [Term.relabel]
      exact congrArg Term.var (hinv a (by simp [Term.varSet_var]))
  | func f ts ih =>
      simp only [Term.relabel]
      exact congrArg (Term.func f)
        (funext fun i ↦ ih i fun a ha ↦
          hinv a (by rw [Term.varSet_func]; exact Set.mem_iUnion.mpr ⟨i, ha⟩))

private lemma exists_fin_subst_relabel {α : Type u'} (t₁ t₂ : L.Term α) :
    ∃ (n : ℕ) (σ : α → L.Term (Fin n)) (h : Fin n → α),
      (t₁.subst σ).relabel h = t₁ ∧ (t₂.subst σ).relabel h = t₂ ∧
        (IsRegularEquation t₁ t₂ → IsRegularEquation (t₁.subst σ) (t₂.subst σ)) := by
  classical
  let S : Finset α := t₁.varFinset ∪ t₂.varFinset
  by_cases hS : S.Nonempty
  · let n := S.card
    let e : S ≃ Fin n := S.equivFin
    let i₀ : Fin n := ⟨0, Finset.card_pos.mpr hS⟩
    let g : α → Fin n := fun a ↦ if ha : a ∈ S then e ⟨a, ha⟩ else i₀
    let h : Fin n → α := fun i ↦ (e.symm i).val
    refine ⟨n, Term.var ∘ g, h, ?_, ?_, ?_⟩
    · rw [← Term.relabel_eq_subst]
      exact relabel_relabel_eq_self t₁ fun a ha ↦ by
        have haS : a ∈ S := Finset.mem_union_left _ (by
          rw [← Finset.mem_coe, Term.coe_varFinset]; exact ha)
        simp [g, h, haS]
    · rw [← Term.relabel_eq_subst]
      exact relabel_relabel_eq_self t₂ fun a ha ↦ by
        have haS : a ∈ S := Finset.mem_union_right _ (by
          rw [← Finset.mem_coe, Term.coe_varFinset]; exact ha)
        simp [g, h, haS]
    · intro hreg
      rw [← Term.relabel_eq_subst, ← Term.relabel_eq_subst]
      exact hreg.relabel g
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hS
    have ht₁ : t₁.varSet = ∅ := by rw [← Term.coe_varFinset, hS.1, Finset.coe_empty]
    have ht₂ : t₂.varSet = ∅ := by rw [← Term.coe_varFinset, hS.2, Finset.coe_empty]
    let σ : α → L.Term (Fin 0) := fun _ ↦ closedDescend t₁ ht₁
    refine ⟨0, σ, Fin.elim0, ?_, ?_, fun _ ↦ ?_⟩
    · rw [subst_closedDescend t₁ ht₁ σ, relabel_elim0_closedDescend]
    · rw [subst_closedDescend t₂ ht₂ σ, relabel_elim0_closedDescend]
    · simp only [isRegularEquation_iff, Term.varSet_subst, ht₁, ht₂, Set.mem_empty_iff_false,
        Set.iUnion_of_empty, Set.iUnion_empty]

/-- An equation is entailed by `tauSemilattice L` if and only if it is regular. -/
@[simp, grind =] theorem tauSemilattice_entails_iff {α : Type u'} {t₁ t₂ : L.Term α} :
    (tauSemilattice L).Entails t₁ t₂ ↔ IsRegularEquation t₁ t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [entails_iff] at h
    exact derives_regularEquations_varSet_eq (fun _ he ↦ mem_tauSemilattice_equations_iff.mp he) h
  · obtain ⟨n, σ, g, hr₁, hr₂, hreg⟩ := exists_fin_subst_relabel t₁ t₂
    have he : (⟨n, t₁.subst σ, t₂.subst σ⟩ : L.FinEquation) ∈ (tauSemilattice L).equations :=
      mem_tauSemilattice_equations_iff.mpr (hreg h)
    have hd := (entails_of_mem he).relabel g
    rwa [hr₁, hr₂] at hd

/-- Over any language without nullary function symbols, `tauSemilattice L` is idempotent. -/
theorem tauSemilattice_isIdempotent [IsEmpty (L.Functions 0)] :
    (tauSemilattice L).IsIdempotent := by
  rw [isIdempotent_iff]
  intro n f
  rw [tauSemilattice_entails_iff, isRegularEquation_iff]
  cases n with
  | zero => exact isEmptyElim f
  | succ k =>
      rw [Term.varSet_func, Term.varSet_var]
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_const]

/-- `tauSemilattice L` is always nontrivial. -/
theorem tauSemilattice_isNontrivial : (tauSemilattice L).IsNontrivial := by
  rw [isNontrivial_iff, tauSemilattice_entails_iff, isRegularEquation_iff, Term.varSet_var,
    Term.varSet_var]
  intro h
  have hmem : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ Set.mem_singleton (0 : Fin 2)
  exact Fin.zero_ne_one (Set.mem_singleton_iff.mp hmem)

/-- `tauSemilattice L` is a regular variety. -/
theorem tauSemilattice_isRegular : (tauSemilattice L).IsRegular :=
  fun _t₁ _t₂ h ↦ tauSemilattice_entails_iff.mp h

/-- The Płonka *regularization* `regularization V` of a variety `V`, defined by all regular
finitary equations entailed by `V`. -/
def regularization (V : L.Variety) : L.Variety :=
  ⟨{e : L.FinEquation | V.Entails e.2.1 e.2.2 ∧ IsRegularEquation e.2.1 e.2.2}⟩

/-- Definitional equality for `Variety.regularization`. -/
theorem regularization_def (V : L.Variety) :
    V.regularization =
      ⟨{e : L.FinEquation | V.Entails e.2.1 e.2.2 ∧ IsRegularEquation e.2.1 e.2.2}⟩ := by rfl

/-- Membership in the defining axioms of `V.regularization`. -/
@[simp, grind =] theorem mem_regularization_equations_iff {V : L.Variety} {e : L.FinEquation} :
    e ∈ V.regularization.equations ↔ V.Entails e.2.1 e.2.2 ∧ IsRegularEquation e.2.1 e.2.2 := by
  rw [regularization_def]; exact Iff.rfl

/-- An equation is entailed by `V.regularization` iff it is entailed by `V` and is regular. -/
@[simp, grind =] theorem regularization_entails_iff {V : L.Variety} {α : Type u'}
    {t₁ t₂ : L.Term α} :
    V.regularization.Entails t₁ t₂ ↔ V.Entails t₁ t₂ ∧ IsRegularEquation t₁ t₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hv, hreg⟩ ↦ ?_⟩
  · rw [entails_iff] at h ⊢
    exact h.cut fun e he ↦ entails_iff.mp (mem_regularization_equations_iff.mp he).1
  · rw [entails_iff] at h
    exact derives_regularEquations_varSet_eq
      (fun e he ↦ (mem_regularization_equations_iff.mp he).2) h
  · obtain ⟨n, σ, g, hr₁, hr₂, hreg'⟩ := exists_fin_subst_relabel t₁ t₂
    have he : (⟨n, t₁.subst σ, t₂.subst σ⟩ : L.FinEquation) ∈ V.regularization.equations :=
      mem_regularization_equations_iff.mpr ⟨hv.subst σ, hreg' hreg⟩
    have hd := (entails_of_mem he).relabel g
    rwa [hr₁, hr₂] at hd

/-- The regularization `V.regularization` of any variety `V` is regular. -/
theorem regularization_isRegular (V : L.Variety) : V.regularization.IsRegular :=
  fun _t₁ _t₂ h ↦ (regularization_entails_iff.mp h).2

end Variety

end RegularAndPlural

/-! ### Separation and Non-Vacuity Witnesses -/

section Witnesses

private lemma boolAnd_realize_iff {α : Type*} (t : binLanguage.Term α) (v : α → BoolAnd) :
    (t.realize v).toBool = true ↔ ∀ a ∈ t.varSet, (v a).toBool = true := by
  induction t with
  | var a =>
      simp only [Term.realize_var, Term.varSet_var, Set.mem_singleton_iff, forall_eq]
  | func f ts ih =>
      rename_i n
      match n, f with
      | 2, PUnit.unit =>
          have hbin : (PUnit.unit : binLanguage.Functions 2) = binOp := rfl
          rw [hbin]
          simp only [Term.realize_func, BoolAnd.funMap_binOp, Bool.and_eq_true, ih,
            Term.varSet_func, Set.mem_iUnion]
          refine ⟨fun ⟨h0, h1⟩ a ⟨i, ha⟩ ↦ ?_,
            fun h ↦ ⟨fun a ha ↦ h a ⟨0, ha⟩, fun a ha ↦ h a ⟨1, ha⟩⟩⟩
          fin_cases i
          · exact h0 a ha
          · exact h1 a ha

/-- Over `binLanguage`, the equational theory of `BoolXor` is strongly irregular and models
its own variety (which is not regular). -/
theorem boolXor_models_stronglyIrregular :
    (⟨finEqTheory binLanguage BoolXor⟩ : binLanguage.Variety).Models BoolXor ∧
      (⟨finEqTheory binLanguage BoolXor⟩ : binLanguage.Variety).IsStronglyIrregular ∧
      ¬ (⟨finEqTheory binLanguage BoolXor⟩ : binLanguage.Variety).IsRegular := by
  let V : binLanguage.Variety := ⟨finEqTheory binLanguage BoolXor⟩
  have hmod : V.Models BoolXor := fun _ he ↦ mem_finEqTheory_iff.mp he
  let t : binLanguage.Term (Fin 2) :=
    Term.func binOp ![Term.func binOp ![Term.var 0, Term.var 1], Term.var 1]
  have hxor : ∀ a b : Bool, ((a != b) != b) = a := by decide
  have hsat : SatisfiesEquation (L := binLanguage) BoolXor t (Term.var 0) :=
    satisfiesEquation_iff.mpr fun v ↦ BoolXor.ext (hxor (v 0).toBool (v 1).toBool)
  have h0 : (0 : Fin 2) ∈ t.varSet := by
    rw [Term.varSet_func, Set.mem_iUnion]
    refine ⟨0, ?_⟩
    rw [Matrix.cons_val_zero, Term.varSet_func, Set.mem_iUnion]
    exact ⟨0, by simp [Term.varSet_var]⟩
  have h1 : (1 : Fin 2) ∈ t.varSet := by
    rw [Term.varSet_func, Set.mem_iUnion]
    exact ⟨1, by simp [Term.varSet_var]⟩
  have hstr : V.IsStronglyIrregular :=
    Variety.isStronglyIrregular_iff.mpr
      ⟨t, h0, h1,
        Variety.entails_of_mem (V := V) (e := ⟨2, t, Term.var 0⟩)
          (mem_finEqTheory_iff.mpr hsat)⟩
  exact ⟨hmod, hstr, hstr.not_isRegular⟩

/-- Over `binLanguage`, the two-element conjunction algebra `BoolAnd` models `tauSemilattice`,
witnessing its nontriviality semantically. -/
theorem boolAnd_models_tauSemilattice :
    (Variety.tauSemilattice binLanguage).Models BoolAnd := by
  intro e he
  have hreg : IsRegularEquation e.2.1 e.2.2 := Variety.mem_tauSemilattice_equations_iff.mp he
  rw [satisfiesEquation_iff]
  intro v
  apply BoolAnd.ext
  have heq : (e.2.1.realize v).toBool = true ↔ (e.2.2.realize v).toBool = true := by
    rw [boolAnd_realize_iff, boolAnd_realize_iff, isRegularEquation_iff.mp hreg]
  cases h1 : (e.2.1.realize v).toBool <;> cases h2 : (e.2.2.realize v).toBool
  · rfl
  · exact absurd (heq.mpr h2) (by rw [h1]; decide)
  · exact absurd (heq.mp h1) (by rw [h2]; decide)
  · rfl

end Witnesses

end FirstOrder.Language
