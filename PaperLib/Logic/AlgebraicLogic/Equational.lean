module

public import PaperLib.Logic.AlgebraicLogic.Matrix
public import PaperLib.ModelTheory.UniversalAlgebra.Variety

import TauCeti.ModelTheory.Term.Substitution

/-!
# Equational Consequence, Structural Transformers, and Blok-Pigozzi Algebraizability

Semantic equational consequence (`EquationalEntails`, `EquationalEntailsSet`, `EquationalEquiv`)
over classes of bundled first-order structures, invariance of equational consequence under
substructure embeddings (`classS`) and indexed direct products (`classP`), structural
single-variable equation transformers (`tauSubst`, `tauSubstSet`) and two-variable formula
transformers (`rhoSubst`, `rhoSubstSet`), Blok-Pigozzi and Czelakowski algebraizability
(`VarSententialLogic.IsAlgebraizableWith`, `VarSententialLogic.IsAlgebraizable`), the derived
internal equivalence and detachment laws of equivalence formulas over arbitrary formulas and over
deductive filters, and the two-element classical Boolean algebraizability benchmark.

## Main declarations

- `FirstOrder.Language.EquationalEntails`, `FirstOrder.Language.EquationalEntailsSet`,
  `FirstOrder.Language.EquationalEquiv`: equational consequence and mutual equational equivalence
  over classes of bundled `L`-structures, homomorphism characterization, closure under Birkhoff
  rules and substitutions, and invariance under `classS` and `classP`.
- `FirstOrder.Language.tauSubst`, `FirstOrder.Language.tauSubstSet`,
  `FirstOrder.Language.rhoSubst`, `FirstOrder.Language.rhoSubstSet`: single-variable equation
  transformers and two-variable formula transformers with substitution and realization APIs.
- `FirstOrder.Language.VarSententialLogic.IsAlgebraizableWith`,
  `FirstOrder.Language.VarSententialLogic.IsAlgebraizable`: Czelakowski and finitary Blok-Pigozzi
  algebraizability and their invariance under `classS (classP ·)`.
- `VarSententialLogic.IsAlgebraizableWith.equationalEntails_iff`,
  `VarSententialLogic.IsAlgebraizableWith.entailsSet_rho_tau`,
  `VarSententialLogic.IsAlgebraizableWith.entailsSet_rho_self`,
  `VarSententialLogic.IsAlgebraizableWith.entailsSet_rho_symm`,
  `VarSententialLogic.IsAlgebraizableWith.entailsSet_rho_trans`,
  `VarSententialLogic.IsAlgebraizableWith.entailsSet_rho_func`,
  `VarSententialLogic.IsAlgebraizableWith.entails_of_rho`: dual equational-to-sentential
  translation, round-trip interderivability, and the five syntactic equivalence and detachment laws
  of `ρ`.
- `VarSententialLogic.IsAlgebraizableWith.rho_self_mem_of_isLogicFilter`,
  `VarSententialLogic.IsAlgebraizableWith.rho_symm_of_isLogicFilter`,
  `VarSententialLogic.IsAlgebraizableWith.rho_trans_of_isLogicFilter`,
  `VarSententialLogic.IsAlgebraizableWith.rho_funMap_of_isLogicFilter`,
  `VarSententialLogic.IsAlgebraizableWith.rho_detachment_of_isLogicFilter`,
  `VarSententialLogic.IsAlgebraizableWith.rhoCongruence`: semantic filter equivalence laws and the
  `G`-compatible `L`-congruence defined by `ρ` over an infinite variable supply.
- `FirstOrder.Language.isAlgebraizableWith_boolClassicalLogic`,
  `FirstOrder.Language.isAlgebraizable_boolClassicalLogic`,
  `FirstOrder.Language.not_isAlgebraizable_boolClassicalLogic_punit`: algebraizability of
  `boolClassicalMatrix.logic Var` with respect to `{Bundled.of Bool}` and its quasivariety closure,
  paired with non-algebraizability over `{Bundled.of PUnit}`.

## References

* Blok, W. J. & Pigozzi, D. (1989), Algebraizable Logics, Memoirs of the AMS 396 — missing
  bibliographic citation for Blok-Pigozzi algebraizability and defining equation/equivalence
  formula transformers.
* Blok, W. J. & Jónsson, B. (2006), Equivalence of consequence operations, Studia Logica
  83(1-3), 91-110 — missing bibliographic citation for cross-language deductive equivalence
  (DeductivelyEquivWith)
* Czelakowski, J. (2001), Protoalgebraic Logics, Trends in Logic 10, Kluwer — missing
  bibliographic citation for Czelakowski's finite-matrix theorem and deduction-detachment
  theory.
* Massimiliano Carrara, Michele Pra Baldi, *The external version of a subclassical logic*,
  arXiv:2502.08257 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v uV uV' w w'

open FirstOrder

namespace FirstOrder.Language

/-! ### Equational Consequence and Mutual Equational Equivalence -/

section EquationalConsequence

variable {L : Language.{u, v}} {Var : Type uV} {Var' : Type uV'}

/-- Semantic equational consequence `E₀ ⊨_K e` of an equation `e = (e.1, e.2)` from a set `E₀` of
equations over `Var` with respect to a class `K` of bundled `L`-structures: in every `A ∈ K`,
every valuation `v : Var → A` equalizing all pairs in `E₀` also equalizes `e.1` and `e.2`. -/
def EquationalEntails (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₀ : Set (L.Term Var × L.Term Var)) (e : L.Term Var × L.Term Var) : Prop :=
  ∀ A ∈ K, ∀ v : Var → A,
    (∀ p ∈ E₀, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v

/-- Definitional equality for `EquationalEntails`. -/
theorem equationalEntails_def (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₀ : Set (L.Term Var × L.Term Var)) (e : L.Term Var × L.Term Var) :
    EquationalEntails K E₀ e =
      ∀ A ∈ K, ∀ v : Var → A,
        (∀ p ∈ E₀, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v := rfl

section SingleConsequence

variable {K K₁ K₂ : Set (CategoryTheory.Bundled.{w} L.Structure)}
  {E₀ E₁ : Set (L.Term Var × L.Term Var)} {e : L.Term Var × L.Term Var} {φ ψ χ : L.Term Var}

/-- Unfolding characterization of `EquationalEntails` via valuations in every `A ∈ K`. -/
@[grind =] theorem equationalEntails_iff :
    EquationalEntails K E₀ e ↔
      ∀ A ∈ K, ∀ v : Var → A,
        (∀ p ∈ E₀, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v := Iff.rfl

/-- Homomorphism characterization of `EquationalEntails` via `L.Term Var →[L] A`. -/
theorem equationalEntails_iff_hom :
    EquationalEntails K E₀ e ↔
      ∀ A ∈ K, ∀ h : L.Term Var →[L] A, (∀ p ∈ E₀, h p.1 = h p.2) → h e.1 = h e.2 := by
  refine ⟨fun hK A hA h hE ↦ ?_, fun hhom A hA v hv ↦ ?_⟩
  · have h_eq : h = Term.evalHom (Term.homEquiv L Var A h) := by
      rw [← Term.homEquiv_symm_apply, _root_.Equiv.symm_apply_apply]
    have hv : ∀ p ∈ E₀,
        p.1.realize (Term.homEquiv L Var A h) = p.2.realize (Term.homEquiv L Var A h) :=
      fun p hp ↦ by simpa [← Term.evalHom_apply, ← h_eq] using hE p hp
    rw [h_eq, Term.evalHom_apply, Term.evalHom_apply]; exact hK A hA _ hv
  · exact hhom A hA (Term.evalHom v) hv

/-- Empty-premise equational consequence reduces to `equationalCongruence K Var`. -/
theorem equationalEntails_empty_iff :
    EquationalEntails K ∅ (φ, ψ) ↔ equationalCongruence K Var φ ψ := by
  rw [equationalEntails_iff, equationalCongruence_rel]
  exact forall₂_congr fun _ _ ↦ ⟨fun h v ↦ h v fun _ hp ↦ False.elim hp, fun h v _ ↦ h v⟩

/-- Premise reflexivity of `EquationalEntails`: `e ∈ E₀` implies `EquationalEntails K E₀ e`. -/
theorem mem_equationalEntails (h : e ∈ E₀) : EquationalEntails K E₀ e := fun _ _ _ hv ↦ hv e h

/-- Identity reflexivity of `EquationalEntails`: every pair `(φ, φ)` is equationally entailed. -/
@[simp, grind ←] theorem equationalEntails_refl (φ : L.Term Var) :
    EquationalEntails K E₀ (φ, φ) := fun _ _ _ _ ↦ rfl

/-- Symmetry of equality in `EquationalEntails`: `(φ, ψ)` entails `(ψ, φ)`. -/
theorem equationalEntails_symm (h : EquationalEntails K E₀ (φ, ψ)) :
    EquationalEntails K E₀ (ψ, φ) := fun A hA v hv ↦ (h A hA v hv).symm

/-- Transitivity of equality in `EquationalEntails`: `(φ, ψ)` and `(ψ, χ)` entail `(φ, χ)`. -/
theorem equationalEntails_trans (h₁ : EquationalEntails K E₀ (φ, ψ))
    (h₂ : EquationalEntails K E₀ (ψ, χ)) : EquationalEntails K E₀ (φ, χ) :=
  fun A hA v hv ↦ (h₁ A hA v hv).trans (h₂ A hA v hv)

/-- Operation congruence of `EquationalEntails` under any `f : L.Functions n`. -/
theorem equationalEntails_func {n : ℕ} (f : L.Functions n) {ts₁ ts₂ : Fin n → L.Term Var}
    (h : ∀ i, EquationalEntails K E₀ (ts₁ i, ts₂ i)) :
    EquationalEntails K E₀ (Term.func f ts₁, Term.func f ts₂) :=
  fun A hA v hv ↦ congrArg (Structure.funMap f) (funext fun i ↦ h i A hA v hv)

/-- Uniform substitution invariance of `EquationalEntails` along `s : Var → L.Term Var'`. -/
theorem equationalEntails_subst (s : Var → L.Term Var') (h : EquationalEntails K E₀ e) :
    EquationalEntails K ((fun p ↦ (p.1.subst s, p.2.subst s)) '' E₀)
      (e.1.subst s, e.2.subst s) := by
  intro A hA v hv
  have hv' : ∀ p ∈ E₀, p.1.realize (fun x ↦ (s x).realize v) =
      p.2.realize (fun x ↦ (s x).realize v) := fun p hp ↦ by
    simpa only [Term.realize_subst] using
      hv (p.1.subst s, p.2.subst s) (Set.mem_image_of_mem _ hp)
  simpa only [Term.realize_subst] using h A hA (fun x ↦ (s x).realize v) hv'

/-- Term-homomorphism invariance of `EquationalEntails` along `σ : L.Term Var →[L] L.Term Var'`. -/
theorem equationalEntails_subst_hom (σ : L.Term Var →[L] L.Term Var')
    (h : EquationalEntails K E₀ e) :
    EquationalEntails K ((fun p ↦ (σ p.1, σ p.2)) '' E₀) (σ e.1, σ e.2) := by
  have hσ : σ = Term.substHom ((σ : L.Term Var → L.Term Var') ∘ Term.var) := by
    rw [Term.substHom_eq_evalHom, Term.evalHom_comp_var_self]
  have happ : ∀ t : L.Term Var, σ t = t.subst ((σ : L.Term Var → L.Term Var') ∘ Term.var) :=
    fun t ↦ (DFunLike.congr_fun hσ t).trans (Term.substHom_apply _ t)
  have himg : ((fun p : L.Term Var × L.Term Var ↦ (σ p.1, σ p.2)) '' E₀) =
      (fun p : L.Term Var × L.Term Var ↦
        (p.1.subst ((σ : L.Term Var → L.Term Var') ∘ Term.var),
         p.2.subst ((σ : L.Term Var → L.Term Var') ∘ Term.var))) '' E₀ :=
    Set.image_congr fun p _ ↦ Prod.ext (happ p.1) (happ p.2)
  rw [himg, happ e.1, happ e.2]; exact equationalEntails_subst _ h

/-- Monotonicity of `EquationalEntails` in the premise set `E₀ ⊆ E₁`. -/
theorem equationalEntails_mono (hE : E₀ ⊆ E₁) (h : EquationalEntails K E₀ e) :
    EquationalEntails K E₁ e := fun A hA v hv ↦ h A hA v fun p hp ↦ hv p (hE hp)

/-- Antitonicity of `EquationalEntails` in the algebra class `K₁ ⊆ K₂`. -/
theorem equationalEntails_anti (hK : K₁ ⊆ K₂) (h : EquationalEntails K₂ E₀ e) :
    EquationalEntails K₁ E₀ e := fun A hA ↦ h A (hK hA)

end SingleConsequence

/-- Set-valued equational consequence `E₀ ⊨_K E`, holding when `E₀ ⊨_K e` for every `e ∈ E`. -/
def EquationalEntailsSet (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₀ E : Set (L.Term Var × L.Term Var)) : Prop := ∀ e ∈ E, EquationalEntails K E₀ e

/-- Definitional equality for `EquationalEntailsSet`. -/
theorem equationalEntailsSet_def (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₀ E : Set (L.Term Var × L.Term Var)) :
    EquationalEntailsSet K E₀ E = ∀ e ∈ E, EquationalEntails K E₀ e := rfl

section SetConsequence

variable {K K₁ K₂ : Set (CategoryTheory.Bundled.{w} L.Structure)}
  {E₀ E E₁ E₂ E₃ : Set (L.Term Var × L.Term Var)} {e : L.Term Var × L.Term Var}

/-- Pointwise characterization of `EquationalEntailsSet`. -/
@[simp, grind =] theorem equationalEntailsSet_iff :
    EquationalEntailsSet K E₀ E ↔ ∀ e ∈ E, EquationalEntails K E₀ e := Iff.rfl

/-- Set equational consequence of a singleton `{e}` reduces to `EquationalEntails K E₀ e`. -/
theorem equationalEntailsSet_singleton :
    EquationalEntailsSet K E₀ {e} ↔ EquationalEntails K E₀ e := by simp

/-- Every equation set `E₀` vacuously entails the empty equation set `∅`. -/
theorem equationalEntailsSet_empty (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₀ : Set (L.Term Var × L.Term Var)) : EquationalEntailsSet K E₀ ∅ :=
  fun _ he ↦ False.elim he

/-- Set equational consequence of `insert e E` splits into a conjunction. -/
theorem equationalEntailsSet_insert :
    EquationalEntailsSet K E₀ (insert e E) ↔
      EquationalEntails K E₀ e ∧ EquationalEntailsSet K E₀ E := by simp

/-- Set equational consequence of `E₁ ∪ E₂` splits into a conjunction. -/
theorem equationalEntailsSet_union :
    EquationalEntailsSet K E₀ (E₁ ∪ E₂) ↔
      EquationalEntailsSet K E₀ E₁ ∧ EquationalEntailsSet K E₀ E₂ := by simp [or_imp, forall_and]

/-- Set equational consequence of `⋃ i, S i` holds iff it holds for every index `i`. -/
theorem equationalEntailsSet_iUnion {ι : Sort*} {S : ι → Set (L.Term Var × L.Term Var)} :
    EquationalEntailsSet K E₀ (⋃ i, S i) ↔ ∀ i, EquationalEntailsSet K E₀ (S i) := by
  simp only [equationalEntailsSet_iff, Set.mem_iUnion]
  exact ⟨fun h i e he ↦ h e ⟨i, he⟩, fun h e ⟨i, he⟩ ↦ h i e he⟩

/-- Set equational consequence of `⋃ x ∈ I, S x` holds iff it holds for every `x ∈ I`. -/
theorem equationalEntailsSet_biUnion {α : Type*} {I : Set α}
    {S : α → Set (L.Term Var × L.Term Var)} :
    EquationalEntailsSet K E₀ (⋃ x ∈ I, S x) ↔ ∀ x ∈ I, EquationalEntailsSet K E₀ (S x) := by
  simp only [equationalEntailsSet_iff, Set.mem_iUnion, exists_prop]
  exact ⟨fun h x hx e he ↦ h e ⟨x, hx, he⟩, fun h e ⟨x, hx, he⟩ ↦ h x hx e he⟩

/-- Reflexivity of set equational consequence: `EquationalEntailsSet K E₀ E₀`. -/
theorem equationalEntailsSet_self (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₀ : Set (L.Term Var × L.Term Var)) : EquationalEntailsSet K E₀ E₀ :=
  fun _ he ↦ mem_equationalEntails he

/-- Cut for equational consequence: `E₀ ⊨_K E` and `E ⊨_K e` imply `E₀ ⊨_K e`. -/
theorem equationalEntails_cut (h₁ : EquationalEntailsSet K E₀ E) (h₂ : EquationalEntails K E e) :
    EquationalEntails K E₀ e := fun A hA v hv ↦ h₂ A hA v fun p hp ↦ h₁ p hp A hA v hv

/-- Transitivity of `EquationalEntailsSet`. -/
theorem equationalEntailsSet_trans (h₁ : EquationalEntailsSet K E₁ E₂)
    (h₂ : EquationalEntailsSet K E₂ E₃) : EquationalEntailsSet K E₁ E₃ :=
  fun _ he ↦ equationalEntails_cut h₁ (h₂ _ he)

/-- Monotonicity of `EquationalEntailsSet` in the premise set `E₀ ⊆ E₁`. -/
theorem equationalEntailsSet_mono (hE : E₀ ⊆ E₁) (h : EquationalEntailsSet K E₀ E) :
    EquationalEntailsSet K E₁ E := fun e he ↦ equationalEntails_mono hE (h e he)

/-- Antitonicity of `EquationalEntailsSet` in the algebra class `K₁ ⊆ K₂`. -/
theorem equationalEntailsSet_anti (hK : K₁ ⊆ K₂) (h : EquationalEntailsSet K₂ E₀ E) :
    EquationalEntailsSet K₁ E₀ E := fun e he ↦ equationalEntails_anti hK (h e he)

/-- Uniform substitution invariance of `EquationalEntailsSet` along `s : Var → L.Term Var'`. -/
theorem equationalEntailsSet_subst (s : Var → L.Term Var') (h : EquationalEntailsSet K E₀ E) :
    EquationalEntailsSet K ((fun p ↦ (p.1.subst s, p.2.subst s)) '' E₀)
      ((fun p ↦ (p.1.subst s, p.2.subst s)) '' E) := by
  rintro _ ⟨e, he, rfl⟩; exact equationalEntails_subst s (h e he)

end SetConsequence

/-- Mutual equational equivalence `E₁ ≡_K E₂` of two sets of equations over `K`. -/
def EquationalEquiv (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₁ E₂ : Set (L.Term Var × L.Term Var)) : Prop :=
  EquationalEntailsSet K E₁ E₂ ∧ EquationalEntailsSet K E₂ E₁

/-- Definitional equality for `EquationalEquiv`. -/
theorem equationalEquiv_def (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E₁ E₂ : Set (L.Term Var × L.Term Var)) :
    EquationalEquiv K E₁ E₂ =
      (EquationalEntailsSet K E₁ E₂ ∧ EquationalEntailsSet K E₂ E₁) := rfl

section EquivCalculus

variable {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
  {E₀ E E₁ E₂ E₃ F₁ F₂ : Set (L.Term Var × L.Term Var)} {e : L.Term Var × L.Term Var}

/-- Unfolding characterization of `EquationalEquiv` as mutual `EquationalEntailsSet`. -/
@[grind =] theorem equationalEquiv_iff :
    EquationalEquiv K E₁ E₂ ↔
      EquationalEntailsSet K E₁ E₂ ∧ EquationalEntailsSet K E₂ E₁ := Iff.rfl

/-- `EquationalEquiv K` is reflexive. -/
@[refl] theorem EquationalEquiv.refl (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E : Set (L.Term Var × L.Term Var)) : EquationalEquiv K E E :=
  ⟨equationalEntailsSet_self K E, equationalEntailsSet_self K E⟩

@[simp] theorem equationalEquiv_self (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (E : Set (L.Term Var × L.Term Var)) : EquationalEquiv K E E := EquationalEquiv.refl K E

/-- `EquationalEquiv K` is symmetric. -/
@[symm] theorem EquationalEquiv.symm (h : EquationalEquiv K E₁ E₂) : EquationalEquiv K E₂ E₁ :=
  ⟨h.2, h.1⟩

/-- Symmetry of `EquationalEquiv K` as a logical equivalence. -/
theorem equationalEquiv_comm : EquationalEquiv K E₁ E₂ ↔ EquationalEquiv K E₂ E₁ :=
  ⟨EquationalEquiv.symm, EquationalEquiv.symm⟩

/-- `EquationalEquiv K` is transitive. -/
theorem EquationalEquiv.trans (h₁ : EquationalEquiv K E₁ E₂) (h₂ : EquationalEquiv K E₂ E₃) :
    EquationalEquiv K E₁ E₃ :=
  ⟨equationalEntailsSet_trans h₁.1 h₂.1, equationalEntailsSet_trans h₂.2 h₁.2⟩

/-- `EquationalEquiv K` is an equivalence relation on sets of `L`-equations over `Var`. -/
theorem EquationalEquiv.equivalence (K : Set (CategoryTheory.Bundled.{w} L.Structure)) :
    Equivalence (EquationalEquiv (Var := Var) K) :=
  ⟨EquationalEquiv.refl K, EquationalEquiv.symm, EquationalEquiv.trans⟩

/-- Equationally equivalent premise sets entail the exact same single equations over `K`. -/
theorem EquationalEquiv.equationalEntails_congr_left (h : EquationalEquiv K E₁ E₂)
    (e : L.Term Var × L.Term Var) : EquationalEntails K E₁ e ↔ EquationalEntails K E₂ e :=
  ⟨equationalEntails_cut h.2, equationalEntails_cut h.1⟩

/-- Equationally equivalent premise and target sets have equivalent `EquationalEntailsSet`. -/
theorem EquationalEquiv.equationalEntailsSet_congr
    (hE : EquationalEquiv K E₁ E₂) (hF : EquationalEquiv K F₁ F₂) :
    EquationalEntailsSet K E₁ F₁ ↔ EquationalEntailsSet K E₂ F₂ :=
  ⟨fun h ↦ equationalEntailsSet_trans hE.2 (equationalEntailsSet_trans h hF.1),
   fun h ↦ equationalEntailsSet_trans hE.1 (equationalEntailsSet_trans h hF.2)⟩

/-- Binary unions preserve `EquationalEquiv K`. -/
theorem EquationalEquiv.union (hE : EquationalEquiv K E₁ E₂) (hF : EquationalEquiv K F₁ F₂) :
    EquationalEquiv K (E₁ ∪ F₁) (E₂ ∪ F₂) :=
  ⟨equationalEntailsSet_union.mpr ⟨equationalEntailsSet_mono Set.subset_union_left hE.1,
      equationalEntailsSet_mono Set.subset_union_right hF.1⟩,
   equationalEntailsSet_union.mpr ⟨equationalEntailsSet_mono Set.subset_union_left hE.2,
      equationalEntailsSet_mono Set.subset_union_right hF.2⟩⟩

/-- Bounded indexed unions preserve `EquationalEquiv K`. -/
theorem EquationalEquiv.biUnion {α : Type*} {I : Set α}
    {S₁ S₂ : α → Set (L.Term Var × L.Term Var)}
    (h : ∀ x ∈ I, EquationalEquiv K (S₁ x) (S₂ x)) :
    EquationalEquiv K (⋃ x ∈ I, S₁ x) (⋃ x ∈ I, S₂ x) :=
  ⟨equationalEntailsSet_biUnion.mpr fun x hx ↦
      equationalEntailsSet_mono (Set.subset_biUnion_of_mem hx) (h x hx).1,
   equationalEntailsSet_biUnion.mpr fun x hx ↦
      equationalEntailsSet_mono (Set.subset_biUnion_of_mem hx) (h x hx).2⟩

/-- Uniform substitution preserves `EquationalEquiv K`. -/
theorem EquationalEquiv.subst (s : Var → L.Term Var') (h : EquationalEquiv K E₁ E₂) :
    EquationalEquiv K ((fun p ↦ (p.1.subst s, p.2.subst s)) '' E₁)
      ((fun p ↦ (p.1.subst s, p.2.subst s)) '' E₂) :=
  ⟨equationalEntailsSet_subst s h.1, equationalEntailsSet_subst s h.2⟩

/-! ### Invariance of Equational Consequence under `classS` and `classP` -/

/-- Equational consequence is invariant under `classS` (substructures up to isomorphism). -/
@[simp, grind =] theorem equationalEntails_classS_iff :
    EquationalEntails (classS K) E₀ e ↔ EquationalEntails K E₀ e := by
  refine ⟨equationalEntails_anti (subset_classS K), fun hK B hB v hv ↦ ?_⟩
  rcases mem_classS_iff.mp hB with ⟨A, hA, ⟨emb⟩⟩
  refine emb.injective ?_
  rw [← HomClass.realize_term emb, ← HomClass.realize_term emb]
  refine hK A hA (emb ∘ v) fun p hp ↦ ?_
  rw [HomClass.realize_term emb, HomClass.realize_term emb, hv p hp]

/-- Equational consequence is invariant under `classP` (indexed direct products up to
isomorphism). -/
@[simp, grind =] theorem equationalEntails_classP_iff :
    EquationalEntails (classP K) E₀ e ↔ EquationalEntails K E₀ e := by
  refine ⟨equationalEntails_anti (subset_classP K), fun hK B hB v hv ↦ ?_⟩
  rcases mem_classP_iff.mp hB with ⟨ι, A, hA, ⟨iso⟩⟩
  refine iso.injective ?_
  rw [← HomClass.realize_term iso, ← HomClass.realize_term iso]
  ext i
  rw [Term.realize_pi_apply, Term.realize_pi_apply]
  refine hK (A i) (hA i) (fun x ↦ iso (v x) i) fun p hp ↦ ?_
  have hpi := congr_fun (congrArg iso (hv p hp)) i
  rwa [← HomClass.realize_term iso, ← HomClass.realize_term iso,
    Term.realize_pi_apply, Term.realize_pi_apply] at hpi

/-- Equational consequence is invariant under the quasivariety operator `classS (classP K)`. -/
@[grind =] theorem equationalEntails_classS_classP_iff :
    EquationalEntails (classS (classP K)) E₀ e ↔ EquationalEntails K E₀ e := by
  rw [equationalEntails_classS_iff, equationalEntails_classP_iff]

/-- Set equational consequence is invariant under `classS`. -/
theorem equationalEntailsSet_classS_iff :
    EquationalEntailsSet (classS K) E₀ E ↔ EquationalEntailsSet K E₀ E := by simp

/-- Set equational consequence is invariant under `classP`. -/
theorem equationalEntailsSet_classP_iff :
    EquationalEntailsSet (classP K) E₀ E ↔ EquationalEntailsSet K E₀ E := by simp

/-- Set equational consequence is invariant under `classS (classP K)`. -/
theorem equationalEntailsSet_classS_classP_iff :
    EquationalEntailsSet (classS (classP K)) E₀ E ↔ EquationalEntailsSet K E₀ E := by simp

/-- Mutual equational equivalence is invariant under `classS`. -/
@[simp, grind =] theorem equationalEquiv_classS_iff :
    EquationalEquiv (classS K) E₁ E₂ ↔ EquationalEquiv K E₁ E₂ := by simp [EquationalEquiv]

/-- Mutual equational equivalence is invariant under `classP`. -/
@[simp, grind =] theorem equationalEquiv_classP_iff :
    EquationalEquiv (classP K) E₁ E₂ ↔ EquationalEquiv K E₁ E₂ := by simp [EquationalEquiv]

/-- Mutual equational equivalence is invariant under `classS (classP K)`. -/
@[grind =] theorem equationalEquiv_classS_classP_iff :
    EquationalEquiv (classS (classP K)) E₁ E₂ ↔ EquationalEquiv K E₁ E₂ := by
  rw [equationalEquiv_classS_iff, equationalEquiv_classP_iff]

end EquivCalculus

end EquationalConsequence

/-! ### Structural Transformers `tauSubst`, `tauSubstSet`, `rhoSubst`, and `rhoSubstSet` -/

section StructuralTransformers

variable {L : Language.{u, v}} {Var : Type uV} {Var' : Type uV'}

/-- Single-variable equation transformer `τ(φ)` evaluating a system `τ` of unary equations at a
formula `φ : L.Term Var`. -/
def tauSubst (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term Var) :
    Set (L.Term Var × L.Term Var) :=
  (fun p ↦ (substSingle p.1 φ, substSingle p.2 φ)) '' τ

/-- Definitional equality for `tauSubst`. -/
theorem tauSubst_def (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term Var) :
    tauSubst τ φ = (fun p ↦ (substSingle p.1 φ, substSingle p.2 φ)) '' τ := rfl

@[simp, grind =] theorem mem_tauSubst {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {φ : L.Term Var}
    {e : L.Term Var × L.Term Var} :
    e ∈ tauSubst τ φ ↔ ∃ p ∈ τ, (substSingle p.1 φ, substSingle p.2 φ) = e := Iff.rfl

@[simp] theorem tauSubst_empty (φ : L.Term Var) :
    tauSubst (∅ : Set (L.Term (Fin 1) × L.Term (Fin 1))) φ = ∅ := by ext; simp

/-- `tauSubst` on a singleton `{p}` produces `{(substSingle p.1 φ, substSingle p.2 φ)}`. -/
@[simp] theorem tauSubst_singleton (p : L.Term (Fin 1) × L.Term (Fin 1)) (φ : L.Term Var) :
    tauSubst {p} φ = {(substSingle p.1 φ, substSingle p.2 φ)} := by simp [tauSubst_def]

/-- Uniform term substitution commutes with `tauSubst`. -/
@[simp] theorem image_subst_tauSubst (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term Var)
    (s : Var → L.Term Var') :
    (fun e : L.Term Var × L.Term Var ↦ (e.1.subst s, e.2.subst s)) '' tauSubst τ φ =
      tauSubst τ (φ.subst s) := by ext ⟨u, w⟩; simp

/-- Term-algebra homomorphisms commute with `tauSubst`. -/
@[simp] theorem image_hom_tauSubst (σ : L.Term Var →[L] L.Term Var')
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term Var) :
    (fun e : L.Term Var × L.Term Var ↦ (σ e.1, σ e.2)) '' tauSubst τ φ = tauSubst τ (σ φ) := by
  ext ⟨u, w⟩; simp

/-- Realizing all equations of `tauSubst τ φ` under `v : Var → A` is equivalent to equalizing all
defining pairs `p ∈ τ` at `![φ.realize v]`. -/
theorem forall_realize_tauSubst_iff {A : Type w} [L.Structure A]
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term Var) (v : Var → A) :
    (∀ e ∈ tauSubst τ φ, e.1.realize v = e.2.realize v) ↔
      ∀ p ∈ τ, p.1.realize ![φ.realize v] = p.2.realize ![φ.realize v] := by
  refine ⟨fun h ⟨δ, ε⟩ hτ ↦ by simpa using h (substSingle δ φ, substSingle ε φ) ⟨(δ, ε), hτ, rfl⟩,
    ?_⟩
  rintro h _ ⟨⟨δ, ε⟩, hτ, rfl⟩; simpa using h (δ, ε) hτ

/-- Formula-set equation transformer `τ(Γ) = ⋃ γ ∈ Γ, τ(γ)`. -/
def tauSubstSet (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Γ : Set (L.Term Var)) :
    Set (L.Term Var × L.Term Var) := ⋃ γ ∈ Γ, tauSubst τ γ

/-- Definitional equality for `tauSubstSet`. -/
theorem tauSubstSet_def (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Γ : Set (L.Term Var)) :
    tauSubstSet τ Γ = ⋃ γ ∈ Γ, tauSubst τ γ := rfl

@[simp, grind =] theorem mem_tauSubstSet {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Γ : Set (L.Term Var)} {e : L.Term Var × L.Term Var} :
    e ∈ tauSubstSet τ Γ ↔ ∃ γ ∈ Γ, e ∈ tauSubst τ γ := by simp [tauSubstSet_def]

@[simp] theorem tauSubstSet_empty (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) :
    tauSubstSet τ (∅ : Set (L.Term Var)) = ∅ := by simp [tauSubstSet_def]

@[simp] theorem tauSubstSet_singleton (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (φ : L.Term Var) : tauSubstSet τ {φ} = tauSubst τ φ := by simp [tauSubstSet_def]

/-- `tauSubstSet` distributes over `insert`. -/
theorem tauSubstSet_insert (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term Var)
    (Γ : Set (L.Term Var)) : tauSubstSet τ (insert φ Γ) = tauSubst τ φ ∪ tauSubstSet τ Γ := by
  simp [tauSubstSet_def]

/-- `tauSubstSet` distributes over binary unions. -/
theorem tauSubstSet_union (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Γ Δ : Set (L.Term Var)) :
    tauSubstSet τ (Γ ∪ Δ) = tauSubstSet τ Γ ∪ tauSubstSet τ Δ := by
  ext e; simp [or_and_right, exists_or]

/-- `tauSubstSet` distributes over arbitrary indexed unions. -/
theorem tauSubstSet_iUnion {ι : Sort*} (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (Γ : ι → Set (L.Term Var)) : tauSubstSet τ (⋃ i, Γ i) = ⋃ i, tauSubstSet τ (Γ i) := by
  ext e; simp only [mem_tauSubstSet, Set.mem_iUnion]
  exact ⟨fun ⟨γ, ⟨i, hγ⟩, he⟩ ↦ ⟨i, γ, hγ, he⟩, fun ⟨i, γ, hγ, he⟩ ↦ ⟨γ, ⟨i, hγ⟩, he⟩⟩

/-- `tauSubstSet` distributes over bounded unions. -/
theorem tauSubstSet_biUnion {α : Type*} (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (S : Set α) (Γ : α → Set (L.Term Var)) :
    tauSubstSet τ (⋃ x ∈ S, Γ x) = ⋃ x ∈ S, tauSubstSet τ (Γ x) := by
  ext e; simp only [mem_tauSubstSet, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨γ, ⟨x, hx, hγ⟩, he⟩ ↦ ⟨x, hx, γ, hγ, he⟩,
    fun ⟨x, hx, γ, hγ, he⟩ ↦ ⟨γ, ⟨x, hx, hγ⟩, he⟩⟩

/-- `tauSubstSet τ` is monotone in the formula set `Γ`. -/
theorem tauSubstSet_mono (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    {Γ Δ : Set (L.Term Var)} (h : Γ ⊆ Δ) : tauSubstSet τ Γ ⊆ tauSubstSet τ Δ :=
  Set.biUnion_mono h fun _ _ ↦ Set.Subset.rfl

/-- Uniform term substitution commutes with `tauSubstSet`. -/
@[simp] theorem image_subst_tauSubstSet (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (Γ : Set (L.Term Var)) (s : Var → L.Term Var') :
    (fun e : L.Term Var × L.Term Var ↦ (e.1.subst s, e.2.subst s)) '' tauSubstSet τ Γ =
      tauSubstSet τ ((fun ψ ↦ ψ.subst s) '' Γ) := by
  ext ⟨u, w⟩
  simp only [Set.mem_image, mem_tauSubstSet, mem_tauSubst, Prod.exists, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨γ, hγ, ⟨δ, ε, hτ, rfl, rfl⟩⟩, rfl, rfl⟩
    exact ⟨γ.subst s, ⟨γ, hγ, rfl⟩, δ, ε, hτ, by simp, by simp⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, δ, ε, hτ, rfl, rfl⟩
    exact ⟨substSingle δ γ, substSingle ε γ, ⟨γ, hγ, ⟨δ, ε, hτ, rfl, rfl⟩⟩, by simp, by simp⟩

/-- Realizing all equations of `tauSubstSet τ Γ` under `v : Var → A` holds iff every `γ ∈ Γ`
satisfies all defining equations of `τ` at `![γ.realize v]`. -/
theorem forall_realize_tauSubstSet_iff {A : Type w} [L.Structure A]
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Γ : Set (L.Term Var)) (v : Var → A) :
    (∀ e ∈ tauSubstSet τ Γ, e.1.realize v = e.2.realize v) ↔
      ∀ γ ∈ Γ, ∀ p ∈ τ, p.1.realize ![γ.realize v] = p.2.realize ![γ.realize v] := by
  simp only [mem_tauSubstSet]
  exact ⟨fun h γ hγ ↦ (forall_realize_tauSubst_iff τ γ v).mp fun e he ↦ h e ⟨γ, hγ, he⟩,
    fun h e ⟨γ, hγ, he⟩ ↦ (forall_realize_tauSubst_iff τ γ v).mpr (h γ hγ) e he⟩

/-- Two-variable formula transformer `ρ(e)` evaluating a system `ρ` of binary equivalence formulas
at an equation `e = (e.1, e.2)`. -/
def rhoSubst (ρ : Set (L.Term (Fin 2))) (e : L.Term Var × L.Term Var) : Set (L.Term Var) :=
  substPairSet ρ e.1 e.2

/-- Definitional equality for `rhoSubst`. -/
theorem rhoSubst_def (ρ : Set (L.Term (Fin 2))) (e : L.Term Var × L.Term Var) :
    rhoSubst ρ e = substPairSet ρ e.1 e.2 := rfl

@[simp, grind =] theorem mem_rhoSubst {ρ : Set (L.Term (Fin 2))}
    {e : L.Term Var × L.Term Var} {χ : L.Term Var} :
    χ ∈ rhoSubst ρ e ↔ ∃ α ∈ ρ, substPair α e.1 e.2 = χ := Iff.rfl

@[simp] theorem rhoSubst_empty (e : L.Term Var × L.Term Var) :
    rhoSubst (∅ : Set (L.Term (Fin 2))) e = ∅ := by ext; simp

/-- `rhoSubst` on a singleton `{α}` produces `{substPair α e.1 e.2}`. -/
@[simp] theorem rhoSubst_singleton (α : L.Term (Fin 2)) (e : L.Term Var × L.Term Var) :
    rhoSubst {α} e = {substPair α e.1 e.2} := substPairSet_singleton α e.1 e.2

/-- Uniform term substitution commutes with `rhoSubst`. -/
@[simp] theorem image_subst_rhoSubst (ρ : Set (L.Term (Fin 2))) (e : L.Term Var × L.Term Var)
    (s : Var → L.Term Var') :
    (fun χ ↦ χ.subst s) '' rhoSubst ρ e = rhoSubst ρ (e.1.subst s, e.2.subst s) :=
  image_subst_substPairSet ρ e.1 e.2 s

/-- Term-algebra homomorphisms commute with `rhoSubst`. -/
@[simp] theorem image_hom_rhoSubst (σ : L.Term Var →[L] L.Term Var') (ρ : Set (L.Term (Fin 2)))
    (e : L.Term Var × L.Term Var) : σ '' rhoSubst ρ e = rhoSubst ρ (σ e.1, σ e.2) := by ext; simp

/-- Every formula in `rhoSubst ρ e` realizes into `G` under `v` iff `α.realize ![e.1.realize v,
e.2.realize v] ∈ G` for every `α ∈ ρ`. -/
theorem forall_realize_mem_rhoSubst_iff {A : Type w} [L.Structure A] (ρ : Set (L.Term (Fin 2)))
    (e : L.Term Var × L.Term Var) (v : Var → A) (G : Set A) :
    (∀ χ ∈ rhoSubst ρ e, χ.realize v ∈ G) ↔
      ∀ α ∈ ρ, α.realize ![e.1.realize v, e.2.realize v] ∈ G := by simp

/-- Equation-set formula transformer `ρ(E) = ⋃ e ∈ E, ρ(e)`. -/
def rhoSubstSet (ρ : Set (L.Term (Fin 2))) (E : Set (L.Term Var × L.Term Var)) :
    Set (L.Term Var) := ⋃ e ∈ E, rhoSubst ρ e

/-- Definitional equality for `rhoSubstSet`. -/
theorem rhoSubstSet_def (ρ : Set (L.Term (Fin 2))) (E : Set (L.Term Var × L.Term Var)) :
    rhoSubstSet ρ E = ⋃ e ∈ E, rhoSubst ρ e := rfl

@[simp, grind =] theorem mem_rhoSubstSet {ρ : Set (L.Term (Fin 2))}
    {E : Set (L.Term Var × L.Term Var)} {χ : L.Term Var} :
    χ ∈ rhoSubstSet ρ E ↔ ∃ e ∈ E, χ ∈ rhoSubst ρ e := by simp [rhoSubstSet_def]

@[simp] theorem rhoSubstSet_empty (ρ : Set (L.Term (Fin 2))) :
    rhoSubstSet ρ (∅ : Set (L.Term Var × L.Term Var)) = ∅ := by simp [rhoSubstSet_def]

@[simp] theorem rhoSubstSet_singleton (ρ : Set (L.Term (Fin 2))) (e : L.Term Var × L.Term Var) :
    rhoSubstSet ρ {e} = rhoSubst ρ e := by simp [rhoSubstSet_def]

/-- `rhoSubstSet` distributes over `insert`. -/
theorem rhoSubstSet_insert (ρ : Set (L.Term (Fin 2))) (e : L.Term Var × L.Term Var)
    (E : Set (L.Term Var × L.Term Var)) :
    rhoSubstSet ρ (insert e E) = rhoSubst ρ e ∪ rhoSubstSet ρ E := by simp [rhoSubstSet_def]

/-- `rhoSubstSet` distributes over binary unions. -/
theorem rhoSubstSet_union (ρ : Set (L.Term (Fin 2))) (E₁ E₂ : Set (L.Term Var × L.Term Var)) :
    rhoSubstSet ρ (E₁ ∪ E₂) = rhoSubstSet ρ E₁ ∪ rhoSubstSet ρ E₂ := by
  ext χ; simp [or_and_right, exists_or]

/-- `rhoSubstSet` distributes over arbitrary indexed unions. -/
theorem rhoSubstSet_iUnion {ι : Sort*} (ρ : Set (L.Term (Fin 2)))
    (E : ι → Set (L.Term Var × L.Term Var)) :
    rhoSubstSet ρ (⋃ i, E i) = ⋃ i, rhoSubstSet ρ (E i) := by
  ext χ; simp only [mem_rhoSubstSet, Set.mem_iUnion]
  exact ⟨fun ⟨e, ⟨i, he⟩, hχ⟩ ↦ ⟨i, e, he, hχ⟩, fun ⟨i, e, he, hχ⟩ ↦ ⟨e, ⟨i, he⟩, hχ⟩⟩

/-- `rhoSubstSet` distributes over bounded unions. -/
theorem rhoSubstSet_biUnion {α : Type*} (ρ : Set (L.Term (Fin 2))) (S : Set α)
    (E : α → Set (L.Term Var × L.Term Var)) :
    rhoSubstSet ρ (⋃ x ∈ S, E x) = ⋃ x ∈ S, rhoSubstSet ρ (E x) := by
  ext χ; simp only [mem_rhoSubstSet, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨e, ⟨x, hx, he⟩, hχ⟩ ↦ ⟨x, hx, e, he, hχ⟩,
    fun ⟨x, hx, e, he, hχ⟩ ↦ ⟨e, ⟨x, hx, he⟩, hχ⟩⟩

/-- `rhoSubstSet` on `Set.range f` equals the indexed union `⋃ i, rhoSubst ρ (f i)`. -/
theorem rhoSubstSet_range {ι : Sort*} (ρ : Set (L.Term (Fin 2)))
    (f : ι → L.Term Var × L.Term Var) : rhoSubstSet ρ (Set.range f) = ⋃ i, rhoSubst ρ (f i) := by
  rw [rhoSubstSet_def, Set.biUnion_range]

/-- `rhoSubstSet ρ` is monotone in the equation set `E`. -/
theorem rhoSubstSet_mono (ρ : Set (L.Term (Fin 2)))
    {E₁ E₂ : Set (L.Term Var × L.Term Var)} (h : E₁ ⊆ E₂) :
    rhoSubstSet ρ E₁ ⊆ rhoSubstSet ρ E₂ := Set.biUnion_mono h fun _ _ ↦ Set.Subset.rfl

/-- Uniform term substitution commutes with `rhoSubstSet`. -/
@[simp] theorem image_subst_rhoSubstSet (ρ : Set (L.Term (Fin 2)))
    (E : Set (L.Term Var × L.Term Var)) (s : Var → L.Term Var') :
    (fun χ ↦ χ.subst s) '' rhoSubstSet ρ E =
      rhoSubstSet ρ ((fun e ↦ (e.1.subst s, e.2.subst s)) '' E) := by
  ext ψ; simp only [Set.mem_image, mem_rhoSubstSet, mem_rhoSubst, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, b, he, α, hα, rfl⟩, rfl⟩
    exact ⟨a.subst s, b.subst s, ⟨a, b, he, rfl⟩, α, hα, by simp⟩
  · rintro ⟨_, _, ⟨a, b, he, rfl, rfl⟩, α, hα, rfl⟩
    exact ⟨substPair α a b, ⟨a, b, he, α, hα, rfl⟩, by simp⟩

end StructuralTransformers

/-! ### Blok-Pigozzi / Czelakowski Algebraizability and Derived Equivalence Laws -/

namespace VarSententialLogic

section Definitions

variable {L : Language.{u, v}} {Var : Type uV}

/-- Czelakowski algebraizability of a sentential logic `Λ` with respect to a class `K` of bundled
`L`-structures via defining equations `τ` and equivalence formulas `ρ`:
`(Alg1)` `Γ ⊢_Λ φ ↔ τ(Γ) ⊨_K τ(φ)` and `(Alg2)` `{(φ, ψ)} ≡_K τ(ρ(φ, ψ))` for all `Γ, φ, ψ`. -/
def IsAlgebraizableWith (Λ : L.VarSententialLogic.{u, v, uV} Var)
    (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (ρ : Set (L.Term (Fin 2))) : Prop :=
  (∀ (Γ : Set (L.Term Var)) (φ : L.Term Var),
      Λ.Entails Γ φ ↔ EquationalEntailsSet K (tauSubstSet τ Γ) (tauSubst τ φ)) ∧
    ∀ φ ψ : L.Term Var, EquationalEquiv K {(φ, ψ)} (tauSubstSet τ (rhoSubst ρ (φ, ψ)))

/-- Definitional equality for `VarSententialLogic.IsAlgebraizableWith`. -/
theorem isAlgebraizableWith_def (Λ : L.VarSententialLogic.{u, v, uV} Var)
    (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (ρ : Set (L.Term (Fin 2))) :
    Λ.IsAlgebraizableWith K τ ρ =
      ((∀ (Γ : Set (L.Term Var)) (φ : L.Term Var),
          Λ.Entails Γ φ ↔ EquationalEntailsSet K (tauSubstSet τ Γ) (tauSubst τ φ)) ∧
        ∀ φ ψ : L.Term Var, EquationalEquiv K {(φ, ψ)} (tauSubstSet τ (rhoSubst ρ (φ, ψ)))) := rfl

@[grind =] theorem isAlgebraizableWith_iff {Λ : L.VarSententialLogic.{u, v, uV} Var}
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {ρ : Set (L.Term (Fin 2))} :
    Λ.IsAlgebraizableWith K τ ρ ↔
      (∀ (Γ : Set (L.Term Var)) (φ : L.Term Var),
          Λ.Entails Γ φ ↔ EquationalEntailsSet K (tauSubstSet τ Γ) (tauSubst τ φ)) ∧
        ∀ φ ψ : L.Term Var, EquationalEquiv K {(φ, ψ)} (tauSubstSet τ (rhoSubst ρ (φ, ψ))) :=
  Iff.rfl

/-- Condition `(Alg1)` of `IsAlgebraizableWith`: `Γ ⊢_Λ φ ↔ τ(Γ) ⊨_K τ(φ)`. -/
theorem IsAlgebraizableWith.alg1 {Λ : L.VarSententialLogic.{u, v, uV} Var}
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {ρ : Set (L.Term (Fin 2))}
    (h : Λ.IsAlgebraizableWith K τ ρ) (Γ : Set (L.Term Var)) (φ : L.Term Var) :
    Λ.Entails Γ φ ↔ EquationalEntailsSet K (tauSubstSet τ Γ) (tauSubst τ φ) := h.1 Γ φ

/-- Condition `(Alg2)` of `IsAlgebraizableWith`: `{(φ, ψ)} ≡_K τ(ρ(φ, ψ))`. -/
theorem IsAlgebraizableWith.alg2 {Λ : L.VarSententialLogic.{u, v, uV} Var}
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {ρ : Set (L.Term (Fin 2))}
    (h : Λ.IsAlgebraizableWith K τ ρ) (φ ψ : L.Term Var) :
    EquationalEquiv K {(φ, ψ)} (tauSubstSet τ (rhoSubst ρ (φ, ψ))) := h.2 φ ψ

/-- Finitary Blok-Pigozzi algebraizability of `Λ` with respect to `K`, witnessed by finite sets
`τ` of unary defining equations and `ρ` of binary equivalence formulas. -/
def IsAlgebraizable (Λ : L.VarSententialLogic.{u, v, uV} Var)
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) : Prop :=
  ∃ (τ : Finset (L.Term (Fin 1) × L.Term (Fin 1))) (ρ : Finset (L.Term (Fin 2))),
    Λ.IsAlgebraizableWith K (↑τ) (↑ρ)

/-- Definitional equality for `VarSententialLogic.IsAlgebraizable`. -/
theorem isAlgebraizable_def (Λ : L.VarSententialLogic.{u, v, uV} Var)
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) :
    Λ.IsAlgebraizable K =
      ∃ (τ : Finset (L.Term (Fin 1) × L.Term (Fin 1))) (ρ : Finset (L.Term (Fin 2))),
        Λ.IsAlgebraizableWith K (↑τ) (↑ρ) := rfl

@[grind =] theorem isAlgebraizable_iff {Λ : L.VarSententialLogic.{u, v, uV} Var}
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} :
    Λ.IsAlgebraizable K ↔
      ∃ (τ : Finset (L.Term (Fin 1) × L.Term (Fin 1))) (ρ : Finset (L.Term (Fin 2))),
        Λ.IsAlgebraizableWith K (↑τ) (↑ρ) := Iff.rfl

end Definitions

section QuasivarietyAndSyntacticLaws

variable {L : Language.{u, v}} {Var : Type uV} {Λ : L.VarSententialLogic.{u, v, uV} Var}
  {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
  {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {ρ : Set (L.Term (Fin 2))}

/-- `IsAlgebraizableWith` is invariant under `classS`. -/
@[simp, grind =] theorem isAlgebraizableWith_classS_iff :
    Λ.IsAlgebraizableWith (classS K) τ ρ ↔ Λ.IsAlgebraizableWith K τ ρ := by
  simp [IsAlgebraizableWith]

/-- `IsAlgebraizableWith` is invariant under `classP`. -/
@[simp, grind =] theorem isAlgebraizableWith_classP_iff :
    Λ.IsAlgebraizableWith (classP K) τ ρ ↔ Λ.IsAlgebraizableWith K τ ρ := by
  simp [IsAlgebraizableWith]

/-- `IsAlgebraizableWith` is invariant under the quasivariety operator `classS (classP K)`. -/
@[grind =] theorem isAlgebraizableWith_classS_classP_iff :
    Λ.IsAlgebraizableWith (classS (classP K)) τ ρ ↔ Λ.IsAlgebraizableWith K τ ρ := by
  rw [isAlgebraizableWith_classS_iff, isAlgebraizableWith_classP_iff]

/-- `IsAlgebraizable` is invariant under `classS`. -/
@[simp, grind =] theorem isAlgebraizable_classS_iff :
    Λ.IsAlgebraizable (classS K) ↔ Λ.IsAlgebraizable K := by simp [IsAlgebraizable]

/-- `IsAlgebraizable` is invariant under `classP`. -/
@[simp, grind =] theorem isAlgebraizable_classP_iff :
    Λ.IsAlgebraizable (classP K) ↔ Λ.IsAlgebraizable K := by simp [IsAlgebraizable]

/-- `IsAlgebraizable` is invariant under the quasivariety operator `classS (classP K)`. -/
@[grind =] theorem isAlgebraizable_classS_classP_iff :
    Λ.IsAlgebraizable (classS (classP K)) ↔ Λ.IsAlgebraizable K := by
  rw [isAlgebraizable_classS_iff, isAlgebraizable_classP_iff]

/-- Set-to-set version of `(Alg1)`: `Γ ⊢_Λ Φ ↔ τ(Γ) ⊨_K τ(Φ)`. -/
theorem IsAlgebraizableWith.entailsSet_iff (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (Γ Φ : Set (L.Term Var)) :
    Λ.EntailsSet Γ Φ ↔ EquationalEntailsSet K (tauSubstSet τ Γ) (tauSubstSet τ Φ) := by
  rw [VarSententialLogic.entailsSet_iff, tauSubstSet_def τ Φ, equationalEntailsSet_biUnion]
  exact forall₂_congr fun φ _ ↦ hAlg.alg1 Γ φ

/-- Equation-set version of `(Alg2)`: `E₀ ≡_K τ(ρ(E₀))` for every equation set `E₀`. -/
theorem IsAlgebraizableWith.equationalEquiv_tauSubstSet_rhoSubstSet
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (E₀ : Set (L.Term Var × L.Term Var)) :
    EquationalEquiv K E₀ (tauSubstSet τ (rhoSubstSet ρ E₀)) := by
  have hU : E₀ = ⋃ e ∈ E₀, ({e} : Set (L.Term Var × L.Term Var)) := by ext; simp
  conv_lhs => rw [hU]
  rw [rhoSubstSet_def, tauSubstSet_biUnion]
  exact EquationalEquiv.biUnion fun ⟨φ, ψ⟩ _ ↦ hAlg.alg2 φ ψ

/-- Dual equational-to-sentential equivalence: `E₀ ⊨_K e ↔ ρ(E₀) ⊢_Λ ρ(e)`. -/
theorem IsAlgebraizableWith.equationalEntails_iff (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (E₀ : Set (L.Term Var × L.Term Var)) (e : L.Term Var × L.Term Var) :
    EquationalEntails K E₀ e ↔ Λ.EntailsSet (rhoSubstSet ρ E₀) (rhoSubst ρ e) := by
  rw [hAlg.entailsSet_iff, ← equationalEntailsSet_singleton]
  exact (hAlg.equationalEquiv_tauSubstSet_rhoSubstSet E₀).equationalEntailsSet_congr
    (hAlg.alg2 e.1 e.2)

/-- Set-valued dual equational-to-sentential equivalence: `E₀ ⊨_K E ↔ ρ(E₀) ⊢_Λ ρ(E)`. -/
theorem IsAlgebraizableWith.equationalEntailsSet_iff (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (E₀ E : Set (L.Term Var × L.Term Var)) :
    EquationalEntailsSet K E₀ E ↔ Λ.EntailsSet (rhoSubstSet ρ E₀) (rhoSubstSet ρ E) := by
  rw [_root_.FirstOrder.Language.equationalEntailsSet_iff, rhoSubstSet_def ρ E, entailsSet_biUnion]
  exact forall₂_congr fun e _ ↦ hAlg.equationalEntails_iff E₀ e

/-- Dual round-trip interderivability `{φ} ⊣⊢_Λ ρ(τ(φ))` for every formula `φ`. -/
theorem IsAlgebraizableWith.entailsSet_rho_tau (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (φ : L.Term Var) :
    Λ.EntailsSet {φ} (rhoSubstSet ρ (tauSubst τ φ)) ∧
      Λ.EntailsSet (rhoSubstSet ρ (tauSubst τ φ)) {φ} := by
  have hEq := hAlg.equationalEquiv_tauSubstSet_rhoSubstSet (tauSubst τ φ)
  refine ⟨?_, ?_⟩
  · rw [hAlg.entailsSet_iff, tauSubstSet_singleton]; exact hEq.1
  · rw [entailsSet_singleton, hAlg.alg1]; exact hEq.2

/-- Set-level round-trip interderivability `Γ ⊣⊢_Λ ρ(τ(Γ))` for every formula set `Γ`. -/
theorem IsAlgebraizableWith.entailsSet_rho_tau_set (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (Γ : Set (L.Term Var)) :
    Λ.EntailsSet Γ (rhoSubstSet ρ (tauSubstSet τ Γ)) ∧
      Λ.EntailsSet (rhoSubstSet ρ (tauSubstSet τ Γ)) Γ := by
  have hEq := hAlg.equationalEquiv_tauSubstSet_rhoSubstSet (tauSubstSet τ Γ)
  rw [hAlg.entailsSet_iff, hAlg.entailsSet_iff]; exact hEq

/-- Every nontrivial logic algebraizable with respect to `K` requires a nontrivial structure in
`K`. -/
theorem IsAlgebraizableWith.exists_nontrivial_of_isNontrivial
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hn : Λ.IsNontrivial) :
    ∃ A ∈ K, Nontrivial A := by
  rcases hn with ⟨Γ, φ, hnot⟩
  rw [hAlg.alg1, _root_.FirstOrder.Language.equationalEntailsSet_iff] at hnot; push Not at hnot
  rcases hnot with ⟨e, _, hne⟩
  rw [_root_.FirstOrder.Language.equationalEntails_iff] at hne; push Not at hne
  rcases hne with ⟨A, hA, v, _, hv⟩
  exact ⟨A, hA, ⟨e.1.realize v, e.2.realize v, hv⟩⟩

/-- Syntactic reflexivity of `ρ`: `∅ ⊢_Λ ρ(φ, φ)` for every formula `φ`. -/
theorem IsAlgebraizableWith.entailsSet_rho_self (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (φ : L.Term Var) : Λ.EntailsSet ∅ (rhoSubst ρ (φ, φ)) := by
  simpa using (hAlg.equationalEntails_iff ∅ (φ, φ)).mp (equationalEntails_refl φ)

/-- Every binary equivalence formula `α ∈ ρ` instantiated diagonally at `(φ, φ)` is a theorem of
`Λ`. -/
theorem IsAlgebraizableWith.isTheorem_substPair_self (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (φ : L.Term Var) : ∀ α ∈ ρ, Λ.IsTheorem (substPair α φ φ) :=
  fun α hα ↦ hAlg.entailsSet_rho_self φ (substPair α φ φ) ⟨α, hα, rfl⟩

/-- Syntactic symmetry of `ρ`: `ρ(φ, ψ) ⊢_Λ ρ(ψ, φ)` for all formulas `φ, ψ`. -/
theorem IsAlgebraizableWith.entailsSet_rho_symm (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (φ ψ : L.Term Var) : Λ.EntailsSet (rhoSubst ρ (φ, ψ)) (rhoSubst ρ (ψ, φ)) := by
  have hsym : EquationalEntails K {(φ, ψ)} (ψ, φ) :=
    equationalEntails_symm (mem_equationalEntails (Set.mem_singleton (φ, ψ)))
  simpa using (hAlg.equationalEntails_iff {(φ, ψ)} (ψ, φ)).mp hsym

/-- Syntactic transitivity of `ρ`: `ρ(φ, ψ) ∪ ρ(ψ, χ) ⊢_Λ ρ(φ, χ)` for all formulas `φ, ψ, χ`. -/
theorem IsAlgebraizableWith.entailsSet_rho_trans (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (φ ψ χ : L.Term Var) :
    Λ.EntailsSet (rhoSubst ρ (φ, ψ) ∪ rhoSubst ρ (ψ, χ)) (rhoSubst ρ (φ, χ)) := by
  have htr : EquationalEntails K {(φ, ψ), (ψ, χ)} (φ, χ) :=
    equationalEntails_trans (mem_equationalEntails (Set.mem_insert (φ, ψ) {(ψ, χ)}))
      (mem_equationalEntails (Set.mem_insert_of_mem (φ, ψ) (Set.mem_singleton (ψ, χ))))
  simpa [rhoSubstSet_insert] using (hAlg.equationalEntails_iff {(φ, ψ), (ψ, χ)} (φ, χ)).mp htr

/-- Syntactic operation congruence of `ρ`: `⋃ i, ρ(ts₁ i, ts₂ i) ⊢_Λ ρ(f(ts₁), f(ts₂))` for every
`n`-ary function symbol `f : L.Functions n` and tuples `ts₁, ts₂ : Fin n → L.Term Var`. -/
theorem IsAlgebraizableWith.entailsSet_rho_func (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term Var) :
    Λ.EntailsSet (⋃ i : Fin n, rhoSubst ρ (ts₁ i, ts₂ i))
      (rhoSubst ρ (Term.func f ts₁, Term.func f ts₂)) := by
  have hcong : EquationalEntails K (Set.range fun i : Fin n ↦ (ts₁ i, ts₂ i))
      (Term.func f ts₁, Term.func f ts₂) :=
    equationalEntails_func f fun i ↦ mem_equationalEntails ⟨i, rfl⟩
  simpa [rhoSubstSet_range] using
    (hAlg.equationalEntails_iff (Set.range fun i : Fin n ↦ (ts₁ i, ts₂ i))
      (Term.func f ts₁, Term.func f ts₂)).mp hcong

/-- Syntactic detachment (generalized modus ponens) of `ρ`: `{φ} ∪ ρ(φ, ψ) ⊢_Λ ψ` for all
formulas `φ, ψ`. -/
theorem IsAlgebraizableWith.entails_of_rho (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (φ ψ : L.Term Var) : Λ.Entails (insert φ (rhoSubst ρ (φ, ψ))) ψ := by
  rw [hAlg.alg1, tauSubstSet_insert, _root_.FirstOrder.Language.equationalEntailsSet_iff]
  rintro _ ⟨p, hp, rfl⟩ A hA v hv
  have hφψ : φ.realize v = ψ.realize v :=
    (hAlg.alg2 φ ψ).2 (φ, ψ) (Set.mem_singleton _) A hA v fun e he ↦ hv e (Or.inr he)
  have hpφ : (substSingle p.1 φ).realize v = (substSingle p.2 φ).realize v :=
    hv (substSingle p.1 φ, substSingle p.2 φ) (Or.inl ⟨p, hp, rfl⟩)
  rw [realize_substSingle, realize_substSingle] at hpφ ⊢
  rwa [hφψ] at hpφ

end QuasivarietyAndSyntacticLaws

/-! ### Semantic Deductive-Filter Laws and the `ρ`-Congruence -/

section FilterLaws

variable {L : Language.{u, v}} {Var : Type uV} [Infinite Var]
  {Λ : L.VarSententialLogic.{u, v, uV} Var}
  {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
  {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {ρ : Set (L.Term (Fin 2))}
  {B : Type w'} [L.Structure B] {G : Set B}

/-- Reflexivity of `ρ` on any `Λ`-filter `G`: `α.realize ![b, b] ∈ G` for all `b : B` and
`α ∈ ρ`. -/
theorem IsAlgebraizableWith.rho_self_mem_of_isLogicFilter
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) (b : B) :
    ∀ α ∈ ρ, α.realize ![b, b] ∈ G := by
  intro α hα
  let x₀ : Var := Infinite.natEmbedding Var 0
  have hthm := hAlg.isTheorem_substPair_self (Term.var x₀) α hα
  simpa using isLogicFilter_iff.mp hG hthm (fun _ ↦ b) fun _ h ↦ False.elim h

/-- Symmetry of `ρ` on any `Λ`-filter `G`: if `α.realize ![a, b] ∈ G` for all `α ∈ ρ`, then
`α.realize ![b, a] ∈ G` for all `α ∈ ρ`. -/
theorem IsAlgebraizableWith.rho_symm_of_isLogicFilter
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) {a b : B}
    (hab : ∀ α ∈ ρ, α.realize ![a, b] ∈ G) : ∀ α ∈ ρ, α.realize ![b, a] ∈ G := by
  intro α hα; classical
  let emb := Infinite.natEmbedding Var
  let v : Var → B := fun z ↦ if z = emb 0 then a else b
  have hv₀ : v (emb 0) = a := by simp [v]
  have hv₁ : v (emb 1) = b := by simp [v, emb.injective.eq_iff]
  have hent := hAlg.entailsSet_rho_symm (Term.var (emb 0)) (Term.var (emb 1))
    (substPair α (Term.var (emb 1)) (Term.var (emb 0))) ⟨α, hα, rfl⟩
  have hprem : ∀ γ ∈ rhoSubst ρ (Term.var (emb 0), Term.var (emb 1)), γ.realize v ∈ G := by
    rintro _ ⟨β, hβ, rfl⟩; simpa [hv₀, hv₁] using hab β hβ
  simpa [hv₀, hv₁] using isLogicFilter_iff.mp hG hent v hprem

/-- Transitivity of `ρ` on any `Λ`-filter `G`. -/
theorem IsAlgebraizableWith.rho_trans_of_isLogicFilter
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) {a b c : B}
    (hab : ∀ α ∈ ρ, α.realize ![a, b] ∈ G) (hbc : ∀ α ∈ ρ, α.realize ![b, c] ∈ G) :
    ∀ α ∈ ρ, α.realize ![a, c] ∈ G := by
  intro α hα; classical
  let emb := Infinite.natEmbedding Var
  let v : Var → B := fun z ↦ if z = emb 0 then a else if z = emb 1 then b else c
  have hv₀ : v (emb 0) = a := by simp [v]
  have hv₁ : v (emb 1) = b := by simp [v, emb.injective.eq_iff]
  have hv₂ : v (emb 2) = c := by simp [v, emb.injective.eq_iff]
  have hent := hAlg.entailsSet_rho_trans (Term.var (emb 0)) (Term.var (emb 1)) (Term.var (emb 2))
    (substPair α (Term.var (emb 0)) (Term.var (emb 2))) ⟨α, hα, rfl⟩
  have hprem : ∀ γ ∈ rhoSubst ρ (Term.var (emb 0), Term.var (emb 1)) ∪
      rhoSubst ρ (Term.var (emb 1), Term.var (emb 2)), γ.realize v ∈ G := by
    rintro γ (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩)
    · simpa [hv₀, hv₁] using hab β hβ
    · simpa [hv₁, hv₂] using hbc β hβ
  simpa [hv₀, hv₂] using isLogicFilter_iff.mp hG hent v hprem

/-- Operation congruence of `ρ` on any `Λ`-filter `G` under every `f : L.Functions n`. -/
theorem IsAlgebraizableWith.rho_funMap_of_isLogicFilter
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G)
    {n : ℕ} (f : L.Functions n) {x y : Fin n → B}
    (hxy : ∀ i, ∀ α ∈ ρ, α.realize ![x i, y i] ∈ G) :
    ∀ α ∈ ρ, α.realize ![Structure.funMap f x, Structure.funMap f y] ∈ G := by
  cases n with
  | zero =>
    rw [show x = y from funext fun i ↦ Fin.elim0 i]
    exact hAlg.rho_self_mem_of_isLogicFilter hG (Structure.funMap f y)
  | succ m =>
    intro α hα; classical
    let emb := Infinite.natEmbedding Var
    let ts₁ : Fin (m + 1) → L.Term Var := fun i ↦ Term.var (emb (2 * i.val))
    let ts₂ : Fin (m + 1) → L.Term Var := fun i ↦ Term.var (emb (2 * i.val + 1))
    let v : Var → B := fun z ↦
      if h₁ : ∃ i : Fin (m + 1), z = emb (2 * i.val) then x h₁.choose
      else if h₂ : ∃ i : Fin (m + 1), z = emb (2 * i.val + 1) then y h₂.choose
      else x 0
    have hv₁ : ∀ i : Fin (m + 1), v (emb (2 * i.val)) = x i := fun i ↦ by
      dsimp only [v]; split_ifs with h₁
      · have hinj := emb.injective h₁.choose_spec
        exact congrArg x (Fin.ext (by omega))
      · exact False.elim (h₁ ⟨i, rfl⟩)
      · exact False.elim (h₁ ⟨i, rfl⟩)
    have hv₂ : ∀ i : Fin (m + 1), v (emb (2 * i.val + 1)) = y i := fun i ↦ by
      dsimp only [v]; split_ifs with h₁ h₂
      · rcases h₁ with ⟨j, hj⟩; have hinj := emb.injective hj; omega
      · have hinj := emb.injective h₂.choose_spec
        exact congrArg y (Fin.ext (by omega))
      · exact False.elim (h₂ ⟨i, rfl⟩)
    have hent := hAlg.entailsSet_rho_func f ts₁ ts₂
      (substPair α (Term.func f ts₁) (Term.func f ts₂)) ⟨α, hα, rfl⟩
    have hprem : ∀ γ ∈ (⋃ i : Fin (m + 1), rhoSubst ρ (ts₁ i, ts₂ i)), γ.realize v ∈ G := by
      intro γ hγ; rcases Set.mem_iUnion.mp hγ with ⟨i, β, hβ, rfl⟩
      simpa [ts₁, ts₂, hv₁ i, hv₂ i] using hxy i β hβ
    have hfx : (Term.func f ts₁).realize v = Structure.funMap f x :=
      congrArg (Structure.funMap f) (funext hv₁)
    have hfy : (Term.func f ts₂).realize v = Structure.funMap f y :=
      congrArg (Structure.funMap f) (funext hv₂)
    simpa [hfx, hfy] using isLogicFilter_iff.mp hG hent v hprem

/-- Detachment (compatibility) of `ρ` on any `Λ`-filter `G`: `a ∈ G` and
`∀ α ∈ ρ, α.realize ![a, b] ∈ G` imply `b ∈ G`. -/
theorem IsAlgebraizableWith.rho_detachment_of_isLogicFilter
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) {a b : B}
    (ha : a ∈ G) (hab : ∀ α ∈ ρ, α.realize ![a, b] ∈ G) : b ∈ G := by
  classical
  let emb := Infinite.natEmbedding Var
  let v : Var → B := fun z ↦ if z = emb 0 then a else b
  have hv₀ : v (emb 0) = a := by simp [v]
  have hv₁ : v (emb 1) = b := by simp [v, emb.injective.eq_iff]
  have hent := hAlg.entails_of_rho (Term.var (emb 0)) (Term.var (emb 1))
  have hprem : ∀ γ ∈ insert (Term.var (emb 0)) (rhoSubst ρ (Term.var (emb 0), Term.var (emb 1))),
      γ.realize v ∈ G := by
    rintro γ (rfl | ⟨β, hβ, rfl⟩)
    · simpa [hv₀] using ha
    · simpa [hv₀, hv₁] using hab β hβ
  simpa [hv₁] using isLogicFilter_iff.mp hG hent v hprem

/-- Filter round-trip characterization via `τ` and `ρ`: on any `Λ`-filter `G`, `a ∈ G` iff
`α.realize ![p.1.realize ![a], p.2.realize (![a])] ∈ G` for all `p ∈ τ` and `α ∈ ρ`. -/
theorem IsAlgebraizableWith.mem_of_isLogicFilter_iff_tau_rho
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) (a : B) :
    a ∈ G ↔ ∀ p ∈ τ, ∀ α ∈ ρ, α.realize ![p.1.realize ![a], p.2.realize (![a])] ∈ G := by
  let x₀ : Var := Infinite.natEmbedding Var 0
  let v : Var → B := fun _ ↦ a
  rcases hAlg.entailsSet_rho_tau (Term.var x₀) with ⟨hfwd, hbwd⟩
  refine ⟨fun ha p hp α hα ↦ ?_, fun hτρ ↦ ?_⟩
  · have hmem : substPair α (substSingle p.1 (Term.var x₀)) (substSingle p.2 (Term.var x₀)) ∈
        rhoSubstSet ρ (tauSubst τ (Term.var x₀)) :=
      mem_rhoSubstSet.mpr ⟨(substSingle p.1 (Term.var x₀), substSingle p.2 (Term.var x₀)),
        ⟨p, hp, rfl⟩, α, hα, rfl⟩
    have hconcl := isLogicFilter_iff.mp hG (hfwd _ hmem) v fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ]; exact ha
    simpa [v] using hconcl
  · have hprem : ∀ γ ∈ rhoSubstSet ρ (tauSubst τ (Term.var x₀)), γ.realize v ∈ G := by
      intro γ hγ; rcases mem_rhoSubstSet.mp hγ with ⟨_, ⟨p, hp, rfl⟩, α, hα, rfl⟩
      simpa [v] using hτρ p hp α hα
    exact isLogicFilter_iff.mp hG (entailsSet_singleton.mp hbwd) v hprem

/-- The `L`-congruence `Θ_G` on `B` induced by equivalence formulas `ρ` and a `Λ`-filter `G`,
relating `a` and `b` iff `α.realize ![a, b] ∈ G` for all `α ∈ ρ`. -/
def IsAlgebraizableWith.rhoCongruence
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) : L.Congruence B where
  toSetoid :=
    { r := fun a b ↦ ∀ α ∈ ρ, α.realize ![a, b] ∈ G
      iseqv :=
        ⟨hAlg.rho_self_mem_of_isLogicFilter hG,
         fun hab ↦ hAlg.rho_symm_of_isLogicFilter hG hab,
         fun hab hbc ↦ hAlg.rho_trans_of_isLogicFilter hG hab hbc⟩ }
  fun_equiv' := fun {_} f {_ _} hxy ↦ hAlg.rho_funMap_of_isLogicFilter hG f hxy

/-- Definitional equality for the underlying relation of `IsAlgebraizableWith.rhoCongruence`. -/
theorem IsAlgebraizableWith.rhoCongruence_def
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) :
    (hAlg.rhoCongruence hG : B → B → Prop) = fun a b ↦ ∀ α ∈ ρ, α.realize ![a, b] ∈ G := rfl

@[simp, grind =] theorem IsAlgebraizableWith.rhoCongruence_rel
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) {a b : B} :
    hAlg.rhoCongruence hG a b ↔ ∀ α ∈ ρ, α.realize ![a, b] ∈ G := Iff.rfl

/-- Compatibility of `rhoCongruence` with `G`: related elements simultaneously belong or fail to
belong to `G`. -/
theorem IsAlgebraizableWith.rhoCongruence_mem_iff
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hG : Λ.IsLogicFilter G) {a b : B}
    (hab : hAlg.rhoCongruence hG a b) : a ∈ G ↔ b ∈ G :=
  ⟨fun ha ↦ hAlg.rho_detachment_of_isLogicFilter hG ha hab,
   fun hb ↦ hAlg.rho_detachment_of_isLogicFilter hG hb ((hAlg.rhoCongruence hG).symm hab)⟩

end FilterLaws

end VarSententialLogic

/-! ### Classical Boolean Algebraizability Benchmark -/

section BooleanBenchmark

private lemma bool_tau_realize_iff {Var : Type uV} (χ : classicalPropLang.Term Var)
    (v : Var → Bool) :
    (∀ e ∈ tauSubst {(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))} χ,
        e.1.realize v = e.2.realize v) ↔ χ.realize v = true := by
  rw [tauSubst_singleton, Set.forall_mem_singleton, realize_substSingle, realize_substSingle]
  change (Term.var 0 : classicalPropLang.Term (Fin 1)).realize ![χ.realize v] =
      (classicalOr (Term.var 0) (classicalNeg (Term.var 0)) :
        classicalPropLang.Term (Fin 1)).realize ![χ.realize v] ↔ χ.realize v = true
  rw [realize_bool_classicalOr, realize_bool_classicalNeg]
  change χ.realize v = (χ.realize v || !(χ.realize v)) ↔ χ.realize v = true
  cases χ.realize v <;> simp

/-- Classical propositional logic `boolClassicalMatrix.logic Var` is algebraizable with respect to
`{Bundled.of Bool}` via `τ = {(x₀, x₀ ∨ ¬x₀)}` and `ρ = {x₀ → x₁, x₁ → x₀}`. -/
theorem isAlgebraizableWith_boolClassicalLogic (Var : Type uV) :
    (boolClassicalMatrix.logic Var).IsAlgebraizableWith
      {CategoryTheory.Bundled.of (c := classicalPropLang.Structure) Bool}
      {(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))}
      {classicalImp (Term.var 0) (Term.var 1), classicalImp (Term.var 1) (Term.var 0)} := by
  let B₂ := CategoryTheory.Bundled.of (c := classicalPropLang.Structure) Bool
  let τ₀ : Set (classicalPropLang.Term (Fin 1) × classicalPropLang.Term (Fin 1)) :=
    {(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))}
  let ρ₀ : Set (classicalPropLang.Term (Fin 2)) :=
    {classicalImp (Term.var 0) (Term.var 1), classicalImp (Term.var 1) (Term.var 0)}
  have hτSet : ∀ (Γ : Set (classicalPropLang.Term Var)) (v : Var → Bool),
      (∀ e ∈ tauSubstSet τ₀ Γ, e.1.realize v = e.2.realize v) ↔
        ∀ γ ∈ Γ, γ.realize v = true := fun Γ v ↦ by
    simp only [mem_tauSubstSet]
    exact ⟨fun h γ hγ ↦ (bool_tau_realize_iff γ v).mp fun e he ↦ h e ⟨γ, hγ, he⟩,
      fun h e ⟨γ, hγ, he⟩ ↦ (bool_tau_realize_iff γ v).mpr (h γ hγ) e he⟩
  have hρ_iff : ∀ (φ ψ : classicalPropLang.Term Var) (v : Var → Bool),
      (∀ e ∈ tauSubstSet τ₀ (rhoSubst ρ₀ (φ, ψ)), e.1.realize v = e.2.realize v) ↔
        φ.realize v = ψ.realize v := fun φ ψ v ↦ by
    rw [hτSet]
    have himp₀ : substPair (classicalImp (Term.var 0) (Term.var 1)) φ ψ = classicalImp φ ψ := by
      rw [substPair_def, subst_classicalImp]; rfl
    have himp₁ : substPair (classicalImp (Term.var 1) (Term.var 0)) φ ψ = classicalImp ψ φ := by
      rw [substPair_def, subst_classicalImp]; rfl
    have hρ_eq : rhoSubst ρ₀ (φ, ψ) = {classicalImp φ ψ, classicalImp ψ φ} := by
      ext χ; simp [ρ₀, himp₀, himp₁, eq_comm]
    rw [hρ_eq, Set.forall_mem_insert, Set.forall_mem_singleton,
      realize_bool_classicalImp, realize_bool_classicalImp]
    cases φ.realize v <;> cases ψ.realize v <;> simp
  refine ⟨fun Γ φ ↦ ?_, fun φ ψ ↦ ⟨?_, ?_⟩⟩
  · rw [LogicalMatrix.logic_entails, boolClassicalMatrix_entails]
    refine ⟨fun h e he A hA v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hA with rfl
      exact (bool_tau_realize_iff φ v).mpr (h v ((hτSet Γ v).mp hv)) e he
    · refine (bool_tau_realize_iff φ v).mp fun e he ↦ h e he B₂ (Set.mem_singleton B₂) v ?_
      exact (hτSet Γ v).mpr hv
  · intro e he A hA v hv
    rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hρ_iff φ ψ v).mpr (hv (φ, ψ) (Set.mem_singleton _)) e he
  · rw [equationalEntailsSet_singleton]; intro A hA v hv
    rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hρ_iff φ ψ v).mp hv

/-- Classical propositional logic `boolClassicalMatrix.logic Var` is finitarily algebraizable in
the sense of Blok and Pigozzi with respect to `{Bundled.of Bool}`. -/
theorem isAlgebraizable_boolClassicalLogic (Var : Type uV) :
    (boolClassicalMatrix.logic Var).IsAlgebraizable
      {CategoryTheory.Bundled.of (c := classicalPropLang.Structure) Bool} := by
  classical
  refine ⟨{(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))},
    {classicalImp (Term.var 0) (Term.var 1), classicalImp (Term.var 1) (Term.var 0)}, ?_⟩
  simpa using isAlgebraizableWith_boolClassicalLogic Var

/-- Classical propositional logic `boolClassicalMatrix.logic Var` is algebraizable with respect to
the Boolean quasivariety `classS (classP {Bundled.of Bool})` via the same transformers. -/
theorem isAlgebraizableWith_boolClassicalLogic_quasivariety (Var : Type uV) :
    (boolClassicalMatrix.logic Var).IsAlgebraizableWith
      (classS (classP {CategoryTheory.Bundled.of (c := classicalPropLang.Structure) Bool}))
      {(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))}
      {classicalImp (Term.var 0) (Term.var 1), classicalImp (Term.var 1) (Term.var 0)} :=
  VarSententialLogic.isAlgebraizableWith_classS_classP_iff.mpr
    (isAlgebraizableWith_boolClassicalLogic Var)

/-- Classical propositional logic `boolClassicalMatrix.logic Var` is finitarily algebraizable with
respect to `classS (classP {Bundled.of Bool})`. -/
theorem isAlgebraizable_boolClassicalLogic_quasivariety (Var : Type uV) :
    (boolClassicalMatrix.logic Var).IsAlgebraizable
      (classS (classP {CategoryTheory.Bundled.of (c := classicalPropLang.Structure) Bool})) :=
  VarSententialLogic.isAlgebraizable_classS_classP_iff.mpr (isAlgebraizable_boolClassicalLogic Var)

/-- Classical propositional logic over `ℕ` is finitarily algebraizable with respect to
`{Bundled.of Bool}`. -/
theorem isAlgebraizable_boolClassicalLogic_nat :
    (boolClassicalMatrix.logic ℕ).IsAlgebraizable
      {CategoryTheory.Bundled.of (c := classicalPropLang.Structure) Bool} :=
  isAlgebraizable_boolClassicalLogic ℕ

/-- Over any nonempty variable type `Var`, `boolClassicalMatrix.logic Var` is not algebraizable
with respect to the trivial one-element algebra `{Bundled.of PUnit}`. -/
theorem not_isAlgebraizable_boolClassicalLogic_punit {Var : Type uV} [Nonempty Var] :
    ¬ (boolClassicalMatrix.logic Var).IsAlgebraizable
      {CategoryTheory.Bundled.of (c := classicalPropLang.Structure) PUnit.{w + 1}} := by
  rintro ⟨τ, ρ, hAlg⟩
  rcases hAlg.exists_nontrivial_of_isNontrivial isNontrivial_boolClassicalLogic with ⟨A, hA, hnt⟩
  rcases Set.mem_singleton_iff.mp hA with rfl
  exact @not_subsingleton PUnit.{w + 1} hnt inferInstance

end BooleanBenchmark

end FirstOrder.Language
