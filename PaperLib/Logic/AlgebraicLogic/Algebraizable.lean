module

public import PaperLib.Logic.MatrixLogic.Consequence
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety

/-!
# Variable Sharing, Interpolation Properties, and Blok–Pigozzi Algebraizability

General algebraic logic infrastructure over arbitrary first-order signatures `L : Language.{u, v}`,
developing variable-support and variable-restriction operations on sets of formulas, the Variable
Sharing Property (`HasVSP`), set-conclusion and formula-conclusion Maehara Interpolation
(`HasSetMIP`, `HasMIP`), Deductive Interpolation (`HasDIP`), conjunction properties (`HasConjProp`),
Blok–Pigozzi algebraizability over equational varieties (`IsAlgebraizableWith`), and presentation
congruences and quotients in varieties (`presentationCong`), together with a concrete nontrivial
benchmark algebraizability witness on implicative meet-semilattices.

## Main declarations

- `FirstOrder.Language.Term.setVars`, `FirstOrder.Language.Term.exists_term_of_vars_subset`,
  `FirstOrder.Language.Term.vars_subset_iff_exists_relabel`: variable support of formula sets,
  finiteness and substitution laws, and exact lifting of variable-restricted terms to `L.Term S`.
- `MatrixLogic.HasVSP`, `MatrixLogic.HasSetMIP`, `MatrixLogic.HasMIP`, `MatrixLogic.HasDIP`,
  `MatrixLogic.HasConjProp`: variable sharing, Maehara and deductive interpolation properties,
  finitary interpolant extraction `HasSetMIP.exists_finset`, and the reduction
  `HasSetMIP.hasMIP_of_hasConjProp` in the presence of conjunction and a unary theorem schema.
- `MatrixLogic.SatisfiesDefEqs`, `MatrixLogic.VarietyEntails`, `MatrixLogic.IsAlgebraizableWith`:
  satisfaction of defining equations, semantic entailment over nonempty models of an equational
  variety, Blok–Pigozzi algebraizability over varieties, and automatic existence of a unary theorem
  schema `IsAlgebraizableWith.exists_unary_theorem`.
- `FirstOrder.Language.Variety.qCong_eq_sup`, `MatrixLogic.presentationCong`,
  `MatrixLogic.models_presentationQuotient`, `MatrixLogic.presentationCong_le_ker_iff`,
  `MatrixLogic.varietyEntails_iff_satisfiesDefEqs_presentationQuotient`,
  `MatrixLogic.isSetFmlaLogic_varietyEntails`,
  `MatrixLogic.IsAlgebraizableWith.presentationCong_rel_iff`: presentation congruences and quotients
  in varieties, universal mapping property, syntactic-semantic characterization, finitariness, and
  Leibniz equivalence characterization.
- `MatrixLogic.impSemilatticeVariety`, `MatrixLogic.isAlgebraizableWith_impSemilattice`,
  `MatrixLogic.exists_nontrivial_isAlgebraizableWith`: nontrivial benchmark witness of
  `IsAlgebraizableWith` over implicative meet-semilattices under standard Lean axioms.

## References

* Wesley Fussner, Andrew Tedder, *Revisiting Interpolation in Relevant Logics*, arXiv:2511.22495
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

/-! ### Variable Support of Formula Sets and Sublanguage Term Lifting -/

namespace FirstOrder.Language.Term

section SetVars

variable {L : Language.{u, v}} {P Q : Type*}

/-- Variable support $\mathrm{Var}(\Gamma) = \bigcup_{\varphi \in \Gamma} \mathrm{Var}(\varphi)$
of a set of formulas `Γ : Set (L.Term P)`. -/
def setVars (Γ : Set (L.Term P)) : Set P :=
  ⋃ φ ∈ Γ, (φ.vars : Set P)

/-- Definitional expansion of `FirstOrder.Language.Term.setVars`. -/
theorem setVars_def (Γ : Set (L.Term P)) :
    setVars Γ = ⋃ φ ∈ Γ, (φ.vars : Set P) := rfl

/-- Membership characterization for `FirstOrder.Language.Term.setVars`. -/
@[simp, grind =]
theorem mem_setVars_iff {p : P} {Γ : Set (L.Term P)} :
    p ∈ setVars Γ ↔ ∃ φ ∈ Γ, p ∈ φ.vars := by
  simp only [setVars, Set.mem_iUnion, exists_prop]

/-- Variable support of the empty set of formulas is empty. -/
@[simp]
theorem setVars_empty : setVars (∅ : Set (L.Term P)) = ∅ := by
  ext p
  simp only [mem_setVars_iff, Set.mem_empty_iff_false, false_and, exists_false]

/-- Variable support of a singleton formula set `{φ}` equals `φ.vars`. -/
@[simp]
theorem setVars_singleton (φ : L.Term P) : setVars ({φ} : Set (L.Term P)) = φ.vars := by
  ext p
  simp only [mem_setVars_iff, Set.mem_singleton_iff, exists_eq_left]

/-- Variable support of `insert φ Γ` is `φ.vars ∪ setVars Γ`. -/
@[simp]
theorem setVars_insert (φ : L.Term P) (Γ : Set (L.Term P)) :
    setVars (insert φ Γ) = φ.vars ∪ setVars Γ := by
  ext p
  simp only [mem_setVars_iff, Set.mem_insert_iff, Set.mem_union]
  exact ⟨fun ⟨ψ, hψ, hp⟩ ↦ hψ.elim (fun h ↦ Or.inl (h ▸ hp)) (fun h ↦ Or.inr ⟨ψ, h, hp⟩),
    fun h ↦ h.elim (fun hp ↦ ⟨φ, Or.inl rfl, hp⟩) (fun ⟨ψ, hψ, hp⟩ ↦ ⟨ψ, Or.inr hψ, hp⟩)⟩

/-- Variable support distributes over binary set union. -/
@[simp]
theorem setVars_union (Γ Δ : Set (L.Term P)) :
    setVars (Γ ∪ Δ) = setVars Γ ∪ setVars Δ := by
  ext p
  simp only [mem_setVars_iff, Set.mem_union]
  exact ⟨fun ⟨φ, hφ, hp⟩ ↦ hφ.elim (fun h ↦ Or.inl ⟨φ, h, hp⟩) (fun h ↦ Or.inr ⟨φ, h, hp⟩),
    fun h ↦ h.elim (fun ⟨φ, h, hp⟩ ↦ ⟨φ, Or.inl h, hp⟩) (fun ⟨φ, h, hp⟩ ↦ ⟨φ, Or.inr h, hp⟩)⟩

/-- Monotonicity of `Term.setVars` with respect to set inclusion. -/
theorem setVars_mono {Γ Δ : Set (L.Term P)} (h : Γ ⊆ Δ) :
    setVars Γ ⊆ setVars Δ := by
  intro p hp
  rcases mem_setVars_iff.mp hp with ⟨φ, hφ, hpφ⟩
  exact mem_setVars_iff.mpr ⟨φ, h hφ, hpφ⟩

/-- Every formula `φ ∈ Γ` has its variable support contained in `setVars Γ`. -/
theorem vars_subset_setVars {φ : L.Term P} {Γ : Set (L.Term P)} (h : φ ∈ Γ) :
    φ.vars ⊆ setVars Γ :=
  fun _ hp ↦ mem_setVars_iff.mpr ⟨φ, h, hp⟩

/-- Every term `φ : L.Term P` has finite variable support `φ.vars`. -/
theorem finite_vars (φ : L.Term P) : φ.vars.Finite := by
  induction φ with
  | var x =>
    rw [vars_var]
    exact Set.finite_singleton x
  | func _ _ ih =>
    rw [vars_func]
    exact Set.finite_iUnion ih

/-- Any finite set of formulas `Γ` has finite variable support `setVars Γ`. -/
theorem finite_setVars_of_finite {Γ : Set (L.Term P)} (hΓ : Γ.Finite) :
    (setVars Γ).Finite :=
  hΓ.biUnion fun φ _ ↦ finite_vars φ

/-- Variable support of the image of `Γ` under a simultaneous substitution `σ : P → L.Term Q`. -/
theorem setVars_image_subst (Γ : Set (L.Term P)) (σ : P → L.Term Q) :
    setVars ((fun φ ↦ φ.subst σ) '' Γ) = ⋃ p ∈ setVars Γ, (σ p).vars := by
  ext q
  simp only [mem_setVars_iff, Set.mem_image, exists_exists_and_eq_and, vars_subst,
    Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨φ, hφ, p, hp, hq⟩ ↦ ⟨p, ⟨φ, hφ, hp⟩, hq⟩,
    fun ⟨p, ⟨φ, hφ, hp⟩, hq⟩ ↦ ⟨φ, hφ, p, hp, hq⟩⟩

/-- Variable support of the image of `Γ` under variable relabelling `g : P → Q`. -/
theorem setVars_image_relabel (Γ : Set (L.Term P)) (g : P → Q) :
    setVars ((fun φ ↦ φ.relabel g) '' Γ) = g '' setVars Γ := by
  ext q
  simp only [mem_setVars_iff, Set.mem_image, exists_exists_and_eq_and, vars_relabel]
  exact ⟨fun ⟨φ, hφ, p, hp, hgp⟩ ↦ ⟨p, ⟨φ, hφ, hp⟩, hgp⟩,
    fun ⟨p, ⟨φ, hφ, hp⟩, hgp⟩ ↦ ⟨φ, hφ, p, hp, hgp⟩⟩

/-- Any term `φ : L.Term P` whose variable support lies in `S : Set P` lifts to a term
`ψ : L.Term S` with `ψ.relabel Subtype.val = φ`. -/
theorem exists_term_of_vars_subset {φ : L.Term P} {S : Set P} (h : (φ.vars : Set P) ⊆ S) :
    ∃ ψ : L.Term S, ψ.relabel Subtype.val = φ := by
  induction φ with
  | var x =>
    have hx : x ∈ S := h (by simp only [vars_var, Set.mem_singleton_iff])
    exact ⟨var ⟨x, hx⟩, rfl⟩
  | func f ts ih =>
    choose ψs hψs using fun i ↦ ih i fun x hx ↦
      h (by simp only [vars_func, Set.mem_iUnion]; exact ⟨i, hx⟩)
    exact ⟨func f ψs, by simp only [relabel, hψs]⟩

/-- Any term `φ : L.Term P` with `φ.vars ⊆ S` lifts to `ψ : L.Term S` under
`Term.subst (Term.var ∘ Subtype.val)`. -/
theorem exists_term_subst_of_vars_subset {φ : L.Term P} {S : Set P}
    (h : (φ.vars : Set P) ⊆ S) :
    ∃ ψ : L.Term S, ψ.subst (var ∘ Subtype.val) = φ := by
  obtain ⟨ψ, hψ⟩ := exists_term_of_vars_subset h
  exact ⟨ψ, (relabel_eq_subst ψ Subtype.val).symm.trans hψ⟩

/-- Relabelling a term `ψ : L.Term S` along `Subtype.val : S → P` lands inside variable support
`S`. -/
theorem vars_relabel_subtype_subset {S : Set P} (ψ : L.Term S) :
    ((ψ.relabel Subtype.val).vars : Set P) ⊆ S := by
  rw [vars_relabel]
  rintro _ ⟨⟨p, hp⟩, _, rfl⟩
  exact hp

/-- Substituting `Term.var ∘ Subtype.val` into `ψ : L.Term S` produces a term whose variable
support is contained in `S`. -/
theorem vars_subst_var_subtype_subset {S : Set P} (ψ : L.Term S) :
    ((ψ.subst (var ∘ Subtype.val)).vars : Set P) ⊆ S := by
  rw [← relabel_eq_subst]
  exact vars_relabel_subtype_subset ψ

/-- Exact characterization of variable-restricted terms: `φ.vars ⊆ S` iff `φ` is the relabelling
along `Subtype.val` of a term in `L.Term S`. -/
theorem vars_subset_iff_exists_relabel {φ : L.Term P} {S : Set P} :
    (φ.vars : Set P) ⊆ S ↔ ∃ ψ : L.Term S, ψ.relabel Subtype.val = φ :=
  ⟨exists_term_of_vars_subset, fun ⟨ψ, hψ⟩ ↦ hψ ▸ vars_relabel_subtype_subset ψ⟩

end SetVars

end FirstOrder.Language.Term

/-! ### Variable Sharing, Maehara Interpolation, Deductive Interpolation, and Conjunction -/

namespace MatrixLogic

section InterpolationAndVSP

variable {L : Language.{u, v}} {P : Type*}

/-- **Variable Sharing Property** (`HasVSP`) for a binary implication schema
`imp : L.Term (Fin 2)` and a $\textsc{Set-Fmla}$ relation `R`: whenever $\varnothing \vdash_R
\mathrm{imp}(\alpha, \beta)$, the formulas $\alpha$ and $\beta$ share at least one propositional
variable. -/
def HasVSP (imp : L.Term (Fin 2)) (R : SetFmlaRelation L P) : Prop :=
  ∀ α β : L.Term P, R ∅ (imp.applyBin α β) → ((α.vars : Set P) ∩ (β.vars : Set P)).Nonempty

/-- Definitional equality for `MatrixLogic.HasVSP`. -/
theorem hasVSP_def (imp : L.Term (Fin 2)) (R : SetFmlaRelation L P) :
    HasVSP imp R =
      ∀ α β : L.Term P, R ∅ (imp.applyBin α β) → ((α.vars : Set P) ∩ (β.vars : Set P)).Nonempty :=
  rfl

/-- Unfolding equivalence for `MatrixLogic.HasVSP`. -/
@[simp, grind =]
theorem hasVSP_iff {imp : L.Term (Fin 2)} {R : SetFmlaRelation L P} :
    HasVSP imp R ↔
      ∀ α β : L.Term P, R ∅ (imp.applyBin α β) → ((α.vars : Set P) ∩ (β.vars : Set P)).Nonempty :=
  Iff.rfl

/-- Anti-monotonicity of `HasVSP` along sublogics: if `R₁` has no more theorems than `R₂` and `R₂`
satisfies `HasVSP imp`, then `R₁` satisfies `HasVSP imp`. -/
theorem HasVSP.mono {imp : L.Term (Fin 2)} {R₁ R₂ : SetFmlaRelation L P}
    (hsub : ∀ α : L.Term P, R₁ ∅ α → R₂ ∅ α) (h₂ : HasVSP imp R₂) :
    HasVSP imp R₁ :=
  fun α β h ↦ h₂ α β (hsub _ h)

/-- **Set-Conclusion Maehara Interpolation Property** (`HasSetMIP`) for a $\textsc{Set-Fmla}$
relation `R`: whenever $\Phi \cup \Gamma \vdash_R \alpha$, there exists an interpolant set
$\Delta_0$ in the shared variables $\mathrm{Var}(\Phi \cup \{\alpha\}) \cap \mathrm{Var}(\Gamma)$
such that $\Gamma \vdash_R \delta$ for all $\delta \in \Delta_0$ and
$\Phi \cup \Delta_0 \vdash_R \alpha$. -/
def HasSetMIP (R : SetFmlaRelation L P) : Prop :=
  ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P), R (Φ ∪ Γ) α →
    ∃ Δ₀ : Set (L.Term P),
      Term.setVars Δ₀ ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
        (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ Δ₀) α

/-- Definitional equality for `MatrixLogic.HasSetMIP`. -/
theorem hasSetMIP_def (R : SetFmlaRelation L P) :
    HasSetMIP R = ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P), R (Φ ∪ Γ) α →
      ∃ Δ₀ : Set (L.Term P),
        Term.setVars Δ₀ ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
          (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ Δ₀) α := rfl

/-- Unfolding equivalence for `MatrixLogic.HasSetMIP`. -/
@[simp, grind =]
theorem hasSetMIP_iff {R : SetFmlaRelation L P} :
    HasSetMIP R ↔ ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P), R (Φ ∪ Γ) α →
      ∃ Δ₀ : Set (L.Term P),
        Term.setVars Δ₀ ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
          (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ Δ₀) α := Iff.rfl

/-- Finitary refinement of `HasSetMIP`: in a finitary Tarskian logic `IsSetFmlaLogic R`, the
interpolant set in `HasSetMIP` may always be chosen as a `Finset (L.Term P)`. -/
theorem HasSetMIP.exists_finset {R : SetFmlaRelation L P} [IsSetFmlaLogic R] (h : HasSetMIP R)
    {Φ Γ : Set (L.Term P)} {α : L.Term P} (hR : R (Φ ∪ Γ) α) :
    ∃ Δ₀ : Finset (L.Term P),
      Term.setVars (↑Δ₀ : Set (L.Term P)) ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
        (∀ δ ∈ Δ₀, R Γ δ) ∧ R (Φ ∪ ↑Δ₀) α := by
  classical
  obtain ⟨Δ₁, hvars, hΓ, hα⟩ := h Φ Γ α hR
  obtain ⟨Θ₀, hΘ₀, hΘ₀α⟩ := IsSetFmlaLogic.finitary hα
  let Δ₀ : Finset (L.Term P) := Θ₀.filter (· ∈ Δ₁)
  have hsubΔ : (↑Δ₀ : Set (L.Term P)) ⊆ Δ₁ := by
    intro δ hδ
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hδ)).2
  refine ⟨Δ₀, (Term.setVars_mono hsubΔ).trans hvars, fun δ hδ ↦ hΓ δ (hsubΔ hδ), ?_⟩
  refine IsSetFmlaLogic.mono hΘ₀α fun θ hθ ↦ ?_
  by_cases hθΔ : θ ∈ Δ₁
  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hθ, hθΔ⟩))
  · rcases hΘ₀ hθ with hθΦ | hθΔ'
    · exact Or.inl hθΦ
    · exact absurd hθΔ' hθΔ

/-- **Maehara Interpolation Property** (`HasMIP`) with single-formula interpolants under nonempty
variable overlap: whenever $\mathrm{Var}(\Phi \cup \{\alpha\}) \cap \mathrm{Var}(\Gamma) \neq
\varnothing$ and $\Phi \cup \Gamma \vdash_R \alpha$, there exists a formula $\delta$ in the shared
variables with $\Gamma \vdash_R \delta$ and $\Phi, \delta \vdash_R \alpha$. -/
def HasMIP (R : SetFmlaRelation L P) : Prop :=
  ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P),
    (Term.setVars (insert α Φ) ∩ Term.setVars Γ).Nonempty →
    R (Φ ∪ Γ) α →
    ∃ δ : L.Term P,
      (δ.vars : Set P) ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
        R Γ δ ∧ R (insert δ Φ) α

/-- Definitional equality for `MatrixLogic.HasMIP`. -/
theorem hasMIP_def (R : SetFmlaRelation L P) :
    HasMIP R = ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P),
      (Term.setVars (insert α Φ) ∩ Term.setVars Γ).Nonempty →
      R (Φ ∪ Γ) α →
      ∃ δ : L.Term P,
        (δ.vars : Set P) ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
          R Γ δ ∧ R (insert δ Φ) α := rfl

/-- Unfolding equivalence for `MatrixLogic.HasMIP`. -/
@[simp, grind =]
theorem hasMIP_iff {R : SetFmlaRelation L P} :
    HasMIP R ↔ ∀ (Φ Γ : Set (L.Term P)) (α : L.Term P),
      (Term.setVars (insert α Φ) ∩ Term.setVars Γ).Nonempty →
      R (Φ ∪ Γ) α →
      ∃ δ : L.Term P,
        (δ.vars : Set P) ⊆ Term.setVars (insert α Φ) ∩ Term.setVars Γ ∧
          R Γ δ ∧ R (insert δ Φ) α := Iff.rfl

/-- **Deductive Interpolation Property** (`HasDIP`) under nonempty variable overlap: whenever
$\mathrm{Var}(\alpha) \cap \mathrm{Var}(\Gamma) \neq \varnothing$ and $\Gamma \vdash_R \alpha$,
there exists a formula $\delta$ in $\mathrm{Var}(\alpha) \cap \mathrm{Var}(\Gamma)$ with
$\Gamma \vdash_R \delta$ and $\{\delta\} \vdash_R \alpha$. -/
def HasDIP (R : SetFmlaRelation L P) : Prop :=
  ∀ (Γ : Set (L.Term P)) (α : L.Term P),
    ((α.vars : Set P) ∩ Term.setVars Γ).Nonempty →
    R Γ α →
    ∃ δ : L.Term P,
      (δ.vars : Set P) ⊆ (α.vars : Set P) ∩ Term.setVars Γ ∧
        R Γ δ ∧ R {δ} α

/-- Definitional equality for `MatrixLogic.HasDIP`. -/
theorem hasDIP_def (R : SetFmlaRelation L P) :
    HasDIP R = ∀ (Γ : Set (L.Term P)) (α : L.Term P),
      ((α.vars : Set P) ∩ Term.setVars Γ).Nonempty →
      R Γ α →
      ∃ δ : L.Term P,
        (δ.vars : Set P) ⊆ (α.vars : Set P) ∩ Term.setVars Γ ∧
          R Γ δ ∧ R {δ} α := rfl

/-- Unfolding equivalence for `MatrixLogic.HasDIP`. -/
@[simp, grind =]
theorem hasDIP_iff {R : SetFmlaRelation L P} :
    HasDIP R ↔ ∀ (Γ : Set (L.Term P)) (α : L.Term P),
      ((α.vars : Set P) ∩ Term.setVars Γ).Nonempty →
      R Γ α →
      ∃ δ : L.Term P,
        (δ.vars : Set P) ⊆ (α.vars : Set P) ∩ Term.setVars Γ ∧
          R Γ δ ∧ R {δ} α := Iff.rfl

/-- Specializing `HasMIP` to `Φ = ∅` yields `HasDIP`. -/
theorem HasMIP.hasDIP {R : SetFmlaRelation L P} (h : HasMIP R) : HasDIP R := by
  intro Γ α hne hR
  have hins : ∀ x : L.Term P, insert x (∅ : Set (L.Term P)) = {x} := fun x ↦ by
    ext y
    simp
  have hne' : (Term.setVars (insert α (∅ : Set (L.Term P))) ∩ Term.setVars Γ).Nonempty := by
    rwa [hins α, Term.setVars_singleton]
  have hR' : R (∅ ∪ Γ) α := by rwa [Set.empty_union]
  obtain ⟨δ, hvars, hΓ, hα⟩ := h ∅ Γ α hne' hR'
  rw [hins α, Term.setVars_singleton] at hvars
  rw [hins δ] at hα
  exact ⟨δ, hvars, hΓ, hα⟩

/-- **Conjunction Property** (`HasConjProp`) for a binary connective schema
`conj : L.Term (Fin 2)` with respect to `R`: $\{\varphi, \psi\} \vdash_R \mathrm{conj}(\varphi,
\psi)$, $\{\mathrm{conj}(\varphi, \psi)\} \vdash_R \varphi$, and
$\{\mathrm{conj}(\varphi, \psi)\} \vdash_R \psi$. -/
def HasConjProp (conj : L.Term (Fin 2)) (R : SetFmlaRelation L P) : Prop :=
  ∀ φ ψ : L.Term P,
    R {φ, ψ} (conj.applyBin φ ψ) ∧
      R {conj.applyBin φ ψ} φ ∧
      R {conj.applyBin φ ψ} ψ

/-- Definitional equality for `MatrixLogic.HasConjProp`. -/
theorem hasConjProp_def (conj : L.Term (Fin 2)) (R : SetFmlaRelation L P) :
    HasConjProp conj R = ∀ φ ψ : L.Term P,
      R {φ, ψ} (conj.applyBin φ ψ) ∧
        R {conj.applyBin φ ψ} φ ∧
        R {conj.applyBin φ ψ} ψ := rfl

/-- Unfolding equivalence for `MatrixLogic.HasConjProp`. -/
@[simp, grind =]
theorem hasConjProp_iff {conj : L.Term (Fin 2)} {R : SetFmlaRelation L P} :
    HasConjProp conj R ↔ ∀ φ ψ : L.Term P,
      R {φ, ψ} (conj.applyBin φ ψ) ∧
        R {conj.applyBin φ ψ} φ ∧
        R {conj.applyBin φ ψ} ψ := Iff.rfl

/-- Conjunction introduction in any `IsSetFmlaLogic` satisfying `HasConjProp`. -/
theorem HasConjProp.conj_of_both {conj : L.Term (Fin 2)} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (hc : HasConjProp conj R) {Γ : Set (L.Term P)} {φ ψ : L.Term P}
    (hφ : R Γ φ) (hψ : R Γ ψ) : R Γ (conj.applyBin φ ψ) := by
  refine IsSetFmlaLogic.trans (hc φ ψ).1 fun χ hχ ↦ ?_
  rcases hχ with rfl | hχ'
  · exact hφ
  · rcases Set.mem_singleton_iff.mp hχ' with rfl
    exact hψ

/-- Left conjunction elimination in any `IsSetFmlaLogic` satisfying `HasConjProp`. -/
theorem HasConjProp.left_of_conj {conj : L.Term (Fin 2)} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (hc : HasConjProp conj R) {Γ : Set (L.Term P)} {φ ψ : L.Term P}
    (h : R Γ (conj.applyBin φ ψ)) : R Γ φ :=
  IsSetFmlaLogic.trans (hc φ ψ).2.1 fun _ hχ ↦ Set.mem_singleton_iff.mp hχ ▸ h

/-- Right conjunction elimination in any `IsSetFmlaLogic` satisfying `HasConjProp`. -/
theorem HasConjProp.right_of_conj {conj : L.Term (Fin 2)} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (hc : HasConjProp conj R) {Γ : Set (L.Term P)} {φ ψ : L.Term P}
    (h : R Γ (conj.applyBin φ ψ)) : R Γ ψ :=
  IsSetFmlaLogic.trans (hc φ ψ).2.2 fun _ hχ ↦ Set.mem_singleton_iff.mp hχ ▸ h

private theorem foldl_conj_props {conj : L.Term (Fin 2)} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (hc : HasConjProp conj R) {Γ : Set (L.Term P)}
    (a : L.Term P) (l : List (L.Term P)) :
    ((l.foldl conj.applyBin a).vars ⊆ a.vars ∪ ⋃ ψ ∈ l, ψ.vars) ∧
      ((∀ ψ ∈ a :: l, R Γ ψ) → R Γ (l.foldl conj.applyBin a)) ∧
      (∀ ψ ∈ a :: l, R {l.foldl conj.applyBin a} ψ) := by
  induction l generalizing a with
  | nil =>
    refine ⟨?_, fun h ↦ h a List.mem_cons_self, fun ψ hψ ↦ ?_⟩
    · simp only [List.foldl_nil, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.union_empty, Set.Subset.rfl]
    · rcases List.mem_singleton.mp hψ with rfl
      exact IsSetFmlaLogic.refl (Set.mem_singleton ψ)
  | cons b tl ih =>
    obtain ⟨hvars_ih, hΓ_ih, helim_ih⟩ := ih (conj.applyBin a b)
    refine ⟨?_, ?_, ?_⟩
    · refine hvars_ih.trans ?_
      intro x hx
      simp only [Set.mem_union, List.mem_cons, Set.mem_iUnion, exists_prop] at hx ⊢
      rcases hx with hxab | ⟨ψ, hψ, hxψ⟩
      · rcases Term.vars_applyBin_subset conj a b hxab with hxa | hxb
        · exact Or.inl hxa
        · exact Or.inr ⟨b, Or.inl rfl, hxb⟩
      · exact Or.inr ⟨ψ, Or.inr hψ, hxψ⟩
    · intro hall
      refine hΓ_ih fun ψ hψ ↦ ?_
      rcases List.mem_cons.mp hψ with rfl | hψtl
      · exact hc.conj_of_both (hall a List.mem_cons_self)
          (hall b (List.mem_cons_of_mem a List.mem_cons_self))
      · exact hall ψ (List.mem_cons_of_mem a (List.mem_cons_of_mem b hψtl))
    · intro ψ hψ
      have hab : R {tl.foldl conj.applyBin (conj.applyBin a b)} (conj.applyBin a b) :=
        helim_ih (conj.applyBin a b) List.mem_cons_self
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact hc.left_of_conj hab
      · rcases List.mem_cons.mp hψ' with rfl | hψtl
        · exact hc.right_of_conj hab
        · exact helim_ih ψ (List.mem_cons_of_mem _ hψtl)

/-- **Set-Conclusion to Single-Formula Maehara Interpolation**: if a finitary Tarskian logic `R`
admits a conjunction schema `conj`, a unary theorem schema `τ : L.Term Unit` with
`∀ p, R ∅ (τ.applyUnary (Term.var p))`, and `HasSetMIP R`, then `R` satisfies `HasMIP R`. -/
theorem HasSetMIP.hasMIP_of_hasConjProp {R : SetFmlaRelation L P} [IsSetFmlaLogic R]
    (hset : HasSetMIP R) {conj : L.Term (Fin 2)} (hconj : HasConjProp conj R)
    (hthm : ∃ τ : L.Term Unit, ∀ p : P, R ∅ (τ.applyUnary (Term.var p))) :
    HasMIP R := by
  intro Φ Γ α hne hR
  obtain ⟨Δ₀, hvars, hΓ, hα⟩ := hset.exists_finset hR
  rcases hL : Δ₀.toList with _ | ⟨hd, tl⟩
  · have hempty : (↑Δ₀ : Set (L.Term P)) = ∅ := by
      ext ψ
      simp only [Finset.mem_coe, ← Finset.mem_toList, hL, List.not_mem_nil,
        Set.mem_empty_iff_false]
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨τ, hτ⟩ := hthm
    let δ := τ.applyUnary (Term.var p₀)
    refine ⟨δ, ?_, IsSetFmlaLogic.mono (hτ p₀) (Set.empty_subset Γ), ?_⟩
    · refine (Term.vars_applyUnary_subset τ (Term.var p₀)).trans ?_
      rw [Term.vars_var, Set.singleton_subset_iff]
      exact hp₀
    · rw [hempty, Set.union_empty] at hα
      exact IsSetFmlaLogic.mono hα (Set.subset_insert δ Φ)
  · obtain ⟨hv_fold, hΓ_fold, helim_fold⟩ :=
      foldl_conj_props (Γ := Γ) hconj hd tl
    let δ := tl.foldl conj.applyBin hd
    have hmem_iff : ∀ ψ : L.Term P, ψ ∈ hd :: tl ↔ ψ ∈ Δ₀ := fun ψ ↦ by
      rw [← hL, Finset.mem_toList]
    refine ⟨δ, ?_, hΓ_fold fun ψ hψ ↦ hΓ ψ ((hmem_iff ψ).mp hψ), ?_⟩
    · refine (hv_fold.trans ?_).trans hvars
      intro p hp
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hp
      rw [Term.mem_setVars_iff]
      rcases hp with hphd | ⟨ψ, hψtl, hpψ⟩
      · exact ⟨hd, Finset.mem_coe.mpr ((hmem_iff hd).mp List.mem_cons_self), hphd⟩
      · exact ⟨ψ, Finset.mem_coe.mpr ((hmem_iff ψ).mp (List.mem_cons_of_mem hd hψtl)), hpψ⟩
    · refine IsSetFmlaLogic.trans hα fun χ hχ ↦ ?_
      rcases hχ with hχΦ | hχΔ
      · exact IsSetFmlaLogic.refl (Set.mem_insert_of_mem δ hχΦ)
      · exact IsSetFmlaLogic.mono
          (helim_fold χ ((hmem_iff χ).mpr (Finset.mem_coe.mp hχΔ)))
          (Set.singleton_subset_iff.mpr (Set.mem_insert δ Φ))

/-- Under the hypotheses of `HasSetMIP.hasMIP_of_hasConjProp`, `R` also satisfies `HasDIP`. -/
theorem HasSetMIP.hasDIP_of_hasConjProp {R : SetFmlaRelation L P} [IsSetFmlaLogic R]
    (hset : HasSetMIP R) {conj : L.Term (Fin 2)} (hconj : HasConjProp conj R)
    (hthm : ∃ τ : L.Term Unit, ∀ p : P, R ∅ (τ.applyUnary (Term.var p))) :
    HasDIP R :=
  (hset.hasMIP_of_hasConjProp hconj hthm).hasDIP

end InterpolationAndVSP

/-! ### Blok–Pigozzi Algebraizability Over Varieties and Presentation Algebras -/

end MatrixLogic

namespace FirstOrder.Language.Variety

/-- Over any equational variety `V`, the minimal `V`-congruence above `c : L.Congruence M` equals
the join `(Quasivariety.qCong V.toQuasivariety ⊥) ⊔ c` because `V`-models are closed under
homomorphic images. -/
theorem qCong_eq_sup {L : Language.{u, v}} (V : L.Variety) {M : Type*} [L.Structure M]
    (c : L.Congruence M) :
    Quasivariety.qCong V.toQuasivariety c =
      Quasivariety.qCong V.toQuasivariety ⊥ ⊔ c := by
  let θ := Quasivariety.qCong V.toQuasivariety (⊥ : L.Congruence M)
  let d := θ ⊔ c
  have hθ_le : θ ≤ Congruence.ker d.quotMk := by
    rw [d.ker_quotMk]
    exact le_sup_left
  let f : θ.Quotient →[L] d.Quotient := θ.lift d.quotMk hθ_le
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨x, rfl⟩ := d.quotMk_surjective y
    exact ⟨θ.quotMk x, rfl⟩
  have hθ_mod : V.Models θ.Quotient :=
    (V.toQuasivariety_models_iff _).mp (Quasivariety.qCong_models V.toQuasivariety ⊥)
  have hd_mod : V.toQuasivariety.Models d.Quotient :=
    (V.toQuasivariety_models_iff _).mpr (hθ_mod.of_surjective f hf)
  refine le_antisymm ((Quasivariety.qCong_le_iff hd_mod).mpr le_sup_right) (sup_le ?_ ?_)
  · exact (Quasivariety.qCong_le_iff (Quasivariety.qCong_models V.toQuasivariety c)).mpr bot_le
  · exact Quasivariety.le_qCong V.toQuasivariety c

end FirstOrder.Language.Variety

namespace MatrixLogic

section Algebraizable

variable {L : Language.{u, v}}

/-- Element `a : M` in an `L`-algebra `M` satisfies a finite set of unary defining equations
`E : Finset (L.Term Unit × L.Term Unit)` when `e.1(a) = e.2(a)` for every `e ∈ E`. -/
def SatisfiesDefEqs (E : Finset (L.Term Unit × L.Term Unit)) {M : Type*} [L.Structure M]
    (a : M) : Prop :=
  ∀ e ∈ E, e.1.realize (fun _ ↦ a) = e.2.realize (fun _ ↦ a)

/-- Definitional equality for `MatrixLogic.SatisfiesDefEqs`. -/
theorem satisfiesDefEqs_def (E : Finset (L.Term Unit × L.Term Unit)) {M : Type*} [L.Structure M]
    (a : M) :
    SatisfiesDefEqs E a = ∀ e ∈ E, e.1.realize (fun _ ↦ a) = e.2.realize (fun _ ↦ a) := rfl

/-- Unfolding equivalence for `MatrixLogic.SatisfiesDefEqs`. -/
@[grind =]
theorem satisfiesDefEqs_iff {E : Finset (L.Term Unit × L.Term Unit)} {M : Type*} [L.Structure M]
    {a : M} :
    SatisfiesDefEqs E a ↔ ∀ e ∈ E, e.1.realize (fun _ ↦ a) = e.2.realize (fun _ ↦ a) := Iff.rfl

/-- Every element vacuously satisfies the empty set of defining equations. -/
@[simp]
theorem satisfiesDefEqs_empty {M : Type*} [L.Structure M] (a : M) :
    SatisfiesDefEqs (∅ : Finset (L.Term Unit × L.Term Unit)) a :=
  fun _ he ↦ False.elim (Finset.notMem_empty _ he)

/-- In a subsingleton `L`-structure, every element satisfies any set of defining equations. -/
theorem SatisfiesDefEqs.of_subsingleton {M : Type*} [L.Structure M] [Subsingleton M]
    (E : Finset (L.Term Unit × L.Term Unit)) (a : M) : SatisfiesDefEqs E a :=
  fun _ _ ↦ Subsingleton.elim _ _

/-- First-order `L`-homomorphisms preserve satisfaction of defining equations. -/
theorem SatisfiesDefEqs.map {E : Finset (L.Term Unit × L.Term Unit)} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M →[L] N) {a : M} (ha : SatisfiesDefEqs E a) :
    SatisfiesDefEqs E (f a) := by
  intro e he
  change e.1.realize (f ∘ fun _ ↦ a) = e.2.realize (f ∘ fun _ ↦ a)
  rw [HomClass.realize_term f, HomClass.realize_term f, ha e he]

/-- Injective `L`-homomorphisms reflect satisfaction of defining equations. -/
theorem SatisfiesDefEqs.of_injective {E : Finset (L.Term Unit × L.Term Unit)} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M →[L] N) (hf : Function.Injective f) {a : M}
    (ha : SatisfiesDefEqs E (f a)) : SatisfiesDefEqs E a := by
  intro e he
  apply hf
  rw [← HomClass.realize_term f, ← HomClass.realize_term f]
  exact ha e he

/-- Injective `L`-homomorphisms preserve and reflect `SatisfiesDefEqs`. -/
theorem satisfiesDefEqs_map_iff_of_injective {E : Finset (L.Term Unit × L.Term Unit)}
    {M N : Type*} [L.Structure M] [L.Structure N] (f : M →[L] N) (hf : Function.Injective f)
    (a : M) : SatisfiesDefEqs E (f a) ↔ SatisfiesDefEqs E a :=
  ⟨SatisfiesDefEqs.of_injective f hf, SatisfiesDefEqs.map f⟩

/-- `L`-embeddings preserve and reflect `SatisfiesDefEqs`. -/
@[simp, grind =]
theorem satisfiesDefEqs_embedding_iff {E : Finset (L.Term Unit × L.Term Unit)}
    {M N : Type*} [L.Structure M] [L.Structure N] (f : M ↪[L] N) (a : M) :
    SatisfiesDefEqs E (f a) ↔ SatisfiesDefEqs E a :=
  satisfiesDefEqs_map_iff_of_injective f.toHom f.injective a

/-- Coordinatewise characterization of `SatisfiesDefEqs` in indexed direct products. -/
@[simp, grind =]
theorem satisfiesDefEqs_pi_iff {E : Finset (L.Term Unit × L.Term Unit)}
    {ι : Type*} {F : ι → Type*} [∀ i, L.Structure (F i)] (x : ∀ i, F i) :
    SatisfiesDefEqs E x ↔ ∀ i, SatisfiesDefEqs E (x i) := by
  simp only [satisfiesDefEqs_iff, funext_iff, Term.realize_pi_apply]
  exact ⟨fun h i e he ↦ h e he i, fun h e he i ↦ h i e he⟩

/-- Coordinatewise characterization of `SatisfiesDefEqs` in binary direct products. -/
@[simp, grind =]
theorem satisfiesDefEqs_prod_iff {E : Finset (L.Term Unit × L.Term Unit)}
    {M N : Type*} [L.Structure M] [L.Structure N] (x : M × N) :
    SatisfiesDefEqs E x ↔ SatisfiesDefEqs E x.1 ∧ SatisfiesDefEqs E x.2 := by
  simp only [satisfiesDefEqs_iff, Term.realize_prod, Prod.ext_iff]
  exact ⟨fun h ↦ ⟨fun e he ↦ (h e he).1, fun e he ↦ (h e he).2⟩,
    fun ⟨h1, h2⟩ e he ↦ ⟨h1 e he, h2 e he⟩⟩

/-- For any `h : L.Term P →[L] M` and `φ : L.Term P`, `SatisfiesDefEqs E (h φ)` holds iff `h`
identifies `e.1.applyUnary φ` and `e.2.applyUnary φ` for every `e ∈ E`. -/
theorem satisfiesDefEqs_hom_term_iff {E : Finset (L.Term Unit × L.Term Unit)} {P M : Type*}
    [L.Structure M] (h : L.Term P →[L] M) (φ : L.Term P) :
    SatisfiesDefEqs E (h φ) ↔ ∀ e ∈ E, h (e.1.applyUnary φ) = h (e.2.applyUnary φ) := by
  rw [satisfiesDefEqs_iff]
  refine forall₂_congr fun e _ ↦ ?_
  have h1 : e.1.realize (fun _ ↦ h φ) = h (e.1.applyUnary φ) := by
    change e.1.realize (h ∘ fun _ ↦ φ) = h (e.1.applyUnary φ)
    rw [HomClass.realize_term h, Term.realize_term_eq_subst, Term.applyUnary_def]
  have h2 : e.2.realize (fun _ ↦ h φ) = h (e.2.applyUnary φ) := by
    change e.2.realize (h ∘ fun _ ↦ φ) = h (e.2.applyUnary φ)
    rw [HomClass.realize_term h, Term.realize_term_eq_subst, Term.applyUnary_def]
  rw [h1, h2]

/-- In any congruence quotient `c.Quotient` of `L.Term P`, `SatisfiesDefEqs E (c.quotMk φ)` holds
iff `c` relates `e.1.applyUnary φ` and `e.2.applyUnary φ` for every `e ∈ E`. -/
theorem satisfiesDefEqs_quotMk_iff {E : Finset (L.Term Unit × L.Term Unit)} {P : Type*}
    (c : L.Congruence (L.Term P)) (φ : L.Term P) :
    SatisfiesDefEqs E (c.quotMk φ) ↔ ∀ e ∈ E, c (e.1.applyUnary φ) (e.2.applyUnary φ) := by
  rw [satisfiesDefEqs_hom_term_iff]
  exact forall₂_congr fun _ _ ↦ c.quotMk_eq_iff

/-- Semantic equational consequence `Γ ⊨_{V, E} φ` over all nonempty models `M : Type w` of a
variety `V : L.Variety` relative to defining equations `E`. -/
def VarietyEntails.{u', v', w'} {L : Language.{u', v'}} (V : L.Variety)
    (E : Finset (L.Term Unit × L.Term Unit)) {P : Type w'}
    (Γ : Set (L.Term P)) (φ : L.Term P) : Prop :=
  ∀ (M : Type w') [L.Structure M] [Nonempty M], V.Models M →
    ∀ v : P → M, (∀ γ ∈ Γ, SatisfiesDefEqs E (γ.realize v)) →
      SatisfiesDefEqs E (φ.realize v)

/-- Definitional equality for `MatrixLogic.VarietyEntails`. -/
theorem varietyEntails_def (V : L.Variety) (E : Finset (L.Term Unit × L.Term Unit))
    {P : Type w} (Γ : Set (L.Term P)) (φ : L.Term P) :
    VarietyEntails.{u, v, w} V E Γ φ =
      ∀ (M : Type w) [L.Structure M] [Nonempty M], V.Models M →
        ∀ v : P → M, (∀ γ ∈ Γ, SatisfiesDefEqs E (γ.realize v)) →
          SatisfiesDefEqs E (φ.realize v) := rfl

/-- Unfolding equivalence for `MatrixLogic.VarietyEntails`. -/
@[simp, grind =]
theorem varietyEntails_iff {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type w} {Γ : Set (L.Term P)} {φ : L.Term P} :
    VarietyEntails.{u, v, w} V E Γ φ ↔
      ∀ (M : Type w) [L.Structure M] [Nonempty M], V.Models M →
        ∀ v : P → M, (∀ γ ∈ Γ, SatisfiesDefEqs E (γ.realize v)) →
          SatisfiesDefEqs E (φ.realize v) := Iff.rfl

/-- Reflexivity of `VarietyEntails`. -/
theorem VarietyEntails.refl {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type w} {Γ : Set (L.Term P)} {φ : L.Term P} (h : φ ∈ Γ) :
    VarietyEntails.{u, v, w} V E Γ φ :=
  fun _ _ _ _ _ hv ↦ hv φ h

/-- Monotonicity of `VarietyEntails` in the premise set. -/
theorem VarietyEntails.mono {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type w} {Γ Γ' : Set (L.Term P)} {φ : L.Term P}
    (h : VarietyEntails.{u, v, w} V E Γ φ) (hsub : Γ ⊆ Γ') :
    VarietyEntails.{u, v, w} V E Γ' φ :=
  fun M _ _ hM v hv ↦ h M hM v fun γ hγ ↦ hv γ (hsub hγ)

/-- Transitivity (Cut) of `VarietyEntails`. -/
theorem VarietyEntails.trans {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type w} {Γ Δ : Set (L.Term P)} {φ : L.Term P}
    (hΔ : VarietyEntails.{u, v, w} V E Δ φ)
    (hΓ : ∀ ψ ∈ Δ, VarietyEntails.{u, v, w} V E Γ ψ) :
    VarietyEntails.{u, v, w} V E Γ φ :=
  fun M _ _ hM v hv ↦ hΔ M hM v fun ψ hψ ↦ hΓ ψ hψ M hM v hv

/-- Substitution-invariance of `VarietyEntails`. -/
theorem VarietyEntails.subst {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P Q : Type w} {Γ : Set (L.Term P)} {φ : L.Term P} (σ : P → L.Term Q)
    (h : VarietyEntails.{u, v, w} V E Γ φ) :
    VarietyEntails.{u, v, w} V E ((fun ψ ↦ ψ.subst σ) '' Γ) (φ.subst σ) := by
  intro M _ _ hM v hv
  rw [Term.realize_subst]
  refine h M hM (fun p ↦ (σ p).realize v) fun γ hγ ↦ ?_
  simpa only [Term.realize_subst] using hv (γ.subst σ) ⟨γ, hγ, rfl⟩

/-- `VarietyEntails` is preserved and reflected under relabelling along any injective variable map
`g : Q → P` (such as `Subtype.val : S → P`). -/
theorem varietyEntails_relabel_injective_iff {V : L.Variety}
    {E : Finset (L.Term Unit × L.Term Unit)} {Q P : Type w} {g : Q → P}
    (hg : Function.Injective g) {Γ : Set (L.Term Q)} {φ : L.Term Q} :
    VarietyEntails.{u, v, w} V E ((fun ψ ↦ ψ.relabel g) '' Γ) (φ.relabel g) ↔
      VarietyEntails.{u, v, w} V E Γ φ := by
  constructor
  · intro h M _ _ hM u hu
    classical
    obtain ⟨m₀⟩ := ‹Nonempty M›
    let v : P → M := fun p ↦ if hp : ∃ q, g q = p then u hp.choose else m₀
    have hv : v ∘ g = u := funext fun q ↦ by
      dsimp only [Function.comp_apply, v]
      split_ifs with hex
      · exact congrArg u (hg hex.choose_spec)
      · exact absurd ⟨q, rfl⟩ hex
    have hres := h M hM v (by
      rintro χ ⟨ψ, hψ, rfl⟩
      rw [Term.realize_relabel, hv]
      exact hu ψ hψ)
    rwa [Term.realize_relabel, hv] at hres
  · intro h M _ _ hM v hv
    rw [Term.realize_relabel]
    exact h M hM (v ∘ g) fun ψ hψ ↦ by
      simpa only [Term.realize_relabel] using hv (ψ.relabel g) ⟨ψ, hψ, rfl⟩

/-- **Blok–Pigozzi Algebraizability** (`IsAlgebraizableWith`) of a $\textsc{Set-Fmla}$ relation `R`
over an equational variety `V : L.Variety` via finite equivalence formulas
`Δ : Finset (L.Term (Fin 2))` and finite defining equations `E : Finset (L.Term Unit × L.Term Unit)`
in model universe `w`. -/
structure IsAlgebraizableWith.{u', v', w'} {L : Language.{u', v'}} (V : L.Variety)
    (Δ : Finset (L.Term (Fin 2))) (E : Finset (L.Term Unit × L.Term Unit))
    {P : Type w'} (R : SetFmlaRelation L P) : Prop where
  /-- Logical consequence coincides with semantic `VarietyEntails` over nonempty `V`-models. -/
  iff_varietyEntails : ∀ (Γ : Set (L.Term P)) (φ : L.Term P),
    R Γ φ ↔ VarietyEntails.{u', v', w'} V E Γ φ
  /-- Mutual interderivability in `R` between `φ` and its translated defining equations `Δ(E(φ))`.
-/
  fmla_iff_defEqs : ∀ φ : L.Term P,
    (∀ δ ∈ Δ, ∀ e ∈ E, R {φ} (δ.applyBin (e.1.applyUnary φ) (e.2.applyUnary φ))) ∧
      R {ψ | ∃ δ ∈ Δ, ∃ e ∈ E, ψ = δ.applyBin (e.1.applyUnary φ) (e.2.applyUnary φ)} φ
  /-- Equality in every nonempty `V`-model is characterized by `E`-satisfaction of `Δ(a, b)`. -/
  eq_iff_satisfiesDefEqs : ∀ (M : Type w') [L.Structure M] [Nonempty M], V.Models M →
    ∀ a b : M, a = b ↔ ∀ δ ∈ Δ, SatisfiesDefEqs E (δ.realize ![a, b])

/-- Explicit conjunction equivalence for `MatrixLogic.IsAlgebraizableWith`. -/
@[grind =]
theorem isAlgebraizableWith_iff {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P} :
    IsAlgebraizableWith.{u, v, w} V Δ E R ↔
      (∀ (Γ : Set (L.Term P)) (φ : L.Term P), R Γ φ ↔ VarietyEntails.{u, v, w} V E Γ φ) ∧
      (∀ φ : L.Term P,
        (∀ δ ∈ Δ, ∀ e ∈ E, R {φ} (δ.applyBin (e.1.applyUnary φ) (e.2.applyUnary φ))) ∧
          R {ψ | ∃ δ ∈ Δ, ∃ e ∈ E, ψ = δ.applyBin (e.1.applyUnary φ) (e.2.applyUnary φ)} φ) ∧
      (∀ (M : Type w) [L.Structure M] [Nonempty M], V.Models M →
        ∀ a b : M, a = b ↔ ∀ δ ∈ Δ, SatisfiesDefEqs E (δ.realize ![a, b])) :=
  ⟨fun h ↦ ⟨h.iff_varietyEntails, h.fmla_iff_defEqs, h.eq_iff_satisfiesDefEqs⟩, fun ⟨h1, h2, h3⟩ ↦
      ⟨h1, h2, h3⟩⟩

/-- Propositional equality expansion of `MatrixLogic.IsAlgebraizableWith`. -/
theorem isAlgebraizableWith_def (V : L.Variety) (Δ : Finset (L.Term (Fin 2)))
    (E : Finset (L.Term Unit × L.Term Unit)) {P : Type w} (R : SetFmlaRelation L P) :
    IsAlgebraizableWith.{u, v, w} V Δ E R =
      ((∀ (Γ : Set (L.Term P)) (φ : L.Term P), R Γ φ ↔ VarietyEntails.{u, v, w} V E Γ φ) ∧
      (∀ φ : L.Term P,
        (∀ δ ∈ Δ, ∀ e ∈ E, R {φ} (δ.applyBin (e.1.applyUnary φ) (e.2.applyUnary φ))) ∧
          R {ψ | ∃ δ ∈ Δ, ∃ e ∈ E, ψ = δ.applyBin (e.1.applyUnary φ) (e.2.applyUnary φ)} φ) ∧
      (∀ (M : Type w) [L.Structure M] [Nonempty M], V.Models M →
        ∀ a b : M, a = b ↔ ∀ δ ∈ Δ, SatisfiesDefEqs E (δ.realize ![a, b]))) :=
  propext isAlgebraizableWith_iff

/-- In any algebraizable logic, every diagonal equivalence formula `δ(φ, φ)` for `δ ∈ Δ` is a
theorem (`R ∅ (δ.applyBin φ φ)`). -/
theorem IsAlgebraizableWith.emp_applyBin_self {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, w} V Δ E R) {δ : L.Term (Fin 2)} (hδ : δ ∈ Δ)
    (φ : L.Term P) : R ∅ (δ.applyBin φ φ) := by
  rw [h.iff_varietyEntails, varietyEntails_iff]
  intro M _ _ hM v _
  rw [Term.realize_applyBin]
  exact (h.eq_iff_satisfiesDefEqs M hM (φ.realize v) (φ.realize v)).mp rfl δ hδ

/-- Specialization of `emp_applyBin_self` to propositional variables: `R ∅ (δ(p, p))` for every
`δ ∈ Δ` and `p : P`. -/
theorem IsAlgebraizableWith.emp_applyBin_var_self {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, w} V Δ E R) {δ : L.Term (Fin 2)} (hδ : δ ∈ Δ) (p : P) :
    R ∅ (δ.applyBin (Term.var p) (Term.var p)) :=
  h.emp_applyBin_self hδ (Term.var p)

/-- When the equivalence system `Δ` is empty, every nonempty `V`-model in universe `w` is a
`Subsingleton`. -/
theorem IsAlgebraizableWith.subsingleton_of_empty {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, w} V Δ E R) (hΔ : Δ = ∅) (M : Type w) [L.Structure M]
    [Nonempty M] (hM : V.Models M) : Subsingleton M :=
  ⟨fun a b ↦ (h.eq_iff_satisfiesDefEqs M hM a b).mpr fun _ hmem ↦
    False.elim (Finset.notMem_empty _ (hΔ ▸ hmem))⟩

/-- When `Δ = ∅`, every formula `φ` is a theorem of `R` from the empty premise set. -/
theorem IsAlgebraizableWith.emp_of_empty {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, w} V Δ E R) (hΔ : Δ = ∅) (φ : L.Term P) : R ∅ φ := by
  rw [h.iff_varietyEntails, varietyEntails_iff]
  intro M _ _ hM v _
  have _ : Subsingleton M := h.subsingleton_of_empty hΔ M hM
  exact SatisfiesDefEqs.of_subsingleton E (φ.realize v)

/-- Every Blok–Pigozzi algebraizable logic automatically admits a 1-variable theorem schema
`τ : L.Term Unit` satisfying `∀ p : P, R ∅ (τ.applyUnary (Term.var p))`. -/
theorem IsAlgebraizableWith.exists_unary_theorem {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, w} V Δ E R) :
    ∃ τ : L.Term Unit, ∀ p : P, R ∅ (τ.applyUnary (Term.var p)) := by
  by_cases hΔ : Δ.Nonempty
  · obtain ⟨δ₀, hδ₀⟩ := hΔ
    refine ⟨δ₀.applyBin (Term.var ()) (Term.var ()), fun p ↦ ?_⟩
    rw [Term.applyUnary_def, Term.subst_applyBin]
    exact h.emp_applyBin_var_self hδ₀ p
  · exact ⟨Term.var (), fun p ↦ h.emp_of_empty (Finset.not_nonempty_iff_eq_empty.mp hΔ) _⟩

/-- Every finitary Tarskian logic `R` that is Blok–Pigozzi algebraizable and admits a conjunction
connective upgrades `HasSetMIP R` directly to `HasMIP R`. -/
theorem IsAlgebraizableWith.hasMIP_of_hasSetMIP {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (hAlg : IsAlgebraizableWith.{u, v, w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R) (hSet : HasSetMIP R) :
    HasMIP R :=
  hSet.hasMIP_of_hasConjProp hConj hAlg.exists_unary_theorem

/-- Every finitary Tarskian logic `R` that is Blok–Pigozzi algebraizable and admits a conjunction
connective upgrades `HasSetMIP R` directly to `HasDIP R`. -/
theorem IsAlgebraizableWith.hasDIP_of_hasSetMIP {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (hAlg : IsAlgebraizableWith.{u, v, w} V Δ E R)
    {conj : L.Term (Fin 2)} (hConj : HasConjProp conj R) (hSet : HasSetMIP R) :
    HasDIP R :=
  (hAlg.hasMIP_of_hasSetMIP hConj hSet).hasDIP

/-! ### Presentation Congruences and Quotients in Varieties -/

/-- Presentation congruence on `L.Term P` in a variety `V`, generated modulo `V` by the `E`-defining
equations for formulas in `Γ` together with an arbitrary set `S` of extra term equations. -/
def presentationCong (V : L.Variety) (E : Finset (L.Term Unit × L.Term Unit)) {P : Type*}
    (Γ : Set (L.Term P)) (S : Set (L.Term P × L.Term P)) : L.Congruence (L.Term P) :=
  Quasivariety.qCong V.toQuasivariety
    (Congruence.conGenSet
      ({p | ∃ γ ∈ Γ, ∃ e ∈ E, p = (e.1.applyUnary γ, e.2.applyUnary γ)} ∪ S))

/-- Definitional equality for `MatrixLogic.presentationCong`. -/
theorem presentationCong_def (V : L.Variety) (E : Finset (L.Term Unit × L.Term Unit))
    {P : Type*} (Γ : Set (L.Term P)) (S : Set (L.Term P × L.Term P)) :
    presentationCong V E Γ S =
      Quasivariety.qCong V.toQuasivariety
        (Congruence.conGenSet
          ({p | ∃ γ ∈ Γ, ∃ e ∈ E, p = (e.1.applyUnary γ, e.2.applyUnary γ)} ∪ S)) := rfl

/-- Monotonicity of `presentationCong` in both `Γ` and `S`. -/
theorem presentationCong_mono {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type*} {Γ₁ Γ₂ : Set (L.Term P)} {S₁ S₂ : Set (L.Term P × L.Term P)}
    (hΓ : Γ₁ ⊆ Γ₂) (hS : S₁ ⊆ S₂) :
    presentationCong V E Γ₁ S₁ ≤ presentationCong V E Γ₂ S₂ := by
  refine (Quasivariety.qCong_le_iff
    (Quasivariety.qCong_models V.toQuasivariety _)).mpr ?_
  refine (Congruence.conGenSet_mono ?_).trans (Quasivariety.le_qCong V.toQuasivariety _)
  rintro p (⟨γ, hγ, e, he, rfl⟩ | hpS)
  · exact Or.inl ⟨γ, hΓ hγ, e, he, rfl⟩
  · exact Or.inr (hS hpS)

/-- Every presentation quotient `(presentationCong V E Γ S).Quotient` is a model of `V`. -/
theorem models_presentationQuotient (V : L.Variety) (E : Finset (L.Term Unit × L.Term Unit))
    {P : Type*} (Γ : Set (L.Term P)) (S : Set (L.Term P × L.Term P)) :
    V.Models (presentationCong V E Γ S).Quotient :=
  (V.toQuasivariety_models_iff _).mp (Quasivariety.qCong_models V.toQuasivariety _)

/-- For every `γ ∈ Γ`, its image in `(presentationCong V E Γ S).Quotient` satisfies the defining
equations `E`. -/
theorem satisfiesDefEqs_quotMk_of_mem_presentationCong {V : L.Variety}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type*} {Γ : Set (L.Term P)}
    {S : Set (L.Term P × L.Term P)} {γ : L.Term P} (hγ : γ ∈ Γ) :
    SatisfiesDefEqs E ((presentationCong V E Γ S).quotMk γ) := by
  rw [satisfiesDefEqs_quotMk_iff]
  intro e he
  exact Quasivariety.le_qCong V.toQuasivariety _
    (Congruence.le_conGenSet_of_mem (Or.inl ⟨γ, hγ, e, he, rfl⟩))

/-- Every explicit generator pair `p ∈ S` becomes equal in `(presentationCong V E Γ S).Quotient`. -/
theorem quotMk_eq_of_mem_presentationCong {V : L.Variety}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type*} {Γ : Set (L.Term P)}
    {S : Set (L.Term P × L.Term P)} {p : L.Term P × L.Term P} (hp : p ∈ S) :
    (presentationCong V E Γ S).quotMk p.1 = (presentationCong V E Γ S).quotMk p.2 :=
  Congruence.quotMk_eq_iff.mpr
    (Quasivariety.le_qCong V.toQuasivariety _ (Congruence.le_conGenSet_of_mem (Or.inr hp)))

/-- **Universal Property of `presentationCong`**: a homomorphism `h : L.Term P →[L] M` into a
`V`-model `M` factors through `presentationCong V E Γ S` iff `h γ` satisfies `E` for every `γ ∈ Γ`
and `h p.1 = h p.2` for every `p ∈ S`. -/
@[grind =]
theorem presentationCong_le_ker_iff {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P M : Type*} [L.Structure M] (hM : V.Models M) (Γ : Set (L.Term P))
    (S : Set (L.Term P × L.Term P)) (h : L.Term P →[L] M) :
    presentationCong V E Γ S ≤ Congruence.ker h ↔
      (∀ γ ∈ Γ, SatisfiesDefEqs E (h γ)) ∧ (∀ p ∈ S, h p.1 = h p.2) := by
  have hQ : V.toQuasivariety.Models (Congruence.ker h).Quotient :=
    ((V.toQuasivariety_models_iff M).mpr hM).of_injective (Congruence.kerLift h)
      (Congruence.kerLift_injective h)
  rw [presentationCong_def, Quasivariety.qCong_le_iff hQ, Congruence.conGenSet_le_iff]
  constructor
  · intro hall
    refine ⟨fun γ hγ ↦ (satisfiesDefEqs_hom_term_iff h γ).mpr fun e he ↦ ?_,
      fun p hp ↦ (Congruence.ker_rel h).mp (hall p (Or.inr hp))⟩
    exact (Congruence.ker_rel h).mp (hall _ (Or.inl ⟨γ, hγ, e, he, rfl⟩))
  · rintro ⟨hΓ, hS⟩ p (⟨γ, hγ, e, he, rfl⟩ | hpS)
    · exact (Congruence.ker_rel h).mpr ((satisfiesDefEqs_hom_term_iff h γ).mp (hΓ γ hγ) e he)
    · exact (Congruence.ker_rel h).mpr (hS p hpS)

/-- Universal descended `L`-homomorphism `(presentationCong V E Γ S).Quotient →[L] M` induced by
`h : L.Term P →[L] M` into a `V`-model `M`. -/
def presentationLift {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)} {P M : Type*}
    [L.Structure M] (hM : V.Models M) {Γ : Set (L.Term P)} {S : Set (L.Term P × L.Term P)}
    (h : L.Term P →[L] M) (hΓ : ∀ γ ∈ Γ, SatisfiesDefEqs E (h γ))
    (hS : ∀ p ∈ S, h p.1 = h p.2) :
    (presentationCong V E Γ S).Quotient →[L] M :=
  (presentationCong V E Γ S).lift h ((presentationCong_le_ker_iff hM Γ S h).mpr ⟨hΓ, hS⟩)

/-- Evaluating `presentationLift` on `toQuotient φ` returns `h φ`. -/
@[simp, grind =]
theorem presentationLift_toQuotient {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P M : Type*} [L.Structure M] (hM : V.Models M) {Γ : Set (L.Term P)}
    {S : Set (L.Term P × L.Term P)} (h : L.Term P →[L] M)
    (hΓ : ∀ γ ∈ Γ, SatisfiesDefEqs E (h γ)) (hS : ∀ p ∈ S, h p.1 = h p.2) (φ : L.Term P) :
    presentationLift hM h hΓ hS ((presentationCong V E Γ S).toQuotient φ) = h φ := rfl

/-- Evaluating `presentationLift` on `quotMk φ` returns `h φ`. -/
theorem presentationLift_quotMk {V : L.Variety} {E : Finset (L.Term Unit × L.Term Unit)}
    {P M : Type*} [L.Structure M] (hM : V.Models M) {Γ : Set (L.Term P)}
    {S : Set (L.Term P × L.Term P)} (h : L.Term P →[L] M)
    (hΓ : ∀ γ ∈ Γ, SatisfiesDefEqs E (h γ)) (hS : ∀ p ∈ S, h p.1 = h p.2) (φ : L.Term P) :
    presentationLift hM h hΓ hS ((presentationCong V E Γ S).quotMk φ) = h φ := rfl

/-- Soundness of the presentation quotient for `VarietyEntails` across any variable universe `w`.
-/
theorem VarietyEntails.of_satisfiesDefEqs_presentationQuotient {V : L.Variety}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type w} {Γ : Set (L.Term P)} {φ : L.Term P}
    (h : SatisfiesDefEqs E ((presentationCong V E Γ ∅).quotMk φ)) :
    VarietyEntails.{u, v, w} V E Γ φ := by
  intro M _ _ hM v hv
  let f := presentationLift hM (S := ∅) (Term.evalHom v)
    (fun γ hγ ↦ hv γ hγ) (fun _ hp ↦ False.elim hp)
  have hf : f ((presentationCong V E Γ ∅).quotMk φ) = φ.realize v := rfl
  exact hf ▸ SatisfiesDefEqs.map f h

/-- **Syntactic-Semantic Characterization of `VarietyEntails`**: for `P : Type (max u w)` (in
particular, for any `P : Type w` when `L : Language.{0, v}`), `VarietyEntails V E Γ φ` holds iff
the equivalence class of `φ` in `(presentationCong V E Γ ∅).Quotient` satisfies `E`. -/
theorem varietyEntails_iff_satisfiesDefEqs_presentationQuotient (V : L.Variety)
    (E : Finset (L.Term Unit × L.Term Unit)) {P : Type (max u w)}
    (Γ : Set (L.Term P)) (φ : L.Term P) :
    VarietyEntails.{u, v, max u w} V E Γ φ ↔
      SatisfiesDefEqs E ((presentationCong V E Γ ∅).quotMk φ) := by
  refine ⟨fun h ↦ ?_, VarietyEntails.of_satisfiesDefEqs_presentationQuotient⟩
  let c := presentationCong V E Γ ∅
  have hne : Nonempty c.Quotient := ⟨c.quotMk φ⟩
  have hmod : V.Models c.Quotient := models_presentationQuotient V E Γ ∅
  let v : P → c.Quotient := c.quotMk ∘ Term.var
  have hreal : ∀ ψ : L.Term P, ψ.realize v = c.quotMk ψ := fun ψ ↦ by
    rw [c.realize_term_quotMk, Term.realize_var_id]
  have hres := h c.Quotient hmod v fun γ hγ ↦ by
    rw [hreal γ]
    exact satisfiesDefEqs_quotMk_of_mem_presentationCong hγ
  rwa [hreal φ] at hres

/-- Finitary character of `presentationCong`: any pair related by `presentationCong V E Γ ∅` is
already related by `presentationCong V E ↑Γ₀ ∅` for some finite subset `Γ₀ ⊆ Γ`. -/
theorem mem_presentationCong_empty_iff_exists_finset {V : L.Variety}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type*} {Γ : Set (L.Term P)}
    {t₁ t₂ : L.Term P} :
    presentationCong V E Γ ∅ t₁ t₂ ↔
      ∃ Γ₀ : Finset (L.Term P), (↑Γ₀ : Set (L.Term P)) ⊆ Γ ∧
        presentationCong V E (↑Γ₀) ∅ t₁ t₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, hΓ₀, h⟩ ↦ presentationCong_mono hΓ₀ Set.Subset.rfl h⟩
  classical
  let I := {Γ₀ : Finset (L.Term P) // (↑Γ₀ : Set (L.Term P)) ⊆ Γ}
  have hneI : Nonempty I := ⟨⟨∅, by simp⟩⟩
  let fam : I → L.Congruence (L.Term P) := fun i ↦ presentationCong V E (↑i.val) ∅
  have hdir : Directed (· ≤ ·) fam := fun i j ↦
    ⟨⟨i.val ∪ j.val, by simp [i.property, j.property]⟩,
      presentationCong_mono (Finset.coe_subset.mpr Finset.subset_union_left) Set.Subset.rfl,
      presentationCong_mono (Finset.coe_subset.mpr Finset.subset_union_right) Set.Subset.rfl⟩
  have hle : presentationCong V E Γ ∅ ≤ ⨆ i : I, fam i := by
    rw [presentationCong_def, Variety.qCong_eq_sup]
    refine sup_le ?_ (Congruence.conGenSet_le_iff.mpr ?_)
    · refine le_trans ?_ (le_iSup fam ⟨∅, by simp⟩)
      exact (Quasivariety.qCong_le_iff (Quasivariety.qCong_models _ _)).mpr bot_le
    · rintro p (⟨γ, hγ, e, he, rfl⟩ | hp)
      · refine le_iSup fam ⟨{γ}, by simpa using hγ⟩ ?_
        exact Quasivariety.le_qCong V.toQuasivariety _
          (Congruence.le_conGenSet_of_mem (Or.inl ⟨γ, by simp, e, he, rfl⟩))
      · exact False.elim hp
  obtain ⟨⟨Γ₀, hΓ₀⟩, hmem⟩ := (Congruence.mem_iSup_of_directed hdir).mp (hle h)
  exact ⟨Γ₀, hΓ₀, hmem⟩

/-- Semantic variety consequence `VarietyEntails.{u, v, max u w} V E` over `P : Type (max u w)` is
always a finitary Tarskian $\textsc{Set-Fmla}$ logic (`IsSetFmlaLogic`). -/
instance isSetFmlaLogic_varietyEntails (V : L.Variety)
    (E : Finset (L.Term Unit × L.Term Unit)) (P : Type (max u w)) :
    IsSetFmlaLogic (VarietyEntails.{u, v, max u w} V E (P := P)) where
  refl _ _ h := VarietyEntails.refl h
  mono _ _ _ h hsub := VarietyEntails.mono h hsub
  trans _ _ _ hΔ hΓ := VarietyEntails.trans hΔ hΓ
  subst_invariance _ _ σ h := VarietyEntails.subst σ h
  finitary {Γ φ} h := by
    classical
    rw [varietyEntails_iff_satisfiesDefEqs_presentationQuotient, satisfiesDefEqs_quotMk_iff] at h
    choose f hf_sub hf_rel using fun e : {e // e ∈ E} ↦
      mem_presentationCong_empty_iff_exists_finset.mp (h e.val e.property)
    let Γ₀ : Finset (L.Term P) := E.attach.biUnion f
    have hΓ₀ : (↑Γ₀ : Set (L.Term P)) ⊆ Γ := by
      intro γ hγ
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hγ) with ⟨e, _, hγe⟩
      exact hf_sub e (Finset.mem_coe.mpr hγe)
    refine ⟨Γ₀, hΓ₀, ?_⟩
    rw [varietyEntails_iff_satisfiesDefEqs_presentationQuotient, satisfiesDefEqs_quotMk_iff]
    intro e he
    have hsub_e : (↑(f ⟨e, he⟩) : Set (L.Term P)) ⊆ ↑Γ₀ :=
      Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem f (Finset.mem_attach E ⟨e, he⟩))
    exact presentationCong_mono hsub_e Set.Subset.rfl (hf_rel ⟨e, he⟩)

/-- Every Blok–Pigozzi algebraizable relation `R` over `P : Type (max u w)` is automatically a
finitary Tarskian $\textsc{Set-Fmla}$ logic (`IsSetFmlaLogic`). -/
theorem IsAlgebraizableWith.isSetFmlaLogic {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
    {E : Finset (L.Term Unit × L.Term Unit)} {P : Type (max u w)} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, max u w} V Δ E R) : IsSetFmlaLogic R := by
  have heq : R = VarietyEntails.{u, v, max u w} V E (P := P) := by
    ext Γ φ
    exact h.iff_varietyEntails Γ φ
  rw [heq]
  exact inferInstance

/-- Under `IsAlgebraizableWith`, `R Γ φ` holds iff `quotMk φ` satisfies `E` in
`(presentationCong V E Γ ∅).Quotient`. -/
theorem IsAlgebraizableWith.iff_satisfiesDefEqs_presentationQuotient {V : L.Variety}
    {Δ : Finset (L.Term (Fin 2))} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type (max u w)} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, max u w} V Δ E R) (Γ : Set (L.Term P)) (φ : L.Term P) :
    R Γ φ ↔ SatisfiesDefEqs E ((presentationCong V E Γ ∅).quotMk φ) :=
  (h.iff_varietyEntails Γ φ).trans (varietyEntails_iff_satisfiesDefEqs_presentationQuotient V E Γ φ)

/-- **Lindenbaum–Tarski Presentation Congruence Characterization**: under `IsAlgebraizableWith`,
`presentationCong V E Γ ∅` relates `ψ₁` and `ψ₂` iff `R Γ (δ.applyBin ψ₁ ψ₂)` holds for every
`δ ∈ Δ`. -/
theorem IsAlgebraizableWith.presentationCong_rel_iff {V : L.Variety}
    {Δ : Finset (L.Term (Fin 2))} {E : Finset (L.Term Unit × L.Term Unit)}
    {P : Type (max u w)} {R : SetFmlaRelation L P}
    (h : IsAlgebraizableWith.{u, v, max u w} V Δ E R) (Γ : Set (L.Term P))
    (ψ₁ ψ₂ : L.Term P) :
    presentationCong V E Γ ∅ ψ₁ ψ₂ ↔ ∀ δ ∈ Δ, R Γ (δ.applyBin ψ₁ ψ₂) := by
  let c := presentationCong V E Γ ∅
  have hne : Nonempty c.Quotient := ⟨c.quotMk ψ₁⟩
  have hmod : V.Models c.Quotient := models_presentationQuotient V E Γ ∅
  rw [← c.quotMk_eq_iff, h.eq_iff_satisfiesDefEqs c.Quotient hmod]
  refine forall₂_congr fun δ _ ↦ ?_
  have htuple : ![c.quotMk ψ₁, c.quotMk ψ₂] = c.quotMk ∘ ![ψ₁, ψ₂] := by
    ext i
    fin_cases i <;> rfl
  rw [htuple, c.realize_term_quotMk, Term.realize_term_eq_subst, ← Term.applyBin_def,
    ← h.iff_satisfiesDefEqs_presentationQuotient Γ (δ.applyBin ψ₁ ψ₂)]

end Algebraizable

/-! ### Nontrivial Benchmark Witness: Implicative Meet-Semilattices -/

section BenchmarkWitness

/-- Nullary constant symbol `⊤` of `impSemilatticeLang`. -/
inductive ImpSemilatticeConst : Type
  /-- Greatest element constant `⊤`. -/
  | top
  deriving DecidableEq

/-- Binary operation symbols `∧` and `→` of `impSemilatticeLang`. -/
inductive ImpSemilatticeBinOp : Type
  /-- Binary meet `∧`. -/
  | meet
  /-- Binary relative pseudocomplement `→`. -/
  | imp
  deriving DecidableEq

/-- Algebraic first-order signature `(⊤, ∧, →)` of implicative meet-semilattices. -/
@[reducible]
def impSemilatticeLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ImpSemilatticeConst
    | 2 => ImpSemilatticeBinOp
    | _ => Empty
  Relations _ := Empty

/-- Decidable equality on function symbols of `impSemilatticeLang` in every arity `n`. -/
instance instDecidableEqImpSemilatticeFunctions :
    ∀ n : ℕ, DecidableEq (impSemilatticeLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq ImpSemilatticeConst)
  | 1 => inferInstanceAs (DecidableEq Empty)
  | 2 => inferInstanceAs (DecidableEq ImpSemilatticeBinOp)
  | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Syntactic constant term `⊤` in `impSemilatticeLang.Term α`. -/
def islTopTerm {α : Type*} : impSemilatticeLang.Term α :=
  Term.func (L := impSemilatticeLang) (l := 0) ImpSemilatticeConst.top finZeroElim

/-- Syntactic binary meet term `s ∧ t` in `impSemilatticeLang.Term α`. -/
def islMeetTerm {α : Type*} (s t : impSemilatticeLang.Term α) : impSemilatticeLang.Term α :=
  Term.func (L := impSemilatticeLang) (l := 2) ImpSemilatticeBinOp.meet ![s, t]

/-- Syntactic binary implication term `s → t` in `impSemilatticeLang.Term α`. -/
def islImpTerm {α : Type*} (s t : impSemilatticeLang.Term α) : impSemilatticeLang.Term α :=
  Term.func (L := impSemilatticeLang) (l := 2) ImpSemilatticeBinOp.imp ![s, t]

private theorem islRealize_top {α M : Type*} [impSemilatticeLang.Structure M] (v : α → M) :
    (islTopTerm : impSemilatticeLang.Term α).realize v =
      Structure.funMap (L := impSemilatticeLang) (n := 0) ImpSemilatticeConst.top finZeroElim := by
  simp only [islTopTerm, Term.realize_func]
  exact congrArg _ (Subsingleton.elim _ _)

private theorem islRealize_meet {α M : Type*} [impSemilatticeLang.Structure M]
    (s t : impSemilatticeLang.Term α) (v : α → M) :
    (islMeetTerm s t).realize v =
      Structure.funMap (L := impSemilatticeLang) (n := 2) ImpSemilatticeBinOp.meet
        ![s.realize v, t.realize v] := by
  simp only [islMeetTerm, Term.realize_func]
  refine congrArg _ (funext fun i ↦ ?_)
  fin_cases i <;> rfl

private theorem islRealize_imp {α M : Type*} [impSemilatticeLang.Structure M]
    (s t : impSemilatticeLang.Term α) (v : α → M) :
    (islImpTerm s t).realize v =
      Structure.funMap (L := impSemilatticeLang) (n := 2) ImpSemilatticeBinOp.imp
        ![s.realize v, t.realize v] := by
  simp only [islImpTerm, Term.realize_func]
  refine congrArg _ (funext fun i ↦ ?_)
  fin_cases i <;> rfl

private theorem islApplyUnary_top {α : Type*} (φ : impSemilatticeLang.Term α) :
    (islTopTerm : impSemilatticeLang.Term Unit).applyUnary φ = islTopTerm := by
  simp only [islTopTerm, Term.applyUnary_func]
  exact congrArg _ (Subsingleton.elim _ _)

/-- Enumeration of Monteiro–Nemitz's equational basis for implicative meet-semilattices. -/
inductive ImpSemilatticeAxiom : Type
  /-- Associativity of meet `(x₀ ∧ x₁) ∧ x₂ ≈ x₀ ∧ (x₁ ∧ x₂)`. -/
  | meetAssoc
  /-- Commutativity of meet `x₀ ∧ x₁ ≈ x₁ ∧ x₀`. -/
  | meetComm
  /-- Idempotence of meet `x₀ ∧ x₀ ≈ x₀`. -/
  | meetIdem
  /-- Self-implication `x₀ → x₀ ≈ ⊤`. -/
  | impRefl
  /-- Modus ponens absorption `x₀ ∧ (x₀ → x₁) ≈ x₀ ∧ x₁`. -/
  | meetImpEq
  /-- Right weakening absorption `x₁ ∧ (x₀ → x₁) ≈ x₁`. -/
  | meetImpAbsorb
  /-- Right distributivity of implication over meet `x₀ → (x₁ ∧ x₂) ≈ (x₀ → x₁) ∧ (x₀ → x₂)`. -/
  | impMeetDistrib

/-- Finitary equation over `impSemilatticeLang` corresponding to each `ImpSemilatticeAxiom`. -/
def ImpSemilatticeAxiom.toFinEquation : ImpSemilatticeAxiom → impSemilatticeLang.FinEquation
  | .meetAssoc =>
    ⟨3, islMeetTerm (islMeetTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      islMeetTerm (Term.var 0) (islMeetTerm (Term.var 1) (Term.var 2))⟩
  | .meetComm => ⟨2, islMeetTerm (Term.var 0) (Term.var 1), islMeetTerm (Term.var 1) (Term.var 0)⟩
  | .meetIdem => ⟨1, islMeetTerm (Term.var 0) (Term.var 0), Term.var 0⟩
  | .impRefl => ⟨1, islImpTerm (Term.var 0) (Term.var 0), islTopTerm⟩
  | .meetImpEq =>
    ⟨2, islMeetTerm (Term.var 0) (islImpTerm (Term.var 0) (Term.var 1)),
      islMeetTerm (Term.var 0) (Term.var 1)⟩
  | .meetImpAbsorb => ⟨2, islMeetTerm (Term.var 1) (islImpTerm (Term.var 0) (Term.var 1)),
      Term.var 1⟩
  | .impMeetDistrib =>
    ⟨3, islImpTerm (Term.var 0) (islMeetTerm (Term.var 1) (Term.var 2)),
      islMeetTerm (islImpTerm (Term.var 0) (Term.var 1))
        (islImpTerm (Term.var 0) (Term.var 2))⟩

/-- The equational variety of implicative (Brouwerian) meet-semilattices. -/
def impSemilatticeVariety : impSemilatticeLang.Variety :=
  ⟨Set.range ImpSemilatticeAxiom.toFinEquation⟩

/-- Definitional equality for `MatrixLogic.impSemilatticeVariety`. -/
theorem impSemilatticeVariety_def :
    impSemilatticeVariety = ⟨Set.range ImpSemilatticeAxiom.toFinEquation⟩ := rfl

/-- Standard two-element implicative meet-semilattice structure on `ULift.{w} Bool`. -/
instance instImpSemilatticeStructULiftBool : impSemilatticeLang.Structure (ULift.{w} Bool) where
  funMap {n} f x :=
    match n, f with
    | 0, .top => ULift.up true
    | 2, .meet => ULift.up ((x 0).down && (x 1).down)
    | 2, .imp => ULift.up (!(x 0).down || (x 1).down)
  RelMap _ _ := False

/-- `ULift.{w} Bool` models `impSemilatticeVariety` in every carrier universe `w`. -/
theorem uliftBool_models_impSemilatticeVariety :
    impSemilatticeVariety.Models (ULift.{w} Bool) := by
  rintro _ ⟨ax, rfl⟩
  rw [satisfiesEquation_iff]
  cases ax <;> dsimp only [ImpSemilatticeAxiom.toFinEquation] <;> intro v
  · rw [islRealize_meet, islRealize_meet, islRealize_meet, islRealize_meet,
      Term.realize_var, Term.realize_var, Term.realize_var]
    apply ULift.ext
    change (((v 0).down && (v 1).down) && (v 2).down) =
      ((v 0).down && ((v 1).down && (v 2).down))
    cases (v 0).down <;> cases (v 1).down <;> cases (v 2).down <;> rfl
  · rw [islRealize_meet, islRealize_meet, Term.realize_var, Term.realize_var]
    apply ULift.ext
    change ((v 0).down && (v 1).down) = ((v 1).down && (v 0).down)
    cases (v 0).down <;> cases (v 1).down <;> rfl
  · rw [islRealize_meet, Term.realize_var]
    apply ULift.ext
    change ((v 0).down && (v 0).down) = (v 0).down
    cases (v 0).down <;> rfl
  · rw [islRealize_imp, islRealize_top, Term.realize_var]
    apply ULift.ext
    change (!(v 0).down || (v 0).down) = true
    cases (v 0).down <;> rfl
  · rw [islRealize_meet, islRealize_imp, islRealize_meet, Term.realize_var, Term.realize_var]
    apply ULift.ext
    change ((v 0).down && (!(v 0).down || (v 1).down)) = ((v 0).down && (v 1).down)
    cases (v 0).down <;> cases (v 1).down <;> rfl
  · rw [islRealize_meet, islRealize_imp, Term.realize_var, Term.realize_var]
    apply ULift.ext
    change ((v 1).down && (!(v 0).down || (v 1).down)) = (v 1).down
    cases (v 0).down <;> cases (v 1).down <;> rfl
  · rw [islRealize_imp, islRealize_meet, islRealize_meet, islRealize_imp, islRealize_imp,
      Term.realize_var, Term.realize_var, Term.realize_var]
    apply ULift.ext
    change (!(v 0).down || ((v 1).down && (v 2).down)) =
      ((!(v 0).down || (v 1).down) && (!(v 0).down || (v 2).down))
    cases (v 0).down <;> cases (v 1).down <;> cases (v 2).down <;> rfl

/-- Equivalence system `Δ = {x₀ → x₁, x₁ → x₀}` for implicative meet-semilattices. -/
def impSemilatticeEquivSys : Finset (impSemilatticeLang.Term (Fin 2)) :=
  {islImpTerm (Term.var 0) (Term.var 1), islImpTerm (Term.var 1) (Term.var 0)}

/-- Defining equation set `E = {(x, ⊤)}` for implicative meet-semilattices. -/
def impSemilatticeDefEqs : Finset (impSemilatticeLang.Term Unit × impSemilatticeLang.Term Unit) :=
  {(Term.var (), islTopTerm)}

/-- Semantic consequence relation over `impSemilatticeVariety` with defining equation `x ≈ ⊤`. -/
def impSemilatticeEntails (P : Type w) : SetFmlaRelation impSemilatticeLang P :=
  VarietyEntails.{0, 0, w} impSemilatticeVariety impSemilatticeDefEqs

private theorem satisfiesDefEqs_impSemilatticeDefEqs_iff {M : Type*}
    [impSemilatticeLang.Structure M] (a : M) :
    SatisfiesDefEqs impSemilatticeDefEqs a ↔
      a = Structure.funMap (L := impSemilatticeLang) (n := 0) ImpSemilatticeConst.top
        finZeroElim := by
  simp only [impSemilatticeDefEqs, satisfiesDefEqs_iff, Finset.mem_singleton, forall_eq,
    Term.realize_var, islRealize_top]

private theorem isl_eq_ax {M : Type w} [impSemilatticeLang.Structure M]
    (hM : impSemilatticeVariety.Models M) (ax : ImpSemilatticeAxiom) :
    SatisfiesEquation M ax.toFinEquation.2.1 ax.toFinEquation.2.2 :=
  hM ax.toFinEquation ⟨ax, rfl⟩

private theorem isl_eq_iff_imp_top {M : Type w} [impSemilatticeLang.Structure M]
    (hM : impSemilatticeVariety.Models M) (a b : M) :
    a = b ↔
      Structure.funMap (L := impSemilatticeLang) (n := 2) .imp ![a, b] =
        Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim ∧
      Structure.funMap (L := impSemilatticeLang) (n := 2) .imp ![b, a] =
        Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim := by
  let topM : M := Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim
  let meetM (x y : M) : M := Structure.funMap (L := impSemilatticeLang) (n := 2) .meet ![x, y]
  let impM (x y : M) : M := Structure.funMap (L := impSemilatticeLang) (n := 2) .imp ![x, y]
  have hrefl : ∀ x : M, impM x x = topM := fun x ↦ by
    have h := satisfiesEquation_iff.mp (isl_eq_ax hM .impRefl) ![x]
    simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_imp, islRealize_top,
      Term.realize_var, Matrix.cons_val_zero] at h
    exact h
  have hcomm : ∀ x y : M, meetM x y = meetM y x := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (isl_eq_ax hM .meetComm) ![x, y]
    simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_meet, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h
  have hmp : ∀ x y : M, meetM x (impM x y) = meetM x y := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (isl_eq_ax hM .meetImpEq) ![x, y]
    simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_meet, islRealize_imp,
      Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h
  have habs : ∀ x y : M, meetM y (impM x y) = y := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (isl_eq_ax hM .meetImpAbsorb) ![x, y]
    simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_meet, islRealize_imp,
      Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h
  have htop : ∀ x : M, meetM x topM = x := fun x ↦ by
    rw [← hrefl x]
    exact habs x x
  refine ⟨fun h ↦ h ▸ ⟨hrefl a, hrefl a⟩, fun ⟨hab, hba⟩ ↦ ?_⟩
  change impM a b = topM at hab
  change impM b a = topM at hba
  calc
    a = meetM a topM := (htop a).symm
    _ = meetM a (impM a b) := by rw [hab]
    _ = meetM a b := hmp a b
    _ = meetM b a := hcomm a b
    _ = meetM b (impM b a) := (hmp b a).symm
    _ = meetM b topM := by rw [hba]
    _ = b := htop b

/-- **Benchmark Theorem**: `impSemilatticeEntails P` is Blok–Pigozzi algebraizable over
`impSemilatticeVariety` with equivalence system `Δ = {x₀ → x₁, x₁ → x₀}` and defining equation
`E = {(x, ⊤)}`. -/
theorem isAlgebraizableWith_impSemilattice (P : Type w) :
    IsAlgebraizableWith.{0, 0, w} impSemilatticeVariety impSemilatticeEquivSys
      impSemilatticeDefEqs (impSemilatticeEntails P) := by
  have heq : ∀ (M : Type w) [impSemilatticeLang.Structure M] [Nonempty M],
      impSemilatticeVariety.Models M → ∀ a b : M,
        a = b ↔ ∀ δ ∈ impSemilatticeEquivSys, SatisfiesDefEqs impSemilatticeDefEqs
          (δ.realize ![a, b]) := by
    intro M _ _ hM a b
    simp only [impSemilatticeEquivSys, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, satisfiesDefEqs_impSemilatticeDefEqs_iff, islRealize_imp,
      Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact isl_eq_iff_imp_top hM a b
  refine ⟨fun _ _ ↦ Iff.rfl, fun φ ↦ ⟨fun δ hδ e he M _ _ hM v hv ↦ ?_,
    fun M _ _ hM v hv ↦ ?_⟩, heq⟩
  · have hφtop : φ.realize v = (islTopTerm : impSemilatticeLang.Term P).realize v := by
      rw [islRealize_top, ← satisfiesDefEqs_impSemilatticeDefEqs_iff]
      exact hv φ (Set.mem_singleton φ)
    have he' : e = (Term.var (), islTopTerm) := Finset.mem_singleton.mp he
    subst he'
    have hsat := (heq M hM (φ.realize v) (islTopTerm.realize v)).mp hφtop δ hδ
    rwa [Term.realize_applyBin, Term.applyUnary_var, islApplyUnary_top]
  · have hall : ∀ δ ∈ impSemilatticeEquivSys,
        SatisfiesDefEqs impSemilatticeDefEqs (δ.realize ![φ.realize v, islTopTerm.realize v]) := by
      intro δ hδ
      have hmem := hv (δ.applyBin ((Term.var ()).applyUnary φ) (islTopTerm.applyUnary φ))
        ⟨δ, hδ, (Term.var (), islTopTerm), Finset.mem_singleton_self _, rfl⟩
      rwa [Term.realize_applyBin, Term.applyUnary_var, islApplyUnary_top] at hmem
    have hφtop := (heq M hM (φ.realize v) (islTopTerm.realize v)).mpr hall
    rw [satisfiesDefEqs_impSemilatticeDefEqs_iff, ← islRealize_top (v := v)]
    exact hφtop

/-- `impSemilatticeEntails P` satisfies `HasConjProp` with respect to `x₀ ∧ x₁`. -/
theorem hasConjProp_impSemilattice (P : Type w) :
    HasConjProp (islMeetTerm (Term.var 0) (Term.var 1)) (impSemilatticeEntails P) := by
  intro φ ψ
  have hmeet_top : ∀ (M : Type w) [impSemilatticeLang.Structure M],
      impSemilatticeVariety.Models M → ∀ a b : M,
        (Structure.funMap (L := impSemilatticeLang) (n := 2) .meet ![a, b] =
          Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim) ↔
          (a = Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim ∧
            b = Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim) := by
    intro M _ hM a b
    let topM : M := Structure.funMap (L := impSemilatticeLang) (n := 0) .top finZeroElim
    let meetM (x y : M) : M := Structure.funMap (L := impSemilatticeLang) (n := 2) .meet ![x, y]
    have hassoc : ∀ x y z : M, meetM (meetM x y) z = meetM x (meetM y z) := fun x y z ↦ by
      have h := satisfiesEquation_iff.mp (isl_eq_ax hM .meetAssoc) ![x, y, z]
      simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_meet, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    have hcomm : ∀ x y : M, meetM x y = meetM y x := fun x y ↦ by
      have h := satisfiesEquation_iff.mp (isl_eq_ax hM .meetComm) ![x, y]
      simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_meet, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    have hidem : ∀ x : M, meetM x x = x := fun x ↦ by
      have h := satisfiesEquation_iff.mp (isl_eq_ax hM .meetIdem) ![x]
      simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_meet, Term.realize_var,
        Matrix.cons_val_zero] at h
      exact h
    have htop : ∀ x : M, meetM x topM = x := fun x ↦ by
      have hrefl := satisfiesEquation_iff.mp (isl_eq_ax hM .impRefl) ![x]
      simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_imp, islRealize_top,
        Term.realize_var, Matrix.cons_val_zero] at hrefl
      have habs := satisfiesEquation_iff.mp (isl_eq_ax hM .meetImpAbsorb) ![x, x]
      simp only [ImpSemilatticeAxiom.toFinEquation, islRealize_meet, islRealize_imp,
        Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at habs
      change meetM x (Structure.funMap (L := impSemilatticeLang) (n := 2) .imp ![x, x]) = x at habs
      rwa [hrefl] at habs
    refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
    · change meetM a b = topM at hab
      have ha : a = topM := by
        calc
          a = meetM a topM := (htop a).symm
          _ = meetM a (meetM a b) := by rw [hab]
          _ = meetM (meetM a a) b := (hassoc a a b).symm
          _ = meetM a b := by rw [hidem a]
          _ = topM := hab
      have hb : b = topM := by
        calc
          b = meetM b topM := (htop b).symm
          _ = meetM b (meetM b a) := by rw [hcomm b a, hab]
          _ = meetM (meetM b b) a := (hassoc b b a).symm
          _ = meetM a b := by rw [hidem b, hcomm b a]
          _ = topM := hab
      exact ⟨ha, hb⟩
    · change meetM a b = topM
      rw [ha, hb]
      exact htop topM
  refine ⟨fun M _ _ hM v hv ↦ ?_, fun M _ _ hM v hv ↦ ?_, fun M _ _ hM v hv ↦ ?_⟩
  · have hφ := (satisfiesDefEqs_impSemilatticeDefEqs_iff _).mp (hv φ (Set.mem_insert φ {ψ}))
    have hψ := (satisfiesDefEqs_impSemilatticeDefEqs_iff _).mp
      (hv ψ (Set.mem_insert_of_mem φ (Set.mem_singleton ψ)))
    simp only [satisfiesDefEqs_impSemilatticeDefEqs_iff, Term.realize_applyBin, islRealize_meet,
      Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hmeet_top M hM (φ.realize v) (ψ.realize v)).mpr ⟨hφ, hψ⟩
  · have hboth := (satisfiesDefEqs_impSemilatticeDefEqs_iff _).mp (hv _ (Set.mem_singleton _))
    simp only [Term.realize_applyBin, islRealize_meet, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hboth
    rw [satisfiesDefEqs_impSemilatticeDefEqs_iff]
    exact ((hmeet_top M hM (φ.realize v) (ψ.realize v)).mp hboth).1
  · have hboth := (satisfiesDefEqs_impSemilatticeDefEqs_iff _).mp (hv _ (Set.mem_singleton _))
    simp only [Term.realize_applyBin, islRealize_meet, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hboth
    rw [satisfiesDefEqs_impSemilatticeDefEqs_iff]
    exact ((hmeet_top M hM (φ.realize v) (ψ.realize v)).mp hboth).2

/-- Over any nonempty variable set `P`, `impSemilatticeEntails P` is non-explosive on `∅`. -/
theorem not_isExplosive_impSemilattice_empty {P : Type w} [Nonempty P] :
    ¬ IsExplosive (impSemilatticeEntails P) ∅ := by
  intro hexp
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hvar := (satisfiesDefEqs_impSemilatticeDefEqs_iff _).mp
    (hexp (Term.var p₀) (ULift.{w} Bool) uliftBool_models_impSemilatticeVariety
      (fun _ ↦ ULift.up false) (fun _ h ↦ False.elim h))
  exact Bool.false_ne_true (congrArg ULift.down hvar)

/-- Nontriviality benchmark: there exists an algebraic signature `L`, a variety `V : L.Variety`
admitting a nontrivial model in universe `w`, finite `Δ` and `E`, a binary conjunction `conj`, and
a non-explosive finitary Tarskian logic `R` satisfying `IsAlgebraizableWith V Δ E R` and
`HasConjProp conj R`. -/
theorem exists_nontrivial_isAlgebraizableWith (P : Type w) [Nonempty P] :
    ∃ (L : Language.{0, 0}) (V : L.Variety) (M : Type w) (_ : L.Structure M) (_ : Nontrivial M)
      (Δ : Finset (L.Term (Fin 2))) (E : Finset (L.Term Unit × L.Term Unit))
      (conj : L.Term (Fin 2)) (R : SetFmlaRelation L P),
      V.Models M ∧ IsSetFmlaLogic R ∧ ¬ IsExplosive R ∅ ∧
        IsAlgebraizableWith.{0, 0, w} V Δ E R ∧ HasConjProp conj R := by
  have hnt : Nontrivial (ULift.{w} Bool) :=
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (congrArg ULift.down h)⟩⟩
  exact ⟨impSemilatticeLang, impSemilatticeVariety, ULift.{w} Bool, inferInstance, hnt,
    impSemilatticeEquivSys, impSemilatticeDefEqs, islMeetTerm (Term.var 0) (Term.var 1),
    impSemilatticeEntails P, uliftBool_models_impSemilatticeVariety,
    (isAlgebraizableWith_impSemilattice P).isSetFmlaLogic,
    not_isExplosive_impSemilattice_empty,
    isAlgebraizableWith_impSemilattice P, hasConjProp_impSemilattice P⟩

end BenchmarkWitness

end MatrixLogic
