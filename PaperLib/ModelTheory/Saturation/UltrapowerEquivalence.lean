module

public import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Ultrapower Elementary Embeddings and Equivalence Bridges

This module formalizes the canonical diagonal elementary embedding of a first-order structure into
its ultrapower via Łoś's theorem, the functorial lifting of first-order isomorphisms to ultrapowers,
the Łoś bridge between first-order definable sets and nonstandard internal extensions
`Ultrafilter.starTupleSet`, and the resulting Keisler–Shelah / Łoś ultrapower elementary equivalence
bridge showing that two structures are elementarily equivalent if and only if their ultrapowers
along an ultrafilter are elementarily equivalent (and in particular whenever their ultrapowers are
first-order isomorphic).

## Main declarations

- `FirstOrder.Language.Ultrapower.const`, `FirstOrder.Language.Ultrapower.germEquiv_const`,
  `FirstOrder.Language.Ultrapower.const_injective`, `FirstOrder.Language.Ultrapower.nonempty_iff`:
  canonical diagonal map $M \to M^{\mathcal{U}}$, its compatibility with
  `FirstOrder.Language.Ultrapower.germEquiv`, injectivity, and nonemptiness characterization.
- `FirstOrder.Language.Ultrapower.term_realize_const`,
  `FirstOrder.Language.Ultrapower.boundedFormula_realize_const`,
  `FirstOrder.Language.Ultrapower.formula_realize_const`,
  `FirstOrder.Language.Ultrapower.boundedFormula_realize_iff_mem_starTupleSet`,
  `FirstOrder.Language.Ultrapower.exists_realize_of_isSaturatedUltrapower`: realization of terms,
  bounded formulas, and formulas in an ultrapower, and the Łoś bridge to `Ultrafilter.starTupleSet`
  and finite-satisfiability realization in saturated ultrapowers.
- `FirstOrder.Language.Ultrapower.elementaryEmbedding`,
  `FirstOrder.Language.Ultrapower.sentence_realize_iff`,
  `FirstOrder.Language.Ultrapower.theory_model_iff`,
  `FirstOrder.Language.Ultrapower.elementarilyEquivalent`: canonical elementary embedding
  $M \hookrightarrow_{\equiv} M^{\mathcal{U}}$, sentence and theory transfer, and elementary
  equivalence $M \equiv_L M^{\mathcal{U}}$.
- `FirstOrder.Language.Equiv.ultrapowerEquiv`,
  `FirstOrder.Language.Equiv.ultrapowerEquiv_refl`,
  `FirstOrder.Language.Equiv.ultrapowerEquiv_comp`,
  `FirstOrder.Language.Ultrapower.elementarilyEquivalent_of_elementarilyEquivalent`,
  `FirstOrder.Language.Ultrapower.elementarilyEquivalent_iff_elementarilyEquivalent`,
  `FirstOrder.Language.Ultrapower.elementarilyEquivalent_of_equiv`,
  `FirstOrder.Language.Ultrapower.elementarilyEquivalent_of_nonempty_equiv`: functorial isomorphism
  lifting and the ultrapower elementary equivalence bridge.
-/

@[expose] public section

section UltrapowerElementaryEquivalenceBridge

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace FirstOrder.Language

variable {L : Language} {I : Type*} {M G H : Type*} [L.Structure M] [L.Structure G] [L.Structure H]

namespace Ultrapower

/-- The canonical diagonal map $\mathrm{const} : N \to N^{\mathcal{U}}$ sending $m \in N$ to the
equivalence class of the constant function $i \mapsto m$. -/
def const {N : Type*} (U : Ultrafilter I) (m : N) : Ultrapower U N :=
  (fun _ : I ↦ m : Ultrapower U N)

/-- Definitional equality for `FirstOrder.Language.Ultrapower.const`. -/
lemma const_def {N : Type*} (U : Ultrafilter I) (m : N) :
    const U m = (fun _ : I ↦ m : Ultrapower U N) :=
  rfl

/-- Under `Ultrapower.germEquiv`, the diagonal map `Ultrapower.const` corresponds to the constant
germ coercion `Filter.Germ.const`. -/
@[simp, grind =]
lemma germEquiv_const {N : Type*} (U : Ultrafilter I) (m : N) :
    germEquiv N U (const U m) = (m : Filter.Germ U.toFilter N) :=
  germEquiv_coe U (fun _ ↦ m)

/-- Under `Ultrapower.germEquiv.symm`, a constant germ in `Filter.Germ` maps to
`Ultrapower.const`. -/
@[simp, grind =]
lemma germEquiv_symm_const {N : Type*} (U : Ultrafilter I) (m : N) :
    (germEquiv N U).symm (m : Filter.Germ U.toFilter N) = const U m :=
  germEquiv_symm_coe U (fun _ ↦ m)

/-- Two constant elements in the ultrapower $N^{\mathcal{U}}$ are equal if and only if their
underlying elements in $N$ are equal. -/
@[simp]
lemma const_eq_iff {N : Type*} (U : Ultrafilter I) {m₁ m₂ : N} :
    const U m₁ = const U m₂ ↔ m₁ = m₂ :=
  Filter.Germ.const_inj

/-- The canonical diagonal map $\mathrm{const} : N \to N^{\mathcal{U}}$ is injective. -/
lemma const_injective {N : Type*} (U : Ultrafilter I) :
    Function.Injective (const U (N := N)) :=
  fun _ _ ↦ (const_eq_iff U).mp

variable (M) in
/-- The ultrapower $M^{\mathcal{U}}$ is nonempty if and only if $M$ is nonempty. -/
@[simp]
lemma nonempty_iff (U : Ultrafilter I) :
    Nonempty (Ultrapower U M) ↔ Nonempty M := by
  obtain ⟨i₀⟩ : Nonempty I := (U.nonempty_of_mem univ_mem).nonempty
  exact ⟨fun ⟨x⟩ ↦ Quotient.inductionOn x fun f ↦ ⟨f i₀⟩, fun ⟨m⟩ ↦ ⟨const U m⟩⟩

variable (M) in
/-- The ultrapower $M^{\mathcal{U}}$ is empty if and only if $M$ is empty. -/
@[simp]
lemma isEmpty_iff (U : Ultrafilter I) :
    IsEmpty (Ultrapower U M) ↔ IsEmpty M := by
  rw [← not_nonempty_iff, ← not_nonempty_iff, nonempty_iff]

/-- Realizing a first-order term $t \in L.\mathrm{Term}\,\alpha$ in the ultrapower $M^{\mathcal{U}}$
along `Ultrapower.const U` commutes with `Ultrapower.const U`. -/
@[simp]
lemma term_realize_const (U : Ultrafilter I) {α : Type*} (t : L.Term α) (v : α → M) :
    t.realize (const U ∘ v) = const U (t.realize v) :=
  Ultraproduct.term_realize_cast (u := U) (fun a _ ↦ v a) t

/-- For any bounded formula $\varphi \in L.\mathrm{BoundedFormula}\,\alpha\,n$, variable assignment
$v : \alpha \to M$, and tuple $xs : \mathrm{Fin}\,n \to M$, the ultrapower $M^{\mathcal{U}}$
realizes $\varphi$ along the diagonal map `Ultrapower.const U` if and only if $M$ realizes
$\varphi$ at $(v, xs)$. -/
@[simp]
theorem boundedFormula_realize_const (U : Ultrafilter I) {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    φ.Realize (const U ∘ v) (const U ∘ xs) ↔ φ.Realize v xs := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · have _ : IsEmpty (Ultrapower U M) := (isEmpty_iff M U).mpr hE
    induction φ with
    | falsum => rfl
    | equal t₁ _ => exact isEmptyElim (t₁.realize (Sum.elim v xs))
    | rel r ts =>
      simp only [BoundedFormula.Realize, ← Sum.comp_elim, term_realize_const]
      exact (relMap_quotient_mk' ((↑U : Filter I).productSetoid fun _ ↦ M) r
        fun i _ ↦ (ts i).realize (Sum.elim v xs)).trans eventually_const
    | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.Realize, ih₁ xs, ih₂ xs]
    | all _ _ => simp only [BoundedFormula.Realize, IsEmpty.forall_iff]
  · exact (Ultraproduct.boundedFormula_realize_cast (u := U) φ
      (fun a _ ↦ v a) (fun k _ ↦ xs k)).trans eventually_const

/-- For any formula $\varphi \in L.\mathrm{Formula}\,\alpha$ and variable assignment
$v : \alpha \to M$, the ultrapower $M^{\mathcal{U}}$ realizes $\varphi$ along `Ultrapower.const U`
if and only if $M$ realizes $\varphi$ at $v$. -/
@[simp]
theorem formula_realize_const (U : Ultrafilter I) {α : Type*} (φ : L.Formula α) (v : α → M) :
    φ.Realize (const U ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← boundedFormula_realize_const U φ v default,
    Unique.eq_default (const U ∘ default)]

/-- **Łoś Star-Set Bridge**: On a nonempty $L$-structure $M$, a tuple $xs : \mathrm{Fin}\,n \to
M^{\mathcal{U}}$ realizes a bounded formula $\varphi$ with parameters $v : \alpha \to M$ if and only
if its germ tuple belongs to the internal extension `U.starTupleSet` of the set of realizations of
$\varphi$ in $M^n$. -/
theorem boundedFormula_realize_iff_mem_starTupleSet [Nonempty M] (U : Ultrafilter I)
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M)
    (xs : Fin n → Ultrapower U M) :
    φ.Realize (const U ∘ v) xs ↔
      (fun k ↦ germEquiv M U (xs k)) ∈ U.starTupleSet {ys : Fin n → M | φ.Realize v ys} := by
  refine Quotient.induction_on_pi xs fun f ↦ ?_
  change φ.Realize (const U ∘ v) (fun k ↦ (f k : Ultrapower U M)) ↔
    (fun k ↦ germEquiv M U (f k : Ultrapower U M)) ∈ _
  simp only [germEquiv_coe, Ultrafilter.coe_mem_starTupleSet, Set.mem_ofPred_eq]
  exact Ultraproduct.boundedFormula_realize_cast φ (fun a _ ↦ v a) f

/-- In a saturated ultrapower $M^{\mathcal{U}}$ of a nonempty $L$-structure $M$, any family $\Phi$
of bounded formulas with parameters $v : \alpha \to M$ that is finitely satisfiable in $M$ is
simultaneously realized by a tuple $xs : \mathrm{Fin}\,n \to M^{\mathcal{U}}$. -/
theorem exists_realize_of_isSaturatedUltrapower [Nonempty M] {U : Ultrafilter I}
    (hU : U.IsSaturatedUltrapower M) {α : Type*} {n : ℕ}
    {Φ : Set (L.BoundedFormula α n)} {v : α → M}
    (hfin : ∀ s : Finset (L.BoundedFormula α n), (s : Set (L.BoundedFormula α n)) ⊆ Φ →
      ∃ ys : Fin n → M, ∀ φ ∈ s, φ.Realize v ys) :
    ∃ xs : Fin n → Ultrapower U M, ∀ φ ∈ Φ, φ.Realize (const U ∘ v) xs := by
  have hFIP : ∀ s : Finset Φ, (⋂ φ ∈ s, {ys : Fin n → M | φ.val.Realize v ys}).Nonempty :=
      fun s ↦ by
    obtain ⟨ys, hys⟩ := hfin (s.map ⟨Subtype.val, Subtype.val_injective⟩)
      (by rw [Finset.coe_map]; rintro _ ⟨φ, -, rfl⟩; exact φ.property)
    exact ⟨ys, Set.mem_iInter₂.mpr fun φ hφ ↦ hys φ.val (Finset.mem_map_of_mem _ hφ)⟩
  obtain ⟨g, hg⟩ := hU.iInter_starTupleSet_nonempty
    (A := fun φ : Φ ↦ {ys : Fin n → M | φ.val.Realize v ys}) hFIP
  refine ⟨fun k ↦ (germEquiv M U).symm (g k), fun φ hφ ↦ ?_⟩
  rw [boundedFormula_realize_iff_mem_starTupleSet]
  simpa using Set.mem_iInter.mp hg ⟨φ, hφ⟩

variable (L M) in
/-- The canonical diagonal map $d : M \to M^{\mathcal{U}}$ sending
$m \mapsto [i \mapsto m]_{\mathcal{U}}$ as an elementary $L$-embedding
$M \hookrightarrow_{\equiv} M^{\mathcal{U}}$. -/
def elementaryEmbedding (U : Ultrafilter I) :
    M ↪ₑ[L] Ultrapower U M where
  toFun := const U
  map_formula' _ φ x := formula_realize_const U φ x

variable (L M) in
/-- Applying `Ultrapower.elementaryEmbedding` evaluates to `Ultrapower.const`. -/
@[simp, grind =]
lemma elementaryEmbedding_apply (U : Ultrafilter I) (m : M) :
    elementaryEmbedding L M U m = const U m :=
  rfl

variable (L M) in
/-- Coercing `Ultrapower.elementaryEmbedding` to a function yields `Ultrapower.const`. -/
@[simp]
lemma coe_elementaryEmbedding (U : Ultrafilter I) :
    (elementaryEmbedding L M U : M → Ultrapower U M) = const U :=
  rfl

/-- For every sentence $\sigma \in L.\mathrm{Sentence}$, the ultrapower $M^{\mathcal{U}}$ models
$\sigma$ if and only if $M$ models $\sigma$. -/
@[simp]
theorem sentence_realize_iff (U : Ultrafilter I) (σ : L.Sentence) :
    Ultrapower U M ⊨ σ ↔ M ⊨ σ :=
  (elementaryEmbedding L M U).map_sentence σ |>.symm

/-- For every theory $T \subseteq L.\mathrm{Sentence}$, the ultrapower $M^{\mathcal{U}}$ models $T$
if and only if $M$ models $T$. -/
@[simp]
theorem theory_model_iff (U : Ultrafilter I) (T : L.Theory) :
    Ultrapower U M ⊨ T ↔ M ⊨ T :=
  (elementaryEmbedding L M U).theory_model_iff T |>.symm

variable (L M) in
/-- Every $L$-structure $M$ is elementarily equivalent to its ultrapower $M^{\mathcal{U}}$. -/
theorem elementarilyEquivalent (U : Ultrafilter I) :
    M ≅[L] Ultrapower U M :=
  (elementaryEmbedding L M U).elementarilyEquivalent

end Ultrapower

namespace Equiv

/-- Functorial lift of a first-order isomorphism $e : G \simeq_L H$ to a first-order isomorphism
$G^{\mathcal{U}} \simeq_L H^{\mathcal{U}}$ between ultrapowers along $\mathcal{U}$. -/
def ultrapowerEquiv (U : Ultrafilter I) (e : G ≃[L] H) :
    Ultrapower U G ≃[L] Ultrapower U H where
  toFun := Quotient.map' (fun f i ↦ e (f i)) fun _ _ h ↦ h.mono fun _ hi ↦ congrArg e hi
  invFun := Quotient.map' (fun f i ↦ e.symm (f i)) fun _ _ h ↦
    h.mono fun _ hi ↦ congrArg e.symm hi
  left_inv x := Quotient.inductionOn x fun f ↦ Quotient.sound' <|
    Eventually.of_forall fun i ↦ e.symm_apply_apply (f i)
  right_inv y := Quotient.inductionOn y fun f ↦ Quotient.sound' <|
    Eventually.of_forall fun i ↦ e.apply_symm_apply (f i)
  map_fun' {_} F xs := Quotient.induction_on_pi xs fun f ↦ by
    change Quotient.map' (fun g i ↦ e (g i)) _ (funMap F fun k ↦ (f k : Ultrapower U G)) =
      funMap F fun k ↦ (fun i ↦ e (f k i) : Ultrapower U H)
    rw [Ultraproduct.funMap_cast, Ultraproduct.funMap_cast]
    exact Quotient.sound' (Eventually.of_forall fun i ↦ e.map_fun F fun k ↦ f k i)
  map_rel' {_} R xs := Quotient.induction_on_pi xs fun f ↦
    (relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ H) R
      (fun k i ↦ e (f k i))).trans <|
      (eventually_congr (Eventually.of_forall fun i ↦ e.map_rel R fun k ↦ f k i)).trans
      (relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ G) R f).symm

/-- Evaluating `FirstOrder.Language.Equiv.ultrapowerEquiv` on a coerced representative $f : I \to G$
applies $e$ coordinatewise. -/
@[grind =]
lemma ultrapowerEquiv_coe (U : Ultrafilter I) (e : G ≃[L] H) (f : I → G) :
    e.ultrapowerEquiv U (f : Ultrapower U G) = (fun i ↦ e (f i) : Ultrapower U H) :=
  rfl

/-- Evaluating `FirstOrder.Language.Equiv.ultrapowerEquiv` on a constant element
`Ultrapower.const U g` yields `Ultrapower.const U (e g)`. -/
@[simp, grind =]
lemma ultrapowerEquiv_const (U : Ultrafilter I) (e : G ≃[L] H) (g : G) :
    e.ultrapowerEquiv U (Ultrapower.const U g) = Ultrapower.const U (e g) :=
  rfl

/-- The inverse of `e.ultrapowerEquiv U` is `e.symm.ultrapowerEquiv U`. -/
@[simp]
lemma ultrapowerEquiv_symm (U : Ultrafilter I) (e : G ≃[L] H) :
    (e.ultrapowerEquiv U).symm = e.symm.ultrapowerEquiv U :=
  rfl

variable (L G) in
/-- Lifting the identity first-order isomorphism `Equiv.refl L G` along $\mathcal{U}$ yields the
identity isomorphism `Equiv.refl L (Ultrapower U G)`. -/
@[simp]
lemma ultrapowerEquiv_refl (U : Ultrafilter I) :
    (Equiv.refl L G).ultrapowerEquiv U = Equiv.refl L (Ultrapower U G) := by
  ext x
  exact Quotient.inductionOn x fun _ ↦ rfl

/-- Lifting a composite of first-order isomorphisms `e₂.comp e₁` along $\mathcal{U}$ equals the
composite `(e₂.ultrapowerEquiv U).comp (e₁.ultrapowerEquiv U)`. -/
@[simp]
lemma ultrapowerEquiv_comp {K : Type*} [L.Structure K] (U : Ultrafilter I)
    (e₂ : H ≃[L] K) (e₁ : G ≃[L] H) :
    (e₂.comp e₁).ultrapowerEquiv U = (e₂.ultrapowerEquiv U).comp (e₁.ultrapowerEquiv U) := by
  ext x
  exact Quotient.inductionOn x fun _ ↦ rfl

end Equiv

namespace Ultrapower

/-- If the ultrapowers $G^{\mathcal{U}}$ and $H^{\mathcal{U}}$ of two $L$-structures $G$ and $H$
along an ultrafilter $\mathcal{U}$ are elementarily equivalent, then $G$ and $H$ are elementarily
equivalent ($G \equiv_L H$). -/
theorem elementarilyEquivalent_of_elementarilyEquivalent (U : Ultrafilter I)
    (h : Ultrapower U G ≅[L] Ultrapower U H) : G ≅[L] H :=
  ((elementarilyEquivalent L G U).trans h).trans (elementarilyEquivalent L H U).symm

/-- Two $L$-structures $G$ and $H$ have elementarily equivalent ultrapowers along an ultrafilter
$\mathcal{U}$ if and only if $G$ and $H$ are elementarily equivalent. -/
@[simp]
theorem elementarilyEquivalent_iff_elementarilyEquivalent (U : Ultrafilter I) :
    (Ultrapower U G ≅[L] Ultrapower U H) ↔ (G ≅[L] H) :=
  ⟨elementarilyEquivalent_of_elementarilyEquivalent U, fun h ↦
    ((elementarilyEquivalent L G U).symm.trans h).trans (elementarilyEquivalent L H U)⟩

/-- **Ultrapower Elementary Equivalence Bridge (Keisler–Shelah Converse Direction)**: If two
$L$-structures $G$ and $H$ have a first-order isomorphism
$G^{\mathcal{U}} \simeq_L H^{\mathcal{U}}$ between their ultrapowers over an ultrafilter
$\mathcal{U}$, then $G \equiv_L H$. -/
theorem elementarilyEquivalent_of_equiv (U : Ultrafilter I)
    (e : Ultrapower U G ≃[L] Ultrapower U H) : G ≅[L] H :=
  elementarilyEquivalent_of_elementarilyEquivalent U e.toElementaryEmbedding.elementarilyEquivalent

/-- Existential form of `elementarilyEquivalent_of_equiv`: if `Nonempty (Ultrapower U G ≃[L]
Ultrapower U H)`, then $G \equiv_L H$. -/
theorem elementarilyEquivalent_of_nonempty_equiv (U : Ultrafilter I)
    (h : Nonempty (Ultrapower U G ≃[L] Ultrapower U H)) : G ≅[L] H :=
  let ⟨e⟩ := h
  elementarilyEquivalent_of_equiv U e

end Ultrapower

end FirstOrder.Language

end UltrapowerElementaryEquivalenceBridge
