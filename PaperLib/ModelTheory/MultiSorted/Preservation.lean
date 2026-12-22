module

public import PaperLib.ModelTheory.MultiSorted.Basic

/-!
# Generated Substructures and Preservation of Formulas along Multi-Sorted Morphisms

This module develops morphism ranges, substructure preimages and Galois connections, canonical
range and top substructure isomorphisms, preservation of positive existential, positive,
quantifier-free, existential, and universal bounded formulas along multi-sorted homomorphisms
and strong embeddings, and the term-evaluation characterization of generated substructures
(allowing empty sort carriers unconditionally).

## Main declarations

- `FirstOrder.MSLanguage.Hom.range`, `FirstOrder.MSLanguage.Embedding.equivRange`,
  `FirstOrder.MSLanguage.Substructure.comap`, `FirstOrder.MSLanguage.Substructure.topEquiv`,
  `FirstOrder.MSLanguage.Substructure.carrier_closure_eq_range_term`: homomorphism ranges,
  range and top substructure isomorphisms, preimage substructures, and generated substructures
  as ranges of term evaluation.
- `FirstOrder.MSLanguage.Hom.realize_of_isPositiveExistential`,
  `FirstOrder.MSLanguage.Hom.realize_of_isPositive_of_surjective`,
  `FirstOrder.MSLanguage.Embedding.realize_of_isQF`,
  `FirstOrder.MSLanguage.Embedding.realize_of_isExistential`,
  `FirstOrder.MSLanguage.Embedding.realize_of_isUniversal`: formula preservation and reflection
  theorems along multi-sorted homomorphisms and strong embeddings.

## References

* Sean Cox, Jonathan Feigert, Mark Kamsma, Marcos Mazari-Armida, Jiří Rosický, *Cofibrant
  generation of pure monomorphisms in presheaf categories*, arXiv:2506.20278 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section MorphismPreservationAndSubstructures

/- Explicit universe variables parameterize symbol, sort, carrier, and variable universes. -/
universe u v w w₁ w₂ w₃ z₁

namespace FirstOrder

namespace MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}
  {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
  [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]

/-- Every sort carrier of the top substructure `⊤ : L.Substructure M` is `Set.univ`. -/
@[simp, grind =] lemma Substructure.top_carrier (s : S) :
    (⊤ : L.Substructure M).carrier s = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Substructure.le_closure (⊤ : ∀ r, Set (M r)) s trivial

/-- The sort-`s` carrier of `A.map f` is the image `f s '' A.carrier s`. -/
@[simp, grind =] lemma Substructure.map_carrier (f : M →[L] N) (A : L.Substructure M) (s : S) :
    (A.map f).carrier s = f s '' A.carrier s := rfl

namespace Hom

/-- Left identity law for homomorphism composition. -/
@[simp] lemma id_comp (f : M →[L] N) : (Hom.id L N).comp f = f := rfl

/-- Right identity law for homomorphism composition. -/
@[simp] lemma comp_id (f : M →[L] N) : f.comp (Hom.id L M) = f := rfl

/-- Associativity of homomorphism composition. -/
lemma comp_assoc {Q : S → Type*} [L.MSStructure Q] (h : P →[L] Q) (g : N →[L] P) (f : M →[L] N) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Set-theoretic sort-wise range of an `L`-homomorphism bundled as an `L.Substructure N`. -/
def range (f : M →[L] N) : L.Substructure N :=
  (⊤ : L.Substructure M).map f

/-- Definitional unfolding of `Hom.range`. -/
lemma range_def (f : M →[L] N) : f.range = (⊤ : L.Substructure M).map f := rfl

/-- The sort-`s` carrier of `f.range` is `Set.range (f s)`. -/
lemma range_carrier (f : M →[L] N) (s : S) : f.range.carrier s = Set.range (f s) := by
  simp [range_def]

/-- Membership in `f.range.carrier s` coincides with membership in `Set.range (f s)`. -/
@[simp, grind =] lemma mem_range {f : M →[L] N} {s : S} {y : N s} :
    y ∈ f.range.carrier s ↔ y ∈ Set.range (f s) := by
  simp [range_carrier]

private lemma realize_term_sum (f : M →[L] N) {α : S → Type z₁}
    (v : ∀ s, α s → M s) {Δ : List S} (ys : ∀ ⦃s⦄, BVar Δ s → M s) {s : S}
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) :
    t.realize (fun r ↦ Sum.elim (fun a ↦ f r (v r a)) (fun u ↦ f r (ys u))) =
      f s (t.realize (fun r ↦ Sum.elim (v r) (@ys r))) := by
  rw [← f.realize_term]
  congr 1
  funext r x
  cases x <;> rfl

private lemma realize_ex_map (f : ∀ s, M s → N s) {α : S → Type z₁} {Δ : List S} {s₀ : S}
    {θ : L.MSBoundedFormula α (s₀ :: Δ)} {v : ∀ s, α s → M s} {ys : ∀ ⦃s⦄, BVar Δ s → M s}
    (ih : ∀ (zs : ∀ ⦃s⦄, BVar (s₀ :: Δ) s → M s),
      θ.Realize v zs → θ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (zs u)))
    (h : (θ.ex s₀).Realize v ys) :
    (θ.ex s₀).Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (ys u)) := by
  rw [MSBoundedFormula.realize_ex] at h ⊢
  obtain ⟨a, ha⟩ := h
  refine ⟨f s₀ a, ?_⟩
  rw [← BVar.comp_cons (fun s x ↦ f s x) a ys]
  exact ih (BVar.cons a ys) ha

/-- Arbitrary `L`-homomorphisms preserve positive existential bounded formulas forward (including
in the presence of empty sort carriers). -/
theorem realize_of_isPositiveExistential (f : M →[L] N) {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (h : φ.Realize v xs) :
    φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) := by
  induction hφ with
  | bot => exact False.elim h
  | top => simp
  | equal t₁ t₂ =>
    simp only [MSBoundedFormula.realize_equal, f.realize_term_sum] at h ⊢
    exact congrArg (f _) h
  | rel R ts =>
    simp only [MSBoundedFormula.realize_rel, f.realize_term_sum] at h ⊢
    exact f.map_rel R _ h
  | inf _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_inf] at h ⊢
    exact ⟨ih₁ xs h.1, ih₂ xs h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ xs h₁)) (fun h₂ ↦ Or.inr (ih₂ xs h₂))
  | ex s₀ _ ih => exact realize_ex_map f ih h

/-- Sort-wise surjective `L`-homomorphisms preserve all positive bounded formulas forward. -/
theorem realize_of_isPositive_of_surjective (f : M →[L] N)
    (hf : ∀ s, Function.Surjective (f s)) {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositive)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (h : φ.Realize v xs) :
    φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) := by
  induction hφ with
  | bot => exact False.elim h
  | top => simp
  | equal t₁ t₂ =>
    simp only [MSBoundedFormula.realize_equal, f.realize_term_sum] at h ⊢
    exact congrArg (f _) h
  | rel R ts =>
    simp only [MSBoundedFormula.realize_rel, f.realize_term_sum] at h ⊢
    exact f.map_rel R _ h
  | inf _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_inf] at h ⊢
    exact ⟨ih₁ xs h.1, ih₂ xs h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ xs h₁)) (fun h₂ ↦ Or.inr (ih₂ xs h₂))
  | all s₀ _ ih =>
    rw [MSBoundedFormula.realize_all] at h ⊢
    intro b
    obtain ⟨a, rfl⟩ := hf s₀ b
    rw [← BVar.comp_cons (fun s x ↦ f s x) a xs]
    exact ih (BVar.cons a xs) (h a)
  | ex s₀ _ ih => exact realize_ex_map f ih h

end Hom

namespace Embedding

/-- Left identity law for embedding composition. -/
@[simp] lemma refl_comp (f : M ↪[L] N) : (Embedding.refl L N).comp f = f := rfl

/-- Right identity law for embedding composition. -/
@[simp] lemma comp_refl (f : M ↪[L] N) : f.comp (Embedding.refl L M) = f := rfl

/-- Associativity of embedding composition. -/
lemma comp_assoc {Q : S → Type*} [L.MSStructure Q] (h : P ↪[L] Q) (g : N ↪[L] P) (f : M ↪[L] N) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Canonical `L`-isomorphism from `M` onto the range substructure of an `L`-embedding `f`. -/
noncomputable def equivRange (f : M ↪[L] N) : M ≃[L] f.toHom.range.Carrier where
  toEquiv s := _root_.Equiv.ofBijective
    (fun x ↦ ⟨f s x, f.toHom.mem_range.mpr ⟨x, rfl⟩⟩)
    ⟨fun _ _ h ↦ f.injective s (Subtype.ext_iff.mp h),
      fun ⟨y, hy⟩ ↦ by obtain ⟨x, rfl⟩ := f.toHom.mem_range.mp hy; exact ⟨x, rfl⟩⟩
  map_fun' sym x := Subtype.ext (f.map_fun sym x)
  map_rel' r x := f.map_rel r x

/-- Underlying value of `f.equivRange s x` is `f s x`. -/
@[simp] lemma equivRange_apply (f : M ↪[L] N) (s : S) (x : M s) :
    (f.equivRange s x).val = f s x := rfl

/-- Applying `f` to `f.equivRange.symm s y` recovers `y.1`. -/
@[simp] lemma apply_equivRange_symm (f : M ↪[L] N) (s : S)
    (y : f.toHom.range.Carrier s) :
    f s (f.equivRange.symm s y) = y.val :=
  congrArg Subtype.val (f.equivRange.apply_symm_apply s y)

private lemma realize_term_sum (f : M ↪[L] N) {α : S → Type z₁}
    (v : ∀ s, α s → M s) {Δ : List S} (ys : ∀ ⦃s⦄, BVar Δ s → M s) {s : S}
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) :
    t.realize (fun r ↦ Sum.elim (fun a ↦ f r (v r a)) (fun u ↦ f r (ys u))) =
      f s (t.realize (fun r ↦ Sum.elim (v r) (@ys r))) :=
  f.toHom.realize_term_sum v ys t

/-- Multi-sorted `L`-embeddings preserve and reflect quantifier-free bounded formulas (allowing
empty sort carriers). -/
theorem realize_of_isQF (f : M ↪[L] N) {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsQF)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [f.realize_term_sum, (f.injective _).eq_iff]
  | rel R ts => simp [f.realize_term_sum, f.map_rel]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at hφ
    simp [ih₁ hφ.1, ih₂ hφ.2]
  | all _ _ => simp at hφ

/-- Multi-sorted `L`-embeddings preserve existential ($\exists_1$) bounded formulas forward. -/
theorem realize_of_isExistential (f : M ↪[L] N) {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsExistential)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (h : φ.Realize v xs) :
    φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) := by
  induction hφ with
  | of_isQF hq => exact (f.realize_of_isQF hq v xs).mpr h
  | bot => exact False.elim h
  | top => simp
  | inf _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_inf] at h ⊢
    exact ⟨ih₁ xs h.1, ih₂ xs h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ xs h₁)) (fun h₂ ↦ Or.inr (ih₂ xs h₂))
  | ex s₀ _ ih => exact Hom.realize_ex_map f ih h

/-- Multi-sorted `L`-embeddings reflect universal ($\forall_1$) bounded formulas backward. -/
theorem realize_of_isUniversal (f : M ↪[L] N) {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsUniversal)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (h : φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u))) :
    φ.Realize v xs := by
  induction hφ with
  | of_isQF hq => exact (f.realize_of_isQF hq v xs).mp h
  | bot => exact False.elim h
  | top => simp
  | inf _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_inf] at h ⊢
    exact ⟨ih₁ xs h.1, ih₂ xs h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ xs h₁)) (fun h₂ ↦ Or.inr (ih₂ xs h₂))
  | all s₀ _ ih =>
    rw [MSBoundedFormula.realize_all] at h ⊢
    intro a
    refine ih (BVar.cons a xs) ?_
    rw [BVar.comp_cons (fun s x ↦ f s x) a xs]
    exact h (f s₀ a)

end Embedding

namespace Substructure

/-- Preimage of a substructure along `f : M →[L] N`. -/
def comap (f : M →[L] N) (B : L.Substructure N) : L.Substructure M where
  carrier s := f s ⁻¹' B.carrier s
  fun_mem sym x hx := by
    rw [Set.mem_preimage, f.map_fun]
    exact B.fun_mem sym _ hx

/-- The sort-`s` carrier of `B.comap f` is the preimage `f s ⁻¹' B.carrier s`. -/
lemma comap_carrier (f : M →[L] N) (B : L.Substructure N) (s : S) :
    (B.comap f).carrier s = f s ⁻¹' B.carrier s := rfl

/-- Membership in `(B.comap f).carrier s` holds iff `f s x ∈ B.carrier s`. -/
@[simp, grind =] lemma mem_comap {f : M →[L] N} {B : L.Substructure N} {s : S} {x : M s} :
    x ∈ (B.comap f).carrier s ↔ f s x ∈ B.carrier s := Iff.rfl

/-- Galois connection between direct and inverse substructure images along a homomorphism. -/
theorem map_le_iff_le_comap {f : M →[L] N} {A : L.Substructure M} {B : L.Substructure N} :
    A.map f ≤ B ↔ A ≤ B.comap f := by
  simp only [Substructure.le_iff, Substructure.map_carrier, Substructure.comap_carrier,
    Set.image_subset_iff]

variable (L M) in
/-- Canonical `L`-isomorphism between `(⊤ : L.Substructure M).Carrier` and `M`. -/
def topEquiv : (⊤ : L.Substructure M).Carrier ≃[L] M where
  toEquiv s := ⟨Subtype.val, fun x ↦ ⟨x, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

/-- Evaluation of `topEquiv L M` projects a subtype element to its underlying value. -/
@[simp] lemma topEquiv_apply (s : S) (x : (⊤ : L.Substructure M).Carrier s) :
    topEquiv L M s x = x.val := rfl

/-- Underlying value of `(topEquiv L M).symm s x` is `x`. -/
@[simp] lemma topEquiv_symm_apply (s : S) (x : M s) :
    ((topEquiv L M).symm s x).val = x := rfl

/-- Explicit description of `(Substructure.closure L X).carrier s` as the range of `L`-terms in
variables from `X` (valid unconditionally, including empty sort carriers). -/
theorem carrier_closure_eq_range_term (X : ∀ s, Set (M s)) (s : S) :
    (Substructure.closure L X).carrier s =
      Set.range (MSTerm.realize (L := L) (fun r (a : ↥(X r)) ↦ a.val) (s := s)) := by
  let R : L.Substructure M :=
    { carrier := fun r ↦ Set.range (MSTerm.realize (L := L) (fun t (a : ↥(X t)) ↦ a.val) (s := r))
      fun_mem := fun sym x hx ↦ by
        choose ts hts using hx
        exact ⟨.func sym ts, by simp [hts]⟩ }
  refine Set.Subset.antisymm ?_ ?_
  · have hle : Substructure.closure L X ≤ R :=
      Substructure.closure_le.mpr fun r x hx ↦ ⟨.var ⟨x, hx⟩, rfl⟩
    exact hle s
  · rintro _ ⟨t, rfl⟩
    induction t with
    | var a => exact Substructure.le_closure X _ a.property
    | func sym ts ih => exact (Substructure.closure L X).fun_mem sym _ ih

end Substructure

end MSLanguage

end FirstOrder

end MorphismPreservationAndSubstructures
