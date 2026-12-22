module

public import PaperLib.Algebra.Universal.InfinitaryAlgebra.Free
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Operation Support, Essential Rank, Induced Algebraic Operations, and Słomiński's Bound

Felscher's coordinate support filter `opSupport f` and minimal cardinal `essentialRank f` for
arbitrary infinitary operations `f : (K → F) → F`, invariance under arity and carrier bijections,
term-induced operations `Term.evalOp A t` and Felscher's surjective homomorphism onto the
subalgebra `algebraicOps Δ X A` of `X`-ary algebraic operations, syntactic variable sets
`Term.vars`, Słomiński's cardinal bound `slominskiBound Δ` and the variety rank `varietyRank Δ` of
`AlgCat.{u} Δ`, and exact support and essential rank computations for fundamental operation terms on
free algebras.

## Main declarations

- `PaperLib.UniversalAlgebra.opSupport`, `PaperLib.UniversalAlgebra.mem_opSupport_iff`,
  `PaperLib.UniversalAlgebra.mem_opSupport_iff_restrict`,
  `PaperLib.UniversalAlgebra.opSupport_nonempty`, `PaperLib.UniversalAlgebra.opSupport_mono`,
  `PaperLib.UniversalAlgebra.opSupport_proj`.
- `PaperLib.UniversalAlgebra.essentialRank`,
  `PaperLib.UniversalAlgebra.exists_mem_opSupport_card_eq_essentialRank`,
  `PaperLib.UniversalAlgebra.essentialRank_le_of_mem_opSupport`,
  `PaperLib.UniversalAlgebra.essentialRank_le_card`,
  `PaperLib.UniversalAlgebra.le_essentialRank_iff`,
  `PaperLib.UniversalAlgebra.essentialRank_eq_of_least`,
  `PaperLib.UniversalAlgebra.mem_opSupport_conj_iff`,
  `PaperLib.UniversalAlgebra.essentialRank_conj`,
  `PaperLib.UniversalAlgebra.opSupport_conj_carrier`,
  `PaperLib.UniversalAlgebra.essentialRank_conj_carrier`.
- `PaperLib.UniversalAlgebra.Term.evalOp`, `PaperLib.UniversalAlgebra.Term.evalOpHom`,
  `PaperLib.UniversalAlgebra.algebraicOps`,
  `PaperLib.UniversalAlgebra.algebraicOps_eq_range_evalOpHom`,
  `PaperLib.UniversalAlgebra.Term.toAlgebraicOpsHom`,
  `PaperLib.UniversalAlgebra.Term.toAlgebraicOpsHom_surjective`.
- `PaperLib.UniversalAlgebra.Term.opSupport_evalOp_app_var`,
  `PaperLib.UniversalAlgebra.Term.essentialRank_evalOp_app_var`.
- `PaperLib.UniversalAlgebra.Term.vars`,
  `PaperLib.UniversalAlgebra.Term.vars_mem_opSupport_evalOp`,
  `PaperLib.UniversalAlgebra.Term.essentialRank_evalOp_le_card_vars`,
  `PaperLib.UniversalAlgebra.slominskiBound`,
  `PaperLib.UniversalAlgebra.Term.card_vars_le_slominskiBound`,
  `PaperLib.UniversalAlgebra.essentialRank_evalOp_le_slominskiBound`,
  `PaperLib.UniversalAlgebra.algebraicOpEssentialRanks`, `PaperLib.UniversalAlgebra.varietyRank`,
  `PaperLib.UniversalAlgebra.essentialRank_evalOp_le_varietyRank`,
  `PaperLib.UniversalAlgebra.varietyRank_le_slominskiBound`,
  `PaperLib.UniversalAlgebra.one_le_varietyRank`,
  `PaperLib.UniversalAlgebra.card_arity_le_varietyRank`,
  `PaperLib.UniversalAlgebra.varietyRank_eq_of_equiv`.
- `PaperLib.UniversalAlgebra.varietyRank_empty`, `PaperLib.UniversalAlgebra.varietyRank_pointed`,
  `PaperLib.UniversalAlgebra.varietyRank_unary`,
  `PaperLib.UniversalAlgebra.essentialRank_magma_nat_op`,
  `PaperLib.UniversalAlgebra.varietyRank_magma`,
  `PaperLib.UniversalAlgebra.essentialRank_countableInfinitary_setNat_op`,
  `PaperLib.UniversalAlgebra.varietyRank_countableInfinitary`.

## References

* Walter D. Neumann, *Non-isomorphism of categories of algebras*, arXiv:1808.06242 (2018)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.UniversalAlgebra

open CategoryTheory Cardinal

/-! ### Felscher's Operation Support and Essential Rank -/

section OpSupport
universe u₁ u₂ v₁ v₂

/-- Felscher's support filter of a `K`-ary operation `f : (K → F) → F`, consisting of all
coordinate subsets `A : Set K` such that `f α` is determined by the restriction of `α` to `A`. -/
@[expose] def opSupport {K : Type u₁} {F : Type u₂} (f : (K → F) → F) : Set (Set K) :=
  { A : Set K | ∀ α β : K → F, (∀ k ∈ A, α k = β k) → f α = f β }

/-- Definitional unfolding of `opSupport`. -/
theorem opSupport_def {K : Type u₁} {F : Type u₂} (f : (K → F) → F) :
    opSupport f = { A : Set K | ∀ α β : K → F, (∀ k ∈ A, α k = β k) → f α = f β } := rfl

@[grind =] theorem mem_opSupport_iff {K : Type u₁} {F : Type u₂} {f : (K → F) → F}
    {A : Set K} : A ∈ opSupport f ↔ ∀ α β : K → F, (∀ k ∈ A, α k = β k) → f α = f β := Iff.rfl

/-- Characterization of `opSupport` in terms of `Set.EqOn`. -/
theorem mem_opSupport_iff_eqOn {K : Type u₁} {F : Type u₂} {f : (K → F) → F} {A : Set K} :
    A ∈ opSupport f ↔ ∀ α β : K → F, Set.EqOn α β A → f α = f β := Iff.rfl

/-- Characterization of `opSupport` via equality of domain restrictions `A.domRestrict α`. -/
theorem mem_opSupport_iff_restrict {K : Type u₁} {F : Type u₂} {f : (K → F) → F} {A : Set K} :
    A ∈ opSupport f ↔ ∀ α β : K → F, A.domRestrict α = A.domRestrict β → f α = f β := by
  simp only [mem_opSupport_iff, funext_iff, Subtype.forall, Set.domRestrict_apply]

/-- If `A ∈ opSupport f` and `α, β` agree on `A`, then `f α = f β`. -/
theorem apply_eq_of_mem_opSupport {K : Type u₁} {F : Type u₂} {f : (K → F) → F} {A : Set K}
    (hA : A ∈ opSupport f) {α β : K → F} (h : ∀ k ∈ A, α k = β k) : f α = f β := hA α β h

/-- The full arity set `Set.univ` belongs to `opSupport f` for every `f : (K → F) → F`. -/
@[grind .] theorem univ_mem_opSupport {K : Type u₁} {F : Type u₂} (f : (K → F) → F) :
    Set.univ ∈ opSupport f := fun _ _ h ↦ congrArg f (funext fun k ↦ h k (Set.mem_univ k))

/-- `opSupport f` is nonempty for every `K`-ary operation `f : (K → F) → F`. -/
theorem opSupport_nonempty {K : Type u₁} {F : Type u₂} (f : (K → F) → F) :
    (opSupport f).Nonempty := ⟨Set.univ, univ_mem_opSupport f⟩

/-- Upward closure of `opSupport f`: any superset of a supporting set is again a supporting set. -/
theorem opSupport_mono {K : Type u₁} {F : Type u₂} {f : (K → F) → F} {A B : Set K}
    (hAB : A ⊆ B) (hA : A ∈ opSupport f) : B ∈ opSupport f :=
  fun α β h ↦ hA α β fun k hk ↦ h k (hAB hk)

/-- The empty set belongs to `opSupport f` if and only if `f` is constant. -/
theorem empty_mem_opSupport_iff {K : Type u₁} {F : Type u₂} {f : (K → F) → F} :
    ∅ ∈ opSupport f ↔ ∀ α β : K → F, f α = f β :=
  ⟨fun h α β ↦ h α β fun _ hk ↦ hk.elim, fun h α β _ ↦ h α β⟩

/-- On a subsingleton carrier `F`, the empty set belongs to `opSupport f`. -/
theorem empty_mem_opSupport_of_subsingleton {K : Type u₁} {F : Type u₂} [Subsingleton F]
    (f : (K → F) → F) : ∅ ∈ opSupport f := fun _ _ _ ↦ Subsingleton.elim _ _

/-- On a subsingleton carrier `F`, every subset of `K` belongs to `opSupport f`. -/
theorem opSupport_eq_univ_of_subsingleton {K : Type u₁} {F : Type u₂} [Subsingleton F]
    (f : (K → F) → F) : opSupport f = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- On an empty arity type `K`, the empty set belongs to `opSupport f`. -/
theorem empty_mem_opSupport_of_isEmpty {K : Type u₁} {F : Type u₂} [IsEmpty K]
    (f : (K → F) → F) : ∅ ∈ opSupport f := fun _ _ _ ↦ congrArg f (funext isEmptyElim)

@[simp] theorem opSupport_const {K : Type u₁} {F : Type u₂} (c : F) :
    opSupport (fun _ : K → F ↦ c) = Set.univ := Set.eq_univ_of_forall fun _ _ _ _ ↦ rfl

/-- On a nontrivial carrier `F`, the support filter of the `k₀`-th coordinate projection consists
precisely of the subsets containing `k₀`. -/
theorem opSupport_proj {K : Type u₁} {F : Type u₂} [Nontrivial F] (k₀ : K) :
    opSupport (fun α : K → F ↦ α k₀) = { A : Set K | {k₀} ⊆ A } := by
  ext A
  simp only [mem_opSupport_iff, Set.mem_ofPred_eq, Set.singleton_subset_iff]
  refine ⟨fun h ↦ ?_, fun hk₀ α β h ↦ h k₀ hk₀⟩
  by_contra hk₀
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne F
  have heq : a = (if k₀ = k₀ then b else a) :=
    h (fun _ ↦ a) (fun k ↦ if k = k₀ then b else a) fun k hk ↦
      (ite_eq_right (ne_of_mem_of_not_mem hk hk₀)).symm
  simp only [↓reduceIte] at heq; exact hab heq

/-- Essential rank of a `K`-ary operation `f : (K → F) → F`, defined as the minimum cardinal `#↥A`
among all supporting sets `A ∈ opSupport f`. -/
@[expose] noncomputable def essentialRank {K : Type u₁} {F : Type u₂} (f : (K → F) → F) :
    Cardinal.{u₁} :=
  sInf ((fun A : Set K ↦ #↥A) '' opSupport f)

/-- Definitional unfolding of `essentialRank`. -/
theorem essentialRank_def {K : Type u₁} {F : Type u₂} (f : (K → F) → F) :
    essentialRank f = sInf ((fun A : Set K ↦ #↥A) '' opSupport f) := rfl

/-- Because `opSupport f` is nonempty and cardinals are well-ordered, `essentialRank f` is always
attained as `#↥A` for some `A ∈ opSupport f`. -/
theorem exists_mem_opSupport_card_eq_essentialRank {K : Type u₁} {F : Type u₂}
    (f : (K → F) → F) : ∃ A ∈ opSupport f, #↥A = essentialRank f :=
  (Set.mem_image _ _ _).mp (csInf_mem ((opSupport_nonempty f).image (fun A : Set K ↦ #↥A)))

/-- Every supporting set `A ∈ opSupport f` has cardinality at least `essentialRank f`. -/
theorem essentialRank_le_of_mem_opSupport {K : Type u₁} {F : Type u₂} {f : (K → F) → F}
    {A : Set K} (hA : A ∈ opSupport f) : essentialRank f ≤ #↥A := csInf_le' ⟨A, hA, rfl⟩

/-- The essential rank of a `K`-ary operation is bounded above by `#K`. -/
theorem essentialRank_le_card {K : Type u₁} {F : Type u₂} (f : (K → F) → F) :
    essentialRank f ≤ #K :=
  (essentialRank_le_of_mem_opSupport (univ_mem_opSupport f)).trans_eq Cardinal.mk_univ

/-- Greatest-lower-bound characterization of `essentialRank f`: `κ ≤ essentialRank f` iff `κ ≤ #↥A`
for every `A ∈ opSupport f`. -/
theorem le_essentialRank_iff {K : Type u₁} {F : Type u₂} {f : (K → F) → F} {κ : Cardinal.{u₁}} :
    κ ≤ essentialRank f ↔ ∀ A ∈ opSupport f, κ ≤ #↥A :=
  ⟨fun h _ hA ↦ h.trans (essentialRank_le_of_mem_opSupport hA),
   fun h ↦ le_csInf ((opSupport_nonempty f).image _) (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)⟩

/-- Upper-bound characterization of `essentialRank f`: `essentialRank f ≤ κ` iff some supporting
set `A ∈ opSupport f` satisfies `#↥A ≤ κ`. -/
theorem essentialRank_le_iff {K : Type u₁} {F : Type u₂} {f : (K → F) → F} {κ : Cardinal.{u₁}} :
    essentialRank f ≤ κ ↔ ∃ A ∈ opSupport f, #↥A ≤ κ :=
  ⟨fun h ↦ let ⟨A, hA, hc⟩ := exists_mem_opSupport_card_eq_essentialRank f; ⟨A, hA, hc.le.trans h⟩,
   fun ⟨_, hA, hle⟩ ↦ (essentialRank_le_of_mem_opSupport hA).trans hle⟩

/-- `essentialRank f = 0` if and only if `∅ ∈ opSupport f` (equivalently, `f` is constant). -/
theorem essentialRank_eq_zero_iff {K : Type u₁} {F : Type u₂} {f : (K → F) → F} :
    essentialRank f = 0 ↔ ∅ ∈ opSupport f := by
  refine ⟨fun h ↦ ?_, fun h ↦ nonpos_iff_eq_zero.mp ?_⟩
  · obtain ⟨A, hA, hcard⟩ := exists_mem_opSupport_card_eq_essentialRank f
    rw [h, Cardinal.mk_eq_zero_iff, Set.isEmpty_coe_sort] at hcard; exact hcard ▸ hA
  · exact (essentialRank_le_of_mem_opSupport h).trans_eq (by simp)

/-- On a subsingleton carrier `F`, every `K`-ary operation has essential rank `0`. -/
theorem essentialRank_eq_zero_of_subsingleton {K : Type u₁} {F : Type u₂} [Subsingleton F]
    (f : (K → F) → F) : essentialRank f = 0 :=
  essentialRank_eq_zero_iff.mpr (empty_mem_opSupport_of_subsingleton f)

/-- On an empty arity type `K`, every `K`-ary operation has essential rank `0`. -/
theorem essentialRank_eq_zero_of_isEmpty {K : Type u₁} {F : Type u₂} [IsEmpty K]
    (f : (K → F) → F) : essentialRank f = 0 :=
  essentialRank_eq_zero_iff.mpr (empty_mem_opSupport_of_isEmpty f)

@[simp] theorem essentialRank_const {K : Type u₁} {F : Type u₂} (c : F) :
    essentialRank (fun _ : K → F ↦ c) = 0 := essentialRank_eq_zero_iff.mpr (by simp)

/-- If `A₀ ∈ opSupport f` has minimum cardinality among all elements of `opSupport f`, then
`essentialRank f = #↥A₀`. -/
theorem essentialRank_eq_of_least {K : Type u₁} {F : Type u₂} {f : (K → F) → F} {A₀ : Set K}
    (hmem : A₀ ∈ opSupport f) (hmin : ∀ A ∈ opSupport f, #↥A₀ ≤ #↥A) :
    essentialRank f = #↥A₀ :=
  le_antisymm (essentialRank_le_of_mem_opSupport hmem) (le_essentialRank_iff.mpr hmin)

/-- Whenever `opSupport f` is the principal filter `{ A : Set K | S₀ ⊆ A }`, one has
`essentialRank f = #↥S₀`. -/
theorem essentialRank_eq_of_opSupport_eq_ici {K : Type u₁} {F : Type u₂} {f : (K → F) → F}
    {S₀ : Set K} (h : opSupport f = { A : Set K | S₀ ⊆ A }) : essentialRank f = #↥S₀ := by
  refine essentialRank_eq_of_least ?_ fun A hA ↦ ?_
  · rw [h]; exact Set.Subset.rfl
  · rw [h] at hA; exact Cardinal.mk_le_of_injective (Set.inclusion_injective hA)

/-- On a nontrivial carrier `F`, every coordinate projection `(fun α : K → F ↦ α k₀)` has essential
rank `1`. -/
theorem essentialRank_proj {K : Type u₁} {F : Type u₂} [Nontrivial F] (k₀ : K) :
    essentialRank (fun α : K → F ↦ α k₀) = 1 := by
  rw [essentialRank_eq_of_opSupport_eq_ici (opSupport_proj k₀)]; simp

/-- Transport of `opSupport` under simultaneous arity bijection `eK : K₁ ≃ K₂` and carrier bijection
`eF : F₁ ≃ F₂`: `A₂` supports the conjugate operation iff `eK ⁻¹' A₂` supports `f₁`. -/
theorem mem_opSupport_conj_iff {K₁ : Type u₁} {K₂ : Type u₂} {F₁ : Type v₁} {F₂ : Type v₂}
    (eK : K₁ ≃ K₂) (eF : F₁ ≃ F₂) (f₁ : (K₁ → F₁) → F₁) {A₂ : Set K₂} :
    A₂ ∈ opSupport (fun α ↦ eF (f₁ (fun k₁ ↦ eF.symm (α (eK k₁))))) ↔
      eK ⁻¹' A₂ ∈ opSupport f₁ := by
  simp only [mem_opSupport_iff, Set.mem_preimage]
  refine ⟨fun h α₁ β₁ hαβ ↦ ?_, fun h α₂ β₂ hαβ ↦ congrArg eF (h _ _ fun k₁ hk₁ ↦
    congrArg eF.symm (hαβ (eK k₁) hk₁))⟩
  have heq := h (fun k₂ ↦ eF (α₁ (eK.symm k₂))) (fun k₂ ↦ eF (β₁ (eK.symm k₂))) fun k₂ hk₂ ↦ by
    have hk₁ : eK.symm k₂ ∈ eK ⁻¹' A₂ := by simpa only [Set.mem_preimage, eK.apply_symm_apply]
    exact congrArg eF (hαβ (eK.symm k₂) hk₁)
  simpa only [eK.symm_apply_apply, eF.symm_apply_apply, eF.injective.eq_iff] using heq

private lemma lift_essentialRank_le_conj.{w₁, w₂, w₃, w₄}
    {L₁ : Type w₁} {L₂ : Type w₂} {G₁ : Type w₃} {G₂ : Type w₄}
    (dK : L₁ ≃ L₂) (dF : G₁ ≃ G₂) (g : (L₁ → G₁) → G₁) :
    Cardinal.lift.{w₂} (essentialRank g) ≤
      Cardinal.lift.{w₁} (essentialRank (fun α ↦ dF (g (fun k₁ ↦ dF.symm (α (dK k₁)))))) := by
  obtain ⟨A₂, hA₂, hcard⟩ := exists_mem_opSupport_card_eq_essentialRank
    (fun α ↦ dF (g (fun k₁ ↦ dF.symm (α (dK k₁)))))
  have hA₁ : dK ⁻¹' A₂ ∈ opSupport g := (mem_opSupport_conj_iff dK dF g).mp hA₂
  have hequiv : ↥(dK ⁻¹' A₂) ≃ ↥A₂ :=
    { toFun := fun x ↦ ⟨dK x.val, x.property⟩
      invFun := fun y ↦ ⟨dK.symm y.val, by simp only [Set.mem_preimage, dK.apply_symm_apply,
          y.property]⟩
      left_inv := fun x ↦ Subtype.ext (dK.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (dK.apply_symm_apply y.val) }
  calc Cardinal.lift.{w₂} (essentialRank g)
    _ ≤ Cardinal.lift.{w₂} #↥(dK ⁻¹' A₂) :=
        Cardinal.lift_le.mpr (essentialRank_le_of_mem_opSupport hA₁)
    _ = Cardinal.lift.{w₁} #↥A₂ := Cardinal.lift_mk_eq'.mpr ⟨hequiv⟩
    _ = _ := congrArg Cardinal.lift hcard

/-- Universe-polymorphic invariance of `essentialRank` under arity bijection `eK : K₁ ≃ K₂` and
carrier bijection `eF : F₁ ≃ F₂`. -/
theorem lift_essentialRank_conj {K₁ : Type u₁} {K₂ : Type u₂} {F₁ : Type v₁} {F₂ : Type v₂}
    (eK : K₁ ≃ K₂) (eF : F₁ ≃ F₂) (f₁ : (K₁ → F₁) → F₁) :
    Cardinal.lift.{u₁}
        (essentialRank (fun α ↦ eF (f₁ (fun k₁ ↦ eF.symm (α (eK k₁)))))) =
      Cardinal.lift.{u₂} (essentialRank f₁) := by
  let f₂ : (K₂ → F₂) → F₂ := fun α ↦ eF (f₁ (fun k₁ ↦ eF.symm (α (eK k₁))))
  refine le_antisymm ?_ (lift_essentialRank_le_conj eK eF f₁)
  have hf₁ : (fun α ↦ eF.symm (f₂ (fun k₂ ↦ eF.symm.symm (α (eK.symm k₂))))) = f₁ := by
    ext α; simp only [f₂, Equiv.symm_symm, eK.symm_apply_apply, eF.symm_apply_apply]
  exact (lift_essentialRank_le_conj eK.symm eF.symm f₂).trans_eq
    (congrArg (Cardinal.lift.{u₂} ∘ essentialRank) hf₁)

/-- Same-universe invariance of `essentialRank` under arity bijection `eK : K₁ ≃ K₂` and carrier
bijection `eF : F₁ ≃ F₂`. -/
theorem essentialRank_conj {K₁ K₂ : Type u₁} {F₁ : Type v₁} {F₂ : Type v₂}
    (eK : K₁ ≃ K₂) (eF : F₁ ≃ F₂) (f₁ : (K₁ → F₁) → F₁) :
    essentialRank (fun α ↦ eF (f₁ (fun k₁ ↦ eF.symm (α (eK k₁))))) = essentialRank f₁ := by
  simpa only [Cardinal.lift_id] using lift_essentialRank_conj eK eF f₁

/-- Conjugating a `K`-ary operation along a carrier bijection `eF : F₁ ≃ F₂` leaves `opSupport`
strictly unchanged. -/
theorem opSupport_conj_carrier {K : Type u₁} {F₁ : Type v₁} {F₂ : Type v₂}
    (eF : F₁ ≃ F₂) (f₁ : (K → F₁) → F₁) :
    opSupport (fun α ↦ eF (f₁ (fun k ↦ eF.symm (α k)))) = opSupport f₁ := by
  ext A; exact mem_opSupport_conj_iff (Equiv.refl K) eF f₁

/-- Conjugating a `K`-ary operation along a carrier bijection `eF : F₁ ≃ F₂` preserves
`essentialRank`. -/
theorem essentialRank_conj_carrier {K : Type u₁} {F₁ : Type v₁} {F₂ : Type v₂}
    (eF : F₁ ≃ F₂) (f₁ : (K → F₁) → F₁) :
    essentialRank (fun α ↦ eF (f₁ (fun k ↦ eF.symm (α k)))) = essentialRank f₁ :=
  essentialRank_conj (Equiv.refl K) eF f₁

end OpSupport

/-! ### Induced Algebraic Operations and Felscher's Surjection Theorem -/

section AlgebraicOps
universe u v w₁ w₂ w₃

namespace Term

/-- Induced `X`-ary operation `(X → A) → A` of a syntactic term `t : Term Δ X` on a `Δ`-algebra `A`,
evaluating `t` along variable assignments `α : X → A`. -/
@[expose] def evalOp {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂) [InfinitaryAlgebra Δ A]
    (t : Term Δ X) : (X → A) → A := fun α ↦ evalHom (Δ := Δ) α t

/-- Definitional unfolding of `Term.evalOp`. -/
theorem evalOp_def {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂) [InfinitaryAlgebra Δ A]
    (t : Term Δ X) : evalOp A t = fun α ↦ evalHom (Δ := Δ) α t := rfl

@[simp, grind =] theorem evalOp_apply {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂)
    [InfinitaryAlgebra Δ A] (t : Term Δ X) (α : X → A) :
    evalOp A t α = evalHom (Δ := Δ) α t := rfl

@[simp, grind =] theorem evalOp_var {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂)
    [InfinitaryAlgebra Δ A] (x : X) : evalOp (Δ := Δ) A (Term.var x) = fun α ↦ α x := rfl

@[simp, grind =] theorem evalOp_app {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂)
    [InfinitaryAlgebra Δ A] (i : Δ.Idx) (γ : Δ.Arity i → Term Δ X) :
    evalOp A (Term.app i γ) = InfinitaryAlgebra.op i (evalOp A ∘ γ) := rfl

/-- Evaluation homomorphism `Term Δ X → ((X → A) → A)` sending each term `t` to its induced
`X`-ary operation `Term.evalOp A t` inside the double-power `Δ`-algebra `(X → A) → A`. -/
@[expose] def evalOpHom (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] :
    AlgHom Δ (Term Δ X) ((X → A) → A) := evalHom (fun x α ↦ α x)

/-- Definitional unfolding of `Term.evalOpHom`. -/
theorem evalOpHom_def (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] : evalOpHom Δ X A = evalHom (fun x α ↦ α x) := rfl

@[simp, grind =] theorem evalOpHom_apply (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] (t : Term Δ X) : evalOpHom Δ X A t = evalOp A t := by
  induction t with
  | var _ => rfl
  | app i _ ih =>
    rw [evalOpHom_def, evalHom_app, evalOp_app]; exact congrArg (InfinitaryAlgebra.op i) (funext ih)

/-- Any `Δ`-algebra equivalence `e : AlgEquiv Δ A B` conjugates `Term.evalOp A t` into
`Term.evalOp B t`. -/
theorem evalOp_algEquiv {Δ : OpSignature.{u, v}} {X : Type w₁} {A : Type w₂} {B : Type w₃}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] (e : AlgEquiv Δ A B) (t : Term Δ X) :
    evalOp B t = fun α ↦ e (evalOp A t (fun x ↦ e.symm (α x))) := by
  ext α
  change evalHom (Δ := Δ) α t = e.toAlgHom (evalHom (Δ := Δ) (e.symm.toAlgHom ∘ α) t)
  rw [← AlgHom.comp_apply, comp_evalHom]
  exact congrArg (fun v ↦ evalHom (Δ := Δ) v t) (funext fun x ↦ (e.apply_symm_apply (α x)).symm)

/-- Isomorphic `Δ`-algebras induce identical support filters for every term `t : Term Δ X`. -/
theorem opSupport_evalOp_of_algEquiv {Δ : OpSignature.{u, v}} {X : Type w₁} {A : Type w₂}
    {B : Type w₃} [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]
    (e : AlgEquiv Δ A B) (t : Term Δ X) : opSupport (evalOp B t) = opSupport (evalOp A t) := by
  rw [evalOp_algEquiv e t]; exact opSupport_conj_carrier e.toEquiv (evalOp A t)

/-- Isomorphic `Δ`-algebras induce identical essential ranks for every term `t : Term Δ X`. -/
theorem essentialRank_evalOp_of_algEquiv {Δ : OpSignature.{u, v}} {X : Type w₁} {A : Type w₂}
    {B : Type w₃} [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]
    (e : AlgEquiv Δ A B) (t : Term Δ X) :
    essentialRank (evalOp B t) = essentialRank (evalOp A t) := by
  rw [evalOp_algEquiv e t]; exact essentialRank_conj_carrier e.toEquiv (evalOp A t)

end Term

/-- Subalgebra `H^X(A)` of the pointwise function `Δ`-algebra `(X → A) → A` generated by all
coordinate projections `x ↦ (fun α ↦ α x)`, whose elements are the `X`-ary algebraic operations on
`A`. -/
@[expose] def algebraicOps (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] :
    Subalgebra Δ ((X → A) → A) :=
  Subalgebra.closure (Set.range (fun (x : X) (α : X → A) ↦ α x))

/-- Definitional unfolding of `algebraicOps`. -/
theorem algebraicOps_def (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] :
    algebraicOps Δ X A = Subalgebra.closure (Set.range (fun (x : X) (α : X → A) ↦ α x)) := rfl

/-- Every coordinate projection `(fun α : X → A ↦ α x)` is an `X`-ary algebraic operation on `A`. -/
theorem proj_mem_algebraicOps (Δ : OpSignature.{u, v}) {X : Type w₁} (A : Type w₂)
    [InfinitaryAlgebra Δ A] (x : X) : (fun α : X → A ↦ α x) ∈ algebraicOps Δ X A :=
  Subalgebra.subset_closure _ ⟨x, rfl⟩

/-- For every term `t : Term Δ X`, `Term.evalOp A t` lies in `algebraicOps Δ X A`. -/
theorem Term.evalOp_mem_algebraicOps {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂)
    [InfinitaryAlgebra Δ A] (t : Term Δ X) : Term.evalOp A t ∈ algebraicOps Δ X A := by
  induction t with
  | var x => exact proj_mem_algebraicOps Δ A x
  | app _ _ ih => exact (algebraicOps Δ X A).op_mem ih

/-- The subalgebra `algebraicOps Δ X A` coincides with the homomorphic image of `Term.evalOpHom`. -/
theorem algebraicOps_eq_range_evalOpHom (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] : algebraicOps Δ X A = (Term.evalOpHom Δ X A).range := by
  refine le_antisymm ?_ ?_
  · rw [algebraicOps_def, Subalgebra.closure_le]; rintro _ ⟨x, rfl⟩; exact ⟨Term.var x, rfl⟩
  · rintro _ ⟨t, rfl⟩; rw [Term.evalOpHom_apply]; exact Term.evalOp_mem_algebraicOps A t

/-- An operation `g : (X → A) → A` belongs to `algebraicOps Δ X A` iff `g = Term.evalOp A t` for
some syntactic term `t : Term Δ X`. -/
@[grind =] theorem mem_algebraicOps_iff {Δ : OpSignature.{u, v}} {X : Type w₁} {A : Type w₂}
    [InfinitaryAlgebra Δ A] {g : (X → A) → A} :
    g ∈ algebraicOps Δ X A ↔ ∃ t : Term Δ X, Term.evalOp A t = g := by
  rw [algebraicOps_eq_range_evalOpHom, AlgHom.mem_range]; simp only [Term.evalOpHom_apply]

namespace Term

/-- Canonical `Δ`-algebra homomorphism `Term Δ X → algebraicOps Δ X A` sending each syntactic term
`t` to its induced `X`-ary algebraic operation on `A`. -/
@[expose] def toAlgebraicOpsHom (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] : AlgHom Δ (Term Δ X) (algebraicOps Δ X A) where
  toFun t := ⟨evalOp A t, evalOp_mem_algebraicOps A t⟩
  map_op' _ _ := rfl

/-- Definitional unfolding of `Term.toAlgebraicOpsHom`. -/
theorem toAlgebraicOpsHom_def (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] : toAlgebraicOpsHom Δ X A =
      ⟨fun t ↦ ⟨evalOp A t, evalOp_mem_algebraicOps A t⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem coe_toAlgebraicOpsHom_apply (Δ : OpSignature.{u, v}) (X : Type w₁)
    (A : Type w₂) [InfinitaryAlgebra Δ A] (t : Term Δ X) :
    (toAlgebraicOpsHom Δ X A t : (X → A) → A) = evalOp A t := rfl

@[simp] theorem subtypeHom_comp_toAlgebraicOpsHom (Δ : OpSignature.{u, v}) (X : Type w₁)
    (A : Type w₂) [InfinitaryAlgebra Δ A] :
    (algebraicOps Δ X A).subtypeHom.comp (toAlgebraicOpsHom Δ X A) = evalOpHom Δ X A := by
  ext t; simp only [AlgHom.comp_apply, Subalgebra.subtypeHom_apply, coe_toAlgebraicOpsHom_apply,
    evalOpHom_apply]

/-- **Felscher's Surjection Theorem**: the evaluation homomorphism `Term.toAlgebraicOpsHom Δ X A`
from the free term algebra `Term Δ X` onto `algebraicOps Δ X A` is surjective. -/
theorem toAlgebraicOpsHom_surjective (Δ : OpSignature.{u, v}) (X : Type w₁) (A : Type w₂)
    [InfinitaryAlgebra Δ A] : Function.Surjective (toAlgebraicOpsHom Δ X A) := by
  rintro ⟨g, hg⟩; obtain ⟨t, ht⟩ := mem_algebraicOps_iff.mp hg; exact ⟨t, Subtype.ext ht⟩

end Term

/-- In `AlgCat.{w} Δ`, `Term.toAlgebraicOpsHom Δ X A` is a categorical epimorphism from
`FreeAlg Δ X` onto `AlgCat.of (algebraicOps Δ X A)`. -/
theorem AlgCat.epi_ofHom_toAlgebraicOpsHom.{w} (Δ : OpSignature.{w, w}) (X : Type w)
    (A : AlgCat.{w} Δ) : Epi (AlgCat.ofHom (Term.toAlgebraicOpsHom Δ X A)) :=
  (AlgCat.epi_iff_surjective _).mpr (Term.toAlgebraicOpsHom_surjective Δ X A)

end AlgebraicOps

/-! ### Exact Support and Essential Rank of Fundamental Operation Terms -/

section FundamentalOpSupport
universe u v w

namespace Term

/-- For any symbol `i : Δ.Idx` and any map `u : Δ.Arity i → X`, the induced `X`-ary operation on
`Term Δ X` of the fundamental composite term `Term.app i (Term.var ∘ u)` has support filter
consisting precisely of the subsets containing `Set.range u`. -/
theorem opSupport_evalOp_app_var {Δ : OpSignature.{u, v}} {X : Type w} (i : Δ.Idx)
    (u : Δ.Arity i → X) :
    opSupport (evalOp (Term Δ X) (Term.app i (Term.var ∘ u))) =
      { S : Set X | Set.range u ⊆ S } := by
  ext S
  simp only [mem_opSupport_iff, evalOp_apply, evalHom_app, Function.comp_def, evalHom_var,
    op_eq_app, Set.mem_ofPred_eq]
  refine ⟨fun hS ↦ ?_,
    fun hS α β hαβ ↦ congrArg (Term.app i) (funext fun k ↦ hαβ (u k) (hS ⟨k, rfl⟩))⟩
  rintro _ ⟨k₀, rfl⟩; by_contra hk₀; classical
  let w₁ : Term Δ X := Term.var (u k₀)
  let w₂ : Term Δ X := Term.app i (fun k ↦ Term.var (u k))
  have hw : w₁ ≠ w₂ := var_ne_app (u k₀) i _
  let γ₁ : X → Term Δ X := fun _ ↦ w₁
  let γ₂ : X → Term Δ X := fun x ↦ if x = u k₀ then w₂ else w₁
  have heq : Term.app i (fun k ↦ γ₁ (u k)) = Term.app i (fun k ↦ γ₂ (u k)) :=
    hS γ₁ γ₂ fun x hx ↦ (ite_eq_right (ne_of_mem_of_not_mem hx hk₀)).symm
  have hfun := congrFun (app_injective_right heq) k₀
  simp only [γ₁, γ₂, ↓reduceIte] at hfun; exact hw hfun

/-- For any symbol `i : Δ.Idx` and any map `u : Δ.Arity i → X`, the essential rank of
`Term.evalOp (Term Δ X) (Term.app i (Term.var ∘ u))` equals `#↥(Set.range u)`. -/
theorem essentialRank_evalOp_app_var_eq_card_range {Δ : OpSignature.{u, v}} {X : Type w}
    (i : Δ.Idx) (u : Δ.Arity i → X) :
    essentialRank (evalOp (Term Δ X) (Term.app i (Term.var ∘ u))) = #↥(Set.range u) :=
  essentialRank_eq_of_opSupport_eq_ici (opSupport_evalOp_app_var i u)

/-- Universe-polymorphic form: whenever `u : Δ.Arity i → X` is injective, the lifted essential rank
of `Term.evalOp (Term Δ X) (Term.app i (Term.var ∘ u))` equals the lifted arity `#(Δ.Arity i)`. -/
theorem lift_essentialRank_evalOp_app_var {Δ : OpSignature.{u, v}} {X : Type w} {i : Δ.Idx}
    {u : Δ.Arity i → X} (hu : Function.Injective u) :
    Cardinal.lift.{v} (essentialRank (evalOp (Term Δ X) (Term.app i (Term.var ∘ u)))) =
      Cardinal.lift.{w} #(Δ.Arity i) := by
  rw [essentialRank_evalOp_app_var_eq_card_range, Cardinal.mk_range_eq_of_injective hu]

/-- When `X : Type v` shares the arity universe of `Δ : OpSignature.{u, v}` and
`u : Δ.Arity i → X` is injective, the induced operation of `Term.app i (Term.var ∘ u)` on
`Term Δ X` has essential rank `#(Δ.Arity i)`. -/
theorem essentialRank_evalOp_app_var {Δ : OpSignature.{u, v}} {X : Type v} {i : Δ.Idx}
    {u : Δ.Arity i → X} (hu : Function.Injective u) :
    essentialRank (evalOp (Term Δ X) (Term.app i (Term.var ∘ u))) = #(Δ.Arity i) := by
  rw [essentialRank_evalOp_app_var_eq_card_range, Cardinal.mk_range_eq u hu]

end Term

end FundamentalOpSupport

/-! ### Syntactic Variables, Słomiński's Cardinal Bound, and Variety Rank -/

section SyntacticVars
universe u v w w₁ w₂

namespace Term

/-- Set of syntactic variables occurring at the leaves of `t : Term Δ X`. -/
@[expose] def vars {Δ : OpSignature.{u, v}} {X : Type w} : Term Δ X → Set X
  | .var x => {x}
  | .app _ α => ⋃ k, vars (α k)

@[simp, grind =] theorem vars_var {Δ : OpSignature.{u, v}} {X : Type w} (x : X) :
    (Term.var (Δ := Δ) x).vars = {x} := rfl

@[simp, grind =] theorem vars_app {Δ : OpSignature.{u, v}} {X : Type w} (i : Δ.Idx)
    (α : Δ.Arity i → Term Δ X) : (Term.app i α).vars = ⋃ k, (α k).vars := rfl

@[simp, grind =] theorem vars_map {Δ : OpSignature.{u, v}} {X : Type w₁} {Y : Type w₂} (f : X → Y)
    (t : Term Δ X) : (t.map f).vars = f '' t.vars := by
  induction t with
  | var x => simp only [map_var, vars_var, Set.image_singleton]
  | app _ _ ih => simp only [map_app, Function.comp_def, vars_app, Set.image_iUnion, ih]

/-- Two valuations `α, β : X → A` agreeing on `t.vars` evaluate `t` to the same element in `A`. -/
theorem evalHom_eq_of_eqOn_vars {Δ : OpSignature.{u, v}} {X : Type w₁} {A : Type w₂}
    [InfinitaryAlgebra Δ A] {α β : X → A} {t : Term Δ X}
    (h : ∀ x ∈ t.vars, α x = β x) : evalHom α t = evalHom β t := by
  induction t with
  | var x => exact h x (Set.mem_singleton x)
  | app i _ ih =>
    simp only [evalHom_app, Function.comp_def]
    exact congrArg (InfinitaryAlgebra.op i)
      (funext fun k ↦ ih k fun x hx ↦ h x (Set.mem_iUnion.mpr ⟨k, hx⟩))

/-- The syntactic variable set `t.vars` belongs to `opSupport (Term.evalOp A t)` for every
`Δ`-algebra `A`. -/
theorem vars_mem_opSupport_evalOp {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂)
    [InfinitaryAlgebra Δ A] (t : Term Δ X) : t.vars ∈ opSupport (evalOp A t) :=
  fun _ _ h ↦ evalHom_eq_of_eqOn_vars h

/-- The essential rank of `Term.evalOp A t` is bounded above by `#↥t.vars`. -/
theorem essentialRank_evalOp_le_card_vars {Δ : OpSignature.{u, v}} {X : Type w₁} (A : Type w₂)
    [InfinitaryAlgebra Δ A] (t : Term Δ X) : essentialRank (evalOp A t) ≤ #↥t.vars :=
  essentialRank_le_of_mem_opSupport (vars_mem_opSupport_evalOp A t)

end Term

end SyntacticVars

section SlominskiAndVarietyRank
universe u

/-- For any signature `Δ : OpSignature.{u, u}`, the family of arity cardinals `#(Δ.Arity i)` is
bounded above in `Cardinal.{u}`. -/
theorem bddAbove_range_card_arity (Δ : OpSignature.{u, u}) :
    BddAbove (Set.range (fun i : Δ.Idx ↦ #(Δ.Arity i))) := Cardinal.bddAbove_of_small

/-- Słomiński's cardinal bound `κ(Δ) = max(ℵ₀, ⨆ i, #(Δ.Arity i))` for `Δ : OpSignature.{u, u}`. -/
@[expose] noncomputable def slominskiBound (Δ : OpSignature.{u, u}) : Cardinal.{u} :=
  max ℵ₀ (⨆ i : Δ.Idx, #(Δ.Arity i))

/-- Definitional unfolding of `slominskiBound`. -/
theorem slominskiBound_def (Δ : OpSignature.{u, u}) :
    slominskiBound Δ = max ℵ₀ (⨆ i : Δ.Idx, #(Δ.Arity i)) := rfl

/-- `slominskiBound Δ` is always infinite (`ℵ₀ ≤ slominskiBound Δ`). -/
theorem aleph0_le_slominskiBound (Δ : OpSignature.{u, u}) : ℵ₀ ≤ slominskiBound Δ := le_max_left _ _

/-- Every operation arity `#(Δ.Arity i)` is bounded above by `slominskiBound Δ`. -/
theorem card_arity_le_slominskiBound (Δ : OpSignature.{u, u}) (i : Δ.Idx) :
    #(Δ.Arity i) ≤ slominskiBound Δ :=
  (le_ciSup (bddAbove_range_card_arity Δ) i).trans (le_max_right _ _)

@[simp] theorem slominskiBound_mul_self (Δ : OpSignature.{u, u}) :
    slominskiBound Δ * slominskiBound Δ = slominskiBound Δ :=
  Cardinal.mul_eq_self (aleph0_le_slominskiBound Δ)

/-- Equivalent operational signatures have equal Słomiński bounds. -/
theorem slominskiBound_eq_of_equiv {Δ₁ Δ₂ : OpSignature.{u, u}} (h : Δ₁.Equiv Δ₂) :
    slominskiBound Δ₁ = slominskiBound Δ₂ := by
  obtain ⟨φ, hφ⟩ := h
  have hrange : Set.range (fun i : Δ₁.Idx ↦ #(Δ₁.Arity i)) =
      Set.range (fun j : Δ₂.Idx ↦ #(Δ₂.Arity j)) := by
    ext κ; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨φ i, (hφ i).symm.trans hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨φ.symm j, (hφ (φ.symm j)).trans (by simpa using hj)⟩⟩
  simp only [slominskiBound_def, iSup, hrange]

/-- **Słomiński's Cardinal Bound**: every syntactic term `t : Term Δ X` contains at most
`slominskiBound Δ` variables. -/
theorem Term.card_vars_le_slominskiBound {Δ : OpSignature.{u, u}} {X : Type u}
    (t : Term Δ X) : #↥t.vars ≤ slominskiBound Δ := by
  induction t with
  | var x =>
    simp only [Term.vars_var, Cardinal.mk_singleton]
    exact Cardinal.one_le_aleph0.trans (aleph0_le_slominskiBound Δ)
  | app i α ih =>
    rw [Term.vars_app]
    exact (Cardinal.mk_iUnion_le (fun k ↦ (α k).vars)).trans
      ((mul_le_mul' (card_arity_le_slominskiBound Δ i) (ciSup_le' ih)).trans_eq
        (slominskiBound_mul_self Δ))

/-- Every induced operation `Term.evalOp A t` on `A : AlgCat.{u} Δ` has essential rank at most
`slominskiBound Δ`. -/
theorem essentialRank_evalOp_le_slominskiBound {Δ : OpSignature.{u, u}} {X : Type u}
    (A : AlgCat.{u} Δ) (t : Term Δ X) :
    essentialRank (Term.evalOp A t) ≤ slominskiBound Δ :=
  (t.essentialRank_evalOp_le_card_vars A).trans t.card_vars_le_slominskiBound

/-- Every algebraic operation `g ∈ algebraicOps Δ X A` on `A : AlgCat.{u} Δ` has essential rank at
most `slominskiBound Δ`. -/
theorem essentialRank_le_slominskiBound_of_mem_algebraicOps {Δ : OpSignature.{u, u}} {X : Type u}
    {A : AlgCat.{u} Δ} {g : (X → A) → A} (hg : g ∈ algebraicOps Δ X A) :
    essentialRank g ≤ slominskiBound Δ := by
  obtain ⟨t, rfl⟩ := mem_algebraicOps_iff.mp hg; exact essentialRank_evalOp_le_slominskiBound A t

/-- Set of essential ranks of all algebraic operations `Term.evalOp A t` as `X : Type u`,
`A : AlgCat.{u} Δ`, and `t : Term Δ X` range over universe `u`. -/
@[expose] def algebraicOpEssentialRanks (Δ : OpSignature.{u, u}) : Set Cardinal.{u} :=
  { κ : Cardinal.{u} | ∃ (X : Type u) (A : AlgCat.{u} Δ) (t : Term Δ X),
      κ = essentialRank (Term.evalOp A t) }

/-- Definitional unfolding of `algebraicOpEssentialRanks`. -/
theorem algebraicOpEssentialRanks_def (Δ : OpSignature.{u, u}) :
    algebraicOpEssentialRanks Δ =
      { κ : Cardinal.{u} | ∃ (X : Type u) (A : AlgCat.{u} Δ) (t : Term Δ X),
          κ = essentialRank (Term.evalOp A t) } := rfl

@[grind =] theorem mem_algebraicOpEssentialRanks_iff {Δ : OpSignature.{u, u}}
    {κ : Cardinal.{u}} : κ ∈ algebraicOpEssentialRanks Δ ↔
      ∃ (X : Type u) (A : AlgCat.{u} Δ) (t : Term Δ X), κ = essentialRank (Term.evalOp A t) :=
  Iff.rfl

/-- Characterization of `algebraicOpEssentialRanks Δ` directly via `algebraicOps Δ X A`. -/
theorem algebraicOpEssentialRanks_eq_setOf_mem_algebraicOps (Δ : OpSignature.{u, u}) :
    algebraicOpEssentialRanks Δ =
      { κ : Cardinal.{u} | ∃ (X : Type u) (A : AlgCat.{u} Δ),
          ∃ g ∈ algebraicOps Δ X A, κ = essentialRank g } := by
  ext κ; simp only [mem_algebraicOpEssentialRanks_iff, mem_algebraicOps_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨X, A, t, hκ⟩ ↦ ⟨X, A, Term.evalOp A t, ⟨t, rfl⟩, hκ⟩,
    fun ⟨X, A, _, ⟨t, rfl⟩, hκ⟩ ↦ ⟨X, A, t, hκ⟩⟩

/-- `algebraicOpEssentialRanks Δ` is nonempty for every operational signature `Δ`. -/
theorem algebraicOpEssentialRanks_nonempty (Δ : OpSignature.{u, u}) :
    (algebraicOpEssentialRanks Δ).Nonempty :=
  ⟨essentialRank (Term.evalOp (AlgCat.punitObj.{u} Δ) (Term.var PUnit.unit)),
    PUnit.{u + 1}, AlgCat.punitObj.{u} Δ, Term.var PUnit.unit, rfl⟩

/-- `algebraicOpEssentialRanks Δ` is bounded above by `slominskiBound Δ`. -/
theorem bddAbove_algebraicOpEssentialRanks (Δ : OpSignature.{u, u}) :
    BddAbove (algebraicOpEssentialRanks Δ) :=
  ⟨slominskiBound Δ, by rintro _ ⟨X, A, t, rfl⟩; exact essentialRank_evalOp_le_slominskiBound A t⟩

/-- Variety rank `δ(Δ)` of the full category `AlgCat.{u} Δ` of `Δ`-algebras, defined as the
supremum of essential ranks of all algebraic operations across `AlgCat.{u} Δ`. -/
@[expose] noncomputable def varietyRank (Δ : OpSignature.{u, u}) : Cardinal.{u} :=
  sSup (algebraicOpEssentialRanks Δ)

/-- Definitional unfolding of `varietyRank`. -/
theorem varietyRank_def (Δ : OpSignature.{u, u}) :
    varietyRank Δ = sSup (algebraicOpEssentialRanks Δ) := rfl

/-- Every induced operation `Term.evalOp A t` on `A : AlgCat.{u} Δ` has essential rank at most
`varietyRank Δ`. -/
theorem essentialRank_evalOp_le_varietyRank {Δ : OpSignature.{u, u}} {X : Type u}
    (A : AlgCat.{u} Δ) (t : Term Δ X) : essentialRank (Term.evalOp A t) ≤ varietyRank Δ :=
  le_csSup (bddAbove_algebraicOpEssentialRanks Δ) ⟨X, A, t, rfl⟩

/-- Every algebraic operation `g ∈ algebraicOps Δ X A` on `A : AlgCat.{u} Δ` has essential rank at
most `varietyRank Δ`. -/
theorem essentialRank_le_varietyRank_of_mem_algebraicOps {Δ : OpSignature.{u, u}} {X : Type u}
    {A : AlgCat.{u} Δ} {g : (X → A) → A} (hg : g ∈ algebraicOps Δ X A) :
    essentialRank g ≤ varietyRank Δ := by
  obtain ⟨t, rfl⟩ := mem_algebraicOps_iff.mp hg; exact essentialRank_evalOp_le_varietyRank A t

/-- Least-upper-bound characterization of `varietyRank Δ`. -/
theorem varietyRank_le_iff {Δ : OpSignature.{u, u}} {κ : Cardinal.{u}} :
    varietyRank Δ ≤ κ ↔
      ∀ (X : Type u) (A : AlgCat.{u} Δ) (t : Term Δ X), essentialRank (Term.evalOp A t) ≤ κ := by
  rw [varietyRank_def, csSup_le_iff (bddAbove_algebraicOpEssentialRanks Δ)
    (algebraicOpEssentialRanks_nonempty Δ)]
  exact ⟨fun h X A t ↦ h _ ⟨X, A, t, rfl⟩, fun h _ ⟨X, A, t, hκ⟩ ↦ hκ ▸ h X A t⟩

/-- `varietyRank Δ` is bounded above by `slominskiBound Δ`. -/
theorem varietyRank_le_slominskiBound (Δ : OpSignature.{u, u}) :
    varietyRank Δ ≤ slominskiBound Δ :=
  varietyRank_le_iff.mpr fun _ A t ↦ essentialRank_evalOp_le_slominskiBound A t

/-- Every operational signature `Δ` satisfies `1 ≤ varietyRank Δ`, witnessed by the unary
coordinate projection on a two-element constant `Δ`-algebra. -/
theorem one_le_varietyRank (Δ : OpSignature.{u, u}) : 1 ≤ varietyRank Δ := by
  let inst : InfinitaryAlgebra Δ (ULift.{u} Bool) := ⟨fun _ _ ↦ ULift.up false⟩
  let A : AlgCat.{u} Δ := @AlgCat.of _ (ULift.{u} Bool) inst
  have hnt : Nontrivial A :=
    ⟨ULift.up true, ULift.up false, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩
  have herank : essentialRank (Term.evalOp A (Term.var (Δ := Δ) PUnit.unit)) = 1 := by
    rw [Term.evalOp_var]; exact essentialRank_proj PUnit.unit
  exact herank ▸ essentialRank_evalOp_le_varietyRank A (Term.var (Δ := Δ) PUnit.unit)

/-- Every operation arity `#(Δ.Arity i)` is bounded above by `varietyRank Δ`, witnessed by the
fundamental operation term `Term.app i Term.var` on `FreeAlg Δ (Δ.Arity i)`. -/
theorem card_arity_le_varietyRank (Δ : OpSignature.{u, u}) (i : Δ.Idx) :
    #(Δ.Arity i) ≤ varietyRank Δ := by
  rw [← Term.essentialRank_evalOp_app_var (Δ := Δ) (i := i) Function.injective_id]
  exact essentialRank_evalOp_le_varietyRank (FreeAlg Δ (Δ.Arity i)) (Term.app i Term.var)

private lemma op_cast_eq {I : Type u} (P : I → Type u) {B : Type u}
    (op₁ : ∀ i : I, (P i → B) → B) {a b : I} (h : a = b) (β : P b → B) :
    op₁ a (fun x : P a ↦ β (cast (congrArg P h) x)) = op₁ b β := by subst h; rfl

private def translateTerm {D₁ D₂ : OpSignature.{u, u}} {X : Type u} (φ : D₁.Idx ≃ D₂.Idx)
    (ψ : ∀ i : D₁.Idx, D₂.Arity (φ i) → D₁.Arity i) : Term D₁ X → Term D₂ X
  | .var x => .var x
  | .app i γ => .app (φ i) fun l ↦ translateTerm φ ψ (γ (ψ i l))

/-- Equivalent operational signatures have equal variety ranks `varietyRank Δ₁ = varietyRank Δ₂`. -/
theorem varietyRank_eq_of_equiv {Δ₁ Δ₂ : OpSignature.{u, u}} (h : Δ₁.Equiv Δ₂) :
    varietyRank Δ₁ = varietyRank Δ₂ := by
  have hle : ∀ {D₁ D₂ : OpSignature.{u, u}}, D₁.Equiv D₂ → varietyRank D₁ ≤ varietyRank D₂ := by
    intro D₁ D₂ ⟨φ, hφ⟩
    have hcard : ∀ j : D₂.Idx, #(D₁.Arity (φ.symm j)) = #(D₂.Arity j) := fun j ↦ by
      simpa only [φ.apply_symm_apply] using hφ (φ.symm j)
    let χ : ∀ j : D₂.Idx, D₁.Arity (φ.symm j) ≃ D₂.Arity j :=
      fun j ↦ (Cardinal.eq.mp (hcard j)).some
    refine varietyRank_le_iff.mpr fun X A t ↦ ?_
    let inst₂ : InfinitaryAlgebra D₂ A.carrier :=
      { op := fun j β ↦ @InfinitaryAlgebra.op D₁ A.carrier A.str (φ.symm j) (β ∘ χ j) }
    let B : AlgCat.{u} D₂ := @AlgCat.of _ A.carrier inst₂
    let ψ : ∀ i : D₁.Idx, D₂.Arity (φ i) → D₁.Arity i :=
      fun i l ↦ cast (congrArg D₁.Arity (φ.symm_apply_apply i)) ((χ (φ i)).symm l)
    have htr : ∀ s : Term D₁ X, Term.evalOp B (translateTerm φ ψ s) = Term.evalOp A s := by
      intro s; induction s with
      | var _ => rfl
      | app i γ ih =>
        ext α
        change @InfinitaryAlgebra.op D₁ A.carrier A.str (φ.symm (φ i))
          (fun x ↦ Term.evalOp B (translateTerm φ ψ (γ (cast
            (congrArg D₁.Arity (φ.symm_apply_apply i))
            ((χ (φ i)).symm (χ (φ i) x))))) α) =
          @InfinitaryAlgebra.op D₁ A.carrier A.str i (fun k ↦ Term.evalOp A (γ k) α)
        simp only [Equiv.symm_apply_apply, ih]
        exact op_cast_eq D₁.Arity (@InfinitaryAlgebra.op D₁ A.carrier A.str)
          (φ.symm_apply_apply i) (fun k ↦ Term.evalOp A (γ k) α)
    rw [← htr t]; exact essentialRank_evalOp_le_varietyRank B (translateTerm φ ψ t)
  exact le_antisymm (hle h) (hle h.symm)

end SlominskiAndVarietyRank

/-! ### Concrete Benchmarks and Sharpness Witnesses -/

section Benchmarks
universe u

/-- For the empty signature `OpSignature.empty`, Słomiński's bound equals `ℵ₀`. -/
@[simp] theorem slominskiBound_empty : slominskiBound OpSignature.empty.{u, u} = ℵ₀ := by
  rw [slominskiBound_def, max_eq_left_iff]; exact ciSup_le' fun i ↦ PEmpty.elim i

/-- For the empty signature `OpSignature.empty`, the variety rank equals `1`. -/
@[simp] theorem varietyRank_empty : varietyRank OpSignature.empty.{u, u} = 1 := by
  refine le_antisymm (varietyRank_le_iff.mpr fun _ A t ↦ ?_) (one_le_varietyRank _)
  cases t with
  | var x =>
    exact (Term.essentialRank_evalOp_le_card_vars A (.var x)).trans_eq (Cardinal.mk_singleton x)
  | app i _ => exact PEmpty.elim i

/-- For `OpSignature.pointed` (one nullary constant), the variety rank equals `1`. -/
@[simp] theorem varietyRank_pointed : varietyRank OpSignature.pointed.{u, u} = 1 := by
  refine le_antisymm (varietyRank_le_iff.mpr fun _ A t ↦ ?_) (one_le_varietyRank _)
  refine (t.essentialRank_evalOp_le_card_vars A).trans ?_
  cases t with
  | var x => exact (Cardinal.mk_singleton x).le
  | app i _ =>
    have : IsEmpty (OpSignature.pointed.{u, u}.Arity i) := PEmpty.instIsEmpty
    rw [Term.vars_app, Set.iUnion_of_empty]; simp only [Cardinal.mk_eq_zero, zero_le]

/-- For the unary signature `OpSignature.unary`, Słomiński's bound equals `ℵ₀`. -/
@[simp] theorem slominskiBound_unary : slominskiBound OpSignature.unary.{u, u} = ℵ₀ := by
  rw [slominskiBound_def, max_eq_left_iff]; refine ciSup_le' fun _ ↦ ?_
  change #(PUnit.{u + 1}) ≤ ℵ₀; rw [Cardinal.mk_punit]; exact Cardinal.one_le_aleph0

/-- Every syntactic term over `OpSignature.unary` has a singleton variable set. -/
theorem Term.exists_vars_eq_singleton_unary {X : Type u} (t : Term OpSignature.unary.{u, u} X) :
    ∃ x : X, t.vars = {x} := by
  induction t with
  | var x => exact ⟨x, rfl⟩
  | app i α ih =>
    obtain ⟨x, hx⟩ := ih (PUnit.unit : OpSignature.unary.{u, u}.Arity i)
    refine ⟨x, ?_⟩; rw [Term.vars_app]; ext y; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨⟨⟩, hy⟩ ↦ hx ▸ hy, fun hy ↦ ⟨PUnit.unit, hx.symm ▸ hy⟩⟩

/-- For `OpSignature.unary`, the variety rank equals `1` (strictly below `slominskiBound = ℵ₀`). -/
@[simp] theorem varietyRank_unary : varietyRank OpSignature.unary.{u, u} = 1 := by
  refine le_antisymm (varietyRank_le_iff.mpr fun _ A t ↦ ?_) (one_le_varietyRank _)
  obtain ⟨x, hx⟩ := Term.exists_vars_eq_singleton_unary t
  exact (t.essentialRank_evalOp_le_card_vars A).trans_eq (hx ▸ Cardinal.mk_singleton x)

/-- Sharpness of `varietyRank_le_slominskiBound`: for `OpSignature.unary`, `varietyRank` is
strictly smaller than `slominskiBound`. -/
theorem varietyRank_unary_lt_slominskiBound :
    varietyRank OpSignature.unary.{u, u} < slominskiBound OpSignature.unary.{u, u} := by
  rw [varietyRank_unary, slominskiBound_unary]; exact Cardinal.one_lt_aleph0

/-- For the binary magma signature `OpSignature.magma.{0}`, Słomiński's bound equals `ℵ₀`. -/
@[simp] theorem slominskiBound_magma : slominskiBound OpSignature.magma.{0} = ℵ₀ := by
  rw [slominskiBound_def, max_eq_left_iff]; refine ciSup_le' fun _ ↦ ?_
  change #Bool ≤ ℵ₀; rw [Cardinal.mk_bool]; exact Cardinal.ofNat_le_aleph0

/-- On `(ℕ, +)`, the fundamental binary operation of `OpSignature.magma.{0}` has essential rank `2`.
-/
theorem essentialRank_magma_nat_op (i : OpSignature.magma.{0}.Idx) :
    essentialRank (InfinitaryAlgebra.op (A := ℕ) i) = 2 := by
  have hsupp : opSupport (InfinitaryAlgebra.op (A := ℕ) i) =
      { S : Set (OpSignature.magma.{0}.Arity i) | Set.univ ⊆ S } := by
    ext S; simp only [mem_opSupport_iff, magma_nat_op, Set.mem_ofPred_eq, Set.univ_subset_iff]
    refine ⟨fun h ↦ Set.eq_univ_of_forall fun b₀ ↦ ?_,
      fun hS α β h ↦ by rw [hS] at h; rw [h false trivial, h true trivial]⟩
    by_contra hb₀
    rcases (b₀ : Bool) with _ | _
    · have heq := h (fun _ ↦ 0) (fun b : Bool ↦ Bool.rec 1 0 b) fun b hb ↦ by
        rcases (b : Bool) with _ | _; exacts [(hb₀ hb).elim, rfl]
      exact absurd heq (by decide)
    · have heq := h (fun _ ↦ 0) (fun b : Bool ↦ Bool.rec 0 1 b) fun b hb ↦ by
        rcases (b : Bool) with _ | _; exacts [rfl, (hb₀ hb).elim]
      exact absurd heq (by decide)
  rw [essentialRank_eq_of_opSupport_eq_ici hsupp, Cardinal.mk_univ]; exact Cardinal.mk_bool

/-- Every individual algebraic operation over `OpSignature.magma.{0}` has finite essential rank
strictly below `ℵ₀`. -/
theorem essentialRank_evalOp_magma_lt_aleph0 {X : Type} (A : AlgCat.{0} OpSignature.magma.{0})
    (t : Term OpSignature.magma.{0} X) : essentialRank (Term.evalOp A t) < ℵ₀ := by
  have hlt : #↥t.vars < ℵ₀ := by
    induction t with
    | var x => rw [Term.vars_var, Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0
    | app _ α ih =>
      have hunion : (⋃ k, (α k).vars) = (α false).vars ∪ (α true).vars := by
        ext y; simp only [Set.mem_iUnion, Set.mem_union]
        exact ⟨fun ⟨b, hb⟩ ↦ by cases (b : Bool); exacts [Or.inl hb, Or.inr hb],
          fun h ↦ h.elim (⟨false, ·⟩) (⟨true, ·⟩)⟩
      rw [Term.vars_app, hunion]
      exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_aleph0 (ih false) (ih true))
  exact (t.essentialRank_evalOp_le_card_vars A).trans_lt hlt

private def magmaBin (t₁ t₂ : Term OpSignature.magma.{0} ℕ) : Term OpSignature.magma.{0} ℕ :=
  .app (PUnit.unit : OpSignature.magma.{0}.Idx)
    fun b : OpSignature.magma.{0}.Arity (PUnit.unit : OpSignature.magma.{0}.Idx) ↦ Bool.rec t₁ t₂ b

private def magmaPrefixTerm : ℕ → Term OpSignature.magma.{0} ℕ
  | 0 => .var 0
  | m + 1 => magmaBin (magmaPrefixTerm m) (.var (m + 1))

private lemma magmaPrefixTerm_eval_zero :
    ∀ m : ℕ, Term.evalHom (Δ := OpSignature.magma.{0}) (fun _ : ℕ ↦ (0 : ℕ))
      (magmaPrefixTerm m) = 0
  | 0 => rfl
  | m + 1 => by
    change Term.evalHom (Δ := OpSignature.magma.{0}) (fun _ ↦ 0) (magmaPrefixTerm m) + 0 = 0
    rw [magmaPrefixTerm_eval_zero m]

private lemma magmaPrefixTerm_eval_indicator_pos {k₀ : ℕ} :
    ∀ {m : ℕ}, k₀ ≤ m →
      1 ≤ Term.evalHom (Δ := OpSignature.magma.{0})
        (fun k : ℕ ↦ if k = k₀ then (1 : ℕ) else 0) (magmaPrefixTerm m)
  | 0, hk₀ => by have hk : k₀ = 0 := Nat.le_zero.mp hk₀; subst hk; exact le_rfl
  | m + 1, hk₀ => by
    change 1 ≤ Term.evalHom (Δ := OpSignature.magma.{0})
      (fun k : ℕ ↦ if k = k₀ then 1 else 0) (magmaPrefixTerm m) + (if m + 1 = k₀ then 1 else 0)
    rcases Nat.of_le_succ hk₀ with hle | rfl
    · have ih := magmaPrefixTerm_eval_indicator_pos hle; omega
    · simp only [↓reduceIte, Nat.le_add_left]

/-- Although every algebraic operation over `OpSignature.magma.{0}` has essential rank `< ℵ₀`,
iterated binary addition on `ℕ` attains every positive finite essential rank, so the supremum
`varietyRank OpSignature.magma.{0}` equals `ℵ₀`. -/
@[simp] theorem varietyRank_magma : varietyRank OpSignature.magma.{0} = ℵ₀ := by
  refine le_antisymm ((varietyRank_le_slominskiBound _).trans_eq slominskiBound_magma) ?_
  rw [Cardinal.aleph0_le]; intro n; rcases n with _ | m
  · simp only [Nat.cast_zero, zero_le]
  · refine le_trans ?_ (essentialRank_evalOp_le_varietyRank (AlgCat.of ℕ) (magmaPrefixTerm m))
    rw [le_essentialRank_iff]; intro S hS
    have hsub : ∀ k ≤ m, k ∈ S := fun k hk ↦ by
      by_contra hkS
      have heq : Term.evalOp ℕ (magmaPrefixTerm m) (fun _ ↦ 0) =
          Term.evalOp ℕ (magmaPrefixTerm m) (fun j ↦ if j = k then 1 else 0) :=
        hS _ _ fun j hj ↦ (ite_eq_right (ne_of_mem_of_not_mem hj hkS)).symm
      rw [Term.evalOp_apply, Term.evalOp_apply, magmaPrefixTerm_eval_zero m] at heq
      have hpos := magmaPrefixTerm_eval_indicator_pos hk; omega
    have hinj : Function.Injective
        (fun i : Fin (m + 1) ↦ (⟨i.val, hsub i.val (Nat.lt_succ_iff.mp i.isLt)⟩ : ↥S)) :=
      fun _ _ h ↦ Fin.ext (congrArg Subtype.val h)
    simpa only [Cardinal.mk_fin] using Cardinal.mk_le_of_injective hinj

/-- On `(Set ℕ, ⋃)`, the single countable-union operation of `OpSignature.countableInfinitary` has
essential rank `ℵ₀`. -/
theorem essentialRank_countableInfinitary_setNat_op
    (i : OpSignature.countableInfinitary.{u, u}.Idx) :
    essentialRank (InfinitaryAlgebra.op (A := Set ℕ) i) = ℵ₀ := by
  have hsupp : opSupport (InfinitaryAlgebra.op (A := Set ℕ) i) =
      { S : Set (OpSignature.countableInfinitary.{u, u}.Arity i) | Set.univ ⊆ S } := by
    ext S; simp only [mem_opSupport_iff, countableInfinitary_setNat_op, Set.mem_ofPred_eq,
      Set.univ_subset_iff]
    refine ⟨fun h ↦ Set.eq_univ_of_forall fun k₀ ↦ ?_, fun hS α β h ↦ by
      rw [hS] at h; exact Set.iUnion_congr fun k ↦ h k (Set.mem_univ k)⟩
    by_contra hk₀; classical
    have heq := h (fun _ ↦ ∅) (fun k ↦ if k = k₀ then {0} else ∅) fun k hk ↦
      (ite_eq_right (ne_of_mem_of_not_mem hk hk₀)).symm
    simp only [Set.iUnion_empty] at heq
    have hmem : (0 : ℕ) ∈ ⋃ n, if n = k₀ then ({0} : Set ℕ) else ∅ :=
      Set.mem_iUnion.mpr ⟨k₀, by simp only [↓reduceIte, Set.mem_singleton_iff]⟩
    rw [← heq] at hmem; exact hmem
  rw [essentialRank_eq_of_opSupport_eq_ici hsupp, Cardinal.mk_univ]
  exact (Cardinal.mk_uLift ℕ).trans (by rw [Cardinal.mk_nat, Cardinal.lift_aleph0])

/-- For `OpSignature.countableInfinitary`, Słomiński's bound equals `ℵ₀`. -/
@[simp] theorem slominskiBound_countableInfinitary :
    slominskiBound OpSignature.countableInfinitary.{u, u} = ℵ₀ := by
  rw [slominskiBound_def, max_eq_left_iff]; refine ciSup_le' fun _ ↦ ?_
  change #(ULift.{u} ℕ) ≤ ℵ₀; rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]

/-- For `OpSignature.countableInfinitary`, the variety rank equals `ℵ₀`. -/
@[simp] theorem varietyRank_countableInfinitary :
    varietyRank OpSignature.countableInfinitary.{u, u} = ℵ₀ := by
  refine le_antisymm
    ((varietyRank_le_slominskiBound _).trans_eq slominskiBound_countableInfinitary) ?_
  have h := card_arity_le_varietyRank OpSignature.countableInfinitary.{u, u} PUnit.unit
  change #(ULift.{u} ℕ) ≤ _ at h
  rwa [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] at h

/-- Hypothesis-sharpness witness for `Term.essentialRank_evalOp_app_var`: when
`u : OpSignature.magma.{0}.Arity i → PUnit.{1}` is not injective, the induced operation of
`Term.app i (Term.var ∘ u)` has essential rank `1 ≠ 2 = #(OpSignature.magma.{0}.Arity i)`. -/
theorem essentialRank_evalOp_app_var_ne_card_arity_of_const (i : OpSignature.magma.{0}.Idx) :
    essentialRank (Term.evalOp (Term OpSignature.magma.{0} PUnit.{1})
      (Term.app i (Term.var (Δ := OpSignature.magma.{0}) ∘ fun _ ↦ PUnit.unit))) ≠
      #(OpSignature.magma.{0}.Arity i) := by
  rw [Term.essentialRank_evalOp_app_var_eq_card_range i (fun _ ↦ PUnit.unit)]
  have hrange :
      Set.range (fun _ : OpSignature.magma.{0}.Arity i ↦ PUnit.unit.{1}) = {PUnit.unit} := by
    ext ⟨⟩; simp only [Set.mem_range, Set.mem_singleton_iff, iff_true]; exact ⟨false, trivial⟩
  rw [hrange, Cardinal.mk_singleton]; change (1 : Cardinal.{0}) ≠ #Bool; rw [Cardinal.mk_bool]
  exact mod_cast (by decide : (1 : ℕ) ≠ 2)

end Benchmarks

end PaperLib.UniversalAlgebra
