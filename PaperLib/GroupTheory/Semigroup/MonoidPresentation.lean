module

public import PaperLib.GroupTheory.Semigroup.Rank
public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.TransformationGreen

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Monoid Presentations, Generating Rank, and Zero-Fixing Endomorphisms

Foundational infrastructure for monoid presentations, generating rank of monoids and semigroups
(building on `PaperLib.Semigroup.FG` and `PaperLib.Semigroup.rank` from
`PaperLib.GroupTheory.Semigroup.Rank`), and zero-fixing transformation submonoids:

1. **Monoid presentations (`Monoid.IsPresentation`)**: formal presentations `(f, R)` of a monoid
   `M` via bijectivity of `PresentedMonoid.lift f hf`, canonical isomorphism
   `IsPresentation.mulEquiv`, transport along monoid isomorphisms and generator bijections,
   direct surjection-and-kernel characterizations, the canonical-forms step lemma
   (`forall_exists_mem_conGen_of_one_mem_of_mul`), and Ruškuc's Guess-and-Prove theorem
   (`isPresentation_of_card_le` and `Set`/`ENat.card` variants).
2. **Generating rank (`Monoid.rank`, `Semigroup.rank`)**: minimal finite
   generating-set cardinality for monoids and semigroups, monotonicity under surjections,
   isomorphism invariance, `Monoid.rank_le_semigroupRank`, and the lower bound
   `Monoid.two_le_rank_of_not_commute` for non-commutative finitely generated monoids.
3. **Zero-fixing transformation submonoids (`Semigroup.zeroFixSubmonoid`)**: submonoid of
   `(Function.End X)ᵐᵒᵖ` fixing a distinguished basepoint `x₀ : X`, finiteness instances, and
   conjugation isomorphism `Semigroup.zeroFixSubmonoidCongr`.
4. **Concrete cyclic presentation witness**: a Guess-and-Prove presentation and rank computation
   for `Multiplicative (ZMod 3)`.

## Main declarations

- `Monoid.IsPresentation`, `Monoid.isPresentation_def`, `Monoid.isPresentation_iff`,
  `Monoid.IsPresentation.mulEquiv`, `Monoid.IsPresentation.of_mulEquiv`,
  `Monoid.IsPresentation.reindex`, `Monoid.IsPresentation.comap_equiv`,
  `Monoid.isPresentation_iff_of_surjective`, `Monoid.isPresentation_iff_of_closure_eq_top`,
  `Monoid.forall_exists_mem_conGen_of_one_mem_of_mul`, `Monoid.isPresentation_of_card_le`,
  `Monoid.isPresentation_of_enatCard_le`.
- `Monoid.rank`, `Monoid.rank_def`, `Monoid.rank_spec`, `Monoid.rank_le`,
  `Monoid.le_rank_iff`, `Monoid.rank_le_of_surjective`, `Monoid.rank_congr`,
  `Monoid.rank_le_card_of_closure_range`, `Monoid.commute_of_rank_le_one`,
  `Monoid.two_le_rank_of_not_commute`, `Semigroup.rank_le_card_of_closure_range`,
  `Semigroup.subsemigroupClosure_eq_top_of_one_mem`, `Monoid.fg_of_semigroup_fg`,
  `Monoid.rank_le_semigroupRank`.
- `Semigroup.zeroFixSubmonoid`, `Semigroup.zeroFixSubmonoid_def`,
  `Semigroup.mem_zeroFixSubmonoid_iff`, `Semigroup.instFiniteZeroFixSubmonoid`,
  `Semigroup.instFintypeZeroFixSubmonoid`, `Semigroup.zeroFixSubmonoidCongr`,
  `Semigroup.zeroFixSubmonoidCongr_apply_unop`.
- `Monoid.isPresentation_zmod3`, `Monoid.monoidRank_zmod3`.

## References

* Vitor H. Fernandes, Jörg Koppitz, Tiwadee Musunthia, *Presentations for monoids of
  endomorphisms of a star graph*, arXiv:2501.00222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Monoid Presentations and Ruškuc's Guess-and-Prove Theorem -/

namespace Monoid

section Presentations

variable {M ι : Type*} [Monoid M]

/-- A pair `(f, R)` consisting of a generator evaluation `f : ι → M` and defining relations
`R : FreeMonoid ι → FreeMonoid ι → Prop` is a presentation of the monoid `M` if `f` respects `R`
and the induced lift `PresentedMonoid.lift f hf : PresentedMonoid R →* M` is bijective. -/
def IsPresentation (f : ι → M) (R : FreeMonoid ι → FreeMonoid ι → Prop) : Prop :=
  ∃ hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v,
    Function.Bijective (PresentedMonoid.lift f hf)

/-- Definitional expansion of `Monoid.IsPresentation`. -/
lemma isPresentation_def (f : ι → M) (R : FreeMonoid ι → FreeMonoid ι → Prop) :
    IsPresentation f R =
      (∃ hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v,
        Function.Bijective (PresentedMonoid.lift f hf)) := rfl

/-- Simp and grind characterization of `Monoid.IsPresentation`. -/
@[simp, grind =]
theorem isPresentation_iff {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop} :
    IsPresentation f R ↔
      ∃ hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v,
        Function.Bijective (PresentedMonoid.lift f hf) := Iff.rfl

/-- Every presentation `IsPresentation f R` satisfies soundness of `f` on `R`. -/
theorem IsPresentation.rel_eq {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) {u v : FreeMonoid ι} (huv : R u v) :
    FreeMonoid.lift f u = FreeMonoid.lift f v :=
  h.choose u v huv

/-- Bijectivity of `PresentedMonoid.lift` extracted from `IsPresentation f R`. -/
theorem IsPresentation.bijective {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) : Function.Bijective (PresentedMonoid.lift f h.choose) :=
  h.choose_spec

/-- The canonical monoid isomorphism `PresentedMonoid R ≃* M` induced by a monoid presentation
`IsPresentation f R`. -/
noncomputable def IsPresentation.mulEquiv {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) : PresentedMonoid R ≃* M :=
  MulEquiv.ofBijective (PresentedMonoid.lift f h.choose) h.choose_spec

@[simp, grind =]
lemma IsPresentation.mulEquiv_of {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) (i : ι) : h.mulEquiv (PresentedMonoid.of R i) = f i := rfl

@[simp, grind =]
lemma IsPresentation.mulEquiv_mk {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) (w : FreeMonoid ι) :
    h.mulEquiv (PresentedMonoid.mk R w) = FreeMonoid.lift f w := rfl

@[simp]
lemma IsPresentation.mulEquiv_symm_apply_of {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) (i : ι) :
    h.mulEquiv.symm (f i) = PresentedMonoid.of R i :=
  h.mulEquiv.symm_apply_apply (PresentedMonoid.of R i)

@[simp, grind =]
lemma IsPresentation.mulEquiv_symm_apply_lift {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) (w : FreeMonoid ι) :
    h.mulEquiv.symm (FreeMonoid.lift f w) = PresentedMonoid.mk R w :=
  h.mulEquiv.symm_apply_apply (PresentedMonoid.mk R w)

/-- The monoid range of `FreeMonoid.lift f` equals `Submonoid.closure (Set.range f)`. -/
theorem mrange_freeMonoidLift_eq_closure_range (f : ι → M) :
    MonoidHom.mrange (FreeMonoid.lift f) = Submonoid.closure (Set.range f) := by
  refine le_antisymm ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨w, rfl⟩
    induction w using FreeMonoid.inductionOn' with
    | one => exact Submonoid.one_mem _
    | of_mul x xs ih =>
      rw [map_mul, FreeMonoid.lift_eval_of]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨x, rfl⟩) ih
  · rintro _ ⟨i, rfl⟩
    exact ⟨FreeMonoid.of i, rfl⟩

/-- `FreeMonoid.lift f` is surjective iff `Set.range f` generates `M` as a monoid. -/
theorem surjective_freeMonoidLift_iff_closure_eq_top (f : ι → M) :
    Function.Surjective (FreeMonoid.lift f) ↔ Submonoid.closure (Set.range f) = ⊤ := by
  rw [← MonoidHom.mrange_eq_top, mrange_freeMonoidLift_eq_closure_range]

/-- Evaluation of words under a presentation `IsPresentation f R` is surjective onto `M`. -/
theorem IsPresentation.surjective_lift {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) : Function.Surjective (FreeMonoid.lift f) := fun m ↦ by
  obtain ⟨q, rfl⟩ := h.mulEquiv.surjective m
  obtain ⟨w, rfl⟩ := PresentedMonoid.surjective_mk q
  exact ⟨w, rfl⟩

/-- The generators of a presentation generate `M` as a monoid. -/
theorem IsPresentation.closure_range_eq_top {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) : Submonoid.closure (Set.range f) = ⊤ :=
  (surjective_freeMonoidLift_iff_closure_eq_top f).mp h.surjective_lift

/-- Two words evaluate to the same element under a presentation iff they are congruent modulo
`conGen R`. -/
theorem IsPresentation.lift_eq_iff {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) {w₁ w₂ : FreeMonoid ι} :
    FreeMonoid.lift f w₁ = FreeMonoid.lift f w₂ ↔ conGen R w₁ w₂ := by
  rw [← PresentedMonoid.mk_eq_mk_iff]
  exact ⟨fun heq ↦ h.mulEquiv.injective heq, congrArg h.mulEquiv⟩

/-- Direct characterization of `IsPresentation f R` when `FreeMonoid.lift f` is surjective. -/
theorem isPresentation_iff_of_surjective {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (hsurj : Function.Surjective (FreeMonoid.lift f)) :
    IsPresentation f R ↔
      (∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v) ∧
        (∀ w₁ w₂, FreeMonoid.lift f w₁ = FreeMonoid.lift f w₂ → conGen R w₁ w₂) := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ h.rel_eq, fun _ _ heq ↦ h.lift_eq_iff.mp heq⟩,
    fun ⟨hf, hker⟩ ↦ ⟨hf, ?_⟩⟩
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun m ↦ let ⟨w, hw⟩ := hsurj m; ⟨PresentedMonoid.mk R w, hw⟩⟩
  induction q₁ using PresentedMonoid.inductionOn with | h w₁ =>
  induction q₂ using PresentedMonoid.inductionOn with | h w₂ =>
  exact PresentedMonoid.mk_eq_mk_iff.mpr (hker w₁ w₂ hq)

/-- Direct characterization of `IsPresentation f R` when `Set.range f` generates `M`. -/
theorem isPresentation_iff_of_closure_eq_top {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (hgen : Submonoid.closure (Set.range f) = ⊤) :
    IsPresentation f R ↔
      (∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v) ∧
        (∀ w₁ w₂, FreeMonoid.lift f w₁ = FreeMonoid.lift f w₂ → conGen R w₁ w₂) :=
  isPresentation_iff_of_surjective ((surjective_freeMonoidLift_iff_closure_eq_top f).mpr hgen)

/-- Unconditional equivalence characterizing `IsPresentation f R` via surjectivity, soundness,
and kernel equality. -/
theorem isPresentation_iff_surjective_and_ker {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop} :
    IsPresentation f R ↔
      Function.Surjective (FreeMonoid.lift f) ∧
        (∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v) ∧
        (∀ w₁ w₂, FreeMonoid.lift f w₁ = FreeMonoid.lift f w₂ → conGen R w₁ w₂) :=
  ⟨fun h ↦ ⟨h.surjective_lift, (isPresentation_iff_of_surjective h.surjective_lift).mp h⟩,
    fun ⟨hsurj, hrest⟩ ↦ (isPresentation_iff_of_surjective hsurj).mpr hrest⟩

/-- Any monoid isomorphism `e : PresentedMonoid R ≃* M` sending `PresentedMonoid.of R i` to
`f i` witnesses `IsPresentation f R`. -/
theorem isPresentation_of_mulEquiv_of {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (e : PresentedMonoid R ≃* M) (he : ∀ i : ι, e (PresentedMonoid.of R i) = f i) :
    IsPresentation f R := by
  have hcomp : ∀ w : FreeMonoid ι, e (PresentedMonoid.mk R w) = FreeMonoid.lift f w := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul x xs ih =>
      rw [map_mul, map_mul, ← PresentedMonoid.of, he x, map_mul, FreeMonoid.lift_eval_of, ih]
  refine ⟨fun u v huv ↦ by rw [← hcomp u, ← hcomp v, PresentedMonoid.mk_eq_mk_of_rel huv], ?_⟩
  have hfun : (PresentedMonoid.lift f (fun u v huv ↦ by
      rw [← hcomp u, ← hcomp v, PresentedMonoid.mk_eq_mk_of_rel huv]) :
      PresentedMonoid R → M) = e := by
    funext q
    induction q using PresentedMonoid.inductionOn with | h w =>
    exact (hcomp w).symm
  rw [hfun]
  exact e.bijective

/-- Replacing `R` with a relation generating the same congruence preserves `IsPresentation`. -/
theorem IsPresentation.of_conGen_eq {f : ι → M} {R R' : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) (hR : conGen R = conGen R') : IsPresentation f R' := by
  rw [isPresentation_iff_of_surjective h.surjective_lift]
  refine ⟨fun u v huv ↦ h.lift_eq_iff.mpr ?_, fun w₁ w₂ heq ↦ ?_⟩
  · rw [hR]
    exact ConGen.Rel.of u v huv
  · rw [← hR]
    exact h.lift_eq_iff.mp heq

/-- Transporting a monoid presentation across a monoid isomorphism `e : M ≃* N`. -/
theorem IsPresentation.of_mulEquiv {N : Type*} [Monoid N] {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop} (h : IsPresentation f R) (e : M ≃* N) :
    IsPresentation (e ∘ f) R := by
  rw [isPresentation_iff_surjective_and_ker]
  have hcomp : FreeMonoid.lift (e ∘ f) = e.toMonoidHom.comp (FreeMonoid.lift f) :=
    (FreeMonoid.comp_lift e.toMonoidHom f).symm
  rw [hcomp]
  refine ⟨e.surjective.comp h.surjective_lift, fun u v huv ↦ ?_, fun w₁ w₂ heq ↦ ?_⟩
  · exact congrArg e (h.rel_eq huv)
  · exact h.lift_eq_iff.mp (e.injective heq)

/-- Monoid presentations are invariant under postcomposition with a monoid isomorphism. -/
theorem isPresentation_comp_mulEquiv_iff {N : Type*} [Monoid N] (f : ι → M)
    (R : FreeMonoid ι → FreeMonoid ι → Prop) (e : M ≃* N) :
    IsPresentation (e ∘ f) R ↔ IsPresentation f R :=
  ⟨fun h ↦ by simpa only [← Function.comp_assoc, MulEquiv.symm_comp_self, Function.id_comp]
    using h.of_mulEquiv e.symm, fun h ↦ h.of_mulEquiv e⟩

/-- Reindexing generators of a presentation backward along an equivalence `e : ι ≃ κ`. -/
theorem IsPresentation.comap_equiv {κ : Type*} {g : κ → M}
    {R : FreeMonoid κ → FreeMonoid κ → Prop} (h : IsPresentation g R) (e : ι ≃ κ) :
    IsPresentation (g ∘ e) (fun u v ↦ R (FreeMonoid.map e u) (FreeMonoid.map e v)) := by
  rw [isPresentation_iff_surjective_and_ker]
  have hcomp : FreeMonoid.lift (g ∘ e) = (FreeMonoid.lift g).comp (FreeMonoid.map e) :=
    FreeMonoid.hom_eq fun _ ↦ rfl
  have hsurj : Function.Surjective (FreeMonoid.lift (g ∘ e)) := by
    rw [hcomp]
    exact h.surjective_lift.comp (FreeMonoid.map_surjective.mpr e.surjective)
  have hcon : conGen (fun u v ↦ R (FreeMonoid.map e u) (FreeMonoid.map e v)) =
      Con.comap (FreeMonoid.map e) (map_mul _) (conGen R) :=
    (Con.comap_conGen_equiv (FreeMonoid.freeMonoidCongr e) R).symm
  refine ⟨hsurj, fun u v huv ↦ ?_, fun w₁ w₂ heq ↦ ?_⟩
  · rw [hcomp]
    exact h.rel_eq huv
  · rw [hcomp] at heq
    rw [hcon]
    exact h.lift_eq_iff.mp heq

/-- Reindexing generators of a presentation forward along an equivalence `e : ι ≃ κ` using
`FreeMonoid.map e`. -/
theorem IsPresentation.reindex {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) {κ : Type*} (e : ι ≃ κ) :
    IsPresentation (f ∘ e.symm)
      (fun u v ↦ ∃ a b, R a b ∧ FreeMonoid.map e a = u ∧ FreeMonoid.map e b = v) := by
  have h0 := h.comap_equiv e.symm
  refine h0.of_conGen_eq ?_
  congr 1
  funext u v
  refine propext ⟨fun huv ↦ ⟨FreeMonoid.map e.symm u, FreeMonoid.map e.symm v, huv,
      FreeMonoid.map_apply_map_symm_eq e, FreeMonoid.map_apply_map_symm_eq e⟩, ?_⟩
  rintro ⟨a, b, hab, rfl, rfl⟩
  simpa only [FreeMonoid.map_symm_apply_map_eq] using hab

/-- Reindexing generators of a presentation forward along `e : ι ≃ κ` via pullback of
`FreeMonoid.map e.symm`. -/
theorem IsPresentation.reindex_symm {f : ι → M} {R : FreeMonoid ι → FreeMonoid ι → Prop}
    (h : IsPresentation f R) {κ : Type*} (e : ι ≃ κ) :
    IsPresentation (f ∘ e.symm)
      (fun u v ↦ R (FreeMonoid.map e.symm u) (FreeMonoid.map e.symm v)) :=
  h.comap_equiv e.symm

/-- Canonical-forms step lemma: if `1 ∈ W` and `W` is closed modulo `conGen R` under right
multiplication by single generators `FreeMonoid.of x`, then every word in `FreeMonoid ι` is
`conGen R`-equivalent to some element of `W`. -/
theorem forall_exists_mem_conGen_of_one_mem_of_mul {C : Type*} [Membership (FreeMonoid ι) C]
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {W : C} (h1 : (1 : FreeMonoid ι) ∈ W)
    (hmul : ∀ w ∈ W, ∀ x : ι, ∃ w' ∈ W, conGen R (w * FreeMonoid.of x) w') :
    ∀ w : FreeMonoid ι, ∃ w' ∈ W, conGen R w w' := by
  rintro ⟨l⟩
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, h1, (conGen R).refl 1⟩
  | append_singleton l x ih =>
    obtain ⟨w', hw', hrel⟩ := ih
    obtain ⟨w'', hw'', hstep⟩ := hmul w' hw' x
    refine ⟨w'', hw'', (conGen R).trans ?_ hstep⟩
    rw [FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]
    exact (conGen R).mul hrel ((conGen R).refl (FreeMonoid.of x))

/-- Left-multiplication variant of `forall_exists_mem_conGen_of_one_mem_of_mul`. -/
theorem forall_exists_mem_conGen_of_one_mem_of_of_mul {C : Type*} [Membership (FreeMonoid ι) C]
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {W : C} (h1 : (1 : FreeMonoid ι) ∈ W)
    (hmul : ∀ w ∈ W, ∀ x : ι, ∃ w' ∈ W, conGen R (FreeMonoid.of x * w) w') :
    ∀ w : FreeMonoid ι, ∃ w' ∈ W, conGen R w w' := by
  intro w
  induction w using FreeMonoid.inductionOn' with
  | one => exact ⟨1, h1, (conGen R).refl 1⟩
  | of_mul x xs ih =>
    obtain ⟨w', hw', hrel⟩ := ih
    obtain ⟨w'', hw'', hstep⟩ := hmul w' hw' x
    exact ⟨w'', hw'', (conGen R).trans ((conGen R).mul ((conGen R).refl _) hrel) hstep⟩

/-- Ruškuc's Guess-and-Prove theorem (`Set` / `ENat.card` version with surjective word lift):
if `f` is sound on `R`, `FreeMonoid.lift f` is surjective onto a finite monoid `M`, every word
is `conGen R`-equivalent to a word in `W`, and `ENat.card W ≤ ENat.card M`, then `(f, R)` is a
presentation of `M` and `Nat.card W = Nat.card M`. -/
theorem isPresentation_of_enatCard_le_of_surjective [Finite M] {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {W : Set (FreeMonoid ι)}
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hW : ∀ w : FreeMonoid ι, ∃ w' ∈ W, conGen R w w')
    (hcard : ENat.card W ≤ ENat.card M) :
    IsPresentation f R ∧ Nat.card W = Nat.card M := by
  have hW_lt : ENat.card W < ⊤ := lt_of_le_of_lt hcard ENat.card_lt_top_of_finite
  have hfinW : Finite W := ENat.card_lt_top.mp hW_lt
  let g : W → PresentedMonoid R := fun w ↦ PresentedMonoid.mk R w.val
  have hg_surj : Function.Surjective g := fun q ↦ by
    obtain ⟨w, rfl⟩ := PresentedMonoid.surjective_mk q
    obtain ⟨w', hw', hrel⟩ := hW w
    exact ⟨⟨w', hw'⟩, PresentedMonoid.mk_eq_mk_iff.mpr hrel.symm⟩
  have hfinP : Finite (PresentedMonoid R) := Finite.of_surjective g hg_surj
  let φ : PresentedMonoid R →* M := PresentedMonoid.lift f hf
  have hφ_surj : Function.Surjective φ := fun m ↦
    let ⟨w, hw⟩ := hsurj m; ⟨PresentedMonoid.mk R w, hw⟩
  have hle₁ : Nat.card M ≤ Nat.card (PresentedMonoid R) :=
    Nat.card_le_card_of_surjective φ hφ_surj
  have hle₂ : Nat.card (PresentedMonoid R) ≤ Nat.card W :=
    Nat.card_le_card_of_surjective g hg_surj
  have hle₃ : Nat.card W ≤ Nat.card M := by
    have hW_eq : (Nat.card W : ℕ∞) = ENat.card W := by
      rw [← ENat.toNat_card, ENat.natCast_toNat hW_lt.ne]
    have hM_eq : (Nat.card M : ℕ∞) = ENat.card M := by
      rw [← ENat.toNat_card, ENat.natCast_toNat ENat.card_lt_top_of_finite.ne]
    exact Nat.cast_le.mp (hW_eq ▸ hM_eq ▸ hcard)
  have hcard_eq : Nat.card (PresentedMonoid R) = Nat.card M := le_antisymm (hle₂.trans hle₃) hle₁
  have hcardW : Nat.card W = Nat.card M := le_antisymm hle₃ (hle₁.trans hle₂)
  exact ⟨⟨hf, (Nat.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard_eq⟩⟩, hcardW⟩

/-- Ruškuc's Guess-and-Prove theorem (`Set` / `ENat.card` version with generating-set hypothesis):
if `Submonoid.closure (Set.range f) = ⊤` for a finite monoid `M`, `f` is sound on `R`, every word
reduces modulo `conGen R` into `W`, and `ENat.card W ≤ ENat.card M`, then `IsPresentation f R`
and `Nat.card W = Nat.card M`. -/
theorem isPresentation_of_enatCard_le [Finite M] {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {W : Set (FreeMonoid ι)}
    (hgen : Submonoid.closure (Set.range f) = ⊤)
    (hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hW : ∀ w : FreeMonoid ι, ∃ w' ∈ W, conGen R w w')
    (hcard : ENat.card W ≤ ENat.card M) :
    IsPresentation f R ∧ Nat.card W = Nat.card M :=
  isPresentation_of_enatCard_le_of_surjective
    ((surjective_freeMonoidLift_iff_closure_eq_top f).mpr hgen) hf hW hcard

/-- Ruškuc's Guess-and-Prove theorem (`Finset` version with surjective word lift). -/
theorem isPresentation_of_card_le_of_surjective [Fintype M] {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {W : Finset (FreeMonoid ι)}
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hW : ∀ w : FreeMonoid ι, ∃ w' ∈ W, conGen R w w')
    (hcard : W.card ≤ Fintype.card M) :
    IsPresentation f R ∧ W.card = Fintype.card M := by
  have hW_eq : Nat.card (W : Set (FreeMonoid ι)) = W.card := Nat.card_eq_finsetCard W
  have he : ENat.card (W : Set (FreeMonoid ι)) ≤ ENat.card M := by
    have hfinW : Finite (W : Set (FreeMonoid ι)) := W.finite_toSet
    have h1 : (Nat.card (W : Set (FreeMonoid ι)) : ℕ∞) = ENat.card (W : Set (FreeMonoid ι)) := by
      rw [← ENat.toNat_card, ENat.natCast_toNat ENat.card_lt_top_of_finite.ne]
    have h2 : (Nat.card M : ℕ∞) = ENat.card M := by
      rw [← ENat.toNat_card, ENat.natCast_toNat ENat.card_lt_top_of_finite.ne]
    rw [← h1, ← h2, hW_eq, Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr hcard
  obtain ⟨hpres, hnat⟩ := isPresentation_of_enatCard_le_of_surjective hsurj hf hW he
  refine ⟨hpres, ?_⟩
  rwa [hW_eq, Nat.card_eq_fintype_card] at hnat

/-- Ruškuc's Guess-and-Prove theorem (`Finset` version with `Submonoid.closure (Set.range f) = ⊤`).
-/
theorem isPresentation_of_card_le [Fintype M] {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {W : Finset (FreeMonoid ι)}
    (hgen : Submonoid.closure (Set.range f) = ⊤)
    (hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hW : ∀ w : FreeMonoid ι, ∃ w' ∈ W, conGen R w w')
    (hcard : W.card ≤ Fintype.card M) :
    IsPresentation f R ∧ W.card = Fintype.card M :=
  isPresentation_of_card_le_of_surjective
    ((surjective_freeMonoidLift_iff_closure_eq_top f).mpr hgen) hf hW hcard

/-- Under the hypotheses of Ruškuc's Guess-and-Prove theorem (`Finset` version), the normal-form
set `W` maps bijectively onto `M` under `FreeMonoid.lift f`. -/
theorem bijOn_lift_of_card_le [Fintype M] {f : ι → M}
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {W : Finset (FreeMonoid ι)}
    (hgen : Submonoid.closure (Set.range f) = ⊤)
    (hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hW : ∀ w : FreeMonoid ι, ∃ w' ∈ W, conGen R w w')
    (hcard : W.card ≤ Fintype.card M) :
    Set.BijOn (FreeMonoid.lift f) (W : Set (FreeMonoid ι)) Set.univ := by
  obtain ⟨hpres, hcard_eq⟩ := isPresentation_of_card_le hgen hf hW hcard
  have hsurj : Set.SurjOn (FreeMonoid.lift f) (W : Set (FreeMonoid ι)) Set.univ := fun m _ ↦ by
    obtain ⟨w, rfl⟩ := hpres.surjective_lift m
    obtain ⟨w', hw', hrel⟩ := hW w
    exact ⟨w', hw', hpres.lift_eq_iff.mpr hrel.symm⟩
  have hbij : Function.Bijective (fun w : W ↦ FreeMonoid.lift f w.val) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun m ↦ let ⟨w, hw, hm⟩ := hsurj (Set.mem_univ m); ⟨⟨w, hw⟩, hm⟩,
        by rw [Fintype.card_coe, hcard_eq]⟩
  exact ⟨Set.mapsTo_univ _ _, fun _ hx _ hy hxy ↦
    congrArg Subtype.val (@hbij.1 ⟨_, hx⟩ ⟨_, hy⟩ hxy), hsurj⟩

end Presentations

end Monoid


/-! ### 2. Generating Rank of Finitely Generated Monoids and Semigroups -/

namespace Monoid

/-- The monoid generating rank of a monoid `M`: the infimum of cardinalities of finite subsets
`S : Finset M` such that `Submonoid.closure (S : Set M) = ⊤` (and `0` if none exists). -/
noncomputable def rank (M : Type*) [Monoid M] : ℕ :=
  sInf {n : ℕ | ∃ S : Finset M, S.card = n ∧ Submonoid.closure (S : Set M) = ⊤}

/-- Definitional unfolding of `Monoid.rank`. -/
lemma rank_def (M : Type*) [Monoid M] :
    rank M = sInf {n : ℕ | ∃ S : Finset M, S.card = n ∧ Submonoid.closure (S : Set M) = ⊤} := rfl

/-- Every finitely generated monoid admits a generating `Finset` realizing `Monoid.rank M`. -/
theorem rank_spec (M : Type*) [Monoid M] [Monoid.FG M] :
    ∃ S : Finset M, S.card = rank M ∧ Submonoid.closure (S : Set M) = ⊤ := by
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
  exact @Nat.sInf_mem {n : ℕ | ∃ S : Finset M, S.card = n ∧ Submonoid.closure (S : Set M) = ⊤}
    ⟨S.card, S, rfl, hS⟩

/-- Any finite monoid-generating set `S` bounds `Monoid.rank M` from above by `S.card`. -/
theorem rank_le {M : Type*} [Monoid M] {S : Finset M}
    (hS : Submonoid.closure (S : Set M) = ⊤) : rank M ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Lower-bound characterization of `Monoid.rank M`. -/
theorem le_rank_iff {M : Type*} [Monoid M] [Monoid.FG M] {n : ℕ} :
    n ≤ rank M ↔ ∀ S : Finset M, Submonoid.closure (S : Set M) = ⊤ → n ≤ S.card := by
  refine ⟨fun h S hS ↦ h.trans (rank_le hS), fun h ↦ ?_⟩
  obtain ⟨S, hcard, hS⟩ := rank_spec M
  exact hcard ▸ h S hS

/-- Surjective monoid homomorphisms do not increase `Monoid.rank`. -/
theorem rank_le_of_surjective {M N : Type*} [Monoid M] [Monoid N] [Monoid.FG M]
    (f : M →* N) (hf : Function.Surjective f) : rank N ≤ rank M := by
  classical
  obtain ⟨S, hcard, hS⟩ := rank_spec M
  have hcl : Submonoid.closure ((S.image f : Finset N) : Set N) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_mclosure, hS, ← MonoidHom.mrange_eq_map,
      MonoidHom.mrange_eq_top_of_surjective f hf]
  exact (rank_le hcl).trans (Finset.card_image_le.trans hcard.le)

/-- Isomorphic monoids have equal generating rank. -/
theorem rank_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) : rank M = rank N := by
  classical
  have hset :
      {n : ℕ | ∃ S : Finset M, S.card = n ∧ Submonoid.closure (S : Set M) = ⊤} =
        {n : ℕ | ∃ T : Finset N, T.card = n ∧ Submonoid.closure (T : Set N) = ⊤} := by
    ext n
    refine ⟨?_, ?_⟩
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.image e, Finset.card_image_of_injective _ e.injective, ?_⟩
      rw [Finset.coe_image, ← MonoidHom.map_mclosure, hS, ← MonoidHom.mrange_eq_map,
        MonoidHom.mrange_eq_top_of_surjective e e.surjective]
    · rintro ⟨T, rfl, hT⟩
      refine ⟨T.image e.symm, Finset.card_image_of_injective _ e.symm.injective, ?_⟩
      rw [Finset.coe_image, ← MonoidHom.map_mclosure, hT, ← MonoidHom.mrange_eq_map,
        MonoidHom.mrange_eq_top_of_surjective e.symm e.symm.surjective]
  rw [rank_def, rank_def, hset]

/-- A generating family `f : ι → M` indexed by a `Fintype ι` bounds `Monoid.rank M` by
`Fintype.card ι`. -/
theorem rank_le_card_of_closure_range {M ι : Type*} [Monoid M] [Fintype ι]
    {f : ι → M} (hf : Submonoid.closure (Set.range f) = ⊤) : rank M ≤ Fintype.card ι := by
  classical
  have hcl : Submonoid.closure ((Finset.univ.image f : Finset M) : Set M) = ⊤ := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hf
  exact (rank_le hcl).trans (Finset.card_image_le.trans (Finset.card_univ.le))

/-- Any finitely generated monoid with `Monoid.rank M ≤ 1` is commutative. -/
theorem commute_of_rank_le_one {M : Type*} [Monoid M] [Monoid.FG M] (hr : rank M ≤ 1)
    (x y : M) : x * y = y * x := by
  obtain ⟨S, hcard, hS⟩ := rank_spec M
  have hS1 : S.card ≤ 1 := hcard.trans_le hr
  rcases Finset.card_le_one.mp hS1 with hS_sub
  rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · have hx : x ∈ (⊥ : Submonoid M) := by
      rw [← Submonoid.closure_empty, Finset.coe_empty.symm, hS]
      exact Submonoid.mem_top x
    have hy : y ∈ (⊥ : Submonoid M) := by
      rw [← Submonoid.closure_empty, Finset.coe_empty.symm, hS]
      exact Submonoid.mem_top y
    rw [Submonoid.mem_bot.mp hx, Submonoid.mem_bot.mp hy]
  · have hSg : S = {g} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hg, fun z hz ↦ hS_sub z hz g hg⟩
    rw [hSg, Finset.coe_singleton, ← Submonoid.powers_eq_closure] at hS
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff x g).mp (hS ▸ Submonoid.mem_top x)
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y g).mp (hS ▸ Submonoid.mem_top y)
    rw [← pow_add, add_comm, pow_add]

/-- Every non-commutative finitely generated monoid has `Monoid.rank M ≥ 2`. -/
theorem two_le_rank_of_not_commute {M : Type*} [Monoid M] [Monoid.FG M] {x y : M}
    (hxy : x * y ≠ y * x) : 2 ≤ rank M := by
  by_contra hlt
  push Not at hlt
  exact hxy (commute_of_rank_le_one (Nat.lt_succ_iff.mp hlt) x y)

end Monoid

namespace Semigroup

/-- A semigroup-generating family `f : ι → S` indexed by a `Fintype ι` bounds
`PaperLib.Semigroup.rank S` by `Fintype.card ι`. -/
theorem rank_le_card_of_closure_range {S ι : Type*} [Semigroup S] [Fintype ι]
    {f : ι → S} (hf : Subsemigroup.closure (Set.range f) = ⊤) :
    PaperLib.Semigroup.rank S ≤ Fintype.card ι := by
  classical
  have hcl : Subsemigroup.closure ((Finset.univ.image f : Finset S) : Set S) = ⊤ := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hf
  exact (PaperLib.Semigroup.rank_le hcl).trans (Finset.card_image_le.trans (Finset.card_univ.le))

/-- If `S` generates a monoid `M` as a monoid and `1` lies in `Subsemigroup.closure S`, then `S`
already generates `M` as a semigroup. -/
theorem subsemigroupClosure_eq_top_of_one_mem {M : Type*} [Monoid M] {S : Set M}
    (hM : Submonoid.closure S = ⊤) (h1 : (1 : M) ∈ Subsemigroup.closure S) :
    Subsemigroup.closure S = ⊤ := by
  rw [SetLike.ext'_iff, Subsemigroup.coe_top, Set.eq_univ_iff_forall]
  intro x
  have hx : x ∈ (Submonoid.closure S : Set M) := by rw [hM]; exact Submonoid.mem_top x
  rw [Submonoid.closure_eq_one_union] at hx
  rcases hx with rfl | hx
  · exact h1
  · exact hx

end Semigroup

namespace Monoid

/-- Every semigroup-finitely-generated monoid is finitely generated as a monoid. -/
theorem fg_of_semigroup_fg {M : Type*} [Monoid M] (h : PaperLib.Semigroup.FG M) : Monoid.FG M :=
  let ⟨T, hT⟩ := h.out
  ⟨T, hT⟩

/-- In any semigroup-finitely-generated monoid `M`, the monoid generating rank never exceeds the
semigroup generating rank. -/
theorem rank_le_semigroupRank (M : Type*) [Monoid M] [PaperLib.Semigroup.FG M] :
    Monoid.rank M ≤ PaperLib.Semigroup.rank M := by
  obtain ⟨T, hcard, hT⟩ := PaperLib.Semigroup.rank_spec M
  have hcl : Submonoid.closure (T : Set M) = ⊤ := by
    rw [SetLike.ext'_iff, Submonoid.closure_eq_one_union, hT, Submonoid.coe_top,
      Subsemigroup.coe_top, Set.union_univ]
  exact (Monoid.rank_le hcl).trans hcard.le

end Monoid

/-! ### 3. Zero-Fixing Endomorphism Submonoid and Cyclic Witness -/

namespace Semigroup

/-- The zero-fixing submonoid of `(Function.End X)ᵐᵒᵖ` consisting of all endomorphisms fixing
the distinguished basepoint `x₀ : X`. -/
def zeroFixSubmonoid (X : Type*) (x₀ : X) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | α.unop x₀ = x₀}
  mul_mem' {α β} hα hβ := by
    change β.unop (α.unop x₀) = x₀
    rw [hα, hβ]
  one_mem' := rfl

/-- Definitional unfolding of `Semigroup.zeroFixSubmonoid`. -/
lemma zeroFixSubmonoid_def (X : Type*) (x₀ : X) :
    (zeroFixSubmonoid X x₀ : Set (Function.End X)ᵐᵒᵖ) = {α | α.unop x₀ = x₀} := rfl

/-- Membership characterization for `Semigroup.zeroFixSubmonoid`. -/
@[simp, grind =]
theorem mem_zeroFixSubmonoid_iff {X : Type*} {x₀ : X} {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ zeroFixSubmonoid X x₀ ↔ α.unop x₀ = x₀ := Iff.rfl

/-- Finiteness of `zeroFixSubmonoid X x₀` when `X` is finite. -/
instance instFiniteZeroFixSubmonoid {X : Type*} (x₀ : X) [Finite X] :
    Finite (zeroFixSubmonoid X x₀) := by
  have hfin : Finite (Function.End X) := Finite.of_equiv (X → X) (Equiv.refl _)
  have hfinOp : Finite (Function.End X)ᵐᵒᵖ :=
    Finite.of_equiv (Function.End X) MulOpposite.opEquiv
  exact Subtype.finite

/-- Classical finite type instance on `zeroFixSubmonoid X x₀` when `X` is a `Fintype`. -/
noncomputable instance instFintypeZeroFixSubmonoid {X : Type*} (x₀ : X) [Fintype X] :
    Fintype (zeroFixSubmonoid X x₀) :=
  Fintype.ofFinite _

/-- Conjugating total transformations along a bijection `e : X ≃ Y` sending `x₀ ↦ y₀` induces a
monoid isomorphism `zeroFixSubmonoid X x₀ ≃* zeroFixSubmonoid Y y₀`. -/
def zeroFixSubmonoidCongr {X Y : Type*} {x₀ : X} {y₀ : Y} (e : X ≃ Y) (he : e x₀ = y₀) :
    zeroFixSubmonoid X x₀ ≃* zeroFixSubmonoid Y y₀ where
  toFun α :=
    let f : X → X := α.val.unop
    ⟨MulOpposite.op (fun y ↦ e (f (e.symm y))), by
      change e (f (e.symm y₀)) = y₀
      rw [← he, e.symm_apply_apply]
      exact congrArg e (mem_zeroFixSubmonoid_iff.mp α.property)⟩
  invFun β :=
    let g : Y → Y := β.val.unop
    ⟨MulOpposite.op (fun x ↦ e.symm (g (e x))), by
      change e.symm (g (e x₀)) = x₀
      rw [he, e.symm_apply_eq, he]
      exact mem_zeroFixSubmonoid_iff.mp β.property⟩
  left_inv α := Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ by
    let f : X → X := α.val.unop
    change e.symm (e (f (e.symm (e x)))) = f x
    simp only [Equiv.symm_apply_apply]))
  right_inv β := Subtype.ext (MulOpposite.unop_injective (funext fun y ↦ by
    let g : Y → Y := β.val.unop
    change e (e.symm (g (e (e.symm y)))) = g y
    simp only [Equiv.apply_symm_apply]))
  map_mul' α β := Subtype.ext (MulOpposite.unop_injective (funext fun y ↦ by
    let f₁ : X → X := α.val.unop
    let f₂ : X → X := β.val.unop
    change e (f₂ (f₁ (e.symm y))) = e (f₂ (e.symm (e (f₁ (e.symm y)))))
    simp only [Equiv.symm_apply_apply]))

@[simp, grind =]
lemma zeroFixSubmonoidCongr_apply_unop {X Y : Type*} {x₀ : X} {y₀ : Y} (e : X ≃ Y)
    (he : e x₀ = y₀) (α : zeroFixSubmonoid X x₀) (y : Y) :
    ((zeroFixSubmonoidCongr e he α).val.unop : Y → Y) y =
      e ((α.val.unop : X → X) (e.symm y)) := rfl

end Semigroup

namespace Monoid

/-- Concrete Guess-and-Prove witness: `Multiplicative (ZMod 3)` is presented on one generator `a`
with the single relation `a ^ 3 = 1`. -/
theorem isPresentation_zmod3 :
    let f : Unit → Multiplicative (ZMod 3) := fun _ ↦ Multiplicative.ofAdd 1
    let R : FreeMonoid Unit → FreeMonoid Unit → Prop := fun u v ↦ u = FreeMonoid.of () ^ 3 ∧ v = 1
    IsPresentation f R := by
  classical
  intro f R
  let a : FreeMonoid Unit := FreeMonoid.of ()
  let W : Finset (FreeMonoid Unit) := {1, a, a * a}
  have ha3 : conGen R (a ^ 3) 1 := ConGen.Rel.of (a ^ 3) 1 ⟨rfl, rfl⟩
  have hgen : Submonoid.closure (Set.range f) = ⊤ := by
    rw [Submonoid.eq_top_iff']
    intro x
    have hn : (x.toAdd.val : ZMod 3) = x.toAdd := ZMod.natCast_zmod_val x.toAdd
    have hx : x = f () ^ x.toAdd.val := by
      apply Multiplicative.toAdd.injective
      simp [f, toAdd_pow, hn]
    rw [hx]
    exact (Submonoid.closure (Set.range f)).pow_mem (Submonoid.subset_closure ⟨(), rfl⟩) _
  have hf : ∀ u v, R u v → FreeMonoid.lift f u = FreeMonoid.lift f v := by
    rintro u v ⟨rfl, rfl⟩
    apply Multiplicative.toAdd.injective
    simp only [map_pow, FreeMonoid.lift_eval_of, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, map_one,
      toAdd_one, f]
    decide
  have hW : ∀ w : FreeMonoid Unit, ∃ w' ∈ W, conGen R w w' :=
    forall_exists_mem_conGen_of_one_mem_of_mul (by simp [W]) fun w hw _ ↦ by
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨a, by simp [W], by simpa only [one_mul] using (conGen R).refl a⟩
      · exact ⟨a * a, by simp [W], (conGen R).refl (a * a)⟩
      · refine ⟨1, by simp [W], ?_⟩
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using ha3
  have hcard : W.card ≤ Fintype.card (Multiplicative (ZMod 3)) := by
    rw [Fintype.card_multiplicative, ZMod.card]
    exact Finset.card_le_three
  exact (isPresentation_of_card_le hgen hf hW hcard).1

/-- Concrete rank witness: `Monoid.rank (Multiplicative (ZMod 3)) = 1`. -/
theorem monoidRank_zmod3 : Monoid.rank (Multiplicative (ZMod 3)) = 1 := by
  have hle : Monoid.rank (Multiplicative (ZMod 3)) ≤ 1 := by
    let f : Unit → Multiplicative (ZMod 3) := fun _ ↦ Multiplicative.ofAdd 1
    have hf : Submonoid.closure (Set.range f) = ⊤ := isPresentation_zmod3.closure_range_eq_top
    simpa only [Fintype.card_unique] using rank_le_card_of_closure_range hf
  have hge : 1 ≤ Monoid.rank (Multiplicative (ZMod 3)) := by
    rw [le_rank_iff]
    intro S hS
    by_contra hlt
    push Not at hlt
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
    rw [hS0, Finset.coe_empty, Submonoid.closure_empty] at hS
    have hmem : Multiplicative.ofAdd (1 : ZMod 3) ∈ (⊥ : Submonoid _) := hS ▸ Submonoid.mem_top _
    have h01 : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd (Submonoid.mem_bot.mp hmem)
    exact absurd h01 (by decide)
  exact le_antisymm hle hge

end Monoid
