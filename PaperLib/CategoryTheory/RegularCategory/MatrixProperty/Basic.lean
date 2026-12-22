module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.RegularCategory.Basic

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.EffectiveEpi.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
import Mathlib.Data.ZMod.Basic

/-!
# Matrix Properties of Internal Relations

This module develops the categorical theory of extended matrices of variables and strict matrix
closedness properties of internal relations in finitely complete and regular categories, following
Janelidze and Hoefnagel–Jacqmin–Janelidze.

Given an extended matrix $M = [L \mid r]$ with $n$ rows, $m$ left columns, one right column, and
entries in $\mathrm{Fin}\ k$, a finitely complete category $C$ satisfies the matrix property $M$
(`PaperLib.CategoryTheory.ExtendedMatrix.HoldsIn`) if for every $n$-ary internal relation
$r : R \rightarrowtail \prod_{i} X_i$ and every row-wise interpretation
$f_i : \mathrm{Fin}\ k \to \mathrm{Hom}(S, X_i)$, whenever all $m$ induced left-column morphisms
$S \to \prod_i X_i$ factor through $r$ (`PaperLib.CategoryTheory.FactorsThrough`), the right-column
morphism also factors through $r$.

## Main declarations

- `PaperLib.CategoryTheory.FactorsThrough`: the cover relation $f \sqsubset g$ asserting that
  $f$ factors through $g$, together with mono cancellation and diagonal lifting along strong
  epimorphisms.
- `PaperLib.CategoryTheory.Regular.ofEquivalence`,
  `PaperLib.CategoryTheory.Regular.exists_strongEpi_factorsThrough_finset`: equivalence invariance
  of `CategoryTheory.Regular` and common regular-epimorphic refinement of finite families of regular
  epimorphisms.
- `PaperLib.CategoryTheory.piTwo`: the two-fold product projection
  $\prod_l X_l \to X_i \times X_j$.
- `PaperLib.CategoryTheory.ExtendedMatrix`, `PaperLib.CategoryTheory.RelMatrix`,
  `PaperLib.CategoryTheory.ExtendedMatrix.HoldsIn`, `PaperLib.CategoryTheory.RelMatrix.HoldsIn`:
  extended matrices of variables, bundled positive-dimension relation matrices, row-wise
  interpretations, and strict $M$-closedness of internal relations, with invariance under
  categorical equivalences, injective row selection, syntactic variable interpretations, and
  thinness.
- `PaperLib.CategoryTheory.ExtendedMatrix.maltsev`,
  `PaperLib.CategoryTheory.ExtendedMatrix.majority`,
  `PaperLib.CategoryTheory.ExtendedMatrix.arithmetical`,
  `PaperLib.CategoryTheory.IsMaltsevCategory`,
  `PaperLib.CategoryTheory.IsMajorityCategory`,
  `PaperLib.CategoryTheory.IsArithmeticalCategory`: the Mal'tsev, majority, and arithmetical
  matrices and categorical properties.
- `PaperLib.CategoryTheory.isArithmeticalCategory_iff`: a finitely complete category is
  arithmetical if and only if it is both a Mal'tsev category and a majority category, accompanied by
  separation witnesses on `Type u` and `GrpCat.{u}`.

## References

* Michael Hoefnagel, Pierre-Alain Jacqmin, *A note on the atomicity of arithmeticity*,
  arXiv:2401.06414 (2024) (source licensed under CC BY 4.0).
-/

public section

universe v v₁ v₂ u u₁ u₂

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.Limits

namespace CategoryTheory

/-! ### Cover relation, regular category utilities, and two-fold projections -/

section FactorsThrough

variable {C : Type u} [Category.{v} C]

/-- For morphisms `f : S ⟶ Z` and `g : R ⟶ Z` with common codomain, `FactorsThrough f g`
(written $f \sqsubset g$ in Janelidze's cover-relation notation) asserts that `f = h ≫ g` for some
morphism `h : S ⟶ R`. -/
@[expose]
def FactorsThrough {S R Z : C} (f : S ⟶ Z) (g : R ⟶ Z) : Prop :=
  ∃ h : S ⟶ R, h ≫ g = f

/-- Definitional unfolding of `PaperLib.CategoryTheory.FactorsThrough`. -/
theorem factorsThrough_def {S R Z : C} (f : S ⟶ Z) (g : R ⟶ Z) :
    FactorsThrough f g = (∃ h : S ⟶ R, h ≫ g = f) := rfl

/-- `FactorsThrough f g` holds if and only if there exists `h : S ⟶ R` with `h ≫ g = f`. -/
@[grind =]
theorem factorsThrough_iff {S R Z : C} (f : S ⟶ Z) (g : R ⟶ Z) :
    FactorsThrough f g ↔ ∃ h : S ⟶ R, h ≫ g = f := Iff.rfl

namespace FactorsThrough

/-- Reflexivity of `FactorsThrough`: every morphism factors through itself via the identity. -/
@[simp high] theorem refl {S Z : C} (f : S ⟶ Z) : FactorsThrough f f := ⟨𝟙 S, Category.id_comp f⟩

/-- Transitivity of `FactorsThrough`. -/
theorem trans {Q S R Z : C} {f : Q ⟶ Z} {g : S ⟶ Z} {k : R ⟶ Z}
    (hfg : FactorsThrough f g) (hgk : FactorsThrough g k) : FactorsThrough f k := by
  obtain ⟨u, rfl⟩ := hfg; obtain ⟨v, rfl⟩ := hgk; exact ⟨u ≫ v, Category.assoc u v k⟩

/-- Precomposing the left argument preserves `FactorsThrough`. -/
theorem comp_left {W S R Z : C} (k : W ⟶ S) {f : S ⟶ Z} {g : R ⟶ Z}
    (hf : FactorsThrough f g) : FactorsThrough (k ≫ f) g := by
  obtain ⟨h, rfl⟩ := hf; exact ⟨k ≫ h, Category.assoc k h g⟩

/-- Postcomposing both arguments with the same morphism preserves `FactorsThrough`. -/
theorem comp_right {S R Z W : C} {f : S ⟶ Z} {g : R ⟶ Z}
    (hf : FactorsThrough f g) (p : Z ⟶ W) : FactorsThrough (f ≫ p) (g ≫ p) := by
  obtain ⟨h, rfl⟩ := hf; exact ⟨h, (Category.assoc h g p).symm⟩

/-- Diagonal lifting for `FactorsThrough`: if `α : Q ⟶ S` is a strong epimorphism, `r : R ⟶ Z`
is a monomorphism, and `α ≫ y` factors through `r`, then `y` factors through `r`. -/
theorem of_strongEpi_comp {Q S R Z : C} (α : Q ⟶ S) [StrongEpi α]
    {y : S ⟶ Z} {r : R ⟶ Z} [Mono r] (h : FactorsThrough (α ≫ y) r) : FactorsThrough y r := by
  obtain ⟨u, hu⟩ := h; have sq : CommSq u α r y := ⟨hu⟩; exact ⟨sq.lift, sq.fac_right⟩

end FactorsThrough

/-- Every morphism factors through the identity on its codomain. -/
@[simp high] theorem factorsThrough_id_right {S Z : C} (f : S ⟶ Z) : FactorsThrough f (𝟙 Z) :=
  ⟨f, Category.comp_id f⟩

/-- Every morphism factors through any isomorphism with the same codomain. -/
theorem factorsThrough_of_isIso {S R Z : C} (f : S ⟶ Z) (g : R ⟶ Z) [IsIso g] :
    FactorsThrough f g := ⟨f ≫ inv g, by simp⟩

/-- Precomposing the left argument with an isomorphism preserves and reflects `FactorsThrough`. -/
theorem factorsThrough_iso_comp_iff {S' S R Z : C} (α : S' ⟶ S) [IsIso α]
    (f : S ⟶ Z) (g : R ⟶ Z) : FactorsThrough (α ≫ f) g ↔ FactorsThrough f g :=
  ⟨fun h ↦ by simpa [Category.assoc] using h.comp_left (inv α), fun h ↦ h.comp_left α⟩

/-- Precomposing the right argument with an isomorphism preserves and reflects `FactorsThrough`. -/
theorem factorsThrough_comp_iso_iff {S R R' Z : C} (f : S ⟶ Z) (α : R' ⟶ R) [IsIso α]
    (g : R ⟶ Z) : FactorsThrough f (α ≫ g) ↔ FactorsThrough f g :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨h ≫ α, by simpa [Category.assoc] using hh⟩,
    fun ⟨h, hh⟩ ↦ ⟨h ≫ inv α, by simp [Category.assoc, hh]⟩⟩

/-- Postcomposing with a monomorphism neither creates nor destroys factorizations. -/
@[simp high] theorem factorsThrough_comp_mono_iff {S R Z W : C} {f : S ⟶ Z} {g : R ⟶ Z}
    (m : Z ⟶ W) [Mono m] : FactorsThrough (f ≫ m) (g ≫ m) ↔ FactorsThrough f g :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨h, (cancel_mono m).mp (by simpa [Category.assoc] using hh)⟩,
    fun hf ↦ hf.comp_right m⟩

end FactorsThrough

namespace Regular

/-- Any category equivalent to a `Regular` category is itself `Regular`. -/
theorem ofEquivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [_root_.CategoryTheory.Regular C] (e : C ≌ D) : _root_.CategoryTheory.Regular D := by
  have hLim : HasFiniteLimits D :=
    ⟨fun J _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  refine { toHasFiniteLimits := hLim, hasCoequalizer_of_isKernelPair := ?_,
           regularEpiIsStableUnderBaseChange := ?_ }
  · intro X Y Z f g₁ g₂ hk
    have hcoeq : HasCoequalizer (e.inverse.map g₁) (e.inverse.map g₂) :=
      _root_.CategoryTheory.Regular.hasCoequalizer_of_isKernelPair (hk.map e.inverse)
    have hcomp : HasColimit (parallelPair (e.inverse.map g₁) (e.inverse.map g₂) ⋙ e.functor) :=
      ⟨⟨⟨_, isColimitOfPreserves e.functor
        (colimit.isColimit (parallelPair (e.inverse.map g₁) (e.inverse.map g₂)))⟩⟩⟩
    have iso : parallelPair g₁ g₂ ≅
        parallelPair (e.inverse.map g₁) (e.inverse.map g₂) ⋙ e.functor :=
      parallelPair.ext (e.counitIso.symm.app Z) (e.counitIso.symm.app X) (by simp) (by simp)
    exact hasColimit_of_iso iso
  · refine ⟨fun {X Y Y' S f g f' g'} sq hg ↦ ?_⟩
    rw [MorphismProperty.regularEpi_iff, isRegularEpi_iff_effectiveEpi] at hg ⊢
    have hg_inv : IsRegularEpi (e.inverse.map g) := by
      rw [isRegularEpi_iff_effectiveEpi]; infer_instance
    have hg'_inv : IsRegularEpi (e.inverse.map g') :=
      _root_.CategoryTheory.Regular.regularEpiIsStableUnderBaseChange.of_isPullback
        (sq.map e.inverse) (by simpa only [MorphismProperty.regularEpi_iff] using hg_inv)
    rw [isRegularEpi_iff_effectiveEpi] at hg'_inv
    exact e.inverse.effectiveEpi_of_map g' hg'_inv

/-- In a regular category, any finite family of regular epimorphisms `α i : Q i ⟶ S` (`i ∈ s`)
admits a common regular (hence strong) epimorphism `p : P ⟶ S` factoring through every `α i`
for `i ∈ s`. -/
theorem exists_strongEpi_factorsThrough_finset {C : Type u} [Category.{v} C]
    [_root_.CategoryTheory.Regular C]
    {ι : Type*} (s : Finset ι) {Q : ι → C} {S : C} (α : ∀ i, Q i ⟶ S)
    (hα : ∀ i ∈ s, IsRegularEpi (α i)) :
    ∃ (P : C) (p : P ⟶ S), IsRegularEpi p ∧ StrongEpi p ∧ ∀ i ∈ s, FactorsThrough p (α i) := by
  classical
  revert hα
  refine Finset.induction_on s ?_ ?_
  · exact fun _ ↦ ⟨S, 𝟙 S, inferInstance, inferInstance,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  · intro a s ha ih hα'
    obtain ⟨Ps, ps, _, hstr_s, hfac_s⟩ :=
      ih (fun i hi ↦ hα' i (Finset.mem_insert_of_mem hi))
    have hreg_a : IsRegularEpi (α a) := hα' a (Finset.mem_insert_self a s)
    let p : pullback (α a) ps ⟶ S := pullback.snd (α a) ps ≫ ps
    have hstr_p : StrongEpi p := strongEpi_comp (pullback.snd (α a) ps) ps
    have hreg_p : IsRegularEpi p := inferInstance
    refine ⟨pullback (α a) ps, p, hreg_p, hstr_p, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with hia | his
    · subst hia; exact ⟨pullback.fst (α i) ps, pullback.condition⟩
    · exact FactorsThrough.comp_left (pullback.snd (α a) ps) (hfac_s i his)

end Regular

section PiTwo

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {n : ℕ}

/-- The two-fold projection `(π i, π j) : ∏ᶜ X ⟶ X i ⨯ X j` from a finite product onto the binary
product of its `i`-th and `j`-th factors. -/
@[expose]
noncomputable def piTwo (X : Fin n → C) (i j : Fin n) : ∏ᶜ X ⟶ X i ⨯ X j :=
  Limits.prod.lift (Pi.π X i) (Pi.π X j)

/-- Definitional unfolding of `PaperLib.CategoryTheory.piTwo`. -/
theorem piTwo_def (X : Fin n → C) (i j : Fin n) :
    piTwo X i j = Limits.prod.lift (Pi.π X i) (Pi.π X j) := rfl

@[simp, reassoc, grind =] theorem piTwo_comp_fst (X : Fin n → C) (i j : Fin n) :
    piTwo X i j ≫ Limits.prod.fst = Pi.π X i := Limits.prod.lift_fst _ _

@[simp, reassoc, grind =] theorem piTwo_comp_snd (X : Fin n → C) (i j : Fin n) :
    piTwo X i j ≫ Limits.prod.snd = Pi.π X j := Limits.prod.lift_snd _ _

@[simp, reassoc, grind =] theorem pi_lift_piTwo {S : C} {X : Fin n → C}
    (f : ∀ l : Fin n, S ⟶ X l) (i j : Fin n) :
    Pi.lift f ≫ piTwo X i j = Limits.prod.lift (f i) (f j) := by ext <;> simp [piTwo]

/-- Symmetry of two-fold projection factorizations: if `y ≫ piTwo X i j` factors through
`r ≫ piTwo X i j`, then `y ≫ piTwo X j i` factors through `r ≫ piTwo X j i`. -/
theorem factorsThrough_piTwo_symm {S R : C} {X : Fin n → C} {y : S ⟶ ∏ᶜ X} {r : R ⟶ ∏ᶜ X}
    {i j : Fin n} (h : FactorsThrough (y ≫ piTwo X i j) (r ≫ piTwo X i j)) :
    FactorsThrough (y ≫ piTwo X j i) (r ≫ piTwo X j i) := by
  have hbr : piTwo X i j ≫ (Limits.prod.braiding (X i) (X j)).hom = piTwo X j i := by ext <;> simp
  have h' := h.comp_right (Limits.prod.braiding (X i) (X j)).hom
  rwa [Category.assoc, Category.assoc, hbr] at h'

/-- Diagonal specialization of two-fold projection factorizations: if `y ≫ piTwo X i j` factors
through `r ≫ piTwo X i j`, then `y ≫ piTwo X i i` factors through `r ≫ piTwo X i i`. -/
theorem factorsThrough_piTwo_diag {S R : C} {X : Fin n → C} {y : S ⟶ ∏ᶜ X} {r : R ⟶ ∏ᶜ X}
    {i j : Fin n} (h : FactorsThrough (y ≫ piTwo X i j) (r ≫ piTwo X i j)) :
    FactorsThrough (y ≫ piTwo X i i) (r ≫ piTwo X i i) := by
  have hdiag : piTwo X i j ≫ (Limits.prod.fst ≫ diag (X i)) = piTwo X i i := by ext <;> simp
  have h' := h.comp_right (Limits.prod.fst ≫ diag (X i))
  rwa [Category.assoc, Category.assoc, hdiag] at h'

end PiTwo

/-! ### Extended matrices of variables and strict `M`-closedness -/

/-- An extended matrix of variables with `n` rows, `m` left columns, and one right column, whose
entries take values in the variable alphabet `Fin k`. -/
@[ext]
structure ExtendedMatrix (n m k : ℕ) where
  /-- The `n × m` left submatrix of variable indices. -/
  left : Fin n → Fin m → Fin k
  /-- The `n × 1` right column of variable indices. -/
  right : Fin n → Fin k

namespace ExtendedMatrix

/-- Any extended matrix with at least one row has at least one variable (`0 < k`). -/
theorem vars_pos {n m k : ℕ} (M : ExtendedMatrix n m k) (hn : 0 < n) : 0 < k :=
  (M.right ⟨0, hn⟩).pos

/-- The `j`-th left column of an extended matrix `M`. -/
@[expose]
def leftCol {n m k : ℕ} (M : ExtendedMatrix n m k) (j : Fin m) : Fin n → Fin k :=
  fun i ↦ M.left i j

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.leftCol`. -/
theorem leftCol_def {n m k : ℕ} (M : ExtendedMatrix n m k) (j : Fin m) :
    M.leftCol j = fun i ↦ M.left i j := rfl

@[simp, grind =] theorem leftCol_apply {n m k : ℕ} (M : ExtendedMatrix n m k) (j : Fin m)
    (i : Fin n) : M.leftCol j i = M.left i j := rfl

/-- Extended matrix obtained by reindexing/selecting rows of `M` along `s : Fin n' → Fin n`. -/
@[expose]
def selectRows {n n' m k : ℕ} (M : ExtendedMatrix n m k) (s : Fin n' → Fin n) :
    ExtendedMatrix n' m k := ⟨fun i j ↦ M.left (s i) j, fun i ↦ M.right (s i)⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.selectRows`. -/
theorem selectRows_def {n n' m k : ℕ} (M : ExtendedMatrix n m k) (s : Fin n' → Fin n) :
    M.selectRows s = ⟨fun i j ↦ M.left (s i) j, fun i ↦ M.right (s i)⟩ := rfl

@[simp, grind =] theorem selectRows_left {n n' m k : ℕ} (M : ExtendedMatrix n m k)
    (s : Fin n' → Fin n) (i : Fin n') (j : Fin m) :
    (M.selectRows s).left i j = M.left (s i) j := rfl

@[simp, grind =] theorem selectRows_right {n n' m k : ℕ} (M : ExtendedMatrix n m k)
    (s : Fin n' → Fin n) (i : Fin n') : (M.selectRows s).right i = M.right (s i) := rfl

/-- The two-row extended matrix formed by selecting rows `i` and `j` of `M`. -/
@[expose]
def twoRow {n m k : ℕ} (M : ExtendedMatrix n m k) (i j : Fin n) : ExtendedMatrix 2 m k :=
  M.selectRows ![i, j]

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.twoRow`. -/
theorem twoRow_def {n m k : ℕ} (M : ExtendedMatrix n m k) (i j : Fin n) :
    M.twoRow i j = M.selectRows ![i, j] := rfl

@[simp, grind =] theorem twoRow_left_zero {n m k : ℕ} (M : ExtendedMatrix n m k) (i j : Fin n)
    (l : Fin m) : (M.twoRow i j).left 0 l = M.left i l := rfl

@[simp, grind =] theorem twoRow_left_one {n m k : ℕ} (M : ExtendedMatrix n m k) (i j : Fin n)
    (l : Fin m) : (M.twoRow i j).left 1 l = M.left j l := rfl

@[simp, grind =] theorem twoRow_right_zero {n m k : ℕ} (M : ExtendedMatrix n m k) (i j : Fin n) :
    (M.twoRow i j).right 0 = M.right i := rfl

@[simp, grind =] theorem twoRow_right_one {n m k : ℕ} (M : ExtendedMatrix n m k) (i j : Fin n) :
    (M.twoRow i j).right 1 = M.right j := rfl

section Interpretation

variable {n m k : ℕ} (M : ExtendedMatrix n m k) {C : Type u} [Category.{v} C]

/-- Morphism `S ⟶ ∏ᶜ X` representing the `j`-th left column of `M` under a row-wise interpretation
`f : ∀ i, Fin k → (S ⟶ X i)`. -/
@[expose]
noncomputable def interpLeftCol [HasFiniteProducts C] {S : C} {X : Fin n → C}
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i)) (j : Fin m) : S ⟶ ∏ᶜ X :=
  Pi.lift fun i ↦ f i (M.left i j)

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.interpLeftCol`. -/
theorem interpLeftCol_def [HasFiniteProducts C] {S : C} {X : Fin n → C}
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i)) (j : Fin m) :
    M.interpLeftCol f j = Pi.lift fun i ↦ f i (M.left i j) := rfl

@[simp, reassoc, grind =]
theorem interpLeftCol_π [HasFiniteProducts C] {S : C} {X : Fin n → C}
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i)) (j : Fin m) (i : Fin n) :
    M.interpLeftCol f j ≫ Pi.π X i = f i (M.left i j) := by simp [interpLeftCol]

/-- Morphism `S ⟶ ∏ᶜ X` representing the right column of `M` under a row-wise interpretation
`f : ∀ i, Fin k → (S ⟶ X i)`. -/
@[expose]
noncomputable def interpRightCol [HasFiniteProducts C] {S : C} {X : Fin n → C}
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i)) : S ⟶ ∏ᶜ X :=
  Pi.lift fun i ↦ f i (M.right i)

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.interpRightCol`. -/
theorem interpRightCol_def [HasFiniteProducts C] {S : C} {X : Fin n → C}
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i)) :
    M.interpRightCol f = Pi.lift fun i ↦ f i (M.right i) := rfl

@[simp, reassoc, grind =]
theorem interpRightCol_π [HasFiniteProducts C] {S : C} {X : Fin n → C}
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i)) (i : Fin n) :
    M.interpRightCol f ≫ Pi.π X i = f i (M.right i) := by simp [interpRightCol]

/-- A finitely complete category `C` satisfies the matrix property `M` (`M.HoldsIn C`) if every
internal `n`-ary relation `r : R ⟶ ∏ᶜ X` (`[Mono r]`) is strictly `M`-closed: whenever all `m`
interpreted left columns of a row-wise interpretation `f` factor through `r`, the interpreted
right column also factors through `r`. -/
@[expose]
def HoldsIn (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  ∀ ⦃X : Fin n → C⦄ ⦃R : C⦄ (r : R ⟶ ∏ᶜ X) [Mono r] ⦃S : C⦄
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i)),
    (∀ j : Fin m, FactorsThrough (M.interpLeftCol f j) r) →
      FactorsThrough (M.interpRightCol f) r

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.HoldsIn`. -/
theorem holdsIn_def (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    M.HoldsIn C =
      ∀ ⦃X : Fin n → C⦄ ⦃R : C⦄ (r : R ⟶ ∏ᶜ X) [Mono r] ⦃S : C⦄
        (f : ∀ i : Fin n, Fin k → (S ⟶ X i)),
        (∀ j : Fin m, FactorsThrough (M.interpLeftCol f j) r) →
          FactorsThrough (M.interpRightCol f) r := rfl

/-- Logical characterization of `PaperLib.CategoryTheory.ExtendedMatrix.HoldsIn`. -/
@[grind =] theorem holdsIn_iff (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    M.HoldsIn C ↔
      ∀ ⦃X : Fin n → C⦄ ⦃R : C⦄ (r : R ⟶ ∏ᶜ X) [Mono r] ⦃S : C⦄
        (f : ∀ i : Fin n, Fin k → (S ⟶ X i)),
        (∀ j : Fin m, FactorsThrough (M.interpLeftCol f j) r) →
          FactorsThrough (M.interpRightCol f) r := Iff.rfl

end Interpretation

section StructuralInvariance

/-- Elimination of `M.HoldsIn C` on any chosen product limit fan `c : Fan X` (`IsLimit c`),
allowing callers to apply strict `M`-closedness directly on `X₀ ⨯ X₁` or any custom product cone
without manually transporting along `c.pt ≅ ∏ᶜ X`. -/
theorem HoldsIn.factorsThrough_of_isLimit {n m k : ℕ} {M : ExtendedMatrix n m k}
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] (hM : M.HoldsIn C)
    {X : Fin n → C} {c : Fan X} (hc : IsLimit c)
    {R : C} (r : R ⟶ c.pt) [Mono r] {S : C}
    (f : ∀ i : Fin n, Fin k → (S ⟶ X i))
    {leftHom : Fin m → (S ⟶ c.pt)} {rightHom : S ⟶ c.pt}
    (hleft : ∀ j i, leftHom j ≫ c.proj i = f i (M.left i j))
    (hright : ∀ i, rightHom ≫ c.proj i = f i (M.right i))
    (hr : ∀ j : Fin m, FactorsThrough (leftHom j) r) :
    FactorsThrough rightHom r := by
  let iso : c.pt ≅ ∏ᶜ X := hc.conePointUniqueUpToIso (limit.isLimit (Discrete.functor X))
  have hiso_π (i : Fin n) : iso.hom ≫ Pi.π X i = c.proj i :=
    hc.conePointUniqueUpToIso_hom_comp (limit.isLimit (Discrete.functor X)) ⟨i⟩
  have hleft_eq (j : Fin m) : leftHom j ≫ iso.hom = M.interpLeftCol f j := by
    ext i; rw [Category.assoc, hiso_π, hleft, interpLeftCol_π]
  have hright_eq : rightHom ≫ iso.hom = M.interpRightCol f := by
    ext i; rw [Category.assoc, hiso_π, hright, interpRightCol_π]
  have hr' : ∀ j : Fin m, FactorsThrough (M.interpLeftCol f j) (r ≫ iso.hom) := fun j ↦ by
    rw [← hleft_eq j]; exact (hr j).comp_right iso.hom
  have hout := hM (r ≫ iso.hom) f hr'
  rwa [← hright_eq, factorsThrough_comp_mono_iff] at hout

/-- Strict `M`-closedness transfers along any equivalence of finitely complete categories. -/
theorem HoldsIn.of_equivalence {n m k : ℕ} {M : ExtendedMatrix n m k}
    {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
    {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
    (e : C ≌ D) (hC : M.HoldsIn C) : M.HoldsIn D := by
  intro X R r _ S f hr
  let hc : IsLimit (Fan.mk (e.inverse.obj (∏ᶜ X)) fun i ↦ e.inverse.map (Pi.π X i)) :=
    isLimitOfHasProductOfPreservesLimit e.inverse X
  have hr_map : ∀ j : Fin m,
      FactorsThrough (e.inverse.map (M.interpLeftCol f j)) (e.inverse.map r) := fun j ↦ by
    obtain ⟨u, hu⟩ := hr j
    exact ⟨e.inverse.map u, by rw [← e.inverse.map_comp, hu]⟩
  have hout : FactorsThrough (e.inverse.map (M.interpRightCol f)) (e.inverse.map r) :=
    hC.factorsThrough_of_isLimit hc (e.inverse.map r) (fun i v ↦ e.inverse.map (f i v))
      (fun j i ↦ by
        change e.inverse.map _ ≫ e.inverse.map (Pi.π X i) = _
        rw [← e.inverse.map_comp, interpLeftCol_π])
      (fun i ↦ by
        change e.inverse.map _ ≫ e.inverse.map (Pi.π X i) = _
        rw [← e.inverse.map_comp, interpRightCol_π])
      hr_map
  obtain ⟨w, hw⟩ := hout
  exact ⟨e.inverse.preimage w, e.inverse.map_injective (by simpa using hw)⟩

/-- Equivalent finitely complete categories satisfy the exact same extended matrix properties. -/
theorem holdsIn_iff_of_equivalence {n m k : ℕ} (M : ExtendedMatrix n m k)
    {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
    {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
    (e : C ≌ D) : M.HoldsIn C ↔ M.HoldsIn D :=
  ⟨HoldsIn.of_equivalence e, HoldsIn.of_equivalence e.symm⟩

/-- Selecting rows of `M` along an injective map `s : Fin n' → Fin n` preserves `HoldsIn C`
(padding unselected coordinates by the terminal object `⊤_ C`). -/
theorem HoldsIn.selectRows_of_injective {n n' m k : ℕ} {M : ExtendedMatrix n m k}
    {s : Fin n' → Fin n} (hs : Function.Injective s)
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] (hC : M.HoldsIn C) :
    (M.selectRows s).HoldsIn C := by
  classical
  intro X R r _ S f hr
  let Y : Fin n → C := fun b ↦ if h : ∃ a : Fin n', s a = b then X h.choose else ⊤_ C
  let proj : ∀ b : Fin n, ∏ᶜ X ⟶ Y b := fun b ↦
    if h : ∃ a : Fin n', s a = b then
      Pi.π X h.choose ≫ eqToHom (by simp [Y, h])
    else
      terminal.from (∏ᶜ X) ≫ eqToHom (by simp [Y, h])
  have hex (a : Fin n') : ∃ a', s a' = s a := ⟨a, rfl⟩
  have hchoose (a : Fin n') : (hex a).choose = a := hs (hex a).choose_spec
  have hYa (a : Fin n') : Y (s a) = X a := by simp only [Y, hex a, ↓reduceDIte, hchoose a]
  have hπ_eq {x y : Fin n'} (hxy : x = y) :
      Pi.π X x = Pi.π X y ≫ eqToHom (congr_arg X hxy.symm) := by cases hxy; simp
  have hf_eq {x y : Fin n'} (hxy : x = y) (v : Fin k) :
      f x v = f y v ≫ eqToHom (congr_arg X hxy.symm) := by cases hxy; simp
  have hproja (a : Fin n') : proj (s a) = Pi.π X a ≫ eqToHom (hYa a).symm := by
    dsimp only [proj]; simp only [hex a, ↓reduceDIte, hπ_eq (hchoose a), Category.assoc,
      eqToHom_trans]
  let c : Fan Y := Fan.mk (∏ᶜ X) proj
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun t ↦ Pi.lift fun a ↦ t.proj (s a) ≫ eqToHom (hYa a))
    (fun t b ↦ by
      change Pi.lift _ ≫ proj b = t.proj b
      by_cases h : ∃ a : Fin n', s a = b
      · obtain ⟨a, rfl⟩ := h; rw [hproja a]; simp
      · rw [← cancel_mono (eqToHom (show Y b = ⊤_ C by simp [Y, h]))]; apply terminal.hom_ext)
    (fun t u hu ↦ Pi.hom_ext _ _ fun a ↦ (cancel_mono (eqToHom (hYa a).symm)).mp <| by
      have hua : u ≫ proj (s a) = t.proj (s a) := hu (s a)
      rw [Category.assoc, ← hproja a, hua]; simp)
  let fY : ∀ b : Fin n, Fin k → (S ⟶ Y b) := fun b v ↦
    if h : ∃ a : Fin n', s a = b then
      f h.choose v ≫ eqToHom (by simp [Y, h])
    else
      terminal.from S ≫ eqToHom (by simp [Y, h])
  have hfYa (a : Fin n') (v : Fin k) : fY (s a) v = f a v ≫ eqToHom (hYa a).symm := by
    dsimp only [fY]; simp only [hex a, ↓reduceDIte, hf_eq (hchoose a) v, Category.assoc,
      eqToHom_trans]
  refine hC.factorsThrough_of_isLimit hc r fY ?_ ?_ hr
  · intro j b
    change (M.selectRows s).interpLeftCol f j ≫ proj b = fY b (M.left b j)
    by_cases h : ∃ a : Fin n', s a = b
    · obtain ⟨a, rfl⟩ := h; rw [hproja a, hfYa a, ← Category.assoc, interpLeftCol_π,
        selectRows_left]
    · rw [← cancel_mono (eqToHom (show Y b = ⊤_ C by simp [Y, h]))]; apply terminal.hom_ext
  · intro b
    change (M.selectRows s).interpRightCol f ≫ proj b = fY b (M.right b)
    by_cases h : ∃ a : Fin n', s a = b
    · obtain ⟨a, rfl⟩ := h; rw [hproja a, hfYa a, ← Category.assoc, interpRightCol_π,
        selectRows_right]
    · rw [← cancel_mono (eqToHom (show Y b = ⊤_ C by simp [Y, h]))]; apply terminal.hom_ext

/-- Syntactic variable-interpretation criterion: if a row-wise variable map `σ` sends every left
column of `M` to some left column of `N` and sends the right column of `M` to the right column of
`N`, then `M.HoldsIn C` implies `N.HoldsIn C`. -/
theorem HoldsIn.of_syntacticInterp {n m k m' k' : ℕ} {M : ExtendedMatrix n m k}
    {N : ExtendedMatrix n m' k'} (σ : Fin n → Fin k → Fin k')
    (hleft : ∀ j : Fin m, ∃ j' : Fin m', ∀ i : Fin n, σ i (M.left i j) = N.left i j')
    (hright : ∀ i : Fin n, σ i (M.right i) = N.right i)
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] (hM : M.HoldsIn C) :
    N.HoldsIn C := by
  intro X R r _ S f hr
  let f' : ∀ i : Fin n, Fin k → (S ⟶ X i) := fun i v ↦ f i (σ i v)
  have hcol (j : Fin m) : FactorsThrough (M.interpLeftCol f' j) r := by
    obtain ⟨j', hj'⟩ := hleft j
    have heq : M.interpLeftCol f' j = N.interpLeftCol f j' := by ext i; simp [f', hj' i]
    rw [heq]; exact hr j'
  have hrout : M.interpRightCol f' = N.interpRightCol f := by ext i; simp [f', hright i]
  rw [← hrout]; exact hM r f' hcol

/-- Every extended matrix with at least one left column (`0 < m`) holds in every finitely complete
thin (preorder) category. -/
theorem holdsIn_of_isThin {n m k : ℕ} (M : ExtendedMatrix n m k) (hm : 0 < m)
    (C : Type u) [Category.{v} C] [HasFiniteLimits C] [Quiver.IsThin C] :
    M.HoldsIn C := by
  intro X R r _ S f hr
  obtain ⟨u, _⟩ := hr ⟨0, hm⟩
  exact ⟨u, Subsingleton.elim _ _⟩

/-- When `m = 0` and `0 < n`, a finitely complete category `C` satisfies `M : ExtendedMatrix n 0 k`
if and only if `C` is thin (`Quiver.IsThin C`) and every object of `C` is isomorphic to the
terminal object `⊤_ C`. -/
theorem holdsIn_zero_leftCols_iff {n k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n 0 k)
    (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    M.HoldsIn C ↔ Quiver.IsThin C ∧ ∀ X : C, Nonempty (X ≅ ⊤_ C) := by
  refine ⟨fun hM ↦ ?_, fun ⟨_, hterm⟩ ↦ ?_⟩
  · have hthin : Quiver.IsThin C := fun A B ↦ ⟨fun u v ↦ by
      let X : Fin n → C := fun i ↦ if i.val = 0 then A else ⊤_ C
      have hX0 : X ⟨0, hn⟩ = A := by simp [X]
      let e : equalizer u v ⟶ A := equalizer.ι u v
      let rComp (i : Fin n) : equalizer u v ⟶ X i :=
        if h : i.val = 0 then e ≫ eqToHom (by simp [X, h])
        else terminal.from (equalizer u v) ≫ eqToHom (by simp [X, h])
      let r : equalizer u v ⟶ ∏ᶜ X := Pi.lift rComp
      have hrπ0 : r ≫ Pi.π X ⟨0, hn⟩ ≫ eqToHom hX0 = e := by
        simp [r, rComp, Category.assoc]
      have : Mono r := mono_of_mono_fac hrπ0
      let f (i : Fin n) (_ : Fin k) : A ⟶ X i :=
        if h : i.val = 0 then eqToHom (by simp [X, h])
        else terminal.from A ≫ eqToHom (by simp [X, h])
      obtain ⟨h, hh⟩ := hM r f (fun j ↦ Fin.elim0 j)
      have hh0 : h ≫ r ≫ Pi.π X ⟨0, hn⟩ ≫ eqToHom hX0 =
          M.interpRightCol f ≫ Pi.π X ⟨0, hn⟩ ≫ eqToHom hX0 := by
        simpa [Category.assoc] using hh =≫ (Pi.π X ⟨0, hn⟩ ≫ eqToHom hX0)
      have hright0 : M.interpRightCol f ≫ Pi.π X ⟨0, hn⟩ ≫ eqToHom hX0 = 𝟙 A := by
        rw [← Category.assoc, ExtendedMatrix.interpRightCol_π]
        simp [f]
      rw [hrπ0, hright0] at hh0
      have hu := congrArg (h ≫ ·) (equalizer.condition u v)
      rw [← Category.assoc, ← Category.assoc, hh0, Category.id_comp, Category.id_comp] at hu
      exact hu⟩
    refine ⟨hthin, fun R ↦ ?_⟩
    let X : Fin n → C := fun _ ↦ ⊤_ C
    let r : R ⟶ ∏ᶜ X := Pi.lift fun _ ↦ terminal.from R
    have : Mono r := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let f (i : Fin n) (_ : Fin k) : ⊤_ C ⟶ X i := terminal.from (⊤_ C)
    obtain ⟨s, _⟩ := hM r f (fun j ↦ Fin.elim0 j)
    exact ⟨{ hom := terminal.from R, inv := s
             hom_inv_id := Subsingleton.elim _ _
             inv_hom_id := Subsingleton.elim _ _ }⟩
  · intro X R _ _ S f _
    obtain ⟨isoR⟩ := hterm R
    exact ⟨terminal.from S ≫ isoR.inv, Subsingleton.elim _ _⟩

end StructuralInvariance

end ExtendedMatrix

/-- Bundled extended matrix of variables of arbitrary positive row count and positive variable
alphabet size (`matr` in Hoefnagel–Jacqmin–Janelidze). -/
structure RelMatrix where
  /-- Number of rows `n`. -/
  rows : ℕ
  /-- Number of left columns `m`. -/
  leftCols : ℕ
  /-- Number of variables `k`. -/
  vars : ℕ
  /-- Positivity of the row count (`0 < n`). -/
  rows_pos : 0 < rows
  /-- Positivity of the variable alphabet size (`0 < k`). -/
  vars_pos : 0 < vars
  /-- Underlying `ExtendedMatrix rows leftCols vars`. -/
  matrix : ExtendedMatrix rows leftCols vars

namespace RelMatrix

/-- Bundle an `ExtendedMatrix n m k` with `0 < n` into a `RelMatrix`. -/
@[expose]
def ofExtended {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) : RelMatrix :=
  ⟨n, m, k, hn, M.vars_pos hn, M⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.RelMatrix.ofExtended`. -/
theorem ofExtended_def {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    ofExtended hn M = ⟨n, m, k, hn, M.vars_pos hn, M⟩ := rfl

@[simp, grind =] theorem ofExtended_rows {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    (ofExtended hn M).rows = n := rfl

@[simp, grind =] theorem ofExtended_leftCols {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    (ofExtended hn M).leftCols = m := rfl

@[simp, grind =] theorem ofExtended_vars {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    (ofExtended hn M).vars = k := rfl

@[simp, grind =] theorem ofExtended_matrix {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    (ofExtended hn M).matrix = M := rfl

/-- Two-row `RelMatrix` obtained by selecting rows `i` and `j` of `M`. -/
@[expose]
def twoRow (M : RelMatrix) (i j : Fin M.rows) : RelMatrix :=
  ⟨2, M.leftCols, M.vars, Nat.zero_lt_two, M.vars_pos, M.matrix.twoRow i j⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.RelMatrix.twoRow`. -/
theorem twoRow_def (M : RelMatrix) (i j : Fin M.rows) :
    M.twoRow i j = ⟨2, M.leftCols, M.vars, Nat.zero_lt_two, M.vars_pos, M.matrix.twoRow i j⟩ := rfl

@[simp, grind =] theorem twoRow_rows (M : RelMatrix) (i j : Fin M.rows) :
    (M.twoRow i j).rows = 2 := rfl

@[simp, grind =] theorem twoRow_leftCols (M : RelMatrix) (i j : Fin M.rows) :
    (M.twoRow i j).leftCols = M.leftCols := rfl

@[simp, grind =] theorem twoRow_vars (M : RelMatrix) (i j : Fin M.rows) :
    (M.twoRow i j).vars = M.vars := rfl

@[simp, grind =] theorem twoRow_matrix (M : RelMatrix) (i j : Fin M.rows) :
    (M.twoRow i j).matrix = M.matrix.twoRow i j := rfl

/-- Strict `M`-closedness of internal relations in `C` for a bundled `RelMatrix`. -/
@[expose]
def HoldsIn (M : RelMatrix) (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  M.matrix.HoldsIn C

/-- Definitional unfolding of `PaperLib.CategoryTheory.RelMatrix.HoldsIn`. -/
theorem holdsIn_def (M : RelMatrix) (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    M.HoldsIn C = M.matrix.HoldsIn C := rfl

@[simp, grind =] theorem holdsIn_iff (M : RelMatrix) (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] : M.HoldsIn C ↔ M.matrix.HoldsIn C := Iff.rfl

end RelMatrix

/-! ### Mal'tsev, majority, and arithmetical matrices and categories -/

namespace ExtendedMatrix

/-- The $2 \times (3 + 1)$ Mal'tsev matrix $\mathsf{Mal} = \begin{bmatrix} 0 & 1 & 1 \mid 0 \\
1 & 1 & 0 \mid 0 \end{bmatrix}$ encoding difunctionality of binary internal relations. -/
@[expose]
def maltsev : ExtendedMatrix 2 3 2 := ⟨![![0, 1, 1], ![1, 1, 0]], ![0, 0]⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.maltsev`. -/
theorem maltsev_def : maltsev = ⟨![![0, 1, 1], ![1, 1, 0]], ![0, 0]⟩ := rfl

@[simp, grind =] theorem maltsev_left : maltsev.left = ![![0, 1, 1], ![1, 1, 0]] := rfl

@[simp, grind =] theorem maltsev_right : maltsev.right = ![0, 0] := rfl

/-- The $3 \times (3 + 1)$ majority matrix $\mathsf{Maj} = \begin{bmatrix} 0 & 0 & 1 \mid 0 \\
0 & 1 & 0 \mid 0 \\ 1 & 0 & 0 \mid 0 \end{bmatrix}$. -/
@[expose]
def majority : ExtendedMatrix 3 3 2 := ⟨![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.majority`. -/
theorem majority_def : majority = ⟨![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩ := rfl

@[simp, grind =] theorem majority_left : majority.left = ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] :=
  rfl

@[simp, grind =] theorem majority_right : majority.right = ![0, 0, 0] := rfl

/-- The $3 \times (3 + 1)$ arithmetical matrix $\mathsf{Ari} = \begin{bmatrix} 0 & 1 & 1 \mid 0 \\
1 & 1 & 0 \mid 0 \\ 0 & 1 & 0 \mid 0 \end{bmatrix}$. -/
@[expose]
def arithmetical : ExtendedMatrix 3 3 2 := ⟨![![0, 1, 1], ![1, 1, 0], ![0, 1, 0]], ![0, 0, 0]⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExtendedMatrix.arithmetical`. -/
theorem arithmetical_def :
    arithmetical = ⟨![![0, 1, 1], ![1, 1, 0], ![0, 1, 0]], ![0, 0, 0]⟩ := rfl

@[simp, grind =] theorem arithmetical_left :
    arithmetical.left = ![![0, 1, 1], ![1, 1, 0], ![0, 1, 0]] := rfl

@[simp, grind =] theorem arithmetical_right : arithmetical.right = ![0, 0, 0] := rfl

end ExtendedMatrix

namespace RelMatrix

/-- Bundled `RelMatrix` version of `ExtendedMatrix.maltsev`. -/
@[expose]
def maltsev : RelMatrix := ofExtended Nat.zero_lt_two ExtendedMatrix.maltsev

/-- Definitional unfolding of `PaperLib.CategoryTheory.RelMatrix.maltsev`. -/
theorem maltsev_def : maltsev = ofExtended Nat.zero_lt_two ExtendedMatrix.maltsev := rfl

@[simp, grind =] theorem maltsev_matrix : maltsev.matrix = ExtendedMatrix.maltsev := rfl

/-- Bundled `RelMatrix` version of `ExtendedMatrix.majority`. -/
@[expose]
def majority : RelMatrix := ofExtended (by decide) ExtendedMatrix.majority

/-- Definitional unfolding of `PaperLib.CategoryTheory.RelMatrix.majority`. -/
theorem majority_def : majority = ofExtended (by decide) ExtendedMatrix.majority := rfl

@[simp, grind =] theorem majority_matrix : majority.matrix = ExtendedMatrix.majority := rfl

/-- Bundled `RelMatrix` version of `ExtendedMatrix.arithmetical`. -/
@[expose]
def arithmetical : RelMatrix := ofExtended (by decide) ExtendedMatrix.arithmetical

/-- Definitional unfolding of `PaperLib.CategoryTheory.RelMatrix.arithmetical`. -/
theorem arithmetical_def : arithmetical = ofExtended (by decide) ExtendedMatrix.arithmetical := rfl

@[simp, grind =] theorem arithmetical_matrix :
    arithmetical.matrix = ExtendedMatrix.arithmetical := rfl

end RelMatrix

/-- A finitely complete category `C` is a Mal'tsev category if every internal binary relation is
difunctional, i.e., `ExtendedMatrix.maltsev.HoldsIn C`. -/
@[expose]
def IsMaltsevCategory (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  ExtendedMatrix.maltsev.HoldsIn C

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsMaltsevCategory`. -/
theorem isMaltsevCategory_def (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsMaltsevCategory C = ExtendedMatrix.maltsev.HoldsIn C := rfl

@[simp, grind =] theorem isMaltsevCategory_iff (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] : IsMaltsevCategory C ↔ ExtendedMatrix.maltsev.HoldsIn C := Iff.rfl

/-- Difunctionality on binary products `A ⨯ B` in a Mal'tsev category: if `(u₀, v₁)`, `(u₁, v₁)`,
and `(u₁, v₀)` factor through a monomorphism `r : R ⟶ A ⨯ B`, then `(u₀, v₀)` factors through `r`.
-/
theorem IsMaltsevCategory.factorsThrough_prod {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (hC : IsMaltsevCategory C) {A B R S : C} (r : R ⟶ A ⨯ B) [Mono r]
    {u₀ u₁ : S ⟶ A} {v₀ v₁ : S ⟶ B}
    (h₁ : FactorsThrough (Limits.prod.lift u₀ v₁) r)
    (h₂ : FactorsThrough (Limits.prod.lift u₁ v₁) r)
    (h₃ : FactorsThrough (Limits.prod.lift u₁ v₀) r) :
    FactorsThrough (Limits.prod.lift u₀ v₀) r := by
  rw [isMaltsevCategory_iff] at hC
  let X : Fin 2 → C := fun i ↦ match i with | 0 => A | 1 => B
  let proj : ∀ i : Fin 2, A ⨯ B ⟶ X i := fun i ↦
    match i with | 0 => Limits.prod.fst | 1 => Limits.prod.snd
  let c : Fan X := Fan.mk (A ⨯ B) proj
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun s ↦ Limits.prod.lift (s.proj 0) (s.proj 1))
    (fun s i ↦ by fin_cases i <;> simp [c, proj])
    (fun s m hm ↦ Limits.prod.hom_ext
      (by simpa [c, proj] using hm 0) (by simpa [c, proj] using hm 1))
  let f : ∀ i : Fin 2, Fin 2 → (S ⟶ X i) := fun i ↦
    match i with | 0 => ![u₀, u₁] | 1 => ![v₀, v₁]
  let leftHom : Fin 3 → (S ⟶ c.pt) :=
    ![Limits.prod.lift u₀ v₁, Limits.prod.lift u₁ v₁, Limits.prod.lift u₁ v₀]
  exact hC.factorsThrough_of_isLimit hc r f (leftHom := leftHom)
    (rightHom := (Limits.prod.lift u₀ v₀ : S ⟶ A ⨯ B))
    (fun j i ↦ by fin_cases i <;> fin_cases j <;> simp [c, proj, f, leftHom])
    (fun i ↦ by fin_cases i <;> simp [c, proj, f])
    (fun j ↦ match j with | 0 => h₁ | 1 => h₂ | 2 => h₃)

/-- A finitely complete category is a Mal'tsev category if and only if every binary internal
relation `r : R ⟶ A ⨯ B` is difunctional. -/
theorem isMaltsevCategory_iff_difunctional (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsMaltsevCategory C ↔
      ∀ ⦃A B R : C⦄ (r : R ⟶ A ⨯ B) [Mono r] ⦃S : C⦄ {u₀ u₁ : S ⟶ A} {v₀ v₁ : S ⟶ B},
        FactorsThrough (Limits.prod.lift u₀ v₁) r →
        FactorsThrough (Limits.prod.lift u₁ v₁) r →
        FactorsThrough (Limits.prod.lift u₁ v₀) r →
        FactorsThrough (Limits.prod.lift u₀ v₀) r := by
  refine ⟨fun hC A B R r _ S u₀ u₁ v₀ v₁ h₁ h₂ h₃ ↦ hC.factorsThrough_prod r h₁ h₂ h₃, fun h ↦ ?_⟩
  rw [isMaltsevCategory_iff]
  intro X R r _ S f hr
  let inv : X 0 ⨯ X 1 ⟶ ∏ᶜ X := Pi.lift fun i ↦
    match i with | 0 => Limits.prod.fst | 1 => Limits.prod.snd
  have hiso : IsIso (piTwo X 0 1) := ⟨⟨inv, by
    ext i; fin_cases i <;> simp [inv], by ext <;> simp [inv]⟩⟩
  have hcol (j : Fin 3) := (hr j).comp_right (piTwo X 0 1)
  have h₀ : FactorsThrough (Limits.prod.lift (f 0 0) (f 1 1)) (r ≫ piTwo X 0 1) := by
    simpa [ExtendedMatrix.interpLeftCol] using hcol 0
  have h₁ : FactorsThrough (Limits.prod.lift (f 0 1) (f 1 1)) (r ≫ piTwo X 0 1) := by
    simpa [ExtendedMatrix.interpLeftCol] using hcol 1
  have h₂ : FactorsThrough (Limits.prod.lift (f 0 1) (f 1 0)) (r ≫ piTwo X 0 1) := by
    simpa [ExtendedMatrix.interpLeftCol] using hcol 2
  have hout := h (r ≫ piTwo X 0 1) h₀ h₁ h₂
  have hright : ExtendedMatrix.maltsev.interpRightCol f ≫ piTwo X 0 1 =
      Limits.prod.lift (f 0 0) (f 1 0) := by simp [ExtendedMatrix.interpRightCol]
  rw [← hright, factorsThrough_comp_mono_iff] at hout
  exact hout

/-- A finitely complete category `C` is a majority category if every ternary internal relation is
strictly `Maj`-closed (`ExtendedMatrix.majority.HoldsIn C`). -/
@[expose]
def IsMajorityCategory (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  ExtendedMatrix.majority.HoldsIn C

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsMajorityCategory`. -/
theorem isMajorityCategory_def (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsMajorityCategory C = ExtendedMatrix.majority.HoldsIn C := rfl

@[simp, grind =] theorem isMajorityCategory_iff (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] : IsMajorityCategory C ↔ ExtendedMatrix.majority.HoldsIn C := Iff.rfl

/-- A finitely complete category `C` is an arithmetical category (in the sense of
Hoefnagel–Jacqmin–Janelidze) if every ternary internal relation is strictly `Ari`-closed
(`ExtendedMatrix.arithmetical.HoldsIn C`). -/
@[expose]
def IsArithmeticalCategory (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  ExtendedMatrix.arithmetical.HoldsIn C

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsArithmeticalCategory`. -/
theorem isArithmeticalCategory_def (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsArithmeticalCategory C = ExtendedMatrix.arithmetical.HoldsIn C := rfl

@[simp, grind =] theorem isArithmeticalCategory_iff_holdsIn (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] :
    IsArithmeticalCategory C ↔ ExtendedMatrix.arithmetical.HoldsIn C := Iff.rfl

/-- Characterization of finitely complete arithmetical categories: `IsArithmeticalCategory C` holds
if and only if `C` is both a Mal'tsev category and a majority category
($\mathsf{mclex}\{\mathsf{Ari}\} = \mathsf{mclex}\{\mathsf{Mal}\} \cap
\mathsf{mclex}\{\mathsf{Maj}\}$). -/
theorem isArithmeticalCategory_iff (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    IsArithmeticalCategory C ↔ IsMaltsevCategory C ∧ IsMajorityCategory C := by
  refine ⟨fun hAri ↦ ⟨?_, ?_⟩, fun ⟨hMal, hMaj⟩ ↦ ?_⟩
  · rw [isMaltsevCategory_iff]; rw [isArithmeticalCategory_iff_holdsIn] at hAri
    have hs : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide
    have hsel : ExtendedMatrix.arithmetical.selectRows ![0, 1] = ExtendedMatrix.maltsev :=
      ExtendedMatrix.ext (funext₂ fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (funext fun i ↦ by fin_cases i <;> rfl)
    simpa only [hsel] using hAri.selectRows_of_injective hs
  · rw [isMajorityCategory_iff]; rw [isArithmeticalCategory_iff_holdsIn] at hAri
    intro X R r _ S f hr
    have hM₁ := hAri.selectRows_of_injective (s := ![2, 1, 0]) (by decide)
    let g₁ : ∀ i : Fin 3, Fin 2 → (S ⟶ X i) := fun i ↦
      match i with | 0 => ![f 0 0, f 0 1] | 1 => ![f 1 1, f 1 0] | 2 => ![f 2 1, f 2 0]
    have hd := hM₁ r g₁ fun j ↦ by
      fin_cases j
      · convert hr 0 using 1; ext i; fin_cases i <;> simp [g₁, ExtendedMatrix.interpLeftCol]
      · convert hr 2 using 1; ext i; fin_cases i <;> simp [g₁, ExtendedMatrix.interpLeftCol]
      · convert hr 1 using 1; ext i; fin_cases i <;> simp [g₁, ExtendedMatrix.interpLeftCol]
    have hM₂ := hAri.selectRows_of_injective (s := ![2, 0, 1]) (by decide)
    let g₂ : ∀ i : Fin 3, Fin 2 → (S ⟶ X i) := fun i ↦
      match i with | 0 => ![f 0 0, f 0 0] | 1 => ![f 1 0, f 1 1] | 2 => ![f 2 0, f 2 1]
    have hg₂ (j : Fin 3) :
        FactorsThrough ((ExtendedMatrix.arithmetical.selectRows ![2, 0, 1]).interpLeftCol g₂ j)
          r := by
      fin_cases j
      · convert hr 0 using 1; ext i; fin_cases i <;> simp [g₂, ExtendedMatrix.interpLeftCol]
      · convert hd using 1; ext i; fin_cases i <;>
          simp [g₁, g₂, ExtendedMatrix.interpLeftCol, ExtendedMatrix.interpRightCol]
      · convert hr 1 using 1; ext i; fin_cases i <;> simp [g₂, ExtendedMatrix.interpLeftCol]
    convert hM₂ r g₂ hg₂ using 1; ext i; fin_cases i <;> simp [g₂, ExtendedMatrix.interpRightCol]
  · rw [isArithmeticalCategory_iff_holdsIn]; rw [isMajorityCategory_iff] at hMaj
    intro X R r _ S f hr
    have hN := hMaj.selectRows_of_injective (s := ![2, 0, 1]) (by decide)
    let g : ∀ i : Fin 3, Fin 2 → (S ⟶ X i) := fun i ↦
      match i with | 0 => ![f 0 1, f 0 0] | 1 => ![f 1 1, f 1 0] | 2 => ![f 2 0, f 2 1]
    have hd := hN r g fun j ↦ by
      fin_cases j
      · convert hr 0 using 1; ext i; fin_cases i <;> simp [g, ExtendedMatrix.interpLeftCol]
      · convert hr 1 using 1; ext i; fin_cases i <;> simp [g, ExtendedMatrix.interpLeftCol]
      · convert hr 2 using 1; ext i; fin_cases i <;> simp [g, ExtendedMatrix.interpLeftCol]
    let φ : ∏ᶜ X ⟶ X 0 ⨯ (X 1 ⨯ X 2) := Limits.prod.lift (Pi.π X 0) (piTwo X 1 2)
    let ψ : X 0 ⨯ (X 1 ⨯ X 2) ⟶ ∏ᶜ X := Pi.lift fun i ↦ match i with
      | 0 => Limits.prod.fst
      | 1 => Limits.prod.snd ≫ Limits.prod.fst
      | 2 => Limits.prod.snd ≫ Limits.prod.snd
    have hφ : IsIso φ := ⟨⟨ψ, by ext i; fin_cases i <;> simp [φ, ψ], by ext <;> simp [φ, ψ]⟩⟩
    have hc₀ : FactorsThrough (Limits.prod.lift (f 0 0) (Limits.prod.lift (f 1 1) (f 2 0)))
        (r ≫ φ) := by
      convert (hr 0).comp_right φ using 1; ext <;> simp [φ, ExtendedMatrix.interpLeftCol]
    have hcd : FactorsThrough (Limits.prod.lift (f 0 1) (Limits.prod.lift (f 1 1) (f 2 0)))
        (r ≫ φ) := by
      convert hd.comp_right φ using 1; ext <;> simp [φ, g, ExtendedMatrix.interpRightCol]
    have hc₂ : FactorsThrough (Limits.prod.lift (f 0 1) (Limits.prod.lift (f 1 0) (f 2 0)))
        (r ≫ φ) := by
      convert (hr 2).comp_right φ using 1; ext <;> simp [φ, ExtendedMatrix.interpLeftCol]
    have hout := hMal.factorsThrough_prod (r ≫ φ) hc₀ hcd hc₂
    have hright : ExtendedMatrix.arithmetical.interpRightCol f ≫ φ =
        Limits.prod.lift (f 0 0) (Limits.prod.lift (f 1 0) (f 2 0)) := by
      ext <;> simp [φ, ExtendedMatrix.interpRightCol]
    rwa [← hright, factorsThrough_comp_mono_iff] at hout

/-! ### Concrete separation witnesses on `Type u` and `GrpCat.{u}` -/

/-- The category `Type u` of sets is not a Mal'tsev category: on `ULift.{u} Bool`, the binary
relation `{(false, true), (true, true), (true, false)}` is not difunctional. -/
theorem not_isMaltsevCategory_type : ¬ IsMaltsevCategory (Type u) := by
  rw [isMaltsevCategory_iff]; intro hMal
  let X : Fin 2 → Type u := fun _ ↦ ULift.{u} Bool
  let c₀ : Fin 3 → Bool := ![false, true, true]
  let c₁ : Fin 3 → Bool := ![true, true, false]
  let r : ULift.{u} (Fin 3) ⟶ ∏ᶜ X := Pi.lift fun i ↦ match i with
    | 0 => TypeCat.ofHom fun x ↦ ULift.up (c₀ x.down)
    | 1 => TypeCat.ofHom fun x ↦ ULift.up (c₁ x.down)
  have hr_mono : Mono r := (mono_iff_injective r).mpr fun ⟨x⟩ ⟨y⟩ hxy ↦ by
    have h0 := congr_arg ULift.down (congr_arg (Pi.π X 0) hxy)
    have h1 := congr_arg ULift.down (congr_arg (Pi.π X 1) hxy)
    simp only [r, Types.pi_lift_π_apply, TypeCat.ofHom_apply] at h0 h1
    congr; fin_cases x <;> fin_cases y <;> simp_all [c₀, c₁]
  let f : ∀ i : Fin 2, Fin 2 → (PUnit.{u + 1} ⟶ X i) := fun _ v ↦ match v with
    | 0 => TypeCat.ofHom fun _ ↦ ULift.up false
    | 1 => TypeCat.ofHom fun _ ↦ ULift.up true
  have hleft (j : Fin 3) : FactorsThrough (ExtendedMatrix.maltsev.interpLeftCol f j) r :=
    ⟨TypeCat.ofHom fun _ ↦ ULift.up j, by
      ext i ⟨⟩; fin_cases i <;> fin_cases j <;> simp [r, f, c₀, c₁, ExtendedMatrix.interpLeftCol]⟩
  obtain ⟨u, hu⟩ := hMal r f hleft
  have hu0 : u ≫ TypeCat.ofHom (fun x ↦ ULift.up (c₀ x.down)) =
      TypeCat.ofHom (fun _ ↦ ULift.up false) := by simpa [r, f] using hu =≫ Pi.π X 0
  have hu1 : u ≫ TypeCat.ofHom (fun x ↦ ULift.up (c₁ x.down)) =
      TypeCat.ofHom (fun _ ↦ ULift.up false) := by simpa [r, f] using hu =≫ Pi.π X 1
  have h0 : c₀ ((ConcreteCategory.hom u PUnit.unit).down) = false :=
    congr_arg ULift.down (ConcreteCategory.congr_hom hu0 PUnit.unit)
  have h1 : c₁ ((ConcreteCategory.hom u PUnit.unit).down) = false :=
    congr_arg ULift.down (ConcreteCategory.congr_hom hu1 PUnit.unit)
  obtain ⟨z, hz⟩ : ∃ z : Fin 3, (ConcreteCategory.hom u PUnit.unit).down = z := ⟨_, rfl⟩
  rw [hz] at h0 h1; fin_cases z <;> simp_all [c₀, c₁]

/-- The category `Type u` of sets is not a majority category: on `ULift.{u} Bool`, the ternary
relation `{(false, false, true), (false, true, false), (true, false, false)}` omits
`(false, false, false)`. -/
theorem not_isMajorityCategory_type : ¬ IsMajorityCategory (Type u) := by
  rw [isMajorityCategory_iff]; intro hMaj
  let X : Fin 3 → Type u := fun _ ↦ ULift.{u} Bool
  let c₀ : Fin 3 → Bool := ![false, false, true]
  let c₁ : Fin 3 → Bool := ![false, true, false]
  let c₂ : Fin 3 → Bool := ![true, false, false]
  let r : ULift.{u} (Fin 3) ⟶ ∏ᶜ X := Pi.lift fun i ↦ match i with
    | 0 => TypeCat.ofHom fun x ↦ ULift.up (c₀ x.down)
    | 1 => TypeCat.ofHom fun x ↦ ULift.up (c₁ x.down)
    | 2 => TypeCat.ofHom fun x ↦ ULift.up (c₂ x.down)
  have hr_mono : Mono r := (mono_iff_injective r).mpr fun ⟨x⟩ ⟨y⟩ hxy ↦ by
    have h0 := congr_arg ULift.down (congr_arg (Pi.π X 0) hxy)
    have h1 := congr_arg ULift.down (congr_arg (Pi.π X 1) hxy)
    simp only [r, Types.pi_lift_π_apply, TypeCat.ofHom_apply] at h0 h1
    congr; fin_cases x <;> fin_cases y <;> simp_all [c₀, c₁]
  let f : ∀ i : Fin 3, Fin 2 → (PUnit.{u + 1} ⟶ X i) := fun _ v ↦ match v with
    | 0 => TypeCat.ofHom fun _ ↦ ULift.up false
    | 1 => TypeCat.ofHom fun _ ↦ ULift.up true
  have hleft (j : Fin 3) : FactorsThrough (ExtendedMatrix.majority.interpLeftCol f j) r :=
    ⟨TypeCat.ofHom fun _ ↦ ULift.up j, by
      ext i ⟨⟩
      fin_cases i <;> fin_cases j <;> simp [r, f, c₀, c₁, c₂, ExtendedMatrix.interpLeftCol]⟩
  obtain ⟨u, hu⟩ := hMaj r f hleft
  have hu0 : u ≫ TypeCat.ofHom (fun x ↦ ULift.up (c₀ x.down)) =
      TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ ULift.up false) := by simpa [r, f] using hu =≫ Pi.π X 0
  have hu1 : u ≫ TypeCat.ofHom (fun x ↦ ULift.up (c₁ x.down)) =
      TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ ULift.up false) := by simpa [r, f] using hu =≫ Pi.π X 1
  have hu2 : u ≫ TypeCat.ofHom (fun x ↦ ULift.up (c₂ x.down)) =
      TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ ULift.up false) := by simpa [r, f] using hu =≫ Pi.π X 2
  have h0 : c₀ ((ConcreteCategory.hom u PUnit.unit).down) = false :=
    congr_arg ULift.down (ConcreteCategory.congr_hom hu0 PUnit.unit)
  have h1 : c₁ ((ConcreteCategory.hom u PUnit.unit).down) = false :=
    congr_arg ULift.down (ConcreteCategory.congr_hom hu1 PUnit.unit)
  have h2 : c₂ ((ConcreteCategory.hom u PUnit.unit).down) = false :=
    congr_arg ULift.down (ConcreteCategory.congr_hom hu2 PUnit.unit)
  obtain ⟨z, hz⟩ : ∃ z : Fin 3, (ConcreteCategory.hom u PUnit.unit).down = z := ⟨_, rfl⟩
  rw [hz] at h0 h1 h2; fin_cases z <;> simp_all [c₀, c₁, c₂]

/-- The category `Type u` of sets is not an arithmetical category. -/
theorem not_isArithmeticalCategory_type : ¬ IsArithmeticalCategory (Type u) := by
  rw [isArithmeticalCategory_iff]; exact fun h ↦ not_isMaltsevCategory_type h.1

private lemma grpCat_pi_elem_ext {n : ℕ} {X : Fin n → GrpCat.{u}} {x y : (∏ᶜ X : GrpCat.{u})}
    (h : ∀ i : Fin n, Pi.π X i x = Pi.π X i y) : x = y := by
  let el (z : (∏ᶜ X : GrpCat.{u})) : GrpCat.of (ULift.{u} (Multiplicative ℤ)) ⟶ ∏ᶜ X :=
    GrpCat.ofHom
      { toFun m := z ^ Multiplicative.toAdd m.down
        map_one' := zpow_zero z
        map_mul' a b := zpow_add z (Multiplicative.toAdd a.down) (Multiplicative.toAdd b.down) }
  have hel : el x = el y := Pi.hom_ext _ _ fun i ↦
    GrpCat.Hom.ext (MonoidHom.ext fun ⟨m⟩ ↦ by
      change (Pi.π X i).hom (x ^ Multiplicative.toAdd m) =
        (Pi.π X i).hom (y ^ Multiplicative.toAdd m)
      rw [map_zpow, map_zpow, h i])
  have h1 := ConcreteCategory.congr_hom hel (ULift.up (Multiplicative.ofAdd (1 : ℤ)))
  simpa [el] using h1

/-- The category `GrpCat.{u}` of groups is a Mal'tsev category, witnessed by the Mal'tsev term
$p(a, b, c) = a b^{-1} c$. -/
theorem isMaltsevCategory_grpCat : IsMaltsevCategory GrpCat.{u} := by
  rw [isMaltsevCategory_iff]
  intro X R r _ S f hr
  obtain ⟨h₀, hh₀⟩ := hr 0; obtain ⟨h₁, hh₁⟩ := hr 1; obtain ⟨h₂, hh₂⟩ := hr 2
  have hinj : Function.Injective r := (GrpCat.mono_iff_injective r).mp inferInstance
  let m : S → R := fun s ↦ h₀ s * (h₁ s)⁻¹ * h₂ s
  have hrm (s : S) : r (m s) = ExtendedMatrix.maltsev.interpRightCol f s := by
    apply grpCat_pi_elem_ext
    intro i
    have hc₀ : Pi.π X i (r (h₀ s)) = f i (ExtendedMatrix.maltsev.left i 0) s := by
      simpa using ConcreteCategory.congr_hom (hh₀ =≫ Pi.π X i) s
    have hc₁ : Pi.π X i (r (h₁ s)) = f i (ExtendedMatrix.maltsev.left i 1) s := by
      simpa using ConcreteCategory.congr_hom (hh₁ =≫ Pi.π X i) s
    have hc₂ : Pi.π X i (r (h₂ s)) = f i (ExtendedMatrix.maltsev.left i 2) s := by
      simpa using ConcreteCategory.congr_hom (hh₂ =≫ Pi.π X i) s
    change (Pi.π X i).hom (r.hom (h₀ s * (h₁ s)⁻¹ * h₂ s)) =
      ((ExtendedMatrix.maltsev.interpRightCol f ≫ Pi.π X i) : S ⟶ X i) s
    simp only [map_mul, map_inv, ExtendedMatrix.interpRightCol_π]
    change Pi.π X i (r (h₀ s)) * (Pi.π X i (r (h₁ s)))⁻¹ * Pi.π X i (r (h₂ s)) = _
    rw [hc₀, hc₁, hc₂]
    fin_cases i <;> simp
  let hom : S ⟶ R := GrpCat.ofHom
    { toFun := m
      map_one' := hinj (by rw [hrm 1, map_one, map_one])
      map_mul' a b := hinj (by rw [hrm (a * b), map_mul, map_mul, hrm a, hrm b]) }
  exact ⟨hom, ConcreteCategory.hom_ext _ _ fun s ↦ hrm s⟩

/-- The category `GrpCat.{u}` of groups is not a majority category: on
$G = \mathbb{Z}/2\mathbb{Z}$, the even-sum subgroup $\{(x, y, x + y)\} \le G^3$ contains
$(1, 1, 0)$, $(1, 0, 1)$, and $(0, 1, 1)$ yet omits $(1, 1, 1)$. -/
theorem not_isMajorityCategory_grpCat : ¬ IsMajorityCategory GrpCat.{u} := by
  rw [isMajorityCategory_iff]
  intro hMaj
  let G : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))
  let R : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2 × ZMod 2)))
  let X : Fin 3 → GrpCat.{u} := fun _ ↦ G
  let mkG (φ : ZMod 2 × ZMod 2 →+ ZMod 2) : R ⟶ G := GrpCat.ofHom
    { toFun x := ULift.up (Multiplicative.ofAdd (φ (Multiplicative.toAdd x.down)))
      map_one' := ULift.ext (by simp)
      map_mul' a b := ULift.ext (by simp [ofAdd_add]) }
  let r : R ⟶ ∏ᶜ X := Pi.lift fun i ↦
    match i with
    | 0 => mkG (AddMonoidHom.fst (ZMod 2) (ZMod 2))
    | 1 => mkG (AddMonoidHom.snd (ZMod 2) (ZMod 2))
    | 2 => mkG (AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2))
  have hr_mono : Mono r := (GrpCat.mono_iff_injective r).mpr fun ⟨x⟩ ⟨y⟩ hxy ↦ by
    have hx0 : (Multiplicative.toAdd x).1 = (Multiplicative.toAdd y).1 := by
      simpa [r, mkG] using congr_arg (fun z : G ↦ Multiplicative.toAdd z.down)
        (congr_arg (Pi.π X 0) hxy)
    have hx1 : (Multiplicative.toAdd x).2 = (Multiplicative.toAdd y).2 := by
      simpa [r, mkG] using congr_arg (fun z : G ↦ Multiplicative.toAdd z.down)
        (congr_arg (Pi.π X 1) hxy)
    congr; exact Multiplicative.toAdd.injective (Prod.ext hx0 hx1)
  let mkR (ψ : ZMod 2 →+ ZMod 2 × ZMod 2) : G ⟶ R := GrpCat.ofHom
    { toFun x := ULift.up (Multiplicative.ofAdd (ψ (Multiplicative.toAdd x.down)))
      map_one' := ULift.ext (by simp)
      map_mul' a b := ULift.ext (by simp [ofAdd_add]) }
  let f : ∀ i : Fin 3, Fin 2 → (G ⟶ X i) := fun _ v ↦
    match v with | 0 => 𝟙 G | 1 => GrpCat.ofHom 1
  have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hleft (j : Fin 3) : FactorsThrough (ExtendedMatrix.majority.interpLeftCol f j) r := by
    fin_cases j
    · refine ⟨mkR (AddMonoidHom.inl (ZMod 2) (ZMod 2) + AddMonoidHom.inr (ZMod 2) (ZMod 2)), ?_⟩
      ext i ⟨z⟩; fin_cases i
      · simp [r, f, mkG, mkR]
      · simp [r, f, mkG, mkR]
      · simp [r, f, mkG, mkR, hz2]
    · refine ⟨mkR (AddMonoidHom.inl (ZMod 2) (ZMod 2)), ?_⟩
      ext i ⟨z⟩; fin_cases i <;> simp [r, f, mkG, mkR]
    · refine ⟨mkR (AddMonoidHom.inr (ZMod 2) (ZMod 2)), ?_⟩
      ext i ⟨z⟩; fin_cases i <;> simp [r, f, mkG, mkR]
  obtain ⟨u, hu⟩ := hMaj r f hleft
  let g₁ : G := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  have hu0 : u ≫ mkG (AddMonoidHom.fst (ZMod 2) (ZMod 2)) = 𝟙 G := by
    simpa [r, f] using hu =≫ Pi.π X 0
  have hu1 : u ≫ mkG (AddMonoidHom.snd (ZMod 2) (ZMod 2)) = 𝟙 G := by
    simpa [r, f] using hu =≫ Pi.π X 1
  have hu2 : u ≫ mkG (AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2)) =
      𝟙 G := by simpa [r, f] using hu =≫ Pi.π X 2
  have h0 : (Multiplicative.toAdd (ConcreteCategory.hom u g₁).down).1 = 1 := by
    simpa [mkG, g₁] using congr_arg (fun z : G ↦ Multiplicative.toAdd z.down)
      (ConcreteCategory.congr_hom hu0 g₁)
  have h1 : (Multiplicative.toAdd (ConcreteCategory.hom u g₁).down).2 = 1 := by
    simpa [mkG, g₁] using congr_arg (fun z : G ↦ Multiplicative.toAdd z.down)
      (ConcreteCategory.congr_hom hu1 g₁)
  have h2 : (Multiplicative.toAdd (ConcreteCategory.hom u g₁).down).1 +
      (Multiplicative.toAdd (ConcreteCategory.hom u g₁).down).2 = 1 := by
    simpa [mkG, g₁] using congr_arg (fun z : G ↦ Multiplicative.toAdd z.down)
      (ConcreteCategory.congr_hom hu2 g₁)
  rw [h0, h1] at h2
  exact absurd h2 (by decide)

/-- The category `GrpCat.{u}` of groups is not an arithmetical category. -/
theorem not_isArithmeticalCategory_grpCat : ¬ IsArithmeticalCategory GrpCat.{u} := by
  rw [isArithmeticalCategory_iff]; exact fun h ↦ not_isMajorityCategory_grpCat h.2

end CategoryTheory

end PaperLib
