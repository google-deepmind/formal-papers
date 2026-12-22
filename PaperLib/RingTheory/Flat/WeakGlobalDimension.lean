module

public import PaperLib.RingTheory.Regular.Homology
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Coproduct

import PaperLib.RingTheory.Semisimple.Homological
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Flat Dimension and Weak Global Dimension of Commutative Rings

This module develops the flat dimension `ModuleCat.flatDimension` of modules and the weak global
dimension `Ring.weakGlobalDimension` of commutative rings, mirroring
`Mathlib.CategoryTheory.Abelian.Projective.Dimension` and `TauCeti.RingTheory.GlobalDimension` and
building on `TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor`,
`PaperLib.RingTheory.Regular.Homology`, `PaperLib.Topology.Separation.PSpace`, and
`PaperLib.RingTheory.Semisimple.Homological`.

## Main declarations

- `ModuleCat.HasFlatDimensionLT`, `ModuleCat.HasFlatDimensionLE`, `ModuleCat.flatDimension`,
  `Ring.weakGlobalDimension`: pointwise vanishing bounds for `Tor`, module flat dimension in
  `WithBot ℕ∞`, and weak global dimension of a commutative ring.
- `ModuleCat.hasFlatDimensionLT_zero_iff_isZero`, `ModuleCat.hasFlatDimensionLE_zero_iff_flat`,
  `ModuleCat.flatDimension_le_zero_iff_flat`: vanishing in degree zero and equivalence of flat
  dimension `≤ 0` with `Module.Flat`.
- `CategoryTheory.ShortComplex.ShortExact.hasFlatDimensionLE_succ_of_flat_mid`,
  `CategoryTheory.ShortComplex.ShortExact.torSuccX₃IsoTorX₁`,
  `CategoryTheory.ShortComplex.ShortExact.isZero_Tor_succ_X₃_iff_of_flat_mid`,
  `CategoryTheory.ShortComplex.ShortExact.torOneLinearEquivKerRTensor`,
  `CategoryTheory.ShortComplex.ShortExact.isZero_Tor_one_X₃_iff_injective_rTensor`:
  dimension shifting and exact `Tor_1` kernel identification along short exact sequences with flat
  middle term.
- `ModuleCat.torSuccLinearEquivOfPeriodicAnnihilator`,
  `ModuleCat.not_isZero_Tor_succ_of_periodicAnnihilator`,
  `ModuleCat.flatDimension_eq_top_of_periodicAnnihilator`,
  `Ring.weakGlobalDimension_eq_top_of_periodicAnnihilator`: infinite flat dimension and weak global
  dimension from alternating principal annihilators `ker(·a) = (b)`, `ker(·b) = (a)`, `b ∈ (a)`.
- `Ring.IsVonNeumannRegular.flat_module`,
  `Ring.weakGlobalDimension_le_zero_iff_isVonNeumannRegular`,
  `Ring.weakGlobalDimension_eq_zero_of_isVonNeumannRegular`: characterization of commutative rings
  of weak global dimension at most zero as von Neumann regular rings.
- `IsBezout.hasFlatDimensionLE_one`, `IsBezout.weakGlobalDimension_le_one`,
  `IsBezout.flatDimension_quotient_span_singleton_eq_one`,
  `IsBezout.weakGlobalDimension_eq_one_of_not_isField`: weak global dimension `≤ 1` for Bézout
  domains and exact equality `= 1` for non-field Bézout domains.
- `Ring.weakGlobalDimension_rat`, `Ring.weakGlobalDimension_int`,
  `Ring.weakGlobalDimension_zmod_four`: concrete nontrivial witnesses of weak global dimension
  `0`, `1`, and `⊤`.

## References

* Chencheng Zhang, *A note on inverse limits of injective modules*, arXiv:2609.36089 (2026)
  (source licensed under CC0 1.0).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct nonZeroDivisors

/-! ### Private `Tor` Resolution Helpers -/

section PrivateTorHelpers

variable {R : Type u} [CommRing R]

private abbrev flatTensorResolution {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (X : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft _).obj X).mapHomologicalComplex _).obj P.complex

private abbrev flatTensorResolutionShortComplex {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (S : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex) (by
      ext n : 2
      simp [← comp_whiskerRight])

private lemma shortExact_flatTensorResolutionShortComplex {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (flatTensorResolutionShortComplex P S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Module.Flat R (P.complex.X n) := Module.Flat.of_projective
  refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
  · rw [ModuleCat.mono_iff_injective]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)

end PrivateTorHelpers

/-! ### Flat Dimension and Weak Global Dimension Definitions -/

namespace ModuleCat

section Definitions

variable {R : Type u} [CommRing R]

/-- A module `X : ModuleCat.{u} R` has flat dimension strictly less than `n` if `Tor_i^R(X, M)`
vanishes for every `i ≥ n` and every `R`-module `M : ModuleCat.{u} R`. -/
def HasFlatDimensionLT (X : ModuleCat.{u} R) (n : ℕ) : Prop :=
  ∀ (i : ℕ), n ≤ i → ∀ (M : ModuleCat.{u} R),
    IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) i).obj X).obj M)

/-- Definitional unfolding of `ModuleCat.HasFlatDimensionLT`. -/
lemma hasFlatDimensionLT_def (X : ModuleCat.{u} R) (n : ℕ) :
    HasFlatDimensionLT X n =
      (∀ (i : ℕ), n ≤ i → ∀ (M : ModuleCat.{u} R),
        IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) i).obj X).obj M)) := by
  rfl

/-- Equivalence characterization of `ModuleCat.HasFlatDimensionLT`. -/
@[grind =]
theorem hasFlatDimensionLT_iff (X : ModuleCat.{u} R) (n : ℕ) :
    HasFlatDimensionLT X n ↔
      ∀ (i : ℕ), n ≤ i → ∀ (M : ModuleCat.{u} R),
        IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) i).obj X).obj M) :=
  Iff.rfl

/-- Monotonicity of `HasFlatDimensionLT` in the degree bound. -/
theorem HasFlatDimensionLT.of_ge {X : ModuleCat.{u} R} {n m : ℕ} (hX : HasFlatDimensionLT X n)
    (hnm : n ≤ m) : HasFlatDimensionLT X m :=
  fun i hi M ↦ hX i (hnm.trans hi) M

/-- `HasFlatDimensionLT` transfers across isomorphisms in `ModuleCat.{u} R`. -/
theorem HasFlatDimensionLT.of_iso {X Y : ModuleCat.{u} R} {n : ℕ} (hX : HasFlatDimensionLT X n)
    (e : X ≅ Y) : HasFlatDimensionLT Y n :=
  fun i hi M ↦ (hX i hi M).of_iso (((CategoryTheory.Tor (ModuleCat.{u} R) i).mapIso e.symm).app M)

/-- A module `X : ModuleCat.{u} R` has flat dimension at most `n` if `Tor_i^R(X, M)` vanishes for
every `i ≥ n + 1` and every `R`-module `M : ModuleCat.{u} R`. -/
def HasFlatDimensionLE (X : ModuleCat.{u} R) (n : ℕ) : Prop :=
  HasFlatDimensionLT X (n + 1)

/-- Definitional unfolding of `ModuleCat.HasFlatDimensionLE`. -/
lemma hasFlatDimensionLE_def (X : ModuleCat.{u} R) (n : ℕ) :
    HasFlatDimensionLE X n = HasFlatDimensionLT X (n + 1) := by
  rfl

/-- Equivalence characterization of `ModuleCat.HasFlatDimensionLE`. -/
@[simp, grind =]
theorem hasFlatDimensionLE_iff (X : ModuleCat.{u} R) (n : ℕ) :
    HasFlatDimensionLE X n ↔ HasFlatDimensionLT X (n + 1) :=
  Iff.rfl

/-- `HasFlatDimensionLE` transfers across isomorphisms in `ModuleCat.{u} R`. -/
theorem HasFlatDimensionLE.of_iso {X Y : ModuleCat.{u} R} {n : ℕ} (hX : HasFlatDimensionLE X n)
    (e : X ≅ Y) : HasFlatDimensionLE Y n :=
  HasFlatDimensionLT.of_iso hX e

/-- Monotonicity of `HasFlatDimensionLE` in the degree bound. -/
theorem HasFlatDimensionLE.of_ge {X : ModuleCat.{u} R} {n m : ℕ} (hX : HasFlatDimensionLE X n)
    (hnm : n ≤ m) : HasFlatDimensionLE X m :=
  HasFlatDimensionLT.of_ge hX (Nat.add_le_add_right hnm 1)

/-- The **flat dimension** of an `R`-module `X : ModuleCat.{u} R`, valued in `WithBot ℕ∞`.
It equals `⊥` if and only if `X` is a zero object, `≤ n` if and only if `HasFlatDimensionLE X n`,
and `⊤` if and only if `X` has no finite flat-dimension bound. -/
noncomputable def flatDimension (X : ModuleCat.{u} R) : WithBot ℕ∞ :=
  sInf {n : WithBot ℕ∞ | ∀ (i : ℕ), n < i → HasFlatDimensionLT X i}

/-- Definitional unfolding of `ModuleCat.flatDimension`. -/
lemma flatDimension_def (X : ModuleCat.{u} R) :
    flatDimension X = sInf {n : WithBot ℕ∞ | ∀ (i : ℕ), n < i → HasFlatDimensionLT X i} := by
  rfl

/-- Isomorphic modules have equal flat dimension. -/
theorem flatDimension_eq_of_iso {X Y : ModuleCat.{u} R} (e : X ≅ Y) :
    flatDimension X = flatDimension Y := by
  simp only [flatDimension]
  congr! 5
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `flatDimension X < n` if and only if `HasFlatDimensionLT X n`. -/
theorem flatDimension_lt_iff {X : ModuleCat.{u} R} {n : ℕ} :
    flatDimension X < n ↔ HasFlatDimensionLT X n := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_lt_iff.2 ?_⟩
  · have hmem : flatDimension X ∈ {d : WithBot ℕ∞ | ∀ (i : ℕ), d < i → HasFlatDimensionLT X i} :=
      csInf_mem ⟨⊤, by simp⟩
    simp only [Set.mem_ofPred_eq] at hmem
    exact hmem _ h
  · obtain _ | n := n
    · exact ⟨⊥, fun _ _ ↦ h.of_ge (Nat.zero_le _), by decide⟩
    · exact ⟨n, fun i hi ↦ h.of_ge (by simpa using hi),
        by simp [ENat.WithBot.lt_add_one_iff]⟩

/-- `flatDimension X ≤ n` if and only if `HasFlatDimensionLE X n`. -/
theorem flatDimension_le_iff (X : ModuleCat.{u} R) (n : ℕ) :
    flatDimension X ≤ n ↔ HasFlatDimensionLE X n := by
  simp [← flatDimension_lt_iff, ← ENat.WithBot.lt_add_one_iff]

/-- `n ≤ flatDimension X` if and only if `¬ HasFlatDimensionLT X n`. -/
theorem flatDimension_ge_iff (X : ModuleCat.{u} R) (n : ℕ) :
    (n : WithBot ℕ∞) ≤ flatDimension X ↔ ¬ HasFlatDimensionLT X n := by
  contrapose!
  exact flatDimension_lt_iff

/-- A module `X` has `HasFlatDimensionLT X 0` if and only if `X` is a zero object. -/
theorem hasFlatDimensionLT_zero_iff_isZero (X : ModuleCat.{u} R) :
    HasFlatDimensionLT X 0 ↔ IsZero X := by
  refine ⟨fun h ↦ ?_, fun h i _ M ↦ ?_⟩
  · have h0 : IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) 0).obj X).obj (ModuleCat.of R R)) :=
      h 0 le_rfl (ModuleCat.of R R)
    let F := (tensoringLeft (ModuleCat.{u} R)).obj X
    let e₁ : ((CategoryTheory.Tor (ModuleCat.{u} R) 0).obj X).obj (ModuleCat.of R R) ≅
        F.obj (ModuleCat.of R R) :=
      (F.leftDerivedZeroIsoSelf).app (ModuleCat.of R R)
    let e₂ : F.obj (ModuleCat.of R R) ≅ X :=
      (TensorProduct.rid R X).toModuleIso
    exact h0.of_iso (e₂.symm ≪≫ e₁.symm)
  · let P := CategoryTheory.projectiveResolution M
    let F := (tensoringLeft (ModuleCat.{u} R)).obj X
    refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F i)
    change IsZero (((F.mapHomologicalComplex _).obj P.complex).homology i)
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    refine ShortComplex.exact_of_isZero_X₂ _ ?_
    have : Subsingleton X := ModuleCat.subsingleton_of_isZero h
    change IsZero (ModuleCat.of R (X ⊗[R] P.complex.X i))
    exact ModuleCat.isZero_of_subsingleton _

/-- `flatDimension X = ⊥` if and only if `X` is a zero object. -/
@[simp]
theorem flatDimension_eq_bot_iff (X : ModuleCat.{u} R) :
    flatDimension X = ⊥ ↔ IsZero X := by
  rw [← hasFlatDimensionLT_zero_iff_isZero, ← flatDimension_lt_iff,
    Nat.cast_zero, ← WithBot.lt_coe_bot, bot_eq_zero', WithBot.coe_zero]

/-- `0 ≤ flatDimension X` if and only if `X` is not a zero object. -/
theorem flatDimension_ge_zero_iff (X : ModuleCat.{u} R) :
    0 ≤ flatDimension X ↔ ¬ IsZero X := by
  rw [← Nat.cast_zero, flatDimension_ge_iff, hasFlatDimensionLT_zero_iff_isZero]

/-- `flatDimension X ≠ ⊤` if and only if `X` has finite flat dimension. -/
theorem flatDimension_ne_top_iff (X : ModuleCat.{u} R) :
    flatDimension X ≠ ⊤ ↔ ∃ n : ℕ, HasFlatDimensionLE X n := by
  generalize hd : flatDimension X = d
  induction d with
  | bot =>
    simp only [ne_eq, bot_ne_top, not_false_eq_true, true_iff]
    exact ⟨0, (flatDimension_le_iff X 0).mp (hd.trans_le bot_le)⟩
  | coe d =>
    induction d with
    | top =>
      by_contra!
      simp only [WithBot.coe_top, ne_eq, not_true_eq_false, false_and, true_and, false_or] at this
      obtain ⟨n, hn⟩ := this
      rw [← flatDimension_le_iff, hd, WithBot.coe_top, top_le_iff] at hn
      exact ENat.natCast_ne_top _ ((WithBot.coe_eq_coe).1 hn)
    | coe d =>
      simp only [ne_eq, WithBot.coe_eq_top, ENat.natCast_ne_top, not_false_eq_true, true_iff]
      exact ⟨d, (flatDimension_le_iff X d).mp hd.le⟩

/-- `flatDimension X = ⊤` if and only if `X` fails to have flat dimension `≤ n` for every `n`. -/
theorem flatDimension_eq_top_iff (X : ModuleCat.{u} R) :
    flatDimension X = ⊤ ↔ ∀ n : ℕ, ¬ HasFlatDimensionLE X n := by
  constructor
  · intro htop n hn
    exact (flatDimension_ne_top_iff X).mpr ⟨n, hn⟩ htop
  · intro hall
    by_contra hne
    obtain ⟨n, hn⟩ := (flatDimension_ne_top_iff X).mp hne
    exact hall n hn

/-- A module `X : ModuleCat.{u} R` is flat if `Tor_1^R(X, M) = 0` for every `M : ModuleCat.{u} R`.
-/
theorem flat_of_isZero_Tor_one (X : ModuleCat.{u} R)
    (h : ∀ M : ModuleCat.{u} R,
      IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj X).obj M)) :
    Module.Flat R X := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  let P := projectiveResolution (ModuleCat.of R I)
  let p : P.complex.X 0 ⟶ ModuleCat.of R I :=
    P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom
  let Q := I.quotientProjectiveResolution
  let F := (tensoringLeft (ModuleCat.{u} R)).obj X
  have hzero : IsZero (((F.mapHomologicalComplex _).obj Q.complex).homology 1) :=
    (h (ModuleCat.of R (R ⧸ I))).of_iso (Q.isoLeftDerivedObj F 1).symm
  have hex := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hzero
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  rw [show Q.complex = _ from I.quotientProjectiveResolution_complex] at hex
  change ∀ y : X ⊗[R] (P.complex.X 0),
    ((I.subtype.comp p.hom).lTensor X) y = 0 →
    ∃ z : X ⊗[R] (P.complex.X 1),
      ((P.complex.d 1 0).hom.lTensor X) z = y at hex
  have hp : Function.Surjective (p.hom.lTensor X) :=
    LinearMap.lTensor_surjective X ((ModuleCat.epi_iff_surjective p).1 inferInstance)
  have hdp' : P.complex.d 1 0 ≫ p = 0 := by
    simp only [p, ← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp]
  have hdp : p.hom.comp (P.complex.d 1 0).hom = 0 :=
    congrArg ModuleCat.Hom.hom hdp'
  apply LinearMap.ker_eq_bot.1
  apply (Submodule.eq_bot_iff _).2
  intro x hx
  obtain ⟨y, rfl⟩ := hp x
  obtain ⟨z, hz⟩ := hex y (by
    rw [LinearMap.lTensor_comp_apply]
    exact hx)
  rw [← hz, ← LinearMap.lTensor_comp_apply, hdp]
  simp

/-- A module `X : ModuleCat.{u} R` has flat dimension at most `0` if and only if it is flat. -/
theorem hasFlatDimensionLE_zero_iff_flat (X : ModuleCat.{u} R) :
    HasFlatDimensionLE X 0 ↔ Module.Flat R X := by
  refine ⟨fun h ↦ flat_of_isZero_Tor_one X (fun M ↦ h 1 le_rfl M), fun _ i hi M ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact ModuleCat.isZero_Tor_succ_of_flat X M k

/-- `flatDimension X ≤ 0` if and only if `X` is flat over `R`. -/
theorem flatDimension_le_zero_iff_flat (X : ModuleCat.{u} R) :
    flatDimension X ≤ 0 ↔ Module.Flat R X := by
  simpa only [Nat.cast_zero] using
    (flatDimension_le_iff X 0).trans (hasFlatDimensionLE_zero_iff_flat X)

/-- `flatDimension X = 0` if and only if `X` is flat and not a zero object. -/
theorem flatDimension_eq_zero_iff (X : ModuleCat.{u} R) :
    flatDimension X = 0 ↔ Module.Flat R X ∧ ¬ IsZero X := by
  rw [← flatDimension_eq_bot_iff, ← flatDimension_le_zero_iff_flat,
    ← WithBot.lt_zero_iff_eq_bot, not_lt, le_antisymm_iff]

end Definitions

end ModuleCat

/-! ### Weak Global Dimension of a Commutative Ring -/

namespace Ring

section WeakGlobalDimension

variable (R : Type u) [CommRing R]

/-- The **weak global dimension** (Tor-dimension) of a commutative ring `R`: the supremum of the
flat dimensions of all `R`-modules `X : ModuleCat.{u} R`, valued in `WithBot ℕ∞`. -/
noncomputable def weakGlobalDimension : WithBot ℕ∞ :=
  ⨆ X : ModuleCat.{u} R, ModuleCat.flatDimension X

/-- Definitional unfolding of `Ring.weakGlobalDimension`. -/
lemma weakGlobalDimension_def :
    weakGlobalDimension R = ⨆ X : ModuleCat.{u} R, ModuleCat.flatDimension X := by
  rfl

variable {R} in
/-- The flat dimension of every module is at most the weak global dimension of the ring. -/
theorem flatDimension_le_weakGlobalDimension (X : ModuleCat.{u} R) :
    ModuleCat.flatDimension X ≤ weakGlobalDimension R :=
  le_iSup (fun X : ModuleCat.{u} R ↦ ModuleCat.flatDimension X) X

/-- `weakGlobalDimension R ≤ d` if and only if every `R`-module has flat dimension at most `d`. -/
theorem weakGlobalDimension_le_iff (d : WithBot ℕ∞) :
    weakGlobalDimension R ≤ d ↔ ∀ X : ModuleCat.{u} R, ModuleCat.flatDimension X ≤ d :=
  iSup_le_iff

/-- `weakGlobalDimension R ≤ n` if and only if every `R`-module satisfies
`ModuleCat.HasFlatDimensionLE X n`. -/
theorem weakGlobalDimension_le_iff_hasFlatDimensionLE (n : ℕ) :
    weakGlobalDimension R ≤ n ↔ ∀ X : ModuleCat.{u} R, ModuleCat.HasFlatDimensionLE X n := by
  simp [weakGlobalDimension, ModuleCat.flatDimension_le_iff]

/-- Only the zero ring has weak global dimension `⊥`. -/
@[simp]
theorem weakGlobalDimension_eq_bot_iff :
    weakGlobalDimension R = ⊥ ↔ Subsingleton R := by
  simp only [weakGlobalDimension, iSup_eq_bot, ModuleCat.flatDimension_eq_bot_iff,
    ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h ↦ h (ModuleCat.of R R), fun _ X ↦ Module.subsingleton R X⟩

end WeakGlobalDimension

end Ring

/-! ### Dimension Shifting and Exact `Tor₁` Kernel Identification -/

namespace CategoryTheory.ShortComplex.ShortExact

section FlatShift

variable {R : Type u} [CommRing R] {S : ShortComplex (ModuleCat.{u} R)}

/-- **Dimension shifting for `HasFlatDimensionLE`**: in a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules with `X₂` flat, if `HasFlatDimensionLE X₁ n` then
`HasFlatDimensionLE X₃ (n + 1)`. -/
theorem hasFlatDimensionLE_succ_of_flat_mid (hS : S.ShortExact) [Module.Flat R S.X₂] {n : ℕ}
    (h₁ : ModuleCat.HasFlatDimensionLE S.X₁ n) :
    ModuleCat.HasFlatDimensionLE S.X₃ (n + 1) := by
  intro i hi M
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  exact hS.isZero_Tor_succ_X₃ M (ModuleCat.isZero_Tor_succ_of_flat S.X₂ M j)
    (h₁ j (by omega) M)

/-- **Dimension-shifting isomorphism for higher `Tor`**: in a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules with `X₂` flat, the connecting homomorphism yields an
isomorphism `Tor_{k+1}^R(X₃, M) ≅ Tor_k^R(X₁, M)` for every `k ≥ 1` and every `R`-module `M`. -/
noncomputable def torSuccX₃IsoTorX₁ (hS : S.ShortExact) [Module.Flat R S.X₂] (M : ModuleCat.{u} R)
    {k : ℕ} (hk : 1 ≤ k) :
    ((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj S.X₃).obj M ≅
      ((CategoryTheory.Tor (ModuleCat.{u} R) k).obj S.X₁).obj M := by
  let P := CategoryTheory.projectiveResolution M
  have hT := shortExact_flatTensorResolutionShortComplex P hS
  cases k with
  | zero => omega
  | succ m =>
    have hrel : (ComplexShape.down ℕ).Rel (m + 1 + 1) (m + 1) := rfl
    have hzero₂_hi : IsZero ((flatTensorResolutionShortComplex P S).X₂.homology (m + 1 + 1)) :=
      (ModuleCat.isZero_Tor_succ_of_flat S.X₂ M (m + 1)).of_iso
        (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₂) (m + 1 + 1)).symm
    have hzero₂_lo : IsZero ((flatTensorResolutionShortComplex P S).X₂.homology (m + 1)) :=
      (ModuleCat.isZero_Tor_succ_of_flat S.X₂ M m).of_iso
        (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₂) (m + 1)).symm
    exact P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) (m + 1 + 1) ≪≫
      hT.δIso (m + 1 + 1) (m + 1) hrel hzero₂_hi hzero₂_lo ≪≫
      (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₁) (m + 1)).symm

/-- **Dimension-shifting vanishing equivalence for higher `Tor`**: in a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules with `X₂` flat, for every `k ≥ 1` and every `R`-module `M`,
`Tor_{k+1}^R(X₃, M)` vanishes if and only if `Tor_k^R(X₁, M)` vanishes. -/
theorem isZero_Tor_succ_X₃_iff_of_flat_mid (hS : S.ShortExact) [Module.Flat R S.X₂]
    (M : ModuleCat.{u} R) {k : ℕ} (hk : 1 ≤ k) :
    IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj S.X₃).obj M) ↔
      IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) k).obj S.X₁).obj M) :=
  let e := torSuccX₃IsoTorX₁ hS M hk
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- **Exact `Tor₁` kernel identification**: for a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of
`R`-modules with `X₂` flat and any `R`-module `M`, the connecting homomorphism induces a canonical
`R`-linear isomorphism `Tor₁^R(X₃, M) ≃ₗ[R] ker(S.f ⊗_R id_M)`. -/
noncomputable def torOneLinearEquivKerRTensor (hS : S.ShortExact) [Module.Flat R S.X₂]
    (M : ModuleCat.{u} R) :
    (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj S.X₃).obj M) ≃ₗ[R]
      LinearMap.ker (S.f.hom.rTensor M) := by
  let P := CategoryTheory.projectiveResolution M
  have hT := shortExact_flatTensorResolutionShortComplex P hS
  let e (X : ModuleCat.{u} R) : (flatTensorResolution P X).homology 0 ⟶ X ⊗ M :=
    (flatTensorResolution P X).homologyι 0 ≫ P.fromLeftDerivedZero' ((tensoringLeft _).obj X)
  have heIso (X : ModuleCat.{u} R) : IsIso (e X) := by
    change IsIso ((ChainComplex.isoHomologyι₀ (flatTensorResolution P X)).hom ≫
      P.fromLeftDerivedZero' ((tensoringLeft _).obj X))
    infer_instance
  have key : HomologicalComplex.homologyMap (flatTensorResolutionShortComplex P S).f 0 ≫ e S.X₂ =
      e S.X₁ ≫ S.f ▷ M := by
    simp only [e, HomologicalComplex.homologyι_naturality_assoc, Category.assoc]
    congr 1
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0)]
    simp only [HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    exact (whisker_exchange S.f (P.π.f 0)).symm
  let isoTor : ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj S.X₃).obj M ≅
      (flatTensorResolutionShortComplex P S).X₃.homology 1 :=
    P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) 1
  have hzero₂ : IsZero ((flatTensorResolutionShortComplex P S).X₂.homology 1) :=
    (ModuleCat.isZero_Tor_succ_of_flat S.X₂ M 0).of_iso
      (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₂) 1).symm
  have hrel10 : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let δ := hT.δ 1 0 hrel10
  have : Mono δ := hT.mono_δ 1 0 hrel10 hzero₂
  have : IsIso (e S.X₁) := heIso S.X₁
  have : IsIso (e S.X₂) := heIso S.X₂
  let φ : ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj S.X₃).obj M ⟶ S.X₁ ⊗ M :=
    isoTor.hom ≫ δ ≫ e S.X₁
  have hinj_φ : Function.Injective φ.hom :=
    (ModuleCat.mono_iff_injective φ).mp (mono_comp isoTor.hom (δ ≫ e S.X₁))
  have hex_mod : Function.Exact δ.hom
      (HomologicalComplex.homologyMap (flatTensorResolutionShortComplex P S).f 0).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hT.homology_exact₁ 1 0 hrel10)
  have hφ_zero : φ ≫ S.f ▷ M = 0 := by
    have hδ : δ ≫ HomologicalComplex.homologyMap (flatTensorResolutionShortComplex P S).f 0 = 0 :=
      hT.δ_comp 1 0 hrel10
    calc
      (isoTor.hom ≫ δ ≫ e S.X₁) ≫ S.f ▷ M
          = isoTor.hom ≫ δ ≫ (e S.X₁ ≫ S.f ▷ M) := by simp only [Category.assoc]
      _ = isoTor.hom ≫
          (δ ≫ HomologicalComplex.homologyMap (flatTensorResolutionShortComplex P S).f 0) ≫
          e S.X₂ := by
          rw [← key, Category.assoc]
      _ = 0 := by rw [hδ, zero_comp, comp_zero]
  let eIso₁ : (flatTensorResolutionShortComplex P S).X₁.homology 0 ≅ S.X₁ ⊗ M := asIso (e S.X₁)
  let eIso₂ : (flatTensorResolutionShortComplex P S).X₂.homology 0 ≅ S.X₂ ⊗ M := asIso (e S.X₂)
  have hbij_e₁ : Function.Bijective (e S.X₁).hom := eIso₁.toLinearEquiv.bijective
  have hbij_e₂ : Function.Bijective (e S.X₂).hom := eIso₂.toLinearEquiv.bijective
  have hrange : LinearMap.range φ.hom = LinearMap.ker (S.f.hom.rTensor M) := by
    apply Submodule.ext
    intro (z : S.X₁ ⊗[R] M)
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      have hw := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hφ_zero) w
      simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply, ModuleCat.hom_whiskerRight] using hw
    · intro hz
      obtain ⟨u, hu⟩ := hbij_e₁.2 z
      have hmap0 :
          (HomologicalComplex.homologyMap (flatTensorResolutionShortComplex P S).f 0).hom u =
            0 := by
        apply hbij_e₂.1
        rw [map_zero]
        have hk := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) u
        change (e S.X₂).hom
            ((HomologicalComplex.homologyMap (flatTensorResolutionShortComplex P S).f 0).hom u) =
          (S.f ▷ M).hom ((e S.X₁).hom u) at hk
        rw [hk, hu, ModuleCat.hom_whiskerRight]
        exact hz
      obtain ⟨y, hy⟩ := (hex_mod u).mp hmap0
      refine ⟨isoTor.inv.hom y, ?_⟩
      change (e S.X₁).hom (δ.hom ((isoTor.inv ≫ isoTor.hom).hom y)) = z
      rw [Iso.inv_hom_id]
      change (e S.X₁).hom (δ.hom y) = z
      rw [hy, hu]
  exact LinearEquiv.ofInjective φ.hom hinj_φ ≪≫ₗ LinearEquiv.ofEq _ _ hrange

/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `R`-modules with `X₂` flat and any
`R`-module `M`, `Tor₁^R(X₃, M)` vanishes if and only if `S.f ⊗_R id_M` is injective. -/
theorem isZero_Tor_one_X₃_iff_injective_rTensor (hS : S.ShortExact) [Module.Flat R S.X₂]
    (M : ModuleCat.{u} R) :
    IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj S.X₃).obj M) ↔
      Function.Injective (S.f.hom.rTensor M) := by
  let e := torOneLinearEquivKerRTensor hS M
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← e.toEquiv.subsingleton_congr, ModuleCat.isZero_iff_subsingleton]

end FlatShift

end CategoryTheory.ShortComplex.ShortExact

/-! ### Alternating Periodic Annihilators and Infinite Flat Dimension -/

section PeriodicAnnihilator

variable {R : Type u} [CommRing R]

private abbrev quotSpanInc {a b : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b}) :
    (R ⧸ Ideal.span {b}) →ₗ[R] R :=
  Submodule.liftQ (Ideal.span {b}) (LinearMap.lsmul R R a) (le_of_eq hab.symm)

private noncomputable abbrev quotSpanShortComplex {a b : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b}) :
    ShortComplex (ModuleCat.{u} R) :=
  ModuleCat.shortComplexOfCompEqZero (quotSpanInc hab) (Ideal.span {a}).mkQ (by
    apply LinearMap.ext
    intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {b}) q
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.liftQ_apply,
      LinearMap.lsmul_apply, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      quotSpanInc]
    exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)

private lemma quotSpanShortComplex_shortExact {a b : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b}) :
    (quotSpanShortComplex hab).ShortExact := by
  have hinj : Function.Injective (quotSpanInc hab) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hab, Submodule.mkQ_map_self]
  have hsurj : Function.Surjective (Ideal.span {a}).mkQ :=
    Submodule.mkQ_surjective (Ideal.span {a})
  have hex : Function.Exact (quotSpanInc hab) (Ideal.span {a}).mkQ := by
    intro r
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
      Set.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Submodule.Quotient.mk c, rfl⟩
    · rintro ⟨q, hq⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {b}) q
      exact ⟨c, hq.symm⟩
  exact ModuleCat.shortComplex_shortExact (quotSpanShortComplex hab) hex hinj hsurj

private lemma rTensor_quotSpanInc_eq_zero {a b c : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b})
    (hac : a ∈ Ideal.span {c}) :
    (quotSpanInc hab).rTensor (R ⧸ Ideal.span {c}) = 0 := by
  apply TensorProduct.ext'
  intro q m
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {b}) q
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {c}) m
  change (a * r) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {c}) s = 0
  have h : (a * r) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {c}) s =
      r ⊗ₜ[R] (a • Ideal.Quotient.mk (Ideal.span {c}) s) := by
    calc
      (a * r) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {c}) s
          = (r * a) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {c}) s := by rw [mul_comm]
      _ = (a • r) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {c}) s := by rw [smul_eq_mul, mul_comm]
      _ = r ⊗ₜ[R] (a • Ideal.Quotient.mk (Ideal.span {c}) s) :=
        TensorProduct.smul_tmul a r _
  rw [h]
  have ha0 : a • Ideal.Quotient.mk (Ideal.span {c}) s = 0 := by
    change Ideal.Quotient.mk (Ideal.span {c}) (a * s) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right s _ hac)
  rw [ha0, TensorProduct.tmul_zero]

private noncomputable def quotSpanTensorQuotSpanEquiv {a b : R} (hba_mem : b ∈ Ideal.span {a}) :
    ((R ⧸ Ideal.span {b}) ⊗[R] (R ⧸ Ideal.span {a})) ≃ₗ[R] (R ⧸ Ideal.span {a}) := by
  have hsmul : Ideal.span {b} • (⊤ : Submodule R (R ⧸ Ideal.span {a})) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr m _
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {a}) m
    have hr' : r ∈ Ideal.span {a} := (Ideal.span_singleton_le_iff_mem _).mpr hba_mem hr
    change Ideal.Quotient.mk (Ideal.span {a}) (r * s) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right s _ hr')
  exact TensorProduct.quotTensorEquivQuotSMul (R ⧸ Ideal.span {a}) (Ideal.span {b}) ≪≫ₗ
    Submodule.quotEquivOfEqBot _ hsmul

/-- **Alternating periodic annihilator `Tor` identification**: let `a, b : R` satisfy
`ker(·a) = (b)`, `ker(·b) = (a)`, and `b ∈ (a)`, and put `M := R ⧸ (a)`. Then for every `k : ℕ`,
`Tor_{k+1}^R(M, M) ≃ₗ[R] M`. -/
noncomputable def ModuleCat.torSuccLinearEquivOfPeriodicAnnihilator {a b : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b})
    (hba : LinearMap.ker (LinearMap.lsmul R R b) = Ideal.span {a})
    (hba_mem : b ∈ Ideal.span {a}) :
    ∀ k : ℕ,
      let M := ModuleCat.of R (R ⧸ Ideal.span {a})
      (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj M).obj M) ≃ₗ[R] M := by
  let Ma := ModuleCat.of R (R ⧸ Ideal.span {a})
  let Mb := ModuleCat.of R (R ⧸ Ideal.span {b})
  have hSa := quotSpanShortComplex_shortExact hab
  have hSb := quotSpanShortComplex_shortExact hba
  have hflatSa : Module.Flat R (quotSpanShortComplex hab).X₂ :=
    inferInstanceAs (Module.Flat R R)
  have hflatSb : Module.Flat R (quotSpanShortComplex hba).X₂ :=
    inferInstanceAs (Module.Flat R R)
  have h1a : (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj Ma).obj Ma) ≃ₗ[R] Ma := by
    have hker : LinearMap.ker ((quotSpanShortComplex hab).f.hom.rTensor Ma) = ⊤ := by
      change LinearMap.ker ((quotSpanInc hab).rTensor (R ⧸ Ideal.span {a})) = ⊤
      rw [rTensor_quotSpanInc_eq_zero hab (Ideal.mem_span_singleton_self a), LinearMap.ker_zero]
    exact ShortComplex.ShortExact.torOneLinearEquivKerRTensor hSa Ma ≪≫ₗ
      LinearEquiv.ofEq _ _ hker ≪≫ₗ
      Submodule.topEquiv ≪≫ₗ
      quotSpanTensorQuotSpanEquiv hba_mem
  have h1b : (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj Mb).obj Ma) ≃ₗ[R] Ma := by
    have hker : LinearMap.ker ((quotSpanShortComplex hba).f.hom.rTensor Ma) = ⊤ := by
      change LinearMap.ker ((quotSpanInc hba).rTensor (R ⧸ Ideal.span {a})) = ⊤
      rw [rTensor_quotSpanInc_eq_zero hba hba_mem, LinearMap.ker_zero]
    exact ShortComplex.ShortExact.torOneLinearEquivKerRTensor hSb Ma ≪≫ₗ
      LinearEquiv.ofEq _ _ hker ≪≫ₗ
      Submodule.topEquiv ≪≫ₗ
      quotSpanTensorQuotSpanEquiv (Ideal.mem_span_singleton_self a)
  suffices hboth : ∀ k : ℕ,
      ((((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj Ma).obj Ma) ≃ₗ[R] Ma) ×
      ((((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj Mb).obj Ma) ≃ₗ[R] Ma) from
    fun k ↦ (hboth k).1
  intro k
  induction k with
  | zero => exact ⟨h1a, h1b⟩
  | succ k ih =>
    exact ⟨(ShortComplex.ShortExact.torSuccX₃IsoTorX₁ hSa Ma (Nat.succ_pos k)).toLinearEquiv ≪≫ₗ
        ih.2,
      (ShortComplex.ShortExact.torSuccX₃IsoTorX₁ hSb Ma (Nat.succ_pos k)).toLinearEquiv ≪≫ₗ ih.1⟩

/-- Under alternating principal annihilators `ker(·a) = (b)`, `ker(·b) = (a)`, `b ∈ (a)` with
`R ⧸ (a)` nontrivial, `Tor_{k+1}^R(R ⧸ (a), R ⧸ (a))` is nonzero for every `k : ℕ`. -/
theorem ModuleCat.not_isZero_Tor_succ_of_periodicAnnihilator {a b : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b})
    (hba : LinearMap.ker (LinearMap.lsmul R R b) = Ideal.span {a})
    (hba_mem : b ∈ Ideal.span {a}) [Nontrivial (R ⧸ Ideal.span {a})] (k : ℕ) :
    ¬ IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R (R ⧸ Ideal.span {a}))).obj (ModuleCat.of R (R ⧸ Ideal.span {a}))) := by
  intro hz
  have hsub_tor : Subsingleton (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R (R ⧸ Ideal.span {a}))).obj (ModuleCat.of R (R ⧸ Ideal.span {a}))) :=
    ModuleCat.subsingleton_of_isZero hz
  have hsub : Subsingleton (R ⧸ Ideal.span {a}) :=
    (ModuleCat.torSuccLinearEquivOfPeriodicAnnihilator hab hba hba_mem k).toEquiv.symm.subsingleton
  exact not_subsingleton (R ⧸ Ideal.span {a}) hsub

/-- Under alternating principal annihilators `ker(·a) = (b)`, `ker(·b) = (a)`, `b ∈ (a)` with
`R ⧸ (a)` nontrivial, `R ⧸ (a)` has infinite flat dimension. -/
theorem ModuleCat.flatDimension_eq_top_of_periodicAnnihilator {a b : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b})
    (hba : LinearMap.ker (LinearMap.lsmul R R b) = Ideal.span {a})
    (hba_mem : b ∈ Ideal.span {a}) [Nontrivial (R ⧸ Ideal.span {a})] :
    ModuleCat.flatDimension (ModuleCat.of R (R ⧸ Ideal.span {a})) = ⊤ := by
  rw [ModuleCat.flatDimension_eq_top_iff]
  intro n hn
  exact ModuleCat.not_isZero_Tor_succ_of_periodicAnnihilator hab hba hba_mem n
    (hn (n + 1) le_rfl (ModuleCat.of R (R ⧸ Ideal.span {a})))

/-- Under alternating principal annihilators `ker(·a) = (b)`, `ker(·b) = (a)`, `b ∈ (a)` with
`R ⧸ (a)` nontrivial, `R` has infinite weak global dimension. -/
theorem Ring.weakGlobalDimension_eq_top_of_periodicAnnihilator {a b : R}
    (hab : LinearMap.ker (LinearMap.lsmul R R a) = Ideal.span {b})
    (hba : LinearMap.ker (LinearMap.lsmul R R b) = Ideal.span {a})
    (hba_mem : b ∈ Ideal.span {a}) [Nontrivial (R ⧸ Ideal.span {a})] :
    Ring.weakGlobalDimension R = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← ModuleCat.flatDimension_eq_top_of_periodicAnnihilator hab hba hba_mem]
  exact Ring.flatDimension_le_weakGlobalDimension (ModuleCat.of R (R ⧸ Ideal.span {a}))

end PeriodicAnnihilator

/-! ### Von Neumann Regular Rings and Weak Global Dimension Zero -/

section VonNeumannRegular

variable {R : Type u} [CommRing R]

/-- Every module over a commutative von Neumann regular ring is flat. -/
theorem Ring.IsVonNeumannRegular.flat_module [Ring.IsVonNeumannRegular R]
    (M : Type*) [AddCommGroup M] [Module R M] : Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_injective]
  intro J hJ
  obtain ⟨e, he, hJe⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_eq_span_of_fg hJ
  have heJ : e ∈ J := by
    rw [hJe]
    exact Ideal.mem_span_singleton_self e
  let ρ : R →ₗ[R] J :=
    { toFun := fun r ↦ ⟨r * e, J.mul_mem_left r heJ⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ e)
      map_smul' := fun r₁ r₂ ↦ Subtype.ext (mul_assoc r₁ r₂ e) }
  have hρ : ρ.comp J.subtype = LinearMap.id := by
    ext x
    have hx : x.val ∈ Ideal.span {e} := hJe ▸ x.property
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
    change x.val * e = x.val
    calc
      x.val * e = (e * r) * e := by rw [hr]
      _ = (e * e) * r := by rw [mul_comm (e * r) e, ← mul_assoc]
      _ = e * r := by rw [he.eq]
      _ = x.val := hr.symm
  refine Function.LeftInverse.injective (g := ρ.rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hρ, LinearMap.rTensor_id,
    LinearMap.id_apply]

/-- A commutative ring `R` has weak global dimension at most `0` if and only if `R` is von Neumann
regular. -/
theorem Ring.weakGlobalDimension_le_zero_iff_isVonNeumannRegular :
    Ring.weakGlobalDimension R ≤ 0 ↔ Ring.IsVonNeumannRegular R := by
  have h0 : (0 : WithBot ℕ∞) = ((0 : ℕ) : WithBot ℕ∞) := rfl
  rw [h0, Ring.weakGlobalDimension_le_iff_hasFlatDimensionLE]
  simp only [ModuleCat.hasFlatDimensionLE_zero_iff_flat]
  refine ⟨fun hflat ↦ ?_, fun _ X ↦ Ring.IsVonNeumannRegular.flat_module X⟩
  rw [Ring.isVonNeumannRegular_iff]
  intro a
  have hflat_q : Module.Flat R (R ⧸ Ideal.span {a}) := hflat (ModuleCat.of R (R ⧸ Ideal.span {a}))
  have hinj : Function.Injective ((Ideal.span {a}).subtype.rTensor (R ⧸ Ideal.span {a})) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Ideal.span {a}).injective_subtype
  have hmap0 : ((Ideal.span {a}).subtype.rTensor (R ⧸ Ideal.span {a}))
      (⟨a, Ideal.mem_span_singleton_self a⟩ ⊗ₜ[R] (1 : R ⧸ Ideal.span {a})) = 0 := by
    change a ⊗ₜ[R] (1 : R ⧸ Ideal.span {a}) = 0
    have h1 : a ⊗ₜ[R] (1 : R ⧸ Ideal.span {a}) =
        (1 : R) ⊗ₜ[R] (a • (1 : R ⧸ Ideal.span {a})) := by
      calc
        a ⊗ₜ[R] (1 : R ⧸ Ideal.span {a}) = (a • (1 : R)) ⊗ₜ[R] (1 : R ⧸ Ideal.span {a}) := by
          rw [smul_eq_mul, mul_one]
        _ = (1 : R) ⊗ₜ[R] (a • (1 : R ⧸ Ideal.span {a})) := TensorProduct.smul_tmul a 1 _
    rw [h1]
    have ha1 : a • (1 : R ⧸ Ideal.span {a}) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {a}) (a * 1) = 0
      rw [mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
    rw [ha1, TensorProduct.tmul_zero]
  have ht0 : (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span {a}) ⊗ₜ[R]
      (1 : R ⧸ Ideal.span {a}) = 0 :=
    hinj (hmap0.trans (map_zero _).symm)
  let eqv := TensorProduct.tensorQuotEquivQuotSMul (Ideal.span {a}) (Ideal.span {a})
  have hq0 : Submodule.Quotient.mk (p := Ideal.span {a} • (⊤ : Submodule R (Ideal.span {a})))
      (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span {a}) = 0 := by
    have := congrArg eqv ht0
    simpa only [eqv, map_zero, ← RingHom.map_one (Ideal.Quotient.mk (Ideal.span {a})),
      TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul] using this
  have hmem : (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span {a}) ∈
      Ideal.span {a} • (⊤ : Submodule R (Ideal.span {a})) :=
    (Submodule.Quotient.mk_eq_zero _).mp hq0
  have hspan_mem : a ∈ Ideal.span {a ^ 2} := by
    have hle : (Ideal.span {a} • (⊤ : Submodule R (Ideal.span {a}))).map (Ideal.span {a}).subtype ≤
        Ideal.span {a ^ 2} := by
      rw [Submodule.map_le_iff_le_comap, Submodule.smul_le]
      intro r hr x _
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hr
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp x.property
      change r * x.val ∈ Ideal.span {a ^ 2}
      rw [hu, hv]
      exact Ideal.mem_span_singleton.mpr ⟨u * v, by ring⟩
    exact hle ⟨⟨a, Ideal.mem_span_singleton_self a⟩, hmem, rfl⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hspan_mem
  exact ⟨x, by linear_combination -hx⟩

/-- A nontrivial commutative von Neumann regular ring has weak global dimension `0`. -/
theorem Ring.weakGlobalDimension_eq_zero_of_isVonNeumannRegular [Nontrivial R]
    [Ring.IsVonNeumannRegular R] : Ring.weakGlobalDimension R = 0 := by
  refine le_antisymm (Ring.weakGlobalDimension_le_zero_iff_isVonNeumannRegular.mpr inferInstance) ?_
  have hR : ¬ IsZero (ModuleCat.of R R) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton R
  exact ((ModuleCat.flatDimension_ge_zero_iff (ModuleCat.of R R)).mpr hR).trans
    (Ring.flatDimension_le_weakGlobalDimension (ModuleCat.of R R))

end VonNeumannRegular

/-! ### Bézout Domains and Weak Global Dimension One -/

section BezoutDomain

variable {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]

/-- Every module over a Bézout domain has flat dimension at most `1`. -/
theorem IsBezout.hasFlatDimensionLE_one (X : ModuleCat.{u} D) :
    ModuleCat.HasFlatDimensionLE X 1 := by
  let π : (X →₀ D) →ₗ[D] X := Finsupp.linearCombination D (id : X → X)
  have hπ_surj : Function.Surjective π := fun x ↦
    ⟨Finsupp.single x 1, by simp [π]⟩
  let K : Submodule D (X →₀ D) := LinearMap.ker π
  let S : ShortComplex (ModuleCat.{u} D) :=
    ModuleCat.shortComplexOfCompEqZero K.subtype π (by
      ext k
      exact k.property)
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S
      (fun x ↦ by
        change π x = 0 ↔ x ∈ LinearMap.range K.subtype
        rw [Submodule.range_subtype, LinearMap.mem_ker])
      K.injective_subtype hπ_surj
  have hK_tf : Module.IsTorsionFree D K := inferInstance
  have hK_flat : Module.Flat D S.X₁ := by
    change Module.Flat D K
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact hK_tf
  have hF_flat : Module.Flat D S.X₂ :=
    inferInstanceAs (Module.Flat D (X →₀ D))
  exact ShortComplex.ShortExact.hasFlatDimensionLE_succ_of_flat_mid hS
    ((ModuleCat.hasFlatDimensionLE_zero_iff_flat S.X₁).mpr hK_flat)

/-- Every Bézout domain has weak global dimension at most `1`. -/
theorem IsBezout.weakGlobalDimension_le_one : Ring.weakGlobalDimension D ≤ 1 := by
  have h1 : (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) := rfl
  rw [h1, Ring.weakGlobalDimension_le_iff_hasFlatDimensionLE]
  exact IsBezout.hasFlatDimensionLE_one

/-- For a nonzero nonunit `t` in a Bézout domain `D`, the cyclic module `D ⧸ (t)` has flat
dimension exactly `1`. -/
theorem IsBezout.flatDimension_quotient_span_singleton_eq_one {t : D} (ht0 : t ≠ 0)
    (htu : ¬ IsUnit t) :
    ModuleCat.flatDimension (ModuleCat.of D (D ⧸ Ideal.span {t})) = 1 := by
  let M := ModuleCat.of D (D ⧸ Ideal.span {t})
  refine le_antisymm ((ModuleCat.flatDimension_le_iff M 1).mpr (IsBezout.hasFlatDimensionLE_one M))
    ?_
  have h1 : (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) := rfl
  rw [h1, ModuleCat.flatDimension_ge_iff]
  intro hlt
  have hzero : IsZero (((CategoryTheory.Tor (ModuleCat.{u} D) 1).obj M).obj M) :=
    hlt 1 le_rfl M
  have hreg_D : IsSMulRegular D t :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ht0)
  have hreg_M : IsSMulRegular M t :=
    (ModuleCat.isZero_Tor_one_quotient_span_singleton_iff hreg_D M).mp hzero
  have hsmul : t • (1 : D ⧸ Ideal.span {t}) = t • 0 := by
    rw [smul_zero]
    change Ideal.Quotient.mk (Ideal.span {t}) (t * 1) = 0
    rw [mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  have h10 : (1 : D ⧸ Ideal.span {t}) = 0 := hreg_M hsmul
  have ht1 : t ∣ 1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10)
  exact htu (isUnit_of_dvd_one ht1)

/-- Every Bézout domain that is not a field has weak global dimension exactly `1`. -/
theorem IsBezout.weakGlobalDimension_eq_one_of_not_isField (hD : ¬ IsField D) :
    Ring.weakGlobalDimension D = 1 := by
  refine le_antisymm IsBezout.weakGlobalDimension_le_one ?_
  obtain ⟨t, ht0, htu⟩ : ∃ t : D, t ≠ 0 ∧ ¬ IsUnit t := by
    by_contra! hall
    apply hD
    refine ⟨exists_pair_ne D, mul_comm, fun {a} ha ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hall a ha
    exact ⟨↑u⁻¹, u.mul_inv⟩
  rw [← IsBezout.flatDimension_quotient_span_singleton_eq_one ht0 htu]
  exact Ring.flatDimension_le_weakGlobalDimension (ModuleCat.of D (D ⧸ Ideal.span {t}))

end BezoutDomain

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- The rational numbers `ℚ` have weak global dimension `0`. -/
theorem Ring.weakGlobalDimension_rat : Ring.weakGlobalDimension ℚ = 0 :=
  Ring.weakGlobalDimension_eq_zero_of_isVonNeumannRegular

/-- The ring of integers `ℤ` has weak global dimension `1`. -/
theorem Ring.weakGlobalDimension_int : Ring.weakGlobalDimension ℤ = 1 :=
  IsBezout.weakGlobalDimension_eq_one_of_not_isField Int.not_isField

/-- The quotient ring `ZMod 4` has infinite weak global dimension (`⊤`). -/
theorem Ring.weakGlobalDimension_zmod_four : Ring.weakGlobalDimension (ZMod 4) = ⊤ := by
  have hker : LinearMap.ker (LinearMap.lsmul (ZMod 4) (ZMod 4) (2 : ZMod 4)) =
      Ideal.span {(2 : ZMod 4)} := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul, Ideal.mem_span_singleton, dvd_def]
    revert x
    decide
  have hnt : Nontrivial (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)} := htop.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
    revert c hc
    decide
  exact Ring.weakGlobalDimension_eq_top_of_periodicAnnihilator hker hker
    (Ideal.mem_span_singleton_self (2 : ZMod 4))

end Witnesses
