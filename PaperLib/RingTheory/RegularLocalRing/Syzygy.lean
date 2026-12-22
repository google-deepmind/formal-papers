module

public import PaperLib.RingTheory.CohenMacaulay.SerreCondition
public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay
public import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
public import TauCeti.CategoryTheory.ObjectProperty.Syzygy

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.ExtLocalization
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence
import PaperLib.RingTheory.Gorenstein.Ischebeck
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Module.AuslanderReiten.Torsionfree
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.RingTheory.Depth.Bijectivity
import TauCeti.RingTheory.Depth.Dual
import TauCeti.RingTheory.IntegralClosure.Reflexive
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Syzygies, Ambient Serre Conditions, and Freeness over Regular Local Rings

Over a regular local ring `R` of Krull dimension `d`, every finitely generated `R`-module has
finite projective dimension, and `R` is Iwanaga–Gorenstein of injective dimension `d`. This module
establishes the Auslander–Bridger / Evans–Griffith characterization of `k`-th syzygies over regular
local rings together with consequences for maximal Cohen–Macaulay modules and rank-one reflexive
ideals:

1. **Maximal Cohen–Macaulay iff free**: a finitely generated module `M` over a regular local ring
   `R` is maximal Cohen–Macaulay (`Module.IsMaximalCohenMacaulay R M`) if and only if it is free
   (`Module.Free R M`), by the Auslander–Buchsbaum formula.
2. **Syzygies and ambient Serre conditions (Evans–Griffith Theorem 3.8 / Auslander–Bridger)**:
   writing `Module.IsFiniteSyzygy R k M` for `ObjectProperty.IsSyzygy` relative to finitely
   generated projective `R`-modules, a finitely generated module `M` over a regular local ring `R`
   is a `k`-th syzygy if and only if `M` satisfies the ambient Serre condition
   `Module.SatisfiesAmbientSerreS k R M`. In particular:
   - `M` is a `d`-th syzygy (`ringKrullDim R = d`) iff `M` is free iff `M` is maximal
     Cohen–Macaulay;
   - `M` is a `k`-th syzygy for all `1 ≤ k ≤ d` iff `M` is free iff `M` is maximal Cohen–Macaulay.
3. **Rank-one reflexive ideals over a Noetherian UFD / regular local ring**:
   - a finite torsion-free module `M` over a Noetherian integrally closed domain satisfying
     `Module.SatisfiesAmbientSerreS 2 R M` is reflexive (`Module.IsReflexive R M`, Bruns–Herzog
     Proposition 1.4.1(b));
   - every reflexive ideal `I` of a Noetherian UFD (and in particular every ideal of a regular
     local ring satisfying ambient `(S_2)`) is principal.

## Main declarations

- `Module.IsFiniteSyzygy`, `Module.isFiniteSyzygy_def`, `Module.isFiniteSyzygy_iff`,
  `Module.isFiniteSyzygy_zero`, `Module.IsFiniteSyzygy.of_le`, `Module.IsFiniteSyzygy.of_succ`,
  `Module.isFiniteSyzygy_of_projective`, `Module.isFiniteSyzygy_of_free`,
  `LinearEquiv.isFiniteSyzygy_iff`.
- `IsRegularLocalRing.projectiveDimension_ne_top`,
  `IsRegularLocalRing.isMaximalCohenMacaulay_iff_projective`,
  `IsRegularLocalRing.isMaximalCohenMacaulay_iff_free`.
- `IsRegularLocalRing.satisfiesAmbientSerreS_of_isFiniteSyzygy`,
  `IsRegularLocalRing.free_of_satisfiesAmbientSerreS_of_le`,
  `IsRegularLocalRing.isFiniteSyzygy_iff_free_of_ringKrullDim_le`,
  `IsRegularLocalRing.forall_isFiniteSyzygy_iff_free`,
  `IsRegularLocalRing.isTorsionFree_of_satisfiesAmbientSerreS_one`,
  `IsRegularLocalRing.isFiniteSyzygy_of_satisfiesAmbientSerreS`,
  `IsRegularLocalRing.isFiniteSyzygy_iff_satisfiesAmbientSerreS`.
- `Module.isReflexive_of_satisfiesAmbientSerreS_two`,
  `Ideal.isPrincipal_of_isReflexive_of_ufd`,
  `IsRegularLocalRing.isPrincipal_of_satisfiesAmbientSerreS_two`.

## References

* Prashanth Sridhar, *A note concerning the vanishing of local cohomology for roots in mixed
  characteristic*, arXiv:2506.09072 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open CategoryTheory Abelian IsLocalRing

namespace Module

section SyzygyDef

variable (R : Type u) [CommRing R]

/-- A left `R`-module `M : Type u` is a *finite `k`-th syzygy* if `ModuleCat.of R M` is a `k`-th
syzygy relative to finitely generated projective `R`-modules
(`CategoryTheory.ObjectProperty.IsSyzygy`). -/
def IsFiniteSyzygy (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ObjectProperty.IsSyzygy
    (fun X : ModuleCat.{u} R ↦ Module.Finite R X ∧ Module.Projective R X) k (ModuleCat.of R M)

variable {R}

/-- Definitional expansion of `Module.IsFiniteSyzygy`. -/
theorem isFiniteSyzygy_def (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M] :
    IsFiniteSyzygy R k M =
      ObjectProperty.IsSyzygy
        (fun X : ModuleCat.{u} R ↦ Module.Finite R X ∧ Module.Projective R X) k
        (ModuleCat.of R M) := rfl

/-- Unfolds `Module.IsFiniteSyzygy`. -/
@[grind =]
theorem isFiniteSyzygy_iff (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M] :
    IsFiniteSyzygy R k M ↔
      ObjectProperty.IsSyzygy
        (fun X : ModuleCat.{u} R ↦ Module.Finite R X ∧ Module.Projective R X) k
        (ModuleCat.of R M) := Iff.rfl

/-- Every module is a `0`-th finite syzygy. -/
@[simp]
theorem isFiniteSyzygy_zero (M : Type u) [AddCommGroup M] [Module R M] :
    IsFiniteSyzygy R 0 M :=
  ObjectProperty.isSyzygy_zero _ _

/-- A finite `k`-th syzygy is a finite `l`-th syzygy for every `l ≤ k`. -/
theorem IsFiniteSyzygy.of_le {k l : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsFiniteSyzygy R k M) (hlk : l ≤ k) : IsFiniteSyzygy R l M :=
  ObjectProperty.IsSyzygy.of_le hlk h

/-- A finite `(k + 1)`-st syzygy is a finite `k`-th syzygy. -/
theorem IsFiniteSyzygy.of_succ {k : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsFiniteSyzygy R (k + 1) M) : IsFiniteSyzygy R k M :=
  ObjectProperty.IsSyzygy.of_succ h

/-- `IsFiniteSyzygy` is invariant under `R`-linear equivalence. -/
theorem _root_.LinearEquiv.isFiniteSyzygy_iff {k : ℕ} {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsFiniteSyzygy R k M ↔ IsFiniteSyzygy R k N :=
  ⟨fun h ↦ (ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (P := ObjectProperty.IsSyzygy
        (fun X : ModuleCat.{u} R ↦ Module.Finite R X ∧ Module.Projective R X) k)
      e.toModuleIso h),
    fun h ↦ (ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (P := ObjectProperty.IsSyzygy
        (fun X : ModuleCat.{u} R ↦ Module.Finite R X ∧ Module.Projective R X) k)
      e.symm.toModuleIso h)⟩

private lemma shortExact_id_zero (X : ModuleCat.{u} R) :
    (ShortComplex.mk (𝟙 X) (0 : X ⟶ ModuleCat.of R PUnit) (by simp)).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (fun x ↦ by simp)
    (fun _ _ h ↦ h)
    (fun ⟨⟩ ↦ ⟨0, rfl⟩)

/-- Every finitely generated projective module is a finite `k`-th syzygy for all `k`. -/
theorem isFiniteSyzygy_of_projective (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : IsFiniteSyzygy R k M := by
  have hPUnit : ∀ m, IsFiniteSyzygy R m PUnit := fun m ↦ by
    induction m with
    | zero => exact isFiniteSyzygy_zero PUnit
    | succ m ih =>
      rw [isFiniteSyzygy_iff, ObjectProperty.isSyzygy_succ_iff]
      exact ⟨_, shortExact_id_zero (ModuleCat.of R PUnit), ⟨Iso.refl _⟩,
        ⟨inferInstance, inferInstance⟩, ih⟩
  cases k with
  | zero => exact isFiniteSyzygy_zero M
  | succ k =>
    rw [isFiniteSyzygy_iff, ObjectProperty.isSyzygy_succ_iff]
    exact ⟨_, shortExact_id_zero (ModuleCat.of R M), ⟨Iso.refl _⟩,
      ⟨inferInstance, inferInstance⟩, hPUnit k⟩

/-- Every finitely generated free module is a finite `k`-th syzygy for all `k`. -/
theorem isFiniteSyzygy_of_free (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] : IsFiniteSyzygy R k M :=
  isFiniteSyzygy_of_projective k M

end SyzygyDef

section ReflexiveIdeal

/-- **Bruns–Herzog Proposition 1.4.1(b)**: over a Noetherian integrally closed domain `R`, a
finitely generated torsion-free module `M` satisfying the ambient Serre condition `(S_2)` is
reflexive (`Module.IsReflexive R M`). -/
theorem isReflexive_of_satisfiesAmbientSerreS_two {R M : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] (hS2 : Module.SatisfiesAmbientSerreS 2 R M) :
    Module.IsReflexive R M := by
  have := Module.finitePresentation_of_finite R M
  have := Module.finitePresentation_of_finite R (Module.Dual R M)
  have := Module.finitePresentation_of_finite R (Module.Dual R (Module.Dual R M))
  constructor
  apply LinearMap.bijective_of_depth_of_addCommGroup
  intro p _
  by_cases hp : p.height ≤ 1
  · left
    exact p.bijective_localizedModule_map_dual_eval_of_height_le_one hp
  · right
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
      exact WithBot.coe_le_coe.mpr (not_lt.mp fun h ↦ hp (ENat.lt_two_iff.mp h))
    have hdepthM : (2 : ℕ∞) ≤ depth (ModuleCat.of (Localization.AtPrime p)
        (LocalizedModule p.primeCompl M)) := by
      have hsp := hS2 p
      have h2' : ((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p) := h2
      rw [min_eq_left h2'] at hsp
      exact WithBot.coe_le_coe.mp hsp
    have : IsIntegrallyClosed (Localization.AtPrime p) :=
      isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors
    have hdepthR : (2 : ℕ∞) ≤ depth (ModuleCat.of (Localization.AtPrime p)
        (Localization.AtPrime p)) :=
      IsLocalRing.two_le_depth_of_isIntegrallyClosed h2
    refine ⟨hdepthM, ?_⟩
    apply (Ideal.FG.one_le_depth_localizedModule_iff (IsNoetherian.noetherian p)).mp
    exact one_le_two.trans (Ideal.le_depth_localizedModule_dual (M := Module.Dual R M) p le_rfl
      hdepthR)

end ReflexiveIdeal

end Module

namespace Ideal

/-- Over a Noetherian unique factorization domain `R`, every reflexive ideal `I : Ideal R` is
principal (`I.IsPrincipal`). -/
theorem isPrincipal_of_isReflexive_of_ufd {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] (I : Ideal R)
    [hRefl : Module.IsReflexive R I] : I.IsPrincipal := by
  by_cases hI : I = ⊥
  · subst hI; exact ⟨⟨0, by simp⟩⟩
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I)
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : StrongNormalizedGCDMonoid R := UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid R
  let g : R := s.gcd id
  have hg_dvd : ∀ x ∈ I, g ∣ x := by
    intro x hx
    rw [← hs] at hx
    refine Submodule.span_induction (fun y hy ↦ Finset.gcd_dvd hy) (dvd_zero g)
      (fun _ _ _ _ ha hb ↦ dvd_add ha hb) (fun r _ _ ha ↦ dvd_mul_of_dvd_right ha r) hx
  have hg0 : g ≠ 0 := by
    intro h0
    apply hI
    rw [eq_bot_iff]
    intro x hx
    have hdx := hg_dvd x hx
    rw [h0, zero_dvd_iff] at hdx
    exact hdx
  have hdiv : ∀ x : I, ∃ q : R, g * q = x.val := fun x ↦ by
    obtain ⟨q, hq⟩ := hg_dvd x.val x.property
    exact ⟨q, hq.symm⟩
  choose divG hdivG using hdiv
  let φ : Module.Dual R I :=
    { toFun := divG
      map_add' := fun x y ↦ mul_left_cancel₀ hg0 (by
        rw [mul_add, hdivG x, hdivG y, hdivG (x + y)]; rfl)
      map_smul' := fun r x ↦ mul_left_cancel₀ hg0 (by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_left_comm, hdivG x, hdivG (r • x), SetLike.val_smul, smul_eq_mul]) }
  have hcomm : ∀ (f : Module.Dual R I) (x y : I), divG y * f x = divG x * f y := fun f x y ↦ by
    apply mul_left_cancel₀ hg0
    calc g * (divG y * f x) = (g * divG y) * f x := (mul_assoc _ _ _).symm
      _ = y.val * f x := by rw [hdivG y]
      _ = f (y.val • x) := (f.map_smul y.val x).symm
      _ = f (x.val • y) := congrArg f (Subtype.ext (by simp [mul_comm]))
      _ = x.val * f y := f.map_smul x.val y
      _ = (g * divG x) * f y := by rw [hdivG x]
      _ = g * (divG x * f y) := mul_assoc _ _ _
  have hdiv_dvd_f : ∀ (f : Module.Dual R I), ∃ c : R, ∀ x : I, f x = c * divG x := by
    intro f
    obtain ⟨x₀, hx₀I, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    let a₀ : I := ⟨x₀, hx₀I⟩
    have hda₀ : divG a₀ ≠ 0 := fun h0 ↦ hx₀0 (by
      have h1 := hdivG a₀
      rw [h0, mul_zero] at h1
      exact h1.symm)
    have hdvd : divG a₀ ∣ f a₀ := by
      have hgcd_unit : IsUnit
          (s.attach.gcd fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩) := by
        have hmul_gcd : g * (s.attach.gcd fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩)
            ∣ g := by
          refine Finset.dvd_gcd fun y hy ↦ ?_
          have h1 : (s.attach.gcd fun z ↦ divG ⟨z.val, hs ▸ Ideal.subset_span z.property⟩) ∣
              divG ⟨y, hs ▸ Ideal.subset_span hy⟩ :=
            Finset.gcd_dvd (Finset.mem_attach s ⟨y, hy⟩)
          have h2 := mul_dvd_mul_left g h1
          rwa [hdivG ⟨y, hs ▸ Ideal.subset_span hy⟩] at h2
        obtain ⟨u, hu⟩ := hmul_gcd
        have hu1 : (s.attach.gcd fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩) * u = 1 :=
          mul_left_cancel₀ hg0 (by
            calc g * ((s.attach.gcd fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩) * u) =
                g * (s.attach.gcd fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩) * u :=
                    by ring
              _ = g := hu.symm
              _ = g * 1 := (mul_one g).symm)
        exact isUnit_iff_exists_inv.mpr ⟨u, hu1⟩
      have hdvd_all : ∀ y ∈ s.attach,
          divG a₀ ∣ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩ * f a₀ := fun y _ ↦
        ⟨f ⟨y.val, hs ▸ Ideal.subset_span y.property⟩,
          hcomm f a₀ ⟨y.val, hs ▸ Ideal.subset_span y.property⟩⟩
      have hdvd_gcd : divG a₀ ∣
          s.attach.gcd (fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩ * f a₀) :=
        Finset.dvd_gcd hdvd_all
      have hgcd_eq : Associated
          (s.attach.gcd (fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩ * f a₀))
          ((s.attach.gcd fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩) * f a₀) := by
        have hmul := Finset.gcd_mul_left (s := s.attach) (a := f a₀)
          (f := fun y ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩)
        have hfun : (fun y : {x // x ∈ s} ↦ divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩ * f
            a₀) =
            (fun y : {x // x ∈ s} ↦ f a₀ * divG ⟨y.val, hs ▸ Ideal.subset_span y.property⟩) :=
          funext fun y ↦ mul_comm _ _
        rw [hfun, hmul, mul_comm _ (f a₀)]
        exact (normalize_associated (f a₀)).mul_right _
      exact (hdvd_gcd.trans hgcd_eq.dvd).trans
        (by
          obtain ⟨u, hu⟩ := hgcd_unit
          exact ⟨(u⁻¹ : Rˣ), by rw [← hu, mul_comm (u : R), mul_assoc, Units.mul_inv, mul_one]⟩)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, fun x ↦ mul_left_cancel₀ hda₀ ?_⟩
    calc divG a₀ * f x = divG x * f a₀ := hcomm f x a₀
      _ = divG x * (divG a₀ * c) := by rw [hc]
      _ = divG a₀ * (c * divG x) := by ring
  choose coeff hcoeff using hdiv_dvd_f
  let Φ : Module.Dual R (Module.Dual R I) :=
    { toFun := coeff
      map_add' := fun f₁ f₂ ↦ by
        obtain ⟨x₀, hx₀I, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        have hda₀ : divG ⟨x₀, hx₀I⟩ ≠ 0 := fun h0 ↦ hx₀0 (by
          have h1 := hdivG ⟨x₀, hx₀I⟩; rw [h0, mul_zero] at h1; exact h1.symm)
        exact mul_right_cancel₀ hda₀ (by
          rw [add_mul, ← hcoeff f₁, ← hcoeff f₂, ← hcoeff (f₁ + f₂)]; rfl)
      map_smul' := fun r f ↦ by
        obtain ⟨x₀, hx₀I, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        have hda₀ : divG ⟨x₀, hx₀I⟩ ≠ 0 := fun h0 ↦ hx₀0 (by
          have h1 := hdivG ⟨x₀, hx₀I⟩; rw [h0, mul_zero] at h1; exact h1.symm)
        exact mul_right_cancel₀ hda₀ (by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [mul_assoc, ← hcoeff f, ← hcoeff (r • f)]; rfl) }
  obtain ⟨x₀, hx₀⟩ := hRefl.bijective_dual_eval'.2 Φ
  have hx₀_eq : x₀.val = g := by
    have hφ : Module.Dual.eval R I x₀ φ = Φ φ := congrArg (fun F ↦ F φ) hx₀
    have hcoeff_φ : coeff φ = 1 := by
      obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have hdy : divG ⟨y, hyI⟩ ≠ 0 := fun h0 ↦ hy0 (by
        have h1 := hdivG ⟨y, hyI⟩; rw [h0, mul_zero] at h1; exact h1.symm)
      exact mul_right_cancel₀ hdy (by rw [one_mul, ← hcoeff φ]; rfl)
    have hdiv_x₀ : divG x₀ = 1 := by
      simpa [Φ, hcoeff_φ, φ] using hφ
    rw [← hdivG x₀, hdiv_x₀, mul_one]
  refine ⟨⟨g, le_antisymm ?_ ?_⟩⟩
  · intro x hx
    rw [Ideal.mem_span_singleton]
    exact hg_dvd x hx
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hx₀_eq ▸ x₀.property

end Ideal

namespace IsRegularLocalRing

section FreeAndMCM

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Over a regular local ring `R`, every `R`-module `M` has finite projective dimension. -/
theorem projectiveDimension_ne_top [Small.{v} R] :
    projectiveDimension (ModuleCat.of R M) ≠ ⊤ := by
  let d := (maximalIdeal R).spanFinrank
  have hd : ringKrullDim R = (d : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have : HasProjectiveDimensionLE (ModuleCat.of R M) d :=
    TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE (hd.le) (ModuleCat.of R M)
  have hle : projectiveDimension (ModuleCat.of R M) ≤ d :=
    (projectiveDimension_le_iff (ModuleCat.of R M) d).mpr inferInstance
  have hne : ((d : ℕ) : WithBot ℕ∞) ≠ ⊤ := by
    intro h
    exact ENat.natCast_ne_top d (WithBot.coe_inj.mp h)
  exact ne_top_of_le_ne_top hne hle

/-- Over a regular local ring `R`, a finitely generated `R`-module `M` is maximal Cohen–Macaulay
if and only if it is projective. -/
theorem isMaximalCohenMacaulay_iff_projective [Small.{v} R] [Module.Finite R M] :
    Module.IsMaximalCohenMacaulay R M ↔ Module.Projective R M := by
  constructor
  · intro hMCM
    rcases subsingleton_or_nontrivial M with _ | _
    · infer_instance
    · have hdepthR : (depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R := by
        rw [(TauCeti.IsRegularLocalRing.isCohenMacaulay (R := R)).depth_eq,
          Module.supportDim_self_eq_ringKrullDim]
      have hdepthM : (depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
        (Module.isMaximalCohenMacaulay_iff_depth_eq_ringKrullDim (R := R) (M := M)).mp hMCM
      have hAB := ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of R M)
        (projectiveDimension_ne_top (R := R) (M := M))
      rw [hdepthM, hdepthR] at hAB
      let d := (maximalIdeal R).spanFinrank
      have hd : ringKrullDim R = (d : WithBot ℕ∞) :=
        (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
      rw [hd] at hAB
      have hpd0 : projectiveDimension (ModuleCat.of R M) = 0 := by
        cases hp : projectiveDimension (ModuleCat.of R M) with
        | bot =>
          have hzero := (projectiveDimension_eq_bot_iff _).mp hp
          exact absurd (ModuleCat.isZero_iff_subsingleton.mp hzero) (not_subsingleton M)
        | coe n =>
          cases n with
          | top => exact absurd hp (projectiveDimension_ne_top (R := R) (M := M))
          | coe m =>
            rw [hp] at hAB
            have hmd : m + d = d := by exact_mod_cast hAB
            have hm0 : m = 0 := by omega
            subst hm0; rfl
      have hproj : Projective (ModuleCat.of R M) :=
        ((projectiveDimension_eq_zero_iff _).mp hpd0).1
      exact (IsProjective.iff_projective M).mpr hproj
  · intro hproj
    exact Module.isMaximalCohenMacaulay_of_projective R
      TauCeti.IsRegularLocalRing.isCohenMacaulay M

/-- Over a regular local ring `R`, a finitely generated `R`-module `M` is maximal Cohen–Macaulay
if and only if it is free. -/
theorem isMaximalCohenMacaulay_iff_free [Small.{v} R] [Module.Finite R M] :
    Module.IsMaximalCohenMacaulay R M ↔ Module.Free R M := by
  rw [isMaximalCohenMacaulay_iff_projective]
  exact ⟨fun _ ↦ Module.free_of_flat_of_isLocalRing, fun _ ↦ inferInstance⟩

/-- Over a regular local ring `R`, every ideal `I` satisfying the ambient Serre condition `(S_2)`
is principal. -/
theorem isPrincipal_of_satisfiesAmbientSerreS_two (I : Ideal R)
    (hS2 : Module.SatisfiesAmbientSerreS 2 R I) :
    I.IsPrincipal := by
  have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  have : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : Module.IsReflexive R I := Module.isReflexive_of_satisfiesAmbientSerreS_two hS2
  exact Ideal.isPrincipal_of_isReflexive_of_ufd I

end FreeAndMCM

section SyzygySerre

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

private lemma depth_ge_min_of_isSyzygy_local {k : ℕ} {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {M : Type u} [AddCommGroup M] [Module A M]
    (h : Module.IsFiniteSyzygy A k M) :
    min (k : WithBot ℕ∞) (ringKrullDim A) ≤ (depth (ModuleCat.of A M) : WithBot ℕ∞) := by
  induction k generalizing M with
  | zero =>
    exact (min_le_left _ _).trans (by exact_mod_cast zero_le)
  | succ k ih =>
    rw [Module.isFiniteSyzygy_iff, ObjectProperty.isSyzygy_succ_iff] at h
    obtain ⟨S, hS, ⟨e⟩, ⟨hfinQ, hprojQ⟩, hX3⟩ := h
    have hdepthM : depth (ModuleCat.of A M) = depth S.X₁ :=
      depth_eq_of_linearEquiv e.toLinearEquiv
    rw [hdepthM]
    rcases subsingleton_or_nontrivial S.X₂ with _ | _
    · have hf : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
      have : Subsingleton S.X₁ := hf.subsingleton
      rw [depth_eq_top_of_subsingleton]
      exact le_top
    · have : Module.Free A S.X₂ := Module.free_of_flat_of_isLocalRing
      have hdepQ : (depth S.X₂ : WithBot ℕ∞) = ringKrullDim A := by
        rw [depth_eq_depth_self_of_free S.X₂,
          (TauCeti.IsRegularLocalRing.isCohenMacaulay (R := A)).depth_eq,
          Module.supportDim_self_eq_ringKrullDim]
      have hex : Function.Exact S.f.hom S.g.hom :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
      have hf : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
      have hg : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
      have hdepth_step : min (depth S.X₂) (depth S.X₃ + 1) ≤ depth S.X₁ :=
        depth_min_snd_trd_add_one_le_fst_of_exact S.f.hom S.g.hom hex hf hg
      have hX3_bound : min (k : WithBot ℕ∞) (ringKrullDim A) ≤ (depth S.X₃ : WithBot ℕ∞) :=
        ih hX3
      have hle1 : min ((k + 1 : ℕ) : WithBot ℕ∞) (ringKrullDim A) ≤
          min (depth S.X₂ : WithBot ℕ∞) ((depth S.X₃ : WithBot ℕ∞) + 1) := by
        rw [hdepQ]
        refine le_min (min_le_right _ _) ?_
        have h1 : min (k : WithBot ℕ∞) (ringKrullDim A) + 1 ≤ (depth S.X₃ : WithBot ℕ∞) + 1 :=
          add_le_add_left hX3_bound 1
        refine le_trans ?_ h1
        by_cases hkr : (k : WithBot ℕ∞) ≤ ringKrullDim A
        · rw [min_eq_left hkr]
          exact (min_le_left _ _).trans (by norm_cast)
        · rw [min_eq_right (le_of_not_ge hkr)]
          have h01 : (0 : WithBot ℕ∞) ≤ 1 := by exact_mod_cast Nat.zero_le 1
          exact (min_le_right _ _).trans (le_add_of_nonneg_right h01)
      have hle2 : min (depth S.X₂ : WithBot ℕ∞) ((depth S.X₃ : WithBot ℕ∞) + 1) ≤
          (depth S.X₁ : WithBot ℕ∞) := by
        exact_mod_cast hdepth_step
      exact hle1.trans hle2

/-- Over a regular local ring `R`, every finite `k`-th syzygy satisfies the ambient Serre
condition `Module.SatisfiesAmbientSerreS k R M`. -/
theorem satisfiesAmbientSerreS_of_isFiniteSyzygy {k : ℕ} {M : Type u} [AddCommGroup M]
    [Module R M] (h : Module.IsFiniteSyzygy R k M) :
    Module.SatisfiesAmbientSerreS k R M := by
  have : IsRegularRing R := TauCeti.isRegularRing_of_isRegularLocalRing
  rw [Module.satisfiesAmbientSerreS_iff]
  intro p _
  have : IsRegularLocalRing (Localization.AtPrime p) := inferInstance
  let F := ModuleCat.localizedModuleFunctor.{u} p.primeCompl
  have hF : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact → (S.map F).ShortExact :=
    fun S hS ↦ hS.map_of_exact F
  have hP : ∀ Q : ModuleCat.{u} R,
      (Module.Finite R Q ∧ Module.Projective R Q) →
        (Module.Finite (Localization.AtPrime p) (F.obj Q) ∧
          Module.Projective (Localization.AtPrime p) (F.obj Q)) := fun Q ⟨hfin, hproj⟩ ↦ by
    have : Module.Finite R Q := hfin
    have : Module.Projective R Q := hproj
    let eShrink : F.obj Q ≃ₗ[Localization.AtPrime p] LocalizedModule p.primeCompl Q :=
      Shrink.linearEquiv (Localization.AtPrime p) (LocalizedModule p.primeCompl Q)
    have hfinLoc : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl Q) :=
      Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl Q)
    exact ⟨Module.Finite.equiv eShrink.symm, Module.Projective.of_equiv eShrink.symm⟩
  have hloc : Module.IsFiniteSyzygy (Localization.AtPrime p) k (F.obj (ModuleCat.of R M)) :=
    ObjectProperty.IsSyzygy.map F hF hP h
  let eM : F.obj (ModuleCat.of R M) ≃ₗ[Localization.AtPrime p]
      LocalizedModule p.primeCompl M :=
    Shrink.linearEquiv (Localization.AtPrime p) (LocalizedModule p.primeCompl M)
  rw [← depth_eq_of_linearEquiv eM]
  exact depth_ge_min_of_isSyzygy_local hloc

/-- Over a regular local ring `R`, a finitely generated module `M` satisfying the ambient Serre
condition `(S_d)` at `d = dim R` is free (and maximal Cohen–Macaulay). -/
theorem free_of_satisfiesAmbientSerreS_of_le {k : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hdim : ringKrullDim R ≤ (k : WithBot ℕ∞))
    (hSk : Module.SatisfiesAmbientSerreS k R M) : Module.Free R M := by
  rw [← isMaximalCohenMacaulay_iff_free]
  refine ⟨inferInstance, ?_⟩
  let 𝔪 := maximalIdeal R
  have hsp := hSk 𝔪
  have hdim_eq : ringKrullDim (Localization.AtPrime 𝔪) = ringKrullDim R := by
    let eR : R ≃+* Localization.AtPrime 𝔪 :=
      (IsLocalization.atUnits R 𝔪.primeCompl (fun x hx ↦ by
        rw [IsUnit.mem_submonoid_iff]
        have hx' : x ∉ maximalIdeal R := hx
        exact not_not.mp ((IsLocalRing.mem_maximalIdeal x).not.mp hx'))).toRingEquiv
    exact (ringKrullDim_eq_of_ringEquiv eR).symm
  rw [hdim_eq, min_eq_right hdim] at hsp
  -- Use `Ideal.depth_restrictScalars_eq_map` to compare `depth_R M` with `depth_{R_𝔪} M_𝔪`!
  have hdep_eq : depth (ModuleCat.of (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M)) =
      depth (ModuleCat.of R M) := by
    have h1 : (maximalIdeal R).depth (ModuleCat.of R (LocalizedModule 𝔪.primeCompl M)) =
        depth (ModuleCat.of (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M)) := by
      have hmap : (maximalIdeal R).map (algebraMap R (Localization.AtPrime 𝔪)) =
          maximalIdeal (Localization.AtPrime 𝔪) :=
        IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 (Localization.AtPrime 𝔪)
      have hfinLoc : Module.Finite (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M) :=
        Module.Finite.of_isLocalizedModule 𝔪.primeCompl (LocalizedModule.mkLinearMap 𝔪.primeCompl M)
      rw [Ideal.depth_restrictScalars_eq_map (A := R) (S := Localization.AtPrime 𝔪)
        (N := LocalizedModule 𝔪.primeCompl M) (maximalIdeal R), hmap]
      rfl
    have hbij : Function.Bijective (LocalizedModule.mkLinearMap 𝔪.primeCompl M) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        have hx0 : LocalizedModule.mk x (1 : 𝔪.primeCompl) = LocalizedModule.mk (0 : M) 1 := by
          simpa only [LocalizedModule.mkLinearMap_apply, LocalizedModule.zero_mk] using hx
        rw [LocalizedModule.mk_eq] at hx0
        obtain ⟨⟨s, hs⟩, hsx⟩ := hx0
        simp only [one_smul, smul_zero] at hsx
        have hunit : IsUnit s := not_not.mp ((IsLocalRing.mem_maximalIdeal s).not.mp hs)
        obtain ⟨u, rfl⟩ := hunit
        simpa [Units.smul_def, smul_smul, smul_zero] using congrArg (fun y ↦ (u⁻¹ : Rˣ) • y) hsx
      · intro y
        induction y using LocalizedModule.induction_on with
        | h x s =>
          have hunit : IsUnit s.val :=
              not_not.mp ((IsLocalRing.mem_maximalIdeal s.val).not.mp s.property)
          obtain ⟨u, hu⟩ := hunit
          refine ⟨(u⁻¹ : Rˣ) • x, ?_⟩
          rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, ← hu, ← Units.smul_def, smul_smul,
            mul_inv_cancel]
    let eM : M ≃ₗ[R] LocalizedModule 𝔪.primeCompl M :=
      LinearEquiv.ofBijective (LocalizedModule.mkLinearMap 𝔪.primeCompl M) hbij
    rw [← h1]
    exact (depth_eq_of_linearEquiv eM).symm
  rwa [hdep_eq] at hsp

/-- Over a regular local ring `R` of dimension `d`, a finitely generated module `M` is a finite
`d`-th syzygy if and only if it is free. -/
theorem isFiniteSyzygy_iff_free_of_ringKrullDim_le {k : ℕ} {M : Type u} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hdim : ringKrullDim R ≤ (k : WithBot ℕ∞)) :
    Module.IsFiniteSyzygy R k M ↔ Module.Free R M :=
  ⟨fun h ↦ free_of_satisfiesAmbientSerreS_of_le hdim (satisfiesAmbientSerreS_of_isFiniteSyzygy h),
    fun _ ↦ Module.isFiniteSyzygy_of_free k M⟩

/-- Over a regular local ring `R` of dimension `d ≥ 1`, a finitely generated module `M` is a finite
`n`-th syzygy for all `1 ≤ n ≤ d` if and only if it is free. -/
theorem forall_isFiniteSyzygy_iff_free {d : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hdim : ringKrullDim R = (d : WithBot ℕ∞)) (hd : 1 ≤ d) :
    (∀ n : ℕ, 1 ≤ n → n ≤ d → Module.IsFiniteSyzygy R n M) ↔ Module.Free R M :=
  ⟨fun h ↦ (isFiniteSyzygy_iff_free_of_ringKrullDim_le (hdim.le)).mp (h d hd le_rfl),
    fun _ n _ _ ↦ Module.isFiniteSyzygy_of_free n M⟩

/-- Over a Noetherian domain `A`, an `A`-module `M` satisfying the ambient Serre condition `(S_1)`
is torsion-free (`Module.IsTorsionFree A M`). -/
theorem isTorsionFree_of_satisfiesAmbientSerreS_one {A M : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M]
    (hS1 : Module.SatisfiesAmbientSerreS 1 A M) : Module.IsTorsionFree A M := by
  have hass : associatedPrimes A M ⊆ minimalPrimes A :=
    (Module.satisfiesAmbientSerreS_one_iff (R := A) (M := M)).mp hS1
  have hreg : ∀ r : A, r ≠ 0 → IsSMulRegular M r := fun r hr ↦ by
    have hnot : r ∉ ⋃ p ∈ associatedPrimes A M, (p : Set A) := by
      simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
      intro p hp hrp
      have hmin : p ∈ minimalPrimes A := hass hp
      have hpbot : p = ⊥ :=
        le_antisymm (hmin.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
      exact hr (by simpa [hpbot] using hrp)
    rw [biUnion_associatedPrimes_eq_compl_regular A M] at hnot
    exact of_not_not hnot
  refine ⟨fun {r} hr ↦ ?_⟩
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    have h1 : (0 : A) * 1 = (0 : A) * 0 := by simp
    exact one_ne_zero (hr.left h1)
  exact hreg r hr0

/-- Over a Noetherian domain `A`, every finitely generated torsion-free module `M` is torsionless:
evaluating a finite generating family of `Module.Dual A M` gives an injective linear map
`j : M →ₗ[A] (Fin n → A)` whose dual `j.dualMap` is surjective. -/
private lemma exists_injective_pi_surjective_dual {A M : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.IsTorsionFree A M] :
    ∃ (n : ℕ) (j : M →ₗ[A] (Fin n → A)),
      Function.Injective j ∧ Function.Surjective j.dualMap := by
  have hfinDual : Module.Finite A (Module.Dual A M) := by
    obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' A M
    exact Module.Finite.of_injective π.dualMap (LinearMap.dualMap_injective_of_surjective hπ)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := Module.Dual A M)
  let j : M →ₗ[A] (Fin n → A) := LinearMap.pi s
  have hj_dual_surj : Function.Surjective j.dualMap := fun φ ↦ by
    have hmem : φ ∈ Submodule.span A (Set.range s) := hs.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨∑ i : Fin n, c i • LinearMap.proj i, ?_⟩
    ext m
    simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, LinearMap.pi_apply, j]
    rw [← hc]
    simp [LinearMap.sum_apply, LinearMap.smul_apply]
  have hj_inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hall : ∀ φ : Module.Dual A M, φ m = 0 := fun φ ↦ by
      obtain ⟨ψ, rfl⟩ := hj_dual_surj φ
      change ψ (j m) = 0
      rw [hm, map_zero]
    by_contra hm0
    let K := FractionRing A
    let V := LocalizedModule (nonZeroDivisors A) M
    have hinjV : Function.Injective (LocalizedModule.mkLinearMap (nonZeroDivisors A) M) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx0 : LocalizedModule.mk x (1 : nonZeroDivisors A) = LocalizedModule.mk (0 : M) 1 := by
        simpa only [LocalizedModule.mkLinearMap_apply, LocalizedModule.zero_mk] using hx
      rw [LocalizedModule.mk_eq] at hx0
      obtain ⟨⟨c, hc⟩, hcx⟩ := hx0
      simp only [one_smul, smul_zero] at hcx
      exact smul_eq_zero.mp hcx |>.resolve_left (nonZeroDivisors.ne_zero hc)
    let mK : V := LocalizedModule.mkLinearMap (nonZeroDivisors A) M m
    have hmK0 : mK ≠ 0 := fun h0 ↦ hm0 (hinjV (h0.trans (map_zero _).symm))
    have : Module.Finite K V := Module.Finite.of_isLocalizedModule (nonZeroDivisors A)
      (LocalizedModule.mkLinearMap (nonZeroDivisors A) M)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual K V, ψ mK ≠ 0 := by
      let b := Module.Basis.ofVectorSpace K V
      have hex : ∃ i, b.repr mK i ≠ 0 := by
        by_contra! h0
        exact hmK0 (b.repr.injective (by rw [map_zero]; exact Finsupp.ext h0))
      obtain ⟨i, hi⟩ := hex
      exact ⟨b.coord i, hi⟩
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := M)
    have hdenom : ∀ x ∈ t, ∃ (d : nonZeroDivisors A) (r : A),
        algebraMap A K r = (algebraMap A K d.val) *
          ψ (LocalizedModule.mkLinearMap (nonZeroDivisors A) M x) := by
      intro x _
      obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors A)
        (ψ (LocalizedModule.mkLinearMap (nonZeroDivisors A) M x))
      exact ⟨d, r, by rw [mul_comm]; exact hrd.symm⟩
    classical
    choose dF rF hdF using fun x : t ↦ hdenom x.val x.property
    let D : nonZeroDivisors A := ∏ x ∈ t.attach, dF x
    have hD_mem : ∀ x : M, ∃ r : A, algebraMap A K r =
        algebraMap A K D.val * ψ (LocalizedModule.mkLinearMap (nonZeroDivisors A) M x) := by
      intro x
      have hx : x ∈ Submodule.span A (t : Set M) := ht.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, by simp⟩
        (fun a b _ _ ⟨ra, hra⟩ ⟨rb, hrb⟩ ↦ ⟨ra + rb, by
          simp only [map_add, mul_add, hra, hrb]⟩)
        (fun c a _ ⟨ra, hra⟩ ↦ ⟨c * ra, by
          simp only [map_mul, LinearMap.map_smul, ← algebraMap_smul K c, smul_eq_mul]
          rw [hra]; ring⟩) hx
      let y' : t := ⟨y, hy⟩
      have hdiv : dF y' ∣ D := Finset.dvd_prod_of_mem dF (Finset.mem_attach t y')
      obtain ⟨Q, hQ⟩ := hdiv
      refine ⟨Q.val * rF y', ?_⟩
      calc algebraMap A K (Q.val * rF y') = algebraMap A K Q.val * algebraMap A K (rF y') :=
            map_mul _ _ _
        _ = algebraMap A K Q.val * (algebraMap A K (dF y').val *
              ψ (LocalizedModule.mkLinearMap (nonZeroDivisors A) M y)) := by rw [hdF y']
        _ = algebraMap A K ((dF y').val * Q.val) *
              ψ (LocalizedModule.mkLinearMap (nonZeroDivisors A) M y) := by rw [map_mul]; ring
        _ = algebraMap A K D.val * ψ (LocalizedModule.mkLinearMap (nonZeroDivisors A) M y) := by
              rw [← Submonoid.coe_mul, ← hQ]
    choose φFun hφFun using hD_mem
    have hinjK : Function.Injective (algebraMap A K) :=
      IsFractionRing.injective A K
    let φ : Module.Dual A M :=
      { toFun := φFun
        map_add' := fun a b ↦ hinjK (by
          simp only [map_add, hφFun, mul_add])
        map_smul' := fun c a ↦ hinjK (by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul, hφFun, LinearMap.map_smul,
            ← algebraMap_smul K c]
          ring) }
    have hφm : φFun m = 0 := hall φ
    have hzero : algebraMap A K D.val * ψ mK = 0 := by
      rw [← hφFun m, hφm, map_zero]
    have hD0 : algebraMap A K D.val ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero D.property (hinjK (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hzero).resolve_left hD0 |> hψ
  exact ⟨n, j, hj_inj, hj_dual_surj⟩

/-- If `j : M →ₗ[B] P` has surjective dual `j.dualMap`, then for a finite presentation `M` and
any submonoid `S`, `(LocalizedModule.map S j).dualMap` is surjective over `Localization S`. -/
private lemma dualMap_localizedModule_map_surjective {B M P : Type u} [CommRing B]
    [AddCommGroup M] [Module B M] [Module.FinitePresentation B M]
    [AddCommGroup P] [Module B P]
    (S : Submonoid B) {j : M →ₗ[B] P} (hj : Function.Surjective j.dualMap) :
    Function.Surjective (LocalizedModule.map S j).dualMap := by
  intro φ
  let A := Localization S
  let mkM := LocalizedModule.mkLinearMap S M
  let mkP := LocalizedModule.mkLinearMap S P
  let dM := IsLocalizedModule.mapExtendScalars S mkM (Algebra.linearMap B A) A
  let dP := IsLocalizedModule.mapExtendScalars S mkP (Algebra.linearMap B A) A
  obtain ⟨⟨ψ, ⟨s, hs⟩⟩, hψ⟩ := IsLocalizedModule.surj S dM φ
  obtain ⟨χ, hχ⟩ := hj ψ
  refine ⟨IsLocalization.mk' A (1 : B) ⟨s, hs⟩ • dP χ, ?_⟩
  have hcomp : dM ψ = (dP χ) ∘ₗ (LocalizedModule.map S j) := by
    apply LinearMap.restrictScalars_injective B
    apply IsLocalizedModule.linearMap_ext S mkM (Algebra.linearMap B A)
    ext x
    change dM ψ (mkM x) = dP χ (LocalizedModule.map S j (mkM x))
    have hmap : LocalizedModule.map S j (mkM x) = mkP (j x) :=
      LocalizedModule.map_mk S j x 1
    rw [hmap]
    simp only [dM, dP, IsLocalizedModule.mapExtendScalars_apply_apply,
      IsLocalizedModule.map_apply, Algebra.linearMap_apply]
    exact congrArg (algebraMap B A) (LinearMap.congr_fun hχ x).symm
  have hs_unit : IsLocalization.mk' A (1 : B) ⟨s, hs⟩ * algebraMap B A s = 1 := by
    rw [mul_comm, ← IsLocalization.mk'_one (M := S) A s,
      ← IsLocalization.mk'_mul, mul_one, one_mul, IsLocalization.mk'_self]
  have h1 : algebraMap B A s • φ = dM ψ := by
    change (⟨s, hs⟩ : S) • φ = dM ψ at hψ
    simpa only [Submonoid.smul_def, algebraMap_smul] using hψ
  ext v
  change (IsLocalization.mk' A (1 : B) ⟨s, hs⟩ • dP χ) (LocalizedModule.map S j v) = φ v
  calc (IsLocalization.mk' A (1 : B) ⟨s, hs⟩ • dP χ) (LocalizedModule.map S j v)
      = IsLocalization.mk' A (1 : B) ⟨s, hs⟩ * ((dP χ ∘ₗ LocalizedModule.map S j) v) := rfl
    _ = IsLocalization.mk' A (1 : B) ⟨s, hs⟩ * dM ψ v := by rw [← hcomp]
    _ = IsLocalization.mk' A (1 : B) ⟨s, hs⟩ * (algebraMap B A s * φ v) := by
          rw [← h1]; rfl
    _ = (IsLocalization.mk' A (1 : B) ⟨s, hs⟩ * algebraMap B A s) * φ v := by ring
    _ = φ v := by rw [hs_unit, one_mul]

/-- A short exact sequence `0 → M → P → N → 0` with `P` projective, `M` finite free, and
`j.dualMap` surjective splits, making `N` projective. -/
private lemma projective_of_exact_of_dualMap_surjective {A M P N : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Free A M]
    [AddCommGroup P] [Module A P] [Module.Projective A P]
    [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] P) (g : P →ₗ[A] N) (hex : Function.Exact f g) (hg : Function.Surjective g)
    (hdual : Function.Surjective f.dualMap) : Module.Projective A N := by
  let b := Module.Free.chooseBasis A M
  have : Fintype (Module.Free.ChooseBasisIndex A M) := Module.Free.ChooseBasisIndex.fintype A M
  choose liftCoord hliftCoord using fun idx ↦ hdual (b.coord idx)
  let r : P →ₗ[A] M := ∑ idx, (liftCoord idx).smulRight (b idx)
  have hretract : r.comp f = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, r, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
    have hterm : ∀ idx, liftCoord idx (f x) = b.coord idx x := fun idx ↦
      LinearMap.congr_fun (hliftCoord idx) x
    simp_rw [hterm]
    exact b.sum_repr x
  choose pre hpre using hg
  let sec : N →ₗ[A] P :=
    { toFun := fun z ↦ pre z - f (r (pre z))
      map_add' := fun z₁ z₂ ↦ by
        have hdiff : g (pre (z₁ + z₂) - (pre z₁ + pre z₂)) = 0 := by
          rw [map_sub, map_add, hpre, hpre, hpre, sub_self]
        obtain ⟨u, hu⟩ := (hex _).mp hdiff
        have h1 : pre (z₁ + z₂) = pre z₁ + pre z₂ + f u := by rw [hu]; abel
        have hru : r (f u) = u := LinearMap.congr_fun hretract u
        rw [h1, map_add, map_add, map_add, map_add, hru]; abel
      map_smul' := fun a z ↦ by
        have hdiff : g (pre (a • z) - a • pre z) = 0 := by
          rw [map_sub, map_smul, hpre, hpre, sub_self]
        obtain ⟨u, hu⟩ := (hex _).mp hdiff
        have h1 : pre (a • z) = a • pre z + f u := by rw [hu]; abel
        have hru : r (f u) = u := LinearMap.congr_fun hretract u
        rw [h1, map_add, map_smul, hru, map_add, map_smul]
        simp only [RingHom.id_apply, smul_sub]; abel }
  have hsec : g.comp sec = LinearMap.id := by
    ext z
    change g (pre z - f (r (pre z))) = z
    rw [map_sub, hpre z, hex.apply_apply_eq_zero, sub_zero]
  exact Module.Projective.of_split sec g hsec

/-- **Auslander–Bridger / Evans–Griffith Theorem 3.8 (converse)**: over a regular local ring `R`,
any finitely generated module `M` satisfying the ambient Serre condition `(S_k)` is a finite
`k`-th syzygy (`Module.IsFiniteSyzygy R k M`). -/
theorem isFiniteSyzygy_of_satisfiesAmbientSerreS {k : ℕ} {M : Type u} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hSk : Module.SatisfiesAmbientSerreS k R M) :
    Module.IsFiniteSyzygy R k M := by
  induction k generalizing M with
  | zero => exact Module.isFiniteSyzygy_zero M
  | succ k ih =>
    have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
    have : IsRegularRing R := TauCeti.isRegularRing_of_isRegularLocalRing
    have hS1 : Module.SatisfiesAmbientSerreS 1 R M := hSk.mono (Nat.succ_pos k)
    have : Module.IsTorsionFree R M := isTorsionFree_of_satisfiesAmbientSerreS_one hS1
    obtain ⟨n, j, hj_inj, hj_dual_surj⟩ := exists_injective_pi_surjective_dual (A := R) (M := M)
    let N := (Fin n → R) ⧸ LinearMap.range j
    let q : (Fin n → R) →ₗ[R] N := Submodule.mkQ (LinearMap.range j)
    have hfinN : Module.Finite R N := Module.Finite.of_surjective q (Submodule.mkQ_surjective _)
    have hexact_jq : Function.Exact j q := fun y ↦
      (Submodule.Quotient.mk_eq_zero (LinearMap.range j)).trans Iff.rfl
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom j) (ModuleCat.ofHom q) (by
        ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S hexact_jq hj_inj (Submodule.mkQ_surjective _)
    have hNSk : Module.SatisfiesAmbientSerreS k R N := by
      rw [Module.satisfiesAmbientSerreS_iff]
      intro p _
      let A := Localization.AtPrime p
      have : IsRegularLocalRing A := inferInstance
      have hM_bound := hSk p
      let jL := LocalizedModule.map p.primeCompl j
      let qL := LocalizedModule.map p.primeCompl q
      have hexL : Function.Exact jL qL :=
        IsLocalizedModule.map_exact p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl M)
          (LocalizedModule.mkLinearMap p.primeCompl (Fin n → R))
          (LocalizedModule.mkLinearMap p.primeCompl N) j q hexact_jq
      have hjL_inj : Function.Injective jL :=
        IsLocalizedModule.map_injective p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl M)
          (LocalizedModule.mkLinearMap p.primeCompl (Fin n → R)) j hj_inj
      have hqL_surj : Function.Surjective qL :=
        IsLocalizedModule.map_surjective p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl (Fin n → R))
          (LocalizedModule.mkLinearMap p.primeCompl N) q (Submodule.mkQ_surjective _)
      have : Module.Finite A (LocalizedModule p.primeCompl M) :=
        Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
      have : Module.Finite A (LocalizedModule p.primeCompl (Fin n → R)) :=
        Module.Finite.of_isLocalizedModule p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl (Fin n → R))
      have : Module.Finite A (LocalizedModule p.primeCompl N) :=
        Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl N)
      by_cases hdim : ringKrullDim A ≤ (k : WithBot ℕ∞)
      · have hdim_succ : ringKrullDim A ≤ ((k + 1 : ℕ) : WithBot ℕ∞) :=
          hdim.trans (by exact_mod_cast Nat.le_succ k)
        rw [min_eq_right hdim_succ] at hM_bound
        have hMCM_M : Module.IsMaximalCohenMacaulay A (LocalizedModule p.primeCompl M) :=
          ⟨inferInstance, hM_bound⟩
        have : Module.Free A (LocalizedModule p.primeCompl M) :=
          (isMaximalCohenMacaulay_iff_free (R := A)
            (M := LocalizedModule p.primeCompl M)).mp hMCM_M
        have := Module.finitePresentation_of_finite R M
        have := Module.finitePresentation_of_finite R (Fin n → R)
        have hdualL : Function.Surjective jL.dualMap :=
          dualMap_localizedModule_map_surjective p.primeCompl hj_dual_surj
        have hprojN : Module.Projective A (LocalizedModule p.primeCompl N) :=
          projective_of_exact_of_dualMap_surjective jL qL hexL hqL_surj hdualL
        have hMCM_N : Module.IsMaximalCohenMacaulay A (LocalizedModule p.primeCompl N) :=
          (isMaximalCohenMacaulay_iff_projective (R := A)
            (M := LocalizedModule p.primeCompl N)).mpr hprojN
        exact (min_le_right _ _).trans hMCM_N.2
      · have hk_lt : (k : WithBot ℕ∞) < ringKrullDim A := lt_of_not_ge hdim
        have hk_succ_le : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
          let d := (maximalIdeal A).spanFinrank
          have hd : ringKrullDim A = (d : WithBot ℕ∞) :=
            (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm
          rw [hd] at hk_lt ⊢
          have hkd : k < d := by exact_mod_cast hk_lt
          exact_mod_cast hkd
        rw [min_eq_left hk_succ_le] at hM_bound
        rw [min_eq_left hk_lt.le]
        have hM_dep : ((k + 1 : ℕ) : ℕ∞) ≤
            depth (ModuleCat.of A (LocalizedModule p.primeCompl M)) :=
          WithBot.coe_le_coe.mp hM_bound
        have hP_dep : (k : ℕ∞) ≤
            depth (ModuleCat.of A (LocalizedModule p.primeCompl (Fin n → R))) := by
          have hMCM_P := (isMaximalCohenMacaulay_iff_projective (R := A)
            (M := LocalizedModule p.primeCompl (Fin n → R))).mpr inferInstance
          exact WithBot.coe_le_coe.mp (hk_lt.le.trans hMCM_P.2)
        have hstep : min (depth (ModuleCat.of A (LocalizedModule p.primeCompl (Fin n → R))))
            (depth (ModuleCat.of A (LocalizedModule p.primeCompl M)) - 1) ≤
            depth (ModuleCat.of A (LocalizedModule p.primeCompl N)) :=
          depth_min_snd_fst_sub_one_le_trd_of_exact jL qL hexL hjL_inj hqL_surj
        have hsub : (k : ℕ∞) ≤ depth (ModuleCat.of A (LocalizedModule p.primeCompl M)) - 1 := by
          have h1 : ((k : ℕ∞) + 1) - 1 ≤
              depth (ModuleCat.of A (LocalizedModule p.primeCompl M)) - 1 :=
            tsub_le_tsub_right (by simpa using hM_dep) 1
          simpa using h1
        exact WithBot.coe_le_coe.mpr ((le_min hP_dep hsub).trans hstep)
    rw [Module.isFiniteSyzygy_iff, ObjectProperty.isSyzygy_succ_iff]
    exact ⟨S, hS, ⟨Iso.refl _⟩, ⟨inferInstance, inferInstance⟩, ih hNSk⟩

/-- **Evans–Griffith Theorem 3.8 / Auslander–Bridger**: over a regular local ring `R`, a finitely
generated module `M` is a finite `k`-th syzygy if and only if it satisfies the ambient Serre
condition `Module.SatisfiesAmbientSerreS k R M`. -/
theorem isFiniteSyzygy_iff_satisfiesAmbientSerreS {k : ℕ} {M : Type u} [AddCommGroup M]
    [Module R M] [Module.Finite R M] :
    Module.IsFiniteSyzygy R k M ↔ Module.SatisfiesAmbientSerreS k R M :=
  ⟨satisfiesAmbientSerreS_of_isFiniteSyzygy, isFiniteSyzygy_of_satisfiesAmbientSerreS⟩

end SyzygySerre

section ConcreteWitnesses

/-- Positive witness: `ℤ_{(2)}` is a finite `k`-th syzygy over itself for every `k`. -/
theorem isFiniteSyzygy_localization_span_two_int (k : ℕ) :
    Module.IsFiniteSyzygy (Localization.AtPrime (Ideal.span {(2 : ℤ)})) k
      (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  Module.isFiniteSyzygy_of_free k _

/-- Negative witness: over the `1`-dimensional regular local ring `ℤ_{(2)}`, the residue field
`ℤ_{(2)} ⧸ 𝔪` is not a finite `1`-st syzygy. -/
theorem not_isFiniteSyzygy_one_quotient_maximalIdeal_span_two_int :
    ¬ Module.IsFiniteSyzygy (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 1
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
        maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  intro h
  have hfree : Module.Free R (R ⧸ maximalIdeal R) :=
    (isFiniteSyzygy_iff_free_of_ringKrullDim_le (R := R) (k := 1)
      (by rw [Localization.AtPrime.ringKrullDim_span_two_int]; exact le_rfl)).mp h
  have hMCM : Module.IsMaximalCohenMacaulay R (R ⧸ maximalIdeal R) :=
    (isMaximalCohenMacaulay_iff_free (R := R) (M := R ⧸ maximalIdeal R)).mpr hfree
  exact IsLocalRing.not_isMaximalCohenMacaulay_quotient_maximalIdeal_span_two_int hMCM

end ConcreteWitnesses

end IsRegularLocalRing
