/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Abelian.ModulePreradical
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.ULift

/-!
# Alpha and Omega Prototype Preradicals and Commutation with Direct Sums

This module develops Bican--Kepka--Němec trace (`α_N^M`) and reject (`ω_N^M`) prototype
preradicals on `ModuleCat.{v} R` over an arbitrary associative unital ring `R` (not assumed
commutative), establishes their Galois adjunctions and canonical join/meet generation
`σ = ⨆ M, α_{σ(M)}^M = ⨅ M, ω_{σ(M)}^M`, characterizes the triviality criteria
`alphaPreradical M N = ⊥` and `omegaPreradical M N = ⊤`, and proves unconditional commutation of
module and abelian preradicals with arbitrary direct sums `⨁ i : ι, M i` (`{ι : Type w}`,
`{M : ι → Type v}`) and binary products `M₁ × M₂`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `ModuleCat.alphaSubmodule`, `ModuleCat.omegaSubmodule`: trace and reject prototype submodules
  `α_N^M(W) = ⨆ f : M →ₗ[R] W, N.map f` and `ω_N^M(W) = ⨅ f : W →ₗ[R] M, N.comap f`.
- `ModuleCat.alphaPreradical`, `ModuleCat.omegaPreradical`: trace and reject prototype module
  preradicals on `ModuleCat.{v} R`.
- `ModuleCat.ModulePreradical.directSumEquivUlift`, `ModuleCat.ModulePreradical.directSumEquiv`,
  `ModuleCat.ModulePreradical.prodEquiv`, `ModuleCat.preradicalSubmoduleDirectSumEquiv`: canonical
  `R`-linear equivalences commuting module and abelian preradicals with arbitrary direct sums and
  binary products.

## Main results

- `ModuleCat.alphaPreradical_le_iff`, `ModuleCat.le_omegaPreradical_iff`,
  `ModuleCat.galoisConnection_alphaPreradical`, `ModuleCat.galoisConnection_omegaPreradical`:
  Galois adjunctions between prototype preradicals and evaluation at `M`.
- `ModuleCat.alphaPreradical_self_apply`, `ModuleCat.omegaPreradical_self_apply`,
  `ModuleCat.alphaPreradical_eq_bot_iff`, `ModuleCat.omegaPreradical_eq_top_iff`,
  `ModuleCat.ModulePreradical.eq_iSup_alphaPreradical`,
  `ModuleCat.ModulePreradical.eq_iInf_omegaPreradical`: evaluation recovery, triviality
  characterizations, and canonical join/meet generation of every module preradical.
- `ModuleCat.ModulePreradical.mem_directSum_ulift_iff`,
  `ModuleCat.ModulePreradical.mem_directSum_iff`,
  `ModuleCat.ModulePreradical.directSum_eq_iSup_ulift`,
  `ModuleCat.ModulePreradical.directSum_eq_iSup`, `ModuleCat.ModulePreradical.mem_prod_iff`,
  `ModuleCat.ModulePreradical.prod_eq`, `ModuleCat.mem_preradicalSubmodule_directSum_iff`,
  `ModuleCat.preradicalSubmodule_directSum`, `ModuleCat.preradicalSubmodule_prod`: unconditional
  commutation of module and abelian preradicals with arbitrary direct sums and binary products.

## References

* L. Bican, T. Kepka, and P. Němec, *Rings, Modules, and Preradicals*, Marcel Dekker, 1982,
  Ch. I, Proposition I.1.2.
* [B. Stenström, *Rings of quotients*][stenstrom1975] (1975), Springer-Verlag, Ch. VI,
  MR389953.
* Sebastian Pardo G., Gabriel A. Silva, *A category theory approach using preradicals to model
  information flows in networks*, arXiv:2012.02886 (2020) (source licensed under CC BY 4.0).

## Tags

module preradical, alpha preradical, omega preradical, trace, reject, direct sum, Galois
connection
-/

public section

universe v u w

/-! ### Section 1: Alpha and Omega Prototype Preradicals -/

namespace ModuleCat
open CategoryTheory

section AlphaOmega
variable {R : Type u} [Ring R]

/-- Trace prototype submodule `α_N^M(W) = ⨆ f : M →ₗ[R] W, N.map f` of `W : ModuleCat.{v} R`. -/
@[expose] def alphaSubmodule (M : ModuleCat.{v} R) (N : Submodule R M) (W : ModuleCat.{v} R) :
    Submodule R W := ⨆ f : M →ₗ[R] W, N.map f

/-- Definitional formula for `ModuleCat.alphaSubmodule`. -/
lemma alphaSubmodule_def (M : ModuleCat.{v} R) (N : Submodule R M) (W : ModuleCat.{v} R) :
    alphaSubmodule M N W = ⨆ f : M →ₗ[R] W, N.map f := rfl

/-- Reject prototype submodule `ω_N^M(W) = ⨅ f : W →ₗ[R] M, N.comap f` of `W : ModuleCat.{v} R`. -/
@[expose] def omegaSubmodule (M : ModuleCat.{v} R) (N : Submodule R M) (W : ModuleCat.{v} R) :
    Submodule R W := ⨅ f : W →ₗ[R] M, N.comap f

/-- Definitional formula for `ModuleCat.omegaSubmodule`. -/
lemma omegaSubmodule_def (M : ModuleCat.{v} R) (N : Submodule R M) (W : ModuleCat.{v} R) :
    omegaSubmodule M N W = ⨅ f : W →ₗ[R] M, N.comap f := rfl

/-- Every `R`-linear map `f : M →ₗ[R] W` maps `N` into `alphaSubmodule M N W`. -/
theorem map_le_alphaSubmodule (M : ModuleCat.{v} R) (N : Submodule R M) {W : ModuleCat.{v} R}
    (f : M →ₗ[R] W) : N.map f ≤ alphaSubmodule M N W := le_iSup (fun g : M →ₗ[R] W ↦ N.map g) f

/-- For every `f : M →ₗ[R] W` and `x ∈ N`, `f x ∈ alphaSubmodule M N W`. -/
theorem apply_mem_alphaSubmodule {M : ModuleCat.{v} R} {N : Submodule R M} {W : ModuleCat.{v} R}
    (f : M →ₗ[R] W) {x : M} (hx : x ∈ N) : f x ∈ alphaSubmodule M N W :=
  map_le_alphaSubmodule M N f (Submodule.mem_map_of_mem hx)

/-- Universal property of `alphaSubmodule`: `alphaSubmodule M N W ≤ S` iff `N.map f ≤ S` for all
`f : M →ₗ[R] W`. -/
@[grind =] theorem alphaSubmodule_le_iff {M : ModuleCat.{v} R} {N : Submodule R M}
    {W : ModuleCat.{v} R} {S : Submodule R W} :
    alphaSubmodule M N W ≤ S ↔ ∀ f : M →ₗ[R] W, N.map f ≤ S := iSup_le_iff

/-- `omegaSubmodule M N W` is contained in `N.comap f` for every `f : W →ₗ[R] M`. -/
theorem omegaSubmodule_le_comap (M : ModuleCat.{v} R) (N : Submodule R M) {W : ModuleCat.{v} R}
    (f : W →ₗ[R] M) : omegaSubmodule M N W ≤ N.comap f := iInf_le (fun g : W →ₗ[R] M ↦ N.comap g) f

/-- Membership characterization of `omegaSubmodule`: `x ∈ omegaSubmodule M N W` iff `f x ∈ N`
for all `f : W →ₗ[R] M`. -/
@[grind =] theorem mem_omegaSubmodule_iff {M : ModuleCat.{v} R} {N : Submodule R M}
    {W : ModuleCat.{v} R} {x : W} :
    x ∈ omegaSubmodule M N W ↔ ∀ f : W →ₗ[R] M, f x ∈ N := by
  simp only [omegaSubmodule_def, Submodule.mem_iInf, Submodule.mem_comap]

/-- Universal property of `omegaSubmodule`: `S ≤ omegaSubmodule M N W` iff `S ≤ N.comap f` for all
`f : W →ₗ[R] M`. -/
@[grind =] theorem le_omegaSubmodule_iff {M : ModuleCat.{v} R} {N : Submodule R M}
    {W : ModuleCat.{v} R} {S : Submodule R W} :
    S ≤ omegaSubmodule M N W ↔ ∀ f : W →ₗ[R] M, S ≤ N.comap f := le_iInf_iff

/-- Functoriality of `alphaSubmodule M N` along any morphism `g : W₁ ⟶ W₂` in `ModuleCat.{v} R`. -/
theorem alphaSubmodule_map_le (M : ModuleCat.{v} R) (N : Submodule R M)
    ⦃W₁ W₂ : ModuleCat.{v} R⦄ (g : W₁ ⟶ W₂) :
    (alphaSubmodule M N W₁).map g.hom ≤ alphaSubmodule M N W₂ := by
  rw [alphaSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun f ↦ ?_
  rw [← Submodule.map_comp]
  exact map_le_alphaSubmodule M N (g.hom.comp f)

/-- Functoriality of `omegaSubmodule M N` along any morphism `g : W₁ ⟶ W₂` in `ModuleCat.{v} R`. -/
theorem omegaSubmodule_map_le (M : ModuleCat.{v} R) (N : Submodule R M)
    ⦃W₁ W₂ : ModuleCat.{v} R⦄ (g : W₁ ⟶ W₂) :
    (omegaSubmodule M N W₁).map g.hom ≤ omegaSubmodule M N W₂ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_omegaSubmodule_iff] at hx
  exact mem_omegaSubmodule_iff.mpr fun h ↦ hx (h.comp g.hom)

/-- Trace prototype module preradical `α_N^M` sending each `W` to `alphaSubmodule M N W`. -/
@[expose] def alphaPreradical (M : ModuleCat.{v} R) (N : Submodule R M) :
    ModulePreradical.{v, u} R where
  toFun := alphaSubmodule M N
  map_mem' ⦃_ _⦄ g ⦃_⦄ hx := alphaSubmodule_map_le M N g (Submodule.mem_map_of_mem hx)

/-- Definitional formula for `ModuleCat.alphaPreradical`. -/
lemma alphaPreradical_def (M : ModuleCat.{v} R) (N : Submodule R M) (W : ModuleCat.{v} R) :
    alphaPreradical M N W = alphaSubmodule M N W := rfl

/-- Evaluation of `alphaPreradical M N` at `W` equals `alphaSubmodule M N W`. -/
@[simp, grind =] theorem alphaPreradical_apply (M : ModuleCat.{v} R) (N : Submodule R M)
    (W : ModuleCat.{v} R) : alphaPreradical M N W = alphaSubmodule M N W := rfl

/-- Reject prototype module preradical `ω_N^M` sending each `W` to `omegaSubmodule M N W`. -/
@[expose] def omegaPreradical (M : ModuleCat.{v} R) (N : Submodule R M) :
    ModulePreradical.{v, u} R where
  toFun := omegaSubmodule M N
  map_mem' ⦃_ _⦄ g ⦃_⦄ hx := omegaSubmodule_map_le M N g (Submodule.mem_map_of_mem hx)

/-- Definitional formula for `ModuleCat.omegaPreradical`. -/
lemma omegaPreradical_def (M : ModuleCat.{v} R) (N : Submodule R M) (W : ModuleCat.{v} R) :
    omegaPreradical M N W = omegaSubmodule M N W := rfl

/-- Evaluation of `omegaPreradical M N` at `W` equals `omegaSubmodule M N W`. -/
@[simp, grind =] theorem omegaPreradical_apply (M : ModuleCat.{v} R) (N : Submodule R M)
    (W : ModuleCat.{v} R) : omegaPreradical M N W = omegaSubmodule M N W := rfl

/-- At `M` itself, `N` is contained in `alphaPreradical M N M` via the identity endomorphism. -/
theorem le_alphaPreradical_self (M : ModuleCat.{v} R) (N : Submodule R M) :
    N ≤ alphaPreradical M N M :=
  (Submodule.map_id N).symm.le.trans (map_le_alphaSubmodule M N LinearMap.id)

/-- At `M` itself, `omegaPreradical M N M` is contained in `N` via the identity endomorphism. -/
theorem omegaPreradical_self_le (M : ModuleCat.{v} R) (N : Submodule R M) :
    omegaPreradical M N M ≤ N :=
  (omegaSubmodule_le_comap M N LinearMap.id).trans (Submodule.comap_id N).le

/-- Universal property of `alphaPreradical`: `alphaPreradical M N ≤ σ` iff `N ≤ σ M`. -/
@[simp, grind =] theorem alphaPreradical_le_iff {M : ModuleCat.{v} R} {N : Submodule R M}
    {σ : ModulePreradical.{v, u} R} : alphaPreradical M N ≤ σ ↔ N ≤ σ M := by
  refine ⟨fun h ↦ (le_alphaPreradical_self M N).trans (h M), fun h W ↦ ?_⟩
  rw [alphaPreradical_apply, alphaSubmodule_le_iff]
  exact fun f ↦ (Submodule.map_mono h).trans (σ.map_le (ModuleCat.ofHom f))

/-- Universal property of `omegaPreradical`: `σ ≤ omegaPreradical M N` iff `σ M ≤ N`. -/
@[simp, grind =] theorem le_omegaPreradical_iff {M : ModuleCat.{v} R} {N : Submodule R M}
    {σ : ModulePreradical.{v, u} R} : σ ≤ omegaPreradical M N ↔ σ M ≤ N := by
  refine ⟨fun h ↦ (h M).trans (omegaPreradical_self_le M N), fun h W ↦ ?_⟩
  rw [omegaPreradical_apply, le_omegaSubmodule_iff]
  exact fun f ↦ (σ.le_comap (ModuleCat.ofHom f)).trans (Submodule.comap_mono h)

/-- `alphaPreradical M` is left adjoint to evaluation at `M`. -/
theorem galoisConnection_alphaPreradical (M : ModuleCat.{v} R) :
    GaloisConnection (alphaPreradical.{v, u} M) (fun σ ↦ σ M) := fun _ _ ↦ alphaPreradical_le_iff

/-- `omegaPreradical M` is right adjoint to evaluation at `M`. -/
theorem galoisConnection_omegaPreradical (M : ModuleCat.{v} R) :
    GaloisConnection (fun σ ↦ σ M) (omegaPreradical.{v, u} M) :=
  fun _ _ ↦ le_omegaPreradical_iff.symm

/-- `alphaPreradical M` is monotone in the submodule `N ≤ M`. -/
theorem alphaPreradical_mono (M : ModuleCat.{v} R) : Monotone (alphaPreradical.{v, u} M) :=
  (galoisConnection_alphaPreradical M).monotone_l

/-- `omegaPreradical M` is monotone in the submodule `N ≤ M`. -/
theorem omegaPreradical_mono (M : ModuleCat.{v} R) : Monotone (omegaPreradical.{v, u} M) :=
  (galoisConnection_omegaPreradical M).monotone_u

/-- `alphaPreradical M ⊥` is the bottom preradical `⊥`. -/
@[simp, grind =] theorem alphaPreradical_bot (M : ModuleCat.{v} R) :
    alphaPreradical.{v, u} M ⊥ = ⊥ := (galoisConnection_alphaPreradical M).l_bot

/-- `omegaPreradical M ⊤` is the top preradical `⊤`. -/
@[simp, grind =] theorem omegaPreradical_top (M : ModuleCat.{v} R) :
    omegaPreradical.{v, u} M ⊤ = ⊤ := (galoisConnection_omegaPreradical M).u_top

/-- Counit inequality `alphaPreradical M (σ M) ≤ σ` for any module preradical `σ`. -/
theorem alphaPreradical_self_le (σ : ModulePreradical.{v, u} R) (M : ModuleCat.{v} R) :
    alphaPreradical M (σ M) ≤ σ := alphaPreradical_le_iff.mpr le_rfl

/-- Unit inequality `σ ≤ omegaPreradical M (σ M)` for any module preradical `σ`. -/
theorem le_omegaPreradical_self (σ : ModulePreradical.{v, u} R) (M : ModuleCat.{v} R) :
    σ ≤ omegaPreradical M (σ M) := le_omegaPreradical_iff.mpr le_rfl

/-- Evaluating `alphaPreradical M (σ M)` at `M` recovers `σ M`. -/
@[grind =] theorem alphaPreradical_self_apply (σ : ModulePreradical.{v, u} R)
    (M : ModuleCat.{v} R) : alphaPreradical M (σ M) M = σ M :=
  le_antisymm (alphaPreradical_self_le σ M M) (le_alphaPreradical_self M (σ M))

/-- Evaluating `omegaPreradical M (σ M)` at `M` recovers `σ M`. -/
@[grind =] theorem omegaPreradical_self_apply (σ : ModulePreradical.{v, u} R)
    (M : ModuleCat.{v} R) : omegaPreradical M (σ M) M = σ M :=
  le_antisymm (omegaPreradical_self_le M (σ M)) (le_omegaPreradical_self σ M M)

/-- `alphaPreradical M N = ⊥` iff `N = ⊥`. -/
@[simp, grind =] theorem alphaPreradical_eq_bot_iff {M : ModuleCat.{v} R} {N : Submodule R M} :
    alphaPreradical.{v, u} M N = ⊥ ↔ N = ⊥ := by
  rw [← le_bot_iff, alphaPreradical_le_iff, ModulePreradical.bot_apply, le_bot_iff]

/-- `omegaPreradical M N = ⊤` iff `N = ⊤`. -/
@[simp, grind =] theorem omegaPreradical_eq_top_iff {M : ModuleCat.{v} R} {N : Submodule R M} :
    omegaPreradical.{v, u} M N = ⊤ ↔ N = ⊤ := by
  rw [← top_le_iff, le_omegaPreradical_iff, ModulePreradical.top_apply, top_le_iff]

namespace ModulePreradical

/-- Canonical join generation: every `σ` equals `⨆ M, alphaPreradical M (σ M)`. -/
theorem eq_iSup_alphaPreradical (σ : ModulePreradical.{v, u} R) :
    σ = ⨆ M : ModuleCat.{v} R, alphaPreradical M (σ M) := by
  refine le_antisymm (fun W ↦ ?_) (iSup_le fun M ↦ alphaPreradical_self_le σ M)
  rw [iSup_apply]
  exact (le_alphaPreradical_self W (σ W)).trans
    (le_iSup (fun M : ModuleCat.{v} R ↦ alphaPreradical M (σ M) W) W)

/-- Canonical meet generation: every `σ` equals `⨅ M, omegaPreradical M (σ M)`. -/
theorem eq_iInf_omegaPreradical (σ : ModulePreradical.{v, u} R) :
    σ = ⨅ M : ModuleCat.{v} R, omegaPreradical M (σ M) := by
  refine le_antisymm (le_iInf fun M ↦ le_omegaPreradical_self σ M) (fun W ↦ ?_)
  rw [iInf_apply]
  exact (iInf_le (fun M : ModuleCat.{v} R ↦ omegaPreradical M (σ M) W) W).trans
    (omegaPreradical_self_le W (σ W))

end ModulePreradical
end AlphaOmega
end ModuleCat

/-! ### Section 2: Commutation with Arbitrary Direct Sums and Binary Products -/

namespace ModuleCat
open CategoryTheory DirectSum

namespace ModulePreradical
section DirectSums
variable {R : Type u} [Ring R]

private def liftDirectSum {ι : Type w} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {S : ∀ i, Submodule R (M i)} (x : ⨁ i, M i) (hx : ∀ i, x i ∈ S i) : ⨁ i, ↥(S i) :=
  DFinsupp.mk' (fun i ↦ ⟨x i, hx i⟩)
    (x.support'.map fun s ↦ ⟨s.val, fun i ↦ (s.property i).imp_right Subtype.ext⟩)

private lemma lmap_subtype_liftDirectSum {ι : Type w} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {S : ∀ i, Submodule R (M i)} (x : ⨁ i, M i) (hx : ∀ i, x i ∈ S i) :
    DirectSum.lmap (fun i ↦ (S i).subtype) (liftDirectSum x hx) = x :=
  DFinsupp.ext fun _ ↦ rfl

private lemma directSum_mem_iSup_of_forall_mem {ι : Type w} [DecidableEq ι]
    {M : ι → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (S : ∀ i, Submodule R (M i)) (x : ⨁ i, M i) (hx : ∀ i, x i ∈ S i) :
    x ∈ ⨆ i : ι, (S i).map (DirectSum.lof R ι M i) := by
  let y : ⨁ i, ↥(S i) := liftDirectSum x hx
  rw [← lmap_subtype_liftDirectSum x hx]
  change DirectSum.lmap (fun i ↦ (S i).subtype) y ∈ _
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of i z =>
    rw [DirectSum.lmap_of, ← DirectSum.lof_eq_of R]
    exact le_iSup (fun j : ι ↦ (S j).map (DirectSum.lof R ι M j)) i
      (Submodule.mem_map_of_mem z.property)
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb

private def uliftComponent {ι : Type w} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) :
    (⨁ j, M j) →ₗ[R] ULift.{max v w} (M i) :=
  (ULift.moduleEquiv (R := R) (M := M i)).symm.toLinearMap.comp (DirectSum.component R ι M i)

private def uliftLof {ι : Type w} [DecidableEq ι] (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) :
    ULift.{max v w} (M i) →ₗ[R] ⨁ j, M j :=
  (DirectSum.lof R ι M i).comp (ULift.moduleEquiv (R := R) (M := M i)).toLinearMap

private lemma ulift_map_lof_le (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} [DecidableEq ι] {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) :
    ((σ (ModuleCat.of R (ULift.{max v w} (M i)))).comap
      (ULift.moduleEquiv (R := R) (M := M i)).symm.toLinearMap).map (DirectSum.lof R ι M i) ≤
      σ (ModuleCat.of R (⨁ j, M j)) := by
  rw [Submodule.map_le_iff_le_comap]
  intro z hz
  change uliftLof (R := R) M i (ULift.up z) ∈ σ (ModuleCat.of R (⨁ j, M j))
  exact σ.linearMap_mem (uliftLof (R := R) M i) hz

/-- Bican--Kepka--Němec Proposition I.1.2 (ULift coordinate membership): an element `x : ⨁ i, M i`
with arbitrary `{ι : Type w}` and `{M : ι → Type v}` belongs to `σ (ModuleCat.of R (⨁ i, M i))`
iff every `ULift.up (x i)` belongs to `σ (ModuleCat.of R (ULift (M i)))`. -/
@[grind =] theorem mem_directSum_ulift_iff (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} {M : ι → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (x : ⨁ i, M i) :
    x ∈ σ (ModuleCat.of R (⨁ i, M i)) ↔
      ∀ i, ULift.up.{max v w} (x i) ∈ σ (ModuleCat.of R (ULift.{max v w} (M i))) := by
  refine ⟨fun hx i ↦ σ.linearMap_mem (uliftComponent M i) hx, fun hx ↦ ?_⟩
  classical
  have hx_iSup := directSum_mem_iSup_of_forall_mem (fun i ↦
    (σ (ModuleCat.of R (ULift.{max v w} (M i)))).comap
      (ULift.moduleEquiv (R := R) (M := M i)).symm.toLinearMap) x hx
  exact (iSup_le (ulift_map_lof_le σ) : _ ≤ σ (ModuleCat.of R (⨁ i, M i))) hx_iSup

/-- Bican--Kepka--Němec Proposition I.1.2 (coordinate membership): for any `{ι : Type w}` and
family `M : ι → Type (max v w)` (including `{ι : Type 0}` such as `Fin n` with `M : ι → Type v`,
or `{ι : Type v}` with `M : ι → Type v`), `x ∈ σ (ModuleCat.of R (⨁ i, M i))` iff
`∀ i, x i ∈ σ (ModuleCat.of R (M i))`. -/
@[grind =] theorem mem_directSum_iff (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} {M : ι → Type (max v w)} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (x : ⨁ i, M i) :
    x ∈ σ (ModuleCat.of R (⨁ i, M i)) ↔ ∀ i, x i ∈ σ (ModuleCat.of R (M i)) := by
  rw [σ.mem_directSum_ulift_iff x]
  refine forall_congr' fun i ↦ ?_
  let e : ULift.{max v w} (M i) ≃ₗ[R] M i := ULift.moduleEquiv
  refine ⟨fun h ↦ σ.linearMap_mem e.toLinearMap h, fun h ↦ σ.linearMap_mem e.symm.toLinearMap h⟩

/-- Bican--Kepka--Němec Proposition I.1.2 (ULift submodule sum) for arbitrary universes
`{ι : Type w}` and `{M : ι → Type v}`. -/
theorem directSum_eq_iSup_ulift (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} [DecidableEq ι] {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    σ (ModuleCat.of R (⨁ i, M i)) =
      ⨆ i : ι, ((σ (ModuleCat.of R (ULift.{max v w} (M i)))).comap
        (ULift.moduleEquiv (R := R) (M := M i)).symm.toLinearMap).map
        (DirectSum.lof R ι M i) :=
  le_antisymm
    (fun x hx ↦ directSum_mem_iSup_of_forall_mem _ x ((σ.mem_directSum_ulift_iff x).mp hx))
    (iSup_le (ulift_map_lof_le σ))

/-- Bican--Kepka--Němec Proposition I.1.2 (submodule sum): for any `{ι : Type w}` and
`M : ι → Type (max v w)`, `σ` evaluated on `⨁ i, M i` equals the join
`⨆ i, (σ (ModuleCat.of R (M i))).map (DirectSum.lof R ι M i)`. -/
theorem directSum_eq_iSup (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} [DecidableEq ι] {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    σ (ModuleCat.of R (⨁ i, M i)) =
      ⨆ i : ι, (σ (ModuleCat.of R (M i))).map (DirectSum.lof R ι M i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ σ.map_linearMap_le (DirectSum.lof R ι M i))
  rw [σ.directSum_eq_iSup_ulift]
  refine iSup_le fun i ↦ le_iSup_of_le i (Submodule.map_mono fun z hz ↦ ?_)
  exact σ.linearMap_mem (ULift.moduleEquiv (R := R) (M := M i)).toLinearMap hz

/-- Canonical `R`-linear equivalence between
`⨁ i, ↥((σ (ModuleCat.of R (ULift (M i)))).comap ULift.moduleEquiv.symm)` and
`↥(σ (ModuleCat.of R (⨁ i, M i)))` for arbitrary `{ι : Type w}` and `{M : ι → Type v}`. -/
@[expose] def directSumEquivUlift (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} {M : ι → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (⨁ i, ↥((σ (ModuleCat.of R (ULift.{max v w} (M i)))).comap
      (ULift.moduleEquiv (R := R) (M := M i)).symm.toLinearMap)) ≃ₗ[R]
      ↥(σ (ModuleCat.of R (⨁ i, M i))) where
  toFun y :=
    ⟨DirectSum.lmap (fun i ↦ ((σ (ModuleCat.of R (ULift.{max v w} (M i)))).comap
      (ULift.moduleEquiv (R := R) (M := M i)).symm.toLinearMap).subtype) y,
      (σ.mem_directSum_ulift_iff _).mpr fun i ↦ (y i).property⟩
  invFun x := DFinsupp.mk' (fun i ↦ ⟨(x : ⨁ j, M j) i,
      (σ.mem_directSum_ulift_iff x.val).mp x.property i⟩)
    (x.val.support'.map fun s ↦ ⟨s.val, fun i ↦ (s.property i).imp_right Subtype.ext⟩)
  map_add' y₁ y₂ := Subtype.ext (map_add _ y₁ y₂)
  map_smul' r y := Subtype.ext (map_smul _ r y)
  left_inv _ := DFinsupp.ext fun _ ↦ Subtype.ext rfl
  right_inv _ := Subtype.ext (DFinsupp.ext fun _ ↦ rfl)

/-- Canonical `R`-linear equivalence between `⨁ i, ↥(σ (ModuleCat.of R (M i)))` and
`↥(σ (ModuleCat.of R (⨁ i, M i)))` for `{ι : Type w}` and `M : ι → Type (max v w)`. -/
@[expose] def directSumEquiv (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} {M : ι → Type (max v w)} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (⨁ i, ↥(σ (ModuleCat.of R (M i)))) ≃ₗ[R] ↥(σ (ModuleCat.of R (⨁ i, M i))) where
  toFun y :=
    ⟨DirectSum.lmap (fun i ↦ (σ (ModuleCat.of R (M i))).subtype) y,
      (σ.mem_directSum_iff _).mpr fun i ↦ (y i).property⟩
  invFun x := DFinsupp.mk' (fun i ↦ ⟨(x : ⨁ j, M j) i, (σ.mem_directSum_iff x.val).mp x.property i⟩)
    (x.val.support'.map fun s ↦ ⟨s.val, fun i ↦ (s.property i).imp_right Subtype.ext⟩)
  map_add' y₁ y₂ := Subtype.ext (map_add _ y₁ y₂)
  map_smul' r y := Subtype.ext (map_smul _ r y)
  left_inv _ := DFinsupp.ext fun _ ↦ Subtype.ext rfl
  right_inv _ := Subtype.ext (DFinsupp.ext fun _ ↦ rfl)

/-- Coordinatewise coercion formula for `directSumEquiv`. -/
@[simp, grind =] theorem directSumEquiv_apply_coe (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} {M : ι → Type (max v w)} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (y : ⨁ i, ↥(σ (ModuleCat.of R (M i)))) (i : ι) :
    (σ.directSumEquiv.{v, u, w} y : ⨁ j, M j) i = (y i : M i) := rfl

/-- Coordinatewise evaluation formula for `directSumEquiv.symm`. -/
@[simp, grind =] theorem directSumEquiv_symm_apply (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} {M : ι → Type (max v w)} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (x : ↥(σ (ModuleCat.of R (⨁ i, M i)))) (i : ι) :
    (σ.directSumEquiv.{v, u, w}.symm x) i =
      ⟨(x : ⨁ j, M j) i, (σ.mem_directSum_iff.{v, u, w} x.val).mp x.property i⟩ := rfl

/-- Compatibility of `directSumEquiv` with summand inclusions `DirectSum.lof`. -/
@[simp, grind =] theorem directSumEquiv_lof (σ : ModulePreradical.{max v w, u} R)
    {ι : Type w} [DecidableEq ι] {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι)
    (z : ↥(σ (ModuleCat.of R (M i)))) :
    (σ.directSumEquiv.{v, u, w} (DirectSum.lof R ι _ i z) : ⨁ j, M j) =
      DirectSum.lof R ι M i z.val :=
  DirectSum.lmap_lof (fun j ↦ (σ (ModuleCat.of R (M j))).subtype) i z

/-- Coordinate membership characterization of `σ` on a binary product `M₁ × M₂`. -/
@[grind =] theorem mem_prod_iff (σ : ModulePreradical.{v, u} R)
    {M₁ M₂ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (x : M₁ × M₂) :
    x ∈ σ (ModuleCat.of R (M₁ × M₂)) ↔
      x.1 ∈ σ (ModuleCat.of R M₁) ∧ x.2 ∈ σ (ModuleCat.of R M₂) := by
  refine ⟨fun hx ↦ ⟨σ.linearMap_mem (LinearMap.fst R M₁ M₂) hx,
    σ.linearMap_mem (LinearMap.snd R M₁ M₂) hx⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  have hsum := add_mem (σ.linearMap_mem (LinearMap.inl R M₁ M₂) hx₁)
    (σ.linearMap_mem (LinearMap.inr R M₁ M₂) hx₂)
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    using hsum

/-- On a binary product `M₁ × M₂`, `σ` distributes as `Submodule.prod`. -/
theorem prod_eq (σ : ModulePreradical.{v, u} R)
    (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    σ (ModuleCat.of R (M₁ × M₂)) =
      (σ (ModuleCat.of R M₁)).prod (σ (ModuleCat.of R M₂)) := by
  ext x; exact σ.mem_prod_iff x

/-- Canonical `R`-linear equivalence between `↥(σ (ModuleCat.of R M₁)) × ↥(σ (ModuleCat.of R M₂))`
and `↥(σ (ModuleCat.of R (M₁ × M₂)))`. -/
@[expose] def prodEquiv (σ : ModulePreradical.{v, u} R)
    (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    (↥(σ (ModuleCat.of R M₁)) × ↥(σ (ModuleCat.of R M₂))) ≃ₗ[R]
      ↥(σ (ModuleCat.of R (M₁ × M₂))) where
  toFun y := ⟨(y.1.val, y.2.val), (σ.mem_prod_iff _).mpr ⟨y.1.property, y.2.property⟩⟩
  invFun x := (⟨x.val.1, ((σ.mem_prod_iff x.val).mp x.property).1⟩,
    ⟨x.val.2, ((σ.mem_prod_iff x.val).mp x.property).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercion of `prodEquiv M₁ M₂ y` to `M₁ × M₂`. -/
@[simp, grind =] theorem prodEquiv_apply_coe (σ : ModulePreradical.{v, u} R)
    (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (y : ↥(σ (ModuleCat.of R M₁)) × ↥(σ (ModuleCat.of R M₂))) :
    (σ.prodEquiv M₁ M₂ y : M₁ × M₂) = (y.1.val, y.2.val) := rfl

/-- First coordinate of `(prodEquiv M₁ M₂).symm x`. -/
@[simp, grind =] theorem prodEquiv_symm_apply_fst (σ : ModulePreradical.{v, u} R)
    (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (x : ↥(σ (ModuleCat.of R (M₁ × M₂)))) :
    ((σ.prodEquiv M₁ M₂).symm x).1 = ⟨x.val.1, ((σ.mem_prod_iff x.val).mp x.property).1⟩ := rfl

/-- Second coordinate of `(prodEquiv M₁ M₂).symm x`. -/
@[simp, grind =] theorem prodEquiv_symm_apply_snd (σ : ModulePreradical.{v, u} R)
    (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (x : ↥(σ (ModuleCat.of R (M₁ × M₂)))) :
    ((σ.prodEquiv M₁ M₂).symm x).2 = ⟨x.val.2, ((σ.mem_prod_iff x.val).mp x.property).2⟩ := rfl

end DirectSums
end ModulePreradical

section AbelianDirectSums
variable {R : Type u} [Ring R]

/-- Coordinate membership characterization of `preradicalSubmodule Φ` on `⨁ i, M i`. -/
@[grind =] theorem mem_preradicalSubmodule_directSum_iff
    (Φ : Abelian.Preradical (ModuleCat.{max v w} R)) {ι : Type w} {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (x : ⨁ i, M i) :
    x ∈ preradicalSubmodule Φ (ModuleCat.of R (⨁ i, M i)) ↔
      ∀ i, x i ∈ preradicalSubmodule Φ (ModuleCat.of R (M i)) :=
  Φ.toModulePreradical.mem_directSum_iff x

/-- `preradicalSubmodule Φ` commutes with arbitrary direct sums as the join of summand images. -/
theorem preradicalSubmodule_directSum (Φ : Abelian.Preradical (ModuleCat.{max v w} R))
    {ι : Type w} [DecidableEq ι] {M : ι → Type (max v w)} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] :
    preradicalSubmodule Φ (ModuleCat.of R (⨁ i, M i)) =
      ⨆ i : ι, (preradicalSubmodule Φ (ModuleCat.of R (M i))).map (DirectSum.lof R ι M i) :=
  Φ.toModulePreradical.directSum_eq_iSup

/-- Canonical `R`-linear equivalence between `⨁ i, ↥(preradicalSubmodule Φ (ModuleCat.of R (M i)))`
and `↥(preradicalSubmodule Φ (ModuleCat.of R (⨁ i, M i)))`. -/
@[expose] noncomputable def preradicalSubmoduleDirectSumEquiv
    (Φ : Abelian.Preradical (ModuleCat.{max v w} R)) {ι : Type w} {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (⨁ i, ↥(preradicalSubmodule Φ (ModuleCat.of R (M i)))) ≃ₗ[R]
      ↥(preradicalSubmodule Φ (ModuleCat.of R (⨁ i, M i))) :=
  Φ.toModulePreradical.directSumEquiv

/-- On a binary product `M₁ × M₂`, `preradicalSubmodule Φ` distributes as `Submodule.prod`. -/
theorem preradicalSubmodule_prod (Φ : Abelian.Preradical (ModuleCat.{v} R))
    (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    preradicalSubmodule Φ (ModuleCat.of R (M₁ × M₂)) =
      (preradicalSubmodule Φ (ModuleCat.of R M₁)).prod
        (preradicalSubmodule Φ (ModuleCat.of R M₂)) :=
  Φ.toModulePreradical.prod_eq M₁ M₂

end AbelianDirectSums
end ModuleCat
