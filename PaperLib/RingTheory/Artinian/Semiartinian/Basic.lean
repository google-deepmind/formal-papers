module

public import PaperLib.RingTheory.SimpleModule.Socle
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.Algebra.Module.Submodule.Superfluous
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Atoms
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Loewy Series, Semiartinian Modules, Radical-Quotient Criteria, and Hollow/Local Modules

Foundational theory of finite and `ω`-step Loewy series, semiartinian (Loewy) modules,
radical-quotient characterizations over rings with semisimple `R ⧸ Ring.jacobson R`, and
hollow, local, and indecomposable modules.

## Main declarations

- **Loewy step & finite/`ω` Loewy series**: `PaperLib.Submodule.loewyStep` (`_def`,
  `le_loewyStep`, `loewyStep_bot`, `loewyStep_top`, `loewyStep_mono`,
  `isSemisimpleModule_quotient_loewyStep`, `map_loewyStep_le`,
  `le_loewyStep_iff_isSemisimpleModule`), `PaperLib.Module.loewyNat` (`_zero`, `_succ`, `_one`,
  `_mono`, `map_loewyNat_le`, `loewyNat_eq_top_of_le`, `comap_loewyNat_of_injective`),
  `PaperLib.Module.loewyOmega` (`_def`, `loewyNat_le_loewyOmega`, `mem_loewyOmega_iff`),
  `PaperLib.Module.HasFiniteLoewyLength` (`_def`, `of_subsingleton`, `of_isSemisimpleModule`,
  `of_surjective`, `of_injective`, `of_linearEquiv`, `of_submodule_and_quotient`, `prod`, `pi`).
- **Semiartinian modules**: `PaperLib.Module.IsSemiartinian` (`isSemiartinian_iff`,
  `socle_ne_bot_of_nontrivial`, `isEssential_socle`, `instOfSubsingleton`, `instOfIsSimpleModule`,
  `instOfIsSemisimpleModule`, `of_hasFiniteLoewyLength`, `of_isArtinian`, `of_finite_over_field`,
  `instSubmodule`, `of_injective`, `instQuotient`, `of_surjective`, `of_linearEquiv`,
  `isSemiartinian_iff_of_linearEquiv`, `of_submodule_and_quotient`, `isSemiartinian_iSup`,
  `isSemiartinian_sSup`, `isSemiartinian_sup`, `isSemiartinian_prod`,
  `isSemiartinian_pi_of_finite`, `isSemiartinian_dfinsupp`, `isSemiartinian_iff_of_surjective`,
  `isSemiartinian_of_isSemiartinian_ring`).
- **Semisimple radical quotient criteria**:
  `PaperLib.Module.isSemisimpleModule_iff_jacobson_smul_top_eq_bot`,
  `PaperLib.Module.jacobson_eq_jacobson_smul_top`,
  `PaperLib.Module.le_socle_iff_jacobson_smul_eq_bot`,
  `PaperLib.Module.mem_socle_iff_jacobson_smul_eq_zero`,
  `PaperLib.Module.jacobson_pow_smul_loewyNat_eq_bot`,
  `PaperLib.Module.loewyNat_eq_top_iff_jacobson_pow_smul_top_eq_bot`,
  `PaperLib.Module.hasFiniteLoewyLength_iff_exists_jacobson_pow_smul_top_eq_bot`,
  `PaperLib.Module.jacobson_pow_fg`, `PaperLib.Module.jacobson_smul_fg`,
  `PaperLib.Module.jacobson_smul_top_fg`.
- **Hollow, local, and indecomposable modules**: `PaperLib.Module.IsHollow`,
  `PaperLib.Module.isHollow_iff_forall_ne_top_isSuperfluous`, `PaperLib.Module.IsLocalModule`,
  `PaperLib.Module.IsLocalModule.isCoatom_unique`,
  `PaperLib.Module.isLocalModule_iff_existsUnique_isCoatom_of_fg`,
  `PaperLib.Module.isHollow_of_isLocalModule`, `PaperLib.Module.IsDirectSumIndecomposable`,
  `PaperLib.Module.isHollow_of_cyclic_of_isLocalRing`,
  `PaperLib.Module.isDirectSumIndecomposable_of_cyclic_of_isLocalRing`,
  `PaperLib.Module.isLocalModule_of_cyclic_of_isLocalRing`,
  `PaperLib.Module.isIndecomposableModule_of_cyclic_of_isLocalRing`.
- **Witnesses**: `PaperLib.Module.isSemiartinian_zmod_two`,
  `PaperLib.Module.hasFiniteLoewyLength_zmod_two`, `PaperLib.Module.not_isSemiartinian_int`,
  `PaperLib.Module.not_hasFiniteLoewyLength_int`, `PaperLib.Module.isLocalModule_rat`,
  `PaperLib.Module.not_isLocalModule_ratProd`.

## References

- B. Stenström, *Rings of Quotients*, Grundlehren der mathematischen Wissenschaften 217,
  Springer, 1975, DOI `10.1007/978-3-642-66066-5`.
- C. Năstăsescu and N. Popescu, *Anneaux semi-artiniens*, Bull. Soc. Math. France 96 (1968),
  357–368, DOI `10.24033/bsmf.1673`.
- F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer, 1992, DOI `10.1007/978-1-4612-4418-9`.
- T.-Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
- T.-Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, DOI `10.1007/978-1-4419-8616-0`.
-/

public section

universe u v w

namespace PaperLib

/-! ### Section 1: Loewy step and finite / `ω` Loewy series -/

namespace Submodule

open _root_.Submodule

section LoewyStep

variable {R : Type u} {M : Type v} {M' : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- The one-step Loewy lift `(TauCeti.socle R (M ⧸ N)).comap N.mkQ` of a submodule `N`. -/
@[expose]
def loewyStep (N : Submodule R M) : Submodule R M :=
  (TauCeti.socle R (M ⧸ N)).comap N.mkQ

/-- Definitional formula for `PaperLib.Submodule.loewyStep`. -/
theorem loewyStep_def (N : Submodule R M) :
    loewyStep N = (TauCeti.socle R (M ⧸ N)).comap N.mkQ :=
  rfl

/-- Every submodule is contained in its Loewy step. -/
theorem le_loewyStep (N : Submodule R M) : N ≤ loewyStep N := fun _ hx ↦ by
  rw [loewyStep_def, mem_comap, mkQ_apply, (Quotient.mk_eq_zero N).mpr hx]; exact zero_mem _

/-- The Loewy step of `⊥` is the socle `TauCeti.socle R M`. -/
@[simp]
theorem loewyStep_bot : loewyStep (⊥ : Submodule R M) = TauCeti.socle R M := by
  let e : M ≃ₗ[R] M ⧸ (⊥ : Submodule R M) := (quotEquivOfEqBot ⊥ rfl).symm
  have he : (⊥ : Submodule R M).mkQ = e.toLinearMap := LinearMap.ext fun _ ↦ rfl
  rw [loewyStep_def, he, ← TauCeti.socle_map_equiv e, comap_map_eq_of_injective e.injective]

/-- The Loewy step of `⊤` is `⊤`. -/
@[simp]
theorem loewyStep_top : loewyStep (⊤ : Submodule R M) = ⊤ :=
  top_unique (le_loewyStep ⊤)

/-- Linear maps preserve `loewyStep`: if `N.map f ≤ N'`, then
`(loewyStep N).map f ≤ loewyStep N'`. -/
theorem map_loewyStep_le (f : M →ₗ[R] M') {N : Submodule R M} {N' : Submodule R M'}
    (h : N.map f ≤ N') : (loewyStep N).map f ≤ loewyStep N' := by
  let g : M ⧸ N →ₗ[R] M' ⧸ N' := mapQ N N' f (map_le_iff_le_comap.mp h)
  rintro _ ⟨x, hx, rfl⟩
  exact TauCeti.map_socle_le g (mem_map_of_mem (f := g) hx)

/-- The Loewy step operator is monotone on submodules. -/
theorem loewyStep_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) : loewyStep N₁ ≤ loewyStep N₂ := by
  simpa using map_loewyStep_le (LinearMap.id (R := R) (M := M)) (N := N₁) (N' := N₂) (by simpa)

/-- The quotient of `loewyStep N` by `N` is a semisimple `R`-module. -/
theorem isSemisimpleModule_quotient_loewyStep (N : Submodule R M) :
    IsSemisimpleModule R (loewyStep N ⧸ N.comap (loewyStep N).subtype) := by
  let f : loewyStep N →ₗ[R] TauCeti.socle R (M ⧸ N) :=
    (N.mkQ.comp (loewyStep N).subtype).codRestrict (TauCeti.socle R (M ⧸ N)) fun x ↦ x.property
  have hker : N.comap (loewyStep N).subtype = LinearMap.ker f := by
    ext x; change (x : M) ∈ N ↔ f x = 0; rw [Subtype.ext_iff]; exact (Quotient.mk_eq_zero N).symm
  refine IsSemisimpleModule.of_injective (liftQ (N.comap (loewyStep N).subtype) f hker.le) ?_
  rw [← LinearMap.ker_eq_bot, ker_liftQ_eq_bot']; exact hker

/-- A submodule `K` is contained in `loewyStep N` iff `K ⧸ N.comap K.subtype` is semisimple. -/
theorem le_loewyStep_iff_isSemisimpleModule {N K : Submodule R M} :
    K ≤ loewyStep N ↔ IsSemisimpleModule R (K ⧸ N.comap K.subtype) := by
  constructor
  · intro hK
    let inc : (K ⧸ N.comap K.subtype) →ₗ[R] (loewyStep N ⧸ N.comap (loewyStep N).subtype) :=
      mapQ _ _ (inclusion hK) (fun _ hx ↦ hx)
    have hinj : Function.Injective inc := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ z
      have hx : inclusion hK x ∈ N.comap (loewyStep N).subtype :=
        (Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hz)
      exact (Quotient.mk_eq_zero _).mpr hx
    have := isSemisimpleModule_quotient_loewyStep N
    exact IsSemisimpleModule.of_injective inc hinj
  · intro _
    refine map_le_iff_le_comap.mp (TauCeti.le_socle_iff_isSemisimpleModule.mpr ?_)
    let g : K →ₗ[R] M ⧸ N := N.mkQ.comp K.subtype
    have hrange : LinearMap.range g = K.map N.mkQ := by ext; simp [g]
    have hker : LinearMap.ker g = N.comap K.subtype := by
      ext; simp [g, LinearMap.mem_ker, Quotient.mk_eq_zero]
    exact IsSemisimpleModule.congr ((quotEquivOfEq _ _ hker.symm).trans
      ((LinearMap.quotKerEquivRange g).trans (LinearEquiv.ofEq _ _ hrange))).symm

end LoewyStep

end Submodule

namespace Module

section LoewyNat

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- The finite Loewy ascending chain `loewyNat R M : ℕ → Submodule R M`, defined recursively by
`loewyNat R M 0 = ⊥` and `loewyNat R M (n + 1) = Submodule.loewyStep (loewyNat R M n)`. -/
@[expose]
def loewyNat : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => Submodule.loewyStep (loewyNat n)

/-- The `0`-th Loewy submodule is `⊥`. -/
@[simp]
theorem loewyNat_zero : loewyNat R M 0 = ⊥ := rfl

/-- The `(n + 1)`-th Loewy submodule is the Loewy step of the `n`-th Loewy submodule. -/
@[simp]
theorem loewyNat_succ (n : ℕ) : loewyNat R M (n + 1) = Submodule.loewyStep (loewyNat R M n) := rfl

/-- The `1`-st Loewy submodule is `TauCeti.socle R M`. -/
theorem loewyNat_one : loewyNat R M 1 = TauCeti.socle R M := by
  rw [loewyNat_succ, loewyNat_zero, Submodule.loewyStep_bot]

/-- The finite Loewy series is monotone in `n : ℕ`. -/
theorem loewyNat_mono : Monotone (loewyNat R M) :=
  monotone_nat_of_le_succ fun n ↦ Submodule.le_loewyStep (loewyNat R M n)

/-- The `ω`-th Loewy submodule `⨆ n : ℕ, loewyNat R M n`. -/
@[expose]
def loewyOmega : Submodule R M :=
  ⨆ n : ℕ, loewyNat R M n

/-- Definitional formula for `PaperLib.Module.loewyOmega`. -/
theorem loewyOmega_def : loewyOmega R M = ⨆ n : ℕ, loewyNat R M n := rfl

/-- Every finite Loewy submodule is contained in `loewyOmega R M`. -/
theorem loewyNat_le_loewyOmega (n : ℕ) : loewyNat R M n ≤ loewyOmega R M :=
  le_iSup (loewyNat R M) n

/-- A module `M` has finite Loewy length if `loewyNat R M n = ⊤` for some `n : ℕ`. -/
@[expose]
def HasFiniteLoewyLength : Prop :=
  ∃ n : ℕ, loewyNat R M n = ⊤

/-- Definitional characterization of `PaperLib.Module.HasFiniteLoewyLength`. -/
theorem hasFiniteLoewyLength_def : HasFiniteLoewyLength R M ↔ ∃ n : ℕ, loewyNat R M n = ⊤ :=
  Iff.rfl

variable {R M}

/-- Every `R`-linear map `f : M →ₗ[R] M'` carries `loewyNat R M n` into `loewyNat R M' n`. -/
theorem map_loewyNat_le {M' : Type w} [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') (n : ℕ) : (loewyNat R M n).map f ≤ loewyNat R M' n := by
  induction n with
  | zero => simp
  | succ n ih => exact Submodule.map_loewyStep_le f ih

/-- If `loewyNat R M m = ⊤` and `m ≤ n`, then `loewyNat R M n = ⊤`. -/
theorem loewyNat_eq_top_of_le {m n : ℕ} (hmn : m ≤ n) (hm : loewyNat R M m = ⊤) :
    loewyNat R M n = ⊤ :=
  top_unique (hm ▸ loewyNat_mono R M hmn)

/-- A linear equivalence maps each term of the finite Loewy series onto the corresponding term. -/
@[simp]
theorem map_loewyNat_linearEquiv {M' : Type w} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (n : ℕ) : (loewyNat R M n).map (e : M →ₗ[R] M') = loewyNat R M' n := by
  refine le_antisymm (map_loewyNat_le (e : M →ₗ[R] M') n) ?_
  have h := Submodule.map_mono (f := (e : M →ₗ[R] M')) (map_loewyNat_le (e.symm : M' →ₗ[R] M) n)
  rwa [← Submodule.map_comp, e.comp_symm, Submodule.map_id] at h

/-- Pulling back `loewyNat R M' n` along an injective linear map recovers `loewyNat R M n`. -/
@[simp]
theorem comap_loewyNat_of_injective {M' : Type w} [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') (hf : Function.Injective f) (n : ℕ) :
    (loewyNat R M' n).comap f = loewyNat R M n := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mp (map_loewyNat_le f n))
  induction n with
  | zero => exact fun x hx ↦ hf (by simpa using hx)
  | succ n ih =>
    let K : Submodule R M := (loewyNat R M' (n + 1)).comap f
    refine Submodule.le_loewyStep_iff_isSemisimpleModule.mpr ?_
    let q : K →ₗ[R] M' ⧸ loewyNat R M' n := (loewyNat R M' n).mkQ.comp (f.comp K.subtype)
    have : IsSemisimpleModule R (LinearMap.range q) :=
      TauCeti.le_socle_iff_isSemisimpleModule.mp (by rintro _ ⟨y, rfl⟩; exact y.property)
    have hker : LinearMap.ker q ≤ (loewyNat R M n).comap K.subtype := fun y hy ↦ by
      have hfy : f y ∈ loewyNat R M' n :=
        (Submodule.Quotient.mk_eq_zero (loewyNat R M' n)).mp (LinearMap.mem_ker.mp hy)
      exact ih hfy
    have : IsSemisimpleModule R (K ⧸ LinearMap.ker q) :=
      IsSemisimpleModule.congr (LinearMap.quotKerEquivRange q)
    exact IsSemisimpleModule.of_surjective (Submodule.factor hker) (Submodule.factor_surjective _)

/-- Membership in `loewyOmega R M` is equivalent to membership in some `loewyNat R M n`. -/
theorem mem_loewyOmega_iff {x : M} : x ∈ loewyOmega R M ↔ ∃ n : ℕ, x ∈ loewyNat R M n :=
  Submodule.mem_iSup_of_directed (loewyNat R M) (loewyNat_mono R M).directed_le

/-- Every subsingleton module has finite Loewy length. -/
theorem hasFiniteLoewyLength_of_subsingleton [Subsingleton M] : HasFiniteLoewyLength R M :=
  ⟨0, Subsingleton.elim _ _⟩

/-- Every semisimple module has finite Loewy length. -/
theorem hasFiniteLoewyLength_of_isSemisimpleModule [IsSemisimpleModule R M] :
    HasFiniteLoewyLength R M :=
  ⟨1, by rw [loewyNat_one, TauCeti.socle_eq_top]⟩

/-- Finite Loewy length is inherited by quotients along surjective linear maps. -/
theorem HasFiniteLoewyLength.of_surjective {M' : Type w} [AddCommGroup M'] [Module R M']
    (h : HasFiniteLoewyLength R M) (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    HasFiniteLoewyLength R M' := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, top_unique ?_⟩
  calc (⊤ : Submodule R M') = (⊤ : Submodule R M).map f := by
        rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    _ = (loewyNat R M n).map f := by rw [hn]
    _ ≤ loewyNat R M' n := map_loewyNat_le f n

/-- Finite Loewy length is inherited by submodules along injective linear maps. -/
theorem HasFiniteLoewyLength.of_injective {M' : Type w} [AddCommGroup M'] [Module R M']
    (h : HasFiniteLoewyLength R M') (f : M →ₗ[R] M') (hf : Function.Injective f) :
    HasFiniteLoewyLength R M :=
  let ⟨n, hn⟩ := h
  ⟨n, by rw [← comap_loewyNat_of_injective f hf n, hn, Submodule.comap_top]⟩

/-- Finite Loewy length transfers along linear equivalences. -/
theorem HasFiniteLoewyLength.of_linearEquiv {M' : Type w} [AddCommGroup M'] [Module R M']
    (h : HasFiniteLoewyLength R M) (e : M ≃ₗ[R] M') : HasFiniteLoewyLength R M' :=
  h.of_surjective e.toLinearMap e.surjective

/-- Finite Loewy length is preserved by linear equivalences. -/
theorem hasFiniteLoewyLength_iff_of_linearEquiv {M' : Type w} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') : HasFiniteLoewyLength R M ↔ HasFiniteLoewyLength R M' :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

private theorem comap_mkQ_loewyNat_le_loewyNat_add {N : Submodule R M} {m : ℕ}
    (hm : N ≤ loewyNat R M m) (k : ℕ) :
    (loewyNat R (M ⧸ N) k).comap N.mkQ ≤ loewyNat R M (m + k) := by
  induction k with
  | zero => simpa [Submodule.comap_bot] using hm
  | succ k ih =>
    intro x hx
    have hkerN : N ≤ LinearMap.ker (loewyNat R M (m + k)).mkQ := by
      rw [Submodule.ker_mkQ]; exact hm.trans (loewyNat_mono R M (Nat.le_add_right m k))
    let g : ((M ⧸ N) ⧸ loewyNat R (M ⧸ N) k) →ₗ[R] (M ⧸ loewyNat R M (m + k)) :=
      Submodule.liftQ (loewyNat R (M ⧸ N) k)
        (Submodule.liftQ N (loewyNat R M (m + k)).mkQ hkerN) fun y hy ↦ by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective N y
          exact (Submodule.Quotient.mk_eq_zero _).mpr (ih hy)
    exact TauCeti.map_socle_le g (Submodule.mem_map_of_mem (f := g) hx)

/-- Finite Loewy length is closed under extensions. -/
theorem HasFiniteLoewyLength.of_submodule_and_quotient {N : Submodule R M}
    (hN : HasFiniteLoewyLength R N) (hQ : HasFiniteLoewyLength R (M ⧸ N)) :
    HasFiniteLoewyLength R M := by
  obtain ⟨m, hm⟩ := hN; obtain ⟨k, hk⟩ := hQ
  have hNle : N ≤ loewyNat R M m := by
    calc N = (loewyNat R N m).map N.subtype := by rw [hm, Submodule.map_subtype_top]
      _ ≤ loewyNat R M m := map_loewyNat_le N.subtype m
  refine ⟨m + k, top_unique ?_⟩
  simpa [hk] using comap_mkQ_loewyNat_le_loewyNat_add hNle k

private noncomputable def prodQuotInlEquiv (M' : Type w) [AddCommGroup M'] [Module R M'] :
    ((M × M') ⧸ LinearMap.range (LinearMap.inl R M M')) ≃ₗ[R] M' := by
  have hker : LinearMap.ker (LinearMap.snd R M M') = LinearMap.range (LinearMap.inl R M M') := by
    ext ⟨x, y⟩; simp [LinearMap.mem_ker, eq_comm]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((LinearMap.snd R M M').quotKerEquivOfSurjective fun y ↦ ⟨(0, y), rfl⟩)

/-- The binary product of two modules of finite Loewy length has finite Loewy length. -/
theorem HasFiniteLoewyLength.prod {M' : Type w} [AddCommGroup M'] [Module R M']
    (hM : HasFiniteLoewyLength R M) (hM' : HasFiniteLoewyLength R M') :
    HasFiniteLoewyLength R (M × M') :=
  HasFiniteLoewyLength.of_submodule_and_quotient
    (hM.of_linearEquiv (LinearEquiv.ofInjective (LinearMap.inl R M M')
      fun _ _ h ↦ congrArg Prod.fst h))
    (hM'.of_linearEquiv (prodQuotInlEquiv (M := M) M').symm)

/-- A finite product of modules of finite Loewy length has finite Loewy length. -/
theorem HasFiniteLoewyLength.pi {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (h : ∀ i, HasFiniteLoewyLength R (N i)) : HasFiniteLoewyLength R (∀ i, N i) :=
  Module.pi_induction' R (fun M _ _ ↦ HasFiniteLoewyLength R M)
    (fun M _ _ ↦ HasFiniteLoewyLength R M) (fun e hM ↦ hM.of_linearEquiv e)
    (fun e hM ↦ hM.of_linearEquiv e) hasFiniteLoewyLength_of_subsingleton
    (fun hA hB ↦ hA.prod hB) N h

end LoewyNat

/-! ### Section 2: Semiartinian modules -/

section Semiartinian

/-- A left `R`-module `M` is **semiartinian** (or *Loewy*) if every nonzero quotient `M ⧸ N` has
nonzero socle. -/
class IsSemiartinian (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop where
  /-- Every proper submodule `N` of `M` yields a quotient `M ⧸ N` with nonzero socle. -/
  socle_quotient_ne_bot : ∀ N : Submodule R M, N ≠ ⊤ → TauCeti.socle R (M ⧸ N) ≠ ⊥

variable {R : Type u} {M : Type v} {M' : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Definitional characterization of `PaperLib.Module.IsSemiartinian`. -/
theorem isSemiartinian_iff :
    IsSemiartinian R M ↔ ∀ N : Submodule R M, N ≠ ⊤ → TauCeti.socle R (M ⧸ N) ≠ ⊥ :=
  ⟨fun h ↦ h.socle_quotient_ne_bot, fun h ↦ ⟨h⟩⟩

/-- Every nontrivial semiartinian module has nonzero socle. -/
theorem IsSemiartinian.socle_ne_bot_of_nontrivial [IsSemiartinian R M] [Nontrivial M] :
    TauCeti.socle R M ≠ ⊥ := by
  intro hs
  let e : M ≃ₗ[R] M ⧸ (⊥ : Submodule R M) := (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  refine IsSemiartinian.socle_quotient_ne_bot (⊥ : Submodule R M) bot_ne_top ?_
  rw [← TauCeti.socle_map_equiv e, hs, Submodule.map_bot]

/-- Every subsingleton module is semiartinian. -/
instance IsSemiartinian.instOfSubsingleton [Subsingleton M] : IsSemiartinian R M where
  socle_quotient_ne_bot N hN := absurd (Subsingleton.elim N ⊤) hN

/-- Every semisimple module is semiartinian. -/
instance IsSemiartinian.instOfIsSemisimpleModule [IsSemisimpleModule R M] :
    IsSemiartinian R M where
  socle_quotient_ne_bot N hN := by
    have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
    rw [TauCeti.socle_eq_top]; exact top_ne_bot

/-- Every simple module is semiartinian. -/
instance IsSemiartinian.instOfIsSimpleModule [IsSimpleModule R M] : IsSemiartinian R M :=
  inferInstance

/-- Any quotient (along a surjective linear map) of a semiartinian module is semiartinian. -/
theorem IsSemiartinian.of_surjective [IsSemiartinian R M] (f : M →ₗ[R] M')
    (hf : Function.Surjective f) : IsSemiartinian R M' where
  socle_quotient_ne_bot N hN := by
    have hcomap : N.comap f ≠ ⊤ := fun htop ↦ hN <| by
      rw [← Submodule.map_comap_eq_of_surjective hf N, htop, Submodule.map_top,
        LinearMap.range_eq_top.mpr hf]
    let g : M →ₗ[R] M' ⧸ N := N.mkQ.comp f
    have hgKer : LinearMap.ker g = N.comap f := by
      ext; simp [g, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    let e : (M ⧸ N.comap f) ≃ₗ[R] (M' ⧸ N) :=
      (Submodule.quotEquivOfEq _ _ hgKer.symm).trans
        (g.quotKerEquivOfSurjective (N.mkQ_surjective.comp hf))
    intro hs
    refine IsSemiartinian.socle_quotient_ne_bot (N.comap f) hcomap ?_
    have hmap := TauCeti.socle_map_equiv e.symm
    rw [hs, Submodule.map_bot] at hmap; exact hmap.symm

/-- Every quotient `M ⧸ N` of a semiartinian module `M` is semiartinian. -/
instance IsSemiartinian.instQuotient [IsSemiartinian R M] (N : Submodule R M) :
    IsSemiartinian R (M ⧸ N) :=
  IsSemiartinian.of_surjective N.mkQ N.mkQ_surjective

/-- Semiartinianness transfers along linear equivalences. -/
theorem IsSemiartinian.of_linearEquiv [IsSemiartinian R M] (e : M ≃ₗ[R] M') :
    IsSemiartinian R M' :=
  IsSemiartinian.of_surjective e.toLinearMap e.surjective

/-- Semiartinianness is preserved by linear equivalences. -/
theorem isSemiartinian_iff_of_linearEquiv (e : M ≃ₗ[R] M') :
    IsSemiartinian R M ↔ IsSemiartinian R M' :=
  ⟨fun _ ↦ IsSemiartinian.of_linearEquiv e, fun _ ↦ IsSemiartinian.of_linearEquiv e.symm⟩

private theorem socle_ne_bot_of_injective_of_socle_ne_bot {P : Type*} [AddCommGroup P] [Module R P]
    (φ : P →ₗ[R] M) (hφ : Function.Injective φ) (h : TauCeti.socle R P ≠ ⊥) :
    TauCeti.socle R M ≠ ⊥ := fun hbot ↦ h <|
  Submodule.map_injective_of_injective hφ
    (by simpa [hbot] using le_bot_iff.mp (hbot ▸ TauCeti.map_socle_le φ))

/-- Every submodule of a semiartinian module is semiartinian. -/
instance IsSemiartinian.instSubmodule [IsSemiartinian R M] (N : Submodule R M) :
    IsSemiartinian R N where
  socle_quotient_ne_bot K hK := by
    let L : Submodule R M := K.map N.subtype
    have hLN : L ≤ N := Submodule.map_subtype_le N K
    have hLneN : L ≠ N := fun hEq ↦ hK <| Submodule.map_injective_of_injective N.subtype_injective
      (by rwa [Submodule.map_subtype_top])
    -- Work inside `Q := M ⧸ L`; choose `P` maximal disjoint from `E := N.map L.mkQ` so `E` embeds
    -- essentially into `Q ⧸ P`, capturing every simple submodule of `Q ⧸ P`.
    let E : Submodule R (M ⧸ L) := N.map L.mkQ
    have hEne : E ≠ ⊥ := fun hbot ↦ hLneN <| le_antisymm hLN fun x hx ↦
      (Submodule.Quotient.mk_eq_zero L).mp
        ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hx))
    have hchain : ∀ c ⊆ {P : Submodule R (M ⧸ L) | Disjoint E P}, IsChain (· ≤ ·) c →
        ∀ y ∈ c, ∃ ub ∈ {P : Submodule R (M ⧸ L) | Disjoint E P}, ∀ z ∈ c, z ≤ ub := by
      intro c hcS hch y hyc
      refine ⟨sSup c, Submodule.disjoint_def.mpr fun x hxE hxSup ↦ ?_, fun _ hz ↦ le_sSup hz⟩
      obtain ⟨P, hPc, hxP⟩ := (Submodule.mem_sSup_of_directed ⟨y, hyc⟩ hch.directedOn).mp hxSup
      exact Submodule.disjoint_def.mp (hcS hPc) x hxE hxP
    obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ _ hchain ⊥ (disjoint_bot_right)
    have hPneTop : P ≠ ⊤ := fun htop ↦ hEne (by simpa [htop] using hPmax.prop)
    have hsocP : TauCeti.socle R ((M ⧸ L) ⧸ P) ≠ ⊥ :=
      IsSemiartinian.socle_quotient_ne_bot P hPneTop
    have hEss : TauCeti.IsEssential (LinearMap.range (P.mkQ ∘ₗ E.subtype)) :=
      TauCeti.isEssential_range_mkQ_comp_subtype hPmax
    -- `N ⧸ K ≃ₗ[R] E ≃ₗ[R] range (P.mkQ ∘ₗ E.subtype)` contains `socle R ((M ⧸ L) ⧸ P) ≠ ⊥`.
    have hsocLe : TauCeti.socle R ((M ⧸ L) ⧸ P) ≤ LinearMap.range (P.mkQ ∘ₗ E.subtype) :=
      hEss.socle_le
    have hsocRange : TauCeti.socle R (LinearMap.range (P.mkQ ∘ₗ E.subtype)) ≠ ⊥ := fun hbot ↦
      hsocP <| by
        have hmap := TauCeti.map_subtype_socle (LinearMap.range (P.mkQ ∘ₗ E.subtype))
        rw [hbot, Submodule.map_bot, inf_eq_right.mpr hsocLe] at hmap; exact hmap.symm
    have hinjPE : Function.Injective (P.mkQ ∘ₗ E.subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hxP : (x : M ⧸ L) ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hx
      exact Subtype.ext (Submodule.disjoint_def.mp hPmax.prop x x.property hxP)
    let ψ : N →ₗ[R] M ⧸ L := L.mkQ.comp N.subtype
    have hkerψ : LinearMap.ker ψ = K := by
      ext ⟨y, hy⟩
      simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨fun ⟨z, hzK, hzy⟩ ↦ ?_, fun hyK ↦ ⟨⟨y, hy⟩, hyK, rfl⟩⟩
      have hz : z = ⟨y, hy⟩ := Subtype.ext (show (z : M) = y from hzy)
      exact hz ▸ hzK
    have hrangeψ : LinearMap.range ψ = E := by ext; simp [ψ, E]
    let e : (N ⧸ K) ≃ₗ[R] LinearMap.range (P.mkQ ∘ₗ E.subtype) :=
      (Submodule.quotEquivOfEq K _ hkerψ.symm).trans <| (LinearMap.quotKerEquivRange ψ).trans <|
        (LinearEquiv.ofEq _ E hrangeψ).trans (LinearEquiv.ofInjective _ hinjPE)
    intro hs
    exact hsocRange (by rw [← TauCeti.socle_map_equiv e, hs, Submodule.map_bot])

/-- Semiartinianness is inherited along injective linear maps. -/
theorem IsSemiartinian.of_injective [IsSemiartinian R M'] (f : M →ₗ[R] M')
    (hf : Function.Injective f) : IsSemiartinian R M :=
  IsSemiartinian.of_linearEquiv (LinearEquiv.ofInjective f hf).symm

/-- In a semiartinian module `M`, the socle `TauCeti.socle R M` is an essential submodule. -/
theorem IsSemiartinian.isEssential_socle [IsSemiartinian R M] :
    TauCeti.IsEssential (TauCeti.socle R M) := by
  rw [TauCeti.isEssential_iff]
  intro K hK
  by_contra hKbot
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hKbot
  have hmap := TauCeti.map_subtype_socle K
  rw [inf_comm, hK] at hmap
  exact IsSemiartinian.socle_ne_bot_of_nontrivial (R := R) (M := K)
    (Submodule.map_injective_of_injective K.subtype_injective (by simpa using hmap))

/-- Every module of finite Loewy length is semiartinian. -/
theorem IsSemiartinian.of_hasFiniteLoewyLength (h : HasFiniteLoewyLength R M) :
    IsSemiartinian R M where
  socle_quotient_ne_bot N hN := by
    obtain ⟨n, hn⟩ := h.of_surjective N.mkQ N.mkQ_surjective
    have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
    intro hsoc
    have hzero : ∀ j : ℕ, loewyNat R (M ⧸ N) j = ⊥ := fun j ↦
      Nat.rec rfl (fun j ih ↦ by rw [loewyNat_succ, ih, Submodule.loewyStep_bot, hsoc]) j
    exact bot_ne_top (hzero n ▸ hn)

/-- Every Artinian module is semiartinian. -/
theorem IsSemiartinian.of_isArtinian [IsArtinian R M] : IsSemiartinian R M where
  socle_quotient_ne_bot N hN := by
    have : IsArtinian R (M ⧸ N) := isArtinian_of_surjective M N.mkQ N.mkQ_surjective
    have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
    have : IsStronglyAtomic (Submodule R (M ⧸ N)) := WellFoundedLT.isStronglyAtomic
    obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule R (M ⧸ N))
    exact fun hbot ↦
      hS.1 (le_bot_iff.mp (hbot ▸ TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hS)))

/-- Every module finite-dimensional over a base field `K` (with `[Algebra K R]`) is semiartinian. -/
theorem IsSemiartinian.of_finite_over_field {K : Type*} [Field K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [Module.Finite K M] : IsSemiartinian R M := by
  have : IsArtinian R M := isArtinian_of_tower K (M := M) inferInstance
  exact IsSemiartinian.of_isArtinian

private theorem socle_quotient_ne_bot_of_submodule_not_le {N K : Submodule R M}
    [IsSemiartinian R N] (hNK : ¬ N ≤ K) : TauCeti.socle R (M ⧸ K) ≠ ⊥ := by
  have hne : K.comap N.subtype ≠ ⊤ := fun htop ↦
    hNK fun x hx ↦ (htop ▸ Submodule.mem_top : (⟨x, hx⟩ : N) ∈ K.comap N.subtype)
  let φ : (N ⧸ K.comap N.subtype) →ₗ[R] (M ⧸ K) :=
    Submodule.liftQ (K.comap N.subtype) (K.mkQ.comp N.subtype) fun _ hx ↦
      (Submodule.Quotient.mk_eq_zero K).mpr hx
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
    ext; simp [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  exact socle_ne_bot_of_injective_of_socle_ne_bot φ hinj
    (IsSemiartinian.socle_quotient_ne_bot (K.comap N.subtype) hne)

/-- Semiartinianness is closed under extensions. -/
theorem IsSemiartinian.of_submodule_and_quotient {N : Submodule R M}
    [IsSemiartinian R N] [IsSemiartinian R (M ⧸ N)] : IsSemiartinian R M where
  socle_quotient_ne_bot K hK := by
    by_cases hNK : N ≤ K
    · have : IsSemiartinian R (M ⧸ K) :=
        IsSemiartinian.of_surjective (Submodule.factor hNK) (Submodule.factor_surjective hNK)
      have : Nontrivial (M ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hK
      exact IsSemiartinian.socle_ne_bot_of_nontrivial
    · exact socle_quotient_ne_bot_of_submodule_not_le hNK

/-- A supremum of an arbitrary family of semiartinian submodules is semiartinian. -/
theorem isSemiartinian_iSup {ι : Type*} (p : ι → Submodule R M)
    (hp : ∀ i, IsSemiartinian R (p i)) : IsSemiartinian R ↥(⨆ i, p i) where
  socle_quotient_ne_bot K hK := by
    have hnotAll : ∃ i, ¬ (p i).comap (⨆ j, p j).subtype ≤ K := by
      by_contra hall; push Not at hall
      refine hK (top_unique fun x _ ↦ ?_)
      have hle : (⨆ i, p i) ≤ K.map (⨆ j, p j).subtype :=
        iSup_le fun i y hy ↦ ⟨⟨y, le_iSup p i hy⟩, hall i hy, rfl⟩
      obtain ⟨y, hyK, hyx⟩ := hle x.property
      exact (Subtype.ext hyx) ▸ hyK
    obtain ⟨i, hi⟩ := hnotAll
    have : IsSemiartinian R (p i) := hp i
    have : IsSemiartinian R ((p i).comap (⨆ j, p j).subtype) :=
      IsSemiartinian.of_linearEquiv
        ((Submodule.comap_equiv_self_of_inj_of_le (⨆ j, p j).subtype_injective
          (by simpa using le_iSup p i)).symm)
    exact socle_quotient_ne_bot_of_submodule_not_le hi

/-- A supremum of a set of semiartinian submodules is semiartinian. -/
theorem isSemiartinian_sSup (s : Set (Submodule R M))
    (hs : ∀ N ∈ s, IsSemiartinian R N) : IsSemiartinian R ↥(sSup s) := by
  have : IsSemiartinian R ↥(⨆ N : s, (N : Submodule R M)) :=
    isSemiartinian_iSup (fun N : s ↦ (N : Submodule R M)) fun N ↦ hs N.val N.property
  exact IsSemiartinian.of_linearEquiv (LinearEquiv.ofEq _ _ (sSup_eq_iSup' s).symm)

/-- The join of two semiartinian submodules is semiartinian. -/
theorem isSemiartinian_sup {N₁ N₂ : Submodule R M}
    [IsSemiartinian R N₁] [IsSemiartinian R N₂] : IsSemiartinian R ↥(N₁ ⊔ N₂) := by
  let f : Bool → Submodule R M := Bool.rec N₂ N₁
  have heq : (⨆ b : Bool, f b) = N₁ ⊔ N₂ := iSup_bool_eq
  have : IsSemiartinian R ↥(⨆ b : Bool, f b) :=
    isSemiartinian_iSup f (by rintro (_ | _) <;> infer_instance)
  exact IsSemiartinian.of_linearEquiv (LinearEquiv.ofEq _ _ heq)

/-- The binary product of two semiartinian modules is semiartinian. -/
instance isSemiartinian_prod [IsSemiartinian R M] [IsSemiartinian R M'] :
    IsSemiartinian R (M × M') := by
  let N : Submodule R (M × M') := LinearMap.range (LinearMap.inl R M M')
  have : IsSemiartinian R N := IsSemiartinian.of_linearEquiv
    (LinearEquiv.ofInjective (LinearMap.inl R M M') fun _ _ h ↦ congrArg Prod.fst h)
  have : IsSemiartinian R ((M × M') ⧸ N) :=
    IsSemiartinian.of_linearEquiv (prodQuotInlEquiv (M := M) M').symm
  exact IsSemiartinian.of_submodule_and_quotient (N := N)

/-- A finite product of semiartinian modules is semiartinian. -/
theorem isSemiartinian_pi_of_finite {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, IsSemiartinian R (N i)] :
    IsSemiartinian R (∀ i, N i) :=
  Module.pi_induction' R (fun M _ _ ↦ IsSemiartinian R M) (fun M _ _ ↦ IsSemiartinian R M)
    (fun e _ ↦ IsSemiartinian.of_linearEquiv e) (fun e _ ↦ IsSemiartinian.of_linearEquiv e)
    inferInstance (fun _ _ ↦ isSemiartinian_prod) N fun _ ↦ inferInstance

/-- An arbitrary direct sum `Π₀ i, N i` of semiartinian modules is semiartinian. -/
instance isSemiartinian_dfinsupp {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, IsSemiartinian R (N i)] :
    IsSemiartinian R (Π₀ i, N i) := by
  classical
  have : IsSemiartinian R ↥(⨆ i, LinearMap.range (DFinsupp.lsingle (R := R) (M := N) i)) :=
    isSemiartinian_iSup _ fun i ↦
      IsSemiartinian.of_surjective (DFinsupp.lsingle (R := R) (M := N) i).rangeRestrict
        (DFinsupp.lsingle (R := R) (M := N) i).surjective_rangeRestrict
  exact IsSemiartinian.of_linearEquiv
    ((LinearEquiv.ofEq _ ⊤ DFinsupp.iSup_range_lsingle).trans Submodule.topEquiv)

/-- If `R` is a left semiartinian ring, then every left `R`-module is semiartinian. -/
theorem isSemiartinian_of_isSemiartinian_ring [IsSemiartinian R R] : IsSemiartinian R M := by
  classical
  have : IsSemiartinian R (M →₀ R) :=
    IsSemiartinian.of_linearEquiv (finsuppLequivDFinsupp R (ι := M) (M := R)).symm
  exact IsSemiartinian.of_surjective (Finsupp.linearCombination R (id : M → M))
    (Finsupp.linearCombination_id_surjective R M)

end Semiartinian

section SemiartinianChangeOfRings

variable {R : Type u} {S : Type v} {M : Type w} [Ring R] [Ring S] [AddCommGroup M] [Module S M]

/-- If `f : R →+* S` is a surjective ring homomorphism and the `R`-module structure on `M` is
compatible with `f` (`r • m = f r • m`), then `M` is semiartinian over `R` if and only if it is
semiartinian over `S`. -/
theorem isSemiartinian_iff_of_surjective [Module R M] (f : R →+* S) (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), r • m = f r • m) :
    IsSemiartinian R M ↔ IsSemiartinian S M := by
  have : RingHomSurjective f := ⟨hf⟩
  let l : M →ₛₗ[f] M := { AddMonoidHom.id M with map_smul' := fun r m ↦ hsmul r m }
  let e : Submodule R M ≃o Submodule S M :=
    Submodule.orderIsoMapComapOfBijective l Function.bijective_id
  have hsoc : ∀ N : Submodule R M,
      TauCeti.socle R (M ⧸ N) ≠ ⊥ ↔ TauCeti.socle S (M ⧸ e N) ≠ ⊥ := by
    intro N
    have hmem : ∀ x : M, x ∈ N ↔ x ∈ e N := fun _ ↦ by simp [e, l]
    let q : (M ⧸ N) →ₛₗ[f] (M ⧸ e N) := Submodule.liftQ N ((e N).mkQ.comp l) fun x hx ↦
      (Submodule.Quotient.mk_eq_zero (e N)).mpr ((hmem x).mp hx)
    have hqBij : Function.Bijective q :=
      ⟨fun a b hab ↦ by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N a
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N b
          exact (Submodule.Quotient.eq N).mpr ((hmem _).mpr ((Submodule.Quotient.eq (e N)).mp hab)),
        fun z ↦ let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (e N) z
          ⟨Submodule.Quotient.mk x, hx⟩⟩
    let eqv : Submodule R (M ⧸ N) ≃o Submodule S (M ⧸ e N) :=
      Submodule.orderIsoMapComapOfBijective q hqBij
    rw [ne_eq, ne_eq, not_iff_not, TauCeti.socle_eq_bot_iff, TauCeti.socle_eq_bot_iff]
    exact ⟨fun hR T hT ↦ hR (eqv.symm T)
        (isSimpleModule_iff_isAtom.mpr
          ((eqv.symm.isAtom_iff T).mpr (isSimpleModule_iff_isAtom.mp hT))),
      fun hS T hT ↦ hS (eqv T)
        (isSimpleModule_iff_isAtom.mpr ((eqv.isAtom_iff T).mpr (isSimpleModule_iff_isAtom.mp hT)))⟩
  rw [isSemiartinian_iff, isSemiartinian_iff]
  exact ⟨fun hR N hN ↦ by
      have h := hR (e.symm N) fun h ↦ hN (by rw [← e.apply_symm_apply N, h, map_top])
      rwa [hsoc (e.symm N), e.apply_symm_apply] at h,
    fun hS N hN ↦ (hsoc N).mpr (hS (e N) fun h ↦ hN (e.injective (by rwa [map_top])))⟩

end SemiartinianChangeOfRings

/-! ### Section 3: Semisimple radical quotient characterizations -/

section SemisimpleRadicalQuotient

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Over a ring `R` with semisimple radical quotient `R ⧸ Ring.jacobson R`, `M` is semisimple if
and only if `Ring.jacobson R • (⊤ : Submodule R M) = ⊥`. -/
theorem isSemisimpleModule_iff_jacobson_smul_top_eq_bot [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsSemisimpleModule R M ↔ Ring.jacobson R • (⊤ : Submodule R M) = ⊥ := by
  refine ⟨fun _ ↦ eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr m _ ↦
      Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator R M hr) m),
    fun hbot ↦ ?_⟩
  have : IsSemisimpleModule R (M ⧸ Ring.jacobson R • (⊤ : Submodule R M)) :=
    TauCeti.isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M
  exact IsSemisimpleModule.congr (Submodule.quotEquivOfEqBot _ hbot).symm

/-- Over a ring `R` with semisimple radical quotient `R ⧸ Ring.jacobson R`, the module radical
`Module.jacobson R M` equals `Ring.jacobson R • (⊤ : Submodule R M)`. -/
theorem jacobson_eq_jacobson_smul_top [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    Module.jacobson R M = Ring.jacobson R • (⊤ : Submodule R M) := by
  refine le_antisymm ?_ (Ring.jacobson_smul_top_le R M)
  have : IsSemisimpleModule R (M ⧸ Ring.jacobson R • (⊤ : Submodule R M)) :=
    TauCeti.isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M
  exact Module.jacobson_le_of_eq_bot (IsSemisimpleModule.jacobson_eq_bot R _)

/-- Over a ring `R` with semisimple radical quotient `R ⧸ Ring.jacobson R`, `N ≤ TauCeti.socle R M`
if and only if `Ring.jacobson R • N = ⊥`. -/
theorem le_socle_iff_jacobson_smul_eq_bot [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    {N : Submodule R M} : N ≤ TauCeti.socle R M ↔ Ring.jacobson R • N = ⊥ := by
  rw [TauCeti.le_socle_iff_isSemisimpleModule, isSemisimpleModule_iff_jacobson_smul_top_eq_bot]
  have hmap : (Ring.jacobson R • (⊤ : Submodule R N)).map N.subtype = Ring.jacobson R • N := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  exact ⟨fun h ↦ by rw [← hmap, h, Submodule.map_bot],
    fun h ↦ Submodule.map_injective_of_injective N.subtype_injective
      (by rw [hmap, h, Submodule.map_bot])⟩

/-- Over a ring `R` with semisimple radical quotient `R ⧸ Ring.jacobson R`, `x ∈ TauCeti.socle R M`
if and only if `r • x = 0` for all `r ∈ Ring.jacobson R`. -/
theorem mem_socle_iff_jacobson_smul_eq_zero [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {x : M} :
    x ∈ TauCeti.socle R M ↔ ∀ r ∈ Ring.jacobson R, r • x = 0 := by
  rw [← Submodule.span_singleton_le_iff_mem, le_socle_iff_jacobson_smul_eq_bot, eq_bot_iff,
    Submodule.smul_le]
  exact ⟨fun h r hr ↦ (Submodule.mem_bot R).mp (h r hr x (Submodule.mem_span_singleton_self x)),
    fun h r hr y hy ↦ by
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [Submodule.mem_bot, smul_smul]; exact h (r * s) (Ideal.IsTwoSided.mul_mem_of_left s hr)⟩

/-- Over a ring `R` with semisimple radical quotient `R ⧸ Ring.jacobson R`, `J^n` annihilates
`loewyNat R M n`. -/
theorem jacobson_pow_smul_loewyNat_eq_bot [IsSemisimpleRing (R ⧸ Ring.jacobson R)] (n : ℕ) :
    (Ring.jacobson R ^ n) • loewyNat R M n = ⊥ := by
  induction n generalizing M with
  | zero => rw [Submodule.pow_zero, loewyNat_zero, Submodule.smul_bot]
  | succ n ih =>
    have hstep : Ring.jacobson R • loewyNat R M (n + 1) ≤ loewyNat R M n :=
      Submodule.smul_le.mpr fun r hr x hx ↦
        (Submodule.Quotient.mk_eq_zero _).mp ((mem_socle_iff_jacobson_smul_eq_zero.mp hx) r hr)
    rw [eq_bot_iff, Submodule.pow_succ, Submodule.mul_smul]
    exact (smul_mono_right (Ring.jacobson R ^ n) hstep).trans ih.le

/-- Over a ring `R` with semisimple radical quotient `R ⧸ Ring.jacobson R`,
`loewyNat R M n = ⊤ ↔ (Ring.jacobson R ^ n) • ⊤ = ⊥`. -/
theorem loewyNat_eq_top_iff_jacobson_pow_smul_top_eq_bot [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (n : ℕ) : loewyNat R M n = ⊤ ↔ (Ring.jacobson R ^ n) • (⊤ : Submodule R M) = ⊥ := by
  refine ⟨fun hn ↦ by simpa [hn] using jacobson_pow_smul_loewyNat_eq_bot (R := R) (M := M) n,
    fun hbot ↦ ?_⟩
  induction n generalizing M with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hbot
    rw [loewyNat_zero, hbot]
  | succ n ih =>
    let K : Submodule R M := Ring.jacobson R • (⊤ : Submodule R M)
    have hKbot : (Ring.jacobson R ^ n) • (⊤ : Submodule R K) = ⊥ :=
      Submodule.map_injective_of_injective K.subtype_injective <| by
        rw [Submodule.map_smul'', Submodule.map_subtype_top, Submodule.map_bot,
          ← Submodule.mul_smul, ← Submodule.pow_succ]; exact hbot
    have hKle : K ≤ loewyNat R M n := by
      calc K = (loewyNat R K n).map K.subtype := by rw [ih hKbot, Submodule.map_subtype_top]
        _ ≤ loewyNat R M n := map_loewyNat_le K.subtype n
    have : IsSemisimpleModule R (M ⧸ loewyNat R M n) :=
      isSemisimpleModule_iff_jacobson_smul_top_eq_bot.mpr <|
        eq_bot_iff.mpr <| Submodule.smul_le.mpr fun r hr y _ ↦ by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (loewyNat R M n) y
          exact (Submodule.Quotient.mk_eq_zero _).mpr
            (hKle (Submodule.smul_mem_smul hr Submodule.mem_top))
    rw [loewyNat_succ, Submodule.loewyStep_def, TauCeti.socle_eq_top, Submodule.comap_top]

/-- Over a ring `R` with semisimple radical quotient `R ⧸ Ring.jacobson R`, `M` has finite Loewy
length iff `(Ring.jacobson R ^ n) • ⊤ = ⊥` for some `n : ℕ`. -/
theorem hasFiniteLoewyLength_iff_exists_jacobson_pow_smul_top_eq_bot
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    HasFiniteLoewyLength R M ↔ ∃ n : ℕ, (Ring.jacobson R ^ n) • (⊤ : Submodule R M) = ⊥ :=
  exists_congr fun n ↦ loewyNat_eq_top_iff_jacobson_pow_smul_top_eq_bot n

/-- Over an arbitrary ring `R`, if `Ring.jacobson R` is finitely generated as a left ideal, then
`Ring.jacobson R ^ n` is finitely generated as a left ideal for every `n : ℕ`. -/
theorem jacobson_pow_fg (hJ : (Ring.jacobson R).FG) (n : ℕ) : (Ring.jacobson R ^ n).FG :=
  Ideal.FG.pow hJ

/-- Over an arbitrary ring `R`, if `Ring.jacobson R` is finitely generated as a left ideal and
`N ≤ M` is finitely generated, then `Ring.jacobson R • N` is finitely generated. -/
theorem jacobson_smul_fg (hJ : (Ring.jacobson R).FG) {N : _root_.Submodule R M} (hN : N.FG) :
    (Ring.jacobson R • N).FG :=
  _root_.Submodule.FG.smul hJ hN

/-- Over an arbitrary ring `R`, if `Ring.jacobson R` is finitely generated as a left ideal and `M`
is a finitely generated left `R`-module, then `Ring.jacobson R • (⊤ : Submodule R M)` is
finitely generated. -/
theorem jacobson_smul_top_fg (hJ : (Ring.jacobson R).FG) [_root_.Module.Finite R M] :
    (Ring.jacobson R • (⊤ : _root_.Submodule R M)).FG :=
  _root_.Submodule.FG.smul hJ _root_.Module.Finite.fg_top

end SemisimpleRadicalQuotient

/-! ### Section 4: Hollow, local, and indecomposable modules -/

section HollowLocalIndecomposable

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

/-- A module `M` is **hollow** if `A ⊔ B = ⊤` implies `A = ⊤ ∨ B = ⊤` for all submodules `A, B`. -/
@[expose]
def IsHollow : Prop :=
  ∀ A B : Submodule R M, A ⊔ B = ⊤ → A = ⊤ ∨ B = ⊤

/-- A module `M` is **direct-sum indecomposable** if `IsCompl A B` implies `A = ⊥ ∨ B = ⊥`. -/
@[expose]
def IsDirectSumIndecomposable : Prop :=
  ∀ A B : Submodule R M, IsCompl A B → A = ⊥ ∨ B = ⊥

/-- A module `M` is **local** if it is nontrivial and has a largest proper submodule. -/
@[expose]
def IsLocalModule : Prop :=
  Nontrivial M ∧ ∃ P : Submodule R M, P ≠ ⊤ ∧ ∀ Q : Submodule R M, Q ≠ ⊤ → Q ≤ P

variable {R M}

/-- Definitional characterization of `PaperLib.Module.IsHollow`. -/
theorem isHollow_iff : IsHollow R M ↔ ∀ A B : Submodule R M, A ⊔ B = ⊤ → A = ⊤ ∨ B = ⊤ := Iff.rfl

/-- A module `M` is hollow if and only if every proper submodule of `M` is superfluous. -/
theorem isHollow_iff_forall_ne_top_isSuperfluous :
    IsHollow R M ↔ ∀ A : Submodule R M, A ≠ ⊤ → TauCeti.IsSuperfluous A :=
  ⟨fun hH A hA ↦ TauCeti.isSuperfluous_iff.mpr fun B hAB ↦ (hH A B hAB).resolve_left hA,
    fun hS A _ hAB ↦ if hA : A = ⊤ then Or.inl hA
      else Or.inr ((hS A hA).eq_top_of_sup_eq_top hAB)⟩

/-- Definitional characterization of `PaperLib.Module.IsDirectSumIndecomposable`. -/
theorem isDirectSumIndecomposable_iff :
    IsDirectSumIndecomposable R M ↔ ∀ A B : Submodule R M, IsCompl A B → A = ⊥ ∨ B = ⊥ := Iff.rfl

/-- Every hollow module is direct-sum indecomposable. -/
theorem IsHollow.isDirectSumIndecomposable (hH : IsHollow R M) : IsDirectSumIndecomposable R M :=
  fun A B hAB ↦ (hH A B hAB.sup_eq_top).elim
    (fun hA ↦ Or.inr (by simpa [hA] using hAB.inf_eq_bot))
    (fun hB ↦ Or.inl (by simpa [hB] using hAB.inf_eq_bot))

/-- Definitional characterization of `PaperLib.Module.IsLocalModule`. -/
theorem isLocalModule_iff :
    IsLocalModule R M ↔
      Nontrivial M ∧ ∃ P : Submodule R M, P ≠ ⊤ ∧ ∀ Q : Submodule R M, Q ≠ ⊤ → Q ≤ P := Iff.rfl

/-- A local module has a unique maximal submodule (coatom of `Submodule R M`). -/
theorem IsLocalModule.isCoatom_unique (hL : IsLocalModule R M) :
    ∃! P : Submodule R M, IsCoatom P := by
  obtain ⟨_, P, hPtop, hPmax⟩ := hL
  refine ⟨P, ⟨hPtop, fun Q hPQ ↦ by_contra fun hQ ↦ hPQ.not_ge (hPmax Q hQ)⟩, fun Q hQ ↦ ?_⟩
  refine le_antisymm (hPmax Q hQ.1) (by_contra fun hle ↦ ?_)
  have htop : P ⊔ Q = ⊤ := hQ.2 _ (lt_of_le_of_ne le_sup_right fun heq ↦ hle (heq ▸ le_sup_left))
  exact hPtop (by rwa [sup_eq_left.mpr (hPmax Q hQ.1)] at htop)

/-- Every local module is hollow. -/
theorem isHollow_of_isLocalModule (hL : IsLocalModule R M) : IsHollow R M := by
  obtain ⟨_, P, hPtop, hPmax⟩ := hL
  intro A B hAB
  by_contra hnot; push Not at hnot
  exact hPtop (top_le_iff.mp (hAB ▸ sup_le (hPmax A hnot.1) (hPmax B hnot.2)))

/-- A finitely generated module is local if and only if it has a unique maximal submodule. -/
theorem isLocalModule_iff_existsUnique_isCoatom_of_fg [Module.Finite R M] :
    IsLocalModule R M ↔ ∃! P : Submodule R M, IsCoatom P := by
  refine ⟨IsLocalModule.isCoatom_unique, fun ⟨P, hP, huniq⟩ ↦ ?_⟩
  have : Nontrivial M := by_contra fun h ↦
    have := not_nontrivial_iff_subsingleton.mp h; hP.1 (Subsingleton.elim P ⊤)
  refine ⟨inferInstance, P, hP.1, fun Q hQ ↦ ?_⟩
  obtain ⟨m, hm, hQm⟩ := (eq_top_or_exists_le_coatom Q).resolve_left hQ
  exact (huniq m hm) ▸ hQm

end HollowLocalIndecomposable

section LocalRingCyclic

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Over a local ring `R`, every cyclic module is hollow. -/
theorem isHollow_of_cyclic_of_isLocalRing [IsLocalRing R]
    (hcyc : ∃ x : M, Submodule.span R {x} = ⊤) : IsHollow R M := by
  obtain ⟨x, hx⟩ := hcyc
  intro A B hAB
  let φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M x
  have hφSurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, hx]
  have h1 : (1 : R) ∈ A.comap φ ⊔ B.comap φ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : x ∈ A ⊔ B)
    obtain ⟨u, hu⟩ := hφSurj a; obtain ⟨v, hv⟩ := hφSurj b
    have hker : 1 - u - v ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_sub, hu, hv]
      have h1φ : φ 1 = x := by simp [φ]
      rw [h1φ, sub_eq_zero, sub_eq_iff_eq_add, add_comm, hab]
    have hu' : u + (1 - u - v) ∈ A.comap φ := by
      rw [Submodule.mem_comap, map_add, LinearMap.mem_ker.mp hker, add_zero, hu]; exact ha
    exact Submodule.mem_sup.mpr ⟨u + (1 - u - v), hu', v, by rwa [Submodule.mem_comap, hv], by abel⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one huv with hu' | hv'
  · left
    have h1A : (1 : R) ∈ A.comap φ :=
      Ideal.eq_top_of_isUnit_mem (A.comap φ) hu hu' ▸ Submodule.mem_top
    have hxA : x ∈ A := by simpa [φ] using h1A
    exact top_unique (hx ▸ (Submodule.span_singleton_le_iff_mem x A).mpr hxA)
  · right
    have h1B : (1 : R) ∈ B.comap φ :=
      Ideal.eq_top_of_isUnit_mem (B.comap φ) hv hv' ▸ Submodule.mem_top
    have hxB : x ∈ B := by simpa [φ] using h1B
    exact top_unique (hx ▸ (Submodule.span_singleton_le_iff_mem x B).mpr hxB)

/-- Over a local ring `R`, every cyclic module is direct-sum indecomposable. -/
theorem isDirectSumIndecomposable_of_cyclic_of_isLocalRing [IsLocalRing R]
    (hcyc : ∃ x : M, Submodule.span R {x} = ⊤) : IsDirectSumIndecomposable R M :=
  (isHollow_of_cyclic_of_isLocalRing hcyc).isDirectSumIndecomposable

/-- Over a local ring `R`, every nontrivial cyclic module is indecomposable. -/
theorem isIndecomposableModule_of_cyclic_of_isLocalRing [IsLocalRing R] [Nontrivial M]
    (hcyc : ∃ x : M, Submodule.span R {x} = ⊤) : TauCeti.IsIndecomposableModule R M :=
  TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl.mpr
    ⟨inferInstance, isDirectSumIndecomposable_of_cyclic_of_isLocalRing hcyc⟩

/-- Over a local ring `R`, every nontrivial cyclic module is local. -/
theorem isLocalModule_of_cyclic_of_isLocalRing [IsLocalRing R] [Nontrivial M]
    (hcyc : ∃ x : M, Submodule.span R {x} = ⊤) : IsLocalModule R M := by
  have hH : IsHollow R M := isHollow_of_cyclic_of_isLocalRing hcyc
  obtain ⟨x, hx⟩ := hcyc
  have : Module.Finite R M := ⟨⟨{x}, by simpa using hx⟩⟩
  obtain ⟨P, hP, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left bot_ne_top
  refine ⟨inferInstance, P, hP.1, fun Q hQ ↦ by_contra fun hle ↦ ?_⟩
  have hsup : Q ⊔ P = ⊤ := hP.2 _ (lt_of_le_of_ne le_sup_right fun heq ↦ hle (heq ▸ le_sup_left))
  exact (hH Q P hsup).elim hQ hP.1

end LocalRingCyclic

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

section Examples

/-- The finite cyclic `ℤ`-module `ZMod 2` is semiartinian. -/
theorem isSemiartinian_zmod_two : IsSemiartinian ℤ (ZMod 2) :=
  have : IsArtinian ℤ (ZMod 2) := isArtinian_of_finite
  IsSemiartinian.of_isArtinian

/-- The finite cyclic `ℤ`-module `ZMod 2` has finite Loewy length. -/
theorem hasFiniteLoewyLength_zmod_two : HasFiniteLoewyLength ℤ (ZMod 2) := by
  have : IsSimpleModule ℤ (ZMod 2) := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstance, fun x hx y ↦ ?_⟩
    fin_cases x <;> fin_cases y
    · exact absurd rfl hx
    · exact absurd rfl hx
    · exact ⟨0, zero_zsmul _⟩
    · exact ⟨1, one_zsmul _⟩
  exact hasFiniteLoewyLength_of_isSemisimpleModule

/-- The regular `ℤ`-module `ℤ` is not semiartinian, since `TauCeti.socle ℤ ℤ = ⊥`. -/
theorem not_isSemiartinian_int : ¬ IsSemiartinian ℤ ℤ := fun _ ↦
  IsSemiartinian.socle_ne_bot_of_nontrivial (R := ℤ) (M := ℤ) TauCeti.socle_int

/-- The regular `ℤ`-module `ℤ` does not have finite Loewy length. -/
theorem not_hasFiniteLoewyLength_int : ¬ HasFiniteLoewyLength ℤ ℤ := fun h ↦
  not_isSemiartinian_int (IsSemiartinian.of_hasFiniteLoewyLength h)

/-- Positive `[Nontrivial]` witness: `ℚ` as a `ℚ`-module is local, hollow, indecomposable, and
direct-sum indecomposable. -/
theorem isLocalModule_rat :
    IsLocalModule ℚ ℚ ∧ IsHollow ℚ ℚ ∧ TauCeti.IsIndecomposableModule ℚ ℚ ∧
      IsDirectSumIndecomposable ℚ ℚ := by
  have hcyc : ∃ x : ℚ, Submodule.span ℚ {x} = ⊤ :=
    ⟨1, top_unique fun q _ ↦ Submodule.mem_span_singleton.mpr ⟨q, mul_one q⟩⟩
  have hloc : IsLocalModule ℚ ℚ := isLocalModule_of_cyclic_of_isLocalRing hcyc
  have hhol : IsHollow ℚ ℚ := isHollow_of_isLocalModule hloc
  exact ⟨hloc, hhol, isIndecomposableModule_of_cyclic_of_isLocalRing hcyc,
    hhol.isDirectSumIndecomposable⟩

/-- Negative `[Nontrivial]` witness: `ℚ × ℚ` as a `ℚ`-module is neither direct-sum indecomposable,
nor indecomposable, nor hollow, nor local. -/
theorem not_isLocalModule_ratProd :
    ¬ IsDirectSumIndecomposable ℚ (ℚ × ℚ) ∧ ¬ TauCeti.IsIndecomposableModule ℚ (ℚ × ℚ) ∧
      ¬ IsHollow ℚ (ℚ × ℚ) ∧ ¬ IsLocalModule ℚ (ℚ × ℚ) := by
  let L₁ : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  let L₂ : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
  have hcompl : IsCompl L₁ L₂ := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr <| top_unique fun ⟨a, b⟩ _ ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have h0 : a = 0 := (Prod.mk.inj hb).1.symm
      simp [h0]
    · exact Submodule.mem_sup.mpr ⟨(a, 0), ⟨a, rfl⟩, (0, b), ⟨b, rfl⟩, by simp⟩
  have h1ne : L₁ ≠ ⊥ := fun h ↦ by
    have : ((1 : ℚ), (0 : ℚ)) = (0, 0) := (Submodule.mem_bot ℚ).mp (h ▸ ⟨1, rfl⟩)
    exact one_ne_zero (Prod.mk.inj this).1
  have h2ne : L₂ ≠ ⊥ := fun h ↦ by
    have : ((0 : ℚ), (1 : ℚ)) = (0, 0) := (Submodule.mem_bot ℚ).mp (h ▸ ⟨1, rfl⟩)
    exact one_ne_zero (Prod.mk.inj this).2
  have hnotDSI : ¬ IsDirectSumIndecomposable ℚ (ℚ × ℚ) :=
    fun h ↦ (h L₁ L₂ hcompl).elim h1ne h2ne
  exact ⟨hnotDSI,
    fun h ↦ hnotDSI (TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl.mp h).2,
    fun h ↦ hnotDSI h.isDirectSumIndecomposable,
    fun h ↦ hnotDSI (isHollow_of_isLocalModule h).isDirectSumIndecomposable⟩

end Examples

end Module

end PaperLib
