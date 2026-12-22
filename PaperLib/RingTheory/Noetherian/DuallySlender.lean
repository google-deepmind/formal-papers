module

public import Mathlib.Data.Set.Countable
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.DirectSum.Internal

import Mathlib.Basic.Countable.Small
import Mathlib.Logic.Small.Set
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Dually Slender Modules

This module introduces dually slender (also called small) modules over semirings and rings, together
with their chain, direct-sum, and finiteness characterizations:

1. **Definition and universe lifting** (`PaperLib.Module.IsDuallySlender`,
   `PaperLib.Module.isDuallySlender_def`, `PaperLib.Module.isDuallySlender_iff`,
   `PaperLib.Module.IsDuallySlender.exists_finset_of_directSum`): a module `M : Type v` over a
   semiring `R : Type u` is dually slender if every `R`-linear map `M →ₗ[R] ⨁ i, E i` vanishes
   outside some finite subset of the index type. Shrinking the active indices and coordinate ranges
   lifts this property to direct sums in arbitrary universes.
2. **Chain and direct-sum characterizations**
   (`PaperLib.Module.IsDuallySlender.not_monotone_iSup_eq_top`,
   `PaperLib.Module.IsDuallySlender.not_strictMono_iSup_eq_top`,
   `PaperLib.Module.IsDuallySlender.of_not_strictMono_iSup_eq_top`,
   `PaperLib.Module.isDuallySlender_iff_not_strictMono_iSup_eq_top`,
   `PaperLib.Module.IsDuallySlender.range_le_biSup_summand`,
   `PaperLib.Module.IsDuallySlender.le_biSup_of_iSupIndep`): over a ring `R`, a module `M` is
   dually slender if and only if it admits no strictly increasing `ℕ`-indexed chain of submodules
   whose supremum is `⊤` (and equivalently no monotone chain of proper submodules with supremum
   `⊤`); equivalently, images in direct sums and independent submodule families lie inside finite
   partial sums.
3. **Finite-generation sufficiency, closure, and countable rigidity**
   (`PaperLib.Module.exists_finset_eq_zero_of_fg`, `PaperLib.Module.Finite.isDuallySlender`,
   `PaperLib.Module.IsDuallySlender.fg_of_countable_span`,
   `PaperLib.Module.IsDuallySlender.finite_of_countable_span`,
   `PaperLib.Module.IsDuallySlender.of_surjective_of_ring`,
   `PaperLib.Module.IsDuallySlender.of_surjective`,
   `PaperLib.Module.IsDuallySlender.congr_of_ring`, `PaperLib.Module.IsDuallySlender.congr`,
   `PaperLib.Module.IsDuallySlender.prod`, `PaperLib.Module.IsDuallySlender.pi`): every finitely
   generated module is dually slender, every countably spanned dually slender module over a ring is
   finitely generated, and dually slender modules are closed under surjective images, equivalences,
   binary products, and finite products.
4. **Concrete witnesses** (`PaperLib.Module.isDuallySlender_int`,
   `PaperLib.Module.not_isDuallySlender_int_rat`,
   `PaperLib.Module.not_isDuallySlender_directSum_nat`): `ℤ` is dually slender over `ℤ`, whereas
   `ℚ` over `ℤ` and `⨁ _ : ℕ, R` over any nontrivial semiring `R` fail to be dually slender.

## Main declarations

- `PaperLib.Module.IsDuallySlender`, `PaperLib.Module.isDuallySlender_def`,
  `PaperLib.Module.isDuallySlender_iff`,
  `PaperLib.Module.IsDuallySlender.exists_finset_of_directSum`
- `PaperLib.Module.IsDuallySlender.not_monotone_iSup_eq_top`,
  `PaperLib.Module.IsDuallySlender.not_strictMono_iSup_eq_top`,
  `PaperLib.Module.IsDuallySlender.of_not_strictMono_iSup_eq_top`,
  `PaperLib.Module.isDuallySlender_iff_not_strictMono_iSup_eq_top`,
  `PaperLib.Module.IsDuallySlender.range_le_biSup_summand`,
  `PaperLib.Module.IsDuallySlender.le_biSup_of_iSupIndep`
- `PaperLib.Module.exists_finset_eq_zero_of_fg`, `PaperLib.Module.Finite.isDuallySlender`,
  `PaperLib.Module.IsDuallySlender.fg_of_countable_span`,
  `PaperLib.Module.IsDuallySlender.finite_of_countable_span`,
  `PaperLib.Module.IsDuallySlender.of_surjective_of_ring`,
  `PaperLib.Module.IsDuallySlender.of_surjective`,
  `PaperLib.Module.IsDuallySlender.congr_of_ring`, `PaperLib.Module.IsDuallySlender.congr`,
  `PaperLib.Module.IsDuallySlender.prod`, `PaperLib.Module.IsDuallySlender.pi`
- `PaperLib.Module.isDuallySlender_int`, `PaperLib.Module.not_isDuallySlender_int_rat`,
  `PaperLib.Module.not_isDuallySlender_directSum_nat`

## References

- Paul C. Eklof, K. R. Goodearl, and Jan Trlifaj, *Dually slender modules and steady rings*,
  Forum Mathematicum, 1997, `doi:10.1515/form.1997.9.61`.
- Rüdiger Göbel and Jan Trlifaj, *Approximations and Endomorphism Algebras of Modules*,
  De Gruyter, 2006, `doi:10.1515/9783110199727`.
* George M. Bergman, *An elementary result on infinite and finite direct sums of modules*,
  arXiv:2208.06511 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace PaperLib

namespace Module

/-! ### 1. Definition and universe lifting -/

section Def

universe u v in
/-- An `R`-module `M : Type v` over a semiring `R : Type u` is *dually slender*
(`PaperLib.Module.IsDuallySlender R M`) if every `R`-linear map `M →ₗ[R] ⨁ i, E i` into a direct
sum of `R`-modules `E : ι → Type v` indexed by `ι : Type v` vanishes outside a finite subset
`s : Finset ι` on all elements of `M`. -/
class IsDuallySlender (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
    [Module R M] : Prop where
  /-- Every `R`-linear map from `M` into a direct sum `⨁ i, E i` (with `ι : Type v` and
  `E : ι → Type v`) vanishes outside a finite subset `s : Finset ι`. -/
  exists_finset_eq_zero :
    ∀ {ι : Type v} (E : ι → Type v) [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
      (f : M →ₗ[R] ⨁ i, E i), ∃ s : Finset ι, ∀ x i, i ∉ s → f x i = 0

universe u v in
/-- Definitional characterization of `Module.IsDuallySlender`. -/
theorem isDuallySlender_def {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsDuallySlender R M ↔
      ∀ {ι : Type v} (E : ι → Type v) [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
        (f : M →ₗ[R] ⨁ i, E i), ∃ s : Finset ι, ∀ x i, i ∉ s → f x i = 0 :=
  ⟨fun h ↦ h.exists_finset_eq_zero, fun h ↦ ⟨h⟩⟩

universe u v in
/-- An `R`-module `M : Type v` is dually slender if and only if every `R`-linear map
`M →ₗ[R] ⨁ i, E i` into a direct sum in `Type v` vanishes outside a finite subset of `ι`. -/
@[grind =]
theorem isDuallySlender_iff {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsDuallySlender R M ↔
      ∀ {ι : Type v} (E : ι → Type v) [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
        (f : M →ₗ[R] ⨁ i, E i), ∃ s : Finset ι, ∀ x i, i ∉ s → f x i = 0 :=
  isDuallySlender_def

universe u v w₁ w₂ in
/-- Every `R`-linear map from a dually slender `R`-module `M : Type v` into a direct sum
`⨁ i, E i` in arbitrary universes (`ι : Type w₁`, `E : ι → Type w₂`) vanishes outside some finite
subset `s : Finset ι`. -/
theorem IsDuallySlender.exists_finset_of_directSum
    {R : Type u} {M : Type v} {ι : Type w₁} {E : ι → Type w₂}
    [Semiring R] [AddCommMonoid M] [Module R M]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
    [IsDuallySlender R M] (f : M →ₗ[R] ⨁ i, E i) :
    ∃ s : Finset ι, ∀ x i, i ∉ s → f x i = 0 := by
  classical
  let S : Set ι := ⋃ x : M, ((f x).support : Set ι)
  have hSsmall : Small.{v} S := inferInstance
  let eι : S ≃ Shrink.{v} S := equivShrink S
  let F (i : ι) : Submodule R (E i) := LinearMap.range ((DirectSum.component R ι E i).comp f)
  have hFsmall : ∀ i, Small.{v} (F i) := fun i ↦
    small_of_surjective (f := fun x : M ↦ (⟨f x i, ⟨x, rfl⟩⟩ : F i))
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let E' : Shrink.{v} S → Type v := fun j ↦ Shrink.{v} (F (eι.symm j).val)
  let g₁ : M →ₗ[R] TauCeti.DirectSum.piSubmodule F :=
    f.codRestrict (TauCeti.DirectSum.piSubmodule F) fun x ↦
      (TauCeti.DirectSum.mem_piSubmodule_iff F (f x)).mpr fun i ↦ ⟨x, rfl⟩
  let g₂ : (⨁ i, F i) →ₗ[R] ⨁ j : Shrink.{v} S, E' j :=
    (DFinsupp.mapRange.linearEquiv
      fun j ↦ (Shrink.linearEquiv R (F (eι.symm j).val)).symm).toLinearMap.comp
      ((DirectSum.lequivCongrLeft R eι).toLinearMap.comp
        (DFinsupp.subtypeDomainLinearMap R (fun i ↦ F i) (· ∈ S)))
  let g : M →ₗ[R] ⨁ j : Shrink.{v} S, E' j :=
    g₂.comp ((TauCeti.DirectSum.piSubmoduleEquiv F).symm.toLinearMap.comp g₁)
  obtain ⟨s', hs'⟩ := IsDuallySlender.exists_finset_eq_zero E' g
  refine ⟨s'.image (fun j ↦ (eι.symm j).val), fun x i hi ↦ ?_⟩
  by_cases hiS : i ∈ S
  · let j : Shrink.{v} S := eι ⟨i, hiS⟩
    have hj : j ∉ s' := fun hjs' ↦ hi (Finset.mem_image.mpr ⟨j, hjs', by
      have hsym : eι.symm j = ⟨i, hiS⟩ := eι.symm_apply_apply ⟨i, hiS⟩
      exact congrArg Subtype.val hsym⟩)
    have hgx := hs' x j hj
    have hval : (Shrink.linearEquiv R (F (eι.symm j).val)).symm
        ((TauCeti.DirectSum.piSubmoduleEquiv F).symm (g₁ x) (eι.symm j).val) = 0 := by
      dsimp only [g, g₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hgx
      rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply,
        DirectSum.lequivCongrLeft_apply, DFinsupp.subtypeDomainLinearMap_apply,
        DFinsupp.subtypeDomain_apply] at hgx
      exact hgx
    have hsub : ((TauCeti.DirectSum.piSubmoduleEquiv F).symm (g₁ x) (eι.symm j).val :
        E (eι.symm j).val) = 0 :=
      congrArg Subtype.val ((map_eq_zero_iff _ (Shrink.linearEquiv R _).symm.injective).mp hval)
    rw [TauCeti.DirectSum.piSubmoduleEquiv_symm_apply] at hsub
    have hsym : (eι.symm j).val = i := congrArg Subtype.val (eι.symm_apply_apply ⟨i, hiS⟩)
    change f x (eι.symm j).val = 0 at hsub
    rwa [hsym] at hsub
  · have hnsupp : i ∉ (f x).support := fun hmem ↦
      hiS (Set.mem_iUnion.mpr ⟨x, hmem⟩)
    exact DFinsupp.notMem_support_iff.mp hnsupp

end Def

/-! ### 2. Chain and direct-sum characterizations -/

section Chain

universe u v in
/-- A dually slender module `M` over a ring `R` admits no monotone sequence `A : ℕ → Submodule R M`
of proper submodules (`∀ n, A n ≠ ⊤`) whose supremum is `⊤`. -/
theorem IsDuallySlender.not_monotone_iSup_eq_top
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] [IsDuallySlender R M] :
    ¬ ∃ A : ℕ → Submodule R M, Monotone A ∧ (∀ n, A n ≠ ⊤) ∧ ⨆ n, A n = ⊤ := by
  classical
  rintro ⟨A, hmono, hne, htop⟩
  have hmem : ∀ x : M, ∃ k : ℕ, x ∈ A k := fun x ↦
    (Submodule.mem_iSup_of_directed A hmono.directed_le).mp (htop ▸ Submodule.mem_top)
  let N (x : M) : ℕ := (hmem x).choose
  have hN (x : M) : x ∈ A (N x) := (hmem x).choose_spec
  have hle (x : M) {n : ℕ} (hn : N x ≤ n) : (A n).mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hmono hn (hN x))
  let fFun (x : M) : ⨁ n : ℕ, (M ⧸ A n) :=
    DFinsupp.mk (Finset.range (N x)) fun n ↦ (A n.val).mkQ x
  have hfFun (x : M) (n : ℕ) : fFun x n = (A n).mkQ x := by
    by_cases hn : n ∈ Finset.range (N x)
    · exact DFinsupp.mk_of_mem hn
    · rw [DFinsupp.mk_of_notMem hn]
      exact (hle x (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))).symm
  let f : M →ₗ[R] ⨁ n : ℕ, (M ⧸ A n) :=
    { toFun := fFun
      map_add' := fun x y ↦ DFinsupp.ext fun n ↦ by simp [hfFun]
      map_smul' := fun r x ↦ DFinsupp.ext fun n ↦ by
        simp [hfFun, DirectSum.smul_apply] }
  obtain ⟨s, hs⟩ := IsDuallySlender.exists_finset_of_directSum f
  let k : ℕ := s.sup id + 1
  have hk : k ∉ s := fun hks ↦ by
    have hle_sup : k ≤ s.sup id := Finset.le_sup (f := id) hks
    omega
  refine hne k (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
  have hfxk : (A k).mkQ x = 0 := by
    simpa [f, hfFun] using hs x k hk
  exact (Submodule.Quotient.mk_eq_zero _).mp hfxk

universe u v in
/-- A dually slender module `M` over a ring `R` admits no strictly increasing sequence
`A : ℕ → Submodule R M` whose supremum is `⊤`. -/
theorem IsDuallySlender.not_strictMono_iSup_eq_top
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] [IsDuallySlender R M] :
    ¬ ∃ A : ℕ → Submodule R M, StrictMono A ∧ ⨆ n, A n = ⊤ := by
  rintro ⟨A, hstrict, htop⟩
  refine IsDuallySlender.not_monotone_iSup_eq_top ⟨A, hstrict.monotone, fun n hne ↦ ?_, htop⟩
  have hlt : A n < A (n + 1) := hstrict (Nat.lt_succ_self n)
  rw [hne] at hlt
  exact not_top_lt hlt

universe u v in
/-- An `R`-module `M` over a semiring `R` is dually slender if it admits no strictly increasing
sequence `A : ℕ → Submodule R M` with `⨆ n, A n = ⊤`. -/
theorem IsDuallySlender.of_not_strictMono_iSup_eq_top
    {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
    (h : ¬ ∃ A : ℕ → Submodule R M, StrictMono A ∧ ⨆ n, A n = ⊤) :
    IsDuallySlender R M := by
  classical
  refine ⟨fun {ι} E _ _ f ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  let choosePair (s : Finset ι) : ι × M :=
    ((hnot s).choose_spec.choose, (hnot s).choose)
  have hchoose_notMem (s : Finset ι) : (choosePair s).1 ∉ s :=
    (hnot s).choose_spec.choose_spec.1
  have hchoose_ne (s : Finset ι) : f (choosePair s).2 (choosePair s).1 ≠ 0 :=
    (hnot s).choose_spec.choose_spec.2
  let F : ℕ → Finset ι :=
    Nat.rec ∅ fun _ s ↦ insert (choosePair s).1 (s ∪ (f (choosePair s).2).support)
  let j (n : ℕ) : ι := (choosePair (F n)).1
  let x (n : ℕ) : M := (choosePair (F n)).2
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n ↦
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hj_notMem (n : ℕ) : j n ∉ F n := hchoose_notMem (F n)
  have hj_mem_succ (n : ℕ) : j n ∈ F (n + 1) := Finset.mem_insert_self _ _
  have hsupp_succ (n : ℕ) : (f (x n)).support ⊆ F (n + 1) :=
    Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hj_inj : Function.Injective j := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso
      have hmem : j m ∈ F n := hFmono hlt (hj_mem_succ m)
      exact hj_notMem n (hmn ▸ hmem)
    · rfl
    · exfalso
      have hmem : j n ∈ F m := hFmono hgt (hj_mem_succ n)
      exact hj_notMem m (hmn.symm ▸ hmem)
  have hfx_zero {m k : ℕ} (hmk : m < k) : f (x m) (j k) = 0 := by
    have hk_notMem : j k ∉ (f (x m)).support := fun hmem ↦
      hj_notMem k (hFmono hmk (hsupp_succ m hmem))
    exact DFinsupp.notMem_support_iff.mp hk_notMem
  let A (n : ℕ) : Submodule R M :=
    { carrier := {m : M | ∀ k ≥ n, f m (j k) = 0}
      zero_mem' := fun k _ ↦ by simp
      add_mem' := fun {a b} ha hb k hk ↦ by simp [ha k hk, hb k hk]
      smul_mem' := fun r {a} ha k hk ↦ by
        rw [map_smul, DirectSum.smul_apply, ha k hk, smul_zero] }
  have hAstrict : StrictMono A := by
    refine strictMono_nat_of_lt_succ fun n ↦ lt_of_le_not_ge (fun m hm k hk ↦ ?_) ?_
    · exact hm k (Nat.le_trans (Nat.le_succ n) hk)
    · intro hge
      have hxn_succ : x n ∈ A (n + 1) := fun k hk ↦ hfx_zero hk
      have hxn_n : x n ∈ A n := hge hxn_succ
      exact hchoose_ne (F n) (hxn_n n le_rfl)
  have hAtop : ⨆ n, A n = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun m ↦ ?_
    let idx (i : ι) : ℕ := if hi : ∃ k : ℕ, j k = i then hi.choose + 1 else 0
    let N : ℕ := (f m).support.sup idx
    refine Submodule.mem_iSup_of_mem N fun k hk ↦ ?_
    by_contra hne
    have hsup : idx (j k) ≤ N := Finset.le_sup (f := idx) (DFinsupp.mem_support_iff.mpr hne)
    have hex : ∃ k' : ℕ, j k' = j k := ⟨k, rfl⟩
    have hchoose_eq : hex.choose = k := hj_inj hex.choose_spec
    have hidx : idx (j k) = k + 1 := by simp [idx, hex, hchoose_eq]
    omega
  exact h ⟨A, hAstrict, hAtop⟩

universe u v in
/-- A module `M` over a ring `R` is dually slender if and only if it admits no strictly increasing
sequence `A : ℕ → Submodule R M` with `⨆ n, A n = ⊤`. -/
theorem isDuallySlender_iff_not_strictMono_iSup_eq_top
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] :
    IsDuallySlender R M ↔ ¬ ∃ A : ℕ → Submodule R M, StrictMono A ∧ ⨆ n, A n = ⊤ :=
  ⟨fun _ ↦ IsDuallySlender.not_strictMono_iSup_eq_top,
    IsDuallySlender.of_not_strictMono_iSup_eq_top⟩

universe u v w₁ w₂ in
/-- Every `R`-linear map `f : M →ₗ[R] ⨁ i, E i` out of a dually slender `R`-module has image
contained in the finite supremum of `DirectSum.summand R E i` over a finite set `s : Finset ι`. -/
theorem IsDuallySlender.range_le_biSup_summand
    {R : Type u} {M : Type v} {ι : Type w₁} {E : ι → Type w₂}
    [Semiring R] [AddCommMonoid M] [Module R M]
    [DecidableEq ι] [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
    [IsDuallySlender R M] (f : M →ₗ[R] ⨁ i, E i) :
    ∃ s : Finset ι, LinearMap.range f ≤ ⨆ i ∈ s, DirectSum.summand R E i := by
  classical
  obtain ⟨s, hs⟩ := IsDuallySlender.exists_finset_of_directSum f
  refine ⟨s, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← DirectSum.sum_support_of (f x)]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have his : i ∈ s := by
    by_contra hins
    exact DFinsupp.mem_support_iff.mp hi (hs x i hins)
  exact Submodule.mem_iSup_of_mem i
    (Submodule.mem_iSup_of_mem his (DirectSum.of_mem_summand i (f x i)))

universe u v w in
/-- If a submodule `A : Submodule R M` over a ring `R` is dually slender and contained in the
supremum `⨆ i, C i` of an independent family `C : ι → Submodule R M`, then `A` is already contained
in the supremum over a finite subset `s : Finset ι`. -/
theorem IsDuallySlender.le_biSup_of_iSupIndep
    {R : Type u} {M : Type v} {ι : Type w}
    [Ring R] [AddCommGroup M] [Module R M]
    {A : Submodule R M} [IsDuallySlender R A]
    {C : ι → Submodule R M} (hC : iSupIndep C) (hAC : A ≤ ⨆ i, C i) :
    ∃ s : Finset ι, A ≤ ⨆ i ∈ s, C i := by
  classical
  let φ : (⨁ i, C i) →ₗ[R] M := DFinsupp.lsum ℕ fun i ↦ (C i).subtype
  have hrange : LinearMap.range φ = ⨆ i, C i := (Submodule.iSup_eq_range_dfinsupp_lsum C).symm
  have hmem : ∀ a : A, A.subtype a ∈ LinearMap.range φ := fun a ↦
    hrange.symm ▸ hAC a.property
  let g : A →ₗ[R] ⨁ i, C i :=
    A.subtype.codLift φ hC.dfinsupp_lsum_injective hmem
  obtain ⟨s, hs⟩ := IsDuallySlender.exists_finset_of_directSum g
  refine ⟨s, fun x hx ↦ ?_⟩
  let a : A := ⟨x, hx⟩
  have hxa : x = φ (g a) := by
    have hcomp := LinearMap.congr_fun (A.subtype.comp_codLift φ hC.dfinsupp_lsum_injective hmem) a
    exact hcomp.symm
  have hsum : φ (g a) = ∑ i ∈ (g a).support, ((g a i : C i) : M) := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype]
  rw [hxa, hsum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have his : i ∈ s := by
    by_contra hins
    exact DFinsupp.mem_support_iff.mp hi (hs a i hins)
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem his (g a i).property)

end Chain

/-! ### 3. Finite-generation sufficiency, closure, and countable rigidity -/

section Closure

universe u v w₁ w₂ in
/-- Every `R`-linear map from a finitely generated `R`-module `M : Type v` into a direct sum
`⨁ i, E i` in arbitrary universes (`ι : Type w₁`, `E : ι → Type w₂`) vanishes outside a finite
subset `s : Finset ι`. -/
theorem exists_finset_eq_zero_of_fg
    {R : Type u} {M : Type v} {ι : Type w₁} {E : ι → Type w₂}
    [Semiring R] [AddCommMonoid M] [Module R M]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
    (hfg : (⊤ : Submodule R M).FG) (f : M →ₗ[R] ⨁ i, E i) :
    ∃ s : Finset ι, ∀ x i, i ∉ s → f x i = 0 := by
  classical
  obtain ⟨t, ht⟩ := hfg
  refine ⟨t.biUnion fun m ↦ (f m).support, fun x i hi ↦ ?_⟩
  have hzero : (DirectSum.component R ι E i).comp f = 0 := by
    refine LinearMap.ext_on ht fun m hm ↦ ?_
    have him : i ∉ (f m).support := fun him' ↦ hi (Finset.mem_biUnion.mpr ⟨m, hm, him'⟩)
    exact DFinsupp.notMem_support_iff.mp him
  exact LinearMap.congr_fun hzero x

universe u v in
/-- Every finitely generated `R`-module is dually slender. -/
instance Finite.isDuallySlender
    {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M] :
    IsDuallySlender R M :=
  ⟨fun _ _ _ f ↦ exists_finset_eq_zero_of_fg Module.Finite.fg_top f⟩

universe u v in
/-- A dually slender module over a ring `R` spanned by a countable set is finitely generated. -/
theorem IsDuallySlender.fg_of_countable_span
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] [IsDuallySlender R M]
    {S : Set M} (hS : S.Countable) (hspan : Submodule.span R S = ⊤) :
    (⊤ : Submodule R M).FG := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [← hspan, Submodule.span_empty]
    exact Submodule.fg_bot
  · obtain ⟨g, rfl⟩ := hS.exists_eq_range hne
    let A (n : ℕ) : Submodule R M := Submodule.span R ((Finset.range n).image g : Set M)
    have hmono : Monotone A := monotone_nat_of_le_succ fun n ↦
      Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image
        (Finset.range_mono (Nat.le_succ n))))
    have htop : ⨆ n, A n = ⊤ := by
      refine top_le_iff.mp (hspan ▸ Submodule.span_le.mpr ?_)
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem (k + 1)
        (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self k)))))
    have hex : ∃ n : ℕ, A n = ⊤ := by
      by_contra hne_all
      push Not at hne_all
      exact IsDuallySlender.not_monotone_iSup_eq_top ⟨A, hmono, hne_all, htop⟩
    obtain ⟨n, hn⟩ := hex
    rw [← hn]
    exact Submodule.fg_span (Finset.finite_toSet _)

universe u v in
/-- A dually slender module over a ring `R` spanned by a countable set is `Module.Finite`. -/
theorem IsDuallySlender.finite_of_countable_span
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] [IsDuallySlender R M]
    {S : Set M} (hS : S.Countable) (hspan : Submodule.span R S = ⊤) :
    Module.Finite R M :=
  ⟨fg_of_countable_span hS hspan⟩

universe u u' v w in
/-- Any semilinear surjective image of a dually slender module is dually slender. -/
theorem IsDuallySlender.of_surjective_of_ring
    {R : Type u} {S : Type u'} {M : Type v} {N : Type w}
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S}
    (p : M →ₛₗ[σ] N) (hp : Function.Surjective p) [IsDuallySlender R M] :
    IsDuallySlender S N := by
  refine ⟨fun E _ _ f ↦ ?_⟩
  let modR : ∀ i, Module R (E i) := fun i ↦ Module.compHom (E i) σ
  let g : M →ₗ[R] ⨁ i, E i :=
    { toFun := fun x ↦ f (p x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        rw [map_smulₛₗ, map_smul, RingHom.id_apply]
        ext i
        rfl }
  obtain ⟨s, hs⟩ := IsDuallySlender.exists_finset_of_directSum g
  refine ⟨s, fun y i hi ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hp y
  exact hs x i hi

universe u v w in
/-- Any `R`-linear surjective image of a dually slender `R`-module is dually slender. -/
theorem IsDuallySlender.of_surjective
    {R : Type u} {M : Type v} {N : Type w}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (p : M →ₗ[R] N) (hp : Function.Surjective p) [IsDuallySlender R M] :
    IsDuallySlender R N :=
  of_surjective_of_ring p hp

universe u u' v w in
/-- Being dually slender is preserved under semilinear equivalences over ring isomorphisms. -/
theorem IsDuallySlender.congr_of_ring
    {R : Type u} {S : Type u'} {M : Type v} {N : Type w}
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : M ≃ₛₗ[σ] N) :
    IsDuallySlender R M ↔ IsDuallySlender S N :=
  ⟨fun _ ↦ of_surjective_of_ring e.toLinearMap e.surjective,
    fun _ ↦ of_surjective_of_ring e.symm.toLinearMap e.symm.surjective⟩

universe u v w in
/-- Being dually slender is invariant under `R`-linear equivalences. -/
theorem IsDuallySlender.congr
    {R : Type u} {M : Type v} {N : Type w}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsDuallySlender R M ↔ IsDuallySlender R N :=
  congr_of_ring e

universe u v w in
/-- The binary product of two dually slender `R`-modules is dually slender. -/
instance IsDuallySlender.prod
    {R : Type u} {M : Type v} {N : Type w}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [IsDuallySlender R M] [IsDuallySlender R N] :
    IsDuallySlender R (M × N) := by
  classical
  refine ⟨fun E _ _ f ↦ ?_⟩
  obtain ⟨s₁, hs₁⟩ := IsDuallySlender.exists_finset_of_directSum (f.comp (LinearMap.inl R M N))
  obtain ⟨s₂, hs₂⟩ := IsDuallySlender.exists_finset_of_directSum (f.comp (LinearMap.inr R M N))
  refine ⟨s₁ ∪ s₂, fun p i hi ↦ ?_⟩
  have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
  rw [hp, map_add, DirectSum.add_apply]
  have h₁ : f (p.1, 0) i = 0 := hs₁ p.1 i (fun h ↦ hi (Finset.mem_union_left _ h))
  have h₂ : f (0, p.2) i = 0 := hs₂ p.2 i (fun h ↦ hi (Finset.mem_union_right _ h))
  rw [h₁, h₂, add_zero]

universe u w₁ w₂ in
/-- Any finite product of dually slender `R`-modules is dually slender. -/
instance IsDuallySlender.pi
    {R : Type u} {ι' : Type w₁} {F : ι' → Type w₂}
    [Semiring R] [Finite ι'] [∀ j, AddCommMonoid (F j)] [∀ j, Module R (F j)]
    [∀ j, IsDuallySlender R (F j)] :
    IsDuallySlender R (∀ j, F j) := by
  classical
  have hfin : Fintype ι' := Fintype.ofFinite ι'
  refine ⟨fun E _ _ f ↦ ?_⟩
  have hcoord : ∀ j : ι', ∃ s : Finset _, ∀ (y : F j) i, i ∉ s → f (Pi.single j y) i = 0 :=
    fun j ↦ IsDuallySlender.exists_finset_of_directSum (f.comp (LinearMap.single R F j))
  choose s hs using hcoord
  refine ⟨Finset.univ.biUnion s, fun x i hi ↦ ?_⟩
  have hx : x = ∑ j : ι', Pi.single j (x j) := (LinearMap.sum_single_apply F x).symm
  rw [hx, map_sum, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact hs j (x j) i fun h ↦ hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)

end Closure

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Positive nontrivial witness: `ℤ` is dually slender as a `ℤ`-module. -/
theorem isDuallySlender_int : IsDuallySlender ℤ ℤ :=
  inferInstance

/-- Negative nontrivial witness: `ℚ` is not dually slender as a `ℤ`-module. -/
theorem not_isDuallySlender_int_rat : ¬ IsDuallySlender ℤ ℚ := by
  intro hds
  let A (n : ℕ) : Submodule ℤ ℚ := Submodule.span ℤ {(1 : ℚ) / (n.factorial : ℚ)}
  have hmono : Monotone A := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have hmem : ((n + 1 : ℤ) • ((1 : ℚ) / ((n + 1).factorial : ℚ))) ∈ A (n + 1) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsucc : (n + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero n
    have heq : ((n + 1 : ℤ) • ((1 : ℚ) / ((n + 1).factorial : ℚ))) =
        (1 : ℚ) / (n.factorial : ℚ) := by
      rw [zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rwa [heq] at hmem
  have hne : ∀ n : ℕ, A n ≠ ⊤ := by
    intro n htop
    have hhalf : (1 : ℚ) / (2 * (n.factorial : ℚ)) ∈ A n := htop ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hhalf
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : (2 * k : ℤ) = (1 : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      rw [zsmul_eq_mul] at hk
      have hk' : (k : ℚ) * (1 / (n.factorial : ℚ)) * (2 * (n.factorial : ℚ)) =
          (1 / (2 * (n.factorial : ℚ))) * (2 * (n.factorial : ℚ)) :=
        congrArg (· * (2 * (n.factorial : ℚ))) hk
      have hmul : (k : ℚ) * (1 / (n.factorial : ℚ)) * (2 * (n.factorial : ℚ)) = 2 * (k : ℚ) := by
        field_simp
      have hrhs : (1 / (2 * (n.factorial : ℚ))) * (2 * (n.factorial : ℚ)) = 1 := by
        field_simp
      rw [hmul, hrhs] at hk'
      simpa using hk'
    omega
  have htop : ⨆ n, A n = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun q ↦ ?_
    obtain ⟨m, hm⟩ := Nat.dvd_factorial q.pos le_rfl
    refine Submodule.mem_iSup_of_mem q.den ?_
    have hq : q = ((q.num * (m : ℤ)) • ((1 : ℚ) / (q.den.factorial : ℚ))) := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hfac_ne : q.den.factorial ≠ 0 := Nat.factorial_ne_zero q.den
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun hm0 ↦ by
        rw [hm0, mul_zero] at hm
        exact hfac_ne hm
      conv_lhs => rw [← Rat.num_div_den q]
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      field_simp
    have hmem : ((q.num * (m : ℤ)) • ((1 : ℚ) / (q.den.factorial : ℚ))) ∈ A q.den :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rwa [← hq] at hmem
  exact IsDuallySlender.not_monotone_iSup_eq_top ⟨A, hmono, hne, htop⟩

universe u in
/-- Negative nontrivial witness: for any nontrivial semiring `R`, the countable direct sum
`⨁ _ : ℕ, R` is not dually slender over `R`. -/
theorem not_isDuallySlender_directSum_nat (R : Type u) [Semiring R] [Nontrivial R] :
    ¬ IsDuallySlender R (⨁ _ : ℕ, R) := by
  intro hds
  obtain ⟨s, hs⟩ := IsDuallySlender.exists_finset_of_directSum
    (LinearMap.id : (⨁ _ : ℕ, R) →ₗ[R] ⨁ _ : ℕ, R)
  let N : ℕ := s.sup id + 1
  have hN : N ∉ s := fun hNs ↦ by
    have hle : N ≤ s.sup id := Finset.le_sup (f := id) hNs
    omega
  have h0 : (DirectSum.lof R ℕ (fun _ ↦ R) N (1 : R)) N = 0 := hs _ N hN
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_same] at h0
  exact one_ne_zero h0

end Witnesses

end Module

end PaperLib

