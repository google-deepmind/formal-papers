/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.TemperleyLieb.Basic
public import PaperLib.Algebra.TemperleyLieb.CellModule
public import PaperLib.Algebra.TemperleyLieb.CornerIdempotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Combinatorics.PlanarMatching.Counting
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Multiplicity
import TauCeti.RingTheory.Semisimple.SimpleArtinian
import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks

/-!
# Semisimplicity, Wedderburn–Artin Splitting, and Corner Localization of Temperley–Lieb Algebras

This module establishes the Wedderburn–Artin splitting into matrix algebras over cell modules,
exact Catalan dimension, semisimplicity, boundary corner algebra isomorphisms, and
multiplicity-preserving corner localization for the Temperley–Lieb algebra
`TauCeti.TemperleyLieb K δ n` over a field `K` whenever the quantum integers `[1]_δ, …, [n]_δ`
are nonzero.

## Main declarations

* `TemperleyLiebRep.AdmissibleDefects`, `TemperleyLiebRep.isSimpleModule_cellModule`,
  `TemperleyLiebRep.finrank_end_cellModule_eq_one`,
  `TemperleyLiebRep.eq_of_nonempty_linearEquiv_cellModule`, `TemperleyLiebRep.wedderburnHom`,
  `TemperleyLiebRep.wedderburnHom_surjective`, `TemperleyLiebRep.wedderburnEquiv`,
  `TemperleyLiebRep.finrank_temperleyLieb_eq_catalan`,
  `TemperleyLiebRep.isSemisimpleRing_temperleyLieb`: simplicity and Schur's lemma for cell modules,
  Wedderburn–Artin isomorphism, exact Catalan dimension, and semisimplicity.
* `TemperleyLiebRep.cornerEquivLast`, `TemperleyLiebRep.cornerEquivZero`: boundary corner algebra
  isomorphisms `TemperleyLieb K δ m ≃ₐ[K] e * TemperleyLieb K δ (m + 2) * e`.
* `TemperleyLiebRep.localizedLastSubmodule`, `TemperleyLiebRep.LocalizedLast`,
  `TemperleyLiebRep.localizedLastMap`, `TemperleyLiebRep.localizedLastCellModuleEquiv`,
  `TemperleyLiebRep.finrank_eq_sum_finrank_hom_cellModule_mul`,
  `TemperleyLiebRep.homCellModuleEquivLocalizedLast`,
  `TemperleyLiebRep.finrank_hom_cellModule_eq_localizedLast`: abstract corner localization functor,
  total module dimension decomposition, and multiplicity stability.

## References

* Jarmo Hietarinta, Paul Martin, Eric C. Rowell, *Solutions to the constant Yang-Baxter
  equation: additive charge conservation in three dimensions*, arXiv:2310.03816 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace TemperleyLiebRep

open Equiv Finset Matrix Module TauCeti TauCeti.TemperleyLieb

universe u

/-! ### 1. Simplicity of cell modules, Schur's lemma, and Wedderburn–Artin splitting -/

section Wedderburn

/-- Admissible defect counts `k` for `n` strands: `k ≤ n` and `n - k` is even. -/
abbrev AdmissibleDefects (n : ℕ) : Type := {k : ℕ // k ≤ n ∧ Even (n - k)}

/-- Canonical bijection between `AdmissibleDefects n` and `{k : Fin (n + 1) // Even (n - k.1)}`. -/
def admissibleDefectsEquivFin (n : ℕ) :
    AdmissibleDefects n ≃ {k : Fin (n + 1) // Even (n - k.val)} where
  toFun k := ⟨⟨k.val, Nat.lt_succ_of_le k.property.1⟩, k.property.2⟩
  invFun k := ⟨k.val.val, Nat.le_of_lt_succ k.val.isLt, k.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- `Fintype` instance for `AdmissibleDefects n` scoped to `TemperleyLiebRep`. -/
scoped instance instFintypeAdmissibleDefects (n : ℕ) : Fintype (AdmissibleDefects n) :=
  Fintype.ofEquiv _ (admissibleDefectsEquivFin n).symm

open scoped TemperleyLiebRep

/-- Rewriting a sum over `AdmissibleDefects n` as a sum over `Finset.range (n + 1)` when odd-parity
terms vanish. -/
theorem sum_admissibleDefects_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (hf : ∀ k ≤ n, ¬ Even (n - k) → f k = 0) :
    (∑ k : AdmissibleDefects n, f k.val) = ∑ k ∈ Finset.range (n + 1), f k := by
  classical
  let g : Fin (n + 1) → M := fun k ↦ f k.val
  have h1 : (∑ k : AdmissibleDefects n, f k.val) =
      ∑ x : {k : Fin (n + 1) // Even (n - k.val)}, g x.val :=
    Fintype.sum_equiv (admissibleDefectsEquivFin n) (fun k ↦ f k.val)
      (fun x ↦ g x.val) (fun _ ↦ rfl)
  have h2 : (∑ x : {k : Fin (n + 1) // Even (n - k.val)}, g x.val) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ Even (n - k.val)), g k := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin (n + 1) ↦ Even (n - k.val))
      (fun _ ↦ by simp) g]
  rw [h1, h2, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact hf k.val (Nat.le_of_lt_succ k.isLt) hk

/-- The Wedderburn–Artin block homomorphism from `TemperleyLieb K δ n` into the product of matrix
algebras of all admissible cell modules. -/
def wedderburnHom (K : Type u) [Field K] (δ : K) (n : ℕ) :
    TemperleyLieb K δ n →ₐ[K]
      ∀ k : AdmissibleDefects n, Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K :=
  AlgHom.pi fun k ↦ cellRep K δ n k.val

/-- Unapplied characterization of `wedderburnHom`. -/
theorem wedderburnHom_def (K : Type u) [Field K] (δ : K) (n : ℕ) :
    wedderburnHom K δ n = AlgHom.pi fun k ↦ cellRep K δ n k.val := by
  rfl

@[simp]
theorem wedderburnHom_apply (K : Type u) [Field K] (δ : K) (n : ℕ)
    (x : TemperleyLieb K δ n) (k : AdmissibleDefects n) :
    wedderburnHom K δ n x k = cellRep K δ n k.val x := by
  rw [wedderburnHom_def, AlgHom.pi_apply]

private theorem surjective_of_injective_of_finrank_eq {K : Type u} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hinj : Function.Injective f)
    (hdim : Module.finrank K V = Module.finrank K W) : Function.Surjective f := by
  have htop : LinearMap.range f = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((LinearEquiv.ofInjective f hinj).finrank_eq.symm.trans hdim)
  intro w
  have hw : w ∈ LinearMap.range f := by rw [htop]; trivial
  exact hw

private theorem injective_of_surjective_of_finrank_eq {K : Type u} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hsurj : Function.Surjective f)
    (hdim : Module.finrank K V = Module.finrank K W) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  have hquot : Module.finrank K (V ⧸ LinearMap.ker f) = Module.finrank K W := by
    have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [(f.quotKerEquivRange).finrank_eq, hrange, finrank_top]
  rw [hquot] at hsum
  exact Submodule.finrank_eq_zero.mp (by omega)

private theorem isSimpleModule_of_forall {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Nontrivial M] (h : ∀ N : Submodule R M, N = ⊥ ∨ N = ⊤) : IsSimpleModule R M :=
  { toIsSimpleOrder := { eq_bot_or_eq_top := h } }

private theorem isSimpleModule_of_finrank_eq_one {K : Type u} [Field K] {A : Type*} [Ring A]
    [Algebra K A] {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] (h1 : Module.finrank K M = 1) : IsSimpleModule A M := by
  have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ h1
  refine isSimpleModule_of_forall fun N ↦ ?_
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have : Nontrivial (N.restrictScalars K) := ⟨⟨⟨v, hvN⟩, 0, Subtype.coe_ne_coe.mp hv0⟩⟩
    have : FiniteDimensional K M := Module.finite_of_finrank_pos (by omega)
    have hpos : 0 < Module.finrank K (N.restrictScalars K) := Module.finrank_pos
    have hle : Module.finrank K (N.restrictScalars K) ≤ Module.finrank K M :=
      Submodule.finrank_le _
    have htopK : N.restrictScalars K = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    rw [eq_top_iff]
    intro x _
    change x ∈ N.restrictScalars K
    rw [htopK]; trivial

private theorem finrank_end_eq_one_of_finrank_eq_one {K : Type u} [Field K] {A : Type*} [Ring A]
    [Algebra K A] {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] (h1 : Module.finrank K M = 1) :
    Module.finrank K (Module.End A M) = 1 := by
  have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ h1
  have : FiniteDimensional K M := Module.finite_of_finrank_pos (by omega)
  let res : Module.End A M →ₗ[K] Module.End K M :=
    { toFun := fun f ↦ f.restrictScalars K
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  have hres_inj : Function.Injective res :=
    fun _ _ h ↦ LinearMap.ext fun v ↦ LinearMap.congr_fun h v
  have : FiniteDimensional K (Module.End A M) := FiniteDimensional.of_injective res hres_inj
  have : Nontrivial (Module.End A M) :=
    ⟨⟨1, 0, fun h ↦ by obtain ⟨v, hv⟩ := exists_ne (0 : M); exact hv (LinearMap.congr_fun h v)⟩⟩
  have hpos : 0 < Module.finrank K (Module.End A M) := Module.finrank_pos
  have hle : Module.finrank K (Module.End A M) ≤ Module.finrank K (Module.End K M) :=
    LinearMap.finrank_le_finrank_of_injective hres_inj
  rw [Module.finrank_linearMap (R := K), h1, mul_one] at hle
  omega

private theorem pLast_smul_mem_lastPairedSubmodule (K : Type u) [Field K] (δ : K) {m k : ℕ}
    (v : CellModule K δ (m + 2) k) :
    pLast K δ m • v ∈ lastPairedSubmodule K δ m k := by
  rw [pLast_field, smul_assoc]
  exact Submodule.smul_mem _ _ (e_last_smul_mem_lastPairedSubmodule K δ v)

private theorem pLast_smul_lastPairedIncl {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0)
    {m k : ℕ} (w : CellModule K δ m k) :
    pLast K δ m • lastPairedIncl K δ m k w = lastPairedIncl K δ m k w := by
  have hw : w = ∑ D : HalfDiagram m k, w.toFun D • cellBasis K δ m k D :=
    CellModule.ext fun _ ↦ by simp [Pi.single_apply]
  conv_lhs => rw [hw, map_sum, Finset.smul_sum]
  conv_rhs => rw [hw, map_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [map_smul, smul_comm, lastPairedIncl_cellBasis, pLast_field, smul_assoc,
    e_last_smul_cellBasis_of_isLastPaired δ (lastPairedEquiv_symm_isLastPaired D),
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hδ, mul_one]

private theorem lastPairedIncl_strandInclTwo_smul (K : Type u) [Field K] (δ : K) {m k : ℕ}
    (x : TemperleyLieb K δ m) (w : CellModule K δ m k) :
    lastPairedIncl K δ m k (x • w) =
      strandInclTwo K δ m x • lastPairedIncl K δ m k w := by
  cases m with
  | zero =>
    have hx : x = algebraMap K (TemperleyLieb K δ 0) (aug x) := by
      have h := (algEquivOfLeOne (n := 0) δ (by omega)).symm_apply_apply x
      rw [algEquivOfLeOne_apply, algEquivOfLeOne_symm_apply] at h; exact h.symm
    conv_lhs => rw [hx, algebraMap_smul, map_smul]
    rw [strandInclTwo_zero, algebraMap_smul]
  | succ m' =>
    rw [strandInclTwo_succ]; exact lastPairedIncl_smul K δ x w

private theorem exists_pLast_smul_smul_ne_zero {K : Type u} [Field K] {δ : K} {m k : ℕ}
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), qInt K δ j ≠ 0) (hk : k < m + 2)
    {v : CellModule K δ (m + 2) k} (hv : v ≠ 0) :
    ∃ y : TemperleyLieb K δ (m + 2), pLast K δ m • (y • v) ≠ 0 := by
  have hδ2 : δ ≠ 0 := by simpa [qInt_two] using hδ 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  by_contra hall; push Not at hall
  have he_all : ∀ y : TemperleyLieb K δ (m + 2), e (n := m + 2) δ (Fin.last m) • (y • v) = 0 := by
    intro y; rw [← smul_pLast_eq_e_last hδ2.isUnit m, smul_assoc, hall y, smul_zero]
  let J : TwoSidedIdeal (TemperleyLieb K δ (m + 2)) :=
    TwoSidedIdeal.mk' {z | ∀ y : TemperleyLieb K δ (m + 2), (z * y) • v = 0}
      (by simp)
      (fun {a b} ha hb y ↦ by rw [add_mul, add_smul, ha y, hb y, add_zero])
      (fun {a} ha y ↦ by rw [neg_mul, neg_smul, ha y, neg_zero])
      (fun {a b} hb y ↦ by rw [mul_assoc, mul_smul, hb y, smul_zero])
      (fun {a b} ha y ↦ by rw [mul_assoc, ha (b * y)])
  have hspan : TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} ≤ J := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    change e (n := m + 2) δ (Fin.last m) ∈ J
    rw [TwoSidedIdeal.mem_mk']
    intro y; rw [mul_smul]; exact he_all y
  have hmemJ : 1 - jonesWenzl δ (m + 2) ∈ J :=
    hspan (sub_jonesWenzl_mem_twoSidedIdeal_e_last K δ m)
  rw [TwoSidedIdeal.mem_mk'] at hmemJ
  have h1 := hmemJ 1
  rw [mul_one, sub_smul, one_smul,
    jonesWenzl_smul_eq_zero (fun j hj ↦ (hδ j hj).isUnit) hk v, sub_zero] at h1
  exact hv h1

private theorem wedderburnHom_surjective_of_simple {K : Type u} [Field K] {δ : K} {n : ℕ}
    (hsimple : ∀ k : AdmissibleDefects n,
      IsSimpleModule (TemperleyLieb K δ n) (CellModule K δ n k.val))
    (hend : ∀ k : AdmissibleDefects n,
      Module.finrank K (Module.End (TemperleyLieb K δ n) (CellModule K δ n k.val)) = 1)
    (hnoniso : ∀ k₁ k₂ : AdmissibleDefects n,
      Nonempty (CellModule K δ n k₁.val ≃ₗ[TemperleyLieb K δ n] CellModule K δ n k₂.val) →
        k₁ = k₂) :
    Function.Surjective (wedderburnHom K δ n) := by
  classical
  let B := ∀ k : AdmissibleDefects n, Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K
  let S_all := ∀ k : AdmissibleDefects n, CellModule K δ n k.val
  let instModBCell (k : AdmissibleDefects n) : Module B (CellModule K δ n k.val) :=
    { smul := fun b v ↦ ⟨b k *ᵥ v.toFun⟩
      one_smul := fun v ↦ CellModule.ext fun D ↦ congrFun (Matrix.one_mulVec v.toFun) D
      mul_smul := fun b₁ b₂ v ↦
        CellModule.ext fun D ↦ congrFun (Matrix.mulVec_mulVec v.toFun (b₁ k) (b₂ k)).symm D
      smul_zero := fun b ↦ CellModule.ext fun D ↦ congrFun (Matrix.mulVec_zero (b k)) D
      smul_add := fun b v₁ v₂ ↦
        CellModule.ext fun D ↦ congrFun (Matrix.mulVec_add (b k) v₁.toFun v₂.toFun) D
      add_smul := fun b₁ b₂ v ↦
        CellModule.ext fun D ↦ congrFun (Matrix.add_mulVec (b₁ k) (b₂ k) v.toFun) D
      zero_smul := fun v ↦ CellModule.ext fun D ↦ congrFun (Matrix.zero_mulVec v.toFun) D }
  let instTowerBCell (k : AdmissibleDefects n) : IsScalarTower K B (CellModule K δ n k.val) :=
    { smul_assoc := fun c b v ↦
        CellModule.ext fun D ↦ congrFun (Matrix.smul_mulVec c (b k) v.toFun) D }
  let instModB : Module B S_all := Pi.module _ _ _
  let instTowerB : IsScalarTower K B S_all := Pi.isScalarTower
  let A : Subalgebra K B := (wedderburnHom K δ n).range
  let toA (x : TemperleyLieb K δ n) : A := (wedderburnHom K δ n).rangeRestrict x
  have hactA : ∀ (k : AdmissibleDefects n) (x : TemperleyLieb K δ n)
      (v : CellModule K δ n k.val), toA x • v = x • v := fun k x v ↦
    CellModule.ext fun D ↦ by
      have h1 : (toA x • v).toFun = (cellRep K δ n k.val x) *ᵥ v.toFun := by
        change ((toA x).val k) *ᵥ v.toFun = _
        have hx : (toA x).val = wedderburnHom K δ n x := rfl
        rw [hx, wedderburnHom_apply]
      rw [h1]; rfl
  have hsimpleA : ∀ k : AdmissibleDefects n, IsSimpleModule A (CellModule K δ n k.val) := by
    intro k
    have := hsimple k
    have : Nontrivial (CellModule K δ n k.val) :=
      IsSimpleModule.nontrivial (TemperleyLieb K δ n) (CellModule K δ n k.val)
    refine isSimpleModule_of_forall fun N ↦ ?_
    let N_tl : Submodule (TemperleyLieb K δ n) (CellModule K δ n k.val) :=
      { carrier := N, zero_mem' := N.zero_mem, add_mem' := N.add_mem
        smul_mem' := fun x {v} hv ↦ hactA k x v ▸ N.smul_mem (toA x) hv }
    rcases eq_bot_or_eq_top N_tl with hbot | htop
    · left; ext v
      have hv : v ∈ N_tl ↔ v ∈ (⊥ : Submodule (TemperleyLieb K δ n) (CellModule K δ n k.val)) := by
        rw [hbot]
      exact hv
    · right; ext v
      have hv : v ∈ N_tl ↔ v ∈ (⊤ : Submodule (TemperleyLieb K δ n) (CellModule K δ n k.val)) := by
        rw [htop]
      exact hv
  have hendA : ∀ k : AdmissibleDefects n,
      Module.finrank K (Module.End A (CellModule K δ n k.val)) = 1 := by
    intro k
    let eEnd : Module.End A (CellModule K δ n k.val) ≃ₗ[K]
        Module.End (TemperleyLieb K δ n) (CellModule K δ n k.val) :=
      { toFun := fun f ↦
          { toFun := f, map_add' := f.map_add
            map_smul' := fun x v ↦ by
              rw [RingHom.id_apply, ← hactA k x v, f.map_smul, hactA k x (f v)] }
        invFun := fun f ↦
          { toFun := f, map_add' := f.map_add
            map_smul' := fun a v ↦ by
              obtain ⟨x, hx⟩ := a.property
              have ha : a = toA x := Subtype.ext hx.symm
              rw [RingHom.id_apply, ha, hactA k x v, hactA k x (f v), f.map_smul] }
        left_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
        right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
    rw [eEnd.finrank_eq, hend k]
  have hnonisoA : ∀ k₁ k₂ : AdmissibleDefects n,
      Nonempty (CellModule K δ n k₁.val ≃ₗ[A] CellModule K δ n k₂.val) → k₁ = k₂ := by
    intro k₁ k₂ ⟨e⟩
    refine hnoniso k₁ k₂ ⟨{ e with
      map_smul' := fun x v ↦ by
        change e (x • v) = x • e v
        rw [← hactA k₁ x v, e.map_smul, hactA k₂ x (e v)] }⟩
  have : FaithfulSMul A S_all :=
    ⟨fun {a₁ a₂} h ↦ Subtype.ext <| funext fun k ↦ Matrix.ext fun D' D ↦ by
      have hk := congrArg (fun s : S_all ↦ (s k).toFun D')
        (h (Pi.single k (cellBasis K δ n k.val D)))
      have h1 : ((a₁ • (Pi.single k (cellBasis K δ n k.val D) : S_all)) k).toFun =
          a₁.val k *ᵥ Pi.single D 1 := by
        change (a₁.val k *ᵥ ((Pi.single k (cellBasis K δ n k.val D) : S_all) k).toFun) = _
        rw [Pi.single_eq_same, toFun_cellBasis]
      have h2 : ((a₂ • (Pi.single k (cellBasis K δ n k.val D) : S_all)) k).toFun =
          a₂.val k *ᵥ Pi.single D 1 := by
        change (a₂.val k *ᵥ ((Pi.single k (cellBasis K δ n k.val D) : S_all) k).toFun) = _
        rw [Pi.single_eq_same, toFun_cellBasis]
      rw [h1, h2, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hk
      exact hk⟩
  have : Module.Finite (Module.End A S_all) S_all :=
    Module.Finite.of_restrictScalars_finite K (Module.End A S_all) S_all
  have hbij := TauCeti.toModuleEnd_moduleEnd_bijective (R := A) (M := S_all)
  let eDC : A ≃ₗ[K] Module.End (Module.End A S_all) S_all :=
    LinearEquiv.ofBijective
      { toFun := Module.toModuleEnd (Module.End A S_all) S_all (S := A)
        map_add' := fun a b ↦ LinearMap.ext fun s ↦ add_smul a b s
        map_smul' := fun c a ↦ LinearMap.ext fun s ↦ by
          rw [RingHom.id_apply]; exact smul_assoc c a s }
      hbij
  have hsingleA : ∀ (k : AdmissibleDefects n) (a : A) (v : CellModule K δ n k.val),
      Pi.single k (a • v) = a • (Pi.single k v : S_all) := fun k a v ↦ by
    funext j; by_cases hj : j = k
    · subst hj; rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
  have hdiag : ∀ g : Module.End A S_all, ∃ c : AdmissibleDefects n → K,
      ∀ (s : S_all) (k : AdmissibleDefects n), g s k = c k • s k := by
    intro g
    have hblock : ∀ k : AdmissibleDefects n, ∃ ck : K,
        ∀ v : CellModule K δ n k.val, g (Pi.single k v) k = ck • v := by
      intro k
      let gk : Module.End A (CellModule K δ n k.val) :=
        { toFun := fun v ↦ g (Pi.single k v) k
          map_add' := fun v₁ v₂ ↦ by rw [Pi.single_add, map_add, Pi.add_apply]
          map_smul' := fun a v ↦ by rw [RingHom.id_apply, hsingleA, g.map_smul, Pi.smul_apply] }
      have hpos_hd : 0 < halfCount n k.val :=
        halfCount_pos k.property.1 (by obtain ⟨r, hr⟩ := k.property.2; exact ⟨r + k.val, by omega⟩)
      have : Nontrivial (CellModule K δ n k.val) :=
        Module.nontrivial_of_finrank_pos (by rw [finrank_cellModule]; exact hpos_hd)
      have hsurj_alg : Function.Surjective
          (Algebra.ofId K (Module.End A (CellModule K δ n k.val))).toLinearMap :=
        surjective_of_injective_of_finrank_eq _ (RingHom.injective _)
          (by rw [Module.finrank_self, hendA k])
      obtain ⟨ck, hck⟩ := hsurj_alg gk
      refine ⟨ck, fun v ↦ ?_⟩
      have hv := LinearMap.congr_fun hck.symm v
      change g (Pi.single k v) k = _ at hv
      simpa using hv
    choose c hc using hblock
    refine ⟨c, fun s k ↦ ?_⟩
    have hs : s = ∑ j : AdmissibleDefects n, Pi.single j (s j) := (Finset.univ_sum_single s).symm
    conv_lhs => rw [hs, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · exact hc k (s k)
    · intro j _ hjk
      let gjk : CellModule K δ n j.val →ₗ[A] CellModule K δ n k.val :=
        { toFun := fun v ↦ g (Pi.single j v) k
          map_add' := fun v₁ v₂ ↦ by rw [Pi.single_add, map_add, Pi.add_apply]
          map_smul' := fun a v ↦ by rw [RingHom.id_apply, hsingleA, g.map_smul, Pi.smul_apply] }
      have := hsimpleA j; have := hsimpleA k
      have hemp : IsEmpty (CellModule K δ n j.val ≃ₗ[A] CellModule K δ n k.val) :=
        ⟨fun e ↦ hjk (hnonisoA j k ⟨e⟩)⟩
      exact congrArg (fun f : CellModule K δ n j.val →ₗ[A] CellModule K δ n k.val ↦ f (s j))
        (TauCeti.hom_eq_zero_of_isEmpty_linearEquiv hemp gjk)
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  let blockEnd : (∀ k : AdmissibleDefects n, Module.End K (CellModule K δ n k.val)) →ₗ[K]
      Module.End (Module.End A S_all) S_all :=
    { toFun := fun φ ↦
        { toFun := fun s k ↦ φ k (s k)
          map_add' := fun _ _ ↦ funext fun k ↦ map_add (φ k) _ _
          map_smul' := fun g s ↦ funext fun k ↦ by
            obtain ⟨c, hc⟩ := hdiag g
            simp only [RingHom.id_apply, Module.End.smul_def, hc, map_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl }
  have hblock_inj : Function.Injective blockEnd := by
    intro φ₁ φ₂ h; funext k; refine LinearMap.ext fun v ↦ ?_
    simpa [blockEnd] using congrArg (fun f : Module.End (Module.End A S_all) S_all ↦
      f (Pi.single k v) k) h
  have hle1 : Module.finrank K B ≤ Module.finrank K (Module.End (Module.End A S_all) S_all) := by
    have hB : Module.finrank K B =
        Module.finrank K (∀ k : AdmissibleDefects n, Module.End K (CellModule K δ n k.val)) := by
      simp only [B, Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun k _ ↦
        (LinearMap.toMatrix (cellBasis K δ n k.val) (cellBasis K δ n k.val)).finrank_eq.symm
    rw [hB]; exact LinearMap.finrank_le_finrank_of_injective hblock_inj
  have hle2 : Module.finrank K (Module.End (Module.End A S_all) S_all) ≤ Module.finrank K B := by
    rw [← eDC.finrank_eq]; exact Submodule.finrank_le A.toSubmodule
  have hfinA : Module.finrank K A.toSubmodule = Module.finrank K B := by
    have hA_eq : Module.finrank K A.toSubmodule = Module.finrank K A := rfl
    rw [hA_eq, eDC.finrank_eq]; exact le_antisymm hle2 hle1
  have htop : A.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hfinA
  intro b
  have hb : b ∈ A := by change b ∈ A.toSubmodule; rw [htop]; trivial
  exact hb

private theorem wedderburn_induction :
    ∀ (n : ℕ) {K : Type u} [Field K] {δ : K},
      (∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) →
      (∀ k : AdmissibleDefects n,
        IsSimpleModule (TemperleyLieb K δ n) (CellModule K δ n k.val) ∧
        Module.finrank K (Module.End (TemperleyLieb K δ n) (CellModule K δ n k.val)) = 1) ∧
      (∀ k₁ k₂ : AdmissibleDefects n,
        Nonempty (CellModule K δ n k₁.val ≃ₗ[TemperleyLieb K δ n] CellModule K δ n k₂.val) →
          k₁ = k₂) ∧
      Function.Surjective (wedderburnHom K δ n)
  | 0, K, _, δ, _ => by
    have h0 : ∀ k : AdmissibleDefects 0, k.val = 0 := fun k ↦ Nat.eq_zero_of_le_zero k.property.1
    have hsimp : ∀ k : AdmissibleDefects 0,
        IsSimpleModule (TemperleyLieb K δ 0) (CellModule K δ 0 k.val) ∧
        Module.finrank K
          (Module.End (TemperleyLieb K δ 0) (CellModule K δ 0 k.val)) = 1 := fun k ↦ by
      have hdim : Module.finrank K (CellModule K δ 0 k.val) = 1 := by
        rw [h0 k, finrank_cellModule, halfCount_zero_zero]
      exact ⟨isSimpleModule_of_finrank_eq_one hdim, finrank_end_eq_one_of_finrank_eq_one hdim⟩
    have hni : ∀ k₁ k₂ : AdmissibleDefects 0,
        Nonempty (CellModule K δ 0 k₁.val ≃ₗ[TemperleyLieb K δ 0] CellModule K δ 0 k₂.val) →
          k₁ = k₂ :=
      fun k₁ k₂ _ ↦ Subtype.ext ((h0 k₁).trans (h0 k₂).symm)
    exact ⟨hsimp, hni, wedderburnHom_surjective_of_simple (fun k ↦ (hsimp k).1)
      (fun k ↦ (hsimp k).2) hni⟩
  | 1, K, _, δ, _ => by
    have h1 : ∀ k : AdmissibleDefects 1, k.val = 1 := by
      rintro ⟨k, hk1, r, hr⟩
      dsimp only
      have hk_le : k ≤ 1 := hk1
      have hr' : 1 - k = r + r := hr
      omega
    have hsimp : ∀ k : AdmissibleDefects 1,
        IsSimpleModule (TemperleyLieb K δ 1) (CellModule K δ 1 k.val) ∧
        Module.finrank K
          (Module.End (TemperleyLieb K δ 1) (CellModule K δ 1 k.val)) = 1 := fun k ↦ by
      have hdim : Module.finrank K (CellModule K δ 1 k.val) = 1 := by
        rw [h1 k, finrank_cellModule, halfCount_self]
      exact ⟨isSimpleModule_of_finrank_eq_one hdim, finrank_end_eq_one_of_finrank_eq_one hdim⟩
    have hni : ∀ k₁ k₂ : AdmissibleDefects 1,
        Nonempty (CellModule K δ 1 k₁.val ≃ₗ[TemperleyLieb K δ 1] CellModule K δ 1 k₂.val) →
          k₁ = k₂ :=
      fun k₁ k₂ _ ↦ Subtype.ext ((h1 k₁).trans (h1 k₂).symm)
    exact ⟨hsimp, hni, wedderburnHom_surjective_of_simple (fun k ↦ (hsimp k).1)
      (fun k ↦ (hsimp k).2) hni⟩
  | m + 2, K, _, δ, hδ => by
    have hδ_m : ∀ j ∈ Finset.Icc 1 m, qInt K δ j ≠ 0 := fun j hj ↦
      hδ j (Finset.Icc_subset_Icc le_rfl (by omega) hj)
    obtain ⟨ih_simp, ih_ni, _⟩ := wedderburn_induction m hδ_m
    have hδ2 : δ ≠ 0 := by simpa [qInt_two] using hδ 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsimp : ∀ k : AdmissibleDefects (m + 2),
        IsSimpleModule (TemperleyLieb K δ (m + 2)) (CellModule K δ (m + 2) k.val) ∧
        Module.finrank K
          (Module.End (TemperleyLieb K δ (m + 2)) (CellModule K δ (m + 2) k.val)) = 1 := by
      intro k
      rcases eq_or_lt_of_le k.property.1 with htop | hlt
      · have hdim : Module.finrank K (CellModule K δ (m + 2) k.val) = 1 := by
          rw [htop, finrank_cellModule, halfCount_self]
        exact ⟨isSimpleModule_of_finrank_eq_one hdim, finrank_end_eq_one_of_finrank_eq_one hdim⟩
      · obtain ⟨r, hr⟩ := k.property.2
        have hkm : k.val ≤ m := by omega
        let k₀ : AdmissibleDefects m := ⟨k.val, hkm, ⟨r - 1, by omega⟩⟩
        have := (ih_simp k₀).1
        have hend_m := (ih_simp k₀).2
        have hpos : 0 < halfCount (m + 2) k.val := halfCount_pos k.property.1 ⟨r + k.val, by omega⟩
        have : Nontrivial (CellModule K δ (m + 2) k.val) :=
          Module.nontrivial_of_finrank_pos (by rw [finrank_cellModule]; exact hpos)
        refine ⟨?_, ?_⟩
        · refine isSimpleModule_of_forall fun N ↦ ?_
          by_cases hbot : N = ⊥
          · exact Or.inl hbot
          · right
            obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
            obtain ⟨y, hy⟩ := exists_pLast_smul_smul_ne_zero hδ hlt hv0
            set v₁ := pLast K δ m • (y • v)
            have hv₁N : v₁ ∈ N := N.smul_mem _ (N.smul_mem _ hvN)
            obtain ⟨w₁, hw₁⟩ : v₁ ∈ LinearMap.range (lastPairedIncl K δ m k.val) := by
              rw [range_lastPairedIncl]; exact pLast_smul_mem_lastPairedSubmodule K δ (y • v)
            have hw₁0 : w₁ ≠ 0 := fun h ↦ hy (by rw [← hw₁, h, map_zero])
            have hspan_w₁ :
                Submodule.span (TemperleyLieb K δ m) ({w₁} : Set (CellModule K δ m k.val)) = ⊤ := by
              refine (eq_bot_or_eq_top _).resolve_left fun hb ↦ hw₁0 ?_
              have hmem : w₁ ∈ (⊥ : Submodule (TemperleyLieb K δ m) (CellModule K δ m k.val)) :=
                hb ▸ Submodule.subset_span rfl
              simpa using hmem
            have hbasis_lp : ∀ D₀ : HalfDiagram (m + 2) k.val, IsLastPaired D₀ →
                cellBasis K δ (m + 2) k.val D₀ ∈ N := by
              intro D₀ hD₀
              let d : HalfDiagram m k.val := lastPairedEquiv m k.val ⟨D₀, hD₀⟩
              have hd_mem : cellBasis K δ m k.val d ∈
                  Submodule.span (TemperleyLieb K δ m) ({w₁} : Set (CellModule K δ m k.val)) := by
                rw [hspan_w₁]; trivial
              obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hd_mem
              have hD₀_eq : ((lastPairedEquiv m k.val).symm d).val = D₀ :=
                congrArg Subtype.val ((lastPairedEquiv m k.val).left_inv ⟨D₀, hD₀⟩)
              have hact : strandInclTwo K δ m x • v₁ = cellBasis K δ (m + 2) k.val D₀ := by
                rw [← hw₁, ← lastPairedIncl_strandInclTwo_smul, hx, lastPairedIncl_cellBasis,
                  hD₀_eq]
              exact hact ▸ N.smul_mem _ hv₁N
            have htopK : N.restrictScalars K = ⊤ := by
              rw [eq_top_iff, ← (cellBasis K δ (m + 2) k.val).span_eq, Submodule.span_le]
              rintro _ ⟨D, rfl⟩
              obtain ⟨l, D₀, hD₀, hl⟩ := exists_list_prod_smul_cellBasis_eq K δ hkm D
              exact hl ▸ N.smul_mem _ (hbasis_lp D₀ hD₀)
            rw [eq_top_iff]
            intro u _
            change u ∈ N.restrictScalars K
            rw [htopK]; trivial
        · have hsurj : Function.Surjective
              (algebraMap K
                (Module.End (TemperleyLieb K δ (m + 2)) (CellModule K δ (m + 2) k.val))) := by
            intro φ
            have hinv : ∀ w : CellModule K δ m k.val,
                ∃ w' : CellModule K δ m k.val,
                  lastPairedIncl K δ m k.val w' = φ (lastPairedIncl K δ m k.val w) := fun w ↦ by
              have hmem : φ (lastPairedIncl K δ m k.val w) ∈
                  LinearMap.range (lastPairedIncl K δ m k.val) := by
                rw [range_lastPairedIncl, ← pLast_smul_lastPairedIncl hδ2 w, φ.map_smul]
                exact pLast_smul_mem_lastPairedSubmodule K δ _
              exact hmem
            choose φ₀_fun hφ₀ using hinv
            let φ₀ : Module.End (TemperleyLieb K δ m) (CellModule K δ m k.val) :=
              { toFun := φ₀_fun
                map_add' := fun w₁ w₂ ↦ lastPairedIncl_injective δ m k.val (by
                  rw [map_add, hφ₀, hφ₀, hφ₀, map_add, map_add])
                map_smul' := fun x w ↦ lastPairedIncl_injective δ m k.val (by
                  rw [RingHom.id_apply, hφ₀, lastPairedIncl_strandInclTwo_smul, φ.map_smul, ← hφ₀,
                    ← lastPairedIncl_strandInclTwo_smul]) }
            have hpos_m : 0 < halfCount m k.val := halfCount_pos hkm ⟨r - 1 + k.val, by omega⟩
            have : Nontrivial (CellModule K δ m k.val) :=
              Module.nontrivial_of_finrank_pos (by rw [finrank_cellModule]; exact hpos_m)
            have hsurj_m : Function.Surjective
                (Algebra.ofId K
                  (Module.End (TemperleyLieb K δ m) (CellModule K δ m k.val))).toLinearMap :=
              surjective_of_injective_of_finrank_eq _ (RingHom.injective _)
                (by rw [Module.finrank_self, hend_m])
            obtain ⟨c, hc⟩ := hsurj_m φ₀
            refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
            suffices hbasis : ∀ D : HalfDiagram (m + 2) k.val,
                φ (cellBasis K δ (m + 2) k.val D) = c • cellBasis K δ (m + 2) k.val D by
              have hv : v = ∑ D : HalfDiagram (m + 2) k.val,
                  v.toFun D • cellBasis K δ (m + 2) k.val D :=
                CellModule.ext fun _ ↦ by simp [Pi.single_apply]
              have hφ_smul : ∀ (a : K) (u : CellModule K δ (m + 2) k.val), φ (a • u) = a • φ u :=
                fun a u ↦ by
                  rw [← algebraMap_smul (TemperleyLieb K δ (m + 2)) a u, φ.map_smul,
                    algebraMap_smul]
              rw [Module.algebraMap_end_apply, hv, Finset.smul_sum, map_sum]
              refine Finset.sum_congr rfl fun D _ ↦ ?_
              rw [hφ_smul, hbasis D, smul_comm]
            intro D
            obtain ⟨l, D₀, hD₀, hl⟩ := exists_list_prod_smul_cellBasis_eq K δ hkm D
            rw [← hl, φ.map_smul]
            let d : HalfDiagram m k.val := lastPairedEquiv m k.val ⟨D₀, hD₀⟩
            have hD₀_eq : cellBasis K δ (m + 2) k.val D₀ =
                lastPairedIncl K δ m k.val (cellBasis K δ m k.val d) := by
              rw [lastPairedIncl_cellBasis]
              congr 1
              exact congrArg Subtype.val ((lastPairedEquiv m k.val).left_inv ⟨D₀, hD₀⟩).symm
            have hφ₀_d : lastPairedIncl K δ m k.val (φ₀ (cellBasis K δ m k.val d)) =
                φ (lastPairedIncl K δ m k.val (cellBasis K δ m k.val d)) := hφ₀ _
            have hc_d : φ₀ (cellBasis K δ m k.val d) = c • cellBasis K δ m k.val d := by
              have h := LinearMap.congr_fun hc.symm (cellBasis K δ m k.val d)
              simpa using h
            rw [hD₀_eq, ← hφ₀_d, hc_d, map_smul, smul_comm]
          have hbij : Function.Bijective
              (Algebra.ofId K (Module.End (TemperleyLieb K δ (m + 2))
                (CellModule K δ (m + 2) k.val))).toLinearMap :=
            ⟨RingHom.injective _, hsurj⟩
          rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_self]
    have hni : ∀ k₁ k₂ : AdmissibleDefects (m + 2),
        Nonempty (CellModule K δ (m + 2) k₁.val ≃ₗ[TemperleyLieb K δ (m + 2)]
          CellModule K δ (m + 2) k₂.val) → k₁ = k₂ := by
      have hnot_top : ∀ {k' : ℕ}, k' < m + 2 →
          (CellModule K δ (m + 2) (m + 2) ≃ₗ[TemperleyLieb K δ (m + 2)]
            CellModule K δ (m + 2) k') → False := fun hk' e ↦ by
        let v : CellModule K δ (m + 2) (m + 2) :=
          cellBasis K δ (m + 2) (m + 2) (trivialHalfDiagram (m + 2))
        have hjw1 : jonesWenzl δ (m + 2) • v = v :=
          CellModule.ext fun _ ↦ by simp [cellRep_self]
        have hjw2 : jonesWenzl δ (m + 2) • e v = 0 :=
          jonesWenzl_smul_eq_zero (fun j hj ↦ (hδ j hj).isUnit) hk' (e v)
        have heq := congrArg e hjw1
        rw [e.map_smul, hjw2] at heq
        have hv0 : v ≠ 0 := fun h ↦ by
          have := congrArg (fun u : CellModule K δ (m + 2) (m + 2) ↦
            u.toFun (trivialHalfDiagram (m + 2))) h
          simp [v] at this
        exact hv0 (e.injective (heq.symm.trans (map_zero e).symm))
      rintro ⟨k₁_val, hk₁_le, hk₁_ev⟩ ⟨k₂_val, hk₂_le, hk₂_ev⟩ ⟨e⟩
      rcases eq_or_lt_of_le hk₁_le with h1top | h1lt <;>
        rcases eq_or_lt_of_le hk₂_le with h2top | h2lt
      · exact Subtype.ext (h1top.trans h2top.symm)
      · subst h1top; exact False.elim (hnot_top h2lt e)
      · subst h2top; exact False.elim (hnot_top h1lt e.symm)
      · obtain ⟨r₁, hr₁⟩ := hk₁_ev; obtain ⟨r₂, hr₂⟩ := hk₂_ev
        let k₁₀ : AdmissibleDefects m := ⟨k₁_val, by omega, ⟨r₁ - 1, by omega⟩⟩
        let k₂₀ : AdmissibleDefects m := ⟨k₂_val, by omega, ⟨r₂ - 1, by omega⟩⟩
        have hfwd : ∀ w : CellModule K δ m k₁_val, ∃ w' : CellModule K δ m k₂_val,
            lastPairedIncl K δ m k₂_val w' = e (lastPairedIncl K δ m k₁_val w) := fun w ↦ by
          have hmem : e (lastPairedIncl K δ m k₁_val w) ∈
              LinearMap.range (lastPairedIncl K δ m k₂_val) := by
            rw [range_lastPairedIncl, ← pLast_smul_lastPairedIncl hδ2 w, e.map_smul]
            exact pLast_smul_mem_lastPairedSubmodule K δ _
          exact hmem
        have hbwd : ∀ w' : CellModule K δ m k₂_val, ∃ w : CellModule K δ m k₁_val,
            lastPairedIncl K δ m k₁_val w = e.symm (lastPairedIncl K δ m k₂_val w') := fun w' ↦ by
          have hmem : e.symm (lastPairedIncl K δ m k₂_val w') ∈
              LinearMap.range (lastPairedIncl K δ m k₁_val) := by
            rw [range_lastPairedIncl, ← pLast_smul_lastPairedIncl hδ2 w', e.symm.map_smul]
            exact pLast_smul_mem_lastPairedSubmodule K δ _
          exact hmem
        choose f hf using hfwd; choose g hg using hbwd
        let e₀ : CellModule K δ m k₁_val ≃ₗ[TemperleyLieb K δ m] CellModule K δ m k₂_val :=
          { toFun := f, invFun := g
            left_inv := fun w ↦ lastPairedIncl_injective δ m k₁_val (by
              rw [hg, hf, e.symm_apply_apply])
            right_inv := fun w' ↦ lastPairedIncl_injective δ m k₂_val (by
              rw [hf, hg, e.apply_symm_apply])
            map_add' := fun w₁ w₂ ↦ lastPairedIncl_injective δ m k₂_val (by
              rw [map_add, hf, hf, hf, map_add, map_add])
            map_smul' := fun x w ↦ lastPairedIncl_injective δ m k₂_val (by
              rw [RingHom.id_apply, hf, lastPairedIncl_strandInclTwo_smul, e.map_smul, ← hf,
                ← lastPairedIncl_strandInclTwo_smul]) }
        have hk_eq : k₁_val = k₂_val :=
          congrArg (fun x : AdmissibleDefects m ↦ x.val) (ih_ni k₁₀ k₂₀ ⟨e₀⟩)
        exact Subtype.ext hk_eq
    exact ⟨hsimp, hni, wedderburnHom_surjective_of_simple (fun k ↦ (hsimp k).1)
      (fun k ↦ (hsimp k).2) hni⟩

/-- Every admissible cell module `CellModule K δ n k` (`k ≤ n`, `Even (n - k)`) is a simple
`TemperleyLieb K δ n`-module when `[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem isSimpleModule_cellModule {K : Type u} [Field K] {δ : K} {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) {k : ℕ} (hk : k ≤ n) (heven : Even (n - k)) :
    IsSimpleModule (TemperleyLieb K δ n) (CellModule K δ n k) :=
  ((wedderburn_induction n hδ).1 ⟨k, hk, heven⟩).1

/-- Schur's lemma for cell modules: `Module.End (TemperleyLieb K δ n) (CellModule K δ n k)` has
dimension `1` over `K` when `[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem finrank_end_cellModule_eq_one {K : Type u} [Field K] {δ : K} {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) {k : ℕ} (hk : k ≤ n) (heven : Even (n - k)) :
    Module.finrank K (Module.End (TemperleyLieb K δ n) (CellModule K δ n k)) = 1 :=
  ((wedderburn_induction n hδ).1 ⟨k, hk, heven⟩).2

/-- Distinct admissible defect numbers `k₁, k₂` yield non-isomorphic cell modules when
`[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem eq_of_nonempty_linearEquiv_cellModule {K : Type u} [Field K] {δ : K} {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ n) (he₁ : Even (n - k₁)) (hk₂ : k₂ ≤ n) (he₂ : Even (n - k₂))
    (h : Nonempty (CellModule K δ n k₁ ≃ₗ[TemperleyLieb K δ n] CellModule K δ n k₂)) :
    k₁ = k₂ :=
  congrArg Subtype.val ((wedderburn_induction n hδ).2.1 ⟨k₁, hk₁, he₁⟩ ⟨k₂, hk₂, he₂⟩ h)

/-- Surjectivity of the Wedderburn–Artin block homomorphism `wedderburnHom K δ n` when
`[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem wedderburnHom_surjective (K : Type u) [Field K] (δ : K) {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) :
    Function.Surjective (wedderburnHom K δ n) :=
  (wedderburn_induction n hδ).2.2

private theorem finrank_wedderburn_codomain (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K
      (∀ k : AdmissibleDefects n, Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K) =
      catalan n := by
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, card_halfDiagram, ← sq,
    Module.finrank_self, mul_one]
  rw [sum_admissibleDefects_eq_sum_range n (fun k ↦ halfCount n k ^ 2)
    (fun k hk hodd ↦ by
      rw [halfCount_eq_zero_of_odd, zero_pow two_ne_zero]
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hodd
      exact ⟨r + k, by omega⟩),
    sum_halfCount_sq n]

private theorem wedderburnHom_bijective (K : Type u) [Field K] (δ : K) {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) :
    Function.Bijective (wedderburnHom K δ n) := by
  have : FiniteDimensional K (TemperleyLieb K δ n) := moduleFinite_temperleyLieb K δ n
  have hsurj := wedderburnHom_surjective K δ hδ
  have hfinB := finrank_wedderburn_codomain K n
  have hge : catalan n ≤ Module.finrank K (TemperleyLieb K δ n) := by
    rw [← hfinB]
    exact LinearMap.finrank_le_finrank_of_surjective (f := (wedderburnHom K δ n).toLinearMap) hsurj
  have heq : Module.finrank K (TemperleyLieb K δ n) = catalan n :=
    le_antisymm (finrank_temperleyLieb_le_catalan K δ n) hge
  have hinj : Function.Injective (wedderburnHom K δ n).toLinearMap :=
    injective_of_surjective_of_finrank_eq (wedderburnHom K δ n).toLinearMap hsurj
      (heq.trans hfinB.symm)
  exact ⟨hinj, hsurj⟩

/-- **Wedderburn–Artin splitting of the Temperley–Lieb algebra**: when `[1]_δ, …, [n]_δ` are
nonzero in `K`, `TemperleyLieb K δ n` is canonically isomorphic as a `K`-algebra to the direct
product of matrix algebras over its admissible cell modules. -/
noncomputable def wedderburnEquiv (K : Type u) [Field K] (δ : K) {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) :
    TemperleyLieb K δ n ≃ₐ[K]
      ∀ k : AdmissibleDefects n, Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K :=
  AlgEquiv.ofBijective (wedderburnHom K δ n) (wedderburnHom_bijective K δ hδ)

@[simp]
theorem wedderburnEquiv_apply (K : Type u) [Field K] (δ : K) {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) (x : TemperleyLieb K δ n) :
    wedderburnEquiv K δ hδ x = wedderburnHom K δ n x := by
  change (AlgEquiv.ofBijective (wedderburnHom K δ n) (wedderburnHom_bijective K δ hδ)) x = _
  rfl

/-- Exact Catalan dimension `Module.finrank K (TemperleyLieb K δ n) = catalan n` when
`[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem finrank_temperleyLieb_eq_catalan (K : Type u) [Field K] (δ : K) {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) :
    Module.finrank K (TemperleyLieb K δ n) = catalan n := by
  rw [(wedderburnEquiv K δ hδ).toLinearEquiv.finrank_eq, finrank_wedderburn_codomain]

/-- Finite-dimensionality of `TemperleyLieb K δ n` over any field `K` (convenience specialization
of `moduleFinite_temperleyLieb`). -/
theorem finiteDimensional_temperleyLieb (K : Type u) [Field K] (δ : K) (n : ℕ) :
    FiniteDimensional K (TemperleyLieb K δ n) :=
  moduleFinite_temperleyLieb K δ n

/-- Semisimplicity of `TemperleyLieb K δ n` when `[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem isSemisimpleRing_temperleyLieb (K : Type u) [Field K] (δ : K) {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) :
    IsSemisimpleRing (TemperleyLieb K δ n) := by
  classical
  have : ∀ k : AdmissibleDefects n, Nonempty (HalfDiagram n k.val) := fun k ↦
    Fintype.card_pos_iff.mp (by
      rw [card_halfDiagram]
      exact halfCount_pos k.property.1
        (by obtain ⟨r, hr⟩ := k.property.2; exact ⟨r + k.val, by omega⟩))
  have : ∀ k : AdmissibleDefects n,
      IsSimpleRing (Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K) := fun _ ↦ inferInstance
  have : ∀ k : AdmissibleDefects n,
      IsArtinianRing (Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K) := fun _ ↦
    IsArtinianRing.of_finite K _
  have : ∀ k : AdmissibleDefects n,
      IsSemisimpleRing (Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K) := fun _ ↦
    inferInstance
  have : IsSemisimpleRing
      (∀ k : AdmissibleDefects n, Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K) :=
    inferInstance
  exact (wedderburnEquiv K δ hδ).symm.toRingEquiv.isSemisimpleRing

end Wedderburn

/-! ### 4. Corner algebra isomorphisms `cornerEquivLast` and `cornerEquivZero` -/

section CornerEquiv

private def cornerPiLinearEquiv {K : Type u} [Field K] {ι : Type*} {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra K (A i)] {e : ∀ i, A i} (he : IsIdempotentElem e) :
    he.Corner ≃ₗ[K] ∀ i, (Pi.isIdempotentElem_iff.mp he i).Corner where
  toFun := he.cornerPiEquiv
  invFun := he.cornerPiEquiv.symm
  left_inv := he.cornerPiEquiv.left_inv
  right_inv := he.cornerPiEquiv.right_inv
  map_add' := map_add he.cornerPiEquiv
  map_smul' r b := funext fun i ↦ Subtype.ext <| by
    rw [RingHom.id_apply, IsIdempotentElem.val_cornerPiEquiv_apply,
      IsIdempotentElem.Corner.val_smul, Pi.smul_apply, Pi.smul_apply,
      IsIdempotentElem.Corner.val_smul, IsIdempotentElem.val_cornerPiEquiv_apply]

private theorem finrank_idempotent_corner_end {K : Type u} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {P : Module.End K V} (hP : IsIdempotentElem P) :
    Module.finrank K hP.Corner = Module.finrank K (LinearMap.range P) ^ 2 := by
  let R_P := LinearMap.range P
  let eCorner : hP.Corner ≃ₗ[K] Module.End K R_P :=
    { toFun := fun T ↦
        { toFun := fun ⟨v, hv⟩ ↦ ⟨T.val v, ⟨T.val v, LinearMap.congr_fun (hP.mul_corner_val T) v⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (T.val.map_add _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (T.val.map_smul _ _) }
      invFun := fun S ↦
        ⟨R_P.subtype.comp (S.comp P.rangeRestrict),
          (Subsemigroup.mem_corner_iff hP).mpr
            ⟨LinearMap.ext fun v ↦ by
              rw [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
                Submodule.coe_subtype]
              obtain ⟨w, hw⟩ := (S (P.rangeRestrict v)).property
              rw [← hw]
              exact LinearMap.congr_fun hP.eq w,
            LinearMap.ext fun v ↦ by
              rw [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
                LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype]
              have hsub : P.rangeRestrict (P v) = P.rangeRestrict v :=
                Subtype.ext (LinearMap.congr_fun hP.eq v)
              exact congrArg Subtype.val (congrArg S hsub)⟩⟩
      left_inv := fun T ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply]
        exact LinearMap.congr_fun (hP.corner_val_mul T) v
      right_inv := fun S ↦ LinearMap.ext fun ⟨_, hv⟩ ↦ Subtype.ext <| by
        obtain ⟨w, rfl⟩ := hv
        have hsub : (⟨P (P w), ⟨P w, rfl⟩⟩ : R_P) = ⟨P w, ⟨w, rfl⟩⟩ :=
          Subtype.ext (LinearMap.congr_fun hP.eq w)
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply]
        exact congrArg Subtype.val (congrArg S hsub)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  rw [eCorner.finrank_eq, Module.finrank_linearMap, sq]

/-- Over a field `K`, if `[1]_δ, …, [m + 2]_δ` are nonzero, then `δ = [2]_δ` is a unit in `K`. -/
theorem isUnit_delta_of_hδ {K : Type u} [Field K] {δ : K} {m : ℕ}
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), qInt K δ j ≠ 0) : IsUnit δ := by
  have hmem : 2 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 := hδ 2 hmem
  rw [qInt_two] at h2
  exact h2.isUnit

private theorem finrank_corner_cellRep_pLast {K : Type u} [Field K] {δ : K} (hu : IsUnit δ)
    (m k : ℕ) (hk : k ≤ m + 2) (hp_rep : IsIdempotentElem (cellRep K δ (m + 2) k (pLast K δ m))) :
    Module.finrank K hp_rep.Corner = halfCount m k ^ 2 := by
  have hδ2 : δ ≠ 0 := hu.ne_zero
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [halfCount_eq_zero_of_lt (by omega), zero_pow two_ne_zero]
    have hp0 : cellRep K δ (m + 2) (m + 2) (pLast K δ m) = 0 := by
      rw [pLast_field, map_smul, cellRep_self, aug_e, zero_smul, smul_zero]
    have : Subsingleton hp_rep.Corner := ⟨fun a b ↦ Subtype.ext <| by
      have hzero : ∀ c : hp_rep.Corner, c.val = 0 := fun c ↦ by
        have hc := hp_rep.mul_corner_val c
        calc c.val = cellRep K δ (m + 2) (m + 2) (pLast K δ m) * c.val := hc.symm
          _ = 0 * c.val := congrArg (· * c.val) hp0
          _ = 0 := zero_mul _
      rw [hzero a, hzero b]⟩
    exact Module.finrank_zero_of_subsingleton
  · let B := cellBasis K δ (m + 2) k
    let toEnd : Matrix (HalfDiagram (m + 2) k) (HalfDiagram (m + 2) k) K ≃ₐ[K]
        Module.End K (CellModule K δ (m + 2) k) := Matrix.toLinAlgEquiv B
    let P : Module.End K (CellModule K δ (m + 2) k) :=
      toEnd (cellRep K δ (m + 2) k (pLast K δ m))
    let hp_end : IsIdempotentElem (toEnd.toRingEquiv.toNonUnitalRingHom
        (cellRep K δ (m + 2) k (pLast K δ m))) :=
      hp_rep.map toEnd.toRingEquiv.toNonUnitalRingHom
    let Q : Module.End K (CellModule K δ (m + 2) k) :=
      { toFun := fun v ↦ pLast K δ m • v
        map_add' := smul_add _
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply, ← algebraMap_smul (TemperleyLieb K δ (m + 2)) c v,
            ← algebraMap_smul (TemperleyLieb K δ (m + 2)) c (pLast K δ m • v),
            ← mul_smul, ← mul_smul, Algebra.commutes] }
    have hPQ : toEnd.toRingEquiv.toNonUnitalRingHom (cellRep K δ (m + 2) k (pLast K δ m)) = Q :=
      B.ext fun D₀ ↦ by
        change Matrix.toLin B B (cellRep K δ (m + 2) k (pLast K δ m)) (B D₀) = pLast K δ m • B D₀
        rw [Matrix.toLin_self, tl_smul_cellBasis]
    have hrangeP : LinearMap.range
        (toEnd.toRingEquiv.toNonUnitalRingHom (cellRep K δ (m + 2) k (pLast K δ m))) =
        lastPairedSubmodule K δ m k := by
      rw [hPQ]
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩; exact pLast_smul_mem_lastPairedSubmodule K δ v
      · rw [← range_lastPairedIncl]; rintro _ ⟨w, rfl⟩
        exact ⟨lastPairedIncl K δ m k w, pLast_smul_lastPairedIncl hδ2 w⟩
    have hdim_range : Module.finrank K (LinearMap.range
        (toEnd.toRingEquiv.toNonUnitalRingHom (cellRep K δ (m + 2) k (pLast K δ m)))) =
        halfCount m k := by
      rw [hrangeP, ← range_lastPairedIncl,
        (LinearEquiv.ofInjective (lastPairedIncl K δ m k)
          (lastPairedIncl_injective δ m k)).finrank_eq.symm, finrank_cellModule]
    rw [(hp_rep.cornerAlgEquiv hp_end toEnd rfl).toLinearEquiv.finrank_eq,
      finrank_idempotent_corner_end hp_end, hdim_range]

private theorem finrank_corner_pLast (K : Type u) [Field K] {δ : K} (m : ℕ)
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), qInt K δ j ≠ 0) (hu : IsUnit δ) :
    Module.finrank K (isIdempotentElem_pLast hu m).Corner = catalan m := by
  let hp := isIdempotentElem_pLast hu m
  let eW := wedderburnEquiv K δ hδ
  let hpW := hp.map eW.toRingEquiv.toNonUnitalRingHom
  rw [(hp.cornerAlgEquiv hpW eW rfl).toLinearEquiv.finrank_eq,
    (cornerPiLinearEquiv hpW).finrank_eq, Module.finrank_pi_fintype]
  have hblock : ∀ k : AdmissibleDefects (m + 2),
      Module.finrank K (Pi.isIdempotentElem_iff.mp hpW k).Corner =
        halfCount m k.val ^ 2 := fun k ↦ by
    have heq_elem : eW.toRingEquiv.toNonUnitalRingHom (pLast K δ m) k =
        cellRep K δ (m + 2) k.val (pLast K δ m) := by
      change wedderburnEquiv K δ hδ (pLast K δ m) k = _
      rw [wedderburnEquiv_apply, wedderburnHom_apply]
    have hp_rep : IsIdempotentElem (cellRep K δ (m + 2) k.val (pLast K δ m)) :=
      heq_elem ▸ Pi.isIdempotentElem_iff.mp hpW k
    let eCast : (Pi.isIdempotentElem_iff.mp hpW k).Corner ≃ₗ[K] hp_rep.Corner :=
      { toFun := fun b ↦ ⟨b.val, heq_elem ▸ b.property⟩
        invFun := fun b ↦ ⟨b.val, heq_elem.symm ▸ b.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    rw [eCast.finrank_eq]
    exact finrank_corner_cellRep_pLast hu m k.val k.property.1 hp_rep
  simp_rw [hblock]
  rw [sum_admissibleDefects_eq_sum_range (m + 2) (fun k ↦ halfCount m k ^ 2)
    (fun k hk hodd ↦ by
      by_cases hkm : k ≤ m
      · rw [halfCount_eq_zero_of_odd, zero_pow two_ne_zero]
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hodd
        exact ⟨r + k - 1, by omega⟩
      · rw [halfCount_eq_zero_of_lt (by omega), zero_pow two_ne_zero])]
  have hsplit : ∑ k ∈ Finset.range (m + 2 + 1), halfCount m k ^ 2 =
      (∑ k ∈ Finset.range (m + 1), halfCount m k ^ 2) +
        halfCount m (m + 1) ^ 2 + halfCount m (m + 2) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  rw [hsplit, sum_halfCount_sq m, halfCount_eq_zero_of_lt (by omega),
    halfCount_eq_zero_of_lt (by omega)]
  simp

/-- **Corner algebra isomorphism** at the right boundary:
`TemperleyLieb K δ m ≃ₐ[K] (isIdempotentElem_pLast ... m).Corner` when `[1]_δ, …, [m + 2]_δ` are
nonzero in `K`. -/
noncomputable def cornerEquivLast (K : Type u) [Field K] (δ : K) (m : ℕ)
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), qInt K δ j ≠ 0) :
    TemperleyLieb K δ m ≃ₐ[K]
      (isIdempotentElem_pLast (isUnit_delta_of_hδ hδ) m).Corner := by
  let hu := isUnit_delta_of_hδ hδ
  have hδ_m : ∀ j ∈ Finset.Icc 1 m, qInt K δ j ≠ 0 :=
    fun j hj ↦ hδ j (Finset.Icc_subset_Icc le_rfl (by omega) hj)
  have hsurj := cornerHomLast_surjective K hu m
  have : FiniteDimensional K (TemperleyLieb K δ m) := finiteDimensional_temperleyLieb K δ m
  have hdim_eq : Module.finrank K (TemperleyLieb K δ m) =
      Module.finrank K (isIdempotentElem_pLast hu m).Corner := by
    rw [finrank_temperleyLieb_eq_catalan K δ hδ_m, finrank_corner_pLast K m hδ hu]
  have hinj : Function.Injective (cornerHomLast K hu m).toLinearMap :=
    injective_of_surjective_of_finrank_eq (cornerHomLast K hu m).toLinearMap hsurj hdim_eq
  exact AlgEquiv.ofBijective (cornerHomLast K hu m) ⟨hinj, hsurj⟩

private theorem strandReflect_corner_roundtrip {K : Type u} [Field K] {δ : K} {m : ℕ}
    {p q : TemperleyLieb K δ (m + 2)} (hq : IsIdempotentElem q)
    (hpr : strandReflect K δ (m + 2) q = p) {x : TemperleyLieb K δ (m + 2)}
    (hxL : p * x = x) (hxR : x * p = x) :
    p * strandReflect K δ (m + 2) (q * strandReflect K δ (m + 2) x * q) * p = x := by
  have hq2 : q * q = q := hq.eq
  calc p * strandReflect K δ (m + 2) (q * strandReflect K δ (m + 2) x * q) * p
      = strandReflect K δ (m + 2) q *
          strandReflect K δ (m + 2) (q * strandReflect K δ (m + 2) x * q) *
          strandReflect K δ (m + 2) q := by rw [hpr]
    _ = strandReflect K δ (m + 2) (q * (q * strandReflect K δ (m + 2) x * q) * q) := by
          rw [← map_mul, ← map_mul]
    _ = strandReflect K δ (m + 2) (q * strandReflect K δ (m + 2) x * q) := by
          congr 1; simp only [mul_assoc, hq2]; rw [← mul_assoc q q, hq2]
    _ = p * x * p := by
          rw [map_mul, map_mul, hpr, strandReflect_strandReflect]
    _ = x := by rw [hxL, hxR]

/-- **Corner algebra isomorphism** at the left boundary:
`TemperleyLieb K δ m ≃ₐ[K] (isIdempotentElem_pZero ... m).Corner` when `[1]_δ, …, [m + 2]_δ` are
nonzero in `K`. -/
noncomputable def cornerEquivZero (K : Type u) [Field K] (δ : K) (m : ℕ)
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), qInt K δ j ≠ 0) :
    TemperleyLieb K δ m ≃ₐ[K]
      (isIdempotentElem_pZero (isUnit_delta_of_hδ hδ) m).Corner := by
  let hu := isUnit_delta_of_hδ hδ
  have hsurj := cornerHomZero_surjective K hu m
  have : FiniteDimensional K (TemperleyLieb K δ m) := finiteDimensional_temperleyLieb K δ m
  let hpL := isIdempotentElem_pLast hu m
  let hpZ := isIdempotentElem_pZero hu m
  let e1 := (cornerEquivLast K δ m hδ).toLinearEquiv
  let e2 : hpL.Corner ≃ₗ[K] hpZ.Corner :=
    { toFun := fun b ↦ hpZ.compress (strandReflect K δ (m + 2) b.val)
      invFun := fun b ↦ hpL.compress (strandReflect K δ (m + 2) b.val)
      left_inv := fun b ↦ Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
        exact strandReflect_corner_roundtrip hpZ (strandReflect_pZero K δ m)
          (hpL.mul_corner_val b) (hpL.corner_val_mul b)
      right_inv := fun b ↦ Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
        exact strandReflect_corner_roundtrip hpL (strandReflect_pLast K δ m)
          (hpZ.mul_corner_val b) (hpZ.corner_val_mul b)
      map_add' := fun a b ↦ Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_add,
          IsIdempotentElem.val_compress, IsIdempotentElem.val_compress,
          IsIdempotentElem.val_compress, map_add, mul_add, add_mul]
      map_smul' := fun r b ↦ Subtype.ext <| by
        rw [RingHom.id_apply, IsIdempotentElem.Corner.val_smul, IsIdempotentElem.Corner.val_smul,
          IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, map_smul, mul_smul_comm,
          smul_mul_assoc] }
  have hdim_eq : Module.finrank K (TemperleyLieb K δ m) = Module.finrank K hpZ.Corner :=
    e1.finrank_eq.trans e2.finrank_eq
  have hinj : Function.Injective (cornerHomZero K hu m).toLinearMap :=
    injective_of_surjective_of_finrank_eq (cornerHomZero K hu m).toLinearMap hsurj hdim_eq
  exact AlgEquiv.ofBijective (cornerHomZero K hu m) ⟨hinj, hsurj⟩

end CornerEquiv

/-! ### 5. Corner localization functor, dimension decomposition, and multiplicity stability -/

section Localization

/-- The `K`-linear endomorphism `v ↦ pLast K δ m • v` on a
`TemperleyLieb K δ (m + 2)`-module `M`. -/
noncomputable def pLastLinearMap (K : Type u) [Field K] (δ : K) (m : ℕ) (M : Type*)
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] : M →ₗ[K] M where
  toFun v := pLast K δ m • v
  map_add' := smul_add (pLast K δ m)
  map_smul' c v := by
    rw [RingHom.id_apply, ← algebraMap_smul (TemperleyLieb K δ (m + 2)) c v,
      ← algebraMap_smul (TemperleyLieb K δ (m + 2)) c (pLast K δ m • v),
      ← mul_smul, ← mul_smul, Algebra.commutes]

/-- The localized `K`-submodule `pLast K δ m • M` of a `TemperleyLieb K δ (m + 2)`-module `M`. -/
noncomputable def localizedLastSubmodule (K : Type u) [Field K] (δ : K) (m : ℕ) (M : Type*)
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] : Submodule K M :=
  LinearMap.range (pLastLinearMap K δ m M)

/-- Unapplied characterization of `localizedLastSubmodule`. -/
theorem localizedLastSubmodule_def (K : Type u) [Field K] (δ : K) (m : ℕ) (M : Type*)
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] :
    localizedLastSubmodule K δ m M = LinearMap.range (pLastLinearMap K δ m M) := by
  rfl

@[simp]
theorem mem_localizedLastSubmodule_iff {K : Type u} [Field K] {δ : K} {m : ℕ} {M : Type*}
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] (v : M) :
    v ∈ localizedLastSubmodule K δ m M ↔ ∃ w : M, pLast K δ m • w = v := by
  rw [localizedLastSubmodule_def, LinearMap.mem_range]
  rfl

/-- The corner-localized module `LocalizedLast K δ m M := pLast K δ m • M`, carrying a canonical
`TemperleyLieb K δ m`-module structure via `strandInclTwo`. -/
noncomputable abbrev LocalizedLast (K : Type u) [Field K] (δ : K) (m : ℕ) (M : Type*)
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] : Type _ :=
  ↥(localizedLastSubmodule K δ m M)

/-- The localized submodule `pLast K δ m • M` is invariant under `strandInclTwo K δ m x`. -/
theorem strandInclTwo_smul_mem_localizedLast {K : Type u} [Field K] {δ : K} {m : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] (x : TemperleyLieb K δ m)
    {v : M} (hv : v ∈ localizedLastSubmodule K δ m M) :
    strandInclTwo K δ m x • v ∈ localizedLastSubmodule K δ m M := by
  rw [mem_localizedLastSubmodule_iff] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  exact ⟨strandInclTwo K δ m x • w, by
    rw [← mul_smul, (commute_pLast_strandInclTwo K δ m x).eq, mul_smul]⟩

noncomputable instance instSMulTemperleyLiebLocalizedLast {K : Type u} [Field K] {δ : K} {m : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] :
    SMul (TemperleyLieb K δ m) (LocalizedLast K δ m M) :=
  ⟨fun x v ↦ ⟨strandInclTwo K δ m x • v.val, strandInclTwo_smul_mem_localizedLast x v.property⟩⟩

@[simp]
theorem coe_smul_localizedLast {K : Type u} [Field K] {δ : K} {m : ℕ} {M : Type*}
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M]
    (x : TemperleyLieb K δ m) (v : LocalizedLast K δ m M) :
    ((x • v : LocalizedLast K δ m M) : M) = strandInclTwo K δ m x • v.val := by
  change (instSMulTemperleyLiebLocalizedLast.smul x v).val = _
  rfl

noncomputable instance instModuleTemperleyLiebLocalizedLast {K : Type u} [Field K] {δ : K} {m : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] :
    Module (TemperleyLieb K δ m) (LocalizedLast K δ m M) where
  one_smul _ := Subtype.ext (by simp)
  mul_smul _ _ _ := Subtype.ext (by simp [mul_smul])
  smul_zero _ := Subtype.ext (by simp)
  smul_add _ _ _ := Subtype.ext (by simp [smul_add])
  add_smul _ _ _ := Subtype.ext (by simp [add_smul])
  zero_smul _ := Subtype.ext (by simp)

instance instIsScalarTowerLocalizedLast {K : Type u} [Field K] {δ : K} {m : ℕ} {M : Type*}
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] :
    IsScalarTower K (TemperleyLieb K δ m) (LocalizedLast K δ m M) where
  smul_assoc c x v := Subtype.ext (by simp [smul_assoc])

/-- Functorial action of `LocalizedLast` on `TemperleyLieb K δ (m + 2)`-linear maps. -/
noncomputable def localizedLastMap {K : Type u} [Field K] {δ : K} {m : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M]
    [AddCommGroup N] [Module K N] [Module (TemperleyLieb K δ (m + 2)) N]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) N]
    (f : M →ₗ[TemperleyLieb K δ (m + 2)] N) :
    LocalizedLast K δ m M →ₗ[TemperleyLieb K δ m] LocalizedLast K δ m N where
  toFun v := ⟨f v.val, by
    obtain ⟨w, hw⟩ := (mem_localizedLastSubmodule_iff _).mp v.property
    exact (mem_localizedLastSubmodule_iff _).mpr ⟨f w, by rw [← hw, f.map_smul]⟩⟩
  map_add' _ _ := Subtype.ext (f.map_add _ _)
  map_smul' x v := Subtype.ext <| by
    change f (x • v : LocalizedLast K δ m M).val =
      (x • (⟨f v.val, _⟩ : LocalizedLast K δ m N)).val
    rw [coe_smul_localizedLast, coe_smul_localizedLast, f.map_smul]

/-- Functorial action of `LocalizedLast` on `TemperleyLieb K δ (m + 2)`-linear equivalences. -/
noncomputable def localizedLastCongr {K : Type u} [Field K] {δ : K} {m : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ (m + 2)) M]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) M]
    [AddCommGroup N] [Module K N] [Module (TemperleyLieb K δ (m + 2)) N]
    [IsScalarTower K (TemperleyLieb K δ (m + 2)) N]
    (e : M ≃ₗ[TemperleyLieb K δ (m + 2)] N) :
    LocalizedLast K δ m M ≃ₗ[TemperleyLieb K δ m] LocalizedLast K δ m N :=
  LinearEquiv.ofLinearMap (localizedLastMap e.toLinearMap) (localizedLastMap e.symm.toLinearMap)
    (LinearMap.ext fun _ ↦ Subtype.ext (e.apply_symm_apply _))
    (LinearMap.ext fun _ ↦ Subtype.ext (e.symm_apply_apply _))

/-- Localizing `CellModule K δ (m + 2) (m + 2)` at `pLast K δ m` yields the zero module. -/
theorem subsingleton_localizedLast_cellModule_self (K : Type u) [Field K] (δ : K) (m : ℕ) :
    Subsingleton (LocalizedLast K δ m (CellModule K δ (m + 2) (m + 2))) := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  obtain ⟨wa, hwa⟩ := (mem_localizedLastSubmodule_iff _).mp a.property
  obtain ⟨wb, hwb⟩ := (mem_localizedLastSubmodule_iff _).mp b.property
  have hzero : ∀ w : CellModule K δ (m + 2) (m + 2), pLast K δ m • w = 0 := fun w ↦
    CellModule.ext fun _ ↦ by simp [pLast_field, cellRep_self]
  rw [← hwa, ← hwb, hzero wa, hzero wb]

private theorem range_lastPairedIncl_eq_localizedLast (K : Type u) [Field K] {δ : K} (hδ : δ ≠ 0)
    (m k : ℕ) :
    LinearMap.range (lastPairedIncl K δ m k) =
      localizedLastSubmodule K δ m (CellModule K δ (m + 2) k) := by
  rw [range_lastPairedIncl]
  apply le_antisymm
  · intro v hv
    rw [← range_lastPairedIncl] at hv
    obtain ⟨w, rfl⟩ := hv
    exact (mem_localizedLastSubmodule_iff _).mpr
      ⟨lastPairedIncl K δ m k w, pLast_smul_lastPairedIncl hδ w⟩
  · intro v hv
    obtain ⟨w, rfl⟩ := (mem_localizedLastSubmodule_iff _).mp hv
    exact pLast_smul_mem_lastPairedSubmodule K δ w

/-- Localizing `CellModule K δ (m + 2) k` at `pLast K δ m` recovers `CellModule K δ m k` whenever
`δ ≠ 0`. -/
noncomputable def localizedLastCellModuleEquiv (K : Type u) [Field K] {δ : K} (hδ : δ ≠ 0)
    (m k : ℕ) :
    CellModule K δ m k ≃ₗ[TemperleyLieb K δ m]
      LocalizedLast K δ m (CellModule K δ (m + 2) k) :=
  { (LinearEquiv.ofInjective (lastPairedIncl K δ m k)
      (lastPairedIncl_injective δ m k)).trans
      (LinearEquiv.ofEq _ _ (range_lastPairedIncl_eq_localizedLast K hδ m k)) with
    map_smul' := fun x w ↦ Subtype.ext (lastPairedIncl_strandInclTwo_smul K δ x w) }

@[simp]
theorem coe_localizedLastCellModuleEquiv_apply (K : Type u) [Field K] {δ : K} (hδ : δ ≠ 0)
    (m k : ℕ) (w : CellModule K δ m k) :
    (localizedLastCellModuleEquiv K hδ m k w : CellModule K δ (m + 2) k) =
      lastPairedIncl K δ m k w := by
  change (((LinearEquiv.ofInjective (lastPairedIncl K δ m k)
      (lastPairedIncl_injective δ m k)).trans
      (LinearEquiv.ofEq _ _ (range_lastPairedIncl_eq_localizedLast K hδ m k))) w).val = _
  rfl

private theorem finiteDimensional_linearMap_tl (K : Type u) [Field K] (δ : K) (n k : ℕ)
    (M : Type*) [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ n) M]
    [IsScalarTower K (TemperleyLieb K δ n) M] [FiniteDimensional K M] :
    FiniteDimensional K (CellModule K δ n k →ₗ[TemperleyLieb K δ n] M) :=
  FiniteDimensional.of_injective
    { toFun := fun f ↦ f.restrictScalars K
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
    fun _ _ h ↦ LinearMap.ext fun v ↦ LinearMap.congr_fun h v

private def homPiFinEquiv {K : Type u} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {ι : Type*} {m : ι → ℕ} {S : Type*} [AddCommGroup S] [Module A S]
    {T : ι → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)]
    [∀ j, Module A (T j)] [∀ j, IsScalarTower K A (T j)]
    {M : Type*} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    (eM : M ≃ₗ[A] ∀ j : ι, Fin (m j) → T j) :
    (S →ₗ[A] M) ≃ₗ[K] ∀ j : ι, Fin (m j) → (S →ₗ[A] T j) where
  toFun f j i :=
    { toFun := fun v ↦ eM (f v) j i
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  invFun g :=
    { toFun := fun v ↦ eM.symm fun j i ↦ g j i v
      map_add' := fun v₁ v₂ ↦ by
        rw [← map_add]; congr 1; funext j i; exact (g j i).map_add v₁ v₂
      map_smul' := fun x v ↦ by
        rw [← eM.symm.map_smul]; congr 1; funext j i; exact (g j i).map_smul x v }
  left_inv f := LinearMap.ext fun v ↦ eM.symm_apply_apply (f v)
  right_inv g := funext fun j ↦ funext fun i ↦ LinearMap.ext fun v ↦
    congrFun (congrFun (eM.apply_symm_apply fun j' i' ↦ g j' i' v) j) i
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_smul' c f := funext fun j ↦ funext fun i ↦ LinearMap.ext fun v ↦ by
    change eM (c • f v) j i = c • eM (f v) j i
    rw [← algebraMap_smul A c (f v), eM.map_smul, algebraMap_smul]; rfl

private def homCongrRightEquiv {K : Type u} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {S N₁ N₂ : Type*} [AddCommGroup S] [Module A S]
    [AddCommGroup N₁] [Module K N₁] [Module A N₁] [IsScalarTower K A N₁]
    [AddCommGroup N₂] [Module K N₂] [Module A N₂] [IsScalarTower K A N₂]
    (e : N₁ ≃ₗ[A] N₂) : (S →ₗ[A] N₁) ≃ₗ[K] (S →ₗ[A] N₂) where
  toFun f := e.toLinearMap.comp f
  invFun g := e.symm.toLinearMap.comp g
  left_inv f := LinearMap.ext fun v ↦ e.symm_apply_apply (f v)
  right_inv g := LinearMap.ext fun v ↦ e.apply_symm_apply (g v)
  map_add' _ _ := LinearMap.ext fun _ ↦ map_add e _ _
  map_smul' c f := LinearMap.ext fun v ↦ by
    change e (c • f v) = c • e (f v)
    rw [← algebraMap_smul A c (f v), e.map_smul, algebraMap_smul]

/-- Every finite-dimensional `TemperleyLieb K δ n`-module `M` decomposes as a direct product of
isotypic blocks of admissible cell modules when `[1]_δ, …, [n]_δ` are nonzero in `K`. -/
theorem exists_pi_fin_cellModule {K : Type u} [Field K] {δ : K} {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0)
    (M : Type*) [AddCommGroup M] [Module K M]
    [Module (TemperleyLieb K δ n) M] [IsScalarTower K (TemperleyLieb K δ n) M]
    [FiniteDimensional K M] :
    ∃ mult : AdmissibleDefects n → ℕ,
      Nonempty (M ≃ₗ[TemperleyLieb K δ n]
        ∀ k : AdmissibleDefects n, (Fin (mult k) → CellModule K δ n k.val)) := by
  classical
  have : IsSemisimpleRing (TemperleyLieb K δ n) := isSemisimpleRing_temperleyLieb K δ hδ
  have : ∀ k : AdmissibleDefects n, Nonempty (HalfDiagram n k.val) := fun k ↦
    Fintype.card_pos_iff.mp (by
      rw [card_halfDiagram]
      exact halfCount_pos k.property.1
        (by obtain ⟨r, hr⟩ := k.property.2; exact ⟨r + k.val, by omega⟩))
  have : ∀ k : AdmissibleDefects n,
      IsSimpleRing (Matrix (HalfDiagram n k.val) (HalfDiagram n k.val) K) := fun _ ↦ inferInstance
  obtain ⟨S_ideal, _, _, hS_exh⟩ :=
    (wedderburnEquiv K δ hδ).toRingEquiv.exists_simpleSubmodule_of_pi
  have hcell_to_S : ∀ k : AdmissibleDefects n, ∃ j : AdmissibleDefects n,
      Nonempty (CellModule K δ n k.val ≃ₗ[TemperleyLieb K δ n] S_ideal j) := fun k ↦ by
    have := isSimpleModule_cellModule hδ k.property.1 k.property.2
    exact TauCeti.exists_nonempty_linearEquiv_of_forall_submodule hS_exh (CellModule K δ n k.val)
  choose φ hφ using hcell_to_S
  have hφ_inj : Function.Injective φ := fun k₁ k₂ heq ↦ by
    obtain ⟨e₁⟩ := hφ k₁
    obtain ⟨e₂⟩ := hφ k₂
    have e₁₂ : CellModule K δ n k₁.val ≃ₗ[TemperleyLieb K δ n] CellModule K δ n k₂.val :=
      e₁.trans ((LinearEquiv.ofEq _ _ (congrArg S_ideal heq)).trans e₂.symm)
    exact Subtype.ext (eq_of_nonempty_linearEquiv_cellModule hδ k₁.property.1 k₁.property.2
      k₂.property.1 k₂.property.2 ⟨e₁₂⟩)
  have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
  have : IsSemisimpleModule (TemperleyLieb K δ n) M := inferInstance
  have : Module.Finite (TemperleyLieb K δ n) M :=
    Module.Finite.of_restrictScalars_finite K (TemperleyLieb K δ n) M
  obtain ⟨r, m_ideal, hm_max, ⟨e_quot⟩⟩ :=
    IsSemisimpleModule.exists_linearEquiv_pi_quotient M (R := TemperleyLieb K δ n)
  have hquot_cell : ∀ j : Fin r, ∃ k : AdmissibleDefects n,
      Nonempty ((TemperleyLieb K δ n ⧸ m_ideal j) ≃ₗ[TemperleyLieb K δ n]
        CellModule K δ n k.val) := fun j ↦ by
    have : IsSimpleModule (TemperleyLieb K δ n) (TemperleyLieb K δ n ⧸ m_ideal j) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨m_ideal j, hm_max j, ⟨LinearEquiv.refl _ _⟩⟩
    obtain ⟨i, ⟨e_i⟩⟩ := TauCeti.exists_nonempty_linearEquiv_of_forall_submodule hS_exh
      (TemperleyLieb K δ n ⧸ m_ideal j)
    obtain ⟨k, hk⟩ := hφ_surj i
    obtain ⟨ek⟩ := hφ k
    exact ⟨k, ⟨e_i.trans ((LinearEquiv.ofEq _ _ (congrArg S_ideal hk.symm)).trans ek.symm)⟩⟩
  choose κ hκ using hquot_cell
  let mult (k : AdmissibleDefects n) : ℕ := Fintype.card {j : Fin r // κ j = k}
  have heq_fiber : ∀ k : AdmissibleDefects n,
      Nonempty ({j : Fin r // κ j = k} ≃ Fin (mult k)) := fun k ↦
    ⟨Fintype.equivFin {j : Fin r // κ j = k}⟩
  let e_step1 : (∀ j : Fin r, TemperleyLieb K δ n ⧸ m_ideal j) ≃ₗ[TemperleyLieb K δ n]
      (∀ j : Fin r, CellModule K δ n (κ j).val) :=
    LinearEquiv.piCongrRight fun j ↦ (hκ j).some
  let e_step2 : (∀ j : Fin r, CellModule K δ n (κ j).val) ≃ₗ[TemperleyLieb K δ n]
      ∀ k : AdmissibleDefects n, ∀ j : {j : Fin r // κ j = k}, CellModule K δ n k.val :=
    { toFun := fun f k ⟨j, hj⟩ ↦ hj ▸ f j
      invFun := fun g j ↦ g (κ j) ⟨j, rfl⟩
      left_inv := fun f ↦ funext fun j ↦ rfl
      right_inv := fun g ↦ funext fun k ↦ funext fun ⟨j, hj⟩ ↦ by subst hj; rfl
      map_add' := fun f₁ f₂ ↦ funext fun k ↦ funext fun ⟨j, hj⟩ ↦ by subst hj; rfl
      map_smul' := fun x f ↦ funext fun k ↦ funext fun ⟨j, hj⟩ ↦ by subst hj; rfl }
  let e_step3 : (∀ k : AdmissibleDefects n, ∀ _ : {j : Fin r // κ j = k}, CellModule K δ n k.val)
      ≃ₗ[TemperleyLieb K δ n]
      ∀ k : AdmissibleDefects n, Fin (mult k) → CellModule K δ n k.val :=
    LinearEquiv.piCongrRight fun k ↦
      LinearEquiv.piCongrLeft (TemperleyLieb K δ n) (fun _ ↦ CellModule K δ n k.val)
        (heq_fiber k).some
  exact ⟨mult, ⟨e_quot.trans (e_step1.trans (e_step2.trans e_step3))⟩⟩

private theorem finrank_hom_of_pi_fin {K : Type u} [Field K] {δ : K} {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0) {mult : AdmissibleDefects n → ℕ}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (TemperleyLieb K δ n) M]
    [IsScalarTower K (TemperleyLieb K δ n) M]
    (eM : M ≃ₗ[TemperleyLieb K δ n]
      ∀ j : AdmissibleDefects n, Fin (mult j) → CellModule K δ n j.val)
    (k : AdmissibleDefects n) :
    Module.finrank K (CellModule K δ n k.val →ₗ[TemperleyLieb K δ n] M) = mult k := by
  have := isSimpleModule_cellModule hδ k.property.1 k.property.2
  rw [(homPiFinEquiv eM).finrank_eq, Module.finrank_pi_fintype, Finset.sum_eq_single k]
  · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_end_cellModule_eq_one hδ k.property.1 k.property.2, mul_one]
  · intro j _ hjk
    have := isSimpleModule_cellModule hδ j.property.1 j.property.2
    have hemp : IsEmpty (CellModule K δ n k.val ≃ₗ[TemperleyLieb K δ n] CellModule K δ n j.val) :=
      ⟨fun e ↦ hjk (Subtype.ext (eq_of_nonempty_linearEquiv_cellModule hδ k.property.1 k.property.2
        j.property.1 j.property.2 ⟨e⟩)).symm⟩
    simp [Module.finrank_pi_fintype, TauCeti.finrank_linearMap_eq_zero_of_isEmpty_linearEquiv hemp]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- **Total dimension decomposition** of any finite-dimensional `TemperleyLieb K δ n`-module `M`
into cell-module multiplicities times half-diagram dimensions when `[1]_δ, …, [n]_δ` are nonzero
in `K`. -/
theorem finrank_eq_sum_finrank_hom_cellModule_mul {K : Type u} [Field K] {δ : K} {n : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, qInt K δ m ≠ 0)
    (M : Type*) [AddCommGroup M] [Module K M]
    [Module (TemperleyLieb K δ n) M] [IsScalarTower K (TemperleyLieb K δ n) M]
    [FiniteDimensional K M] :
    Module.finrank K M =
      ∑ k : AdmissibleDefects n,
        Module.finrank K (CellModule K δ n k.val →ₗ[TemperleyLieb K δ n] M) *
          halfCount n k.val := by
  obtain ⟨mult, ⟨eM⟩⟩ := exists_pi_fin_cellModule hδ M
  simp_rw [finrank_hom_of_pi_fin hδ eM]
  rw [(eM.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    finrank_cellModule]

/-- Canonical restriction map from `CellModule K δ (m + 2) k →ₗ[TemperleyLieb K δ (m + 2)] M` to
`CellModule K δ m k →ₗ[TemperleyLieb K δ m] LocalizedLast K δ m M`. -/
noncomputable def restrictToLocalizedLast (K : Type u) [Field K] {δ : K} (hδ : δ ≠ 0) (m k : ℕ)
    (M : Type*) [AddCommGroup M] [Module K M]
    [Module (TemperleyLieb K δ (m + 2)) M] [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] :
    (CellModule K δ (m + 2) k →ₗ[TemperleyLieb K δ (m + 2)] M) →ₗ[K]
      (CellModule K δ m k →ₗ[TemperleyLieb K δ m] LocalizedLast K δ m M) where
  toFun f :=
    { toFun := fun w ↦ ⟨f (lastPairedIncl K δ m k w), (mem_localizedLastSubmodule_iff _).mpr
        ⟨f (lastPairedIncl K δ m k w), by
          rw [← f.map_smul, pLast_smul_lastPairedIncl hδ w]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        dsimp only [RingHom.id_apply]
        rw [coe_smul_localizedLast, lastPairedIncl_strandInclTwo_smul, f.map_smul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- The restriction map `restrictToLocalizedLast` is injective for every `k ≤ m` whenever
`δ ≠ 0`. -/
theorem restrictToLocalizedLast_injective (K : Type u) [Field K] {δ : K} (hδ : δ ≠ 0)
    {m k : ℕ} (hk : k ≤ m)
    (M : Type*) [AddCommGroup M] [Module K M]
    [Module (TemperleyLieb K δ (m + 2)) M] [IsScalarTower K (TemperleyLieb K δ (m + 2)) M] :
    Function.Injective (restrictToLocalizedLast K hδ m k M) := by
  intro f g hfg
  refine LinearMap.ext fun v ↦ ?_
  suffices hbasis : ∀ D : HalfDiagram (m + 2) k,
      f (cellBasis K δ (m + 2) k D) = g (cellBasis K δ (m + 2) k D) by
    have hv : v = ∑ D : HalfDiagram (m + 2) k, v.toFun D • cellBasis K δ (m + 2) k D :=
      CellModule.ext fun _ ↦ by simp [Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hsmul : ∀ (h : CellModule K δ (m + 2) k →ₗ[TemperleyLieb K δ (m + 2)] M) (c : K)
        (u : CellModule K δ (m + 2) k), h (c • u) = c • h u := fun h c u ↦ by
      rw [← algebraMap_smul (TemperleyLieb K δ (m + 2)) c u, h.map_smul, algebraMap_smul]
    rw [hsmul f, hsmul g, hbasis D]
  intro D
  obtain ⟨l, D₀, hD₀, hl⟩ := exists_list_prod_smul_cellBasis_eq K δ hk D
  rw [← hl, f.map_smul, g.map_smul]
  congr 1
  let d : HalfDiagram m k := lastPairedEquiv m k ⟨D₀, hD₀⟩
  have hD₀_eq : cellBasis K δ (m + 2) k D₀ = lastPairedIncl K δ m k (cellBasis K δ m k d) := by
    rw [lastPairedIncl_cellBasis]
    congr 1
    exact congrArg Subtype.val ((lastPairedEquiv m k).left_inv ⟨D₀, hD₀⟩).symm
  rw [hD₀_eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hfg (cellBasis K δ m k d))

/-- **Multiplicity stability under corner localization**: for any finite-dimensional
`TemperleyLieb K δ (m + 2)`-module `M` and any admissible `k ≤ m` (`Even (m - k)`), the
multiplicity of `CellModule K δ (m + 2) k` in `M` equals the multiplicity of `CellModule K δ m k`
in `LocalizedLast K δ m M`. -/
theorem finrank_hom_cellModule_eq_localizedLast {K : Type u} [Field K] {δ : K} {m : ℕ}
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), qInt K δ j ≠ 0)
    (M : Type*) [AddCommGroup M] [Module K M]
    [Module (TemperleyLieb K δ (m + 2)) M] [IsScalarTower K (TemperleyLieb K δ (m + 2)) M]
    [FiniteDimensional K M] {k : ℕ} (hk : k ≤ m) (heven : Even (m - k)) :
    Module.finrank K (CellModule K δ (m + 2) k →ₗ[TemperleyLieb K δ (m + 2)] M) =
      Module.finrank K (CellModule K δ m k →ₗ[TemperleyLieb K δ m] LocalizedLast K δ m M) := by
  have hδ2 : δ ≠ 0 := (isUnit_delta_of_hδ hδ).ne_zero
  obtain ⟨mult, ⟨eM⟩⟩ := exists_pi_fin_cellModule hδ M
  let eLoc : LocalizedLast K δ m M ≃ₗ[TemperleyLieb K δ m]
      ∀ j : AdmissibleDefects (m + 2), Fin (mult j) →
        LocalizedLast K δ m (CellModule K δ (m + 2) j.val) :=
    (localizedLastCongr eM).trans
      { toFun := fun v j i ↦ ⟨v.val j i, by
          obtain ⟨w, hw⟩ := (mem_localizedLastSubmodule_iff _).mp v.property
          exact (mem_localizedLastSubmodule_iff _).mpr ⟨w j i, by rw [← hw]; rfl⟩⟩
        invFun := fun f ↦ ⟨fun j i ↦ (f j i).val, by
          have hex : ∀ j i, ∃ w, pLast K δ m • w = (f j i).val :=
            fun j i ↦ (mem_localizedLastSubmodule_iff _).mp (f j i).property
          choose w hw using hex
          exact (mem_localizedLastSubmodule_iff _).mpr ⟨w, funext fun j ↦ funext fun i ↦ hw j i⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  have hδ_m : ∀ j ∈ Finset.Icc 1 m, qInt K δ j ≠ 0 := fun j hj ↦
    hδ j (Finset.Icc_subset_Icc le_rfl (by omega) hj)
  obtain ⟨r, hr⟩ := heven
  let k_m2 : AdmissibleDefects (m + 2) := ⟨k, by omega, ⟨r + 1, by omega⟩⟩
  have hLHS : Module.finrank K (CellModule K δ (m + 2) k →ₗ[TemperleyLieb K δ (m + 2)] M) =
      mult k_m2 :=
    finrank_hom_of_pi_fin hδ eM k_m2
  have := isSimpleModule_cellModule hδ_m hk ⟨r, hr⟩
  rw [hLHS, (homPiFinEquiv eLoc).finrank_eq, Module.finrank_pi_fintype, Finset.sum_eq_single k_m2]
  · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul,
      (homCongrRightEquiv (localizedLastCellModuleEquiv K hδ2 m k).symm).finrank_eq,
      finrank_end_cellModule_eq_one hδ_m hk ⟨r, hr⟩, mul_one]
  · rintro ⟨j_val, hj_le, hj_ev⟩ _ hjk
    rcases eq_or_lt_of_le hj_le with htop | hlt
    · subst htop
      have hsub := subsingleton_localizedLast_cellModule_self K δ m
      have : ∀ i : Fin (mult ⟨m + 2, hj_le, hj_ev⟩),
          Subsingleton (CellModule K δ m k →ₗ[TemperleyLieb K δ m]
            LocalizedLast K δ m (CellModule K δ (m + 2) (m + 2))) := fun _ ↦
        ⟨fun f g ↦ LinearMap.ext fun v ↦ Subsingleton.elim (f v) (g v)⟩
      simp [Module.finrank_zero_of_subsingleton]
    · obtain ⟨rj, hrj⟩ := hj_ev
      have hjm : j_val ≤ m := by omega
      have heven_j : Even (m - j_val) := ⟨rj - 1, by omega⟩
      have := isSimpleModule_cellModule hδ_m hjm heven_j
      have hemp : IsEmpty (CellModule K δ m k ≃ₗ[TemperleyLieb K δ m] CellModule K δ m j_val) :=
        ⟨fun e ↦ hjk (Subtype.ext (eq_of_nonempty_linearEquiv_cellModule hδ_m hk ⟨r, hr⟩
          hjm heven_j ⟨e⟩)).symm⟩
      have h0 : Module.finrank K
          (CellModule K δ m k →ₗ[TemperleyLieb K δ m]
            LocalizedLast K δ m (CellModule K δ (m + 2) j_val)) = 0 := by
        rw [(homCongrRightEquiv (localizedLastCellModuleEquiv K hδ2 m j_val).symm).finrank_eq]
        exact TauCeti.finrank_linearMap_eq_zero_of_isEmpty_linearEquiv hemp
      simp [Module.finrank_pi_fintype, h0]
  · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k_m2))

/-- Canonical `K`-linear equivalence between cell-module hom spaces before and after corner
localization at `pLast K δ m`. -/
noncomputable def homCellModuleEquivLocalizedLast {K : Type u} [Field K] {δ : K} {m : ℕ}
    (hδ : ∀ j ∈ Finset.Icc 1 (m + 2), qInt K δ j ≠ 0)
    (M : Type*) [AddCommGroup M] [Module K M]
    [Module (TemperleyLieb K δ (m + 2)) M] [IsScalarTower K (TemperleyLieb K δ (m + 2)) M]
    [FiniteDimensional K M] {k : ℕ} (hk : k ≤ m) (heven : Even (m - k)) :
    (CellModule K δ (m + 2) k →ₗ[TemperleyLieb K δ (m + 2)] M) ≃ₗ[K]
      (CellModule K δ m k →ₗ[TemperleyLieb K δ m] LocalizedLast K δ m M) := by
  have hδ2 : δ ≠ 0 := (isUnit_delta_of_hδ hδ).ne_zero
  have := finiteDimensional_linearMap_tl K δ (m + 2) k M
  have := finiteDimensional_linearMap_tl K δ m k (LocalizedLast K δ m M)
  have hinj := restrictToLocalizedLast_injective K hδ2 hk M
  have hdim := finrank_hom_cellModule_eq_localizedLast hδ M hk heven
  have hsurj :=
    surjective_of_injective_of_finrank_eq (restrictToLocalizedLast K hδ2 m k M) hinj hdim
  exact LinearEquiv.ofBijective (restrictToLocalizedLast K hδ2 m k M) ⟨hinj, hsurj⟩

end Localization

end TemperleyLiebRep
