/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Analytic.Germ

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Germ
import PaperLib.Analysis.AnalyticOMinimality.AnalyticGerm
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Analysis.Analytic.Uniqueness

/-!
# Real-Analytic Germ Rings and Denef–van den Dries Decomposition

Provides the real-analytic germ ring API backed by
`PaperLib.Analysis.AnalyticOMinimality.AnalyticGerm`:

1. Local ring and integral domain structure of `TauCeti.analyticGerms ℝ a`.
2. Real-analytic Noetherianity of `TauCeti.analyticGerms ℝ a` on `Fin n → ℝ` and
   `(Fin n → ℝ) × (Fin m → ℝ)`.
3. Parametric Hadamard factorization (`Real.exists_parametricHadamard`), Denef–van den Dries
   germ decomposition (`Real.exists_denefDries_germ_decomp`), and common nonsingular direction
   selection (`Real.exists_common_nonsingular_equiv`).

## Main declarations

* `Real.analyticGerms_isLocalRing`, `Real.analyticGerms_isDomain`,
  `Real.analyticGerms_isNoetherianRing`.
* `Real.exists_parametricHadamard`.
* `Real.exists_denefDries_germ_decomp`.
* `Real.exists_common_nonsingular_equiv`.

## References

* J. Denef and L. van den Dries, *p-adic and real subanalytic sets*, Ann. of Math. (2) 128
  (1988), 79–138, §4.2.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Real

/-! ### 1. Evaluation Homomorphism, Local Ring, and Integral Domain Structure -/

section LocalAndDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation at the base point `a` on the ring of real-analytic germs `TauCeti.analyticGerms ℝ a`.
-/
noncomputable def analyticGermsEval (a : E) : TauCeti.analyticGerms ℝ a →+* ℝ :=
  analyticGermEval a

@[simp]
theorem analyticGermsEval_ofAnalyticAt {a : E} (f : E → ℝ) (hf : AnalyticAt ℝ f a) :
    analyticGermsEval a (TauCeti.analyticGerms.ofAnalyticAt f hf) = f a :=
  analyticGermEval_ofAnalyticAt hf

theorem isUnit_analyticGerms_iff {a : E} {φ : TauCeti.analyticGerms ℝ a} :
    IsUnit φ ↔ analyticGermsEval a φ ≠ 0 :=
  isUnit_analyticGerm_iff

/-- `TauCeti.analyticGerms ℝ a` is a local ring whose maximal ideal consists of germs vanishing
at `a`. -/
theorem analyticGerms_isLocalRing (a : E) : IsLocalRing (TauCeti.analyticGerms ℝ a) :=
  isLocalRing_analyticGerms a

/-- `TauCeti.analyticGerms ℝ a` is an integral domain. -/
theorem analyticGerms_isDomain (a : E) : IsDomain (TauCeti.analyticGerms ℝ a) :=
  isDomain_analyticGerms a

end LocalAndDomain

/-! ### 2. Real-Analytic Noetherianity -/

section Noetherian

/-- Canonical continuous linear equivalence splitting `(Fin (n + 1) → ℝ)` into `(Fin n → ℝ) × ℝ`.
-/
@[expose] noncomputable def finSuccEquivProd (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin n → ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (Fin.init x, x (Fin.last n))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      map_add' := fun x y ↦ by ext i <;> simp [Fin.init]
      map_smul' := fun c x ↦ by ext i <;> simp [Fin.init]
      left_inv := fun x ↦ Fin.snoc_init_self x
      right_inv := fun ⟨x, t⟩ ↦ Prod.ext (by simp) (by simp) }

/-- The ring of real-analytic function germs `TauCeti.analyticGerms ℝ a` on `Fin n → ℝ` is
Noetherian. -/
theorem analyticGerms_isNoetherianRing :
    ∀ {n : ℕ} (a : Fin n → ℝ), IsNoetherianRing (TauCeti.analyticGerms ℝ a) :=
  fun a ↦ isNoetherianRing_analyticGerms a

/-- The ring of real-analytic function germs on `(Fin n → ℝ) × (Fin m → ℝ)` is Noetherian. -/
theorem analyticGerms_prod_isNoetherianRing {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ p) :=
  isNoetherianRing_analyticGerms p

end Noetherian

/-! ### 3. Parametric Hadamard, Germ Decomposition, and Common Nonsingular Directions -/

section ParametricHadamard

/-- **Parametric Hadamard's lemma** for real-analytic functions: near `(0, 0)`,
`f (x, y) - f (x, 0) = ∑ j, y j * g j (x, y)` with each `g j` real-analytic at `(0, 0)`. -/
theorem exists_parametricHadamard {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) :
    ∃ g : Fin m → (Fin n → ℝ) × (Fin m → ℝ) → ℝ,
      (∀ j, AnalyticAt ℝ (g j) (0, 0)) ∧
      ∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
        f p - f (p.1, 0) = ∑ j : Fin m, p.2 j * g j p := by
  obtain ⟨g, hg, hfac⟩ := exists_vertical_hadamard (y₀ := (0 : Fin m → ℝ)) hf
  exact ⟨g, hg, hfac.mono fun p hp ↦
    sub_eq_iff_eq_add'.mpr (by simpa only [Pi.zero_apply, sub_zero] using hp)⟩

/-- **Denef–van den Dries Germ Decomposition Lemma** (Denef–van den Dries 1988, §4.2):
Any nonzero real-analytic function `f (x, y)` at `(0, 0)` factors near `(0, 0)` as
`f (x, y) = ∑ k, a k x * u k (x, y)` with `K > 0`, `a k` analytic at `0`, `u k` analytic at
`(0, 0)`, such that for every `l : Fin K` and every `z : Fin K → ℝ` with `z l = 1`, the slice
`y ↦ ∑ k, z k * u k (0, y)` does not vanish identically near `0`. -/
theorem exists_denefDries_germ_decomp {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (0, 0))
    (hf0 : ¬ f =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ))] 0) :
    ∃ (K : ℕ) (_ : 0 < K) (a : Fin K → (Fin n → ℝ) → ℝ)
      (u : Fin K → (Fin n → ℝ) × (Fin m → ℝ) → ℝ),
      (∀ k, AnalyticAt ℝ (a k) 0) ∧
      (∀ k, AnalyticAt ℝ (u k) (0, 0)) ∧
      (∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
        f p = ∑ k : Fin K, a k p.1 * u k p) ∧
      (∀ (l : Fin K) (z : Fin K → ℝ), z l = 1 →
        ¬ (fun y : Fin m → ℝ ↦ ∑ k : Fin K, z k * u k (0, y)) =ᶠ[𝓝 (0 : Fin m → ℝ)] 0) := by
  classical
  obtain ⟨D, a₀, w, ha₀, hw, hfac, hnonvan⟩ := exists_multiIndex_noetherian_factorization hf
  let P : (Fin m → ℕ) → (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun α p ↦
    monomialEval 0 α p.2 + ∑ β ∈ multiIndicesEq m (D + 1), monomialEval 0 β p.2 * w β α p
  have hP_an : ∀ α, AnalyticAt ℝ (P α) (0, 0) := fun α ↦
    (analyticAt_monomialEval 0 α (0, 0)).add
      (Finset.analyticAt_fun_sum _ fun β _ ↦
        (analyticAt_monomialEval 0 β (0, 0)).mul (hw β α))
  let S' : Finset (Fin m → ℕ) := (multiIndicesLe m D).filter (fun α ↦ ¬ a₀ α =ᶠ[𝓝 0] 0)
  have hS'_sub : S' ⊆ multiIndicesLe m D := Finset.filter_subset _ _
  have hS'_ne : S'.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hall : ∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
        ∀ α ∈ multiIndicesLe m D, a₀ α p.1 = 0 := by
      refine (Finset.eventually_all _).2 fun α hα ↦ ?_
      have ha_zero : a₀ α =ᶠ[𝓝 (0 : Fin n → ℝ)] 0 := by
        by_contra hne
        have hmem : α ∈ S' := Finset.mem_filter.2 ⟨hα, hne⟩
        rw [h_empty] at hmem
        exact Finset.notMem_empty α hmem
      exact (continuous_fst.continuousAt
        (x := ((0 : Fin n → ℝ), (0 : Fin m → ℝ)))).tendsto.eventually ha_zero
    exact hf0 (by
      filter_upwards [hfac, hall] with p hp hallp
      rw [hp]
      exact Finset.sum_eq_zero fun α hα ↦ by rw [hallp α hα, zero_mul])
  let eS : Fin S'.card ≃ S' := S'.equivFin.symm
  refine ⟨S'.card, Finset.card_pos.mpr hS'_ne,
    fun k ↦ a₀ (eS k).val, fun k ↦ P (eS k).val,
    fun k ↦ ha₀ (eS k).val, fun k ↦ hP_an (eS k).val, ?_, ?_⟩
  · have hrest : ∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
        ∀ α ∈ multiIndicesLe m D \ S', a₀ α p.1 = 0 := by
      refine (Finset.eventually_all _).2 fun α hα ↦ ?_
      have ha_zero : a₀ α =ᶠ[𝓝 (0 : Fin n → ℝ)] 0 := by
        by_contra hne
        exact (Finset.mem_sdiff.1 hα).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hα).1, hne⟩)
      exact (continuous_fst.continuousAt
        (x := ((0 : Fin n → ℝ), (0 : Fin m → ℝ)))).tendsto.eventually ha_zero
    filter_upwards [hfac, hrest] with p hp hrestp
    rw [hp, ← Finset.sum_sdiff hS'_sub]
    have hzero_rest : ∑ α ∈ multiIndicesLe m D \ S', a₀ α p.1 * P α p = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by rw [hrestp α hα, zero_mul]
    rw [hzero_rest, zero_add, ← Finset.sum_coe_sort S', ← Equiv.sum_comp eS]
  · intro l z hzl
    let b : (Fin m → ℕ) → ℝ := fun α ↦ if h : α ∈ S' then z (eS.symm ⟨α, h⟩) else 0
    have hl_mem : (eS l).val ∈ multiIndicesLe m D := (Finset.mem_filter.1 (eS l).property).1
    have hb_ne : b (eS l).val ≠ 0 := by
      have : b (eS l).val = z l := by simp [b, (eS l).property]
      rw [this, hzl]
      exact one_ne_zero
    have hsum_eq : ∀ y : Fin m → ℝ,
        ∑ k : Fin S'.card, z k * P (eS k).val (0, y) =
          ∑ α ∈ multiIndicesLe m D, b α * P α (0, y) := fun y ↦ by
      rw [← Finset.sum_sdiff hS'_sub]
      have hzero_rest : ∑ α ∈ multiIndicesLe m D \ S', b α * P α (0, y) = 0 :=
        Finset.sum_eq_zero fun α hα ↦ by simp [b, (Finset.mem_sdiff.1 hα).2]
      rw [hzero_rest, zero_add, ← Finset.sum_coe_sort S', ← Equiv.sum_comp eS]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [b, (eS k).property]
    simp_rw [hsum_eq]
    refine hnonvan 0 b (fun β _ α _ ↦ ?_) ⟨(eS l).val, hl_mem, hb_ne⟩
    exact (hw β α).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

/-- **Common nonsingular direction** for a finite family of nonzero real-analytic functions at `0`
on `Fin (m + 1) → ℝ`: there is a continuous linear automorphism `A` making every vertical slice
`t ↦ h α (A (Fin.snoc 0 t))` have finite analytic order at `0`. -/
theorem exists_common_nonsingular_equiv {m : ℕ} {ι : Type*} [Finite ι]
    {h : ι → (Fin (m + 1) → ℝ) → ℝ} (hh : ∀ α, AnalyticAt ℝ (h α) 0)
    (hh0 : ∀ α, ¬ h α =ᶠ[𝓝 (0 : Fin (m + 1) → ℝ)] 0) :
    ∃ A : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ),
      ∀ α, ∃ d : ℕ, analyticOrderAt (fun t : ℝ ↦ h α (A (Fin.snoc 0 t))) 0 = d := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : IsDomain (TauCeti.analyticGerms ℝ (0 : Fin (m + 1) → ℝ)) := analyticGerms_isDomain 0
  let H : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ ∏ α : ι, h α y
  have hH_an : AnalyticAt ℝ H 0 := Finset.analyticAt_fun_prod Finset.univ fun α _ ↦ hh α
  have hH_ne : ¬ H =ᶠ[𝓝 (0 : Fin (m + 1) → ℝ)] 0 := by
    intro h0
    have hprod_eq : (∏ α : ι, TauCeti.analyticGerms.ofAnalyticAt (h α) (hh α)) =
        TauCeti.analyticGerms.ofAnalyticAt H hH_an := by
      apply Subtype.ext
      change (TauCeti.analyticGerms ℝ (0 : Fin (m + 1) → ℝ)).subtype
          (∏ α : ι, TauCeti.analyticGerms.ofAnalyticAt (h α) (hh α)) =
        (TauCeti.analyticGerms ℝ (0 : Fin (m + 1) → ℝ)).subtype
          (TauCeti.analyticGerms.ofAnalyticAt H hH_an)
      rw [map_prod]
      simp_rw [Subring.subtype_apply, TauCeti.analyticGerms.coe_ofAnalyticAt]
      change (∏ α : ι, Filter.Germ.coeRingHom (𝓝 0) (h α)) =
        Filter.Germ.coeRingHom (𝓝 0) H
      rw [← map_prod]
      exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ ↦ by simp [H])
    have hprod0 : (∏ α : ι, TauCeti.analyticGerms.ofAnalyticAt (h α) (hh α)) = 0 := by
      rw [hprod_eq, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr h0
    obtain ⟨α, _, hα0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    rw [Subtype.ext_iff, TauCeti.analyticGerms.coe_ofAnalyticAt, Subring.coe_zero,
      ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hα0
    exact hh0 α hα0
  let e := finSuccEquivProd m
  have hHe_an : AnalyticAt ℝ (H ∘ e.symm) (0, 0) :=
    hH_an.comp_of_eq (e.symm.analyticAt (0, 0)) (map_zero e.symm)
  have hHe_ne : ¬ (H ∘ e.symm) =ᶠ[𝓝 ((0 : Fin m → ℝ), (0 : ℝ))] 0 := fun h0 ↦
    hH_ne (by
      have ht : Tendsto e (𝓝 (0 : Fin (m + 1) → ℝ)) (𝓝 ((0 : Fin m → ℝ), (0 : ℝ))) := by
        simpa only [map_zero, Prod.zero_eq_mk] using e.continuous.tendsto 0
      filter_upwards [ht.eventually h0] with y hy
      simpa [e.symm_apply_apply] using hy)
  obtain ⟨L, q, hLq, hord⟩ := hHe_an.exists_continuousLinearEquiv_analyticOrderAt_ne_top hHe_ne
  have hq0 : q = (0, 0) := L.injective (hLq.trans (map_zero L).symm)
  subst hq0
  let A : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := e.trans (L.trans e.symm)
  refine ⟨A, fun α ↦ ?_⟩
  have hslice_ne : analyticOrderAt (fun t : ℝ ↦ h α (A (Fin.snoc 0 t))) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro hα_van
    apply hord
    rw [analyticOrderAt_eq_top]
    filter_upwards [hα_van] with t ht
    have hAt : e.symm (L (0, t)) = A (Fin.snoc 0 t) := by
      have he_snoc : e (Fin.snoc (0 : Fin m → ℝ) t) = (0, t) :=
        Prod.ext (by simp [e, finSuccEquivProd]) (by simp [e, finSuccEquivProd])
      simp [A, he_snoc]
    change (∏ β : ι, h β (e.symm (L (0, t)))) = 0
    rw [hAt]
    exact Finset.prod_eq_zero (Finset.mem_univ α) ht
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hslice_ne
  exact ⟨d, hd.symm⟩

end ParametricHadamard

end Real
