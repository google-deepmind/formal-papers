module

public import PaperLib.Combinatorics.Quiver.Coalgebra.Pointed
public import PaperLib.Combinatorics.Quiver.Coalgebra.PathEmbedding
import Mathlib.Algebra.DirectSum.Module

/-!
# Chin–Montgomery Admissible Path Coalgebra Embedding

This module proves the Chin–Montgomery embedding theorem for pointed coalgebras: every pointed
coalgebra `C` over a field `K` admits an injective coalgebra morphism into the path coalgebra
`PathCoalgebra K (GroupLike K C)` of its Gabriel quiver whose image is an admissible subcoalgebra.

The path-concatenation primitives, dual-idempotent bicomodule decomposition, Gabriel quiver, and
degree-`1` arrow map `f₁` are built in `PaperLib.Combinatorics.Quiver.Coalgebra.PathEmbedding`;
this file constructs the recursive higher-degree maps `F_n`, proves their comultiplication and
filtration-vanishing identities, assembles the global coalgebra embedding `F`, establishes
injectivity via the Heyneman–Radford theorem, and verifies admissibility together with a concrete
rational witness on `TauCeti.LineQuiver 2`.

## Main results

- `Quiver.PathCoalgebra.exists_admissible_pathCoalgebra_embedding`: Chin–Montgomery embedding
  theorem — every pointed `K`-coalgebra `C` embeds into the path coalgebra of a quiver on
  `GroupLike K C` as an admissible subcoalgebra.
- `Quiver.PathCoalgebra.lineQuiver_two_admissible_witness_rat`: concrete rational witness on
  `TauCeti.LineQuiver 2` separating the admissible subcoalgebra `⊤` from the non-admissible
  coradical `vertexSubcoalgebra`.

## References

- W. Chin, S. Montgomery, *Basic coalgebras*, AMS/IP Stud. Adv. Math. **4** (1997), 41–47.
- D. Simson, *Coalgebras, comodules, pseudocompact algebras and tame comodule type*,
  Colloq. Math. **90** (2001), 101–150.
* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct
open Coalgebra

namespace Quiver.PathCoalgebra

section ChinMontgomery

universe u v

variable {K : Type u} [Field K]
variable {C : Type v} [AddCommGroup C] [Module K C] [Coalgebra K C]

private noncomputable def concatL (D : PointedDecomposition K C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    PathCoalgebra K (GroupLike K C) ⊗[K] PathCoalgebra K (GroupLike K C) →ₗ[K]
      PathCoalgebra K (GroupLike K C) :=
  let _ := Classical.decEq (GroupLike K C)
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  TensorProduct.lift (pathConcat (K := K))

private lemma concatL_tmul (D : PointedDecomposition K C) [DecidableEq (GroupLike K C)]
    (x y : @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    concatL D (x ⊗ₜ[K] y) = pathConcat (K := K) x y := by
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only [concatL]
  rw [TensorProduct.lift.tmul]
  convert rfl

private noncomputable def Fn (D : PointedDecomposition K C) :
    ℕ → C →ₗ[K] @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver
  | 0 => D.F0
  | 1 => D.f₁
  | n + 2 => concatL D ∘ₗ TensorProduct.map D.f₁ (Fn D (n + 1)) ∘ₗ D.Δbar

private lemma Fn_zero (D : PointedDecomposition K C) : Fn D 0 = D.F0 := rfl

private lemma Fn_one (D : PointedDecomposition K C) : Fn D 1 = D.f₁ := rfl

private lemma Fn_succ_succ (D : PointedDecomposition K C) (n : ℕ) :
    Fn D (n + 2) = concatL D ∘ₗ TensorProduct.map D.f₁ (Fn D (n + 1)) ∘ₗ D.Δbar := rfl

private lemma Fn_comp_p₀ (D : PointedDecomposition K C) (n : ℕ) :
    Fn D (n + 1) ∘ₗ D.p₀ = 0 := by
  cases n with
  | zero => exact D.f₁_comp_p₀
  | succ m =>
    rw [Fn_succ_succ, LinearMap.comp_assoc, LinearMap.comp_assoc, D.Δbar_comp_p₀,
      LinearMap.comp_zero, LinearMap.comp_zero]

private lemma Fn_comp_pI (D : PointedDecomposition K C) (n : ℕ) :
    Fn D (n + 1) ∘ₗ D.pI = Fn D (n + 1) := LinearMap.ext fun x ↦ by
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  have h0 : Fn D (n + 1) (D.p₀ x) = 0 := LinearMap.congr_fun (Fn_comp_p₀ D n) x
  simp only [LinearMap.comp_apply, PointedDecomposition.pI_def, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub, h0, sub_zero]

private lemma Fn_mem_grade (D : PointedDecomposition K C) (n : ℕ) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    Fn D n x ∈ grade K (GroupLike K C) n := by
  let _ := Classical.decEq (GroupLike K C)
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  induction n generalizing x with
  | zero =>
    rw [Fn_zero, D.F0_apply, ← range_vertexIncl]; exact ⟨D.retract x, rfl⟩
  | succ n ih =>
    cases n with
    | zero => exact D.f₁_mem_grade_one x
    | succ m =>
      rw [Fn_succ_succ, LinearMap.comp_apply, LinearMap.comp_apply]
      have hmem : ∀ t : C ⊗[K] C, concatL D (TensorProduct.map D.f₁ (Fn D (m + 1)) t) ∈
          grade K (GroupLike K C) (m + 2) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul u v =>
          rw [TensorProduct.map_tmul, concatL_tmul]
          rw [show m + 2 = 1 + (m + 1) by omega]
          exact pathConcat_mem_grade (D.f₁_mem_grade_one u) (ih v)
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      exact hmem (D.Δbar x)

private lemma Fn_vanish (D : PointedDecomposition K C) (m n : ℕ) (hmn : m < n)
    (x : C) (hx : x ∈ Coalgebra.coradicalFiltration K C m) : Fn D n x = 0 := by
  induction m generalizing n x with
  | zero =>
    cases n with
    | zero => exact absurd hmn (Nat.lt_irrefl 0)
    | succ k =>
      have hx0 : x ∈ (Coalgebra.coradical K C).toSubmodule := by
        rwa [Coalgebra.coradicalFiltration_zero] at hx
      have hpIx : D.pI x = 0 := LinearMap.mem_ker.mp (by rw [D.ker_pI]; exact hx0)
      have h1 := LinearMap.congr_fun (Fn_comp_pI D k) x
      simp only [LinearMap.comp_apply, hpIx, map_zero] at h1
      exact h1.symm
  | succ m ih =>
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ r =>
        have hmr : m < r + 1 := by omega
        have hx_wedge : x ∈ Coalgebra.wedge (Coalgebra.coradical K C).toSubmodule
            (Coalgebra.coradicalFiltration K C m).toSubmodule := by
          have hleft : Coalgebra.coradicalFiltration K C (m + 1) =
              (Coalgebra.coradical K C).wedge (Coalgebra.coradicalFiltration K C m) := by
            clear hx hmr hmn ih
            induction m with
            | zero => rw [Coalgebra.coradicalFiltration_succ, Coalgebra.coradicalFiltration_zero]
            | succ j ihj =>
              rw [Coalgebra.coradicalFiltration_succ, ihj, TauCeti.Subcoalgebra.wedge_assoc,
                ← Coalgebra.coradicalFiltration_succ, ihj]
          rw [hleft] at hx
          change x ∈ ((Coalgebra.coradical K C).wedge
            (Coalgebra.coradicalFiltration K C m)).toSubmodule at hx
          rwa [TauCeti.Subcoalgebra.wedge_toSubmodule] at hx
        rw [Coalgebra.wedge_eq_comap_comul, Submodule.mem_comap] at hx_wedge
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx_wedge
        have hkill_u : TensorProduct.map D.pI D.pI u = 0 := by
          obtain ⟨w, rfl⟩ := hu
          rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
          have h0 : D.pI ∘ₗ (Coalgebra.coradical K C).toSubmodule.subtype = 0 := by
            ext y
            exact LinearMap.mem_ker.mp
              (show (y : C) ∈ LinearMap.ker D.pI by rw [D.ker_pI]; exact y.property)
          rw [h0, TensorProduct.map_zero_left, LinearMap.zero_apply]
        have hΔx : D.Δbar x = TensorProduct.map D.pI D.pI v := by
          rw [PointedDecomposition.Δbar_def, LinearMap.comp_apply, ← huv, map_add, hkill_u,
            zero_add]
        obtain ⟨w, rfl⟩ := hv
        rw [Fn_succ_succ, LinearMap.comp_apply, LinearMap.comp_apply, hΔx,
          LinearMap.lTensor_def,
          ← LinearMap.comp_apply (f := TensorProduct.map D.f₁ (Fn D (r + 1))),
          ← TensorProduct.map_comp, D.f₁_comp_pI, Fn_comp_pI D r,
          ← LinearMap.comp_apply (f := TensorProduct.map D.f₁ (Fn D (r + 1))),
          ← TensorProduct.map_comp]
        have h0 : Fn D (r + 1) ∘ₗ
            (Coalgebra.coradicalFiltration K C m).toSubmodule.subtype = 0 := by
          ext y; exact ih (r + 1) hmr y.val y.property
        rw [h0, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]

private lemma exists_finset_L_rTensor_sum (D : PointedDecomposition K C) (w : C ⊗[K] C) :
    ∃ S₀ : Finset (GroupLike K C),
      (∀ a, a ∉ S₀ → (D.L a).rTensor C w = 0) ∧ ∑ a ∈ S₀, (D.L a).rTensor C w = w := by
  classical
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    refine ⟨(D.lam₀ u).support, fun a ha ↦ ?_, ?_⟩
    · have h0 : D.L a u = 0 := by
        simpa [D.lam₀_apply] using Finsupp.notMem_support_iff.mp ha
      rw [LinearMap.rTensor_tmul, h0, TensorProduct.zero_tmul]
    · simp_rw [LinearMap.rTensor_tmul]
      rw [← TensorProduct.sum_tmul, D.sum_L]
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨S₁, hS₁0, hS₁⟩ := h₁
    obtain ⟨S₂, hS₂0, hS₂⟩ := h₂
    refine ⟨S₁ ∪ S₂, fun a ha ↦ by
      rw [map_add, hS₁0 a (fun h ↦ ha (Finset.mem_union_left _ h)),
        hS₂0 a (fun h ↦ ha (Finset.mem_union_right _ h)), add_zero], ?_⟩
    simp_rw [map_add, Finset.sum_add_distrib]
    rw [(Finset.sum_subset Finset.subset_union_left fun a _ ha ↦ hS₁0 a ha).symm,
      (Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ hS₂0 a ha).symm, hS₁, hS₂]

private lemma exists_finset_L_lTensor_sum (D : PointedDecomposition K C) (w : C ⊗[K] C) :
    ∃ S₀ : Finset (GroupLike K C),
      (∀ c, c ∉ S₀ → (D.L c).lTensor C w = 0) ∧ ∑ c ∈ S₀, (D.L c).lTensor C w = w := by
  classical
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    refine ⟨(D.lam₀ v).support, fun c hc ↦ ?_, ?_⟩
    · have h0 : D.L c v = 0 := by
        simpa [D.lam₀_apply] using Finsupp.notMem_support_iff.mp hc
      rw [LinearMap.lTensor_tmul, h0, TensorProduct.tmul_zero]
    · simp_rw [LinearMap.lTensor_tmul]
      rw [← TensorProduct.tmul_sum, D.sum_L]
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨S₁, hS₁0, hS₁⟩ := h₁
    obtain ⟨S₂, hS₂0, hS₂⟩ := h₂
    refine ⟨S₁ ∪ S₂, fun c hc ↦ by
      rw [map_add, hS₁0 c (fun h ↦ hc (Finset.mem_union_left _ h)),
        hS₂0 c (fun h ↦ hc (Finset.mem_union_right _ h)), add_zero], ?_⟩
    simp_rw [map_add, Finset.sum_add_distrib]
    rw [(Finset.sum_subset Finset.subset_union_left fun c _ hc ↦ hS₁0 c hc).symm,
      (Finset.sum_subset Finset.subset_union_right fun c _ hc ↦ hS₂0 c hc).symm, hS₁, hS₂]

private lemma leftStart_Fn_succ_succ (D : PointedDecomposition K C) (m : ℕ) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    leftStart (K := K) (concatL D (TensorProduct.map D.f₁ (Fn D (m + 1)) (D.Δbar x))) =
      TensorProduct.map D.F0 (Fn D (m + 2)) (Coalgebra.comul (R := K) x) := by
  classical
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  have hLa : ∀ (a : GroupLike K C) (w : C ⊗[K] C),
      leftStart (K := K) (concatL D (TensorProduct.map D.f₁ (Fn D (m + 1)) ((D.L a).rTensor C w))) =
        ofVertex K a ⊗ₜ[K]
          concatL D (TensorProduct.map D.f₁ (Fn D (m + 1)) ((D.L a).rTensor C w)) := fun a w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, concatL_tmul]
      rw [D.f₁_L a u]
      simp only [map_sum, LinearMap.sum_apply, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [D.fab_apply, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [map_sum, LinearMap.sum_apply, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_smul, TensorProduct.tmul_smul,
        leftStart_pathConcat_ofArrow]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, TensorProduct.tmul_add, hw₁, hw₂]
  have hS : ∀ a, a ∉ (D.lam₀ x).support → (D.L a).rTensor C (D.Δbar x) = 0 := fun a ha ↦ by
    have h1 := LinearMap.congr_fun (D.L_rTensor_Δbar a) x
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
    rw [Finsupp.notMem_support_iff, D.lam₀_apply] at ha
    rw [ha, map_zero]
  obtain ⟨S₀, hS₀0, hS₀⟩ := exists_finset_L_rTensor_sum D (D.Δbar x)
  have hsum_t : ∑ a ∈ (D.lam₀ x).support, (D.L a).rTensor C (D.Δbar x) = D.Δbar x := by
    have h1 : ∑ a ∈ (D.lam₀ x).support, (D.L a).rTensor C (D.Δbar x) =
        ∑ a ∈ (D.lam₀ x).support ∪ S₀, (D.L a).rTensor C (D.Δbar x) :=
      Finset.sum_subset Finset.subset_union_left fun a _ ha ↦ hS a ha
    have h2 : ∑ a ∈ S₀, (D.L a).rTensor C (D.Δbar x) =
        ∑ a ∈ (D.lam₀ x).support ∪ S₀, (D.L a).rTensor C (D.Δbar x) :=
      Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ hS₀0 a ha
    rw [h1, ← h2, hS₀]
  conv_lhs => rw [← hsum_t, map_sum, map_sum, map_sum]
  rw [D.F0_tensor_comul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hLa a (D.Δbar x)]
  have h1 := LinearMap.congr_fun (D.L_rTensor_Δbar a) x
  simp only [LinearMap.comp_apply] at h1
  rw [h1]; rfl

private lemma comul_Fn_term_zero_right (D : PointedDecomposition K C) (m : ℕ) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
      ((TensorProduct.assoc K _ _ _).symm
        (TensorProduct.map D.f₁
          (TensorProduct.map D.F0 (Fn D (m + 1)) ∘ₗ Coalgebra.comul (R := K)) (D.Δbar x))) =
      TensorProduct.map (Fn D 1) (Fn D (m + 1)) (Coalgebra.comul (R := K) x) := by
  classical
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  have hpt : ∀ (u v : C),
      ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
        ((TensorProduct.assoc K _ _ _).symm
          (D.f₁ u ⊗ₜ[K] TensorProduct.map D.F0 (Fn D (m + 1)) (Coalgebra.comul (R := K) v))) =
        ∑ c ∈ (D.lam₀ v).support, D.f₁ (D.R c u) ⊗ₜ[K] Fn D (m + 1) (D.L c v) := fun u v ↦ by
    rw [D.F0_tensor_comul, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, concatL_tmul,
      D.pathConcat_f₁_ofVertex]
  have hfor_c : ∀ (c : GroupLike K C) (z : C ⊗[K] C),
      ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
        ((TensorProduct.assoc K _ _ _).symm
          (TensorProduct.map D.f₁
            (TensorProduct.map D.F0 (Fn D (m + 1)) ∘ₗ Coalgebra.comul (R := K))
            ((D.L c).lTensor C z))) =
        TensorProduct.map (D.f₁ ∘ₗ D.R c) (Fn D (m + 1) ∘ₗ D.L c) z := fun c z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply]
      rw [hpt u (D.L c v)]
      have hsup : (D.lam₀ (D.L c v)).support ⊆ {c} := fun c' hc' ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        rw [Finsupp.mem_support_iff, D.lam₀_apply] at hc'
        have h0 := LinearMap.congr_fun (D.L_comp_L c' c) v
        simp only [LinearMap.comp_apply, hne, ↓reduceIte, LinearMap.zero_apply] at h0
        exact hc' h0
      rw [Finset.sum_subset hsup (fun c' _ hnot ↦ by
        rw [Finsupp.notMem_support_iff, D.lam₀_apply] at hnot
        rw [hnot, map_zero, TensorProduct.tmul_zero]), Finset.sum_singleton]
      have hcc := LinearMap.congr_fun (D.L_comp_L c c) v
      simp only [LinearMap.comp_apply, ↓reduceIte] at hcc
      rw [hcc]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  obtain ⟨S, _, hSsum⟩ := exists_finset_L_lTensor_sum D (D.Δbar x)
  have hcollapse : ∀ c : GroupLike K C,
      TensorProduct.map (D.f₁ ∘ₗ D.R c) (Fn D (m + 1) ∘ₗ D.L c) (D.Δbar x) =
        TensorProduct.map D.f₁ (Fn D (m + 1)) ((D.L c).lTensor C (D.Δbar x)) := fun c ↦ by
    have h1 : TensorProduct.map (D.f₁ ∘ₗ D.R c) (Fn D (m + 1) ∘ₗ D.L c) =
        TensorProduct.map D.f₁ (Fn D (m + 1)) ∘ₗ (D.R c).rTensor C ∘ₗ (D.L c).lTensor C := by
      simp only [LinearMap.rTensor_def, LinearMap.lTensor_def, ← TensorProduct.map_comp,
        LinearMap.id_comp, LinearMap.comp_id]
    have h2 : ((D.R c).rTensor C ∘ₗ (D.L c).lTensor C) (D.Δbar x) =
        (D.L c).lTensor C (D.Δbar x) := by
      have hsw : (D.R c).rTensor C ∘ₗ (D.L c).lTensor C =
          (D.L c).lTensor C ∘ₗ (D.R c).rTensor C := by
        simp only [LinearMap.lTensor_def, LinearMap.rTensor_def, ← TensorProduct.map_comp,
          LinearMap.id_comp, LinearMap.comp_id]
      rw [hsw, LinearMap.comp_apply]
      have hrl := LinearMap.congr_fun (D.R_rTensor_Δbar_eq_L_lTensor_Δbar c) x
      simp only [LinearMap.comp_apply] at hrl
      rw [hrl, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, D.L_comp_L]
      simp
    rw [h1, LinearMap.comp_apply, h2]
  have hstep :
      ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
        ((TensorProduct.assoc K _ _ _).symm
          (TensorProduct.map D.f₁
            (TensorProduct.map D.F0 (Fn D (m + 1)) ∘ₗ Coalgebra.comul (R := K)) (D.Δbar x))) =
        TensorProduct.map D.f₁ (Fn D (m + 1)) (D.Δbar x) := by
    conv_lhs => rw [← hSsum, map_sum, map_sum, map_sum]
    rw [Finset.sum_congr rfl fun c _ ↦ hfor_c c (D.Δbar x)]
    simp_rw [hcollapse, ← map_sum, hSsum]
  rw [hstep, PointedDecomposition.Δbar_def, LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, D.f₁_comp_pI, Fn_comp_pI D m]
  rfl

private lemma comul_Fn_term_left_zero (D : PointedDecomposition K C) (i' : ℕ) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
      ((TensorProduct.assoc K _ _ _).symm
        (TensorProduct.map D.f₁
          (TensorProduct.map (Fn D (i' + 1)) D.F0 ∘ₗ Coalgebra.comul (R := K)) (D.Δbar x))) =
      TensorProduct.map (Fn D (i' + 2)) D.F0 (Coalgebra.comul (R := K) x) := by
  classical
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  have hpt : ∀ (u v : C),
      ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
        ((TensorProduct.assoc K _ _ _).symm
          (D.f₁ u ⊗ₜ[K] TensorProduct.map (Fn D (i' + 1)) D.F0 (Coalgebra.comul (R := K) v))) =
        ∑ b ∈ (D.ρ₀ v).support,
          pathConcat (K := K) (D.f₁ u) (Fn D (i' + 1) (D.R b v)) ⊗ₜ[K] ofVertex K b := fun u v ↦ by
    rw [D.tensor_F0_comul, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, concatL_tmul]
  have hfor_b : ∀ (b : GroupLike K C) (z : C ⊗[K] C),
      ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
        ((TensorProduct.assoc K _ _ _).symm
          (TensorProduct.map D.f₁
            (TensorProduct.map (Fn D (i' + 1)) D.F0 ∘ₗ Coalgebra.comul (R := K))
            ((D.R b).lTensor C z))) =
        concatL D (TensorProduct.map D.f₁ (Fn D (i' + 1)) ((D.R b).lTensor C z)) ⊗ₜ[K]
          ofVertex K b := fun b z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply]
      rw [hpt u (D.R b v)]
      have hsup : (D.ρ₀ (D.R b v)).support ⊆ {b} := fun b' hb' ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        rw [Finsupp.mem_support_iff, D.ρ₀_apply] at hb'
        have h0 := LinearMap.congr_fun (D.R_comp_R b' b) v
        simp only [LinearMap.comp_apply, hne, ↓reduceIte, LinearMap.zero_apply] at h0
        exact hb' h0
      rw [Finset.sum_subset hsup (fun b' _ hnot ↦ by
        rw [Finsupp.notMem_support_iff, D.ρ₀_apply] at hnot
        rw [hnot, map_zero, map_zero, TensorProduct.zero_tmul]), Finset.sum_singleton]
      have hbb := LinearMap.congr_fun (D.R_comp_R b b) v
      simp only [LinearMap.comp_apply, ↓reduceIte] at hbb
      rw [hbb, concatL_tmul]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  have hsum_R_Δ : ∑ b ∈ (D.ρ₀ x).support, (D.R b).lTensor C (D.Δbar x) = D.Δbar x := by
    have h1 : ∀ b, (D.R b).lTensor C (D.Δbar x) = D.Δbar (D.R b x) := fun b ↦
      LinearMap.congr_fun (D.R_lTensor_Δbar b) x
    simp_rw [h1, ← map_sum, D.sum_R]
  conv_lhs => rw [← hsum_R_Δ, map_sum, map_sum, map_sum]
  rw [D.tensor_F0_comul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hfor_b b (D.Δbar x)]
  have h1 := LinearMap.congr_fun (D.R_lTensor_Δbar b) x
  simp only [LinearMap.comp_apply] at h1
  rw [h1]; rfl

private lemma comul_Fn_term_pos_pos (D : PointedDecomposition K C) (i' j' : ℕ) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
      ((TensorProduct.assoc K _ _ _).symm
        (TensorProduct.map D.f₁
          (TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1)) ∘ₗ Coalgebra.comul (R := K))
          (D.Δbar x))) =
      TensorProduct.map (Fn D (i' + 2)) (Fn D (j' + 1)) (Coalgebra.comul (R := K) x) := by
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  have hfac : TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1)) ∘ₗ Coalgebra.comul (R := K) =
      TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1)) ∘ₗ D.Δbar := by
    rw [D.Δbar_def]
    simp only [← LinearMap.comp_assoc, ← TensorProduct.map_comp, Fn_comp_pI]
  rw [hfac]
  have hmain : (concatL D).rTensor (PathCoalgebra K (GroupLike K C)) ∘ₗ
      (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ
      TensorProduct.map D.f₁ (TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1)) ∘ₗ D.Δbar) ∘ₗ
      D.Δbar =
      TensorProduct.map (Fn D (i' + 2)) (Fn D (j' + 1)) ∘ₗ D.Δbar := by
    have h1 : TensorProduct.map D.f₁
        (TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1)) ∘ₗ D.Δbar) =
        TensorProduct.map D.f₁ (TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1))) ∘ₗ
          D.Δbar.lTensor C := by
      rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [h1, LinearMap.comp_assoc, ← D.Δbar_coassoc]
    have hnat : (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.map D.f₁ (TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1))) ∘ₗ
          (TensorProduct.assoc K C C C).toLinearMap =
        TensorProduct.map (TensorProduct.map D.f₁ (Fn D (i' + 1))) (Fn D (j' + 1)) := by
      refine TensorProduct.ext' fun t z ↦ ?_
      induction t using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add t₁ t₂ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
    have hstep1 :
        (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ
          TensorProduct.map D.f₁ (TensorProduct.map (Fn D (i' + 1)) (Fn D (j' + 1))) ∘ₗ
            (TensorProduct.assoc K C C C).toLinearMap ∘ₗ D.Δbar.rTensor C ∘ₗ D.Δbar =
        TensorProduct.map (TensorProduct.map D.f₁ (Fn D (i' + 1))) (Fn D (j' + 1)) ∘ₗ
          D.Δbar.rTensor C ∘ₗ D.Δbar :=
      LinearMap.ext fun t ↦ LinearMap.congr_fun hnat ((D.Δbar.rTensor C ∘ₗ D.Δbar) t)
    rw [hstep1, LinearMap.rTensor_def, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.rTensor_def, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
      LinearMap.comp_id, LinearMap.comp_assoc]
    rfl
  have hev := LinearMap.congr_fun hmain x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hev
  rw [hev, PointedDecomposition.Δbar_def, LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, Fn_comp_pI D (i' + 1), Fn_comp_pI D j']

private lemma comul_Fn (D : PointedDecomposition K C) (n : ℕ) (x : C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    Coalgebra.comul (R := K) (Fn D n x) =
      ∑ ij ∈ Finset.antidiagonal n,
        TensorProduct.map (Fn D ij.1) (Fn D ij.2) (Coalgebra.comul (R := K) x) := by
  classical
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  induction n generalizing x with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Fn_zero, D.F0_def]
    exact (CoalgHomClass.map_comp_comul_apply
      ((vertexIncl K (GroupLike K C)).comp D.retract) x).symm
  | succ n ih =>
    cases n with
    | zero =>
      rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero,
        Finset.map_singleton, Finset.sum_singleton]
      exact D.comul_f₁ x
    | succ m =>
      have hFsucc : Fn D (m + 2) x =
          concatL D (TensorProduct.map D.f₁ (Fn D (m + 1)) (D.Δbar x)) := rfl
      have hcomul_step : ∀ t : C ⊗[K] C,
          Coalgebra.comul (R := K) (concatL D (TensorProduct.map D.f₁ (Fn D (m + 1)) t)) =
            leftStart (K := K) (concatL D (TensorProduct.map D.f₁ (Fn D (m + 1)) t)) +
              ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
                ((TensorProduct.assoc K _ _ _).symm
                  (TensorProduct.map D.f₁ (Coalgebra.comul (R := K) ∘ₗ Fn D (m + 1)) t)) :=
        fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul u v =>
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, concatL_tmul]
            rw [D.comul_pathConcat_f₁]
            congr 1
            have hlin : ∀ z : PathCoalgebra K (GroupLike K C) ⊗[K]
                PathCoalgebra K (GroupLike K C),
                (pathConcat (K := K) (D.f₁ u)).rTensor (PathCoalgebra K (GroupLike K C)) z =
                  (concatL D).rTensor (PathCoalgebra K (GroupLike K C))
                    ((TensorProduct.assoc K _ _ _).symm (D.f₁ u ⊗ₜ[K] z)) := fun z ↦ by
              induction z using TensorProduct.inductionOn with
              | tmul z₁ z₂ =>
                rw [LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
                  concatL_tmul]
              | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
            exact hlin (Coalgebra.comul (R := K) (Fn D (m + 1) v))
          | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      rw [hFsucc, hcomul_step (D.Δbar x), leftStart_Fn_succ_succ D m x]
      have hcomp_ih : Coalgebra.comul (R := K) ∘ₗ Fn D (m + 1) =
          ∑ ij ∈ Finset.antidiagonal (m + 1),
            TensorProduct.map (Fn D ij.1) (Fn D ij.2) ∘ₗ Coalgebra.comul (R := K) :=
        LinearMap.ext fun y ↦ by simpa [LinearMap.sum_apply] using ih y
      have hterm2 :
          ((concatL D).rTensor (PathCoalgebra K (GroupLike K C)))
            ((TensorProduct.assoc K _ _ _).symm
              (TensorProduct.map D.f₁ (Coalgebra.comul (R := K) ∘ₗ Fn D (m + 1)) (D.Δbar x))) =
            ∑ ij ∈ Finset.antidiagonal (m + 1),
              TensorProduct.map (Fn D (ij.1 + 1)) (Fn D ij.2) (Coalgebra.comul (R := K) x) := by
        rw [hcomp_ih]
        have hmap_sum : TensorProduct.map D.f₁
            (∑ ij ∈ Finset.antidiagonal (m + 1),
              TensorProduct.map (Fn D ij.1) (Fn D ij.2) ∘ₗ Coalgebra.comul (R := K)) =
            ∑ ij ∈ Finset.antidiagonal (m + 1),
              TensorProduct.map D.f₁ (TensorProduct.map (Fn D ij.1) (Fn D ij.2) ∘ₗ
                Coalgebra.comul (R := K)) := by
          refine TensorProduct.ext' fun u v ↦ ?_
          simp [TensorProduct.tmul_sum]
        rw [hmap_sum, LinearMap.sum_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hsum_ij : ij.1 + ij.2 = m + 1 := Finset.mem_antidiagonal.mp hij
        rcases ij with ⟨i, j⟩
        dsimp only at hsum_ij ⊢
        cases i with
        | zero =>
          have hjm : j = m + 1 := by omega
          subst hjm
          exact comul_Fn_term_zero_right D m x
        | succ i' =>
          cases j with
          | zero => exact comul_Fn_term_left_zero D i' x
          | succ j' => exact comul_Fn_term_pos_pos D i' j' x
      rw [hterm2]
      conv_rhs => rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
      rfl

private lemma exists_coradicalFiltration_degree (x : C) :
    ∃ N : ℕ, x ∈ Coalgebra.coradicalFiltration K C N := by
  have hmem : x ∈ ⨆ N : ℕ, Coalgebra.coradicalFiltration K C N :=
    (Coalgebra.iSup_coradicalFiltration_eq_top K C).symm ▸ trivial
  exact (TauCeti.Subcoalgebra.mem_iSup_of_directed
    (fun a b ↦ ⟨max a b, Coalgebra.coradicalFiltration_mono K C (le_max_left a b),
      Coalgebra.coradicalFiltration_mono K C (le_max_right a b)⟩)).mp hmem

private noncomputable def embeddingFun (D : PointedDecomposition K C) (x : C) :
    @PathCoalgebra K (GroupLike K C) _ D.gabrielQuiver :=
  ∑ n ∈ Finset.range ((exists_coradicalFiltration_degree (K := K) x).choose + 1), Fn D n x

private lemma embeddingFun_eq_sum (D : PointedDecomposition K C) (x : C) (N : ℕ)
    (hN : x ∈ Coalgebra.coradicalFiltration K C N) :
    embeddingFun D x = ∑ n ∈ Finset.range (N + 1), Fn D n x := by
  let M := (exists_coradicalFiltration_degree (K := K) x).choose
  have hM : x ∈ Coalgebra.coradicalFiltration K C M :=
    (exists_coradicalFiltration_degree (K := K) x).choose_spec
  let K' := max M N
  trans ∑ n ∈ Finset.range (K' + 1), Fn D n x
  · exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left M N)))
      fun n _ hn ↦ Fn_vanish D M n (by rw [Finset.mem_range] at hn; omega) x hM
  · exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right M N)))
      fun n _ hn ↦ Fn_vanish D N n (by rw [Finset.mem_range] at hn; omega) x hN).symm

private noncomputable def embeddingCoalgHom (D : PointedDecomposition K C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    C →ₗc[K] PathCoalgebra K (GroupLike K C) :=
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  let FLin : C →ₗ[K] PathCoalgebra K (GroupLike K C) :=
    { toFun := embeddingFun D
      map_add' := fun x y ↦ by
        obtain ⟨Nx, hNx⟩ := exists_coradicalFiltration_degree (K := K) x
        obtain ⟨Ny, hNy⟩ := exists_coradicalFiltration_degree (K := K) y
        let N := max Nx Ny
        have hxN : x ∈ Coalgebra.coradicalFiltration K C N :=
          Coalgebra.coradicalFiltration_mono K C (le_max_left Nx Ny) hNx
        have hyN : y ∈ Coalgebra.coradicalFiltration K C N :=
          Coalgebra.coradicalFiltration_mono K C (le_max_right Nx Ny) hNy
        rw [embeddingFun_eq_sum D (x + y) N (add_mem hxN hyN),
          embeddingFun_eq_sum D x N hxN, embeddingFun_eq_sum D y N hyN]
        simp_rw [map_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        obtain ⟨N, hN⟩ := exists_coradicalFiltration_degree (K := K) x
        rw [embeddingFun_eq_sum D (r • x) N (SMulMemClass.smul_mem r hN),
          embeddingFun_eq_sum D x N hN]
        simp_rw [map_smul, Finset.smul_sum, RingHom.id_apply] }
  { toLinearMap := FLin
    counit_comp := LinearMap.ext fun x ↦ by
      obtain ⟨N, hN⟩ := exists_coradicalFiltration_degree (K := K) x
      rw [LinearMap.comp_apply]
      change Coalgebra.counit (R := K) (embeddingFun D x) = Coalgebra.counit (R := K) x
      rw [embeddingFun_eq_sum D x N hN, map_sum, Finset.sum_eq_single 0]
      · rw [Fn_zero, D.F0_apply]
        rw [CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
      · intro n _ hn0
        have hmem : Fn D n x ∈ grade K (GroupLike K C) n := Fn_mem_grade D n x
        have hc0 : ∀ z ∈ grade K (GroupLike K C) n, Coalgebra.counit (R := K) z = 0 := fun z hz ↦ by
          rw [grade_def] at hz
          have hle : Submodule.span K ((basis K (GroupLike K C)) ''
              {p : TauCeti.Quiver.TotalPath (GroupLike K C) | p.2.2.length = n}) ≤
              LinearMap.ker (Coalgebra.counit (R := K) (A := PathCoalgebra K (GroupLike K C))) := by
            rw [Submodule.span_le]
            rintro _ ⟨p, hp, rfl⟩
            have hp' : p.2.2.length = n := hp
            simp [SetLike.mem_coe, LinearMap.mem_ker, basis_apply, counit_ofPath, hp', hn0]
          exact LinearMap.mem_ker.mp (hle hz)
        exact hc0 _ hmem
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    map_comp_comul := LinearMap.ext fun x ↦ by
      obtain ⟨N, hN⟩ := exists_coradicalFiltration_degree (K := K) x
      let CN := Coalgebra.coradicalFiltration K C N
      obtain ⟨t, ht⟩ := CN.comul_mem hN
      have hF_CN : FLin ∘ₗ CN.carrier.subtype =
          (∑ n ∈ Finset.range (N + 1), Fn D n) ∘ₗ CN.carrier.subtype := LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply]
        exact embeddingFun_eq_sum D y.val N y.property
      have hRHS : TensorProduct.map FLin FLin (Coalgebra.comul (R := K) x) =
          ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            TensorProduct.map (Fn D i) (Fn D j) (Coalgebra.comul (R := K) x) := by
        rw [← ht, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hF_CN,
          TensorProduct.map_comp, LinearMap.comp_apply, ht]
        have hsum_t : TensorProduct.map (∑ i ∈ Finset.range (N + 1), Fn D i)
            (∑ j ∈ Finset.range (N + 1), Fn D j) =
            ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              TensorProduct.map (Fn D i) (Fn D j) := by
          refine TensorProduct.ext' fun u v ↦ ?_
          simp only [LinearMap.sum_apply, TensorProduct.map_tmul, TensorProduct.sum_tmul,
            TensorProduct.tmul_sum]
          exact Finset.sum_comm
        rw [hsum_t]
        simp [LinearMap.sum_apply]
      have hLHS : Coalgebra.comul (R := K) (FLin x) =
          ∑ n ∈ Finset.range (2 * N + 1), Coalgebra.comul (R := K) (Fn D n x) := by
        change Coalgebra.comul (R := K) (embeddingFun D x) = _
        rw [embeddingFun_eq_sum D x N hN, map_sum]
        exact Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ by
          rw [Fn_vanish D N n (by rw [Finset.mem_range] at hn; omega) x hN, map_zero]
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change TensorProduct.map FLin FLin (Coalgebra.comul (R := K) x) =
        Coalgebra.comul (R := K) (FLin x)
      rw [hRHS, hLHS]
      simp_rw [comul_Fn D]
      symm
      rw [Finset.sum_sigma']
      have hzero_out : ∀ ij : ℕ × ℕ, ij.1 + ij.2 < 2 * N + 1 →
          (ij.1 ≥ N + 1 ∨ ij.2 ≥ N + 1) →
          TensorProduct.map (Fn D ij.1) (Fn D ij.2) (Coalgebra.comul (R := K) x) = 0 :=
        fun ij _ hor ↦ by
          rw [← ht, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
          rcases hor with hi | hj
          · have h0 : Fn D ij.1 ∘ₗ CN.carrier.subtype = 0 := by
              ext y; exact Fn_vanish D N ij.1 (by omega) y.val y.property
            rw [h0, TensorProduct.map_zero_left, LinearMap.zero_apply]
          · have h0 : Fn D ij.2 ∘ₗ CN.carrier.subtype = 0 := by
              ext y; exact Fn_vanish D N ij.2 (by omega) y.val y.property
            rw [h0, TensorProduct.map_zero_right, LinearMap.zero_apply]
      rw [← Finset.sum_product']
      refine Finset.sum_bij_ne_zero
        (fun p _ _ ↦ p.2)
        (fun p hp hne ↦ ?_)
        (fun p₁ hp₁ _ p₂ hp₂ _ heq ↦ by
          have h1 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₁).2
          have h2 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₂).2
          exact Sigma.ext (by rw [← h1, ← h2, heq]) (heq_of_eq heq))
        (fun ij hij hne ↦ by
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
          rw [Finset.mem_range] at hi hj
          exact ⟨⟨ij.1 + ij.2, ij⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
            Finset.mem_antidiagonal.mpr rfl⟩, hne, rfl⟩)
        (fun _ _ _ ↦ rfl)
      have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      have h2 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).2
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      by_contra hnot
      push Not at hnot
      exact hne (hzero_out p.2 (by omega) (by omega)) }

private lemma embeddingCoalgHom_injective (D : PointedDecomposition K C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    Function.Injective (embeddingCoalgHom D) := by
  classical
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  rw [CoalgHom.injective_iff_injOn_coradicalFiltration_one]
  intro x hx y hy hxy
  have hdiff : x - y ∈ Coalgebra.coradicalFiltration K C 1 := sub_mem hx hy
  have hFdiff : embeddingCoalgHom D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hF1 : embeddingCoalgHom D (x - y) = D.F0 (x - y) + D.f₁ (x - y) := by
    change embeddingFun D (x - y) = _
    rw [embeddingFun_eq_sum D (x - y) 1 hdiff, Finset.sum_range_succ, Finset.sum_range_one]
    rfl
  rw [hF1] at hFdiff
  have hdisj : Disjoint (grade K (GroupLike K C) 0) (grade K (GroupLike K C) 1) :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_grade K (GroupLike K C))).1.pairwiseDisjoint (by decide : (0 : ℕ) ≠ 1)
  have hF0_mem : D.F0 (x - y) ∈ grade K (GroupLike K C) 0 := Fn_mem_grade D 0 (x - y)
  have hf₁_mem : D.f₁ (x - y) ∈ grade K (GroupLike K C) 1 := D.f₁_mem_grade_one (x - y)
  have hF0_eq : D.F0 (x - y) = 0 := by
    have hneg : D.F0 (x - y) = -D.f₁ (x - y) := eq_neg_of_add_eq_zero_left hFdiff
    have hmem1 : D.F0 (x - y) ∈ grade K (GroupLike K C) 1 := hneg ▸ neg_mem hf₁_mem
    exact (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj ▸ ⟨hF0_mem, hmem1⟩)
  have hf₁_eq : D.f₁ (x - y) = 0 := by rw [hF0_eq, zero_add] at hFdiff; exact hFdiff
  have hmemI : x - y ∈ D.I := by
    rw [PointedDecomposition.mem_I_iff]
    rw [D.F0_apply] at hF0_eq
    exact vertexIncl_injective K (GroupLike K C)
      (hF0_eq.trans (map_zero (vertexIncl K (GroupLike K C))).symm)
  have hsub0 : x - y = 0 := by
    have hsum : x - y = ∑ a ∈ (D.lam₀ (x - y)).support, ∑ b ∈ (D.ρ₀ (x - y)).support,
        (D.Pab a b (x - y) : C) := by
      have h1 : x - y = ∑ a ∈ (D.lam₀ (x - y)).support, D.L a (x - y) := (D.sum_L (x - y)).symm
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h2 : ∑ b ∈ (D.ρ₀ (x - y)).support, D.R b (x - y) = x - y := D.sum_R (x - y)
      conv_lhs => rw [← h2, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [D.Pab_val, D.pI_of_mem_I hmemI]
    rw [hsum]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hpab1 : (D.Pab a b (x - y) : C) ∈ D.I1ab a b := by
      rw [D.mem_I1ab_iff]
      refine ⟨(D.Pab a b (x - y)).property, ?_⟩
      have hR_C1 : D.R b (x - y) ∈ Coalgebra.coradicalFiltration K C 1 := by
        obtain ⟨t, ht⟩ := (Coalgebra.coradicalFiltration K C 1).comul_mem hdiff
        rw [D.R_apply, ← ht]
        clear ht
        induction t using TensorProduct.inductionOn with
        | tmul u v =>
          simpa [TensorProduct.map_tmul] using
            SMulMemClass.smul_mem ((D.eFn b).ofConv v.val) u.property
        | add _ _ h₁ h₂ => simpa only [map_add] using add_mem h₁ h₂
      have hL_C1 : D.L a (D.R b (x - y)) ∈ Coalgebra.coradicalFiltration K C 1 := by
        obtain ⟨t, ht⟩ := (Coalgebra.coradicalFiltration K C 1).comul_mem hR_C1
        rw [D.L_apply, ← ht]
        clear ht
        induction t using TensorProduct.inductionOn with
        | tmul u v =>
          simpa [TensorProduct.map_tmul] using
            SMulMemClass.smul_mem ((D.eFn a).ofConv u.val) v.property
        | add _ _ h₁ h₂ => simpa only [map_add] using add_mem h₁ h₂
      rw [D.Pab_val, D.pI_of_mem_I hmemI]
      exact hL_C1
    have hcoord0 : ∀ e : a ⟶ b, (D.arrowBasis a b).repr ⟨(D.Pab a b (x - y) : C), hpab1⟩ e = 0 :=
      fun e ↦ by
        have hzero : (basis K (GroupLike K C)).repr (D.f₁ (x - y)) ⟨a, b, e.toPath⟩ = 0 := by
          rw [hf₁_eq, map_zero, zero_apply]
        let SA := insert a (D.lam₀ (D.pI (x - y))).support
        let SB := insert b (D.ρ₀ (D.pI (x - y))).support
        rw [D.f₁_eq_sum (x - y) SA SB (Finset.subset_insert _ _) (Finset.subset_insert _ _),
          map_sum, sum_apply] at hzero
        have hfab_coord : ∀ (a' b' : GroupLike K C) (u : D.Iab a' b'),
            (basis K (GroupLike K C)).repr (D.fab a' b' u) ⟨a, b, e.toPath⟩ =
              if ha : a' = a then if hb : b' = b then
                (D.arrowBasis a b).repr (D.arrowProj a b (ha ▸ hb ▸ u)) e
              else 0 else 0 := fun a' b' u ↦ by
          rw [D.fab_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, sum_apply]
          by_cases ha : a' = a
          · subst ha
            by_cases hb : b' = b
            · subst hb
              simp only [↓reduceDIte, map_smul, basis_repr_ofArrow, smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single e]
              · simp
              · intro e' _ he'
                have hne : (⟨a', b', e'.toPath⟩ : TauCeti.Quiver.TotalPath (GroupLike K C)) ≠
                    ⟨a', b', e.toPath⟩ := by
                  intro heq
                  have hp : e'.toPath = e.toPath := by simpa using heq
                  exact he' (eq_of_heq (Path.cons.inj hp).2.2)
                simp [hne]
              · intro he; rw [Finsupp.notMem_support_iff.mp he, zero_mul]
            · simp only [hb, ↓reduceDIte]
              refine Finset.sum_eq_zero fun e' _ ↦ ?_
              have hne : (⟨a', b', e'.toPath⟩ : TauCeti.Quiver.TotalPath (GroupLike K C)) ≠
                  ⟨a', b, e.toPath⟩ :=
                fun h ↦ hb (congrArg (fun p : TauCeti.Quiver.TotalPath (GroupLike K C) ↦ p.2.1) h)
              simp [map_smul, basis_repr_ofArrow, hne]
          · simp only [ha, ↓reduceDIte]
            refine Finset.sum_eq_zero fun e' _ ↦ ?_
            have hne : (⟨a', b', e'.toPath⟩ : TauCeti.Quiver.TotalPath (GroupLike K C)) ≠
                ⟨a, b, e.toPath⟩ := fun h ↦ ha (congrArg Sigma.fst h)
            simp [map_smul, basis_repr_ofArrow, hne]
        simp_rw [map_sum, sum_apply, hfab_coord] at hzero
        rw [Finset.sum_eq_single a] at hzero
        · rw [Finset.sum_eq_single b] at hzero
          · simp only [↓reduceDIte] at hzero
            have hπ : D.arrowProj a b (D.Pab a b (x - y)) = ⟨(D.Pab a b (x - y) : C), hpab1⟩ :=
              D.arrowProj_apply_of_mem a b ⟨(D.Pab a b (x - y) : C), hpab1⟩
            rwa [hπ] at hzero
          · intro b' _ hb'; simp [hb']
          · intro hb; exact absurd (Finset.mem_insert_self _ _) hb
        · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha']
        · intro ha; exact absurd (Finset.mem_insert_self _ _) ha
    have hrepr0 : (D.arrowBasis a b).repr ⟨(D.Pab a b (x - y) : C), hpab1⟩ = 0 :=
      Finsupp.ext hcoord0
    exact congrArg Subtype.val ((D.arrowBasis a b).repr.injective (hrepr0.trans (map_zero _).symm))
  exact sub_eq_zero.mp hsub0

private lemma isAdmissibleSubcoalgebra_map_embeddingCoalgHom (D : PointedDecomposition K C) :
    let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
    IsAdmissibleSubcoalgebra ((⊤ : TauCeti.Subcoalgebra K C).map (embeddingCoalgHom D)) := by
  classical
  let _ : Quiver.{v} (GroupLike K C) := D.gabrielQuiver
  dsimp only
  rw [isAdmissibleSubcoalgebra_def]
  refine ⟨fun v ↦ ?_, fun {a b} e ↦ ?_⟩
  · refine TauCeti.Subcoalgebra.mem_map.mpr ⟨(v : C), trivial, ?_⟩
    have hv0 : (v : C) ∈ Coalgebra.coradicalFiltration K C 0 := by
      rw [Coalgebra.coradicalFiltration_zero]
      exact Coalgebra.groupLikeSetSpan_univ_le_coradical
        (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan trivial)
    change embeddingFun D (v : C) = ofVertex K v
    rw [embeddingFun_eq_sum D (v : C) 0 hv0, Finset.sum_range_one, Fn_zero, D.F0_apply,
      D.retract_groupLike v, vertexIncl_single, one_smul]
  · let x : C := (D.arrowBasis a b e : C)
    have hxI1 : x ∈ D.Iab a b ∧ x ∈ (Coalgebra.coradicalFiltration K C 1).toSubmodule :=
      D.mem_I1ab_iff.mp (D.arrowBasis a b e).property
    have hxIab : x ∈ D.I ∧ D.L a x = x ∧ D.R b x = x := D.mem_Iab_iff.mp hxI1.1
    refine TauCeti.Subcoalgebra.mem_map.mpr ⟨x, trivial, ?_⟩
    change embeddingFun D x = ofArrow K e
    rw [embeddingFun_eq_sum D x 1 hxI1.2, Finset.sum_range_succ, Finset.sum_range_one]
    have hF0x : Fn D 0 x = 0 := by
      rw [Fn_zero, D.F0_apply, D.mem_I_iff.mp hxIab.1, map_zero]
    rw [hF0x, zero_add]
    let SA := insert a (D.lam₀ (D.pI x)).support
    let SB := insert b (D.ρ₀ (D.pI x)).support
    rw [Fn_one, D.f₁_eq_sum x SA SB (Finset.subset_insert _ _) (Finset.subset_insert _ _)]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · have hPab_eq : D.Pab a b x = ⟨x, hxI1.1⟩ := Subtype.ext (by
          rw [D.Pab_val, D.pI_of_mem_I hxIab.1, hxIab.2.2, hxIab.2.1])
        rw [hPab_eq, D.fab_apply, D.arrowProj_apply_of_mem a b (D.arrowBasis a b e),
          Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
      · intro b' _ hb'
        have hP0 : D.Pab a b' x = 0 := Subtype.ext (by
          rw [D.Pab_val, D.pI_of_mem_I hxIab.1, ← hxIab.2.2]
          have h0 := LinearMap.congr_fun (D.R_comp_R b' b) x
          simp only [LinearMap.comp_apply, hb', ↓reduceIte, LinearMap.zero_apply] at h0
          rw [h0, map_zero]; rfl)
        rw [hP0, map_zero]
      · intro hb; exact absurd (Finset.mem_insert_self _ _) hb
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      have hP0 : D.Pab a' b' x = 0 := Subtype.ext (by
        rw [D.Pab_val, D.pI_of_mem_I hxIab.1]
        have hcomm := LinearMap.congr_fun (D.L_comp_R_comm a' b') x
        simp only [LinearMap.comp_apply] at hcomm
        rw [hcomm, ← hxIab.2.1]
        have h0 := LinearMap.congr_fun (D.L_comp_L a' a) x
        simp only [LinearMap.comp_apply, ha', ↓reduceIte, LinearMap.zero_apply] at h0
        rw [h0, map_zero]; rfl)
      rw [hP0, map_zero]
    · intro ha; exact absurd (Finset.mem_insert_self _ _) ha

/-- **Chin–Montgomery embedding theorem**: every pointed coalgebra `C` over a field `K` admits
a quiver structure `Q` on `GroupLike K C` and an injective coalgebra morphism
`F : C →ₗc[K] PathCoalgebra K (GroupLike K C)` whose image is an admissible subcoalgebra. -/
theorem exists_admissible_pathCoalgebra_embedding (hC : Coalgebra.IsPointed K C) :
    ∃ (Q : Quiver.{v} (GroupLike K C)) (F : @CoalgHom K C (@PathCoalgebra K _ _ Q) _ _ _ _ _ _ _),
      Function.Injective F ∧
        @IsAdmissibleSubcoalgebra K (GroupLike K C) _ Q ((⊤ : TauCeti.Subcoalgebra K C).map F) := by
  obtain ⟨δ, hδg⟩ := hC.exists_groupLike_retraction
  let D : PointedDecomposition K C := ⟨hC, δ, hδg⟩
  exact ⟨D.gabrielQuiver, embeddingCoalgHom D, embeddingCoalgHom_injective D,
    isAdmissibleSubcoalgebra_map_embeddingCoalgHom D⟩

end ChinMontgomery

/-! ### Rational non-vacuity and separating witnesses on `TauCeti.LineQuiver 2` -/

section Witnesses

private def lineZeroW : TauCeti.LineQuiver 2 :=
  TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) 0

private def lineOneW : TauCeti.LineQuiver 2 :=
  TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) 1

private theorem nonempty_hom_lineZeroW_lineOneW : Nonempty (lineZeroW ⟶ lineOneW) := by
  rw [TauCeti.LineQuiver.nonempty_hom_iff]; simp [lineZeroW, lineOneW]

/-- Concrete rational witness on `TauCeti.LineQuiver 2`: `PathCoalgebra ℚ (TauCeti.LineQuiver 2)`
is pointed with coradical `vertexSubcoalgebra`, its `1`-st coradical filtration term equals
`lengthFiltration ℚ _ 1`, `⊤` is admissible, and `vertexSubcoalgebra` is not admissible. -/
theorem lineQuiver_two_admissible_witness_rat :
    Coalgebra.IsPointed ℚ (PathCoalgebra ℚ (TauCeti.LineQuiver 2)) ∧
      Coalgebra.coradical ℚ (PathCoalgebra ℚ (TauCeti.LineQuiver 2)) =
        vertexSubcoalgebra ℚ (TauCeti.LineQuiver 2) ∧
      (Coalgebra.coradicalFiltration ℚ (PathCoalgebra ℚ (TauCeti.LineQuiver 2)) 1).toSubmodule =
        lengthFiltration ℚ (TauCeti.LineQuiver 2) 1 ∧
      IsAdmissibleSubcoalgebra
        (⊤ : TauCeti.Subcoalgebra ℚ (PathCoalgebra ℚ (TauCeti.LineQuiver 2))) ∧
      ¬ IsAdmissibleSubcoalgebra (vertexSubcoalgebra ℚ (TauCeti.LineQuiver 2)) := by
  refine ⟨isPointed ℚ _, coradical_eq_vertexSubcoalgebra ℚ _,
    coradicalFiltration_eq_lengthFiltration ℚ _ 1, isAdmissibleSubcoalgebra_top, fun hadm ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_hom_lineZeroW_lineOneW
  have hmem : ofArrow ℚ e ∈ grade ℚ (TauCeti.LineQuiver 2) 0 := by
    simpa [mem_vertexSubcoalgebra_iff] using ((isAdmissibleSubcoalgebra_def _).mp hadm).2 e
  rw [ofArrow_def, ofPath_mem_grade_iff] at hmem
  simp at hmem

end Witnesses

end Quiver.PathCoalgebra
