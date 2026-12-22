/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.MagneticDirichletCompactness
public import PaperLib.Analysis.Spectral.MagneticDirichletSymmetries
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.MagneticSchrodinger.FormOperator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Order.Northcott.Enumeration

/-!
# Courant–Fischer Variational Spectrum, Counting Functions, and Riesz Means

Variational Courant–Fischer max-min spectrum, eigenvalue counting functions, Riesz means, symmetry
invariances, compact-resolvent eigenbasis identification, and finite disjoint-union spectral
decomposition for the two-dimensional magnetic Dirichlet Laplacian on open subsets `Ω ⊆ ℝ²`
under a constant perpendicular magnetic field `B ∈ ℝ`. All declarations use standard Lean axioms.

## Main declarations

* `rayleighQuotient`, `subspaceRayleighInf`, `eigenvalue`, `countingLe`, `countingLt`, `rieszMean`:
  Courant–Fischer variational spectrum, counting functions, and Riesz means.
* `eigenvalue_anti_domain`, `eigenvalue_translateOpen`, `eigenvalue_neg_field`: domain monotonicity
  and magnetic gauge translation / field-reversal invariances.
* `mul_norm_valueCLM_sq_le_energy_of_ortho`, `eigenvalue_and_counting_of_hilbertBasis`,
  `eigenvalue_and_counting_of_countable_hilbertBasis`, `exists_magnetic_hilbertBasis`: eigenbasis
  identification and discrete magnetic Dirichlet eigenbasis existence on finite-measure open sets.
* `isTestFunOn_indicator_of_pairwiseDisjoint`, `countingLe_iSup_of_pairwiseDisjoint`,
  `countingLt_iSup_of_pairwiseDisjoint`, `rieszMean_iSup_of_pairwiseDisjoint`,
  `exists_eigenvalue_eq_max_of_pairwiseDisjoint`: finite disjoint-union spectral decomposition.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MagneticDirichlet

/-! ### Abstract Complex Max-Min & Form Algebra Helpers -/

section AbstractMaxMin

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def abstractSubspaceInf (R : V → ℝ) (E : Submodule ℂ V) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R u = r}

private def abstractMaxMin (R : V → ℝ) (n : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ (F : V →ₗ[ℂ] (Fin (n - 1) → ℂ)),
    (LinearMap.ker F : Set V).Nontrivial ∧ m = abstractSubspaceInf R (LinearMap.ker F)}

private theorem abstractSubspaceInf_le {R : V → ℝ} (hR : ∀ u, 0 ≤ R u) {E : Submodule ℂ V} {u : V}
    (huE : u ∈ E) (hu : u ≠ 0) : abstractSubspaceInf R E ≤ R u :=
  csInf_le ⟨0, fun _ ⟨v, _, _, hv⟩ ↦ hv ▸ hR v⟩ ⟨u, huE, hu, rfl⟩

private theorem le_abstractSubspaceInf {R : V → ℝ} {E : Submodule ℂ V}
    (hE : (E : Set V).Nontrivial) {c : ℝ} (hc : ∀ u ∈ E, u ≠ 0 → c ≤ R u) :
    c ≤ abstractSubspaceInf R E :=
  let ⟨u, huE, hu0⟩ := hE.exists_ne 0
  le_csInf ⟨R u, u, huE, hu0, rfl⟩ fun _ ⟨v, hvE, hv0, hv⟩ ↦ hv ▸ hc v hvE hv0

private theorem exists_nonzero_mem_inter_ker_abstract {L : Submodule ℂ V} [FiniteDimensional ℂ L]
    {m : ℕ} (hm : m < Module.finrank ℂ L) (F : V →ₗ[ℂ] (Fin m → ℂ)) :
    ∃ u ∈ L, u ≠ 0 ∧ u ∈ LinearMap.ker F := by
  let G : L →ₗ[ℂ] (Fin m → ℂ) := F.comp L.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker G
  have hrg : Module.finrank ℂ (LinearMap.range G) ≤ m :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨⟨⟨u, huL⟩, huG⟩, hune⟩ := exists_ne (0 : LinearMap.ker G)
  exact ⟨u, huL, fun h ↦ hune (Subtype.ext (Subtype.ext h)), by simpa [G] using huG⟩

private theorem abstractMaxMin_bddAbove_of_finrank {R : V → ℝ} (hR : ∀ u, 0 ≤ R u)
    {L : Submodule ℂ V} [FiniteDimensional ℂ L] {n : ℕ} (hgt : n - 1 < Module.finrank ℂ L)
    {M : ℝ} (hM : ∀ u ∈ L, u ≠ 0 → R u ≤ M) :
    BddAbove {m : ℝ | ∃ (F : V →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set V).Nontrivial ∧ m = abstractSubspaceInf R (LinearMap.ker F)} :=
  ⟨M, fun _ ⟨F, _, hF⟩ ↦ hF ▸ let ⟨u, huL, hu0, huF⟩ :=
    exists_nonzero_mem_inter_ker_abstract hgt F; (abstractSubspaceInf_le hR huF hu0).trans
    (hM u huL hu0)⟩

private theorem abstractMaxMin_le_of_finrank {R : V → ℝ} (hR : ∀ u, 0 ≤ R u)
    {L : Submodule ℂ V} [FiniteDimensional ℂ L] {n : ℕ} (hn : 1 ≤ n)
    (hrank : Module.finrank ℂ L = n) {M : ℝ} (hM : ∀ u ∈ L, u ≠ 0 → R u ≤ M) :
    abstractMaxMin R n ≤ M := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨⟨w, _⟩, hw0⟩ := exists_ne (0 : L)
  refine csSup_le ⟨abstractSubspaceInf R ⊤, 0,
    ⟨w, by simp, 0, by simp, fun h ↦ hw0 (Subtype.ext h)⟩, by simp⟩ fun _ ⟨F, _, hF⟩ ↦ hF ▸ ?_
  obtain ⟨u, huL, hu0, huF⟩ := exists_nonzero_mem_inter_ker_abstract (L := L) (by omega) F
  exact (abstractSubspaceInf_le hR huF hu0).trans (hM u huL hu0)

private theorem abstractMaxMin_mono {R : V → ℝ} {m n : ℕ} (hmn : m ≤ n) (hnt : Nontrivial V)
    (hbdd : BddAbove {x : ℝ | ∃ (F : V →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set V).Nontrivial ∧ x = abstractSubspaceInf R (LinearMap.ker F)}) :
    abstractMaxMin R m ≤ abstractMaxMin R n := by
  obtain ⟨w, hw0⟩ := exists_ne (0 : V)
  refine csSup_le_csSup hbdd ⟨abstractSubspaceInf R ⊤, 0, ⟨w, by simp, 0, by simp, hw0⟩, by simp⟩
    fun _ ⟨F, hker, hF⟩ ↦ ?_
  let F' : V →ₗ[ℂ] (Fin (n - 1) → ℂ) :=
    { toFun := fun u j ↦ if h : j.val < m - 1 then F u ⟨j.val, h⟩ else 0
      map_add' := fun _ _ ↦ by ext j; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext j; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  have hkerEq : LinearMap.ker F' = LinearMap.ker F := by
    ext u
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, F', LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h k ↦ by simpa [k.isLt] using h ⟨k.val, k.isLt.trans_le
        (Nat.sub_le_sub_right hmn 1)⟩,
      fun h j ↦ by split_ifs with hj; exacts [h ⟨j.val, hj⟩, rfl]⟩
  exact ⟨F', hkerEq ▸ hker, hkerEq ▸ hF⟩

private theorem abstractMaxMin_anti {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {R₁ : V₁ → ℝ} {R₂ : V₂ → ℝ} (hR₂ : ∀ u, 0 ≤ R₂ u)
    (hinf₁ : ¬ FiniteDimensional ℂ V₁) (hnt₂ : Nontrivial V₂) {n : ℕ}
    (hbdd₁ : BddAbove {m : ℝ | ∃ (F : V₁ →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set V₁).Nontrivial ∧ m = abstractSubspaceInf R₁ (LinearMap.ker F)})
    (E : V₁ →ₗ[ℂ] V₂) (hE0 : ∀ u, u ≠ 0 → E u ≠ 0) (hER : ∀ u, R₂ (E u) = R₁ u) :
    abstractMaxMin R₂ n ≤ abstractMaxMin R₁ n := by
  obtain ⟨w, hw0⟩ := exists_ne (0 : V₂)
  refine csSup_le ⟨abstractSubspaceInf R₂ ⊤, 0, ⟨w, by simp, 0, by simp, hw0⟩, by simp⟩
    fun _ ⟨F₂, _, hF⟩ ↦ hF ▸ ?_
  let F₁ : V₁ →ₗ[ℂ] (Fin (n - 1) → ℂ) := F₂.comp E
  have hker₁ : (LinearMap.ker F₁ : Set V₁).Nontrivial := by
    by_contra htriv; rw [Set.not_nontrivial_iff] at htriv
    exact hinf₁ (Module.Finite.of_injective F₁ <| LinearMap.ker_eq_bot.1
      ((Submodule.eq_bot_iff _).2 fun u hu ↦ htriv hu (LinearMap.ker F₁).zero_mem))
  exact (le_abstractSubspaceInf hker₁ fun u huF₁ hu0 ↦ by
    simpa [hER u] using abstractSubspaceInf_le hR₂ (by simpa [F₁] using huF₁) (hE0 u hu0)).trans
    (le_csSup hbdd₁ ⟨F₁, hker₁, rfl⟩)

private theorem subset_maxMinSet_of_semilinearEquiv {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {R₁ : V₁ → ℝ} {R₂ : V₂ → ℝ} (e : V₁ ≃ₛₗ[σ] V₂) (heR : ∀ u, R₂ (e u) = R₁ u) (n : ℕ) :
    {m : ℝ | ∃ (F : V₁ →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set V₁).Nontrivial ∧ m = abstractSubspaceInf R₁ (LinearMap.ker F)} ⊆
    {m : ℝ | ∃ (F : V₂ →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set V₂).Nontrivial ∧ m = abstractSubspaceInf R₂ (LinearMap.ker F)} := by
  rintro _ ⟨F, hker, rfl⟩
  let F' : V₂ →ₗ[ℂ] (Fin (n - 1) → ℂ) :=
    { toFun := fun w i ↦ σ (F (e.symm w) i)
      map_add' := fun _ _ ↦ by ext i; simp [map_add]
      map_smul' := fun c w ↦ by ext i; simp only [map_smulₛₗ, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, map_mul, RingHomInvPair.comp_apply_eq₂] }
  have hmem (w) : w ∈ LinearMap.ker F' ↔ e.symm w ∈ LinearMap.ker F := by
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, F', LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h i ↦ RingHom.injective σ (by simpa using h i), fun h i ↦ by simp [h i]⟩
  have hker' : (LinearMap.ker F' : Set V₂).Nontrivial := let ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hker
    ⟨e u₁, (hmem _).mpr (by simpa using hu₁), e u₂, (hmem _).mpr (by simpa using hu₂),
      fun h ↦ hne (e.injective h)⟩
  refine ⟨F', hker', (congrArg sInf ?_).symm⟩
  ext r; exact ⟨fun ⟨w, hw, hw0, hr⟩ ↦ ⟨e.symm w, (hmem w).mp hw, fun h ↦
    hw0 (e.symm.injective (h.trans e.symm.map_zero.symm)), by rw [← heR _, e.apply_symm_apply, hr]⟩,
    fun ⟨u, hu, hu0, hr⟩ ↦ ⟨e u, (hmem _).mpr (by simpa using hu),
      fun h ↦ hu0 (e.injective (h.trans e.map_zero.symm)), (heR u).trans hr⟩⟩

private theorem abstractMaxMin_eq_of_semilinearEquiv {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {R₁ : V₁ → ℝ} {R₂ : V₂ → ℝ} (e : V₁ ≃ₛₗ[σ] V₂) (heR : ∀ u, R₂ (e u) = R₁ u) (n : ℕ) :
    abstractMaxMin R₁ n = abstractMaxMin R₂ n :=
  congrArg sSup <| Set.Subset.antisymm (subset_maxMinSet_of_semilinearEquiv e heR n)
    (subset_maxMinSet_of_semilinearEquiv e.symm
      (fun w ↦ by rw [← heR (e.symm w), e.apply_symm_apply]) n)

end AbstractMaxMin

section FormAlgebraHelpers

private theorem energy_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (c : ℂ) (u : FormDomain Ω B) : energy Ω B (c • u) = ‖c‖ ^ 2 * energy Ω B u := by
  rw [energy_def, energy_def, (magGradCLM Ω B).map_smul, norm_smul, mul_pow]

private theorem energy_sub_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u v : FormDomain Ω B) :
    energy Ω B (u - v) = energy Ω B u - 2 * (energyForm Ω B v u).re + energy Ω B v := by
  have h2 : energyForm Ω B (u - v) (u - v) =
      (energy Ω B u : ℂ) - energyForm Ω B u v - energyForm Ω B v u + (energy Ω B v : ℂ) := by
    simp only [← sesqEnergyForm_apply, map_sub, sub_apply]
    simp only [sesqEnergyForm_apply, energyForm_self_eq_energy]; ring
  have hre := congrArg Complex.re ((energyForm_self_eq_energy (u - v)).symm.trans h2)
  rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_re, ← energyForm_conj_symm v u, Complex.conj_re] at hre; linarith

private theorem norm_valueCLM_sq_pos_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {u : FormDomain Ω B} : 0 < ‖valueCLM Ω B u‖ ^ 2 ↔ u ≠ 0 := by
  rw [sq_pos_iff, norm_ne_zero_iff]
  exact ⟨fun h h0 ↦ h (by rw [h0, map_zero]),
    fun h h0 ↦ h (valueCLM_injective Ω B (h0.trans (map_zero _).symm))⟩

private theorem norm_sq_linearMap_sum_of_orth {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : V →ₗ[ℂ] H)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Φ : ι → V)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪L (Φ i), L (Φ j)⟫_ℂ = 0) :
    ‖L (∑ i ∈ s, c i • Φ i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 * ‖L (Φ i)‖ ^ 2 := by
  classical rw [← inner_self_eq_norm_sq (𝕜 := ℂ), map_sum, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [L.map_smul, inner_smul_left, inner_sum, Finset.sum_eq_single i
    (fun j hj hji ↦ by rw [L.map_smul, inner_smul_right, horth i hi j hj hji.symm, mul_zero])
    (fun h ↦ (h hi).elim),
    L.map_smul, inner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ (c i)) (c i),
    Complex.mul_conj', ← Complex.ofReal_pow]
  change ((‖c i‖ ^ 2 : ℝ) * ⟪L (Φ i), L (Φ i)⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

private theorem norm_valueCLM_sum_sq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Φ : ι → FormDomain Ω B)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪valueCLM Ω B (Φ i), valueCLM Ω B (Φ j)⟫_ℂ = 0) :
    ‖valueCLM Ω B (∑ i ∈ s, c i • Φ i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 * ‖valueCLM Ω B (Φ i)‖ ^ 2 :=
  norm_sq_linearMap_sum_of_orth (valueCLM Ω B).toLinearMap s c Φ horth

private theorem energy_sum_sq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Φ : ι → FormDomain Ω B)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → energyForm Ω B (Φ i) (Φ j) = 0) :
    energy Ω B (∑ i ∈ s, c i • Φ i) = ∑ i ∈ s, ‖c i‖ ^ 2 * energy Ω B (Φ i) := by
  simp only [energy_def]
  exact norm_sq_linearMap_sum_of_orth (magGradCLM Ω B).toLinearMap s c Φ
    fun i hi j hj hij ↦ (energyForm_def Ω B (Φ i) (Φ j)).symm.trans (horth i hi j hj hij)

private theorem subsingleton_formDomain_bot (B : ℝ) : Subsingleton (FormDomain ⊥ B) :=
  ⟨fun _ _ ↦ valueCLM_injective ⊥ B (Lp.ext <| by
    rw [ae_eq_bot.2 (by simp)]; exact Filter.eventually_bot)⟩

private theorem nonempty_of_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {u : FormDomain Ω B} (hu : u ≠ 0) : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  by_contra hempty; have hbot : Ω = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp hempty)
  subst hbot; have := subsingleton_formDomain_bot B; exact hu (Subsingleton.elim u 0)

private theorem exists_disjoint_test_family
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (B : ℝ) (n : ℕ) :
    ∃ Φ : Fin n → FormDomain Ω B, (∀ j, Φ j ≠ 0) ∧
      ∀ j k, j ≠ k → ⟪valueCLM Ω B (Φ j), valueCLM Ω B (Φ k)⟫_ℂ = 0 ∧
        energyForm Ω B (Φ j) (Φ k) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let r : ℝ := ε / (4 * ((n : ℝ) + 1)); have hr : 0 < r := by positivity
  let center (j : Fin n) : EuclideanSpace ℝ (Fin 2) := x₀ + ((j : ℝ) * (2 * r)) • e₀
  let U (j : Fin n) : Opens _ := ⟨ball (center j) (r * 3 / 4), isOpen_ball⟩
  have hsub (j : Fin n) : U j ≤ Ω := fun y hy ↦ hball <| by
    rw [mem_ball]; have hj : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    have hdist0 : dist (center j) x₀ = (j : ℝ) * (2 * r) := by
      simp [center, dist_eq_norm, norm_smul, he₀, Real.norm_eq_abs, abs_of_pos hr]
    have h1 := (dist_triangle y (center j) x₀).trans (add_le_add (mem_ball.1 hy).le hdist0.le)
    have h2 : (2 * (n : ℝ) + 1) * r < ε := by
      dsimp only [r]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hdisj {j k : Fin n} (hjk : j ≠ k) : Disjoint (U j) (U k) :=
    Opens.coe_disjoint.mp <| Set.disjoint_left.2 fun y hyj hyk ↦ by
      have hdist : dist (center j) (center k) ≤ 3 / 2 * r := by
        have := dist_triangle (center j) y (center k); rw [dist_comm (center j) y] at this
        linarith [mem_ball.1 hyj, mem_ball.1 hyk]
      have hdiff : center j - center k = (((j : ℝ) - (k : ℝ)) * (2 * r)) • e₀ := by
        dsimp only [center]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
        exact_mod_cast (Int.one_le_abs (sub_ne_zero.2 fun h ↦
          hjk (Fin.ext (Int.natCast_inj.1 h))) : (1 : ℤ) ≤ |(j.val : ℤ) - (k.val : ℤ)|)
      rw [dist_eq_norm, hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * r)] at hdist; nlinarith
  let bump (j : Fin n) : ContDiffBump (center j) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ (j : Fin n) (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ((bump j x : ℝ) : ℂ)
  have hφ (j : Fin n) : IsTestFunOn (U j) (φ j) := isTestFunOn_iff.mpr
    ⟨Complex.ofRealCLM.contDiff.comp ((bump j).contDiff (n := ⊤)),
      (bump j).hasCompactSupport.comp_left Complex.ofReal_zero,
      (closure_minimal (fun x hx ↦ subset_tsupport _ (mem_support.mpr fun h0 ↦
        mem_support.mp hx (by simp [φ, h0]))) (isClosed_tsupport _)).trans
        ((bump j).tsupport_eq.subset.trans fun y hy ↦ by
          dsimp only [U, Opens.coe_mk]; rw [mem_ball]
          change dist y (center j) ≤ r / 2 at hy; linarith)⟩
  refine ⟨fun j ↦ embedDomain (hsub j) B (ofTestFun B (φ j) (hφ j)), fun j h0 ↦ ?_,
    fun j k hjk ↦ ⟨?_, energyForm_embedDomain_eq_zero_of_disjoint _ _ (hdisj hjk) B _ _⟩⟩
  · have hval0 : ((hφ j).memLp 2).toLp (φ j) = 0 := by
      have hv := congrArg (valueCLM Ω B) h0
      rw [map_zero, valueCLM_embedDomain, valueCLM_ofTestFun] at hv
      exact (embedL2 (hsub j)).injective (hv.trans (map_zero _).symm)
    have hae : ∀ᵐ x ∂volume.restrict (U j : Set (EuclideanSpace ℝ (Fin 2))), φ j x = 0 := by
      filter_upwards [((hφ j).memLp 2).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (volume.restrict (U j : Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2
      rw [← hx1, hval0, hx2, Pi.zero_apply]
    have hnull : ball (center j) (r / 4) ⊆ {x | ¬ (x ∈ (U j : Set _) → φ j x = 0)} :=
      fun x hx h ↦ by
        have := h (ball_subset_ball (by linarith) hx)
        simp [φ, (bump j).one_of_mem_closedBall (ball_subset_closedBall hx)] at this
    exact (Metric.measure_ball_pos volume (center j) (by positivity)).ne'
      (measure_mono_null hnull ((ae_restrict_iff' (U j).isOpen.measurableSet).mp hae))
  · rw [valueCLM_embedDomain, valueCLM_embedDomain]
    exact inner_embedL2_eq_zero_of_disjoint (hsub j) (hsub k) (hdisj hjk) _ _

private theorem nontrivial_formDomain {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) : Nontrivial (FormDomain Ω B) :=
  let ⟨Φ, hne_Φ, _⟩ := exists_disjoint_test_family hne B 1; ⟨Φ 0, 0, hne_Φ 0⟩

private theorem linearIndependent_of_l2_orth {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {n : ℕ} {Φ : Fin n → FormDomain Ω B} (hne : ∀ j, Φ j ≠ 0)
    (horth : ∀ j k, j ≠ k → ⟪valueCLM Ω B (Φ j), valueCLM Ω B (Φ k)⟫_ℂ = 0) :
    LinearIndependent ℂ Φ := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hsum : ∑ j, ‖c j‖ ^ 2 * ‖valueCLM Ω B (Φ j)‖ ^ 2 = 0 := by
    rw [← norm_valueCLM_sum_sq Finset.univ c Φ fun i _ j _ hij ↦ horth i j hij, hc, map_zero,
      norm_zero, sq, zero_mul]
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum k (Finset.mem_univ k)
  rw [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hk0
  exact hk0.resolve_right (norm_valueCLM_sq_pos_iff.mpr (hne k)).ne'

end FormAlgebraHelpers

/-! ### Section 1: Courant–Fischer Eigenvalues, Counting Functions, and Riesz Means -/

section CourantFischerDefinitions

/-- Magnetic Rayleigh quotient `energy Ω B u / ‖valueCLM Ω B u‖²` on `FormDomain Ω B`. -/
def rayleighQuotient {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ} (u : FormDomain Ω B) : ℝ :=
  energy Ω B u / ‖valueCLM Ω B u‖ ^ 2

theorem rayleighQuotient_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ} (u : FormDomain Ω B) :
    rayleighQuotient u = energy Ω B u / ‖valueCLM Ω B u‖ ^ 2 := by unfold rayleighQuotient; rfl

theorem rayleighQuotient_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) : 0 ≤ rayleighQuotient u := by
  rw [rayleighQuotient_def]; exact div_nonneg (energy_nonneg u) (sq_nonneg _)

@[simp] theorem rayleighQuotient_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {c : ℂ} (hc : c ≠ 0) (u : FormDomain Ω B) : rayleighQuotient (c • u) = rayleighQuotient u := by
  rw [rayleighQuotient_def, rayleighQuotient_def, energy_smul, (valueCLM Ω B).map_smul, norm_smul,
    mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

@[simp, grind =] theorem rayleighQuotient_embedDomain {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (h : Ω' ≤ Ω) (B : ℝ) (u : FormDomain Ω' B) :
    rayleighQuotient (embedDomain h B u) = rayleighQuotient u := by
  rw [rayleighQuotient_def, rayleighQuotient_def, energy_embedDomain, valueCLM_embedDomain,
    (embedL2 h).norm_map]

@[simp, grind =] theorem rayleighQuotient_magTranslateDomain (B : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : FormDomain Ω B) :
    rayleighQuotient (magTranslateDomain B x₀ Ω u) = rayleighQuotient u := by
  rw [rayleighQuotient_def, rayleighQuotient_def, energy_magTranslateDomain,
    valueCLM_magTranslateDomain, (magTranslateL2 B x₀ Ω).norm_map]

@[simp, grind =] theorem rayleighQuotient_conjDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (B : ℝ) (u : FormDomain Ω B) : rayleighQuotient (conjDomain Ω B u) = rayleighQuotient u := by
  rw [rayleighQuotient_def, rayleighQuotient_def, energy_conjDomain, norm_valueCLM_conjDomain]

/-- Infimum of the magnetic Rayleigh quotient over nonzero vectors of `E ≤ FormDomain Ω B`. -/
def subspaceRayleighInf {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (E : Submodule ℂ (FormDomain Ω B)) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ rayleighQuotient u = r}

theorem subspaceRayleighInf_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (E : Submodule ℂ (FormDomain Ω B)) : subspaceRayleighInf E =
      sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ rayleighQuotient u = r} := by unfold subspaceRayleighInf; rfl

theorem subspaceRayleighInf_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (E : Submodule ℂ (FormDomain Ω B)) : 0 ≤ subspaceRayleighInf E :=
  Real.sInf_nonneg fun _ ⟨u, _, _, hu⟩ ↦ hu ▸ rayleighQuotient_nonneg u

theorem subspaceRayleighInf_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {E : Submodule ℂ (FormDomain Ω B)} {u : FormDomain Ω B} (huE : u ∈ E) (hu : u ≠ 0) :
    subspaceRayleighInf E ≤ rayleighQuotient u :=
  abstractSubspaceInf_le rayleighQuotient_nonneg huE hu

theorem le_subspaceRayleighInf {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {E : Submodule ℂ (FormDomain Ω B)} (hE : (E : Set (FormDomain Ω B)).Nontrivial)
    {c : ℝ} (hc : ∀ u ∈ E, u ≠ 0 → c ≤ rayleighQuotient u) :
    c ≤ subspaceRayleighInf E := le_abstractSubspaceInf hE hc

/-- The `n`-th Courant–Fischer variational max-min eigenvalue `λ_n(Ω, B)` (`n ≥ 1`) of the
magnetic Dirichlet Laplacian on `Ω ⊆ ℝ²`. -/
def eigenvalue (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) (n : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ (F : FormDomain Ω B →ₗ[ℂ] (Fin (n - 1) → ℂ)),
    (LinearMap.ker F : Set (FormDomain Ω B)).Nontrivial ∧
    m = subspaceRayleighInf (LinearMap.ker F)}

theorem eigenvalue_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) (n : ℕ) :
    eigenvalue Ω B n = sSup {m : ℝ | ∃ (F : FormDomain Ω B →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set (FormDomain Ω B)).Nontrivial ∧
      m = subspaceRayleighInf (LinearMap.ker F)} := by unfold eigenvalue; rfl

theorem eigenvalue_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) (n : ℕ) :
    0 ≤ eigenvalue Ω B n := Real.sSup_nonneg fun _ ⟨_, _, hF⟩ ↦ hF ▸ subspaceRayleighInf_nonneg _

/-- On the empty open set `⊥`, every variational magnetic Dirichlet eigenvalue vanishes. -/
@[simp, grind =] theorem eigenvalue_bot (B : ℝ) (n : ℕ) : eigenvalue ⊥ B n = 0 := by
  rw [eigenvalue_def]; have := subsingleton_formDomain_bot B
  have hempty : {m : ℝ | ∃ (F : FormDomain ⊥ B →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set (FormDomain ⊥ B)).Nontrivial ∧
      m = subspaceRayleighInf (LinearMap.ker F)} = ∅ := by
    ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨x, _, y, _, hxy⟩, _⟩; exact hxy (Subsingleton.elim x y)
  rw [hempty, Real.sSup_empty]

private theorem rayleigh_le_of_orth_family {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {k : ℕ} {Φ : Fin k → FormDomain Ω B} (hne : ∀ j, Φ j ≠ 0)
    (horth : ∀ j i, j ≠ i →
      ⟪valueCLM Ω B (Φ j), valueCLM Ω B (Φ i)⟫_ℂ = 0 ∧ energyForm Ω B (Φ j) (Φ i) = 0)
    {u : FormDomain Ω B} (huL : u ∈ Submodule.span ℂ (Set.range Φ)) (hu0 : u ≠ 0) :
    rayleighQuotient u ≤ ∑ j : Fin k, rayleighQuotient (Φ j) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 huL
  have hL2 := norm_valueCLM_sum_sq Finset.univ c Φ fun i _ j _ hij ↦ (horth i j hij).1
  have hEn := energy_sum_sq Finset.univ c Φ fun i _ j _ hij ↦ (horth i j hij).2
  rw [rayleighQuotient_def, div_le_iff₀ (norm_valueCLM_sq_pos_iff.mpr hu0), hEn, hL2,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hleM := Finset.single_le_sum (fun i _ ↦ rayleighQuotient_nonneg (Φ i)) (Finset.mem_univ j)
  have hEq : energy Ω B (Φ j) = rayleighQuotient (Φ j) * ‖valueCLM Ω B (Φ j)‖ ^ 2 := by
    rw [rayleighQuotient_def, div_mul_cancel₀ _ (norm_valueCLM_sq_pos_iff.mpr (hne j)).ne']
  rw [hEq]; nlinarith [mul_nonneg (sq_nonneg ‖c j‖) (sq_nonneg ‖valueCLM Ω B (Φ j)‖)]

private theorem bddAbove_maxMinSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) (n : ℕ) :
    BddAbove {m : ℝ | ∃ (F : FormDomain Ω B →ₗ[ℂ] (Fin (n - 1) → ℂ)),
      (LinearMap.ker F : Set (FormDomain Ω B)).Nontrivial ∧
      m = subspaceRayleighInf (LinearMap.ker F)} := by
  obtain ⟨Φ, hne_Φ, horth⟩ := exists_disjoint_test_family hne B (max n 1)
  have hli := linearIndependent_of_l2_orth hne_Φ fun j i h ↦ (horth j i h).1
  let L : Submodule ℂ (FormDomain Ω B) := Submodule.span ℂ (Set.range Φ)
  have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range Φ)
  exact abstractMaxMin_bddAbove_of_finrank rayleighQuotient_nonneg
    (by rw [finrank_span_eq_card hli, Fintype.card_fin]; omega)
    fun _ huL hu0 ↦ rayleigh_le_of_orth_family hne_Φ horth huL hu0

/-- Variational magnetic Dirichlet eigenvalues are nondecreasing in `n`. -/
theorem eigenvalue_mono {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    eigenvalue Ω B m ≤ eigenvalue Ω B n :=
  abstractMaxMin_mono hmn (nontrivial_formDomain hne B) (bddAbove_maxMinSet hne B n)

/-- **Subspace upper bound**: if an `n`-dimensional complex subspace `L ≤ FormDomain Ω B` (`n ≥ 1`)
has Rayleigh quotient at most `M` on `L \ {0}`, then `eigenvalue Ω B n ≤ M`. -/
theorem eigenvalue_le_of_finrank {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {L : Submodule ℂ (FormDomain Ω B)} [FiniteDimensional ℂ L] {n : ℕ} (hn : 1 ≤ n)
    (hrank : Module.finrank ℂ L = n) {M : ℝ} (hM : ∀ u ∈ L, u ≠ 0 → rayleighQuotient u ≤ M) :
    eigenvalue Ω B n ≤ M := abstractMaxMin_le_of_finrank rayleighQuotient_nonneg hn hrank hM

/-- For `n = 1`, `eigenvalue Ω B 1` is the global infimum of the Rayleigh quotient over nonzero
elements of `FormDomain Ω B`. -/
theorem eigenvalue_one_eq_sInf {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) :
    eigenvalue Ω B 1 = sInf {r : ℝ | ∃ u : FormDomain Ω B, u ≠ 0 ∧ rayleighQuotient u = r} := by
  have hnt := nontrivial_formDomain hne B
  have hset : {m : ℝ | ∃ (F : FormDomain Ω B →ₗ[ℂ] (Fin (1 - 1) → ℂ)),
      (LinearMap.ker F : Set (FormDomain Ω B)).Nontrivial ∧
      m = subspaceRayleighInf (LinearMap.ker F)} =
      {subspaceRayleighInf (⊤ : Submodule ℂ (FormDomain Ω B))} := by
    ext m; refine ⟨fun ⟨F, _, hF⟩ ↦ ?_, fun hm ↦ ⟨0, by simpa using hnt, by simpa using hm⟩⟩
    simpa [show LinearMap.ker F = ⊤ from
      Submodule.eq_top_iff'.2 fun _ ↦ funext fun i ↦ Fin.elim0 i] using hF
  rw [eigenvalue_def, hset, csSup_singleton, subspaceRayleighInf_def]; simp

/-- The first variational eigenvalue is at most the Rayleigh quotient of any nonzero `u`. -/
theorem eigenvalue_one_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {u : FormDomain Ω B} (hu : u ≠ 0) : eigenvalue Ω B 1 ≤ rayleighQuotient u := by
  rw [eigenvalue_one_eq_sInf (nonempty_of_ne_zero hu) B]
  exact csInf_le ⟨0, fun _ ⟨v, _, hv⟩ ↦ hv ▸ rayleighQuotient_nonneg v⟩ ⟨u, hu, rfl⟩

/-- Poincaré inequality with constant `eigenvalue Ω B 1`. -/
theorem eigenvalue_one_mul_norm_sq_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) : eigenvalue Ω B 1 * ‖valueCLM Ω B u‖ ^ 2 ≤ energy Ω B u := by
  by_cases hu : u = 0
  · subst hu; rw [map_zero, norm_zero, sq, mul_zero, mul_zero]; exact energy_nonneg 0
  · exact (le_div_iff₀ (norm_valueCLM_sq_pos_iff.mpr hu)).mp (eigenvalue_one_le hu)

/-- Non-strict eigenvalue counting function `N(Ω, B, λ) = #{k ≥ 1 | λ_k(Ω, B) ≤ λ}`. -/
def countingLe (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ) : ℕ :=
  {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k ≤ lam}.ncard

theorem countingLe_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ) :
    countingLe Ω B lam = {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k ≤ lam}.ncard := by unfold countingLe; rfl

@[simp, grind =] theorem countingLe_bot (B lam : ℝ) : countingLe ⊥ B lam = 0 := by
  rw [countingLe_def]; simp_rw [eigenvalue_bot]
  rcases lt_or_ge lam 0 with hlam | hlam
  · rw [show {k : ℕ | 1 ≤ k ∧ (0 : ℝ) ≤ lam} = ∅ by ext; simp [hlam.not_ge], Set.ncard_empty]
  · rw [show {k : ℕ | 1 ≤ k ∧ (0 : ℝ) ≤ lam} = Set.Ici 1 by ext; simp [hlam],
      (Set.Ici_infinite 1).ncard]

theorem countingLe_eq_zero_of_neg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) {lam : ℝ}
    (hlam : lam < 0) : countingLe Ω B lam = 0 := by
  rw [countingLe_def, show {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k ≤ lam} = ∅ from
    eq_empty_of_forall_notMem fun k h ↦ by linarith [eigenvalue_nonneg Ω B k, h.2], Set.ncard_empty]

/-- Strict eigenvalue counting function `N_< (Ω, B, λ) = #{k ≥ 1 | λ_k(Ω, B) < λ}`. -/
def countingLt (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ) : ℕ :=
  {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam}.ncard

theorem countingLt_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ) :
    countingLt Ω B lam = {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam}.ncard := by unfold countingLt; rfl

@[simp, grind =] theorem countingLt_bot (B lam : ℝ) : countingLt ⊥ B lam = 0 := by
  rw [countingLt_def]; simp_rw [eigenvalue_bot]
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [show {k : ℕ | 1 ≤ k ∧ (0 : ℝ) < lam} = ∅ by ext; simp [hlam.not_gt], Set.ncard_empty]
  · rw [show {k : ℕ | 1 ≤ k ∧ (0 : ℝ) < lam} = Set.Ici 1 by ext; simp [hlam],
      (Set.Ici_infinite 1).ncard]

theorem countingLt_eq_zero_of_nonpos (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) {lam : ℝ}
    (hlam : lam ≤ 0) : countingLt Ω B lam = 0 := by
  rw [countingLt_def, show {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam} = ∅ from
    eq_empty_of_forall_notMem fun k h ↦ by linarith [eigenvalue_nonneg Ω B k, h.2], Set.ncard_empty]

theorem countingLt_le_countingLe (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ)
    (hfin : {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k ≤ lam}.Finite) :
    countingLt Ω B lam ≤ countingLe Ω B lam := Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1, hk.2.le⟩) hfin

/-- Spectral Riesz mean of order `γ` at threshold `lam`:
`R_γ(Ω, B, lam) = ∑_{k ≥ 1} (lam - λ_k(Ω, B))_+^γ` for `γ ≠ 0`, and `countingLt Ω B lam` for
`γ = 0`. -/
def rieszMean (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B γ lam : ℝ) : ℝ :=
  if γ = 0 then (countingLt Ω B lam : ℝ)
  else ∑' k : ℕ, if 1 ≤ k ∧ eigenvalue Ω B k < lam then (lam - eigenvalue Ω B k) ^ γ else 0

theorem rieszMean_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B γ lam : ℝ) :
    rieszMean Ω B γ lam = if γ = 0 then (countingLt Ω B lam : ℝ) else
      ∑' k : ℕ, if 1 ≤ k ∧ eigenvalue Ω B k < lam then (lam - eigenvalue Ω B k) ^ γ else 0 := by
  unfold rieszMean; rfl

@[simp, grind =] theorem rieszMean_zero_order (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ) :
    rieszMean Ω B 0 lam = (countingLt Ω B lam : ℝ) := by rw [rieszMean_def, ite_eq_left rfl]

theorem rieszMean_of_ne_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (lam : ℝ) : rieszMean Ω B γ lam = ∑' k : ℕ,
      if 1 ≤ k ∧ eigenvalue Ω B k < lam then (lam - eigenvalue Ω B k) ^ γ else 0 := by
  rw [rieszMean_def, ite_eq_right hγ]

theorem rieszMean_of_pos_order (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (lam : ℝ) : rieszMean Ω B γ lam = ∑' k : ℕ,
      if 1 ≤ k ∧ eigenvalue Ω B k < lam then (lam - eigenvalue Ω B k) ^ γ else 0 :=
  rieszMean_of_ne_zero Ω B hγ.ne' lam

theorem rieszMean_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B γ lam : ℝ) :
    0 ≤ rieszMean Ω B γ lam := by
  rw [rieszMean_def]; split_ifs with hγ
  · exact Nat.cast_nonneg _
  · exact tsum_nonneg fun k ↦ by
      split_ifs with hk; exacts [Real.rpow_nonneg (sub_pos.mpr hk.2).le _, le_rfl]

theorem rieszMean_mono_threshold (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hfin : {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam₂}.Finite) :
    rieszMean Ω B γ lam₁ ≤ rieszMean Ω B γ lam₂ := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · rw [rieszMean_zero_order, rieszMean_zero_order, Nat.cast_le, countingLt_def, countingLt_def]
    exact Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1, hk.2.trans_le hlam⟩) hfin
  · rw [rieszMean_of_pos_order Ω B hγpos, rieszMean_of_pos_order Ω B hγpos]
    have hfin1 : {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam₁}.Finite :=
      hfin.subset fun _ hk ↦ ⟨hk.1, hk.2.trans_le hlam⟩
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_of_ne_finset_zero (s := hfin1.toFinset) fun k hk ↦ ite_eq_right (by simpa using hk))
      (summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ ite_eq_right (by simpa using hk))
    split_ifs with h1 h2 h3
    · exact Real.rpow_le_rpow (sub_nonneg.mpr h1.2.le) (sub_le_sub_right hlam _) hγpos.le
    · exact absurd ⟨h1.1, h1.2.trans_le hlam⟩ h2
    · exact Real.rpow_nonneg (sub_nonneg.mpr h3.2.le) _
    · rfl

@[simp, grind =] theorem rieszMean_bot (B γ lam : ℝ) : rieszMean ⊥ B γ lam = 0 := by
  rw [rieszMean_def]; split_ifs with hγ
  · simp [countingLt_bot]
  · simp_rw [eigenvalue_bot]; rcases le_or_gt lam 0 with hlam | hlam
    · simp [hlam.not_gt]
    · refine tsum_eq_zero_of_not_summable fun hs ↦ ?_
      have hev : (fun k : ℕ ↦ if 1 ≤ k ∧ (0 : ℝ) < lam then (lam - 0) ^ γ else 0) =ᶠ[cofinite]
          fun _ ↦ lam ^ γ :=
        (Nat.cofinite_eq_atTop ▸ Filter.eventually_atTop).mpr ⟨1, fun k hk ↦ by simp [hk, hlam]⟩
      exact (Real.rpow_pos_of_pos hlam γ).ne'
        (tendsto_nhds_unique tendsto_const_nhds (hs.tendsto_cofinite_zero.congr' hev))

theorem rieszMean_eq_zero_of_nonpos (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B γ : ℝ) {lam : ℝ}
    (hlam : lam ≤ 0) : rieszMean Ω B γ lam = 0 := by
  rw [rieszMean_def]; split_ifs with hγ
  · simp [countingLt_eq_zero_of_nonpos Ω B hlam]
  · simp [show ∀ k : ℕ, ¬(1 ≤ k ∧ eigenvalue Ω B k < lam) from
      fun k h ↦ by linarith [eigenvalue_nonneg Ω B k, h.2]]

private theorem setOf_downward_eq_Icc {S : Set ℕ} (hfin : S.Finite)
    (h1 : ∀ k ∈ S, 1 ≤ k) (hdown : ∀ {j k : ℕ}, 1 ≤ j → j ≤ k → k ∈ S → j ∈ S) :
    S = Set.Icc 1 S.ncard := by
  ext k; simp only [Set.mem_Icc]; refine ⟨fun hk ↦ ⟨h1 k hk, ?_⟩, fun ⟨hk1, hkle⟩ ↦ ?_⟩
  · have hcard := Set.ncard_le_ncard (fun j (hj : j ∈ Set.Icc 1 k) ↦ hdown hj.1 hj.2 hk) hfin
    rw [← Finset.coe_Icc 1 k, Set.ncard_coe_finset, Nat.card_Icc] at hcard; omega
  · by_contra hnot
    have hcard := Set.ncard_le_ncard (fun j hj ↦ (⟨h1 j hj, by
      by_contra hlt; exact hnot (hdown hk1 (by omega) hj)⟩ : j ∈ Set.Icc 1 (k - 1)))
      (Set.finite_Icc 1 (k - 1))
    rw [← Finset.coe_Icc 1 (k - 1), Set.ncard_coe_finset, Nat.card_Icc] at hcard; omega

private theorem setOf_eigenvalue_lt_eq_Icc {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) {B lam : ℝ}
    (hfin : {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam}.Finite) :
    {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam} = Set.Icc 1 (countingLt Ω B lam) :=
  setOf_downward_eq_Icc hfin (fun _ hk ↦ hk.1)
    fun hj hjk hk ↦ ⟨hj, (eigenvalue_mono hne B hjk).trans_lt hk.2⟩

theorem rieszMean_eq_finsetSum (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    {γ lam : ℝ} (hγ : 0 < γ) (hfin : {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam}.Finite) :
    rieszMean Ω B γ lam =
      ∑ k ∈ Finset.Icc 1 (countingLt Ω B lam), (lam - eigenvalue Ω B k) ^ γ := by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin 2))).eq_empty_or_nonempty with hempty | hne
  · have hbot : Ω = ⊥ := Opens.ext hempty; subst hbot; rw [rieszMean_bot, countingLt_bot]; simp
  · rw [rieszMean_of_pos_order Ω B hγ]
    have hmem (k : ℕ) : (1 ≤ k ∧ eigenvalue Ω B k < lam) ↔ k ∈ Finset.Icc 1 (countingLt Ω B lam) :=
      by rw [← Finset.mem_coe, Finset.coe_Icc, ← setOf_eigenvalue_lt_eq_Icc hne hfin]; rfl
    rw [tsum_eq_sum (s := Finset.Icc 1 (countingLt Ω B lam))
      fun k hk ↦ ite_eq_right ((hmem k).not.mpr hk)]
    exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left ((hmem k).mpr hk)

end CourantFischerDefinitions

/-! ### Section 2: Domain Inclusion, Translation, and Field-Reversal Symmetries -/

section SymmetryInvariances

/-- **Domain monotonicity**: enlarging `Ω' ≤ Ω` does not increase any variational magnetic
Dirichlet eigenvalue. -/
theorem eigenvalue_anti_domain {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : Ω' ≤ Ω)
    (hne : (Ω' : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) (n : ℕ) :
    eigenvalue Ω B n ≤ eigenvalue Ω' B n :=
  abstractMaxMin_anti rayleighQuotient_nonneg (not_finiteDimensional_formDomain_of_nonempty hne B)
    (nontrivial_formDomain (hne.mono hsub) B) (bddAbove_maxMinSet hne B n)
    (embedDomain hsub B).toLinearMap
    (fun _ hu0 h0 ↦ hu0 ((embedDomain hsub B).injective (h0.trans (map_zero _).symm)))
    (rayleighQuotient_embedDomain hsub B)

/-- **Magnetic gauge translation invariance**: translating `Ω` by `x₀` preserves every
variational magnetic Dirichlet eigenvalue. -/
@[simp, grind =] theorem eigenvalue_translateOpen (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    eigenvalue (translateOpen x₀ Ω) B n = eigenvalue Ω B n :=
  abstractMaxMin_eq_of_semilinearEquiv (magTranslateDomain B x₀ Ω).symm.toLinearEquiv (fun w ↦ by
    simpa only [LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply] using
      (rayleighQuotient_magTranslateDomain B x₀ Ω ((magTranslateDomain B x₀ Ω).symm w)).symm) n

/-- **Field-reversal invariance**: reversing the magnetic field `B ↦ -B` preserves every
variational magnetic Dirichlet eigenvalue. -/
@[simp, grind =] theorem eigenvalue_neg_field (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (B : ℝ) (n : ℕ) : eigenvalue Ω (-B) n = eigenvalue Ω B n :=
  abstractMaxMin_eq_of_semilinearEquiv (conjDomain Ω B).symm.toLinearEquiv (fun w ↦ by
    simpa only [LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply] using
      (rayleighQuotient_conjDomain Ω B ((conjDomain Ω B).symm w)).symm) n

end SymmetryInvariances

/-! ### Section 3: Hilbert-Basis Identification and Discrete Resolvent Spectrum -/

section HilbertBasisIdentification

private theorem orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {b : ι → H} (hb : Orthonormal ℂ b)
    (i j : ι) : ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; rw [inner_self_eq_norm_sq_to_K, hb.1 i]; norm_num
  · exact hb.2 h

private theorem finite_setOf_le_of_tendsto {f : ℕ → ℝ} (htend : Tendsto f atTop atTop) (lam : ℝ) :
    {k : ℕ | f k ≤ lam}.Finite := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp htend (lam + 1)).exists_forall_of_atTop
  exact (Set.finite_Iio M).subset fun k (hk : f k ≤ lam) ↦ by
    by_contra hge; rw [Set.mem_Iio] at hge; linarith [hk, hM k (not_lt.mp hge)]

private theorem upper_and_bddAbove_of_orthonormal_eigenfamily
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ} {k : ℕ}
    {Φ : Fin (k + 1) → FormDomain Ω B} {ν : Fin (k + 1) → ℝ} {M : ℝ} (hM : ∀ i, ν i ≤ M)
    (hortho : ∀ i j, ⟪valueCLM Ω B (Φ i), valueCLM Ω B (Φ j)⟫_ℂ = if i = j then 1 else 0)
    (heig : ∀ i j, energyForm Ω B (Φ i) (Φ j) = if i = j then (ν i : ℂ) else 0) :
    eigenvalue Ω B (k + 1) ≤ M ∧
      BddAbove {m : ℝ | ∃ (F : FormDomain Ω B →ₗ[ℂ] (Fin k → ℂ)),
        (LinearMap.ker F : Set (FormDomain Ω B)).Nontrivial ∧
        m = subspaceRayleighInf (LinearMap.ker F)} := by
  have hne (i) : Φ i ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := hortho i i; rwa [ite_eq_left rfl, h0, map_zero, inner_zero_left] at h1
  have hli := linearIndependent_of_l2_orth hne fun i j hij ↦ by rw [hortho i j, ite_eq_right hij]
  let L : Submodule ℂ (FormDomain Ω B) := Submodule.span ℂ (Set.range Φ)
  have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range Φ)
  have hrank : Module.finrank ℂ L = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hray_le : ∀ u ∈ L, u ≠ 0 → rayleighQuotient u ≤ M := fun u huL hu0 ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 huL
    have hL2 : ‖valueCLM Ω B (∑ i : Fin (k + 1), c i • Φ i)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
      rw [norm_valueCLM_sum_sq Finset.univ c Φ fun i _ j _ hij ↦ by
        rw [hortho i j, ite_eq_right hij]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := congrArg RCLike.re (hortho i i)
      rw [ite_eq_left rfl, inner_self_eq_norm_sq, RCLike.one_re] at h1; rw [h1, mul_one]
    have hEn : energy Ω B (∑ i : Fin (k + 1), c i • Φ i) = ∑ i, ν i * ‖c i‖ ^ 2 := by
      rw [energy_sum_sq Finset.univ c Φ fun i _ j _ hij ↦ by rw [heig i j, ite_eq_right hij]]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.ofReal_injective (by
          rw [← energyForm_self_eq_energy, heig i i, ite_eq_left rfl] :
          (energy Ω B (Φ i) : ℂ) = (ν i : ℂ)), mul_comm]
    rw [rayleighQuotient_def, div_le_iff₀ (norm_valueCLM_sq_pos_iff.mpr hu0), hEn, hL2,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
  refine ⟨eigenvalue_le_of_finrank (by omega : 1 ≤ k + 1) hrank hray_le, ⟨M, ?_⟩⟩
  rintro _ ⟨F, _, rfl⟩
  obtain ⟨u, huL, hu0, huF⟩ := exists_nonzero_mem_inter_ker_abstract (L := L) (by omega) F
  exact (subspaceRayleighInf_le huF hu0).trans (hray_le u huL hu0)

/-- **Bessel–Parseval lower bound on orthogonal complements in `FormDomain Ω B`**: if
`(basis, μ, eigvec)` is an `L²(Ω; ℂ)`-orthonormal `FormDomain Ω B` eigenbasis with nondecreasing
eigenvalues `μ`, then every `v ∈ FormDomain Ω B` orthogonal in `L²(Ω; ℂ)` to
`basis 0, …, basis (k - 1)` satisfies `μ k * ‖valueCLM Ω B v‖² ≤ energy Ω B v`. -/
theorem mul_norm_valueCLM_sq_le_energy_of_ortho
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → FormDomain Ω B} (hmono : Monotone μ)
    (hval : ∀ j, valueCLM Ω B (eigvec j) = basis j)
    (heig : ∀ j (v : FormDomain Ω B),
      energyForm Ω B (eigvec j) v = (μ j : ℂ) * ⟪valueCLM Ω B (eigvec j), valueCLM Ω B v⟫_ℂ)
    (k : ℕ) (v : FormDomain Ω B) (hortho : ∀ i < k, ⟪basis i, valueCLM Ω B v⟫_ℂ = 0) :
    μ k * ‖valueCLM Ω B v‖ ^ 2 ≤ energy Ω B v := by
  let c : ℕ → ℂ := fun j ↦ basis.repr (valueCLM Ω B v) j
  have hc_eq (j : ℕ) : c j = ⟪basis j, valueCLM Ω B v⟫_ℂ := basis.repr_apply_apply _ j
  have hae (i j : ℕ) :
      energyForm Ω B (eigvec i) (eigvec j) = if i = j then (μ i : ℂ) else 0 := by
    rw [heig i (eigvec j), hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
    split_ifs <;> ring
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, μ j * ‖c j‖ ^ 2 ≤ energy Ω B v := by
    let sN := ∑ j ∈ Finset.range N, c j • eigvec j
    have hsNv_re : (energyForm Ω B sN v).re = ∑ j ∈ Finset.range N, μ j * ‖c j‖ ^ 2 := by
      have hsNv_c : energyForm Ω B sN v = ((∑ j ∈ Finset.range N, μ j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← sesqEnergyForm_apply, map_sum, sum_apply]; push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smulₛₗ, smul_apply, smul_eq_mul, sesqEnergyForm_apply, heig j v, hval j, ← hc_eq j,
          mul_left_comm, mul_comm (starRingEnd ℂ (c j)) (c j), Complex.mul_conj']
      rw [hsNv_c, Complex.ofReal_re]
    have hsNsN : energy Ω B sN = ∑ j ∈ Finset.range N, μ j * ‖c j‖ ^ 2 := by
      rw [energy_sum_sq _ c eigvec fun i _ j _ hij ↦ by rw [hae i j, ite_eq_right hij]]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Complex.ofReal_injective (by rw [← energyForm_self_eq_energy, hae j j,
          ite_eq_left rfl] : (energy Ω B (eigvec j) : ℂ) = (μ j : ℂ)), mul_comm]
    have hnn := energy_nonneg (v - sN); rw [energy_sub_eq, hsNv_re, hsNsN] at hnn; linarith
  have hpartial (N : ℕ) : μ k * ∑ j ∈ Finset.range N, ‖c j‖ ^ 2 ≤ energy Ω B v := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · simp [hc_eq, hortho j hjk]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hhas : HasSum (fun j : ℕ ↦ ‖c j‖ ^ 2) (‖valueCLM Ω B v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (basis.repr (valueCLM Ω B v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun j ↦ by simp [c]
  exact le_of_tendsto (hhas.tendsto_sum_nat.const_mul (μ k)) (Eventually.of_forall hpartial)

private theorem rieszMean_eq_tsum_of_hilbertBasis
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ} {μ : ℕ → ℝ} (htend : Tendsto μ atTop atTop)
    (heig : ∀ k, eigenvalue Ω B (k + 1) = μ k) {γ : ℝ} (hγ : γ ≠ 0) (lam : ℝ) :
    rieszMean Ω B γ lam = ∑' j : ℕ, if μ j < lam then (lam - μ j) ^ γ else 0 := by
  rw [rieszMean_of_ne_zero Ω B hγ]
  have hfin_μ : {j : ℕ | μ j < lam}.Finite :=
    (finite_setOf_le_of_tendsto htend lam).subset fun _ (h : μ _ < lam) ↦ h.le
  have hfin_k : {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam}.Finite :=
    (hfin_μ.image (· + 1)).subset fun k ⟨hk1, hk⟩ ↦
      ⟨k - 1, by simpa [← heig (k - 1), Nat.sub_add_cancel hk1] using hk, Nat.sub_add_cancel hk1⟩
  have hsum : Summable (fun k : ℕ ↦
      if 1 ≤ k ∧ eigenvalue Ω B k < lam then (lam - eigenvalue Ω B k) ^ γ else 0) :=
    summable_of_ne_finset_zero (s := hfin_k.toFinset) fun _ hk ↦ ite_eq_right (by simpa using hk)
  rw [hsum.tsum_eq_zero_add, ite_eq_right (fun h ↦ by omega), zero_add]
  exact tsum_congr fun j ↦ by simp [heig j]

/-- **General Hilbert-eigenbasis identification**: if `(basis, μ, eigvec)` is an
`L²(Ω; ℂ)`-orthonormal `FormDomain Ω B` eigenbasis with nondecreasing divergent eigenvalues `μ`,
then `eigenvalue Ω B (k + 1) = μ k` for all `k ∈ ℕ`, every sublevel set is finite,
`countingLe`/`countingLt`/`rieszMean` and multiplicities match `μ`. -/
theorem eigenvalue_and_counting_of_hilbertBasis
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → FormDomain Ω B}
    (hmono : Monotone μ) (htend : Tendsto μ atTop atTop)
    (hval : ∀ j, valueCLM Ω B (eigvec j) = basis j)
    (heig : ∀ j (v : FormDomain Ω B),
      energyForm Ω B (eigvec j) v = (μ j : ℂ) * ⟪valueCLM Ω B (eigvec j), valueCLM Ω B v⟫_ℂ) :
    (∀ k, eigenvalue Ω B (k + 1) = μ k) ∧
    (∀ lam, {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k ≤ lam}.Finite) ∧
    (∀ lam, countingLe Ω B lam = {j : ℕ | μ j ≤ lam}.ncard) ∧
    (∀ lam, countingLt Ω B lam = {j : ℕ | μ j < lam}.ncard) ∧
    (∀ r, {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k = r}.ncard = {j : ℕ | μ j = r}.ncard) ∧
    (∀ γ lam, 0 < γ →
      rieszMean Ω B γ lam = ∑' j : ℕ, if μ j < lam then (lam - μ j) ^ γ else 0) := by
  have hortho (i j : ℕ) :
      ⟪valueCLM Ω B (eigvec i), valueCLM Ω B (eigvec j)⟫_ℂ = if i = j then 1 else 0 := by
    rw [hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  have heig_form (i j : ℕ) :
      energyForm Ω B (eigvec i) (eigvec j) = if i = j then (μ i : ℂ) else 0 := by
    rw [heig i (eigvec j), hortho i j]; split_ifs <;> ring
  have heq_eig : ∀ k, eigenvalue Ω B (k + 1) = μ k := fun k ↦ by
    obtain ⟨hup, hbdd⟩ := upper_and_bddAbove_of_orthonormal_eigenfamily
      (Φ := fun i : Fin (k + 1) ↦ eigvec i.val) (ν := fun i : Fin (k + 1) ↦ μ i.val)
      (M := μ k) (fun i ↦ hmono (Nat.lt_succ_iff.mp i.isLt))
      (fun i j ↦ by simpa only [Fin.ext_iff] using hortho i.val j.val)
      (fun i j ↦ by simpa only [Fin.ext_iff] using heig_form i.val j.val)
    refine le_antisymm hup ?_; rw [eigenvalue_def, Nat.add_sub_cancel]
    let F₀ : FormDomain Ω B →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i : Fin k ↦
      (innerSL ℂ (basis i.val)).toLinearMap.comp (valueCLM Ω B).toLinearMap
    have heigk_ne : eigvec k ≠ 0 := fun h0 ↦ by
      have h1 := basis.orthonormal.1 k; rw [← hval k, h0, map_zero, norm_zero] at h1; norm_num at h1
    have heigk_ker : eigvec k ∈ LinearMap.ker F₀ := LinearMap.mem_ker.mpr <| funext fun i ↦ by
      simp only [F₀, LinearMap.pi_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
        comp_apply, innerSL_apply_apply, Pi.zero_apply, hval k]
      exact basis.orthonormal.2 (ne_of_lt i.isLt)
    have hker_nt : (LinearMap.ker F₀ : Set _).Nontrivial :=
      ⟨eigvec k, heigk_ker, 0, (LinearMap.ker F₀).zero_mem, heigk_ne⟩
    refine (le_subspaceRayleighInf hker_nt fun v hvF hv0 ↦ ?_).trans
      (le_csSup hbdd ⟨F₀, hker_nt, rfl⟩)
    rw [rayleighQuotient_def, le_div_iff₀ (norm_valueCLM_sq_pos_iff.mpr hv0)]
    refine mul_norm_valueCLM_sq_le_energy_of_ortho hmono hval heig k v fun i hi ↦ ?_
    simpa only [F₀, LinearMap.pi_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
      comp_apply, innerSL_apply_apply, Pi.zero_apply] using
      congrFun (LinearMap.mem_ker.mp hvF) ⟨i, hi⟩
  have himg_pred (P : ℝ → Prop) :
      {k : ℕ | 1 ≤ k ∧ P (eigenvalue Ω B k)} = (· + 1) '' {j : ℕ | P (μ j)} := by
    ext k; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hk1, hkP⟩ ↦ ⟨k - 1, by rwa [← heq_eig (k - 1), show k - 1 + 1 = k by omega],
      by omega⟩, fun ⟨j, hj, hjk⟩ ↦ hjk ▸ ⟨by omega, by rwa [heq_eig j]⟩⟩
  have hncard (P : ℝ → Prop) :
      {k : ℕ | 1 ≤ k ∧ P (eigenvalue Ω B k)}.ncard = {j : ℕ | P (μ j)}.ncard := by
    rw [himg_pred P, Set.ncard_image_of_injective _ (add_left_injective 1)]
  exact ⟨heq_eig, fun lam ↦ himg_pred (· ≤ lam) ▸ (finite_setOf_le_of_tendsto htend lam).image _,
    fun lam ↦ hncard (· ≤ lam), fun lam ↦ hncard (· < lam), fun r ↦ hncard (· = r),
    fun γ lam hγ ↦ rieszMean_eq_tsum_of_hilbertBasis htend heq_eig hγ.ne' lam⟩

private theorem countable_hilbertBasis_aux
    {ι : Type*} [Countable ι] [Infinite ι] {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {basis : HilbertBasis ι ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))}
    {μ : ι → ℝ} {eigvec : ι → FormDomain Ω B}
    (hfin : ∀ lam, {i : ι | μ i ≤ lam}.Finite) (hval : ∀ i, valueCLM Ω B (eigvec i) = basis i)
    (heig : ∀ i (v : FormDomain Ω B),
      energyForm Ω B (eigvec i) v = (μ i : ℂ) * ⟪valueCLM Ω B (eigvec i), valueCLM Ω B v⟫_ℂ) :
    ∃ e : ℕ ≃ ι, (∀ k, eigenvalue Ω B (k + 1) = μ (e k)) ∧
      (∀ lam, countingLe Ω B lam = {j : ℕ | μ (e j) ≤ lam}.ncard) ∧
      (∀ lam, countingLt Ω B lam = {j : ℕ | μ (e j) < lam}.ncard) ∧
      (∀ r, {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k = r}.ncard = {j : ℕ | μ (e j) = r}.ncard) ∧
      (∀ {γ : ℝ}, γ ≠ 0 → ∀ lam,
        rieszMean Ω B γ lam = ∑' i : ι, if μ i < lam then (lam - μ i) ^ γ else 0) := by
  let _ := ‹Countable ι›
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le μ hfin
  have htend := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective
  let basis' : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
    HilbertBasis.mk (basis.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, basis.dense_span])
  have hres := eigenvalue_and_counting_of_hilbertBasis (basis := basis') (μ := μ ∘ e)
    (eigvec := eigvec ∘ e) he htend (fun j ↦ (hval (e j)).trans (by simp [basis']))
    (fun j v ↦ heig (e j) v)
  exact ⟨e, hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, fun hγ lam ↦ by
    rw [rieszMean_eq_tsum_of_hilbertBasis htend hres.1 hγ lam]
    exact Equiv.tsum_eq e (fun i ↦ if μ i < lam then (lam - μ i) ^ _ else 0)⟩

/-- **Countable Hilbert-eigenbasis identification**: for any infinite index type `ι` and any
`L²(Ω; ℂ)`-orthonormal `FormDomain Ω B` eigenbasis indexed by `ι` with finite sublevel sets
`{i | μ i ≤ lam}.Finite`, `countingLe`, `countingLt`, `rieszMean`, and eigenvalue multiplicities
match `μ` on `ι`. -/
theorem eigenvalue_and_counting_of_countable_hilbertBasis
    {ι : Type*} [Countable ι] [Infinite ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {basis : HilbertBasis ι ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))}
    {μ : ι → ℝ} {eigvec : ι → FormDomain Ω B}
    (hfin : ∀ lam, {i : ι | μ i ≤ lam}.Finite) (hval : ∀ i, valueCLM Ω B (eigvec i) = basis i)
    (heig : ∀ i (v : FormDomain Ω B),
      energyForm Ω B (eigvec i) v = (μ i : ℂ) * ⟪valueCLM Ω B (eigvec i), valueCLM Ω B v⟫_ℂ) :
    (∀ lam, countingLe Ω B lam = {i : ι | μ i ≤ lam}.ncard) ∧
    (∀ lam, countingLt Ω B lam = {i : ι | μ i < lam}.ncard) ∧
    (∀ r, {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k = r}.ncard = {i : ι | μ i = r}.ncard) ∧
    (∀ k, ∃ i, eigenvalue Ω B (k + 1) = μ i) ∧ (∀ i, ∃ k ≥ 1, eigenvalue Ω B k = μ i) ∧
    (∀ γ lam, 0 < γ →
      rieszMean Ω B γ lam = ∑' i : ι, if μ i < lam then (lam - μ i) ^ γ else 0) := by
  obtain ⟨e, heig', hle, hlt, hmult, hriesz⟩ := countable_hilbertBasis_aux hfin hval heig
  have hncard (P : ℝ → Prop) : {j : ℕ | P (μ (e j))}.ncard = {i : ι | P (μ i)}.ncard :=
    (Set.ncard_image_of_injective _ e.injective).symm.trans <| congrArg Set.ncard <| by
      ext i; exact ⟨fun ⟨j, hj, hji⟩ ↦ hji ▸ hj, fun hi ↦ ⟨e.symm i, by simpa using hi, by simp⟩⟩
  exact ⟨fun lam ↦ (hle lam).trans (hncard (· ≤ lam)), fun lam ↦ (hlt lam).trans (hncard (· < lam)),
    fun r ↦ (hmult r).trans (hncard (· = r)), fun k ↦ ⟨e k, heig' k⟩,
    fun i ↦ ⟨e.symm i + 1, by omega, by rw [heig' (e.symm i), e.apply_symm_apply]⟩,
    fun γ lam hγ ↦ hriesz hγ.ne' lam⟩

private theorem eq_zero_of_forall_inner_valueCLM_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hf : ∀ v : FormDomain Ω B, ⟪valueCLM Ω B v, f⟫_ℂ = 0) : f = 0 :=
  inner_self_eq_zero.mp <| Set.mem_singleton_iff.mp <| closure_minimal
    (by rintro _ ⟨v, rfl⟩; exact hf v)
    (isClosed_singleton.preimage (continuous_id.inner continuous_const))
    ((denseRange_valueCLM Ω B) f)

private theorem sesqEnergyForm_herm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    (u v : FormDomain Ω B) : starRingEnd ℂ (sesqEnergyForm Ω B u v) = sesqEnergyForm Ω B v u := by
  simp only [sesqEnergyForm_apply]; exact energyForm_conj_symm u v

private theorem formInv_ker_eq_bot {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) :
    LinearMap.ker (MagneticSchrodinger.formInv (valueCLM Ω B) (sesqEnergyForm Ω B)
      (sesqEnergyForm_herm Ω B) (isSesqCoercive_sesqEnergyForm hfin B) :
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ[ℂ]
        Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun F hTF ↦
    eq_zero_of_forall_inner_valueCLM_eq_zero (B := B) fun v ↦ ?_
  have hV0 : MagneticSchrodinger.formInvV (valueCLM Ω B) (sesqEnergyForm Ω B)
      (sesqEnergyForm_herm Ω B) (isSesqCoercive_sesqEnergyForm hfin B) F = 0 :=
    valueCLM_injective Ω B (by
      simpa only [ContinuousLinearMap.coe_coe, MagneticSchrodinger.formInv_apply, map_zero]
        using hTF)
  have h1 := MagneticSchrodinger.apply_formInvV (ι := valueCLM Ω B) (q := sesqEnergyForm Ω B)
    (sesqEnergyForm_herm Ω B) (isSesqCoercive_sesqEnergyForm hfin B) F v
  rw [hV0, map_zero] at h1; exact h1.symm

private theorem exists_magnetic_raw_eigenbasis
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) :
    ∃ (s : Set (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
      (b : HilbertBasis s ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
      (κ : s → ℝ) (eigvec_s : s → FormDomain Ω B),
      Infinite s ∧ (∀ x, 0 < κ x) ∧ (∀ lam, {x : s | κ x ≤ lam}.Finite) ∧
      (∀ x, valueCLM Ω B (eigvec_s x) = b x) ∧
      (∀ x (v : FormDomain Ω B), energyForm Ω B (eigvec_s x) v =
        (κ x : ℂ) * ⟪valueCLM Ω B (eigvec_s x), valueCLM Ω B v⟫_ℂ) := by
  have hq_h := sesqEnergyForm_herm Ω B; have hq_c := isSesqCoercive_sesqEnergyForm hfin B
  have hT_comp := MagneticSchrodinger.isCompactOperator_formInv
    (isCompactOperator_valueCLM hfin B) hq_h hq_c
  have hT_sym := MagneticSchrodinger.formInv_isSymmetric (ι := valueCLM Ω B)
    (q := sesqEnergyForm Ω B) hq_h hq_c
  obtain ⟨s, b, ν, hb_coe, hν_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      hT_comp hT_sym (formInv_ker_eq_bot hfin B)
  have hTb (x : s) : MagneticSchrodinger.formInv (valueCLM Ω B) (sesqEnergyForm Ω B)
      hq_h hq_c (b x) = ν x • b x := by
    simpa only [hb_coe, ContinuousLinearMap.coe_coe] using (hev x).apply_eq_smul
  let μ₀ : s → ℝ := fun x ↦ energy Ω B
    (MagneticSchrodinger.formInvV (valueCLM Ω B) (sesqEnergyForm Ω B) hq_h hq_c (b x))
  have hμ₀_eq (x : s) : (μ₀ x : ℂ) = ν x := by
    have h1 := (MagneticSchrodinger.inner_formInv_eq (ι := valueCLM Ω B) hq_h hq_c (b x) (b x)).symm
    rw [sesqEnergyForm_apply, energyForm_self_eq_energy] at h1
    refine h1.trans (by
      rw [hTb x, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 x]; norm_num)
  have hμ₀_pos (x : s) : 0 < μ₀ x := lt_of_le_of_ne (energy_nonneg _)
    (fun h0 ↦ hν_ne x (by rw [← hμ₀_eq x, ← h0, Complex.ofReal_zero]))
  let κ : s → ℝ := fun x ↦ (μ₀ x)⁻¹
  have hκ_pos (x : s) : 0 < κ x := inv_pos.mpr (hμ₀_pos x)
  have hκ_inv (x : s) : ((κ x)⁻¹ : ℂ) = ν x := by
    dsimp only [κ]; rw [Complex.ofReal_inv, inv_inv, hμ₀_eq x]
  let eigvec_s : s → FormDomain Ω B := fun x ↦ (κ x : ℂ) •
    MagneticSchrodinger.formInvV (valueCLM Ω B) (sesqEnergyForm Ω B) hq_h hq_c (b x)
  have hval_s (x : s) : valueCLM Ω B (eigvec_s x) = b x := by
    dsimp only [eigvec_s]; rw [map_smul, ← MagneticSchrodinger.formInv_apply hq_h hq_c (b x), hTb x,
      ← hκ_inv x, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (hκ_pos x).ne', Complex.ofReal_one, one_smul]
  have heig_s (x : s) (v : FormDomain Ω B) : energyForm Ω B (eigvec_s x) v =
      (κ x : ℂ) * ⟪valueCLM Ω B (eigvec_s x), valueCLM Ω B v⟫_ℂ := by
    have h1 : energyForm Ω B v (eigvec_s x) = (κ x : ℂ) * ⟪valueCLM Ω B v, b x⟫_ℂ := by
      dsimp only [eigvec_s]
      rw [← sesqEnergyForm_apply, map_smul, smul_eq_mul, MagneticSchrodinger.apply_formInvV
        (ι := valueCLM Ω B) (q := sesqEnergyForm Ω B) hq_h hq_c (b x) v]
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [energyForm_conj_symm, map_mul, Complex.conj_ofReal, inner_conj_symm] at h2
    exact h2.trans (congrArg (fun z ↦ (κ x : ℂ) * ⟪z, valueCLM Ω B v⟫_ℂ) (hval_s x).symm)
  have hnorm_Tb (x : s) : ‖MagneticSchrodinger.formInv (valueCLM Ω B) (sesqEnergyForm Ω B) hq_h hq_c
      (b x)‖ = (κ x)⁻¹ := by
    rw [hTb x, norm_smul, b.orthonormal.1 x, mul_one, ← hκ_inv x, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hκ_pos x))]
  have hfin_sub (lam : ℝ) : {x : s | κ x ≤ lam}.Finite := by
    rcases le_or_gt lam 0 with hlam | hlam
    · exact finite_empty.subset fun x hx ↦ absurd ((hκ_pos x).trans_le hx) hlam.not_gt
    refine (Orthonormal.finite_setOf_le_norm_apply b.orthonormal hT_comp
      (inv_pos.mpr hlam)).subset fun x (hx : κ x ≤ lam) ↦ ?_
    change lam⁻¹ ≤ ‖MagneticSchrodinger.formInv (valueCLM Ω B) (sesqEnergyForm Ω B) hq_h hq_c (b x)‖
    rw [hnorm_Tb x]; exact inv_anti₀ (hκ_pos x) hx
  have hinf : Infinite s := by
    rw [← not_finite_iff_infinite]; intro hs; have := Fintype.ofFinite s
    exact not_finiteDimensional_Lp_of_nonempty hne
      (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  exact ⟨s, b, κ, eigvec_s, hinf, hκ_pos, hfin_sub, hval_s, heig_s⟩

/-- **Discrete magnetic Dirichlet eigenbasis on finite-measure open sets**: for any nonempty open
subset `Ω ⊆ ℝ²` of finite Lebesgue measure and `B ∈ ℝ`, there exist an `L²(Ω; ℂ)`-orthonormal
Hilbert basis `basis` and eigenfunctions `eigvec : ℕ → FormDomain Ω B` realizing the variational
eigenvalues `eigenvalue Ω B (k + 1)`. -/
theorem exists_magnetic_hilbertBasis
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) :
    ∃ (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
      (eigvec : ℕ → FormDomain Ω B), (∀ k, valueCLM Ω B (eigvec k) = basis k) ∧
      (∀ k (v : FormDomain Ω B), energyForm Ω B (eigvec k) v =
        (eigenvalue Ω B (k + 1) : ℂ) * ⟪valueCLM Ω B (eigvec k), valueCLM Ω B v⟫_ℂ) ∧
      0 < eigenvalue Ω B 1 ∧ Tendsto (eigenvalue Ω B) atTop atTop := by
  obtain ⟨s, b, κ, eigvec_s, _, hκ_pos, hfin_sub, hval_s, heig_s⟩ :=
    exists_magnetic_raw_eigenbasis hne hfin B
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le κ hfin_sub
  have htend := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin_sub e.injective
  let basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, b.dense_span])
  have hval (k : ℕ) : valueCLM Ω B (eigvec_s (e k)) = basis k :=
    (hval_s (e k)).trans (by simp [basis])
  have hres := eigenvalue_and_counting_of_hilbertBasis (basis := basis) (μ := κ ∘ e)
    (eigvec := eigvec_s ∘ e) he htend hval (fun k v ↦ heig_s (e k) v)
  exact ⟨basis, eigvec_s ∘ e, hval, fun k v ↦ (hres.1 k).symm ▸ heig_s (e k) v,
    hres.1 0 ▸ hκ_pos (e 0), (tendsto_add_atTop_iff_nat 1).mp ((funext hres.1 : _ = κ ∘ e) ▸ htend)⟩

theorem eigenvalue_one_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) : 0 < eigenvalue Ω B 1 :=
  (exists_magnetic_hilbertBasis hne hfin B).choose_spec.choose_spec.2.2.1

theorem eigenvalue_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < eigenvalue Ω B k := (eigenvalue_one_pos hne hfin B).trans_le (eigenvalue_mono hne B hk)

theorem tendsto_eigenvalue_atTop {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) :
    Tendsto (eigenvalue Ω B) atTop atTop :=
  (exists_magnetic_hilbertBasis hne hfin B).choose_spec.choose_spec.2.2.2

theorem finite_setOf_eigenvalue_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) :
    {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k ≤ lam}.Finite :=
  (finite_setOf_le_of_tendsto (tendsto_eigenvalue_atTop hne hfin B) lam).subset fun _ hk ↦ hk.2

theorem finite_setOf_eigenvalue_lt {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) :
    {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < lam}.Finite :=
  (finite_setOf_eigenvalue_le hne hfin B lam).subset fun _ hk ↦ ⟨hk.1, hk.2.le⟩

private theorem setOf_eigenvalue_le_eq_Icc {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) :
    {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k ≤ lam} = Set.Icc 1 (countingLe Ω B lam) :=
  setOf_downward_eq_Icc (finite_setOf_eigenvalue_le hne hfin B lam) (fun _ hk ↦ hk.1)
    fun hj hjk hk ↦ ⟨hj, (eigenvalue_mono hne B hjk).trans hk.2⟩

theorem eigenvalue_le_iff_le_countingLe {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    eigenvalue Ω B k ≤ lam ↔ k ≤ countingLe Ω B lam := by
  simpa [hk] using Set.ext_iff.mp (setOf_eigenvalue_le_eq_Icc hne hfin B lam) k

theorem lt_eigenvalue_iff_countingLe_lt {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    lam < eigenvalue Ω B k ↔ countingLe Ω B lam < k := by
  rw [← not_le, eigenvalue_le_iff_le_countingLe hne hfin B lam hk, not_le]

theorem eigenvalue_lt_iff_le_countingLt {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    eigenvalue Ω B k < lam ↔ k ≤ countingLt Ω B lam := by
  simpa [hk] using Set.ext_iff.mp
    (setOf_eigenvalue_lt_eq_Icc hne (finite_setOf_eigenvalue_lt hne hfin B lam)) k

theorem le_eigenvalue_iff_countingLt_lt {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    lam ≤ eigenvalue Ω B k ↔ countingLt Ω B lam < k := by
  rw [← not_lt, eigenvalue_lt_iff_le_countingLt hne hfin B lam hk, not_le]

theorem countingLe_mono {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) : countingLe Ω B lam₁ ≤ countingLe Ω B lam₂ :=
  Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1, hk.2.trans h⟩) (finite_setOf_eigenvalue_le hne hfin B lam₂)

theorem countingLt_mono {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) : countingLt Ω B lam₁ ≤ countingLt Ω B lam₂ :=
  Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1, hk.2.trans_le h⟩)
    (finite_setOf_eigenvalue_lt hne hfin B lam₂)

theorem countingLe_mono_domain {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : Ω₁ ≤ Ω₂)
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin₂ : volume (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) :
    countingLe Ω₁ B lam ≤ countingLe Ω₂ B lam :=
  Set.ncard_le_ncard (fun k hk ↦ ⟨hk.1, (eigenvalue_anti_domain hsub hne₁ B k).trans hk.2⟩)
    (finite_setOf_eigenvalue_le (hne₁.mono hsub) hfin₂ B lam)

theorem countingLt_mono_domain {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : Ω₁ ≤ Ω₂)
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin₂ : volume (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) :
    countingLt Ω₁ B lam ≤ countingLt Ω₂ B lam :=
  Set.ncard_le_ncard (fun k hk ↦ ⟨hk.1, (eigenvalue_anti_domain hsub hne₁ B k).trans_lt hk.2⟩)
    (finite_setOf_eigenvalue_lt (hne₁.mono hsub) hfin₂ B lam)

@[simp, grind =] theorem countingLe_translateOpen (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (lam : ℝ) :
    countingLe (translateOpen x₀ Ω) B lam = countingLe Ω B lam := by
  simp only [countingLe_def, eigenvalue_translateOpen]

@[simp, grind =] theorem countingLt_translateOpen (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (lam : ℝ) :
    countingLt (translateOpen x₀ Ω) B lam = countingLt Ω B lam := by
  simp only [countingLt_def, eigenvalue_translateOpen]

@[simp, grind =] theorem rieszMean_translateOpen (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (γ lam : ℝ) :
    rieszMean (translateOpen x₀ Ω) B γ lam = rieszMean Ω B γ lam := by
  simp only [rieszMean_def, countingLt_translateOpen, eigenvalue_translateOpen]

@[simp, grind =] theorem countingLe_neg_field (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ) :
    countingLe Ω (-B) lam = countingLe Ω B lam := by
  simp only [countingLe_def, eigenvalue_neg_field]

@[simp, grind =] theorem countingLt_neg_field (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B lam : ℝ) :
    countingLt Ω (-B) lam = countingLt Ω B lam := by
  simp only [countingLt_def, eigenvalue_neg_field]

@[simp, grind =] theorem rieszMean_neg_field (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B γ lam : ℝ) :
    rieszMean Ω (-B) γ lam = rieszMean Ω B γ lam := by
  simp only [rieszMean_def, countingLt_neg_field, eigenvalue_neg_field]

end HilbertBasisIdentification

/-! ### Section 4: Finite Disjoint-Union Spectral Decomposition -/

section FiniteDisjointUnion

/-- On a pairwise-disjoint union `⨆ i, Ωs i` of open sets in `ℝ²`, restricting a smooth test
function `φ` to any component `Ωs j` yields a smooth compactly supported test function on `Ωs j`. -/
theorem isTestFunOn_indicator_of_pairwiseDisjoint
    {N : ℕ} {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2)))))
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn (⨆ i, Ωs i) φ) (j : Fin N) :
    IsTestFunOn (Ωs j) ((Ωs j : Set (EuclideanSpace ℝ (Fin 2))).indicator φ) := by
  obtain ⟨hφ_cd, hφ_cs, hφ_ts⟩ := isTestFunOn_iff.mp hφ
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := (Ωs j : Set (EuclideanSpace ℝ (Fin 2))).indicator φ
  let K : Set (EuclideanSpace ℝ (Fin 2)) := tsupport φ ∩ (Ωs j : Set (EuclideanSpace ℝ (Fin 2)))
  have hK_eq : K = tsupport φ \ ⋃ (i : Fin N) (_ : i ≠ j), (Ωs i : Set _) := by
    ext x; simp only [K, mem_inter_iff, Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
    refine ⟨fun ⟨hxts, hxj⟩ ↦ ⟨hxts, fun i hij hxi ↦
      Set.disjoint_left.mp (hdisj hij.symm) hxj hxi⟩, fun ⟨hxts, hnot⟩ ↦ ⟨hxts, ?_⟩⟩
    obtain ⟨i, hxi⟩ := (Opens.coe_iSup Ωs ▸ mem_iUnion).mp (hφ_ts hxts)
    by_cases hij : i = j <;> [exact hij ▸ hxi; exact absurd hxi (hnot i hij)]
  have hK_closed : IsClosed K := hK_eq ▸
    (isClosed_tsupport φ).sdiff (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (Ωs i).isOpen)
  have hK_compact : IsCompact K := hφ_cs.isCompact.of_isClosed_subset hK_closed inter_subset_left
  have hsupp_sub : Function.support ψ ⊆ K := fun x hx ↦ by
    by_cases hxj : x ∈ (Ωs j : Set (EuclideanSpace ℝ (Fin 2)))
    · exact ⟨subset_tsupport φ (by simpa [ψ, hxj] using hx), hxj⟩
    · exact absurd (indicator_of_notMem hxj φ) (mem_support.mp hx)
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) ψ := (contDiff_iff_contDiffAt).mpr fun x ↦ by
    by_cases hxj : x ∈ (Ωs j : Set (EuclideanSpace ℝ (Fin 2)))
    · exact hφ_cd.contDiffAt.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(Ωs j : Set _), (Ωs j).isOpen.mem_nhds hxj, fun _ hy ↦ indicator_of_mem hy φ⟩)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Kᶜ, hK_closed.isOpen_compl.mem_nhds fun hK ↦
          hxj hK.2, fun _ hy ↦ notMem_support.mp fun hsup ↦ hy (hsupp_sub hsup)⟩)
  exact isTestFunOn_iff.mpr ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK_compact
    hsupp_sub, (closure_minimal hsupp_sub hK_closed).trans inter_subset_right⟩

private theorem sum_indicator_eq_of_isTestFunOn_iSup
    {N : ℕ} {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2)))))
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn (⨆ i, Ωs i) φ) :
    ∑ j : Fin N, (Ωs j : Set (EuclideanSpace ℝ (Fin 2))).indicator φ = φ := by
  funext x; rw [Finset.sum_apply]; by_cases hx : x ∈ (⨆ i, Ωs i : Opens (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨j₀, hj₀⟩ := Opens.mem_iSup.mp hx
    rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ indicator_of_notMem (Set.disjoint_left.mp
      (hdisj hj.symm) hj₀) φ) (fun h ↦ (h (Finset.mem_univ j₀)).elim), indicator_of_mem hj₀]
  · rw [hφ.eq_zero_of_notMem hx]; exact Finset.sum_eq_zero fun j _ ↦
      indicator_of_notMem (fun hj ↦ hx (Opens.mem_iSup.mpr ⟨j, hj⟩)) φ

private theorem lp_coeFn_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E p μ
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    simp only [Finset.sum_insert ha, h1, Pi.add_apply, h2]

private theorem ofTestFun_iSup_eq_sum_embedDomain
    {N : ℕ} {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2))))) (B : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn (⨆ i, Ωs i) φ) :
    ofTestFun B φ hφ = ∑ j : Fin N, embedDomain (le_iSup Ωs j) B
      (ofTestFun B ((Ωs j : Set (EuclideanSpace ℝ (Fin 2))).indicator φ)
        (isTestFunOn_indicator_of_pairwiseDisjoint hdisj hφ j)) := by
  have hφ_j := isTestFunOn_indicator_of_pairwiseDisjoint hdisj hφ
  refine valueCLM_injective (⨆ i, Ωs i) B ?_; rw [map_sum, valueCLM_ofTestFun]
  have heach (j : Fin N) : valueCLM (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs j) B (ofTestFun B
      ((Ωs j : Set _).indicator φ) (hφ_j j))) =
      (((hφ_j j).mono (le_iSup Ωs j)).memLp 2).toLp ((Ωs j : Set _).indicator φ) := by
    rw [valueCLM_embedDomain, valueCLM_ofTestFun, embedL2_toLp_of_isTestFunOn _ (hφ_j j)]
  simp_rw [heach]; apply Lp.ext
  filter_upwards [(hφ.memLp 2).coeFn_toLp, lp_coeFn_sum Finset.univ fun j : Fin N ↦
    (((hφ_j j).mono (le_iSup Ωs j)).memLp 2).toLp ((Ωs j : Set _).indicator φ),
    ae_all_iff.mpr fun j ↦ (((hφ_j j).mono (le_iSup Ωs j)).memLp 2).coeFn_toLp] with x hL hR1 hR2
  rw [hL, hR1, ← congrFun (sum_indicator_eq_of_isTestFunOn_iSup hdisj hφ) x, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (hR2 j).symm

private theorem energyForm_embedDomain_glued_term
    {N : ℕ} {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2))))) {B : ℝ}
    (eigvec_i : ∀ i, ℕ → FormDomain (Ωs i) B)
    (heig_i : ∀ i k (v : FormDomain (Ωs i) B), energyForm (Ωs i) B (eigvec_i i k) v =
      (eigenvalue (Ωs i) B (k + 1) : ℂ) * ⟪valueCLM (Ωs i) B (eigvec_i i k), valueCLM (Ωs i) B v⟫_ℂ)
    (p : Fin N × ℕ) (j : Fin N) (w : FormDomain (Ωs j) B) :
    energyForm (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2))
        (embedDomain (le_iSup Ωs j) B w) = (eigenvalue (Ωs p.1) B (p.2 + 1) : ℂ) *
      ⟪valueCLM (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2)),
        valueCLM (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs j) B w)⟫_ℂ := by
  by_cases hij : j = p.1
  · subst hij; rw [energyForm_embedDomain, valueCLM_embedDomain, valueCLM_embedDomain,
      (embedL2 (le_iSup Ωs p.1)).inner_map_map]; exact heig_i p.1 p.2 w
  · have hdpj : Disjoint (Ωs p.1) (Ωs j) := Opens.coe_disjoint.mp (hdisj (Ne.symm hij))
    rw [energyForm_embedDomain_eq_zero_of_disjoint _ _ hdpj, valueCLM_embedDomain,
      valueCLM_embedDomain, inner_embedL2_eq_zero_of_disjoint _ _ hdpj, mul_zero]

private theorem eq_zero_of_forall_inner_testFun
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ),
      ⟪(hφ.memLp 2).toLp φ, f⟫_ℂ = 0) : f = 0 := by
  refine eq_zero_of_forall_inner_valueCLM_eq_zero (B := B) fun v ↦ ?_
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto (B := B) v
  exact tendsto_nhds_unique ((((valueCLM Ω B).continuous.inner (𝕜 := ℂ)
    continuous_const).tendsto v).comp hlim) (tendsto_const_nhds.congr fun m ↦ by
      dsimp only [comp_apply]; rw [valueCLM_ofTestFun, htest (φ m) (hφ m)])

private theorem orthogonal_glued_range_eq_bot {N : ℕ}
    {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2))))) (B : ℝ)
    (basis_i : ∀ i : Fin N,
      HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ωs i : Set (EuclideanSpace ℝ (Fin 2)))))) :
    (Submodule.span ℂ (Set.range fun p : Fin N × ℕ ↦
      embedL2 (le_iSup Ωs p.1) (basis_i p.1 p.2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  refine eq_zero_of_forall_inner_testFun (B := B) fun φ hφ ↦ ?_
  have hsum_Lp : (hφ.memLp 2).toLp φ = ∑ j : Fin N, embedL2 (le_iSup Ωs j)
      (((isTestFunOn_indicator_of_pairwiseDisjoint hdisj hφ j).memLp 2).toLp
        ((Ωs j : Set _).indicator φ)) := by
    simpa only [valueCLM_ofTestFun, map_sum, valueCLM_embedDomain] using
      congrArg (valueCLM (⨆ i, Ωs i) B) (ofTestFun_iSup_eq_sum_embedDomain hdisj B hφ)
  rw [hsum_Lp, sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have himg_sub : (embedL2 (le_iSup Ωs j)) '' (Submodule.span ℂ (Set.range (basis_i j)) : Set _)
      ⊆ (Submodule.span ℂ (Set.range fun p : Fin N × ℕ ↦
        embedL2 (le_iSup Ωs p.1) (basis_i p.1 p.2)) : Set _) := by
    rintro _ ⟨y, hy, rfl⟩; rw [SetLike.mem_coe] at hy ⊢
    induction hy using Submodule.span_induction with
    | mem _ hx => obtain ⟨k, rfl⟩ := hx; exact Submodule.subset_span ⟨(j, k), rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  refine Set.mem_singleton_iff.mp <| closure_minimal (fun w hw ↦ by
    change ⟪w, f⟫_ℂ = 0
    rw [← inner_conj_symm, (Submodule.mem_orthogonal' _ f).mp hf w hw, map_zero])
    (isClosed_singleton.preimage
      ((continuous_id : Continuous fun x ↦ x).inner (𝕜 := ℂ) continuous_const))
    (closure_mono himg_sub (image_closure_subset_closure_image (embedL2 (le_iSup Ωs j)).continuous
      ⟨_, ((basis_i j).dense_span ▸ Submodule.mem_top :
        (((isTestFunOn_indicator_of_pairwiseDisjoint hdisj hφ j).memLp 2).toLp
          ((Ωs j : Set _).indicator φ)) ∈
          (Submodule.span ℂ (Set.range (basis_i j))).topologicalClosure), rfl⟩))

private theorem clm_sum {E F : Type*} [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℂ F] [TopologicalSpace F] (L : E →L[ℂ] F)
    {ι : Type*} (s : Finset ι) (g : ι → E) : L (∑ i ∈ s, g i) = ∑ i ∈ s, L (g i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [L.map_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, L.map_add, ih]

private theorem energyForm_glued_ofTestFun {N : ℕ}
    {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2))))) {B : ℝ}
    (eigvec_i : ∀ i, ℕ → FormDomain (Ωs i) B)
    (heig_i : ∀ i k (v : FormDomain (Ωs i) B), energyForm (Ωs i) B (eigvec_i i k) v =
      (eigenvalue (Ωs i) B (k + 1) : ℂ) *
        ⟪valueCLM (Ωs i) B (eigvec_i i k), valueCLM (Ωs i) B v⟫_ℂ)
    (p : Fin N × ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn (⨆ i, Ωs i) φ) :
    energyForm (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2))
        (ofTestFun B φ hφ) = (eigenvalue (Ωs p.1) B (p.2 + 1) : ℂ) *
      ⟪valueCLM (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2)),
        valueCLM (⨆ i, Ωs i) B (ofTestFun B φ hφ)⟫_ℂ := by
  have hsum := ofTestFun_iSup_eq_sum_embedDomain hdisj B hφ
  have hL : energyForm (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2))
      (ofTestFun B φ hφ) = ∑ j : Fin N, energyForm (⨆ i, Ωs i) B
        (embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2)) (embedDomain (le_iSup Ωs j) B
          (ofTestFun B ((Ωs j : Set (EuclideanSpace ℝ (Fin 2))).indicator φ)
            (isTestFunOn_indicator_of_pairwiseDisjoint hdisj hφ j))) := by
    rw [hsum, ← sesqEnergyForm_apply, clm_sum]; simp only [sesqEnergyForm_apply]
  have hR : valueCLM (⨆ i, Ωs i) B (ofTestFun B φ hφ) = ∑ j : Fin N,
      valueCLM (⨆ i, Ωs i) B (embedDomain (le_iSup Ωs j) B
        (ofTestFun B ((Ωs j : Set (EuclideanSpace ℝ (Fin 2))).indicator φ)
          (isTestFunOn_indicator_of_pairwiseDisjoint hdisj hφ j))) := by rw [hsum, clm_sum]
  have hR_in := (congrArg (fun z ↦ ⟪valueCLM (⨆ i, Ωs i) B
      (embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2)), z⟫_ℂ) hR).trans
    (inner_sum Finset.univ _ _)
  have hR_mul := (congrArg (fun w : ℂ ↦ (eigenvalue (Ωs p.1) B (p.2 + 1) : ℂ) * w) hR_in).trans
    (Finset.mul_sum _ _ _)
  exact hL.trans ((Finset.sum_congr rfl fun j _ ↦
    energyForm_embedDomain_glued_term hdisj eigvec_i heig_i p j _).trans hR_mul.symm)

private theorem ncard_prod_pred_eq_sum {N : ℕ} {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (B : ℝ) (P : ℝ → Prop) (hfinP : ∀ i, {k : ℕ | 1 ≤ k ∧ P (eigenvalue (Ωs i) B k)}.Finite) :
    {p : Fin N × ℕ | P (eigenvalue (Ωs p.1) B (p.2 + 1))}.ncard =
      ∑ i : Fin N, {k : ℕ | 1 ≤ k ∧ P (eigenvalue (Ωs i) B k)}.ncard := by
  let S (i : Fin N) : Set ℕ := {k : ℕ | P (eigenvalue (Ωs i) B (k + 1))}
  have hS_fin (i : Fin N) : (S i).Finite :=
    ((hfinP i).preimage (add_left_injective 1).injOn).subset fun _ hk ↦ ⟨Nat.succ_pos _, hk⟩
  have hS_card (i : Fin N) : (S i).ncard = {k : ℕ | 1 ≤ k ∧ P (eigenvalue (Ωs i) B k)}.ncard := by
    rw [← Set.ncard_image_of_injective (S i) (add_left_injective 1)]; congr 1; ext k
    simp only [mem_image, mem_ofPred_eq, S]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ ⟨Nat.succ_pos j, hj⟩,
      fun ⟨hk1, hk⟩ ↦ ⟨k - 1, by rwa [Nat.sub_add_cancel hk1], Nat.sub_add_cancel hk1⟩⟩
  have hdisj_img : Pairwise (Disjoint on fun i : Fin N ↦ Prod.mk i '' S i) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ hij (congrArg Prod.fst (h1.trans h2.symm))
  have hfin_img (i : Fin N) : (Prod.mk i '' S i).Finite := (hS_fin i).image _
  rw [show {p : Fin N × ℕ | P (eigenvalue (Ωs p.1) B (p.2 + 1))} = ((Finset.biUnion Finset.univ
      fun i : Fin N ↦ (hfin_img i).toFinset : Finset _) : Set _) by ext ⟨i, k⟩; simp [S],
    Set.ncard_coe_finset, Finset.card_biUnion fun i _ j _ hij ↦ by
      simpa [onFun, Finset.disjoint_coe] using hdisj_img hij]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hS_card i]

private theorem exists_glued_hilbertBasis_of_pairwiseDisjoint
    {N : ℕ} {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i, (Ωs i : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : ∀ i, volume (Ωs i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2))))) (B : ℝ) :
    ∃ (basis : HilbertBasis (Fin N × ℕ) ℂ
        (Lp ℂ 2 (volume.restrict ((⨆ i, Ωs i : Opens _) : Set (EuclideanSpace ℝ (Fin 2))))))
      (eigvec : Fin N × ℕ → FormDomain (⨆ i, Ωs i) B),
      (∀ p, valueCLM (⨆ i, Ωs i) B (eigvec p) = basis p) ∧
      (∀ p (v : FormDomain (⨆ i, Ωs i) B), energyForm (⨆ i, Ωs i) B (eigvec p) v =
        (eigenvalue (Ωs p.1) B (p.2 + 1) : ℂ) *
          ⟪valueCLM (⨆ i, Ωs i) B (eigvec p), valueCLM (⨆ i, Ωs i) B v⟫_ℂ) := by
  choose basis_i hcomp1 using fun i ↦ exists_magnetic_hilbertBasis (hne i) (hfin i) B
  choose eigvec_i hval_i heig_i _ _ using hcomp1
  let b : Fin N × ℕ →
      Lp ℂ 2 (volume.restrict ((⨆ i, Ωs i : Opens _) : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun p ↦ embedL2 (le_iSup Ωs p.1) (basis_i p.1 p.2)
  have horth : Orthonormal ℂ b := orthonormal_iff_ite.mpr fun ⟨i, k₁⟩ ⟨j, k₂⟩ ↦ by
    by_cases h1 : i = j
    · subst h1; dsimp only [b]; rw [(embedL2 (le_iSup Ωs i)).inner_map_map]
      by_cases hk : k₁ = k₂
      · subst hk; simp [(basis_i i).orthonormal.1 k₁]
      · simp [hk, (basis_i i).orthonormal.2 hk]
    · rw [ite_eq_right fun h ↦ h1 (congrArg Prod.fst h)]
      exact inner_embedL2_eq_zero_of_disjoint _ _ (Opens.coe_disjoint.mp (hdisj h1)) _ _
  let basis := HilbertBasis.mkOfOrthogonalEqBot horth
    (orthogonal_glued_range_eq_bot hdisj B basis_i)
  let eigvec : Fin N × ℕ → FormDomain (⨆ i, Ωs i) B :=
    fun p ↦ embedDomain (le_iSup Ωs p.1) B (eigvec_i p.1 p.2)
  refine ⟨basis, eigvec, fun p ↦ ?_, fun p v ↦ ?_⟩
  · simp only [basis, HilbertBasis.coe_mkOfOrthogonalEqBot, eigvec, b, valueCLM_embedDomain,
      hval_i p.1 p.2]
  · obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto v
    have hL := ((sesqEnergyForm (⨆ i, Ωs i) B (eigvec p)).continuous.tendsto v).comp hlim
    have hR := (((continuous_const (y := (eigenvalue (Ωs p.1) B (p.2 + 1) : ℂ))).mul
      ((innerSL ℂ (valueCLM (⨆ i, Ωs i) B (eigvec p))).continuous.comp
        (valueCLM (⨆ i, Ωs i) B).continuous)).tendsto v).comp hlim
    rw [Function.comp_def] at hL; simp_rw [sesqEnergyForm_apply] at hL
    exact tendsto_nhds_unique hL (hR.congr fun m ↦ by
      dsimp only [comp_apply, Pi.mul_apply, innerSL_apply_apply]
      exact (energyForm_glued_ofTestFun hdisj eigvec_i heig_i p (φ m) (hφ m)).symm)

private theorem glued_spectral_identities_of_pairwiseDisjoint
    {N : ℕ} [NeZero N] {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i, (Ωs i : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : ∀ i, volume (Ωs i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2))))) (B : ℝ) :
    (∀ lam, countingLe (⨆ i, Ωs i) B lam = ∑ i : Fin N, countingLe (Ωs i) B lam) ∧
    (∀ lam, countingLt (⨆ i, Ωs i) B lam = ∑ i : Fin N, countingLt (Ωs i) B lam) ∧
    (∀ γ lam, rieszMean (⨆ i, Ωs i) B γ lam = ∑ i : Fin N, rieszMean (Ωs i) B γ lam) := by
  obtain ⟨_, _, hval, heig⟩ := exists_glued_hilbertBasis_of_pairwiseDisjoint hne hfin hdisj B
  have hfin_prod (lam : ℝ) : {p : Fin N × ℕ | eigenvalue (Ωs p.1) B (p.2 + 1) ≤ lam}.Finite := by
    rw [show {p : Fin N × ℕ | eigenvalue (Ωs p.1) B (p.2 + 1) ≤ lam} =
      ⋃ i : Fin N, Prod.mk i '' {k : ℕ | eigenvalue (Ωs i) B (k + 1) ≤ lam} by ext ⟨i, k⟩; simp]
    exact Set.finite_iUnion fun i ↦ ((finite_setOf_eigenvalue_le (hne i) (hfin i) B lam).preimage
      (add_left_injective 1).injOn).subset (fun k hk ↦ ⟨Nat.succ_pos k, hk⟩) |>.image _
  obtain ⟨hle, hlt, _⟩ := eigenvalue_and_counting_of_countable_hilbertBasis hfin_prod hval heig
  have hle_sum (lam : ℝ) : countingLe (⨆ i, Ωs i) B lam = ∑ i : Fin N, countingLe (Ωs i) B lam :=
    (hle lam).trans <| by simpa only [countingLe_def] using
      ncard_prod_pred_eq_sum B (· ≤ lam) fun i ↦ finite_setOf_eigenvalue_le (hne i) (hfin i) B lam
  have hlt_sum (lam : ℝ) : countingLt (⨆ i, Ωs i) B lam = ∑ i : Fin N, countingLt (Ωs i) B lam :=
    (hlt lam).trans <| by simpa only [countingLt_def] using
      ncard_prod_pred_eq_sum B (· < lam) fun i ↦ finite_setOf_eigenvalue_lt (hne i) (hfin i) B lam
  refine ⟨hle_sum, hlt_sum, fun γ lam ↦ ?_⟩
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp only [rieszMean_zero_order, ← Nat.cast_sum, hlt_sum lam]
  · obtain ⟨_, _, _, _, _, hriesz⟩ := countable_hilbertBasis_aux hfin_prod hval heig
    rw [hriesz hγ lam]
    let f : Fin N × ℕ → ℝ := fun p ↦ if eigenvalue (Ωs p.1) B (p.2 + 1) < lam
      then (lam - eigenvalue (Ωs p.1) B (p.2 + 1)) ^ γ else 0
    have hfin_lt : {p : Fin N × ℕ | eigenvalue (Ωs p.1) B (p.2 + 1) < lam}.Finite :=
      (hfin_prod lam).subset fun _ (hp : eigenvalue _ B _ < lam) ↦ hp.le
    have hf_sum : Summable f :=
      summable_of_ne_finset_zero (s := hfin_lt.toFinset) fun _ hp ↦ ite_eq_right (by simpa using hp)
    rw [hf_sum.tsum_prod' fun i ↦ hf_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ (rieszMean_eq_tsum_of_hilbertBasis
      (μ := fun k ↦ eigenvalue (Ωs i) B (k + 1))
      ((tendsto_eigenvalue_atTop (hne i) (hfin i) B).comp (tendsto_add_atTop_nat 1))
      (fun _ ↦ rfl) hγ lam).symm

/-- **Disjoint-union additivity** of `countingLe` on pairwise-disjoint open sets. -/
theorem countingLe_iSup_of_pairwiseDisjoint
    {N : ℕ} [NeZero N] {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i, (Ωs i : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : ∀ i, volume (Ωs i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2)))))
    (B lam : ℝ) : countingLe (⨆ i, Ωs i) B lam = ∑ i : Fin N, countingLe (Ωs i) B lam :=
  (glued_spectral_identities_of_pairwiseDisjoint hne hfin hdisj B).1 lam

/-- **Disjoint-union additivity** of `countingLt` on pairwise-disjoint open sets. -/
theorem countingLt_iSup_of_pairwiseDisjoint
    {N : ℕ} [NeZero N] {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i, (Ωs i : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : ∀ i, volume (Ωs i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2)))))
    (B lam : ℝ) : countingLt (⨆ i, Ωs i) B lam = ∑ i : Fin N, countingLt (Ωs i) B lam :=
  (glued_spectral_identities_of_pairwiseDisjoint hne hfin hdisj B).2.1 lam

/-- **Disjoint-union additivity** of `rieszMean` on pairwise-disjoint open sets. -/
theorem rieszMean_iSup_of_pairwiseDisjoint
    {N : ℕ} [NeZero N] {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i, (Ωs i : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : ∀ i, volume (Ωs i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2)))))
    (B γ lam : ℝ) : rieszMean (⨆ i, Ωs i) B γ lam = ∑ i : Fin N, rieszMean (Ωs i) B γ lam :=
  (glued_spectral_identities_of_pairwiseDisjoint hne hfin hdisj B).2.2 γ lam

/-- **Component eigenvalue realization**: on a finite disjoint union, for `n_loc ≥ 1`, some
`i_*` attaining `max_i λ_{n_loc i}(Ωs i)` and some `n ≥ ∑ i, n_loc i` satisfy
`eigenvalue (⨆ i, Ωs i) B n = eigenvalue (Ωs i_*) B (n_loc i_*)`. -/
theorem exists_eigenvalue_eq_max_of_pairwiseDisjoint
    {N : ℕ} [NeZero N] {Ωs : Fin N → Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i, (Ωs i : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : ∀ i, volume (Ωs i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hdisj : Pairwise (Disjoint on fun i ↦ (Ωs i : Set (EuclideanSpace ℝ (Fin 2)))))
    (B : ℝ) {n_loc : Fin N → ℕ} (hn_loc : ∀ i, 1 ≤ n_loc i) :
    ∃ (i_star : Fin N) (n : ℕ), 1 ≤ n ∧ ∑ i, n_loc i ≤ n ∧
      eigenvalue (⨆ i, Ωs i) B n = eigenvalue (Ωs i_star) B (n_loc i_star) := by
  let Ω := ⨆ i, Ωs i
  have hne_Ω : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    let ⟨x, hx⟩ := hne 0; ⟨x, Opens.mem_iSup.mpr ⟨0, hx⟩⟩
  have hfin_Ω : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
    rw [Opens.coe_iSup]; exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun i _ ↦
      (hfin i).lt_top).ne ((measure_iUnion_le _).trans_eq (tsum_fintype _))
  let Λ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ eigenvalue (Ωs i) B (n_loc i)
  obtain ⟨i_star, -, hi_star⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ eigenvalue (Ωs i) B (n_loc i))
  let n : ℕ := countingLe Ω B Λ
  have hsum_le : ∑ i, n_loc i ≤ n := (Finset.sum_le_sum fun i _ ↦
    (eigenvalue_le_iff_le_countingLe (hne i) (hfin i) B Λ (hn_loc i)).mp (Finset.le_sup'
      (fun j ↦ eigenvalue (Ωs j) B (n_loc j)) (Finset.mem_univ i))).trans_eq
    (countingLe_iSup_of_pairwiseDisjoint hne hfin hdisj B Λ).symm
  have hn1 : 1 ≤ n := le_trans (hn_loc 0)
    ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (n_loc i)) (Finset.mem_univ 0)).trans hsum_le)
  have hlt_n : countingLt Ω B Λ < n := by
    dsimp only [n]
    rw [countingLt_iSup_of_pairwiseDisjoint hne hfin hdisj B Λ,
      countingLe_iSup_of_pairwiseDisjoint hne hfin hdisj B Λ]
    refine Finset.sum_lt_sum (fun i _ ↦ countingLt_le_countingLe (Ωs i) B Λ
      (finite_setOf_eigenvalue_le (hne i) (hfin i) B Λ)) ⟨i_star, Finset.mem_univ i_star, ?_⟩
    have hnot_lt : ¬ eigenvalue (Ωs i_star) B (n_loc i_star) < Λ := hi_star ▸ lt_irrefl _
    rw [eigenvalue_lt_iff_le_countingLt (hne i_star) (hfin i_star) B Λ (hn_loc i_star),
      not_le] at hnot_lt
    exact hnot_lt.trans_le ((eigenvalue_le_iff_le_countingLe (hne i_star) (hfin i_star) B Λ
      (hn_loc i_star)).mp hi_star.ge)
  exact ⟨i_star, n, hn1, hsum_le, (le_antisymm
    ((eigenvalue_le_iff_le_countingLe hne_Ω hfin_Ω B Λ hn1).mpr le_rfl)
    ((le_eigenvalue_iff_countingLt_lt hne_Ω hfin_Ω B Λ hn1).mpr hlt_n)).trans hi_star⟩

end FiniteDisjointUnion

end MagneticDirichlet
