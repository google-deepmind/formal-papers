/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
public import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Dirichlet Variational Max-Min Eigenvalues on `W^{1,2}_0(Ω)`

Courant–Fischer / Glazman variational max-min theory for the Dirichlet Laplacian on an arbitrary
open set `Ω ⊆ ℝ^d` directly on `W^{1,2}_0(Ω) = TauCeti.W1p0 volume Ω 2`.

## Main declarations

* `TauCeti.PDE.dirichletEnergy`, `TauCeti.PDE.dirichletBilin`,
  `TauCeti.PDE.dirichletL2Inner`, `TauCeti.PDE.dirichletL2NormSq`,
  `TauCeti.PDE.dirichletRayleighQuotient`: Dirichlet quadratic/bilinear forms and Rayleigh
  quotient on `W^{1,2}_0(Ω)`.
* `TauCeti.PDE.subspaceRayleighInf`, `TauCeti.PDE.dirichletVariationalEigenvalue`:
  variational max-min eigenvalues `λ_n(Ω)`.
* `TauCeti.PDE.HasDiscreteMultiplicityAtLeast`, `TauCeti.PDE.discreteMultiplicityBelow`:
  discrete multiplicity counting below a threshold.
* `TauCeti.PDE.not_finiteDimensional_w1p0`: infinite-dimensionality of `W^{1,2}_0(Ω)` on
  nonempty open `Ω ⊆ ℝ^d` (`d ≥ 1`).
* `TauCeti.PDE.dirichletVariationalEigenvalue_nonneg`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_mono`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_anti_domain`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_one_eq_sInf`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_le_of_finrank`,
  `TauCeti.PDE.linearIndependent_of_almostOrthonormalL2`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_le_of_almostOrthonormal`: core variational theory.
* `TauCeti.PDE.dirichletVariationalEigenvalue_intervalDomain_zero_one`,
  `TauCeti.PDE.hasDiscreteMultiplicityAtLeast_intervalDomain_zero_one`,
  `TauCeti.PDE.not_hasDiscreteMultiplicityAtLeast_intervalDomain_zero_one`: non-vacuity and
  sharpness witnesses on `(0, 1)`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Abstract Variational Max-Min Helpers -/

section AbstractMaxMin

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def abstractSubspaceInf (R : V → ℝ) (E : Submodule ℝ V) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R u = r}

private def abstractMaxMin (R : V → ℝ) (n : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ (F : V →ₗ[ℝ] (Fin (n - 1) → ℝ)),
    (LinearMap.ker F : Set V).Nontrivial ∧ abstractSubspaceInf R (LinearMap.ker F) = m}

private theorem abstractSubspaceInf_nonneg {R : V → ℝ} (hR : ∀ u, 0 ≤ R u) (E : Submodule ℝ V) :
    0 ≤ abstractSubspaceInf R E :=
  Real.sInf_nonneg fun _ ⟨u, _, _, hu⟩ ↦ hu ▸ hR u

private theorem abstractSubspaceInf_le {R : V → ℝ} (hR : ∀ u, 0 ≤ R u) {E : Submodule ℝ V} {u : V}
    (huE : u ∈ E) (hu : u ≠ 0) : abstractSubspaceInf R E ≤ R u :=
  csInf_le ⟨0, fun _ ⟨v, _, _, hv⟩ ↦ hv ▸ hR v⟩ ⟨u, huE, hu, rfl⟩

private theorem le_abstractSubspaceInf {R : V → ℝ} {E : Submodule ℝ V}
    (hE : (E : Set V).Nontrivial) {c : ℝ} (hc : ∀ u ∈ E, u ≠ 0 → c ≤ R u) :
    c ≤ abstractSubspaceInf R E := by
  obtain ⟨u, huE, hu0⟩ := hE.exists_ne 0
  exact le_csInf ⟨R u, u, huE, hu0, rfl⟩ fun _ ⟨v, hvE, hv0, hv⟩ ↦ hv ▸ hc v hvE hv0

private theorem exists_nonzero_mem_inter_ker_abstract {L : Submodule ℝ V} [FiniteDimensional ℝ L]
    {m : ℕ} (hm : m < Module.finrank ℝ L) (F : V →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ u ∈ L, u ≠ 0 ∧ u ∈ LinearMap.ker F := by
  let G : L →ₗ[ℝ] (Fin m → ℝ) := F.comp L.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker G
  have hrg : Module.finrank ℝ (LinearMap.range G) ≤ m :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨⟨u, huL⟩, huG⟩, hune⟩ := exists_ne (0 : LinearMap.ker G)
  exact ⟨u, huL, fun h ↦ hune (Subtype.ext (Subtype.ext h)),
    by simpa [G, LinearMap.mem_ker] using huG⟩

private theorem abstractMaxMin_nonneg {R : V → ℝ} (hR : ∀ u, 0 ≤ R u) (n : ℕ) :
    0 ≤ abstractMaxMin R n :=
  Real.sSup_nonneg fun _ ⟨_, _, hF⟩ ↦ hF ▸ abstractSubspaceInf_nonneg hR _

private theorem abstractMaxMin_zero_of_eq_zero {R : V → ℝ} (hR : ∀ u, R u = 0) (n : ℕ) :
    abstractMaxMin R n = 0 := by
  have hS (E : Submodule ℝ V) (hE : (E : Set V).Nontrivial) : abstractSubspaceInf R E = 0 := by
    obtain ⟨u, huE, hu0⟩ := hE.exists_ne 0
    exact le_antisymm ((abstractSubspaceInf_le (fun v ↦ (hR v).ge) huE hu0).trans_eq (hR u))
      (abstractSubspaceInf_nonneg (fun v ↦ (hR v).ge) E)
  rw [abstractMaxMin]
  set S := {m : ℝ | ∃ (F : V →ₗ[ℝ] (Fin (n - 1) → ℝ)),
    (LinearMap.ker F : Set V).Nontrivial ∧ abstractSubspaceInf R (LinearMap.ker F) = m}
  have hsub : ∀ m ∈ S, m = 0 := fun _ ⟨_, hker, hF⟩ ↦ hF ▸ hS _ hker
  rcases S.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · rw [h, Real.sSup_empty]
  · have h0 : (0 : ℝ) ∈ S := hsub m hm ▸ hm
    exact le_antisymm (csSup_le ⟨0, h0⟩ fun x hx ↦ (hsub x hx).le)
      (le_csSup ⟨0, fun x hx ↦ (hsub x hx).le⟩ h0)

private theorem abstractMaxMin_bddAbove_of_finrank {R : V → ℝ} (hR : ∀ u, 0 ≤ R u)
    {L : Submodule ℝ V} [FiniteDimensional ℝ L] {n : ℕ} (hgt : n - 1 < Module.finrank ℝ L)
    {M : ℝ} (hM : ∀ u ∈ L, u ≠ 0 → R u ≤ M) :
    BddAbove {m : ℝ | ∃ (F : V →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set V).Nontrivial ∧ abstractSubspaceInf R (LinearMap.ker F) = m} :=
  ⟨M, fun _ ⟨F, _, hF⟩ ↦ hF ▸ by
    obtain ⟨u, huL, hu0, huF⟩ := exists_nonzero_mem_inter_ker_abstract hgt F
    exact (abstractSubspaceInf_le hR huF hu0).trans (hM u huL hu0)⟩

private theorem abstractMaxMin_le_of_finrank {R : V → ℝ} (hR : ∀ u, 0 ≤ R u)
    {L : Submodule ℝ V} [FiniteDimensional ℝ L] {n : ℕ} (hn : 1 ≤ n)
    (hrank : Module.finrank ℝ L = n) {M : ℝ} (hM : ∀ u ∈ L, u ≠ 0 → R u ≤ M) :
    abstractMaxMin R n ≤ M := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨w, _⟩, hw0⟩ := exists_ne (0 : L)
  refine csSup_le ⟨abstractSubspaceInf R ⊤, 0,
    ⟨w, by simp, 0, by simp, fun h ↦ hw0 (Subtype.ext h)⟩, by simp⟩ fun _ ⟨F, _, hF⟩ ↦ hF ▸ ?_
  obtain ⟨u, huL, hu0, huF⟩ := exists_nonzero_mem_inter_ker_abstract (L := L) (by omega) F
  exact (abstractSubspaceInf_le hR huF hu0).trans (hM u huL hu0)

private theorem abstractMaxMin_mono {R : V → ℝ} {m n : ℕ} (hmn : m ≤ n) (hnt : Nontrivial V)
    (hbdd : BddAbove {x : ℝ | ∃ (F : V →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set V).Nontrivial ∧ abstractSubspaceInf R (LinearMap.ker F) = x}) :
    abstractMaxMin R m ≤ abstractMaxMin R n := by
  obtain ⟨w, hw0⟩ := exists_ne (0 : V)
  refine csSup_le_csSup hbdd ⟨abstractSubspaceInf R ⊤, 0, ⟨w, by simp, 0, by simp, hw0⟩, by simp⟩
    fun _ ⟨F, hker, hF⟩ ↦ ?_
  let F' : V →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    { toFun := fun u j ↦ if h : j.val < m - 1 then F u ⟨j.val, h⟩ else 0
      map_add' := fun _ _ ↦ by ext j; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext j; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  have hkerEq : LinearMap.ker F' = LinearMap.ker F := by
    ext u
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, F', LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun h k ↦ ?_, fun h j ↦ ?_⟩
    · simpa [k.isLt] using h ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le_sub_right hmn 1)⟩
    · split_ifs with hj
      · exact h ⟨j.val, hj⟩
      · rfl
  exact ⟨F', hkerEq ▸ hker, hkerEq ▸ hF⟩

private theorem abstractMaxMin_one_eq_sInf (R : V → ℝ) (hnt : Nontrivial V) :
    abstractMaxMin R 1 = sInf {r : ℝ | ∃ u : V, u ≠ 0 ∧ R u = r} := by
  have hset : {m : ℝ | ∃ (F : V →ₗ[ℝ] (Fin (1 - 1) → ℝ)),
      (LinearMap.ker F : Set V).Nontrivial ∧ abstractSubspaceInf R (LinearMap.ker F) = m} =
      {abstractSubspaceInf R ⊤} := by
    ext m
    refine ⟨fun ⟨F, _, hF⟩ ↦ ?_, fun hm ↦ ⟨0, by simpa using hnt, by simpa using hm.symm⟩⟩
    have hker : LinearMap.ker F = ⊤ :=
      Submodule.eq_top_iff'.2 fun _ ↦ funext fun i ↦ Fin.elim0 i
    simpa [hker] using hF.symm
  rw [abstractMaxMin, hset, csSup_singleton, abstractSubspaceInf]; simp

private theorem abstractMaxMin_anti {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {R₁ : V₁ → ℝ} {R₂ : V₂ → ℝ} (hR₂ : ∀ u, 0 ≤ R₂ u)
    (hinf₁ : ¬ FiniteDimensional ℝ V₁) (hnt₂ : Nontrivial V₂) {n : ℕ}
    (hbdd₁ : BddAbove {m : ℝ | ∃ (F : V₁ →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set V₁).Nontrivial ∧ abstractSubspaceInf R₁ (LinearMap.ker F) = m})
    (E : V₁ →ₗ[ℝ] V₂) (hE0 : ∀ u, u ≠ 0 → E u ≠ 0) (hER : ∀ u, R₂ (E u) = R₁ u) :
    abstractMaxMin R₂ n ≤ abstractMaxMin R₁ n := by
  obtain ⟨w, hw0⟩ := exists_ne (0 : V₂)
  refine csSup_le ⟨abstractSubspaceInf R₂ ⊤, 0, ⟨w, by simp, 0, by simp, hw0⟩, by simp⟩
    fun _ ⟨F₂, _, hF⟩ ↦ hF ▸ ?_
  let F₁ : V₁ →ₗ[ℝ] (Fin (n - 1) → ℝ) := F₂.comp E
  have hker₁ : (LinearMap.ker F₁ : Set V₁).Nontrivial := by
    by_contra htriv; rw [Set.not_nontrivial_iff] at htriv
    exact hinf₁ (Module.Finite.of_injective F₁ <| LinearMap.ker_eq_bot.1
      ((Submodule.eq_bot_iff _).2 fun u hu ↦ htriv hu (LinearMap.ker F₁).zero_mem))
  exact (le_abstractSubspaceInf hker₁ fun u huF₁ hu0 ↦ by
    simpa [hER u] using abstractSubspaceInf_le hR₂ (by simpa [F₁] using huF₁) (hE0 u hu0)).trans
    (le_csSup hbdd₁ ⟨F₁, hker₁, rfl⟩)

end AbstractMaxMin

/-! ### Dirichlet Forms, Rayleigh Quotient, and Max-Min Eigenvalues -/

section Definitions

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- The Dirichlet energy `∫_Ω ‖∇u‖²` of `u ∈ W^{1,2}_0(Ω)`. -/
def dirichletEnergy (u : W1p0 volume Omega 2) : ℝ :=
  ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2

/-- The Dirichlet bilinear form `∫_Ω ⟪∇u, ∇v⟫` on `W^{1,2}_0(Ω)`. -/
def dirichletBilin (u v : W1p0 volume Omega 2) : ℝ :=
  ⟪W1p.gradient (u : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ

/-- The `L²(Ω)` inner product `∫_Ω u v` on `W^{1,2}_0(Ω)`. -/
def dirichletL2Inner (u v : W1p0 volume Omega 2) : ℝ :=
  ⟪W1p.value (u : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ

/-- The squared `L²(Ω)` norm `∫_Ω u²` on `W^{1,2}_0(Ω)`. -/
def dirichletL2NormSq (u : W1p0 volume Omega 2) : ℝ :=
  ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2

/-- The Dirichlet Rayleigh quotient `‖∇u‖²_{L²(Ω)} / ‖u‖²_{L²(Ω)}` on `W^{1,2}_0(Ω)`. -/
def dirichletRayleighQuotient (u : W1p0 volume Omega 2) : ℝ :=
  dirichletEnergy u / dirichletL2NormSq u

/-- Infimum of the Dirichlet Rayleigh quotient over nonzero vectors of `E ≤ W^{1,2}_0(Ω)`. -/
def subspaceRayleighInf (E : Submodule ℝ (W1p0 volume Omega 2)) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ dirichletRayleighQuotient u = r}

/-- The `n`-th variational max-min Dirichlet eigenvalue of `Ω` (`n ≥ 1`). -/
def dirichletVariationalEigenvalue (Omega : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ (F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin (n - 1) → ℝ)),
    (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial ∧
    subspaceRayleighInf (LinearMap.ker F) = m}

/-- `Ω` has at least `N` variational Dirichlet eigenvalues strictly below `lam`. -/
def HasDiscreteMultiplicityAtLeast (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (N : ℕ) : Prop :=
  ∀ n ∈ Finset.Icc 1 N, dirichletVariationalEigenvalue Omega n < lam

/-- Number (in `ℕ∞`) of variational Dirichlet eigenvalues of `Ω` strictly below `lam`. -/
def discreteMultiplicityBelow (Omega : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ N : ℕ, HasDiscreteMultiplicityAtLeast Omega lam N ∧ (N : ℕ∞) = m}

theorem dirichletEnergy_def (u : W1p0 volume Omega 2) :
    dirichletEnergy u = ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 := by rfl

theorem dirichletBilin_def (u v : W1p0 volume Omega 2) :
    dirichletBilin u v =
      ⟪W1p.gradient (u : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ := by rfl

theorem dirichletL2Inner_def (u v : W1p0 volume Omega 2) :
    dirichletL2Inner u v =
      ⟪W1p.value (u : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ := by rfl

theorem dirichletL2NormSq_def (u : W1p0 volume Omega 2) :
    dirichletL2NormSq u = ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 := by rfl

theorem dirichletRayleighQuotient_def (u : W1p0 volume Omega 2) :
    dirichletRayleighQuotient u = dirichletEnergy u / dirichletL2NormSq u := by rfl

theorem subspaceRayleighInf_def (E : Submodule ℝ (W1p0 volume Omega 2)) :
    subspaceRayleighInf E =
      sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ dirichletRayleighQuotient u = r} := by rfl

theorem dirichletVariationalEigenvalue_def (Omega : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue Omega n =
      sSup {m : ℝ | ∃ (F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin (n - 1) → ℝ)),
        (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial ∧
        subspaceRayleighInf (LinearMap.ker F) = m} := by rfl

@[simp, grind =]
theorem hasDiscreteMultiplicityAtLeast_iff (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (N : ℕ) :
    HasDiscreteMultiplicityAtLeast Omega lam N ↔
      ∀ n ∈ Finset.Icc 1 N, dirichletVariationalEigenvalue Omega n < lam := by rfl

theorem discreteMultiplicityBelow_def (Omega : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    discreteMultiplicityBelow Omega lam =
      sSup {m : ℕ∞ | ∃ N : ℕ, HasDiscreteMultiplicityAtLeast Omega lam N ∧ (N : ℕ∞) = m} := by rfl

theorem dirichletEnergy_nonneg (u : W1p0 volume Omega 2) : 0 ≤ dirichletEnergy u := sq_nonneg _

theorem dirichletL2NormSq_nonneg (u : W1p0 volume Omega 2) : 0 ≤ dirichletL2NormSq u := sq_nonneg _

theorem dirichletRayleighQuotient_nonneg (u : W1p0 volume Omega 2) :
    0 ≤ dirichletRayleighQuotient u := div_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem dirichletBilin_self (u : W1p0 volume Omega 2) :
    dirichletBilin u u = dirichletEnergy u := real_inner_self_eq_norm_sq _

@[simp] theorem dirichletL2Inner_self (u : W1p0 volume Omega 2) :
    dirichletL2Inner u u = dirichletL2NormSq u := real_inner_self_eq_norm_sq _

theorem dirichletL2Inner_comm (u v : W1p0 volume Omega 2) :
    dirichletL2Inner u v = dirichletL2Inner v u := real_inner_comm _ _

theorem dirichletBilin_comm (u v : W1p0 volume Omega 2) :
    dirichletBilin u v = dirichletBilin v u := real_inner_comm _ _

private theorem inner_map_add_left {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : V →ₗ[ℝ] H) (u v w : V) :
    ⟪L (u + v), L w⟫_ℝ = ⟪L u, L w⟫_ℝ + ⟪L v, L w⟫_ℝ := by
  rw [map_add, inner_add_left]

theorem dirichletL2Inner_add_left (u v w : W1p0 volume Omega 2) :
    dirichletL2Inner (u + v) w = dirichletL2Inner u w + dirichletL2Inner v w := by
  simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply, ← dirichletL2Inner_def] using
    inner_map_add_left (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap u v w

theorem dirichletL2Inner_add_right (u v w : W1p0 volume Omega 2) :
    dirichletL2Inner u (v + w) = dirichletL2Inner u v + dirichletL2Inner u w := by
  rw [dirichletL2Inner_comm, dirichletL2Inner_add_left,
    dirichletL2Inner_comm v u, dirichletL2Inner_comm w u]

theorem dirichletBilin_add_left (u v w : W1p0 volume Omega 2) :
    dirichletBilin (u + v) w = dirichletBilin u w + dirichletBilin v w := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, ← dirichletBilin_def] using
    inner_map_add_left ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
      (w1p0Submodule volume Omega 2).toSubmodule.subtype) u v w

theorem dirichletBilin_add_right (u v w : W1p0 volume Omega 2) :
    dirichletBilin u (v + w) = dirichletBilin u v + dirichletBilin u w := by
  rw [dirichletBilin_comm, dirichletBilin_add_left,
    dirichletBilin_comm v u, dirichletBilin_comm w u]

@[simp] theorem dirichletL2Inner_neg_left (u v : W1p0 volume Omega 2) :
    dirichletL2Inner (-u) v = -dirichletL2Inner u v := by
  rw [dirichletL2Inner_def, dirichletL2Inner_def, Submodule.coe_neg, map_neg, inner_neg_left]

@[simp] theorem dirichletL2Inner_neg_right (u v : W1p0 volume Omega 2) :
    dirichletL2Inner u (-v) = -dirichletL2Inner u v := by
  rw [dirichletL2Inner_comm, dirichletL2Inner_neg_left, dirichletL2Inner_comm]

@[simp] theorem dirichletBilin_neg_left (u v : W1p0 volume Omega 2) :
    dirichletBilin (-u) v = -dirichletBilin u v := by
  rw [dirichletBilin_def, dirichletBilin_def, Submodule.coe_neg, map_neg, inner_neg_left]

@[simp] theorem dirichletBilin_neg_right (u v : W1p0 volume Omega 2) :
    dirichletBilin u (-v) = -dirichletBilin u v := by
  rw [dirichletBilin_comm, dirichletBilin_neg_left, dirichletBilin_comm]

@[simp] theorem dirichletL2Inner_smul_left (c : ℝ) (u v : W1p0 volume Omega 2) :
    dirichletL2Inner (c • u) v = c * dirichletL2Inner u v := by
  rw [dirichletL2Inner_def, dirichletL2Inner_def, ← W1p0.valueL_apply, map_smul,
    real_inner_smul_left, W1p0.valueL_apply]

@[simp] theorem dirichletL2Inner_smul_right (c : ℝ) (u v : W1p0 volume Omega 2) :
    dirichletL2Inner u (c • v) = c * dirichletL2Inner u v := by
  rw [dirichletL2Inner_def, dirichletL2Inner_def, ← W1p0.valueL_apply (u := c • v), map_smul,
    real_inner_smul_right, W1p0.valueL_apply]

@[simp] theorem dirichletBilin_smul_left (c : ℝ) (u v : W1p0 volume Omega 2) :
    dirichletBilin (c • u) v = c * dirichletBilin u v := by
  rw [dirichletBilin_def, dirichletBilin_def, SetLike.val_smul, map_smul, real_inner_smul_left]

@[simp] theorem dirichletBilin_smul_right (c : ℝ) (u v : W1p0 volume Omega 2) :
    dirichletBilin u (c • v) = c * dirichletBilin u v := by
  rw [dirichletBilin_def, dirichletBilin_def, SetLike.val_smul, map_smul, real_inner_smul_right]

@[simp] theorem dirichletL2NormSq_smul (c : ℝ) (u : W1p0 volume Omega 2) :
    dirichletL2NormSq (c • u) = c ^ 2 * dirichletL2NormSq u := by
  rw [← dirichletL2Inner_self, dirichletL2Inner_smul_left, dirichletL2Inner_smul_right,
    dirichletL2Inner_self, ← mul_assoc, sq]

@[simp] theorem dirichletEnergy_smul (c : ℝ) (u : W1p0 volume Omega 2) :
    dirichletEnergy (c • u) = c ^ 2 * dirichletEnergy u := by
  rw [← dirichletBilin_self, dirichletBilin_smul_left, dirichletBilin_smul_right,
    dirichletBilin_self, ← mul_assoc, sq]

/-- The squared `L²` norm of `u ∈ W^{1,2}_0(Ω)` is strictly positive iff `u ≠ 0`. -/
theorem dirichletL2NormSq_pos_iff {u : W1p0 volume Omega 2} : 0 < dirichletL2NormSq u ↔ u ≠ 0 := by
  rw [dirichletL2NormSq_def, sq_pos_iff, norm_ne_zero_iff]
  exact ⟨fun h h0 ↦ h (by rw [h0, ← W1p0.valueL_apply, map_zero]), fun h h0 ↦ h (Subtype.ext
    (W1p.ext_value (h0.trans (by rw [Submodule.coe_zero, map_zero]))))⟩

private theorem gradient_eq_zero_of_eventuallyEq_const {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ ↦ c) : ∇ f x = 0 := by
  simp [gradient, ((hasFDerivAt_const (𝕜 := ℝ) c x).congr_of_eventuallyEq h).fderiv]

theorem dirichletEnergy_eq_setIntegral (u : W1p0 volume Omega 2) :
    dirichletEnergy u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 :=
  (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq _).symm

theorem dirichletL2NormSq_eq_setIntegral (u : W1p0 volume Omega 2) :
    dirichletL2NormSq u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.value (u : W1p volume Omega 2) x) ^ 2 :=
  (W1p.integral_value_sq_eq_norm_value_sq _).symm

theorem dirichletL2Inner_eq_setIntegral (u v : W1p0 volume Omega 2) :
    dirichletL2Inner u v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (u : W1p volume Omega 2) x * W1p.value (v : W1p volume Omega 2) x :=
  W1p.inner_value_eq_setIntegral _ _

theorem dirichletBilin_eq_setIntegral (u v : W1p0 volume Omega 2) :
    dirichletBilin u v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient (u : W1p volume Omega 2) x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ :=
  L2.inner_def _ _

/-- The Dirichlet bilinear form coincides with `energyFormH1 1 0 0`. -/
theorem dirichletBilin_eq_energyFormH1 (u v : W1p0 volume Omega 2) :
    dirichletBilin u v =
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        (u : W1p volume Omega 2) (v : W1p volume Omega 2) := by
  rw [dirichletBilin_eq_setIntegral, energyFormH1_def]
  exact integral_congr_ae
    (Eventually.of_forall fun _ ↦ by simp [PiLp.inner_apply, dotProduct])

/-- The Dirichlet energy coincides with the diagonal of `energyFormH1 1 0 0`. -/
theorem dirichletEnergy_eq_energyFormH1 (u : W1p0 volume Omega 2) :
    dirichletEnergy u =
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        (u : W1p volume Omega 2) (u : W1p volume Omega 2) := by
  rw [← dirichletBilin_self, dirichletBilin_eq_energyFormH1]

theorem dirichletRayleighQuotient_extendByZeroL {Omega' : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Omega ≤ Omega') (u : W1p0 volume Omega 2) :
    dirichletRayleighQuotient (W1p0.extendByZeroL hsub u) = dirichletRayleighQuotient u :=
  congrArg₂ (· / ·)
    (congrArg (· ^ 2) (W1p0.norm_gradient_extendByZeroL (mu := volume) (p := 2) hsub u))
    (congrArg (· ^ 2) (W1p0.norm_value_extendByZeroL (mu := volume) (p := 2) hsub u))

theorem subspaceRayleighInf_nonneg (E : Submodule ℝ (W1p0 volume Omega 2)) :
    0 ≤ subspaceRayleighInf E := abstractSubspaceInf_nonneg dirichletRayleighQuotient_nonneg E

theorem subspaceRayleighInf_le {E : Submodule ℝ (W1p0 volume Omega 2)}
    {u : W1p0 volume Omega 2} (huE : u ∈ E) (hu : u ≠ 0) :
    subspaceRayleighInf E ≤ dirichletRayleighQuotient u :=
  abstractSubspaceInf_le dirichletRayleighQuotient_nonneg huE hu

theorem le_subspaceRayleighInf {E : Submodule ℝ (W1p0 volume Omega 2)}
    (hE : (E : Set (W1p0 volume Omega 2)).Nontrivial) {c : ℝ}
    (hc : ∀ u ∈ E, u ≠ 0 → c ≤ dirichletRayleighQuotient u) : c ≤ subspaceRayleighInf E :=
  le_abstractSubspaceInf hE hc

end Definitions

/-! ### Infinite-Dimensionality and Core Variational Properties -/

section VariationalProperties

variable {d : ℕ} {Omega Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}

private theorem nontrivial_w1p0 (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Nontrivial (W1p0 volume Omega 2) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Omega) (p := 2) hOmega
  exact ⟨⟨w, 0, fun h ↦ hw (by rw [h, ← W1p0.valueL_apply, map_zero])⟩⟩

private theorem norm_sq_map_sum_smul {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (L : V →ₗ[ℝ] H) (Φ : Fin N → V) (c : Fin N → ℝ) :
    ‖L (∑ j, c j • Φ j)‖ ^ 2 = ∑ j, ∑ k, c j * c k * ⟪L (Φ j), L (Φ k)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, real_inner_smul_right]; ring

private theorem dirichletL2NormSq_sum_smul {N : ℕ} (Φ : Fin N → W1p0 volume Omega 2)
    (c : Fin N → ℝ) :
    dirichletL2NormSq (∑ j, c j • Φ j) =
      ∑ j, ∑ k, c j * c k * dirichletL2Inner (Φ j) (Φ k) := by
  simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply, ← dirichletL2NormSq_def,
    ← dirichletL2Inner_def] using
    norm_sq_map_sum_smul (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap Φ c

private theorem dirichletEnergy_sum_smul {N : ℕ} (Φ : Fin N → W1p0 volume Omega 2)
    (c : Fin N → ℝ) :
    dirichletEnergy (∑ j, c j • Φ j) = ∑ j, ∑ k, c j * c k * dirichletBilin (Φ j) (Φ k) := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, ← dirichletEnergy_def, ← dirichletBilin_def] using
    norm_sq_map_sum_smul ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
      (w1p0Submodule volume Omega 2).toSubmodule.subtype) Φ c

private theorem exists_disjoint_test_family [NeZero d]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (n : ℕ) :
    ∃ Φ : Fin n → W1p0 volume Omega 2, (∀ j, Φ j ≠ 0) ∧
      ∀ j k, j ≠ k → dirichletL2Inner (Φ j) (Φ k) = 0 ∧ dirichletBilin (Φ j) (Φ k) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let r : ℝ := ε / (4 * ((n : ℝ) + 1))
  have hr : 0 < r := by positivity
  let center : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ x₀ + ((j : ℝ) * (2 * r)) • e₀
  have hsub (j : Fin n) : closedBall (center j) (r / 2) ⊆ (Omega : Set _) := fun y hy ↦ by
    apply hball; rw [mem_ball]
    have hj : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    have hdist0 : dist (center j) x₀ = (j : ℝ) * (2 * r) := by
      simp [center, dist_eq_norm, norm_smul, he₀, Real.norm_eq_abs, abs_of_pos hr]
    have h1 := (dist_triangle y (center j) x₀).trans (add_le_add (mem_closedBall.1 hy) hdist0.le)
    have h2 : (2 * (n : ℝ) + 1) * r < ε := by
      dsimp only [r]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hdisj {j k : Fin n} (hjk : j ≠ k) :
      Disjoint (closedBall (center j) (r / 2)) (closedBall (center k) (r / 2)) :=
    Set.disjoint_left.2 fun y hyj hyk ↦ by
      have hdist : dist (center j) (center k) ≤ r := by
        have := dist_triangle (center j) y (center k)
        rw [dist_comm (center j) y] at this
        linarith [mem_closedBall.1 hyj, mem_closedBall.1 hyk]
      have hdiff : center j - center k = (((j : ℝ) - (k : ℝ)) * (2 * r)) • e₀ := by
        dsimp only [center]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
        exact_mod_cast
          (Int.one_le_abs (sub_ne_zero.2 fun h ↦ hjk (Fin.ext (Int.natCast_inj.1 h))) :
            (1 : ℤ) ≤ |(j.val : ℤ) - (k.val : ℤ)|)
      rw [dist_eq_norm, hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * r)] at hdist
      nlinarith
  let bump (j : Fin n) : ContDiffBump (center j) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : Fin n → 𝓓(Omega, ℝ) := fun j ↦
    ⟨bump j, (bump j).contDiff, (bump j).hasCompactSupport,
      (bump j).tsupport_eq.subset.trans (hsub j)⟩
  let Φ : Fin n → W1p0 volume Omega 2 := fun j ↦
    ⟨W1p.ofTestFunctionₗ volume Omega 2 (φ j), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ j)⟩
  refine ⟨Φ, fun j h0 ↦ ?_, fun j k hjk ↦ ⟨?_, ?_⟩⟩
  · have hφ0 : φ j = 0 := W1p.ofTestFunctionₗ_injective
      ((congrArg Subtype.val h0).trans (map_zero (W1p.ofTestFunctionₗ volume Omega 2)).symm)
    simpa [φ, (bump j).one_of_mem_closedBall (mem_closedBall_self (by positivity))] using
      congrArg (fun f : 𝓓(Omega, ℝ) ↦ f (center j)) hφ0
  · rw [dirichletL2Inner_eq_setIntegral]; refine integral_eq_zero_of_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ j),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ k)] with x hxj hxk
    simp only [Φ, hxj, hxk, Pi.zero_apply]
    change (bump j : EuclideanSpace ℝ (Fin d) → ℝ) x * (bump k : _ → ℝ) x = 0
    by_cases hj : x ∈ closedBall (center j) (r / 2)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ Set.disjoint_left.1 (hdisj hjk) hj ((bump k).tsupport_eq.subset h)), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hj ((bump j).tsupport_eq.subset h)), zero_mul]
  · rw [dirichletBilin_eq_setIntegral]; refine integral_eq_zero_of_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 (φ j),
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 (φ k)] with x hxj hxk
    simp only [Φ, W1p.gradient_ofTestFunctionₗ, hxj, hxk, Pi.zero_apply]
    change ⟪∇ (bump j : EuclideanSpace ℝ (Fin d) → ℝ) x,
      ∇ (bump k : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0
    by_cases hj : x ∈ closedBall (center j) (r / 2)
    · rw [gradient_eq_zero_of_eventuallyEq_const (notMem_tsupport_iff_eventuallyEq.1
        (fun h ↦ Set.disjoint_left.1 (hdisj hjk) hj ((bump k).tsupport_eq.subset h))),
        inner_zero_right]
    · rw [gradient_eq_zero_of_eventuallyEq_const (notMem_tsupport_iff_eventuallyEq.1
        (fun h ↦ hj ((bump j).tsupport_eq.subset h))), inner_zero_left]

private theorem linearIndependent_of_l2_orth {n : ℕ} {Φ : Fin n → W1p0 volume Omega 2}
    (hne : ∀ j, Φ j ≠ 0) (horth : ∀ j k, j ≠ k → dirichletL2Inner (Φ j) (Φ k) = 0) :
    LinearIndependent ℝ Φ := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have h0 : ∑ j, c j ^ 2 * dirichletL2NormSq (Φ j) = 0 := by
    have hsq : dirichletL2NormSq (∑ j, c j • Φ j) = 0 := by
      rw [hc, dirichletL2NormSq_def, ← W1p0.valueL_apply, map_zero]; simp
    rw [dirichletL2NormSq_sum_smul] at hsq
    rw [← hsq]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [horth j i hij.symm, mul_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), dirichletL2Inner_self]; ring
  rw [Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ mul_nonneg (sq_nonneg _) (dirichletL2NormSq_nonneg _)] at h0
  exact sq_eq_zero_iff.1 ((mul_eq_zero.1 (h0 k (Finset.mem_univ k))).resolve_right
    (dirichletL2NormSq_pos_iff.2 (hne k)).ne')

/-- **`W^{1,2}_0(Ω)` is infinite-dimensional** on any nonempty open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem not_finiteDimensional_w1p0 [NeZero d]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ¬ FiniteDimensional ℝ (W1p0 volume Omega 2) := fun _ ↦ by
  obtain ⟨Φ, hne, horth⟩ := exists_disjoint_test_family hOmega
    (Module.finrank ℝ (W1p0 volume Omega 2) + 1)
  have hle :=
    (linearIndependent_of_l2_orth hne fun j k h ↦ (horth j k h).1).fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle; omega

private theorem dirichletVariationalEigenvalue_zero_dim
    (Omega : Opens (EuclideanSpace ℝ (Fin 0))) (n : ℕ) :
    dirichletVariationalEigenvalue Omega n = 0 :=
  abstractMaxMin_zero_of_eq_zero (fun u ↦ by
    have hgrad : W1p.gradient (u : W1p volume Omega 2) = 0 :=
      Lp.ext (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
    rw [dirichletRayleighQuotient_def, dirichletEnergy_def, hgrad]; simp) n

/-- **Subspace upper bound**: if an `n`-dimensional subspace `L ≤ W^{1,2}_0(Ω)` (`n ≥ 1`) has
Rayleigh quotient at most `M` on `L \ {0}`, then `dirichletVariationalEigenvalue Ω n ≤ M`. -/
theorem dirichletVariationalEigenvalue_le_of_finrank
    {L : Submodule ℝ (W1p0 volume Omega 2)} [FiniteDimensional ℝ L]
    {n : ℕ} (hn : 1 ≤ n) (hrank : Module.finrank ℝ L = n) {M : ℝ}
    (hM : ∀ u ∈ L, u ≠ 0 → dirichletRayleighQuotient u ≤ M) :
    dirichletVariationalEigenvalue Omega n ≤ M :=
  abstractMaxMin_le_of_finrank dirichletRayleighQuotient_nonneg hn hrank hM

private theorem bddAbove_maxMinSet_of_finrank
    {L : Submodule ℝ (W1p0 volume Omega 2)} [FiniteDimensional ℝ L]
    {n : ℕ} (hrank : n - 1 < Module.finrank ℝ L) {M : ℝ}
    (hM : ∀ u ∈ L, u ≠ 0 → dirichletRayleighQuotient u ≤ M) :
    BddAbove {m : ℝ | ∃ (F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial ∧
      abstractSubspaceInf (dirichletRayleighQuotient (Omega := Omega)) (LinearMap.ker F) = m} :=
  abstractMaxMin_bddAbove_of_finrank dirichletRayleighQuotient_nonneg hrank hM

private theorem rayleigh_le_of_orth_family {k : ℕ} {Φ : Fin k → W1p0 volume Omega 2}
    (hne : ∀ j, Φ j ≠ 0)
    (horth : ∀ j i, j ≠ i →
      dirichletL2Inner (Φ j) (Φ i) = 0 ∧ dirichletBilin (Φ j) (Φ i) = 0)
    {u : W1p0 volume Omega 2} (huL : u ∈ Submodule.span ℝ (Set.range Φ)) (hu0 : u ≠ 0) :
    dirichletRayleighQuotient u ≤ ∑ j : Fin k, dirichletRayleighQuotient (Φ j) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huL
  have hL2 : dirichletL2NormSq (∑ j, c j • Φ j) = ∑ j, c j ^ 2 * dirichletL2NormSq (Φ j) := by
    rw [dirichletL2NormSq_sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [(horth j i hij.symm).1, mul_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), dirichletL2Inner_self]; ring
  have hEn : dirichletEnergy (∑ j, c j • Φ j) = ∑ j, c j ^ 2 * dirichletEnergy (Φ j) := by
    rw [dirichletEnergy_sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [(horth j i hij.symm).2, mul_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), dirichletBilin_self]; ring
  rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hu0),
    hEn, hL2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hleM := Finset.single_le_sum (fun i _ ↦ dirichletRayleighQuotient_nonneg (Φ i))
    (Finset.mem_univ j)
  have hEq : dirichletEnergy (Φ j) =
      dirichletRayleighQuotient (Φ j) * dirichletL2NormSq (Φ j) := by
    rw [dirichletRayleighQuotient_def,
      div_mul_cancel₀ _ (dirichletL2NormSq_pos_iff.2 (hne j)).ne']
  rw [hEq]; nlinarith [mul_nonneg (sq_nonneg (c j)) (dirichletL2NormSq_nonneg (Φ j))]

private theorem bddAbove_maxMinSet [NeZero d]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (n : ℕ) :
    BddAbove {m : ℝ | ∃ (F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial ∧
      abstractSubspaceInf (dirichletRayleighQuotient (Omega := Omega)) (LinearMap.ker F) = m} := by
  obtain ⟨Φ, hne, horth⟩ := exists_disjoint_test_family hOmega (max n 1)
  have hli := linearIndependent_of_l2_orth hne fun j i h ↦ (horth j i h).1
  let L : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  exact bddAbove_maxMinSet_of_finrank (by rw [finrank_span_eq_card hli, Fintype.card_fin]; omega)
    fun _ huL hu0 ↦ rayleigh_le_of_orth_family hne horth huL hu0

/-- Every variational Dirichlet eigenvalue is nonnegative. -/
theorem dirichletVariationalEigenvalue_nonneg (Omega : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    0 ≤ dirichletVariationalEigenvalue Omega n :=
  abstractMaxMin_nonneg dirichletRayleighQuotient_nonneg n

/-- Variational Dirichlet eigenvalues are nondecreasing in the index `n`. -/
theorem dirichletVariationalEigenvalue_mono
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {m n : ℕ} (hmn : m ≤ n) :
    dirichletVariationalEigenvalue Omega m ≤ dirichletVariationalEigenvalue Omega n := by
  cases d with
  | zero => rw [dirichletVariationalEigenvalue_zero_dim, dirichletVariationalEigenvalue_zero_dim]
  | succ _ => exact abstractMaxMin_mono hmn (nontrivial_w1p0 hOmega) (bddAbove_maxMinSet hOmega n)

/-- **Domain monotonicity**: enlarging `Ω₁ ⊆ Ω₂` does not increase any variational eigenvalue. -/
theorem dirichletVariationalEigenvalue_anti_domain (hsub : Omega₁ ≤ Omega₂)
    (hOmega₁ : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (n : ℕ) :
    dirichletVariationalEigenvalue Omega₂ n ≤ dirichletVariationalEigenvalue Omega₁ n := by
  cases d with
  | zero => rw [dirichletVariationalEigenvalue_zero_dim, dirichletVariationalEigenvalue_zero_dim]
  | succ _ =>
    refine abstractMaxMin_anti dirichletRayleighQuotient_nonneg
      (not_finiteDimensional_w1p0 hOmega₁)
      (nontrivial_w1p0 (hOmega₁.mono (SetLike.coe_subset_coe.2 hsub)))
      (bddAbove_maxMinSet hOmega₁ n)
      (W1p0.extendByZeroL (mu := volume) (p := 2) hsub).toLinearMap (fun u hu0 ↦ ?_)
      (dirichletRayleighQuotient_extendByZeroL hsub)
    refine dirichletL2NormSq_pos_iff.1 ?_
    change 0 < ‖W1p.value (W1p0.extendByZeroL hsub u : W1p volume Omega₂ 2)‖ ^ 2
    rw [W1p0.norm_value_extendByZeroL (mu := volume) (p := 2) hsub u]
    exact dirichletL2NormSq_pos_iff.2 hu0

/-- For `n = 1`, `dirichletVariationalEigenvalue Ω 1` is the global infimum of the Rayleigh
quotient over nonzero elements of `W^{1,2}_0(Ω)`. -/
theorem dirichletVariationalEigenvalue_one_eq_sInf
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    dirichletVariationalEigenvalue Omega 1 =
      sInf {r : ℝ | ∃ u : W1p0 volume Omega 2, u ≠ 0 ∧ dirichletRayleighQuotient u = r} :=
  abstractMaxMin_one_eq_sInf dirichletRayleighQuotient (nontrivial_w1p0 hOmega)

/-- The first variational eigenvalue is at most the Rayleigh quotient of any nonzero `u`. -/
theorem dirichletVariationalEigenvalue_one_le {u : W1p0 volume Omega 2} (hu : u ≠ 0) :
    dirichletVariationalEigenvalue Omega 1 ≤ dirichletRayleighQuotient u := by
  have hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine hu (Subtype.ext (W1p.ext_value (Lp.ext ?_)))
    rw [ae_eq_bot.2 (by rw [hempty, Measure.restrict_empty])]; exact Filter.eventually_bot
  rw [dirichletVariationalEigenvalue_one_eq_sInf hne]
  exact csInf_le ⟨0, fun _ ⟨v, _, hv⟩ ↦ hv ▸ dirichletRayleighQuotient_nonneg v⟩ ⟨u, hu, rfl⟩

/-- Any uniform lower bound on the Rayleigh quotient bounds `dirichletVariationalEigenvalue Ω 1`. -/
theorem le_dirichletVariationalEigenvalue_one
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {c : ℝ}
    (hc : ∀ u : W1p0 volume Omega 2, u ≠ 0 → c ≤ dirichletRayleighQuotient u) :
    c ≤ dirichletVariationalEigenvalue Omega 1 := by
  have := nontrivial_w1p0 hOmega; obtain ⟨w, hw0⟩ := exists_ne (0 : W1p0 volume Omega 2)
  rw [dirichletVariationalEigenvalue_one_eq_sInf hOmega]
  exact le_csInf ⟨dirichletRayleighQuotient w, w, hw0, rfl⟩ fun _ ⟨u, hu, h⟩ ↦ h ▸ hc u hu

/-- The Poincaré inequality with constant `dirichletVariationalEigenvalue Ω 1`. -/
theorem dirichletVariationalEigenvalue_one_mul_norm_sq_le (u : W1p0 volume Omega 2) :
    dirichletVariationalEigenvalue Omega 1 * dirichletL2NormSq u ≤ dirichletEnergy u := by
  by_cases hu : u = 0
  · subst hu; rw [dirichletEnergy_def, dirichletL2NormSq_def, Submodule.coe_zero,
      map_zero, map_zero]; simp
  · exact (le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hu)).1
      (dirichletVariationalEigenvalue_one_le hu)

/-- **Bridge with Layer 2 `TauCeti.PDE.firstDirichletEigenvalue`**. -/
theorem dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    dirichletVariationalEigenvalue Omega 1 = firstDirichletEigenvalue hcoeff hcoercive := by
  have hgr := isGreatest_firstDirichletEigenvalue hcoeff hcoercive
    (fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _) hOmega
  refine le_antisymm (hgr.2 fun u ↦ ?_)
    (le_dirichletVariationalEigenvalue_one hOmega fun u hu ↦ ?_)
  · rw [← dirichletEnergy_eq_energyFormH1, ← dirichletL2NormSq_def]
    exact dirichletVariationalEigenvalue_one_mul_norm_sq_le u
  · rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hu),
      dirichletEnergy_eq_energyFormH1, dirichletL2NormSq_def]
    exact hgr.1 u

private theorem abs_sum_mul_sub_le {N : ℕ} {A : Fin N → Fin N → ℝ} {d₀ ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ j k, |A j k - if j = k then d₀ else 0| ≤ ε) (c : Fin N → ℝ) :
    |(∑ j, ∑ k, c j * c k * A j k) - d₀ * ∑ j, c j ^ 2| ≤ ((N : ℝ) * ε) * ∑ j, c j ^ 2 := by
  have hdiag : d₀ * ∑ j : Fin N, c j ^ 2 = ∑ j, ∑ k, c j * c k * (if j = k then d₀ else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp; ring
  rw [hdiag, ← Finset.sum_sub_distrib, show (∑ j, ((∑ k, c j * c k * A j k) -
      ∑ k, c j * c k * (if j = k then d₀ else 0))) =
      ∑ j, ∑ k, c j * c k * (A j k - if j = k then d₀ else 0) from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  calc |∑ j, ∑ k, c j * c k * (A j k - if j = k then d₀ else 0)|
      ≤ ∑ j, ∑ k, |c j * c k * (A j k - if j = k then d₀ else 0)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j, ∑ k, |c j| * |c k| * ε := Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hA j k) (by positivity)
    _ = ε * (∑ j : Fin N, |c j|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ε * ((N : ℝ) * ∑ j : Fin N, c j ^ 2) := mul_le_mul_of_nonneg_left (by
        simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ |c j|)) hε
    _ = ((N : ℝ) * ε) * ∑ j, c j ^ 2 := by ring

/-- An almost-orthonormal `L²` family in `W^{1,2}_0(Ω)` with `N ε₀ < 1` is linearly
independent. -/
theorem linearIndependent_of_almostOrthonormalL2 {N : ℕ}
    {Φ : Fin N → W1p0 volume Omega 2} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hNε₀ : (N : ℝ) * ε₀ < 1)
    (hL2 : ∀ j k, |dirichletL2Inner (Φ j) (Φ k) - if j = k then 1 else 0| ≤ ε₀) :
    LinearIndependent ℝ Φ := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : ∑ j, ∑ k, c j * c k * dirichletL2Inner (Φ j) (Φ k) = 0 := by
    rw [← dirichletL2NormSq_sum_smul, hc, dirichletL2NormSq_def, ← W1p0.valueL_apply, map_zero]
    simp
  have hbound := abs_sum_mul_sub_le hε₀ hL2 c
  have hnn : 0 ≤ ∑ j : Fin N, c j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [h0, zero_sub, one_mul, abs_neg, abs_of_nonneg hnn] at hbound
  have hsum0 : ∑ j : Fin N, c j ^ 2 = 0 := by nlinarith
  exact fun j ↦ sq_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum0 j (Finset.mem_univ j))

/-- **Almost-orthonormal trial-family upper bound** on `dirichletVariationalEigenvalue Ω N`. -/
theorem dirichletVariationalEigenvalue_le_of_almostOrthonormal {N : ℕ} (hN : 1 ≤ N)
    {Φ : Fin N → W1p0 volume Omega 2} {Λ ε₀ ε₁ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hNε₀ : (N : ℝ) * ε₀ < 1) (hε₁ : 0 ≤ ε₁)
    (hL2 : ∀ j k, |dirichletL2Inner (Φ j) (Φ k) - if j = k then 1 else 0| ≤ ε₀)
    (hGrad : ∀ j k, |dirichletBilin (Φ j) (Φ k) - if j = k then Λ else 0| ≤ ε₁) :
    dirichletVariationalEigenvalue Omega N ≤ (Λ + (N : ℝ) * ε₁) / (1 - (N : ℝ) * ε₀) := by
  have hli := linearIndependent_of_almostOrthonormalL2 hε₀ hNε₀ hL2
  let L : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  refine dirichletVariationalEigenvalue_le_of_finrank hN
    (by rw [finrank_span_eq_card hli, Fintype.card_fin]) fun u huL hu0 ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huL
  have hSpos : 0 < ∑ j : Fin N, c j ^ 2 := by
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact hu0 (by simp [fun j ↦ sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0 j (Finset.mem_univ j))])
  have hL2b := (abs_le.1 (abs_sum_mul_sub_le hε₀ hL2 c)).1
  have hEnb := (abs_le.1 (abs_sum_mul_sub_le hε₁ hGrad c)).2
  rw [← dirichletL2NormSq_sum_smul, one_mul] at hL2b; rw [← dirichletEnergy_sum_smul] at hEnb
  rw [dirichletRayleighQuotient_def,
    div_le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hu0) (by linarith)]
  have hNum_nn : 0 ≤ Λ + (N : ℝ) * ε₁ := by nlinarith [dirichletEnergy_nonneg (∑ j, c j • Φ j)]
  nlinarith

/-- If `dirichletVariationalEigenvalue Ω N < lam`, then `HasDiscreteMultiplicityAtLeast Ω lam N`. -/
theorem hasDiscreteMultiplicityAtLeast_of_eigenvalue_lt
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {lam : ℝ} {N : ℕ}
    (hN : dirichletVariationalEigenvalue Omega N < lam) :
    HasDiscreteMultiplicityAtLeast Omega lam N := fun _ hn ↦
  (dirichletVariationalEigenvalue_mono hOmega (Finset.mem_Icc.1 hn).2).trans_lt hN

/-- `HasDiscreteMultiplicityAtLeast Ω lam N` implies `N ≤ discreteMultiplicityBelow Ω lam`. -/
theorem le_discreteMultiplicityBelow_of_hasDiscreteMultiplicityAtLeast {lam : ℝ} {N : ℕ}
    (h : HasDiscreteMultiplicityAtLeast Omega lam N) :
    (N : ℕ∞) ≤ discreteMultiplicityBelow Omega lam := le_sSup ⟨N, h, rfl⟩

/-- Enlarging the domain preserves `HasDiscreteMultiplicityAtLeast`. -/
theorem hasDiscreteMultiplicityAtLeast_mono_domain (hsub : Omega₁ ≤ Omega₂)
    (hOmega₁ : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {lam : ℝ} {N : ℕ}
    (h : HasDiscreteMultiplicityAtLeast Omega₁ lam N) :
    HasDiscreteMultiplicityAtLeast Omega₂ lam N := fun n hn ↦
  (dirichletVariationalEigenvalue_anti_domain hsub hOmega₁ n).trans_lt (h n hn)

/-- Raising the threshold preserves `HasDiscreteMultiplicityAtLeast`. -/
theorem hasDiscreteMultiplicityAtLeast_mono_threshold {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {N : ℕ} (h : HasDiscreteMultiplicityAtLeast Omega lam₁ N) :
    HasDiscreteMultiplicityAtLeast Omega lam₂ N := fun n hn ↦ (h n hn).trans_le hlam

end VariationalProperties

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On `(0, 1)`, the first variational Dirichlet eigenvalue is `π²`. -/
theorem dirichletVariationalEigenvalue_intervalDomain_zero_one :
    dirichletVariationalEigenvalue (intervalDomain 0 1) 1 = Real.pi ^ 2 := by
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded (n := 0)
    (isBounded_intervalDomain (a := 0) (b := 1))
  rw [dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff hcoercive
    (nonempty_intervalDomain_iff.2 zero_lt_one),
    firstDirichletEigenvalue_laplacian_intervalDomain zero_lt_one hcoeff hcoercive]
  simp

/-- Positive non-vacuity witness: `(0, 1)` has discrete multiplicity `≥ 1` below `π² + 1`. -/
theorem hasDiscreteMultiplicityAtLeast_intervalDomain_zero_one :
    HasDiscreteMultiplicityAtLeast (intervalDomain 0 1) (Real.pi ^ 2 + 1) 1 :=
  hasDiscreteMultiplicityAtLeast_of_eigenvalue_lt (nonempty_intervalDomain_iff.2 zero_lt_one)
    (by rw [dirichletVariationalEigenvalue_intervalDomain_zero_one]; linarith)

/-- Sharpness / negative witness: `(0, 1)` does not have discrete multiplicity `≥ 1` below `π²`. -/
theorem not_hasDiscreteMultiplicityAtLeast_intervalDomain_zero_one :
    ¬ HasDiscreteMultiplicityAtLeast (intervalDomain 0 1) (Real.pi ^ 2) 1 := fun h ↦ by
  have h1 := h 1 (by simp); rw [dirichletVariationalEigenvalue_intervalDomain_zero_one] at h1
  exact lt_irrefl _ h1

end Witnesses

end PDE

end TauCeti
