module

public import PaperLib.Algebra.Lie.Bianchi.Defs

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutual Non-Isomorphism of Distinct Bianchi--Behr Lie Algebras

This module establishes that no two distinct Bianchi--Behr types `T₁ ≠ T₂` yield isomorphic
three-dimensional real Lie algebras (`LieAlgebra.isEmpty_lieEquiv_of_ne`), separating the eleven
Bianchi--Behr types via derived-ideal dimension, nilpotency, solvability, adjoint semisimplicity on
`so(3)` versus nilpotency on `sl(2, ℝ)`, and the trace/determinant invariants of `ad(x)|_[L, L]`
on two-dimensional abelian derived ideals.

## Main declarations

* `LieAlgebra.isEmpty_lieEquiv_of_ne`: for any `T₁ ≠ T₂` in `BianchiType`,
  `IsEmpty (BianchiAlgebra T₁ ≃ₗ⁅ℝ⁆ BianchiAlgebra T₂)`.

## References

* Robbert W. Scholtens, Marcello Seri, Holger Waalkens, Rien van de Weygaert, *Fundamental
  Cosmic Anisotropy and its Ramifications I: Killing vector fields and constructing their
  metric*, arXiv:2408.04938 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

private lemma lie_mem_derivedSeries_one {L : Type*} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ L 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

private lemma map_mem_derivedSeries_one {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) {v : L₁}
    (hv : v ∈ LieAlgebra.derivedSeries ℝ L₁ 1) :
    φ v ∈ LieAlgebra.derivedSeries ℝ L₂ 1 := by
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a, -, b, -, rfl⟩
    rw [LieEquiv.map_lie]
    exact Submodule.subset_span ⟨φ a, trivial, φ b, trivial, rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

private noncomputable def derivedSeriesOneEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) :
    LieAlgebra.derivedSeries ℝ L₁ 1 ≃ₗ[ℝ] LieAlgebra.derivedSeries ℝ L₂ 1 where
  toFun v := ⟨φ v.val, map_mem_derivedSeries_one φ v.property⟩
  invFun w := ⟨φ.symm w.val, map_mem_derivedSeries_one φ.symm w.property⟩
  left_inv v := Subtype.ext (φ.left_inv v.val)
  right_inv w := Subtype.ext (φ.right_inv w.val)
  map_add' u v := Subtype.ext (map_add φ u.val v.val)
  map_smul' r u := Subtype.ext (map_smul φ r u.val)

private lemma derivedDim_eq_of_lieEquiv {T₁ T₂ : BianchiType}
    (φ : BianchiAlgebra T₁ ≃ₗ⁅ℝ⁆ BianchiAlgebra T₂) :
    BianchiAlgebra.derivedDim T₁ = BianchiAlgebra.derivedDim T₂ := by
  rw [← BianchiAlgebra.finrank_derivedSeries_one T₁,
    ← BianchiAlgebra.finrank_derivedSeries_one T₂]
  exact (derivedSeriesOneEquiv φ).finrank_eq

private lemma not_lieEquiv_II_III : IsEmpty (BianchiAlgebra .II ≃ₗ⁅ℝ⁆ BianchiAlgebra .III) := by
  refine ⟨fun φ ↦ ?_⟩
  let u : BianchiAlgebra .III := ⟨1, 0, 0⟩
  let v : BianchiAlgebra .III := ⟨0, 1, 1⟩
  have h0 : ⁅φ.symm u, ⁅φ.symm u, φ.symm v⁆⁆ = 0 := by
    ext <;> simp only [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
      BianchiLie.zero_x₁, BianchiLie.zero_x₂, BianchiLie.zero_x₃] <;>
      simp [BianchiType.params_II]
  have h1 : ⁅u, ⁅u, v⁆⁆ = 0 := by
    calc ⁅u, ⁅u, v⁆⁆ = φ ⁅φ.symm u, ⁅φ.symm u, φ.symm v⁆⁆ := by
            simp only [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
      _ = 0 := by rw [h0, map_zero]
  have h2 := congrArg BianchiLie.x₂ h1
  simp only [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃, BianchiLie.zero_x₂,
    u, v] at h2
  simp [BianchiType.params_III] at h2
  norm_num at h2

private lemma not_lieEquiv_VIII_IX : IsEmpty (BianchiAlgebra .VIII ≃ₗ⁅ℝ⁆ BianchiAlgebra .IX) := by
  refine ⟨fun φ ↦ ?_⟩
  let x₀ : BianchiAlgebra .VIII := ⟨1, 1, 0⟩
  have hx₀ : x₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg BianchiLie.x₁ h)
  let u : BianchiAlgebra .IX := φ x₀
  have hu : u ≠ 0 := fun h ↦ hx₀ (φ.injective (h.trans (map_zero φ).symm))
  let r2 : ℝ := u.x₁ ^ 2 + u.x₂ ^ 2 + u.x₃ ^ 2
  have hr2 : 0 < r2 := by
    by_contra hle; push Not at hle
    have hx1 : u.x₁ = 0 := by nlinarith [sq_nonneg u.x₁, sq_nonneg u.x₂, sq_nonneg u.x₃]
    have hx2 : u.x₂ = 0 := by nlinarith [sq_nonneg u.x₁, sq_nonneg u.x₂, sq_nonneg u.x₃]
    have hx3 : u.x₃ = 0 := by nlinarith [sq_nonneg u.x₁, sq_nonneg u.x₂, sq_nonneg u.x₃]
    exact hu (by ext <;> simp [hx1, hx2, hx3])
  have hz_ex : ∃ z : BianchiAlgebra .IX,
      z ≠ 0 ∧ u.x₁ * z.x₁ + u.x₂ * z.x₂ + u.x₃ * z.x₃ = 0 := by
    by_cases h12 : u.x₁ ≠ 0 ∨ u.x₂ ≠ 0
    · refine ⟨⟨-u.x₂, u.x₁, 0⟩, fun h ↦ ?_, by ring⟩
      rcases h12 with h1 | h2
      · exact h1 (congrArg BianchiLie.x₂ h)
      · exact h2 (neg_eq_zero.mp (congrArg BianchiLie.x₁ h))
    · push Not at h12
      exact ⟨⟨1, 0, 0⟩, fun h ↦ one_ne_zero (congrArg BianchiLie.x₁ h), by simp [h12.1, h12.2]⟩
  obtain ⟨z, hz, hdot⟩ := hz_ex
  have h2z : ⁅u, ⁅u, z⁆⁆ = (-r2) • z := by
    dsimp [r2]
    ext
    · simp only [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
        BianchiType.params_IX, BianchiLie.smul_x₁, smul_eq_mul]
      linear_combination u.x₁ * hdot
    · simp only [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
        BianchiType.params_IX, BianchiLie.smul_x₂, smul_eq_mul]
      linear_combination u.x₂ * hdot
    · simp only [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
        BianchiType.params_IX, BianchiLie.smul_x₃, smul_eq_mul]
      linear_combination u.x₃ * hdot
  have h4z : ⁅u, ⁅u, ⁅u, ⁅u, z⁆⁆⁆⁆ = (r2 ^ 2) • z := by
    rw [h2z, lie_smul, lie_smul, h2z, smul_smul]; congr 1; ring
  have hVIII3 : ∀ y : BianchiAlgebra .VIII, ⁅x₀, ⁅x₀, ⁅x₀, y⁆⁆⁆ = 0 := fun y ↦ by
    ext <;> (
      simp only [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
        BianchiLie.zero_x₁, BianchiLie.zero_x₂, BianchiLie.zero_x₃, x₀]
      simp [BianchiType.params_VIII])
  have hVIII : ⁅x₀, ⁅x₀, ⁅x₀, ⁅x₀, φ.symm z⁆⁆⁆⁆ = 0 := hVIII3 ⁅x₀, φ.symm z⁆
  have hIX : ⁅u, ⁅u, ⁅u, ⁅u, z⁆⁆⁆⁆ = 0 := by
    calc ⁅u, ⁅u, ⁅u, ⁅u, z⁆⁆⁆⁆
        = φ ⁅x₀, ⁅x₀, ⁅x₀, ⁅x₀, φ.symm z⁆⁆⁆⁆ := by
            simp only [u, LieEquiv.map_lie, LieEquiv.apply_symm_apply]
      _ = 0 := by rw [hVIII, map_zero]
  rw [hIX] at h4z
  rcases smul_eq_zero.mp h4z.symm with h0 | h0
  · exact (pow_ne_zero 2 (ne_of_gt hr2)) h0
  · exact hz h0

private noncomputable def adDerived (L : Type*) [LieRing L] [LieAlgebra ℝ L] (x : L) :
    LieAlgebra.derivedSeries ℝ L 1 →ₗ[ℝ] LieAlgebra.derivedSeries ℝ L 1 where
  toFun v := ⟨⁅x, v.val⁆, lie_mem_derivedSeries_one x v.val⟩
  map_add' u v := Subtype.ext (lie_add x u.val v.val)
  map_smul' r u := Subtype.ext (lie_smul r x u.val)

@[simp]
private lemma adDerived_apply (L : Type*) [LieRing L] [LieAlgebra ℝ L] (x : L)
    (v : LieAlgebra.derivedSeries ℝ L 1) :
    (adDerived L x v : L) = ⁅x, v.val⁆ := rfl

private lemma trace_adDerived_conj {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) (x : L₁) :
    LinearMap.trace ℝ _ (adDerived L₂ (φ x)) = LinearMap.trace ℝ _ (adDerived L₁ x) := by
  let ψ := derivedSeriesOneEquiv φ
  have hconj : adDerived L₂ (φ x) = ψ.conj (adDerived L₁ x) := by
    ext v
    simp [LinearEquiv.conj_apply, ψ, derivedSeriesOneEquiv, LieEquiv.map_lie,
      LieEquiv.apply_symm_apply]
  rw [hconj, LinearMap.trace_conj']

private lemma det_adDerived_conj {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (φ : L₁ ≃ₗ⁅ℝ⁆ L₂) (x : L₁) :
    LinearMap.det (adDerived L₂ (φ x)) = LinearMap.det (adDerived L₁ x) := by
  let ψ := derivedSeriesOneEquiv φ
  have hconj : adDerived L₂ (φ x) =
      (ψ : _ →ₗ[ℝ] _) ∘ₗ adDerived L₁ x ∘ₗ (ψ.symm : _ →ₗ[ℝ] _) := by
    ext v
    simp [ψ, derivedSeriesOneEquiv, LieEquiv.map_lie, LieEquiv.apply_symm_apply]
  rw [hconj, LinearMap.det_conj]

private lemma mem_derivedSeries_one_iff_x₁ (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) (hdet : p.n₂ * p.n₃ + p.a ^ 2 ≠ 0) (x : BianchiLie p hp) :
    x ∈ LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 ↔ x.x₁ = 0 := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.x₁ = 0) ?_ rfl ?_ ?_ hx
    · rintro _ ⟨a, -, b, -, rfl⟩; simp [hn₁]
    · rintro y z _ _ hy hz; simp [hy, hz]
    · rintro r y _ hy; simp [hy]
  · intro hx₁
    set D := p.n₂ * p.n₃ + p.a ^ 2
    have he₂ : BianchiLie.e₂ p hp =
        (p.n₃ / D) • ⁅BianchiLie.e₃ p hp, BianchiLie.e₁ p hp⁆ +
          (-p.a / D) • ⁅BianchiLie.e₁ p hp, BianchiLie.e₂ p hp⁆ := by
      ext <;> simp
      · field_simp [hdet]; ring
      · ring
    have he₃ : BianchiLie.e₃ p hp =
        (p.a / D) • ⁅BianchiLie.e₃ p hp, BianchiLie.e₁ p hp⁆ +
          (p.n₂ / D) • ⁅BianchiLie.e₁ p hp, BianchiLie.e₂ p hp⁆ := by
      ext <;> simp
      · ring
      · field_simp [hdet]; ring
    have hx : x = x.x₂ • BianchiLie.e₂ p hp + x.x₃ • BianchiLie.e₃ p hp := by
      ext <;> simp [hx₁]
    rw [hx]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [he₂]
      exact add_mem (Submodule.smul_mem _ _ (lie_mem_derivedSeries_one _ _))
        (Submodule.smul_mem _ _ (lie_mem_derivedSeries_one _ _))
    · rw [he₃]
      exact add_mem (Submodule.smul_mem _ _ (lie_mem_derivedSeries_one _ _))
        (Submodule.smul_mem _ _ (lie_mem_derivedSeries_one _ _))

private noncomputable def derivedEquivFin2 (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) (hdet : p.n₂ * p.n₃ + p.a ^ 2 ≠ 0) :
    LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x.val.x₂, x.val.x₃]
  invFun v := ⟨⟨0, v 0, v 1⟩, (mem_derivedSeries_one_iff_x₁ p hp hn₁ hdet _).mpr rfl⟩
  left_inv x := Subtype.ext (by
    ext <;> simp [(mem_derivedSeries_one_iff_x₁ p hp hn₁ hdet x.val).mp x.property])
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp]
private lemma derivedEquivFin2_apply (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) (hdet : p.n₂ * p.n₃ + p.a ^ 2 ≠ 0)
    (x : LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1) :
    derivedEquivFin2 p hp hn₁ hdet x = ![x.val.x₂, x.val.x₃] := rfl

@[simp]
private lemma derivedEquivFin2_symm_apply (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) (hdet : p.n₂ * p.n₃ + p.a ^ 2 ≠ 0) (v : Fin 2 → ℝ) :
    ((derivedEquivFin2 p hp hn₁ hdet).symm v : BianchiLie p hp) = ⟨0, v 0, v 1⟩ := rfl

private lemma trace_adDerived_bianchiLie (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) (hdet : p.n₂ * p.n₃ + p.a ^ 2 ≠ 0) (x : BianchiLie p hp) :
    LinearMap.trace ℝ _ (adDerived (BianchiLie p hp) x) = -2 * p.a * x.x₁ := by
  let e := derivedEquivFin2 p hp hn₁ hdet
  rw [← LinearMap.trace_conj' (adDerived (BianchiLie p hp) x) e,
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2))]
  simp [Matrix.trace_fin_two, LinearEquiv.conj_apply, e]
  ring

private lemma det_adDerived_bianchiLie (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) (hdet : p.n₂ * p.n₃ + p.a ^ 2 ≠ 0) (x : BianchiLie p hp) :
    LinearMap.det (adDerived (BianchiLie p hp) x) = (p.a ^ 2 + p.n₂ * p.n₃) * x.x₁ ^ 2 := by
  let e := derivedEquivFin2 p hp hn₁ hdet
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (e : _ →ₗ[ℝ] _) ∘ₗ adDerived (BianchiLie p hp) x ∘ₗ (e.symm : _ →ₗ[ℝ] _)
  have hdet_eq : LinearMap.det (adDerived (BianchiLie p hp) x) = LinearMap.det f :=
    (LinearMap.det_conj (adDerived (BianchiLie p hp) x) e).symm
  rw [hdet_eq, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) f, Matrix.det_fin_two]
  simp [-LinearMap.det_toMatrix, f, e]
  ring

private lemma dim2_params_spec (T : BianchiType) (hT : BianchiAlgebra.derivedDim T = 2) :
    T.params.n₁ = 0 ∧ T.params.n₂ * T.params.n₃ + T.params.a ^ 2 ≠ 0 := by
  cases T with
  | VI₀ | VII₀ | IV | V => exact ⟨rfl, by norm_num⟩
  | VIh h hh0 hh1 =>
    refine ⟨rfl, ?_⟩
    have hsq : Real.sqrt (-h) ^ 2 = -h := Real.sq_sqrt (by linarith)
    intro h0
    simp only [BianchiType.params_VIh] at h0
    rw [hsq] at h0
    exact hh1 (by linarith)
  | VIIh h hh =>
    refine ⟨rfl, ?_⟩
    simp only [BianchiType.params_VIIh]
    positivity
  | _ => simp at hT

private lemma dim2_invariant_of_bianchiType {T₁ T₂ : BianchiType}
    (hT₁ : BianchiAlgebra.derivedDim T₁ = 2) (hT₂ : BianchiAlgebra.derivedDim T₂ = 2)
    (φ : BianchiAlgebra T₁ ≃ₗ⁅ℝ⁆ BianchiAlgebra T₂) :
    T₁.isClassA = T₂.isClassA ∧
      (T₂.params.n₂ * T₂.params.n₃) * T₁.params.a ^ 2 =
        (T₁.params.n₂ * T₁.params.n₃) * T₂.params.a ^ 2 ∧
      (T₁.params.a = 0 → T₂.params.a = 0 →
        ∃ r : ℝ, (T₂.params.n₂ * T₂.params.n₃) * r ^ 2 = T₁.params.n₂ * T₁.params.n₃) := by
  obtain ⟨hn₁₁, hdet₁⟩ := dim2_params_spec T₁ hT₁
  obtain ⟨hn₁₂, hdet₂⟩ := dim2_params_spec T₂ hT₂
  let y := φ (BianchiLie.e₁ T₁.params T₁.jacobi)
  have htr := trace_adDerived_conj φ (BianchiLie.e₁ T₁.params T₁.jacobi)
  rw [trace_adDerived_bianchiLie T₂.params T₂.jacobi hn₁₂ hdet₂ y,
    trace_adDerived_bianchiLie T₁.params T₁.jacobi hn₁₁ hdet₁
      (BianchiLie.e₁ T₁.params T₁.jacobi)] at htr
  have hdt := det_adDerived_conj φ (BianchiLie.e₁ T₁.params T₁.jacobi)
  rw [det_adDerived_bianchiLie T₂.params T₂.jacobi hn₁₂ hdet₂ y,
    det_adDerived_bianchiLie T₁.params T₁.jacobi hn₁₁ hdet₁
      (BianchiLie.e₁ T₁.params T₁.jacobi)] at hdt
  simp only [BianchiLie.e₁_x₁, mul_one, one_pow] at htr hdt
  have ha : T₂.params.a * y.x₁ = T₁.params.a := by linarith
  have ha_iff : T₁.params.a = 0 ↔ T₂.params.a = 0 := by
    constructor
    · intro ha1
      by_contra ha2
      have hy0 : y.x₁ = 0 := (mul_eq_zero.mp (ha.trans ha1)).resolve_left ha2
      have hdt0 : T₁.params.a ^ 2 + T₁.params.n₂ * T₁.params.n₃ = 0 := by
        simpa [hy0] using hdt.symm
      rw [ha1, sq, zero_mul, zero_add] at hdt0
      rw [ha1, sq, zero_mul, add_zero] at hdet₁
      exact hdet₁ hdt0
    · intro ha2
      rw [ha2, zero_mul] at ha
      exact ha.symm
  have hclassA_eq : T₁.isClassA = T₂.isClassA := by
    have hiff : T₁.isClassA = true ↔ T₂.isClassA = true :=
      (BianchiType.params_a_eq_zero_iff T₁).symm.trans
        (ha_iff.trans (BianchiType.params_a_eq_zero_iff T₂))
    cases h1c : T₁.isClassA <;> cases h2c : T₂.isClassA <;> simp_all
  refine ⟨hclassA_eq, ?_, fun _ _ ↦ ⟨y.x₁, by nlinarith⟩⟩
  calc
    (T₂.params.n₂ * T₂.params.n₃) * T₁.params.a ^ 2
      = (T₂.params.n₂ * T₂.params.n₃) * (T₂.params.a * y.x₁) ^ 2 := by rw [ha]
    _ = ((T₂.params.a ^ 2 + T₂.params.n₂ * T₂.params.n₃) * y.x₁ ^ 2 -
          (T₂.params.a * y.x₁) ^ 2) * T₂.params.a ^ 2 := by ring
    _ = ((T₁.params.a ^ 2 + T₁.params.n₂ * T₁.params.n₃) - T₁.params.a ^ 2) *
          T₂.params.a ^ 2 := by rw [hdt, ha]
    _ = (T₁.params.n₂ * T₁.params.n₃) * T₂.params.a ^ 2 := by ring

private lemma not_lieEquiv_IV_V : IsEmpty (BianchiAlgebra .IV ≃ₗ⁅ℝ⁆ BianchiAlgebra .V) := by
  refine ⟨fun φ ↦ ?_⟩
  let u : BianchiAlgebra .IV := ⟨1, 0, 0⟩
  let v : BianchiAlgebra .IV := ⟨0, 1, 0⟩
  have hv : v ∈ LieAlgebra.derivedSeries ℝ (BianchiAlgebra .IV) 1 :=
    (mem_derivedSeries_one_iff_x₁ _ _ rfl (by norm_num) v).mpr rfl
  have hφv : φ v ∈ LieAlgebra.derivedSeries ℝ (BianchiAlgebra .V) 1 :=
    map_mem_derivedSeries_one φ hv
  have hφv1 : (φ v).x₁ = 0 :=
    (mem_derivedSeries_one_iff_x₁ _ _ rfl (by norm_num) (φ v)).mp hφv
  have hV : ⁅φ u, φ v⁆ = (-(φ u).x₁) • φ v := by
    ext <;> (
      simp only [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
        BianchiLie.smul_x₁, BianchiLie.smul_x₂, BianchiLie.smul_x₃, smul_eq_mul, hφv1]
      simp [BianchiType.params_V])
  have hIV : ⁅u, v⁆ = (-(φ u).x₁) • v := φ.injective (by
    calc φ ⁅u, v⁆ = ⁅φ u, φ v⁆ := LieEquiv.map_lie φ u v
      _ = (-(φ u).x₁) • φ v := hV
      _ = φ ((-(φ u).x₁) • v) := (map_smul φ _ _).symm)
  have h3 := congrArg BianchiLie.x₃ hIV
  have h2 := congrArg BianchiLie.x₂ hIV
  simp only [BianchiLie.lie_x₂, BianchiLie.lie_x₃, BianchiLie.smul_x₂, BianchiLie.smul_x₃,
    smul_eq_mul, u, v] at h2 h3
  simp [BianchiType.params_IV] at h2 h3

/-- For any two distinct Bianchi--Behr types `T₁ ≠ T₂`, there is no real Lie algebra isomorphism
`BianchiAlgebra T₁ ≃ₗ⁅ℝ⁆ BianchiAlgebra T₂`. -/
theorem isEmpty_lieEquiv_of_ne {T₁ T₂ : BianchiType} (h : T₁ ≠ T₂) :
    IsEmpty (BianchiAlgebra T₁ ≃ₗ⁅ℝ⁆ BianchiAlgebra T₂) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdim := derivedDim_eq_of_lieEquiv φ
  rcases T₁ with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨h₁, hh0₁, hh1₁⟩ | ⟨h₁, hh1₁⟩ <;>
    rcases T₂ with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨h₂, hh0₂, hh1₂⟩ | ⟨h₂, hh1₂⟩ <;>
    simp at hdim
  all_goals try exact h rfl
  all_goals try exact not_lieEquiv_II_III.false φ
  all_goals try exact not_lieEquiv_II_III.false φ.symm
  all_goals try exact not_lieEquiv_VIII_IX.false φ
  all_goals try exact not_lieEquiv_VIII_IX.false φ.symm
  all_goals obtain ⟨hclassA_eq, hpoly, hclassA⟩ := dim2_invariant_of_bianchiType rfl rfl φ
  all_goals simp at hclassA_eq
  all_goals try exact not_lieEquiv_IV_V.false φ
  all_goals try exact not_lieEquiv_IV_V.false φ.symm
  all_goals try (obtain ⟨r, hr⟩ := hclassA rfl rfl; simp at hr; nlinarith [sq_nonneg r])
  all_goals try (simp at hpoly; done)
  · simp only [BianchiType.params_VIh, Real.sq_sqrt (by linarith : 0 ≤ -h₁),
      Real.sq_sqrt (by linarith : 0 ≤ -h₂)] at hpoly
    obtain rfl : h₁ = h₂ := by linarith
    exact h rfl
  · simp only [BianchiType.params_VIh, BianchiType.params_VIIh,
      Real.sq_sqrt (by linarith : 0 ≤ -h₁), Real.sq_sqrt (by linarith : 0 ≤ h₂)] at hpoly
    linarith
  · simp only [BianchiType.params_VIIh, BianchiType.params_VIh,
      Real.sq_sqrt (by linarith : 0 ≤ h₁), Real.sq_sqrt (by linarith : 0 ≤ -h₂)] at hpoly
    linarith
  · simp only [BianchiType.params_VIIh, Real.sq_sqrt (by linarith : 0 ≤ h₁),
      Real.sq_sqrt (by linarith : 0 ≤ h₂)] at hpoly
    obtain rfl : h₁ = h₂ := by linarith
    exact h rfl

end LieAlgebra
