/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.AglerDecomposition

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# One-Variable Agler–McCarthy Theorem and Matrix-Supremum Corollary

Formalizes the one-variable (`d = 1`) Agler–McCarthy realization theorem (`[am2015]`) on analytic
polyhedra `aglerPolyhedron U γ = {z ∈ U | ∀ j : Fin m, ‖γ j z‖ < 1}` (`0 < m`) and its
matrix-supremum corollary (`aglerGammaNorm_le_of_generic`):

1. **Colligation transfer function**: unitary colligation realization of scalar and Hilbert-space
   transfer functions via `opMonomial`, Cauchy coefficient bounds on polydiscs, and radial limit
   `r → 1⁻` for `IsAglerOperator`s.
2. **Polydisc compactness & main theorems**: `polydiscSeries`, `differentiableOn_polydiscSeries`,
   `aglerMcCarthy_exists_polydisc_extension`, `aglerGammaNorm_le_of_generic`,
   `aglerGammaNorm_eq_aglerGenericNorm`, and `[Nontrivial]` witnesses.

## Main declarations

- `OperatorDilation.opMonomial`, `OperatorDilation.polydiscSeries`,
  `OperatorDilation.differentiableOn_polydiscSeries`
- `OperatorDilation.aglerMcCarthy_exists_polydisc_extension`
- `OperatorDilation.aglerGammaNorm_le_of_generic`,
  `OperatorDilation.aglerGammaNorm_eq_aglerGenericNorm`

## References

* Jim Agler, Zinaida A. Lykova, N. J. Young, *On the Operators with Numerical Range in an
  Ellipse*, arXiv:2311.00680 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology ContinuousLinearMap Matrix
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder

namespace OperatorDilation

universe u

/-! ### Section 3: Lurking Isometry, Colligation Transfer Function, and Operator Monomials -/

section ColligationAndTransfer

/-- Noncommutative operator monomial `∏_{j=0}^{m-1} X_j^{α_j}` realized via `List.prod`. -/
def opMonomial {m : ℕ} {R : Type*} [Monoid R] (X : Fin m → R) (α : Fin m → ℕ) : R :=
  (List.ofFn fun j : Fin m ↦ X j ^ α j).prod

/-- Definitional formula for `OperatorDilation.opMonomial`. -/
theorem opMonomial_def {m : ℕ} {R : Type*} [Monoid R] (X : Fin m → R) (α : Fin m → ℕ) :
    opMonomial X α = (List.ofFn fun j : Fin m ↦ X j ^ α j).prod := rfl

@[simp]
theorem opMonomial_zero {R : Type*} [Monoid R] (X : Fin 0 → R) (α : Fin 0 → ℕ) :
    opMonomial X α = 1 := rfl

private lemma opMonomial_succ {m : ℕ} {R : Type*} [Monoid R] (X : Fin (m + 1) → R)
    (α : Fin (m + 1) → ℕ) :
    opMonomial X α = X 0 ^ α 0 * opMonomial (X ∘ Fin.succ) (α ∘ Fin.succ) := by
  simp [opMonomial, List.ofFn_succ]

private lemma norm_opPow_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  cases k with
  | zero => rw [pow_zero, pow_zero]; exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ k => exact norm_pow_le' _ (Nat.succ_pos k)

private lemma norm_opMonomial_le {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (X : Fin m → (H →L[ℂ] H)) (α : Fin m → ℕ) : ‖opMonomial X α‖ ≤ ∏ j : Fin m, ‖X j‖ ^ α j := by
  induction m with
  | zero =>
    rw [opMonomial_zero, Finset.univ_eq_empty, Finset.prod_empty]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ m ih =>
    rw [opMonomial_succ, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_opPow_le _ _) (ih _ _)
      (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))

private lemma opMonomial_smul {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (z : Fin m → ℂ) (X : Fin m → (H →L[ℂ] H)) (α : Fin m → ℕ) :
    opMonomial (fun j ↦ z j • X j) α = (∏ j : Fin m, z j ^ α j) • opMonomial X α := by
  induction m with
  | zero => simp [opMonomial_zero]
  | succ m ih =>
    rw [opMonomial_succ, Fin.prod_univ_succ, opMonomial_succ]
    change (z 0 • X 0) ^ α 0 * opMonomial (fun j ↦ (z ∘ Fin.succ) j • (X ∘ Fin.succ) j)
      (α ∘ Fin.succ) = _
    rw [ih _ _ (α ∘ Fin.succ), smul_pow, smul_mul_smul_comm]; rfl

private lemma opMonomial_const_one {m : ℕ} (α : Fin m → ℕ) :
    opMonomial (fun _ : Fin m ↦ (1 : ℂ →L[ℂ] ℂ)) α = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [opMonomial_succ, one_pow, one_mul]; exact ih (α ∘ Fin.succ)

private lemma opMonomial_zero_exp {m : ℕ} {R : Type*} [Monoid R] (Y : Fin m → R) :
    opMonomial Y 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [opMonomial_succ, Pi.zero_apply, pow_zero, one_mul]; exact ih (Y ∘ Fin.succ)

private lemma opMonomial_mul_comm {m : ℕ} {R : Type*} [Monoid R] (Y : Fin m → R)
    (hY : ∀ i j, Commute (Y i) (Y j)) (j₀ : Fin m) (d : Fin m → ℕ) :
    Y j₀ * opMonomial Y d = opMonomial Y (fun j ↦ (if j = j₀ then 1 else 0) + d j) := by
  induction m with
  | zero => exact j₀.elim0
  | succ m ih =>
    rw [opMonomial_succ, opMonomial_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) j₀
    · rw [← mul_assoc, ← pow_succ']
      congr 1
      · simp [add_comm]
      · congr 1; ext j; simp
    · rw [← mul_assoc, ((hY i.succ 0).pow_right (d 0)).eq, mul_assoc]
      change Y 0 ^ d 0 * ((Y ∘ Fin.succ) i * opMonomial (Y ∘ Fin.succ) (d ∘ Fin.succ)) = _
      rw [ih (Y ∘ Fin.succ) (fun _ _ ↦ hY _ _) i (d ∘ Fin.succ)]
      congr 1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero i), zero_add]
      · congr 1; ext j; simp [Fin.succ_inj]

private lemma listProd_comm_eq_opMonomial {m l : ℕ} {R : Type*} [Monoid R] (Y : Fin m → R)
    (hY : ∀ i j, Commute (Y i) (Y j)) (f : Fin l → Fin m) :
    (List.ofFn fun i : Fin l ↦ Y (f i)).prod =
      opMonomial Y (fun j ↦ (Finset.univ.filter fun i : Fin l ↦ f i = j).card) := by
  induction l with
  | zero => simp [show (fun _ : Fin m ↦ 0) = (0 : Fin m → ℕ) from rfl, opMonomial_zero_exp]
  | succ l ih =>
    rw [List.ofFn_succ, List.prod_cons]
    change Y (f 0) * (List.ofFn fun i : Fin l ↦ Y ((f ∘ Fin.succ) i)).prod = _
    rw [ih (f ∘ Fin.succ), opMonomial_mul_comm Y hY (f 0)]
    congr 1; ext j
    simp only [Finset.card_filter, Fin.sum_univ_succ, Function.comp_apply, eq_comm]

private lemma exists_unitary_colligation {m n : ℕ} {w : Fin m → Fin n → ℂ} {v : Fin n → ℂ}
    {Γ : Fin m → Matrix (Fin n) (Fin n) ℂ} (hΓ : ∀ j, (Γ j).PosSemidef)
    (hdecomp : ∀ a b : Fin n,
      1 - star (v a) * v b = ∑ j, (1 - star (w j a) * w j b) * Γ j a b) :
    ∃ V : unitaryGroup (Option (Fin m × Fin n)) ℂ,
      let B := fun j ↦ CFC.sqrt (Γ j)
      ∀ a : Fin n,
        (V.val none none +
            ∑ p : Fin m × Fin n, V.val none (some p) * (w p.1 a * B p.1 p.2 a) = v a) ∧
          ∀ q : Fin m × Fin n,
            V.val (some q) none +
              ∑ p : Fin m × Fin n, V.val (some q) (some p) * (w p.1 a * B p.1 p.2 a) =
                B q.1 q.2 a := by
  classical
  let B : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j ↦ CFC.sqrt (Γ j)
  have hB_herm : ∀ j, (B j).IsHermitian := fun j ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Γ j))).isHermitian
  have hB_sq : ∀ j, B j * B j = Γ j := fun j ↦ CFC.sqrt_mul_sqrt_self (Γ j) (hΓ j).nonneg
  let ι := Fin m × Fin n; let E := EuclideanSpace ℂ (Option ι)
  let ξ : Fin n → E := fun a ↦ WithLp.toLp 2 fun o ↦ Option.elim o 1 fun p ↦ w p.1 a * B p.1 p.2 a
  let η : Fin n → E := fun a ↦ WithLp.toLp 2 fun o ↦ Option.elim o (v a) fun p ↦ B p.1 p.2 a
  have hB_prod : ∀ j a b, ∑ k : Fin n, star (B j k a) * B j k b = Γ j a b := fun j a b ↦ by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) (hB_sq j)
    rw [Matrix.mul_apply] at h; refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
    simpa [Matrix.conjTranspose_apply] using congrArg (· * B j k b) ((hB_herm j).apply a k)
  have hinner : ∀ a b : Fin n, ⟪ξ a, ξ b⟫_ℂ = ⟪η a, η b⟫_ℂ := fun a b ↦ by
    dsimp only [E, ι]
    simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_option, ξ, η,
      Option.elim_none, Option.elim_some, map_one, one_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : (∑ x, ∑ y, (starRingEnd ℂ) (w x a * B x y a) * (w x b * B x y b)) =
        ∑ x, star (w x a) * w x b * Γ x a b := Finset.sum_congr rfl fun x _ ↦ by
      rw [← hB_prod x a b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [map_mul, RCLike.star_def]; ring
    have h2 : (∑ x, ∑ y, (starRingEnd ℂ) (B x y a) * B x y b) = ∑ x, Γ x a b :=
      Finset.sum_congr rfl fun x _ ↦ hB_prod x a b
    rw [h1, h2, ← sub_eq_zero]
    calc 1 + ∑ x, star (w x a) * w x b * Γ x a b - ((starRingEnd ℂ) (v a) * v b + ∑ x, Γ x a b)
        = (1 - star (v a) * v b) - ∑ x, (1 - star (w x a) * w x b) * Γ x a b := by
          simp only [sub_mul, one_mul, Finset.sum_sub_distrib, RCLike.star_def]; ring
      _ = 0 := sub_eq_zero.mpr (hdecomp a b)
  have hnorm_sum : ∀ c : Fin n → ℂ, ‖∑ a, c a • ξ a‖ = ‖∑ a, c a • η a‖ := fun c ↦ by
    have hre : ∀ u : E, ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := fun u ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hre, hre]; congr 1
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner]
  let Sξ := Submodule.span ℂ (Set.range ξ); let Sη := Submodule.span ℂ (Set.range η)
  let mkLin (v' : Fin n → E) : (Fin n → ℂ) →ₗ[ℂ] E :=
    { toFun := fun c ↦ ∑ a, c a • v' a
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
  let f := mkLin ξ; let g := mkLin η
  have hspan : ∀ (v' : Fin n → E) y, y ∈ Submodule.span ℂ (Set.range v') →
      ∃ c : Fin n → ℂ, mkLin v' c = y := fun v' y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨Pi.single a 1, by simp [mkLin, Pi.single_apply]⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, rfl⟩ := ih₁; obtain ⟨c₂, rfl⟩ := ih₂; exact ⟨_, map_add _ _ _⟩
    | smul _ _ _ ih => obtain ⟨c, rfl⟩ := ih; exact ⟨_, map_smul _ _ _⟩
  have hmem_Sξ := hspan ξ
  have hfg_eq : ∀ {c₁ c₂}, f c₁ = f c₂ → g c₁ = g c₂ := fun {c₁ c₂} h ↦ by
    have hg0 : ‖g (c₁ - c₂)‖ = 0 := by
      change ‖∑ a, (c₁ - c₂) a • η a‖ = 0; rw [← hnorm_sum (c₁ - c₂)]
      change ‖f (c₁ - c₂)‖ = 0; rw [map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_eq_zero.mp hg0)
  have hg_mem : ∀ c : Fin n → ℂ, g c ∈ Sη := fun c ↦
    show (∑ a, c a • η a) ∈ Sη from
      Submodule.sum_mem Sη fun a _ ↦ Submodule.smul_mem Sη _ (Submodule.subset_span ⟨a, rfl⟩)
  have hch : ∀ y : Sξ, f (hmem_Sξ y.val y.property).choose = y.val :=
    fun y ↦ (hmem_Sξ y.val y.property).choose_spec
  let U₀_isom : Sξ →ₗᵢ[ℂ] Sη :=
    { toFun := fun y ↦ ⟨g (hmem_Sξ y.val y.property).choose, hg_mem _⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        dsimp; rw [← map_add]; exact hfg_eq (by rw [hch (y₁ + y₂), map_add, hch y₁, hch y₂]; rfl)
      map_smul' := fun r y ↦ Subtype.ext <| by
        dsimp; rw [← map_smul]; exact hfg_eq (by rw [hch (r • y), map_smul, hch y]; rfl)
      norm_map' := fun y ↦ by
        change ‖g _‖ = ‖y.val‖; conv_rhs => rw [← hch y]
        exact (hnorm_sum _).symm }
  let U₀ : Sξ ≃ₗᵢ[ℂ] Sη := LinearIsometryEquiv.ofSurjective U₀_isom fun ⟨z, hz⟩ ↦ by
    obtain ⟨c, rfl⟩ := hspan η z hz
    have hfc : f c ∈ Sξ := show (∑ a, c a • ξ a) ∈ Sξ from
      Submodule.sum_mem Sξ fun a _ ↦ Submodule.smul_mem Sξ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact ⟨⟨f c, hfc⟩, Subtype.ext (hfg_eq (hch ⟨f c, hfc⟩))⟩
  have hdim_eq : Module.finrank ℂ Sξᗮ = Module.finrank ℂ Sηᗮ := by
    have h1 := Sξ.finrank_add_finrank_orthogonal; have h2 := Sη.finrank_add_finrank_orthogonal
    have h0 := U₀.toLinearEquiv.finrank_eq; omega
  let U₁ : Sξᗮ ≃ₗᵢ[ℂ] Sηᗮ :=
    (stdOrthonormalBasis ℂ Sξᗮ).equiv (stdOrthonormalBasis ℂ Sηᗮ) (finCongr hdim_eq)
  let Pξ := Sξ.orthogonalProjectionOnto
  let Qξ : E →ₗ[ℂ] Sξᗮ :=
    { toFun := fun x ↦ ⟨x - Sξ.starProjection x, Sξ.sub_starProjection_mem_orthogonal x⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }
  let U_isom : E →ₗᵢ[ℂ] E :=
    { toFun := fun x ↦ (U₀ (Pξ x) : E) + (U₁ (Qξ x) : E)
      map_add' := fun _ _ ↦ by simp only [map_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ ↦ by simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add]
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have horth_η : ⟪(U₀ (Pξ x) : E), (U₁ (Qξ x) : E)⟫_ℂ = 0 :=
          ((U₁ (Qξ x)).property _ (U₀ (Pξ x)).property).symm ▸ by simp
        have horth_ξ : ⟪Sξ.starProjection x, x - Sξ.starProjection x⟫_ℂ = 0 :=
          (Sξ.sub_starProjection_mem_orthogonal x _ (Sξ.starProjection_apply_mem x)).symm ▸ by simp
        change ‖(U₀ (Pξ x) : E) + (U₁ (Qξ x) : E)‖ ^ 2 = ‖x‖ ^ 2; simp only [sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_η,
          show ‖(U₀ (Pξ x) : E)‖ = ‖Pξ x‖ from U₀.norm_map _,
          show ‖(U₁ (Qξ x) : E)‖ = ‖Qξ x‖ from U₁.norm_map _]
        conv_rhs => rw [show x = Sξ.starProjection x + (x - Sξ.starProjection x) by abel]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_ξ]; rfl }
  let U : E ≃ₗᵢ[ℂ] E :=
    LinearIsometryEquiv.ofSurjective U_isom (LinearMap.surjective_of_injective U_isom.injective)
  obtain ⟨V, hV⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective U
  refine ⟨V, fun a ↦ ?_⟩
  have hξa : ξ a ∈ Sξ := Submodule.subset_span ⟨a, rfl⟩
  have hUξ : U (ξ a) = η a := by
    have hP : Sξ.starProjection (ξ a) = ξ a := Submodule.starProjection_eq_self_iff.mpr hξa
    have hQ : Qξ (ξ a) = 0 := Subtype.ext (by simp [Qξ, hP])
    have hP' : Pξ (ξ a) = ⟨ξ a, hξa⟩ := Subtype.ext (by simpa [Pξ] using hP)
    change (U₀ (Pξ (ξ a)) : E) + (U₁ (Qξ (ξ a)) : E) = η a
    rw [hQ, map_zero, Submodule.coe_zero, add_zero, hP']
    have hc := hfg_eq (c₁ := (hmem_Sξ (ξ a) hξa).choose) (c₂ := Pi.single a 1) (by
      rw [hch ⟨ξ a, hξa⟩]; simp [f, mkLin, Pi.single_apply])
    exact hc.trans (by simp [g, mkLin, Pi.single_apply])
  have hVξ : V.val *ᵥ (ξ a).ofLp = (η a).ofLp := by
    simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
      congrArg WithLp.ofLp ((congrArg (· (ξ a)) hV).trans hUξ)
  exact ⟨by simpa [ι, Matrix.mulVec, dotProduct, Fintype.sum_option, ξ, η] using congrFun hVξ none,
    fun q ↦ by
      simpa [ι, Matrix.mulVec, dotProduct, Fintype.sum_option, ξ, η] using congrFun hVξ (some q)⟩

private lemma norm_toLp_two_le {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] (f : κ → H) :
    ‖WithLp.toLp 2 f‖ ≤ ∑ o : κ, ‖f o‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    PiLp.norm_sq_eq_of_L2]
  have hsum : ∀ s : Finset κ, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      linarith [mul_nonneg (mul_nonneg zero_le_two (norm_nonneg (f a)))
        (Finset.sum_nonneg (s := s) fun i _ ↦ norm_nonneg (f i))]
  simpa [PiLp.norm_sq_eq_of_L2] using hsum Finset.univ

private def matBlockCLM {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    PiLp 2 (fun _ : κ ↦ H) →L[ℂ] PiLp 2 (fun _ : κ ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun o ↦ ∑ o', M o o' • x o'
      map_add' := fun _ _ ↦ by ext o; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext o; simp [smul_smul, Finset.smul_sum, mul_comm] }
    (∑ o : κ, ∑ o' : κ, ‖M o o'‖) fun x ↦ (norm_toLp_two_le _).trans <| by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun o _ ↦ (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun o' _ ↦ ?_
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x o') (norm_nonneg _)

private lemma matBlockCLM_unitary_norm_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix κ κ ℂ} (hV : V ∈ unitaryGroup κ ℂ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u : PiLp 2 (fun _ : κ ↦ H)) :
    ‖matBlockCLM V H u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hre : ∀ v : H, ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := fun v ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [hre, ← re_sum]; congr 1
  calc ∑ o : κ, ⟪∑ o' : κ, V o o' • u o', ∑ o'' : κ, V o o'' • u o''⟫_ℂ
      = ∑ o : κ, ∑ o' : κ, ∑ o'' : κ,
          (starRingEnd ℂ) (V o o') * (V o o'' * ⟪u o', u o''⟫_ℂ) :=
        Finset.sum_congr rfl fun o _ ↦ by
          simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    _ = ∑ o' : κ, ∑ o'' : κ, (Vᴴ * V) o' o'' * ⟪u o', u o''⟫_ℂ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun o' _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o'' _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun o _ ↦ by simp [Matrix.conjTranspose_apply, mul_assoc]
    _ = ∑ o' : κ, ⟪u o', u o'⟫_ℂ := by simp [hVV, Matrix.one_apply]

private def colligationA {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : H →L[ℂ] H :=
  V.val none none • (1 : H →L[ℂ] H)

private def colligationB {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    PiLp 2 (fun _ : Fin m × Fin n ↦ H) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ p, V.val none (some p) • x p
      map_add' := fun _ _ ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum, mul_comm] }
    (∑ p : Fin m × Fin n, ‖V.val none (some p)‖) fun x ↦ (norm_sum_le _ _).trans <| by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x p) (norm_nonneg _)

private def colligationC {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℂ] PiLp 2 (fun _ : Fin m × Fin n ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ WithLp.toLp 2 fun p ↦ V.val (some p) none • h
      map_add' := fun _ _ ↦ by ext p; simp [smul_add]
      map_smul' := fun _ _ ↦ by ext p; simp [smul_smul, mul_comm] }
    (∑ p : Fin m × Fin n, ‖V.val (some p) none‖) fun h ↦ (norm_toLp_two_le _).trans <| by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p _ ↦ by rw [norm_smul]

private def colligationD {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    PiLp 2 (fun _ : Fin m × Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m × Fin n ↦ H) :=
  matBlockCLM (Matrix.of fun p q ↦ V.val (some p) (some q)) H

private def colligationZ {m n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Fin m → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin m × Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m × Fin n ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ X p.1 (x p)
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp }
    (∑ p : Fin m × Fin n, ‖X p.1‖) fun x ↦ (norm_toLp_two_le _).trans <| by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ ↦
        ((X p.1).le_opNorm (x p)).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x p)
          (norm_nonneg _))

private lemma colligation_norm_sq {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h : H) (x : PiLp 2 (fun _ : Fin m × Fin n ↦ H)) :
    ‖colligationA V H h + colligationB V H x‖ ^ 2 +
        ‖colligationC V H h + colligationD V H x‖ ^ 2 = ‖h‖ ^ 2 + ‖x‖ ^ 2 := by
  let u : PiLp 2 (fun _ : Option (Fin m × Fin n) ↦ H) := WithLp.toLp 2 fun o ↦ Option.elim o h x
  have hu : ‖u‖ ^ 2 = ‖h‖ ^ 2 + ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, PiLp.norm_sq_eq_of_L2]; rfl
  have hVu : ‖matBlockCLM V.val H u‖ ^ 2 =
      ‖colligationA V H h + colligationB V H x‖ ^ 2 +
        ‖colligationC V H h + colligationD V H x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, PiLp.norm_sq_eq_of_L2]; congr 1
    · exact congrArg (‖·‖ ^ 2) (Fintype.sum_option _)
    · exact Finset.sum_congr rfl fun p _ ↦ congrArg (‖·‖ ^ 2) (Fintype.sum_option _)
  rw [← hVu, ← hu]; exact matBlockCLM_unitary_norm_sq V.property u

private lemma norm_colligationB_le_one {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : ‖colligationB V H‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have h := colligation_norm_sq V (0 : H) x; simp only [map_zero, zero_add, norm_zero] at h
      linarith [sq_nonneg ‖colligationD V H x‖]

private lemma norm_colligationC_le_one {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : ‖colligationC V H‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun h ↦ by
    rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have hid := colligation_norm_sq V h (0 : PiLp 2 (fun _ : Fin m × Fin n ↦ H))
      simp only [map_zero, add_zero, norm_zero] at hid
      linarith [sq_nonneg ‖colligationA V H h‖]

private lemma norm_colligationD_le_one {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : ‖colligationD V H‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have h := colligation_norm_sq V (0 : H) x; simp only [map_zero, zero_add, norm_zero] at h
      linarith [sq_nonneg ‖colligationB V H x‖]

private lemma norm_colligationZ_le_of_forall {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : Fin m → (H →L[ℂ] H)}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hX : ∀ j, ‖X j‖ ≤ ρ) : ‖colligationZ (n := n) X‖ ≤ ρ := by
  refine opNorm_le_bound _ hρ fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _)), PiLp.norm_sq_eq_of_L2,
    mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_; rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_opNorm (X p.1) (x p)).trans (mul_le_mul_of_nonneg_right (hX p.1) (norm_nonneg _))) 2

private lemma norm_colligationDZ_le {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : Fin m → (H →L[ℂ] H)}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hX : ∀ j, ‖X j‖ ≤ ρ) :
    ‖colligationD V H ∘L colligationZ (n := n) X‖ ≤ ρ :=
  (opNorm_comp_le _ _).trans <| (mul_le_mul (norm_colligationD_le_one V H)
    (norm_colligationZ_le_of_forall hρ hX) (norm_nonneg _) zero_le_one).trans_eq (one_mul ρ)

private lemma exists_sup_norm_lt_one {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {X : Fin m → (H →L[ℂ] H)} (hX : ∀ j, ‖X j‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ j, ‖X j‖ ≤ ρ := by
  by_cases hm : 0 < m
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ⟨Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j‖,
      (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖X j‖) (Finset.mem_univ ⟨0, hm⟩)),
      (Finset.sup'_lt_iff _).mpr fun j _ ↦ hX j,
      fun j ↦ Finset.le_sup' (fun j ↦ ‖X j‖) (Finset.mem_univ j)⟩
  · exact ⟨0, le_rfl, zero_lt_one, fun j ↦ absurd j.isLt (by omega)⟩

private def transferOp {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Fin m → (H →L[ℂ] H)) : H →L[ℂ] H :=
  colligationA V H + colligationB V H ∘L colligationZ (n := n) X ∘L
    Ring.inverse (1 - colligationD V H ∘L colligationZ (n := n) X) ∘L colligationC V H

private lemma norm_transferOp_le_one {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Fin m → (H →L[ℂ] H)} (hX : ∀ j, ‖X j‖ < 1) : ‖transferOp V X‖ ≤ 1 := by
  obtain ⟨ρ, hρ0, hρ1, hXρ⟩ := exists_sup_norm_lt_one hX
  have hDZ : ‖colligationD V H ∘L colligationZ (n := n) X‖ < 1 :=
    (norm_colligationDZ_le V hρ0 hXρ).trans_lt hρ1
  let R := Ring.inverse (1 - colligationD V H ∘L colligationZ (n := n) X)
  have hR_mul : (1 - colligationD V H ∘L colligationZ (n := n) X) ∘L R = 1 := by
    change (1 - colligationD V H ∘L colligationZ (n := n) X) * R = 1
    rw [show R = ↑(Units.oneSub _ hDZ)⁻¹ from NormedRing.inverse_one_sub _ hDZ]
    exact (Units.oneSub _ hDZ).mul_inv
  refine opNorm_le_bound _ zero_le_one fun h ↦ ?_; rw [one_mul]
  let h' := R (colligationC V H h); let x := colligationZ (n := n) X h'
  have hh' : h' = colligationC V H h + colligationD V H x :=
    eq_add_of_sub_eq (congrArg (· (colligationC V H h)) hR_mul)
  have hid := colligation_norm_sq V h x
  rw [show colligationA V H h + colligationB V H x = transferOp V X h from rfl, ← hh'] at hid
  have hx_le : ‖x‖ ^ 2 ≤ ‖h'‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((le_opNorm _ h').trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_colligationZ_le_of_forall hρ0 hXρ).trans hρ1.le))) 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma transferOp_hasSum {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Fin m → (H →L[ℂ] H)} (hX : ∀ j, ‖X j‖ < 1) :
    HasSum (fun k : ℕ ↦ colligationB V H ∘L colligationZ (n := n) X ∘L
        (((colligationD V H ∘L colligationZ (n := n) X) ^ k) ∘L colligationC V H))
      (transferOp V X - colligationA V H) := by
  obtain ⟨ρ, hρ0, hρ1, hXρ⟩ := exists_sup_norm_lt_one hX
  have ht := (norm_colligationDZ_le V hρ0 hXρ).trans_lt hρ1
  set t := colligationD V H ∘L colligationZ (n := n) X
  have hs : Summable (fun k : ℕ ↦ t ^ k) := summable_geometric_of_norm_lt_one ht
  have hmul : (1 - t) * (∑' k : ℕ, t ^ k) = 1 := by
    rw [sub_mul, one_mul, ← hs.tsum_mul_left, hs.tsum_eq_zero_add, pow_zero]
    simp_rw [← pow_succ']; abel
  have hinv : Ring.inverse (1 - t) = ∑' k : ℕ, t ^ k := by
    have hu : IsUnit (1 - t) := (Units.oneSub t ht).isUnit
    have h := congrArg (Ring.inverse (1 - t) * ·) hmul
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul] at h; exact h.symm
  let P := PiLp 2 (fun _ : Fin m × Fin n ↦ H)
  let L : (P →L[ℂ] P) →L[ℂ] (H →L[ℂ] H) :=
    ((ContinuousLinearMap.compL ℂ H P H).flip (colligationC V H)).comp
      (ContinuousLinearMap.compL ℂ P P H (colligationB V H ∘L colligationZ (n := n) X))
  convert L.hasSum (hinv ▸ hs.hasSum) using 1
  · ext k; simp [L, t, ContinuousLinearMap.comp_assoc]
  · simp [L, t, transferOp, ContinuousLinearMap.comp_assoc]

private def transferFun {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (w : Fin m → ℂ) : ℂ :=
  transferOp V (H := ℂ) (fun j ↦ w j • (1 : ℂ →L[ℂ] ℂ)) 1

private lemma transferFun_norm_le_one {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {w : Fin m → ℂ} (hw : w ∈ polydisc m) : ‖transferFun V w‖ ≤ 1 :=
  ((transferOp V (H := ℂ) (fun j ↦ w j • 1)).le_opNorm 1).trans (by
    simpa using norm_transferOp_le_one V fun j ↦ by rw [norm_smul, norm_one, mul_one]; exact hw j)

private lemma transferFun_interp {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {w₀ : Fin m → Fin n → ℂ} (hw₀ : ∀ j a, ‖w₀ j a‖ < 1) {v : Fin n → ℂ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ a : Fin n,
      (V.val none none +
          ∑ p : Fin m × Fin n, V.val none (some p) * (w₀ p.1 a * B p.1 p.2 a) = v a) ∧
        ∀ q : Fin m × Fin n,
          V.val (some q) none +
            ∑ p : Fin m × Fin n, V.val (some q) (some p) * (w₀ p.1 a * B p.1 p.2 a) =
              B q.1 q.2 a)
    (a : Fin n) : transferFun V (fun j ↦ w₀ j a) = v a := by
  let X : Fin m → (ℂ →L[ℂ] ℂ) := fun j ↦ w₀ j a • (1 : ℂ →L[ℂ] ℂ)
  obtain ⟨ρ, hρ0, hρ1, hXρ⟩ := exists_sup_norm_lt_one (X := X) fun j ↦ by
    rw [norm_smul, norm_one, mul_one]; exact hw₀ j a
  have hDZ : ‖colligationD V ℂ ∘L colligationZ (n := n) X‖ < 1 :=
    (norm_colligationDZ_le V hρ0 hXρ).trans_lt hρ1
  let y : PiLp 2 (fun _ : Fin m × Fin n ↦ ℂ) := WithLp.toLp 2 fun p ↦ B p.1 p.2 a
  have h_bot : (1 - colligationD V ℂ ∘L colligationZ (n := n) X) y = colligationC V ℂ 1 := by
    ext q; have hq := (hV a).2 q
    change y q - ∑ p : Fin m × Fin n, V.val (some q) (some p) * (w₀ p.1 a * y p) =
      V.val (some q) none * 1
    dsimp [y]; linear_combination -hq
  have hy_eq : y =
      Ring.inverse (1 - colligationD V ℂ ∘L colligationZ (n := n) X) (colligationC V ℂ 1) := by
    have h2 := congrArg (· y) (Ring.inverse_mul_cancel _ (Units.oneSub _ hDZ).isUnit)
    change Ring.inverse (1 - colligationD V ℂ ∘L colligationZ (n := n) X)
      ((1 - colligationD V ℂ ∘L colligationZ (n := n) X) y) = y at h2
    rw [h_bot] at h2; exact h2.symm
  change (colligationA V ℂ + colligationB V ℂ ∘L colligationZ (n := n) X ∘L
    Ring.inverse (1 - colligationD V ℂ ∘L colligationZ (n := n) X) ∘L colligationC V ℂ) 1 = v a
  simp only [add_apply, ContinuousLinearMap.comp_apply]; rw [← hy_eq]
  simpa [colligationA, colligationB, colligationZ, X, y, mul_assoc] using (hV a).1

private lemma torusIntegrable_ker_smul {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) (α : Fin m → ℕ) {g : (Fin m → ℂ) → E}
    (hg : Continuous fun θ ↦ g (torusMap 0 R θ)) :
    TorusIntegrable (fun z : Fin m → ℂ ↦ (∏ j, z j ^ (α j + 1))⁻¹ • g z) 0 R := by
  refine Continuous.integrableOn_Icc ?_
  have hne : ∀ θ j, torusMap 0 R θ j ≠ 0 := fun θ j hz ↦ by
    have h := TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hR j).le
    simp [hz] at h; exact (hR j).ne' h.symm
  exact (Continuous.inv₀ (continuous_finsetProd _ fun j _ ↦
    ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 R)).pow _) fun θ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hne θ j)).smul hg

private lemma torusIntegrable_sum {m : ℕ} {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (g : ι → (Fin m → ℂ) → E) {c : Fin m → ℂ} {R : Fin m → ℝ}
    (hg : ∀ i ∈ s, TorusIntegrable (g i) c R) :
    TorusIntegrable (fun z ↦ ∑ i ∈ s, g i z) c R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TorusIntegrable]
  | @insert a s ha ih =>
    convert (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) using 1
    ext z; simp [Finset.sum_insert ha]

private lemma torusIntegral_sum {m : ℕ} {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (g : ι → (Fin m → ℂ) → E) {c : Fin m → ℂ} {R : Fin m → ℝ}
    (hg : ∀ i ∈ s, TorusIntegrable (g i) c R) :
    (∯ z in T(c, R), ∑ i ∈ s, g i z) = ∑ i ∈ s, ∯ z in T(c, R), g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusIntegral]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (torusIntegral_add (hg a (Finset.mem_insert_self a s)) (torusIntegrable_sum s g
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))).trans (congrArg _ (ih fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi)))

private lemma torusIntegral_smul_right {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : (Fin m → ℂ) → ℂ} {c : Fin m → ℂ} {R : Fin m → ℝ}
    (hf : TorusIntegrable f c R) (v : E) :
    (∯ z in T(c, R), f z • v) = (∯ z in T(c, R), f z) • v := by
  let L : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have hint := L.integral_comp_comm hf.function_integrable
  simp only [torusIntegral, L, smulRight_apply, one_apply_eq_self, smul_eq_mul, smul_smul]
    at hint ⊢
  exact hint

private lemma torusIntegral_prod_pow_mul_inv {m : ℕ} {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (α β : Fin m → ℕ) :
    (2 * Real.pi * I : ℂ)⁻¹ ^ m •
        (∯ z in T(0, R), (∏ j, z j ^ (α j + 1))⁻¹ * (∏ j, z j ^ β j)) =
      if β = α then 1 else 0 := by
  induction m with
  | zero => simp [Subsingleton.elim β α, torusIntegral_dim0]
  | succ m ih =>
    have h_int : TorusIntegrable
        (fun z : Fin (m + 1) → ℂ ↦ (∏ j, z j ^ (α j + 1))⁻¹ * (∏ j, z j ^ β j)) 0 R :=
      torusIntegrable_ker_smul hR α (continuous_finsetProd _ fun j _ ↦
        ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 R)).pow _)
    rw [torusIntegral_succ h_int]
    have hinner : ∀ x ∈ sphere ((0 : Fin (m + 1) → ℂ) 0) (R 0),
        (∯ y in T((0 : Fin (m + 1) → ℂ) ∘ Fin.succ, R ∘ Fin.succ),
          (∏ j, (Fin.cons x y : Fin (m + 1) → ℂ) j ^ (α j + 1))⁻¹ *
            (∏ j, (Fin.cons x y : Fin (m + 1) → ℂ) j ^ β j)) =
          ((x ^ (α 0 + 1))⁻¹ * x ^ β 0) *
            (∯ y in T(0, R ∘ Fin.succ),
              (∏ j, y j ^ (Fin.tail α j + 1))⁻¹ * (∏ j, y j ^ Fin.tail β j)) := fun x _ ↦ by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_inv]
      have heq : (fun y : Fin m → ℂ ↦ ((x ^ (α 0 + 1))⁻¹ * (∏ i, y i ^ (α i.succ + 1))⁻¹) *
            (x ^ β 0 * ∏ i, y i ^ β i.succ)) = fun y : Fin m → ℂ ↦
          ((x ^ (α 0 + 1))⁻¹ * x ^ β 0) •
            ((∏ j, y j ^ (Fin.tail α j + 1))⁻¹ * (∏ j, y j ^ Fin.tail β j)) := by
        ext y; simp [Fin.tail]; ring
      rw [show (0 : Fin (m + 1) → ℂ) ∘ Fin.succ = 0 from rfl, heq, torusIntegral_smul]; rfl
    rw [circleIntegral.integral_congr (hR 0).le hinner]
    change (2 * Real.pi * I : ℂ)⁻¹ ^ (m + 1) •
        (∮ x in C((0 : ℂ), R 0), ((x ^ (α 0 + 1))⁻¹ * x ^ β 0) •
          (∯ y in T(0, R ∘ Fin.succ),
            (∏ j, y j ^ (Fin.tail α j + 1))⁻¹ * (∏ j, y j ^ Fin.tail β j))) =
      if β = α then 1 else 0
    rw [circleIntegral.integral_smul_const, smul_eq_mul]
    have hcircle : (∮ x in C(0, R 0), (x ^ (α 0 + 1))⁻¹ * x ^ β 0) =
        if β 0 = α 0 then 2 * Real.pi * I else 0 := by
      have hcongr : EqOn (fun x : ℂ ↦ (x ^ (α 0 + 1))⁻¹ * x ^ β 0)
          (fun x : ℂ ↦ (x - 0) ^ ((β 0 : ℤ) - (α 0 : ℤ) - 1)) (sphere 0 (R 0)) := fun x hx ↦ by
        have hx0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx) ▸ (hR 0).ne')
        dsimp only; rw [sub_zero, ← zpow_natCast x (α 0 + 1), ← zpow_natCast x (β 0),
          ← _root_.zpow_neg, ← zpow_add₀ hx0]; congr 1; omega
      rw [circleIntegral.integral_congr (hR 0).le hcongr]
      by_cases h0 : β 0 = α 0
      · simp only [h0, ↓reduceIte, show (α 0 : ℤ) - (α 0 : ℤ) - 1 = -1 by omega]
        simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (hR 0).ne'
      · simp only [h0, ↓reduceIte]
        exact circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 (R 0)
    rw [hcircle, smul_eq_mul, pow_succ]
    calc ((2 * Real.pi * I : ℂ)⁻¹ ^ m * (2 * Real.pi * I : ℂ)⁻¹) *
          ((if β 0 = α 0 then (2 * Real.pi * I : ℂ) else 0) * ∯ y in T(0, R ∘ Fin.succ),
            (∏ j, y j ^ (Fin.tail α j + 1))⁻¹ * (∏ j, y j ^ Fin.tail β j))
        = ((2 * Real.pi * I : ℂ)⁻¹ * (if β 0 = α 0 then (2 * Real.pi * I : ℂ) else 0)) *
            ((2 * Real.pi * I : ℂ)⁻¹ ^ m • ∯ y in T(0, R ∘ Fin.succ),
              (∏ j, y j ^ (Fin.tail α j + 1))⁻¹ * (∏ j, y j ^ Fin.tail β j)) := by
          simp only [smul_eq_mul]; ring
      _ = if β = α then 1 else 0 := by
          rw [ih (R := R ∘ Fin.succ) (fun j ↦ hR j.succ) (Fin.tail α) (Fin.tail β)]
          have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
          have hiff : β = α ↔ β 0 = α 0 ∧ Fin.tail β = Fin.tail α :=
            ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg Fin.tail h⟩,
             fun ⟨h0, ht⟩ ↦ by ext i; exact Fin.cases h0 (fun j ↦ congrFun ht j) i⟩
          by_cases h0 : β 0 = α 0 <;> by_cases ht : Fin.tail β = Fin.tail α
          · simp only [hiff, h0, ht, and_self, ↓reduceIte, mul_one, inv_mul_cancel₀ h2pi]
          all_goals simp [hiff, h0, ht]

private def polyTransferOp {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) (K : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : Fin m → (H →L[ℂ] H)) :
    H →L[ℂ] H :=
  colligationA V H + ∑ k ∈ Finset.range K, colligationB V H ∘L colligationZ (n := n) X ∘L
    (((colligationD V H ∘L colligationZ (n := n) X) ^ k) ∘L colligationC V H)

private def midPathCoeff {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) :
    ∀ k : ℕ, (Fin m × Fin n) → (Fin k → Fin m × Fin n) → ℂ
  | 0, p, _ => V.val (some p) none
  | k + 1, p, s => V.val (some p) (some (s 0)) * midPathCoeff V k (s 0) (Fin.tail s)

private def rootPathCoeff {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {k : ℕ}
    (s : Fin (k + 1) → Fin m × Fin n) : ℂ :=
  V.val none (some (s 0)) * midPathCoeff V k (s 0) (Fin.tail s)

private def pathDeg {m n l : ℕ} (s : Fin l → Fin m × Fin n) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin l ↦ (s i).1 = j).card

private lemma sum_pathDeg {m n l : ℕ} (s : Fin l → Fin m × Fin n) :
    ∑ j : Fin m, pathDeg s j = l := by
  simp only [pathDeg, Finset.card_filter]; rw [Finset.sum_comm]; simp

private def finConsEquiv (α : Type*) (k : ℕ) : α × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun s := (s 0, Fin.tail s)
  left_inv p := Prod.ext rfl (by ext i; rfl)
  right_inv s := by ext i; cases i using Fin.cases <;> rfl

private lemma colligation_pow_apply {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Y : Fin m → (H →L[ℂ] H))
    (k : ℕ) (h : H) (p : Fin m × Fin n) :
    ((colligationD V H ∘L colligationZ (n := n) Y) ^ k) (colligationC V H h) p =
      ∑ s : Fin k → Fin m × Fin n,
        midPathCoeff V k p s • (List.ofFn fun i : Fin k ↦ Y (s i).1).prod h := by
  induction k generalizing p with
  | zero => simp [colligationC, midPathCoeff]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hD : ∀ (x : PiLp 2 (fun _ : Fin m × Fin n ↦ H)) (q : Fin m × Fin n),
        ((colligationD V H ∘L colligationZ (n := n) Y) x) q =
          ∑ r : Fin m × Fin n, V.val (some q) (some r) • Y r.1 (x r) := fun _ _ ↦ rfl
    rw [hD]; simp_rw [ih, map_sum, map_smul, Finset.smul_sum, smul_smul]
    have hsum := (finConsEquiv (Fin m × Fin n) k).sum_comp fun s : Fin (k + 1) → Fin m × Fin n ↦
      midPathCoeff V (k + 1) p s • (List.ofFn fun i : Fin (k + 1) ↦ Y (s i).1).prod h
    rw [Fintype.sum_prod_type] at hsum; rw [← hsum]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp [finConsEquiv, midPathCoeff, List.ofFn_succ, Fin.tail_cons]

private lemma polyTransferOp_comm_decomp {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) (K : ℕ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : Fin m → (H →L[ℂ] H)}
    (hX : ∀ i j, X i ∘L X j = X j ∘L X i) (z : Fin m → ℂ) :
    polyTransferOp V K (fun j ↦ z j • X j) =
      colligationA V H + ∑ k ∈ Finset.range K, ∑ s : Fin (k + 1) → Fin m × Fin n,
        (rootPathCoeff V s * ∏ j, z j ^ pathDeg s j) • opMonomial X (pathDeg s) := by
  dsimp only [polyTransferOp]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ext h
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
  have hB : ∀ x : PiLp 2 (fun _ : Fin m × Fin n ↦ H),
      colligationB V H (colligationZ (n := n) (fun j ↦ z j • X j) x) =
        ∑ p : Fin m × Fin n, V.val none (some p) • ((z p.1 • X p.1) (x p)) := fun _ ↦ rfl
  rw [hB]; simp_rw [colligation_pow_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hsum := (finConsEquiv (Fin m × Fin n) k).sum_comp fun s : Fin (k + 1) → Fin m × Fin n ↦
    (rootPathCoeff V s * ∏ j, z j ^ pathDeg s j) • opMonomial X (pathDeg s) h
  rw [Fintype.sum_prod_type] at hsum; rw [← hsum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hcomm : ∀ i j, Commute (z i • X i) (z j • X j) := fun i j ↦ by
    change (z i • X i) ∘L (z j • X j) = (z j • X j) ∘L (z i • X i)
    simp only [smul_comp, comp_smul, hX i j, smul_smul, mul_comm]
  have h1 : (z p.1 • X p.1) ((List.ofFn fun i : Fin k ↦ z (s i).1 • X (s i).1).prod h) =
      ((∏ j, z j ^ pathDeg (Fin.cons p s) j) • opMonomial X (pathDeg (Fin.cons p s))) h := by
    have h' : (z p.1 • X p.1) ((List.ofFn fun i : Fin k ↦ z (s i).1 • X (s i).1).prod h) =
        (List.ofFn fun i : Fin (k + 1) ↦
          (fun j ↦ z j • X j) ((Fin.cons p s : Fin (k + 1) → Fin m × Fin n) i).1).prod h := by
      simp [List.ofFn_succ]
    rw [h', listProd_comm_eq_opMonomial (fun j ↦ z j • X j) hcomm, opMonomial_smul]; rfl
  rw [h1, smul_apply, smul_smul]; rfl

private def colligationZCLM {m n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (X : Fin m → (H →L[ℂ] H)) :
    (Fin m → ℂ) →L[ℂ] (PiLp 2 (fun _ : Fin m × Fin n ↦ H) →L[ℂ]
      PiLp 2 (fun _ : Fin m × Fin n ↦ H)) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ colligationZ (n := n) (fun j ↦ z j • X j)
      map_add' := fun _ _ ↦ by ext x p; simp [colligationZ, add_smul]
      map_smul' := fun _ _ ↦ by ext x p; simp [colligationZ, smul_smul] }
    (∑ j : Fin m, ‖X j‖) fun z ↦ norm_colligationZ_le_of_forall
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg z)) fun j ↦ by
        rw [norm_smul]
        exact (mul_le_mul (norm_le_pi_norm z j)
          (Finset.single_le_sum (fun j' _ ↦ norm_nonneg (X j')) (Finset.mem_univ j))
          (norm_nonneg _) (norm_nonneg z)).trans_eq (mul_comm _ _)

private lemma polyTransferOp_differentiable {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) (K : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (X : Fin m → (H →L[ℂ] H)) :
    Differentiable ℂ (fun z : Fin m → ℂ ↦ polyTransferOp V K (fun j ↦ z j • X j)) := by
  have hZ := (colligationZCLM (n := n) X).differentiable
  refine (differentiable_const _).add (Differentiable.fun_sum fun k _ ↦ ?_)
  let P := PiLp 2 (fun _ : Fin m × Fin n ↦ H)
  have hDZ : Differentiable ℂ (fun z : Fin m → ℂ ↦
      (colligationD V H ∘L colligationZCLM (n := n) X z) ^ k) :=
    ((ContinuousLinearMap.compL ℂ P P P (colligationD V H)).differentiable.comp hZ).pow k
  exact ((ContinuousLinearMap.compL ℂ P P H (colligationB V H)).differentiable.comp hZ).clm_comp
    (((ContinuousLinearMap.compL ℂ H P P).flip (colligationC V H)).differentiable.comp hDZ)

private lemma polyTransferOp_tendstoUniformlyOn {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Fin m → (H →L[ℂ] H)} {ρ R₀ : ℝ}
    (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (hX : ∀ j, ‖X j‖ ≤ ρ) (hprod : R₀ * ρ < 1) :
    TendstoUniformlyOn (fun K z ↦ polyTransferOp V K (fun j ↦ z j • X j))
      (fun z ↦ transferOp V (fun j ↦ z j • X j)) atTop
      (Set.univ.pi fun _ : Fin m ↦ closedBall (0 : ℂ) R₀) := by
  let S := Set.univ.pi fun _ : Fin m ↦ closedBall (0 : ℂ) R₀
  have hX_bound : ∀ z ∈ S, ∀ j, ‖z j • X j‖ ≤ R₀ * ρ := fun z hz j ↦ by
    rw [norm_smul]
    exact mul_le_mul (by simpa [mem_closedBall, dist_zero_right] using hz j trivial)
      (hX j) (norm_nonneg _) hR₀
  have hDZ_bd : ∀ z ∈ S,
      ‖colligationD V H ∘L colligationZ (n := n) (fun j ↦ z j • X j)‖ ≤ R₀ * ρ :=
    fun z hz ↦ norm_colligationDZ_le V (mul_nonneg hR₀ hρ) (hX_bound z hz)
  have hsummable : Summable (fun k : ℕ ↦ (R₀ * ρ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (mul_nonneg hR₀ hρ) hprod).comp_injective Nat.succ_injective
  have h_unif := tendstoUniformlyOn_tsum_nat hsummable (s := S)
    (f := fun k z ↦ colligationB V H ∘L colligationZ (n := n) (fun j ↦ z j • X j) ∘L
      (((colligationD V H ∘L colligationZ (n := n) (fun j ↦ z j • X j)) ^ k) ∘L
        colligationC V H)) fun k z hz ↦ by
      simp only [pow_succ']
      exact (opNorm_comp_le _ _).trans <| (mul_le_mul (norm_colligationB_le_one V H)
        ((opNorm_comp_le _ _).trans <| mul_le_mul
          (norm_colligationZ_le_of_forall (mul_nonneg hR₀ hρ) (hX_bound z hz))
          ((opNorm_comp_le _ _).trans <| (mul_le_mul ((norm_opPow_le _ k).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hDZ_bd z hz) k))
            (norm_colligationC_le_one V H) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
          (norm_nonneg _) (by positivity))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
  intro ε hε; filter_upwards [h_unif ε hε] with K hK z hz
  have hts : transferOp V (fun j ↦ z j • X j) = colligationA V H +
      ∑' k : ℕ, colligationB V H ∘L colligationZ (n := n) (fun j ↦ z j • X j) ∘L
        (((colligationD V H ∘L colligationZ (n := n) (fun j ↦ z j • X j)) ^ k) ∘L
        colligationC V H) := by
    rw [(transferOp_hasSum V fun j ↦ (hX_bound z hz j).trans_lt hprod).tsum_eq, add_sub_cancel]
  simpa [polyTransferOp, hts, dist_eq_norm] using hK z hz

private def polyTransferCoeff {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (K : ℕ) (α : Fin m → ℕ) : ℂ :=
  (if α = 0 then V.val none none else 0) +
    ∑ k ∈ Finset.range K, ∑ s : Fin (k + 1) → Fin m × Fin n,
      if pathDeg s = α then rootPathCoeff V s else 0

private def transferCoeff {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (α : Fin m → ℕ) : ℂ :=
  polyTransferCoeff V (∑ j, α j) α

private lemma polyTransferCoeff_eq_transferCoeff {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) (α : Fin m → ℕ) {K : ℕ}
    (hK : ∑ j, α j ≤ K) : polyTransferCoeff V K α = transferCoeff V α := by
  rw [transferCoeff, polyTransferCoeff, polyTransferCoeff, ← Finset.sum_range_add_sum_Ico _ hK]
  have h0 : ∑ k ∈ Finset.Ico (∑ j, α j) K, ∑ s : Fin (k + 1) → Fin m × Fin n,
      (if pathDeg s = α then rootPathCoeff V s else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
      have hs : (∑ j, pathDeg s j) = ∑ j, α j := congrArg (Finset.univ.sum ·) heq
      rw [sum_pathDeg] at hs
      exact absurd hs (by have := (Finset.mem_Ico.mp hk).1; omega)
  rw [h0, add_zero]

private lemma torusIntegral_polyTransferOp_eq {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) (K : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Fin m → (H →L[ℂ] H)}
    (hX : ∀ i j, X i ∘L X j = X j ∘L X i) {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (α : Fin m → ℕ) :
    (2 * Real.pi * I : ℂ)⁻¹ ^ m • (∯ z in T(0, R), (∏ j, z j ^ (α j + 1))⁻¹ •
        polyTransferOp V K (fun j ↦ z j • X j)) =
      polyTransferCoeff V K α • opMonomial X α := by
  have hdecomp : (fun z : Fin m → ℂ ↦ (∏ j, z j ^ (α j + 1))⁻¹ •
        polyTransferOp V K (fun j ↦ z j • X j)) =
      fun z ↦ (∏ j, z j ^ (α j + 1))⁻¹ • ((∏ j, z j ^ (0 : Fin m → ℕ) j) •
          (V.val none none • (1 : H →L[ℂ] H))) +
        ∑ k ∈ Finset.range K, ∑ s : Fin (k + 1) → Fin m × Fin n,
          (∏ j, z j ^ (α j + 1))⁻¹ • ((∏ j, z j ^ pathDeg s j) •
            (rootPathCoeff V s • opMonomial X (pathDeg s))) := by
    funext z; rw [polyTransferOp_comm_decomp V K hX z]
    simp only [colligationA, smul_add, Finset.smul_sum, smul_smul, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, one_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; ring
  have hint_term : ∀ (β : Fin m → ℕ) (A : H →L[ℂ] H), TorusIntegrable
      (fun z : Fin m → ℂ ↦ (∏ j, z j ^ (α j + 1))⁻¹ • ((∏ j, z j ^ β j) • A)) 0 R :=
    fun β A ↦ torusIntegrable_ker_smul hR α (((continuous_finsetProd _ fun j _ ↦
      ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 R)).pow _)).smul continuous_const)
  rw [hdecomp, torusIntegral_add (hint_term 0 _)
      (torusIntegrable_sum _ _ fun k _ ↦ torusIntegrable_sum _ _ fun s _ ↦
        hint_term (pathDeg s) _),
    torusIntegral_sum _ _ fun k _ ↦ torusIntegrable_sum _ _ fun s _ ↦ hint_term (pathDeg s) _,
    Finset.sum_congr rfl fun k _ ↦ torusIntegral_sum Finset.univ _ fun s _ ↦
      hint_term (pathDeg s) _, smul_add, Finset.smul_sum]
  simp_rw [Finset.smul_sum]
  have hcoeff_smul : ∀ (β : Fin m → ℕ) (c : ℂ) (A : H →L[ℂ] H),
      (2 * Real.pi * I : ℂ)⁻¹ ^ m • (∯ z in T(0, R),
        (∏ j, z j ^ (α j + 1))⁻¹ • ((∏ j, z j ^ β j) • (c • A))) =
      (if β = α then c else 0) • A := fun β c A ↦ by
    have hint_c : TorusIntegrable
        (fun z : Fin m → ℂ ↦ (∏ j, z j ^ (α j + 1))⁻¹ * ∏ j, z j ^ β j) 0 R :=
      torusIntegrable_ker_smul hR α (continuous_finsetProd _ fun j _ ↦
        ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 R)).pow _)
    have heq : (fun z : Fin m → ℂ ↦
        (∏ j, z j ^ (α j + 1))⁻¹ • ((∏ j, z j ^ β j) • (c • A))) =
        fun z ↦ ((∏ j, z j ^ (α j + 1))⁻¹ * ∏ j, z j ^ β j) • (c • A) := by
      ext z; simp only [smul_smul, mul_assoc]
    rw [heq, torusIntegral_smul_right hint_c (c • A), ← smul_assoc,
      torusIntegral_prod_pow_mul_inv hR α β]
    by_cases h : β = α <;> simp [h]
  rw [hcoeff_smul 0 (V.val none none) 1]
  have h0 : (if (0 : Fin m → ℕ) = α then V.val none none else 0) • (1 : H →L[ℂ] H) =
      (if α = 0 then V.val none none else 0) • opMonomial X α := by
    by_cases hα : α = 0 <;> simp [hα, eq_comm, opMonomial_zero_exp]
  rw [h0]; simp_rw [hcoeff_smul, polyTransferCoeff, add_smul, Finset.sum_smul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : pathDeg s = α <;> simp [hs]

private lemma continuousOn_transferOp {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Fin m → (H →L[ℂ] H)} {ρ R₀ : ℝ}
    (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (hX : ∀ j, ‖X j‖ ≤ ρ) (hprod : R₀ * ρ < 1) :
    ContinuousOn (fun z : Fin m → ℂ ↦ transferOp V (fun j ↦ z j • X j))
      (Set.univ.pi fun _ : Fin m ↦ closedBall (0 : ℂ) R₀) :=
  (polyTransferOp_tendstoUniformlyOn V hρ hR₀ hX hprod).continuousOn
    (Eventually.of_forall fun K ↦
      (polyTransferOp_differentiable V K X).continuous.continuousOn).frequently

private lemma torusIntegrable_transferOp {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Fin m → (H →L[ℂ] H)} {ρ R₀ : ℝ}
    (hρ : 0 ≤ ρ) (hR₀ : 0 < R₀) (hX : ∀ j, ‖X j‖ ≤ ρ) (hprod : R₀ * ρ < 1) (α : Fin m → ℕ) :
    TorusIntegrable (fun z : Fin m → ℂ ↦
      (∏ j, z j ^ (α j + 1))⁻¹ • transferOp V (fun j ↦ z j • X j)) 0 (fun _ ↦ R₀) :=
  torusIntegrable_ker_smul (fun _ ↦ hR₀) α
    ((continuousOn_transferOp V hρ hR₀.le hX hprod).comp_continuous
      (TauCeti.continuous_torusMap 0 (fun _ : Fin m ↦ R₀)) fun θ j _ ↦
      sphere_subset_closedBall (TauCeti.torusMap_mem_pi_sphere (fun _ ↦ hR₀.le) θ j trivial))

private lemma torusIntegral_polyTransferOp_tendsto {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Fin m → (H →L[ℂ] H)} {ρ R₀ : ℝ}
    (hρ : 0 ≤ ρ) (hR₀ : 0 < R₀) (hX : ∀ j, ‖X j‖ ≤ ρ) (hprod : R₀ * ρ < 1) (α : Fin m → ℕ) :
    Tendsto (fun K : ℕ ↦ (2 * Real.pi * I : ℂ)⁻¹ ^ m • ∯ z in T(0, fun _ : Fin m ↦ R₀),
        (∏ j, z j ^ (α j + 1))⁻¹ • polyTransferOp V K (fun j ↦ z j • X j)) atTop
      (𝓝 ((2 * Real.pi * I : ℂ)⁻¹ ^ m • ∯ z in T(0, fun _ : Fin m ↦ R₀),
        (∏ j, z j ^ (α j + 1))⁻¹ • transferOp V (fun j ↦ z j • X j))) := by
  have hunif := polyTransferOp_tendstoUniformlyOn V hρ hR₀.le hX hprod
  have h_int_f := torusIntegrable_transferOp V hρ hR₀ hX hprod α
  have h_int_K : ∀ K, TorusIntegrable (fun z : Fin m → ℂ ↦ (∏ j, z j ^ (α j + 1))⁻¹ •
      polyTransferOp V K (fun j ↦ z j • X j)) 0 (fun _ ↦ R₀) := fun K ↦
    torusIntegrable_ker_smul (fun _ ↦ hR₀) α
      ((polyTransferOp_differentiable V K X).continuous.comp (TauCeti.continuous_torusMap 0 _))
  refine Tendsto.const_smul ?_ _; rw [Metric.tendsto_nhds]; intro ε hε
  let Cvol : ℝ := ((2 * Real.pi) ^ m * R₀ ^ m) * (R₀ ^ (∑ j, (α j + 1)))⁻¹
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif
    (ε / (Cvol + 1)) (div_pos hε (by positivity)))
  refine eventually_atTop.mpr ⟨K₀, fun K hK ↦ ?_⟩
  rw [dist_eq_norm, ← torusIntegral_sub (h_int_K K) h_int_f]
  have hnorm := norm_torusIntegral_le_of_norm_le_const (c := 0) (R := fun _ : Fin m ↦ R₀)
    (f := fun z ↦ (∏ j, z j ^ (α j + 1))⁻¹ • polyTransferOp V K (fun j ↦ z j • X j) -
      (∏ j, z j ^ (α j + 1))⁻¹ • transferOp V (fun j ↦ z j • X j)) fun θ ↦ by
    rw [← smul_sub, norm_smul, norm_inv, norm_prod]
    have hn : ∀ j, ‖torusMap 0 (fun _ : Fin m ↦ R₀) θ j‖ = R₀ := fun j ↦ by
      simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) (R := fun _ : Fin m ↦ R₀)
        θ j hR₀.le
    simp_rw [norm_pow, hn, Finset.prod_pow_eq_pow_sum]
    have hbd := (hK₀ K hK (torusMap 0 (fun _ ↦ R₀) θ) fun j _ ↦ sphere_subset_closedBall
      (TauCeti.torusMap_mem_pi_sphere (fun _ ↦ hR₀.le) θ j trivial)).le
    rw [dist_eq_norm, norm_sub_rev] at hbd
    exact mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (pow_nonneg hR₀.le _))
  simp only [abs_of_pos hR₀, Finset.prod_const, Finset.card_fin] at hnorm
  calc ‖∯ z in T(0, fun _ ↦ R₀), _‖ ≤ Cvol * (ε / (Cvol + 1)) := by
        simpa [Cvol, mul_assoc] using hnorm
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

private lemma cauchyCoeff_transferOp_eq {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Fin m → (H →L[ℂ] H)}
    (hcomm : ∀ i j, X i ∘L X j = X j ∘L X i) {ρ R₀ : ℝ}
    (hρ : 0 ≤ ρ) (hR₀ : 0 < R₀) (hX : ∀ j, ‖X j‖ ≤ ρ) (hprod : R₀ * ρ < 1) (α : Fin m → ℕ) :
    (2 * Real.pi * I : ℂ)⁻¹ ^ m • (∯ z in T(0, fun _ : Fin m ↦ R₀),
        (∏ j, z j ^ (α j + 1))⁻¹ • transferOp V (fun j ↦ z j • X j)) =
      transferCoeff V α • opMonomial X α := by
  have ht1 := torusIntegral_polyTransferOp_tendsto V hρ hR₀ hX hprod α
  simp_rw [torusIntegral_polyTransferOp_eq V _ hcomm (fun _ ↦ hR₀) α] at ht1
  exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' <|
    eventually_atTop.mpr ⟨∑ j, α j, fun K hK ↦ by
      dsimp only; rw [polyTransferCoeff_eq_transferCoeff V α hK]⟩)

private lemma norm_transferCoeff_le_one {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    (α : Fin m → ℕ) : ‖transferCoeff V α‖ ≤ 1 := by
  have hbd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖transferCoeff V α‖ ≤ (r ^ (∑ j, α j))⁻¹ := by
    rintro r ⟨hr0, hr1⟩
    have hcoeff := congrArg (· (1 : ℂ)) (cauchyCoeff_transferOp_eq V (H := ℂ)
      (X := fun _ ↦ (1 : ℂ →L[ℂ] ℂ)) (fun _ _ ↦ rfl) zero_le_one hr0 (fun _ ↦ norm_one.le)
      (by simpa using hr1) α)
    have hker := torusIntegrable_transferOp V (H := ℂ) (X := fun _ ↦ (1 : ℂ →L[ℂ] ℂ))
      zero_le_one hr0 (fun _ ↦ norm_one.le) (by simpa using hr1) α
    have hint := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).integral_comp_comm hker.function_integrable
    have h_eq : transferCoeff V α = (2 * Real.pi * I : ℂ)⁻¹ ^ m •
        ∯ z in T(0, fun _ : Fin m ↦ r), (∏ j, z j ^ (α j + 1))⁻¹ * transferFun V z := by
      rw [show (transferCoeff V α • opMonomial (fun _ : Fin m ↦ (1 : ℂ →L[ℂ] ℂ)) α) (1 : ℂ) =
          transferCoeff V α by rw [opMonomial_const_one]; exact mul_one _] at hcoeff
      rw [← hcoeff, smul_apply]; congr 1
      simpa [torusIntegral, transferFun] using hint.symm
    rw [h_eq]
    simpa [sub_zero, smul_eq_mul, one_mul, Finset.prod_pow_eq_pow_sum] using
      TauCeti.norm_torusIntegral_cauchyCoeff_le (f := transferFun V) (c := 0)
        (R := fun _ : Fin m ↦ r) (M := 1) (fun _ ↦ hr0) (fun z hz ↦
          transferFun_norm_le_one V fun j ↦ by
            have hj := hz j trivial; rw [mem_sphere_iff_norm] at hj
            exact (by simpa using hj : ‖z j‖ = r).symm ▸ hr1) α
  have htend : Tendsto (fun r : ℝ ↦ (r ^ (∑ j, α j))⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := ((continuous_id.pow (∑ j, α j)).continuousAt.inv₀
      (by simp : (1 : ℝ) ^ (∑ j, α j) ≠ 0)).continuousWithinAt.tendsto (s := Set.Iio 1)
    change Tendsto (fun r : ℝ ↦ (r ^ (∑ j, α j))⁻¹) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 : ℝ) ^ (∑ j, α j))⁻¹) at h
    simpa only [one_pow, inv_one] using h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ hbd r hr)

private lemma transferOp_hasSum_cauchy {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Fin m → (H →L[ℂ] H)} (hX : ∀ j, ‖X j‖ < 1)
    (hcomm : ∀ i j, X i ∘L X j = X j ∘L X i) :
    HasSum (fun α : Fin m → ℕ ↦ transferCoeff V α • opMonomial X α) (transferOp V X) := by
  obtain ⟨ρ, hρ0, hρ1, hXρ⟩ := exists_sup_norm_lt_one hX
  let R₀ : ℝ := if ρ = 0 then 2 else (1 + ρ⁻¹) / 2
  have hR₀_gt : 1 < R₀ := by
    by_cases h0 : ρ = 0
    · simp [R₀, h0]
    · have := (one_lt_inv₀ (lt_of_le_of_ne hρ0 (Ne.symm h0))).mpr hρ1; simp [R₀, h0]; linarith
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀_gt
  have hprod : R₀ * ρ < 1 := by
    by_cases h0 : ρ = 0
    · simp [R₀, h0]
    · have hρ_pos := lt_of_le_of_ne hρ0 (Ne.symm h0)
      simp only [R₀, h0, ↓reduceIte]
      calc ((1 + ρ⁻¹) / 2) * ρ = (ρ + 1) / 2 := by field_simp
        _ < 1 := by linarith
  let S := Set.univ.pi fun _ : Fin m ↦ closedBall (0 : ℂ) R₀
  let f : (Fin m → ℂ) → (H →L[ℂ] H) := fun z ↦ transferOp V (fun j ↦ z j • X j)
  have hunif := polyTransferOp_tendstoUniformlyOn V hρ0 hR₀_pos.le hXρ hprod
  have hcont_f : ContinuousOn f S := continuousOn_transferOp V hρ0 hR₀_pos.le hXρ hprod
  have hdiff_f : ∀ z ∈ S, ∀ i : Fin m, z i ∈ ball (0 : ℂ) R₀ →
      DifferentiableAt ℂ (fun t ↦ f (Function.update z i t)) (z i) := fun z hz i hzi ↦ by
    have hupd_mem : ball (0 : ℂ) R₀ ⊆ Function.update z i ⁻¹' S := fun t ht j _ ↦ by
      by_cases hj : j = i
      · subst hj; simpa using ball_subset_closedBall ht
      · simp only [Function.update_of_ne hj]; exact hz j trivial
    have hdiff_K : ∀ K, DifferentiableOn ℂ (fun t ↦ polyTransferOp V K
        (fun j ↦ Function.update z i t j • X j)) (ball (0 : ℂ) R₀) := fun K ↦
      ((polyTransferOp_differentiable V K X).comp (differentiable_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, differentiable_const])).differentiableOn
    exact (((hunif.comp (Function.update z i)).mono hupd_mem).differentiableOn
      (Eventually.of_forall hdiff_K) isOpen_ball _ hzi).differentiableAt
      (isOpen_ball.mem_nhds hzi)
  have hsum := hcont_f.hasSum_torusIntegral_cauchyCoeff hdiff_f
    (w := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simpa using hR₀_gt)
  rw [show f ((fun _ ↦ (0 : ℂ)) + fun _ ↦ 1) = transferOp V X by simp [f]] at hsum
  refine hsum.congr_fun fun α ↦ ?_
  dsimp only [f]; rw [show (fun _ : Fin m ↦ (0 : ℂ)) = (0 : Fin m → ℂ) from rfl]
  simpa only [sub_zero, Finset.prod_const, one_pow, one_smul] using
    (cauchyCoeff_transferOp_eq V hcomm hρ0 hR₀_pos hXρ hprod α).symm

private lemma transferFun_hasSum_cauchy {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {w : Fin m → ℂ} (hw : w ∈ polydisc m) :
    HasSum (fun α : Fin m → ℕ ↦ transferCoeff V α * ∏ j, w j ^ α j) (transferFun V w) := by
  have hs := (ContinuousLinearMap.apply ℂ ℂ 1).hasSum (transferOp_hasSum_cauchy V
    (X := fun j ↦ w j • (1 : ℂ →L[ℂ] ℂ))
    (fun j ↦ by rw [norm_smul, norm_one, mul_one]; exact hw j)
    (fun i j ↦ by ext; simp [mul_comm]))
  refine hs.congr_fun fun α ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, opMonomial_smul, opMonomial_const_one,
    smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]

end ColligationAndTransfer

/-! ### Section 4: Polydisc Compactness, Main Theorems, and Concrete Witnesses -/

section MainTheorems

/-- The multivariate power series `∑' α, c α * ∏ j, w j ^ α j` on `ℂ^m`. -/
def polydiscSeries {m : ℕ} (c : (Fin m → ℕ) → ℂ) (w : Fin m → ℂ) : ℂ :=
  ∑' α : Fin m → ℕ, c α * ∏ j : Fin m, w j ^ α j

/-- Definitional formula for `OperatorDilation.polydiscSeries`. -/
theorem polydiscSeries_def {m : ℕ} (c : (Fin m → ℕ) → ℂ) (w : Fin m → ℂ) :
    polydiscSeries c w = ∑' α : Fin m → ℕ, c α * ∏ j : Fin m, w j ^ α j := rfl

@[simp]
theorem polydiscSeries_zero {m : ℕ} (w : Fin m → ℂ) :
    polydiscSeries (0 : (Fin m → ℕ) → ℂ) w = 0 := by
  simp [polydiscSeries_def]

private lemma summable_polydisc_majorant {m : ℕ} {r : Fin m → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) :
    Summable (fun α : Fin m → ℕ ↦ ∏ j : Fin m, r j ^ α j) :=
  (TauCeti.hasSum_prod_geometric_of_norm_lt_one (fun j ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hr0 j)] using hr1 j)).summable

private lemma norm_mul_prod_pow_le {m : ℕ} {c : ℂ} (hc : ‖c‖ ≤ 1)
    {w : Fin m → ℂ} {q : Fin m → ℝ} (hw : ∀ j, ‖w j‖ ≤ q j) (α : Fin m → ℕ) :
    ‖c * ∏ j : Fin m, w j ^ α j‖ ≤ ∏ j : Fin m, q j ^ α j := by
  rw [norm_mul, norm_prod]
  exact (mul_le_mul hc (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw j) _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma summable_polydiscSeries {m : ℕ} {c : (Fin m → ℕ) → ℂ}
    (hc : ∀ α, ‖c α‖ ≤ 1) {w : Fin m → ℂ} (hw : w ∈ polydisc m) :
    Summable (fun α : Fin m → ℕ ↦ c α * ∏ j : Fin m, w j ^ α j) :=
  .of_norm_bounded (summable_polydisc_majorant (fun _ ↦ norm_nonneg _) hw) fun α ↦
    norm_mul_prod_pow_le (hc α) (fun _ ↦ le_rfl) α

private lemma summable_opSeries {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {c : (Fin m → ℕ) → ℂ} (hc : ∀ α, ‖c α‖ ≤ 1)
    {X : Fin m → (H →L[ℂ] H)} (hX : ∀ j, ‖X j‖ < 1) :
    Summable (fun α : Fin m → ℕ ↦ c α • opMonomial X α) :=
  .of_norm_bounded (summable_polydisc_majorant (fun _ ↦ norm_nonneg _) hX) fun α ↦ by
    rw [norm_smul]
    exact (mul_le_mul (hc α) (norm_opMonomial_le X α) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)

private lemma differentiableOn_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendstoUniformlyOn_polydisc {m : ℕ} {β : Type*} {c : (Fin m → ℕ) → ℂ}
    (hc : ∀ α, ‖c α‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {s : Set β}
    {g : Fin m → β → ℂ} (hg : ∀ z ∈ s, ∀ j, ‖g j z‖ ≤ r) :
    TendstoUniformlyOn (fun (A : Finset (Fin m → ℕ)) z ↦ ∑ α ∈ A, c α * ∏ j, g j z ^ α j)
      (fun z ↦ polydiscSeries c (fun j ↦ g j z)) atTop s :=
  (tendstoUniformlyOn_tsum (summable_polydisc_majorant (fun _ ↦ hr0) (fun _ ↦ hr1))
    fun α z hz ↦ norm_mul_prod_pow_le (hc α) (hg z hz) α).congr_right fun _ _ ↦ rfl

/-- When `∀ α, ‖c α‖ ≤ 1`, `polydiscSeries c` is holomorphic on `polydisc m`. -/
theorem differentiableOn_polydiscSeries {m : ℕ} {c : (Fin m → ℕ) → ℂ}
    (hc : ∀ α, ‖c α‖ ≤ 1) : DifferentiableOn ℂ (polydiscSeries c) (polydisc m) := by
  intro w hw
  by_cases hm : m = 0
  · subst hm; exact (differentiableOn_const (c 0)).congr
      (fun z _ ↦ by simp [polydiscSeries, congrArg c (Subsingleton.elim _ 0)]) w hw
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let s : ℝ := Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun j ↦ ‖w j‖
  have hs1 : s < 1 := (Finset.sup'_lt_iff _).mpr fun j _ ↦ hw j
  have hs0 : 0 ≤ s := (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖w j‖) (Finset.mem_univ ⟨0, hm_pos⟩))
  let r : ℝ := (1 + s) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  let Ur : Set (Fin m → ℂ) := Set.univ.pi fun _ ↦ ball (0 : ℂ) r
  have hUr_open : IsOpen Ur := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ball
  have hw_Ur : w ∈ Ur := fun j _ ↦ by
    have hj := Finset.le_sup' (fun j ↦ ‖w j‖) (Finset.mem_univ j)
    simpa [mem_ball, dist_zero_right, r] using hj.trans_lt (by linarith)
  have hunif := tendstoUniformlyOn_polydisc hc hr0 (by dsimp [r]; linarith)
    (s := Ur) (g := fun j z ↦ z j) fun z hz j ↦ (mem_ball_zero_iff.mp (hz j trivial)).le
  exact (((hunif.differentiableOn (Eventually.of_forall fun A ↦
    DifferentiableOn.fun_sum fun α _ ↦ (differentiableOn_finset_prod Finset.univ fun j _ ↦
      (differentiable_apply j).differentiableOn.pow _).const_mul _) hUr_open)
    w hw_Ur).differentiableAt (hUr_open.mem_nhds hw_Ur)).differentiableWithinAt

private lemma holoCalc_opMonomial {U : Set ℂ} {m : ℕ} {f : Fin m → ℂ → ℂ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hf : ∀ j, DifferentiableOn ℂ (f j) U)
    (α : Fin m → ℕ) :
    holoCalc U (fun z ↦ ∏ j : Fin m, f j z ^ α j) T =
      opMonomial (fun j ↦ holoCalc U (f j) T) α := by
  induction m with
  | zero => simpa [opMonomial_zero] using holoCalc_one hU hTU
  | succ m ih =>
    have hprod : (fun z ↦ ∏ j : Fin (m + 1), f j z ^ α j) =
        fun z ↦ f 0 z ^ α 0 * ∏ j : Fin m, f j.succ z ^ α j.succ := by
      ext z; exact Fin.prod_univ_succ _
    have hpow0 : DifferentiableOn ℂ (fun z ↦ f 0 z ^ α 0) U := (hf 0).pow (α 0)
    have hprod_diff : DifferentiableOn ℂ (fun z ↦ ∏ j : Fin m, f j.succ z ^ α j.succ) U :=
      differentiableOn_finset_prod Finset.univ fun j _ ↦ (hf j.succ).pow (α j.succ)
    rw [hprod, opMonomial_succ, holoCalc_mul hU hTU hpow0 hprod_diff,
      holoCalc_fun_pow hU hTU (hf 0) (α 0), ih (fun j ↦ hf j.succ) (fun j ↦ α j.succ)]; rfl

private lemma holoCalc_polydisc_radial_bound {U : Set ℂ} {m : ℕ} (hU : IsOpen U) (hm : 0 < m)
    {γ : Fin m → ℂ → ℂ} (hγ : ∀ j, DifferentiableOn ℂ (γ j) U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (aglerPolyhedron U γ))
    {c : (Fin m → ℕ) → ℂ} (hc : ∀ α, ‖c α‖ ≤ 1)
    (h_ext : ∀ z ∈ aglerPolyhedron U γ, polydiscSeries c (fun j ↦ γ j z) = φ z)
    (h_op : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Fin m → (H →L[ℂ] H)), (∀ j, ‖X j‖ < 1) → (∀ i j, X i ∘L X j = X j ∘L X i) →
        ‖∑' α : Fin m → ℕ, c α • opMonomial X α‖ ≤ 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsAglerOperator U γ T) :
    ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ 1 := by
  let Ω := aglerPolyhedron U γ; have hΩ := isOpen_aglerPolyhedron hU hγ
  have hTU : spectrum ℂ T ⊆ U := hT.1.trans (aglerPolyhedron_subset U γ)
  have hγΩ : ∀ j, DifferentiableOn ℂ (γ j) Ω :=
    fun j ↦ (hγ j).mono (aglerPolyhedron_subset U γ)
  have hγ_eq : ∀ j, holoCalc Ω (γ j) T = holoCalc U (γ j) T := fun j ↦
    holoCalc_domain_indep hΩ hU hT.1 hTU (hγΩ j) (hγ j)
  have hγ_comm : ∀ i j, holoCalc U (γ i) T ∘L holoCalc U (γ j) T =
      holoCalc U (γ j) T ∘L holoCalc U (γ i) T := fun i j ↦
    holoCalc_comm hU hTU (hγ j) (holoCalc_comm hU hTU (hγ i) rfl).symm
  let Φ : ℝ → ℂ → ℂ := fun r z ↦ polydiscSeries c (fun j ↦ (r : ℂ) * γ j z)
  have hfr : ∀ r : ℝ, ∀ j, DifferentiableOn ℂ (fun z ↦ (r : ℂ) * γ j z) Ω :=
    fun r j ↦ (hγΩ j).const_mul (r : ℂ)
  have hdiff_A : ∀ (r : ℝ) (A : Finset (Fin m → ℕ)),
      DifferentiableOn ℂ (fun z ↦ ∑ α ∈ A, c α * ∏ j, ((r : ℂ) * γ j z) ^ α j) Ω :=
    fun r A ↦ DifferentiableOn.fun_sum fun α _ ↦
      (differentiableOn_finset_prod Finset.univ fun j _ ↦ (hfr r j).pow _).const_mul _
  have hunif_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1, TendstoUniformlyOn
      (fun (A : Finset (Fin m → ℕ)) z ↦ ∑ α ∈ A, c α * ∏ j, ((r : ℂ) * γ j z) ^ α j)
      (Φ r) atTop Ω := fun r ⟨hr0, hr1⟩ ↦
    tendstoUniformlyOn_polydisc hc hr0.le hr1 (s := Ω) (g := fun j z ↦ (r : ℂ) * γ j z)
      fun z hz j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact mul_le_of_le_one_right hr0.le (hz.2 j).le
  have hΦ_diff : ∀ r ∈ Set.Ioo (0 : ℝ) 1, DifferentiableOn ℂ (Φ r) Ω := fun r hr ↦
    (hunif_r r hr).differentiableOn (Eventually.of_forall (hdiff_A r)) hΩ
  have hΦ_norm : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖holoCalc Ω (Φ r) T‖ ≤ 1 := fun r ⟨hr0, hr1⟩ ↦ by
    let X : Fin m → (H →L[ℂ] H) := fun j ↦ (r : ℂ) • holoCalc Ω (γ j) T
    have hX_lt : ∀ j, ‖X j‖ < 1 := fun j ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hγ_eq j]
      exact (mul_le_of_le_one_right hr0.le (hT.2 j)).trans_lt hr1
    have hX_comm : ∀ i j, X i ∘L X j = X j ∘L X i := fun i j ↦ by
      simp only [X, hγ_eq, smul_comp, comp_smul, hγ_comm i j]
    have hconv := tendsto_holoCalc_of_tendstoUniformlyOn hΩ hT.1
      (Eventually.of_forall (hdiff_A r)) (hΦ_diff r ⟨hr0, hr1⟩)
      fun _ hK _ ↦ (hunif_r r ⟨hr0, hr1⟩).mono hK
    have heq_A : ∀ A : Finset (Fin m → ℕ),
        holoCalc Ω (fun z ↦ ∑ α ∈ A, c α * ∏ j, ((r : ℂ) * γ j z) ^ α j) T =
          ∑ α ∈ A, c α • opMonomial X α := fun A ↦ by
      classical
      induction A using Finset.induction_on with
      | empty => simpa using holoCalc_const 0 hΩ hT.1
      | @insert α A hα ih =>
        have h1 : DifferentiableOn ℂ (fun z ↦ c α * ∏ j, ((r : ℂ) * γ j z) ^ α j) Ω :=
          (differentiableOn_finset_prod Finset.univ fun j _ ↦ (hfr r j).pow _).const_mul _
        simp only [Finset.sum_insert hα]
        rw [holoCalc_add hΩ hT.1 h1 (hdiff_A r A), ih, holoCalc_smul,
          holoCalc_opMonomial hΩ hT.1 (hfr r) α]
        congr 2; exact congrArg (fun Y ↦ opMonomial Y α)
          (funext fun j ↦ holoCalc_smul Ω (r : ℂ) (γ j) T)
    rw [tendsto_nhds_unique (hconv.congr heq_A) (summable_opSeries hc hX_lt).hasSum]
    exact h_op X hX_lt hX_comm
  have htend_φ : Tendsto (fun r : ℝ ↦ holoCalc Ω (Φ r) T) (𝓝[<] (1 : ℝ))
      (𝓝 (holoCalc Ω φ T)) := by
    refine tendsto_holoCalc_of_tendstoUniformlyOn hΩ hT.1
      (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hΦ_diff) hφ fun K hKΩ hK ↦ ?_
    by_cases hKne : K.Nonempty
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hmax := fun j ↦ hK.exists_isMaxOn hKne ((hγΩ j).continuousOn.mono hKΩ).norm
      let qj : Fin m → ℝ := fun j ↦ ‖γ j (hmax j).choose‖
      let q : ℝ := Finset.univ.sup' Finset.univ_nonempty qj
      have hq0 : 0 ≤ q := (norm_nonneg _).trans (Finset.le_sup' qj (Finset.mem_univ ⟨0, hm⟩))
      have hq1 : q < 1 := (Finset.sup'_lt_iff _).mpr fun j _ ↦ (hKΩ (hmax j).choose_spec.1).2 j
      have hγ_le : ∀ z ∈ K, ∀ j, ‖γ j z‖ ≤ q := fun z hz j ↦
        ((hmax j).choose_spec.2 hz).trans (Finset.le_sup' qj (Finset.mem_univ j))
      have h2_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ α : Fin m → ℕ,
          ‖(r : ℂ) ^ (∑ j, α j) - 1‖ ≤ 2 := fun r ⟨hr0, hr1⟩ α ↦ (norm_sub_le _ _).trans <| by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_one]
        linarith [pow_le_one₀ hr0.le hr1.le (n := ∑ j, α j)]
      have hmaj := (summable_polydisc_majorant (m := m) (fun _ ↦ hq0) (fun _ ↦ hq1)).mul_left 2
      have herr_lim : Tendsto (fun r : ℝ ↦
          ∑' α : Fin m → ℕ, ‖(r : ℂ) ^ (∑ j, α j) - 1‖ * ∏ j, q ^ α j)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [tsum_zero] using tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
          (f := fun (r : ℝ) (α : Fin m → ℕ) ↦ ‖(r : ℂ) ^ (∑ j, α j) - 1‖ * ∏ j, q ^ α j) hmaj
          (fun α ↦ (((Complex.continuous_ofReal.tendsto (1 : ℝ)).pow (∑ j, α j)).sub
            tendsto_const_nhds).norm.mul tendsto_const_nhds |>.mono_left nhdsWithin_le_nhds)
          (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr α ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (h2_le r hr α)
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _))
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [herr_lim.eventually (gt_mem_nhds hε), Ioo_mem_nhdsLT zero_lt_one] with
        r hr_err hr_Ioo z hz
      rw [← h_ext z (hKΩ hz), dist_eq_norm, norm_sub_rev]
      have hz_poly : (fun j ↦ γ j z) ∈ polydisc m := (mem_aglerPolyhedron.mp (hKΩ hz)).2
      have hs1 := summable_polydiscSeries hc (w := fun j ↦ (r : ℂ) * γ j z) fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_Ioo.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr_Ioo.2.le).trans_lt (hz_poly j)
      have hs2 := summable_polydiscSeries hc hz_poly
      dsimp only [Φ]; rw [polydiscSeries_def, polydiscSeries_def, ← hs1.tsum_sub hs2]
      have hterm : ∀ α : Fin m → ℕ, ‖c α * ∏ j, ((r : ℂ) * γ j z) ^ α j -
            c α * ∏ j, γ j z ^ α j‖ ≤
          ‖(r : ℂ) ^ (∑ j, α j) - 1‖ * ∏ j : Fin m, q ^ α j := fun α ↦ by
        rw [show c α * ∏ j, ((r : ℂ) * γ j z) ^ α j - c α * ∏ j, γ j z ^ α j =
            c α * (((r : ℂ) ^ (∑ j, α j) - 1) * ∏ j, γ j z ^ α j) by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring,
          norm_mul, norm_mul, norm_prod]
        refine (mul_le_mul (hc α) (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hγ_le z hz j) _)
          (norm_nonneg _)) (by positivity) zero_le_one).trans_eq (one_mul _)
      exact ((norm_tsum_le_tsum_norm (hs1.sub hs2).norm).trans
        ((hs1.sub hs2).norm.tsum_le_tsum hterm (hmaj.of_nonneg_of_le (fun _ ↦ by positivity)
          fun α ↦ mul_le_mul_of_nonneg_right (h2_le r hr_Ioo α)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _)))).trans_lt hr_err
    · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty
  exact le_of_tendsto htend_φ.norm (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hΦ_norm)

/-- **One-variable (`d = 1`) Agler–McCarthy Theorem 1 (`[am2015]`):** if `U` is open, `0 < m`,
`γ : Fin m → ℂ → ℂ` is holomorphic on `U`, `φ` is holomorphic on `aglerPolyhedron U γ`, and
every generic finite-dimensional Agler operator has `‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ 1`,
then there exist `c : (Fin m → ℕ) → ℂ` with `‖c α‖ ≤ 1` whose `F w = polydiscSeries c w` gives:
(a) `‖F w‖ ≤ 1` on `polydisc m`;
(b) `F (fun j ↦ γ j z) = φ z` for all `z ∈ aglerPolyhedron U γ`;
(c) `‖∑' α, c α • opMonomial X α‖ ≤ 1` for every `H : Type u` and commuting strict
    contractions `X : Fin m → (H →L[ℂ] H)`;
(d) `‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ 1` for every `IsAglerOperator U γ T`. -/
theorem aglerMcCarthy_exists_polydisc_extension {U : Set ℂ} {m : ℕ} (hU : IsOpen U) (hm : 0 < m)
    {γ : Fin m → ℂ → ℂ} (hγ : ∀ j, DifferentiableOn ℂ (γ j) U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (aglerPolyhedron U γ))
    (hle : ∀ {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      IsGenericAglerOp U γ T → ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ 1) :
    ∃ c : (Fin m → ℕ) → ℂ, (∀ α, ‖c α‖ ≤ 1) ∧
      (∀ w ∈ polydisc m, ‖polydiscSeries c w‖ ≤ 1) ∧
      (∀ z ∈ aglerPolyhedron U γ, polydiscSeries c (fun j ↦ γ j z) = φ z) ∧
      (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (X : Fin m → (H →L[ℂ] H)), (∀ j, ‖X j‖ < 1) → (∀ i j, X i ∘L X j = X j ∘L X i) →
          ‖∑' α : Fin m → ℕ, c α • opMonomial X α‖ ≤ 1) ∧
      (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : H →L[ℂ] H), IsAglerOperator U γ T → ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ 1) := by
  let Ω := aglerPolyhedron U γ
  by_cases hne : Ω.Nonempty
  · have : Nonempty Ω := hne.to_subtype
    obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq Ω
    have h_approx : ∀ k : ℕ, ∃ c : (Fin m → ℕ) → ℂ, (∀ α, ‖c α‖ ≤ 1) ∧
        (∀ w ∈ polydisc m, ‖polydiscSeries c w‖ ≤ 1) ∧
        (∀ i ≤ k, polydiscSeries c (fun j ↦ γ j (seq i : ℂ)) = φ (seq i : ℂ)) ∧
        (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (X : Fin m → (H →L[ℂ] H)), (∀ j, ‖X j‖ < 1) → (∀ i j, X i ∘L X j = X j ∘L X i) →
            ‖∑' α : Fin m → ℕ, c α • opMonomial X α‖ ≤ 1) := fun k ↦ by
      classical
      let S : Finset ℂ := (Finset.range (k + 1)).image fun i ↦ (seq i : ℂ)
      let e := S.equivFin
      let z : Fin S.card ↪ ℂ := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hz : ∀ a, z a ∈ Ω := fun a ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm a).property
        change (e.symm a : ℂ) ∈ Ω; rw [← hi]; exact (seq i).property
      obtain ⟨Γ, hΓ_psd, hdecomp⟩ := exists_posSemidef_agler_decomposition hU hm hγ hφ z hz
        fun _ hT ↦ hle _ hT
      obtain ⟨V, hV⟩ := exists_unitary_colligation hΓ_psd hdecomp
      refine ⟨transferCoeff V, norm_transferCoeff_le_one V, fun w hw ↦ ?_, fun i hi ↦ ?_,
        fun X hX hcomm ↦ ?_⟩
      · rw [polydiscSeries_def, (transferFun_hasSum_cauchy V hw).tsum_eq]
        exact transferFun_norm_le_one V hw
      · let a := e ⟨(seq i : ℂ),
          Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩⟩
        rw [show (seq i : ℂ) = z a by simp [z, a], polydiscSeries_def,
          (transferFun_hasSum_cauchy V (hz a).2).tsum_eq]
        exact transferFun_interp V (B := fun j ↦ CFC.sqrt (Γ j))
          (v := fun b ↦ φ (z b)) (fun j b ↦ (hz b).2 j) hV a
      · rw [(transferOp_hasSum_cauchy V hX hcomm).tsum_eq]; exact norm_transferOp_le_one V hX
    choose ck hck_bd hck_poly hck_interp hck_op using h_approx
    obtain ⟨c, hc_mem, σ, hσ_mono, hσ_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin m → ℕ ↦ isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
        fun k α _ ↦ by simpa [mem_closedBall, dist_zero_right] using hck_bd k α
    have hc_bd : ∀ α, ‖c α‖ ≤ 1 := fun α ↦ by
      simpa [mem_closedBall, dist_zero_right] using hc_mem α trivial
    have hc_pt : ∀ α, Tendsto (fun k ↦ ck (σ k) α) atTop (𝓝 (c α)) := fun α ↦
      (continuous_apply α).continuousAt.tendsto.comp hσ_lim
    have hc_poly_lim : ∀ w ∈ polydisc m,
        Tendsto (fun k ↦ polydiscSeries (ck (σ k)) w) atTop (𝓝 (polydiscSeries c w)) :=
      fun w hw ↦ tendsto_tsum_of_dominated_convergence
        (summable_polydisc_majorant (fun _ ↦ norm_nonneg _) hw)
        (fun α ↦ (hc_pt α).mul tendsto_const_nhds)
        (Eventually.of_forall fun k α ↦ norm_mul_prod_pow_le (hck_bd (σ k) α) (fun _ ↦ le_rfl) α)
    have hc_ext : ∀ z ∈ Ω, polydiscSeries c (fun j ↦ γ j z) = φ z := fun z hz ↦
      congrFun (hseq.equalizer
        ((differentiableOn_polydiscSeries hc_bd).continuousOn.comp
          (continuousOn_pi.mpr fun j ↦ (hγ j).continuousOn.mono (aglerPolyhedron_subset U γ))
          fun _ hz ↦ hz.2).domRestrict
        hφ.continuousOn.domRestrict
        (funext fun i ↦ tendsto_nhds_unique (hc_poly_lim _ (seq i).property.2)
          (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i, fun k hk ↦
            (hck_interp (σ k) i (hk.trans (hσ_mono.id_le k))).symm⟩)))) ⟨z, hz⟩
    have hc_op : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (X : Fin m → (H →L[ℂ] H)), (∀ j, ‖X j‖ < 1) → (∀ i j, X i ∘L X j = X j ∘L X i) →
        ‖∑' α : Fin m → ℕ, c α • opMonomial X α‖ ≤ 1 := fun X hX hcomm ↦
      le_of_tendsto (tendsto_tsum_of_dominated_convergence
          (summable_polydisc_majorant (fun _ ↦ norm_nonneg _) hX)
          (fun α ↦ (hc_pt α).smul_const _) (Eventually.of_forall fun k α ↦ by
            rw [norm_smul]
            exact (mul_le_mul (hck_bd (σ k) α) (norm_opMonomial_le X α) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul _))).norm
        (Eventually.of_forall fun k ↦ hck_op (σ k) X hX hcomm)
    exact ⟨c, hc_bd, fun w hw ↦ le_of_tendsto (hc_poly_lim w hw).norm
        (Eventually.of_forall fun k ↦ hck_poly (σ k) w hw),
      hc_ext, @hc_op, fun T hT ↦ holoCalc_polydisc_radial_bound hU hm hγ hφ hc_bd hc_ext @hc_op hT⟩
  · refine ⟨0, fun _ ↦ by simp, fun _ _ ↦ by simp,
      fun z hz ↦ absurd ⟨z, hz⟩ hne, fun X _ _ ↦ by simp, fun {H} _ _ _ T hT ↦ ?_⟩
    have : Subsingleton H := by
      by_contra hns; obtain ⟨x, y, hxy⟩ := not_subsingleton_iff_nontrivial.mp hns
      have : Nontrivial (H →L[ℂ] H) :=
        ⟨⟨1, 0, fun h ↦ hxy <| sub_eq_zero.mp <| by simpa using congrArg (· (x - y)) h⟩⟩
      exact (spectrum.nonempty T).ne_empty
        (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hne ⟨z, hT.1 hz⟩)
    rw [Subsingleton.elim (holoCalc Ω φ T) 0, norm_zero]; exact zero_le_one

private lemma aglerGammaNorm_le_of_generic_pos {U : Set ℂ} {m : ℕ} (hU : IsOpen U) (hm : 0 < m)
    {γ : Fin m → ℂ → ℂ} (hγ : ∀ j, DifferentiableOn ℂ (γ j) U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (aglerPolyhedron U γ)) {K : ℝ} (hK : 0 < K)
    (hle : ∀ {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      IsGenericAglerOp U γ T → ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ K) :
    aglerGammaNorm.{u} U γ φ ≤ ENNReal.ofReal K := by
  rw [aglerGammaNorm_le_iff hK.le]; intro H _ _ _ T hT
  obtain ⟨_, _, _, _, _, h_bd⟩ := aglerMcCarthy_exists_polydisc_extension.{u} hU hm hγ
    (hφ.const_mul (K⁻¹ : ℂ)) fun T' hT' ↦ by
      rw [holoCalc_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le]
      exact (mul_le_mul_of_nonneg_left (hle T' hT') (inv_nonneg.mpr hK.le)).trans_eq
        (inv_mul_cancel₀ hK.ne')
  have hbd := h_bd T hT
  rw [holoCalc_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le,
    mul_comm] at hbd
  exact ((mul_inv_le_iff₀ hK).mp hbd).trans_eq (one_mul K)

/-- **Agler–McCarthy matrix-supremum corollary (`[am2015]` / Agler–Lykova–Young Corollary
`matrices`, `d = 1`):** for any `M ≥ 0`, if `‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ M` for
all finite-dimensional generic Agler operators `T`, then `‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ M`
for all Hilbert-space Agler operators `T : H →L[ℂ] H` (`H : Type u`). -/
theorem aglerGammaNorm_le_of_generic {U : Set ℂ} {m : ℕ} (hU : IsOpen U) (hm : 0 < m)
    {γ : Fin m → ℂ → ℂ} (hγ : ∀ j, DifferentiableOn ℂ (γ j) U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (aglerPolyhedron U γ))
    {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      IsGenericAglerOp U γ T → ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ M) :
    aglerGammaNorm.{u} U γ φ ≤ ENNReal.ofReal M := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · rw [aglerGammaNorm_le_iff le_rfl]; intro H _ _ _ T hT
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    exact (aglerGammaNorm_le_iff hε.le).mp (aglerGammaNorm_le_of_generic_pos hU hm hγ hφ hε
      fun T' hT' ↦ (hle T' hT').trans hε.le) T hT
  · exact aglerGammaNorm_le_of_generic_pos hU hm hγ hφ hMpos hle

/-- Equality of the Agler–$\Gamma$ norm and the generic matrix supremum norm for `d = 1`. -/
theorem aglerGammaNorm_eq_aglerGenericNorm {U : Set ℂ} {m : ℕ} (hU : IsOpen U) (hm : 0 < m)
    {γ : Fin m → ℂ → ℂ} (hγ : ∀ j, DifferentiableOn ℂ (γ j) U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (aglerPolyhedron U γ)) :
    aglerGammaNorm.{u} U γ φ = aglerGenericNorm U γ φ := by
  refine le_antisymm ?_ (aglerGenericNorm_le_aglerGammaNorm.{u} hU hγ hφ)
  by_cases htop : aglerGenericNorm U γ φ = ⊤
  · rw [htop]; exact le_top
  · have hM_eq := ENNReal.ofReal_toReal htop; rw [← hM_eq]
    exact aglerGammaNorm_le_of_generic.{u} hU hm hγ hφ ENNReal.toReal_nonneg
      ((aglerGenericNorm_le_iff ENNReal.toReal_nonneg).mp hM_eq.symm.le)

end MainTheorems

/-! ### Concrete Witnesses -/

section Witnesses

/-- **Positive witness:** on the unit disc `aglerPolyhedron Set.univ (fun _ : Fin 1 ↦ id)`,
`φ z = z ^ 2` satisfies `IsGenericAglerOp` norm `≤ 1` and hence `aglerGammaNorm ≤ 1`. -/
theorem witness_unitDisc_sq_norm_le_one :
    aglerGammaNorm.{0} Set.univ (fun _ : Fin 1 ↦ (id : ℂ → ℂ)) (fun z ↦ z ^ 2) ≤ 1 := by
  have hγ : ∀ _ : Fin 1, DifferentiableOn ℂ (id : ℂ → ℂ) Set.univ := fun _ ↦ differentiableOn_id
  simpa using aglerGammaNorm_le_of_generic.{0} isOpen_univ Nat.one_pos hγ
    ((differentiable_pow 2).differentiableOn) zero_le_one fun {n} T hT ↦ by
      have h1 := holoCalc_pow (isOpen_aglerPolyhedron isOpen_univ hγ) hT.1.1 2
      have h2 := holoCalc_id isOpen_univ (hT.1.1.trans (aglerPolyhedron_subset _ _))
      have hT1 : ‖T‖ ≤ 1 := by simpa [h2] using hT.1.2 0
      rw [h1]; exact (norm_pow_le' T Nat.two_pos).trans (pow_le_one₀ (norm_nonneg T) hT1)

/-- **Witness on `EuclideanSpace ℂ (Fin 2)` (`[Nontrivial]`):** `diagOp ![0, 1/2]` is a generic
Agler operator on the unit disc with `‖holoCalc (ball 0 1) (2 * ·) (diagOp ![0, 1/2])‖ ≤ 1`,
whereas `T' = (3 / 4 : ℂ) • 1` has `‖holoCalc (ball 0 1) (2 * ·) T'‖ > 1`. -/
theorem witness_generic_vs_nonAgler_norm :
    IsGenericAglerOp Set.univ (fun _ : Fin 1 ↦ (id : ℂ → ℂ))
        (diagOp ![(0 : ℂ), (1 / 2 : ℂ)]) ∧
      ‖holoCalc (aglerPolyhedron Set.univ (fun _ : Fin 1 ↦ (id : ℂ → ℂ))) (fun z ↦ 2 * z)
        (diagOp ![(0 : ℂ), (1 / 2 : ℂ)])‖ ≤ 1 ∧
      1 < ‖holoCalc (aglerPolyhedron Set.univ (fun _ : Fin 1 ↦ (id : ℂ → ℂ))) (fun z ↦ 2 * z)
        ((3 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ))‖ := by
  let Ω := aglerPolyhedron Set.univ (fun _ : Fin 1 ↦ (id : ℂ → ℂ))
  have hΩ : Ω = ball (0 : ℂ) 1 := by
    ext z; simp [Ω, aglerPolyhedron_def, mem_ball, dist_zero_right]
  have hγ : ∀ _ : Fin 1, DifferentiableOn ℂ (id : ℂ → ℂ) Set.univ := fun _ ↦ differentiableOn_id
  let z : Fin 2 ↪ ℂ := ⟨![(0 : ℂ), (1 / 2 : ℂ)], fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have hz : ∀ a, z a ∈ Ω := fun a ↦ by fin_cases a <;> simp [z, hΩ]; norm_num
  have hspec_d : spectrum ℂ (diagOp ![(0 : ℂ), (1 / 2 : ℂ)]) ⊆ Ω := by
    rw [spectrum_diagOp]; rintro _ ⟨a, rfl⟩; exact hz a
  have hdiag_norm : ∀ v : Fin 2 → ℂ, (∀ a, ‖v a‖ ≤ 1) → ‖diagOp v‖ ≤ 1 := fun v hv ↦
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      change ‖diagOp v x a‖ ^ 2 ≤ ‖x a‖ ^ 2; rw [diagOp_apply, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right (hv a) (norm_nonneg (x a))).trans_eq (one_mul _)) 2
  refine ⟨⟨⟨hspec_d, fun j ↦ ?_⟩, z, ContinuousLinearEquiv.refl ℂ _, hz, rfl⟩, ?_, ?_⟩
  · rw [holoCalc_id isOpen_univ (hspec_d.trans (aglerPolyhedron_subset _ _))]
    exact hdiag_norm _ fun a ↦ by fin_cases a <;> norm_num
  · change ‖holoCalc Ω (fun z ↦ 2 * z) (diagOp z)‖ ≤ 1
    rw [holoCalc_diagOp (φ := fun z ↦ 2 * z) (isOpen_aglerPolyhedron isOpen_univ hγ) hz
      ((differentiable_const (2 : ℂ)).mul differentiable_id |>.differentiableOn)]
    exact hdiag_norm _ fun a ↦ by fin_cases a <;> dsimp [z] <;> norm_num
  · have hspec' : spectrum ℂ ((3 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) ⊆ Ω := fun w hw ↦ by
      by_contra hmem
      have hne : w - 3 / 4 ≠ 0 := fun h ↦ hmem (by simp [sub_eq_zero.mp h, hΩ]; norm_num)
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul] at hw
      exact hw ⟨⟨_, (w - 3 / 4)⁻¹ • 1, by simp [smul_smul, hne], by simp [smul_smul, hne]⟩, rfl⟩
    have hcalc : holoCalc Ω (fun z ↦ 2 * z) ((3 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) =
        (3 / 2 : ℂ) • 1 := by
      change holoCalc Ω (fun z ↦ (2 : ℂ) * id z) _ = _
      rw [holoCalc_smul _ (2 : ℂ) id _,
        holoCalc_id (isOpen_aglerPolyhedron isOpen_univ hγ) hspec', smul_smul]; norm_num
    rw [hcalc, norm_smul, norm_one, mul_one]; norm_num

/-- **Negative witness on `EuclideanSpace ℂ (Fin 2)` (`[Nontrivial]`):** `diagOp ![0, 2]` is not
an Agler operator on the unit disc since `2` lies in its spectrum. -/
theorem witness_not_isAglerOperator :
    ¬ IsAglerOperator Set.univ (fun _ : Fin 1 ↦ (id : ℂ → ℂ))
      (diagOp ![(0 : ℂ), (2 : ℂ)]) := by
  rintro ⟨hspec, _⟩
  rw [spectrum_diagOp] at hspec
  exact absurd ((mem_aglerPolyhedron.mp (hspec ⟨1, rfl⟩)).2 0) (by norm_num)

end Witnesses

end OperatorDilation

end
