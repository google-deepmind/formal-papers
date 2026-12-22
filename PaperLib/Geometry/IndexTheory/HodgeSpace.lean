/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HodgeChart
public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Weitzenbock
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Global `L²` and `H¹` Hilbert Spaces of Differential Forms and Cutoff Energy Estimate

On a closed oriented smooth Riemannian manifold `(M, g, o)` modelled on `Euc m` (`m ≥ 1`), this
module develops:

1. **Top-form integral linearity and monotonicity**:
   `innerTopForm`, `integralTopForm_sum_smooth`, and `integralTopForm_le_smooth`.
2. **Global cutoff energy bound (`exists_cutoff_energy_bound`)**:
   for every smooth scalar function `f` on `M`, there is `C ≥ 0` such that every smooth `k`-form
   `α` obeys `∫ ⟨Δ (f α), f α⟩ vol ≤ C * (∫ ⟨Δ α, α⟩ vol + ∫ ⟨α, α⟩ vol)`.
3. **Global Hilbert spaces `FormL2 o hkl` and `FormH1 o hkl`**:
   completions of `SmoothForm (𝓡 m) M ℝ k` for `∫ ⟨α, β⟩ vol` and
   `∫ ⟨α, β⟩ vol + ∫ ⟨Δ α, β⟩ vol`, with the injection `toL2`, symmetric nonnegative
   Dirichlet form `dirichletForm`, Green's identity `dirichletForm_ofSmoothH1_right`, and
   `toL2_injective`.
-/

public section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold InnerProductSpace ENNReal BigOperators

noncomputable section

namespace TauCeti

namespace HodgeSobolev

open HodgeLocal

/-! ### Section 1: Pointwise Wedge Bound, Monotonicity, and Cutoff Energy Estimate -/

section CutoffBound

/-- Pointwise inner product of `α` with itself bounds the square of its evaluation on any tuple of
orthonormal basis vectors. -/
private theorem sq_apply_orthonormalBasis_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m q : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (φ : V [⋀^Fin q]→L[ℝ] ℝ) (f : Fin q → Fin m) :
    (φ (b ∘ f)) ^ 2 ≤ alternatingFormInner V q φ φ := by
  by_cases hf : Function.Injective f
  · let S : Finset (Fin m) := Finset.univ.image f
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let t : Set.powersetCard (Fin m) q := ⟨S, hScard⟩
    let e1 : Fin q ≃ S := Equiv.ofBijective
      (fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
      ⟨fun i j h ↦ hf (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨j, rfl⟩⟩
    let e2 : Fin q ≃ S := (S.orderIsoOfFin hScard).toEquiv
    let τ : Equiv.Perm (Fin q) := e1.trans e2.symm
    have hcomp : b ∘ f = (b ∘ Set.powersetCard.ofFinEmbEquiv.symm t) ∘ τ := by
      funext j
      simp only [Function.comp_apply, τ, Equiv.trans_apply,
        Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have hval : ((S.orderIsoOfFin hScard) (e2.symm (e1 j)) : Fin m) = f j := by
        change ((e2 (e2.symm (e1 j))) : Fin m) = f j
        rw [Equiv.apply_symm_apply]
        rfl
      have hcoe : (S.orderEmbOfFin hScard) (e2.symm (e1 j)) =
          ((S.orderIsoOfFin hScard) (e2.symm (e1 j)) : Fin m) :=
        (Finset.coe_orderIsoOfFin_apply S hScard (e2.symm (e1 j))).symm
      rw [hcoe, hval]
    have hperm : φ (b ∘ f) =
        (Equiv.Perm.sign τ : ℝ) * φ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm t) := by
      have hm := φ.map_perm (b ∘ Set.powersetCard.ofFinEmbEquiv.symm t) τ
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hm
      rw [hcomp, hm]
      simp [Units.smul_def, zsmul_eq_mul]
    have hsq : (φ (b ∘ f)) ^ 2 = (φ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm t)) ^ 2 := by
      rw [hperm, mul_pow]
      have hsign : ((Equiv.Perm.sign τ : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      rw [hsign, one_mul]
    rw [hsq, alternatingFormInner_eq_sum b φ φ]
    have hmem : t ∈ (Finset.univ : Finset (Set.powersetCard (Fin m) q)) := Finset.mem_univ t
    have hle := Finset.single_le_sum
      (f := fun s : Set.powersetCard (Fin m) q ↦
        φ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) *
          φ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
      (fun s _ ↦ mul_self_nonneg _) hmem
    simpa only [sq] using hle
  · rw [Function.Injective] at hf
    push Not at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    have h0 : φ (b ∘ f) = 0 := φ.map_eq_zero_of_eq (b ∘ f) (by simp [hij]) hne
    rw [h0, zero_pow two_ne_zero]
    exact alternatingFormInner_self_nonneg φ

/-- Pointwise inner-product bound for wedging a `1`-form with a `k`-form, cast to degree `k + 1`.
-/
private theorem alternatingFormInner_wedge_one_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m k : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V)
    (η : V [⋀^Fin 1]→L[ℝ] ℝ) (φ : V [⋀^Fin k]→L[ℝ] ℝ)
    (u : V [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (hu : ∀ v : Fin (k + 1) → V,
      u v = (((1 : ℕ).factorial : ℝ) * (k.factorial : ℝ))⁻¹ •
        ∑ σ : Equiv.Perm (Fin (1 + k)), Equiv.Perm.sign σ •
          (η (fun i ↦ v (Fin.cast (by omega) (σ (Fin.castAdd k i)))) *
            φ (fun j ↦ v (Fin.cast (by omega) (σ (Fin.natAdd 1 j)))))) :
    alternatingFormInner V (k + 1) u u ≤
      (Fintype.card (Set.powersetCard (Fin m) (k + 1)) : ℝ) * ((k + 1 : ℝ) ^ 2) *
        alternatingFormInner V 1 η η * alternatingFormInner V k φ φ := by
  have hηnn : 0 ≤ alternatingFormInner V 1 η η := alternatingFormInner_self_nonneg η
  have hφnn : 0 ≤ alternatingFormInner V k φ φ := alternatingFormInner_self_nonneg φ
  let R := Real.sqrt (alternatingFormInner V 1 η η) * Real.sqrt (alternatingFormInner V k φ φ)
  have hRnn : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRsq : R ^ 2 = alternatingFormInner V 1 η η * alternatingFormInner V k φ φ := by
    rw [mul_pow, Real.sq_sqrt hηnn, Real.sq_sqrt hφnn]
  have hterm : ∀ s : Set.powersetCard (Fin m) (k + 1),
      (u (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) ^ 2 ≤
        ((k + 1 : ℝ) ^ 2) *
          (alternatingFormInner V 1 η η * alternatingFormInner V k φ φ) := by
    intro s
    let g : Fin (k + 1) → Fin m := Set.powersetCard.ofFinEmbEquiv.symm s
    have habs : |u (b ∘ g)| ≤ (k + 1 : ℝ) * R := by
      rw [hu (b ∘ g), smul_eq_mul, abs_mul]
      have hfacpos : (0 : ℝ) < ((1 : ℕ).factorial : ℝ) * (k.factorial : ℝ) := by positivity
      rw [abs_of_pos (inv_pos.mpr hfacpos)]
      have hsum :
          |∑ σ : Equiv.Perm (Fin (1 + k)), Equiv.Perm.sign σ •
            (η (fun i ↦ (b ∘ g) (Fin.cast (by omega) (σ (Fin.castAdd k i)))) *
              φ (fun j ↦ (b ∘ g) (Fin.cast (by omega) (σ (Fin.natAdd 1 j)))))| ≤
          ∑ _σ : Equiv.Perm (Fin (1 + k)), R := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, abs_mul]
        have h1 : |η (b ∘ fun i ↦ g (Fin.cast (by omega) (σ (Fin.castAdd k i))))| ≤
            Real.sqrt (alternatingFormInner V 1 η η) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (sq_apply_orthonormalBasis_le b η _)
        have h2 : |φ (b ∘ fun j ↦ g (Fin.cast (by omega) (σ (Fin.natAdd 1 j))))| ≤
            Real.sqrt (alternatingFormInner V k φ φ) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (sq_apply_orthonormalBasis_le b φ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
      have hcard : (∑ _σ : Equiv.Perm (Fin (1 + k)), R) = ((k + 1).factorial : ℝ) * R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        exact_mod_cast congrArg Nat.factorial (by omega : 1 + k = k + 1)
      have hratio :
          (((1 : ℕ).factorial : ℝ) * (k.factorial : ℝ))⁻¹ * ((k + 1).factorial : ℝ) =
            (k + 1 : ℝ) := by
        rw [Nat.factorial_one, Nat.cast_one, one_mul, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
        have hkpos : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hkpos]
      calc (((1 : ℕ).factorial : ℝ) * (k.factorial : ℝ))⁻¹ *
              |∑ σ : Equiv.Perm (Fin (1 + k)), Equiv.Perm.sign σ •
                (η (fun i ↦ (b ∘ g) (Fin.cast (by omega) (σ (Fin.castAdd k i)))) *
                  φ (fun j ↦ (b ∘ g) (Fin.cast (by omega) (σ (Fin.natAdd 1 j)))))|
          ≤ (((1 : ℕ).factorial : ℝ) * (k.factorial : ℝ))⁻¹ *
              ∑ _σ : Equiv.Perm (Fin (1 + k)), R :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hfacpos.le)
        _ = ((((1 : ℕ).factorial : ℝ) * (k.factorial : ℝ))⁻¹ *
              ((k + 1).factorial : ℝ)) * R := by
            rw [hcard, mul_assoc]
        _ = (k + 1 : ℝ) * R := by rw [hratio]
    calc (u (b ∘ g)) ^ 2 = |u (b ∘ g)| ^ 2 := (sq_abs _).symm
      _ ≤ ((k + 1 : ℝ) * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (k + 1 : ℝ) ^ 2 *
            (alternatingFormInner V 1 η η * alternatingFormInner V k φ φ) := by
          rw [mul_pow, hRsq]
  rw [alternatingFormInner_eq_sum b u u]
  calc ∑ s : Set.powersetCard (Fin m) (k + 1),
          u (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) *
            u (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
      = ∑ s : Set.powersetCard (Fin m) (k + 1),
          (u (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ (sq _).symm
    _ ≤ ∑ _s : Set.powersetCard (Fin m) (k + 1),
          ((k + 1 : ℝ) ^ 2) * (alternatingFormInner V 1 η η * alternatingFormInner V k φ φ) :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (Fintype.card (Set.powersetCard (Fin m) (k + 1)) : ℝ) * ((k + 1 : ℝ) ^ 2) *
          alternatingFormInner V 1 η η * alternatingFormInner V k φ φ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Parallelogram bound `⟨u + v, u + v⟩ ≤ 2 ⟨u, u⟩ + 2 ⟨v, v⟩` for alternating forms. -/
private theorem alternatingFormInner_add_self_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {q : ℕ}
    (u v : V [⋀^Fin q]→L[ℝ] ℝ) :
    alternatingFormInner V q (u + v) (u + v) ≤
      2 * alternatingFormInner V q u u + 2 * alternatingFormInner V q v v := by
  have hsub : 0 ≤ alternatingFormInner V q (u - v) (u - v) := alternatingFormInner_self_nonneg _
  have h1 : alternatingFormInner V q (u + v) (u + v) =
      alternatingFormInner V q u u + 2 * alternatingFormInner V q u v +
        alternatingFormInner V q v v := by
    simp only [map_add, LinearMap.add_apply]
    rw [alternatingFormInner_comm v u]
    ring
  have h2 : alternatingFormInner V q (u - v) (u - v) =
      alternatingFormInner V q u u - 2 * alternatingFormInner V q u v +
        alternatingFormInner V q v v := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [alternatingFormInner_comm v u]
    ring
  linarith

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]

/-- Bundled smooth top form `⟨α, β⟩ vol` associated to two smooth `k`-forms `α` and `β`. -/
def innerTopForm (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α β : SmoothForm (𝓡 m) M ℝ k) : SmoothForm (𝓡 m) M ℝ m :=
  ⟨fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (β.val x) •
      riemannianVolumeForm o x,
    (SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl α β).mem_smoothBundleForms⟩

@[simp]
theorem coe_innerTopForm (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (α β : SmoothForm (𝓡 m) M ℝ k) :
    (innerTopForm o hkl α β).val =
      fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (β.val x) •
        riemannianVolumeForm o x := by rfl

omit [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] in
theorem integralTopForm_add_smooth [CompactSpace M]
    (o : Manifold.Orientation (𝓡 m) M (Fin m)) (φ ψ : SmoothForm (𝓡 m) M ℝ m) :
    integralTopForm o (φ + ψ).val = integralTopForm o φ.val + integralTopForm o ψ.val := by
  rw [Submodule.coe_add]
  exact integralTopForm_add_of_compactSpace o (φ.isSmoothForm.of_le bot_le)
    (ψ.isSmoothForm.of_le bot_le)

omit [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] in
theorem integralTopForm_sum_smooth [CompactSpace M] {ι : Type*}
    (o : Manifold.Orientation (𝓡 m) M (Fin m)) (s : Finset ι)
    (f : ι → SmoothForm (𝓡 m) M ℝ m) :
    integralTopForm o (∑ i ∈ s, f i).val = ∑ i ∈ s, integralTopForm o (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ZeroMemClass.coe_zero]
    exact integralTopForm_zero o
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integralTopForm_add_smooth, ih, Finset.sum_insert ha]

omit [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] in
theorem integralTopForm_le_smooth [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation (𝓡 m) M (Fin m)) (φ ψ : SmoothForm (𝓡 m) M ℝ m)
    (hle : ∀ x (b : Module.Basis (Fin m) ℝ (TangentSpace (𝓡 m) x)),
      b.orientation = o.orientationAt x → φ.val x b ≤ ψ.val x b) :
    integralTopForm o φ.val ≤ integralTopForm o ψ.val := by
  have hnn : 0 ≤ integralTopForm o (ψ + (-1 : ℝ) • φ).val := by
    refine integralTopForm_nonneg o fun x b hb ↦ ?_
    change ψ.val x b + (-1 : ℝ) * φ.val x b ≥ 0
    linarith [hle x b hb]
  rw [integralTopForm_add_smooth, SetLike.val_smul, integralTopForm_smul] at hnn
  linarith

/-- Multiplying a smooth `k`-form by a smooth function `f` commutes with the Hodge star. -/
private theorem hodgeStar_funSMul (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (f : C^∞⟮𝓡 m, M; ℝ⟯) (α : SmoothForm (𝓡 m) M ℝ k) :
    SmoothForm.hodgeStar o hkl (SmoothForm.funSMulₗ f α) =
      SmoothForm.funSMulₗ f (SmoothForm.hodgeStar o hkl α) := by
  apply Subtype.ext
  funext x
  rw [SmoothForm.coe_hodgeStar, SmoothForm.coe_funSMulₗ, RoughForm.hodgeStar_apply,
    SmoothForm.coe_funSMulₗ, SmoothForm.coe_hodgeStar]
  dsimp only
  rw [RoughForm.hodgeStar_apply]
  exact map_smul _ (f x) (α.val x)

omit [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] in
/-- Pointwise bound on `⟨d(f α), d(f α)⟩` in terms of `⟨α, α⟩` and `⟨dα, dα⟩`. -/
private theorem inner_mextDeriv_funSMul_le (o : Manifold.Orientation (𝓡 m) M (Fin m))
    {k : ℕ} (f : C^∞⟮𝓡 m, M; ℝ⟯) (α : SmoothForm (𝓡 m) M ℝ k) (x : M) :
    alternatingFormInner (TangentSpace (𝓡 m) x) (k + 1)
        ((mextDerivₗ (𝓡 m) k (SmoothForm.funSMulₗ f α)).val x)
        ((mextDerivₗ (𝓡 m) k (SmoothForm.funSMulₗ f α)).val x) ≤
      2 * (Fintype.card (Set.powersetCard (Fin m) (k + 1)) : ℝ) * ((k + 1 : ℝ) ^ 2) *
        alternatingFormInner (TangentSpace (𝓡 m) x) 1
          ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x)
          ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x) *
        alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (α.val x) +
      2 * (f x) ^ 2 *
        alternatingFormInner (TangentSpace (𝓡 m) x) (k + 1)
          ((mextDerivₗ (𝓡 m) k α).val x) ((mextDerivₗ (𝓡 m) k α).val x) := by
  let df : SmoothForm (𝓡 m) M ℝ 1 :=
    mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)
  let uForm : SmoothForm (𝓡 m) M ℝ (k + 1) :=
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (𝓡 m) M ℝ q)
      (show 1 + k = k + 1 by omega) (SmoothForm.wedge df α)
  let u : TangentSpace (𝓡 m) x [⋀^Fin (k + 1)]→L[ℝ] ℝ := uForm.val x
  have hsplit : (mextDerivₗ (𝓡 m) k (SmoothForm.funSMulₗ f α)).val x =
      u + f x • (mextDerivₗ (𝓡 m) k α).val x := by
    ext v
    rw [mextDerivₗ_apply, SmoothForm.coe_funSMulₗ,
      mextDeriv_fun_smul (f.contMDiff.mdifferentiable (by simp) x)
        (α.contMDiff.mdifferentiable (by simp) x) v]
    simp only [add_apply, smul_apply, smul_eq_mul, mextDerivₗ_apply]
    congr 1
    have hu : u v = (RoughForm.wedge df.val α.val) x (v ∘ Fin.cast (show 1 + k =
        k + 1 by omega)) := by
      simpa only [u, uForm, SmoothForm.coe_wedge] using
        SmoothForm.cast_apply (show 1 + k = k + 1 by omega) (SmoothForm.wedge df α) x v
    rw [hu, RoughForm.wedge_apply, RoughForm.wedge_apply]
    simp only [df, mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  rw [hsplit]
  have hpar := alternatingFormInner_add_self_le u (f x • (mextDerivₗ (𝓡 m) k α).val x)
  have hsmul :
      alternatingFormInner (TangentSpace (𝓡 m) x) (k + 1)
        (f x • (mextDerivₗ (𝓡 m) k α).val x) (f x • (mextDerivₗ (𝓡 m) k α).val x) =
      (f x) ^ 2 *
        alternatingFormInner (TangentSpace (𝓡 m) x) (k + 1)
          ((mextDerivₗ (𝓡 m) k α).val x) ((mextDerivₗ (𝓡 m) k α).val x) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sq]
    ring
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 m) x) = m :=
    (o.fact_finrank_tangentSpace x).out
  let b : OrthonormalBasis (Fin m) ℝ (TangentSpace (𝓡 m) x) := stdOrthonormalBasis ℝ _
    |>.reindex (Fintype.equivFinOfCardEq (by simp [hdim]))
  have hw := alternatingFormInner_wedge_one_le b (df.val x) (α.val x) u fun v ↦ by
    have hu : u v = (RoughForm.wedge df.val α.val) x (v ∘ Fin.cast (show 1 + k =
        k + 1 by omega)) := by
      simpa only [u, uForm, SmoothForm.coe_wedge] using
        SmoothForm.cast_apply (show 1 + k = k + 1 by omega) (SmoothForm.wedge df α) x v
    rw [hu, RoughForm.wedge_apply]
    rfl
  linarith

/-- Pointwise bound on `⟨d*(f α), d*(f α)⟩` in terms of `⟨α, α⟩` and `⟨d*α, d*α⟩`. -/
private theorem inner_codifferential_funSMul_le (o : Manifold.Orientation (𝓡 m) M (Fin m))
    {k l : ℕ} (hkl : k + 1 + l = m) (f : C^∞⟮𝓡 m, M; ℝ⟯)
    (α : SmoothForm (𝓡 m) M ℝ (k + 1)) (x : M) :
    alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.codifferential o hkl (SmoothForm.funSMulₗ f α)).val x)
        ((SmoothForm.codifferential o hkl (SmoothForm.funSMulₗ f α)).val x) ≤
      2 * (Fintype.card (Set.powersetCard (Fin m) (l + 1)) : ℝ) * ((l + 1 : ℝ) ^ 2) *
        alternatingFormInner (TangentSpace (𝓡 m) x) 1
          ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x)
          ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x) *
        alternatingFormInner (TangentSpace (𝓡 m) x) (k + 1) (α.val x) (α.val x) +
      2 * (f x) ^ 2 *
        alternatingFormInner (TangentSpace (𝓡 m) x) k
          ((SmoothForm.codifferential o hkl α).val x)
          ((SmoothForm.codifferential o hkl α).val x) := by
  let _ := o.fact_finrank_tangentSpace x
  have hkl' : k + (l + 1) = m := by omega
  have hstar_cod (β : SmoothForm (𝓡 m) M ℝ (k + 1)) :
      alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.codifferential o hkl β).val x) ((SmoothForm.codifferential o hkl β).val x) =
      alternatingFormInner (TangentSpace (𝓡 m) x) (l + 1)
        ((mextDerivₗ (𝓡 m) l (SmoothForm.hodgeStar o hkl β)).val x)
        ((mextDerivₗ (𝓡 m) l (SmoothForm.hodgeStar o hkl β)).val x) := by
    have h1 := ((o.orientationAt x).alternatingFormInner_formHodgeStar
      (by rw [(o.fact_finrank_tangentSpace x).out]; exact hkl')
      ((SmoothForm.codifferential o hkl β).val x) ((SmoothForm.codifferential o hkl β).val x)).symm
    have h2 : (o.orientationAt x).formHodgeStar
        (by rw [(o.fact_finrank_tangentSpace x).out]; exact hkl')
        ((SmoothForm.codifferential o hkl β).val x) =
      (-1 : ℝ) ^ (k + 1) • (mextDerivₗ (𝓡 m) l (SmoothForm.hodgeStar o hkl β)).val x := by
      have hc := congrFun (congrArg Subtype.val
        (SmoothForm.hodgeStar_codifferential o hkl hkl' β)) x
      simpa only [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, SetLike.val_smul,
        Pi.smul_apply] using hc
    rw [h1, h2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsq : ((-1 : ℝ) ^ (k + 1)) * ((-1 : ℝ) ^ (k + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, hsq, one_mul]
  rw [hstar_cod (SmoothForm.funSMulₗ f α), hstar_cod α, hodgeStar_funSMul o hkl f α]
  have hstep := inner_mextDeriv_funSMul_le o f (SmoothForm.hodgeStar o hkl α) x
  have hstar_α :
      alternatingFormInner (TangentSpace (𝓡 m) x) l
        ((SmoothForm.hodgeStar o hkl α).val x) ((SmoothForm.hodgeStar o hkl α).val x) =
      alternatingFormInner (TangentSpace (𝓡 m) x) (k + 1) (α.val x) (α.val x) := by
    rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply]
    exact (o.orientationAt x).alternatingFormInner_formHodgeStar
      (by rw [(o.fact_finrank_tangentSpace x).out]; exact hkl) (α.val x) (α.val x)
  rwa [hstar_α] at hstep

private theorem integralTopForm_mextDeriv_funSMul_le [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation (𝓡 m) M (Fin m)) (f : C^∞⟮𝓡 m, M; ℝ⟯) {Bf Bdf : ℝ}
    (hfle : ∀ x : M, (f x) ^ 2 ≤ Bf)
    (hdfle : ∀ x : M, alternatingFormInner (TangentSpace (𝓡 m) x) 1
      ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x)
      ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x) ≤ Bdf)
    {p q : ℕ} (hpq : p + (q + 1) = m) (α : SmoothForm (𝓡 m) M ℝ p) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1)
        ((mextDerivₗ (𝓡 m) p (SmoothForm.funSMulₗ f α)).val x)
        ((mextDerivₗ (𝓡 m) p (SmoothForm.funSMulₗ f α)).val x) •
        riemannianVolumeForm o x) ≤
      (2 * (Fintype.card (Set.powersetCard (Fin m) (p + 1)) : ℝ) * ((p + 1 : ℝ) ^ 2) * Bdf) *
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) p
          (α.val x) (α.val x) • riemannianVolumeForm o x) +
      (2 * Bf) *
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1)
          ((mextDerivₗ (𝓡 m) p α).val x) ((mextDerivₗ (𝓡 m) p α).val x) •
          riemannianVolumeForm o x) := by
  let A := 2 * (Fintype.card (Set.powersetCard (Fin m) (p + 1)) : ℝ) * ((p + 1 : ℝ) ^ 2) * Bdf
  let φ := innerTopForm o (show p + 1 + q = m by omega)
    (mextDerivₗ (𝓡 m) p (SmoothForm.funSMulₗ f α))
    (mextDerivₗ (𝓡 m) p (SmoothForm.funSMulₗ f α))
  let ψ := A • innerTopForm o hpq α α +
    (2 * Bf) • innerTopForm o (show p + 1 + q = m by omega)
      (mextDerivₗ (𝓡 m) p α) (mextDerivₗ (𝓡 m) p α)
  have hle : integralTopForm o φ.val ≤ integralTopForm o ψ.val := by
    refine integralTopForm_le_smooth o φ ψ fun x b hb ↦ ?_
    let _ := o.fact_finrank_tangentSpace x
    have hvol : 0 ≤ riemannianVolumeForm o x b := by
      rw [riemannianVolumeForm_apply]
      exact (Orientation.volumeForm_apply_pos_iff.2 hb).le
    have hpt := inner_mextDeriv_funSMul_le o f α x
    have h1 : alternatingFormInner (TangentSpace (𝓡 m) x) 1
        ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x)
        ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x) *
        alternatingFormInner (TangentSpace (𝓡 m) x) p (α.val x) (α.val x) ≤
        Bdf * alternatingFormInner (TangentSpace (𝓡 m) x) p (α.val x) (α.val x) :=
      mul_le_mul_of_nonneg_right (hdfle x) (alternatingFormInner_self_nonneg _)
    have h2 : (f x) ^ 2 * alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1)
          ((mextDerivₗ (𝓡 m) p α).val x) ((mextDerivₗ (𝓡 m) p α).val x) ≤
        Bf * alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1)
          ((mextDerivₗ (𝓡 m) p α).val x) ((mextDerivₗ (𝓡 m) p α).val x) :=
      mul_le_mul_of_nonneg_right (hfle x) (alternatingFormInner_self_nonneg _)
    have hcoeff :
        alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1)
          ((mextDerivₗ (𝓡 m) p (SmoothForm.funSMulₗ f α)).val x)
          ((mextDerivₗ (𝓡 m) p (SmoothForm.funSMulₗ f α)).val x) ≤
        A * alternatingFormInner (TangentSpace (𝓡 m) x) p (α.val x) (α.val x) +
        (2 * Bf) * alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1)
          ((mextDerivₗ (𝓡 m) p α).val x) ((mextDerivₗ (𝓡 m) p α).val x) := by
      have hpos : 0 ≤ 2 * (Fintype.card (Set.powersetCard (Fin m) (p + 1)) : ℝ) *
          ((p + 1 : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
      have h1' := mul_le_mul_of_nonneg_left h1 hpos
      dsimp only [A]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hvol
    rw [add_mul, mul_assoc A, mul_assoc (2 * Bf)] at hmul
    simpa only [φ, ψ, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
      coe_innerTopForm, add_apply, smul_apply, smul_eq_mul] using hmul
  rw [integralTopForm_add_smooth, SetLike.val_smul, SetLike.val_smul, integralTopForm_smul,
    integralTopForm_smul] at hle
  simpa only [φ, ψ, coe_innerTopForm] using hle

private theorem integralTopForm_codifferential_funSMul_le [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation (𝓡 m) M (Fin m)) (f : C^∞⟮𝓡 m, M; ℝ⟯) {Bf Bdf : ℝ}
    (hfle : ∀ x : M, (f x) ^ 2 ≤ Bf)
    (hdfle : ∀ x : M, alternatingFormInner (TangentSpace (𝓡 m) x) 1
      ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x)
      ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x) ≤ Bdf)
    {p q : ℕ} (hpq : p + 1 + q = m) (α : SmoothForm (𝓡 m) M ℝ (p + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) p
        ((SmoothForm.codifferential o hpq (SmoothForm.funSMulₗ f α)).val x)
        ((SmoothForm.codifferential o hpq (SmoothForm.funSMulₗ f α)).val x) •
        riemannianVolumeForm o x) ≤
      (2 * (Fintype.card (Set.powersetCard (Fin m) (q + 1)) : ℝ) * ((q + 1 : ℝ) ^ 2) * Bdf) *
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1)
          (α.val x) (α.val x) • riemannianVolumeForm o x) +
      (2 * Bf) *
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) p
          ((SmoothForm.codifferential o hpq α).val x)
          ((SmoothForm.codifferential o hpq α).val x) • riemannianVolumeForm o x) := by
  let A := 2 * (Fintype.card (Set.powersetCard (Fin m) (q + 1)) : ℝ) * ((q + 1 : ℝ) ^ 2) * Bdf
  let φ := innerTopForm o (show p + (q + 1) = m by omega)
    (SmoothForm.codifferential o hpq (SmoothForm.funSMulₗ f α))
    (SmoothForm.codifferential o hpq (SmoothForm.funSMulₗ f α))
  let ψ := A • innerTopForm o hpq α α +
    (2 * Bf) • innerTopForm o (show p + (q + 1) = m by omega)
      (SmoothForm.codifferential o hpq α) (SmoothForm.codifferential o hpq α)
  have hle : integralTopForm o φ.val ≤ integralTopForm o ψ.val := by
    refine integralTopForm_le_smooth o φ ψ fun x b hb ↦ ?_
    let _ := o.fact_finrank_tangentSpace x
    have hvol : 0 ≤ riemannianVolumeForm o x b := by
      rw [riemannianVolumeForm_apply]
      exact (Orientation.volumeForm_apply_pos_iff.2 hb).le
    have hpt := inner_codifferential_funSMul_le o hpq f α x
    have h1 : alternatingFormInner (TangentSpace (𝓡 m) x) 1
        ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x)
        ((mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)).val x) *
        alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1) (α.val x) (α.val x) ≤
        Bdf * alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1) (α.val x) (α.val x) :=
      mul_le_mul_of_nonneg_right (hdfle x) (alternatingFormInner_self_nonneg _)
    have h2 : (f x) ^ 2 * alternatingFormInner (TangentSpace (𝓡 m) x) p
          ((SmoothForm.codifferential o hpq α).val x)
          ((SmoothForm.codifferential o hpq α).val x) ≤
        Bf * alternatingFormInner (TangentSpace (𝓡 m) x) p
          ((SmoothForm.codifferential o hpq α).val x)
          ((SmoothForm.codifferential o hpq α).val x) :=
      mul_le_mul_of_nonneg_right (hfle x) (alternatingFormInner_self_nonneg _)
    have hcoeff :
        alternatingFormInner (TangentSpace (𝓡 m) x) p
          ((SmoothForm.codifferential o hpq (SmoothForm.funSMulₗ f α)).val x)
          ((SmoothForm.codifferential o hpq (SmoothForm.funSMulₗ f α)).val x) ≤
        A * alternatingFormInner (TangentSpace (𝓡 m) x) (p + 1) (α.val x) (α.val x) +
        (2 * Bf) * alternatingFormInner (TangentSpace (𝓡 m) x) p
          ((SmoothForm.codifferential o hpq α).val x)
          ((SmoothForm.codifferential o hpq α).val x) := by
      have hpos : 0 ≤ 2 * (Fintype.card (Set.powersetCard (Fin m) (q + 1)) : ℝ) *
          ((q + 1 : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
      have h1' := mul_le_mul_of_nonneg_left h1 hpos
      dsimp only [A]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hvol
    rw [add_mul, mul_assoc A, mul_assoc (2 * Bf)] at hmul
    simpa only [φ, ψ, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
      coe_innerTopForm, add_apply, smul_apply, smul_eq_mul] using hmul
  rw [integralTopForm_add_smooth, SetLike.val_smul, SetLike.val_smul, integralTopForm_smul,
    integralTopForm_smul] at hle
  simpa only [φ, ψ, coe_innerTopForm] using hle

/-- **Global cutoff energy bound**: multiplying a smooth `k`-form by a fixed smooth scalar function
`f` on a closed oriented Riemannian manifold increases the Dirichlet energy by at most a fixed
multiple of the `H¹` energy. -/
theorem exists_cutoff_energy_bound [CompactSpace M] [BoundarylessManifold (𝓡 m) M]
    [T2Space M] [NeZero m] (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (f : C^∞⟮𝓡 m, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : SmoothForm (𝓡 m) M ℝ k,
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
          ((SmoothForm.hodgeLaplacian o hkl (SmoothForm.funSMulₗ f α)).val x)
          ((SmoothForm.funSMulₗ f α).val x) • riemannianVolumeForm o x) ≤
        C * (integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
              ((SmoothForm.hodgeLaplacian o hkl α).val x) (α.val x) • riemannianVolumeForm o x) +
          integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
              (α.val x) (α.val x) • riemannianVolumeForm o x)) := by
  let df : SmoothForm (𝓡 m) M ℝ 1 :=
    mextDerivₗ (𝓡 m) 0 (SmoothForm.ofFunction (I := 𝓡 m) f)
  have hf_cont : Continuous (fun x : M ↦ (f x) ^ 2) := (f.contMDiff.continuous).pow 2
  have hdf_cont : Continuous (fun x : M ↦
      alternatingFormInner (TangentSpace (𝓡 m) x) 1 (df.val x) (df.val x)) := by
    let _ : IsManifold (𝓡 m) (0 + 1) M :=
      (‹IsManifold (𝓡 m) ∞ M›).of_le (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 m) 0 (Euc m) (TangentSpace (M := M) (𝓡 m)) :=
      (‹IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))›).of_le
        (by simp)
    have h0le : (0 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
    exact ((df.isSmoothForm.of_le h0le).contMDiff_alternatingFormInner
      (df.isSmoothForm.of_le h0le)).continuous
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn hdf_cont.continuousOn
  let Bf := max B₁ 0
  let Bdf := max B₂ 0
  have hBf_nn : 0 ≤ Bf := le_max_right _ _
  have hBdf_nn : 0 ≤ Bdf := le_max_right _ _
  have hfle (x : M) : (f x) ^ 2 ≤ Bf :=
    (le_abs_self _).trans ((hB₁ x (mem_univ x)).trans (le_max_left _ _))
  have hdfle (x : M) :
      alternatingFormInner (TangentSpace (𝓡 m) x) 1 (df.val x) (df.val x) ≤ Bdf :=
    (le_abs_self _).trans ((hB₂ x (mem_univ x)).trans (le_max_left _ _))
  let C₁ : ℝ := 2 * (Fintype.card (Set.powersetCard (Fin m) (k + 1)) : ℝ) *
    ((k + 1 : ℝ) ^ 2) * Bdf
  let C₂ : ℝ := 2 * (Fintype.card (Set.powersetCard (Fin m) (l + 1)) : ℝ) *
    ((l + 1 : ℝ) ^ 2) * Bdf
  let C : ℝ := max (2 * Bf) (C₁ + C₂)
  have hC1_nn : 0 ≤ C₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) hBdf_nn
  have hC2_nn : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) hBdf_nn
  have hCnn : 0 ≤ C := le_trans (mul_nonneg (by norm_num) hBf_nn) (le_max_left _ _)
  refine ⟨C, hCnn, fun α ↦ ?_⟩
  have hcs (β : SmoothForm (𝓡 m) M ℝ k) : β ∈ compactlySupportedForms (𝓡 m) M k := by
    simp [compactlySupportedForms_eq_top]
  have hα_nn : 0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
      (α.val x) (α.val x) • riemannianVolumeForm o x) :=
    RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val
  have hC1_le : C₁ ≤ C := le_trans (le_add_of_nonneg_right hC2_nn) (le_max_right _ _)
  have hC2_le : C₂ ≤ C := le_trans (le_add_of_nonneg_left hC1_nn) (le_max_right _ _)
  have hCsum_le : C₁ + C₂ ≤ C := le_max_right _ _
  have h2Bf_le : 2 * Bf ≤ C := le_max_left _ _
  rcases k with _ | k <;> rcases l with _ | l
  · exfalso; exact NeZero.ne m (by omega)
  · have hkl' : 1 + l = m := by omega
    rw [SmoothForm.hodgeLaplacian_zero_add_one o hkl hkl' (SmoothForm.funSMulₗ f α),
      SmoothForm.hodgeLaplacian_zero_add_one o hkl hkl' α,
      SmoothForm.integralTopForm_inner_codifferential_mextDeriv o hkl' _ _ (.inl (hcs _)),
      SmoothForm.integralTopForm_inner_codifferential_mextDeriv o hkl' _ _ (.inl (hcs _))]
    have hb := integralTopForm_mextDeriv_funSMul_le o f hfle hdfle hkl α
    have hdn : 0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) 1
        ((mextDerivₗ (𝓡 m) 0 α).val x) ((mextDerivₗ (𝓡 m) 0 α).val x) •
        riemannianVolumeForm o x) :=
      RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _
    have h1 := mul_le_mul_of_nonneg_right hC1_le hα_nn
    have h2 := mul_le_mul_of_nonneg_right h2Bf_le hdn
    dsimp only [C₁] at h1
    linarith
  · rw [SmoothForm.hodgeLaplacian_add_one_zero o hkl (SmoothForm.funSMulₗ f α),
      SmoothForm.hodgeLaplacian_add_one_zero o hkl α,
      SmoothForm.integralTopForm_inner_mextDeriv_codifferential o hkl _ _ (.inl (hcs _)),
      SmoothForm.integralTopForm_inner_mextDeriv_codifferential o hkl _ _ (.inl (hcs _))]
    have hb := integralTopForm_codifferential_funSMul_le o f hfle hdfle hkl α
    have hcn : 0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.codifferential o hkl α).val x) ((SmoothForm.codifferential o hkl α).val x) •
        riemannianVolumeForm o x) :=
      RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _
    have h1 := mul_le_mul_of_nonneg_right hC2_le hα_nn
    have h2 := mul_le_mul_of_nonneg_right h2Bf_le hcn
    dsimp only [C₂] at h1
    linarith
  · rw [SmoothForm.integralTopForm_inner_hodgeLaplacian_add_one_add_one o hkl _ _ (.inl (hcs _)),
      SmoothForm.integralTopForm_inner_hodgeLaplacian_add_one_add_one o hkl _ _ (.inl (hcs _))]
    have hb1 := integralTopForm_mextDeriv_funSMul_le o f hfle hdfle hkl α
    have hb2 := integralTopForm_codifferential_funSMul_le o f hfle hdfle hkl α
    have hdn : 0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x)
        (k + 1 + 1) ((mextDerivₗ (𝓡 m) (k + 1) α).val x)
        ((mextDerivₗ (𝓡 m) (k + 1) α).val x) • riemannianVolumeForm o x) :=
      RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _
    have hcn : 0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.codifferential o hkl α).val x) ((SmoothForm.codifferential o hkl α).val x) •
        riemannianVolumeForm o x) :=
      RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _
    have h1 := mul_le_mul_of_nonneg_right hCsum_le hα_nn
    have h2 := mul_le_mul_of_nonneg_right h2Bf_le (add_nonneg hdn hcn)
    dsimp only [C₁, C₂] at h1
    linarith

end CutoffBound

/-! ### Section 2: Global Hilbert Spaces `FormL2` and `FormH1` -/

section GlobalSpaces

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]
  [NeZero m]

/-- Smooth `k`-forms equipped with the global `L²` pre-inner product `∫_M ⟨α, β⟩ vol`. -/
def PreFormL2 (_o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (_hkl : k + l = m) :
    Type _ :=
  SmoothForm (𝓡 m) M ℝ k

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    AddCommGroup (PreFormL2 o hkl) :=
  inferInstanceAs (AddCommGroup (SmoothForm (𝓡 m) M ℝ k))

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    Module ℝ (PreFormL2 o hkl) :=
  inferInstanceAs (Module ℝ (SmoothForm (𝓡 m) M ℝ k))

namespace PreFormL2

/-- Equivalence between `SmoothForm` and `PreFormL2`. -/
def toPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    SmoothForm (𝓡 m) M ℝ k ≃ₗ[ℝ] PreFormL2 o hkl :=
  LinearEquiv.refl ℝ _

/-- Inverse equivalence from `PreFormL2` to `SmoothForm`. -/
def ofPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    PreFormL2 o hkl ≃ₗ[ℝ] SmoothForm (𝓡 m) M ℝ k :=
  (toPre o hkl).symm

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
@[simp]
theorem ofPre_toPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) : ofPre o hkl (toPre o hkl α) = α := by rfl

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
@[simp]
theorem toPre_ofPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (u : PreFormL2 o hkl) : toPre o hkl (ofPre o hkl u) = u := by rfl

/-- The `L²` pre-inner product `∫_M ⟨α, β⟩ vol` on smooth `k`-forms. -/
abbrev preInner (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    PreInnerProductSpace.Core ℝ (PreFormL2 o hkl) where
  inner u v := integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
    ((ofPre o hkl u).val x) ((ofPre o hkl v).val x) • riemannianVolumeForm o x)
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _
  add_left u v w := by
    simp only [map_add]
    exact SmoothForm.integralTopForm_inner_add_left o hkl _ _ _
      (.inr (by simp [compactlySupportedForms_eq_top]))
  smul_left u v r := by
    simp only [map_smul, SetLike.val_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply,
      smul_assoc, conj_trivial]
    exact integralTopForm_smul o r _

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    SeminormedAddCommGroup (PreFormL2 o hkl) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner o hkl)

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    InnerProductSpace ℝ (PreFormL2 o hkl) :=
  InnerProductSpace.ofCore (preInner o hkl)

omit [BoundarylessManifold (𝓡 m) M] [T2Space M] in
theorem inner_toPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α β : SmoothForm (𝓡 m) M ℝ k) :
    ⟪toPre o hkl α, toPre o hkl β⟫_ℝ =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) (β.val x) • riemannianVolumeForm o x) := by rfl

end PreFormL2

/-- The global `L²` Hilbert space of `k`-forms on `(M, g, o)`. -/
abbrev FormL2 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :=
  UniformSpace.Completion (PreFormL2 o hkl)

/-- Smooth `k`-forms equipped with the global `H¹` pre-inner product
`∫_M ⟨α, β⟩ vol + ∫_M ⟨Δ α, β⟩ vol`. -/
def PreFormH1 (_o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (_hkl : k + l = m) :
    Type _ :=
  SmoothForm (𝓡 m) M ℝ k

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    AddCommGroup (PreFormH1 o hkl) :=
  inferInstanceAs (AddCommGroup (SmoothForm (𝓡 m) M ℝ k))

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    Module ℝ (PreFormH1 o hkl) :=
  inferInstanceAs (Module ℝ (SmoothForm (𝓡 m) M ℝ k))

namespace PreFormH1

/-- Equivalence between `SmoothForm` and `PreFormH1`. -/
def toPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    SmoothForm (𝓡 m) M ℝ k ≃ₗ[ℝ] PreFormH1 o hkl :=
  LinearEquiv.refl ℝ _

/-- Inverse equivalence from `PreFormH1` to `SmoothForm`. -/
def ofPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    PreFormH1 o hkl ≃ₗ[ℝ] SmoothForm (𝓡 m) M ℝ k :=
  (toPre o hkl).symm

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
@[simp]
theorem ofPre_toPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) : ofPre o hkl (toPre o hkl α) = α := by rfl

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
@[simp]
theorem toPre_ofPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (u : PreFormH1 o hkl) : toPre o hkl (ofPre o hkl u) = u := by rfl

/-- The `H¹` pre-inner product on smooth `k`-forms. -/
abbrev preInner (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    PreInnerProductSpace.Core ℝ (PreFormH1 o hkl) where
  inner u v :=
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
      ((ofPre o hkl u).val x) ((ofPre o hkl v).val x) • riemannianVolumeForm o x) +
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
      ((SmoothForm.hodgeLaplacian o hkl (ofPre o hkl u)).val x) ((ofPre o hkl v).val x) •
      riemannianVolumeForm o x)
  conj_inner_symm u v := by
    simp only [conj_trivial]
    rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o (ofPre o hkl v).val,
      SmoothForm.integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian o hkl _ _
        (.inl (by simp [compactlySupportedForms_eq_top])),
      RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o (ofPre o hkl v).val]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg
      (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)
      (SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl
        (by simp [compactlySupportedForms_eq_top]))
  add_left u v w := by
    simp only [map_add]
    rw [SmoothForm.integralTopForm_inner_add_left o hkl _ _ _
        (.inr (by simp [compactlySupportedForms_eq_top])),
      SmoothForm.integralTopForm_inner_add_left o hkl _ _ _
        (.inr (by simp [compactlySupportedForms_eq_top]))]
    ring
  smul_left u v r := by
    simp only [map_smul, SetLike.val_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply,
      smul_assoc, conj_trivial]
    have h1 := integralTopForm_smul o r (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
      ((ofPre o hkl u).val x) ((ofPre o hkl v).val x) • riemannianVolumeForm o x)
    have h2 := integralTopForm_smul o r (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
      ((SmoothForm.hodgeLaplacian o hkl (ofPre o hkl u)).val x) ((ofPre o hkl v).val x) •
      riemannianVolumeForm o x)
    change integralTopForm o (r • _) + integralTopForm o (r • _) = _
    rw [h1, h2]
    ring

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    SeminormedAddCommGroup (PreFormH1 o hkl) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner o hkl)

instance (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    InnerProductSpace ℝ (PreFormH1 o hkl) :=
  InnerProductSpace.ofCore (preInner o hkl)

theorem inner_toPre (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α β : SmoothForm (𝓡 m) M ℝ k) :
    ⟪toPre o hkl α, toPre o hkl β⟫_ℝ =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) (β.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.hodgeLaplacian o hkl α).val x) (β.val x) • riemannianVolumeForm o x) := by rfl

end PreFormH1

/-- The global `H¹` Hilbert space of `k`-forms on `(M, g, o)`. -/
abbrev FormH1 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :=
  UniformSpace.Completion (PreFormH1 o hkl)

/-- Inclusion of smooth `k`-forms into `FormL2 o hkl`. -/
def ofSmoothL2 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    SmoothForm (𝓡 m) M ℝ k →ₗ[ℝ] FormL2 o hkl :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (PreFormL2.toPre o hkl).toLinearMap

omit [BoundarylessManifold (𝓡 m) M] [T2Space M] in
theorem ofSmoothL2_eq_coe (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    ofSmoothL2 o hkl α = (PreFormL2.toPre o hkl α : FormL2 o hkl) := by rfl

/-- Inclusion of smooth `k`-forms into `FormH1 o hkl`. -/
def ofSmoothH1 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    SmoothForm (𝓡 m) M ℝ k →ₗ[ℝ] FormH1 o hkl :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (PreFormH1.toPre o hkl).toLinearMap

theorem ofSmoothH1_eq_coe (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    ofSmoothH1 o hkl α = (PreFormH1.toPre o hkl α : FormH1 o hkl) := by rfl

omit [BoundarylessManifold (𝓡 m) M] [T2Space M] in
@[simp]
theorem inner_ofSmoothL2 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α β : SmoothForm (𝓡 m) M ℝ k) :
    ⟪ofSmoothL2 o hkl α, ofSmoothL2 o hkl β⟫_ℝ =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) (β.val x) • riemannianVolumeForm o x) := by
  exact (UniformSpace.Completion.inner_coe _ _).trans (PreFormL2.inner_toPre o hkl α β)

omit [BoundarylessManifold (𝓡 m) M] [T2Space M] in
theorem norm_ofSmoothL2_sq (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (α : SmoothForm (𝓡 m) M ℝ k) :
    ‖ofSmoothL2 o hkl α‖ ^ 2 =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) (α.val x) • riemannianVolumeForm o x) := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmoothL2]

@[simp]
theorem inner_ofSmoothH1 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α β : SmoothForm (𝓡 m) M ℝ k) :
    ⟪ofSmoothH1 o hkl α, ofSmoothH1 o hkl β⟫_ℝ =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) (β.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.hodgeLaplacian o hkl α).val x) (β.val x) • riemannianVolumeForm o x) := by
  exact (UniformSpace.Completion.inner_coe _ _).trans (PreFormH1.inner_toPre o hkl α β)

theorem norm_ofSmoothH1_sq (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (α : SmoothForm (𝓡 m) M ℝ k) :
    ‖ofSmoothH1 o hkl α‖ ^ 2 =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) (α.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.hodgeLaplacian o hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmoothH1]

omit [BoundarylessManifold (𝓡 m) M] [T2Space M] in
theorem denseRange_ofSmoothL2 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) : DenseRange (ofSmoothL2 o hkl) :=
  UniformSpace.Completion.denseRange_coe.comp (PreFormL2.toPre o hkl).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem denseRange_ofSmoothH1 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) : DenseRange (ofSmoothH1 o hkl) :=
  UniformSpace.Completion.denseRange_coe.comp (PreFormH1.toPre o hkl).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

omit [BoundarylessManifold (𝓡 m) M] [T2Space M] in
@[elab_as_elim]
theorem induction_on_L2 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ} {hkl : k + l = m}
    {P : FormL2 o hkl → Prop} (w : FormL2 o hkl) (hP : IsClosed {w | P w})
    (h : ∀ α : SmoothForm (𝓡 m) M ℝ k, P (ofSmoothL2 o hkl α)) : P w :=
  (denseRange_ofSmoothL2 o hkl).induction_on w hP h

@[elab_as_elim]
theorem induction_on_H1 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ} {hkl : k + l = m}
    {P : FormH1 o hkl → Prop} (w : FormH1 o hkl) (hP : IsClosed {w | P w})
    (h : ∀ α : SmoothForm (𝓡 m) M ℝ k, P (ofSmoothH1 o hkl α)) : P w :=
  (denseRange_ofSmoothH1 o hkl).induction_on w hP h

/-- Pre-completion contractive map `PreFormH1 → FormL2`. -/
private def preToL2 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    PreFormH1 o hkl →L[ℝ] FormL2 o hkl :=
  LinearMap.mkContinuous
    (ofSmoothL2 o hkl ∘ₗ (PreFormH1.ofPre o hkl).toLinearMap) 1 fun u ↦ by
      obtain ⟨α, rfl⟩ := (PreFormH1.toPre o hkl).surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq (PreFormH1.toPre o hkl α)]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PreFormH1.ofPre_toPre,
        norm_ofSmoothL2_sq, PreFormH1.inner_toPre]
      exact le_add_of_nonneg_right
        (SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl
          (by simp [compactlySupportedForms_eq_top]))

/-- The continuous inclusion `toL2 : FormH1 o hkl →L[ℝ] FormL2 o hkl`. -/
def toL2 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    FormH1 o hkl →L[ℝ] FormL2 o hkl :=
  (preToL2 o hkl).fromCompletion

@[simp]
theorem toL2_ofSmoothH1 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    toL2 o hkl (ofSmoothH1 o hkl α) = ofSmoothL2 o hkl α := by
  exact ContinuousLinearMap.fromCompletion_apply_coe (preToL2 o hkl) (PreFormH1.toPre o hkl α)

/-- The continuous Dirichlet bilinear form `D(w, v) = ⟪w, v⟫_{H¹} - ⟪toL2 w, toL2 v⟫_{L²}`
on `FormH1 o hkl`. -/
def dirichletForm (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    FormH1 o hkl →L[ℝ] FormH1 o hkl →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (toL2 o hkl) (toL2 o hkl)

theorem dirichletForm_apply (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (w v : FormH1 o hkl) :
    dirichletForm o hkl w v = ⟪w, v⟫_ℝ - ⟪toL2 o hkl w, toL2 o hkl v⟫_ℝ := by rfl

@[simp]
theorem dirichletForm_ofSmoothH1 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (α β : SmoothForm (𝓡 m) M ℝ k) :
    dirichletForm o hkl (ofSmoothH1 o hkl α) (ofSmoothH1 o hkl β) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.hodgeLaplacian o hkl α).val x) (β.val x) • riemannianVolumeForm o x) := by
  rw [dirichletForm_apply, inner_ofSmoothH1, toL2_ofSmoothH1, toL2_ofSmoothH1, inner_ofSmoothL2,
    add_sub_cancel_left]

theorem norm_sq_eq_dirichletForm_add (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (w : FormH1 o hkl) :
    ‖w‖ ^ 2 = dirichletForm o hkl w w + ‖toL2 o hkl w‖ ^ 2 := by
  rw [dirichletForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem dirichletForm_comm (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (w v : FormH1 o hkl) :
    dirichletForm o hkl w v = dirichletForm o hkl v w := by
  rw [dirichletForm_apply, dirichletForm_apply, real_inner_comm w v,
    real_inner_comm (toL2 o hkl w) (toL2 o hkl v)]

theorem dirichletForm_self_nonneg (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (w : FormH1 o hkl) :
    0 ≤ dirichletForm o hkl w w := by
  have hcont : Continuous fun v : FormH1 o hkl ↦ dirichletForm o hkl v v :=
    (continuous_inner.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_inner.comp ((toL2 o hkl).continuous.prodMk (toL2 o hkl).continuous))
  refine induction_on_H1 w (isClosed_le continuous_const hcont) fun α ↦ ?_
  rw [dirichletForm_ofSmoothH1]
  exact SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl
    (by simp [compactlySupportedForms_eq_top])

/-- Green's identity on `FormH1 o hkl`: testing `w` against a smooth form `φ` in the Dirichlet form
recovers `⟪toL2 w, ofSmoothL2 (Δ φ)⟫`. -/
theorem dirichletForm_ofSmoothH1_right (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) (w : FormH1 o hkl) (φ : SmoothForm (𝓡 m) M ℝ k) :
    dirichletForm o hkl w (ofSmoothH1 o hkl φ) =
      ⟪toL2 o hkl w, ofSmoothL2 o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ := by
  have hcontR : Continuous fun x : FormH1 o hkl ↦
      ⟪toL2 o hkl x, ofSmoothL2 o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ :=
    continuous_inner.comp ((toL2 o hkl).continuous.prodMk continuous_const)
  refine induction_on_H1 w (isClosed_eq
    ((dirichletForm o hkl).flip (ofSmoothH1 o hkl φ)).continuous hcontR) fun α ↦ ?_
  rw [dirichletForm_ofSmoothH1, toL2_ofSmoothH1, inner_ofSmoothL2]
  exact SmoothForm.integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian o hkl α φ
    (.inl (by simp [compactlySupportedForms_eq_top]))

theorem toL2_injective (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    Function.Injective (toL2 o hkl) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hD : ∀ v : FormH1 o hkl, dirichletForm o hkl w v = 0 := fun v ↦ by
    refine induction_on_H1 v (isClosed_eq (dirichletForm o hkl w).continuous continuous_const)
      fun φ ↦ ?_
    rw [dirichletForm_ofSmoothH1_right, hw, inner_zero_left]
  have hnorm : ‖w‖ ^ 2 = 0 := by
    rw [norm_sq_eq_dirichletForm_add, hD w, hw, norm_zero, zero_pow two_ne_zero, add_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

omit [BoundarylessManifold (𝓡 m) M] [T2Space M] in
/-- Smooth `L²` inclusion is injective on `SmoothForm (𝓡 m) M ℝ k`. -/
theorem ofSmoothL2_injective (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) : Function.Injective (ofSmoothL2 o hkl) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  have h0 : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
      (α.val x) (α.val x) • riemannianVolumeForm o x) = 0 := by
    rw [← norm_ofSmoothL2_sq o hkl α, hα, norm_zero, zero_pow two_ne_zero]
  exact (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
    (by simp [compactlySupportedForms_eq_top])).mp h0

end GlobalSpaces

end HodgeSobolev

end TauCeti
