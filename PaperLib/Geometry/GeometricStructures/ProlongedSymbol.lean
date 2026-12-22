module

public import PaperLib.Geometry.GeometricStructures.SpencerDelta
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic.Linarith

/-!
# Jet-Projection Epimorphism Criteria and Prolonged-Symbol Exactness

Jet-projection epimorphism criteria, first and second prolongations of first-order linear PDE
symbols, the prolonged snake-lemma second compatibility isomorphism in dimension 2, and the
planar Euclidean Killing symbol benchmark following D. C. Spencer, *Bull. Amer. Math. Soc.* 75
(1969), 179–239, H. Goldschmidt, *Ann. of Math.* 86 (1967), 246–270, and J.-F. Pommaret,
*Systems of Partial Differential Equations and Lie Pseudogroups* (Gordon and Breach, 1978).

## Main declarations

- `LinearMap.ker_le_ker_of_comp_eq`, `LinearMap.jetKerRestrict`,
  `LinearMap.jetKerRestrictKerEquiv`, `LinearMap.jetProjection_surjective_iff`: jet-projection
  epimorphism criterion over arbitrary rings.
- `LinearMap.prolongSymbol2`, `LinearMap.prolongSymbol3`,
  `LinearMap.ker_prolongSymbol3_eq_bot_of_ker_prolongSymbol2_eq_bot`,
  `LinearMap.surjective_of_ker_prolongSymbol2_eq_bot`, `LinearMap.prolongSymbol2Equiv`,
  `LinearMap.covSymTwoToMultilinearEquiv`, `LinearMap.prolongSymbol3SnakeMap`,
  `LinearMap.prolongSymbol3CokerEquiv`, `LinearMap.finrank_quotient_prolongSymbol3`,
  `LinearMap.finrank_quotient_prolongSymbol3_eq_one`: prolonged symbols and second compatibility.
- `LinearMap.planarKillingSymbol`, `LinearMap.mem_ker_planarKillingSymbol_iff`,
  `LinearMap.mem_ker_planarKillingSymbol_iff_mem_so`, `LinearMap.finrank_ker_planarKillingSymbol`,
  `LinearMap.ker_prolongSymbol2_planarKillingSymbol`, `LinearMap.surjective_planarKillingSymbol`,
  `LinearMap.finrank_quotient_prolongSymbol3_planarKillingSymbol`: planar Euclidean Killing
  benchmark with 1-dimensional kernel $\mathfrak{so}(2)$.

## References

* J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*,
  arXiv:2105.15126 (2021) (source licensed under CC BY 4.0).
-/

section PrivateHelpers

private lemma alternating_fin2_eta {V : Type*} (u : Fin 2 → V) : ![u 0, u 1] = u := by
  funext i; fin_cases i <;> rfl

private lemma snoc_pair_eq_vec3 {V : Type*} (u v w : V) : Fin.snoc ![u, v] w = ![u, v, w] := by
  funext i; fin_cases i <;> rfl

private lemma finrank_alternatingMap_fin {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (k : ℕ) :
    Module.finrank K (AlternatingMap K V W (Fin k)) =
      Nat.choose (Module.finrank K V) k * Module.finrank K W := by
  rw [(exteriorPower.alternatingMapLinearEquiv (R := K) (M := V) (N := W) (n := k)).finrank_eq,
    Module.finrank_linearMap, exteriorPower.finrank_eq]

end PrivateHelpers

public section

namespace LinearMap

section JetProjection

variable {R R₁ R₀ T : Type*} [Ring R] [AddCommGroup R₁] [Module R R₁]
  [AddCommGroup R₀] [Module R R₀] [AddCommGroup T] [Module R T]

/-- When `p₀.comp π = p₁`, the kernel of `π` lies inside `LinearMap.ker p₁`. -/
theorem ker_le_ker_of_comp_eq {p₁ : R₁ →ₗ[R] T} {p₀ : R₀ →ₗ[R] T} {π : R₁ →ₗ[R] R₀}
    (hcomp : p₀.comp π = p₁) : LinearMap.ker π ≤ LinearMap.ker p₁ := by
  intro x hx; rw [LinearMap.mem_ker] at hx ⊢; rw [← hcomp, LinearMap.comp_apply, hx, map_zero]

/-- The induced linear map `π₀ : ker p₁ →ₗ[R] ker p₀` obtained by restricting `π` along
`p₀.comp π = p₁`. -/
def jetKerRestrict (p₁ : R₁ →ₗ[R] T) (p₀ : R₀ →ₗ[R] T) (π : R₁ →ₗ[R] R₀)
    (hcomp : p₀.comp π = p₁) : LinearMap.ker p₁ →ₗ[R] LinearMap.ker p₀ where
  toFun x := ⟨π x.val, by rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hcomp]; exact x.property⟩
  map_add' x y := Subtype.ext (map_add π x.val y.val)
  map_smul' c x := Subtype.ext (map_smul π c x.val)

/-- Definitional unfolding of `LinearMap.jetKerRestrict`. -/
theorem jetKerRestrict_def (p₁ : R₁ →ₗ[R] T) (p₀ : R₀ →ₗ[R] T) (π : R₁ →ₗ[R] R₀)
    (hcomp : p₀.comp π = p₁) (x : LinearMap.ker p₁) :
    (jetKerRestrict p₁ p₀ π hcomp x : R₀) = π x.val := by rfl

/-- Underlying value of `LinearMap.jetKerRestrict`. -/
@[simp, grind =] theorem coe_jetKerRestrict_apply (p₁ : R₁ →ₗ[R] T) (p₀ : R₀ →ₗ[R] T)
    (π : R₁ →ₗ[R] R₀) (hcomp : p₀.comp π = p₁) (x : LinearMap.ker p₁) :
    (jetKerRestrict p₁ p₀ π hcomp x : R₀) = π x.val := by rfl

/-- Canonical `R`-linear equivalence identifying `ker (jetKerRestrict ...)` with `ker π`. -/
def jetKerRestrictKerEquiv (p₁ : R₁ →ₗ[R] T) (p₀ : R₀ →ₗ[R] T) (π : R₁ →ₗ[R] R₀)
    (hcomp : p₀.comp π = p₁) :
    LinearMap.ker (jetKerRestrict p₁ p₀ π hcomp) ≃ₗ[R] LinearMap.ker π where
  toFun x := ⟨x.val.val, by
    have hx := x.property
    rw [LinearMap.mem_ker, Subtype.ext_iff] at hx
    exact hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.val, ker_le_ker_of_comp_eq hcomp y.property⟩, Subtype.ext y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `LinearMap.jetKerRestrictKerEquiv`. -/
theorem jetKerRestrictKerEquiv_def (p₁ : R₁ →ₗ[R] T) (p₀ : R₀ →ₗ[R] T) (π : R₁ →ₗ[R] R₀)
    (hcomp : p₀.comp π = p₁) (x : LinearMap.ker (jetKerRestrict p₁ p₀ π hcomp)) :
    (jetKerRestrictKerEquiv p₁ p₀ π hcomp x : R₁) = x.val.val := by rfl

/-- Underlying value of `LinearMap.jetKerRestrictKerEquiv`. -/
@[simp, grind =] theorem coe_jetKerRestrictKerEquiv_apply (p₁ : R₁ →ₗ[R] T) (p₀ : R₀ →ₗ[R] T)
    (π : R₁ →ₗ[R] R₀) (hcomp : p₀.comp π = p₁)
    (x : LinearMap.ker (jetKerRestrict p₁ p₀ π hcomp)) :
    (jetKerRestrictKerEquiv p₁ p₀ π hcomp x : R₁) = x.val.val := by rfl

/-- Underlying value of `(LinearMap.jetKerRestrictKerEquiv ...).symm`. -/
@[simp, grind =] theorem coe_jetKerRestrictKerEquiv_symm_apply (p₁ : R₁ →ₗ[R] T)
    (p₀ : R₀ →ₗ[R] T) (π : R₁ →ₗ[R] R₀) (hcomp : p₀.comp π = p₁) (y : LinearMap.ker π) :
    (((jetKerRestrictKerEquiv p₁ p₀ π hcomp).symm y : LinearMap.ker p₁) : R₁) = y.val := by rfl

/-- **Jet-projection epimorphism criterion**: for `p₀.comp π = p₁` with `p₀` surjective, `π` is
surjective if and only if both `jetKerRestrict p₁ p₀ π hcomp` and `p₁` are surjective. -/
theorem jetProjection_surjective_iff {p₁ : R₁ →ₗ[R] T} {p₀ : R₀ →ₗ[R] T} {π : R₁ →ₗ[R] R₀}
    (hcomp : p₀.comp π = p₁) (hp₀ : Function.Surjective p₀) :
    Function.Surjective π ↔
      Function.Surjective (jetKerRestrict p₁ p₀ π hcomp) ∧ Function.Surjective p₁ := by
  constructor
  · intro hπ
    refine ⟨fun ⟨y₀, hy₀⟩ ↦ ?_, ?_⟩
    · obtain ⟨x₁, rfl⟩ := hπ y₀
      exact ⟨⟨x₁, by rw [LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply]; exact hy₀⟩, rfl⟩
    · rw [← hcomp, LinearMap.coe_comp]; exact hp₀.comp hπ
  · rintro ⟨hπ₀, hp₁⟩ y₀
    obtain ⟨z₁, hz₁⟩ := hp₁ (p₀ y₀)
    obtain ⟨w₁, hw₁⟩ := hπ₀ ⟨y₀ - π z₁, by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hcomp, hz₁, sub_self]⟩
    refine ⟨w₁.val + z₁, ?_⟩
    rw [map_add, show π w₁.val = y₀ - π z₁ from congrArg Subtype.val hw₁, sub_add_cancel]

end JetProjection

section ProlongedSymbols

section CommRing

variable {K V W F₁ : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup F₁] [Module K F₁]

/-- First prolongation
`prolongSymbol2 σ₁ : symmetricSubmodule K (Fin 2) V W →ₗ[K] (V →ₗ[K] F₁)` of a first-order
symbol map `σ₁ : (V →ₗ[K] W) →ₗ[K] F₁`. -/
def prolongSymbol2 (σ₁ : (V →ₗ[K] W) →ₗ[K] F₁) :
    MultilinearMap.symmetricSubmodule K (Fin 2) V W →ₗ[K] (V →ₗ[K] F₁) :=
  (LinearMap.llcomp K V (V →ₗ[K] W) F₁ σ₁).comp
    ((MultilinearMap.bilinMapEquiv K V W).toLinearMap.comp
      (MultilinearMap.symmetricSubmodule K (Fin 2) V W).subtype)

/-- Definitional unfolding of `LinearMap.prolongSymbol2`. -/
theorem prolongSymbol2_def (σ₁ : (V →ₗ[K] W) →ₗ[K] F₁)
    (B : MultilinearMap.symmetricSubmodule K (Fin 2) V W) :
    prolongSymbol2 σ₁ B = σ₁.comp B.val.toBilinMap := by rfl

/-- Pointwise evaluation of `LinearMap.prolongSymbol2`. -/
@[simp, grind =] theorem prolongSymbol2_apply (σ₁ : (V →ₗ[K] W) →ₗ[K] F₁)
    (B : MultilinearMap.symmetricSubmodule K (Fin 2) V W) (u : V) :
    prolongSymbol2 σ₁ B u = σ₁ (B.val.toBilinMap u) := by rfl

/-- Second prolongation
`prolongSymbol3 σ₁ : symmetricSubmodule K (Fin 3) V W →ₗ[K] symmetricSubmodule K (Fin 2) V F₁`
of a first-order symbol map `σ₁ : (V →ₗ[K] W) →ₗ[K] F₁`. -/
def prolongSymbol3 (σ₁ : (V →ₗ[K] W) →ₗ[K] F₁) :
    MultilinearMap.symmetricSubmodule K (Fin 3) V W →ₗ[K]
      MultilinearMap.symmetricSubmodule K (Fin 2) V F₁ where
  toFun C :=
    ⟨σ₁.compMultilinearMap C.val.curryRight,
      MultilinearMap.mem_symmetricSubmodule_finTwo_iff.mpr fun u v ↦ by
        simp only [compMultilinearMap_apply]; congr 1; ext w
        rw [MultilinearMap.curryRight_apply, MultilinearMap.curryRight_apply,
          snoc_pair_eq_vec3, snoc_pair_eq_vec3]
        exact ((MultilinearMap.mem_symmetricSubmodule_finThree_iff.mp C.property) u v w).1⟩
  map_add' C₁ C₂ := by
    ext m
    change σ₁ (((C₁.val + C₂.val).curryRight) m) =
        σ₁ (C₁.val.curryRight m) + σ₁ (C₂.val.curryRight m)
    have h : (C₁.val + C₂.val).curryRight m = C₁.val.curryRight m + C₂.val.curryRight m := by
        ext w; rfl
    rw [h, map_add]
  map_smul' c C := by
    ext m
    change σ₁ (((c • C.val).curryRight) m) = c • σ₁ (C.val.curryRight m)
    have h : (c • C.val).curryRight m = c • (C.val.curryRight m) := by ext w; rfl
    rw [h, map_smul]

/-- Definitional unfolding of `LinearMap.prolongSymbol3`. -/
theorem prolongSymbol3_def (σ₁ : (V →ₗ[K] W) →ₗ[K] F₁)
    (C : MultilinearMap.symmetricSubmodule K (Fin 3) V W) :
    (prolongSymbol3 σ₁ C).val = σ₁.compMultilinearMap C.val.curryRight := by rfl

/-- Pointwise evaluation of `LinearMap.prolongSymbol3` on `![u, v]`. -/
@[simp, grind =] theorem prolongSymbol3_apply_vec (σ₁ : (V →ₗ[K] W) →ₗ[K] F₁)
    (C : MultilinearMap.symmetricSubmodule K (Fin 3) V W) (u v : V) :
    (prolongSymbol3 σ₁ C).val ![u, v] = σ₁ (C.val.curryRight ![u, v]) := by rfl

/-- Vanishing of `ker (prolongSymbol2 σ₁)` implies vanishing of `ker (prolongSymbol3 σ₁)`. -/
theorem ker_prolongSymbol3_eq_bot_of_ker_prolongSymbol2_eq_bot
    {σ₁ : (V →ₗ[K] W) →ₗ[K] F₁} (h : LinearMap.ker (prolongSymbol2 σ₁) = ⊥) :
    LinearMap.ker (prolongSymbol3 σ₁) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro C hC; rw [LinearMap.mem_ker] at hC
  have hCu : ∀ u : V, (MultilinearMap.covSymTwoEquivLinearSymTwo K V W
      (MultilinearMap.spencerDelta31 K V W C)) u = 0 := fun u ↦ by
    have hmem : (MultilinearMap.covSymTwoEquivLinearSymTwo K V W
        (MultilinearMap.spencerDelta31 K V W C)) u ∈ LinearMap.ker (prolongSymbol2 σ₁) := by
      rw [LinearMap.mem_ker]; ext v
      have h0 : (prolongSymbol3 σ₁ C).val ![u, v] = 0 := by rw [hC]; rfl
      rw [prolongSymbol3_apply_vec] at h0; rw [prolongSymbol2_apply, LinearMap.zero_apply, ← h0]
      congr 1; ext w
      rw [MultilinearMap.toBilinMap_apply, MultilinearMap.curryRight_apply, snoc_pair_eq_vec3,
        MultilinearMap.coe_covSymTwoEquivLinearSymTwo_apply, MultilinearMap.curryLeft_apply,
        MultilinearMap.coe_spencerDelta31_apply]
      rfl
    rwa [h] at hmem
  apply MultilinearMap.spencerDelta31_injective K V W
  apply (MultilinearMap.covSymTwoEquivLinearSymTwo K V W).injective
  ext u m; simp [hCu u]

end CommRing

section ProlongEquiv

variable {K V W F₁ : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup F₁] [Module K F₁]
  [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K F₁]
  {σ₁ : (V →ₗ[K] W) →ₗ[K] F₁}

/-- When `0 < finrank K V`, `ker (prolongSymbol2 σ₁) = ⊥`, and
`finrank (symmetricSubmodule K (Fin 2) V W) = finrank K V * finrank K F₁`, `σ₁` is automatically
surjective. -/
theorem surjective_of_ker_prolongSymbol2_eq_bot (hV : 0 < Module.finrank K V)
    (hker : LinearMap.ker (prolongSymbol2 σ₁) = ⊥)
    (hdim : Module.finrank K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) =
      Module.finrank K V * Module.finrank K F₁) : Function.Surjective σ₁ := by
  have : Module.Finite K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) :=
    MultilinearMap.finite_symmetricSubmodule K V W 2
  let f : MultilinearMap.symmetricSubmodule K (Fin 2) V W →ₗ[K] (V →ₗ[K] LinearMap.range σ₁) :=
    { toFun := fun B ↦
        { toFun := fun u ↦ ⟨prolongSymbol2 σ₁ B u, ⟨B.val.toBilinMap u, rfl⟩⟩
          map_add' := fun u₁ u₂ ↦ Subtype.ext ((prolongSymbol2 σ₁ B).map_add u₁ u₂)
          map_smul' := fun c u ↦ Subtype.ext ((prolongSymbol2 σ₁ B).map_smul c u) }
      map_add' := fun B₁ B₂ ↦ by
        ext u; exact congrArg (fun g ↦ g u) ((prolongSymbol2 σ₁).map_add B₁ B₂)
      map_smul' := fun c B ↦ by
        ext u; exact congrArg (fun g ↦ g u) ((prolongSymbol2 σ₁).map_smul c B) }
  have hfinj : Function.Injective f := fun B₁ B₂ hf ↦
    LinearMap.ker_eq_bot.mp hker (LinearMap.ext fun u ↦
      congrArg Subtype.val (LinearMap.congr_fun hf u))
  have hle := LinearMap.finrank_le_finrank_of_injective hfinj
  rw [hdim, Module.finrank_linearMap] at hle; rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (Nat.le_of_mul_le_mul_left hle hV))

omit [FiniteDimensional K W] [FiniteDimensional K F₁] in
/-- Dimension identity `finrank (symmetricSubmodule K (Fin 2) V W) = finrank (V →ₗ[K] F₁)` from
`hdim`. -/
theorem finrank_symTwo_eq_finrank_linearMap
    (hdim : Module.finrank K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) =
      Module.finrank K V * Module.finrank K F₁) :
    Module.finrank K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) =
      Module.finrank K (V →ₗ[K] F₁) := by
  rw [hdim, Module.finrank_linearMap]

section WithProlongIso

variable (hker : LinearMap.ker (prolongSymbol2 σ₁) = ⊥)
  (hdim : Module.finrank K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) =
    Module.finrank K V * Module.finrank K F₁)

/-- When `ker (prolongSymbol2 σ₁) = ⊥` and
`finrank (symmetricSubmodule K (Fin 2) V W) = finrank K V * finrank K F₁`, `prolongSymbol2 σ₁`
upgrades to a `K`-linear equivalence. -/
noncomputable def prolongSymbol2Equiv :
    MultilinearMap.symmetricSubmodule K (Fin 2) V W ≃ₗ[K] (V →ₗ[K] F₁) :=
  let _ : Module.Finite K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) :=
    MultilinearMap.finite_symmetricSubmodule K V W 2
  (prolongSymbol2 σ₁).linearEquivOfInjective (LinearMap.ker_eq_bot.mp hker)
    (finrank_symTwo_eq_finrank_linearMap hdim)

/-- Definitional unfolding of `LinearMap.prolongSymbol2Equiv`. -/
theorem prolongSymbol2Equiv_def (B : MultilinearMap.symmetricSubmodule K (Fin 2) V W) :
    prolongSymbol2Equiv hker hdim B = prolongSymbol2 σ₁ B := by rfl

/-- Pointwise evaluation of `LinearMap.prolongSymbol2Equiv`. -/
@[simp, grind =] theorem prolongSymbol2Equiv_apply
    (B : MultilinearMap.symmetricSubmodule K (Fin 2) V W) :
    prolongSymbol2Equiv hker hdim B = prolongSymbol2 σ₁ B := by rfl

/-- Tensor-curried equivalence `covSymTwoSubmodule K V W ≃ₗ[K] MultilinearMap K (Fin 2 → V) F₁`
induced by `prolongSymbol2Equiv`. -/
noncomputable def covSymTwoToMultilinearEquiv :
    MultilinearMap.covSymTwoSubmodule K V W ≃ₗ[K]
      MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) F₁ :=
  (MultilinearMap.covSymTwoEquivLinearSymTwo K V W).trans <|
    (LinearEquiv.arrowCongr (LinearEquiv.refl K V) (prolongSymbol2Equiv hker hdim)).trans
      (MultilinearMap.bilinMapEquiv K V F₁).symm

/-- Definitional unfolding of `LinearMap.covSymTwoToMultilinearEquiv`. -/
theorem covSymTwoToMultilinearEquiv_def :
    covSymTwoToMultilinearEquiv hker hdim =
      (MultilinearMap.covSymTwoEquivLinearSymTwo K V W).trans
        ((LinearEquiv.arrowCongr (LinearEquiv.refl K V) (prolongSymbol2Equiv hker hdim)).trans
          (MultilinearMap.bilinMapEquiv K V F₁).symm) := by rfl

/-- Pointwise evaluation of `LinearMap.covSymTwoToMultilinearEquiv` on `![u, v]`. -/
@[simp, grind =] theorem covSymTwoToMultilinearEquiv_apply_vec
    (A : MultilinearMap.covSymTwoSubmodule K V W) (u v : V) :
    covSymTwoToMultilinearEquiv hker hdim A ![u, v] = σ₁ (A.val.curryRight ![u, v]) := by
  simp only [covSymTwoToMultilinearEquiv, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply, prolongSymbol2Equiv_apply,
    MultilinearMap.bilinMapEquiv_symm_apply, LinearMap.BilinMap.toMultilinearMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, prolongSymbol2_apply,
    MultilinearMap.coe_covSymTwoEquivLinearSymTwo_apply]
  congr 1; ext w
  rw [MultilinearMap.toBilinMap_apply, MultilinearMap.curryLeft_apply,
    MultilinearMap.curryRight_apply, snoc_pair_eq_vec3]; rfl

private lemma prolongSymbol3_comm_top (C : MultilinearMap.symmetricSubmodule K (Fin 3) V W) :
    covSymTwoToMultilinearEquiv hker hdim (MultilinearMap.spencerDelta31 K V W C) =
      (prolongSymbol3 σ₁ C).val := by
  ext m
  rw [← alternating_fin2_eta m, covSymTwoToMultilinearEquiv_apply_vec, prolongSymbol3_apply_vec,
    MultilinearMap.coe_spencerDelta31_apply]

private lemma prolongSymbol3_comm_bot (A : MultilinearMap.covSymTwoSubmodule K V W)
    (m : Fin 2 → V) :
    σ₁ ((MultilinearMap.skewTwoCovOneEquivAltLinear K V W
      (MultilinearMap.spencerDelta32 K V W A)) m) =
      MultilinearMap.spencerDelta2Vec K V F₁ (covSymTwoToMultilinearEquiv hker hdim A) m := by
  rw [← alternating_fin2_eta m, MultilinearMap.spencerDelta2Vec_apply_vec,
    covSymTwoToMultilinearEquiv_apply_vec, covSymTwoToMultilinearEquiv_apply_vec, ← map_sub]
  congr 1; ext w
  rw [MultilinearMap.skewTwoCovOneEquivAltLinear_apply, LinearMap.sub_apply,
    MultilinearMap.curryRight_apply, MultilinearMap.curryRight_apply,
    MultilinearMap.curryRight_apply, snoc_pair_eq_vec3, snoc_pair_eq_vec3,
    MultilinearMap.spencerDelta32_apply_vec]

/-- Kernel membership showing the prolonged snake map lands in `LinearMap.ker σ₁`. -/
theorem prolongSymbol3_snake_mem_ker
    (Q : MultilinearMap.symmetricSubmodule K (Fin 2) V F₁) (m : Fin 2 → V) :
    (MultilinearMap.skewTwoCovOneEquivAltLinear K V W
      (MultilinearMap.spencerDelta32 K V W
        ((covSymTwoToMultilinearEquiv hker hdim).symm Q.val))) m ∈ LinearMap.ker σ₁ := by
  rw [LinearMap.mem_ker, prolongSymbol3_comm_bot hker hdim, LinearEquiv.apply_symm_apply]
  have hQ : Q.val ∈ LinearMap.ker (MultilinearMap.spencerDelta2Vec K V F₁) := by
    rw [MultilinearMap.ker_spencerDelta2Vec_eq_symmetricSubmodule]; exact Q.property
  rw [LinearMap.mem_ker.mp hQ, zero_apply]

/-- Connecting homomorphism
`symmetricSubmodule K (Fin 2) V F₁ →ₗ[K] AlternatingMap K V (ker σ₁) (Fin 2)` of the prolonged
Spencer diagram. -/
noncomputable def prolongSymbol3SnakeMap :
    MultilinearMap.symmetricSubmodule K (Fin 2) V F₁ →ₗ[K]
      AlternatingMap K V (LinearMap.ker σ₁) (Fin 2) where
  toFun Q :=
    let Ω := MultilinearMap.skewTwoCovOneEquivAltLinear K V W
      (MultilinearMap.spencerDelta32 K V W ((covSymTwoToMultilinearEquiv hker hdim).symm Q.val))
    { toFun := fun m ↦ ⟨Ω m, prolongSymbol3_snake_mem_ker hker hdim Q m⟩
      map_update_add' := fun m i x y ↦ Subtype.ext (Ω.map_update_add m i x y)
      map_update_smul' := fun m i c x ↦ Subtype.ext (Ω.map_update_smul m i c x)
      map_eq_zero_of_eq' := fun m i j hm hij ↦ Subtype.ext (Ω.map_eq_zero_of_eq m hm hij) }
  map_add' Q₁ Q₂ := by
    ext m w
    change (MultilinearMap.skewTwoCovOneEquivAltLinear K V W
      (MultilinearMap.spencerDelta32 K V W
        ((covSymTwoToMultilinearEquiv hker hdim).symm (Q₁ + Q₂).val)) m) w = _
    rw [Submodule.coe_add, map_add, map_add, map_add, add_apply, LinearMap.add_apply]; rfl
  map_smul' c Q := by
    ext m w
    change (MultilinearMap.skewTwoCovOneEquivAltLinear K V W
      (MultilinearMap.spencerDelta32 K V W
        ((covSymTwoToMultilinearEquiv hker hdim).symm (c • Q).val)) m) w = _
    rw [SetLike.val_smul, map_smul, map_smul, map_smul, smul_apply, LinearMap.smul_apply]; rfl

/-- Underlying linear map of `prolongSymbol3SnakeMap hker hdim Q m`. -/
@[simp, grind =] theorem coe_prolongSymbol3SnakeMap_apply
    (Q : MultilinearMap.symmetricSubmodule K (Fin 2) V F₁) (m : Fin 2 → V) :
    (prolongSymbol3SnakeMap hker hdim Q m : V →ₗ[K] W) =
      MultilinearMap.skewTwoCovOneEquivAltLinear K V W
        (MultilinearMap.spencerDelta32 K V W
          ((covSymTwoToMultilinearEquiv hker hdim).symm Q.val)) m := by rfl

/-- The kernel of `prolongSymbol3SnakeMap hker hdim` equals
`LinearMap.range (prolongSymbol3 σ₁)`. -/
theorem ker_prolongSymbol3SnakeMap :
    LinearMap.ker (prolongSymbol3SnakeMap hker hdim) = LinearMap.range (prolongSymbol3 σ₁) := by
  let Φ₂ := covSymTwoToMultilinearEquiv hker hdim
  ext Q; rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hQ
    have hΩ : MultilinearMap.spencerDelta32 K V W (Φ₂.symm Q.val) = 0 := by
      apply (MultilinearMap.skewTwoCovOneEquivAltLinear K V W).injective
      ext m w
      have hm := congrArg (fun f : AlternatingMap K V (LinearMap.ker σ₁) (Fin 2) ↦ (f m).val w) hQ
      rw [coe_prolongSymbol3SnakeMap_apply] at hm; simpa using hm
    have hmem : Φ₂.symm Q.val ∈ LinearMap.range (MultilinearMap.spencerDelta31 K V W) := by
      rw [MultilinearMap.range_spencerDelta31_eq_ker_spencerDelta32]; exact hΩ
    obtain ⟨C, hC⟩ := hmem
    exact ⟨C, Subtype.ext (by rw [← prolongSymbol3_comm_top hker hdim C, hC, Φ₂.apply_symm_apply])⟩
  · rintro ⟨C, rfl⟩
    have hsymm : Φ₂.symm (prolongSymbol3 σ₁ C).val = MultilinearMap.spencerDelta31 K V W C :=
      Φ₂.injective (by rw [Φ₂.apply_symm_apply, prolongSymbol3_comm_top hker hdim C])
    have h0 : MultilinearMap.spencerDelta32 K V W (Φ₂.symm (prolongSymbol3 σ₁ C).val) = 0 := by
      rw [hsymm, ← LinearMap.mem_ker, ← MultilinearMap.range_spencerDelta31_eq_ker_spencerDelta32]
      exact ⟨C, rfl⟩
    ext m w; rw [coe_prolongSymbol3SnakeMap_apply, h0, map_zero, zero_apply]; rfl

/-- In dimension `finrank K V = 2` over a characteristic-zero field, `prolongSymbol3SnakeMap` is
surjective. -/
theorem surjective_prolongSymbol3SnakeMap [CharZero K] (hV : Module.finrank K V = 2) :
    Function.Surjective (prolongSymbol3SnakeMap hker hdim) := by
  let Φ₂ := covSymTwoToMultilinearEquiv hker hdim
  intro ω
  let Ω : AlternatingMap K V (V →ₗ[K] W) (Fin 2) := (LinearMap.ker σ₁).subtype.compAlternatingMap ω
  let R := (MultilinearMap.skewTwoCovOneEquivAltLinear K V W).symm Ω
  have hRtop : R ∈ LinearMap.range (MultilinearMap.spencerDelta32 K V W) := by
    rw [MultilinearMap.range_spencerDelta32_eq_ker_spencerDelta33,
      ← MultilinearMap.algCurvatureSubmodule_def,
      MultilinearMap.algCurvatureSubmodule_eq_top_of_finrank_eq_two K V W hV]; trivial
  obtain ⟨A, hA⟩ := hRtop
  have hΦA : Φ₂ A ∈ MultilinearMap.symmetricSubmodule K (Fin 2) V F₁ := by
    rw [← MultilinearMap.ker_spencerDelta2Vec_eq_symmetricSubmodule, LinearMap.mem_ker]
    ext m; rw [← prolongSymbol3_comm_bot hker hdim A m, hA]
    change σ₁ ((MultilinearMap.skewTwoCovOneEquivAltLinear K V W R) m) = 0
    rw [LinearEquiv.apply_symm_apply]; exact (ω m).property
  refine ⟨⟨Φ₂ A, hΦA⟩, ?_⟩
  ext m w; rw [coe_prolongSymbol3SnakeMap_apply]
  change (MultilinearMap.skewTwoCovOneEquivAltLinear K V W
    (MultilinearMap.spencerDelta32 K V W (Φ₂.symm (Φ₂ A))) m) w = (ω m).val w
  rw [Φ₂.symm_apply_apply, hA, LinearEquiv.apply_symm_apply]; rfl

end WithProlongIso

/-- **Snake-lemma second compatibility isomorphism** in dimension `finrank K V = 2` when the
prolonged second symbol is an isomorphism: the cokernel of `prolongSymbol3 σ₁` is canonically
`K`-linearly isomorphic to `AlternatingMap K V (LinearMap.ker σ₁) (Fin 2)`. -/
noncomputable def prolongSymbol3CokerEquiv [CharZero K] (hV : Module.finrank K V = 2)
    (hker : LinearMap.ker (prolongSymbol2 σ₁) = ⊥)
    (hdim : Module.finrank K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) =
      Module.finrank K V * Module.finrank K F₁) :
    (MultilinearMap.symmetricSubmodule K (Fin 2) V F₁ ⧸ LinearMap.range (prolongSymbol3 σ₁)) ≃ₗ[K]
      AlternatingMap K V (LinearMap.ker σ₁) (Fin 2) :=
  (Submodule.quotEquivOfEq _ _ (ker_prolongSymbol3SnakeMap hker hdim).symm).trans
    ((prolongSymbol3SnakeMap hker hdim).quotKerEquivOfSurjective
      (surjective_prolongSymbol3SnakeMap hker hdim hV))

/-- Under the hypotheses of `prolongSymbol3CokerEquiv`, the compatibility cokernel
`symmetricSubmodule K (Fin 2) V F₁ ⧸ range (prolongSymbol3 σ₁)` has `K`-dimension
`finrank K (ker σ₁)`. -/
theorem finrank_quotient_prolongSymbol3 [CharZero K] (hV : Module.finrank K V = 2)
    (hker : LinearMap.ker (prolongSymbol2 σ₁) = ⊥)
    (hdim : Module.finrank K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) =
      Module.finrank K V * Module.finrank K F₁) :
    Module.finrank K
        (MultilinearMap.symmetricSubmodule K (Fin 2) V F₁ ⧸ LinearMap.range (prolongSymbol3 σ₁)) =
      Module.finrank K (LinearMap.ker σ₁) := by
  rw [(prolongSymbol3CokerEquiv hV hker hdim).finrank_eq, finrank_alternatingMap_fin 2, hV]; simp

/-- When `finrank K V = 2`, `finrank K W = 2`, `finrank K F₁ = 3`, and
`ker (prolongSymbol2 σ₁) = ⊥`, the compatibility space
`symmetricSubmodule K (Fin 2) V F₁ ⧸ range (prolongSymbol3 σ₁)` has dimension `1`. -/
theorem finrank_quotient_prolongSymbol3_eq_one [CharZero K]
    (hV : Module.finrank K V = 2) (hW : Module.finrank K W = 2) (hF₁ : Module.finrank K F₁ = 3)
    (hker : LinearMap.ker (prolongSymbol2 σ₁) = ⊥) :
    Module.finrank K
        (MultilinearMap.symmetricSubmodule K (Fin 2) V F₁ ⧸ LinearMap.range (prolongSymbol3 σ₁)) =
      1 := by
  have hdim : Module.finrank K (MultilinearMap.symmetricSubmodule K (Fin 2) V W) =
      Module.finrank K V * Module.finrank K F₁ := by
    rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, hV, hW, hF₁]; decide
  have hsurj : Function.Surjective σ₁ :=
    surjective_of_ker_prolongSymbol2_eq_bot (by omega) hker hdim
  rw [finrank_quotient_prolongSymbol3 hV hker hdim]
  have hrn := LinearMap.finrank_range_add_finrank_ker σ₁
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap, hV, hW, hF₁] at hrn
  omega

end ProlongEquiv

section PlanarBenchmark

/-- Concrete planar Killing symbol `((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 3 → ℝ)` sending `f`
to `![f e₀ 0, f e₁ 1, f e₀ 1 + f e₁ 0]`, whose kernel is `𝔰𝔬(2)`. -/
def planarKillingSymbol : ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun f := ![f (Pi.single 0 1) 0, f (Pi.single 1 1) 1,
    f (Pi.single 0 1) 1 + f (Pi.single 1 1) 0]
  map_add' f g := by
    ext i; fin_cases i
    · simp
    · simp
    · simp; abel
  map_smul' c f := by ext i; fin_cases i <;> simp [mul_add]

/-- Definitional unfolding of `LinearMap.planarKillingSymbol`. -/
theorem planarKillingSymbol_def (f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    planarKillingSymbol f =
      ![f (Pi.single 0 1) 0, f (Pi.single 1 1) 1,
        f (Pi.single 0 1) 1 + f (Pi.single 1 1) 0] := by rfl

/-- Pointwise evaluation of `LinearMap.planarKillingSymbol`. -/
@[simp, grind =] theorem planarKillingSymbol_apply (f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    planarKillingSymbol f =
      ![f (Pi.single 0 1) 0, f (Pi.single 1 1) 1,
        f (Pi.single 0 1) 1 + f (Pi.single 1 1) 0] := by rfl

/-- Characterization of `LinearMap.ker planarKillingSymbol`: `f` lies in `ker planarKillingSymbol`
iff its diagonal entries vanish and its off-diagonal entries sum to zero. -/
theorem mem_ker_planarKillingSymbol_iff (f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    f ∈ LinearMap.ker planarKillingSymbol ↔
      f (Pi.single 0 1) 0 = 0 ∧ f (Pi.single 1 1) 1 = 0 ∧
        f (Pi.single 0 1) 1 + f (Pi.single 1 1) 0 = 0 := by
  rw [LinearMap.mem_ker, planarKillingSymbol_apply]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> assumption

/-- Identification of `LinearMap.ker planarKillingSymbol` with `LieAlgebra.Orthogonal.so (Fin 2) ℝ`:
`f ∈ ker planarKillingSymbol` iff its standard-basis matrix is skew-symmetric. -/
theorem mem_ker_planarKillingSymbol_iff_mem_so (f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    f ∈ LinearMap.ker planarKillingSymbol ↔
      LinearMap.toMatrix' f ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ := by
  rw [mem_ker_planarKillingSymbol_iff, LieAlgebra.Orthogonal.mem_so, ← Matrix.ext_iff]
  simp only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix'_apply,
    Fin.forall_fin_two]
  constructor
  · rintro ⟨h00, h11, h01⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h00, h01⟩, ⟨_, h11⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The first prolongation of `LinearMap.planarKillingSymbol` has trivial kernel. -/
theorem ker_prolongSymbol2_planarKillingSymbol :
    LinearMap.ker (prolongSymbol2 planarKillingSymbol) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro B hB; rw [LinearMap.mem_ker] at hB
  let e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  have he0 : Pi.single (0 : Fin 2) (1 : ℝ) = e 0 := by ext i; simp [e]
  have he1 : Pi.single (1 : Fin 2) (1 : ℝ) = e 1 := by ext i; simp [e]
  have hp : ∀ u : Fin 2 → ℝ, ∀ k : Fin 3, prolongSymbol2 planarKillingSymbol B u k = 0 :=
    fun u k ↦ by rw [hB]; rfl
  have h00 := hp (e 0) 0; have h01 := hp (e 0) 1; have h02 := hp (e 0) 2
  have h10 := hp (e 1) 0; have h11 := hp (e 1) 1; have h12 := hp (e 1) 2
  simp only [prolongSymbol2_apply, planarKillingSymbol_apply, he0, he1,
    MultilinearMap.toBilinMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h00 h01 h02 h10 h11 h12
  have hs0 : B.val ![e 0, e 1] 0 = B.val ![e 1, e 0] 0 :=
    congrFun ((MultilinearMap.mem_symmetricSubmodule_finTwo_iff.mp B.property) (e 0) (e 1)) 0
  have hs1 : B.val ![e 0, e 1] 1 = B.val ![e 1, e 0] 1 :=
    congrFun ((MultilinearMap.mem_symmetricSubmodule_finTwo_iff.mp B.property) (e 0) (e 1)) 1
  apply Subtype.ext
  refine Module.Basis.ext_multilinear (fun _ : Fin 2 ↦ e) fun idx ↦ ?_
  have hidx : (fun s : Fin 2 ↦ e (idx s)) = ![e (idx 0), e (idx 1)] := by
    funext s; fin_cases s <;> rfl
  rw [hidx, ZeroMemClass.coe_zero, zero_apply]; ext r; rw [Pi.zero_apply]
  generalize idx 0 = i0, idx 1 = i1
  fin_cases i0 <;> fin_cases i1 <;> fin_cases r <;> dsimp <;> linarith

/-- The concrete planar Killing symbol `planarKillingSymbol` is surjective onto `Fin 3 → ℝ`. -/
theorem surjective_planarKillingSymbol : Function.Surjective planarKillingSymbol := by
  have hV : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  have hF₁ : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  refine surjective_of_ker_prolongSymbol2_eq_bot (by omega)
    ker_prolongSymbol2_planarKillingSymbol ?_
  rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, hV, hF₁]; decide

/-- The kernel `LinearMap.ker planarKillingSymbol` ($\mathfrak{so}(2)$) is $1$-dimensional. -/
theorem finrank_ker_planarKillingSymbol :
    Module.finrank ℝ (LinearMap.ker planarKillingSymbol) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker planarKillingSymbol
  rw [LinearMap.range_eq_top.mpr surjective_planarKillingSymbol, finrank_top,
    Module.finrank_linearMap, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  omega

/-- For `planarKillingSymbol`, the second compatibility cokernel has dimension `1`. -/
theorem finrank_quotient_prolongSymbol3_planarKillingSymbol :
    Module.finrank ℝ
      (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ) ⧸
        LinearMap.range (prolongSymbol3 planarKillingSymbol)) = 1 :=
  finrank_quotient_prolongSymbol3_eq_one
    (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ)
    ker_prolongSymbol2_planarKillingSymbol

end PlanarBenchmark

end ProlongedSymbols

end LinearMap
