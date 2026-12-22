module

public import PaperLib.Algebra.Lie.LocalMaps
public import Mathlib.Algebra.Lie.Killing

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.Weights.Sl2System
import TauCeti.Algebra.Lie.Weights.String

/-!
# Local Derivations on Finite-Dimensional Semisimple Lie Algebras

This module proves that over any algebraically closed field `K` of characteristic zero, every local
Lie derivation on a finite-dimensional Killing (in particular, finite-dimensional semisimple) Lie
algebra `L` is an inner global Lie derivation, so `L` admits no proper local Lie derivations.

The proof follows Ayupov and Kudaybergenov (2016), Theorem 3.1, using Cartan subalgebras, the root
space decomposition, root strings, bases of root systems, and inner automorphisms `exp (ad e_α)`:

1. Subtract an inner derivation `ad b₀` supported on the root spaces so that the modified local
   derivation `Δ₁` vanishes on a Cartan subalgebra `H`.
2. Using finite root strings and local agreement with inner derivations at `w + e_α`, show that
   every local derivation vanishing on `H` preserves each root space `L_α`, so `Δ₁ e_α = λ_α e_α`.
3. Evaluate `Δ₁` on a sum of simple root vectors to match `λ_α = α(u₀)` on a base of the root
   system and subtract `ad u₀` to obtain `Δ₂` vanishing on `H` and all simple root spaces.
4. Show `μ_{-β} = -μ_β` on opposite root pairs and propagate vanishing along simple root additions
   via conjugation by `exp (ad e_α)`, concluding `Δ₂ = 0` by induction on root height.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `LieDerivation.IsLocalDerivation.exists_eq_ad_of_isKilling`: every local Lie derivation on a
  finite-dimensional Killing Lie algebra over an algebraically closed field of characteristic zero
  is an inner derivation `ad K L a`.
* `LieDerivation.IsLocalDerivation.exists_lieDerivation_of_isKilling`: every such local Lie
  derivation is a global Lie derivation.
* `LieDerivation.not_isProperLocalDerivation_of_isKilling`: no proper local Lie derivations exist
  on such a Killing Lie algebra.
* `LieDerivation.IsLocalDerivation.exists_eq_ad_of_isSemisimple`,
  `LieDerivation.IsLocalDerivation.exists_lieDerivation_of_isSemisimple`,
  `LieDerivation.not_isProperLocalDerivation_of_isSemisimple`: the corresponding results for
  finite-dimensional semisimple Lie algebras.

## References

* Sh. A. Ayupov and K. K. Kudaybergenov, *Local derivations on finite-dimensional Lie algebras*,
  Linear Algebra and its Applications 493 (2016), 381–398, Theorem 3.1.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer, 1972.
* Ivan Kaygorodov, Karimbergen Kudaybergenov, Inomjon Yuldashev, *Local derivations of
  semisimple Leibniz algebras*, arXiv:2202.00305 (2022) (source licensed under CC0 1.0).
-/

public section

namespace LieDerivation

open LieAlgebra LieModule TauCeti

section Helpers

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

private lemma dual_eq_smul_of_ker_le {V : Type*} [AddCommGroup V] [Module K V]
    {f g : V →ₗ[K] K} (hf : f ≠ 0) (hle : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ γ : K, g = γ • f := by
  have hx : ∃ x : V, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hx
  refine ⟨g x * (f x)⁻¹, LinearMap.ext fun y ↦ ?_⟩
  have hker : y - (f y * (f x)⁻¹) • x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one,
      sub_self]
  have hg := LinearMap.mem_ker.mp (hle hker)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hg
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hg]
  ring

omit [CharZero K] in
private lemma exists_lie_eq_of_isLocalDerivation [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) (x : L) :
    ∃ a : L, Δ x = ⁅a, x⁆ := by
  obtain ⟨D, hD⟩ := (isLocalDerivation_iff.mp hΔ) x
  obtain ⟨a, rfl⟩ := LieDerivation.IsKilling.exists_eq_ad D
  exact ⟨a, by simpa using hD⟩

omit [CharZero K] in
private lemma sum_isNonZero_eq_sum_root [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [DecidablePred fun χ : Weight K H L ↦ ¬ χ.IsZero]
    {M : Type*} [AddCommMonoid M] (f : Weight K H L → M) :
    (∑ χ : Weight K H L with ¬ χ.IsZero, f χ) = ∑ α : H.root, f α.val := by
  rw [Finset.sum_coe_sort H.root]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext χ
  simp [LieSubalgebra.root, Weight.IsNonZero]

end Helpers

section WeightSpaceProjections

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

private abbrev rootSubmodule (χ : Weight K H L) : Submodule K L :=
  (rootSpace H χ).toSubmodule

variable [DecidableEq (Weight K H L)]

private lemma sum_homogeneousComponent_rootSpace
    [DirectSum.Decomposition (rootSubmodule H)] (x : L) :
    ∑ χ : Weight K H L, homogeneousComponent (rootSubmodule H) χ x = x := by
  classical
  have hsum := DirectSum.sum_support_decompose (rootSubmodule H) x
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · simpa only [homogeneousComponent_apply] using hsum
  · intro χ _ hχ
    rw [DFinsupp.notMem_support_iff] at hχ
    rw [homogeneousComponent_apply, hχ, ZeroMemClass.coe_zero]

omit [FiniteDimensional K L] in
private lemma homogeneousComponent_eq_zero_of_mem_rootSpace_ne
    [DirectSum.Decomposition (rootSubmodule H)] {f : H → K} {χ : Weight K H L} {z : L}
    (hz : z ∈ rootSpace H f) (hf : f ≠ χ) :
    homogeneousComponent (rootSubmodule H) χ z = 0 := by
  by_cases hbot : rootSpace H f = ⊥
  · rw [hbot, LieSubmodule.mem_bot] at hz
    rw [hz, map_zero]
  · let ψ : Weight K H L := ⟨f, hbot⟩
    have hne : ψ ≠ χ := fun h ↦ hf (congrArg (fun ω : Weight K H L ↦ (ω : H → K)) h)
    have hz' : z ∈ rootSubmodule H ψ := hz
    exact homogeneousComponent_apply_of_mem_ne (rootSubmodule H) hz' hne

private lemma homogeneousComponent_lie_of_mem_rootSpace
    [DirectSum.Decomposition (rootSubmodule H)] [DecidableEq (H → K)]
    {f : H → K} (χ : Weight K H L) (a : L) {b : L} (hb : b ∈ rootSpace H f) :
    homogeneousComponent (rootSubmodule H) χ ⁅a, b⁆ =
      ∑ β : Weight K H L,
        if (β : H → K) + f = χ then
          ⁅homogeneousComponent (rootSubmodule H) β a, b⁆
        else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent_rootSpace H a, sum_lie]
  rw [map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hmem : ⁅homogeneousComponent (rootSubmodule H) β a, b⁆ ∈
      rootSpace H ((β : H → K) + f) :=
    lie_mem_genWeightSpace_of_mem_genWeightSpace
      (homogeneousComponent_mem (rootSubmodule H) β a) hb
  split_ifs with hadd
  · have hmem' : ⁅homogeneousComponent (rootSubmodule H) β a, b⁆ ∈ rootSubmodule H χ := by
      change _ ∈ (rootSpace H (χ : H → K)).toSubmodule
      rwa [← hadd]
    exact homogeneousComponent_apply_of_mem (rootSubmodule H) hmem'
  · exact homogeneousComponent_eq_zero_of_mem_rootSpace_ne H hmem hadd

private lemma homogeneousComponent_lie_eq_zero_of_rootSpace_sub_eq_bot
    [DirectSum.Decomposition (rootSubmodule H)] {f : H → K} (χ : Weight K H L) (a : L)
    {b : L} (hb : b ∈ rootSpace H f) (hbot : rootSpace H ((χ : H → K) - f) = ⊥) :
    homogeneousComponent (rootSubmodule H) χ ⁅a, b⁆ = 0 := by
  classical
  rw [homogeneousComponent_lie_of_mem_rootSpace H χ a hb]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  split_ifs with h
  · exfalso
    apply β.genWeightSpace_ne_bot
    have hsub : (β : H → K) = (χ : H → K) - f := eq_sub_of_add_eq h
    rwa [← hsub] at hbot
  · rfl

private lemma homogeneousComponent_lie_eq_of_add_eq
    [DirectSum.Decomposition (rootSubmodule H)] {f : H → K} (χ β : Weight K H L) (a : L)
    {b : L} (hb : b ∈ rootSpace H f) (hadd : (β : H → K) + f = χ) :
    homogeneousComponent (rootSubmodule H) χ ⁅a, b⁆ =
      ⁅homogeneousComponent (rootSubmodule H) β a, b⁆ := by
  classical
  rw [homogeneousComponent_lie_of_mem_rootSpace H χ a hb]
  rw [Finset.sum_eq_single β]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hadd h
  · intro γ _ hne
    refine ite_eq_right_iff.mpr fun hγ ↦ absurd ?_ hne
    ext h
    have h1 := congrFun hγ h
    have h2 := congrFun hadd h
    simp only [Pi.add_apply] at h1 h2
    exact add_right_cancel (h1.trans h2.symm)
  · intro hmem
    exact absurd (Finset.mem_univ β) hmem

private lemma homogeneousComponent_mem_cartan_of_isZero
    [DirectSum.Decomposition (rootSubmodule H)] {χ : Weight K H L} (hχ : χ.IsZero) (a : L) :
    homogeneousComponent (rootSubmodule H) χ a ∈ H := by
  have hmem := homogeneousComponent_mem (rootSubmodule H) χ a
  change homogeneousComponent (rootSubmodule H) χ a ∈ (rootSpace H χ).toSubmodule at hmem
  rw [TauCeti.toSubmodule_rootSpace_eq_of_isZero hχ] at hmem
  exact hmem

private noncomputable def cartanPart
    [DirectSum.Decomposition (rootSubmodule H)]
    [DecidablePred fun χ : Weight K H L ↦ χ.IsZero] (a : L) : H :=
  ⟨∑ χ : Weight K H L with χ.IsZero, homogeneousComponent (rootSubmodule H) χ a,
    H.sum_mem fun _ hχ ↦
      homogeneousComponent_mem_cartan_of_isZero H (Finset.mem_filter.mp hχ).2 a⟩

private lemma coe_cartanPart [DirectSum.Decomposition (rootSubmodule H)]
    [DecidablePred fun χ : Weight K H L ↦ χ.IsZero] (a : L) :
    (cartanPart H a : L) =
      ∑ χ : Weight K H L with χ.IsZero, homogeneousComponent (rootSubmodule H) χ a :=
  rfl

variable [CharZero K] [LieAlgebra.IsKilling K L] [IsTriangularizable K H L]

private lemma homogeneousComponent_lie_cartan
    [DirectSum.Decomposition (rootSubmodule H)] (χ : Weight K H L) (a : L) (h : H) :
    homogeneousComponent (rootSubmodule H) χ ⁅a, (h : L)⁆ =
      -(χ h) • homogeneousComponent (rootSubmodule H) χ a := by
  have hh : (h : L) ∈ rootSpace H (0 : H → K) := by
    rw [rootSpace_zero_eq K L H, LieSubalgebra.mem_toLieSubmodule]
    exact h.property
  rw [homogeneousComponent_lie_eq_of_add_eq H χ χ a hh (add_zero _)]
  rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module,
    IsKilling.lie_eq_smul_of_mem_rootSpace (homogeneousComponent_mem (rootSubmodule H) χ a) h,
    neg_smul]

private lemma sum_isZero_lie_mem_rootSpace
    [DirectSum.Decomposition (rootSubmodule H)]
    [DecidablePred fun χ : Weight K H L ↦ χ.IsZero] (a : L) {α : H → K} {v : L}
    (hv : v ∈ rootSpace H α) :
    (∑ χ : Weight K H L with χ.IsZero, ⁅homogeneousComponent (rootSubmodule H) χ a, v⁆) =
      α (cartanPart H a) • v := by
  rw [← sum_lie, ← coe_cartanPart H a, ← LieSubalgebra.coe_bracket_of_module]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace hv (cartanPart H a)

end WeightSpaceProjections

section CartanVanishing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

private lemma exists_sub_ad_vanish_on_cartan
    (e : Weight K H L → L) (he : IsSl2System e)
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) :
    ∃ b₀ : L, ∀ h : H, (Δ - (LieDerivation.ad K L b₀ : L →ₗ[K] L)) (h : L) = 0 := by
  classical
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H L).chooseDecomposition
  have hp_zero : ∀ (χ : Weight K H L) (h : H),
      χ h = 0 → homogeneousComponent (rootSubmodule H) χ (Δ (h : L)) = 0 := by
    intro χ h hχ
    obtain ⟨a, ha⟩ := exists_lie_eq_of_isLocalDerivation hΔ (h : L)
    rw [ha, homogeneousComponent_lie_cartan H χ a h, hχ, neg_zero, zero_smul]
  have hex : ∀ (α : H.root) (h : H),
      ∃ c : K, homogeneousComponent (rootSubmodule H) α.val (Δ (h : L)) = c • e α.val := by
    intro α h
    have hmem : homogeneousComponent (rootSubmodule H) α.val (Δ (h : L)) ∈
        K ∙ e α.val := by
      rw [← he.toSubmodule_rootSpace_eq_span α.val (H.isNonZero_coe_root α)]
      exact homogeneousComponent_mem (rootSubmodule H) α.val (Δ (h : L))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  choose μ hμ using hex
  let hμ_lin : ∀ α : H.root, H →ₗ[K] K := fun α ↦
    { toFun := μ α
      map_add' := fun h₁ h₂ ↦ by
        apply smul_left_injective K (he.ne_zero α.val (H.isNonZero_coe_root α))
        dsimp only
        rw [← hμ α (h₁ + h₂), AddMemClass.coe_add, map_add, map_add, hμ α h₁, hμ α h₂,
          add_smul]
      map_smul' := fun r h ↦ by
        apply smul_left_injective K (he.ne_zero α.val (H.isNonZero_coe_root α))
        dsimp only
        rw [← hμ α (r • h), SetLike.val_smul, map_smul, map_smul, hμ α h, smul_smul,
          RingHom.id_apply, smul_eq_mul] }
  have hγ_ex : ∀ α : H.root, ∃ γ : K, hμ_lin α = γ • α.val.toLinear := by
    intro α
    have hne : α.val.toLinear ≠ 0 := Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)
    refine dual_eq_smul_of_ker_le hne fun h hh ↦ ?_
    rw [LinearMap.mem_ker] at hh ⊢
    apply smul_left_injective K (he.ne_zero α.val (H.isNonZero_coe_root α))
    dsimp only [hμ_lin]
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← hμ α h, hp_zero α.val h hh, zero_smul]
  choose γ hγ using hγ_ex
  refine ⟨-∑ α : H.root, γ α • e α.val, fun h ↦ ?_⟩
  rw [LinearMap.sub_apply, sub_eq_zero, LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply]
  calc
    Δ (h : L) = ∑ χ : Weight K H L, homogeneousComponent (rootSubmodule H) χ (Δ (h : L)) :=
        (sum_homogeneousComponent_rootSpace H (Δ (h : L))).symm
    _ = (∑ χ : Weight K H L with χ.IsZero,
          homogeneousComponent (rootSubmodule H) χ (Δ (h : L))) +
        (∑ χ : Weight K H L with ¬ χ.IsZero,
          homogeneousComponent (rootSubmodule H) χ (Δ (h : L))) := by
        rw [Finset.sum_filter_add_sum_filter_not]
    _ = ∑ α : H.root, homogeneousComponent (rootSubmodule H) α.val (Δ (h : L)) := by
        have hz : (∑ χ : Weight K H L with χ.IsZero,
            homogeneousComponent (rootSubmodule H) χ (Δ (h : L))) = 0 := by
          refine Finset.sum_eq_zero fun χ hχ ↦ hp_zero χ h ?_
          have hχ0 : (χ : H → K) = 0 := (Finset.mem_filter.mp hχ).2
          exact congrFun hχ0 h
        rw [hz, zero_add, sum_isNonZero_eq_sum_root]
    _ = ∑ α : H.root, (γ α * α.val h) • e α.val := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hval := LinearMap.congr_fun (hγ α) h
        simp only [hμ_lin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Weight.toLinear_apply] at hval
        rw [hμ α h, hval]
    _ = ⁅-∑ α : H.root, γ α • e α.val, (h : L)⁆ := by
        rw [neg_lie, sum_lie, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [smul_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module,
          IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace α.val) h, smul_neg, neg_neg,
          smul_smul]

end CartanVanishing

section RootSpaceInvariance

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

section

variable [DecidableEq (Weight K H L)]

omit [CharZero K] in
private lemma proj_eq_zero_of_rootSpace_sub_eq_bot
    [DirectSum.Decomposition (rootSubmodule H)]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ)
    (e : Weight K H L → L) (he : IsSl2System e)
    (α : H.root) {χ : Weight K H L}
    (hbot : rootSpace H ((χ : H → K) - α.val) = ⊥) :
    homogeneousComponent (rootSubmodule H) χ (Δ (e α.val)) = 0 := by
  obtain ⟨a₀, ha₀⟩ := exists_lie_eq_of_isLocalDerivation hΔ (e α.val)
  rw [ha₀]
  exact homogeneousComponent_lie_eq_zero_of_rootSpace_sub_eq_bot H χ a₀
    (he.mem_rootSpace α.val) hbot

private lemma proj_neg_eq_zero_of_vanish
    [DirectSum.Decomposition (rootSubmodule H)]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ)
    (e : Weight K H L → L) (he : IsSl2System e) (α : H.root) :
    homogeneousComponent (rootSubmodule H) (-α.val) (Δ (e α.val)) = 0 := by
  apply proj_eq_zero_of_rootSpace_sub_eq_bot H hΔ e he α
  have htwo : ((-α.val : Weight K H L) : H → K) - α.val = 2 • ((-α.val : Weight K H L) : H →
      K) := by
    rw [Weight.coe_neg, two_smul, sub_eq_add_neg]
  rw [htwo]
  exact IsKilling.rootSpace_two_smul (-α.val) (H.isNonZero_coe_root α).neg

private lemma proj_isZero_eq_zero_of_vanish
    [DirectSum.Decomposition (rootSubmodule H)]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) (hH : ∀ h : H, Δ (h : L) = 0)
    (e : Weight K H L → L) (he : IsSl2System e) (α : H.root)
    {χ : Weight K H L} (hχ : χ.IsZero) :
    homogeneousComponent (rootSubmodule H) χ (Δ (e α.val)) = 0 := by
  have hne : (α.val : H → K) ≠ 0 := H.isNonZero_coe_root α
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, α.val h₀ ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have heq : Δ ((h₀ : L) + e α.val) = Δ (e α.val) := by
    rw [map_add, hH h₀, zero_add]
  obtain ⟨a, ha⟩ := exists_lie_eq_of_isLocalDerivation hΔ ((h₀ : L) + e α.val)
  rw [heq, lie_add] at ha
  have ha_neg : homogeneousComponent (rootSubmodule H) (-α.val) a = 0 := by
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) (-α.val)) ha
    rw [proj_neg_eq_zero_of_vanish H hΔ e he α, map_add,
      homogeneousComponent_lie_cartan H (-α.val) a h₀] at hproj
    have hbot : rootSpace H (((-α.val : Weight K H L) : H → K) - α.val) = ⊥ := by
      have htwo : ((-α.val : Weight K H L) : H → K) - α.val =
          2 • ((-α.val : Weight K H L) : H → K) := by
        rw [Weight.coe_neg, two_smul, sub_eq_add_neg]
      rw [htwo]
      exact IsKilling.rootSpace_two_smul (-α.val) (H.isNonZero_coe_root α).neg
    rw [homogeneousComponent_lie_eq_zero_of_rootSpace_sub_eq_bot H (-α.val) a
      (he.mem_rootSpace α.val) hbot, add_zero] at hproj
    have hscal : -((-α.val) h₀) = α.val h₀ := by simp
    rw [hscal] at hproj
    exact smul_eq_zero.mp hproj.symm |>.resolve_left hh₀
  rw [ha, map_add, homogeneousComponent_lie_cartan H χ a h₀]
  have hχ0 : χ h₀ = 0 := congrFun hχ h₀
  rw [hχ0, neg_zero, zero_smul, zero_add]
  have hadd : ((-α.val : Weight K H L) : H → K) + α.val = χ := by
    have hχ' : (χ : H → K) = 0 := hχ
    rw [hχ', Weight.coe_neg, neg_add_cancel]
  rw [homogeneousComponent_lie_eq_of_add_eq H χ (-α.val) a (he.mem_rootSpace α.val) hadd,
    ha_neg, zero_lie]

private lemma proj_root_eq_zero_induction
    [DirectSum.Decomposition (rootSubmodule H)]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) (hH : ∀ h : H, Δ (h : L) = 0)
    (e : Weight K H L → L) (he : IsSl2System e) (α : H.root) :
    ∀ k : ℕ, ∀ γ : H.root, γ.val ≠ α.val → γ.val ≠ -α.val →
      (∀ m : ℕ, k < m → rootSpace H ((γ.val : H → K) - m • (α.val : H → K)) = ⊥) →
      homogeneousComponent (rootSubmodule H) γ.val (Δ (e α.val)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro γ _ _ hbound
    apply proj_eq_zero_of_rootSpace_sub_eq_bot H hΔ e he α
    simpa only [one_smul] using hbound 1 Nat.zero_lt_one
  | succ k ih =>
    intro γ hne1 hne2 hbound
    have hnotle : ¬ LinearMap.ker γ.val.toLinear ≤ LinearMap.ker α.val.toLinear := by
      intro hle
      obtain ⟨c, hc⟩ := dual_eq_smul_of_ker_le
        (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root γ)) hle
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)) hc
      have hsmul : (γ.val : H → K) = c⁻¹ • (α.val : H → K) := by
        funext h
        have hh := LinearMap.congr_fun hc h
        simp only [LinearMap.smul_apply, smul_eq_mul, Weight.toLinear_apply] at hh
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hh, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      rcases IsKilling.eq_neg_or_eq_of_eq_smul α.val γ.val
          (H.isNonZero_coe_root γ) c⁻¹ hsmul with h | h
      · exact hne2 h
      · exact hne1 h
    rw [not_le_iff_exists_mem_notMem] at hnotle
    obtain ⟨w₁, hw₁_ker, hw₁_nker⟩ := hnotle
    rw [LinearMap.mem_ker, Weight.toLinear_apply] at hw₁_ker hw₁_nker
    have heq : Δ ((w₁ : L) + e α.val) = Δ (e α.val) := by
      rw [map_add, hH w₁, zero_add]
    obtain ⟨a, ha⟩ := exists_lie_eq_of_isLocalDerivation hΔ ((w₁ : L) + e α.val)
    rw [heq, lie_add] at ha
    have hinner : ∀ d m : ℕ, 1 ≤ m → k + 2 ≤ m + d →
        (hne : rootSpace H ((γ.val : H → K) - m • (α.val : H → K)) ≠ ⊥) →
        homogeneousComponent (rootSubmodule H) ⟨(γ.val : H → K) - m • (α.val : H →
            K), hne⟩ a = 0 := by
      intro d
      induction d with
      | zero =>
        intro m _ hm hne
        exact absurd (hbound m (by omega)) hne
      | succ d ih_d =>
        intro m hm1 hm hne
        let wm : Weight K H L := ⟨(γ.val : H → K) - m • (α.val : H → K), hne⟩
        have hwm_w1 : wm w₁ = -((m : K) * α.val w₁) := by
          change ((γ.val : H → K) - m • (α.val : H → K)) w₁ = _
          simp only [Pi.sub_apply, Pi.smul_apply, hw₁_ker, zero_sub]
          rw [nsmul_eq_mul]
        have hwm_w1_ne : wm w₁ ≠ 0 := by
          rw [hwm_w1, neg_ne_zero]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hw₁_nker
        have hwm_nz : wm.IsNonZero := by
          intro h0
          exact hwm_w1_ne (congrFun h0 w₁)
        have hwm_ne1 : wm ≠ α.val := by
          intro heq1
          have hsm : (γ.val : H → K) = ((m + 1 : ℕ) : K) • (α.val : H → K) := by
            funext h
            have hh := congrFun (congrArg (fun ω : Weight K H L ↦ (ω : H → K)) heq1) h
            change (γ.val : H → K) h - m • (α.val : H → K) h = α.val h at hh
            simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul] at hh ⊢
            push_cast
            rw [sub_eq_iff_eq_add.mp hh]
            ring
          rcases IsKilling.eq_neg_or_eq_of_eq_smul α.val γ.val
              (H.isNonZero_coe_root γ) _ hsm with h | h
          · exact hne2 h
          · exact hne1 h
        have hwm_ne2 : wm ≠ -α.val := by
          intro heq2
          have hsm : (γ.val : H → K) = ((m : K) - 1) • (α.val : H → K) := by
            funext h
            have hh := congrFun (congrArg (fun ω : Weight K H L ↦ (ω : H → K)) heq2) h
            change (γ.val : H → K) h - m • (α.val : H → K) h = -α.val h at hh
            simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul] at hh ⊢
            rw [sub_eq_iff_eq_add.mp hh]
            ring
          rcases IsKilling.eq_neg_or_eq_of_eq_smul α.val γ.val
              (H.isNonZero_coe_root γ) _ hsm with h | h
          · exact hne2 h
          · exact hne1 h
        have hwm_bound : ∀ n : ℕ, k < n →
            rootSpace H ((wm : H → K) - n • (α.val : H → K)) = ⊥ := by
          intro n hn
          have hsub : (wm : H → K) - n • (α.val : H → K) =
              (γ.val : H → K) - (m + n) • (α.val : H → K) := by
            change ((γ.val : H → K) - m • (α.val : H → K)) - n • (α.val : H → K) = _
            rw [sub_sub, add_nsmul]
          rw [hsub]
          exact hbound (m + n) (by omega)
        have hΔwm : homogeneousComponent (rootSubmodule H) wm (Δ (e α.val)) = 0 :=
          ih ⟨wm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwm_nz⟩⟩ hwm_ne1 hwm_ne2 hwm_bound
        have hproj := congrArg (homogeneousComponent (rootSubmodule H) wm) ha
        rw [hΔwm, map_add, homogeneousComponent_lie_cartan H wm a w₁] at hproj
        have hsecond : homogeneousComponent (rootSubmodule H) wm ⁅a, e α.val⁆ = 0 := by
          by_cases hnext : rootSpace H ((wm : H → K) - α.val) = ⊥
          · exact homogeneousComponent_lie_eq_zero_of_rootSpace_sub_eq_bot H wm a
              (he.mem_rootSpace α.val) hnext
          · have hnext' : rootSpace H ((γ.val : H → K) - (m + 1) • (α.val : H → K)) ≠ ⊥ := by
              have hsub : (wm : H → K) - α.val = (γ.val : H → K) - (m + 1) • (α.val : H → K) := by
                change ((γ.val : H → K) - m • (α.val : H → K)) - α.val = _
                rw [sub_sub, add_nsmul, one_smul]
              rwa [← hsub]
            let wm1 : Weight K H L := ⟨(γ.val : H → K) - (m + 1) • (α.val : H → K), hnext'⟩
            have hadd : (wm1 : H → K) + α.val = wm := by
              change ((γ.val : H → K) - (m + 1) • (α.val : H → K)) + α.val =
                (γ.val : H → K) - m • (α.val : H → K)
              rw [add_nsmul, one_smul]
              abel
            rw [homogeneousComponent_lie_eq_of_add_eq H wm wm1 a (he.mem_rootSpace α.val) hadd]
            rw [ih_d (m + 1) (by omega) (by omega) hnext', zero_lie]
        rw [hsecond, add_zero] at hproj
        exact smul_eq_zero.mp hproj.symm |>.resolve_left (neg_ne_zero.mpr hwm_w1_ne)
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) γ.val) ha
    rw [map_add, homogeneousComponent_lie_cartan H γ.val a w₁, hw₁_ker, neg_zero, zero_smul,
      zero_add] at hproj
    rw [hproj]
    by_cases hsub_bot : rootSpace H ((γ.val : H → K) - α.val) = ⊥
    · exact homogeneousComponent_lie_eq_zero_of_rootSpace_sub_eq_bot H γ.val a
        (he.mem_rootSpace α.val) hsub_bot
    · have hsub_bot' : rootSpace H ((γ.val : H → K) - 1 • (α.val : H → K)) ≠ ⊥ := by
        simpa only [one_smul] using hsub_bot
      let w1 : Weight K H L := ⟨(γ.val : H → K) - 1 • (α.val : H → K), hsub_bot'⟩
      have hadd : (w1 : H → K) + α.val = γ.val := by
        change ((γ.val : H → K) - 1 • (α.val : H → K)) + α.val = γ.val
        rw [one_smul, sub_add_cancel]
      rw [homogeneousComponent_lie_eq_of_add_eq H γ.val w1 a (he.mem_rootSpace α.val) hadd]
      rw [hinner (k + 1) 1 le_rfl (by omega) hsub_bot', zero_lie]

end

private lemma exists_eq_smul_of_vanish_cartan
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) (hH : ∀ h : H, Δ (h : L) = 0)
    (e : Weight K H L → L) (he : IsSl2System e) (α : H.root) :
    ∃ c : K, Δ (e α.val) = c • e α.val := by
  classical
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H L).chooseDecomposition
  have hother : ∀ χ : Weight K H L, χ ≠ α.val →
      homogeneousComponent (rootSubmodule H) χ (Δ (e α.val)) = 0 := by
    intro χ hne
    by_cases hχ0 : χ.IsZero
    · exact proj_isZero_eq_zero_of_vanish H hΔ hH e he α hχ0
    · by_cases hneg : χ = -α.val
      · rw [hneg]
        exact proj_neg_eq_zero_of_vanish H hΔ e he α
      · let γ : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ0⟩⟩
        have hα0 : (-α.val.toLinear : Module.Dual K H) ≠ 0 :=
          neg_ne_zero.mpr (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α))
        obtain ⟨N, hN⟩ := TauCeti.exists_genWeightSpace_add_nsmul_eq_bot_of_le (M := L)
          hα0 γ.val.toLinear
        refine proj_root_eq_zero_induction H hΔ hH e he α N γ hne hneg fun m hm ↦ ?_
        have hm' := hN m (by omega)
        have heq : ((γ.val.toLinear + m • (-α.val.toLinear) : Module.Dual K H) : H → K) =
            (γ.val : H → K) - m • (α.val : H → K) := by
          ext h
          simp [sub_eq_add_neg]
        rwa [← heq]
  have hmem : Δ (e α.val) ∈ K ∙ e α.val := by
    rw [← he.toSubmodule_rootSpace_eq_span α.val (H.isNonZero_coe_root α)]
    rw [← sum_homogeneousComponent_rootSpace H (Δ (e α.val)),
      Finset.sum_eq_single α.val (fun χ _ hne ↦ hother χ hne) (fun h ↦ absurd
          (Finset.mem_univ _) h)]
    exact homogeneousComponent_mem (rootSubmodule H) α.val (Δ (e α.val))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hc.symm⟩

end RootSpaceInvariance

private lemma rat_inv_factorial_smul_eq {K L : Type*} [Field K] [CharZero K]
    [AddCommGroup L] [Module K L] [Module ℚ L] (i : ℕ) (v : L) :
    ((i.factorial : ℚ)⁻¹) • v = ((i.factorial : K)⁻¹) • v := by
  have hq : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hk : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [eq_inv_smul_iff₀ hk, Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ hq]

section SimpleRootMatching

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

private lemma simple_root_eigenvalue_match
    (e : Weight K H L → L) (he : IsSl2System e)
    {Δ₁ : L →ₗ[K] L} (hΔ₁ : IsLocalDerivation Δ₁)
    (μ₁ : H.root → K) (hμ₁ : ∀ α : H.root, Δ₁ (e α.val) = μ₁ α • e α.val)
    (b : (IsKilling.rootSystem H).Base) :
    ∃ u₀ : H, ∀ α ∈ b.support, μ₁ α = α.val u₀ := by
  classical
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H L).chooseDecomposition
  let y : L := ∑ α ∈ b.support, e α.val
  obtain ⟨a, ha⟩ := exists_lie_eq_of_isLocalDerivation hΔ₁ y
  refine ⟨cartanPart H a, fun α hα ↦ ?_⟩
  have hproj := congrArg (homogeneousComponent (rootSubmodule H) α.val) ha
  have hlhs : homogeneousComponent (rootSubmodule H) α.val (Δ₁ y) = μ₁ α • e α.val := by
    simp only [y, map_sum, hμ₁]
    rw [Finset.sum_eq_single α]
    · rw [map_smul, homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace α.val)]
    · intro β _ hne
      have hne' : (β.val : H → K) ≠ α.val := fun h ↦ hne (Subtype.ext (DFunLike.coe_injective h))
      rw [map_smul, homogeneousComponent_eq_zero_of_mem_rootSpace_ne H
          (he.mem_rootSpace β.val) hne',
        smul_zero]
    · intro hmem
      exact absurd hα hmem
  have hrhs : homogeneousComponent (rootSubmodule H) α.val ⁅a, y⁆ =
      α.val (cartanPart H a) • e α.val := by
    simp only [y, lie_sum, map_sum]
    rw [Finset.sum_eq_single α]
    · rw [homogeneousComponent_lie_of_mem_rootSpace H α.val a (he.mem_rootSpace α.val)]
      have hsplit : ∀ χ : Weight K H L,
          (if (χ : H → K) + α.val = α.val then
            ⁅homogeneousComponent (rootSubmodule H) χ a, e α.val⁆ else 0) =
          if χ.IsZero then ⁅homogeneousComponent (rootSubmodule H) χ a, e α.val⁆ else 0 := by
        intro χ
        have hiff : (χ : H → K) + α.val = α.val ↔ χ.IsZero := by
          constructor
          · intro h
            funext x
            have hx := congrFun h x
            simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
            exact add_right_cancel (hx.trans (zero_add _).symm)
          · intro h
            have h0 : (χ : H → K) = 0 := h
            rw [h0, zero_add]
        simp only [hiff]
      simp_rw [hsplit, ← Finset.sum_filter]
      exact sum_isZero_lie_mem_rootSpace H a (he.mem_rootSpace α.val)
    · intro β hβ hne
      rw [homogeneousComponent_lie_of_mem_rootSpace H α.val a (he.mem_rootSpace β.val)]
      refine Finset.sum_eq_zero fun χ _ ↦ ?_
      split_ifs with hadd
      · by_cases hχ0 : χ.IsZero
        · exfalso
          apply hne
          have hχ' : (χ : H → K) = 0 := hχ0
          rw [hχ', zero_add] at hadd
          exact Subtype.ext (DFunLike.coe_injective hadd)
        · exfalso
          let γ : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ0⟩⟩
          apply b.sub_notMem_range_root hα hβ
          refine ⟨γ, ?_⟩
          ext h
          have hh := congrFun hadd h
          simp only [γ, Pi.add_apply, IsKilling.rootSystem_root_apply, LinearMap.sub_apply,
            Weight.toLinear_apply] at hh ⊢
          exact eq_sub_of_add_eq hh
      · rfl
    · intro hmem
      exact absurd hα hmem
  rw [hlhs, hrhs] at hproj
  exact smul_left_injective K (he.ne_zero α.val (H.isNonZero_coe_root α)) hproj

private lemma neg_root_eigenvalue_eq_neg
    (e : Weight K H L → L) (he : IsSl2System e)
    {Δ₂ : L →ₗ[K] L} (hΔ₂ : IsLocalDerivation Δ₂)
    (μ₂ : H.root → K) (hμ₂ : ∀ β : H.root, Δ₂ (e β.val) = μ₂ β • e β.val)
    (β : H.root) :
    μ₂ (-β) = -μ₂ β := by
  classical
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H L).chooseDecomposition
  obtain ⟨a, ha⟩ := exists_lie_eq_of_isLocalDerivation hΔ₂ (e β.val + e (-β).val)
  have hne : β.val ≠ (-β).val := by
    rw [IsKilling.val_neg_root]
    exact TauCeti.Weight.ne_neg_of_isNonZero (H.isNonZero_coe_root β)
  have hval : ∀ γ : H.root,
      homogeneousComponent (rootSubmodule H) γ.val ⁅a, e γ.val⁆ =
        γ.val (cartanPart H a) • e γ.val := by
    intro γ
    rw [homogeneousComponent_lie_of_mem_rootSpace H γ.val a (he.mem_rootSpace γ.val)]
    have hsplit : ∀ χ : Weight K H L,
        (if (χ : H → K) + γ.val = γ.val then
          ⁅homogeneousComponent (rootSubmodule H) χ a, e γ.val⁆ else 0) =
        if χ.IsZero then ⁅homogeneousComponent (rootSubmodule H) χ a, e γ.val⁆ else 0 := by
      intro χ
      have hiff : (χ : H → K) + γ.val = γ.val ↔ χ.IsZero := by
        constructor
        · intro h
          funext x
          have hx := congrFun h x
          simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
          exact add_right_cancel (hx.trans (zero_add _).symm)
        · intro h
          have h0 : (χ : H → K) = 0 := h
          rw [h0, zero_add]
      simp only [hiff]
    simp_rw [hsplit, ← Finset.sum_filter]
    exact sum_isZero_lie_mem_rootSpace H a (he.mem_rootSpace γ.val)
  have h1 : μ₂ β = β.val (cartanPart H a) := by
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) β.val) ha
    rw [map_add, map_add, lie_add, map_add, hμ₂ β, hμ₂ (-β), map_smul, map_smul,
      homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace β.val),
      homogeneousComponent_apply_of_mem_ne (rootSubmodule H) (he.mem_rootSpace (-β).val) hne.symm,
      smul_zero, add_zero] at hproj
    have hbot : rootSpace H ((β.val : H → K) - (-β).val) = ⊥ := by
      have htwo : ((β.val : H → K) - (-β).val) = (2 • (β.val : Weight K H L) : H → K) := by
        ext h
        simp [IsKilling.val_neg_root, two_smul]
      rw [htwo]
      exact IsKilling.rootSpace_two_smul β.val (H.isNonZero_coe_root β)
    rw [hval β, homogeneousComponent_lie_eq_zero_of_rootSpace_sub_eq_bot H β.val a
      (he.mem_rootSpace (-β).val) hbot, add_zero] at hproj
    exact smul_left_injective K (he.ne_zero β.val (H.isNonZero_coe_root β)) hproj
  have h2 : μ₂ (-β) = (-β).val (cartanPart H a) := by
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) (-β).val) ha
    rw [map_add, map_add, lie_add, map_add, hμ₂ β, hμ₂ (-β), map_smul, map_smul,
      homogeneousComponent_apply_of_mem_ne (rootSubmodule H) (he.mem_rootSpace β.val) hne,
      homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace (-β).val),
      smul_zero, zero_add] at hproj
    have hbot : rootSpace H (((-β).val : H → K) - β.val) = ⊥ := by
      have htwo : (((-β).val : H → K) - β.val) = (2 • (-β.val : Weight K H L) : H → K) := by
        ext h
        simp [IsKilling.val_neg_root, two_smul, sub_eq_add_neg]
      rw [htwo]
      exact IsKilling.rootSpace_two_smul (-β.val) (H.isNonZero_coe_root β).neg
    rw [homogeneousComponent_lie_eq_zero_of_rootSpace_sub_eq_bot H (-β).val a
      (he.mem_rootSpace β.val) hbot, zero_add, hval (-β)] at hproj
    exact smul_left_injective K (he.ne_zero (-β).val (H.isNonZero_coe_root (-β))) hproj
  rw [h2, h1, IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply]

private lemma propagate_eigenvalue_zero_of_add
    (e : Weight K H L → L) (he : IsSl2System e)
    {Δ₂ : L →ₗ[K] L} (hΔ₂ : IsLocalDerivation Δ₂) (hH₂ : ∀ h : H, Δ₂ (h : L) = 0)
    (μ₂ : H.root → K) (hμ₂ : ∀ β : H.root, Δ₂ (e β.val) = μ₂ β • e β.val)
    {α γ δ : H.root} (hα : μ₂ α = 0)
    (hadd : (δ.val : H → K) = (γ.val : H → K) + (α.val : H → K)) :
    μ₂ δ = μ₂ γ := by
  classical
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H L).chooseDecomposition
  let _ := TauCeti.ratLieAlgebra K L
  let φ : L ≃ₗ⁅K⁆ L :=
    TauCeti.expAd (e α.val) (he.isNilpotent_ad_rootVector α.val).exists_pow_apply_eq_zero
  have hΔ_eα : Δ₂ (e α.val) = 0 := by rw [hμ₂ α, hα, zero_smul]
  have hφ_cartan : ∀ h : H, φ (h : L) = (h : L) - α.val h • e α.val := by
    intro h
    have h1 : ⁅e α.val, (h : L)⁆ = -(α.val h) • e α.val := by
      rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module,
        IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace α.val) h, neg_smul]
    have h2 : ⁅e α.val, ⁅e α.val, (h : L)⁆⁆ = 0 := by
      rw [h1, lie_smul, lie_self, smul_zero]
    rw [TauCeti.expAd_apply_of_lie_lie_eq_zero _ h2, h1, neg_smul, sub_eq_add_neg]
  let Δ' : L →ₗ[K] L := φ.symm.toLinearEquiv.conj Δ₂
  have hΔ' : IsLocalDerivation Δ' := (isLocalDerivation_conj_iff φ.symm Δ₂).mpr hΔ₂
  have hH' : ∀ h : H, Δ' (h : L) = 0 := by
    intro h
    change φ.symm (Δ₂ (φ (h : L))) = 0
    rw [hφ_cartan h, map_sub, map_smul, hH₂ h, hΔ_eα, smul_zero, sub_zero, map_zero]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_vanish_cartan H hΔ' hH' e he γ
  have hΔφ : Δ₂ (φ (e γ.val)) = c • φ (e γ.val) := by
    have hc' := congrArg φ hc
    have hL : φ (Δ' (e γ.val)) = Δ₂ (φ (e γ.val)) := by
      change φ (φ.symm (Δ₂ (φ (e γ.val)))) = _
      rw [φ.apply_symm_apply]
    rwa [hL, map_smul] at hc'
  obtain ⟨k0, hk0⟩ := (he.isNilpotent_ad_rootVector α.val).exists_pow_apply_eq_zero (e γ.val)
  let k := 2 + k0
  have hk : (LieAlgebra.ad K L (e α.val) ^ k) (e γ.val) = 0 := by
    change (LieAlgebra.ad K L (e α.val) ^ (2 + k0)) (e γ.val) = 0
    rw [pow_add, mul_apply_eq_comp, hk0, map_zero]
  have hsum : φ (e γ.val) =
      ∑ i ∈ Finset.range k, ((i.factorial : ℚ)⁻¹) • ((LieAlgebra.ad K L (e α.val) ^ i) (e γ.val)) :=
    TauCeti.expAd_apply_eq_sum _ hk
  have hterm_mem : ∀ i : ℕ,
      ((i.factorial : ℚ)⁻¹) • ((LieAlgebra.ad K L (e α.val) ^ i) (e γ.val)) ∈
        rootSpace H ((γ.val : H → K) + i • (α.val : H → K)) := by
    intro i
    rw [rat_inv_factorial_smul_eq (K := K)]
    apply Submodule.smul_mem
    have hpow := LieAlgebra.toEnd_pow_apply_mem (he.mem_rootSpace α.val) (he.mem_rootSpace γ.val) i
    have hadd_comm : i • (α.val : H → K) + γ.val = (γ.val : H → K) + i • (α.val : H → K) :=
        add_comm _ _
    rw [hadd_comm] at hpow
    exact hpow
  have hΔ_term : ∀ i : ℕ, 2 ≤ i →
      homogeneousComponent (rootSubmodule H) γ.val
        (Δ₂ (((i.factorial : ℚ)⁻¹) • ((LieAlgebra.ad K L (e α.val) ^ i) (e γ.val)))) = 0 ∧
      homogeneousComponent (rootSubmodule H) δ.val
        (Δ₂ (((i.factorial : ℚ)⁻¹) • ((LieAlgebra.ad K L (e α.val) ^ i) (e γ.val)))) = 0 := by
    intro i hi
    set t := ((i.factorial : ℚ)⁻¹) • ((LieAlgebra.ad K L (e α.val) ^ i) (e γ.val))
    have ht : t ∈ rootSpace H ((γ.val : H → K) + i • (α.val : H → K)) := hterm_mem i
    have hinj := TauCeti.injective_add_nsmul
      (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)) γ.val.toLinear
    have hne_γ : (γ.val : H → K) + i • (α.val : H → K) ≠ γ.val := by
      intro heq
      have h0 : (γ.val.toLinear + i • α.val.toLinear : Module.Dual K H) =
          (γ.val.toLinear + 0 • α.val.toLinear : Module.Dual K H) := by
        ext x
        simpa using congrFun heq x
      have hi0 := hinj (congrArg DFunLike.coe h0)
      omega
    have hne_δ : (γ.val : H → K) + i • (α.val : H → K) ≠ δ.val := by
      intro heq
      have h1 : (γ.val.toLinear + i • α.val.toLinear : Module.Dual K H) =
          (γ.val.toLinear + 1 • α.val.toLinear : Module.Dual K H) := by
        ext x
        have hx := congrFun heq x
        have hx' := congrFun hadd x
        simpa using hx.trans hx'
      have hi1 := hinj (congrArg DFunLike.coe h1)
      omega
    by_cases hbot : rootSpace H ((γ.val : H → K) + i • (α.val : H → K)) = ⊥
    · rw [hbot, LieSubmodule.mem_bot] at ht
      simp [ht]
    · let ω : Weight K H L := ⟨(γ.val : H → K) + i • (α.val : H → K), hbot⟩
      by_cases hω0 : ω.IsZero
      · have htH : t ∈ H := by
          change t ∈ (rootSpace H ω).toSubmodule at ht
          rw [TauCeti.toSubmodule_rootSpace_eq_of_isZero hω0] at ht
          exact ht
        have hΔt0 : Δ₂ t = 0 := hH₂ ⟨t, htH⟩
        simp [hΔt0]
      · let η : H.root := ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω0⟩⟩
        have hmem_span : t ∈ K ∙ e η.val := by
          rw [← he.toSubmodule_rootSpace_eq_span η.val hω0]
          exact ht
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_span
        have hΔt : Δ₂ t = (r * μ₂ η) • e η.val := by
          rw [← hr, map_smul, hμ₂ η, smul_smul]
        have hΔt_mem : Δ₂ t ∈ rootSpace H ((γ.val : H → K) + i • (α.val : H → K)) := by
          rw [hΔt]
          exact Submodule.smul_mem _ _ (he.mem_rootSpace η.val)
        exact ⟨homogeneousComponent_eq_zero_of_mem_rootSpace_ne H hΔt_mem hne_γ,
          homogeneousComponent_eq_zero_of_mem_rootSpace_ne H hΔt_mem hne_δ⟩
  have hterm0 : (((0 : ℕ).factorial : ℚ)⁻¹) • ((LieAlgebra.ad K L (e α.val) ^ 0) (e γ.val)) =
      e γ.val := by
    simp
  have hterm1 : (((1 : ℕ).factorial : ℚ)⁻¹) • ((LieAlgebra.ad K L (e α.val) ^ 1) (e γ.val)) =
      ⁅e α.val, e γ.val⁆ := by
    simp
  have hne_γδ : (γ.val : H → K) ≠ δ.val := by
    intro heq
    have h0 : (γ.val.toLinear + 0 • α.val.toLinear : Module.Dual K H) =
        (γ.val.toLinear + 1 • α.val.toLinear : Module.Dual K H) := by
      ext x
      have hx := congrFun heq x
      have hx' := congrFun hadd x
      simpa using hx.trans hx'
    have h01 := TauCeti.injective_add_nsmul
      (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)) γ.val.toLinear
      (congrArg DFunLike.coe h0)
    omega
  have hsplit_k : ∀ f : ℕ → L,
      (∑ i ∈ Finset.range k, f i) = f 0 + f 1 + ∑ i ∈ Finset.range k0, f (i + 2) := by
    intro f
    simp only [k]
    rw [Finset.sum_range_add]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm]
  have hproj_φ_γ : homogeneousComponent (rootSubmodule H) γ.val (φ (e γ.val)) = e γ.val := by
    rw [hsum, hsplit_k, hterm0, hterm1, map_add, map_add, map_sum,
      homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace γ.val),
      homogeneousComponent_eq_zero_of_mem_rootSpace_ne H
        (by simpa [← hadd, add_comm] using hterm_mem 1) hne_γδ.symm,
      add_zero]
    have hrest : (∑ i ∈ Finset.range k0, homogeneousComponent (rootSubmodule H) γ.val
        (((i + 2).factorial : ℚ)⁻¹ • ((LieAlgebra.ad K L (e α.val) ^ (i + 2)) (e γ.val)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine homogeneousComponent_eq_zero_of_mem_rootSpace_ne H (hterm_mem (i + 2)) ?_
      intro heq
      have h0 : (γ.val.toLinear + (i + 2) • α.val.toLinear : Module.Dual K H) =
          (γ.val.toLinear + 0 • α.val.toLinear : Module.Dual K H) := by
        ext x; simpa using congrFun heq x
      have hi0 := TauCeti.injective_add_nsmul
        (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)) γ.val.toLinear
        (congrArg DFunLike.coe h0)
      omega
    rw [hrest, add_zero]
  have hproj_φ_δ : homogeneousComponent (rootSubmodule H) δ.val (φ (e γ.val)) =
      ⁅e α.val, e γ.val⁆ := by
    rw [hsum, hsplit_k, hterm0, hterm1, map_add, map_add, map_sum,
      homogeneousComponent_eq_zero_of_mem_rootSpace_ne H (he.mem_rootSpace γ.val) hne_γδ,
      homogeneousComponent_apply_of_mem (rootSubmodule H)
        (by simpa [← hadd, add_comm] using hterm_mem 1),
      zero_add]
    have hrest : (∑ i ∈ Finset.range k0, homogeneousComponent (rootSubmodule H) δ.val
        (((i + 2).factorial : ℚ)⁻¹ • ((LieAlgebra.ad K L (e α.val) ^ (i + 2)) (e γ.val)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine homogeneousComponent_eq_zero_of_mem_rootSpace_ne H (hterm_mem (i + 2)) ?_
      intro heq
      have h1 : (γ.val.toLinear + (i + 2) • α.val.toLinear : Module.Dual K H) =
          (γ.val.toLinear + 1 • α.val.toLinear : Module.Dual K H) := by
        ext x
        have hx := congrFun heq x
        have hx' := congrFun hadd x
        simpa using hx.trans hx'
      have hi1 := TauCeti.injective_add_nsmul
        (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)) γ.val.toLinear
        (congrArg DFunLike.coe h1)
      omega
    rw [hrest, add_zero]
  have hμγ : μ₂ γ = c := by
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) γ.val) hΔφ
    rw [map_smul, hproj_φ_γ] at hproj
    rw [hsum, hsplit_k, hterm0, hterm1, map_add, map_add, map_add, map_add, map_sum, map_sum]
      at hproj
    have h0' : homogeneousComponent (rootSubmodule H) γ.val (Δ₂ (e γ.val)) = μ₂ γ • e γ.val := by
      rw [hμ₂ γ, map_smul,
        homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace γ.val)]
    have h1' : homogeneousComponent (rootSubmodule H) γ.val (Δ₂ ⁅e α.val, e γ.val⁆) = 0 := by
      obtain ⟨r, hr⟩ := he.exists_lie_eq_smul_of_coe_eq_add α.val γ.val δ.val
        (H.isNonZero_coe_root δ) (by rw [hadd, add_comm])
      rw [hr, map_smul, hμ₂ δ, map_smul, map_smul,
        homogeneousComponent_apply_of_mem_ne (rootSubmodule H) (he.mem_rootSpace δ.val)
          (fun h ↦ hne_γδ (congrArg (fun ω : Weight K H L ↦ (ω : H → K)) h.symm)),
        smul_zero, smul_zero]
    have hrest : (∑ i ∈ Finset.range k0, homogeneousComponent (rootSubmodule H) γ.val
        (Δ₂ (((i + 2).factorial : ℚ)⁻¹ •
          ((LieAlgebra.ad K L (e α.val) ^ (i + 2)) (e γ.val))))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hΔ_term (i + 2) (by omega)).1
    rw [h0', h1', hrest, add_zero, add_zero] at hproj
    exact smul_left_injective K (he.ne_zero γ.val (H.isNonZero_coe_root γ)) hproj
  have hμδ : μ₂ δ = c := by
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) δ.val) hΔφ
    rw [map_smul, hproj_φ_δ] at hproj
    rw [hsum, hsplit_k, hterm0, hterm1, map_add, map_add, map_add, map_add, map_sum, map_sum]
      at hproj
    have h0' : homogeneousComponent (rootSubmodule H) δ.val (Δ₂ (e γ.val)) = 0 := by
      rw [hμ₂ γ, map_smul,
        homogeneousComponent_apply_of_mem_ne (rootSubmodule H) (he.mem_rootSpace γ.val)
          (fun h ↦ hne_γδ (congrArg (fun ω : Weight K H L ↦ (ω : H → K)) h)),
        smul_zero]
    have h1' : homogeneousComponent (rootSubmodule H) δ.val (Δ₂ ⁅e α.val, e γ.val⁆) =
        μ₂ δ • ⁅e α.val, e γ.val⁆ := by
      obtain ⟨r, hr⟩ := he.exists_lie_eq_smul_of_coe_eq_add α.val γ.val δ.val
        (H.isNonZero_coe_root δ) (by rw [hadd, add_comm])
      rw [hr, map_smul, hμ₂ δ, map_smul, map_smul,
        homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace δ.val),
        smul_comm]
    have hrest : (∑ i ∈ Finset.range k0, homogeneousComponent (rootSubmodule H) δ.val
        (Δ₂ (((i + 2).factorial : ℚ)⁻¹ •
          ((LieAlgebra.ad K L (e α.val) ^ (i + 2)) (e γ.val))))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hΔ_term (i + 2) (by omega)).2
    rw [h0', h1', hrest, zero_add, add_zero] at hproj
    have hlie_ne : ⁅e α.val, e γ.val⁆ ≠ 0 := by
      have hne_bot : rootSpace H ((α.val : H → K) + γ.val) ≠ ⊥ := by
        rw [add_comm, ← hadd]
        exact δ.val.genWeightSpace_ne_bot
      obtain ⟨a, ha, b, hb, hab⟩ :=
        IsKilling.exists_mem_rootSpace_lie_ne_zero (H.isNonZero_coe_root α) hne_bot
      have ha' : a ∈ K ∙ e α.val := by
        rwa [← he.toSubmodule_rootSpace_eq_span α.val (H.isNonZero_coe_root α)]
      have hb' : b ∈ K ∙ e γ.val := by
        rwa [← he.toSubmodule_rootSpace_eq_span γ.val (H.isNonZero_coe_root γ)]
      obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha'
      obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hb'
      rw [smul_lie, lie_smul, smul_smul] at hab
      intro hz
      apply hab
      rw [hz, smul_zero]
    exact smul_left_injective K hlie_ne hproj
  exact hμδ.trans hμγ.symm

end SimpleRootMatching

section MainTheorems

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Every local Lie derivation on a finite-dimensional Killing Lie algebra over an algebraically
closed field of characteristic zero is an inner global Lie derivation `LieDerivation.ad K L a`. -/
theorem IsLocalDerivation.exists_eq_ad_of_isKilling [LieAlgebra.IsKilling K L]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) :
    ∃ a : L, (LieDerivation.ad K L a : L →ₗ[K] L) = Δ := by
  classical
  obtain ⟨x, hxCartan⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  let H : LieSubalgebra K L := LieSubalgebra.engel K x
  let _ : H.IsCartanSubalgebra := hxCartan
  obtain ⟨e, he⟩ := TauCeti.exists_isSl2System K H (L := L)
  obtain ⟨b₀, hb₀⟩ := exists_sub_ad_vanish_on_cartan H e he hΔ
  let Δ₁ : L →ₗ[K] L := Δ - (LieDerivation.ad K L b₀ : L →ₗ[K] L)
  have hΔ₁ : IsLocalDerivation Δ₁ := hΔ.sub_derivation (LieDerivation.ad K L b₀)
  have hroot₁ : ∀ β : H.root, ∃ c : K, Δ₁ (e β.val) = c • e β.val := fun β ↦
    exists_eq_smul_of_vanish_cartan H hΔ₁ hb₀ e he β
  choose μ₁ hμ₁ using hroot₁
  obtain ⟨b⟩ := RootPairing.nonempty_base (IsKilling.rootSystem H)
  obtain ⟨u₀, hu₀⟩ := simple_root_eigenvalue_match H e he hΔ₁ μ₁ hμ₁ b
  let Δ₂ : L →ₗ[K] L := Δ₁ - (LieDerivation.ad K L (u₀ : L) : L →ₗ[K] L)
  have hΔ₂ : IsLocalDerivation Δ₂ := hΔ₁.sub_derivation (LieDerivation.ad K L (u₀ : L))
  have hH₂ : ∀ h : H, Δ₂ (h : L) = 0 := fun h ↦ by
    rw [LinearMap.sub_apply, hb₀ h, zero_sub, neg_eq_zero,
      LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply, ← LieSubalgebra.coe_bracket]
    exact congrArg Subtype.val (trivial_lie_zero H H u₀ h)
  let μ₂ : H.root → K := fun β ↦ μ₁ β - β.val u₀
  have hμ₂ : ∀ β : H.root, Δ₂ (e β.val) = μ₂ β • e β.val := fun β ↦ by
    rw [LinearMap.sub_apply, hμ₁ β, LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply,
      ← LieSubalgebra.coe_bracket_of_module,
      IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace β.val) u₀, sub_smul]
  have hμ₂_simple : ∀ α ∈ b.support, μ₂ α = 0 := fun α hα ↦ sub_eq_zero.mpr (hu₀ α hα)
  have hμ₂_neg : ∀ β : H.root, μ₂ (-β) = -μ₂ β :=
    neg_root_eigenvalue_eq_neg H e he hΔ₂ μ₂ hμ₂
  have hμ₂_zero : ∀ β : H.root, μ₂ β = 0 := by
    intro β
    refine b.induction_add β ?_ hμ₂_simple ?_
    · intro i hi
      rw [IsKilling.rootSystem_reflectionPerm_self_eq_neg i, hμ₂_neg i, hi, neg_zero]
    · intro i j k hijk hi hj
      have hadd : (k.val : H → K) = (i.val : H → K) + (j.val : H → K) := by
        ext h
        have hh := congrFun (congrArg DFunLike.coe hijk) h
        simpa [IsKilling.rootSystem_root_apply] using hh
      rw [propagate_eigenvalue_zero_of_add H e he hΔ₂ hH₂ μ₂ hμ₂ (hμ₂_simple j hj) hadd, hi]
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H L).chooseDecomposition
  have hΔ₂_zero : Δ₂ = 0 := by
    ext v
    rw [LinearMap.zero_apply, ← sum_homogeneousComponent_rootSpace H v, map_sum]
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    by_cases hχ0 : χ.IsZero
    · exact hH₂ ⟨homogeneousComponent (rootSubmodule H) χ v,
        homogeneousComponent_mem_cartan_of_isZero H hχ0 v⟩
    · let β : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ0⟩⟩
      have hmem : homogeneousComponent (rootSubmodule H) χ v ∈ K ∙ e β.val := by
        rw [← he.toSubmodule_rootSpace_eq_span β.val hχ0]
        exact homogeneousComponent_mem (rootSubmodule H) χ v
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
      rw [← hr, map_smul, hμ₂ β, hμ₂_zero β, zero_smul, smul_zero]
  refine ⟨b₀ + (u₀ : L), ?_⟩
  have hsum_ad : (LieDerivation.ad K L (b₀ + (u₀ : L)) : L →ₗ[K] L) =
      (LieDerivation.ad K L b₀ : L →ₗ[K] L) + (LieDerivation.ad K L (u₀ : L) : L →ₗ[K] L) := by
    rw [map_add, coe_add_linearMap]
  rw [hsum_ad]
  have hΔ_eq : Δ₂ = Δ - ((LieDerivation.ad K L b₀ : L →ₗ[K] L) +
      (LieDerivation.ad K L (u₀ : L) : L →ₗ[K] L)) := by
    dsimp [Δ₂, Δ₁]
    rw [sub_sub]
  rw [hΔ₂_zero] at hΔ_eq
  exact (sub_eq_zero.mp hΔ_eq.symm).symm

/-- Every local Lie derivation on a finite-dimensional Killing Lie algebra over an algebraically
closed field of characteristic zero agrees with a global Lie derivation. -/
theorem IsLocalDerivation.exists_lieDerivation_of_isKilling [LieAlgebra.IsKilling K L]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) :
    ∃ D : LieDerivation K L L, (D : L →ₗ[K] L) = Δ := by
  obtain ⟨a, ha⟩ := hΔ.exists_eq_ad_of_isKilling
  exact ⟨LieDerivation.ad K L a, ha⟩

/-- A finite-dimensional Killing Lie algebra over an algebraically closed field of characteristic
zero admits no proper local Lie derivations. -/
theorem not_isProperLocalDerivation_of_isKilling [LieAlgebra.IsKilling K L]
    (Δ : L →ₗ[K] L) : ¬ IsProperLocalDerivation Δ := fun h ↦
  (isProperLocalDerivation_iff.mp h).2
    (isProperLocalDerivation_iff.mp h).1.exists_lieDerivation_of_isKilling

/-- Every local Lie derivation on a finite-dimensional semisimple Lie algebra over an
algebraically closed field of characteristic zero is an inner global Lie derivation
`LieDerivation.ad K L a`. -/
theorem IsLocalDerivation.exists_eq_ad_of_isSemisimple [LieAlgebra.IsSemisimple K L]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) :
    ∃ a : L, (LieDerivation.ad K L a : L →ₗ[K] L) = Δ :=
  hΔ.exists_eq_ad_of_isKilling

/-- Every local Lie derivation on a finite-dimensional semisimple Lie algebra over an
algebraically closed field of characteristic zero agrees with a global Lie derivation. -/
theorem IsLocalDerivation.exists_lieDerivation_of_isSemisimple [LieAlgebra.IsSemisimple K L]
    {Δ : L →ₗ[K] L} (hΔ : IsLocalDerivation Δ) :
    ∃ D : LieDerivation K L L, (D : L →ₗ[K] L) = Δ :=
  hΔ.exists_lieDerivation_of_isKilling

/-- A finite-dimensional semisimple Lie algebra over an algebraically closed field of
characteristic zero admits no proper local Lie derivations. -/
theorem not_isProperLocalDerivation_of_isSemisimple [LieAlgebra.IsSemisimple K L]
    (Δ : L →ₗ[K] L) : ¬ IsProperLocalDerivation Δ :=
  not_isProperLocalDerivation_of_isKilling Δ

end MainTheorems

end LieDerivation

end
