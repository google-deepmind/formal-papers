/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import PaperLib.Analysis.Convex.CompositionSubdiff
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Separation

/-!
# Partial Concave Conjugates and the Ben-Tal–den Hertog–Vial Robust Reformulation

For a real-valued concave function `h : E → ℝ` on a convex domain `domA : Set E` and a bilinear
pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, the partial concave conjugate is
`h_*(v) := ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)`. Applying finite-dimensional relative-interior
separation (`Convex.exists_strongDual_forall_le_and_exists_lt_of_notMem_intrinsicInterior`) to the
epigraph-like product `U ×ˢ Set.Ici r` of an affine image `U = {u₀ + A ζ | ζ ∈ Z}` and the
hypograph of `h` on `domA` yields the exact Ben-Tal–den Hertog–Vial concave robust counterpart
reformulation (`VariationalAnalysis.iSup_le_iff_exists_concaveConjugate_le`) and its coordinate
matrix specialization (`VariationalAnalysis.pi_iSup_le_iff_exists_concaveConjugate_le`).

## Main declarations

* `VariationalAnalysis.concaveConjugate`: the partial concave conjugate
  `⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)` with `_def`, `_apply`, `_le`, `le_..._iff`,
  `_ne_top_of_nonempty`, `neg_concaveConjugate_eq_fenchelConjugate`, and
  `concaveConjugate_linear_univ`.
* `VariationalAnalysis.iSup_le_iff_exists_concaveConjugate_le`: general finite-dimensional
  Ben-Tal–den Hertog–Vial concave robust reformulation under
  `(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty`.
* `VariationalAnalysis.pi_iSup_le_iff_exists_concaveConjugate_le`: coordinate Euclidean / matrix
  form on `ι → ℝ` and `κ → ℝ` (`[Fintype ι] [Fintype κ]`, in particular `Fin L → ℝ` and
  `Fin K → ℝ`) using `VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v)` and
  `concaveConjugate (piDotPairing ι) h domA v`.
* `VariationalAnalysis.exists_not_iSup_le_iff_without_intrinsicInterior_inter`: sharpness
  counterexample showing the relative-interior intersection condition is essential even when
  `u₀ ∈ intrinsicInterior ℝ U` and `U ⊆ domA`.

## References

* Dennis Adelhütte, Frauke Liers, *Gamma counterparts for robust nonlinear combinatorial and
  discrete optimization*, arXiv:2304.01688 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Matrix Pointwise

open Convex TauCeti

namespace VariationalAnalysis

/-! ### Partial concave conjugate -/

section ConcaveConjugate

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The partial concave conjugate of `h : E → ℝ` restricted to `domA : Set E` with respect to a
bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`: `⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)`. -/
noncomputable def concaveConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (domA : Set E)
    (v : F) : EReal :=
  ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)

/-- Definitional unfolding of `VariationalAnalysis.concaveConjugate`. -/
theorem concaveConjugate_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (domA : Set E) :
    concaveConjugate B h domA = fun v ↦ ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal) := (rfl)

/-- Pointwise evaluation formula for `VariationalAnalysis.concaveConjugate`. -/
theorem concaveConjugate_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (domA : Set E) (v : F) :
    concaveConjugate B h domA v = ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal) := (rfl)

/-- On an empty domain, the partial concave conjugate evaluates to `⊤`. -/
@[simp, grind =] theorem concaveConjugate_empty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (v : F) :
    concaveConjugate B h ∅ v = ⊤ := by
  simp [concaveConjugate_apply]

/-- Every point `y ∈ domA` bounds `concaveConjugate B h domA v` from above. -/
theorem concaveConjugate_le (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) {domA : Set E} {y : E}
    (hy : y ∈ domA) (v : F) :
    concaveConjugate B h domA v ≤ ((B y v - h y : ℝ) : EReal) :=
  iInf₂_le y hy

/-- Lower-bound characterization for `VariationalAnalysis.concaveConjugate`:
`a ≤ concaveConjugate B h domA v` if and only if `a ≤ B y v - h y` for all `y ∈ domA`. -/
theorem le_concaveConjugate_iff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {h : E → ℝ} {domA : Set E} {v : F}
    {a : EReal} :
    a ≤ concaveConjugate B h domA v ↔ ∀ y ∈ domA, a ≤ ((B y v - h y : ℝ) : EReal) :=
  le_iInf₂_iff

/-- Whenever `domA` is nonempty, `concaveConjugate B h domA v` never takes the value `⊤`. -/
theorem concaveConjugate_ne_top_of_nonempty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ)
    {domA : Set E} (hdom : domA.Nonempty) (v : F) :
    concaveConjugate B h domA v ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hdom
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (concaveConjugate_le B h hy v)

/-- On `Set.univ` for the linear function `y ↦ B y l`, the partial concave conjugate equals `0`
when `v = l`. -/
theorem concaveConjugate_linear_univ_self (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (l : F) :
    concaveConjugate B (fun y ↦ B y l) Set.univ l = 0 := by
  rw [concaveConjugate_apply]
  refine le_antisymm ?_ (le_iInf₂_iff.2 fun y _ ↦ by simp)
  exact le_trans (iInf₂_le (0 : E) (mem_univ (0 : E))) (by simp)

/-- On `Set.univ` for the linear function `y ↦ B y l`, `concaveConjugate ≠ ⊥` iff `B y v = B y l`
for all `y : E`. -/
theorem concaveConjugate_linear_univ_ne_bot_iff_forall (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (l v : F) :
    concaveConjugate B (fun y ↦ B y l) Set.univ v ≠ ⊥ ↔ ∀ y : E, B y v = B y l := by
  constructor
  · intro hne y
    by_contra hne_y
    have hbot : concaveConjugate B (fun y ↦ B y l) Set.univ v = ⊥ := by
      rw [eq_bot_iff]
      refine EReal.le_of_forall_lt_iff_le.1 fun r _ ↦ ?_
      have hdiff : B y v - B y l ≠ 0 := sub_ne_zero.2 hne_y
      let y' : E := ((r - 1) / (B y v - B y l)) • y
      have hle := concaveConjugate_le B (fun z ↦ B z l) (mem_univ y') v
      have hval : B y' v - B y' l = r - 1 := by
        simp only [y', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_sub, div_mul_cancel₀ _ hdiff]
      rw [hval] at hle
      exact hle.trans (EReal.coe_le_coe_iff.2 (by linarith))
    exact hne hbot
  · intro heq
    have h0 : concaveConjugate B (fun y ↦ B y l) Set.univ v = 0 := by
      rw [concaveConjugate_apply]
      refine le_antisymm ?_ (le_iInf₂_iff.2 fun y _ ↦ by simp [heq y])
      exact le_trans (iInf₂_le (0 : E) (mem_univ (0 : E))) (by simp)
    rw [h0]
    exact EReal.zero_ne_bot

end ConcaveConjugate

section ConcaveConjugateGroup

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Bridge between the partial concave conjugate and the Fenchel conjugate of the convex
extension `y ↦ -h y + erealIndicator domA y`: `-concaveConjugate B h domA v =
fenchelConjugate B (fun y ↦ ((-h y : ℝ) : EReal) + erealIndicator domA y) (-v)`. -/
theorem neg_concaveConjugate_eq_fenchelConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ)
    (domA : Set E) (v : F) :
    -concaveConjugate B h domA v =
      fenchelConjugate B (fun y ↦ ((-h y : ℝ) : EReal) + erealIndicator domA y) (-v) := by
  refine le_antisymm ?_ ?_
  · rw [EReal.neg_le, concaveConjugate_apply, le_iInf₂_iff]
    intro y hy
    rw [EReal.neg_le]
    have hsub := sub_le_fenchelConjugate B
      (fun z ↦ ((-h z : ℝ) : EReal) + erealIndicator domA z) y (-v)
    refine le_trans ?_ hsub
    simp only [erealIndicator_of_mem hy, add_zero, map_neg, ← EReal.coe_neg, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith
  · rw [fenchelConjugate_le_iff]
    intro y
    by_cases hy : y ∈ domA
    · have hle := concaveConjugate_le B h hy v
      rw [← EReal.neg_le_neg_iff] at hle
      refine le_trans ?_ hle
      simp only [erealIndicator_of_mem hy, add_zero, map_neg, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
    · simp [erealIndicator_of_notMem hy]

/-- **Global linear concave conjugate characterization.** When `B.flip` separates points of `F`,
the partial concave conjugate of `y ↦ B y l` on `Set.univ` avoids `⊥` if and only if `v = l`, and
equals `0` when `v = l`. -/
theorem concaveConjugate_linear_univ (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hB : Function.Injective B.flip)
    (l v : F) :
    (concaveConjugate B (fun y ↦ B y l) Set.univ v ≠ ⊥ ↔ v = l) ∧
      concaveConjugate B (fun y ↦ B y l) Set.univ l = 0 := by
  refine ⟨?_, concaveConjugate_linear_univ_self B l⟩
  rw [concaveConjugate_linear_univ_ne_bot_iff_forall]
  refine ⟨fun heq ↦ hB (LinearMap.ext fun y ↦ ?_), fun hvl y ↦ by rw [hvl]⟩
  simpa [LinearMap.flip_apply] using heq y

end ConcaveConjugateGroup

/-! ### Ben-Tal–den Hertog–Vial concave robust reformulation theorem -/

section ConcaveRobust

private lemma iSup_coe_add_iSup_biSup {ι : Type*} (r₀ : ℝ) (S : Set ι) (f : ι → ℝ) :
    (r₀ : EReal) + ⨆ ζ ∈ S, (f ζ : EReal) = ⨆ ζ ∈ S, ((r₀ + f ζ : ℝ) : EReal) := by
  have hstep (u : ι → EReal) :
      (r₀ : EReal) + ⨆ ζ, u ζ = ⨆ ζ, ((r₀ : EReal) + u ζ) := by
    refine le_antisymm ?_ (iSup_le fun ζ ↦ add_le_add le_rfl (le_iSup u ζ))
    rw [add_comm, ← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot r₀))
      (Or.inl (EReal.coe_ne_top r₀))]
    exact iSup_le fun ζ ↦ (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot r₀))
      (Or.inl (EReal.coe_ne_top r₀))).2
      (by rw [add_comm]; exact le_iSup (fun ξ ↦ (r₀ : EReal) + u ξ) ζ)
  rw [hstep]
  refine iSup_congr fun ζ ↦ ?_
  by_cases hζ : ζ ∈ S
  · simp [hζ, EReal.coe_add]
  · simp [hζ]

private lemma coe_add_iSup_affine {E F : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (A : F →ₗ[ℝ] E) (Z : Set F) (u₀ : E) (ψ : StrongDual ℝ E) :
    (ψ u₀ : EReal) + ⨆ ζ ∈ Z, (ψ (A ζ) : EReal) =
      ⨆ u ∈ (fun ζ ↦ u₀ + A ζ) '' Z, (ψ u : EReal) := by
  rw [iSup_coe_add_iSup_biSup]
  refine le_antisymm (iSup₂_le fun ζ hζ ↦ ?_) (iSup₂_le fun u hu ↦ ?_)
  · refine le_iSup₂_of_le (u₀ + A ζ) ⟨ζ, hζ, rfl⟩ ?_
    simp [map_add]
  · rcases hu with ⟨ζ, hζ, rfl⟩
    refine le_iSup₂_of_le ζ hζ ?_
    simp [map_add]

/-- **Ben-Tal–den Hertog–Vial concave robust reformulation theorem (finite-dimensional
normed form).** Let `E` be a finite-dimensional real normed space, `A : F →ₗ[ℝ] E`,
`Z : Set F` convex, `u₀ : E`, `U := (fun ζ ↦ u₀ + A ζ) '' Z ⊆ domA`, and `h : E → ℝ` concave on
`domA`. Under the relative-interior qualification
`(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty`, the robust constraint
`∀ u ∈ U, h u ≤ r` (written as `(⨆ u ∈ U, (h u : EReal)) ≤ (r : EReal)`) holds if and only if
there exists `ψ : StrongDual ℝ E` satisfying `(ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) -
concaveConjugate (topDualPairing ℝ E).flip h domA ψ ≤ (r : EReal)`. -/
theorem iSup_le_iff_exists_concaveConjugate_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommMonoid F] [Module ℝ F]
    (A : F →ₗ[ℝ] E) {Z : Set F} (u₀ : E) {domA : Set E} {h : E → ℝ}
    (hZ : Convex ℝ Z)
    (hU_sub : (fun ζ ↦ u₀ + A ζ) '' Z ⊆ domA)
    (hh : ConcaveOn ℝ domA h)
    (hri : (intrinsicInterior ℝ ((fun ζ ↦ u₀ + A ζ) '' Z) ∩
      intrinsicInterior ℝ domA).Nonempty)
    (r : ℝ) :
    (⨆ u ∈ (fun ζ ↦ u₀ + A ζ) '' Z, (h u : EReal)) ≤ (r : EReal) ↔
      ∃ ψ : StrongDual ℝ E,
        (ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) -
          concaveConjugate (topDualPairing ℝ E).flip h domA ψ ≤ (r : EReal) := by
  let U : Set E := (fun ζ ↦ u₀ + A ζ) '' Z
  obtain ⟨x₀, hx₀_U_int, hx₀_dom_int⟩ := hri
  have hx₀_U : x₀ ∈ U := intrinsicInterior_subset hx₀_U_int
  have hx₀_dom : x₀ ∈ domA := intrinsicInterior_subset hx₀_dom_int
  constructor
  · intro hsup
    have hU_le : ∀ u ∈ U, h u ≤ r := fun u hu ↦
      EReal.coe_le_coe_iff.1 ((le_biSup (fun x ↦ (h x : EReal)) hu).trans hsup)
    have hU_eq : U = u₀ +ᵥ (A '' Z) := by
      ext u
      simp only [U, mem_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      refine exists_congr fun ζ ↦ and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ by rw [← h, neg_add_cancel_left], fun h ↦ by rw [h, add_neg_cancel_left]⟩
    have hU_conv : Convex ℝ U := hU_eq ▸ (hZ.linear_image A).vadd u₀
    let A₁ : Set (E × ℝ) := U ×ˢ Set.Ici r
    let A₂ : Set (E × ℝ) := {q : E × ℝ | q.1 ∈ domA ∧ q.2 ≤ h q.1}
    let C : Set (E × ℝ) := A₁ - A₂
    have hA₁_conv : Convex ℝ A₁ := hU_conv.prod (convex_Ici r)
    have hA₂_conv : Convex ℝ A₂ := by
      intro p hp q hq a b ha hb hab
      refine ⟨hh.1 hp.1 hq.1 ha hb hab, ?_⟩
      calc
        (a • p + b • q).2 = a * p.2 + b * q.2 := by simp [smul_eq_mul]
        _ ≤ a * h p.1 + b * h q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
        _ ≤ h (a • p.1 + b • q.1) := hh.2 hp.1 hq.1 ha hb hab
    have hC_conv : Convex ℝ C := hA₁_conv.sub hA₂_conv
    have hC_nonempty : C.Nonempty :=
      ⟨(x₀, r) - (x₀, h x₀), Set.sub_mem_sub ⟨hx₀_U, le_rfl⟩ ⟨hx₀_dom, le_rfl⟩⟩
    have h0_not_int : (0 : E × ℝ) ∉ intrinsicInterior ℝ C := by
      intro h0_int
      have hdir : ((0 : E), (1 : ℝ)) ∈ (affineSpan ℝ C).direction := by
        rw [direction_affineSpan]
        have hp₀ : (x₀, r) - (x₀, h x₀) ∈ C :=
          Set.sub_mem_sub ⟨hx₀_U, le_rfl⟩ ⟨hx₀_dom, le_rfl⟩
        have hp₁ : (x₀, r + 1) - (x₀, h x₀) ∈ C :=
          Set.sub_mem_sub ⟨hx₀_U, show r ≤ r + 1 by linarith⟩ ⟨hx₀_dom, le_rfl⟩
        have hv : ((x₀, r + 1) - (x₀, h x₀)) -ᵥ ((x₀, r) - (x₀, h x₀)) =
            ((0 : E), (1 : ℝ)) := by
          ext <;> simp
        exact hv ▸ vsub_mem_vectorSpan ℝ hp₁ hp₀
      have hev := eventually_add_smul_mem_of_mem_intrinsicInterior h0_int hdir
      obtain ⟨ε, hε_mem, hε_neg⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio 0))).exists
      have hε_lt : ε < 0 := mem_Iio.1 hε_neg
      have hmemC : ((0 : E), ε) ∈ C := by simpa using hε_mem
      rcases Set.mem_sub.1 hmemC with ⟨p, hp, q, hq, hpq⟩
      have hpq1 : p.1 - q.1 = 0 := congrArg Prod.fst hpq
      have hpq2 : p.2 - q.2 = ε := congrArg Prod.snd hpq
      have hpeq : p.1 = q.1 := sub_eq_zero.1 hpq1
      have hle_r : h p.1 ≤ r := hU_le p.1 hp.1
      have hq_le : q.2 ≤ h p.1 := hpeq ▸ hq.2
      have hp_ge : r ≤ p.2 := hp.2
      linarith
    obtain ⟨L, hL_le, ⟨z₀, hz₀_C, hLz₀_lt⟩⟩ :=
      Convex.exists_strongDual_forall_le_and_exists_lt_of_notMem_intrinsicInterior
        hC_conv hC_nonempty h0_not_int
    rw [map_zero] at hL_le hLz₀_lt
    let ψ₀ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let μ : ℝ := L ((0 : E), (1 : ℝ))
    have hL_decomp (x : E) (t : ℝ) : L (x, t) = ψ₀ x + μ * t := by
      have hpair : (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
      rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm]
      rfl
    have hL_pair_le {p q : E × ℝ} (hp : p ∈ A₁) (hq : q ∈ A₂) : L p ≤ L q := by
      have h := hL_le (p - q) (Set.sub_mem_sub hp hq)
      rw [map_sub] at h
      linarith
    have hμ_nonpos : μ ≤ 0 := by
      let t : ℝ := max 0 (h x₀ - r) + 1
      have ht_pos : 0 < t := by positivity
      have h1 : (x₀, r + t) ∈ A₁ := ⟨hx₀_U, show r ≤ r + t by linarith⟩
      have h2 : (x₀, h x₀) ∈ A₂ := ⟨hx₀_dom, le_rfl⟩
      have hle := hL_pair_le h1 h2
      rw [hL_decomp, hL_decomp] at hle
      have hdiff_pos : 0 < r + t - h x₀ := by
        have : h x₀ - r ≤ max 0 (h x₀ - r) := le_max_right _ _
        linarith
      nlinarith
    have hμ_ne_zero : μ ≠ 0 := by
      intro hμ0
      have hψ₀_le {u y : E} (hu : u ∈ U) (hy : y ∈ domA) : ψ₀ u ≤ ψ₀ y := by
        have hle := hL_pair_le (p := (u, r)) (q := (y, h y)) ⟨hu, le_rfl⟩ ⟨hy, le_rfl⟩
        simp only [hL_decomp, hμ0, zero_mul, add_zero] at hle
        exact hle
      have hψ₀_U {u : E} (hu : u ∈ U) : ψ₀ u = ψ₀ x₀ := by
        refine le_antisymm (hψ₀_le hu hx₀_dom) ?_
        have hdir : u - x₀ ∈ (affineSpan ℝ U).direction := by
          rw [direction_affineSpan]
          exact vsub_mem_vectorSpan ℝ hu hx₀_U
        have hev := eventually_add_smul_mem_of_mem_intrinsicInterior hx₀_U_int hdir
        obtain ⟨ε, hε_mem, hε_neg⟩ :=
          ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio 0))).exists
        have hε_lt : ε < 0 := mem_Iio.1 hε_neg
        have hle := hψ₀_le hε_mem hx₀_dom
        rw [map_add, map_smul, map_sub, smul_eq_mul] at hle
        nlinarith
      have hψ₀_dom {y : E} (hy : y ∈ domA) : ψ₀ y = ψ₀ x₀ := by
        refine le_antisymm ?_ (hψ₀_le hx₀_U hy)
        have hdir : y - x₀ ∈ (affineSpan ℝ domA).direction := by
          rw [direction_affineSpan]
          exact vsub_mem_vectorSpan ℝ hy hx₀_dom
        have hev := eventually_add_smul_mem_of_mem_intrinsicInterior hx₀_dom_int hdir
        obtain ⟨ε, hε_mem, hε_neg⟩ :=
          ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio 0))).exists
        have hε_lt : ε < 0 := mem_Iio.1 hε_neg
        have hle := hψ₀_le hx₀_U hε_mem
        rw [map_add, map_smul, map_sub, smul_eq_mul] at hle
        nlinarith
      rcases Set.mem_sub.1 hz₀_C with ⟨p, hp, q, hq, rfl⟩
      rw [map_sub] at hLz₀_lt
      simp only [hL_decomp, hμ0, zero_mul, add_zero, hψ₀_U hp.1, hψ₀_dom hq.1, sub_self] at hLz₀_lt
      exact lt_irrefl 0 hLz₀_lt
    have hμ_neg : μ < 0 := lt_of_le_of_ne hμ_nonpos hμ_ne_zero
    have hnegμ_pos : 0 < -μ := neg_pos.2 hμ_neg
    let ψ : StrongDual ℝ E := (-μ)⁻¹ • ψ₀
    refine ⟨ψ, ?_⟩
    rw [coe_add_iSup_affine A Z u₀ ψ]
    have hsep {u y : E} (hu : u ∈ U) (hy : y ∈ domA) : ψ u ≤ ψ y - h y + r := by
      have hle := hL_pair_le (p := (u, r)) (q := (y, h y)) ⟨hu, le_rfl⟩ ⟨hy, le_rfl⟩
      rw [hL_decomp, hL_decomp] at hle
      have hmul : (-μ)⁻¹ * (ψ₀ u + μ * r) ≤ (-μ)⁻¹ * (ψ₀ y + μ * h y) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hnegμ_pos.le)
      have hinv : (-μ)⁻¹ * μ = -1 := by
        rw [inv_neg, neg_mul, inv_mul_cancel₀ hμ_ne_zero]
      have hψ_apply (x : E) : ψ x = (-μ)⁻¹ * ψ₀ x := by simp [ψ]
      rw [hψ_apply u, hψ_apply y]
      have h1 : (-μ)⁻¹ * (ψ₀ u + μ * r) = (-μ)⁻¹ * ψ₀ u - r := by
        rw [mul_add, ← mul_assoc, hinv]; ring
      have h2 : (-μ)⁻¹ * (ψ₀ y + μ * h y) = (-μ)⁻¹ * ψ₀ y - h y := by
        rw [mul_add, ← mul_assoc, hinv]; ring
      linarith
    set S : EReal := ⨆ u ∈ U, (ψ u : EReal)
    set K : EReal := concaveConjugate (topDualPairing ℝ E).flip h domA ψ
    have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ by
      have hle : (ψ x₀ : EReal) ≤ S := le_biSup (fun u ↦ (ψ u : EReal)) hx₀_U
      rw [hbot, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    have hS_le_y {y : E} (hy : y ∈ domA) : S ≤ ((ψ y - h y + r : ℝ) : EReal) :=
      iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.2 (hsep hu hy)
    have hS_ne_top : S ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hS_le_y hx₀_dom)
    have hK_ge : ((S.toReal - r : ℝ) : EReal) ≤ K := by
      rw [le_concaveConjugate_iff]
      intro y hy
      simp only [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff]
      have hle : (S.toReal : EReal) ≤ ((ψ y - h y + r : ℝ) : EReal) := by
        rw [EReal.coe_toReal hS_ne_top hS_ne_bot]
        exact hS_le_y hy
      rw [EReal.coe_le_coe_iff] at hle
      linarith
    have hK_ne_top : K ≠ ⊤ :=
      concaveConjugate_ne_top_of_nonempty (topDualPairing ℝ E).flip h ⟨x₀, hx₀_dom⟩ ψ
    have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
      rw [hbot, le_bot_iff] at hK_ge
      exact EReal.coe_ne_bot _ hK_ge
    rw [← EReal.coe_toReal hS_ne_top hS_ne_bot, ← EReal.coe_toReal hK_ne_top hK_ne_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hK_ne_top hK_ne_bot, EReal.coe_le_coe_iff] at hK_ge
    linarith
  · rintro ⟨ψ, hdual⟩
    rw [coe_add_iSup_affine A Z u₀ ψ] at hdual
    set S : EReal := ⨆ u ∈ U, (ψ u : EReal)
    set K : EReal := concaveConjugate (topDualPairing ℝ E).flip h domA ψ
    have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ by
      have hle : (ψ x₀ : EReal) ≤ S := le_biSup (fun u ↦ (ψ u : EReal)) hx₀_U
      rw [hbot, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    have hK_ne_top : K ≠ ⊤ :=
      concaveConjugate_ne_top_of_nonempty (topDualPairing ℝ E).flip h ⟨x₀, hx₀_dom⟩ ψ
    have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
      have hnegK : -K ≠ ⊥ := fun h ↦ hK_ne_top (EReal.neg_eq_bot_iff.1 h)
      rw [htop, sub_eq_add_neg, EReal.top_add_of_ne_bot hnegK, top_le_iff] at hdual
      exact EReal.coe_ne_top r hdual
    have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
      rw [hbot, sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot hS_ne_bot,
        top_le_iff] at hdual
      exact EReal.coe_ne_top r hdual
    rw [← EReal.coe_toReal hS_ne_top hS_ne_bot, ← EReal.coe_toReal hK_ne_top hK_ne_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hdual
    refine iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.2 ?_
    have hψu : ψ u ≤ S.toReal := by
      have hle : (ψ u : EReal) ≤ (S.toReal : EReal) := by
        rw [EReal.coe_toReal hS_ne_top hS_ne_bot]
        exact le_biSup (fun x ↦ (ψ x : EReal)) hu
      exact EReal.coe_le_coe_iff.1 hle
    have hKu : K.toReal ≤ ψ u - h u := by
      have hle : (K.toReal : EReal) ≤ ((ψ u - h u : ℝ) : EReal) := by
        rw [EReal.coe_toReal hK_ne_top hK_ne_bot]
        simpa [LinearMap.flip_apply, topDualPairing_apply] using
          concaveConjugate_le (topDualPairing ℝ E).flip h (hU_sub hu) ψ
      exact EReal.coe_le_coe_iff.1 hle
    linarith

private lemma piDotPairing_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : ι → ℝ) (ζ : κ → ℝ) :
    piDotPairing ι (A *ᵥ ζ) v = piDotPairing κ ζ (Aᵀ *ᵥ v) := by
  simp only [piDotPairing_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma concaveConjugate_topDualPairing_piDotPairing {ι : Type*} [Fintype ι]
    (h : (ι → ℝ) → ℝ) (domA : Set (ι → ℝ)) (v : ι → ℝ) :
    concaveConjugate (topDualPairing ℝ (ι → ℝ)).flip h domA
        (LinearMap.toContinuousLinearMap ((piDotPairing ι).flip v)) =
      concaveConjugate (piDotPairing ι) h domA v := by
  rw [concaveConjugate_apply, concaveConjugate_apply]
  refine iInf_congr fun y ↦ iInf_congr fun _ ↦ ?_
  simp [LinearMap.flip_apply, topDualPairing_apply]

/-- **Coordinate Euclidean / matrix form of the Ben-Tal–den Hertog–Vial concave robust
reformulation theorem.** On `ι → ℝ` and `κ → ℝ` (`[Fintype ι] [Fintype κ]`, in particular
`Fin L → ℝ` and `Fin K → ℝ`) with `A : Matrix ι κ ℝ`, `u₀ : ι → ℝ`, convex `Z : Set (κ → ℝ)`,
`U := (fun ζ ↦ u₀ + A *ᵥ ζ) '' Z ⊆ domA`, concave `h` on `domA`, and
`(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty`,
`(⨆ u ∈ U, (h u : EReal)) ≤ (r : EReal)` holds if and only if some `v : ι → ℝ` satisfies
`(piDotPairing ι u₀ v : EReal) + VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) -
concaveConjugate (piDotPairing ι) h domA v ≤ (r : EReal)`. -/
theorem pi_iSup_le_iff_exists_concaveConjugate_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {Z : Set (κ → ℝ)} (u₀ : ι → ℝ) {domA : Set (ι → ℝ)}
    {h : (ι → ℝ) → ℝ} (hZ : Convex ℝ Z)
    (hU_sub : (fun ζ ↦ u₀ + A *ᵥ ζ) '' Z ⊆ domA)
    (hh : ConcaveOn ℝ domA h)
    (hri : (intrinsicInterior ℝ ((fun ζ ↦ u₀ + A *ᵥ ζ) '' Z) ∩
      intrinsicInterior ℝ domA).Nonempty)
    (r : ℝ) :
    (⨆ u ∈ (fun ζ ↦ u₀ + A *ᵥ ζ) '' Z, (h u : EReal)) ≤ (r : EReal) ↔
      ∃ v : ι → ℝ,
        (piDotPairing ι u₀ v : EReal) +
          VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) -
          concaveConjugate (piDotPairing ι) h domA v ≤ (r : EReal) := by
  have hmain := iSup_le_iff_exists_concaveConjugate_le A.mulVecLin u₀ hZ
    (by simpa [Matrix.mulVecLin_apply] using hU_sub) hh
    (by simpa [Matrix.mulVecLin_apply] using hri) r
  simp only [Matrix.mulVecLin_apply] at hmain
  have hobj_eq (v : ι → ℝ) :
      let ψ := LinearMap.toContinuousLinearMap ((piDotPairing ι).flip v)
      (ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A *ᵥ ζ) : EReal)) -
          concaveConjugate (topDualPairing ℝ (ι → ℝ)).flip h domA ψ =
        (piDotPairing ι u₀ v : EReal) +
          VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) -
          concaveConjugate (piDotPairing ι) h domA v := by
    intro ψ
    have hu₀ : ψ u₀ = piDotPairing ι u₀ v := by simp [ψ, LinearMap.flip_apply]
    have hsup : (⨆ ζ ∈ Z, (ψ (A *ᵥ ζ) : EReal)) =
        VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) := by
      rw [VariationalAnalysis.supportFun_apply]
      refine iSup_congr fun ζ ↦ iSup_congr fun _ ↦ ?_
      dsimp only [ψ]
      rw [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, piDotPairing_mulVec]
    rw [hu₀, hsup, concaveConjugate_topDualPairing_piDotPairing]
  rw [hmain]
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨v, rfl⟩ := exists_eq_toContinuousLinearMap_piDotPairing ψ
    exact ⟨v, (hobj_eq v).symm ▸ hψ⟩
  · rintro ⟨v, hv⟩
    exact ⟨LinearMap.toContinuousLinearMap ((piDotPairing ι).flip v), (hobj_eq v).trans_le hv⟩

end ConcaveRobust

/-! ### Sharpness counterexample -/

section Sharpness

/-- **Sharpness counterexample for relative-interior qualification.** On `E = ℝ`, `domA = Set.Ici
(0 : ℝ)`, `U = {0}` (`A = 0`, `u₀ = 0`, `Z = {0}`), and `h u = if 0 < u then 1 else 0`, all
hypotheses of `VariationalAnalysis.iSup_le_iff_exists_concaveConjugate_le` hold except
`(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty` (even though
`u₀ ∈ intrinsicInterior ℝ U` and `U ⊆ domA`), yet `⨆ u ∈ U, (h u : EReal) = 0 ≤ 0` while every
`ψ : StrongDual ℝ ℝ` gives a dual value strictly above `1 / 2` (so both `r = 0` and `r = 1 / 2`
fail the robust dual inequality). -/
theorem exists_not_iSup_le_iff_without_intrinsicInterior_inter :
    let h : ℝ → ℝ := fun u ↦ if 0 < u then 1 else 0
    let domA : Set ℝ := Set.Ici 0
    let A : ℝ →ₗ[ℝ] ℝ := 0
    let u₀ : ℝ := 0
    let Z : Set ℝ := {0}
    let U : Set ℝ := (fun ζ ↦ u₀ + A ζ) '' Z
    Convex ℝ Z ∧ U ⊆ domA ∧ u₀ ∈ intrinsicInterior ℝ U ∧ ConcaveOn ℝ domA h ∧
      intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA = ∅ ∧
      (⨆ u ∈ U, (h u : EReal)) = 0 ∧
      ((⨆ u ∈ U, (h u : EReal)) ≤ ((1 / 2 : ℝ) : EReal)) ∧
      ¬ ∃ ψ : StrongDual ℝ ℝ,
        (ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) -
          concaveConjugate (topDualPairing ℝ ℝ).flip h domA ψ ≤ ((1 / 2 : ℝ) : EReal) := by
  intro h domA A u₀ Z U
  have hU_eq : U = {0} := by
    ext u
    simp only [U, u₀, A, Z, mem_image, mem_singleton_iff, LinearMap.zero_apply, add_zero,
      exists_eq_left, eq_comm]
  have hU_sub : U ⊆ domA := by rw [hU_eq]; simp [domA]
  have hu₀_int : u₀ ∈ intrinsicInterior ℝ U := by
    rw [hU_eq, intrinsicInterior_singleton]
    exact mem_singleton 0
  have hh_conv : ConcaveOn ℝ domA h := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [h, smul_eq_mul]
    by_cases hx_pos : 0 < x <;> by_cases hy_pos : 0 < y
    · have hcomb : 0 < a * x + b * y := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy_pos
        · nlinarith [mul_nonneg hb hy]
      simp [hx_pos, hy_pos, hcomb, hab]
    · have hy0 : y = 0 := le_antisymm (not_lt.1 hy_pos) hy
      subst hy0
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, hx_pos]
      split_ifs with hax
      · linarith
      · have hax0 : a * x = 0 := le_antisymm (not_lt.1 hax) (mul_nonneg ha hx)
        rcases mul_eq_zero.1 hax0 with rfl | rfl
        · simp
        · exact absurd rfl hx_pos.ne'
    · have hx0 : x = 0 := le_antisymm (not_lt.1 hx_pos) hx
      subst hx0
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, zero_add, hy_pos]
      split_ifs with hby
      · linarith
      · have hby0 : b * y = 0 := le_antisymm (not_lt.1 hby) (mul_nonneg hb hy)
        rcases mul_eq_zero.1 hby0 with rfl | rfl
        · simp
        · exact absurd rfl hy_pos.ne'
    · have hx0 : x = 0 := le_antisymm (not_lt.1 hx_pos) hx
      have hy0 : y = 0 := le_antisymm (not_lt.1 hy_pos) hy
      subst hx0 hy0
      simp
  have h0_not_int_domA : (0 : ℝ) ∉ intrinsicInterior ℝ domA := fun hmem ↦ by
    have hdir : (1 : ℝ) ∈ (affineSpan ℝ domA).direction := by
      rw [direction_affineSpan]
      simpa using vsub_mem_vectorSpan ℝ (show (1 : ℝ) ∈ domA by norm_num [domA])
        (show (0 : ℝ) ∈ domA by norm_num [domA])
    have hev := eventually_add_smul_mem_of_mem_intrinsicInterior hmem hdir
    obtain ⟨ε, hε_mem, hε_neg⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio 0))).exists
    simp only [zero_add, smul_eq_mul, mul_one, domA, mem_Ici] at hε_mem
    have hε_lt : ε < 0 := mem_Iio.1 hε_neg
    linarith
  have hdisj_int : intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA = ∅ := by
    rw [hU_eq, intrinsicInterior_singleton]
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact h0_not_int_domA
  have hsup0 : (⨆ u ∈ U, (h u : EReal)) = 0 := by
    rw [hU_eq]
    simp [h]
  refine ⟨convex_singleton 0, hU_sub, hu₀_int, hh_conv, hdisj_int, hsup0,
    by rw [hsup0, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num, ?_⟩
  rintro ⟨ψ, hdual⟩
  have hsupZ : (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) = 0 := by simp [Z, A]
  have hψu₀ : (ψ u₀ : EReal) = 0 := by simp [u₀]
  rw [hψu₀, hsupZ, zero_add, zero_sub] at hdual
  have hψ_eval (y : ℝ) : ψ y = y * ψ 1 := by
    conv_lhs => rw [show y = y • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  have hneg_conj_gt : ((1 / 2 : ℝ) : EReal) <
      -concaveConjugate (topDualPairing ℝ ℝ).flip h domA ψ := by
    rw [EReal.lt_neg_comm]
    rcases lt_or_ge (ψ 1) 0 with hψ1 | hψ1
    · have hy_pos : 0 < (-1 : ℝ) / ψ 1 := div_pos_of_neg_of_neg (by norm_num) hψ1
      have hle := concaveConjugate_le (topDualPairing ℝ ℝ).flip h
        (show (-1 : ℝ) / ψ 1 ∈ domA by exact hy_pos.le) ψ
      simp only [LinearMap.flip_apply, topDualPairing_apply] at hle
      rw [hψ_eval ((-1 : ℝ) / ψ 1)] at hle
      have hval : (-1 : ℝ) / ψ 1 * ψ 1 = -1 := div_mul_cancel₀ _ hψ1.ne
      rw [hval] at hle
      simp only [h, hy_pos, ↓reduceIte] at hle
      exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))
    · let y : ℝ := 1 / (4 * (ψ 1 + 1))
      have hy_pos : 0 < y := by positivity
      have hle := concaveConjugate_le (topDualPairing ℝ ℝ).flip h
        (show y ∈ domA by exact hy_pos.le) ψ
      simp only [LinearMap.flip_apply, topDualPairing_apply] at hle
      rw [hψ_eval y] at hle
      have hmul_lt : y * ψ 1 < 1 / 4 := by
        have hp : 0 < 4 * (ψ 1 + 1) := by positivity
        rw [show y * ψ 1 = ψ 1 / (4 * (ψ 1 + 1)) by ring, div_lt_div_iff₀ hp (by norm_num)]
        linarith
      simp only [h, hy_pos, ↓reduceIte] at hle
      exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  exact (hneg_conj_gt.trans_le hdual).false

end Sharpness

end VariationalAnalysis
