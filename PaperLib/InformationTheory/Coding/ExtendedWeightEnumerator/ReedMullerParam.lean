module

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Affine-Linear Parameterization and Rank Enumeration for First-Order Reed--Muller Codes

This module establishes the affine-linear parameterization, dimension, fiber Hamming weights, and
minimum distance of the first-order generalized $q$-ary Reed--Muller code $\mathcal{R}_q(1, m)$
(`TauCeti.reedMullerCode F 1 m`) and its scalar extensions, together with Gaussian $q$-binomial
enumeration of $F$-linear maps $F^m \to E$ of prescribed rank:

1. **Affine-linear parameterization, dimension, and minimum distance**:
   - `InformationTheory.ReedMuller.reedMullerCodeOneExtensionEquiv` and
     `InformationTheory.ReedMuller.reedMullerCodeOneEquiv`: canonical linear isomorphisms
     identifying `(reedMullerCode F 1 m).extensionCode E` with `E × ((Fin m → F) →ₗ[F] E)` via
     `(b₀, L) ↦ fun v ↦ b₀ + L v`.
   - `InformationTheory.ReedMuller.finrank_reedMullerCode_one`:
     $\dim_F \mathcal{R}_q(1, m) = m + 1$ for all $m \in \mathbb{N}$.
   - `InformationTheory.ReedMuller.hammingNorm_affineLinear`: exact Hamming weight of
     `fun v ↦ b₀ + L v` in terms of `t = dim (range L)` and whether `b₀ ∈ range L`.
   - `InformationTheory.ReedMuller.hammingMinDist_reedMullerCode_one`:
     $d_{\min}(\mathcal{R}_q(1, m)) = (q - 1) q^{m - 1}$ for $m \ge 1$.
2. **Enumeration of linear maps of prescribed rank**:
   - `InformationTheory.ReedMuller.int_natCard_linearIndependent_fin` and
     `InformationTheory.ReedMuller.int_natCard_linearMap_finrank_range_eq`: closed formulas in
     Gaussian $q$-binomial coefficients (`qBinom`) for linearly independent $t$-tuples in a finite
     $F$-vector space and $F$-linear maps $F^m \to E$ of rank $t$.

## Main declarations

* `InformationTheory.ReedMuller.reedMullerCodeOneExtensionEquiv`,
  `InformationTheory.ReedMuller.reedMullerCodeOneEquiv`,
  `InformationTheory.ReedMuller.finrank_reedMullerCode_one`,
  `InformationTheory.ReedMuller.hammingNorm_affineLinear`,
  `InformationTheory.ReedMuller.hammingMinDist_reedMullerCode_one`.
* `InformationTheory.ReedMuller.int_natCard_linearIndependent_fin`,
  `InformationTheory.ReedMuller.int_natCard_linearMap_finrank_range_eq`.

## Verification status

All declarations in this module are proved without `sorry` under standard Lean axioms.

## References

* Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi, *The DNA Coverage Depth Problem: Duality,
  Weight Distributions, and Applications*, arXiv:2603.06489 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace InformationTheory.ReedMuller

open Finset Submodule TauCeti TauCeti.LinearCode InformationTheory
open scoped BigOperators

/-! ### 1. Affine-linear parameterization, dimension, and minimum distance -/

section AffineLinearParameterization

private lemma monomialFun_single_one {R : Type*} [CommSemiring R] {m : ℕ} (k : Fin m) :
    monomialFun R (Pi.single k 1) = fun v : Fin m → R ↦ v k := by
  ext v
  rw [monomialFun_apply, Fintype.prod_eq_single k
    (fun j hjk ↦ by rw [Pi.single_eq_of_ne hjk, pow_zero]), Pi.single_eq_same, pow_one]

private lemma const_one_mem_reedMullerCode_one (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (fun _ : Fin m → F ↦ (1 : F)) ∈ reedMullerCode F 1 m := by
  have hmem := monomialFun_mem_reedMullerCode F (r := 1) (i := (0 : Fin m → ℕ))
    (mem_reducedExponents_iff.mpr fun _ ↦ Fintype.card_pos) (by simp)
  rwa [monomialFun_zero] at hmem

private lemma coord_mem_reedMullerCode_one (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (k : Fin m) :
    (fun v : Fin m → F ↦ v k) ∈ reedMullerCode F 1 m := by
  rw [← monomialFun_single_one k]
  refine monomialFun_mem_reedMullerCode F (mem_reducedExponents_iff.mpr fun j ↦ ?_) ?_
  · by_cases hjk : j = k
    · subst hjk; rw [Pi.single_eq_same]; exact Fintype.one_lt_card
    · rw [Pi.single_eq_of_ne hjk]; exact Fintype.card_pos
  · rw [Fintype.sum_eq_single k (fun j hjk ↦ by simp [Pi.single_eq_of_ne hjk])]; simp

private lemma eq_zero_or_eq_single_of_mem_reducedExponentsLE_one {q m : ℕ} {i : Fin m → ℕ}
    (hi : i ∈ reducedExponentsLE q 1 m) :
    i = 0 ∨ ∃ k : Fin m, i = Pi.single k 1 := by
  have hle_int := (mem_reducedExponentsLE_iff.mp hi).2
  rw [← Nat.cast_sum] at hle_int
  have hle : ∑ j : Fin m, i j ≤ 1 := by omega
  by_cases hall : ∀ k : Fin m, i k = 0
  · exact .inl (funext hall)
  · push Not at hall
    rcases hall with ⟨k, hk⟩
    refine .inr ⟨k, ?_⟩
    have hik_le : i k ≤ ∑ j : Fin m, i j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    have hik : i k = 1 := by omega
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [hik]
    · have hadd : i k + i j ≤ ∑ l : Fin m, i l :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k) (Finset.mem_univ j)
          (Ne.symm hjk)
      have hij : i j = 0 := by omega
      simp [Pi.single_eq_of_ne hjk, hij]

/-- Canonical $E$-linear isomorphism identifying the extension code
`(reedMullerCode F 1 m).extensionCode E` with `E × ((Fin m → F) →ₗ[F] E)` via
`(b₀, L) ↦ fun v ↦ b₀ + L v`. -/
noncomputable def reedMullerCodeOneExtensionEquiv {F : Type*} [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] (m : ℕ) :
    (E × ((Fin m → F) →ₗ[F] E)) ≃ₗ[E] (reedMullerCode F 1 m).extensionCode E := by
  let raw : (E × ((Fin m → F) →ₗ[F] E)) →ₗ[E] ((Fin m → F) → E) :=
    { toFun := fun p v ↦ p.1 + p.2 v
      map_add' := fun p q ↦ by ext v; simp; abel
      map_smul' := fun c p ↦ by ext v; simp [mul_add] }
  have hmem : ∀ p : E × ((Fin m → F) →ₗ[F] E),
      raw p ∈ (reedMullerCode F 1 m).extensionCode E := by
    rintro ⟨b₀, L⟩
    have hdecomp : raw (b₀, L) =
        b₀ • (fun v : Fin m → F ↦ algebraMap F E ((fun _ ↦ (1 : F)) v)) +
          ∑ k : Fin m, L (Pi.single k 1) •
            (fun v : Fin m → F ↦ algebraMap F E ((fun u : Fin m → F ↦ u k) v)) := by
      ext v
      have hv : v = ∑ k : Fin m, v k • Pi.single k (1 : F) := by ext j; simp [Pi.single_apply]
      have hLv : L v = ∑ k : Fin m, L (Pi.single k 1) * algebraMap F E (v k) := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, Algebra.smul_def, mul_comm]
      simp [raw, hLv]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _
        (algebraMap_comp_mem_extensionCode E (const_one_mem_reedMullerCode_one F m)))
      (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (algebraMap_comp_mem_extensionCode E (coord_mem_reedMullerCode_one F k)))
  let codRes : (E × ((Fin m → F) →ₗ[F] E)) →ₗ[E] (reedMullerCode F 1 m).extensionCode E :=
    raw.codRestrict ((reedMullerCode F 1 m).extensionCode E) hmem
  refine LinearEquiv.ofBijective codRes ⟨?_, ?_⟩
  · intro p₁ p₂ hp
    have hsub : codRes (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
    have h0 : ∀ v : Fin m → F, (p₁ - p₂).1 + (p₁ - p₂).2 v = 0 := fun v ↦
      congrFun (congrArg Subtype.val hsub) v
    have hb₀ : (p₁ - p₂).1 = 0 := by simpa using h0 0
    have hL : (p₁ - p₂).2 = 0 := by
      refine LinearMap.ext fun v ↦ ?_
      have hv := h0 v
      rw [hb₀, zero_add] at hv
      exact hv
    exact sub_eq_zero.mp (Prod.ext hb₀ hL)
  · rintro ⟨y, hy⟩
    have hle : (reedMullerCode F 1 m).extensionCode E ≤ LinearMap.range raw := by
      rw [reedMullerCode_def, extensionCode_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rcases eq_zero_or_eq_single_of_mem_reducedExponentsLE_one hi with rfl | ⟨k, rfl⟩
      · exact ⟨(1, 0), by ext v; rw [monomialFun_zero]; simp [raw]⟩
      · exact ⟨(0, (Algebra.linearMap F E).comp (LinearMap.proj k)),
          by ext v; rw [monomialFun_single_one]; simp [raw]⟩
    obtain ⟨p, hp⟩ := hle hy
    exact ⟨p, Subtype.ext hp⟩

@[simp, grind =]
theorem coe_reedMullerCodeOneExtensionEquiv_apply {F : Type*} [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] (m : ℕ)
    (p : E × ((Fin m → F) →ₗ[F] E)) (v : Fin m → F) :
    ((reedMullerCodeOneExtensionEquiv E m p :
        (reedMullerCode F 1 m).extensionCode E) : (Fin m → F) → E) v =
      p.1 + p.2 v := (rfl)

/-- Canonical $F$-linear isomorphism identifying `reedMullerCode F 1 m` with
`F × ((Fin m → F) →ₗ[F] F)` via `(b₀, L) ↦ fun v ↦ b₀ + L v`. -/
noncomputable def reedMullerCodeOneEquiv (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (F × ((Fin m → F) →ₗ[F] F)) ≃ₗ[F] reedMullerCode F 1 m :=
  (reedMullerCodeOneExtensionEquiv F m).trans
    (LinearEquiv.ofEq _ _ (extensionCode_self (reedMullerCode F 1 m)))

@[simp, grind =]
theorem coe_reedMullerCodeOneEquiv_apply (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (p : F × ((Fin m → F) →ₗ[F] F)) (v : Fin m → F) :
    ((reedMullerCodeOneEquiv F m p : reedMullerCode F 1 m) : (Fin m → F) → F) v =
      p.1 + p.2 v := (rfl)

/-- For every finite field `F` and every `m : ℕ`, the first-order generalized Reed--Muller code
`reedMullerCode F 1 m` has dimension `m + 1`. -/
theorem finrank_reedMullerCode_one {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    Module.finrank F (reedMullerCode F 1 m) = m + 1 := by
  rw [← (reedMullerCodeOneEquiv F m).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_linearMap, Module.finrank_fin_fun, Module.finrank_self, mul_one, add_comm]

/-- Exact Hamming weight of an affine-linear map `fun v : Fin m → F ↦ b₀ + L v` into an
extension $E / F$: if `b₀ ∈ LinearMap.range L` then `wt = |F|^m - |F|^(m - dim(range L))`, and
otherwise `wt = |F|^m`. -/
theorem hammingNorm_affineLinear {F E : Type*} [Field F] [Fintype F] [Field E]
    [DecidableEq E] [Algebra F E] {m : ℕ} (b₀ : E) (L : (Fin m → F) →ₗ[F] E)
    [Decidable (b₀ ∈ LinearMap.range L)] :
    hammingNorm (fun v : Fin m → F ↦ b₀ + L v) =
      if b₀ ∈ LinearMap.range L then
        Fintype.card F ^ m - Fintype.card F ^ (m - Module.finrank F (LinearMap.range L))
      else Fintype.card F ^ m := by
  classical
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → F))) (p := fun v : Fin m → F ↦ b₀ + L v = 0)
  change #{v : Fin m → F | b₀ + L v = 0} + hammingNorm (fun v ↦ b₀ + L v) =
      #(Finset.univ : Finset (Fin m → F)) at hadd
  rw [Finset.card_univ, Fintype.card_pi_const] at hadd
  have hrn := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrn
  have hker_dim : Module.finrank F (LinearMap.ker L) =
      m - Module.finrank F (LinearMap.range L) := by omega
  split_ifs with hb₀
  · obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin m → F, L v₀ = -b₀ :=
      LinearMap.mem_range.mp ((LinearMap.range L).neg_mem hb₀)
    have hzero_card : #{v : Fin m → F | b₀ + L v = 0} =
        Fintype.card F ^ (m - Module.finrank F (LinearMap.range L)) := by
      let eKer : LinearMap.ker L ≃ {v : Fin m → F // b₀ + L v = 0} :=
        { toFun := fun w ↦ ⟨w.val + v₀, by
            rw [map_add, LinearMap.mem_ker.mp w.property, hv₀, zero_add, add_neg_cancel]⟩
          invFun := fun v ↦ ⟨v.val - v₀, LinearMap.mem_ker.mpr <| by
            have hv := eq_neg_of_add_eq_zero_right v.property
            rw [map_sub, hv, hv₀, sub_self]⟩
          left_inv := fun w ↦ Subtype.ext (add_sub_cancel_right w.val v₀)
          right_inv := fun v ↦ Subtype.ext (sub_add_cancel v.val v₀) }
      have hcard_ker : Fintype.card (LinearMap.ker L) =
          Fintype.card F ^ (m - Module.finrank F (LinearMap.range L)) := by
        rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L), hker_dim]
      rw [← Fintype.card_subtype, ← Fintype.card_congr eKer, hcard_ker]
    omega
  · have hempty : ({v : Fin m → F | b₀ + L v = 0} : Finset (Fin m → F)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine hb₀ ⟨-v, ?_⟩
      rw [map_neg]
      exact neg_eq_iff_add_eq_zero.mpr (add_comm (L v) b₀ ▸ hv)
    rw [hempty, Finset.card_empty, zero_add] at hadd
    exact hadd

/-- For `m ≥ 1`, the first-order generalized Reed--Muller code `reedMullerCode F 1 m` has minimum
Hamming distance `(|F| - 1) * |F| ^ (m - 1)`. -/
theorem hammingMinDist_reedMullerCode_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) :
    (reedMullerCode F 1 m : Set ((Fin m → F) → F)).hammingMinDist =
      (Fintype.card F - 1) * Fintype.card F ^ (m - 1) := by
  classical
  let q := Fintype.card F
  have hmul : q ^ m - q ^ (m - 1) = (q - 1) * q ^ (m - 1) := by
    have hm_eq : m = m - 1 + 1 := by omega
    conv_lhs => arg 1; rw [hm_eq, pow_succ']
    rw [Nat.sub_mul, one_mul]
  let k₀ : Fin m := ⟨0, hm⟩
  let c₀ : (Fin m → F) → F := fun v ↦ v k₀
  have hc₀_mem : c₀ ∈ reedMullerCode F 1 m := coord_mem_reedMullerCode_one F k₀
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (Pi.single k₀ 1)
    simp [c₀] at h1
  have hne_bot : (reedMullerCode F 1 m).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hc₀_ne (AddSubgroup.mem_bot.mp (hbot ▸ hc₀_mem))
  have hc₀_wt : hammingNorm c₀ = (q - 1) * q ^ (m - 1) := by
    have hc₀_eq : c₀ = fun v ↦ (0 : F) + LinearMap.proj (R := F) k₀ v := by ext v; simp [c₀]
    have hrange : LinearMap.range (LinearMap.proj (R := F) k₀ : (Fin m → F) →ₗ[F] F) = ⊤ :=
      top_unique fun a _ ↦ ⟨Pi.single k₀ a, by simp⟩
    rw [hc₀_eq, hammingNorm_affineLinear (F := F) (E := F),
      ite_eq_left_iff.mpr fun h ↦ absurd (Submodule.zero_mem _) h,
      hrange, finrank_top, Module.finrank_self, hmul]
  refine le_antisymm ?_ ?_
  · rw [← hc₀_wt]
    exact Set.hammingMinDist_le_hammingNorm (reedMullerCode F 1 m).zero_mem hc₀_mem hc₀_ne
  · refine (Set.le_hammingMinDist_iff_hammingNorm (E := (reedMullerCode F 1 m).toAddSubgroup)
      hne_bot).mpr fun c hc hc0 ↦ ?_
    obtain ⟨⟨b₀, L⟩, hp⟩ := (reedMullerCodeOneEquiv F m).surjective ⟨c, hc⟩
    have hc_eq : c = fun v ↦ b₀ + L v := congrArg Subtype.val hp.symm
    rw [hc_eq, hammingNorm_affineLinear (F := F) (E := F)]
    by_cases hL0 : L = 0
    · subst hL0
      have hb0_ne : b₀ ≠ 0 := fun hb0 ↦ hc0 (by rw [hc_eq, hb0]; ext v; simp)
      rw [ite_eq_right_iff.mpr fun h ↦ by simp [LinearMap.range_zero, hb0_ne] at h]
      calc (q - 1) * q ^ (m - 1)
          ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ (Nat.sub_le q 1)
        _ = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    · have hrange_top : LinearMap.range L = ⊤ := by
        obtain ⟨v₁, hv₁⟩ : ∃ v₁, L v₁ ≠ 0 := by
          by_contra! hall; exact hL0 (LinearMap.ext hall)
        refine top_unique fun a _ ↦ ⟨(a / L v₁) • v₁, ?_⟩
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ a hv₁]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hrange_top.symm ▸ Submodule.mem_top) h, hrange_top,
        finrank_top, Module.finrank_self, hmul]

end AffineLinearParameterization

/-! ### 2. Enumeration of linear maps $F^m \to E$ of prescribed rank -/

section LinearMapRankCount

private lemma linearIndependent_fin_cons_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {t : ℕ} (x : V) (u : Fin t → V) :
    LinearIndependent F (Fin.cons x u) ↔
      LinearIndependent F u ∧ x ∉ Submodule.span F (Set.range u) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h
    refine ⟨fun g hg j ↦ ?_, fun hx ↦ ?_⟩
    · have hg' : ∑ k : Fin (t + 1),
          (Fin.cons 0 g : Fin (t + 1) → F) k • (Fin.cons x u : Fin (t + 1) → V) k = 0 := by
        rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
        simpa using hg
      simpa using h (Fin.cons 0 g : Fin (t + 1) → F) hg' j.succ
    · rw [mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      have hc : ∑ k : Fin (t + 1),
          (Fin.cons (-1 : F) c : Fin (t + 1) → F) k •
            (Fin.cons (∑ i, c i • u i) u : Fin (t + 1) → V) k = 0 := by
        rw [Fin.sum_univ_succ, Fin.cons_zero, neg_one_smul]
        simp [neg_add_cancel]
      have h0 := h (Fin.cons (-1 : F) c : Fin (t + 1) → F) hc 0
      simp at h0
  · rintro ⟨hu, hx⟩ g hg
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
    simp only [Fin.cons_succ] at hg
    have hg0 : g 0 = 0 := by
      by_contra hne
      apply hx
      rw [mem_span_range_iff_exists_fun]
      refine ⟨fun j ↦ -(g 0)⁻¹ * g j.succ, ?_⟩
      have hsum_eq : g 0 • x = - ∑ j : Fin t, g j.succ • u j := eq_neg_of_add_eq_zero_left hg
      have hx_eq : x = (g 0)⁻¹ • (g 0 • x) := by rw [inv_smul_smul₀ hne]
      rw [hx_eq, hsum_eq, smul_neg, ← neg_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    intro k
    refine Fin.cases hg0 (fun j ↦ ?_) k
    rw [hg0, zero_smul, zero_add] at hg
    exact hu (fun j' ↦ g j'.succ) hg j

/-- Over a finite field `F` (`q = Fintype.card F`), the number of $F$-linearly independent tuples
`u : Fin t → V` in a finite $F$-vector space `V` (`r = Module.finrank F V`) equals
`∏ j ∈ Finset.range t, (q ^ r - q ^ j)` in `ℤ`. -/
theorem int_natCard_linearIndependent_fin {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (t : ℕ) :
    (Nat.card {u : Fin t → V // LinearIndependent F u} : ℤ) =
      ∏ j ∈ Finset.range t,
        ((Fintype.card F : ℤ) ^ Module.finrank F V - (Fintype.card F : ℤ) ^ j) := by
  classical
  cases nonempty_fintype V
  let bV := Module.Basis.ofVectorSpace F V
  have _ : Finite (Module.Basis.ofVectorSpaceIndex F V) := Finite.of_injective bV bV.injective
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex F V) := Fintype.ofFinite _
  have : Module.Finite F V := Module.Finite.of_basis bV
  induction t with
  | zero =>
    have _ : Unique {u : Fin 0 → V // LinearIndependent F u} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun x ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    simp
  | succ t ih =>
    let r := Module.finrank F V
    rcases le_or_gt r t with hrt | htr
    · have _ : IsEmpty {u : Fin (t + 1) → V // LinearIndependent F u} :=
        ⟨fun ⟨u, hu⟩ ↦ by
          have hle := hu.fintype_card_le_finrank
          rw [Fintype.card_fin] at hle; omega⟩
      rw [Nat.card_eq_zero.mpr (.inl inferInstance), Nat.cast_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hrt)) (sub_self _)
    · let S := {u : Fin t → V // LinearIndependent F u}
      let eCons : (Σ u : S, {x : V // x ∉ Submodule.span F (Set.range u.val)}) ≃
          {v : Fin (t + 1) → V // LinearIndependent F v} :=
        { toFun := fun ⟨u, x⟩ ↦ ⟨Fin.cons x.val u.val,
            (linearIndependent_fin_cons_iff x.val u.val).mpr ⟨u.property, x.property⟩⟩
          invFun := fun v ↦
            have hv := (linearIndependent_fin_cons_iff (v.val 0) (Fin.tail v.val)).mp
              (by simpa [Fin.cons_self_tail] using v.property)
            ⟨⟨Fin.tail v.val, hv.1⟩, ⟨v.val 0, hv.2⟩⟩
          left_inv := fun ⟨u, x⟩ ↦ by ext <;> simp
          right_inv := fun v ↦ Subtype.ext (Fin.cons_self_tail v.val) }
      rw [← Nat.card_congr eCons, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hfib : ∀ u : S, Fintype.card {x : V // x ∉ Submodule.span F (Set.range u.val)} =
          Fintype.card F ^ r - Fintype.card F ^ t := by
        intro u
        let W := Submodule.span F (Set.range u.val)
        have hWdim : Module.finrank F W = t := by
            rw [finrank_span_eq_card u.property, Fintype.card_fin]
        have hWcard : Fintype.card W = Fintype.card F ^ t := by
          rw [Module.card_eq_pow_finrank (K := F) (V := W), hWdim]
        have hVcard : Fintype.card V = Fintype.card F ^ r :=
          Module.card_eq_pow_finrank (K := F) (V := V)
        rw [Fintype.card_subtype_compl, hVcard, hWcard]
      simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ]
      rw [Fintype.card_eq_nat_card]
      have hpow_le : Fintype.card F ^ t ≤ Fintype.card F ^ r :=
        Nat.pow_le_pow_right Fintype.card_pos htr.le
      rw [Nat.cast_mul, ih, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow,
        Finset.prod_range_succ]

/-- For `t ≤ m`, the number of $F$-linear maps `L : (Fin m → F) →ₗ[F] E` with
`Module.finrank F (LinearMap.range L) = t` equals
`(∏ j ∈ range t, (q ^ [E : F] - q ^ j)) * qBinom q m t` in `ℤ`. -/
theorem int_natCard_linearMap_finrank_range_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m t : ℕ} (ht : t ≤ m) :
    (Nat.card {L : (Fin m → F) →ₗ[F] E // Module.finrank F (LinearMap.range L) = t} : ℤ) =
      (∏ j ∈ Finset.range t,
        ((Fintype.card F : ℤ) ^ Module.finrank F E - (Fintype.card F : ℤ) ^ j)) *
        qBinom (Fintype.card F : ℤ) m t := by
  classical
  cases nonempty_fintype E
  let V := Fin m → F
  let Base := {K : Submodule F V // Module.finrank F K = m - t}
  have _ : Finite (V →ₗ[F] E) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (V →ₗ[F] E) := Fintype.ofFinite _
  have _ : Finite Base := Finite.of_injective
    (fun K : Base ↦ (K.val : Set V)) (SetLike.coe_injective.comp Subtype.val_injective)
  let _ : Fintype Base := Fintype.ofFinite _
  have hrn : ∀ L : V →ₗ[F] E,
      Module.finrank F (LinearMap.range L) = t ↔ Module.finrank F (LinearMap.ker L) = m - t := by
    intro L; have h := L.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at h; omega
  let eSigma : (Σ K : Base, {L : V →ₗ[F] E // LinearMap.ker L = K.val}) ≃
      {L : V →ₗ[F] E // Module.finrank F (LinearMap.range L) = t} :=
    { toFun := fun ⟨K, L⟩ ↦ ⟨L.val, (hrn L.val).mpr (by rw [L.property, K.property])⟩
      invFun := fun L ↦ ⟨⟨LinearMap.ker L.val, (hrn L.val).mp L.property⟩, ⟨L.val, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfib : ∀ K : Base,
      Fintype.card {L : V →ₗ[F] E // LinearMap.ker L = K.val} =
        Nat.card {u : Fin t → E // LinearIndependent F u} := by
    intro K
    have hQdim : Module.finrank F (V ⧸ K.val) = t := by
      have h := Submodule.finrank_quotient_add_finrank K.val
      rw [Module.finrank_fin_fun, K.property] at h; omega
    let bQ : Module.Basis (Fin t) F (V ⧸ K.val) :=
      (Module.finBasis F (V ⧸ K.val)).reindex (finCongr hQdim)
    let buildMap : (Fin t → E) → (V ⧸ K.val) →ₗ[F] E := fun u ↦
      { toFun := fun q ↦ ∑ i : Fin t, bQ.repr q i • u i
        map_add' := fun q₁ q₂ ↦ by simp [Finset.sum_add_distrib, add_smul]
        map_smul' := fun c q ↦ by simp [Finset.smul_sum, smul_smul] }
    have hbuild_basis : ∀ (u : Fin t → E) (i : Fin t), buildMap u (bQ i) = u i := fun u i ↦ by
      change ∑ j : Fin t, bQ.repr (bQ i) j • u j = u i
      simp [Finsupp.single_apply]
    let eK : {u : Fin t → E // LinearIndependent F u} ≃
        {L : V →ₗ[F] E // LinearMap.ker L = K.val} :=
      { toFun := fun u ↦ ⟨(buildMap u.val).comp K.val.mkQ, by
          ext v
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
          constructor
          · intro hv0
            have hrep0 : bQ.repr (Submodule.Quotient.mk v) = 0 := by
              ext i; exact Fintype.linearIndependent_iff.mp u.property _ hv0 i
            exact (Submodule.Quotient.mk_eq_zero K.val).mp (bQ.repr.injective
                (by simpa using hrep0))
          · intro hvK
            rw [(Submodule.Quotient.mk_eq_zero K.val).mpr hvK, map_zero]⟩
        invFun := fun L ↦
          let L' : (V ⧸ K.val) →ₗ[F] E := K.val.liftQ L.val L.property.ge
          ⟨fun i ↦ L' (bQ i), by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hq0 : L' (∑ i : Fin t, g i • bQ i) = 0 := by
              rw [map_sum]; simpa [map_smul] using hg
            obtain ⟨v, hv⟩ := K.val.mkQ_surjective (∑ i : Fin t, g i • bQ i)
            rw [← hv, Submodule.mkQ_apply, Submodule.liftQ_apply] at hq0
            have hvK : v ∈ K.val := L.property ▸ LinearMap.mem_ker.mpr hq0
            have hsum0 : ∑ i : Fin t, g i • bQ i = 0 := by
              rw [← hv, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K.val).mpr hvK]
            exact Fintype.linearIndependent_iff.mp bQ.linearIndependent g hsum0⟩
        left_inv := fun u ↦ by
          ext i
          obtain ⟨v, hv⟩ := K.val.mkQ_surjective (bQ i)
          change K.val.liftQ ((buildMap u.val).comp K.val.mkQ) _ (bQ i) = u.val i
          rw [← hv, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply, hv,
            hbuild_basis]
        right_inv := fun L ↦ by
          refine Subtype.ext (LinearMap.ext fun v ↦ ?_)
          let L' : (V ⧸ K.val) →ₗ[F] E := K.val.liftQ L.val L.property.ge
          change ∑ i : Fin t, bQ.repr (K.val.mkQ v) i • L' (bQ i) = L.val v
          have hL' : ∑ i : Fin t, bQ.repr (K.val.mkQ v) i • L' (bQ i) =
              L' (∑ i : Fin t, bQ.repr (K.val.mkQ v) i • bQ i) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul L' _ _).symm
          rw [hL', bQ.sum_repr, Submodule.mkQ_apply, Submodule.liftQ_apply] }
    rw [Fintype.card_eq_nat_card]
    exact Nat.card_congr eK.symm
  rw [← Nat.card_congr eSigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [hfib, Finset.sum_const, smul_eq_mul]
  have hBase : (#(Finset.univ : Finset Base) : ℤ) = qBinom (Fintype.card F : ℤ) m t := by
    have hnat : #(Finset.univ : Finset Base) = qBinom (Fintype.card F) m t := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, Submodule.natCard_finrank_eq (m - t),
        Module.finrank_fin_fun, Nat.card_eq_fintype_card, qBinom_symm (Fintype.card F) ht]
    rw [hnat]
    simpa using Int.ofNatHom.map_qBinom (Fintype.card F) m t
  rw [Nat.cast_mul, int_natCard_linearIndependent_fin t, hBase, mul_comm]

end LinearMapRankCount

end InformationTheory.ReedMuller
