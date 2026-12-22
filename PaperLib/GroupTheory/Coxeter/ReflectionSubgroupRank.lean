module

public import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
public import PaperLib.GroupTheory.Coxeter.ReflectionSubgroup
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.GroupTheory.Coxeter.GeneralizedGeometric
import PaperLib.GroupTheory.Coxeter.ParabolicLattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Rank Bounds and Dyer's Canonical-Generator Criterion for Reflection Subgroups

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. Building on the Dyer–Deodhar theorem (`PaperLib.GroupTheory.Coxeter.ReflectionSubgroup`)
and generalized geometric representations
(`PaperLib.GroupTheory.Coxeter.GeneralizedGeometric`), this module proves:

1. **Conjugacy of reflections and rank bounds (Dyer 1990, Corollary 3.11)**: for any subset
   `R ⊆ {t : W | cs.IsReflection t}` generating `H = Subgroup.closure R`, every reflection of `cs`
   in `H` is `H`-conjugate to an element of `R`; moreover, if `R` is finite then
   `cs.canonicalGenerators H` is finite with `(cs.canonicalGenerators H).ncard ≤ R.ncard`.
2. **Dyer's simple-root criterion (Dyer 1990, Theorem 4.4)**: if `Δ ⊆ cs.posGeometricRoots`
   satisfies `M.geometricForm β γ ∈ (-∞, -1] ∪ {-cos(π / m) | m ≥ 2}` for all distinct
   `β, γ ∈ Δ`, then the reflections `R = {cs.reflectionOfPosRoot β | β ∈ Δ}` are precisely the
   canonical generators of `Subgroup.closure R`.

## Main declarations

* `CoxeterSystem.isReflection_and_mem_closure_iff_exists_conj`: reflections in
  `Subgroup.closure R` are precisely the `Subgroup.closure R`-conjugates of elements of `R`.
* `CoxeterSystem.finite_canonicalGenerators_of_finite`: finiteness of `cs.canonicalGenerators` for
  a finitely generated reflection subgroup.
* `CoxeterSystem.ncard_canonicalGenerators_le_ncard`: rank bound
  `(cs.canonicalGenerators (Subgroup.closure R)).ncard ≤ R.ncard` for finite `R`.
* `CoxeterSystem.IsDyerSimpleRootSystem`: Dyer's Gram-entry condition on a set of positive
  geometric roots.
* `CoxeterSystem.canonicalGenerators_closure_reflectionOfPosRoot_eq`: Dyer's criterion identifying
  `cs.canonicalGenerators (Subgroup.closure R)` with `R`.
-/

public section

namespace CoxeterSystem

/-! ### Reflection conjugacy and rank bounds (Dyer's theorem part (c)) -/

section ReflectionConjugacyAndRank

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma mul_simple_pow_conj_eq {a b : W} (ha : a * a = 1) (hb : b * b = 1) (n : ℕ) :
    (a * b) ^ n * a * ((a * b) ^ n)⁻¹ = (a * b) ^ (2 * n) * a := by
  have hab_inv : (a * b)⁻¹ = b * a := by
    rw [mul_inv_rev, (eq_inv_of_mul_eq_one_left ha).symm, (eq_inv_of_mul_eq_one_left hb).symm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_inv_rev, hab_inv]
    calc
      (a * b) * (a * b) ^ n * a * (((a * b) ^ n)⁻¹ * (b * a))
          = (a * b) * ((a * b) ^ n * a * ((a * b) ^ n)⁻¹) * (b * a) := by group
      _ = (a * b) * ((a * b) ^ (2 * n) * a) * (b * a) := by rw [ih]
      _ = (a * b) * (a * b) ^ (2 * n) * (a * b) * a := by group
      _ = (a * b) ^ (2 * (n + 1)) * a := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ, pow_succ']

private lemma exists_conj_simple_of_odd {i j : B} (hodd : Odd (M i j)) :
    ∃ w : W, cs.simple i = w * cs.simple j * w⁻¹ := by
  rcases hodd with ⟨k, hk⟩
  let g := (cs.simple i * cs.simple j) ^ k
  have hpow : (cs.simple i * cs.simple j) ^ (2 * k + 1) = 1 := by
    rw [← hk]; exact cs.simple_mul_simple_pow i j
  have hconj : g * cs.simple i * g⁻¹ = cs.simple j := by
    dsimp only [g]
    rw [mul_simple_pow_conj_eq (cs.simple_mul_simple_self i) (cs.simple_mul_simple_self j) k]
    calc
      (cs.simple i * cs.simple j) ^ (2 * k) * cs.simple i
          = (cs.simple i * cs.simple j) ^ (2 * k) * cs.simple i *
              (cs.simple j * cs.simple j) := by rw [cs.simple_mul_simple_self, mul_one]
      _ = (cs.simple i * cs.simple j) ^ (2 * k + 1) * cs.simple j := by
            rw [pow_succ]; group
      _ = cs.simple j := by rw [hpow, one_mul]
  refine ⟨g⁻¹, ?_⟩
  calc
    cs.simple i = g⁻¹ * (g * cs.simple i * g⁻¹) * (g⁻¹)⁻¹ := by group
    _ = g⁻¹ * cs.simple j * (g⁻¹)⁻¹ := by rw [hconj]

private lemma exists_conj_simple_of_oddReach {i j : B}
    (h : Relation.ReflTransGen (fun a b : B ↦ Odd (M a b)) i j) :
    ∃ w : W, cs.simple i = w * cs.simple j * w⁻¹ := by
  induction h with
  | refl => exact ⟨1, by simp⟩
  | tail _ hstep ih =>
    obtain ⟨w₁, hw₁⟩ := ih
    obtain ⟨w₂, hw₂⟩ := exists_conj_simple_of_odd cs hstep
    exact ⟨w₁ * w₂, by rw [hw₁, hw₂]; group⟩

private noncomputable def oddComponentFun (i₀ : B) : B → Multiplicative (ZMod 2) := by
  classical
  exact fun j ↦
    if Relation.ReflTransGen (fun a b : B ↦ Odd (M a b)) i₀ j then Multiplicative.ofAdd 1
    else Multiplicative.ofAdd 0

private lemma isLiftable_oddComponentFun (i₀ : B) :
    M.IsLiftable (oddComponentFun (M := M) i₀) := fun i j ↦ by
  classical
  have hsq (x : Multiplicative (ZMod 2)) : x ^ 2 = 1 := by
    rw [sq, ← ofAdd_toAdd x, ← ofAdd_add, ← ofAdd_zero]
    congr 1
    exact CharTwo.add_self_eq_zero (Multiplicative.toAdd x)
  by_cases hodd : Odd (M i j)
  · have hiff :
        Relation.ReflTransGen (fun a b : B ↦ Odd (M a b)) i₀ i ↔
          Relation.ReflTransGen (fun a b : B ↦ Odd (M a b)) i₀ j :=
      ⟨fun h ↦ h.tail hodd, fun h ↦ h.tail (M.symmetric i j ▸ hodd)⟩
    have hfeq : oddComponentFun (M := M) i₀ i = oddComponentFun (M := M) i₀ j := by
      simp only [oddComponentFun, hiff]
    rw [hfeq, ← sq, hsq, one_pow]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
    rw [hk, ← two_mul, pow_mul, hsq, one_pow]

private noncomputable def oddComponentHom (i₀ : B) : W →* Multiplicative (ZMod 2) :=
  cs.lift ⟨oddComponentFun (M := M) i₀, isLiftable_oddComponentFun i₀⟩

private lemma oddComponentHom_simple_eq_one_iff (i₀ j : B) :
    oddComponentHom cs i₀ (cs.simple j) = 1 ↔
      ¬ Relation.ReflTransGen (fun a b : B ↦ Odd (M a b)) i₀ j := by
  classical
  rw [oddComponentHom, cs.lift_apply_simple]
  simp only [oddComponentFun]
  split_ifs with h
  · refine ⟨fun h1 ↦ ?_, fun hn ↦ absurd h hn⟩
    rw [← ofAdd_zero] at h1
    exact absurd (Multiplicative.ofAdd.injective h1) one_ne_zero
  · simp [h]

private lemma oddComponentHom_conj (i₀ : B) (w x : W) :
    oddComponentHom cs i₀ (w * x * w⁻¹) = oddComponentHom cs i₀ x := by
  rw [map_mul, map_mul, map_inv, mul_comm _ (oddComponentHom cs i₀ x), mul_assoc,
    mul_inv_cancel, mul_one]

/-- Dyer's theorem part (c), reflection conjugacy: if `R` is a set of reflections of `cs`, then a
reflection `t` of `cs` lies in `Subgroup.closure R` if and only if `t` is conjugate in
`Subgroup.closure R` to some element of `R`. -/
theorem isReflection_and_mem_closure_iff_exists_conj {R : Set W}
    (hR : ∀ r ∈ R, cs.IsReflection r) {t : W} :
    cs.IsReflection t ∧ t ∈ Subgroup.closure R ↔
      ∃ w ∈ Subgroup.closure R, ∃ r ∈ R, t = w * r * w⁻¹ := by
  set H := Subgroup.closure R
  refine ⟨?_, ?_⟩
  · rintro ⟨ht, htH⟩
    have hH : cs.IsReflectionSubgroup H :=
      cs.isReflectionSubgroup_iff_exists_subset.mpr ⟨R, hR, rfl⟩
    let csH := cs.reflectionSubgroupSystem hH
    have ht_H : csH.IsReflection ⟨t, htH⟩ :=
      (cs.reflectionSubgroupSystem_isReflection_iff hH ⟨t, htH⟩).mpr ht
    obtain ⟨u, s₀, hu⟩ := ht_H
    let φ := oddComponentHom csH s₀
    have hφ_s₀ : φ (csH.simple s₀) ≠ 1 := by
      dsimp only [φ]
      rw [ne_eq, oddComponentHom_simple_eq_one_iff]; push Not; exact Relation.ReflTransGen.refl
    have hexR : ∃ r : W, ∃ hr : r ∈ R, φ ⟨r, Subgroup.subset_closure hr⟩ ≠ 1 := by
      by_contra hno; push Not at hno
      have hall : ∀ x : W, ∀ hx : x ∈ H, φ ⟨x, hx⟩ = 1 := by
        intro x hx
        refine Subgroup.closure_induction
          (p := fun y hy ↦ φ ⟨y, hy⟩ = 1)
          (fun y hy ↦ hno y hy) (map_one φ)
          (fun y z hy hz hy1 hz1 ↦ by
            change φ (⟨y, hy⟩ * ⟨z, hz⟩) = 1
            rw [map_mul, hy1, hz1, mul_one])
          (fun y hy hy1 ↦ by
            change φ (⟨y, hy⟩⁻¹) = 1
            rw [map_inv, hy1, inv_one]) hx
      exact hφ_s₀ (hall (csH.simple s₀).val (csH.simple s₀).property)
    obtain ⟨r, hrR, hφr⟩ := hexR
    have hrH : r ∈ H := Subgroup.subset_closure hrR
    have hr_H : csH.IsReflection ⟨r, hrH⟩ :=
      (cs.reflectionSubgroupSystem_isReflection_iff hH ⟨r, hrH⟩).mpr (hR r hrR)
    obtain ⟨v, s₁, hv⟩ := hr_H
    have hφs₁ : φ (csH.simple s₁) ≠ 1 := by
      rwa [hv, oddComponentHom_conj] at hφr
    have hreach :
        Relation.ReflTransGen (fun a b ↦ Odd (cs.reflectionSubgroupMatrix H a b)) s₀ s₁ := by
      by_contra hnot
      exact hφs₁ ((oddComponentHom_simple_eq_one_iff csH s₀ s₁).mpr hnot)
    obtain ⟨w₁, hw₁⟩ := exists_conj_simple_of_oddReach csH hreach
    refine ⟨(u * w₁ * v⁻¹ : H).val, (u * w₁ * v⁻¹ : H).property, r, hrR, ?_⟩
    have hEqH : (⟨t, htH⟩ : H) = (u * w₁ * v⁻¹) * ⟨r, hrH⟩ * (u * w₁ * v⁻¹)⁻¹ := by
      rw [hu, hw₁, hv]; group
    exact congrArg Subtype.val hEqH
  · rintro ⟨w, hw, r, hr, rfl⟩
    exact ⟨(hR r hr).conj w, mul_mem (mul_mem hw (Subgroup.subset_closure hr)) (inv_mem hw)⟩

private lemma conj_simple_sub_apply_mem_span {B' W' : Type*} [Group W']
    {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (u : W') (s : B') (x : B' →₀ ℝ) :
    cs'.geometricRepresentation (u * cs'.simple s * u⁻¹) x - x ∈
      Submodule.span ℝ ({cs'.geometricRepresentation u (Finsupp.single s 1)} :
        Set (B' →₀ ℝ)) := by
  rw [cs'.geometricRepresentation_conj_simple_apply, sub_sub_cancel_left, ← neg_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma span_range_eq_top_of_mem {B' W' : Type*} [Group W']
    {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') {R' : Set W'}
    (hgen : Subgroup.closure R' = ⊤) (v : R' → (B' →₀ ℝ))
    (hv : ∀ r : R', ∀ x : B' →₀ ℝ,
      cs'.geometricRepresentation r.val x - x ∈ Submodule.span ℝ ({v r} : Set (B' →₀ ℝ))) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  let U : Submodule ℝ (B' →₀ ℝ) := Submodule.span ℝ (Set.range v)
  let K : Subgroup W' :=
    { carrier := {w : W' | ∀ y : B' →₀ ℝ, cs'.geometricRepresentation w y - y ∈ U}
      one_mem' := fun y ↦ by simp
      mul_mem' := fun {w₁ w₂} h₁ h₂ y ↦ by
        rw [map_mul, mul_apply_eq_comp,
          ← sub_add_sub_cancel (cs'.geometricRepresentation w₁ (cs'.geometricRepresentation w₂ y))
            (cs'.geometricRepresentation w₂ y) y]
        exact U.add_mem (h₁ _) (h₂ y)
      inv_mem' := fun {w} hw y ↦ by
        have hneg :
            cs'.geometricRepresentation w⁻¹ y - y =
              -(cs'.geometricRepresentation w (cs'.geometricRepresentation w⁻¹ y) -
                cs'.geometricRepresentation w⁻¹ y) := by
          rw [Representation.self_inv_apply, neg_sub]
        rw [hneg]
        exact U.neg_mem (hw _) }
  have hR_mem : ∀ r ∈ R', r ∈ K := fun r hr x ↦
    Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨⟨r, hr⟩, rfl⟩))
      (hv ⟨r, hr⟩ x)
  have hK_top : K = ⊤ := eq_top_iff.mpr <| hgen ▸ (Subgroup.closure_le K).mpr hR_mem
  have hmemU : ∀ g : W', ∀ x : B' →₀ ℝ, cs'.geometricRepresentation g x - x ∈ U := fun g ↦
    show g ∈ K from hK_top ▸ Subgroup.mem_top g
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hsingle (s : B') : Finsupp.single s (1 : ℝ) ∈ U := by
    have hs := hmemU (cs'.simple s) (Finsupp.single s 1)
    rw [cs'.geometricRepresentation_simple, M'.geometricReflection_apply_single_self] at hs
    have hsmul : (-Finsupp.single s (1 : ℝ)) - Finsupp.single s 1 =
        (-2 : ℝ) • Finsupp.single s 1 := by
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, add_smul, neg_one_smul, sub_eq_add_neg]
    rw [hsmul] at hs
    have hinv := U.smul_mem (-2 : ℝ)⁻¹ hs
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0), one_smul] at hinv
  have hsum : x.sum (fun s a ↦ a • Finsupp.single s (1 : ℝ)) = x := by simp
  rw [← hsum, Finsupp.sum]
  exact Submodule.sum_mem _ fun s _ ↦ U.smul_mem (x s) (hsingle s)

private lemma exists_span_eq_top_of_closure_isReflection {B' W' : Type*} [Group W']
    {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') {R' : Set W'}
    (hR' : ∀ r ∈ R', cs'.IsReflection r) (hgen : Subgroup.closure R' = ⊤) :
    ∃ v : R' → (B' →₀ ℝ), Submodule.span ℝ (Set.range v) = ⊤ := by
  have hex : ∀ r : R', ∃ vr : B' →₀ ℝ, ∀ x : B' →₀ ℝ,
      cs'.geometricRepresentation r.val x - x ∈ Submodule.span ℝ ({vr} : Set (B' →₀ ℝ)) := by
    intro r
    obtain ⟨u, s, hu⟩ := hR' r.val r.property
    exact ⟨cs'.geometricRepresentation u (Finsupp.single s 1), fun x ↦
      hu ▸ conj_simple_sub_apply_mem_span cs' u s x⟩
  exact ⟨fun r ↦ Classical.choose (hex r),
    span_range_eq_top_of_mem cs' hgen _ fun r ↦ Classical.choose_spec (hex r)⟩

private lemma exists_span_eq_top_of_reflection_closure {R : Set W}
    (hR : ∀ r ∈ R, cs.IsReflection r) :
    ∃ v : R → (cs.canonicalGenerators (Subgroup.closure R) →₀ ℝ),
      Submodule.span ℝ (Set.range v) = ⊤ := by
  set H := Subgroup.closure R
  have hH : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr ⟨R, hR, rfl⟩
  let R' : Set H := {g : H | g.val ∈ R}
  have hR' : ∀ g ∈ R', (cs.reflectionSubgroupSystem hH).IsReflection g := fun g hg ↦
    (cs.reflectionSubgroupSystem_isReflection_iff hH g).mpr (hR g.val hg)
  have hgen : Subgroup.closure R' = ⊤ := eq_top_iff.mpr fun g _ ↦
    Subgroup.closure_induction
      (p := fun y hy ↦ (⟨y, hy⟩ : H) ∈ Subgroup.closure R')
      (fun r hr ↦ Subgroup.subset_closure hr) (one_mem _)
      (fun _ _ _ _ ih₁ ih₂ ↦ mul_mem ih₁ ih₂)
      (fun _ _ ih ↦ inv_mem ih) g.property
  obtain ⟨v', hv'⟩ := exists_span_eq_top_of_closure_isReflection
    (cs.reflectionSubgroupSystem hH) hR' hgen
  refine ⟨fun r ↦ v' ⟨⟨r.val, Subgroup.subset_closure r.property⟩, r.property⟩, ?_⟩
  have hrange : Set.range
      (fun r : R ↦ v' ⟨⟨r.val, Subgroup.subset_closure r.property⟩, r.property⟩) =
      Set.range v' := by
    ext x
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨_, hr⟩, fun ⟨⟨g, hg⟩, hx⟩ ↦ ⟨⟨g.val, hg⟩, hx⟩⟩
  rw [hrange, hv']

/-- Dyer's theorem part (c), finiteness of canonical generators: any reflection subgroup generated
by a finite set `R` of reflections has finitely many canonical generators. -/
theorem finite_canonicalGenerators_of_finite {R : Set W}
    (hR : ∀ r ∈ R, cs.IsReflection r) (hfin : R.Finite) :
    (cs.canonicalGenerators (Subgroup.closure R)).Finite := by
  obtain ⟨v, hv⟩ := exists_span_eq_top_of_reflection_closure cs hR
  have _ : Finite R := hfin.to_subtype
  have hfin_range : (Set.range v).Finite := Set.finite_range v
  have hfg : (⊤ : Submodule ℝ (cs.canonicalGenerators (Subgroup.closure R) →₀ ℝ)).FG :=
    hv ▸ Submodule.fg_span hfin_range
  have _ : Module.Finite ℝ (cs.canonicalGenerators (Subgroup.closure R) →₀ ℝ) :=
    Module.finite_def.mpr hfg
  have hfinS : Finite (cs.canonicalGenerators (Subgroup.closure R)) :=
    (Finsupp.linearIndependent_single_one
      (ι := cs.canonicalGenerators (Subgroup.closure R)) (R := ℝ)).finite
  exact Set.finite_coe_iff.mp hfinS

/-- Dyer's theorem part (c), rank bound: if a reflection subgroup `H = Subgroup.closure R` is
generated by a finite set `R` of reflections, then the number of canonical generators of `H` is at
most `R.ncard`. -/
theorem ncard_canonicalGenerators_le_ncard {R : Set W}
    (hR : ∀ r ∈ R, cs.IsReflection r) (hfin : R.Finite) :
    (cs.canonicalGenerators (Subgroup.closure R)).ncard ≤ R.ncard := by
  classical
  obtain ⟨v, hv⟩ := exists_span_eq_top_of_reflection_closure cs hR
  have hfinS : (cs.canonicalGenerators (Subgroup.closure R)).Finite :=
    cs.finite_canonicalGenerators_of_finite hR hfin
  have _ : Fintype (cs.canonicalGenerators (Subgroup.closure R)) := hfinS.fintype
  have _ : Fintype R := hfin.fintype
  have hfin_range : (Set.range v).Finite := Set.finite_range v
  have _ : Fintype (Set.range v) := hfin_range.fintype
  have hcardS :
      (cs.canonicalGenerators (Subgroup.closure R)).ncard =
        Module.finrank ℝ (cs.canonicalGenerators (Subgroup.closure R) →₀ ℝ) := by
    rw [Module.finrank_finsupp_self,
      Set.ncard_eq_toFinset_card' (cs.canonicalGenerators (Subgroup.closure R)), Set.toFinset_card]
  have htop :
      Module.finrank ℝ (cs.canonicalGenerators (Subgroup.closure R) →₀ ℝ) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [hv, finrank_top]
  have hle_range :
      Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ (Set.range v).toFinset.card :=
    finrank_span_le_card (Set.range v)
  have hrange_eq : (Set.range v).toFinset = Finset.univ.image v := by
    ext x; simp
  have hrange_le : (Set.range v).toFinset.card ≤ R.ncard := by
    rw [hrange_eq, Set.ncard_eq_toFinset_card' R, Set.toFinset_card]
    exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  omega

end ReflectionConjugacyAndRank

/-! ### Dyer's criterion for canonical generators (Dyer 1990, Theorem 4.4) -/

section DyerCriterion

open Real

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Dyer's simple-root condition on a subset `Δ ⊆ B →₀ ℝ`: every element of `Δ` is a positive
geometric root of `cs`, and for distinct `β, γ ∈ Δ`, their canonical bilinear pairing
`M.geometricForm β γ` lies in `(-∞, -1] ∪ {-cos (π / m) | m ≥ 2}`. -/
def IsDyerSimpleRootSystem (Δ : Set (B →₀ ℝ)) : Prop :=
  Δ ⊆ cs.posGeometricRoots ∧
    ∀ β ∈ Δ, ∀ γ ∈ Δ, β ≠ γ →
      M.geometricForm β γ ≤ -1 ∨ ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β γ = -Real.cos (Real.pi / m)

theorem isDyerSimpleRootSystem_def (Δ : Set (B →₀ ℝ)) :
    cs.IsDyerSimpleRootSystem Δ =
      (Δ ⊆ cs.posGeometricRoots ∧
        ∀ β ∈ Δ, ∀ γ ∈ Δ, β ≠ γ →
          M.geometricForm β γ ≤ -1 ∨
            ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β γ = -Real.cos (Real.pi / m)) := (rfl)

/-- Unfolding characterization of `CoxeterSystem.IsDyerSimpleRootSystem`. -/
@[simp, grind =]
theorem isDyerSimpleRootSystem_iff {Δ : Set (B →₀ ℝ)} :
    cs.IsDyerSimpleRootSystem Δ ↔
      Δ ⊆ cs.posGeometricRoots ∧
        ∀ β ∈ Δ, ∀ γ ∈ Δ, β ≠ γ →
          M.geometricForm β γ ≤ -1 ∨
            ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β γ = -Real.cos (Real.pi / m) := Iff.rfl

private lemma eq_of_neg_cos_pi_div_eq {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (heq : -cos (π / m₁) = -cos (π / m₂)) : m₁ = m₂ := by
  have hcos : cos (π / m₁) = cos (π / m₂) := neg_inj.mp heq
  have hm₁_pos : (0 : ℝ) < m₁ := by exact_mod_cast (by omega : 0 < m₁)
  have hm₂_pos : (0 : ℝ) < m₂ := by exact_mod_cast (by omega : 0 < m₂)
  have hmem₁ : π / m₁ ∈ Set.Icc 0 π :=
    ⟨(div_pos pi_pos hm₁_pos).le, div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m₁))⟩
  have hmem₂ : π / m₂ ∈ Set.Icc 0 π :=
    ⟨(div_pos pi_pos hm₂_pos).le, div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m₂))⟩
  have hdiv : π / (m₁ : ℝ) = π / (m₂ : ℝ) :=
    Real.injOn_cos hmem₁ hmem₂ hcos
  have hcast : (m₁ : ℝ) = m₂ := by
    have hinv : (m₁ : ℝ)⁻¹ = (m₂ : ℝ)⁻¹ :=
      mul_left_cancel₀ pi_ne_zero (by simpa [div_eq_mul_inv] using hdiv)
    exact inv_injective hinv
  exact_mod_cast hcast

private noncomputable def dyerCoxeterMatrix {Δ : Set (B →₀ ℝ)} : CoxeterMatrix Δ := by
  classical
  let entry : Δ → Δ → ℕ := fun β γ ↦
    if β = γ then 1
    else if h : ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β.val γ.val = -cos (π / m) then
      Classical.choose h
    else 0
  refine ⟨Matrix.of entry, ?_, ?_, ?_⟩
  · ext β γ
    simp only [Matrix.transpose_apply, Matrix.of_apply, entry]
    by_cases heq : β = γ
    · subst heq; simp
    · have hne' : γ ≠ β := Ne.symm heq
      simp only [heq, hne', ite_false]
      have hiff :
          (∃ m : ℕ, 2 ≤ m ∧ M.geometricForm γ.val β.val = -cos (π / m)) ↔
            (∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β.val γ.val = -cos (π / m)) := by
        simp only [M.geometricForm_comm γ.val β.val]
      by_cases h : ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β.val γ.val = -cos (π / m)
      · have h' : ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm γ.val β.val = -cos (π / m) := hiff.mpr h
        simp only [h', h, ↓reduceDIte]
        have hs' := Classical.choose_spec h'
        have hs := Classical.choose_spec h
        exact eq_of_neg_cos_pi_div_eq hs'.1 hs.1
          (hs'.2.symm.trans ((M.geometricForm_comm γ.val β.val).trans hs.2))
      · have h' : ¬ ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm γ.val β.val = -cos (π / m) :=
          fun hc ↦ h (hiff.mp hc)
        simp only [h', h, ↓reduceDIte]
  · intro β; simp [entry]
  · intro β γ hne
    simp only [Matrix.of_apply, entry, hne, ite_false]
    split_ifs with h
    · have := (Classical.choose_spec h).1; omega
    · exact zero_ne_one

private lemma dyerCoxeterMatrix_isGeneralizedGram {Δ : Set (B →₀ ℝ)}
    (hΔ : cs.IsDyerSimpleRootSystem Δ) :
    (dyerCoxeterMatrix (M := M) (Δ := Δ)).IsGeneralizedGram
      (fun β γ : Δ ↦ M.geometricForm β.val γ.val) := by
  classical
  rw [CoxeterMatrix.isGeneralizedGram_iff]
  refine ⟨fun β γ ↦ M.geometricForm_comm β.val γ.val, fun β γ hne0 ↦ ?_, fun β γ h0 ↦ ?_⟩
  · by_cases heq : β = γ
    · subst heq
      have hdiag : dyerCoxeterMatrix (M := M) (Δ := Δ) β β = 1 :=
        (dyerCoxeterMatrix (M := M) (Δ := Δ)).diagonal β
      rw [hdiag, Nat.cast_one, div_one, cos_pi, neg_neg]
      exact cs.geometricForm_self_of_mem_geometricRoots
        (cs.mem_posGeometricRoots.mp (hΔ.1 β.property)).1
    · change (if β = γ then 1
        else if h : ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β.val γ.val = -cos (π / m) then
          Classical.choose h else 0) ≠ 0 at hne0
      simp only [heq, ↓reduceIte] at hne0
      split_ifs at hne0 with h
      · change M.geometricForm β.val γ.val = -cos (π / (if β = γ then 1
          else if h' : ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β.val γ.val = -cos (π / m) then
            Classical.choose h' else 0 : ℕ))
        simp only [heq, ↓reduceIte, h, ↓reduceDIte]
        exact (Classical.choose_spec h).2
      · exact absurd rfl hne0
  · have hne : β ≠ γ := by
      rintro rfl
      have := (dyerCoxeterMatrix (M := M) (Δ := Δ)).diagonal β
      omega
    change (if β = γ then 1
      else if h : ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β.val γ.val = -cos (π / m) then
        Classical.choose h else 0) = 0 at h0
    simp only [hne, ↓reduceIte] at h0
    have hnot : ¬ ∃ m : ℕ, 2 ≤ m ∧ M.geometricForm β.val γ.val = -cos (π / m) := by
      intro h
      simp only [h, ↓reduceDIte] at h0
      have := (Classical.choose_spec h).1
      omega
    exact (hΔ.2 β.val β.property γ.val γ.property (fun heq ↦ hne
        (Subtype.ext heq))).resolve_right hnot

private lemma linearCombination_pos_of_pos {Δ : Set (B →₀ ℝ)}
    (hΔ : Δ ⊆ cs.posGeometricRoots) {v : Δ →₀ ℝ} (hv : 0 < v) :
    0 < Finsupp.linearCombination ℝ (fun β : Δ ↦ β.val) v := by
  have hsum_apply (s : Finset Δ) (f : Δ → B →₀ ℝ) (i : B) :
      (∑ β ∈ s, f β) i = ∑ β ∈ s, f β i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons]
  have hL_apply (i : B) :
      Finsupp.linearCombination ℝ (fun β : Δ ↦ β.val) v i = ∑ β ∈ v.support, v β * β.val i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, hsum_apply]
    simp [smul_apply]
  have hnonneg : 0 ≤ Finsupp.linearCombination ℝ (fun β : Δ ↦ β.val) v := fun i ↦ by
    rw [hL_apply, FunLike.coe_zero, Pi.zero_apply]
    exact Finset.sum_nonneg fun β _ ↦
      mul_nonneg (hv.le β) ((cs.mem_posGeometricRoots.mp (hΔ β.property)).2.le i)
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  obtain ⟨β₀, hβ₀⟩ := Finsupp.support_nonempty_iff.mpr hv.ne'
  have hvβ₀ : 0 < v β₀ := lt_of_le_of_ne (hv.le β₀) (Finsupp.mem_support_iff.mp hβ₀).symm
  have hβ₀_pos : 0 < β₀.val := (cs.mem_posGeometricRoots.mp (hΔ β₀.property)).2
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hβ₀_pos.ne'
  have hβ₀i₀ : 0 < β₀.val i₀ :=
    lt_of_le_of_ne (hβ₀_pos.le i₀) (Finsupp.mem_support_iff.mp hi₀).symm
  have hsum_pos : 0 < Finsupp.linearCombination ℝ (fun β : Δ ↦ β.val) v i₀ := by
    rw [hL_apply]
    exact Finset.sum_pos'
      (fun β _ ↦ mul_nonneg (hv.le β) ((cs.mem_posGeometricRoots.mp (hΔ β.property)).2.le i₀))
      ⟨β₀, hβ₀, mul_pos hvβ₀ hβ₀i₀⟩
  rw [← hzero] at hsum_pos
  simp at hsum_pos

private lemma dyer_subset_canonicalGenerators {Δ : Set (B →₀ ℝ)}
    (hΔ : cs.IsDyerSimpleRootSystem Δ) :
    let R : Set W :=
      {t : W | ∃ β : cs.posGeometricRoots, β.val ∈ Δ ∧ (cs.reflectionOfPosRoot β).val = t}
    R ⊆ cs.canonicalGenerators (Subgroup.closure R) := by
  intro R
  set H := Subgroup.closure R
  have hR_refl : ∀ r ∈ R, cs.IsReflection r := by
    rintro _ ⟨β, -, rfl⟩; exact (cs.reflectionOfPosRoot β).property
  let MΔ : CoxeterMatrix Δ := dyerCoxeterMatrix (M := M) (Δ := Δ)
  let c : Δ → Δ → ℝ := fun β γ ↦ M.geometricForm β.val γ.val
  have hc : MΔ.IsGeneralizedGram c := dyerCoxeterMatrix_isGeneralizedGram cs hΔ
  let csΔ := MΔ.toCoxeterSystem
  let ρΔ := csΔ.generalizedRepresentation hc
  let s : Δ → W := fun β ↦ (cs.reflectionOfPosRoot ⟨β.val, hΔ.1 β.property⟩).val
  have hs_refl (β : Δ) : cs.IsReflection (s β) :=
      (cs.reflectionOfPosRoot ⟨β.val, hΔ.1 β.property⟩).property
  have hs_mem_R (β : Δ) : s β ∈ R := ⟨⟨β.val, hΔ.1 β.property⟩, β.property, rfl⟩
  have hlift : MΔ.IsLiftable s := fun β γ ↦ by
    rcases eq_or_ne β γ with rfl | hne
    · rw [MΔ.diagonal, pow_one]; exact (hs_refl β).mul_self
    · by_cases h0 : MΔ β γ = 0
      · rw [h0, pow_zero]
      · have hm2 : 2 ≤ MΔ β γ := by
          have := MΔ.off_diagonal β γ hne; omega
        apply cs.geometricRepresentation_injective
        rw [map_pow, map_mul, map_one]
        exact CoxeterMatrix.end_mul_pow_eq_one_of_bilinForm M.geometricForm_comm
          (cs.geometricForm_self_of_mem_geometricRoots
            (cs.mem_posGeometricRoots.mp (hΔ.1 β.property)).1)
          (cs.geometricForm_self_of_mem_geometricRoots
            (cs.mem_posGeometricRoots.mp (hΔ.1 γ.property)).1)
          hm2 (((MΔ.isGeneralizedGram_iff).mp hc).2.1 β γ h0)
          (cs.geometricRepresentation_reflectionOfPosRoot_apply ⟨β.val, hΔ.1 β.property⟩)
          (cs.geometricRepresentation_reflectionOfPosRoot_apply ⟨γ.val, hΔ.1 γ.property⟩)
  let φ : MΔ.Group →* W := csΔ.lift ⟨s, hlift⟩
  have hφ_simple (β : Δ) : φ (csΔ.simple β) = s β := csΔ.lift_apply_simple hlift β
  have hH_le_range : H ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨β, hβΔ, rfl⟩
    exact ⟨csΔ.simple ⟨β.val, hβΔ⟩, hφ_simple ⟨β.val, hβΔ⟩⟩
  let L : (Δ →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun β : Δ ↦ β.val)
  have hL_single (β : Δ) : L (Finsupp.single β 1) = β.val := by simp [L]
  have hL_isom (u v : Δ →₀ ℝ) :
      M.geometricForm (L u) (L v) = CoxeterMatrix.generalizedForm c u v := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
    | single β a =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
      | single γ b =>
        simp only [L, Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply,
          smul_eq_mul, CoxeterMatrix.generalizedForm_single_single, c]
        ring
  have hL_equiv (w : MΔ.Group) (v : Δ →₀ ℝ) :
      L (ρΔ w v) = cs.geometricRepresentation (φ w) (L v) := by
    induction w using csΔ.simple_induction generalizing v with
    | one => simp
    | mul w₁ w₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h₁, h₂]
    | simple β =>
      rw [hφ_simple, csΔ.generalizedRepresentation_simple hc,
        CoxeterMatrix.generalizedReflection_apply, map_sub, map_smul, hL_single, ← hL_isom,
        hL_single, cs.geometricRepresentation_reflectionOfPosRoot_apply ⟨β.val, hΔ.1 β.property⟩]
  rintro _ ⟨β₀, hβ₀Δ, rfl⟩
  let β : Δ := ⟨β₀.val, hβ₀Δ⟩
  have hsβ_eq : (cs.reflectionOfPosRoot β₀).val = s β := rfl
  rw [hsβ_eq, cs.mem_canonicalGenerators]
  refine ⟨hs_refl β, Subgroup.subset_closure (hs_mem_R β), ?_⟩
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr (cs.mem_subLeftInversions.mpr
      ⟨cs.mem_leftInversions.mpr
        ⟨hs_refl β, by
          rw [(hs_refl β).mul_self, cs.length_one]
          exact Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp
            (fun h1 ↦ cs.not_isReflection_one (h1 ▸ hs_refl β)))⟩,
        Subgroup.subset_closure (hs_mem_R β)⟩))
  intro t ht
  rw [Set.mem_singleton_iff]
  obtain ⟨ht_left, ht_H⟩ := cs.mem_subLeftInversions.mp ht
  have ht_refl : cs.IsReflection t := cs.isReflection_of_mem_leftInversions ht_left
  obtain ⟨w, hwH, r, hrR, ht_eq⟩ :=
    (cs.isReflection_and_mem_closure_iff_exists_conj hR_refl).mp ⟨ht_refl, ht_H⟩
  obtain ⟨γ₀, hγ₀Δ, rfl⟩ := hrR
  let γ : Δ := ⟨γ₀.val, hγ₀Δ⟩
  obtain ⟨u₀, hu₀⟩ := hH_le_range hwH
  have hex_pos :
      ∃ u : MΔ.Group, 0 < ρΔ u (Finsupp.single γ 1) ∧ t = φ u * s γ * (φ u)⁻¹ := by
    rcases csΔ.generalizedRepresentation_single_pos_or_neg hc u₀ γ with hpos | hneg
    · exact ⟨u₀, hpos, hu₀.symm ▸ ht_eq⟩
    · refine ⟨u₀ * csΔ.simple γ, ?_, ?_⟩
      · rw [csΔ.generalizedRepresentation_mul_simple_single hc]; exact neg_pos.mpr hneg
      · rw [map_mul, hφ_simple, hu₀, mul_inv_rev, (hs_refl γ).inv, ht_eq]
        calc
          w * s γ * w⁻¹ = w * (s γ * s γ) * s γ * w⁻¹ := by rw [(hs_refl γ).mul_self, mul_one]
          _ = w * s γ * s γ * (s γ * w⁻¹) := by group
  obtain ⟨u, hα_pos, ht_u⟩ := hex_pos
  set α' := ρΔ u (Finsupp.single γ 1)
  have hLα_eq : L α' = cs.geometricRepresentation (φ u) γ.val := by
    simpa [α', hL_single] using hL_equiv u (Finsupp.single γ 1)
  have hLα_pos : L α' ∈ cs.posGeometricRoots :=
    cs.mem_posGeometricRoots.mpr
      ⟨hLα_eq ▸ (cs.geometricRepresentation_apply_mem_geometricRoots_iff (φ u)).mpr
        (cs.mem_posGeometricRoots.mp (hΔ.1 γ.property)).1,
        linearCombination_pos_of_pos cs hΔ.1 hα_pos⟩
  have hrefl_Lα : (cs.reflectionOfPosRoot ⟨L α', hLα_pos⟩ : W) = t := by
    obtain ⟨w₀, i₀, hw₀⟩ :=
        cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp (hΔ.1 γ.property)).1
    have hsγ_w₀ : s γ = w₀ * cs.simple i₀ * w₀⁻¹ := cs.reflectionOfPosRoot_coe_of_eq hw₀
    have horb : cs.geometricRepresentation (φ u * w₀) (Finsupp.single i₀ 1) = L α' := by
      rw [map_mul, mul_apply_eq_comp, hw₀, hLα_eq]
    rw [cs.reflectionOfPosRoot_coe_of_eq horb, ht_u, hsγ_w₀]; group
  have hLα_inv : L α' ∈ cs.rootInversions (s β) :=
    (cs.mem_leftInversions_reflectionOfPosRoot_iff (s β) ⟨L α', hLα_pos⟩).mp
      (hrefl_Lα.symm ▸ ht_left)
  have hneg_act : cs.geometricRepresentation (s β) (L α') < 0 := by
    have h := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hLα_inv).2).2
    rwa [(hs_refl β).inv] at h
  have hα_eq : α' = Finsupp.single β 1 := by
    by_contra hne
    have hpos_refl : 0 < CoxeterMatrix.generalizedReflection c β α' :=
      csΔ.generalizedReflection_pos_of_pos_orbit hc hα_pos hne
    have hpos_L : 0 < L (CoxeterMatrix.generalizedReflection c β α') :=
      linearCombination_pos_of_pos cs hΔ.1 hpos_refl
    have heq_L :
        L (CoxeterMatrix.generalizedReflection c β α') =
          cs.geometricRepresentation (s β) (L α') := by
      rw [← csΔ.generalizedRepresentation_simple hc β, hL_equiv, hφ_simple]
    rw [heq_L] at hpos_L
    exact lt_asymm hpos_L hneg_act
  have hLα_β : L α' = β.val := by rw [hα_eq, hL_single]
  calc
    t = (cs.reflectionOfPosRoot ⟨L α', hLα_pos⟩ : W) := hrefl_Lα.symm
    _ = s β := congrArg (fun x : cs.posGeometricRoots ↦ (cs.reflectionOfPosRoot x : W))
          (Subtype.ext hLα_β)

/-- Dyer's criterion (Dyer 1990, Theorem 4.4): if `Δ ⊆ cs.posGeometricRoots` satisfies
`cs.IsDyerSimpleRootSystem Δ`, then the reflections corresponding to `Δ` are precisely the
canonical generators of the reflection subgroup they generate. -/
theorem canonicalGenerators_closure_reflectionOfPosRoot_eq {Δ : Set (B →₀ ℝ)}
    (hΔ : cs.IsDyerSimpleRootSystem Δ) :
    cs.canonicalGenerators
        (Subgroup.closure
          {t : W | ∃ β : cs.posGeometricRoots, β.val ∈ Δ ∧ (cs.reflectionOfPosRoot β).val = t}) =
      {t : W | ∃ β : cs.posGeometricRoots, β.val ∈ Δ ∧ (cs.reflectionOfPosRoot β).val = t} := by
  set R : Set W :=
    {t : W | ∃ β : cs.posGeometricRoots, β.val ∈ Δ ∧ (cs.reflectionOfPosRoot β).val = t}
  set H := Subgroup.closure R
  have hR_sub : R ⊆ cs.canonicalGenerators H := dyer_subset_canonicalGenerators cs hΔ
  have hR_refl : ∀ r ∈ R, cs.IsReflection r := by
    rintro _ ⟨β, -, rfl⟩; exact (cs.reflectionOfPosRoot β).property
  have hH : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr ⟨R, hR_refl, rfl⟩
  let csH := cs.reflectionSubgroupSystem hH
  let J : Set (cs.canonicalGenerators H) := {s | s.val ∈ R}
  have hpar_top : csH.parabolic J = csH.parabolic Set.univ := by
    rw [csH.parabolic_univ]
    refine eq_top_iff.mpr fun g _ ↦ ?_
    refine Subgroup.closure_induction
      (p := fun x hx ↦ (⟨x, hx⟩ : H) ∈ csH.parabolic J)
      (fun r hr ↦ ?_) (one_mem _)
      (fun x y hx hy ihx ihy ↦ mul_mem ihx ihy)
      (fun x hx ihx ↦ inv_mem ihx) g.property
    have hrcan : r ∈ cs.canonicalGenerators H := hR_sub hr
    have hsimp : (⟨r, Subgroup.subset_closure hr⟩ : H) = csH.simple ⟨r, hrcan⟩ :=
      Subtype.ext (cs.reflectionSubgroupSystem_simple hH ⟨r, hrcan⟩).symm
    rw [hsimp]
    exact csH.simple_mem_parabolic hr
  have hJ_univ : J = Set.univ := csH.parabolic_injective hpar_top
  refine Set.Subset.antisymm (fun s hs ↦ ?_) hR_sub
  have : (⟨s, hs⟩ : cs.canonicalGenerators H) ∈ J := by rw [hJ_univ]; trivial
  exact this

end DyerCriterion

/-! ### Non-vacuity and sharpness witnesses on `S₃` -/

section Witnesses

/-- Positive witness for `IsDyerSimpleRootSystem` and Dyer's criterion on
`TauCeti.permCoxeterSystem 3`: the two simple roots `{α₀, α₁}` form a Dyer simple root system, and
their reflections generate the nontrivial group `⊤` with canonical generators `{s₀, s₁}`. -/
theorem exists_isDyerSimpleRootSystem_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ Δ : Set (Fin 2 →₀ ℝ),
      cs.IsDyerSimpleRootSystem Δ ∧
        let R :=
          {t : Equiv.Perm (Fin 3) |
            ∃ β : cs.posGeometricRoots, β.val ∈ Δ ∧ (cs.reflectionOfPosRoot β).val = t}
        Nontrivial (Subgroup.closure R) ∧ cs.canonicalGenerators (Subgroup.closure R) = R := by
  intro cs
  let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
  let α₁ : Fin 2 →₀ ℝ := Finsupp.single 1 1
  let Δ : Set (Fin 2 →₀ ℝ) := {α₀, α₁}
  have hΔ : cs.IsDyerSimpleRootSystem Δ := by
    refine ⟨?_, ?_⟩
    · rintro β (rfl | rfl)
      · exact cs.single_mem_posGeometricRoots 0
      · exact cs.single_mem_posGeometricRoots 1
    · intro β hβ γ hγ hne
      right; refine ⟨3, by omega, ?_⟩
      have hA01 : CoxeterMatrix.A 2 0 1 = 3 := by decide
      have hA10 : CoxeterMatrix.A 2 1 0 = 3 := by decide
      rcases hβ with rfl | rfl <;> rcases hγ with rfl | rfl
      · exact absurd rfl hne
      · simp [α₀, α₁, CoxeterMatrix.geometricForm_single_single, hA01]
      · simp [α₀, α₁, CoxeterMatrix.geometricForm_single_single, hA10]
      · exact absurd rfl hne
  refine ⟨Δ, hΔ, ?_, cs.canonicalGenerators_closure_reflectionOfPosRoot_eq hΔ⟩
  let R :=
    {t : Equiv.Perm (Fin 3) |
      ∃ β : cs.posGeometricRoots, β.val ∈ Δ ∧ (cs.reflectionOfPosRoot β).val = t}
  have hs0 : cs.simple 0 ∈ R :=
    ⟨⟨α₀, cs.single_mem_posGeometricRoots 0⟩, by simp [Δ], cs.reflectionOfPosRoot_single 0⟩
  exact ⟨⟨1, one_mem _⟩, ⟨cs.simple 0, Subgroup.subset_closure hs0⟩,
    fun h ↦ cs.simple_ne_one 0 (congrArg Subtype.val h).symm⟩

/-- Negative witness for `IsDyerSimpleRootSystem` on `TauCeti.permCoxeterSystem 3`: the positive
roots `{α₀, α₀ + α₁}` have positive inner product `1 / 2`, failing Dyer's criterion. -/
theorem exists_not_isDyerSimpleRootSystem_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ Δ : Set (Fin 2 →₀ ℝ),
      Δ ⊆ cs.posGeometricRoots ∧ Nontrivial Δ ∧ ¬ cs.IsDyerSimpleRootSystem Δ := by
  intro cs
  let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
  let α₁ : Fin 2 →₀ ℝ := Finsupp.single 1 1
  let β : Fin 2 →₀ ℝ := α₀ + α₁
  have hA01 : CoxeterMatrix.A 2 0 1 = 3 := by decide
  have hform01 : (CoxeterMatrix.A 2).geometricForm α₀ α₁ = -1 / 2 := by
    rw [CoxeterMatrix.geometricForm_single_single, hA01, one_mul, one_mul]
    have hcos : Real.cos (Real.pi / (3 : ℕ)) = 1 / 2 := by simp
    rw [hcos]; ring
  have hβ_eq : cs.geometricRepresentation (cs.simple 0) α₁ = β := by
    rw [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply, hform01]
    simp only [α₀, α₁, β]
    module
  have hβ_pos : β ∈ cs.posGeometricRoots :=
    cs.mem_posGeometricRoots.mpr
      ⟨hβ_eq ▸ (cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr
        (cs.single_mem_geometricRoots 1),
        add_pos (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots 0)).2
          (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots 1)).2⟩
  let Δ : Set (Fin 2 →₀ ℝ) := {α₀, β}
  have hsub : Δ ⊆ cs.posGeometricRoots := by
    rintro x (rfl | rfl)
    · exact cs.single_mem_posGeometricRoots 0
    · exact hβ_pos
  have hne : α₀ ≠ β := fun h ↦ by
    have h1 := DFunLike.congr_fun h 1
    simp [α₀, α₁, β] at h1
  refine ⟨Δ, hsub, ⟨⟨α₀, Or.inl rfl⟩, ⟨β, Or.inr rfl⟩, fun h ↦ hne (congrArg Subtype.val h)⟩,
    fun hD ↦ ?_⟩
  have hB : (CoxeterMatrix.A 2).geometricForm α₀ β = 1 / 2 := by
    have h00 : (CoxeterMatrix.A 2).geometricForm α₀ α₀ = 1 :=
      (CoxeterMatrix.A 2).geometricForm_single_self 0
    rw [show β = α₀ + α₁ from rfl, map_add, h00, hform01]; ring
  rcases hD.2 α₀ (Or.inl rfl) β (Or.inr rfl) hne with hle | ⟨m, hm, hcos⟩
  · linarith
  · rw [hB] at hcos
    have hcos_nn : 0 ≤ Real.cos (Real.pi / m) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hle2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hm_pos], ?_⟩
      exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos hle2
    linarith

/-- Sharpness witness for Dyer's rank bound on `TauCeti.permCoxeterSystem 3`: the three reflections
`R = {s₀, s₁, s₀ s₁ s₀}` generate `⊤`, whose canonical generators have cardinality
`2 < 3 = R.ncard`. -/
theorem exists_strict_ncard_canonicalGenerators_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ R : Set (Equiv.Perm (Fin 3)),
      (∀ r ∈ R, cs.IsReflection r) ∧ R.Finite ∧
        Nontrivial (Subgroup.closure R) ∧
        (cs.canonicalGenerators (Subgroup.closure R)).ncard < R.ncard := by
  intro cs
  let s₀ := cs.simple 0
  let s₁ := cs.simple 1
  let t := s₀ * s₁ * s₀
  let R : Set (Equiv.Perm (Fin 3)) := {s₀, s₁, t}
  have hR_refl : ∀ r ∈ R, cs.IsReflection r := by
    rintro r (rfl | rfl | rfl)
    · exact cs.isReflection_simple 0
    · exact cs.isReflection_simple 1
    · exact ⟨s₀, 1, by simp [t, s₀, s₁]⟩
  have hR_fin : R.Finite := Set.toFinite R
  have hcl_top : Subgroup.closure R = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← cs.subgroupClosure_range_simple]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hcan_eq : cs.canonicalGenerators ⊤ = {s₀, s₁} := by
    ext x
    rw [cs.mem_canonicalGenerators]
    refine ⟨?_, ?_⟩
    · rintro ⟨hx, -, hsub⟩
      have hleft : cs.leftInversions x = {x} := by
        simpa [cs.subLeftInversions_def] using hsub
      have hlen1 : cs.length x = 1 := by
        rw [← cs.ncard_leftInversions, hleft, Set.ncard_singleton]
      obtain ⟨i, rfl⟩ := cs.length_eq_one_iff.mp hlen1
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨cs.isReflection_simple 0, Subgroup.mem_top _, ?_⟩
        simp [cs.subLeftInversions_def, s₀, cs.leftInversions_simple]
      · refine ⟨cs.isReflection_simple 1, Subgroup.mem_top _, ?_⟩
        simp [cs.subLeftInversions_def, s₁, cs.leftInversions_simple]
  have hs01 : s₀ ≠ s₁ := fun h ↦ absurd (cs.simple_injective h) (by decide)
  have hts0 : t ≠ s₀ := fun h ↦ by
    have h1 : s₁ = s₀ := by
      calc s₁ = s₀ * t * s₀ := by simp [t, s₀, mul_assoc]
        _ = s₀ * s₀ * s₀ := by rw [h]
        _ = s₀ := by simp [s₀]
    exact hs01 h1.symm
  have hts1 : t ≠ s₁ := fun h ↦ by
    have hsq : (s₀ * s₁) ^ 2 = 1 := by
      calc (s₀ * s₁) ^ 2 = t * s₁ := by dsimp only [t]; rw [sq]; group
        _ = 1 := by rw [h]; exact cs.simple_mul_simple_self 1
    have hdvd : CoxeterMatrix.A 2 0 1 ∣ 2 :=
      (cs.simple_mul_simple_pow_eq_one_iff 0 1 2).mp hsq
    have hA : CoxeterMatrix.A 2 0 1 = 3 := by decide
    rw [hA] at hdvd; omega
  refine ⟨R, hR_refl, hR_fin, ⟨⟨1, one_mem _⟩, ⟨s₀, Subgroup.subset_closure (Or.inl rfl)⟩,
    fun h ↦ cs.simple_ne_one 0 (congrArg Subtype.val h).symm⟩, ?_⟩
  rw [hcl_top, hcan_eq]
  have h2 : ({s₀, s₁} : Set (Equiv.Perm (Fin 3))).ncard = 2 := Set.ncard_pair hs01
  have h3 : R.ncard = 3 := by
    rw [show R = insert s₀ (insert s₁ {t}) from rfl,
      Set.ncard_insert_of_notMem (by simp [hs01, hts0.symm]),
      Set.ncard_insert_of_notMem (by simp [hts1.symm]), Set.ncard_singleton]
  omega

end Witnesses

end CoxeterSystem
