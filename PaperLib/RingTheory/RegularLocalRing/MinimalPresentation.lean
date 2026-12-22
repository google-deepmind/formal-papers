/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs

import PaperLib.RingTheory.RegularLocalRing.ParameterQuotient
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Algebra.Module.SpanRankOperations
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Minimal Presentations of Quotients of Regular Local Rings

Given a regular local ring $(T, \mathfrak{m}_T)$ and a proper ideal $\mathfrak{b} \subsetneq T$,
any generators of $\mathfrak{b}$ whose images in the Zariski cotangent space
$\mathfrak{m}_T / \mathfrak{m}_T^2$ are linearly independent over the residue field $\kappa(T)$
can be quotiented out without destroying regularity. Iterating this process until no element of the
pushed-forward ideal remains outside $\mathfrak{m}^2$ yields a regular quotient $T / I$ of smaller
embedding dimension in which $\mathfrak{b}(T/I) \subseteq \mathfrak{m}_{T/I}^2$.

1. **Minimal regular quotients for proper ideals**
   (`IsRegularLocalRing.exists_quotient_le_maximalIdeal_sq`): for any proper ideal
   $\mathfrak{b} \ne \top$ of a regular local ring $T$, there exist $r \in \mathbb{N}$ and a tuple
   $x : \mathrm{Fin}\,r \to T$ in $\mathfrak{b} \cap \mathfrak{m}_T$ whose classes in
   $\mathfrak{m}_T / \mathfrak{m}_T^2$ are linearly independent over $\kappa(T)$, such that
   $I = (x_0, \dots, x_{r-1}) \subseteq \mathfrak{b}$, the quotient $T / I$ is a regular local
   ring with embedding dimension $\mu(\mathfrak{m}_{T/I}) + r = \mu(\mathfrak{m}_T)$,
   $\mathfrak{b}(T/I) \subseteq \mathfrak{m}_{T/I}^2$, and
   $T / \mathfrak{b} \simeq (T / I) / \mathfrak{b}(T/I)$.
2. **Homomorphism minimal presentations and maximal-ideal regular sequences**:
   * `IsRegularLocalRing.exists_minimalPresentation_of_surjective`: any surjective ring
     homomorphism $\pi : T \twoheadrightarrow R$ from a regular local ring onto a local ring $R$
     factors through a regular local quotient $T / I$ ($I \subseteq \ker \pi$) via a surjective
     local homomorphism $\pi' : T / I \twoheadrightarrow R$ satisfying
     $\ker(\pi') \subseteq \mathfrak{m}_{T/I}^2$ (without universe-bumping).
   * `IsLocalRing.spanFinrank_maximalIdeal_eq_of_surjective_ker_le_sq`: any surjective local ring
     homomorphism with kernel inside $\mathfrak{m}^2$ preserves the minimal number of generators of
     the maximal ideal.
   * `IsRegularLocalRing.exists_isRegular_ofFn_maximalIdeal`: every regular local ring $T$ admits
     a regular sequence generating $\mathfrak{m}_T$ of length $\mu(\mathfrak{m}_T)$ whose images
     in $\mathfrak{m}_T / \mathfrak{m}_T^2$ are linearly independent over $\kappa(T)$.
3. **Concrete `[Nontrivial]` witnesses** over $(\mathbb{Q}\llbracket T \rrbracket)\llbracket X
   \rrbracket$ (`IsRegularLocalRing.minimalPresentation_iteratedPowerSeries_rat` and
   `IsRegularLocalRing.minimalPresentation_iteratedPowerSeries_rat_boundary`).

## Main declarations

* `IsRegularLocalRing.exists_quotient_le_maximalIdeal_sq`
* `IsRegularLocalRing.exists_minimalPresentation_of_surjective`
* `IsLocalRing.spanFinrank_maximalIdeal_eq_of_surjective_ker_le_sq`
* `IsRegularLocalRing.exists_isRegular_ofFn_maximalIdeal`
* `IsRegularLocalRing.minimalPresentation_iteratedPowerSeries_rat`
* `IsRegularLocalRing.minimalPresentation_iteratedPowerSeries_rat_boundary`
-/

@[expose] public section

open IsLocalRing

namespace IsLocalRing

section SurjectiveCotangent

/-- Along a surjective homomorphism `π : Q →+* A` of commutative local rings with
`(maximalIdeal Q).FG` whose kernel satisfies `RingHom.ker π ≤ maximalIdeal Q ^ 2`, the maximal
ideals of `Q` and `A` have the same minimal number of generators (`spanFinrank`). -/
theorem spanFinrank_maximalIdeal_eq_of_surjective_ker_le_sq
    {Q A : Type*} [CommRing Q] [IsLocalRing Q] [CommRing A] [IsLocalRing A]
    (hfg : (maximalIdeal Q).FG) {π : Q →+* A} (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≤ maximalIdeal Q ^ 2) :
    (maximalIdeal A).spanFinrank = (maximalIdeal Q).spanFinrank := by
  let e : (Q ⧸ RingHom.ker π) ≃+* A := RingHom.quotientKerEquivOfSurjective hπ
  have _ : IsLocalRing (Q ⧸ RingHom.ker π) := e.symm.isLocalRing
  have hmax_quot : (maximalIdeal Q).map (Ideal.Quotient.mk (RingHom.ker π)) =
      maximalIdeal (Q ⧸ RingHom.ker π) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hspan_quot := TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_of_le_sq hfg hker
  rw [hmax_quot] at hspan_quot
  rw [← map_ringEquiv_maximalIdeal e, Ideal.spanFinrank_map_eq_of_ringEquiv, hspan_quot]

end SurjectiveCotangent

end IsLocalRing

namespace IsRegularLocalRing

section MinimalPresentation

universe u

/-- Lifting cotangent linear independence across the quotient by `t ∈ 𝔪 \ 𝔪²`: if `u : Fin r → T`
has `ResidueField`-linearly independent images in `CotangentSpace (T ⧸ Ideal.span {t})`, then
`Fin.cons t u` has linearly independent images in `CotangentSpace T`. -/
private theorem linearIndependent_cotangentSpace_cons_of_quotient
    {T : Type*} [CommRing T] [IsLocalRing T]
    {t : T} (ht_max : t ∈ maximalIdeal T) (ht_sq : t ∉ maximalIdeal T ^ 2)
    {r : ℕ} {u : Fin r → T} (hu_max : ∀ j, u j ∈ maximalIdeal T)
    [IsLocalRing (T ⧸ Ideal.span {t})]
    (hli : LinearIndependent (ResidueField (T ⧸ Ideal.span {t}))
      (fun j ↦ (maximalIdeal (T ⧸ Ideal.span {t})).toCotangent
        ⟨Ideal.Quotient.mk (Ideal.span {t}) (u j),
          (map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {t}))
            Ideal.Quotient.mk_surjective) ▸
            Ideal.mem_map_of_mem _ (hu_max j)⟩)) :
    LinearIndependent (ResidueField T)
      (fun i : Fin (r + 1) ↦ (maximalIdeal T).toCotangent
        ⟨(Fin.cons t u : Fin (r + 1) → T) i, Fin.cases ht_max hu_max i⟩) := by
  classical
  let J : Ideal T := Ideal.span {t}
  let π₀ : T →+* (T ⧸ J) := Ideal.Quotient.mk J
  have _ : IsLocalHom π₀ := .of_surjective π₀ Ideal.Quotient.mk_surjective
  let cotMap : CotangentSpace T →+ CotangentSpace (T ⧸ J) :=
    QuotientAddGroup.lift ((maximalIdeal T • (⊤ : Submodule T (maximalIdeal T))).toAddSubgroup)
      (((maximalIdeal (T ⧸ J)).toCotangent : maximalIdeal (T ⧸ J) →+ CotangentSpace (T ⧸ J)).comp
        { toFun := fun x ↦ ⟨π₀ x.val, map_nonunit π₀ x.val x.property⟩
          map_zero' := Subtype.ext (map_zero π₀)
          map_add' := fun x y ↦ Subtype.ext (map_add π₀ x.val y.val) })
      fun x hx ↦ by
        rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_top_iff, Ideal.smul_eq_mul,
          ← pow_two] at hx
        change (maximalIdeal (T ⧸ J)).toCotangent ⟨π₀ x.val, map_nonunit π₀ x.val x.property⟩ = 0
        rw [Ideal.toCotangent_eq_zero]
        exact Ideal.pow_right_mono (map_maximalIdeal_le π₀) 2
          (Ideal.map_pow π₀ (maximalIdeal T) 2 ▸ Ideal.mem_map_of_mem π₀ hx)
  have hcot_toCot (x : maximalIdeal T) :
      cotMap ((maximalIdeal T).toCotangent x) =
        (maximalIdeal (T ⧸ J)).toCotangent ⟨π₀ x.val, map_nonunit π₀ x.val x.property⟩ := rfl
  have hcot_smul (c : ResidueField T) (v : CotangentSpace T) :
      cotMap (c • v) = ResidueField.map π₀ c • cotMap v := by
    obtain ⟨s, rfl⟩ := residue_surjective c
    obtain ⟨x, rfl⟩ := (maximalIdeal T).toCotangent_surjective v
    have hsmL : residue T s • (maximalIdeal T).toCotangent x =
        (maximalIdeal T).toCotangent ⟨s * x.val, (s • x).property⟩ := by
      change algebraMap T (ResidueField T) s • (maximalIdeal T).toCotangent x = _
      rw [algebraMap_smul, ← map_smul]; rfl
    have hsmR : ResidueField.map π₀ (residue T s) • cotMap ((maximalIdeal T).toCotangent x) =
        (maximalIdeal (T ⧸ J)).toCotangent
          (π₀ s • ⟨π₀ x.val, map_nonunit π₀ x.val x.property⟩) := by
      rw [ResidueField.map_residue, hcot_toCot]
      change algebraMap (T ⧸ J) (ResidueField (T ⧸ J)) (π₀ s) •
          (maximalIdeal (T ⧸ J)).toCotangent _ = _
      rw [algebraMap_smul, ← map_smul]
    rw [hsmL, hcot_toCot, hsmR]
    congr 1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmap := congrArg cotMap hc
  rw [map_zero, map_sum, Fin.sum_univ_succ] at hmap
  simp only [hcot_smul, hcot_toCot, Fin.cons_zero, Fin.cons_succ] at hmap
  have hzero : (⟨π₀ t, map_nonunit π₀ t ht_max⟩ : maximalIdeal (T ⧸ J)) = 0 :=
    Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t))
  rw [hzero, map_zero, smul_zero, zero_add] at hmap
  have hsucc_res : ∀ j : Fin r, ResidueField.map π₀ (c j.succ) = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun j ↦ ResidueField.map π₀ (c j.succ)) hmap
  have hsucc : ∀ j : Fin r, c j.succ = 0 := fun j ↦
    (ResidueField.map π₀).injective ((hsucc_res j).trans (map_zero _).symm)
  have hc0_eq : (⟨(Fin.cons t u : Fin (r + 1) → T) 0, Fin.cases ht_max hu_max 0⟩ :
      maximalIdeal T) = ⟨t, ht_max⟩ :=
    Subtype.ext rfl
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ ↦ by rw [hsucc j, zero_smul]),
    add_zero, hc0_eq] at hc
  have hcot_ne : (maximalIdeal T).toCotangent ⟨t, ht_max⟩ ≠ 0 := by
    rwa [ne_eq, Ideal.toCotangent_eq_zero]
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hcot_ne
  intro i
  cases i using Fin.cases with
  | zero => exact hc0
  | succ j => exact hsucc j

/-- Strong-induction worker for `IsRegularLocalRing.exists_quotient_le_maximalIdeal_sq`. -/
private theorem exists_quotient_le_maximalIdeal_sq_aux (d : ℕ) :
    ∀ (T : Type u) [CommRing T] [IsRegularLocalRing T],
      (maximalIdeal T).spanFinrank = d →
      ∀ (b : Ideal T), b ≠ ⊤ →
        ∃ (r : ℕ) (x : Fin r → T) (hx : ∀ i, x i ∈ b ∧ x i ∈ maximalIdeal T),
          LinearIndependent (ResidueField T)
            (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, (hx i).2⟩) ∧
          Ideal.span (Set.range x) ≤ b ∧
          ∃ (_ : IsRegularLocalRing (T ⧸ Ideal.span (Set.range x))),
            (maximalIdeal (T ⧸ Ideal.span (Set.range x))).spanFinrank + r =
              (maximalIdeal T).spanFinrank ∧
            b.map (Ideal.Quotient.mk (Ideal.span (Set.range x))) ≤
              maximalIdeal (T ⧸ Ideal.span (Set.range x)) ^ 2 ∧
            Nonempty ((T ⧸ b) ≃+*
              ((T ⧸ Ideal.span (Set.range x)) ⧸
                b.map (Ideal.Quotient.mk (Ideal.span (Set.range x))))) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T _ _ hd b hb
    have hb_le_max : b ≤ maximalIdeal T := le_maximalIdeal hb
    by_cases hble : b ≤ maximalIdeal T ^ 2
    · let x : Fin 0 → T := Fin.elim0
      have hx : ∀ i : Fin 0, x i ∈ b ∧ x i ∈ maximalIdeal T := fun i ↦ Fin.elim0 i
      have hli : LinearIndependent (ResidueField T)
          (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, (hx i).2⟩) :=
        linearIndependent_empty_type
      have hI_le : Ideal.span (Set.range x) ≤ b :=
        Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i
      have hreg : IsRegularLocalRing (T ⧸ Ideal.span (Set.range x)) :=
        quotient_of_linearIndependent_cotangentSpace x (fun i ↦ (hx i).2) hli
      refine ⟨0, x, hx, hli, hI_le, hreg, ?_, ?_,
        ⟨(DoubleQuot.quotQuotEquivQuotOfLE hI_le).symm⟩⟩
      · have hdim := spanFinrank_quotient_of_linearIndependent_cotangentSpace
          x (fun i ↦ (hx i).2) hli
        rw [hdim, Fintype.card_fin, Nat.sub_zero, add_zero]
      · rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
        exact Ideal.map_mono hble
    · obtain ⟨t, ht_b, ht_sq⟩ := not_le_iff_exists_mem_notMem.mp hble
      have ht_max : t ∈ maximalIdeal T := hb_le_max ht_b
      have ht_ne : t ≠ 0 := fun h0 ↦ ht_sq (h0 ▸ zero_mem _)
      let J₀ : Ideal T := Ideal.span {t}
      let T₁ := T ⧸ J₀
      let π₀ : T →+* T₁ := Ideal.Quotient.mk J₀
      have hreg₁ : IsRegularLocalRing T₁ :=
        TauCeti.IsRegularLocalRing.quotient_span_singleton ht_max ht_sq
      have hdrop₁ : (maximalIdeal T₁).spanFinrank + 1 = (maximalIdeal T).spanFinrank :=
        TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one ht_ne
      let b₁ : Ideal T₁ := b.map π₀
      have hb₁_ne_top : b₁ ≠ ⊤ := by
        have hb₁_le : b₁ ≤ maximalIdeal T₁ := by
          rw [← map_maximalIdeal_of_surjective π₀ Ideal.Quotient.mk_surjective]
          exact Ideal.map_mono hb_le_max
        exact fun htop ↦ (maximalIdeal.isMaximal T₁).ne_top (top_le_iff.mp (htop ▸ hb₁_le))
      obtain ⟨r₁, y, hy, hli₁, _, hreg_quot₁, _, hsq₁, _⟩ :=
        ih (maximalIdeal T₁).spanFinrank (by omega) T₁ rfl b₁ hb₁_ne_top
      choose u hu_b hu_eq using fun j : Fin r₁ ↦
        (Ideal.mem_map_iff_of_surjective π₀ Ideal.Quotient.mk_surjective).mp (hy j).1
      let x : Fin (r₁ + 1) → T := Fin.cons t u
      have hx : ∀ i : Fin (r₁ + 1), x i ∈ b ∧ x i ∈ maximalIdeal T := by
        intro i
        cases i using Fin.cases with
        | zero => exact ⟨ht_b, ht_max⟩
        | succ j => exact ⟨hu_b j, hb_le_max (hu_b j)⟩
      have hli : LinearIndependent (ResidueField T)
          (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, (hx i).2⟩) := by
        refine linearIndependent_cotangentSpace_cons_of_quotient ht_max ht_sq
          (fun j ↦ hb_le_max (hu_b j)) ?_
        have hfun : (fun j : Fin r₁ ↦ (maximalIdeal T₁).toCotangent
            ⟨π₀ (u j), (map_maximalIdeal_of_surjective π₀ Ideal.Quotient.mk_surjective) ▸
              Ideal.mem_map_of_mem _ (hb_le_max (hu_b j))⟩) =
            (fun j : Fin r₁ ↦ (maximalIdeal T₁).toCotangent ⟨y j, (hy j).2⟩) := by
          ext j
          congr 1
          exact Subtype.ext (hu_eq j)
        change LinearIndependent (ResidueField T₁) _
        exact hfun ▸ hli₁
      let I : Ideal T := Ideal.span (Set.range x)
      have hI_le : I ≤ b := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact (hx i).1
      have hreg : IsRegularLocalRing (T ⧸ I) :=
        quotient_of_linearIndependent_cotangentSpace x (fun i ↦ (hx i).2) hli
      refine ⟨r₁ + 1, x, hx, hli, hI_le, hreg, ?_, ?_,
        ⟨(DoubleQuot.quotQuotEquivQuotOfLE hI_le).symm⟩⟩
      · have hdim_krull := ringKrullDim_quotient_add_card_eq x (fun i ↦ (hx i).2) hli
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := T ⧸ I),
          ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := T), Fintype.card_fin] at hdim_krull
        exact_mod_cast hdim_krull
      · let I₁ : Ideal T₁ := Ideal.span (Set.range y)
        have hI_map : I.map π₀ = I₁ := by
          rw [Ideal.map_span, ← Set.range_comp]
          have hcomp : π₀ ∘ x = Fin.cons (0 : T₁) y := by
            ext i
            cases i using Fin.cases with
            | zero => exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
            | succ j => exact hu_eq j
          rw [hcomp, Fin.range_cons, Ideal.span_insert_zero]
        have hJ₀_le_I : J₀ ≤ I :=
          (Ideal.span_singleton_le_iff_mem I).mpr (Ideal.subset_span ⟨0, rfl⟩)
        let e₀ : (T₁ ⧸ I₁) ≃+* (T ⧸ I) :=
          (Ideal.quotEquivOfEq hI_map.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hJ₀_le_I)
        have hcomp_mk : ((e₀ : (T₁ ⧸ I₁) →+* (T ⧸ I)).comp
            (Ideal.Quotient.mk I₁)).comp π₀ = Ideal.Quotient.mk I :=
          RingHom.ext fun _ ↦ rfl
        have hmap_le := Ideal.map_mono (f := (e₀ : (T₁ ⧸ I₁) →+* (T ⧸ I))) hsq₁
        change ((b.map π₀).map (Ideal.Quotient.mk I₁)).map (e₀ : (T₁ ⧸ I₁) →+* (T ⧸ I)) ≤
          (maximalIdeal (T₁ ⧸ I₁) ^ 2).map (e₀ : (T₁ ⧸ I₁) →+* (T ⧸ I)) at hmap_le
        rw [Ideal.map_map, Ideal.map_map, hcomp_mk, Ideal.map_pow,
          map_maximalIdeal_of_surjective _ e₀.surjective] at hmap_le
        exact hmap_le

/-- **Minimal regular presentation of a proper ideal in a regular local ring**: for any proper
ideal `b ≠ ⊤` in a regular local ring `T`, there exist `r : ℕ` and a tuple `x : Fin r → T` in
`b ∩ maximalIdeal T` whose images in `CotangentSpace T` are linearly independent over
`ResidueField T` such that, letting `I := Ideal.span (Set.range x)`, we have `I ≤ b`,
`T ⧸ I` is a regular local ring with `(maximalIdeal (T ⧸ I)).spanFinrank + r =
(maximalIdeal T).spanFinrank`, `b.map (Ideal.Quotient.mk I) ≤ maximalIdeal (T ⧸ I) ^ 2`, and
`(T ⧸ b) ≃+* ((T ⧸ I) ⧸ b.map (Ideal.Quotient.mk I))`. -/
theorem exists_quotient_le_maximalIdeal_sq {T : Type*} [CommRing T] [IsRegularLocalRing T]
    {b : Ideal T} (hb : b ≠ ⊤) :
    ∃ (r : ℕ) (x : Fin r → T) (hx : ∀ i, x i ∈ b ∧ x i ∈ maximalIdeal T),
      LinearIndependent (ResidueField T)
        (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, (hx i).2⟩) ∧
      Ideal.span (Set.range x) ≤ b ∧
      ∃ (_ : IsRegularLocalRing (T ⧸ Ideal.span (Set.range x))),
        (maximalIdeal (T ⧸ Ideal.span (Set.range x))).spanFinrank + r =
          (maximalIdeal T).spanFinrank ∧
        b.map (Ideal.Quotient.mk (Ideal.span (Set.range x))) ≤
          maximalIdeal (T ⧸ Ideal.span (Set.range x)) ^ 2 ∧
        Nonempty ((T ⧸ b) ≃+*
          ((T ⧸ Ideal.span (Set.range x)) ⧸
            b.map (Ideal.Quotient.mk (Ideal.span (Set.range x))))) :=
  exists_quotient_le_maximalIdeal_sq_aux _ T rfl b hb

/-- **Homomorphism minimal presentation**: any surjective ring homomorphism `π : T →+* R` from a
regular local ring `T` onto a local ring `R` factors through a regular local quotient `T ⧸ I`
(`I ≤ RingHom.ker π`) via a surjective local homomorphism `π' : (T ⧸ I) →+* R` whose kernel
satisfies `RingHom.ker π' ≤ maximalIdeal (T ⧸ I) ^ 2`. -/
theorem exists_minimalPresentation_of_surjective
    {T : Type*} [CommRing T] [IsRegularLocalRing T]
    {R : Type*} [CommRing R] [IsLocalRing R]
    (π : T →+* R) (hπ : Function.Surjective π) :
    ∃ (I : Ideal T), I ≤ RingHom.ker π ∧
      ∃ (_ : IsRegularLocalRing (T ⧸ I)) (π' : (T ⧸ I) →+* R),
        π'.comp (Ideal.Quotient.mk I) = π ∧
        IsLocalHom π' ∧
        Function.Surjective π' ∧
        RingHom.ker π' ≤ maximalIdeal (T ⧸ I) ^ 2 := by
  have hb : RingHom.ker π ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ RingHom.ker π := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨_, x, _, _, hI_le, hreg, _, hsq, _⟩ := exists_quotient_le_maximalIdeal_sq hb
  let I : Ideal T := Ideal.span (Set.range x)
  let π' : (T ⧸ I) →+* R := Ideal.Quotient.lift I π (fun _ h ↦ hI_le h)
  have hcomp : π'.comp (Ideal.Quotient.mk I) = π := RingHom.ext fun _ ↦ rfl
  have hsurj : Function.Surjective π' :=
    Function.Surjective.of_comp (g := Ideal.Quotient.mk I)
      (by rw [← RingHom.coe_comp, hcomp]; exact hπ)
  have hloc : IsLocalHom π' := .of_surjective π' hsurj
  have hker : RingHom.ker π' ≤ maximalIdeal (T ⧸ I) ^ 2 := by
    simpa only [π', Ideal.ker_quotient_lift] using hsq
  exact ⟨I, hI_le, hreg, π', hcomp, hloc, hsurj, hker⟩

/-- Every regular local ring `T` admits a tuple `x : Fin (maximalIdeal T).spanFinrank → T` of
elements in `maximalIdeal T` whose images in `CotangentSpace T` are linearly independent over
`ResidueField T`, whose span equals `maximalIdeal T`, and whose associated list `List.ofFn x` is a
regular sequence in `T`. -/
theorem exists_isRegular_ofFn_maximalIdeal (T : Type*) [CommRing T] [IsRegularLocalRing T] :
    ∃ (x : Fin (maximalIdeal T).spanFinrank → T) (hx : ∀ i, x i ∈ maximalIdeal T),
      RingTheory.Sequence.IsRegular T (List.ofFn x) ∧
      Ideal.span (Set.range x) = maximalIdeal T ∧
      LinearIndependent (ResidueField T)
        (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, hx i⟩) := by
  classical
  have hfin : Module.finrank (ResidueField T) (CotangentSpace T) = (maximalIdeal T).spanFinrank :=
    (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace (R := T)).symm
  let b : Module.Basis (Fin (maximalIdeal T).spanFinrank) (ResidueField T) (CotangentSpace T) :=
    (Module.finBasis (ResidueField T) (CotangentSpace T)).reindex (finCongr hfin)
  choose x' hx' using fun i : Fin (maximalIdeal T).spanFinrank ↦
    (maximalIdeal T).toCotangent_surjective (b i)
  let x : Fin (maximalIdeal T).spanFinrank → T := fun i ↦ (x' i : T)
  have hx_max : ∀ i, x i ∈ maximalIdeal T := fun i ↦ (x' i).property
  have hfun : (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, hx_max i⟩) = b := funext hx'
  have hli : LinearIndependent (ResidueField T)
      (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, hx_max i⟩) :=
    hfun ▸ b.linearIndependent
  have hcot_span : Submodule.span (ResidueField T)
      ((maximalIdeal T).toCotangent '' Set.range x') = ⊤ := by
    rw [← Set.range_comp]
    have hcomp : (maximalIdeal T).toCotangent ∘ x' = b := funext hx'
    rw [hcomp, b.span_eq]
  have hsub_span : Submodule.span T (Set.range x') = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp hcot_span
  have hspan_x : Ideal.span (Set.range x) = maximalIdeal T := by
    have hmap := congrArg (Submodule.map (maximalIdeal T).subtype) hsub_span
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype] at hmap
  exact ⟨x, hx_max, isRegular_ofFn_of_linearIndependent_cotangentSpace x hx_max hli,
    hspan_x, hli⟩

end MinimalPresentation

section Witnesses

/-- Concrete positive `[Nontrivial]` witness: in the two-dimensional regular local ring
`R = PowerSeries (PowerSeries ℚ)` and for `b = Ideal.span {X, (C X) ^ 2}`, quotienting out
`I = Ideal.span {X}` gives a nontrivial regular local ring `R ⧸ I` with `I ≤ b`,
`¬ b ≤ maximalIdeal R ^ 2`,
`(maximalIdeal (R ⧸ I)).spanFinrank + 1 = (maximalIdeal R).spanFinrank`,
`b.map (Ideal.Quotient.mk I) ≤ maximalIdeal (R ⧸ I) ^ 2`,
`b.map (Ideal.Quotient.mk I) ≠ ⊥`, and
`(R ⧸ b) ≃+* ((R ⧸ I) ⧸ b.map (Ideal.Quotient.mk I))`. -/
theorem minimalPresentation_iteratedPowerSeries_rat :
    let R := PowerSeries (PowerSeries ℚ)
    let b : Ideal R := Ideal.span {(PowerSeries.X : R), (PowerSeries.C PowerSeries.X) ^ 2}
    let I : Ideal R := Ideal.span {(PowerSeries.X : R)}
    Nontrivial (R ⧸ b) ∧ Nontrivial (R ⧸ I) ∧ I ≤ b ∧ ¬ b ≤ maximalIdeal R ^ 2 ∧
      ∃ (_ : IsRegularLocalRing (R ⧸ I)),
        (maximalIdeal (R ⧸ I)).spanFinrank + 1 = (maximalIdeal R).spanFinrank ∧
        b.map (Ideal.Quotient.mk I) ≤ maximalIdeal (R ⧸ I) ^ 2 ∧
        b.map (Ideal.Quotient.mk I) ≠ ⊥ ∧
        Nonempty ((R ⧸ b) ≃+* ((R ⧸ I) ⧸ b.map (Ideal.Quotient.mk I))) := by
  let R := PowerSeries (PowerSeries ℚ)
  let b : Ideal R := Ideal.span {(PowerSeries.X : R), (PowerSeries.C PowerSeries.X) ^ 2}
  let I : Ideal R := Ideal.span {(PowerSeries.X : R)}
  have hX_max : (PowerSeries.X : R) ∈ maximalIdeal R := TauCeti.PowerSeries.X_mem_maximalIdeal
  have hCX_max : (PowerSeries.C PowerSeries.X : R) ∈ maximalIdeal R := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C]
    exact TauCeti.PowerSeries.X_mem_maximalIdeal (R := ℚ)
  have hb_le_max : b ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact hX_max
    · rw [sq]
      exact Ideal.mul_mem_left _ _ hCX_max
  have hb_ne_top : b ≠ ⊤ := fun htop ↦
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hb_le_max))
  have _ : Nontrivial (R ⧸ b) := Ideal.Quotient.nontrivial_iff.mpr hb_ne_top
  obtain ⟨_, hregI, _⟩ := quotient_iteratedPowerSeries_rat_X
  have hX_not_sq : (PowerSeries.X : R) ∉ maximalIdeal R ^ 2 :=
    (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hX_max
      PowerSeries.X_ne_zero).mp hregI
  have hI_le_b : I ≤ b :=
    (Ideal.span_singleton_le_iff_mem b).mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hb_not_sq : ¬ b ≤ maximalIdeal R ^ 2 := fun hle ↦
    hX_not_sq (hle (Ideal.subset_span (Set.mem_insert _ _)))
  refine ⟨inferInstance, inferInstance, hI_le_b, hb_not_sq, hregI, ?_, ?_, ?_,
    ⟨(DoubleQuot.quotQuotEquivQuotOfLE hI_le_b).symm⟩⟩
  · exact TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
      (PowerSeries.X_ne_zero (R := PowerSeries ℚ))
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, rfl | rfl, rfl⟩
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact zero_mem _
    · rw [map_pow, pow_two, pow_two]
      have hmem : Ideal.Quotient.mk I (PowerSeries.C PowerSeries.X) ∈ maximalIdeal (R ⧸ I) := by
        rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ hCX_max
      exact Ideal.mul_mem_mul hmem hmem
  · intro hbot
    have hmem :
        Ideal.Quotient.mk I ((PowerSeries.C (PowerSeries.X : PowerSeries ℚ)) ^ 2) = 0 := by
      rw [← Ideal.mem_bot, ← hbot]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have heq := congrArg (PowerSeries.quotientSpanXRingEquiv (PowerSeries ℚ)) hmem
    dsimp only [I] at heq
    rw [PowerSeries.quotientSpanXRingEquiv_mk, map_pow, PowerSeries.constantCoeff_C,
      map_zero] at heq
    exact pow_ne_zero 2 PowerSeries.X_ne_zero heq

/-- Concrete boundary `[Nontrivial]` witness: in `R = PowerSeries (PowerSeries ℚ)`, the ideal
`b = Ideal.span {X}` fails `b ≤ maximalIdeal R ^ 2`, yet taking `I = b` gives a nontrivial regular
local ring `R ⧸ I` with `b.map (Ideal.Quotient.mk I) = ⊥ ≤ maximalIdeal (R ⧸ I) ^ 2`. -/
theorem minimalPresentation_iteratedPowerSeries_rat_boundary :
    let R := PowerSeries (PowerSeries ℚ)
    let b : Ideal R := Ideal.span {(PowerSeries.X : R)}
    let I : Ideal R := b
    Nontrivial (R ⧸ b) ∧ ¬ b ≤ maximalIdeal R ^ 2 ∧
      ∃ (_ : IsRegularLocalRing (R ⧸ I)),
        (maximalIdeal (R ⧸ I)).spanFinrank + 1 = (maximalIdeal R).spanFinrank ∧
        b.map (Ideal.Quotient.mk I) = ⊥ ∧
        b.map (Ideal.Quotient.mk I) ≤ maximalIdeal (R ⧸ I) ^ 2 ∧
        Nonempty ((R ⧸ b) ≃+* ((R ⧸ I) ⧸ b.map (Ideal.Quotient.mk I))) := by
  let R := PowerSeries (PowerSeries ℚ)
  let b : Ideal R := Ideal.span {(PowerSeries.X : R)}
  have hX_max : (PowerSeries.X : R) ∈ maximalIdeal R := TauCeti.PowerSeries.X_mem_maximalIdeal
  obtain ⟨_, hreg, _⟩ := quotient_iteratedPowerSeries_rat_X
  have hX_not_sq : (PowerSeries.X : R) ∉ maximalIdeal R ^ 2 :=
    (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hX_max
      PowerSeries.X_ne_zero).mp hreg
  have hb_not_sq : ¬ b ≤ maximalIdeal R ^ 2 := fun hle ↦
    hX_not_sq (hle (Ideal.mem_span_singleton_self _))
  refine ⟨inferInstance, hb_not_sq, hreg, ?_, Ideal.map_quotient_self b, ?_,
    ⟨(DoubleQuot.quotQuotEquivQuotOfLE le_rfl).symm⟩⟩
  · exact TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
      (PowerSeries.X_ne_zero (R := PowerSeries ℚ))
  · rw [Ideal.map_quotient_self]
    exact bot_le

end Witnesses

end IsRegularLocalRing
