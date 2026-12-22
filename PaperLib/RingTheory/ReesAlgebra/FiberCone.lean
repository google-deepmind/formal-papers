/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.HilbertCoeff
public import PaperLib.RingTheory.ReesAlgebra.AssociatedGraded
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Northcott–Rees Module Finiteness, Fiber-Cone Dimension Invariance, and Analytic Spread Witnesses

Building on `PaperLib.RingTheory.ReesAlgebra.AssociatedGraded` and
`PaperLib.RingTheory.Filtration.HilbertCoeff`, this module proves both directions of the
Northcott–Rees module-finiteness criterion relating reductions `K.IsReductionOn I R` to module
finiteness of `reesAlgebra I` over `reesAlgebra K` along `reesAlgebra.inclusionAlgHom`. From this it
deduces module finiteness, integrality, nilpotency of the kernel, and Krull dimension invariance of
the induced fiber-cone homomorphism `reesAlgebra.FiberCone.mapOfLe`, yielding invariance of
`Ideal.analyticSpread` along reductions over local rings. Finally, it constructs explicit
`[Nontrivial]` witnesses over `ZMod (2 ^ 3)` (non-injective special-fiber reduction map with
analytic spread `0`) and over the discrete valuation ring
`Localization.AtPrime (Ideal.span {Polynomial.X})` (special fiber ring isomorphic to `K[X]` with
analytic spread `1`).

## Main declarations

* `reesAlgebra.isReductionOn_of_finite`, `Ideal.IsReductionOn.finite_inclusionAlgHom`,
  `Ideal.IsReductionOn.isIntegral_inclusionAlgHom`,
  `reesAlgebra.finite_inclusionAlgHom_iff_isReductionOn`: Northcott–Rees module-finiteness
  criterion and integrality of `reesAlgebra I` over `reesAlgebra K`.
* `Ideal.IsReductionOn.moduleFinite_fiberCone_range`,
  `Ideal.IsReductionOn.finite_fiberCone_mapOfLe`,
  `Ideal.IsReductionOn.isIntegral_fiberCone_range`,
  `Ideal.IsReductionOn.isIntegral_fiberCone_mapOfLe`,
  `Ideal.IsReductionOn.ker_fiberCone_mapOfLe_le_nilradical`,
  `Ideal.IsReductionOn.ringKrullDim_fiberCone_eq`, `Ideal.IsReductionOn.analyticSpread_eq`,
  `Ideal.analyticSpread_eq_zero_of_pow_eq_bot`: fiber-cone finiteness, integrality, nilpotent
  kernel, and Krull dimension / analytic spread invariance along reductions.
* `Ideal.maximalIdeal_zmod_two_cube`, `Ideal.span_four_lt_span_two_zmod_two_cube`,
  `Ideal.isReductionOn_span_four_span_two_zmod_two_cube`,
  `Ideal.zmodTwoCubeSpecialFiberNilpotent`,
  `Ideal.zmodTwoCubeSpecialFiberNilpotent_ne_zero`,
  `Ideal.mapOfLe_zmodTwoCubeSpecialFiberNilpotent`,
  `Ideal.zmodTwoCubeSpecialFiberNilpotent_sq`,
  `Ideal.not_injective_mapOfLe_specialFiberRing_zmod_two_cube`,
  `Ideal.analyticSpread_span_two_zmod_two_cube`,
  `Ideal.analyticSpread_span_four_zmod_two_cube`: Artinian local witness over `ZMod (2 ^ 3)`.
* `Polynomial.instIsPrimeSpanX`, `Ideal.specialFiberRingMaximalLocalizationSpanXRingEquiv`,
  `Ideal.analyticSpread_maximalIdeal_localization_span_X`,
  `Ideal.analyticSpread_maximalIdeal_localization_span_X_rat`: discrete valuation ring witness over
  `K[X]_{(X)}` and `ℚ[X]_{(X)}` with positive analytic spread `1`.
-/

public section

open Polynomial

/-! ### Northcott–Rees module finiteness and analytic spread invariance -/

section NorthcottRees

variable {R : Type*} [CommRing R]

namespace reesAlgebra

/-- **Northcott–Rees module-finiteness criterion (finiteness to reduction).** If `K ≤ I` and
`reesAlgebra I` is finitely generated as a module over `reesAlgebra K` along
`reesAlgebra.inclusionAlgHom hKI`, then `K` is a reduction of `I` on `R` (requiring no finite
generation assumption on `I`). -/
theorem isReductionOn_of_finite {K I : Ideal R} (hKI : K ≤ I)
    (hfin : (inclusionAlgHom hKI).toRingHom.Finite) : K.IsReductionOn I R := by
  let _ : Algebra (reesAlgebra K) (reesAlgebra I) := (inclusionAlgHom hKI).toRingHom.toAlgebra
  have hSM : Module.Finite (reesAlgebra K) (reesAlgebra I) := hfin
  obtain ⟨G, hG⟩ := hSM.fg_top
  let n₀ : ℕ := G.sup fun g ↦ (g : R[X]).natDegree
  refine (Ideal.isReductionOn_ring_iff K I).mpr ⟨hKI, n₀, le_antisymm ?_ (fun x hx ↦ ?_)⟩
  · rw [pow_succ']
    exact Ideal.mul_mono_left hKI
  · let m : reesAlgebra I := ⟨monomial (n₀ + 1) x, reesAlgebra.monomial_mem.mpr hx⟩
    have hm : m ∈ Submodule.span (reesAlgebra K) (G : Set (reesAlgebra I)) := by
      rw [hG]
      exact Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hm
    have hx_eq : x = ∑ g ∈ G, ((c g : R[X]) * (g : R[X])).coeff (n₀ + 1) := by
      have hcoeff := congrArg (fun f : reesAlgebra I ↦ ((reesAlgebra I).val f).coeff (n₀ + 1)) hc
      rw [map_sum, finsetSum_coeff] at hcoeff
      have halg : ∀ k : reesAlgebra K,
          (algebraMap (reesAlgebra K) (reesAlgebra I) k : R[X]) = (k : R[X]) :=
        fun k ↦ coe_inclusionAlgHom hKI k
      simpa only [m, Subalgebra.coe_val, coeff_monomial_same, Algebra.smul_def,
        Subalgebra.coe_mul, halg] using hcoeff.symm
    rw [hx_eq]
    refine Ideal.sum_mem _ fun g hg ↦ ?_
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = n₀ + 1 := Finset.mem_antidiagonal.mp hpq
    by_cases hq : n₀ < pq.2
    · have hdeg : (g : R[X]).natDegree < pq.2 :=
        lt_of_le_of_lt (Finset.le_sup (f := fun y : reesAlgebra I ↦ (y : R[X]).natDegree) hg) hq
      rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      exact (K * I ^ n₀).zero_mem
    · push Not at hq
      have hc_mem : (c g : R[X]).coeff pq.1 ∈ K ^ pq.1 :=
        (mem_reesAlgebra_iff K _).mp (c g).property pq.1
      have hg_mem : (g : R[X]).coeff pq.2 ∈ I ^ pq.2 :=
        (mem_reesAlgebra_iff I _).mp g.property pq.2
      have hc_mem' : (c g : R[X]).coeff pq.1 ∈ K * I ^ (pq.1 - 1) := by
        have hpow_eq : K ^ pq.1 = K * K ^ (pq.1 - 1) := by
          conv_lhs => rw [show pq.1 = pq.1 - 1 + 1 by omega, pow_succ']
        rw [hpow_eq] at hc_mem
        exact Ideal.mul_mono_right (Ideal.pow_right_mono hKI (pq.1 - 1)) hc_mem
      have hprod : (c g : R[X]).coeff pq.1 * (g : R[X]).coeff pq.2 ∈
          (K * I ^ (pq.1 - 1)) * I ^ pq.2 :=
        Ideal.mul_mem_mul hc_mem' hg_mem
      rwa [mul_assoc, ← pow_add, show pq.1 - 1 + pq.2 = n₀ by omega] at hprod

end reesAlgebra

namespace Ideal.IsReductionOn

/-- **Northcott–Rees module-finiteness criterion (reduction to finiteness).** If `I` is finitely
generated and `K` is a reduction of `I` on `R`, then `reesAlgebra I` is finitely generated as a
module over `reesAlgebra K` along `reesAlgebra.inclusionAlgHom hred.le`. -/
theorem finite_inclusionAlgHom {K I : Ideal R} (hI : I.FG) (hred : K.IsReductionOn I R) :
    (reesAlgebra.inclusionAlgHom hred.le).toRingHom.Finite := by
  obtain ⟨_, n₀, hn₀⟩ := (Ideal.isReductionOn_ring_iff K I).mp hred
  have hpow (m : ℕ) : K ^ m * I ^ n₀ = I ^ (n₀ + m) := by
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top, Ideal.top_mul, add_zero]
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, pow_add, ← mul_assoc, hn₀, ← pow_add,
        show n₀ + 1 + m = n₀ + (m + 1) by omega]
  let _ : Algebra (reesAlgebra K) (reesAlgebra I) :=
    (reesAlgebra.inclusionAlgHom hred.le).toRingHom.toAlgebra
  have hsmul_coe (c : reesAlgebra K) (g : reesAlgebra I) :
      ((c • g : reesAlgebra I) : R[X]) = (c : R[X]) * (g : R[X]) := by
    rw [Algebra.smul_def, Subalgebra.coe_mul]
    exact congrArg (· * (g : R[X])) (reesAlgebra.coe_inclusionAlgHom hred.le c)
  choose S hS using fun k : ℕ ↦ hI.pow (n := k)
  let T : Set (reesAlgebra I) :=
    ⋃ k : Fin (n₀ + 1), Set.range fun s : ↥(S k.val) ↦
      (⟨monomial k.val s.val, reesAlgebra.monomial_mem.mpr
          (hS k.val ▸ Ideal.subset_span s.property)⟩ :
        reesAlgebra I)
  have hT_fin : T.Finite := Set.finite_iUnion fun _ ↦ Set.finite_range _
  have hspan_le {k : ℕ} (hk : k ≤ n₀) {a : R} (ha : a ∈ I ^ k) :
      (⟨monomial k a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) ∈
        Submodule.span (reesAlgebra K) T := by
    have ha' : a ∈ Ideal.span (S k : Set R) := hS k ▸ ha
    have hmem_k {x : R} (hx : x ∈ Ideal.span (S k : Set R)) : x ∈ I ^ k := hS k ▸ hx
    suffices ∀ x (hx : x ∈ Ideal.span (S k : Set R)),
        (⟨monomial k x, reesAlgebra.monomial_mem.mpr (hmem_k hx)⟩ : reesAlgebra I) ∈
          Submodule.span (reesAlgebra K) T from this a ha'
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      apply Submodule.subset_span
      exact Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨x, hx⟩, Subtype.ext rfl⟩
    | zero =>
      have h0 : (⟨monomial k 0, reesAlgebra.monomial_mem.mpr (I ^ k).zero_mem⟩ :
          reesAlgebra I) = 0 := Subtype.ext (monomial_zero_right k)
      rw [h0]
      exact (Submodule.span (reesAlgebra K) T).zero_mem
    | add x y hx' hy' ihx ihy =>
      have hadd : (⟨monomial k (x + y),
          reesAlgebra.monomial_mem.mpr ((I ^ k).add_mem (hmem_k hx') (hmem_k hy'))⟩ :
            reesAlgebra I) =
          ⟨monomial k x, reesAlgebra.monomial_mem.mpr (hmem_k hx')⟩ +
            ⟨monomial k y, reesAlgebra.monomial_mem.mpr (hmem_k hy')⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_add]; exact map_add (monomial k) x y)
      rw [hadd]
      exact (Submodule.span (reesAlgebra K) T).add_mem ihx ihy
    | smul r x hx' ih =>
      have hsmul : (⟨monomial k (r • x),
          reesAlgebra.monomial_mem.mpr ((I ^ k).smul_mem r (hmem_k hx'))⟩ : reesAlgebra I) =
          algebraMap R (reesAlgebra K) r •
            ⟨monomial k x, reesAlgebra.monomial_mem.mpr (hmem_k hx')⟩ :=
        Subtype.ext (by
          rw [hsmul_coe, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq]
          change monomial k (r • x) = C r * monomial k x
          rw [smul_eq_mul, C_mul_monomial])
      rw [hsmul]
      exact (Submodule.span (reesAlgebra K) T).smul_mem (algebraMap R (reesAlgebra K) r) ih
  have hmon (n : ℕ) {a : R} (ha : a ∈ I ^ n) :
      (⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) ∈
        Submodule.span (reesAlgebra K) T := by
    by_cases hn : n ≤ n₀
    · exact hspan_le hn ha
    · obtain ⟨m, rfl⟩ : ∃ m, n = n₀ + m := ⟨n - n₀, by omega⟩
      have ha' : a ∈ K ^ m * I ^ n₀ := (hpow m).symm ▸ ha
      suffices ∀ x (hx : x ∈ K ^ m * I ^ n₀),
          (⟨monomial (n₀ + m) x, reesAlgebra.monomial_mem.mpr (hpow m ▸ hx)⟩ : reesAlgebra I) ∈
            Submodule.span (reesAlgebra K) T from this a ha'
      intro x hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem b hb c hc =>
        have hmul : (⟨monomial (n₀ + m) (b * c),
            reesAlgebra.monomial_mem.mpr (hpow m ▸ Ideal.mul_mem_mul hb hc)⟩ : reesAlgebra I) =
            (⟨monomial m b, reesAlgebra.monomial_mem.mpr hb⟩ : reesAlgebra K) •
              ⟨monomial n₀ c, reesAlgebra.monomial_mem.mpr hc⟩ :=
          Subtype.ext (by
            rw [hsmul_coe]
            change (monomial (n₀ + m) (b * c) : R[X]) = monomial m b * monomial n₀ c
            rw [monomial_mul_monomial, add_comm n₀ m])
        rw [hmul]
        exact (Submodule.span (reesAlgebra K) T).smul_mem _ (hspan_le le_rfl hc)
      | add x hx' y hy' ihx ihy =>
        have hadd : (⟨monomial (n₀ + m) (x + y),
            reesAlgebra.monomial_mem.mpr (hpow m ▸ (K ^ m * I ^ n₀).add_mem hx' hy')⟩ :
              reesAlgebra I) =
            ⟨monomial (n₀ + m) x, reesAlgebra.monomial_mem.mpr (hpow m ▸ hx')⟩ +
              ⟨monomial (n₀ + m) y, reesAlgebra.monomial_mem.mpr (hpow m ▸ hy')⟩ :=
          Subtype.ext (by rw [Subalgebra.coe_add]; exact map_add (monomial (n₀ + m)) x y)
        rw [hadd]
        exact (Submodule.span (reesAlgebra K) T).add_mem ihx ihy
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨T, hT_fin, top_unique fun f _ ↦ ?_⟩)
  rw [reesAlgebra.as_sum_support f]
  exact Submodule.sum_mem _ fun n _ ↦ hmon n ((mem_reesAlgebra_iff I _).mp f.property n)

/-- If `I` is finitely generated and `K` is a reduction of `I` on `R`, then `reesAlgebra I` is
integral over `reesAlgebra K` along `reesAlgebra.inclusionAlgHom hred.le`. -/
theorem isIntegral_inclusionAlgHom {K I : Ideal R} (hI : I.FG) (hred : K.IsReductionOn I R) :
    (reesAlgebra.inclusionAlgHom hred.le).toRingHom.IsIntegral := by
  let _ : Algebra (reesAlgebra K) (reesAlgebra I) :=
    (reesAlgebra.inclusionAlgHom hred.le).toRingHom.toAlgebra
  have : Module.Finite (reesAlgebra K) (reesAlgebra I) := hred.finite_inclusionAlgHom hI
  exact fun f ↦ Algebra.IsIntegral.isIntegral f

end Ideal.IsReductionOn

namespace reesAlgebra

/-- **Northcott–Rees module-finiteness equivalence.** For ideals `K ≤ I` of `R` with `I` finitely
generated, `reesAlgebra I` is module-finite over `reesAlgebra K` if and only if `K` is a reduction
of `I` on `R`. -/
theorem finite_inclusionAlgHom_iff_isReductionOn {K I : Ideal R} (hKI : K ≤ I) (hI : I.FG) :
    (inclusionAlgHom hKI).toRingHom.Finite ↔ K.IsReductionOn I R :=
  ⟨isReductionOn_of_finite hKI, fun hred ↦ hred.finite_inclusionAlgHom hI⟩

end reesAlgebra

private lemma aeval_lsmul_apply_one {S M : Type*} [CommRing S] [CommRing M] [Algebra S M]
    (f : S) (p : S[X]) :
    (Polynomial.aeval (LinearMap.lsmul S M f) p) (1 : M) = algebraMap S M (p.eval f) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, LinearMap.add_apply, ihp, ihq, eval_add, map_add]
  | monomial n s =>
    rw [aeval_monomial, eval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    have hpow (k : ℕ) : ((LinearMap.lsmul S M f ^ k) (1 : M)) = algebraMap S M (f ^ k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.lsmul_apply, Algebra.smul_def,
          ← map_mul, pow_succ']
    rw [hpow, Algebra.smul_def, map_mul, map_pow]

private lemma ringKrullDim_quotient_of_le_nilradical {A : Type*} [CommRing A] {L : Ideal A}
    (hL : L ≤ nilradical A) : ringKrullDim (A ⧸ L) = ringKrullDim A := by
  refine le_antisymm (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective) ?_
  rw [← TauCeti.ringKrullDim_quotient_nilradical A]
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hL)
    (Ideal.Quotient.factor_surjective hL)

namespace Ideal.IsReductionOn

/-- When `I` is finitely generated and `K` is a reduction of `I` on `R`, the fiber cone
`FiberCone I J` is finitely generated as a module over the range of
`(FiberCone.mapOfLe hred.le J).toRingHom`. -/
theorem moduleFinite_fiberCone_range {K I : Ideal R} (hI : I.FG) (hred : K.IsReductionOn I R)
    (J : Ideal R) :
    Module.Finite ↥(reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom.range
      (reesAlgebra.FiberCone I J) := by
  classical
  let _ : Algebra (reesAlgebra K) (reesAlgebra I) :=
    (reesAlgebra.inclusionAlgHom hred.le).toRingHom.toAlgebra
  have hSM : Module.Finite (reesAlgebra K) (reesAlgebra I) := hred.finite_inclusionAlgHom hI
  obtain ⟨G, hG⟩ := hSM.fg_top
  let πI := reesAlgebra.FiberCone.mk I J
  let πK := reesAlgebra.FiberCone.mk K J
  let φ := (reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom
  refine ⟨⟨G.image πI, top_unique fun y _ ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ := reesAlgebra.FiberCone.mk_surjective I J y
  have hm : m ∈ Submodule.span (reesAlgebra K) (G : Set (reesAlgebra I)) := by
    rw [hG]
    exact Submodule.mem_top
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hm
  rw [← hc, map_sum]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  have hsmul : πI (c g • g) =
      (⟨φ (πK (c g)), ⟨πK (c g), rfl⟩⟩ : ↥φ.range) • πI g := by
    rw [Algebra.smul_def, map_mul]
    change πI (reesAlgebra.inclusionAlgHom hred.le (c g)) * πI g =
      reesAlgebra.FiberCone.mapOfLe hred.le J (πK (c g)) * πI g
    rw [reesAlgebra.FiberCone.mapOfLe_mk]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem πI hg))

/-- When `I` is finitely generated and `K` is a reduction of `I` on `R`,
`(FiberCone.mapOfLe hred.le J).toRingHom` is a module-finite ring homomorphism. -/
theorem finite_fiberCone_mapOfLe {K I : Ideal R} (hI : I.FG) (hred : K.IsReductionOn I R)
    (J : Ideal R) : (reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom.Finite := by
  let φ := (reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom
  have hrange : Module.Finite ↥φ.range (reesAlgebra.FiberCone I J) :=
    hred.moduleFinite_fiberCone_range hI J
  let _ : Algebra (reesAlgebra.FiberCone K J) (reesAlgebra.FiberCone I J) := φ.toAlgebra
  obtain ⟨G, hG⟩ := hrange.fg_top
  refine ⟨⟨G, top_unique fun y _ ↦ ?_⟩⟩
  have hy : y ∈ Submodule.span ↥φ.range (G : Set (reesAlgebra.FiberCone I J)) := by
    rw [hG]
    exact Submodule.mem_top
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hy
  rw [← hc]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  obtain ⟨z, hz⟩ := (c g).property
  have hzg : (c g • g : reesAlgebra.FiberCone I J) = z • g :=
    congrArg (· * g) hz.symm
  rw [hzg]
  exact Submodule.smul_mem _ z (Submodule.subset_span (Finset.mem_coe.mpr hg))

/-- When `I` is finitely generated and `K` is a reduction of `I` on `R`, `FiberCone I J` is
integral over the range of `(FiberCone.mapOfLe hred.le J).toRingHom`. -/
theorem isIntegral_fiberCone_range {K I : Ideal R} (hI : I.FG) (hred : K.IsReductionOn I R)
    (J : Ideal R) :
    Algebra.IsIntegral ↥(reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom.range
      (reesAlgebra.FiberCone I J) := by
  have := hred.moduleFinite_fiberCone_range hI J
  infer_instance

/-- When `I` is finitely generated and `K` is a reduction of `I` on `R`,
`(FiberCone.mapOfLe hred.le J).toRingHom` is an integral ring homomorphism. -/
theorem isIntegral_fiberCone_mapOfLe {K I : Ideal R} (hI : I.FG) (hred : K.IsReductionOn I R)
    (J : Ideal R) : (reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom.IsIntegral := by
  let _ : Algebra (reesAlgebra.FiberCone K J) (reesAlgebra.FiberCone I J) :=
    (reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom.toAlgebra
  have : Module.Finite (reesAlgebra.FiberCone K J) (reesAlgebra.FiberCone I J) :=
    hred.finite_fiberCone_mapOfLe hI J
  exact fun y ↦ Algebra.IsIntegral.isIntegral y

/-- When `I` is finitely generated and `K` is a reduction of `I` on `R`, every element in the
kernel of `FiberCone.mapOfLe hred.le J` is nilpotent in `FiberCone K J`. -/
theorem ker_fiberCone_mapOfLe_le_nilradical {K I : Ideal R} (hI : I.FG)
    (hred : K.IsReductionOn I R) (J : Ideal R) :
    RingHom.ker (reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom ≤
      nilradical (reesAlgebra.FiberCone K J) := by
  intro x hx
  obtain ⟨f, rfl⟩ := reesAlgebra.FiberCone.mk_surjective K J x
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    reesAlgebra.FiberCone.mapOfLe_mk, reesAlgebra.FiberCone.mk_eq_zero_iff] at hx
  let ι := reesAlgebra.inclusionAlgHom hred.le
  let _ : Algebra (reesAlgebra K) (reesAlgebra I) := ι.toRingHom.toAlgebra
  have hSM : Module.Finite (reesAlgebra K) (reesAlgebra I) := hred.finite_inclusionAlgHom hI
  set A : Ideal (reesAlgebra K) := J.map (algebraMap R (reesAlgebra K))
  have hJM : J.map (algebraMap R (reesAlgebra I)) ≤
      A.map (algebraMap (reesAlgebra K) (reesAlgebra I)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap]
    have halg : algebraMap R (reesAlgebra I) r =
        algebraMap (reesAlgebra K) (reesAlgebra I) (algebraMap R (reesAlgebra K) r) :=
      (ι.commutes r).symm
    rw [halg]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hr)
  have hrange : LinearMap.range (LinearMap.lsmul (reesAlgebra K) (reesAlgebra I) f) ≤ A • ⊤ := by
    rintro _ ⟨m, rfl⟩
    rw [Ideal.smul_top_eq_map]
    change algebraMap (reesAlgebra K) (reesAlgebra I) f * m ∈ A.map (algebraMap _ _)
    exact Ideal.mul_mem_right m _ (hJM hx)
  cases subsingleton_or_nontrivial (reesAlgebra K) with
  | inl hsub =>
    exact mem_nilradical.mpr ⟨1, by rw [pow_one, hsub.elim f 0, map_zero]⟩
  | inr _ =>
    have hntI : Nontrivial (reesAlgebra I) :=
      ⟨⟨0, 1, fun h01 ↦ zero_ne_one
        (reesAlgebra.inclusionAlgHom_injective hred.le
          (by simpa only [map_zero, map_one] using h01))⟩⟩
    obtain ⟨p, hpmonic, -, hpcoeff, hpaeval⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
        (reesAlgebra K) (LinearMap.lsmul (reesAlgebra K) (reesAlgebra I) f) A hrange
    have hm_pos : p.natDegree ≠ 0 := by
      intro hm0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmonic hm0
      rw [hp1, map_one] at hpaeval
      exact one_ne_zero (LinearMap.congr_fun hpaeval (1 : reesAlgebra I))
    have heval_map : algebraMap (reesAlgebra K) (reesAlgebra I) (p.eval f) = 0 := by
      rw [← aeval_lsmul_apply_one f p, hpaeval, LinearMap.zero_apply]
    have heval : p.eval f = 0 :=
      reesAlgebra.inclusionAlgHom_injective hred.le (heval_map.trans (map_zero ι).symm)
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hpmonic.coeff_natDegree,
      one_mul] at heval
    have hfm : f ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * f ^ k :=
      eq_neg_of_add_eq_zero_right heval
    have hfm_mem : f ^ p.natDegree ∈ A := by
      rw [hfm]
      refine A.neg_mem (A.sum_mem fun k hk ↦ ?_)
      have hk_lt : k < p.natDegree := Finset.mem_range.mp hk
      have hck : p.coeff k ∈ A := Ideal.pow_le_self (by omega) (hpcoeff k)
      exact A.mul_mem_right (f ^ k) hck
    exact mem_nilradical.mpr ⟨p.natDegree, by
      rw [← map_pow, reesAlgebra.FiberCone.mk_eq_zero_iff]
      exact hfm_mem⟩

/-- **Fiber-cone Krull dimension invariance.** When `I` is finitely generated and `K` is a
reduction of `I` on `R`, `FiberCone K J` and `FiberCone I J` have equal Krull dimension for every
ideal `J : Ideal R`. -/
theorem ringKrullDim_fiberCone_eq {K I : Ideal R} (hI : I.FG) (hred : K.IsReductionOn I R)
    (J : Ideal R) :
    ringKrullDim (reesAlgebra.FiberCone K J) = ringKrullDim (reesAlgebra.FiberCone I J) := by
  let φ := (reesAlgebra.FiberCone.mapOfLe hred.le J).toRingHom
  have h1 : ringKrullDim (reesAlgebra.FiberCone K J) =
      ringKrullDim (reesAlgebra.FiberCone K J ⧸ RingHom.ker φ) :=
    (ringKrullDim_quotient_of_le_nilradical (hred.ker_fiberCone_mapOfLe_le_nilradical hI J)).symm
  have h2 : ringKrullDim (reesAlgebra.FiberCone K J ⧸ RingHom.ker φ) = ringKrullDim ↥φ.range :=
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange φ)
  have _ : Algebra.IsIntegral ↥φ.range (reesAlgebra.FiberCone I J) :=
    hred.isIntegral_fiberCone_range hI J
  have _ : FaithfulSMul ↥φ.range (reesAlgebra.FiberCone I J) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have h3 : ringKrullDim (reesAlgebra.FiberCone I J) = ringKrullDim ↥φ.range :=
    TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      (R := ↥φ.range) (S := reesAlgebra.FiberCone I J)
  exact (h1.trans h2).trans h3.symm

end Ideal.IsReductionOn

namespace Ideal

section LocalAnalyticSpread

variable [IsLocalRing R]

/-- **Analytic spread invariance under reductions.** Over a local ring `R`, if `I` is finitely
generated and `K` is a reduction of `I` on `R`, then `K.analyticSpread = I.analyticSpread`. -/
theorem IsReductionOn.analyticSpread_eq {K I : Ideal R} (hI : I.FG)
    (hred : K.IsReductionOn I R) : K.analyticSpread = I.analyticSpread := by
  rw [analyticSpread_def, analyticSpread_def]
  exact hred.ringKrullDim_fiberCone_eq hI (IsLocalRing.maximalIdeal R)

/-- Over a local ring `R`, every finitely generated nilpotent ideal `I` (`I ^ n = ⊥`) has analytic
spread `0`. -/
theorem analyticSpread_eq_zero_of_pow_eq_bot {I : Ideal R} (hI : I.FG) {n : ℕ}
    (hpow : I ^ n = ⊥) : I.analyticSpread = 0 := by
  rcases n with _ | m
  · exfalso
    rw [pow_zero, Ideal.one_eq_top] at hpow
    exact top_ne_bot hpow
  · have hred : (⊥ : Ideal R).IsReductionOn I R := by
      rw [Ideal.isReductionOn_ring_iff]
      exact ⟨bot_le, m, by rw [bot_mul, hpow]⟩
    rw [← hred.analyticSpread_eq hI, analyticSpread_bot]

end LocalAnalyticSpread

end Ideal

end NorthcottRees

/-! ### Explicit witnesses for non-injective special-fiber reduction maps and analytic spread -/

section FiberConeWitnesses

namespace Polynomial

/-- Over an integral domain `R`, the principal ideal `Ideal.span {Polynomial.X}` in `R[X]` is
prime. -/
instance instIsPrimeSpanX {R : Type*} [CommRing R] [IsDomain R] :
    (Ideal.span {Polynomial.X} : Ideal R[X]).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

end Polynomial

namespace Ideal

/-- The maximal ideal of the Artinian local ring `ZMod (2 ^ 3)` is `Ideal.span {2}`. -/
theorem maximalIdeal_zmod_two_cube :
    IsLocalRing.maximalIdeal (ZMod (2 ^ 3)) = Ideal.span {(2 : ZMod (2 ^ 3))} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv,
    Ideal.mem_span_singleton, dvd_def]
  revert x
  decide

/-- In `ZMod (2 ^ 3)`, `Ideal.span {4}` is strictly contained in `Ideal.span {2}`. -/
theorem span_four_lt_span_two_zmod_two_cube :
    Ideal.span {(4 : ZMod (2 ^ 3))} < Ideal.span {(2 : ZMod (2 ^ 3))} :=
  span_four_lt_span_two_zmod_eight

/-- In `ZMod (2 ^ 3)`, `Ideal.span {4}` is a reduction of `Ideal.span {2}`. -/
theorem isReductionOn_span_four_span_two_zmod_two_cube :
    (Ideal.span {(4 : ZMod (2 ^ 3))}).IsReductionOn (Ideal.span {(2 : ZMod (2 ^ 3))})
      (ZMod (2 ^ 3)) :=
  isReductionOn_span_four_span_two_zmod_eight

/-- The residue class of `4 X` in the special fiber ring of `K = Ideal.span {4}` over
`ZMod (2 ^ 3)`, providing an explicit nonzero nilpotent element in the kernel of the special-fiber
homomorphism to `I = Ideal.span {2}`. -/
noncomputable def zmodTwoCubeSpecialFiberNilpotent :
    (Ideal.span {(4 : ZMod (2 ^ 3))}).SpecialFiberRing :=
  reesAlgebra.FiberCone.mk _ _ (reesAlgebra.monomialDegreeOne
    (Ideal.mem_span_singleton_self (4 : ZMod (2 ^ 3))))

/-- Unfolding equation for `Ideal.zmodTwoCubeSpecialFiberNilpotent`. -/
theorem zmodTwoCubeSpecialFiberNilpotent_def :
    zmodTwoCubeSpecialFiberNilpotent =
      reesAlgebra.FiberCone.mk _ _ (reesAlgebra.monomialDegreeOne
        (Ideal.mem_span_singleton_self (4 : ZMod (2 ^ 3)))) := (rfl)

/-- In `(Ideal.span {4}).SpecialFiberRing` over `ZMod (2 ^ 3)`, the class of `4 X` is nonzero. -/
theorem zmodTwoCubeSpecialFiberNilpotent_ne_zero :
    zmodTwoCubeSpecialFiberNilpotent ≠ 0 := by
  rw [zmodTwoCubeSpecialFiberNilpotent_def, ne_eq, reesAlgebra.FiberCone.mk_eq_zero_iff,
    reesAlgebra.monomialDegreeOne_mem_map_algebraMap_iff, maximalIdeal_zmod_two_cube,
    Ideal.span_singleton_mul_span_singleton]
  have h24 : (2 : ZMod (2 ^ 3)) * 4 = 0 := by decide
  rw [h24, Ideal.span_singleton_zero, Ideal.mem_bot]
  decide

/-- Under `FiberCone.mapOfLe` from `K = (4)` to `I = (2)` at `maximalIdeal (ZMod (2 ^ 3))`, the
nonzero class `zmodTwoCubeSpecialFiberNilpotent` maps to `0`. -/
theorem mapOfLe_zmodTwoCubeSpecialFiberNilpotent :
    reesAlgebra.FiberCone.mapOfLe span_four_lt_span_two_zmod_two_cube.le
      (IsLocalRing.maximalIdeal (ZMod (2 ^ 3))) zmodTwoCubeSpecialFiberNilpotent = 0 := by
  rw [zmodTwoCubeSpecialFiberNilpotent_def, reesAlgebra.FiberCone.mapOfLe_mk]
  have hinc : reesAlgebra.inclusionAlgHom span_four_lt_span_two_zmod_two_cube.le
      (reesAlgebra.monomialDegreeOne (Ideal.mem_span_singleton_self (4 : ZMod (2 ^ 3)))) =
      reesAlgebra.monomialDegreeOne
        (span_four_lt_span_two_zmod_two_cube.le
          (Ideal.mem_span_singleton_self (4 : ZMod (2 ^ 3)))) := by
    ext1
    rw [reesAlgebra.coe_inclusionAlgHom, reesAlgebra.coe_monomialDegreeOne,
      reesAlgebra.coe_monomialDegreeOne]
  rw [hinc, reesAlgebra.FiberCone.mk_eq_zero_iff,
    reesAlgebra.monomialDegreeOne_mem_map_algebraMap_iff, maximalIdeal_zmod_two_cube,
    Ideal.span_singleton_mul_span_singleton]
  have h22 : (2 : ZMod (2 ^ 3)) * 2 = 4 := by decide
  rw [h22]
  exact Ideal.mem_span_singleton_self 4

/-- In `(Ideal.span {4}).SpecialFiberRing` over `ZMod (2 ^ 3)`,
`zmodTwoCubeSpecialFiberNilpotent ^ 2 = 0`. -/
theorem zmodTwoCubeSpecialFiberNilpotent_sq :
    zmodTwoCubeSpecialFiberNilpotent ^ 2 = 0 := by
  rw [zmodTwoCubeSpecialFiberNilpotent_def, ← map_pow]
  have hsq : (reesAlgebra.monomialDegreeOne
      (Ideal.mem_span_singleton_self (4 : ZMod (2 ^ 3)))) ^ 2 = 0 := by
    ext1
    rw [Subalgebra.coe_pow, sq, reesAlgebra.coe_monomialDegreeOne, monomial_mul_monomial]
    have h44 : (4 : ZMod (2 ^ 3)) * 4 = 0 := by decide
    rw [h44, monomial_zero_right, ZeroMemClass.coe_zero]
  rw [hsq, map_zero]

/-- In `ZMod (2 ^ 3)`, although `K = Ideal.span {4}` is a proper reduction of `I = Ideal.span {2}`,
the induced special-fiber homomorphism `FiberCone.mapOfLe` is not injective. -/
theorem not_injective_mapOfLe_specialFiberRing_zmod_two_cube :
    ¬ Function.Injective (reesAlgebra.FiberCone.mapOfLe span_four_lt_span_two_zmod_two_cube.le
      (IsLocalRing.maximalIdeal (ZMod (2 ^ 3)))) := fun hinj ↦
  zmodTwoCubeSpecialFiberNilpotent_ne_zero
    (hinj (mapOfLe_zmodTwoCubeSpecialFiberNilpotent.trans (map_zero _).symm))

/-- In `ZMod (2 ^ 3)`, the ideal `Ideal.span {2}` has analytic spread `0`. -/
theorem analyticSpread_span_two_zmod_two_cube :
    (Ideal.span {(2 : ZMod (2 ^ 3))}).analyticSpread = 0 := by
  refine analyticSpread_eq_zero_of_pow_eq_bot (Submodule.fg_span_singleton _) (n := 3) ?_
  rw [Ideal.span_singleton_pow]
  have h23 : (2 : ZMod (2 ^ 3)) ^ 3 = 0 := by decide
  rw [h23, Ideal.span_singleton_zero]

/-- In `ZMod (2 ^ 3)`, the proper reduction `Ideal.span {4}` of `Ideal.span {2}` has analytic
spread `0`. -/
theorem analyticSpread_span_four_zmod_two_cube :
    (Ideal.span {(4 : ZMod (2 ^ 3))}).analyticSpread = 0 := by
  rw [isReductionOn_span_four_span_two_zmod_two_cube.analyticSpread_eq
    (Submodule.fg_span_singleton _), analyticSpread_span_two_zmod_two_cube]

section DVRLocalizationWitness

/-- In `Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])`, the image of `X` belongs to
the maximal ideal. -/
theorem algebraMap_X_mem_maximalIdeal_localization_span_X (K : Type*) [Field K] :
    algebraMap K[X] (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))
      Polynomial.X ∈
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) := by
  have hmax : (Ideal.span {Polynomial.X} : Ideal K[X]).map
      (algebraMap K[X] (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))) =
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) :=
    Localization.AtPrime.map_eq_maximalIdeal
  rw [← hmax]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self Polynomial.X)

private lemma exists_const_add_mem_maximalIdeal_localization_span_X (K : Type*) [Field K]
    (z : Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) :
    ∃ c : K, z - algebraMap K[X]
      (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) (C c) ∈
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) := by
  let P : Ideal K[X] := Ideal.span {Polynomial.X}
  let R := Localization.AtPrime P
  change ∃ c : K, z - algebraMap K[X] R (C c) ∈ IsLocalRing.maximalIdeal R
  have hmax : P.map (algebraMap K[X] R) = IsLocalRing.maximalIdeal R :=
    Localization.AtPrime.map_eq_maximalIdeal
  obtain ⟨⟨p, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
  have hs0 : s.val.coeff 0 ≠ 0 := fun h0 ↦
    s.property (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0))
  let c : K := p.coeff 0 * (s.val.coeff 0)⁻¹
  refine ⟨c, ?_⟩
  have hdiffP : p - C c * s.val ∈ P := by
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, coeff_sub, coeff_C_mul,
      mul_assoc, inv_mul_cancel₀ hs0, mul_one, sub_self]
  have hmul_mem : (z - algebraMap K[X] R (C c)) * algebraMap K[X] R s.val ∈
      IsLocalRing.maximalIdeal R := by
    rw [sub_mul, hzs, ← map_mul, ← map_sub, ← hmax]
    exact Ideal.mem_map_of_mem _ hdiffP
  obtain ⟨u, hu⟩ := IsLocalization.map_units R s
  have hmem' := (IsLocalRing.maximalIdeal R).mul_mem_right (↑u⁻¹ : R) hmul_mem
  rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at hmem'

private noncomputable def polyToSpecialFiberLocalizationSpanX (K : Type*) [Field K] :
    K[X] →+* (IsLocalRing.maximalIdeal
      (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))).SpecialFiberRing :=
  let R := Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])
  let 𝔪 := IsLocalRing.maximalIdeal R
  Polynomial.eval₂RingHom
    ((algebraMap R 𝔪.SpecialFiberRing).comp ((algebraMap K[X] R).comp Polynomial.C))
    (reesAlgebra.FiberCone.mk 𝔪 𝔪
      (reesAlgebra.monomialDegreeOne (algebraMap_X_mem_maximalIdeal_localization_span_X K)))

private lemma bijective_polyToSpecialFiberLocalizationSpanX (K : Type*) [Field K] :
    Function.Bijective (polyToSpecialFiberLocalizationSpanX K) := by
  let P : Ideal K[X] := Ideal.span {Polynomial.X}
  let R := Localization.AtPrime P
  let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
  let π : R := algebraMap K[X] R Polynomial.X
  let qmk : reesAlgebra 𝔪 →ₐ[R] 𝔪.SpecialFiberRing := reesAlgebra.FiberCone.mk 𝔪 𝔪
  let Φ : K[X] →+* 𝔪.SpecialFiberRing := polyToSpecialFiberLocalizationSpanX K
  have hmax : P.map (algebraMap K[X] R) = 𝔪 := Localization.AtPrime.map_eq_maximalIdeal
  have h𝔪 : 𝔪 = Ideal.span {π} := by
    rw [← hmax, Ideal.map_span, Set.image_singleton]
  have hπ : π ∈ 𝔪 := algebraMap_X_mem_maximalIdeal_localization_span_X K
  have hΦ_mon (n : ℕ) (c : K) :
      Φ (monomial n c) = qmk ⟨monomial n (algebraMap K[X] R (C c) * π ^ n),
        reesAlgebra.monomial_mem.mpr
          ((𝔪 ^ n).mul_mem_left (algebraMap K[X] R (C c)) (Ideal.pow_mem_pow hπ n))⟩ := by
    change Polynomial.eval₂RingHom _ _ (monomial n c) = _
    rw [Polynomial.coe_eval₂RingHom, eval₂_monomial]
    have hiK : ((algebraMap R 𝔪.SpecialFiberRing).comp
        ((algebraMap K[X] R).comp Polynomial.C)) c =
        qmk (algebraMap R (reesAlgebra 𝔪) (algebraMap K[X] R (C c))) := by
      change algebraMap R 𝔪.SpecialFiberRing (algebraMap K[X] R (C c)) = _
      exact (qmk.commutes _).symm
    have htn : (qmk (reesAlgebra.monomialDegreeOne hπ)) ^ n =
        qmk ((reesAlgebra.monomialDegreeOne hπ) ^ n) :=
      (map_pow qmk _ n).symm
    rw [hiK, htn, ← map_mul]
    congr 1
    ext1
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq,
      Subalgebra.coe_pow, reesAlgebra.coe_monomialDegreeOne, monomial_pow, one_mul,
      C_mul_monomial]
  refine ⟨?_, ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    rw [RingHom.mem_ker] at hg
    let monElem (n : ℕ) : reesAlgebra 𝔪 :=
      ⟨monomial n (algebraMap K[X] R (C (g.coeff n)) * π ^ n),
        reesAlgebra.monomial_mem.mpr
          ((𝔪 ^ n).mul_mem_left _ (Ideal.pow_mem_pow hπ n))⟩
    have hg_sum : Φ g = qmk (∑ n ∈ g.support, monElem n) := by
      conv_lhs => rw [g.as_sum_support]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ hΦ_mon n (g.coeff n)
    rw [hg_sum, reesAlgebra.FiberCone.mk_eq_zero_iff, reesAlgebra.mem_map_algebraMap_iff] at hg
    have : IsDomain R := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    have hπ0 : π ≠ 0 := fun h0 ↦
      Polynomial.X_ne_zero (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
        (h0.trans (map_zero _).symm))
    ext n
    rw [coeff_zero]
    by_contra hcn
    have hgn := hg n
    rw [AddSubmonoidClass.coe_finsetSum, finsetSum_coeff, Finset.sum_eq_single n
      (fun m _ hmn ↦ coeff_monomial_of_ne _ hmn.symm)
      (fun hnot ↦ absurd (mem_support_iff.mpr hcn) hnot),
      coeff_monomial_same, h𝔪, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton'] at hgn
    obtain ⟨w, hw⟩ := hgn
    have hcancel : w * π = algebraMap K[X] R (C (g.coeff n)) :=
      mul_right_cancel₀ (pow_ne_zero n hπ0) (by linear_combination hw)
    have hmem_𝔪 : algebraMap K[X] R (C (g.coeff n)) ∈ 𝔪 := by
      rw [← hcancel, h𝔪, Ideal.mem_span_singleton']
      exact ⟨w, rfl⟩
    have hunit : IsUnit (algebraMap K[X] R (C (g.coeff n))) :=
      ((IsUnit.mk0 (g.coeff n) hcn).map Polynomial.C).map (algebraMap K[X] R)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem 𝔪 hmem_𝔪 hunit)
  · intro y
    obtain ⟨f, rfl⟩ := reesAlgebra.FiberCone.mk_surjective 𝔪 𝔪 y
    change qmk f ∈ Set.range Φ
    rw [reesAlgebra.as_sum_support f, map_sum]
    suffices ∀ (n : ℕ) (a : R) (ha : a ∈ 𝔪 ^ n),
        qmk ⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩ ∈ Set.range Φ by
      classical
      choose g hg using fun n : ℕ ↦
        this n ((f : R[X]).coeff n) ((mem_reesAlgebra_iff 𝔪 _).mp f.property n)
      refine ⟨∑ n ∈ (f : R[X]).support, g n, ?_⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ hg n
    intro n a ha
    have ha_span : a ∈ Ideal.span {π ^ n} := by
      rwa [h𝔪, Ideal.span_singleton_pow] at ha
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp ha_span
    obtain ⟨c, hm⟩ := exists_const_add_mem_maximalIdeal_localization_span_X K z
    let m : R := z - algebraMap K[X] R (C c)
    have hm' : m ∈ 𝔪 := hm
    have hz : z = algebraMap K[X] R (C c) + m := (add_sub_cancel _ _).symm
    have hsplit : (⟨monomial n (z * π ^ n), reesAlgebra.monomial_mem.mpr ha⟩ :
        reesAlgebra 𝔪) =
        ⟨monomial n (algebraMap K[X] R (C c) * π ^ n),
          reesAlgebra.monomial_mem.mpr ((𝔪 ^ n).mul_mem_left _ (Ideal.pow_mem_pow hπ n))⟩ +
        ⟨monomial n (m * π ^ n),
          reesAlgebra.monomial_mem.mpr ((𝔪 ^ n).mul_mem_left _ (Ideal.pow_mem_pow hπ n))⟩ :=
      Subtype.ext (by
        rw [Subalgebra.coe_add]
        change monomial n (z * π ^ n) =
          monomial n (algebraMap K[X] R (C c) * π ^ n) + monomial n (m * π ^ n)
        rw [hz, add_mul]
        exact map_add (monomial n) _ _)
    have hzero : qmk ⟨monomial n (m * π ^ n),
        reesAlgebra.monomial_mem.mpr ((𝔪 ^ n).mul_mem_left _ (Ideal.pow_mem_pow hπ n))⟩ =
        0 := by
      rw [reesAlgebra.FiberCone.mk_eq_zero_iff, reesAlgebra.monomial_mem_map_algebraMap_iff]
      exact Ideal.mul_mem_mul hm' (Ideal.pow_mem_pow hπ n)
    refine ⟨monomial n c, ?_⟩
    rw [hsplit, map_add, hzero, add_zero, hΦ_mon]

/-- Over any field `K`, the special fiber ring of the maximal ideal of the discrete valuation ring
`Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])` is canonically ring-isomorphic to
`K[X]`. -/
noncomputable def specialFiberRingMaximalLocalizationSpanXRingEquiv (K : Type*) [Field K] :
    (IsLocalRing.maximalIdeal
      (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))).SpecialFiberRing ≃+*
      K[X] :=
  (RingEquiv.ofBijective (polyToSpecialFiberLocalizationSpanX K)
    (bijective_polyToSpecialFiberLocalizationSpanX K)).symm

/-- The inverse of `specialFiberRingMaximalLocalizationSpanXRingEquiv K` sends `Polynomial.X` to
the degree-`1` generator `X` in the special fiber ring. -/
@[simp, grind =]
theorem specialFiberRingMaximalLocalizationSpanXRingEquiv_symm_X (K : Type*) [Field K] :
    (specialFiberRingMaximalLocalizationSpanXRingEquiv K).symm Polynomial.X =
      reesAlgebra.FiberCone.mk _ _
        (reesAlgebra.monomialDegreeOne (algebraMap_X_mem_maximalIdeal_localization_span_X K)) := by
  change polyToSpecialFiberLocalizationSpanX K Polynomial.X = _
  simp only [polyToSpecialFiberLocalizationSpanX, Polynomial.coe_eval₂RingHom, eval₂_X]

/-- The inverse of `specialFiberRingMaximalLocalizationSpanXRingEquiv K` sends a constant polynomial
`Polynomial.C c` to its canonical image in the special fiber ring. -/
@[simp, grind =]
theorem specialFiberRingMaximalLocalizationSpanXRingEquiv_symm_C (K : Type*) [Field K] (c : K) :
    (specialFiberRingMaximalLocalizationSpanXRingEquiv K).symm (Polynomial.C c) =
      algebraMap (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))
        (IsLocalRing.maximalIdeal
          (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))).SpecialFiberRing
        (algebraMap K[X] (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))
          (Polynomial.C c)) := by
  change polyToSpecialFiberLocalizationSpanX K (Polynomial.C c) = _
  simp only [polyToSpecialFiberLocalizationSpanX, Polynomial.coe_eval₂RingHom, eval₂_C,
    RingHom.comp_apply]

/-- `specialFiberRingMaximalLocalizationSpanXRingEquiv K` sends the degree-`1` class of `X` in the
special fiber ring to `Polynomial.X`. -/
@[simp]
theorem specialFiberRingMaximalLocalizationSpanXRingEquiv_mk_monomialDegreeOne
    (K : Type*) [Field K]
    (hX : algebraMap K[X] (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))
        Polynomial.X ∈
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))) :
    specialFiberRingMaximalLocalizationSpanXRingEquiv K
      (reesAlgebra.FiberCone.mk _ _ (reesAlgebra.monomialDegreeOne hX)) = Polynomial.X := by
  have heq : reesAlgebra.FiberCone.mk _ _ (reesAlgebra.monomialDegreeOne hX) =
      (specialFiberRingMaximalLocalizationSpanXRingEquiv K).symm Polynomial.X := by
    rw [specialFiberRingMaximalLocalizationSpanXRingEquiv_symm_X]
  rw [heq, RingEquiv.apply_symm_apply]

/-- Over any field `K`, the maximal ideal of the discrete valuation ring
`Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])` has analytic spread `1`. -/
theorem analyticSpread_maximalIdeal_localization_span_X (K : Type*) [Field K] :
    (IsLocalRing.maximalIdeal
      (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))).analyticSpread = 1 := by
  rw [analyticSpread_def,
    ringKrullDim_eq_of_ringEquiv (specialFiberRingMaximalLocalizationSpanXRingEquiv K),
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- Concrete witness over `ℚ`: in the discrete valuation ring
`Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal ℚ[X])`, the maximal ideal has analytic
spread `1`. -/
theorem analyticSpread_maximalIdeal_localization_span_X_rat :
    (IsLocalRing.maximalIdeal
      (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal ℚ[X]))).analyticSpread = 1 :=
  analyticSpread_maximalIdeal_localization_span_X ℚ

end DVRLocalizationWitness

end Ideal

end FiberConeWitnesses
