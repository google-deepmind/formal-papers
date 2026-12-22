module

public import PaperLib.RingTheory.KrullSchmidt.PowerCancellation

import PaperLib.LinearAlgebra.Projective.StablyFree
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Localization.TensorProduct

/-!
# Bass Stable Range Two and Higher-Rank Stably Free Modules

This module develops **Bass stable range two** (`Ring.HasStableRangeTwo`) for semirings and rings,
proves **Bass's stable range two theorem** for arbitrary (not necessarily commutative) rings
finitely generated as `ℤ`-modules, establishes freeness of higher-rank stably free modules
(`2 ≤ r`) over rings of stable range two alongside freeness of rank-zero and rank-one stably free
modules over commutative rings, and deduces the **Bass–Jacobinski higher-rank stably free theorem**
and **commutative / cyclic group-ring stably free theorem** over `MonoidAlgebra ℤ G`.

## Main declarations

- `Ring.HasStableRangeTwo`, `Ring.hasStableRangeTwo_iff`,
  `Ring.HasStableRangeOne.instHasStableRangeTwo`, `Ring.instHasStableRangeTwoSubsingleton`,
  `Ring.HasStableRangeTwo.of_ringEquiv`, `Ring.hasStableRangeTwo_congr`,
  `Ring.hasStableRangeTwo_prod_iff`, `Ring.instHasStableRangeTwoProd`,
  `Ring.hasStableRangeTwo_pi_iff`, `Ring.instHasStableRangeTwoPi`,
  `Ring.HasStableRangeTwo.of_surjective`, `Ring.hasStableRangeTwo_quotient_jacobson_iff`,
  `Ring.HasStableRangeTwo.exists_unimodular_pair_of_fin_sum`.
- `Ring.hasStableRangeOne_of_isArtinianRing`, `Ring.hasStableRangeOne_of_finite`,
  `Ring.HasStableRangeTwo.of_module_finite_int`, `Ring.instHasStableRangeTwoInt`,
  `Ring.hasStableRangeTwo_int`, `Ring.instHasStableRangeTwoMonoidAlgebraInt`,
  `Ring.hasStableRangeTwo_monoidAlgebra_int`,
  `Ring.hasStableRangeTwo_monoidAlgebra_int_perm_fin_three`,
  `Ring.exists_mul_ne_mul_monoidAlgebra_int_perm_fin_three`,
  `Ring.not_hasStableRangeOne_monoidAlgebra_int_perm_fin_three`.
- `Module.nonempty_ker_linearEquiv_fin_of_hasStableRangeTwo`,
  `Module.nonempty_linearEquiv_fin_of_prod_fin_equiv_of_hasStableRangeTwo`,
  `Module.free_of_prod_fin_equiv_of_hasStableRangeTwo`,
  `Module.subsingleton_of_prod_fin_equiv_self`,
  `Module.nonempty_linearEquiv_self_of_prod_fin_equiv_succ`,
  `Module.free_of_isStablyFree_of_commRing_of_hasStableRangeTwo`.
- `Module.finite_int_of_finite_monoidAlgebra_int`,
  `Module.free_int_of_finite_of_isStablyFree_monoidAlgebra_int`,
  `Module.exists_prod_fin_equiv_of_isStablyFree_monoidAlgebra_int`,
  `Module.free_of_isStablyFree_monoidAlgebra_int_of_card_lt_finrank`,
  `Module.free_of_isStablyFree_monoidAlgebra_int_of_commGroup`,
  `Module.free_of_isStablyFree_monoidAlgebra_int_of_isCyclic`.

## References

* Wajid Mannan, *Periodic cohomology*, arXiv:2401.03355 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

open scoped TensorProduct

namespace Ring

/-! ### Bass stable range two and permanence properties -/

section Semiring

/-- A semiring `R` has **Bass stable range two** if every left unimodular triple `(a₁, a₂, a₃)`
(`x₁ * a₁ + x₂ * a₂ + x₃ * a₃ = 1`) can be shortened by adding left multiples of `a₃` to `a₁` and
`a₂` so that `(a₁ + t₁ * a₃, a₂ + t₂ * a₃)` is left unimodular. -/
class HasStableRangeTwo (R : Type u) [Semiring R] : Prop where
  /-- Every relation `x₁ * a₁ + x₂ * a₂ + x₃ * a₃ = 1` admits `t₁, t₂, y₁, y₂ : R` such that
  `y₁ * (a₁ + t₁ * a₃) + y₂ * (a₂ + t₂ * a₃) = 1`. -/
  exists_unimodular_pair :
    ∀ ⦃a₁ a₂ a₃ x₁ x₂ x₃ : R⦄, x₁ * a₁ + x₂ * a₂ + x₃ * a₃ = 1 →
      ∃ t₁ t₂ y₁ y₂ : R, y₁ * (a₁ + t₁ * a₃) + y₂ * (a₂ + t₂ * a₃) = 1

/-- Unfolding characterization of `Ring.HasStableRangeTwo`. -/
theorem hasStableRangeTwo_iff {R : Type u} [Semiring R] :
    HasStableRangeTwo R ↔
      ∀ ⦃a₁ a₂ a₃ x₁ x₂ x₃ : R⦄, x₁ * a₁ + x₂ * a₂ + x₃ * a₃ = 1 →
        ∃ t₁ t₂ y₁ y₂ : R, y₁ * (a₁ + t₁ * a₃) + y₂ * (a₂ + t₂ * a₃) = 1 :=
  ⟨fun h ↦ h.exists_unimodular_pair, fun h ↦ ⟨h⟩⟩

/-- Every semiring with Bass stable range one has Bass stable range two. -/
instance HasStableRangeOne.instHasStableRangeTwo {R : Type u} [Semiring R]
    [HasStableRangeOne R] : HasStableRangeTwo R where
  exists_unimodular_pair {a₁ a₂ a₃ x₁ x₂ x₃} h := by
    have h' : x₁ * a₁ + (x₂ * a₂ + x₃ * a₃) = 1 := by rwa [← add_assoc]
    obtain ⟨y, ⟨u, hu⟩⟩ := HasStableRangeOne.exists_isUnit_add_mul h'
    refine ⟨y * x₃, 0, ↑u⁻¹, ↑u⁻¹ * y * x₂, ?_⟩
    have hinv : (↑u⁻¹ : R) * (a₁ + y * (x₂ * a₂ + x₃ * a₃)) = 1 := by
      rw [← hu, Units.inv_mul]
    calc (↑u⁻¹ : R) * (a₁ + (y * x₃) * a₃) + (↑u⁻¹ * y * x₂) * (a₂ + 0 * a₃)
        = (↑u⁻¹ : R) * a₁ + ↑u⁻¹ * (y * (x₃ * a₃)) + ↑u⁻¹ * (y * (x₂ * a₂)) := by
            simp only [zero_mul, add_zero, mul_add, mul_assoc]
      _ = (↑u⁻¹ : R) * (a₁ + y * (x₂ * a₂ + x₃ * a₃)) := by
            rw [mul_add, mul_add, mul_add, add_assoc, add_comm (↑u⁻¹ * (y * (x₃ * a₃)))]
      _ = 1 := hinv

/-- Every trivial (subsingleton) semiring has Bass stable range two. -/
instance instHasStableRangeTwoSubsingleton {R : Type u} [Semiring R] [Subsingleton R] :
    HasStableRangeTwo R where
  exists_unimodular_pair _ _ _ _ _ _ _ := ⟨0, 0, 0, 0, Subsingleton.elim _ _⟩

namespace HasStableRangeTwo

/-- Bass stable range two transfers along a semiring isomorphism. -/
theorem of_ringEquiv {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    [HasStableRangeTwo R] (e : R ≃+* S) : HasStableRangeTwo S where
  exists_unimodular_pair {a₁ a₂ a₃ x₁ x₂ x₃} h := by
    have h' : e.symm x₁ * e.symm a₁ + e.symm x₂ * e.symm a₂ + e.symm x₃ * e.symm a₃ = 1 := by
      simpa only [map_add, map_mul, map_one] using congrArg e.symm h
    obtain ⟨t₁, t₂, y₁, y₂, ht⟩ := HasStableRangeTwo.exists_unimodular_pair h'
    refine ⟨e t₁, e t₂, e y₁, e y₂, ?_⟩
    simpa only [map_add, map_mul, map_one, RingEquiv.apply_symm_apply] using congrArg e ht

/-- Finite-sum unimodular reduction under Bass stable range two: any relation
`∑ i : Fin (k + 3), b i * a i = 1` over a semiring `R` with `HasStableRangeTwo R` can be shortened
to a unimodular pair by adding left combinations of the tail elements `a j.succ.succ` to `a 0` and
`a 1`. -/
theorem exists_unimodular_pair_of_fin_sum {R : Type u} [Semiring R] [HasStableRangeTwo R]
    {k : ℕ} {a b : Fin (k + 3) → R} (h : ∑ i : Fin (k + 3), b i * a i = 1) :
    ∃ t₀ t₁ : Fin (k + 1) → R, ∃ y₀ y₁ : R,
      y₀ * (a 0 + ∑ j : Fin (k + 1), t₀ j * a j.succ.succ) +
        y₁ * (a 1 + ∑ j : Fin (k + 1), t₁ j * a j.succ.succ) = 1 := by
  have h₃ : b 0 * a 0 + b 1 * a 1 + 1 * (∑ j : Fin (k + 1), b j.succ.succ * a j.succ.succ) = 1 := by
    rw [one_mul, add_assoc]
    simpa only [Fin.sum_univ_succ, Fin.succ_zero_eq_one] using h
  obtain ⟨s₀, s₁, y₀, y₁, hs⟩ := HasStableRangeTwo.exists_unimodular_pair h₃
  refine ⟨fun j ↦ s₀ * b j.succ.succ, fun j ↦ s₁ * b j.succ.succ, y₀, y₁, ?_⟩
  simpa only [Finset.mul_sum, mul_assoc] using hs

end HasStableRangeTwo

/-- Semiring-isomorphic semirings simultaneously satisfy or fail Bass stable range two. -/
theorem hasStableRangeTwo_congr {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (e : R ≃+* S) : HasStableRangeTwo R ↔ HasStableRangeTwo S :=
  ⟨fun _ ↦ HasStableRangeTwo.of_ringEquiv e, fun _ ↦ HasStableRangeTwo.of_ringEquiv e.symm⟩

/-- A binary product of semirings has Bass stable range two if and only if both factors do. -/
theorem hasStableRangeTwo_prod_iff {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂] :
    HasStableRangeTwo (R₁ × R₂) ↔ HasStableRangeTwo R₁ ∧ HasStableRangeTwo R₂ := by
  refine ⟨fun h ↦ ⟨⟨fun {a₁ a₂ a₃ x₁ x₂ x₃} hab ↦ ?_⟩, ⟨fun {a₁ a₂ a₃ x₁ x₂ x₃} hab ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun {a₁ a₂ a₃ x₁ x₂ x₃} hab ↦ ?_⟩⟩
  · have hp : (x₁, (1 : R₂)) * (a₁, 1) + (x₂, 0) * (a₂, 0) + (x₃, 0) * (a₃, 0) = 1 :=
      Prod.ext hab (by simp)
    obtain ⟨t₁, t₂, y₁, y₂, ht⟩ := h.exists_unimodular_pair hp
    exact ⟨t₁.1, t₂.1, y₁.1, y₂.1, congrArg Prod.fst ht⟩
  · have hp : ((1 : R₁), x₁) * (1, a₁) + (0, x₂) * (0, a₂) + (0, x₃) * (0, a₃) = 1 :=
      Prod.ext (by simp) hab
    obtain ⟨t₁, t₂, y₁, y₂, ht⟩ := h.exists_unimodular_pair hp
    exact ⟨t₁.2, t₂.2, y₁.2, y₂.2, congrArg Prod.snd ht⟩
  · obtain ⟨t₁₁, t₁₂, y₁₁, y₁₂, ht₁⟩ := h₁.exists_unimodular_pair (congrArg Prod.fst hab)
    obtain ⟨t₂₁, t₂₂, y₂₁, y₂₂, ht₂⟩ := h₂.exists_unimodular_pair (congrArg Prod.snd hab)
    exact ⟨(t₁₁, t₂₁), (t₁₂, t₂₂), (y₁₁, y₂₁), (y₁₂, y₂₂), Prod.ext ht₁ ht₂⟩

/-- A binary product of semirings with Bass stable range two has Bass stable range two. -/
instance instHasStableRangeTwoProd {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂]
    [HasStableRangeTwo R₁] [HasStableRangeTwo R₂] : HasStableRangeTwo (R₁ × R₂) :=
  hasStableRangeTwo_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- An arbitrary indexed product of semirings has Bass stable range two if and only if every
factor does. -/
theorem hasStableRangeTwo_pi_iff {ι : Type u} {R : ι → Type v} [∀ i, Semiring (R i)] :
    HasStableRangeTwo (∀ i, R i) ↔ ∀ i, HasStableRangeTwo (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a₁ a₂ a₃ x₁ x₂ x₃} hab ↦ ?_⟩,
    fun h ↦ ⟨fun {a₁ a₂ a₃ x₁ x₂ x₃} hab ↦ ?_⟩⟩
  · let a₁' : ∀ j, R j := Function.update 1 i a₁; let a₂' : ∀ j, R j := Function.update 0 i a₂
    let a₃' : ∀ j, R j := Function.update 0 i a₃; let x₁' : ∀ j, R j := Function.update 1 i x₁
    let x₂' : ∀ j, R j := Function.update 0 i x₂; let x₃' : ∀ j, R j := Function.update 0 i x₃
    have hp : x₁' * a₁' + x₂' * a₂' + x₃' * a₃' = 1 := by
      ext j; obtain rfl | hij := eq_or_ne j i <;> simp [a₁', a₂', a₃', x₁', x₂', x₃', *]
    obtain ⟨t₁, t₂, y₁, y₂, ht⟩ := h.exists_unimodular_pair hp
    exact ⟨t₁ i, t₂ i, y₁ i, y₂ i, by simpa [a₁', a₂', a₃'] using congrFun ht i⟩
  · choose t₁ t₂ y₁ y₂ ht using fun i ↦ (h i).exists_unimodular_pair (congrFun hab i)
    exact ⟨t₁, t₂, y₁, y₂, funext ht⟩

/-- An indexed product of semirings with Bass stable range two has Bass stable range two. -/
instance instHasStableRangeTwoPi {ι : Type u} {R : ι → Type v} [∀ i, Semiring (R i)]
    [∀ i, HasStableRangeTwo (R i)] : HasStableRangeTwo (∀ i, R i) :=
  hasStableRangeTwo_pi_iff.mpr inferInstance

end Semiring

section RingPermanence

/-- Bass stable range two pushes forward along any surjective ring homomorphism. -/
theorem HasStableRangeTwo.of_surjective {R : Type u} {S : Type v} [Ring R] [Ring S]
    [HasStableRangeTwo R] (f : R →+* S) (hf : Function.Surjective f) : HasStableRangeTwo S where
  exists_unimodular_pair {a₁' a₂' a₃' x₁' x₂' x₃'} h' := by
    obtain ⟨a₁, rfl⟩ := hf a₁'; obtain ⟨a₂, rfl⟩ := hf a₂'; obtain ⟨a₃, rfl⟩ := hf a₃'
    obtain ⟨x₁, rfl⟩ := hf x₁'; obtain ⟨x₂, rfl⟩ := hf x₂'; obtain ⟨x₃, rfl⟩ := hf x₃'
    let z : R := 1 - (x₁ * a₁ + x₂ * a₂ + x₃ * a₃)
    have hfz : f z = 0 := by simp [z, h']
    have hz : x₁ * a₁ + x₂ * a₂ + 1 * (x₃ * a₃ + z) = 1 := by simp [z]; abel
    obtain ⟨s₁, s₂, y₁, y₂, hs⟩ := HasStableRangeTwo.exists_unimodular_pair hz
    refine ⟨f (s₁ * x₃), f (s₂ * x₃), f y₁, f y₂, ?_⟩
    simpa only [map_add, map_mul, map_one, hfz, add_zero, mul_assoc] using congrArg f hs

/-- A ring `R` has Bass stable range two if and only if its quotient `R ⧸ Ring.jacobson R` modulo
the Jacobson radical has Bass stable range two. -/
theorem hasStableRangeTwo_quotient_jacobson_iff {R : Type u} [Ring R] :
    HasStableRangeTwo (R ⧸ Ring.jacobson R) ↔ HasStableRangeTwo R := by
  let q : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
  refine ⟨fun h ↦ ⟨fun {a₁ a₂ a₃ x₁ x₂ x₃} hab ↦ ?_⟩,
    fun _ ↦ HasStableRangeTwo.of_surjective q Ideal.Quotient.mk_surjective⟩
  have hq : q x₁ * q a₁ + q x₂ * q a₂ + q x₃ * q a₃ = 1 := by
    simpa only [map_add, map_mul, map_one] using congrArg q hab
  obtain ⟨t₁', t₂', y₁', y₂', ht'⟩ := h.exists_unimodular_pair hq
  obtain ⟨t₁, rfl⟩ := Ideal.Quotient.mk_surjective t₁'
  obtain ⟨t₂, rfl⟩ := Ideal.Quotient.mk_surjective t₂'
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁'
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂'
  let w : R := y₁ * (a₁ + t₁ * a₃) + y₂ * (a₂ + t₂ * a₃)
  have hqw : IsUnit (q w) := (by simpa only [w, map_add, map_mul] using ht' : q w = 1) ▸ isUnit_one
  obtain ⟨u, hu⟩ := isUnit_of_map_unit q w hqw
  refine ⟨t₁, t₂, ↑u⁻¹ * y₁, ↑u⁻¹ * y₂, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add]
  change (↑u⁻¹ : R) * w = 1
  rw [← hu, Units.inv_mul]

end RingPermanence

/-! ### Bass's theorem for noncommutative Artinian rings and `ℤ`-finite rings -/

section ModuleFiniteInt

/-- Constructive Krull–Schmidt proof that every (not necessarily commutative) semisimple ring has
Bass stable range one. -/
private theorem hasStableRangeOne_of_isSemisimpleRing {R : Type u} [Ring R] [IsSemisimpleRing R] :
    HasStableRangeOne R where
  exists_isUnit_add_mul {a b x} hab := by
    let Ia : Submodule R R := Ideal.span {a}; let Ib : Submodule R R := Ideal.span {b}
    have htop : Ia ⊔ Ib = ⊤ := Ideal.eq_top_iff_one _ |>.mpr <| hab ▸ Submodule.add_mem_sup
      (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩) (Ideal.mem_span_singleton_self b)
    obtain ⟨C, hC⟩ := exists_isCompl (Submodule.comap Ib.subtype Ia)
    let K : Submodule R R := Submodule.map Ib.subtype C
    have hIaK : IsCompl Ia K := by
      refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun z ⟨hzIa, hzK⟩ ↦ ?_), codisjoint_iff.mpr ?_⟩
      · rcases Submodule.mem_map.mp hzK with ⟨c, hcC, rfl⟩
        have hc0 : c = 0 := Disjoint.le_bot hC.disjoint ⟨hzIa, hcC⟩
        rw [hc0]; simp
      · rw [eq_top_iff, ← htop]; refine sup_le le_sup_left fun z hzIb ↦ ?_
        rcases Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top :
          (⟨z, hzIb⟩ : Ib) ∈ Submodule.comap Ib.subtype Ia ⊔ C) with ⟨u, hu, c, hc, huc⟩
        have hz_eq : (u : R) + (c : R) = z := by simpa using congrArg Subtype.val huc
        exact hz_eq ▸ Submodule.add_mem_sup hu (Submodule.mem_map_of_mem hc)
    let f : R →ₗ[R] Ia :=
      { toFun := fun r ↦ ⟨r * a, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
        map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ a)
        map_smul' := fun s r ↦ Subtype.ext (mul_assoc s r a) }
    obtain ⟨L, hL⟩ := exists_isCompl (LinearMap.ker f)
    let splitL : (LinearMap.ker f × L) ≃ₗ[R] R := Submodule.prodEquivOfIsCompl _ L hL
    have hLf_bij : Function.Bijective (f ∘ₗ L.subtype) := by
      refine ⟨fun u₁ u₂ hu ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · have hu' : f (u₁ : R) = f (u₂ : R) := hu
        have hker : ((u₁ - u₂ : L) : R) ∈ LinearMap.ker f :=
          LinearMap.mem_ker.mpr (by rw [Submodule.coe_sub, map_sub, hu', sub_self])
        exact sub_eq_zero.mp (Subtype.ext (Disjoint.le_bot hL.disjoint ⟨hker, (u₁ - u₂).property⟩))
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        let kl := splitL.symm r
        have hkl : (kl.1 : R) + (kl.2 : R) = r := splitL.apply_symm_apply r
        have hk0 : f (kl.1 : R) = 0 := LinearMap.mem_ker.mp kl.1.property
        refine ⟨kl.2, ?_⟩; change f (kl.2 : R) = f r
        rw [← zero_add (f (kl.2 : R)), ← hk0, ← map_add, hkl]
    let e₁ : (LinearMap.ker f × Ia) ≃ₗ[R] R :=
      ((LinearEquiv.refl R (LinearMap.ker f)).prodCongr
        (LinearEquiv.ofBijective (f ∘ₗ L.subtype) hLf_bij).symm).trans splitL
    obtain ⟨φ⟩ := TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
      ⟨e₁.trans (Submodule.prodEquivOfIsCompl K Ia hIaK.symm).symm⟩
    let p : R →ₗ[R] LinearMap.ker f :=
      LinearMap.fst R (LinearMap.ker f) L ∘ₗ splitL.symm.toLinearMap
    let g : R →ₗ[R] R := K.subtype ∘ₗ φ.toLinearMap ∘ₗ p
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (Ib.map_subtype_le C (φ (p 1)).property)
    have hy_eq : g 1 = y * b := hy.symm
    have hspan_top : Ideal.span ({a + y * b} : Set R) = ⊤ := by
      rw [eq_top_iff, ← hIaK.sup_eq_top]; refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        let kl := splitL.symm 1
        have hkl : (kl.1 : R) + (kl.2 : R) = 1 := splitL.apply_symm_apply 1
        have hk0 : (kl.1 : R) * a = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp kl.1.property)
        have hs : splitL.symm (kl.2 : R) = (0, kl.2) := splitL.symm_apply_eq.mpr (by simp [splitL])
        have hl_p : p (kl.2 : R) = 0 := congrArg Prod.fst hs
        have hlg : (kl.2 : R) * (y * b) = 0 := by
          rw [← hy_eq]; simpa [smul_eq_mul, g, hl_p] using (map_smul g (kl.2 : R) (1 : R)).symm
        exact Ideal.mem_span_singleton'.mpr ⟨(kl.2 : R), by
          rw [mul_add, hlg, add_zero, ← zero_add ((kl.2 : R) * a), ← hk0, ← add_mul, hkl, one_mul]⟩
      · intro z hzK
        let u : LinearMap.ker f := φ.symm ⟨z, hzK⟩
        have hua : (u : R) * a = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp u.property)
        have hs : splitL.symm (u : R) = (u, 0) := splitL.symm_apply_eq.mpr (by simp [splitL])
        have hu_p : p (u : R) = u := congrArg Prod.fst hs
        have hug : (u : R) * (y * b) = z := by
          rw [← hy_eq]
          have hgu : g (u : R) = z := by simp [g, hu_p, u]
          simpa [smul_eq_mul, hgu] using (map_smul g (u : R) (1 : R)).symm
        exact Ideal.mem_span_singleton'.mpr ⟨(u : R), by rw [mul_add, hua, hug, zero_add]⟩
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hspan_top ▸ Submodule.mem_top)
    exact ⟨y, isUnit_iff_exists.mpr ⟨w, mul_eq_one_symm hw, hw⟩⟩

/-- Every (not necessarily commutative) left Artinian ring has Bass stable range one. -/
theorem hasStableRangeOne_of_isArtinianRing (R : Type u) [Ring R] [IsArtinianRing R] :
    HasStableRangeOne R :=
  hasStableRangeOne_quotient_jacobson_iff.mp hasStableRangeOne_of_isSemisimpleRing

/-- Every (not necessarily commutative) finite ring has Bass stable range one. -/
theorem hasStableRangeOne_of_finite (R : Type u) [Ring R] [Finite R] :
    HasStableRangeOne R :=
  have : IsArtinianRing R := isArtinian_of_finite
  hasStableRangeOne_of_isArtinianRing R

private lemma exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero {M : Type*} [AddCommGroup M] {d : M}
    (h : (1 : ℚ) ⊗ₜ[ℤ] d = 0) : ∃ k : ℕ, 0 < k ∧ k • d = 0 := by
  have := IsLocalization.tensorProduct_isLocalizedModule (M := M) (Submonoid.pos ℤ) ℚ
  have hmk : TensorProduct.mk ℤ ℚ M 1 d = 0 := h
  obtain ⟨⟨s, hs : 0 < s⟩, hsd⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.pos ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).mp hmk
  lift s to ℕ using hs.le
  exact ⟨s, by omega, by simpa [Submonoid.smul_def, natCast_zsmul] using hsd⟩

private lemma exists_pos_natCast_smul_eq_includeRight {Λ : Type*} [Ring Λ] (q : ℚ ⊗[ℤ] Λ) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : Λ,
      (k : ℚ) • q = Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := Λ) w := by
  obtain ⟨k, w, hk, rfl⟩ := TensorProduct.exists_eq_inv_natCast_tmul q
  have hk_rat : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact ⟨k, Nat.pos_of_ne_zero hk, w,
    by simp [TensorProduct.smul_tmul', hk_rat, Algebra.TensorProduct.includeRight_apply]⟩

private def modNsmulRingCon (Λ : Type*) [Ring Λ] (M : ℕ) : RingCon Λ where
  r x y := ∃ z : Λ, x - y = M • z
  iseqv :=
    { refl := fun _ ↦ ⟨0, by simp⟩
      symm := fun ⟨z, hz⟩ ↦ ⟨-z, by rw [smul_neg, ← hz, neg_sub]⟩
      trans := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦
        ⟨z₁ + z₂, by rw [smul_add, ← hz₁, ← hz₂, sub_add_sub_cancel]⟩ }
  add' := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by rw [smul_add, ← hz₁, ← hz₂]; abel⟩
  mul' := fun {x₁ y₁ x₂ y₂} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ by
    refine ⟨x₁ * z₂ + z₁ * y₂, ?_⟩
    calc x₁ * x₂ - y₁ * y₂ = x₁ * (x₂ - y₂) + (x₁ - y₁) * y₂ := by noncomm_ring
      _ = x₁ * (M • z₂) + (M • z₁) * y₂ := by rw [hz₁, hz₂]
      _ = M • (x₁ * z₂ + z₁ * y₂) := by
            simp only [nsmul_eq_mul, ← mul_assoc, (Nat.cast_commute M x₁).eq, mul_add]

private lemma ringCon_mk'_eq {R : Type*} [NonAssocSemiring R] (c : RingCon R) {x y : R} :
    c.mk' x = c.mk' y ↔ c x y := by
  rw [← RingCon.ker_apply, RingCon.ker_mk'_eq]

private lemma finite_quotient_modNsmulRingCon (Λ : Type*) [Ring Λ] [Module.Finite ℤ Λ]
    {M : ℕ} (hM : 0 < M) : Finite (modNsmulRingCon Λ M).Quotient := by
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' ℤ Λ
  let c := modNsmulRingCon Λ M
  have hM_int : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  refine Finite.of_surjective (fun u : Fin r → Fin M ↦ c.mk' (g (fun i ↦ ((u i : ℕ) : ℤ)))) ?_
  intro q
  obtain ⟨x, rfl⟩ := c.mk'_surjective q
  obtain ⟨w, rfl⟩ := hg x
  let u : Fin r → Fin M := fun i ↦
    ⟨(w i % (M : ℤ)).toNat, by
      have := Int.emod_nonneg (w i) hM_int.ne'
      have := Int.emod_lt_of_pos (w i) hM_int
      omega⟩
  refine ⟨u, (ringCon_mk'_eq c).mpr ⟨g (fun i ↦ -(w i / (M : ℤ))), ?_⟩⟩
  have hdiff : (fun i ↦ ((u i : ℕ) : ℤ)) - w = (M : ℤ) • (fun i ↦ -(w i / (M : ℤ))) := by
    ext i
    have h0 : 0 ≤ w i % (M : ℤ) := Int.emod_nonneg (w i) hM_int.ne'
    have hdiv := Int.emod_add_mul_ediv (w i) (M : ℤ)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u, Int.toNat_of_nonneg h0]
    linarith
  rw [← map_sub, hdiff, map_smul, natCast_zsmul]

private lemma isUnit_iff_det_mulLeft_ne_zero {B : Type*} [Ring B] [Algebra ℚ B]
    [Module.Finite ℚ B] [IsArtinianRing B] (z : B) :
    IsUnit z ↔ LinearMap.det (LinearMap.mulLeft ℚ z) ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hdet : LinearMap.det (LinearMap.mulLeft ℚ (u : B)) *
        LinearMap.det (LinearMap.mulLeft ℚ (↑u⁻¹ : B)) = 1 := by
      rw [← map_mul LinearMap.det]
      have hmul : LinearMap.mulLeft ℚ (u : B) * LinearMap.mulLeft ℚ (↑u⁻¹ : B) = 1 := by
        ext x; simp [← mul_assoc]
      rw [hmul, map_one LinearMap.det]
    exact fun h0 ↦ one_ne_zero (by rw [← hdet, h0, zero_mul])
  · intro hdet
    have hu_end : IsUnit (LinearMap.mulLeft ℚ z) :=
      (LinearMap.isUnit_iff_isUnit_det (LinearMap.mulLeft ℚ z)).mpr (Ne.isUnit hdet)
    obtain ⟨_, hsurj⟩ := (Module.End.isUnit_iff (LinearMap.mulLeft ℚ z)).mp hu_end
    obtain ⟨v, hv⟩ := hsurj (1 : B)
    exact isUnit_iff_exists.mpr ⟨v, hv, mul_eq_one_symm hv⟩

private theorem hasStableRangeTwo_of_module_finite_int_zero (Λ₀ : Type 0) [Ring Λ₀]
    [Module.Finite ℤ Λ₀] : HasStableRangeTwo Λ₀ where
  exists_unimodular_pair {a₁ a₂ a₃ x₁ x₂ x₃} hab := by
    let B := ℚ ⊗[ℤ] Λ₀
    let ι : Λ₀ →+* B := Algebra.TensorProduct.includeRight.toRingHom
    have hB_art : IsArtinianRing B := isArtinian_of_tower ℚ (inferInstance : IsArtinian ℚ B)
    have hB_sr1 : HasStableRangeOne B := hasStableRangeOne_of_isArtinianRing B
    rcases subsingleton_or_nontrivial B with hB_sub | hB_nontriv
    · obtain ⟨M, hM_pos, hM1⟩ :=
        exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero (Subsingleton.elim ((1 : ℚ) ⊗ₜ[ℤ] (1 : Λ₀)) 0)
      let c := modNsmulRingCon Λ₀ M
      have : Finite c.Quotient := finite_quotient_modNsmulRingCon Λ₀ hM_pos
      have hequiv_bij : Function.Bijective (c.mk' : Λ₀ →+* c.Quotient) := by
        refine ⟨fun u v huv ↦ ?_, c.mk'_surjective⟩
        obtain ⟨z, hz⟩ := (ringCon_mk'_eq c).mp huv
        exact sub_eq_zero.mp (hz.trans (by rw [nsmul_eq_mul, ← nsmul_one M, hM1, zero_mul]))
      let eBij := RingEquiv.ofBijective c.mk' hequiv_bij
      have : Finite Λ₀ := Finite.of_equiv c.Quotient eBij.symm.toEquiv
      have : HasStableRangeOne Λ₀ := hasStableRangeOne_of_finite Λ₀
      exact HasStableRangeTwo.exists_unimodular_pair hab
    · have hB_rel : ι x₁ * ι a₁ + ι (x₂ * a₂ + x₃ * a₃) = 1 := by
        simpa only [map_add, map_mul, map_one, ← add_assoc] using congrArg ι hab
      obtain ⟨q, hq_unit⟩ := hB_sr1.exists_isUnit_add_mul hB_rel
      obtain ⟨k, hk_pos, w, hkw⟩ := exists_pos_natCast_smul_eq_includeRight q
      classical
      let bB := Module.Free.chooseBasis ℚ B
      let L₀ : Module.End ℚ B := LinearMap.mulLeft ℚ (ι a₁)
      let L₁ : Module.End ℚ B := LinearMap.mulLeft ℚ (q * ι (x₂ * a₂ + x₃ * a₃))
      let M₀ := LinearMap.toMatrix bB bB L₀; let M₁ := LinearMap.toMatrix bB bB L₁
      let P : Polynomial ℚ :=
        (M₀.map Polynomial.C + (Polynomial.X : Polynomial ℚ) • M₁.map Polynomial.C).det
      have hP_eval (t : ℚ) : P.eval t = LinearMap.det
          (LinearMap.mulLeft ℚ (ι a₁ + t • (q * ι (x₂ * a₂ + x₃ * a₃)))) := by
        have hmat : (M₀.map Polynomial.C + (Polynomial.X : Polynomial ℚ) • M₁.map Polynomial.C).map
            (Polynomial.evalRingHom t) = M₀ + t • M₁ := by
          ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
        have hlin : LinearMap.mulLeft ℚ (ι a₁ + t • (q * ι (x₂ * a₂ + x₃ * a₃))) =
            L₀ + t • L₁ :=
          LinearMap.ext fun y ↦ by
            simp only [L₀, L₁, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
              add_mul, smul_mul_assoc]
        rw [show P.eval t = Polynomial.evalRingHom t P from rfl, RingHom.map_det,
          RingHom.mapMatrix_apply, hmat, ← map_smul, ← map_add, LinearMap.det_toMatrix, hlin]
      have hP_ne : P ≠ 0 := fun h0 ↦
        (isUnit_iff_det_mulLeft_ne_zero _).mp hq_unit <| by
          rw [← one_smul ℚ (q * ι (x₂ * a₂ + x₃ * a₃)), ← hP_eval 1, h0, Polynomial.eval_zero]
      have hex_m : ∃ m : ℕ, P.eval ((m * k : ℕ) : ℚ) ≠ 0 := by
        by_contra! hall
        let f : ℕ → {r : ℚ // r ∈ P.roots.toFinset} := fun m ↦
          ⟨((m * k : ℕ) : ℚ), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hall m))⟩
        obtain ⟨m₁, m₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
        have hnat : m₁ * k = m₂ * k := Nat.cast_injective (congrArg Subtype.val hfeq)
        exact hne (Nat.eq_of_mul_eq_mul_right hk_pos hnat)
      obtain ⟨m, hm_eval⟩ := hex_m
      let s₂ : Λ₀ := (m • w) * x₂; let s₃ : Λ₀ := (m • w) * x₃
      let b₁ : Λ₀ := a₁ + s₂ * a₂ + s₃ * a₃
      have hmw_q : ((m * k : ℕ) : ℚ) • q = ι (m • w) := by
        rw [Nat.cast_mul, mul_smul, hkw, Nat.cast_smul_eq_nsmul, ← map_nsmul]; rfl
      have hb₁_eq : ι b₁ = ι a₁ + ((m * k : ℕ) : ℚ) • (q * ι (x₂ * a₂ + x₃ * a₃)) := by
        have hs23 : s₂ * a₂ + s₃ * a₃ = (m • w) * (x₂ * a₂ + x₃ * a₃) := by
          simp only [s₂, s₃, mul_add, mul_assoc]
        rw [show ι b₁ = ι a₁ + ι (s₂ * a₂ + s₃ * a₃) by simp [b₁, add_assoc], hs23, map_mul,
          ← hmw_q, smul_mul_assoc]
      obtain ⟨u_b₁, hu_b₁⟩ : IsUnit (ι b₁) := by
        rwa [isUnit_iff_det_mulLeft_ne_zero, hb₁_eq, ← hP_eval]
      let q' : B := ↑u_b₁⁻¹
      have hq'b₁ : q' * ι b₁ = 1 := by simp [q', ← hu_b₁]
      obtain ⟨k₁, hk₁_pos, v₀, hkv₀⟩ := exists_pos_natCast_smul_eq_includeRight q'
      have htmul_zero : (1 : ℚ) ⊗ₜ[ℤ] (v₀ * b₁ - (k₁ : Λ₀)) = 0 := by
        have hkv₀' : ι v₀ = (k₁ : ℚ) • q' := hkv₀.symm
        change ι (v₀ * b₁ - (k₁ : Λ₀)) = 0
        rw [map_sub, map_mul, hkv₀', smul_mul_assoc, hq'b₁, Nat.cast_smul_eq_nsmul, nsmul_one,
          map_natCast, sub_self]
      obtain ⟨k₂, hk₂_pos, hk₂_ann⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero htmul_zero
      let M : ℕ := k₂ * k₁
      let v : Λ₀ := k₂ • v₀
      have hvb₁ : v * b₁ = (M : Λ₀) := by
        have hsub0 : k₂ • (v₀ * b₁) = k₂ • (k₁ : Λ₀) := by rwa [smul_sub, sub_eq_zero] at hk₂_ann
        rw [show v * b₁ = (k₂ : Λ₀) * (v₀ * b₁) by simp [v, nsmul_eq_mul, mul_assoc],
          ← nsmul_eq_mul, hsub0]; simp [M, nsmul_eq_mul]
      let c := modNsmulRingCon Λ₀ M
      have : Finite c.Quotient := finite_quotient_modNsmulRingCon Λ₀ (Nat.mul_pos hk₂_pos hk₁_pos)
      have hQ_sr1 : HasStableRangeOne c.Quotient := hasStableRangeOne_of_finite c.Quotient
      let π : Λ₀ →+* c.Quotient := c.mk'
      have hrel_b₁ : (x₂ - x₁ * s₂) * a₂ + (x₁ * b₁ + (x₃ - x₁ * s₃) * a₃) = 1 := by
        rw [show (x₂ - x₁ * s₂) * a₂ + (x₁ * b₁ + (x₃ - x₁ * s₃) * a₃) =
          x₁ * a₁ + x₂ * a₂ + x₃ * a₃ by simp only [b₁]; noncomm_ring, hab]
      have hπ_rel : π (x₂ - x₁ * s₂) * π a₂ + π (x₁ * b₁ + (x₃ - x₁ * s₃) * a₃) = 1 := by
        simpa only [map_add, map_mul, map_one] using congrArg π hrel_b₁
      obtain ⟨y_bar, ⟨u_bar, hu_bar⟩⟩ := hQ_sr1.exists_isUnit_add_mul hπ_rel
      obtain ⟨y, rfl⟩ := c.mk'_surjective y_bar
      obtain ⟨u₂, hu₂⟩ := c.mk'_surjective (↑u_bar⁻¹ : c.Quotient)
      let t₂ : Λ₀ := y * (x₃ - x₁ * s₃); let u₁ : Λ₀ := u₂ * y * x₁
      have hπ_inv : π 1 = π (u₂ * (a₂ + t₂ * a₃) + u₁ * b₁) := by
        have hbar : π u₂ * (π a₂ + π y * π (x₁ * b₁ + (x₃ - x₁ * s₃) * a₃)) = 1 := by
          rw [show π u₂ = ↑u_bar⁻¹ from hu₂, ← hu_bar, Units.inv_mul]
        have hexp : u₂ * (a₂ + y * (x₁ * b₁ + (x₃ - x₁ * s₃) * a₃)) =
            u₂ * (a₂ + t₂ * a₃) + u₁ * b₁ := by simp only [t₂, u₁]; noncomm_ring
        rw [map_one, ← hbar, ← hexp]; simp only [map_add, map_mul]
      obtain ⟨z, hz⟩ := (ringCon_mk'_eq c).mp hπ_inv
      have hMz_b₁ : M • z = (z * v) * b₁ := by
        rw [nsmul_eq_mul, (Nat.cast_commute M z).eq, ← hvb₁, ← mul_assoc]
      have hcomb : u₂ * (a₂ + t₂ * a₃) + (u₁ + z * v) * b₁ = 1 := by
        have h1 : 1 - (u₂ * (a₂ + t₂ * a₃) + u₁ * b₁) = (z * v) * b₁ := hz.trans hMz_b₁
        calc u₂ * (a₂ + t₂ * a₃) + (u₁ + z * v) * b₁
            = (u₂ * (a₂ + t₂ * a₃) + u₁ * b₁) + (1 - (u₂ * (a₂ + t₂ * a₃) + u₁ * b₁)) := by
                rw [h1]; noncomm_ring
          _ = 1 := by abel
      let t₁ : Λ₀ := s₃ - s₂ * t₂
      refine ⟨t₁, t₂, u₁ + z * v, u₂ + (u₁ + z * v) * s₂, ?_⟩
      have hb₁_split : b₁ = (a₁ + t₁ * a₃) + s₂ * (a₂ + t₂ * a₃) := by
        simp only [b₁, t₁]; noncomm_ring
      calc (u₁ + z * v) * (a₁ + t₁ * a₃) + (u₂ + (u₁ + z * v) * s₂) * (a₂ + t₂ * a₃)
          = u₂ * (a₂ + t₂ * a₃) + (u₁ + z * v) * ((a₁ + t₁ * a₃) + s₂ * (a₂ + t₂ * a₃)) := by
              noncomm_ring
        _ = u₂ * (a₂ + t₂ * a₃) + (u₁ + z * v) * b₁ := by rw [← hb₁_split]
        _ = 1 := hcomb

/-- **Bass's stable range two theorem**: every (not necessarily commutative) ring `Λ` that is
finitely generated as a `ℤ`-module has Bass stable range two. -/
theorem HasStableRangeTwo.of_module_finite_int (Λ : Type u) [Ring Λ] [Module.Finite ℤ Λ] :
    HasStableRangeTwo Λ := by
  have : Small.{0} Λ := Module.Finite.small.{0} ℤ Λ
  let e : Shrink.{0} Λ ≃+* Λ := Shrink.ringEquiv Λ
  have : Module.Finite ℤ (Shrink.{0} Λ) :=
    Module.Finite.equiv e.symm.toAddEquiv.toIntLinearEquiv
  have : HasStableRangeTwo (Shrink.{0} Λ) :=
    hasStableRangeTwo_of_module_finite_int_zero (Shrink.{0} Λ)
  exact HasStableRangeTwo.of_ringEquiv e

/-- The ring of integers `ℤ` has Bass stable range two. -/
instance instHasStableRangeTwoInt : HasStableRangeTwo ℤ := HasStableRangeTwo.of_module_finite_int ℤ

/-- Explicit theorem witness that `ℤ` has Bass stable range two. -/
theorem hasStableRangeTwo_int : HasStableRangeTwo ℤ := inferInstance

/-- For any finite monoid `G`, `MonoidAlgebra ℤ G` has Bass stable range two. -/
instance instHasStableRangeTwoMonoidAlgebraInt {G : Type u} [Monoid G] [Finite G] :
    HasStableRangeTwo (MonoidAlgebra ℤ G) :=
  have : Module.Finite ℤ (MonoidAlgebra ℤ G) := Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  HasStableRangeTwo.of_module_finite_int (MonoidAlgebra ℤ G)

/-- Explicit theorem form of Bass stable range two for `MonoidAlgebra ℤ G` of any finite monoid. -/
theorem hasStableRangeTwo_monoidAlgebra_int (G : Type u) [Monoid G] [Finite G] :
    HasStableRangeTwo (MonoidAlgebra ℤ G) := inferInstance

/-! ### Noncommutative separating benchmark witness on `ℤ[S₃]` -/

/-- The integral group ring `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` has Bass stable range two. -/
theorem hasStableRangeTwo_monoidAlgebra_int_perm_fin_three :
    HasStableRangeTwo (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) := inferInstance

/-- Explicit noncommutativity witness: `swap 0 1` and `swap 1 2` do not commute in `ℤ[S₃]`. -/
theorem exists_mul_ne_mul_monoidAlgebra_int_perm_fin_three :
    ∃ x y : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)), x * y ≠ y * x := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨MonoidAlgebra.of ℤ _ σ, MonoidAlgebra.of ℤ _ τ, fun h ↦ ?_⟩
  rw [← map_mul, ← map_mul] at h
  have heq : σ * τ = τ * σ := MonoidAlgebra.of_injective h
  revert heq; decide

/-- The noncommutative integral group ring `MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` fails Bass stable
range one, separating `Ring.HasStableRangeTwo` from `Ring.HasStableRangeOne`. -/
theorem not_hasStableRangeOne_monoidAlgebra_int_perm_fin_three :
    ¬ HasStableRangeOne (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) := by
  intro h
  let aug : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →+* ℤ :=
    (MonoidAlgebra.lift ℤ ℤ (Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3) →* ℤ)).toRingHom
  obtain ⟨y, hy⟩ := h.exists_isUnit_add_mul
    (by norm_num : (3 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) * 2 + (-5) = 1)
  have haug_unit : IsUnit (2 + aug y * (-5)) := by
    simpa only [map_add, map_mul, map_neg, map_ofNat] using hy.map aug
  rcases Int.isUnit_iff.mp haug_unit with h1 | h1 <;> omega

end ModuleFiniteInt

end Ring

/-! ### Higher-rank stably free modules and commutative low-rank freeness -/

namespace Module

section HigherRankStablyFree

/-- Over any (not necessarily commutative) ring `R` with `Ring.HasStableRangeTwo R` and any integer
`2 ≤ r`, if `π : (Fin (r + 1) → R) →ₗ[R] R` admits a left `R`-linear section `σ`
(`π.comp σ = LinearMap.id`), then `LinearMap.ker π` is left `R`-linearly isomorphic to
`Fin r → R`. -/
theorem nonempty_ker_linearEquiv_fin_of_hasStableRangeTwo
    {R : Type u} [Ring R] [Ring.HasStableRangeTwo R] {r : ℕ} (hr : 2 ≤ r)
    (π : (Fin (r + 1) → R) →ₗ[R] R) (σ : R →ₗ[R] (Fin (r + 1) → R))
    (hπσ : π.comp σ = LinearMap.id) :
    Nonempty (LinearMap.ker π ≃ₗ[R] (Fin r → R)) := by
  let coordSub {R : Type u} [Ring R] {n : ℕ} (i₀ : Fin n) (f : (Fin n → R) →ₗ[R] R)
      (hf : ∀ (w : Fin n → R) (z : R), f (Function.update w i₀ z) = f w) :
      (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { toFun := fun w ↦ Function.update w i₀ (w i₀ - f w)
      invFun := fun v ↦ Function.update v i₀ (v i₀ + f v)
      left_inv := fun w ↦ by ext i; by_cases hi : i = i₀; · { subst hi; simp [hf] }; · simp [hi]
      right_inv := fun v ↦ by ext i; by_cases hi : i = i₀; · { subst hi; simp [hf] }; · simp [hi]
      map_add' := fun u v ↦ by
        ext i; by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self, Pi.add_apply, map_add]; abel
        · simp [hi]
      map_smul' := fun r w ↦ by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [Function.update_self, smul_eq_mul, map_smul, mul_sub]
        · simp [hi] }
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 2 := ⟨r - 2, by omega⟩
  let a : Fin (k + 3) → R := fun i ↦ π (Pi.single i 1)
  let b : Fin (k + 3) → R := σ 1
  have hπ_apply (x : Fin (k + 3) → R) : π x = ∑ i : Fin (k + 3), x i * a i := by
    conv_lhs => rw [show x = ∑ i : Fin (k + 3), x i • Pi.single i (1 : R) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, a, smul_eq_mul]
  have hb_sum : ∑ i : Fin (k + 3), b i * a i = 1 :=
    (hπ_apply b).symm.trans (LinearMap.congr_fun hπσ 1)
  obtain ⟨t₀, t₁, y₀, y₁, hy⟩ := Ring.HasStableRangeTwo.exists_unimodular_pair_of_fin_sum hb_sum
  let c₀ : R := a 0 + ∑ j : Fin (k + 1), t₀ j * a j.succ.succ
  let c₁ : R := a 1 + ∑ j : Fin (k + 1), t₁ j * a j.succ.succ
  have hyc : y₀ * c₀ + y₁ * c₁ = 1 := hy
  let tailShift : (Fin (k + 3) → R) → Fin (k + 3) → R :=
    fun u ↦ Fin.cases 0 (Fin.cases 0 fun j ↦ u 0 * t₀ j + u 1 * t₁ j)
  have ht0 (u : Fin (k + 3) → R) : tailShift u 0 = 0 := rfl
  have ht1 (u : Fin (k + 3) → R) : tailShift u 1 = 0 := by rw [← Fin.succ_zero_eq_one]; rfl
  have htj (u : Fin (k + 3) → R) (j : Fin (k + 1)) :
      tailShift u j.succ.succ = u 0 * t₀ j + u 1 * t₁ j := rfl
  let e₁ : (Fin (k + 3) → R) ≃ₗ[R] (Fin (k + 3) → R) :=
    { toFun := fun u i ↦ u i + tailShift u i
      invFun := fun v i ↦ v i - tailShift v i
      left_inv := fun u ↦ by
        ext i; refine Fin.cases (by simp [ht0]) (Fin.cases ?_ fun j ↦ by simp [ht0, ht1, htj]) i
        rw [Fin.succ_zero_eq_one]; simp [ht1]
      right_inv := fun v ↦ by
        ext i; refine Fin.cases (by simp [ht0]) (Fin.cases ?_ fun j ↦ by simp [ht0, ht1, htj]) i
        rw [Fin.succ_zero_eq_one]; simp [ht1]
      map_add' := fun u v ↦ by
        ext i; refine Fin.cases (by simp [ht0]) (Fin.cases ?_ fun j ↦ ?_) i
        · rw [Fin.succ_zero_eq_one]; simp [ht1]
        · simp only [Pi.add_apply, htj, add_mul]; abel
      map_smul' := fun r u ↦ by
        ext i; refine Fin.cases (by simp [ht0]) (Fin.cases ?_ fun j ↦ ?_) i
        · rw [Fin.succ_zero_eq_one]; simp [ht1]
        · simp [htj, mul_add, mul_assoc] }
  let i₂ : Fin (k + 3) := (0 : Fin (k + 1)).succ.succ
  have hi₂0 : i₂ ≠ 0 := Fin.succ_ne_zero _
  have hi₂1 : i₂ ≠ 1 := by
    rw [← Fin.succ_zero_eq_one]; exact fun h ↦ Fin.succ_ne_zero 0 (Fin.succ_injective _ h)
  have hi₂j (j' : Fin k) : j'.succ.succ.succ ≠ i₂ := fun h ↦
    Fin.succ_ne_zero j' (Fin.succ_injective _ (Fin.succ_injective _ h))
  let f₂₀ : (Fin (k + 3) → R) →ₗ[R] R :=
    { toFun := fun v ↦ -(v i₂ * ((1 - a i₂) * y₀))
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_mul, neg_add_rev]; abel
      map_smul' := fun r v ↦ by simp [mul_assoc, mul_neg] }
  let f₂₁ : (Fin (k + 3) → R) →ₗ[R] R :=
    { toFun := fun v ↦ -(v i₂ * ((1 - a i₂) * y₁))
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_mul, neg_add_rev]; abel
      map_smul' := fun r v ↦ by simp [mul_assoc, mul_neg] }
  let e₂ : (Fin (k + 3) → R) ≃ₗ[R] (Fin (k + 3) → R) :=
    (coordSub 0 f₂₀ fun w z ↦ by simp [f₂₀, hi₂0]).trans
      (coordSub 1 f₂₁ fun w z ↦ by simp [f₂₁, hi₂1])
  let restMap : (Fin (k + 3) → R) →ₗ[R] R :=
    { toFun := fun w ↦ w 0 * c₀ + w 1 * c₁ + ∑ j' : Fin k, w j'.succ.succ.succ * a j'.succ.succ.succ
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; abel
      map_smul' := fun r w ↦ by simp [smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc] }
  have hrest_i₂ (w : Fin (k + 3) → R) (z : R) : restMap (Function.update w i₂ z) = restMap w := by
    simp [restMap, hi₂0.symm, hi₂1.symm, hi₂j]
  let e₃ : (Fin (k + 3) → R) ≃ₗ[R] (Fin (k + 3) → R) := coordSub i₂ restMap hrest_i₂
  let E : (Fin (k + 3) → R) ≃ₗ[R] (Fin (k + 3) → R) := e₃.trans (e₂.trans e₁)
  have hπ_e₁ (u : Fin (k + 3) → R) :
      π (e₁ u) = u 0 * c₀ + u 1 * c₁ + ∑ j : Fin (k + 1), u j.succ.succ * a j.succ.succ := by
    rw [hπ_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have he0 : e₁ u 0 = u 0 := by change u 0 + tailShift u 0 = u 0; rw [ht0, add_zero]
    have he1 : e₁ u 1 = u 1 := by change u 1 + tailShift u 1 = u 1; rw [ht1, add_zero]
    have hej (j : Fin (k + 1)) : e₁ u j.succ.succ = u j.succ.succ + (u 0 * t₀ j + u 1 * t₁ j) := rfl
    simp only [Fin.succ_zero_eq_one, he0, he1, hej, c₀, c₁, add_mul, mul_add, Finset.mul_sum,
      mul_assoc, Finset.sum_add_distrib]; abel
  have hπ_e₂ (v : Fin (k + 3) → R) : π (e₁ (e₂ v)) = v i₂ + restMap v := by
    rw [hπ_e₁, Fin.sum_univ_succ]
    have h01 : (0 : Fin (k + 3)) ≠ 1 := by
      rw [← Fin.succ_zero_eq_one]; exact (Fin.succ_ne_zero 0).symm
    have he20 : e₂ v 0 = v 0 + v i₂ * ((1 - a i₂) * y₀) := by simp [e₂, coordSub, f₂₀, h01]
    have he21 : e₂ v 1 = v 1 + v i₂ * ((1 - a i₂) * y₁) := by simp [e₂, coordSub, f₂₁, hi₂0]
    have he2_i₂ : e₂ v i₂ = v i₂ := by simp [e₂, coordSub, hi₂0, hi₂1]
    have he2_rest (j' : Fin k) : e₂ v j'.succ.succ.succ = v j'.succ.succ.succ := by
      have hj0 : j'.succ.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have hj1 : j'.succ.succ.succ ≠ 1 := by
        rw [← Fin.succ_zero_eq_one]; exact fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      simp [e₂, coordSub, hj0, hj1]
    change (e₂ v 0) * c₀ + (e₂ v 1) * c₁ +
      ((e₂ v i₂) * a i₂ + ∑ j' : Fin k, (e₂ v j'.succ.succ.succ) * a j'.succ.succ.succ) =
        v i₂ + restMap v
    rw [he20, he21, he2_i₂]; simp only [he2_rest, restMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hkey : v i₂ * ((1 - a i₂) * y₀) * c₀ + v i₂ * ((1 - a i₂) * y₁) * c₁ + v i₂ * a i₂ =
        v i₂ := by
      rw [show v i₂ * ((1 - a i₂) * y₀) * c₀ + v i₂ * ((1 - a i₂) * y₁) * c₁ + v i₂ * a i₂ =
        v i₂ * ((1 - a i₂) * (y₀ * c₀ + y₁ * c₁) + a i₂) by noncomm_ring, hyc]
      noncomm_ring
    calc (v 0 + v i₂ * ((1 - a i₂) * y₀)) * c₀ + (v 1 + v i₂ * ((1 - a i₂) * y₁)) * c₁ +
          (v i₂ * a i₂ + ∑ j' : Fin k, v j'.succ.succ.succ * a j'.succ.succ.succ)
        = (v i₂ * ((1 - a i₂) * y₀) * c₀ + v i₂ * ((1 - a i₂) * y₁) * c₁ + v i₂ * a i₂) +
            (v 0 * c₀ + v 1 * c₁ + ∑ j' : Fin k, v j'.succ.succ.succ * a j'.succ.succ.succ) := by
              noncomm_ring
      _ = v i₂ + (v 0 * c₀ + v 1 * c₁ +
            ∑ j' : Fin k, v j'.succ.succ.succ * a j'.succ.succ.succ) := by rw [hkey]
  have hπ_E (w : Fin (k + 3) → R) : π (E w) = w i₂ := by
    change π (e₁ (e₂ (e₃ w))) = w i₂; rw [hπ_e₂]
    change (Function.update w i₂ (w i₂ - restMap w)) i₂ +
      restMap (Function.update w i₂ (w i₂ - restMap w)) = w i₂
    rw [Function.update_self, hrest_i₂, sub_add_cancel]
  refine ⟨{
    toFun := fun x ↦ i₂.removeNth (E.symm x.val)
    invFun := fun u ↦ ⟨E (i₂.insertNth 0 u), LinearMap.mem_ker.mpr (by simp [hπ_E])⟩
    left_inv := fun x ↦ Subtype.ext <| by
      have hx0 : E.symm x.val i₂ = 0 := by
        rw [← hπ_E (E.symm x.val), E.apply_symm_apply]; exact LinearMap.mem_ker.mp x.property
      simp [← hx0]
    right_inv := fun u ↦ by simp [Fin.removeNth_insertNth]
    map_add' := fun x y ↦ by ext j; simp [Fin.removeNth]
    map_smul' := fun r x ↦ by ext j; simp [Fin.removeNth] }⟩

private theorem nonempty_linearEquiv_fin_of_prod_self_equiv
    {R : Type u} [Ring R] [Ring.HasStableRangeTwo R]
    {M : Type v} [AddCommGroup M] [Module R M] {r : ℕ} (hr : 2 ≤ r)
    (e : (M × R) ≃ₗ[R] (Fin (r + 1) → R)) :
    Nonempty (M ≃ₗ[R] (Fin r → R)) := by
  let π : (Fin (r + 1) → R) →ₗ[R] R := (LinearMap.snd R M R).comp e.symm.toLinearMap
  let σ : R →ₗ[R] (Fin (r + 1) → R) := e.toLinearMap.comp (LinearMap.inr R M R)
  obtain ⟨eKer⟩ := nonempty_ker_linearEquiv_fin_of_hasStableRangeTwo hr π σ
    (LinearMap.ext fun x ↦ by simp [π, σ])
  let eMKer : M ≃ₗ[R] LinearMap.ker π :=
    { toFun := fun m ↦ ⟨e (m, 0), LinearMap.mem_ker.mpr (by simp [π])⟩
      invFun := fun z ↦ (e.symm z.val).1
      left_inv := fun m ↦ by simp
      right_inv := fun z ↦ Subtype.ext <| by
        have hz2 : (e.symm z.val).2 = 0 := LinearMap.mem_ker.mp z.property
        calc e ((e.symm z.val).1, 0) = e ((e.symm z.val).1, (e.symm z.val).2) := by rw [hz2]
          _ = z.val := e.apply_symm_apply z.val
      map_add' := fun m₁ m₂ ↦ Subtype.ext (by simp [← map_add])
      map_smul' := fun r m ↦ Subtype.ext (by simp [← map_smul]) }
  exact ⟨eMKer.trans eKer⟩

/-- **Higher-rank stably free isomorphism theorem under Bass stable range two**: over any (not
necessarily commutative) ring `R` with `Ring.HasStableRangeTwo R`, if `2 ≤ r` and
`(M × (Fin m → R)) ≃ₗ[R] (Fin (m + r) → R)`, then `M ≃ₗ[R] (Fin r → R)`. -/
theorem nonempty_linearEquiv_fin_of_prod_fin_equiv_of_hasStableRangeTwo
    {R : Type u} [Ring R] [Ring.HasStableRangeTwo R]
    {M : Type v} [AddCommGroup M] [Module R M] {m r : ℕ} (hr : 2 ≤ r)
    (e : (M × (Fin m → R)) ≃ₗ[R] (Fin (m + r) → R)) :
    Nonempty (M ≃ₗ[R] (Fin r → R)) := by
  induction m generalizing M r with
  | zero =>
    exact ⟨LinearEquiv.prodUnique.symm.trans
      (e.trans (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add r)).symm))⟩
  | succ m ih =>
    let sL : ((M × (Fin m → R)) × R) ≃ₗ[R] (M × (Fin (m + 1) → R)) :=
      (LinearEquiv.prodAssoc R M (Fin m → R) R).trans
        ((LinearEquiv.refl R M).prodCongr (LinearEquiv.piFinSnoc R (fun _ ↦ R)).symm)
    let sR : (Fin ((m + 1) + r) → R) ≃ₗ[R] (Fin ((m + r) + 1) → R) :=
      LinearEquiv.funCongrLeft R R (finCongr (by omega)).symm
    obtain ⟨e'⟩ := nonempty_linearEquiv_fin_of_prod_self_equiv (r := m + r) (by omega)
      (sL.trans (e.trans sR))
    exact ih hr e'

/-- Over any ring `R` with `Ring.HasStableRangeTwo R`, any left `R`-module `M` satisfying
`(M × (Fin m → R)) ≃ₗ[R] (Fin (m + r) → R)` with `2 ≤ r` is free. -/
theorem free_of_prod_fin_equiv_of_hasStableRangeTwo
    {R : Type u} [Ring R] [Ring.HasStableRangeTwo R]
    {M : Type v} [AddCommGroup M] [Module R M] {m r : ℕ} (hr : 2 ≤ r)
    (e : (M × (Fin m → R)) ≃ₗ[R] (Fin (m + r) → R)) :
    Module.Free R M := by
  obtain ⟨e'⟩ := nonempty_linearEquiv_fin_of_prod_fin_equiv_of_hasStableRangeTwo hr e
  exact Module.Free.of_equiv e'.symm

end HigherRankStablyFree

section CommutativeLowRank

private def linearEquivOfSubsingleton {R : Type u} [Semiring R] (M₁ : Type v) (M₂ : Type*)
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [Subsingleton M₁] [Subsingleton M₂] : M₁ ≃ₗ[R] M₂ :=
  { toFun := 0, invFun := 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
    right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ Subsingleton.elim _ _,
    map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }

/-- **Commutative rank-zero stably free vanishing**: over a commutative ring `R`, any `R`-module `M`
satisfying `(M × (Fin m → R)) ≃ₗ[R] (Fin m → R)` is trivial (`Subsingleton M`). -/
theorem subsingleton_of_prod_fin_equiv_self {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {m : ℕ}
    (e : (M × (Fin m → R)) ≃ₗ[R] (Fin m → R)) : Subsingleton M := by
  have : Module.Finite R (Fin m → R) := Module.Finite.of_basis (Pi.basisFun R (Fin m))
  let f : (Fin m → R) →ₗ[R] (Fin m → R) :=
    (LinearMap.snd R M (Fin m → R)).comp e.symm.toLinearMap
  have hf_surj : Function.Surjective f := fun v ↦ ⟨e (0, v), by simp [f]⟩
  have hf_inj : Function.Injective f :=
    OrzechProperty.injective_of_surjective_endomorphism (R := R) f hf_surj
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hfe : f (e (x, 0)) = f (e (0, 0)) := by simp [f]
  exact congrArg Prod.fst (e.injective (hf_inj hfe))

private noncomputable def cofactorLinear {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {m : ℕ}
    (bN : Module.Basis (Fin m) R N) : (M × N) →ₗ[R] (M × N) [⋀^Fin m]→ₗ[R] M where
  toFun x := (bN.det.compLinearMap (LinearMap.snd R M N)).smulRight x.1
  map_add' x y := AlternatingMap.ext fun _ ↦ by simp
  map_smul' c x := AlternatingMap.ext fun _ ↦ by simp [smul_smul, mul_comm]

private noncomputable def cofactorToLeft {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {m : ℕ}
    (bN : Module.Basis (Fin m) R N) : ⋀[R]^(m + 1) (M × N) →ₗ[R] M :=
  exteriorPower.alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin (cofactorLinear bN))

private lemma cofactorToLeft_ιMulti_cons {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {m : ℕ}
    (bN : Module.Basis (Fin m) R N) (x : M) :
    cofactorToLeft bN (exteriorPower.ιMulti R (m + 1) (Fin.cons (x, 0) fun i ↦ (0, bN i))) = x := by
  simp [cofactorToLeft, cofactorLinear, AlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Module.Basis.det_self]

/-- **Commutative rank-one stably free freeness**: over a commutative ring `R`, any `R`-module `M`
satisfying `(M × (Fin m → R)) ≃ₗ[R] (Fin (m + 1) → R)` is isomorphic to `R`. -/
theorem nonempty_linearEquiv_self_of_prod_fin_equiv_succ {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {m : ℕ}
    (e : (M × (Fin m → R)) ≃ₗ[R] (Fin (m + 1) → R)) : Nonempty (M ≃ₗ[R] R) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton M := Module.subsingleton R M
    exact ⟨linearEquivOfSubsingleton M R⟩
  · have : Module.Free R (M × (Fin m → R)) := Module.Free.of_equiv e.symm
    have : Module.Finite R (M × (Fin m → R)) := Module.Finite.equiv e.symm
    have hfinrank : Module.finrank R (M × (Fin m → R)) = m + 1 := by
      rw [e.finrank_eq, Module.finrank_fin_fun]
    obtain ⟨eTop⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one (R := R)
      (M := ⋀[R]^(m + 1) (M × (Fin m → R))) (by simp [exteriorPower.finrank_eq, hfinrank])
    let bN : Module.Basis (Fin m) R (Fin m → R) := Pi.basisFun R (Fin m)
    let φ : R →ₗ[R] M := cofactorToLeft bN ∘ₗ eTop.toLinearMap
    have hφ_surj : Function.Surjective φ := fun x ↦
      ⟨eTop.symm (exteriorPower.ιMulti R (m + 1) (Fin.cons (x, 0) fun i ↦ (0, bN i))),
        by simp [φ, cofactorToLeft_ιMulti_cons]⟩
    have : Module.Projective R M := Module.Projective.of_split (LinearMap.inl R M (Fin m → R))
      (LinearMap.fst R M (Fin m → R)) (LinearMap.ext fun _ ↦ rfl)
    obtain ⟨σ, hφσ⟩ := Module.projective_lifting_property φ LinearMap.id hφ_surj
    let eSplit : (LinearMap.ker φ × M) ≃ₗ[R] R :=
      ((LinearMap.exact_subtype_ker_map φ).splitSurjectiveEquiv Subtype.val_injective
        ⟨σ, hφσ⟩).val.symm
    let eR_snoc : (R × (Fin m → R)) ≃ₗ[R] (Fin (m + 1) → R) :=
      (LinearEquiv.prodComm R R (Fin m → R)).trans (LinearEquiv.piFinSnoc R (fun _ ↦ R)).symm
    let eKerProd : (LinearMap.ker φ × (Fin (m + 1) → R)) ≃ₗ[R] (Fin (m + 1) → R) :=
      ((LinearEquiv.refl R (LinearMap.ker φ)).prodCongr e.symm).trans <|
        (LinearEquiv.prodAssoc R (LinearMap.ker φ) M (Fin m → R)).symm.trans <|
          (eSplit.prodCongr (LinearEquiv.refl R (Fin m → R))).trans eR_snoc
    have : Subsingleton (LinearMap.ker φ) := subsingleton_of_prod_fin_equiv_self eKerProd
    exact ⟨(LinearEquiv.ofBijective φ
      ⟨LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton, hφ_surj⟩).symm⟩

/-- Over any commutative ring `R` with `Ring.HasStableRangeTwo R`, every finitely generated stably
free `R`-module is free. -/
theorem free_of_isStablyFree_of_commRing_of_hasStableRangeTwo
    {R : Type u} [CommRing R] [Ring.HasStableRangeTwo R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsStablyFree R M] :
    Module.Free R M := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Module.Free.of_subsingleton' R M
  · obtain ⟨m, n, ⟨e⟩⟩ := (finite_and_isStablyFree_iff R M).mp ⟨inferInstance, inferInstance⟩
    have hmn : m ≤ n := le_of_prod_fin_linearEquiv e
    let r : ℕ := n - m
    let e' : (M × (Fin m → R)) ≃ₗ[R] (Fin (m + r) → R) :=
      e.trans (LinearEquiv.funCongrLeft R R (finCongr (by omega)).symm)
    rcases lt_trichotomy r 1 with hr0 | hr1 | hr2
    · have : Subsingleton M := subsingleton_of_prod_fin_equiv_self
        (e'.trans (LinearEquiv.funCongrLeft R R (finCongr (by omega)).symm))
      exact Module.Free.of_equiv (linearEquivOfSubsingleton M (Fin 0 → R)).symm
    · obtain ⟨e₁⟩ := nonempty_linearEquiv_self_of_prod_fin_equiv_succ
        (e'.trans (LinearEquiv.funCongrLeft R R (finCongr (by omega)).symm))
      exact Module.Free.of_equiv e₁.symm
    · exact free_of_prod_fin_equiv_of_hasStableRangeTwo (by omega : 2 ≤ r) e'

end CommutativeLowRank

/-! ### Stably free modules over integral group rings `MonoidAlgebra ℤ G` -/

section IntegralGroupRing

/-- Every finitely generated module over the integral group ring `MonoidAlgebra ℤ G` of a finite
group `G` is finitely generated as a `ℤ`-module. -/
theorem finite_int_of_finite_monoidAlgebra_int (G : Type u) [Group G] [Finite G]
    (M : Type v) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [Module.Finite (MonoidAlgebra ℤ G) M] : Module.Finite ℤ M := by
  have : Module.Finite ℤ (MonoidAlgebra ℤ G) := Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  exact Module.Finite.trans (MonoidAlgebra ℤ G) M

/-- Every finitely generated stably free module over the integral group ring `MonoidAlgebra ℤ G` of
a finite group `G` is a free `ℤ`-module. -/
theorem free_int_of_finite_of_isStablyFree_monoidAlgebra_int (G : Type u) [Group G] [Finite G]
    (M : Type v) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [Module.Finite (MonoidAlgebra ℤ G) M] [Module.IsStablyFree (MonoidAlgebra ℤ G) M] :
    Module.Free ℤ M := by
  obtain ⟨m, n, ⟨e⟩⟩ :=
    (finite_and_isStablyFree_iff (MonoidAlgebra ℤ G) M).mp ⟨inferInstance, inferInstance⟩
  let eℤ := e.restrictScalars ℤ
  let j : M →ₗ[ℤ] (Fin n → MonoidAlgebra ℤ G) :=
    eℤ.toLinearMap.comp (LinearMap.inl ℤ M (Fin m → MonoidAlgebra ℤ G))
  have hj : Function.Injective j := eℤ.injective.comp LinearMap.inl_injective
  obtain ⟨_, ⟨bRange⟩⟩ := Submodule.nonempty_basis_of_pid
    (Pi.basis fun _ : Fin n ↦ MonoidAlgebra.basis G ℤ) (LinearMap.range j)
  exact Module.Free.of_basis (bRange.map (LinearEquiv.ofInjective j hj).symm)

/-- Stable-rank presentation of a finitely generated stably free module `M` over
`MonoidAlgebra ℤ G` for a finite group `G`: there exist `m, r : ℕ` with
`(M × (Fin m → ℤ[G])) ≃ₗ[ℤ[G]] (Fin (m + r) → ℤ[G])` and `Module.finrank ℤ M = r * Nat.card G`. -/
theorem exists_prod_fin_equiv_of_isStablyFree_monoidAlgebra_int
    {G : Type u} [Group G] [Finite G]
    {M : Type v} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [Module.Finite (MonoidAlgebra ℤ G) M] [Module.IsStablyFree (MonoidAlgebra ℤ G) M] :
    ∃ m r : ℕ,
      Nonempty ((M × (Fin m → MonoidAlgebra ℤ G)) ≃ₗ[MonoidAlgebra ℤ G]
        (Fin (m + r) → MonoidAlgebra ℤ G)) ∧
      Module.finrank ℤ M = r * Nat.card G := by
  let Λ := MonoidAlgebra ℤ G
  have : Module.Finite ℤ M := finite_int_of_finite_monoidAlgebra_int G M
  have : Module.Free ℤ M := free_int_of_finite_of_isStablyFree_monoidAlgebra_int G M
  let bΛ : Module.Basis G ℤ Λ := MonoidAlgebra.basis G ℤ
  have : Module.Free ℤ Λ := Module.Free.of_basis bΛ
  have : Module.Finite ℤ Λ := Module.Finite.of_basis bΛ
  have hrankΛ : Module.finrank ℤ Λ = Nat.card G := Module.finrank_eq_nat_card_basis bΛ
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨m, n, ⟨e⟩⟩ := (finite_and_isStablyFree_iff Λ M).mp ⟨inferInstance, inferInstance⟩
  have hrank_eq : Module.finrank ℤ M + m * Nat.card G = n * Nat.card G := by
    simpa [Module.finrank_prod, Module.finrank_pi_fintype, hrankΛ] using
      (e.restrictScalars ℤ).finrank_eq
  have hmn : m ≤ n := by nlinarith
  let r : ℕ := n - m
  have hnr : n = m + r := by omega
  refine ⟨m, r, ⟨e.trans (LinearEquiv.funCongrLeft Λ Λ (finCongr hnr.symm))⟩, ?_⟩
  rw [hnr, add_mul] at hrank_eq; omega

/-- **Bass–Jacobinski higher-rank stably free theorem**: for any finite group `G` and any finitely
generated stably free left `MonoidAlgebra ℤ G`-module `M` satisfying
`Nat.card G < Module.finrank ℤ M`, `M` is a free `MonoidAlgebra ℤ G`-module. -/
theorem free_of_isStablyFree_monoidAlgebra_int_of_card_lt_finrank
    {G : Type u} [Group G] [Finite G]
    {M : Type v} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [Module.Finite (MonoidAlgebra ℤ G) M] [Module.IsStablyFree (MonoidAlgebra ℤ G) M]
    (hrank : Nat.card G < Module.finrank ℤ M) : Module.Free (MonoidAlgebra ℤ G) M := by
  obtain ⟨m, r, ⟨e⟩, hfinrank⟩ :=
    exists_prod_fin_equiv_of_isStablyFree_monoidAlgebra_int (G := G) (M := M)
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  exact free_of_prod_fin_equiv_of_hasStableRangeTwo (by nlinarith : 2 ≤ r) e

/-- **Commutative finite group stably free theorem**: for any finite commutative group `G`, every
finitely generated stably free `MonoidAlgebra ℤ G`-module `M` is free without rank restrictions. -/
theorem free_of_isStablyFree_monoidAlgebra_int_of_commGroup {G : Type u} [CommGroup G] [Finite G]
    (M : Type v) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [Module.Finite (MonoidAlgebra ℤ G) M] [Module.IsStablyFree (MonoidAlgebra ℤ G) M] :
    Module.Free (MonoidAlgebra ℤ G) M :=
  free_of_isStablyFree_of_commRing_of_hasStableRangeTwo

/-- **Finite cyclic group stably free theorem**: for any finite cyclic group `G`, every finitely
generated stably free `MonoidAlgebra ℤ G`-module `M` is free without rank restrictions. -/
theorem free_of_isStablyFree_monoidAlgebra_int_of_isCyclic {G : Type u} [Group G] [Finite G]
    [IsCyclic G] (M : Type v) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [Module.Finite (MonoidAlgebra ℤ G) M] [Module.IsStablyFree (MonoidAlgebra ℤ G) M] :
    Module.Free (MonoidAlgebra ℤ G) M := by
  let _ : CommGroup G := IsCyclic.commGroup
  exact free_of_isStablyFree_monoidAlgebra_int_of_commGroup M

end IntegralGroupRing

end Module
