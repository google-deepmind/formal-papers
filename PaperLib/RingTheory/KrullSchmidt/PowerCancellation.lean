module

public import TauCeti.Algebra.Module.StableEquivalent
public import TauCeti.RingTheory.KrullSchmidt.Henselian

import TauCeti.LinearAlgebra.Prod
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Bass Stable Range One, Evans Cancellation, and Power Cancellation

This module develops **Bass stable range one** for semirings and rings, **Evans's cancellation
theorem** for direct summands whose endomorphism rings have stable range one, **power cancellation**
`Mⁿ ≃ₗ[A] Nⁿ → M ≃ₗ[A] N` (`0 < n`) for Noetherian, finite-length, and Henselian modules, and the
equivalence between stable equivalence and isomorphism (together with freeness of finitely generated
stably free modules) over rings whose endomorphism rings have stable range one or satisfy
Krull–Schmidt cancellation.

## Main declarations

- `Ring.HasStableRangeOne`, `Ring.hasStableRangeOne_iff`: Bass's stable range one mixin (`x * a +
  b = 1 → ∃ y, IsUnit (a + y * b)`) and its characterizing equivalence.
- `Ring.HasStableRangeOne.isDedekindFiniteMonoid`, `Ring.HasStableRangeOne.of_ringEquiv`,
  `Ring.hasStableRangeOne_congr`, `Ring.hasStableRangeOne_prod_iff`,
  `Ring.hasStableRangeOne_pi_iff`, `Ring.HasStableRangeOne.of_isLocalRing`,
  `Ring.hasStableRangeOne_quotient_jacobson_iff`, `Ring.hasStableRangeOne_mulOpposite_iff`,
  `Ring.hasStableRangeOne_moduleEndSelf_iff`, `Ring.HasStableRangeOne.of_isArtinianRing`:
  Dedekind-finiteness, isomorphism/product invariance, Jacobson-radical lifting, Vaserstein's
  opposite-ring symmetry, and local/commutative-Artinian instances.
- `Ring.hasStableRangeOne_rat_prod`, `Ring.not_isLocalRing_rat_prod`,
  `Ring.not_hasStableRangeOne_int`: concrete `[Nontrivial]` separation witnesses.
- `LinearEquiv.exists_linearEquiv_isUnit_snd_comp_inr_of_hasStableRangeOne_end`,
  `Module.nonempty_linearEquiv_of_prod_linearEquiv_of_hasStableRangeOne_end`,
  `Module.nonempty_linearEquiv_of_prod_fin_pi_of_hasStableRangeOne_end`: Evans's cancellation
  theorem.
- `Module.exists_sup_eq_and_disjoint_isIndecomposableModule_of_isCompl`,
  `Module.exists_prod_linearEquiv_of_prod_linearEquiv_pi_of_isLocalRing_end`,
  `Module.nonempty_linearEquiv_of_pi_linearEquiv_of_isNoetherian`,
  `Module.nonempty_linearEquiv_of_pi_linearEquiv_of_isFiniteLength`,
  `Module.nonempty_linearEquiv_of_pi_linearEquiv_of_henselianRing`,
  `Module.nonempty_fin_zero_pi_rat_and_isEmpty_linearEquiv`: Azumaya–Noetherian, finite-length, and
  Henselian power cancellation and sharpness at `n = 0`.
- `Module.stableEquivalent_iff_nonempty_linearEquiv_of_hasStableRangeOne_end`,
  `Module.stableEquivalent_iff_nonempty_linearEquiv_of_isLocalRing`,
  `Module.stableEquivalent_iff_nonempty_linearEquiv_of_isArtinianRing`,
  `Module.stableEquivalent_iff_nonempty_linearEquiv_of_henselianRing`,
  `Module.free_of_isStablyFree_of_hasStableRangeOne_end`,
  `Module.free_of_isStablyFree_of_isLocalRing`,
  `Module.free_of_isStablyFree_of_isArtinianRing`,
  `Module.free_of_isStablyFree_of_henselianRing`: stable equivalence rigidity and freeness of
  finitely generated stably free modules.
-/

public section

universe u v w x

namespace Ring

/-! ### Bass stable range one -/

section Semiring

/-- A semiring `R` has **Bass stable range one** if every unimodular left row `(a, b)` (`x * a + b =
1`) can be sheared into a unit of the form `a + y * b` for some `y : R`. -/
class HasStableRangeOne (R : Type u) [Semiring R] : Prop where
  /-- Every relation `x * a + b = 1` admits `y : R` such that `a + y * b` is a unit. -/
  exists_isUnit_add_mul {a b x : R} : x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)

/-- Unfolding characterization of `Ring.HasStableRangeOne`. -/
@[simp, grind =]
lemma hasStableRangeOne_iff {R : Type u} [Semiring R] :
    HasStableRangeOne R ↔ ∀ ⦃a b x : R⦄, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b) :=
  ⟨fun h _ _ _ hab ↦ h.exists_isUnit_add_mul hab, fun h ↦ ⟨fun hab ↦ h hab⟩⟩

namespace HasStableRangeOne

/-- Every semiring of stable range one is Dedekind-finite (`x * a = 1 → a * x = 1`): applying stable
range one to `x * a + 0 = 1` shows that `a` is already a two-sided unit, so its left inverse `x` is
also a right inverse. -/
instance isDedekindFiniteMonoid {R : Type u} [Semiring R] [HasStableRangeOne R] :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {x a} hxa := by
    obtain ⟨y, hy⟩ := HasStableRangeOne.exists_isUnit_add_mul (b := (0 : R)) (by rw [add_zero, hxa])
    rw [mul_zero, add_zero] at hy
    obtain ⟨u, rfl⟩ := hy
    calc (u : R) * x = (u * x) * (u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = u * (x * u) * ↑u⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [hxa, mul_one, Units.mul_inv]

/-- Bass stable range one transfers along a ring isomorphism. -/
theorem of_ringEquiv {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    [HasStableRangeOne R] (e : R ≃+* S) : HasStableRangeOne S where
  exists_isUnit_add_mul {a b x} hab := by
    have hab' : e.symm x * e.symm a + e.symm b = 1 := by
      simpa only [map_add, map_mul, map_one] using congrArg e.symm hab
    obtain ⟨y, hy⟩ := HasStableRangeOne.exists_isUnit_add_mul hab'
    exact ⟨e y, by simpa only [map_add, map_mul, RingEquiv.apply_symm_apply] using hy.map e⟩

end HasStableRangeOne

/-- Ring-isomorphic semirings simultaneously satisfy or fail Bass stable range one. -/
theorem hasStableRangeOne_congr {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (e : R ≃+* S) : HasStableRangeOne R ↔ HasStableRangeOne S :=
  ⟨fun _ ↦ HasStableRangeOne.of_ringEquiv e, fun _ ↦ HasStableRangeOne.of_ringEquiv e.symm⟩

/-- A binary product of semirings has stable range one if and only if both factors do. -/
theorem hasStableRangeOne_prod_iff {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂] :
    HasStableRangeOne (R₁ × R₂) ↔ HasStableRangeOne R₁ ∧ HasStableRangeOne R₂ := by
  refine ⟨fun h ↦ ⟨⟨fun {a b x} hab ↦ ?_⟩, ⟨fun {a b x} hab ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun hab ↦ ?_⟩⟩
  · have hp : (x, (1 : R₂)) * (a, 1) + (b, 0) = 1 := Prod.ext hab (by simp)
    obtain ⟨y, hy⟩ := h.exists_isUnit_add_mul hp
    exact ⟨y.1, (Prod.isUnit_iff.mp hy).1⟩
  · have hp : ((1 : R₁), x) * (1, a) + (0, b) = 1 := Prod.ext (by simp) hab
    obtain ⟨y, hy⟩ := h.exists_isUnit_add_mul hp
    exact ⟨y.2, (Prod.isUnit_iff.mp hy).2⟩
  · obtain ⟨y₁, hy₁⟩ := h₁.exists_isUnit_add_mul (congrArg Prod.fst hab)
    obtain ⟨y₂, hy₂⟩ := h₂.exists_isUnit_add_mul (congrArg Prod.snd hab)
    exact ⟨(y₁, y₂), Prod.isUnit_iff.mpr ⟨hy₁, hy₂⟩⟩

/-- A binary product of semirings with Bass stable range one has Bass stable range one. -/
instance instHasStableRangeOneProd {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂]
    [HasStableRangeOne R₁] [HasStableRangeOne R₂] : HasStableRangeOne (R₁ × R₂) :=
  hasStableRangeOne_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- An arbitrary indexed product of semirings has stable range one if and only if every factor
does. -/
theorem hasStableRangeOne_pi_iff {ι : Type u} {R : ι → Type v} [∀ i, Semiring (R i)] :
    HasStableRangeOne (∀ i, R i) ↔ ∀ i, HasStableRangeOne (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a b x} hab ↦ ?_⟩, fun h ↦ ⟨fun hab ↦ ?_⟩⟩
  · let a' : ∀ j, R j := Function.update 1 i a
    let b' : ∀ j, R j := Function.update 0 i b
    let x' : ∀ j, R j := Function.update 1 i x
    have hp : x' * a' + b' = 1 := by
      ext j; obtain rfl | hij := eq_or_ne j i <;> simp [a', b', x', *]
    obtain ⟨y, hy⟩ := h.exists_isUnit_add_mul hp
    exact ⟨y i, by simpa [a', b'] using (Pi.isUnit_iff.mp hy) i⟩
  · choose y hy using fun i ↦ (h i).exists_isUnit_add_mul (congrFun hab i)
    exact ⟨y, Pi.isUnit_iff.mpr hy⟩

/-- An indexed product of semirings with Bass stable range one has Bass stable range one. -/
instance instHasStableRangeOnePi {ι : Type u} {R : ι → Type v} [∀ i, Semiring (R i)]
    [∀ i, HasStableRangeOne (R i)] : HasStableRangeOne (∀ i, R i) :=
  hasStableRangeOne_pi_iff.mpr inferInstance

/-- Every trivial (subsingleton) semiring has Bass stable range one. -/
instance instHasStableRangeOneSubsingleton {R : Type u} [Semiring R] [Subsingleton R] :
    HasStableRangeOne R where
  exists_isUnit_add_mul {a b _} _ := ⟨0, Subsingleton.elim (1 : R) (a + 0 * b) ▸ isUnit_one⟩

end Semiring

section Ring

namespace HasStableRangeOne

/-- Every (not necessarily commutative) local ring has Bass stable range one: if `x * a + b = 1`,
either `a` is already a unit (`y = 0`) or `x * a` is a nonunit, forcing `b` and hence `a + 1 * b`
to be a unit. -/
instance of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R] :
    HasStableRangeOne R where
  exists_isUnit_add_mul {a b x} hab := by
    by_cases ha : IsUnit a
    · exact ⟨0, by simpa using ha⟩
    · have hb : IsUnit b := (IsLocalRing.isUnit_or_isUnit_of_add_one hab).resolve_left
        fun h ↦ ha (isUnit_of_mul_isUnit_right h)
      exact ⟨1, by rw [one_mul, add_comm]; exact TauCeti.isUnit_add_of_isUnit_of_not_isUnit hb ha⟩

end HasStableRangeOne

/-- A ring `R` has Bass stable range one if and only if its quotient `R ⧸ Ring.jacobson R` modulo
the Jacobson radical has Bass stable range one, because `R →+* R ⧸ Ring.jacobson R` is surjective
and reflects units (`TauCeti.Ring.isLocalHom_mk_jacobson`). -/
theorem hasStableRangeOne_quotient_jacobson_iff {R : Type u} [Ring R] :
    HasStableRangeOne (R ⧸ Ring.jacobson R) ↔ HasStableRangeOne R := by
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  refine ⟨fun h ↦ ⟨fun {a b x} hab ↦ ?_⟩, fun h ↦ ⟨fun {a' b' x'} hab' ↦ ?_⟩⟩
  · obtain ⟨y', hy'⟩ := h.exists_isUnit_add_mul
      (by simpa only [map_add, map_mul, map_one] using congrArg q hab)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    exact ⟨y, isUnit_of_map_unit q (a + y * b) (by simpa only [map_add, map_mul] using hy')⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    have hmem : 1 - (x * a + b) ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_add, map_mul, hab', sub_self]
    obtain ⟨y, hy⟩ := h.exists_isUnit_add_mul (show x * a + (b + (1 - (x * a + b))) = 1 by abel)
    have hq : q (a + y * (b + (1 - (x * a + b)))) = q a + q y * q b := by
      rw [map_add, map_mul, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, add_zero]
    exact ⟨q y, hq ▸ hy.map q⟩

/-- Key algebraic identity for Vaserstein's left-right symmetry of stable range one: if
`a + y * (1 - x * a)` is invertible, then `a + (1 - a * x) * y` is also invertible. -/
private lemma isUnit_add_one_sub_mul_mul_of_isUnit {R : Type u} [Ring R] {a x y : R}
    (hu : IsUnit (a + y * (1 - x * a))) :
    IsUnit (a + (1 - a * x) * y) := by
  obtain ⟨u, hu_eq⟩ := hu
  let v : R := ↑u⁻¹
  have h1 : (a + y * (1 - x * a)) * v = 1 := by simp [v, ← hu_eq]
  have h2 : v * (a + y * (1 - x * a)) = 1 := by simp [v, ← hu_eq]
  have k1 : (a + (1 - a * x) * y) * (1 - x * a) = (1 - a * x) * (a + y * (1 - x * a)) := by
    noncomm_ring
  have k2 : (1 - y * x) * (a + (1 - a * x) * y) = (a + y * (1 - x * a)) * (1 - x * y) := by
    noncomm_ring
  refine isUnit_iff_exists.mpr ⟨x + (1 - x * a) * v * (1 - y * x), ?_, ?_⟩
  · calc (a + (1 - a * x) * y) * (x + (1 - x * a) * v * (1 - y * x))
      _ = (a + (1 - a * x) * y) * x + ((a + (1 - a * x) * y) * (1 - x * a)) * v * (1 - y * x) := by
          noncomm_ring
      _ = (a + (1 - a * x) * y) * x + (1 - a * x) * ((a + y * (1 - x * a)) * v) * (1 - y * x) := by
          rw [k1]; noncomm_ring
      _ = (a + (1 - a * x) * y) * x + (1 - a * x) * 1 * (1 - y * x) := by rw [h1]
      _ = 1 := by noncomm_ring
  · calc (x + (1 - x * a) * v * (1 - y * x)) * (a + (1 - a * x) * y)
      _ = x * (a + (1 - a * x) * y) + (1 - x * a) * v * ((1 - y * x) * (a + (1 - a * x) * y)) := by
          noncomm_ring
      _ = x * (a + (1 - a * x) * y) + (1 - x * a) * (v * (a + y * (1 - x * a))) * (1 - x * y) := by
          rw [k2]; noncomm_ring
      _ = x * (a + (1 - a * x) * y) + (1 - x * a) * 1 * (1 - x * y) := by rw [h2]
      _ = 1 := by noncomm_ring

namespace HasStableRangeOne

/-- **Vaserstein's theorem** (opposite direction): if a ring `R` has left Bass stable range one,
then its opposite ring `Rᵐᵒᵖ` also has Bass stable range one. -/
instance mulOpposite {R : Type u} [Ring R] [HasStableRangeOne R] :
    HasStableRangeOne Rᵐᵒᵖ where
  exists_isUnit_add_mul {a b x} hab := by
    have hab' : a.unop * x.unop + b.unop = 1 := by
      simpa only [← MulOpposite.unop_mul, ← MulOpposite.unop_add, MulOpposite.unop_one] using
        congrArg MulOpposite.unop hab
    obtain ⟨y, hy⟩ := HasStableRangeOne.exists_isUnit_add_mul (R := R)
      (a := a.unop) (b := 1 - x.unop * a.unop) (x := x.unop) (add_sub_cancel _ _)
    have hu : IsUnit (a.unop + b.unop * y) :=
      eq_sub_of_add_eq' hab' ▸ isUnit_add_one_sub_mul_mul_of_isUnit hy
    exact ⟨MulOpposite.op y,
      by simpa only [MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_unop] using hu.op⟩

end HasStableRangeOne

/-- **Vaserstein's symmetry theorem**: a ring `R` has Bass stable range one if and only if its
opposite ring `Rᵐᵒᵖ` has Bass stable range one. -/
theorem hasStableRangeOne_mulOpposite_iff {R : Type u} [Ring R] :
    HasStableRangeOne Rᵐᵒᵖ ↔ HasStableRangeOne R :=
  ⟨fun _ ↦ HasStableRangeOne.of_ringEquiv (RingEquiv.opOp R).symm, fun _ ↦ inferInstance⟩

/-- The endomorphism ring `Module.End R R` of a ring `R` as a left module over itself has Bass
stable range one if and only if `R` has Bass stable range one. -/
theorem hasStableRangeOne_moduleEndSelf_iff {R : Type u} [Ring R] :
    HasStableRangeOne (Module.End R R) ↔ HasStableRangeOne R :=
  (hasStableRangeOne_congr (RingEquiv.moduleEndSelf R)).symm.trans
    hasStableRangeOne_mulOpposite_iff

/-- If a ring `R` has Bass stable range one, its left self-endomorphism ring `Module.End R R` has
Bass stable range one. -/
instance instHasStableRangeOneModuleEndSelf {R : Type u} [Ring R] [HasStableRangeOne R] :
    HasStableRangeOne (Module.End R R) :=
  hasStableRangeOne_moduleEndSelf_iff.mpr inferInstance

namespace HasStableRangeOne

/-- For any (not necessarily commutative) local ring `R`, the endomorphism ring `Module.End R R`
has Bass stable range one. -/
theorem moduleEndSelf_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R] :
    HasStableRangeOne (Module.End R R) :=
  inferInstance

/-- For a commutative ring `R` of stable range one, `Module.End R R` has Bass stable range one. -/
theorem moduleEndSelf_of_commRing {R : Type u} [CommRing R]
    [HasStableRangeOne R] : HasStableRangeOne (Module.End R R) :=
  inferInstance

/-- Every commutative Artinian ring has Bass stable range one: its quotient modulo the Jacobson
radical is a reduced commutative Artinian ring, hence isomorphic to a product of residue fields. -/
instance of_isArtinianRing {R : Type u} [CommRing R] [IsArtinianRing R] :
    HasStableRangeOne R := by
  rw [← hasStableRangeOne_quotient_jacobson_iff]
  have hnil : nilradical (R ⧸ Ring.jacobson R) = ⊥ := by
    rw [nilradical, ← IsArtinianRing.jacobson_eq_radical, Ideal.zero_eq_bot, Ideal.jacobson_bot,
      Ring.jacobson_quotient_jacobson]
  have : IsReduced (R ⧸ Ring.jacobson R) := ⟨fun x hx ↦ Ideal.mem_bot.mp (hnil ▸ hx)⟩
  let _ : ∀ I : MaximalSpectrum (R ⧸ Ring.jacobson R),
      Field ((R ⧸ Ring.jacobson R) ⧸ I.asIdeal) := fun I ↦
    have := I.isMaximal; Ideal.Quotient.field I.asIdeal
  exact HasStableRangeOne.of_ringEquiv
    (IsArtinianRing.equivPi (R ⧸ Ring.jacobson R)).symm.toRingEquiv

end HasStableRangeOne

end Ring

/-! ### Nontrivial separation witnesses for `HasStableRangeOne` -/

/-- The product ring `ℚ × ℚ` has Bass stable range one. -/
theorem hasStableRangeOne_rat_prod : HasStableRangeOne (ℚ × ℚ) :=
  inferInstance

/-- The product ring `ℚ × ℚ` is not a local ring, witnessing that `Ring.HasStableRangeOne` is
strictly broader than `IsLocalRing` on nontrivial commutative rings. -/
theorem not_isLocalRing_rat_prod : ¬ IsLocalRing (ℚ × ℚ) := by
  intro hloc
  have hsum : IsUnit (((1 : ℚ), (0 : ℚ)) + (0, 1)) := by
    have h1 : ((1 : ℚ), (0 : ℚ)) + (0, 1) = 1 := Prod.ext (add_zero 1) (zero_add 1)
    exact h1.symm ▸ isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hu | hu
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu).2
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu).1

/-- The ring of integers `ℤ` does not have Bass stable range one: `3 * 2 + (-5) = 1`, yet
`2 - 5 * y ≠ ±1` for every `y : ℤ`. -/
theorem not_hasStableRangeOne_int : ¬ HasStableRangeOne ℤ := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_isUnit_add_mul (show (3 : ℤ) * 2 + (-5) = 1 by omega)
  rcases Int.isUnit_iff.mp hy with h1 | h1 <;> omega

end Ring

/-! ### Evans's cancellation theorem -/

section EvansCancellation

variable {A : Type u} [Semiring A]
variable {M : Type v} [AddCommMonoid M] [Module A M]
variable {N : Type w} [AddCommMonoid N] [Module A N]
variable {P : Type x} [AddCommGroup P] [Module A P]

/-- **Block shearing via Bass stable range one (Evans).** If `Module.End A P` has Bass stable range
one and `e : (M × P) ≃ₗ[A] (N × P)`, shearing the target by `(LinearEquiv.refl A N).skewProd
(LinearEquiv.refl A P) (y ∘ₗ c')` produces a linear equivalence `(M × P) ≃ₗ[A] (N × P)` whose
lower-right block `P →ₗ[A] P` is invertible. -/
theorem _root_.LinearEquiv.exists_linearEquiv_isUnit_snd_comp_inr_of_hasStableRangeOne_end
    [Ring.HasStableRangeOne (Module.End A P)] (e : (M × P) ≃ₗ[A] (N × P)) :
    ∃ e₁ : (M × P) ≃ₗ[A] (N × P), IsUnit
      ((LinearMap.snd A N P).comp
        ((e₁ : (M × P) →ₗ[A] (N × P)).comp (LinearMap.inr A M P))) := by
  let b : P →ₗ[A] N := (LinearMap.fst A N P).comp ((e : (M × P) →ₗ[A] (N × P)).comp (.inr A M P))
  let d : Module.End A P :=
    (LinearMap.snd A N P).comp ((e : (M × P) →ₗ[A] (N × P)).comp (.inr A M P))
  let c' : N →ₗ[A] P :=
    (LinearMap.snd A M P).comp ((e.symm : (N × P) →ₗ[A] (M × P)).comp (.inl A N P))
  let d' : Module.End A P :=
    (LinearMap.snd A M P).comp ((e.symm : (N × P) →ₗ[A] (M × P)).comp (.inr A N P))
  have hinv : d' * d + c'.comp b = 1 := by
    ext p
    have he : e (0, p) = (b p, d p) := by simp [b, d]
    simp only [c', d', mul_apply_eq_comp, LinearMap.add_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.snd_apply,
      one_apply_eq_self]
    rw [add_comm, ← Prod.snd_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, ← he,
      e.symm_apply_apply]
  obtain ⟨y, hy⟩ := Ring.HasStableRangeOne.exists_isUnit_add_mul hinv
  refine ⟨e.trans ((LinearEquiv.refl A N).skewProd (LinearEquiv.refl A P) (y.comp c')), ?_⟩
  convert hy using 1
  ext p; simp [b, d, LinearMap.add_apply]

namespace Module

/-- **Evans's cancellation theorem.** If the endomorphism ring `Module.End A P` has Bass stable
range one, then any linear equivalence `(M × P) ≃ₗ[A] (N × P)` cancels to a linear equivalence
`M ≃ₗ[A] N`. Neither `M` nor `N` needs additive inverses or finiteness hypotheses. -/
theorem nonempty_linearEquiv_of_prod_linearEquiv_of_hasStableRangeOne_end
    [Ring.HasStableRangeOne (Module.End A P)]
    (h : Nonempty ((M × P) ≃ₗ[A] (N × P))) : Nonempty (M ≃ₗ[A] N) :=
  have ⟨e₁, he₁⟩ := h.some.exists_linearEquiv_isUnit_snd_comp_inr_of_hasStableRangeOne_end
  e₁.nonempty_linearEquiv_of_isUnit_snd_comp_inr he₁

/-- Iterated Evans cancellation: if `Module.End A P` has Bass stable range one, a finite power
`Fin n → P` cancels from `(M × (Fin n → P)) ≃ₗ[A] (N × (Fin n → P))` for every `n : ℕ`. -/
theorem nonempty_linearEquiv_of_prod_fin_pi_of_hasStableRangeOne_end
    [Ring.HasStableRangeOne (Module.End A P)] :
    ∀ {n : ℕ}, Nonempty ((M × (Fin n → P)) ≃ₗ[A] (N × (Fin n → P))) → Nonempty (M ≃ₗ[A] N)
  | 0, ⟨e⟩ => ⟨(LinearEquiv.prodUnique.symm.trans e).trans LinearEquiv.prodUnique⟩
  | n + 1, ⟨e⟩ => by
    let sM : (M × (Fin (n + 1) → P)) ≃ₗ[A] ((M × (Fin n → P)) × P) :=
      ((LinearEquiv.refl A M).prodCongr (LinearEquiv.piFinSnoc A (fun _ ↦ P))).trans
        (LinearEquiv.prodAssoc A M (Fin n → P) P).symm
    let sN : (N × (Fin (n + 1) → P)) ≃ₗ[A] ((N × (Fin n → P)) × P) :=
      ((LinearEquiv.refl A N).prodCongr (LinearEquiv.piFinSnoc A (fun _ ↦ P))).trans
        (LinearEquiv.prodAssoc A N (Fin n → P) P).symm
    obtain ⟨e'⟩ := nonempty_linearEquiv_of_prod_linearEquiv_of_hasStableRangeOne_end
      ⟨sM.symm.trans (e.trans sN)⟩
    exact nonempty_linearEquiv_of_prod_fin_pi_of_hasStableRangeOne_end ⟨e'⟩

end Module

end EvansCancellation

/-! ### Power cancellation for modules -/

namespace Module

private def piProdLinearEquiv {A : Type u} [Semiring A] (ι : Type*)
    (M₁ : Type v) (M₂ : Type w) [AddCommMonoid M₁] [Module A M₁]
    [AddCommMonoid M₂] [Module A M₂] :
    (ι → M₁ × M₂) ≃ₗ[A] (ι → M₁) × (ι → M₂) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def linearEquivOfSubsingleton {A : Type u} [Semiring A] (M₁ : Type v) (M₂ : Type w)
    [AddCommMonoid M₁] [Module A M₁] [AddCommMonoid M₂] [Module A M₂]
    [Subsingleton M₁] [Subsingleton M₂] : M₁ ≃ₗ[A] M₂ where
  toFun := 0
  invFun := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _

section PowerCancellation

variable {A : Type u} [Ring A]

/-- In a Noetherian module `M`, every nonzero direct summand `Q` (`IsCompl Q K`, `Q ≠ ⊥`) splits as
an internal direct sum `Q₁ ⊔ Q₂ = Q` (`Disjoint Q₁ Q₂`) where `Q₁` is indecomposable. -/
theorem exists_sup_eq_and_disjoint_isIndecomposableModule_of_isCompl
    {M : Type v} [AddCommGroup M] [Module A M] [IsNoetherian A M]
    {Q K : Submodule A M} (hQK : IsCompl Q K) (hQ : Q ≠ ⊥) :
    ∃ Q₁ Q₂ : Submodule A M, Q₁ ⊔ Q₂ = Q ∧ Disjoint Q₁ Q₂ ∧
      TauCeti.IsIndecomposableModule A Q₁ := by
  induction K using WellFoundedGT.induction generalizing Q with
  | ind K ih =>
  by_cases hind : TauCeti.IsIndecomposableModule A Q
  · exact ⟨Q, ⊥, sup_bot_eq Q, disjoint_bot_right, hind⟩
  obtain ⟨R₁, R₂, hR₁, hR₂, hd, hs⟩ := TauCeti.exists_lt_lt_of_not_isIndecomposableModule hQ hind
  have hR₁0 : R₁ ≠ ⊥ := fun h ↦ hR₂.ne (by rw [← hs, h, bot_sup_eq])
  have hR₂0 : R₂ ≠ ⊥ := fun h ↦ hR₁.ne (by rw [← hs, h, sup_bot_eq])
  have hcompl₁ : IsCompl R₁ (K ⊔ R₂) :=
    ⟨by rw [sup_comm]; exact hd.disjoint_sup_right_of_disjoint_sup_left (hs ▸ hQK.disjoint),
      codisjoint_iff.mpr (by rw [← hQK.sup_eq_top, ← hs]; ac_rfl)⟩
  have hlt₂ : K < K ⊔ R₂ :=
    left_lt_sup.mpr fun h ↦ hR₂0 ((hQK.disjoint.mono_left hR₂.le).eq_bot_of_le h)
  obtain ⟨Q₁, Q₂', hsup', hdisj', hind₁⟩ := ih (K ⊔ R₂) hlt₂ hcompl₁ hR₁0
  exact ⟨Q₁, Q₂' ⊔ R₂, by rw [← sup_assoc, hsup', hs],
    hdisj'.disjoint_sup_right_of_disjoint_sup_left (by rwa [hsup']), hind₁⟩

/-- If a module `P` with local endomorphism ring `Module.End A P` is a direct summand of a finite
product `Fin n → N`, then `P` embeds as a direct summand of a single factor `N`: decomposing `id_P`
across the `n` coordinate projections in the local ring `Module.End A P` yields an invertible
round-trip through one coordinate. -/
theorem exists_prod_linearEquiv_of_prod_linearEquiv_pi_of_isLocalRing_end
    {P : Type v} {S : Type w} {N : Type x}
    [AddCommGroup P] [Module A P] [IsLocalRing (Module.End A P)]
    [AddCommGroup S] [Module A S] [AddCommGroup N] [Module A N]
    {n : ℕ} (e : (P × S) ≃ₗ[A] (Fin n → N)) :
    ∃ N' : Submodule A N, Nonempty (N ≃ₗ[A] (P × N')) := by
  let ι : P →ₗ[A] Fin n → N := e.toLinearMap ∘ₗ LinearMap.inl A P S
  let π : (Fin n → N) →ₗ[A] P := LinearMap.fst A P S ∘ₗ e.symm.toLinearMap
  have hsum : ∑ i : Fin n, (π ∘ₗ LinearMap.single A (fun _ : Fin n ↦ N) i) ∘ₗ
      (LinearMap.proj i ∘ₗ ι) = (1 : Module.End A P) := by
    ext p
    have hsingle : ∑ i : Fin n, LinearMap.single A (fun _ : Fin n ↦ N) i (ι p i) = ι p := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      one_apply_eq_self, ← map_sum, hsingle] using (by simp [ι, π] : π (ι p) = p)
  obtain ⟨i, -, hunit⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ)
    (hsum.symm ▸ isUnit_one)
  let f : P →ₗ[A] N := LinearMap.proj i ∘ₗ ι
  let g : N →ₗ[A] P := π ∘ₗ LinearMap.single A (fun _ : Fin n ↦ N) i
  let u : P ≃ₗ[A] P := LinearEquiv.ofBijective (g ∘ₗ f) ((Module.End.isUnit_iff _).mp hunit)
  let r : N →ₗ[A] P := u.symm.toLinearMap ∘ₗ g
  have hrf : Function.LeftInverse r f := fun p ↦ u.symm_apply_apply p
  let proj : N →ₗ[A] LinearMap.range f := f.rangeRestrict ∘ₗ r
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker proj) :=
    LinearMap.isCompl_of_proj fun ⟨_, p, rfl⟩ ↦
      Subtype.ext (by simpa [proj] using congrArg f (hrf p))
  exact ⟨LinearMap.ker proj, ⟨(Submodule.prodEquivOfIsCompl _ _ hcompl).symm.trans
    ((LinearEquiv.ofInjective f hrf.injective).symm.prodCongr (LinearEquiv.refl A _))⟩⟩

/-- **Azumaya–Noetherian power cancellation.** Let `M` be a Noetherian `A`-module such that every
indecomposable direct summand `Q` of `M` has a local endomorphism ring, and let `N` be an arbitrary
`A`-module (with no finiteness assumptions on `N`). For every positive exponent `0 < n`, an
isomorphism `(Fin n → M) ≃ₗ[A] (Fin n → N)` induces an isomorphism `M ≃ₗ[A] N`. -/
theorem nonempty_linearEquiv_of_pi_linearEquiv_of_isNoetherian
    {M : Type v} {N : Type w} [AddCommGroup M] [Module A M] [IsNoetherian A M]
    (hM : ∀ Q K : Submodule A M, IsCompl Q K → TauCeti.IsIndecomposableModule A Q →
      IsLocalRing (Module.End A Q))
    [AddCommGroup N] [Module A N] {n : ℕ} (hn : 0 < n)
    (h : Nonempty ((Fin n → M) ≃ₗ[A] (Fin n → N))) : Nonempty (M ≃ₗ[A] N) := by
  suffices H : ∀ K Q : Submodule A M, IsCompl Q K →
      ∀ (N' : Type (max w v)) [AddCommGroup N'] [Module A N'],
        Nonempty ((Fin n → Q) ≃ₗ[A] (Fin n → N')) → Nonempty (Q ≃ₗ[A] N') by
    obtain ⟨e⟩ := h
    let eQ : (⊤ : Submodule A M) ≃ₗ[A] M := Submodule.topEquiv
    let eN : ULift.{max w v} N ≃ₗ[A] N := ULift.moduleEquiv
    obtain ⟨g⟩ := H ⊥ ⊤ isCompl_top_bot (ULift.{max w v} N)
      ⟨(LinearEquiv.piCongrRight fun _ ↦ eQ).trans
        (e.trans (LinearEquiv.piCongrRight fun _ ↦ eN).symm)⟩
    exact ⟨eQ.symm.trans (g.trans eN)⟩
  intro K
  induction K using WellFoundedGT.induction with
  | ind K ih =>
  intro Q hQK N' _ _ ⟨e⟩
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have : Subsingleton (Fin (k + 1) → N') := e.symm.toEquiv.subsingleton
    have : Subsingleton N' :=
      ⟨fun x y ↦ congrFun (Subsingleton.elim (fun _ : Fin (k + 1) ↦ x) (fun _ ↦ y)) 0⟩
    exact ⟨linearEquivOfSubsingleton (⊥ : Submodule A M) N'⟩
  obtain ⟨Q₁, Q₂, hsup, hdisj, hind₁⟩ :=
    exists_sup_eq_and_disjoint_isIndecomposableModule_of_isCompl hQK hQ
  have hcompl₁ : IsCompl Q₁ (K ⊔ Q₂) :=
    ⟨by rw [sup_comm]; exact hdisj.disjoint_sup_right_of_disjoint_sup_left (hsup ▸ hQK.disjoint),
      codisjoint_iff.mpr (by rw [← hQK.sup_eq_top, ← hsup]; ac_rfl)⟩
  have hcompl₂ : IsCompl Q₂ (K ⊔ Q₁) := by
    refine ⟨?_, codisjoint_iff.mpr (by rw [← hQK.sup_eq_top, ← hsup]; ac_rfl)⟩
    rw [sup_comm]
    exact hdisj.symm.disjoint_sup_right_of_disjoint_sup_left <| by
      rw [sup_comm, hsup]
      exact hQK.disjoint
  have hQ₁0 : Q₁ ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hind₁.nontrivial
  have hlt₁ : K < K ⊔ Q₁ :=
    left_lt_sup.mpr fun hle ↦ hQ₁0 ((hQK.disjoint.mono_left (hsup ▸ le_sup_left)).eq_bot_of_le hle)
  have : IsLocalRing (Module.End A Q₁) := hM Q₁ (K ⊔ Q₂) hcompl₁ hind₁
  have hinj : Function.Injective (Q₁.subtype.coprod Q₂.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range] <;> simp [hdisj]
  let eQ : (Q₁ × Q₂) ≃ₗ[A] Q := (LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_coprod, Submodule.range_subtype,
      Submodule.range_subtype, hsup]))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let eLeft : ((Fin (k + 1) → Q₁) × (Fin (k + 1) → Q₂)) ≃ₗ[A] (Fin (k + 1) → Q) :=
    (piProdLinearEquiv (Fin (k + 1)) Q₁ Q₂).symm.trans (LinearEquiv.piCongrRight fun _ ↦ eQ)
  let eSnoc : (Q₁ × (Fin k → Q₁)) ≃ₗ[A] (Fin (k + 1) → Q₁) :=
    (LinearEquiv.prodComm A Q₁ (Fin k → Q₁)).trans
      (LinearEquiv.piFinSnoc A (fun _ ↦ Q₁)).symm
  let eSingle : (Q₁ × ((Fin k → Q₁) × (Fin (k + 1) → Q₂))) ≃ₗ[A] (Fin (k + 1) → N') :=
    (LinearEquiv.prodAssoc A Q₁ (Fin k → Q₁) (Fin (k + 1) → Q₂)).symm.trans <|
      (eSnoc.prodCongr (LinearEquiv.refl A (Fin (k + 1) → Q₂))).trans (eLeft.trans e)
  obtain ⟨N'', ⟨eN'⟩⟩ :=
    exists_prod_linearEquiv_of_prod_linearEquiv_pi_of_isLocalRing_end eSingle
  let eRight : ((Fin (k + 1) → N'') × (Fin (k + 1) → Q₁)) ≃ₗ[A] (Fin (k + 1) → N') :=
    (LinearEquiv.prodComm A _ _).trans <|
      (piProdLinearEquiv (Fin (k + 1)) Q₁ N'').symm.trans
        (LinearEquiv.piCongrRight fun _ ↦ eN'.symm)
  obtain ⟨eCancel⟩ := nonempty_linearEquiv_of_prod_fin_pi_of_hasStableRangeOne_end
    ⟨((LinearEquiv.prodComm A _ _).trans eLeft).trans (e.trans eRight.symm)⟩
  obtain ⟨eQ₂⟩ := ih (K ⊔ Q₁) hlt₁ Q₂ hcompl₂ N'' ⟨eCancel⟩
  exact ⟨eQ.symm.trans (((LinearEquiv.refl A Q₁).prodCongr eQ₂).trans eN'.symm)⟩

/-- **Power cancellation for modules of finite length.** If `M` has finite length over `A` and
`0 < n`, any linear equivalence `(Fin n → M) ≃ₗ[A] (Fin n → N)` induces `M ≃ₗ[A] N`, with no
finiteness assumptions placed on `N`. -/
theorem nonempty_linearEquiv_of_pi_linearEquiv_of_isFiniteLength
    {M : Type v} {N : Type w} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (hM : IsFiniteLength A M) {n : ℕ} (hn : 0 < n)
    (h : Nonempty ((Fin n → M) ≃ₗ[A] (Fin n → N))) : Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
  refine nonempty_linearEquiv_of_pi_linearEquiv_of_isNoetherian (fun Q _ _ hQ ↦ ?_) hn h
  exact TauCeti.isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) hQ

end PowerCancellation

/-- **Power cancellation over a Henselian Noetherian local ring.** Let `R` be a Henselian
Noetherian local ring and `A` an `R`-algebra. If `M` is an `A`-module finitely generated over `R`
and `0 < n`, any linear equivalence `(Fin n → M) ≃ₗ[A] (Fin n → N)` of `A`-modules induces
`M ≃ₗ[A] N`, with no finiteness assumptions placed on `N`. -/
theorem nonempty_linearEquiv_of_pi_linearEquiv_of_henselianRing
    (R : Type*) [CommRing R] [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsNoetherianRing R] {A : Type u} [Ring A] [Algebra R A]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Finite R M] [AddCommGroup N] [Module A N] {n : ℕ} (hn : 0 < n)
    (h : Nonempty ((Fin n → M) ≃ₗ[A] (Fin n → N))) : Nonempty (M ≃ₗ[A] N) := by
  have : IsNoetherian A M := isNoetherian_of_tower R inferInstance
  refine nonempty_linearEquiv_of_pi_linearEquiv_of_isNoetherian (fun Q _ _ hQ ↦ ?_) hn h
  have : Module.Finite R Q := .of_injective (Q.subtype.restrictScalars R) Subtype.val_injective
  exact TauCeti.isLocalRing_end_of_isIndecomposable_of_henselianRing R hQ

/-- Sharpness of the `0 < n` positivity guard in power cancellation: at `n = 0`, the `0`-fold
products `Fin 0 → ℚ` and `Fin 0 → (ℚ × ℚ)` are linearly isomorphic, whereas `ℚ` and `ℚ × ℚ` admit
no `ℚ`-linear equivalence. -/
theorem nonempty_fin_zero_pi_rat_and_isEmpty_linearEquiv :
    Nonempty ((Fin 0 → ℚ) ≃ₗ[ℚ] (Fin 0 → (ℚ × ℚ))) ∧ IsEmpty (ℚ ≃ₗ[ℚ] (ℚ × ℚ)) := by
  refine ⟨⟨linearEquivOfSubsingleton (Fin 0 → ℚ) (Fin 0 → (ℚ × ℚ))⟩, ⟨fun e ↦ ?_⟩⟩
  have hrank := e.finrank_eq
  simp [Module.finrank_prod, Module.finrank_self] at hrank

/-! ### Stable equivalence rigidity and stably free modules -/

section StableEquivalence

/-- Over a ring `R` whose endomorphism ring `Module.End R R` has Bass stable range one, two
`R`-modules `P` and `Q` are stably equivalent if and only if they are linearly isomorphic. -/
theorem stableEquivalent_iff_nonempty_linearEquiv_of_hasStableRangeOne_end
    {R : Type u} [Ring R] [Ring.HasStableRangeOne (Module.End R R)]
    {P : Type v} {Q : Type w} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] :
    TauCeti.StableEquivalent R P Q ↔ Nonempty (P ≃ₗ[R] Q) := by
  rw [TauCeti.stableEquivalent_iff]
  exact ⟨fun ⟨_, h⟩ ↦ nonempty_linearEquiv_of_prod_fin_pi_of_hasStableRangeOne_end h,
    fun ⟨e⟩ ↦ ⟨0, ⟨e.prodCongr (LinearEquiv.refl R _)⟩⟩⟩

/-- Over a (not necessarily commutative) local ring `R`, stable equivalence of `R`-modules
coincides with linear isomorphism. -/
theorem stableEquivalent_iff_nonempty_linearEquiv_of_isLocalRing
    {R : Type u} [Ring R] [IsLocalRing R]
    {P : Type v} {Q : Type w} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] :
    TauCeti.StableEquivalent R P Q ↔ Nonempty (P ≃ₗ[R] Q) :=
  stableEquivalent_iff_nonempty_linearEquiv_of_hasStableRangeOne_end

/-- Over a left Artinian ring `R`, stable equivalence of `R`-modules coincides with linear
isomorphism: by Hopkins–Levitzki `Fin n → R` has finite length over `R`, hence cancels by
`TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength`. -/
theorem stableEquivalent_iff_nonempty_linearEquiv_of_isArtinianRing
    {R : Type u} [Ring R] [IsArtinianRing R]
    {P : Type v} {Q : Type w} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] :
    TauCeti.StableEquivalent R P Q ↔ Nonempty (P ≃ₗ[R] Q) := by
  rw [TauCeti.stableEquivalent_iff]
  exact ⟨fun ⟨n, h⟩ ↦ TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength
    (TauCeti.isFiniteLength_of_finite R (Fin n → R)) h,
    fun ⟨e⟩ ↦ ⟨0, ⟨e.prodCongr (LinearEquiv.refl R _)⟩⟩⟩

/-- Let `R` be a Henselian Noetherian local ring and `A` an `R`-algebra that is finitely generated
as an `R`-module. Then stable equivalence of `A`-modules coincides with `A`-linear isomorphism. -/
theorem stableEquivalent_iff_nonempty_linearEquiv_of_henselianRing
    (R : Type*) [CommRing R] [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsNoetherianRing R] {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]
    {P : Type v} {Q : Type w} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] :
    TauCeti.StableEquivalent A P Q ↔ Nonempty (P ≃ₗ[A] Q) := by
  rw [TauCeti.stableEquivalent_iff]
  exact ⟨fun ⟨_, h⟩ ↦ TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_henselianRing R h,
    fun ⟨e⟩ ↦ ⟨0, ⟨e.prodCongr (LinearEquiv.refl A _)⟩⟩⟩

/-- Helper reducing a finite free equivalence `(M × (Fin n → R)) ≃ₗ[R] (Fin m → R)` to freeness of
`M` whenever a single free factor `R` cancels from binary products of `R`-modules. -/
private theorem free_of_prod_fin_equiv_fin {R : Type u} [Ring R]
    (hcancel : ∀ (X : Type (max u v)) (Y : Type u) [AddCommGroup X] [Module R X]
      [AddCommGroup Y] [Module R Y],
      Nonempty ((X × R) ≃ₗ[R] (Y × R)) → Nonempty (X ≃ₗ[R] Y))
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsStablyFree R M] :
    Module.Free R M := by
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R M
  let eN : N ≃ₗ[R] (Fin _ → R) :=
    (Module.Free.chooseBasis R N).equivFun.trans
      (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let eMN : (M × N) ≃ₗ[R] (Fin _ → R) :=
    (Module.Free.chooseBasis R (M × N)).equivFun.trans
      (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let M' := ULift.{u} M
  have eInit : (M' × (Fin _ → R)) ≃ₗ[R] (Fin _ → R) :=
    (ULift.moduleEquiv.prodCongr eN.symm).trans eMN
  suffices H : ∀ (n m : ℕ), Nonempty ((M' × (Fin n → R)) ≃ₗ[R] (Fin m → R)) →
      ∃ k : ℕ, Nonempty (M' ≃ₗ[R] (Fin k → R)) by
    obtain ⟨k, ⟨ek⟩⟩ := H _ _ ⟨eInit⟩
    exact Module.Free.of_equiv (ULift.moduleEquiv.symm.trans ek).symm
  intro n
  induction n with
  | zero => exact fun m ⟨e⟩ ↦ ⟨m, ⟨LinearEquiv.prodUnique.symm.trans e⟩⟩
  | succ n ih =>
    intro m ⟨e⟩
    cases m with
    | zero =>
      have : Subsingleton (M' × (Fin (n + 1) → R)) := e.toEquiv.subsingleton
      have : Subsingleton M' :=
        ⟨fun x₁ x₂ ↦ congrArg Prod.fst
          (Subsingleton.elim (x₁, (0 : Fin (n + 1) → R)) (x₂, 0))⟩
      exact ⟨0, ⟨linearEquivOfSubsingleton M' (Fin 0 → R)⟩⟩
    | succ m =>
      let sL : (M' × (Fin (n + 1) → R)) ≃ₗ[R] ((M' × (Fin n → R)) × R) :=
        ((LinearEquiv.refl R M').prodCongr (LinearEquiv.piFinSnoc R (fun _ ↦ R))).trans
          (LinearEquiv.prodAssoc R M' (Fin n → R) R).symm
      obtain ⟨e'⟩ := hcancel (M' × (Fin n → R)) (Fin m → R)
        ⟨sL.symm.trans (e.trans (LinearEquiv.piFinSnoc R (fun _ ↦ R)))⟩
      exact ih m ⟨e'⟩

/-- **Finitely generated stably free modules are free under Bass stable range one.** If
`Module.End R R` has Bass stable range one (equivalently, `Ring.HasStableRangeOne R`), then every
finitely generated stably free `R`-module is free. -/
theorem free_of_isStablyFree_of_hasStableRangeOne_end
    {R : Type u} [Ring R] [Ring.HasStableRangeOne (Module.End R R)]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsStablyFree R M] :
    Module.Free R M :=
  free_of_prod_fin_equiv_fin fun _ _ _ _ _ _ h ↦
    nonempty_linearEquiv_of_prod_linearEquiv_of_hasStableRangeOne_end h

/-- Every finitely generated stably free module over a (not necessarily commutative) local ring is
free. -/
theorem free_of_isStablyFree_of_isLocalRing
    {R : Type u} [Ring R] [IsLocalRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsStablyFree R M] :
    Module.Free R M :=
  free_of_isStablyFree_of_hasStableRangeOne_end

/-- Every finitely generated stably free module over a left Artinian ring is free. -/
theorem free_of_isStablyFree_of_isArtinianRing
    {R : Type u} [Ring R] [IsArtinianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsStablyFree R M] :
    Module.Free R M :=
  free_of_prod_fin_equiv_fin fun _ _ _ _ _ _ h ↦
    TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength
      (TauCeti.isFiniteLength_of_finite R R) h

/-- Let `R` be a Henselian Noetherian local ring and `A` an `R`-algebra that is finitely generated
as an `R`-module. Then every finitely generated stably free `A`-module is free. -/
theorem free_of_isStablyFree_of_henselianRing
    (R : Type*) [CommRing R] [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsNoetherianRing R] {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]
    {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.IsStablyFree A M] :
    Module.Free A M :=
  free_of_prod_fin_equiv_fin fun _ _ _ _ _ _ h ↦
    TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_henselianRing R h

end StableEquivalence

end Module
