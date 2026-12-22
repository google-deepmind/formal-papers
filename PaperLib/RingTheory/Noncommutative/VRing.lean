module

public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import PaperLib.RingTheory.SimpleModule.GVRing
public import PaperLib.Topology.Separation.PSpace

import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# Left V-Rings, Matrix Von Neumann Regularity, and Left Full Linear Rings

Let `R` be an associative unital ring. Following Michler–Villamayor (1973), McCoy (1948),
Faith (1967), Goodearl (1991), and Lam (1999), this module develops:

* **Left V-rings (`PaperLib.RingTheory.Noncommutative.IsLeftVRing`)**: rings whose simple left
  modules are injective, with ring-equivalence invariance
  (`PaperLib.RingTheory.Noncommutative.RingEquiv.isLeftVRing_iff`), semisimple and division-ring
  instances, the `Ring.IsLeftGVRing` bridge and `ℤ` counterexample, Michler–Villamayor's left-ideal
  radical identity (`PaperLib.RingTheory.Noncommutative.IsLeftVRing.ideal_jacobson_eq_self`,
  `PaperLib.RingTheory.Noncommutative.IsLeftVRing.jacobson_eq_bot`), and equivalence with left
  GV-rings when `TauCeti.socle R R = ⊥`.
* **Von Neumann regularity of finite matrix rings
  (`PaperLib.RingTheory.Noncommutative.Matrix.instIsVonNeumannRegular`)**: opposite ring permanence,
  McCoy's lemma (`PaperLib.RingTheory.Noncommutative.mul_add_mul_one_sub_eq`,
  `PaperLib.RingTheory.Noncommutative.exists_mul_self_of_sub_mul_self`), `2 × 2` entry clearing,
  `2 ^ r × 2 ^ r` block recursion, and zero-padding descent
  (`PaperLib.RingTheory.Noncommutative.Matrix.isVonNeumannRegular_of_embedding`).
* **Regular socle two-sidedness and left full linear rings
  (`PaperLib.RingTheory.Noncommutative.IsLeftFullLinear`)**:
  `Ideal.IsTwoSided (TauCeti.socle R R)`, socle vanishing on non-semisimple simple rings, and von
  Neumann regularity, left self-injectivity, and nonvanishing regular socles of left full linear
  rings `R ≃+* (Module.End D V)ᵐᵒᵖ` and endomorphism rings `Module.End D V`.

## Main declarations

- `PaperLib.RingTheory.Noncommutative.IsLeftVRing`,
  `PaperLib.RingTheory.Noncommutative.RingEquiv.isLeftVRing_iff`,
  `PaperLib.RingTheory.Noncommutative.IsLeftVRing.ideal_jacobson_eq_self`,
  `PaperLib.RingTheory.Noncommutative.IsLeftVRing.jacobson_eq_bot`,
  `PaperLib.RingTheory.Noncommutative.isLeftVRing_iff_isLeftGVRing_of_socle_eq_bot`.
- `PaperLib.RingTheory.Noncommutative.MulOpposite.instIsVonNeumannRegular`,
  `PaperLib.RingTheory.Noncommutative.mul_add_mul_one_sub_eq`,
  `PaperLib.RingTheory.Noncommutative.Matrix.isVonNeumannRegular_fin_two`,
  `PaperLib.RingTheory.Noncommutative.Matrix.instIsVonNeumannRegular`.
- `PaperLib.RingTheory.Noncommutative.instIsTwoSidedSocleSelf`,
  `PaperLib.RingTheory.Noncommutative.socle_self_eq_bot_of_isSimpleRing`,
  `PaperLib.RingTheory.Noncommutative.IsLeftFullLinear`,
  `PaperLib.RingTheory.Noncommutative.DivisionRing.isLeftFullLinear`,
  `PaperLib.RingTheory.Noncommutative.Module.End.instIsLeftSelfInjectiveOp`,
  `PaperLib.RingTheory.Noncommutative.Module.End.socle_self_ne_bot`,
  `PaperLib.RingTheory.Noncommutative.Module.End.socle_op_self_ne_bot`,
  `PaperLib.RingTheory.Noncommutative.IsLeftFullLinear.isVonNeumannRegular`,
  `PaperLib.RingTheory.Noncommutative.IsLeftFullLinear.isLeftSelfInjective`,
  `PaperLib.RingTheory.Noncommutative.IsLeftFullLinear.socle_ne_bot`,
  `PaperLib.RingTheory.Noncommutative.not_isLeftFullLinear_of_socle_eq_bot`,
  `PaperLib.RingTheory.Noncommutative.isEmpty_ringEquiv_moduleEnd_of_socle_eq_bot`.

## References

- G. O. Michler and O. E. Villamayor, "On rings whose simple modules are injective",
  *J. Algebra* (1973), `doi:10.1016/0021-8693(73)90088-4`.
- N. H. McCoy, *Rings and Ideals*, Mathematical Association of America, 1948,
  `doi:10.5948/9781614440086`.
- C. Faith, *Lectures on Injective Modules and Quotient Rings*, Springer-Verlag, Berlin, 1967,
  `doi:10.1007/bfb0074319`.
- K. R. Goodearl, *Von Neumann Regular Rings*, 2nd ed., Krieger Publishing, 1991.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**,
  Springer, New York, 1999, `doi:10.1007/978-1-4612-0525-8`.
* Frank Murphy-Hernandez, Francisco Raggi, José Ríos, *Matricial Closure*, arXiv:1805.03299
  (2018) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.RingTheory.Noncommutative

universe u v w

/-! ### 1. Left V-Rings and Michler–Villamayor Radical Vanishing -/

/-- A ring `R` in universe `u` is a *left V-ring* (after Villamayor) if every simple left `R`-module
in `Type u` is injective over `R`. -/
class IsLeftVRing (R : Type u) [Ring R] : Prop where
  /-- Every simple left `R`-module in `Type u` is an injective `R`-module. -/
  injective_of_isSimpleModule :
    ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S], Module.Injective R S

/-- Characterization of `IsLeftVRing` in terms of simple-module injectivity. -/
@[grind =]
theorem isLeftVRing_iff {R : Type u} [Ring R] :
    IsLeftVRing R ↔
      ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S], Module.Injective R S :=
  ⟨fun h ↦ h.injective_of_isSimpleModule, fun h ↦ ⟨h⟩⟩

/-- Explicit propositional equality unfolding `IsLeftVRing`. -/
theorem isLeftVRing_def {R : Type u} [Ring R] :
    IsLeftVRing R =
      ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S], Module.Injective R S :=
  propext isLeftVRing_iff

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A ring equivalence `e : R ≃+* S` transports `IsLeftVRing` from `R` to `S` across arbitrary
universes. -/
theorem RingEquiv.isLeftVRing {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) (hR : IsLeftVRing R) : IsLeftVRing S := by
  refine ⟨fun N _ _ _ ↦ ?_⟩
  obtain ⟨m, _, ⟨eN⟩⟩ := (isSimpleModule_iff_quot_maximal (R := S) (M := N)).mp inferInstance
  let mR : Ideal R := Ideal.comap e.toRingHom m
  have he : ∀ r : R, e.toSemilinearEquiv r = e r := fun _ ↦ rfl
  have he_symm : ∀ s : S, e.toSemilinearEquiv.symm s = e.symm s := fun _ ↦ rfl
  let f1 : (R ⧸ mR) →ₛₗ[RingHomClass.toRingHom e] (S ⧸ m) :=
    mR.liftQ (m.mkQ ∘ₛₗ e.toSemilinearEquiv.toLinearMap) fun r hr ↦ by
      simpa [mR, he] using hr
  let f2 : (S ⧸ m) →ₛₗ[RingHomClass.toRingHom e.symm] (R ⧸ mR) :=
    m.liftQ (mR.mkQ ∘ₛₗ e.toSemilinearEquiv.symm.toLinearMap) fun s hs ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Ideal.mem_comap]
      simpa [he_symm] using hs
  let eQ : (R ⧸ mR) ≃ₛₗ[RingHomClass.toRingHom e] (S ⧸ m) :=
    LinearEquiv.ofLinearMap f1 f2
      (LinearMap.ext fun y ↦ Submodule.Quotient.induction_on m y fun s ↦ by
        simp [f1, f2, he, he_symm])
      (LinearMap.ext fun x ↦ Submodule.Quotient.induction_on mR x fun r ↦ by
        simp [f1, f2, he, he_symm])
  let eMN : (R ⧸ mR) ≃ₛₗ[RingHomClass.toRingHom e] N := eQ.trans eN.symm
  have : RingHomSurjective (RingHomClass.toRingHom e) := ⟨e.surjective⟩
  have : IsSimpleModule R (R ⧸ mR) :=
    (LinearMap.isSimpleModule_iff_of_bijective eMN.toLinearMap eMN.bijective).mpr inferInstance
  have : Module.Injective R (R ⧸ mR) := hR.injective_of_isSimpleModule (R ⧸ mR)
  exact Module.Injective.of_ringEquiv e eMN

/-- Ring-equivalence invariance of `IsLeftVRing` across arbitrary universes. -/
theorem RingEquiv.isLeftVRing_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) : IsLeftVRing R ↔ IsLeftVRing S :=
  ⟨RingEquiv.isLeftVRing e, RingEquiv.isLeftVRing e.symm⟩

namespace IsLeftVRing

/-- Every semisimple ring is a left V-ring, since every left module over a semisimple ring is
injective. -/
instance (priority := 100) of_isSemisimpleRing {R : Type u} [Ring R] [IsSemisimpleRing R] :
    IsLeftVRing R :=
  ⟨fun S _ _ _ ↦ Module.injective_of_isSemisimpleRing R S⟩

/-- Every division ring is a left V-ring. -/
instance (priority := 100) of_divisionRing {K : Type u} [DivisionRing K] : IsLeftVRing K :=
  of_isSemisimpleRing

/-- Every left V-ring is a left generalized V-ring (`Ring.IsLeftGVRing`). -/
theorem isLeftGVRing {R : Type u} [Ring R] (hR : IsLeftVRing R) : Ring.IsLeftGVRing R :=
  Ring.IsLeftGVRing.of_forall_isSimpleModule_injective hR.injective_of_isSimpleModule

/-- **Michler–Villamayor intersection theorem**: over a left V-ring `R`, every left ideal `I`
coincides with the intersection `I.jacobson` of all maximal left ideals containing `I`. -/
theorem ideal_jacobson_eq_self {R : Type u} [Ring R] (hR : IsLeftVRing R) (I : Ideal R) :
    I.jacobson = I := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_jacobson
  by_contra hxI
  let xbar : R ⧸ I := Submodule.Quotient.mk x
  have hxbar : xbar ≠ 0 := (Submodule.Quotient.mk_eq_zero I).not.mpr hxI
  obtain ⟨K₀, -, hK₀_max⟩ := zorn_le_nonempty₀ {K : Submodule R (R ⧸ I) | xbar ∉ K}
    (fun c hc hchain y₀ hy₀ ↦ ⟨sSup c, fun hmem ↦ by
      rcases (Submodule.mem_sSup_of_directed ⟨y₀, hy₀⟩ hchain.directedOn).mp hmem with ⟨K, hKc, h⟩
      exact hc hKc h, fun _ hKc ↦ le_sSup hKc⟩)
    ⊥ (by simpa [Submodule.mem_bot] using hxbar)
  have hxK₀ : xbar ∉ K₀ := hK₀_max.prop
  let Q : Type u := (R ⧸ I) ⧸ K₀
  let y₀ : Q := Submodule.Quotient.mk xbar
  have hy₀ : y₀ ≠ 0 := (Submodule.Quotient.mk_eq_zero K₀).not.mpr hxK₀
  let S : Submodule R Q := Submodule.span R {y₀}
  have hy₀S : y₀ ∈ S := Submodule.mem_span_singleton_self y₀
  have : Nontrivial S := ⟨⟨⟨y₀, hy₀S⟩, 0, Subtype.coe_ne_coe.mp hy₀⟩⟩
  have hS_simple : IsSimpleModule R S := by
    refine (isSimpleModule_iff R S).mpr ⟨fun T ↦ ?_⟩
    by_cases hT : ⟨y₀, hy₀S⟩ ∈ T
    · refine Or.inr (eq_top_iff.mpr fun z _ ↦ ?_)
      have hspan : S ≤ T.map S.subtype :=
        (Submodule.span_singleton_le_iff_mem y₀ (T.map S.subtype)).mpr ⟨⟨y₀, hy₀S⟩, hT, rfl⟩
      rcases hspan z.property with ⟨w, hwT, hwz⟩
      exact Subtype.ext hwz ▸ hwT
    · refine Or.inl (eq_bot_iff.mpr fun z hzT ↦ ?_)
      let K' : Submodule R (R ⧸ I) := (T.map S.subtype).comap K₀.mkQ
      have hK₀_le : K₀ ≤ K' := fun u hu ↦ by simp [K', (Submodule.Quotient.mk_eq_zero K₀).mpr hu]
      have hxK' : xbar ∉ K' := fun ⟨w, hwT, hwy⟩ ↦
        hT ((Subtype.ext hwy : w = ⟨y₀, hy₀S⟩) ▸ hwT)
      have hK'_eq : K' = K₀ := le_antisymm (hK₀_max.le_of_ge hxK' hK₀_le) hK₀_le
      obtain ⟨u, hu⟩ := K₀.mkQ_surjective z.val
      have hz0 : z.val = 0 := by
        rw [← hu, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero K₀).mpr (hK'_eq ▸ ⟨z, hzT, hu.symm⟩)
      exact (Submodule.mem_bot R).mpr (Subtype.ext hz0)
  have : Module.Injective R S := hR.injective_of_isSimpleModule S
  obtain ⟨ρ, hρ⟩ := Module.Injective.out S.subtype S.injective_subtype LinearMap.id
  let f : R →ₗ[R] S := ρ ∘ₗ K₀.mkQ ∘ₗ I.mkQ
  have hfx : f x = ⟨y₀, hy₀S⟩ := hρ ⟨y₀, hy₀S⟩
  have hrange_ne : LinearMap.range f ≠ ⊥ := fun hbot ↦
    hy₀ (congrArg Subtype.val (hfx.symm.trans ((Submodule.mem_bot R).mp (hbot ▸ ⟨x, rfl⟩))))
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp
    ((IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left hrange_ne)
  let kerIdeal : Ideal R := LinearMap.ker f
  have hquot_simple : IsSimpleModule R (R ⧸ kerIdeal) :=
    IsSimpleModule.congr (f.quotKerEquivOfSurjective hsurj)
  have hmax : kerIdeal.IsMaximal :=
    Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp hquot_simple)
  have hI_le : I ≤ kerIdeal := fun r hr ↦ by
    change f r = 0; simp [f, (Submodule.Quotient.mk_eq_zero I).mpr hr]
  exact hy₀ (congrArg Subtype.val (hfx.symm.trans (Ideal.mem_sInf.mp hx ⟨hI_le, hmax⟩)))

/-- **Michler–Villamayor radical vanishing**: every left V-ring has zero Jacobson radical. -/
theorem jacobson_eq_bot {R : Type u} [Ring R] (hR : IsLeftVRing R) : Ring.jacobson R = ⊥ := by
  rw [← Ideal.jacobson_bot, hR.ideal_jacobson_eq_self]

end IsLeftVRing

/-- Typeclass-inference form of Michler–Villamayor radical vanishing over a left V-ring. -/
theorem jacobson_eq_bot_of_isLeftVRing {R : Type u} [Ring R] [hR : IsLeftVRing R] :
    Ring.jacobson R = ⊥ :=
  hR.jacobson_eq_bot

/-- Over a left GV-ring `R` with `TauCeti.socle R R = ⊥`, every simple left `R`-module is injective,
so `R` is a left V-ring. -/
theorem IsLeftGVRing.isLeftVRing_of_socle_eq_bot {R : Type u} [Ring R] (hR : Ring.IsLeftGVRing R)
    (hsoc : TauCeti.socle R R = ⊥) : IsLeftVRing R :=
  ⟨fun S _ _ _ ↦ hR.injective_of_socle_eq_bot hsoc S⟩

/-- When `TauCeti.socle R R = ⊥`, `R` is a left V-ring if and only if `R` is a left GV-ring. -/
theorem isLeftVRing_iff_isLeftGVRing_of_socle_eq_bot {R : Type u} [Ring R]
    (hsoc : TauCeti.socle R R = ⊥) : IsLeftVRing R ↔ Ring.IsLeftGVRing R :=
  ⟨IsLeftVRing.isLeftGVRing, fun hR ↦ IsLeftGVRing.isLeftVRing_of_socle_eq_bot hR hsoc⟩

/-- Positive witness: `ℚ` is a left V-ring. -/
theorem isLeftVRing_rat : IsLeftVRing ℚ := inferInstance

/-- Negative witness: `ℤ` is not a left V-ring (`ZMod 2` is simple but not injective over `ℤ`). -/
theorem not_isLeftVRing_int : ¬ IsLeftVRing ℤ :=
  fun h ↦ Ring.not_isLeftGVRing_int h.isLeftGVRing

/-! ### 2. McCoy's Lemma and Von Neumann Regularity of Matrix Rings -/

section MatrixVonNeumannRegular

/-- The opposite ring `Rᵐᵒᵖ` of a von Neumann regular ring `R` is von Neumann regular. -/
instance MulOpposite.instIsVonNeumannRegular {R : Type*} [Ring R] [Ring.IsVonNeumannRegular R] :
    Ring.IsVonNeumannRegular Rᵐᵒᵖ := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self a.unop
  exact ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa [mul_assoc] using hx)⟩

/-- `Rᵐᵒᵖ` is von Neumann regular if and only if `R` is von Neumann regular. -/
theorem isVonNeumannRegular_mulOpposite_iff {R : Type*} [Ring R] :
    Ring.IsVonNeumannRegular Rᵐᵒᵖ ↔ Ring.IsVonNeumannRegular R := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨x, hx⟩ := h.exists_mul_self (MulOpposite.op a)
  exact ⟨x.unop, by simpa [mul_assoc] using congrArg MulOpposite.unop hx⟩

/-- **McCoy's lemma** (explicit witness formula): if `(u - u * y * u) * z * (u - u * y * u) =
u - u * y * u` in a ring `A`, then `x = y + (1 - y * u) * z * (1 - u * y)` satisfies
`u * x * u = u`. -/
theorem mul_add_mul_one_sub_eq {A : Type*} [Ring A] {u y z : A}
    (hz : (u - u * y * u) * z * (u - u * y * u) = u - u * y * u) :
    u * (y + (1 - y * u) * z * (1 - u * y)) * u = u := by
  have h1 : u * (1 - y * u) = u - u * y * u := by noncomm_ring
  have h2 : (1 - u * y) * u = u - u * y * u := by noncomm_ring
  calc
    u * (y + (1 - y * u) * z * (1 - u * y)) * u
        = u * y * u + (u * (1 - y * u)) * z * ((1 - u * y) * u) := by noncomm_ring
    _ = u * y * u + (u - u * y * u) * z * (u - u * y * u) := by rw [h1, h2]
    _ = u * y * u + (u - u * y * u) := by rw [hz]
    _ = u := by noncomm_ring

/-- **McCoy's lemma** (existential form): if `u - u * y * u` admits an inner inverse in `A`, then
`u` admits an inner inverse in `A`. -/
theorem exists_mul_self_of_sub_mul_self {A : Type*} [Ring A] {u y : A}
    (h : ∃ z : A, (u - u * y * u) * z * (u - u * y * u) = u - u * y * u) :
    ∃ x : A, u * x * u = u :=
  let ⟨z, hz⟩ := h
  ⟨y + (1 - y * u) * z * (1 - u * y), mul_add_mul_one_sub_eq hz⟩

private lemma matrix_mul_single_mul_apply {ι T : Type*} [Fintype ι] [DecidableEq ι] [Ring T]
    (M : Matrix ι ι T) (i j p q : ι) (t : T) :
    (M * Matrix.single j i t * M) p q = M p j * t * M i q := by
  change ∑ r : ι, (∑ k : ι, M p k * Matrix.single j i t k r) * M r q = M p j * t * M i q
  have hleft : ∀ r : ι,
      (∑ k : ι, M p k * Matrix.single j i t k r) = if i = r then M p j * t else 0 := fun r ↦ by
    rw [Finset.sum_eq_single j]
    · by_cases hir : i = r <;> simp [Matrix.single, hir]
    · intro k _ hkj; simp [Matrix.single, show ¬ (j = k ∧ i = r) from fun h ↦ hkj h.1.symm]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  simp_rw [hleft]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri; simp [hri.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- If `T` is von Neumann regular, then `Matrix (Fin 2) (Fin 2) T` is von Neumann regular, proved
by four-step entry clearing using McCoy's lemma. -/
theorem Matrix.isVonNeumannRegular_fin_two {T : Type*} [Ring T] (hT : Ring.IsVonNeumannRegular T) :
    Ring.IsVonNeumannRegular (Matrix (Fin 2) (Fin 2) T) := by
  refine ⟨fun M₀ ↦ ?_⟩
  obtain ⟨t₁, ht₁⟩ := hT.exists_mul_self (M₀ 0 0)
  let M₁ := M₀ - M₀ * Matrix.single 0 0 t₁ * M₀
  have hM₁_00 : M₁ 0 0 = 0 := by simp [M₁, matrix_mul_single_mul_apply, ht₁]
  obtain ⟨t₂, ht₂⟩ := hT.exists_mul_self (M₁ 0 1)
  let M₂ := M₁ - M₁ * Matrix.single 1 0 t₂ * M₁
  have hM₂_01 : M₂ 0 1 = 0 := by simp [M₂, matrix_mul_single_mul_apply, ht₂]
  have hM₂_00 : M₂ 0 0 = 0 := by simp [M₂, matrix_mul_single_mul_apply, hM₁_00]
  obtain ⟨t₃, ht₃⟩ := hT.exists_mul_self (M₂ 1 0)
  let M₃ := M₂ - M₂ * Matrix.single 0 1 t₃ * M₂
  have hM₃_10 : M₃ 1 0 = 0 := by simp [M₃, matrix_mul_single_mul_apply, ht₃]
  have hM₃_00 : M₃ 0 0 = 0 := by simp [M₃, matrix_mul_single_mul_apply, hM₂_00]
  have hM₃_01 : M₃ 0 1 = 0 := by simp [M₃, matrix_mul_single_mul_apply, hM₂_00, hM₂_01]
  obtain ⟨t₄, ht₄⟩ := hT.exists_mul_self (M₃ 1 1)
  let M₄ := M₃ - M₃ * Matrix.single 1 1 t₄ * M₃
  have hM₄_zero : M₄ = 0 := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [M₄, matrix_mul_single_mul_apply, hM₃_00, hM₃_01, hM₃_10, ht₄]
  refine exists_mul_self_of_sub_mul_self (y := Matrix.single 0 0 t₁)
    (exists_mul_self_of_sub_mul_self (y := Matrix.single 1 0 t₂)
      (exists_mul_self_of_sub_mul_self (y := Matrix.single 0 1 t₃)
        (exists_mul_self_of_sub_mul_self (y := Matrix.single 1 1 t₄) ⟨0, ?_⟩)))
  change M₄ * 0 * M₄ = M₄; rw [hM₄_zero, mul_zero]

private def finOneRingEquiv (R : Type*) [Ring R] : Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun M := M 0 0
  invFun r := Matrix.of fun _ _ ↦ r
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

/-- For every `r : ℕ` and every von Neumann regular ring `R`, `Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) R`
is von Neumann regular. -/
theorem Matrix.isVonNeumannRegular_fin_two_pow {R : Type*} [Ring R]
    [hR : Ring.IsVonNeumannRegular R] (r : ℕ) :
    Ring.IsVonNeumannRegular (Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) R) := by
  induction r with
  | zero => exact (finOneRingEquiv R).isVonNeumannRegular_iff.mpr hR
  | succ r ih =>
    let eIdx : Fin 2 × Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
      finProdFinEquiv.trans (finCongr (by ring))
    exact ((Matrix.compRingEquiv (Fin 2) (Fin (2 ^ r)) R).trans
      (Matrix.reindexRingEquiv R eIdx)).isVonNeumannRegular_iff.mp
      (Matrix.isVonNeumannRegular_fin_two ih)

/-- Zero-padding descent: if `f : α ↪ β` embeds finite index types and `Matrix β β R` is von
Neumann regular, then `Matrix α α R` is von Neumann regular. -/
theorem Matrix.isVonNeumannRegular_of_embedding {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R] (f : α ↪ β)
    (hβ : Ring.IsVonNeumannRegular (Matrix β β R)) :
    Ring.IsVonNeumannRegular (Matrix α α R) := by
  refine ⟨fun A ↦ ?_⟩
  let B : Matrix β β R :=
    Matrix.of fun i j ↦ ∑ a : α, if f a = i then ∑ b : α, if f b = j then A a b else 0 else 0
  have hB_row : ∀ (a₀ : α) (j : β), B (f a₀) j = ∑ b : α, if f b = j then A a₀ b else 0 := by
    intro a₀ j; dsimp [B]; rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha; simp [f.injective.ne ha]
    · exact fun ha₀ ↦ absurd (Finset.mem_univ a₀) ha₀
  have hB_col : ∀ (i : β) (b₀ : α), B i (f b₀) = ∑ c : α, if f c = i then A c b₀ else 0 := by
    intro i b₀; dsimp [B]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hci : f c = i
    · simp only [hci, ↓reduceIte]; rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb; simp [f.injective.ne hb]
      · exact fun hb₀ ↦ absurd (Finset.mem_univ b₀) hb₀
    · simp [hci]
  have hB_entry : ∀ a₀ b₀ : α, B (f a₀) (f b₀) = A a₀ b₀ := fun a₀ b₀ ↦ by
    rw [hB_row, Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb; simp [f.injective.ne hb]
    · exact fun hb₀ ↦ absurd (Finset.mem_univ b₀) hb₀
  obtain ⟨Y, hY⟩ := hβ.exists_mul_self B
  refine ⟨Y.submatrix f f, Matrix.ext fun a₀ b₀ ↦ ?_⟩
  have hBYB : (B * Y * B) (f a₀) (f b₀) = (A * Y.submatrix f f * A) a₀ b₀ := by
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, hB_row, hB_col]
    have hinner : ∀ i : β, (∑ j : β, (∑ b : α, if f b = j then A a₀ b else 0) * Y j i) =
        ∑ b : α, A a₀ b * Y (f b) i := fun i ↦ by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by simp
    simp_rw [hinner, Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ by simp
  rw [← hBYB, hY, hB_entry]

/-- Every finite square matrix ring `Matrix ι ι R` over a von Neumann regular ring `R` is von
Neumann regular. -/
instance Matrix.instIsVonNeumannRegular {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    [Ring.IsVonNeumannRegular R] : Ring.IsVonNeumannRegular (Matrix ι ι R) := by
  let n := Fintype.card ι
  let emb : Fin n ↪ Fin (2 ^ n) :=
    ⟨Fin.castLE n.lt_two_pow_self.le, Fin.castLE_injective n.lt_two_pow_self.le⟩
  have hFin : Ring.IsVonNeumannRegular (Matrix (Fin n) (Fin n) R) :=
    Matrix.isVonNeumannRegular_of_embedding emb (Matrix.isVonNeumannRegular_fin_two_pow n)
  exact (Matrix.reindexRingEquiv R (Fintype.equivFin ι)).isVonNeumannRegular_iff.mpr hFin

end MatrixVonNeumannRegular

/-! ### 3. Two-Sidedness of the Regular Socle and Left Full Linear Rings -/

/-- For any ring `R`, the left socle `TauCeti.socle R R` of the regular left `R`-module is a
two-sided ideal of `R`. -/
scoped instance instIsTwoSidedSocleSelf (R : Type*) [Ring R] :
    Ideal.IsTwoSided (TauCeti.socle R R) :=
  isFullyInvariant_iff_isTwoSided.mp (TauCeti.isFullyInvariant_socle R R)

/-- If `R` is a simple ring that is not semisimple, then its regular left socle vanishes:
`TauCeti.socle R R = ⊥`. -/
theorem socle_self_eq_bot_of_isSimpleRing {R : Type*} [Ring R] [IsSimpleRing R]
    (h : ¬ IsSemisimpleRing R) : TauCeti.socle R R = ⊥ := by
  rcases (isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing R›).2
      (TauCeti.socle R R) inferInstance with hbot | htop
  · exact hbot
  · exact False.elim (h (TauCeti.socle_eq_top_iff.mp htop))

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Vanishing of the regular left socle `TauCeti.socle R R = ⊥` is invariant under ring
equivalences across arbitrary universes. -/
theorem RingEquiv.socle_self_eq_bot_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) : TauCeti.socle R R = ⊥ ↔ TauCeti.socle S S = ⊥ := by
  rw [TauCeti.socle_eq_bot_iff, TauCeti.socle_eq_bot_iff]
  simp_rw [isSimpleModule_iff_isAtom]
  let o : Ideal R ≃o Ideal S := Submodule.orderIsoMapComap e.toSemilinearEquiv
  exact ⟨fun h J ↦ mt (o.symm.isAtom_iff J).mpr (h (o.symm J)),
    fun h I ↦ mt (o.isAtom_iff I).mpr (h (o I))⟩

section SemisimpleEnd

/-- The endomorphism ring `Module.End R M` of any semisimple left `R`-module `M` is von Neumann
regular. -/
instance Module.End.instIsVonNeumannRegularOfIsSemisimpleModule {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] :
    Ring.IsVonNeumannRegular (Module.End R M) :=
  ⟨fun f ↦ LinearMap.exists_comp_comp_eq_self f⟩

end SemisimpleEnd

section DivisionRingEnd

variable {D : Type u} [DivisionRing D] {V : Type v} [AddCommGroup V] [Module D V]

/-- For any division ring `D` and left `D`-vector space `V`, `Module.End D V` is von Neumann
regular. -/
instance Module.End.instIsVonNeumannRegular : Ring.IsVonNeumannRegular (Module.End D V) :=
  inferInstance

/-- For any division ring `D` and left `D`-vector space `V`, `(Module.End D V)ᵐᵒᵖ` is von Neumann
regular. -/
instance Module.End.instIsVonNeumannRegularOp : Ring.IsVonNeumannRegular (Module.End D V)ᵐᵒᵖ :=
  inferInstance

private def rankOneEnd (π : V →ₗ[D] D) (w : V) : Module.End D V where
  toFun x := π x • w
  map_add' x y := by rw [map_add, add_smul]
  map_smul' c x := by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

@[simp]
private lemma rankOneEnd_apply (π : V →ₗ[D] D) (w x : V) : rankOneEnd π w x = π x • w := rfl

private lemma exists_dual_apply_eq_one {v₀ : V} (hv₀ : v₀ ≠ 0) :
    ∃ π : V →ₗ[D] D, π v₀ = 1 := by
  let ι : D →ₗ[D] V := LinearMap.toSpanSingleton D V v₀
  have hι : Function.Injective ι := fun c₁ c₂ hc ↦ by
    have hsub : (c₁ - c₂) • v₀ = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hc
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  obtain ⟨π, hπ⟩ := LinearMap.exists_comp_comp_eq_self ι
  have h1 : ι 1 = v₀ := one_smul D v₀
  exact ⟨π, hι (by simpa [h1] using LinearMap.congr_fun hπ 1)⟩

/-- For any division ring `D` and left `D`-vector space `V`, `(Module.End D V)ᵐᵒᵖ` is left
self-injective. -/
instance Module.End.instIsLeftSelfInjectiveOp : Ring.IsLeftSelfInjective (Module.End D V)ᵐᵒᵖ := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · have : Subsingleton (Module.End D V)ᵐᵒᵖ := MulOpposite.opEquiv.symm.subsingleton
    infer_instance
  · refine Ring.IsLeftSelfInjective.of_baer fun J Φ ↦ ?_
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨π, hπ⟩ := exists_dual_apply_eq_one (D := D) hv₀
    let p : Module.End D V := rankOneEnd π v₀
    have hp_v₀ : p v₀ = v₀ := by simp [p, hπ]
    have hsmul : ∀ (b : Module.End D V) (x : J),
        ((Φ (MulOpposite.op b • x)).unop : Module.End D V) = (Φ x).unop ∘ₗ b := fun b x ↦
      congrArg MulOpposite.unop (Φ.map_smul (MulOpposite.op b) x)
    have hzero : ∀ x : J, x.val.unop v₀ = 0 → (Φ x).unop v₀ = 0 := fun x hx0 ↦ by
      have hxp : MulOpposite.op p • x = 0 := Subtype.ext <| MulOpposite.unop_injective <| by
        ext z; change (x.val.unop (p z)) = 0; simp [p, hx0]
      have hΦ0 : (Φ (MulOpposite.op p • x)).unop v₀ = 0 := by rw [hxp, map_zero]; rfl
      rwa [hsmul p x, LinearMap.comp_apply, hp_v₀] at hΦ0
    have heq : ∀ x y : J, x.val.unop v₀ = y.val.unop v₀ → (Φ x).unop v₀ = (Φ y).unop v₀ :=
      fun x y hxy ↦ sub_eq_zero.mp <| by
        simpa using hzero (x - y) (sub_eq_zero.mpr hxy : (x - y).val.unop v₀ = 0)
    let W : Submodule D V :=
      { carrier := {v : V | ∃ x : J, x.val.unop v₀ = v}
        zero_mem' := ⟨0, rfl⟩
        add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, rfl⟩
        smul_mem' := by
          rintro c _ ⟨x, rfl⟩
          exact ⟨MulOpposite.op (rankOneEnd π (c • v₀)) • x,
            by change (x.val.unop ∘ₗ rankOneEnd π (c • v₀)) v₀ = c • x.val.unop v₀; simp [hπ]⟩ }
    have hW_mem : ∀ u : W, ∃ x : J, x.val.unop v₀ = u.val := fun u ↦ u.property
    let h₀ : W →ₗ[D] V :=
      { toFun u := (Φ (hW_mem u).choose).unop v₀
        map_add' u₁ u₂ := by
          have hsum : (hW_mem (u₁ + u₂)).choose.val.unop v₀ =
              ((hW_mem u₁).choose + (hW_mem u₂).choose).val.unop v₀ := by
            change (hW_mem (u₁ + u₂)).choose.val.unop v₀ =
              (hW_mem u₁).choose.val.unop v₀ + (hW_mem u₂).choose.val.unop v₀
            rw [(hW_mem (u₁ + u₂)).choose_spec, (hW_mem u₁).choose_spec, (hW_mem u₂).choose_spec]
            rfl
          exact (heq _ _ hsum).trans (by rw [map_add]; rfl)
        map_smul' c u := by
          let b : Module.End D V := rankOneEnd π (c • v₀)
          have hsc : (hW_mem (c • u)).choose.val.unop v₀ =
              (MulOpposite.op b • (hW_mem u).choose).val.unop v₀ := by
            change (hW_mem (c • u)).choose.val.unop v₀ = (hW_mem u).choose.val.unop (b v₀)
            rw [(hW_mem (c • u)).choose_spec]; simp [b, hπ, (hW_mem u).choose_spec]
          calc (Φ (hW_mem (c • u)).choose).unop v₀
              = (Φ (MulOpposite.op b • (hW_mem u).choose)).unop v₀ := heq _ _ hsc
            _ = c • (Φ (hW_mem u).choose).unop v₀ := by rw [hsmul]; simp [b, hπ] }
    obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property W.subtype W.injective_subtype h₀
    refine ⟨{ toFun y := y * MulOpposite.op h
              map_add' y₁ y₂ := add_mul y₁ y₂ _
              map_smul' r y := mul_assoc r y _ }, fun y hy ↦ MulOpposite.unop_injective ?_⟩
    let x : J := ⟨y, hy⟩
    ext w
    let b : Module.End D V := rankOneEnd π w
    let xw : J := MulOpposite.op b • x
    have hh_app : h (xw.val.unop v₀) = (Φ xw).unop v₀ :=
      (LinearMap.congr_fun hh ⟨xw.val.unop v₀, ⟨xw, rfl⟩⟩).trans
        (heq _ _ (hW_mem ⟨xw.val.unop v₀, ⟨xw, rfl⟩⟩).choose_spec)
    calc (y * MulOpposite.op h).unop w = h (x.val.unop w) := rfl
      _ = h (xw.val.unop v₀) := by change h (x.val.unop w) = h (x.val.unop (b v₀)); simp [b, hπ]
      _ = (Φ x).unop w := hh_app.trans (by rw [hsmul]; simp [b, hπ])

/-- For any division ring `D` and left `D`-vector space `V`, `Module.End D V` is right
self-injective. -/
instance Module.End.instIsRightSelfInjective : Ring.IsRightSelfInjective (Module.End D V) :=
  Ring.isLeftSelfInjective_mulOpposite_iff.mp inferInstance

private lemma socle_self_ne_bot_of_left_inv {A : Type*} [Ring A] {e : A} (he : e ≠ 0)
    (hinv : ∀ a : A, a * e ≠ 0 → ∃ b : A, b * (a * e) = e) : TauCeti.socle A A ≠ ⊥ := by
  let L : Ideal A := Ideal.span {e}
  have : Nontrivial L := ⟨⟨⟨e, Ideal.mem_span_singleton_self e⟩, 0, Subtype.coe_ne_coe.mp he⟩⟩
  have hL_simple : IsSimpleModule A L := by
    refine (isSimpleModule_iff A L).mpr ⟨fun T ↦ ?_⟩
    rcases eq_or_ne T ⊥ with rfl | hT_ne
    · exact Or.inl rfl
    · refine Or.inr (eq_top_iff.mpr fun z _ ↦ ?_)
      obtain ⟨f, hfT, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp f.property
      have hae0 : a * e ≠ 0 := fun h0 ↦ hf0 (Subtype.ext (ha.symm.trans h0))
      obtain ⟨b, hb⟩ := hinv a hae0
      have heT : ⟨e, Ideal.mem_span_singleton_self e⟩ ∈ T := by
        convert T.smul_mem b hfT using 1
        exact Subtype.ext (by change e = b * f.val; rw [← ha, hb])
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp z.property
      convert T.smul_mem r heT using 1
      exact Subtype.ext hr.symm
  exact fun hbot ↦ he ((Submodule.mem_bot _).mp
    ((hbot ▸ TauCeti.le_socle hL_simple) (Ideal.mem_span_singleton_self e)))

/-- When `V` is nontrivial, the regular left socle of `Module.End D V` is nonzero. -/
theorem Module.End.socle_self_ne_bot [Nontrivial V] :
    TauCeti.socle (Module.End D V) (Module.End D V) ≠ ⊥ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨π, hπ⟩ := exists_dual_apply_eq_one (D := D) hv₀
  let e : Module.End D V := rankOneEnd π v₀
  refine socle_self_ne_bot_of_left_inv
    (fun h0 : e = 0 ↦ hv₀ (by simpa [e, hπ] using LinearMap.congr_fun h0 v₀)) fun g hge ↦ ?_
  have hgv₀ : g v₀ ≠ 0 := fun hw0 ↦
    hge (LinearMap.ext fun x ↦ by simp [mul_apply_eq_comp, e, hw0])
  obtain ⟨πw, hπw⟩ := exists_dual_apply_eq_one (D := D) hgv₀
  exact ⟨rankOneEnd πw v₀, LinearMap.ext fun x ↦ by simp [mul_apply_eq_comp, e, hπw]⟩

/-- When `V` is nontrivial, the regular left socle of `(Module.End D V)ᵐᵒᵖ` is nonzero. -/
theorem Module.End.socle_op_self_ne_bot [Nontrivial V] :
    TauCeti.socle (Module.End D V)ᵐᵒᵖ (Module.End D V)ᵐᵒᵖ ≠ ⊥ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨π, hπ⟩ := exists_dual_apply_eq_one (D := D) hv₀
  let e : Module.End D V := rankOneEnd π v₀
  let eop : (Module.End D V)ᵐᵒᵖ := MulOpposite.op e
  refine socle_self_ne_bot_of_left_inv
    (fun h0 : eop = 0 ↦
      hv₀ (by simpa [eop, e, hπ] using LinearMap.congr_fun (congrArg MulOpposite.unop h0) v₀))
    fun aop hae ↦ ?_
  let a : Module.End D V := aop.unop
  have hea_ne : e * a ≠ 0 := fun h0 ↦ hae (MulOpposite.unop_injective (by simpa [eop, a] using h0))
  obtain ⟨u, hu⟩ : ∃ u : V, (e * a) u ≠ 0 := by by_contra! hall; exact hea_ne (LinearMap.ext hall)
  have hd : π (a u) ≠ 0 := fun hd0 ↦ hu (by simp [mul_apply_eq_comp, e, hd0])
  refine ⟨MulOpposite.op (rankOneEnd π ((π (a u))⁻¹ • u)), MulOpposite.unop_injective ?_⟩
  ext x; change (e * a * rankOneEnd π ((π (a u))⁻¹ • u)) x = e x
  simp [mul_apply_eq_comp, e, inv_smul_smul₀ hd]

end DivisionRingEnd

/-- A ring `R : Type u` is a *left full linear ring* if there exist a division ring `D : Type u`
and a left `D`-vector space `V : Type u` such that `R ≃+* (Module.End D V)ᵐᵒᵖ` (linear
transformations of the left `D`-vector space `V` acting on the right). -/
@[expose] def IsLeftFullLinear (R : Type u) [Ring R] : Prop :=
  ∃ (D : Type u) (_ : DivisionRing D) (V : Type u) (_ : AddCommGroup V) (_ : Module D V),
    Nonempty (R ≃+* (Module.End D V)ᵐᵒᵖ)

/-- Explicit definition of `IsLeftFullLinear`. -/
theorem isLeftFullLinear_def {R : Type u} [Ring R] :
    IsLeftFullLinear R =
      ∃ (D : Type u) (_ : DivisionRing D) (V : Type u) (_ : AddCommGroup V) (_ : Module D V),
        Nonempty (R ≃+* (Module.End D V)ᵐᵒᵖ) :=
  rfl

/-- Unfolding equivalence for `IsLeftFullLinear`. -/
@[grind =]
theorem isLeftFullLinear_iff {R : Type u} [Ring R] :
    IsLeftFullLinear R ↔
      ∃ (D : Type u) (_ : DivisionRing D) (V : Type u) (_ : AddCommGroup V) (_ : Module D V),
        Nonempty (R ≃+* (Module.End D V)ᵐᵒᵖ) :=
  Iff.rfl

/-- A ring equivalence in `Type u` transports `IsLeftFullLinear`. -/
theorem RingEquiv.isLeftFullLinear {R S : Type u} [Ring R] [Ring S]
    (e : R ≃+* S) (hR : IsLeftFullLinear R) : IsLeftFullLinear S := by
  rcases hR with ⟨D, hD, V, hV, hM, ⟨f⟩⟩
  exact ⟨D, hD, V, hV, hM, ⟨e.symm.trans f⟩⟩

/-- Ring-equivalence invariance of `IsLeftFullLinear` in `Type u`. -/
theorem RingEquiv.isLeftFullLinear_iff {R S : Type u} [Ring R] [Ring S]
    (e : R ≃+* S) : IsLeftFullLinear R ↔ IsLeftFullLinear S :=
  ⟨RingEquiv.isLeftFullLinear e, RingEquiv.isLeftFullLinear e.symm⟩

/-- Every division ring `D` is a left full linear ring, via `D ≃+* (Module.End D D)ᵐᵒᵖ`. -/
theorem DivisionRing.isLeftFullLinear (D : Type u) [DivisionRing D] :
    IsLeftFullLinear D :=
  ⟨D, inferInstance, D, inferInstance, inferInstance,
    ⟨{ toFun d := MulOpposite.op ⟨⟨(· * d), fun x y ↦ add_mul x y d⟩, fun c x ↦ mul_assoc c x d⟩
       invFun f := f.unop 1
       left_inv d := one_mul d
       right_inv f := MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
         simpa using (f.unop.map_smul x 1).symm)
       map_mul' d₁ d₂ := MulOpposite.unop_injective (LinearMap.ext fun x ↦ (mul_assoc x d₁ d₂).symm)
       map_add' d₁ d₂ := MulOpposite.unop_injective (LinearMap.ext fun x ↦ mul_add x d₁ d₂) }⟩⟩

/-- Every left full linear ring is von Neumann regular. -/
theorem IsLeftFullLinear.isVonNeumannRegular {R : Type u} [Ring R]
    (hR : IsLeftFullLinear R) : Ring.IsVonNeumannRegular R :=
  let ⟨_, _, _, _, _, ⟨e⟩⟩ := hR; e.isVonNeumannRegular_iff.mpr inferInstance

/-- Every left full linear ring is left self-injective. -/
theorem IsLeftFullLinear.isLeftSelfInjective {R : Type u} [Ring R]
    (hR : IsLeftFullLinear R) : Ring.IsLeftSelfInjective R :=
  let ⟨_, _, _, _, _, ⟨e⟩⟩ := hR; e.isLeftSelfInjective_iff.mpr inferInstance

private lemma nontrivial_of_nontrivial_end_op {D : Type v} [DivisionRing D] {V : Type w}
    [AddCommGroup V] [Module D V] (h : Nontrivial (Module.End D V)ᵐᵒᵖ) : Nontrivial V := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact False.elim (@false_of_nontrivial_of_subsingleton (Module.End D V)ᵐᵒᵖ h
      MulOpposite.opEquiv.symm.subsingleton)
  · exact hnt

/-- Every nontrivial left full linear ring `R` has nonzero regular left socle:
`TauCeti.socle R R ≠ ⊥`. -/
theorem IsLeftFullLinear.socle_ne_bot {R : Type u} [Ring R] [Nontrivial R]
    (hR : IsLeftFullLinear R) : TauCeti.socle R R ≠ ⊥ := by
  rcases hR with ⟨D, _, V, _, _, ⟨e⟩⟩
  have : Nontrivial V := nontrivial_of_nontrivial_end_op (D := D) e.symm.toEquiv.nontrivial
  exact mt (RingEquiv.socle_self_eq_bot_iff e).mp Module.End.socle_op_self_ne_bot

/-- Any nontrivial ring `R` with `TauCeti.socle R R = ⊥` is not a left full linear ring. -/
theorem not_isLeftFullLinear_of_socle_eq_bot {R : Type u} [Ring R] [Nontrivial R]
    (hsoc : TauCeti.socle R R = ⊥) : ¬ IsLeftFullLinear R :=
  fun hR ↦ hR.socle_ne_bot hsoc

/-- Any nontrivial ring `R` with `TauCeti.socle R R = ⊥` cannot be ring-isomorphic to
`Module.End D V` for any division ring `D` and left `D`-vector space `V`. -/
theorem isEmpty_ringEquiv_moduleEnd_of_socle_eq_bot {R : Type u} [Ring R] [Nontrivial R]
    (hsoc : TauCeti.socle R R = ⊥) (D : Type v) [DivisionRing D] (V : Type w) [AddCommGroup V]
    [Module D V] : IsEmpty (R ≃+* Module.End D V) := by
  refine ⟨fun e ↦ ?_⟩
  have : Nontrivial (Module.End D V) := e.symm.toEquiv.nontrivial
  have : Nontrivial V :=
    nontrivial_of_nontrivial_end_op (D := D) MulOpposite.opEquiv.symm.nontrivial
  exact Module.End.socle_self_ne_bot ((RingEquiv.socle_self_eq_bot_iff e).mp hsoc)

/-- Any nontrivial ring `R` with `TauCeti.socle R R = ⊥` cannot be ring-isomorphic to
`(Module.End D V)ᵐᵒᵖ` for any division ring `D` and left `D`-vector space `V`. -/
theorem isEmpty_ringEquiv_moduleEnd_op_of_socle_eq_bot {R : Type u} [Ring R] [Nontrivial R]
    (hsoc : TauCeti.socle R R = ⊥) (D : Type v) [DivisionRing D] (V : Type w) [AddCommGroup V]
    [Module D V] : IsEmpty (R ≃+* (Module.End D V)ᵐᵒᵖ) := by
  refine ⟨fun e ↦ ?_⟩
  have : Nontrivial V := nontrivial_of_nontrivial_end_op (D := D) e.symm.toEquiv.nontrivial
  exact Module.End.socle_op_self_ne_bot ((RingEquiv.socle_self_eq_bot_iff e).mp hsoc)

/-- No simple non-semisimple ring is a left full linear ring. -/
theorem not_isLeftFullLinear_of_isSimpleRing {R : Type u} [Ring R] [IsSimpleRing R]
    (h : ¬ IsSemisimpleRing R) : ¬ IsLeftFullLinear R :=
  not_isLeftFullLinear_of_socle_eq_bot (socle_self_eq_bot_of_isSimpleRing h)

end PaperLib.RingTheory.Noncommutative
