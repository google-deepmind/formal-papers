module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.RingTheory.CentralIdempotent
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Exact Algebras, the Coulembier–Stroiński–Zorman Theorem, and Indecomposable Rings

This module formalizes exact algebras (`IsExactAlgebra`), rings without nonzero nilpotent
two-sided ideals (`HasNoNilpotentIdeals`), finite direct products of simple rings
(`IsFiniteProductOfSimpleRings`), and indecomposable semirings via central idempotents
(`IsIndecomposableRing`), bridging them with `TauCeti.centralIdempotents` and
`TauCeti.IsIndecomposableModule`. We establish the four-way semisimplicity characterization over
arbitrary rings (`isSemisimpleRing_exact_tfae`), the five-way Coulembier–Stroiński–Zorman
characterization over left Artinian rings (`IsArtinianRing.exact_tfae`) together with the
tensor-square criterion over a field, and the equivalence between indecomposable commutative
semisimple (or exact) rings and simple commutative rings over which every nontrivial module is
faithfully flat.

## Main declarations

- `IsExactAlgebra`, `HasNoNilpotentIdeals`, `IsFiniteProductOfSimpleRings`: predicates for exact
  algebras, rings without nonzero nilpotent two-sided ideals, and finite direct products of
  simple rings.
- `isSemisimpleRing_iff_forall_isSimpleModule_projective`,
  `isSemisimpleRing_iff_forall_projective`, `isSemisimpleRing_iff_isExactAlgebra`,
  `isSemisimpleRing_exact_tfae`: equivalence between semisimplicity, projectivity of all simple
  left modules, projectivity of all left modules, and exactness (`IsExactAlgebra`).
- `IsArtinianRing.isSemisimpleRing_iff_hasNoNilpotentIdeals`,
  `IsArtinianRing.isSemisimpleRing_iff_isFiniteProductOfSimpleRings`,
  `IsArtinianRing.exact_tfae`, `hasNoNilpotentIdeals_of_tensorProduct`,
  `isSemisimpleRing_of_tensorProduct`, `isExactAlgebra_of_tensorProduct`:
  Coulembier–Stroiński–Zorman five-way equivalence for left Artinian rings and the tensor-square
  criterion over a field.
- `IsIndecomposableRing`, `isIndecomposableRing_iff_centralIdempotents`,
  `CommRing.isIndecomposableRing_iff_isIndecomposableModule_self`,
  `IsSimpleRing.isIndecomposableRing`, `Subalgebra.isSemisimpleRing_of_isSemisimpleRing`,
  `Ideal.exists_idempotent_of_isSemisimpleRing`,
  `CommRing.isIndecomposableRing_iff_isSimpleRing_of_isSemisimpleRing`,
  `CommRing.isIndecomposableRing_iff_isSimpleRing_of_isExactAlgebra`,
  `Module.faithfullyFlat_of_isSemisimpleRing_of_isIndecomposableRing`,
  `Module.faithfullyFlat_of_isExactAlgebra_of_isIndecomposableRing`: indecomposable semirings
  and rings, `TauCeti` bridges, idempotent generators of ideals in commutative semisimple rings,
  and faithful flatness of nontrivial modules over commutative indecomposable exact algebras.

## References

* Piotr Krylov, Askar Tuganbaev, *Formal Matrix Rings: Isomorphism Problem*, arXiv:2301.03219
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ExactAlgebras

universe u v

open TensorProduct

/-- A ring `A` in universe `u` is an *exact algebra* if every simple left `A`-module `M` in
universe `u` admits a nonzero `A`-linear endomorphism factoring through a projective `A`-module
`P` in universe `u`, i.e., `A`-linear maps `f : M →ₗ[A] P` and `g : P →ₗ[A] M` with
`g.comp f ≠ 0`. -/
def IsExactAlgebra (A : Type u) [Ring A] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module A M] [IsSimpleModule A M],
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P) (_ : Module.Projective A P)
      (f : M →ₗ[A] P) (g : P →ₗ[A] M), g.comp f ≠ 0

/-- Definitional equation for `IsExactAlgebra A`. -/
theorem isExactAlgebra_def (A : Type u) [Ring A] :
    IsExactAlgebra A =
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [IsSimpleModule A M],
        ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P) (_ : Module.Projective A P)
          (f : M →ₗ[A] P) (g : P →ₗ[A] M), g.comp f ≠ 0 :=
  rfl

/-- Logical unfolding of `IsExactAlgebra A`. -/
@[simp, grind =]
theorem isExactAlgebra_iff (A : Type u) [Ring A] :
    IsExactAlgebra A ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [IsSimpleModule A M],
        ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P) (_ : Module.Projective A P)
          (f : M →ₗ[A] P) (g : P →ₗ[A] M), g.comp f ≠ 0 :=
  Iff.rfl

/-- A ring `A` *has no nonzero nilpotent two-sided ideals* if every nilpotent two-sided ideal
`I : TwoSidedIdeal A` equals `⊥`. -/
def HasNoNilpotentIdeals (A : Type u) [Ring A] : Prop :=
  ∀ I : TwoSidedIdeal A, IsNilpotent I.asIdeal → I = ⊥

/-- Definitional equation for `HasNoNilpotentIdeals A`. -/
theorem hasNoNilpotentIdeals_def (A : Type u) [Ring A] :
    HasNoNilpotentIdeals A = ∀ I : TwoSidedIdeal A, IsNilpotent I.asIdeal → I = ⊥ :=
  rfl

/-- Logical unfolding of `HasNoNilpotentIdeals A`. -/
@[simp, grind =]
theorem hasNoNilpotentIdeals_iff (A : Type u) [Ring A] :
    HasNoNilpotentIdeals A ↔ ∀ I : TwoSidedIdeal A, IsNilpotent I.asIdeal → I = ⊥ :=
  Iff.rfl

/-- A ring `A` in universe `u` is a *finite direct product of simple rings* if it is isomorphic
as a ring to a finite product `∀ i : Fin n, S i` of simple rings `S i : Type u`. -/
def IsFiniteProductOfSimpleRings (A : Type u) [Ring A] : Prop :=
  ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, Ring (S i)) (_ : ∀ i, IsSimpleRing (S i)),
    Nonempty (A ≃+* ∀ i, S i)

/-- Definitional equation for `IsFiniteProductOfSimpleRings A`. -/
theorem isFiniteProductOfSimpleRings_def (A : Type u) [Ring A] :
    IsFiniteProductOfSimpleRings A =
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, Ring (S i)) (_ : ∀ i, IsSimpleRing (S i)),
        Nonempty (A ≃+* ∀ i, S i) :=
  rfl

/-- Logical unfolding of `IsFiniteProductOfSimpleRings A`. -/
@[simp, grind =]
theorem isFiniteProductOfSimpleRings_iff (A : Type u) [Ring A] :
    IsFiniteProductOfSimpleRings A ↔
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, Ring (S i)) (_ : ∀ i, IsSimpleRing (S i)),
        Nonempty (A ≃+* ∀ i, S i) :=
  Iff.rfl

/-- A ring `A` in universe `u` is semisimple if and only if every simple left `A`-module in
universe `u` is projective over `A`. -/
theorem isSemisimpleRing_iff_forall_isSimpleModule_projective (A : Type u) [Ring A] :
    IsSemisimpleRing A ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [IsSimpleModule A M],
        Module.Projective A M := by
  constructor
  · intro _ M _ _ _
    exact Module.projective_of_isSemisimpleRing A M
  · intro h
    refine IsSemisimpleModule.of_sSup_simples_eq_top ?_
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : IsSimpleModule A (A ⧸ m) := by
      rwa [isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
    have : Module.Projective A (A ⧸ m) := h (A ⧸ m)
    obtain ⟨f, hf⟩ :=
      Module.projective_lifting_property m.mkQ LinearMap.id (Submodule.mkQ_surjective m)
    have hfinj : Function.Injective f :=
      Function.HasLeftInverse.injective ⟨m.mkQ, DFunLike.congr_fun hf⟩
    have hsimple : IsSimpleModule A (LinearMap.range f) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective f hfinj).symm
    have hrange_le : LinearMap.range f ≤ m := le_trans (le_sSup hsimple) hle
    have h1mem : (1 : A) ∈ m := by
      rw [← Submodule.ker_mkQ m, LinearMap.mem_ker, ← LinearMap.id_apply (R := A) (m.mkQ 1),
        ← hf, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hrange_le (LinearMap.mem_range_self f (m.mkQ 1))
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1mem)

/-- A ring `A` in universe `u` is semisimple if and only if every left `A`-module in universe `u`
is projective over `A`. -/
theorem isSemisimpleRing_iff_forall_projective (A : Type u) [Ring A] :
    IsSemisimpleRing A ↔ ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Projective A M :=
  ⟨fun _ M _ _ ↦ Module.projective_of_isSemisimpleRing A M, fun h ↦
    (isSemisimpleRing_iff_forall_isSimpleModule_projective A).mpr fun M _ _ _ ↦ h M⟩

/-- A ring `A` is semisimple if and only if `A` is an exact algebra (`IsExactAlgebra A`). -/
theorem isSemisimpleRing_iff_isExactAlgebra (A : Type u) [Ring A] :
    IsSemisimpleRing A ↔ IsExactAlgebra A := by
  rw [isSemisimpleRing_iff_forall_isSimpleModule_projective]
  constructor
  · intro h M _ _ _
    have : Module.Projective A M := h M
    have : Nontrivial M := IsSimpleModule.nontrivial A M
    refine ⟨M, inferInstance, inferInstance, inferInstance, LinearMap.id, LinearMap.id, ?_⟩
    rw [LinearMap.id_comp]
    exact one_ne_zero
  · intro h M _ _ _
    obtain ⟨P, hP_add, hP_mod, hP_proj, f, g, hgf⟩ := h M
    let : AddCommGroup P := hP_add
    let : Module A P := hP_mod
    have : Module.Projective A P := hP_proj
    let e : M ≃ₗ[A] M := LinearEquiv.ofBijective (g.comp f) (LinearMap.bijective_of_ne_zero hgf)
    have hsplit : (e.symm.toLinearMap.comp g).comp f = LinearMap.id := by
      ext x
      exact e.left_inv x
    exact Module.Projective.of_split f (e.symm.toLinearMap.comp g) hsplit

/-- Four-way equivalence for any ring `A` in universe `u` between semisimplicity, projectivity of
all simple left `A`-modules in universe `u`, projectivity of all left `A`-modules in universe `u`,
and exactness (`IsExactAlgebra A`). -/
theorem isSemisimpleRing_exact_tfae (A : Type u) [Ring A] :
    List.TFAE
      [IsSemisimpleRing A,
        ∀ (M : Type u) [AddCommGroup M] [Module A M] [IsSimpleModule A M], Module.Projective A M,
        ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Projective A M,
        IsExactAlgebra A] := by
  tfae_have 1 ↔ 2 := isSemisimpleRing_iff_forall_isSimpleModule_projective A
  tfae_have 1 ↔ 3 := isSemisimpleRing_iff_forall_projective A
  tfae_have 1 ↔ 4 := isSemisimpleRing_iff_isExactAlgebra A
  tfae_finish

/-- Over an exact algebra `A`, every left `A`-module (in any universe `v`) is projective. -/
theorem Module.projective_of_isExactAlgebra {A : Type u} [Ring A] (h : IsExactAlgebra A)
    (M : Type v) [AddCommGroup M] [Module A M] : Module.Projective A M := by
  have : IsSemisimpleRing A := (isSemisimpleRing_iff_isExactAlgebra A).mpr h
  exact Module.projective_of_isSemisimpleRing A M

/-- Over a commutative exact algebra `A`, every `A`-module (in any universe `v`) is flat. -/
theorem Module.flat_of_isExactAlgebra {A : Type u} [CommRing A] (h : IsExactAlgebra A)
    (M : Type v) [AddCommGroup M] [Module A M] : Module.Flat A M := by
  have : Module.Projective A M := Module.projective_of_isExactAlgebra h M
  infer_instance

/-- Every element of a nilpotent left ideal `I : Ideal A` of a semiring `A` is nilpotent in `A`. -/
lemma isNilpotent_of_mem_nilpotent_ideal {A : Type u} [Semiring A] {I : Ideal A}
    (hI : IsNilpotent I) {x : A} (hx : x ∈ I) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, ?_⟩
  rw [← Ideal.mem_bot, ← Submodule.zero_eq_bot, ← hn]
  exact Ideal.pow_mem_pow hx n

/-- Every nilpotent left ideal `I : Ideal A` of a ring `A` is contained in the Jacobson radical
`Ring.jacobson A`. -/
lemma le_ringJacobson_of_isNilpotent {A : Type u} [Ring A] {I : Ideal A} (hI : IsNilpotent I) :
    I ≤ Ring.jacobson A := by
  rw [← Ideal.jacobson_bot]
  intro x hx
  rw [Ideal.mem_jacobson_iff]
  intro y
  have hyx : IsNilpotent (-(y * x)) :=
    (isNilpotent_of_mem_nilpotent_ideal hI (I.mul_mem_left y hx)).neg
  obtain ⟨u, hu⟩ := hyx.isUnit_one_sub
  refine ⟨↑u⁻¹, ?_⟩
  rw [Ideal.mem_bot]
  have h1 : (↑u : A) = y * x + 1 := by
    rw [hu, sub_neg_eq_add, add_comm]
  calc
    (↑u⁻¹ : A) * y * x + ↑u⁻¹ - 1 = (↑u⁻¹ : A) * (y * x + 1) - 1 := by
      rw [mul_add, mul_one, mul_assoc]
    _ = (↑u⁻¹ : A) * ↑u - 1 := by rw [← h1]
    _ = 0 := by simp

private lemma twoSidedIdeal_eq_bot_of_forall {A : Type*} [Ring A] {I : TwoSidedIdeal A}
    (h : ∀ x ∈ I, x = 0) : I = ⊥ := by
  ext x
  simp only [TwoSidedIdeal.mem_bot]
  exact ⟨h x, fun hx ↦ hx.symm ▸ I.zero_mem⟩

private lemma ideal_eq_bot_of_hasNoNilpotentIdeals {A : Type*} [Ring A]
    (hA : HasNoNilpotentIdeals A) {I : Ideal A} [I.IsTwoSided] (hI : IsNilpotent I) :
    I = ⊥ := by
  rw [← Ideal.asIdeal_toTwoSided I, hA I.toTwoSided (by rwa [Ideal.asIdeal_toTwoSided])]
  rfl

/-- A left Artinian ring `A` is semisimple if and only if it has no nonzero nilpotent two-sided
ideals. -/
theorem IsArtinianRing.isSemisimpleRing_iff_hasNoNilpotentIdeals (A : Type u) [Ring A]
    [IsArtinianRing A] : IsSemisimpleRing A ↔ HasNoNilpotentIdeals A := by
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  refine ⟨fun hjac I hI ↦ twoSidedIdeal_eq_bot_of_forall fun x hxI ↦ ?_,
    fun h ↦ ideal_eq_bot_of_hasNoNilpotentIdeals h IsSemiprimaryRing.isNilpotent⟩
  have hx := le_ringJacobson_of_isNilpotent hI (I.mem_asIdeal.mpr hxI)
  rwa [hjac, Ideal.mem_bot] at hx

/-- A left Artinian ring `A` is semisimple if and only if it is isomorphic to a finite direct
product of simple rings (`IsFiniteProductOfSimpleRings A`). -/
theorem IsArtinianRing.isSemisimpleRing_iff_isFiniteProductOfSimpleRings (A : Type u) [Ring A]
    [IsArtinianRing A] : IsSemisimpleRing A ↔ IsFiniteProductOfSimpleRings A := by
  constructor
  · intro _
    obtain ⟨n, D, d, _, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing A
    refine ⟨n, fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i), inferInstance, fun i ↦ ?_, ⟨e⟩⟩
    have : NeZero (d i) := hd i
    exact IsSimpleRing.matrix (Fin (d i)) (D i)
  · rintro ⟨n, S, hR, hS, ⟨e⟩⟩
    let : ∀ i, Ring (S i) := hR
    have : ∀ i, IsSimpleRing (S i) := hS
    have hsurj : ∀ i, Function.Surjective (Pi.evalRingHom S i |>.comp (e : A →+* ∀ j, S j)) :=
      fun i y ↦ ⟨e.symm (Pi.single i y), by simp [Pi.single_eq_same]⟩
    have : ∀ i, IsArtinianRing (S i) := fun i ↦ (hsurj i).isArtinianRing
    have : ∀ i, IsSemisimpleRing (S i) := fun i ↦ inferInstance
    exact RingEquiv.isSemisimpleRing e.symm

/-- Coulembier–Stroiński–Zorman five-way equivalence for a left Artinian ring `A` in universe `u`
between semisimplicity, exactness (`IsExactAlgebra A`), projectivity of all left `A`-modules in
universe `u`, absence of nonzero nilpotent two-sided ideals, and decomposition as a finite direct
product of simple rings. -/
theorem IsArtinianRing.exact_tfae (A : Type u) [Ring A] [IsArtinianRing A] :
    List.TFAE
      [IsSemisimpleRing A,
        IsExactAlgebra A,
        ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Projective A M,
        HasNoNilpotentIdeals A,
        IsFiniteProductOfSimpleRings A] := by
  tfae_have 1 ↔ 2 := isSemisimpleRing_iff_isExactAlgebra A
  tfae_have 1 ↔ 3 := isSemisimpleRing_iff_forall_projective A
  tfae_have 1 ↔ 4 := IsArtinianRing.isSemisimpleRing_iff_hasNoNilpotentIdeals A
  tfae_have 1 ↔ 5 := IsArtinianRing.isSemisimpleRing_iff_isFiniteProductOfSimpleRings A
  tfae_finish

/-- A commutative ring `A` has no nonzero nilpotent two-sided ideals if and only if `A` is
reduced (`IsReduced A`). -/
theorem CommRing.hasNoNilpotentIdeals_iff_isReduced (A : Type u) [CommRing A] :
    HasNoNilpotentIdeals A ↔ IsReduced A := by
  refine ⟨fun h ↦ ⟨fun x ⟨n, hn⟩ ↦ Ideal.span_singleton_eq_bot.mp ?_⟩,
    fun _ I ⟨n, hn⟩ ↦ twoSidedIdeal_eq_bot_of_forall fun x hxI ↦ ?_⟩
  · refine ideal_eq_bot_of_hasNoNilpotentIdeals h ⟨n, ?_⟩
    rw [Ideal.span_singleton_pow, hn, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · have hx : x ^ n ∈ I.asIdeal ^ n := Ideal.pow_mem_pow (I.mem_asIdeal.mpr hxI) n
    rw [hn, Submodule.zero_eq_bot, Ideal.mem_bot] at hx
    exact IsNilpotent.eq_zero ⟨n, hx⟩

/-- A ring isomorphism `e : A ≃+* B` (across arbitrary universes) transports
`HasNoNilpotentIdeals` from `A` to `B`. -/
lemma RingEquiv.hasNoNilpotentIdeals {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) (hA : HasNoNilpotentIdeals A) : HasNoNilpotentIdeals B := by
  intro I ⟨n, hn⟩
  let J : TwoSidedIdeal A := TwoSidedIdeal.comap e.toRingHom I
  have hpow : ∀ (k : ℕ) {x : A}, x ∈ J.asIdeal ^ k → e x ∈ I.asIdeal ^ k := by
    intro k
    induction k with
    | zero =>
      intro x _
      have h0 : I.asIdeal ^ 0 = 1 := rfl
      rw [h0, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      intro x hx
      refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [map_mul]
        have hb' : b ∈ TwoSidedIdeal.comap e.toRingHom I := J.mem_asIdeal.mp hb
        rw [TwoSidedIdeal.mem_comap] at hb'
        exact Submodule.mul_mem_mul (ih ha) (I.mem_asIdeal.mpr hb')
      · rw [map_add]
        exact add_mem ha hb
  have hJnil : IsNilpotent J.asIdeal := by
    refine ⟨n, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    intro x hx
    have hex : e x ∈ (⊥ : Ideal B) := by
      rw [← Submodule.zero_eq_bot, ← hn]
      exact hpow n hx
    rw [Ideal.mem_bot] at hex ⊢
    exact e.injective (hex.trans (map_zero e).symm)
  have hJbot : J = ⊥ := hA J hJnil
  refine twoSidedIdeal_eq_bot_of_forall fun y hy ↦ ?_
  have hsymm : e.symm y ∈ J := by
    rw [TwoSidedIdeal.mem_comap]
    simpa using hy
  rw [hJbot, TwoSidedIdeal.mem_bot] at hsymm
  exact e.symm.injective (hsymm.trans (map_zero e.symm).symm)

/-- Invariance of `HasNoNilpotentIdeals` across a ring isomorphism `e : A ≃+* B` between rings in
independent universes. -/
theorem RingEquiv.hasNoNilpotentIdeals_iff {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) : HasNoNilpotentIdeals A ↔ HasNoNilpotentIdeals B :=
  ⟨e.hasNoNilpotentIdeals, e.symm.hasNoNilpotentIdeals⟩

/-- A ring isomorphism `e : A ≃+* B` (across arbitrary universes) transports `IsExactAlgebra` from
`A` to `B`. -/
theorem RingEquiv.isExactAlgebra {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) (hA : IsExactAlgebra A) : IsExactAlgebra B := by
  have : IsSemisimpleRing A := (isSemisimpleRing_iff_isExactAlgebra A).mpr hA
  have : IsSemisimpleRing B := RingEquiv.isSemisimpleRing e
  exact (isSemisimpleRing_iff_isExactAlgebra B).mp inferInstance

/-- Invariance of `IsExactAlgebra` across a ring isomorphism `e : A ≃+* B` between rings in
independent universes. -/
theorem RingEquiv.isExactAlgebra_iff {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) : IsExactAlgebra A ↔ IsExactAlgebra B :=
  ⟨e.isExactAlgebra, e.symm.isExactAlgebra⟩

/-- A ring isomorphism `e : A ≃+* B` between two rings in the same universe `u` transports
`IsFiniteProductOfSimpleRings` from `A` to `B`. -/
theorem RingEquiv.isFiniteProductOfSimpleRings {A B : Type u} [Ring A] [Ring B]
    (e : A ≃+* B) (hA : IsFiniteProductOfSimpleRings A) :
    IsFiniteProductOfSimpleRings B := by
  obtain ⟨n, S, hR, hS, ⟨eS⟩⟩ := hA
  exact ⟨n, S, hR, hS, ⟨e.symm.trans eS⟩⟩

/-- Invariance of `IsFiniteProductOfSimpleRings` across a ring isomorphism `e : A ≃+* B` between
two rings in the same universe `u`. -/
theorem RingEquiv.isFiniteProductOfSimpleRings_iff {A B : Type u} [Ring A] [Ring B]
    (e : A ≃+* B) :
    IsFiniteProductOfSimpleRings A ↔ IsFiniteProductOfSimpleRings B :=
  ⟨e.isFiniteProductOfSimpleRings, e.symm.isFiniteProductOfSimpleRings⟩

/-- Tensor-square criterion for nilpotent ideals: if `K` is a field, `A` is a commutative
`K`-algebra, and `A ⊗[K] A` has no nonzero nilpotent ideals, then `A` has no nonzero nilpotent
ideals. -/
theorem hasNoNilpotentIdeals_of_tensorProduct (K : Type u) (A : Type v) [Field K] [CommRing A]
    [Algebra K A] (h : HasNoNilpotentIdeals (A ⊗[K] A)) : HasNoNilpotentIdeals A := by
  rw [CommRing.hasNoNilpotentIdeals_iff_isReduced] at h ⊢
  by_cases htriv : Subsingleton A
  · have : Subsingleton A := htriv
    infer_instance
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp htriv
    have hinj : Function.Injective (Algebra.linearMap K A) := RingHom.injective (algebraMap K A)
    obtain ⟨g, hg⟩ := (Algebra.linearMap K A).exists_leftInverse_of_injective
      (by rw [LinearMap.ker_eq_bot]; exact hinj)
    have hg1 : g 1 = 1 := by
      simpa using LinearMap.congr_fun hg (1 : K)
    refine ⟨fun x ⟨n, hxn⟩ ↦ ?_⟩
    have htmul_nil : IsNilpotent (x ⊗ₜ[K] (1 : A)) := by
      refine ⟨n, ?_⟩
      have hpow : (x ⊗ₜ[K] (1 : A)) ^ n =
          (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A) (x ^ n) :=
        (map_pow (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A) x n).symm
      rw [hpow, hxn, map_zero]
    have htmul_zero : x ⊗ₜ[K] (1 : A) = 0 := htmul_nil.eq_zero
    have happly := congr_arg
      (fun z : A ⊗[K] A ↦ (TensorProduct.rid K A) (LinearMap.lTensor A g z)) htmul_zero
    simpa [LinearMap.lTensor_tmul, hg1] using happly

/-- Tensor-square criterion for semisimplicity: if `K` is a field and `A` is an Artinian
commutative `K`-algebra such that `A ⊗[K] A` is semisimple, then `A` is semisimple. -/
theorem isSemisimpleRing_of_tensorProduct (K : Type u) (A : Type v) [Field K] [CommRing A]
    [Algebra K A] [IsArtinianRing A] [IsSemisimpleRing (A ⊗[K] A)] : IsSemisimpleRing A := by
  rw [IsArtinianRing.isSemisimpleRing_iff_hasNoNilpotentIdeals]
  refine hasNoNilpotentIdeals_of_tensorProduct K A ?_
  rw [CommRing.hasNoNilpotentIdeals_iff_isReduced]
  infer_instance

/-- Tensor-square criterion for exactness: if `K` is a field and `A` is an Artinian commutative
`K`-algebra such that `A ⊗[K] A` is an exact algebra, then `A` is an exact algebra. -/
theorem isExactAlgebra_of_tensorProduct (K : Type u) (A : Type v) [Field K] [CommRing A]
    [Algebra K A] [IsArtinianRing A] (h : IsExactAlgebra (A ⊗[K] A)) : IsExactAlgebra A := by
  have : IsSemisimpleRing (A ⊗[K] A) := (isSemisimpleRing_iff_isExactAlgebra _).mpr h
  have : IsSemisimpleRing A := isSemisimpleRing_of_tensorProduct K A
  exact (isSemisimpleRing_iff_isExactAlgebra A).mp inferInstance

/-- The rational field `ℚ` is an exact algebra (`IsExactAlgebra ℚ`). -/
lemma isExactAlgebra_rat : IsExactAlgebra ℚ :=
  (isSemisimpleRing_iff_isExactAlgebra ℚ).mp inferInstance

/-- The ring `ZMod 4` has a nonzero nilpotent ideal `(2)` and hence does not satisfy
`HasNoNilpotentIdeals (ZMod 4)`. -/
lemma not_hasNoNilpotentIdeals_zmod_four : ¬ HasNoNilpotentIdeals (ZMod 4) := by
  rw [CommRing.hasNoNilpotentIdeals_iff_isReduced]
  intro hred
  have : IsReduced (ZMod 4) := hred
  exact absurd (IsNilpotent.eq_zero (x := (2 : ZMod 4)) ⟨2, rfl⟩) (by decide)

/-- The rational field `ℚ` has no nonzero nilpotent ideals (`HasNoNilpotentIdeals ℚ`). -/
lemma hasNoNilpotentIdeals_rat : HasNoNilpotentIdeals ℚ := by
  rw [CommRing.hasNoNilpotentIdeals_iff_isReduced]
  infer_instance

/-- The ring `ZMod 4` is not an exact algebra (`¬ IsExactAlgebra (ZMod 4)`). -/
lemma not_isExactAlgebra_zmod_four : ¬ IsExactAlgebra (ZMod 4) := fun hex ↦
  not_hasNoNilpotentIdeals_zmod_four <|
    (IsArtinianRing.isSemisimpleRing_iff_hasNoNilpotentIdeals (ZMod 4)).mp <|
      (isSemisimpleRing_iff_isExactAlgebra (ZMod 4)).mpr hex

/-- The rational field `ℚ` is a finite direct product of simple rings
(`IsFiniteProductOfSimpleRings ℚ`). -/
lemma isFiniteProductOfSimpleRings_rat : IsFiniteProductOfSimpleRings ℚ :=
  (IsArtinianRing.isSemisimpleRing_iff_isFiniteProductOfSimpleRings ℚ).mp inferInstance

/-- The ring `ZMod 4` is not a finite direct product of simple rings
(`¬ IsFiniteProductOfSimpleRings (ZMod 4)`). -/
lemma not_isFiniteProductOfSimpleRings_zmod_four : ¬ IsFiniteProductOfSimpleRings (ZMod 4) :=
  fun hfp ↦ not_hasNoNilpotentIdeals_zmod_four <|
    (IsArtinianRing.isSemisimpleRing_iff_hasNoNilpotentIdeals (ZMod 4)).mp <|
      (IsArtinianRing.isSemisimpleRing_iff_isFiniteProductOfSimpleRings (ZMod 4)).mpr hfp

end ExactAlgebras

section IndecomposableRings

universe u v

/-- A semiring `A` is *indecomposable* (or *connected*) if it is nontrivial and every central
idempotent element `e ∈ Subsemiring.center A` satisfying `IsIdempotentElem e` equals `0` or `1`. -/
def IsIndecomposableRing (A : Type u) [Semiring A] : Prop :=
  Nontrivial A ∧ ∀ e ∈ Subsemiring.center A, IsIdempotentElem e → e = 0 ∨ e = 1

/-- Definitional equation for `IsIndecomposableRing A`. -/
theorem isIndecomposableRing_def (A : Type u) [Semiring A] :
    IsIndecomposableRing A =
      (Nontrivial A ∧ ∀ e ∈ Subsemiring.center A, IsIdempotentElem e → e = 0 ∨ e = 1) :=
  rfl

/-- Logical unfolding of `IsIndecomposableRing A`. -/
@[simp, grind =]
theorem isIndecomposableRing_iff (A : Type u) [Semiring A] :
    IsIndecomposableRing A ↔
      Nontrivial A ∧ ∀ e ∈ Subsemiring.center A, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  Iff.rfl

/-- A ring `A` is indecomposable if and only if `A` is nontrivial and its set
`TauCeti.centralIdempotents A` of central idempotents equals `{0, 1}`. -/
theorem isIndecomposableRing_iff_centralIdempotents (A : Type u) [Ring A] :
    IsIndecomposableRing A ↔ Nontrivial A ∧ TauCeti.centralIdempotents A = {0, 1} := by
  rw [isIndecomposableRing_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h e he_center he_idem ↦ ?_⟩
  · refine Set.Subset.antisymm (fun e he ↦ ?_) ?_
    · obtain ⟨he_idem, he_center⟩ := TauCeti.mem_centralIdempotents.mp he
      have he_semi : e ∈ Subsemiring.center A :=
        Subsemiring.mem_center_iff.mpr (Subring.mem_center_iff.mp he_center)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h e he_semi he_idem
    · rintro e (rfl | rfl)
      · exact TauCeti.zero_mem_centralIdempotents
      · exact TauCeti.one_mem_centralIdempotents
  · have he_ring : e ∈ Subring.center A :=
      Subring.mem_center_iff.mpr (Subsemiring.mem_center_iff.mp he_center)
    have he_mem : e ∈ TauCeti.centralIdempotents A :=
      TauCeti.mem_centralIdempotents.mpr ⟨he_idem, he_ring⟩
    simpa only [h, Set.mem_insert_iff, Set.mem_singleton_iff] using he_mem

/-- For a commutative semiring `A`, `Subsemiring.center A = ⊤`, so `IsIndecomposableRing A` holds
if and only if `A` is nontrivial and every idempotent element of `A` equals `0` or `1`. -/
theorem CommSemiring.isIndecomposableRing_iff (A : Type u) [CommSemiring A] :
    IsIndecomposableRing A ↔ Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  simp [Subsemiring.center_eq_top]

/-- A commutative ring `A` is indecomposable as a ring if and only if it is indecomposable as a
left module over itself (`TauCeti.IsIndecomposableModule A A`). -/
theorem CommRing.isIndecomposableRing_iff_isIndecomposableModule_self (A : Type u) [CommRing A] :
    IsIndecomposableRing A ↔ TauCeti.IsIndecomposableModule A A :=
  (CommSemiring.isIndecomposableRing_iff A).trans
    (TauCeti.isIndecomposableModule_self_iff A).symm

/-- A semiring isomorphism `e : A ≃+* B` (across arbitrary universes) transports
`IsIndecomposableRing` from `A` to `B`. -/
theorem RingEquiv.isIndecomposableRing {A : Type u} {B : Type v} [Semiring A] [Semiring B]
    (e : A ≃+* B) (hA : IsIndecomposableRing A) : IsIndecomposableRing B := by
  obtain ⟨hnt, hcenter⟩ := hA
  have : Nontrivial A := hnt
  refine ⟨e.symm.toEquiv.nontrivial, fun b hb_center hb_idem ↦ ?_⟩
  have ha_center : e.symm b ∈ Subsemiring.center A := by
    rw [Subsemiring.mem_center_iff] at hb_center ⊢
    intro a
    apply e.injective
    simp [map_mul, hb_center (e a)]
  have ha_idem : IsIdempotentElem (e.symm b) := by
    rw [IsIdempotentElem, ← map_mul, hb_idem.eq]
  rcases hcenter (e.symm b) ha_center ha_idem with h0 | h1
  · left
    simpa using congr_arg e h0
  · right
    simpa using congr_arg e h1

/-- Invariance of `IsIndecomposableRing` across a semiring isomorphism `e : A ≃+* B` between
semirings in independent universes. -/
theorem RingEquiv.isIndecomposableRing_iff {A : Type u} {B : Type v} [Semiring A] [Semiring B]
    (e : A ≃+* B) :
    IsIndecomposableRing A ↔ IsIndecomposableRing B :=
  ⟨e.isIndecomposableRing, e.symm.isIndecomposableRing⟩

/-- A direct product `A × B` of two nontrivial semirings (in arbitrary universes) is never
indecomposable, as witnessed by the central idempotent `(1, 0)`. -/
lemma not_isIndecomposableRing_prod (A : Type u) (B : Type v) [Semiring A] [Semiring B]
    [Nontrivial A] [Nontrivial B] : ¬ IsIndecomposableRing (A × B) := by
  rintro ⟨_, h⟩
  have hcenter : ((1 : A), (0 : B)) ∈ Subsemiring.center (A × B) := by
    rw [Subsemiring.mem_center_iff]
    rintro ⟨a, b⟩
    ext <;> simp
  have hidem : IsIdempotentElem ((1 : A), (0 : B)) := by
    ext <;> simp
  rcases h ((1 : A), (0 : B)) hcenter hidem with h0 | h1
  · exact one_ne_zero (Prod.ext_iff.mp h0).1
  · exact zero_ne_one (Prod.ext_iff.mp h1).2

/-- The nontrivial product ring `ℚ × ℚ` is not indecomposable (`¬ IsIndecomposableRing (ℚ × ℚ)`). -/
lemma not_isIndecomposableRing_rat_prod : ¬ IsIndecomposableRing (ℚ × ℚ) :=
  not_isIndecomposableRing_prod ℚ ℚ

/-- Every simple ring `A` (commutative or noncommutative) is indecomposable, since its central
idempotents are precisely `0` and `1` (`TauCeti.centralIdempotents_eq_pair`). -/
theorem IsSimpleRing.isIndecomposableRing (A : Type u) [Ring A] [IsSimpleRing A] :
    IsIndecomposableRing A :=
  (isIndecomposableRing_iff_centralIdempotents A).mpr
    ⟨inferInstance, TauCeti.centralIdempotents_eq_pair A⟩

/-- Every commutative simple ring has no nonzero nilpotent ideals. -/
theorem CommRing.hasNoNilpotentIdeals_of_isSimpleRing (A : Type u) [CommRing A] [IsSimpleRing A] :
    HasNoNilpotentIdeals A := by
  intro I ⟨n, hn⟩
  rcases eq_bot_or_eq_top I.asIdeal with hbot | htop
  · exact TwoSidedIdeal.orderIsoIdeal.injective hbot
  · rw [htop, Ideal.top_pow, Submodule.zero_eq_bot] at hn
    exact False.elim (bot_ne_top hn.symm)

/-- If `B` is a unital subring of a commutative ring `A` and `I : Ideal B` is a nilpotent ideal of
`B`, then the extended ideal `Ideal.map B.subtype I` in `A` is nilpotent. -/
lemma Subring.isNilpotent_map_ideal {A : Type u} [CommRing A] (B : Subring A) {I : Ideal B}
    (hI : IsNilpotent I) : IsNilpotent (Ideal.map B.subtype I) := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, ?_⟩
  rw [← Ideal.map_pow, hn, Submodule.zero_eq_bot, Ideal.map_bot, Submodule.zero_eq_bot]

/-- Every unital subring `B` of a commutative ring `A` with no nonzero nilpotent ideals has no
nonzero nilpotent ideals. -/
theorem Subring.hasNoNilpotentIdeals {A : Type u} [CommRing A] (hA : HasNoNilpotentIdeals A)
    (B : Subring A) : HasNoNilpotentIdeals B := by
  intro I hI
  have hmap_bot : Ideal.map B.subtype I.asIdeal = ⊥ :=
    ideal_eq_bot_of_hasNoNilpotentIdeals hA (Subring.isNilpotent_map_ideal B hI)
  refine twoSidedIdeal_eq_bot_of_forall fun x hx ↦ B.subtype_injective ?_
  rw [map_zero, ← Ideal.mem_bot, ← hmap_bot]
  exact Ideal.mem_map_of_mem B.subtype (I.mem_asIdeal.mpr hx)

/-- Every unital `R`-subalgebra `B` of a commutative `R`-algebra `A` with no nonzero nilpotent
ideals has no nonzero nilpotent ideals. -/
theorem Subalgebra.hasNoNilpotentIdeals {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] (hA : HasNoNilpotentIdeals A) (B : Subalgebra R A) :
    HasNoNilpotentIdeals B :=
  Subring.hasNoNilpotentIdeals hA B.toSubring

/-- Every Artinian unital `R`-subalgebra `B` of a commutative semisimple `R`-algebra `A` is a
semisimple ring. -/
theorem Subalgebra.isSemisimpleRing_of_isSemisimpleRing {R : Type u} {A : Type v} [CommRing R]
    [CommRing A] [Algebra R A] [IsSemisimpleRing A] (B : Subalgebra R A) [IsArtinianRing B] :
    IsSemisimpleRing B := by
  have hA : HasNoNilpotentIdeals A := by
    rw [CommRing.hasNoNilpotentIdeals_iff_isReduced]
    infer_instance
  have hB : HasNoNilpotentIdeals B := Subalgebra.hasNoNilpotentIdeals hA B
  rw [CommRing.hasNoNilpotentIdeals_iff_isReduced] at hB
  exact IsArtinianRing.isSemisimpleRing_of_isReduced B

/-- In a commutative semisimple ring `A`, every ideal `I : Ideal A` contains an idempotent element
`e ∈ I` acting as a multiplicative identity on `I` (`∀ x ∈ I, x * e = x`). -/
theorem Ideal.exists_idempotent_of_isSemisimpleRing {A : Type u} [CommRing A] [IsSemisimpleRing A]
    (I : Ideal A) : ∃ e ∈ I, IsIdempotentElem e ∧ ∀ x ∈ I, x * e = x := by
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  have hsup : I ⊔ J = ⊤ := hIJ.sup_eq_top
  have h1 : (1 : A) ∈ I ⊔ J := by
    rw [hsup]
    trivial
  obtain ⟨e, heI, f, hfJ, hef⟩ := Submodule.mem_sup.mp h1
  have hmul_e : ∀ x ∈ I, x * e = x := by
    intro x hx
    have hxfI : x * f ∈ I := by
      rw [mul_comm]
      exact I.mul_mem_left f hx
    have hxfJ : x * f ∈ J := J.mul_mem_left x hfJ
    have hxf0 : x * f = 0 := by
      have hmem : x * f ∈ I ⊓ J := ⟨hxfI, hxfJ⟩
      rwa [hIJ.inf_eq_bot, Submodule.mem_bot] at hmem
    calc
      x * e = x * (e + f) - x * f := by ring
      _ = x * 1 - 0 := by rw [hef, hxf0]
      _ = x := by ring
  refine ⟨e, heI, ?_, hmul_e⟩
  exact hmul_e e heI

/-- If `e ∈ I` acts as a multiplicative identity on an ideal `I : Ideal A` (`∀ x ∈ I, x * e = x`),
then `I` equals the principal ideal `Ideal.span {e}` generated by `e`. -/
lemma Ideal.span_singleton_eq_of_isIdempotent_unit {A : Type u} [CommRing A] {I : Ideal A} {e : A}
    (heI : e ∈ I) (hmul : ∀ x ∈ I, x * e = x) : Ideal.span {e} = I := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    exact heI
  · intro x hx
    exact Ideal.mem_span_singleton.mpr ⟨x, (hmul x hx).symm.trans (mul_comm x e)⟩

/-- Given a commutative semisimple ring `A`, a semiring `R`, an `R`-module structure on `A`, an
ideal `B : Ideal A`, and an `R`-submodule `I : Submodule R A` contained in `B` such that `b * x` is
nilpotent in `A` for all `b ∈ B` and `x ∈ I`, we have `I = ⊥`. -/
theorem Ideal.eq_bot_of_le_of_mul_isNilpotent {R : Type u} {A : Type v} [Semiring R]
    [CommRing A] [Module R A] [IsSemisimpleRing A] {B : Ideal A} {I : Submodule R A}
    (hIB : ∀ x ∈ I, x ∈ B) (hnil : ∀ b ∈ B, ∀ x ∈ I, IsNilpotent (b * x)) : I = ⊥ := by
  obtain ⟨e, heB, _, he_unit⟩ := Ideal.exists_idempotent_of_isSemisimpleRing B
  refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot R).mpr ?_
  have hxe : e * x = x := (mul_comm e x).trans (he_unit x (hIB x hx))
  exact (hxe ▸ hnil e heB x hx).eq_zero

/-- A commutative semisimple ring that is indecomposable is a simple ring. -/
theorem CommRing.isSimpleRing_of_isSemisimpleRing_of_isIndecomposableRing (A : Type u)
    [CommRing A] [IsSemisimpleRing A] (hind : IsIndecomposableRing A) : IsSimpleRing A := by
  obtain ⟨hnt, hidem⟩ := (CommSemiring.isIndecomposableRing_iff A).mp hind
  have : Nontrivial A := hnt
  refine ⟨⟨fun I ↦ ?_⟩⟩
  obtain ⟨e, heI, he_idem, he_unit⟩ := Ideal.exists_idempotent_of_isSemisimpleRing I.asIdeal
  rcases hidem e he_idem with rfl | rfl
  · left
    have hbot : I.asIdeal = ⊥ := by
      rw [← Ideal.span_singleton_eq_of_isIdempotent_unit heI he_unit, Ideal.span_singleton_eq_bot]
    exact TwoSidedIdeal.orderIsoIdeal.injective hbot
  · right
    apply TwoSidedIdeal.orderIsoIdeal.injective
    exact (Ideal.eq_top_iff_one I.asIdeal).mpr heI

/-- A commutative exact algebra that is indecomposable is a simple ring. -/
theorem CommRing.isSimpleRing_of_isExactAlgebra_of_isIndecomposableRing (A : Type u) [CommRing A]
    (hex : IsExactAlgebra A) (hind : IsIndecomposableRing A) : IsSimpleRing A := by
  have : IsSemisimpleRing A := (isSemisimpleRing_iff_isExactAlgebra A).mpr hex
  exact CommRing.isSimpleRing_of_isSemisimpleRing_of_isIndecomposableRing A hind

/-- Every commutative simple ring is indecomposable (`IsIndecomposableRing A`). -/
theorem CommRing.isIndecomposableRing_of_isSimpleRing (A : Type u) [CommRing A] [IsSimpleRing A] :
    IsIndecomposableRing A :=
  IsSimpleRing.isIndecomposableRing A

/-- A commutative semisimple ring `A` is indecomposable if and only if `A` is a simple ring. -/
theorem CommRing.isIndecomposableRing_iff_isSimpleRing_of_isSemisimpleRing (A : Type u)
    [CommRing A] [IsSemisimpleRing A] : IsIndecomposableRing A ↔ IsSimpleRing A :=
  ⟨CommRing.isSimpleRing_of_isSemisimpleRing_of_isIndecomposableRing A,
    fun _ ↦ CommRing.isIndecomposableRing_of_isSimpleRing A⟩

/-- A commutative exact algebra `A` is indecomposable if and only if `A` is a simple ring. -/
theorem CommRing.isIndecomposableRing_iff_isSimpleRing_of_isExactAlgebra (A : Type u)
    [CommRing A] (hex : IsExactAlgebra A) : IsIndecomposableRing A ↔ IsSimpleRing A :=
  ⟨CommRing.isSimpleRing_of_isExactAlgebra_of_isIndecomposableRing A hex,
    fun _ ↦ CommRing.isIndecomposableRing_of_isSimpleRing A⟩

/-- Every field `K` is an indecomposable ring (`IsIndecomposableRing K`). -/
theorem Field.isIndecomposableRing (K : Type u) [Field K] : IsIndecomposableRing K :=
  IsSimpleRing.isIndecomposableRing K

/-- The rational field `ℚ` is an indecomposable ring (`IsIndecomposableRing ℚ`). -/
lemma isIndecomposableRing_rat : IsIndecomposableRing ℚ :=
  Field.isIndecomposableRing ℚ

/-- Over a commutative indecomposable semisimple ring `A`, every nontrivial `A`-module `M` (in any
universe `v`) is faithfully flat over `A`. -/
theorem Module.faithfullyFlat_of_isSemisimpleRing_of_isIndecomposableRing {A : Type u}
    [CommRing A] [IsSemisimpleRing A] (hind : IsIndecomposableRing A) (M : Type v)
    [AddCommGroup M] [Module A M] [Nontrivial M] : Module.FaithfullyFlat A M := by
  have : IsSimpleRing A :=
    CommRing.isSimpleRing_of_isSemisimpleRing_of_isIndecomposableRing A hind
  have : Module.Projective A M := Module.projective_of_isSemisimpleRing A M
  have : Module.Flat A M := inferInstance
  refine ⟨fun m hm htop ↦ ?_⟩
  rcases eq_bot_or_eq_top m with rfl | rfl
  · rw [Submodule.bot_smul] at htop
    exact bot_ne_top htop
  · exact hm.ne_top rfl

/-- Over a commutative indecomposable exact algebra `A`, every nontrivial `A`-module `M` (in any
universe `v`) is faithfully flat over `A`. -/
theorem Module.faithfullyFlat_of_isExactAlgebra_of_isIndecomposableRing {A : Type u} [CommRing A]
    (hex : IsExactAlgebra A) (hind : IsIndecomposableRing A) (M : Type v) [AddCommGroup M]
    [Module A M] [Nontrivial M] : Module.FaithfullyFlat A M := by
  have : IsSemisimpleRing A := (isSemisimpleRing_iff_isExactAlgebra A).mpr hex
  exact Module.faithfullyFlat_of_isSemisimpleRing_of_isIndecomposableRing hind M

end IndecomposableRings
