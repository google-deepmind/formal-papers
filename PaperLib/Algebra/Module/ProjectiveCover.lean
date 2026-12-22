module

public import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
public import PaperLib.AlgebraicTopology.PoincareDuality.ProjectiveHomotopy
public import PaperLib.LinearAlgebra.Projective.TraceIdeal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.Algebra.Module.StableEquivalent
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Semiperfect and Left Perfect Rings, Trace Ideals, Heller Stabilization, and Connected Spectra

This module develops four pillars of projective module theory on top of `TauCeti` and
`PaperLib`:

1. **Bass's semiperfect characterization and left perfect rings**: permanence of
   `TauCeti.IsProjectiveCover` under finite products, superfluous lifts, and semilinear
   equivalences; cyclic-quotient and finitely-generated `↔` characterizations of
   `TauCeti.IsSemiperfectRing R` built on upstream `TauCeti.isSemiperfectRing_tfae` and
   `TauCeti.exists_isProjectiveCover_of_isSemiperfectRing`; and `Ring.IsLeftPerfect`, its
   semiprimary sufficiency, `RingEquiv` invariance, and implication of `TauCeti.IsSemiperfectRing`.
2. **Trace ideal of a module and projective idempotence**: `Module.traceIdeal R M` over any
   semiring `R`, its two-sided ideal instance, finite dual-evaluation membership criterion,
   `LinearEquiv` invariance, binary product additivity, bridge to `TauCeti.Module.IsGenerator`,
   dual-basis generation `traceIdeal R P • ⊤ = ⊤`, and idempotence `(traceIdeal R P) ^ 2 =
   traceIdeal R P` for projective modules.
3. **Heller–Schanuel stable isomorphism theorem**: homotopy invariance of
   `PaperLib.LinearMap.IsProjectiveHomotopyEquiv`, Heller's morphism-level and module-level
   stabilization equivalences via `A × P ≃ₗ[R] B × Q` (`P, Q` projective), Schanuel syzygy
   invariance, and comparison with `TauCeti.StableEquivalent`.
4. **Prime spectrum connectedness and separation witnesses**: unconditional equivalence
   `ConnectedSpace (PrimeSpectrum R) ↔ TauCeti.IsIndecomposableModule R R` over any commutative
   ring `R`, together with `[Nontrivial]` separation witnesses over `ℤ`, `ZMod 4`, and `ZMod 6`.

## Main declarations

- `Ring.IsLeftPerfect`, `Ring.IsLeftPerfect.of_isSemiprimaryRing`,
  `Ring.IsLeftPerfect.isSemiperfectRing`, `RingEquiv.isLeftPerfect_iff`
- `TauCeti.isSemiperfectRing_iff_forall_quotient_ideal`,
  `TauCeti.isSemiperfectRing_iff_forall_finite`,
  `RingEquiv.isSemiperfectRing_iff`
- `Module.traceIdeal`, `Module.apply_mem_traceIdeal`, `Module.mem_traceIdeal_iff`,
  `Module.traceIdeal_prod`, `Module.isGenerator_iff_traceIdeal_eq_top`,
  `Module.mem_traceIdeal_smul_top`, `Module.traceIdeal_smul_top`,
  `Module.traceIdeal_sq_of_projective`
- `LinearMap.isProjectiveHomotopyEquiv_iff_exists_finsupp_linearEquiv`,
  `LinearMap.isProjectiveHomotopyEquiv_iff_exists_linearEquiv_projectiveHomotopic`,
  `LinearMap.isProjectiveHomotopyEquiv_iff_exists_linearEquiv_eq`,
  `LinearMap.isProjectiveHomotopyEquiv_tfae`,
  `Module.isProjectiveHomotopyEquiv_iff_exists_linearEquiv`,
  `Module.isProjectiveHomotopyEquiv_ker_of_surjective`,
  `TauCeti.StableEquivalent.isProjectiveHomotopyEquiv`
- `PrimeSpectrum.connectedSpace_iff_isIndecomposableModule_self`,
  `TauCeti.not_isSemiperfectRing_int`,
  `Ring.zmod_four_isLeftPerfect_and_isIndecomposableModule`,
  `Ring.zmod_six_isLeftPerfect_and_not_isIndecomposableModule`
-/

@[expose] public section

/-! ### Projective cover permanence, Bass's semiperfect characterization, and left perfect rings -/

namespace TauCeti

section CoverPermanence

/-- Finite indexed products of projective covers are projective covers. -/
theorem IsProjectiveCover.pi {R ι : Type*} [Semiring R] [Finite ι]
    {P M : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {f : ∀ i, P i →ₗ[R] M i}
    (hf : ∀ i, IsProjectiveCover (f i)) :
    IsProjectiveCover (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) where
  projective := by
    classical
    let _ := Fintype.ofFinite ι
    have (i : ι) : Module.Projective R (P i) := (hf i).projective
    exact Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype R ι P)
  surjective y := ⟨fun i ↦ ((hf i).surjective (y i)).choose,
    funext fun i ↦ ((hf i).surjective (y i)).choose_spec⟩
  isSuperfluous_ker := by
    classical
    let _ := Fintype.ofFinite ι
    have hsup (s : Finset ι) : IsSuperfluous (s.sup fun i ↦
        Submodule.map (LinearMap.single R P i) (LinearMap.ker (f i))) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.sup_insert]
        exact ((hf a).isSuperfluous_ker.map (LinearMap.single R P a)).sup ih
    refine (hsup Finset.univ).mono fun x hx ↦ ?_
    rw [← Finset.univ_sum_single x]
    exact Submodule.sum_mem _ fun i _ ↦ Finset.le_sup (f := fun j ↦
      Submodule.map (LinearMap.single R P j) (LinearMap.ker (f j)))
      (Finset.mem_univ i) ⟨x i, congrFun hx i, rfl⟩

/-- **Lifting a projective cover along a superfluous epimorphism.** If `g : M →ₗ[R] N` is
surjective with superfluous kernel and `f₀ : P →ₗ[R] N` is a projective cover of `N`, then `f₀`
lifts along `g` to a projective cover `f : P →ₗ[R] M`. -/
theorem IsProjectiveCover.exists_lift_of_surjective {R P M N : Type*} [Semiring R]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f₀ : P →ₗ[R] N} (hf₀ : IsProjectiveCover f₀) {g : M →ₗ[R] N} (hg : Function.Surjective g)
    (hgker : IsSuperfluous (LinearMap.ker g)) :
    ∃ f : P →ₗ[R] M, g ∘ₗ f = f₀ ∧ IsProjectiveCover f := by
  have := hf₀.projective
  obtain ⟨f, hgf⟩ := Module.projective_lifting_property g f₀ hg
  exact ⟨f, hgf, ‹_›, hgker.surjective_of_surjective_comp (by rw [hgf]; exact hf₀.surjective),
    hf₀.isSuperfluous_ker.mono (hgf ▸ LinearMap.ker_le_ker_comp f g)⟩

/-- Projective covers transport along semilinear equivalences over mutually inverse ring
homomorphisms. -/
theorem IsProjectiveCover.of_semilinearEquiv {R S P P' M M' : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module S P']
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
    (eP : P ≃ₛₗ[σ] P') (eM : M ≃ₛₗ[σ] M') {f : P →ₗ[R] M} {f' : P' →ₗ[S] M'}
    (hcomm : ∀ p, f' (eP p) = eM (f p)) (hf : IsProjectiveCover f) :
    IsProjectiveCover f' where
  projective := by have := hf.projective; exact Module.Projective.of_equiv eP
  surjective m' := by
    obtain ⟨p, hp⟩ := hf.surjective (eM.symm m')
    exact ⟨eP p, by rw [hcomm, hp, eM.apply_symm_apply]⟩
  isSuperfluous_ker := by
    rw [isSuperfluous_iff]; intro K hK
    let φ := Submodule.orderIsoMapComap eP
    have hker : φ (LinearMap.ker f) = LinearMap.ker f' := by
      ext p'; obtain ⟨p, rfl⟩ := eP.surjective p'; simp [φ, LinearMap.mem_ker, hcomm]
    have hsup : LinearMap.ker f ⊔ φ.symm K = ⊤ :=
      φ.injective (by rw [map_sup, hker, φ.apply_symm_apply, hK, OrderIso.map_top])
    exact φ.symm.injective
      ((hf.isSuperfluous_ker.eq_top_of_sup_eq_top hsup).trans (OrderIso.map_top φ.symm).symm)

end CoverPermanence

section BassSemiperfect
universe u v
variable {R : Type u} [Ring R]

/-- **Bass's Supplement Lemma**: if a cyclic quotient `R ⧸ K` admits a projective cover, then `R`
splits into complementary left ideals `A` and `B` with `B ≤ K` and `A ⊓ K` superfluous in `R`
(hence `A ⊓ K ≤ Ring.jacobson R`). -/
theorem exists_isCompl_le_and_inf_isSuperfluous_of_isProjectiveCover {K : Ideal R}
    {P : Type*} [AddCommGroup P] [Module R P] {f : P →ₗ[R] R ⧸ K} (hf : IsProjectiveCover f) :
    ∃ A B : Ideal R, IsCompl A B ∧ B ≤ K ∧ IsSuperfluous (A ⊓ K) := by
  obtain ⟨h, hfh, hsurj⟩ := hf.exists_surjective K.mkQ_surjective
  have := hf.projective
  obtain ⟨s, hs⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let p : Module.End R R := s ∘ₗ h
  have hp : IsIdempotentElem p :=
    LinearMap.ext fun x ↦ by simpa [p] using congrArg s (LinearMap.congr_fun hs (h x))
  have hrange : LinearMap.range p = LinearMap.range s := by
    refine le_antisymm (LinearMap.range_comp_le_range h s) ?_
    rintro _ ⟨x, rfl⟩; exact ⟨s x, by simpa [p] using congrArg s (LinearMap.congr_fun hs x)⟩
  have hker : LinearMap.ker p = LinearMap.ker h := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [p, LinearMap.mem_ker.mp hx]⟩
    have hsx : (h ∘ₗ s) (h x) = 0 := by simpa [p] using congrArg h (hx : p x = 0)
    rwa [hs, LinearMap.id_apply] at hsx
  refine ⟨LinearMap.range s, LinearMap.ker h,
    hrange ▸ hker ▸ LinearMap.IsIdempotentElem.isCompl hp,
    fun x hx ↦ by rw [← Submodule.ker_mkQ K, ← hfh]; exact LinearMap.ker_le_ker_comp h f hx, ?_⟩
  refine (hf.isSuperfluous_ker.map s).mono ?_
  rintro _ ⟨⟨x, rfl⟩, hxK⟩; refine ⟨x, ?_, rfl⟩; change f x = 0
  have hmk : (f ∘ₗ h) (s x) = 0 := hfh ▸ (Submodule.Quotient.mk_eq_zero K).mpr hxK
  rwa [LinearMap.comp_apply, show h (s x) = x from LinearMap.congr_fun hs x] at hmk

/-- **Bass's Cyclic-Quotient Characterization**: a ring `R : Type u` is semiperfect if and only if
every cyclic left `R`-module `R ⧸ I` (`I : Ideal R`) admits a projective cover in `Type u`. -/
theorem isSemiperfectRing_iff_forall_quotient_ideal :
    IsSemiperfectRing R ↔ ∀ I : Ideal R, ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P)
      (f : P →ₗ[R] R ⧸ I), IsProjectiveCover f where
  mp _ I := exists_isProjectiveCover_of_isSemiperfectRing (R ⧸ I)
  mpr hcov := (isSemiperfectRing_tfae.out 1 4).mpr <| by
    intro S _ _ _
    have := IsSimpleModule.nontrivial R S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S s
    have hsurj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top]
      exact (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦
        hs ((Submodule.mem_bot R).mp (hbot ▸ ⟨1, one_smul R s⟩))
    let e : (R ⧸ LinearMap.ker φ) ≃ₗ[R] S := φ.quotKerEquivOfSurjective hsurj
    obtain ⟨P, _, _, f, hf⟩ := hcov (LinearMap.ker φ)
    exact ⟨P, inferInstance, inferInstance, e.toLinearMap ∘ₗ f,
      hf.comp e.surjective (by rw [e.ker]; exact isSuperfluous_bot)⟩

/-- **Bass's Finitely-Generated Characterization**: a ring `R : Type u` is semiperfect if and only
if every finitely generated left `R`-module in `Type u` admits a projective cover in `Type u`. -/
theorem isSemiperfectRing_iff_forall_finite :
    IsSemiperfectRing R ↔ ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
        IsProjectiveCover f :=
  isSemiperfectRing_tfae.out 1 3

/-- Semiperfectness is invariant under ring equivalences across arbitrary universes. -/
theorem _root_.RingEquiv.isSemiperfectRing_iff {S : Type v} [Ring S] (e : R ≃+* S) :
    IsSemiperfectRing R ↔ IsSemiperfectRing S :=
  ⟨fun _ ↦ e.isSemiperfectRing, fun _ ↦ e.symm.isSemiperfectRing⟩

end BassSemiperfect

end TauCeti

namespace Ring
universe u v

/-- A ring `R : Type u` is **left perfect** (in the sense of Bass) if every left `R`-module in
`Type u` admits a projective cover in `Type u`. -/
class IsLeftPerfect (R : Type u) [Ring R] : Prop where
  /-- Every left `R`-module in `Type u` admits a projective cover in `Type u`. -/
  exists_isProjectiveCover : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f

@[simp, grind =] theorem isLeftPerfect_iff {R : Type u} [Ring R] :
    IsLeftPerfect R ↔ ∀ (M : Type u) [AddCommGroup M] [Module R M],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
        TauCeti.IsProjectiveCover f := ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Ring.IsLeftPerfect`. -/
theorem isLeftPerfect_def (R : Type u) [Ring R] :
    IsLeftPerfect R = ∀ (M : Type u) [AddCommGroup M] [Module R M],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
        TauCeti.IsProjectiveCover f := propext isLeftPerfect_iff

/-- **Every semiprimary ring is left perfect**: `TauCeti.exists_isProjectiveCover` covers every
module by a direct summand of the free module on its underlying set. -/
instance IsLeftPerfect.of_isSemiprimaryRing {R : Type u} [Ring R] [IsSemiprimaryRing R] :
    IsLeftPerfect R where
  exists_isProjectiveCover M _ _ := by
    obtain ⟨P, hP⟩ := TauCeti.exists_isProjectiveCover R M
    exact ⟨↥P, inferInstance, inferInstance, Finsupp.linearCombination R id ∘ₗ P.subtype, hP⟩

/-- Every ring that is module-finite over a compatible Artinian ring (in particular, any
finite-dimensional algebra over a field) is left perfect. -/
theorem IsLeftPerfect.of_finite (K : Type v) [Ring K] [IsArtinianRing K] (A : Type u) [Ring A]
    [Module K A] [IsScalarTower K A A] [Module.Finite K A] : IsLeftPerfect A :=
  have : IsArtinianRing A := .of_finite K A
  inferInstance

/-- **Every left perfect ring is semiperfect.** -/
instance IsLeftPerfect.isSemiperfectRing {R : Type u} [Ring R] [IsLeftPerfect R] :
    TauCeti.IsSemiperfectRing R :=
  TauCeti.isSemiperfectRing_iff_forall_quotient_ideal.mpr fun I ↦
    IsLeftPerfect.exists_isProjectiveCover (R ⧸ I)

private lemma isLeftPerfect_of_ringEquiv {A B : Type u} [Ring A] [Ring B] (φ : A ≃+* B)
    (hA : IsLeftPerfect A) : IsLeftPerfect B where
  exists_isProjectiveCover M _ _ := by
    let σ : A →+* B := φ.toRingHom; let τ : B →+* A := φ.symm.toRingHom
    have : RingHomInvPair σ τ := ⟨RingHom.ext φ.symm_apply_apply, RingHom.ext φ.apply_symm_apply⟩
    have : RingHomInvPair τ σ := ⟨RingHom.ext φ.apply_symm_apply, RingHom.ext φ.symm_apply_apply⟩
    let _ : Module A (ULift.{0} M) := Module.compHom (ULift.{0} M) σ
    obtain ⟨P, hAddP, hModP, f, hf⟩ :=
      @IsLeftPerfect.exists_isProjectiveCover A _ hA (ULift.{0} M) inferInstance inferInstance
    let _ : AddCommGroup P := hAddP; let _ : Module A P := hModP
    let instPB : Module B (ULift.{0} P) := Module.compHom (ULift.{0} P) τ
    let eP : P ≃ₛₗ[σ] ULift.{0} P :=
      { toFun p := ULift.up p, invFun p := p.down, left_inv _ := rfl, right_inv _ := rfl
        map_add' _ _ := rfl, map_smul' a p := congrArg ULift.up (by
          have := mul_smul (φ.symm (φ a)) 1 p; simp [σ, τ] at this ⊢) }
    let eM : ULift.{0} M ≃ₛₗ[σ] M :=
      { toFun m := m.down, invFun m := ULift.up m, left_inv _ := rfl, right_inv _ := rfl
        map_add' _ _ := rfl, map_smul' _ _ := rfl }
    let fB : ULift.{0} P →ₗ[B] M :=
      { toFun p := (f p.down).down, map_add' p q := congrArg ULift.down (f.map_add p.down q.down)
        map_smul' b p := by
          have hfp := congrArg ULift.down (f.map_smul (τ b) p.down)
          change (f ((τ b) • p.down)).down = b • (f p.down).down; rw [hfp]
          change φ (φ.symm b) • (f p.down).down = b • (f p.down).down; rw [φ.apply_symm_apply] }
    exact ⟨ULift.{0} P, inferInstance, instPB, fB,
      TauCeti.IsProjectiveCover.of_semilinearEquiv eP eM (fun _ ↦ rfl) hf⟩

/-- Left perfectness is invariant under ring equivalences within `Type u`. -/
theorem _root_.RingEquiv.isLeftPerfect_iff {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    IsLeftPerfect R ↔ IsLeftPerfect S :=
  ⟨isLeftPerfect_of_ringEquiv e, isLeftPerfect_of_ringEquiv e.symm⟩

end Ring

/-! ### Trace ideal of a module and projective idempotence -/

namespace Module

section ProjectiveTraceIdeal
variable {R P : Type*} [Semiring R] [AddCommMonoid P] [Module R P] [Projective R P]

/-- **Dual-basis trace membership**: every element `x` of a projective `R`-module `P` lies in
`Module.traceIdeal R P • ⊤`. -/
theorem mem_traceIdeal_smul_top (x : P) : x ∈ traceIdeal R P • (⊤ : Submodule R P) := by
  rw [traceIdeal_smul_top]
  exact Submodule.mem_top

/-- **Idempotence of the trace ideal of a projective module**: for any projective left `R`-module
`P` over any semiring `R`, `(Module.traceIdeal R P) ^ 2 = Module.traceIdeal R P`. -/
@[simp, grind =] theorem traceIdeal_sq_of_projective : (traceIdeal R P) ^ 2 = traceIdeal R P := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one, traceIdeal_mul_self]

end ProjectiveTraceIdeal

end Module

/-! ### Heller–Schanuel stable isomorphism theorem -/

section HellerSchanuel
universe u v w
namespace LinearMap
section Stabilization

variable {R : Type u} [Ring R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]

/-- Given a surjective linear map `π : Q →ₗ[R] B` from a projective `R`-module `Q`, a linear map
`f : A →ₗ[R] B` factors through a projective `R`-module if and only if `f` lifts along `π`. -/
theorem factorsThroughProjective_iff_exists_lift {Q : Type*} [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] {π : Q →ₗ[R] B} (hπ : Function.Surjective π) (f : A →ₗ[R] B) :
    PaperLib.LinearMap.FactorsThroughProjective f ↔ ∃ g : A →ₗ[R] Q, π ∘ₗ g = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦
    hg ▸ PaperLib.LinearMap.FactorsThroughProjective.of_comp g π⟩
  obtain ⟨P, _, _, _, g₀, h₀, rfl⟩ := (PaperLib.LinearMap.factorsThroughProjective_def f).mp hf
  obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property π h₀ hπ
  exact ⟨ℓ ∘ₗ g₀, by rw [← comp_assoc, hℓ]⟩

/-- Projective homotopy equivalences are invariant under projective homotopy. -/
theorem ProjectiveHomotopic.isProjectiveHomotopyEquiv {f f' : A →ₗ[R] B}
    (hhom : PaperLib.LinearMap.ProjectiveHomotopic f f')
    (hf : PaperLib.LinearMap.IsProjectiveHomotopyEquiv f) :
    PaperLib.LinearMap.IsProjectiveHomotopyEquiv f' := by
  rw [PaperLib.LinearMap.projectiveHomotopic_def] at hhom
  rw [PaperLib.LinearMap.isProjectiveHomotopyEquiv_def] at hf ⊢
  obtain ⟨g, hgf, hfg⟩ := hf
  exact ⟨g, (show LinearMap.id - g ∘ₗ f' = (LinearMap.id - g ∘ₗ f) + g ∘ₗ (f - f') by
      ext; simp [sub_eq_add_neg]) ▸ hgf.add (hhom.comp_left g),
    (show LinearMap.id - f' ∘ₗ g = (LinearMap.id - f ∘ₗ g) + (f - f') ∘ₗ g by
      ext; simp [sub_eq_add_neg]) ▸ hfg.add (hhom.comp_right g)⟩

/-- Two projectively homotopic maps are simultaneously projective homotopy equivalences or not. -/
theorem ProjectiveHomotopic.isProjectiveHomotopyEquiv_iff {f f' : A →ₗ[R] B}
    (hhom : PaperLib.LinearMap.ProjectiveHomotopic f f') :
    PaperLib.LinearMap.IsProjectiveHomotopyEquiv f ↔
      PaperLib.LinearMap.IsProjectiveHomotopyEquiv f' :=
  ⟨ProjectiveHomotopic.isProjectiveHomotopyEquiv hhom,
    ProjectiveHomotopic.isProjectiveHomotopyEquiv
      (PaperLib.LinearMap.ProjectiveHomotopic.symm hhom)⟩

private def hellerSplitEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : M →ₗ[R] N) (σ : N →ₗ[R] M)
    (h : p ∘ₗ σ = LinearMap.id) : M ≃ₗ[R] N × LinearMap.ker p where
  toFun z := (p z, ⟨z - σ (p z), by rw [mem_ker, map_sub, ← comp_apply, h, id_apply, sub_self]⟩)
  map_add' z₁ z₂ := by
    ext; · exact map_add p z₁ z₂
    simp only [Prod.mk_add_mk, Submodule.coe_add, map_add]; abel
  map_smul' r z := by ext <;> simp [smul_sub]
  invFun x := σ x.1 + x.2.val
  left_inv _ := by simp
  right_inv := fun ⟨_, k⟩ ↦ by ext <;> simp [← comp_apply, h, mem_ker.mp k.property]

private lemma hellerCoprod_comp_prod {Q : Type*} [AddCommGroup Q] [Module R Q]
    {f : A →ₗ[R] B} {g : B →ₗ[R] A} {v₁ : B →ₗ[R] Q} {v₂ : Q →ₗ[R] B}
    (hv : v₂ ∘ₗ v₁ = LinearMap.id - f ∘ₗ g) :
    (f.coprod v₂) ∘ₗ (g.prod v₁) = LinearMap.id := by
  ext b; have hvb : v₂ (v₁ b) = b - f (g b) := LinearMap.congr_fun hv b; simp [hvb]

private lemma hellerProjective_ker_coprod {P₀ Q : Type*}
    [AddCommGroup P₀] [Module R P₀] [AddCommGroup Q] [Module R Q]
    {f : A →ₗ[R] B} {g : B →ₗ[R] A} {u₁ : A →ₗ[R] P₀} {u₂ : P₀ →ₗ[R] A}
    {v₁ : B →ₗ[R] Q} {v₂ : Q →ₗ[R] B}
    (hu : u₂ ∘ₗ u₁ = LinearMap.id - g ∘ₗ f) (hv : v₂ ∘ₗ v₁ = LinearMap.id - f ∘ₗ g) :
    ∃ (i : LinearMap.ker (f.coprod v₂) →ₗ[R] P₀ × (Q × Q))
      (s : P₀ × (Q × Q) →ₗ[R] LinearMap.ker (f.coprod v₂)), s ∘ₗ i = LinearMap.id := by
  let α : A × Q →ₗ[R] P₀ × (Q × Q) :=
    { toFun z := (u₁ z.1, (z.2, v₁ (f z.1))), map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  let β : P₀ × (Q × Q) →ₗ[R] A × Q :=
    { toFun t := (u₂ t.1 - g (v₂ t.2.1), t.2.1 - t.2.2 - v₁ (v₂ t.2.1))
      map_add' _ _ := by ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
      map_smul' _ _ := by ext <;> simp [smul_sub] }
  let r : A × Q →ₗ[R] LinearMap.ker (f.coprod v₂) :=
    snd R B (LinearMap.ker (f.coprod v₂)) ∘ₗ
      (hellerSplitEquiv (f.coprod v₂) (g.prod v₁) (hellerCoprod_comp_prod hv)).toLinearMap
  refine ⟨α ∘ₗ (LinearMap.ker (f.coprod v₂)).subtype, r ∘ₗ β, LinearMap.ext fun k ↦ Subtype.ext ?_⟩
  rcases k with ⟨⟨a, q⟩, hk⟩; have hfq : f a + v₂ q = 0 := mem_ker.mp hk
  have hua : u₂ (u₁ a) = a - g (f a) := LinearMap.congr_fun hu a
  have hba : β (α (a, q)) = (a, q) := by
    ext
    · change u₂ (u₁ a) - g (v₂ q) = a; rw [hua, sub_sub, ← map_add, hfq, map_zero, sub_zero]
    · change q - v₁ (f a) - v₁ (v₂ q) = q; rw [sub_sub, ← map_add, hfq, map_zero, sub_zero]
  change ((r (β (α (a, q)))) : A × Q) = (a, q); rw [hba]
  change (a, q) - (g.prod v₁) ((f.coprod v₂) (a, q)) = (a, q)
  rw [mem_ker.mp hk, map_zero, sub_zero]

/-- **Constructive Heller Stabilization**: if `f : A →ₗ[R] B` is a projective homotopy equivalence,
there exist a projective `R`-module `Q` and a linear equivalence `e : (A × (B →₀ R)) ≃ₗ[R] (B × Q)`
with `(LinearMap.fst R B Q) ∘ₗ e.toLinearMap ∘ₗ (LinearMap.inl R A (B →₀ R)) = f`. -/
theorem IsProjectiveHomotopyEquiv.exists_finsupp_linearEquiv {f : A →ₗ[R] B}
    (hf : PaperLib.LinearMap.IsProjectiveHomotopyEquiv f) :
    ∃ (Q : Type (max u v w)) (_ : AddCommGroup Q) (_ : Module R Q)
      (_ : Module.Projective R Q) (e : (A × (B →₀ R)) ≃ₗ[R] (B × Q)),
      fst R B Q ∘ₗ e.toLinearMap ∘ₗ inl R A (B →₀ R) = f := by
  obtain ⟨g, hgf, hfg⟩ := (PaperLib.LinearMap.isProjectiveHomotopyEquiv_def f).mp hf
  have : Module.Projective R (A →₀ R) := .of_basis Finsupp.basisSingleOne
  have : Module.Projective R (B →₀ R) := .of_basis Finsupp.basisSingleOne
  let πA : (A →₀ R) →ₗ[R] A := Finsupp.linearCombination R _root_.id
  let πB : (B →₀ R) →ₗ[R] B := Finsupp.linearCombination R _root_.id
  obtain ⟨u₁, hu⟩ := (factorsThroughProjective_iff_exists_lift (π := πA)
    (Finsupp.linearCombination_surjective R Function.surjective_id) (LinearMap.id - g ∘ₗ f)).mp hgf
  obtain ⟨v₁, hv⟩ := (factorsThroughProjective_iff_exists_lift (π := πB)
    (Finsupp.linearCombination_surjective R Function.surjective_id) (LinearMap.id - f ∘ₗ g)).mp hfg
  obtain ⟨i, s, hsi⟩ := hellerProjective_ker_coprod hu hv
  have : Module.Projective R (LinearMap.ker (f.coprod πB)) := Module.Projective.of_split i s hsi
  let Q := ULift.{max u v w} (LinearMap.ker (f.coprod πB))
  let e₀ := hellerSplitEquiv (f.coprod πB) (g.prod v₁) (hellerCoprod_comp_prod hv)
  let e := e₀.trans (LinearEquiv.prodCongr (LinearEquiv.refl R B) (ULift.moduleEquiv (R := R)).symm)
  exact ⟨Q, inferInstance, inferInstance, inferInstance, e,
    LinearMap.ext fun a ↦ by simp [e, e₀, hellerSplitEquiv]⟩

/-- **Finsupp-Stabilized Heller Equivalence**: `f : A →ₗ[R] B` is a projective homotopy equivalence
if and only if there exist a projective `R`-module `Q` and `e : (A × (B →₀ R)) ≃ₗ[R] (B × Q)` whose
`(A, B)`-component equals `f`. -/
theorem isProjectiveHomotopyEquiv_iff_exists_finsupp_linearEquiv (f : A →ₗ[R] B) :
    PaperLib.LinearMap.IsProjectiveHomotopyEquiv f ↔
      ∃ (Q : Type (max u v w)) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Module.Projective R Q) (e : (A × (B →₀ R)) ≃ₗ[R] (B × Q)),
        fst R B Q ∘ₗ e.toLinearMap ∘ₗ inl R A (B →₀ R) = f :=
  have : Module.Projective R (B →₀ R) := .of_basis Finsupp.basisSingleOne
  ⟨IsProjectiveHomotopyEquiv.exists_finsupp_linearEquiv, fun ⟨_, _, _, _, e, he⟩ ↦
    he ▸ PaperLib.LinearMap.isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl e⟩

/-- **Strict Morphism-Level Heller Theorem**: a linear map `f : A →ₗ[R] B` is a projective homotopy
equivalence if and only if there exist projective `R`-modules `P, Q` and a linear equivalence
`e : (A × P) ≃ₗ[R] (B × Q)` whose `(A, B)`-component `fst ∘ₗ e ∘ₗ inl` equals `f`. -/
theorem isProjectiveHomotopyEquiv_iff_exists_linearEquiv_eq (f : A →ₗ[R] B) :
    PaperLib.LinearMap.IsProjectiveHomotopyEquiv f ↔
      ∃ (P Q : Type (max u v w)) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Projective R P) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Module.Projective R Q) (e : (A × P) ≃ₗ[R] (B × Q)),
        fst R B Q ∘ₗ e.toLinearMap ∘ₗ inl R A P = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨P, Q, _, _, _, _, _, _, e, he⟩ ↦
    he ▸ PaperLib.LinearMap.isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl e⟩
  obtain ⟨Q, _, _, _, e₀, he₀⟩ := IsProjectiveHomotopyEquiv.exists_finsupp_linearEquiv hf
  have : Module.Projective R (B →₀ R) := Module.Projective.of_basis Finsupp.basisSingleOne
  let P := ULift.{max u v w} (B →₀ R)
  let eP : (A × P) ≃ₗ[R] (A × (B →₀ R)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R A) ULift.moduleEquiv
  exact ⟨P, Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, eP.trans e₀, LinearMap.ext fun a ↦ LinearMap.congr_fun he₀ a⟩

/-- **Heller's Theorem**: a linear map `f : A →ₗ[R] B` is a projective homotopy equivalence if and
only if there exist projective `R`-modules `P, Q` and a linear equivalence
`e : (A × P) ≃ₗ[R] (B × Q)` whose `(A, B)`-component `(LinearMap.fst R B Q) ∘ₗ e.toLinearMap ∘ₗ
(LinearMap.inl R A P)` is `PaperLib.LinearMap.ProjectiveHomotopic` to `f`. -/
theorem isProjectiveHomotopyEquiv_iff_exists_linearEquiv_projectiveHomotopic (f : A →ₗ[R] B) :
    PaperLib.LinearMap.IsProjectiveHomotopyEquiv f ↔
      ∃ (P Q : Type (max u v w)) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Projective R P) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Module.Projective R Q) (e : (A × P) ≃ₗ[R] (B × Q)),
        PaperLib.LinearMap.ProjectiveHomotopic (fst R B Q ∘ₗ e.toLinearMap ∘ₗ inl R A P) f := by
  refine ⟨fun hf ↦ ?_, fun ⟨P, Q, _, _, _, _, _, _, e, hhom⟩ ↦
    ProjectiveHomotopic.isProjectiveHomotopyEquiv hhom
      (PaperLib.LinearMap.isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl e)⟩
  obtain ⟨P, Q, hAP, hMP, hPP, hAQ, hMQ, hPQ, e, he⟩ :=
    (isProjectiveHomotopyEquiv_iff_exists_linearEquiv_eq f).mp hf
  exact ⟨P, Q, hAP, hMP, hPP, hAQ, hMQ, hPQ, e,
    he ▸ PaperLib.LinearMap.ProjectiveHomotopic.refl _⟩

/-- **Four-Way Morphism-Level Heller `TFAE`** for `f : A →ₗ[R] B`. -/
theorem isProjectiveHomotopyEquiv_tfae (f : A →ₗ[R] B) :
    List.TFAE [PaperLib.LinearMap.IsProjectiveHomotopyEquiv f,
      ∃ (Q : Type (max u v w)) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Module.Projective R Q) (e : (A × (B →₀ R)) ≃ₗ[R] (B × Q)),
        fst R B Q ∘ₗ e.toLinearMap ∘ₗ inl R A (B →₀ R) = f,
      ∃ (P Q : Type (max u v w)) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Projective R P) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Module.Projective R Q) (e : (A × P) ≃ₗ[R] (B × Q)),
        fst R B Q ∘ₗ e.toLinearMap ∘ₗ inl R A P = f,
      ∃ (P Q : Type (max u v w)) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Projective R P) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Module.Projective R Q) (e : (A × P) ≃ₗ[R] (B × Q)),
        PaperLib.LinearMap.ProjectiveHomotopic (fst R B Q ∘ₗ e.toLinearMap ∘ₗ inl R A P) f] := by
  tfae_have 1 ↔ 2 := isProjectiveHomotopyEquiv_iff_exists_finsupp_linearEquiv f
  tfae_have 1 ↔ 3 := isProjectiveHomotopyEquiv_iff_exists_linearEquiv_eq f
  tfae_have 1 ↔ 4 := isProjectiveHomotopyEquiv_iff_exists_linearEquiv_projectiveHomotopic f
  tfae_finish

end Stabilization

end LinearMap

namespace Module

variable {R : Type u} [Ring R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]

/-- **Heller–Schanuel Stable Isomorphism Theorem**: two left `R`-modules `A` and `B` are
projectively homotopy equivalent (`PaperLib.Module.IsProjectiveHomotopyEquiv R A B`) if and only if
there exist projective `R`-modules `P, Q` such that `A × P ≃ₗ[R] B × Q`. -/
theorem isProjectiveHomotopyEquiv_iff_exists_linearEquiv :
    PaperLib.Module.IsProjectiveHomotopyEquiv R A B ↔
      ∃ (P Q : Type (max u v w)) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Projective R P) (_ : AddCommGroup Q) (_ : Module R Q)
        (_ : Projective R Q), Nonempty ((A × P) ≃ₗ[R] (B × Q)) := by
  rw [PaperLib.Module.isProjectiveHomotopyEquiv_def]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨P, Q, _, _, _, _, _, _, ⟨e⟩⟩ ↦
    ⟨LinearMap.fst R B Q ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl R A P,
      PaperLib.LinearMap.isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl e⟩⟩
  obtain ⟨P, Q, hAP, hMP, hPP, hAQ, hMQ, hPQ, e, -⟩ :=
    (LinearMap.isProjectiveHomotopyEquiv_iff_exists_linearEquiv_eq f).mp hf
  exact ⟨P, Q, hAP, hMP, hPP, hAQ, hMQ, hPQ, ⟨e⟩⟩

/-- **Schanuel Syzygy Invariance**: for any two surjections `π₁ : P₁ →ₗ[R] M` and `π₂ : P₂ →ₗ[R] M`
from projective `R`-modules onto `M`, the syzygies `LinearMap.ker π₁` and `LinearMap.ker π₂` are
projectively homotopy equivalent. -/
theorem isProjectiveHomotopyEquiv_ker_of_surjective {P₁ P₂ M : Type*}
    [AddCommGroup P₁] [Module R P₁] [Projective R P₁]
    [AddCommGroup P₂] [Module R P₂] [Projective R P₂]
    [AddCommGroup M] [Module R M] {π₁ : P₁ →ₗ[R] M} {π₂ : P₂ →ₗ[R] M}
    (h₁ : Function.Surjective π₁) (h₂ : Function.Surjective π₂) :
    PaperLib.Module.IsProjectiveHomotopyEquiv R (LinearMap.ker π₁) (LinearMap.ker π₂) := by
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp
    (by rw [LinearMap.range_eq_top.mpr h₁, LinearMap.range_eq_top.mpr h₂] :
      LinearMap.range π₁ = LinearMap.range π₂)
  have he' (z : P₁ × P₂) : π₁ z.1 = π₂ (e z).2 := LinearMap.congr_fun he z
  let K₁ : Submodule R (P₁ × P₂) := (LinearMap.ker π₁).prod ⊤
  let K₂ : Submodule R (P₁ × P₂) := (⊤ : Submodule R P₁).prod (LinearMap.ker π₂)
  have hmap : K₁.map e.toLinearMap = K₂ := by
    ext y; rw [Submodule.mem_map_equiv]
    simp only [K₁, K₂, Submodule.mem_prod, Submodule.mem_top, true_and, and_true,
      LinearMap.mem_ker, he' (e.symm y), e.apply_symm_apply]
  let i₁ : (LinearMap.ker π₁ × P₂) ≃ₗ[R] K₁ :=
    { toFun x := ⟨(x.1.val, x.2), x.1.property, Submodule.mem_top⟩, invFun z :=
        (⟨z.val.1, z.property.1⟩, z.val.2)
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let i₂ : K₂ ≃ₗ[R] (LinearMap.ker π₂ × P₁) :=
    { toFun z := (⟨z.val.2, z.property.2⟩, z.val.1), invFun x :=
        ⟨(x.2, x.1.val), Submodule.mem_top, x.1.property⟩
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let eStab := i₁.trans ((e.ofSubmodules K₁ K₂ hmap).trans i₂)
  exact (PaperLib.Module.isProjectiveHomotopyEquiv_def R _ _).mpr
    ⟨_, PaperLib.LinearMap.isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl eStab⟩

end Module
/-- Every `TauCeti.StableEquivalent` pair of `R`-modules is projectively homotopy equivalent. -/
theorem TauCeti.StableEquivalent.isProjectiveHomotopyEquiv {R : Type u} [Ring R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (h : TauCeti.StableEquivalent R A B) :
    PaperLib.Module.IsProjectiveHomotopyEquiv R A B := by
  obtain ⟨n, ⟨e⟩⟩ := TauCeti.stableEquivalent_iff.mp h
  exact (PaperLib.Module.isProjectiveHomotopyEquiv_def R A B).mpr
    ⟨_, PaperLib.LinearMap.isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl e⟩

/-- Separation witness over `ℤ`: `ℤ` and `ℤ × ℤ` are `[Nontrivial]` `ℤ`-modules that are
projectively homotopy equivalent (`PaperLib.Module.IsProjectiveHomotopyEquiv ℤ ℤ (ℤ × ℤ)`), yet not
stably equivalent (`¬ TauCeti.StableEquivalent ℤ ℤ (ℤ × ℤ)`). -/
theorem Module.exists_isProjectiveHomotopyEquiv_and_not_stableEquivalent_int :
    PaperLib.Module.IsProjectiveHomotopyEquiv ℤ ℤ (ℤ × ℤ) ∧
      ¬ TauCeti.StableEquivalent ℤ ℤ (ℤ × ℤ) := by
  refine ⟨(PaperLib.Module.isProjectiveHomotopyEquiv_def _ _ _).mpr
    ⟨LinearMap.inl ℤ ℤ ℤ, PaperLib.LinearMap.isProjectiveHomotopyEquiv_inl⟩, fun h ↦ ?_⟩
  have hrank := h.finrank_eq; simp at hrank

end HellerSchanuel

/-! ### Prime spectrum connectedness, self-indecomposability, and separation witnesses -/

section SpectrumAndWitnesses
/-- **Zariski Connectedness and Module Self-Indecomposability**: for any commutative ring `R`
(unconditionally), `PrimeSpectrum R` is connected iff `TauCeti.IsIndecomposableModule R R`. -/
@[grind =] theorem PrimeSpectrum.connectedSpace_iff_isIndecomposableModule_self {R : Type*}
    [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔ TauCeti.IsIndecomposableModule R R := by
  by_cases hR : Nontrivial R
  · rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one,
      TauCeti.isIndecomposableModule_self_iff]
    exact ⟨fun h ↦ ⟨hR, h⟩, fun h ↦ h.2⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact ⟨fun hconn ↦ False.elim <| let ⟨p⟩ := hconn.toNonempty
      p.isPrime.ne_top (Subsingleton.elim _ _), fun hind ↦ False.elim (hR hind.nontrivial)⟩

/-- No `ℤ`-module `P` admits a projective cover `P →ₗ[ℤ] ℤ ⧸ Ideal.span {(2 : ℤ)}`. -/
theorem TauCeti.not_exists_isProjectiveCover_int_quotient_two :
    ¬ ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℤ P)
      (f : P →ₗ[ℤ] ℤ ⧸ Ideal.span {(2 : ℤ)}), TauCeti.IsProjectiveCover f := by
  rintro ⟨P, _, _, f, hf⟩
  obtain ⟨A, B, hAB, hB, hA⟩ :=
    TauCeti.exists_isCompl_le_and_inf_isSuperfluous_of_isProjectiveCover hf
  rcases (TauCeti.isIndecomposableModule_self_of_isDomain ℤ).eq_bot_or_eq_bot hAB with rfl | rfl
  · have hBtop : B = ⊤ := by simpa using hAB.sup_eq_top
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hB (hBtop ▸ Submodule.mem_top : (1 : ℤ) ∈ B))
    omega
  · have hAtop : A = ⊤ := by simpa using hAB.sup_eq_top
    have hsup2 : TauCeti.IsSuperfluous (Ideal.span {(2 : ℤ)}) := by simpa [hAtop] using hA
    have hcoprime : Ideal.span {(2 : ℤ)} ⊔ Ideal.span {(3 : ℤ)} = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr <| (show (1 : ℤ) = (-1) * 2 + 1 * 3 by norm_num) ▸
        Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩)
          (Ideal.mem_span_singleton.mpr ⟨1, by ring⟩)
    have h3top := hsup2.eq_top_of_sup_eq_top hcoprime
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (h3top ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega

/-- The ring `ℤ` is not semiperfect (`ℤ ⧸ 2ℤ` admits no projective cover over `ℤ`). -/
theorem TauCeti.not_isSemiperfectRing_int : ¬ TauCeti.IsSemiperfectRing ℤ := fun h ↦
  TauCeti.not_exists_isProjectiveCover_int_quotient_two
    ((TauCeti.isSemiperfectRing_iff_forall_quotient_ideal.mp h) (Ideal.span {(2 : ℤ)}))

/-- The ring `ℤ` is not left perfect. -/
theorem Ring.not_isLeftPerfect_int : ¬ Ring.IsLeftPerfect ℤ := fun h ↦
  TauCeti.not_isSemiperfectRing_int (@Ring.IsLeftPerfect.isSemiperfectRing ℤ _ h)

/-- Over `ZMod 4`, the quotient map `ZMod 4 →ₗ[ZMod 4] ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is a
projective cover of a nontrivial module with nonzero kernel. -/
theorem TauCeti.isProjectiveCover_mkQ_span_two_zmod_four :
    TauCeti.IsProjectiveCover (Ideal.span {(2 : ZMod 4)}).mkQ ∧
      LinearMap.ker (Ideal.span {(2 : ZMod 4)}).mkQ ≠ ⊥ := by
  refine ⟨TauCeti.isProjectiveCover_mkQ_iff.mpr ?_, ?_⟩
  · have hnil : IsNilpotent (Ideal.span {(2 : ZMod 4)}) :=
      ⟨2, by rw [Ideal.span_singleton_pow]; exact Ideal.span_singleton_eq_bot.mpr (by decide)⟩
    have hsmul := TauCeti.isSuperfluous_smul_top_of_isNilpotent (M := ZMod 4) hnil
    have heq : Ideal.span {(2 : ZMod 4)} • (⊤ : Submodule (ZMod 4) (ZMod 4)) =
        Ideal.span {(2 : ZMod 4)} :=
      le_antisymm (Submodule.smul_le.mpr fun r hr y _ ↦ Ideal.mul_mem_right y _ hr) fun x hx ↦ by
        simpa using Submodule.smul_mem_smul hx (Submodule.mem_top : (1 : ZMod 4) ∈ ⊤)
    rwa [heq] at hsmul
  · rw [Submodule.ker_mkQ]
    exact fun hbot ↦ (by decide : (2 : ZMod 4) ≠ 0)
      ((Submodule.mem_bot (ZMod 4)).mp (hbot ▸ Ideal.mem_span_singleton_self (2 : ZMod 4)))

/-- Separation witness `ZMod 4`: `ZMod 4` is left perfect, semiperfect, indecomposable as a module
over itself, and has connected prime spectrum. -/
theorem Ring.zmod_four_isLeftPerfect_and_isIndecomposableModule :
    Ring.IsLeftPerfect (ZMod 4) ∧ TauCeti.IsSemiperfectRing (ZMod 4) ∧
      TauCeti.IsIndecomposableModule (ZMod 4) (ZMod 4) ∧
      ConnectedSpace (PrimeSpectrum (ZMod 4)) := by
  have : IsArtinianRing (ZMod 4) := isArtinian_of_finite
  have hind : TauCeti.IsIndecomposableModule (ZMod 4) (ZMod 4) :=
    (TauCeti.isIndecomposableModule_self_iff (ZMod 4)).mpr
      ⟨⟨⟨0, 1, by decide⟩⟩, show ∀ e : ZMod 4, e * e = e → e = 0 ∨ e = 1 by decide⟩
  exact ⟨inferInstance, inferInstance, hind,
    PrimeSpectrum.connectedSpace_iff_isIndecomposableModule_self.mpr hind⟩

/-- Separation witness `ZMod 6`: `ZMod 6` is left perfect and semiperfect, yet is **not**
indecomposable as a module over itself (`3 * 3 = 3` in `ZMod 6`) and has disconnected prime
spectrum. -/
theorem Ring.zmod_six_isLeftPerfect_and_not_isIndecomposableModule :
    Ring.IsLeftPerfect (ZMod 6) ∧ TauCeti.IsSemiperfectRing (ZMod 6) ∧
      ¬ TauCeti.IsIndecomposableModule (ZMod 6) (ZMod 6) ∧
      ¬ ConnectedSpace (PrimeSpectrum (ZMod 6)) := by
  have : IsArtinianRing (ZMod 6) := isArtinian_of_finite
  have hnot : ¬ TauCeti.IsIndecomposableModule (ZMod 6) (ZMod 6) := by
    rw [TauCeti.isIndecomposableModule_self_iff]; rintro ⟨-, h⟩
    rcases h 3 (show (3 : ZMod 6) * 3 = 3 by decide) with h0 | h1
    · exact (by decide : (3 : ZMod 6) ≠ 0) h0
    · exact (by decide : (3 : ZMod 6) ≠ 1) h1
  exact ⟨inferInstance, inferInstance, hnot,
    mt PrimeSpectrum.connectedSpace_iff_isIndecomposableModule_self.mp hnot⟩

/-- `[Nontrivial]` proper-ideal witness for `Module.traceIdeal`: over `ZMod 6`, the principal left
ideal `P = Ideal.span {(3 : ZMod 6)}` is a nontrivial projective module whose idempotent trace
ideal `Module.traceIdeal (ZMod 6) P` equals `Ideal.span {(3 : ZMod 6)}`, strictly between `⊥` and
`⊤`. -/
theorem Module.exists_nontrivial_projective_proper_traceIdeal :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module (ZMod 6) P) (_ : Nontrivial P)
      (_ : Module.Projective (ZMod 6) P),
      Module.traceIdeal (ZMod 6) P ≠ ⊥ ∧ Module.traceIdeal (ZMod 6) P ≠ ⊤ ∧
        (Module.traceIdeal (ZMod 6) P) ^ 2 = Module.traceIdeal (ZMod 6) P := by
  let I : Ideal (ZMod 6) := Ideal.span {(3 : ZMod 6)}
  have h3 : IsIdempotentElem (3 : ZMod 6) := show (3 : ZMod 6) * 3 = 3 by decide
  have hproj : Module.Projective (ZMod 6) I := h3.projective_span_singleton
  have hnt : Nontrivial I := ⟨⟨⟨3, Ideal.mem_span_singleton_self 3⟩, 0, fun h ↦
    (by decide : (3 : ZMod 6) ≠ 0) (congrArg Subtype.val h)⟩⟩
  have htrace : Module.traceIdeal (ZMod 6) I = I := by
    refine le_antisymm (iSup_le fun φ ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr
      (Module.apply_mem_traceIdeal I.subtype ⟨3, Ideal.mem_span_singleton_self 3⟩))
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have hax : (⟨a * 3, hx⟩ : I) = (a * 3) • ⟨3, Ideal.mem_span_singleton_self 3⟩ :=
      Subtype.ext (by change a * 3 = a * 3 * 3; rw [mul_assoc, h3.eq])
    rw [hax, map_smul, smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_left I a (Ideal.mul_mem_right _ I (Ideal.mem_span_singleton_self 3))
  refine ⟨I, inferInstance, inferInstance, hnt, hproj,
    mt Module.traceIdeal_eq_bot_iff.mp (not_subsingleton I), ?_,
    Module.traceIdeal_sq_of_projective⟩
  rw [htrace]; intro htop
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : ZMod 6) ∈ I)
  revert a ha; decide

end SpectrumAndWitnesses
