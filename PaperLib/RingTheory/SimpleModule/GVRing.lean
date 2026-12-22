module

public import PaperLib.RingTheory.SimpleModule.Socle
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.Projective.DualBasis
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Left Generalized V-Rings, Semisimple Projectivity, and the Socle Dichotomy

Let `R` be an associative unital ring. Generalizing both semisimple rings and left V-rings (rings
over which every simple left module is injective), Ramamurthi and Rangaswamy introduced *left
generalized V-rings* (*left GV-rings*): rings over which every simple left `R`-module is either
projective or injective (`Ring.IsLeftGVRing`).

This module develops the theory of left GV-rings, the projectivity criterion for semisimple modules
via maximal disjoint submodules, and the homological socle dichotomy for simple modules:

* **Maximal disjoint submodules**: over any semiring `R` and module `M`, every submodule
  `A : Submodule R M` admits a submodule maximal among those meeting `A` trivially
  (`Submodule.exists_maximal_inf_eq_bot`).
* **Left GV-rings, invariance, and witnesses**: definition and `@[simp]` characterization
  (`Ring.IsLeftGVRing`, `Ring.isLeftGVRing_def`, `Ring.isLeftGVRing_iff`,
  `Ring.IsLeftGVRing.projective_or_injective_of_isSimpleModule`), universe-polymorphic invariance
  under ring equivalences (`RingEquiv.isLeftGVRing`, `RingEquiv.isLeftGVRing_iff`), closure under
  left V-rings, semisimple rings, and division rings
  (`Ring.IsLeftGVRing.of_forall_isSimpleModule_injective`,
  `Ring.IsLeftGVRing.of_isSemisimpleRing`, `Ring.IsLeftGVRing.of_divisionRing`,
  `Ring.isLeftGVRing_rat`), and the counterexample over `ℤ` via `ZMod 2`
  (`Module.not_injective_zmod_two`, `Module.not_projective_and_not_injective_zmod_two`,
  `Ring.not_isLeftGVRing_int`).
* **Projectivity of semisimple modules**: for a semisimple `R`-module `M` whose simple submodules
  are projective, any submodule of `M →₀ R` maximal among those disjoint from
  `LinearMap.ker (Finsupp.linearCombination R id)` maps onto `⊤`
  (`Ring.map_linearCombination_eq_top_of_maximal_inf_ker_eq_bot`), yielding a linear right inverse
  to `Finsupp.linearCombination R id`
  (`Module.exists_rightInverse_linearCombination_of_isSemisimpleModule`) and projectivity of `M`
  (`Module.projective_of_isSemisimpleModule_of_forall_isSimpleModule_projective`).
* **Socle dichotomy over left GV-rings**: every projective simple left `R`-module embeds
  `R`-linearly into `TauCeti.socle R R`
  (`IsSimpleModule.exists_injective_linearMap_range_le_socle_of_projective`,
  `IsSimpleModule.exists_ne_zero_linearMap_of_projective`), so over a left GV-ring `R` every simple
  left `R`-module `S` with `S →ₗ[R] R` trivial—in particular every simple left `R`-module when
  `TauCeti.socle R R = ⊥`—is injective (`Ring.IsLeftGVRing.injective_of_forall_linearMap_eq_zero`,
  `Ring.IsLeftGVRing.injective_of_socle_eq_bot`).

## Main declarations

- `Submodule.exists_maximal_inf_eq_bot`: existence of a submodule maximal among those meeting a
  given submodule trivially.
- `Ring.IsLeftGVRing`, `Ring.isLeftGVRing_def`, `Ring.isLeftGVRing_iff`,
  `Ring.IsLeftGVRing.projective_or_injective_of_isSimpleModule`: left GV-rings and their defining
  dichotomy on simple modules.
- `RingEquiv.isLeftGVRing`, `RingEquiv.isLeftGVRing_iff`: universe-polymorphic ring-equivalence
  invariance of `Ring.IsLeftGVRing`.
- `Ring.IsLeftGVRing.of_forall_isSimpleModule_injective`, `Ring.IsLeftGVRing.of_isSemisimpleRing`,
  `Ring.IsLeftGVRing.of_divisionRing`, `Ring.isLeftGVRing_rat`: left V-rings, semisimple rings,
  division rings, and `ℚ` as left GV-rings.
- `Module.not_injective_zmod_two`, `Module.not_projective_and_not_injective_zmod_two`,
  `Ring.not_isLeftGVRing_int`: `ZMod 2` is neither projective nor injective over `ℤ`, witnessing
  `¬ Ring.IsLeftGVRing ℤ`.
- `Ring.map_linearCombination_eq_top_of_maximal_inf_ker_eq_bot`,
  `Module.exists_rightInverse_linearCombination_of_isSemisimpleModule`,
  `Module.projective_of_isSemisimpleModule_of_forall_isSimpleModule_projective`: splitting of the
  free presentation and projectivity of semisimple modules with projective simple submodules.
- `IsSimpleModule.exists_injective_linearMap_range_le_socle_of_projective`,
  `IsSimpleModule.exists_ne_zero_linearMap_of_projective`,
  `Ring.IsLeftGVRing.injective_of_forall_linearMap_eq_zero`,
  `Ring.IsLeftGVRing.injective_of_socle_eq_bot`: socle embedding of projective simple modules and
  injectivity criteria over left GV-rings.
-/

@[expose] public section

universe u v

section MaximalDisjoint

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- For any submodule `A` of an `R`-module `M` over a semiring `R`, there exists a submodule
`N : Submodule R M` maximal among submodules `B` satisfying `A ⊓ B = ⊥`. -/
theorem Submodule.exists_maximal_inf_eq_bot (A : Submodule R M) :
    ∃ N : Submodule R M, Maximal (fun B : Submodule R M ↦ A ⊓ B = ⊥) N := by
  obtain ⟨N, -, hN⟩ := zorn_le_nonempty₀ {B : Submodule R M | A ⊓ B = ⊥}
    (fun c hcS hc _ _ ↦
      ⟨sSup c, disjoint_iff.mp (hc.directedOn.disjoint_sSup_right.mpr fun _ hL ↦
        disjoint_iff.mpr (hcS hL)), fun _ hz ↦ le_sSup hz⟩)
    ⊥ (inf_bot_eq A)
  exact ⟨N, hN⟩

end MaximalDisjoint

namespace Module

/-- `ZMod 2` is not an injective `ℤ`-module. -/
theorem not_injective_zmod_two : ¬ Module.Injective ℤ (ZMod 2) := by
  intro hinj
  let f : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  have hf_inj : Function.Injective f := fun a b hab ↦
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa [f, zsmul_eq_mul] using hab)
  obtain ⟨g, hg⟩ := hinj.out f hf_inj (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hg1 : g (f 1) = 1 := by simpa using hg 1
  have hg0 : g (f 1) = 0 := by
    have hf1 : f 1 = (2 : ℤ) • (1 : ℤ) := rfl
    rw [hf1, map_smul]
    exact (by decide : ∀ z : ZMod 2, (2 : ℤ) • z = 0) (g 1)
  exact one_ne_zero (hg1.symm.trans hg0)

/-- `ZMod 2` is neither a projective nor an injective `ℤ`-module. -/
theorem not_projective_and_not_injective_zmod_two :
    ¬ Module.Projective ℤ (ZMod 2) ∧ ¬ Module.Injective ℤ (ZMod 2) :=
  ⟨Module.ProjectiveDualBasis.not_projective_int_zmod_two, not_injective_zmod_two⟩

end Module

namespace Ring

/-- A ring `R` is a *left GV-ring* (left generalized V-ring) if every simple left `R`-module is
either projective or injective over `R`. -/
def IsLeftGVRing (R : Type u) [Ring R] : Prop :=
  ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
    Module.Projective R S ∨ Module.Injective R S

/-- Explicit definition of `Ring.IsLeftGVRing`. -/
theorem isLeftGVRing_def {R : Type u} [Ring R] :
    IsLeftGVRing R =
      ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
        Module.Projective R S ∨ Module.Injective R S :=
  rfl

/-- Unfolding characterization of `Ring.IsLeftGVRing`. -/
@[simp, grind =]
theorem isLeftGVRing_iff {R : Type u} [Ring R] :
    IsLeftGVRing R ↔
      ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
        Module.Projective R S ∨ Module.Injective R S :=
  Iff.rfl

/-- Over a left GV-ring `R`, every simple left `R`-module in `Type u` is either projective or
injective. -/
theorem IsLeftGVRing.projective_or_injective_of_isSimpleModule {R : Type u} [Ring R]
    (hR : IsLeftGVRing R) (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Module.Projective R S ∨ Module.Injective R S :=
  hR S

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A ring equivalence `e : R ≃+* S` transports `Ring.IsLeftGVRing` from `R` to `S` across arbitrary
universes. -/
theorem _root_.RingEquiv.isLeftGVRing {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) (hR : IsLeftGVRing R) : IsLeftGVRing S := by
  intro N _ _ _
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
  rcases hR (R ⧸ mR) with hproj | hinj
  · exact Or.inl (Module.Projective.of_equiv eMN)
  · exact Or.inr (Module.Injective.of_ringEquiv e eMN)

/-- Ring-equivalence invariance of `Ring.IsLeftGVRing` across arbitrary universes. -/
theorem _root_.RingEquiv.isLeftGVRing_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) : IsLeftGVRing R ↔ IsLeftGVRing S :=
  ⟨e.isLeftGVRing, e.symm.isLeftGVRing⟩

/-- Every left V-ring (a ring over which every simple left module is injective) is a left
GV-ring. -/
theorem IsLeftGVRing.of_forall_isSimpleModule_injective {R : Type u} [Ring R]
    (h : ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S], Module.Injective R S) :
    IsLeftGVRing R :=
  fun S _ _ _ ↦ Or.inr (h S)

/-- Every semisimple ring `R` is a left GV-ring, since every left `R`-module is projective. -/
theorem IsLeftGVRing.of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    IsLeftGVRing R :=
  fun S _ _ _ ↦ Or.inl (Module.projective_of_isSemisimpleRing R S)

/-- Every division ring `K` is a left GV-ring. -/
theorem IsLeftGVRing.of_divisionRing (K : Type u) [DivisionRing K] : IsLeftGVRing K :=
  of_isSemisimpleRing K

/-- Non-vacuity witness: `ℚ` is a left GV-ring. -/
theorem isLeftGVRing_rat : IsLeftGVRing ℚ :=
  IsLeftGVRing.of_isSemisimpleRing ℚ

/-- Non-tautology witness: `ℤ` is not a left GV-ring, as witnessed by the simple `ℤ`-module
`ZMod 2`. -/
theorem not_isLeftGVRing_int : ¬ IsLeftGVRing ℤ := by
  intro h
  let : IsSimpleOrder (Submodule ℤ (ZMod 2)) :=
    { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
      eq_bot_or_eq_top := fun K ↦ by
        rcases eq_or_ne K ⊥ with rfl | hne
        · exact Or.inl rfl
        · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
          obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          have hy1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
          have hx1 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hx1 x with rfl | rfl
          · exact K.zero_mem
          · exact hy1 y hy0 ▸ hy }
  have : IsSimpleModule ℤ (ZMod 2) := IsSimpleModule.mk
  rcases h (ZMod 2) with hproj | hinj
  · exact Module.ProjectiveDualBasis.not_projective_int_zmod_two hproj
  · exact Module.not_injective_zmod_two hinj

end Ring

section SemisimpleProjective

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]

/-- For a semisimple `R`-module `M` whose simple submodules are projective over `R`, any submodule
`N` of `M →₀ R` maximal among submodules disjoint from
`LinearMap.ker (Finsupp.linearCombination R id)` maps onto `⊤`. -/
theorem Ring.map_linearCombination_eq_top_of_maximal_inf_ker_eq_bot
    (hS : ∀ (S : Submodule R M) [IsSimpleModule R S], Module.Projective R S)
    {N : Submodule R (M →₀ R)}
    (hN : Maximal (fun B : Submodule R (M →₀ R) ↦
      LinearMap.ker (Finsupp.linearCombination R id) ⊓ B = ⊥) N) :
    N.map (Finsupp.linearCombination R id) = ⊤ := by
  let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hπ : Function.Surjective π := fun x ↦ ⟨Finsupp.single x 1, by simp [π]⟩
  by_contra hne_top
  obtain ⟨C, hNC⟩ := exists_isCompl (N.map π)
  have hC_ne : C ≠ ⊥ := fun h0 ↦ hne_top (by simpa [h0] using hNC.sup_eq_top)
  obtain ⟨S, hS_atom, hSC⟩ := (eq_bot_or_exists_atom_le C).resolve_left hC_ne
  have : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS_atom
  have : Module.Projective R S := hS S
  obtain ⟨g, hg⟩ := Module.projective_lifting_property π S.subtype hπ
  have hdisj : LinearMap.ker π ⊓ (N ⊔ LinearMap.range g) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx_ker, hx_sup⟩
    rcases Submodule.mem_sup.mp hx_sup with ⟨n, hn, _, ⟨s, rfl⟩, rfl⟩
    have hπgs : π (g s) = s.val := DFunLike.congr_fun hg s
    have hs_mem : s.val ∈ N.map π ⊓ C := by
      refine ⟨⟨-n, N.neg_mem hn, ?_⟩, hSC s.property⟩
      have h0 : π n + s.val = 0 := by simpa [map_add, hπgs] using LinearMap.mem_ker.mp hx_ker
      rw [map_neg, neg_eq_iff_add_eq_zero]
      exact h0
    have hs0 : s = 0 := Subtype.ext ((Submodule.mem_bot R).mp (hNC.inf_eq_bot ▸ hs_mem))
    subst hs0
    rw [map_zero, add_zero] at hx_ker ⊢
    exact (Submodule.mem_bot R).mp (hN.prop ▸ ⟨hx_ker, hn⟩)
  have hg_le : LinearMap.range g ≤ N :=
    le_sup_right.trans (hN.2 hdisj le_sup_left)
  obtain ⟨y, hyS, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_atom.1
  have hy_mem : y ∈ N.map π ⊓ C :=
    ⟨⟨g ⟨y, hyS⟩, hg_le ⟨⟨y, hyS⟩, rfl⟩, DFunLike.congr_fun hg ⟨y, hyS⟩⟩, hSC hyS⟩
  exact hy0 ((Submodule.mem_bot R).mp (hNC.inf_eq_bot ▸ hy_mem))

/-- For a semisimple `R`-module `M` whose simple submodules are projective over `R`, the canonical
evaluation surjection `Finsupp.linearCombination R id : (M →₀ R) →ₗ[R] M` admits an `R`-linear
right inverse. -/
theorem Module.exists_rightInverse_linearCombination_of_isSemisimpleModule
    (hS : ∀ (S : Submodule R M) [IsSimpleModule R S], Module.Projective R S) :
    ∃ s : M →ₗ[R] (M →₀ R), Finsupp.linearCombination R id ∘ₗ s = LinearMap.id := by
  let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  obtain ⟨N, hN⟩ := Submodule.exists_maximal_inf_eq_bot (LinearMap.ker π)
  have hmap : N.map π = ⊤ :=
    Ring.map_linearCombination_eq_top_of_maximal_inf_ker_eq_bot hS hN
  have hinj : Function.Injective (π.comp N.subtype) := by
    intro x y hxy
    have hsub : (x - y).val ∈ LinearMap.ker π ⊓ N := by
      refine ⟨LinearMap.mem_ker.mpr ?_, (x - y).property⟩
      rw [Submodule.coe_sub, map_sub, sub_eq_zero]
      exact hxy
    exact sub_eq_zero.mp (Subtype.ext ((Submodule.mem_bot R).mp (hN.prop ▸ hsub)))
  have hsurj : Function.Surjective (π.comp N.subtype) := fun m ↦ by
    have hm : m ∈ N.map π := hmap ▸ Submodule.mem_top
    rcases Submodule.mem_map.mp hm with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let e : N ≃ₗ[R] M := LinearEquiv.ofBijective (π.comp N.subtype) ⟨hinj, hsurj⟩
  refine ⟨N.subtype ∘ₗ e.symm.toLinearMap, ?_⟩
  ext m
  exact e.apply_symm_apply m

/-- Every semisimple `R`-module `M` whose simple submodules are projective over `R` is itself a
projective `R`-module. -/
theorem Module.projective_of_isSemisimpleModule_of_forall_isSimpleModule_projective
    (hS : ∀ (S : Submodule R M) [IsSimpleModule R S], Module.Projective R S) :
    Module.Projective R M := by
  obtain ⟨s, hs⟩ := Module.exists_rightInverse_linearCombination_of_isSemisimpleModule hS
  exact Module.Projective.of_split s (Finsupp.linearCombination R id) hs

end SemisimpleProjective

section SocleDichotomy

variable {R : Type u} [Ring R]

/-- Every projective simple left `R`-module `S` admits an injective `R`-linear map `σ : S →ₗ[R] R`
whose range lies in `TauCeti.socle R R`. -/
theorem IsSimpleModule.exists_injective_linearMap_range_le_socle_of_projective
    {S : Type v} [AddCommGroup S] [Module R S] [IsSimpleModule R S] [Module.Projective R S] :
    ∃ σ : S →ₗ[R] R, Function.Injective σ ∧ LinearMap.range σ ≤ TauCeti.socle R R := by
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  let q : R →ₗ[R] S := LinearMap.toSpanSingleton R S s₀
  have hq : Function.Surjective q := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range]
    exact (eq_bot_or_eq_top (Submodule.span R {s₀})).resolve_left
      (mt Submodule.span_singleton_eq_bot.mp hs₀)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
  have hleft : Function.LeftInverse q σ := fun x ↦ DFunLike.congr_fun hσ x
  exact ⟨σ, hleft.injective, TauCeti.range_le_socle_of_isSimpleModule σ⟩

/-- Every projective simple left `R`-module `S` admits a nonzero `R`-linear map `S →ₗ[R] R`. -/
theorem IsSimpleModule.exists_ne_zero_linearMap_of_projective
    {S : Type v} [AddCommGroup S] [Module R S] [IsSimpleModule R S] [Module.Projective R S] :
    ∃ σ : S →ₗ[R] R, σ ≠ 0 := by
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨σ, hσ_inj, -⟩ :=
    IsSimpleModule.exists_injective_linearMap_range_le_socle_of_projective (R := R) (S := S)
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  refine ⟨σ, fun h0 ↦ hs₀ (hσ_inj ?_)⟩
  rw [h0, LinearMap.zero_apply, map_zero]

/-- Over a left GV-ring `R`, every simple left `R`-module `S` admitting no nonzero `R`-linear map
into `R` is injective over `R`. -/
theorem Ring.IsLeftGVRing.injective_of_forall_linearMap_eq_zero
    (hR : Ring.IsLeftGVRing R) (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    (h0 : ∀ f : S →ₗ[R] R, f = 0) :
    Module.Injective R S := by
  rcases hR.projective_or_injective_of_isSimpleModule S with hproj | hinj
  · obtain ⟨σ, hσ⟩ :=
      @IsSimpleModule.exists_ne_zero_linearMap_of_projective R _ S _ _ _ hproj
    exact (hσ (h0 σ)).elim
  · exact hinj

/-- Over a left GV-ring `R` with `TauCeti.socle R R = ⊥`, every simple left `R`-module in `Type u`
is injective over `R` (so `R` is a left V-ring). -/
theorem Ring.IsLeftGVRing.injective_of_socle_eq_bot
    (hR : Ring.IsLeftGVRing R) (hsoc : TauCeti.socle R R = ⊥)
    (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Module.Injective R S := by
  refine hR.injective_of_forall_linearMap_eq_zero S fun f ↦ ?_
  have hrange : LinearMap.range f ≤ ⊥ :=
    hsoc ▸ TauCeti.range_le_socle_of_isSimpleModule f
  exact LinearMap.range_eq_bot.mp (le_bot_iff.mp hrange)

end SocleDichotomy
