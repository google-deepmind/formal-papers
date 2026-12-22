module

public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import TauCeti.CategoryTheory.Exact.Frobenius

import Mathlib.Algebra.Module.PID
import TauCeti.Algebra.Category.ModuleCat.Frobenius.Basic
import TauCeti.Algebra.Category.ModuleCat.Frobenius.HopfAlgebra
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# The Bass--Papp Direct-Sum Theorem and Frobenius Calibration of Module Categories

Over an associative ring `R`, direct products of injective left modules are always injective,
whereas direct sums of injective modules are injective if and only if `R` is left Noetherian
(Bass--Papp). Combining Bass--Papp direct sums with retracts of Baer modules shows that over any
left Noetherian left self-injective ring, every free and every projective left module—without
finite-generation or universe-smallness assumptions—satisfies Baer's extension criterion and is
injective. Conversely, if projective and injective left `R`-modules coincide (equivalently, if
`ModuleCat R` with its abelian exact structure is Frobenius), then `R` is both left self-injective
and left Noetherian.

## Main declarations

* `Module.Baer.dfinsupp`, `Module.Injective.dfinsupp`, `Module.Baer.finsupp`,
  `Module.Injective.finsupp`, `iSupIndep.dfinsuppLinearEquiv`, `iSupIndep.moduleBaer_iSup`,
  `iSupIndep.moduleInjective_iSup`: Bass--Papp forward theorem and independent submodule suprema.
* `Ring.isNoetherianRing_of_forall_nat_dfinsupp_injective`,
  `Ring.isNoetherianRing_iff_forall_nat_dfinsupp_injective`,
  `Ring.isNoetherianRing_iff_forall_dfinsupp_injective`,
  `Ring.isNoetherianRing_iff_forall_dfinsupp_baer`: Bass--Papp converse and full equivalences.
* `Module.Baer.of_projective`, `Module.Injective.of_projective`, `Module.Baer.of_free`,
  `Module.Injective.of_free`, `Ring.isLeftSelfInjective_iff_forall_projective_injective`,
  `Ring.isLeftSelfInjective_iff_forall_finsupp_injective`: projective-to-injective permanence and
  converse over left Noetherian left self-injective rings.
* `ModuleCat.abelian_enoughProjectives`, `ModuleCat.abelian_enoughInjectives`,
  `ModuleCat.abelian_isFrobenius_iff`, `ModuleCat.abelian_isFrobenius_iff_univ`,
  `Ring.isLeftSelfInjective_and_isNoetherian_of_projective_iff_injective`,
  `ModuleCat.isLeftSelfInjective_of_abelian_isFrobenius`,
  `ModuleCat.isNoetherianRing_of_abelian_isFrobenius`: Frobenius calibration of `ModuleCat R` and
  the Faith--Walker converse, with nontrivial witnesses on `AdjoinRoot (X ^ 2 : Polynomial ℚ)`,
  `ZMod 4`, `ℤ`, and `ℕ → ℚ`.
-/

public section

open scoped DirectSum

universe u v w

/-! ### Direct sums and independent suprema of Baer and injective modules -/

section DirectSumRetracts

variable {R : Type u} [Ring R] {ι : Type w} {E : ι → Type v}
  [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]

/-- Each summand `E i` of `Π₀ j, E j` is an `R`-linear retract, so `Module.Baer` descends to every
factor `E i` over any ring `R`. -/
theorem Module.Baer.of_dfinsupp (h : Module.Baer R (Π₀ j, E j)) (i : ι) :
    Module.Baer R (E i) := by
  classical
  exact h.of_leftInverse (DFinsupp.lsingle i) (DFinsupp.lapply i) fun m ↦ by simp

/-- If `Π₀ j, E j` is injective and `R` is `v`-small, then every summand `E i` is injective. -/
theorem Module.Injective.of_dfinsupp [Small.{v} R] (h : Module.Injective R (Π₀ j, E j)) (i : ι) :
    Module.Injective R (E i) := by
  have : Small.{max w v} R :=
    ⟨⟨ULift.{w} (Shrink.{v} R), ⟨(equivShrink R).trans Equiv.ulift.symm⟩⟩⟩
  exact ((Module.Baer.of_injective h).of_dfinsupp i).injective

end DirectSumRetracts

section BassPappForward

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- **Bass--Papp theorem (forward direction, Baer form)**: over a left Noetherian ring `R`, an
arbitrary indexed direct sum `Π₀ i, E i` of Baer left `R`-modules satisfies Baer's extension
criterion, with zero universe-smallness assumptions. -/
theorem Module.Baer.dfinsupp {ι : Type w} {E : ι → Type v}
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    (hE : ∀ i, Module.Baer R (E i)) : Module.Baer R (Π₀ i, E i) := by
  classical
  intro I f
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  let F : Finset ι := S.attach.biUnion fun s ↦
    (f ⟨s.val, hS ▸ Submodule.subset_span s.property⟩).support
  have hsupp : ∀ x (hx : x ∈ I) (i : ι), i ∉ F → f ⟨x, hx⟩ i = 0 := by
    intro x hx
    have hxS : x ∈ Submodule.span R (S : Set R) := hS.symm ▸ hx
    revert hx
    refine Submodule.span_induction
      (p := fun x _ ↦ ∀ (hx : x ∈ I) (i : ι), i ∉ F → f ⟨x, hx⟩ i = 0)
      (fun y hy hx i hi ↦ ?_) (fun hx i _ ↦ ?_) (fun x y hxS hyS ihx ihy hx i hi ↦ ?_)
      (fun r x hxS ihx hx i hi ↦ ?_) hxS
    · exact DFinsupp.notMem_support_iff.mp fun hmem ↦
        hi (Finset.mem_biUnion.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, hmem⟩)
    · exact congrArg (fun z : Π₀ k, E k ↦ z i) (map_zero f)
    · have hxy : (⟨x + y, hx⟩ : I) = ⟨x, hS ▸ hxS⟩ + ⟨y, hS ▸ hyS⟩ := rfl
      rw [hxy, map_add, DFinsupp.add_apply, ihx (hS ▸ hxS) i hi, ihy (hS ▸ hyS) i hi, add_zero]
    · have hrx : (⟨r • x, hx⟩ : I) = r • ⟨x, hS ▸ hxS⟩ := rfl
      rw [hrx, map_smul, DFinsupp.smul_apply, ihx (hS ▸ hxS) i hi, smul_zero]
  choose h hh using fun i ↦ hE i I ((DFinsupp.lapply i).comp f)
  refine ⟨∑ i ∈ F, (DFinsupp.lsingle i).comp (h i), fun x hx ↦ ?_⟩
  ext j
  change DFinsupp.lapply (R := R) j ((∑ i ∈ F, (DFinsupp.lsingle i).comp (h i)) x) = f ⟨x, hx⟩ j
  rw [LinearMap.sum_apply, map_sum]
  by_cases hj : j ∈ F
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [DFinsupp.single_eq_of_ne hij.symm])
      (fun hj' ↦ absurd hj hj')]
    simpa using hh j x hx
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      simp [DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm], hsupp x hx j hj]

/-- Over a left Noetherian ring `R`, `Π₀ i, E i` is Baer iff every summand `E i` is Baer. -/
theorem Module.Baer.dfinsupp_iff {ι : Type w} {E : ι → Type v}
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] :
    Module.Baer R (Π₀ i, E i) ↔ ∀ i, Module.Baer R (E i) :=
  ⟨fun h i ↦ h.of_dfinsupp i, Module.Baer.dfinsupp⟩

/-- Over a left Noetherian ring `R`, any indexed direct sum `Π₀ i, E i` of Baer left `R`-modules is
injective, without smallness assumptions. -/
theorem Module.Injective.dfinsupp_of_baer {ι : Type w} {E : ι → Type v}
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    (hE : ∀ i, Module.Baer R (E i)) : Module.Injective R (Π₀ i, E i) :=
  (Module.Baer.dfinsupp hE).injective

namespace Module.Injective

/-- **Bass--Papp theorem (direct sums of injectives)**: over a left Noetherian `v`-small ring `R`,
any indexed direct sum `Π₀ i, E i` of injective left `R`-modules in `Type v` is injective. -/
instance dfinsupp {ι : Type w} (E : ι → Type v) [Small.{v} R]
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [∀ i, Module.Injective R (E i)] :
    Module.Injective R (Π₀ i, E i) :=
  Module.Injective.dfinsupp_of_baer fun i ↦
    Module.Baer.of_injective (inferInstance : Module.Injective R (E i))

end Module.Injective

/-- Over a left Noetherian `v`-small ring `R`, `Π₀ i, E i` is injective iff every `E i` is. -/
theorem Module.Injective.dfinsupp_iff {ι : Type w} {E : ι → Type v} [Small.{v} R]
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] :
    Module.Injective R (Π₀ i, E i) ↔ ∀ i, Module.Injective R (E i) := by
  refine ⟨fun h i ↦ h.of_dfinsupp i, fun h ↦ ?_⟩
  have : ∀ i, Module.Injective R (E i) := h
  exact inferInstance

/-- Over a left Noetherian ring `R`, an external direct sum `⨁ i, E i` of Baer left `R`-modules
satisfies Baer's criterion. -/
theorem Module.Baer.directSum {ι : Type w} {E : ι → Type v}
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    (hE : ∀ i, Module.Baer R (E i)) : Module.Baer R (⨁ i, E i) :=
  (Module.Baer.dfinsupp hE).of_equiv (LinearEquiv.refl R (Π₀ i, E i))

namespace Module.Injective

/-- Over a left Noetherian `v`-small ring `R`, an external direct sum `⨁ i, E i` of injective left
`R`-modules is injective. -/
instance directSum {ι : Type w} (E : ι → Type v) [Small.{v} R]
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [∀ i, Module.Injective R (E i)] :
    Module.Injective R (⨁ i, E i) :=
  (Module.Baer.directSum fun i ↦
    Module.Baer.of_injective (inferInstance : Module.Injective R (E i))).injective

end Module.Injective

/-- Over a left Noetherian ring `R`, `ι →₀ M` satisfies Baer's criterion whenever `M` does, with
zero universe-smallness assumptions. -/
theorem Module.Baer.finsupp (ι : Type w) {M : Type v} [AddCommGroup M] [Module R M]
    (hM : Module.Baer R M) : Module.Baer R (ι →₀ M) := by
  classical
  exact (Module.Baer.dfinsupp fun _ : ι ↦ hM).of_equiv (finsuppLequivDFinsupp R).symm

/-- Over a left Noetherian ring `R`, `ι →₀ M` is injective whenever `M` satisfies Baer's criterion,
with zero universe-smallness assumptions. -/
theorem Module.Injective.finsupp_of_baer (ι : Type w) {M : Type v} [AddCommGroup M] [Module R M]
    (hM : Module.Baer R M) : Module.Injective R (ι →₀ M) :=
  (hM.finsupp ι).injective

namespace Module.Injective

/-- Over a left Noetherian `v`-small ring `R`, any finitely supported direct sum `ι →₀ M` of copies
of an injective left `R`-module `M : Type v` is injective. -/
instance finsupp {ι : Type w} {M : Type v} [Small.{v} R]
    [AddCommGroup M] [Module R M] [Module.Injective R M] :
    Module.Injective R (ι →₀ M) :=
  Module.Injective.finsupp_of_baer ι
    (Module.Baer.of_injective (inferInstance : Module.Injective R M))

end Module.Injective

end BassPappForward

section IndependentSup

variable {R : Type u} [Ring R] {ι : Type w} {E : Type v} [AddCommGroup E] [Module R E]

/-- Canonical `R`-linear equivalence `(Π₀ i, F i) ≃ₗ[R] ↥(⨆ i, F i)` for an independent family
`F : ι → Submodule R E`, defined without any `[DecidableEq ι]` binder on the signature. -/
noncomputable def iSupIndep.dfinsuppLinearEquiv {F : ι → Submodule R E} (hF : iSupIndep F) :
    (Π₀ i, F i) ≃ₗ[R] ↥(⨆ i, F i) := by
  classical
  exact (LinearEquiv.ofInjective (DFinsupp.lsum ℕ fun i ↦ (F i).subtype)
    hF.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum F).symm)

/-- Explicit definition of `iSupIndep.dfinsuppLinearEquiv` via `DFinsupp.lsum`. -/
theorem iSupIndep.dfinsuppLinearEquiv_def [DecidableEq ι]
    {F : ι → Submodule R E} (hF : iSupIndep F) :
    hF.dfinsuppLinearEquiv =
      (LinearEquiv.ofInjective (DFinsupp.lsum ℕ fun i ↦ (F i).subtype)
        hF.dfinsupp_lsum_injective).trans
          (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum F).symm) := by
  obtain rfl : ‹DecidableEq ι› = Classical.decEq ι := Subsingleton.elim _ _
  rfl

/-- Underlying value in `E` of `hF.dfinsuppLinearEquiv x` as `DFinsupp.lsum`. -/
theorem iSupIndep.coe_dfinsuppLinearEquiv_apply [DecidableEq ι]
    {F : ι → Submodule R E} (hF : iSupIndep F) (x : Π₀ i, F i) :
    (hF.dfinsuppLinearEquiv x : E) = DFinsupp.lsum ℕ (fun i ↦ (F i).subtype) x := by
  rw [hF.dfinsuppLinearEquiv_def]
  rfl

/-- `hF.dfinsuppLinearEquiv` sends `DFinsupp.single i x` to `x` inside `E`. -/
@[simp, grind =]
theorem iSupIndep.coe_dfinsuppLinearEquiv_single [DecidableEq ι]
    {F : ι → Submodule R E} (hF : iSupIndep F) (i : ι) (x : F i) :
    (hF.dfinsuppLinearEquiv (DFinsupp.single i x) : E) = x := by
  rw [coe_dfinsuppLinearEquiv_apply, DFinsupp.lsum_single, Submodule.coe_subtype]

/-- `hF.dfinsuppLinearEquiv.symm` sends an element `x ∈ F i` viewed in `⨆ j, F j` to
`DFinsupp.single i x`. -/
@[simp, grind =]
theorem iSupIndep.dfinsuppLinearEquiv_symm_apply [DecidableEq ι]
    {F : ι → Submodule R E} (hF : iSupIndep F) (i : ι) (x : F i) :
    hF.dfinsuppLinearEquiv.symm ⟨x, Submodule.mem_iSup_of_mem i x.property⟩ =
        DFinsupp.single i x := by
  apply hF.dfinsuppLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  ext
  exact (coe_dfinsuppLinearEquiv_single hF i x).symm

/-- The supremum `↥(⨆ i, F i)` of an independent family of projective submodules is projective. -/
theorem iSupIndep.moduleProjective_iSup {F : ι → Submodule R E} (hF : iSupIndep F)
    [∀ i, Module.Projective R ↥(F i)] : Module.Projective R ↥(⨆ i, F i) :=
  Module.Projective.of_equiv' hF.dfinsuppLinearEquiv

/-- Over a left Noetherian ring `R`, the supremum `↥(⨆ i, F i)` of an independent family of Baer
`R`-submodules satisfies Baer's criterion, with zero smallness assumptions. -/
theorem iSupIndep.moduleBaer_iSup [IsNoetherianRing R] {F : ι → Submodule R E}
    (hF : iSupIndep F) (hB : ∀ i, Module.Baer R ↥(F i)) : Module.Baer R ↥(⨆ i, F i) :=
  (Module.Baer.dfinsupp hB).of_equiv hF.dfinsuppLinearEquiv

/-- Over a left Noetherian ring `R`, the supremum `↥(⨆ i, F i)` of an independent family of Baer
`R`-submodules is injective, with zero smallness assumptions. -/
theorem iSupIndep.moduleInjective_iSup_of_baer [IsNoetherianRing R] {F : ι → Submodule R E}
    (hF : iSupIndep F) (hB : ∀ i, Module.Baer R ↥(F i)) : Module.Injective R ↥(⨆ i, F i) :=
  (hF.moduleBaer_iSup hB).injective

/-- Over a left Noetherian `v`-small ring `R`, the supremum `↥(⨆ i, F i)` of an independent family
of injective `R`-submodules of `E : Type v` is injective. -/
theorem iSupIndep.moduleInjective_iSup [IsNoetherianRing R] [Small.{v} R]
    {F : ι → Submodule R E} (hF : iSupIndep F) [∀ i, Module.Injective R ↥(F i)] :
    Module.Injective R ↥(⨆ i, F i) :=
  hF.moduleInjective_iSup_of_baer fun i ↦
    Module.Baer.of_injective (inferInstance : Module.Injective R ↥(F i))

end IndependentSup

/-! ### Bass--Papp converse and characterizations of left Noetherian rings -/

namespace Ring

section BassPappConverse

variable {R : Type u} [Ring R]

/-- **Bass--Papp theorem (converse direction)**: if every countable direct sum `Π₀ n : ℕ, E n` of
injective left `R`-modules in `Type v` (for `R` `v`-small, automatic at `v = u`) is injective,
then `R` is left Noetherian. -/
theorem isNoetherianRing_of_forall_nat_dfinsupp_injective [Small.{v} R]
    (h : ∀ (E : ℕ → Type v) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
      (∀ n, Module.Injective R (E n)) → Module.Injective R (Π₀ n, E n)) :
    IsNoetherianRing R := by
  classical
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro I
  let J : Ideal R := ⨆ n, I n
  have hsmall : ∀ n, Small.{v} (R ⧸ I n) := fun n ↦ small_of_surjective (I n).mkQ_surjective
  have henv : ∀ n : ℕ, ∃ (E : Type v) (hAg : AddCommGroup E) (_ : @Module R E _ hAg.toAddCommMonoid)
      (_ : @Module.Injective R _ E hAg ‹_›)
      (η : @LinearMap R R _ _ (RingHom.id R) (R ⧸ I n) E _ hAg.toAddCommMonoid _ ‹_›),
      Function.Injective η := by
    intro n
    let e := Shrink.linearEquiv.{v} R (R ⧸ I n)
    obtain ⟨E, hAg, hMod, j, hj⟩ := TauCeti.exists_isInjectiveEnvelope R (Shrink.{v} (R ⧸ I n))
    exact ⟨E, hAg, hMod, hj.moduleInjective, j ∘ₗ e.symm.toLinearMap,
      hj.injective.comp e.symm.injective⟩
  choose E hAg hMod hInj η hη using henv
  have hfin : ∀ x : J, ∃ N : ℕ, ∀ n ≥ N, η n ((I n).mkQ x.val) = 0 := by
    intro x
    obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed I I.monotone.directed_le).mp x.property
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (I n)).mpr (I.monotone hn hN), map_zero]
  let f : J →ₗ[R] Π₀ n, E n :=
    { toFun := fun x ↦
        { toFun := fun n ↦ η n ((I n).mkQ x.val)
          support' := Trunc.mk ⟨(Finset.range (hfin x).choose).val, fun n ↦
            if hn : n < (hfin x).choose then Or.inl (Finset.mem_range.mpr hn)
            else Or.inr ((hfin x).choose_spec n (Nat.not_lt.mp hn))⟩ }
      map_add' := fun x y ↦ by ext n; simp
      map_smul' := fun r x ↦ by
        ext n
        change η n ((I n).mkQ (r • x.val)) = r • η n ((I n).mkQ x.val)
        rw [map_smul, map_smul] }
  obtain ⟨g, hg⟩ := Module.Baer.of_injective (h E hInj) J f
  let e : Π₀ n, E n := g 1
  let N : ℕ := e.support.sup fun k ↦ k + 1
  have he : ∀ n ≥ N, e n = 0 := fun n hn ↦
    DFinsupp.notMem_support_iff.mp fun hmem ↦ by
      have := Finset.le_sup (f := fun k ↦ k + 1) hmem; omega
  have hJ : ∀ n ≥ N, I n = J := fun n hn ↦ by
    refine le_antisymm (le_iSup I n) fun x hx ↦ ?_
    have hgx : f ⟨x, hx⟩ = x • e := (hg x hx).symm.trans (by simpa [e] using g.map_smul x 1)
    have hcoord : η n ((I n).mkQ x) = 0 := by
      calc η n ((I n).mkQ x) = f ⟨x, hx⟩ n := rfl
        _ = (x • e) n := congrArg (fun z : Π₀ k, E k ↦ z n) hgx
        _ = 0 := by rw [DFinsupp.smul_apply, he n hn, smul_zero]
    exact (Submodule.Quotient.mk_eq_zero (I n)).mp (hη n (hcoord.trans (map_zero (η n)).symm))
  exact ⟨N, fun m hm ↦ (hJ N le_rfl).trans (hJ m hm).symm⟩

/-- **Bass--Papp converse (`Module.Baer` form)**: if countable direct sums `Π₀ n : ℕ, E n` in
`Type v` (for `R` `v`-small, automatic at `v = u`) preserve `Module.Baer`, then `R` is left
Noetherian. -/
theorem isNoetherianRing_of_forall_nat_dfinsupp_baer [Small.{v} R]
    (h : ∀ (E : ℕ → Type v) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
      (∀ n, Module.Baer R (E n)) → Module.Baer R (Π₀ n, E n)) :
    IsNoetherianRing R :=
  isNoetherianRing_of_forall_nat_dfinsupp_injective.{u, v} fun E _ _ hInj ↦
    (h E fun n ↦ Module.Baer.of_injective (hInj n)).injective

/-- **Bass--Papp characterization (countable direct sums of injectives)**: `R : Type u` is left
Noetherian if and only if every countable direct sum `Π₀ n : ℕ, E n` of injective left `R`-modules
in `Type u` is injective. -/
theorem isNoetherianRing_iff_forall_nat_dfinsupp_injective :
    IsNoetherianRing R ↔
      ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
        (∀ n, Module.Injective R (E n)) → Module.Injective R (Π₀ n, E n) := by
  refine ⟨fun hN E _ _ hE ↦ ?_, isNoetherianRing_of_forall_nat_dfinsupp_injective⟩
  have : IsNoetherianRing R := hN
  have : ∀ n, Module.Injective R (E n) := hE
  exact inferInstance

/-- **Bass--Papp characterization (arbitrary direct sums of injectives)**: `R : Type u` is left
Noetherian if and only if for every `ι : Type u` and family `E : ι → Type u` of injective left
`R`-modules, `Π₀ i, E i` is injective. -/
theorem isNoetherianRing_iff_forall_dfinsupp_injective :
    IsNoetherianRing R ↔
      ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
        (∀ i, Module.Injective R (E i)) → Module.Injective R (Π₀ i, E i) := by
  refine ⟨fun hN ι E _ _ hE ↦ ?_, fun h ↦ ?_⟩
  · have : IsNoetherianRing R := hN
    have : ∀ i, Module.Injective R (E i) := hE
    exact inferInstance
  · refine isNoetherianRing_of_forall_nat_dfinsupp_injective fun E _ _ hE ↦ ?_
    classical
    have hULift : Module.Injective R (Π₀ k : ULift.{u} ℕ, E k.down) :=
      h (ULift.{u} ℕ) (fun k ↦ E k.down) fun k ↦ hE k.down
    exact ((Module.Baer.of_injective hULift).of_equiv (DFinsupp.domLCongr Equiv.ulift)).injective

/-- **Bass--Papp characterization (countable direct sums of Baer modules)**: `R : Type u` is left
Noetherian if and only if countable direct sums in `Type u` preserve `Module.Baer`. -/
theorem isNoetherianRing_iff_forall_nat_dfinsupp_baer :
    IsNoetherianRing R ↔
      ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
        (∀ n, Module.Baer R (E n)) → Module.Baer R (Π₀ n, E n) := by
  refine ⟨fun hN _ _ _ hE ↦ ?_, isNoetherianRing_of_forall_nat_dfinsupp_baer⟩
  have : IsNoetherianRing R := hN
  exact Module.Baer.dfinsupp hE

/-- **Universe-polymorphic Bass--Papp characterization (`Module.Baer`)**: for any index universe
`w` and module universe `v` in which `R` is small (automatic at `v = u`), `R` is left Noetherian if
and only if direct sums `Π₀ i : ι, E i` (`ι : Type w`, `E : ι → Type v`) preserve `Module.Baer`. -/
theorem isNoetherianRing_iff_forall_dfinsupp_baer [Small.{v} R] :
    IsNoetherianRing R ↔
      ∀ (ι : Type w) (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
        (∀ i, Module.Baer R (E i)) → Module.Baer R (Π₀ i, E i) := by
  refine ⟨fun hN _ _ _ _ hE ↦ ?_, fun h ↦ ?_⟩
  · have : IsNoetherianRing R := hN
    exact Module.Baer.dfinsupp hE
  · refine isNoetherianRing_of_forall_nat_dfinsupp_baer.{u, v} fun E _ _ hE ↦ ?_
    classical
    exact (h (ULift.{w} ℕ) (fun k ↦ E k.down) fun k ↦ hE k.down).of_equiv
      (DFinsupp.domLCongr Equiv.ulift)

end BassPappConverse

/-! ### Projective implies injective over left Noetherian left self-injective rings -/

section NoetherianSelfInjectiveForward

variable {R : Type u} [Ring R] [IsNoetherianRing R] [IsLeftSelfInjective R]

/-- Over a left Noetherian left self-injective ring `R`, `ι →₀ R` satisfies `Module.Baer`. -/
theorem IsLeftSelfInjective.baer_finsupp (ι : Type v) : Module.Baer R (ι →₀ R) :=
  (IsLeftSelfInjective.baer_self (R := R)).finsupp ι

/-- Over a left Noetherian left self-injective ring `R`, every free module `ι →₀ R` is injective. -/
theorem IsLeftSelfInjective.injective_finsupp (ι : Type v) : Module.Injective R (ι →₀ R) :=
  (IsLeftSelfInjective.baer_finsupp (R := R) ι).injective

/-- Over a left Noetherian left self-injective ring `R`, `Π₀ _ : ι, R` satisfies `Module.Baer`. -/
theorem IsLeftSelfInjective.baer_dfinsupp (ι : Type v) : Module.Baer R (Π₀ _ : ι, R) :=
  Module.Baer.dfinsupp fun _ : ι ↦ IsLeftSelfInjective.baer_self (R := R)

/-- Over a left Noetherian left self-injective ring `R`, `Π₀ _ : ι, R` is injective. -/
theorem IsLeftSelfInjective.injective_dfinsupp (ι : Type v) : Module.Injective R (Π₀ _ : ι, R) :=
  (IsLeftSelfInjective.baer_dfinsupp (R := R) ι).injective

end NoetherianSelfInjectiveForward

end Ring

section ProjectiveImpliesInjective

variable {R : Type u} [Ring R] [IsNoetherianRing R] [Ring.IsLeftSelfInjective R]
  {P : Type v} [AddCommGroup P] [Module R P]

/-- **Projective modules over a left Noetherian left self-injective ring are Baer**: every
projective left `R`-module `P : Type v` (without finite-generation or smallness restrictions)
satisfies Baer's extension criterion. -/
theorem Module.Baer.of_projective [Module.Projective R P] : Module.Baer R P := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R P)
  exact (Ring.IsLeftSelfInjective.baer_finsupp (R := R) P).of_leftInverse
    s (Finsupp.linearCombination R id) (LinearMap.congr_fun hs)

/-- **Projective modules over a left Noetherian left self-injective ring are injective**: every
projective left `R`-module `P : Type v` (without finite-generation or smallness restrictions) is
injective. -/
theorem Module.Injective.of_projective [Module.Projective R P] : Module.Injective R P :=
  (Module.Baer.of_projective (R := R) (P := P)).injective

/-- Every free left `R`-module `P : Type v` over a left Noetherian left self-injective ring `R`
satisfies Baer's extension criterion. -/
theorem Module.Baer.of_free [Module.Free R P] : Module.Baer R P := Module.Baer.of_projective

/-- Every free left `R`-module `P : Type v` over a left Noetherian left self-injective ring `R` is
injective. -/
theorem Module.Injective.of_free [Module.Free R P] : Module.Injective R P :=
  Module.Injective.of_projective

end ProjectiveImpliesInjective

namespace Ring

section ProjectiveImpliesInjectiveConverse

variable {R : Type u} [Ring R]

/-- If every free module `ι →₀ R` (`ι : Type v`) is injective, then `R` is left self-injective,
with zero smallness assumptions. -/
theorem IsLeftSelfInjective.of_forall_finsupp_injective
    (h : ∀ ι : Type v, Module.Injective R (ι →₀ R)) : IsLeftSelfInjective R := by
  have : Small.{max v u} R := small_max.{v} R
  have hB : Module.Baer R (PUnit.{v + 1} →₀ R) := Module.Baer.of_injective (h PUnit.{v + 1})
  exact .of_baer (hB.of_equiv (Finsupp.uniqueLinearEquiv R R (PUnit.unit : PUnit.{v + 1})))

/-- If every free left `R`-module in `Type v` (for `R` `v`-small, automatic at `v = u`) is
injective, then `R` is left self-injective. -/
theorem IsLeftSelfInjective.of_forall_free_injective [Small.{v} R]
    (h : ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.Free R P], Module.Injective R P) :
    IsLeftSelfInjective R := by
  let e := Shrink.linearEquiv.{v} R R
  have : Module.Free R (Shrink.{v} R) := Module.Free.of_equiv e.symm
  exact .of_baer ((Module.Baer.of_injective (h (Shrink.{v} R))).of_equiv e)

/-- If every projective left `R`-module in `Type v` (for `R` `v`-small, automatic at `v = u`) is
injective, then `R` is left self-injective. -/
theorem IsLeftSelfInjective.of_forall_projective_injective [Small.{v} R]
    (h : ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.Projective R P],
      Module.Injective R P) :
    IsLeftSelfInjective R :=
  .of_forall_free_injective.{u, v} fun P _ _ _ ↦ h P

/-- If every free left `R`-module in `Type u` is injective, then `R` is left self-injective and
every direct sum `ι →₀ R` and `Π₀ _ : ι, R` (`ι : Type u`) of copies of `R` is injective. -/
theorem isLeftSelfInjective_and_injective_finsupp_of_free_injective
    (h : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Free R P], Module.Injective R P) :
    IsLeftSelfInjective R ∧
      (∀ ι : Type u, Module.Injective R (ι →₀ R)) ∧
      (∀ ι : Type u, Module.Injective R (Π₀ _ : ι, R)) := by
  refine ⟨.of_forall_free_injective h, fun ι ↦ h (ι →₀ R), fun ι ↦ ?_⟩
  classical
  have : Module.Free R (Π₀ _ : ι, R) := Module.Free.of_equiv (finsuppLequivDFinsupp R)
  exact h (Π₀ _ : ι, R)

/-- If every projective left `R`-module in `Type u` is injective, then `R` is left self-injective
and every direct sum `ι →₀ R` and `Π₀ _ : ι, R` (`ι : Type u`) of copies of `R` is injective. -/
theorem isLeftSelfInjective_and_injective_finsupp_of_projective_injective
    (h : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      Module.Injective R P) :
    IsLeftSelfInjective R ∧
      (∀ ι : Type u, Module.Injective R (ι →₀ R)) ∧
      (∀ ι : Type u, Module.Injective R (Π₀ _ : ι, R)) :=
  isLeftSelfInjective_and_injective_finsupp_of_free_injective fun P _ _ _ ↦ h P

/-- Over a left Noetherian `v`-small ring `R`, `R` is left self-injective if and only if every
projective left `R`-module in `Type v` is injective. -/
theorem isLeftSelfInjective_iff_forall_projective_injective [IsNoetherianRing R] [Small.{v} R] :
    IsLeftSelfInjective R ↔
      ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.Projective R P],
        Module.Injective R P := by
  refine ⟨fun h P _ _ _ ↦ ?_, IsLeftSelfInjective.of_forall_projective_injective⟩
  have : IsLeftSelfInjective R := h
  exact Module.Injective.of_projective (R := R) (P := P)

/-- Over a left Noetherian ring `R`, `R` is left self-injective if and only if every free module
`ι →₀ R` (`ι : Type v`) is injective, with zero smallness assumptions. -/
theorem isLeftSelfInjective_iff_forall_finsupp_injective [IsNoetherianRing R] :
    IsLeftSelfInjective R ↔ ∀ ι : Type v, Module.Injective R (ι →₀ R) := by
  refine ⟨fun h ι ↦ ?_, IsLeftSelfInjective.of_forall_finsupp_injective⟩
  have : IsLeftSelfInjective R := h
  exact IsLeftSelfInjective.injective_finsupp (R := R) ι

end ProjectiveImpliesInjectiveConverse

end Ring

/-! ### Abelian Frobenius calibration on `ModuleCat R` and the Faith--Walker converse -/

namespace ModuleCat

open CategoryTheory TauCeti

section AbelianCalibration

variable (R : Type u) [Ring R]

/-- For a `v`-small ring `R`, `ExactStructure.abelian (ModuleCat.{v} R)` has enough projectives. -/
theorem abelian_enoughProjectives [Small.{v} R] :
    (ExactStructure.abelian (ModuleCat.{v} R)).EnoughProjectives :=
  ExactStructure.abelian_enoughProjectives

/-- For a `v`-small ring `R`, `ExactStructure.abelian (ModuleCat.{v} R)` has enough injectives. -/
theorem abelian_enoughInjectives [Small.{v} R] :
    (ExactStructure.abelian (ModuleCat.{v} R)).EnoughInjectives :=
  ExactStructure.abelian_enoughInjectives

variable {R}

/-- For a `v`-small ring `R`, `(ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius` holds if and
only if categorical projective and injective objects in `ModuleCat.{v} R` coincide. -/
theorem abelian_isFrobenius_iff_object [Small.{v} R] :
    (ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius ↔
      ∀ X : ModuleCat.{v} R, Projective X ↔ Injective X := by
  refine ⟨fun hF X ↦ ?_, fun h ↦
    { enoughProjectives := abelian_enoughProjectives R
      enoughInjectives := abelian_enoughInjectives R
      projective_iff_injective := fun X ↦ by
        rw [ExactStructure.abelian_isProjective_iff, ExactStructure.abelian_isInjective_iff]
        exact h X }⟩
  rw [← ExactStructure.abelian_isProjective_iff, ← ExactStructure.abelian_isInjective_iff]
  exact hF.projective_iff_injective X

/-- **Abelian Frobenius calibration of `ModuleCat.{v} R`**: for any `v`-small ring `R` (automatic at
`v = u`), `(ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius` holds if and only if a left
`R`-module `M : Type v` is projective if and only if it is injective. -/
theorem abelian_isFrobenius_iff [Small.{v} R] :
    (ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Module.Projective R M ↔ Module.Injective R M := by
  rw [abelian_isFrobenius_iff_object]
  refine ⟨fun h M _ _ ↦ ?_, fun h X ↦ ?_⟩
  · rw [IsProjective.iff_projective, Module.injective_iff_injective_object]
    exact h (ModuleCat.of R M)
  · change Projective (ModuleCat.of R X) ↔ Injective (ModuleCat.of R X)
    rw [← IsProjective.iff_projective, ← Module.injective_iff_injective_object]
    exact h X

/-- **Abelian Frobenius calibration of `ModuleCat.{u} R`**: over any ring `R : Type u` (with zero
smallness hypotheses), `(ExactStructure.abelian (ModuleCat.{u} R)).IsFrobenius` holds if and only
if a left `R`-module `M : Type u` is projective if and only if it is injective. -/
theorem abelian_isFrobenius_iff_univ :
    (ExactStructure.abelian (ModuleCat.{u} R)).IsFrobenius ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        Module.Projective R M ↔ Module.Injective R M :=
  abelian_isFrobenius_iff

end AbelianCalibration

end ModuleCat

namespace Ring

section FaithWalkerConverse

variable {R : Type u} [Ring R]

/-- **Faith--Walker converse (self-injectivity)**: if projective and injective left `R`-modules in
`Type v` coincide (for `R` `v`-small, automatic at `v = u`), then `R` is left self-injective. -/
theorem isLeftSelfInjective_of_projective_iff_injective [Small.{v} R]
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      Module.Projective R M ↔ Module.Injective R M) :
    IsLeftSelfInjective R :=
  IsLeftSelfInjective.of_forall_projective_injective.{u, v} fun P _ _ hP ↦ (h P).mp hP

/-- **Faith--Walker converse (left Noetherianity)**: if projective and injective left `R`-modules
in `Type v` coincide (for `R` `v`-small, automatic at `v = u`), then `R` is left Noetherian (via
projectivity of direct sums and the Bass--Papp converse). -/
theorem isNoetherianRing_of_projective_iff_injective [Small.{v} R]
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      Module.Projective R M ↔ Module.Injective R M) :
    IsNoetherianRing R := by
  refine isNoetherianRing_of_forall_nat_dfinsupp_injective.{u, v} fun E _ _ hE ↦ ?_
  classical
  have : ∀ k : ULift.{v} ℕ, Module.Projective R (E k.down) := fun k ↦ (h (E k.down)).mpr (hE k.down)
  have hInj : Module.Injective R (Π₀ k : ULift.{v} ℕ, E k.down) :=
    (h (Π₀ k : ULift.{v} ℕ, E k.down)).mp inferInstance
  exact ((Module.Baer.of_injective hInj).of_equiv (DFinsupp.domLCongr Equiv.ulift)).injective

/-- **Faith--Walker converse**: if a left `R`-module `M : Type v` (for `R` `v`-small, automatic at
`v = u`) is projective if and only if it is injective, then `R` is left self-injective and left
Noetherian, and `ModuleCat.{v} R` with its abelian exact structure is Frobenius. -/
theorem isLeftSelfInjective_and_isNoetherian_of_projective_iff_injective [Small.{v} R]
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      Module.Projective R M ↔ Module.Injective R M) :
    IsLeftSelfInjective R ∧ IsNoetherianRing R ∧
      (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius :=
  ⟨isLeftSelfInjective_of_projective_iff_injective h,
    isNoetherianRing_of_projective_iff_injective h,
    ModuleCat.abelian_isFrobenius_iff.mpr h⟩

end FaithWalkerConverse

end Ring

namespace ModuleCat

section FrobeniusConverse

variable {R : Type u} [Ring R] [Small.{v} R]

/-- If `(TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius` holds, `R` is left
self-injective. -/
theorem isLeftSelfInjective_of_abelian_isFrobenius
    (hF : (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius) :
    Ring.IsLeftSelfInjective R :=
  Ring.isLeftSelfInjective_of_projective_iff_injective (abelian_isFrobenius_iff.mp hF)

/-- If `(TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius` holds, `R` is left
Noetherian. -/
theorem isNoetherianRing_of_abelian_isFrobenius
    (hF : (TauCeti.ExactStructure.abelian (ModuleCat.{v} R)).IsFrobenius) :
    IsNoetherianRing R :=
  Ring.isNoetherianRing_of_projective_iff_injective (abelian_isFrobenius_iff.mp hF)

end FrobeniusConverse

/-! ### Concrete nontrivial positive and negative witnesses -/

/-- **Non-semisimple Frobenius witness (`ℚ[X]/(X²)`)**: `AdjoinRoot (X ^ 2 : Polynomial ℚ)` is
nontrivial and not semisimple, yet `ModuleCat.{0} (AdjoinRoot (X ^ 2 : Polynomial ℚ))` is a
Frobenius exact category. -/
theorem abelian_isFrobenius_adjoinRoot_X_sq_rat :
    Nontrivial (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)) ∧
      ¬ IsSemisimpleRing (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)) ∧
      (TauCeti.ExactStructure.abelian
        (ModuleCat.{0} (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)))).IsFrobenius := by
  let g : Polynomial ℚ := Polynomial.X ^ 2
  have hm : g.Monic := Polynomial.monic_X_pow 2
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by simp [g])
  have : FiniteDimensional ℚ (AdjoinRoot g) := hm.finite_adjoinRoot
  have hFrob : (TauCeti.ExactStructure.abelian (ModuleCat.{0} (AdjoinRoot g))).IsFrobenius :=
    ModuleCat.abelian_isFrobenius
      (AdjoinRoot.isSymmetricFrobeniusFunctional_lastCoeff hm).isFrobeniusFunctional
  refine ⟨inferInstance, fun hSS ↦ ?_, hFrob⟩
  let r : AdjoinRoot g := AdjoinRoot.root g
  have hr_sq : r * r = 0 := by
    change AdjoinRoot.mk g (Polynomial.X * Polynomial.X) = 0
    rw [← sq, AdjoinRoot.mk_self]
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    have hle := Polynomial.natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hr0)
      (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℚ) ≠ 0)
    simp [g] at hle
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {r})
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ Ideal.mem_span_singleton_self e)
  have he0 : k * r = 0 := by
    calc k * r = (k * r) * (k * r) := he.eq.symm
      _ = k * k * (r * r) := by ring
      _ = 0 := by rw [hr_sq, mul_zero]
  rw [he0, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
  exact hr_ne ((Submodule.mem_bot _).mp (hspan ▸ Ideal.mem_span_singleton_self r))

end ModuleCat

namespace Ring

/-- **Nontrivial non-semisimple projective-to-injective witness (`ZMod 4`)**: `ℤ/4ℤ` is nontrivial
and not semisimple, yet every projective `ZMod 4`-module in any universe `Type v` is injective. -/
theorem moduleInjective_zmod_four_of_projective :
    Nontrivial (ZMod 4) ∧ ¬ IsSemisimpleRing (ZMod 4) ∧
      ∀ (P : Type v) [AddCommGroup P] [Module (ZMod 4) P] [Module.Projective (ZMod 4) P],
        Module.Injective (ZMod 4) P :=
  ⟨⟨⟨0, 1, by decide⟩⟩, isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing.2,
    fun P _ _ _ ↦ Module.Injective.of_projective (R := ZMod 4) (P := P)⟩

/-- **Separation witness (`ℤ`)**: `ℤ` is a nontrivial Noetherian ring over which countable direct
sums `ℕ →₀ ℚ` of the injective module `ℚ` are injective (by Bass--Papp), yet `ℤ` is not left
self-injective and `ModuleCat.{0} ℤ` is not Frobenius. -/
theorem moduleInjective_finsupp_int_rat_and_not_isFrobenius_int :
    Nontrivial ℤ ∧ IsNoetherianRing ℤ ∧ Module.Injective ℤ (ℕ →₀ ℚ) ∧
      ¬ IsLeftSelfInjective ℤ ∧
      ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsFrobenius := by
  have hInjQ : Module.Injective ℤ (ℕ →₀ ℚ) :=
    Module.Injective.finsupp_of_baer ℕ (Module.Baer.of_isDivisibleBy ℚ)
  have hnotSelf : ¬ IsLeftSelfInjective ℤ := isNoetherianRing_int_and_not_isLeftSelfInjective.2.1
  exact ⟨inferInstance, inferInstance, hInjQ, hnotSelf,
    fun hF ↦ hnotSelf (ModuleCat.isLeftSelfInjective_of_abelian_isFrobenius hF)⟩

/-- **Separation witness (`ℕ → ℚ`)**: `ℕ → ℚ` is a nontrivial two-sided self-injective ring, yet
because `ℕ → ℚ` is not Noetherian, the countable free direct sum `ℕ →₀ (ℕ → ℚ)` fails Baer's
criterion and is not injective, and `ModuleCat.{0} (ℕ → ℚ)` is not Frobenius. -/
theorem isSelfInjective_nat_arrow_rat_and_not_injective_finsupp :
    Nontrivial (ℕ → ℚ) ∧ IsSelfInjective (ℕ → ℚ) ∧
      Module.Free (ℕ → ℚ) (ℕ →₀ (ℕ → ℚ)) ∧
      ¬ Module.Baer (ℕ → ℚ) (ℕ →₀ (ℕ → ℚ)) ∧
      ¬ Module.Injective (ℕ → ℚ) (ℕ →₀ (ℕ → ℚ)) ∧
      ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} (ℕ → ℚ))).IsFrobenius := by
  classical
  have hnotBaer : ¬ Module.Baer (ℕ → ℚ) (ℕ →₀ (ℕ → ℚ)) := by
    intro hB
    let I : Ideal (ℕ → ℚ) :=
      { carrier := {x : ℕ → ℚ | (Function.support x).Finite}
        add_mem' := fun ha hb ↦ (ha.union hb).subset (Function.support_add _ _)
        zero_mem' := by simp
        smul_mem' := fun c x hx ↦ hx.subset (Function.support_mul_subset_right c x) }
    let f : I →ₗ[ℕ → ℚ] (ℕ →₀ (ℕ → ℚ)) :=
      { toFun := fun x ↦
          Finsupp.onFinset x.property.toFinset (fun n ↦ Pi.single n (x.val n)) fun n hn ↦ by
            rw [Set.Finite.mem_toFinset, Function.mem_support]
            exact fun h0 ↦ hn (by rw [h0, Pi.single_zero])
        map_add' := fun x y ↦ by ext n k; simp [Pi.single_add]
        map_smul' := fun c x ↦ by
          ext n k
          obtain rfl | hnk := eq_or_ne k n <;> simp [*] }
    obtain ⟨g, hg⟩ := hB I f
    let u : ℕ →₀ (ℕ → ℚ) := g 1
    let N : ℕ := u.support.sup fun k ↦ k + 1
    have huN : u N = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ by
      have := Finset.le_sup (f := fun k ↦ k + 1) hmem; omega
    let eN : ℕ → ℚ := Pi.single N 1
    have heN : eN ∈ I := (Set.finite_singleton N).subset Pi.support_single_subset
    have h1 : g eN N N = 1 := by rw [hg eN heN]; simp [f, eN]
    have h2 : g eN N N = 0 := by
      have hsmul : g eN = eN • u := by simpa [u] using g.map_smul eN 1
      rw [hsmul, FunLike.coe_smul, Pi.smul_apply, huN, smul_zero, Pi.zero_apply]
    linarith
  have hnotInj : ¬ Module.Injective (ℕ → ℚ) (ℕ →₀ (ℕ → ℚ)) := fun hInj ↦
    hnotBaer (Module.Baer.of_injective hInj)
  have hnotFrob : ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} (ℕ → ℚ))).IsFrobenius :=
    fun hF ↦ isSelfInjective_nat_arrow_rat_and_not_isQuasiFrobenius.2.1
      (ModuleCat.isNoetherianRing_of_abelian_isFrobenius hF)
  exact ⟨inferInstance, inferInstance, inferInstance, hnotBaer, hnotInj, hnotFrob⟩

end Ring

end
