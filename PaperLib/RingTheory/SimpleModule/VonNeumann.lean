module

public import PaperLib.RingTheory.Semisimple.Homological
public import PaperLib.RingTheory.SimpleModule.GVRing
public import PaperLib.RingTheory.Submodule.EssentialSocle
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective

import PaperLib.Algebra.Module.BaerInjective
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Kaplansky's Theorem, Singular Simple Modules, and Commutative Regularity

Let `R` be a commutative ring. Building on singular submodules and essential quotient criteria
(`PaperLib.RingTheory.Submodule.EssentialSocle`), left GV-rings
(`PaperLib.RingTheory.SimpleModule.GVRing`), and von Neumann regular rings
(`PaperLib.Topology.Separation.PSpace`, `PaperLib.RingTheory.Semisimple.Homological`), this
module establishes the ideal-idempotence, essential-ideal-idempotence, homological, singular-simple,
GV-ring, and essential-quotient Jacobson-radical characterizations of commutative von Neumann
regular rings, together with nonsingularity of projective simple ideals, vanishing of square-zero
Jacobson radicals in commutative hereditary rings, and concrete finite-ring witnesses:

* **Ideal-square and essential-ideal-square idempotence, quotients, and nonsingularity**: a
  commutative ring `R` is von Neumann regular if and only if `I ^ 2 = I` for every ideal `I`
  (`Ring.isVonNeumannRegular_iff_forall_ideal_sq_eq`), if and only if `E ^ 2 = E` for every
  essential ideal `E` (`Ring.isVonNeumannRegular_iff_forall_isEssential_ideal_sq_eq`); every
  quotient `R ⧸ I` is von Neumann regular (`Ring.isVonNeumannRegular_quotient`); and `R` is
  nonsingular (`Ring.isLeftNonsingular_of_isVonNeumannRegular`).
* **Kaplansky's V-ring theorem**: over a commutative von Neumann regular ring `R`, every simple
  `R`-module is injective (`Ring.IsVonNeumannRegular.injective_of_isSimpleModule`), and injectivity
  of all simple quotients `R ⧸ m` at maximal ideals `m`—equivalently injectivity of all simple
  `R`-modules in `Type u`—characterizes commutative von Neumann regularity
  (`Ring.isVonNeumannRegular_iff_forall_quotient_isMaximal_injective`,
  `Ring.isVonNeumannRegular_iff_forall_isSimpleModule_injective`).
* **Projective-singular dichotomy, commutative GV-rings, and essential quotient radicals**: every
  simple module `S` over a commutative ring `R` satisfies `Module.Projective R S ∨
  Module.singularSubmodule R S = ⊤`
  (`IsSimpleModule.projective_or_singularSubmodule_eq_top_of_commRing`),
  and every projective simple `R`-module is injective
  (`IsSimpleModule.injective_of_projective_of_commRing`). Hence `R` is von Neumann regular iff
  every simple `R`-module `S` with `Module.singularSubmodule R S = ⊤` is injective
  (`Ring.isVonNeumannRegular_iff_forall_singular_isSimpleModule_injective`), iff `R` is a left
  GV-ring (`Ring.isVonNeumannRegular_iff_isLeftGVRing`), iff `R` is nonsingular and
  `Module.jacobson R (R ⧸ K) = ⊥` for every essential ideal `K`
  (`Ring.isVonNeumannRegular_iff_isLeftNonsingular_and_forall_isEssential_jacobson`).
* **Projective simple ideals, hereditary Jacobson radicals, and `ZMod` witnesses**: over a
  commutative ring `R`, no projective simple ideal `I` satisfies `Module.singularSubmodule R I = ⊤`
  (`Ideal.singularSubmodule_ne_top_of_isSimpleModule_of_projective`,
  `Ideal.singularSubmodule_ne_top_of_isSimpleModule_of_forall_projective`), and if every ideal of
  `R` is projective and `Ring.jacobson R ^ 2 = ⊥` then `Ring.jacobson R = ⊥`
  (`Ring.jacobson_eq_bot_of_forall_ideal_projective_of_sq_eq_bot`); concrete witnesses are verified
  on `ZMod 6` and `(ZMod 4) ⧸ Ideal.span {2}`.

## Main declarations

- `Ring.isVonNeumannRegular_iff_forall_ideal_sq_eq`,
  `Ring.isVonNeumannRegular_iff_forall_isEssential_ideal_sq_eq`,
  `Ring.isVonNeumannRegular_quotient`, `Ring.isLeftNonsingular_of_isVonNeumannRegular`.
- `Ring.IsVonNeumannRegular.injective_of_isSimpleModule`,
  `Ring.isVonNeumannRegular_iff_forall_quotient_isMaximal_injective`,
  `Ring.isVonNeumannRegular_iff_forall_isSimpleModule_injective`.
- `IsSimpleModule.projective_or_singularSubmodule_eq_top_of_commRing`,
  `IsSimpleModule.injective_of_projective_of_commRing`,
  `Ring.isVonNeumannRegular_iff_forall_singular_isSimpleModule_injective`,
  `Ring.isVonNeumannRegular_iff_isLeftGVRing`,
  `Ring.isVonNeumannRegular_iff_isLeftNonsingular_and_forall_isEssential_jacobson`.
- `Ideal.singularSubmodule_ne_top_of_isSimpleModule_of_projective`,
  `Ideal.singularSubmodule_ne_top_of_isSimpleModule_of_forall_projective`,
  `Ring.jacobson_eq_bot_of_forall_ideal_projective_of_sq_eq_bot`.
- `Ring.isVonNeumannRegular_zmod_six`, `Ring.not_isLeftGVRing_zmod_four`,
  `Ideal.isMaximal_span_two_zmod_four`, `Module.isSimpleModule_quotient_span_two_zmod_four`,
  `Module.singularSubmodule_quotient_span_two_zmod_four_eq_top`,
  `Module.not_injective_quotient_span_two_zmod_four`.

## References

* Rameez Raja, Shariefuddin Pirzada, *Essential ideals represented by mod-annihilators of
  modules*, arXiv:2203.02463 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

section IdealSquareAndNonsingular

variable {R : Type*} [CommRing R]

private lemma ideal_pow_two_pow_eq_of_forall_sq_eq (hsq : ∀ I : Ideal R, I ^ 2 = I) :
    ∀ (k : ℕ) (I : Ideal R), I ^ (2 ^ k) = I
  | 0, I => by rw [pow_zero, pow_one]
  | k + 1, I => by rw [pow_succ, pow_mul, ideal_pow_two_pow_eq_of_forall_sq_eq hsq k I, hsq I]

/-- A commutative ring `R` is von Neumann regular if and only if every ideal `I : Ideal R` is
idempotent (`I ^ 2 = I`). -/
theorem Ring.isVonNeumannRegular_iff_forall_ideal_sq_eq :
    Ring.IsVonNeumannRegular R ↔ ∀ I : Ideal R, I ^ 2 = I := by
  have htfae : Ring.IsVonNeumannRegular R ↔ ∀ I : Ideal R, I.IsRadical :=
    (Ring.isVonNeumannRegular_comm_tfae R).out 1 2 rfl rfl
  rw [htfae]
  refine ⟨fun hrad I ↦ le_antisymm (Ideal.pow_le_self (by decide : 2 ≠ 0)) fun x hx ↦
    hrad (I ^ 2) ⟨2, Ideal.pow_mem_pow hx 2⟩, fun hsq I x ⟨n, hxn⟩ ↦ ?_⟩
  rcases eq_zero_or_pos n with rfl | _
  · rw [pow_zero] at hxn
    simpa using I.mul_mem_left x hxn
  · have hle : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
    have hx2n : x ^ (2 ^ n) ∈ I := by
      have hsplit : x ^ (2 ^ n) = x ^ (2 ^ n - n) * x ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      exact I.mul_mem_left _ hxn
    have hspan : Ideal.span ({x} : Set R) ≤ I := by
      calc
        Ideal.span ({x} : Set R) = Ideal.span ({x} : Set R) ^ (2 ^ n) :=
          (ideal_pow_two_pow_eq_of_forall_sq_eq hsq n _).symm
        _ = Ideal.span ({x ^ (2 ^ n)} : Set R) := Ideal.span_singleton_pow x (2 ^ n)
        _ ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hx2n
    exact hspan (Ideal.mem_span_singleton_self x)

/-- A commutative ring `R` is von Neumann regular if and only if every essential ideal
`E : Ideal R` (`TauCeti.IsEssential E`) satisfies `E ^ 2 = E`. -/
theorem Ring.isVonNeumannRegular_iff_forall_isEssential_ideal_sq_eq :
    Ring.IsVonNeumannRegular R ↔ ∀ E : Ideal R, TauCeti.IsEssential E → E ^ 2 = E := by
  rw [Ring.isVonNeumannRegular_iff_forall_ideal_sq_eq]
  refine ⟨fun h E _ ↦ h E, fun hess A ↦ le_antisymm (Ideal.pow_le_self (by decide : 2 ≠ 0)) ?_⟩
  intro x hx
  obtain ⟨J, hJ⟩ := Submodule.exists_maximal_inf_eq_bot A
  have hJ_max : Maximal (Disjoint A) J :=
    ⟨disjoint_iff.mpr hJ.prop, fun {_} hBL hJB ↦ hJ.2 (disjoint_iff.mp hBL) hJB⟩
  have hAJ_ess : TauCeti.IsEssential (A ⊔ J) := Submodule.isEssential_sup_of_maximal_disjoint hJ_max
  have hAJ_le : (A ⊔ J) ^ 2 ≤ A ^ 2 ⊔ J := by
    rw [sq, Submodule.mul_le]
    rintro u hu v hv
    rcases Submodule.mem_sup.mp hu with ⟨a₁, ha₁, j₁, hj₁, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨a₂, ha₂, j₂, hj₂, rfl⟩
    have hmul : (a₁ + j₁) * (a₂ + j₂) = a₁ * a₂ + (a₁ * j₂ + j₁ * a₂ + j₁ * j₂) := by ring
    rw [hmul]
    refine Submodule.add_mem_sup (by rw [sq]; exact Ideal.mul_mem_mul ha₁ ha₂) ?_
    exact add_mem (add_mem (Ideal.mul_mem_left J a₁ hj₂) (Ideal.mul_mem_right a₂ J hj₁))
      (Ideal.mul_mem_left J j₁ hj₂)
  have hx_mem : x ∈ A ^ 2 ⊔ J :=
    hAJ_le ((hess (A ⊔ J) hAJ_ess).symm ▸ Submodule.mem_sup_left hx)
  rcases Submodule.mem_sup.mp hx_mem with ⟨u, hu, j, hj, rfl⟩
  have hjA : j ∈ A := by
    have heq : j = (u + j) - u := (add_sub_cancel_left u j).symm
    rw [heq]
    exact sub_mem hx (Ideal.pow_le_self (by decide : 2 ≠ 0) hu)
  have hj0 : j = 0 := (Submodule.mem_bot R).mp (hJ.prop ▸ ⟨hjA, hj⟩)
  rwa [hj0, add_zero]

/-- Every quotient ring `R ⧸ I` of a commutative von Neumann regular ring `R` by an ideal
`I : Ideal R` is von Neumann regular. -/
theorem Ring.isVonNeumannRegular_quotient [Ring.IsVonNeumannRegular R] (I : Ideal R) :
    Ring.IsVonNeumannRegular (R ⧸ I) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self a
  exact ⟨Ideal.Quotient.mk I x, by rw [← map_mul, ← map_mul, hx]⟩

/-- Every commutative von Neumann regular ring `R` is nonsingular (`Ring.IsLeftNonsingular R`). -/
theorem Ring.isLeftNonsingular_of_isVonNeumannRegular [Ring.IsVonNeumannRegular R] :
    Ring.IsLeftNonsingular R := by
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff, eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  obtain ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self a
  have he_idem : IsIdempotentElem (x * a) := by
    calc
      (x * a) * (x * a) = x * (a * x * a) := by ring
      _ = x * a := by rw [hx]
  have he_sing : x * a ∈ Module.singularSubmodule R R :=
    (Module.singularSubmodule R R).smul_mem x ha
  have he0 : x * a = 0 := he_idem.eq_zero_of_mem_singularSubmodule he_sing
  calc
    a = a * (x * a) := by linear_combination -hx
    _ = 0 := by rw [he0, mul_zero]

end IdealSquareAndNonsingular

section KaplanskyAndSimpleModules

private lemma baer_quotient_of_isMaximal_of_apply_eq_zero {R : Type*} [CommRing R] {m : Ideal R}
    (hm : m.IsMaximal)
    (hkill : ∀ (I : Ideal R) (g : I →ₗ[R] R ⧸ m) (a : R) (haI : a ∈ I), a ∈ m → g ⟨a, haI⟩ = 0) :
    Module.Baer R (R ⧸ m) := by
  intro I g
  by_cases hIm : I ≤ m
  · exact ⟨0, fun x hx ↦ (hkill I g x hx (hIm hx)).symm⟩
  · obtain ⟨b, hbI, hbm⟩ := not_le_iff_exists_mem_notMem.mp hIm
    obtain ⟨r, m₀, hm₀, hrm⟩ := hm.exists_inv hbm
    have hrbI : r * b ∈ I := I.mul_mem_left r hbI
    refine ⟨LinearMap.toSpanSingleton R (R ⧸ m) (g ⟨r * b, hrbI⟩), fun x hxI ↦ ?_⟩
    have hdiff_m : x - x * (r * b) ∈ m := by
      have heq : x - x * (r * b) = x * m₀ := by linear_combination -x * hrm
      rw [heq]
      exact m.mul_mem_left x hm₀
    have hdiff_I : x - x * (r * b) ∈ I := sub_mem hxI (I.mul_mem_left x hrbI)
    have hsub_eq : (⟨x - x * (r * b), hdiff_I⟩ : I) = ⟨x, hxI⟩ - x • ⟨r * b, hrbI⟩ :=
      Subtype.ext rfl
    have hg0 : g (⟨x, hxI⟩ - x • ⟨r * b, hrbI⟩) = 0 := by
      rw [← hsub_eq]
      exact hkill I g _ hdiff_I hdiff_m
    rw [map_sub, map_smul, sub_eq_zero] at hg0
    simpa [LinearMap.toSpanSingleton_apply] using hg0.symm

/-- Over a commutative von Neumann regular ring `R`, every simple `R`-module `S` is injective over
`R`. -/
theorem Ring.IsVonNeumannRegular.injective_of_isSimpleModule {R : Type*} [CommRing R]
    [Ring.IsVonNeumannRegular R] {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Module.Injective R S := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R S›
  refine (Module.Baer.of_equiv e.symm (baer_quotient_of_isMaximal_of_apply_eq_zero hm ?_)).injective
  intro I g a haI ham
  obtain ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self a
  have h1a : (1 - a * x) • (⟨a, haI⟩ : I) = 0 := by
    ext
    change (1 - a * x) * a = 0
    linear_combination -hx
  have hsmul0 : (1 - a * x) • g ⟨a, haI⟩ = 0 := by
    rw [← map_smul, h1a, map_zero]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective m (g ⟨a, haI⟩)
  have hax0 : (a * x) • g ⟨a, haI⟩ = 0 := by
    rw [← hy, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact m.mul_mem_right y (m.mul_mem_right x ham)
  rw [sub_smul, one_smul, hax0, sub_zero] at hsmul0
  exact hsmul0

/-- A commutative ring `R` is von Neumann regular if and only if for every maximal ideal
`m : Ideal R`, the simple quotient `R`-module `R ⧸ m` is injective over `R`. -/
theorem Ring.isVonNeumannRegular_iff_forall_quotient_isMaximal_injective {R : Type*} [CommRing R] :
    Ring.IsVonNeumannRegular R ↔ ∀ m : Ideal R, m.IsMaximal → Module.Injective R (R ⧸ m) := by
  refine ⟨fun _ m hm ↦ ?_, fun hinj ↦ ?_⟩
  · have : IsSimpleModule R (R ⧸ m) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨m, hm, ⟨LinearEquiv.refl R (R ⧸ m)⟩⟩
    exact Ring.IsVonNeumannRegular.injective_of_isSimpleModule
  · rw [Ring.isVonNeumannRegular_iff]
    intro a
    by_contra! hno
    have ha_not : a ∉ Ideal.span ({a * a} : Set R) := by
      intro hmem
      obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hmem
      exact hno x (by linear_combination -hx)
    let J : Ideal R := Submodule.comap (LinearMap.mulRight R a) (Ideal.span ({a * a} : Set R))
    have hJ_ne_top : J ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one]
      intro h1
      apply ha_not
      simpa [J] using h1
    obtain ⟨m, hm, hJm⟩ := J.exists_le_maximal hJ_ne_top
    have ha_m : a ∈ m := hJm (Ideal.mem_span_singleton_self (a * a))
    let K : Ideal R := LinearMap.ker (LinearMap.mulRight R a)
    have hKm : K ≤ m := fun r hr ↦ hJm (by
      have hra : r * a = 0 := LinearMap.mem_ker.mp hr
      change r * a ∈ Ideal.span ({a * a} : Set R)
      rw [hra]
      exact Submodule.zero_mem _)
    let i : (R ⧸ K) →ₗ[R] R := K.liftQ (LinearMap.mulRight R a) le_rfl
    have hi_inj : Function.Injective i :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' K (LinearMap.mulRight R a) rfl)
    let g : (R ⧸ K) →ₗ[R] R ⧸ m := K.liftQ m.mkQ (by rwa [Submodule.ker_mkQ])
    obtain ⟨h, hh⟩ := (hinj m hm).out i hi_inj g
    have hh1 : h a = Submodule.Quotient.mk 1 := by
      have hstep : h ((1 : R) * a) = Submodule.Quotient.mk 1 := hh (Submodule.Quotient.mk (1 : R))
      rwa [one_mul] at hstep
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective m (h 1)
    have hh_ac : h a = Submodule.Quotient.mk (a * c) := by
      have ha1 : (a : R) = a • (1 : R) := (mul_one a).symm
      conv_lhs => rw [ha1]
      rw [map_smul, ← hc, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    have hsub_m : a * c - 1 ∈ m := (Submodule.Quotient.eq m).mp (hh_ac.symm.trans hh1)
    have h1_m : (1 : R) ∈ m := by
      have heq : (1 : R) = a * c - (a * c - 1) := by ring
      rw [heq]
      exact sub_mem (m.mul_mem_right c ha_m) hsub_m
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1_m)

/-- **Kaplansky's theorem** (with Rosenberg--Zelinsky): a commutative ring `R` in `Type u` is von
Neumann regular if and only if every simple `R`-module in `Type u` is injective over `R`. -/
theorem Ring.isVonNeumannRegular_iff_forall_isSimpleModule_injective {R : Type u} [CommRing R] :
    Ring.IsVonNeumannRegular R ↔
      ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S], Module.Injective R S := by
  rw [Ring.isVonNeumannRegular_iff_forall_quotient_isMaximal_injective]
  refine ⟨fun hinj S _ _ _ ↦ ?_, fun hinj m hm ↦ ?_⟩
  · obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R S›
    exact (Module.Baer.of_equiv e.symm (Module.Baer.of_injective (hinj m hm))).injective
  · have : IsSimpleModule R (R ⧸ m) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨m, hm, ⟨LinearEquiv.refl R (R ⧸ m)⟩⟩
    exact hinj (R ⧸ m)

/-- Every simple module `S` over a commutative ring `R` is either projective over `R` or satisfies
`Module.singularSubmodule R S = ⊤`. -/
theorem IsSimpleModule.projective_or_singularSubmodule_eq_top_of_commRing {R : Type*} [CommRing R]
    {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Module.Projective R S ∨ Module.singularSubmodule R S = ⊤ := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R S›
  by_cases hess : TauCeti.IsEssential m
  · exact Or.inr
      (e.singularSubmodule_eq_top_iff.mpr
        ((Ideal.isEssential_iff_singularSubmodule_quotient_eq_top m).mp hess))
  · rw [TauCeti.isEssential_iff] at hess
    push Not at hess
    obtain ⟨K, hmK_bot, hK_ne_bot⟩ := hess
    have hK_not_le : ¬ K ≤ m := fun hle ↦
      hK_ne_bot ((inf_eq_right.mpr hle).symm.trans hmK_bot)
    have hmK_top : m ⊔ K = ⊤ := by
      by_contra hne_top
      exact hK_not_le (le_sup_right.trans (hm.eq_of_le hne_top le_sup_left).symm.le)
    obtain ⟨m₀, hm₀, e₀, he₀, hsum⟩ :=
      Submodule.mem_sup.mp (hmK_top.symm ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)))
    have hker : m ≤ LinearMap.ker (LinearMap.mulRight R e₀) := fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.mulRight_apply, ← Submodule.mem_bot (R := R), ← hmK_bot]
      exact ⟨m.mul_mem_right e₀ hr, K.smul_mem r he₀⟩
    let s : (R ⧸ m) →ₗ[R] R := m.liftQ (LinearMap.mulRight R e₀) hker
    have hs : m.mkQ ∘ₗ s = LinearMap.id := LinearMap.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective m q
      change Submodule.Quotient.mk (r * e₀) = Submodule.Quotient.mk r
      rw [Submodule.Quotient.eq]
      have heq : r * e₀ - r = -(r * m₀) := by linear_combination r * hsum
      rw [heq]
      exact neg_mem (m.mul_mem_left r hm₀)
    have : Module.Projective R (R ⧸ m) := Module.Projective.of_split s m.mkQ hs
    exact Or.inl (Module.Projective.of_equiv e.symm)

/-- Over a commutative ring `R`, every projective simple `R`-module `S` is injective over `R`. -/
theorem IsSimpleModule.injective_of_projective_of_commRing {R : Type*} [CommRing R]
    {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S] [Module.Projective R S] :
    Module.Injective R S := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R S›
  have : Module.Projective R (R ⧸ m) := Module.Projective.of_equiv e
  obtain ⟨s, hs⟩ := Module.projective_lifting_property m.mkQ LinearMap.id m.mkQ_surjective
  let e₀ : R := s (Submodule.Quotient.mk 1)
  have h1e₀ : 1 - e₀ ∈ m := by
    have hmk : Submodule.Quotient.mk (p := m) e₀ = Submodule.Quotient.mk 1 :=
      DFunLike.congr_fun hs (Submodule.Quotient.mk 1)
    exact (Submodule.Quotient.eq m).mp hmk.symm
  refine (Module.Baer.of_equiv e.symm (baer_quotient_of_isMaximal_of_apply_eq_zero hm ?_)).injective
  intro I g a haI ham
  have hae₀ : e₀ • (⟨a, haI⟩ : I) = 0 := by
    ext
    change e₀ * a = 0
    have ha_smul : a * e₀ = 0 := by
      change a • s (Submodule.Quotient.mk 1) = 0
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero m).mpr ham, map_zero]
    rw [mul_comm, ha_smul]
  have he₀_g : e₀ • g ⟨a, haI⟩ = 0 := by
    rw [← map_smul, hae₀, map_zero]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective m (g ⟨a, haI⟩)
  have h1_sub_g : (1 - e₀) • g ⟨a, haI⟩ = 0 := by
    rw [← hy, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact m.mul_mem_right y h1e₀
  have hsum : g ⟨a, haI⟩ = (1 - e₀) • g ⟨a, haI⟩ + e₀ • g ⟨a, haI⟩ := by
    rw [sub_smul, one_smul, sub_add_cancel]
  rw [hsum, h1_sub_g, he₀_g, add_zero]

/-- A commutative ring `R` in `Type u` is von Neumann regular if and only if every simple
`R`-module `S` in `Type u` with `Module.singularSubmodule R S = ⊤` is injective over `R`. -/
theorem Ring.isVonNeumannRegular_iff_forall_singular_isSimpleModule_injective
    {R : Type u} [CommRing R] :
    Ring.IsVonNeumannRegular R ↔
      ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
        Module.singularSubmodule R S = ⊤ → Module.Injective R S := by
  rw [Ring.isVonNeumannRegular_iff_forall_isSimpleModule_injective]
  refine ⟨fun hinj S _ _ _ _ ↦ hinj S, fun hinj S _ _ _ ↦ ?_⟩
  rcases IsSimpleModule.projective_or_singularSubmodule_eq_top_of_commRing (R := R) (S := S)
    with hproj | hsing
  · let _ := hproj
    exact IsSimpleModule.injective_of_projective_of_commRing
  · exact hinj S hsing

/-- A commutative ring `R` in `Type u` is von Neumann regular if and only if `R` is a left GV-ring
(`Ring.IsLeftGVRing R`). -/
theorem Ring.isVonNeumannRegular_iff_isLeftGVRing {R : Type u} [CommRing R] :
    Ring.IsVonNeumannRegular R ↔ Ring.IsLeftGVRing R := by
  rw [Ring.isVonNeumannRegular_iff_forall_isSimpleModule_injective, Ring.isLeftGVRing_iff]
  refine ⟨fun hinj S _ _ _ ↦ Or.inr (hinj S), fun hgv S _ _ _ ↦ ?_⟩
  rcases hgv S with hproj | hinj
  · let _ := hproj
    exact IsSimpleModule.injective_of_projective_of_commRing
  · exact hinj

end KaplanskyAndSimpleModules

section EssentialQuotientJacobson

private noncomputable def disjointSupEquiv {R : Type*} [Ring R] {M : Type*} [AddCommGroup M]
    [Module R M] {I J : Submodule R M} (hIJ : I ⊓ J = ⊥) :
    (I × J) ≃ₗ[R] ↥(I ⊔ J) :=
  LinearEquiv.ofBijective
    ((I.subtype.coprod J.subtype).codRestrict (I ⊔ J) fun p ↦
      add_mem (Submodule.mem_sup_left p.1.property) (Submodule.mem_sup_right p.2.property))
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab ↦ by
      have hsum : (a₁ : M) + (b₁ : M) = (a₂ : M) + (b₂ : M) := congrArg Subtype.val hab
      have ha_mem : (a₁ : M) - (a₂ : M) ∈ I ⊓ J :=
        ⟨sub_mem a₁.property a₂.property, by
          have heq : (a₁ : M) - (a₂ : M) = (b₂ : M) - (b₁ : M) := by
            rw [sub_eq_sub_iff_add_eq_add, add_comm (b₂ : M)]
            exact hsum
          rw [heq]
          exact sub_mem b₂.property b₁.property⟩
      have ha0 : a₁ = a₂ := Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot R).mp (hIJ ▸ ha_mem)))
      subst ha0
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hsum)),
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩⟩

private lemma disjointSupEquiv_inl {R : Type*} [Ring R] {M : Type*} [AddCommGroup M]
    [Module R M] {I J : Submodule R M} (hIJ : I ⊓ J = ⊥) (x : I) :
    disjointSupEquiv hIJ (x, 0) = ⟨(x : M), Submodule.mem_sup_left x.property⟩ := by
  ext
  change (x : M) + 0 = (x : M)
  exact add_zero (x : M)

/-- A commutative ring `R` in `Type u` is von Neumann regular if and only if `R` is nonsingular and
`Module.jacobson R (R ⧸ K) = ⊥` for every essential ideal `K : Ideal R`. -/
theorem Ring.isVonNeumannRegular_iff_isLeftNonsingular_and_forall_isEssential_jacobson
    {R : Type u} [CommRing R] :
    Ring.IsVonNeumannRegular R ↔
      Ring.IsLeftNonsingular R ∧
        ∀ K : Ideal R, TauCeti.IsEssential K → Module.jacobson R (R ⧸ K) = ⊥ := by
  refine ⟨fun _ ↦ ⟨Ring.isLeftNonsingular_of_isVonNeumannRegular, fun K _ ↦ ?_⟩,
    fun ⟨hns, hjac⟩ ↦ ?_⟩
  · have : Ring.IsVonNeumannRegular (R ⧸ K) := Ring.isVonNeumannRegular_quotient K
    have hjac_ring : Ring.jacobson (R ⧸ K) = ⊥ := Ring.IsVonNeumannRegular.jacobson_eq_bot
    exact SetLike.ext' ((Ring.coe_jacobson_quotient K).symm.trans (by simp [hjac_ring]))
  · rw [Ring.isVonNeumannRegular_iff_forall_singular_isSimpleModule_injective]
    intro S _ _ _ hsing
    refine Module.Baer.injective fun I g ↦ ?_
    by_cases hg0 : g = 0
    · subst hg0
      exact ⟨0, fun _ _ ↦ rfl⟩
    · have hg_surj : Function.Surjective g := by
        rw [← LinearMap.range_eq_top]
        exact (eq_bot_or_eq_top (LinearMap.range g)).resolve_left
          (mt LinearMap.range_eq_bot.mp hg0)
      obtain ⟨J, hJ⟩ := Submodule.exists_maximal_inf_eq_bot I
      have hJ_max : Maximal (Disjoint I) J :=
        ⟨disjoint_iff.mpr hJ.prop, fun {_} hBL hJB ↦ hJ.2 (disjoint_iff.mp hBL) hJB⟩
      have hIJ_ess : TauCeti.IsEssential (I ⊔ J) :=
        Submodule.isEssential_sup_of_maximal_disjoint hJ_max
      let eIJ : (I × J) ≃ₗ[R] ↥(I ⊔ J) := disjointSupEquiv hJ.prop
      let g₁ : ↥(I ⊔ J) →ₗ[R] S := (g.coprod (0 : J →ₗ[R] S)) ∘ₗ eIJ.symm.toLinearMap
      have hg₁_I : ∀ (x : R) (hx : x ∈ I),
          g₁ ⟨x, Submodule.mem_sup_left hx⟩ = g ⟨x, hx⟩ := by
        intro x hx
        have he : eIJ (⟨x, hx⟩, 0) = ⟨x, Submodule.mem_sup_left hx⟩ :=
          disjointSupEquiv_inl hJ.prop ⟨x, hx⟩
        have hsymm : eIJ.symm ⟨x, Submodule.mem_sup_left hx⟩ = (⟨x, hx⟩, 0) :=
          eIJ.symm_apply_eq.mpr he.symm
        simp [g₁, hsymm]
      have hg₁_surj : Function.Surjective g₁ := fun s ↦ by
        obtain ⟨x, rfl⟩ := hg_surj s
        exact ⟨⟨x.val, Submodule.mem_sup_left x.property⟩, hg₁_I x.val x.property⟩
      let K : Ideal R := Submodule.map (I ⊔ J).subtype (LinearMap.ker g₁)
      have hmem_K_iff : ∀ z : ↥(I ⊔ J), (z : R) ∈ K ↔ z ∈ LinearMap.ker g₁ := fun z ↦
        ⟨fun ⟨w, hw, hwz⟩ ↦ (I ⊔ J).injective_subtype hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
      have hK_ess : TauCeti.IsEssential K := by
        rw [TauCeti.isEssential_iff]
        intro L hKL
        have hM₀_bot : (I ⊔ J) ⊓ L = ⊥ := by
          by_contra hne
          let res : ↥((I ⊔ J) ⊓ L) →ₗ[R] S := g₁ ∘ₗ Submodule.inclusion inf_le_left
          have hres_inj : Function.Injective res := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro m hm
            have hmK : (m : R) ∈ K :=
              (hmem_K_iff ⟨m.val, m.property.1⟩).mpr (LinearMap.mem_ker.mp hm)
            have hm0 : (m : R) ∈ K ⊓ L := ⟨hmK, m.property.2⟩
            exact Subtype.ext ((Submodule.mem_bot R).mp (hKL ▸ hm0))
          exact ((Ring.isLeftNonsingular_iff R).mp hns).singularSubmodule_ne_top_of_ne_bot hne
            (Module.singularSubmodule_eq_top_of_injective hres_inj hsing)
        exact TauCeti.isEssential_iff.mp hIJ_ess L hM₀_bot
      let N : Submodule R (R ⧸ K) := Submodule.map K.mkQ (I ⊔ J)
      let qN : ↥(I ⊔ J) →ₗ[R] N :=
        (K.mkQ ∘ₗ (I ⊔ J).subtype).codRestrict N fun z ↦ Submodule.mem_map_of_mem z.property
      have hqN_surj : Function.Surjective qN := fun y ↦ by
        rcases Submodule.mem_map.mp y.property with ⟨r, hr, hry⟩
        exact ⟨⟨r, hr⟩, Subtype.ext hry⟩
      have hker_eq : LinearMap.ker qN = LinearMap.ker g₁ := by
        ext z
        change qN z = 0 ↔ z ∈ LinearMap.ker g₁
        rw [← Subtype.coe_inj, LinearMap.codRestrict_apply, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mkQ_apply, ZeroMemClass.coe_zero,
          Submodule.Quotient.mk_eq_zero, hmem_K_iff]
      let eNS : N ≃ₗ[R] S :=
        (qN.quotKerEquivOfSurjective hqN_surj).symm.trans
          ((Submodule.quotEquivOfEq _ _ hker_eq).trans (g₁.quotKerEquivOfSurjective hg₁_surj))
      have heNS_apply : ∀ z : ↥(I ⊔ J), eNS (qN z) = g₁ z := fun z ↦ by
        have hsymm : (qN.quotKerEquivOfSurjective hqN_surj).symm (qN z) =
            Submodule.Quotient.mk z :=
          (qN.quotKerEquivOfSurjective hqN_surj).symm_apply_eq.mpr rfl
        simp [eNS, hsymm]
      have : IsSimpleModule R N := IsSimpleModule.congr eNS
      have hN_atom : IsAtom N := isSimpleModule_iff_isAtom.mp inferInstance
      obtain ⟨z₀, hz₀N, hz₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_atom.1
      have hjac_ring : Ring.jacobson (R ⧸ K) = ⊥ :=
        SetLike.ext' ((Ring.coe_jacobson_quotient K).trans (by simp [hjac K hK_ess]))
      have hz₀_not_jac : z₀ ∉ Ring.jacobson (R ⧸ K) := by
        rw [hjac_ring, Submodule.mem_bot]
        exact hz₀0
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hz₀_not_jac
      push Not at hz₀_not_jac
      obtain ⟨M, hM_max, hz₀_not_M⟩ := hz₀_not_jac
      let MR : Submodule R (R ⧸ K) := M.restrictScalars R
      have hN_not_le : ¬ N ≤ MR := fun hle ↦ hz₀_not_M (hle hz₀N)
      have hNM_disj : Disjoint N MR := by
        rw [disjoint_iff]
        refine (hN_atom.le_iff.mp inf_le_left).resolve_right fun heq ↦ hN_not_le ?_
        exact heq.symm.le.trans inf_le_right
      obtain ⟨u, m₀, hm₀, hum⟩ := hM_max.exists_inv hz₀_not_M
      obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective u
      have hr₀z₀_N : Ideal.Quotient.mk K r₀ * z₀ ∈ N := by
        have hsmul : Ideal.Quotient.mk K r₀ * z₀ = r₀ • z₀ := rfl
        rw [hsmul]
        exact N.smul_mem r₀ hz₀N
      have hNM_codisj : Codisjoint N MR := by
        rw [codisjoint_iff, eq_top_iff]
        intro w _
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
        rw [Submodule.mem_sup]
        refine ⟨t • (Ideal.Quotient.mk K r₀ * z₀), N.smul_mem t hr₀z₀_N,
          t • m₀, MR.smul_mem t hm₀, ?_⟩
        change Ideal.Quotient.mk K t * (Ideal.Quotient.mk K r₀ * z₀) +
          Ideal.Quotient.mk K t * m₀ = Ideal.Quotient.mk K t
        linear_combination Ideal.Quotient.mk K t * hum
      have hNM_compl : IsCompl N MR := ⟨hNM_disj, hNM_codisj⟩
      refine ⟨eNS.toLinearMap ∘ₗ N.projectionOnto MR hNM_compl ∘ₗ K.mkQ, fun x hx ↦ ?_⟩
      have hxN : K.mkQ x ∈ N := Submodule.mem_map_of_mem (Submodule.mem_sup_left hx)
      have hproj : N.projectionOnto MR hNM_compl (K.mkQ x) = ⟨K.mkQ x, hxN⟩ :=
        Submodule.projectionOnto_apply_left hNM_compl ⟨K.mkQ x, hxN⟩
      have hqNx : (⟨K.mkQ x, hxN⟩ : N) = qN ⟨x, Submodule.mem_sup_left hx⟩ := rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj, hqNx, LinearEquiv.coe_toLinearMap,
        heNS_apply, hg₁_I x hx]

end EssentialQuotientJacobson

section ProjectiveIdealsAndHereditary

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, no projective simple ideal `I : Ideal R` has
`Module.singularSubmodule R I = ⊤`. -/
theorem Ideal.singularSubmodule_ne_top_of_isSimpleModule_of_projective (I : Ideal R)
    [IsSimpleModule R I] [Module.Projective R I] : Module.singularSubmodule R I ≠ ⊤ := by
  intro hsing
  have hinj : Module.Injective R I := IsSimpleModule.injective_of_projective_of_commRing
  obtain ⟨p, hp⟩ := hinj.out I.subtype I.injective_subtype LinearMap.id
  let e : R := (p 1 : R)
  have he_idem : IsIdempotentElem e := by
    have hp_e : p e = p 1 := hp (p 1)
    have hp_smul : p e = e • p 1 := by
      conv_lhs => rw [show e = e • (1 : R) from (mul_one e).symm]
      exact p.map_smul e 1
    exact congrArg Subtype.val (hp_smul.symm.trans hp_e)
  have he_ne_zero : e ≠ 0 := by
    have : Nontrivial I := IsSimpleModule.nontrivial R I
    obtain ⟨x, hx0⟩ := exists_ne (0 : I)
    intro he0
    have hp1_zero : p 1 = 0 := Subtype.ext he0
    apply hx0
    calc
      x = p (x : R) := (hp x).symm
      _ = p ((x : R) • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = (x : R) • p 1 := p.map_smul (x : R) 1
      _ = 0 := by rw [hp1_zero, smul_zero]
  have hess_I : TauCeti.IsEssential (Ideal.torsionOf R I (p 1)) :=
    Module.singularSubmodule_eq_top_iff.mp hsing (p 1)
  have htors_eq : Ideal.torsionOf R R e = Ideal.torsionOf R I (p 1) := by
    ext r
    rw [Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff, ← Subtype.coe_inj]
    rfl
  have he_mem : e ∈ Module.singularSubmodule R R := by
    rw [Module.mem_singularSubmodule_iff, htors_eq]
    exact hess_I
  exact he_ne_zero (he_idem.eq_zero_of_mem_singularSubmodule he_mem)

/-- Over a commutative hereditary ring `R` (`∀ J : Ideal R, Module.Projective R J`), no simple
ideal `I : Ideal R` satisfies `Module.singularSubmodule R I = ⊤`. -/
theorem Ideal.singularSubmodule_ne_top_of_isSimpleModule_of_forall_projective (I : Ideal R)
    [IsSimpleModule R I] (hproj : ∀ J : Ideal R, Module.Projective R J) :
    Module.singularSubmodule R I ≠ ⊤ := by
  let _ : Module.Projective R I := hproj I
  exact I.singularSubmodule_ne_top_of_isSimpleModule_of_projective

/-- Over a commutative hereditary ring `R` (`∀ J : Ideal R, Module.Projective R J`), if the
Jacobson radical has square zero (`Ring.jacobson R ^ 2 = ⊥`), then `Ring.jacobson R = ⊥`. -/
theorem Ring.jacobson_eq_bot_of_forall_ideal_projective_of_sq_eq_bot
    (hproj : ∀ J : Ideal R, Module.Projective R J) (hsq : Ring.jacobson R ^ 2 = ⊥) :
    Ring.jacobson R = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  have ha2 : a * a = 0 := by
    have hmem : a * a ∈ Ring.jacobson R ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul ha ha
    rwa [hsq, Submodule.mem_bot] at hmem
  let I : Ideal R := Ideal.span ({a} : Set R)
  let f : R →ₗ[R] I :=
    (LinearMap.mulRight R a).codRestrict I fun r ↦ Ideal.mem_span_singleton.mpr ⟨r, mul_comm r a⟩
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨r, Subtype.ext (mul_comm r a)⟩
  let _ : Module.Projective R I := hproj I
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  let aI : I := ⟨a, Ideal.mem_span_singleton_self a⟩
  let u : R := s aI
  have hua : u * a = a := congrArg Subtype.val (DFunLike.congr_fun hs aI)
  have hau_zero : a • aI = 0 := Subtype.ext ha2
  have hau : a * u = 0 := by
    change a • s aI = 0
    rw [← s.map_smul, hau_zero, map_zero]
  rw [← hua, mul_comm, hau]

end ProjectiveIdealsAndHereditary

section ConcreteWitnesses

/-- The finite commutative ring `ZMod 6` (`ℤ/6ℤ ≅ ℤ/2ℤ × ℤ/3ℤ`) is von Neumann regular. -/
theorem Ring.isVonNeumannRegular_zmod_six : Ring.IsVonNeumannRegular (ZMod 6) := by
  rw [Ring.isVonNeumannRegular_iff]
  decide

/-- The finite commutative ring `ZMod 4` is not a left GV-ring. -/
theorem Ring.not_isLeftGVRing_zmod_four : ¬ Ring.IsLeftGVRing (ZMod 4) :=
  mt Ring.isVonNeumannRegular_iff_isLeftGVRing.mpr Ring.not_isVonNeumannRegular_zmod_four

/-- The principal ideal `(2)` in `ZMod 4` is maximal. -/
theorem Ideal.isMaximal_span_two_zmod_four :
    (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J x hle hx2 hxJ ↦ ?_⟩
  · intro h1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
    exact (by decide : ∀ r : ZMod 4, (2 : ZMod 4) * r ≠ 1) c hc.symm
  · have hcases : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases hcases x with rfl | rfl | rfl | rfl
    · exact absurd (Submodule.zero_mem _) hx2
    · exact hxJ
    · exact absurd (Ideal.mem_span_singleton_self (2 : ZMod 4)) hx2
    · have h33 : (3 : ZMod 4) * 3 = 1 := by decide
      exact h33 ▸ J.mul_mem_left 3 hxJ

/-- The residue module `(ZMod 4) ⧸ Ideal.span {2}` is a simple `(ZMod 4)`-module. -/
theorem Module.isSimpleModule_quotient_span_two_zmod_four :
    IsSimpleModule (ZMod 4) ((ZMod 4) ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) :=
  isSimpleModule_iff_quot_maximal.mpr
    ⟨Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)), Ideal.isMaximal_span_two_zmod_four,
      ⟨LinearEquiv.refl (ZMod 4) _⟩⟩

/-- The residue module `(ZMod 4) ⧸ Ideal.span {2}` has full singular submodule over `ZMod 4`. -/
theorem Module.singularSubmodule_quotient_span_two_zmod_four_eq_top :
    Module.singularSubmodule (ZMod 4)
      ((ZMod 4) ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) = ⊤ := by
  rw [← Ideal.isEssential_iff_singularSubmodule_quotient_eq_top,
    TauCeti.isEssential_iff_forall_exists_smul]
  intro x hx
  by_cases hx2 : (2 : ZMod 4) * x = 0
  · have hx_eq_2 : x = 2 := by
      revert x hx hx2
      decide
    subst hx_eq_2
    exact ⟨1, by simp, by decide⟩
  · exact ⟨2, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩, by rwa [smul_eq_mul]⟩

/-- The simple singular residue module `(ZMod 4) ⧸ Ideal.span {2}` is not injective over
`ZMod 4`. -/
theorem Module.not_injective_quotient_span_two_zmod_four :
    ¬ Module.Injective (ZMod 4) ((ZMod 4) ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) := by
  intro hinj
  apply Ring.not_isVonNeumannRegular_zmod_four
  rw [Ring.isVonNeumannRegular_iff_forall_quotient_isMaximal_injective]
  intro m hm
  have hm_eq : m = Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) := by
    refine (Ideal.isMaximal_span_two_zmod_four.eq_of_le hm.ne_top ?_).symm
    rw [Ideal.span_singleton_le_iff_mem]
    by_contra h2
    obtain ⟨r, m₀, hm₀, hrm⟩ := hm.exists_inv h2
    have h2m : (2 : ZMod 4) * m₀ ∈ m := m.mul_mem_left 2 hm₀
    have h2_eq : (2 : ZMod 4) * m₀ = 2 := by
      have hmul : (2 : ZMod 4) * (r * 2 + m₀) = (2 : ZMod 4) * 1 := congrArg (2 * ·) hrm
      have h4 : ∀ z : ZMod 4, (2 : ZMod 4) * (z * 2) = 0 := by decide
      rw [mul_add, h4 r, zero_add, mul_one] at hmul
      exact hmul
    exact h2 (h2_eq ▸ h2m)
  rwa [hm_eq]

end ConcreteWitnesses
