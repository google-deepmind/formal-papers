module

public import PaperLib.RingTheory.Support.Torsion

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Gabriel's and Takahashi's Subcategory Classification Theorems

Over a commutative Noetherian ring $R$, this module proves Gabriel's (1962) and Takahashi's (2008)
classification theorems for full subcategories of `FGModuleCat.{v} R` on top of
`PaperLib.RingTheory.Support.Torsion`:
- **Torsion-free embedding**: over any integral domain $D$, every finitely generated torsion-free
  $D$-module embeds into `Fin r → D` (`Module.exists_injective_linearMap_fin_of_isTorsionFree`).
- **Gabriel's Theorem**: `supportPreimage_support_eq` recovers $\mathcal{X}$ from
  $\mathrm{Supp}\,\mathcal{X}$ for Serre classes without `[Small.{v} R]`; under `[Small.{v} R]`,
  `gabrielSerreOrderIso` gives `SerreClass R ≃o {W // StableUnderSpecialization W}`.
- **Takahashi's Theorem**: `associatedPrimesPreimage_associatedPrimeSpectrum_eq` recovers
  $\mathcal{X}$ from $\mathrm{Ass}\,\mathcal{X}$ for zero-containing, subobject- and
  extension-closed classes without `[Small.{v} R]`; under `[Small.{v} R]`, `takahashiOrderIso`
  gives `SubExtClosedClass R ≃o Set (PrimeSpectrum R)`.
- **Commutativity square & witnesses**: proves commutativity of the Gabriel–Takahashi square,
  characterizes when `associatedPrimesPreimage W` is Serre (`StableUnderSpecialization W`), and
  separates `Ass⁻¹ {⊥}` from `Supp⁻¹ V((2))` over $\mathbb{Z}$.

## Main declarations

`Module.exists_injective_linearMap_fin_of_isTorsionFree`, `Module.finite_associatedPrimeSpectrum`,
`FGModuleCat.SubExtClosedClass`, `FGModuleCat.SerreClass`,
`FGModuleCat.serreClassToSubExtClosedClass`, `FGModuleCat.support_mono`,
`FGModuleCat.supportPreimage_mono`, `FGModuleCat.associatedPrimeSpectrum_mono`,
`FGModuleCat.associatedPrimesPreimage_mono`,
`FGModuleCat.quotientPrimeObj_mem_of_mem_associatedPrimeSpectrum`,
`FGModuleCat.quotientPrimeObj_mem_of_mem_support`, `FGModuleCat.supportPreimage_support_eq`,
`FGModuleCat.gabrielSerreOrderIso`,
`FGModuleCat.associatedPrimesPreimage_associatedPrimeSpectrum_eq`, `FGModuleCat.takahashiOrderIso`,
`FGModuleCat.support_eq_associatedPrimeSpectrum_of_isSerreClass`,
`FGModuleCat.supportPreimage_eq_associatedPrimesPreimage`,
`FGModuleCat.takahashiOrderIso_inclusion_eq_gabrielSerreOrderIso`,
`FGModuleCat.gabrielSerreOrderIso_symm_eq_takahashiOrderIso_symm`,
`FGModuleCat.isClosedUnderQuotients_associatedPrimesPreimage_iff`,
`FGModuleCat.isSerreClass_associatedPrimesPreimage_iff`.
-/

public section

universe u v

/-! ### Embedding finitely generated torsion-free modules and finiteness of associated primes -/

namespace Module

/-- Every finitely generated torsion-free module over an integral domain embeds into a finite-rank
free module `Fin r → D`. -/
theorem exists_injective_linearMap_fin_of_isTorsionFree {D M : Type*} [CommRing D] [IsDomain D]
    [AddCommGroup M] [Module D M] [Module.Finite D M] [Module.IsTorsionFree D M] :
    ∃ (r : ℕ) (f : M →ₗ[D] (Fin r → D)), Function.Injective f := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := D) (M := M)
  let I : Finset (Finset M) := S.powerset.filter fun T ↦ LinearIndependent D (fun x : T ↦ (x : M))
  have hempty : (∅ : Finset M) ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), linearIndependent_empty_type⟩
  obtain ⟨T, hTI, hTmax⟩ := Finset.exists_max_image I Finset.card ⟨∅, hempty⟩
  obtain ⟨hTS, hTli⟩ := Finset.mem_filter.mp hTI
  have hgen : ∀ s ∈ S, ∃ d : D, d ≠ 0 ∧ d • s ∈ Submodule.span D (T : Set M) := fun s hs ↦ by
    by_cases hsT : s ∈ T
    · exact ⟨1, one_ne_zero, by simpa using Submodule.subset_span hsT⟩
    · have hnot : ¬ LinearIndependent D (fun x : ↥(insert s T) ↦ (x : M)) := fun hli ↦ by
        have hle := hTmax (insert s T) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hs (Finset.mem_powerset.mp hTS)), hli⟩)
        rw [Finset.card_insert_of_notMem hsT] at hle; exact Nat.not_succ_le_self T.card hle
      obtain ⟨g, hsum, ⟨x₀, hx₀⟩, hg0⟩ := Fintype.not_linearIndependent_iff.mp hnot
      let c : M → D := fun m ↦ if hm : m ∈ insert s T then g ⟨m, hm⟩ else 0
      have hc : ∀ (m : M) (hm : m ∈ insert s T), c m = g ⟨m, hm⟩ := fun _ hm ↦
        dite_eq_left_of_eq_true (eq_true hm)
      have hsum' : ∑ m ∈ insert s T, c m • m = 0 := by
        rw [← hsum, ← Finset.sum_attach (insert s T)]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hc y.val y.property]
      rw [Finset.sum_insert hsT] at hsum'
      have hcs : c s ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul, zero_add] at hsum'
        have hzero : ∀ y : T, c y = 0 := Fintype.linearIndependent_iff.mp hTli (fun y : T ↦ c y) <|
          by rw [← hsum', ← Finset.sum_attach T]; rfl
        rcases Finset.mem_insert.mp hx₀ with rfl | hxT
        · exact hg0 (by rwa [← hc x₀ hx₀])
        · exact hg0 (by rw [← hc x₀ hx₀]; exact hzero ⟨x₀, hxT⟩)
      exact ⟨c s, hcs, (eq_neg_of_add_eq_zero_left hsum') ▸ Submodule.neg_mem _
        (Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.subset_span hm))⟩
  choose d hd0 hdspan using fun s : S ↦ hgen s.val s.property
  let a : D := ∏ s : S, d s
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hd0 s
  have ha_mem : ∀ m : M, a • m ∈ Submodule.span D (T : Set M) := fun m ↦ by
    induction (hS.symm ▸ Submodule.mem_top : m ∈ Submodule.span D (S : Set M)) using
      Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (⟨x, hx⟩ : S))
      change (∏ s : S, d s) • x ∈ _; rw [hk, mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ (hdspan ⟨x, hx⟩)
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  let lsmul : M →ₗ[D] Submodule.span D (T : Set M) :=
    (LinearMap.lsmul D M a).codRestrict (Submodule.span D (T : Set M)) ha_mem
  have hlsmul_inj : Function.Injective lsmul := fun _ _ hxy ↦ sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val hxy)).resolve_left
      ha0)
  have hrange : Set.range (fun x : T ↦ (x : M)) = (T : Set M) := by ext x; simp
  let b : Module.Basis T D (Submodule.span D (T : Set M)) :=
    (Module.Basis.span hTli).map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span D) hrange))
  let e : Submodule.span D (T : Set M) ≃ₗ[D] (Fin T.card → D) := b.equivFun.trans
    (LinearEquiv.funCongrLeft D D (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm)
  exact ⟨T.card, e.toLinearMap.comp lsmul, e.injective.comp hlsmul_inj⟩

/-- Over a commutative Noetherian ring, every finitely generated module has finitely many
associated primes in `PrimeSpectrum R`. -/
theorem finite_associatedPrimeSpectrum (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (associatedPrimeSpectrum R M).Finite :=
  (associatedPrimes.finite R M).preimage fun _ _ _ _ h ↦ PrimeSpectrum.ext h

end Module

/-! ### Subcategory posets and monotonicity helpers -/

namespace FGModuleCat

open CategoryTheory CategoryTheory.Limits

section PosetDefs
/-- The poset of full subcategories of `FGModuleCat.{v} R` containing zero and closed under
subobjects and extensions (Takahashi classes). -/
abbrev SubExtClosedClass (R : Type u) [Ring R] :=
  {X : ObjectProperty (FGModuleCat.{v} R) //
    X.ContainsZero ∧ X.IsClosedUnderSubobjects ∧ X.IsClosedUnderExtensions}

/-- The poset of Serre subcategories of `FGModuleCat.{v} R`. -/
abbrev SerreClass (R : Type u) [Ring R] [IsNoetherianRing R] :=
  {X : ObjectProperty (FGModuleCat.{v} R) // X.IsSerreClass}

/-- Canonical order embedding of `SerreClass R` into `SubExtClosedClass R`. -/
@[expose] def serreClassToSubExtClosedClass (R : Type u) [Ring R] [IsNoetherianRing R] :
    SerreClass.{u, v} R ↪o SubExtClosedClass.{u, v} R where
  toFun X :=
    ⟨X.val, X.property.toContainsZero, X.property.toIsClosedUnderSubobjects,
      X.property.toIsClosedUnderExtensions⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : SubExtClosedClass.{u, v} R → _) h)
  map_rel_iff' := Iff.rfl

theorem serreClassToSubExtClosedClass_def (R : Type u) [Ring R] [IsNoetherianRing R]
    (X : SerreClass.{u, v} R) :
    serreClassToSubExtClosedClass.{u, v} R X =
      ⟨X.val, X.property.toContainsZero, X.property.toIsClosedUnderSubobjects,
        X.property.toIsClosedUnderExtensions⟩ := rfl

@[simp, grind =] theorem serreClassToSubExtClosedClass_apply_val {R : Type u} [Ring R]
    [IsNoetherianRing R] (X : SerreClass.{u, v} R) :
    (serreClassToSubExtClosedClass.{u, v} R X).val = X.val := rfl
end PosetDefs

section PrivateHelpers
variable {R : Type u} [Ring R]

private lemma mono_of_injective_fg {M N : FGModuleCat.{v} R} (f : M ⟶ N)
    (hf : Function.Injective f.hom.hom) : Mono f :=
  have : Mono ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f) :=
    (ModuleCat.mono_iff_injective _).mpr hf
  (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mono_of_mono_map inferInstance

private lemma epi_of_surjective_fg {M N : FGModuleCat.{v} R} (f : M ⟶ N)
    (hf : Function.Surjective f.hom.hom) : Epi f :=
  have : Epi ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f) :=
    (ModuleCat.epi_iff_surjective _).mpr hf
  (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).epi_of_epi_map inferInstance

private lemma shortExact_of_exact_fg [IsNoetherianRing R] {M N P : FGModuleCat.{v} R}
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    (ShortComplex.mk (FGModuleCat.ofHom f) (FGModuleCat.ofHom g) (by
      ext x; exact (hfg (f x)).mpr ⟨x, rfl⟩)).ShortExact := by
  have : Mono (FGModuleCat.ofHom (R := R) f) := mono_of_injective_fg _ hf
  have : Epi (FGModuleCat.ofHom (R := R) g) := epi_of_surjective_fg _ hg
  exact ShortComplex.ShortExact.mk
    ((ShortComplex.exact_map_iff_of_faithful _ (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).mp
      <| by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; ext y; exact (hfg y).symm)

private lemma prop_of_subsingleton {X : ObjectProperty (FGModuleCat.{v} R)}
    [X.ContainsZero] [X.IsClosedUnderIsomorphisms] (M : FGModuleCat.{v} R) [Subsingleton M] :
    X M := X.prop_of_isZero (FGModuleCat.isZero_iff_subsingleton.mpr inferInstance)

private lemma prop_of_linearEquiv {X : ObjectProperty (FGModuleCat.{v} R)}
    [X.IsClosedUnderIsomorphisms] {M N : FGModuleCat.{v} R} (e : M ≃ₗ[R] N) (hM : X M) :
    X N := X.prop_of_iso (isoOfLinearEquiv e) hM

private lemma prop_pi_fin [IsNoetherianRing R] {X : ObjectProperty (FGModuleCat.{v} R)}
    [X.ContainsZero] [X.IsClosedUnderSubobjects] [X.IsClosedUnderExtensions]
    {Q : FGModuleCat.{v} R} (hQ : X Q) :
    ∀ r : ℕ, X (FGModuleCat.of R (Fin r → Q))
  | 0 => prop_of_subsingleton (FGModuleCat.of R (Fin 0 → Q))
  | r + 1 => by
    let f : Q →ₗ[R] (Fin (r + 1) → Q) :=
      { toFun := fun q ↦ Fin.cons q 0
        map_add' := fun _ _ ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
        map_smul' := fun _ _ ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i }
    let g : (Fin (r + 1) → Q) →ₗ[R] (Fin r → Q) :=
      { toFun := Fin.tail, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfg : Function.Exact f g := fun v ↦
      ⟨fun hv ↦ ⟨v 0, by ext i; refine Fin.cases (by simp [f]) (fun j ↦ ?_) i
                         change (0 : Q) = v j.succ; exact (congrFun hv j).symm⟩,
       fun ⟨q, hq⟩ ↦ by subst hq; ext j; rfl⟩
    exact X.prop_X₂_of_shortExact (shortExact_of_exact_fg (M := Q)
      (N := FGModuleCat.of R (Fin (r + 1) → Q)) (P := FGModuleCat.of R (Fin r → Q)) f g
      (fun _ _ hxy ↦ by simpa [f] using congrFun hxy 0) (fun w ↦ ⟨Fin.cons 0 w, by ext i; rfl⟩)
      hfg) hQ (prop_pi_fin hQ r)
end PrivateHelpers

section CommRingMonotonicity
variable {R : Type u} [CommRing R]

/-- `FGModuleCat.support` is monotone with respect to subcategory inclusion. -/
theorem support_mono {X Y : ObjectProperty (FGModuleCat.{v} R)} (h : X ≤ Y) :
    support X ⊆ support Y := fun _ hp ↦
  let ⟨M, hXM, hpM⟩ := mem_support_iff.mp hp; mem_support_iff.mpr ⟨M, h M hXM, hpM⟩

/-- `FGModuleCat.supportPreimage` is monotone with respect to subset inclusion. -/
theorem supportPreimage_mono {W₁ W₂ : Set (PrimeSpectrum R)} (h : W₁ ⊆ W₂) :
    supportPreimage.{u, v} W₁ ≤ supportPreimage.{u, v} W₂ := fun _ hM ↦ hM.trans h

/-- `FGModuleCat.associatedPrimeSpectrum` is monotone with respect to subcategory inclusion. -/
theorem associatedPrimeSpectrum_mono {X Y : ObjectProperty (FGModuleCat.{v} R)} (h : X ≤ Y) :
    associatedPrimeSpectrum X ⊆ associatedPrimeSpectrum Y := fun _ hp ↦
  let ⟨M, hXM, hpM⟩ := mem_associatedPrimeSpectrum_iff.mp hp
  mem_associatedPrimeSpectrum_iff.mpr ⟨M, h M hXM, hpM⟩

/-- `FGModuleCat.associatedPrimesPreimage` is monotone with respect to subset inclusion. -/
theorem associatedPrimesPreimage_mono {W₁ W₂ : Set (PrimeSpectrum R)} (h : W₁ ⊆ W₂) :
    associatedPrimesPreimage.{u, v} W₁ ≤ associatedPrimesPreimage.{u, v} W₂ :=
  fun _ hM ↦ hM.trans h
end CommRingMonotonicity

section NoetherianCyclic
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private lemma exists_cyclic_quotient_equiv_prime {X : ObjectProperty (FGModuleCat.{v} R)}
    [X.IsClosedUnderSubobjects] {p : PrimeSpectrum R} (hp : p ∈ associatedPrimeSpectrum X) :
    ∃ Q : FGModuleCat.{v} R, X Q ∧ Nonempty (Q ≃ₗ[R] R ⧸ p.asIdeal) := by
  obtain ⟨Y, hXY, hpY⟩ := mem_associatedPrimeSpectrum_iff.mp hp
  obtain ⟨_, y, hy⟩ := isAssociatedPrime_iff.mp hpY
  have : Module.Finite R (Submodule.span R {y}) := Module.Finite.span_singleton R y
  let Q : FGModuleCat.{v} R := FGModuleCat.of R (Submodule.span R {y})
  let sub : Q ⟶ Y := FGModuleCat.ofHom (Submodule.span R {y}).subtype
  have : Mono sub := mono_of_injective_fg sub (Submodule.span R {y}).injective_subtype
  let φ : R →ₗ[R] Y := LinearMap.toSpanSingleton R Y y
  have hker : LinearMap.ker φ = p.asIdeal := by
    ext r; rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hy,
      Submodule.mem_colon_singleton, Submodule.mem_bot]
  exact ⟨Q, X.prop_of_mono sub hXY, ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton (R := R) y)))).symm⟩⟩

/-- Over a commutative Noetherian ring, if `X` is closed under subobjects and `p ∈ Ass(X)`, then
`R / p` (shrunk into `FGModuleCat.{v} R`) belongs to `X`. -/
theorem quotientPrimeObj_mem_of_mem_associatedPrimeSpectrum [Small.{v} R]
    {X : ObjectProperty (FGModuleCat.{v} R)} [X.IsClosedUnderSubobjects] {p : PrimeSpectrum R}
    (hp : p ∈ associatedPrimeSpectrum X) : X (quotientPrimeObj.{u, v} p) := by
  obtain ⟨Q, hXQ, ⟨e⟩⟩ := exists_cyclic_quotient_equiv_prime hp
  exact prop_of_linearEquiv (e.trans (quotientPrimeObjLinearEquiv.{u, v} p).symm) hXQ
end NoetherianCyclic

/-! ### Gabriel's Theorem for Serre subcategories -/

section Gabriel
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private lemma exists_quotient_prime_of_mem_support {X : ObjectProperty (FGModuleCat.{v} R)}
    [X.IsSerreClass] {p : PrimeSpectrum R} (hp : p ∈ support X) :
    ∃ N : FGModuleCat.{v} R, X N ∧ Nonempty (N ≃ₗ[R] R ⧸ p.asIdeal) := by
  obtain ⟨Y, hXY, hpY⟩ := mem_support_iff.mp hp
  obtain ⟨q, hqY, hqp⟩ := Module.mem_support_iff_exists_associatedPrimes_le.mp hpY
  let qSpec : PrimeSpectrum R := ⟨q, hqY.isPrime⟩
  obtain ⟨Q, hXQ, ⟨eQ⟩⟩ := exists_cyclic_quotient_equiv_prime
    (mem_associatedPrimeSpectrum_iff (p := qSpec) |>.mpr ⟨Y, hXY, hqY⟩)
  let ψ : Q →ₗ[R] (R ⧸ p.asIdeal) :=
    (Submodule.factor (show qSpec.asIdeal ≤ p.asIdeal from hqp)).comp eQ.toLinearMap
  let N : FGModuleCat.{v} R := FGModuleCat.of R (Q ⧸ LinearMap.ker ψ)
  let mkq : Q ⟶ N := FGModuleCat.ofHom (LinearMap.ker ψ).mkQ
  have : Epi mkq := epi_of_surjective_fg mkq (LinearMap.ker ψ).mkQ_surjective
  exact ⟨N, X.prop_of_epi mkq hXQ,
    ⟨ψ.quotKerEquivOfSurjective ((Submodule.factor_surjective hqp).comp eQ.surjective)⟩⟩

private lemma mem_of_equiv_quotient_prime_of_mem_support {X : ObjectProperty (FGModuleCat.{v} R)}
    [X.IsSerreClass] {N : FGModuleCat.{v} R} {p : PrimeSpectrum R}
    (e : N ≃ₗ[R] R ⧸ p.asIdeal) (hp : p ∈ support X) : X N :=
  let ⟨_, hXM, ⟨eM⟩⟩ := exists_quotient_prime_of_mem_support hp
  prop_of_linearEquiv (eM.trans e.symm) hXM

/-- Over a commutative Noetherian ring, if `X` is a Serre subcategory and `p ∈ Supp(X)`, then
`R / p` (shrunk into `FGModuleCat.{v} R`) belongs to `X`. -/
theorem quotientPrimeObj_mem_of_mem_support [Small.{v} R]
    {X : ObjectProperty (FGModuleCat.{v} R)} [X.IsSerreClass] {p : PrimeSpectrum R}
    (hp : p ∈ support X) : X (quotientPrimeObj.{u, v} p) :=
  mem_of_equiv_quotient_prime_of_mem_support (quotientPrimeObjLinearEquiv.{u, v} p) hp

/-- **Gabriel's recovery theorem**: for every Serre subcategory `X` of `FGModuleCat.{v} R` over a
commutative Noetherian ring, `Supp⁻¹(Supp X) = X`. -/
theorem supportPreimage_support_eq (X : ObjectProperty (FGModuleCat.{v} R)) [X.IsSerreClass] :
    supportPreimage.{u, v} (support X) = X := by
  refine le_antisymm ?_ ((support_subset_iff X (support X)).mp subset_rfl)
  intro M hM
  suffices ∀ (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N],
      Module.support R N ⊆ support X → X (FGModuleCat.of R N) from this M hM
  intro N _ _ hfin
  induction hfin using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N => intro _; exact prop_of_subsingleton (FGModuleCat.of R N)
  | quotient N p e =>
    intro hsupp
    have hpN : p ∈ Module.support R N := by
      rw [e.support_eq, Module.support_quotient_ideal, PrimeSpectrum.mem_zeroLocus]
    exact mem_of_equiv_quotient_prime_of_mem_support (N := FGModuleCat.of R N) e (hsupp hpN)
  | exact N₁ N₂ N₃ f g hf hg hfg ih₁ ih₃ =>
    intro hsupp
    exact X.prop_X₂_of_shortExact (shortExact_of_exact_fg (M := FGModuleCat.of R N₁)
      (N := FGModuleCat.of R N₂) (P := FGModuleCat.of R N₃) f g hf hg hfg)
      (ih₁ ((Module.support_subset_of_injective f hf).trans hsupp))
      (ih₃ ((Module.support_subset_of_surjective g hg).trans hsupp))

variable (R) in
/-- **Gabriel's Theorem (1962)**: over a commutative Noetherian ring `R` with `[Small.{v} R]`,
`support` and `supportPreimage` yield an order isomorphism between Serre subcategories of
`FGModuleCat.{v} R` and specialization-stable subsets of `PrimeSpectrum R`. -/
@[expose] noncomputable def gabrielSerreOrderIso [Small.{v} R] :
    SerreClass.{u, v} R ≃o {W : Set (PrimeSpectrum R) // StableUnderSpecialization W} where
  toFun X := ⟨support X.val, stableUnderSpecialization_support X.val⟩
  invFun W := ⟨supportPreimage.{u, v} W.val, inferInstance⟩
  left_inv X := Subtype.ext (have := X.property; supportPreimage_support_eq X.val)
  right_inv W := Subtype.ext (support_supportPreimage W.property)
  map_rel_iff' {X Y} :=
    ⟨fun h ↦ have := Y.property; ((support_subset_iff X.val (support Y.val)).mp h).trans
      (supportPreimage_support_eq Y.val).le, fun h ↦ support_mono h⟩

@[simp, grind =] theorem gabrielSerreOrderIso_apply_val [Small.{v} R] (X : SerreClass.{u, v} R) :
    (gabrielSerreOrderIso.{u, v} R X).val = support X.val := rfl

@[simp, grind =] theorem gabrielSerreOrderIso_symm_apply_val [Small.{v} R]
    (W : {W : Set (PrimeSpectrum R) // StableUnderSpecialization W}) :
    ((gabrielSerreOrderIso.{u, v} R).symm W).val = supportPreimage.{u, v} W.val := rfl
end Gabriel

/-! ### Takahashi's Theorem for subcategories closed under subobjects and extensions -/

section Takahashi
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private lemma exists_pow_le_annihilator_of_associatedPrimeSpectrum_subset_singleton
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] {p : PrimeSpectrum R}
    (hAss : Module.associatedPrimeSpectrum R M ⊆ {p}) :
    ∃ n : ℕ, p.asIdeal ^ n ≤ Module.annihilator R M := by
  have hrad : p.asIdeal ≤ (Module.annihilator R M).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]; rintro q ⟨hqAnn, hqPrime⟩
    have hqSupp : (⟨q, hqPrime⟩ : PrimeSpectrum R) ∈ Module.support R M := by
      rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]; exact hqAnn
    rw [Module.support_eq_specializationClosure_associatedPrimes,
      PrimeSpectrum.mem_specializationClosure_iff] at hqSupp
    obtain ⟨r, hr, hrq⟩ := hqSupp; exact (Set.mem_singleton_iff.mp (hAss hr)) ▸ hrq
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian p.asIdeal)

private lemma mem_prime_of_zero_divisor_singleton {M : Type v} [AddCommGroup M] [Module R M]
    {p : PrimeSpectrum R} (hAss : Module.associatedPrimeSpectrum R M ⊆ {p})
    {a : R} {m : M} (hm : m ≠ 0) (ham : a • m = 0) : a ∈ p.asIdeal := by
  have hzd : a ∈ ⋃ q ∈ associatedPrimes R M, (q : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]; exact ⟨m, hm, ham⟩
  simp only [Set.mem_iUnion, exists_prop] at hzd
  obtain ⟨q, hqM, haq⟩ := hzd
  exact congrArg PrimeSpectrum.asIdeal
    (Set.mem_singleton_iff.mp (hAss (a := ⟨q, hqM.isPrime⟩) hqM)) ▸ haq

private lemma mem_of_associatedPrimeSpectrum_subset_singleton_of_pow_le
    {X : ObjectProperty (FGModuleCat.{v} R)} [X.ContainsZero] [X.IsClosedUnderSubobjects]
    [X.IsClosedUnderExtensions] {p : PrimeSpectrum R} {Q : FGModuleCat.{v} R} (hXQ : X Q)
    (eQ : Q ≃ₗ[R] R ⧸ p.asIdeal) :
    ∀ (n : ℕ) (M : FGModuleCat.{v} R),
      Module.associatedPrimeSpectrum R M ⊆ {p} → p.asIdeal ^ n ≤ Module.annihilator R M → X M
  | 0, M, _, hpow => by
    have h1 : (1 : R) ∈ Module.annihilator R M :=
      hpow (by rw [pow_zero, Ideal.one_eq_top]; trivial)
    have : Subsingleton M := subsingleton_iff.mpr fun x y ↦
      (by simpa using Module.mem_annihilator.mp h1 x : x = 0).trans
        (by simpa using Module.mem_annihilator.mp h1 y : y = 0).symm
    exact prop_of_subsingleton M
  | n + 1, M, hAss, hpow => by
    let K : Submodule R M :=
      { carrier := {m : M | ∀ a ∈ p.asIdeal, a • m = 0}
        add_mem' := fun hx hy a ha ↦ by rw [smul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun _ _ ↦ smul_zero _
        smul_mem' := fun _ _ hx a ha ↦ by rw [smul_comm, hx a ha, smul_zero] }
    have : Module.Finite R K := Module.finite_def.mpr (IsNoetherian.noetherian _)
    let Kobj : FGModuleCat.{v} R := FGModuleCat.of R K
    let Qobj : FGModuleCat.{v} R := FGModuleCat.of R (M ⧸ K)
    have hXK : X Kobj := by
      have htor : Module.IsTorsionBySet R K p.asIdeal := fun k a ↦
        Subtype.ext (k.property a.val a.property)
      let _ : Module (R ⧸ p.asIdeal) K := htor.module
      have : IsScalarTower R (R ⧸ p.asIdeal) K := htor.isScalarTower
      have : Module.Finite (R ⧸ p.asIdeal) K :=
        Module.Finite.of_restrictScalars_finite R (R ⧸ p.asIdeal) K
      have : NoZeroSMulDivisors (R ⧸ p.asIdeal) K := ⟨fun {d k} hdk ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
        by_contra h; push Not at h
        exact h.1 (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_prime_of_zero_divisor_singleton hAss
          (fun hk0 ↦ h.2 (Subtype.ext hk0)) (congrArg Subtype.val hdk)))⟩
      have : Module.IsTorsionFree (R ⧸ p.asIdeal) K := inferInstance
      obtain ⟨r, f, hf⟩ :=
        Module.exists_injective_linearMap_fin_of_isTorsionFree (D := R ⧸ p.asIdeal) (M := K)
      let ePi : (Fin r → R ⧸ p.asIdeal) ≃ₗ[R] (Fin r → Q) :=
        LinearEquiv.piCongrRight fun _ ↦ eQ.symm
      let embHom : Kobj ⟶ FGModuleCat.of R (Fin r → Q) :=
        FGModuleCat.ofHom (ePi.toLinearMap.comp (f.restrictScalars R))
      have : Mono embHom := mono_of_injective_fg embHom (ePi.injective.comp hf)
      exact X.prop_of_mono embHom (prop_pi_fin hXQ r)
    have hQpow : p.asIdeal ^ n ≤ Module.annihilator R (M ⧸ K) := fun r hr ↦
      Module.mem_annihilator.mpr fun z ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K z
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        intro a ha; rw [← mul_smul]
        exact Module.mem_annihilator.mp
          (hpow (by rw [pow_succ']; exact Ideal.mul_mem_mul ha hr)) m
    have hQAss : Module.associatedPrimeSpectrum R (M ⧸ K) ⊆ {p} := fun q hq ↦ by
      rw [Set.mem_singleton_iff]
      refine PrimeSpectrum.ext (le_antisymm (fun a ha ↦ ?_) (fun x hx ↦ ?_))
      · obtain ⟨_, z, hz⟩ := isAssociatedPrime_iff.mp hq
        have hz0 : z ≠ 0 := fun h0 ↦ q.isPrime.ne_top (by simp [hz, h0])
        have haz : a • z = 0 := by
          have ha' : a ∈ (⊥ : Submodule R (M ⧸ K)).colon {z} := hz ▸ ha
          rwa [Submodule.mem_colon_singleton, Submodule.mem_bot] at ha'
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K z
        have hmK : m ∉ K := fun hm ↦ hz0 ((Submodule.Quotient.mk_eq_zero K).mpr hm)
        have hamK : a • m ∈ K := by
          rwa [← Submodule.Quotient.mk_eq_zero K, Submodule.Quotient.mk_smul]
        obtain ⟨x, hx, hxm⟩ : ∃ x ∈ p.asIdeal, x • m ≠ 0 := by
          by_contra hall; push Not at hall; exact hmK hall
        exact mem_prime_of_zero_divisor_singleton hAss hxm (by rw [smul_comm]; exact hamK x hx)
      · obtain ⟨_, z, hz⟩ := isAssociatedPrime_iff.mp hq
        exact q.isPrime.mem_of_pow_mem n (by
          rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot]
          exact Module.mem_annihilator.mp (hQpow (Ideal.pow_mem_pow hx n)) z)
    have hEx : Function.Exact K.subtype K.mkQ := fun x ↦ (Submodule.Quotient.mk_eq_zero K).trans
      ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
    exact X.prop_X₂_of_shortExact (shortExact_of_exact_fg (M := Kobj) (N := M) (P := Qobj)
      K.subtype K.mkQ K.injective_subtype K.mkQ_surjective hEx) hXK
      (mem_of_associatedPrimeSpectrum_subset_singleton_of_pow_le hXQ eQ n Qobj hQAss hQpow)

/-- **Takahashi's recovery theorem**: for every subcategory `X` of `FGModuleCat.{v} R` over a
commutative Noetherian ring containing zero and closed under subobjects and extensions,
`Ass⁻¹(Ass X) = X`. -/
theorem associatedPrimesPreimage_associatedPrimeSpectrum_eq
    (X : ObjectProperty (FGModuleCat.{v} R)) [X.ContainsZero] [X.IsClosedUnderSubobjects]
    [X.IsClosedUnderExtensions] :
    associatedPrimesPreimage.{u, v} (associatedPrimeSpectrum X) = X := by
  refine le_antisymm ?_ ((associatedPrimeSpectrum_subset_iff X _).mp subset_rfl)
  suffices ∀ (k : ℕ) (M : FGModuleCat.{v} R),
      (Module.finite_associatedPrimeSpectrum R M).toFinset.card ≤ k →
      Module.associatedPrimeSpectrum R M ⊆ associatedPrimeSpectrum X → X M from
    fun M hM ↦ this _ M le_rfl hM
  intro k; induction k with
  | zero =>
    intro M hcard _
    have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have : Subsingleton M := (Module.associatedPrimeSpectrum_eq_empty_iff R M).mp (by
      ext p; simp [← Set.Finite.mem_toFinset (Module.finite_associatedPrimeSpectrum R M), h0])
    exact prop_of_subsingleton M
  | succ k ih =>
    intro M hcard hM
    by_cases hne : (Module.associatedPrimeSpectrum R M).Nonempty
    · obtain ⟨p, hpM, hpmax⟩ := (Module.finite_associatedPrimeSpectrum R M).exists_maximal hne
      let W : Set (PrimeSpectrum R) := PrimeSpectrum.zeroLocus (p.asIdeal : Set R)
      have hW : StableUnderSpecialization W :=
        (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization
      have hInter : Module.associatedPrimeSpectrum R M ∩ W = {p} := by
        ext q; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, W, PrimeSpectrum.mem_zeroLocus,
          SetLike.coe_subset_coe]
        exact ⟨fun ⟨hqM, hpq⟩ ↦ le_antisymm (hpmax hqM hpq) hpq,
          fun h ↦ by subst h; exact ⟨hpM, le_rfl⟩⟩
      have hTAss : Module.associatedPrimeSpectrum R (supportTorsionObj W M) ⊆ {p} := by
        change Module.associatedPrimeSpectrum R (Module.supportTorsion W M) ⊆ {p}
        rw [Module.associatedPrimeSpectrum_supportTorsion hW, hInter]
      obtain ⟨Q, hXQ, ⟨eQ⟩⟩ := exists_cyclic_quotient_equiv_prime (hM hpM)
      obtain ⟨n, hn⟩ :=
        exists_pow_le_annihilator_of_associatedPrimeSpectrum_subset_singleton hTAss
      have hQAss_eq : Module.associatedPrimeSpectrum R (supportTorsionQuotObj W M) =
          Module.associatedPrimeSpectrum R M \ W :=
        Module.associatedPrimeSpectrum_quotient_supportTorsion hW
      have hlt : (Module.finite_associatedPrimeSpectrum R (supportTorsionQuotObj W M)).toFinset ⊂
          (Module.finite_associatedPrimeSpectrum R M).toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p, (Set.Finite.mem_toFinset _).mpr hpM, fun hpQ ↦ ?_⟩
          have hpQ' := (Set.Finite.mem_toFinset _).mp hpQ
          rw [hQAss_eq] at hpQ'; exact hpQ'.2 (by rw [PrimeSpectrum.mem_zeroLocus])
        · intro q hq; rw [Set.Finite.mem_toFinset] at hq ⊢; rw [hQAss_eq] at hq; exact hq.1
      have hXT : X (supportTorsionObj W M) :=
        mem_of_associatedPrimeSpectrum_subset_singleton_of_pow_le hXQ eQ n _ hTAss hn
      have hXQ' : X (supportTorsionQuotObj W M) := ih (supportTorsionQuotObj W M)
        (Nat.lt_succ_iff.mp ((Finset.card_lt_card hlt).trans_le hcard))
        (by rw [hQAss_eq]; exact Set.sdiff_subset.trans hM)
      exact X.prop_X₂_of_shortExact (shortExact_supportTorsionShortComplex W M) hXT hXQ'
    · have : Subsingleton M := (Module.associatedPrimeSpectrum_eq_empty_iff R M).mp
        (Set.not_nonempty_iff_eq_empty.mp hne)
      exact prop_of_subsingleton M

variable (R) in
/-- **Takahashi's Theorem (2008)**: over a commutative Noetherian ring `R` with `[Small.{v} R]`,
`associatedPrimeSpectrum` and `associatedPrimesPreimage` yield an order isomorphism between
subcategories of `FGModuleCat.{v} R` containing zero and closed under subobjects and extensions,
and arbitrary subsets of `PrimeSpectrum R`. -/
@[expose] noncomputable def takahashiOrderIso [Small.{v} R] :
    SubExtClosedClass.{u, v} R ≃o Set (PrimeSpectrum R) where
  toFun X := associatedPrimeSpectrum X.val
  invFun W := ⟨associatedPrimesPreimage.{u, v} W, inferInstance, inferInstance, inferInstance⟩
  left_inv X := Subtype.ext <| by
    have := X.property.1; have := X.property.2.1; have := X.property.2.2
    exact associatedPrimesPreimage_associatedPrimeSpectrum_eq X.val
  right_inv W := associatedPrimeSpectrum_associatedPrimesPreimage W
  map_rel_iff' {X Y} :=
    ⟨fun h ↦ by
      have := Y.property.1; have := Y.property.2.1; have := Y.property.2.2
      exact ((associatedPrimeSpectrum_subset_iff X.val (associatedPrimeSpectrum Y.val)).mp h).trans
        (associatedPrimesPreimage_associatedPrimeSpectrum_eq Y.val).le,
     fun h ↦ associatedPrimeSpectrum_mono h⟩

@[simp, grind =] theorem takahashiOrderIso_apply [Small.{v} R] (X : SubExtClosedClass.{u, v} R) :
    takahashiOrderIso.{u, v} R X = associatedPrimeSpectrum X.val := rfl

@[simp, grind =] theorem takahashiOrderIso_symm_apply_val [Small.{v} R]
    (W : Set (PrimeSpectrum R)) :
    ((takahashiOrderIso.{u, v} R).symm W).val = associatedPrimesPreimage.{u, v} W := rfl
end Takahashi

/-! ### Commutativity square relating Gabriel's and Takahashi's theorems -/

section Square
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- For every Serre subcategory `X` of `FGModuleCat.{v} R` over a Noetherian ring,
`Supp(X) = Ass(X)`. -/
theorem support_eq_associatedPrimeSpectrum_of_isSerreClass
    (X : ObjectProperty (FGModuleCat.{v} R)) [X.IsSerreClass] :
    support X = associatedPrimeSpectrum X := by
  refine Set.Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨N, hXN, ⟨eN⟩⟩ := exists_quotient_prime_of_mem_support hp
    refine mem_associatedPrimeSpectrum_iff.mpr ⟨N, hXN, ?_⟩
    rw [eN.associatedPrimeSpectrum_eq, Module.associatedPrimeSpectrum_quotient_prime]
    exact Set.mem_singleton p
  · obtain ⟨M, hXM, hpM⟩ := mem_associatedPrimeSpectrum_iff.mp hp
    exact mem_support_iff.mpr ⟨M, hXM, Module.associatedPrimeSpectrum_subset_support hpM⟩

/-- For specialization-stable `W ⊆ Spec(R)` over a Noetherian ring, `Supp⁻¹(W) = Ass⁻¹(W)`. -/
theorem supportPreimage_eq_associatedPrimesPreimage {W : Set (PrimeSpectrum R)}
    (hW : StableUnderSpecialization W) :
    supportPreimage.{u, v} W = associatedPrimesPreimage.{u, v} W := by
  ext M; exact Module.support_subset_iff_associatedPrimeSpectrum_subset hW

/-- Forward commutativity of the Gabriel–Takahashi square. -/
theorem takahashiOrderIso_inclusion_eq_gabrielSerreOrderIso [Small.{v} R]
    (X : SerreClass.{u, v} R) :
    takahashiOrderIso.{u, v} R (serreClassToSubExtClosedClass.{u, v} R X) =
      (gabrielSerreOrderIso.{u, v} R X).val :=
  have := X.property; (support_eq_associatedPrimeSpectrum_of_isSerreClass X.val).symm

/-- Backward commutativity of the Gabriel–Takahashi square. -/
theorem gabrielSerreOrderIso_symm_eq_takahashiOrderIso_symm [Small.{v} R]
    (W : {W : Set (PrimeSpectrum R) // StableUnderSpecialization W}) :
    serreClassToSubExtClosedClass.{u, v} R ((gabrielSerreOrderIso.{u, v} R).symm W) =
      (takahashiOrderIso.{u, v} R).symm W.val :=
  Subtype.ext (supportPreimage_eq_associatedPrimesPreimage W.property)

/-- `associatedPrimesPreimage W` is closed under quotients iff `W` is stable under
specialization. -/
theorem isClosedUnderQuotients_associatedPrimesPreimage_iff [Small.{v} R]
    {W : Set (PrimeSpectrum R)} :
    (associatedPrimesPreimage.{u, v} W).IsClosedUnderQuotients ↔ StableUnderSpecialization W := by
  refine ⟨fun hQ ↦ ?_,
    fun hW ↦ by rw [← supportPreimage_eq_associatedPrimesPreimage hW]; infer_instance⟩
  have : (associatedPrimesPreimage.{u, v} W).IsSerreClass :=
    { toContainsZero := inferInstance, toIsClosedUnderSubobjects := inferInstance
      toIsClosedUnderQuotients := hQ, toIsClosedUnderExtensions := inferInstance }
  rw [← associatedPrimeSpectrum_associatedPrimesPreimage.{u, v} W,
    ← support_eq_associatedPrimeSpectrum_of_isSerreClass]
  exact stableUnderSpecialization_support _

/-- `associatedPrimesPreimage W` is a Serre subcategory iff `W` is stable under specialization. -/
theorem isSerreClass_associatedPrimesPreimage_iff [Small.{v} R] {W : Set (PrimeSpectrum R)} :
    (associatedPrimesPreimage.{u, v} W).IsSerreClass ↔ StableUnderSpecialization W :=
  ⟨fun h ↦ isClosedUnderQuotients_associatedPrimesPreimage_iff.mp h.toIsClosedUnderQuotients,
   fun hW ↦ supportPreimage_eq_associatedPrimesPreimage hW ▸ inferInstance⟩
end Square

/-! ### Non-vacuity witnesses over $\mathbb{Z}$ -/

section Witnesses
private def botPrimeInt : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩

/-- Positive witness: `ℤ` belongs to `Ass⁻¹ {⊥}` (torsion-free f.g. abelian groups). -/
theorem int_mem_associatedPrimesPreimage_bot_singleton :
    associatedPrimesPreimage.{0, 0} ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum ℤ))
      (FGModuleCat.of ℤ ℤ) := fun p hp ↦ by
  have e : ℤ ≃ₗ[ℤ] (ℤ ⧸ botPrimeInt.asIdeal) := (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  have hp' : p ∈ Module.associatedPrimeSpectrum ℤ (ℤ ⧸ botPrimeInt.asIdeal) := by
    rwa [← e.associatedPrimeSpectrum_eq]
  rw [Module.associatedPrimeSpectrum_quotient_prime] at hp'; exact hp'

/-- Negative witness: `ℤ / (2)` does not belong to `Ass⁻¹ {⊥}`. -/
theorem quotient_two_notMem_associatedPrimesPreimage_bot_singleton :
    ¬ associatedPrimesPreimage.{0, 0} ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum ℤ))
        (FGModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) := fun h ↦ by
  have h2 : Int.primeSpecTwo ∈ Module.associatedPrimeSpectrum ℤ (ℤ ⧸ Int.primeSpecTwo.asIdeal) := by
    rw [Module.associatedPrimeSpectrum_quotient_prime]; exact Set.mem_singleton _
  have heq : Int.primeSpecTwo = ⟨⊥, Ideal.isPrime_bot⟩ := Set.mem_singleton_iff.mp (h h2)
  have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    have h2' : (2 : ℤ) ∈ Int.primeSpecTwo.asIdeal := Ideal.subset_span rfl
    rwa [congrArg PrimeSpectrum.asIdeal heq] at h2'
  exact two_ne_zero (Ideal.mem_bot.mp hmem)

/-- Separation witness: `Ass⁻¹ {⊥}` over `ℤ` is closed under subobjects and extensions, but is
not closed under quotients (witnessed by `ℤ ↠ ℤ / (2)`). -/
theorem not_isClosedUnderQuotients_associatedPrimesPreimage_bot_singleton_int :
    ¬ (associatedPrimesPreimage.{0, 0}
        ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum ℤ))).IsClosedUnderQuotients := fun hQ ↦ by
  let f : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    FGModuleCat.ofHom (Ideal.span {(2 : ℤ)}).mkQ
  have : Epi f := epi_of_surjective_fg f (Submodule.mkQ_surjective _)
  exact quotient_two_notMem_associatedPrimesPreimage_bot_singleton
    (hQ.prop_of_epi f int_mem_associatedPrimesPreimage_bot_singleton)

/-- Separation witness: `Ass⁻¹ {⊥}` over `ℤ` is a Takahashi class that is not Serre. -/
theorem not_isSerreClass_associatedPrimesPreimage_bot_singleton_int :
    ¬ (associatedPrimesPreimage.{0, 0}
        ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum ℤ))).IsSerreClass :=
  fun h ↦ not_isClosedUnderQuotients_associatedPrimesPreimage_bot_singleton_int
    h.toIsClosedUnderQuotients

/-- Positive witness: `ℤ / (2)` belongs to the Serre class `Supp⁻¹ V((2))`. -/
theorem quotient_two_mem_supportPreimage_zeroLocus_two_int :
    supportPreimage.{0, 0} (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ))
      (FGModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  rw [supportPreimage_iff, Module.support_quotient_ideal]

/-- Negative witness: `ℤ` does not belong to `Supp⁻¹ V((2))`. -/
theorem int_notMem_supportPreimage_zeroLocus_two_int :
    ¬ supportPreimage.{0, 0} (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ))
        (FGModuleCat.of ℤ ℤ) := by
  rw [supportPreimage_iff, ← Module.isSupportTorsion_iff_support_subset]
  exact Module.not_isSupportTorsion_int_zeroLocus_two

/-- Non-vacuity witness: `Supp⁻¹ V((2))` is a Serre subcategory of `FGModuleCat.{0} ℤ`. -/
theorem isSerreClass_supportPreimage_zeroLocus_two_int :
    (supportPreimage.{0, 0}
      (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ))).IsSerreClass := inferInstance

/-- Agreement witness: `Supp⁻¹ V((2)) = Ass⁻¹ V((2))` over `ℤ`. -/
theorem supportPreimage_zeroLocus_two_eq_associatedPrimesPreimage_int :
    supportPreimage.{0, 0} (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ)) =
      associatedPrimesPreimage.{0, 0} (PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ)) :=
  supportPreimage_eq_associatedPrimesPreimage
    (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization
end Witnesses

end FGModuleCat

end
