module

public import PaperLib.RingTheory.Depth.LocalCohomology
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Module.LocalizedModule.Away

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Principal Local Cohomology and Bounded Power Torsion
Compares `localCohomology (Ideal.span {f})` with away localization
`LocalizedModule (Submonoid.powers f) M` via `Module.HasBoundedPowTorsion`.

## Main declarations
- `Module.HasBoundedPowTorsion`, `Module.hasBoundedPowTorsion_iff`,
  `Module.HasBoundedPowTorsion.of_isSMulRegular`, `Module.HasBoundedPowTorsion.of_isNoetherian`,
  `Module.HasBoundedPowTorsion.self_of_isNoetherianRing`,
  `Module.HasBoundedPowTorsion.of_isIdempotentElem`, `Module.HasBoundedPowTorsion.of_isNilpotent`,
  `Module.HasBoundedPowTorsion.of_isUnit`, `Module.not_hasBoundedPowTorsion_directSum_two_pow_int`
- `Ideal.powerTorsion_span_singleton_eq_ker_away`, `localCohomology.principalZeroEquivKerAway`,
  `localCohomology.principalPowProjectiveResolution`, `localCohomology.principalOneToCokerAway`,
  `localCohomology.principalOneToCokerAway_injective`,
  `localCohomology.principalOneEquivCokerAway`, `localCohomology.isZero_principal_add_two`
- `localCohomology.principalZeroToMod_injective`,
  `localCohomology.exact_principalZeroToMod_mkLinearMap`,
  `localCohomology.exact_mkLinearMap_toPrincipalOne`, `localCohomology.toPrincipalOne_surjective`,
  `localCohomology.principalOneEquivCokerAwayOfIsSMulRegular`,
  `localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing`,
  `localCohomology.bijective_mkLinearMap_powers_tfae`,
  `localCohomology.isZero_zero_span_two_int`, `localCohomology.spanTwoOneEquivCokerAwayInt`,
  `localCohomology.nontrivial_cokerAway_two_int`, `localCohomology.isZero_add_two_span_two_int`
-/

public section
universe u
open CategoryTheory Limits Opposite DirectSum
namespace Module
/-- An `R`-module `M` has bounded `f`-power torsion (`(0 :_M f ^ n) ⊆ (0 :_M f ^ k₀)` for all `n`)
over a commutative semiring `R`. -/
def HasBoundedPowTorsion (R : Type*) [CommSemiring R] (f : R) (M : Type*) [AddCommMonoid M]
    [Module R M] : Prop :=
  ∃ k₀ : ℕ, ∀ n : ℕ, Submodule.torsionBy R M (f ^ n) ≤ Submodule.torsionBy R M (f ^ k₀)

/-- Equational unfolding of `Module.HasBoundedPowTorsion`. -/
theorem hasBoundedPowTorsion_def (R : Type*) [CommSemiring R] (f : R) (M : Type*)
    [AddCommMonoid M] [Module R M] : HasBoundedPowTorsion R f M =
    ∃ k₀ : ℕ, ∀ n : ℕ, Submodule.torsionBy R M (f ^ n) ≤ Submodule.torsionBy R M (f ^ k₀) := by rfl
section BoundedPowTorsion
variable {R : Type*} [CommSemiring R] {f : R} {M : Type*} [AddCommMonoid M] [Module R M]
/-- Characterization of `Module.HasBoundedPowTorsion` as uniform stabilization of the
`f ^ n`-torsion submodules `Submodule.torsionBy R M (f ^ n)`. -/
@[simp, grind =] theorem hasBoundedPowTorsion_iff : HasBoundedPowTorsion R f M ↔
    ∃ k₀ : ℕ, ∀ n : ℕ, Submodule.torsionBy R M (f ^ n) ≤ Submodule.torsionBy R M (f ^ k₀) := by rfl

/-- Elementwise characterization of `Module.HasBoundedPowTorsion`. -/
theorem hasBoundedPowTorsion_iff_forall_smul_eq_zero : HasBoundedPowTorsion R f M ↔
    ∃ k₀ : ℕ, ∀ (n : ℕ) (m : M), f ^ n • m = 0 → f ^ k₀ • m = 0 := by
  simp only [hasBoundedPowTorsion_iff, le_iff_mem_imp_mem, Submodule.mem_torsionBy_iff]

/-- Transfer of `Module.HasBoundedPowTorsion` across an `R`-linear equivalence. -/
theorem HasBoundedPowTorsion.congr {N : Type*} [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N)
    (h : HasBoundedPowTorsion R f M) : HasBoundedPowTorsion R f N := by
  obtain ⟨k₀, hk₀⟩ := hasBoundedPowTorsion_iff_forall_smul_eq_zero.mp h
  refine hasBoundedPowTorsion_iff_forall_smul_eq_zero.mpr ⟨k₀, fun n x hx ↦ e.symm.injective ?_⟩
  rw [map_zero, map_smul]; exact hk₀ n (e.symm x) (by rw [← map_smul, hx, map_zero])

/-- Equivalence invariance of `Module.HasBoundedPowTorsion`. -/
theorem hasBoundedPowTorsion_congr {N : Type*} [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    HasBoundedPowTorsion R f M ↔ HasBoundedPowTorsion R f N :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Any `M`-regular scalar `f` yields bounded `f`-power torsion on `M` (`k₀ = 0`). -/
theorem HasBoundedPowTorsion.of_isSMulRegular (hf : IsSMulRegular M f) :
    HasBoundedPowTorsion R f M :=
  hasBoundedPowTorsion_iff_forall_smul_eq_zero.mpr ⟨0, fun n _ hm ↦ by
    rw [pow_zero, one_smul]; exact (hf.pow n).right_eq_zero_of_smul hm⟩

/-- Every Noetherian `R`-module `M` has bounded `f`-power torsion for every `f : R`. -/
theorem HasBoundedPowTorsion.of_isNoetherian (f : R) [hN : IsNoetherian R M] :
    HasBoundedPowTorsion R f M := by
  have hmono : Monotone fun n : ℕ ↦ Submodule.torsionBy R M (f ^ n) :=
    fun _ _ hab ↦ Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow f hab)
  obtain ⟨k₀, hk₀⟩ := monotone_stabilizes_iff_noetherian.mpr hN ⟨_, hmono⟩
  exact hasBoundedPowTorsion_iff.mpr ⟨k₀, fun n ↦
    (le_or_gt n k₀).elim (fun hle ↦ hmono hle) fun hlt ↦ (hk₀ n hlt.le).symm.le⟩

/-- Over a Noetherian commutative semiring `R`, `R` has bounded `f`-power torsion on itself. -/
theorem HasBoundedPowTorsion.self_of_isNoetherianRing [IsNoetherianRing R] (f : R) :
    HasBoundedPowTorsion R f R := .of_isNoetherian f

/-- Any idempotent element `f` (`f * f = f`) yields bounded `f`-power torsion on `M` (`k₀ = 1`). -/
theorem HasBoundedPowTorsion.of_isIdempotentElem (hf : IsIdempotentElem f) :
    HasBoundedPowTorsion R f M :=
  hasBoundedPowTorsion_iff.mpr ⟨1, fun | 0 => by simp | _ + 1 => by rw [hf.pow_succ_eq, pow_one]⟩

/-- Any nilpotent element `f` yields bounded `f`-power torsion on `M`. -/
theorem HasBoundedPowTorsion.of_isNilpotent (hf : IsNilpotent f) : HasBoundedPowTorsion R f M := by
  obtain ⟨k₀, hk₀⟩ := hf
  exact hasBoundedPowTorsion_iff_forall_smul_eq_zero.mpr ⟨k₀, fun _ _ _ ↦ by rw [hk₀, zero_smul]⟩

/-- Any unit `f : R` yields bounded `f`-power torsion on `M` (`k₀ = 0`). -/
theorem HasBoundedPowTorsion.of_isUnit (hf : IsUnit f) : HasBoundedPowTorsion R f M := by
  obtain ⟨u, rfl⟩ := hf
  refine hasBoundedPowTorsion_iff_forall_smul_eq_zero.mpr ⟨0, fun n m hm ↦ ?_⟩
  rw [pow_zero, one_smul]
  have hinv : (↑(u ^ n)⁻¹ : R) • ((u : R) ^ n • m) = (↑(u ^ n)⁻¹ : R) • 0 :=
    congrArg ((↑(u ^ n)⁻¹ : R) • ·) hm
  rwa [smul_zero, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul] at hinv
end BoundedPowTorsion
section BoundedPowTorsionWitnesses
/-- Positive `[Nontrivial]` witness: `ℤ` has bounded `2`-power torsion over itself. -/
theorem hasBoundedPowTorsion_two_int : HasBoundedPowTorsion ℤ (2 : ℤ) ℤ :=
  .of_isSMulRegular (mul_right_injective₀ (by norm_num))

/-- Non-degenerate `[Nontrivial]` witness: `⨁ n : ℕ, ℤ ⧸ (2 ^ (n + 1))` is nontrivial. -/
theorem nontrivial_directSum_two_pow_int :
    Nontrivial (⨁ n : ℕ, ℤ ⧸ Ideal.span {((2 : ℤ) ^ (n + 1))}) := by
  let A : ℕ → Type := fun n ↦ ℤ ⧸ Ideal.span {((2 : ℤ) ^ (n + 1))}
  refine ⟨⟨0, DirectSum.lof ℤ ℕ A 0 (Ideal.Quotient.mk _ 1), fun h ↦ ?_⟩⟩
  have h0 : DirectSum.component ℤ ℕ A 0 (DirectSum.lof ℤ ℕ A 0 (Ideal.Quotient.mk _ 1)) = 0 := by
    rw [← h, map_zero]
  rw [DirectSum.component.lof_self, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  obtain ⟨c, hc⟩ := h0; norm_num at hc; omega

/-- **Non-Noetherian failure witness.** Over `ℤ` at `f = 2`, the infinite direct sum
`⨁ n : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ) ^ (n + 1)}` does not have bounded `2`-power torsion. -/
theorem not_hasBoundedPowTorsion_directSum_two_pow_int :
    ¬ HasBoundedPowTorsion ℤ (2 : ℤ) (⨁ n : ℕ, ℤ ⧸ Ideal.span {((2 : ℤ) ^ (n + 1))}) := by
  rw [hasBoundedPowTorsion_iff]; rintro ⟨k₀, hk₀⟩
  let A : ℕ → Type := fun n ↦ ℤ ⧸ Ideal.span {((2 : ℤ) ^ (n + 1))}
  let e : ⨁ n : ℕ, A n := DirectSum.lof ℤ ℕ A k₀ (Ideal.Quotient.mk _ 1)
  have he : e ∈ Submodule.torsionBy ℤ (⨁ n : ℕ, A n) ((2 : ℤ) ^ (k₀ + 1)) := by
    rw [Submodule.mem_torsionBy_iff]; dsimp only [e]
    rw [← map_smul, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Ideal.Quotient.mk_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have he' : ((2 : ℤ) ^ k₀) • e = 0 := (Submodule.mem_torsionBy_iff _ _).mp (hk₀ (k₀ + 1) he)
  have hzero : DirectSum.component ℤ ℕ A k₀ (((2 : ℤ) ^ k₀) • e) = 0 := by rw [he', map_zero]
  dsimp only [e] at hzero
  rw [map_smul, DirectSum.component.lof_self, ← Ideal.Quotient.mk_eq_mk,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Ideal.Quotient.mk_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hzero
  obtain ⟨c, hc⟩ := hzero
  have hpos : (0 : ℤ) < (2 : ℤ) ^ k₀ := by positivity
  rw [pow_succ, mul_assoc] at hc
  have h1 : 1 = 2 * c := mul_left_cancel₀ hpos.ne' (by linarith)
  omega
end BoundedPowTorsionWitnesses
end Module
namespace Ideal
/-- For a principal ideal `(f)` over a commutative ring `R`, `(Ideal.span {f}).powerTorsion M`
equals `LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers f) M)`. -/
theorem powerTorsion_span_singleton_eq_ker_away {R : Type*} [CommRing R] (f : R)
    (M : Type*) [AddCommMonoid M] [Module R M] : (Ideal.span {f}).powerTorsion M =
      LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers f) M) := by
  ext m; rw [Ideal.mem_powerTorsion_iff_mem_torsionBySet, LocalizedModule.mem_ker_mkLinearMap_iff]
  simp only [Ideal.span_singleton_pow, Submodule.torsionBySet_ideal_span_singleton_eq,
    Submodule.mem_torsionBy_iff, Submonoid.mem_powers_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨f ^ n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩
end Ideal
namespace localCohomology
section PrincipalZero
variable {R : Type u} [CommRing R]
/-- **Degree-`0` principal local cohomology:** `H^0_{(f)}(M) ≃ₗ[R] ker(M → M_f)`. -/
@[expose] noncomputable def principalZeroEquivKerAway (f : R) (M : ModuleCat.{u} R) :
    ((localCohomology (Ideal.span {f}) 0).obj M) ≃ₗ[R]
      LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers f) M) :=
  (zeroObjLinearEquiv (Ideal.span {f}) M).trans
    (LinearEquiv.ofEq _ _ (Ideal.powerTorsion_span_singleton_eq_ker_away f M))

/-- Equational unfolding of `localCohomology.principalZeroEquivKerAway`. -/
theorem principalZeroEquivKerAway_def (f : R) (M : ModuleCat.{u} R) :
    principalZeroEquivKerAway f M = (zeroObjLinearEquiv (Ideal.span {f}) M).trans
      (LinearEquiv.ofEq _ _ (Ideal.powerTorsion_span_singleton_eq_ker_away f M)) := rfl

/-- Underlying element of `localCohomology.principalZeroEquivKerAway f M z` in `M` agrees with
`localCohomology.zeroObjLinearEquiv`. -/
@[simp] theorem coe_principalZeroEquivKerAway_apply (f : R) (M : ModuleCat.{u} R)
    (z : (localCohomology (Ideal.span {f}) 0).obj M) :
    (principalZeroEquivKerAway f M z : M) = (zeroObjLinearEquiv (Ideal.span {f}) M z : M) := rfl

/-- Applying `localCohomology.zeroObjLinearEquiv` to the inverse of
`localCohomology.principalZeroEquivKerAway f M` recovers the given kernel element. -/
@[simp] theorem principalZeroEquivKerAway_symm_apply_coe (f : R) (M : ModuleCat.{u} R)
    (x : LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers f) M)) :
    zeroObjLinearEquiv (Ideal.span {f}) M ((principalZeroEquivKerAway f M).symm x) =
      ⟨x.val, (Ideal.powerTorsion_span_singleton_eq_ker_away f M).symm ▸ x.property⟩ :=
  Subtype.ext <| (coe_principalZeroEquivKerAway_apply f M _).symm.trans <|
    congrArg Subtype.val ((principalZeroEquivKerAway f M).apply_symm_apply x)

/-- Naturality of `localCohomology.principalZeroEquivKerAway` with respect to `g : M ⟶ N`. -/
theorem coe_principalZeroEquivKerAway_map (f : R) {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (z : (localCohomology (Ideal.span {f}) 0).obj M) :
    (principalZeroEquivKerAway f N (((localCohomology (Ideal.span {f}) 0).map g) z) : N) =
      g (principalZeroEquivKerAway f M z) :=
  coe_zeroObjLinearEquiv_map (Ideal.span {f}) g z
end PrincipalZero
section PrincipalResolution
variable {R : Type u} [CommRing R]
/-- Chosen projective resolution `Q(n)` of `ker(mulLeft R (f ^ n))` in `ModuleCat.{u} R`. -/
noncomputable abbrev principalKerPowResolution (f : R) (n : ℕ) :
    ProjectiveResolution (ModuleCat.of R (LinearMap.ker (LinearMap.mulLeft R (f ^ n)))) :=
  projectiveResolution (ModuleCat.of R (LinearMap.ker (LinearMap.mulLeft R (f ^ n))))

/-- Augmentation map `Q(n)_0 ⟶ R` onto `ker(mulLeft R (f ^ n)) ⊆ R`. -/
noncomputable abbrev kerPowAugMap (f : R) (n : ℕ) :
    (principalKerPowResolution f n).complex.X 0 ⟶ ModuleCat.of R R :=
  ((principalKerPowResolution f n).π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom) ≫
    ModuleCat.ofHom (LinearMap.ker (LinearMap.mulLeft R (f ^ n))).subtype

/-- The composition `Q(n)_1 ⟶ Q(n)_0 ⟶ R` vanishes. -/
theorem kerPowAugMap_w (f : R) (n : ℕ) :
    (principalKerPowResolution f n).complex.d 1 0 ≫ kerPowAugMap f n = 0 := by
  dsimp only [kerPowAugMap]
  rw [← Category.assoc, ← Category.assoc, ProjectiveResolution.complex_d_comp_π_f_zero,
    zero_comp, zero_comp]

/-- Intermediate augmented syzygy complex `⋯ ⟶ Q(n)_1 ⟶ Q(n)_0 ⟶ R`. -/
noncomputable abbrev powSyzygyComplex (f : R) (n : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (principalKerPowResolution f n).complex.augment (kerPowAugMap f n) (kerPowAugMap_w f n)

/-- Multiplication by `f ^ n` annihilates the image of `Q(n)_0 ⟶ R`. -/
theorem powSyzygyComplex_w (f : R) (n : ℕ) :
    (powSyzygyComplex f n).d 1 0 ≫
      (f ^ n • 𝟙 (ModuleCat.of R R) : (powSyzygyComplex f n).X 0 ⟶ ModuleCat.of R R) = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change f ^ n • (((principalKerPowResolution f n).π.f 0 ≫
    (HomologicalComplex.singleObjXSelf _ 0 _).hom) x).val = 0
  rw [smul_eq_mul]; exact (((principalKerPowResolution f n).π.f 0 ≫
    (HomologicalComplex.singleObjXSelf _ 0 _).hom) x).property

/-- Spliced projective chain complex `P(n)` resolving `R ⧸ (Ideal.span {f}) ^ n`. -/
noncomputable abbrev principalPowComplex (f : R) (n : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (powSyzygyComplex f n).augment (f ^ n • 𝟙 (ModuleCat.of R R)) (powSyzygyComplex_w f n)

/-- **Explicit spliced projective resolution `P(n)` of `R ⧸ (Ideal.span {f}) ^ n`.** -/
@[expose] noncomputable def principalPowProjectiveResolution (f : R) (n : ℕ) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ (Ideal.span {f}) ^ n)) := by
  let I : Ideal R := (Ideal.span {f}) ^ n; let K := principalPowComplex f n
  let q : K.X 0 ⟶ ModuleCat.of R (R ⧸ I) := ModuleCat.ofHom I.mkQ
  have hq : K.d 1 0 ≫ q = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (r : R)
    change I.mkQ (f ^ n • r) = 0
    rw [smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change f ^ n * r ∈ (Ideal.span {f}) ^ n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact dvd_mul_right (f ^ n) r
  refine { complex := K, projective := ?_, π := (ChainComplex.toSingle₀Equiv K _).symm ⟨q, hq⟩,
           quasiIso := ?_ }
  · intro k; match k with
    | 0 | 1 => exact inferInstanceAs (Projective (ModuleCat.of R R))
    | j + 2 => exact (principalKerPowResolution f n).projective j
  · refine ⟨?_⟩; rintro (_ | _ | _ | j)
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp; simp only [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
        refine ⟨?_, (ModuleCat.epi_iff_surjective _).2 I.mkQ_surjective⟩
        rw [ShortComplex.moduleCat_exact_iff]; intro (x : R) hx
        have hmem : x ∈ Ideal.span {f ^ n} := by
          rw [← Ideal.span_singleton_pow]; exact (Submodule.Quotient.mk_eq_zero I).1 hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hmem
        refine ⟨(c : R), ?_⟩; change f ^ n • c = c * f ^ n; rw [smul_eq_mul, mul_comm]
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' K 2 1 0 (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro (x : R) hx
      have hx' : x ∈ LinearMap.ker (LinearMap.mulLeft R (f ^ n)) := by
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← smul_eq_mul]; exact hx
      obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
        ((principalKerPowResolution f n).π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom)).1
        inferInstance ⟨x, hx'⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' K 3 2 1 (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hx' : (principalKerPowResolution f n).π.f 0 x = 0 := by
        apply (ModuleCat.mono_iff_injective
          (HomologicalComplex.singleObjXSelf _ 0 _).hom).1 inferInstance
        exact Subtype.val_injective hx
      exact (ShortComplex.moduleCat_exact_iff _).1 (principalKerPowResolution f n).exact₀ x hx'
    · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' K (j + 4) (j + 3) (j + 2) (by simp) (by simp)]
      exact (principalKerPowResolution f n).exact_succ j

/-- Underlying chain complex of `localCohomology.principalPowProjectiveResolution f n` is
`localCohomology.principalPowComplex f n`. -/
@[simp] theorem principalPowProjectiveResolution_complex (f : R) (n : ℕ) :
    (principalPowProjectiveResolution f n).complex = principalPowComplex f n := rfl

/-- Degree-`0` term of `principalPowComplex f n`. -/
theorem principalPowComplex_X_zero (f : R) (n : ℕ) : (principalPowComplex f n).X 0 = .of R R := rfl

/-- Degree-`1` term of `principalPowComplex f n`. -/
theorem principalPowComplex_X_one (f : R) (n : ℕ) : (principalPowComplex f n).X 1 = .of R R := rfl

/-- Degree-`j + 2` term of `principalPowComplex f n`. -/
theorem principalPowComplex_X_add_two (f : R) (n j : ℕ) :
    (principalPowComplex f n).X (j + 2) = (principalKerPowResolution f n).complex.X j := rfl

/-- First differential `d 1 0 = f ^ n • 𝟙` of `principalPowComplex f n`. -/
theorem principalPowComplex_d_one_zero (f : R) (n : ℕ) :
    (principalPowComplex f n).d 1 0 = f ^ n • 𝟙 (ModuleCat.of R R) := rfl

private noncomputable abbrev powExtIso (f : R) (n i : ℕ) (M : ModuleCat.{u} R) :
    (evalDiagram (Ideal.span {f}) i M).obj (op (op n)) ≅
      ((principalPowComplex f n).linearYonedaObj R M).homology i :=
  (principalPowProjectiveResolution f n).extIsoHomologyLinearYonedaObj M i

private lemma powExtIso_hom_naturality_left (f : R) (n d i : ℕ) (M : ModuleCat.{u} R)
    (φ : principalPowComplex f (n + d) ⟶ principalPowComplex f n)
    (comm : φ.f 0 ≫ (principalPowProjectiveResolution f n).π.f 0 =
      (principalPowProjectiveResolution f (n + d)).π.f 0 ≫
        (ringModIdeals (idealPowersDiagram (Ideal.span {f}))).map
          (homOfLE (Nat.le_add_right n d)).op) :
    (evalDiagram (Ideal.span {f}) i M).map ((homOfLE (Nat.le_add_right n d)).op).op ≫
      (powExtIso f (n + d) i M).hom = (powExtIso f n i M).hom ≫
        HomologicalComplex.homologyMap
          (K := (principalPowComplex f n).linearYonedaObj R M)
          (L := (principalPowComplex f (n + d)).linearYonedaObj R M)
          ((TauCeti.ChainComplex.linearYonedaFunctor R M).map φ.op) i := by
  ext x
  exact ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_mk₀_comp
    ((ringModIdeals (idealPowersDiagram (Ideal.span {f}))).map (homOfLE (Nat.le_add_right n d)).op)
    (principalPowProjectiveResolution f (n + d))
    (principalPowProjectiveResolution f n) φ comm i x

private lemma powExtIso_hom_naturality_right (f : R) (n i : ℕ) {M N : ModuleCat.{u} R}
    (g : M ⟶ N) :
    (Functor.whiskerLeft (diagram (idealPowersDiagram (Ideal.span {f})) i)
        ((evaluation _ _).map g)).app (op (op n)) ≫ (powExtIso f n i N).hom =
      (powExtIso f n i M).hom ≫
        HomologicalComplex.homologyMap ((principalPowComplex f n).linearYonedaObjMap R g) i :=
  extIsoHomologyLinearYonedaObj_hom_naturality_right (principalPowProjectiveResolution f n) i g

private noncomputable def kerPowTransition (f : R) (n d : ℕ) :
    ModuleCat.of R (LinearMap.ker (LinearMap.mulLeft R (f ^ (n + d)))) ⟶
      ModuleCat.of R (LinearMap.ker (LinearMap.mulLeft R (f ^ n))) :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f ^ d * x.val, by
        have hx := x.property; rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hx ⊢
        rw [← mul_assoc, ← pow_add, hx]⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add (f ^ d) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (by
        change f ^ d * (c * x.val) = c * (f ^ d * x.val); ring) }

private noncomputable abbrev kerPowLiftMap (f : R) (n d : ℕ) :
    (principalKerPowResolution f (n + d)).complex ⟶ (principalKerPowResolution f n).complex :=
  ProjectiveResolution.lift (kerPowTransition f n d)
    (principalKerPowResolution f (n + d)) (principalKerPowResolution f n)

private lemma kerPowLiftMap_aug_comm (f : R) (n d : ℕ) :
    (kerPowLiftMap f n d).f 0 ≫ kerPowAugMap f n =
      kerPowAugMap f (n + d) ≫ (f ^ d • 𝟙 (ModuleCat.of R R)) := by
  have hcomm := ProjectiveResolution.lift_commutes_zero (kerPowTransition f n d)
    (principalKerPowResolution f (n + d)) (principalKerPowResolution f n)
  have hcomm' : (kerPowLiftMap f n d).f 0 ≫
      ((principalKerPowResolution f n).π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom) =
      ((principalKerPowResolution f (n + d)).π.f 0 ≫
        (HomologicalComplex.singleObjXSelf _ 0 _).hom) ≫ kerPowTransition f n d := by
    rw [← Category.assoc, hcomm, Category.assoc]; rfl
  dsimp only [kerPowAugMap]; rw [← Category.assoc, hcomm', Category.assoc]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl

private noncomputable def principalPowTransition (f : R) (n d : ℕ) :
    principalPowComplex f (n + d) ⟶ principalPowComplex f n where
  f | 0 => 𝟙 (ModuleCat.of R R) | 1 => f ^ d • 𝟙 (ModuleCat.of R R)
    | j + 2 => (kerPowLiftMap f n d).f j
  comm'
    | 1, 0, rfl => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (r : R)
        change f ^ n • (f ^ d • r) = f ^ (n + d) • r; rw [smul_smul, ← pow_add, add_comm]
    | 2, 1, rfl => kerPowLiftMap_aug_comm f n d
    | i + 3, _ + 2, rfl => (kerPowLiftMap f n d).comm (i + 1) i

private lemma id_comp_π_zero_eq_map (f : R) (n d : ℕ) :
    (𝟙 (ModuleCat.of R R) : (principalPowComplex f (n + d)).X 0 ⟶ (principalPowComplex f n).X 0) ≫
        (principalPowProjectiveResolution f n).π.f 0 =
      (principalPowProjectiveResolution f (n + d)).π.f 0 ≫
        (ringModIdeals (idealPowersDiagram (Ideal.span {f}))).map
          (homOfLE (Nat.le_add_right n d)).op := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro (r : R)
  apply (ModuleCat.mono_iff_injective
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom).1 inferInstance
  change Submodule.Quotient.mk r =
    Submodule.mapQ ((Ideal.span {f}) ^ (n + d)) ((Ideal.span {f}) ^ n) LinearMap.id
      (Ideal.pow_le_pow_right (Nat.le_add_right n d)) (Submodule.Quotient.mk r)
  rw [Submodule.mapQ_apply, LinearMap.id_apply]

private noncomputable def principalPowZeroTailMap (f : R) (n : ℕ) {k₀ : ℕ}
    (hk₀ : ∀ m : ℕ, Submodule.torsionBy R R (f ^ m) ≤ Submodule.torsionBy R R (f ^ k₀)) :
    principalPowComplex f (n + k₀) ⟶ principalPowComplex f n where
  f | 0 => 𝟙 (ModuleCat.of R R) | 1 => f ^ k₀ • 𝟙 (ModuleCat.of R R) | _ + 2 => 0
  comm'
    | 1, 0, rfl => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (r : R)
        change f ^ n • (f ^ k₀ • r) = f ^ (n + k₀) • r; rw [smul_smul, ← pow_add, add_comm]
    | 2, 1, rfl => by
        rw [zero_comp]; apply Eq.symm; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        let u := ((principalKerPowResolution f (n + k₀)).π.f 0 ≫
          (HomologicalComplex.singleObjXSelf _ 0 _).hom) x
        have hu : u.val ∈ Submodule.torsionBy R R (f ^ (n + k₀)) := by
          rw [Submodule.mem_torsionBy_iff, smul_eq_mul]; exact u.property
        exact (Submodule.mem_torsionBy_iff _ _).mp (hk₀ (n + k₀) hu)
    | _ + 3, _ + 2, rfl => by rw [zero_comp, comp_zero]

/-- Canonical `ModuleCat` object representing `M_f ⧸ im(M → M_f)`. -/
noncomputable abbrev cokerAwayObj (f : R) (M : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (LocalizedModule (Submonoid.powers f) M ⧸
    LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M))

private noncomputable abbrev cycleHom (f : R) (M : ModuleCat.{u} R) (n : ℕ)
    (z : ((principalPowComplex f n).linearYonedaObj R M).cycles 1) : ModuleCat.of R R ⟶ M :=
  ((principalPowComplex f n).linearYonedaObj R M).iCycles 1 z

private noncomputable def cyclesToCokerAway (f : R) (M : ModuleCat.{u} R) (n : ℕ) :
    ((principalPowComplex f n).linearYonedaObj R M).cycles 1 ⟶ cokerAwayObj f M :=
  ModuleCat.ofHom <| (Submodule.mkQ _).comp <|
    (LocalizedModule.divBy (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)).comp <|
      (LocalizedModule.mkLinearMap _ M).comp <| (LinearMap.ringLmapEquivSelf R R M).toLinearMap.comp
        ((ModuleCat.homLinearEquiv (S := R)).toLinearMap.comp
          (((principalPowComplex f n).linearYonedaObj R M).iCycles 1).hom)

private lemma cyclesToCokerAway_apply (f : R) (M : ModuleCat.{u} R) (n : ℕ)
    (z : ((principalPowComplex f n).linearYonedaObj R M).cycles 1) :
    cyclesToCokerAway f M n z =
      Submodule.Quotient.mk (LocalizedModule.mk ((cycleHom f M n z).hom (1 : R))
        (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)) := by
  change Submodule.Quotient.mk (LocalizedModule.divBy (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)
    (LocalizedModule.mk ((cycleHom f M n z).hom (1 : R)) 1)) = _
  rw [LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk, one_mul]

private lemma toCycles_comp_cyclesToCokerAway (f : R) (M : ModuleCat.{u} R) (n : ℕ) :
    ((principalPowComplex f n).linearYonedaObj R M).toCycles 0 1 ≫ cyclesToCokerAway f M n = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext
  intro (g : ((principalPowComplex f n).linearYonedaObj R M).X 0)
  let g' : ModuleCat.of R R ⟶ M := g
  let c0 := ((principalPowComplex f n).linearYonedaObj R M).toCycles 0 1 g
  change cyclesToCokerAway f M n c0 = 0; rw [cyclesToCokerAway_apply]
  have hcomp : cycleHom f M n c0 = (f ^ n • 𝟙 (ModuleCat.of R R)) ≫ g' :=
    TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply 0 1 g
  have hd : (cycleHom f M n c0).hom (1 : R) = f ^ n • g'.hom (1 : R) := by rw [hcomp]; simp
  rw [hd, Submodule.Quotient.mk_eq_zero]
  exact ⟨g'.hom (1 : R),
    (LocalizedModule.mk_cancel (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) (g'.hom (1 : R))).symm⟩

private noncomputable def homologyOneToCokerAway (f : R) (M : ModuleCat.{u} R) (n : ℕ) :
    ((principalPowComplex f n).linearYonedaObj R M).homology 1 ⟶ cokerAwayObj f M :=
  (CokernelCofork.IsColimit.desc' (HomologicalComplex.homologyIsCokernel _ 0 1 (by simp))
    (cyclesToCokerAway f M n) (toCycles_comp_cyclesToCokerAway f M n)).val

@[simp]
private lemma homologyπ_comp_homologyOneToCokerAway (f : R) (M : ModuleCat.{u} R) (n : ℕ) :
    ((principalPowComplex f n).linearYonedaObj R M).homologyπ 1 ≫ homologyOneToCokerAway f M n =
      cyclesToCokerAway f M n :=
  (CokernelCofork.IsColimit.desc' (HomologicalComplex.homologyIsCokernel _ 0 1 (by simp))
    (cyclesToCokerAway f M n) (toCycles_comp_cyclesToCokerAway f M n)).property

private lemma homologyπ_eq_zero_of_smul (f : R) (M : ModuleCat.{u} R) (n : ℕ)
    (z : ((principalPowComplex f n).linearYonedaObj R M).cycles 1)
    {y : M} (hy : (cycleHom f M n z).hom (1 : R) = f ^ n • y) :
    ((principalPowComplex f n).linearYonedaObj R M).homologyπ 1 z = 0 := by
  let g : ((principalPowComplex f n).linearYonedaObj R M).X 0 :=
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R M y) : ModuleCat.of R R ⟶ M)
  suffices hzg : ((principalPowComplex f n).linearYonedaObj R M).toCycles 0 1 g = z by
    rw [← hzg]; exact TauCeti.ChainComplex.linearYonedaObj_homologyπ_toCycles_apply 0 1 g
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.iCycles _ 1)).1 inferInstance
  rw [TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply]
  change (f ^ n • 𝟙 (ModuleCat.of R R)) ≫ ModuleCat.ofHom _ = cycleHom f M n z
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro (r : R)
  have hr : (cycleHom f M n z).hom r = r • (cycleHom f M n z).hom (1 : R) := by
    rw [← (cycleHom f M n z).hom.map_smul, smul_eq_mul, mul_one]
  rw [hr, hy]; change (f ^ n * r) • y = r • f ^ n • y; rw [mul_comm, mul_smul]

private def spanOneCochain (f : R) (M : ModuleCat.{u} R) (n : ℕ) (x : M) :
    ((principalPowComplex f n).linearYonedaObj R M).X 1 :=
  (ModuleCat.ofHom (LinearMap.toSpanSingleton R M x) : ModuleCat.of R R ⟶ M)

private lemma spanOneCochain_lift_w (f : R) (M : ModuleCat.{u} R) (n : ℕ) (x : M)
    (hx : ∀ r ∈ LinearMap.ker (LinearMap.mulLeft R (f ^ n)), r • x = 0) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (spanOneCochain f M n x)) ≫
      ((principalPowComplex f n).linearYonedaObj R M).d 1 2 = 0 := by
  have hd : ((principalPowComplex f n).linearYonedaObj R M).d 1 2 (spanOneCochain f M n x) = 0 := by
    rw [TauCeti.ChainComplex.linearYonedaObj_d_apply]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    let u := ((principalKerPowResolution f n).π.f 0 ≫
      (HomologicalComplex.singleObjXSelf _ 0 _).hom) y
    exact hx u.val u.property
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro (a : R)
  change ((principalPowComplex f n).linearYonedaObj R M).d 1 2 (a • spanOneCochain f M n x) = 0
  rw [map_smul, hd, smul_zero]

private noncomputable def cocycleOfMem (f : R) (M : ModuleCat.{u} R) (n : ℕ) (x : M)
    (hx : ∀ r ∈ LinearMap.ker (LinearMap.mulLeft R (f ^ n)), r • x = 0) :
    ((principalPowComplex f n).linearYonedaObj R M).cycles 1 :=
  (((principalPowComplex f n).linearYonedaObj R M).liftCycles
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (spanOneCochain f M n x)))
    2 (by simp) (spanOneCochain_lift_w f M n x hx)) (1 : R)

private lemma cycleHom_cocycleOfMem_one (f : R) (M : ModuleCat.{u} R) (n : ℕ) (x : M)
    (hx : ∀ r ∈ LinearMap.ker (LinearMap.mulLeft R (f ^ n)), r • x = 0) :
    (cycleHom f M n (cocycleOfMem f M n x hx)).hom (1 : R) = x := by
  have hi' : cycleHom f M n (cocycleOfMem f M n x hx) = spanOneCochain f M n x :=
    (ConcreteCategory.congr_hom (((principalPowComplex f n).linearYonedaObj R M).liftCycles_i
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (spanOneCochain f M n x)))
      2 (by simp) (spanOneCochain_lift_w f M n x hx)) (1 : R)).trans (one_smul R _)
  rw [hi']; change LinearMap.toSpanSingleton R M x (1 : R) = x; simp

private noncomputable abbrev stageOneToCokerAway (f : R) (M : ModuleCat.{u} R) (t : (ℕᵒᵖ)ᵒᵖ) :
    (evalDiagram (Ideal.span {f}) 1 M).obj t ⟶ cokerAwayObj f M :=
  (powExtIso f t.unop.unop 1 M).hom ≫ homologyOneToCokerAway f M t.unop.unop

private lemma stageOneToCokerAway_add (f : R) (M : ModuleCat.{u} R) (n d : ℕ) :
    (evalDiagram (Ideal.span {f}) 1 M).map ((homOfLE (Nat.le_add_right n d)).op).op ≫
      stageOneToCokerAway f M (op (op (n + d))) =
    stageOneToCokerAway f M (op (op n)) := by
  have hnat := powExtIso_hom_naturality_left f n d 1 M
    (principalPowTransition f n d) (id_comp_π_zero_eq_map f n d)
  let ψ : (principalPowComplex f n).linearYonedaObj R M ⟶
      (principalPowComplex f (n + d)).linearYonedaObj R M :=
    (TauCeti.ChainComplex.linearYonedaFunctor R M).map (principalPowTransition f n d).op
  have hnat' : (evalDiagram (Ideal.span {f}) 1 M).map ((homOfLE (Nat.le_add_right n d)).op).op ≫
      (powExtIso f (n + d) 1 M).hom =
    (powExtIso f n 1 M).hom ≫ HomologicalComplex.homologyMap ψ 1 := hnat
  dsimp only [stageOneToCokerAway]
  change (evalDiagram (Ideal.span {f}) 1 M).map ((homOfLE (Nat.le_add_right n d)).op).op ≫
      (powExtIso f (n + d) 1 M).hom ≫ homologyOneToCokerAway f M (n + d) =
    (powExtIso f n 1 M).hom ≫ homologyOneToCokerAway f M n
  rw [← Category.assoc, hnat', Category.assoc]; congr 1
  rw [← cancel_epi (((principalPowComplex f n).linearYonedaObj R M).homologyπ 1),
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_comp_homologyOneToCokerAway,
    homologyπ_comp_homologyOneToCokerAway]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change cyclesToCokerAway f M (n + d) (HomologicalComplex.cyclesMap ψ 1 z) =
    cyclesToCokerAway f M n z
  rw [cyclesToCokerAway_apply, cyclesToCokerAway_apply]
  have hcyc : cycleHom f M (n + d) (HomologicalComplex.cyclesMap ψ 1 z) =
      (f ^ d • 𝟙 (ModuleCat.of R R)) ≫ cycleHom f M n z :=
    TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
      (principalPowTransition f n d) 1 z
  have hone : (cycleHom f M (n + d) (HomologicalComplex.cyclesMap ψ 1 z)).hom (1 : R) =
      f ^ d • (cycleHom f M n z).hom (1 : R) := by rw [hcyc]; simp
  rw [hone]; congr 1
  rw [show (⟨f ^ (n + d), ⟨n + d, rfl⟩⟩ : Submonoid.powers f) =
      ⟨f ^ n, ⟨n, rfl⟩⟩ * ⟨f ^ d, ⟨d, rfl⟩⟩ from Subtype.ext (pow_add f n d)]
  exact LocalizedModule.mk_cancel_common_right
    (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) ⟨f ^ d, ⟨d, rfl⟩⟩ ((cycleHom f M n z).hom (1 : R))

private noncomputable abbrev cokerAwayCocone (f : R) (M : ModuleCat.{u} R) :
    Cocone (evalDiagram (Ideal.span {f}) 1 M) where
  pt := cokerAwayObj f M
  ι.app := stageOneToCokerAway f M
  ι.naturality := fun ⟨⟨n₁⟩⟩ ⟨⟨_⟩⟩ w ↦ (Eq.trans (by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le w.unop.unop.down.down
    rw [show w = ((homOfLE (Nat.le_add_right n₁ d)).op).op from Subsingleton.elim _ _]
    exact stageOneToCokerAway_add f M n₁ d) (Category.comp_id _).symm)

/-- Categorical morphism `H^1_{(f)}(M) ⟶ M_f ⧸ im(M → M_f)` in `ModuleCat.{u} R`. -/
noncomputable def principalOneToCokerAwayHom (f : R) (M : ModuleCat.{u} R) :
    (localCohomology (Ideal.span {f}) 1).obj M ⟶ cokerAwayObj f M :=
  (objIsoColimit (Ideal.span {f}) 1 M).hom ≫
    colimit.desc (evalDiagram (Ideal.span {f}) 1 M) (cokerAwayCocone f M)

/-- **Canonical degree-`1` comparison map `H^1_{(f)}(M) →ₗ[R] M_f ⧸ im(M → M_f)`.** -/
@[expose] noncomputable def principalOneToCokerAway (f : R) (M : ModuleCat.{u} R) :
    ((localCohomology (Ideal.span {f}) 1).obj M) →ₗ[R]
      LocalizedModule (Submonoid.powers f) M ⧸
        LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M) :=
  (principalOneToCokerAwayHom f M).hom

/-- Equational characterization of `localCohomology.principalOneToCokerAway`. -/
theorem principalOneToCokerAway_def (f : R) (M : ModuleCat.{u} R) :
    principalOneToCokerAway f M = (principalOneToCokerAwayHom f M).hom := rfl

private lemma ι_comp_principalOneToCokerAwayHom (f : R) (M : ModuleCat.{u} R) (t : (ℕᵒᵖ)ᵒᵖ) :
    ιLocalCohomology (Ideal.span {f}) 1 t M ≫ principalOneToCokerAwayHom f M =
      stageOneToCokerAway f M t := by
  dsimp only [principalOneToCokerAwayHom]
  rw [ιLocalCohomology_objIsoColimit_hom_assoc, colimit.ι_desc]

/-- Induced `R`-linear map on away-localization cokernels `M_f ⧸ im(M → M_f)`. -/
noncomputable def cokerAwayMap (f : R) {M N : ModuleCat.{u} R} (g : M ⟶ N) :
    cokerAwayObj f M →ₗ[R] cokerAwayObj f N :=
  Submodule.mapQ _ _ (IsLocalizedModule.map (Submonoid.powers f) (LocalizedModule.mkLinearMap _ M)
    (LocalizedModule.mkLinearMap _ N) g.hom) fun _ ⟨m, hm⟩ ↦
      hm ▸ ⟨g m, (IsLocalizedModule.map_apply _ _ _ g.hom m).symm⟩

/-- Action of `localCohomology.cokerAwayMap f g` on a fraction coset `[m / s]`. -/
@[simp]
theorem cokerAwayMap_mk (f : R) {M N : ModuleCat.{u} R} (g : M ⟶ N) (m : M)
    (s : Submonoid.powers f) : cokerAwayMap f g (Submodule.Quotient.mk (LocalizedModule.mk m s)) =
      Submodule.Quotient.mk (LocalizedModule.mk (g m) s) := by
  dsimp only [cokerAwayMap]; rw [Submodule.mapQ_apply, IsLocalizedModule.map_LocalizedModules]

/-- Naturality of `localCohomology.principalOneToCokerAway` with respect to `g : M ⟶ N`. -/
@[simp]
theorem principalOneToCokerAway_map (f : R) {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (z : (localCohomology (Ideal.span {f}) 1).obj M) :
    principalOneToCokerAway f N (((localCohomology (Ideal.span {f}) 1).map g) z) =
      cokerAwayMap f g (principalOneToCokerAway f M z) := by
  let Qmap : cokerAwayObj f M ⟶ cokerAwayObj f N := ModuleCat.ofHom (cokerAwayMap f g)
  suffices hhom : (localCohomology (Ideal.span {f}) 1).map g ≫ principalOneToCokerAwayHom f N =
      principalOneToCokerAwayHom f M ≫ Qmap from
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hhom) z
  rw [← cancel_epi (objIsoColimit (Ideal.span {f}) 1 M).inv]
  apply colimit.hom_ext; rintro ⟨⟨n⟩⟩
  change ιLocalCohomology (Ideal.span {f}) 1 (op (op n)) M ≫
      (localCohomology (Ideal.span {f}) 1).map g ≫ principalOneToCokerAwayHom f N =
    ιLocalCohomology (Ideal.span {f}) 1 (op (op n)) M ≫ principalOneToCokerAwayHom f M ≫ Qmap
  rw [← Category.assoc, ιLocalCohomology_naturality, Category.assoc,
    ι_comp_principalOneToCokerAwayHom, ← Category.assoc _ (principalOneToCokerAwayHom f M) Qmap,
    ι_comp_principalOneToCokerAwayHom]
  change (Functor.whiskerLeft _ _).app (op (op n)) ≫ (powExtIso f n 1 N).hom ≫ _ =
    (powExtIso f n 1 M).hom ≫ homologyOneToCokerAway f M n ≫ Qmap
  rw [← Category.assoc, powExtIso_hom_naturality_right, Category.assoc]; congr 1
  rw [← cancel_epi (((principalPowComplex f n).linearYonedaObj R M).homologyπ 1),
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_comp_homologyOneToCokerAway,
    ← Category.assoc, homologyπ_comp_homologyOneToCokerAway]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
  let c' := (HomologicalComplex.cyclesMap ((principalPowComplex f n).linearYonedaObjMap R g) 1) c
  change cyclesToCokerAway f N n c' = Qmap (cyclesToCokerAway f M n c)
  rw [cyclesToCokerAway_apply, cyclesToCokerAway_apply]
  have hcyc : cycleHom f N n c' = cycleHom f M n c ≫ g :=
    (principalPowComplex f n).iCycles_cyclesMap_linearYonedaObjMap_apply R g 1 c
  have hone : (cycleHom f N n c').hom (1 : R) = g ((cycleHom f M n c).hom (1 : R)) := by
    rw [hcyc]; rfl
  rw [hone]; exact (cokerAwayMap_mk f g _ _).symm

/-- **Unconditional degree-`1` injectivity.** Over an arbitrary commutative ring `R` (without any
Noetherian or bounded-torsion hypothesis), `principalOneToCokerAway f M` is injective. -/
theorem principalOneToCokerAway_injective (f : R) (M : ModuleCat.{u} R) :
    Function.Injective (principalOneToCokerAway f M) := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} R))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker] at hz
  obtain ⟨⟨⟨n⟩⟩, x, hx⟩ := Concrete.colimit_exists_rep (evalDiagram (Ideal.span {f}) 1 M)
    ((objIsoColimit (Ideal.span {f}) 1 M).hom z)
  have hzt : z = ιLocalCohomology (Ideal.span {f}) 1 (op (op n)) M x :=
    ((ConcreteCategory.isIso_iff_bijective (objIsoColimit _ 1 M).hom).mp
      inferInstance).injective <| hx.symm.trans (LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (ιLocalCohomology_objIsoColimit_hom _ 1 _ M)) x).symm
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
    (((principalPowComplex f n).linearYonedaObj R M).homologyπ 1)).1 inferInstance
    ((powExtIso f n 1 M).hom x)
  have hval : cyclesToCokerAway f M n c = 0 := by
    have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (ι_comp_principalOneToCokerAwayHom f M (op (op n)))) x
    change principalOneToCokerAway f M (ιLocalCohomology _ 1 _ M x) =
      homologyOneToCokerAway f M n ((powExtIso f n 1 M).hom x) at h1
    rw [← hzt, hz, ← hc] at h1
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (homologyπ_comp_homologyOneToCokerAway f M n)) c).symm.trans h1.symm
  rw [cyclesToCokerAway_apply, Submodule.Quotient.mk_eq_zero] at hval
  obtain ⟨y, hy⟩ := hval
  rw [LocalizedModule.mkLinearMap_apply, eq_comm, LocalizedModule.mk_eq] at hy
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := hy
  change f ^ s • (1 : R) • (cycleHom f M n c).hom (1 : R) = f ^ s • f ^ n • y at hs
  rw [one_smul, smul_smul, ← pow_add, add_comm] at hs
  have htrans := powExtIso_hom_naturality_left f n s 1 M
    (principalPowTransition f n s) (id_comp_π_zero_eq_map f n s)
  let w : (op (op n) : (ℕᵒᵖ)ᵒᵖ) ⟶ op (op (n + s)) := ((homOfLE (Nat.le_add_right n s)).op).op
  have hx_kill : (evalDiagram (Ideal.span {f}) 1 M).map w x = 0 := by
    apply ((ConcreteCategory.isIso_iff_bijective
      (powExtIso f (n + s) 1 M).hom).mp inferInstance).injective
    rw [((powExtIso f (n + s) 1 M).hom.hom).map_zero]
    refine (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp htrans) x).trans ?_
    let ψ : (principalPowComplex f n).linearYonedaObj R M ⟶
        (principalPowComplex f (n + s)).linearYonedaObj R M :=
      (TauCeti.ChainComplex.linearYonedaFunctor R M).map (principalPowTransition f n s).op
    let c' : ((principalPowComplex f (n + s)).linearYonedaObj R M).cycles 1 :=
      (HomologicalComplex.cyclesMap ψ 1) c
    change HomologicalComplex.homologyMap ψ 1 ((powExtIso f n 1 M).hom x) = 0
    rw [← hc]
    have hnatπ : HomologicalComplex.homologyMap ψ 1
        (((principalPowComplex f n).linearYonedaObj R M).homologyπ 1 c) =
        ((principalPowComplex f (n + s)).linearYonedaObj R M).homologyπ 1 c' :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ 1) c
    refine hnatπ.trans (homologyπ_eq_zero_of_smul f M (n + s) c' (y := y) ?_)
    have hcomp : cycleHom f M (n + s) c' = (f ^ s • 𝟙 (ModuleCat.of R R)) ≫ cycleHom f M n c :=
      TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
        (principalPowTransition f n s) 1 c
    rw [hcomp]; simpa using hs
  rw [hzt, ιLocalCohomology_def]
  have hcol : colimit.ι (evalDiagram (Ideal.span {f}) 1 M) (op (op n)) x = 0 := by
    rw [← colimit.w (evalDiagram (Ideal.span {f}) 1 M) w, ConcreteCategory.comp_apply, hx_kill,
      map_zero]
  change (objIsoColimit (Ideal.span {f}) 1 M).inv
    (colimit.ι (evalDiagram (Ideal.span {f}) 1 M) (op (op n)) x) = 0
  rw [hcol, ((objIsoColimit (Ideal.span {f}) 1 M).inv.hom).map_zero]

private lemma scaled_smul_ann (f : R) (M : ModuleCat.{u} R) {k₀ : ℕ}
    (hk₀ : ∀ m : ℕ, Submodule.torsionBy R R (f ^ m) ≤ Submodule.torsionBy R R (f ^ k₀))
    (n : ℕ) (m : M) :
    ∀ r ∈ LinearMap.ker (LinearMap.mulLeft R (f ^ (n + k₀))), r • (f ^ k₀ • m) = 0 := by
  intro r hr; rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hr
  have hr' : r ∈ Submodule.torsionBy R R (f ^ (n + k₀)) := by
    rw [Submodule.mem_torsionBy_iff, smul_eq_mul]; exact hr
  have hrk : f ^ k₀ • r = 0 := (Submodule.mem_torsionBy_iff _ _).mp (hk₀ (n + k₀) hr')
  rw [← mul_smul, mul_comm, ← smul_eq_mul, hrk, zero_smul]

private noncomputable def liftFracToOne (f : R) (M : ModuleCat.{u} R) {k₀ : ℕ}
    (hk₀ : ∀ m : ℕ, Submodule.torsionBy R R (f ^ m) ≤ Submodule.torsionBy R R (f ^ k₀))
    (n : ℕ) (m : M) : (localCohomology (Ideal.span {f}) 1).obj M :=
  ιLocalCohomology (Ideal.span {f}) 1 (op (op (n + k₀))) M
    ((powExtIso f (n + k₀) 1 M).inv
      (((principalPowComplex f (n + k₀)).linearYonedaObj R M).homologyπ 1
        (cocycleOfMem f M (n + k₀) (f ^ k₀ • m) (scaled_smul_ann f M hk₀ n m))))

private lemma principalOneToCokerAway_liftFracToOne (f : R) (M : ModuleCat.{u} R) {k₀ : ℕ}
    (hk₀ : ∀ m : ℕ, Submodule.torsionBy R R (f ^ m) ≤ Submodule.torsionBy R R (f ^ k₀))
    (n : ℕ) (m : M) : principalOneToCokerAway f M (liftFracToOne f M hk₀ n m) =
      Submodule.Quotient.mk (LocalizedModule.mk m (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)) := by
  let c := cocycleOfMem f M (n + k₀) (f ^ k₀ • m) (scaled_smul_ann f M hk₀ n m)
  have hval := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (ι_comp_principalOneToCokerAwayHom f M (op (op (n + k₀)))))
    ((powExtIso f (n + k₀) 1 M).inv
      (((principalPowComplex f (n + k₀)).linearYonedaObj R M).homologyπ 1 c))
  have hiso := ModuleCat.hom_inv_apply (powExtIso f (n + k₀) 1 M)
    (((principalPowComplex f (n + k₀)).linearYonedaObj R M).homologyπ 1 c)
  have hπ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (homologyπ_comp_homologyOneToCokerAway f M (n + k₀))) c
  have htotal : principalOneToCokerAway f M (liftFracToOne f M hk₀ n m) =
      cyclesToCokerAway f M (n + k₀) c :=
    hval.trans ((congrArg (homologyOneToCokerAway f M (n + k₀)) hiso).trans hπ)
  rw [htotal, cyclesToCokerAway_apply, cycleHom_cocycleOfMem_one]; congr 1
  rw [show (⟨f ^ (n + k₀), ⟨n + k₀, rfl⟩⟩ : Submonoid.powers f) =
      ⟨f ^ n, ⟨n, rfl⟩⟩ * ⟨f ^ k₀, ⟨k₀, rfl⟩⟩ from Subtype.ext (pow_add f n k₀)]
  exact LocalizedModule.mk_cancel_common_right
    (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) ⟨f ^ k₀, ⟨k₀, rfl⟩⟩ m

/-- **Degree-`1` surjectivity under bounded `f`-power torsion on `R`.** -/
theorem principalOneToCokerAway_surjective {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) : Function.Surjective (principalOneToCokerAway f M) := by
  obtain ⟨k₀, hk₀⟩ := Module.hasBoundedPowTorsion_iff.mp hf
  intro q; obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective
    (LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M)) q
  induction p using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨n, hn⟩ := s.property
    rw [show s = ⟨f ^ n, ⟨n, rfl⟩⟩ from Subtype.ext hn.symm]
    exact ⟨liftFracToOne f M hk₀ n m, principalOneToCokerAway_liftFracToOne f M hk₀ n m⟩

/-- **Degree-`1` bijectivity under bounded `f`-power torsion on `R`.** -/
theorem principalOneToCokerAway_bijective {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) : Function.Bijective (principalOneToCokerAway f M) :=
  ⟨principalOneToCokerAway_injective f M, principalOneToCokerAway_surjective hf M⟩

/-- **Degree-`1` principal local cohomology isomorphism**
`H^1_{(f)}(M) ≃ₗ[R] LocalizedModule (Submonoid.powers f) M ⧸ im(mkLinearMap)` under
`Module.HasBoundedPowTorsion R f R`. -/
noncomputable def principalOneEquivCokerAway {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) : ((localCohomology (Ideal.span {f}) 1).obj M) ≃ₗ[R]
      LocalizedModule (Submonoid.powers f) M ⧸
        LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M) :=
  LinearEquiv.ofBijective (principalOneToCokerAway f M) (principalOneToCokerAway_bijective hf M)

/-- Equational characterization of `localCohomology.principalOneEquivCokerAway`. -/
theorem principalOneEquivCokerAway_def {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) : (principalOneEquivCokerAway hf M).toLinearMap =
      principalOneToCokerAway f M := by ext; rfl

/-- Pointwise evaluation of `localCohomology.principalOneEquivCokerAway` agrees with
`localCohomology.principalOneToCokerAway`. -/
@[simp] theorem principalOneEquivCokerAway_apply {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) (z : (localCohomology (Ideal.span {f}) 1).obj M) :
    principalOneEquivCokerAway hf M z = principalOneToCokerAway f M z := by
  rw [← LinearEquiv.coe_toLinearMap, principalOneEquivCokerAway_def]

/-- Applying `localCohomology.principalOneToCokerAway` to the inverse of
`localCohomology.principalOneEquivCokerAway` is the identity. -/
@[simp] theorem principalOneToCokerAway_principalOneEquivCokerAway_symm {f : R}
    (hf : Module.HasBoundedPowTorsion R f R) (M : ModuleCat.{u} R)
    (q : LocalizedModule (Submonoid.powers f) M ⧸
      LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M)) :
    principalOneToCokerAway f M ((principalOneEquivCokerAway hf M).symm q) = q := by
  rw [← principalOneEquivCokerAway_apply hf M]
  exact (principalOneEquivCokerAway hf M).apply_symm_apply q

/-- Naturality of `localCohomology.principalOneEquivCokerAway` in `M : ModuleCat.{u} R`. -/
theorem principalOneEquivCokerAway_map {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    {M N : ModuleCat.{u} R} (g : M ⟶ N) (z : (localCohomology (Ideal.span {f}) 1).obj M) :
    principalOneEquivCokerAway hf N (((localCohomology (Ideal.span {f}) 1).map g) z) =
      cokerAwayMap f g (principalOneEquivCokerAway hf M z) := by
  rw [principalOneEquivCokerAway_apply, principalOneEquivCokerAway_apply,
    principalOneToCokerAway_map]

/-- Canonical `R`-linear inclusion `H^0_{(f)}(M) →ₗ[R] M`. -/
@[expose] noncomputable def principalZeroToMod (f : R) (M : ModuleCat.{u} R) :
    ((localCohomology (Ideal.span {f}) 0).obj M) →ₗ[R] M :=
  (LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).subtype.comp
    (principalZeroEquivKerAway f M).toLinearMap

/-- Equational unfolding of `localCohomology.principalZeroToMod`. -/
theorem principalZeroToMod_def (f : R) (M : ModuleCat.{u} R) : principalZeroToMod f M =
    (LinearMap.ker (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).subtype.comp
      (principalZeroEquivKerAway f M).toLinearMap := rfl

/-- Pointwise evaluation of `localCohomology.principalZeroToMod` returns the underlying element of
`localCohomology.principalZeroEquivKerAway`. -/
@[simp] theorem principalZeroToMod_apply (f : R) (M : ModuleCat.{u} R)
    (z : (localCohomology (Ideal.span {f}) 0).obj M) :
    principalZeroToMod f M z = (principalZeroEquivKerAway f M z : M) := rfl

/-- Canonical `R`-linear cokernel map `M_f →ₗ[R] H^1_{(f)}(M)`. -/
@[expose] noncomputable def toPrincipalOne {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) :
    LocalizedModule (Submonoid.powers f) M →ₗ[R] (localCohomology (Ideal.span {f}) 1).obj M :=
  (principalOneEquivCokerAway hf M).symm.toLinearMap.comp
    (LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).mkQ

/-- Equational characterization of `localCohomology.toPrincipalOne`. -/
theorem toPrincipalOne_def {f : R} (hf : Module.HasBoundedPowTorsion R f R) (M : ModuleCat.{u} R) :
    toPrincipalOne hf M = (principalOneEquivCokerAway hf M).symm.toLinearMap.comp
      (LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).mkQ := rfl

/-- Applying `localCohomology.principalOneToCokerAway` after `localCohomology.toPrincipalOne`
yields the quotient coset `Submodule.Quotient.mk x`. -/
@[simp] theorem principalOneToCokerAway_toPrincipalOne {f : R}
    (hf : Module.HasBoundedPowTorsion R f R) (M : ModuleCat.{u} R)
    (x : LocalizedModule (Submonoid.powers f) M) :
    principalOneToCokerAway f M (toPrincipalOne hf M x) = Submodule.Quotient.mk x :=
  principalOneToCokerAway_principalOneEquivCokerAway_symm hf M (Submodule.Quotient.mk x)

/-- **Four-term exact sequence (left injectivity):** `H^0_{(f)}(M) → M` is injective. -/
theorem principalZeroToMod_injective (f : R) (M : ModuleCat.{u} R) :
    Function.Injective (principalZeroToMod f M) :=
  (Submodule.injective_subtype _).comp (principalZeroEquivKerAway f M).injective

/-- **Four-term exact sequence (exactness at `M`):** `H^0_{(f)}(M) → M → M_f` is exact. -/
theorem exact_principalZeroToMod_mkLinearMap (f : R) (M : ModuleCat.{u} R) :
    Function.Exact (principalZeroToMod f M)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) M) := fun m ↦
  ⟨fun hm ↦ ⟨(principalZeroEquivKerAway f M).symm ⟨m, hm⟩,
      (principalZeroToMod_apply _ _ _).trans <|
        congrArg Subtype.val ((principalZeroEquivKerAway f M).apply_symm_apply ⟨m, hm⟩)⟩,
    fun ⟨z, hz⟩ ↦ hz ▸ (principalZeroEquivKerAway f M z).property⟩

/-- **Four-term exact sequence (exactness at `M_f`):** under `Module.HasBoundedPowTorsion R f R`,
`Function.Exact (LocalizedModule.mkLinearMap (Submonoid.powers f) M) (toPrincipalOne hf M)`. -/
theorem exact_mkLinearMap_toPrincipalOne {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) :
    Function.Exact (LocalizedModule.mkLinearMap (Submonoid.powers f) M) (toPrincipalOne hf M) := by
  intro x; rw [← (principalOneEquivCokerAway hf M).map_eq_zero_iff,
    principalOneEquivCokerAway_apply, principalOneToCokerAway_toPrincipalOne]
  exact Submodule.Quotient.mk_eq_zero _

/-- **Four-term exact sequence (right surjectivity):** under `Module.HasBoundedPowTorsion R f R`,
`toPrincipalOne hf M : M_f →ₗ[R] H^1_{(f)}(M)` is surjective. -/
theorem toPrincipalOne_surjective {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) : Function.Surjective (toPrincipalOne hf M) :=
  (principalOneEquivCokerAway hf M).symm.surjective.comp (Submodule.mkQ_surjective _)

/-- **Higher vanishing of principal local cohomology.** Whenever `R` has bounded `f`-power torsion
on itself, `H^{i+2}_{(f)}(M)` vanishes (`IsZero`) for every `i : ℕ` and every `M : ModuleCat R`. -/
theorem isZero_principal_add_two {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (i : ℕ) (M : ModuleCat.{u} R) : IsZero ((localCohomology (Ideal.span {f}) (i + 2)).obj M) := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} R))
  obtain ⟨k₀, hk₀⟩ := Module.hasBoundedPowTorsion_iff.mp hf
  rw [ModuleCat.isZero_iff_subsingleton]; refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨⟨⟨n⟩⟩, x, hx⟩ := Concrete.colimit_exists_rep
    (evalDiagram (Ideal.span {f}) (i + 2) M) ((objIsoColimit (Ideal.span {f}) (i + 2) M).hom z)
  let w : (op (op n) : (ℕᵒᵖ)ᵒᵖ) ⟶ op (op (n + k₀)) := ((homOfLE (Nat.le_add_right n k₀)).op).op
  have htrans := powExtIso_hom_naturality_left f n k₀ (i + 2) M
    (principalPowZeroTailMap f n hk₀) (id_comp_π_zero_eq_map f n k₀)
  let ψ : (principalPowComplex f n).linearYonedaObj R M ⟶
      (principalPowComplex f (n + k₀)).linearYonedaObj R M :=
    (TauCeti.ChainComplex.linearYonedaFunctor R M).map (principalPowZeroTailMap f n hk₀).op
  have hmap_zero : HomologicalComplex.homologyMap ψ (i + 2) = 0 := by
    rw [← cancel_epi (((principalPowComplex f n).linearYonedaObj R M).homologyπ (i + 2)),
      HomologicalComplex.homologyπ_naturality, comp_zero]
    have hcyc_zero : HomologicalComplex.cyclesMap ψ (i + 2) = 0 := by
      rw [← cancel_mono (((principalPowComplex f (n + k₀)).linearYonedaObj R M).iCycles (i + 2)),
        zero_comp, HomologicalComplex.cyclesMap_i]
      have hf_zero : ψ.f (i + 2) = 0 := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
        change (principalPowZeroTailMap f n hk₀).f (i + 2) ≫ g = 0
        rw [show (principalPowZeroTailMap f n hk₀).f (i + 2) = 0 from rfl, zero_comp]
      rw [hf_zero, comp_zero]
    rw [hcyc_zero, zero_comp]
  have htrans0 : (evalDiagram (Ideal.span {f}) (i + 2) M).map w ≫
      (powExtIso f (n + k₀) (i + 2) M).hom = 0 :=
    htrans.trans ((congrArg (_ ≫ ·) hmap_zero).trans comp_zero)
  have hx_kill : (evalDiagram (Ideal.span {f}) (i + 2) M).map w x = 0 :=
    ((ConcreteCategory.isIso_iff_bijective (powExtIso f (n + k₀) (i + 2) M).hom).mp
      inferInstance).injective <| (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp htrans0) x).trans
        ((powExtIso f (n + k₀) (i + 2) M).hom.hom).map_zero.symm
  refine ((ConcreteCategory.isIso_iff_bijective (objIsoColimit _ (i + 2) M).hom).mp
    inferInstance).injective ?_
  rw [((objIsoColimit _ (i + 2) M).hom.hom).map_zero, ← hx,
    ← colimit.w (evalDiagram _ (i + 2) M) w, ConcreteCategory.comp_apply, hx_kill, map_zero]
end PrincipalResolution
section PrincipalSpecializations
variable {R : Type u} [CommRing R]
/-- Specialization of `localCohomology.principalOneEquivCokerAway` to `IsSMulRegular R f`. -/
noncomputable def principalOneEquivCokerAwayOfIsSMulRegular {f : R} (hf : IsSMulRegular R f)
    (M : ModuleCat.{u} R) : ((localCohomology (Ideal.span {f}) 1).obj M) ≃ₗ[R]
      LocalizedModule (Submonoid.powers f) M ⧸
        LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M) :=
  principalOneEquivCokerAway (Module.HasBoundedPowTorsion.of_isSMulRegular hf) M

/-- Pointwise evaluation of `localCohomology.principalOneEquivCokerAwayOfIsSMulRegular` agrees with
`localCohomology.principalOneToCokerAway`. -/
@[simp] theorem principalOneEquivCokerAwayOfIsSMulRegular_apply {f : R} (hf : IsSMulRegular R f)
    (M : ModuleCat.{u} R) (z : (localCohomology (Ideal.span {f}) 1).obj M) :
    principalOneEquivCokerAwayOfIsSMulRegular hf M z = principalOneToCokerAway f M z :=
  principalOneEquivCokerAway_apply _ M z

/-- Specialization of `localCohomology.isZero_principal_add_two` to `IsSMulRegular R f`. -/
theorem isZero_principal_add_two_of_isSMulRegular {f : R} (hf : IsSMulRegular R f)
    (i : ℕ) (M : ModuleCat.{u} R) : IsZero ((localCohomology (Ideal.span {f}) (i + 2)).obj M) :=
  isZero_principal_add_two (Module.HasBoundedPowTorsion.of_isSMulRegular hf) i M

/-- Specialization of `localCohomology.principalOneEquivCokerAway` to `[IsNoetherianRing R]`. -/
noncomputable def principalOneEquivCokerAwayOfIsNoetherianRing [IsNoetherianRing R] (f : R)
    (M : ModuleCat.{u} R) : ((localCohomology (Ideal.span {f}) 1).obj M) ≃ₗ[R]
      LocalizedModule (Submonoid.powers f) M ⧸
        LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) M) :=
  principalOneEquivCokerAway (Module.HasBoundedPowTorsion.self_of_isNoetherianRing f) M

/-- Pointwise evaluation of `localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing` agrees
with `localCohomology.principalOneToCokerAway`. -/
@[simp] theorem principalOneEquivCokerAwayOfIsNoetherianRing_apply [IsNoetherianRing R] (f : R)
    (M : ModuleCat.{u} R) (z : (localCohomology (Ideal.span {f}) 1).obj M) :
    principalOneEquivCokerAwayOfIsNoetherianRing f M z = principalOneToCokerAway f M z :=
  principalOneEquivCokerAway_apply _ M z

/-- Specialization of `localCohomology.isZero_principal_add_two` to `[IsNoetherianRing R]`. -/
theorem isZero_principal_add_two_of_isNoetherianRing [IsNoetherianRing R] (f : R)
    (i : ℕ) (M : ModuleCat.{u} R) : IsZero ((localCohomology (Ideal.span {f}) (i + 2)).obj M) :=
  isZero_principal_add_two (Module.HasBoundedPowTorsion.self_of_isNoetherianRing f) i M

/-- **Three-way away-localization bijectivity criterion.** When `R` has bounded `f`-power torsion
on itself, `LocalizedModule.mkLinearMap (Submonoid.powers f) M` is bijective iff `H^0_{(f)}(M)` and
`H^1_{(f)}(M)` vanish, iff `H^i_{(f)}(M)` vanishes for every `i : ℕ`. -/
theorem bijective_mkLinearMap_powers_tfae {f : R} (hf : Module.HasBoundedPowTorsion R f R)
    (M : ModuleCat.{u} R) :
    [Function.Bijective (LocalizedModule.mkLinearMap (Submonoid.powers f) M),
     IsZero ((localCohomology (Ideal.span {f}) 0).obj M) ∧
       IsZero ((localCohomology (Ideal.span {f}) 1).obj M),
     ∀ i : ℕ, IsZero ((localCohomology (Ideal.span {f}) i).obj M)].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [Function.Bijective, ← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top,
      ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
    exact and_congr
      (Submodule.subsingleton_iff_eq_bot.symm.trans
        (principalZeroEquivKerAway f M).toEquiv.subsingleton_congr.symm)
      (Submodule.Quotient.subsingleton_iff.symm.trans
        (principalOneEquivCokerAway hf M).toEquiv.subsingleton_congr.symm)
  tfae_have 2 → 3 := by
    rintro ⟨h0, h1⟩ (_ | _ | j)
    · exact h0
    · exact h1
    · exact isZero_principal_add_two hf j M
  tfae_have 3 → 2 := fun h ↦ ⟨h 0, h 1⟩
  tfae_finish

/-- Away-localization image submodule `im(M → M_f)` in `LocalizedModule (Submonoid.powers f) M`. -/
noncomputable abbrev awayRangeSubmodule (f : R) (N : Type u) [AddCommGroup N] [Module R N] :
    Submodule R (LocalizedModule (Submonoid.powers f) N) :=
  LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) N)
end PrincipalSpecializations
section PruferWitness
/-- Over `ℤ` at `I = (2)`, `H^0_{(2)}(ℤ)` vanishes (`IsZero`). -/
theorem isZero_zero_span_two_int :
    IsZero ((localCohomology (Ideal.span {(2 : ℤ)}) 0).obj (ModuleCat.of ℤ ℤ)) :=
  ModuleCat.isZero_iff_subsingleton.mpr subsingleton_zero_span_two_int

/-- Explicit Prüfer `2`-group `ℤ`-linear equivalence
`H^1_{(2)}(ℤ) ≃ₗ[ℤ] LocalizedModule (Submonoid.powers 2) (ModuleCat.of ℤ ℤ) ⧸ im(mkLinearMap)`. -/
noncomputable def spanTwoOneEquivCokerAwayInt :=
  principalOneEquivCokerAway Module.hasBoundedPowTorsion_two_int (ModuleCat.of ℤ ℤ)

/-- Equational characterization of `localCohomology.spanTwoOneEquivCokerAwayInt`. -/
theorem spanTwoOneEquivCokerAwayInt_def : spanTwoOneEquivCokerAwayInt =
      principalOneEquivCokerAway Module.hasBoundedPowTorsion_two_int (ModuleCat.of ℤ ℤ) := by rfl

/-- Pointwise evaluation of `localCohomology.spanTwoOneEquivCokerAwayInt` agrees with
`localCohomology.principalOneToCokerAway (2 : ℤ) (ModuleCat.of ℤ ℤ)`. -/
@[simp] theorem spanTwoOneEquivCokerAwayInt_apply
    (z : (localCohomology (Ideal.span {(2 : ℤ)}) 1).obj (ModuleCat.of ℤ ℤ)) :
    spanTwoOneEquivCokerAwayInt z = principalOneToCokerAway (2 : ℤ) (ModuleCat.of ℤ ℤ) z := by
  rw [spanTwoOneEquivCokerAwayInt_def, principalOneEquivCokerAway_apply]

/-- The Prüfer `2`-group quotient `ℤ[1/2] ⧸ ℤ` is nontrivial (`1 / 2 ∉ ℤ`). -/
theorem nontrivial_cokerAway_two_int :
    Nontrivial (LocalizedModule (Submonoid.powers (2 : ℤ)) (ModuleCat.of ℤ ℤ) ⧸
      awayRangeSubmodule (2 : ℤ) (ModuleCat.of ℤ ℤ)) :=
  spanTwoOneEquivCokerAwayInt.toEquiv.nontrivial_congr.mp nontrivial_one_span_two_int

/-- Over `ℤ` at `I = (2)`, `H^{i+2}_{(2)}(ℤ)` vanishes (`IsZero`) for every `i : ℕ`. -/
theorem isZero_add_two_span_two_int (i : ℕ) :
    IsZero ((localCohomology (Ideal.span {(2 : ℤ)}) (i + 2)).obj (ModuleCat.of ℤ ℤ)) :=
  isZero_principal_add_two Module.hasBoundedPowTorsion_two_int i (ModuleCat.of ℤ ℤ)
end PruferWitness
end localCohomology
